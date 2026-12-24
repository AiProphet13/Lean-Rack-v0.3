# Lean-Rack-v0.3
It takes a Python function plus a contract, compiles it to Lean 4, proves or refutes it with a tamper-evident receipt, and replays it in a clean process with an independent Rust second kernel (nanoda).

## Status and limits

- HELD lab candidate. Nothing here is installed or promoted. See `README-FIRST.md` for the layout and `RESULTS.md` for every number.
- Mutation check (`RESULTS.md`, section 5): 192 planted faults, 180 killed, 12 survived. The criterion "must kill every planted fault" is therefore NOT met as written. `RESULTS.md` lists the 12 survivors and says what is missing is tests.
- All reviewers were AI instances (see `RESULTS.md`, section 6). Not reviewed by a person.
- The Python-to-IR translation, the contract text and the Lean toolchain are trusted, not proven (the scope line of every receipt).

## Paths are set through environment variables

The scripts held fixed folder paths of the PC they were written on. In this copy they read them at run time and stop with a message when one is not set:

| Variable | What it is | Read by |
|---|---|---|
| `LEAN_RACK_TOOLCHAIN` | folder of the Lean toolchain 4.36.0-rc1 (the folder that holds `bin` and `lib`) | `candidate/lr3_lean.py`, `tools/second_opinion.py`, `tools/probe_checkers.py` |
| `LEAN_RACK_PROJECT` | folder of a Lake project with a built Mathlib | `tools/run_clamp_v02.py` |
| `LEAN_RACK_LAKE` | full path of `lake.exe` | `tools/run_clamp_v02.py` |
| `LEAN_RACK_V02_ZIP` | full path of `EDEN-LEAN-RACK-v0.2-LAB-CANDIDATE.zip` | `tools/setup_baseline.py` |

What this edit means for the hashes in this repository:

- Five scripts (`candidate/lr3_lean.py` and four in `tools/`) differ from the approved release by those path lines. The release manifest hash and the generator tree hash that `RESULTS.md` names belong to the scripts before this edit, so `tools/verify_receipt.py` will not accept this copy as that release. The test suites were not re-run after the edit; the five scripts were only compiled.
- One name in `CONTRACT.md` was replaced by "the owner". The sealed part of the contract is the same text and is now the first 8,776 bytes (the two places in `CONTRACT.md` and `RESULTS.md` that said 8,773 now say 8,776). `CONTRACT.sha256` holds their sha256, `57b65e00ecf31c46aac8b5e7cf0e490ea5cc7a5b32877937ed4098e87e92f248`. The seal of the text before the replacement was `b2ecc83072825eb01dc514c840f22bac43fdc7f95704a1bc582dab3ecdd1249b`.
- The files under `results/`, `baseline/` and `MANIFEST.sha256.json` of the package are not in this repository.

## Using this with eden-proof-link-vault

[eden-proof-link-vault](https://github.com/AiProphet13/eden-proof-link-vault) decides whether a module may be authorized; this repository makes the Lean proof receipts and replays them. `proof-link.mjs` authorizes a module only if a receipt matches the module's bytes and the contract its policy pins, and a pinned verifier replays the receipt. The command line it uses is the one of `tools/verify_receipt.py` (same exit codes, receipt schema `eden.lean-rack.receipt/4`).

What you have to build yourself, because the sealed release pin named in `RESULTS.md` cannot match this edited copy:

1. Set `LEAN_RACK_TOOLCHAIN` in the environment of the Node process too: `proof-link.mjs` starts the verifier, which inherits it.
2. Issue the receipt from the tree you will pin: `lr3_lean.check(source, contract, workdir, second_kernel=True)` under `python -I -B`, then save the returned dict as JSON (put `candidate/` on `sys.path` first, because `-I` leaves it off; `examples/with-lean-rack/issue_receipt.py` in eden-proof-link-vault does this; only a receipt whose `status` is `PROVEN_BY_LEAN_KERNEL` can authorize anything). The receipt binds the hash of every file in `candidate/` and `tools/`, so any later edit there means issuing again.
3. Build a release manifest: a JSON object `{"candidate/lr3_lean.py": "<sha256>", ...}` with one entry per file in `candidate/` and `tools/` (no subfolders). Keep it outside those two folders and note the sha256 of the manifest file.
4. Write the policy with every profile key set: `chamber` (this folder), `python`, `verifier` (`tools/verify_receipt.py`) and its `verifier_sha256`, `release_manifest` and `release_sha256` (the sha256 from step 3), `receipt_schema`, a non-empty `toolchain` (the `version`, `lean_exe_sha256`, `libleanshared_sha256`, `bin_tree_sha256` and `init_tree_sha256` of the receipt's `toolchain`; compare `lean_exe_sha256` with your own `lean.exe`), `allowed_axioms`, `require_second_kernel` and, optionally, `timeout_ms`.
5. Store `{kind: "eden.lean-proof.v1", receipt_text: <the receipt file's text>}` in a `VaultStore`, give its hash to `checkProof` as `entry.proof_object_hash`, and pass the module as `obj = {files: [{path, text, sha256}], dependencies: []}` (the text exactly as the bytes the receipt was made from, LF line ends; `sha256` is the hash of the text).

What was run (2026-12-23, one Windows 11 PC, Python 3.12.10, Node v26.15.0, Lean 4.36.0-rc1 with its nanoda second kernel, this repository at commit 4414267, of which only `README.md` has changed since, and eden-proof-link-vault with its `proof-link.mjs` SHA-256 beginning 248622871bc8): one small module (`clamp`, with the contract used in `tests/run_e2e.py`) went through steps 1 to 5 with the script `e2e.mjs` in [examples/with-lean-rack](https://github.com/AiProphet13/eden-proof-link-vault/tree/main/examples/with-lean-rack) of eden-proof-link-vault. `checkProof` answered `ok: true` with `kernel: 'lean+second-kernel'` (6 to 9 s per replay; the whole 18-check script took 37 to 55 s on four runs). Refused with the expected code: one byte changed in the source, a forged receipt for a wrong `clamp`, one byte changed in the manifest (pin unchanged, and re-pinned), a wrong `lean_exe_sha256` pin, a wrong manifest pin, a wrong verifier pin, a `candidate/` file edited after the manifest was built, a Lean-only receipt under `require_second_kernel: true`, and `LEAN_RACK_TOOLCHAIN` unset. The toolchain file names `lean.exe` and `libleanshared.dll` are fixed in `candidate/lr3_lean.py`, so this was run on Windows only.

Not shown: any program other than `clamp`; the test suites and the full run listed in `README-FIRST.md` were NOT run on this copy; no other PC or Lean build; no review by a person. A receipt contains absolute folder paths of the PC that issued it (the toolchain path and the paths of the generator files): read a receipt before publishing it. When the second kernel cannot run, a receipt issued with `second_kernel=True` ends with exit code 11, which `proof-link.mjs` refuses in both settings (read from its code, NOT RUN); issue it without the second kernel and set `require_second_kernel` to false to accept a Lean-only proof (exit 10, run). The Python-to-IR translation, the contract text and the Lean toolchain stay trusted, as stated above.
