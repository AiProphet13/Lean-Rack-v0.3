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
