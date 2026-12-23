# EDEN Lean Rack v0.3 - LAB CANDIDATE (chamber lr-1-001)

**Status: HELD candidate. Nothing here is installed, wired into EDEN, or promoted. Promotion is the owner's decision.** No live EDEN file, credential, firewall rule or other session's folder was touched.

Read in this order: `RESULTS.md` (what was measured, every failure, what is NOT verified; it states the sha256 of the approved release manifest at the top) -> `results/ADJUDICATION.md` (round 1: three blind reviews, every finding decided) ->
`reviews-material/identity-review-2026-12-02/ADJUDICATION.md` (round 2: three blind attackers on the identity/gate/replay code, 22 findings, every one decided) ->
`reviews-material/v04-review-round1/ADJUDICATION.md` (round 3: the blind review of the v0.4 chamber, 14 findings; the string-versus-file identity hole applied to v0.3 too) ->
`reviews-material/v04-review-round2/ADJUDICATION.md` (round 4: the review of the new guards) -> `CONTRACT.md` (what was promised before anything was built; sealed, hash in `CONTRACT.sha256`;
AMENDMENT 1, 2 and 3 (with ADDENDUM A and a NOTE) appended) -> `reviews-material/REVIEWER-REPORTS.md` (the round-1 reports as delivered).

## What it is
Python source (a small fragment, F1) + a contract {function, params, precondition, spec} -> a mathematical representation (an IR) -> a generated Lean 4 theorem -> the real Lean kernel -> a receipt.
Statuses: `PROVEN_BY_LEAN_KERNEL` (for ALL integers satisfying the precondition, in the Lean model of the translated program), `REFUTED_BY_LEAN_KERNEL` (a concrete integer witness that Lean itself checked),
`UNRESOLVED` (anything else: unsupported source, Lean could not prove it, no witness, a limit hit, a text that reads as a different program on a different route). UNRESOLVED never becomes a verified result.
Optional second opinion: the same theorem re-checked by an independent kernel implementation (nanoda, shipped in the Lean toolchain). Lean proving a theorem and nanoda confirming it are reported separately.

## Layout
```
candidate/   lr3_frontend.py (Python -> IR, the text-route guard), lr3_lean.py (IR -> Lean text, run, gate, receipt, replay, in-process identity TRIPWIRE), prelude.lean (the IR as data + its evaluator, hash-pinned), lr3_multi.py (test support)
tools/       verify_receipt.py (the INDEPENDENT check of a receipt: clean process, approved-release comparison, replay, plain statement of which kernels stand behind it),
             lean_run.py (capped Windows job-object runner), second_opinion.py (nanoda), run_all.py (the final full run), mutation_check.py, package_v03.py, v0.2 re-derivation tools
tests/       test_frontend.py, test_gate.py, test_verify_receipt.py, run_forgery.py, run_e2e.py, run_corpus.py, run_lean_eval_diff.py, run_random_decide.py + generators
baseline/    the v0.2 zip (byte-identical) and its setup record
results/     final/ = the final run of THIS release (FINAL-RUN.json is the approved-release manifest); mutation-final-console.txt and mutation-check.json = its mutation check; sample/ = a sample receipt set;
             amendment-evidence/ = teeth tables, attack scripts and logs of the tests of AMENDMENT 3 and its ADDENDUM A; pre-amendment3/ = the runs of the release BEFORE amendment 3 (kept, not evidence for this release);
             every earlier run (failures included): pre-identity-fix/, attempt2-final-FAILED-.../, mutation-attempt1-CONTROL-FAILED-.../, mutation-attempt2-STOPPED-before-amendment3/; the adjudications, the review scripts
reviews-material/  round-1 reports, round-2 attacker repros and adjudication, the v0.4 review adjudications (rounds 3 and 4)
```

## Run it (Windows, Python 3.12, the Lean toolchain at the path named in candidate/lr3_lean.py: TOOLCHAIN)
```
python -I -B tests\test_frontend.py <chamber root>        # Python -> IR, refusals, text-route guard, 2500-program differential against CPython
python -I -B tests\test_gate.py <chamber root>            # verdict gate, forged outputs, PANIC rule, ';' guard, hijack/pyc/toolchain-integrity, identity tripwire tests
python -I -B tests\test_verify_receipt.py <chamber root>  # the independent verifier: options, duplicate keys, release pin, injection, incl. against a compromised folder
python -I -B tests\run_forgery.py <chamber root>          # controls, receipt forgery (every leaf field), races, environment, second kernel (needs Lean)
python -I -B tests\run_e2e.py <chamber root> --second     # 23 real programs through the whole pipeline with the second kernel
python -I -B tools\run_all.py <chamber root>              # everything, in order, under the capped runner (about 63 minutes on a quiet machine)
python -I -B tools\mutation_check.py <chamber root> --dry # the mutants themselves, no Lean (the mutation check as run: results\mutation_check.caps-raised.py, see RESULTS.md section 5)
```
Run on a QUIET machine: parallel Lean work makes the timed suites 10-30x slower and the suite caps are real caps (a timeout is a failure, not a pass).

One program: `import lr3_lean; receipt = lr3_lean.check(source_text, {"function": "f", "params": ["x"], "precondition": "x == x", "spec": "x"}, workdir)` ; `lr3_lean.replay(receipt, source, contract, workdir)`.
Check a receipt independently:
`python -I -B tools\verify_receipt.py <chamber root> <receipt.json> <source.py> <contract.json> --release <chamber root>\results\final\FINAL-RUN.json --release-sha256 <the sha256 stated at the top of RESULTS.md> [--require-second-kernel]`
Exit codes: 0 verified with the second kernel agreeing; 10 verified by Lean only; 11 verified but the second kernel could not run; 12 replay OK but the release identity was NOT checked (`--release none`);
1 not verified (identity or replay failed); 3 `--require-second-kernel` not met; 2 usage (an unknown option such as `--release-sha256=<hex>`, a repeated option, a pin with `--release none`), unreadable input, a repeated key or NaN in the receipt or contract.
The last line ends with `(receipt status PROVEN_BY_LEAN_KERNEL)` or REFUTED: VERIFIED means the receipt was reproduced; read the status. Give the verifier the EXACT text the receipt was made from (CRLF versus LF changes the source hash).
Use `python -I -B` (isolated; the receipts bind the exact code that ran).

## Rules this package lives by (and tests for)
Identity - every result belongs to the exact problem submitted and to the exact approved implementation (and a text means one program on every route). Integrity - evidence corresponds to the computation actually performed. Uncertainty - an unresolved result never becomes a verified result.
The identity check inside the generating process is a tripwire (it cannot audit its own process against a forger who plants bytecode); the independent check is `tools/verify_receipt.py` run from a trusted copy with the release manifest pinned by its sha256.
Do not edit candidate/, tools/ or tests/ while a test run is going: receipts bind the generator's hashes, so an edit makes every replay fail by design.
