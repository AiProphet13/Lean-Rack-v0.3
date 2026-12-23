LR-1-001 LEAN RACK v0.3 - CONTRACT (written BEFORE any candidate code and before any result of this chamber) - 2026-12-02 (ASCII, LF)
STATUS: Lab chamber, HELD. Nothing here is installed, wired or promoted. No live EDEN file is changed. Promotion/integration is the owner's decision.
Owner direction (2026-12-02, via the owner's relayed review): keep the v0.2 package UNCHANGED as the baseline; the next milestone is
   Python source -> mathematical representation -> generated Lean theorem -> Lean KERNEL verification -> reusable proof receipt.
The question that milestone must answer: can Lean Rack translate Python into mathematics that LEAN ITSELF verifies, instead of reproducing Python test results?

1. BASELINE (v0.2, preserved byte-identical)
 The package EDEN-LEAN-RACK-v0.2-LAB-CANDIDATE.zip (9,452 bytes, sha256 61d461da4732fc99dd9233ab61fc722151e05cda68cd91471a8d174c84ebcdfd, found in Desktop\Downloads) is copied once into baseline/ and never run
 or edited there. A second extracted copy (baseline-run/) is where its scripts are executed, so baseline/ stays pristine. v0.2 claims to be independently checked (A1, A2 below):
   C1 726/726 bounded cases for max(lo,min(x,hi)) over -5..5, lo<=hi; the original defect max(lo,max(x,hi)) is refuted.
   C2 8 of 13 weak order types remain under lo<=hi, and equality on those 8 implies equality on ALL integers (finite-partition argument in its README).
   C3 885 distinct expressions of depth <= 2 over {x,lo,hi,min,max}: 40 agree with the clamp specification, 845 do not (10-point finite cross-check).
   C4 196/196 wide-integer stress cases (up to 10^100). C5 certificate replay and source-change invalidation. C6 Clamp.lean compiles ('awaits compiler verification' in its own README).
 v0.2's own limits are kept: its status word PROVEN_BY_ORDER_TYPES rests on a Python program plus a prose argument; nothing in it is checked by a proof kernel.

2. WHAT v0.3 MUST DO
 Stage P  (parse)    A strict whitelist parser turns one Python function into an IR (JSON, canonical form, hashed). Whatever is outside the fragment is UNRESOLVED with a reason; nothing is guessed.
 Stage L  (lower)    The IR is written as a Lean file: the IR as DATA in a fixed deep embedding (inductive Expr + one small trusted eval, defined once in a fixed prelude that is itself checked), the contract
                     as a Lean statement over ALL mathematical integers (Int), and a proof by the kernel-checked tactic omega (plus unfolding). No sorry, no axiom, no native_decide, no #eval, no set_option, no
                     macros in the proof file (a strict line grammar enforces it).
 Stage K  (kernel)   The Lean binary runs the file inside a memory-capped, time-limited job object. Result = exit code + messages + '#print axioms'. Allowed axioms: propext, Quot.sound, Classical.choice.
                     sorryAx, Lean.ofReduceBool, Lean.trustCompiler or any other axiom = rejected. Where the toolchain's independent checkers run on this PC (leanexport + nanoda_bin / lean4lean / leanchecker),
                     the same module is replayed through them and their verdict is recorded as a SECOND opinion (reported even if it cannot run).
 Stage R  (receipt)  A JSON receipt: hashes of the Python source, the contract, the IR, the prelude, the generated Lean file, the generator, the Lean binary; the toolchain version; the kernel verdict; the axiom list;
                     the three control results; the scope sentence. Statuses are exactly: PROVEN_BY_LEAN_KERNEL, REFUTED_BY_LEAN_KERNEL (with a witness whose falsity Lean itself checked), UNRESOLVED (with a reason).
                     replay(receipt, source, contract) recomputes every hash and RE-RUNS Lean; a receipt that does not replay is invalid. A receipt is never 'bounded' language.
 Fragment F1 (the ONLY supported language; everything else UNRESOLVED): one plain function; integer parameters (annotation absent or exactly int); a body of one return, or an if/elif/else chain whose branches
                     are returns; expressions: parameter names, integer literals, unary minus, + - and * where at least one operand is a literal (linear), min(a,b) and max(a,b) with exactly two arguments,
                     conditional expressions a if c else b, abs(a), and conditions built from < <= > >= == != with and / or / not (no chained comparisons). No calls to anything else, no attributes, no
                     subscripts, no loops, no comprehensions, no default values, no *args/**kwargs, no decorators, no globals. Contract = JSON {function, params, precondition, spec} whose two expressions are
                     parsed by the same frontend; a missing contract is refused.

3. WHAT IS PROVEN BY WHAT (stated so that nobody over-reads a receipt)
 - Lean kernel: for the Lean data term that the generator wrote, 'for all integers satisfying the precondition, eval(implementation) = eval(spec)' (or its negation, with a checked witness).
 - NOT proven by Lean: that the Python-to-IR step is faithful to what CPython does, that the contract states what the owner means, that the Lean toolchain/kernel has no bug, that the receipt file on disk is the one a run made
   (replay re-runs it). The IR step is covered by differential testing (A5) and by being a one-to-one structural mapping, not by a proof.

4. ACCEPTANCE (all must hold; failures are reported, not hidden)
 A1  baseline preserved: baseline/ byte-identical to the original (sha256 equal); the shipped SHA256SUMS verify; v0.2's own scripts, run from baseline-run/, print what the README says (726, 8, 885 = 40 + 845, 196, the four
     source-change and unsupported-source controls). Any difference is a finding.
 A2  an independent re-derivation (separate code, nothing imported from v0.2) reproduces: 13 weak orders and 8 under lo<=hi, the set of 40 clamp-equal expressions among the 885 (set equality, not just the count), and the
     196 wide-integer cases; plus the soundness of the finite-partition argument is checked on an extended sample (all 885 over -3..3 and a random 10^100-scale sample).
 A3  v0.2's Clamp.lean is run unchanged under a narrow import and, if it fails, the failure is reported verbatim (it is not edited in baseline/); the core-Lean proof written by v0.3 for the same equality is checked by the kernel.
 A4  v0.3 decides all 885 expressions by the Lean kernel: the set proved equals v0.2's 40, every other expression has a kernel-checked refutation, none is UNRESOLVED; the decision lists are compared both ways.
 A5  controls and faults: known-true theorem passes; known-false theorem fails; the shipped proof file with ONE token changed fails; a file with sorry / an added axiom / native_decide / a name collision is REJECTED by the
     gate even if Lean exits 0; the receipt of a different source, contract, IR, Lean file or toolchain does not replay; a receipt claiming PROVEN with no Lean run is invalid.
 A6  differential faithfulness of Stage P: for the corpus and for at least 300 further fragment programs (arithmetic, conditionals, abs, if/elif/else), the IR interpreter, CPython evaluating the program text (generated by this
     chamber, never the owner's code) and Lean evaluating the generated definition agree on the same integer inputs (including +-10^30 magnitudes).
 A7  at least two independent blind reviewers attack the generator, the gate and the receipt (forgery, injection through names/strings, hidden Lean syntax in a Python identifier or contract, resource exhaustion); every finding
     is adjudicated against the code and the real ones are repaired and re-tested; planted-fault controls on the tests (mutation check) must kill every planted fault.
 A8  RESULTS.md lists what is NOT verified (see section 3) and every resource number (wall time per run, peak memory, per-theorem time).

5. MEASURES (reported with data, including losses): proofs decided, kernel time and peak memory per file, receipt size, replay time; v0.2 vs v0.3 on the same 885-expression corpus: decisions equal?; what v0.3 can decide that v0.2 cannot (affine and conditional
   programs) and what v0.2 can decide that v0.3 cannot (nothing is claimed; any such case is listed).

6. OUT OF SCOPE: general Python; floats; loops/recursion; side effects; modifying v0.2 or any live EDEN file; wiring into the Rack catalog or any organ; Mathlib (not needed; the full import is what blew the memory cap); cloud AI; the Bridge; promotion.
   The toolchain used is an EDEN-owned COPY (LOCAL APPS\EDEN-Lean\toolchain-4.36.0-rc1) of the installed leanprover/lean4:v4.36.0-rc1; the installed one is never changed.

7. SEAL: this file is hashed into CONTRACT.sha256 before the first candidate file exists. Later changes are AMENDMENT sections below, never edits above.

8. AMENDMENTS (appended only; the sealed text above is the first 8776 bytes of this file and still hashes to the value in CONTRACT.sha256)

AMENDMENT 1 - 2026-12-02 - identity hardening before the freeze (the scope, the statuses and the acceptance criteria A1-A8 are NOT changed)
  Reason. After the first complete final run had passed, an attack port of the v0.3 gate and forgery suites to the v0.4 pipeline (a different chamber, written to test v0.4) found defects that the frozen
  v0.3 candidate shares. Each was re-created against the frozen v0.3 candidate before anything was edited (evidence: results/pre-identity-fix/ and results/identity-fix/):
    (a) the identity check verify_loaded_code kept its result in a module-level dict of the module it audits; a forged lr3_lean bytecode that pre-fills that dict makes a forged lr3_frontend invisible:
        the WRONG program 'return x - 1' against the spec 'x + 1' got PROVEN_BY_LEAN_KERNEL with generator.trusted_location true;
    (b) tools/second_opinion.py was hashed but its running code was never compared with its source: a forged bytecode produced 'second kernel AGREES' with an invented declaration count (99999), trusted_location true;
    (c) module-level dict/list/set values (for example INFORMATIONAL, the set of fields a replay may ignore) were not compared with the source, and a name the source defines but the running module lacks was ignored;
    (d) a function of a verified module replaced in the running process by a function defined elsewhere was invisible;
    (e) the verdict gate accepted doctored Lean output in three ways: two axiom reports for one theorem (the last one won), a line that starts with 'error:' without file:line:col, and Lean's warning that '#exit' ended elaboration early.
  Change. candidate/lr3_lean.py only (sha256 before: b4c6cf1a560d88aef64a261db900276b9279349b8303d62f9f5ebbdc4f799149): verify_loaded_code is stateless and checks (a)-(d); generator_identity imports and verifies
  second_opinion and verifies every other module of the two folders that is loaded; gate and classify_batch reject (e). Unchanged: lr3_frontend.py, prelude.lean, tools/lean_run.py, tools/second_opinion.py.
  Tests. tests/test_gate.py gains 21 checks (I0-I5, G1, G2, L1) that FAIL on the pre-fix candidate (results/identity-fix/prefix-vs-fixed.txt). tools/mutation_check.py gains mutants for the new code.
  Evidence. The first final run and the partial first mutation run are kept unchanged in results/pre-identity-fix/ and describe the PRE-AMENDMENT candidate only. The complete final run and the complete
  mutation check were repeated on the amended candidate; RESULTS.md reports the repeated runs.
  Documented limit (design, not fixable in-process): verify_loaded_code lives in a module of the folder it audits. A forged lr3_lean bytecode that replaces the verifier itself still reports trusted_location
  true. The independent evidence is the source hash in the receipt plus a replay in a clean process from the genuine source; tests/test_gate.py L1 shows the replay rejecting such a receipt.

AMENDMENT 2 - 2026-12-03 - second blind review of the amended identity code; an independent verifier; the receipt says what stands behind it (the scope, the statuses and the acceptance criteria A1-A8 are NOT changed)
  Reason. Three blind attackers (identity, verdict gate, receipt and replay) were given the code of amendment 1 and asked to break it. They returned 22 findings, each with a repro script
  (reviews-material/identity-review-2026-12-02/, adjudicated finding by finding in ADJUDICATION.md there). Nine of them are one fact seen from nine sides: code that runs inside a Python process cannot
  reliably audit that process (a forger that can plant bytecode can change builtins, give a module a foreign class, rebind an import, put a stand-in for a standard-library module in front of the real one,
  or heal itself before the last look). The in-process identity check is therefore declared what it always was, a TRIPWIRE, and the receipt now says so in its own text (generator.assurance).
  Three requirements from the owner's pasted review notes (material, not orders) were adopted: (1) the running implementation must correspond to the APPROVED RELEASE, not merely to the source on disk;
  (2) a replay in a clean process is stronger evidence than a process checking itself; (3) Lean proving a theorem must be kept apart from an independent kernel confirming it: an unavailable second
  kernel is never agreement.
  Change (all of it under candidate/ and tools/; sha256 of the final files in results/final/FINAL-RUN.json, manifest_before):
    candidate/lr3_lean.py - verify_loaded_code is stateless, refuses a module object whose class is not a plain module, compares functions, classes, immutable constants, dict/list/set values (except the declared
      run-time caches) and module-valued globals; generator_identity verifies every module of candidate/ and tools/ that is loaded, marks a sourceless module of those folders untrusted, refuses a standard-library
      stand-in, and records folder_sha256 over every file of both folders; the identity is taken FIRST and looked at again before a receipt leaves (_seal); the toolchain stat fingerprint is taken before it is hashed
      and re-checked after hashing, after Lean and after the second kernel; the gate rejects a bare 'error:' line, Lean's '#exit' warning and more than one axiom report, in the end-position error format too;
      replay validates the exempt (informational) slots, refuses lone surrogates, and names a fresh run that did not reach a verdict.
    tools/lean_run.py - windows_dir() (the Windows directory from the Windows API); tools/second_opinion.py - the second kernel's minimal environment takes it from there, nothing is inherited from the caller.
    tools/verify_receipt.py - NEW, the independent verifier: it redirects Python's bytecode cache to a fresh empty folder before importing anything, runs isolated (-I), compares every file AND every directory
      of candidate/ and tools/ with the approved release (the manifest of the final run), re-runs the whole check including Lean (and the second kernel when the receipt has one), and prints in plain words
      which kernels stand behind the receipt. Exit codes: 0 verified and the second kernel AGREES, 10 verified by the Lean kernel only (no second kernel in the receipt), 11 verified but the second kernel could not run (NOT agreement), 1 identity or replay failed, 3 --require-second-kernel given and the second kernel does not agree, 2 usage or unreadable input.
  Tests. tests/test_gate.py 93 -> 141 checks (I0-I9, G1, G2, L1, RV1-RV8), tests/test_verify_receipt.py (19 checks, V0-V19), tests/run_forgery.py part E rewritten (E0-E3: see RESULTS.md section 7, attempt 2).
  Every fix has a regression test that FAILS on the candidate as it was before the fix (results/identity-fix/review-fixes-gate-suite-on-PRE-REVIEW-candidate.txt); tools/mutation_check.py has mutants for the new code.
  Documented limit (design, not fixable in-process): a forger that replaces the verifier itself, or that restores genuine code before the last look, is not caught by the in-process tripwire. The authority is
  tools/verify_receipt.py started from a trusted copy; tests/test_verify_receipt.py V12 shows it rejecting a receipt produced by a compromised folder even when started FROM that folder.

AMENDMENT 3 - 2026-12-03 - what a blind review of the v0.4 chamber found in code that v0.3 shares: one identity hole in the frontend and five weaknesses in the gate, the second kernel and the verifier (the scope, the statuses and the acceptance criteria A1-A8 are NOT changed)
  Reason. Chamber lr-2-001 (v0.4) was attacked by three blind reviewers (its CONTRACT.md A9). They returned 14 findings (adjudicated one by one: reviews-material/v04-review-round1/ADJUDICATION.md, a copy of lr-2-001/reviews-material/round1/ADJUDICATION.md).
  v0.3 and v0.4 keep four files byte-identical (candidate/lr3_frontend.py, candidate/lr3_lean.py, tools/lean_run.py, tools/second_opinion.py) and the two verifiers are the same design, so these findings were re-checked against the v0.3 release as it stood after amendment 2:
    (a) DS-1 / DS-2 (the important one): a Python text can mean one program as a str and another as the FILE it is saved as. For bytes CPython honours a PEP 263 coding line, which is a comment (for example '# coding: raw_unicode_escape'),
        and ignores it for a str; with raw_unicode_escape or unicode_escape a comment holding the characters backslash-u-0-0-0-a followed by 'return 0' becomes a real newline plus an indented statement in the file. v0.3's
        parse_function ACCEPTED such texts (reproduced 2026-12-03 against the frozen v0.3 frontend: f(41) is 41 as a str and 0 as a file), so a program could be PROVEN for its str reading while the file returns something else (and the mirror image: REFUTED for a correct file).
        The receipt's scope sentence is about the translated program; nothing bound it to the text a user would deploy. tools/verify_receipt.py cannot detect this (it replays through the same frontend on the same str).
    (b) P10: genuine Lean prints 'PANIC ...' lines (a panic inside the elaborator or a tactic) and exits 0; the gate had no rule for them.
    (c) P5: tools/second_opinion.py sets LEAN_PATH = <private folder>;<library>; a ';' in the work folder path splits it (the second kernel is lost for an honest program, and a sibling folder is searched first).
    (d) P1: tools/verify_receipt.py read the receipt with json.load, which keeps the LAST of a repeated key; a first-wins reader of the same file sees another status, and exit code 10 / the RESULT line did not say whether the receipt was PROVEN or REFUTED.
    (e) P2: '--release none' ended 'VERIFIED by Lean only', exit 10, like a verified release; and the default manifest lives inside the folder it approves.
    (f) P3: second_kernel.why is exempt from the replay comparison and was printed raw: a doctored carriage return and newline forged a second-kernel line and a first RESULT line.
  Change (candidate/ and tools/; sha256 of every file in results/final/FINAL-RUN.json, manifest_before):
    candidate/lr3_frontend.py - parse_function refuses a text whose syntax tree differs between ast.parse(text) and ast.parse(text.encode('utf-8')) and a text whose UTF-8 bytes do not parse (a harmless coding line is accepted).
    candidate/lr3_lean.py - PANIC_RE; gate() refuses an output with a PANIC / INTERNAL PANIC line; classify_batch() accepts nothing of such a batch.
    tools/second_opinion.py - a work folder whose path holds ';' returns COULD_NOT_RUN with the reason, no process started.
    tools/verify_receipt.py - repeated keys and NaN/Infinity in the receipt or the contract are refused (exit 2); '--release none' is exit 12 and the RESULT line says it is not a verification against an approved release; the RESULT line ends with the
      receipt status; NEW option '--release-sha256 <hex>' pins the manifest file to a hash taken from outside the folder, the full manifest hash is printed and 'NOT pinned' is said when no hash was given; every receipt-derived string is printed through plain() (ASCII, control characters escaped).
  Tests. See RESULTS.md section 'Amendment 3'. Every new check was shown to FAIL on the release as it was before this amendment (results/pre-amendment3/ keeps that tree) and to pass on the amended one. tools/mutation_check.py has mutants for the new code.
  Evidence. The complete final run and the partly run first mutation check of the PRE-amendment release are kept unchanged (results/pre-amendment3/ and results/mutation-attempt2-STOPPED-before-amendment3/) and describe the pre-amendment release only. The complete final run, the complete mutation check,
  the sample receipt and the package were repeated on the amended release; RESULTS.md reports the repeated runs only.
  Documented limits found by the same review and NOT changed (see the adjudication): B1 / B2 - a hostile process of the same user that can list the private work folder can swap the Lean file (or the second kernel's file) during the run and restore it before the post-run compare;
  the in-process tripwire cannot stop that, the independent replay rejects the receipt; F1 - a PROVEN receipt on a provably unsatisfiable but not closed precondition is labelled 'unknown' (with the note 'may be VACUOUSLY true'), not 'unsatisfiable';
  P7 - the verifier must be given the exact text the receipt was made from (CRLF versus LF changes source_sha256).

AMENDMENT 3, ADDENDUM A - 2026-12-03 - the review of the NEW guards (the scope, the statuses and the acceptance criteria A1-A8 are NOT changed)
  Reason. The code of AMENDMENT 3 was itself attacked: by one blind reviewer (read-only, with repro scripts: lr-2-001/reviews-material/round2/guards/) and by the agents that wrote the tests of the amendment (they found defects while proving that each new check fails on the old code).
  Adjudication, finding by finding: reviews-material/v04-review-round2/ADJUDICATION.md (a copy of lr-2-001/reviews-material/round2/ADJUDICATION.md). No wrong verdict (FALSE_PROVEN, FALSE_REFUTED, BYPASS) was found in the new guards; what was found is incompleteness, one broken invariant and text the verifier printed without escaping.
  Fixed (candidate/ and tools/; the sha256 of every file is in results/final/FINAL-RUN.json, manifest_before):
    candidate/lr3_frontend.py
      (1) The comparison of the two readings (string and file) ran ast.dump on the CALLER's stack, so the verdict depended on how deep the caller was: a nest of 90 max() calls was accepted at caller depth 0 and refused at depth 900, and tests/test_gate.py stopped at its own invariant "the verdict does not depend on how deep the CALLER's stack is".
          It now runs on a fresh thread (_run_fresh), like the rest of the module. (Not reachable through check(), which already runs on a fresh thread; reachable for a direct caller of parse_function.)
      (2) A text with a PEP 263 coding line in its first two lines that names a codec other than UTF-8 is refused (_non_utf8_coding_line). The guard of the first part proxies "the file" by ast.parse(bytes), but `python file.py` decodes first and translates newlines afterwards, so texts existed that the guard
          accepted and that `python file.py` refuses (a decoded carriage return in a one-line docstring under unicode_escape; CRLF line ends with '#coding=hz'). This rule removes every difference between the routes (string, import, exec of bytes, script). Cost: a harmless '# coding: latin-1' or
          '# -*- coding: ascii -*-' line is refused (a false alarm, never a wrong verdict), and so is a prose comment on one of the first two lines that CPython itself would read as a coding line.
    candidate/lr3_lean.py
      PANIC_RE no longer needs the PANIC at a line start: Lean prints 'abcPANIC at h file:3:24: mid' when earlier output has no line end. BARE_ERR_RE is case-insensitive: the C runtime prints 'Error: index out of bounds' for an array panic (exit 0, no word PANIC).
    tools/verify_receipt.py
      An unknown option (including '--release-sha256=<hex>', a misspelt '--require-second-kernel' and '--release=none'), a repeated --release or --release-sha256, and '--release none' together with '--release-sha256' are exit 2 (before: ignored, so a WRONG pin written with '=' gave exit 10 'VERIFIED by Lean only');
      every text that comes from the release manifest (keys, file names) goes through plain() (a manifest key with line breaks forged a RESULT line; found independently by two agents); stdout errors are 'backslashreplace' (a path with a character the console code page cannot print crashed the verifier with exit 1);
      the manifest file is read once, so the hash and the parse come from the same bytes.
  Documented limits, NOT changed (see the adjudication):
    v0.3 parse_function has no quiet parse, so under 'python -W error' a docstring with an invalid escape is refused (fail closed; chamber lr-2-001 has the quiet parse);
    a hex literal larger than Python's int-to-str digit limit is refused with the reason 'does not parse: ValueError' instead of the integer-size reason (refused either way);
    parse_contract has the same string/bytes difference but it is not reachable (contract texts are JSON strings that nothing reads as bytes);
    a ';' in the TEMP folder makes an honest receipt with a second kernel FAIL on replay (the replay's second kernel cannot run there; fail closed, no hint);
    second_kernel.why is printed (escaped, on one line, cut) but not verified, so it can carry the words of a success line inside the second-kernel line (the exit code and the last RESULT line stay true);
    a REFUTED receipt that replays prints 'RESULT: VERIFIED by Lean only (receipt status REFUTED_BY_LEAN_KERNEL)': VERIFIED means the receipt was reproduced, read the status at the end of the line;
    under 'python -W error' importing lr3_lean prints a ResourceWarning to stderr (a file opened for the prelude is not closed; harmless).
  Stopping rule. This was the second blind review of this release line and it found no wrong verdict. A further review round is made only if a change to candidate/ or tools/ is made after this addendum, or if a defect that can change a verdict is found. The claims stay limited as written in RESULTS.md.
  Tests. See RESULTS.md section 'Amendment 3, addendum A'. Every new or changed check was shown to FAIL on the code of the first part of this amendment and to pass on the code of this addendum; tools/mutation_check.py has mutants for the new code.
  Evidence. The final run, the mutation check, the sample receipt and the package describe the release WITH this addendum only; the runs made on the code of the first part of the amendment are not part of the evidence.

AMENDMENT 3, ADDENDUM A - NOTE 2026-12-03 (after the tests of the addendum were written and attacked; text only, no code change)
  Corrections of the addendum above. (1) Reviewer case B: 'python file.py' refuses a CRLF text with '#coding=hz' only when a comment line ends in '~' (the hz codec turns a tilde before a line end into a line continuation in the bytes route); a plain CRLF function under '#coding=hz' runs. The tests use the reviewer's real bytes.
    (2) A hex literal of 3,600 or more digits is refused with the reason 'the text read as a file (its UTF-8 bytes) does not parse: ValueError' (3,000 digits: 'integer literal larger than 4096 bits').
  Further documented limits found by the agents that wrote and attacked the tests of the addendum (NOT changed; a code change now would need a third review round, see the stopping rule above):
    - The guard's fresh thread needs a few frames of the CALLER's stack: a direct caller of parse_function within about 8 frames of Python's recursion limit (caller depth 992 of 1000) is refused with 'does not parse: RecursionError' even for a trivial text (fail closed, never a wrong verdict; check() runs on a fresh thread and is not affected).
    - BARE_ERR_RE recognises 'error:' (any case) only at a line start, and PANIC_RE needs 'PANIC at ' with a blank after 'at': a C-runtime panic message glued to earlier output without a line end ('abcError: index out of bounds') or a bare 'PANIC at' at a line end is not recognised. Lean prints the runtime message at a line start (checked with real Lean: '#eval #[1,2,3][7]!' prints 'Error: index out of bounds', exit 0, refused), the generated Lean file has no #eval and no output of its own, and an elaborator or tactic panic prints 'PANIC at ...' which is matched anywhere. Not reachable from the generated grammar.
    - The coding-line rule refuses every coding line that is not UTF-8 in either of the first two lines, also when CPython would ignore it (a plain comment such as '# decoding: utf-16 stream' on line 2 when line 1 is code), and the likely legacy spellings ('# -*- coding: latin-1 -*-', 'cp1252', 'ascii', 'iso-8859-1', vim fileencoding, '# encoding: latin-1', 'utf-8-sig'). False alarms by design: 860 of 862 refused texts in the fuzz read identically on every route.
  Verified by the attack scripts (NOT proof): 6,000 and 4,000 generated texts (14 coding-line patterns x 37 codec names x line positions x 4 line-end styles x prefixes x bodies): 0 accepted texts on which exec(str), exec(bytes), import and 'python file.py' differ (tokenize.detect_encoding differs only for a coding line on line 3 behind bare-CR line ends: an artefact of that function); 87 option vectors with 0 surprises; every print statement of the verifier audited (27 sites); a 5,000,000-character output scanned in 0.08 s.
