"""run_all.py - LR-1-001: the FINAL release run. Hashes candidate/, tools/ and tests/ (the manifest is the identity of what was tested), then runs every suite once, in order, each under the
capped runner, and writes results/final/<suite>.txt plus results/final/FINAL-RUN.json. No candidate file may be edited while it runs (the receipts bind the generator hashes, so an edit makes the replay tests fail by design).
ASCII only. usage: python -I -B run_all.py <chamber root> [--skip-mutation]"""
import hashlib
import json
import os
import sys
import time

ROOT = os.path.abspath(sys.argv[1])
sys.path.insert(0, os.path.join(ROOT, "tools"))
import lean_run  # noqa: E402

PY = sys.executable
OUT = os.path.join(ROOT, "results", "final")
os.makedirs(OUT, exist_ok=True)


def manifest():
    out = {}
    for sub in ("candidate", "tools", "tests"):
        base = os.path.join(ROOT, sub)
        for name in sorted(os.listdir(base)):
            p = os.path.join(base, name)
            if os.path.isfile(p) and not name.endswith(".pyc"):
                out["%s/%s" % (sub, name)] = hashlib.sha256(open(p, "rb").read()).hexdigest()
    return out


SUITES = [
    ("frontend", "tests/test_frontend.py", [], 2.0, 600),
    ("gate", "tests/test_gate.py", [], 2.0, 900),
    ("verify-receipt", "tests/test_verify_receipt.py", [], 6.0, 2400),
    ("forgery", "tests/run_forgery.py", [], 6.0, 9000),
    ("e2e-second-kernel", "tests/run_e2e.py", ["--second"], 6.0, 3600),
    ("corpus-885", "tests/run_corpus.py", [], 6.0, 3600),
    ("evaldiff-4242", "tests/run_lean_eval_diff.py", ["4242", "300"], 8.0, 1800),
    ("evaldiff-777", "tests/run_lean_eval_diff.py", ["777", "300"], 8.0, 1800),
    ("evaldiff-9001", "tests/run_lean_eval_diff.py", ["9001", "300"], 8.0, 1800),
    ("random-20261202", "tests/run_random_decide.py", ["20261202", "150", "150", "60", "40"], 8.0, 7200),
    ("random-31337", "tests/run_random_decide.py", ["31337", "150", "200", "80", "40"], 8.0, 7200),
    ("random-5150", "tests/run_random_decide.py", ["5150", "200", "250", "100", "40"], 8.0, 7200),
]
ONLY = None
TMO_OVERRIDE = None
if "--only" in sys.argv:
    ONLY = sys.argv[sys.argv.index("--only") + 1]
if "--timeout" in sys.argv:
    TMO_OVERRIDE = int(sys.argv[sys.argv.index("--timeout") + 1])
man0 = manifest()
results = []
for name, script, args, mem, tmo in SUITES:
    if ONLY is not None and name != ONLY:
        continue
    if TMO_OVERRIDE is not None:
        tmo = TMO_OVERRIDE
    t0 = time.time()
    r = lean_run.run([PY, "-I", "-B", os.path.join(ROOT, script), ROOT] + args, ROOT, OUT, name, mem_gib=mem, time_s=tmo)
    text = (r["stdout"] + ("\n" + r["stderr"] if r["stderr"].strip() else "")).encode("ascii", "replace").decode("ascii")
    open(os.path.join(OUT, name + ".txt"), "wb").write(text.encode("ascii"))
    lines = [x for x in text.splitlines() if x.strip()]
    summary = [x for x in lines if any(k in x for k in ("PASS", "FAIL", "RESULT", "CROSS-CHECK", "TESTS:", "E2E:", "CORPUS", "DIFFERENTIAL"))][-3:]
    results.append({"suite": name, "rc": r["rc"], "timed_out": r["timed_out"], "wall_s": round(time.time() - t0, 1), "peak_gib": round(r["peak_gib"], 2), "summary": [s[:200] for s in summary]})
    print("%-20s rc=%s wall=%6.1fs peak=%.2fGiB | %s" % (name, r["rc"], time.time() - t0, r["peak_gib"], " || ".join(s[:100] for s in summary)), flush=True)
man1 = manifest()
ok = all(x["rc"] == 0 and not x["timed_out"] for x in results) and man0 == man1
doc = {"manifest_before": man0, "manifest_unchanged_during_run": man0 == man1, "suites": results, "all_pass": ok}
doc_name = "FINAL-RUN.json" if ONLY is None else "FINAL-RUN-only-%s.json" % ONLY
open(os.path.join(ROOT, "results", "final", doc_name), "wb").write((json.dumps(doc, indent=1) + "\n").encode("ascii"))
print("FINAL RUN: %s | candidate/tools/tests unchanged during the run: %s" % ("ALL SUITES PASS" if ok else "FAILURES", man0 == man1))
sys.exit(0 if ok else 1)
