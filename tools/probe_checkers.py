"""probe_checkers.py - LR-1-001: what do the toolchain's independent checker binaries accept? Each is run with a few harmless probes under the capped runner (stdin closed, 90 s, 1 GiB). ASCII only.
usage: python -I -B probe_checkers.py <chamber root>"""
import json
import os
import sys

ROOT = os.path.abspath(sys.argv[1])
sys.path.insert(0, os.path.join(ROOT, "tools"))
import lean_run  # noqa: E402

BIN = os.path.join(os.environ.get("LEAN_RACK_TOOLCHAIN") or sys.exit("LEAN_RACK_TOOLCHAIN is not set: set it to the folder of the Lean toolchain 4.36.0-rc1 (the folder that holds bin and lib)"), "bin")
OUT = os.path.join(ROOT, "results", "checker-probe")
res = {}
for exe in ("leanexport.exe", "nanoda_bin.exe", "lean4lean.exe", "leanchecker.exe", "leanchecker-paranoid.exe"):
    for tag, args in (("help", ["--help"]), ("noargs", [])):
        r = lean_run.run([os.path.join(BIN, exe)] + args, BIN, OUT, "%s.%s" % (exe, tag), mem_gib=1.0, time_s=90)
        text = (r["stdout"] + "\n" + r["stderr"]).strip()
        res["%s %s" % (exe, tag)] = {"rc": r["rc"], "timed_out": r["timed_out"], "wall_s": r["wall_s"], "text": text[:1200]}
        print("== %s %s rc=%s timed_out=%s" % (exe, tag, r["rc"], r["timed_out"]))
        print(text[:700])
open(os.path.join(ROOT, "results", "checker-probe.json"), "wb").write((json.dumps(res, indent=1) + "\n").encode("utf-8"))
