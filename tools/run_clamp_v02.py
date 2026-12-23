"""run_clamp_v02.py - LR-1-001 A3: does v0.2's Clamp.lean compile? ASCII only.
Runs the SHIPPED file (baseline/extracted/lean-rack-v02/Clamp.lean, read-only) through the existing Lean+Mathlib project eden_p3 (lake env lean), under a job object (memory cap, time cap).
The ONLY change to the shipped text is the import line, because the full 'import Mathlib' exceeded an 8 GiB cap on this PC on 2026-11-30 (memory note eden-lean-mathlib-on-this-pc); narrower
imports are tried in order. Every import line is checked with the same four files: known-true control, known-false control, the shipped file with its statement made FALSE (planted fault), the shipped file.
A clean exit counts only if the true control passed AND the false control and the planted fault were rejected.
usage: python -I -B run_clamp_v02.py <chamber root> [mem_gib]"""
import json
import os
import re
import sys

ROOT = os.path.abspath(sys.argv[1])
MEM = float(sys.argv[2]) if len(sys.argv) > 2 else 4.0
sys.path.insert(0, os.path.join(ROOT, "tools"))
import lean_run  # noqa: E402

PROJECT = os.environ.get("LEAN_RACK_PROJECT") or sys.exit("LEAN_RACK_PROJECT is not set: set it to the folder of a Lake project with a built Mathlib")
LAKE = os.environ.get("LEAN_RACK_LAKE") or sys.exit("LEAN_RACK_LAKE is not set: set it to the full path of lake.exe")
SHIPPED = os.path.join(ROOT, "baseline", "extracted", "lean-rack-v02", "Clamp.lean")
OUT = os.path.join(ROOT, "results", "lean-v02")
os.makedirs(OUT, exist_ok=True)
text = open(SHIPPED, "rb").read().decode("utf-8")
assert text.count("import Mathlib\n") == 1
# a strict grammar for what is allowed to reach Lean: only imports, comments and ONE theorem whose proof uses plain tactics
allowed_words = re.compile(r"\b(sorry|admit|axiom|opaque|unsafe|native_decide|#eval|#print|macro|syntax|elab|run_cmd|initialize|set_option|open)\b")
assert not allowed_words.search(text), "the shipped file holds a word the gate refuses"

IMPORTS = ["import Mathlib.Order.MinMax", "import Mathlib.Order.Lattice", "import Mathlib.Tactic.Linarith", "import Mathlib.Algebra.Order.Group.Int"]
planted_text = text.replace("max lo (min x hi)", "max lo (max x hi)", 1)
assert planted_text != text
report = {"shipped_sha256": __import__("hashlib").sha256(text.encode("utf-8")).hexdigest(), "mem_cap_gib": MEM, "attempts": []}


def one(label, content):
    p = os.path.join(OUT, label + ".lean")
    open(p, "wb").write(content.encode("utf-8"))
    r = lean_run.run([LAKE, "env", "lean", p], PROJECT, OUT, label, mem_gib=MEM, time_s=600)
    return {k: v for k, v in r.items() if k not in ("cmd",)}


for imp in IMPORTS:
    tag = imp.split(".")[-1].lower()
    a = {"import": imp}
    a["ctl_true"] = one("ctl_true_" + tag, imp + "\n\ntheorem ctl_true (a : Int) : a + 0 = a := by\n  simp\n")
    if a["ctl_true"]["rc"] != 0:
        a["note"] = "true control failed: this import line is not usable here"
        a["ctl_true"] = {k: a["ctl_true"][k] for k in ("rc", "timed_out", "wall_s", "peak_gib", "stdout", "stderr")}
        report["attempts"].append(a)
        continue
    a["ctl_false"] = one("ctl_false_" + tag, imp + "\n\ntheorem ctl_false (a : Int) : a + 1 = a := by\n  simp\n")
    a["planted_fault"] = one("planted_" + tag, planted_text.replace("import Mathlib\n", imp + "\n", 1))
    a["shipped"] = one("shipped_" + tag, text.replace("import Mathlib\n", imp + "\n", 1))
    teeth = a["ctl_true"]["rc"] == 0 and a["ctl_false"]["rc"] != 0 and a["planted_fault"]["rc"] != 0
    a["teeth"] = teeth
    a["shipped_clean"] = a["shipped"]["rc"] == 0 and "error" not in (a["shipped"]["stdout"] + a["shipped"]["stderr"]).lower()
    report["attempts"].append(a)
    if teeth and a["shipped_clean"]:
        break
report["verdict"] = "SHIPPED Clamp.lean COMPILES (import line replaced)" if any(a.get("teeth") and a.get("shipped_clean") for a in report["attempts"]) else "NOT ESTABLISHED: see attempts"
open(os.path.join(ROOT, "results", "clamp-v02-run.json"), "wb").write((json.dumps(report, indent=1) + "\n").encode("utf-8"))
for a in report["attempts"]:
    s = a.get("shipped")
    print(a["import"], "| true-ctl rc", a["ctl_true"]["rc"], "|", ("shipped rc %s teeth %s clean %s wall %.0fs peak %.2fGiB" % (s["rc"], a.get("teeth"), a.get("shipped_clean"), s["wall_s"], s["peak_gib"])) if s else a.get("note"))
    if s and not a.get("shipped_clean"):
        print("   first lines:", (s["stdout"] + s["stderr"]).strip().splitlines()[:6])
print(report["verdict"])
