"""run_e2e.py - LR-1-001: the whole pipeline on real programs (each Lean run is capped). ASCII only. usage: python -I -B run_e2e.py <chamber root>
Writes results/receipts/*.json and prints one line per program. The three PROVEN/REFUTED/UNRESOLVED outcomes must each appear for the programs below."""
import json
import os
import sys

ROOT = os.path.abspath(sys.argv[1])
sys.path.insert(0, os.path.join(ROOT, "candidate"))
import lr3_lean as ll  # noqa: E402

CLAMP_CONTRACT = {"function": "clamp", "params": ["x", "lo", "hi"], "precondition": "lo <= hi", "spec": "lo if x < lo else (hi if hi < x else x)"}
CASES = {
    "clamp-good": ("def clamp(x: int, lo: int, hi: int) -> int:\n    return max(lo, min(x, hi))\n", CLAMP_CONTRACT),
    "clamp-alt": ("def clamp(x, lo, hi):\n    return min(hi, max(lo, x))\n", CLAMP_CONTRACT),
    "clamp-ifchain": ("def clamp(x, lo, hi):\n    if x < lo:\n        return lo\n    if x > hi:\n        return hi\n    return x\n", CLAMP_CONTRACT),
    "clamp-bad-v01-defect": ("def clamp(x: int, lo: int, hi: int) -> int:\n    return max(lo, max(x, hi))\n", CLAMP_CONTRACT),
    "clamp-bad-swapped": ("def clamp(x, lo, hi):\n    return min(lo, max(x, hi))\n", CLAMP_CONTRACT),
    "clamp-bad-off-by-one": ("def clamp(x, lo, hi):\n    if x < lo:\n        return lo + 1\n    if x > hi:\n        return hi\n    return x\n", CLAMP_CONTRACT),
    "abs-affine": ("def f(a, b):\n    return abs(a - b)\n", {"function": "f", "params": ["a", "b"], "precondition": "a >= b", "spec": "a - b"}),
    "abs-affine-bad": ("def f(a, b):\n    return abs(a - b)\n", {"function": "f", "params": ["a", "b"], "precondition": "a <= b", "spec": "a - b"}),
    # beyond v0.2's language: the independent review showed that adding a constant, abs or + makes v0.2's 8-case check UNSOUND; here the kernel decides
    "const-clamp-wrong": ("def clamp(x, lo, hi):\n    return max(lo, max(0, min(x, hi)))\n", CLAMP_CONTRACT),
    "plus-one-wrong": ("def clamp(x, lo, hi):\n    return max(lo, min(x + 1, hi))\n", CLAMP_CONTRACT),
    "abs-clamp-wrong": ("def clamp(x, lo, hi):\n    return max(lo, min(abs(x), hi))\n", CLAMP_CONTRACT),
    "plus-zero-right": ("def clamp(x, lo, hi):\n    return max(lo, min(x + 0, hi))\n", CLAMP_CONTRACT),
    "double-negation-right": ("def clamp(x, lo, hi):\n    return max(lo, min(-(-x), hi))\n", CLAMP_CONTRACT),
    "median3-right": ("def m(a, b, c):\n    return max(min(a, b), min(max(a, b), c))\n", {"function": "m", "params": ["a", "b", "c"], "precondition": "a == a", "spec": "min(max(a, b), max(min(a, b), c))"}),
    "median3-wrong": ("def m(a, b, c):\n    return max(min(a, b), min(max(a, b), c))\n", {"function": "m", "params": ["a", "b", "c"], "precondition": "a == a", "spec": "min(a, max(b, c))"}),
    "abs-is-max-neg": ("def f(a):\n    return abs(a)\n", {"function": "f", "params": ["a"], "precondition": "a == a", "spec": "max(a, -a)"}),
    "affine-right": ("def f(a, b):\n    return 2 * a + 3 * b - b - b\n", {"function": "f", "params": ["a", "b"], "precondition": "a == a", "spec": "2 * a + b"}),
    "affine-wrong": ("def f(a, b):\n    return 2 * a + 3 * b - b - b\n", {"function": "f", "params": ["a", "b"], "precondition": "a == a", "spec": "2 * a + b + 1"}),
    "huge-constants-right": ("def f(a):\n    return a + 100000000000000000000000000000 - 99999999999999999999999999999\n", {"function": "f", "params": ["a"], "precondition": "a == a", "spec": "a + 1"}),
    "unsupported-float": ("def clamp(x, lo, hi):\n    return x + 1.5\n", CLAMP_CONTRACT),
    "unsupported-loop": ("def clamp(x, lo, hi):\n    while x > hi:\n        x = x - 1\n    return x\n", CLAMP_CONTRACT),
    "no-contract": ("def clamp(x, lo, hi):\n    return max(lo, min(x, hi))\n", None),
    "contract-mismatch": ("def clamp(x, lo, hi):\n    return max(lo, min(x, hi))\n", dict(CLAMP_CONTRACT, params=["x", "hi", "lo"])),
}
os.makedirs(os.path.join(ROOT, "results", "receipts"), exist_ok=True)
work = os.path.join(ROOT, "results", "e2e-work")
summary = {}
for name, (src, con) in CASES.items():
    r = ll.check(src, con, work, label=name, mem_gib=4.0, time_s=1500, second_kernel=("--second" in sys.argv))
    open(os.path.join(ROOT, "results", "receipts", name + ".json"), "wb").write((json.dumps(r, indent=1, ensure_ascii=True) + "\n").encode("ascii"))
    summary[name] = r["status"]
    extra = ""
    if r["status"] == "REFUTED_BY_LEAN_KERNEL":
        extra = "witness=%s" % (r["witness"],)
    elif r["status"] == "UNRESOLVED":
        extra = r["reason"][:90]
    else:
        extra = "axioms=%s wall=%ss peak=%sGiB" % (r["axioms"], r["run"]["wall_s"], r["run"]["peak_gib"])
    print("%-24s %-24s %s" % (name, r["status"], extra), flush=True)
want = {"clamp-good": "PROVEN_BY_LEAN_KERNEL", "clamp-alt": "PROVEN_BY_LEAN_KERNEL", "clamp-ifchain": "PROVEN_BY_LEAN_KERNEL", "clamp-bad-v01-defect": "REFUTED_BY_LEAN_KERNEL",
        "clamp-bad-swapped": "REFUTED_BY_LEAN_KERNEL", "clamp-bad-off-by-one": "REFUTED_BY_LEAN_KERNEL", "abs-affine": "PROVEN_BY_LEAN_KERNEL", "abs-affine-bad": "REFUTED_BY_LEAN_KERNEL",
        "const-clamp-wrong": "REFUTED_BY_LEAN_KERNEL", "plus-one-wrong": "REFUTED_BY_LEAN_KERNEL", "abs-clamp-wrong": "REFUTED_BY_LEAN_KERNEL", "plus-zero-right": "PROVEN_BY_LEAN_KERNEL",
        "double-negation-right": "PROVEN_BY_LEAN_KERNEL", "median3-right": "PROVEN_BY_LEAN_KERNEL", "median3-wrong": "REFUTED_BY_LEAN_KERNEL", "abs-is-max-neg": "PROVEN_BY_LEAN_KERNEL",
        "affine-right": "PROVEN_BY_LEAN_KERNEL", "affine-wrong": "REFUTED_BY_LEAN_KERNEL", "huge-constants-right": "PROVEN_BY_LEAN_KERNEL",
        "unsupported-float": "UNRESOLVED", "unsupported-loop": "UNRESOLVED", "no-contract": "UNRESOLVED", "contract-mismatch": "UNRESOLVED"}
bad = [k for k, v in want.items() if summary.get(k) != v]
print("E2E:", "PASS" if not bad else "FAIL %s" % bad)
sys.exit(0 if not bad else 1)
