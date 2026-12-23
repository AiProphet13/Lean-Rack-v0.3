"""run_corpus.py - LR-1-001 A4: decide ALL 885 expressions of the v0.2 corpus with the Lean kernel and compare, as SETS, with (a) v0.2's own verdicts and (b) the independent re-derivation. ASCII only.
The 885 spellings come from results/independent-order-check.json (built by tools/independent_order_check.py, which imports nothing from v0.2). usage: python -I -B run_corpus.py <chamber root>"""
import json
import os
import sys

ROOT = os.path.abspath(sys.argv[1])
sys.path.insert(0, os.path.join(ROOT, "candidate"))
sys.path.insert(0, os.path.join(ROOT, "baseline-run", "extracted", "lean-rack-v02"))
import lr3_frontend as fe  # noqa: E402
import lr3_lean as ll  # noqa: E402
import lean_rack_order as v02  # noqa: E402  (the SHIPPED v0.2 checker, run from the disposable copy)

ind = json.load(open(os.path.join(ROOT, "results", "independent-order-check.json"), "rb"))
exprs = sorted(ind["proved_list"] + ind["refuted_list"])
assert len(exprs) == 885
CONTRACT = {"function": "clamp", "params": ["x", "lo", "hi"], "precondition": "lo <= hi", "spec": "lo if x < lo else (hi if hi < x else x)"}
con = fe.parse_contract(CONTRACT)
sources = ["def clamp(x, lo, hi):\n    return %s\n" % e for e in exprs]
progs = [fe.parse_function(s) for s in sources]
work = os.path.join(ROOT, "results", "corpus-work")
os.makedirs(work, exist_ok=True)

# 1. one Lean process: theorem correct<i> for every expression
text1, spans1 = ll.render_batch(progs, con, "correct")
p1, r1 = ll.run_lean_file(text1, work, "corpus-correct", mem_gib=4.0, time_s=1800, many_errors=True)
v1 = ll.classify_batch(r1, spans1, "correct")
proved = [i for i, v in enumerate(v1) if v["accepted"]]
print("batch 1 (proofs): rc=%s wall=%.1fs peak=%.2fGiB timed_out=%s | accepted %d of %d" % (r1["rc"], r1["wall_s"], r1["peak_gib"], r1["timed_out"], len(proved), len(exprs)), flush=True)

# 2. every other expression: find a witness with the IR evaluator, then ONE Lean process checks all refutations
rest = [i for i in range(len(exprs)) if i not in set(proved)]
wit = {}
for i in rest:
    w = ll.find_witness(progs[i], con)
    if w is not None:
        wit[i] = w
refut_idx = [i for i in rest if i in wit]
text2, spans2 = ll.render_batch([progs[i] for i in refut_idx], con, "refuted", witnesses=[wit[i] for i in refut_idx])
p2, r2 = ll.run_lean_file(text2, work, "corpus-refuted", mem_gib=4.0, time_s=1800, many_errors=True)
v2 = ll.classify_batch(r2, spans2, "refuted")
refuted = [refut_idx[k] for k, v in enumerate(v2) if v["accepted"]]
print("batch 2 (refutations): rc=%s wall=%.1fs peak=%.2fGiB timed_out=%s | accepted %d of %d witnessed (%d expressions had no witness)" % (
    r2["rc"], r2["wall_s"], r2["peak_gib"], r2["timed_out"], len(refuted), len(refut_idx), len(rest) - len(refut_idx)), flush=True)
unresolved = [i for i in range(len(exprs)) if i not in set(proved) | set(refuted)]

# 3. v0.2's own verdicts, from the shipped checker run on the same sources
v02_status = [v02.verify(s)["status"] for s in sources]
v02_proved = {exprs[i] for i, st in enumerate(v02_status) if st == "PROVEN_BY_ORDER_TYPES"}
v02_refuted = {exprs[i] for i, st in enumerate(v02_status) if st == "REFUTED"}
lean_proved = {exprs[i] for i in proved}
lean_refuted = {exprs[i] for i in refuted}
ind_proved, ind_refuted = set(ind["proved_list"]), set(ind["refuted_list"])
res = {
    "expressions": len(exprs), "lean_proved": len(lean_proved), "lean_refuted": len(lean_refuted), "unresolved": [exprs[i] for i in unresolved],
    "v02_proved": len(v02_proved), "v02_refuted": len(v02_refuted), "independent_proved": len(ind_proved), "independent_refuted": len(ind_refuted),
    "lean_proved_equals_v02": lean_proved == v02_proved, "lean_proved_equals_independent": lean_proved == ind_proved, "lean_refuted_equals_v02": lean_refuted == v02_refuted, "lean_refuted_equals_independent": lean_refuted == ind_refuted,
    "only_lean_proved": sorted(lean_proved - v02_proved), "only_v02_proved": sorted(v02_proved - lean_proved),
    "axiom_sets_proofs": sorted({tuple(v1[i]["axioms"] or []) for i in proved}), "axiom_sets_refutations": sorted({tuple(v2[k]["axioms"] or []) for k in range(len(v2)) if v2[k]["accepted"]}),
    "proved_list": sorted(lean_proved),
    "file_sha256": {"corpus-correct.lean": ll.sha256_text(text1), "corpus-refuted.lean": ll.sha256_text(text2)},
    "runs": {"correct": {k: r1[k] for k in ("rc", "wall_s", "peak_gib", "timed_out")}, "refuted": {k: r2[k] for k in ("rc", "wall_s", "peak_gib", "timed_out")}},
    "toolchain": ll.toolchain_identity(),
}
open(os.path.join(ROOT, "results", "corpus-885.json"), "wb").write((json.dumps(res, indent=1) + "\n").encode("ascii"))
ok = (len(lean_proved) == 40 and len(lean_refuted) == 845 and not unresolved and res["lean_proved_equals_v02"] and res["lean_proved_equals_independent"]
      and res["lean_refuted_equals_v02"] and res["lean_refuted_equals_independent"])
print("lean proved %d | lean refuted %d | unresolved %d | = v0.2? proved %s refuted %s | = independent? proved %s refuted %s" % (
    len(lean_proved), len(lean_refuted), len(unresolved), res["lean_proved_equals_v02"], res["lean_refuted_equals_v02"], res["lean_proved_equals_independent"], res["lean_refuted_equals_independent"]))
print("axiom sets of the proofs:", res["axiom_sets_proofs"], "| of the refutations:", res["axiom_sets_refutations"])
print("CORPUS 885 BY THE LEAN KERNEL:", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
