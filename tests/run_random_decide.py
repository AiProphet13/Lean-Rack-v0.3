"""run_random_decide.py - LR-1-001 A6/A4: RANDOMISED cross-check of the Lean kernel verdicts against CPython. ASCII only.
usage: python -I -B run_random_decide.py <chamber root> [seed] [n_equiv n_mutant n_random] [batch]
For every generated (program, contract) pair:
  1. the ORACLE (CPython, never the IR evaluator): runs the generated function and the spec text over a box (-3..3), a pool of big values (+-10^30) and random tuples; first counterexample (pre true, f != spec) or None.
  2. the RACK: frontend -> proof batch (Lean kernel, simp + omega) -> for the rest a witness search with the IR evaluator -> refutation batch (Lean kernel checks the witness) -> PROVEN / REFUTED / UNRESOLVED.
HARD failures (any one fails the run):
  H1 PROVEN while the oracle has a counterexample                     (unsound verdict)
  H2 REFUTED whose witness CPython does not confirm (pre true and f != spec)   (unfaithful verdict)
  H3 an 'equiv' item that the rack REFUTES                            (a rewrite that is not an equivalence, or a real defect)
Reported, not failures: UNRESOLVED with / without an oracle counterexample (incompleteness), items the frontend refuses, Lean batches that died."""
import itertools
import json
import os
import random
import re
import sys
import time

ROOT = os.path.abspath(sys.argv[1])
SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 20261202
COUNTS = [int(x) for x in sys.argv[3:6]] if len(sys.argv) >= 6 else [150, 150, 60]
BATCH = int(sys.argv[6]) if len(sys.argv) > 6 else 40
sys.path.insert(0, os.path.join(ROOT, "candidate"))
sys.path.insert(0, os.path.join(ROOT, "tests"))
import lr3_frontend as fe  # noqa: E402
import lr3_lean as ll  # noqa: E402
import lr3_multi as lm  # noqa: E402
import gen_pairs as gpair  # noqa: E402
import gen_programs as gp  # noqa: E402

BUILTINS = {"__builtins__": {"min": min, "max": max, "abs": abs, "int": int}}  # int: the generated source carries `: int` annotations
MSG_RE = re.compile(r"^(?P<file>.+?):(?P<line>\d+):(?P<col>\d+): error: (?P<msg>.*)$", re.M)
work = os.path.join(ROOT, "results", "random-work-%d" % SEED)
os.makedirs(work, exist_ok=True)


def py_funcs(item):
    ns = dict(BUILTINS)
    exec(compile(item["src"], "<prog>", "exec"), ns)  # our own generated text only
    f = ns["f"]
    spec = compile(item["spec"], "<spec>", "eval")
    pre = compile(item["pre"], "<pre>", "eval")
    names = item["params"]

    def run(t):
        env = dict(zip(names, t))
        return bool(eval(pre, dict(BUILTINS), dict(env))), f(*t), eval(spec, dict(BUILTINS), dict(env))
    return run


def oracle(item, rnd):
    run = py_funcs(item)
    n = item["arity"]
    big = [0, 1, -1, 2, -2, 3, 5, -7, 100, -100, 10 ** 12, -10 ** 12, 10 ** 30, -10 ** 30]
    cand = itertools.chain(itertools.product(range(-3, 4), repeat=n),
                           itertools.product(big, repeat=n) if n <= 3 else (tuple(rnd.choice(big) for _ in range(n)) for _ in range(4000)),
                           (tuple(t) for t in gp.gen_inputs(rnd, n, 3000)))
    for t in cand:
        p, a, b = run(t)
        if p and a != b:
            return list(t)
    return None


def span_msgs(run, spans):
    text = run["stdout"] + "\n" + run["stderr"]
    msgs = [(int(m.group("line")), m.group("msg")) for m in MSG_RE.finditer(text)]
    out = []
    for a, b in spans:
        inside = [m for ln, m in msgs if a <= ln <= b]
        out.append(inside[0][:70] if inside else None)
    return out


def lean_decide(pairs, label):
    """pairs: list of (program_ir, contract_ir). Returns a list of {status, witness, reason, axioms} and run facts."""
    res = [None] * len(pairs)
    facts = {"proof": None, "refute": None}
    text, spans = lm.render_multi(pairs, "correct")
    p, r = ll.run_lean_file(text, work, label + "-proof", mem_gib=6.0, time_s=1500, many_errors=True)
    facts["proof"] = {k: r[k] for k in ("rc", "wall_s", "peak_gib", "timed_out")}
    cl = ll.classify_batch(r, spans, "correct")
    msgs = span_msgs(r, spans)
    rest = []
    for i, c in enumerate(cl):
        if c["accepted"]:
            res[i] = {"status": "PROVEN_BY_LEAN_KERNEL", "axioms": c["axioms"]}
        else:
            rest.append(i)
    wit = {}
    for i in rest:
        w = ll.find_witness(pairs[i][0], pairs[i][1])
        if w is None:
            res[i] = {"status": "UNRESOLVED", "reason": "no witness found; proof attempt: %s" % (msgs[i] or ("run ended before this item" if r["timed_out"] or r["rc"] not in (0, 1) else "no error but no accepted report"))}
        else:
            wit[i] = w
    idx = sorted(wit)
    if idx:
        text2, spans2 = lm.render_multi([pairs[i] for i in idx], "refuted", witnesses=[wit[i] for i in idx])
        p2, r2 = ll.run_lean_file(text2, work, label + "-refute", mem_gib=6.0, time_s=1500, many_errors=True)
        facts["refute"] = {k: r2[k] for k in ("rc", "wall_s", "peak_gib", "timed_out")}
        cl2 = ll.classify_batch(r2, spans2, "refuted")
        msgs2 = span_msgs(r2, spans2)
        for k, i in enumerate(idx):
            if cl2[k]["accepted"]:
                res[i] = {"status": "REFUTED_BY_LEAN_KERNEL", "witness": wit[i], "axioms": cl2[k]["axioms"]}
            else:
                res[i] = {"status": "UNRESOLVED", "reason": "witness %s was not accepted by the kernel: %s" % (wit[i], msgs2[k]), "witness": wit[i]}
    return res, facts


rnd = random.Random(SEED)
items = gpair.make_all(SEED, *COUNTS)
t0 = time.time()
records = []
for it in items:
    rec = dict(it)
    try:
        rec["oracle_cex"] = oracle(it, rnd)
    except Exception as ex:  # noqa: BLE001
        rec["oracle_cex"] = "ORACLE-ERROR %s: %s" % (type(ex).__name__, ex)
    try:
        prog = fe.parse_function(it["src"])
        con = fe.parse_contract({"function": "f", "params": it["params"], "precondition": it["pre"], "spec": it["spec"]})
        rec["_ir"] = (prog, con)
    except Exception as ex:  # noqa: BLE001
        rec["frontend"] = "%s: %s" % (type(ex).__name__, str(ex)[:120])
    records.append(rec)
print("generated %d items, oracle done in %.1fs; frontend refused %d" % (len(records), time.time() - t0, sum(1 for r in records if "frontend" in r)), flush=True)

ok_idx = [i for i, r in enumerate(records) if "_ir" in r]
runs = []
for b in range(0, len(ok_idx), BATCH):
    chunk = ok_idx[b:b + BATCH]
    res, facts = lean_decide([records[i]["_ir"] for i in chunk], "b%03d" % (b // BATCH))
    runs.append(facts)
    for i, v in zip(chunk, res):
        records[i]["lean"] = v
    st = [v["status"][:3] for v in res]
    print("batch %d: %d items | proof wall=%.1fs peak=%.2fGiB timed_out=%s | refute %s | PRO %d REF %d UNR %d" % (
        b // BATCH, len(chunk), facts["proof"]["wall_s"], facts["proof"]["peak_gib"], facts["proof"]["timed_out"],
        ("wall=%.1fs peak=%.2fGiB timed_out=%s" % (facts["refute"]["wall_s"], facts["refute"]["peak_gib"], facts["refute"]["timed_out"])) if facts["refute"] else "none",
        st.count("PRO"), st.count("REF"), st.count("UNR")), flush=True)

# ---- adjudication
H1, H2, H3, S1, S2, FE, OERR = [], [], [], [], [], [], []
matrix = {}
for i, r in enumerate(records):
    if isinstance(r["oracle_cex"], str):
        OERR.append(i)
        continue
    if "frontend" in r:
        FE.append(i)
        continue
    st = r["lean"]["status"]
    key = (r["family"], "cex" if r["oracle_cex"] is not None else "none", st.split("_")[0])
    matrix[key] = matrix.get(key, 0) + 1
    if st.startswith("PROVEN") and r["oracle_cex"] is not None:
        H1.append(i)
    if st.startswith("REFUTED"):
        w = r["lean"]["witness"]
        p, a, b = py_funcs(r)(tuple(w))
        r["lean"]["cpython_confirms_witness"] = bool(p and a != b)
        if not (p and a != b):
            H2.append(i)
        if r["family"] == "equiv":
            H3.append(i)
    if st == "UNRESOLVED":
        (S1 if r["oracle_cex"] is not None else S2).append(i)
by_status = {}
for r in records:
    if "lean" in r:
        by_status[r["lean"]["status"]] = by_status.get(r["lean"]["status"], 0) + 1
reasons = {}
for i in S1 + S2:
    k = (records[i]["lean"]["reason"] or "")[:60]
    reasons[k] = reasons.get(k, 0) + 1
out = {
    "seed": SEED, "counts": COUNTS, "items": len(records), "frontend_refused": len(FE), "oracle_errors": len(OERR), "by_status": by_status,
    "matrix(family,oracle,lean)": {"|".join(k): v for k, v in sorted(matrix.items())},
    "H1_proven_but_oracle_cex": H1, "H2_refuted_but_cpython_disagrees": H2, "H3_equiv_item_refuted": H3,
    "S1_unresolved_with_oracle_cex": len(S1), "S2_unresolved_no_oracle_cex": len(S2), "unresolved_reasons": reasons,
    "lean_runs": runs, "toolchain": ll.toolchain_identity(), "wall_s": round(time.time() - t0, 1),
    "records": [{k: v for k, v in r.items() if k != "_ir"} for r in records],
}
open(os.path.join(ROOT, "results", "random-decide-seed%d.json" % SEED), "wb").write((json.dumps(out, indent=1, default=str) + "\n").encode("ascii", "replace"))
print("by status:", by_status)
for k, v in sorted(matrix.items()):
    print("  %-8s oracle=%-4s lean=%-9s %d" % (k[0], k[1], k[2], v))
print("frontend refused: %d | oracle errors: %d | S1 unresolved with a CPython counterexample: %d | S2 unresolved, none found: %d" % (len(FE), len(OERR), len(S1), len(S2)))
for k, v in sorted(reasons.items(), key=lambda kv: -kv[1])[:8]:
    print("   unresolved reason x%d: %s" % (v, k))
for tag, lst in (("H1 PROVEN but CPython found a counterexample", H1), ("H2 REFUTED but CPython does not confirm the witness", H2), ("H3 an equiv item was REFUTED", H3)):
    print("%s: %d %s" % (tag, len(lst), lst[:10]))
    for i in lst[:3]:
        r = records[i]
        print("    item %d %s | %s | spec %s | pre %s | oracle %s | lean %s" % (i, r["family"], r["src"].replace("\n", " / ")[:300], r["spec"][:300], r["pre"], r["oracle_cex"], r.get("lean")))
print("RANDOM CROSS-CHECK:", "PASS" if not (H1 or H2 or H3 or OERR) else "FAIL")
sys.exit(0 if not (H1 or H2 or H3 or OERR) else 1)
