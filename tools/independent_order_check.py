"""independent_order_check.py - LR-1-001 A2: an INDEPENDENT re-derivation of the numbers behind Lean Rack v0.2. ASCII only. Standard library only.
Imports NOTHING from v0.2. Everything is rebuilt from the definitions in the v0.2 README:
  - the weak orders of {x, lo, hi} (13) and those with lo <= hi (8), built here from set partitions, not from rank vectors;
  - the 885 distinct expressions (strings 'min(a,b)' / 'max(a,b)', depth <= 2 over x, lo, hi), built here as TREES and then spelled;
  - for each: equal to the clamp specification on ALL triples lo<=hi in -3..3 (343 triples, more than enough to realise every order type)?
  - the same decision by the 8 order-type representatives alone (must agree with the exhaustive one: this checks the finite-partition argument itself);
  - wide-integer samples up to 10^100 (seeded random + extremes) for the proved ones; every refuted one must have a witness.
Output: results/independent-order-check.json with the sorted lists, so a later step can compare SETS (not counts) with what v0.2 says.
usage: python -I -B independent_order_check.py <chamber root>"""
import itertools
import json
import os
import random
import sys

ROOT = os.path.abspath(sys.argv[1])
VARS = ("x", "lo", "hi")


# ---------- weak orders from set partitions ----------
def set_partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for p in set_partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p


weak_orders = []  # each: tuple of rank per variable, ranks 0..k-1 over the blocks in increasing order
for part in set_partitions(list(VARS)):
    for perm in itertools.permutations(part):  # an ordering of the blocks = a weak order
        ranks = {}
        for rank, block in enumerate(perm):
            for v in block:
                ranks[v] = rank
        weak_orders.append(tuple(ranks[v] for v in VARS))
weak_orders = sorted(set(weak_orders))
valid = [w for w in weak_orders if w[1] <= w[2]]  # lo <= hi
assert len(weak_orders) == 13, len(weak_orders)
assert len(valid) == 8, len(valid)


# ---------- expressions as trees, then spelled ----------
def spell(t):
    return t if isinstance(t, str) else "%s(%s,%s)" % (t[0], spell(t[1]), spell(t[2]))


def ev(t, env):
    if isinstance(t, str):
        return env[t]
    a, b = ev(t[1], env), ev(t[2], env)
    if t[0] == "min":
        return a if a < b else b
    return a if a > b else b


d0 = list(VARS)
d1 = [(op, a, b) for op in ("min", "max") for a in d0 for b in d0]
lvl1 = d0 + d1
d2 = [(op, a, b) for op in ("min", "max") for a in lvl1 for b in lvl1]
trees = {}
for t in d0 + d1 + d2:
    trees.setdefault(spell(t), t)
assert len(trees) == 885, len(trees)


def spec(x, lo, hi):
    if x < lo:
        return lo
    if hi < x:
        return hi
    return x


triples = [(x, lo, hi) for x, lo, hi in itertools.product(range(-3, 4), repeat=3) if lo <= hi]
proved_exh, refuted_exh = [], []
for s, t in sorted(trees.items()):
    ok = all(ev(t, {"x": x, "lo": lo, "hi": hi}) == spec(x, lo, hi) for x, lo, hi in triples)
    (proved_exh if ok else refuted_exh).append(s)

# the decision by the 8 order-type representatives alone (this is v0.2's claim, rebuilt)
proved_ot, refuted_ot = [], []
for s, t in sorted(trees.items()):
    ok = all(ev(t, dict(zip(VARS, w))) == spec(*w) for w in valid)
    (proved_ot if ok else refuted_ot).append(s)
assert proved_ot == proved_exh and refuted_ot == refuted_exh, "the 8 order types and the exhaustive range DISAGREE"

# every refuted expression must have a witness among the 8 representatives (completeness of the refutation side)
witness = {}
for s in refuted_ot:
    t = trees[s]
    for w in valid:
        if ev(t, dict(zip(VARS, w))) != spec(*w):
            witness[s] = list(w)
            break
assert len(witness) == len(refuted_ot)

# wide integers: seeded random + extremes; the proved ones must still equal the specification, the refuted ones must still differ somewhere
rnd = random.Random(20261202)
wide_vals = [-10 ** 100, -10 ** 30, -10 ** 12, -17, -2, -1, 0, 1, 2, 19, 10 ** 12, 10 ** 30, 10 ** 100]
wide = [(x, lo, hi) for x, lo, hi in itertools.product(wide_vals, repeat=3) if lo <= hi]
for _ in range(20000):
    a, b, c = (rnd.randint(-10 ** 100, 10 ** 100) for _ in range(3))
    wide.append((a, min(b, c), max(b, c)))
    wide.append((rnd.choice(wide_vals), rnd.choice(wide_vals), rnd.choice(wide_vals)) if False else (a, min(b, c), min(b, c)))  # lo == hi
bad_proved = [s for s in proved_ot if any(ev(trees[s], dict(zip(VARS, w))) != spec(*w) for w in wide)]
still_refuted = [s for s in refuted_ot if any(ev(trees[s], dict(zip(VARS, w))) != spec(*w) for w in wide)]
assert not bad_proved, bad_proved[:3]
assert len(still_refuted) == len(refuted_ot)

# v0.2's specific 'wide integer' test, rebuilt: clamp = max(lo,min(x,hi)) against the specification
vals7 = [-10 ** 100, -10 ** 12, -17, 0, 19, 10 ** 12, 10 ** 100]
wide196 = [(x, lo, hi) for x, lo, hi in itertools.product(vals7, repeat=3) if lo <= hi]

out = {
    "weak_orders_of_3": len(weak_orders), "weak_orders_lo_le_hi": len(valid), "valid_order_types": [list(w) for w in valid],
    "expressions": len(trees), "proved": len(proved_ot), "refuted": len(refuted_ot),
    "proved_list": proved_ot, "refuted_list": refuted_ot, "refutation_witness_rank_vectors": witness,
    "exhaustive_range_triples": len(triples), "exhaustive_and_order_types_agree": True,
    "wide_triples_checked": len(wide), "proved_ones_hold_on_all_wide": True, "refuted_ones_all_fail_somewhere_wide": True,
    "v02_style_wide_integer_cases": len(wide196), "clamp_holds_on_all_of_them": all(max(lo, min(x, hi)) == spec(x, lo, hi) for x, lo, hi in wide196),
}
os.makedirs(os.path.join(ROOT, "results"), exist_ok=True)
open(os.path.join(ROOT, "results", "independent-order-check.json"), "wb").write((json.dumps(out, indent=1) + "\n").encode("ascii"))
print("weak orders: %d, with lo<=hi: %d | expressions: %d = %d proved + %d refuted | wide triples: %d | v0.2-style wide cases: %d (all hold: %s)" % (
    out["weak_orders_of_3"], out["weak_orders_lo_le_hi"], out["expressions"], out["proved"], out["refuted"], out["wide_triples_checked"], out["v02_style_wide_integer_cases"], out["clamp_holds_on_all_of_them"]))
