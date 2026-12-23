"""why_rejected.py - LR-1-001 diagnostic (read-only): for the expressions the independent derivation says are clamp-equal, show what the Lean batch said about each. ASCII only.
usage: python -I -B why_rejected.py <chamber root>"""
import json
import os
import re
import sys

ROOT = os.path.abspath(sys.argv[1])
ind = json.load(open(os.path.join(ROOT, "results", "independent-order-check.json"), "rb"))
exprs = sorted(ind["proved_list"] + ind["refuted_list"])
proved = set(ind["proved_list"])
text = open(os.path.join(ROOT, "results", "corpus-work", "corpus-correct.stdout.txt"), "rb").read().decode("utf-8", "replace")
lean = open(os.path.join(ROOT, "results", "corpus-work", "corpus-correct.lean"), "rb").read().decode("utf-8").split("\n")
msgs = re.split(r"(?m)^(?=[A-Za-z]:\\.*?:\d+:\d+: )", text)
errs = []
for m in msgs:
    mm = re.match(r"(?s)(.*?):(\d+):(\d+): (error|warning)(.*)", m)
    if mm:
        errs.append((int(mm.group(2)), mm.group(4), mm.group(5)[:160].replace("\n", " | ")))
axs = dict(re.findall(r"'(correct\d+)' depends on axioms: \[([^\]]*)\]", text))
print("messages:", len(errs), "| axiom lines:", len(axs))
# map theorem line spans
spans = {}
for i, ln in enumerate(lean, 1):
    m = re.match(r"theorem correct(\d+) ", ln)
    if m:
        spans[int(m.group(1))] = (i, i + 3)
shown = 0
for k, e in enumerate(exprs):
    if e not in proved:
        continue
    a, b = spans[k]
    mine = [x for x in errs if a - 3 <= x[0] <= b + 1]
    print("correct%-4d %-34s axioms=%-40s msgs=%s" % (k, e, axs.get("correct%d" % k), mine[:2]))
    shown += 1
    if shown >= 14:
        break
