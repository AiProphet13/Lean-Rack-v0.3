"""package_v03.py - LR-1-001: build the v0.3 LAB CANDIDATE package (a zip) from the chamber: source, tools, tests, contract, the final results, the review material and the adjudication.
Never includes: working folders of Lean runs, mutant copies, the reviewers' junk (tc2, cand_copy, fakeinit, work), caches. Writes package/EDEN-LEAN-RACK-v0.3-LAB-CANDIDATE.zip and a SHA256 manifest inside it.
ASCII only. usage: python -I -B package_v03.py <chamber root>"""
import hashlib
import json
import os
import sys
import zipfile

ROOT = os.path.abspath(sys.argv[1])
OUTDIR = os.path.join(ROOT, "package")
os.makedirs(OUTDIR, exist_ok=True)
ZIP = os.path.join(OUTDIR, "EDEN-LEAN-RACK-v0.3-LAB-CANDIDATE.zip")
SKIP_DIRS = {"__pycache__", "work", "tc2", "cand_copy", "fakeinit", "_lean_out", "mutants", "e2e-work", "corpus-work", "gate-work", "forgery-work", "evaldiff-work-1", "evaldiff-work-4242",
             "evaldiff-work-777", "evaldiff-work-9001", "probe-a", "probe-b", "heavy-probe", "ir-depth-probe", "checker-probe", "lean-v02", "second-opinion", "receipts", "staging"}
SKIP_PREFIX = ("random-work-", "evaldiff-work-")
MAX_FILE = 3 * 1024 * 1024


def keep(path, rel):
    parts = rel.replace("\\", "/").split("/")
    if any(p in SKIP_DIRS or p.startswith(SKIP_PREFIX) for p in parts[:-1]):
        return False
    if parts[-1].endswith((".pyc", ".olean", ".stdout.txt", ".stderr.txt")):
        return False
    if os.path.getsize(path) > MAX_FILE:
        return False
    return True


FILES = []
for top in ("candidate", "tools", "tests", "baseline", "results", "reviews-material"):
    base = os.path.join(ROOT, top)
    if not os.path.isdir(base):
        continue
    for dp, dns, fns in os.walk(base, followlinks=False):
        dns[:] = [d for d in dns if not os.path.islink(os.path.join(dp, d)) and d not in SKIP_DIRS and not d.startswith(SKIP_PREFIX)]
        for fn in fns:
            p = os.path.join(dp, fn)
            rel = os.path.relpath(p, ROOT)
            if os.path.islink(p) or not keep(p, rel):
                continue
            FILES.append((p, rel.replace("\\", "/")))
for fn in ("CONTRACT.md", "CONTRACT.sha256", "RESULTS.md", "README-FIRST.md"):
    p = os.path.join(ROOT, fn)
    if os.path.isfile(p):
        FILES.append((p, fn))
manifest = {}
with zipfile.ZipFile(ZIP, "w", zipfile.ZIP_DEFLATED) as z:
    for p, rel in sorted(set(FILES), key=lambda t: t[1]):
        data = open(p, "rb").read()
        manifest[rel] = hashlib.sha256(data).hexdigest()
        z.writestr(rel, data)
    z.writestr("MANIFEST.sha256.json", json.dumps(manifest, indent=1, sort_keys=True))
size = os.path.getsize(ZIP)
print("package:", ZIP, "| %d files | %.1f MiB | sha256 %s" % (len(manifest), size / 1048576.0, hashlib.sha256(open(ZIP, "rb").read()).hexdigest()))
