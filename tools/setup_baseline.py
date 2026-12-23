"""setup_baseline.py - LR-1-001 step 1. ASCII only. Standard library only.
Copies the v0.2 zip byte-for-byte into baseline/, checks its sha256, extracts it TWICE with a path-safe extractor (baseline/extracted = pristine, never run;
baseline-run/extracted = the copy where v0.2's own scripts are run), verifies every extracted member against the zip's own SHA256SUMS.txt, and writes results/baseline-setup.json.
usage: python -I -B setup_baseline.py <chamber root>"""
import hashlib
import json
import os
import shutil
import sys
import zipfile

ROOT = os.path.abspath(sys.argv[1])
SRC = os.environ.get("LEAN_RACK_V02_ZIP") or sys.exit("LEAN_RACK_V02_ZIP is not set: set it to the full path of EDEN-LEAN-RACK-v0.2-LAB-CANDIDATE.zip")
EXPECT = "61d461da4732fc99dd9233ab61fc722151e05cda68cd91471a8d174c84ebcdfd"


def sha(b):
    return hashlib.sha256(b).hexdigest()


report = {"source": SRC}
raw = open(SRC, "rb").read()
report["zip_sha256"] = sha(raw)
report["zip_bytes"] = len(raw)
report["zip_matches_expected"] = report["zip_sha256"] == EXPECT
if not report["zip_matches_expected"]:
    print("ABORT: the zip is not the one the contract names", report); sys.exit(1)

bdir = os.path.join(ROOT, "baseline")
os.makedirs(bdir, exist_ok=True)
dst_zip = os.path.join(bdir, os.path.basename(SRC))
open(dst_zip, "wb").write(raw)
report["baseline_zip_copy_matches"] = sha(open(dst_zip, "rb").read()) == EXPECT


def safe_extract(zpath, dest):
    z = zipfile.ZipFile(zpath)
    for info in z.infolist():
        name = info.filename
        target = os.path.abspath(os.path.join(dest, name))
        if os.path.isabs(name) or ".." in name.replace("\\", "/").split("/") or not target.startswith(os.path.abspath(dest) + os.sep):
            raise ValueError("unsafe member name: %r" % name)
        if info.is_dir():
            os.makedirs(target, exist_ok=True)
            continue
        os.makedirs(os.path.dirname(target), exist_ok=True)
        open(target, "wb").write(z.read(name))
    return [i.filename for i in z.infolist() if not i.is_dir()]


members = None
for label in ("baseline", "baseline-run"):
    d = os.path.join(ROOT, label, "extracted")
    if os.path.isdir(d):
        shutil.rmtree(d)
    os.makedirs(d)
    members = safe_extract(dst_zip, d)

# verify every member against the package's own SHA256SUMS.txt
pkg = os.path.join(ROOT, "baseline", "extracted", "lean-rack-v02")
sums = {}
for ln in open(os.path.join(pkg, "SHA256SUMS.txt"), "rb").read().decode("utf-8").splitlines():
    if ln.strip():
        h, _, n = ln.partition("  ")
        sums[n.strip()] = h.strip()
rows = []
for n, h in sorted(sums.items()):
    got = sha(open(os.path.join(pkg, n), "rb").read())
    rows.append({"file": n, "claimed": h, "actual": got, "ok": got == h})
report["members"] = members
report["sha256sums_checked"] = rows
report["sha256sums_all_ok"] = all(r["ok"] for r in rows)
report["files_not_listed_in_sums"] = sorted(set(os.path.basename(m) for m in members) - set(sums) - {"SHA256SUMS.txt"})
# the two copies must be identical right now
cmp_ok = True
for n in os.listdir(pkg):
    a = open(os.path.join(pkg, n), "rb").read()
    b = open(os.path.join(ROOT, "baseline-run", "extracted", "lean-rack-v02", n), "rb").read()
    cmp_ok = cmp_ok and a == b
report["pristine_and_run_copy_identical"] = cmp_ok
os.makedirs(os.path.join(ROOT, "results"), exist_ok=True)
open(os.path.join(ROOT, "results", "baseline-setup.json"), "wb").write((json.dumps(report, indent=1) + "\n").encode("ascii", "replace"))
bad = [r for r in rows if not r["ok"]]
print("zip sha256 ok:", report["zip_matches_expected"], "| members:", len(members), "| SHA256SUMS all ok:", report["sha256sums_all_ok"], "| not listed:", report["files_not_listed_in_sums"], "| copies identical:", cmp_ok)
for r in bad:
    print("MISMATCH", r)
