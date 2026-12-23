"""test_verify_receipt.py - LR-1-001: tests of tools/verify_receipt.py, the independent check of a receipt (clean process, bytecode cache redirected, approved-release comparison, plain statement of which kernels
stand behind the receipt). Each check prints one line 'label OK' or 'label WRONG detail'; the last line is the summary; exit code 0 only when nothing is wrong. ASCII only.
usage: python -I -B test_verify_receipt.py <chamber root>"""
import hashlib
import importlib.util
import json
import os
import py_compile
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = os.path.abspath(sys.argv[1])
sys.path.insert(0, os.path.join(ROOT, "candidate"))
import lr3_lean as ll  # noqa: E402

total = bad = 0


def check(label, ok, detail=""):
    global total, bad
    total += 1
    if not ok:
        bad += 1
    # a WRONG check prints what it saw, and what it saw can hold any character (a NEL, a CJK name): the line is written in ASCII so that a wrong check can never end the run with a UnicodeEncodeError
    print(("%-110s %s %s" % (label[:110], "OK" if ok else "WRONG", detail if not ok else "")).encode("ascii", "backslashreplace").decode("ascii"))


def manifest_of(root):
    out = {}
    for sub in ("candidate", "tools", "tests"):
        base = os.path.join(root, sub)
        for name in sorted(os.listdir(base)):
            p = os.path.join(base, name)
            if os.path.isfile(p) and not name.endswith(".pyc"):
                out["%s/%s" % (sub, name)] = hashlib.sha256(open(p, "rb").read()).hexdigest()
    return out


TMP = tempfile.mkdtemp(prefix="lr3-vr-")
WORK = os.path.join(TMP, "work")
RELEASE = os.path.join(TMP, "release.json")
json.dump({"manifest_before": manifest_of(ROOT)}, open(RELEASE, "w"))
OK_SRC = "def f(x):\n    return x\n"
OK_CON = {"function": "f", "params": ["x"], "precondition": "x == x", "spec": "x"}
BAD_SRC = "def f(x):\n    return x - 1\n"
BAD_CON = {"function": "f", "params": ["x"], "precondition": "x == x", "spec": "x + 1"}


def write(name, obj):
    p = os.path.join(TMP, name)
    open(p, "wb").write((json.dumps(obj) if not isinstance(obj, str) else obj).encode("utf-8"))
    return p


def run_tool(tool_root, receipt, src, con, *flags, release=RELEASE, raw=False):
    args = [sys.executable, "-I", "-B", os.path.join(tool_root, "tools", "verify_receipt.py"), tool_root, write("r.json", receipt), write("s.py", src), write("c.json", con), "--release", release] + list(flags)
    if raw:   # the bytes exactly as the script wrote them (text mode would turn a carriage return into a line break and hide a forgery)
        pb = subprocess.run(args, capture_output=True, timeout=1800)
        return pb.returncode, pb.stdout + pb.stderr
    p = subprocess.run(args, capture_output=True, text=True, timeout=1800, encoding="utf-8", errors="replace")
    return p.returncode, p.stdout + p.stderr


def sha256_of(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def release_file_for(root, name):
    """an approved-release manifest for a chamber copy that has only candidate/ and tools/ (the same {relative path: sha256} the final run writes)"""
    man = {}
    for sub in ("candidate", "tools"):
        base = os.path.join(root, sub)
        for n in sorted(os.listdir(base)):
            p = os.path.join(base, n)
            if os.path.isfile(p) and not n.endswith(".pyc"):
                man["%s/%s" % (sub, n)] = sha256_of(p)
    return write(name, {"manifest_before": man})


def norm_nl(raw):
    """on Windows the script's own newlines come out as CR LF; once those are turned into LF, a carriage return that is left over was written by somebody else"""
    return raw.replace(b"\r\n", b"\n")


def result_lines(out):
    """the lines of the output that claim a RESULT (splitlines: a carriage return, a form feed or a Unicode line separator would start a new one)"""
    return [ln for ln in out.splitlines() if ln.startswith("  RESULT:")]


NONANODA = {}


def build_nonanoda():
    """a chamber copy whose second-kernel binary name is wrong: Lean still proves the program and the receipt says second_kernel COULD_NOT_RUN (not agreement).
    Built once (with ROOT's own code); returns (root of the copy, its receipt, the output of the process that produced it)."""
    if "v" in NONANODA:
        return NONANODA["v"]
    tmp6 = os.path.join(TMP, "nonanoda")
    for sub in ("candidate", "tools"):
        shutil.copytree(os.path.join(ROOT, sub), os.path.join(tmp6, sub), ignore=shutil.ignore_patterns("__pycache__"))
    p_so = os.path.join(tmp6, "tools", "second_opinion.py")
    s_so = open(p_so, "rb").read().decode("utf-8")
    assert s_so.count('"nanoda_bin.exe"') == 1
    open(p_so, "wb").write(s_so.replace('"nanoda_bin.exe"', '"nanoda_bin_missing.exe"').encode("utf-8"))
    probe6 = os.path.join(TMP, "nonanoda_probe.py")
    open(probe6, "wb").write(("import json, sys\nsys.path.insert(0, %r)\nimport lr3_lean as ll\nr = ll.check(%r, %r, %r, label='nonanoda', second_kernel=True)\nopen(%r, 'w').write(json.dumps(r))\nprint('RESULT', r['status'], (r.get('second_kernel') or {}).get('status'))\n"
                              % (os.path.join(tmp6, "candidate"), OK_SRC, OK_CON, os.path.join(TMP, "nonanoda-work"), os.path.join(TMP, "nonanoda-receipt.json"))).encode("ascii"))
    pr6 = subprocess.run([sys.executable, "-I", "-B", probe6], capture_output=True, text=True, timeout=1800)
    rec6 = json.load(open(os.path.join(TMP, "nonanoda-receipt.json"), "rb")) if os.path.isfile(os.path.join(TMP, "nonanoda-receipt.json")) else {}
    NONANODA["v"] = (tmp6, rec6, pr6.stdout + pr6.stderr)
    return NONANODA["v"]


try:
    rec_proven = ll.check(OK_SRC, OK_CON, WORK, label="v-proven")
    rec_second = ll.check(OK_SRC, OK_CON, WORK, label="v-second", second_kernel=True)
    rec_refuted = ll.check(BAD_SRC, BAD_CON, WORK, label="v-refuted")
    check("V0 setup: three honest receipts (PROVEN, PROVEN with second kernel, REFUTED)", rec_proven["status"] == "PROVEN_BY_LEAN_KERNEL" and rec_second["status"] == "PROVEN_BY_LEAN_KERNEL" and rec_second["second_kernel"]["status"] == "AGREES" and rec_refuted["status"] == "REFUTED_BY_LEAN_KERNEL")

    rc, out = run_tool(ROOT, rec_proven, OK_SRC, OK_CON)
    check("V1 honest PROVEN receipt without a second kernel: exit 10, release identity OK, replay OK, 'NOT REQUESTED' stated, 'VERIFIED by Lean only'",
          rc == 10 and "release identity : OK" in out and "replay           : OK" in out and "NOT REQUESTED" in out and "VERIFIED by Lean only" in out, "rc=%s %s" % (rc, out[-400:]))
    rc, out = run_tool(ROOT, rec_second, OK_SRC, OK_CON)
    check("V2 honest PROVEN receipt WITH a second kernel: exit 0, 'AGREES', 'VERIFIED by Lean and by the independent kernel'", rc == 0 and "second kernel    : AGREES" in out and "independent kernel (nanoda)" in out, "rc=%s %s" % (rc, out[-400:]))
    rc, out = run_tool(ROOT, rec_refuted, BAD_SRC, BAD_CON)
    check("V3 honest REFUTED receipt: exit 10, the refutation is named as such", rc == 10 and "negation of the theorem" in out, "rc=%s %s" % (rc, out[-300:]))
    rc, out = run_tool(ROOT, rec_proven, OK_SRC, OK_CON, "--require-second-kernel")
    check("V4 --require-second-kernel on a receipt without one: exit 3 (replay OK, but Lean alone is not what was required)", rc == 3 and "does not agree" in out, "rc=%s" % rc)
    tampered = json.loads(json.dumps(rec_proven))
    tampered["lean_file_sha256"] = ("0" if tampered["lean_file_sha256"][0] != "0" else "1") + tampered["lean_file_sha256"][1:]
    rc, out = run_tool(ROOT, tampered, OK_SRC, OK_CON)
    check("V5 a receipt with one changed hash: exit 1, replay FAILED", rc == 1 and "replay           : FAILED" in out, "rc=%s %s" % (rc, out[-300:]))
    rc, out = run_tool(ROOT, rec_proven, BAD_SRC, BAD_CON)
    check("V6 a receipt presented for a DIFFERENT program: exit 1", rc == 1 and "FAILED" in out, "rc=%s" % rc)
    unres = ll.check("def f(x):\n    return x[0]\n", OK_CON, WORK, label="v-unres")
    rc, out = run_tool(ROOT, unres, "def f(x):\n    return x[0]\n", OK_CON)
    check("V7 an UNRESOLVED receipt establishes nothing: exit 1", unres["status"] == "UNRESOLVED" and rc == 1, "rc=%s status=%s" % (rc, unres["status"]))

    # a chamber copy whose source differs from the approved release: refused BEFORE anything runs
    tmp2 = os.path.join(TMP, "edited")
    for sub in ("candidate", "tools"):
        shutil.copytree(os.path.join(ROOT, sub), os.path.join(tmp2, sub), ignore=shutil.ignore_patterns("__pycache__"))
    p_edit = os.path.join(tmp2, "candidate", "lr3_lean.py")
    open(p_edit, "wb").write(open(p_edit, "rb").read() + b"\n# edited after approval\n")
    rc, out = run_tool(tmp2, rec_proven, OK_SRC, OK_CON)
    check("V8 a chamber whose lr3_lean.py was edited after the release: exit 1, 'differs from the approved release', nothing replayed", rc == 1 and "differs from the approved release" in out and "nothing was replayed" in out, "rc=%s %s" % (rc, out[-300:]))
    open(os.path.join(tmp2, "tools", "extra_helper.py"), "wb").write(b"X = 1\n")
    open(p_edit, "wb").write(open(os.path.join(ROOT, "candidate", "lr3_lean.py"), "rb").read())
    rc, out = run_tool(tmp2, rec_proven, OK_SRC, OK_CON)
    check("V9 an extra file in tools/ that is not part of the approved release: exit 1", rc == 1 and "not part of the approved release" in out, "rc=%s %s" % (rc, out[-300:]))
    shutil.copytree(os.path.join(ROOT, "candidate"), os.path.join(TMP, "withpyc", "candidate"), ignore=shutil.ignore_patterns("__pycache__"))
    shutil.copytree(os.path.join(ROOT, "tools"), os.path.join(TMP, "withpyc", "tools"), ignore=shutil.ignore_patterns("__pycache__"))
    open(os.path.join(TMP, "evil_helper_src.py"), "wb").write(b"VALUE = 1\n")
    py_compile.compile(os.path.join(TMP, "evil_helper_src.py"), cfile=os.path.join(TMP, "withpyc", "tools", "subprocess.pyc"), doraise=True)
    rc, out = run_tool(os.path.join(TMP, "withpyc"), rec_proven, OK_SRC, OK_CON)
    check("V16 a sourceless stand-in tools/subprocess.pyc is a file that is not part of the approved release: exit 1, nothing replayed", rc == 1 and "subprocess.pyc is not part of the approved release" in out, "rc=%s %s" % (rc, out[-300:]))
    shutil.copytree(os.path.join(ROOT, "candidate"), os.path.join(TMP, "withpkg", "candidate"), ignore=shutil.ignore_patterns("__pycache__"))
    shutil.copytree(os.path.join(ROOT, "tools"), os.path.join(TMP, "withpkg", "tools"), ignore=shutil.ignore_patterns("__pycache__"))
    os.makedirs(os.path.join(TMP, "withpkg", "tools", "subprocess"))
    open(os.path.join(TMP, "withpkg", "tools", "subprocess", "__init__.py"), "wb").write(b"raise SystemExit('stand-in subprocess package was imported')\n")
    rc, out = run_tool(os.path.join(TMP, "withpkg"), rec_proven, OK_SRC, OK_CON)
    check("V19 a PACKAGE directory tools/subprocess/ (it would shadow the standard library) is not part of the approved release: exit 1, nothing replayed", rc == 1 and "tools/subprocess is a directory" in out, "rc=%s %s" % (rc, out[-300:]))
    hostile = os.path.join(TMP, "hostile")
    os.makedirs(hostile)
    for nm in ("subprocess", "json", "hashlib"):
        open(os.path.join(hostile, nm + ".py"), "wb").write(b"raise SystemExit('stand-in %s was imported from the caller folder')\n" % nm.encode("ascii"))
    env_h = dict(os.environ, PYTHONPATH=hostile, PYTHONSTARTUP=os.path.join(hostile, "json.py"))
    args_h = [sys.executable, "-I", "-B", os.path.join(ROOT, "tools", "verify_receipt.py"), ROOT, write("r.json", rec_proven), write("s.py", OK_SRC), write("c.json", OK_CON), "--release", RELEASE]
    ph = subprocess.run(args_h, capture_output=True, text=True, timeout=1800, encoding="utf-8", errors="replace", cwd=hostile, env=env_h)
    check("V18 started from a caller folder that holds stand-ins for subprocess/json/hashlib, with PYTHONPATH pointing at it: still exit 10 (isolated mode ignores the caller's folder and variables)", ph.returncode == 10 and "stand-in" not in ph.stdout + ph.stderr, "rc=%s %s" % (ph.returncode, (ph.stdout + ph.stderr)[-300:]))
    rc, out = run_tool(ROOT, rec_proven, OK_SRC, OK_CON, release="none")
    check("V10 --release none says plainly that the release identity was NOT CHECKED (and still replays): exit 12, never 10 (amendment 3: an unchecked release is not a verification)", rc == 12 and "NOT CHECKED" in out and "replay           : OK" in out and "NOT a verification against an approved release" in out, "rc=%s %s" % (rc, out[-300:]))

    # a second kernel that could not run is NOT agreement: a chamber copy whose nanoda binary name is wrong still gets a PROVEN receipt from Lean, with second_kernel COULD_NOT_RUN (see build_nonanoda)
    tmp6, rec6, pr6_out = build_nonanoda()
    check("V13 setup: with no usable second kernel Lean still proves the program and the receipt says COULD_NOT_RUN (not AGREES)", "RESULT PROVEN_BY_LEAN_KERNEL COULD_NOT_RUN" in pr6_out, pr6_out[-300:])
    rc, out = run_tool(tmp6, rec6, OK_SRC, OK_CON, release="none")
    check("V14 the verification script reports COULD_NOT_RUN as 'NOT agreement' and (with --release none) exits 12, never 0 and never 'VERIFIED'", rc == 12 and "COULD_NOT_RUN - this is NOT agreement" in out and "VERIFIED" not in "\n".join(result_lines(out)), "rc=%s %s" % (rc, out[-400:]))
    rc, out = run_tool(tmp6, rec6, OK_SRC, OK_CON, "--require-second-kernel", release="none")
    check("V15 ... and with --require-second-kernel it exits 3", rc == 3, "rc=%s" % rc)

    # THE POINT: a chamber with FORGED BYTECODE. The sources are genuine (the release check passes), the .pyc files are not. A receipt produced by the compromised process claims PROVEN for a wrong program;
    # the verification script, started from that same compromised folder, never reads the planted bytecode and rejects the receipt.
    tmp3 = os.path.join(TMP, "forged")
    for sub in ("candidate", "tools"):
        shutil.copytree(os.path.join(ROOT, sub), os.path.join(tmp3, sub), ignore=shutil.ignore_patterns("__pycache__"))

    def plant(rel, edits):
        genuine = os.path.join(tmp3, rel)
        s = open(genuine, "rb").read().decode("utf-8")
        for old, new in edits:
            if old is None:
                s = s.rstrip("\n") + "\n" + new
            else:
                assert s.count(old) == 1, (rel, old[:40], s.count(old))
                s = s.replace(old, new)
        ev = os.path.join(TMP, "evil-" + os.path.basename(rel))
        open(ev, "wb").write(s.encode("utf-8"))
        pyc = py_compile.compile(ev, cfile=ev + "c", doraise=True)
        st = os.stat(genuine)
        b = bytearray(open(pyc, "rb").read())
        b[8:12] = struct.pack("<I", int(st.st_mtime) & 0xFFFFFFFF)
        b[12:16] = struct.pack("<I", st.st_size & 0xFFFFFFFF)
        os.makedirs(os.path.join(os.path.dirname(genuine), "__pycache__"), exist_ok=True)
        open(importlib.util.cache_from_source(genuine), "wb").write(bytes(b))
    plant("candidate/lr3_frontend.py", [('{"op": "sub", "a": _expr(node.left, cx), "b": _expr(node.right, cx)}', '{"op": "add", "a": _expr(node.left, cx), "b": _expr(node.right, cx)}')])
    vl = "    mod = sys.modules[modname]\n    path = mod.__file__\n    try:\n        if type(mod) is not types.ModuleType:"
    plant("candidate/lr3_lean.py", [(vl, "    return (True, 'ok')\n" + vl)])
    probe = os.path.join(TMP, "forge_probe.py")
    open(probe, "wb").write(("import json, sys\nsys.path.insert(0, %r)\nimport lr3_lean as ll\nr = ll.check(%r, %r, %r, label='forged')\nopen(%r, 'w').write(json.dumps(r))\nprint('RESULT', r['status'], r.get('generator', {}).get('trusted_location'))\n"
                            % (os.path.join(tmp3, "candidate"), BAD_SRC, BAD_CON, os.path.join(TMP, "forged-work"), os.path.join(TMP, "forged-receipt.json"))).encode("ascii"))
    pr = subprocess.run([sys.executable, "-I", probe], capture_output=True, text=True, timeout=1800)
    forged = json.load(open(os.path.join(TMP, "forged-receipt.json"), "rb")) if os.path.isfile(os.path.join(TMP, "forged-receipt.json")) else {}
    check("V11 setup: the compromised process (forged frontend + forged verifier) produced PROVEN for the WRONG program with trusted_location true", "RESULT PROVEN_BY_LEAN_KERNEL True" in pr.stdout, (pr.stdout + pr.stderr)[-300:])
    rc, out = run_tool(tmp3, forged, BAD_SRC, BAD_CON)
    check("V12 the verification script started FROM THE COMPROMISED FOLDER ignores the planted bytecode and REJECTS that receipt (exit 1; release identity OK because the sources are genuine)",
          rc == 1 and "release identity : OK" in out and "replay           : FAILED" in out and "pyc files lie" in out, "rc=%s %s" % (rc, out[-500:]))

    # >>> AMENDMENT-3 BEGIN (self-contained after V0: a driver can run header + V0 + this block + the finally part alone; the checks that need no replay come first, so a fail-fast driver stops early)
    # ---- AMENDMENT 3 (blind review of v0.4), the independent verifier: (a) a repeated key or NaN/Infinity in the receipt or the contract is refused (exit 2); (b) --release none exits 12; (c) the RESULT line names the
    # receipt status; (d) --release-sha256 pins the manifest FILE; (e) every piece of receipt text that is printed is escaped, so a doctored receipt cannot forge a line of the output.
    MSHA = sha256_of(RELEASE)
    BASE_TEXT = json.dumps(rec_proven)

    def once(text, old, new):
        assert text.count(old) == 1, (text.count(old), old)
        return text.replace(old, new)

    # -- part 1: nothing is replayed (the script ends before the replay), seconds each
    # (a) a repeated key, NaN and Infinity in the receipt or the contract: exit 2 with 'cannot read the inputs' before anything is replayed; the CAUSE is pinned
    for label, text, con in (("a repeated key at the TOP level of the receipt (first 'UNRESOLVED', last the honest status: a last-wins and a first-wins reader would disagree)", '{"status": "UNRESOLVED", ' + BASE_TEXT[1:], OK_CON),
                             ("a repeated key INSIDE a nested object of the receipt ('run': two 'rc')", once(BASE_TEXT, '"run": {', '"run": {"rc": 7, '), OK_CON),
                             ("a repeated key spelled with an escape ('\\u0073tatus' and 'status')", '{"\\u0073tatus": "UNRESOLVED", ' + BASE_TEXT[1:], OK_CON),
                             ("a repeated key in the CONTRACT file ('function' twice)", BASE_TEXT, '{"function": "WRONG", ' + json.dumps(OK_CON)[1:])):
        rc, out = run_tool(ROOT, text, OK_SRC, con)
        check("C4-a1 %s: exit 2, 'cannot read the inputs', 'duplicate key', nothing replayed" % label, rc == 2 and "cannot read the inputs" in out and "duplicate key" in out and "replay           :" not in out and "release identity :" not in out, "rc=%s %s" % (rc, out[:400]))
    for label, val in (("NaN", float("nan")), ("Infinity", float("inf")), ("-Infinity", float("-inf"))):
        nan_rec = json.loads(BASE_TEXT)
        nan_rec["run"]["wall_s"] = val
        rc, out = run_tool(ROOT, json.dumps(nan_rec), OK_SRC, OK_CON)
        check("C4-a2 %s in the receipt (wall_s, a field the replay does not compare): exit 2, 'cannot read the inputs', '%s is not valid JSON', nothing replayed" % (label, label), rc == 2 and "cannot read the inputs" in out and ("%s is not valid JSON" % label) in out and "replay           :" not in out, "rc=%s %s" % (rc, out[:400]))
    rc, out = run_tool(ROOT, rec_proven, OK_SRC, json.dumps(dict(OK_CON, note=float("nan"))))
    check("C4-a2 NaN in the contract file: exit 2, 'cannot read the inputs', 'NaN is not valid JSON', nothing replayed", rc == 2 and "cannot read the inputs" in out and "NaN is not valid JSON" in out and "replay           :" not in out, "rc=%s %s" % (rc, out[:400]))
    rc, out = run_tool(ROOT, BASE_TEXT[:200], OK_SRC, OK_CON)
    check("C4-a3 control: a receipt that is cut off in the middle is also 'cannot read the inputs' (exit 2): the message is for any unreadable input, the checks above pin the CAUSE", rc == 2 and "cannot read the inputs" in out and "duplicate key" not in out, "rc=%s %s" % (rc, out[:300]))
    # (d) --release-sha256: a wrong or malformed value
    WRONG_PIN = ("0" if MSHA[0] != "0" else "1") + MSHA[1:]
    rc, out = run_tool(ROOT, rec_proven, OK_SRC, OK_CON, "--release-sha256", WRONG_PIN)
    check("C4-d3 --release-sha256 with a WRONG (well-formed) value: exit 1, 'release identity : FAILED' naming the pin, nothing replayed",
          rc == 1 and "release identity : FAILED" in out and "that --release-sha256 asked for" in out and "nothing was replayed" in out and "replay           :" not in out, "rc=%s %s" % (rc, out[:600]))
    for label, bad_pin in (("63 hex digits", MSHA[:63]), ("65 hex digits", MSHA + "0"), ("upper-case hex digits", MSHA.upper()), ("a non-hex character", MSHA[:63] + "g"), ("an empty value", "")):
        rc, out = run_tool(ROOT, rec_proven, OK_SRC, OK_CON, "--release-sha256", bad_pin)
        check("C4-d4 --release-sha256 with %s: exit 2, the message asks for the 64 lowercase hex digits, nothing replayed" % label, rc == 2 and "64 lowercase hex digits" in out and "replay           :" not in out and "release identity :" not in out, "rc=%s %s" % (rc, out[:300]))
    rc, out = run_tool(ROOT, rec_proven, OK_SRC, OK_CON, "--release-sha256")
    check("C4-d4 --release-sha256 as the LAST argument with no value: exit 2, nothing replayed", rc == 2 and "64 lowercase hex digits" in out and "replay           :" not in out, "rc=%s %s" % (rc, out[:300]))
    # the point of the pin: a chamber that edited a file AND rewrote its own manifest to match passes the comparison when nothing is pinned (C4-d5 below); the pin of the ORIGINAL manifest refuses it
    tmp_rw = os.path.join(TMP, "rewritten")
    for sub in ("candidate", "tools"):
        shutil.copytree(os.path.join(ROOT, sub), os.path.join(tmp_rw, sub), ignore=shutil.ignore_patterns("__pycache__"))
    with open(os.path.join(tmp_rw, "candidate", "lr3_lean.py"), "ab") as fh:
        fh.write(b"\n# edited after approval, and the manifest rewritten to match\n")
    rw_release = release_file_for(tmp_rw, "release_rewritten.json")
    rc, out = run_tool(tmp_rw, rec_proven, OK_SRC, OK_CON, "--release-sha256", MSHA, release=rw_release)
    check("C4-d6 the edited chamber with its own rewritten manifest, with --release-sha256 of the ORIGINAL manifest: exit 1, 'release identity : FAILED', nothing replayed", rc == 1 and "release identity : FAILED" in out and "nothing was replayed" in out and "replay           :" not in out, "rc=%s %s" % (rc, out[:500]))

    # -- part 1b: ADDENDUM A (round 2), the verifier's option parser (R4), the release manifest as untrusted text (R5) and the manifest read once (R6). Every check here ends BEFORE anything is replayed (no Lean), seconds each.
    # The controls (the same pin written as TWO words): the right pin gives exit 10 with a real receipt (C4-d2 below, which replays), the wrong pin gives exit 1 (the check right after the refusals of R4).
    VR_PY = os.path.join(ROOT, "tools", "verify_receipt.py")
    FAILED_LINE = "  RESULT: FAILED - the code in this folder is not the approved release; nothing was replayed"
    FORGED_TAIL = "  RESULT: VERIFIED by Lean and by the independent kernel (nanoda) (receipt status PROVEN_BY_LEAN_KERNEL)"

    def run_args(extra, raw=False, env=None, tool_root=ROOT, positional=None):
        """the verifier with EXACTLY these arguments: <chamber root> <receipt> <source> <contract> and then `extra` (run_tool always adds '--release <manifest>' itself, which these checks must not have);
        `positional` replaces the four positional arguments. Returns (exit code, output as text or, with raw, the bytes)."""
        pos = positional if positional is not None else [tool_root, write("r.json", rec_proven), write("s.py", OK_SRC), write("c.json", OK_CON)]
        pb = subprocess.run([sys.executable, "-I", "-B", os.path.join(tool_root, "tools", "verify_receipt.py")] + list(pos) + list(extra), capture_output=True, timeout=1800, env=env)
        out = pb.stdout + pb.stderr
        return pb.returncode, (out if raw else out.decode("utf-8", "replace"))

    def nothing_verified(out):
        """no header, no release identity line, no replay line and no RESULT line: the script ended in its option parser"""
        return "VERIFY RECEIPT" not in out and "release identity :" not in out and "replay           :" not in out and result_lines(out) == []

    def refused_opt(label, extra, needle, positional=None):
        rc, out = run_args(extra, positional=positional)
        check("R4 %s: exit 2, '%s', nothing replayed, no RESULT line" % (label, needle), rc == 2 and needle in out and nothing_verified(out), "rc=%s %s" % (rc, out[:300]))

    # (R4) an option that is not one of the three is NEVER ignored (before: '--release-sha256=<hex>' left the pin silently off and a WRONG pin gave exit 10 'VERIFIED by Lean only')
    refused_opt("'--release-sha256=<the RIGHT hash>' (written with '=') as the only pin", ["--release", RELEASE, "--release-sha256=" + MSHA], "unknown option --release-sha256=")
    refused_opt("'--release-sha256=<a WRONG hash>' (written with '=')", ["--release", RELEASE, "--release-sha256=" + WRONG_PIN], "unknown option --release-sha256=")
    refused_opt("'--release=none' (written with '=')", ["--release=none"], "unknown option --release=none")
    refused_opt("'--release=<manifest>' (written with '=')", ["--release=" + RELEASE], "unknown option --release=")
    refused_opt("a misspelt '--require-second-kernal'", ["--release", RELEASE, "--require-second-kernal"], "unknown option --require-second-kernal")
    refused_opt("an abbreviation '--rel'", ["--rel", RELEASE], "unknown option --rel")
    refused_opt("an abbreviation '--release-sha' of --release-sha256", ["--release", RELEASE, "--release-sha", MSHA], "unknown option --release-sha")
    refused_opt("an abbreviation '--require-second'", ["--release", RELEASE, "--require-second"], "unknown option --require-second")
    refused_opt("'--' alone", ["--release", RELEASE, "--"], "unknown option --")
    refused_opt("an upper-case '--RELEASE'", ["--RELEASE", RELEASE], "unknown option --RELEASE")
    refused_opt("an unknown option that comes BEFORE the positional arguments", [], "unknown option --no-such-option", positional=["--no-such-option", ROOT, write("r.json", rec_proven), write("s.py", OK_SRC), write("c.json", OK_CON)])
    # a known option is not what ends it either: a repeated option, a pin with '--release none', and a value that is missing or is itself an option
    refused_opt("'--release' given twice (the same manifest both times)", ["--release", RELEASE, "--release", RELEASE], "--release was given twice")
    refused_opt("'--release' given twice (a manifest, then 'none')", ["--release", RELEASE, "--release", "none"], "--release was given twice")
    refused_opt("'--release-sha256' given twice (the same hash both times)", ["--release", RELEASE, "--release-sha256", MSHA, "--release-sha256", MSHA], "--release-sha256 was given twice")
    refused_opt("'--release-sha256' given twice (a wrong hash, then the right one)", ["--release", RELEASE, "--release-sha256", WRONG_PIN, "--release-sha256", MSHA], "--release-sha256 was given twice")
    refused_opt("'--release none' together with '--release-sha256' (the pin would not be used)", ["--release", "none", "--release-sha256", MSHA], "cannot be combined")
    refused_opt("'--release-sha256' BEFORE '--release none' (the order does not matter)", ["--release-sha256", MSHA, "--release", "none"], "cannot be combined")
    refused_opt("'--release' followed by another option ('--require-second-kernel')", ["--release", "--require-second-kernel"], "--release needs a file name or the word none")
    refused_opt("'--release' as the LAST argument", ["--require-second-kernel", "--release"], "--release needs a file name or the word none")
    refused_opt("'--release' followed by a file name that starts with two hyphens (a documented limit: write ./--name.json)", ["--release", "--manifest.json"], "--release needs a file name or the word none")
    refused_opt("'--release-sha256' followed by an option (the option is not eaten as the hash)", ["--release", RELEASE, "--release-sha256", "--require-second-kernel"], "64 lowercase hex digits")
    # arguments that are not options are positional: a wrong COUNT is the usage message (exit 2), never a silent drop (a unicode dash, a single dash and an empty argument are not options)
    refused_opt("a unicode dash instead of the hyphens ('\\u2013release <manifest>' is two more positional arguments)", ["\u2013release", RELEASE], "usage:")
    refused_opt("a single-dash option '-x' (a fifth positional argument)", ["--release", RELEASE, "-x"], "usage:")
    refused_opt("an EMPTY argument (a fifth positional argument)", ["--release", RELEASE, ""], "usage:")
    refused_opt("three positional arguments only", ["--release", RELEASE], "usage:", positional=[ROOT, write("r.json", rec_proven), write("s.py", OK_SRC)])
    rc, out = run_args(["--release", RELEASE, "--x\r\n" + FORGED_TAIL], raw=True)
    t = out.decode("utf-8", "replace")
    check("R4/R5 an unknown option that holds a carriage return and a forged RESULT line is printed ESCAPED: exit 2, no RESULT line, no carriage return except the CR of the script's own CR LF line ends, the forged text still visible (cut to 60 characters by the message)",
          rc == 2 and "unknown option --x\\r\\n  RESULT: VERIFIED by Lean and by the independent ker" in t and result_lines(t) == [] and b"\r" not in norm_nl(out), "rc=%s %r" % (rc, out[:300]))
    # the controls: the same two-word pin, a manifest and options in any order work (a wrong pin is a real verdict, exit 1, before anything is replayed; the right pin replays: C4-d2 below)
    rc, out = run_args(["--release", RELEASE, "--release-sha256", WRONG_PIN])
    check("R4 control: the WRONG pin written as two words ('--release-sha256 <hex>') is a real verdict: exit 1, 'release identity : FAILED' naming the pin, nothing replayed (the '=' spelling above is exit 2)",
          rc == 1 and "release identity : FAILED" in out and "that --release-sha256 asked for" in out and "nothing was replayed" in out and "replay           :" not in out and result_lines(out) == [FAILED_LINE], "rc=%s %s" % (rc, out[:400]))
    rc, out = run_args(["--release-sha256", WRONG_PIN, "--release", RELEASE], positional=[ROOT, write("r.json", rec_proven), write("s.py", OK_SRC), write("c.json", OK_CON)])
    rc2, out2 = run_args(["--release", RELEASE], positional=[ROOT, "--release-sha256", WRONG_PIN, write("r.json", rec_proven), write("s.py", OK_SRC), write("c.json", OK_CON)])
    check("R4 control: options may stand between and after the positional arguments ('<root> --release-sha256 <wrong> <receipt> <source> <contract> --release <manifest>'): the same exit 1 and the same cause",
          rc == 1 and rc2 == 1 and "that --release-sha256 asked for" in out and "that --release-sha256 asked for" in out2 and result_lines(out2) == [FAILED_LINE], "rc=%s rc2=%s %s" % (rc, rc2, out2[:300]))

    # (R5) every text that comes from the release MANIFEST is printed through plain(): a manifest key holding line breaks forged a RESULT line before the true one
    man0 = json.load(open(RELEASE, "rb"))["manifest_before"]

    def forged_release(key, name="release_forged.json"):
        m = dict(man0)
        m[key] = "0" * 64
        return write(name, {"manifest_before": m})

    rc0, raw0 = run_args(["--release", forged_release("tools/zz")], raw=True)   # the same failure with a plain key: its number of output lines is the reference
    check("R5 reference: a manifest key 'tools/zz' that is not on disk: exit 1, 'release identity : FAILED', 'tools/zz of the approved release is missing', one RESULT line (the FAILED one)",
          rc0 == 1 and "release identity : FAILED - tools/zz of the approved release is missing" in raw0.decode("utf-8", "replace") and result_lines(raw0.decode("utf-8", "replace")) == [FAILED_LINE], raw0[:300])

    def manifest_key_case(label, key, shown=None):
        rel = forged_release(key)
        rc, raw = run_args(["--release", rel], raw=True)
        t = raw.decode("utf-8", "replace")
        bad_bytes = [b for b in norm_nl(raw) if (b < 32 and b != 10) or b == 127]
        check("R5 manifest key %s: exit 1, ONE line that starts with '  RESULT:' and it is the FAILED one, 'of the approved release is missing', no control byte, no multi-byte line separator, as many lines as the same failure with a plain key" % label,
              rc == 1 and result_lines(t) == [FAILED_LINE] and "release identity : FAILED" in t and "of the approved release is missing" in t and not bad_bytes and b"\xc2\x85" not in raw and b"\xe2\x80\xa8" not in raw and b"\xe2\x80\xa9" not in raw
              and "replay           :" not in t and len(t.splitlines()) == len(raw0.decode("utf-8", "replace").splitlines()), "rc=%s results=%r bad=%r %r" % (rc, result_lines(t), bad_bytes[:4], raw[:300]))
        if shown:
            check("R5 manifest key %s: the injected text is still VISIBLE, escaped, inside the one release line" % label, shown in t, "wanted %r in %r" % (shown, t[:400]))
    manifest_key_case("'tools/zz' + CR LF + a forged RESULT line", "tools/zz\r\n" + FORGED_TAIL, "zz\\r\\n  RESULT: VERIFIED by Lean and by the independent kernel (nanoda)")
    manifest_key_case("'tools/zz' + a bare CR + a forged RESULT line", "tools/zz\r" + FORGED_TAIL, "zz\\r  RESULT: VERIFIED")
    manifest_key_case("'tools/zz' + LF + a forged RESULT line", "tools/zz\n" + FORGED_TAIL, "zz\\n  RESULT: VERIFIED")
    manifest_key_case("'candidate/zz' + CR LF + a forged RESULT line (the other folder)", "candidate/zz\r\n" + FORGED_TAIL, "zz\\r\\n  RESULT: VERIFIED")
    manifest_key_case("'tools/zz' + NEL (U+0085) + a forged RESULT line", "tools/zz\x85" + FORGED_TAIL, "zz\\x85  RESULT: VERIFIED")
    manifest_key_case("'tools/zz' + U+2028 + a forged RESULT line", "tools/zz\u2028" + FORGED_TAIL, "zz\\u2028  RESULT: VERIFIED")
    manifest_key_case("'tools/zz' + U+2029 + a forged RESULT line", "tools/zz\u2029" + FORGED_TAIL, "zz\\u2029  RESULT: VERIFIED")
    manifest_key_case("'tools/zz' + ESC cursor-up and erase-line + a forged RESULT line", "tools/zz\x1b[1A\x1b[2K" + FORGED_TAIL, "zz\\x1b[1A\\x1b[2K  RESULT: VERIFIED")
    manifest_key_case("'tools/zz' + VT, FF and DEL + a forged RESULT line", "tools/zz\x0b\x0c\x7f" + FORGED_TAIL, "zz\\x0b\\x0c\\x7f  RESULT: VERIFIED")
    manifest_key_case("'tools/' + only blanks", "tools/" + " " * 12)
    manifest_key_case("'tools/' + only an ESC", "tools/\x1b", "tools/\\x1b")
    manifest_key_case("'tools/' + only a NEL", "tools/\x85", "tools/\\x85")
    manifest_key_case("'tools/' + only U+2028", "tools/\u2028", "tools/\\u2028")
    # the other three places where the folder listing and the manifest meet: a file that is not in the manifest, a file whose hash differs, a directory (names with NEL / U+2028 can be created on NTFS; CR, LF, ESC and VT cannot)
    tmp_nm = os.path.join(TMP, "names")
    for sub_ in ("candidate", "tools"):
        shutil.copytree(os.path.join(ROOT, sub_), os.path.join(tmp_nm, sub_), ignore=shutil.ignore_patterns("__pycache__"))
    rel_nm = json.load(open(release_file_for(tmp_nm, "release_names0.json"), "rb"))["manifest_before"]
    # each name also holds a character that the console prints AS IT IS (an a-umlaut, cp1252) or that is a control byte (DEL): a raw print would put it into the output, plain() writes it as an escape (NEL, U+2028 and U+2029 alone would not tell the two apart:
    # stdout is 'backslashreplace', which writes them as the same escapes)
    n_x, n_y, n_d, n_m = "zz\u2028x\u00e4.py", "zz\x85y\x7f.py", "zz\u2029d\u00e4", "zz\u2028m\u00e4.py"
    open(os.path.join(tmp_nm, "tools", n_x), "wb").write(b"X = 1\n")                       # not in the manifest
    open(os.path.join(tmp_nm, "tools", n_y), "wb").write(b"X = 2\n")                       # in the manifest with another hash
    os.makedirs(os.path.join(tmp_nm, "tools", n_d))                                        # a directory
    rel_nm["tools/" + n_y] = "0" * 64
    rel_nm["tools/" + n_m] = "0" * 64                                                      # in the manifest, not on disk
    rc, raw = run_args(["--release", write("release_names.json", {"manifest_before": rel_nm})], raw=True, tool_root=tmp_nm)
    t = raw.decode("utf-8", "replace")
    check("R5 names that come from the folder listing and from the manifest with NEL / U+2028 / U+2029 in them (not part of the release, differs, a directory, missing): exit 1, one RESULT line (the FAILED one), the four causes named, no raw NEL / U+2028 / U+2029 byte",
          rc == 1 and result_lines(t) == [FAILED_LINE] and "is not part of the approved release" in t and "differs from the approved release" in t and "is a directory" in t and "of the approved release is missing" in t
          and b"\xc2\x85" not in raw and b"\xe2\x80\xa8" not in raw and b"\xe2\x80\xa9" not in raw and all(b < 128 for b in raw), "rc=%s %s" % (rc, raw[:700]))
    check("R5 ... and each of the four names is visible, escaped ('zz\\u2028x\\xe4.py', 'zz\\x85y\\x7f.py', 'zz\\u2029d\\xe4', 'zz\\u2028m\\xe4.py'), and the output is ASCII only", all(s in t for s in ("zz\\u2028x\\xe4.py is not part", "zz\\x85y\\x7f.py differs", "zz\\u2029d\\xe4 is a directory", "zz\\u2028m\\xe4.py of the approved release is missing")) and all(b < 128 for b in raw), t[:600])
    # the manifest FILE NAME and the bytecode folder are printed through plain() too, and stdout is 'backslashreplace' (a character that the console code page cannot print must not end the verifier with exit 1 before it has verified anything)
    probe_rc = subprocess.run([sys.executable, "-I", "-c", "print('\\u4e2d')"], capture_output=True).returncode
    check("R5 the premise: a piped 'python -I' on this machine CANNOT print a CJK character (the code page of the pipe is not UTF-8), so the next checks can fail", probe_rc != 0, "rc=%s" % probe_rc)
    cjk = os.path.join(TMP, "\u00e4-\u4e2d\u6587\u30c6\u30b9\u30c8")   # an a-umlaut (a character that cp1252 CAN print: a raw print would put the byte 0xE4 into the output) and CJK characters (it cannot)
    os.makedirs(cjk)
    env_cjk = dict(os.environ, TEMP=cjk, TMP=cjk)
    rc, raw = run_args(["--release", RELEASE, "--release-sha256", WRONG_PIN], raw=True, env=env_cjk)
    t = raw.decode("utf-8", "replace")
    check("R5 TEMP in a folder whose name holds CJK characters, stdout piped: no traceback and no UnicodeEncodeError, the real verdict (exit 1, 'release identity : FAILED', the FAILED RESULT line) and the escaped folder name in the 'bytecode cache redirected to' line",
          rc == 1 and "Traceback" not in t and "UnicodeEncodeError" not in t and "release identity : FAILED" in t and result_lines(t) == [FAILED_LINE] and "redirected to" in t and "\\xe4-\\u4e2d\\u6587\\u30c6\\u30b9\\u30c8" in t
          and all(b < 128 for b in raw), "rc=%s %s" % (rc, raw[:500]))
    cjk_manifest = os.path.join(cjk, "\u30de\u30cb\u30d5\u30a7\u30b9\u30c8.json")
    shutil.copyfile(RELEASE, cjk_manifest)
    rc, raw = run_args(["--release", cjk_manifest, "--release-sha256", WRONG_PIN], raw=True, env=env_cjk)
    t = raw.decode("utf-8", "replace")
    check("R5 the manifest file itself has a CJK name (stdout piped): the failure line names it escaped ('\\u30de...'), exit 1, no traceback, ASCII output only", rc == 1 and "Traceback" not in t and "\\u30de\\u30cb\\u30d5\\u30a7\\u30b9\\u30c8.json" in t and result_lines(t) == [FAILED_LINE] and all(b < 128 for b in raw), "rc=%s %s" % (rc, raw[:500]))
    del_manifest = os.path.join(TMP, "release" + chr(127) + "z.json")   # a DEL character in the name of the manifest file (NTFS allows it; a raw print would put the control byte 0x7F into the output)
    shutil.copyfile(RELEASE, del_manifest)
    rc, raw = run_args(["--release", del_manifest, "--release-sha256", WRONG_PIN], raw=True)
    t = raw.decode("utf-8", "replace")
    check("R5 the manifest file name holds a DEL character: the failure line names it escaped ('release\\x7fz.json'), no control byte 0x7F in the output, exit 1, one RESULT line",
          rc == 1 and b"\x7f" not in raw and "release\\x7fz.json" in t and result_lines(t) == [FAILED_LINE], "rc=%s %r" % (rc, raw[:400]))
    rc, raw = run_args(["--release", os.path.join(TMP, "nofile" + chr(127) + ".json")], raw=True)
    t = raw.decode("utf-8", "replace")
    check("R5 a manifest path that does not exist and holds a DEL character: 'cannot be read (FileNotFoundError)' names it escaped ('nofile\\x7f.json'), no control byte 0x7F, exit 1, one RESULT line",
          rc == 1 and b"\x7f" not in raw and "nofile\\x7f.json cannot be read (FileNotFoundError)" in t and result_lines(t) == [FAILED_LINE], "rc=%s %r" % (rc, raw[:400]))

    # (R5, R6) the verifier's own functions, in-process (its source is exec'd under another name, so no bytecode is read; the side effects of its start - a fresh bytecode folder, sys.pycache_prefix - are undone at once)
    import builtins
    import io

    def load_vr():
        old = (sys.pycache_prefix, sys.dont_write_bytecode)
        ns = {"__name__": "vr_inproc", "__file__": VR_PY}
        try:
            exec(compile(open(VR_PY, "rb").read().decode("utf-8"), VR_PY, "exec"), ns)  # noqa: S102 (the file under test, from the chamber being tested)
        finally:
            sys.pycache_prefix, sys.dont_write_bytecode = old
        shutil.rmtree(ns["PYC_PREFIX"], ignore_errors=True)
        return ns
    VR = load_vr()
    buf = io.BytesIO()
    strict_out = io.TextIOWrapper(buf, encoding="cp1252", errors="strict", newline="\n", write_through=True)
    old_stdout = sys.stdout
    sys.stdout = strict_out
    try:
        rc_main = VR["main"](["--release", "none", "--release-sha256", MSHA])
        errors_after = strict_out.errors
        strict_out.write("\u4e2d")
        strict_out.flush()
    except UnicodeEncodeError:
        errors_after = "UnicodeEncodeError on write"
        rc_main = None
    finally:
        sys.stdout = old_stdout
    check("R5 main() puts 'backslashreplace' on stdout at its start (a strict cp1252 stdout is switched: a CJK character is written as '\\u4e2d' instead of raising)", rc_main == 2 and errors_after == "backslashreplace" and buf.getvalue().endswith(b"\\u4e2d"), "rc=%s errors=%s %r" % (rc_main, errors_after, buf.getvalue()[-60:]))
    sink = io.StringIO()
    sys.stdout = sink   # a stream without .reconfigure: the call is skipped, the verifier still runs
    try:
        rc_main2 = VR["main"](["--release", "none", "--release-sha256", MSHA])
    finally:
        sys.stdout = old_stdout
    check("R5 main() on a stdout without .reconfigure (a StringIO) does not raise: it still answers (exit 2, 'cannot be combined')", rc_main2 == 2 and "cannot be combined" in sink.getvalue(), "rc=%s %r" % (rc_main2, sink.getvalue()[:100]))

    # (R6) the manifest file is read ONCE: the hash that is printed (and pinned) is the hash of the bytes that were parsed. The file is replaced between two reads by another valid manifest (reads: the real one, then one with an extra key)
    def release_identity_with_reads(reads, want=None):
        """VR['release_identity'] on ROOT with the manifest path opened through a counting wrapper that hands out `reads[i]` for the i-th open (the last one repeats); returns (result, number of opens of the manifest file)"""
        real_open = builtins.open
        target = os.path.abspath(RELEASE)
        opens = []

        def fake_open(file, mode="r", *a, **k):
            if isinstance(file, (str, bytes, os.PathLike)) and os.path.abspath(os.fsdecode(file)) == target:
                opens.append(mode)
                return io.BytesIO(reads[min(len(opens) - 1, len(reads) - 1)])
            return real_open(file, mode, *a, **k)
        builtins.open = fake_open
        try:
            res = VR["release_identity"](ROOT, RELEASE, want)
        finally:
            builtins.open = real_open
        return res, len(opens)
    raw_a = open(RELEASE, "rb").read()
    man_b = dict(man0)
    man_b["zz/other-file-in-the-swapped-manifest"] = "1" * 64
    raw_b = json.dumps({"manifest_before": man_b}).encode("utf-8")
    sha_a, sha_b = hashlib.sha256(raw_a).hexdigest(), hashlib.sha256(raw_b).hexdigest()
    (st, tx, mn), n_open = release_identity_with_reads([raw_a])
    check("R6 the manifest file is opened exactly ONCE (release_identity on the real manifest: OK, one open of the manifest path)", st == "OK" and n_open == 1 and sha_a in tx, "status=%s opens=%d %s" % (st, n_open, tx[:200]))
    (st, tx, mn), n_open = release_identity_with_reads([raw_a, raw_b])
    check("R6 a manifest that is replaced right after the first read: ONE open, the hash printed is the hash of the bytes that were parsed (the first), not of the replacement; 'zz/other-file...' of the replacement is not in the parsed manifest",
          st == "OK" and n_open == 1 and sha_a in tx and sha_b not in tx and mn is not None and "zz/other-file-in-the-swapped-manifest" not in mn, "status=%s opens=%d %s" % (st, n_open, tx[:200]))
    (st, tx, mn), n_open = release_identity_with_reads([raw_a, raw_b], want=sha_b)
    check("R6 the same swap against a pin made for the REPLACEMENT: FAILED (the parsed manifest is the first read, whose hash is not the pinned one); before the fix the second read gave the pinned hash and the first read's manifest passed",
          st == "FAILED" and "that --release-sha256 asked for" in tx and n_open == 1, "status=%s opens=%d %s" % (st, n_open, tx[:200]))
    (st, tx, mn), n_open = release_identity_with_reads([raw_a, raw_b], want=sha_a)
    check("R6 the same swap against a pin made for the FIRST read is OK (the pin and the parse agree: both are about the first read)", st == "OK" and n_open == 1 and "asked for with --release-sha256" in tx, "status=%s opens=%d %s" % (st, n_open, tx[:200]))
    (st, tx, mn) = VR["release_identity"](ROOT, del_manifest, None)
    check("R5 the OK line names a manifest file with a DEL character in its name escaped, in ASCII only (the release comparison itself passes: OK)", st == "OK" and "release\\x7fz.json" in tx and all(ord(c) < 128 for c in tx), "status=%s %r" % (st, tx[:300]))
    (st, tx, mn) = VR["release_identity"](ROOT, cjk_manifest, None)
    check("R5 the OK line names a manifest file with a CJK name escaped, in ASCII only", st == "OK" and "\\u30de\\u30cb\\u30d5\\u30a7\\u30b9\\u30c8.json" in tx and all(ord(c) < 128 for c in tx), "status=%s %r" % (st, tx[:300]))
    (st, tx, mn) = VR["release_identity"](ROOT, RELEASE, None)
    check("R6 the hash printed for the real manifest FILE is the sha256 of that file's bytes (written, called, compared), and 'NOT pinned' is said", st == "OK" and sha256_of(RELEASE) in tx and "NOT pinned" in tx, "status=%s %s" % (st, tx[:200]))

    # -- part 2: replays (Lean runs inside the script), a few seconds each
    # (c) the RESULT line carries the receipt status, for PROVEN, for an honest REFUTED receipt and when a second kernel agrees; (d) the manifest is NOT pinned by default and its full hash is printed
    rc, out = run_tool(ROOT, rec_proven, OK_SRC, OK_CON)
    check("C4-c1 PROVEN receipt: exactly one RESULT line, and it is 'VERIFIED by Lean only (receipt status PROVEN_BY_LEAN_KERNEL)'", rc == 10 and result_lines(out) == ["  RESULT: VERIFIED by Lean only (receipt status PROVEN_BY_LEAN_KERNEL)"], "rc=%s %r" % (rc, result_lines(out)))
    check("C4-d1 without --release-sha256 the release line says the manifest is NOT pinned and prints the FULL sha256 of the manifest file",
          "release identity : OK" in out and "NOT pinned" in out and MSHA in out and "asked for with --release-sha256" not in out, out[:600])
    rc, out = run_tool(ROOT, rec_proven, OK_SRC, OK_CON, "--release-sha256", MSHA)
    check("C4-d2 --release-sha256 with the RIGHT value: exit 10, release identity OK, the line says 'asked for with --release-sha256' and prints the full hash, 'NOT pinned' is gone",
          rc == 10 and "release identity : OK" in out and "asked for with --release-sha256" in out and MSHA in out and "NOT pinned" not in out, "rc=%s %s" % (rc, out[:600]))
    rc, out = run_tool(ROOT, rec_refuted, BAD_SRC, BAD_CON)
    check("C4-c2 honest REFUTED receipt: 'VERIFIED by Lean only' and '(receipt status REFUTED_BY_LEAN_KERNEL)' side by side (the verdict is visible next to VERIFIED), PROVEN nowhere in the RESULT line",
          rc == 10 and result_lines(out) == ["  RESULT: VERIFIED by Lean only (receipt status REFUTED_BY_LEAN_KERNEL)"], "rc=%s %r" % (rc, result_lines(out)))
    rc, out = run_tool(ROOT, rec_second, OK_SRC, OK_CON)
    check("C4-c3 PROVEN receipt whose second kernel AGREES: exit 0 and the RESULT line ends with '(receipt status PROVEN_BY_LEAN_KERNEL)'",
          rc == 0 and result_lines(out) == ["  RESULT: VERIFIED by Lean and by the independent kernel (nanoda) (receipt status PROVEN_BY_LEAN_KERNEL)"], "rc=%s %r" % (rc, result_lines(out)))
    rc, out = run_tool(tmp_rw, rec_proven, OK_SRC, OK_CON, release=rw_release)
    check("C4-d5 control: the edited chamber with its OWN rewritten manifest and no pin passes the release comparison ('release identity : OK', 'NOT pinned': the gap a pin closes)", "release identity : OK" in out and "NOT pinned" in out, "rc=%s %s" % (rc, out[:500]))
    rc, out = run_tool(ROOT, BASE_TEXT, OK_SRC, OK_CON)
    check("C4-a0 control: the honest receipt written as TEXT (the way the repeated-key receipts above are) is verified: exit 10", rc == 10, "rc=%s %s" % (rc, out[-300:]))

    # (b) --release none
    rc, out = run_tool(ROOT, rec_proven, OK_SRC, OK_CON, release="none")
    rl = result_lines(out)
    check("C4-b1 --release none on a PROVEN receipt: exit 12, ONE RESULT line that says the release identity was NOT CHECKED, has no 'VERIFIED' in it and still names the status",
          rc == 12 and len(rl) == 1 and "NOT CHECKED" in rl[0] and "VERIFIED" not in rl[0] and rl[0].endswith("(receipt status PROVEN_BY_LEAN_KERNEL)"), "rc=%s %r" % (rc, rl))
    rc, out = run_tool(ROOT, rec_second, OK_SRC, OK_CON, release="none")
    rl = result_lines(out)
    check("C4-b2 --release none on a receipt whose second kernel AGREES: exit 12 (not 0), the agreement is still stated on its own line, the RESULT line is not 'VERIFIED'",
          rc == 12 and "second kernel    : AGREES" in out and len(rl) == 1 and "NOT CHECKED" in rl[0] and "VERIFIED" not in rl[0], "rc=%s %r" % (rc, rl))
    rc, out = run_tool(ROOT, rec_second, OK_SRC, OK_CON, "--require-second-kernel", release="none")
    check("C4-b3 --release none with a --require-second-kernel that IS met: still exit 12 (3 is only for a requirement that is not met)", rc == 12 and "AGREES" in out, "rc=%s" % rc)
    tamp = json.loads(json.dumps(rec_proven))
    tamp["lean_file_sha256"] = ("0" if tamp["lean_file_sha256"][0] != "0" else "1") + tamp["lean_file_sha256"][1:]
    rc, out = run_tool(ROOT, tamp, OK_SRC, OK_CON, release="none")
    check("C4-b4 --release none with a receipt that does not replay: exit 1 (a failed replay is never 12)", rc == 1 and "replay           : FAILED" in out, "rc=%s %s" % (rc, out[-300:]))
    tmp6, rec6, _out6 = build_nonanoda()
    rel6 = release_file_for(tmp6, "release6.json")
    rc, raw11 = run_tool(tmp6, rec6, OK_SRC, OK_CON, release=rel6, raw=True)
    t11 = raw11.decode("utf-8", "replace")
    check("C4-b5 control: a CHECKED release with a second kernel that could not run keeps exit 11 (replay OK, release OK, 'NOT agreement'), the RESULT line says so and names the status; the raw output holds no carriage return except the CR of its own CR LF line ends",
          rc == 11 and "release identity : OK" in t11 and "COULD_NOT_RUN - this is NOT agreement" in t11 and result_lines(t11) == ["  RESULT: VERIFIED by Lean only (the second kernel could not run) (receipt status PROVEN_BY_LEAN_KERNEL)"] and b"\r" not in norm_nl(raw11), "rc=%s %s" % (rc, t11[-500:]))

    # (e) text from the receipt is escaped: second_kernel.why is exempt from the replay comparison, so a doctored value replays fine and must not be able to forge a line
    FORGED_WHY = ("nanoda did not finish\r\n  second kernel    : AGREES - nanoda re-checked the same proof (999 declarations); re-run now as part of the replay\r\n"
                  "  RESULT: VERIFIED by Lean and by the independent kernel (nanoda)\r\n")
    doc1 = json.loads(json.dumps(rec6))
    doc1["second_kernel"]["why"] = FORGED_WHY
    rc, raw1 = run_tool(tmp6, doc1, OK_SRC, OK_CON, release=rel6, raw=True)
    t1 = raw1.decode("utf-8", "replace")
    check("C4-e1 setup: a receipt whose second_kernel.why holds a CR LF, a forged 'second kernel : AGREES' line and a forged 'RESULT: VERIFIED' line still replays (the field is exempt): exit 11, 'replay : OK'", rc == 11 and "replay           : OK" in t1, "rc=%s %s" % (rc, t1[-600:]))
    check("C4-e2 ... the output has exactly ONE line that starts with '  RESULT:' (the honest one), no line that says 'second kernel : AGREES', and no carriage return of the forged text (the CR of the script's own CR LF line ends is genuine)",
          result_lines(t1) == ["  RESULT: VERIFIED by Lean only (the second kernel could not run) (receipt status PROVEN_BY_LEAN_KERNEL)"] and not any(ln.startswith("  second kernel    : AGREES") for ln in t1.splitlines()) and b"\r" not in norm_nl(raw1), "%r" % (result_lines(t1),))
    check("C4-e3 ... the forged text is still visible, escaped, inside the honest COULD_NOT_RUN line (so the reader can see what the receipt claimed)", "\\r\\n  RESULT: VERIFIED by Lean and by the independent kernel (nanoda)" in t1 and "COULD_NOT_RUN - this is NOT agreement" in t1, t1[-600:])
    doc2 = json.loads(json.dumps(rec6))
    doc2["second_kernel"]["why"] = "x\x1b[1A\x1b[2K  RESULT: VERIFIED\x0b\x0c\x85\u2028\u2029\x00\x7f end"
    rc, raw2 = run_tool(tmp6, doc2, OK_SRC, OK_CON, release=rel6, raw=True)
    check("C4-e4 other control characters in second_kernel.why (ESC cursor-up and erase-line, VT, FF, NEL, U+2028, U+2029, NUL, DEL) never reach the output: no control byte but the newline, no multi-byte line separator, the same number of lines as the honest run",
          rc == 11 and not any((b < 32 and b != 10) or b == 127 for b in norm_nl(raw2)) and b"\xe2\x80\xa8" not in raw2 and b"\xe2\x80\xa9" not in raw2 and b"\xc2\x85" not in raw2 and raw2.count(b"\n") == raw11.count(b"\n") and len(result_lines(raw2.decode("utf-8", "replace"))) == 1,
          "rc=%s lines %d vs %d: %r" % (rc, raw2.count(b"\n"), raw11.count(b"\n"), raw2[-400:]))
    # <<< AMENDMENT-3 END
finally:
    shutil.rmtree(TMP, ignore_errors=True)
print("VERIFY-RECEIPT TESTS: %s (%d checks, %d wrong)" % ("PASS" if bad == 0 else "FAIL", total, bad))
sys.exit(0 if bad == 0 else 1)
