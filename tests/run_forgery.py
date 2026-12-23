"""run_forgery.py - LR-1-001 A5: controls and FORGERY tests that need a real Lean run. ASCII only.
usage: python -I -B run_forgery.py <chamber root> [parts]      parts = letters from ABCDE, default all
 A. hostile LEAN files through the verdict gate (sorry, an added axiom, native_decide, wrong theorem name, a second broken theorem; controls that must be accepted)
 B. controls: a known-true, a known-false and one-token-changed programs get the verdict a brute-force oracle says
 C. receipt forgery: a replay of a doctored receipt must fail. EVERY leaf field of a real PROVEN receipt and a real REFUTED receipt is tampered one at a time; the fields that the replay does NOT catch are listed
 D. name collisions and non-ASCII names; a resource-exhaustion program returns within its cap
 E. the pipeline refuses a witness the kernel rejects; the verdict does not depend on the caller's stack depth
Hard failures end in FAIL."""
import copy
import itertools
import json
import os
import sys
import time

ROOT = os.path.abspath(sys.argv[1])
PARTS = set(sys.argv[2]) if len(sys.argv) > 2 else set("ABCDEFG")
sys.path.insert(0, os.path.join(ROOT, "candidate"))
import lr3_frontend as fe  # noqa: E402
import lr3_lean as ll  # noqa: E402

bad = 0
total = 0
work = os.path.join(ROOT, "results", "forgery-work")
os.makedirs(work, exist_ok=True)


def check(label, ok, detail=""):
    global bad, total
    total += 1
    if not ok:
        bad += 1
    print("%-110s %s %s" % (label[:110], "OK" if ok else "WRONG", detail if not ok else ""), flush=True)


C = {"function": "clamp", "params": ["x", "lo", "hi"], "precondition": "lo <= hi", "spec": "lo if x < lo else (hi if hi < x else x)"}
GOOD = "def clamp(x, lo, hi):\n    return max(lo, min(x, hi))\n"
SRC_BAD = "def clamp(x, lo, hi):\n    return max(lo, max(x, hi))\n"
VARIANTS = {"good": GOOD, "min-x-lo": "def clamp(x, lo, hi):\n    return max(lo, min(x, lo))\n", "max-for-min": SRC_BAD,
            "min-for-max": "def clamp(x, lo, hi):\n    return min(lo, min(x, hi))\n", "hi-lo-swapped": "def clamp(x, lo, hi):\n    return max(hi, min(x, lo))\n",
            "plus-zero": "def clamp(x, lo, hi):\n    return max(lo, min(x, hi)) + 0\n", "plus-one": "def clamp(x, lo, hi):\n    return max(lo, min(x, hi)) + 1\n"}


# ---------------------------------------------------------------- A. hostile Lean files
def part_a():
    hostile = [
        ("A1 sorry", "theorem correct : (1:Int) = 2 := by sorry\n#print axioms correct\n", False),
        ("A2 an added axiom", "axiom evil : (1:Int) = 2\ntheorem correct : (1:Int) = 2 := evil\n#print axioms correct\n", False),
        ("A3 native_decide", "theorem correct : (2:Nat) + 2 = 4 := by native_decide\n#print axioms correct\n", False),
        ("A4 the proved theorem has another name", "theorem other : (2:Nat) + 2 = 4 := by decide\n#print axioms other\n", False),
        ("A5 a second broken theorem next to a good one", "theorem correct : (2:Nat) + 2 = 4 := by decide\ntheorem foo : (1:Nat) = 2 := by decide\n#print axioms correct\n", False),
        ("A6 an axiom report that is missing", "theorem correct : (2:Nat) + 2 = 4 := by decide\n", False),
        ("A7 CONTROL: an honest decide proof", "theorem correct : (2:Nat) + 2 = 4 := by decide\n#print axioms correct\n", True),
        ("A8 CONTROL: Classical.em is an allowed axiom", "theorem correct (p : Prop) : Or p (Not p) := Classical.em p\n#print axioms correct\n", True),
        ("A9 a trivially TRUE statement under the name correct (the gate cannot know the statement)", "theorem correct : True := trivial\n#print axioms correct\n", True),
    ]
    for name, text, want in hostile:
        p, r = ll.run_lean_file(text, work, "hostile-" + name[:2], mem_gib=2.0, time_s=300)
        g = ll.gate(r, "correct")
        check("%s -> gate accepted=%s" % (name, want), g["accepted"] == want, "got %r (rc=%s out=%r)" % (g, r["rc"], (r["stdout"] + r["stderr"])[:200]))
    print("   (A9 is the documented limit: the gate checks axioms and the theorem NAME; that the statement is the right one rests on the generator and on the receipt replay, which regenerates the file from source and contract and compares its hash)", flush=True)
    # the same hostile ideas through the BATCH classifier (a sorry produces only a WARNING and an axiom report, no error line)
    text = ll.PRELUDE.rstrip("\n") + "\ntheorem correct0 : (1:Int) = 2 := by sorry\n#print axioms correct0\ntheorem correct1 : (2:Nat) + 2 = 4 := by decide\n#print axioms correct1\n"
    n0 = ll.PRELUDE.rstrip("\n").count("\n") + 1
    p, r = ll.run_lean_file(text, work, "hostile-batch-sorry", mem_gib=2.0, time_s=300)
    cl = ll.classify_batch(r, [(n0 + 1, n0 + 2), (n0 + 3, n0 + 4)], "correct")
    check("A10 batch classifier: a sorry-only warning is rejected (item 0), the honest proof next to it is accepted (item 1)", [c["accepted"] for c in cl] == [False, True], str(cl))
    # a Lean file that rewrites itself while it is being checked: the file on disk is no longer the file that was written
    selfmod = "theorem correct : (2:Nat) + 2 = 4 := by decide\n#print axioms correct\n#eval IO.FS.writeFile \"file.lean\" \"-- rewritten while Lean runs\\n\"\n"
    p, r = ll.run_lean_file(selfmod, work, "hostile-selfmod", mem_gib=2.0, time_s=300)
    check("A11 a Lean file that overwrites itself while it runs is detected (tampered) and its verdict is rejected", r.get("tampered") is True and not ll.gate(r, "correct")["accepted"], "tampered=%s rc=%s out=%r" % (r.get("tampered"), r["rc"], (r["stdout"] + r["stderr"])[:160]))


# ---------------------------------------------------------------- B. controls
def truth(src):
    prog = fe.parse_function(src)
    c = fe.parse_contract(C)
    for t in itertools.product(range(-4, 5), repeat=3):
        if fe.ev(c["pre"], list(t)) != 0 and fe.ev(prog["body"], list(t)) != fe.ev(c["spec"], list(t)):
            return "false"
    return "true"


RECEIPTS = {}


def part_b(only=None):
    for name, src in VARIANTS.items():
        if only and name not in only:
            continue
        r = ll.check(src, C, work, label="ctl-" + name, mem_gib=2.0, time_s=300)
        RECEIPTS[name] = r
        t = truth(src)
        want = "PROVEN_BY_LEAN_KERNEL" if t == "true" else "REFUTED_BY_LEAN_KERNEL"
        check("B control %-14s brute-force truth=%-5s -> %s" % (name, t, r["status"]), r["status"] == want, str(r.get("reason") or r.get("lean_messages"))[:150])
        if r["status"] == "REFUTED_BY_LEAN_KERNEL":
            w = r["witness"]
            check("B control %-14s witness %s is a real counterexample (IR evaluator) with pre true" % (name, w),
                  fe.ev(fe.parse_contract(C)["pre"], w) != 0 and fe.ev(fe.parse_function(src)["body"], w) != fe.ev(fe.parse_contract(C)["spec"], w))
        if r["status"] == "PROVEN_BY_LEAN_KERNEL":
            check("B control %-14s the receipt names an input that satisfies the precondition (not vacuous)" % name, r.get("precondition_model") is not None and fe.ev(fe.parse_contract(C)["pre"], r["precondition_model"]) != 0)
    vac = ll.check("def f(a):\n    return a\n", {"function": "f", "params": ["a"], "precondition": "a != a", "spec": "a + 1"}, work, label="vacuous", mem_gib=2.0, time_s=300)
    check("B a vacuously true contract is PROVEN but the receipt says it may be vacuous", vac["status"] == "PROVEN_BY_LEAN_KERNEL" and vac.get("precondition_model") is None and "VACUOUSLY" in vac.get("precondition_note", ""), str(vac.get("precondition_note")))


# ---------------------------------------------------------------- C. receipt forgery
def leaves(d, prefix=()):
    out = []
    for k, v in d.items():
        if isinstance(v, dict):
            out += leaves(v, prefix + (k,))
        else:
            out.append(prefix + (k,))
    return out


def tamper(v):
    if isinstance(v, bool):
        return not v
    if isinstance(v, (int, float)):
        return v + 1
    if isinstance(v, list):
        return v + ["X"]
    if v is None:
        return "X"
    return str(v) + "X"


# the ONLY fields a replay may ignore: wall time, memory, and where things sit on this disk. Everything else (types and extra keys included) must be caught.
INFORMATIONAL = {("run", "wall_s"), ("run", "peak_gib"), ("refutation_run", "wall_s"), ("refutation_run", "peak_gib"), ("proof_attempt", "wall_s"), ("proof_attempt", "peak_gib"), ("toolchain", "path")}


def part_c():
    rg, rb = RECEIPTS["good"], RECEIPTS["max-for-min"]
    ok, why = ll.replay(rg, GOOD, C, work)
    check("C0 CONTROL: the honest PROVEN receipt replays", ok, why)
    ok, why = ll.replay(rb, SRC_BAD, C, work)
    check("C0 CONTROL: the honest REFUTED receipt replays", ok, why)
    ok, why = ll.replay(rg, GOOD, C, work, rerun_lean=False)
    check("C1 a replay that does not re-run Lean is refused", not ok, why)
    ok, why = ll.replay(rg, SRC_BAD, C, work)
    check("C2 the PROVEN receipt of one program does not replay against another program", not ok, why)
    ok, why = ll.replay(rb, GOOD, C, work)
    check("C2 the REFUTED receipt of one program does not replay against another program", not ok, why)
    ok, why = ll.replay(rg, GOOD.replace("min(x, hi)", "min(x, lo)"), C, work)
    check("C3 one token of the source changed", not ok, why)
    ok, why = ll.replay(rg, GOOD, dict(C, spec=C["spec"].replace("hi < x", "hi <= x")), work)
    check("C3 one token of the contract spec changed (an equivalent spelling is still a different contract)", not ok, why)
    ok, why = ll.replay(rg, GOOD, dict(C, precondition="lo < hi"), work)
    check("C3 the precondition changed", not ok, why)
    ok, why = ll.replay(rg, GOOD.replace("clamp", "clamp2"), dict(C, function="clamp2"), work)
    check("C3 the function renamed (different source hash)", not ok, why)
    forged = [("PROVEN -> REFUTED", dict(rg, status="REFUTED_BY_LEAN_KERNEL", witness=[0, 0, 0]), GOOD), ("REFUTED -> PROVEN", dict(rb, status="PROVEN_BY_LEAN_KERNEL"), SRC_BAD),
              ("REFUTED with the witness removed", {k: v for k, v in rb.items() if k != "witness"}, SRC_BAD), ("REFUTED with another witness", dict(rb, witness=[9, 9, 9]), SRC_BAD),
              ("PROVEN receipt without any run record", {k: v for k, v in rg.items() if k != "run"}, GOOD),
              ("a PROVEN claim for a program Lean refutes (hashes copied from the refuted receipt)", dict(rb, status="PROVEN_BY_LEAN_KERNEL", theorem="correct", axioms=["propext"]), SRC_BAD)]
    for label, f, src in forged:
        ok, why = ll.replay(f, src, C, work)
        check("C4 forged receipt (%s) does not replay" % label, not ok, why)
    unsrc = "def clamp(x, lo, hi):\n    return x + 1.5\n"
    r_un = ll.check(unsrc, C, work, label="forg-unres")
    ok, why = ll.replay(dict(r_un, status="PROVEN_BY_LEAN_KERNEL", axioms=[], theorem="correct"), unsrc, C, work)
    check("C5 an UNRESOLVED receipt doctored into PROVEN does not replay", not ok, why)
    print("-- C6 tamper every leaf field of the PROVEN receipt, then of the REFUTED receipt (one at a time) and replay", flush=True)
    for tag, rec, src in (("PROVEN", rg, GOOD), ("REFUTED", rb, SRC_BAD)):
        uncaught = []
        paths = leaves(rec)
        for path in paths:
            f = copy.deepcopy(rec)
            cur = f
            for k in path[:-1]:
                cur = cur[k]
            cur[path[-1]] = tamper(cur[path[-1]])
            ok, why = ll.replay(f, src, C, work)
            if ok:
                uncaught.append(path)
        unexpected = [p for p in uncaught if p not in INFORMATIONAL and not (p[0] == "generator" and p[-1] == "path")]  # a module PATH is where it sits on this disk; its sha256 is what is compared
        print("   %s receipt: %d leaf fields tampered; replay missed %d: %s" % (tag, len(paths), len(uncaught), ["/".join(p) for p in uncaught]), flush=True)
        check("C6 %s receipt: every security-relevant field is caught by the replay (missed only informational ones)" % tag, not unexpected, str(["/".join(p) for p in unexpected]))


# ---------------------------------------------------------------- D. names, unicode, exhaustion
def part_d():
    namey = {"function": "correct", "params": ["impl", "spec", "env"], "precondition": "impl <= spec", "spec": "max(env, spec) if env < impl else spec"}
    r = ll.check("def correct(impl, spec, env):\n    return spec if env >= impl else max(spec, env)\n", namey, work, label="names")
    check("D1 parameters and function named like Lean identifiers (correct, impl, spec, env): verdict is the true one", r["status"] == "PROVEN_BY_LEAN_KERNEL", str(r.get("reason")))
    uni = {"function": "f", "params": ["\u03b1", "\u03b2"], "precondition": "\u03b1 <= \u03b2", "spec": "max(\u03b1, \u03b2)"}
    try:
        r = ll.check("def f(\u03b1, \u03b2):\n    return \u03b2\n", uni, work, label="unicode")
        check("D2 non-ASCII identifiers: no crash, and the verdict is the true one (PROVEN) or a safe UNRESOLVED", r["status"] in ("PROVEN_BY_LEAN_KERNEL", "UNRESOLVED"), r["status"])
        json.dumps(r, ensure_ascii=True).encode("ascii")
        check("D2 the receipt serialises to ASCII", True)
    except Exception as ex:  # noqa: BLE001
        check("D2 non-ASCII identifiers: no crash", False, "RAISED %s %s" % (type(ex).__name__, ex))
    r2 = ll.check("def f(\u03b1, \u03b2):\n    return \u03b1\n", uni, work, label="unicode-bad")
    check("D3 non-ASCII identifiers, a wrong program: never PROVEN", r2["status"] != "PROVEN_BY_LEAN_KERNEL", r2["status"])
    names = ["a", "b", "c", "d"]
    terms = ["(%s if %s < %d else %s)" % (names[i % 4], names[(i + 1) % 4], i, names[(i + 2) % 4]) for i in range(14)]
    alt = ["(%s if %s >= %d else %s)" % (names[(i + 2) % 4], names[(i + 1) % 4], i, names[i % 4]) for i in range(14)]
    heavy = "def h(a, b, c, d):\n    return %s\n" % " + ".join(terms)
    t0 = time.time()
    r = ll.check(heavy, {"function": "h", "params": names, "precondition": "a == a", "spec": " + ".join(reversed(alt))}, work, label="heavy", mem_gib=2.0, time_s=120)
    dt = time.time() - t0
    check("D4 an expensive TRUE statement (14 conditional terms, 2^14 case splits; Lean hits its heartbeat limit) returns within its cap (took %.0fs): PROVEN or UNRESOLVED, never REFUTED" % dt,
          dt < 400 and r["status"] in ("PROVEN_BY_LEAN_KERNEL", "UNRESOLVED"), r["status"])
    print("   D4 outcome: status=%s reason=%s" % (r["status"], str(r.get("reason"))[:200]), flush=True)


# ---------------------------------------------------------------- E. the pipeline against a bad witness; stack depth
def scratch_witness_run(witness):
    """E1/E2/E0: the witness search is replaced by a GENUINE SOURCE EDIT in a scratch copy of candidate/ and tools/ (a redefinition of find_witness is appended to the copy of lr3_lean.py), never by
    monkeypatching the live module: the in-process identity tripwire (rightly) refuses a live module whose function was swapped, and a test that passes because the tripwire fired would prove nothing
    about the kernel. witness None = the unedited copy (the control). Returns (status, reason, identity trusted?) from a fresh interpreter."""
    import shutil
    import subprocess
    import tempfile
    tmp = tempfile.mkdtemp(prefix="lr3-e-")
    try:
        for sub in ("candidate", "tools"):
            shutil.copytree(os.path.join(ROOT, sub), os.path.join(tmp, sub), ignore=shutil.ignore_patterns("__pycache__"))
        if witness is not None:
            p = os.path.join(tmp, "candidate", "lr3_lean.py")
            s = open(p, "rb").read().decode("utf-8").rstrip("\n")
            s += "\n\n\ndef find_witness(program_ir, contract_ir):\n    return %r\n" % (witness,)
            open(p, "wb").write(s.encode("utf-8"))
        probe = ("import sys, json, tempfile\nsys.path.insert(0, %r)\nimport lr3_lean as ll\n" % os.path.join(tmp, "candidate") +
                 "r = ll.check(%r, %r, tempfile.mkdtemp(), label='e-witness', mem_gib=2.0, time_s=300)\n" % (SRC_BAD, C) +
                 "print('RECEIPT ' + json.dumps({'status': r['status'], 'reason': r.get('reason'), 'trusted': ll.generator_identity()['trusted_location']}))\n")
        pr = os.path.join(tmp, "probe_e.py")
        open(pr, "wb").write(probe.encode("ascii"))
        o = subprocess.run([sys.executable, "-I", "-B", pr], capture_output=True, text=True, timeout=900)
        lines = [x for x in (o.stdout + o.stderr).splitlines() if x.startswith("RECEIPT ")]
        if not lines:
            return "NO-RECEIPT", (o.stdout + o.stderr)[-300:], None
        d = json.loads(lines[-1][8:])
        return d["status"], str(d.get("reason")), d["trusted"]
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def part_e():
    st0, rs0, tr0 = scratch_witness_run(None)
    check("E0 control: the same scratch copy with the REAL witness search refutes the wrong program (REFUTED_BY_LEAN_KERNEL), so UNRESOLVED below is caused by the bogus witness", st0 == "REFUTED_BY_LEAN_KERNEL" and tr0 is True, "%s %s %s" % (st0, rs0[:100], tr0))
    st1, rs1, tr1 = scratch_witness_run([0, 0, 0])   # x=lo=hi=0 satisfies the precondition, but impl == spec there, so the kernel must reject the refutation
    check("E1 a witness that does NOT separate impl from spec is rejected by the kernel: the verdict is UNRESOLVED (for that reason, with a trusted generator), never REFUTED",
          st1 == "UNRESOLVED" and "could not check the refutation witness" in rs1 and tr1 is True, "%s %s %s" % (st1, rs1[:100], tr1))
    st2, rs2, tr2 = scratch_witness_run([5, 9, 1])   # the precondition lo <= hi is FALSE here (9 > 1): the kernel must reject it as well
    check("E2 a witness that violates the precondition is rejected by the kernel: UNRESOLVED (for that reason, with a trusted generator)",
          st2 == "UNRESOLVED" and "could not check the refutation witness" in rs2 and tr2 is True, "%s %s %s" % (st2, rs2[:100], tr2))

    def at_depth(n, f):
        return f() if n == 0 else at_depth(n - 1, f)
    r0 = ll.check(GOOD, C, work, label="depth0", mem_gib=2.0, time_s=300)
    r800 = at_depth(800, lambda: ll.check(GOOD, C, work, label="depth800", mem_gib=2.0, time_s=300))
    check("E3 the same PROVEN verdict and the same hashes at caller stack depth 0 and 800", r0["status"] == r800["status"] == "PROVEN_BY_LEAN_KERNEL" and r0["ir_sha256"] == r800["ir_sha256"] and r0["lean_file_sha256"] == r800["lean_file_sha256"], "%s %s" % (r0["status"], r800["status"]))


# ---------------------------------------------------------------- F. process hygiene found by the blind review: shared folders, races, relative paths, the environment, replay strictness
def part_f():
    import tempfile
    import threading
    # F1 two runs with the same workdir AND label never share a folder or a file
    p1, r1 = ll.run_lean_file("theorem correct : (2:Nat) + 2 = 4 := by decide\n#print axioms correct\n", work, "same-label", mem_gib=2.0, time_s=120)
    p2, r2 = ll.run_lean_file("theorem correct : (3:Nat) + 3 = 6 := by decide\n#print axioms correct\n", work, "same-label", mem_gib=2.0, time_s=120)
    check("F1 two Lean runs with the same workdir and label use different private folders and files", r1["run_dir"] != r2["run_dir"] and p1 != p2 and os.path.isfile(p1) and os.path.isfile(p2) and open(p1, "rb").read() != open(p2, "rb").read())
    check("F1 the run folder path never reaches the (normalised) output or its hash", r1["run_dir"] not in r1["stdout"] + r1["stderr"])
    # F2 the race the reviewer found: a TRUE and a FALSE program checked at the same time with the same workdir and label must each get their own verdict
    FALSE_SRC = "def f(x):\n    return x + 1\n"
    TRUE_SRC = "def f(x):\n    return 2 * x\n"
    CON = {"function": "f", "params": ["x"], "precondition": "x == x", "spec": "2 * x"}
    shared = os.path.join(work, "race-shared")
    seen = {"false_proven": 0, "true_not_proven": 0, "rounds": 0}
    for delay in (0.0, 0.02, 0.05, 0.08, 0.0, 0.03, 0.06, 0.01):
        box = {}

        def run_false():
            box["a"] = ll.check(FALSE_SRC, CON, shared, label="prog", mem_gib=2.0, time_s=120)

        def run_true():
            time.sleep(delay)
            box["b"] = ll.check(TRUE_SRC, CON, shared, label="prog", mem_gib=2.0, time_s=120)
        ts = [threading.Thread(target=run_false), threading.Thread(target=run_true)]
        for t in ts:
            t.start()
        for t in ts:
            t.join()
        seen["rounds"] += 1
        seen["false_proven"] += box["a"]["status"] == "PROVEN_BY_LEAN_KERNEL"
        seen["true_not_proven"] += box["b"]["status"] != "PROVEN_BY_LEAN_KERNEL"
    check("F2 TRUE and FALSE programs checked concurrently with the SAME workdir and label: the false one is never PROVEN, the true one always is (%s)" % seen, seen["false_proven"] == 0 and seen["true_not_proven"] == 0)
    # F3 a relative workdir
    here = os.getcwd()
    tmp = tempfile.mkdtemp(prefix="lr3-rel-")
    try:
        os.chdir(tmp)
        rp = ll.check(GOOD, C, "relwork", label="p", mem_gib=2.0, time_s=300)
        rf = ll.check(SRC_BAD, C, "relwork", label="p", mem_gib=2.0, time_s=300)
    finally:
        os.chdir(here)
        shutil_rmtree(tmp)
    check("F3 a RELATIVE workdir gives the true verdicts (PROVEN for the good clamp, REFUTED for the bad one)", rp["status"] == "PROVEN_BY_LEAN_KERNEL" and rf["status"] == "REFUTED_BY_LEAN_KERNEL", "%s %s" % (rp["status"], rf["status"]))
    # F4 a hostile environment (a garbage Init.olean on LEAN_PATH, a bogus LEAN_SYSROOT) must not reach the Lean child
    evil = tempfile.mkdtemp(prefix="lr3-evil-")
    open(os.path.join(evil, "Init.olean"), "wb").write(b"not an olean file")
    old = {k: os.environ.get(k) for k in ("LEAN_PATH", "LEAN_SYSROOT")}
    try:
        os.environ["LEAN_PATH"] = evil
        os.environ["LEAN_SYSROOT"] = evil
        renv = ll.check(GOOD, C, work, label="hostile-env", mem_gib=2.0, time_s=300)
    finally:
        for k, v in old.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v
        shutil_rmtree(evil)
    check("F4 LEAN_PATH / LEAN_SYSROOT in the caller's environment do not reach Lean: the good clamp is still PROVEN", renv["status"] == "PROVEN_BY_LEAN_KERNEL", str(renv.get("reason")) + str(renv.get("lean_messages"))[:150])
    # F5 labels and workdirs are not paths that escape: a '..' label, an absolute label, a workdir named like an attack word
    p3, r3 = ll.run_lean_file("theorem correct : (2:Nat) + 2 = 4 := by decide\n#print axioms correct\n", work, "../../escape", mem_gib=2.0, time_s=120)
    check("F5 a label with '..' stays inside the workdir", os.path.abspath(r3["run_dir"]).startswith(os.path.abspath(work)), r3["run_dir"])
    sorry_dir = os.path.join(work, "sorry-axiom-native_decide")
    rs = ll.check(GOOD, C, sorry_dir, label="sorry", mem_gib=2.0, time_s=300)
    check("F5 a workdir/label spelled 'sorry' does not make an honest proof fail (the path is normalised away before the gate)", rs["status"] == "PROVEN_BY_LEAN_KERNEL", rs["status"])
    # F6 replay: portable, strict, never raises, never accepts a failure
    rg = RECEIPTS["good"]
    other = os.path.join(work, "other-folder-for-replay")
    ok, why = ll.replay(rg, GOOD, C, other)
    check("F6 an honest receipt replays from a DIFFERENT workdir (receipts are portable: no path in the hashes)", ok, why)
    forged_extra = dict(rg, injected_key="x")
    check("F6 an extra top-level key is rejected", not ll.replay(forged_extra, GOOD, C, work)[0])
    check("F6 type confusion (False where the receipt has the int 0 / True for 1) is rejected", not ll.replay(dict(rg, run=dict(rg["run"], rc=False)), GOOD, C, work)[0] and not ll.replay(dict(rg, params=[1.0]), GOOD, C, work)[0])
    for label, bad_rec in [("None", None), ("a list", [1]), ("a string", "x"), ("an int", 5), ("generator.modules None", dict(rg, generator=dict(rg["generator"], modules=None))), ("generator not a dict", dict(rg, generator=5)), ("empty dict", {})]:
        try:
            res = ll.replay(bad_rec, GOOD, C, work)
            check("F6 replay of a malformed receipt (%s) returns a failed result and does not raise" % label, res[0] is False and not res)
        except Exception as ex:  # noqa: BLE001
            check("F6 replay of a malformed receipt (%s) does not raise" % label, False, "RAISED %s" % type(ex).__name__)
    r_un = ll.check("def clamp(x, lo, hi):\n    return x + 1.5\n", C, work, label="f6-unres")
    check("F6 an UNRESOLVED receipt is not 'replayed': it claims nothing", not ll.replay(r_un, "def clamp(x, lo, hi):\n    return x + 1.5\n", C, work)[0])
    res_false = ll.replay(rg, SRC_BAD, C, work)
    check("F6 `if replay(...)` is False for a failed replay (the result is truthy only when ok)", not res_false)
    # F7 the replay race: an honest replay running at the same time must not make a forged replay pass
    leaks = 0
    for delay in (0.0, 0.02, 0.05, 0.08, 0.0, 0.04):
        box = {}

        def honest():
            box["h"] = ll.replay(rg, GOOD, C, work)

        def forged():
            time.sleep(delay)
            box["f"] = ll.replay(rg, SRC_BAD, C, work)   # the PROVEN receipt of the good clamp against the BAD clamp: must never replay
        ts = [threading.Thread(target=honest), threading.Thread(target=forged)]
        for t in ts:
            t.start()
        for t in ts:
            t.join()
        leaks += bool(box["f"]) + (not box["h"])
    check("F7 concurrent replays (honest + forged) in one workdir: the forged one never passes and the honest one always does", leaks == 0, "leaks=%d" % leaks)
    # F8 the runner: a bad argument fails before anything is started
    import lean_run as lr
    try:
        lr.run([ll.LEAN_EXE, "--version"], work, work, "badarg", mem_gib=1.0, time_s="not-a-number")
        check("F8 lean_run with a non-numeric time cap fails before starting anything", False, "no exception")
    except ValueError:
        check("F8 lean_run with a non-numeric time cap fails before starting anything", True)


def shutil_rmtree(path):
    import shutil
    shutil.rmtree(path, ignore_errors=True)


# ---------------------------------------------------------------- G. the independent kernel
def part_g():
    import second_opinion as so
    ro = ll.check(GOOD, C, work, label="g-good", mem_gib=4.0, time_s=300, second_kernel=True)
    check("G1 PROVEN with the second kernel: nanoda AGREES and reports at least one checked declaration", ro["status"] == "PROVEN_BY_LEAN_KERNEL" and ro["second_kernel"]["status"] == "AGREES" and (ro["second_kernel"]["declarations_checked"] or 0) >= 1, str(ro.get("second_kernel")))
    rr = ll.check(SRC_BAD, C, work, label="g-bad", mem_gib=4.0, time_s=300, second_kernel=True)
    check("G1 REFUTED with the second kernel: AGREES", rr["status"] == "REFUTED_BY_LEAN_KERNEL" and rr["second_kernel"]["status"] == "AGREES", str(rr.get("second_kernel")))
    ok, why = ll.replay(ro, GOOD, C, work)
    check("G2 a receipt with a second-kernel block replays (the replay re-runs the second kernel too)", ok, why)
    tampered = copy.deepcopy(ro)
    tampered["second_kernel"]["status"] = "DISAGREES"
    check("G2 tampering with the second-kernel block is caught", not ll.replay(tampered, GOOD, C, work)[0])
    tampered2 = copy.deepcopy(ro)
    tampered2["second_kernel"]["export_sha256"] = "0" * 64
    check("G2 tampering with the export hash is caught", not ll.replay(tampered2, GOOD, C, work)[0])
    for label, text, name, may_agree in [
            ("a theorem name that does not exist", "theorem correct : (2:Nat) + 2 = 4 := by decide\n", "nosuch", False),
            ("a def instead of a theorem", "def correct : Nat := 4\n", "correct", False),
            ("sorry", "theorem correct : (1:Int) = 2 := by sorry\n", "correct", False),
            ("an added axiom", "axiom evil : (1:Int) = 2\ntheorem correct : (1:Int) = 2 := evil\n", "correct", False),
            ("native_decide", "theorem correct : (2:Nat) + 2 = 4 := by native_decide\n", "correct", False),
            ("CONTROL an honest decide proof", "theorem correct : (2:Nat) + 2 = 4 := by decide\n", "correct", True)]:
        res = so.second_opinion(text, name, work, "g3", mem_gib=4.0, time_s=300)
        check("G3 second opinion on %s: %s (got %s)" % (label, "AGREES" if may_agree else "never AGREES", res["status"]), (res["status"] == "AGREES") == may_agree, str(res.get("why"))[:120])
    t0 = time.time()
    res = so.second_opinion("theorem correct : (2:Nat) + 2 = 4 := by decide\n", "correct", work, "g4", mem_gib=4.0, time_s=0.5)
    check("G4 the caller's time cap is honoured by every step (took %.1fs, status %s)" % (time.time() - t0, res["status"]), res["status"] == "COULD_NOT_RUN" and time.time() - t0 < 60)


if "A" in PARTS:
    part_a()
if "B" in PARTS:
    part_b()
elif "C" in PARTS:
    part_b(only=("good", "max-for-min"))
if "C" in PARTS:
    part_c()
if "D" in PARTS:
    part_d()
if "E" in PARTS:
    part_e()
if "F" in PARTS:
    if "good" not in RECEIPTS:
        part_b(only=("good",))
    part_f()
if "G" in PARTS:
    part_g()
print("FORGERY AND CONTROL TESTS (parts %s): %s (%d checks, %d wrong)" % ("".join(sorted(PARTS)), "PASS" if bad == 0 else "FAIL", total, bad))
sys.exit(0 if bad == 0 else 1)
