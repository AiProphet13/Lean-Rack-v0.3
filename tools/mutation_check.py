"""mutation_check.py - LR-1-001 A7: plant ONE fault at a time in a COPY of the candidate and run the test suites against the copy. A mutant is KILLED if any suite fails (rc != 0, a timeout, or the
memory cap). A survivor must be read: it is either an equivalent mutant (same behaviour) or a hole in the tests. ASCII only (unicode in snippets is written as escapes).
usage: python -I -B mutation_check.py <chamber root> [--only ID,ID,...] [--control]
Every mutated .py file is compiled before it runs ('does not compile' never counts as a kill). The unmutated copy M00 must pass every suite first (control)."""
import json
import os
import py_compile
import shutil
import sys
import time

ROOT = os.path.abspath(sys.argv[1])
sys.path.insert(0, os.path.join(ROOT, "tools"))
import lean_run  # noqa: E402

PY = sys.executable
OUT = os.path.join(ROOT, "results", "mutants")
U = {"le": chr(0x2264), "ne": chr(0x2260), "and": chr(0x2227), "or": chr(0x2228), "ts": chr(0x22a2)}

# killer suites: name -> (script, extra args, mem_gib, time_s)
KILLERS = {
    "frontend": ("tests/test_frontend.py", [], 2.0, 400),
    "gate": ("tests/test_gate.py", [], 2.0, 400),
    "forgeryAE": ("tests/run_forgery.py", ["AE"], 6.0, 900),
    "forgeryA": ("tests/run_forgery.py", ["A"], 6.0, 900),
    "forgeryF": ("tests/run_forgery.py", ["F"], 6.0, 1500),
    "forgeryG": ("tests/run_forgery.py", ["G"], 6.0, 1500),
    "forgeryB": ("tests/run_forgery.py", ["B"], 6.0, 900),
    "forgeryC": ("tests/run_forgery.py", ["C"], 6.0, 1500),
    "e2e": ("tests/run_e2e.py", [], 6.0, 900),
    "evaldiff": ("tests/run_lean_eval_diff.py", ["5", "40"], 6.0, 900),
    "random": ("tests/run_random_decide.py", ["5", "20", "20", "10", "25"], 6.0, 900),
    "verifyreceipt": ("tests/test_verify_receipt.py", [], 6.0, 2400),
}
F, L = "candidate/lr3_frontend.py", "candidate/lr3_lean.py"
PRE = "candidate/prelude.lean"
M = []


def m(mid, file, old, new, killers, note=""):
    M.append({"id": mid, "file": file, "old": old, "new": new, "killers": killers, "note": note})


FASTF = ["frontend", "gate"]
# ---- frontend (Python -> IR)
m("FE01", F, '{"op": "lt", "a": b, "b": a}', '{"op": "lt", "a": a, "b": b}', FASTF, "a > b spelled like a < b")
m("FE02", F, '{"op": "le", "a": b, "b": a}', '{"op": "le", "a": a, "b": b}', FASTF, "a >= b spelled like a <= b")
m("FE03", F, "return None if v is None else -v", "return None if v is None else v", FASTF, "unary minus folded away in literals")
m("FE04", F, '{"op": "sub", "a": _expr(node.left, cx)', '{"op": "add", "a": _expr(node.left, cx)', FASTF, "subtraction read as addition")
m("FE05", F, 'op = "and" if type(node.op) is ast.And else "or"', 'op = "or" if type(node.op) is ast.And else "and"', FASTF, "and/or swapped")
m("FE06", F, "after = _Cont(_block(rest, cx, cont)) if rest else cont", "after = cont", FASTF, "statements after an if are dropped")
m("FE07", F, "if rest and not after.used:", "if False:", FASTF, "unreachable code after a full if/else accepted")
m("FE08", F, "MAX_DEPTH = 100\n", "MAX_DEPTH = 100000\n", FASTF, "AST depth limit off")
m("FE09", F, "if _lit_value(node.left) is None and _lit_value(node.right) is None:", "if _lit_value(node.left) is None or _lit_value(node.right) is None:", FASTF, "literal * non-literal refused")
m("FE10", F, "    if t is ast.Constant:\n        if type(node.value) is int:", "    if t is ast.Constant:\n        if isinstance(node.value, int):", FASTF, "True/False accepted as integers")
m("FE11", F, "return a if a <= b else b", "return b if a <= b else a", FASTF, "evaluator: min and max swapped")
m("FE12", F, "return 1 if (a != 0 and b != 0) else 0", "return 1 if (a != 0 or b != 0) else 0", FASTF, "evaluator: and read as or")
m("FE13", F, "if len(params) > MAX_PARAMS or len(set(params)) != len(params):", "if len(params) > MAX_PARAMS:", FASTF, "duplicate parameter names accepted")
m("FE14", F, "            if n > max_nodes:", "            if False:", FASTF, "expansion guard off (the exponential IR is serialised)")
m("FE15", F, "    if depth > MAX_IR_DEPTH:\n        raise Unsupported(\"the program's IR", "    if False:\n        raise Unsupported(\"the program's IR", FASTF, "IR depth limit off (program)")
m("FE16", F, "            if depth > MAX_IR_DEPTH:\n                raise Unsupported(\"the %s IR", "            if False:\n                raise Unsupported(\"the %s IR", FASTF, "IR depth limit off (contract)")
m("FE17", F, "    if not isinstance(contract, dict):", "    if False:", FASTF, "non-dict contract not refused")
m("FE18", F, "    t = threading.Thread(target=target)", "    return fn()\n    t = threading.Thread(target=target)", FASTF, "no fresh thread: verdict depends on the caller's stack depth")
m("FE19", F, "MAX_NODES = 2000\n", "MAX_NODES = 2000000\n", FASTF, "node limit off")
m("FE20", F, "            if node.value.bit_length() > MAX_INT_BITS:\n                raise Unsupported(\"integer literal larger than %d bits\" % MAX_INT_BITS)\n            return {\"op\": \"lit\", \"v\": node.value}",
  "            return {\"op\": \"lit\", \"v\": node.value}", FASTF, "huge literal limit off")
m("FE21", F, "body = body[1:]  # a leading docstring is only text", "body = body", FASTF, "docstring no longer skipped")
m("FE22", F, 'if ann is not None and not (type(ann) is ast.Name and ann.id == "int"):', "if False:", FASTF, "any annotation accepted")
m("FE23", F, "if fn.name in BUILTIN_NAMES:", "if False:", FASTF, "function named like a builtin accepted")
m("FE24", F, "        if name in cx.params:\n            raise Unsupported", "        if False:\n            raise Unsupported", FASTF, "a parameter hiding min/max/abs accepted")
# ---- frontend additions after the blind review
m("FE25", F, ' and s != "__debug__"', "", FASTF, "__debug__ allowed as a name")
m("FE26", F, 'compile(tree, "<source>", "exec", dont_inherit=True)', "0", FASTF, "no CPython compile check on the source (redundant with the name rules unless CPython refuses something else)")
m("FE27", F, r'NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]{0,63}\Z")', r'NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]{0,63}$")', FASTF, "a name with a trailing newline accepted")
m("FE28", F, " and not keyword.iskeyword(s)", "", FASTF, "keywords allowed as names")
m("FE29", F, "if not isinstance(contract[k], str) or len(contract[k]) > MAX_TEXT:", "if not isinstance(contract[k], str):", FASTF, "no size cap on contract texts")
m("FE30", F, '            if depth > MAX_IR_DEPTH:\n                raise Unsupported("the %s IR', '            if False:\n                raise Unsupported("the %s IR', FASTF, "contract IR depth not limited")
m("FE31", F, "separators=(\",\", \":\"), ensure_ascii=False)", "separators=(\",\", \":\"), ensure_ascii=True)", FASTF, "canon not injective (surrogate pair = emoji)")
m("FE32", F, "if not isinstance(contract[k], str) or len(contract[k]) > MAX_TEXT:", "if len(contract[k]) > MAX_TEXT:", FASTF, "bytes accepted as contract text")
# ---- gate and batch classifier
m("G01", L, 'ALLOWED_AXIOMS = ("propext", "Quot.sound", "Classical.choice")', 'ALLOWED_AXIOMS = ("propext", "Quot.sound", "Classical.choice", "sorryAx")', ["gate", "forgeryAE"], "sorryAx allowed")
m("G02", L, 'if not run["started"] or run["timed_out"] or run["rc"] != 0:', 'if not run["started"] or run["timed_out"]:', ["gate"], "exit code ignored")
m("G03", L, "    if ERR_RE.search(text):", "    if False:", ["gate"], "error lines ignored")
m("G04", L, 'if "sorry" in text:', "if False:", ["gate", "forgeryAE"], "sorry text ignored")
m("G05", L, '    with_ax = [mm for mm in AX_RE.finditer(text) if mm.group("name") == theorem]', '    with_ax = [mm for mm in AX_RE.finditer(text) if mm.group("name").startswith(theorem)]', ["gate"], "axiom report of a theorem whose name only starts like ours")
m("G06", L, '    if bad:\n        return {"accepted": False, "axioms": axs', '    if False:\n        return {"accepted": False, "axioms": axs', ["gate", "forgeryAE"], "disallowed axioms accepted (single)")
m("G07", L, "ok = ran and not has_err and axs is not None and not bad", "ok = ran and axs is not None and not bad", ["gate"], "batch: errors inside a span ignored")
m("G08", L, "has_err = any(a <= ln <= b for ln in err_lines)", "has_err = any(a < ln <= b for ln in err_lines)", ["gate"], "batch: error on the first line of a span missed")
m("G09", L, 'ran = run["started"] and not run["timed_out"] and run["rc"] in (0, 1) and not run.get("tampered")', "ran = True", ["gate"], "batch: timeout accepted")
m("G10", L, "ok = ran and not has_err and axs is not None and not bad", "ok = ran and not has_err and not bad", ["gate"], "batch: a missing axiom report accepted")
m("G11", L, "        first = len(lines) + 1\n        lines.append(\"def impl%d", "        first = len(lines)\n        lines.append(\"def impl%d", ["gate"], "batch spans shifted by one line")
m("G12", L, "bad = [x for x in (axs or []) if x not in ALLOWED_AXIOMS]", "bad = []", ["gate", "forgeryAE"], "batch: disallowed axioms accepted")
m("G13", L, "    if not gen0[\"trusted_location\"]:", "    if False:", ["gate"], "import-path hijack not refused")
m("G14", L, "    if con[\"function\"] != prog[\"name\"] or con[\"params\"] != prog[\"params\"]:", "    if False:", ["e2e"], "contract of another function accepted")
m("G15", L, '    if run.get("tampered"):', "    if False:", ["gate", "forgeryAE"], "a Lean file changed during the run is not noticed (single)")
m("G16", L, "ran = run[\"started\"] and not run[\"timed_out\"] and run[\"rc\"] in (0, 1) and not run.get(\"tampered\")", "ran = run[\"started\"] and not run[\"timed_out\"] and run[\"rc\"] in (0, 1)", ["gate"], "a tampered batch file is not noticed")
# ---- renderer (IR -> Lean text); these change what Lean is asked
m("R01", L, 'return "(E.var %d)" % e["i"]', 'return "(E.var %d)" % (e["i"] + 1)', ["e2e", "evaldiff"], "parameter index shifted")
m("R02", L, 'return "(%d)" % v if v < 0 else "%d" % v', 'return "%d" % v', ["gate"], "negative literal not parenthesised")
m("R03", L, 'at hp %s <;> omega"', 'at hp %s"', ["e2e"], "omega step dropped")
m("R04", L, 'w = " ".join(lit(v) for v in witness)', 'w = " ".join(lit(v) for v in reversed(witness))', ["e2e", "forgeryAE"], "witness arguments reversed")
m("R05", L, '"def pre : E := %s" % lean_expr(contract_ir["pre"]),\n             theorem_correct("correct", "impl", n),', '"def pre : E := (E.lit 1)",\n             theorem_correct("correct", "impl", n),', ["e2e"], "precondition replaced by true")
m("R06", L, '"def spec : E := %s" % lean_expr(contract_ir["spec"]),\n             "def pre : E := %s" % lean_expr(contract_ir["pre"]),\n             theorem_correct("correct", "impl", n),',
  '"def spec : E := %s" % lean_expr(program_ir["body"]),\n             "def pre : E := %s" % lean_expr(contract_ir["pre"]),\n             theorem_correct("correct", "impl", n),', ["e2e"], "spec := impl: everything proves")
m("R07", L, '"def impl : E := %s" % lean_expr(program_ir["body"]),\n             "def spec : E := %s" % lean_expr(contract_ir["spec"]),\n             "def pre : E := %s" % lean_expr(contract_ir["pre"]),\n             theorem_correct',
  '"def impl : E := %s" % lean_expr(contract_ir["spec"]),\n             "def spec : E := %s" % lean_expr(contract_ir["spec"]),\n             "def pre : E := %s" % lean_expr(contract_ir["pre"]),\n             theorem_correct', ["e2e"], "impl := spec: everything proves")
m("R08", L, 'return "(E.%s %s)" % (op, lean_expr(e["a"]))', 'return "(E.%s %s)" % ("neg" if op == "abs" else op, lean_expr(e["a"]))', ["e2e", "evaldiff"], "abs rendered as neg")
# ---- the Lean prelude (the semantics of the IR inside Lean)
P = [("L01", ".min a b => if a.eval env %(le)s b.eval env then a.eval env else b.eval env", ".min a b => if a.eval env %(le)s b.eval env then b.eval env else a.eval env", "min = max"),
     ("L02", ".lt a b => if a.eval env < b.eval env then 1 else 0", ".lt a b => if a.eval env <= b.eval env then 1 else 0", "< read as <="),
     ("L03", ".ite c t e => if c.eval env %(ne)s 0 then t.eval env else e.eval env", ".ite c t e => if c.eval env %(ne)s 0 then e.eval env else t.eval env", "ite branches swapped"),
     ("L04", ".abs a => if a.eval env < 0 then - (a.eval env) else a.eval env", ".abs a => if a.eval env > 0 then - (a.eval env) else a.eval env", "abs wrong"),
     ("L05", ".sub a b => a.eval env - b.eval env", ".sub a b => b.eval env - a.eval env", "sub reversed"),
     ("L06", ".and a b => if a.eval env %(ne)s 0 %(and)s b.eval env %(ne)s 0 then 1 else 0", ".and a b => if a.eval env %(ne)s 0 %(or)s b.eval env %(ne)s 0 then 1 else 0", "and read as or"),
     ("L07", ".not a => if a.eval env = 0 then 1 else 0", ".not a => if a.eval env = 0 then 0 else 1", "not wrong"),
     ("L08", ".mul a b => a.eval env * b.eval env", ".mul a b => a.eval env + b.eval env", "mul read as add"),
     ("L09", ".ne a b => if a.eval env = b.eval env then 0 else 1", ".ne a b => if a.eval env = b.eval env then 1 else 0", "ne wrong")]
for mid, old, new, note in P:
    m(mid, PRE, old % U, new % U, ["evaldiff", "e2e"], note)
# ---- receipt replay (strict equality of the whole receipt apart from wall time, memory and disk locations)
m("P01", L, "        if fe.canon(a) == fe.canon(b):", "        if True:", ["forgeryC"], "replay accepts any receipt")
m("P02", L, '        if not rerun_lean:\n            return ReplayResult(False,', '        if False:\n            return ReplayResult(False,', ["forgeryC"], "replay without Lean accepted")
m("P03", L, '        if receipt.get("status") not in ("PROVEN_BY_LEAN_KERNEL", "REFUTED_BY_LEAN_KERNEL"):', "        if False:", ["forgeryF"], "an UNRESOLVED receipt replays")
m("P04", L, "    def __bool__(self):\n        return self[0]", "    def __bool__(self):\n        return True", ["gate"], "replay result is always truthy")
m("P05", L, '("toolchain", "path")}', '("toolchain", "path"), ("run", "stdout_sha256")}', ["forgeryC"], "the Lean output hash of the deciding run is ignored")
m("P06", L, 'second_kernel=("second_kernel" in receipt))', "second_kernel=False)", ["forgeryG"], "the second kernel is not re-run on replay")
m("P07", L, "    for path in INFORMATIONAL:\n        cur = out", "    for path in INFORMATIONAL | {(\"toolchain\", \"lean_exe_sha256\")}:\n        cur = out", ["forgeryC"], "the Lean binary hash is ignored on replay")
m("P08", L, '    sk = out.get("second_kernel")\n    if isinstance(sk, dict):\n        sk.pop("why", None)', '    sk = out.get("second_kernel")\n    if isinstance(sk, dict):\n        sk.pop("status", None)', ["forgeryG"], "the second kernel status is ignored on replay")
# ---- check() flow
m("K01", L, '    if g["accepted"]:\n        status, model', '    if True:\n        status, model', ["e2e"], "PROVEN whatever Lean said")
m("K02", L, '    if rg["accepted"]:', "    if True:", ["forgeryAE"], "REFUTED whatever Lean said about the witness")
m("K03", L, "    w = find_witness(prog, con)\n    if w is None:", "    w = find_witness(prog, con)\n    if False:", ["e2e", "forgeryAE"], "no witness: still goes to refutation")
m("K04", L, 'if r["status"] == "DISAGREES":', "if False:", ["forgeryG"], "second kernel disagreement ignored")
# ---- process hygiene found by the blind review
m("H01", L, 'run_dir = os.path.abspath(tempfile.mkdtemp(prefix=_LABEL_BAD.sub("_", str(label))[:40] + "-", dir=base))', 'run_dir = os.path.join(base, "shared"); os.makedirs(run_dir, exist_ok=True)', ["forgeryF"], "all runs share one folder (the race)")
m("H02", L, "mem_gib=mem_gib, time_s=time_s, env=lean_env(run_dir))\n    with open(p, \"rb\") as fh:", "mem_gib=mem_gib, time_s=time_s, env=None)\n    with open(p, \"rb\") as fh:", ["forgeryF"], "Lean inherits the caller's environment")
m("H03", L, '        r["tampered"] = fh.read() != data', '        r["tampered"] = False', ["forgeryA"], "a file changed during the run is not noticed")
m("H04", L, '    for variant in {run_dir, run_dir.replace("\\\\", "/"), os.path.normcase(run_dir)}:', "    for variant in []:", ["forgeryF"], "the run folder path leaks into hashes")
m("H05", L, 'bin_digest, nbin = _tree_digest(bin_roots, strict)', "bin_digest, nbin = _tree_digest([], strict)", ["gate"], "the toolchain bin tree is not hashed")
m("H08", L, 'STRICT_TOOLCHAIN = True ', 'STRICT_TOOLCHAIN = False ', ["gate", "forgeryF"], "check() uses the size+mtime cache for the toolchain (strict mode off)")
m("H09", L, "        if hit and hit[0] == key and not strict:", "        if hit and hit[0] == key:", ["gate", "forgeryF"], "strict=True still returns a cached hash")
m("H10", L, '    g = gate(run, "correct")\n    if toolchain_stat_fingerprint() != stat_before:', '    g = gate(run, "correct")\n    if False:', ["gate", "forgeryF"], "a toolchain change DURING the proof run is not noticed")
m("H11", L, '    rg = gate(rrun, "refuted")\n    if toolchain_stat_fingerprint() != stat_before:', '    rg = gate(rrun, "refuted")\n    if False:', ["gate", "forgeryF"], "a toolchain change DURING the refutation run is not noticed")
m("H12", L, '    return sha256_text("\\n".join(parts))\n\n\ndef toolchain_identity', '    return ""\n\n\ndef toolchain_identity', ["gate", "forgeryF"], "the stat fingerprint is constant")
m("H06", L, '            if sig is None or sig != _code_sig(fn.__code__):', "            if False:", ["gate"], "loaded functions are not compared with a fresh compile")
m("H07", L, "            if not same:\n                return (False, \"module-level value", "            if False:\n                return (False, \"module-level value", ["gate"], "module-level constants are not compared")
# ---- identity hardening (amendment 1) and the stricter gate
m("I01", L, "                if k in caches:\n                    continue   # a cache the source itself declares: its content changes legitimately\n                same = r is not _MISSING and type(r) is type(v) and r == v",
  "                if k in caches:\n                    continue   # a cache the source itself declares: its content changes legitimately\n                same = True", ["gate"], "module-level dict/list/set are not compared")
m("I02", L, "                same = r is not _MISSING and type(r) is type(v) and r == v\n            elif isinstance(v, (dict, list, set)):", "                same = r is _MISSING or (type(r) is type(v) and r == v)\n            elif isinstance(v, (dict, list, set)):", ["gate"], "a constant deleted by a forged module is not a difference")
m("I03", L, "                    if not (isinstance(r, type) and r.__module__ == mod.__name__):", "                    if False:", ["gate"], "a class deleted by a forged module is not a difference")
m("I04", L, "                elif not (isinstance(r, types.FunctionType) and r.__module__ == mod.__name__):", "                elif False:", ["gate"], "a function replaced in-process by one from another module is not noticed")
m("I05", L, '    fixed = ("lr3_frontend", "lr3_lean", "lean_run", "second_opinion")', '    fixed = ("lr3_frontend", "lr3_lean", "lean_run")', ["gate"], "second_opinion is not one of the recorded modules")
m("I06", L, '        importlib.import_module("second_opinion")', "        pass", ["gate"], "second_opinion is not imported before the identity is taken")
m("I07", L, "        if os.path.normcase(os.path.dirname(os.path.realpath(f))) in own:\n            if not str(f).endswith(\".py\"):", "        if False:\n            if not str(f).endswith(\".py\"):", ["gate"], "other loaded modules of the two folders are not verified")
m("I08", L, "        finally:\n            sys.path[:] = saved_path", "        finally:\n            pass", ["gate"], "the verifier leaves the sys.path growth of the re-executed module code")
m("I09", L, 'RUNTIME_CACHES = frozenset({"_FILE_HASH", "_TOOL"})', 'RUNTIME_CACHES = frozenset({"_FILE_HASH", "_TOOL", "INFORMATIONAL"})', ["gate"], "the replay-exemption set is treated as a cache")
m("J01", L, '    if BARE_ERR_RE.search(text):\n        return {"accepted": False, "axioms": None, "why": "lean printed an error line"}', '    if False:\n        return {"accepted": False, "axioms": None, "why": "lean printed an error line"}', ["gate"], "gate: a bare 'error:' line is ignored")
m("J02", L, '    if EXIT_WARNING in text:\n        return {"accepted": False, "axioms": None, "why": "the file ends', '    if False:\n        return {"accepted": False, "axioms": None, "why": "the file ends', ["gate"], "gate: Lean's #exit warning is ignored")
m("J03", L, "    if len(with_ax) + len(without_ax) > 1:", "    if False:", ["gate"], "gate: two reports for one theorem are accepted")
m("J04", L, "        if cnt > 1:\n            axioms[nm] = None", "        if False:\n            axioms[nm] = None", ["gate"], "batch: two reports for one program are accepted")
m("J05", L, ' and not run.get("tampered") and EXIT_WARNING not in text and not BARE_ERR_RE.search(text)', ' and not run.get("tampered")', ["gate"], "batch: the #exit warning and a bare error line are ignored")
m("J06", L, 'if name in fixed or name == "__main__" or not f', 'if name in fixed or False or not f', ["gate"], "the entry script is verified against itself (its run-time state looks like a forgery)")
# ---- tools/verify_receipt.py: the independent check of a receipt
VR = "tools/verify_receipt.py"
m("V01", VR, "sys.pycache_prefix = PYC_PREFIX ", "pass ", ["verifyreceipt"], "the bytecode cache is not redirected: planted bytecode of the chamber is loaded")
m("V02", VR, '    if rstatus == "FAILED":\n        print("  RESULT: FAILED - the code in this folder', '    if False:\n        print("  RESULT: FAILED - the code in this folder', ["verifyreceipt"], "a chamber that differs from the approved release is still replayed")
m("V03", VR, '        code = 0\n    elif sk.get("status") == "COULD_NOT_RUN":', '        code = 10\n    elif sk.get("status") == "COULD_NOT_RUN":', ["verifyreceipt"], "AGREES does not give exit 0")
m("V04", VR, 'elif sk.get("status") == "AGREES":', 'elif sk.get("status") in ("AGREES", "COULD_NOT_RUN"):', ["verifyreceipt"], "a second kernel that could not run counts as agreement")
m("V05", VR, '    if code != 0 and "--require-second-kernel" in flags:', "    if False:", ["verifyreceipt"], "--require-second-kernel is ignored")
m("V06", VR, '                problems.append("%s is not part of the approved release" % plain(rel, 120))', "                pass", ["verifyreceipt"], "an extra file in candidate/ or tools/ is not noticed")
m("V07", VR, "            elif sha256_file(os.path.join(base, n)) != man[rel]:", "            elif False:", ["verifyreceipt"], "an edited file is not noticed")
m("V08", VR, '    if not ok:\n        print("  RESULT: FAILED - the receipt is not reproduced', '    if False:\n        print("  RESULT: FAILED - the receipt is not reproduced', ["verifyreceipt"], "a failed replay is not a failure")
m("K10", L, "    if generator_identity() != gen0:", "    if False:", ["gate"], "the generator identity is not looked at again before a receipt leaves")
m("K11", L, "    if toolchain_stat_fingerprint() != stat0:", "    if False:", ["gate"], "the toolchain fingerprint is not looked at again at the end (second kernel)")
m("K12", L, '    if toolchain_stat_fingerprint() != stat_before:\n        return unresolved("a toolchain file changed (size or mtime) while the toolchain was being hashed', '    if False:\n        return unresolved("a toolchain file changed (size or mtime) while the toolchain was being hashed', ["gate"], "a toolchain file swapped while it is being hashed is not noticed")
m("K13", L, "            if not any(rp == r or rp.startswith(r + os.sep) for r in std_roots):", "            if False:", ["gate"], "a stand-in for a standard-library module is not noticed")
m("K14", L, '            if not str(f).endswith(".py"):', "            if False:", ["gate"], "a sourceless module of the audited folders is verified against nothing")
m("K15", L, "        if type(mod) is not types.ModuleType:", "        if False:", ["gate"], "a module object given a foreign class is not noticed")
m("K16", L, "            elif isinstance(v, types.ModuleType):\n                same = r is v", "            elif isinstance(v, types.ModuleType):\n                same = True", ["gate"], "an import rebound to a stand-in object is not noticed")
m("K17", L, "    return (type(c).__name__, repr(c))", "    return (None, c)", ["gate"], "constants of code objects are compared by value only (3 == 3.0)")
m("K18", L, "    for path in INFORMATIONAL:\n        cur = rec\n", "    for path in ():\n        cur = rec\n", ["gate"], "the exempt slots of a receipt are not validated")
m("K19", L, "        if _unencodable(receipt):", "        if False:", ["gate"], "a lone surrogate in a receipt is not refused")
m("K20", L, '        if fresh.get("status") not in ("PROVEN_BY_LEAN_KERNEL", "REFUTED_BY_LEAN_KERNEL"):\n            return ReplayResult(False, "the fresh run did not reach', '        if False:\n            return ReplayResult(False, "the fresh run did not reach', ["gate"], "a fresh run without a verdict is not named")
m("K21", L, '    root = lean_run.windows_dir()    # from the Windows API, not from the caller\'s environment\n    return {"SystemRoot": root, "windir": root, "SYSTEMDRIVE": os.path.splitdrive(root)[0], "PATH": os.path.join(TOOLCHAIN', '    root = os.environ.get("SystemRoot", "C:/Windows")\n    return {"SystemRoot": root, "windir": root, "SYSTEMDRIVE": os.path.splitdrive(root)[0], "PATH": os.path.join(TOOLCHAIN', ["gate"], "Lean's environment takes SystemRoot from the caller")
m("K22", "tools/second_opinion.py", "    root = lean_run.windows_dir()    # from the Windows API, not from the caller's environment", '    root = os.environ.get("SystemRoot", "C:/Windows")', ["gate"], "the second kernel's environment takes SystemRoot from the caller")
m("K23", L, '(?P<col>\\d+)(?:-\\d+:\\d+)?: error", re.M)', '(?P<col>\\d+): error", re.M)', ["gate"], "Lean's end-position error format is not an error")
m("K24", L, 'BARE_ERR_RE = re.compile(r"(?mi)^[ \\t]*error:")', 'BARE_ERR_RE = re.compile(r"(?mi)^\\s*error:")', ["gate"], "the bare-error pattern is quadratic on blank lines")
m("K25", L, "            if os.path.isfile(p):\n                folder.append(", "            if False:\n                folder.append(", ["gate"], "the folder hash binds no file")
m("V09", VR, "if os.path.isfile(os.path.join(base, n)))   # a sourceless .pyc or a planted helper is a file that is not in the release", "if os.path.isfile(os.path.join(base, n)) and not n.endswith('.pyc'))", ["verifyreceipt"], "a sourceless .pyc in tools/ is not looked at by the release comparison")
m("V10", VR, '            if os.path.isdir(os.path.join(base, n)) and n != "__pycache__":', "            if False:", ["verifyreceipt"], "a package directory in tools/ is not looked at by the release comparison")
# ---- the witness and precondition search
m("S01", L, "        pair = _pair_pool(*irs)", "        pair = []", ["gate"], "no pair-arithmetic pool")
m("S02", L, "                if i > 0 and r < 0.30:", "                if False:", ["gate"], "no copy moves in the sampler")
m("S03", L, "        if evals > max_evals:\n            raise _Spent()", "        if False:\n            raise _Spent()", ["gate"], "no evaluation budget")
m("S04", L, "    if not _has_var(pre):", "    if True:", ["gate"], "every precondition treated as closed")
m("S05", L, 'fe.ev(pre, [0] * n) != 0 else ("unsatisfiable", None)', 'fe.ev(pre, [0] * n) != 0 else ("satisfiable", None)', ["gate"], "a closed false precondition reported satisfiable")
# ---- second opinion
m("SO1", "tools/second_opinion.py", "    if not export_has_theorem(export_path, theorem):", "    if False:", ["forgeryG"], "no check that the export holds the theorem (the count check is a second defence: expected equivalent)")
m("SO2", "tools/second_opinion.py", "    elif r3[\"rc\"] == 0 and m and int(m.group(1)) >= 1:", "    elif r3[\"rc\"] == 0:", ["forgeryG"], "nanoda exit 0 is enough (the theorem check is a second defence: expected equivalent)")
m("SO4", "tools/second_opinion.py", "    env = minimal_env(d)\n    env[\"LEAN_PATH\"]", "    env = dict(os.environ)\n    env[\"LEAN_PATH\"]", ["forgeryG"], "second kernel steps inherit the caller's environment (expected equivalent: only LEAN_PATH/SYSROOT matter and G has no hostile-env test yet)")
# ---- lean_run
m("LR1", "tools/lean_run.py", "    mem_gib = float(mem_gib)   # a bad argument must fail HERE, before anything is started\n    time_s = float(time_s)", "    pass", ["forgeryF"], "a bad argument no longer fails before the process starts")
m("LR2", "tools/lean_run.py", "        k32.CloseHandle(job)   # KILL_ON_JOB_CLOSE", "        pass   # KILL_ON_JOB_CLOSE", ["forgeryF"], "the job handle is never closed (a child could outlive the call): expected equivalent for tests that let Lean finish")
# ---- AMENDMENT 3 (blind review of v0.4). Killers are the suites that hold the new checks: frontend (the Python-only cookie checks, seconds), gate (the C2/C3 block, which runs no Lean but sits at the END of the long suite), verifyreceipt.
# C1: a text that means one program as a str and another as the file it is saved as is refused (candidate/lr3_frontend.py parse_function)
m("C101", F, 'same_as_file = _run_fresh(lambda: ast.dump(ast.parse(source.encode("utf-8"))) == ast.dump(tree))', "same_as_file = True", ["frontend"], "the str-vs-file guard is gone: no refusal for a differing tree, none for a file that does not parse")
m("C102", F, 'same_as_file = _run_fresh(lambda: ast.dump(ast.parse(source.encode("utf-8"))) == ast.dump(tree))', 'same_as_file = _run_fresh(lambda: (ast.dump(ast.parse(source.encode("utf-8"))), True)[1])', ["frontend"], "the guard parses the file reading but compares nothing (a differing tree is accepted, an undecodable file is still refused)")
m("C103", F, 'raise Unsupported("the text read as a file (its UTF-8 bytes) does not parse: %s" % type(ex).__name__)', "same_as_file = True", ["frontend"], "a text whose file reading does not parse is accepted (the differing-tree refusal stays)")
# C2: a PANIC line (candidate/lr3_lean.py: PANIC_RE, gate, classify_batch)
m("C201", L, '    if PANIC_RE.search(text):\n        return {"accepted": False, "axioms": None, "why": "lean printed a PANIC line"}', '    if False:\n        return {"accepted": False, "axioms": None, "why": "lean printed a PANIC line"}', ["gate"], "gate: a PANIC line is ignored")
m("C202", L, " and not BARE_ERR_RE.search(text) and not PANIC_RE.search(text)\n", " and not BARE_ERR_RE.search(text)\n", ["gate"], "batch: a PANIC line is ignored (the batch keeps accepting)")
m("C203", L, 'PANIC_RE = re.compile(r"PANIC at |INTERNAL PANIC")', 'PANIC_RE = re.compile(r"PANIC at ")', ["gate"], "the PANIC pattern misses the 'INTERNAL PANIC' spelling")
m("C204", L, 'PANIC_RE = re.compile(r"PANIC at |INTERNAL PANIC")', 'PANIC_RE = re.compile(r"(?m)^[ \\t]*(?:PANIC at |INTERNAL PANIC)")', ["gate"], "the PANIC pattern is anchored to the start of a line again (a PANIC glued to earlier output, after a bare carriage return or inside a line is not found; the missing anchor was the mutation before the round-2 fix, the anchor is the fault now)")
m("C205", L, 'PANIC_RE = re.compile(r"PANIC at |INTERNAL PANIC")', 'PANIC_RE = re.compile(r"\\bPANIC at |\\bINTERNAL PANIC")', ["gate"], "the PANIC pattern needs a word boundary in front ('abcPANIC at ...' is not found; the missing boundary was the mutation before the round-2 fix, the boundary is the fault now)")
m("C206", L, 'PANIC_RE = re.compile(r"PANIC at |INTERNAL PANIC")', 'PANIC_RE = re.compile(r"PANIC at |INTERNAL PANIC", re.I)', ["gate"], "the PANIC pattern ignores case (the lowercase word refuses)")
# C3: a ';' in the second kernel's work folder (tools/second_opinion.py)
SO = "tools/second_opinion.py"
m("C301", SO, '    if ";" in d:\n', "    if False:\n", ["gate"], "second_opinion runs from a work folder whose path holds ';' (LEAN_PATH split)")
m("C302", SO, "            os.rmdir(d)\n", "            pass\n", ["gate"], "the refused private folder is left behind")
m("C303", SO, '"steps": {}, "status": "COULD_NOT_RUN",', '"steps": {}, "status": "AGREES",', ["gate"], "a ';' in the work folder is answered with AGREES")
# C4: tools/verify_receipt.py (the same file design in v0.4's verify_receipt4.py)
m("C401", VR, "object_pairs_hook=_no_duplicate_keys, ", "", ["verifyreceipt"], "a repeated key in the receipt or the contract is read (the last one wins)")
m("C402", VR, ", parse_constant=_bad_constant)", ")", ["verifyreceipt"], "NaN and Infinity in the receipt or the contract are read")
m("C403", VR, "    if man is None:\n        code = 12\n", "    if False:\n        code = 12\n", ["verifyreceipt"], "--release none exits like a checked release (10/11/0), not 12")
m("C404", VR, "    if want_sha is not None and msha != want_sha:", "    if False:", ["verifyreceipt"], "--release-sha256 is accepted but never compared with the manifest file")
m("C405", VR, "    return ascii(str(x))[1:-1][:n]", "    return str(x)[:n]", ["verifyreceipt"], "plain() does not escape: receipt text can forge a line of the output")
m("C406", VR, 'print("  RESULT: %s (receipt status %s)" % (', 'print("  RESULT: %s%.0s" % (', ["verifyreceipt"], "the RESULT line no longer names the receipt status")
m("C407", VR, 'if val is None or len(val) != 64 or any(c not in "0123456789abcdef" for c in val):', "if val is None:", ["verifyreceipt"], "a malformed --release-sha256 is not refused with exit 2")
m("C408", VR, 'pinned = "the sha256 asked for with --release-sha256" if want_sha is not None else "NOT pinned: no --release-sha256 was given, so a folder that rewrote its own manifest would pass"', 'pinned = "the sha256 asked for with --release-sha256"', ["verifyreceipt"], "an unpinned release comparison claims to be pinned")
m("C409", VR, "plain(os.path.basename(release_path), 120), msha, pinned)", "plain(os.path.basename(release_path), 120), msha[:16], pinned)", ["verifyreceipt"], "the release line prints a prefix of the manifest hash instead of all 64 digits")

# ---- AMENDMENT 3, ADDENDUM A (round 2). Re-anchored above, each with the meaning and the killer it had: V06, K24, C101, C102, C203, C204, C205, C206, C407, C409 (C204 and C205 are the property that the old mutants tested in the OTHER direction: the live pattern is no longer anchored
# and has no word boundary, so the mutants now ADD the anchor and the boundary). New mutants below: R1 (the guard on a fresh thread), R2 (the coding-line rule), R3 (PANIC anywhere in the output, 'Error:' in any case), R4 (the option parser), R5 (manifest text and stdout), R6 (the manifest read once).
# R1 / R2: candidate/lr3_frontend.py. The cheapest killer is the frontend suite (seconds); the helper is also called directly by its table of 43 texts.
m("C104", F, 'same_as_file = _run_fresh(lambda: ast.dump(ast.parse(source.encode("utf-8"))) == ast.dump(tree))', 'same_as_file = ast.dump(ast.parse(source.encode("utf-8"))) == ast.dump(tree)', ["frontend"], "R1: the comparison of the two readings runs on the CALLER's stack again (the verdict depends on how deep the caller is)")
m("C105", F, "    cookie = _non_utf8_coding_line(source)\n", "    cookie = None\n", ["frontend"], "R2: the coding-line rule is off (every coding line is accepted when the two trees are equal)")
m("C106", F, 'for line in re.split(r"\\r\\n|\\r|\\n", source, 2)[:2]:', 'for line in re.split(r"\\r\\n|\\r|\\n", source, 2)[:1]:', ["frontend"], "R2: the rule looks at line 1 only (a coding line on line 2 is missed)")
m("C107", F, 'utf8 = codecs.lookup(m.group(1)).name == "utf-8"', 'utf8 = m.group(1) == "utf-8"', ["frontend"], "R2: the name is compared with the literal 'utf-8' instead of the codec lookup ('utf8', 'UTF-8', 'utf_8', 'U8' are refused)")
m("C108", F, 'utf8 = codecs.lookup(m.group(1)).name == "utf-8"', "utf8 = True", ["frontend"], "R2: every coding line is taken for UTF-8 by the helper (it never names a codec)")
m("C109", F, "            except (LookupError, ValueError):\n                utf8 = False\n", "            except (LookupError, ValueError):\n                utf8 = True\n", ["frontend"], "R2: a coding line that names an UNKNOWN codec counts as UTF-8 (reachable only through the helper: parse_function refuses such a text earlier, as 'read as a file ... does not parse')")
m("C110", F, "                return m.group(1)[:40]\n", "                return m.group(1)\n", ["frontend"], "R2: the codec name in the reason is not cut to 40 characters")
m("C111", F, '([-\\w.]+)", re.ASCII)', '([-\\w.]+)")', ["frontend"], "R2: the coding-line pattern reads Unicode letters as part of the name (CPython reads ASCII word characters only)")
m("C112", F, 'COOKIE_RE = re.compile(r"^[ \\t\\f]*#', 'COOKIE_RE = re.compile(r"^[ \\t]*#', ["frontend"], "R2: a form feed in front of the hash is not allowed (CPython allows it)")
m("C113", F, 'coding[:=][ \\t]*([-\\w.]+)', 'coding[:][ \\t]*([-\\w.]+)', ["frontend"], "R2: only 'coding:' is read, not 'coding=' ('#coding=latin-1' and the vim 'fileencoding=' form are missed)")
# R3: candidate/lr3_lean.py (the cheapest killer is the gate suite, whose last block runs no Lean)
m("C207", L, 'BARE_ERR_RE = re.compile(r"(?mi)^[ \\t]*error:")', 'BARE_ERR_RE = re.compile(r"(?m)^[ \\t]*error:")', ["gate"], "R3: the bare-error pattern is case-sensitive again ('Error: index out of bounds' is not found)")
m("C208", L, 'PANIC_RE = re.compile(r"PANIC at |INTERNAL PANIC")', 'PANIC_RE = re.compile(r"PANIC at|INTERNAL PANIC")', ["gate"], "R3: no blank is needed after 'PANIC at' (the pinned gap closes: 'PANIC at' at the end of a line is refused)")
# R4 / R5 / R6: tools/verify_receipt.py (the same file design in v0.4's verify_receipt4.py). The killer is the verifier's suite: the new checks of the block that runs no replay come first.
m("C410", VR, '            print("unknown option %s: nothing was verified (the options are --release <json>|none, --release-sha256 <hex>, --require-second-kernel)" % plain(a, 60))\n            return 2\n', "            pass\n", ["verifyreceipt"], "R4: an unknown option is ignored (a '--release-sha256=<hex>' leaves the pin silently off)")
m("C411", VR, '        elif a.startswith("--"):\n', '        elif a.startswith("--") and "=" in a:\n            pass\n        elif a.startswith("--"):\n', ["verifyreceipt"], "R4: an option spelt with '=' is ignored (only the exact word is an option)")
m("C412", VR, '    if release == "none" and want_sha is not None:\n', "    if False:\n", ["verifyreceipt"], "R4: '--release none' together with a pin is allowed (the pin is never used)")
m("C413", VR, "                if release is not None:\n", "                if False:\n", ["verifyreceipt"], "R4: '--release' may be given twice (the last one wins)")
m("C414", VR, "                if want_sha is not None:\n                    print(", "                if False:\n                    print(", ["verifyreceipt"], "R4: '--release-sha256' may be given twice (the last one wins)")
m("C415", VR, 'if val is None or val.startswith("--"):', "if val is None:", ["verifyreceipt"], "R4: an option word after '--release' is taken for the manifest file name")
m("C416", VR, "    if len(pos) != 4:\n", "    if len(pos) < 4:\n", ["verifyreceipt"], "R4: more than four positional arguments are accepted (a unicode dash, a single dash or an empty argument is silently dropped)")
m("C417", VR, "plain(a, 60))\n            return 2", "a)\n            return 2", ["verifyreceipt"], "R5: the unknown option is printed raw (a carriage return in it forges a line)")
m("C418", VR, 'problems.append("%s is not part of the approved release" % plain(rel, 120))', 'problems.append("%s is not part of the approved release" % rel)', ["verifyreceipt"], "R5: a file name that is not part of the release is printed raw")
m("C419", VR, 'problems.append("%s differs from the approved release" % plain(rel, 120))', 'problems.append("%s differs from the approved release" % rel)', ["verifyreceipt"], "R5: a file name that differs from the release is printed raw")
m("C420", VR, 'plain("%s/%s" % (sub, n), 120))', '("%s/%s" % (sub, n)))', ["verifyreceipt"], "R5: the name of a directory in candidate/ or tools/ is printed raw")
m("C421", VR, 'problems.append("%s of the approved release is missing" % plain(rel, 120))', 'problems.append("%s of the approved release is missing" % rel)', ["verifyreceipt"], "R5: a manifest KEY is printed raw (a key with a line break forges a RESULT line)")
m("C422", VR, "plain(os.path.basename(release_path), 120), msha, pinned)", "os.path.basename(release_path), msha, pinned)", ["verifyreceipt"], "R5: the manifest file name in the OK line is printed raw")
m("C423", VR, "% (plain(release_path), msha, want_sha), None", "% (release_path, msha, want_sha), None", ["verifyreceipt"], "R5: the manifest path in the pin-mismatch line is printed raw")
m("C424", VR, "% (plain(release_path), type(ex).__name__), None", "% (release_path, type(ex).__name__), None", ["verifyreceipt"], "R5: the manifest path in the 'cannot be read' line is printed raw")
m("C425", VR, '% plain(PYC_PREFIX, 200))', '% PYC_PREFIX)', ["verifyreceipt"], "R5: the bytecode folder path in the header line is printed raw (a TEMP folder with a character the console cannot print ends the verifier before it verifies anything)")
m("C426", VR, 'sys.stdout.reconfigure(errors="backslashreplace")', "pass", ["verifyreceipt"], "R5: stdout is not switched to 'backslashreplace' (any raw character the console cannot print raises UnicodeEncodeError, exit 1 = FAILED)")
m("C427", VR, "        msha = hashlib.sha256(raw).hexdigest()\n", "        msha = sha256_file(release_path)\n", ["verifyreceipt"], "R6: the hash is taken from a SECOND read of the manifest file (the hash can be of one text and the parse of another)")
m("C428", VR, "        doc = parse_json(raw)\n", "        doc = load_json(release_path)\n", ["verifyreceipt"], "R6: the manifest is parsed from a SECOND read (the hash is of the first read)")


only = None
if "--only" in sys.argv:
    only = set(sys.argv[sys.argv.index("--only") + 1].split(","))
control_only = "--control" in sys.argv

if "--dry" in sys.argv:   # no Lean, no suites, nothing copied: only the mutants themselves (the id is unique, the killers exist, the snippet occurs exactly once in the live file, old != new, the mutated Python compiles)
    bad_dry = 0
    n_dry = 0
    seen_ids = set()
    for mu in M:
        if mu["id"] in seen_ids:
            print("%s: the id is used twice" % mu["id"])
            bad_dry += 1
        seen_ids.add(mu["id"])
        if only and mu["id"] not in only:
            continue
        n_dry += 1
        problem = None
        if [k for k in mu["killers"] if k not in KILLERS]:
            problem = "unknown killer(s): %s" % [k for k in mu["killers"] if k not in KILLERS]
        src = open(os.path.join(ROOT, mu["file"]), "rb").read().decode("utf-8")
        n_occ = src.count(mu["old"])
        if problem is None and n_occ != 1:
            problem = "the snippet occurs %d times in the live file (it must occur exactly once)" % n_occ
        if problem is None and mu["old"] == mu["new"]:
            problem = "old and new are the same text"
        if problem is None and mu["file"].endswith(".py"):
            try:
                compile(src.replace(mu["old"], mu["new"]), mu["file"], "exec")
            except SyntaxError as ex:
                problem = "the mutated file does not compile (%s)" % ex
        if problem:
            bad_dry += 1
            print("%s: %s: %r" % (mu["id"], problem, mu["old"][:70]))
    print("DRY RUN: %d mutants checked, %d with a problem" % (n_dry, bad_dry))
    sys.exit(1 if bad_dry else 0)


def make_root(mid):
    d = os.path.join(OUT, mid)
    if os.path.isdir(d):
        shutil.rmtree(d)
    os.makedirs(d)
    for sub in ("candidate", "tools", "tests"):
        shutil.copytree(os.path.join(ROOT, sub), os.path.join(d, sub), ignore=shutil.ignore_patterns("__pycache__", "*.pyc"))
    return d


def run_killer(d, name, mid):
    script, args, mem, tmo = KILLERS[name]
    r = lean_run.run([PY, "-I", "-B", os.path.join(d, script), d] + args, d, os.path.join(OUT, "_logs"), "%s-%s" % (mid, name), mem_gib=mem, time_s=tmo)
    text = r["stdout"] + "\n" + r["stderr"]
    lines = [x for x in text.splitlines() if x.strip()]
    wrong = [x for x in lines if x.rstrip().endswith("WRONG") or " WRONG " in x or "DISAGREE" in x or "FAIL" in x or "Traceback" in x]
    return {"killer": name, "rc": r["rc"], "timed_out": r["timed_out"], "wall_s": round(r["wall_s"], 1), "peak_gib": round(r["peak_gib"], 2),
            "first_signal": (wrong[0] if wrong else (lines[-1] if lines else ""))[:260]}


os.makedirs(os.path.join(OUT, "_logs"), exist_ok=True)
results = []
# control: the unmutated copy must pass every suite that any mutant uses
d0 = make_root("M00")
used = sorted({k for x in M for k in x["killers"]})
control = []
for k in used:
    res = run_killer(d0, k, "M00")
    control.append(res)
    print("CONTROL M00 %-10s rc=%s wall=%ss %s" % (k, res["rc"], res["wall_s"], "" if res["rc"] == 0 else "<-- the clean copy FAILS this suite: " + res["first_signal"]), flush=True)
if any(c["rc"] != 0 for c in control):
    print("CONTROL FAILED: fix the suites before trusting any mutant result")
    json.dump({"control": control}, open(os.path.join(ROOT, "results", "mutation-check.json"), "w"), indent=1)
    sys.exit(2)
if control_only:
    sys.exit(0)
for mu in M:
    if only and mu["id"] not in only:
        continue
    d = make_root(mu["id"])
    p = os.path.join(d, mu["file"])
    src = open(p, "rb").read().decode("utf-8")
    if src.count(mu["old"]) != 1:
        print("%s: SNIPPET NOT UNIQUE/PRESENT (%d occurrences): %r" % (mu["id"], src.count(mu["old"]), mu["old"][:60]), flush=True)
        results.append(dict(mu, status="BAD-SNIPPET", occurrences=src.count(mu["old"])))
        continue
    open(p, "wb").write(src.replace(mu["old"], mu["new"]).encode("utf-8"))
    if p.endswith(".py"):
        try:
            py_compile.compile(p, doraise=True)
        except py_compile.PyCompileError as ex:
            print("%s: DOES NOT COMPILE (%s) - not counted" % (mu["id"], str(ex)[:80]), flush=True)
            results.append(dict(mu, status="NO-COMPILE"))
            continue
    status, runs = "SURVIVED", []
    for k in mu["killers"]:
        res = run_killer(d, k, mu["id"])
        runs.append(res)
        if res["rc"] != 0 or res["timed_out"]:
            status = "KILLED"
            break
    results.append(dict(mu, status=status, runs=runs))
    print("%-5s %-8s %-52s %s" % (mu["id"], status, mu["note"][:52], ("by %s: %s" % (runs[-1]["killer"], runs[-1]["first_signal"][:110])) if status == "KILLED" else "(ran %s)" % ",".join(r["killer"] for r in runs)), flush=True)
killed = [r for r in results if r["status"] == "KILLED"]
surv = [r for r in results if r["status"] == "SURVIVED"]
print("MUTANTS: %d run | %d killed | %d survived | %d bad snippet/no compile" % (len(results), len(killed), len(surv), len(results) - len(killed) - len(surv)))
for r in surv:
    print("  SURVIVOR %s %s: %s" % (r["id"], r["file"], r["note"]))
json.dump({"control": control, "results": results}, open(os.path.join(ROOT, "results", "mutation-check%s.json" % ("-subset" if only else "")), "w"), indent=1, default=str)
