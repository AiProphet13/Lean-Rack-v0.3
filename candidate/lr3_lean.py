"""lr3_lean.py - Lean Rack v0.3, stages L, K and R: IR -> generated Lean file -> real Lean run -> verdict gate -> receipt -> replay. ASCII only (the Lean text lives in prelude.lean). CANDIDATE.

What the Lean KERNEL checks here: for the Lean data term this module writes, "for all integers satisfying the precondition, eval(impl) = eval(spec)" (theorem `correct`), or its negation with a
witness (theorem `refuted`). What it does NOT check: that Python-to-IR (lr3_frontend.py) is faithful to CPython, that the contract says what the owner means, that the toolchain is bug-free.
Statuses are exactly PROVEN_BY_LEAN_KERNEL, REFUTED_BY_LEAN_KERNEL, UNRESOLVED. Nothing here says 'bounded' or 'tested'.

Process hygiene (found by the blind review of this chamber): every Lean run happens in its OWN freshly created folder under an absolute path (no two runs can share or overwrite a file),
with a minimal environment (no inherited LEAN_PATH etc.), and the file is re-read after the run to prove Lean read what we wrote. The receipt binds the whole toolchain that Lean loads
(every exe/dll in bin and every Init olean) and the exact code of the generator modules that ran (loaded code objects are compared with a fresh compile of the source file, so a planted
__pycache__ cannot stand in for the hashed source).
"""
import hashlib
import itertools
import json
import os
import random
import re
import shutil
import sys
import tempfile
import types

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "tools"))
import lean_run  # noqa: E402
import lr3_frontend as fe  # noqa: E402

SCHEMA = "eden.lean-rack.receipt/4"
ALLOWED_AXIOMS = ("propext", "Quot.sound", "Classical.choice")
SCOPE = ("for ALL mathematical integers satisfying the precondition, in the Lean model of the translated program; "
         "the Python-to-IR translation, the contract text and the Lean toolchain are trusted, not proven")
SCOPE_REFUTED = ("REFUTED: the integer witness shown satisfies the precondition and, in the Lean model of the translated program, the program and the spec give different results there; "
                 "this says nothing about other inputs; the Python-to-IR translation, the contract text and the Lean toolchain are trusted, not proven")
TOOLCHAIN = os.environ.get("LEAN_RACK_TOOLCHAIN") or sys.exit("LEAN_RACK_TOOLCHAIN is not set: set it to the folder of the Lean toolchain 4.36.0-rc1 (the folder that holds bin and lib)")
LEAN_EXE = os.path.join(TOOLCHAIN, "bin", "lean.exe")

PRELUDE = open(os.path.join(HERE, "prelude.lean"), "rb").read().decode("utf-8")
NE = "\u2260"
TURNSTILE = "\u22a2"
ARROW = "\u2192"


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha256_text(s):
    return sha256_bytes(s.encode("utf-8", "surrogatepass"))


def file_sha256(path):
    with open(path, "rb") as fh:
        return sha256_bytes(fh.read())


# ---------------------------------------------------------------- what exactly ran: generator code and toolchain
_FILE_HASH = {}
# module-level containers that legitimately change while this module runs (caches). verify_loaded_code reads THIS declaration from a fresh execution of the source, never from the running module.
RUNTIME_CACHES = frozenset({"_FILE_HASH", "_TOOL"})


def _cached_file_hash(path, strict=False):
    """sha256 of a file. strict=False reuses a cached hash while (size, mtime) are unchanged - that is NOT integrity against someone who controls the file (bytes can change and the timestamp be restored),
    it is only a speed-up; strict=True always re-reads the file. A file that changes while it is read is re-read."""
    for _ in range(3):
        st = os.stat(path)
        key = (st.st_size, st.st_mtime_ns)
        hit = _FILE_HASH.get(path)
        if hit and hit[0] == key and not strict:
            return hit[1]
        h = hashlib.sha256()
        with open(path, "rb") as fh:
            for chunk in iter(lambda: fh.read(1 << 20), b""):
                h.update(chunk)
        st2 = os.stat(path)
        if (st2.st_size, st2.st_mtime_ns) == key:
            _FILE_HASH[path] = (key, h.hexdigest())
            return h.hexdigest()
    raise RuntimeError("file changes while it is being hashed: %s" % path)


def _const_sig(c):
    """a constant of a code object compared by TYPE and value: 1, 1.0 and True are three different constants, 0.0 and -0.0 too"""
    if isinstance(c, types.CodeType):
        return _code_sig(c)
    if isinstance(c, (tuple, frozenset)):
        items = [_const_sig(x) for x in c]
        return (type(c).__name__, tuple(items) if isinstance(c, tuple) else tuple(sorted(items, key=repr)))
    return (type(c).__name__, repr(c))


def _code_sig(code):
    return (code.co_code, tuple(_const_sig(c) for c in code.co_consts), code.co_names, code.co_varnames, code.co_freevars, code.co_cellvars, code.co_argcount, code.co_kwonlyargcount,
            code.co_posonlyargcount, code.co_flags, code.co_stacksize, code.co_exceptiontable, code.co_qualname)


def _code_index(code, out):
    out[(code.co_qualname, code.co_firstlineno)] = _code_sig(code)
    for c in code.co_consts:
        if isinstance(c, types.CodeType):
            _code_index(c, out)
    return out


_MISSING = object()


def _functions_of(label, av):
    """(label, function) pairs hidden in a class attribute: plain functions, static/class methods, the three functions of a property"""
    f = av.__func__ if isinstance(av, (staticmethod, classmethod)) else av
    if isinstance(f, property):
        return [(label + "." + part, g) for part, g in (("fget", f.fget), ("fset", f.fset), ("fdel", f.fdel)) if isinstance(g, types.FunctionType)]
    return [(label, f)] if isinstance(f, types.FunctionType) else []


def verify_loaded_code(modname):
    """(ok, why): does the code that is RUNNING for this module equal a fresh compile of its source file? A planted __pycache__\\*.pyc with a matching header would otherwise be loaded in place of the
    source whose hash we record. STATELESS on purpose: nothing is cached, because a cache that lives in a module of this folder can be pre-filled by the very bytecode that is being checked
    (found by the attack port of v0.4); a full check of one module costs about 4 ms.
    Checked: every function and method of the module (property functions included) against the fresh compile; every module-level function and class the source defines is present and was defined by
    this module; every module-level constant and every module-level dict/list/set - except the caches that the SOURCE declares in RUNTIME_CACHES - equals a fresh execution of the source (a name that
    the source defines and the running module lacks is a difference). NOT compared: data attributes of classes (none of these modules has one that matters).
    LIMIT (design, not a defect that can be fixed in-process): this function lives in a module of the folder it audits. A forged bytecode of THIS module can replace it. The independent evidence is
    the source hash in the receipt plus a replay in a clean process loaded from the genuine source."""
    mod = sys.modules[modname]
    path = mod.__file__
    try:
        if type(mod) is not types.ModuleType:
            return (False, "the module object of %s is of a foreign class" % modname)
        with open(path, "rb") as fh:
            src = fh.read()
        fresh = compile(src, path, "exec", dont_inherit=True)
        index = _code_index(fresh, {})
        running = vars(mod)
        todo = []
        for name, obj in running.items():
            if isinstance(obj, types.FunctionType) and obj.__module__ == mod.__name__:
                todo.append((name, obj))
            elif isinstance(obj, type) and obj.__module__ == mod.__name__:
                for an, av in vars(obj).items():
                    todo += _functions_of(obj.__name__ + "." + an, av)
        for name, fn in todo:
            sig = index.get((fn.__code__.co_qualname, fn.__code__.co_firstlineno))
            if sig is None or sig != _code_sig(fn.__code__):
                return (False, "function %s of module %s is not what its source file compiles to" % (name, modname))
        ns = {"__name__": "_lr3_verify_" + modname, "__file__": path}
        saved_path = list(sys.path)
        try:
            exec(fresh, ns)  # our own hash-checked source, executed once more to learn its constants (module code adds to sys.path: restored)
        finally:
            sys.path[:] = saved_path
        caches = ns.get("RUNTIME_CACHES", frozenset())
        if not isinstance(caches, (set, frozenset)):
            caches = frozenset()
        for k, v in ns.items():
            if k.startswith("__"):
                continue
            if isinstance(v, types.FunctionType) or isinstance(v, type):
                if getattr(v, "__module__", None) != ns["__name__"]:
                    continue    # imported from elsewhere: the module that defines it is verified on its own
                r = running.get(k, _MISSING)
                if isinstance(v, type):
                    if not (isinstance(r, type) and r.__module__ == mod.__name__):
                        return (False, "class %s of %s is missing or was not defined by this module" % (k, modname))
                elif not (isinstance(r, types.FunctionType) and r.__module__ == mod.__name__):
                    return (False, "function %s of %s is missing or was not defined by this module (replaced from outside?)" % (k, modname))
                continue
            r = running.get(k, _MISSING)
            if isinstance(v, re.Pattern):
                same = isinstance(r, re.Pattern) and (v.pattern, v.flags) == (r.pattern, r.flags)
            elif isinstance(v, (str, int, float, bytes, tuple, frozenset, bool, type(None))):   # immutable values
                same = r is not _MISSING and type(r) is type(v) and r == v
            elif isinstance(v, (dict, list, set)):
                if k in caches:
                    continue   # a cache the source itself declares: its content changes legitimately
                same = r is not _MISSING and type(r) is type(v) and r == v
            elif isinstance(v, types.ModuleType):
                same = r is v    # `import subprocess` rebound to a stand-in object is a difference
            else:
                continue
            if not same:
                return (False, "module-level value %s of %s differs from what its source file defines" % (k, modname))
        return (True, "ok")
    except Exception as ex:  # noqa: BLE001 - anything unexpected makes the identity untrusted
        return (False, "could not verify loaded code of %s: %s" % (modname, type(ex).__name__))


def generator_identity():
    """what actually RAN, not what is on a path: the modules this process imported, where they live, the sha256 of the files they were loaded from, and whether the running code equals those files.
    A module that is not inside the candidate/tools folders (an import-path hijack) or whose running code differs from its source (a planted bytecode cache) makes the identity untrusted.
    second_opinion is imported lazily by the second-kernel step; it is imported HERE, before the identity is taken, so that the code that can run is the code that is verified. Any other module of the two
    folders that is loaded is verified as well (not recorded one by one: the recorded set stays fixed so that a replay in another process is comparable) but every file of the two folders is bound by
    folder_sha256. A standard-library module that was loaded from anywhere but the standard library, and a module without a source file in the two folders, make the identity untrusted.
    ASSURANCE (said in every receipt): this is a TRIPWIRE that runs inside the process it audits. It catches careless and naive forgery; it cannot be sound against someone who can plant bytecode or modules
    for this very process (the review of this chamber found nine ways round it, each reproduced). The independent evidence is tools/verify_receipt.py: a clean process that loads only source files,
    compares every file with the approved release and replays the check."""
    tools = os.path.join(os.path.dirname(HERE), "tools")
    own = {os.path.normcase(os.path.realpath(HERE)), os.path.normcase(os.path.realpath(tools))}
    mods = {}
    trusted = True
    why = []
    try:
        import importlib
        importlib.import_module("second_opinion")
    except Exception as ex:  # noqa: BLE001
        trusted = False
        why.append("the second-kernel module could not be imported: %s" % type(ex).__name__)
    fixed = ("lr3_frontend", "lr3_lean", "lean_run", "second_opinion")
    for name in fixed:
        if name not in sys.modules:
            trusted = False
            why.append("module %s is not loaded" % name)
            continue
        f = sys.modules[name].__file__
        d = os.path.normcase(os.path.dirname(os.path.realpath(f)))
        mods[name] = {"path": os.path.realpath(f), "sha256": file_sha256(f)}
        trusted = trusted and d in own
        ok, w = verify_loaded_code(name)
        mods[name]["running_code_matches_source"] = ok
        if not ok:
            why.append(w)
        trusted = trusted and ok
    for name, m in sorted(sys.modules.items()):
        f = getattr(m, "__file__", None)
        if name in fixed or name == "__main__" or not f:   # the entry script is compiled from its source every time it starts (a script is never loaded from bytecode) and may do anything at import time
            continue
        if os.path.normcase(os.path.dirname(os.path.realpath(f))) in own:
            if not str(f).endswith(".py"):
                trusted = False
                why.append("module %s of the audited folders has no source file to verify (%s)" % (name, os.path.basename(str(f))))
                continue
            ok, w = verify_loaded_code(name)
            if not ok:
                trusted = False
                why.append(w)
    import sysconfig
    paths = sysconfig.get_paths()
    std_roots = {os.path.normcase(os.path.realpath(p)) for p in (paths.get("stdlib"), paths.get("platstdlib"), os.path.join(sys.base_prefix, "DLLs")) if p}
    for name, m in sorted(sys.modules.items()):
        f = getattr(m, "__file__", None)
        if f and name.split(".")[0] in sys.stdlib_module_names:
            rp = os.path.normcase(os.path.realpath(str(f)))
            if not any(rp == r or rp.startswith(r + os.sep) for r in std_roots):
                trusted = False
                why.append("standard-library module %s was loaded from %s, outside the standard library (a stand-in?)" % (name, os.path.dirname(rp)))
    folder = []
    for d in (HERE, tools):
        for n in sorted(os.listdir(d)):
            p = os.path.join(d, n)
            if os.path.isfile(p):
                folder.append("%s/%s\t%s" % (os.path.basename(d), n, file_sha256(p)))
    out = {"modules": mods, "trusted_location": trusted, "folder_sha256": sha256_text("\n".join(folder)), "folder_files": len(folder),
           "combined_sha256": sha256_text(json.dumps({k: v["sha256"] for k, v in sorted(mods.items())}, sort_keys=True) + sha256_text(PRELUDE)),
           "assurance": "in-process tripwire only; the independent evidence is tools/verify_receipt.py (clean process, source files only, approved-release comparison, replay)"}
    if why:
        out["untrusted_because"] = why
    return out


def _tree_files(root_list):
    out = []
    for root in root_list:
        out += [root] if os.path.isfile(root) else [os.path.join(dp, fn) for dp, dns, fns in os.walk(root) for fn in fns]
    return sorted(out)


def _tree_digest(root_list, strict=False):
    """sha256 over the sorted (relative path, size, sha256) lines of every file under the given roots/files."""
    lines = []
    for p in _tree_files(root_list):
        lines.append("%s\t%d\t%s" % (os.path.relpath(p, TOOLCHAIN).replace("\\", "/"), os.path.getsize(p), _cached_file_hash(p, strict)))
    lines.sort()
    return sha256_text("\n".join(lines)), len(lines)


_TOOL = {}


def lean_env(run_dir):
    """the environment a Lean process gets: nothing inherited from the caller (no LEAN_PATH, LEAN_SYSROOT, PATH), a private TEMP."""
    root = lean_run.windows_dir()    # from the Windows API, not from the caller's environment
    return {"SystemRoot": root, "windir": root, "SYSTEMDRIVE": os.path.splitdrive(root)[0], "PATH": os.path.join(TOOLCHAIN, "bin") + ";" + os.path.join(root, "System32"),
            "TEMP": run_dir, "TMP": run_dir}


def _toolchain_roots():
    lib = os.path.join(TOOLCHAIN, "lib", "lean")
    return [os.path.join(TOOLCHAIN, "bin")], [os.path.join(lib, "Init")] + [os.path.join(lib, f) for f in sorted(os.listdir(lib)) if f.startswith("Init.")]


def toolchain_stat_fingerprint():
    """a cheap fingerprint (sizes and mtimes of every hashed toolchain file): a change BETWEEN two calls means files moved under us; it is not an integrity proof by itself (see _cached_file_hash)."""
    bin_roots, lib_roots = _toolchain_roots()
    parts = []
    for p in _tree_files(bin_roots + lib_roots):
        st = os.stat(p)
        parts.append("%s|%d|%d" % (p, st.st_size, st.st_mtime_ns))
    return sha256_text("\n".join(parts))


def toolchain_identity(strict=True):
    """everything Lean loads: lean.exe, every dll/exe in bin (the C++ kernel is libleanshared_1.dll), every file of the Init library. strict=True (the default) re-reads and re-hashes EVERY file on every call:
    a (size, mtime) cache would not notice bytes that changed under a restored timestamp."""
    bin_roots, lib_roots = _toolchain_roots()
    bin_digest, nbin = _tree_digest(bin_roots, strict)
    init_digest, ninit = _tree_digest(lib_roots, strict)
    exe_sha = _cached_file_hash(LEAN_EXE, strict)
    if _TOOL.get("exe_sha") != exe_sha:
        d = tempfile.mkdtemp(prefix="lr3-version-")
        try:
            r = lean_run.run([LEAN_EXE, "--version"], d, d, "version", mem_gib=1.0, time_s=300, env=lean_env(d))
            _TOOL["version"] = r["stdout"].strip().splitlines()[0] if r["stdout"].strip() else "unknown"
            _TOOL["exe_sha"] = exe_sha
        finally:
            shutil.rmtree(d, ignore_errors=True)
    return {"version": _TOOL["version"], "lean_exe_sha256": exe_sha, "libleanshared_sha256": _cached_file_hash(os.path.join(TOOLCHAIN, "bin", "libleanshared.dll"), strict),
            "bin_tree_sha256": bin_digest, "bin_files": nbin, "init_tree_sha256": init_digest, "init_files": ninit,
            "hash_mode": "every file re-read and re-hashed at the start of this check" if strict else "cached by size+mtime (NOT integrity against a file's owner)",
            "env_policy": "minimal: constants and the Windows directory from the Windows API; nothing is inherited from the caller", "path": LEAN_EXE}


# ---------------------------------------------------------------- IR -> Lean text (a pure, deterministic serializer)
def lit(v):
    return "(%d)" % v if v < 0 else "%d" % v


def lean_expr(e):
    op = e["op"]
    if op == "var":
        return "(E.var %d)" % e["i"]
    if op == "lit":
        return "(E.lit %s)" % lit(e["v"])
    if op in ("neg", "abs", "not"):
        return "(E.%s %s)" % (op, lean_expr(e["a"]))
    if op == "ite":
        return "(E.ite %s %s %s)" % (lean_expr(e["c"]), lean_expr(e["t"]), lean_expr(e["e"]))
    if op in ("add", "sub", "mul", "min", "max", "lt", "le", "eq", "ne", "and", "or"):
        return "(E.%s %s %s)" % (op, lean_expr(e["a"]), lean_expr(e["b"]))
    raise ValueError("unknown IR op %r" % op)


def binders(n):
    names = " ".join("a%d" % i for i in range(n))
    return names


def env_def(n):
    if n == 0:
        return "def env : Nat %s Int := fun _ => 0" % ARROW
    return "def env (%s : Int) : Nat %s Int := fun i => [%s].getD i 0" % (binders(n), ARROW, ", ".join("a%d" % i for i in range(n)))


def env_app(n):
    return "env" if n == 0 else "(env %s)" % binders(n)


def theorem_correct(name, impl, n):
    quant = "(%s : Int) " % binders(n) if n else ""
    return ("theorem %s %s(hp : pre.eval %s %s 0) :\n    %s.eval %s = spec.eval %s := by\n  simp [pre, %s, spec, E.eval, env] at hp %s <;> omega"
            % (name, quant, env_app(n), NE, impl, env_app(n), env_app(n), impl, TURNSTILE))


def render_single(program_ir, contract_ir):
    """the whole Lean file for one program: prelude + generated data + theorem `correct` + the axiom report."""
    n = len(program_ir["params"])
    parts = [PRELUDE.rstrip("\n"), "",
             "-- generated by Lean Rack v0.3 from IR; no Python text appears below",
             env_def(n),
             "def impl : E := %s" % lean_expr(program_ir["body"]),
             "def spec : E := %s" % lean_expr(contract_ir["spec"]),
             "def pre : E := %s" % lean_expr(contract_ir["pre"]),
             theorem_correct("correct", "impl", n),
             "#print axioms correct", ""]
    return "\n".join(parts)


def refutation_theorem(name, impl, n, witness):
    """NOT(forall args, pre -> impl = spec), proved by exhibiting the witness: Lean itself checks that the witness satisfies pre and separates impl from spec."""
    quant = " ".join("a%d" % i for i in range(n))
    forall = ("\u2200 %s : Int, " % quant) if n else ""
    app = env_app(n)
    w = " ".join(lit(v) for v in witness)
    have = ("  have h1 := h %s (by simp [pre, E.eval, env])" % w) if n else "  have h1 := h (by simp [pre, E.eval, env])"
    return "\n".join(["theorem %s : \u00ac (%spre.eval %s %s 0 %s %s.eval %s = spec.eval %s) := by" % (name, forall, app, NE, ARROW, impl, app, app),
                      "  intro h", have, "  revert h1", "  simp [%s, spec, E.eval, env]" % impl])


def render_refutation(program_ir, contract_ir, witness):
    """a file that proves the refutation of one program."""
    n = len(program_ir["params"])
    parts = [PRELUDE.rstrip("\n"), "",
             "-- generated by Lean Rack v0.3 from IR; no Python text appears below",
             env_def(n),
             "def impl : E := %s" % lean_expr(program_ir["body"]),
             "def spec : E := %s" % lean_expr(contract_ir["spec"]),
             "def pre : E := %s" % lean_expr(contract_ir["pre"]),
             refutation_theorem("refuted", "impl", n, witness),
             "#print axioms refuted", ""]
    return "\n".join(parts)


# ---------------------------------------------------------------- batch: many programs, ONE contract, ONE Lean process
def _batch_header(n, contract_ir):
    # ONE physical line per list element: render_batch computes line numbers from len(lines), and Lean's error positions are physical line numbers
    return PRELUDE.rstrip("\n").split("\n") + ["", "-- generated by Lean Rack v0.3 from IR; no Python text appears below", env_def(n),
                                              "def spec : E := %s" % lean_expr(contract_ir["spec"]), "def pre : E := %s" % lean_expr(contract_ir["pre"])]


def render_batch(programs, contract_ir, kind, witnesses=None):
    """kind 'correct': one theorem correct<i> per program; kind 'refuted': refuted<i> with witnesses[i]. Returns (text, spans) where spans[i] = (first_line, last_line), 1-based."""
    n = len(contract_ir["params"])
    lines = _batch_header(n, contract_ir)
    spans = []
    for i, prog in enumerate(programs):
        first = len(lines) + 1
        lines.append("def impl%d : E := %s" % (i, lean_expr(prog["body"])))
        if kind == "correct":
            lines.extend(theorem_correct("correct%d" % i, "impl%d" % i, n).split("\n"))
            lines.append("#print axioms correct%d" % i)
        else:
            lines.extend(refutation_theorem("refuted%d" % i, "impl%d" % i, n, witnesses[i]).split("\n"))
            lines.append("#print axioms refuted%d" % i)
        spans.append((first, len(lines)))
    return "\n".join(lines) + "\n", spans


def classify_batch(run, spans, prefix):
    """per-program kernel verdicts from ONE batch run. A program is accepted only if no error message falls inside its own line span, its axiom report is present and allowed.
    The process must have run to the end (not timed out / killed); a run that died halfway leaves later programs unaccepted (the safe direction)."""
    text = run["stdout"] + "\n" + run["stderr"]
    err_lines = sorted(int(m.group("line")) for m in ERR_RE.finditer(text))
    axioms = {}
    reports = {}
    for m in AX_RE.finditer(text):
        axioms[m.group("name")] = [a.strip() for a in m.group("axs").split(",") if a.strip()]
        reports[m.group("name")] = reports.get(m.group("name"), 0) + 1
    for m in NOAX_RE.finditer(text):
        axioms[m.group("name")] = []
        reports[m.group("name")] = reports.get(m.group("name"), 0) + 1
    for nm, cnt in reports.items():
        if cnt > 1:
            axioms[nm] = None   # two reports for one theorem: nothing is accepted for it
    out = []
    ran = run["started"] and not run["timed_out"] and run["rc"] in (0, 1) and not run.get("tampered") and EXIT_WARNING not in text and not BARE_ERR_RE.search(text) and not PANIC_RE.search(text)
    for i, (a, b) in enumerate(spans):
        name = "%s%d" % (prefix, i)
        has_err = any(a <= ln <= b for ln in err_lines)
        axs = axioms.get(name)
        bad = [x for x in (axs or []) if x not in ALLOWED_AXIOMS]
        ok = ran and not has_err and axs is not None and not bad
        out.append({"index": i, "accepted": ok, "axioms": axs, "error_in_span": has_err, "bad_axioms": bad})
    return out


# ---------------------------------------------------------------- witness and precondition search (PROPOSERS only: the Lean kernel checks whatever they propose)
STRICT_TOOLCHAIN = True   # re-hash every toolchain file at the start of every check/replay (about a second); False only for bulk runs that produce no receipts
SEARCH_BUDGET = 30_000_000   # node visits of the IR evaluator, shared by all stages: a deterministic cap (no wall clock), so a replay finds the same witness


def _literals(*irs):
    """every integer literal that occurs in the given IR trees, and the value of every CLOSED subtree (no parameter inside: 4 * 10^30 written as a product is still a boundary).
    Iterative over the DAG (each distinct node once)."""
    out = set()
    memo = {}  # id(node) -> (has_var, value or None)
    for root in irs:
        stack = [(root, False)]
        while stack:
            node, done = stack.pop()
            nid = id(node)
            if nid in memo:
                continue
            kids = [node[k] for k in ("a", "b", "c", "t", "e") if k in node]
            if not done:
                stack.append((node, True))
                stack.extend((ch, False) for ch in kids if id(ch) not in memo)
                continue
            has_var = node["op"] == "var" or any(memo[id(ch)][0] for ch in kids)
            val = None
            if node["op"] == "lit":
                val = node["v"]
            elif not has_var:
                val = fe.ev(node, [])
            memo[nid] = (has_var, val)
            if val is not None and abs(val) <= 10 ** 100:
                out.add(val)
    return out


def _has_var(ir):
    stack = [ir]
    seen = set()
    while stack:
        e = stack.pop()
        if id(e) in seen:
            continue
        seen.add(id(e))
        if e["op"] == "var":
            return True
        stack.extend(e[k] for k in ("a", "b", "c", "t", "e") if k in e)
    return False


def _boundary_pool(*irs):
    lits = _literals(*irs)
    return sorted({v for c in lits for v in (c - 1, c, c + 1, -c, -c - 1, -c + 1)} | set(range(-3, 4)) | {10 ** 12, -10 ** 12, 10 ** 30, -10 ** 30})


def _pair_pool(*irs):
    """values that solve a simple guard on a linear form: for literals c, d (the 24 of smallest magnitude): c+d, c-d, d-c and c/d when it divides (x + 3 == 50 needs 47, 2 * x == 100 needs 50)."""
    lits = sorted({c for c in _literals(*irs) if c != 0}, key=lambda c: (abs(c), c))[:24]
    out = set()
    for c in lits:
        for d in lits:
            out.add(c + d)
            out.add(c - d)
            if d != 0 and c % d == 0:
                out.add(c // d)
    return sorted(out, key=lambda v: (abs(v), v))[:3000]


class _Spent(Exception):
    pass


def _search(n, accept, irs, tag, seed_obj, cost):
    """first integer tuple t (a list of n ints) with accept(t), or None. Deterministic: exhaustive small / big / boundary pools while they are small, then a seeded sample that also COPIES earlier
    coordinates (equality guards between parameters), all inside one evaluation budget derived from the IR size."""
    max_evals = max(2000, SEARCH_BUDGET // max(1, cost))
    evals = 0

    def test(t):
        nonlocal evals
        evals += 1
        if evals > max_evals:
            raise _Spent()
        return accept(t)
    try:
        if n == 0:
            return [] if test([]) else None
        small = list(range(-3, 4))
        big = [-100, -17, -5, 5, 17, 100, 10 ** 12, -10 ** 12, 10 ** 30, -10 ** 30]
        bnd = _boundary_pool(*irs)
        for pool in (small, big, bnd):
            if len(pool) ** n <= 150000:
                for tup in itertools.product(pool, repeat=n):
                    if test(list(tup)):
                        return list(tup)
        pair = _pair_pool(*irs)
        rnd = random.Random(int(fe.ir_hash({"seed": seed_obj, "tag": tag})[:16], 16))
        for _ in range(min(200000, max_evals)):
            t = []
            for i in range(n):
                r = rnd.random()
                if i > 0 and r < 0.30:
                    t.append(t[rnd.randrange(i)] + rnd.choice((0, 0, 0, 1, -1)))
                elif r < 0.78:
                    t.append(rnd.choice(bnd))
                elif r < 0.92 and pair:
                    t.append(rnd.choice(pair))
                else:
                    t.append(rnd.choice(small))
            if test(t):
                return t
    except _Spent:
        return None
    return None


def _cost(*irs):
    return sum(fe._ir_metrics(ir, 10 ** 12)[0] for ir in irs)


def find_pre_model(program_ir, contract_ir):
    """an integer tuple that satisfies the precondition, or None (None = none found within the search budget; it does NOT prove the precondition unsatisfiable)."""
    n = len(program_ir["params"])
    pre = contract_ir["pre"]
    seed = {"impl": program_ir["body"], "spec": contract_ir["spec"], "pre": pre, "params": program_ir["params"]}
    return _search(n, lambda t: fe.ev(pre, t) != 0, (pre, program_ir["body"], contract_ir["spec"]), "pre-model", seed, _cost(pre))


def pre_status(program_ir, contract_ir):
    """('satisfiable', model) | ('unsatisfiable', None) | ('unknown', None). A closed precondition (no parameter in it) is decided exactly."""
    pre = contract_ir["pre"]
    n = len(program_ir["params"])
    if not _has_var(pre):
        return ("satisfiable", [0] * n) if fe.ev(pre, [0] * n) != 0 else ("unsatisfiable", None)
    m = find_pre_model(program_ir, contract_ir)
    return ("satisfiable", m) if m is not None else ("unknown", None)


def find_witness(program_ir, contract_ir):
    """a concrete integer tuple with pre true and impl != spec (searched with the IR evaluator), or None. The search only PROPOSES: the Lean kernel checks the witness."""
    n = len(program_ir["params"])
    pre, body, spec = contract_ir["pre"], program_ir["body"], contract_ir["spec"]
    seed = {"impl": body, "spec": spec, "pre": pre, "params": program_ir["params"]}
    return _search(n, lambda t: fe.ev(pre, t) != 0 and fe.ev(body, t) != fe.ev(spec, t), (pre, body, spec), "witness", seed, _cost(pre, body, spec))


# ---------------------------------------------------------------- the gate on what Lean said
ERR_RE = re.compile(r"^(?P<file>.+?):(?P<line>\d+):(?P<col>\d+)(?:-\d+:\d+)?: error", re.M)
BARE_ERR_RE = re.compile(r"(?mi)^[ \t]*error:")   # a line that STARTS with "error:" in any case (no file:line:col in front): genuine Lean cannot print one for a generated file, a doctored output could, and the C runtime prints "Error: index out of bounds" for a panic (review of the new guards)
EXIT_WARNING = "using 'exit' to interrupt Lean"   # a #exit in the file: everything after it is never elaborated
PANIC_RE = re.compile(r"PANIC at |INTERNAL PANIC")   # genuine Lean prints "PANIC at <decl> <module>:<line>:<col>: <message>" for a panic in the elaborator or a tactic and still exits 0, glued to earlier output without a line end when there is any: an all-green claim must not stand on such a run (review finding P10; not anchored to a line start, not a word boundary: "abcPANIC at" is a panic too)
AX_RE = re.compile(r"'(?P<name>[A-Za-z0-9_.]+)' depends on axioms: \[(?P<axs>[^\]]*)\]")
NOAX_RE = re.compile(r"'(?P<name>[A-Za-z0-9_.]+)' does not depend on any axioms")


def gate(run, theorem):
    """kernel verdict for ONE theorem from the captured run. Returns {"accepted": bool, "axioms": [...], "why": str}."""
    text = run["stdout"] + "\n" + run["stderr"]
    if run.get("tampered"):
        return {"accepted": False, "axioms": None, "why": "the Lean file on disk is not the file that was written"}
    if not run["started"] or run["timed_out"] or run["rc"] != 0:
        return {"accepted": False, "axioms": None, "why": "lean did not exit 0 (rc=%s timed_out=%s)" % (run["rc"], run["timed_out"])}
    if ERR_RE.search(text):
        return {"accepted": False, "axioms": None, "why": "lean reported an error"}
    if BARE_ERR_RE.search(text):
        return {"accepted": False, "axioms": None, "why": "lean printed an error line"}
    if EXIT_WARNING in text:
        return {"accepted": False, "axioms": None, "why": "the file ends elaboration early (#exit): later theorems were never checked"}
    if PANIC_RE.search(text):
        return {"accepted": False, "axioms": None, "why": "lean printed a PANIC line"}
    if "sorry" in text:
        return {"accepted": False, "axioms": None, "why": "the output mentions sorry"}
    with_ax = [mm for mm in AX_RE.finditer(text) if mm.group("name") == theorem]
    without_ax = [mm for mm in NOAX_RE.finditer(text) if mm.group("name") == theorem]
    if len(with_ax) + len(without_ax) > 1:
        return {"accepted": False, "axioms": None, "why": "%d axiom reports for %s: exactly one is expected" % (len(with_ax) + len(without_ax), theorem)}
    if with_ax:
        axs = [a.strip() for a in with_ax[0].group("axs").split(",") if a.strip()]
    elif without_ax:
        axs = []
    else:
        return {"accepted": False, "axioms": None, "why": "no axiom report for %s: the theorem was not elaborated" % theorem}
    bad = [a for a in axs if a not in ALLOWED_AXIOMS]
    if bad:
        return {"accepted": False, "axioms": axs, "why": "axioms outside the allowed set: %s" % ", ".join(bad)}
    return {"accepted": True, "axioms": axs, "why": "ok"}


_LABEL_BAD = re.compile(r"[^A-Za-z0-9_-]")


def _normalise(text, run_dir):
    """the run folder is private and random: its path must not leak into hashes or into the gate's text checks. Replaced by a fixed token (in the spellings Lean may print)."""
    for variant in {run_dir, run_dir.replace("\\", "/"), os.path.normcase(run_dir)}:
        text = re.sub(re.escape(variant), "<RUN>", text, flags=re.I)
    return text


def run_lean_file(text, workdir, label, mem_gib=4.0, time_s=900, many_errors=False):
    """Run Lean on `text` in a FRESH private folder under `workdir` (absolute paths only, a minimal environment, the file re-read afterwards). Returns (path of the .lean file, run dict) where the run's
    stdout/stderr have the private folder path replaced by <RUN> (the raw files stay on disk).
    many_errors=True is for BATCH files in which most theorems are EXPECTED to fail: Lean exits after 100 errors (option maxErrors), which would silently leave the rest unchecked;
    the limit is lifted on the command line (never with set_option in the file) and the command line is recorded in the run."""
    base = os.path.abspath(workdir)
    os.makedirs(base, exist_ok=True)
    run_dir = os.path.abspath(tempfile.mkdtemp(prefix=_LABEL_BAD.sub("_", str(label))[:40] + "-", dir=base))
    p = os.path.join(run_dir, "file.lean")
    data = text.encode("utf-8")
    with open(p, "wb") as fh:
        fh.write(data)
    flags = ["-DmaxErrors=100000"] if many_errors else []
    r = lean_run.run([LEAN_EXE] + flags + [p], run_dir, run_dir, "run", mem_gib=mem_gib, time_s=time_s, env=lean_env(run_dir))
    with open(p, "rb") as fh:
        r["tampered"] = fh.read() != data
    r["stdout"] = _normalise(r["stdout"], run_dir)
    r["stderr"] = _normalise(r["stderr"], run_dir)
    r["flags"] = flags
    r["run_dir"] = run_dir
    return p, r


def _run_block(run):
    return {"rc": run["rc"], "wall_s": run["wall_s"], "peak_gib": run["peak_gib"], "stdout_sha256": sha256_text(run["stdout"]), "stderr_sha256": sha256_text(run["stderr"]), "lean_flags": run["flags"]}


def unresolved(reason, source, contract, extra=None):
    def safe(f):
        try:
            return f()
        except Exception:  # noqa: BLE001 - an identity that cannot be computed is reported as None, never raised
            return None
    d = {"schema": SCHEMA, "status": "UNRESOLVED", "reason": reason, "source_sha256": safe(lambda: sha256_text(source) if isinstance(source, str) else None),
         "contract_sha256": safe(lambda: sha256_text(fe.canon(contract)) if isinstance(contract, dict) else None), "scope": SCOPE}
    if extra:
        d.update(extra)
    return d


def _seal(rec, gen0, stat0, source, contract):
    """the last look before a PROVEN/REFUTED receipt leaves: the generator and its folders are still what they were at the start, and no toolchain file moved while Lean and the second kernel ran"""
    if generator_identity() != gen0:
        return unresolved("the generator code or its folders changed while this check was running: nothing from this run is trusted", source, contract)
    if toolchain_stat_fingerprint() != stat0:
        return unresolved("a toolchain file changed (size or mtime) while this check was running: nothing from this run is trusted", source, contract)
    return rec


def _check_inner(source, contract, workdir, label, mem_gib, time_s, second_kernel):
    gen0 = generator_identity()   # FIRST: before any generator code (the frontend) has done anything for this input
    if not gen0["trusted_location"]:
        return unresolved("a module of the generator was loaded from outside the candidate and tools folders, or its running code differs from its source (import-path hijack or planted bytecode?)", source, contract)
    try:
        prog = fe.parse_function(source)
    except fe.Unsupported as ex:
        return unresolved("source outside the supported fragment: %s" % ex, source, contract)
    try:
        con = fe.parse_contract(contract)
    except fe.Unsupported as ex:
        return unresolved("contract refused: %s" % ex, source, contract)
    if con["function"] != prog["name"] or con["params"] != prog["params"]:
        return unresolved("the contract does not match the function (name or parameters differ)", source, contract)
    ident = {"source_sha256": sha256_text(source), "contract_sha256": sha256_text(fe.canon(contract)),
             "contract_text": {"function": contract["function"], "params": list(contract["params"]), "precondition": contract["precondition"], "spec": contract["spec"]},
             "ir_sha256": fe.ir_hash({"impl": prog["body"], "spec": con["spec"], "pre": con["pre"], "params": prog["params"]}),
             "prelude_sha256": sha256_text(PRELUDE), "generator": gen0}
    stat_before = toolchain_stat_fingerprint()   # BEFORE hashing: a file swapped after it was hashed moves this fingerprint
    ident["toolchain"] = toolchain_identity(strict=STRICT_TOOLCHAIN)
    if toolchain_stat_fingerprint() != stat_before:
        return unresolved("a toolchain file changed (size or mtime) while the toolchain was being hashed: nothing from this run is trusted", source, contract)
    text = render_single(prog, con)
    path, run = run_lean_file(text, workdir, label + "-correct", mem_gib, time_s)
    g = gate(run, "correct")
    if toolchain_stat_fingerprint() != stat_before:
        return unresolved("a toolchain file changed (size or mtime) while Lean was running: nothing from this run is trusted", source, contract)
    rec = dict(ident, schema=SCHEMA, function=prog["name"], params=prog["params"], scope=SCOPE, lean_file_sha256=sha256_text(text), run=_run_block(run))
    if g["accepted"]:
        status, model = pre_status(prog, con)
        note = {"satisfiable": "the precondition holds for the input in precondition_model, so the theorem is not vacuous",
                "unsatisfiable": "VACUOUS: the precondition is a closed expression that is false, so the theorem says nothing about any input",
                "unknown": "NO input satisfying the precondition was found within the search budget: the theorem may be VACUOUSLY true (the precondition may be unsatisfiable)"}[status]
        rec = dict(rec, status="PROVEN_BY_LEAN_KERNEL", theorem="correct", axioms=g["axioms"], precondition_status=status, precondition_model=model, precondition_note=note)
        return _seal(_second(rec, text, "correct", workdir, label + "-correct", mem_gib, time_s) if second_kernel else rec, gen0, stat_before, source, contract)
    w = find_witness(prog, con)
    if w is None:
        return dict(rec, status="UNRESOLVED", reason="Lean could not prove the theorem (%s) and no refuting witness was found" % g["why"], lean_messages=(run["stdout"] + run["stderr"])[:1500])
    rtext = render_refutation(prog, con, w)
    rpath, rrun = run_lean_file(rtext, workdir, label + "-refuted", mem_gib, time_s)
    rg = gate(rrun, "refuted")
    if toolchain_stat_fingerprint() != stat_before:
        return unresolved("a toolchain file changed (size or mtime) while Lean was running: nothing from this run is trusted", source, contract)
    attempt = dict(_run_block(run), lean_file_sha256=sha256_text(text))
    rec = {k: v for k, v in rec.items() if k != "run"}
    if rg["accepted"]:
        rec = dict(rec, status="REFUTED_BY_LEAN_KERNEL", scope=SCOPE_REFUTED, theorem="refuted", axioms=rg["axioms"], witness=w, lean_file_sha256=sha256_text(rtext),
                   refutation_run=_run_block(rrun), proof_attempt=attempt, first_failure_was=g["why"])
        return _seal(_second(rec, rtext, "refuted", workdir, label + "-refuted", mem_gib, time_s) if second_kernel else rec, gen0, stat_before, source, contract)
    return dict(rec, status="UNRESOLVED", reason="Lean could not prove it and could not check the refutation witness (%s)" % rg["why"], witness_rejected=w, proof_attempt=attempt,
                lean_messages=(rrun["stdout"] + rrun["stderr"])[:1500])


def _second(rec, text, theorem, workdir, label, mem_gib, time_s):
    """optional independent-kernel replay (nanoda). Agreement is recorded; a disagreement turns the verdict into UNRESOLVED; 'could not run' is recorded as such and is never agreement."""
    sys.path.insert(0, os.path.join(os.path.dirname(HERE), "tools"))
    import second_opinion as so  # noqa: E402
    r = so.second_opinion(text, theorem, workdir, label, mem_gib=mem_gib, time_s=time_s)
    rec = dict(rec, second_kernel={"kernel": "nanoda_bin (independent Rust implementation of the Lean kernel)", "status": r["status"], "export_sha256": r.get("export_sha256"),
                                   "declarations_checked": (r.get("steps", {}).get("nanoda") or {}).get("declarations_checked"), "why": r.get("why")})
    if r["status"] == "DISAGREES":
        return dict(rec, status="UNRESOLVED", reason="the independent kernel REJECTED what Lean accepted: %s" % r.get("why"))
    return rec


def check(source, contract, workdir, label="prog", mem_gib=4.0, time_s=900, second_kernel=False):
    """the whole pipeline for one program. Returns a receipt dict ALWAYS: no input makes it raise, and nothing but a kernel-accepted theorem makes it say PROVEN or REFUTED."""
    try:
        # on a NEW thread (empty call stack): the verdict must not depend on how deep the caller's stack is (the IR is rendered and hashed recursively)
        return fe._run_fresh(lambda: _check_inner(source, contract, workdir, label, mem_gib, time_s, second_kernel))
    except Exception as ex:  # noqa: BLE001
        return unresolved("internal error (%s): the program was NOT verified" % type(ex).__name__, source, contract)


class ReplayResult(tuple):
    """(ok, why). Truthiness IS ok: `if replay(...)` can never accept a failed replay."""
    def __new__(cls, ok, why):
        return tuple.__new__(cls, (bool(ok), str(why)))

    def __bool__(self):
        return self[0]


# fields that legitimately differ between two honest runs (wall time, memory, where the checkout sits on disk): everything else must be EQUAL, including types and extra keys
INFORMATIONAL = {("run", "wall_s"), ("run", "peak_gib"), ("refutation_run", "wall_s"), ("refutation_run", "peak_gib"), ("proof_attempt", "wall_s"), ("proof_attempt", "peak_gib"),
                 ("toolchain", "path")}


def _strip(rec):
    out = json.loads(json.dumps(rec, ensure_ascii=True))
    for path in INFORMATIONAL:
        cur = out
        for k in path[:-1]:
            cur = cur.get(k) if isinstance(cur, dict) else None
        if isinstance(cur, dict):
            cur.pop(path[-1], None)
    gen = out.get("generator")
    if isinstance(gen, dict):
        for m in (gen.get("modules") or {}).values():
            if isinstance(m, dict):
                m.pop("path", None)
    sk = out.get("second_kernel")
    if isinstance(sk, dict):
        sk.pop("why", None)
    return out


def _exempt_problem(rec):
    """the slots that replay does not compare (resource numbers, disk locations, the second kernel's free text) still have to be well formed: a number that is finite and sane, bounded text"""
    for path in INFORMATIONAL:
        cur = rec
        for k in path[:-1]:
            cur = cur.get(k) if isinstance(cur, dict) else None
        if isinstance(cur, dict) and path[-1] in cur:
            v = cur[path[-1]]
            if path[-1] in ("wall_s", "peak_gib"):
                if isinstance(v, bool) or not isinstance(v, (int, float)) or v != v or v in (float("inf"), float("-inf")) or not 0 <= v < 1e9:
                    return "%s.%s is not a finite non-negative number" % (".".join(path[:-1]), path[-1])
            elif not isinstance(v, str) or len(v) > 1024:
                return "%s.%s is not a text of at most 1024 characters" % (".".join(path[:-1]), path[-1])
    gen = rec.get("generator")
    if isinstance(gen, dict):
        for name, m in (gen.get("modules") or {}).items():
            if isinstance(m, dict) and "path" in m and (not isinstance(m["path"], str) or len(m["path"]) > 1024):
                return "generator.modules.%s.path is not a text of at most 1024 characters" % name
    sk = rec.get("second_kernel")
    if isinstance(sk, dict) and "why" in sk and sk["why"] is not None and (not isinstance(sk["why"], str) or len(sk["why"]) > 4000):
        return "second_kernel.why is not a text of at most 4000 characters"
    return None


def _unencodable(obj):
    """True if any key or string anywhere in the object cannot be written as UTF-8 (a lone surrogate): the JSON round trip of the comparison would merge it with a different text"""
    stack = [obj]
    while stack:
        x = stack.pop()
        if isinstance(x, str):
            try:
                x.encode("utf-8")
            except UnicodeEncodeError:
                return True
        elif isinstance(x, dict):
            for k, v in x.items():
                stack.append(k)
                stack.append(v)
        elif isinstance(x, (list, tuple)):
            stack.extend(x)
    return False


def replay(receipt, source, contract, workdir, rerun_lean=True):
    """recompute everything from (source, contract) and RE-RUN Lean; True only if the fresh receipt equals the given one in every field except wall time, memory and disk locations (types and extra
    keys included). Returns a ReplayResult (ok, why) whose truthiness is ok. An UNRESOLVED receipt claims nothing and is not replayable."""
    try:
        if not isinstance(receipt, dict):
            return ReplayResult(False, "malformed receipt: not an object")
        if receipt.get("status") not in ("PROVEN_BY_LEAN_KERNEL", "REFUTED_BY_LEAN_KERNEL"):
            return ReplayResult(False, "an UNRESOLVED receipt establishes nothing and is not replayable")
        if not rerun_lean:
            return ReplayResult(False, "replay without re-running Lean is not accepted")
        if _unencodable(receipt):
            return ReplayResult(False, "the receipt holds text that cannot be encoded as UTF-8 (a lone surrogate)")
        problem = _exempt_problem(receipt)
        if problem:
            return ReplayResult(False, "an exempt field of the receipt is malformed: %s" % problem)
        fresh = check(source, contract, workdir, label="replay", second_kernel=("second_kernel" in receipt))
        if fresh.get("status") not in ("PROVEN_BY_LEAN_KERNEL", "REFUTED_BY_LEAN_KERNEL"):
            return ReplayResult(False, "the fresh run did not reach a verdict (%s: %s): an environment problem or a receipt that cannot be reproduced" % (fresh.get("status"), str(fresh.get("reason"))[:300]))
        a, b = _strip(fresh), _strip(receipt)
        if fe.canon(a) == fe.canon(b):
            return ReplayResult(True, "replayed: every hash recomputed, Lean re-run, the receipt equals the fresh one")
        for k in sorted(set(a) | set(b)):
            if fe.canon(a.get(k)) != fe.canon(b.get(k)):
                return ReplayResult(False, "field %s differs on replay" % k)
        return ReplayResult(False, "the receipts differ")
    except Exception as ex:  # noqa: BLE001
        return ReplayResult(False, "malformed receipt or replay failure (%s)" % type(ex).__name__)
