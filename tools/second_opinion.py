"""second_opinion.py - LR-1-001: replay a Lean theorem through an INDEPENDENT kernel (nanoda, a separate Rust implementation of the Lean type checker shipped in the toolchain). ASCII only.
Steps (each under the capped runner, each in a FRESH private folder, each with a minimal environment): (1) lean -o <module>.olean <module>.lean ; (2) leanexport <module> -- <theorem> > export
(only the theorem and what it depends on); (3) nanoda_bin <config.json> reads the export and type-checks every declaration with its own kernel; permitted axioms = propext, Quot.sound,
Classical.choice only.
AGREES needs ALL of: nanoda exit code 0; its message "Checked N declarations with no typechecker errors" with N >= 1; and the export really contains a theorem declaration with the requested name
(an export of a name that does not exist checks 0 declarations and is NOT agreement). 'COULD_NOT_RUN' is reported, never counted as agreement.
second_opinion(lean_text, theorem, workdir, label, mem_gib, time_s) -> dict(status in {'AGREES','DISAGREES','COULD_NOT_RUN'}, steps...). mem_gib/time_s are the CALLER's caps for each step.
usage (self-test): python -I -B second_opinion.py <chamber root>"""
import hashlib
import json
import os
import re
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lean_run  # noqa: E402

TOOLCHAIN = os.environ.get("LEAN_RACK_TOOLCHAIN") or sys.exit("LEAN_RACK_TOOLCHAIN is not set: set it to the folder of the Lean toolchain 4.36.0-rc1 (the folder that holds bin and lib)")
BIN = os.path.join(TOOLCHAIN, "bin")
LIB = os.path.join(TOOLCHAIN, "lib", "lean")
MODULE = "LRSecond"   # fixed: the export (and its hash) must not depend on a label
CHECKED_RE = re.compile(r"Checked (\d+) declarations with no typechecker errors")


def minimal_env(run_dir):
    """what a child process gets: no inherited LEAN_PATH, LEAN_SYSROOT, PATH entries of the caller, and a private TEMP."""
    root = lean_run.windows_dir()    # from the Windows API, not from the caller's environment
    return {"SystemRoot": root, "windir": root, "SYSTEMDRIVE": os.path.splitdrive(root)[0], "PATH": BIN + ";" + os.path.join(root, "System32"), "TEMP": run_dir, "TMP": run_dir}


def export_has_theorem(export_path, theorem):
    """True if the NDJSON export holds a `thm` declaration whose (top-level) name is `theorem`."""
    name_idx = set()
    thm_names = set()
    with open(export_path, "rb") as fh:
        for raw in fh:
            if b'"str"' in raw and b'"in"' in raw:
                try:
                    o = json.loads(raw)
                except ValueError:
                    continue
                s = o.get("str")
                if isinstance(s, dict) and s.get("pre") == 0 and s.get("str") == theorem:
                    name_idx.add(o["in"])
            elif raw.startswith(b'{"thm"'):
                try:
                    o = json.loads(raw)
                except ValueError:
                    continue
                thm_names.add(o["thm"].get("name"))
    return bool(name_idx & thm_names)


def second_opinion(lean_text, theorem, workdir, label, mem_gib=6.0, time_s=1200):
    base = os.path.abspath(workdir)
    os.makedirs(base, exist_ok=True)
    d = tempfile.mkdtemp(prefix="second-", dir=base)
    if ";" in d:
        # LEAN_PATH is split at ';': a folder name that holds one would put a SIBLING folder on the search path of the second kernel's steps (review finding P5), so it is not run from such a place
        try:
            os.rmdir(d)
        except OSError:
            pass
        return {"module": MODULE, "theorem": theorem, "dir": d, "steps": {}, "status": "COULD_NOT_RUN",
                "why": "the work folder path contains ';', which would split LEAN_PATH: the second kernel was not run (use a work folder without ';')"}
    src = os.path.join(d, MODULE + ".lean")
    with open(src, "wb") as fh:
        fh.write(lean_text.encode("utf-8"))
    res = {"module": MODULE, "theorem": theorem, "dir": d, "steps": {}}
    env = minimal_env(d)
    env["LEAN_PATH"] = d + ";" + LIB   # the only extra search path: the private folder and the pinned library
    olean = os.path.join(d, MODULE + ".olean")
    r1 = lean_run.run([os.path.join(BIN, "lean.exe"), "-o", olean, src], d, d, "step1-olean", mem_gib=mem_gib, time_s=time_s, env=env)
    res["steps"]["compile_olean"] = {k: r1[k] for k in ("rc", "timed_out", "wall_s", "peak_gib")}
    if r1["rc"] != 0 or not os.path.isfile(olean):
        res["status"] = "COULD_NOT_RUN"
        res["why"] = "lean -o failed: " + (r1["stdout"] + r1["stderr"])[:400]
        return res
    r2 = lean_run.run([os.path.join(BIN, "leanexport.exe"), MODULE, "--", theorem], d, d, "step2-export", mem_gib=mem_gib, time_s=time_s, env=env)
    export_path = os.path.join(d, "step2-export.stdout.txt")
    exp_bytes = os.path.getsize(export_path) if os.path.isfile(export_path) else 0
    res["steps"]["export"] = {k: r2[k] for k in ("rc", "timed_out", "wall_s", "peak_gib")}
    res["steps"]["export"]["export_bytes"] = exp_bytes
    if r2["rc"] != 0 or exp_bytes < 100:
        res["status"] = "COULD_NOT_RUN"
        res["why"] = "leanexport failed: " + (r2["stderr"] + r2["stdout"][:200])[:400]
        return res
    res["export_sha256"] = hashlib.sha256(open(export_path, "rb").read()).hexdigest()
    if not export_has_theorem(export_path, theorem):
        res["status"] = "COULD_NOT_RUN"
        res["why"] = "the export holds no theorem named %r: nothing to check" % theorem
        return res
    cfg = {"export_file_path": export_path, "use_stdin": False, "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"], "unpermitted_axiom_hard_error": True,
           "nat_extension": True, "string_extension": True, "pp_declars": [], "pp_to_stdout": False, "print_success_message": True}
    cfgp = os.path.join(d, "nanoda.json")
    with open(cfgp, "wb") as fh:
        fh.write(json.dumps(cfg, indent=1).encode("ascii"))
    r3 = lean_run.run([os.path.join(BIN, "nanoda_bin.exe"), cfgp], d, d, "step3-nanoda", mem_gib=mem_gib, time_s=time_s, env=env)
    res["steps"]["nanoda"] = {k: r3[k] for k in ("rc", "timed_out", "wall_s", "peak_gib")}
    res["steps"]["nanoda"]["output"] = (r3["stdout"] + r3["stderr"]).strip()[:600]
    m = CHECKED_RE.search(r3["stdout"] + "\n" + r3["stderr"])
    res["steps"]["nanoda"]["declarations_checked"] = int(m.group(1)) if m else None
    if r3["timed_out"] or r3["rc"] is None:
        res["status"] = "COULD_NOT_RUN"
        res["why"] = "nanoda did not finish"
    elif r3["rc"] == 0 and m and int(m.group(1)) >= 1:
        res["status"] = "AGREES"
    elif r3["rc"] == 0:
        res["status"] = "COULD_NOT_RUN"
        res["why"] = "nanoda exited 0 but did not report a checked declaration count >= 1: not counted as agreement"
    else:
        res["status"] = "DISAGREES"
        res["why"] = (r3["stdout"] + r3["stderr"])[:500]
    return res


if __name__ == "__main__":
    ROOT = os.path.abspath(sys.argv[1])
    sys.path.insert(0, os.path.join(ROOT, "candidate"))
    import lr3_frontend as fe  # noqa: E402
    import lr3_lean as ll  # noqa: E402
    con = fe.parse_contract({"function": "clamp", "params": ["x", "lo", "hi"], "precondition": "lo <= hi", "spec": "lo if x < lo else (hi if hi < x else x)"})
    work = os.path.join(ROOT, "results", "second-opinion")
    for name, src in (("good", "def clamp(x, lo, hi):\n    return max(lo, min(x, hi))\n"), ("alt", "def clamp(x, lo, hi):\n    return min(hi, max(lo, x))\n")):
        prog = fe.parse_function(src)
        out = second_opinion(ll.render_single(prog, con), "correct", work, name)
        print(name, out["status"], json.dumps(out["steps"])[:600], out.get("why", ""))
    bad = fe.parse_function("def clamp(x, lo, hi):\n    return max(lo, max(x, hi))\n")
    w = ll.find_witness(bad, con)
    out = second_opinion(ll.render_refutation(bad, con, w), "refuted", work, "bad")
    print("bad(refutation)", out["status"], json.dumps(out["steps"])[:600], out.get("why", ""))
