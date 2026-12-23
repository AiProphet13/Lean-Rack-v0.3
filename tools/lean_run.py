"""lean_run.py - LR-1-001: run ONE program (Lean, lake, nanoda, ...) inside a Windows job object: memory cap, wall-time cap, kill on close, below-normal priority, stdin closed,
stdout/stderr to files. ASCII only. Standard library only. Adapted from cm-ver-001/run_lean.py (same mechanism), generalised to any command and working folder.
As a module:  run(cmd, cwd, outdir, label, mem_gib=4.0, time_s=300, env=None) -> dict   (never raises for a failing program; raises only if the job object itself cannot be set up)
As a CLI:     python -I -B lean_run.py <outdir> <label> <mem_gib> <time_s> <cwd> -- <command ...>
Whatever happens inside run() (a timeout, an exception, an interrupt), nothing it started outlives the call: the job object is closed in a finally block and KILL_ON_JOB_CLOSE ends every process in it."""
import ctypes
import ctypes.wintypes as w
import os
import subprocess
import sys
import time

k32 = ctypes.WinDLL("kernel32", use_last_error=True)
k32.CreateJobObjectW.restype = w.HANDLE
k32.CreateJobObjectW.argtypes = [w.LPVOID, w.LPCWSTR]
k32.SetInformationJobObject.argtypes = [w.HANDLE, ctypes.c_int, w.LPVOID, w.DWORD]
k32.QueryInformationJobObject.argtypes = [w.HANDLE, ctypes.c_int, w.LPVOID, w.DWORD, w.LPVOID]
k32.AssignProcessToJobObject.argtypes = [w.HANDLE, w.HANDLE]
k32.TerminateJobObject.argtypes = [w.HANDLE, w.UINT]
k32.CloseHandle.argtypes = [w.HANDLE]


def windows_dir():
    """the Windows directory from the Windows API: a SystemRoot chosen by the caller would put a directory of its choice on the PATH of every child process"""
    buf = ctypes.create_unicode_buffer(260)
    n = ctypes.windll.kernel32.GetSystemWindowsDirectoryW(buf, 260)
    if n <= 0 or n >= 260:
        raise OSError("GetSystemWindowsDirectoryW failed")
    return buf.value


class IOC(ctypes.Structure):
    _fields_ = [(n, ctypes.c_ulonglong) for n in ("a", "b", "c", "d", "e", "f")]


class BASIC(ctypes.Structure):
    _fields_ = [("PerProcessUserTimeLimit", ctypes.c_int64), ("PerJobUserTimeLimit", ctypes.c_int64), ("LimitFlags", w.DWORD),
                ("MinimumWorkingSetSize", ctypes.c_size_t), ("MaximumWorkingSetSize", ctypes.c_size_t), ("ActiveProcessLimit", w.DWORD),
                ("Affinity", ctypes.c_size_t), ("PriorityClass", w.DWORD), ("SchedulingClass", w.DWORD)]


class EXT(ctypes.Structure):
    _fields_ = [("Basic", BASIC), ("Io", IOC), ("ProcessMemoryLimit", ctypes.c_size_t), ("JobMemoryLimit", ctypes.c_size_t),
                ("PeakProcessMemoryUsed", ctypes.c_size_t), ("PeakJobMemoryUsed", ctypes.c_size_t)]


def run(cmd, cwd, outdir, label, mem_gib=4.0, time_s=300, env=None):
    mem_gib = float(mem_gib)   # a bad argument must fail HERE, before anything is started
    time_s = float(time_s)
    os.makedirs(outdir, exist_ok=True)
    job = k32.CreateJobObjectW(None, None)
    try:
        info = EXT()
        info.Basic.LimitFlags = 0x200 | 0x2000  # JOB_MEMORY | KILL_ON_JOB_CLOSE
        info.JobMemoryLimit = int(mem_gib * 1024 ** 3)
        if not k32.SetInformationJobObject(job, 9, ctypes.byref(info), ctypes.sizeof(info)):
            raise OSError("SetInformationJobObject failed %d" % ctypes.get_last_error())
        out = os.path.join(outdir, label + ".stdout.txt")
        err = os.path.join(outdir, label + ".stderr.txt")
        t0 = time.time()
        timed_out = False
        started = True
        rc = None
        with open(out, "wb") as fo, open(err, "wb") as fe:
            try:
                p = subprocess.Popen(cmd, cwd=cwd, stdout=fo, stderr=fe, stdin=subprocess.DEVNULL, env=env, creationflags=0x4000)  # BELOW_NORMAL_PRIORITY_CLASS
            except OSError as ex:
                started = False
                fe.write(("could not start: %s" % ex).encode("utf-8", "replace"))
            if started:
                if not k32.AssignProcessToJobObject(job, int(p._handle)):
                    p.kill()
                    raise OSError("AssignProcessToJobObject failed %d" % ctypes.get_last_error())
                try:
                    rc = p.wait(time_s)
                except subprocess.TimeoutExpired:
                    timed_out = True
                    k32.TerminateJobObject(job, 99)
                    rc = p.wait(30)
        wall = time.time() - t0
        q = EXT()
        k32.QueryInformationJobObject(job, 9, ctypes.byref(q), ctypes.sizeof(q), None)
        peak = q.PeakJobMemoryUsed / 1024 ** 3
        so = open(out, "rb").read().decode("utf-8", "replace")
        se = open(err, "rb").read().decode("utf-8", "replace")
        return {"label": label, "cmd": [str(c) for c in cmd], "started": started, "rc": rc, "timed_out": timed_out, "wall_s": round(wall, 2), "peak_gib": round(peak, 3),
                "mem_cap_gib": mem_gib, "time_cap_s": time_s, "stdout": so, "stderr": se}
    finally:
        k32.CloseHandle(job)   # KILL_ON_JOB_CLOSE: whatever is still running in the job ends here, also when an exception or an interrupt got us out of the wait


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")  # Lean prints unicode (<=, arrows); the default console codec cannot
    outdir, label, mem, tcap, cwd = sys.argv[1:6]
    assert sys.argv[6] == "--"
    r = run(sys.argv[7:], cwd, outdir, label, float(mem), float(tcap))
    print({k: v for k, v in r.items() if k not in ("stdout", "stderr")})
    print(r["stdout"][:2000])
    print(r["stderr"][:2000])
