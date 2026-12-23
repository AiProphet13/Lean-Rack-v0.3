"""verify_receipt.py - LR-1-001: the INDEPENDENT check of a receipt. A script is compiled from its source every time it starts, and this one redirects Python's bytecode cache to a fresh empty private folder BEFORE it
imports anything from the chamber, so no planted __pycache__\\*.pyc of the chamber can be loaded: the code that runs is the source that is hashed. It then
  1. compares every file of candidate/ and tools/ with the APPROVED RELEASE (the manifest of the final run: results/final/FINAL-RUN.json, or any {relative path: sha256} json given with --release);
  2. re-runs the whole check from (source, contract) in this clean process, re-running Lean (and the second kernel when the receipt has one), and compares the fresh receipt with the given one field by field;
  3. says in plain words WHICH kernels stand behind the receipt:
       Lean kernel ........ the theorem (or its negation with a witness) was accepted by Lean
       second kernel ...... AGREES (nanoda re-checked the same proof) | NOT REQUESTED (the receipt says nothing about an independent kernel) | COULD_NOT_RUN (this is NOT agreement) | DISAGREES
A process that checks itself is weaker evidence than this script; the source hash in the receipt, the release manifest and this replay are the evidence that does not live in the audited code.
usage: python -I -B verify_receipt.py <chamber root> <receipt.json> <source.py> <contract.json> [--release <json>|none] [--release-sha256 <hex>] [--require-second-kernel]
exit code: 0 = release identity OK, replay OK and the second kernel AGREES | 10 = replay OK, Lean kernel only (second kernel not requested in the receipt) | 11 = replay OK, the second kernel COULD_NOT_RUN
           12 = replay OK but the release identity was NOT CHECKED (--release none): not a verification of an approved release | 1 = identity or replay FAILED
           3 = replay OK but --require-second-kernel was given and the second kernel does not agree | 2 = usage (an unknown option, a repeated option, a pin with --release none), unreadable input, a repeated key or NaN in the receipt or the contract. ASCII only.
The release manifest lives in the folder it approves unless you pin it: --release-sha256 <hex> demands that the manifest FILE has exactly that sha256 (take the value from outside the folder)."""
import hashlib
import json
import os
import sys
import tempfile

PYC_PREFIX = tempfile.mkdtemp(prefix="lr3-verify-pyc-")
sys.pycache_prefix = PYC_PREFIX      # every read and write of bytecode goes to this fresh empty folder: nothing planted in a __pycache__ of the chamber is ever loaded
sys.dont_write_bytecode = True


def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _no_duplicate_keys(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise ValueError("duplicate key %s" % ascii(k)[:60])
        out[k] = v
    return out


def _bad_constant(name):
    raise ValueError("%s is not valid JSON" % name)


def parse_json(raw):
    """bytes -> value, so that two readers cannot disagree about it: a repeated key (a last-wins reader and a first-wins reader would see different statuses) and NaN/Infinity are refused"""
    return json.loads(raw.decode("utf-8"), object_pairs_hook=_no_duplicate_keys, parse_constant=_bad_constant)


def load_json(path):
    with open(path, "rb") as fh:
        return parse_json(fh.read())


def plain(x, n=200):
    """text that came from a receipt (or a path), printed so that it cannot forge a line: ASCII, every control character escaped, cut"""
    return ascii(str(x))[1:-1][:n]


def release_identity(root, release_path, want_sha=None):
    """(status, text, manifest): OK / FAILED / NOT CHECKED against the approved release manifest. want_sha: the sha256 the manifest FILE must have (given by the caller from outside the folder)"""
    if release_path == "none":
        return "NOT CHECKED", "no release manifest was given (--release none): the files were not compared with an approved release", None
    try:
        with open(release_path, "rb") as fh:
            raw = fh.read()   # read ONCE: the bytes that are hashed are the bytes that are parsed (a file swapped in between cannot give a hash of one text and a manifest of another)
        msha = hashlib.sha256(raw).hexdigest()
        doc = parse_json(raw)
        man = doc.get("manifest_before", doc)
        assert isinstance(man, dict) and man and all(isinstance(k, str) and isinstance(v, str) and len(v) == 64 for k, v in man.items())
    except Exception as ex:  # noqa: BLE001
        return "FAILED", "the release manifest %s cannot be read (%s)" % (plain(release_path), type(ex).__name__), None
    if want_sha is not None and msha != want_sha:
        return "FAILED", "the release manifest %s has sha256 %s, not the %s that --release-sha256 asked for" % (plain(release_path), msha, want_sha), None
    problems = []
    seen = 0
    for sub in ("candidate", "tools"):
        base = os.path.join(root, sub)
        names = sorted(n for n in os.listdir(base) if os.path.isfile(os.path.join(base, n)))   # a sourceless .pyc or a planted helper is a file that is not in the release
        for n in names:
            rel = "%s/%s" % (sub, n)
            seen += 1
            if rel not in man:
                problems.append("%s is not part of the approved release" % plain(rel, 120))
            elif sha256_file(os.path.join(base, n)) != man[rel]:
                problems.append("%s differs from the approved release" % plain(rel, 120))
        for n in sorted(os.listdir(base)):
            if os.path.isdir(os.path.join(base, n)) and n != "__pycache__":
                problems.append("%s is a directory: a package there can shadow a standard-library module and is not part of the approved release" % plain("%s/%s" % (sub, n), 120))
        for rel in man:
            if rel.startswith(sub + "/") and not os.path.isfile(os.path.join(root, rel)):
                problems.append("%s of the approved release is missing" % plain(rel, 120))   # a manifest key is as untrusted as a receipt: it can hold line breaks
    if problems:
        return "FAILED", "; ".join(problems[:6]), None
    pinned = "the sha256 asked for with --release-sha256" if want_sha is not None else "NOT pinned: no --release-sha256 was given, so a folder that rewrote its own manifest would pass"
    return "OK", "%d files of candidate/ and tools/ equal the approved release (%s, manifest file sha256 %s = %s)" % (seen, plain(os.path.basename(release_path), 120), msha, pinned), man


def main(argv):
    try:
        sys.stdout.reconfigure(errors="backslashreplace")   # a path with a character the console code page cannot print must not crash the verifier (exit 1 means FAILED) before it has verified anything
    except (AttributeError, ValueError, OSError):
        pass
    pos = []
    flags = []
    release = None
    want_sha = None
    i = 0
    while i < len(argv):
        a = argv[i]
        if a in ("--release", "--release-sha256"):
            val = argv[i + 1] if i + 1 < len(argv) else None
            if a == "--release":
                if release is not None:
                    print("--release was given twice")
                    return 2
                if val is None or val.startswith("--"):
                    print("--release needs a file name or the word none")
                    return 2
                release = val
            else:
                if want_sha is not None:
                    print("--release-sha256 was given twice")
                    return 2
                if val is None or len(val) != 64 or any(c not in "0123456789abcdef" for c in val):
                    print("--release-sha256 needs the 64 lowercase hex digits of the sha256 of the release manifest file")
                    return 2
                want_sha = val
            i += 2
            continue
        if a == "--require-second-kernel":
            flags.append(a)
        elif a.startswith("--"):
            # an option that is not known is never ignored: a misspelt or '='-spelt --release-sha256 would otherwise leave the pin silently off
            print("unknown option %s: nothing was verified (the options are --release <json>|none, --release-sha256 <hex>, --require-second-kernel)" % plain(a, 60))
            return 2
        else:
            pos.append(a)
        i += 1
    if release == "none" and want_sha is not None:
        print("--release-sha256 cannot be combined with --release none: the pin would not be used")
        return 2
    if len(pos) != 4:
        print("usage: verify_receipt.py <chamber root> <receipt.json> <source.py> <contract.json> [--release <json>|none] [--release-sha256 <hex>] [--require-second-kernel]")
        return 2
    root = os.path.abspath(pos[0])
    try:
        receipt = load_json(pos[1])
        source = open(pos[2], "rb").read().decode("utf-8")
        contract = load_json(pos[3])
    except Exception as ex:  # noqa: BLE001
        print("cannot read the inputs: %s (%s)" % (type(ex).__name__, plain(ex, 120)))
        return 2
    if release is None:
        release = os.path.join(root, "results", "final", "FINAL-RUN.json")
    print("VERIFY RECEIPT (clean process, bytecode cache redirected to %s)" % plain(PYC_PREFIX, 200))
    rstatus, rtext, man = release_identity(root, release, want_sha)
    print("  release identity : %s - %s" % (rstatus, rtext))
    pyc_present = sum(1 for sub in ("candidate", "tools") for n in (os.listdir(os.path.join(root, sub, "__pycache__")) if os.path.isdir(os.path.join(root, sub, "__pycache__")) else []) if n.endswith(".pyc"))
    print("  code loaded from : source files only (%d .pyc files lie in the chamber's __pycache__ folders and are NOT read)" % pyc_present)
    if rstatus == "FAILED":
        print("  RESULT: FAILED - the code in this folder is not the approved release; nothing was replayed")
        return 1
    sys.path.insert(0, os.path.join(root, "candidate"))
    import lr3_lean as ll  # noqa: E402
    if os.path.normcase(os.path.realpath(os.path.dirname(ll.__file__))) != os.path.normcase(os.path.realpath(os.path.join(root, "candidate"))):
        print("  RESULT: FAILED - lr3_lean was not loaded from the chamber's candidate folder")
        return 1
    work = tempfile.mkdtemp(prefix="lr3-verify-work-")
    rp = ll.replay(receipt, source, contract, work)
    ok = bool(rp[0])
    print("  replay           : %s - %s" % ("OK" if ok else "FAILED", plain(rp[1], 400)))
    if not ok:
        print("  RESULT: FAILED - the receipt is not reproduced by the approved release")
        return 1
    gen = receipt.get("generator") if isinstance(receipt.get("generator"), dict) else {}
    if man is not None:
        lines = ["%s\t%s" % (k, man[k]) for pre in ("candidate/", "tools/") for k in sorted(x for x in man if x.startswith(pre))]
        want = hashlib.sha256("\n".join(lines).encode("utf-8")).hexdigest()
        got = gen.get("folder_sha256")
        print("  generator tree   : %s - the receipt names the tree %s, the approved release is %s" % ("MATCHES" if got == want else "DIFFERS", plain(got, 16), want[:16]))
        if got != want:
            print("  RESULT: FAILED - the receipt was produced by a different tree than the approved release")
            return 1
    else:
        print("  generator tree   : NOT CHECKED (no approved release given); the receipt names the tree %s" % plain(gen.get("folder_sha256"), 16))
    st = receipt.get("status")
    what = "the theorem" if st == "PROVEN_BY_LEAN_KERNEL" else "the negation of the theorem with the witness shown"
    print("  Lean kernel      : ACCEPTED %s (receipt status %s, re-checked now)" % (what, plain(st, 40)))
    sk = receipt.get("second_kernel")
    code = 10
    if not isinstance(sk, dict):
        print("  second kernel    : NOT REQUESTED - this receipt says nothing about an independent kernel; only Lean checked it")
        code = 10
    elif sk.get("status") == "AGREES":
        print("  second kernel    : AGREES - nanoda re-checked the same proof (%s declarations); re-run now as part of the replay" % plain(sk.get("declarations_checked"), 12))
        code = 0
    elif sk.get("status") == "COULD_NOT_RUN":
        print("  second kernel    : COULD_NOT_RUN - this is NOT agreement; only Lean checked it (%s)" % plain(sk.get("why"), 300))
        code = 11
    else:
        print("  second kernel    : %s - not agreement" % plain(sk.get("status"), 40))
        code = 11
    if code != 0 and "--require-second-kernel" in flags:
        print("  RESULT: replay OK, but --require-second-kernel was given and the second kernel does not agree")
        return 3
    if man is None:
        code = 12
    print("  RESULT: %s (receipt status %s)" % ({0: "VERIFIED by Lean and by the independent kernel (nanoda)", 10: "VERIFIED by Lean only", 11: "VERIFIED by Lean only (the second kernel could not run)",
                                                12: "replay OK, but the release identity was NOT CHECKED (--release none): this is NOT a verification against an approved release"}[code], plain(st, 40)))
    return code


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
