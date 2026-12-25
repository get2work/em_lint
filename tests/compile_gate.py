"""Compile fixtures through a validator and classify each result against the manifest expectation.

FIXTURES_DIR/manifest.json holds {"fixtures": [{"file": "a.em", "expect": "clean"}]}: `expect` is clean, broken or
problem (incomplete), and `ffi: true` marks a fixture that needs FFI permission.

The validator gets one absolute .em path and must exit 0 when it compiles, or exit 1 and print the compiler's
`"ok": false` reply when it does not. Anything else (a timeout, a connection error, an empty reply) is no verdict and
stops the run, because the compiler may still be busy with that file. Runs serially; FFI fixtures are never compiled. A
multi-file fixture is flattened with em_lint.py -E first: the validator cannot resolve relative includes.

OUT/results.jsonl gets one line before each compile and one per result, so a crash leaves a record.
"""

import argparse
from collections import Counter
import contextlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import time


ROOT = Path(__file__).resolve().parents[1]
CLASSES = ("COMPILE_OK", "EXPECTED_REJECTION", "FALSE_POSITIVE", "FALSE_NEGATIVE", "FFI_PERMISSION",
           "EXPECTED_PREPROCESSING_FAILURE", "UNSUPPORTED", "INFRASTRUCTURE_FAILURE")
AGREE = {"COMPILE_OK", "EXPECTED_REJECTION"}
MISSING_FILE = re.compile(r"\b(?:module|include) not found\b")
INELIGIBLE = {"FFI_PERMISSION", "INFRASTRUCTURE_FAILURE", "EXPECTED_PREPROCESSING_FAILURE"}


@contextlib.contextmanager
def locked(path):
    """Hold an exclusive lock on path so compiles serialise with other processes using the same file."""
    if not path:
        yield
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "a+b") as handle:
        if os.name == "nt":
            import msvcrt
            while True:
                try:
                    handle.seek(0)
                    msvcrt.locking(handle.fileno(), msvcrt.LK_NBLCK, 1)
                    break
                except OSError:
                    time.sleep(1)
        else:
            import fcntl
            fcntl.flock(handle, fcntl.LOCK_EX)
        try:
            yield
        finally:
            if os.name == "nt":
                handle.seek(0)
                msvcrt.locking(handle.fileno(), msvcrt.LK_UNLCK, 1)


def validate(command, path, timeout):
    """Return ("compiled" | "rejected" | "infrastructure", output)."""
    try:
        result = subprocess.run([*command, str(path)], capture_output=True, encoding="utf-8", errors="replace",
                                timeout=timeout)
    except subprocess.TimeoutExpired:
        return "infrastructure", f"validator timed out after {timeout}s"
    except OSError as error:
        return "infrastructure", str(error)
    text = (result.stdout + result.stderr).strip()
    refused = re.search(r'"ok"\s*:\s*false', text)
    if (result.returncode not in (0, 1) or "Traceback (most recent call last)" in result.stderr
            or result.returncode == 1 and not refused):
        return "infrastructure", text or f"empty reply, exit code {result.returncode}"
    return ("rejected" if refused else "compiled"), text


def classify(expect, outcome, text):
    if outcome == "infrastructure":
        return "INFRASTRUCTURE_FAILURE"
    if "requires FFI permission" in text:
        return "FFI_PERMISSION"
    compiled = outcome == "compiled"
    if expect == "problem":
        return "UNSUPPORTED" if compiled else "EXPECTED_PREPROCESSING_FAILURE"
    if expect == "clean":
        return "COMPILE_OK" if compiled else "FALSE_NEGATIVE"
    if not compiled and MISSING_FILE.search(text):
        return "UNSUPPORTED"  # rejected before the mistake under test was reached
    return "FALSE_POSITIVE" if compiled else "EXPECTED_REJECTION"


def with_main(text):
    """text with an empty `void main() {}` appended unless it defines a main of any return type."""
    return text if re.search(r"(?<![\w:.])main\s*\([^()]*\)\s*(?:const\s*)?\{", text) else text + "\nvoid main() {}\n"


def prepare(item, fixtures, out):
    """Return (result, copy to compile), or (final result, None) for a fixture that is not compiled."""
    result = dict(file=item["file"], expect=item["expect"])
    if item.get("ffi"):
        proof = ", ".join(item.get("compile_proof", []))
        detail = "not compiled" + (f"; compile_proof {proof}" if proof else "")
        return dict(result, status="FFI_PERMISSION", detail=detail), None
    entry = fixtures / item["file"]
    if entry.name == "main.em":
        # The validator cannot resolve relative includes, so a multi-file fixture is compiled flattened.
        flat = subprocess.run([sys.executable, "-B", str(ROOT / "em_lint.py"), "-E", "main.em"], cwd=entry.parent,
                              capture_output=True, encoding="utf-8", errors="replace")
        result["flattened"] = True
        if flat.returncode:
            status = "UNSUPPORTED" if item["expect"] == "clean" else "EXPECTED_PREPROCESSING_FAILURE"
            return dict(result, status=status, detail="em_lint -E failed: " + (flat.stdout + flat.stderr).strip()), None
        target, text = out / "flat" / (item["file"].replace("/", "__")), flat.stdout
    else:
        target, text = out / "sources" / item["file"], entry.read_text(encoding="utf-8")
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(with_main(text), encoding="utf-8", newline="\n")
    return result, target.resolve()


def record(log, entry):
    log.write(json.dumps(entry) + "\n")
    log.flush()
    os.fsync(log.fileno())  # a flush alone does not survive a power loss or a system crash


def summarize(results):
    counts = Counter(r["status"] for r in results)
    eligible = sum(n for status, n in counts.items() if status not in INELIGIBLE)
    agree = sum(counts[status] for status in AGREE)
    return dict(counts={status: counts[status] for status in CLASSES}, eligible=eligible, agree=agree,
                agreement=round(agree / eligible * 100, 2) if eligible else None)


def parse_args(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("fixtures", metavar="FIXTURES_DIR", type=Path, help="folder with manifest.json")
    parser.add_argument("--validator", required=True, help='command run as VALIDATOR PATH, e.g. "python em_validate.py"')
    parser.add_argument("--lock-file", type=Path, help="hold an exclusive lock on this file while compiling")
    parser.add_argument("--out", type=Path, default=ROOT / "_scratch" / "compile_gate",
                        help="compiled copies, results.jsonl and results.json (default: _scratch/compile_gate)")
    parser.add_argument("--timeout", type=float, default=30, help="seconds per compile (default: 30)")
    return parser.parse_args(argv)


def main(argv=None):
    args = parse_args(argv)
    command = [token.strip('"') for token in shlex.split(args.validator, posix=os.name != "nt")]
    manifest = json.loads((args.fixtures / "manifest.json").read_text(encoding="utf-8"))
    manifest = manifest["fixtures"] if isinstance(manifest, dict) else manifest
    results = []
    args.out.mkdir(parents=True, exist_ok=True)
    with locked(args.lock_file), open(args.out / "results.jsonl", "w", encoding="utf-8", newline="\n") as log:
        for n, item in enumerate(manifest, 1):
            result, target = prepare(item, args.fixtures, args.out)
            if target:
                print(f"{n}/{len(manifest)} compiling {item['file']}", flush=True)
                record(log, dict(file=item["file"], compiling=time.strftime("%Y-%m-%d %H:%M:%S")))
                outcome, text = validate(command, target, args.timeout)
                result.update(status=classify(item["expect"], outcome, text), outcome=outcome, detail=text)
            record(log, result)
            results.append(result)
            if result["status"] not in AGREE:
                print(f"{n}/{len(manifest)} {result['status']} {item['file']}\n    {result['detail']}", flush=True)
            if result["status"] == "INFRASTRUCTURE_FAILURE":
                break
    not_run = len(manifest) - len(results)
    stopped = results[-1]["file"] if results and results[-1]["status"] == "INFRASTRUCTURE_FAILURE" else None
    summary = dict(summarize(results), complete=stopped is None, stopped_at=stopped, not_run=not_run)
    (args.out / "results.json").write_text(json.dumps(dict(summary, results=results), indent=1) + "\n",
                                           encoding="utf-8")
    print(" ".join(f"{status}={n}" for status, n in summary["counts"].items()))
    print(f"eligible agreement: {summary['agree']}/{summary['eligible']}"
          + (f" ({summary['agreement']}%)" if summary["eligible"] else ""))
    if stopped:
        print(f"INCOMPLETE: stopped at {stopped}, {not_run} of {len(manifest)} fixtures not run. The compiler may still be "
              "busy with that file: check it before you run anything else.")
    return 1 if any(summary["counts"][s] for s in ("FALSE_POSITIVE", "FALSE_NEGATIVE", "INFRASTRUCTURE_FAILURE")) else 0


if __name__ == "__main__":
    sys.exit(main())
