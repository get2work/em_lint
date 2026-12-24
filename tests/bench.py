"""Benchmark the working-tree em_lint.py against a git ref: alternating runs, medians of the reported ms and of the CPU
time of the whole process. On a busy machine only the CPU time is worth comparing."""

import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import sys
import time


ROOT = Path(__file__).resolve().parents[1]
MODES = ((), ("--deep",))


def ref_script(ref, folder):
    """Write the ref's em_lint.py to folder/<short hash>.py once and return (short hash, path)."""
    commit = subprocess.check_output(["git", "rev-parse", "--short", ref + "^{commit}"], cwd=ROOT,
                                     encoding="utf-8").strip()
    path = folder / f"{commit}.py"
    if not path.is_file():
        folder.mkdir(parents=True, exist_ok=True)
        # Since 0.4.0 em_lint.py only starts the program, and the Python linter is in reference/.
        source = subprocess.run(["git", "show", f"{commit}:reference/em_lint.py"], cwd=ROOT, capture_output=True)
        path.write_bytes(source.stdout if source.returncode == 0 else
                         subprocess.check_output(["git", "show", f"{commit}:em_lint.py"], cwd=ROOT))
    return commit, path


def child_cpu_ms(process=None):
    """CPU time of the finished process, or of all finished children where the system keeps only that sum."""
    if os.name != "nt":
        import resource
        used = resource.getrusage(resource.RUSAGE_CHILDREN)
        return (used.ru_utime + used.ru_stime) * 1000
    if process is None:
        return 0
    times = [ctypes.c_uint64() for _ in range(4)]  # created, ended, kernel and user, in units of 100 ns
    if not ctypes.WinDLL("kernel32").GetProcessTimes(ctypes.c_void_p(int(process._handle)), *map(ctypes.byref, times)):
        raise OSError("GetProcessTimes failed")
    return (times[2].value + times[3].value) / 10000


def run(script, file, mode, root):
    # In a Windows venv sys.executable only starts the real interpreter, whose CPU time is the one to read.
    python = getattr(sys, "_base_executable", None) or sys.executable
    command = [python, "-B", str(script), "--json", *mode, *(("--root", str(root)) if root else ()), file.name]
    before, start = child_cpu_ms(), time.perf_counter()
    process = subprocess.Popen(command, cwd=file.parent, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               encoding="utf-8", errors="replace")
    stdout, stderr = process.communicate()
    wall = (time.perf_counter() - start) * 1000
    cpu = child_cpu_ms(process) - before
    try:
        report = json.loads(stdout)
    except ValueError:
        report = {"problems": [stderr.strip()[-300:]]}
    diagnostics = sorted((d["severity"], d["rule"], d["file"], d["line"], d["message"])
                         for d in report.get("diagnostics", []))
    digest = hashlib.sha1(json.dumps([diagnostics, report.get("problems", [])]).encode()).hexdigest()[:12]
    return dict(exit=process.returncode, ms=report.get("ms"), wall=round(wall, 1), cpu=round(cpu, 1),
                lines=report.get("lines"), findings=len(report.get("findings", [])), warnings=len(report.get("warnings", [])), digest=digest)


def summarize(runs):
    ms = [r["ms"] for r in runs if r["ms"] is not None]
    last = runs[-1]
    return dict(ms=median(ms) if ms else None, wall=median(r["wall"] for r in runs),
                cpu=median(r["cpu"] for r in runs), counts=f"{last['exit']}/{last['findings']}/{last['warnings']}",
                digests={r["digest"] for r in runs})


def parse_args(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", metavar="FILE", nargs="+", type=Path)
    parser.add_argument("--ref", default="70c02bc", help="git ref to compare against (default: 70c02bc)")
    parser.add_argument("--runs", type=int, default=5, help="runs per version, file and mode (default: 5)")
    parser.add_argument("--root", type=Path, help="passed to em_lint.py --root")
    parser.add_argument("--json", metavar="OUT", type=Path, help="save the raw numbers")
    args = parser.parse_args(argv)
    if args.runs < 1:
        parser.error("--runs must be at least 1")
    return args


def main(argv=None):
    args = parse_args(argv)
    commit, ref = ref_script(args.ref, ROOT / "_scratch" / "bench")
    versions = {commit: ref, "current": ROOT / "reference/em_lint.py"}
    rows, raw = [], []
    for file in (f.resolve() for f in args.files):
        for mode in MODES:
            runs = {name: [] for name in versions}
            for n in range(args.runs):
                for name, script in versions.items():
                    runs[name].append(run(script, file, mode, args.root))
                print(f"{file.name} {' '.join(mode) or 'default'} run {n + 1}/{args.runs}", file=sys.stderr, flush=True)
            old, new = summarize(runs[commit]), summarize(runs["current"])
            delta = (new["ms"] - old["ms"]) / old["ms"] * 100 if old["ms"] and new["ms"] is not None else None
            differ = old["digests"] != new["digests"] or len(old["digests"]) > 1
            rows.append((file.name, runs["current"][-1]["lines"], " ".join(mode) or "default", old, new, delta, differ))
            raw.append(dict(file=file.name, mode=" ".join(mode) or "default", ref=runs[commit], current=runs["current"]))

    print(f"{'file':40} {'lines':>7} {'mode':7} {commit + ' ms':>12} {'current ms':>12} {'delta':>7} "
          f"{'ref wall':>9} {'cur wall':>9} {'ref cpu':>8} {'cur cpu':>8} {'delta':>7} "
          f"{'ref e/f/w':>9} {'cur e/f/w':>9}  diagnostics")
    for name, lines, mode, old, new, delta, differ in rows:
        cpu = f"{(new['cpu'] - old['cpu']) / old['cpu'] * 100:+.1f}%" if old["cpu"] else "-"
        ms = [f"{v['ms']:.1f}" if v["ms"] is not None else "-" for v in (old, new)]
        print(f"{name[:40]:40} {lines or 0:>7} {mode:7} {ms[0]:>12} {ms[1]:>12} "
              f"{'-' if delta is None else f'{delta:+.1f}%':>7} {old['wall']:>9.0f} {new['wall']:>9.0f} "
              f"{old['cpu']:>8.0f} {new['cpu']:>8.0f} {cpu:>7} "
              f"{old['counts']:>9} {new['counts']:>9}  {'DIFFER' if differ else 'same'}")
    print(f"{args.runs} alternating runs per version; medians in ms; e/f/w = exit/findings/warnings; "
          f"{sum(r[-1] for r in rows)} of {len(rows)} rows with differing diagnostics")
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(dict(ref=commit, runs=args.runs, results=raw), indent=1) + "\n",
                             encoding="utf-8")


if __name__ == "__main__":
    main()
