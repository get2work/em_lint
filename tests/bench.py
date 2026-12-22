"""Benchmark the working-tree em_lint.py against a git ref: alternating runs, medians of the reported ms."""

import argparse
import hashlib
import json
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
        path.write_bytes(subprocess.check_output(["git", "show", f"{commit}:em_lint.py"], cwd=ROOT))
    return commit, path


def run(script, file, mode, root):
    command = [sys.executable, "-B", str(script), "--json", *mode, *(("--root", str(root)) if root else ()), file.name]
    start = time.perf_counter()
    result = subprocess.run(command, cwd=file.parent, capture_output=True, encoding="utf-8", errors="replace")
    wall = (time.perf_counter() - start) * 1000
    try:
        report = json.loads(result.stdout)
    except ValueError:
        report = {"problems": [result.stderr.strip()[-300:]]}
    diagnostics = sorted((d["severity"], d["rule"], d["file"], d["line"], d["message"])
                         for d in report.get("diagnostics", []))
    digest = hashlib.sha1(json.dumps([diagnostics, report.get("problems", [])]).encode()).hexdigest()[:12]
    return dict(exit=result.returncode, ms=report.get("ms"), wall=round(wall, 1), lines=report.get("lines"),
                findings=len(report.get("findings", [])), warnings=len(report.get("warnings", [])), digest=digest)


def summarize(runs):
    ms = [r["ms"] for r in runs if r["ms"] is not None]
    last = runs[-1]
    return dict(ms=median(ms) if ms else None, wall=median(r["wall"] for r in runs),
                counts=f"{last['exit']}/{last['findings']}/{last['warnings']}", digests={r["digest"] for r in runs})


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
    versions = {commit: ref, "current": ROOT / "em_lint.py"}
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
          f"{'ref wall':>9} {'cur wall':>9} {'ref e/f/w':>9} {'cur e/f/w':>9}  diagnostics")
    for name, lines, mode, old, new, delta, differ in rows:
        ms = [f"{v['ms']:.1f}" if v["ms"] is not None else "-" for v in (old, new)]
        print(f"{name[:40]:40} {lines or 0:>7} {mode:7} {ms[0]:>12} {ms[1]:>12} "
              f"{'-' if delta is None else f'{delta:+.1f}%':>7} {old['wall']:>9.0f} {new['wall']:>9.0f} "
              f"{old['counts']:>9} {new['counts']:>9}  {'DIFFER' if differ else 'same'}")
    print(f"{args.runs} alternating runs per version; medians in ms; e/f/w = exit/findings/warnings; "
          f"{sum(r[-1] for r in rows)} of {len(rows)} rows with differing diagnostics")
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(dict(ref=commit, runs=args.runs, results=raw), indent=1) + "\n",
                             encoding="utf-8")


if __name__ == "__main__":
    main()
