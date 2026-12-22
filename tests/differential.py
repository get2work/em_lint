"""Report diagnostics the working-tree em_lint.py adds or removes relative to a git ref (or, with --ref-file, a saved
copy of em_lint.py).

Fixture mode (default) exports the CLI fixtures and runs every manifest call in default and --deep. Corpus mode
(--corpus DIR) runs every .em file under DIR in both modes. Results of both versions are cached under
_scratch/differential, the current ones by the content hash of em_lint.py, and saved while running: a stopped run
continues where it was. They are reused while the source is unchanged: fixtures by content, corpus entries by mtime
and size, not their includes. So a cached corpus result is rerun before it counts as a difference, but one that shows
no difference is not: a difference that only appears with a since changed include is missed. Delete the current-*.json
file to rule that out. A corpus file that disappears during the run is reported as vanished and not compared.
The files that got slowest are listed at the end, from em_lint's own `ms` (wall time, so the load of that run
counts); that never affects the exit code.
Exit 1 on any difference not listed in --allow: a JSON list of {"fixture"|"path", "sign", "rule", "line", "message"}
objects (any subset; "severity", "file" and "mode" are also accepted, and a free-text "reason" is ignored), or a
previous --json output.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import fnmatch
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from bench import ref_script


ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "_scratch" / "differential"
MODES = {"default": (), "deep": ("--deep",)}
DROP = ("--json", "--quiet", "--diagnostics", "-E", "--expand")
SAVE_EVERY = 500  # runs
SLOW_MS = 2000  # below this a ratio is mostly noise
SLOWEST = 10
ALLOW_KEYS = {"fixture": "target", "path": "target", "target": "target", "sign": "sign", "rule": "rule", "line": "line",
              "message": "message", "severity": "severity", "file": "file", "mode": "mode"}


def vanished(script, job):
    """Whether the job's corpus file is gone. A missing interpreter or linter ends the run instead."""
    for tool in (sys.executable, script):
        if not os.path.isfile(tool):
            raise SystemExit(f"no such file: {tool}")
    return "source" in job and not os.path.isfile(job["source"])


def lint(script, job, timeout):
    """Run one CLI call and reduce it to its state, exit code and sorted diagnostics (problems included)."""
    gone = dict(state="vanished", exit=None, diagnostics=[])
    if job["fingerprint"] is None:
        return gone
    command = [sys.executable, "-B", str(script), "--json", *job["args"]]
    try:
        result = subprocess.run(command, cwd=job["cwd"], input=job.get("stdin", ""), capture_output=True,
                                encoding="utf-8", errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired:
        return dict(state="timeout", exit=None, diagnostics=[])
    except OSError:
        if vanished(script, job):
            return gone
        raise
    if vanished(script, job):
        return gone
    if result.returncode not in (0, 1, 2) or "Traceback (most recent call last)" in result.stderr:
        return dict(state="crash", exit=result.returncode, diagnostics=[], detail=result.stderr.strip()[-500:])
    try:
        report = json.loads(result.stdout)
    except ValueError:
        # Rejected arguments print usage instead of JSON; keep the error line.
        lines = (result.stderr or result.stdout).strip().splitlines()
        if result.returncode == 1 or not lines:  # findings come as JSON, so the linter was ended from outside
            return dict(state="crash", exit=result.returncode, diagnostics=[], detail="no JSON output")
        report = {"problems": lines[-1:]}
    diagnostics = [[d["severity"], d["rule"], d["file"], d["line"], d["message"]] for d in report.get("diagnostics", [])]
    diagnostics += [["problem", "", "", 0, problem] for problem in report.get("problems", [])]
    return dict(state="ok", exit=result.returncode, diagnostics=sorted(diagnostics), ms=report.get("ms"),
                lines=report.get("lines"))


def compare(target, mode, old, new):
    """Rows for every diagnostic whose multiplicity changed, plus state and exit-code changes. None if one vanished."""
    rows = []
    if "vanished" in (old["state"], new["state"]):
        return rows
    if old["state"] != new["state"] or old["exit"] != new["exit"]:
        rows.append(dict(target=target, mode=mode, sign="!", severity="", rule=old["state"] != new["state"] and "state"
                         or "exit", file="", line=0, count=1,
                         message=f"{old['state']} exit {old['exit']} -> {new['state']} exit {new['exit']}"))
    before, after = Counter(map(tuple, old["diagnostics"])), Counter(map(tuple, new["diagnostics"]))
    for sign, found in (("+", after - before), ("-", before - after)):
        for (severity, rule, file, line, message), count in sorted(found.items()):
            rows.append(dict(target=target, mode=mode, sign=sign, severity=severity, rule=rule, file=file, line=line,
                             message=message, count=count))
    return rows


def load_allow(path):
    entries = json.loads(Path(path).read_text(encoding="utf-8"))
    entries = entries["differences"] if isinstance(entries, dict) else entries
    for entry in entries:
        entry.pop("count", None)
        entry.pop("allowed", None)
        entry.pop("reason", None)
        unknown = set(entry) - set(ALLOW_KEYS)
        if unknown:
            raise SystemExit(f"{path}: unknown allow keys {sorted(unknown)}")
    return entries


def allowed(row, allow):
    return [entry for entry in allow if all(row[ALLOW_KEYS[key]] == value for key, value in entry.items())]


def fingerprint(path):
    """None if the file disappeared since it was listed."""
    try:
        stat = path.stat()
    except OSError:
        return None
    return f"{stat.st_mtime_ns}:{stat.st_size}"


def corpus_jobs(corpus, root, excludes):
    jobs = []
    for folder, dirs, files in os.walk(corpus):
        dirs[:] = sorted(d for d in dirs if d != ".git")
        for name in sorted(files):
            path = Path(folder, name)
            rel = path.relative_to(corpus).as_posix()
            if name.endswith(".em") and not any(fnmatch.fnmatch(rel, glob) for glob in excludes):
                for mode, flags in MODES.items():
                    jobs.append(dict(target=rel, mode=mode, cwd=str(path.parent), source=str(path),
                                     fingerprint=fingerprint(path),
                                     args=[*flags, *(("--root", str(root)) if root else ()), name]))
    return jobs


def variants(row):
    found = set()
    for call in (row, *row.get("also", [])):
        args = [a for a in call["args"] if a not in DROP and a != "--deep"]
        if "-" not in args and not any(a.endswith(".em") for a in args):
            args.append("main.em")
        found.update((tuple(args), ("--deep", *args)))
    return sorted(found)


def fixture_jobs(fixtures, work):
    manifest = json.loads((fixtures / "manifest.json").read_text(encoding="utf-8"))
    jobs = []
    for row in manifest["fixtures"] if isinstance(manifest, dict) else manifest:
        path = fixtures / row["file"]
        sources = sorted(path.parent.glob("*.em")) if path.name == "main.em" else [path]
        texts = {("main.em" if path.name != "main.em" else s.name): s.read_text(encoding="utf-8") for s in sources}
        cwd = work / row["file"].split("/")[0].removesuffix(".em")
        cwd.mkdir(parents=True)
        for name, text in texts.items():
            (cwd / name).write_text(text, encoding="utf-8", newline="\n")
        digest = hashlib.sha1(json.dumps(sorted(texts.items())).encode()).hexdigest()
        for args in variants(row):
            job = dict(target=row["file"], mode=" ".join(args), cwd=str(cwd), fingerprint=digest, args=list(args))
            if "-" in args:
                job["stdin"] = texts["main.em"]
            jobs.append(job)
    return jobs


def export(folder):
    result = subprocess.run([sys.executable, "-B", str(ROOT / "tests" / "export_fixtures.py"), str(folder)], cwd=ROOT,
                            capture_output=True, encoding="utf-8", errors="replace")
    if result.returncode:
        raise SystemExit(f"fixture export failed:\n{result.stdout}{result.stderr[-3000:]}")
    print(result.stdout.strip().splitlines()[-1], file=sys.stderr)


def file_ref(path, kind="file"):
    """(label, path) for a saved em_lint.py: the label hashes its content, so the cache follows edits to it."""
    path = Path(path).resolve()
    if not path.is_file():
        raise SystemExit(f"no such file: {path}")
    return f"{kind}-{hashlib.sha1(path.read_bytes()).hexdigest()[:10]}", path


def cache_file(commit, identity):
    return OUT / f"{commit}-{hashlib.sha1(json.dumps(identity).encode()).hexdigest()[:12]}.json"


def read_cache(path):
    try:
        return json.loads(path.read_text(encoding="utf-8"))["entries"]
    except (OSError, ValueError, KeyError):
        return {}


def write_cache(path, commit, entries):
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_suffix(".tmp")
    with temp.open("w", encoding="utf-8") as file:
        file.write(json.dumps(dict(ref=commit, entries=entries), sort_keys=True) + "\n")
        file.flush()
        # Else a system crash can keep the rename and lose the data.
        os.fsync(file.fileno())
    temp.replace(path)


def key(job):
    return f"{job['target']}\t{job['mode']}"


def execute(jobs, versions, workers, timeout):
    """Run the two versions, (label, script, cache file) of the ref and the current one, on the jobs they have no
    cached result for; return {key: (old, new)}."""
    caches = [read_cache(path) for _, _, path in versions]
    results, unsaved, start, done = [{} for _ in versions], set(), time.time(), 0
    for (label, _, _), cache, found in zip(versions, caches, results):
        for job in jobs:
            entry = cache.get(key(job))
            if entry and entry["fingerprint"] == job["fingerprint"]:
                found[key(job)] = entry["result"]
        print(f"{len(jobs)} calls; {label}: {len(found)} cached, {len(jobs) - len(found)} to run", file=sys.stderr)
    stale = [(v, job) for job in jobs for v, found in enumerate(results) if key(job) not in found]
    # Only a corpus result can outlive a change to its includes: a fixture's fingerprint covers all its files.
    unsure = [(v, job) for job in jobs for v, found in enumerate(results) if key(job) in found and "source" in job]

    def save():
        for v in sorted(unsaved):
            try:
                write_cache(versions[v][2], versions[v][0], caches[v])
                unsaved.discard(v)
            except OSError as error:  # a scanner holding the file must not end a run of hours
                print(f"results not saved: {error}", file=sys.stderr, flush=True)

    def collect(tasks):
        nonlocal done
        for task in as_completed(tasks):
            v, job = tasks[task]
            result = results[v][key(job)] = task.result()
            # A timeout or crash may come from load or a killed process, so it is retried next time rather than cached.
            if result["state"] != "ok":
                caches[v].pop(key(job), None)
            else:
                caches[v][key(job)] = dict(fingerprint=job["fingerprint"], result=result)
            unsaved.add(v)
            done += 1
            if done % SAVE_EVERY == 0:
                save()
                print(f".. {done}/{len(started)} runs {time.time() - start:.0f}s", file=sys.stderr, flush=True)

    with ThreadPoolExecutor(workers) as pool:
        started = {pool.submit(lint, versions[v][1], job, timeout): (v, job) for v, job in stale}
        try:
            collect(started)
            again = {pool.submit(lint, versions[v][1], job, timeout): (v, job) for v, job in unsure
                     if compare(job["target"], job["mode"], *(found[key(job)] for found in results))}
            started.update(again)
            if again:
                print(f"{len(again)} cached results differ; rerunning them", file=sys.stderr, flush=True)
            collect(again)
        finally:
            for task in started:
                task.cancel()
            save()
    return {key(job): tuple(found[key(job)] for found in results) for job in jobs}


def slowest(jobs, results):
    """The files that got slowest: {"ratio": by current/ref time among those over SLOW_MS, "current": by the current
    time alone where the ref has none, as in caches from before times were kept}. A file counts with its worst mode."""
    found = {"ratio": {}, "current": {}}
    for job in jobs:
        old, new = results[key(job)]
        ms, before = new.get("ms"), old.get("ms")
        if not ms or before and ms <= SLOW_MS:
            continue
        kind, rank = ("ratio", ms / before) if before else ("current", ms)
        row = dict(target=job["target"], mode=job["mode"], lines=new.get("lines"), ms=ms, ref_ms=before)
        if rank > found[kind].get(job["target"], (0,))[0]:
            found[kind][job["target"]] = rank, row
    return {kind: [row for _, row in sorted(rows.values(), key=lambda item: (-item[0], item[1]["target"]))[:SLOWEST]]
            for kind, rows in found.items()}


def print_slowest(commit, slow):
    if slow["ratio"]:
        print(f"slowest against {commit}, files over {SLOW_MS / 1000:g} s:")
    for row in slow["ratio"]:
        print(f"  {row['ms'] / row['ref_ms']:5.2f}x  {row['ref_ms'] / 1000:6.1f} -> {row['ms'] / 1000:6.1f} s  "
              f"{row['lines']:>7} lines  {row['target']} [{row['mode']}]")
    if slow["current"]:
        print(f"slowest files without a time for {commit}:")
    for row in slow["current"]:
        print(f"  {row['ms'] / 1000:6.1f} s  {row['lines']:>7} lines  {row['target']} [{row['mode']}]")


def parse_args(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--ref", default="70c02bc", help="git ref to compare against (default: 70c02bc)")
    parser.add_argument("--ref-file", metavar="PATH", type=Path,
                        help="compare against this em_lint.py instead of a git ref (exclusive with --ref)")
    parser.add_argument("--corpus", metavar="DIR", type=Path, help="check every .em file under DIR")
    parser.add_argument("--root", metavar="DIR", type=Path, help="passed to em_lint.py --root (corpus mode)")
    parser.add_argument("--exclude", metavar="GLOB", action="append", default=[],
                        help="skip corpus paths matching GLOB, relative to --corpus with / separators (repeatable)")
    parser.add_argument("--fixtures", metavar="DIR", type=Path, help="use an existing fixture export")
    parser.add_argument("--jobs", type=int, default=int(os.environ.get("PINNED_WORKERS", 4)),
                        help="linter processes at once (default: PINNED_WORKERS from the environment, else 4)")
    parser.add_argument("--timeout", type=float, default=120, help="seconds per CLI call (default: 120)")
    parser.add_argument("--allow", metavar="FILE", type=Path, help="JSON list of expected differences")
    parser.add_argument("--json", metavar="OUT", type=Path, help="save the summary and differences")
    args = parser.parse_args(argv)
    if args.ref_file and any(a == "--ref" or a.startswith("--ref=") for a in (argv or sys.argv[1:])):
        parser.error("--ref and --ref-file are exclusive")
    if args.corpus and args.fixtures:
        parser.error("--corpus and --fixtures are exclusive")
    if not args.corpus and (args.root or args.exclude):
        parser.error("--root and --exclude need --corpus")
    if args.jobs < 1:
        parser.error("--jobs must be at least 1")
    return args


def main(argv=None):
    args = parse_args(argv)
    allow = load_allow(args.allow) if args.allow else []
    commit, ref = file_ref(args.ref_file) if args.ref_file else ref_script(args.ref, OUT)
    start = time.time()
    OUT.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=OUT) as tmp:
        # A copy: an edit to em_lint.py during the run must not end up in the results of this version.
        script = Path(tmp, "em_lint.py")
        script.write_bytes(file_ref(ROOT / "em_lint.py")[1].read_bytes())
        label = file_ref(script, "current")[0]
        if args.corpus:
            corpus = args.corpus.resolve()
            jobs = corpus_jobs(corpus, args.root and args.root.resolve(), args.exclude)
            identity = [str(corpus), str(args.root and args.root.resolve())]
        else:
            fixtures = args.fixtures
            if not fixtures:
                fixtures = Path(tmp, "fixtures")
                export(fixtures)
            jobs = fixture_jobs(fixtures, Path(tmp, "work"))
            identity = sorted({j["target"] for j in jobs})
        results = execute(jobs, [(commit, ref, cache_file(commit, identity)), (label, script, cache_file(label, identity))],
                          args.jobs, args.timeout)

    rows, failures, lost = [], [], Counter()
    for job in jobs:
        old, new = results[key(job)]
        rows += compare(job["target"], job["mode"], old, new)
        failures += [(version, job["target"], job["mode"], r) for version, r in ((commit, old), ("current", new))
                     if r["state"] not in ("ok", "vanished")]
        gone = [version for version, r in ((commit, old), ("current", new)) if r["state"] == "vanished"]
        lost.update(gone)
        if gone:
            where = "both versions" if len(gone) == 2 else f"{gone[0]} only, not compared"
            print(f"VANISHED {job['target']} [{job['mode']}] in {where}")
    unexpected, used = [], set()
    for row in rows:
        matched = allowed(row, allow)
        used.update(map(id, matched))
        row["allowed"] = bool(matched)
        if not matched:
            unexpected.append(row)
    for version, target, mode, r in failures:
        detail = r.get("detail", "").splitlines()[-1:]
        print(f"{r['state'].upper()} {version} {target} [{mode}] {' '.join(detail)}")
    for row in rows:
        mark = " (allowed)" if row["allowed"] else ""
        location = f"{row['file']}:{row['line']}" if row["file"] else ""
        count = f" x{row['count']}" if row["count"] > 1 else ""
        print(f"{row['sign']} {row['severity']} {row['rule']} {location} {row['message']}{count} "
              f"[{row['target']} | {row['mode']}]{mark}")
    for entry in allow:
        if id(entry) not in used:
            print(f"unused allow entry: {json.dumps(entry)}")
    slow = slowest(jobs, results)
    print_slowest(commit, slow)
    targets = len({j["target"] for j in jobs})
    states = Counter((version, r["state"]) for version, _, _, r in failures)
    summary = dict(ref=commit, targets=targets, calls=len(jobs), seconds=round(time.time() - start, 1),
                   differences=len(rows), unexpected=len(unexpected),
                   timeouts={v: states[v, "timeout"] for v in (commit, "current")},
                   crashes={v: states[v, "crash"] for v in (commit, "current")},
                   vanished={v: lost[v] for v in (commit, "current")})
    print(f"{commit} vs current: {targets} {'files' if args.corpus else 'fixtures'}, {len(jobs)} calls per version, "
          f"{summary['seconds']}s; {len(rows)} differences ({len(rows) - len(unexpected)} allowed); "
          f"timeouts {summary['timeouts'][commit]}/{summary['timeouts']['current']}, "
          f"crashes {summary['crashes'][commit]}/{summary['crashes']['current']}, "
          f"vanished {summary['vanished'][commit]}/{summary['vanished']['current']} (ref/current)")
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(dict(summary=summary, differences=rows, slowest=slow), indent=1) + "\n", encoding="utf-8")
    return 1 if unexpected else 0


if __name__ == "__main__":
    sys.exit(main())
