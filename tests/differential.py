"""Report diagnostics the working-tree em_lint.py adds or removes relative to a git ref (or, with --ref-file, a saved
copy of em_lint.py).

Fixture mode (default) exports the CLI fixtures and runs every manifest call in default and --deep. Corpus mode
(--corpus DIR) runs every .em file under DIR in both modes. Results of both versions are cached under
_scratch/differential, the current ones by the content hash of em_lint.py, and saved while running: a stopped run
continues where it was. They are reused while the source is unchanged: fixtures by content, corpus entries by mtime
and size, not their includes. So a cached corpus result is rerun before it counts as a difference, but one that shows
no difference is not: a difference that only appears with a since changed include is missed. Delete the current-*.json
file to rule that out. A corpus file that disappears during the run is reported as vanished and not compared.
The linters run in worker processes that stay alive, and --deep reuses the analysis of the default call on the same
file. Now and then a file is also linted in a process of its own; a different result ends the run. A version without
the functions this needs, or any version with --separate, gets a process per call.
The files that got slowest are listed at the end, from em_lint's own `ms` (wall time, so the load of that run
counts); that never affects the exit code.
Exit 1 on any difference not listed in --allow: a JSON list of {"fixture"|"path", "sign", "rule", "line", "message"}
objects (any subset; "severity", "file" and "mode" are also accepted, and a free-text "reason" is ignored), or a
previous --json output.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import contextlib
import copy
import ctypes
import fnmatch
import hashlib
import importlib.util
import io
import itertools
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import threading
import time

from bench import ref_script


ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "_scratch" / "differential"
MODES = {"default": (), "deep": ("--deep",)}
DROP = ("--json", "--quiet", "--diagnostics", "-E", "--expand")
SAVE_EVERY = 500  # runs
SLOW_MS = 2000  # below this a ratio is mostly noise
SLOWEST = 10
WORKER_FILES = 200  # files before a worker is replaced
WORKER_MB = 400  # memory it may still hold after a file
CONTROL_EVERY = 200  # files per version for each one that is checked in a process of its own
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
    return outcome(script, job, result.returncode, result.stdout, result.stderr)


def outcome(script, job, code, stdout, stderr):
    if vanished(script, job):
        return dict(state="vanished", exit=None, diagnostics=[])
    if code not in (0, 1, 2) or "Traceback (most recent call last)" in stderr:
        return dict(state="crash", exit=code, diagnostics=[], detail=stderr.strip()[-500:])
    try:
        report = json.loads(stdout)
    except ValueError:
        # Rejected arguments print usage instead of JSON; keep the error line.
        lines = (stderr or stdout).strip().splitlines()
        if code == 1 or not lines:  # findings come as JSON, so the linter was ended from outside
            return dict(state="crash", exit=code, diagnostics=[], detail="no JSON output")
        report = {"problems": lines[-1:]}
    diagnostics = [[d["severity"], d["rule"], d["file"], d["line"], d["message"]] for d in report.get("diagnostics", [])]
    diagnostics += [["problem", "", "", 0, problem] for problem in report.get("problems", [])]
    return dict(state="ok", exit=code, diagnostics=sorted(diagnostics), ms=report.get("ms"), lines=report.get("lines"))


class Unshared(BaseException):
    """A later call needs an analysis of its own. Not an Exception: em_lint.py reports some of those as problems."""


def remember(module):
    """Keep what build() and _deep_check() return, until the returned dict is cleared. Both modes run the same
    analysis and differ in severities only, so the second call on a file can use the first one's."""
    seen = {}

    def wrap(name, own_copy):
        inner = getattr(module, name)

        def call(*args, **kwargs):
            asked = args, {k: v for k, v in kwargs.items() if k != "deep"}
            if name not in seen:
                value = error = None
                try:
                    value = inner(*args, **kwargs)
                except Exception as raised:
                    error = raised
                seen[name] = asked, value, error
            elif seen[name][0] != asked:
                raise Unshared
            else:
                seen["shared"] = True
            _, value, error = seen[name]
            if error is not None:
                raise error
            return own_copy(value)
        setattr(module, name, call)

    wrap("build", lambda value: value)
    wrap("_deep_check", lambda value: tuple(map(copy.copy, value)))  # main() adds to the analysis it gets
    return seen


def shares(script):
    """Whether this em_lint.py has the functions a worker needs."""
    try:
        text = Path(script).read_text(encoding="utf-8")
    except OSError:
        return False
    return all(re.search(rf"^def {name}\(", text, re.M) for name in ("main", "build", "_deep_check"))


def held_mb():
    """Memory this process holds now; 0 where only the peak is known, which can include that of the parent."""
    if os.name == "nt":
        # PROCESS_MEMORY_COUNTERS: two 32-bit fields, then eight sizes. The seventh size is the committed memory.
        counters = (ctypes.c_size_t * (8 // ctypes.sizeof(ctypes.c_size_t) + 8))()
        kernel32 = ctypes.WinDLL("kernel32")
        kernel32.GetCurrentProcess.restype = ctypes.c_void_p
        if kernel32.K32GetProcessMemoryInfo(ctypes.c_void_p(kernel32.GetCurrentProcess()), ctypes.byref(counters),
                                            ctypes.sizeof(counters)):
            return counters[-2] / 2 ** 20
        return 0
    try:
        return int(Path("/proc/self/statm").read_text().split()[1]) * os.sysconf("SC_PAGE_SIZE") / 2 ** 20
    except (OSError, ValueError):
        return 0


def call_linter(module, args, stdin, encoding, errors):
    """What a process of its own would give for these arguments: exit code, stdout and stderr."""
    out = io.TextIOWrapper(io.BytesIO(), encoding, errors, newline="\n")
    err = io.TextIOWrapper(io.BytesIO(), encoding, "backslashreplace", newline="\n")
    streams = sys.stdin, sys.stdout, sys.stderr
    sys.stdin = io.TextIOWrapper(io.BytesIO(stdin.replace("\n", os.linesep).encode("utf-8")), "utf-8")
    sys.stdout, sys.stderr = out, err
    try:
        code = module.main(args)
    except SystemExit as stop:
        code = stop.code
    finally:
        sys.stdin, sys.stdout, sys.stderr = streams
    texts = []
    for stream in (out, err):
        stream.flush()
        texts.append(stream.buffer.getvalue().decode("utf-8", "replace"))
    return dict(exit=code or 0, stdout=texts[0], stderr=texts[1])


def serve(script):
    """A worker: one JSON line per file on stdin, answered by one line per call. Anything unexpected ends it, and the
    caller then runs that call in a process of its own."""
    requests, replies = sys.stdin.buffer, sys.stdout.buffer
    encoding, errors, home = sys.stdout.encoding, sys.stdout.errors, os.getcwd()
    spec = importlib.util.spec_from_file_location("em_lint", script)
    module = importlib.util.module_from_spec(spec)
    sys.modules["em_lint"], sys.argv = module, [script]
    spec.loader.exec_module(module)
    seen = remember(module)
    # As deep as in a process of its own, where main() is called from the top: serve(), call_linter() and call() extra.
    sys.setrecursionlimit(sys.getrecursionlimit() + 3)
    for line in requests:
        request = json.loads(line)
        os.chdir(request["cwd"])
        for args in request["calls"]:
            seen.pop("shared", None)
            try:
                reply = call_linter(module, args, request["stdin"], encoding, errors)
            except Unshared:
                seen.clear()
                reply = call_linter(module, args, request["stdin"], encoding, errors)
            reply.update(shared="shared" in seen, mb=held_mb())
            replies.write(json.dumps(reply).encode("ascii") + b"\n")
            replies.flush()
        seen.clear()
        os.chdir(home)  # Windows cannot delete the folder a process is in
    return 0


class Worker:
    def __init__(self, script):
        self.files = self.mb = 0
        self.process = subprocess.Popen([sys.executable, "-B", str(Path(__file__).resolve()), "--worker", str(script)],
                                        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)

    def ask(self, jobs, timeout):
        """Yield a reply for each job of one file. "timeout" or "lost" stands for the first one that got none, and
        ends the worker."""
        self.files += 1
        request = dict(cwd=jobs[0]["cwd"], stdin=jobs[0].get("stdin", ""),
                       calls=[["--json", *job["args"]] for job in jobs])
        try:
            self.process.stdin.write(json.dumps(request).encode("ascii") + b"\n")
            self.process.stdin.flush()
        except OSError:
            yield "lost"
            return
        for _ in jobs:
            late = threading.Event()

            def end():
                late.set()
                self.process.kill()

            timer = threading.Timer(timeout, end)
            timer.start()
            line = self.process.stdout.readline()
            timer.cancel()
            if late.is_set() or not line.endswith(b"\n"):
                yield "timeout" if late.is_set() else "lost"
                return
            reply = json.loads(line)
            self.mb = reply["mb"]
            yield reply

    def close(self):
        self.process.kill()
        self.process.wait()
        for stream in (self.process.stdin, self.process.stdout):
            with contextlib.suppress(OSError):
                stream.close()


class Workers:
    """The worker processes of one version. Threads share them, each file takes one."""

    def __init__(self, script, timeout):
        self.script, self.timeout, self.idle, self.count = script, timeout, [], itertools.count(1)

    def lint(self, jobs):
        """Results for the jobs of one file."""
        results = self.run(jobs)
        if next(self.count) % CONTROL_EVERY == 0 and not self.confirmed(jobs, results):
            # An edit between the two runs looks the same, so a leak has to show twice.
            results = self.run(jobs)
            if not self.confirmed(jobs, results):
                raise Leak(f"{jobs[0]['target']}: a worker and a process of its own disagree; use --separate")
        return results

    def confirmed(self, jobs, results):
        """Whether processes of their own give the same. A timeout, crash or vanished file proves nothing."""
        pairs = zip(results, [lint(self.script, job, self.timeout) for job in jobs])
        return all((a["exit"], a["diagnostics"]) == (b["exit"], b["diagnostics"])
                   for a, b in pairs if a["state"] == b["state"] == "ok")

    def run(self, jobs):
        results = []
        if jobs[0]["fingerprint"] is None:
            return [lint(self.script, job, self.timeout) for job in jobs]
        while len(results) < len(jobs):
            try:
                worker = self.idle.pop()
            except IndexError:
                worker = Worker(self.script)
            fit = False
            try:
                for reply in worker.ask(jobs[len(results):], self.timeout):
                    job = jobs[len(results)]
                    fit = isinstance(reply, dict)
                    if fit:
                        result = outcome(self.script, job, reply["exit"], reply["stdout"], reply["stderr"])
                        if reply["shared"] and results and "ms" in result:
                            result["ms"] = results[-1].get("ms")  # its own time leaves out the analysis
                    elif reply == "timeout":
                        result = dict(state="timeout", exit=None, diagnostics=[])
                    else:
                        result = lint(self.script, job, self.timeout)
                    results.append(result)
            finally:
                if fit and worker.files < WORKER_FILES and worker.mb < WORKER_MB:
                    self.idle.append(worker)
                else:
                    worker.close()
        return results

    def close(self):
        while self.idle:
            self.idle.pop().close()


class Leak(Exception):
    """A worker's result depends on the files before it."""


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


def sampled(jobs, samples):
    """(jobs, number of files left out) for --sample. The name alone decides, so every run and version gets the same
    files, and a new file never replaces another."""
    def kept(target):
        rank = int(hashlib.sha1(target.encode("utf-8", "surrogateescape")).hexdigest()[:8], 16) / 2 ** 32 * 100
        return all(rank < percent for percent, glob in samples if fnmatch.fnmatch(target, glob))

    chosen = {target: kept(target) for target in {job["target"] for job in jobs}}
    return [job for job in jobs if chosen[job["target"]]], sum(not keep for keep in chosen.values())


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


def execute(jobs, versions, workers, timeout, separate=False):
    """Run the two versions, (label, script, cache file) of the ref and the current one, on the jobs they have no
    cached result for; return {key: (old, new)}."""
    caches = [read_cache(path) for _, _, path in versions]
    results, unsaved, start, done, total = [{} for _ in versions], set(), time.time(), 0, 0
    pools = [None if separate or not shares(script) else Workers(script, timeout) for _, script, _ in versions]
    fresh = [[] for _ in versions]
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

    def run(v, group):
        if pools[v]:
            return pools[v].lint(group)
        return [lint(versions[v][1], job, timeout) for job in group]

    def submit(tasks):
        """Start the (version, job) tasks, those of one file and version together if a worker takes them."""
        nonlocal total
        groups = {}
        for v, job in tasks:
            plain = [a for a in job["args"] if a != "--deep"] if pools[v] else job["args"]
            groups.setdefault((v, job["target"], *plain), []).append(job)
        total += len(tasks)
        futures = {pool.submit(run, name[0], group): (name[0], group) for name, group in groups.items()}
        started.extend(futures)
        return futures

    def collect(tasks):
        nonlocal done
        for task in as_completed(tasks):
            v, group = tasks[task]
            try:
                got = task.result()
            except Leak as error:
                for name in fresh[v]:
                    caches[v].pop(name, None)
                unsaved.add(v)
                raise SystemExit(f"{error}. No result of this run was kept for {versions[v][0]}.") from None
            for job, result in zip(group, got):
                results[v][key(job)] = result
                # A timeout or crash may come from load or a killed process, so it is retried next time, not cached.
                if result["state"] != "ok":
                    caches[v].pop(key(job), None)
                else:
                    caches[v][key(job)] = dict(fingerprint=job["fingerprint"], result=result)
                    fresh[v].append(key(job))
                unsaved.add(v)
                done += 1
                if done % SAVE_EVERY == 0:
                    save()
                    print(f".. {done}/{total} runs {time.time() - start:.0f}s", file=sys.stderr, flush=True)

    started = []
    try:
        with ThreadPoolExecutor(workers) as pool:
            try:
                collect(submit(stale))
                again = [(v, job) for v, job in unsure
                         if compare(job["target"], job["mode"], *(found[key(job)] for found in results))]
                if again:
                    print(f"{len(again)} cached results differ; rerunning them", file=sys.stderr, flush=True)
                collect(submit(again))
            finally:
                for task in started:
                    task.cancel()
                save()
    finally:
        for workers_of_version in filter(None, pools):
            workers_of_version.close()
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
    parser.add_argument("--sample", metavar=("PERCENT", "GLOB"), nargs=2, action="append", default=[],
                        help="check only this share of the corpus paths matching GLOB, always the same files "
                             "(repeatable; all others are checked)")
    parser.add_argument("--fixtures", metavar="DIR", type=Path, help="use an existing fixture export")
    parser.add_argument("--jobs", type=int, default=int(os.environ.get("PINNED_WORKERS", 4)),
                        help="linter processes at once (default: PINNED_WORKERS from the environment, else 4)")
    parser.add_argument("--timeout", type=float, default=120, help="seconds per CLI call (default: 120)")
    parser.add_argument("--separate", action="store_true",
                        help="a new process for every CLI call, about twice the CPU time")
    parser.add_argument("--allow", metavar="FILE", type=Path, help="JSON list of expected differences")
    parser.add_argument("--json", metavar="OUT", type=Path, help="save the summary and differences")
    args = parser.parse_args(argv)
    if args.ref_file and any(a == "--ref" or a.startswith("--ref=") for a in (argv or sys.argv[1:])):
        parser.error("--ref and --ref-file are exclusive")
    if args.corpus and args.fixtures:
        parser.error("--corpus and --fixtures are exclusive")
    if not args.corpus and (args.root or args.exclude or args.sample):
        parser.error("--root, --exclude and --sample need --corpus")
    try:
        args.sample = [(float(percent), glob) for percent, glob in args.sample]
    except ValueError:
        parser.error("--sample needs a number and a pattern")
    if not all(0 < percent <= 100 for percent, _ in args.sample):
        parser.error("--sample must be above 0 and at most 100 percent")
    if args.jobs < 1:
        parser.error("--jobs must be at least 1")
    return args


def main(argv=None):
    args = parse_args(argv)
    allow = load_allow(args.allow) if args.allow else []
    commit, ref = file_ref(args.ref_file) if args.ref_file else ref_script(args.ref, OUT)
    start, left_out = time.time(), 0
    OUT.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=OUT) as tmp:
        # A copy: an edit to em_lint.py during the run must not end up in the results of this version.
        script = Path(tmp, "em_lint.py")
        script.write_bytes(file_ref(ROOT / "reference/em_lint.py")[1].read_bytes())
        label = file_ref(script, "current")[0]
        if args.corpus:
            corpus = args.corpus.resolve()
            jobs, left_out = sampled(corpus_jobs(corpus, args.root and args.root.resolve(), args.exclude), args.sample)
            identity = [str(corpus), str(args.root and args.root.resolve())]
        else:
            fixtures = args.fixtures
            if not fixtures:
                fixtures = Path(tmp, "fixtures")
                export(fixtures)
            jobs = fixture_jobs(fixtures, Path(tmp, "work"))
            identity = sorted({j["target"] for j in jobs})
        results = execute(jobs, [(commit, ref, cache_file(commit, identity)), (label, script, cache_file(label, identity))],
                          args.jobs, args.timeout, args.separate)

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
    summary = dict(ref=commit, targets=targets, left_out=left_out, calls=len(jobs), seconds=round(time.time() - start, 1),
                   differences=len(rows), unexpected=len(unexpected),
                   timeouts={v: states[v, "timeout"] for v in (commit, "current")},
                   crashes={v: states[v, "crash"] for v in (commit, "current")},
                   vanished={v: lost[v] for v in (commit, "current")})
    print(f"{commit} vs current: {targets} {'files' if args.corpus else 'fixtures'}, {len(jobs)} calls per version, "
          f"{summary['seconds']}s; {len(rows)} differences ({len(rows) - len(unexpected)} allowed); "
          f"timeouts {summary['timeouts'][commit]}/{summary['timeouts']['current']}, "
          f"crashes {summary['crashes'][commit]}/{summary['crashes']['current']}, "
          f"vanished {summary['vanished'][commit]}/{summary['vanished']['current']} (ref/current)")
    if left_out:
        shares_of = ", ".join(f"{percent:g}% of {glob}" for percent, glob in args.sample)
        print(f"sample ({shares_of}): {left_out} of {targets + left_out} files were left out")
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(dict(summary=summary, differences=rows, slowest=slow), indent=1) + "\n", encoding="utf-8")
    return 1 if unexpected else 0


if __name__ == "__main__":
    sys.exit(serve(sys.argv[2]) if sys.argv[1:2] == ["--worker"] else main())
