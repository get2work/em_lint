"""Fast checks for the dev scripts: bench.py, differential.py and compile_gate.py."""

import contextlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import bench
import compile_gate
import differential


HERE = Path(__file__).resolve().parent
STUB = '''import sys
text = open(sys.argv[1], encoding="utf-8").read()
if "CRASH" in text:
    raise RuntimeError("socket closed")
if "#include" in text:
    print('{"ok": false, "errors": ["include not found: part.em"]}')
    sys.exit(1)
if "FFI" in text:
    print('{"ok": false, "errors": ["dll requires FFI permission"]}')
    sys.exit(1)
if "REJECT" in text:
    print('{"ok": false, "errors": ["1:1: expected ;"]}')
    sys.exit(1)
print('{"ok": true, "errors": []}')
'''
# One error per BAD in the entry and in part.inc, which stands in for an include, and 1000 ms per SLOW.
LINTER = '''import json
from pathlib import Path
import sys
entry = Path(sys.argv[-1])
if not entry.is_file():
    print(json.dumps({"problems": [f"{entry}:1: entry does not exist"]}))
    sys.exit(2)
text = "".join(p.read_text(encoding="utf-8") for p in (entry, Path("part.inc")) if p.is_file())
found = [dict(severity="error", rule="stmt", file=entry.name, line=1, message="bad")] * text.count("BAD")
print(json.dumps({"diagnostics": found, "problems": [], "ms": 1000 * text.count("SLOW"), "lines": len(text)}))
sys.exit(bool(found))
'''
# A corpus run in folder argv[1] that dies without any cleanup, like a killed task, on its sixth linter call: by then the
# first four results are saved.
STOPPED = '''import os
from pathlib import Path
import sys
import threading
import differential
tmp, saved, calls = Path(sys.argv[1]), threading.Semaphore(0), []
differential.ROOT, differential.OUT, differential.SAVE_EVERY = tmp, tmp / "out", 2
lint, write_cache = differential.lint, differential.write_cache
def stop(*args):
    calls.append(args)
    if len(calls) == 6:
        for _ in range(4):
            assert saved.acquire(timeout=30)
        os._exit(7)
    return lint(*args)
def write(*args):
    write_cache(*args)
    saved.release()
differential.lint, differential.write_cache = stop, write
differential.main(["--ref-file", str(tmp / "ref.py"), "--corpus", str(tmp / "corpus"), "--jobs", "1"])
'''


def result(*diagnostics, state="ok", exit=None):
    return dict(state=state, exit=int(any(d[0] == "error" for d in diagnostics)) if exit is None else exit,
                diagnostics=sorted(map(list, diagnostics)))


class Arguments(unittest.TestCase):
    def test_bench_defaults(self):
        args = bench.parse_args(["a.em", "b.em"])
        self.assertEqual((args.ref, args.runs, args.root, args.json), ("70c02bc", 5, None, None))
        self.assertEqual(args.files, [Path("a.em"), Path("b.em")])
        args = bench.parse_args(["--ref", "HEAD~1", "--runs", "2", "--root", "src", "--json", "o.json", "a.em"])
        self.assertEqual((args.ref, args.runs, args.root, args.json), ("HEAD~1", 2, Path("src"), Path("o.json")))

    def test_bench_rejects(self):
        for argv in ([], ["--runs", "0", "a.em"]):
            with self.subTest(argv=argv), self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
                bench.parse_args(argv)

    def test_differential_modes(self):
        args = differential.parse_args([])
        self.assertEqual((args.ref, args.corpus, args.fixtures, args.allow), ("70c02bc", None, None, None))
        self.assertEqual(args.jobs, int(os.environ.get("PINNED_WORKERS", 4)))
        args = differential.parse_args(["--corpus", "c", "--root", "r", "--exclude", "a/*", "--exclude", "b/*",
                                        "--jobs", "3", "--timeout", "5"])
        self.assertEqual((args.corpus, args.root, args.exclude, args.jobs, args.timeout),
                         (Path("c"), Path("r"), ["a/*", "b/*"], 3, 5))
        for argv in (["--root", "r"], ["--exclude", "x"], ["--corpus", "c", "--fixtures", "f"], ["--jobs", "0"]):
            with self.subTest(argv=argv), self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
                differential.parse_args(argv)

    def test_fixture_variants(self):
        row = dict(args=["--json", "-"], also=[dict(args=["--json", "--deep", "-"]),
                                               dict(args=["--rules", "stmt", "--quiet"]), dict(args=["-E"])])
        self.assertEqual(differential.variants(row), [
            ("-",), ("--deep", "-"), ("--deep", "--rules", "stmt", "main.em"), ("--deep", "main.em"),
            ("--rules", "stmt", "main.em"), ("main.em",)])


class Diff(unittest.TestCase):
    old = result(("error", "stmt", "a.em", 3, "expected ; got ."), ("warning", "undeclared", "a.em", 4, "x"),
                 ("warning", "undeclared", "a.em", 4, "x"))

    def test_identical(self):
        self.assertEqual(differential.compare("a.em", "deep", self.old, result(*map(tuple, self.old["diagnostics"]))),
                         [])

    def test_added_removed_and_multiplicity(self):
        new = result(("warning", "undeclared", "a.em", 4, "x"), ("error", "member", "a.em", 5, "no method"))
        rows = differential.compare("a.em", "default", self.old, new)
        self.assertEqual([(r["sign"], r["rule"], r["line"], r["count"]) for r in rows],
                         [("+", "member", 5, 1), ("-", "stmt", 3, 1), ("-", "undeclared", 4, 1)])

    def test_state_and_exit(self):
        rows = differential.compare("a.em", "default", self.old, result(state="timeout", exit=None))
        self.assertEqual((rows[0]["sign"], rows[0]["rule"]), ("!", "state"))
        self.assertEqual([(r["sign"], r["rule"], r["count"]) for r in rows[1:]],
                         [("-", "stmt", 1), ("-", "undeclared", 2)])
        rows = differential.compare("a.em", "default", result(exit=0), result(exit=1))
        self.assertEqual([(r["sign"], r["rule"]) for r in rows], [("!", "exit")])

    def test_allow(self):
        with tempfile.TemporaryDirectory(dir=HERE) as tmp:
            path = Path(tmp, "allow.json")
            path.write_text(json.dumps([{"fixture": "a.em", "sign": "-", "rule": "stmt", "line": 3},
                                        {"path": "b.em", "sign": "+", "reason": "intended"}]), encoding="utf-8")
            allow = differential.load_allow(path)
            path.write_text(json.dumps([{"fixture": "a.em", "lines": 3}]), encoding="utf-8")
            with self.assertRaises(SystemExit):
                differential.load_allow(path)
        rows = differential.compare("a.em", "default", self.old, result())
        self.assertEqual([(r["rule"], bool(differential.allowed(r, allow))) for r in rows],
                         [("exit", False), ("stmt", True), ("undeclared", False)])
        rows = differential.compare("b.em", "deep", result(), self.old)
        self.assertEqual([(r["sign"], bool(differential.allowed(r, allow))) for r in rows],
                         [("!", False), ("+", True), ("+", True)])


class Cache(unittest.TestCase):
    def test_corpus_fingerprint_invalidates(self):
        with tempfile.TemporaryDirectory(dir=HERE) as tmp:
            corpus = Path(tmp)
            (corpus / "skip").mkdir()
            for name in ("a.em", "skip/b.em", "c.txt"):
                (corpus / name).write_text("void main() {}\n", encoding="utf-8")
            jobs = differential.corpus_jobs(corpus, None, ["skip/*"])
            self.assertEqual([(j["target"], j["mode"], j["args"]) for j in jobs],
                             [("a.em", "default", ["a.em"]), ("a.em", "deep", ["--deep", "a.em"])])
            cache_path = corpus / "cache.json"
            differential.write_cache(cache_path, "abc", {differential.key(j): dict(fingerprint=j["fingerprint"],
                                                                                   result=result()) for j in jobs})
            calls = []

            def lint(script, job, timeout):
                calls.append(Path(script).name)
                return result()

            versions = [("abc", Path("ref.py"), cache_path), ("now", Path("em_lint.py"), corpus / "now.json")]
            with patch.object(differential, "lint", lint), contextlib.redirect_stderr(io.StringIO()):
                differential.execute(jobs, versions, 2, 1)
                self.assertEqual(sorted(calls), ["em_lint.py"] * 2)
                os.utime(corpus / "a.em", ns=(1, 1))
                jobs = differential.corpus_jobs(corpus, None, ["skip/*"])
                calls.clear()
                differential.execute(jobs, versions, 2, 1)
                self.assertEqual(sorted(calls), ["em_lint.py"] * 2 + ["ref.py"] * 2)
                calls.clear()
                differential.execute(jobs, versions, 2, 1)
                self.assertEqual(calls, [])

    def test_failed_save_keeps_the_old_file(self):
        with tempfile.TemporaryDirectory(dir=HERE) as tmp:
            path = Path(tmp, "cache.json")
            differential.write_cache(path, "abc", {"a": 1})
            # The data must be on the disk before the rename.
            with patch.object(os, "fsync", side_effect=OSError), self.assertRaises(OSError):
                differential.write_cache(path, "abc", {"a": 2})
            self.assertEqual(differential.read_cache(path), {"a": 1})

    def test_corpus_end_to_end(self):
        with tempfile.TemporaryDirectory(dir=HERE) as tmp, patch.object(differential, "OUT", Path(tmp, "out")):
            corpus = Path(tmp, "corpus")
            corpus.mkdir()
            (corpus / "a.em").write_text("void main() {}\n", encoding="utf-8")
            out = io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
                code = differential.main(["--ref", "HEAD", "--corpus", str(corpus), "--jobs", "4",
                                          "--json", str(Path(tmp, "diff.json"))])
            summary = json.loads(Path(tmp, "diff.json").read_text(encoding="utf-8"))["summary"]
            self.assertEqual((code, summary["targets"], summary["calls"]), (int(bool(summary["unexpected"])), 1, 2))
            self.assertEqual(summary["crashes"], {summary["ref"]: 0, "current": 0})
            self.assertEqual(len(list(Path(tmp, "out").glob(summary["ref"] + "-*.json"))), 1)

    def test_ref_file(self):
        # --ref-file compares against a saved em_lint.py: the current one, so nothing differs; its label follows edits.
        with tempfile.TemporaryDirectory(dir=HERE) as tmp, patch.object(differential, "OUT", Path(tmp, "out")):
            corpus = Path(tmp, "corpus")
            corpus.mkdir()
            (corpus / "a.em").write_text("void main() {}\n", encoding="utf-8")
            saved = Path(tmp, "saved.py")
            saved.write_bytes((HERE.parent / "em_lint.py").read_bytes())
            with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
                code = differential.main(["--ref-file", str(saved), "--corpus", str(corpus), "--jobs", "4",
                                          "--json", str(Path(tmp, "diff.json"))])
            summary = json.loads(Path(tmp, "diff.json").read_text(encoding="utf-8"))["summary"]
            label = differential.file_ref(saved)[0]
            self.assertEqual((code, summary["ref"], summary["differences"], summary["calls"]), (0, label, 0, 2))
            saved.write_text("# edited\n", encoding="utf-8")
            self.assertNotEqual(differential.file_ref(saved)[0], label)
        for argv in (["--ref-file", "x.py", "--ref", "HEAD"], ["--ref=HEAD", "--ref-file", "x.py"]):
            with self.subTest(argv=argv), self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
                differential.parse_args(argv)
        with self.assertRaises(SystemExit):
            differential.file_ref(Path(HERE, "no_such_em_lint.py"))


class Corpus(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=HERE)
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        (self.tmp / "em_lint.py").write_text(LINTER, encoding="utf-8")
        (self.tmp / "ref.py").write_text(LINTER, encoding="utf-8")
        self.label = differential.file_ref(self.tmp / "ref.py")[0]
        self.corpus = self.tmp / "corpus"
        self.write("a.em", "gone/b.em", "c.em")
        for name, value in (("ROOT", self.tmp), ("OUT", self.tmp / "out")):
            patcher = patch.object(differential, name, value)
            patcher.start()
            self.addCleanup(patcher.stop)

    def write(self, *names, text=""):
        for name in names:
            (self.corpus / name).parent.mkdir(parents=True, exist_ok=True)
            (self.corpus / name).write_text(text, encoding="utf-8")

    def vanish(self):
        shutil.rmtree(self.corpus / "gone")
        (self.corpus / "c.em").unlink()

    def diff(self, *argv, listed=lambda: None):
        """(exit code, summary, stdout, targets the ref linted); `listed` runs between listing and linting. The targets
        the current version linted are in self.current."""
        execute, lint, linted, out = differential.execute, differential.lint, [], io.StringIO()
        self.current = []

        def execute_after(*args):
            listed()
            return execute(*args)

        def record(script, job, timeout):
            (linted if Path(script).name == "ref.py" else self.current).append(job["target"])
            return lint(script, job, timeout)

        with patch.object(differential, "execute", execute_after), patch.object(differential, "lint", record), \
                contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
            code = differential.main(["--ref-file", str(self.tmp / "ref.py"), "--corpus", str(self.corpus),
                                      "--jobs", "4", "--json", str(self.tmp / "diff.json"), *argv])
        summary = json.loads((self.tmp / "diff.json").read_text(encoding="utf-8"))["summary"]
        return code, summary, out.getvalue(), sorted(linted)

    def edit(self, old="\n", new="\n\n"):
        """Another current version, so none of its results are cached."""
        text = (self.tmp / "em_lint.py").read_text(encoding="utf-8")
        (self.tmp / "em_lint.py").write_text(text.replace(old, new), encoding="utf-8")

    def cached(self):
        path, = (self.tmp / "out").glob(self.label + "-*.json")
        return sorted({key.split("\t")[0] for key in differential.read_cache(path)})

    def test_vanished_after_listing(self):
        code, summary, text, _ = self.diff(listed=self.vanish)
        self.assertEqual((code, summary["differences"]), (0, 0))
        self.assertEqual(summary["vanished"], {self.label: 4, "current": 4})
        self.assertEqual((summary["crashes"], summary["timeouts"]), ({self.label: 0, "current": 0},) * 2)
        self.assertIn("VANISHED gone/b.em [deep] in both versions\n", text)
        self.assertIn("vanished 4/4 (ref/current)", text)
        self.assertEqual(self.cached(), ["a.em"])

    def test_vanished_while_listing(self):
        walk = os.walk

        def listing(top, *args, **kwargs):
            return [(str(top), [], ["a.em", "late.em"])] if top == self.corpus else walk(top, *args, **kwargs)

        with patch.object(os, "walk", listing):
            # The file coming back before its turn does not matter: without a fingerprint it cannot be cached.
            code, summary, _, _ = self.diff(listed=lambda: self.write("late.em"))
        self.assertEqual((code, summary["differences"], summary["vanished"]), (0, 0, {self.label: 2, "current": 2}))
        self.assertEqual(self.cached(), ["a.em"])

    def test_vanished_in_one_version(self):
        self.write("c.em", text="BAD")
        self.diff()
        self.edit()
        code, summary, text, linted = self.diff(listed=self.vanish)
        self.assertEqual((code, summary["differences"], linted), (0, 0, []))
        self.assertEqual(summary["vanished"], {self.label: 0, "current": 4})
        self.assertIn("VANISHED c.em [default] in current only, not compared\n", text)

    def test_missing_tool_is_not_vanished(self):
        (self.tmp / "em_lint.py").unlink()
        for listed in (lambda: None, self.vanish):
            with self.subTest(listed=listed), self.assertRaisesRegex(SystemExit, "em_lint.py"):
                self.diff(listed=listed)
        self.write("gone/b.em", "c.em")
        (self.tmp / "em_lint.py").write_text(LINTER, encoding="utf-8")
        with patch.object(sys, "executable", str(self.tmp / "no_python.exe")), \
                self.assertRaisesRegex(SystemExit, "no_python.exe"):
            self.diff(listed=self.vanish)

    def test_cache_survives_selection(self):
        self.assertEqual(self.diff()[3], ["a.em"] * 2 + ["c.em"] * 2 + ["gone/b.em"] * 2)
        self.write("new.em")
        self.assertEqual(self.diff()[3], ["new.em"] * 2)
        self.assertEqual(self.diff("--exclude", "gone/*")[3], [])
        self.vanish()
        self.assertEqual(self.diff()[3], [])
        self.assertEqual(self.cached(), ["a.em", "c.em", "gone/b.em", "new.em"])
        # --root changes how includes resolve, so it has its own cache.
        self.assertEqual(self.diff("--root", str(self.corpus))[3], ["a.em"] * 2 + ["new.em"] * 2)

    def test_cached_difference_is_confirmed(self):
        self.diff()
        self.write("gone/part.inc", text="BAD")
        self.edit()
        code, summary, _, linted = self.diff()
        self.assertEqual((code, summary["differences"], linted), (0, 0, ["gone/b.em"] * 2))
        self.assertEqual(self.diff()[3], [])
        # A real difference survives the rerun.
        self.edit('"BAD"', '"NONE"')
        code, summary, text, linted = self.diff()
        self.assertEqual((code, summary["differences"], linted), (1, 4, ["gone/b.em"] * 2))
        self.assertIn("- error stmt b.em:1 bad [gone/b.em | deep]", text)

    def test_current_results_are_reused(self):
        everything = ["a.em"] * 2 + ["c.em"] * 2 + ["gone/b.em"] * 2
        self.diff()
        self.assertEqual(sorted(self.current), everything)
        self.write("new.em")
        self.assertEqual((self.diff()[3], self.current), (["new.em"] * 2,) * 2)
        self.edit()
        self.assertEqual((self.diff()[3], sorted(self.current)), ([], everything + ["new.em"] * 2))
        # A new ref meets current results from before the include changed: they are rerun, not reported.
        self.write("gone/part.inc", text="BAD")
        (self.tmp / "ref.py").write_text(LINTER + "\n", encoding="utf-8")
        code, summary, _, linted = self.diff()
        self.assertEqual((code, summary["differences"], len(linted), self.current), (0, 0, 8, ["gone/b.em"] * 2))

    def test_edit_during_the_run(self):
        # The run keeps the version it started with, and the edited one gets none of its results.
        self.write("c.em", text="BAD")
        code, summary, _, _ = self.diff(listed=lambda: self.edit('"BAD"', '"NONE"'))
        self.assertEqual((code, summary["differences"], len(self.current)), (0, 0, 6))
        code, summary, _, _ = self.diff()
        # Two modes, each without the finding and with another exit code.
        self.assertEqual((code, summary["differences"], len(self.current)), (1, 4, 6))

    def test_stopped_run_resumes(self):
        self.write("c.em", text="BAD")
        stopped = subprocess.run([sys.executable, "-B", "-c", STOPPED, str(self.tmp)], cwd=HERE, capture_output=True,
                                 encoding="utf-8", timeout=60)
        self.assertEqual(stopped.returncode, 7, stopped.stderr)
        # What a crash in the middle of a save leaves.
        for path in list((self.tmp / "out").glob("*.json")):
            path.with_suffix(".tmp").write_text('{"ref": ', encoding="utf-8")
        code, summary, _, linted = self.diff()
        self.assertEqual((code, summary["differences"], summary["calls"]), (0, 0, 6))
        self.assertEqual((linted, sorted(self.current)), (["c.em"] * 2 + ["gone/b.em"] * 2,) * 2)

    def test_killed_linter_is_rerun(self):
        # A linter ended from outside exits with 1 and prints nothing, which is no result the versions agree on.
        self.write("c.em", text="BAD")
        self.edit('"BAD"', '"NONE"')
        run = subprocess.run

        def killed(command, **kwargs):
            return subprocess.CompletedProcess(command, 1, "", "") if command[-1] == "c.em" else run(command, **kwargs)

        with patch.object(subprocess, "run", killed):
            _, summary, _, _ = self.diff()
        self.assertEqual(summary["crashes"], {self.label: 2, "current": 2})
        self.assertEqual(self.cached(), ["a.em", "gone/b.em"])
        code, summary, _, linted = self.diff()
        self.assertEqual((code, summary["differences"], linted), (1, 4, ["c.em"] * 2))

    def test_failed_save_still_reports(self):
        with patch.object(differential, "write_cache", side_effect=OSError("disk full")):
            code, summary, _, _ = self.diff()
        self.assertEqual((code, summary["calls"], summary["differences"]), (0, 6, 0))

    def test_slowest_files(self):
        self.write("a.em", text="SLOW")
        self.write("c.em", text="SLOW " * 5)
        self.edit("1000 *", "3000 *")
        code, summary, text, _ = self.diff()
        self.assertEqual((code, summary["differences"]), (0, 0))
        self.assertIn(f"slowest against {self.label}, files over 2 s:\n"
                      "   3.00x     1.0 ->    3.0 s        4 lines  a.em [default]\n"
                      "   3.00x     5.0 ->   15.0 s       25 lines  c.em [default]\n", text)
        self.assertNotIn("without a time", text)
        # A cache from before times were kept stays valid.
        path, = (self.tmp / "out").glob(self.label + "-*.json")
        entries = differential.read_cache(path)
        for entry in entries.values():
            del entry["result"]["ms"], entry["result"]["lines"]
        differential.write_cache(path, self.label, entries)
        code, _, text, linted = self.diff()
        self.assertEqual((code, linted), (0, []))
        self.assertIn(f"slowest files without a time for {self.label}:\n    15.0 s       25 lines  c.em [default]\n"
                      "     3.0 s        4 lines  a.em [default]\n", text)
        self.assertNotIn("slowest against", text)

    def test_slowest_ranking(self):
        jobs, results = [], {}
        for target, mode, before, ms in (*((f"{k}.em", "default", 1000, 2001 + k) for k in range(12)),
                                         ("0.em", "deep", 1000, 9000), ("small.em", "deep", 1, 2000),
                                         ("new.em", "deep", None, 5), ("timeout.em", "deep", 5000, None)):
            jobs.append(dict(target=target, mode=mode))
            results[differential.key(jobs[-1])] = dict(ms=before), dict(ms=ms, lines=1)
        slow = differential.slowest(jobs, results)
        self.assertEqual([(row["target"], row["mode"]) for row in slow["ratio"]],
                         [("0.em", "deep")] + [(f"{k}.em", "default") for k in range(11, 2, -1)])
        self.assertEqual([row["target"] for row in slow["current"]], ["new.em"])


class CompileGate(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=HERE)
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        (self.tmp / "stub.py").write_text(STUB, encoding="utf-8")
        self.fixtures = self.tmp / "fixtures"
        self.fixtures.mkdir()

    def gate(self, entries):
        manifest = []
        for name, expect, files, extra in entries:
            for path, text in files.items():
                (self.fixtures / path).parent.mkdir(parents=True, exist_ok=True)
                (self.fixtures / path).write_text(text, encoding="utf-8")
            manifest.append(dict(file=name, expect=expect, **extra))
        (self.fixtures / "manifest.json").write_text(json.dumps({"notes": [], "fixtures": manifest}),
                                                     encoding="utf-8")
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = compile_gate.main([str(self.fixtures), "--validator", f'"{sys.executable}" "{self.tmp / "stub.py"}"',
                                      "--out", str(self.tmp / "out"), "--lock-file", str(self.tmp / "gate.lock")])
        report = json.loads((self.tmp / "out" / "results.json").read_text(encoding="utf-8"))
        return code, report, out.getvalue()

    def test_classification(self):
        code, report, text = self.gate([
            ("ok.em", "clean", {"ok.em": "void f() {}"}, {}),
            ("missed.em", "clean", {"missed.em": "REJECT"}, {}),
            ("caught.em", "broken", {"caught.em": "REJECT"}, {}),
            ("fp.em", "broken", {"fp.em": "void f() {}"}, {}),
            ("gated.em", "clean", {"gated.em": "CRASH"}, {"ffi": True, "compile_proof": ["x.em"]}),
            ("perm.em", "broken", {"perm.em": "FFI"}, {}),
            ("multi/main.em", "clean", {"multi/main.em": '#include "part.em"\n', "multi/part.em": "void g() {}\n"}, {}),
            ("missing/main.em", "problem", {"missing/main.em": '#include "gone.em"\n'}, {}),
            ("crash.em", "clean", {"crash.em": "CRASH"}, {}),
        ])
        status = {r["file"]: r["status"] for r in report["results"]}
        self.assertEqual(status, {
            "ok.em": "COMPILE_OK", "missed.em": "FALSE_NEGATIVE", "caught.em": "EXPECTED_REJECTION",
            "fp.em": "FALSE_POSITIVE", "gated.em": "FFI_PERMISSION", "perm.em": "FFI_PERMISSION",
            "crash.em": "INFRASTRUCTURE_FAILURE", "multi/main.em": "COMPILE_OK",
            "missing/main.em": "EXPECTED_PREPROCESSING_FAILURE"})
        self.assertEqual((report["eligible"], report["agree"], code), (5, 3, 1))
        self.assertIn("eligible agreement: 3/5 (60.0%)", text)
        self.assertTrue(next(r for r in report["results"] if r["file"] == "multi/main.em")["flattened"])
        flat = (self.tmp / "out" / "flat" / "multi__main.em").read_text(encoding="utf-8")
        self.assertIn("void g() {}", flat)
        self.assertIn("void main() {}", flat)
        # A multi-file fixture goes straight to the flattened copy: no unflattened compile first.
        self.assertFalse((self.tmp / "out" / "sources" / "multi").exists())
        self.assertFalse((self.tmp / "out" / "sources" / "gated.em").exists())
        # The whole validator output is kept, not its last line cut to 400 characters.
        self.assertEqual(next(r for r in report["results"] if r["file"] == "missed.em")["detail"],
                         '{"ok": false, "errors": ["1:1: expected ;"]}')

    def test_with_main(self):
        # Any defined main counts, whatever its return type; a prototype or a call does not.
        for text in ("void main() {}", "int64 main() {\n    return 0;\n}", "int32 main(int32 argc) { return 0; }"):
            with self.subTest(text=text):
                self.assertEqual(compile_gate.with_main(text), text)
        for text in ("void f() {}", "int64 main();", "void f() { s.main(); }", "void my_main() {}"):
            with self.subTest(text=text):
                self.assertEqual(compile_gate.with_main(text), text + "\nvoid main() {}\n")

    def test_ffi_fixture_detection(self):
        # The exporter's `ffi` flag: a `dll(` anywhere in a possibly multiline attribute list (two
        # test_multiline_attribute_list fixtures were compiled and came back `requires FFI permission`).
        import test_cli
        for text in ('[[dll("k.dll", "F")]] extern uint32 t();', '[[nodiscard,\n  dll("k.dll", "F")]] extern uint32 t();',
                     '[[dll("kernel32.dll",\n  "GetTickCount")]] extern uint32 t();',
                     '[[\n  nodiscard,\n  dll("kernel32.dll", "GetTickCount")\n]] extern uint32 t();'):
            with self.subTest(text=text):
                self.assertTrue(test_cli.uses_ffi(text))
        for text in ('[[nodiscard,\n  deprecated("x")]] extern uint32 t();', '[[deprecated(\n  "use dll(x)")]] void f();',
                     'void f() { dll(1); }', 'auto x = a[[0]]; void dll(int32 a) {}'):
            with self.subTest(text=text):
                self.assertFalse(test_cli.uses_ffi(text))

    def test_all_agree(self):
        code, report, _ = self.gate([("ok.em", "clean", {"ok.em": "void main() {}"}, {})])
        self.assertEqual((code, report["agreement"]), (0, 100.0))
        self.assertEqual((self.tmp / "out" / "sources" / "ok.em").read_text(encoding="utf-8"), "void main() {}")


if __name__ == "__main__":
    unittest.main()
