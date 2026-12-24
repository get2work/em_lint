"""parity.py against small stand-ins for em_lint.py: every kind of difference has to be noticed."""

import contextlib
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest

import parity


HERE = Path(__file__).resolve().parent
LINTER = '''import json
from pathlib import Path
import sys
import time
LABELS = ("bad call", "odd name")
UNUSED = "nothing reads this"
def build(entry=None, deep=False):
    return Path(entry).read_text(encoding="utf-8"), dict(entry=entry)
def _deep_check(text, state, rules):
    if "HANG" in text:
        time.sleep(60)
    rows = []
    for line in range(1, text.count("BAD") + 1):
        rows.append(dict(rule="stmt", file=state["entry"], line=line, message=LABELS[0], severity="error"))
        rows.append(dict(rule="order", file=state["entry"], line=line, message=LABELS[1], severity="warning", hint="h"))
    return rows, dict(performed=True)
def note():
    print("a note", file=sys.stderr)
def summary(rows):
    return f"{len(rows)} finding(s) in 1 file(s), 1 lines (12 ms)"
def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if argv == ["--version"]:
        print("usage: " + Path(sys.argv[0]).name)
        return 0
    text, state = build(entry=argv[-1])
    if "NOTE" in text:
        note()
    rows, analysis = _deep_check(text, state, [])
    if "--json" in argv:
        report = dict(findings=rows[::2], files=1, ms=12.3, status="findings" if rows else "complete", diagnostics=rows)
        print(json.dumps(report, indent=2))
    else:
        for row in rows:
            print(f"{row['file']}:{row['line']}: {row['severity']} [low confidence]: {row['rule']}: {row['message']}")
            if "hint" in row:
                print(f"  hint: {row['hint']}")
        print(summary(rows))
    return int(bool(rows))
if __name__ == "__main__":
    sys.exit(main())
'''
RETURN = "    return rows, dict(performed=True)"
CHANGES = {
    "missing": (RETURN, "    del rows[1:2]\n" + RETURN, ("missing", "order"), ("missing", "order")),
    "extra": (RETURN, "    rows.append(dict(rows[0], rule='scope'))\n" + RETURN, ("extra", "scope"), ("extra", "scope")),
    "text": ('"bad call"', '"bad cell"', ("text", "stmt"), ("text", "stmt")),
    "line": (RETURN, "    rows[2]['line'] = 9\n" + RETURN, ("position", "stmt"), ("position", "stmt")),
    "file": (RETURN, "    rows[2]['file'] = 'b.em'\n" + RETURN, ("position", "stmt"), ("position", "stmt")),
    "severity": ('severity="error"', 'severity="warning"', ("fields", "stmt"), ("fields", "stmt")),
    "hint": ('hint="h"', 'hint="i"', ("fields", "order"), ("fields", "order")),
    "order": (RETURN, "    rows.reverse()\n" + RETURN, ("order", "stmt"), ("order", "stmt")),
    "exit": ("return int(bool(rows))", "return 0", ("exit", ""), ("exit", "")),
    "key": ("files=1", "files=2", ("json: files", ""), None),
    "format": ("indent=2", "indent=3", ("json: format", ""), None),
    "number": ("ms=12.3", "ms=12", ("json: format", ""), None),
    "not json": ("print(json.dumps(report, indent=2))", "print('{')", ("json: not JSON", ""), None),
    "stderr": ("    text, state = build", "    note()\n    text, state = build", ("stderr", ""), ("stderr", "")),
    "summary": ("1 file(s)", "2 file(s)", None, ("output", "")),
}


class Store(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=HERE)
        self.addCleanup(tmp.cleanup)
        self.store = Path(tmp.name)
        self.reference = self.write("em_lint.py", LINTER)

    def write(self, name, text):
        path = self.store / name
        path.parent.mkdir(exist_ok=True)
        path.write_text(text, encoding="utf-8", newline="\n")
        return path

    def cases(self, calls=(["--json", "a.em"], ["a.em"]), **texts):
        rows = []
        for name, text in texts.items():
            self.write(f"{name}/a.em", text)
            rows.append(dict(id=f"small/{name}", cwd=name, calls=list(calls), files=[f"{name}/a.em"], size=len(text)))
        self.write("cases.jsonl", "".join(json.dumps(row) + "\n" for row in rows))

    def run_parity(self, *args):
        out, saved = io.StringIO(), self.store / "out.json"
        saved.unlink(missing_ok=True)
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
            code = parity.main(["--store", str(self.store), "--jobs", "2", *map(str, args)])
        return code, out.getvalue(), json.loads(saved.read_text(encoding="utf-8")) if saved.is_file() else None

    def record(self, *args):
        code, text, _ = self.run_parity("--record", self.reference, *args)
        self.assertEqual(code, 0, text)
        return text

    def compare(self, source, *args):
        program = self.write("program.py", source)
        return self.run_parity("--program", program, "--json", self.store / "out.json", *args)

    def changed(self, old, new):
        self.assertEqual(LINTER.count(old), 1, old)
        return LINTER.replace(old, new)


class Compare(Store):
    def test_every_kind_is_noticed(self):
        self.cases(one="BAD BAD")
        self.record()
        code, text, report = self.compare(LINTER)
        self.assertEqual((code, report["counts"], report["groups"]), (0, {"identical": 2}, []), text)
        for name, (old, new, in_json, in_text) in CHANGES.items():
            with self.subTest(change=name):
                code, text, report = self.compare(self.changed(old, new))
                expected = {*filter(None, (in_json, in_text))}
                self.assertEqual({(g["kind"], g["rule"]) for g in report["groups"]}, expected, text)
                different = sum(kind is not None for kind in (in_json, in_text))
                self.assertEqual((code, report["counts"].get("different"), report["counts"].get("identical", 0)),
                                 (1, different, 2 - different))

    def test_run_time_and_own_name_do_not_count(self):
        self.cases(calls=(["--json", "a.em"], ["a.em"], ["--version"]), one="BAD")
        self.record()
        code, text, report = self.compare(LINTER.replace("ms=12.3", "ms=0.4").replace("(12 ms)", "(3 ms)"))
        self.assertEqual((code, report["counts"]), (0, {"identical": 3}), text)
        self.assertEqual(parity.normal("usage: em_lint.exe [x]\n", name="em_lint.exe"), "usage: em_lint.py [x]\n")
        self.assertEqual(parity.normal('a = "Dec  2 2026" "01:02:03";', clock=True), 'a = "<clock>" "<clock>";')
        self.assertEqual(parity.normal('a = "01:02:03";'), 'a = "01:02:03";')

    def test_crash_and_timeout_are_not_identical(self):
        self.cases(good="BAD", bad="BAD BAD")
        self.record()
        crash = '    if text.count("BAD") == 2:\n        '
        start = "    rows, analysis = _deep_check"
        for name, line, state, options in (
                ("traceback", "raise ValueError('boom')", "crash", ()), ("exit code", "sys.exit(101)", "crash", ()),
                ("panic", "print('thread main panicked at src/a.rs:1:2:', file=sys.stderr); sys.exit(2)", "crash", ()),
                ("hang", "time.sleep(60)", "timeout", ("--timeout", "2"))):
            with self.subTest(name):
                code, text, report = self.compare(self.changed(start, crash + line + "\n" + start), *options)
                self.assertEqual((code, report["counts"]), (1, {"identical": 2, state: 2}), text)
                group, = report["groups"]
                self.assertEqual((group["kind"], group["id"], group["calls"]), (state, "small/bad", 2))

    def test_missing_and_outdated_results(self):
        self.cases(one="BAD", two="BAD")
        self.record("--only", "small/one")
        code, text, report = self.compare(LINTER)
        self.assertEqual((code, report["counts"]), (1, {"identical": 2, "no stored result": 2}), text)
        self.record()
        self.assertEqual(self.compare(LINTER)[0], 0)
        self.write("two/a.em", "BAD BAD")
        code, text, report = self.compare(LINTER)
        self.assertEqual((code, report["counts"]), (1, {"identical": 2, "no stored result": 2}), text)
        self.assertEqual(self.compare(LINTER, "--only", "nothing")[0], 1)
        with self.assertRaises(SystemExit):
            self.run_parity("--program", self.store / "none.exe")

    def test_only_some_rules(self):
        self.cases(one="BAD")
        self.record()
        source = self.changed(RETURN, "    rows = [dict(r, message='x') for r in rows if r['rule'] == 'stmt']\n" + RETURN)
        for rules, code, groups in (("stmt", 1, {("text", "stmt")}), ("order", 1, {("missing", "order")}),
                                    ("scope", 0, set())):
            with self.subTest(rules):
                got, text, report = self.compare(source, "--rules", rules)
                self.assertEqual((got, {(g["kind"], g["rule"]) for g in report["groups"]}), (code, groups), text)
        source = LINTER.replace("return int(bool(rows))", "return 0").replace("findings=rows[::2], files=1, ", "")
        self.assertEqual(self.compare(source, "--rules", "stmt,order")[0], 0)
        self.assertEqual(self.compare(source)[0], 1)

    def test_selection_and_smallest_example(self):
        self.cases(calls=(["--json", "a.em"], ["--json", "--deep", "a.em"], ["a.em"]), big="BAD" + " " * 90, small="BAD", clean="")
        self.record()
        source = self.changed('"bad call"', '"worse"')
        code, text, report = self.compare(source)
        group, = report["groups"]
        self.assertEqual((code, group["id"], group["calls"], group["args"]), (1, "small/small", 6, ["a.em"]))
        self.assertIn("bad call", group["old"]["out"])
        self.assertIn("worse", group["new"]["out"])
        self.assertIn("-a.em:1: error [low confidence]: stmt: bad call", text)
        self.assertIn("+a.em:1: error [low confidence]: stmt: worse", text)
        counts = lambda *args: self.compare(source, *args)[2]["counts"]
        self.assertEqual(counts("--mode", "deep"), {"left out": 6, "different": 2, "identical": 1})
        self.assertEqual(counts("--calls", "text"), {"left out": 6, "different": 2, "identical": 1})
        self.assertEqual(counts("--only", "*/clean"), {"identical": 3})
        self.assertEqual(counts("--groups", "small"), {"different": 6, "identical": 3})
        with self.assertRaises(SystemExit):
            counts("--groups", "large")

    def test_other_line_ends_are_a_difference(self):
        windows = os.name == "nt"
        old = dict(state="ok", exit=0, out="a\nb\n", err="", crlf=windows, single=0 if windows else 2, wall=1, cpu=1)
        other = dict(old, crlf=not windows, single=2 if windows else 0)
        for args, before, after, wanted in (
            (["a.em"], old, old, "identical"),
            (["a.em"], old, other, "different"),
            (["a.em"], dict(old, crlf=None), old, "identical"),
            (["a.em"], dict(old, crlf=None), other, "different"),
            (["a.em"], dict(old, crlf=True), dict(old, crlf=True, single=1), "different"),
            (["-E", "a.em"], dict(old, crlf=True), dict(old, crlf=True, single=1), "identical"),
            (["-E", "a.em"], dict(old, crlf=None), other, "identical"),
        ):
            with self.subTest(args=args, before=before, after=after):
                outcome = parity.Outcome()
                outcome.add(dict(id="g/a", size=1, cwd="."), args, before, after, None)
                self.assertEqual(outcome.calls, {wanted: 1})
                self.assertEqual(list(outcome.groups), [("line ends", "")] if wanted == "different" else [])


class Record(Store):
    def recorded(self):
        return {entry["id"]: entry for entry in parity.read_lines(self.store / "results.jsonl")}

    def test_reference_timeout_is_not_compared(self):
        self.cases(calls=(["--json", "a.em"],), one="HANG", two="BAD")
        self.record("--timeout", "2")
        code, text, report = self.compare(LINTER)
        self.assertEqual((code, report["counts"]), (0, {"reference timeout": 1, "identical": 1}), text)

    @unittest.skipUnless(hasattr(sys, "monitoring"), "needs Python 3.12 to know which lines ran")
    def test_only_affected_results_are_recorded_again(self):
        self.cases(clean="", bad="BAD", noted="NOTE")
        self.assertIn("3 to run", self.record())
        self.assertIn("0 to run", self.record())
        for name, old, new, ran in (
                ("a function", '"a note"', '"another note"', {"small/noted"}),
                ("a value", '"odd name")', '"new name")', {"small/bad"}),
                ("unread value", "reads this", "reads that", set()),
                ("a comment", "def note", "# why\ndef note", set())):
            with self.subTest(name):
                before = self.recorded()
                text = self.reference.read_text(encoding="utf-8")
                self.assertEqual(text.count(old), 1)
                self.reference.write_text(text.replace(old, new), encoding="utf-8", newline="\n")
                text, after = self.record(), self.recorded()
                self.assertIn(f"{len(ran)} to run, {3 - len(ran)} not affected", text)
                self.assertEqual({name for name in after if after[name]["recorded"] != before[name]["recorded"]}, ran)
                self.assertEqual(len({entry["blob"] for entry in after.values()}), 1)
                self.assertEqual(self.compare(self.reference.read_text(encoding="utf-8"))[0], 0)

    def test_wrong_stored_result_is_found_by_the_control(self):
        self.cases(clean="", bad="BAD")
        self.record()
        entries = self.recorded()
        entries["small/bad"]["calls"][0][1] = 0
        self.write("results.jsonl", "".join(json.dumps(entry) + "\n" for entry in entries.values()))
        self.assertEqual(self.compare(LINTER)[0], 1)
        self.reference.write_text(self.changed("reads this", "reads that"), encoding="utf-8")
        if hasattr(sys, "monitoring"):
            with self.assertRaisesRegex(SystemExit, "small/bad"):
                self.record()
        self.record("--all")
        self.assertEqual(self.compare(LINTER)[0], 0)

    def test_stopped_run_continues(self):
        self.cases(one="BAD", two="", three="BAD BAD")
        self.record("--only", "small/one")
        with (self.store / "results.jsonl").open("a", encoding="utf-8") as file:
            file.write('{"id": "small/two", "calls": [')
        self.assertIn("2 to run", self.record())
        self.assertEqual(len((self.store / "results.jsonl").read_text(encoding="utf-8").splitlines()), 3)
        self.assertEqual(self.compare(LINTER)[0], 0)
        code, text, _ = self.run_parity("--record", self.reference, "--all", "--minutes", "0.0001")
        self.assertEqual(code, 3, text)

    def test_a_named_set_leaves_the_other_results_alone(self):
        self.cases(one="BAD")
        self.record()
        before = (self.store / "results.jsonl").read_bytes()
        for name in ("cases", "results"):
            self.write(f"{name}-next.jsonl", (self.store / f"{name}.jsonl").read_text(encoding="utf-8"))
        changed = self.changed('"bad call"', '"worse"')
        self.reference.write_text(changed, encoding="utf-8", newline="\n")
        self.record("--set", "next")
        self.assertEqual((self.store / "results.jsonl").read_bytes(), before)
        self.assertEqual((self.compare(LINTER)[0], self.compare(changed)[0]), (0, 1))
        self.assertEqual((self.compare(LINTER, "--set", "next")[0], self.compare(changed, "--set", "next")[0]), (1, 0))

    def test_changed_lines(self):
        old = self.write("old.py", "import re\nA = 1\nB = [A]\ndef f():\n    x = 2\n    return B\ndef g(y=A):\n    return y\n"
                                   "class C:\n    n = 1\n    def m(self):\n        return A\ndef h():\n    return C()\n"
                                   "TABLE = {}\ndef add(n):\n    TABLE[n] = 1\nadd(1)\nif __name__ == '__main__':\n    f()\n")
        text = old.read_text(encoding="utf-8")
        for before, after, lines in (
                ("A = 1", "A = 3", {2, 3, 6, 7, 8, 12}), ("x = 2", "x = 3", {4, 5, 6}), ("n = 1\n    def", "n = 2\n    def",
                                                                                      {9, 10, 11, 12, 14}),
                ("add(1)", "add(2)", None), ("TABLE[n] = 1", "TABLE[n] = 2", None), ("return y", "return y  # y", set())):
            with self.subTest(after):
                self.assertEqual(text.count(before), 1)
                new = self.write("new.py", text.replace(before, after))
                self.assertEqual(parity.changed_lines(old, new), lines)

    def test_coverage(self):
        self.cases(one="BAD", two="")
        self.record()
        code, text, _ = self.run_parity("--coverage", "--verbose")
        self.assertEqual(code, 0)
        self.assertRegex(text, r"\nstmt +1 +0 +1 +1  small 1  <-- few")
        if hasattr(sys, "monitoring"):
            self.assertRegex(text, r"\n  note: 1\n    \d+: print\(\"a note\"")
            self.reference.write_text("ADDED = 1\n" + self.changed("(12 ms)", "(13 ms)"), encoding="utf-8", newline="\n")
            self.cases(one="BAD", two="", three="NOTE")
            self.record()
            self.reference.write_text("MORE = 1\n" + self.reference.read_text(encoding="utf-8").replace("a note", "b note"),
                                      encoding="utf-8", newline="\n")
            self.assertIn("1 to run", self.record())
            code, text, _ = self.run_parity("--coverage")
            self.assertRegex(text, r"\nreference \w+: 3 of 27 [^\n]+never ran\n  main: 2\n  _deep_check: 1\n\Z")


if __name__ == "__main__":
    unittest.main()
