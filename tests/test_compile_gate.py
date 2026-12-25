"""Checks how compile_gate.py classifies each result and that it stops when the validator gives no verdict."""

import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

import compile_gate


HERE = Path(__file__).resolve().parent
# Logs each file it gets, then acts on the text of the fixture.
VALIDATOR = """import pathlib, socket, sys, time
path = pathlib.Path(sys.argv[1])
with open(pathlib.Path(__file__).with_name("sent.txt"), "a") as log:
    log.write(path.name + "\\n")
text = path.read_text(encoding="utf-8")
if "HANG" in text:
    time.sleep(60)
if "REFUSED" in text:
    raise ConnectionRefusedError(10061, "refused")
if "RESET" in text:
    print("FAIL")
    sys.exit(1)
if "SILENT" in text:
    sys.exit(1)
if "UNKNOWN" in text:
    print('{"code": -32000, "message": "server error"}')
    sys.exit(1)
if "REJECT" in text:
    print('{"ok": false, "errors": ["[compile] expected ;"]}')
    sys.exit(1)
"""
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


class Classify(unittest.TestCase):
    def test_missing_file_is_not_the_expected_rejection(self):
        for reason in ("module not found: timing", "include not found: part.em"):
            text = '{"ok": false, "errors": ["[compile] %s (chatbot_compile:1:1)"]}' % reason
            with self.subTest(reason=reason):
                self.assertEqual(compile_gate.classify("broken", "rejected", text), "UNSUPPORTED")
                # A fixture about the missing file is exported as `problem`.
                self.assertEqual(compile_gate.classify("problem", "rejected", text), "EXPECTED_PREPROCESSING_FAILURE")
                self.assertEqual(compile_gate.classify("clean", "rejected", text), "FALSE_NEGATIVE")

    def test_other_outcomes(self):
        error = '{"ok": false, "errors": ["[compile] undefined symbol \'module\' (chatbot_compile:1:1)"]}'
        for expect, outcome, text, status in (
                ("broken", "rejected", error, "EXPECTED_REJECTION"), ("broken", "compiled", "", "FALSE_POSITIVE"),
                ("clean", "compiled", "", "COMPILE_OK"), ("clean", "rejected", error, "FALSE_NEGATIVE"),
                ("broken", "infrastructure", "module not found", "INFRASTRUCTURE_FAILURE"),
                ("broken", "rejected", "dll requires FFI permission", "FFI_PERMISSION")):
            with self.subTest(expect=expect, outcome=outcome, text=text):
                self.assertEqual(compile_gate.classify(expect, outcome, text), status)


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

    def test_all_agree(self):
        code, report, _ = self.gate([("ok.em", "clean", {"ok.em": "void main() {}"}, {})])
        self.assertEqual((code, report["agreement"]), (0, 100.0))
        self.assertEqual((self.tmp / "out" / "sources" / "ok.em").read_text(encoding="utf-8"), "void main() {}")


class Stop(unittest.TestCase):
    def gate(self, texts, *options):
        tmp = tempfile.TemporaryDirectory(dir=HERE)
        self.addCleanup(tmp.cleanup)
        tmp = Path(tmp.name)
        (tmp / "validator.py").write_text(VALIDATOR, encoding="utf-8")
        for name, text in texts.items():
            (tmp / name).write_text(text, encoding="utf-8")
        manifest = [dict(file=name, expect="broken" if text == "REJECT" else "clean") for name, text in texts.items()]
        (tmp / "manifest.json").write_text(json.dumps({"fixtures": manifest}), encoding="utf-8")
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = compile_gate.main([str(tmp), "--validator", f'"{sys.executable}" "{tmp / "validator.py"}"',
                                      "--out", str(tmp / "out"), *options])
        report = json.loads((tmp / "out/results.json").read_text(encoding="utf-8"))
        log = [json.loads(line) for line in (tmp / "out/results.jsonl").read_text(encoding="utf-8").splitlines()]
        return code, report, log, out.getvalue(), (tmp / "sent.txt").read_text().split()

    def test_no_verdict_stops_the_run(self):
        for text, detail, options in (("HANG", "timed out after 3.0s", ("--timeout", "3")),
                                      ("REFUSED", "ConnectionRefusedError", ()), ("RESET", "FAIL", ()),
                                      ("SILENT", "empty reply, exit code 1", ()), ("UNKNOWN", "server error", ())):
            with self.subTest(text=text):
                code, report, log, out, sent = self.gate(
                    {"a.em": "", "b.em": "REJECT", "bad.em": text, "c.em": "", "d.em": ""}, *options)
                self.assertEqual(sent, ["a.em", "b.em", "bad.em"])
                self.assertEqual([r["status"] for r in report["results"]],
                                 ["COMPILE_OK", "EXPECTED_REJECTION", "INFRASTRUCTURE_FAILURE"])
                self.assertIn(detail, report["results"][-1]["detail"])
                self.assertEqual((code, report["complete"], report["stopped_at"], report["not_run"]), (1, False, "bad.em", 2))
                self.assertIn("INCOMPLETE: stopped at bad.em, 2 of 5 fixtures not run", out)
                self.assertIn("3/5 compiling bad.em\n", out)
                # Each file is on disk before the validator gets it, and each result right after.
                self.assertEqual([(e["file"], "compiling" in e) for e in log],
                                 [(name, start) for name in sent for start in (True, False)])

    def test_complete_run(self):
        code, report, _, out, sent = self.gate({"a.em": "", "b.em": "REJECT"})
        self.assertEqual((code, report["complete"], report["stopped_at"], report["not_run"]), (0, True, None, 0))
        self.assertEqual(sent, ["a.em", "b.em"])
        self.assertNotIn("INCOMPLETE", out)

    def test_default_timeout(self):
        self.assertEqual(compile_gate.parse_args(["fixtures", "--validator", "v"]).timeout, 30)


if __name__ == "__main__":
    unittest.main()
