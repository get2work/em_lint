"""em_lint.py starts the program: same arguments, exit codes and output."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import em_lint

PROGRAM = em_lint.find_program()
CASES = {"clean.em": ("int64 main() { return 0; }\n", 0), "broken.em": ("int64 main() { return 0; }}\n", 1),
         "lost.em": ('#include "nope.em"\nint64 main() { return 0; }\n', 2)}


class Starter(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=HERE)
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        shutil.copyfile(HERE.parent / "em_lint.py", self.work / "em_lint.py")
        for name, (source, _) in CASES.items():
            (self.work / name).write_text(source, encoding="utf-8")
        (self.work / "accent.em").write_text('string s = "caf\u00e9";\n', encoding="utf-8")

    def start(self, *args, program=PROGRAM, stdin=b"", **env):
        environment = {**os.environ, "EM_LINT_PROGRAM": str(program), **env}
        return subprocess.run([sys.executable, "-S", "-B", "em_lint.py", *args], cwd=self.work, input=stdin,
                              env=environment, capture_output=True, timeout=60)

    def call(self, script, stdin=b"", **env):
        """Run SCRIPT in a Python process of its own that has imported em_lint."""
        environment = {**os.environ, "EM_LINT_PROGRAM": str(PROGRAM), **env}
        return subprocess.run([sys.executable, "-B", "-c", "import contextlib, io, os, sys, em_lint\n" + script], cwd=self.work,
                              input=stdin, env=environment, capture_output=True, timeout=60)

    def test_same_as_the_program(self):
        self.assertIsNotNone(PROGRAM, "build the program first: cargo build --release in rust")
        for name, (source, code) in CASES.items():
            for args, stdin in (([name, "--quiet"], b""), (["--quiet", "-"], source.encode())):
                with self.subTest(args=args):
                    direct = subprocess.run([PROGRAM, *args], cwd=self.work, input=stdin, capture_output=True, timeout=60)
                    done = self.start(*args, stdin=stdin)
                    self.assertEqual(done.returncode, code)
                    self.assertEqual((done.returncode, done.stdout, done.stderr),
                                     (direct.returncode, direct.stdout, direct.stderr))
        self.assertTrue(self.start("--help").stdout.startswith(b"usage: em_lint.py "))

    def test_a_missing_program_is_incomplete(self):
        nowhere = self.work / "nowhere"
        done = self.start("clean.em", program=nowhere)
        self.assertEqual((done.returncode, done.stdout), (2, b""))
        self.assertIn(b"nowhere", done.stderr)
        self.assertNotIn(b"Traceback", done.stderr)
        report = json.loads(self.start("clean.em", "--json", program=nowhere).stdout)
        self.assertEqual((report["schema"], report["status"], report["complete"]), (1, "incomplete", False))
        self.assertIn("nowhere", report["problems"][0])

    def test_output_fits_the_encoding_of_python(self):
        (self.work / "caf\u00e9.em").write_text(CASES["broken.em"][0], encoding="utf-8")
        done = self.start("caf\u00e9.em", "--quiet", PYTHONUTF8="0", PYTHONIOENCODING="cp1252")
        self.assertEqual(done.returncode, 1)
        self.assertTrue(done.stdout.startswith(b"caf\xe9.em:"), done.stdout)

    def test_main_returns_to_its_caller(self):
        # Elsewhere than on Windows the command replaces its process; an importing caller must get control back.
        done = self.call("os.name = 'posix'\n"
                         "code = em_lint.main(['broken.em', '--quiet'])\n"
                         "print('back', code)\n")
        lines = done.stdout.decode().splitlines()
        self.assertEqual((done.returncode, lines[-1:]), (0, ["back 1"]), done)
        self.assertTrue(lines[0].startswith("broken.em:1: "), done)

    def test_main_writes_to_replaced_streams(self):
        done = self.call("out, err = io.StringIO(), io.StringIO()\n"
                         "with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):\n"
                         "    codes = [em_lint.main(['broken.em']), em_lint.main(['lost.em'])]\n"
                         "assert codes == [1, 2], codes\n"
                         "assert out.getvalue().startswith('broken.em:1: '), out.getvalue()\n"
                         "assert 'nope.em' in err.getvalue(), err.getvalue()\n"
                         "assert '\\r' not in out.getvalue() + err.getvalue()\n")
        self.assertEqual((done.returncode, done.stdout, done.stderr), (0, b"", b""))

    def test_main_copies_only_the_replaced_stream(self):
        done = self.call("out = io.StringIO()\n"
                         "with contextlib.redirect_stdout(out):\n"
                         "    code = em_lint.main(['lost.em', '--json'])\n"
                         "assert code == 2 and '\"incomplete\"' in out.getvalue(), out.getvalue()\n"
                         "print('before')\n"
                         "em_lint.main(['broken.em', '--quiet'])\n"
                         "print('after')\n")
        self.assertEqual((done.returncode, done.stderr), (0, b""))
        lines = done.stdout.decode().splitlines()
        self.assertEqual((lines[0], lines[-1]), ("before", "after"))
        self.assertTrue(lines[1].startswith("broken.em:1: "), lines)

    def test_main_expands_into_a_replaced_stream(self):
        done = self.call("text, raw = io.StringIO(), io.TextIOWrapper(io.BytesIO(), encoding='cp1252')\n"
                         "for stream in (text, raw):\n"
                         "    with contextlib.redirect_stdout(stream):\n"
                         "        assert em_lint.main(['-E', 'accent.em']) == 0\n"
                         "assert 'caf\u00e9' in text.getvalue(), text.getvalue()\n"
                         "assert raw.buffer.getvalue() == text.getvalue().encode('utf-8'), raw.buffer.getvalue()\n")
        self.assertEqual((done.returncode, done.stdout, done.stderr), (0, b"", b""))

    def test_main_reads_the_stdin_of_its_caller(self):
        done = self.call("sys.stdin.buffer.readline()\n"
                         "first = em_lint.main(['-', '--quiet'])\n"
                         "sys.stdin = io.StringIO('int64 main() { return 0; }\\n')\n"
                         "print(first, em_lint.main(['-', '--quiet']))\n", stdin=b"not Enma }\n" + CASES["clean.em"][0].encode())
        self.assertEqual((done.returncode, done.stdout.split(), done.stderr), (0, [b"0", b"0"], b""))

    def test_a_missing_program_reaches_replaced_streams(self):
        done = self.call("out, err = io.StringIO(), io.TextIOWrapper(io.BytesIO(), encoding='ascii')\n"
                         "with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):\n"
                         "    codes = [em_lint.main(['clean.em', '--json']), em_lint.main(['clean.em'])]\n"
                         "err.flush()\n"
                         "assert codes == [2, 2] and 'nowhere' in out.getvalue(), codes\n"
                         "assert b'nowher\\\\xe9' in err.buffer.getvalue(), err.buffer.getvalue()\n",
                         EM_LINT_PROGRAM=str(self.work / "nowhere" / "nowher\u00e9"))
        self.assertEqual((done.returncode, done.stdout, done.stderr), (0, b"", b""))


if __name__ == "__main__":
    unittest.main()
