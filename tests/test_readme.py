"""Check the generated CLI reference in the repository README."""

from pathlib import Path
import subprocess
import sys
import unittest


class Readme(unittest.TestCase):
    def test_generated_sections(self):
        subprocess.run(
            [sys.executable, "-B", "tests/sync_readme.py", "--check"],
            cwd=Path(__file__).resolve().parents[1], check=True, timeout=60,
        )
