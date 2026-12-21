"""Refresh the README from the standalone CLI, or check it without writing."""

import argparse
import json
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
README = ROOT / "README.md"


def cli(*args):
    return subprocess.check_output(
        [sys.executable, "-I", "-S", "-B", "em_lint.py", *args], cwd=ROOT, encoding="utf-8", timeout=30,
    )


def rules_table():
    lines = ["| Rule | Default | `--deep` | Stdin / bundle | Description |", "| --- | --- | --- | --- | --- |"]
    for rule in json.loads(cli("--list-rules", "--json"))["rules"]:
        default = rule["default_severity"] if rule["default"] else "off"
        flat = "yes" if rule["stdin_bundle"] else "no"
        description = rule["description"].replace("|", r"\|")
        lines.append(f"| `{rule['name']}` | {default} | {rule['deep_severity']} | {flat} | {description} |")
    return "\n".join(lines)


def replace_section(text, name, body):
    start, end = f"<!-- generated: {name} -->", f"<!-- /generated: {name} -->"
    if text.count(start) != 1 or text.count(end) != 1 or text.index(start) > text.index(end):
        raise SystemExit(f"invalid README.md markers for {name}")
    return text[:text.index(start) + len(start)] + f"\n\n{body}\n\n" + text[text.index(end):]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if README.md is out of date")
    args = parser.parse_args()
    original = README.read_text(encoding="utf-8")
    updated = replace_section(original, "help", "```text\n" + cli("--help") + "```")
    updated = replace_section(updated, "rules", rules_table())
    if updated != original:
        if args.check:
            raise SystemExit("README.md is out of date; run python tests/sync_readme.py")
        README.write_text(updated, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
