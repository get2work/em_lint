"""Run the CLI suite and export EnmaScript fixtures for compiler validation."""

import argparse
import ast
from collections import Counter
import os
from pathlib import Path
import re
import sys
import unittest


ROOT = Path(__file__).resolve().parents[1]
FFI_NOTE = ("An ffi fixture uses a [[...dll(...)...]] attribute and cannot be compiled without host FFI permission; "
            "the fixtures in its compile_proof are control variants from the same test that compile or are rejected "
            "without it.")


def readme(fixtures):
    text = (ROOT / "README.md").read_text(encoding="utf-8")
    examples = re.findall(r"```cpp\n(.*?)```", text, re.S)
    for name, old, new, rule in (
        ("labels", '"Settings / Paramètres" }\n', '"Settings / Paramètres" },\n', "separator"),
        ("push_back", "v.push_back()", "v.push_back(1)", "api-arity"),
    ):
        broken, = [example for example in examples if old in example]
        fixtures.add("readme_" + name, broken, rules=(rule,))
        fixtures.add("readme_" + name, broken.replace(old, new))


def self_tests(fixtures):
    tree = ast.parse((ROOT / "reference/em_lint.py").read_text(encoding="utf-8"))
    function = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "_self_test")
    tables = {n.targets[0].id: n.value for n in function.body if isinstance(n, ast.Assign)}
    deep = next(n.value for n in tree.body if isinstance(n, ast.Assign)
                and getattr(n.targets[0], "id", None) == "_DEEP_RULE_DESCRIPTIONS")
    for table in ("tests", "deep_tests"):
        for case in tables[table].elts:
            name, source, rules, expected = case.elts
            args = ["--deep"] if table == "deep_tests" else []
            # tuple(_DEEP_RULE_DESCRIPTIONS) selects all semantic rules.
            selected = ast.literal_eval(deep if isinstance(rules, ast.Call) else rules)
            args.extend(("--rules", ",".join(selected)))
            finding = ast.literal_eval(expected)
            fixtures.add("self_test_" + ast.literal_eval(name).replace(" ", "_"),
                         ast.literal_eval(source), args, (finding[0],) if finding else ())


def compile_proofs(fixtures):
    for entry in fixtures.entries.values():
        if entry["ffi"]:
            entry["compile_proof"] = [other["file"] for other in fixtures.entries.values()
                                      if other["test"] == entry["test"] and not other["ffi"]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out_dir", metavar="OUT_DIR", type=Path)
    args = parser.parse_args()
    os.environ["EM_LINT_FIXTURE_DIR"] = str(args.out_dir)
    sys.dont_write_bytecode = True
    suite = unittest.defaultTestLoader.discover(str(ROOT / "tests"))
    if not unittest.TextTestRunner().run(suite).wasSuccessful():
        raise SystemExit(1)

    from test_cli import FIXTURES
    readme(FIXTURES)
    self_tests(FIXTURES)
    compile_proofs(FIXTURES)
    FIXTURES.write_manifest([FFI_NOTE])
    counts = Counter(entry["expect"] for entry in FIXTURES.entries.values())
    print(f"{len(FIXTURES.entries)} fixtures: {counts['clean']} clean, "
          f"{counts['broken']} broken, {counts['problem']} problem")


if __name__ == "__main__":
    main()
