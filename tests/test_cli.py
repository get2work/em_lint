"""Black-box tests for a standalone copy of em_lint.py."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
MODES = ((), ("--deep",))


class StandaloneCLI(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=HERE)
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        shutil.copyfile(HERE.parent / "em_lint.py", self.work / "em_lint.py")

    def cli(self, *args, stdin="", code=0):
        result = subprocess.run(
            [sys.executable, "-I", "-S", "-B", "em_lint.py", *args],
            cwd=self.work, input=stdin, encoding="utf-8", capture_output=True, timeout=30,
        )
        self.assertEqual(result.returncode, code, f"{args}\n{result.stdout}\n{result.stderr}")
        return result

    def lint(self, *args, source=None, error=None, warning=None, problem=None):
        if source is not None:
            args += ("-",)
        code = 2 if problem else 1 if error else 0
        result = self.cli("--json", *args, stdin=source or "", code=code)
        self.assertEqual(result.stderr, "")
        report = json.loads(result.stdout)
        self.assertEqual(report["schema"], 1)
        self.assertIsInstance(report["diagnostics"], list)
        self.assertEqual(report["status"], ("complete", "findings", "incomplete")[code])
        self.assertIs(report["complete"], code != 2)
        self.assertEqual([f["rule"] for f in report["findings"]], [error] if error else [], report)
        for messages, expected in ((report["problems"], problem), (report["warnings"], warning)):
            if expected:
                self.assertEqual(len(messages), 1, messages)
                self.assertIn(expected, messages[0])
            else:
                self.assertEqual(messages, [])
        return report

    def check_pair(self, broken, repaired, rule, line):
        for mode in MODES:
            with self.subTest(mode=mode):
                report = self.lint(*mode, source=broken, error=rule)
                finding = report["findings"][0]
                self.assertEqual((finding["file"], finding["line"]), ("<stdin>", line))
                self.assertTrue(finding["message"])
                self.lint(*mode, source=repaired)

    def test_deep_instantiates_the_called_template(self):
        source = ('template<typename T> int32 number(T v) { return v; }\n'
                  'void demo() { auto n = number("text"); }\n')
        auto = self.lint(source=source, warning="template:")
        self.assertEqual(auto["analysis"]["mode"], "auto")
        self.assertIs(auto["analysis"]["performed"], True)
        warning, = auto["diagnostics"]
        self.assertEqual((warning["rule"], warning["severity"]), ("template", "warning"))
        for mode in (("--deep",), ("--rules", "template")):
            report = self.lint(*mode, source=source, error="template")
            self.assertEqual(report["analysis"]["mode"], "deep")
            error, = report["diagnostics"]
            self.assertEqual(error, dict(report["findings"][0], severity="error", confidence="medium"))
        fixed = self.lint("--deep", source=source.replace('"text"', '42'))
        analysis = fixed["analysis"]
        self.assertIs(analysis["performed"], True)
        for key in ("inferred", "instantiated", "resolved"):
            self.assertGreater(analysis[key], 0)
        self.assertEqual(analysis["unresolved"], 0)

    def test_auto_keeps_blocking_error_when_semantic_rule_overlaps(self):
        source = "void need(int32 n) {}\nvoid demo() { need(); }\n"
        self.lint("--skip", "arity", source=source, warning="overload:")
        report = self.lint(source=source, error="arity")
        self.assertIs(report["analysis"]["performed"], True)
        self.assertEqual(report["diagnostics"][0]["severity"], "error")

    def test_define_selects_branch_without_enabling_deep(self):
        source = "#if DEBUG\nvoid demo() { chart_hook(); }\n#else\nvoid demo() {}\n#endif\n"
        self.lint(source=source)
        report = self.lint("-DDEBUG=1", source=source, warning="chart_hook")
        self.assertEqual(report["analysis"]["mode"], "auto")
        self.lint("--deep", "-DDEBUG=1", source=source, error="undeclared")

    def test_active_macro_and_mapped_line(self):
        source = '''#define BROKEN 1
#if BROKEN
#define VALUES 1 2
#else
#define VALUES 1, 2
#endif
#line 41 "table.em"
const int32 numbers[] = { VALUES };
'''
        for mode in MODES:
            with self.subTest(mode=mode):
                report = self.lint(*mode, source=source, error="separator")
                finding = report["findings"][0]
                self.assertEqual((finding["file"], finding["line"]), ("table.em", 41))
                self.lint(*mode, source=source.replace("BROKEN 1", "BROKEN 0"))

    def test_missing_then_guarded_include(self):
        entry = '#include "part.em"\n#include "part.em"\nvoid main() { println(answer()); }\n'
        (self.work / "main.em").write_text(entry, encoding="utf-8")
        for mode in MODES:
            with self.subTest(mode=mode, missing=True):
                self.lint(*mode, "main.em", problem="part.em")

        body = "int32 answer() { return 42; }\n"
        part = self.work / "part.em"
        part.write_text(body, encoding="utf-8")
        self.assertEqual(self.cli("-E", "main.em").stdout.count("int32 answer("), 2)
        for guarded in ("#pragma once\n" + body, "#ifndef PART_EM\n#define PART_EM\n" + body + "#endif\n"):
            part.write_text(guarded, encoding="utf-8")
            self.assertEqual(self.cli("-E", "main.em").stdout.count("int32 answer("), 1)
            for mode in MODES:
                with self.subTest(mode=mode, guard=guarded.splitlines()[0]):
                    self.assertEqual(self.lint(*mode, "main.em")["files"], 2)

    def test_statement_and_literal_lookalikes(self):
        source = '''void demo() {
    int32 n = 42
    println(n);
    println("café: missing(,) { ]"); // missing(,);
}
'''
        self.check_pair(source, source.replace("42", "42;"), "stmt", 3)

    def test_empty_pack_but_required_fixed_parameter(self):
        source = ("template<typename... Ts> void group(int32 key, Ts... items) {}\n"
                  "void demo() { group(); group(1, 2); }\n")
        self.check_pair(source, source.replace("group();", "group(1);"), "arity", 2)
        for mode in MODES:
            with self.subTest(mode=mode):
                self.lint(*mode, source=source.replace("int32 key, ", ""))

    def test_empty_variadic_macro_is_not_an_empty_argument(self):
        source = ("#define ROW(...) std::make_tuple(__VA_ARGS__)\n"
                  "void demo() { auto a = ROW(); auto b = ROW(1,,3); }\n")
        self.check_pair(source, source.replace("1,,3", "1,2,3"), "separator", 2)

    def test_lambda_parameter_scope(self):
        source = '''void demo() {
    int32 bias = 2;
    auto inc = [bias](int32 value) { return value + bias; };
    int32 next = value;
}
'''
        self.check_pair(source, source.replace("next = value", "next = inc(3)"), "scope", 4)

    def test_known_member_arity(self):
        source = "void put(std::vector<int32>& out) { out.push_back(); }\n"
        self.check_pair(source, source.replace("push_back()", "push_back(1)"), "api-arity", 1)
        other = "struct Buffer { void push_back() {} };\nvoid put(Buffer& out) { out.push_back(); }\n"
        for mode in MODES:
            with self.subTest(mode=mode):
                self.lint(*mode, source=other)

    def test_unknown_name_is_advisory_unless_selected(self):
        source = "void demo() { chart_hook(); }\n"
        self.lint(source=source, warning="chart_hook")
        mixed = "void demo() { chart_hook(); println(); }\n"
        self.lint(source=mixed, warning="chart_hook", error="api-arity")
        for mode in (("--deep",), ("--rules", "undeclared")):
            with self.subTest(mode=mode):
                self.lint(*mode, source=source, error="undeclared")
                self.lint(*mode, source="import tools;\n" + source, warning="chart_hook")
        for mode in MODES:
            self.lint(*mode, "--allow", "chart_hook", source=source)
        result = self.cli("--quiet", "-", stdin=source)
        self.assertEqual(result.stdout, "")
        self.assertIn("warning:", result.stderr)
        self.assertIn("chart_hook", result.stderr)

    def test_undeclared_import_scope_on_one_line(self):
        for mode in (("--deep",), ("--rules", "undeclared")):
            for call, warning in (("chart_hook()", "chart_hook"), ("obj.chart_hook()", None)):
                with self.subTest(mode=mode, call=call):
                    source = "void demo(){ chart_hook(); {using namespace tools; " + call + ";} }\n"
                    report = self.lint(*mode, source=source, error="undeclared", warning=warning)
                    self.assertIn("chart_hook", report["findings"][0]["message"])

    def test_text_diagnostics_and_legacy_options(self):
        source = "void demo() { chart_hook(); }\n"
        result = self.cli("--diagnostics", "--quiet", "-", stdin=source)
        self.assertIn("warning [low confidence]: undeclared:", result.stderr)
        for mode in ("--deep", "--d"):
            result = self.cli(mode, "--quiet", "-", stdin=source, code=1)
            self.assertIn("error [medium confidence]: undeclared:", result.stdout)
            self.assertEqual(len(result.stdout.splitlines()), 1)
        for option in ("--dee", "--di"):
            self.lint(option, source=source, problem=option)

    def test_main_em_fallback_only_for_lint_input(self):
        self.lint(problem="choose one input")
        (self.work / "main.em").write_text("void demo() { println(); }\n", encoding="utf-8")
        self.assertIn("api-arity:", self.cli(code=1).stdout)
        self.lint("--deep", error="api-arity")
        self.lint(source="void demo() {}\n")
        for option in ("--list-rules", "--list-api", "--version", "--self-test"):
            self.cli(option)

    def test_list_rules(self):
        listing = json.loads(self.cli("--list-rules", "--json").stdout)
        rules = {row["name"]: row for row in listing["rules"]}
        text = self.cli("--list-rules").stdout.splitlines()
        self.assertEqual([line.split()[0] for line in text], list(rules))
        default = self.lint(source="void demo() {}\n")
        for name, row in rules.items():
            self.assertTrue(row["description"])
            self.assertTrue(row["default"])
            self.assertFalse(row["deep_only"])
            self.assertEqual(row["stdin_bundle"], name in default["rules"])
        self.assertEqual(rules["arity"]["default_severity"], "error")
        self.assertEqual(rules["pragma"]["deep_severity"], "advisory")
        for name in ("undeclared", "inference", "template", "overload"):
            self.assertEqual(rules[name]["default_severity"], "advisory")
            self.assertEqual(rules[name]["deep_severity"], "error")

    def test_list_api(self):
        listing = self.cli("--list-api", "--json")
        self.assertEqual(listing.stderr, "")
        api = json.loads(listing.stdout)
        for kind in ("free", "members"):
            self.assertEqual(api["totals"][kind], len(api[kind]))
        self.assertEqual(api["free"]["println"], [[1, 1]])
        self.assertEqual(api["members"]["std::vector.push_back"], [[1, 1]])
        self.assertIn("std::vector.push_back", self.cli("--list-api").stdout)

    def test_lint_does_not_run_main(self):
        source = 'void main() { println("ran"); std::filesystem::create_directory("ran"); }\n'
        (self.work / "main.em").write_text(source, encoding="utf-8")
        for mode in MODES:
            with self.subTest(mode=mode):
                result = self.cli(*mode, "--quiet", "main.em")
                self.assertFalse((self.work / "ran").exists())
                self.assertEqual((result.stdout, result.stderr), ("", ""))
