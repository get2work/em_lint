"""Black-box tests for a standalone copy of reference/em_lint.py."""

from collections import Counter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
MODES = ((), ("--deep",))
# A `dll(` anywhere in an attribute list, which may span lines: `[[nodiscard,\n  dll("k.dll", "F")]]`. Run on
# text with string literals emptied, so `[[deprecated("use dll(x)")]]` is not one.
FFI_ATTRIBUTE = re.compile(r"\[\[(?:(?!\]\]).)*?\bdll\s*\(", re.S)
STRING_LITERAL = re.compile(r'"(?:\\.|[^"\\\n])*"')


def uses_ffi(text):
    return FFI_ATTRIBUTE.search(STRING_LITERAL.sub('""', text)) is not None


# Frozen bfa4e30 CLI expectations, independent of git and the installed compiler.
BASE_CASES = {
    '1-cast-product': 'void f(int32 n,int32 m){ int32 x=(int32)\n n * m; }',
    '1-cast-equality': 'void f(int32 n,int32 m){ bool x=(int32)\n n == 1; }',
    '3-nested-switch': 'void f(int32 n){switch(n){case 1: switch(n) case 1: break; break;}}',
    '4-no-call': 'void fn(int32 n){} struct S{\n void fn(){}\n}; namespace N{void fn(){}}',
    '5-member': 'void f(int32 n,std::vector<int32>& v){\n int32 x=(n)\n v.push_back(x); }',
    '5-call': 'void f(int32 n){\n int32 x=(n * n)\n println("x"); }',
    '5-shift': 'void f(int32 n){\n int32 x=(n)\n n <<= 1; }',
    '6-call-type': 'struct S{void f(int32 n){}}; void f(int32 x){} void g(){f("a");}',
    '7-member': 'struct A{void f(int32 n){}}; struct B : A {}; void g(B b){b.n();}',
}
for label, body in (('case', 'switch(n){case true ? 1 : 2: T s; CALL;}'), ('goto', '{label: T s; CALL;}')):
    BASE_CASES['2-method-' + label] = ('struct S{void f(int32 n){}}; struct T{void f(){}}; '
                                       'void g(S s, int32 n){' + body.replace('CALL', 's.f()') + '}')
    BASE_CASES['2-field-' + label] = ('struct S{int32 x;}; struct T{void x(){}}; '
                                      'void g(S s, int32 n){' + body.replace('CALL', 's.x()') + '}')
    BASE_CASES['2-auto-' + label] = ('struct T{void size(int32 n){}}; void g(int32 n){auto s=std::vector<int32>(); '
                                     + body.replace('CALL', 's.size(1)') + '}')
BASE_ERRORS = {
    '5': ('stmt', 3, 'expected ; got identifier'),
    '6': ('call-type', 1, "f() parameter 'x': no conversion from `std::string` to `int32`"),
    '7': ('member', 1, 'no method `n()` on type `B`'),
}


REPEATED_HEADERS = ('void f(int32 n);', 'struct S;', 'using Count = int32;',
                    'namespace util {\n  int32 clamp(int32 v);\n  struct P;\n}')
ROUND5 = {
    '2-casts': 'void f(float64 v){ int32 x=(int32)(float32)\n v; }',
    '2-decltype': 'void f(int32 n){ int32 x=(decltype(n))\n n; }',
    '2-new': 'struct T{}; void f(){auto t=new (std::nothrow)\n T;}',
    '2-and': 'void f(){auto x=true\n and false;}',
    '3-override': 'struct S{int32 n;} override{1};',
    '3-defer': 'struct S{} defer;',
    '4-external': 'struct S{void f(int32 x);}; void S::f(int32 x=0){} void g(S s){s.f();}',
    '4-comma': 'struct S{void f(int32 x),f();}; void S::f(int32 x){} void S::f(){} void g(S s){s.f();}',
    '5-namespace': 'void f(void){} namespace n{void f(int32 x){} void g(){f(1);}}',
    '5-method': 'void f(void){} struct S{void f(int32 x){} void g(){f(1);}};',
    '5-lambda': 'void f(void){} namespace n{auto f=[](int32 x){}; void g(){f(1);}}',
    '6-api': 'class R {public: void register_routine(){} void run(){register_routine();}};',
    '7-delegate': 'delegate void string(); struct S{string cb;}; void g(S s){s.cb();}',
    '7-struct': 'struct string{void operator()(){}}; struct S{string cb;}; void g(S s){s.cb();}',
    '8-shadow': ('struct S{void f(int32 n){}}; struct T{void f(){} operator bool(){return true;}}; '
                 'T t; void g(bool S){ S && t; t.f(); }'),
    '9-discard': ('void g(auto x){if constexpr(false){switch(x){case 1:break;case 1:break;}}} '
                  'void h(){g(1);}'),
    '10-dot': 'struct S{int32 x,y;}; void f(){ S s={\n.x=1\n.y=2\n}; }',
    '11-local': 'struct A{void f(){}}; struct B:A{}; void g(){struct B{}; B b; b.f();}',
    '11-alias': 'struct A{using tag=int32;}; struct B:A{}; void g(){B b; b.tag=1;}',
    '12-access': 'struct S{public: void go(){}};\nvoid g(){go();}',
    '13-class-base': 'class A{void f(){}}; struct B:A{}; void g(B b){b.f();}',
    '13-class-derived': 'struct A{void f(){}}; class B:A{}; void g(B b){b.f();}',
    '14-extern-namespace': 'namespace N{extern void go();}\nvoid g(){go();}',
    '14-extern-local': 'void h(){extern void go();}\nvoid g(){go();}',
    '15-wide': 'void f(){std::wstring x=L"a"\n L"b";}',
    '15-wide-char': "void f(){auto c=L'a';}",
    '15-utf32': 'void f(){auto s=U"a";}',
    '15-wide-raw': 'void f(){std::wstring s=LR"(a)";}',
    '15-prefix-name': 'void f(){int32 y=LVAL;}',
    '15-utf32-stmt': 'void f(){\n    std::string a = "x"\n    U"y";\n}',
    '15-utf8-stmt': 'void f(){ std::string a = "x"\n    u8"y"; }',
}
# Every diagnostic per case; `undeclared` is a warning by default and an error under --deep.
ROUND5_ERRORS = {
    '10-dot': {'stmt': (3,)}, '11-local': {'member': (1,)}, '11-alias': {'member': (1,)},
    '12-access': {'undeclared': (2,)}, '13-class-base': {'member': (1,)}, '13-class-derived': {'member': (1,)},
    '14-extern-namespace': {'undeclared': (1, 2)}, '14-extern-local': {'undeclared': (1, 2)},
    # Enma has only the L prefix: `stmt` reports U"a" once, instead of bfa4e30's `undeclared` U000 (the masked name).
    '15-prefix-name': {'undeclared': (1,)}, '15-utf32': {'stmt': (1,)},
    '15-utf32-stmt': {'stmt': (3,)}, '15-utf8-stmt': {'stmt': (2,)},
}


class Fixtures:
    def __init__(self, out):
        self.out = Path(out)
        self.out.mkdir(parents=True, exist_ok=True)
        self.entries = {}
        self.counts = Counter()

    def add(self, test, source, args=(), rules=(), problem=False):
        files = {"main.em": source} if isinstance(source, str) else source
        key = tuple(sorted(files.items()))
        expect = "problem" if problem else "broken" if rules else "clean"
        call = dict(test=test, expect=expect, rules=sorted(set(rules)), args=list(args))
        if key in self.entries:
            # The same source can be clean under --allow and broken without it.
            entry = self.entries[key]
            if call != {k: entry[k] for k in call} and call not in entry.get("also", []):
                entry.setdefault("also", []).append(call)
            return
        self.counts[test] += 1
        stem = f"{test}__{self.counts[test]}"
        if len(files) > 1:
            path = Path(stem, "main.em")
            (self.out / stem).mkdir(exist_ok=True)
            for name, text in files.items():
                (self.out / stem / name).write_text(text, encoding="utf-8", newline="\n")
        else:
            path = Path(stem + ".em")
            (self.out / path).write_text(files["main.em"], encoding="utf-8", newline="\n")
        ffi = any(uses_ffi(text) for text in files.values())
        self.entries[key] = dict(file=path.as_posix(), **call, ffi=ffi)

    def write_manifest(self, notes=()):
        text = json.dumps({"notes": list(notes), "fixtures": list(self.entries.values())}, indent=2)
        (self.out / "manifest.json").write_text(text + "\n", encoding="utf-8", newline="\n")


OUT = os.getenv("EM_LINT_FIXTURE_DIR")
FIXTURES = Fixtures(OUT) if OUT else None


def tearDownModule():
    if FIXTURES:
        FIXTURES.write_manifest()


# Prints how many regular expression calls of a lint of main.em scanned more than argv[1] characters: module calls and
# compiled patterns alike. A search counts by the text it passed over, so one that hits at once is not a scan.
COUNT_SCANS = """import contextlib, io, re, sys
size, scans, compile_ = int(sys.argv[1]), [], re.compile
class Counted:
    def __init__(self, pattern):
        self.real = pattern
    def __getattr__(self, name):
        return getattr(self.real, name)
    def search(self, text, pos=0, end=sys.maxsize):
        m = self.real.search(text, pos, end)
        scans.append((m.end() if m else min(end, len(text))) - pos > size)
        return m
    def finditer(self, text, pos=0, end=sys.maxsize):
        yield from self.real.finditer(text, pos, end)
        scans.append(min(end, len(text)) - pos > size)  # not reached when the caller stops early
    def findall(self, text, pos=0, end=sys.maxsize):
        scans.append(min(end, len(text)) - pos > size)
        return self.real.findall(text, pos, end)
def counted(name):
    return lambda pattern, text, flags=0: getattr(re.compile(pattern, flags), name)(text)
re.compile = lambda pattern, flags=0: pattern if isinstance(pattern, Counted) else Counted(compile_(pattern, flags))
for name in ("search", "findall", "finditer"):
    setattr(re, name, counted(name))
import em_lint
with contextlib.redirect_stdout(io.StringIO()):
    code = em_lint.main(["main.em"])
assert code in (0, 1), code
print(sum(scans))
"""


class StandaloneCLI(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=HERE)
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        shutil.copyfile(HERE.parent / "reference/em_lint.py", self.work / "em_lint.py")

    def record(self, args, source, rules, problem=False):
        if source is None:
            source = {p.name: p.read_text(encoding="utf-8") for p in self.work.glob("*.em")}
            if "main.em" not in source:
                return
        FIXTURES.add(self._testMethodName, source, args, rules, problem)

    def cli(self, *args, stdin=None, code=0, rules=None):
        result = subprocess.run(
            [sys.executable, "-I", "-S", "-B", "em_lint.py", *args],
            cwd=self.work, input=stdin or "", encoding="utf-8", capture_output=True, timeout=30,
        )
        self.assertEqual(result.returncode, code, f"{args}\n{result.stdout}\n{result.stderr}")
        if FIXTURES and rules is not None:
            self.record(args, stdin, rules, code == 2)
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
        if FIXTURES:
            rules = [error] if error else []
            if warning:
                rules.append(next(d["rule"] for d in report["diagnostics"] if d["severity"] == "warning"))
            self.record(("--json", *args), source, rules, code == 2)
        return report

    def check_pair(self, broken, repaired, rule, line):
        for mode in MODES:
            with self.subTest(mode=mode):
                report = self.lint(*mode, source=broken, error=rule)
                finding = report["findings"][0]
                self.assertEqual((finding["file"], finding["line"]), ("<stdin>", line))
                self.assertTrue(finding["message"])
                self.lint(*mode, source=repaired)

    def accepted(self, *sources):
        """Every source is clean in both modes."""
        for source in sources:
            for mode in MODES:
                with self.subTest(source=source, mode=mode):
                    self.lint(*mode, source=source)

    def rejected(self, rule, *cases):
        """Every (source, line, message) reports exactly that error in both modes."""
        for source, line, message in cases:
            for mode in MODES:
                with self.subTest(source=source, mode=mode):
                    finding, = self.lint(*mode, source=source, error=rule)['findings']
                    self.assertEqual((finding['line'], finding['message']), (line, message))

    def test_base_diagnostics(self):
        for case, source in BASE_CASES.items():
            for mode in MODES:
                with self.subTest(case=case, mode=mode):
                    rule, line, message = BASE_ERRORS.get(case[0], (None, None, None))
                    report = self.lint(*mode, source=source, error=rule)
                    if rule:
                        finding, = report['findings']
                        self.assertEqual((finding['line'], finding['message']), (line, message))

    def test_base_round5(self):
        for mode in MODES:
            for case, source in ROUND5.items():
                with self.subTest(case=case, mode=mode):
                    rules = ROUND5_ERRORS.get(case, {})
                    expected = sorted((line, rule, 'warning' if rule == 'undeclared' and not mode else 'error')
                                      for rule, lines in rules.items() for line in lines)
                    code = int(any(severity == 'error' for _, _, severity in expected))
                    result = self.cli('--json', *mode, '-', stdin=source, code=code, rules=list(rules))
                    self.assertEqual(result.stderr, '')
                    found = [(d['line'], d['rule'], d['severity']) for d in json.loads(result.stdout)['diagnostics']]
                    self.assertEqual(sorted(found), expected)
            (self.work / 'main.em').write_text('#include "part.em"\n' * 2, encoding='utf-8')
            for header in REPEATED_HEADERS:
                with self.subTest(header=header, mode=mode):
                    (self.work / 'part.em').write_text(header + '\n', encoding='utf-8')
                    self.lint(*mode, 'main.em')
        (self.work / 'part.em').write_text(REPEATED_HEADERS[-1] + '\n', encoding='utf-8')
        for name in 'ab':
            (self.work / f'{name}.em').write_text('#include "part.em"\n', encoding='utf-8')
        (self.work / 'main.em').write_text('#include "a.em"\n#include "b.em"\n', encoding='utf-8')
        for mode in MODES:
            with self.subTest(diamond=True, mode=mode):
                result = self.cli('--json', *mode, 'main.em', rules=[])
                self.assertEqual(json.loads(result.stdout)['findings'], [])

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
        entry = '#include "part.em"\n#include "part.em"\nvoid main() { println(std::format("{}", answer())); }\n'
        (self.work / "main.em").write_text(entry, encoding="utf-8")
        for mode in MODES:
            with self.subTest(mode=mode, missing=True):
                self.lint(*mode, "main.em", problem="part.em")

        body = "int32 answer() { return 42; }\n"
        part = self.work / "part.em"
        part.write_text(body, encoding="utf-8")
        for mode in MODES:
            with self.subTest(mode=mode, unguarded=True):
                report = self.lint(*mode, 'main.em', error='redeclared')
                finding, = report['findings']
                self.assertEqual((finding['file'], finding['line']), ('part.em', 1))
        self.assertEqual(self.cli("-E", "main.em", rules=()).stdout.count("int32 answer("), 2)
        for guarded in ("#pragma once\n" + body, "#ifndef PART_EM\n#define PART_EM\n" + body + "#endif\n"):
            part.write_text(guarded, encoding="utf-8")
            self.assertEqual(self.cli("-E", "main.em", rules=()).stdout.count("int32 answer("), 1)
            for mode in MODES:
                with self.subTest(mode=mode, guard=guarded.splitlines()[0]):
                    self.assertEqual(self.lint(*mode, "main.em")["files"], 2)

    def test_statement_and_literal_lookalikes(self):
        source = '''void demo() {
    int32 n = 42
    println(std::format("{}", n));
    println("café: missing(,) { ]"); // missing(,);
}
'''
        self.check_pair(source, source.replace("42", "42;"), "stmt", 3)

    def test_statement_after_opening_brace(self):
        source = 'void f(){ int32 n = 1\n println(std::format("{}", n)); }'
        self.check_pair(source, source.replace("1\n", "1;\n"), "stmt", 2)

        continued = '''#define PLUS_TWO + 2
void f(){ int32 n = 1
 + 2;
 auto s = std::string("a")
 .append("b");
 println(
     std::format("{}", n));
 int32 values[] = { 1,
     2 };
 int32 x = true
     ? 1
     : 2;
 int32 y = 1
     PLUS_TWO;
}
'''
        for mode in MODES:
            with self.subTest(mode=mode):
                self.lint(*mode, source=continued)

    def test_statement_wrapped_operands(self):
        for prefix in ('(int32)', 'sizeof'):
            for mode in MODES:
                with self.subTest(prefix=prefix, mode=mode):
                    self.lint(*mode, source='void f(int32 n){ int32 x = ' + prefix + '\n n; }')

    def test_statement_after_parentheses(self):
        for expr in ('(n)', 'static_cast<int32>(n)'):
            with self.subTest(expr=expr):
                source = 'void g(int32 n){\n int32 x=' + expr + '\n int32 y=2;\n}'
                self.check_pair(source, source.replace(')\n', ');\n'), 'stmt', 3)
        for stmt in ('return;', 'n = 3;', 'g(1);', 'n++;', 'int32 y\n = 2;'):
            with self.subTest(stmt=stmt):
                source = 'void g(int32 n){\n int32 x=(n)\n ' + stmt + '\n}'
                self.check_pair(source, source.replace(')\n', ');\n'), 'stmt', 3)
        for mode in MODES:
            self.lint(*mode, source='void g(){\n int32 x = (int32)\n true;\n}')

    def test_statement_before_literal(self):
        source = 'void f(int32 n){\n int32 x=(n)\n true; }'
        self.check_pair(source, source.replace('(n)\n', '(n);\n'), 'stmt', 3)

    def test_statement_before_string_literal(self):
        for literal, got in (("'y'", 'char'), ('"y"', 'string'), ('L"y"', 'string')):
            for end in ('1', 'n', 'g(n)'):
                with self.subTest(literal=literal, end=end):
                    source = 'int32 g(int32 n){ return n; }\nvoid f(int32 n){\n    int32 a = ' + end + '\n    ' + literal + ';\n}'
                    self.check_pair(source, source.replace(end + '\n', end + ';\n'), 'stmt', 4)
                    finding, = self.lint(source=source, error='stmt')['findings']
                    self.assertEqual(finding['message'], 'expected ; got ' + got)
        for source in ('void f(){\n    std::string a = "x"\n    "y";\n}',
                       'void f(){\n    std::wstring a = L"x"\n    L"y";\n}',
                       "void f(){\n    std::string a = R\"(x\n\"y\")\";\n}",
                       "void f(){\n    int32 a = (int32)\n    'y';\n}"):
            for mode in MODES:
                with self.subTest(source=source, mode=mode):
                    self.lint(*mode, source=source)
        # Two expansions of one include are not adjacent lines.
        (self.work / 'rows.em').write_text('"alpha", std::to_string(2)\n', encoding='utf-8')
        (self.work / 'main.em').write_text('std::vector<std::string> a = {\n#include "rows.em"\n};\n'
                                           'std::vector<std::string> b = {\n#include "rows.em"\n};\n', encoding='utf-8')
        for mode in MODES:
            with self.subTest(include=True, mode=mode):
                self.lint(*mode, 'main.em')

    def test_statement_member_chain(self):
        for source in ('struct S{S& a(){return *this;}};\nvoid f(S s){\n    s.a()\n        .a()\n        .a();\n}',
                       'struct S{S& a(){return *this;}};\nS n(){ S s; return s; }\nvoid f(){\n    S s = n()\n    .a();\n}',
                       'struct S{S& a(){return *this;}};\nvoid f(std::vector<S> v){\n    v[0]\n      .a();\n}'):
            for mode in MODES:
                with self.subTest(source=source, mode=mode):
                    self.lint(*mode, source=source)
        # Only an expression can continue; after a declarator the dot needs a `;` first.
        for decl, receiver in (('S t', 't'), ('S t(1)', 't'), ('S t[2]', 't[0]'), ('S t1 = n(), t2(1)', 't2')):
            with self.subTest(decl=decl):
                source = ('struct S{ S(){ } S(int32 v){ } S& a(){return *this;}};\nS n(){ return S(); }\nvoid f(){\n    '
                          + decl + '\n    .a();\n}')
                self.check_pair(source, source.replace(decl + '\n    .a()', decl + ';\n    ' + receiver + '.a()'), 'stmt', 5)
        source = 'void f(){\n    int32 k(1)\n    .a();\n}'
        self.check_pair(source, source.replace('k(1)\n    .a()', 'k(1);\n    k++'), 'stmt', 3)
        source = 'struct S{int32 x,y;}; void f(){ S s={\n.x=1\n.y=2\n}; }'
        self.check_pair(source, source.replace('1\n', '1,\n'), 'stmt', 3)
        finding, = self.lint(source=source, error='stmt')['findings']
        self.assertEqual(finding['message'], 'expected , got .')

    def test_type_definition_continuations(self):
        source = 'struct S { int32 x; } [[maybe_unused]] s;'
        self.check_pair(source, source.replace('[[maybe_unused]] ', ''), 'stmt', 1)
        for tail in ('const s = {1};', 'volatile s;', '(*p);', '*p;', 's;', 's, &r = s;'):
            for mode in MODES:
                with self.subTest(tail=tail, mode=mode):
                    self.lint(*mode, source='struct S { int32 x; } ' + tail)

    def test_type_definition_before_declaration(self):
        for tail in ('const int32 k=1;', 'std::vector<int32> v;'):
            with self.subTest(tail=tail):
                self.check_pair('struct S{}\n' + tail, 'struct S{};\n' + tail, 'stmt', 1)

    def test_type_definition_nested_scope(self):
        for scope in ('namespace N', 'void f()'):
            with self.subTest(scope=scope):
                source = scope + ' { struct S { int32 x; } }'
                self.check_pair(source, source.replace('} }', '}; }'), 'stmt', 1)

    def test_type_definition_semicolon(self):
        for kind in ('struct S', 'class C'):
            body = kind + ' {\n    int32 a;\n}'
            for tail in ('', '\nvoid f() {}', ' int32 b;'):
                with self.subTest(kind=kind, tail=tail):
                    self.check_pair(body + tail, body + ';' + tail, 'stmt', 3)
        for mode in MODES:
            self.lint(*mode, source='struct S { int32 a; } instance; void f() {}')
            self.lint(*mode, source='struct S { int32 a; }\n#line 2 "test.em"\n; void f(){}')

    def test_duplicate_switch_labels(self):
        for label in ('case 1', 'default', "case 'a'", 'case key'):
            with self.subTest(label=label):
                source = (f'void f(int32 n){{ const int32 key=2; switch(n){{ {label}: break;\n'
                          f'{label}: break; }} }}')
                self.check_pair(source, source.replace(label, 'case 3', 1), 'switch', 2)
        nested = '''void f(int32 n){ switch(n){
    case 1: switch(n){ case 1: break; default: break; } break;
    case 'a': case 'b': break;
    default: break;
} }
'''
        for mode in MODES:
            self.lint(*mode, source=nested)

    def test_switch_labels_in_blocks(self):
        for label in ('case 1', 'default'):
            with self.subTest(label=label):
                source = (f'void f(int32 n){{switch(n){{{label}:break;\n'
                          f'{{{label}:break;}} }} }}')
                self.check_pair(source, source.replace(label, 'case 2', 1), 'switch', 2)

    def test_switch_unrelated_constant(self):
        source = 'void f(int32 n){const int32 k=1;switch(n){case k:{const int32 x=2;break;}case k:break;}}'
        for init in ('2', 'k'):
            with self.subTest(init=init):
                broken = source.replace('x=2', 'x=' + init)
                self.check_pair(broken, broken.replace('case k:', 'case 3:', 1), 'switch', 1)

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

    def test_numbers_are_not_names(self):
        source = '''void demo(){
    { int32 e=1, E=2, f=3, u=4, xFF=5, FF=6; }
    float64 a=1e-9, b=1E+3;
    float32 c=1.0f;
    uint32 d=1u, h=0xFF, k=0xFF'FF, j=0XABC;
}
template<typename T> void scale(T t){ float64 n=1e-9; }
const float64 small=1e-9;
const int32 e=1;
'''
        for mode in MODES:
            with self.subTest(mode=mode):
                self.lint(*mode, source=source)
        self.check_pair('void f(){ { int32 e=1; } println(std::format("{}", 1e-9 + e)); }',
                        'void f(){ { int32 e=1; } println(std::format("{}", 1e-9)); }', 'scope', 1)

    def test_lambda_parameter_scope(self):
        source = '''void demo() {
    int32 bias = 2;
    auto inc = [bias](int32 value) { return value + bias; };
    int32 next = value;
}
'''
        self.check_pair(source, source.replace("next = value", "next = inc(3)"), "scope", 4)

    def test_receiver_type_shadows(self):
        types = 'struct S { int32 x; void f(int32 n){} }; struct T { void x(){} void f(){} }; '
        for body in ('template<typename S> void g(S& s){s.x(); s.f();} void demo(){T t; g(t);}',
                     'void g(){ using S = T; S s; s.x(); s.f(); }'):
            for mode in MODES:
                with self.subTest(body=body, mode=mode):
                    self.lint(*mode, source=types + body)

    def test_receiver_local_shadows(self):
        types = 'struct S { int32 x; }; struct T { void x(){} }; '
        for decl in ('T &s=t;', 'T u, s;'):
            for mode in MODES:
                with self.subTest(decl=decl, mode=mode):
                    self.lint(*mode, source=types + 'void f(S& s,T& t){ { ' + decl + ' s.x(); }}')

    def test_receiver_imports_and_nested_types(self):
        types = 'struct S{void f(int32 n){}}; namespace N{struct S{void f(){}};} '
        for source in (types + 'void g(){using N::S; S s; s.f();}',
                       types + 'void g(){using namespace N; N::S s; s.f();}',
                       types + 'namespace N{void g(S s){s.f();}}',
                       'struct S{void f(int32 n){}}; void g(S s){{struct T{void f(){}} s; s.f();}}',
                       'struct S{int32 x;}; struct T{void x(){}}; void g(S s){struct A{void h(T s){s.x();}};}'):
            for mode in MODES:
                with self.subTest(source=source, mode=mode):
                    self.lint(*mode, source=source)

    def test_receiver_missing_members(self):
        for body in ('void g(std::vector<S>& v){for(S s:v){s.bad();}}',
                     'void g(S s){auto a=[&s](){s.bad();};}',
                     'void g(){auto a=[](S s){s.bad();};}',
                     'void g(S s){ {struct S{};} s.bad();}'):
            with self.subTest(body=body):
                self.check_pair('struct S{}; ' + body, 'struct S{void bad(){}}; ' + body, 'member', 1)

    def test_receiver_loop_and_lambda_shadows(self):
        types = 'struct S {void f(int32 n){}}; struct T{void f() const{}}; '
        for body in ('void g(S s, std::vector<T>& ts){ for(T s:ts) s.f(); }',
                     'void g(S s){ auto a=[](T s){s.f();}; }',
                     'void g(S s,T t){ auto a=[s=t](){s.f();}; }'):
            for mode in MODES:
                with self.subTest(body=body, mode=mode):
                    self.lint(*mode, source=types + body)

    def test_receiver_inherited_members(self):
        source = 'struct A{void f(){}}; struct S : A {}; void g(S s){s.bad();}'
        self.check_pair(source, source.replace('s.bad()', 's.f()'), 'member', 1)
        for types in ('struct A{void f(){}}; struct B:A{}; struct C:B{};',
                      'struct A{void f(){}}; class B:public A{}; struct C:B{};',
                      'struct A{int32 f;}; struct B:A{}; struct C:B{};',
                      'struct A{void f(){}}; struct D{void k(){}}; struct C:A,D{};',
                      'struct D{void k(){}}; struct A{void f(){}}; struct B:A{}; struct C:D,public B{};'):
            use = 'int32 x=c.f;' if 'int32 f' in types else 'c.f();'
            with self.subTest(types=types):
                self.check_pair(types + ' void g(C c){c.bad();}', types + ' void g(C c){' + use + '}', 'member', 1)
        for types in ('struct A{void f(){}}; struct B:private A{}; struct C:B{};',
                      'struct A{private: void f(){}}; struct B:A{}; struct C:B{};',
                      'struct A{void f(){}}; class B:A{}; struct C:B{};',
                      'template<typename T> struct A{void f(){}}; struct B:private A<int32>{}; struct C:B{};',
                      'template<typename T> struct A{private: void f(){}}; struct B:A<int32>{}; struct C:B{};'):
            for mode in MODES:
                with self.subTest(types=types, mode=mode):
                    self.lint(*mode, source=types + ' void g(C c){c.f();}', error='member')
        template = 'template<typename T> struct A{void f(){} int32 n;}; '
        for types, use in (('struct B:A<int32>{}; struct C:B{};', 'c.f();'), ('struct C:A<int32>{};', 'c.f();'),
                           ('struct C:A<int32>{};', 'int32 x=c.n;'), ('struct B:A<std::vector<int32>>{}; struct C:B{};', 'c.f();')):
            with self.subTest(types=types, use=use):
                self.check_pair(template + types + ' void g(C c){c.bad();}', template + types + ' void g(C c){' + use + '}',
                                'member', 1)
        for decl in ('void f(int32 n){}', 'int32 f;'):
            with self.subTest(decl=decl):
                source = 'struct A {' + decl + '}; struct B : A {}; void g(B b){b.f();}'
                self.check_pair(source, source.replace(decl, 'void f(){}'), 'member', 1)
        for broken, fixed, use in (
                ('class A{void f(){}}; struct B:A{};', 'class A{public: void f(){}}; struct B:A{};', 'b.f();'),
                ('struct A{void f(){}}; class B:A{};', 'struct A{void f(){}}; class B:public A{};', 'b.f();'),
                ('struct A{private: void f(){}}; struct B:private A{};',
                 'struct A{public: void f(){}}; struct B:public A{};', 'b.f();'),
                ('class A{int32 n;}; struct B:A{};', 'class A{public: int32 n;}; struct B:A{};', 'int32 x=b.n;')):
            with self.subTest(broken=broken):
                self.check_pair(broken + ' void g(B b){' + use + '}', fixed + ' void g(B b){' + use + '}', 'member', 1)

    def test_receiver_case_shadows(self):
        for outer in ('auto v=std::vector<int32>();', 'S v;'):
            for mode in MODES:
                with self.subTest(outer=outer, mode=mode):
                    source = ('struct S {void size(){}}; struct T {void size(int32 n){}}; '
                              'void g(int32 n){' + outer + ' switch(n){case 1: T v; v.size(1);}}')
                    self.lint(*mode, source=source)

    def test_void_parameter_list(self):
        for source in ('struct S { void f(void) {} }; void g(S& s){s.f();}',
                       'void f(void) {} void g(){f();}'):
            for mode in MODES:
                with self.subTest(source=source, mode=mode):
                    self.lint(*mode, source=source)
                    self.lint(*mode, source=source.replace('f();', 'f(1);'), error='arity')

    def test_free_arity_with_same_named_method(self):
        source = 'struct S{void f(int32 n){}}; void f(int32 n){} void g(){f();}'
        self.check_pair(source, source.replace('f();', 'f(1);'), 'arity', 1)
        source = 'void f(int32 x){} struct S{void f(int32 n){}}; struct T{void h(){f();}};'
        self.check_pair(source, source.replace('f();', 'f(1);'), 'arity', 1)
        for mode in MODES:
            self.lint(*mode, source='struct S{ void f(){} void g(){f();} }; void f(int32 n){}')
            self.lint(*mode, source='struct S{void f(int32 n){}}; namespace N{struct S{void f(){}};} void f(int32 n){}')

    def test_user_method_extra_declarator(self):
        source = 'struct S{void f(int32 n){}}; void g(){S a,b; b.f();}'
        self.check_pair(source, source.replace('b.f()', 'b.f(1)'), 'arity', 1)

    def test_user_method_arity(self):
        source = 'struct S { void add(int32 x) {} };\nvoid f(){ S s; s.add(); }'
        fixed = source.replace('s.add()', 's.add(1)')
        self.check_pair(source, fixed, 'arity', 2)
        self.check_pair(source.replace('s.add()', 's.add(1,2)'), fixed, 'arity', 2)
        overloads = '''class S { public:
    void add() {} void add(int32 x, int32 y, int32 z=0) {}
    template<typename... Ts> void log(int32 key, Ts... xs) {}
};
void f(S& s){ s.add(); s.add(1,2); s.add(1,2,3); s.log(1); s.log(1,2,3); }
'''
        self.check_pair(overloads.replace('s.add()', 's.add(1)'), overloads, 'arity', 5)
        self.check_pair(overloads.replace('s.log(1)', 's.log()'), overloads, 'arity', 5)

    def test_field_and_method_parameters(self):
        source = 'struct S { int32 x; };\nvoid f(){ S s; s.x(); }'
        self.check_pair(source, source.replace('s.x()', 's.x=1'), 'member', 2)
        source = 'struct S { void g(int32 hidden){} };\nvoid f(){ S s; s.hidden(); }'
        self.check_pair(source, source.replace('s.hidden()', 's.g(1)'), 'member', 2)
        valid = '''delegate void Callback();
class S { public: void g(int32 x){} Callback cb; int32 x; };
void f(S& s){ s.cb(); s.g(s.x); }
struct Child : S { void put(int32 x){} };
void use(Child& c){ c.x=1; }
'''
        for mode in MODES:
            self.lint(*mode, source=valid)

    def test_auto_constructor_receiver(self):
        source = 'void f(){ auto v=std::vector<int32>(); v.size(1); }'
        self.check_pair(source, source.replace('size(1)', 'size()'), 'api-arity', 1)
        other = '''struct Buffer { void size(int32 n){} };
void f(){ auto v=std::vector<int32>(); { Buffer v; v.size(1); } v.size(); }
'''
        for mode in MODES:
            self.lint(*mode, source=other)
            self.lint(*mode, source='void g(){auto v=std::vector<int32>(); {struct T{void size(int32 n){}} v; v.size(1);}}')

    def test_known_member_arity(self):
        source = "void put(std::vector<int32>& out) { out.push_back(); }\n"
        self.check_pair(source, source.replace("push_back()", "push_back(1)"), "api-arity", 1)
        other = "struct Buffer { void push_back() {} };\nvoid put(Buffer& out) { out.push_back(); }\n"
        for mode in MODES:
            with self.subTest(mode=mode):
                self.lint(*mode, source=other)

    def undeclared(self, source, expected, advisory=False):
        """--deep reports exactly `expected` [(line, message)] as undeclared errors, except the always advisory
        'declared but never defined' (and every one with advisory=True); default mode reports each as a warning."""
        rules = ['undeclared'] if expected else []
        deep = ['warning' if advisory or message.endswith('never defined') else 'error' for _, message in expected]
        for mode, severities in (('--deep', deep), (None, ['warning'] * len(expected))):
            code = int('error' in severities)
            report = json.loads(self.cli('--json', *filter(None, [mode]), '-', stdin=source, code=code, rules=rules).stdout)
            self.assertEqual([(d['rule'], d['line'], d['message'], d['severity']) for d in report['diagnostics']],
                             [('undeclared', line, message, severity)
                              for (line, message), severity in zip(expected, severities)], source)

    def known_miss(self, source):
        """The compiler rejects `source` and neither mode reports it. Not exported as a clean fixture."""
        for mode in MODES:
            report = json.loads(self.cli('--json', *mode, '-', stdin=source).stdout)
            self.assertEqual(report['diagnostics'], [], source)

    def test_attributed_extern(self):
        source = """[[dll("kernel32.dll", "GetTickCount")]] extern uint32 ticks();
void f(){ ticks(); }
"""
        no_attr = source.replace('[[dll("kernel32.dll", "GetTickCount")]] ', '')
        defined = 'uint32 ticks() { return 0; }\nvoid f(){ ticks(); }\n'
        for mode in MODES:
            with self.subTest(mode=mode):
                self.lint(*mode, source=source)
                self.lint(*mode, source=defined)
        # Without the attribute the declaration compiles; a call has no definition to link: an advisory at the call, as
        # for a prototype.
        self.undeclared(no_attr, [(2, "function 'ticks' is declared at <stdin>:1 but never defined")])
        # Only `dll` binds the name; any other attribute keeps bfa4e30's findings.
        self.undeclared('[[nodiscard]] extern uint32 ticks();\nvoid f(){ uint32 a = ticks(); }\n',
                        [(1, "undefined function 'ticks'"), (2, "undefined function 'ticks'")])
        # `dll(` inside a string argument is not the attribute (compiler-rejected, as bfa4e30 reported).
        self.undeclared('[[deprecated("use dll(x)")]] extern uint32 ticks();\nvoid f(){ ticks(); }\n',
                        [(1, "undefined function 'ticks'"), (2, "undefined function 'ticks'")])

    def test_prototype_without_definition(self):
        call = 'void f(){ ticks(); }\n'
        base, never = "undefined function 'ticks'", "function 'ticks' is declared at <stdin>:1 but never defined"
        self.undeclared('uint32 ticks();\n' + call, [(2, never)])
        # The host may register natives the linter cannot see, so never-defined only warns, even when selected.
        for mode in (('--deep',), ('--rules', 'undeclared'), ('--deep', '--rules', 'undeclared')):
            with self.subTest(advisory=mode):
                self.lint(*mode, source='uint32 ticks();\n' + call, warning='declared at <stdin>:1 but never defined')
        self.lint('--deep', source='import timing;\nuint32 ticks();\n' + call, warning='declared at <stdin>:2 but never defined')
        # Every plain call reports on its own line; the prototype line never does.
        for use, rest in (('void f(){ if (true) ticks(); }', ''),
                          ('void f(){ uint32 x = 2 * ticks(); }', ''),
                          ('void f(){ bool b = true && ticks(); }', ''),
                          ('void f(){ bool b = 1 > ticks(); }', ''),
                          ('void f(){ uint32 x = (uint32)ticks(); }', ''),
                          ('void f(){ for (int32 i = 0; i < 2; i++) ticks(); }', ''),
                          ('void f(){ bool b = !ticks(); }', ''),
                          ('struct S { uint32 x = ticks(); };', ''),
                          ('uint32 v = ticks();', ''),
                          ('void f(){ auto l = [](auto x){ return ticks(); }; }', ''),
                          ('template<typename T> void f(T t){ ticks(); }', 'void g(){ f(1); }'),
                          ('void f(auto t){ ticks(); }', 'void g(){ f(1); }')):
            with self.subTest(use=use):
                self.undeclared('uint32 ticks();\n' + use + '\n' + rest, [(2, never)])
        for proto, use in (('uint32* ticks();', 'void f(){ uint32 x = *ticks(); }'),
                           ('uint32 ticks(int32, std::string);', 'void f(){ ticks(1, "a"); }')):
            with self.subTest(proto=proto):
                self.undeclared(proto + '\n' + use + '\n', [(proto.count('\n') + 2, never)])
        # A plain extern warns on each line that uses it, never on its declaration; a call in an uncalled function
        # counts. 0.2.0 reported line 1 as an error.
        S = 'struct S { S(uint32 v){ } int32 n; };\n'
        for source, lines in (
                (call, [2]),
                ('void f(){ if (true) ticks(); }\n', [2]),
                ('void f(){ auto p = &ticks; }\n', [2]),
                ('void f(){ ::ticks(); }\n', [2]),
                ('void f(){ run(ticks); }\nvoid run(auto cb){ }\n', [2]),
                ('struct S { void m(auto x){ ticks(); } };\nvoid g(S s){ s.m(1); }\n', [2]),
                ('void f(){ uint32 x(ticks()); }\n', [2]),
                (S + 'void f(){ S s(ticks()); }\n', [3]),
                (S + 'S s(ticks());\nvoid f(){ ticks(); }\n', [3, 4]),
                ('struct Q { uint32 a; Q() : a(ticks()) { } };\nvoid f(){ Q q; }\n', [2]),
                ('void g(uint32 a = ticks()){ }\nvoid f(){ g(); }\n', [2]),
                ('void f(uint32 i, uint32 n, uint32 m){ if (i<n && m>ticks()) { } }\n', [2])):
            with self.subTest(source=source):
                self.undeclared('extern uint32 ticks();\n' + source, [(line, never) for line in lines])
        # An uncalled extern function or variable compiles.
        for source in ('extern uint32 ticks();\nvoid f(){ }\n', 'extern int32 counter;\nvoid f(){ }\n',
                       'extern uint32 ticks();\nvoid f(){ ticks(); }\nuint32 ticks() { return 1; }\n'):
            for mode in MODES:
                with self.subTest(source=source, mode=mode):
                    self.lint(*mode, source=source)
        with self.subTest(noexcept=True):
            self.undeclared('extern uint32 ticks() noexcept;\n' + call, [(1, base), (2, base)])
        # Known misses the compiler rejects: an address, a qualified call, a function argument or another definition
        # is not a plain call, so the name is dropped. Not exported as clean fixtures.
        for source in ('void f(){ auto p = &ticks; }\n', 'void f(){ ::ticks(); }\n',
                       'void f(){ run(ticks); }\nvoid run(auto cb){ }\n', 'void f(){ ticks(); auto p = &ticks; }\n',
                       'namespace N { uint32 ticks() { return 1; } }\n' + call):
            with self.subTest(miss=source):
                report = json.loads(self.cli('--json', '--deep', '-', stdin='uint32 ticks();\n' + source).stdout)
                self.assertEqual(report['diagnostics'], [])
        # An argument-dependent call reaches N::ticks; `arity` still misreads it against the prototype, as 0.1.x did.
        self.lint('--deep', '--rules', 'undeclared', source='uint32 ticks();\nnamespace N { struct S { }; '
                  'uint32 ticks(S s){ return 1; } }\nvoid f(){ N::S s; ticks(s); }\n')
        with self.subTest(pointer_local=True):
            self.undeclared('extern uint32 ticks();\nvoid f(){ uint8** ticks; }\n', [])
        for source in ('uint32 ticks();\n' + call + 'uint32 ticks() { return 0; }\n',
                       'extern void println(std::string s);\nvoid f(){ println("a"); }\n',
                       'uint32 ticks();\n',
                       'uint32 ticks();\ntemplate<typename T> void f(T t){ ticks(); }\n',
                       'uint32 ticks();\ntemplate<typename T> void f(T t){ ticks(); }\n'
                       'template<typename T> void g(T t){ f(t); }\n',
                       'uint32 ticks();\ntemplate<typename T> struct A { void f(){ ticks(); } };\n',
                       'uint32 ticks();\ntemplate<typename T> struct A { void f(){ ticks(); } };\n'
                       'void g(){ A<int32> a; }\n',
                       'uint32 ticks();\nstruct S { uint32 ticks() { return 1; } void g(){ ticks(); } };\n',
                       'uint32 ticks();\nvoid f(){ decltype(ticks()) x = 0; }\n',
                       'uint32 ticks();\nvoid f(){ uint64 n = sizeof(ticks()); }\n',
                       # A discarded `if constexpr` branch is never compiled; a host native has no body here.
                       'uint32 ticks();\nvoid f(){ if constexpr (false) { ticks(); } }\n',
                       'uint32 ticks();\nvoid f(){ if constexpr (false) ticks(); }\n',
                       'uint32 ticks();\nvoid f(){ if constexpr (true) { } else { ticks(); } }\n',
                       'cpu_t cpu_create();\nvoid f(){ cpu_t cpu = cpu_create(); }\n',
                       'uint32 ticks();\nvoid f(uint32 a = ticks()){ }\n',
                       'uint32 ticks();\nvoid g(){ }\nvoid f(uint32 a = ticks()){ }\n',
                       'uint32 ticks();\nstruct S { void m(){ } };\nvoid f(uint32 a = ticks()){ }\n',
                       'uint32 ticks();\nnamespace N { void f(uint32 a = ticks()){ } }\n',
                       'uint32 ticks();\nuint32 id(uint32 v){ return v; }\nvoid f(uint32 a = id(ticks())){ }\n',
                       'uint32 ticks();\nvoid f(std::vector<int32> v){ for (int32 ticks : v) { int32 b = ticks; } }\n',
                       'uint32 ticks();\n(int32, int32) pair(){ return (1, 2); }\nvoid f(){ auto (ticks, b) = pair(); }\n',
                       'uint32 ticks();\nstruct S { void helper(int32 x){ } };\n'
                       'template<typename T> void helper(T t){ ticks(); }\nvoid f(S s){ s.helper(1); }\n',
                       'uint32 ticks();\nstruct S { void m(auto x){ ticks(); } };\n',
                       'uint32 ticks();\nnamespace N { void f(auto t){ ticks(); } }\n',
                       'uint32 ticks();\nvoid f(uint32 ticks){ uint32 y = ticks; }\n',
                       'uint32 ticks();\nnamespace N { uint32 ticks() { return 1; } void g(){ ticks(); } }\n',
                       'uint32 ticks();\nuint32 tock() { return 0; }\n#define ticks tock\n' + call,
                       # Any declaration of the name, an out-of-line definition or decltype drops it.
                       'uint32 ticks();\nvoid fill(std::vector<std::vector<int32>> v){ }\n'
                       'void f(){ std::vector<std::vector<int32>> ticks; fill(ticks); }\n',
                       'uint32 ticks();\nvoid f(){ std::array<uint8, 16> ticks; }\n',
                       'uint32 ticks();\nvoid set(int32** p){ }\nvoid f(){ int32 *a, *ticks; set(&a); set(&ticks); }\n',
                       'uint32 ticks();\nvoid f(){ std::vector<int32>* ticks; }\n',
                       'uint32 ticks();\nvoid f(){ std::map<std::string, std::vector<int32>> ticks; }\n',
                       'uint32 ticks();\nvoid f(){ for (uint32 a = 0, ticks; a < 2; a++) { } }\n',
                       'uint32 ticks();\nnamespace N { uint32 ticks(){ return 1; } void g(); }\nvoid N::g(){ ticks(); }\n',
                       'uint32 ticks();\nnamespace N { namespace K { uint32 ticks(){ return 1; } void g(); } }\n'
                       'void N::K::g(){ ticks(); }\n',
                       'uint32 ticks();\ntemplate<typename T> uint32 h(T t){ return ticks(); }\n'
                       'void f(){ decltype(h(1)) x = 0; }\n'):
            for mode in MODES:
                with self.subTest(source=source, mode=mode):
                    self.lint(*mode, source=source)
        (self.work / 'part.em').write_text('#pragma once\nuint32 ticks() { return 0; }\n', encoding='utf-8')
        (self.work / 'main.em').write_text('extern uint32 ticks();\n#include "part.em"\n' + call, encoding='utf-8')
        for mode in MODES:
            with self.subTest(include=True, mode=mode):
                self.lint(*mode, 'main.em')

    def test_repeated_uninitialized_global(self):
        (self.work / 'main.em').write_text('#include "part.em"\n' * 2, encoding='utf-8')
        part = self.work / 'part.em'
        for header, name in (('int32 counter;', 'counter'), ('std::vector<int32> items;', 'items'),
                             ('namespace util {\n  int32 counter;\n}', 'counter'),
                             ('struct S { int32 x; };', "struct/class 'S'"), ('class C {\n  int32 x;\n};', "struct/class 'C'"),
                             ('enum E { A, B };', "struct/class 'E'")):
            line = 2 if 'namespace' in header else 1
            for mode in MODES:
                with self.subTest(header=header, mode=mode):
                    part.write_text(header + '\n', encoding='utf-8')
                    finding, = self.lint(*mode, 'main.em', error='redeclared')['findings']
                    self.assertEqual((finding['file'], finding['line'], finding['message']),
                                     ('part.em', line, f'redefinition of {name} (first declared at part.em:{line})'))
                    part.write_text('#pragma once\n' + header + '\n', encoding='utf-8')
                    self.lint(*mode, 'main.em')
        for header in ('extern int32 counter;', 'struct S;', 'typedef int32 Count;',
                       'using Count = int32;', 'void f(int32 n);'):
            for mode in MODES:
                with self.subTest(header=header, mode=mode):
                    part.write_text(header + '\n', encoding='utf-8')
                    self.assertEqual(self.lint(*mode, 'main.em')['findings'], [])
        # Copies in different namespaces are different variables and types.
        for header in ('int32 x;', 'struct S { int32 x; };'):
            part.write_text(header + '\n', encoding='utf-8')
            for main in ('namespace A {\n#include "part.em"\n}\nnamespace B {\n#include "part.em"\n}\n',
                         '#include "part.em"\nnamespace B {\n#include "part.em"\n}\n',
                         'namespace A {\nnamespace B {\n#include "part.em"\n}\n}\nnamespace B {\n#include "part.em"\n}\n'):
                (self.work / 'main.em').write_text(main, encoding='utf-8')
                for mode in MODES:
                    with self.subTest(header=header, main=main, mode=mode):
                        self.lint(*mode, 'main.em')
            (self.work / 'main.em').write_text('namespace A {\n#include "part.em"\n#include "part.em"\n}\n', encoding='utf-8')
            with self.subTest(header=header, same_namespace=True):
                self.lint('main.em', error='redeclared')

    def test_unsupported_literal_prefixes(self):
        for literal in ('u8"a"', 'U"a"', "u'a'", 'u8R"(a)"', 'UR"(a)"'):
            prefix = literal[:literal.index(literal[-1])]
            source = 'void f(){auto s=' + literal + ';}'
            for mode in MODES:
                with self.subTest(literal=literal, mode=mode):
                    report = self.lint(*mode, source=source, error='stmt')
                    self.assertEqual(len(report['diagnostics']), 1, report['diagnostics'])
                    self.assertIn(f'`{prefix}`', report['findings'][0]['message'])
                    self.assertIn('prefix is not supported', report['findings'][0]['message'])
        for mode in MODES:
            self.lint(*mode, source='void f(){auto s=L"a"; auto r=LR"(a)"; auto q=R"(a)"; auto c=L\'a\';}')
            self.lint(*mode, source='#define u "pre"\nvoid f(){ std::string s = u"a"; }')
        finding, = self.lint('--deep', '--skip', 'stmt', source='void f(){auto s=U"a";}', error='undeclared')['findings']
        self.assertEqual(finding['message'], "undefined symbol 'U'")
        finding, = self.lint('--deep', source='void f(){auto s=UTF"a";}', error='undeclared')['findings']
        self.assertEqual(finding['message'], "undefined symbol 'UTF'")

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
        result = self.cli("--quiet", "-", stdin=source, rules=("undeclared",))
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
        result = self.cli("--diagnostics", "--quiet", "-", stdin=source, rules=("undeclared",))
        self.assertIn("warning [low confidence]: undeclared:", result.stderr)
        for mode in ("--deep", "--d"):
            result = self.cli(mode, "--quiet", "-", stdin=source, code=1, rules=("undeclared",))
            self.assertIn("error [medium confidence]: undeclared:", result.stdout)
            self.assertEqual(len(result.stdout.splitlines()), 1)
        for option in ("--dee", "--di"):
            self.lint(option, source=source, problem=option)

    def test_main_em_fallback_only_for_lint_input(self):
        self.lint(problem="choose one input")
        (self.work / "main.em").write_text("void demo() { println(); }\n", encoding="utf-8")
        self.assertIn("api-arity:", self.cli(code=1, rules=("api-arity",)).stdout)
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

    def test_routine_arity(self):
        self.check_pair('void f(){ register_routine(1); }', 'void f(){ register_routine(1, 0); }', 'api-arity', 1)
        self.check_pair('void f(){ unregister_routine(); }', 'void f(){ unregister_routine(1); }', 'api-arity', 1)

    def test_list_api(self):
        listing = self.cli("--list-api", "--json")
        self.assertEqual(listing.stderr, "")
        api = json.loads(listing.stdout)
        for kind in ("free", "members"):
            self.assertEqual(api["totals"][kind], len(api[kind]))
        self.assertEqual(api["free"]["println"], [[1, 1]])
        self.assertEqual(api["free"]["register_routine"], [[2, 2]])
        self.assertEqual(api["free"]["unregister_routine"], [[1, 1]])
        self.assertEqual(api["members"]["std::vector.push_back"], [[1, 1]])
        self.assertIn("std::vector.push_back", self.cli("--list-api").stdout)

    def test_documented_host_names(self):
        # All of it compiles; 0.2.0 reported every call as undefined under --deep.
        source = '''void f(){
    zydis_req_t r;
    zydis_builder_t b;
    std::vector<uint8> nops = zydis_nop_fill(4);
    std::vector<uint8> abs_bytes = zydis_encode_absolute(r, 0x1000);
    zydis_req_t back = zydis_decoded_to_request(nops, 0);
    std::vector<std::string> text = zydis_disasm(nops, 0);
    std::string mn = zydis_mnemonic_to_string(1);
    std::string rg = zydis_register_to_string(1);
    push_bytes(b, nops);
    frame_t fr = create_frame("f", vec2(0.0, 0.0), vec2(1.0, 1.0), layer_t());
}
'''
        for mode in MODES:
            with self.subTest(mode=mode):
                self.lint(*mode, source=source)
        self.undeclared(source.replace('zydis_nop_fill(', 'zydis_nop_fil('), [(4, "undefined function 'zydis_nop_fil'")])
        self.undeclared(source.replace('layer_t()', 'layer_x()'), [(11, "undefined function 'layer_x'")])

    def test_host_arity_catalog(self):
        # Compile-only probes confirm every count. Counts are sets: cpu_t.start takes 2 or 4, never 3.
        source = '''int64 hook(int64 address) {
    cpu_t active = cpu_active();
    return 1;
}
void f(){
    cpu_t cpu = cpu_create();
    uc_prot p = prot_or(uc_prot::read, uc_prot::exec);
    cpu.mem_map(0x10000, 0x1000, p);
    zydis_req_t request;
    request.set_operand_count(2);
    std::vector<uint8> code = zydis_encode(request);
    int64 rc = cpu.start(0x10000, 0x10000 + code.size(), 1000, 0);
    int64 rc2 = cpu.start(0x1000, 0x2000);
    proc_t process = ref_process("notepad.exe");
    cpu_t other = cpu_create_process(process, false);
    int32 v = process.r32(process.base_address() + 0x3C);
    uint32 w = process.__rvm<uint32>(0);
    udp_t u = udp_create();
    u.close();
    ws_t s = ws_connect("ws://127.0.0.1/", 1);
    s.recv();
    bool e = set_thread_priority(highest);
}
'''
        for old, new, line in (('cpu_active()', 'cpu_active(0)', 2), ('cpu_create();', 'cpu_create(1);', 6),
                               ('uc_prot::exec)', 'uc_prot::exec, uc_prot::read)', 7), ('0x1000, p)', '0x1000)', 8),
                               ('zydis_encode(request)', 'zydis_encode(request, 0)', 11),
                               ('0x2000)', '0x2000, 0)', 13), ('process, false)', 'process)', 15),
                               ('r32(process.base_address() + 0x3C)', 'r32()', 16), ('u.close()', 'u.close(1)', 19),
                               # ws_t.close takes one argument where udp_t.close takes none.
                               ('s.recv()', 's.close()', 21), ('priority(highest)', 'priority()', 22)):
            with self.subTest(new=new):
                self.check_pair(source.replace(old, new), source, 'api-arity', line)
        self.lint('--deep', source='void f(){ int64 n = render::readback_get(1, 2); }', error='api-arity')
        # Template members reject a wrong count with `no method`, not an arity: no count is claimed (not exported).
        report = json.loads(self.cli('--json', '--deep', '-', stdin=source.replace('__rvm<uint32>(0)', '__rvm<uint32>()'),
                                     code=0).stdout)
        self.assertEqual(report['diagnostics'], [])
        # A user definition of a generic host name wins (not exported: the host overload set is not modelled).
        report = json.loads(self.cli('--json', '--deep', '-', code=0,
                                     stdin='int32 title(int32 a, int32 b){ return a; }\nvoid f(){ int32 n = title(1, 2); }\n').stdout)
        self.assertEqual(report['diagnostics'], [])

    def test_host_result_chain(self):
        # A documented result type makes `factory(...).method(...)` checkable.
        source = '''void f(){
    bool a = get_key_state(vk::f1).down();
    bool b = get_key_state(0x70).pressed_edge();
    bool c = get_key_state(0x70)
        .released_edge();
    bool d = http_get("http://127.0.0.1/", 1000).ok();
}
'''
        for old, new, line in (('down()', 'down(1)', 2), ('pressed_edge()', 'pressed()', 3),
                               ('.released_edge()', '.released_edge(1)', 5), ('.ok()', '.ok(1)', 6)):
            with self.subTest(new=new):
                self.check_pair(source.replace(old, new), source, 'api-arity', line)
        finding, = self.lint(source=source.replace('pressed_edge()', 'pressed()'), error='api-arity')['findings']
        self.assertEqual(finding['message'], 'no method `pressed()` on type `key_state_t`')
        for chain, message in (('ref_process("a.exe").r32()', 'proc_t.r32() expects 1 argument(s), got 0'),
                               ('cpu_create().mem_map(0, 1)', 'cpu_t.mem_map() expects 3 argument(s), got 2'),
                               ('load_sound("a.wav").play(0.5)', 'sound_t.play() expects 3 argument(s), got 1'),
                               ('create_menu().add_separator(1)', 'menu_t.add_separator() expects 0 argument(s), got 1'),
                               ('get_default_layer().promote_to_top(1)',
                                'layer_t.promote_to_top() expects 0 argument(s), got 1')):
            with self.subTest(chain=chain):
                finding, = self.lint('--deep', source='void f(){ ' + chain + '; }', error='api-arity')['findings']
                self.assertEqual(finding['message'], message)
        # A user function of the same name owns the call (not exported: redefining a host name is not compile-checked).
        shadow = ('struct K { bool down(int32 x){ return true; } };\nK get_key_state(int32 a){ K k; return k; }\n'
                  'void f(){ bool a = get_key_state(1).down(1); bool b = get_key_state(1).pressed(); }\n')
        self.assertEqual(json.loads(self.cli('--json', '--deep', '-', stdin=shadow).stdout)['diagnostics'], [])

    def test_multiline_attribute_list(self):
        call = ' extern uint32 ticks();\nvoid f(){ ticks(); }\n'
        for attribute in ('[[nodiscard,\n  dll("kernel32.dll", "GetTickCount")]]',
                          '[[dll("kernel32.dll",\n  "GetTickCount")]]',
                          '[[\n  nodiscard,\n  dll("kernel32.dll", "GetTickCount")\n]]'):
            for mode in MODES:
                with self.subTest(attribute=attribute, mode=mode):
                    self.lint(*mode, source=attribute + call)
        base = "undefined function 'ticks'"
        # Only `dll` binds the name, wherever the list breaks.
        self.undeclared('[[nodiscard,\n  deprecated("x")]]' + call, [(2, base), (3, base)])
        # `dll(` inside a wrapped string argument is not the attribute, and the attribute itself is not a call.
        self.undeclared('[[deprecated(\n  "use dll(x)")]]' + call, [(2, base), (3, base)])

    def test_scalar_member_access(self):
        # `a` cannot be called on `int32`, also in a discarded `if constexpr` arm outside a template.
        g = 'int32 g(int32 x) {\n    return x;\n}\n'
        for source, line in (('void f(){\n    int32 k = 1;\n    k.a();\n}\n', 3),
                             (g + 'void f(){\n    g(1).a();\n}\n', 5),
                             (g + 'void f(){\n    int32 k = 0;\n    k = g(1)\n        .a();\n}\n', 7),
                             ('void f(){\n    if constexpr (false) {\n        int32 k = 1;\n        k.a();\n    }\n}\n', 4),
                             ('void f(){\n    if constexpr (true) {\n    } else {\n        int32 k = 1;\n        k.a();\n    }\n}\n', 5)):
            with self.subTest(source=source):
                finding, = self.lint('--deep', source=source, error='inference')['findings']
                self.assertEqual((finding['line'], finding['message']), (line, 'no member `a` on type `int32`'))
                self.lint(source=source, warning='no member `a` on type `int32`')
        s = ('struct S {\n    int32 v;\n    int32 a() { return v; }\n};\n'
             'S h(int32 x) {\n    S s;\n    s.v = x;\n    return s;\n}\n')
        for source in (s + 'void f(){\n    int32 k = 0;\n    k = h(1)\n        .a();\n}\n',
                       s + 'void f(){\n    if constexpr (false) {\n        int32 k = h(1)\n            .a();\n    }\n}\n',
                       # The receiver depends on a template parameter; this compiles.
                       'template<typename T>\nint32 h2(T v) {\n    if constexpr (sizeof(T) == 8) {\n        return v.nope();\n'
                       '    }\n    return 0;\n}\nvoid f(){ int32 r = h2(1); }\n'):
            for mode in MODES:
                with self.subTest(source=source, mode=mode):
                    self.lint(*mode, source=source)

    def test_member_chain_in_argument_list(self):
        # A leading `.name(` inside an open argument list continues the argument (compiles).
        s = ('struct S {\n    int32 v;\n    S a() { return *this; }\n    int32 w() { return v; }\n};\n'
             'int32 g2(int32 a, int32 b) {\n    return a + b;\n}\n')
        for body in ('    int32 k = 0;\n    k = g2(\n        k, s.a()\n        .w());\n',
                     '    int32 k = g2(1, g2(\n        2, s.a()\n        .w()));\n',
                     '    int32 k = g2(1, s.a()\n        .w());\n'):
            for mode in MODES:
                with self.subTest(body=body, mode=mode):
                    self.lint(*mode, source=s + 'void f(S s){\n' + body + '}\n')
        # A missing `;` is still reported, and so is a declarator before `.a()` in a lambda body inside the list.
        source = s + 'void f(S s){\n    int32 k = g2(1, 2)\n    s.a();\n}\n'
        self.check_pair(source, source.replace('2)\n', '2);\n'), 'stmt', 11)
        source = (s + 'void f(S s){\n    int32 k = g2([](S s) {\n        S t\n        .a();\n        return 1;\n'
                  '    }(s), 1);\n}\n')
        self.check_pair(source, source.replace('S t\n        .a()', 'S t;\n        t.a()'), 'stmt', 12)

    def test_never_defined_shapes(self):
        # A paren-initialised array and a template reached only through an uncalled generic lambda compile.
        never = "function 'ticks' is declared at <stdin>:1 but never defined"
        template = 'uint32 ticks();\n\ntemplate<typename T>\nuint32 tt(T v) {\n    return ticks();\n}\n\n'
        for source in ('uint32 ticks();\n\nvoid f(){\n    int32 o = 2;\n    std::array<int32, 2> ticks(o);\n}\n',
                       template + 'void f() {\n    auto l = [](auto x) { return tt(x); };\n}\n'):
            with self.subTest(source=source):
                self.undeclared(source, [])
        # A direct call in an uncalled generic lambda is rejected; so is a template that
        # something else calls, and a `>` after a value rather than a type's argument list.
        self.undeclared('uint32 ticks();\n\nvoid f() {\n    auto l = [](auto x) { return ticks(); };\n}\n', [(4, never)])
        self.undeclared(template + 'void f() {\n    auto l = [](auto x) { return tt(x); };\n    uint32 r = tt(1);\n}\n',
                        [(5, never)])
        self.undeclared('uint32 ticks();\nint32 a = 1;\nint32 b = 2;\nvoid f(){\n    bool c = (a < b, 2 > ticks());\n}\n',
                        [(5, never)])

    def test_reopened_namespace(self):
        # Reopening a namespace, nested or with overloads split across blocks, compiles; the same definition in two
        # blocks, or twice in one, does not.
        for source in ('namespace A { int32 x; }\nnamespace A { int32 y; }\n\nvoid f(){ int32 s = A::x + A::y; }\n',
                       'namespace A { namespace B { int32 x; } }\nnamespace A { namespace B { int32 y; } }\n\n'
                       'void f(){ int32 s = A::B::x + A::B::y; }\n',
                       'namespace A { int32 f(int32 a) { return a; } }\nnamespace A { int32 f() { return 2; } }\n\n'
                       'void g(){ int32 s = A::f() + A::f(1); }\n',
                       'namespace A { int32 x; }\nnamespace B { int32 x; }\n'):
            for mode in MODES:
                with self.subTest(source=source, mode=mode):
                    self.lint(*mode, source=source)
        for source, line, message in (
                ('namespace A { int32 x; }\nnamespace A { int32 x; }\n\nvoid f(){ int32 s = A::x; }\n', 2,
                 'redefinition of x (first declared at <stdin>:1)'),
                ('namespace A { int32 f() { return 1; } }\nnamespace A { int32 f() { return 2; } }\n\n'
                 'void g(){ int32 s = A::f(); }\n', 2,
                 '`f` is already declared at <stdin>:1 with the same parameter types, so this declaration redeclares it'),
                ('namespace A { struct S { int32 a; }; }\nnamespace A { struct S { int32 b; }; }\n', 2,
                 "redefinition of struct/class 'S' (first declared at <stdin>:1)"),
                ('namespace A { int32 x; int32 x; }\n\nvoid f(){ int32 s = A::x; }\n', 1,
                 'redefinition of x (first declared at <stdin>:1)')):
            for mode in MODES:
                with self.subTest(source=source, mode=mode):
                    finding, = self.lint(*mode, source=source, error='redeclared')['findings']
                    self.assertEqual((finding['line'], finding['message']), (line, message))

    def test_unchecked_code_counts_and_types(self):
        # A discarded `if constexpr` arm and an uninstantiated template are not checked for argument counts or
        # types.
        f = 'int32 f(int32 a) {\n    return a;\n}\n\n'
        template = f + 'template<typename T>\nint32 h(T v) {\n    f(1, 2);\n    return 0;\n}\n'
        for source in (f + 'void g(){\n    if constexpr (false) {\n        f(1, 2);\n    }\n}\n',
                       'void g(){\n    if constexpr (false) {\n        int32 x = "s";\n    }\n}\n',
                       f + 'void g(){\n    if constexpr (true) {\n    } else {\n        f(1, 2);\n    }\n}\n',
                       f + 'template<typename T>\nint32 h(T v) {\n    if constexpr (false) {\n        f(1, 2);\n    }\n'
                       '    return 0;\n}\nvoid g(){ int32 r = h(1); }\n',
                       template):
            for mode in MODES:
                with self.subTest(source=source, mode=mode):
                    self.lint(*mode, source=source)
        # Live code is checked: a `true` arm, a `constexpr bool` that is true, an instantiated template, and a call
        # after a discarded arm.
        for source, rule, line in (
                (f + 'void g(){\n    if constexpr (true) {\n        f(1, 2);\n    }\n}\n', 'arity', 7),
                ('void g(){\n    if constexpr (true) {\n        int32 x1 = "s";\n    }\n}\n', 'type-literal', 3),
                (f + 'constexpr bool K = true;\nvoid g(){\n    if constexpr (K) {\n        f(1, 2);\n    }\n}\n', 'arity', 8),
                (template + 'void g(){ int32 r = h(1); }\n', 'arity', 7),
                (f + 'void g(){\n    if constexpr (false) {\n        f(1);\n    }\n    f(1, 2);\n}\n', 'arity', 9),
                (f + 'void g(){\n    if constexpr (false) {\n    } else if constexpr (true) {\n        f(1, 2);\n    }\n}\n',
                 'arity', 8)):
            for mode in MODES:
                with self.subTest(source=source, mode=mode):
                    finding, = self.lint(*mode, source=source, error=rule)['findings']
                    self.assertEqual(finding['line'], line)
        # Unknown names stay errors in both.
        for source, line in (('void g(){\n    if constexpr (false) {\n        undefined_call();\n    }\n}\n', 3),
                             ('template<typename T>\nint32 h(T v) {\n    undefined_call();\n    return 0;\n}\n', 3)):
            with self.subTest(source=source):
                self.undeclared(source, [(line, "undefined function 'undefined_call'")])

    def test_live_constexpr_arm_prototype(self):
        # A live `if constexpr` arm is ordinary code, so a never-defined prototype called there is rejected; in a
        # discarded arm it compiles.
        never = "function 'ticks' is declared at <stdin>:1 but never defined"
        p = 'uint32 ticks();\n\n'
        for source, line in ((p + 'void f(){\n    if constexpr (true) {\n        ticks();\n    }\n}\n', 5),
                             (p + 'void f(){\n    if constexpr (false) {\n    } else {\n        ticks();\n    }\n}\n', 6),
                             (p + 'constexpr bool K = true;\nvoid f(){\n    if constexpr (K) {\n        ticks();\n    }\n}\n',
                              6),
                             # Outside a template a non-literal condition
                             # is checked on both arms; the compiler rejects the live one (`(5:9)`, the else of `== 8`).
                             (p + 'void f(){\n    if constexpr (sizeof(int32) == 4) {\n        ticks();\n    }\n}\n', 5),
                             (p + 'void f(){\n    if constexpr (sizeof(int32) == 8) {\n    } else {\n        ticks();\n'
                              '    }\n}\n', 6)):
            with self.subTest(source=source):
                self.undeclared(source, [(line, never)])
        for source in (p + 'void f(){\n    if constexpr (false) {\n        ticks();\n    }\n}\n',
                       p + 'void f(){\n    if constexpr (true) {\n    } else {\n        ticks();\n    }\n}\n',
                       p + 'void f(){\n    if constexpr (false) {\n        if constexpr (true) {\n            ticks();\n'
                       '        }\n    }\n}\n',
                       p + 'template<typename T>\nvoid f(T t){\n    if constexpr (true) {\n        ticks();\n    }\n}\n'):
            with self.subTest(source=source):
                self.undeclared(source, [])
        # The compiler rejects this instantiated `sizeof(T) == 4` arm, but `sizeof` beside a template turns the check
        # off for the file.
        self.known_miss(p + 'template<typename T>\nvoid f(T t){\n    if constexpr (sizeof(T) == 4) {\n        ticks();\n'
                        '    }\n}\nvoid g(){ f(1); }\n')
        # A `constexpr bool` inside a function says nothing about a template parameter of its name.
        f = 'int32 f(int32 a) {\n    return a;\n}\n\n'
        self.rejected('arity', (f + 'void a(){\n    constexpr bool K = false;\n}\ntemplate<bool K>\nvoid g(){\n'
                                '    if constexpr (K) {\n        f(1, 2);\n    }\n}\nvoid h(){\n    g<true>();\n}\n', 11,
                                'f() expects 1 argument(s), got 2 (declared at <stdin>:1)'))
        self.accepted(f + 'constexpr bool K = false;\nvoid g(){\n    if constexpr (K) {\n        f(1, 2);\n    }\n}\n')
        # A plain extern used where the compiler evaluates nothing needs no definition, as for a prototype.
        x = 'extern uint32 ticks();\n\n'
        for source in (x + 'void f(){\n    if constexpr (false) {\n        ticks();\n    }\n}\n',
                       x + 'template<typename T>\nvoid f(T t){\n    ticks();\n}\n',
                       x + 'void f(){\n    uint64 n = sizeof(ticks());\n}\n'):
            with self.subTest(source=source):
                self.undeclared(source, [])
        self.undeclared(x + 'template<typename T>\nvoid f(T t){\n    ticks();\n}\nvoid g(){ f(1); }\n', [(5, never)])

    def test_method_prototype_never_defined(self):
        # A call of an in-class prototype nothing defines is rejected from anywhere; advisory, as a host may register
        # it. The message names the prototype's line.
        never = "method 'S::m' is declared at <stdin>:2 but never defined"
        s = 'struct S {\n    int32 m();\n};\n\n'
        for source, line in ((s + 'int64 main() {\n    S s;\n    int32 v = s.m();\n    return 0;\n}\n', 7),
                             ('struct S {\n    int32 m();\n    int32 n() { return m(); }\n};\n', 3),
                             ('struct S {\n    int32 m() const;\n    int32 n() { return this->m(); }\n};\n', 3),
                             (s + 'void f(S s) {\n    s.m();\n}\n', 6),
                             # Lookup picks the receiver's own `S::m` whatever its base or
                             # derived types are; a static method called `S::m()`.
                             (s + 'struct D : S {\n    int32 m() { return 2; }\n};\nvoid f(S s) {\n    s.m();\n}\n', 9),
                             ('struct S {\n    static int32 m();\n};\nvoid f() {\n    S::m();\n}\n', 5)):
            with self.subTest(source=source):
                self.undeclared(source, [(line, never)])
        self.undeclared('struct B {\n    int32 m() { return 1; }\n};\nstruct S : B {\n    int32 m();\n};\n'
                        'void f(S s) {\n    s.m();\n}\n', [(8, never.replace(':2 ', ':5 '))])
        # A class template names the instantiation, as the compiler does (`S<int32>::m is declared but never defined`).
        self.undeclared('template<typename T>\nstruct S {\n    int32 m();\n};\nvoid f(S<int32> s) {\n    s.m();\n}\n',
                        [(6, "method 'S<int32>::m' is declared at <stdin>:3 but never defined")])
        # Uncalled, defined out of class before or after the call.
        call = 'void f(S s) {\n    s.m();\n}\n'
        for source in (s, s + 'int32 S::m() {\n    return 1;\n}\n' + call, s + call + 'int32 S::m() {\n    return 1;\n}\n',
                       'struct S {\n    static int32 m();\n};\nint32 S::m() {\n    return 1;\n}\nvoid f() {\n    S::m();\n}\n',
                       'template<typename T>\nstruct S {\n    int32 m();\n};\ntemplate<typename T>\nint32 S<T>::m() {\n'
                       '    return 1;\n}\nvoid f(S<int32> s) {\n    s.m();\n}\n',
                       # The derived type's own definition is what `d.m()` calls.
                       s + 'struct D : S {\n    int32 m() { return 2; }\n};\nvoid f(D d) {\n    d.m();\n}\n',
                       # An unevaluated operand needs no definition.
                       s + 'void f(S s) {\n    decltype(s.m()) v = 0;\n}\n', s + 'void f(S s) {\n    uint64 n = sizeof(s.m());\n}\n',
                       # Not claimed: an overload set (also through `using B::m;`), a local of the same name, another
                       # type's method.
                       'struct S {\n    int32 m();\n    int32 m(int32 a) { return a; }\n};\nvoid f(S s) {\n    s.m(1);\n}\n',
                       'struct B {\n    int32 m(int32 a) { return a; }\n};\nstruct S : B {\n    using B::m;\n    int32 m();\n};\n'
                       'void f(S s) {\n    s.m(1);\n}\n',
                       'struct S {\n    int32 m();\n    int32 n() { auto m = []() { return 1; }; return m(); }\n};\n',
                       s + 'struct T {\n    int32 m() { return 1; }\n};\nvoid f(T t) {\n    t.m();\n}\n'):
            with self.subTest(source=source):
                self.undeclared(source, [])

    def test_loop_and_switch_fallthrough(self):
        # The compiler evaluates only literal loop conditions; a switch completes without `default`.
        message = 'control reaches the end of `f` without a `return`, and it returns a value'
        f = 'int32 f(int32 x) {\n'
        for body in ('    while (x) {\n        return 1;\n    }\n',
                     '    while (true) {\n        break;\n    }\n',
                     '    while (true) {\n        if (x) break;\n        return 1;\n    }\n',
                     '    switch (x) {\n    case 0: return 1;\n    case 1: return 2;\n    }\n',
                     '    switch (x) {\n    case 0: return 1;\n    default: break;\n    }\n',
                     # A for with a real condition, and while
                     # conditions that are not the literal `true`/`1`, may end the loop.
                     '    for (int32 i = 0; i < x; i++) {\n        return 1;\n    }\n',
                     '    for (int32 i = 0; i < x; ++i) {\n        return i;\n    }\n',
                     '    while (!false) {\n        return 1;\n    }\n', '    while (1 == 1) {\n        return 1;\n    }\n'):
            self.rejected('return', (f + body + '}\n', 1, message))
        for source in ('enum class E { a, b };\n\nint32 f(E e) {\n    switch (e) {\n    case E::a: return 1;\n'
                       '    case E::b: return 2;\n    }\n}\n',
                       'constexpr bool K = true;\n\nint32 f() {\n    while (K) {\n        return 1;\n    }\n}\n'):
            self.rejected('return', (source, 3, message))
        for body in ('    while (true) {\n        return 1;\n    }\n', '    while (1) {\n        return 1;\n    }\n',
                     '    for (;;) {\n    }\n', '    for (; true;) {\n    }\n', '    do {\n    } while (true);\n',
                     '    do {\n        return 1;\n    } while (x);\n',
                     # A break of an inner loop or switch does not leave the infinite loop.
                     '    while (true) {\n        for (;;) {\n            break;\n        }\n    }\n',
                     '    while (true) {\n        switch (x) {\n        case 1: break;\n        }\n    }\n',
                     '    switch (x) {\n    case 0: return 1;\n    default: return 2;\n    }\n',
                     '    switch (x) {\n    default: return 0;\n    case 1: return 1;\n    }\n',
                     '    switch (x) {\n    case 0: x++;\n    default: return 2;\n    }\n',
                     '    throw std::runtime_error("x");\n',
                     '    try {\n        return 1;\n    } catch (...) {\n        return 2;\n    }\n',
                     '    if constexpr (true) {\n        return 1;\n    }\n',
                     '    while (x) {\n        x--;\n    }\n    return 1;\n',
                     '    for (int32 i = 0; i < x; i++) {\n    }\n    return 1;\n'):
            for mode in MODES:
                with self.subTest(body=body, mode=mode):
                    self.lint(*mode, source=f + body + '}\n')

    def test_discarded_arm_member_shapes(self):
        # A discarded arm rejects member access only directly on a variable declared with a scalar
        # type or `auto k = <literal>`; every other receiver compiles there.
        g = 'struct S {\n    int32 v;\n};\nint32 f(int32 x) {\n    return x;\n}\n\n'
        arm = lambda body: g + 'void g(S s) {\n    if constexpr (false) {\n' + body + '    }\n}\n'
        for source in (arm('        f(1).a();\n'), arm('        s.v.a();\n'), arm('        auto k = f(1);\n        k.a();\n'),
                       arm('        int32 k = 1;\n        auto j = k;\n        j.a();\n'),
                       arm('        int32 z = f(1).fld;\n'),
                       g + 'void g(S s) {\n    if constexpr (true) {\n    } else {\n        f(1).a();\n    }\n}\n'):
            for mode in MODES:
                with self.subTest(source=source, mode=mode):
                    self.lint(*mode, source=source)
        for source, line in ((arm('        int32 k = 1;\n        k.a();\n'), 11),
                             (arm('        auto k = 1;\n        k.a();\n'), 11),
                             (g + 'void g() {\n    f(1).a();\n}\n', 9)):
            with self.subTest(source=source):
                finding, = self.lint('--deep', source=source, error='inference')['findings']
                self.assertEqual((finding['line'], finding['message']), (line, 'no member `a` on type `int32`'))

    def test_unchecked_code_stays_narrow(self):
        # Only an uncalled generic lambda, a literal `true`/`false` condition (optionally
        # parenthesised, or a `constexpr bool` set to one) and lines wholly inside the discarded arm skip counts.
        f = 'int32 f(int32 a) {\n    return a;\n}\n\n'
        template = 'int32 f(int32 a) { return a; }\ntemplate<typename T>\nint32 h(T v) {\n    f(1, 2);\n    return 0;\n}\n'
        arm = lambda cond, pre='': f + pre + 'void g() {\n    if constexpr (' + cond + ') {\n        f(1, 2);\n    }\n}\n'
        for source, line in ((template + 'void g(){\n    auto l = [](auto x) { return h(x); };\n    int32 r = l(1);\n}\n', 4),
                             (arm('sizeof(int32) == 4'), 7), (arm('!false'), 7), (arm('(true)'), 7),
                             (arm('N == 1', 'constexpr int32 N = 1;\n'), 8),
                             (arm('K', 'constexpr bool K = !false;\n'), 8),
                             (f + 'void g() {\n    if constexpr (true) { f(1, 2); } else { }\n}\n', 6),
                             (f + 'void g() {\n    if constexpr (false) { } f(1, 2);\n}\n', 6)):
            for mode in MODES:
                with self.subTest(source=source, mode=mode):
                    finding, = self.lint(*mode, source=source, error='arity')['findings']
                    self.assertEqual(finding['line'], line)
        for source in (template + 'void g(){\n    auto l = [](auto x) { return h(x); };\n}\n',
                       arm('(false)'), arm('K', 'constexpr bool K = false;\n')):
            for mode in MODES:
                with self.subTest(source=source, mode=mode):
                    self.lint(*mode, source=source)
        # The same holds for the never-defined advisory; a local `std::array<..> ticks(o)` hides it in its block only.
        never = "function 'ticks' is declared at <stdin>:1 but never defined"
        self.undeclared('uint32 ticks();\n\ntemplate<typename T>\nuint32 tt(T v) {\n    return ticks();\n}\n\nvoid f() {\n'
                        '    auto l = [](auto x) { return tt(x); };\n    uint32 r = l(1);\n}\n', [(5, never)])
        local = 'uint32 ticks();\n\nvoid a(){\n    int32 o = 2;\n    std::array<int32, 2> ticks(o);\n}\n'
        self.undeclared(local + 'void b(){\n    ticks();\n}\n', [(8, never)])
        self.undeclared(local, [])

    def test_inheritance_lookup(self):
        # A member reached through two non-virtual bases is ambiguous when used; qualified access, hiding,
        # virtual bases and a full specialisation as a base compile.
        b = 'struct B {\n    int32 v;\n    int32 get() { return v; }\n};\n'
        diamond = b + 'struct L : B {};\nstruct R : B {};\nstruct D : L, R {};\n\n'
        virtual = b + 'struct L : virtual B {};\nstruct R : virtual B {};\nstruct D : L, R {};\n\n'
        spec = 'template<typename T>\nstruct A {\n    int32 x;\n};\n\ntemplate<>\nstruct A<int32> {\n    int32 y;\n};\n\n'
        self.rejected(
                'member',
                (diamond + 'void f() {\n    D d;\n    d.v = 1;\n}\n', 11,
                 '`d.v` is ambiguous - `v` is reachable through both `L` and `R`'),
                (diamond + 'void f() {\n    D d;\n    int32 x = d.get();\n}\n', 11,
                 '`D.get()` is ambiguous - `get` is declared by both `L` and `R`'),
                ('struct L { int32 v; };\nstruct R { int32 v; };\nstruct D : L, R {};\n\nvoid f() {\n    D d;\n    d.v = 1;\n}\n',
                 7, '`d.v` is ambiguous - `v` is reachable through both `L` and `R`'),
                (b + 'struct L : B {};\nstruct R : B {};\nstruct D : L, R {\n    int32 m() { return v; }\n};\n', 8,
                 '`this->v` is ambiguous - `v` is reachable through both `L` and `R`'),
                (spec + 'struct D : A<int32> {};\n\nvoid f() {\n    D d;\n    d.x = 1;\n}\n', 15, 'no field `x` on type `D`'),
                (spec + 'void f() {\n    A<int32> a;\n    a.x = 1;\n}\n', 13, 'no field `x` on type `A<int32>`'))
        for source in (diamond + 'void f() {\n    D d;\n}\n', diamond + 'void f() {\n    D d;\n    d.L::v = 1;\n}\n',
                       diamond + 'void f() {\n    D d;\n    int32 x = d.L::get();\n}\n',
                       b + 'struct L : B {};\nstruct R : B {};\nstruct D : L, R {\n    int32 v;\n};\n\n'
                       'void f() {\n    D d;\n    d.v = 1;\n}\n',
                       b + 'struct L : B {};\nstruct R : B {};\nstruct D : L, R {\n    int32 m(int32 v) { return v; }\n};\n',
                       virtual + 'void f() {\n    D d;\n    d.v = 1;\n}\n',
                       virtual + 'void f() {\n    D d;\n    int32 x = d.get();\n}\n',
                       spec + 'struct D : A<int32> {};\n\nvoid f() {\n    D d;\n    d.y = 1;\n}\n',
                       spec + 'struct D : A<int64> {};\n\nvoid f() {\n    D d;\n    d.x = 1;\n}\n',
                       'struct A1 { int32 a; };\nstruct C1 { int32 c; };\nstruct D : A1, C1 {};\n\n'
                       'void f() {\n    D d;\n    d.a = 1;\n    d.c = 2;\n}\n',
                       # Inherited members of any type or arity (0.2.0 proved only numeric fields and nullary calls).
                       'struct B { std::string s; };\nstruct D : B {};\n\nvoid f() {\n    D d;\n    d.s = "a";\n}\n',
                       'struct B { int32 m(int32 a) { return a; } };\nstruct D : B {};\n\n'
                       'void f() {\n    D d;\n    int32 r = d.m(1);\n}\n',
                       'struct B { int32 a, b; };\nstruct D : B {};\n\nvoid f() {\n    D d;\n    d.b = 1;\n}\n',
                       # A field in one base and a method in the other: an assignment and a call compile.
                       'struct A { int32 size; };\nstruct C { int32 size() { return 1; } };\nstruct D : A, C {};\n'
                       'void f() {\n    D d;\n    d.size = 1;\n}\n'):
            for mode in MODES:
                with self.subTest(source=source, mode=mode):
                    self.lint(*mode, source=source)

    def test_local_used_before_declaration(self):
        # A local used above its declaration in the same block is `undefined symbol`; an outer name of the same spelling
        # is what is used instead.
        m, e = 'int64 main() {\n', '    return 0;\n}\n'
        g = 'int32 g(int32 a) {\n    return a;\n}\n\n'
        for source, line, later in ((m + '    zq_local = 1;\n    int32 zq_local = 0;\n' + e, 2, 3),
                                    (m + '    int32 zq_a = zq_b;\n    int32 zq_b = 1;\n' + e, 2, 3),
                                    (m + '    {\n        zq_c = 2;\n        int32 zq_c = 1;\n    }\n' + e, 3, 4)):
            name = 'zq_b' if 'zq_b' in source else 'zq_c' if 'zq_c' in source else 'zq_local'
            self.rejected('scope', (source, line, f"undefined symbol '{name}' - it is declared later in this block, at "
                                                  f"<stdin>:{later}"))
        for source in ('int32 zq_g = 1;\n\n' + m + '    zq_g = 2;\n    int32 zq_g = 0;\n' + e,
                       'int32 f() {\n    return gx;\n}\n\nint32 gx = 1;\n',
                       'int32 a = b;\nint32 b = 1;\n',
                       m + '    int32 r = later();\n' + e + 'int32 later() {\n    return 1;\n}\n',
                       'struct S {\n    int32 m() { return later_field + n(); }\n    int32 n() { return 1; }\n'
                       '    int32 later_field;\n};\n',
                       m + '    int32 zq = 1;\n    {\n        zq = 2;\n        int32 zq = 3;\n    }\n' + e,
                       'namespace N {\n    int32 zq_n = 1;\n    void f() {\n        zq_n = 2;\n        int32 zq_n = 0;\n    }\n}\n',
                       m + '    auto l = [](int32 zq_x) { return zq_x; };\n    int32 zq_x = 1;\n' + e,
                       m + '    for (int32 zq_i = 0; zq_i < 2; zq_i++) { }\n    int32 zq_i = 0;\n' + e,
                       # A condition declaration is in scope for its whole statement, else included.
                       g + 'void f() {\n    if (int32 v = g(1); v > 0) {\n        v = 2;\n    }\n    int32 v = 3;\n}\n',
                       g + 'void f() {\n    if (int32 w = g(2)) {\n    } else {\n        w = 3;\n    }\n    int32 w = 1;\n}\n',
                       g + 'void f() {\n    switch (int32 k = g(1); k) {\n    case 1: k = 2; break;\n    }\n    int32 k = 2;\n}\n',
                       g + 'void f() {\n    while (int32 n = g(0)) {\n        n = 1;\n    }\n    int32 n = 2;\n}\n',
                       # An outer name, here an enumerator, is what a use above a same-named local reads.
                       'enum Mode { idle, busy };\nvoid f() {\n    Mode md = idle;\n    int32 idle = 3;\n}\n'):
            for mode in MODES:
                with self.subTest(source=source, mode=mode):
                    self.lint(*mode, source=source)

    def test_unknown_lowercase_value(self):
        # An unknown lower-case name used as a value is `undefined symbol`; `normal` is a host enum value. Always a
        # warning, also under --deep: declarator recognition cannot be proven complete.
        f = 'int32 f(int32 a) {\n    return a;\n}\n\n'
        m, e = 'int64 main() {\n', '    return 0;\n}\n'
        for source, line, name in ((f + m + '    int32 y = f(missing_unique);\n' + e, 6, 'missing_unique'),
                                   ('int32 y = missing_unique;\n\n' + m + e, 1, 'missing_unique'),
                                   (m + '    missing_unique;\n' + e, 2, 'missing_unique'),
                                   (m + '    int32 y = missing_unique.size();\n' + e, 2, 'missing_unique'),
                                   (m + '    int64 k = x;\n' + e, 2, 'x')):
            with self.subTest(source=source):
                self.undeclared(source, [(line, f"undefined symbol '{name}'")], advisory=True)
        # A value name that is also called on its line keeps the 0.2.0 error for the call.
        self.undeclared(m + '    int32 y = missing_unique + missing_unique();\n' + e,
                        [(2, "undefined function 'missing_unique'")])
        # `inference` named an unknown return value before 0.3.0; only that diagnostic is kept (rule-ID stability).
        source = 'int32 h() {\n    return missing;\n}\n' + m + e
        for mode, expected in (('--deep', dict(error='inference')), (None, dict(warning='inference:'))):
            with self.subTest(mode=mode):
                report = self.lint(*filter(None, [mode]), source=source, **expected)
                self.assertEqual([(d['rule'], d['line'], d['message']) for d in report['diagnostics']],
                                 [('inference', 2, 'undeclared identifier `missing` in return expression')])
        g = 'int32 g(int32 a) {\n    return a;\n}\n'
        # Declarator shapes that compile: enumerators of a scoped enum, decltype, function
        # pointers, nested and dependent types, packs, declarators after a struct or enum body, `using enum`.
        for source in ('enum class Mode { fast, slow };\n' + m + e, 'enum class Mode : uint8 { fast, slow };\n' + m + e,
                       'enum class Mode { fast = 1, slow };\n' + m + e,
                       m + '    int32 a = 1;\n    decltype(a) b = a;\n    int32 c = b;\n' + e,
                       g + m + '    decltype(g(1)) v = 0;\n    int32 c = v;\n' + e,
                       'int32 (*handler)(int32) = nullptr;\n' + m + '    auto h = handler;\n' + e,
                       'int32 call(int32 (*cb)(int32)) {\n    return cb(1);\n}\n' + m + e,
                       m + '    std::map<std::string,int32> mp;\n    std::map<std::string,int32>::iterator it = mp.begin();\n'
                       '    auto x = it;\n' + e,
                       'template<typename T>\nstruct Outer { struct Inner { int32 v; }; };\n' + m
                       + '    Outer<int32>::Inner cell;\n    auto c = cell;\n' + e,
                       m + '    std::array<int32, sizeof(int32)> buf;\n    auto b = buf;\n' + e,
                       'template<typename T>\nvoid f(T t) {\n    typename T::value_type slot = t.front();\n    auto s = slot;\n}\n'
                       + m + e,
                       'template<typename... Ts>\nvoid f(Ts... rest) {\n    auto n = sizeof...(rest);\n}\n' + m + e,
                       'void g2() {}\ntemplate<typename... Ts>\nvoid f(Ts&&... args) {\n    g2(args...);\n}\n' + m + e,
                       m + '    auto s = [](auto... xs) { return (xs + ...); };\n' + e,
                       'struct { int32 x; } origin;\n' + m + '    int32 v = origin.x;\n' + e,
                       'struct Cfg { int32 a; } settings, *settings_ptr;\n' + m
                       + '    int32 v = settings.a;\n    auto p = settings_ptr;\n' + e,
                       'enum Mode { idle, busy } current_mode;\n' + m + '    auto md = current_mode;\n' + e,
                       'enum class Mode { idle, busy };\n' + m + '    using enum Mode;\n    Mode md = idle;\n' + e):
            with self.subTest(source=source):
                self.undeclared(source, [])
        for source in (m + '    int64 k = normal;\n' + e,
                       'struct B {\n    int32 fld;\n};\nstruct D : B {\n    int32 m() { return fld; }\n};\n' + m + e,
                       'enum E { red, green };\n' + m + '    int32 v = red;\n' + e,
                       m + '    auto l = [cap = 1]() { return cap; };\n' + e,
                       m + '    auto [first_b, second_b] = std::make_pair(1, 2);\n    int32 s = first_b;\n' + e,
                       m + '    if (int32 cv = 1) { int32 w = cv; }\n' + e,
                       'template<int32 n_param>\nint32 g() {\n    return n_param;\n}\n' + m + e,
                       '#define my_value 3\n' + m + '    int32 v = my_value;\n' + e,
                       'namespace N {\n    int32 nv = 1;\n    int32 g() { return nv; }\n}\n' + m + e,
                       'struct P { int32 px; int32 py; };\n' + m + '    P p = {.px = 1, .py = 2};\n' + e,
                       m + '    int64 p = 0;\n    void* h = null;\n' + e,
                       m + '    goto done;\ndone:\n' + e,
                       # Not judged: an import or `using namespace` may supply it.
                       'namespace N { int32 hidden_v = 1; }\nusing namespace N;\n' + m + '    int32 v = hidden_v;\n' + e):
            with self.subTest(source=source):
                self.undeclared(source, [])
        # Known miss: a file without `main` is a fragment whose globals may come from the file including it, so it
        # is not judged, though the compiler rejects it alone.
        self.known_miss('int32 g() {\n    return g_from_elsewhere + 1;\n}\n')

    def test_macro_before_quote(self):
        # With `#define u "pre"` the compiler reads `u"a"` as `"pre" "a"`; -E must
        # print that, or the flattened bundle is rejected. A function-like `u` or no macro leaves the prefix.
        source = '#define u "pre"\n\nint64 main() {\n    std::string s = u"a";\n    println(s);\n    return 0;\n}\n'
        flat = self.cli('-E', '-', stdin=source).stdout
        self.assertIn('std::string s = "pre" "a";', flat)
        self.assertNotIn('u"a"', flat)
        for mode in MODES:
            with self.subTest(mode=mode):
                self.lint(*mode, source=source)
                self.lint(*mode, source=flat)
        for define in ('#define u(x) x\n', ''):
            with self.subTest(define=define):
                broken = source.replace('#define u "pre"\n', define)
                self.assertIn('u"a"', self.cli('-E', '-', stdin=broken).stdout)
        finding, = self.lint(source=source.replace('#define u "pre"\n', ''), error='stmt')['findings']
        self.assertEqual(finding['message'], '`u` string prefix is not supported; Enma accepts only L and R')
        # `return u8"a";` is one prefix error, not also an `undeclared identifier `u8000``.
        report = self.lint('--deep', source='std::string f() {\n    return u8"a";\n}\n', error='stmt')
        self.assertEqual([(d['rule'], d['line']) for d in report['diagnostics']], [('stmt', 2)])

    def test_old_false_positives(self):
        # 0.2.0 false errors on code the compiler accepts.
        m = 'int64 main() {\n    return 0;\n}\n'
        a = 'struct A {\n    int32 v;\n};\n'
        for source in ('int32 f(int32 x) {\nagain:\n    if (x > 0) {\n        return x;\n    }\n    x++;\n    goto again;\n}\n' + m,
                       'template<typename T>\nconcept Addable = requires(T a, T b) {\n    a + b;\n};\n' + m,
                       'void f() {\n    alignas(8) int32 x = 1;\n}\n' + m,
                       'namespace util {\n    int32 depth = 1;\n}\nusing util::depth;\nint32 f() {\n    return depth;\n}\n' + m,
                       'namespace util {\n    int32 depth(int32 a) { return a; }\n}\nusing util::depth;\nint32 f() {\n'
                       '    return depth(1);\n}\n' + m,
                       a + 'using Base = A;\nstruct D : Base {};\nvoid f() {\n    D d;\n    d.v = 1;\n}\n' + m,
                       a + 'typedef A Base;\nstruct D : Base {};\nvoid f() {\n    D d;\n    d.v = 1;\n}\n' + m):
            for mode in MODES:
                with self.subTest(source=source, mode=mode):
                    self.lint(*mode, source=source)
        # An alias base is looked through, not trusted blindly.
        self.rejected('member', (a + 'using Base = A;\nstruct D : Base {};\nvoid f() {\n    D d;\n    d.w = 1;\n}\n' + m, 8,
                                 'no field `w` on type `D`'))

    def test_unreachable_break(self):
        # Only a `break` that control can reach leaves the loop or switch nearest around it, with or without braces.
        f, end = 'int64 f(int64 n) {\n', '}\n'
        switch = lambda cases: f + '    switch (n) {\n' + cases + '    }\n' + end
        self.accepted(
            switch('    case 0: return 2; break;\n    default: return 3;\n'),
            switch('    case 0: { return 1; } break;\n    default: return 3; break;\n'),
            switch('    case 0: if (n) return 1; else return 2; break;\n    default: return 3;\n'),
            switch('    case 0: return 1;\n    default: throw "x"; break;\n'),
            switch('    case 0:\n        switch (n) { case 1: return 1; default: return 2; }\n        break;\n'
                   '    default: return 3;\n'),
            switch('    case 0: while (true) { n++; } break;\n    default: return 3;\n'),
            f + '    while (true) { return n; break; }\n' + end,
            f + '    while (true) {\n        if (n > 3) { n = 0; continue; break; }\n        n++;\n    }\n' + end,
            f + '    for (;;)\n        switch (n) { case 0: return 1; default: n--; break; }\n' + end,
            f + '    for (;;) while (n > 0) { if (n == 1) break; n--; }\n' + end,
            f + '    while (true) for (int64 i = 0; i < n; i++) if (i > 2) break;\n' + end,
            f + '    if (n > 0)\n        for (;;) switch (n) { default: n--; break; }\n    else\n        return 2;\n' + end)
        message = 'control reaches the end of `f` without a `return`, and it returns a value'
        self.rejected('return', *((source, 1, message) for source in (
            switch('    case 0: n++; break;\n    default: return 3;\n'),
            switch('    case 0: if (n) return 1; break;\n    default: return 3;\n'),
            switch('    case 0:\n        switch (n) { case 1: return 1; default: break; }\n        break;\n'
                   '    default: return 3;\n'),
            f + '    while (true) { if (n > 3) break; n++; }\n' + end,
            f + '    for (;;)\n        if (n > 3) break;\n        else n++;\n' + end)))

    def test_main_may_end_without_return(self):
        # The compiler lets only the file-scope `main()` end without its `return`; an empty one is still wrong.
        loop = '{\n    for (int64 k = 0; k < 2; k++)\n        println("x");\n}\n'
        end = '\nint64 main() {\n    return 0;\n}\n'
        message = 'control reaches the end of `%s` without a `return`, and it returns a value'
        self.accepted('int64 main() ' + loop, 'std::string main() ' + loop, 'int64 main() {\n    println("x");\n}\n',
                      'struct S { int64 v; };\nint64 main() {\n    int64 n = 1;\n    if (n == 2)\n        return 1;\n}\n',
                      'int64 main() {\n    int64 n = 1;\n    switch (n) {\n    case 0: return 1;\n    default: break;\n    }\n}\n')
        self.rejected('return', ('int64 other() ' + loop + end, 1, message % 'other'),
                      ('namespace n {\nint64 main() ' + loop + '}\n' + end, 2, message % 'main'),
                      ('struct S {\nint64 main() ' + loop + '};\n' + end, 2, message % 'main'),
                      ('int64 main() {\n    return;\n}\n', 2, 'non-void function `main` must return a value'))

    def test_binding_is_not_a_use(self):
        # A name bound on its own - by a structured binding, a local prototype or function pointer, a lambda or a goto
        # label - is not a use of the same-named local declared below it.
        parse = '(int32, bool) parse(int32 a) {\n    return (a, true);\n}\n'
        self.accepted(
            'void f(std::map<int32, int32>& table) {\n    for (auto& [key, val] : table) {\n        val = key;\n    }\n'
            '    int32 key = 0;\n}\n',
            'void f(std::map<int32, int32>& table) {\n    int32 sum = 0;\n    for (auto& [key, val] : table)\n'
            '        sum += key;\n    int32 key = sum;\n}\n',
            parse + 'void f() {\n    if (auto [val, ok] = parse(1); ok) {\n        val = 2;\n    }\n    bool ok = false;\n}\n',
            'int32 helper(int32 depth) {\n    return depth;\n}\nvoid f() {\n    int32 helper(int32 depth);\n'
            '    int32 depth = 1;\n}\n',
            'void f() {\n    int32 (*cb)(int32 depth) = nullptr;\n    int32 depth = 1;\n}\n',
            'void f() {\n    auto l = [](int32 h) mutable noexcept -> int32 { return h; };\n    int32 h = l(1);\n}\n',
            'void f() {\n    auto l = [](int32 h) -> decltype(h) { return h; };\n    int32 h = l(1);\n}\n',
            'int64 f(int64 n) {\n    if (n > 0) goto done;\n    n++;\ndone:\n    int64 done = n;\n    return done;\n}\n')
        later = "undefined symbol '%s' - it is declared later in this block, at <stdin>:%d"
        self.rejected(
            'scope',
            ('void f(std::map<int32, int32>& table) {\n    int32 sum = key;\n    int32 key = 0;\n'
             '    for (auto& [k2, val] : table) {\n        val = k2;\n    }\n}\n', 2, later % ('key', 3)),
            ('int64 f(int64 n) {\n    if (n > 0) goto out;\n    n = done;\nout:\n    int64 done = n;\n    return done;\n}\n',
             3, later % ('done', 5)),
            ('void f() {\n    auto l = [](int32 h) mutable noexcept -> int32 { return h; };\n    int32 k = l(w);\n'
             '    int32 w = 1;\n}\n', 3, later % ('w', 4)))

    def test_scoped_enum_names(self):
        # `enum class A` declares `A`, not `class`.
        for word in ('class', 'struct'):
            pair = f'    enum {word} A {{ x1, x2 }};\n', f'    enum {word} B : uint8 {{ y1 }};\n'
            self.accepted(''.join(pair).replace('    ', ''), 'namespace n {\n' + ''.join(pair) + '}\n',
                          'namespace n {\n' + pair[0] + '}\nnamespace n {\n' + pair[1] + '}\n')
            twice = "redefinition of struct/class 'A' (first declared at <stdin>:%d)"
            again = pair[1].replace('B', 'A')
            self.rejected('redeclared', ((pair[0] + again).replace('    ', ''), 2, twice % 1),
                          ('namespace n {\n' + pair[0] + '}\nnamespace n {\n' + again + '}\n', 5, twice % 2))

    def test_repeated_declarations(self):
        # A prototype and a forward declaration may repeat; a definition, and an alias of another type, may not.
        c = 'struct C {\n    int32 v;\n    C(int32 a) { v = a; }\n};\n'
        self.accepted(
            'int32 g(int32 a);\nint32 g(int32 b);\nint32 g(int32 a) { return a; }\n',
            'namespace n {\n    int32 g(int32 a);\n    int32 g(int32 a);\n    int32 g(int32 a) { return a; }\n}\n',
            'struct Node;\nstruct Node;\nstruct Node { int32 v; };\n', 'class Node;\nclass Node { public: int32 v; };\n',
            'namespace n {\n    struct Node;\n    struct Node { int32 v; };\n}\n',
            'using t = int32;\nusing t = int32;\n', 'using a = int32;\nusing t = int32;\nusing t = a;\n',
            'namespace n {\n    using t = int32;\n}\nnamespace m {\n    using t = float32;\n}\n',
            c + 'namespace n {\n    C c(1);\n}\nnamespace m {\n    C c(2);\n}\n')
        first = ' (first declared at <stdin>:%d)'
        self.rejected(
            'redeclared',
            ('struct Node;\nstruct Node { int32 v; };\nstruct Node { int32 v; };\n', 3,
             "redefinition of struct/class 'Node'" + first % 2),
            ('int32 g(int32 a);\nfloat32 g(int32 a);\nint32 g(int32 a) { return a; }\n', 2,
             '`g` is already declared at <stdin>:1 with the same parameter types, so this declaration redeclares it'),
            ('using t = int32;\nusing t = float32;\n', 2,
             "redefinition of struct/class 't'" + first % 1),
            ('namespace n {\n    using t = int32;\n}\nnamespace n {\n    using t = float32;\n}\n', 5,
             "redefinition of struct/class 't'" + first % 2),
            (c + 'namespace n {\n    C c(1);\n}\nnamespace n {\n    C c(2);\n}\n', 9, 'redefinition of c' + first % 6))
        # The same prototype in two headers.
        for name in ('a.em', 'b.em'):
            (self.work / name).write_text('#pragma once\nint32 g(int32 a);\nstruct Node;\n', encoding='utf-8')
        (self.work / 'main.em').write_text('#include "a.em"\n#include "b.em"\nstruct Node { int32 v; };\n'
                                           'int32 g(int32 a) { return a; }\n', encoding='utf-8')
        for mode in MODES:
            with self.subTest(headers=True, mode=mode):
                self.lint(*mode, 'main.em')

    def test_local_hides_ambiguous_member(self):
        b = 'struct L { int32 v; };\nstruct R { int32 v; };\nstruct D : L, R {\n    int32 m(std::vector<int32> xs, L* u) {\n'
        method = lambda body: b + '        ' + body + '\n    }\n};\n'
        self.accepted(*map(method, (
            'auto v = 5; return v;', 'int32 a = 1, v = 2; return v;', 'int32 s = 0; for (auto v : xs) s += v; return s;',
            'int32 k = 1; const auto &v = k; return v;', 'auto [v, w] = std::make_pair(1, 2); return v;',
            'L *v = u; return v->v;', 'int32 k = 1; auto l = [v = k]() { return v; }; return l();',
            'auto l = [](auto v) { return v; }; return l(1);', 'auto v = [](int32 n) { return n; }; return v(1);')))
        self.rejected('member', *((method(body), 5, '`this->v` is ambiguous - `v` is reachable through both `L` and `R`')
                                  for body in ('return v;', 'auto w = v; return w;', 'return this->v;')))

    def test_inherited_member_lookup(self):
        # One fully read base decides: its signature is checked, its defaults, overloads and fields are respected.
        b = ('struct B {\n    int32 n;\n    int32 (*cb)(int32);\n    int32 step(int32 k) { return k; }\n'
             '    int32 opt(int32 k = 1) { return k; }\n    int32 two(int32 a) { return a; }\n'
             '    int32 two(int32 a, int32 b) { return a + b; }\n    int32 flag(bool k) { return 1; }\n'
             '    int32 text(std::string k) { return 1; }\n};\nstruct D : B {};\n')
        use = lambda body: b + 'void f(D d) {\n    ' + body + '\n}\n'
        w = 'struct W { int32 id; int32 go(int32 k = 0) { return k; } };\n'
        t = 'template<typename T>\nstruct A { T id; };\n'
        call = 'struct D : %s {};\nvoid f(D d) {\n    d.id = 1;\n}\n'
        self.accepted(
            use('d.step(1);'), use('d.opt(); d.opt(2);'), use('d.two(1); d.two(1, 2);'), use('d.cb(1);'),
            use('d.flag("a");'), use('d.text("a");'), use('d.step(d.n);'),
            'namespace ns {\n    ' + w + '}\n' + call % 'ns::W', 'namespace ns {\n    ' + w + '}\nusing NW = ns::W;\n' + call % 'NW',
            t + 'using AI = A<int32>;\n' + call % 'AI', w + 'using W1 = W;\nusing W2 = W1;\n' + call % 'W2')
        self.rejected(
            'member',
            (use('d.step(1, 2, 3);'), 13, 'D.step() expects 1 argument(s), got 3 (declared at <stdin>:4)'),
            (use('d.step();'), 13, 'D.step() expects 1 argument(s), got 0 (declared at <stdin>:4)'),
            (use('d.opt(1, 2);'), 13, 'D.opt() expects 0 to 1 argument(s), got 2 (declared at <stdin>:5)'),
            (use('d.step("s");'), 13,
             'D.step() arg 1: cannot pass a string literal where `int32` is expected (declared at <stdin>:4)'),
            (use('d.text(5);'), 13,
             'D.text() arg 1: cannot pass a number where `std::string` is expected (declared at <stdin>:9)'),
            (use('d.nope();'), 13, 'no method `nope()` on type `D`'),
            (w + 'using W1 = W;\nusing W2 = W1;\n' + (call % 'W2').replace('d.id', 'd.ix'), 6, 'no field `ix` on type `D`'))

    def test_wrapped_receiver(self):
        s = ('struct S {\n    int32 x;\n    int32 y;\n    S() {}\n    int32 go() { return 1; }\n};\n'
             'int32 g(int32 a, int32 b) {\n    return a + b;\n}\nvoid f(S b, std::vector<S> v, std::vector<std::string> w) {\n')
        self.accepted(*(s + body + '}\n' for body in (
            '    int64 r = b\n        .x;\n', '    b\n        .go();\n', '    int64 n = w[0]\n        .size();\n',
            '    v[0]\n        .go();\n', '    int32 r = g(\n        b\n        .x,\n        b\n        .y);\n',
            '    if (b.x > 1)\n        b\n            .go();\n    else\n        b\n            .go();\n',
            '    int32 r = b.x > 1 ? b\n        .x : b\n        .y;\n')))
        self.rejected('stmt', *((s + body + '}\n', 12, 'expected ; got .') for body in (
            '    S t\n        .go();\n', '    static S t\n        .go();\n', '    int32 a = 1, t\n        .go();\n',
            '    std::vector<int32> k\n        .size();\n')))

    def test_east_const_declarators(self):
        m, e = 'int64 main() {\n', '    return 0;\n}\n'
        self.accepted(m + '    int64 const a = 4, b = a;\n    int64 c = b;\n' + e,
                      'int64 const a = 4, b = a;\n' + m + '    int64 c = b;\n' + e,
                      m + '    static int64 const a = 4, b = a;\n    int64 c = b;\n' + e)
        self.undeclared(m + '    int64 const a = 4, b = missing_one;\n    int64 c = b;\n' + e,
                        [(2, "undefined symbol 'missing_one'")], advisory=True)

    def test_unknown_value_once_per_file(self):
        # One missing global can be used hundreds of times; a call and an upper-case name still report every line.
        m, e = 'int64 main() {\n', '    return 0;\n}\n'
        uses = '    int32 a = missing_one;\n' + '    a = missing_one + 1;\n' * 3 + '    a = missing_two;\n'
        self.undeclared(m + uses + e, [(2, "undefined symbol 'missing_one' (3 more uses in this file)"),
                                       (6, "undefined symbol 'missing_two'")], advisory=True)
        self.undeclared(m + '    int32 a = MISSING_ONE;\n    a = MISSING_ONE;\n    missing_fn();\n    missing_fn();\n' + e,
                        [(2, "undefined symbol 'MISSING_ONE'"), (3, "undefined symbol 'MISSING_ONE'"),
                         (4, "undefined function 'missing_fn'"), (5, "undefined function 'missing_fn'")])

    def test_host_optional_arguments(self):
        # Counts the compiler accepts through default arguments and iterator overloads.
        v = ('    std::string s;\n    std::wstring ws;\n    std::string_view sv;\n    std::vector<int32> v;\n'
             '    std::list<int32> li;\n    std::map<int32, int32> m;\n    std::shared_ptr<int32> sp;\n')
        body = lambda *calls: 'void f() {\n' + v + ''.join(f'    {call};\n' for call in calls) + '}\n'
        self.accepted(
            body('s.assign("a")', 's.substr()', 's.find("ab", 0, 1)', 's.rfind("ab", 0, 1)', 's.find_first_not_of("ab", 0, 1)',
                 's.find_last_of("ab", 0, 1)', 's.find_last_not_of("ab", 0, 1)'),
            body('ws.append(ws, 0, 1)', 'ws.substr()', 'ws.insert(0, ws, 0, 1)'),
            body('sv.find("ab", 0, 1)', 'sv.rfind("ab", 0, 1)', 'sv.compare(0, 1, sv, 0)'),
            body('v.insert(v.begin(), 2, 5)', 'li.erase(li.begin(), li.end())', 'm.erase(m.begin(), m.end())', 'sp.reset()'),
            body('std::reverse(v.begin(), v.end())', 'std::find_if(v.begin(), v.end(), [](int32 a) { return a > 1; })',
                 'std::accumulate(v.begin(), v.end(), 1, [](int32 a, int32 b) { return a + b; })',
                 'std::binary_search(v.begin(), v.end(), 1, [](int32 a, int32 b) { return a < b; })'),
            'void f() {\n    std::string s = std::to_string(1).substr();\n    int64 n = std::to_string(1).find("a", 0, 1);\n}\n')
        self.rejected('api-arity', *((body(call), 9, message) for call, message in (
            ('s.substr(0, 1, 2)', 'std::string.substr() expects 0 to 2 argument(s), got 3'),
            ('s.find("a", 0, 1, 2)', 'std::string.find() expects 1 to 3 argument(s), got 4'),
            ('sv.compare(0, 1)', 'std::string_view.compare() has no API overload matching 2 argument(s); expected 1, 3 to 5'),
            ('v.insert(v.begin())', 'std::vector.insert() expects 2 to 3 argument(s), got 1'),
            ('m.erase()', 'std::map.erase() expects 1 to 2 argument(s), got 0'))))
        # The compiler has no such names.
        report = json.loads(self.cli('--list-api', '--json').stdout)
        listed = {*report['free'], *report['members']}
        self.assertIn('std::error_code.default_error_condition', listed)
        self.assertFalse(listed & {'render::color_from_rgba32', 'std::error_condition.default_error_condition'})

    def test_small_malformed_input_finishes(self):
        # cli() stops a run after 30 seconds; each of these ran for minutes, or never ended.
        for source, code in (('word         ' * 8 + ';\n', None), ('word  ' * 24 + '{ }\n', None),
                             (''.join(f'KEY_{n}   // comment\n' for n in range(12)) + ';\n', None)):
            for mode in MODES:
                with self.subTest(source=source[:30], mode=mode):
                    result = subprocess.run([sys.executable, '-I', '-S', '-B', 'em_lint.py', '--json', *mode, '-'],
                                            cwd=self.work, input=source, encoding='utf-8', capture_output=True, timeout=30)
                    self.assertIn(result.returncode, (0, 1), result.stderr)
                    self.assertIs(json.loads(result.stdout)['complete'], True)

        # Diamond on diamond: the number of paths to the first base doubles at every level.
        def diamond(levels):
            return 'struct A0 { int32 m; };\n' + ''.join(
                f'struct L{n} : A{n} {{}};\nstruct R{n} : A{n} {{}};\nstruct A{n + 1} : L{n}, R{n} {{}};\n'
                for n in range(levels)) + f'void f(A{levels} d) {{\n    d.m = 1;\n}}\n'

        ambiguous = '`d.m` is ambiguous - `m` is reachable through both `L%d` and `R%d`'
        self.rejected('member', (diamond(2), 9, ambiguous % (1, 1)))
        nested = 'int64 f(int64 x) {\n' + 'while (true) { if (x) break;\n' * 60 + '}' * 60 + '\n    return 1;\n}\n'
        # Not exported: the real compiler must never get these two, the diamond may hang it.
        for source, expected in ((diamond(40), [('member', 123, ambiguous % (39, 39))]), (nested, [])):
            for mode in MODES:
                with self.subTest(source=source[:30], mode=mode):
                    report = json.loads(self.cli('--json', *mode, '-', stdin=source, code=len(expected)).stdout)
                    self.assertEqual([(d['rule'], d['line'], d['message']) for d in report['diagnostics']], expected)

    def test_literal_for_bool_and_second_type(self):
        g = 'int32 g(bool b) {\n    return 1;\n}\n'
        nested = 'namespace x {\n    struct id_t { int32 v; };\n    void h(id_t a) {}\n}\n'
        late = 'struct id_t { float32 w; };\n'
        self.accepted(g + 'void f() {\n    g("a");\n}\n', nested + late + 'void f(id_t a) {}\n')
        self.rejected('call-type', (g + 'void f() {\n    std::string s = "a";\n    g(s);\n}\n', 6,
                                    "g() parameter 'b': no conversion from `std::string` to `bool`"))
        self.rejected('type-order', ('void f(id_t a) {}\n' + late, 1,
                                     '`id_t` is used before its declaration - a type is visible only below where it is '
                                     'declared, so declare it above this use (declared at <stdin>:2)'))

    def test_literal_zero_for_string(self):
        # A literal 0 is a null pointer constant and converts to std::string; no other number does.
        m = '\nint64 main() {\n    return 0;\n}\n'
        inherited = 'struct A { void text(%s s) { } };\nstruct D : A { };\nvoid g() {\n    D d;\n    d.text(%s);\n}\n' + m
        free = 'void text(std::string s) { }\nvoid g() {\n    text(%s);\n}\n' + m
        self.accepted(*(inherited % (kind, zero) for kind in ('std::string', 'const std::string&')
                        for zero in ('0', '0x0', '0L')),
                      *(free % zero for zero in ('0', '0x0', '0L', '(0)')),
                      'void f() {\n    std::string s = 0;\n}\n' + m, 'void f() { std::string s = 0; }\n' + m,
                      'std::string f() {\n    return 0;\n}\n' + m)
        for number, kind in (('1', 'int64'), ('-1', 'int64'), ('1.5', 'float64'), ('0.0', 'float64')):
            self.rejected('member', *((inherited % (want, number), 5, 'D.text() arg 1: cannot pass a number where '
                                       '`std::string` is expected (declared at <stdin>:1)')
                                      for want in ('std::string', 'const std::string&')))
            self.rejected('call-type', (free % number, 3,
                                        f"text() parameter 's': no conversion from `{kind}` to `std::string`"))
        self.rejected('call-type', (free % '-0', 3, "text() parameter 's': no conversion from `int64` to `std::string`"))
        self.rejected('type-literal', ('void f() {\n    std::string s = 1;\n}\n' + m, 2,
                                       'no viable conversion from `int64` to `std::string` - `s` is declared '
                                       '`std::string` and initialized from 1'))

    def test_noexcept_is_a_keyword(self):
        m = '\nint64 main() {\n    return 0;\n}\n'
        q = 'int64 q(int64 a) noexcept'
        self.accepted(*(source + m for source in (
            q + ';\n' + q + ' { return a; }\n', q + ';\n' + q + ';\n' + q + ' { return a; }\n',
            q + '(true);\n' + q + '(true);\n' + q + '(true) { return a; }\n',
            'namespace n { ' + q + '; }\nint64 n::q(int64 a) noexcept { return a; }\n',
            q + ' { return a; }\nvoid g() { int64 (*p)(int64) noexcept = q; }\n',
            'struct S { int64 v; int64 q() const noexcept; };\nint64 S::q() const noexcept { return v; }\n')))
        # Only the word itself is known.
        self.undeclared(q + ' { return a; }\nvoid g() { int64 k = noexcep; }\n' + m,
                        [(2, "undefined symbol 'noexcep'")], advisory=True)

    def test_return_type_spellings(self):
        # One return type may be written in several ways; two return types, or two definitions, are an error.
        m = '\nint64 main() {\n    return 0;\n}\n'
        ui = 'struct w_t { int64 b; };\nnamespace ui { struct w_t { int64 a; }; w_t make(int64 a)%s }\n'
        body = ' { w_t w; return w; }'
        later, parse = 'auto later(int64 a) -> int64', '(int64, bool) parse(int64 n%s) { return (n, true); }\n'
        self.accepted(*(source + m for source in (
            ui % ';' + 'namespace ui { ui::w_t make(int64 a); }\nnamespace ui { w_t make(int64 a)' + body + ' }\n',
            'namespace a { struct w_t { int64 v; }; namespace b { w_t make(int64 k); } }\n'
            'namespace a { namespace b { a::w_t make(int64 k); } }\n',
            f'{later};\n{later};\n{later} {{ return a; }}\n', later + ';\nint64 later(int64 a) { return a; }\n',
            'auto q(int64 a) noexcept -> int64;\nauto q(int64 a) noexcept -> int64;\n'
            'auto q(int64 a) noexcept -> int64 { return a; }\n',
            'const int64 lim(int64 a);\nint64 const lim(int64 a);\nconst int64 lim(int64 a) { return a; }\n',
            parse % '' + parse % ', int64 base', '(int64, bool) parse(int64 n);\n' + parse % '')))
        again = ('`%s` is already declared at <stdin>:%d with the same parameter types, so this declaration '
                 'redeclares it')
        self.rejected('redeclared', *((source + m, line, message) for source, line, message in (
            (f'{later} {{ return a; }}\n' * 2, 2, again % ('later', 1)),
            (later + ';\nauto later(int64 a) -> float64;\n', 2, again % ('later', 1)),
            ('auto f(int64 a = 1) -> int64;\nauto f(int64 a = 1) -> int64;\nauto f(int64 a) -> int64 { return a; }\n', 2,
             'default argument of `f` is specified again (first declared at <stdin>:1)'),
            (parse % '' * 2, 2, again % ('parse', 1)),
            (parse % '' + 'int64 parse(int64 n) { return n; }\n', 2, again % ('parse', 1)),
            (ui % ';' + 'namespace ui { ::w_t make(int64 a); }\n', 3, again % ('make', 2)),
            (ui % body + 'namespace ui { ui::w_t make(int64 a)' + body + ' }\n', 3, again % ('make', 2)),
            ('std::map<int64, int32> tab(int64 n);\nstd::map<int32, int64> tab(int64 n);\n', 2, again % ('tab', 1)),
            ('const int64 limit(int64 a);\nint64 limit(int64 a);\nint64 limit(int64 a) { return a; }\n', 2,
             again % ('limit', 1)))))

    def test_hidden_overload_and_ambiguous_static(self):
        self.rejected(
            'member',
            ('struct A { void f(int64 a, int64 b) { } };\nstruct B : A { void f(int64 a) { } };\nstruct D : B { };\n'
             'void g() { D d; d.f(1, 2); }\n', 4, 'D.f() expects 1 argument(s), got 2 (declared at <stdin>:2)'),
            ('int64 v = 5;\nstruct L { int64 v; };\nstruct R { int64 v; };\nstruct D : L, R {\n'
             '    int64 get() { return v; }\n};\n', 5, '`this->v` is ambiguous - `v` is reachable through both `L` and `R`'),
            ('struct L { static int64 count; };\nstruct R { static int64 count; };\nstruct D : L, R { };\n'
             'int64 g() { D d; return d.count; }\n', 4,
             '`d.count` is ambiguous - `count` is reachable through both `L` and `R`'))

    def test_tuple_function_inside_a_line(self):
        # A function returning a tuple need not start its line.
        m = '\nvoid main() {}\n'
        p = '(int64, bool) p(int64 k) { return (k, true); }'
        self.accepted(*(source + m for source in (
            'namespace n { (int64, int64) a() { return (1, 2); } (int64, bool) b(int64 k) { return (k, true); } }\n'
            'void g() { n::a(); n::b(1); }\n',
            'namespace n { (int64, int64) a(); }\nnamespace n { (int64, int64) a() { return (1, 2); } }\nvoid g() { n::a(); }\n',
            'void h() { } ' + p + '\nvoid g() { h(); p(1); }\n', 'namespace n { static ' + p + ' }\nvoid g() { n::p(1); }\n',
            'namespace a { namespace b { ' + p + ' } }\nvoid g() { a::b::p(1); }\n')))
        # A cast is no declaration.
        self.undeclared('void g() { (void) q(1); }\n' + m, [(1, "undefined function 'q'")])
        self.known_miss('namespace n { ' + p + ' }\nvoid g() { n::q(1); }\n' + m)
        # Rejected because the tuple cannot name `T`.
        self.known_miss('template<typename T> (T, bool) p(T x) { return (x, true); }\nvoid g() { p<int64>(1); }\n' + m)

    def test_prototype_signatures(self):
        # Which `const` tells two parameter types apart, and which two return types are one.
        m = '\nvoid main() {}\n'
        w = 'struct w_t { int64 v; };\n'
        body = {'p': 'w_t*', 'cp': 'const w_t*', 'ec': 'w_t const*', 'pc': 'w_t* const'}
        same = {frozenset(pair) for pair in (('p', 'pc'), ('cp', 'ec'))}
        again = '`%s` is already declared at <stdin>:%d with the same parameter types, so this declaration redeclares it'
        for one, other in (('p', 'cp'), ('p', 'ec'), ('p', 'pc'), ('cp', 'ec'), ('cp', 'pc'), ('ec', 'pc')):
            first, second = body[one], body[other]
            defined = w + f'void f({first} x) {{ }}\nvoid f({second} x) {{ }}\n' + m
            returned = w + f'{first} f(int64 n);\n{second} f(int64 n);\n' + m
            if {one, other} in same:
                self.rejected('redeclared', (defined, 3, again % ('f', 2)))
                self.accepted(w + f'void f({first} x);\nvoid f({second} x) {{ }}\nvoid g() {{ w_t w; f(&w); }}\n' + m)
            else:
                self.accepted(defined)
            if (one, other) == ('cp', 'ec'):
                self.accepted(returned)
            else:
                self.rejected('redeclared', (returned, 3, again % ('f', 2)))
        two = '(int64, bool) p(int64 n);\n'
        alias, struct = 'using id_t = int64;\n', w + 'using v_t = w_t;\n'
        self.accepted(*(source + m for source in (
            two * 2, two + '(bool, int64) p(int64 n, int64 k);\n', alias + '(id_t, bool) p(int64 n);\n' * 2,
            two + '(int64, bool) p(int64 n) { return (n, true); }\n', alias + 'int64 p(int64 n);\nid_t p(int64 n);\n',
            'void f(int64 n);\nvoid f(const int64 n) { }\nvoid g() { f(1); }\n')))
        self.rejected('redeclared', *((source + m, line, again % (name, line - 1)) for source, line, name in (
            (two + '(bool, int64) p(int64 n);\n', 2, 'p'), (two + 'int64 p(int64 n);\n', 2, 'p'),
            (two + '(int64, int64) p(int64 n) { return (n, n); }\n', 2, 'p'),
            ('(int64, bool) p(int64 n) { return (n, true); }\n(bool, int64) p(int64 n);\n', 2, 'p'),
            # An element is compared as it is spelled.
            (alias + two + '(id_t, bool) p(int64 n);\n', 3, 'p'),
            (struct + '(w_t, bool) p(int64 n);\n(v_t, bool) p(int64 n);\n', 4, 'p'),
            ('int64 f(int64 n);\nbool f(int64 n) { return true; }\n', 2, 'f'),
            ('bool f(int64 n) { return true; }\nint64 f(int64 n);\n', 2, 'f'),
            ('void f(int64 n) { }\nvoid f(const int64 n) { }\n', 2, 'f'),
            ('void f(const int64& n) { }\nvoid f(int64 const& n) { }\n', 2, 'f'))))

    def test_method_argument_types(self):
        m = '\nvoid main() {}\n'
        s = ('struct s_t { void text(std::string s) { } void cref(const std::string& s) { } void num(int64 n) { } '
             'void flag(bool b) { } void real(float64 f) { } void ch(char c) { } void ref(int64& n) { } '
             'void two(int64 a) { } void two(std::string a) { } };\nstruct d_t : s_t { };\n')
        use = lambda kind, body: s + 'void g() { ' + kind + ' s; ' + body + ' }\n' + m
        text = 'std::string v = "a"; '
        self.accepted(*(use(kind, body) for kind in ('s_t', 'd_t') for body in (
            's.text(0);', 's.num(1.5);', 'float64 v = 1.0; s.num(v);', 's.num(true);', 'int64 v = 1; s.flag(v);',
            'int64 v = 1; s.real(v);', text + 's.text(v);', 's.flag("a");', 'int64 v = 1; s.two(v);',
            'int64 v = 1; { std::string v = "a"; s.text(v); }', 'int64 v[2]; s.text("a");')))
        # Nothing checks an argument in discarded code or a template nothing calls.
        self.accepted(s + 'void g() { if constexpr (false) { s_t s; s.text(1); } }\n' + m,
                      s + 'void g() { if constexpr (false) { d_t s; s.text(1); } }\n' + m,
                      s + 'void g() { if constexpr (false) { d_t s; s.text(); } }\n' + m,
                      s + 'void g() { auto f = [](auto x) { s_t s; s.text(1); }; }\n' + m,
                      s + 'template<typename T> void h(T x) { s_t s; s.text(1); }\n' + m,
                      s + 'template<typename T> struct box_t { T t; void m() { s_t s; s.text(1); } };\n' + m)
        cases = [('text', '', value, what, 'std::string') for value, what in (
            ('1', 'a number'), ('1.5', 'a number'), ('true', '`bool`'), ('false', '`bool`'), ("'a'", '`char`'))]
        cases += [('text', f'{kind} v = {value}; ', 'v', f'`{kind}`', 'std::string') for kind, value in (
            ('int64', '1'), ('bool', 'true'), ('float64', '1.0'), ('char', "'a'"))]
        cases += [('cref', '', '1', 'a number', 'std::string'), ('cref', 'int64 v = 1; ', 'v', '`int64`', 'std::string'),
                  ('num', '', '"a"', 'a string literal', 'int64'), ('ch', '', '"a"', 'a string literal', 'char')]
        cases += [(method, text, 'v', '`std::string`', want) for method, want in (
            ('num', 'int64'), ('flag', 'bool'), ('real', 'float64'), ('ch', 'char'), ('ref', 'int64'))]
        self.rejected('member', *(
            (use(kind, f'{before}s.{method}({value});'), 3,
             f'{kind}.{method}() arg 1: cannot pass {what} where `{want}` is expected (declared at <stdin>:1)')
            for kind in ('s_t', 'd_t') for method, before, value, what, want in cases))

    def test_discarded_member_checks(self):
        # Discarded code is still checked for missing members, code nothing instantiates is not.
        m = '\nvoid main() {}\n'
        s = 'struct s_t { int32 v; void text(std::string s) { } };\nstruct e_t : s_t { };\n'
        two = 'struct l_t { int32 v; };\nstruct r_t { int32 v; };\nstruct d_t : l_t, r_t { };\n'
        dead = lambda body: 'void g() { if constexpr (false) { ' + body + ' } }\n' + m
        unused = lambda body: 'template<typename T> void h(T x) { ' + body + ' }\n' + m
        missing = (('s_t s; s.nope = 1;', 'no field `nope` on type `s_t`'), ('e_t s; s.nope();', 'no method `nope()` on type `e_t`'),
                   ('s_t s; s.nope();', 'no method `nope()` on type `s_t`'))
        self.accepted(s + dead('s_t s; s.v();'), s + dead('s_t s; s.text();'), two + dead('d_t d; int32 n = d.v;'),
                      s + unused('s_t s; s.v();'), s + unused('e_t s; s.text();'), two + unused('d_t d; int32 n = d.v;'),
                      *(s + unused(body) for body, _ in missing))
        self.rejected('member', *((s + dead(body), 3, message) for body, message in missing),
                      (s + unused('e_t s; s.nope();') + 'void g() { h(1); }\n', 3, missing[1][1]))

    def test_field_and_method_of_one_name(self):
        m = '\nvoid main() {}\n'
        d = ('struct a_t { int32 size; };\nstruct b_t { int32 size() { return 1; } };\nstruct d_t : a_t, b_t { };\n'
             'void use(int32 n) { }\nvoid by_ref(int32& n) { }\nvoid by_cref(const int32& n) { }\n')
        use = lambda body: d + 'void g(bool b, std::vector<int32>& v) { d_t d; ' + body + ' }\n' + m
        self.accepted(*map(use, (
            'd.size = 1;', 'd.size();', 'int32* p = &d.size;', 'int32& r = d.size;', 'auto& r = d.size;', 'by_ref(d.size);',
            'by_cref(d.size);', 'int64 n = sizeof(d.size);', 'int32 n = d.a_t::size;',
            'if constexpr (false) { int32 n = d.size; }')), d + 'int32& g(d_t& d) { return d.size; }\n' + m)
        message = '`d.size` is ambiguous - `size` is declared by both `b_t` and `a_t`'
        self.rejected('member', *((use(body), 7, message) for body in (
            'int32 n = d.size;', 'use(d.size);', 'int32 n = d.size + 1;', 'd.size += 1;', 'd.size++;', 'if (d.size) { }',
            'if (d.size > 1) { }', 'auto n = d.size;', 'int32 n = 0; n = d.size;', 'int32 n = -d.size;', 'int32 n = (d.size);',
            'int32 n = b ? d.size : 1;', 'int32 n = v[d.size];')),
            (d + 'int32 g() { d_t d; return d.size; }\n' + m, 7, message))

    def test_auto_hides_a_typed_local(self):
        m = '\nvoid main() {}\n'
        s = 'struct s_t { void text(std::string s) { } void num(int64 n) { } };\n'
        use = lambda body: s + 'void g(int32 k) { s_t s; ' + body + ' }\n' + m
        text = 'std::string v = "a"; '
        self.accepted(*map(use, (
            text + '{ auto v = 1; s.num(v); }', text + '{ const auto v = 1; s.num(v); }',
            text + 'int64 n = 1; { auto& v = n; s.num(v); }', text + 'auto f = [&]() { auto v = 1; s.num(v); }; f();',
            text + 'switch (k) { case 1: { auto v = 1; s.num(v); break; } default: break; }',
            'int64 v = 1; { auto v = std::string("a"); s.text(v); }')))
        self.rejected('member', (use(text + 's.num(v); { auto v = 1; s.num(v); }'), 2, 's_t.num() arg 1: cannot pass '
                                 '`std::string` where `int64` is expected (declared at <stdin>:1)'),
                      ('struct b_t { void text(int64 n) { } };\nstruct d_t : b_t { void text(std::string s) { } };\n'
                       'void g() { d_t d; d.text(1); }\n' + m, 3,
                       'd_t.text() arg 1: cannot pass a number where `std::string` is expected (declared at <stdin>:2)'))

    def test_ambiguous_field_bound_to_a_reference(self):
        m = '\nvoid main() {}\n'
        d = 'struct a_t { int32 size; };\nstruct b_t { int32 size() { return 1; } };\nstruct d_t : a_t, b_t { };\n'
        g = lambda body: 'void g() { d_t d; ' + body + ' }\n' + m
        use, cref = 'void use(int32 n) { }\n', 'void use(const int32& n) { }'
        k = 'struct k_t { int32 v; %s };\n'
        self.accepted(*(d + source for source in (
            k % 'k_t(const int32& n) { v = 1; }' + g('k_t k = d.size;'),
            k % 'bool operator==(const int32& n) { return true; }' + g('k_t k; if (k == d.size) { }'),
            use + g('auto use = [](const int32& n) { }; use(d.size);'), g('std::map<int32, int32> m; m[d.size] = 1;'),
            use + 'struct o_t { ' + cref + ' void g() { d_t d; use(d.size); } };\n' + m,
            use + 'namespace n { ' + cref + ' void g() { d_t d; use(d.size); } }\n' + m,
            'using ref_t = int32&;\n' + g('ref_t r = d.size;'),
            'using ref_t = int32&;\nref_t g(d_t& d) { return d.size; }\n' + m)))
        message = '`d.size` is ambiguous - `size` is declared by both `b_t` and `a_t`'
        self.rejected('member', *((source + g('int32 n = d.size;'), 4, message) for source in (
            d.replace('int32 size()', 'static int32 size()'),
            d.replace('struct d_t : a_t, b_t', 'class d_t : public a_t, private b_t'))))

    def test_host_type_names(self):
        m = '\nvoid main() {}\n'
        self.accepted(*(source + m for source in (
            'namespace n { struct button_t { int32 x; }; }\n', 'struct button_t;\n', 'void g() { int32 button_t = 1; }\n',
            'struct my_button_t { int32 x; };\n', 'namespace n { using button_t = int32; }\n')))
        self.rejected('redeclared', *((f'struct {name} {{ int32 x; }};\n' + m, 1,
                                       f"redefinition of struct/class '{name}' - a host type has this name")
                                      for name in ('button_t', 'proc_t', 'color', 'vec2', 'mutex', 'ui_align')),
                      ('enum button_t { first_one };\n' + m, 1,
                       "redefinition of struct/class 'button_t' - a host type has this name"),
                      ('using button_t = int32;\n' + m, 1, '`button_t` is already declared as a host type, so it cannot '
                                                           'also be declared as a type alias here'))
        for mode in MODES:
            # For a type a newer host no longer has.
            self.cli('--json', *mode, '--allow', 'button_t', '-', stdin='struct button_t { int32 x; };\n' + m)

    def test_lambda_without_its_return(self):
        m = '\nvoid main() {}\n'
        g = lambda body: 'struct w_t { int64 v; };\nvoid log(int32 x) { }\nvoid g() { ' + body + ' }\n' + m
        partial = '{ if (x > 0) { return 1; } }'
        self.accepted(*map(g, (
            'auto f = [](int32 x) { x++; }; f(1);', 'auto f = [](int32 x) -> void { x++; }; f(1);',
            'auto f = [](auto x) -> int32 ' + partial + ';', 'auto f = [](int32 x) -> int32 { throw "a"; }; f(1);',
            'auto f = [](int32 x) -> int32 { while (true) { } }; f(1);',
            'auto f = [](int32 x) -> int32 { if (x > 0) { return 1; } return 2; }; f(1);',
            'auto f = [](int32 x) { if (x > 0) { return log(x); } }; f(1);',
            'if constexpr (false) { auto f = [](int32 y) -> int32 { y++; }; }',
            'auto f = [](auto x) { auto h = [](int32 y) -> int32 { y++; }; };')),
            'template<typename T> void h(T x) { auto f = [](int32 y) -> int32 { y++; }; }\n' + m,
            'template<typename T> struct box_t { T t; void m() { auto f = [](int32 y) -> int32 { y++; }; } };\n' + m)
        message = 'control reaches the end of this lambda without a `return`, and it returns a value'
        self.rejected('return', *((g(body), 3, message) for body in (
            'auto f = [](int32 x) -> int32 ' + partial + '; f(1);', 'auto f = [](int32 x) -> int32 ' + partial + ';',
            'auto f = [](int32 x) ' + partial + '; f(1);', 'auto f = [](int32 x) -> int32 { }; f(1);',
            'auto f = [](int32 x) { if (x > 0) { return x; } }; f(1);', 'auto f = [](auto x) -> int32 ' + partial + '; f(1);',
            'auto f = [](int32 x) -> int32 { auto h = [](int32 y) -> int32 { y++; }; return h(x); }; f(1);',
            'int32 n = [](int32 x) -> int32 { x++; }(1);', 'auto f = [](int32 x) -> w_t { x++; }; f(1);')),
            ('auto f = [](int32 x) -> int32 { x++; };\n' + m, 1, message),
            ('void main() { auto f = [](int32 x) -> int32 ' + partial + '; f(1); }\n', 1, message))

    def test_uncalled_generic_lambdas_share_one_scan(self):
        self.same_scans(*('void g() {\n' + ''.join(
            f'    auto f{i} = [](auto x) -> int32 {{ if (x > 0) {{ return 1; }} {"" if i < partial else "return 2;"} }};\n'
            for i in range(60)) + '}\n' for partial in (1, 60)))

    def test_inherited_calls_share_one_scan(self):
        # One search of the whole text per call made a large file quadratic.
        self.same_scans(*('struct B { int64 x; void go() { x = 1; } };\nstruct D : B { };\nvoid f() {\n    B b;\n    D d;\n'
                          + '    d.go();\n' * inherited + '    b.go();\n' * (60 - inherited) + '}\n' for inherited in (1, 60)))

    def test_many_names_share_one_scan(self):
        # One search per template, constant, generic lambda or method took 29 of 52 s on a real 115k-line bundle.
        # An arity finding makes the linter ask which lines the compiler leaves unchecked.
        rest = ''.join(f'int64 w_{k}(int64 a) {{ return a + {k}; }}\n' for k in range(400)) + 'void bad() { w_0(1, 2); }\n'
        for shape, first in (('template<typename T> T t_%d(T a) { return a; }\n', ''),
                             ('constexpr bool K_%d = true;\n', ''),
                             ('void l_%d() { auto g_%d = [](auto x) { return t(x); }; }\n',
                              'template<typename T> T t(T a) { return a; }\n'),
                             ('struct S_%d { int64 m_%d(int64 a); };\n', '')):
            with self.subTest(shape=shape):
                self.same_scans(*(first + ''.join(shape.replace('%d', str(k)) for k in range(count)) + rest
                                  for count in (1, 60)))

    def same_scans(self, *sources):
        """The sources need equally many scans of most of the text. Counted, so no clock is involved."""
        (self.work / 'count_scans.py').write_text(COUNT_SCANS, encoding='utf-8')
        counts = []
        for source in sources:
            (self.work / 'main.em').write_text(source, encoding='utf-8')
            result = subprocess.run([sys.executable, '-B', 'count_scans.py', str(len(source) // 2)], cwd=self.work,
                                    encoding='utf-8', capture_output=True, timeout=30)
            self.assertEqual(result.returncode, 0, result.stderr)
            counts.append(int(result.stdout))
        self.assertGreater(counts[0], 0)
        self.assertEqual(counts[0], counts[1])

    def test_diagnostic_locations_and_hints(self):
        # A message names the declaration it was checked against; `hint` is an optional JSON field (and
        # an indented human line) present only when the repair is certain.
        f = 'int32 f(int32 a) {\n    return a;\n}\n'
        finding, = self.lint(source=f + 'void g() {\n    f(1, 2);\n}\n', error='arity')['findings']
        self.assertEqual(finding['message'], 'f() expects 1 argument(s), got 2 (declared at <stdin>:1)')
        self.assertNotIn('hint', finding)
        for source, rule, line, message, hint in (
                ('int32 a[] = {1 2};\n', 'separator', 1, 'expected `,` before numeric initializer element `2`',
                 'add a comma between the entries'),
                ('void f(int32 n) {\n    int32 x = (n)\n    n = 1;\n}\n', 'stmt', 3, 'expected ; got identifier',
                 'add `;` at the end of the statement before this line'),
                ('int32 f(int32 x) {\n    while (x) {\n        return 1;\n    }\n}\n', 'return', 1,
                 'control reaches the end of `f` without a `return`, and it returns a value',
                 'add a `return` with a value before the closing `}` of `f`')):
            with self.subTest(rule=rule):
                report = self.lint('--deep', source=source, error=rule)
                self.assertEqual([(d['line'], d['message'], d['hint']) for d in report['diagnostics']],
                                 [(line, message, hint)])
                self.assertEqual(report['findings'][0]['hint'], hint)
                human = self.cli('-', stdin=source, code=1).stdout.splitlines()
                self.assertEqual(human[:2], [f'<stdin>:{line}: {rule}: {message}', f'  hint: {hint}'])
        report = json.loads(self.cli('--json', '--deep', '-', stdin='uint32 ticks();\nvoid f() {\n    ticks();\n}\n').stdout)
        self.assertEqual([(d['message'], d['hint'], d['severity']) for d in report['diagnostics']],
                         [("function 'ticks' is declared at <stdin>:1 but never defined",
                           'write its body, or register it with the host under this exact signature', 'warning')])

    def test_lint_does_not_run_main(self):
        source = 'void main() { println("ran"); std::filesystem::create_directory("ran"); }\n'
        (self.work / "main.em").write_text(source, encoding="utf-8")
        for mode in MODES:
            with self.subTest(mode=mode):
                result = self.cli(*mode, "--quiet", "main.em", rules=())
                self.assertFalse((self.work / "ran").exists())
                self.assertEqual((result.stdout, result.stderr), ("", ""))
