"""Black-box tests for a standalone copy of em_lint.py."""

from collections import Counter
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
MODES = ((), ("--deep",))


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
    # Enma has only the L prefix: U"a" is the name U000 (masked) followed by a string. Lower-case u8000 is never checked.
    '15-prefix-name': {'undeclared': (1,)}, '15-utf32': {'undeclared': (1,)},
    '15-utf32-stmt': {'stmt': (3,), 'undeclared': (3,)}, '15-utf8-stmt': {'stmt': (2,)},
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
        ffi = any("[[dll(" in text for text in files.values())
        self.entries[key] = dict(file=path.as_posix(), **call, ffi=ffi)

    def write_manifest(self):
        text = json.dumps(list(self.entries.values()), indent=2)
        (self.out / "manifest.json").write_text(text + "\n", encoding="utf-8", newline="\n")


OUT = os.getenv("EM_LINT_FIXTURE_DIR")
FIXTURES = Fixtures(OUT) if OUT else None


def tearDownModule():
    if FIXTURES:
        FIXTURES.write_manifest()


class StandaloneCLI(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=HERE)
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        shutil.copyfile(HERE.parent / "em_lint.py", self.work / "em_lint.py")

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

    def test_attributed_extern(self):
        source = '''[[dll("kernel32.dll", "GetTickCount")]] extern uint32 ticks();
void f(){ ticks(); }
'''
        for mode in MODES:
            with self.subTest(mode=mode):
                self.lint(*mode, source=source)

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

    def test_lint_does_not_run_main(self):
        source = 'void main() { println("ran"); std::filesystem::create_directory("ran"); }\n'
        (self.work / "main.em").write_text(source, encoding="utf-8")
        for mode in MODES:
            with self.subTest(mode=mode):
                result = self.cli(*mode, "--quiet", "main.em", rules=())
                self.assertFalse((self.work / "ran").exists())
                self.assertEqual((result.stdout, result.stderr), ("", ""))
