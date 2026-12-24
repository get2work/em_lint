"""Compare a program that replaces em_lint.py with stored results of em_lint.py itself, the reference.

    parity.py --program PATH          run every stored call with the program and report each difference
    parity.py --record em_lint.py     store the results of the reference; only what is missing or can have changed runs
    parity.py --coverage              count the stored findings per rule and list reference code that no call reaches

The store (--store, default _scratch/rust/parity) holds cases.jsonl, one case per line, and results.jsonl. A case is
{"id": "group/name", "cwd": folder, "calls": [[argument, ...], ...], "files": [every input file], "size": bytes} and
optionally "stdin": file and "own": true for a process per call. Its paths are relative to the store. With --set NAME
the files are cases-NAME.jsonl and results-NAME.jsonl, so that new results can be checked before they replace the others.

A call is identical when exit code, stdout and stderr are the same apart from run times, the values of __DATE__ and
__TIME__ and the program's own name. Differences are grouped by kind and rule:
  missing, extra   a finding only the reference or only the program has
  text, position   the same finding with another message, or in another place
  fields           other severity, confidence or hint
  order            the same findings in another order
  exit             another exit code
  json: KEY        another value of this key; "json: format" is the same data written differently
  output, stderr   other text around the findings
  line ends        other line ends, or both kinds in output that only the program itself writes
Where the findings of a call differ, what merely follows from them (counts, status, summary) is not listed again.
A crash, a timeout and a missing result are counted on their own and never as identical. With --rules only findings
of these rules in calls that lint are compared, not exit codes or other output. Other line ends are a
difference of their own; where the store does not say what the reference wrote, they must be those of the system.
Exit 0 if every compared call is identical, 1 if not, 2 for invalid arguments, 3 if --minutes ended a recording.
"""

import argparse
import ast
import base64
from bisect import bisect_right
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
import difflib
import fnmatch
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import zlib

import bench
import differential


ROOT = Path(__file__).resolve().parents[1]
STORE = ROOT / "_scratch" / "rust" / "parity"
KINDS = ("json", "text", "expand", "info")
MODES = ("default", "deep")
INFO = {"--list-rules", "--list-api", "--version", "--self-test", "--help", "-h"}
PACK_ABOVE = 1000
FEW = 20
SHOWN_LINES = 14
JSON_MS = re.compile(r'^(  "ms": )\d+\.\d(?=,$)', re.M)
TEXT_MS = re.compile(r"^(\d+ (?:finding|error)\(s\).* \()\d+ ms\)$", re.M)
CLOCK = re.compile(r"\b(?:(?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec) [ \d]\d \d{4}|\d\d:\d\d:\d\d)\b")
PANIC = re.compile(r"Traceback \(most recent call last\)|panicked at|has overflowed its stack")
ROW = re.compile(r"(?P<warning>warning: )?(?:(?P<file>.+?):(?P<line>\d+): )?"
                 r"(?P<label>(?:error|warning) \[\w+ confidence\]: )?(?P<rule>[a-z]+(?:-[a-z]+)*): (?P<message>.*)")
NOT_A_RULE = {"error", "warning", "usage", "note", "hint"}
FOLLOWS = {"findings", "warnings", "status", "complete"}
DEEP_NESTING = "nesting is too deep"


def pack(text):
    if len(text) <= PACK_ABOVE:
        return text
    return {"z": base64.b85encode(zlib.compress(text.encode("utf-8", "surrogatepass"))).decode("ascii")}


def unpack(value):
    if isinstance(value, str):
        return value
    return zlib.decompress(base64.b85decode(value["z"])).decode("utf-8", "surrogatepass")


def read_lines(path):
    if not path.is_file():
        return
    with path.open(encoding="utf-8") as file:
        for line in file:
            try:
                yield json.loads(line)
            except ValueError:
                print(f"{path.name}: a broken line is ignored", file=sys.stderr)


def file_of(args, name):
    return args.store.resolve() / (f"{name}-{args.set}.jsonl" if args.set else f"{name}.jsonl")


def read_cases(store, args):
    cases = list(read_lines(file_of(args, "cases")))
    if not cases:
        raise SystemExit(f"no cases in {store}")
    if len({case["id"] for case in cases}) != len(cases):
        raise SystemExit("two cases have the same id")
    known = {group_of(case) for case in cases}
    for group in args.groups or ():
        if group not in known:
            raise SystemExit(f"unknown group {group}; there are {', '.join(sorted(known))}")
    chosen = [case for case in cases if (not args.groups or group_of(case) in args.groups)
              and (not args.only or any(fnmatch.fnmatchcase(case["id"], glob) for glob in args.only))]
    if args.sample:
        chosen = [case for case in chosen
                  if int(hashlib.sha1(case["id"].encode("utf-8")).hexdigest()[:8], 16) / 2 ** 32 * 100 < args.sample]
    return cases, chosen


def group_of(case):
    return case["id"].partition("/")[0]


class Inputs:
    def __init__(self, store):
        self.store, self.seen = store, {}

    def digest(self, name):
        if name not in self.seen:
            try:
                data = (self.store / name).read_bytes()
            except OSError:
                self.seen[name] = "missing", False
            else:
                self.seen[name] = hashlib.sha1(data).hexdigest(), b"__DATE__" in data or b"__TIME__" in data
        return self.seen[name]

    def names(self, case):
        return sorted({*case["files"], *filter(None, [case.get("stdin")])})

    def fingerprint(self, case):
        facts = [case["cwd"], case["calls"], case.get("stdin"), [(n, self.digest(n)[0]) for n in self.names(case)]]
        return hashlib.sha1(json.dumps(facts).encode()).hexdigest()

    def clock(self, case):
        return any(self.digest(name)[1] for name in self.names(case))

    def stdin(self, case):
        return (self.store / case["stdin"]).read_bytes() if case.get("stdin") else b""


def normal(text, clock=False, name="em_lint.py"):
    text = TEXT_MS.sub(r"\g<1>0 ms)", JSON_MS.sub(r"\g<1>0.0", text))
    if clock:
        text = CLOCK.sub("<clock>", text)
    return text if name == "em_lint.py" else text.replace(name, "em_lint.py")


def command_of(program):
    python = getattr(sys, "_base_executable", None) or sys.executable
    return [python, "-B", str(program)] if str(program).endswith(".py") else [str(program)]


def run_process(program, args, cwd, stdin, timeout):
    start = time.perf_counter()
    try:
        process = subprocess.Popen([*command_of(program), *args], cwd=cwd, stdin=subprocess.PIPE,
                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                   env=dict(os.environ, PYTHONUTF8="1"))
    except OSError as error:
        return dict(state="crash", exit=None, out="", err=f"cannot start: {error}", crlf=False, single=0, wall=0, cpu=0)
    state = "ok"
    try:
        out, err = process.communicate(stdin, timeout)
    except subprocess.TimeoutExpired:
        process.kill()
        out, err = process.communicate()
        state = "timeout"
    wall = (time.perf_counter() - start) * 1000
    cpu = bench.child_cpu_ms(process) if os.name == "nt" else 0
    out, err = (data.decode("utf-8", "backslashreplace") for data in (out, err))
    if state == "ok" and (process.returncode not in (0, 1, 2) or PANIC.search(err)):
        state = "crash"
    both = out + err
    return dict(state=state, exit=process.returncode if state != "timeout" else None, crlf="\r\n" in both,
                single=both.count("\n") - both.count("\r\n"),
                out=out.replace("\r\n", "\n"), err=err.replace("\r\n", "\n"), wall=wall, cpu=cpu)


def serve(script):
    lines, inner, monitoring = set(), differential.call_linter, getattr(sys, "monitoring", None)

    def ran(code, line):
        if code.co_filename == script:
            lines.add(line)
        return monitoring.DISABLE  # until restart_events()

    def call(module, args, *rest):
        lines.clear()
        if monitoring:
            monitoring.restart_events()
        reply = inner(module, args[1:], *rest)  # Worker.ask() puts --json first; a case names all its arguments
        reply["lines"] = sorted(lines)
        return reply

    if monitoring:
        monitoring.use_tool_id(monitoring.COVERAGE_ID, "parity")
        monitoring.register_callback(monitoring.COVERAGE_ID, monitoring.events.LINE, ran)
        monitoring.set_events(monitoring.COVERAGE_ID, monitoring.events.LINE)
    sys.setrecursionlimit(sys.getrecursionlimit() + 1)
    differential.call_linter = call
    return differential.serve(script)


class Worker(differential.Worker):
    def __init__(self, script):
        self.files = self.mb = 0
        self.process = subprocess.Popen([sys.executable, "-B", str(Path(__file__).resolve()), "--worker", str(script)],
                                        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                        env=dict(os.environ, PYTHONUTF8="1"))


class Reference:
    def __init__(self, script, store, inputs, timeout):
        self.script, self.store, self.inputs, self.timeout, self.idle = script, store, inputs, timeout, []

    def own(self, case, args):
        result = run_process(self.script, args, self.store / case["cwd"], self.inputs.stdin(case), self.timeout)
        return dict(result, lines=())

    def shared(self, case, stdin):
        jobs = [dict(cwd=str(self.store / case["cwd"]), stdin=stdin, args=args) for args in case["calls"]]
        results = []
        while len(results) < len(jobs):
            try:
                worker = self.idle.pop()
            except IndexError:
                worker = Worker(self.script)
            fit = False
            try:
                for reply in worker.ask(jobs[len(results):], self.timeout):
                    fit = isinstance(reply, dict)
                    if fit:
                        ok = reply["exit"] in (0, 1, 2) and not PANIC.search(reply["stderr"])
                        result = dict(state="ok" if ok else "crash", exit=reply["exit"], out=reply["stdout"],
                                      err=reply["stderr"], crlf=None, lines=reply["lines"])
                    elif reply == "timeout":
                        result = dict(state="timeout", exit=None, out="", err="", crlf=None, lines=())
                    if not fit and reply != "timeout" or DEEP_NESTING in result["out"] + result["err"]:
                        # The depth of the stack decides here, so it must be that of a real call.
                        result = dict(self.own(case, case["calls"][len(results)]), lines=reply["lines"] if fit else ())
                    results.append(result)
            finally:
                if fit and worker.files < differential.WORKER_FILES and worker.mb < differential.WORKER_MB:
                    self.idle.append(worker)
                else:
                    worker.close()
        return results

    def record(self, case):
        try:
            stdin = self.inputs.stdin(case).decode("utf-8")
        except UnicodeDecodeError:
            stdin = "\r"
        plain = "\r" not in stdin and "\0" not in stdin and not stdin.startswith("\ufeff")
        if case.get("own") or not plain:
            results = [self.own(case, args) for args in case["calls"]]
            if plain:
                for result, traced in zip(results, self.shared(case, stdin)):
                    result["lines"] = traced["lines"]
        else:
            results = self.shared(case, stdin)
        clock, ms = self.inputs.clock(case), None
        for args, result in zip(case["calls"], results):
            if ms is None and "--json" in args:
                found = re.search(r'^  "ms": (\d+\.\d),$', result["out"], re.M)
                ms = float(found[1]) if found else None
        lines = sorted({line for result in results for line in result["lines"]})
        return dict(id=case["id"], fingerprint=self.inputs.fingerprint(case), ms=ms, lines=pack(json.dumps(lines)),
                    calls=[[r["state"], r["exit"], pack(normal(r["out"], clock)), pack(normal(r["err"], clock)),
                            r["crlf"]] for r in results])

    def close(self):
        while self.idle:
            self.idle.pop().close()


def statements(path):
    rows = []
    for node in ast.parse(Path(path).read_text(encoding="utf-8")).body:
        first = min([node.lineno, *(d.lineno for d in getattr(node, "decorator_list", ()))])
        if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
            rows.append((first, node.end_lineno, node.name, type(node).__name__, node))
        elif isinstance(node, ast.Assign) and all(isinstance(target, ast.Name) for target in node.targets):
            rows += [(first, node.end_lineno, target.id, "value", node) for target in node.targets]
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            rows += [(first, node.end_lineno, (n.asname or n.name).split(".")[0], "value", node) for n in node.names]
        elif not (isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant)
                  or isinstance(node, ast.If) and "__name__" in loaded(node.test)):
            rows.append((first, node.end_lineno, None, "statement", node))
    return rows


def loaded(node):
    found = defaultdict(set)
    for part in ast.walk(node):
        if isinstance(part, ast.Name) and isinstance(part.ctx, ast.Load):
            found[part.id].add(part.lineno)
    return found


def changed_lines(old, new):
    before, after = statements(old), statements(new)
    dumps = []
    for rows in (before, after):
        by_name = defaultdict(list)
        for _, _, name, _, node in rows:
            by_name[name].append(ast.dump(node))
        dumps.append(by_name)
    changed = {name for name in {*dumps[0], *dumps[1]} if dumps[0].get(name) != dumps[1].get(name)}
    if None in changed:
        return None
    reads = defaultdict(set)
    for _, _, name, _, node in before:
        reads[name].update(loaded(node))
    reads = {name: found & reads.keys() for name, found in reads.items()}

    def built_from_change(name):
        todo, seen = [name], set()
        while todo:
            name = todo.pop()
            if name in changed:
                return True
            if name not in seen:
                seen.add(name)
                todo += reads.get(name, ())
        return False

    if built_from_change(None):
        return None
    computed = {}
    for _, _, name, sort, node in before:
        if sort in ("FunctionDef", "ClassDef"):
            parts = [*node.decorator_list, *getattr(node, "bases", ())]
            parts += [part for part in node.body if sort == "ClassDef" and not isinstance(part, ast.FunctionDef)]
            parts += [default for f in ast.walk(node) if isinstance(f, (ast.FunctionDef, ast.Lambda))
                      for default in (*f.args.defaults, *filter(None, f.args.kw_defaults))]
            computed[name] = {read for part in parts for read in loaded(part) if read in reads}
    values = {name for _, _, name, sort, _ in before if sort == "value" and built_from_change(name)
              or sort == "ClassDef" and (name in changed or any(map(built_from_change, computed[name])))}
    lines = set()
    for first, last, name, sort, node in before:
        if name in changed or name in values or any(map(built_from_change, computed.get(name, ()))):
            lines.update(range(first, last + 1))
        elif name in computed:
            for value, places in loaded(node).items():
                if value in values:
                    lines.update(places)
    return lines


def sort_of(args):
    options = set(args)
    kind = ("info" if options & INFO else "expand" if options & {"-E", "--expand"} else
            "json" if "--json" in options else "text")
    return kind, "deep" if options & {"--deep", "--d"} else "default"


def read_json(result):
    try:
        report = json.loads(result["out"])
        rows = []
        for row in report.pop("diagnostics"):
            fields = {key: value for key, value in row.items() if key not in ("rule", "file", "line", "message")}
            rows.append((row["rule"], row["file"], row["line"], row["message"], json.dumps(fields, sort_keys=True)))
    except (ValueError, KeyError, TypeError, AttributeError):
        return None
    report.pop("ms", None)
    return rows, dict({f"json: {key}": value for key, value in report.items()}, stderr=result["err"])


def read_text(result):
    rows, rest = [], {}
    for stream in ("out", "err"):
        others, after_row = [], False
        for line in result[stream].split("\n"):
            found = ROW.fullmatch(line)
            if found and found["rule"] not in NOT_A_RULE and (found["file"] or found["label"]):
                fields = f"{stream} {found['warning'] or ''}{found['label'] or ''}".strip()
                rows.append((found["rule"], found["file"], int(found["line"] or 0), found["message"], fields))
                after_row = True
            elif after_row and line.startswith("  hint: "):
                rows[-1] = (*rows[-1][:4], rows[-1][4] + line)
            else:
                others.append(line)
                after_row = False
        rest["output" if stream == "out" else "stderr"] = others
    return rows, rest


def shown(row):
    rule, file, line, message, fields = row
    return f"{file}:{line}: {rule}: {message}  {fields}"


def row_differences(old, new):
    before, after = Counter(old), Counter(new)
    lost, added = list((before - after).elements()), list((after - before).elements())
    found = []
    for kind, same in (("fields", (0, 1, 2, 3)), ("position", (0, 1, 3)), ("position", (0, 3)), ("text", (0, 1, 2))):
        waiting = defaultdict(list)
        for row in added:
            waiting[tuple(row[i] for i in same)].append(row)
        rest = []
        for row in lost:
            matches = waiting[tuple(row[i] for i in same)]
            if matches:
                match = min(matches, key=lambda other: abs((other[2] or 0) - (row[2] or 0)))
                matches.remove(match)
                found.append((kind, row[0], shown(row), shown(match)))
            else:
                rest.append(row)
        lost, added = rest, [row for rows in waiting.values() for row in rows]
    found += [("missing", row[0], shown(row), None) for row in lost]
    found += [("extra", row[0], None, shown(row)) for row in added]
    common = before & after
    left, right = ([row for row in rows if row in common] for rows in (old, new))
    if Counter(left) == Counter(right):
        moved = next(((a, b) for a, b in zip(left, right) if a != b), None)
        if moved:
            found.append(("order", moved[0][0], *map(shown, moved)))
    return found


def differences(args, old, new, rules=None):
    kind = sort_of(args)[0]
    if kind in ("json", "text"):
        sides = [read_json(result) if kind == "json" else read_text(result) for result in (old, new)]
        if rules is not None:
            left, right = ([row for row in side[0] if row[0] in rules] if side else [] for side in sides)
            if sides[1] is None and sides[0] is not None:
                return [("json: not JSON", "", "a JSON result", new["out"][:200])]
            return row_differences(left, right)
    else:
        sides = [([], {}), ([], {})]
    found = []
    if old["exit"] != new["exit"]:
        found.append(("exit", "", str(old["exit"]), str(new["exit"])))
    if None in sides:
        if sides[0] is not sides[1]:
            return [*found, ("json: not JSON", "", old["out"][:200], new["out"][:200])]
        sides = [([], {}), ([], {})]
    rows = row_differences(sides[0][0], sides[1][0])
    found += rows
    left, right = sides[0][1], sides[1][1]
    for key in dict.fromkeys((*left, *right)):
        if left.get(key) != right.get(key) and not (
                rows and (kind == "text" or key.removeprefix("json: ") in FOLLOWS)):
            found.append((key, "", *(json.dumps(side[key])[:300] if key in side else None for side in (left, right))))
    if not found:
        for stream, name in (("out", "output"), ("err", "stderr")):
            if old[stream] != new[stream]:
                name = "json: format" if kind == "json" and stream == "out" else name
                pair = next(((a, b) for a, b in zip(old[stream].split("\n"), new[stream].split("\n")) if a != b),
                            (old[stream][-200:], new[stream][-200:]))
                found.append((name, "", *(text[:300] for text in pair)))
    return found


def crash_reason(result):
    lines = result["err"].strip().splitlines()
    return next((line for line in lines if "panicked at" in line), lines[-1] if lines else "no output")[:200]


def other_line_ends(args, old, new):
    copies_the_source = sort_of(args)[0] == "expand"
    if old["crlf"] is None:
        return not copies_the_source and new["single"] != (0 if os.name == "nt" else (new["out"] + new["err"]).count("\n"))
    return old["crlf"] != new["crlf"] or not copies_the_source and new["crlf"] and new["single"] > 0


class Outcome:
    def __init__(self):
        self.calls, self.groups, self.crashes = Counter(), {}, {}
        self.wall = self.cpu = self.timed_wall = self.timed_ref = 0
        self.timed, self.by_group = 0, defaultdict(Counter)

    def example(self, groups, name, case, args, old, new, pair=(None, None), rows=1):
        entry = groups.setdefault(name, dict(calls=0, findings=0, size=None))
        entry["calls"] += 1
        entry["findings"] += rows
        rank = case["size"], len(args), case["id"]
        if entry["size"] is None or rank < entry["size"]:
            entry.update(size=rank, id=case["id"], cwd=case["cwd"], stdin=case.get("stdin"), args=args,
                         expected=pair[0], got=pair[1], old=old, new=new)

    def add(self, case, args, old, new, rules):
        self.wall += new["wall"]
        self.cpu += new["cpu"]
        if new["state"] != "ok":
            state = new["state"]
            name = (state, crash_reason(new) if state == "crash" else "")
            self.example(self.crashes, name, case, args, old, new)
        else:
            found = differences(args, old, new, rules)
            if not rules and other_line_ends(args, old, new):
                found.append(("line ends", "", old["crlf"], new["crlf"]))
            state = "different" if found else "identical"
            by_name = defaultdict(list)
            for kind, rule, expected, got in found:
                by_name[kind, rule].append((expected, got))
            for name, pairs in by_name.items():
                self.example(self.groups, name, case, args, old, new, pairs[0], len(pairs))
        self.calls[state] += 1
        self.by_group[group_of(case)][state] += 1


def print_example(number, name, entry, program, count):
    print(f"\n[{number}] {name}: {entry['calls']} calls{count}")
    line = subprocess.list2cmdline([str(program), *entry["args"]])
    print(f"    smallest: {entry['id']} ({entry['size'][0]} bytes)")
    print(f"    in {entry['cwd']}: {line}" + (f" < {entry['stdin']}" if entry["stdin"] else ""))
    for label in ("expected", "got"):
        if entry[label] is not None or entry["expected"] != entry["got"]:
            print(f"    {label + ':':9} {'nothing' if entry[label] is None else entry[label]}")


def print_outputs(entry):
    texts = [f"exit {side['exit']}\n{side['out']}{side['err']}".splitlines() for side in (entry["old"], entry["new"])]
    rows = []
    if max(map(len, texts)) < 5000:  # difflib takes minutes above that
        rows = list(difflib.unified_diff(*texts, "reference", "program", n=1, lineterm=""))
    for row in rows[:SHOWN_LINES]:
        print("      " + row[:240])
    if len(rows) > SHOWN_LINES or not rows:
        print(f"      ... {max(0, len(rows) - SHOWN_LINES)} more lines; all of both outputs with --json OUT")


def compare(args):
    program, store = args.program.resolve(), args.store.resolve()
    if not program.is_file():
        raise SystemExit(f"no such program: {program}")
    cases, chosen = read_cases(store, args)
    stored = {entry["id"]: entry for entry in read_lines(file_of(args, "results"))}
    inputs, outcome, tasks = Inputs(store), Outcome(), []
    for case in chosen:
        entry = stored.get(case["id"])
        current = entry is not None and entry["fingerprint"] == inputs.fingerprint(case)
        for number, call in enumerate(case["calls"]):
            kind, mode = sort_of(call)
            if kind not in args.calls or mode not in args.mode or args.rules and kind not in ("json", "text"):
                outcome.calls["left out"] += 1
            elif not current:
                outcome.calls["no stored result"] += 1
            elif entry["calls"][number][0] != "ok":
                outcome.calls[f"reference {entry['calls'][number][0]}"] += 1
            else:
                tasks.append((case, call, entry, number))
    start, before = time.perf_counter(), bench.child_cpu_ms()

    def run(task):
        case, call, entry, number = task
        state, code, out, err, crlf = entry["calls"][number]
        old = dict(state=state, exit=code, out=unpack(out), err=unpack(err), crlf=crlf)
        new = run_process(program, call, store / case["cwd"], inputs.stdin(case), args.timeout)
        clock = inputs.clock(case)
        new.update({stream: normal(new[stream], clock, program.name) for stream in ("out", "err")})
        return task, old, new

    with ThreadPoolExecutor(args.jobs) as pool:
        for at in range(0, len(tasks), 200):
            for task, old, new in pool.map(run, tasks[at:at + 200]):
                case, call, entry, number = task
                outcome.add(case, call, old, new, args.rules)
                first = next((i for i, other in enumerate(case["calls"]) if "--json" in other), None)
                if number == first and entry["ms"] is not None:
                    outcome.timed += 1
                    outcome.timed_ref += entry["ms"]
                    outcome.timed_wall += new["wall"]
            if args.verbose:
                print(f".. {min(at + 200, len(tasks))}/{len(tasks)} {time.perf_counter() - start:.0f}s {dict(outcome.calls)}",
                      file=sys.stderr, flush=True)
    if os.name != "nt":
        outcome.cpu = bench.child_cpu_ms() - before
    blobs = {entry["blob"][:10] for _, _, entry, _ in tasks}
    return report(args, program, cases, chosen, outcome, time.perf_counter() - start, blobs)


def report(args, program, cases, chosen, outcome, seconds, blobs):
    calls = outcome.calls
    compared = calls["identical"] + calls["different"]
    ran = compared + calls["crash"] + calls["timeout"]
    if len(chosen) < len(cases):
        print(f"{len(chosen)} of {len(cases)} cases chosen")
    what = f" for {', '.join(sorted(args.rules))}" if args.rules else ""
    print(f"reference {', '.join(sorted(blobs))}")
    print(f"{program.name}: {calls['identical']} of {ran} calls identical{what}, {calls['different']} different, "
          f"{calls['crash']} crashes, {calls['timeout']} timeouts, {calls['no stored result']} without a stored result")
    for key in ("reference timeout", "reference crash", "left out"):
        if calls[key]:
            print(f"  {key}: {calls[key]}" + (" (not counted)" if key != "left out" else ""))
    for group, counts in sorted(outcome.by_group.items()):
        print(f"  {group:10} " + ", ".join(f"{state} {counts[state]}" for state in
                                           ("identical", "different", "crash", "timeout") if counts[state]))
    print(f"  time {seconds:.1f} s, in processes {outcome.wall / 1000:.1f} s, CPU {outcome.cpu / 1000:.1f} s")
    if outcome.timed:
        print(f"  first JSON call of {outcome.timed} cases: reference {outcome.timed_ref / 1000:.1f} s without its start, "
              f"program {outcome.timed_wall / 1000:.1f} s with it")
    rank = lambda item: (-item[1]["calls"], item[0])
    groups, crashes = sorted(outcome.groups.items(), key=rank), sorted(outcome.crashes.items(), key=rank)
    if groups:
        print("\nkind              rule            calls  findings")
        for (kind, rule), entry in groups:
            print(f"{kind:17} {rule or '-':14} {entry['calls']:>6} {entry['findings']:>9}")
    number = 0
    for (state, reason), entry in crashes[:args.examples]:
        number += 1
        print_example(number, f"{state.upper()} {reason}".strip(), entry, program, "")
    for (kind, rule), entry in groups[:args.examples]:
        number += 1
        print_example(number, f"{kind} {rule}".strip(), entry, program, f", {entry['findings']} differences")
        print_outputs(entry)
    hidden = len(groups) + len(crashes) - number
    if hidden:
        print(f"\n{hidden} more groups; raise --examples or use --json")
    if args.json:
        entries = [dict(entry, kind=kind, rule=rule, size=entry["size"][0]) for (kind, rule), entry in crashes + groups]
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(dict(
            program=str(program), rules=sorted(args.rules or ()), counts=calls, by_group=outcome.by_group,
            seconds=round(seconds, 1), wall_ms=round(outcome.wall), cpu_ms=round(outcome.cpu), groups=entries),
            indent=1) + "\n", encoding="utf-8")
    return 0 if compared and compared == calls["identical"] == ran and not calls["no stored result"] else 1


def record(args):
    store = args.store.resolve()
    if not args.record.is_file():
        raise SystemExit(f"no such file: {args.record}")
    data = args.record.read_bytes()
    blob = hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()
    # A copy: an edit during the run must not end up in the results. Help and usage show the file's name.
    script = store / "reference" / blob[:10] / "em_lint.py"
    if not script.is_file():
        script.parent.mkdir(parents=True, exist_ok=True)
        script.write_bytes(data)
    cases, chosen = read_cases(store, args)
    path = file_of(args, "results")
    stored, inputs, affected = {entry["id"]: entry for entry in read_lines(path)}, Inputs(store), {}
    todo, kept = [], []
    for case in chosen:
        entry = stored.get(case["id"])
        if args.all or entry is None or entry["fingerprint"] != inputs.fingerprint(case):
            todo.append(case)
        elif entry["blob"] != blob:
            old = entry["recorded"]
            if old not in affected:
                affected[old] = changed_lines(store / "reference" / old[:10] / "em_lint.py", script)
            lines = json.loads(unpack(entry["lines"]))
            if affected[old] is None or not lines or not affected[old].isdisjoint(lines):
                todo.append(case)
            else:
                kept.append(case)
        elif any(call[0] != "ok" for call in entry["calls"]) and args.retry:
            todo.append(case)
    kept.sort(key=lambda case: hashlib.sha1(case["id"].encode("utf-8")).hexdigest())
    controls = kept[:args.control]
    print(f"reference {blob[:10]}: {len(chosen)} cases, {len(todo)} to run, {len(kept)} not affected by the change, "
          f"{len(controls)} of these checked", flush=True)
    reference = Reference(str(script), store, inputs, args.timeout)
    start, wrong, done = time.perf_counter(), [], 0
    broken_end = path.is_file() and path.stat().st_size and not path.read_bytes().endswith(b"\n")

    def run(case):
        if args.minutes and time.perf_counter() - start > args.minutes * 60:
            return None
        return reference.record(case)

    try:
        with path.open("a", encoding="utf-8", newline="\n") as file, ThreadPoolExecutor(args.jobs) as pool:
            if broken_end:
                file.write("\n")

            def save(entry):
                file.write(json.dumps(entry) + "\n")
                file.flush()

            for case, entry in zip(controls, pool.map(run, controls)):
                if entry and entry["calls"] != stored[case["id"]]["calls"]:
                    wrong.append(case["id"])
            if wrong:
                raise SystemExit(f"not expected to change, but did: {', '.join(wrong)}. Use --all.")
            tasks = {pool.submit(run, case): case for case in todo}
            for task in as_completed(tasks):
                entry = task.result()
                if entry:
                    save(dict(entry, blob=blob, recorded=blob))
                    done += 1
                    if done % 200 == 0:
                        print(f".. {done}/{len(todo)} cases {time.perf_counter() - start:.0f}s", file=sys.stderr, flush=True)
            if done == len(todo):
                for case in kept:
                    save(dict(stored[case["id"]], blob=blob))
    finally:
        reference.close()
    print(f"{done} of {len(todo)} cases recorded in {time.perf_counter() - start:.0f} s")
    if done < len(todo):
        print("stopped by --minutes; run the same command again")
        return 3
    compact(path, {case["id"] for case in cases})
    return 0


def compact(path, ids):
    last = {}
    for number, entry in enumerate(read_lines(path)):
        last[entry["id"]] = number
    keep = {number for name, number in last.items() if name in ids}
    temp = path.with_suffix(".tmp")
    with temp.open("w", encoding="utf-8", newline="\n") as file:
        for number, entry in enumerate(read_lines(path)):
            if number in keep:
                file.write(json.dumps(entry) + "\n")
        file.flush()
        os.fsync(file.fileno())
    temp.replace(path)


def coverage(args):
    store = args.store.resolve()
    cases, chosen = read_cases(store, args)
    wanted, states = {case["id"]: case for case in chosen}, Counter()
    rules, blobs, found, in_cases = set(), set(), Counter(), Counter()
    groups, texts, ran = defaultdict(Counter), defaultdict(set), defaultdict(set)
    for entry in read_lines(file_of(args, "results")):
        case = wanted.get(entry["id"])
        if case is None:
            continue
        blobs.add(entry["blob"])
        ran[entry["recorded"]].update(json.loads(unpack(entry["lines"])))
        seen = set()
        for call, (state, _, out, _, _) in zip(case["calls"], entry["calls"]):
            kind, mode = sort_of(call)
            states[group_of(case), state] += 1
            if state != "ok" or kind != "json":
                continue
            result = json.loads(unpack(out))
            rules.update(result.get("rules", ()))
            for row in result["diagnostics"]:
                found[row["rule"], mode] += 1
                groups[row["rule"]][group_of(case)] += 1
                seen.add(row["rule"])
                texts[row["rule"]].add(re.sub(r"`[^`]*`|'[^']*'|\d+", "_", row["message"]))
        in_cases.update(seen)
    print("calls: " + ", ".join(f"{group} {state} {count}" for (group, state), count in sorted(states.items())))
    print(f"\n{'rule':14} {'default':>8} {'deep':>8} {'cases':>6} {'texts':>6}  findings per group")
    for rule in sorted({*rules, *groups}, key=lambda rule: in_cases[rule]):
        mark = "  <-- few" if in_cases[rule] < FEW else ""
        print(f"{rule:14} {found[rule, 'default']:>8} {found[rule, 'deep']:>8} {in_cases[rule]:>6} {len(texts[rule]):>6}  "
              + ", ".join(f"{group} {count}" for group, count in groups[rule].most_common()) + mark)
    for blob in blobs:
        script = store / "reference" / blob[:10] / "em_lint.py"
        lines = set(ran.pop(blob, ()))
        for older, found_there in ran.items():
            lines |= moved_lines(store / "reference" / older[:10] / "em_lint.py", script, found_there)
        unreached(script, lines, args.verbose)
    return 0


def moved_lines(old, new, lines):
    places = {(name, ast.dump(node), last - first): first for first, last, name, _, node in statements(new)}
    moved = set()
    for first, last, name, _, node in statements(old):
        start = places.get((name, ast.dump(node), last - first))
        if start is not None:
            moved.update(line + start - first for line in range(first, last + 1) if line in lines)
    return moved


def unreached(script, ran, every):
    rows = statements(script)
    starts, missed, total = [row[0] for row in rows], defaultdict(list), 0
    source = script.read_text(encoding="utf-8").split("\n")
    for _, _, _, sort, node in rows:
        if sort not in ("FunctionDef", "ClassDef"):
            continue
        functions = [f for f in ast.walk(node) if isinstance(f, ast.FunctionDef)]
        inside = {part.lineno: part for f in functions for top in f.body for part in ast.walk(top)
                  if isinstance(part, ast.stmt)}
        for line, part in inside.items():
            constant = isinstance(part, ast.Expr) and isinstance(part.value, ast.Constant)
            if constant or isinstance(part, (ast.Try, ast.Nonlocal, ast.Global, ast.Pass)):
                continue
            total += 1
            end = part.body[0].lineno if hasattr(part, "body") else part.end_lineno + 1
            if ran.isdisjoint(range(line, max(end, line + 1))):
                missed[rows[bisect_right(starts, line) - 1][2]].append(line)
    print(f"\nreference {script.parent.name}: {sum(map(len, missed.values()))} of {total} statements in functions never ran")
    for name, lines in sorted(missed.items(), key=lambda item: -len(item[1])):
        print(f"  {name}: {len(lines)}")
        for line in lines if every else ():
            print(f"    {line}: {source[line - 1].strip()[:110]}")


def parse_args(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    what = parser.add_mutually_exclusive_group(required=True)
    what.add_argument("--program", metavar="PATH", type=Path, help="compare this program; a .py file runs with this Python")
    what.add_argument("--record", metavar="EM_LINT.PY", type=Path, help="store the results of this reference")
    what.add_argument("--coverage", action="store_true", help="count stored findings and unreached reference code")
    parser.add_argument("--store", metavar="DIR", type=Path, default=STORE)
    names = lambda text: {name.strip() for name in text.split(",") if name.strip()}
    parser.add_argument("--set", metavar="NAME", help="use cases-NAME.jsonl and results-NAME.jsonl")
    parser.add_argument("--groups", metavar="LIST", type=names, help="only these groups of cases")
    parser.add_argument("--only", metavar="GLOB", action="append", help="only case ids matching GLOB (repeatable)")
    parser.add_argument("--sample", metavar="PERCENT", type=float, help="only this share, always the same cases")
    parser.add_argument("--rules", metavar="LIST", type=names, help="compare only findings of these rules")
    parser.add_argument("--mode", type=names, default=set(MODES), help="default, deep or both (default: both)")
    parser.add_argument("--calls", type=names, default=set(KINDS), help="of json, text, expand, info (default: all)")
    parser.add_argument("--jobs", type=int, default=int(os.environ.get("PINNED_WORKERS", 4)),
                        help="processes at once (default: PINNED_WORKERS from the environment, else 4)")
    parser.add_argument("--timeout", type=float, default=60, help="seconds per call (default: 60)")
    parser.add_argument("--examples", type=int, default=12, help="groups shown with an example (default: 12)")
    parser.add_argument("--json", metavar="OUT", type=Path, help="save counts, groups and both outputs of the examples")
    parser.add_argument("--minutes", type=float, help="stop recording after this time; the same command continues")
    parser.add_argument("--control", type=int, default=40,
                        help="unaffected cases to record again as a check (default: 40)")
    parser.add_argument("--all", action="store_true", help="record every chosen case again")
    parser.add_argument("--retry", action="store_true", help="record cases with a timeout or crash again")
    parser.add_argument("--verbose", action="store_true", help="progress; with --coverage every unreached line")
    args = parser.parse_args(argv)
    if not args.mode <= set(MODES) or not args.mode:
        parser.error("--mode takes default and deep")
    if not args.calls <= set(KINDS) or not args.calls:
        parser.error(f"--calls takes {', '.join(KINDS)}")
    if args.sample is not None and not 0 < args.sample <= 100:
        parser.error("--sample must be above 0 and at most 100 percent")
    if args.jobs < 1:
        parser.error("--jobs must be at least 1")
    return args


def main(argv=None):
    args = parse_args(argv)
    return coverage(args) if args.coverage else record(args) if args.record else compare(args)


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="backslashreplace")
    sys.exit(serve(sys.argv[2]) if sys.argv[1:2] == ["--worker"] else main())
