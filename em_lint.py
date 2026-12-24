"""Run the em_lint program with the arguments of this script. See README.md for how to get it."""

import codecs
import json
import os
import shutil
import subprocess
import sys

NAME = "em_lint.exe" if os.name == "nt" else "em_lint"
HERE = os.path.dirname(os.path.abspath(__file__))


def find_program():
    named = os.environ.get("EM_LINT_PROGRAM")
    if named:
        return os.path.abspath(named)
    for folder in ("bin", os.path.join("rust", "target", "release")):
        path = os.path.join(HERE, folder, NAME)
        if os.path.isfile(path):
            return path
    return shutil.which(NAME)


def incomplete(message, argv):
    if "--json" in argv:
        report = {"findings": [], "rules": [], "files": 0, "lines": 0, "ms": 0.0, "status": "incomplete",
                  "complete": False, "problems": [message], "skipped_rules": [], "analysis": None, "warnings": [],
                  "schema": 1, "diagnostics": []}
        write_text(json.dumps(report, indent=2) + "\n", sys.stdout)
    else:
        write_text(f"error: {message}\n", sys.stderr)
    return 2


def is_utf8(stream):
    try:
        return codecs.lookup(stream.encoding).name == "utf-8"
    except (AttributeError, LookupError, TypeError):
        return True


def write_text(text, stream):
    if stream is None:
        return
    encoding = getattr(stream, "encoding", None)
    if encoding:
        try:
            text = text.encode(encoding, "backslashreplace").decode(encoding)
        except LookupError:
            text = text.encode("ascii", "backslashreplace").decode("ascii")
    stream.write(text)


def write_output(data, stream, raw=False):
    binary = getattr(stream, "buffer", None) if raw else None
    if binary is not None:
        stream.flush()
        binary.write(data)
        binary.flush()
    else:
        text = data.decode("utf-8", "backslashreplace")
        write_text(text if raw else text.replace("\r\n", "\n"), stream)


def read_stdin():
    data = getattr(sys.stdin, "buffer", sys.stdin).read()
    return data.encode("utf-8", "surrogatepass") if isinstance(data, str) else data


def run(argv, as_command=False):
    program = find_program()
    if program is None:
        return incomplete(f"the em_lint program is missing: no {NAME} in bin or rust/target/release beside "
                          f"{os.path.join(HERE, 'em_lint.py')}, nor in PATH; build it with "
                          "`cargo build --release` in rust, or set EM_LINT_PROGRAM", argv)
    # The program shows this name in its help.
    command = ["em_lint.py", *argv]
    expands = any(arg == "--expand" or arg.startswith("-E") for arg in argv)
    # The program writes to the streams of the process, so a stream that was replaced needs a copy.
    direct_out = sys.stdout is sys.__stdout__ and (expands or is_utf8(sys.stdout))
    direct_err = sys.stderr is sys.__stderr__ and is_utf8(sys.stderr)
    try:
        for stream, direct in ((sys.stdout, direct_out), (sys.stderr, direct_err)):
            if direct and stream is not None:
                stream.flush()
        # A caller may have replaced stdin, or read more of it than it used.
        direct_in = "-" not in argv or sys.stdin is None or as_command and sys.stdin is sys.__stdin__
        given = None if direct_in else read_stdin()
        if as_command and os.name != "nt" and direct_in and direct_out and direct_err:
            os.execv(program, command)
        done = subprocess.run(command, executable=program, input=given,
                              stdout=None if direct_out else subprocess.PIPE,
                              stderr=None if direct_err else subprocess.PIPE)
    except (OSError, ValueError) as error:
        return incomplete(f"cannot run {program}: {error}", argv)
    if not direct_out:
        write_output(done.stdout, sys.stdout, expands)
    if not direct_err:
        write_output(done.stderr, sys.stderr)
    # A crash has another code; callers know only 0, 1 and 2.
    return done.returncode if done.returncode in (0, 1, 2) else 2


def main(argv=None):
    return run(list(sys.argv[1:] if argv is None else argv))


if __name__ == "__main__":
    sys.exit(run(sys.argv[1:], as_command=True))
