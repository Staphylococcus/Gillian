"""Run against a source-built gillian-js with its bundled ES5 runtime."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile


BINARY = Path(sys.argv[1]).resolve()
SOURCE = Path(__file__).with_name("arguments.js").resolve()
RUNTIME = SOURCE.parents[2] / "runtime"
POST = "Couldn't satisfy postcondition"


def run(work, status, command, source, *options):
    args = [BINARY, command, source, *options]
    for folder in ("JSLogic", "JS2JSIL", "ES5"):
        args.extend(["-R", RUNTIME / folder])
    result = subprocess.run(args, cwd=work, text=True, capture_output=True, timeout=30)
    output = result.stdout + result.stderr
    if result.returncode != status:
        raise AssertionError((args, result.returncode, output))
    return output


def total(work, name, status, verdict):
    path = work / (name + ".json")
    run(work, status, "verify", SOURCE, "--total", "--proc", name, "--proof-report", path)
    report = json.loads(path.read_text())
    case, = report["results"]
    assert report["version"] == 1 and report["complete"] is True, report
    assert (case["kind"], case["name"], case["index"]) == ("procedure", name, 0), case
    assert case["verdict"] == verdict, case
    return case


with tempfile.TemporaryDirectory() as directory:
    work = Path(directory)
    source = work / SOURCE.name
    source.write_text(SOURCE.read_text())
    for command in ("compile", "verify"):
        output = run(work, 124, command, source, "--es2015-front-end=absent.json")
        assert "unknown option '--es2015-front-end'" in output, output

    run(work, 0, "compile", source)
    assert '"create_arguments_object"' in source.with_suffix(".gil").read_text()
    positive = run(work, 0, "verify", SOURCE, "--proc=snapshot")
    negative = run(work, 1, "verify", SOURCE, "--proc=wrongSnapshot")
    assert "All specs succeeded" in positive, positive
    assert POST in negative, negative

    # The strict inner function owns its arguments. The outer function never calls it.
    total(work, "outer", 0, "proved")
    total(work, "reassign", 0, "proved")
    wrong = total(work, "wrong", 1, "unproved")
    assert wrong["diagnostic"]["msg"] == POST, wrong
    snapshot = total(work, "snapshot", 124, "unknown")
    assert "create_arguments_object has a control-flow cycle" in snapshot["reason"], snapshot

    sloppy = work / "sloppy.js"
    sloppy.write_text("function f(a) { a = 42; return arguments[0]; }")
    run(work, 0, "compile", sloppy, "--concrete")
    for mode in ([], ["--total"]):
        error = run(work, 2, "verify", sloppy, *mode)
        assert "Verification supports own arguments reads only in strict functions" in error, error

    defaults = work / "defaults.js"
    defaults.write_text("function f(a = 42) { return a; }")
    error = run(work, 2, "compile", defaults)
    assert "Using default argument" in error, error

print("Plain JavaScript frontend checks passed")
