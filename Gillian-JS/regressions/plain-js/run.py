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


def total(work, name, status, verdict, source=SOURCE):
    path = work / (name + ".json")
    path.unlink(missing_ok=True)
    run(work, status, "verify", source, "--total", "--proc", name, "--proof-report", path)
    report = json.loads(path.read_text())
    case, = report["results"]
    assert report["version"] == 1 and report["complete"] is True, report
    assert (case["kind"], case["name"], case["index"]) == ("procedure", name, 0), case
    assert case["verdict"] == verdict, case
    return case


def check_allocator(work):
    # Import temporary copies so each control exercises the real loop with
    # exactly one change. Keep the fixture's other imports intact.
    source = work / "control.js"
    source.write_text(SOURCE.read_text().replace("../../runtime/JS2JSIL/", ""))
    allocator = work / "Init.jsil"
    init = allocator.read_text()
    for before, after, diagnostic in (
        ("as_int (indx + 1)", "as_int 1", "loop variant did not strictly decrease"),
        ("l-nth (argList, indx)", "undefined", POST),
    ):
        assert init.count(before) == 1
        allocator.write_text(init.replace(before, after))
        case = total(work, "snapshot", 1, "unproved", source)
        assert diagnostic in case["diagnostic"]["msg"], case


def check_budget(work):
    # Exercise both sides of the default expansion budget with actual calls.
    source = work / "budget.js"
    for count in (100, 101):
        args = ", ".join(map(str, range(count)))
        source.write_text(f"""/* @import Internals.jsil
   @import Init.jsil */
/** @id boundary
 @pre emp
 @post (ret == {count})
*/
function boundary() {{
  "use strict";
  function size() {{ return arguments.length; }}
  return size({args});
}}
""")
        if count == 100:
            total(work, "boundary", 0, "proved", source)
        else:
            case = total(work, "boundary", 124, "unknown", source)
            assert "create_arguments_object" in case["reason"], case
            assert "exact iteration budget" in case["reason"], case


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
    total(work, "snapshot", 0, "proved")
    wrong_snapshot = total(work, "wrongSnapshot", 1, "unproved")
    assert wrong_snapshot["diagnostic"]["msg"] == POST, wrong_snapshot

    for name in ("noArgs", "pair", "triple", "extra", "fewer", "negZero", "nanArg"):
        total(work, name, 0, "proved")
    wrong_zero = total(work, "wrongZero", 1, "unproved")
    assert wrong_zero["diagnostic"]["msg"] == POST, wrong_zero

    controls = work / "controls"
    controls.mkdir()
    for name in ("Internals.jsil", "Init.jsil"):
        (controls / name).write_text((RUNTIME / "JS2JSIL" / name).read_text())
    check_budget(controls)
    check_allocator(controls)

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
