"""Procedure input and summary checks. Pass the gillian-js executable."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

from client import read_report

BINARY = Path(sys.argv[1]).resolve()
HELPER = ("procedure", "helper", 0)
CALLER = ("procedure", "caller", 0)
BAD_INPUT = "helper case 0 PRE: undeclared input x"
ORDER = "--proof-dependency=caller:helper"


def check(source, status, *options, expected=None, message="", imports=None, once=()):
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "input.gil").write_text(source)
        if imports:
            (root / "helper.gil").write_text(imports)
        report = root / "report.json"
        args = [BINARY, "verify", "-a", "input.gil", *options]
        if expected is not None:
            args.extend(["--total", "--proof-report", report])
        result = subprocess.run(args, cwd=root, capture_output=True, text=True, timeout=30)
        output = result.stdout + result.stderr
        assert result.returncode == status and message in output, (args, source, output)
        for diagnostic in once:
            assert output.count(diagnostic) == 1, (diagnostic, output)
        if expected is None:
            return
        rows = read_report(report, set(expected))
        assert {k: v["verdict"] for k, v in rows.items()} == expected, rows
        return rows


def rejected(row, reason=BAD_INPUT):
    diag = row["diagnostic"]
    assert diag["in_target"] == "helper" and diag["is_preprocessing"], diag
    assert reason in diag["msg"] and diag["loc"], diag


def calls(flags, apply, arg):
    declared = arg != ""
    params = "x" if declared else ""
    actual = ", " + arg if declared else ""
    call = f'apply({{{{ "helper"{actual} }}}})' if apply else f'"helper"({arg})'
    helper = f"""spec helper({params}) [[ (x == 1i) ]] [[ (ret == 1i) ]] normal
proc helper({params}) {{ ret := x; return }};
"""
    caller = f"""spec caller() [[ emp ]] [[ (ret == 1i) ]] normal
proc caller() {{ ret := {call}; return }};
"""
    source = helper + caller
    if not declared:
        rows = check(source, 124, *flags, ORDER,
                     expected={HELPER: "unproved", CALLER: "unknown"})
        rejected(rows[HELPER])
        assert "helper has not passed every totality proof case" in rows[CALLER]["reason"]
        check(source, 1, *flags, message=BAD_INPUT)
        rejected(check(source, 1, *flags, "--proc=helper", expected={HELPER: "unproved"})[HELPER])
    else:
        ok = arg == "1i"
        reason = "All specs succeeded" if ok else "Assertion failed: (0i v== 1i)"
        check(source, int(not ok), *flags, message=reason)
        check(source, int(not ok), *flags, ORDER, message="" if ok else reason,
              expected={HELPER: "proved", CALLER: "proved" if ok else "unproved"})
    ok = arg == "1i"
    why = "Couldn't satisfy postcondition" if declared else "Undefined variable: x"
    # Force body execution in partial mode, as closed entry does in total mode.
    inline = helper + caller.replace("ret :=", "symb_exec; ret :=")
    check(inline, int(not ok), *flags, "--proc=caller",
          message="All specs succeeded" if ok else why)
    rows = check(source, int(not ok), *flags, "--closed-entry", "--proc=caller",
                 expected={CALLER: "proved" if ok else "unproved"})
    if not ok:
        assert rows[CALLER]["diagnostic"]["msg"] == why, rows


def interfaces(flags):
    helper = """spec helper() [[ (x == 1i) ]] [[ (ret == 1i) ]] normal
proc helper() { ret := x; return };
"""
    caller = """spec caller() [[ emp ]] [[ (ret == 1i) ]] normal
proc caller() { ret := "helper"(); return };
"""
    for source, reason in [
        (helper.replace("(x == 1i)", "(false) * (x == 1i)"), BAD_INPUT),
        (helper.replace("(x == 1i)", "types(x : Int)"), BAD_INPUT),
        (helper.replace("(x == 1i)", "(ret == 1i)"), "undeclared input ret"),
        (helper.replace("(x == 1i)", "(#v == _$l_obj)"), "explicit abstract location _$l_obj"),
        (helper.replace("spec helper()", "spec helper(x)"), "ordered formals differ"),
        (helper.replace("helper()", "helper(x, x)"), "duplicate input x"),
        (helper.replace("helper()", "helper(ret)"), "reserved input ret"),
        ("pred P(): (x == 1i); pred Q(x): P();\n" + helper.replace("(x == 1i)", "Q(1i)"),
         "predicate P: undeclared input x"),
        ("pred P(): emp; facts: (x == 1i);\n" + helper.replace("(x == 1i)", "P()"),
         "predicate P: undeclared input x"),
        ("pred P(x; x): (x == 1i);\n" + helper.replace("(x == 1i)", "P(0i; 1i)"),
         "predicate P: duplicate parameter x"),
    ]:
        check(source, 1, *flags, message=reason)
        rejected(check(source, 1, *flags, expected={HELPER: "unproved"})[HELPER], reason)

    imported = 'import verify "helper.gil";\n' + caller
    rows = check(imported, 124, *flags, ORDER, imports=helper,
                 expected={HELPER: "unproved", CALLER: "unknown"})
    rejected(rows[HELPER])
    check(imported.replace("import verify", "import"), 1, *flags, "--proc=caller",
          imports=helper, message="Undefined variable: x")

    # Discard the malformed fallback without dropping the actual proof.
    shadowed = """axiomatic spec helper() [[ (x == 1i) ]] [[ (ret == 1i) ]] normal
spec helper() [[ emp ]] [[ (ret == 1i) ]] normal
proc helper() { ret := 0i; return };
"""
    check(shadowed, 1, *flags, message="Couldn't satisfy postcondition")

    trusted = helper.replace("[[ (x", "trusted [[ (x")
    rows = check(trusted + caller, 124, *flags, ORDER,
                 expected={HELPER: "unknown", CALLER: "unknown"})
    assert rows[HELPER]["reason"] == "Skipped verification"
    assert "helper has not passed" in rows[CALLER]["reason"]

    # A mismatched contract name must never consume the caller's slot.
    for head, why in [("caller()", "contract name differs: caller"),
                      ("helper(x)", "ordered formals differ")]:
        wrong = helper.replace("spec helper()", "spec " + head).replace("(x == 1i)", "emp")
        rows = check(wrong + caller, 124, *flags, ORDER,
                     expected={HELPER: "unproved", CALLER: "unknown"})
        rejected(rows[HELPER], why)

    # A good sibling cannot make a rejected group callable.
    sibling = helper.replace("[[ (x", "[[ emp ]] [[ (ret == 1i) ]] normal;\n[[ (x")
    sibling = sibling.replace("ret := x", "ret := 1i")
    second = ("procedure", "helper", 1)
    rows = check(sibling + caller, 124, *flags, ORDER,
                 expected={HELPER: "proved", second: "unproved", CALLER: "unknown"})
    rejected(rows[second], "helper case 1 PRE: undeclared input x")

    mixed = sibling.replace("normal;\n[[", "normal;\ntrusted [[")
    check(mixed, 1, *flags, message="helper case 1 PRE: undeclared input x")
    rows = check(mixed, 124, *flags, expected={HELPER: "unknown", second: "unknown"})
    assert rows[second]["reason"] == "Skipped verification"
    assert "unchecked" in rows[HELPER]["reason"]

    raw = """spec helper() raw_args("extra")
[[ (extra == #n) * types(#n : Int) ]] [[ (ret == {{ #n }}) ]] normal
proc helper() { ret := args; return };
spec caller() [[ emp ]] [[ (ret == {{ 1i }}) ]] normal
proc caller() { ret := "helper"(1i); return };
"""
    check(raw, 0, *flags, ORDER, expected={HELPER: "proved", CALLER: "proved"})


def rejected_predicates(flags):
    helper = """pred P(): types(x : Int);
pred Q(): P();
spec helper() [[ Q() ]] [[ (ret == 1i) ]] normal
proc helper() { ret := 1i; return };
"""
    caller = """spec caller() [[ emp ]] [[ (ret == 1i) ]] normal
proc caller() { ret := 1i; return };
"""
    reason = "predicate P: undeclared input x"
    rows = check(helper + caller, 1, *flags, expected={HELPER: "unproved", CALLER: "proved"})
    rejected(rows[HELPER], reason)
    check(helper + caller, 0, *flags, "--proc=caller", message="All specs succeeded")
    check(helper + caller, 0, *flags, "--proc=caller", expected={CALLER: "proved"})
    dependent = helper + caller.replace("ret := 1i", 'ret := "helper"()')
    check(dependent, 0, *flags, "--proc=caller", "--closed-entry", expected={CALLER: "proved"})
    check(dependent, 124, *flags, ORDER, expected={HELPER: "unproved", CALLER: "unknown"})
    # A predicate used by a remaining obligation still needs a matching plan.
    live = caller.replace("ret := 1i", "unfold P(); ret := 1i")
    check(helper + live, 1, *flags, "--proc=caller", message="MP failed for predicate P")
    # An unrelated planning error must not disappear along with the bad PRE.
    unrelated = "pred Other(): types(y : Int);\n"
    check(unrelated + helper + caller, 1, *flags, "--proc=caller",
          message="MP failed for predicate Other")


def rejected_axiom(flags):
    source = """pred P(): types(x : Int);
axiomatic spec helper() [[ P() ]] [[ (ret == 1i) ]] normal
proc helper() { ret := 1i; return };
spec caller() [[ emp ]] [[ (ret == 1i) ]] normal
proc caller() { ret := 1i; return };
"""
    rows = check(source, 124, *flags, expected={HELPER: "unknown", CALLER: "proved"})
    assert rows[HELPER]["reason"] == "Skipped verification"
    check(source, 0, *flags, "--proc=caller", expected={CALLER: "proved"})
    # The attached caller spec owns one case, regardless of the fallback's size.
    fallback = "axiomatic spec caller() [[ P() ]] [[ emp ]] normal; [[ emp ]] [[ emp ]] normal\n"
    check(fallback + source, 124, *flags, expected={HELPER: "unknown", CALLER: "proved"})


def forced_parallel(flags):
    source = """axiomatic spec helper() [[ emp ]] [[ (ret == 1i) ]] normal
spec caller() [[ emp ]] [[ (ret == 1i) ]] normal
proc caller() { par [ret := "helper"()]; return };
"""
    for following in ["", 'ret := "helper"(); ']:
        program = source.replace("return", following + "return")
        check(program, 0, *flags, message="All specs succeeded")
        check(program.replace("par [", "symb_exec; par ["), 124, *flags,
              message="symb_exec cannot execute parallel calls")


def imported_predicates(flags):
    source = """import verify "helper.gil";
spec caller() [[ emp ]] [[ (ret == 1i) ]] normal
proc caller() { ret := 1i; return };
"""
    helper = """spec helper() [[ P() ]] [[ (ret == 1i) ]] normal
proc helper() { ret := 1i; return };
"""
    reason = "predicate P: undeclared input x"
    for clauses in ["pred P(): emp; pred P(): (x == 1i);",
                    "pred P(): (x == 1i); pred P(): emp;"]:
        unit = clauses + "\n" + helper
        rows = check(source, 1, *flags, imports=unit,
                     expected={HELPER: "unproved", CALLER: "proved"})
        rejected(rows[HELPER], reason)
        check(source, 1, *flags, imports=unit, message=reason)
        check(source + "pred P(): emp;", 0, *flags, imports=unit,
              expected={HELPER: "proved", CALLER: "proved"})

    # Both alternatives must reach verification, even after scope checks pass.
    unfold = "unfold Choice(x); " if flags else ""
    unit = f"""pred Choice(x): (x == 0i);
pred Choice(x): (x == 1i);
spec helper(x) [[ Choice(x) ]] [[ (ret == x) ]] normal
proc helper(x) {{ {unfold}ret := x; return }};
"""
    check(source, 0, *flags, imports=unit, expected={HELPER: "proved", CALLER: "proved"})
    for value in ["0i", "1i"]:
        check(source, 1, *flags, imports=unit.replace("ret == x", "ret == " + value),
              message="Couldn't satisfy postcondition",
              expected={HELPER: "unproved", CALLER: "proved"})


def rejected_declaration(flags):
    source = """axiomatic spec helper() [[ (x == 1i) ]] [[ (ret == 1i) ]] normal
spec caller() [[ emp ]] [[ (ret == 1i) ]] normal
proc caller() { ret := CALL; return };
"""
    calls = [('"helper"()', "helper has no usable summary"),
             ('apply({{ "helper" }})', "helper Apply target has no executable body")]
    for (call, reason), mode in product(calls, [[], ["--closed-entry"]]):
        rows = check(source.replace("CALL", call), 124, *flags, *mode, "--proc=caller",
                     expected={CALLER: "unknown"})
        assert reason in rows[CALLER]["reason"], rows
    missing = source.split("\n", 1)[1].replace("CALL", '"helper"()')
    check(missing, 124, *flags, "--total", message="helper has no body")


def duplicate_axioms(flags):
    one = "axiomatic spec helper() [[ emp ]] [[ emp ]] normal\n"
    two = one.rstrip() + "; [[ (x == 1i) ]] [[ emp ]] normal\n"
    body = "proc helper() { ret := 1i; return };\n"
    reason = "Duplicate axiomatic specification for helper"
    for declarations in [two + one, one + two, one + one]:
        check(declarations + body, 2, *flags, "--total", "--proof-report", "report.json",
              message=reason)
        check(declarations + body, 2, *flags, message=reason)
    check('import "helper.gil";\n' + body, 2, *flags, "--total",
          imports=two + one, message=reason)


def forced_axiom(flags):
    source = """axiomatic spec helper() [[ emp ]] [[ (ret == 1i) ]] normal
spec caller() [[ emp ]] [[ (ret == 1i) ]] normal
proc caller() { COMMAND; return };
"""
    for exact, extra in [('ret := "helper"()', 'ret := "helper"(1i)'),
                         ('ret := apply({{ "helper" }})', 'ret := apply({{ "helper", 1i }})')]:
        for call in [extra, exact]:
            check(source.replace("COMMAND", "symb_exec; " + call), 124, *flags,
                  message="helper has no executable body")
        check(source.replace("COMMAND", exact), 0, *flags, message="All specs succeeded")
        check(source.replace("COMMAND", extra), 124, *flags, message="requires exact call arity")


def sibling_diagnostics(flags):
    invalid = "[[ (x == 1i) ]] [[ emp ]] normal"
    failed = "[[ emp ]] [[ (ret == 0i) ]] normal"
    for index, cases in enumerate([(invalid, failed), (failed, invalid)]):
        source = f"""spec helper()
{cases[0]};
{cases[1]}
proc helper() {{ ret := 1i; return }};
"""
        bad = ("procedure", "helper", index)
        sibling = ("procedure", "helper", 1 - index)
        reason = f"helper case {index} PRE: undeclared input x"
        rows = check(source, 1, *flags, once=(reason, "Couldn't satisfy postcondition"),
                     expected={bad: "unproved", sibling: "unproved"})
        rejected(rows[bad], reason)
        assert rows[sibling]["diagnostic"]["msg"] == "Couldn't satisfy postcondition"


def mixed_case_status(flags):
    invalid = "[[ (x == 1i) ]] [[ emp ]] normal"
    trusted = "trusted [[ emp ]] [[ emp ]] normal"
    for index, cases in enumerate([(invalid, trusted), (trusted, invalid)]):
        source = f"""spec helper()
{cases[0]};
{cases[1]}
proc helper() {{ ret := 0i; return }};
"""
        bad = ("procedure", "helper", index)
        skipped = ("procedure", "helper", 1 - index)
        # A skipped case takes precedence over an analysis failure in either order.
        check(source, 124, *flags, "--total", message="Skipped verification")
        rows = check(source, 124, *flags, expected={bad: "unproved", skipped: "unknown"})
        rejected(rows[bad], f"helper case {index} PRE: undeclared input x")
        assert rows[skipped]["reason"] == "Skipped verification"


def bispec_body(flags):
    # A bispec may suspend bi-abduction. It cannot discharge a verification path.
    helper = """bispec helper(): [[ emp ]]
spec helper() [[ (x == 0i) ]] [[ (ret == 0i) ]] normal
proc helper() { ret := 0i; return };
"""
    for call, directive in product(['"helper"()', 'apply({{ "helper" }})'],
                                   ["", "symb_exec; "]):
        source = helper + f"""spec caller() [[ emp ]] [[ (ret == 1i) ]] normal
proc caller() {{ {directive}ret := {call}; return }};
"""
        check(source, 1, *flags, "--proc=caller", message="Couldn't satisfy postcondition")
        check(source.replace("ret == 1i", "ret == 0i"), 0, *flags, "--proc=caller",
              message="All specs succeeded")


def unselected_metadata(flags):
    # Discarding an unusable summary must preserve structural diagnostics.
    for post, reason in [
        ("[[ ]]", "Specification without post-condition for function helper"),
        ("[[ (ret == 1i) ]] verify_scope(tmp; {{ #w }})", "orphan target witness"),
    ]:
        source = f"""spec helper() [[ (x == 1i) ]] {post} normal
proc helper() {{ ret := 1i; return }};
spec caller() [[ emp ]] [[ (ret == 1i) ]] normal
proc caller() {{ ret := 1i; return }};
"""
        for mode in [[], ["--total"]]:
            check(source, 1, *flags, *mode, "--proc=caller", message=reason)


def lemma_scope(flags):
    # Only the second expansion mentions x. Dropping it proves a false lemma.
    lemma = """pure pred P(a,b): (a == 0i), (a == 1i) * (b == 1i);
lemma Test(n) [[ P(#n,x) ]] [[ (#n == 0i) ]] [* *]"""
    if not flags:
        check(lemma, 1, "--lemma=Test", message="Obtained 2 symbolic tests")
    # A folded call needs an output position to bind the local x.
    output = lemma.replace("a,b", "a;b").replace("#n,x", "#n;x")
    check(output, 1, *flags, "--lemma=Test", message="Couldn't satisfy postcondition")
    check(output.replace("(#n == 0i)", "emp"), 0, *flags,
          "--lemma=Test", message="All specs succeeded")
    check("lemma Test() [[ (x == 1i) ]] [[ emp ]] [* *]", 0, *flags,
          "--lemma=Test", message="All specs succeeded")


def unavailable_calls(flags, call):
    bad = 'spec helper() [[ (x == 1i) ]] [[ (ret == 1i) ]] normal\n'
    caller = """spec caller() [[ emp ]] [[ (ret == 1i) ]] normal
proc caller() { COMMAND; return };
"""
    # A rejected declaration still identifies a known procedure.
    check("axiomatic " + bad + caller.replace("COMMAND", call), 124, *flags,
          "--proc=caller", message="helper has no usable summary")
    if call.startswith("par"):
        return
    helper = bad + 'proc helper() { ret := 1i; return };\n'
    good = 'axiomatic spec good() [[ emp ]] [[ (ret == 1i) ]] normal\n'
    # Consume symb_exec on helper, even when only its body remains.
    commands = "symb_exec; " + call.replace("ret :=", "tmp :=") + '; ret := "good"()'
    check(good + helper + caller.replace("COMMAND", commands), 0, *flags,
          "--proc=caller", message="All specs succeeded")


def mixed_arity(flags, call):
    source = """spec helper() [[ emp ]] [[ (ret == 1i) ]] normal;
[[ (x == 1i) ]] [[ (ret == 1i) ]] normal
proc helper() { ret := 1i; return };
spec caller() [[ emp ]] [[ (ret == 1i) ]] normal
proc caller() { ret := CALL; return };
"""
    second = ("procedure", "helper", 1)
    rows = check(source.replace("CALL", call), 124, *flags, ORDER,
                 expected={HELPER: "proved", second: "unproved", CALLER: "unknown"})
    rejected(rows[second], "helper case 1 PRE: undeclared input x")
    assert "helper has not passed" in rows[CALLER]["reason"]


def arity(flags):
    for formal, args, result in [("", "1i", ""), ("x", "", "undefined")]:
        helper = f"""spec helper({formal}) [[ emp ]] [[ (ret == {{{{ {formal} }}}}) ]] normal
proc helper({formal}) {{ ret := args; return }};
"""
        actual = ", " + args if args else ""
        direct = f'ret := "helper"({args})'

        def program(call, claim):
            return helper + f"""spec caller() [[ emp ]] [[ (ret == {{{{ {claim} }}}}) ]] normal
proc caller() {{ {call}; return }};
"""

        for call in [direct, f'ret := apply({{{{ "helper"{actual} }}}})']:
            check(program(call, result), 124, *flags, message="helper requires exact call arity")
            inline = "symb_exec; " + call
            check(program(inline, result), 1, *flags, message="Couldn't satisfy postcondition")
            check(program(inline, args), 0, *flags, message="All specs succeeded")

        par = f'par [ok := "helper"({result}); {direct}]'
        check(program(par, result), 124, *flags, message="helper requires exact call arity")
        exact = par.replace(direct, f'ret := "helper"({result})')
        check(program(exact, result), 0, *flags, message="All specs succeeded")


def overlay(flags):
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "input.js").write_text(
            '"use strict";\n/** @id helper */\nfunction helper() { return 1; }')
        (root / "contract.gil").write_text("""spec helper(x__scope, x__this)
[[ (x == 1i) ]] [[ (ret == 1i) ]] variant(1i) normal
proc helper(x__scope, x__this) { return };
""")
        runtime = Path(__file__).resolve().parents[2] / "runtime" / "JSLogic"
        report = root / "overlay.json"
        args = [BINARY, "verify", "-R", runtime, "--proc=helper", "--total",
                "--checked-spec-overlay=contract.gil", "--proof-report", report,
                *flags, "input.js"]
        result = subprocess.run(args, cwd=root, capture_output=True, timeout=45)
        assert result.returncode == 1, (result.stdout, result.stderr)
        row = read_report(report, {HELPER})[HELPER]
        assert row["verdict"] == "unproved", row
        rejected(row)
        assert row["diagnostic"]["loc"]["loc_source"].endswith("contract.gil")


for flags in [[], ["--no-unfold"]]:
    for apply, arg in product([False, True], ["", "1i", "0i"]):
        calls(flags, apply, arg)
    interfaces(flags)
    rejected_predicates(flags)
    rejected_axiom(flags)
    forced_parallel(flags)
    imported_predicates(flags)
    rejected_declaration(flags)
    duplicate_axioms(flags)
    forced_axiom(flags)
    sibling_diagnostics(flags)
    mixed_case_status(flags)
    bispec_body(flags)
    unselected_metadata(flags)
    lemma_scope(flags)
    for call in ['ret := "helper"()', 'ret := apply({{ "helper" }})', 'par [ret := "helper"()]']:
        unavailable_calls(flags, call)
    for call in ['"helper"(1i)', 'apply({{ "helper", 1i }})']:
        mixed_arity(flags, call)
    arity(flags)
    overlay(flags)
print("Procedure input controls passed")
