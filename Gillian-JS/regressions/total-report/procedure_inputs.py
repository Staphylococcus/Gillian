"""Procedure input validation checks. Pass the gillian-js executable."""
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

    for head, why in [("caller()", "contract name differs: caller"),
                      ("helper(y, x)", "ordered formals differ")]:
        wrong = helper.replace("spec helper()", "spec " + head).replace("(x == 1i)", "emp")
        if "y, x" in head:
            wrong = wrong.replace("proc helper()", "proc helper(x, y)")
        check(wrong, 1, *flags, message=why)
        rejected(check(wrong, 1, *flags, expected={HELPER: "unproved"})[HELPER], why)

    imported = 'import verify "helper.gil";\n' + caller
    rows = check(imported, 124, *flags, ORDER, imports=helper,
                 expected={HELPER: "unproved", CALLER: "unknown"})
    rejected(rows[HELPER])
    assert rows[HELPER]["diagnostic"]["loc"]["loc_source"].endswith("helper.gil")
    check(imported.replace("import verify", "import"), 1, *flags, "--proc=caller",
          imports=helper, message="Undefined variable: x")

    # An unselected invalid PRE cannot prevent an independent proof.
    independent = caller.replace('ret := "helper"()', 'ret := 1i')
    check(helper + independent, 0, *flags, "--proc=caller")
    check(helper + independent, 0, *flags, "--proc=caller", expected={CALLER: "proved"})

    raw = """spec helper() raw_args("extra")
[[ (extra == #n) * types(#n : Int) ]] [[ (ret == {{ #n }}) ]] normal
proc helper() { ret := args; return };
spec caller() [[ emp ]] [[ (ret == {{ 1i }}) ]] normal
proc caller() { ret := "helper"(1i); return };
"""
    check(raw, 0, *flags, ORDER, expected={HELPER: "proved", CALLER: "proved"})
    for slot, reason in [('ret', 'reserved input ret'), ('extra", "extra', 'duplicate input extra')]:
        bad = raw.split("spec caller")[0].replace('raw_args("extra")', f'raw_args("{slot}")')
        rejected(check(bad, 1, *flags, expected={HELPER: "unproved"})[HELPER], reason)
    bad = raw.split("spec caller")[0].replace("ret := args", "ret := extra")
    rejected(check(bad, 1, *flags, expected={HELPER: "unproved"})[HELPER],
             "surplus input occurs in body")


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


def reduced_scope(flags):
    caller = """spec caller() [[ emp ]] [[ (ret == 1i) ]] normal
proc caller() { ret := 1i; return };
"""
    for post, target in [
        ("{{ #w }} == {{ 1i }}", "{{ #w }}"),
        ("ret == {{ 1i i+ 1i, #w }}", "{{ 1i i+ 1i, #w }}"),
    ]:
        scope = "{{ 1i }}" if target == "{{ #w }}" else "{{ 2i, 1i }}"
        source = f"""spec helper()
[[ emp ]] [[ ({post}) ]] verify_scope(tmp; {target}) normal
proc helper() {{ tmp := {scope}; ret := tmp; return }};
""" + caller
        for selected in ["helper", "caller"]:
            opts = [*flags, "--proc=" + selected]
            check(source, 0, *opts)
            check(source, 0, *opts, expected={("procedure", selected, 0): "proved"})
            # The witness alone cannot authorize a different source list.
            detached = source.replace("tmp; " + target, "tmp; {{ 9i, #w }}")
            for mode in [[], ["--total"]]:
                check(detached, 1, *opts, *mode, message="target is not the public scope expression")


def input_names(flags):
    for header, formals, value, reason in [
        ("(a,y,x)", "(a,x,y)", "1i", "position 2: contract y, procedure x"),
        ("(a)", "(a,x)", "1i", "position 2: contract <missing>, procedure x"),
        ("(a,y)", "(a)", "1i", "position 2: contract y, procedure <missing>"),
        ('() raw_args("first", "extra")', "()", "extra", "surplus input occurs in body: extra"),
        ('(x) raw_args("different")', "(x)", "1i", "position 1: contract x, raw_args different"),
        ("(x) raw_args()", "(x)", "1i", "position 1: contract x, raw_args <missing>"),
        ('(x) raw_args("x", "bad-slot")', "(x)", "1i", 'invalid input name "bad-slot"'),
    ]:
        source = f"""spec helper{header}
[[ emp ]] [[ (ret == 1i) ]] normal
proc helper{formals} {{ ret := {value}; return }};
"""
        check(source, 1, *flags, message=reason)
        row = check(source, 1, *flags, expected={HELPER: "unproved"})[HELPER]
        rejected(row, reason)
        assert row["diagnostic"]["msg"].startswith("helper case 0 PRE: "), row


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


def scopes(flags):
    def contract(pre):
        return f"""spec helper(x) [[ {pre} ]] [[ (ret == x) ]] normal
proc helper(x) {{ ret := x; return }};
"""

    def invalid(source, reason):
        check(source, 1, *flags, message=reason)
        row = check(source, 1, *flags, expected={HELPER: "unproved"})[HELPER]
        rejected(row, "helper case 0 PRE: " + reason)

    for loc in ["_$l_obj", "_$l_#obj"]:
        invalid(contract("(false) * ({{ " + loc + " }} == #xs)"),
                "explicit abstract location " + loc)
    for value in ["$lobj", "#loc_0"]:
        source = contract(f"(x == {value})")
        check(source, 0, *flags)
        check(source, 0, *flags, expected={HELPER: "proved"})

    for definitions, pre in [
        ("pred P(): emp; guard: (x == 1i);", "P()"),
        ("pred P(): (x == 1i); pred Q(): emp;", "P() -* Q()"),
        ("pred P(): (x == 1i); pred Q(): emp;", "Q() -* P()"),
        ("pred P(): Q(), (x == 1i); pred Q(): P();", "Q()"),
        ("pred P(): Q(x); pred Q(y): emp;", "P()"),
    ]:
        invalid(definitions + "\n" + contract(pre), "predicate P: undeclared input x")
    invalid("pred P(y): emp;\n" + contract("P(z)"), "undeclared input z")
    # Each referring case owns its diagnostic, even for the same predicate.
    source = """pred P(): (x == 0i);
spec helper(x) [[ P() ]] [[ (ret == x) ]] normal;
[[ (false) * P() ]] [[ (ret == x) ]] normal
proc helper(x) { ret := x; return };
"""
    second = ("procedure", "helper", 1)
    rows = check(source, 1, *flags, expected={HELPER: "unproved", second: "unproved"})
    for key in [HELPER, second]:
        rejected(rows[key], f"helper case {key[2]} PRE: predicate P: undeclared input x")

    legal = "pred P(a,b): (a == b);\n" + contract("P(x,x)")
    check(legal, 0, *flags)
    check(legal, 0, *flags, expected={HELPER: "proved"})


def call_forms(name, args):
    tail = ", " + args if args else ""
    return [f'"{name}"({args})', f'apply({{{{ "{name}"{tail} }}}})']


def arity(flags):
    mismatch = "helper requires exact call arity"
    for formal, args, adapted in [("", "1i", ""), ("x", "", "undefined")]:
        helper = f"""spec helper({formal}) [[ emp ]] [[ (ret == {{{{ {formal} }}}}) ]] normal
proc helper({formal}) {{ ret := args; return }};
"""

        def program(command, claim):
            return helper + f"""spec caller() [[ emp ]] [[ (ret == {{{{ {claim} }}}}) ]] normal
proc caller() {{ {command}; return }};
"""

        for wrong, exact in zip(call_forms("helper", args), call_forms("helper", adapted)):
            call = f"ret := {wrong}"
            for mode in [[], ["--total", ORDER]]:
                check(program(call, adapted), 124, *flags, *mode, message=mismatch)
                check(program(f"ret := {exact}", adapted), 0, *flags, *mode)
            # A real body pads missing formals, but args sees the original vector.
            for command, mode in [("symb_exec; " + call, []),
                                  (call, ["--total", "--closed-entry", "--proc=caller"])]:
                check(program(command, args), 0, *flags, *mode)
                check(program(command, adapted), 1, *flags, *mode,
                      message="Couldn't satisfy postcondition")

        def parallel(second):
            return program(f'par [ok := "helper"({adapted}); ret := "helper"({second})]',
                           adapted)

        check(parallel(args), 124, *flags, message=mismatch)
        check(parallel(adapted), 0, *flags, message="All specs succeeded")
        check(parallel(adapted), 124, *flags, "--total",
              message="operation outside the totality fragment")


def incomplete_arity(flags):
    contract = """incomplete spec helper(x)
[[ (x == 0i) ]] [[ (ret == {{ x }}) ]] normal
"""
    body = "proc helper(x) { ret := args; return };\n"
    caller = """spec caller() [[ emp ]] [[ (ret == {{ CLAIM }}) ]] normal
proc caller() { ret := CALL; return };
"""
    # A surplus call can satisfy the PRE after truncation. Never try that
    # summary, even when it would succeed on the adapted arguments.
    mismatch = "helper requires exact call arity"
    for args, adapted in [("", "undefined"), ("1i, 2i", "1i"), ("0i, 2i", "0i")]:
        for call in call_forms("helper", args):
            proof = caller.replace("CALL", call)
            check(contract + body + proof.replace("CLAIM", args), 0, *flags)
            check(contract + body + proof.replace("CLAIM", adapted), 1, *flags,
                  message="Couldn't satisfy postcondition")
            check("axiomatic " + contract + proof.replace("CLAIM", adapted),
                  124, *flags, message=mismatch)
        par = f'par [ok := "helper"(0i); ret := "helper"({args})]'
        check(contract + body + caller.replace("ret := CALL", par).replace("CLAIM", adapted),
              124, *flags, message=mismatch)

    # Exact calls still use the existing fallback when the PRE fails.
    for call in call_forms("helper", "1i"):
        check(contract + body + caller.replace("CALL", call).replace("CLAIM", "1i"),
              0, *flags)

    recursive = contract.replace("{{ x }}", "{{ }}") + """proc helper(x) {
  goto [x == 0i] step done;
step: ret := "helper"(); return;
done: ret := args; return
};"""
    check(recursive, 0, *flags)
    cycle = contract + 'proc helper(x) { ret := "helper"(0i, 2i); return };'
    check(cycle, 124, *flags, message="incomplete summary fallback exhausted")


def fallback_budget(flags):
    # Each successful id summary consumes one branch. The default limit is
    # 100. Exhaustion can happen in the helper or after it returns.
    source = """spec id() [[ emp ]] [[ (ret == 1i) ]] normal
proc id() { ret := 1i; return };
incomplete spec helper(x) [[ (x == DEPTH) ]] [[ (ret == {{ x }}) ]] normal
proc helper(x) {
  a := args; goto [a == {{ DEPTH }}] done step;
step: goto [x i> 0i] recurse done;
recurse: y := "id"(); z := "helper"(x i- 1i, 1i);
done: ret := args; return
};
spec caller() [[ emp ]] [[ (ret == {{ 999i }}) ]] normal
proc caller() { ret := "helper"(DEPTH, 1i); AFTER return };"""
    near_limit = source.replace("DEPTH", "99i")
    check(near_limit.replace("AFTER", ""), 1, *flags,
          message="Couldn't satisfy postcondition")
    for program in [source.replace("DEPTH", "100i").replace("AFTER", ""),
                    near_limit.replace("AFTER", 'y := "id"();')]:
        check(program, 124, *flags, message="branch budget exhausted after incomplete summary fallback")


def recursive_arity(flags):
    source = """spec count(n)
[[ (n == #n) * types(#n : Int) * (0i i<= #n) ]]
[[ (ret == {{ n }}) ]] variant(n) normal
proc count(n) {
  goto [n i> 0i] step done;
step: tmp := CALL;
done: ret := args; return
};"""
    raw = source.replace("spec count(n)", 'spec count(n) raw_args("n", "extra")')
    raw = raw.replace("ret == {{ n }}", "ret == {{ n, extra }}")
    for program, missing, extra, suffix in [
        (source, "", "n, true", ""),
        (raw, "n", "n, true, true", ", true"),
    ]:
        # A wrong count takes precedence over a nondecreasing rank.
        for args in [missing, extra]:
            for call in call_forms("count", args):
                check(program.replace("CALL", call), 124, *flags, "--total",
                      message="count requires exact call arity")
        for call in call_forms("count", "n i- 1i" + suffix):
            check(program.replace("CALL", call), 0, *flags, "--total",
                  message="All total procedure specs succeeded")
        for call in call_forms("count", "n" + suffix):
            check(program.replace("CALL", call), 1, *flags, "--total",
                  message="variant is not a strictly smaller natural integer")


def raw_arity(flags):
    helper = """spec helper(x) raw_args("x", "extra")
[[ (extra == #n) * types(#n : Int) ]] [[ (ret == {{ x, #n }}) ]] normal
proc helper(x) { ret := args; return };
"""
    caller = """spec caller() [[ emp ]] [[ (ret == {{ undefined, 1i }}) ]] normal
proc caller() { ret := CALL; return };
"""
    for args in ["undefined", "undefined, 1i, true", "undefined, 1i"]:
        exact = args == "undefined, 1i"
        for call in call_forms("helper", args):
            check(helper + caller.replace("CALL", call), 0 if exact else 124,
                  *flags, "--total", ORDER, message="All total procedure specs succeeded"
                  if exact else "helper requires exact call arity")
    reason = "raw argument interfaces require total verification of a non-entry helper"
    check(helper, 124, *flags, message=reason)
    check(helper.replace("helper", "main"), 124, *flags, "--total", message=reason)
    check(helper, 124, *flags, "--total", "--closed-initializer=helper",
          message="closed entry/initializer cannot declare raw argument inputs")


def partial_inputs():
    # Keep predicate locals fresh even if the source uses allocator spellings.
    collision = """pure pred P(x : Int) : types(#z : Int) * (#z == 0i);
spec answer(y)
[[ (y == 0i) ]] [[ (ret == 0i) ]] normal;
[[ (y == #lvar_0) * types(#lvar_0 : Int) * (#lvar_0 == 1i) * P(y) ]]
[[ (ret == 1i) ]] normal
proc answer(y) { ret := 0i; return };"""
    for witness in ["#lvar_0", "#w"]:
        source = collision.replace("#lvar_0", witness)
        for flags in [[], ["--no-unfold"]]:
            check(source, 1, *flags, message="Obtained 2 symbolic tests",
                  once=("Couldn't satisfy postcondition",))
            check(source.replace("ret := 0i", "ret := y"), 0, *flags,
                  message="Obtained 2 symbolic tests")

    # An unused argument remains a fixed input even after Ignore becomes emp.
    dropped = """pure pred Ignore(x) : emp;
spec answer(y) [[ Ignore(#lvar_y) ]] [[ (ret v== #lvar_y) ]] normal
proc answer(y) { ret := y; return };"""
    check(dropped, 1, message="Couldn't satisfy postcondition")
    check(dropped.replace("ret v== #lvar_y", "ret v== y"), 0)

    # These cases expand to identical text. Only the first fixes #w.
    siblings = """pure pred Ignore(x) : emp;
spec answer(y)
[[ Ignore(#w) ]] [[ (#w == 1i) ]] normal;
[[ emp ]] [[ (#w == 1i) ]] normal
proc answer(y) { ret := y; return };"""
    check(siblings, 1, message="Obtained 2 symbolic tests",
          once=("Couldn't satisfy postcondition",))
    check(siblings.replace("Ignore(#w)", "Ignore(#v)"), 0,
          message="Obtained 2 symbolic tests")

    fixed = """spec answer(y)
[[ (y v== #lvar_y) * types(#lvar_y : Int) ]] [[ (ret == #lvar_y) ]] normal
proc answer(y) { ret := 0i; return };"""
    for flags in [[], ["--no-unfold"]]:
        check(fixed, 1, *flags, message="Couldn't satisfy postcondition")
        check(fixed.replace("ret := 0i", "ret := y"), 0, *flags)


def partial_equalities():
    # Reduction must keep constraints on inputs, even with internal spellings.
    constrained = """spec answer(y)
[[ (y v== #lvar_0) * (#lvar_0 == 1i) ]] [[ (ret v== #lvar_0) ]] normal
proc answer(y) { ret := y; return };"""
    independent = """pure pred Ignore(x;w) : emp;
spec answer(y) [[ Ignore(y;#lvar_y) ]] [[ (#lvar_y == 1i) ]] normal
proc answer(y) { ret := y; return };"""
    boolean = """pure pred Ignore(x;w) : emp;
spec answer(y) [[ Ignore(y;#b) ]] [[ (#b == true) * (#b == (ret == 0i)) ]] normal
proc answer(y) { ret := 0i; return };"""
    for flags in [[], ["--no-unfold"]]:
        for witness in ["#lvar_0", "#loc_0", "#w"]:
            source = constrained.replace("#lvar_0", witness)
            check(source, 0, *flags)
            # Type-derived constraints must still refer to the same witness.
            concrete = source.replace(f"ret v== {witness}", "ret == 1i")
            for value in ["1i", "{{ 1i }}", "undefined"]:
                check(concrete.replace("1i", value), 0, *flags)
            check(source.replace("ret := y", "ret := 0i"), 1, *flags,
                  message="Couldn't satisfy postcondition")
        for source in [independent, boolean]:
            check(source, 1, *flags, message="Couldn't satisfy postcondition")


def lemma_scope(flags):
    # Only the second expansion mentions x. Dropping it proves a false lemma.
    lemma = """pure pred P(a,b): (a == 0i), (a == 1i) * (b == 1i);
lemma Test(n) [[ P(#n,x) ]] [[ (#n == 0i) ]] [* *]"""
    if not flags:
        check(lemma, 1, "--lemma=Test", message="Obtained 2 symbolic tests",
              once=("Couldn't satisfy postcondition",))
        check(lemma.replace("(#n == 0i)", "emp"), 0, "--lemma=Test",
              message="Obtained 2 symbolic tests")
    # A folded call needs an output position to bind the local x.
    output = lemma.replace("a,b", "a;b").replace("#n,x", "#n;x")
    check(output, 1, *flags, "--lemma=Test", message="Couldn't satisfy postcondition")
    check(output.replace("(#n == 0i)", "emp"), 0, *flags,
          "--lemma=Test", message="All specs succeeded")
    check("lemma Test() [[ (x == 1i) ]] [[ emp ]] [* *]", 0, *flags,
          "--lemma=Test", message="All specs succeeded")


if __name__ == "__main__":
    partial_inputs()
    partial_equalities()
    for flags in [[], ["--no-unfold"]]:
        arity(flags)
        incomplete_arity(flags)
        fallback_budget(flags)
        recursive_arity(flags)
        raw_arity(flags)
        lemma_scope(flags)
        interfaces(flags)
        scopes(flags)
        imported_predicates(flags)
        unselected_metadata(flags)
        reduced_scope(flags)
        input_names(flags)
        overlay(flags)
    print("Procedure input controls passed")
