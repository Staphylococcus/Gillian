"""ROA-6842 linking controls. Pass the gillian-js executable."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from client import read_report

BINARY = Path(sys.argv[1]).resolve()
CALLER = """spec caller() [[ emp ]] [[ (ret == 1i) ]] normal
proc caller() { ret := 1i; return };
"""
IMPORT = 'import verify "library.gil";\n'
AXIOM = "axiomatic spec caller() [[ emp ]] [[ emp ]] normal"
TWO_CASES = AXIOM + ";\n[[ emp ]] [[ emp ]] normal"


def check(source, flags, code, message, *, library="", cases=None, command="verify"):
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "input.gil").write_text(source)
        if library:
            (root / "library.gil").write_text(library)
        report = root / "report.json"
        args = [BINARY, command, "-a", "input.gil", *flags]
        if "--total" in flags:
            args.extend(["--proof-report", report])
        run = subprocess.run(args, cwd=root, capture_output=True, text=True, timeout=30)
        output = run.stdout + run.stderr
        assert run.returncode == code and message in output, (
            command, flags, source, library, run.returncode, output)
        if code == 2:
            assert ("library.gil " if library else "input.gil ") in output, output
            assert not report.exists() or json.loads(report.read_text())["complete"] is False
        elif "--total" in flags:
            assert cases is not None, "Missing expected proof cases"
            expected = {("procedure", name, 0): verdict for name, verdict in cases.items()}
            rows = read_report(report, set(expected))
            assert {k: row["verdict"] for k, row in rows.items()} == expected, rows


def act_arities():
    body = "bispec main(): [[ emp ]] proc main() { ret := 1i; return };"
    zero, one = "pred P(): emp;", "pred P(x): (x == 0i);"
    units = [(zero + one, 2), (one + zero, 2), (zero, 0), (one, 0), (one + one, 0)]
    for imported in [False, True]:
        for unit, code in units:
            prefix = 'import "library.gil";\n' if imported else unit
            check(prefix + body, [], code,
                  "Incompatible arities for predicate P: 0 and 1" if code else "",
                  command="act", library=unit if imported else "")


def sibling_purity(flags):
    # A pure hint cannot duplicate the cell through a resource-free sibling.
    # The pure branch is infeasible at 42, so the write consumes the old cell.
    pure = "pure nounfold pred Cell(obj; value): (value == 0i);"
    heap = 'pure nounfold pred Cell(obj; value): <Cell>(obj, "x"; value);'
    orders = [(pure, heap), (heap, pure)]
    for alias, imported, order in product([False, True], [True, False], orders):
        unit = "\n".join(order) + "\n"
        if alias:
            unit += "pure nounfold pred Alias(obj; value): Cell(obj; value);\n"
        name = "Alias" if alias else "Cell"
        unwrap = "unfold Alias(obj, 42i);" if alias else ""
        prefix = 'import "library.gil";\n' if imported else unit
        library = unit if imported else ""
        # Fold the new resource explicitly, as in predicate-totality/heap-cell.gil.
        fold = "fold Cell(obj, 7i);" + (" fold Alias(obj, 7i);" if alias else "")
        for value, finish in [(42, ""), (7, fold)]:
            source = prefix + f"""
spec answer(obj)
[[ (obj v== #obj) * {name}(#obj; 42i) ]] [[ (ret == 7i) * {name}(#obj; {value}i) ]] normal
proc answer(obj) {{
  {unwrap}
  unfold Cell(obj, 42i);
  ignored := [SetCell](obj, "x", 7i);
  cell := [GetCell](obj, "x");
  ret := l-nth(cell, 2i);
  {finish}
  return
}};
"""
            if value == 42:
                check(source, flags, 1, "Couldn't satisfy postcondition",
                      library=library, cases={"answer": "unproved"})
            else:
                check(source, flags, 0, "", library=library, cases={"answer": "proved"})

    # Genuine resource-free predicates still support repeated unfolding.
    choice = """pure nounfold pred Choice(n : Int): (n == 0i);
pure nounfold pred Choice(n : Int): (n == 1i);
"""
    caller = """spec answer(n)
[[ (n == #n) * Choice(#n) ]] [[ ((ret == 0i) or (ret == 1i)) ]] normal
proc answer(n) { unfold Choice(n); unfold Choice(n); ret := n; return };
"""
    check(IMPORT + caller, flags, 0, "", library=choice, cases={"answer": "proved"})


def incompatible(flags):
    for inclusion, reverse in product(["", IMPORT, 'import "library.gil";\n'], [False, True]):
        declarations = ["pred P(): emp;", "pred P(x): (x == 0i);"]
        if reverse:
            declarations.reverse()
        unit = "\n".join(declarations) + "\n"
        check((inclusion or unit) + CALLER, flags, 2,
              "Incompatible arities for predicate P: 0 and 1",
              library=unit if inclusion else "")


def sibling_headers(flags):
    plain = "nounfold pred Choice(x): (x == 0i);"
    other = "nounfold pred Choice(y): (y == 1i);"
    guarded = other + " guard: (0i == 1i);"
    fold = CALLER.replace("ret := 1i", "fold Choice(1i); unfold Choice(1i); ret := 1i")
    conflicts = [
        (plain, guarded, "guards"),
        (plain + " guard: emp;", guarded, "guards"),
        (plain, "abstract pred Choice(x);", "abstract status"),
        (plain, "pred Choice(; y): (y == 1i);", "input/output positions"),
        ("pred Choice(x : Int): (x == 0i);", other, "parameter types"),
        ("pred Choice(x : Int): (x == 0i);", "pred Choice(y : Bool): (y == true);",
         "parameter types"),
    ]
    facts = plain + " facts: (x == 0i);"
    if "--total" not in flags:
        conflicts.append((facts, other, "facts"))
    for (a, b, field), imported, reverse in product(conflicts, [True, False], [False, True]):
        unit = "\n".join([b, a] if reverse else [a, b]) + "\n"
        check((IMPORT if imported else unit) + fold, flags, 2,
              f"Incompatible {field} for predicate Choice", library=unit if imported else "")
    if not flags:
        body = 'import "library.gil"; bispec main(): [[ emp ]] proc main() { ret := 1i; return };'
        for a, b, field in conflicts:
            check(body, [], 2, f"Incompatible {field} for predicate Choice",
                  command="act", library=a + "\n" + b)

    # Renaming the formal leaves the shared guard and facts unchanged.
    shared = plain + " facts: (x == x); guard: (x == x);\n"
    shared += other + " facts: (y == y); guard: (y == y);"
    check(IMPORT + CALLER, flags, 0, "", library=shared, cases={"caller": "proved"})
    if "--total" in flags:
        check(IMPORT + fold, flags, 124, "abstract or guarded predicate folding",
              library=shared, cases={"caller": "unknown"})
        # Total proofs ignore user facts on every clause.
        check(IMPORT + fold, flags, 0, "", library=facts + "\n" + other,
              cases={"caller": "proved"})


def alternatives(flags):
    unfold = "unfold Choice(x); " if "--no-unfold" in flags else ""
    clauses = "pred Choice(x): (x == 0i); pred Choice(x): (x == 1i);\n"
    for claim in ["0i", "1i", "x"]:
        helper = f"""spec helper(x) [[ Choice(x) ]] [[ (ret == {claim}) ]] normal
proc helper(x) {{ {unfold}ret := x; return }};
"""
        valid = claim == "x"
        check(IMPORT + CALLER, flags, int(not valid),
              "" if valid else "Couldn't satisfy postcondition", library=clauses + helper,
              cases={"caller": "proved", "helper": "proved" if valid else "unproved"})
        if not valid:
            local = f"pred Choice(x): (x == {claim});\n"
            check(IMPORT + local + CALLER, flags, 0, "", library=clauses + helper,
                  cases={"caller": "proved", "helper": "proved"})


def axioms(flags):
    for first, second in [(AXIOM, AXIOM), (AXIOM, TWO_CASES), (TWO_CASES, AXIOM)]:
        unit = first + "\n" + second + "\n"
        reason = "Duplicate axiomatic specification for caller"
        check(unit + CALLER, flags, 2, reason)
        check(IMPORT + CALLER, flags, 2, reason, library=unit)
    attached = TWO_CASES + "\n" + CALLER
    check(attached, flags, 0, "", cases={"caller": "proved"})
    if "--total" in flags:
        check(attached.replace("ret := 1i", "ret := 0i"), flags, 1,
              "Couldn't satisfy postcondition", cases={"caller": "unproved"})
    else:
        check(TWO_CASES + "\nproc caller() { ret := 1i; return };", flags, 0,
              "All specs succeeded")


if __name__ == "__main__":
    act_arities()
    for unfold in [[], ["--no-unfold"]]:
        sibling_purity(["--total", *unfold])
        for mode in [[], ["--total"]]:
            for test in [incompatible, sibling_headers, alternatives, axioms]:
                test(mode + unfold)
    print("Declaration linking controls passed")
