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


def verify(source, flags, code, message, *, library="", cases=None):
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "input.gil").write_text(source)
        if library:
            (root / "library.gil").write_text(library)
        report = root / "report.json"
        args = [BINARY, "verify", "-a", "input.gil", *flags]
        if "--total" in flags:
            args.extend(["--proof-report", report])
        run = subprocess.run(args, cwd=root, capture_output=True, text=True, timeout=30)
        output = run.stdout + run.stderr
        assert run.returncode == code and message in output, (flags, source, library, output)
        if code == 2:
            assert ("library.gil " if library else "input.gil ") in output, output
            assert not report.exists() or json.loads(report.read_text())["complete"] is False
        elif "--total" in flags:
            assert cases is not None, "Missing expected proof cases"
            expected = {("procedure", name, 0): verdict for name, verdict in cases.items()}
            rows = read_report(report, set(expected))
            assert {k: row["verdict"] for k, row in rows.items()} == expected, rows


def incompatible(flags):
    for inclusion, reverse in product(["", IMPORT, 'import "library.gil";\n'], [False, True]):
        declarations = ["pred P(): emp;", "pred P(x): (x == 0i);"]
        if reverse:
            declarations.reverse()
        unit = "\n".join(declarations) + "\n"
        verify((inclusion or unit) + CALLER, flags, 2,
               "Incompatible arities for predicate P: 0 and 1",
               library=unit if inclusion else "")


def alternatives(flags):
    unfold = "unfold Choice(x); " if "--no-unfold" in flags else ""
    clauses = "pred Choice(x): (x == 0i); pred Choice(x): (x == 1i);\n"
    for claim in ["0i", "1i", "x"]:
        helper = f"""spec helper(x) [[ Choice(x) ]] [[ (ret == {claim}) ]] normal
proc helper(x) {{ {unfold}ret := x; return }};
"""
        valid = claim == "x"
        verify(IMPORT + CALLER, flags, int(not valid),
               "" if valid else "Couldn't satisfy postcondition", library=clauses + helper,
               cases={"caller": "proved", "helper": "proved" if valid else "unproved"})
        if not valid:
            local = f"pred Choice(x): (x == {claim});\n"
            verify(IMPORT + local + CALLER, flags, 0, "", library=clauses + helper,
                   cases={"caller": "proved", "helper": "proved"})


def axioms(flags):
    for first, second in [(AXIOM, AXIOM), (AXIOM, TWO_CASES), (TWO_CASES, AXIOM)]:
        unit = first + "\n" + second + "\n"
        reason = "Duplicate axiomatic specification for caller"
        verify(unit + CALLER, flags, 2, reason)
        verify(IMPORT + CALLER, flags, 2, reason, library=unit)
    attached = TWO_CASES + "\n" + CALLER
    verify(attached, flags, 0, "", cases={"caller": "proved"})
    if "--total" in flags:
        verify(attached.replace("ret := 1i", "ret := 0i"), flags, 1,
               "Couldn't satisfy postcondition", cases={"caller": "unproved"})
    else:
        verify(TWO_CASES + "\nproc caller() { ret := 1i; return };", flags, 0,
               "All specs succeeded")


if __name__ == "__main__":
    for mode, unfold in product([[], ["--total"]], [[], ["--no-unfold"]]):
        for check in [incompatible, alternatives, axioms]:
            check(mode + unfold)
    print("Declaration linking controls passed")
