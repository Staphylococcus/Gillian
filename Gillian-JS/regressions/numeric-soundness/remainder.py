"""Run the Number remainder contracts against a source-built gillian-js."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time


SOURCE = Path(__file__).resolve().with_name("remainder.js")
RUNTIME = SOURCE.parents[2] / "runtime"
POST = "Couldn't satisfy postcondition"


def verify(binary, procedure, diagnostic=None, *options):
    with tempfile.TemporaryDirectory() as work:
        report = Path(work) / "report.json"
        command = [
            binary, "verify", SOURCE, "--total", "--proc", procedure,
            "--proof-report", report, *options,
        ]
        for directory in ("JSLogic", "JS2JSIL", "ES5"):
            command.extend(["-R", RUNTIME / directory])
        start = time.monotonic()
        result = subprocess.run(command, cwd=work, capture_output=True,
                                text=True, timeout=60)
        elapsed = time.monotonic() - start
        expected = "proved" if diagnostic is None else "unproved"
        if result.returncode != (0 if diagnostic is None else 1):
            raise RuntimeError(result.stdout + result.stderr)
        doc = json.loads(report.read_text())
        case, = doc["results"]
        if (doc["version"] != 1 or doc["complete"] is not True
                or case["kind"] != "procedure" or case["name"] != procedure
                or case["index"] != 0 or case["verdict"] != expected
                or case.get("diagnostic", {}).get("msg") != diagnostic):
            raise RuntimeError(doc)
        print(procedure, *options, expected, f"{elapsed:.2f}s", flush=True)


if __name__ == "__main__":
    exe = Path(sys.argv[1]).resolve()
    verify(exe, "fraction")
    verify(exe, "wrongFraction", POST)
    verify(exe, "inclusiveUpper", POST)
    verify(exe, "integerTest")
    verify(exe, "fractional")
    verify(exe, "negativeRemainder")
    verify(exe, "wrongSign", POST)
    verify(exe, "integerWrongSign", POST)
    verify(exe, "integerExactMultiple")
    verify(exe, "wrongZero", POST)
    verify(exe, "zeroDivisor")
    verify(exe, "zeroDivisor", "Terminated with flag error instead of normal",
           "--forbid-div-by-zero")
