"""Self-contained CLI controls. Pass the path to the gillian-js binary."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from client import read_report

BINARY = Path(sys.argv[1]).resolve()
FIXTURE = Path(__file__).with_name("mixed.gil").resolve()
HELPER = ("procedure", "helper", 1)
LEMMA = ("lemma", "Identity", 0)
EXPECTED = {
    LEMMA: "proved",
    ("procedure", "independent", 0): "proved",
    ("procedure", "independent", 1): "proved",
    ("procedure", "helper", 0): "proved",
    HELPER: "unproved",
    ("procedure", "caller", 0): "unknown",
    ("procedure", "impossible", 0): "vacuously_proved",
}


def verify(root, status, *args):
    result = subprocess.run([BINARY, "verify", FIXTURE, "-a", *args], cwd=root,
                            capture_output=True, timeout=30)
    assert result.returncode == status, (args, result.stdout, result.stderr)


def rejected(path, expected):
    try:
        read_report(path, expected)
    except ValueError:
        return
    raise AssertionError("Client accepted an unfinished or invalid report")


def mixed(root, name, *args):
    path = root / name
    verify(root, 124, "--total", "--proof-report", path, *args)
    results = read_report(path, set(EXPECTED))
    assert {k: v["verdict"] for k, v in results.items()} == EXPECTED
    assert all("bindings" not in v for k, v in results.items() if k != HELPER)
    return results


def selections(root):
    verify(root, 124, "--total")
    for flag in ("--t", "--to", "--tot", "--tota", "--total"):
        verify(root, 0, flag, "--proc=independent")
    assert not list(root.glob("*.json"))
    baseline = mixed(root, "off.json")
    assert "bindings" not in baseline[HELPER]
    before = mixed(root, "before.json", "--proof-dependency=helper:independent",
                   "--proof-witness=#n")
    after = mixed(root, "after.json", "--proof-dependency=independent:caller",
                  "--proof-witness=#missing", "--proof-witness=#n",
                  "--proof-witness=#n")
    independent = ("procedure", "independent", 0)
    assert list(before).index(independent) < list(before).index(HELPER)
    assert list(after).index(independent) > list(after).index(HELPER)
    witness = before[HELPER].pop("bindings")
    assert set(witness) == {"#n"} and witness["#n"]["type"] == "integer"
    assert int(witness["#n"]["value"]) >= 10
    assert after[HELPER].pop("bindings") == {
        **witness, "#missing": {"type": "unavailable"}}
    assert before == after == baseline

    for name, status in [("independent", 0), ("helper", 1), ("impossible", 124)]:
        path = root / (name + ".json")
        verify(root, status, "--total", "--proc=" + name, "--proof-report", path)
        expected = {key for key in EXPECTED if key[1] == name}
        assert read_report(path, expected) == {key: baseline[key] for key in expected}
    path = root / "procedures.json"
    verify(root, 124, "--total", "--procs-only", "--proof-report", path)
    read_report(path, set(EXPECTED) - {LEMMA})
    path = root / "explicit.json"
    verify(root, 0, "--total", "--proc=independent", "--proc=independent",
           "--lemma=Identity", "--proof-report", path)
    read_report(path, {key for key in EXPECTED if key[1] in {"Identity", "independent"}})


def invalid(root):
    path = root / "invalid.json"
    verify(root, 124, "--proof-report", path)
    verify(root, 124, "--total", "--proof-witness=#n")
    verify(root, 124, "--total", "--incremental", "--proof-report", path)
    verify(root, 124, "--total", "--proof-report", path, "--proof-witness=n")
    verify(root, 124, "--total", "--proof-report", path, "--proc=absent")
    assert not path.exists()
    verify(root, 124, "--total", "--proof-report", path, "--lemma=Identity")
    rejected(path, {LEMMA})
    original = path.read_bytes()
    verify(root, 124, "--total", "--proof-report", path, "--proc=independent")
    assert path.read_bytes() == original


def bad_documents(root):
    doc = json.loads((root / "off.json").read_bytes())
    rows = doc["results"]
    path = root / "modified.json"
    for change in ({"version": 2}, {"complete": False}, {"complete": 1},
                   {"results": rows[:-1]}, {"results": rows + [rows[0]]},
                   {"results": [dict(rows[0], index=10)] + rows[1:]}):
        path.write_text(json.dumps({**doc, **change}))
        rejected(path, set(EXPECTED))
    path.write_text(json.dumps(doc)[:-1])
    rejected(path, set(EXPECTED))


def interrupt(root):
    # Lemmas finish first. Give the observer time to stop the next group by
    # adding independent integer proofs, without a test switch in the verifier.
    fixture = root / "interrupt.gil"
    extra = "".join(f"""
spec extra{i}(n)
[[ (n == #n) * types(#n : Int) * (#n i< {i}i) ]] [[ (ret i< {i + 1}i) ]] normal
proc extra{i}(n) {{ ret := n; return }};
""" for i in range(48))
    fixture.write_text(FIXTURE.read_text() + extra)
    path = root / "interrupted.json"
    with subprocess.Popen([BINARY, "verify", fixture, "-a", "--total",
                           "--proof-report", path], cwd=root,
                          stdout=subprocess.DEVNULL) as process:
        try:
            deadline = time.monotonic() + 30
            while process.poll() is None and time.monotonic() < deadline:
                try:
                    doc = json.loads(path.read_bytes())
                except (FileNotFoundError, json.JSONDecodeError):
                    doc = {}
                if doc.get("results"):
                    assert doc["results"][0]["verdict"] == "proved"
                    assert doc["complete"] is False
                    break
                time.sleep(0.001)
            else:
                raise AssertionError("No provisional proof before exit or timeout")
        finally:
            process.kill()
    assert process.returncode < 0
    # Even a client interested only in the first, already successful case
    # must reject the entire report.
    rejected(path, {LEMMA})


with tempfile.TemporaryDirectory() as directory:
    root = Path(directory)
    selections(root)
    invalid(root)
    bad_documents(root)
    interrupt(root)
print("Total report controls passed")
