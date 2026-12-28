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


def verify(root, status, *args, fixture=FIXTURE):
    result = subprocess.run([BINARY, "verify", fixture, "-a", *args], cwd=root,
                            capture_output=True, timeout=30)
    assert result.returncode == status, (args, result.stdout, result.stderr)
    return result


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


def late_bindings(root):
    fixture = root / "late.gil"
    answer = ("procedure", "answer", 0)
    caller = ("procedure", "caller", 0)
    independent = ("procedure", "independent", 0)
    pick = ("lemma", "Pick", 0)
    bound = "apply Pick() [bind: #w]; ret := 0i; return"
    failed = "apply Pick() [bind: #w]; ret := 2i; return"
    missing = "ret := 0i; return"
    # A missing binding must neither inherit a sibling's plan nor hide its failure.
    cases = [(bound, bound, "proved"), (bound, missing, "unknown"),
             (missing, bound, "unknown"), (failed, missing, "unproved"),
             (missing, failed, "unproved")]
    for i, (left, right, verdict) in enumerate(cases):
        fixture.write_text(f"""
lemma Pick() [[ emp ]] [[ (#neg v== 1i) ]] [existentials: #neg] [* *]
spec answer(n) [[ (n == #n) * types(#n : Int) ]]
[[ types(ret : Int, #w : Int) * (ret i< #w) ]] normal
proc answer(n) {{
  goto [n i> 0i] left right;
left: {left};
right: {right}
}};
spec caller() [[ emp ]] [[ (ret == 0i) ]] normal
proc caller() {{ x := "answer"(0i); ret := 0i; return }};
spec independent() [[ emp ]] [[ (ret == 0i) ]] normal
proc independent() {{ ret := 0i; return }};
""")
        path = root / f"late-{i}.json"
        verify(root, 0 if verdict == "proved" else 124, "--total",
               "--proof-report", path, fixture=fixture)
        results = read_report(path, {pick, answer, caller, independent})
        assert results[pick]["verdict"] == results[independent]["verdict"] == "proved"
        assert results[answer]["verdict"] == verdict
        assert results[caller]["verdict"] == ("proved" if verdict == "proved" else "unknown")
        if verdict == "unproved":
            assert results[answer]["diagnostic"]["msg"] == "Couldn't satisfy postcondition"

    ordinary = verify(root, 1, fixture=fixture)
    assert b"Failed to create matching plan" in ordinary.stdout + ordinary.stderr


def witness_orders(root):
    fixture = root / "orders.gil"
    zero = "(ret == #x) * (0.0 v== -0.0 - #x)"
    decimal = "(0.1 == #y) * (#y + 1.0 v== 1.1)"
    # More combinations than the per-state search budget permits.
    large = " * ".join(zero.replace("#x", f"#x{i}") for i in range(7))
    large += " * (not (#x6 v== -0.0))"
    fixture.write_text(f"""
spec answer() [[ emp ]] [[ {zero} * {decimal} ]] normal;
[[ emp ]] [[ {large} ]] normal;
[[ emp ]] [[ {zero} * {decimal} * (#y < #x) ]] normal
proc answer() {{ ret := 0.0; return }};
spec sibling(n) [[ (n == #n) * types(#n : Int) ]] [[ {large} ]] normal
proc sibling(n) {{
  goto [n i> 0i] left right;
left: assert (false); ret := 0.0; return;
right: ret := 0.0; return
}};
spec guarded(xs) [[ (xs == #xs) * types(#xs : List) ]]
[[ (ret == #x) * (0.0 == -0.0 - #x) *
   ((#x v== -0.0) or (l-len(l-sub(#xs, 1i, 0i)) == 0i)) *
   ((#x v== 0.0) or (l-len(l-sub(#xs, 2i, 0i)) == 0i)) ]] normal
proc guarded(xs) {{ ret := 0.0; return }};
""")
    success, exhausted, wrong = [("procedure", "answer", i) for i in range(3)]
    sibling = ("procedure", "sibling", 0)
    guarded = ("procedure", "guarded", 0)
    expected = {success, exhausted, wrong, sibling, guarded}
    path = root / "orders.json"
    verify(root, 124, "--total", "--proof-report", path, fixture=fixture)
    results = read_report(path, expected)
    assert results[success]["verdict"] == "proved"
    assert results[exhausted]["verdict"] == "unknown"
    assert "search limit" in results[exhausted]["reason"]
    assert results[wrong]["verdict"] == results[sibling]["verdict"] == "unproved"
    assert results[wrong]["diagnostic"]["msg"] == "Couldn't satisfy postcondition"
    assert results[sibling]["diagnostic"]["msg"].startswith("Pure assertion failed")
    # Positive zero fails the first slice. The negative-zero retry fails the second.
    assert results[guarded]["verdict"] == "unproved"
    message = results[guarded]["diagnostic"]["msg"]
    assert "l-sub(#xs, 1i, 0i)" in message and "l-sub(#xs, 2i, 0i)" not in message, message
    path = root / "orders-selected.json"
    verify(root, 124, "--total", "--proof-report", path, "--proof-witness=#x",
           fixture=fixture)
    selected = read_report(path, expected)
    for key in (wrong, sibling, guarded):
        assert selected[key].pop("bindings") == {"#x": {"type": "unavailable"}}
    assert selected == results


def invalid(root):
    path = root / "invalid.json"
    malformed = root / "malformed.gil"
    malformed.write_text("proc answer() { ret := ; return };")
    verify(root, 2, "--total", "--proof-report", path, fixture=malformed)
    assert not path.exists()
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
    late_bindings(root)
    witness_orders(root)
    invalid(root)
    bad_documents(root)
    interrupt(root)
print("Total report controls passed")
