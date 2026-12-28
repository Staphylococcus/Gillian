"""Read one Gillian total report using only JSON and the expected case keys."""
import json


def read_report(path, expected):
    with open(path, encoding="utf-8") as stream:
        doc = json.load(stream)
    if (type(doc.get("version")) is not int or doc["version"] != 1
            or doc.get("complete") is not True):
        raise ValueError("Incomplete or unsupported total report")

    results = {}
    for case in doc["results"]:
        key = case["kind"], case["name"], case["index"]
        if (type(key[2]) is not int or key not in expected or key in results):
            raise ValueError("Unexpected or duplicate case")
        verdict = case["verdict"]
        if verdict in ("unknown", "vacuously_proved"):
            if not case.get("reason"):
                raise ValueError("Missing explanation")
        elif verdict == "unproved":
            if not case["diagnostic"]["msg"]:
                raise ValueError("Missing diagnostic")
        elif verdict != "proved":
            raise ValueError("Unexpected verdict")
        results[key] = case
    if results.keys() != expected:
        raise ValueError("Missing cases")
    return results
