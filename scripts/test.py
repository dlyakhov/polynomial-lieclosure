#!/usr/bin/env python3
"""Run the example computations and verify the axiom lists printed by Lean."""
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run_lean(args, source=None):
    result = subprocess.run(["lake", "env", "lean", *args], cwd=ROOT,
                            text=True, input=source, capture_output=True)
    if result.returncode:
        raise SystemExit(result.stdout + result.stderr)
    return result.stdout


def main():
    config = json.loads((ROOT / "comparator.json").read_text())
    permitted = set(config["permitted_axioms"])
    require(permitted == {"propext", "Quot.sound", "Classical.choice"}, "Unexpected axiom policy")
    expected = json.loads((ROOT / "verification/axiom-audits.json").read_text())
    require(len(expected["API"]) == 44 and len(expected["regression"]) == 13, "Wrong audit size")
    expected_names = set(expected["API"]) | set(expected["regression"]) | set(config["theorem_names"])
    require(set(config["definition_names"]) <= expected_names, "Missing definition audit")
    log = run_lean(["Tests/Regression.lean"])
    found = {}
    for name, deps in re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]", log):
        found[name] = {s.strip() for s in deps.split(",") if s.strip()}
    for name in re.findall(r"'([^'\n]+)' does not depend on any axioms", log):
        found[name] = set()
    require(set(found) == expected_names, f"Unexpected or missing declarations: {set(found) ^ expected_names}")
    for name, deps in found.items():
        require(deps <= permitted, f"Forbidden axioms on {name}: {deps - permitted}")
    for table in expected.values():
        for name, deps in table.items():
            require(set(deps) == found[name], f"Changed axiom set on {name}")
    print(f"PASS: {len(found)} axiom checks (8 compared theorems, 44 API declarations, 13 regression theorems)")
    for check in ("empty: CERTIFIED SOLVER PASS dimension 0", "quadratic: CERTIFIED SOLVER PASS dimension 3",
                  "Hermite: CERTIFIED HINT PASS", "invalid hint fallback: PASS"):
        require(check in log.splitlines(), f"Missing regression output: {check}")
        print(check)
    bundles = [json.loads(line.split(": ", 1)[1]) for line in log.splitlines()
               if line.startswith("CERTIFICATE_JSON: ")]
    reference = json.loads((ROOT / "verification/hermite-certificate.json").read_text())
    require(bundles == [reference], "Unexpected certificate or coefficient data")
    print("PASS: C1-C4 replay, negative controls and Hermite certificate C3/3250")
    examples = re.findall(r"\x60\x60\x60lean\n(.*?)\x60\x60\x60", (ROOT / "README.md").read_text(), re.S)
    require(len(examples) == 1, "Expected the standalone Lean example in README.md")
    require(run_lean(["--stdin"], examples[0]).strip() == "true", "README replay did not return true")
    print("PASS: README example")


if __name__ == "__main__":
    main()
