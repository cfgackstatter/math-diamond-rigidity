#!/usr/bin/env python3
"""Check that Challenge.lean and Solution.lean agree.

This is a local check, not the Comparator tool. It reads `comparator.json`,
asks Lean to print every definition and every theorem type from both
modules, and requires that

1. the printed definitions and theorem types are identical,
2. every theorem of the solution depends only on the permitted axioms,
3. no file of the proved library contains `sorry`.

Run from the project root after `lake build`:

    python3 scripts/compare_challenge.py
"""

import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
NAMESPACE = "DiamondRigidity"
DEFINITIONS = [
    "lorentz",
    "frame",
    "sign",
    "Tensor₂",
    "Tensor₄",
    "IsWeyl",
    "weylSq",
    "weylK",
    "weylE",
]
AXIOM_LINE = re.compile(r"^'(?P<name>[^']+)' (?P<rest>.*)$")


def lean_output(module, theorems):
    lines = [
        f"import {module}",
        "set_option pp.fullNames true",
        "set_option pp.universes true",
        "set_option pp.proofs true",
    ]
    lines += [f"#print {NAMESPACE}.{name}" for name in DEFINITIONS]
    lines += [f"#check @{name}" for name in theorems]
    lines += [f"#print axioms {name}" for name in theorems]
    path = ROOT / ".lake" / f"compare_{module}.lean"
    path.write_text("\n".join(lines) + "\n")
    result = subprocess.run(
        ["lake", "env", "lean", str(path)],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    path.unlink()
    if result.returncode != 0:
        sys.exit(f"lean failed on {module}:\n{result.stdout}\n{result.stderr}")
    return result.stdout


def split(output):
    """Return (statement text, {theorem: axiom set})."""
    statements = []
    axioms = {}
    pending = None
    for line in output.splitlines():
        match = AXIOM_LINE.match(line)
        if match and ("depend" in match["rest"]):
            pending = match["name"]
            axioms[pending] = match["rest"]
            continue
        if pending is not None and not line.startswith(("def ", "theorem ", "@", "'")):
            axioms[pending] += " " + line.strip()
            continue
        pending = None
        statements.append(line)
    parsed = {}
    for name, rest in axioms.items():
        inside = re.search(r"\[(.*)\]", rest)
        names = re.split(r",\s*", inside[1]) if inside else []
        # `pp.universes` prints `Classical.choice.{u}`; drop the universe suffix.
        parsed[name] = {re.sub(r"\.\{[^}]*\}$", "", axiom) for axiom in names}
    return "\n".join(statements), parsed


def main():
    config = json.loads((ROOT / "comparator.json").read_text())
    theorems = config["theorem_names"]
    permitted = set(config["permitted_axioms"])

    challenge, challenge_axioms = split(lean_output(config["challenge_module"], theorems))
    solution, solution_axioms = split(lean_output(config["solution_module"], theorems))

    failures = []
    if challenge != solution:
        failures.append("definitions or theorem types differ")
        for a, b in zip(challenge.splitlines(), solution.splitlines()):
            if a != b:
                print("challenge:", a)
                print("solution: ", b)
    for name in theorems:
        if name not in solution_axioms:
            failures.append(f"no axiom report for {name}")
        elif not solution_axioms[name] <= permitted:
            failures.append(f"{name} uses {sorted(solution_axioms[name] - permitted)}")
        if "sorryAx" not in challenge_axioms.get(name, set()):
            failures.append(f"challenge statement {name} is not a `sorry` placeholder")

    library = sorted((ROOT / "DiamondRigidity").rglob("*.lean")) + [
        ROOT / "DiamondRigidity.lean",
        ROOT / "Solution.lean",
    ]
    for path in library:
        code = re.sub(r"/-.*?-/", "", path.read_text(), flags=re.S)
        code = re.sub(r"--.*", "", code)
        if re.search(r"\bsorry\b", code):
            failures.append(f"`sorry` in {path.relative_to(ROOT)}")

    print(f"definitions compared: {len(DEFINITIONS)}")
    print(f"theorems compared:    {len(theorems)}")
    used = sorted(set().union(*solution_axioms.values())) if solution_axioms else []
    print(f"axioms used by the solution: {used}")
    print(f"library files scanned for sorry: {len(library)}")
    if failures:
        for failure in failures:
            print("FAIL:", failure)
        sys.exit(1)
    print("OK: Challenge and Solution agree.")


if __name__ == "__main__":
    main()
