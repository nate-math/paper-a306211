"""Check the paper's Lean declarations. Python >= 3.11, elan and git.

In an extracted archive run `python3 verify.py --cache` next to lean/.
In the repository run `python3 verification/verify.py --cache`.
Omit --cache if the mathlib dependencies have already been built.
"""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib


HERE = Path(__file__).resolve().parent
ROOT = HERE if (HERE / "lean").is_dir() else HERE.parent
LEAN = ROOT / "lean"
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
NAME = re.compile(r"RunAppend(?:\.[A-Za-z_][\w']*)+")
AXIOMS = re.compile(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
    re.MULTILINE,
)


def names(claims):
    result = []
    for claim in claims:
        if claim["status"] == "checked":
            row = claim["declarations"]
            if not row or any(not NAME.fullmatch(n) for n in row):
                raise ValueError(f"Bad declarations for {claim['result']}")
            result.extend(row)
        elif claim["status"] not in ("computational", "prose"):
            raise ValueError(f"Unexpected status for {claim['result']}")
    if not result or len(result) != len(set(result)):
        raise ValueError("Empty inventory or repeated declaration")
    return result


def check_output(expected, output):
    rows = AXIOMS.findall(output)
    if [name for name, _ in rows] != expected:
        raise ValueError("Missing, unexpected or reordered axiom reports")
    used = set()
    for name, ax in rows:
        extra = set(ax.split(", ")) - {""} - ALLOWED
        if extra:
            raise ValueError(f"{name} uses {sorted(extra)}")
        if ax:
            used.update(ax.split(", "))
    print(f"Checked {len(rows)} declarations. Axioms used: {', '.join(sorted(used))}")


def run(*args, capture=False):
    return subprocess.run(args, cwd=LEAN, check=True, text=True,
                          stdout=subprocess.PIPE if capture else None).stdout


def sources():
    return sorted((LEAN / "Paper").rglob("*.lean")) + [LEAN / "Paper.lean"]


def cache():
    imports = {
        match
        for p in sources()
        for match in re.findall(r"^(?:public )?import (Mathlib\.[\w.]+)$",
                                p.read_text(encoding="utf8"), re.MULTILINE)
    }
    if not imports:
        raise ValueError("No mathlib imports found")
    run("lake", "exe", "cache", "get", *sorted(imports))


def audit(expected):
    run("lake", "build", "Paper")
    lines = ["import Paper"]
    for name in expected:
        lines.extend([f"#check {name}", f"#print axioms {name}"])
    with tempfile.TemporaryDirectory(dir=LEAN) as tmp:
        path = Path(tmp) / "Audit.lean"
        path.write_text("\n".join(lines) + "\n", encoding="utf8")
        try:
            return run("lake", "env", "lean", path, capture=True)
        except subprocess.CalledProcessError as error:
            print(error.stdout)
            raise


def check_commands():
    # These small outputs also occur in Streaming.generation_65 and Gaps.example_65.
    for file, args, expected in [
        ("Histograms.lean", ["65", "65"],
         "65 10228800161220 7234809810295 68255 2374506729089 159640 619483393941"),
        ("Windows.lean", ["65", "47"], "65 47 10228800161174 8338627760772"),
    ]:
        output = run("lake", "env", "lean", "--run", file, *args, capture=True)
        if output.strip() != expected:
            raise ValueError(f"Check {file} output for generation 65: {output}")
    print("Both command-line programs reproduced the generation 65 checks.")


def replay():
    # One module at a time, using a larger stack on Unix.
    if os.name == "posix":
        import resource
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        target = 64 * 1024 * 1024
        if soft != resource.RLIM_INFINITY and soft < target:
            resource.setrlimit(resource.RLIMIT_STACK,
                               (target if hard == resource.RLIM_INFINITY else min(hard, target), hard))
    # The checker treats a module name as a prefix. 'Paper' would also
    # queue all the submodules at once, so check that it only imports.
    root = LEAN / "Paper.lean"
    for line in root.read_text(encoding="utf8").splitlines():
        if line.strip() and not re.fullmatch(r"module|public import Paper\.[\w.]+", line):
            raise ValueError("Paper.lean must be an import-only index")
    for p in sources():
        if p == root:
            continue
        module = ".".join(p.relative_to(LEAN).with_suffix("").parts)
        run("lake", "env", "leanchecker", "--verbose", module)
    run("lake", "env", "leanchecker", "--fresh", "--verbose", "Paper.Opening")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true", help="fetch the selected mathlib cache")
    parser.add_argument("--replay", action="store_true", help="also run leanchecker on each module")
    parser.add_argument("--check-report", action="store_true",
                        help="inspect a just-generated coverage.json without rebuilding")
    args = parser.parse_args()
    if args.check_report and (args.cache or args.replay):
        parser.error("Cannot combine --check-report with a build option")
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    os.environ.setdefault("MATHLIB_NO_CACHE_ON_UPDATE", "1")
    config = ROOT / "publication.toml"
    archive = not config.is_file()
    report = None
    if archive or args.check_report:
        path = (ROOT if archive else ROOT / "build") / "coverage.json"
        report = json.loads(path.read_text(encoding="utf8"))
    if archive:
        claims = report["claims"]
    else:
        claims = tomllib.loads(config.read_text(encoding="utf8"))["claim"]
        if report and report["claims"] != claims:
            raise ValueError("Coverage and manuscript inventories differ")
    expected = names(claims)
    if args.check_report:
        check_output(expected, report["lean_output"])
        return
    if args.cache:
        cache()
    output = audit(expected)
    check_output(expected, output)
    if archive:
        if output != report["lean_output"]:
            raise ValueError("Lean output differs from the packaged statements and axioms")
        print("All printed statements and axiom reports match coverage.json.")
    check_commands()
    if args.replay:
        replay()


if __name__ == "__main__":
    main()
