"""Rebuild a WangEight proof from source and print its transitive axiom audits."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import sys

ROOT = Path(__file__).resolve().parent
PROJECT = next((p for p in ROOT.parents if (p / "work/formal-conjectures").is_dir()), ROOT)
DEFAULT_PACKAGE = PROJECT / "work/formal-conjectures" if PROJECT != ROOT else ROOT


def build_order(module):
    result = []
    visited = set()

    def visit(name):
        if name in visited:
            return
        visited.add(name)
        source = ROOT.joinpath(*name.split(".")).with_suffix(".lean")
        for line in source.read_text().splitlines():
            match = re.fullmatch(r"import (WangEight[.][A-Za-z0-9_.]+)", line)
            if match:
                visit(match.group(1))
        result.append((name, source))

    visit(module)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, default=DEFAULT_PACKAGE,
                        help="An initialized Lean 4.33.1 Lake project with Mathlib v4.33.1.")
    parser.add_argument("--lake", type=Path, help="Path to the lake executable.")
    parser.add_argument("--module", default="WangEight.Theorem")
    parser.add_argument("--theorem", action="append", help="Fully qualified theorem to audit.")
    args = parser.parse_args()
    package = args.package.resolve()
    pinned = PROJECT / "work/tooling/elan/toolchains/leanprover--lean4---v4.33.1/bin/lake"
    lake = args.lake or (pinned if pinned.exists() else shutil.which("lake"))
    if not lake:
        parser.error("Supply --lake or put lake on PATH.")
    lean = subprocess.check_output([str(lake), "env", "which", "lean"], cwd=package, text=True).strip()
    limited = [sys.executable, "-B", str(ROOT / "limited_lean.py"), lean] if os.name == "posix" else [lean]
    version = subprocess.check_output([*limited, "--version"], text=True).strip()
    if "version 4.33.1," not in version:
        raise SystemExit(f"Expected Lean 4.33.1, found {version}")
    print(version, flush=True)
    base_path = subprocess.check_output([str(lake), "env", "printenv", "LEAN_PATH"], cwd=package, text=True).strip()
    theorems = args.theorem or ["WangEight.wang_n_minus_eight", "WangEight.wang_nat_sub_eight"]
    with tempfile.TemporaryDirectory(prefix="wang-eight-check-") as temp:
        out = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), base_path]))
        for name, source in build_order(args.module):
            target = out.joinpath(*name.split(".")).with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            print(f"Checking {name}", flush=True)
            subprocess.run([*limited, "-j1", f"--root={ROOT}", "-DwarningAsError=true", "-o", target, source],
                           cwd=package, env=env, check=True)
        audit = out / "Axioms.lean"
        audit.write_text(f"import {args.module}\n" + "".join(f"#print axioms {name}\n" for name in theorems))
        proc = subprocess.run([*limited, "-j1", f"--root={out}", "-DwarningAsError=true", audit],
                              cwd=package, env=env, check=True, text=True, stdout=subprocess.PIPE)
        print(proc.stdout, end="")
        for name in theorems:
            line = next((s for s in proc.stdout.splitlines() if f"'{name}'" in s), None)
            if line is None:
                raise SystemExit(f"Missing axiom report for {name}")
            if "does not depend on any axioms" in line:
                continue
            axioms = re.search(r"depends on axioms: \[(.*)\]", line)
            if not axioms or set(axioms.group(1).split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
                raise SystemExit(f"Unrecognized axiom report for {name}")


if __name__ == "__main__":
    main()
