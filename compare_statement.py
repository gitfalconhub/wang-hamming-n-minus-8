"""Check the two Wang definitions against the pinned upstream Git object."""
import argparse
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
PIN = "ffb72abdd731d6916cafe00b496f141cddb50081"
UPSTREAM_FILE = "statements/mo-491521.lean"


def declarations(source):
    """Read both complete definitions, bounded by top-level declarations."""
    stripped = re.sub(r"/\-.*?\-/", "", source, flags=re.S)
    pattern = r"^def (jumps|volume)\b.*?(?=^(?:def |theorem |end\b)|\Z)"
    return {
        match.group(1): match.group(0).strip()
        for match in re.finditer(pattern, stripped, re.S | re.M)
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", nargs="?", type=Path,
                        default=next((p / "work/open-math-agents" for p in ROOT.parents
                                      if (p / "work/open-math-agents").is_dir()),
                                     Path("open-math-agents")))
    args = parser.parse_args()
    source = subprocess.check_output([
        "git", "-C", str(args.checkout), "show", f"{PIN}:{UPSTREAM_FILE}"
    ], text=True)
    local = declarations((ROOT / "WangEight/Original.lean").read_text())
    upstream = declarations(source)
    if set(local) != {"jumps", "volume"} or local != upstream:
        raise SystemExit("The upstream and local counting definitions differ.")
    print(f"Both complete counting definitions match {PIN}:{UPSTREAM_FILE}.")


if __name__ == "__main__":
    main()
