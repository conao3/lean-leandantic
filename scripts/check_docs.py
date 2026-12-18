"""Check executable README blocks and proof dependencies without third-party packages."""
import argparse
from pathlib import Path
import re
import sys

BUILT_INS = {"propext", "Classical.choice", "Quot.sound"}
ROOT = Path(__file__).resolve().parents[1]


def check_axioms(lines: list[str]) -> None:
    declarations = 0
    # Lean wraps long axiom lists after commas. Rejoin those continuations
    # before validating the complete record against the allowlist.
    for line in re.sub(r",\n[ \t]+", ", ", "".join(lines)).splitlines():
        match = re.fullmatch(r"'.+' depends on axioms: \[(.*)\]", line.rstrip())
        if match:
            declarations += 1
            actual = {name.strip() for name in match[1].split(",") if name.strip()}
            unexpected = actual - BUILT_INS
            if unexpected:
                raise SystemExit("Unexpected proof dependencies: " + ", ".join(sorted(unexpected)))
        elif line.rstrip().endswith("does not depend on any axioms"):
            declarations += 1
        elif line.strip():
            raise SystemExit("Unexpected proof-audit output: " + line.rstrip())
    if declarations == 0:
        raise SystemExit("Verify.lean did not emit any proof-audit records")
    print(f"Audited {declarations} declarations; only standard Lean axioms.")


def check_blocks(readme: Path) -> None:
    text = readme.read_text(encoding="utf-8")
    markers = {
        "quickstart": ("lean", ROOT / "ReadmeDemo.lean"),
        "stay": ("lean", ROOT / "Examples/Stay.lean"),
        "local-dependency": ("toml", ROOT / "scripts/consumer/lakefile.toml"),
        "local-consumer": ("lean", ROOT / "scripts/consumer/Consumer.lean"),
    }
    for label, (lang, source) in markers.items():
        pattern = rf"<!-- example:{label} -->\n\u0060\u0060\u0060{lang}\n(.*?)\n\u0060\u0060\u0060(?:\n|$)"
        matches = re.findall(pattern, text, re.DOTALL)
        if matches != [source.read_text(encoding="utf-8").rstrip("\n")]:
            raise SystemExit(f"README {label} block differs from {source.relative_to(ROOT)}")
    print(f"README: {len(markers)} checked blocks match their source files.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--axioms", action="store_true")
    parser.add_argument("--readme", type=Path, default=ROOT / "README.md")
    args = parser.parse_args()
    if args.axioms:
        check_axioms(list(sys.stdin))
    else:
        check_blocks(args.readme)
