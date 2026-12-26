"""Check executable README blocks, versions, symbols, and proof dependencies."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

BUILT_INS = {"propext", "Classical.choice", "Quot.sound"}
ROOT = Path(__file__).resolve().parents[1]
FORBIDDEN_CHARS = {
    "\u30fb": "U+30FB (fullwidth middle dot)",
    "\u2014": "U+2014 (em dash)",
    "\u2013": "U+2013 (en dash)",
}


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


def run_demo_error_report() -> str:
    demo_bin = ROOT / ".lake/build/bin/leandantic-demo"
    cmd = [str(demo_bin)] if demo_bin.is_file() else ["lake", "exe", "leandantic-demo"]
    proc = subprocess.run(cmd, cwd=ROOT, check=True, capture_output=True, text=True)
    out_lines = proc.stdout.splitlines()
    start = next(
        (i for i, line in enumerate(out_lines) if line.startswith("3 validation errors for User")),
        None,
    )
    if start is None:
        raise SystemExit("leandantic-demo output did not contain expected validation error header")
    end = next((i for i in range(start, len(out_lines)) if out_lines[i].startswith("[{")), len(out_lines))
    return "\n".join(out_lines[start:end])


def check_blocks(readme: Path) -> None:
    text = readme.read_text(encoding="utf-8")
    markers = {
        "quickstart": ("lean", ROOT / "ReadmeDemo.lean"),
        "tagged": ("lean", ROOT / "Examples/Tagged.lean"),
        "stay": ("lean", ROOT / "Examples/Stay.lean"),
        "local-dependency": ("toml", ROOT / "scripts/consumer/lakefile.toml"),
        "local-consumer": ("lean", ROOT / "scripts/consumer/Consumer.lean"),
    }
    for label, (lang, source) in markers.items():
        pattern = rf"<!-- example:{label} -->\n```" + rf"{lang}\n(.*?)\n```(?:\n|$)"
        matches = re.findall(pattern, text, re.DOTALL)
        if matches != [source.read_text(encoding="utf-8").rstrip("\n")]:
            raise SystemExit(f"README {label} block differs from {source.relative_to(ROOT)}")

    err_pattern = r"<!-- example:error-report -->\n```\n(.*?)\n```(?:\n|$)"
    err_matches = re.findall(err_pattern, text, re.DOTALL)
    expected_err = run_demo_error_report()
    if err_matches != [expected_err]:
        raise SystemExit("README error-report block differs from leandantic-demo output")
    print(f"README: {len(markers) + 1} checked blocks match their source files and demo output.")


def check_versions(readme: Path) -> None:
    text = readme.read_text(encoding="utf-8")
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    tc_match = re.fullmatch(r"leanprover/lean4:v(\d+\.\d+\.\d+)", toolchain)
    if not tc_match:
        raise SystemExit(f"Unrecognized lean-toolchain format: {toolchain}")
    expected_lean = tc_match[1]

    lean_mentions = re.findall(r"Lean(?:-| v?)(\d+\.\d+\.\d+)", text)
    if not lean_mentions:
        raise SystemExit(f"{readme.name} does not mention the Lean toolchain version")
    bad_lean = sorted({v for v in lean_mentions if v != expected_lean})
    if bad_lean:
        raise SystemExit(
            f"{readme.name} mentions Lean {', '.join(bad_lean)}, expected {expected_lean} from lean-toolchain"
        )

    lakefile_text = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    ver_match = re.search(r'^version\s*=\s*"([^"]+)"', lakefile_text, re.MULTILINE)
    if not ver_match:
        raise SystemExit("Could not parse package version from lakefile.toml")
    expected_pkg_ver = ver_match[1]

    rev_mentions = re.findall(r'rev\s*=\s*"v([^"]+)"', text)
    if not rev_mentions:
        raise SystemExit(f"{readme.name} does not contain a rev = \"v...\" install pin")
    bad_revs = sorted({v for v in rev_mentions if v != expected_pkg_ver})
    if bad_revs:
        raise SystemExit(
            f"{readme.name} pins rev v{', v'.join(bad_revs)}, expected v{expected_pkg_ver} from lakefile.toml"
        )


def check_forbidden_symbols(paths: list[Path]) -> None:
    for path in paths:
        lines = path.read_text(encoding="utf-8").splitlines()
        in_fence = False
        fence_lang = ""
        for lineno, line in enumerate(lines, 1):
            stripped = line.lstrip()
            if stripped.startswith("```"):
                if not in_fence:
                    in_fence = True
                    fence_lang = stripped[3:].strip()
                else:
                    in_fence = False
                    fence_lang = ""
                continue
            for ch, desc in FORBIDDEN_CHARS.items():
                if ch in line:
                    raise SystemExit(f"{path.name}:{lineno} contains forbidden character {desc}")
            if "\u00b7" in line and not (in_fence and fence_lang == "lean"):
                raise SystemExit(
                    f"{path.name}:{lineno} contains forbidden U+00B7 (middle dot) outside a Lean code fence"
                )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--axioms", action="store_true")
    parser.add_argument("--readme", type=Path, default=ROOT / "README.md")
    args = parser.parse_args()
    if args.axioms:
        check_axioms(list(sys.stdin))
    else:
        check_blocks(args.readme)
        check_versions(args.readme)
        docs = [args.readme]
        agents_doc = ROOT / "AGENTS.md"
        if agents_doc.is_file() and agents_doc.resolve() != args.readme.resolve():
            docs.append(agents_doc)
        check_forbidden_symbols(docs)
