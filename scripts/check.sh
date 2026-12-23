#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

if ! cmp -s lean-toolchain audit/lean-toolchain; then
  echo "lean-toolchain and audit/lean-toolchain differ" >&2
  exit 1
fi

expected_lean=$(sed 's/^.*:v//' lean-toolchain | tr -d '[:space:]')
actual_lean=$(lean --version)
if ! printf '%s\n' "$actual_lean" | grep -Eq "version ${expected_lean//./\\.}([, )]|$)"; then
  echo "Lean version mismatch: lean-toolchain expects $expected_lean, got: $actual_lean" >&2
  exit 1
fi

# Pass --built (or --skip-build) only after a fresh `lake build --wfail` of all
# four targets, as performed by `make check` via the `keel: build` prerequisite.
if [[ ${1:-} != --built && ${1:-} != --skip-build ]]; then
  lake build --wfail Leandantic Examples leandantic-demo leandantic_test
fi
lake test
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env lean -DwarningAsError=true Verify.lean | python3 scripts/check_docs.py --axioms
lake env lean -DwarningAsError=true ReadmeDemo.lean
python3 scripts/check_docs.py
bash scripts/check_consumer.sh
