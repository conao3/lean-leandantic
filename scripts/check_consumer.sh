#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# Use a fresh checkout layout, not the current .lake build products. This
# checks that importing the library does not build the demo, examples or tests.
tmp_root="${LEANDANTIC_CHECK_TMP_ROOT:-${TMPDIR:-/tmp}}"
work=$(mktemp -d "$tmp_root/leandantic-consumer.XXXXXX")
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/lean-leandantic" "$work/consumer"
cp -R LICENSE README.md Leandantic Leandantic.lean lakefile.toml lake-manifest.json lean-toolchain \
    Examples Examples.lean Main.lean Tests Tests.lean "$work/lean-leandantic/"
cp scripts/consumer/Consumer.lean scripts/consumer/lakefile.toml lean-toolchain "$work/consumer/"
cd "$work/consumer"
lake build --wfail
lake env lean -DwarningAsError=true Consumer.lean
dep="../lean-leandantic/.lake/build"
test -f "$dep/lib/lean/Leandantic.olean"
test ! -e "$dep/lib/lean/Examples.olean"
test ! -e "$dep/lib/lean/Main.olean"
test ! -e "$dep/lib/lean/Tests.olean"
test ! -e "$dep/bin/leandantic-demo"
test ! -e "$dep/bin/leandantic_test"
echo "Local Lake consumer built only the Leandantic library."
