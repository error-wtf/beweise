#!/usr/bin/env bash
# Run from a checkout. Supply a package directory and a NEW output path.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
packages=$(realpath "$1")
mkdir "$2"
cd "$2"
export LEAN_PATH="$PWD"
while read -r pkg rev; do
  test "$(git -C "$packages/$pkg" rev-parse HEAD)" = "$rev"
  export LEAN_PATH="$LEAN_PATH:$packages/$pkg/.lake/build/lib/lean"
done < "$here/pins"
while read -r hash tool; do
  echo "$hash  $(command -v "$tool")" | sha256sum -c -
done < "$here/binaries"
(cd "$root"; sha256sum -c "$here/sources.sha256")
while read -r hash p; do cp "$root/$p" .; done < "$here/sources.sha256"
bash "$here/control.sh" >control.log 2>&1
grep -F 'unpermitted axiom "undeclaredPremise"' control.log
while read -r hash p; do
  case "$p" in docs/regime-bridge/*) continue;; esac
  m=$(basename "$p" .lean)
  lean -j2 -DwarningAsError=true -o "$m.olean" "$m.lean"
done < "$here/sources.sha256"
for m in SSZTail SSZCalibration SSZDeficit B19BudgetBridge; do
  bash "$here/verify.sh" "$m" >"$m.log" 2>&1
  test "$(grep -c '^theorem ' "$m.nano")" = "$(grep -c '^theorem ' "$m.lean")"
  grep -F "$m PASS" "$m.log"
done
