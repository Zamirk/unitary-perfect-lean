#!/usr/bin/env bash
# Verify all three chapters in one clean workspace.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
out=$(mktemp -d "$PWD/.lake/check-XXXXXXXX")
mkdir -p "$out/Support"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS=1
lean --version
modules=()
compile() {
  local chapter="$1"
  shift
  local m
  for m in "$@"; do
    echo "Checking $chapter/$m"
    lean -j1 -M5100 -DElab.async=false --root="$chapter" -o "$out/$m.olean" "$chapter/$m.lean"
    modules+=("${m//\//.}")
  done
}
compile 01-prime-orders Factors Orders Counts Combined Sharp Application
compile 02-factor-structure Reach Ledger Paths Ratio Applications
compile 03-size-bound Size Support/Balance Support/Cost Support/Pool Support/Case{0..24} Support/Count ThreeFree
compile . UnitaryPerfect
test "${#modules[@]}" -eq 43
lean -j1 -M5100 -DElab.async=false Audit.lean | tee "$out/audit.txt"
test "$(grep '^#print axioms ' Audit.lean | sort -u | wc -l)" -eq 45
while read -r name; do
  grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/audit.txt" || {
    echo "Unexpected axioms for $name" >&2
    exit 1
  }
done < <(sed -n 's!^#print axioms !!p' Audit.lean)
for mod in "${modules[@]}"; do
  leanchecker -v "$mod"
done
echo 'Kernel replay completed.'
