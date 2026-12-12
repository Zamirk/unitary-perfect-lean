#!/usr/bin/env bash
# Sequential checking keeps the 25 upstream case certificates independent.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
out=$(mktemp -d "$PWD/.lake/check-XXXXXXXX")
mkdir -p "$out/Support"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS=1
lean --version
build() {
  local name="$1"
  echo "Checking $name"
  lean -j1 -M5100 -DElab.async=false -o "$out/$name.olean" "$name.lean"
}
build Size
build Support/Balance
build Support/Cost
build Support/Pool
for i in {0..24}; do build "Support/Case$i"; done
build Support/Count
build ThreeFree
lean -j1 -M5100 -DElab.async=false Audit.lean | tee "$out/audit.txt"
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 5
for name in $(sed -n 's!^#print axioms !!p' Audit.lean); do
  grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/audit.txt" || {
    echo "Unexpected axioms for $name" >&2
    exit 1
  }
done
for mod in Size Support.Balance Support.Cost Support.Pool Support.Case{0..24} Support.Count ThreeFree; do
  leanchecker -v "$mod"
done
echo 'Kernel replay completed.'
