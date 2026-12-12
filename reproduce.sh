#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for chapter in 01-prime-orders 02-factor-structure 03-size-bound; do
  (cd "$chapter" && python3 graphs.py)
done
(cd 03-size-bound && python3 arithmetic.py --lean Size.lean)
