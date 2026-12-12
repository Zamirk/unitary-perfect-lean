#!/usr/bin/env python3
"""Verify the finite calculation in the size proof with exact integers.

Run python3 arithmetic.py for a self-contained check, or pass --lean PATH to
compare the constants and all 16 individual certificates in a Lean source.
Use --emit-lean to print the reproducible certificate declarations.
"""

import argparse
from math import factorial, gcd, isqrt, prod
from pathlib import Path
import re


BOUND = 443
T = 786432
MIN_COUNT = 2000
EXPONENT = 11261
DEPTH = 12
WIDTH = 2**DEPTH
N_BLOCKS = 16


def require(condition, message):
    if not condition:
        raise ValueError(message)


def primes_through(n):
    flags = bytearray([1]) * (n + 1)
    flags[0:2] = b"\x00\x00"
    for p in range(2, isqrt(n) + 1):
        if flags[p]:
            for multiple in range(p * p, n + 1, p):
                flags[multiple] = 0
    return {i for i in range(2, n + 1) if flags[i]}


def highest_power(p, limit):
    v = 1
    while v * p <= limit:
        v *= p
    return v


SMALL_PRIMES = primes_through(BOUND)
P = prod(SMALL_PRIMES)
H = prod(p for p in SMALL_PRIMES if p % 6 == 1)
M = prod(highest_power(p, T // 2) for p in SMALL_PRIMES)


def split(q):
    """Return fixed(q), tag(q) of the proof."""
    s = gcd(q + 1, M)
    d = (q + 1) // s
    if 1 < d < (BOUND + 1) ** 2 and gcd(d, P) == 1:
        if d % 6 == 1:
            return s, d
        return s * d, 1
    return s, 1


def weight(q):
    f, r = split(q)
    base_r = r * split(r)[0]
    multiplier = min(r, max(1, base_r // T))
    return min(T, q * f) * multiplier


def candidate(q):
    return q in SMALL_PRIMES if q <= BOUND else gcd(q, P) == 1


def blocks():
    for j in range(N_BLOCKS):
        start = j * WIDTH
        weights = []
        for i in range(start, start + WIDTH):
            q = 6 * i + 1
            if q > 1 and candidate(q):
                w = weight(q)
                if w < T:
                    weights.append(w)
        yield prod(weights), len(weights)


def check():
    require(T == 12 * N_BLOCKS * WIDTH, "wrong sieve interval")
    require(M % 2 == 0, "M must be even")
    require(factorial(BOUND) % P == 0, "P must divide 443!")
    require(factorial(BOUND) ** 2 % M == 0, "M must divide (443!)^2")
    require(split(3217) == (2, 1609) and weight(3217) == 19302,
            "worked example mismatch")
    results = list(blocks())
    count = sum(c for _, c in results)
    require(count == 683, f"unexpected count {count}")
    total = prod(v for v, _ in results) * T ** (MIN_COUNT - count)
    target = 2 * H * 10**EXPONENT
    require(target < total < 10 * target, "unexpected final exponent")
    ratio = (total * 10**12) // target
    return results, count, ratio


def lean_lines(results):
    for name, value in (("P", P), ("H", H), ("M", M), ("T", T)):
        yield f"private def {name} : ℕ := {value}"
    for i, (v, c) in enumerate(results):
        yield (f"private theorem cert{i} : block {i * WIDTH} {DEPTH} = "
               f"({v}, {c}) := by decide +kernel")


def check_lean(path, results):
    # Compare data rather than relying on layout, line breaks or indentation.
    source = re.sub(r"\s+", "", path.read_text(encoding="utf-8"))
    for line in lean_lines(results):
        require(re.sub(r"\s+", "", line) in source,
                f"missing or mismatched declaration {line.split()[2]} in {path}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", metavar="PATH", type=Path)
    parser.add_argument("--emit-lean", action="store_true")
    args = parser.parse_args()
    results, count, ratio = check()
    if args.lean:
        check_lean(args.lean, results)
    if args.emit_lean:
        print("\n".join(lean_lines(results)))
        return
    print("Block counts =", [c for _, c in results])
    print(f"Checked {WIDTH * N_BLOCKS} indices, {count} retained.")
    print(f"At least {MIN_COUNT - count} additional weights are at least T = {T}.")
    print(f"Floor of 10^12 times the ratio to the threshold = {ratio}.")
    print(f"Verified T^{MIN_COUNT - count} * product > 2 * H * 10^{EXPONENT}.")
    if args.lean:
        print(f"Constants and all {N_BLOCKS} block declarations match {args.lean}.")


if __name__ == "__main__":
    main()
