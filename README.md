# Unitary perfect numbers in Lean

[![Lean verification](https://github.com/Zamirk/unitary-perfect-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/unitary-perfect-lean/actions/workflows/verify.yml)

**How much can we learn about a number from the primes dividing it?** A positive integer $N$ is unitary perfect when its unitary divisors sum to $2N$. A divisor $d$ is unitary if it is coprime to $N/d$. For example, the unitary divisors of $60=2^2\cdot3\cdot5$ sum to $(1+4)(1+3)(1+5)=120$.

[Erdős problem 1052](https://www.erdosproblems.com/1052) asks whether there are only finitely many such numbers. **That question remains open in this work.** These three chapters prove constraints on possible solutions.

## Read the results

| Chapter | Result | Lean entry point |
|---|---|---|
| [01 · Prime orders](01-prime-orders/README.md) | Count distinct prime factors of $b^n+1$ from the odd factors of $n$. The example $3^{729}+1$ has at least seven. | [Order estimates](01-prime-orders/Application.lean) |
| [02 · Factor structure](02-factor-structure/README.md) | Trace primes that occur once back to their sources. Under separate assumptions, bound the second smallest base with exponent one. | [Structural results](02-factor-structure/Applications.lean) |
| [03 · Size without 3](03-size-bound/README.md) | If $3\nmid N$, the proof gives $N>10^{11261}$, so $N$ has at least 11,262 digits. | [Full size bound](03-size-bound/ThreeFree.lean) |

## Why the questions fit together

For each prime power in the factorization of $N$, a unitary divisor takes all of it or none. Thus

$$
\prod_{p^e\parallel N}(1+p^e)=2N.
$$

Chapter 1 examines one factor on the left. Chapter 2 uses the balance between the two sides. In the example below, four starting primes account for ten primes occurring once in a known 24-digit unitary perfect number.

![Four starting primes and their six descendants in a unitary perfect number.](02-factor-structure/figures/forest.svg)

Chapter 3 studies the size of a hypothetical solution with no factor of 3. It builds on an earlier 2,000-prime estimate. [Nawaf Mujtaba reports a stronger computational bound](https://doi.org/10.5281/zenodo.24767217). Our contribution is a Lean derivation with explicit arithmetic and a checked set of cases. The three chapters share a build and can be read independently.

## Verify the proofs

[UnitaryPerfect.lean](UnitaryPerfect.lean) imports the three chapters. [Audit.lean](Audit.lean) lists 45 named checks. The [verification script](verify.sh) compiles 42 chapter modules and the combined import, checks their selected theorems for the expected axioms and replays all 43 modules through the kernel.

From a clean checkout with Elan, Git, Bash and Python 3.10 or later, run

```sh
lake update
lake exe cache get $(sed -n 's/^import \(Mathlib.*\)/\1/p' *.lean 0*/*.lean 03-size-bound/Support/*.lean | sort -u)
lake env bash verify.sh
bash reproduce.sh
git diff --exit-code
```

The reproduction script independently checks the size calculation and regenerates six figures. Git checks that the tracked files are unchanged. [Recorded Lean output](verification/lean.txt) · [File checksums](SHA256SUMS)

## Sources and scope

The three contributions to Left To Solve concern individual steps. [Prime factors](https://github.com/lefttosolve2/open-math-agents/pull/268590), [reachability](https://github.com/lefttosolve2/open-math-agents/pull/268817) and [a small base](https://github.com/lefttosolve2/open-math-agents/pull/268851) each have a separate review history. The size estimate is a companion result.

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)) with OpenAI Codex. [Attribution and prior work](ATTRIBUTION.md) · [Citation](CITATION.cff) · [Apache 2.0](LICENSE) · [Notices](NOTICE)
