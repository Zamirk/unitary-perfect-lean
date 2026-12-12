# A size bound for unitary perfect numbers coprime to 3

[![Lean verification](https://github.com/Zamirk/unitary-size-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/unitary-size-lean/actions/workflows/verify.yml)

**Any unitary perfect number that is not divisible by 3 has at least 11,262 decimal digits.** The proof in [ThreeFree.lean](ThreeFree.lean) starts from the sum of proper unitary divisors and proves

$$
3\nmid n \quad\text{and}\quad \sigma^*(n)=2n
\quad\Longrightarrow\quad n>10^{11261}\qquad(n>0).
$$

A divisor $d$ is *unitary* when $\gcd(d,n/d)=1$. The sum of all such divisors is $\sigma^*(n)$. This theorem leaves both the existence of an example coprime to 3 and the [finiteness question in Erdős 1052](https://www.erdosproblems.com/1052) open.

## What changed

[@mfmiami's Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/48021) gives a count of 2,000 odd primes that occur exactly once and derives $n>10^{7894}$. We use the same count. The new estimate also uses the factors of $q+1$ for each of those primes $q$.

**A stronger computational bound is available.** [Nawaf Mujtaba reports $n>10^{25385}$](https://github.com/Epiqplayz/erdos-1052-unitary-perfect-obstructions/blob/54fca487fed010ab0227fcae9ce360252c864ab5/README.md#L15-L17) using integer certificates. His [coverage notes](https://github.com/Epiqplayz/erdos-1052-unitary-perfect-obstructions/blob/54fca487fed010ab0227fcae9ce360252c864ab5/lean4/LEAN4_STATUS.md#L12) describe which computations run outside Lean. The contribution here is a different estimate with all required arithmetic checked by Lean's kernel.

![Using 2,000 prime factors, the arithmetic progression estimate gives exponent 7,894 and the new weights give 11,261.](figures/bounds.svg)

For each even count $m$ in the graph, the progression estimate uses $2^m\prod_{i=1}^{m}(6i+1)$. The weighted estimate replaces $2{,}000$ by $m$ in the final product in the [proof notes](Proof.md). The graph uses integer comparisons. Lean checks the new endpoint at $m=2000$.

## How the proof works

1. **Get the prime count.** The [supporting proofs](Support/) include the balance equation and the 25 cases that give at least 2,000 odd prime divisors occurring exactly once. Their authors are [credited below](ATTRIBUTION.md).
2. **Control the overlap.** Let $Q$ be those primes. Each $q$ is $1\bmod 6$, and $\prod q\mid n$ while $\prod(q+1)\mid2n$. A prime may appear in both products. [Size.lean](Size.lean) assigns each $q$ a weight that accounts for this overlap.
3. **Check a finite list.** Only 683 candidates can have weight below $T=786432$ after sieving. Three of these are composite. Including them weakens the bound and keeps the computation simple. The other 1,317 required weights contribute at least $T$ each.

![Sixteen blocks of 4,096 indices give 683 surviving candidates. The first block has 289.](figures/blocks.svg)

The finite-set result [`UnitarySize.size`](Size.lean) needs only the two product divisibilities, primality, the congruence and the count. The final theorem [`UnitarySize.three_free`](ThreeFree.lean) proves those hypotheses for the original divisor problem.

## Verify the result

Install Elan, Git, Bash and Python 3.10 or later. Run these commands from the repository root.

```sh
lake update
lake exe cache get $(sed -n 's/^import \(Mathlib.*\)/\1/p' *.lean Support/*.lean | sort -u)
lake env bash verify.sh
python3 arithmetic.py --lean Size.lean
python3 graphs.py
git diff --exit-code -- figures/
```

The [verification script](verify.sh) compiles 31 modules sequentially in a fresh directory, checks five key declarations for exactly `propext`, `Classical.choice` and `Quot.sound`, and replays all 31 modules. The [local log](verification/lean.txt) records the result. [The Python check](arithmetic.py) reconstructs the constants and all 16 block products independently. Lean does not import any Python output at build time.

## Sources and citation

Read the [mathematical proof](Proof.md), [source history](ATTRIBUTION.md) and [citation metadata](CITATION.cff). The companion project [unitary-perfect-lean](https://github.com/Zamirk/unitary-perfect-lean) treats the structure of the prime factors.

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)) with OpenAI Codex. [Apache 2.0](LICENSE) with [upstream notices](NOTICE).
