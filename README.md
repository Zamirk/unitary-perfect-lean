# Two constraints on unitary perfect numbers

[![Lean verification](https://github.com/Zamirk/unitary-perfect-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/unitary-perfect-lean/actions/workflows/verify.yml)

**Four primes determine ten of the prime factors of a 24-digit number.** Start with $13,37,109,313$. At each prime $q$, factor $q+1$ and keep each prime except $2$ and $5$. Repeating this rule gives the diagram below.

![Four chains of primes. The roots 13, 37, 109 and 313 give 7, 19, 11 and 157. The last two continue to 3 and 79.](figures/forest.svg)

This example comes from the fifth known [unitary perfect number](https://oeis.org/A002827), $N=146361946186458562560000$. Two different arguments in Lean constrain the primes that can occur in numbers of this kind. **The finiteness question in [Erdős problem 1052](https://www.erdosproblems.com/1052) remains open.**

## 1. Recover the primes that occur once

A divisor $d$ of $N$ is unitary when $\gcd(d,N/d)=1$. For each prime power in $N$, a unitary divisor takes all of it or none. The sum of the unitary divisors is therefore

$$
\sigma^*(N)=\prod_{p^e\parallel N}(1+p^e).
$$

A number is unitary perfect when this sum equals $2N$. For an even example, group the full power of 2 and all repeated odd prime powers into $b$. Write $u=\sigma^*(b)$ and let $S$ contain the remaining primes. Then

$$
u\prod_{p\in S}(1+p)=2b\prod_{p\in S}p.
$$

In our example, $b=2^{18}5^4$ and $u=(2^{18}+1)(5^4+1)=164102770$. The prime factors of $u$ outside $b$ are precisely the four starting primes.

| What the equation forces | Lean proof |
|---|---|
| Starting at the primes of $u$ outside $b$ and following all allowed shifts gives exactly $S$. | [`generated`](Reach.lean) |
| Each prime occurs once on the left. It comes from $u$ or one unique parent $q$ with $p\mid q+1$. | [`occurrence`, `rootOnly`, `parent`](Ledger.lean) |
| The root $r$ and depth $d$ of each prime $p$ are unique. Also $2^d(p-1)\le r-1$, so $2^{d+1}<u$. | [`uniqueRoute`, `shrink`, `routeLimit`](Paths.lean) |

The theorems use the product equation directly. They also work with arbitrary positive $u$ satisfying that equation, without assuming $u=\sigma^*(b)$.

## 2. Find a second small base

This result uses different assumptions. Let $s$ be a finite set of natural numbers, each either 2 or at least 7. Let the exponents $e(t)$ be positive on $s$, with $e(2)\ge4$. Suppose

$$
\prod_{t\in s}(1+t^{e(t)})=2\prod_{t\in s}t^{e(t)}.
$$

**Exclude any one base $q$.** Let $m$ count the remaining bases other than 2 whose exponent is one. [`small_base`](Ratio.lean) guarantees one of these bases $r$ satisfies

$$
7r\le17m.
$$

For example, if $m=21$ then $r\le51$. The next plot illustrates the bound by varying the proposed minimum $B$. Each dot represents an upper bound on the product of the ratios $1+t^{-e(t)}$. Values below 2 contradict the equation.

![For 21 eligible bases the product bound equals 2 at B equal to 51 and falls below 2 for larger B.](figures/window.svg)

[Applications.lean](Applications.lean) gives both requested steps, a bound on the second smallest base with exponent one, and a count of at least six such bases when the bases are prime. The 24-digit example above includes 3 and 5, so it only illustrates the first result.

## Scope and sources

The [proof guide](Proof.md) explains the arguments. These results address two separate hypotheses proposed by @bennybuoy. [Submission #268817](https://github.com/lefttosolve2/open-math-agents/pull/268817) concerns the reachable primes. [Submission #268851](https://github.com/lefttosolve2/open-math-agents/pull/268851) improves the requested $r\le8M$ to $r\le17m/7$, where $M$ counts every base other than 2 and $m\le M$. See [attribution and prior work](ATTRIBUTION.md) for the exact statements and limitations.

## Reproduce the checks

Use [Elan](https://github.com/leanprover/elan), Bash and Python 3. The toolchain is Lean 4.33.1 with the Mathlib revision in [lakefile.toml](lakefile.toml).

```bash
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake update
lake exe cache get $(sed -n 's/^import \(Mathlib.*\)/\1/p' *.lean | sort -u)
lake env bash verify.sh
python3 graphs.py
git diff --exit-code -- figures/
```

[The workflow](.github/workflows/verify.yml) builds five modules from source, checks the axiom lists of all 20 named results and replays the modules with Lean’s kernel checker. [SHA256SUMS](SHA256SUMS) records the source files, figures and local verification log.

Developed by Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)) with OpenAI Codex. No human peer review is claimed. Released under [Apache 2.0](LICENSE) with [upstream notices](NOTICE).
