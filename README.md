# Counting prime factors of $b^n+1$

[![Lean verification](https://github.com/Zamirk/power-plus-one-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/power-plus-one-lean/actions/workflows/verify.yml)

**How many different primes must divide $3^{729}+1$?** Since $729=3^6$, our proof guarantees six primes with different orders and a seventh prime dividing $3+1$. We can find all seven without factoring the 348-digit number.

![Six selected primes dividing 3 to the power 729 plus 1. Their orders are 6, 18, 54, 162, 486 and 1458.](figures/orders.svg)

The order of $b$ modulo a prime $r$ is the smallest positive $j$ with $b^j\equiv 1\pmod r$, when it exists. A given prime cannot have two different orders for the same base. This turns a list of orders into a lower bound on the number of primes.

## A bound for every exponent

Let $\omega(x)$ count **distinct** prime divisors. Let $\Omega_{\rm odd}(n)$ count the **odd** prime factors of $n$ **with multiplicity**. For integers $b\ge 2$ and $n\ge 1$, [`combined`](Combined.lean) and [`sharpened`](Sharp.lean) give

$$
\omega(b^n+1) \ \ge\ \Omega_{\rm odd}(n)+
\begin{cases}
0 & \text{if } b=2 \text{ and } n=3^j \text{ for an integer } j\ge1,\\
1 & \text{otherwise.}
\end{cases}
$$

For instance, $45=3^2\cdot 5$ guarantees at least four distinct primes for every base, including 2. The exception matters already at $2^3+1=3^2$.

![Counts of distinct prime factors of 2 to the power n plus 1 for the first 48 positive exponents, with the guaranteed part highlighted.](figures/counts.svg)

The [plot script](graphs.py) computes every value by trial division and checks the orders above by modular multiplication. The exact counts for base 2 are also tabulated in [OEIS A046799](https://oeis.org/A046799).

## Which primes are guaranteed?

Suppose an odd prime $\ell$ satisfies $\ell^k\mid n$ with $k\ge1$. Write $C(M)$ for the number of distinct primes dividing $b^n+1$ that are $1$ modulo $M$.

| Lean result | Guarantee |
|---|---|
| [`uniformBound`](Counts.lean) | $C(2\ell^2)\ge k-1$ unconditionally. |
| [`fullBound`](Counts.lean) | $C(2\ell)\ge k$ unless $b=2$, $\ell=3$ and $n=3^k$. |
| [`tailBound`](Counts.lean) | $C(2\ell^{a+1})\ge k-a$ for each $1\le a\le k$. |

These statements use an elementary argument based on lifting the exponent. The classical Bang–Zsigmondy theorem gives broader results. See the [proof and comparison](Proof.md) and [prior work](ATTRIBUTION.md), including Kalmynin’s bound for odd exponents.

## Connection to unitary perfect numbers

If $q\mid p^e+1$ and the order of $p$ modulo $q$ is $2\cdot 3^k$, then at least $k-1$ distinct prime divisors of $p^e+1$ are $1$ modulo $3$. [`step` and `transfer`](Application.lean) apply this observation to a reduction of [Erdős problem 1052](https://www.erdosproblems.com/1052).

[Left To Solve submission #268590](https://github.com/lefttosolve2/open-math-agents/pull/268590) covers the counting step. **The requested uniform upper bound and the finiteness question remain outside this proof.**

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

[The workflow](.github/workflows/verify.yml) builds six modules from source, checks the axiom lists of all 20 named results and replays the modules with Lean’s kernel checker. [SHA256SUMS](SHA256SUMS) records the source files, figures and local verification log.

Developed by Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)) with OpenAI Codex. An independent AI pass reviewed the mathematical argument. No human peer review is claimed. Released under [Apache 2.0](LICENSE) with [upstream notices](NOTICE).
