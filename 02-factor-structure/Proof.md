# Proof guide

## Reconstructing the prime set

Assume $b,u>0$, $2\mid b$, and $S$ is a finite set of primes not dividing $b$. Suppose

$$
u\prod_{q\in S}(q+1)=(2b)\prod_{q\in S}q.
$$

Call a prime **eligible** if it does not divide $b$. All eligible primes are odd.

1. **Every reachable prime belongs to $S$.** An eligible prime dividing $u$ divides the right side. It cannot divide $2b$, so it belongs to $S$. If $q\in S$, the same argument applies to every eligible prime divisor of $q+1$. Induct along a path.
2. **Every prime in $S$ is reachable.** Otherwise take the largest unreachable prime $p$. It divides the left side but cannot divide $u$. Thus $p\mid q+1$ for some $q\in S$. The number $q+1$ is even and $p$ is odd, so $2p\mid q+1$. Hence $q\ge2p-1>p$. By maximality $q$ is reachable, forcing $p$ to be reachable too.
3. **Each prime has exactly one source.** For $p\in S$ the right side contains $p$ exactly once. Taking valuations gives

$$
v_p(u)+\sum_{q\in S}v_p(q+1)=1.
$$

Exactly one term is 1 and the others vanish. A root has no parent. Every other prime has a unique parent. All edges point downward, so the resulting directed graph is a forest.

4. **Each path is short.** A step $q\to p$ gives $2(p-1)\le q-1$. Along $d$ steps from a root $r$, this implies $2^d(p-1)\le r-1$. Since $p\ge3$ and $r\mid u$, we have $2^{d+1}<u$. Following parents backward also proves uniqueness of the root and depth.

[Reach.lean](Reach.lean) handles the two inclusions, [Ledger.lean](Ledger.lean) the valuation identity, and [Paths.lean](Paths.lean) the path bounds and uniqueness.

## Bounding a second base

Suppose $s$ and $e$ satisfy the assumptions in [the second result](README.md#2-find-a-second-small-base). Divide the balance equation by the positive product of the powers. Then

$$
\prod_{t\in s}\left(1+\frac{1}{t^{e(t)}}\right)=2.
$$

Fix an arbitrary $q$ to exclude. Bound the contributions in four groups.

| Group | Upper bound | Reason |
|---|---|---|
| Base 2, if present | $17/16$ | $e(2)\ge4$ |
| Excluded $q$, if still present | $8/7$ | $q\ge7$ |
| Remaining bases with exponent at least 2 | $7/6$ | Compare with consecutive integers starting at 7 |
| Remaining $m$ bases of exponent 1 | $(B+m)/B$ | Assume all are at least $B$ |

For the third group use $1+1/t^2\le t^2/(t^2-1)$ and the cancellation

$$
\prod_{t=7}^{L}\frac{t^2}{(t-1)(t+1)}
=\frac76\frac{L}{L+1}\le\frac76 .
$$

For the fourth group the $i$-th smallest base, starting at $i=0$, is at least $B+i$. Multiplying the ratios $(B+i+1)/(B+i)$ gives $(B+m)/B$. [Ratio.lean](Ratio.lean) proves both estimates by removing the minimum from a finite set.

Multiplying the four bounds yields

$$
2\le\frac{17}{12}\frac{B+m}{B},
\qquad 7B\le17m.
$$

If every eligible $r$ violated $7r\le17m$, take $B=\lfloor17m/7\rfloor+1$ to get a contradiction. This also handles the empty set of eligible bases.

Finally, choose $q$ to be the smallest base of exponent one. If $L$ is the total number of bases of exponent one, we obtain a larger $r$ with $7r\le17(L-1)$. For prime bases we have $r\ge11$, hence $L\ge6$. See [Applications.lean](Applications.lean).

## What remains

The first argument gives the only possible $S$ for fixed $b,u$. Substituting it into the equation is still necessary. The second gives a bound in terms of a count that may itself grow. Neither result bounds all Fermat heights or all exponents of 2 in unitary perfect numbers.
