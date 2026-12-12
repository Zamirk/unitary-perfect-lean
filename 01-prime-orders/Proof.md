# Why different orders give different primes

Throughout, $b,n$ are integers with $b\ge 2$ and $n\ge1$. The order of $b$ modulo a prime $r$ coprime to $b$ is the smallest positive $j$ with $b^j\equiv1\pmod r$.

## 1. Find a new prime

Fix $t\ge2$ and an odd prime $\ell$. Each prime $r\mid t+1$ satisfies

$$
v_r(t^\ell+1)=v_r(t+1)+v_r(\ell).
$$

For odd $r$ this is lifting the exponent. For $r=2$, the quotient by $t+1$ is odd when $t$ is odd. The [Lean proof](Factors.lean) treats the latter case by applying the odd-exponent identity to $t$ and $-1$ over the integers.

If all prime factors of $t^\ell+1$ already divided $t+1$, the displayed identity would imply $t^\ell+1\mid (t+1)\ell$. But

$$
t^\ell+1 > (t+1)\ell
$$

unless $(t,\ell)=(2,3)$. For $t\ge3$ start at exponent 3, and for $t=2$ start at 5. Multiplying $t^i$ by $t$ preserves the strict inequality at each next exponent. Thus a prime $r$ divides $t^\ell+1$ without dividing $t+1$. This prime is odd.

## 2. Identify the order

Take $t=u^{\ell^d}$ with $u\ge2$ and $d\ge0$. For the new prime $r$,

$$
(-u)^{\ell^{d+1}}\equiv1\pmod r,\qquad
(-u)^{\ell^d}\not\equiv1\pmod r .
$$

The order of $-u$ is therefore $\ell^{d+1}$. Since $-1$ has order 2, the product $u=(-1)(-u)$ has order $2\ell^{d+1}$. This divides $r-1$. If $e$ is odd and $\ell^{d+1}\mid e$, the quotient is odd, so $r\mid u^e+1$. See [Orders.lean](Orders.lean).

## 3. Count orders for one prime

Suppose $\ell^k\mid n$ and put $u=b^{n/\ell^k}$. We have $b^n=u^{\ell^k}$. For $0\le a\le d<k$, each eligible $d$ produces a distinct order divisible by $2\ell^{a+1}$. Two such orders require two different primes for the fixed base $u$.

Only $u=2$, $\ell=3$, $d=0$ can fail. Starting at $a=1$ always works. Starting at $a=0$ gives all $k$ primes unless $b=2$, $\ell=3$ and $n=3^k$. See [Counts.lean](Counts.lean).

## 4. Count across primes

Write $n=2^s m$ with $m$ odd. This time use the **same base** $u=b^{2^s}$ for every odd prime dividing $m$. The orders $2\ell^j$ with $1\le j\le v_\ell(m)$ are distinct by unique factorization. A prime divisor of $u+1$ also divides $u^m+1$ and has order at most 2, so it contributes one more prime.

The only order that can be missing is 6 when $u=2$ and $3\mid m$. [Combined.lean](Combined.lean) proves this first bound. [Sharp.lean](Sharp.lean) handles the remaining exponents with another prime factor by a different argument.

Write an odd $n$ as $3^h w$ with $3\nmid w$. If $w>1$, start at $2^w+1$, where we have the extra prime. Each cubing replaces $t+1$ by $t^3+1$ with $t\ge 3$. Every old prime persists and at least one new prime appears by Step 1. Each cubing also adds exactly one to $\Omega_{\rm odd}(n)$ for the current exponent. Thus only positive powers of three can lose the extra prime for base 2.

## 5. Apply the count

If $q\mid p^e+1$ with $p\ge2$, $e>0$ and order $2\cdot3^k$ modulo $q$, then $p^{2e}\equiv1\pmod q$. Consequently $3^k\mid e$. Step 3 supplies at least $k-1$ primes congruent to 1 modulo 18, hence modulo 3.

The loss of one can occur even for prime $p,q$ and odd $e$. For $p=2$, $e=9$, $q=19$, the order is $18=2\cdot 3^2$ and $513=3^3\cdot19$ has just one prime divisor congruent to 1 modulo 3.

Now let $N>0$ satisfy the unitary divisor identity

$$
\prod_{p\mid N,\ p\ {\rm prime}} (1+p^{v_p(N)})=2N.
$$

For $e=v_p(N)>0$, each prime we counted divides $2N$ and is odd, so it divides $N$. [Application.lean](Application.lean) proves the count and this transfer. An absolute upper bound on the number of such primes would require a further argument.

## Classical comparison

The following comparison is mathematical context outside the Lean development. Let $\tau(m)$ count the positive divisors of $m$. For each $d>1$ dividing $m$, apply the [Bang–Zsigmondy theorem](https://bartmichels.github.io/files/zsigmondy_en.pdf) at index $2d$ to $u^{2d}-1$. Except for $(u,d)=(2,3)$, a primitive prime divisor has order exactly $2d$. It divides $u^d+1$ and therefore $u^m+1$. These primes are distinct and avoid all primes of $u+1$. Hence

$$
\omega(b^n+1)\ge \omega(u+1)+\tau(m)-1-\mathbf{1}_{u=2,\ 3\mid m}.
$$

This counts composite divisors of $m$ as well as prime powers. For example, at $b=2$, $n=45$, it gives five distinct primes, while our elementary Lean bound gives four. [Kalmynin’s Lemma 7](https://doi.org/10.1070/SM8848) proves $\omega(2^n+1)\ge\tau(n)-1$ for every odd positive $n$. The formalization makes no claim to a new record bound.
