# A size bound for unitary perfect numbers coprime to 3

If a positive integer $n$ is unitary perfect and $3$ does not divide $n$, then

$$
n>10^{11261}.
$$

Such a number would have at least **11,262 decimal digits**. Whether such a number exists remains a separate question.

The starting point is [@mfmiami’s proof in open-math-agents PR 48021](https://github.com/lefttosolve2/open-math-agents/pull/48021). Its [two relevant theorems](https://github.com/lefttosolve2/open-math-agents/blob/8e1c78702087a04e5e7a0d3742a50ef85046b76e/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R4.lean#L3658-L3667) give at least 2,000 distinct odd prime factors occurring exactly once and the size bound $n>10^{7894}$. Here we use only the count. The improvement comes from using the factors of $q+1$ alongside the primes $q$ and controlling their overlap.

Nawaf Mujtaba [reports a stronger numerical bound](https://github.com/Epiqplayz/erdos-1052-unitary-perfect-obstructions/blob/54fca487fed010ab0227fcae9ce360252c864ab5/README.md#L15-L17) using external certificates. The present proof checks the smaller bound inside Lean. See [the comparison](ATTRIBUTION.md).

## 1. Reduction to a statement about finite sets

A positive divisor $d$ of $n$ is unitary if $\gcd(d,n/d)=1$. For each prime power $p^a$ occurring in the factorization of $n$ with exact exponent $a$, either all of $p^a$ goes into $d$ or none of it does. Summing over these independent choices gives $\prod_{p^a\parallel n}(1+p^a)$ as the sum of the unitary divisors. By definition this sum equals $2n$ when $n$ is unitary perfect. This is the [product identity used in the upstream proof](https://github.com/lefttosolve2/open-math-agents/blob/8e1c78702087a04e5e7a0d3742a50ef85046b76e/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean#L191-L199).

Let $Q$ be the set of odd primes occurring exactly once in $n$. The count theorem gives $|Q|\ge 2000$. The elements of $Q$ are distinct prime divisors of $n$, so their product divides $n$. Each $q\in Q$ contributes a separate factor $q+1$ to the product identity, so the product of those factors divides $2n$. Since $3\nmid n$, neither $q$ nor $q+1$ is divisible by $3$. Hence $q\equiv1\pmod 3$. As $q$ is odd, $q\equiv1\pmod 6$.

The rest of the proof establishes the following more general theorem, formalized as `UnitarySize.size` in [Size.lean](Size.lean).

**Finite-set theorem**

Suppose $n>0$ and $Q$ is a finite set of at least 2,000 primes congruent to $1$ modulo $6$. If

$$
\prod_{q\in Q}q\mid n
\qquad\text{and}\qquad
\prod_{q\in Q}(q+1)\mid 2n,
$$

then $n>10^{11261}$.

## 2. Split the successor of each prime

Set $T=786432$ and $L=T/2=393216$. All products indexed by $p$ in this section are over primes. Define

$$
P=\prod_{p\le443}p,
\qquad H=\prod_{\substack{p\le443\\p\equiv1\pmod6}}p,
\qquad M=\prod_{p\le443}p^{e_p},
$$

where $e_p$ is the greatest integer $e$ with $p^e\le L$. Thus $M$ is even and every prime dividing it is at most 443. Lean checks the latter fact using $M\mid(443!)^2$ and verifies the required small prime divisibilities directly.

For each positive integer $x$, set

$$
s(x)=\gcd(x+1,M),\qquad d(x)=\frac{x+1}{s(x)}.
$$

Put $u(x)=d(x)$ if $1<d(x)<444^2$ and $\gcd(d(x),P)=1$. Otherwise put $u(x)=1$. If $u(x)>1$ then it is prime. Indeed, any composite integer below $444^2$ has a prime divisor below 444, contradicting coprimality with $P$.

Split the retained part of $x+1$ into $f(x)$ and $r(x)$ by the following rule.

| Condition | $f(x)$ | $r(x)$ |
| --- | --- | --- |
| $u(x)\equiv1\pmod6$ | $s(x)$ | $u(x)$ |
| Otherwise | $s(x)u(x)$ | $1$ |

In both cases $f(x)r(x)=s(x)u(x)\mid x+1$. The factor $r(x)$ is either 1 or a prime congruent to 1 modulo 6. The distinction matters because a larger prime in any other residue class cannot itself be a member of $Q$.

## 3. Bound the common factors

Write

$$
A=\prod_{q\in Q}q,\qquad B=\prod_{q\in Q}f(q)r(q),
\qquad E=Q\cap\{r(q)\mid q\in Q\},
\qquad D=\prod_{p\in E}p.
$$

An empty product equals 1. The hypotheses imply $A\mid n$ and $B\mid 2n$, so $\operatorname{lcm}(A,B)\mid 2n$.

If a prime $p$ divides $\gcd(A,B)$, then $p\in Q$ and $p$ divides $s(q)u(q)$ for some $q\in Q$. If $p\mid s(q)$, then $p\le443$ since $s(q)\mid M$. As $p\equiv1\pmod6$, this gives $p\mid H$. If $p\mid u(q)$, primality of a nontrivial $u(q)$ forces $u(q)=p$. Hence $r(q)=p$ and $p\in E$, so $p\mid D$.

Since $A$ is squarefree, its divisor $\gcd(A,B)$ is squarefree too. Every prime factor of this divisor divides $HD$, so $\gcd(A,B)\mid HD$. Using the gcd–lcm product identity gives

$$
AB=\gcd(A,B)\operatorname{lcm}(A,B)\le 2nHD. \tag{1}
$$

The set $E$ can vary with $Q$. The next step removes the unknown factor $D$ from the estimate.

## 4. Weights that account for overlap

For positive integers $x$, define

$$
a(x)=x f(x),\qquad b(x)=\min(T,a(x)),
$$

$$
k(x)=\min\!\left(x,\max\!\left(1,\left\lfloor\frac{a(x)}{T}\right\rfloor\right)\right),
\qquad W(x)=b(x) k(r(x)).
$$

The two useful inequalities are $1\le k(x)\le x$ and $b(x)k(x)\le a(x)$. For the second, if $a(x)<T$ then $b(x)=a(x)$ and $k(x)=1$. If $a(x)\ge T$ then $b(x)=T$ and $k(x)\le\lfloor a(x)/T\rfloor$.

For example, $3217+1=2\cdot1609$. We get $f(3217)=2$ and $r(3217)=1609$. Since $1610=2\cdot5\cdot7\cdot23$ divides $M$, we have $a(1609)=1609\cdot1610=2590490$. Thus $k(1609)=3$ and $W(3217)=6434\cdot3=19302$. Even if 1609 belongs to $Q$, its own capped weight can accommodate this factor of 3 because $3T\le2590490$.

For each $p\in E$ choose one $q_p\in Q$ with $r(q_p)=p$. Distinct $p$ give distinct chosen indices since $r$ is a function. For a chosen index the identity $k(r(q_p))p=r(q_p)k(p)$ holds. For every other index use $k(r(q))\le r(q)$. Multiplying all these comparisons gives

$$
D\prod_{q\in Q}k(r(q))
\le \left(\prod_{q\in Q}r(q)\right)\left(\prod_{p\in E}k(p)\right). \tag{2}
$$

This argument also covers repeated values of $r(q)$. Only one occurrence is chosen for each $p\in E$.

Because $E\subseteq Q$ and $k(q)\ge1$, we have

$$
\left(\prod_{q\in Q}b(q)\right)\left(\prod_{p\in E}k(p)\right)
\le\prod_{q\in Q}b(q)k(q)\le\prod_{q\in Q}a(q). \tag{3}
$$

Multiply (2) by $\prod_{q\in Q}b(q)$ and apply (3). Using $a(q)=qf(q)$ gives

$$
D\prod_{q\in Q}W(q)\le
\prod_{q\in Q}r(q)a(q)=AB\le 2nHD.
$$

The final inequality is (1). Cancel $D>0$ to obtain

$$
\prod_{q\in Q}W(q)\le 2nH. \tag{4}
$$

## 5. A finite lower bound for the product

For $q\in Q$, both $q+1$ and $M$ are even, so $s(q)\ge2$ and $a(q)\ge2q$. If $W(q)<T$ then $b(q)<T$ because $k(r(q))\ge1$. The definition of $b$ gives $a(q)<T$, hence $q<T/2=393216$.

Consequently any $q\in Q$ of weight below $T$ occurs among the 65,536 integers $6i+1$ with $0\le i<65536$. Form a finite set $F$ from these integers by requiring $q>1$, $W(q)<T$, and the following sieve condition.

* For $q\le443$, require $q$ to be prime.
* For $q>443$, require $\gcd(q,P)=1$.

Every prime greater than 443 passes the second condition. The sieve may retain composites, which is harmless because we only need all the low-weight members of $Q$ to be present in $F$.

The exact finite calculation gives

$$
|F|=683,\qquad
T^{1317}\prod_{q\in F}W(q)>2H\cdot10^{11261}. \tag{5}
$$

To see why this suffices, $|Q\setminus F|-|F\setminus Q|=|Q|-|F|\ge1317$. Each term in $Q\setminus F$ has weight at least $T$, and each term in $F\setminus Q$ has weight below $T$. Pair each member of $F\setminus Q$ with a distinct member of $Q\setminus F$. At least 1,317 members of $Q\setminus F$ remain. Including the common product over $Q\cap F$ yields

$$
\prod_{q\in Q}W(q)\ge T^{1317}\prod_{q\in F}W(q)>2H\cdot10^{11261}.
$$

Together with (4) and $H>0$, this proves the theorem.

## 6. Reproduce the finite calculation

Run the following from the directory containing [arithmetic.py](arithmetic.py). The script requires Python 3.10 or later and uses only the standard library.

```sh
python3 arithmetic.py
python3 arithmetic.py --lean Size.lean
```

The first command constructs $P,H,M$ from the primes through 443 and computes every weight using integer arithmetic, with no logarithms or floating-point approximations. The second additionally compares all four constants and the sixteen block certificates with the Lean source. To print those declarations, run `python3 arithmetic.py --emit-lean`.

Each block contains 4,096 consecutive indices $i$. The retained counts in order are

```text
289, 63, 51, 48, 39, 31, 14, 26, 21, 17, 18, 16, 14, 11, 7, 18
```

The total is 683. A further check on the product is

$$
\left\lfloor
\frac{10^{12}T^{1317}\prod_{q\in F}W(q)}{2H\cdot10^{11261}}
\right\rfloor=2601990597963.
$$

Lean verifies each block product and count by `decide +kernel`. The lemma `block_spec` proves that recursively combining two adjacent blocks multiplies their products and adds their counts over the intended disjoint sets of indices. The lemma `check` then verifies (5) with exact integers. The Lean proof runs independently of the Python script.
