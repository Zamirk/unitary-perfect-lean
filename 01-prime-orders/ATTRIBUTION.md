# Provenance and scope

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)) developed this repository with OpenAI Codex. Codex contributed to the mathematical reasoning, Lean proofs, checks, figures and documentation. A separate AI review examined the order argument, the initial combined bound and the numerical examples. The later cubing argument in [Sharp.lean](Sharp.lean) is also checked by Lean. No claim of human peer review or mathematical priority is made.

## Formal sources

- [@bennybuoy’s proof of the single-order step](https://github.com/lefttosolve2/open-math-agents/blob/1db8188518714ea0b494e7c6d94208e5e998a6ee/proofs/Erdos1052.erdos_1052.R4.H1.R3.H2.R1.H3.R2.H1.lean) gives the order argument for the prime 3. [Orders.lean](Orders.lean) adapts the argument using the negative base and coprime orders to arbitrary odd primes.
- [@bennybuoy’s counting reduction](https://github.com/lefttosolve2/open-math-agents/blob/fdf411b169ba23270dd00dfd34897bc6fec6558c/reductions/Erdos1052.erdos_1052.R4.H1.R3.H2.R1.H3.R2.H2.R1.lean) supplies the counting question and the product argument adapted in [Application.lean](Application.lean). The second hypothesis of that reduction asks for a uniform upper bound and remains outside this development.
- [Our submission to Left To Solve](https://github.com/lefttosolve2/open-math-agents/pull/268590) treats the first hypothesis. This repository develops the more general statements independently of the registry imports. Submission does not imply acceptance.
- A related Lean result appears in [@7fff-zip’s reduction for A323748](https://github.com/lefttosolve2/open-math-agents/blob/3cdfe36dd7e2b503948db32e61e18f34cae316e5/reductions/oeis-a323748.R1.lean#L244-L247). See also [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib) for multiplicities, factorization and multiplicative orders.

## Mathematical sources

- A. B. Kalmynin, [On Novák numbers](https://www.mathnet.ru/eng/sm8848), *Sbornik Mathematics* 209 (2018), 491–502. Lemma 7 on page 495 counts divisors for base 2 and odd exponents.
- Bart Michels, [exposition of Zsigmondy’s theorem](https://bartmichels.github.io/files/zsigmondy_en.pdf). [Proof.md](Proof.md) compares the elementary formalization with a classical consequence.
- [Erdős problem 1052](https://www.erdosproblems.com/1052) provides the motivating finiteness question.
- [OEIS A046799](https://oeis.org/A046799) tabulates the counts in the second figure. The plots are generated from scratch and use no external data files.

## License

The code, text and figures in this repository are released under [Apache 2.0](../LICENSE). The [upstream notice](../NOTICE) is retained for the adapted Lean material. Linked publications and external data retain their own terms.
