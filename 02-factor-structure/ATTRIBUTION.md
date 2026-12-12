# Attribution and prior work

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)) developed this repository with OpenAI Codex. Codex contributed mathematical arguments, Lean code, numerical checks, figures and documentation. Multiple AI agents participated. The results have been checked by Lean. No claim of mathematical priority or human peer review is made.

## Formal sources

1. @bennybuoy proposed the [reachability statement and descending shifts](https://github.com/lefttosolve2/open-math-agents/blob/c3b9a2811649c8aca7850105330c6883ab04217a/reductions/Erdos1052.erdos_1052.R2.H2.R10.H1.R1.H3.R2.H2.R1.lean). [Our submission](https://github.com/lefttosolve2/open-math-agents/pull/268817) proves the first step. Here [Reach.lean](Reach.lean) uses the unrestricted form of the equivalence. [Ledger.lean](Ledger.lean) and [Paths.lean](Paths.lean) add source multiplicities, uniqueness of the root and depth, and a geometric bound.
2. @bennybuoy formulated the [second small base step](https://github.com/lefttosolve2/open-math-agents/blob/6cbb14f3074c2a72c9bd2c670e6560368a64bf9d/reductions/Erdos1052.erdos_1052.R1.H2.R5.H3.R2.H3.R1.H2.R1.lean). The preceding [first small base proof](https://github.com/lefttosolve2/open-math-agents/pull/100355) uses the same idea of bounding the contribution of higher powers by a telescoping product. [Our submission](https://github.com/lefttosolve2/open-math-agents/pull/268851) counts the remaining bases of exponent one and orders them to improve the bound. [Ratio.lean](Ratio.lean) exposes the individual inequalities.
3. [Applications.lean](Applications.lean) adapts the step statements and adds two consequences. The repository builds against [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib) without importing any open conjecture. Links to submissions identify provenance and do not imply acceptance.

## Mathematical context

- [Erdős problem 1052](https://www.erdosproblems.com/1052) asks whether only finitely many unitary perfect numbers exist.
- M. V. Subbarao and L. J. Warren, [Unitary perfect numbers](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/741FD190AF22FFAC67645BCB29324531/S000843950005267Xa.pdf), *Canadian Mathematical Bulletin* 9 (1966), 147–153, give the product description.
- [OEIS A002827](https://oeis.org/A002827) lists the five examples checked in [graphs.py](graphs.py). The program factors each integer and verifies the balance, multiplicities and edges by integer arithmetic.
- Tom Maciejewski, [Bounded-box reductions in the Subbarao-Warren problem for unitary perfect numbers](https://arxiv.org/abs/2605.20475), considers a related graph of prime dependencies. The proofs here do not assume any results from that preprint.
- For a different question about how many primes must occur in a unitary perfect number indivisible by 3, see [@mfmiami’s earlier Lean development](https://github.com/lefttosolve2/open-math-agents/pull/48021). The bound on a second base in this project concerns its size relative to the number of eligible bases.

## License

The code, text and figures are released under [Apache 2.0](../LICENSE). The [upstream notice](../NOTICE) is retained for the adapted Lean material. Linked publications retain their own terms.
