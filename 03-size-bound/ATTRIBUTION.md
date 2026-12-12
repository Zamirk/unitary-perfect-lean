# Source history and scope

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)) developed the weighted estimate, its application, the independent arithmetic check and figures with OpenAI Codex (GPT-6). Codex assisted with research, formal proofs, review, writing and code. Mechanical verification and AI-assisted review provide the checks reported here. No claim of human peer review or a best-known numerical bound is intended.

## Mathematical context

- H. A. M. Frey, “Über unitär perfekte Zahlen”, *Elemente der Mathematik* 33(4), 95–96 (1978). The [first page](https://www.e-periodica.ch/view/edm-001/1978/33/105) and [second page](https://www.e-periodica.ch/view/edm-001/1978/33/106) give a historical bound of $10^{440}$. The spelling here follows the printed byline.
- [@mfmiami's reduction #48021](https://github.com/lefttosolve2/open-math-agents/pull/48021) supplies the count of 2,000 distinct odd prime factors occurring once. Its [size estimate](https://github.com/lefttosolve2/open-math-agents/blob/a57c12db4f09b1045ca70e3df77c114039b11814/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R4.lean#L3658-L3667) was $n>10^{7894}$. The comparison in this repository uses this particular Lean proof as its baseline.
- [Nawaf Mujtaba's December 2026 archive](https://doi.org/10.5281/zenodo.24767217) reports $n>10^{25385}$ for the same condition $3\nmid n$. See the [paper](https://github.com/Epiqplayz/erdos-1052-unitary-perfect-obstructions/blob/54fca487fed010ab0227fcae9ce360252c864ab5/paper/erdos1052_unitary_perfect_nawaf.tex#L114), [certificate verifier](https://github.com/Epiqplayz/erdos-1052-unitary-perfect-obstructions/blob/54fca487fed010ab0227fcae9ce360252c864ab5/code/verify_farkas_certificates.py) and [Lean coverage note](https://github.com/Epiqplayz/erdos-1052-unitary-perfect-obstructions/blob/54fca487fed010ab0227fcae9ce360252c864ab5/lean4/LEAN4_STATUS.md#L12). The proof here uses none of those external certificates.

## Lean sources

[Support/Balance.lean](Support/Balance.lean) contains the definitions of the [Formal Conjectures authors](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1052.lean), with the original copyright header, targeted imports and the open finiteness statement omitted. The remaining supporting proofs come from [Left To Solve](https://github.com/lefttosolve2/open-math-agents) under Apache 2.0.

| Author and upstream file | Use here |
|---|---|
| @adammcarter, [#619](https://github.com/lefttosolve2/open-math-agents/blob/528175872cbc8bacb8d4185a4d95135fc1fb225f/reductions/Erdos1052.erdos_1052.R1.lean#L43-L163) | Unitary divisors, product identity and [odd prime count](https://github.com/lefttosolve2/open-math-agents/blob/528175872cbc8bacb8d4185a4d95135fc1fb225f/reductions/Erdos1052.erdos_1052.R1.lean#L265-L290) |
| @adammcarter, [#915](https://github.com/lefttosolve2/open-math-agents/pull/915) | Earlier reduction in the chain, with no separate file needed here |
| @adammcarter, [#1834](https://github.com/lefttosolve2/open-math-agents/blob/7f4bb38f16c47652a4db68a00fe7d75bcad54c14/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean#L981-L1010) | Evenness of unitary perfect numbers |
| @adammcarter, [#12512](https://github.com/lefttosolve2/open-math-agents/blob/46ac3db55cc9f5560958567ae8c3d2ac2679e9a1/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.lean#L96-L148) | Valuation and congruence lemmas, with the needed part of `branch_none` restated and proved as `Balance.restrictions` |
| @mfmiami, [#48021](https://github.com/lefttosolve2/open-math-agents/blob/a57c12db4f09b1045ca70e3df77c114039b11814/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R4.lean#L3085) | Logarithmic bounds, the sieve, all 25 case certificates and the proof of `NoThreeCount.many_simple` |

We combined the selected lemmas in the `Balance` namespace, removed unrelated reduction targets, and adapted imports and references. The 25 upstream cases live in separate modules to limit peak memory. Shared declarations are public within `NoThreeCount` to support these imports. The older size calculation is omitted. [Size.lean](Size.lean) and [ThreeFree.lean](ThreeFree.lean) give the weighted bound and its application.

The verified statement is a lower bound. The two open hypotheses in #48021 ask for upper bounds. This repository makes no claim to have resolved either hypothesis, [Erdős 1052](https://www.erdosproblems.com/1052), or an award from Left To Solve.

[License](../LICENSE) · [Notice](../NOTICE) · [Pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)
