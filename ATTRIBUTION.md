# Attribution and prior work

Samir Kahvedzic directed this investigation. OpenAI Codex assisted with the mathematical arguments, Lean code, numerical checks, figures and exposition. Additional AI review does not constitute independent human peer review. No claim of mathematical priority or platform credit is made.

## Chapter credits

Each chapter preserves its source acknowledgements, including the individual contributors, prior proofs and limits of the result.

1. [Prime orders](01-prime-orders/ATTRIBUTION.md) builds on work by @bennybuoy. Its proof guide compares the result with classical primitive-divisor theorems.
2. [Factor structure](02-factor-structure/ATTRIBUTION.md) covers two steps from @bennybuoy’s reductions of Erdős 1052.
3. [Size without 3](03-size-bound/ATTRIBUTION.md) retains the upstream case certificates and credits their authors. The Lean estimate uses a prior bound on the number of primes. A larger computational bound is available.

## Provenance of this edition

The three original Git histories are parents of the consolidation commit. The 42 mathematical Lean modules retain their original contents. Their layout, the shared import, documentation, build, verification and figures are organized here as one project.

| Chapter | Original repository | Original commit preserved in this repository |
|---|---|---|
| Prime orders | `power-plus-one-lean` | [17c2156](https://github.com/Zamirk/unitary-perfect-lean/tree/17c2156256025cf53175f1c291e03453ceef7371) |
| Factor structure | `unitary-perfect-lean` | [22b527a](https://github.com/Zamirk/unitary-perfect-lean/tree/22b527a50d90fb7ed78b12bba62ebd667b58e217) |
| Size without 3 | `unitary-size-lean` | [0d7549d](https://github.com/Zamirk/unitary-perfect-lean/tree/0d7549d9088e4459733721df79073b49c91e9f9e) |

[Apache 2.0](LICENSE) · [Upstream notice](NOTICE) · [Pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)
