# Third-Party Notices and Attribution

This repository contains an original, clean-room Lean 4 formalization of **JSP-000626**
(Erdős Problem #764: Vaughan's theorem on the impossibility of
$\sum_{n \le N} 1_A \ast 1_A \ast 1_A(n) = c N + o(N^{1/4} / \sqrt{\log N})$ for $c > 0$).

## Upstream Lean Libraries & Verification Tooling (Pinned via Lake)

1. **`google-deepmind/formal-papers` (`FormalPapers`)**
   - URL: https://github.com/google-deepmind/formal-papers
   - Commit: `91adefe6461210c45db016e24d90cbff62062886`
   - License: Apache License 2.0 (Copyright 2026 Google LLC)
   - Provides the pinned `v4.36.0` Lake environment and `axioms` / `module-system` verification tooling.

2. **`TauCetiProject/TauCeti`** (transitive dependency of `FormalPapers`)
   - URL: https://github.com/TauCetiProject/TauCeti
   - Revision: `v4.36.0` (`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`)
   - License: Apache License 2.0

3. **`leanprover-community/mathlib4`** (transitive dependency of `FormalPapers`)
   - URL: https://github.com/leanprover-community/mathlib4
   - Revision: `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
   - License: Apache License 2.0

## Statement Alignment Reference

- **`google-deepmind/formal-conjectures`** (`FormalConjectures/ErdosProblems/764.lean`,
  `FormalConjecturesForMathlib/Algebra/Group/Indicator.lean`, and
  `FormalConjecturesForMathlib/Combinatorics/Additive/Convolution.lean`)
  - URL: https://github.com/google-deepmind/formal-conjectures
  - License: Apache License 2.0 (Copyright 2025–2026 The Formal Conjectures Authors)
  - Used as the reference specification for `Set.indicatorOne` (`𝟙_A`),
    `AdditiveCombinatorics.sumConv` (`∗`), `Erdos764.tripleRep`, `Erdos764.erdos_764`, and
    `Erdos764.erdos_764.variants.vaughan`.

## Mathematical Sources Credited

- **Robert C. Vaughan**, *On the addition of sequences of integers*, Journal of Number Theory
  4 (1972), 1–16 (`[Va72]`, https://doi.org/10.1016/0022-314X(72)90009-1). Resolves Erdős
  Problem #764 by proving that $\sum_{n \le N} 1_A \ast 1_A \ast 1_A(n) = c N + o(N^{1/4} / \sqrt{\log N})$
  cannot hold for any $A \subseteq \mathbb{N}$ and $c > 0$.
- **Paul Erdős and Wolfgang H. J. Fuchs**, *On a problem of additive number theory*, J. London
  Math. Soc. 31 (1956), 67–73 (`[EF56]`). Classical 2-fold theorem inspiring Erdős Problem #764.
- **Min Tang**, *On a problem of additive representation functions*, J. Number Theory 129 (2009),
  726–732, and **Xiao-Hui Yan**, *The optimal exponent in the Erdős–Fuchs theorem for $k$-fold
  sums* (`arXiv:2611.30890`). Radial-derivative and Fejér-tent weighted mean-square proof
  technique adapted in `JSP000626/RadialEstimate.lean`.

## Palomar Branch Dependency Simplification (`palomar-v4.36.0`)

On `palomar-v4.36.0`, the unused `FormalPapers` / `TauCeti` / `cslib` dependency chain has been removed; this branch depends directly on `leanprover-community/mathlib4` at pinned commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`, Apache-2.0) only.
