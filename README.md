# JSP-000626 (Erdős Problem #764) — Lean 4 Formalization

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of **JSP-000626** ([Erdős Problem #764](https://www.erdosproblems.com/764)), proving **both** `@[category research solved]` theorems in [`FormalConjectures/ErdosProblems/764.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/764.lean):
- **Vaughan's theorem (`[Va72]`)**: for every $A \subseteq \mathbb{N}$ and every constant $c > 0$,
  $$\sum_{n \le N} 1_A \ast 1_A \ast 1_A(n) = c N + o\!\left(\frac{N^{1/4}}{\sqrt{\log N}}\right)$$
  is impossible (`Erdos764.erdos_764.variants.vaughan`), and
- **Erdős's original $O(1)$ problem statement**: $\sum_{n \le N} 1_A \ast 1_A \ast 1_A(n) = c N + O(1)$ is impossible (`Erdos764.erdos_764`),
deduced from the stronger quarter-power impossibility theorem `JSP000626.erdos_764_quarter_power` ($\sum_{n \le N} 1_A \ast 1_A \ast 1_A(n) - c N \ne O(N^{1/4})$) and the quantitative weighted mean-square lower bound `JSP000626.exists_weightedEnergy_lower` ($\sum_{n \ge 0} P_3(A, c, n)^2 e^{-n/N} \gg_c N^{17/9}$).

## Main Theorems

For $A \subseteq \mathbb{N}$, define the polymorphic indicator $1_A = \mathrm{Set.indicatorOne}\ A$, sum convolution $(f \ast g)(n) = \sum_{p \in \mathrm{antidiagonal}(n)} f(p_1) g(p_2)$, and 3-fold representation function
$$\mathrm{tripleRep}(A, n) = (1_A \ast 1_A \ast 1_A)(n),$$
matching `FormalConjecturesForMathlib` and `FormalConjectures/ErdosProblems/764.lean` definitionally (`rfl`).

All target theorems are proved in `JSP000626/Main.lean` and re-exported in the `Erdos764` and `JSP000626` namespaces:

1. **`Erdos764.erdos_764.variants.vaughan`** (`[Va72]`):
   ```lean
   theorem erdos_764.variants.vaughan : ¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
       (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), tripleRep A n : ℝ) - c * N) =o[atTop]
         fun N ↦ (N : ℝ) ^ (1 / 4 : ℝ) / √(Real.log N)
   ```
2. **`Erdos764.erdos_764`**:
   ```lean
   theorem erdos_764 : ¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
       (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), tripleRep A n : ℝ) - c * N) =O[atTop]
         fun _ ↦ (1 : ℝ)
   ```
3. **`JSP000626.erdos_764_quarter_power`** and **`JSP000626.exists_weightedEnergy_lower`**:
   ```lean
   theorem erdos_764_quarter_power : ¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
       (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), Erdos764.tripleRep A n : ℝ) - c * N) =O[atTop]
         fun N ↦ (N : ℝ) ^ (1 / 4 : ℝ)
   ```

All theorems depend only on the three standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom `axiom` declarations, zero `@[megatheorem]` assumptions, and zero `native_decide` / `Lean.ofReduceBool` trust extensions.

## Architecture

| Module | Contents |
| --- | --- |
| `JSP000626/Defs.lean` | Definitions `Set.indicatorOne` (`𝟙_A`), `AdditiveCombinatorics.sumConv` (`∗`), and `Erdos764.tripleRep` matching `FormalConjectures` verbatim (`rfl`); cumulative sum `cumTripleRep`, discrepancy `tripleError`, polynomial bounds, and unit-disc generating-function identity `genF_cube_eq` ($F(z)^3 = \frac{cz}{1 - z} + (1 - z) D(z)$). |
| `JSP000626/FourierKernel.lean` | Exponential phases `expPhase`, orthogonality on $[-\pi, \pi]$, infinite Parseval identity `integral_norm_sq_tsum_expPhase`, Fejér tent Fourier positivity `fejer_tent_re_nonneg_and_diag`, and Fejér lower bound `fejer_lower_bound_tsum` on $[-T, T]$. |
| `JSP000626/RadialEstimate.lean` | Unit-disc parameterization `zParam N u t = e^{-u/N + it}` and chord bounds `zParam_chord_bounds`; radial differentiability on $(1/2, \infty)$ via `hasDerivAt_tsum_of_isPreconnected` avoiding complex cube-root branch cuts; Parseval + Fubini bound `integral_norm_sq_deltaF_le`; real-axis convexity bound ($2^{-1/3} - 2 \cdot 3^{-1/3} + 4^{-1/3} > 0.03$) and weighted energy lower bound `exists_weightedEnergy_lower` ($W(N) \gg_c N^{17/9}$). |
| `JSP000626/Main.lean` | Discrete AM–GM upper bound $W(N) = O(N^{3/2})$ under $P(n) = O(n^{1/4})$, proof of `erdos_764_quarter_power`, and `Erdos764` namespace exports `erdos_764.variants.vaughan` and `erdos_764`. |

## Reproduction

### Prerequisites
- [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`).
- Pinned dependencies in `lakefile.toml` and `lake-manifest.json`: `FormalPapers` (`91adefe6461210c45db016e24d90cbff62062886`), `TauCeti` (`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`), and `mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

### Fast Build (with upstream prebuilt caches)
```bash
lake exe cache get
lake build
```
To build everything from source without prebuilt caches, run `lake build --no-cache`.

### Axiom, Linter & Semantic-Bridge Verification
```bash
lake exe axioms --root JSP000626
lake exe runLinter --no-build JSP000626.Main
lake exe module-system JSP000626
lake env lean --trust=0 JSP000626.lean
lake env lean --trust=0 verification/SemanticBridge.lean
lake env lean --stdin <<'EOF'
import JSP000626
#check @Erdos764.erdos_764
#check @Erdos764.erdos_764.variants.vaughan
#check @JSP000626.erdos_764_quarter_power
#print axioms Erdos764.erdos_764
#print axioms Erdos764.erdos_764.variants.vaughan
#print axioms JSP000626.erdos_764_quarter_power
EOF
```

## License & Attribution
- **Mathematical solver**: Robert C. Vaughan, *On the addition of sequences of integers*, J. Number Theory 4 (1972), 1–16 (`[Va72]`). Streamlined radial-derivative weighted mean-square proof technique adapted from Xiao-Hui Yan, *The optimal exponent in the Erdős–Fuchs theorem for $k$-fold sums* (`arXiv:2611.30890`).
- **Lean 4 formalization**: `@haoruilee`, licensed under Apache-2.0 (`LICENSE`). Third-party dependency notices are recorded in `THIRD_PARTY.md`.
