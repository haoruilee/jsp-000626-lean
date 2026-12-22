module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Finset.Prod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Order.Filter.AtTopBot.Basic
public import verification.SemanticBridge

/-!
# Proved Solution for JSP-000626 (Erdős Problem #764 / Vaughan 1972)

Delegates directly to the verified pure-Mathlib semantic bridge in `verification/SemanticBridge.lean`.
-/

@[expose] public section

open Asymptotics Finset Filter Real Set
open scoped Topology

namespace JSP000626Palomar

open scoped Classical in
/-- Classical convolution-free cumulative 3-sum representation count
`#{(a, b, d) ∈ {0, ..., N}³ : a ∈ A ∧ b ∈ A ∧ d ∈ A ∧ a + b + d ≤ N}`. -/
noncomputable def classicalTripleCountUpTo (A : Set ℕ) (N : ℕ) : ℕ :=
  (((Finset.range (N + 1) ×ˢ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)))).filter
    fun t => t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧ t.1 + t.2.1 + t.2.2 ≤ N).card

theorem fc_erdos_764_defeq :
    ¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
      (fun N : ℕ ↦
        (∑ n ∈ Finset.range (N + 1),
          ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
            (∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1,
              Set.indicator A (fun _ ↦ (1 : ℕ)) q.1 * Set.indicator A (fun _ ↦ (1 : ℕ)) q.2) *
              Set.indicator A (fun _ ↦ (1 : ℕ)) p.2 : ℕ) : ℝ)) - c * N) =O[atTop]
        fun _ ↦ (1 : ℝ) :=
  JSP000626Audit.fc_erdos_764_defeq

theorem fc_vaughan_defeq :
    ¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
      (fun N : ℕ ↦
        (∑ n ∈ Finset.range (N + 1),
          ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
            (∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1,
              Set.indicator A (fun _ ↦ (1 : ℕ)) q.1 * Set.indicator A (fun _ ↦ (1 : ℕ)) q.2) *
              Set.indicator A (fun _ ↦ (1 : ℕ)) p.2 : ℕ) : ℝ)) - c * N) =o[atTop]
        fun N ↦ (N : ℝ) ^ (1 / 4 : ℝ) / √(Real.log N) :=
  JSP000626Audit.fc_vaughan_defeq

open scoped Classical in
theorem classical_erdos_764 : ¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
    (fun N : ℕ => (classicalTripleCountUpTo A N : ℝ) - c * N) =O[atTop]
      fun _ => (1 : ℝ) :=
  JSP000626Audit.classical_erdos_764

open scoped Classical in
theorem classical_erdos_764_vaughan : ¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
    (fun N : ℕ => (classicalTripleCountUpTo A N : ℝ) - c * N) =o[atTop]
      fun N => (N : ℝ) ^ (1 / 4 : ℝ) / √(Real.log N) :=
  JSP000626Audit.classical_erdos_764_vaughan

end JSP000626Palomar
