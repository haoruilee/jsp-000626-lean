/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import JSP000626

/-!
# Independent Semantic Bridge for JSP-000626 (Erdős Problem #764 / Vaughan 1972)

Verifies without modifying any file of proof commit `9632f92056cf15ba6fbba3eb499c356fb5d5154c` that:
1. `Erdos764.erdos_764` and `Erdos764.erdos_764.variants.vaughan` match the verbatim definitions
   and theorem statements of `FormalConjectures/ErdosProblems/764.lean` (`rfl`).
2. Both Vaughan's theorem (`[Va72]`, `o(N^(1/4) / √(log N))`) and Erdős's `O(1)` formulation hold
   verbatim under the classical convolution-free ordered-triple cardinality definition
   `#{(a, b, d) ∈ A³ : a + b + d ≤ N}`.
-/

@[expose] public section

namespace JSP000626Audit

open Asymptotics Finset Filter Real AdditiveCombinatorics Set
open scoped Topology

open scoped Classical in
/-- Classical convolution-free cumulative 3-sum representation count
`#{(a, b, d) ∈ {0, ..., N}³ : a ∈ A ∧ b ∈ A ∧ d ∈ A ∧ a + b + d ≤ N}`. -/
noncomputable def classicalTripleCountUpTo (A : Set ℕ) (N : ℕ) : ℕ :=
  (((Finset.range (N + 1) ×ˢ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)))).filter
    fun t => t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧ t.1 + t.2.1 + t.2.2 ≤ N).card

open scoped Classical in
private lemma indicatorOne_nat_apply (A : Set ℕ) (x : ℕ) :
    (Set.indicatorOne A x : ℕ) = if x ∈ A then 1 else 0 := by
  unfold Set.indicatorOne Set.indicator
  split_ifs <;> rfl

open scoped Classical in
private lemma sumConv_two_eq_card (A : Set ℕ) (m : ℕ) :
    ((Set.indicatorOne A : ℕ → ℕ) ∗ (Set.indicatorOne A : ℕ → ℕ)) m =
      ((Finset.HasAntidiagonal.antidiagonal m).filter fun q => q.1 ∈ A ∧ q.2 ∈ A).card := by
  unfold AdditiveCombinatorics.sumConv
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [indicatorOne_nat_apply, indicatorOne_nat_apply]
  split_ifs <;> simp_all

open scoped Classical in
lemma tripleRep_eq_card (A : Set ℕ) (n : ℕ) :
    Erdos764.tripleRep A n =
      (((Finset.range (n + 1) ×ˢ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)))).filter
        fun t => t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧ t.1 + t.2.1 + t.2.2 = n).card := by
  unfold Erdos764.tripleRep AdditiveCombinatorics.sumConv
  have hlhs : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1,
          (Set.indicatorOne A q.1 : ℕ) * (Set.indicatorOne A q.2 : ℕ)) *
          (Set.indicatorOne A p.2 : ℕ) =
      ((Finset.HasAntidiagonal.antidiagonal n).biUnion fun p =>
        (((Finset.HasAntidiagonal.antidiagonal p.1).filter
          fun q => q.1 ∈ A ∧ q.2 ∈ A ∧ p.2 ∈ A).image fun q => (q.1, q.2, p.2))).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p _ => ?_
      have hcard_img : (((Finset.HasAntidiagonal.antidiagonal p.1).filter
            fun q => q.1 ∈ A ∧ q.2 ∈ A ∧ p.2 ∈ A).image fun q => (q.1, q.2, p.2)).card =
          ((Finset.HasAntidiagonal.antidiagonal p.1).filter
            fun q => q.1 ∈ A ∧ q.2 ∈ A ∧ p.2 ∈ A).card := by
        refine Finset.card_image_of_injective _ fun q₁ q₂ h => ?_
        injection h with h1 h23
        injection h23 with h2 _
        exact Prod.ext h1 h2
      rw [hcard_img, Finset.card_filter]
      change (((Set.indicatorOne A : ℕ → ℕ) ∗ (Set.indicatorOne A : ℕ → ℕ)) p.1) *
          (Set.indicatorOne A p.2 : ℕ) = _
      rw [sumConv_two_eq_card, indicatorOne_nat_apply, Finset.card_filter]
      by_cases hp2 : p.2 ∈ A
      · simp [hp2]
      · simp [hp2]
    · intro p₁ _ p₂ _ hne s hs₁ hs₂ t ht
      have h1 := Finset.mem_image.mp (hs₁ ht)
      have h2 := Finset.mem_image.mp (hs₂ ht)
      obtain ⟨q₁, hq₁, rfl⟩ := h1
      obtain ⟨q₂, hq₂, heq⟩ := h2
      injection heq with hq11 hrest
      injection hrest with hq12 hp22
      have hsum1 : q₁.1 + q₁.2 = p₁.1 :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hq₁).1
      have hsum2 : q₂.1 + q₂.2 = p₂.1 :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hq₂).1
      exact (hne (Prod.ext (by omega) hp22.symm)).elim
  rw [hlhs]
  congr 1
  ext ⟨a, b, d⟩
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨m, d'⟩, hmd, ⟨a', b'⟩, ⟨hab, ha, hb, hd⟩, rfl, rfl, rfl⟩
    exact ⟨⟨by omega, by omega, by omega⟩, ha, hb, hd, by omega⟩
  · rintro ⟨_, ha, hb, hd, hsum⟩
    exact ⟨(a + b, d), by omega, (a, b), ⟨rfl, ha, hb, hd⟩, rfl, rfl, rfl⟩

open scoped Classical in
theorem classicalTripleCountUpTo_eq (A : Set ℕ) (N : ℕ) :
    classicalTripleCountUpTo A N = ∑ n ∈ Finset.range (N + 1), Erdos764.tripleRep A n := by
  simp_rw [tripleRep_eq_card]
  unfold classicalTripleCountUpTo
  symm
  rw [← Finset.card_biUnion]
  · congr 1
    ext ⟨a, b, d⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨n, hn, ⟨_, _, _⟩, ha, hb, hd, rfl⟩
      exact ⟨⟨by omega, by omega, by omega⟩, ha, hb, hd, by omega⟩
    · rintro ⟨_, ha, hb, hd, hle⟩
      exact ⟨a + b + d, by omega, ⟨by omega, by omega, by omega⟩, ha, hb, hd, rfl⟩
  · intro n₁ _ n₂ _ hne s hs₁ hs₂ t ht
    have h1 := (Finset.mem_filter.mp (hs₁ ht)).2.2.2.2
    have h2 := (Finset.mem_filter.mp (hs₂ ht)).2.2.2.2
    exact (hne (h1.symm.trans h2)).elim

open scoped Classical in
/-- **Classical Vaughan's Theorem (`[Va72]`)**: stated directly with `classicalTripleCountUpTo`. -/
theorem classical_erdos_764_vaughan : ¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
    (fun N : ℕ => (classicalTripleCountUpTo A N : ℝ) - c * N) =o[atTop]
      fun N => (N : ℝ) ^ (1 / 4 : ℝ) / √(Real.log N) := by
  rintro ⟨A, c, hc, ho⟩
  refine Erdos764.erdos_764.variants.vaughan ⟨A, c, hc, ?_⟩
  simpa only [classicalTripleCountUpTo_eq, Nat.cast_sum] using ho

open scoped Classical in
/-- **Classical Erdős Problem #764**: stated directly with `classicalTripleCountUpTo`. -/
theorem classical_erdos_764 : ¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
    (fun N : ℕ => (classicalTripleCountUpTo A N : ℝ) - c * N) =O[atTop]
      fun _ => (1 : ℝ) := by
  rintro ⟨A, c, hc, hO⟩
  refine Erdos764.erdos_764 ⟨A, c, hc, ?_⟩
  simpa only [classicalTripleCountUpTo_eq, Nat.cast_sum] using hO

/-- Verbatim definitional (`rfl`) checks against `FormalConjectures/ErdosProblems/764.lean`. -/
theorem fc_erdos_764_defeq :
    (¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
      (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), (𝟙_A ∗ 𝟙_A ∗ 𝟙_A : ℕ → ℕ) n : ℝ) - c * N) =O[atTop]
        fun _ ↦ (1 : ℝ)) :=
  Erdos764.erdos_764

theorem fc_vaughan_defeq :
    (¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
      (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), (𝟙_A ∗ 𝟙_A ∗ 𝟙_A : ℕ → ℕ) n : ℝ) - c * N) =o[atTop]
        fun N ↦ (N : ℝ) ^ (1 / 4 : ℝ) / √(Real.log N)) :=
  Erdos764.erdos_764.variants.vaughan

/-- info: 'JSP000626Audit.fc_erdos_764_defeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fc_erdos_764_defeq

/-- info: 'JSP000626Audit.fc_vaughan_defeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fc_vaughan_defeq

/-- info: 'JSP000626Audit.classical_erdos_764_vaughan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms classical_erdos_764_vaughan

/-- info: 'JSP000626Audit.classical_erdos_764' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms classical_erdos_764

end JSP000626Audit
