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

public import Mathlib

/-!
# Definitions, Additive Convolutions, and Generating Function Identity for JSP-000626 (Erdős #764)

Develops the algebraic and power-series foundation for Erdős Problem #764 (`JSP-000626`):
* `Set.indicatorOne` (`𝟙_A`) and `AdditiveCombinatorics.sumConv` (`∗`), matching
  `FormalConjecturesUtil` (`FormalConjecturesForMathlib`) verbatim (`rfl`).
* `Erdos764.tripleRep` (`𝟙_A ∗ 𝟙_A ∗ 𝟙_A`), matching `FormalConjectures/ErdosProblems/764.lean`
  verbatim (`rfl`).
* Cumulative representation sum `cumTripleRep A n`, linear discrepancy `tripleError A c n`,
  polynomial growth bounds, and the exact unit-disc generating-function identity
  `genF A z ^ 3 = c * z / (1 - z) + (1 - z) * genD A c z` for all `‖z‖ < 1`.
-/

@[expose] public section

namespace Set

/-- Polymorphic indicator function `𝟙_A` equal to `1` on `A` and `0` outside `A`.
Matches `FormalConjecturesForMathlib/Algebra/Group/Indicator.lean` verbatim (`rfl`). -/
noncomputable def indicatorOne {α R : Type*} [One R] [Zero R] (A : Set α) : α → R :=
  indicator A (fun _ ↦ 1)

/-- Scoped notation `𝟙_A` for `Set.indicatorOne A`. -/
scoped notation "𝟙_" A:max => indicatorOne A

end Set

namespace AdditiveCombinatorics

/-- Sum convolution `(f ∗ g) n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 * g p.2`.
Matches `FormalConjecturesForMathlib/Combinatorics/Additive/Convolution.lean` verbatim (`rfl`). -/
def sumConv {R : Type*} [Semiring R] (f g : ℕ → R) (n : ℕ) : R :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 * g p.2

/-- Infix notation `f ∗ g` for additive sum convolution `AdditiveCombinatorics.sumConv f g`. -/
infixl:70 " ∗ " => sumConv

end AdditiveCombinatorics

section Erdos764Defs

open Filter Asymptotics AdditiveCombinatorics Set

namespace Erdos764

/-- The number of representations of `n` as an ordered sum of three elements of `A`,
$1_A\ast 1_A\ast 1_A(n)$.
Matches `FormalConjectures/ErdosProblems/764.lean` verbatim (`rfl`). -/
noncomputable def tripleRep (A : Set ℕ) : ℕ → ℕ := 𝟙_A ∗ 𝟙_A ∗ 𝟙_A

end Erdos764

end Erdos764Defs

namespace JSP000626

open Finset Filter Asymptotics AdditiveCombinatorics
open scoped Topology

/-- Cumulative 3-fold representation count $\sum_{m = 0}^n r_3(A, m)$. -/
noncomputable def cumTripleRep (A : Set ℕ) (n : ℕ) : ℝ :=
  (∑ m ∈ Finset.range (n + 1), Erdos764.tripleRep A m : ℝ)

/-- Linear discrepancy $P_3(A, c, n) = \sum_{m = 0}^n r_3(A, m) - c n$. -/
noncomputable def tripleError (A : Set ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  cumTripleRep A n - c * (n : ℝ)

/-! ### Elementary Polynomial Growth Bounds -/

lemma indicatorOne_nat_le_one (A : Set ℕ) (n : ℕ) : (Set.indicatorOne A n : ℕ) ≤ 1 := by
  classical
  unfold Set.indicatorOne Set.indicator
  split_ifs <;> simp

lemma sumConv_two_le (A : Set ℕ) (n : ℕ) :
    ((Set.indicatorOne A : ℕ → ℕ) ∗ (Set.indicatorOne A : ℕ → ℕ)) n ≤ n + 1 := by
  calc ((Set.indicatorOne A : ℕ → ℕ) ∗ (Set.indicatorOne A : ℕ → ℕ)) n
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (Set.indicatorOne A p.1 : ℕ) * (Set.indicatorOne A p.2 : ℕ) := rfl
    _ ≤ ∑ _p ∈ Finset.HasAntidiagonal.antidiagonal n, 1 := by
        refine Finset.sum_le_sum fun p _ => ?_
        calc (Set.indicatorOne A p.1 : ℕ) * (Set.indicatorOne A p.2 : ℕ) ≤ 1 * 1 :=
              Nat.mul_le_mul (indicatorOne_nat_le_one A p.1) (indicatorOne_nat_le_one A p.2)
          _ = 1 := one_mul 1
    _ = (Finset.HasAntidiagonal.antidiagonal n).card := by simp
    _ = n + 1 := Finset.Nat.card_antidiagonal n

lemma tripleRep_le_cube (A : Set ℕ) (n : ℕ) : Erdos764.tripleRep A n ≤ (n + 1) ^ 3 := by
  calc Erdos764.tripleRep A n
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          ((Set.indicatorOne A : ℕ → ℕ) ∗ (Set.indicatorOne A : ℕ → ℕ)) p.1 *
            (Set.indicatorOne A p.2 : ℕ) := rfl
    _ ≤ ∑ _p ∈ Finset.HasAntidiagonal.antidiagonal n, (n + 1) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_sum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hp1 : p.1 ≤ n := by omega
        calc ((Set.indicatorOne A : ℕ → ℕ) ∗ (Set.indicatorOne A : ℕ → ℕ)) p.1 *
              (Set.indicatorOne A p.2 : ℕ)
            ≤ (p.1 + 1) * 1 := Nat.mul_le_mul (sumConv_two_le A p.1) (indicatorOne_nat_le_one A p.2)
          _ ≤ n + 1 := by omega
    _ = (n + 1) * (n + 1) := by rw [Finset.sum_const, Finset.Nat.card_antidiagonal, smul_eq_mul]
    _ ≤ (n + 1) ^ 3 := by
        calc (n + 1) * (n + 1) = (n + 1) ^ 2 * 1 := by ring
          _ ≤ (n + 1) ^ 2 * (n + 1) := Nat.mul_le_mul_left _ (by omega)
          _ = (n + 1) ^ 3 := by ring

lemma cumTripleRep_nonneg (A : Set ℕ) (n : ℕ) : 0 ≤ cumTripleRep A n := by
  unfold cumTripleRep
  positivity

lemma cumTripleRep_le_pow_four (A : Set ℕ) (n : ℕ) :
    cumTripleRep A n ≤ ((n : ℝ) + 1) ^ (4 : ℕ) := by
  have hnat : ∑ m ∈ Finset.range (n + 1), Erdos764.tripleRep A m ≤ (n + 1) ^ 4 := by
    calc ∑ m ∈ Finset.range (n + 1), Erdos764.tripleRep A m
        ≤ ∑ _m ∈ Finset.range (n + 1), (n + 1) ^ 3 := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          exact (tripleRep_le_cube A m).trans (Nat.pow_le_pow_left (by omega) 3)
      _ = (n + 1) ^ 4 := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          ring
  unfold cumTripleRep
  exact_mod_cast hnat

lemma abs_tripleError_le (A : Set ℕ) (c : ℝ) (n : ℕ) :
    |tripleError A c n| ≤ (1 + |c|) * ((n : ℝ) + 1) ^ (4 : ℕ) := by
  unfold tripleError
  have h1 : |cumTripleRep A n| ≤ ((n : ℝ) + 1) ^ (4 : ℕ) := by
    rw [abs_of_nonneg (cumTripleRep_nonneg A n)]
    exact cumTripleRep_le_pow_four A n
  have hn_le : (n : ℝ) ≤ ((n : ℝ) + 1) ^ (4 : ℕ) := by
    have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (n : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      _ = ((n : ℝ) + 1) ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ ((n : ℝ) + 1) ^ (4 : ℕ) := pow_le_pow_right₀ (by linarith) (by omega)
  have habs_cn : |c * (n : ℝ)| = |c| * (n : ℝ) := by
    have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    rw [abs_mul, hn_abs]
  calc |cumTripleRep A n - c * (n : ℝ)|
      ≤ |cumTripleRep A n| + |c * (n : ℝ)| := abs_sub _ _
    _ = |cumTripleRep A n| + |c| * (n : ℝ) := by rw [habs_cn]
    _ ≤ ((n : ℝ) + 1) ^ (4 : ℕ) + |c| * ((n : ℝ) + 1) ^ (4 : ℕ) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left hn_le (abs_nonneg c))
    _ = (1 + |c|) * ((n : ℝ) + 1) ^ (4 : ℕ) := by ring

/-! ### Power Series Summability & Generating Functions on the Unit Disc -/

/-- Summability of `((n : ℝ) + 1) ^ d * r ^ n` for `0 ≤ r < 1`. -/
lemma summable_succ_pow_mul_geometric {r : ℝ} (d : ℕ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ d * r ^ n) := by
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ d * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one d hr_norm
  have hgeo : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((hbase.add hgeo).mul_left ((2 : ℝ) ^ d))
  by_cases hn : n = 0
  · subst hn
    simp only [CharP.cast_eq_zero, zero_add, one_pow, pow_zero, mul_one]
    calc (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      _ ≤ (2 : ℝ) ^ d * ((0 : ℝ) ^ d + 1) :=
          le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))
  · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    have hle : ((n : ℝ) + 1) ^ d ≤ (2 * (n : ℝ)) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) d
    calc ((n : ℝ) + 1) ^ d * r ^ n ≤ (2 * (n : ℝ)) ^ d * r ^ n :=
          mul_le_mul_of_nonneg_right hle (pow_nonneg hr0 n)
      _ = (2 : ℝ) ^ d * ((n : ℝ) ^ d * r ^ n) := by ring
      _ ≤ (2 : ℝ) ^ d * ((n : ℝ) ^ d * r ^ n + r ^ n) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hr0 n)) (by positivity)

/-- Generating function $F(z) = \sum_{n=0}^\infty \mathbf{1}_A(n) z^n$ on $|z| < 1$. -/
noncomputable def genF (A : Set ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((Set.indicatorOne A n : ℕ) : ℂ) * z ^ n

/-- Discrepancy generating function $D(z) = \sum_{n=0}^\infty P_3(A, c, n) z^n$ on $|z| < 1$. -/
noncomputable def genD (A : Set ℕ) (c : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (tripleError A c n : ℂ) * z ^ n

lemma summable_norm_genF (A : Set ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ‖((Set.indicatorOne A n : ℕ) : ℂ) * z ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (norm_nonneg z) hz)
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  calc ((Set.indicatorOne A n : ℕ) : ℝ) * ‖z‖ ^ n ≤ 1 * ‖z‖ ^ n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast indicatorOne_nat_le_one A n) (by positivity)
    _ = ‖z‖ ^ n := one_mul _

lemma summable_genF (A : Set ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ((Set.indicatorOne A n : ℕ) : ℂ) * z ^ n) :=
  (summable_norm_genF A hz).of_norm

lemma summable_norm_genD (A : Set ℕ) (c : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ‖(tripleError A c n : ℂ) * z ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_succ_pow_mul_geometric 4 (norm_nonneg z) hz).mul_left (1 + |c|))
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc |tripleError A c n| * ‖z‖ ^ n
      ≤ ((1 + |c|) * ((n : ℝ) + 1) ^ (4 : ℕ)) * ‖z‖ ^ n :=
        mul_le_mul_of_nonneg_right (abs_tripleError_le A c n) (by positivity)
    _ = (1 + |c|) * (((n : ℝ) + 1) ^ (4 : ℕ) * ‖z‖ ^ n) := by ring

lemma summable_genD (A : Set ℕ) (c : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => (tripleError A c n : ℂ) * z ^ n) :=
  (summable_norm_genD A c hz).of_norm

lemma genF_cube_eq_tsum_tripleRep (A : Set ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    genF A z ^ 3 = ∑' n : ℕ, (Erdos764.tripleRep A n : ℂ) * z ^ n := by
  have hs1 := summable_norm_genF A hz
  have hsq : genF A z * genF A z =
      ∑' n : ℕ, (((Set.indicatorOne A : ℕ → ℕ) ∗ (Set.indicatorOne A : ℕ → ℕ)) n : ℂ) * z ^ n := by
    unfold genF
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs1 hs1]
    congr 1; ext n
    unfold AdditiveCombinatorics.sumConv
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_sum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [← hp_sum, pow_add]; ring
  have hs2 : Summable (fun n : ℕ =>
      ‖(((Set.indicatorOne A : ℕ → ℕ) ∗ (Set.indicatorOne A : ℕ → ℕ)) n : ℂ) * z ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_succ_pow_mul_geometric 1 (norm_nonneg z) hz)
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hle : (((Set.indicatorOne A : ℕ → ℕ) ∗ (Set.indicatorOne A : ℕ → ℕ)) n : ℝ) ≤
        ((n : ℝ) + 1) ^ (1 : ℕ) := by
      rw [pow_one]; exact_mod_cast sumConv_two_le A n
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  calc genF A z ^ 3 = (genF A z * genF A z) * genF A z := by ring
    _ = (∑' n : ℕ, (((Set.indicatorOne A : ℕ → ℕ) ∗ (Set.indicatorOne A : ℕ → ℕ)) n : ℂ) * z ^ n) *
          (∑' n : ℕ, ((Set.indicatorOne A n : ℕ) : ℂ) * z ^ n) := by rw [hsq]; rfl
    _ = ∑' n : ℕ, (Erdos764.tripleRep A n : ℂ) * z ^ n := by
        rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs2 hs1]
        congr 1; ext n
        unfold Erdos764.tripleRep AdditiveCombinatorics.sumConv
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp_sum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [← hp_sum, pow_add]; ring

/-- **Fundamental Generating Function Identity**: for any `A : Set ℕ`, `c : ℝ`, and `‖z‖ < 1`,
`genF A z ^ 3 = (c : ℂ) * z / (1 - z) + (1 - z) * genD A c z`. -/
theorem genF_cube_eq (A : Set ℕ) (c : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    genF A z ^ 3 = (c : ℂ) * z / (1 - z) + (1 - z) * genD A c z := by
  have h1z_ne : 1 - z ≠ 0 := by
    intro h; have : z = 1 := (sub_eq_zero.mp h).symm; subst this; norm_num at hz
  have hs_rep : Summable (fun n : ℕ => ‖(Erdos764.tripleRep A n : ℂ) * z ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_succ_pow_mul_geometric 3 (norm_nonneg z) hz)
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast tripleRep_le_cube A n) (by positivity)
  have hs_geo : Summable (fun n : ℕ => ‖z ^ n‖) := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz
  have hprod : genF A z ^ 3 * (1 - z)⁻¹ = ∑' n : ℕ, (cumTripleRep A n : ℂ) * z ^ n := by
    rw [genF_cube_eq_tsum_tripleRep A hz, ← tsum_geometric_of_norm_lt_one hz,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs_rep hs_geo]
    congr 1; ext n
    have hcoeff : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          ((Erdos764.tripleRep A p.1 : ℂ) * z ^ p.1) * z ^ p.2 =
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (Erdos764.tripleRep A p.1 : ℂ)) * z ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_sum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [mul_assoc, ← pow_add, hp_sum]
    rw [hcoeff]
    congr 1
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m _ => (Erdos764.tripleRep A m : ℂ))]
    unfold cumTripleRep
    push_cast
    rfl
  have hs_lin : Summable (fun n : ℕ => (c : ℂ) * ((n : ℂ) * z ^ n)) :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 hz |>.congr fun n => by simp).mul_left (c : ℂ)
  have hcum_split : (∑' n : ℕ, (cumTripleRep A n : ℂ) * z ^ n) =
      genD A c z + (c : ℂ) * (z / (1 - z) ^ 2) := by
    have hterm : (fun n : ℕ => (cumTripleRep A n : ℂ) * z ^ n) =
        fun n : ℕ => (tripleError A c n : ℂ) * z ^ n + (c : ℂ) * ((n : ℂ) * z ^ n) := by
      ext n; unfold tripleError; push_cast; ring
    rw [hterm, (summable_genD A c hz).tsum_add hs_lin, tsum_mul_left,
      tsum_coe_mul_geometric_of_norm_lt_one hz]
    rfl
  rw [hcum_split] at hprod
  calc genF A z ^ 3 = (genF A z ^ 3 * (1 - z)⁻¹) * (1 - z) := by field_simp [h1z_ne]
    _ = (genD A c z + (c : ℂ) * (z / (1 - z) ^ 2)) * (1 - z) := by rw [hprod]
    _ = (c : ℂ) * z / (1 - z) + (1 - z) * genD A c z := by field_simp [h1z_ne]; ring

end JSP000626
