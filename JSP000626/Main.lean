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

public import JSP000626.RadialEstimate

/-!
# Vaughan's Theorem on 3-Fold Additive Convolutions (`JSP-000626` / Erdős Problem #764)

Combines the weighted mean-square lower bound `exists_weightedEnergy_lower`
(`c_low * N ^ (17 / 9) ≤ W(N)`) with an elementary discrete AM–GM upper bound
(`|P(n)| = O(n ^ (1 / 4)) → W(N) = O(N ^ (3 / 2))`) to establish:
* `JSP000626.erdos_764_quarter_power`: `∑_{n ≤ N} 1_A ∗ 1_A ∗ 1_A(n) = c N + O(N ^ (1 / 4))`
  is impossible for every `A ⊆ ℕ` and every `c > 0`.
* `Erdos764.erdos_764.variants.vaughan`: Vaughan's `[Va72]` theorem that
  `∑_{n ≤ N} 1_A ∗ 1_A ∗ 1_A(n) = c N + o(N ^ (1 / 4) / √(log N))` is impossible.
* `Erdos764.erdos_764`: Erdős's original `O(1)` problem statement (`FormalConjectures` #764).
-/

@[expose] public section

namespace JSP000626

open Finset Filter Asymptotics Real
open scoped Topology

/-- **Quarter-Power Impossibility Theorem**: for any `A : Set ℕ` and `c > 0`,
`∑_{n ≤ N} 1_A ∗ 1_A ∗ 1_A(n) - c * N` cannot be `O(N ^ (1 / 4))`. -/
theorem erdos_764_quarter_power : ¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
    (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), Erdos764.tripleRep A n : ℝ) - c * N) =O[atTop]
      fun N ↦ (N : ℝ) ^ (1 / 4 : ℝ) := by
  rintro ⟨A, c, hc, hO⟩
  obtain ⟨C₁, hC₁_ev⟩ := hO.bound
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hC₁_ev
  let B₀ : ℝ := ∑ n ∈ Finset.range M₀, |tripleError A c n|
  have hB₀_nn : 0 ≤ B₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let C₀ : ℝ := max C₁ 0 + B₀ + 1
  have hC₀_pos : 0 < C₀ := by positivity
  have herr_all : ∀ n : ℕ, |tripleError A c n| ≤ C₀ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by
    intro n
    have h1_le : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
    by_cases hn : M₀ ≤ n
    · have h := hM₀ n hn
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at h
      have hexpr : (∑ m ∈ Finset.range (n + 1), Erdos764.tripleRep A m : ℝ) - c * (n : ℝ) =
          tripleError A c n := rfl
      rw [hexpr] at h
      have hmono : (n : ℝ) ^ (1 / 4 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) (by norm_num)
      have hC₁_le : C₁ ≤ max C₁ 0 := le_max_left C₁ 0
      calc |tripleError A c n|
          ≤ C₁ * (n : ℝ) ^ (1 / 4 : ℝ) := h
        _ ≤ max C₁ 0 * (n : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hC₁_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        _ ≤ max C₁ 0 * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hmono (le_max_right C₁ 0)
        _ ≤ C₀ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith) (by positivity)
    · have hmem : n ∈ Finset.range M₀ := Finset.mem_range.mpr (Nat.lt_of_not_ge hn)
      have hle_B₀ : |tripleError A c n| ≤ B₀ :=
        Finset.single_le_sum (f := fun m => |tripleError A c m|) (fun _ _ => abs_nonneg _) hmem
      calc |tripleError A c n| ≤ B₀ * 1 := by linarith
        _ ≤ B₀ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left h1_le hB₀_nn
        _ ≤ C₀ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith [le_max_right C₁ 0])
              (by positivity)
  have hW_upper : ∀ N : ℝ, 4 ≤ N →
      weightedEnergy A c N ≤ 6 * C₀ ^ (2 : ℕ) * N ^ (3 / 2 : ℝ) := by
    intro N hN
    have hN_pos : 0 < N := by linarith
    set r : ℝ := Real.exp (-1 / N)
    have hr0 : 0 ≤ r := Real.exp_nonneg _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hN_pos)
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
    have h1r_ge : 1 / (2 * N) ≤ 1 - r := by
      have hup := Real.add_one_le_exp (1 / N)
      have hprod : r * Real.exp (1 / N) = 1 := by
        dsimp [r]; rw [← Real.exp_add, show -1 / N + 1 / N = 0 by ring, Real.exp_zero]
      have hmul : r * (1 + 1 / N) ≤ 1 := by
        calc r * (1 + 1 / N) ≤ r * Real.exp (1 / N) :=
              mul_le_mul_of_nonneg_left (by linarith) hr0
          _ = 1 := hprod
      rw [div_le_iff₀ (by positivity : 0 < 2 * N)]
      have hmulN := mul_le_mul_of_nonneg_right hmul hN_pos.le
      have hcancel : (1 / N) * N = 1 := div_mul_cancel₀ 1 hN_pos.ne'
      nlinarith
    have hinv_le : (1 - r)⁻¹ ≤ 2 * N := by
      rw [inv_le_comm₀ h1r_pos (by positivity)]
      simpa [one_div, mul_inv_rev] using h1r_ge
    have hterm_le : ∀ n : ℕ, (tripleError A c n) ^ (2 : ℕ) * Real.exp (-(n : ℝ) / N) ≤
        C₀ ^ (2 : ℕ) * N ^ (1 / 2 : ℝ) * r ^ n +
          C₀ ^ (2 : ℕ) * N ^ (-1 / 2 : ℝ) * (((n : ℝ) + 1) * r ^ n) := by
      intro n
      have hsq : (tripleError A c n) ^ (2 : ℕ) ≤
          C₀ ^ (2 : ℕ) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (herr_all n) 2
        rw [sq_abs, mul_pow, ← Real.rpow_natCast (((n : ℝ) + 1) ^ _),
          ← Real.rpow_mul (by positivity)] at h
        norm_num at h
        exact h
      have hamgm : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ≤
          N ^ (1 / 2 : ℝ) + ((n : ℝ) + 1) * N ^ (-1 / 2 : ℝ) := by
        set y : ℝ := ((n : ℝ) + 1) ^ (1 / 2 : ℝ)
        set s : ℝ := N ^ (1 / 2 : ℝ)
        have hs_pos : 0 < s := Real.rpow_pos_of_pos hN_pos _
        have hy_sq : y ^ (2 : ℕ) = (n : ℝ) + 1 := by
          dsimp [y]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        have hs_inv : N ^ (-1 / 2 : ℝ) = s⁻¹ := by
          dsimp [s]
          rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hN_pos.le]
        rw [hs_inv, ← hy_sq]
        have hdiff : 0 ≤ (y - s) ^ (2 : ℕ) := sq_nonneg _
        have h2sy : y * s ≤ s ^ (2 : ℕ) + y ^ (2 : ℕ) := by
          nlinarith [mul_pos (by positivity : 0 < y) hs_pos]
        have hdiv := (le_div_iff₀ hs_pos).mpr h2sy
        calc y ≤ (s ^ (2 : ℕ) + y ^ (2 : ℕ)) / s := hdiv
          _ = s + y ^ (2 : ℕ) * s⁻¹ := by field_simp [hs_pos.ne']
      have hexp : Real.exp (-(n : ℝ) / N) = r ^ n := by
        dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp]
      calc (tripleError A c n) ^ (2 : ℕ) * r ^ n
          ≤ (C₀ ^ (2 : ℕ) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) * r ^ n :=
            mul_le_mul_of_nonneg_right hsq (pow_nonneg hr0 n)
        _ ≤ (C₀ ^ (2 : ℕ) * (N ^ (1 / 2 : ℝ) + ((n : ℝ) + 1) * N ^ (-1 / 2 : ℝ))) * r ^ n :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hamgm (sq_nonneg C₀)) (pow_nonneg hr0 n)
        _ = C₀ ^ (2 : ℕ) * N ^ (1 / 2 : ℝ) * r ^ n +
              C₀ ^ (2 : ℕ) * N ^ (-1 / 2 : ℝ) * (((n : ℝ) + 1) * r ^ n) := by ring
    have hs_geo : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
    have hs_lin1 : Summable (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) := by
      simpa [pow_one] using summable_succ_pow_mul_geometric 1 hr0 hr1
    have hs_maj : Summable (fun n : ℕ =>
        C₀ ^ (2 : ℕ) * N ^ (1 / 2 : ℝ) * r ^ n +
          C₀ ^ (2 : ℕ) * N ^ (-1 / 2 : ℝ) * (((n : ℝ) + 1) * r ^ n)) :=
      (hs_geo.mul_left _).add (hs_lin1.mul_left _)
    have htsum_le := (summable_weightedEnergy A c hN_pos).tsum_le_tsum hterm_le hs_maj
    rw [(hs_geo.mul_left _).tsum_add (hs_lin1.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one hr0 hr1] at htsum_le
    have htsum_lin1 : (∑' n : ℕ, ((n : ℝ) + 1) * r ^ n) = ((1 - r)⁻¹) ^ (2 : ℕ) := by
      have hs_n : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
        have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
        simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm
      have hsplit : (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) =
          fun n : ℕ => (n : ℝ) * r ^ n + r ^ n := by ext n; ring
      have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
      rw [hsplit, hs_n.tsum_add hs_geo, tsum_coe_mul_geometric_of_norm_lt_one hr_norm,
        tsum_geometric_of_lt_one hr0 hr1]
      field_simp [h1r_pos.ne']
      ring
    rw [htsum_lin1] at htsum_le
    have ht1 : N ^ (1 / 2 : ℝ) * (2 * N) = 2 * N ^ (3 / 2 : ℝ) := by
      calc N ^ (1 / 2 : ℝ) * (2 * N) = 2 * (N ^ (1 / 2 : ℝ) * N ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = 2 * N ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    have ht2 : N ^ (-1 / 2 : ℝ) * ((2 * N) ^ (2 : ℕ)) = 4 * N ^ (3 / 2 : ℝ) := by
      calc N ^ (-1 / 2 : ℝ) * ((2 * N) ^ (2 : ℕ))
          = 4 * (N ^ (-1 / 2 : ℝ) * N ^ (2 : ℝ)) := by
            rw [Real.rpow_ofNat]; ring
        _ = 4 * N ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    have hinv_sq : ((1 - r)⁻¹) ^ (2 : ℕ) ≤ (2 * N) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hinv_le 2
    have h1 : C₀ ^ (2 : ℕ) * N ^ (1 / 2 : ℝ) * (1 - r)⁻¹ ≤
        C₀ ^ (2 : ℕ) * (2 * N ^ (3 / 2 : ℝ)) := by
      rw [← ht1]
      calc C₀ ^ (2 : ℕ) * N ^ (1 / 2 : ℝ) * (1 - r)⁻¹
          ≤ C₀ ^ (2 : ℕ) * N ^ (1 / 2 : ℝ) * (2 * N) :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = C₀ ^ (2 : ℕ) * (N ^ (1 / 2 : ℝ) * (2 * N)) := by ring
    have h2 : C₀ ^ (2 : ℕ) * N ^ (-1 / 2 : ℝ) * ((1 - r)⁻¹) ^ (2 : ℕ) ≤
        C₀ ^ (2 : ℕ) * (4 * N ^ (3 / 2 : ℝ)) := by
      rw [← ht2, mul_assoc (C₀ ^ (2 : ℕ))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hinv_sq (Real.rpow_nonneg hN_pos.le _)) (sq_nonneg C₀)
    unfold weightedEnergy
    linarith
  obtain ⟨c_low, hc_low, N₀, hN₀_ge, hW_lower⟩ := exists_weightedEnergy_lower A hc
  let K : ℝ := 6 * C₀ ^ (2 : ℕ) / c_low + 1
  have hK_pos : 0 < K := by positivity
  let N_test : ℝ := max N₀ (K ^ (18 / 7 : ℝ))
  have hN_ge_N0 : N₀ ≤ N_test := le_max_left _ _
  have hN_ge_4 : 4 ≤ N_test := hN₀_ge.trans hN_ge_N0
  have hN_pos : 0 < N_test := by linarith
  have hlow := hW_lower N_test hN_ge_N0
  have hup := hW_upper N_test hN_ge_4
  have hcomb : c_low * N_test ^ (17 / 9 : ℝ) ≤ 6 * C₀ ^ (2 : ℕ) * N_test ^ (3 / 2 : ℝ) :=
    hlow.trans hup
  have hmul := mul_le_mul_of_nonneg_right hcomb (by positivity : 0 ≤ N_test ^ (-3 / 2 : ℝ))
  have hlhs_exp : c_low * N_test ^ (17 / 9 : ℝ) * N_test ^ (-3 / 2 : ℝ) =
      c_low * N_test ^ (7 / 18 : ℝ) := by
    calc c_low * N_test ^ (17 / 9 : ℝ) * N_test ^ (-3 / 2 : ℝ)
        = c_low * (N_test ^ (17 / 9 : ℝ) * N_test ^ (-3 / 2 : ℝ)) := by ring
      _ = c_low * N_test ^ (7 / 18 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
  have hrhs_exp : 6 * C₀ ^ (2 : ℕ) * N_test ^ (3 / 2 : ℝ) * N_test ^ (-3 / 2 : ℝ) =
      6 * C₀ ^ (2 : ℕ) := by
    calc 6 * C₀ ^ (2 : ℕ) * N_test ^ (3 / 2 : ℝ) * N_test ^ (-3 / 2 : ℝ)
        = 6 * C₀ ^ (2 : ℕ) * (N_test ^ (3 / 2 : ℝ) * N_test ^ (-3 / 2 : ℝ)) := by ring
      _ = 6 * C₀ ^ (2 : ℕ) := by rw [← Real.rpow_add hN_pos]; norm_num
  rw [hlhs_exp, hrhs_exp] at hmul
  have hN_ge_K : K ≤ N_test ^ (7 / 18 : ℝ) := by
    have hle : K ^ (18 / 7 : ℝ) ≤ N_test := le_max_right _ _
    have hp := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 7 / 18)
    rw [← Real.rpow_mul hK_pos.le] at hp
    norm_num at hp
    exact hp
  have hgt : 6 * C₀ ^ (2 : ℕ) < c_low * N_test ^ (7 / 18 : ℝ) := by
    have h1 : c_low * K ≤ c_low * N_test ^ (7 / 18 : ℝ) :=
      mul_le_mul_of_nonneg_left hN_ge_K hc_low.le
    have h2 : c_low * K = 6 * C₀ ^ (2 : ℕ) + c_low := by
      dsimp [K]; field_simp [hc_low.ne']
    linarith
  linarith

end JSP000626

section Erdos764Theorems

open Filter Asymptotics AdditiveCombinatorics Set

namespace Erdos764

/-- **Vaughan's Theorem `[Va72]` (`FormalConjectures/ErdosProblems/764.lean`)**:
`∑_{n ≤ N} 1_A ∗ 1_A ∗ 1_A(n) = c N + o(N ^ (1 / 4) / √(log N))` is impossible for every
`A : Set ℕ` and `c > 0`. -/
theorem erdos_764.variants.vaughan : ¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
    (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), tripleRep A n : ℝ) - c * N) =o[atTop]
      fun N ↦ (N : ℝ) ^ (1 / 4 : ℝ) / √(Real.log N) := by
  rintro ⟨A, c, hc, ho⟩
  apply JSP000626.erdos_764_quarter_power
  refine ⟨A, c, hc, ho.isBigO.trans ?_⟩
  refine Asymptotics.IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨3, fun N hN => ?_⟩)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hN_r : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hexp1 : Real.exp 1 ≤ (N : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hexp1
    rwa [Real.log_exp] at h
  have hsqrt1 : 1 ≤ √(Real.log (N : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hlog1
  have hrpow_nn : 0 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
  rw [abs_of_nonneg (div_nonneg hrpow_nn (Real.sqrt_nonneg _)), abs_of_nonneg hrpow_nn]
  exact div_le_self hrpow_nn hsqrt1

/-- **Erdős Problem #764 (`FormalConjectures/ErdosProblems/764.lean`)**:
`∑_{n ≤ N} 1_A ∗ 1_A ∗ 1_A(n) = c N + O(1)` is impossible for every `A : Set ℕ` and `c > 0`. -/
theorem erdos_764 : ¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
    (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), tripleRep A n : ℝ) - c * N) =O[atTop]
      fun _ ↦ (1 : ℝ) := by
  rintro ⟨A, c, hc, hO⟩
  apply JSP000626.erdos_764_quarter_power
  refine ⟨A, c, hc, hO.trans ?_⟩
  refine Asymptotics.IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_one,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
  exact Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)

end Erdos764

end Erdos764Theorems
