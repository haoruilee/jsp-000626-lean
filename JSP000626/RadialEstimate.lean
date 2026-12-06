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

public import JSP000626.Defs
public import JSP000626.FourierKernel

/-!
# Radial Derivative Identity and Weighted Mean-Square Lower Bound (`JSP-000626`)

Establishes the quantitative weighted mean-square lower bound
`c_low * N ^ (17 / 9 : ℝ) ≤ weightedEnergy A c N` for every subset `A : Set ℕ` and `c > 0`,
following the radial-derivative + Fejér-tent method for 3-fold sums:
1. Unit-disc parameterization `zParam N u t = exp (-u / N + I * t)` and two-sided chord bounds
   `d / 4 ≤ ‖1 - zParam N u t‖ ≤ 2 * d` for `N ≥ 4`, `1 ≤ u ≤ 2`, `|t| ≤ π`.
2. Termwise radial differentiation of `genF` and `genD` on `u ∈ (1/2, ∞)` via
   `hasDerivAt_tsum_of_isPreconnected`, avoiding any complex cube-root branch cuts.
3. Mean-square upper bound `∫_{-T}^T ‖deltaF A N t‖^2 dt ≤ C_up * (N^(-1/3) + T^(10/3) * W(N))`
   via Parseval (`integral_norm_sq_tsum_expPhase`) and Fubini (`intervalIntegral_intervalIntegral_swap`).
4. Real-axis comparison at `z = exp(-j / N)` (`j = 2, 3, 4`) combined with `fejer_lower_bound_tsum`
   at `T = B * N^(-2/3)` to deduce `W(N) ≫_c N^(17/9)`.
-/

@[expose] public section

namespace JSP000626

open Finset Filter MeasureTheory Real
open scoped Topology

/-! ### Core Definitions (CamelCase for Mathlib Linter Compliance) -/

/-- Complex radius-phase point `z_u(t) = exp (-u / N + i t)`. -/
noncomputable def zParam (N u t : ℝ) : ℂ :=
  Complex.exp (((-u / N : ℝ) : ℂ) + Complex.I * (t : ℂ))

/-- Singularity distance proxy `d(N, t) = N⁻¹ + |t|`. -/
noncomputable def distParam (N t : ℝ) : ℝ :=
  N⁻¹ + |t|

/-- Exponentially weighted discrepancy energy `W(N) = ∑' n, P(n)^2 * exp(-n / N)`. -/
noncomputable def weightedEnergy (A : Set ℕ) (c N : ℝ) : ℝ :=
  ∑' n : ℕ, (tripleError A c n) ^ (2 : ℕ) * Real.exp (-(n : ℝ) / N)

/-- Radial difference `Δ(t) = F(z_1(t)) - F(z_2(t))`. -/
noncomputable def deltaF (A : Set ℕ) (N t : ℝ) : ℂ :=
  genF A (zParam N 1 t) - genF A (zParam N 2 t)

/-- Radial `u`-derivative series `∂_u F(z_u(t))`. -/
noncomputable def genFDeriv (A : Set ℕ) (N u t : ℝ) : ℂ :=
  ∑' n : ℕ, (((Set.indicatorOne A n : ℕ) : ℂ) * (-(n : ℂ) / (N : ℂ))) * (zParam N u t) ^ n

/-- Radial `u`-derivative series `∂_u D(z_u(t))`. -/
noncomputable def genDDeriv (A : Set ℕ) (c N u t : ℝ) : ℂ :=
  ∑' n : ℕ, ((tripleError A c n : ℂ) * (-(n : ℂ) / (N : ℂ))) * (zParam N u t) ^ n

/-- Radial modulus functional `M(t) = ‖D(z_1(t))‖ + ∫_1^2 ‖∂_u D(z_u(t))‖ du`. -/
noncomputable def modD (A : Set ℕ) (c N t : ℝ) : ℝ :=
  ‖genD A c (zParam N 1 t)‖ + ∫ u in (1 : ℝ)..2, ‖genDDeriv A c N u t‖

/-- Real-axis generating function `F(r) = ∑' n, 1_A(n) * r^n` for `0 ≤ r < 1`. -/
noncomputable def realGenF (A : Set ℕ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, ((Set.indicatorOne A n : ℕ) : ℝ) * r ^ n

/-! ### Generic Parametric Continuity Helper for Compact Rectangles -/

private lemma continuousOn_intervalIntegral_snd {G : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hcd : c ≤ d)
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContinuousOn (fun x : ℝ => ∫ y in c..d, G x y) (Set.Icc a b) := by
  have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc c d) := isCompact_Icc.prod isCompact_Icc
  have hunif := hcomp.uniformContinuousOn_of_continuous hG
  rw [Metric.uniformContinuousOn_iff] at hunif
  rw [Metric.continuousOn_iff]
  intro x₁ hx₁ ε hε
  let L : ℝ := (d - c) + 1
  have hL_pos : 0 < L := by dsimp [L]; linarith
  obtain ⟨δ, hδ, hdist⟩ := hunif (ε / (2 * L)) (by positivity)
  refine ⟨δ, hδ, fun x₂ hx₂ hx_lt => ?_⟩
  have hint : ∀ x ∈ Set.Icc a b, IntervalIntegrable (fun y => G x y) volume c d := by
    intro x hx
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hcd]
    exact hG.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hint x₂ hx₂) (hint x₁ hx₁)]
  have hpt : ∀ y ∈ Set.uIoc c d, ‖G x₂ y - G x₁ y‖ ≤ ε / (2 * L) := by
    intro y hy
    rw [Set.uIoc_of_le hcd] at hy
    have hp₂ : (x₂, y) ∈ Set.Icc a b ×ˢ Set.Icc c d := ⟨hx₂, hy.1.le, hy.2⟩
    have hp₁ : (x₁, y) ∈ Set.Icc a b ×ˢ Set.Icc c d := ⟨hx₁, hy.1.le, hy.2⟩
    have hd_pair : dist (x₂, y) (x₁, y) < δ := by
      simpa [Prod.dist_eq, dist_self] using hx_lt
    have := hdist (x₂, y) hp₂ (x₁, y) hp₁ hd_pair
    rw [Real.dist_eq] at this
    rw [Real.norm_eq_abs]
    exact this.le
  calc |∫ y in c..d, (G x₂ y - G x₁ y)|
      = ‖∫ y in c..d, (G x₂ y - G x₁ y)‖ := (Real.norm_eq_abs _).symm
    _ ≤ (ε / (2 * L)) * |d - c| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    _ = (ε / (2 * L)) * (d - c) := by rw [abs_of_nonneg (sub_nonneg.mpr hcd)]
    _ ≤ (ε / (2 * L)) * L := mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) (by positivity)
    _ = ε / 2 := by field_simp [hL_pos.ne']
    _ < ε := half_lt_self hε

/-! ### Elementary Real Exponential, Power, and Chord Inequalities -/

/-- `(1 + x ^ 2) * exp (-x) ≤ 4` for all `0 ≤ x`. -/
lemma one_add_sq_mul_exp_neg_le {x : ℝ} (hx : 0 ≤ x) :
    (1 + x ^ (2 : ℕ)) * Real.exp (-x) ≤ 4 := by
  have h1 : 1 + x / 2 ≤ Real.exp (x / 2) := by
    linarith [Real.add_one_le_exp (x / 2)]
  have hsq : (1 + x / 2) ^ (2 : ℕ) ≤ Real.exp x := by
    calc (1 + x / 2) ^ (2 : ℕ)
        ≤ (Real.exp (x / 2)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp ((2 : ℕ) * (x / 2)) := (Real.exp_nat_mul (x / 2) 2).symm
      _ = Real.exp x := by congr 1; push_cast; ring
  have hquad : 1 + x ^ (2 : ℕ) ≤ 4 * (1 + x / 2) ^ (2 : ℕ) := by nlinarith
  calc (1 + x ^ (2 : ℕ)) * Real.exp (-x)
      ≤ (4 * Real.exp x) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (hquad.trans (mul_le_mul_of_nonneg_left hsq (by positivity)))
          (Real.exp_nonneg _)
    _ = 4 * (Real.exp x * Real.exp (-x)) := by ring
    _ = 4 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- For `0 < x < 1`, `1 / x - 1 ≤ exp (-x) / (1 - exp (-x)) ≤ 1 / x`. -/
lemma exp_neg_div_one_sub_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 / x - 1 ≤ Real.exp (-x) / (1 - Real.exp (-x)) ∧
      Real.exp (-x) / (1 - Real.exp (-x)) ≤ 1 / x := by
  have hexp_lt1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1sub_pos : 0 < 1 - Real.exp (-x) := sub_pos.mpr hexp_lt1
  have hlow_exp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h1sub_le_x : 1 - Real.exp (-x) ≤ x := by linarith
  have hpos_exp : 0 < Real.exp (-x) := Real.exp_pos _
  constructor
  · rw [div_sub_one hx0.ne', div_le_div_iff₀ hx0 h1sub_pos]
    have hmul : (1 - x) * (1 - Real.exp (-x)) ≤ (1 - x) * x :=
      mul_le_mul_of_nonneg_left h1sub_le_x (by linarith)
    nlinarith
  · rw [div_le_div_iff₀ h1sub_pos hx0]
    have hup_exp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hprod : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hmul := mul_le_mul_of_nonneg_left hup_exp hpos_exp.le
    nlinarith

lemma zParam_eq_mul (N u t : ℝ) :
    zParam N u t = ((Real.exp (-u / N) : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) := by
  unfold zParam
  rw [Complex.exp_add, Complex.ofReal_exp]

lemma zParam_pow (N u t : ℝ) (n : ℕ) :
    (zParam N u t) ^ n = ((Real.exp (-u * (n : ℝ) / N) : ℝ) : ℂ) * expPhase n t := by
  rw [zParam_eq_mul, mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul,
    ← Complex.exp_nat_mul]
  unfold expPhase
  congr 2
  · congr 1; ring
  · ring

lemma norm_zParam (N u t : ℝ) : ‖zParam N u t‖ = Real.exp (-u / N) := by
  rw [zParam_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hI : Complex.I * (t : ℂ) = (t : ℂ) * Complex.I := mul_comm _ _
  rw [hI, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma norm_zParam_lt_one {N u : ℝ} (hN : 0 < N) (hu : 0 < u) (t : ℝ) :
    ‖zParam N u t‖ < 1 := by
  rw [norm_zParam, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hu) hN

/-- Two-sided chord and modulus bounds for `zParam N u t` when `4 ≤ N`, `1 ≤ u ≤ 2`, `|t| ≤ π`. -/
lemma zParam_chord_bounds {N u t : ℝ} (hN : 4 ≤ N) (hu1 : 1 ≤ u) (hu2 : u ≤ 2)
    (ht : |t| ≤ Real.pi) :
    1 / 2 ≤ ‖zParam N u t‖ ∧ ‖zParam N u t‖ < 1 ∧
      distParam N t / 4 ≤ ‖1 - zParam N u t‖ ∧ ‖1 - zParam N u t‖ ≤ 2 * distParam N t := by
  have hN_pos : 0 < N := by linarith
  have hu_pos : 0 < u := by linarith
  set r : ℝ := Real.exp (-u / N)
  have hr_eq : ‖zParam N u t‖ = r := norm_zParam N u t
  have hx_pos : 0 < u / N := div_pos hu_pos hN_pos
  have hx_le_half : u / N ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hr_ge : 1 / 2 ≤ r := by
    dsimp [r]
    rw [neg_div]
    linarith [Real.add_one_le_exp (-(u / N))]
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div]; linarith)
  have h1r_le : 1 - r ≤ 2 / N := by
    have huN : u / N ≤ 2 / N := div_le_div_of_nonneg_right hu2 hN_pos.le
    have hexp_ge : 1 - u / N ≤ r := by
      dsimp [r]; rw [neg_div]; linarith [Real.add_one_le_exp (-(u / N))]
    linarith
  have h1r_ge : 1 / (2 * N) ≤ 1 - r := by
    have hup := Real.add_one_le_exp (u / N)
    have hprod : r * Real.exp (u / N) = 1 := by
      dsimp [r]
      rw [← Real.exp_add, show -u / N + u / N = 0 by ring, Real.exp_zero]
    have hmul : r * (1 + u / N) ≤ 1 := by
      calc r * (1 + u / N) ≤ r * Real.exp (u / N) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
        _ = 1 := hprod
    rw [div_le_iff₀ (by positivity : 0 < 2 * N)]
    have hmulN := mul_le_mul_of_nonneg_right hmul hN_pos.le
    have hcancel : (u / N) * N = u := div_mul_cancel₀ u hN_pos.ne'
    nlinarith
  have hnorm_sq : ‖1 - zParam N u t‖ ^ (2 : ℕ) = (1 - r) ^ (2 : ℕ) + 2 * r * (1 - Real.cos t) := by
    rw [← Complex.normSq_eq_norm_sq, zParam_eq_mul]
    have hI : Complex.I * (t : ℂ) = (t : ℂ) * Complex.I := mul_comm _ _
    rw [hI, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    have hsc := Real.sin_sq_add_cos_sq t
    nlinarith
  refine ⟨by rwa [hr_eq], norm_zParam_lt_one hN_pos hu_pos t, ?_, ?_⟩
  · have hcos := Real.cos_le_one_sub_mul_cos_sq ht
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_sq : Real.pi ^ (2 : ℕ) ≤ 10 := by nlinarith
    have h1cos : t ^ (2 : ℕ) / 5 ≤ 1 - Real.cos t := by
      have hdiv : 2 / 10 * t ^ (2 : ℕ) ≤ 2 / Real.pi ^ (2 : ℕ) * t ^ (2 : ℕ) := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      linarith
    have hsq_low : (distParam N t / 4) ^ (2 : ℕ) ≤ ‖1 - zParam N u t‖ ^ (2 : ℕ) := by
      rw [hnorm_sq]
      unfold distParam
      have h1r_sq : (1 / (2 * N)) ^ (2 : ℕ) ≤ (1 - r) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by positivity) h1r_ge 2
      have hrt : t ^ (2 : ℕ) / 5 ≤ 2 * r * (1 - Real.cos t) := by
        have h1cos_nn : 0 ≤ 1 - Real.cos t := sub_nonneg.mpr (Real.cos_le_one t)
        nlinarith
      have hNinv : (1 / (2 * N)) ^ (2 : ℕ) = (N⁻¹) ^ (2 : ℕ) / 4 := by field_simp; ring
      have habs_sq : |t| ^ (2 : ℕ) = t ^ (2 : ℕ) := sq_abs t
      nlinarith [sq_nonneg (N⁻¹ - |t|)]
    exact (pow_le_pow_iff_left₀ (by unfold distParam; positivity) (norm_nonneg _)
      (by decide : 2 ≠ 0)).mp hsq_low
  · have hsin_sq : 1 - Real.cos t ≤ t ^ (2 : ℕ) / 2 := by
      have hdouble : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ (2 : ℕ) := by
        have h := Real.cos_two_mul (t / 2)
        rw [show 2 * (t / 2) = t by ring] at h
        linarith [Real.sin_sq_add_cos_sq (t / 2)]
      have habs : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
      have hsq_sin : Real.sin (t / 2) ^ (2 : ℕ) ≤ (t / 2) ^ (2 : ℕ) := by
        rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      linarith
    have hsq_up : ‖1 - zParam N u t‖ ^ (2 : ℕ) ≤ (2 * distParam N t) ^ (2 : ℕ) := by
      rw [hnorm_sq]
      unfold distParam
      have h1r_nn : 0 ≤ 1 - r := by linarith
      have h1r_sq : (1 - r) ^ (2 : ℕ) ≤ (2 / N) ^ (2 : ℕ) :=
        pow_le_pow_left₀ h1r_nn h1r_le 2
      have h1cos_nn : 0 ≤ 1 - Real.cos t := sub_nonneg.mpr (Real.cos_le_one t)
      have hr_pos : 0 ≤ r := Real.exp_nonneg _
      have hrt : 2 * r * (1 - Real.cos t) ≤ t ^ (2 : ℕ) := by nlinarith
      have hNdiv : 2 / N = 2 * N⁻¹ := div_eq_mul_inv 2 N
      rw [hNdiv] at h1r_sq
      have habs_sq : |t| ^ (2 : ℕ) = t ^ (2 : ℕ) := sq_abs t
      nlinarith [abs_nonneg t, inv_nonneg.mpr hN_pos.le]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by unfold distParam; positivity)
      (by decide : 2 ≠ 0)).mp hsq_up

/-! ### Summability, Continuity, and Radial Differentiability of `genF` and `genD` -/

lemma summable_weightedEnergy (A : Set ℕ) (c : ℝ) {N : ℝ} (hN : 0 < N) :
    Summable (fun n : ℕ => (tripleError A c n) ^ (2 : ℕ) * Real.exp (-(n : ℝ) / N)) := by
  set r : ℝ := Real.exp (-1 / N)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hN)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    ((summable_succ_pow_mul_geometric 8 hr0 hr1).mul_left ((1 + |c|) ^ (2 : ℕ)))
  have herr := abs_tripleError_le A c n
  have hsq : (tripleError A c n) ^ (2 : ℕ) ≤
      (1 + |c|) ^ (2 : ℕ) * ((n : ℝ) + 1) ^ (8 : ℕ) := by
    calc (tripleError A c n) ^ (2 : ℕ)
        = |tripleError A c n| ^ (2 : ℕ) := (sq_abs _).symm
      _ ≤ ((1 + |c|) * ((n : ℝ) + 1) ^ (4 : ℕ)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (abs_nonneg _) herr 2
      _ = (1 + |c|) ^ (2 : ℕ) * ((n : ℝ) + 1) ^ (8 : ℕ) := by ring
  have hexp : Real.exp (-(n : ℝ) / N) = r ^ n := by
    dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp]
  calc (tripleError A c n) ^ (2 : ℕ) * r ^ n
      ≤ ((1 + |c|) ^ (2 : ℕ) * ((n : ℝ) + 1) ^ (8 : ℕ)) * r ^ n :=
        mul_le_mul_of_nonneg_right hsq (pow_nonneg hr0 n)
    _ = (1 + |c|) ^ (2 : ℕ) * (((n : ℝ) + 1) ^ (8 : ℕ) * r ^ n) := by ring

lemma weightedEnergy_nonneg (A : Set ℕ) (c N : ℝ) : 0 ≤ weightedEnergy A c N :=
  tsum_nonneg fun _ => by positivity

private lemma hasDerivAt_zParam_pow {N : ℝ} (_hN : 0 < N) (t : ℝ) (n : ℕ) (u : ℝ) :
    HasDerivAt (fun v : ℝ => (zParam N v t) ^ n)
      ((-(n : ℂ) / (N : ℂ)) * (zParam N u t) ^ n) u := by
  simp_rw [zParam_pow]
  have hlin : HasDerivAt (fun v : ℝ => -v * (n : ℝ) / N) (-(n : ℝ) / N) u :=
    ((((hasDerivAt_id' u).neg).mul_const (n : ℝ)).div_const N).congr_deriv (by ring)
  have hexp := hlin.exp
  have hc := hexp.ofReal_comp
  exact (hc.mul_const (expPhase n t)).congr_deriv (by push_cast; ring)

lemma hasDerivAt_zParam {N : ℝ} (hN : 0 < N) (t u : ℝ) :
    HasDerivAt (fun v : ℝ => zParam N v t) (-zParam N u t / (N : ℂ)) u := by
  have h := hasDerivAt_zParam_pow hN t 1 u
  simpa only [pow_one] using h.congr_deriv (by push_cast; ring)

/-- Radial differentiability of `v ↦ genF A (zParam N v t)` on `u > 1/2`. -/
lemma hasDerivAt_genF_zParam (A : Set ℕ) {N u : ℝ} (hN : 0 < N) (hu : 1 / 2 < u) (t : ℝ) :
    HasDerivAt (fun v : ℝ => genF A (zParam N v t)) (genFDeriv A N u t) u := by
  set r : ℝ := Real.exp (-1 / (2 * N))
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  let bound : ℕ → ℝ := fun n => (1 / N) * (((n : ℝ) + 1) ^ (1 : ℕ) * r ^ n)
  have hbound_sum : Summable bound :=
    (summable_succ_pow_mul_geometric 1 hr0 hr1).mul_left (1 / N)
  have hg : ∀ (n : ℕ) (v : ℝ), v ∈ Set.Ioi (1 / 2 : ℝ) →
      HasDerivAt (fun w => ((Set.indicatorOne A n : ℕ) : ℂ) * (zParam N w t) ^ n)
        ((((Set.indicatorOne A n : ℕ) : ℂ) * (-(n : ℂ) / (N : ℂ))) * (zParam N v t) ^ n) v := by
    intro n v _
    exact ((hasDerivAt_zParam_pow hN t n v).const_mul _).congr_deriv (by ring)
  have hg' : ∀ (n : ℕ) (v : ℝ), v ∈ Set.Ioi (1 / 2 : ℝ) →
      ‖(((Set.indicatorOne A n : ℕ) : ℂ) * (-(n : ℂ) / (N : ℂ))) * (zParam N v t) ^ n‖ ≤
        bound n := by
    intro n v hv
    rw [Set.mem_Ioi] at hv
    rw [norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_natCast, Complex.norm_natCast,
      Complex.norm_of_nonneg hN.le, norm_pow, norm_zParam]
    have hind : ((Set.indicatorOne A n : ℕ) : ℝ) ≤ 1 := by exact_mod_cast indicatorOne_nat_le_one A n
    have hexp_le : Real.exp (-v / N) ≤ r := by
      dsimp [r]
      apply Real.exp_le_exp.mpr
      rw [div_le_div_iff₀ hN (by positivity)]
      nlinarith
    calc ((Set.indicatorOne A n : ℕ) : ℝ) * ((n : ℝ) / N) * (Real.exp (-v / N)) ^ n
        ≤ 1 * (((n : ℝ) + 1) ^ (1 : ℕ) / N) * r ^ n := by
          refine mul_le_mul ?_ (pow_le_pow_left₀ (Real.exp_nonneg _) hexp_le n) (by positivity)
            (by positivity)
          refine mul_le_mul hind ?_ (by positivity) zero_le_one
          rw [pow_one]
          exact div_le_div_of_nonneg_right (by linarith) hN.le
      _ = bound n := by dsimp [bound]; ring
  have hy0 : (1 : ℝ) ∈ Set.Ioi (1 / 2 : ℝ) := by norm_num
  have hg0 : Summable (fun n : ℕ => ((Set.indicatorOne A n : ℕ) : ℂ) * (zParam N 1 t) ^ n) :=
    summable_genF A (norm_zParam_lt_one hN zero_lt_one t)
  exact hasDerivAt_tsum_of_isPreconnected hbound_sum isOpen_Ioi isPreconnected_Ioi
    hg hg' hy0 hg0 hu

/-- Radial differentiability of `v ↦ genD A c (zParam N v t)` on `u > 1/2`. -/
lemma hasDerivAt_genD_zParam (A : Set ℕ) (c : ℝ) {N u : ℝ} (hN : 0 < N) (hu : 1 / 2 < u)
    (t : ℝ) :
    HasDerivAt (fun v : ℝ => genD A c (zParam N v t)) (genDDeriv A c N u t) u := by
  set r : ℝ := Real.exp (-1 / (2 * N))
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  let bound : ℕ → ℝ := fun n => ((1 + |c|) / N) * (((n : ℝ) + 1) ^ (5 : ℕ) * r ^ n)
  have hbound_sum : Summable bound :=
    (summable_succ_pow_mul_geometric 5 hr0 hr1).mul_left ((1 + |c|) / N)
  have hg : ∀ (n : ℕ) (v : ℝ), v ∈ Set.Ioi (1 / 2 : ℝ) →
      HasDerivAt (fun w => (tripleError A c n : ℂ) * (zParam N w t) ^ n)
        (((tripleError A c n : ℂ) * (-(n : ℂ) / (N : ℂ))) * (zParam N v t) ^ n) v := by
    intro n v _
    exact ((hasDerivAt_zParam_pow hN t n v).const_mul _).congr_deriv (by ring)
  have hg' : ∀ (n : ℕ) (v : ℝ), v ∈ Set.Ioi (1 / 2 : ℝ) →
      ‖((tripleError A c n : ℂ) * (-(n : ℂ) / (N : ℂ))) * (zParam N v t) ^ n‖ ≤ bound n := by
    intro n v hv
    rw [Set.mem_Ioi] at hv
    rw [norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast, Complex.norm_of_nonneg hN.le, norm_pow, norm_zParam]
    have herr := abs_tripleError_le A c n
    have hexp_le : Real.exp (-v / N) ≤ r := by
      dsimp [r]
      apply Real.exp_le_exp.mpr
      rw [div_le_div_iff₀ hN (by positivity)]
      nlinarith
    have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    calc |tripleError A c n| * ((n : ℝ) / N) * (Real.exp (-v / N)) ^ n
        ≤ ((1 + |c|) * ((n : ℝ) + 1) ^ (4 : ℕ)) * (((n : ℝ) + 1) / N) * r ^ n := by
          refine mul_le_mul ?_ (pow_le_pow_left₀ (Real.exp_nonneg _) hexp_le n) (by positivity)
            (by positivity)
          exact mul_le_mul herr (div_le_div_of_nonneg_right hn_le hN.le) (by positivity)
            (by positivity)
      _ = bound n := by dsimp [bound]; ring
  have hy0 : (1 : ℝ) ∈ Set.Ioi (1 / 2 : ℝ) := by norm_num
  have hg0 : Summable (fun n : ℕ => (tripleError A c n : ℂ) * (zParam N 1 t) ^ n) :=
    summable_genD A c (norm_zParam_lt_one hN zero_lt_one t)
  exact hasDerivAt_tsum_of_isPreconnected hbound_sum isOpen_Ioi isPreconnected_Ioi
    hg hg' hy0 hg0 hu

/-- Joint continuity of `(u, t) ↦ genFDeriv A N u t` on `[1, 2] × ℝ`. -/
lemma continuousOn_genFDeriv (A : Set ℕ) {N : ℝ} (hN : 0 < N) :
    ContinuousOn (fun p : ℝ × ℝ => genFDeriv A N p.1 p.2)
      (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ) := by
  set r : ℝ := Real.exp (-1 / N)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hN)
  let bound : ℕ → ℝ := fun n => (1 / N) * (((n : ℝ) + 1) ^ (1 : ℕ) * r ^ n)
  refine continuousOn_tsum (fun n => ?_)
    ((summable_succ_pow_mul_geometric 1 hr0 hr1).mul_left (1 / N)) (fun n p hp => ?_)
  · apply Continuous.continuousOn
    unfold zParam
    fun_prop
  · have hp1 : 1 ≤ p.1 := hp.1.1
    rw [norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_natCast, Complex.norm_natCast,
      Complex.norm_of_nonneg hN.le, norm_pow, norm_zParam]
    have hind : ((Set.indicatorOne A n : ℕ) : ℝ) ≤ 1 := by exact_mod_cast indicatorOne_nat_le_one A n
    have hexp_le : Real.exp (-p.1 / N) ≤ r :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hN.le)
    calc ((Set.indicatorOne A n : ℕ) : ℝ) * ((n : ℝ) / N) * (Real.exp (-p.1 / N)) ^ n
        ≤ 1 * (((n : ℝ) + 1) ^ (1 : ℕ) / N) * r ^ n := by
          refine mul_le_mul ?_ (pow_le_pow_left₀ (Real.exp_nonneg _) hexp_le n) (by positivity)
            (by positivity)
          refine mul_le_mul hind ?_ (by positivity) zero_le_one
          rw [pow_one]
          exact div_le_div_of_nonneg_right (by linarith) hN.le
      _ = bound n := by dsimp [bound]; ring

/-- Joint continuity of `(u, t) ↦ genDDeriv A c N u t` on `[1, 2] × ℝ`. -/
lemma continuousOn_genDDeriv (A : Set ℕ) (c : ℝ) {N : ℝ} (hN : 0 < N) :
    ContinuousOn (fun p : ℝ × ℝ => genDDeriv A c N p.1 p.2)
      (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ) := by
  set r : ℝ := Real.exp (-1 / N)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hN)
  let bound : ℕ → ℝ := fun n => ((1 + |c|) / N) * (((n : ℝ) + 1) ^ (5 : ℕ) * r ^ n)
  refine continuousOn_tsum (fun n => ?_)
    ((summable_succ_pow_mul_geometric 5 hr0 hr1).mul_left ((1 + |c|) / N)) (fun n p hp => ?_)
  · apply Continuous.continuousOn
    unfold zParam
    fun_prop
  · have hp1 : 1 ≤ p.1 := hp.1.1
    rw [norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast, Complex.norm_of_nonneg hN.le, norm_pow, norm_zParam]
    have herr := abs_tripleError_le A c n
    have hexp_le : Real.exp (-p.1 / N) ≤ r :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hN.le)
    calc |tripleError A c n| * ((n : ℝ) / N) * (Real.exp (-p.1 / N)) ^ n
        ≤ ((1 + |c|) * ((n : ℝ) + 1) ^ (4 : ℕ)) * (((n : ℝ) + 1) / N) * r ^ n := by
          refine mul_le_mul ?_ (pow_le_pow_left₀ (Real.exp_nonneg _) hexp_le n) (by positivity)
            (by positivity)
          exact mul_le_mul herr (div_le_div_of_nonneg_right (by linarith) hN.le)
            (by positivity) (by positivity)
      _ = bound n := by dsimp [bound]; ring

/-- Continuity of `t ↦ genD A c (zParam N u t)` for fixed `u > 0`, `N > 0`. -/
lemma continuous_genD_zParam (A : Set ℕ) (c : ℝ) {N u : ℝ} (hN : 0 < N) (hu : 0 < u) :
    Continuous (fun t : ℝ => genD A c (zParam N u t)) := by
  set r : ℝ := Real.exp (-u / N)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hN)
  refine continuous_tsum (fun n => by unfold zParam; fun_prop)
    ((summable_succ_pow_mul_geometric 4 hr0 hr1).mul_left (1 + |c|)) (fun n t => ?_)
  rw [norm_mul, norm_pow, norm_zParam, Complex.norm_real, Real.norm_eq_abs]
  calc |tripleError A c n| * r ^ n
      ≤ ((1 + |c|) * ((n : ℝ) + 1) ^ (4 : ℕ)) * r ^ n :=
        mul_le_mul_of_nonneg_right (abs_tripleError_le A c n) (pow_nonneg hr0 n)
    _ = (1 + |c|) * (((n : ℝ) + 1) ^ (4 : ℕ) * r ^ n) := by ring

/-- Continuity of `t ↦ deltaF A N t` for `N > 0`. -/
lemma continuous_deltaF (A : Set ℕ) {N : ℝ} (hN : 0 < N) :
    Continuous (deltaF A N) := by
  have hc : ∀ u : ℝ, 0 < u → Continuous (fun t : ℝ => genF A (zParam N u t)) := by
    intro u hu
    set r : ℝ := Real.exp (-u / N)
    have hr0 : 0 ≤ r := Real.exp_nonneg _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hN)
    refine continuous_tsum (fun n => by unfold zParam; fun_prop)
      (summable_geometric_of_lt_one hr0 hr1) (fun n t => ?_)
    rw [norm_mul, norm_pow, norm_zParam, Complex.norm_natCast]
    have hind : ((Set.indicatorOne A n : ℕ) : ℝ) ≤ 1 := by exact_mod_cast indicatorOne_nat_le_one A n
    calc ((Set.indicatorOne A n : ℕ) : ℝ) * r ^ n ≤ 1 * r ^ n :=
          mul_le_mul_of_nonneg_right hind (pow_nonneg hr0 n)
      _ = r ^ n := one_mul _
  exact (hc 1 zero_lt_one).sub (hc 2 zero_lt_two)

/-- Continuity of `modD A c N` on any compact interval `[a, b]`. -/
lemma continuousOn_modD (A : Set ℕ) (c : ℝ) {N : ℝ} (hN : 0 < N) (a b : ℝ) :
    ContinuousOn (modD A c N) (Set.Icc a b) := by
  have h1 : ContinuousOn (fun t : ℝ => ‖genD A c (zParam N 1 t)‖) (Set.Icc a b) :=
    (continuous_norm.comp (continuous_genD_zParam A c hN zero_lt_one)).continuousOn
  have h2 : ContinuousOn (fun p : ℝ × ℝ => ‖genDDeriv A c N p.2 p.1‖)
      (Set.Icc a b ×ˢ Set.Icc (1 : ℝ) 2) := by
    have hnorm := continuous_norm.comp_continuousOn (continuousOn_genDDeriv A c hN)
    exact hnorm.comp (continuous_snd.prodMk continuous_fst).continuousOn
      fun p hp => ⟨hp.2, trivial⟩
  exact h1.add (continuousOn_intervalIntegral_snd (by norm_num : (1 : ℝ) ≤ 2) h2)

/-! ### Radial Derivative Algebraic Identity and Pointwise Bound on `deltaF` -/

/-- Exact radial derivative relation on `(1/2, ∞)`:
`3 * F(z_u)^2 * ∂_u F(z_u) = -c * z_u / (N * (1 - z_u)^2) + (z_u / N) * D(z_u) + (1 - z_u) * ∂_u D(z_u)`. -/
lemma genFDeriv_cube_eq (A : Set ℕ) (c : ℝ) {N u : ℝ} (hN : 0 < N) (hu : 1 / 2 < u) (t : ℝ) :
    3 * (genF A (zParam N u t)) ^ (2 : ℕ) * genFDeriv A N u t =
      -(c : ℂ) * zParam N u t / ((N : ℂ) * (1 - zParam N u t) ^ (2 : ℕ)) +
        (zParam N u t / (N : ℂ)) * genD A c (zParam N u t) +
        (1 - zParam N u t) * genDDeriv A c N u t := by
  have h1z_ne : ∀ v : ℝ, 1 / 2 < v → 1 - zParam N v t ≠ 0 := by
    intro v hv h0
    have hlt := norm_zParam_lt_one hN (by linarith) t
    have heq : zParam N v t = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hlhs : HasDerivAt (fun v : ℝ => (genF A (zParam N v t)) ^ (3 : ℕ))
      (3 * (genF A (zParam N u t)) ^ (2 : ℕ) * genFDeriv A N u t) u := by
    have hF := hasDerivAt_genF_zParam A hN hu t
    have hp := (hasDerivAt_pow 3 (genF A (zParam N u t))).comp u hF
    exact hp.congr_deriv (by push_cast; ring)
  have hz : HasDerivAt (fun v : ℝ => zParam N v t) (-zParam N u t / (N : ℂ)) u :=
    hasDerivAt_zParam hN t u
  have h1z : HasDerivAt (fun v : ℝ => 1 - zParam N v t) (zParam N u t / (N : ℂ)) u :=
    ((hasDerivAt_const u (1 : ℂ)).sub hz).congr_deriv (by ring)
  have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  have h1zu_ne : 1 - zParam N u t ≠ 0 := h1z_ne u hu
  have hquot : HasDerivAt (fun v : ℝ => (c : ℂ) * zParam N v t / (1 - zParam N v t))
      (-(c : ℂ) * zParam N u t / ((N : ℂ) * (1 - zParam N u t) ^ (2 : ℕ))) u := by
    have hnum := hz.const_mul (c : ℂ)
    have hdiv := hnum.div h1z h1zu_ne
    refine hdiv.congr_deriv ?_
    field_simp [hN_ne, h1zu_ne]
    ring
  have hprod : HasDerivAt (fun v : ℝ => (1 - zParam N v t) * genD A c (zParam N v t))
      ((zParam N u t / (N : ℂ)) * genD A c (zParam N u t) +
        (1 - zParam N u t) * genDDeriv A c N u t) u :=
    h1z.mul (hasDerivAt_genD_zParam A c hN hu t)
  have hrhs_ev : (fun v : ℝ => (genF A (zParam N v t)) ^ (3 : ℕ)) =ᶠ[𝓝 u]
      fun v : ℝ => (c : ℂ) * zParam N v t / (1 - zParam N v t) +
        (1 - zParam N v t) * genD A c (zParam N v t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact genF_cube_eq A c (norm_zParam_lt_one hN (by linarith [Set.mem_Ioi.mp hv]) t)
  have hrhs := (hquot.add hprod).congr_of_eventuallyEq hrhs_ev
  exact (hlhs.unique hrhs).trans (by ring)

/-- Fundamental theorem of calculus bound `‖genD A c (zParam N u t)‖ ≤ modD A c N t` for `u ∈ [1, 2]`. -/
lemma norm_genD_zParam_le_modD (A : Set ℕ) (c : ℝ) {N u : ℝ} (hN : 0 < N)
    (hu1 : 1 ≤ u) (hu2 : u ≤ 2) (t : ℝ) :
    ‖genD A c (zParam N u t)‖ ≤ modD A c N t := by
  have hderiv : ∀ v ∈ Set.uIcc (1 : ℝ) u,
      HasDerivAt (fun w : ℝ => genD A c (zParam N w t)) (genDDeriv A c N v t) v := by
    intro v hv
    rw [Set.uIcc_of_le hu1] at hv
    exact hasDerivAt_genD_zParam A c hN (by linarith [hv.1]) t
  have hcont_12 : ContinuousOn (fun v : ℝ => genDDeriv A c N v t) (Set.Icc (1 : ℝ) 2) :=
    (continuousOn_genDDeriv A c hN).comp (continuousOn_id.prodMk continuousOn_const)
      (fun v hv => ⟨hv, trivial⟩)
  have hint_1u : IntervalIntegrable (fun v : ℝ => genDDeriv A c N v t) volume 1 u := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hu1]
    exact hcont_12.mono (Set.Icc_subset_Icc_right hu2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_1u
  have heq : genD A c (zParam N u t) =
      genD A c (zParam N 1 t) + ∫ v in (1 : ℝ)..u, genDDeriv A c N v t := by
    rw [hftc]; abel
  have hcont_norm : ContinuousOn (fun v : ℝ => ‖genDDeriv A c N v t‖) (Set.Icc (1 : ℝ) 2) :=
    continuous_norm.comp_continuousOn hcont_12
  have hint_norm_12 : IntervalIntegrable (fun v : ℝ => ‖genDDeriv A c N v t‖) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  have hmono : (∫ v in (1 : ℝ)..u, ‖genDDeriv A c N v t‖) ≤
      ∫ v in (1 : ℝ)..2, ‖genDDeriv A c N v t‖ := by
    refine intervalIntegral.integral_mono_interval le_rfl hu1 hu2 ?_ hint_norm_12
    exact Filter.Eventually.of_forall fun _ => norm_nonneg _
  rw [heq]
  unfold modD
  calc ‖genD A c (zParam N 1 t) + ∫ v in (1 : ℝ)..u, genDDeriv A c N v t‖
      ≤ ‖genD A c (zParam N 1 t)‖ + ‖∫ v in (1 : ℝ)..u, genDDeriv A c N v t‖ :=
        norm_add_le _ _
    _ ≤ ‖genD A c (zParam N 1 t)‖ + ∫ v in (1 : ℝ)..u, ‖genDDeriv A c N v t‖ :=
        add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hu1)
    _ ≤ ‖genD A c (zParam N 1 t)‖ + ∫ v in (1 : ℝ)..2, ‖genDDeriv A c N v t‖ :=
        add_le_add le_rfl hmono

lemma modD_nonneg (A : Set ℕ) (c : ℝ) (N t : ℝ) :
    0 ≤ modD A c N t := by
  unfold modD
  have hint_nn : 0 ≤ ∫ u in (1 : ℝ)..2, ‖genDDeriv A c N u t‖ :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => norm_nonneg _
  linarith [norm_nonneg (genD A c (zParam N 1 t))]

/-- Pointwise radial bound on `‖deltaF A N t‖` for `N ≥ 4`, `|t| ≤ π`, `c > 0` (`k = 3`). -/
lemma norm_deltaF_le (A : Set ℕ) {c N t : ℝ} (hc : 0 < c) (hN : 4 ≤ N) (ht : |t| ≤ Real.pi) :
    ‖deltaF A N t‖ ≤
      (32 * c ^ (1 / 3 : ℝ) + 60 * c ^ (-2 / 3 : ℝ)) *
        (N⁻¹ * (distParam N t) ^ (-4 / 3 : ℝ) + (distParam N t) ^ (5 / 3 : ℝ) * modD A c N t) := by
  have hN_pos : 0 < N := by linarith
  set d : ℝ := distParam N t
  have hd_ge_inv : N⁻¹ ≤ d := by unfold d distParam; linarith [abs_nonneg t]
  have hd_pos : 0 < d := lt_of_lt_of_le (inv_pos.mpr hN_pos) hd_ge_inv
  set M : ℝ := modD A c N t
  have hM_nn : 0 ≤ M := modD_nonneg A c N t
  by_cases hsmall : ∀ u ∈ Set.Icc (1 : ℝ) 2,
      ‖1 - zParam N u t‖ ^ (2 : ℕ) * ‖genD A c (zParam N u t)‖ ≤ c * ‖zParam N u t‖ / 2
  · -- Case A: D is small on [1, 2], so |F(z_u)| ≥ (c / (8 d))^(1/3) and we integrate ∂_u F(z_u).
    have hderiv_F : ∀ u ∈ Set.uIcc (1 : ℝ) 2,
        HasDerivAt (fun v : ℝ => genF A (zParam N v t)) (genFDeriv A N u t) u := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu
      exact hasDerivAt_genF_zParam A hN_pos (by linarith [hu.1]) t
    have hcont_F' : ContinuousOn (fun u : ℝ => genFDeriv A N u t) (Set.Icc (1 : ℝ) 2) :=
      (continuousOn_genFDeriv A hN_pos).comp (continuousOn_id.prodMk continuousOn_const)
        (fun u hu => ⟨hu, trivial⟩)
    have hint_F' : IntervalIntegrable (fun u : ℝ => genFDeriv A N u t) volume 1 2 := by
      apply ContinuousOn.intervalIntegrable
      rwa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    have hftc_F := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_F hint_F'
    have hdelta_int : ‖deltaF A N t‖ ≤ ∫ u in (1 : ℝ)..2, ‖genFDeriv A N u t‖ := by
      unfold deltaF
      have hneg : genF A (zParam N 1 t) - genF A (zParam N 2 t) =
          -(genF A (zParam N 2 t) - genF A (zParam N 1 t)) := by ring
      rw [hneg, norm_neg, ← hftc_F]
      exact intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    have hpt_F' : ∀ u ∈ Set.Icc (1 : ℝ) 2,
        ‖genFDeriv A N u t‖ ≤
          32 * c ^ (1 / 3 : ℝ) * N⁻¹ * d ^ (-4 / 3 : ℝ) +
            2 * c ^ (-2 / 3 : ℝ) * d ^ (5 / 3 : ℝ) * M +
            4 * c ^ (-2 / 3 : ℝ) * d ^ (5 / 3 : ℝ) * ‖genDDeriv A c N u t‖ := by
      intro u hu
      obtain ⟨hz_ge, hz_lt, h1z_ge, h1z_le⟩ := zParam_chord_bounds hN hu.1 hu.2 ht
      have h1z_pos : 0 < ‖1 - zParam N u t‖ := lt_of_lt_of_le (by positivity) h1z_ge
      have hcube_eq := genF_cube_eq A c hz_lt
      have hmain_norm : ‖(c : ℂ) * zParam N u t / (1 - zParam N u t)‖ =
          c * ‖zParam N u t‖ / ‖1 - zParam N u t‖ := by
        rw [norm_div, norm_mul, Complex.norm_of_nonneg hc.le]
      have herr_le : ‖(1 - zParam N u t) * genD A c (zParam N u t)‖ ≤
          c * ‖zParam N u t‖ / (2 * ‖1 - zParam N u t‖) := by
        rw [norm_mul, le_div_iff₀ (by positivity)]
        have hs := hsmall u hu
        nlinarith
      have hF_cube_low : c / (8 * d) ≤ ‖genF A (zParam N u t)‖ ^ (3 : ℕ) := by
        have hmain_eq : (c : ℂ) * zParam N u t / (1 - zParam N u t) =
            genF A (zParam N u t) ^ (3 : ℕ) - (1 - zParam N u t) * genD A c (zParam N u t) := by
          rw [hcube_eq]; ring
        have htri : ‖(c : ℂ) * zParam N u t / (1 - zParam N u t)‖ ≤
            ‖genF A (zParam N u t)‖ ^ (3 : ℕ) +
              ‖(1 - zParam N u t) * genD A c (zParam N u t)‖ := by
          calc ‖(c : ℂ) * zParam N u t / (1 - zParam N u t)‖
              = ‖genF A (zParam N u t) ^ (3 : ℕ) -
                  (1 - zParam N u t) * genD A c (zParam N u t)‖ := congrArg norm hmain_eq
            _ ≤ ‖genF A (zParam N u t) ^ (3 : ℕ)‖ +
                  ‖(1 - zParam N u t) * genD A c (zParam N u t)‖ := norm_sub_le _ _
            _ = ‖genF A (zParam N u t)‖ ^ (3 : ℕ) +
                  ‖(1 - zParam N u t) * genD A c (zParam N u t)‖ := by rw [norm_pow]
        rw [hmain_norm] at htri
        have hlow1 : c / (8 * d) ≤ c * ‖zParam N u t‖ / (2 * ‖1 - zParam N u t‖) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : 2 * ‖1 - zParam N u t‖ ≤ 4 * d := by dsimp [d]; linarith
          have h2 : c * (2 * ‖1 - zParam N u t‖) ≤ c * (4 * d) :=
            mul_le_mul_of_nonneg_left h1 hc.le
          have h3 : (1 / 2) * (8 * d) ≤ ‖zParam N u t‖ * (8 * d) :=
            mul_le_mul_of_nonneg_right hz_ge (by positivity)
          have h4 : c * ((1 / 2) * (8 * d)) ≤ c * (‖zParam N u t‖ * (8 * d)) :=
            mul_le_mul_of_nonneg_left h3 hc.le
          linarith
        have hhalf : c * ‖zParam N u t‖ / ‖1 - zParam N u t‖ =
            2 * (c * ‖zParam N u t‖ / (2 * ‖1 - zParam N u t‖)) := by ring
        linarith
      have hF_low : c ^ (1 / 3 : ℝ) * d ^ (-1 / 3 : ℝ) / 2 ≤ ‖genF A (zParam N u t)‖ := by
        have hcube_lhs : (c ^ (1 / 3 : ℝ) * d ^ (-1 / 3 : ℝ) / 2) ^ (3 : ℕ) = c / (8 * d) := by
          rw [div_pow, mul_pow, ← Real.rpow_natCast (c ^ _), ← Real.rpow_natCast (d ^ _),
            ← Real.rpow_mul hc.le, ← Real.rpow_mul hd_pos.le]
          norm_num
          rw [Real.rpow_neg_one]
          ring
        exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by decide : 3 ≠ 0)).mp
          (by rw [hcube_lhs]; exact hF_cube_low)
      have h3F_sq_low : (1 / 2) * c ^ (2 / 3 : ℝ) * d ^ (-2 / 3 : ℝ) ≤
          3 * ‖genF A (zParam N u t)‖ ^ (2 : ℕ) := by
        have hsq := pow_le_pow_left₀ (by positivity) hF_low 2
        have hsq_lhs : (c ^ (1 / 3 : ℝ) * d ^ (-1 / 3 : ℝ) / 2) ^ (2 : ℕ) =
            c ^ (2 / 3 : ℝ) * d ^ (-2 / 3 : ℝ) / 4 := by
          rw [div_pow, mul_pow, ← Real.rpow_natCast (c ^ _), ← Real.rpow_natCast (d ^ _),
            ← Real.rpow_mul hc.le, ← Real.rpow_mul hd_pos.le]
          norm_num
        rw [hsq_lhs] at hsq
        have hcd_nn : 0 ≤ c ^ (2 / 3 : ℝ) * d ^ (-2 / 3 : ℝ) := by positivity
        linarith
      have hrel := congrArg norm (genFDeriv_cube_eq A c (u := u) hN_pos (by linarith [hu.1]) t)
      have hnorm3 : ‖(3 : ℂ)‖ = (3 : ℝ) := by norm_num
      rw [norm_mul, norm_mul, norm_pow, hnorm3] at hrel
      have hrhs_bound : ‖-(c : ℂ) * zParam N u t / ((N : ℂ) * (1 - zParam N u t) ^ (2 : ℕ)) +
            (zParam N u t / (N : ℂ)) * genD A c (zParam N u t) +
            (1 - zParam N u t) * genDDeriv A c N u t‖ ≤
          16 * c * N⁻¹ * d ^ (-2 : ℝ) + N⁻¹ * M + 2 * d * ‖genDDeriv A c N u t‖ := by
        calc ‖-(c : ℂ) * zParam N u t / ((N : ℂ) * (1 - zParam N u t) ^ (2 : ℕ)) +
              (zParam N u t / (N : ℂ)) * genD A c (zParam N u t) +
              (1 - zParam N u t) * genDDeriv A c N u t‖
            ≤ ‖-(c : ℂ) * zParam N u t / ((N : ℂ) * (1 - zParam N u t) ^ (2 : ℕ))‖ +
                ‖(zParam N u t / (N : ℂ)) * genD A c (zParam N u t)‖ +
                ‖(1 - zParam N u t) * genDDeriv A c N u t‖ := by
              linarith [norm_add_le
                (-(c : ℂ) * zParam N u t / ((N : ℂ) * (1 - zParam N u t) ^ (2 : ℕ)) +
                  (zParam N u t / (N : ℂ)) * genD A c (zParam N u t))
                ((1 - zParam N u t) * genDDeriv A c N u t),
                norm_add_le (-(c : ℂ) * zParam N u t / ((N : ℂ) * (1 - zParam N u t) ^ (2 : ℕ)))
                  ((zParam N u t / (N : ℂ)) * genD A c (zParam N u t))]
          _ ≤ 16 * c * N⁻¹ * d ^ (-2 : ℝ) + N⁻¹ * M + 2 * d * ‖genDDeriv A c N u t‖ := by
              refine add_le_add (add_le_add ?_ ?_) ?_
              · rw [norm_div, norm_mul, norm_neg, Complex.norm_of_nonneg hc.le,
                  norm_mul, Complex.norm_of_nonneg hN_pos.le, norm_pow]
                have h1z_sq : (d / 4) ^ (2 : ℕ) ≤ ‖1 - zParam N u t‖ ^ (2 : ℕ) :=
                  pow_le_pow_left₀ (by positivity) h1z_ge 2
                have hd_rpow : d ^ (-2 : ℝ) = (d ^ (2 : ℕ))⁻¹ := by
                  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hd_pos.le,
                    Real.rpow_natCast]
                rw [hd_rpow, div_le_iff₀ (by positivity)]
                have hmul1 : c * ‖zParam N u t‖ ≤ c := by nlinarith [hz_lt.le]
                have hmul2 : 16 * c * N⁻¹ * (d ^ (2 : ℕ))⁻¹ * (N * (d / 4) ^ (2 : ℕ)) = c := by
                  field_simp [hN_pos.ne', hd_pos.ne']; ring
                have hmul3 : 16 * c * N⁻¹ * (d ^ (2 : ℕ))⁻¹ * (N * (d / 4) ^ (2 : ℕ)) ≤
                    16 * c * N⁻¹ * (d ^ (2 : ℕ))⁻¹ * (N * ‖1 - zParam N u t‖ ^ (2 : ℕ)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left h1z_sq hN_pos.le) (by positivity)
                linarith
              · rw [norm_mul, norm_div, Complex.norm_of_nonneg hN_pos.le]
                have h1 : ‖zParam N u t‖ / N ≤ N⁻¹ := by
                  rw [div_eq_mul_inv]
                  exact mul_le_of_le_one_left (inv_nonneg.mpr hN_pos.le) hz_lt.le
                exact mul_le_mul h1 (norm_genD_zParam_le_modD A c hN_pos hu.1 hu.2 t)
                  (norm_nonneg _) (inv_nonneg.mpr hN_pos.le)
              · rw [norm_mul]
                exact mul_le_mul_of_nonneg_right h1z_le (norm_nonneg _)
      have hprod_le : ((1 / 2) * c ^ (2 / 3 : ℝ) * d ^ (-2 / 3 : ℝ)) * ‖genFDeriv A N u t‖ ≤
          16 * c * N⁻¹ * d ^ (-2 : ℝ) + N⁻¹ * M + 2 * d * ‖genDDeriv A c N u t‖ := by
        calc ((1 / 2) * c ^ (2 / 3 : ℝ) * d ^ (-2 / 3 : ℝ)) * ‖genFDeriv A N u t‖
            ≤ (3 * ‖genF A (zParam N u t)‖ ^ (2 : ℕ)) * ‖genFDeriv A N u t‖ :=
              mul_le_mul_of_nonneg_right h3F_sq_low (norm_nonneg _)
          _ ≤ 16 * c * N⁻¹ * d ^ (-2 : ℝ) + N⁻¹ * M + 2 * d * ‖genDDeriv A c N u t‖ := by
              rw [hrel]; exact hrhs_bound
      have hmul_inv := mul_le_mul_of_nonneg_left hprod_le
        (by positivity : 0 ≤ 2 * c ^ (-2 / 3 : ℝ) * d ^ (2 / 3 : ℝ))
      have hlhs_cancel : (2 * c ^ (-2 / 3 : ℝ) * d ^ (2 / 3 : ℝ)) *
          (((1 / 2) * c ^ (2 / 3 : ℝ) * d ^ (-2 / 3 : ℝ)) * ‖genFDeriv A N u t‖) =
          ‖genFDeriv A N u t‖ := by
        have hc_c : c ^ (-2 / 3 : ℝ) * c ^ (2 / 3 : ℝ) = 1 := by
          rw [← Real.rpow_add hc]; norm_num
        have hd_c : d ^ (2 / 3 : ℝ) * d ^ (-2 / 3 : ℝ) = 1 := by
          rw [← Real.rpow_add hd_pos]; norm_num
        calc (2 * c ^ (-2 / 3 : ℝ) * d ^ (2 / 3 : ℝ)) *
              (((1 / 2) * c ^ (2 / 3 : ℝ) * d ^ (-2 / 3 : ℝ)) * ‖genFDeriv A N u t‖)
            = (c ^ (-2 / 3 : ℝ) * c ^ (2 / 3 : ℝ)) *
                (d ^ (2 / 3 : ℝ) * d ^ (-2 / 3 : ℝ)) * ‖genFDeriv A N u t‖ := by ring
          _ = ‖genFDeriv A N u t‖ := by rw [hc_c, hd_c, one_mul, one_mul]
      rw [hlhs_cancel] at hmul_inv
      have ht1 : (2 * c ^ (-2 / 3 : ℝ) * d ^ (2 / 3 : ℝ)) * (16 * c * N⁻¹ * d ^ (-2 : ℝ)) =
          32 * c ^ (1 / 3 : ℝ) * N⁻¹ * d ^ (-4 / 3 : ℝ) := by
        have hc1 : c ^ (-2 / 3 : ℝ) * c = c ^ (1 / 3 : ℝ) := by
          calc c ^ (-2 / 3 : ℝ) * c = c ^ (-2 / 3 : ℝ) * c ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = c ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hc]; norm_num
        have hd1 : d ^ (2 / 3 : ℝ) * d ^ (-2 : ℝ) = d ^ (-4 / 3 : ℝ) := by
          rw [← Real.rpow_add hd_pos]; norm_num
        calc (2 * c ^ (-2 / 3 : ℝ) * d ^ (2 / 3 : ℝ)) * (16 * c * N⁻¹ * d ^ (-2 : ℝ))
            = 32 * (c ^ (-2 / 3 : ℝ) * c) * N⁻¹ * (d ^ (2 / 3 : ℝ) * d ^ (-2 : ℝ)) := by ring
          _ = 32 * c ^ (1 / 3 : ℝ) * N⁻¹ * d ^ (-4 / 3 : ℝ) := by rw [hc1, hd1]
      have hd2 : d ^ (2 / 3 : ℝ) * d = d ^ (5 / 3 : ℝ) := by
        calc d ^ (2 / 3 : ℝ) * d = d ^ (2 / 3 : ℝ) * d ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = d ^ (5 / 3 : ℝ) := by rw [← Real.rpow_add hd_pos]; norm_num
      have ht2 : (2 * c ^ (-2 / 3 : ℝ) * d ^ (2 / 3 : ℝ)) * (N⁻¹ * M) ≤
          2 * c ^ (-2 / 3 : ℝ) * d ^ (5 / 3 : ℝ) * M := by
        calc (2 * c ^ (-2 / 3 : ℝ) * d ^ (2 / 3 : ℝ)) * (N⁻¹ * M)
            ≤ (2 * c ^ (-2 / 3 : ℝ) * d ^ (2 / 3 : ℝ)) * (d * M) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd_ge_inv hM_nn) (by positivity)
          _ = 2 * c ^ (-2 / 3 : ℝ) * (d ^ (2 / 3 : ℝ) * d) * M := by ring
          _ = 2 * c ^ (-2 / 3 : ℝ) * d ^ (5 / 3 : ℝ) * M := by rw [hd2]
      have ht3 : (2 * c ^ (-2 / 3 : ℝ) * d ^ (2 / 3 : ℝ)) * (2 * d * ‖genDDeriv A c N u t‖) =
          4 * c ^ (-2 / 3 : ℝ) * d ^ (5 / 3 : ℝ) * ‖genDDeriv A c N u t‖ := by
        calc (2 * c ^ (-2 / 3 : ℝ) * d ^ (2 / 3 : ℝ)) * (2 * d * ‖genDDeriv A c N u t‖)
            = 4 * c ^ (-2 / 3 : ℝ) * (d ^ (2 / 3 : ℝ) * d) * ‖genDDeriv A c N u t‖ := by ring
          _ = 4 * c ^ (-2 / 3 : ℝ) * d ^ (5 / 3 : ℝ) * ‖genDDeriv A c N u t‖ := by rw [hd2]
      linarith
    have hcont_norm_F' : ContinuousOn (fun u : ℝ => ‖genFDeriv A N u t‖) (Set.Icc (1 : ℝ) 2) :=
      continuous_norm.comp_continuousOn hcont_F'
    have hcont_norm_D' : ContinuousOn (fun u : ℝ => ‖genDDeriv A c N u t‖) (Set.Icc (1 : ℝ) 2) :=
      continuous_norm.comp_continuousOn ((continuousOn_genDDeriv A c hN_pos).comp
        (continuousOn_id.prodMk continuousOn_const) fun u hu => ⟨hu, trivial⟩)
    have hint_lhs : IntervalIntegrable (fun u : ℝ => ‖genFDeriv A N u t‖) volume 1 2 := by
      apply ContinuousOn.intervalIntegrable
      rwa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    have hint_D' : IntervalIntegrable (fun u : ℝ => ‖genDDeriv A c N u t‖) volume 1 2 := by
      apply ContinuousOn.intervalIntegrable
      rwa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    let C_const : ℝ := 32 * c ^ (1 / 3 : ℝ) * N⁻¹ * d ^ (-4 / 3 : ℝ) +
      2 * c ^ (-2 / 3 : ℝ) * d ^ (5 / 3 : ℝ) * M
    let K_const : ℝ := 4 * c ^ (-2 / 3 : ℝ) * d ^ (5 / 3 : ℝ)
    have hint_rhs : IntervalIntegrable (fun u : ℝ => C_const + K_const * ‖genDDeriv A c N u t‖)
        volume 1 2 :=
      intervalIntegrable_const.add (hint_D'.const_mul K_const)
    have hint_le := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2) hint_lhs hint_rhs
      fun u hu => by dsimp [C_const, K_const]; exact hpt_F' u hu
    rw [intervalIntegral.integral_add intervalIntegrable_const (hint_D'.const_mul K_const),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at hint_le
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul, one_mul] at hint_le
    have hint_D'_le_M : (∫ u in (1 : ℝ)..2, ‖genDDeriv A c N u t‖) ≤ M := by
      dsimp [M]; unfold modD
      linarith [norm_nonneg (genD A c (zParam N 1 t))]
    have hK_nn : 0 ≤ K_const := by dsimp [K_const]; positivity
    have htotal : ‖deltaF A N t‖ ≤
        32 * c ^ (1 / 3 : ℝ) * N⁻¹ * d ^ (-4 / 3 : ℝ) +
          6 * c ^ (-2 / 3 : ℝ) * d ^ (5 / 3 : ℝ) * M := by
      have hKM : K_const * (∫ u in (1 : ℝ)..2, ‖genDDeriv A c N u t‖) ≤ K_const * M :=
        mul_le_mul_of_nonneg_left hint_D'_le_M hK_nn
      dsimp [C_const, K_const] at hint_le hKM
      linarith [hdelta_int]
    have hextra_A : 0 ≤ 60 * c ^ (-2 / 3 : ℝ) * (N⁻¹ * d ^ (-4 / 3 : ℝ)) +
        (32 * c ^ (1 / 3 : ℝ) + 54 * c ^ (-2 / 3 : ℝ)) * (d ^ (5 / 3 : ℝ) * M) := by positivity
    calc ‖deltaF A N t‖
        ≤ 32 * c ^ (1 / 3 : ℝ) * N⁻¹ * d ^ (-4 / 3 : ℝ) +
            6 * c ^ (-2 / 3 : ℝ) * d ^ (5 / 3 : ℝ) * M := htotal
      _ ≤ 32 * c ^ (1 / 3 : ℝ) * N⁻¹ * d ^ (-4 / 3 : ℝ) +
            6 * c ^ (-2 / 3 : ℝ) * d ^ (5 / 3 : ℝ) * M +
            (60 * c ^ (-2 / 3 : ℝ) * (N⁻¹ * d ^ (-4 / 3 : ℝ)) +
              (32 * c ^ (1 / 3 : ℝ) + 54 * c ^ (-2 / 3 : ℝ)) * (d ^ (5 / 3 : ℝ) * M)) :=
          le_add_of_nonneg_right hextra_A
      _ = (32 * c ^ (1 / 3 : ℝ) + 60 * c ^ (-2 / 3 : ℝ)) *
            (N⁻¹ * d ^ (-4 / 3 : ℝ) + d ^ (5 / 3 : ℝ) * M) := by ring
  · -- Case B: D is large at some u₀ ∈ [1, 2], so d^2 * M > c / 16 and |F(z_u)| ≤ 30 c^(-2/3) d^(5/3) M.
    push Not at hsmall
    obtain ⟨u₀, hu₀, hlarge⟩ := hsmall
    obtain ⟨hz0_ge, _, _, h1z0_le⟩ := zParam_chord_bounds hN hu₀.1 hu₀.2 ht
    have hD0_le : ‖genD A c (zParam N u₀ t)‖ ≤ M :=
      norm_genD_zParam_le_modD A c hN_pos hu₀.1 hu₀.2 t
    have hd2M_gt : c / 4 < 4 * d ^ (2 : ℕ) * M := by
      have h1 : c / 4 ≤ c * ‖zParam N u₀ t‖ / 2 := by nlinarith
      have h2 : ‖1 - zParam N u₀ t‖ ^ (2 : ℕ) ≤ 4 * d ^ (2 : ℕ) := by
        have := pow_le_pow_left₀ (norm_nonneg _) h1z0_le 2
        dsimp [d]; linarith
      have h3 : ‖1 - zParam N u₀ t‖ ^ (2 : ℕ) * ‖genD A c (zParam N u₀ t)‖ ≤
          (4 * d ^ (2 : ℕ)) * M :=
        mul_le_mul h2 hD0_le (norm_nonneg _) (by positivity)
      linarith
    have hdM_low : c / 16 ≤ d ^ (2 : ℕ) * M := by linarith
    have hF_bound : ∀ u ∈ Set.Icc (1 : ℝ) 2,
        ‖genF A (zParam N u t)‖ ≤ 30 * c ^ (-2 / 3 : ℝ) * d ^ (5 / 3 : ℝ) * M := by
      intro u hu
      obtain ⟨_, hz_lt, h1z_ge, h1z_le⟩ := zParam_chord_bounds hN hu.1 hu.2 ht
      have h1z_pos : 0 < ‖1 - zParam N u t‖ := lt_of_lt_of_le (by positivity) h1z_ge
      have hcube := congrArg norm (genF_cube_eq A c hz_lt)
      rw [norm_pow] at hcube
      have hF_cube_le : ‖genF A (zParam N u t)‖ ^ (3 : ℕ) ≤ 66 * d * M := by
        have htri := norm_add_le ((c : ℂ) * zParam N u t / (1 - zParam N u t))
          ((1 - zParam N u t) * genD A c (zParam N u t))
        rw [← hcube, norm_div, norm_mul, Complex.norm_of_nonneg hc.le, norm_mul] at htri
        have ht1 : c * ‖zParam N u t‖ / ‖1 - zParam N u t‖ ≤ 4 * c / d := by
          rw [div_le_div_iff₀ h1z_pos hd_pos]
          have h1 : c * ‖zParam N u t‖ ≤ c := by nlinarith [hz_lt.le]
          have h2 : d ≤ 4 * ‖1 - zParam N u t‖ := by dsimp [d] at h1z_ge ⊢; linarith
          nlinarith
        have ht2 : ‖1 - zParam N u t‖ * ‖genD A c (zParam N u t)‖ ≤ 2 * d * M :=
          mul_le_mul h1z_le (norm_genD_zParam_le_modD A c hN_pos hu.1 hu.2 t)
            (norm_nonneg _) (by positivity)
        have ht3 : 4 * c / d ≤ 64 * d * M := by
          rw [div_le_iff₀ hd_pos]
          nlinarith
        linarith
      have hrhs_cube : 66 * d * M ≤
          (30 * c ^ (-2 / 3 : ℝ) * d ^ (5 / 3 : ℝ) * M) ^ (3 : ℕ) := by
        have hexp : (30 * c ^ (-2 / 3 : ℝ) * d ^ (5 / 3 : ℝ) * M) ^ (3 : ℕ) =
            27000 * (c ^ (2 : ℕ))⁻¹ * (d ^ (2 : ℕ) * M) ^ (2 : ℕ) * (d * M) := by
          rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast (c ^ _), ← Real.rpow_natCast (d ^ _),
            ← Real.rpow_mul hc.le, ← Real.rpow_mul hd_pos.le]
          norm_num
          ring
        rw [hexp]
        have hsq_dM : (c / 16) ^ (2 : ℕ) ≤ (d ^ (2 : ℕ) * M) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (by positivity) hdM_low 2
        have hc_inv : (c ^ (2 : ℕ))⁻¹ * (c / 16) ^ (2 : ℕ) = 1 / 256 := by
          field_simp [hc.ne']; ring
        have hcoef : (66 : ℝ) ≤ 27000 * (1 / 256) := by norm_num
        have h1 : 27000 * (1 / 256) ≤ 27000 * ((c ^ (2 : ℕ))⁻¹ * (d ^ (2 : ℕ) * M) ^ (2 : ℕ)) := by
          rw [← hc_inv]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsq_dM (by positivity)) (by norm_num)
        have hdM_nn : 0 ≤ d * M := by positivity
        calc 66 * d * M = 66 * (d * M) := by ring
          _ ≤ (27000 * ((c ^ (2 : ℕ))⁻¹ * (d ^ (2 : ℕ) * M) ^ (2 : ℕ))) * (d * M) :=
              mul_le_mul_of_nonneg_right (hcoef.trans h1) hdM_nn
          _ = 27000 * (c ^ (2 : ℕ))⁻¹ * (d ^ (2 : ℕ) * M) ^ (2 : ℕ) * (d * M) := by ring
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 3 ≠ 0)).mp
        (hF_cube_le.trans hrhs_cube)
    have hF1 := hF_bound 1 (by norm_num)
    have hF2 := hF_bound 2 (by norm_num)
    have hdelta_le : ‖deltaF A N t‖ ≤ 60 * c ^ (-2 / 3 : ℝ) * d ^ (5 / 3 : ℝ) * M := by
      unfold deltaF
      calc ‖genF A (zParam N 1 t) - genF A (zParam N 2 t)‖
          ≤ ‖genF A (zParam N 1 t)‖ + ‖genF A (zParam N 2 t)‖ := norm_sub_le _ _
        _ ≤ 60 * c ^ (-2 / 3 : ℝ) * d ^ (5 / 3 : ℝ) * M := by linarith
    have hextra_B : 0 ≤ (32 * c ^ (1 / 3 : ℝ) + 60 * c ^ (-2 / 3 : ℝ)) * (N⁻¹ * d ^ (-4 / 3 : ℝ)) +
        32 * c ^ (1 / 3 : ℝ) * (d ^ (5 / 3 : ℝ) * M) := by positivity
    calc ‖deltaF A N t‖
        ≤ 60 * c ^ (-2 / 3 : ℝ) * d ^ (5 / 3 : ℝ) * M := hdelta_le
      _ ≤ 60 * c ^ (-2 / 3 : ℝ) * d ^ (5 / 3 : ℝ) * M +
            ((32 * c ^ (1 / 3 : ℝ) + 60 * c ^ (-2 / 3 : ℝ)) * (N⁻¹ * d ^ (-4 / 3 : ℝ)) +
              32 * c ^ (1 / 3 : ℝ) * (d ^ (5 / 3 : ℝ) * M)) :=
          le_add_of_nonneg_right hextra_B
      _ = (32 * c ^ (1 / 3 : ℝ) + 60 * c ^ (-2 / 3 : ℝ)) *
            (N⁻¹ * d ^ (-4 / 3 : ℝ) + d ^ (5 / 3 : ℝ) * M) := by ring

/-! ### Claim 1: Integrated Mean-Square Bound on `deltaF` -/

/-- Parseval + Cauchy–Schwarz + Fubini bound: `∫_{-π}^π (modD A c N t)^2 dt ≤ 64 * weightedEnergy A c N`. -/
lemma integral_modD_sq_le (A : Set ℕ) (c : ℝ) {N : ℝ} (hN : 0 < N) :
    (∫ t in (-Real.pi)..Real.pi, (modD A c N t) ^ (2 : ℕ)) ≤ 64 * weightedEnergy A c N := by
  have hcont_D1 : Continuous (fun t : ℝ => ‖genD A c (zParam N 1 t)‖) :=
    continuous_norm.comp (continuous_genD_zParam A c hN zero_lt_one)
  have hcont_D'2 : ContinuousOn (fun p : ℝ × ℝ => ‖genDDeriv A c N p.1 p.2‖)
      (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ) :=
    continuous_norm.comp_continuousOn (continuousOn_genDDeriv A c hN)
  have hcont_modD_sq : ContinuousOn (fun t : ℝ => (modD A c N t) ^ (2 : ℕ))
      (Set.Icc (-Real.pi) Real.pi) :=
    (continuous_pow 2).comp_continuousOn (continuousOn_modD A c hN (-Real.pi) Real.pi)
  -- Elementary Cauchy-Schwarz on `[1, 2]`: `(∫_1^2 g(u) du)^2 ≤ ∫_1^2 g(u)^2 du`
  have hcs_12 : ∀ t : ℝ, (∫ u in (1 : ℝ)..2, ‖genDDeriv A c N u t‖) ^ (2 : ℕ) ≤
      ∫ u in (1 : ℝ)..2, ‖genDDeriv A c N u t‖ ^ (2 : ℕ) := by
    intro t
    set g : ℝ → ℝ := fun u => ‖genDDeriv A c N u t‖
    set m : ℝ := ∫ u in (1 : ℝ)..2, g u
    have hcg : ContinuousOn g (Set.Icc (1 : ℝ) 2) :=
      hcont_D'2.comp (continuousOn_id.prodMk continuousOn_const) fun u hu => ⟨hu, trivial⟩
    have hint_g : IntervalIntegrable g volume 1 2 := by
      apply ContinuousOn.intervalIntegrable
      rwa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    have hint_g2 : IntervalIntegrable (fun u => (g u) ^ (2 : ℕ)) volume 1 2 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      exact (continuous_pow 2).comp_continuousOn hcg
    have h0 : 0 ≤ ∫ u in (1 : ℝ)..2, (g u - m) ^ (2 : ℕ) :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
    have hexp : (fun u : ℝ => (g u - m) ^ (2 : ℕ)) =
        fun u : ℝ => (g u) ^ (2 : ℕ) + (-(2 * m) * g u + m ^ (2 : ℕ)) := by ext u; ring
    rw [hexp, intervalIntegral.integral_add hint_g2
        ((hint_g.const_mul (-(2 * m))).add intervalIntegrable_const),
      intervalIntegral.integral_add (hint_g.const_mul (-(2 * m))) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at h0
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul, one_mul] at h0
    change m ^ (2 : ℕ) ≤ ∫ u in (1 : ℝ)..2, (g u) ^ (2 : ℕ)
    have hm_def : ∫ u in (1 : ℝ)..2, g u = m := rfl
    rw [hm_def] at h0
    nlinarith
  -- Continuity of `‖genDDeriv‖^2` on both product rectangles without Pi-pow unfolding
  have hcont_sq_tu : ContinuousOn (fun p : ℝ × ℝ => ‖genDDeriv A c N p.2 p.1‖ ^ (2 : ℕ))
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (1 : ℝ) 2) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => ‖genDDeriv A c N p.2 p.1‖)
        (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (1 : ℝ) 2) :=
      hcont_D'2.comp (continuous_snd.prodMk continuous_fst).continuousOn
        fun p hp => ⟨hp.2, trivial⟩
    exact (continuous_pow 2).comp_continuousOn h1
  have hcont_sq_ut : ContinuousOn (fun p : ℝ × ℝ => ‖genDDeriv A c N p.1 p.2‖ ^ (2 : ℕ))
      (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => ‖genDDeriv A c N p.1 p.2‖)
        (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-Real.pi) Real.pi) :=
      hcont_D'2.mono (Set.prod_mono le_rfl (Set.subset_univ _))
    exact (continuous_pow 2).comp_continuousOn h1
  have hint_prod : IntegrableOn
      (Function.uncurry fun (t u : ℝ) => ‖genDDeriv A c N u t‖ ^ (2 : ℕ))
      (Set.uIoc (-Real.pi) Real.pi ×ˢ Set.uIoc (1 : ℝ) 2) := by
    have hcomp : IsCompact (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (1 : ℝ) 2) :=
      isCompact_Icc.prod isCompact_Icc
    refine (hcont_sq_tu.integrableOn_compact hcomp).mono_set (Set.prod_mono ?_ ?_)
    · rw [Set.uIoc_of_le (by linarith [Real.pi_pos])]; exact Set.Ioc_subset_Icc_self
    · rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)]; exact Set.Ioc_subset_Icc_self
  have hint_D1_sq : IntervalIntegrable (fun t : ℝ => ‖genD A c (zParam N 1 t)‖ ^ (2 : ℕ))
      volume (-Real.pi) Real.pi := (hcont_D1.pow 2).intervalIntegrable _ _
  have hint_int_sq : IntervalIntegrable
      (fun t : ℝ => ∫ u in (1 : ℝ)..2, ‖genDDeriv A c N u t‖ ^ (2 : ℕ))
      volume (-Real.pi) Real.pi := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
    exact continuousOn_intervalIntegral_snd (by norm_num : (1 : ℝ) ≤ 2) hcont_sq_tu
  have hint_modD_sq : IntervalIntegrable (fun t : ℝ => (modD A c N t) ^ (2 : ℕ))
      volume (-Real.pi) Real.pi := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le (by linarith [Real.pi_pos])]
  have hmod_le_int : (∫ t in (-Real.pi)..Real.pi, (modD A c N t) ^ (2 : ℕ)) ≤
      2 * (∫ t in (-Real.pi)..Real.pi, ‖genD A c (zParam N 1 t)‖ ^ (2 : ℕ)) +
        2 * (∫ u in (1 : ℝ)..2, ∫ t in (-Real.pi)..Real.pi,
          ‖genDDeriv A c N u t‖ ^ (2 : ℕ)) := by
    have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      hint_modD_sq ((hint_D1_sq.const_mul 2).add (hint_int_sq.const_mul 2)) fun t _ => by
        unfold modD
        have hcs := hcs_12 t
        nlinarith [sq_nonneg (‖genD A c (zParam N 1 t)‖ - ∫ u in (1 : ℝ)..2, ‖genDDeriv A c N u t‖)]
    rw [intervalIntegral.integral_add (hint_D1_sq.const_mul 2) (hint_int_sq.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      MeasureTheory.intervalIntegral_intervalIntegral_swap hint_prod] at hmono
    exact hmono
  -- Parseval on `D(z_1(t))`
  have hparseval_D1 : (∫ t in (-Real.pi)..Real.pi, ‖genD A c (zParam N 1 t)‖ ^ (2 : ℕ)) =
      2 * Real.pi * ∑' n : ℕ, (tripleError A c n) ^ (2 : ℕ) * Real.exp (-2 * (n : ℝ) / N) := by
    let γ : ℕ → ℝ := fun n => tripleError A c n * Real.exp (-(n : ℝ) / N)
    have hγ : Summable (fun n => |γ n|) := by
      have hs := summable_norm_genD A c (norm_zParam_lt_one hN zero_lt_one 0)
      refine hs.congr fun n => ?_
      dsimp [γ]
      rw [norm_mul, norm_pow, norm_zParam, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
      congr 2; ring
    have heq : (fun t : ℝ => ‖genD A c (zParam N 1 t)‖ ^ (2 : ℕ)) =
        fun t : ℝ => ‖∑' n : ℕ, (γ n : ℂ) * expPhase n t‖ ^ (2 : ℕ) := by
      ext t; congr 2; unfold genD; congr 1; ext n
      rw [zParam_pow]
      dsimp [γ]
      rw [show -1 * (n : ℝ) / N = -(n : ℝ) / N by ring]
      push_cast
      ring
    rw [heq, integral_norm_sq_tsum_expPhase hγ]
    congr 1; congr 1; ext n
    dsimp [γ]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  -- Parseval on `∂_u D(z_u(t))` for each `u ∈ [1, 2]`
  have hs2 : Summable (fun n : ℕ =>
      (tripleError A c n) ^ (2 : ℕ) * ((n : ℝ) / N) ^ (2 : ℕ) *
        Real.exp (-2 * (n : ℝ) / N)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      ((summable_weightedEnergy A c hN).mul_left 4)
    have hbound := one_add_sq_mul_exp_neg_le (div_nonneg (Nat.cast_nonneg n) hN.le)
    have hexp_split : Real.exp (-2 * (n : ℝ) / N) =
        Real.exp (-((n : ℝ) / N)) * Real.exp (-(n : ℝ) / N) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    have hle : ((n : ℝ) / N) ^ (2 : ℕ) * Real.exp (-((n : ℝ) / N)) ≤ 4 := by
      nlinarith [Real.exp_nonneg (-((n : ℝ) / N))]
    calc (tripleError A c n) ^ (2 : ℕ) * ((n : ℝ) / N) ^ (2 : ℕ) *
          (Real.exp (-((n : ℝ) / N)) * Real.exp (-(n : ℝ) / N))
        = (((n : ℝ) / N) ^ (2 : ℕ) * Real.exp (-((n : ℝ) / N))) *
            ((tripleError A c n) ^ (2 : ℕ) * Real.exp (-(n : ℝ) / N)) := by ring
      _ ≤ 4 * ((tripleError A c n) ^ (2 : ℕ) * Real.exp (-(n : ℝ) / N)) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
  have hparseval_D' : ∀ u ∈ Set.Icc (1 : ℝ) 2,
      (∫ t in (-Real.pi)..Real.pi, ‖genDDeriv A c N u t‖ ^ (2 : ℕ)) ≤
        2 * Real.pi * ∑' n : ℕ, (tripleError A c n) ^ (2 : ℕ) * ((n : ℝ) / N) ^ (2 : ℕ) *
          Real.exp (-2 * (n : ℝ) / N) := by
    intro u hu
    let γ : ℕ → ℝ := fun n => tripleError A c n * (-(n : ℝ) / N) * Real.exp (-u * (n : ℝ) / N)
    have hγ : Summable (fun n => |γ n|) := by
      set r : ℝ := Real.exp (-1 / N)
      have hr0 : 0 ≤ r := Real.exp_nonneg _
      have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hN)
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
        ((summable_succ_pow_mul_geometric 5 hr0 hr1).mul_left ((1 + |c|) / N))
      dsimp [γ]
      have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
      have hN_abs : |N| = N := abs_of_pos hN
      have hexp_abs : |Real.exp (-u * (n : ℝ) / N)| = Real.exp (-u * (n : ℝ) / N) :=
        abs_of_pos (Real.exp_pos _)
      rw [abs_mul, abs_mul, abs_div, abs_neg, hn_abs, hN_abs, hexp_abs]
      have herr := abs_tripleError_le A c n
      have hexp : Real.exp (-u * (n : ℝ) / N) ≤ r ^ n := by
        dsimp [r]; rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have h1 : -u * (n : ℝ) ≤ -(n : ℝ) := by nlinarith [hu.1, Nat.cast_nonneg (α := ℝ) n]
        rw [show (n : ℝ) * (-1 / N) = -(n : ℝ) / N by ring]
        exact div_le_div_of_nonneg_right h1 hN.le
      calc |tripleError A c n| * ((n : ℝ) / N) * Real.exp (-u * (n : ℝ) / N)
          ≤ ((1 + |c|) * ((n : ℝ) + 1) ^ (4 : ℕ)) * (((n : ℝ) + 1) / N) * r ^ n := by
            refine mul_le_mul ?_ hexp (Real.exp_nonneg _) (by positivity)
            exact mul_le_mul herr (div_le_div_of_nonneg_right (by linarith) hN.le)
              (by positivity) (by positivity)
        _ = ((1 + |c|) / N) * (((n : ℝ) + 1) ^ (5 : ℕ) * r ^ n) := by ring
    have heq : (fun t : ℝ => ‖genDDeriv A c N u t‖ ^ (2 : ℕ)) =
        fun t : ℝ => ‖∑' n : ℕ, (γ n : ℂ) * expPhase n t‖ ^ (2 : ℕ) := by
      ext t; congr 2; unfold genDDeriv; congr 1; ext n
      rw [zParam_pow]; dsimp [γ]; push_cast; ring
    rw [heq, integral_norm_sq_tsum_expPhase hγ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (summable_sq_of_summable_abs hγ).tsum_le_tsum (fun n => ?_) hs2
    dsimp [γ]
    have hexp_u : (Real.exp (-u * (n : ℝ) / N)) ^ (2 : ℕ) ≤ Real.exp (-2 * (n : ℝ) / N) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      rw [show (2 : ℕ) * (-u * (n : ℝ) / N) = -2 * u * (n : ℝ) / N by push_cast; ring]
      exact div_le_div_of_nonneg_right
        (by nlinarith [hu.1, Nat.cast_nonneg (α := ℝ) n]) hN.le
    calc (tripleError A c n * (-(n : ℝ) / N) * Real.exp (-u * (n : ℝ) / N)) ^ (2 : ℕ)
        = (tripleError A c n) ^ (2 : ℕ) * ((n : ℝ) / N) ^ (2 : ℕ) *
            (Real.exp (-u * (n : ℝ) / N)) ^ (2 : ℕ) := by ring
      _ ≤ (tripleError A c n) ^ (2 : ℕ) * ((n : ℝ) / N) ^ (2 : ℕ) *
            Real.exp (-2 * (n : ℝ) / N) :=
          mul_le_mul_of_nonneg_left hexp_u (by positivity)
  have hint_inner_u : IntervalIntegrable
      (fun u : ℝ => ∫ t in (-Real.pi)..Real.pi, ‖genDDeriv A c N u t‖ ^ (2 : ℕ)) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    exact continuousOn_intervalIntegral_snd (by linarith [Real.pi_pos]) hcont_sq_ut
  have hint_u_le : (∫ u in (1 : ℝ)..2, ∫ t in (-Real.pi)..Real.pi,
        ‖genDDeriv A c N u t‖ ^ (2 : ℕ)) ≤
      2 * Real.pi * ∑' n : ℕ, (tripleError A c n) ^ (2 : ℕ) * ((n : ℝ) / N) ^ (2 : ℕ) *
        Real.exp (-2 * (n : ℝ) / N) := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2)
      hint_inner_u intervalIntegrable_const hparseval_D'
    rw [intervalIntegral.integral_const] at hmono
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hmono
  have hs1 : Summable (fun n : ℕ =>
      (tripleError A c n) ^ (2 : ℕ) * Real.exp (-2 * (n : ℝ) / N)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      (summable_weightedEnergy A c hN)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n]) hN.le
  have hsum_comb : (∑' n : ℕ, (tripleError A c n) ^ (2 : ℕ) * Real.exp (-2 * (n : ℝ) / N)) +
      (∑' n : ℕ, (tripleError A c n) ^ (2 : ℕ) * ((n : ℝ) / N) ^ (2 : ℕ) *
        Real.exp (-2 * (n : ℝ) / N)) ≤ 4 * weightedEnergy A c N := by
    unfold weightedEnergy
    rw [← hs1.tsum_add hs2, ← tsum_mul_left]
    refine (hs1.add hs2).tsum_le_tsum (fun n => ?_) ((summable_weightedEnergy A c hN).mul_left 4)
    have hbound := one_add_sq_mul_exp_neg_le (div_nonneg (Nat.cast_nonneg n) hN.le)
    have hexp_split : Real.exp (-2 * (n : ℝ) / N) =
        Real.exp (-((n : ℝ) / N)) * Real.exp (-(n : ℝ) / N) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    calc (tripleError A c n) ^ (2 : ℕ) *
            (Real.exp (-((n : ℝ) / N)) * Real.exp (-(n : ℝ) / N)) +
          (tripleError A c n) ^ (2 : ℕ) * ((n : ℝ) / N) ^ (2 : ℕ) *
            (Real.exp (-((n : ℝ) / N)) * Real.exp (-(n : ℝ) / N))
        = ((1 + ((n : ℝ) / N) ^ (2 : ℕ)) * Real.exp (-((n : ℝ) / N))) *
            ((tripleError A c n) ^ (2 : ℕ) * Real.exp (-(n : ℝ) / N)) := by ring
      _ ≤ 4 * ((tripleError A c n) ^ (2 : ℕ) * Real.exp (-(n : ℝ) / N)) :=
          mul_le_mul_of_nonneg_right hbound (by positivity)
  have hpi_le : Real.pi ≤ 4 := Real.pi_lt_four.le
  have hW_nn : 0 ≤ weightedEnergy A c N := weightedEnergy_nonneg A c N
  rw [hparseval_D1] at hmod_le_int
  have hcomb1 : (∫ t in (-Real.pi)..Real.pi, (modD A c N t) ^ (2 : ℕ)) ≤
      4 * Real.pi * ((∑' n : ℕ, (tripleError A c n) ^ (2 : ℕ) * Real.exp (-2 * (n : ℝ) / N)) +
        (∑' n : ℕ, (tripleError A c n) ^ (2 : ℕ) * ((n : ℝ) / N) ^ (2 : ℕ) *
          Real.exp (-2 * (n : ℝ) / N))) := by linarith
  have hcomb2 : 4 * Real.pi * ((∑' n : ℕ, (tripleError A c n) ^ (2 : ℕ) * Real.exp (-2 * (n : ℝ) / N)) +
        (∑' n : ℕ, (tripleError A c n) ^ (2 : ℕ) * ((n : ℝ) / N) ^ (2 : ℕ) *
          Real.exp (-2 * (n : ℝ) / N))) ≤ 4 * Real.pi * (4 * weightedEnergy A c N) :=
    mul_le_mul_of_nonneg_left hsum_comb (by linarith [Real.pi_pos])
  have hcomb3 : 4 * Real.pi * (4 * weightedEnergy A c N) ≤ 64 * weightedEnergy A c N := by
    nlinarith
  exact hcomb1.trans (hcomb2.trans hcomb3)

/-- **Claim 1**: For `4 ≤ N` and `N⁻¹ ≤ T ≤ 1`,
`∫_{-T}^T ‖deltaF A N t‖^2 dt ≤ C_up(c) * (N^(-1/3) + T^(10/3) * weightedEnergy A c N)`. -/
theorem integral_norm_sq_deltaF_le (A : Set ℕ) {c N T : ℝ} (hc : 0 < c) (hN : 4 ≤ N)
    (hTN : N⁻¹ ≤ T) (hT1 : T ≤ 1) :
    (∫ t in (-T)..T, ‖deltaF A N t‖ ^ (2 : ℕ)) ≤
      (2048 * (32 * c ^ (1 / 3 : ℝ) + 60 * c ^ (-2 / 3 : ℝ)) ^ (2 : ℕ)) *
        (N ^ (-1 / 3 : ℝ) + T ^ (10 / 3 : ℝ) * weightedEnergy A c N) := by
  have hN_pos : 0 < N := by linarith
  have hT_pos : 0 < T := lt_of_lt_of_le (inv_pos.mpr hN_pos) hTN
  have hT_pi : T ≤ Real.pi := hT1.trans (by linarith [Real.pi_gt_three])
  set C₁ : ℝ := 32 * c ^ (1 / 3 : ℝ) + 60 * c ^ (-2 / 3 : ℝ)
  have hC₁_pos : 0 < C₁ := by positivity
  have hpt : ∀ t ∈ Set.Icc (-T) T, ‖deltaF A N t‖ ^ (2 : ℕ) ≤
      (2 * C₁ ^ (2 : ℕ) * N ^ (-2 : ℝ)) * (distParam N t) ^ (-8 / 3 : ℝ) +
        (32 * C₁ ^ (2 : ℕ) * T ^ (10 / 3 : ℝ)) * (modD A c N t) ^ (2 : ℕ) := by
    intro t ht
    have habs_t : |t| ≤ T := abs_le.mpr ht
    have h1 := norm_deltaF_le A hc hN (habs_t.trans hT_pi)
    have hd_pos : 0 < distParam N t := by unfold distParam; positivity
    have hd_le_2T : distParam N t ≤ 2 * T := by unfold distParam; linarith
    have hd53 : (distParam N t) ^ (5 / 3 : ℝ) ≤ 4 * T ^ (5 / 3 : ℝ) := by
      calc (distParam N t) ^ (5 / 3 : ℝ)
          ≤ (2 * T) ^ (5 / 3 : ℝ) := Real.rpow_le_rpow hd_pos.le hd_le_2T (by norm_num)
        _ = (2 : ℝ) ^ (5 / 3 : ℝ) * T ^ (5 / 3 : ℝ) :=
            Real.mul_rpow (by norm_num) hT_pos.le
        _ ≤ (2 : ℝ) ^ (2 : ℝ) * T ^ (5 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (by positivity)
        _ = 4 * T ^ (5 / 3 : ℝ) := by norm_num
    have hM_nn : 0 ≤ modD A c N t := modD_nonneg A c N t
    have hlin : ‖deltaF A N t‖ ≤
        C₁ * N⁻¹ * (distParam N t) ^ (-4 / 3 : ℝ) +
          4 * C₁ * T ^ (5 / 3 : ℝ) * modD A c N t := by
      have hmul := mul_le_mul_of_nonneg_right hd53 hM_nn
      have hmulC := mul_le_mul_of_nonneg_left hmul hC₁_pos.le
      dsimp [C₁] at hmulC ⊢
      linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlin 2
    set X : ℝ := C₁ * N⁻¹ * (distParam N t) ^ (-4 / 3 : ℝ)
    set Y : ℝ := 4 * C₁ * T ^ (5 / 3 : ℝ) * modD A c N t
    have hXY : (X + Y) ^ (2 : ℕ) ≤ 2 * X ^ (2 : ℕ) + 2 * Y ^ (2 : ℕ) := by
      nlinarith [sq_nonneg (X - Y)]
    have hX2 : 2 * X ^ (2 : ℕ) =
        (2 * C₁ ^ (2 : ℕ) * N ^ (-2 : ℝ)) * (distParam N t) ^ (-8 / 3 : ℝ) := by
      dsimp [X]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((distParam N t) ^ _),
        ← Real.rpow_mul hd_pos.le]
      have hN2 : (N⁻¹) ^ (2 : ℕ) = N ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le,
          Real.rpow_natCast, inv_pow]
      rw [hN2]
      norm_num
      ring
    have hY2 : 2 * Y ^ (2 : ℕ) =
        (32 * C₁ ^ (2 : ℕ) * T ^ (10 / 3 : ℝ)) * (modD A c N t) ^ (2 : ℕ) := by
      dsimp [Y]
      rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast (T ^ _),
        ← Real.rpow_mul hT_pos.le]
      norm_num
      ring
    linarith
  have hint_lhs : IntervalIntegrable (fun t : ℝ => ‖deltaF A N t‖ ^ (2 : ℕ)) volume (-T) T :=
    ((continuous_norm.comp (continuous_deltaF A hN_pos)).pow 2).intervalIntegrable _ _
  have hcont_dist : Continuous (fun t : ℝ => (distParam N t) ^ (-8 / 3 : ℝ)) := by
    unfold distParam
    refine Continuous.rpow_const (continuous_const.add continuous_abs) fun t => Or.inl ?_
    positivity
  have hint_dist : IntervalIntegrable (fun t : ℝ => (distParam N t) ^ (-8 / 3 : ℝ))
      volume (-T) T := hcont_dist.intervalIntegrable _ _
  have hint_mod_T : IntervalIntegrable (fun t : ℝ => (modD A c N t) ^ (2 : ℕ)) volume (-T) T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    exact (continuous_pow 2).comp_continuousOn (continuousOn_modD A c hN_pos (-T) T)
  let A₁ : ℝ := 2 * C₁ ^ (2 : ℕ) * N ^ (-2 : ℝ)
  let A₂ : ℝ := 32 * C₁ ^ (2 : ℕ) * T ^ (10 / 3 : ℝ)
  have hint_mono := intervalIntegral.integral_mono_on (by linarith) hint_lhs
    ((hint_dist.const_mul A₁).add (hint_mod_T.const_mul A₂)) hpt
  rw [intervalIntegral.integral_add (hint_dist.const_mul A₁) (hint_mod_T.const_mul A₂),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_mono
  -- Bound `∫_{-T}^T (distParam N t)^(-8/3) dt ≤ 2 * N^(5/3)`
  have hint_dist_le : (∫ t in (-T)..T, (distParam N t) ^ (-8 / 3 : ℝ)) ≤ 2 * N ^ (5 / 3 : ℝ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_dist.intervalIntegrable (μ := volume) (-T) 0)
      (hcont_dist.intervalIntegrable (μ := volume) 0 T)]
    have hneg : (∫ t in (-T)..(0 : ℝ), (distParam N t) ^ (-8 / 3 : ℝ)) =
        ∫ t in (0 : ℝ)..T, (distParam N t) ^ (-8 / 3 : ℝ) := by
      have hcomp := intervalIntegral.integral_comp_neg (a := -T) (b := 0)
        (fun t : ℝ => (distParam N t) ^ (-8 / 3 : ℝ))
      unfold distParam at hcomp ⊢
      simp only [neg_zero, neg_neg, abs_neg] at hcomp
      exact hcomp
    have hpos : (∫ t in (0 : ℝ)..T, (distParam N t) ^ (-8 / 3 : ℝ)) =
        ∫ t in (0 : ℝ)..T, (N⁻¹ + t) ^ (-8 / 3 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hT_pos.le] at ht
      unfold distParam; rw [abs_of_nonneg ht.1]
    rw [hneg, hpos, ← two_mul]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x : ℝ => (-3 / 5 : ℝ) * (N⁻¹ + x) ^ (-5 / 3 : ℝ))
          ((N⁻¹ + t) ^ (-8 / 3 : ℝ)) t := by
      intro t ht
      rw [Set.uIcc_of_le hT_pos.le] at ht
      have hpos_x : N⁻¹ + t ≠ 0 := (add_pos_of_pos_of_nonneg (inv_pos.mpr hN_pos) ht.1).ne'
      have hlin : HasDerivAt (fun x : ℝ => N⁻¹ + x) (0 + 1) t :=
        (hasDerivAt_const t N⁻¹).add (hasDerivAt_id' t)
      have hrp := (hlin.rpow_const (p := (-5 / 3 : ℝ)) (Or.inl hpos_x)).const_mul (-3 / 5 : ℝ)
      exact hrp.congr_deriv (by rw [show (-8 / 3 : ℝ) = -5 / 3 - 1 by norm_num]; ring)
    have hint_0T : IntervalIntegrable (fun t : ℝ => (N⁻¹ + t) ^ (-8 / 3 : ℝ)) volume 0 T := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hT_pos.le]
      refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun t ht => Or.inl ?_
      have : 0 < N⁻¹ + t := add_pos_of_pos_of_nonneg (inv_pos.mpr hN_pos) ht.1
      exact this.ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_0T]
    have h1 : (N⁻¹ + 0) ^ (-5 / 3 : ℝ) = N ^ (5 / 3 : ℝ) := by
      rw [add_zero, inv_eq_one_div, Real.div_rpow zero_le_one hN_pos.le, Real.one_rpow,
        one_div, ← Real.rpow_neg hN_pos.le]
      norm_num
    have h2 : 0 ≤ (N⁻¹ + T) ^ (-5 / 3 : ℝ) := by positivity
    rw [h1]
    linarith [Real.rpow_nonneg hN_pos.le (5 / 3 : ℝ)]
  -- Bound `∫_{-T}^T (modD t)^2 dt ≤ ∫_{-π}^π (modD t)^2 dt ≤ 64 * weightedEnergy`
  have hint_mod_pi : IntervalIntegrable (fun t : ℝ => (modD A c N t) ^ (2 : ℕ))
      volume (-Real.pi) Real.pi := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
    exact (continuous_pow 2).comp_continuousOn (continuousOn_modD A c hN_pos (-Real.pi) Real.pi)
  have hint_mod_le : (∫ t in (-T)..T, (modD A c N t) ^ (2 : ℕ)) ≤ 64 * weightedEnergy A c N := by
    have hsub := intervalIntegral.integral_mono_interval (a := -T) (b := T)
      (c := -Real.pi) (d := Real.pi) (by linarith) (by linarith) hT_pi
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hint_mod_pi
    exact hsub.trans (integral_modD_sq_le A c hN_pos)
  have hterm1 : A₁ * (∫ t in (-T)..T, (distParam N t) ^ (-8 / 3 : ℝ)) ≤
      4 * C₁ ^ (2 : ℕ) * N ^ (-1 / 3 : ℝ) := by
    have hA1_nn : 0 ≤ A₁ := by dsimp [A₁]; positivity
    have hm := mul_le_mul_of_nonneg_left hint_dist_le hA1_nn
    have hexp : A₁ * (2 * N ^ (5 / 3 : ℝ)) = 4 * C₁ ^ (2 : ℕ) * N ^ (-1 / 3 : ℝ) := by
      dsimp [A₁]
      calc 2 * C₁ ^ (2 : ℕ) * N ^ (-2 : ℝ) * (2 * N ^ (5 / 3 : ℝ))
          = 4 * C₁ ^ (2 : ℕ) * (N ^ (-2 : ℝ) * N ^ (5 / 3 : ℝ)) := by ring
        _ = 4 * C₁ ^ (2 : ℕ) * N ^ (-1 / 3 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    linarith
  have hterm2 : A₂ * (∫ t in (-T)..T, (modD A c N t) ^ (2 : ℕ)) ≤
      2048 * C₁ ^ (2 : ℕ) * T ^ (10 / 3 : ℝ) * weightedEnergy A c N := by
    have hA2_nn : 0 ≤ A₂ := by dsimp [A₂]; positivity
    have hm := mul_le_mul_of_nonneg_left hint_mod_le hA2_nn
    dsimp [A₂] at hm
    linarith
  have hN13_nn : 0 ≤ C₁ ^ (2 : ℕ) * N ^ (-1 / 3 : ℝ) := by positivity
  linarith

/-! ### Claim 2: Real-Axis Second Difference and Weighted Energy `N^(17/9)` Lower Bound -/

/-- Numerical convexity constant `2^(-1/3) - 2 * 3^(-1/3) + 4^(-1/3) > 3 / 100`. -/
lemma three_cube_root_convex_pos :
    (3 / 100 : ℝ) <
      (999 / 1000) * (2 : ℝ) ^ (-1 / 3 : ℝ) -
        2 * (1001 / 1000) * (3 : ℝ) ^ (-1 / 3 : ℝ) +
        (999 / 1000) * (4 : ℝ) ^ (-1 / 3 : ℝ) := by
  have h2 : (793 / 1000 : ℝ) ≤ (2 : ℝ) ^ (-1 / 3 : ℝ) := by
    have hc : ((793 / 1000 : ℝ)) ^ (3 : ℕ) ≤ ((2 : ℝ) ^ (-1 / 3 : ℝ)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      norm_num
    exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 3 ≠ 0)).mp hc
  have h3 : (3 : ℝ) ^ (-1 / 3 : ℝ) ≤ 694 / 1000 := by
    have hc : ((3 : ℝ) ^ (-1 / 3 : ℝ)) ^ (3 : ℕ) ≤ (694 / 1000 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 3 ≠ 0)).mp hc
  have h4 : (629 / 1000 : ℝ) ≤ (4 : ℝ) ^ (-1 / 3 : ℝ) := by
    have hc : ((629 / 1000 : ℝ)) ^ (3 : ℕ) ≤ ((4 : ℝ) ^ (-1 / 3 : ℝ)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((4 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      norm_num
    exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 3 ≠ 0)).mp hc
  linarith

lemma realGenF_nonneg (A : Set ℕ) {r : ℝ} (hr0 : 0 ≤ r) : 0 ≤ realGenF A r :=
  tsum_nonneg fun _ => by positivity

lemma summable_realGenF (A : Set ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ((Set.indicatorOne A n : ℕ) : ℝ) * r ^ n) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (summable_geometric_of_lt_one hr0 hr1)
  have hind : ((Set.indicatorOne A n : ℕ) : ℝ) ≤ 1 := by exact_mod_cast indicatorOne_nat_le_one A n
  calc ((Set.indicatorOne A n : ℕ) : ℝ) * r ^ n ≤ 1 * r ^ n :=
        mul_le_mul_of_nonneg_right hind (pow_nonneg hr0 n)
    _ = r ^ n := one_mul _

lemma genF_ofReal (A : Set ℕ) {r : ℝ} (_hr0 : 0 ≤ r) (_hr1 : r < 1) :
    genF A (r : ℂ) = (realGenF A r : ℂ) := by
  unfold genF realGenF
  rw [Complex.ofReal_tsum]
  congr 1; ext n
  push_cast; rfl

/-- Two-sided estimate on `realGenF A (exp (-j / N))` when `weightedEnergy A c N ≤ N ^ (17 / 9)`. -/
lemma realGenF_exp_bounds (A : Set ℕ) {c N j : ℝ} (hc : 0 < c)
    (hN_4000 : 4000 ≤ N) (hN_c : (32000 / c) ^ (9 / 5 : ℝ) ≤ N)
    (hW : weightedEnergy A c N ≤ N ^ (17 / 9 : ℝ))
    (hj2 : 2 ≤ j) (hj4 : j ≤ 4) :
    (999 / 1000) * (c * N) ^ (1 / 3 : ℝ) * j ^ (-1 / 3 : ℝ) ≤
        realGenF A (Real.exp (-j / N)) ∧
      realGenF A (Real.exp (-j / N)) ≤
        (1001 / 1000) * (c * N) ^ (1 / 3 : ℝ) * j ^ (-1 / 3 : ℝ) := by
  have hN_pos : 0 < N := by linarith
  have hj_pos : 0 < j := by linarith
  set r : ℝ := Real.exp (-j / N)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hN_pos)
  have hr_norm : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  have hcube_c := congrArg Complex.re (genF_cube_eq A c hr_norm)
  rw [genF_ofReal A hr0 hr1, ← Complex.ofReal_pow, Complex.ofReal_re] at hcube_c
  have hrhs_re : Complex.re ((c : ℂ) * (r : ℂ) / (1 - (r : ℂ)) +
        (1 - (r : ℂ)) * genD A c (r : ℂ)) =
      c * (r / (1 - r)) + (1 - r) * Complex.re (genD A c (r : ℂ)) := by
    have h1 : (c : ℂ) * (r : ℂ) / (1 - (r : ℂ)) = ((c * (r / (1 - r)) : ℝ) : ℂ) := by
      push_cast; ring
    have h2 : (1 - (r : ℂ)) = ((1 - r : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [hrhs_re] at hcube_c
  -- Bound `‖genD A c (r : ℂ)‖ ≤ 2 * N^(13/9)` via AM-GM with `λ = N^(4/9)`
  set lam : ℝ := N ^ (4 / 9 : ℝ)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hN_pos _
  set q : ℝ := Real.exp (-1 / N)
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hN_pos)
  have h1q_ge : 1 / (2 * N) ≤ 1 - q := by
    have hup := Real.add_one_le_exp (1 / N)
    have hprod : q * Real.exp (1 / N) = 1 := by
      dsimp [q]; rw [← Real.exp_add, show -1 / N + 1 / N = 0 by ring, Real.exp_zero]
    have hmul : q * (1 + 1 / N) ≤ 1 := by
      calc q * (1 + 1 / N) ≤ q * Real.exp (1 / N) :=
            mul_le_mul_of_nonneg_left (by linarith) hq0
        _ = 1 := hprod
    rw [div_le_iff₀ (by positivity : 0 < 2 * N)]
    have hmulN := mul_le_mul_of_nonneg_right hmul hN_pos.le
    have hcancel : (1 / N) * N = 1 := div_mul_cancel₀ 1 hN_pos.ne'
    nlinarith
  have hinv_q : (1 - q)⁻¹ ≤ 2 * N := by
    rw [inv_le_comm₀ (sub_pos.mpr hq1) (by positivity)]
    simpa [one_div, mul_inv_rev] using h1q_ge
  have hD_norm : ‖genD A c (r : ℂ)‖ ≤ 2 * N ^ (13 / 9 : ℝ) := by
    have hs_norm := summable_norm_genD A c hr_norm
    have hterm : ∀ n : ℕ, ‖(tripleError A c n : ℂ) * (r : ℂ) ^ n‖ ≤
        (1 / (2 * lam)) * ((tripleError A c n) ^ (2 : ℕ) * Real.exp (-(n : ℝ) / N)) +
          (lam / 2) * q ^ n := by
      intro n
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
      set u_n : ℝ := |tripleError A c n| * Real.exp (-(n : ℝ) / (2 * N))
      set v_n : ℝ := Real.exp (-(2 * j - 1) * (n : ℝ) / (2 * N))
      have huv : |tripleError A c n| * r ^ n = u_n * v_n := by
        dsimp [u_n, v_n, r]
        rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        congr 2; ring
      have hu2 : u_n ^ (2 : ℕ) = (tripleError A c n) ^ (2 : ℕ) * Real.exp (-(n : ℝ) / N) := by
        dsimp [u_n]
        rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      have hv2 : v_n ^ (2 : ℕ) ≤ q ^ n := by
        dsimp [v_n, q]
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have h1 : (2 : ℕ) * (-(2 * j - 1) * (n : ℝ) / (2 * N)) = -(2 * j - 1) * (n : ℝ) / N := by
          push_cast; field_simp [hN_pos.ne']
        have h2 : (n : ℝ) * (-1 / N) = -(n : ℝ) / N := by ring
        rw [h1, h2]
        exact div_le_div_of_nonneg_right
          (by nlinarith [hj2, Nat.cast_nonneg (α := ℝ) n]) hN_pos.le
      have hamgm : u_n * v_n ≤ (1 / (2 * lam)) * u_n ^ (2 : ℕ) + (lam / 2) * v_n ^ (2 : ℕ) := by
        have hsq : 0 ≤ (u_n - lam * v_n) ^ (2 : ℕ) := sq_nonneg _
        have hdiv := div_nonneg hsq (by positivity : 0 ≤ 2 * lam)
        have hident : (1 / (2 * lam)) * u_n ^ (2 : ℕ) + (lam / 2) * v_n ^ (2 : ℕ) - u_n * v_n =
            (u_n - lam * v_n) ^ (2 : ℕ) / (2 * lam) := by
          field_simp [hlam_pos.ne']; ring
        linarith
      rw [huv]
      calc u_n * v_n ≤ (1 / (2 * lam)) * u_n ^ (2 : ℕ) + (lam / 2) * v_n ^ (2 : ℕ) := hamgm
        _ ≤ (1 / (2 * lam)) * ((tripleError A c n) ^ (2 : ℕ) * Real.exp (-(n : ℝ) / N)) +
              (lam / 2) * q ^ n := by
            rw [hu2]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hv2 (by positivity))
    have hs_W := summable_weightedEnergy A c hN_pos
    have hs_q := summable_geometric_of_lt_one hq0 hq1
    have htsum := (norm_tsum_le_tsum_norm hs_norm).trans
      (hs_norm.tsum_le_tsum hterm ((hs_W.mul_left _).add (hs_q.mul_left _)))
    rw [(hs_W.mul_left _).tsum_add (hs_q.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one hq0 hq1] at htsum
    have hp1 : (1 / (2 * lam)) * weightedEnergy A c N ≤ (1 / 2) * N ^ (13 / 9 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 1 / (2 * lam))
      have he : (1 / (2 * lam)) * N ^ (17 / 9 : ℝ) = (1 / 2) * N ^ (13 / 9 : ℝ) := by
        dsimp [lam]
        rw [one_div, mul_inv_rev, ← Real.rpow_neg hN_pos.le]
        calc (N ^ (-(4 / 9 : ℝ)) * 2⁻¹) * N ^ (17 / 9 : ℝ)
            = (1 / 2) * (N ^ (-(4 / 9 : ℝ)) * N ^ (17 / 9 : ℝ)) := by ring
          _ = (1 / 2) * N ^ (13 / 9 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
      unfold weightedEnergy at hm ⊢
      linarith
    have hp2 : (lam / 2) * (1 - q)⁻¹ ≤ N ^ (13 / 9 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hinv_q (by positivity : 0 ≤ lam / 2)
      have he : (lam / 2) * (2 * N) = N ^ (13 / 9 : ℝ) := by
        dsimp [lam]
        calc (N ^ (4 / 9 : ℝ) / 2) * (2 * N)
            = N ^ (4 / 9 : ℝ) * N ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
          _ = N ^ (13 / 9 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
      linarith
    have hN13_nn : 0 ≤ N ^ (13 / 9 : ℝ) := by positivity
    unfold weightedEnergy at hp1
    unfold genD
    linarith
  have h1r_le : 1 - r ≤ 4 / N := by
    have hexp_ge : 1 - j / N ≤ r := by
      dsimp [r]; rw [neg_div]; linarith [Real.add_one_le_exp (-(j / N))]
    have hjN : j / N ≤ 4 / N := div_le_div_of_nonneg_right hj4 hN_pos.le
    linarith
  have herr_abs : |(1 - r) * Complex.re (genD A c (r : ℂ))| ≤ 8 * N ^ (4 / 9 : ℝ) := by
    rw [abs_mul, abs_of_pos (sub_pos.mpr hr1)]
    have hre_le : |Complex.re (genD A c (r : ℂ))| ≤ 2 * N ^ (13 / 9 : ℝ) :=
      (Complex.abs_re_le_norm _).trans hD_norm
    calc (1 - r) * |Complex.re (genD A c (r : ℂ))|
        ≤ (4 / N) * (2 * N ^ (13 / 9 : ℝ)) :=
          mul_le_mul h1r_le hre_le (abs_nonneg _) (by positivity)
      _ = 8 * (N ^ (-1 : ℝ) * N ^ (13 / 9 : ℝ)) := by rw [Real.rpow_neg_one]; ring
      _ = 8 * N ^ (4 / 9 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
  -- Main term bounds from `exp_neg_div_one_sub_bounds` at `x = j / N`
  have hx0 : 0 < j / N := div_pos hj_pos hN_pos
  have hx1 : j / N < 1 := by rw [div_lt_one hN_pos]; linarith
  obtain ⟨hmain_low, hmain_up⟩ := exp_neg_div_one_sub_bounds hx0 hx1
  have hr_eq_x : Real.exp (-(j / N)) = r := by dsimp [r]; rw [neg_div]
  rw [hr_eq_x, one_div_div] at hmain_low hmain_up
  have hmain_c_low : c * N / j - c ≤ c * (r / (1 - r)) := by
    have hm := mul_le_mul_of_nonneg_left hmain_low hc.le
    linarith [show c * (N / j - 1) = c * N / j - c by ring]
  have hmain_c_up : c * (r / (1 - r)) ≤ c * N / j := by
    have hm := mul_le_mul_of_nonneg_left hmain_up hc.le
    linarith [show c * (N / j) = c * N / j by ring]
  -- Threshold inequalities ensuring `c + 8 * N^(4/9) ≤ (2 / 1000) * (c * N / j)`
  have hc_small : c ≤ c * N / 4000 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  have hN49_small : 8 * N ^ (4 / 9 : ℝ) ≤ c * N / 4000 := by
    have h59 : 32000 / c ≤ N ^ (5 / 9 : ℝ) := by
      have hp := Real.rpow_le_rpow (by positivity) hN_c (by norm_num : (0 : ℝ) ≤ 5 / 9)
      rw [← Real.rpow_mul (by positivity)] at hp
      norm_num at hp
      exact hp
    have hmul := mul_le_mul_of_nonneg_right h59 (by positivity : 0 ≤ (c / 4000) * N ^ (4 / 9 : ℝ))
    have hlhs : (32000 / c) * ((c / 4000) * N ^ (4 / 9 : ℝ)) = 8 * N ^ (4 / 9 : ℝ) := by
      field_simp [hc.ne']; ring
    have hrhs : N ^ (5 / 9 : ℝ) * ((c / 4000) * N ^ (4 / 9 : ℝ)) = c * N / 4000 := by
      calc N ^ (5 / 9 : ℝ) * ((c / 4000) * N ^ (4 / 9 : ℝ))
          = (c / 4000) * (N ^ (5 / 9 : ℝ) * N ^ (4 / 9 : ℝ)) := by ring
        _ = (c / 4000) * N ^ (1 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
        _ = c * N / 4000 := by rw [Real.rpow_one]; ring
    linarith
  have hpert : c + 8 * N ^ (4 / 9 : ℝ) ≤ (2 / 1000) * (c * N / j) := by
    have hj_div : c * N / 4 ≤ c * N / j :=
      div_le_div_of_nonneg_left (by positivity) hj_pos hj4
    linarith
  have herr_bounds := abs_le.mp herr_abs
  have hF_nn : 0 ≤ realGenF A r := realGenF_nonneg A hr0
  constructor
  · have hcube_ge : ((999 / 1000) * (c * N) ^ (1 / 3 : ℝ) * j ^ (-1 / 3 : ℝ)) ^ (3 : ℕ) ≤
        (realGenF A r) ^ (3 : ℕ) := by
      have hlhs : ((999 / 1000) * (c * N) ^ (1 / 3 : ℝ) * j ^ (-1 / 3 : ℝ)) ^ (3 : ℕ) =
          (999 / 1000 : ℝ) ^ (3 : ℕ) * (c * N / j) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((c * N) ^ _), ← Real.rpow_natCast (j ^ _),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul hj_pos.le]
        norm_num
        rw [Real.rpow_neg_one]; ring
      rw [hlhs, hcube_c]
      have hnum : (999 / 1000 : ℝ) ^ (3 : ℕ) ≤ 1 - 2 / 1000 := by norm_num
      have h1 : (999 / 1000 : ℝ) ^ (3 : ℕ) * (c * N / j) ≤ (1 - 2 / 1000) * (c * N / j) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
      linarith [herr_bounds.1]
    exact (pow_le_pow_iff_left₀ (by positivity) hF_nn (by decide : 3 ≠ 0)).mp hcube_ge
  · have hcube_le : (realGenF A r) ^ (3 : ℕ) ≤
        ((1001 / 1000) * (c * N) ^ (1 / 3 : ℝ) * j ^ (-1 / 3 : ℝ)) ^ (3 : ℕ) := by
      have hrhs : ((1001 / 1000) * (c * N) ^ (1 / 3 : ℝ) * j ^ (-1 / 3 : ℝ)) ^ (3 : ℕ) =
          (1001 / 1000 : ℝ) ^ (3 : ℕ) * (c * N / j) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((c * N) ^ _), ← Real.rpow_natCast (j ^ _),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul hj_pos.le]
        norm_num
        rw [Real.rpow_neg_one]; ring
      rw [hrhs, hcube_c]
      have hnum : 1 + 2 / 1000 ≤ (1001 / 1000 : ℝ) ^ (3 : ℕ) := by norm_num
      have h1 : (1 + 2 / 1000) * (c * N / j) ≤ (1001 / 1000 : ℝ) ^ (3 : ℕ) * (c * N / j) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
      have hc_nn : 0 ≤ c := hc.le
      linarith [herr_bounds.2]
    exact (pow_le_pow_iff_left₀ hF_nn (by positivity) (by decide : 3 ≠ 0)).mp hcube_le

/-- **Claim 2 (Weighted Mean-Square Lower Bound)**: for every `A : Set ℕ` and `c > 0`,
there exist `c_low > 0` and `N₀ ≥ 4` such that `c_low * N ^ (17 / 9 : ℝ) ≤ weightedEnergy A c N`
for all `N ≥ N₀`. -/
theorem exists_weightedEnergy_lower (A : Set ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ c_low > 0, ∃ N₀ : ℝ, 4 ≤ N₀ ∧
      ∀ N : ℝ, N₀ ≤ N → c_low * N ^ (17 / 9 : ℝ) ≤ weightedEnergy A c N := by
  let C_up : ℝ := 2048 * (32 * c ^ (1 / 3 : ℝ) + 60 * c ^ (-2 / 3 : ℝ)) ^ (2 : ℕ)
  have hC_up_pos : 0 < C_up := by positivity
  let B : ℝ := 200 * C_up / (3 * c ^ (1 / 3 : ℝ))
  have hB_pos : 0 < B := by positivity
  let N₀ : ℝ := max 4000 (max ((32000 / c) ^ (9 / 5 : ℝ))
    (max (B ^ (3 / 2 : ℝ)) ((B⁻¹) ^ (3 : ℝ))))
  let c_low : ℝ := min 1 (B ^ (-10 / 3 : ℝ))
  refine ⟨c_low, lt_min zero_lt_one (by positivity), N₀,
    le_trans (by norm_num) (le_max_left _ _), fun N hN => ?_⟩
  have hN_4000 : 4000 ≤ N := (le_max_left _ _).trans hN
  have hN_4 : 4 ≤ N := le_trans (by norm_num) hN_4000
  have hN_pos : 0 < N := by linarith
  have hN_sub1 : max ((32000 / c) ^ (9 / 5 : ℝ)) (max (B ^ (3 / 2 : ℝ)) ((B⁻¹) ^ (3 : ℝ))) ≤ N :=
    (le_max_right _ _).trans hN
  have hN_c : (32000 / c) ^ (9 / 5 : ℝ) ≤ N := (le_max_left _ _).trans hN_sub1
  have hN_sub2 : max (B ^ (3 / 2 : ℝ)) ((B⁻¹) ^ (3 : ℝ)) ≤ N := (le_max_right _ _).trans hN_sub1
  have hN_B1 : B ^ (3 / 2 : ℝ) ≤ N := (le_max_left _ _).trans hN_sub2
  have hN_B2 : (B⁻¹) ^ (3 : ℝ) ≤ N := (le_max_right _ _).trans hN_sub2
  by_cases hW_big : N ^ (17 / 9 : ℝ) ≤ weightedEnergy A c N
  · calc c_low * N ^ (17 / 9 : ℝ)
        ≤ 1 * N ^ (17 / 9 : ℝ) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = N ^ (17 / 9 : ℝ) := one_mul _
      _ ≤ weightedEnergy A c N := hW_big
  · push Not at hW_big
    obtain ⟨hF2_low, _⟩ := realGenF_exp_bounds A hc hN_4000 hN_c hW_big.le
      (j := 2) (by norm_num) (by norm_num)
    obtain ⟨_, hF3_up⟩ := realGenF_exp_bounds A hc hN_4000 hN_c hW_big.le
      (j := 3) (by norm_num) (by norm_num)
    obtain ⟨hF4_low, _⟩ := realGenF_exp_bounds A hc hN_4000 hN_c hW_big.le
      (j := 4) (by norm_num) (by norm_num)
    -- Apply Fejér tent lower bound to `b n = 1_A(n) * (exp(-n/N) - exp(-2n/N))`
    let b : ℕ → ℝ := fun n =>
      ((Set.indicatorOne A n : ℕ) : ℝ) *
        (Real.exp (-(n : ℝ) / N) - Real.exp (-2 * (n : ℝ) / N))
    have hb_nn : ∀ n : ℕ, 0 ≤ b n := by
      intro n
      dsimp [b]
      refine mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_))
      exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n]) hN_pos.le
    have hr1_lt : Real.exp (-1 / N) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hN_pos)
    have hr2_lt : Real.exp (-2 / N) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hN_pos)
    have hr3_lt : Real.exp (-3 / N) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hN_pos)
    have hr4_lt : Real.exp (-4 / N) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hN_pos)
    have hs_F1 := summable_realGenF A (Real.exp_nonneg _) hr1_lt
    have hs_F2 := summable_realGenF A (Real.exp_nonneg _) hr2_lt
    have hs_F3 := summable_realGenF A (Real.exp_nonneg _) hr3_lt
    have hs_F4 := summable_realGenF A (Real.exp_nonneg _) hr4_lt
    have hb_sum : Summable b := by
      refine (hs_F1.sub hs_F2).congr fun n => ?_
      dsimp [b]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      have h1 : (n : ℝ) * (-1 / N) = -(n : ℝ) / N := by ring
      have h2 : (n : ℝ) * (-2 / N) = -2 * (n : ℝ) / N := by ring
      rw [h1, h2]; ring
    have hb_sq_eq : (∑' n : ℕ, (b n) ^ (2 : ℕ)) =
        realGenF A (Real.exp (-2 / N)) - 2 * realGenF A (Real.exp (-3 / N)) +
          realGenF A (Real.exp (-4 / N)) := by
      have hterm : (fun n : ℕ => (b n) ^ (2 : ℕ)) =
          fun n : ℕ => ((Set.indicatorOne A n : ℕ) : ℝ) * (Real.exp (-2 / N)) ^ n -
            2 * (((Set.indicatorOne A n : ℕ) : ℝ) * (Real.exp (-3 / N)) ^ n) +
            ((Set.indicatorOne A n : ℕ) : ℝ) * (Real.exp (-4 / N)) ^ n := by
        ext n
        dsimp [b]
        have hind_sq : (((Set.indicatorOne A n : ℕ) : ℝ)) ^ (2 : ℕ) =
            ((Set.indicatorOne A n : ℕ) : ℝ) := by
          have hk := indicatorOne_nat_le_one A n
          have hnat : (Set.indicatorOne A n : ℕ) ^ (2 : ℕ) = Set.indicatorOne A n := by
            interval_cases (Set.indicatorOne A n : ℕ) <;> norm_num
          exact_mod_cast hnat
        have he2 : (Real.exp (-(n : ℝ) / N)) ^ (2 : ℕ) = (Real.exp (-2 / N)) ^ n := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        have he3 : Real.exp (-(n : ℝ) / N) * Real.exp (-2 * (n : ℝ) / N) =
            (Real.exp (-3 / N)) ^ n := by
          rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
        have he4 : (Real.exp (-2 * (n : ℝ) / N)) ^ (2 : ℕ) = (Real.exp (-4 / N)) ^ n := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        calc (((Set.indicatorOne A n : ℕ) : ℝ) *
                (Real.exp (-(n : ℝ) / N) - Real.exp (-2 * (n : ℝ) / N))) ^ (2 : ℕ)
            = (((Set.indicatorOne A n : ℕ) : ℝ)) ^ (2 : ℕ) *
                ((Real.exp (-(n : ℝ) / N)) ^ (2 : ℕ) -
                  2 * (Real.exp (-(n : ℝ) / N) * Real.exp (-2 * (n : ℝ) / N)) +
                  (Real.exp (-2 * (n : ℝ) / N)) ^ (2 : ℕ)) := by ring
          _ = ((Set.indicatorOne A n : ℕ) : ℝ) * (Real.exp (-2 / N)) ^ n -
                2 * (((Set.indicatorOne A n : ℕ) : ℝ) * (Real.exp (-3 / N)) ^ n) +
                ((Set.indicatorOne A n : ℕ) : ℝ) * (Real.exp (-4 / N)) ^ n := by
              rw [hind_sq, he2, he3, he4]; ring
      rw [hterm, (hs_F2.sub (hs_F3.mul_left 2)).tsum_add hs_F4,
        hs_F2.tsum_sub (hs_F3.mul_left 2), tsum_mul_left]
      rfl
    have hb_sq_low : (3 / 100) * c ^ (1 / 3 : ℝ) * N ^ (1 / 3 : ℝ) ≤
        ∑' n : ℕ, (b n) ^ (2 : ℕ) := by
      rw [hb_sq_eq]
      have hconv := three_cube_root_convex_pos
      have hmul_cN : (c * N) ^ (1 / 3 : ℝ) = c ^ (1 / 3 : ℝ) * N ^ (1 / 3 : ℝ) :=
        Real.mul_rpow hc.le hN_pos.le
      rw [hmul_cN] at hF2_low hF3_up hF4_low
      have hcN_pos : 0 < c ^ (1 / 3 : ℝ) * N ^ (1 / 3 : ℝ) := by positivity
      have hm := mul_lt_mul_of_pos_right hconv hcN_pos
      linarith
    -- Set `T = B * N^(-2/3)` and verify `N⁻¹ ≤ T ≤ 1`
    set T : ℝ := B * N ^ (-2 / 3 : ℝ)
    have hT_pos : 0 < T := by positivity
    have hT1 : T ≤ 1 := by
      have hp := Real.rpow_le_rpow (by positivity) hN_B1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [← Real.rpow_mul hB_pos.le] at hp
      norm_num at hp
      have hm := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ N ^ (-2 / 3 : ℝ))
      have he : N ^ (2 / 3 : ℝ) * N ^ (-2 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_add hN_pos]; norm_num
      rw [he] at hm
      exact hm
    have hTN : N⁻¹ ≤ T := by
      have hp := Real.rpow_le_rpow (by positivity) hN_B2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_mul (by positivity)] at hp
      norm_num at hp
      have hm := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ B * N ^ (-1 : ℝ))
      have hlhs : B * N ^ (-1 : ℝ) * B⁻¹ = N⁻¹ := by
        rw [Real.rpow_neg_one]; field_simp [hB_pos.ne']
      have hrhs : B * N ^ (-1 : ℝ) * N ^ (1 / 3 : ℝ) = T := by
        dsimp [T]
        calc B * N ^ (-1 : ℝ) * N ^ (1 / 3 : ℝ)
            = B * (N ^ (-1 : ℝ) * N ^ (1 / 3 : ℝ)) := by ring
          _ = B * N ^ (-2 / 3 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
      rw [hlhs, hrhs] at hm
      exact hm
    have hdelta_eq : ∀ t : ℝ, deltaF A N t = ∑' n : ℕ, (b n : ℂ) * expPhase n t := by
      intro t
      unfold deltaF genF
      have hs1 := summable_genF A (norm_zParam_lt_one hN_pos zero_lt_one t)
      have hs2 := summable_genF A (norm_zParam_lt_one hN_pos zero_lt_two t)
      rw [← hs1.tsum_sub hs2]
      congr 1; ext n
      rw [zParam_pow, zParam_pow]
      dsimp [b]
      rw [show -1 * (n : ℝ) / N = -(n : ℝ) / N by ring]
      push_cast
      ring
    have hfejer := fejer_lower_bound_tsum hT_pos hb_nn hb_sum
    simp_rw [← hdelta_eq] at hfejer
    have hclaim1 := integral_norm_sq_deltaF_le A hc hN_4 hTN hT1
    have hlow_T : 2 * C_up * N ^ (-1 / 3 : ℝ) ≤ T * ∑' n : ℕ, (b n) ^ (2 : ℕ) := by
      have hm := mul_le_mul_of_nonneg_left hb_sq_low hT_pos.le
      have he : T * ((3 / 100) * c ^ (1 / 3 : ℝ) * N ^ (1 / 3 : ℝ)) =
          2 * C_up * N ^ (-1 / 3 : ℝ) := by
        dsimp [T, B]
        have hc3_ne : c ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
        have hN_prod : N ^ (-2 / 3 : ℝ) * N ^ (1 / 3 : ℝ) = N ^ (-1 / 3 : ℝ) := by
          rw [← Real.rpow_add hN_pos]; norm_num
        calc (200 * C_up / (3 * c ^ (1 / 3 : ℝ)) * N ^ (-2 / 3 : ℝ)) *
              (3 / 100 * c ^ (1 / 3 : ℝ) * N ^ (1 / 3 : ℝ))
            = (200 * C_up / (3 * c ^ (1 / 3 : ℝ)) * (3 / 100 * c ^ (1 / 3 : ℝ))) *
                (N ^ (-2 / 3 : ℝ) * N ^ (1 / 3 : ℝ)) := by ring
          _ = 2 * C_up * N ^ (-1 / 3 : ℝ) := by
              rw [hN_prod]; field_simp [hc3_ne]; ring
      linarith
    have hineq : C_up * N ^ (-1 / 3 : ℝ) ≤ C_up * T ^ (10 / 3 : ℝ) * weightedEnergy A c N := by
      have : (2048 * (32 * c ^ (1 / 3 : ℝ) + 60 * c ^ (-2 / 3 : ℝ)) ^ (2 : ℕ)) = C_up := rfl
      rw [this] at hclaim1
      linarith [hlow_T.trans hfejer]
    have hT103 : T ^ (10 / 3 : ℝ) = B ^ (10 / 3 : ℝ) * N ^ (-20 / 9 : ℝ) := by
      dsimp [T]
      rw [Real.mul_rpow hB_pos.le (by positivity), ← Real.rpow_mul hN_pos.le]
      norm_num
    rw [hT103] at hineq
    have hmul := mul_le_mul_of_nonneg_left hineq
      (by positivity : 0 ≤ C_up⁻¹ * B ^ (-10 / 3 : ℝ) * N ^ (20 / 9 : ℝ))
    have hlhs : (C_up⁻¹ * B ^ (-10 / 3 : ℝ) * N ^ (20 / 9 : ℝ)) * (C_up * N ^ (-1 / 3 : ℝ)) =
        B ^ (-10 / 3 : ℝ) * N ^ (17 / 9 : ℝ) := by
      have hC_inv : C_up⁻¹ * C_up = 1 := inv_mul_cancel₀ hC_up_pos.ne'
      have hN_p : N ^ (20 / 9 : ℝ) * N ^ (-1 / 3 : ℝ) = N ^ (17 / 9 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      calc (C_up⁻¹ * B ^ (-10 / 3 : ℝ) * N ^ (20 / 9 : ℝ)) * (C_up * N ^ (-1 / 3 : ℝ))
          = (C_up⁻¹ * C_up) * B ^ (-10 / 3 : ℝ) * (N ^ (20 / 9 : ℝ) * N ^ (-1 / 3 : ℝ)) := by ring
        _ = B ^ (-10 / 3 : ℝ) * N ^ (17 / 9 : ℝ) := by rw [hC_inv, hN_p, one_mul]
    have hrhs : (C_up⁻¹ * B ^ (-10 / 3 : ℝ) * N ^ (20 / 9 : ℝ)) *
          (C_up * (B ^ (10 / 3 : ℝ) * N ^ (-20 / 9 : ℝ)) * weightedEnergy A c N) =
        weightedEnergy A c N := by
      have hC_inv : C_up⁻¹ * C_up = 1 := inv_mul_cancel₀ hC_up_pos.ne'
      have hB_inv : B ^ (-10 / 3 : ℝ) * B ^ (10 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_add hB_pos]; norm_num
      have hN_inv : N ^ (20 / 9 : ℝ) * N ^ (-20 / 9 : ℝ) = 1 := by
        rw [← Real.rpow_add hN_pos]; norm_num
      calc (C_up⁻¹ * B ^ (-10 / 3 : ℝ) * N ^ (20 / 9 : ℝ)) *
            (C_up * (B ^ (10 / 3 : ℝ) * N ^ (-20 / 9 : ℝ)) * weightedEnergy A c N)
          = (C_up⁻¹ * C_up) * (B ^ (-10 / 3 : ℝ) * B ^ (10 / 3 : ℝ)) *
              (N ^ (20 / 9 : ℝ) * N ^ (-20 / 9 : ℝ)) * weightedEnergy A c N := by ring
        _ = weightedEnergy A c N := by rw [hC_inv, hB_inv, hN_inv, one_mul, one_mul, one_mul]
    rw [hlhs, hrhs] at hmul
    calc c_low * N ^ (17 / 9 : ℝ)
        ≤ B ^ (-10 / 3 : ℝ) * N ^ (17 / 9 : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ weightedEnergy A c N := hmul

end JSP000626
