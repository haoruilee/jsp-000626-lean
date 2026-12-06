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
# Exponential Phase Orthogonality, Parseval Identity, and Fejér Tent Positivity

Self-contained harmonic-analysis lemmas on `[−π, π]` and `[−T, T]` for `JSP-000626`:
* `expPhase n t = exp (I * n * t)` and orthogonality `∫_{-π}^π expPhase m t * conj (expPhase n t) dt`.
* `integral_norm_sq_tsum_expPhase`: Parseval identity `∫_{-π}^π ‖∑' n, γ n * expPhase n t‖^2 dt =
  2 * π * ∑' n, (γ n)^2` for absolutely summable real coefficients `γ`.
* `fejer_lower_bound_tsum`: Fejér tent lower bound
  `T * ∑' n, (b n)^2 ≤ ∫_{-T}^T ‖∑' n, b n * expPhase n t‖^2 dt` for nonnegative summable `b`.
-/

@[expose] public section

namespace JSP000626

open Finset Filter MeasureTheory Real
open scoped Topology

/-! ### Finite-Sum & Uniform-Limit Helpers for `intervalIntegral` -/

private lemma intervalIntegrable_finset_sum_apply {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    have h_eq : (fun t => ∑ i ∈ insert i₀ s, f i t) = fun t => f i₀ t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert hi₀
    rw [h_eq]
    exact (hf i₀ (Finset.mem_insert_self i₀ s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_apply {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    have h_eq : (fun t => ∑ i ∈ insert i₀ s, f i t) = fun t => f i₀ t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert hi₀
    have hint_s := intervalIntegrable_finset_sum_apply s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [h_eq, intervalIntegral.integral_add (hf i₀ (Finset.mem_insert_self i₀ s)) hint_s,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hi₀]

private lemma tendsto_intervalIntegral_of_tendstoUniformly {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (a b : ℝ) (hF : ∀ M, Continuous (F M)) (hunif : TendstoUniformly F g atTop) :
    Tendsto (fun M => ∫ t in a..b, F M t) atTop (𝓝 (∫ t in a..b, g t)) := by
  have hg_cont : Continuous g := hunif.continuous (Filter.Eventually.of_forall hF).frequently
  rw [Metric.tendsto_atTop]
  intro ε hε
  let L : ℝ := |b - a| + 1
  have hL_pos : 0 < L := by positivity
  rw [Metric.tendstoUniformly_iff] at hunif
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hunif (ε / (2 * L)) (by positivity))
  refine ⟨M₀, fun M hM => ?_⟩
  rw [Real.dist_eq, ← intervalIntegral.integral_sub
    ((hF M).intervalIntegrable a b) (hg_cont.intervalIntegrable a b)]
  have hpt : ∀ t ∈ Set.uIoc a b, ‖F M t - g t‖ ≤ ε / (2 * L) := fun t _ => by
    have := hM₀ M hM t
    rw [Real.dist_eq, abs_sub_comm] at this
    rw [Real.norm_eq_abs]
    exact this.le
  calc |∫ t in a..b, (F M t - g t)|
      = ‖∫ t in a..b, (F M t - g t)‖ := (Real.norm_eq_abs _).symm
    _ ≤ (ε / (2 * L)) * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    _ ≤ (ε / (2 * L)) * L := mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) (by positivity)
    _ = ε / 2 := by field_simp [hL_pos.ne']
    _ < ε := half_lt_self hε

/-! ### Complex Exponential Phases & Orthogonality -/

/-- Complex exponential phase `e^{i n t}` for `n : ℕ` and `t : ℝ`. -/
noncomputable def expPhase (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))

lemma norm_expPhase (n : ℕ) (t : ℝ) : ‖expPhase n t‖ = 1 := by
  unfold expPhase
  have : Complex.I * (n : ℂ) * (t : ℂ) = (((n : ℝ) * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this]
  exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_expPhase (n : ℕ) : Continuous (expPhase n) := by
  unfold expPhase
  fun_prop

lemma expPhase_mul_conj (m n : ℕ) (t : ℝ) :
    expPhase m t * starRingEnd ℂ (expPhase n t) =
      Complex.exp (Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
  unfold expPhase
  rw [← Complex.exp_conj]
  have hconj : starRingEnd ℂ (Complex.I * (n : ℂ) * (t : ℂ)) = -Complex.I * (n : ℂ) * (t : ℂ) := by
    simp [mul_assoc]
  rw [hconj, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Orthogonality of `expPhase` on `[-π, π]`. -/
lemma integral_expPhase_mul_conj (m n : ℕ) :
    (∫ t in (-Real.pi)..Real.pi, expPhase m t * starRingEnd ℂ (expPhase n t)) =
      if m = n then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  simp_rw [expPhase_mul_conj]
  by_cases hmn : m = n
  · subst hmn
    simp [intervalIntegral.integral_const, show Real.pi - -Real.pi = 2 * Real.pi by ring]
  · simp only [hmn, ↓reduceIte]
    set k : ℤ := (m : ℤ) - (n : ℤ)
    have hk_ne : k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
    have hc_ne : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk_ne)
    let F : ℝ → ℂ := fun t => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) / (Complex.I * (k : ℂ))
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) t := by
      intro t _
      have hlin : HasDerivAt (fun x : ℝ => Complex.I * (k : ℂ) * (x : ℂ)) (Complex.I * (k : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (k : ℂ))
      have hexp := hlin.cexp
      simpa [F, mul_div_cancel_right₀ _ hc_ne] using hexp.div_const (Complex.I * (k : ℂ))
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
        volume (-Real.pi) Real.pi := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    have hper : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : Complex.I * (k : ℂ) * (Real.pi : ℂ) =
          Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

/-- Finite Parseval identity on `[-π, π]`. -/
lemma integral_norm_sq_sum_expPhase (γ : ℕ → ℝ) (M : ℕ) :
    (∫ t in (-Real.pi)..Real.pi,
        ‖∑ n ∈ Finset.range M, (γ n : ℂ) * expPhase n t‖ ^ (2 : ℕ)) =
      2 * Real.pi * ∑ n ∈ Finset.range M, (γ n) ^ (2 : ℕ) := by
  have hnorm_re : ∀ t : ℝ, ‖∑ n ∈ Finset.range M, (γ n : ℂ) * expPhase n t‖ ^ (2 : ℕ) =
      Complex.re (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        ((γ i * γ j : ℝ) : ℂ) * (expPhase i t * starRingEnd ℂ (expPhase j t))) := by
    intro t
    set S := ∑ n ∈ Finset.range M, (γ n : ℂ) * expPhase n t
    have h1 : (‖S‖ ^ (2 : ℕ) : ℝ) = Complex.re (S * starRingEnd ℂ S) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    rw [h1]
    congr 1
    dsimp [S]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, Complex.conj_ofReal]
    push_cast; ring
  simp_rw [hnorm_re]
  have hint_ij : ∀ i j : ℕ, IntervalIntegrable
      (fun t : ℝ => ((γ i * γ j : ℝ) : ℂ) * (expPhase i t * starRingEnd ℂ (expPhase j t)))
      volume (-Real.pi) Real.pi := fun i j => by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul ((continuous_expPhase i).mul
      (Complex.conjCLE.continuous.comp (continuous_expPhase j)))
  have hint_inner : ∀ i : ℕ, IntervalIntegrable
      (fun t : ℝ => ∑ j ∈ Finset.range M,
        ((γ i * γ j : ℝ) : ℂ) * (expPhase i t * starRingEnd ℂ (expPhase j t)))
      volume (-Real.pi) Real.pi := fun i =>
    intervalIntegrable_finset_sum_apply (Finset.range M) fun j _ => hint_ij i j
  have hint_outer : IntervalIntegrable
      (fun t : ℝ => ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        ((γ i * γ j : ℝ) : ℂ) * (expPhase i t * starRingEnd ℂ (expPhase j t)))
      volume (-Real.pi) Real.pi :=
    intervalIntegrable_finset_sum_apply (Finset.range M) fun i _ => hint_inner i
  have hre_int : (∫ t in (-Real.pi)..Real.pi,
      Complex.re (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        ((γ i * γ j : ℝ) : ℂ) * (expPhase i t * starRingEnd ℂ (expPhase j t)))) =
      Complex.re (∫ t in (-Real.pi)..Real.pi,
        ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
          ((γ i * γ j : ℝ) : ℂ) * (expPhase i t * starRingEnd ℂ (expPhase j t))) :=
    Complex.reCLM.intervalIntegral_comp_comm hint_outer
  rw [hre_int, intervalIntegral_finset_sum_apply (Finset.range M) fun i _ => hint_inner i]
  have hdiag : ∑ i ∈ Finset.range M,
      (∫ t in (-Real.pi)..Real.pi, ∑ j ∈ Finset.range M,
        ((γ i * γ j : ℝ) : ℂ) * (expPhase i t * starRingEnd ℂ (expPhase j t))) =
      ∑ i ∈ Finset.range M, (((γ i) ^ (2 : ℕ) * (2 * Real.pi) : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [intervalIntegral_finset_sum_apply (Finset.range M) fun j _ => hint_ij i j]
    have hinner : ∑ j ∈ Finset.range M,
        (∫ t in (-Real.pi)..Real.pi,
          ((γ i * γ j : ℝ) : ℂ) * (expPhase i t * starRingEnd ℂ (expPhase j t))) =
        ∑ j ∈ Finset.range M, if i = j then (((γ i * γ j) * (2 * Real.pi) : ℝ) : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_expPhase_mul_conj]
      split_ifs <;> push_cast <;> ring
    simp only [hinner, Finset.sum_ite_eq, hi, ↓reduceIte]
    push_cast; ring
  rw [hdiag, Complex.re_sum]
  simp only [Complex.ofReal_re]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- If `Summable (fun n => |γ n|)`, then `Summable (fun n => (γ n) ^ 2)`. -/
lemma summable_sq_of_summable_abs {γ : ℕ → ℝ} (hγ : Summable (fun n => |γ n|)) :
    Summable (fun n => (γ n) ^ (2 : ℕ)) := by
  have h0 : Tendsto (fun n => |γ n|) atTop (𝓝 0) := hγ.tendsto_atTop_zero
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp h0 1 zero_lt_one
  refine summable_nat_add_iff N₀ |>.mp ?_
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
    (summable_nat_add_iff N₀ |>.mpr hγ)
  have hlt : |γ (k + N₀)| < 1 := by
    have := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    rwa [Real.dist_eq, sub_zero, abs_abs] at this
  calc (γ (k + N₀)) ^ (2 : ℕ) = |γ (k + N₀)| * |γ (k + N₀)| := (sq_abs _).symm.trans (sq _)
    _ ≤ 1 * |γ (k + N₀)| := mul_le_mul_of_nonneg_right hlt.le (abs_nonneg _)
    _ = |γ (k + N₀)| := one_mul _

/-- Uniform convergence of `‖∑_{n < M} γ n * expPhase n t‖ ^ 2` to `‖∑' n, γ n * expPhase n t‖ ^ 2`. -/
lemma tendstoUniformly_norm_sq_expPhase {γ : ℕ → ℝ} (hγ : Summable (fun n => |γ n|)) :
    TendstoUniformly
      (fun M (t : ℝ) => ‖∑ n ∈ Finset.range M, (γ n : ℂ) * expPhase n t‖ ^ (2 : ℕ))
      (fun t : ℝ => ‖∑' n : ℕ, (γ n : ℂ) * expPhase n t‖ ^ (2 : ℕ)) atTop := by
  have hbound : ∀ n (t : ℝ), ‖(γ n : ℂ) * expPhase n t‖ ≤ |γ n| := fun n t => by
    rw [norm_mul, norm_expPhase, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hunif : TendstoUniformly
      (fun M (t : ℝ) => ∑ n ∈ Finset.range M, (γ n : ℂ) * expPhase n t)
      (fun t : ℝ => ∑' n : ℕ, (γ n : ℂ) * expPhase n t) atTop :=
    tendstoUniformly_tsum_nat hγ hbound
  let B : ℝ := ∑' n : ℕ, |γ n| + 1
  have hB_pos : 0 < B := add_pos_of_nonneg_of_pos (tsum_nonneg fun _ => abs_nonneg _) zero_lt_one
  have hsum_le_B : ∀ M (t : ℝ), ‖∑ n ∈ Finset.range M, (γ n : ℂ) * expPhase n t‖ ≤ B := fun M t => by
    calc ‖∑ n ∈ Finset.range M, (γ n : ℂ) * expPhase n t‖
        ≤ ∑ n ∈ Finset.range M, ‖(γ n : ℂ) * expPhase n t‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range M, |γ n| := Finset.sum_le_sum fun n _ => hbound n t
      _ ≤ ∑' n : ℕ, |γ n| := hγ.sum_le_tsum (Finset.range M) fun _ _ => abs_nonneg _
      _ ≤ B := le_add_of_nonneg_right zero_le_one
  have htsum_le_B : ∀ t : ℝ, ‖∑' n : ℕ, (γ n : ℂ) * expPhase n t‖ ≤ B := fun t => by
    have hs : Summable (fun n => ‖(γ n : ℂ) * expPhase n t‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hbound n t) hγ
    calc ‖∑' n : ℕ, (γ n : ℂ) * expPhase n t‖
        ≤ ∑' n : ℕ, ‖(γ n : ℂ) * expPhase n t‖ := norm_tsum_le_tsum_norm hs
      _ ≤ ∑' n : ℕ, |γ n| := hs.tsum_le_tsum (fun n => hbound n t) hγ
      _ ≤ B := le_add_of_nonneg_right zero_le_one
  rw [Metric.tendstoUniformly_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif (ε / (2 * B)) (by positivity)] with M hM t
  set SM := ∑ n ∈ Finset.range M, (γ n : ℂ) * expPhase n t
  set S := ∑' n : ℕ, (γ n : ℂ) * expPhase n t
  rw [Real.dist_eq]
  have hdiff_norm : |‖S‖ - ‖SM‖| ≤ ‖S - SM‖ := abs_norm_sub_norm_le S SM
  have hlt_norm : ‖S - SM‖ < ε / (2 * B) := by simpa [dist_eq_norm] using hM t
  have hsum_2B : ‖S‖ + ‖SM‖ ≤ 2 * B := by linarith [htsum_le_B t, hsum_le_B M t]
  have hnn_sum : 0 ≤ ‖S‖ + ‖SM‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  calc |‖S‖ ^ (2 : ℕ) - ‖SM‖ ^ (2 : ℕ)|
      = |‖S‖ - ‖SM‖| * (‖S‖ + ‖SM‖) := by
        rw [show ‖S‖ ^ (2 : ℕ) - ‖SM‖ ^ (2 : ℕ) = (‖S‖ - ‖SM‖) * (‖S‖ + ‖SM‖) by ring,
          abs_mul, abs_of_nonneg hnn_sum]
    _ ≤ ‖S - SM‖ * (2 * B) := mul_le_mul hdiff_norm hsum_2B (by positivity) (norm_nonneg _)
    _ < (ε / (2 * B)) * (2 * B) := mul_lt_mul_of_pos_right hlt_norm (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma continuous_sum_expPhase_norm_sq (γ : ℕ → ℝ) (M : ℕ) :
    Continuous (fun t : ℝ => ‖∑ n ∈ Finset.range M, (γ n : ℂ) * expPhase n t‖ ^ (2 : ℕ)) := by
  have hc : Continuous (fun t : ℝ => ∑ n ∈ Finset.range M, (γ n : ℂ) * expPhase n t) := by
    induction M with
    | zero => simp [continuous_const]
    | succ m ih =>
      have heq : (fun t : ℝ => ∑ n ∈ Finset.range (m + 1), (γ n : ℂ) * expPhase n t) =
          fun t => (∑ n ∈ Finset.range m, (γ n : ℂ) * expPhase n t) + (γ m : ℂ) * expPhase m t := by
        ext t; exact Finset.sum_range_succ _ m
      rw [heq]
      exact ih.add (continuous_const.mul (continuous_expPhase m))
  exact (continuous_norm.comp hc).pow 2

/-- **Infinite Parseval Identity on `[-π, π]`**: for `Summable (fun n => |γ n|)`,
`∫_{-π}^π ‖∑' n, γ n * expPhase n t‖^2 dt = 2 * π * ∑' n, (γ n)^2`. -/
theorem integral_norm_sq_tsum_expPhase {γ : ℕ → ℝ} (hγ : Summable (fun n => |γ n|)) :
    (∫ t in (-Real.pi)..Real.pi, ‖∑' n : ℕ, (γ n : ℂ) * expPhase n t‖ ^ (2 : ℕ)) =
      2 * Real.pi * ∑' n : ℕ, (γ n) ^ (2 : ℕ) := by
  have hint_lim := tendsto_intervalIntegral_of_tendstoUniformly (-Real.pi) Real.pi
    (continuous_sum_expPhase_norm_sq γ) (tendstoUniformly_norm_sq_expPhase hγ)
  simp_rw [integral_norm_sq_sum_expPhase] at hint_lim
  have hrhs_lim : Tendsto (fun M : ℕ => 2 * Real.pi * ∑ n ∈ Finset.range M, (γ n) ^ (2 : ℕ))
      atTop (𝓝 (2 * Real.pi * ∑' n : ℕ, (γ n) ^ (2 : ℕ))) :=
    ((summable_sq_of_summable_abs hγ).hasSum.tendsto_sum_nat).const_mul (2 * Real.pi)
  exact tendsto_nhds_unique hint_lim hrhs_lim

/-! ### Fejér Tent Kernel Positivity & Lower Bound on `[-T, T]` -/

/-- For `T > 0` and `m, n : ℕ`, the Fejér tent Fourier integral on `[-T, T]` has nonnegative real part,
and equals `T` when `m = n`. -/
lemma fejer_tent_re_nonneg_and_diag {T : ℝ} (hT : 0 < T) (m n : ℕ) :
    0 ≤ Complex.re (∫ t in (-T)..T,
        ((1 - |t| / T : ℝ) : ℂ) * (expPhase m t * starRingEnd ℂ (expPhase n t))) ∧
      (m = n → Complex.re (∫ t in (-T)..T,
        ((1 - |t| / T : ℝ) : ℂ) * (expPhase m t * starRingEnd ℂ (expPhase n t))) = T) := by
  simp_rw [expPhase_mul_conj]
  set k : ℤ := (m : ℤ) - (n : ℤ)
  have hint_c : IntervalIntegrable (fun t : ℝ =>
      ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) volume (-T) T := by
    apply Continuous.intervalIntegrable
    exact (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_abs.div_const T))).mul
      (by fun_prop)
  have hre_comm : Complex.re (∫ t in (-T)..T,
      ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) =
      ∫ t in (-T)..T, Complex.re (((1 - |t| / T : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) :=
    (Complex.reCLM.intervalIntegral_comp_comm hint_c).symm
  rw [hre_comm]
  have hre_eq : ∀ t : ℝ, Complex.re (((1 - |t| / T : ℝ) : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) =
      (1 - |t| / T) * Real.cos ((k : ℝ) * t) := by
    intro t
    have : Complex.I * (k : ℂ) * (t : ℂ) = (((k : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [hre_eq]
  have hcont_r : Continuous (fun t : ℝ => (1 - |t| / T) * Real.cos ((k : ℝ) * t)) :=
    (continuous_const.sub (continuous_abs.div_const T)).mul (Real.continuous_cos.comp (by fun_prop))
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont_r.intervalIntegrable (μ := volume) (-T) 0)
    (hcont_r.intervalIntegrable (μ := volume) 0 T)).symm
  rw [hsplit]
  have hneg_half : (∫ t in (-T)..(0 : ℝ), (1 - |t| / T) * Real.cos ((k : ℝ) * t)) =
      ∫ t in (0 : ℝ)..T, (1 - |t| / T) * Real.cos ((k : ℝ) * t) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -T) (b := 0)
      (fun t : ℝ => (1 - |t| / T) * Real.cos ((k : ℝ) * t))
    simp only [neg_zero, neg_neg, abs_neg, mul_neg, Real.cos_neg] at hcomp
    exact hcomp
  have hpos_half : (∫ t in (0 : ℝ)..T, (1 - |t| / T) * Real.cos ((k : ℝ) * t)) =
      ∫ t in (0 : ℝ)..T, (1 - t / T) * Real.cos ((k : ℝ) * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hT.le] at ht
    rw [abs_of_nonneg ht.1]
  rw [hneg_half, hpos_half, ← two_mul]
  by_cases hk : k = 0
  · have hval : 2 * (∫ t in (0 : ℝ)..T, (1 - t / T) * Real.cos ((k : ℝ) * t)) = T := by
      rw [hk]; simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
          HasDerivAt (fun x => x - x ^ (2 : ℕ) / (2 * T)) (1 - t / T) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id' t
        have h2 : HasDerivAt (fun x : ℝ => x ^ (2 : ℕ) / (2 * T))
            ((2 : ℝ) * t ^ (2 - 1) / (2 * T)) t :=
          (hasDerivAt_pow 2 t).div_const (2 * T)
        exact (h1.sub h2).congr_deriv (by field_simp [hT.ne']; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (by apply Continuous.intervalIntegrable; fun_prop)]
      field_simp [hT.ne']; ring
    rw [hval]
    exact ⟨hT.le, fun _ => rfl⟩
  · have hmn_ne : m ≠ n := fun h => hk (by dsimp [k]; omega)
    refine ⟨?_, fun h => (hmn_ne h).elim⟩
    have hk_r : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    let G : ℝ → ℝ := fun t => (1 - t / T) * (Real.sin ((k : ℝ) * t) / (k : ℝ)) -
      Real.cos ((k : ℝ) * t) / ((k : ℝ) ^ (2 : ℕ) * T)
    have hderiv_G : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt G ((1 - t / T) * Real.cos ((k : ℝ) * t)) t := by
      intro t _
      have ht1 : HasDerivAt (fun x : ℝ => 1 - x / T) (0 - 1 / T) t :=
        (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).div_const T)
      have hlin : HasDerivAt (fun x : ℝ => (k : ℝ) * x) ((k : ℝ) * 1) t :=
        (hasDerivAt_id' t).const_mul (k : ℝ)
      have hsin : HasDerivAt (fun x : ℝ => Real.sin ((k : ℝ) * x) / (k : ℝ))
          (Real.cos ((k : ℝ) * t) * ((k : ℝ) * 1) / (k : ℝ)) t :=
        hlin.sin.div_const (k : ℝ)
      have hcos := hlin.cos.div_const ((k : ℝ) ^ (2 : ℕ) * T)
      exact ((ht1.mul hsin).sub hcos).congr_deriv (by field_simp [hk_r, hT.ne']; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_G
      (by apply Continuous.intervalIntegrable; fun_prop)]
    dsimp [G]
    have hsimp : 2 * ((1 - T / T) * (Real.sin ((k : ℝ) * T) / (k : ℝ)) -
          Real.cos ((k : ℝ) * T) / ((k : ℝ) ^ (2 : ℕ) * T) -
          ((1 - 0 / T) * (Real.sin ((k : ℝ) * 0) / (k : ℝ)) -
            Real.cos ((k : ℝ) * 0) / ((k : ℝ) ^ (2 : ℕ) * T))) =
        2 * (1 - Real.cos ((k : ℝ) * T)) / ((k : ℝ) ^ (2 : ℕ) * T) := by
      rw [div_self hT.ne', mul_zero, Real.sin_zero, Real.cos_zero]
      field_simp [hk_r, hT.ne']
      ring
    rw [hsimp]
    have h1cos : 0 ≤ 1 - Real.cos ((k : ℝ) * T) := sub_nonneg.mpr (Real.cos_le_one _)
    positivity

/-- **Fejér Tent Lower Bound**: for `0 < T` and `b : ℕ → ℝ` with `∀ n, 0 ≤ b n` and `Summable b`,
`T * ∑' n, (b n)^2 ≤ ∫_{-T}^T ‖∑' n, (b n : ℂ) * expPhase n t‖^2 dt`. -/
theorem fejer_lower_bound_tsum {T : ℝ} (hT : 0 < T) {b : ℕ → ℝ}
    (hb_nn : ∀ n, 0 ≤ b n) (hb_sum : Summable b) :
    T * (∑' n : ℕ, (b n) ^ (2 : ℕ)) ≤
      ∫ t in (-T)..T, ‖∑' n : ℕ, (b n : ℂ) * expPhase n t‖ ^ (2 : ℕ) := by
  have hb_abs : Summable (fun n => |b n|) := hb_sum.congr fun n => (abs_of_nonneg (hb_nn n)).symm
  have hfin : ∀ M : ℕ, T * (∑ n ∈ Finset.range M, (b n) ^ (2 : ℕ)) ≤
      ∫ t in (-T)..T, ‖∑ n ∈ Finset.range M, (b n : ℂ) * expPhase n t‖ ^ (2 : ℕ) := by
    intro M
    have hcont_sq := continuous_sum_expPhase_norm_sq b M
    have hcont_tent : Continuous (fun t : ℝ =>
        (1 - |t| / T) * ‖∑ n ∈ Finset.range M, (b n : ℂ) * expPhase n t‖ ^ (2 : ℕ)) :=
      (continuous_const.sub (continuous_abs.div_const T)).mul hcont_sq
    have hle_tent : (∫ t in (-T)..T, (1 - |t| / T) *
          ‖∑ n ∈ Finset.range M, (b n : ℂ) * expPhase n t‖ ^ (2 : ℕ)) ≤
        ∫ t in (-T)..T, ‖∑ n ∈ Finset.range M, (b n : ℂ) * expPhase n t‖ ^ (2 : ℕ) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hcont_tent.intervalIntegrable (-T) T) (hcont_sq.intervalIntegrable (-T) T) fun t _ => ?_
      have h1 : 1 - |t| / T ≤ 1 := sub_le_self 1 (by positivity)
      calc (1 - |t| / T) * ‖∑ n ∈ Finset.range M, (b n : ℂ) * expPhase n t‖ ^ (2 : ℕ)
          ≤ 1 * ‖∑ n ∈ Finset.range M, (b n : ℂ) * expPhase n t‖ ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ‖∑ n ∈ Finset.range M, (b n : ℂ) * expPhase n t‖ ^ (2 : ℕ) := one_mul _
    refine le_trans ?_ hle_tent
    have hexpand : ∀ t : ℝ, (1 - |t| / T) * ‖∑ n ∈ Finset.range M, (b n : ℂ) * expPhase n t‖ ^ (2 : ℕ) =
        Complex.re (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
          ((b i * b j : ℝ) : ℂ) * (((1 - |t| / T : ℝ) : ℂ) *
            (expPhase i t * starRingEnd ℂ (expPhase j t)))) := by
      intro t
      set S := ∑ n ∈ Finset.range M, (b n : ℂ) * expPhase n t
      have h1 : (1 - |t| / T) * (‖S‖ ^ (2 : ℕ) : ℝ) =
          Complex.re (((1 - |t| / T : ℝ) : ℂ) * (S * starRingEnd ℂ S)) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [h1]; congr 1; dsimp [S]
      rw [map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, Complex.conj_ofReal]
      push_cast; ring
    simp_rw [hexpand]
    have hint_ij : ∀ i j : ℕ, IntervalIntegrable
        (fun t : ℝ => ((b i * b j : ℝ) : ℂ) * (((1 - |t| / T : ℝ) : ℂ) *
          (expPhase i t * starRingEnd ℂ (expPhase j t)))) volume (-T) T := fun i j => by
      apply Continuous.intervalIntegrable
      have hc1 : Continuous (fun t : ℝ => ((1 - |t| / T : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_const.sub (continuous_abs.div_const T))
      exact continuous_const.mul (hc1.mul ((continuous_expPhase i).mul
        (Complex.conjCLE.continuous.comp (continuous_expPhase j))))
    have hint_inner : ∀ i : ℕ, IntervalIntegrable
        (fun t : ℝ => ∑ j ∈ Finset.range M, ((b i * b j : ℝ) : ℂ) * (((1 - |t| / T : ℝ) : ℂ) *
          (expPhase i t * starRingEnd ℂ (expPhase j t)))) volume (-T) T := fun i =>
      intervalIntegrable_finset_sum_apply (Finset.range M) fun j _ => hint_ij i j
    have hint_outer : IntervalIntegrable
        (fun t : ℝ => ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ((b i * b j : ℝ) : ℂ) *
          (((1 - |t| / T : ℝ) : ℂ) * (expPhase i t * starRingEnd ℂ (expPhase j t)))) volume (-T) T :=
      intervalIntegrable_finset_sum_apply (Finset.range M) fun i _ => hint_inner i
    have hre_outer : (∫ t in (-T)..T,
        Complex.re (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ((b i * b j : ℝ) : ℂ) *
          (((1 - |t| / T : ℝ) : ℂ) * (expPhase i t * starRingEnd ℂ (expPhase j t))))) =
        Complex.re (∫ t in (-T)..T, ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
          ((b i * b j : ℝ) : ℂ) * (((1 - |t| / T : ℝ) : ℂ) *
            (expPhase i t * starRingEnd ℂ (expPhase j t)))) :=
      Complex.reCLM.intervalIntegral_comp_comm hint_outer
    rw [hre_outer, intervalIntegral_finset_sum_apply (Finset.range M) fun i _ => hint_inner i,
      Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [intervalIntegral_finset_sum_apply (Finset.range M) fun j _ => hint_ij i j, Complex.re_sum]
    have hre_mul : ∀ (r : ℝ) (z : ℂ), Complex.re ((r : ℂ) * z) = r * Complex.re z := fun r z => by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have hterm_nn : ∀ j ∈ Finset.range M,
        0 ≤ Complex.re (∫ t in (-T)..T, ((b i * b j : ℝ) : ℂ) * (((1 - |t| / T : ℝ) : ℂ) *
          (expPhase i t * starRingEnd ℂ (expPhase j t)))) := by
      intro j _
      rw [intervalIntegral.integral_const_mul, hre_mul]
      exact mul_nonneg (mul_nonneg (hb_nn i) (hb_nn j)) (fejer_tent_re_nonneg_and_diag hT i j).1
    calc T * (b i) ^ (2 : ℕ)
        = Complex.re (∫ t in (-T)..T, ((b i * b i : ℝ) : ℂ) * (((1 - |t| / T : ℝ) : ℂ) *
            (expPhase i t * starRingEnd ℂ (expPhase i t)))) := by
          rw [intervalIntegral.integral_const_mul, hre_mul,
            (fejer_tent_re_nonneg_and_diag hT i i).2 rfl]
          ring
      _ ≤ ∑ j ∈ Finset.range M, Complex.re (∫ t in (-T)..T, ((b i * b j : ℝ) : ℂ) *
            (((1 - |t| / T : ℝ) : ℂ) * (expPhase i t * starRingEnd ℂ (expPhase j t)))) :=
          Finset.single_le_sum hterm_nn hi
  have hrhs_lim := tendsto_intervalIntegral_of_tendstoUniformly (-T) T
    (continuous_sum_expPhase_norm_sq b) (tendstoUniformly_norm_sq_expPhase hb_abs)
  have hlhs_lim : Tendsto (fun M : ℕ => T * ∑ n ∈ Finset.range M, (b n) ^ (2 : ℕ))
      atTop (𝓝 (T * ∑' n : ℕ, (b n) ^ (2 : ℕ))) :=
    ((summable_sq_of_summable_abs hb_abs).hasSum.tendsto_sum_nat).const_mul T
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Filter.Eventually.of_forall hfin)

end JSP000626
