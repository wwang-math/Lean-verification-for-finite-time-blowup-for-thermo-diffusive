/-
Copyright (c) 2026. All rights reserved.

# Theorem `centralspacev4:variation`, Corollary `centralspacev4:ampdrift`,
and Corollary `centralspacev4:dilationnorm` for the constructed family

Formalizes the three remaining results of Section `centralspacev4` (`paper.txt` lines 10970–11162)
for the constructed family `hF : ColdFamily K K'` and BOTH normalized real central columns
`φS = (u_s, v_s)` and `φA = (u_amp, v_amp)`:

* **Theorem `centralspacev4:variation`** (`centralspacev4_variation_family`):
  - `(centralspacev4:fuelTV)`: `∫_0^2 ‖ouRepD φ.1‖ ≤ N(a)` and more generally `∫_0^R ‖ouRepD φ.1‖ ≤ N_R(a)`
    for any fixed positive endpoint `R > 0`;
  - `(centralspacev4:tempTV)`: `∫_0^∞ (1 + x)^J m(x) |x| ‖ouRepD φ.2 x‖ dx ≤ N_J(a) / Ps` for any
    fixed polynomial weight `J ≥ 0`;
  - `(centralspacev4:naturalfuel)`: `sup_{0 ≤ x ≤ x_c} m_ν(x) ‖ouRepD φ.1 x‖ ≤ N(a) μ` on the
    cold cut `x_c = stripX Ps (-100 log Ps)`;
  - Hot Gaussian-weighted fuel derivative tail of any fixed polynomial order `q ≥ 0` and any
    fixed inverse power `Ps^{-H}`.
* **Corollary `centralspacev4:dilationnorm`** (`centralspacev4_dilationnorm_family`):
  - `‖(dilOp ha φ.1, dilOp ha φ.2)‖ ≤ N(a)` (and identically for `(-dilOp ha φ.1, -dilOp ha φ.2)`)
    in `X² = (Lp ℂ 2 (ouMeasure a))²`, where `(dilOp ha u : ℝ → ℂ) =ᵐ[ouMeasure a] (x ↦ x * u'(x))`.
* **Corollary `centralspacev4:ampdrift`** (`centralspacev4_ampdrift_family`):
  - Aligning `ψA` with the Riesz densities `(wu, wv)` and decomposition `ψA = c ⟨H₀, ·₁⟩ + J` of
    `AmpAdjFinal.ampadjv4_theorem_family`:
    absolute convergence (`IntegrableOn`) of the pairing integrands AND
    `‖ψA (dilOp φS.1, dilOp φS.2)‖ + ‖ψA (dilOp φA.1, dilOp φA.2)‖ ≤ N(a) μ`
    (equivalently for `D = -x ∂_x`).
-/
import ThermoBlowup.CentralSp6
import ThermoBlowup.ColdRow
import ThermoBlowup.KummerSmall
import ThermoBlowup.KummerGexp
import ThermoBlowup.GeomVariation
import ThermoBlowup.AmpAdjFinal
import ThermoBlowup.FuelClassical

open MeasureTheory Set Filter Topology Metric Real
open scoped ComplexConjugate

namespace ThermoBlowup.CentralSp

section VariationHelpers

/-! ### Section 1: Weighted Volterra bound, one-sided ODE inversion, and Kummer estimates -/

/-- One-sided version of `ColdRow.coldK_of_ode` on `[0, x_c]`, requiring differentiability only on
`(0, x_c)` and continuity up to the endpoints with `w'(0) = 0`. -/
lemma coldK_of_ode_Icc {a L x_c : ℝ} (hL : L ≠ 0) (_hxc : 0 ≤ x_c) {w w' w'' : ℝ → ℝ}
    (hwc : ContinuousOn w (Icc 0 x_c)) (hw'c : ContinuousOn w' (Icc 0 x_c))
    (hw''c : ContinuousOn w'' (Icc 0 x_c))
    (hw : ∀ x ∈ Ioo 0 x_c, HasDerivAt w (w' x) x)
    (hw' : ∀ x ∈ Ioo 0 x_c, HasDerivAt w' (w'' x) x)
    (h0 : w' 0 = 0) {ξ : ℝ} (hξ : ξ ∈ Icc 0 x_c) :
    (∫ s in (0 : ℝ)..ξ, gw (a * L) s * (L⁻¹ * w'' s - a * s * w' s)) =
        L⁻¹ * (gw (a * L) ξ * w' ξ) ∧
      w ξ = w 0 + coldK a L (fun s => L⁻¹ * w'' s - a * s * w' s) ξ := by
  have hLL : L⁻¹ * L = 1 := inv_mul_cancel₀ hL
  have hin : ∀ t ∈ Icc 0 x_c,
      ∫ s in (0 : ℝ)..t, gw (a * L) s * (L⁻¹ * w'' s - a * s * w' s) =
        L⁻¹ * (gw (a * L) t * w' t) := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 x_c := Icc_subset_Icc_right ht.2
    have hcF : ContinuousOn (fun s => L⁻¹ * (gw (a * L) s * w' s)) (Icc 0 t) :=
      continuousOn_const.mul ((continuous_gw (a * L)).continuousOn.mul (hw'c.mono hsub))
    have hdF : ∀ s ∈ Ioo 0 t, HasDerivAt (fun s => L⁻¹ * (gw (a * L) s * w' s))
        (gw (a * L) s * (L⁻¹ * w'' s - a * s * w' s)) s := by
      intro s hs
      have hs' : s ∈ Ioo 0 x_c := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
      refine (((hasDerivAt_gw (a * L) s).mul (hw' s hs')).const_mul L⁻¹).congr_deriv ?_
      linear_combination (-(a * s * gw (a * L) s * w' s)) * hLL
    have hint : IntervalIntegrable (fun s => gw (a * L) s * (L⁻¹ * w'' s - a * s * w' s))
        volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht.1]
      exact (continuous_gw (a * L)).continuousOn.mul
        ((continuousOn_const.mul (hw''c.mono hsub)).sub
          ((continuousOn_const.mul continuousOn_id).mul (hw'c.mono hsub)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcF hdF hint, h0, gw_zero]
    ring
  refine ⟨hin ξ hξ, ?_⟩
  have hsub : Icc 0 ξ ⊆ Icc 0 x_c := Icc_subset_Icc_right hξ.2
  have hcongr : EqOn (fun t => L * expSq (a * L / 2) t *
      ∫ s in (0 : ℝ)..t, gw (a * L) s * (L⁻¹ * w'' s - a * s * w' s)) w' (uIcc 0 ξ) := by
    intro t ht
    rw [uIcc_of_le hξ.1] at ht
    dsimp only
    rw [hin t (hsub ht)]
    have h1 := expSq_mul_gw (a * L) t
    calc L * expSq (a * L / 2) t * (L⁻¹ * (gw (a * L) t * w' t))
        = (L⁻¹ * L) * (expSq (a * L / 2) t * gw (a * L) t) * w' t := by ring
      _ = w' t := by rw [hLL, h1]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ.1 (hwc.mono hsub)
    (fun s hs => hw s ⟨hs.1, lt_of_lt_of_le hs.2 hξ.2⟩)
    ((hw'c.mono hsub).intervalIntegrable_of_Icc hξ.1)
  unfold coldK
  rw [intervalIntegral.integral_congr hcongr, hftc]
  ring

/-- **Weighted Volterra bound** (`ampadjv4:weightedVolterra` / `centralspacev4:variation`):
for `h` continuous on `[0, x_c]` with `|h(s)| ≤ M * expSq (a / (2 * ν)) s`,
`|∫_0^x gw (a/ν) s * h s| ≤ M * x` and `|coldK a ν⁻¹ h x| ≤ (M / a) * expSq (a / (2 * ν)) x`. -/
lemma coldK_weighted_bound {a ν x_c M : ℝ} (ha : 0 < a) (hν : 0 < ν) (hM : 0 ≤ M)
    {h : ℝ → ℝ} (_hc : ContinuousOn h (Icc 0 x_c))
    (hb : ∀ s ∈ Icc 0 x_c, |h s| ≤ M * expSq (a / (2 * ν)) s)
    {x : ℝ} (hx : x ∈ Icc 0 x_c) :
    |∫ s in (0 : ℝ)..x, gw (a * ν⁻¹) s * h s| ≤ M * x ∧
      |coldK a ν⁻¹ h x| ≤ (M / a) * expSq (a / (2 * ν)) x := by
  have heq1 : a * ν⁻¹ = a / ν := by ring
  have heq2 : a * ν⁻¹ / 2 = a / (2 * ν) := by ring
  have hinner : ∀ t ∈ Icc 0 x_c, |∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * h s| ≤ M * t := by
    intro t ht
    rw [← Real.norm_eq_abs]
    have hsub : Icc 0 t ⊆ Icc 0 x_c := Icc_subset_Icc_right ht.2
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (a := 0) (b := t)
      (f := fun s => gw (a * ν⁻¹) s * h s) fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        have hsm : s ∈ Icc 0 x_c := hsub ⟨hs.1.le, hs.2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos _ _)]
        calc gw (a * ν⁻¹) s * |h s| ≤ gw (a * ν⁻¹) s * (M * expSq (a / (2 * ν)) s) :=
              mul_le_mul_of_nonneg_left (hb s hsm) (gw_pos _ _).le
          _ = M * (expSq (a * ν⁻¹ / 2) s * gw (a * ν⁻¹) s) := by rw [heq2]; ring
          _ = M := by rw [expSq_mul_gw, mul_one]
    rwa [sub_zero, abs_of_nonneg ht.1] at hle
  refine ⟨hinner x hx, ?_⟩
  unfold coldK
  rw [← Real.norm_eq_abs]
  have hsub : Icc 0 x ⊆ Icc 0 x_c := Icc_subset_Icc_right hx.2
  have hbound : ‖∫ t in (0 : ℝ)..x, ν⁻¹ * expSq (a * ν⁻¹ / 2) t *
      ∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * h s‖ ≤
      ∫ t in (0 : ℝ)..x, (M / a) * ((a / ν * t) * expSq (a / (2 * ν)) t) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hx.1 ?_ ?_
    · filter_upwards with t ht
      have htm : t ∈ Icc 0 x_c := hsub ⟨ht.1.le, ht.2⟩
      have hexp_pos : 0 < expSq (a * ν⁻¹ / 2) t := exp_pos _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν),
        abs_of_pos hexp_pos]
      have h1 := hinner t htm
      have h2 : ν⁻¹ * expSq (a * ν⁻¹ / 2) t * |∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * h s| ≤
          ν⁻¹ * expSq (a / (2 * ν)) t * (M * t) := by
        rw [heq2]
        exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (inv_nonneg.mpr hν.le) (exp_pos _).le)
      exact h2.trans_eq (by field_simp [ha.ne', hν.ne'])
    · exact ((continuousOn_const.mul (((continuousOn_const.mul continuousOn_id).mul
        (differentiable_expSq _).continuous.continuousOn)))).intervalIntegrable_of_Icc hx.1
  have hderiv : ∀ t ∈ uIcc 0 x,
      HasDerivAt (fun t => (M / a) * expSq (a / (2 * ν)) t)
        ((M / a) * ((a / ν * t) * expSq (a / (2 * ν)) t)) t := by
    intro t _
    have h1 := (hasDerivAt_expSq (a / (2 * ν)) t).const_mul (M / a)
    refine h1.congr_deriv ?_; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).mul
      (differentiable_expSq _).continuous.continuousOn)).intervalIntegrable_of_Icc hx.1)
  rw [hftc] at hbound
  have h0 : expSq (a / (2 * ν)) 0 = 1 := by unfold expSq; simp
  rw [h0] at hbound
  have hMa : 0 ≤ M / a := div_nonneg hM ha.le
  linarith only [hbound, hMa]

lemma kumCoef_ofReal_im (b : ℝ) (n : ℕ) : (kumCoef (b : ℂ) n).im = 0 := by
  induction n with
  | zero => simp [kumCoef]
  | succ n ih =>
    rw [kumCoef_succ]
    have h1 : (kumCoef (b : ℂ) n) = ((kumCoef (b : ℂ) n).re : ℂ) :=
      Complex.ext rfl (by simp [ih])
    rw [h1]
    have h2 : (((kumCoef (b : ℂ) n).re : ℂ) * ((b : ℂ) + (n : ℂ)) /
        ((((n : ℝ) + 1 / 2) * ((n : ℝ) + 1) : ℝ) : ℂ)) =
        ((((kumCoef (b : ℂ) n).re * (b + n) / (((n : ℝ) + 1 / 2) * ((n : ℝ) + 1)) : ℝ)) : ℂ) := by
      push_cast; ring
    rw [h2, Complex.ofReal_im]

lemma kumM_ofReal_im (b s : ℝ) : (kumM (b : ℂ) s).im = 0 := by
  unfold kumM
  rw [Complex.im_tsum (kumM_summable (b : ℂ) s)]
  have hz : (fun n : ℕ => (kumCoef (b : ℂ) n * (s : ℂ) ^ n).im) = fun _ => (0 : ℝ) := by
    funext n
    have h1 : kumCoef (b : ℂ) n = ((kumCoef (b : ℂ) n).re : ℂ) :=
      Complex.ext rfl (by simp [kumCoef_ofReal_im b n])
    rw [h1, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]
  rw [hz, tsum_zero]

lemma kumM1_ofReal_im (b s : ℝ) : (kumM1 (b : ℂ) s).im = 0 := by
  unfold kumM1
  rw [Complex.im_tsum (kumM1_summable (b : ℂ) s)]
  have hz : (fun n : ℕ => (kumCoef (b : ℂ) (n + 1) * ((n : ℂ) + 1) * (s : ℂ) ^ n).im) =
      fun _ => (0 : ℝ) := by
    funext n
    have h1 : kumCoef (b : ℂ) (n + 1) = ((kumCoef (b : ℂ) (n + 1)).re : ℂ) :=
      Complex.ext rfl (by simp [kumCoef_ofReal_im b (n + 1)])
    rw [h1]
    have h2 : (((kumCoef (b : ℂ) (n + 1)).re : ℂ) * ((n : ℂ) + 1) * (s : ℂ) ^ n) =
        ((((kumCoef (b : ℂ) (n + 1)).re * ((n : ℝ) + 1) * s ^ n : ℝ)) : ℂ) := by
      push_cast; ring
    rw [h2, Complex.ofReal_im]
  rw [hz, tsum_zero]

lemma kumG_zero' : kumG 0 = 0 := by
  unfold kumG
  have hz : (fun n : ℕ => gCoef n * (0 : ℝ) ^ (n + 1)) = fun _ => (0 : ℝ) := by
    funext n; simp [pow_succ]
  rw [hz, tsum_zero]

lemma kumF_le_six_exp {s : ℝ} (hs : 0 ≤ s) : kumF s ≤ 6 * exp s := by
  have hpi : √π ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [Real.pi_lt_four]
  by_cases hs1 : 1 ≤ s
  · have h1 := (kumF_asymp (by linarith : 0 < s)).1
    have hsq : 1 ≤ √s := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hs1
    have hdiv : √π * exp s / √s ≤ 2 * exp s := by
      rw [div_le_iff₀ (by positivity)]
      calc √π * exp s ≤ 2 * exp s := mul_le_mul_of_nonneg_right hpi (exp_pos _).le
        _ ≤ 2 * exp s * √s := le_mul_of_one_le_right (by positivity) hsq
    linarith only [h1, hdiv, exp_pos s]
  · push Not at hs1
    have hmono : kumF s ≤ kumF 1 := by
      unfold kumF
      refine (kumF_summable s).tsum_le_tsum (fun n => ?_) (kumF_summable 1)
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hs hs1.le n) (pochHalf_pos _).le
    have h1 := (kumF_asymp zero_lt_one).1
    rw [Real.sqrt_one, div_one] at h1
    have he1 : exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h6 : √π * exp 1 ≤ 6 := by nlinarith [Real.sqrt_nonneg π, exp_pos 1]
    have hes : 1 ≤ exp s := Real.one_le_exp hs
    linarith only [hmono, h1, h6, hes]

set_option maxHeartbeats 800000 in
/-- Two-sided scale comparison between `μ * kumG s_c` and `poly(a)` at `s_c = a x_c^2 / (2 ν)`
when `0 ≤ a / (2 ν) - s_c ≤ 1` and `s_c ≥ 100`. -/
lemma kumG_sc_bounds {a ν μ P x_c : ℝ} (ha : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hP : 1 ≤ P) (hxc0 : 0 ≤ x_c) (hxc1 : x_c ≤ 1)
    (hm1 : 1 / 120 ≤ P * exp (-(a / 2))) (hm2 : P * exp (-(a / 2)) ≤ 120 * a ^ 2)
    (hμ1 : P ^ (-(1 / ν)) / 10 ^ 5 ≤ μ) (hμ2 : μ ≤ 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν)))
    (hdiff : a / (2 * ν) - a * x_c ^ 2 / (2 * ν) ≤ 1) :
    let s_c := a * x_c ^ 2 / (2 * ν)
    1 / (10 ^ 12 * a ^ 5) ≤ μ * kumG s_c ∧ μ * kumG s_c ≤ 10 ^ 12 * a ^ 6 := by
  set s_c := a * x_c ^ 2 / (2 * ν)
  have hν0 : 0 < ν := by linarith
  have hP0 : 0 < P := by linarith
  have ha0 : 0 < a := by linarith
  have hsc_le : s_c ≤ a / (2 * ν) := by
    have hx2 : x_c ^ 2 ≤ 1 := pow_le_one₀ hxc0 hxc1
    have : a * x_c ^ 2 ≤ a := by nlinarith
    exact div_le_div_of_nonneg_right this (by positivity)
  have hsc_ge : 300 ≤ s_c := by
    have : 400 ≤ a / (2 * ν) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hsc0 : 0 < s_c := by linarith
  have hasym := kumG_asymp (s := s_c) (by linarith)
  have he6' : exp 6 ≤ 405 := by
    have h1 : exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h2 : exp 6 = exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    calc exp 1 ^ 6 ≤ (2.72 : ℝ) ^ 6 := pow_le_pow_left₀ (exp_pos _).le h1 6
      _ ≤ 405 := by norm_num
  have herr_le : (7 * (672 * exp 6 + 12) + 12) / s_c ^ 3 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have hsc3 : (27000000 : ℝ) ≤ s_c ^ 3 := by
      have : (300 : ℝ) ^ 3 ≤ s_c ^ 3 := pow_le_pow_left₀ (by norm_num) hsc_ge 3
      norm_num at this; linarith
    nlinarith
  have hT_lo : 1 ≤ 1 + 1 / (2 * s_c) + 3 / (4 * s_c ^ 2) := by
    have : 0 ≤ 1 / (2 * s_c) + 3 / (4 * s_c ^ 2) := by positivity
    linarith
  have hT_hi : 1 + 1 / (2 * s_c) + 3 / (4 * s_c ^ 2) ≤ 5 / 4 := by
    have h1 : 1 / (2 * s_c) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 3 / (4 * s_c ^ 2) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hφ_pos : 0 < √π * exp s_c / √s_c := by
    have := Real.sqrt_pos.mpr Real.pi_pos; positivity
  have hG_lo : (1 / 2) * (√π * exp s_c / √s_c) ≤ kumG s_c := by
    have h1 := (abs_le.mp hasym).1
    have h2 : 1 / 2 ≤ kumG s_c / (√π * exp s_c / √s_c) := by linarith
    rwa [le_div_iff₀ hφ_pos] at h2
  have hG_hi : kumG s_c ≤ 2 * (√π * exp s_c / √s_c) := by
    have h1 := (abs_le.mp hasym).2
    have h2 : kumG s_c / (√π * exp s_c / √s_c) ≤ 2 := by linarith
    rwa [div_le_iff₀ hφ_pos] at h2
  -- Bounds on `exp (a / (2 * ν))` via `hm1, hm2`
  have hL0 : 0 ≤ 1 / ν := by positivity
  have hL1 : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith
  have hL2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith
  have hexp_eq : exp (a / (2 * ν)) = exp (a / 2) ^ (1 / ν) := by
    rw [← Real.exp_mul]; congr 1; ring
  have hea_hi : exp (a / 2) ≤ 120 * P := by
    have := mul_le_mul_of_nonneg_right hm1 (exp_pos (a / 2)).le
    have e : P * exp (-(a / 2)) * exp (a / 2) = P := by rw [mul_assoc, ← exp_add]; simp
    rw [e] at this; linarith
  have hea_lo : P / (120 * a ^ 2) ≤ exp (a / 2) := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hm2 (exp_pos (a / 2)).le
    have e : P * exp (-(a / 2)) * exp (a / 2) = P := by rw [mul_assoc, ← exp_add]; simp
    rw [e] at this; linarith
  have heL_hi : exp (a / (2 * ν)) ≤ 14400 * P ^ (1 / ν) := by
    rw [hexp_eq]
    calc exp (a / 2) ^ (1 / ν) ≤ (120 * P) ^ (1 / ν) := rpow_le_rpow (exp_pos _).le hea_hi hL0
      _ = (120 : ℝ) ^ (1 / ν) * P ^ (1 / ν) := mul_rpow (by norm_num) hP0.le
      _ ≤ 14400 * P ^ (1 / ν) := by
          have h120 : (120 : ℝ) ^ (1 / ν) ≤ 14400 :=
            (rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 120) hL2).trans_eq
              (by rw [Real.rpow_two]; norm_num)
          exact mul_le_mul_of_nonneg_right h120 (rpow_nonneg hP0.le _)
  have heL_lo : P ^ (1 / ν) / (14400 * a ^ 4) ≤ exp (a / (2 * ν)) := by
    rw [hexp_eq]
    have h1 : (120 * a ^ 2) ^ (1 / ν) ≤ 14400 * a ^ 4 := by
      have hge1 : 1 ≤ 120 * a ^ 2 := by nlinarith
      have h2 := rpow_le_rpow_of_exponent_le hge1 hL2
      rw [Real.rpow_two] at h2
      linarith [show (120 * a ^ 2) ^ 2 = 14400 * a ^ 4 by ring]
    calc P ^ (1 / ν) / (14400 * a ^ 4) ≤ P ^ (1 / ν) / (120 * a ^ 2) ^ (1 / ν) :=
          div_le_div_of_nonneg_left (rpow_nonneg hP0.le _) (by positivity) h1
      _ = (P / (120 * a ^ 2)) ^ (1 / ν) := (div_rpow hP0.le (by positivity) _).symm
      _ ≤ exp (a / 2) ^ (1 / ν) := rpow_le_rpow (by positivity) hea_lo hL0
  have hPinv : P ^ (-(1 / ν)) * P ^ (1 / ν) = 1 := by
    rw [rpow_neg hP0.le, inv_mul_cancel₀ (rpow_pos_of_pos hP0 _).ne']
  have hpi_lo : 1 ≤ √π := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  have hpi_hi : √π ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
  have hsc_sq_lo : 1 ≤ √s_c := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by linarith)
  have hsc_sq_hi : √s_c ≤ a := by
    rw [Real.sqrt_le_left ha0.le]
    have : s_c ≤ a := hsc_le.trans (by rw [div_le_iff₀ (by positivity)]; nlinarith only [hν1, ha0])
    nlinarith only [this, ha]
  have hμ0 : 0 ≤ μ := le_trans (by positivity) hμ1
  constructor
  · have he_sc : exp (a / (2 * ν)) / 3 ≤ exp s_c := by
      have he1 : exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have h1 : exp (a / (2 * ν)) = exp (a / (2 * ν) - s_c) * exp s_c := by
        rw [← exp_add]; congr 1; ring
      have h2 : exp (a / (2 * ν) - s_c) ≤ 3 := (exp_le_exp.mpr hdiff).trans he1
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3), h1, mul_comm (exp s_c) 3]
      exact mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    have hG_lo2 : P ^ (1 / ν) / (86400 * a ^ 5) ≤ kumG s_c := by
      have h1 : √π * exp s_c / √s_c ≥ exp (a / (2 * ν)) / (3 * a) := by
        have hnum : exp (a / (2 * ν)) / 3 ≤ √π * exp s_c := by
          calc exp (a / (2 * ν)) / 3 ≤ 1 * exp s_c := by rw [one_mul]; exact he_sc
            _ ≤ √π * exp s_c := mul_le_mul_of_nonneg_right hpi_lo (exp_pos _).le
        calc exp (a / (2 * ν)) / (3 * a) = (exp (a / (2 * ν)) / 3) / a := by ring
          _ ≤ (√π * exp s_c) / a := div_le_div_of_nonneg_right hnum ha0.le
          _ ≤ (√π * exp s_c) / √s_c :=
              div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hsc0) hsc_sq_hi
      have h2 : P ^ (1 / ν) / (43200 * a ^ 5) ≤ exp (a / (2 * ν)) / (3 * a) := by
        calc P ^ (1 / ν) / (43200 * a ^ 5) = (P ^ (1 / ν) / (14400 * a ^ 4)) / (3 * a) := by ring
          _ ≤ exp (a / (2 * ν)) / (3 * a) := div_le_div_of_nonneg_right heL_lo (by positivity)
      have he : P ^ (1 / ν) / (86400 * a ^ 5) = (1 / 2) * (P ^ (1 / ν) / (43200 * a ^ 5)) := by ring
      linarith only [hG_lo, h1, h2, he]
    calc 1 / (10 ^ 12 * a ^ 5)
        ≤ (P ^ (-(1 / ν)) / 10 ^ 5) * (P ^ (1 / ν) / (86400 * a ^ 5)) := by
          have e : (P ^ (-(1 / ν)) / 10 ^ 5) * (P ^ (1 / ν) / (86400 * a ^ 5)) =
              (P ^ (-(1 / ν)) * P ^ (1 / ν)) / (86400 * 10 ^ 5 * a ^ 5) := by ring
          rw [e, hPinv]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_pos ha0 5])
      _ ≤ μ * kumG s_c := mul_le_mul hμ1 hG_lo2 (by positivity) hμ0
  · have hG_hi2 : kumG s_c ≤ 57600 * P ^ (1 / ν) := by
      have he_sc : exp s_c ≤ exp (a / (2 * ν)) := exp_le_exp.mpr hsc_le
      have h1 : √π * exp s_c / √s_c ≤ 2 * (14400 * P ^ (1 / ν)) := by
        calc √π * exp s_c / √s_c ≤ (√π * exp s_c) / 1 :=
              div_le_div_of_nonneg_left (by positivity) zero_lt_one hsc_sq_lo
          _ = √π * exp s_c := div_one _
          _ ≤ 2 * exp (a / (2 * ν)) := mul_le_mul hpi_hi he_sc (exp_pos _).le (by norm_num)
          _ ≤ 2 * (14400 * P ^ (1 / ν)) := mul_le_mul_of_nonneg_left heL_hi (by norm_num)
      linarith only [hG_hi, h1]
    calc μ * kumG s_c ≤ (10 ^ 5 * a ^ 6 * P ^ (-(1 / ν))) * (57600 * P ^ (1 / ν)) :=
          mul_le_mul hμ2 hG_hi2 (kumG_pos hsc0).le (by positivity)
      _ = 57600 * 10 ^ 5 * a ^ 6 * (P ^ (-(1 / ν)) * P ^ (1 / ν)) := by ring
      _ = 57600 * 10 ^ 5 * a ^ 6 := by rw [hPinv, mul_one]
      _ ≤ 10 ^ 12 * a ^ 6 := by nlinarith [pow_pos ha0 6]

lemma kumW_small_of_b {b s : ℝ} (hs0 : 0 ≤ s) (hb1 : |b| * (4 * s + 3) ≤ 1 / 24) :
    ‖(b : ℂ)‖ ≤ 1 / 4 ∧ 4 * ‖(b : ℂ)‖ * kumW (b : ℂ) s ≤ 1 / 2 := by
  have hbn : ‖(b : ℂ)‖ = |b| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hN : (⌈4 * s⌉₊ + 1 : ℝ) ≤ 4 * s + 2 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * s by linarith)
    linarith
  have hH_le : harmR (⌈4 * s⌉₊ + 1) ≤ 4 * s + 3 := by
    have h1 := harmR_le_log (⌈4 * s⌉₊ + 1)
    have h2 : log ((⌈4 * s⌉₊ + 1 : ℕ) : ℝ) ≤ ((⌈4 * s⌉₊ + 1 : ℕ) : ℝ) := by
      have hp : (0 : ℝ) < ((⌈4 * s⌉₊ + 1 : ℕ) : ℝ) := by positivity
      linarith [Real.log_le_sub_one_of_pos hp]
    push_cast at h1 h2
    linarith only [h1, h2, hN]
  have hH0 : 0 ≤ harmR (⌈4 * s⌉₊ + 1) := harmR_nonneg _
  have hprod : ‖(b : ℂ)‖ * harmR (⌈4 * s⌉₊ + 1) ≤ 1 / 24 := by
    rw [hbn]
    exact (mul_le_mul_of_nonneg_left hH_le (abs_nonneg _)).trans hb1
  have hexp : exp (‖(b : ℂ)‖ * harmR (⌈4 * s⌉₊ + 1)) ≤ 3 :=
    (exp_le_exp.mpr (by linarith)).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  constructor
  · rw [hbn]; nlinarith [abs_nonneg b]
  · unfold kumW
    calc 4 * ‖(b : ℂ)‖ * (harmR (⌈4 * s⌉₊ + 1) * exp (‖(b : ℂ)‖ * harmR (⌈4 * s⌉₊ + 1)))
        = 4 * (‖(b : ℂ)‖ * harmR (⌈4 * s⌉₊ + 1)) * exp (‖(b : ℂ)‖ * harmR (⌈4 * s⌉₊ + 1)) := by ring
      _ ≤ 4 * (1 / 24) * 3 := mul_le_mul (by linarith) hexp (exp_pos _).le (by positivity)
      _ = 1 / 2 := by norm_num

end VariationHelpers

section VariationSteps

/-! ### Section 2: Opaque-`a` variation bounds (`centralspacev4:variation`) -/

set_option maxHeartbeats 2000000 in
/-- **Cold fuel variation and natural fuel derivative bound** (`centralspacev4:naturalfuel` and
the cold part of `centralspacev4:fuelTV`) for a single real coupled eigenpair `(w, lam)` on
`[0, x_c]`, `x_c = stripX P (-100 log P)`:
works uniformly for BOTH `φS` (via large `|b_lam| * kumG s_c ≥ 4`) and `φA` (via `|u(0) * b_lam| ≤ B_cb * μ`). -/
theorem cold_fuel_variation_at {a ν μ P Cq lam N_col N_D N_mode B_cb : ℝ}
    {Pr : CoupledProfile} {f f' : ℝ → ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (H : DirectHyp a ν μ P innerC0 Cq Pr.E Pr.F f f')
    (hPr_μ : Pr.μ = μ) (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hlam : |lam| ≤ 1)
    (hCq0 : 0 ≤ Cq) (hNcol : 0 ≤ N_col) (hND : 0 ≤ N_D) (hNmode : 0 ≤ N_mode) (hBcb : 0 ≤ B_cb)
    -- Scale smallness thresholds (all exponentially small in `a`)
    (hP_xc_diff : a * (200 * log P + 4) ≤ ν * P)
    (hP_b_small : (|lam| + μ) / (2 * a) * (4 * a + 3) ≤ 1 / 24)
    (hP_W_err : 8 * 14400 * Cq * ((2 * N_col + 2 * N_D) * (a + 1) ^ 17) * P ^ (-(95 : ℝ)) ≤ 1)
    (hP_W_nat : 8 * 10 ^ 5 * Cq * ((2 * N_col + 2 * N_D) * (a + 1) ^ 17) * P ^ (-(95 : ℝ)) ≤ 1)
    (w : (ouDomain ha).prod (ouDomain ha))
    (hw_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
      (Pr.Rm (ν := ν) (by linarith)) w =
      (lam : ℂ) • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hw_star : star (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
      (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hw_norm : ‖(w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ N_col * (a + 1) ^ 2)
    (hw_f1 : formNormSq ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 ≤
      (N_D * (a + 1) ^ 17) ^ 2)
    (hw_f2 : formNormSq ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 ≤
      (N_D * (a + 1) ^ 17) ^ 2)
    (hw_xc : ‖ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1
      (stripX P (-(100 * log P)))‖ ≤ N_mode * (a + 1) ^ 22)
    (hmode_case :
      (|(ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0).re *
          ((lam - μ) / (2 * a))| ≤ B_cb * (a + 1) ^ 22 * μ) ∨
      (4 ≤ |(lam - μ) / (2 * a)| * kumG (a * stripX P (-(100 * log P)) ^ 2 / (2 * ν)))) :
    let x_c := stripX P (-(100 * log P))
    let N_nat := (24 * (4 * (N_mode + 1) * 10 ^ 12 + B_cb) + 1) * (a + 1) ^ 35
    let N_tv := (2 * (4 * (N_mode + 1) + B_cb * 10 ^ 12) + 1) * (a + 1) ^ 28
    (∀ x ∈ Icc 0 x_c,
      gw (a / ν) x * ‖ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        N_nat * μ) ∧
    (∫ x in (0 : ℝ)..x_c,
      ‖ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖) ≤ N_tv := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hPl : 160801 ≤ P := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith only [hPl]
  have hP1 : 1 ≤ P := by linarith only [hPl]
  have ha1 : 1 ≤ a + 1 := by linarith only [ha800]
  set x_c := stripX P (-(100 * log P))
  have hxc0 : 0 ≤ x_c := (xi_minus_facts H).1
  have hxc1 : x_c ≤ 1 := (xi_minus_le_one H).1
  set w1 : ouDomain ha := ⟨(w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
    (Submodule.mem_prod.mp w.2).1⟩
  set w2 : ouDomain ha := ⟨(w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
    (Submodule.mem_prod.mp w.2).2⟩
  obtain ⟨h1_0, h1_d⟩ := ouRep_re_of_star ha w1 (congrArg Prod.fst hw_star)
  obtain ⟨h2_0, _⟩ := ouRep_re_of_star ha w2 (congrArg Prod.snd hw_star)
  obtain ⟨hode_u, _⟩ := real_coupled_ode Pr ha hν1 hν2.le hPEc hPFc w hw_star hw_eig
  simp only [hPr_μ] at hode_u
  set u : ℝ → ℝ := fun x => (ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
  set u' : ℝ → ℝ := fun x => (ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
  set v : ℝ → ℝ := fun x => (ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
  have hu_cont : ContinuousOn u (Icc 0 x_c) :=
    (Complex.continuous_re.comp_continuousOn (ouRep_spec ha (mem_formDomain_of_ouDomain ha w1)).1).mono
      (fun _ hx => hx.1)
  have hv_cont : ContinuousOn v (Icc 0 x_c) :=
    (Complex.continuous_re.comp_continuousOn (ouRep_spec ha (mem_formDomain_of_ouDomain ha w2)).1).mono
      (fun _ hx => hx.1)
  have hu'_dom := ouRep_domain ha w1
  have hu'_cont : ContinuousOn u' (Icc 0 x_c) :=
    (Complex.continuous_re.comp_continuousOn hu'_dom.1).mono (fun _ hx => hx.1)
  have hu'_0 : u' 0 = 0 := by
    change (ouRepD ha (w1 : Lp ℂ 2 (ouMeasure a)) 0).re = 0
    rw [hu'_dom.2.1, Complex.zero_re]
  -- Global point bound `|u|, |v| ≤ Cp * exp (a x^2 / 4)`
  set Cp : ℝ := (2 * N_col + 2 * N_D) * (a + 1) ^ 17
  have hCp0 : 0 ≤ Cp := by positivity
  have h1_norm : ‖(w1 : Lp ℂ 2 (ouMeasure a))‖ ≤ N_col * (a + 1) ^ 2 := (le_max_left _ _).trans hw_norm
  have h2_norm : ‖(w2 : Lp ℂ 2 (ouMeasure a))‖ ≤ N_col * (a + 1) ^ 2 := (le_max_right _ _).trans hw_norm
  have huv_exp : ∀ x ∈ Icc 0 x_c, |u x| ≤ Cp * expSq (a / (2 * ν)) x ∧ |v x| ≤ Cp * expSq (a / (2 * ν)) x := by
    intro x hx
    have hpow : (a + 1) ^ 3 ≤ (a + 1) ^ 17 := pow_le_pow_right₀ ha1 (by norm_num)
    have hcoeff : 2 * (N_col * (a + 1) ^ 2) * (a + 1) + 2 * Real.sqrt ((N_D * (a + 1) ^ 17) ^ 2) ≤ Cp := by
      rw [Real.sqrt_sq (by positivity)]
      have h1 : 2 * (N_col * (a + 1) ^ 2) * (a + 1) = 2 * N_col * (a + 1) ^ 3 := by ring
      have h2 := mul_le_mul_of_nonneg_left hpow (by linarith only [hNcol] : 0 ≤ 2 * N_col)
      have h3 : 2 * N_col * (a + 1) ^ 17 + 2 * (N_D * (a + 1) ^ 17) = Cp := by simp only [Cp]; ring
      linarith only [h1, h2, h3]
    have hexp_le : exp (a * x ^ 2 / 4) ≤ expSq (a / (2 * ν)) x := by
      unfold expSq
      apply exp_le_exp.mpr
      have h1 : a / 4 ≤ a / (2 * ν) := div_le_div_of_nonneg_left ha.le (by positivity) (by linarith only [hν2])
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg x)
      linarith only [this]
    have hb1 := norm_ouRep_le_of_norm_form ha (mem_formDomain_of_ouDomain ha w1) hx.1 h1_norm hw_f1
    have hb2 := norm_ouRep_le_of_norm_form ha (mem_formDomain_of_ouDomain ha w2) hx.1 h2_norm hw_f2
    rw [(h1_0 x hx.1).2] at hb1
    rw [(h2_0 x hx.1).2] at hb2
    refine ⟨(hb1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hcoeff (exp_pos _).le)).trans
        (mul_le_mul_of_nonneg_left hexp_le hCp0),
      (hb2.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hcoeff (exp_pos _).le)).trans
        (mul_le_mul_of_nonneg_left hexp_le hCp0)⟩
  -- Define Kummer reference `K_lam` and remainder `W = u - u(0) * K_lam`
  set b_lam : ℝ := (lam - μ) / (2 * a)
  set K_lam : ℝ → ℝ := fun x => (serSol ν (-a) 0 (2 * a * (b_lam : ℂ)) x).re
  set K_lam' : ℝ → ℝ := fun x => (serSol1 ν (-a) 0 (2 * a * (b_lam : ℂ)) x).re
  set K_lam'' : ℝ → ℝ := fun x => (serSol2 ν (-a) 0 (2 * a * (b_lam : ℂ)) x).re
  have hK0 : K_lam 0 = 1 := by simp only [K_lam, serSol_even_zero, Complex.one_re]
  have hK'0 : K_lam' 0 = 0 := by simp only [K_lam', serSol1_even_zero, Complex.zero_re]
  have hKd1 : ∀ x, HasDerivAt K_lam (K_lam' x) x := fun x =>
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (serSol_hasDerivAt hν0 (-a) (by norm_num) _ x))
  have hKd2 : ∀ x, HasDerivAt K_lam' (K_lam'' x) x := fun x =>
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (serSol1_hasDerivAt hν0 (-a) (by norm_num) _ x))
  have hKode : ∀ x, ν * K_lam'' x - a * x * K_lam' x = (lam - μ) * K_lam x := by
    intro x
    have ho := congrArg Complex.re (serSol_ode hν0 (-a) (p := 0) (by norm_num) (2 * a * (b_lam : ℂ)) x)
    have h2ab : (2 * (a : ℂ) * (b_lam : ℂ)) = (((lam - μ : ℝ) : ℂ)) := by
      have : 2 * a * b_lam = lam - μ := by simp only [b_lam]; field_simp [ha.ne']
      rw [← this]; push_cast; ring
    rw [h2ab] at ho
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at ho
    simp only [K_lam, K_lam', K_lam'', h2ab]
    linarith only [ho]
  have hK_eq : ∀ x, K_lam x = (kumM (b_lam : ℂ) (a * x ^ 2 / (2 * ν))).re := fun x => by
    simp only [K_lam, serSol_kummer hν0]
  have hK'_eq : ∀ x, K_lam' x = (a * x / ν) * (kumM1 (b_lam : ℂ) (a * x ^ 2 / (2 * ν))).re := fun x => by
    simp only [K_lam', serSol1_kummer hν0, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  set c : ℝ := u 0
  set W : ℝ → ℝ := fun x => u x - c * K_lam x
  set W' : ℝ → ℝ := fun x => u' x - c * K_lam' x
  set h_frc : ℝ → ℝ := fun x => Pr.E x * u x + Pr.F x * v x
  set W'' : ℝ → ℝ := fun x => (a * x * W' x + (lam - μ) * W x + h_frc x) / ν
  have hW0 : W 0 = 0 := by simp only [W, c, hK0, mul_one, sub_self]
  have hW'0 : W' 0 = 0 := by simp only [W', hu'_0, hK'0, mul_zero, sub_zero]
  have hKc : Continuous K_lam := continuous_iff_continuousAt.mpr fun x => (hKd1 x).continuousAt
  have hK'c : Continuous K_lam' := continuous_iff_continuousAt.mpr fun x => (hKd2 x).continuousAt
  have hWc : ContinuousOn W (Icc 0 x_c) := hu_cont.sub (continuousOn_const.mul hKc.continuousOn)
  have hW'c : ContinuousOn W' (Icc 0 x_c) := hu'_cont.sub (continuousOn_const.mul hK'c.continuousOn)
  have hfrcc : ContinuousOn h_frc (Icc 0 x_c) :=
    (hPEc.continuousOn.mul hu_cont).add (hPFc.continuousOn.mul hv_cont)
  have hW''c : ContinuousOn W'' (Icc 0 x_c) :=
    ((((continuousOn_const.mul continuousOn_id).mul hW'c).add
      (continuousOn_const.mul hWc)).add hfrcc).div_const ν
  have hWd1 : ∀ x ∈ Ioo 0 x_c, HasDerivAt W (W' x) x := fun x hx =>
    (hode_u x hx.1).1.sub ((hKd1 x).const_mul c)
  have hWd2 : ∀ x ∈ Ioo 0 x_c, HasDerivAt W' (W'' x) x := by
    intro x hx
    have h1 := (hode_u x hx.1).2.sub ((hKd2 x).const_mul c)
    refine h1.congr_deriv ?_
    have hk := hKode x
    simp only [W, W', W'', h_frc, u, u', v]
    field_simp [hν0.ne']
    linear_combination -c * hk
  -- Forcing bound on `[0, x_c]`
  have hE_cold : ∀ s ∈ Icc 0 x_c, Pr.E s ≤ Cq * P ^ (-(98 : ℝ)) := by
    intro s hs
    have h1 : Pr.E s ≤ Cq * P ^ 2 * exp (-(100 * log P)) := H.hH4 s hs
    have he : P ^ 2 * exp (-(100 * log P)) = P ^ (-(98 : ℝ)) := by
      rw [rpow_def_of_pos hP0, show (P ^ 2 : ℝ) = exp (2 * log P) by
        rw [show (2 : ℝ) * log P = log P + log P by ring, exp_add, exp_log hP0]; ring,
        ← exp_add]
      congr 1; ring
    calc Pr.E s ≤ Cq * (P ^ 2 * exp (-(100 * log P))) := by linarith only [h1]
      _ = Cq * P ^ (-(98 : ℝ)) := by rw [he]
  have hfrc_bd : ∀ s ∈ Icc 0 x_c, |h_frc s| ≤ (2 * Cq * P ^ (-(97 : ℝ)) * Cp) * expSq (a / (2 * ν)) s := by
    intro s hs
    have hE0 := (H.hE s hs.1).1
    have hEs := hE_cold s hs
    have hf0 := (H.henv s hs.1).1.le
    have hfs : f s ≤ P := (H.hfcold s hs).trans H.hf0
    have hFs : Pr.F s = Pr.E s * f s := H.hF s hs.1
    obtain ⟨hus, hvs⟩ := huv_exp s hs
    have hP97 : P ^ (-(98 : ℝ)) * (1 + P) ≤ 2 * P ^ (-(97 : ℝ)) := by
      have he : P ^ (-(98 : ℝ)) * P = P ^ (-(97 : ℝ)) := by
        rw [← rpow_add_one hP0.ne']; congr 1; ring
      have hle : 1 + P ≤ 2 * P := by linarith only [hP1]
      calc P ^ (-(98 : ℝ)) * (1 + P) ≤ P ^ (-(98 : ℝ)) * (2 * P) :=
            mul_le_mul_of_nonneg_left hle (rpow_nonneg hP0.le _)
        _ = 2 * (P ^ (-(98 : ℝ)) * P) := by ring
        _ = 2 * P ^ (-(97 : ℝ)) := by rw [he]
    calc |h_frc s| = |Pr.E s * u s + Pr.E s * f s * v s| := by simp only [h_frc, hFs]
      _ ≤ |Pr.E s * u s| + |Pr.E s * f s * v s| := abs_add_le _ _
      _ = Pr.E s * |u s| + Pr.E s * f s * |v s| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hE0, abs_of_nonneg hf0]
      _ ≤ Pr.E s * (Cp * expSq (a / (2 * ν)) s) + Pr.E s * P * (Cp * expSq (a / (2 * ν)) s) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hus hE0) ?_
          exact mul_le_mul (mul_le_mul_of_nonneg_left hfs hE0) hvs (abs_nonneg _) (by positivity)
      _ = Pr.E s * (1 + P) * (Cp * expSq (a / (2 * ν)) s) := by ring
      _ ≤ (Cq * P ^ (-(98 : ℝ))) * (1 + P) * (Cp * expSq (a / (2 * ν)) s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEs (by positivity))
            (mul_nonneg hCp0 (exp_pos _).le)
      _ = Cq * (P ^ (-(98 : ℝ)) * (1 + P)) * (Cp * expSq (a / (2 * ν)) s) := by ring
      _ ≤ Cq * (2 * P ^ (-(97 : ℝ))) * (Cp * expSq (a / (2 * ν)) s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP97 hCq0)
            (mul_nonneg hCp0 (exp_pos _).le)
      _ = (2 * Cq * P ^ (-(97 : ℝ)) * Cp) * expSq (a / (2 * ν)) s := by ring
  -- Volterra identity and absorption for `W`
  have hW_eq : ∀ ξ ∈ Icc 0 x_c,
      (∫ s in (0 : ℝ)..ξ, gw (a * ν⁻¹) s * ((lam - μ) * W s + h_frc s)) =
        ν * (gw (a * ν⁻¹) ξ * W' ξ) ∧
      W ξ = coldK a ν⁻¹ (fun s => (lam - μ) * W s + h_frc s) ξ := by
    intro ξ hξ
    have h := coldK_of_ode_Icc (a := a) (L := ν⁻¹) (inv_ne_zero hν0.ne') hxc0
      hWc hW'c hW''c hWd1 hWd2 hW'0 hξ
    have hfun : ∀ s, (ν⁻¹)⁻¹ * W'' s - a * s * W' s = (lam - μ) * W s + h_frc s := fun s => by
      simp only [W'', inv_inv]; field_simp [hν0.ne']; ring
    simp_rw [hfun] at h
    rw [hW0, zero_add, inv_inv] at h
    exact h
  set S_W : ℝ := sSup ((fun x => gw (a / ν) x * |W x|) '' Icc 0 x_c)
  have hSW_bdd : BddAbove ((fun x => gw (a / ν) x * |W x|) '' Icc 0 x_c) :=
    (isCompact_Icc.image_of_continuousOn
      ((continuous_gw (a / ν)).continuousOn.mul hWc.abs)).bddAbove
  have hSW0 : 0 ≤ S_W := Real.sSup_nonneg fun _ hy => by
    rcases hy with ⟨_, _, rfl⟩; exact mul_nonneg (gw_pos _ _).le (abs_nonneg _)
  have hW_by_SW : ∀ s ∈ Icc 0 x_c, |W s| ≤ S_W * expSq (a / (2 * ν)) s := by
    intro s hs
    have h1 : gw (a / ν) s * |W s| ≤ S_W := le_csSup hSW_bdd ⟨s, hs, rfl⟩
    have hexp_pos : 0 < expSq (a / (2 * ν)) s := exp_pos _
    have h2 := mul_le_mul_of_nonneg_left h1 hexp_pos.le
    have he : expSq (a / (2 * ν)) s * (gw (a / ν) s * |W s|) = |W s| := by
      calc expSq (a / (2 * ν)) s * (gw (a / ν) s * |W s|)
          = (expSq (a / ν / 2) s * gw (a / ν) s) * |W s| := by rw [div_div, mul_comm ν 2]; ring
        _ = |W s| := by rw [expSq_mul_gw, one_mul]
    rw [he, mul_comm] at h2
    exact h2
  set M_f : ℝ := 2 * Cq * P ^ (-(97 : ℝ)) * Cp
  have hMf0 : 0 ≤ M_f := by positivity
  have hcomb_bd : ∀ s ∈ Icc 0 x_c,
      |(lam - μ) * W s + h_frc s| ≤ (|lam - μ| * S_W + M_f) * expSq (a / (2 * ν)) s := by
    intro s hs
    calc |(lam - μ) * W s + h_frc s| ≤ |(lam - μ) * W s| + |h_frc s| := abs_add_le _ _
      _ = |lam - μ| * |W s| + |h_frc s| := by rw [abs_mul]
      _ ≤ |lam - μ| * (S_W * expSq (a / (2 * ν)) s) + M_f * expSq (a / (2 * ν)) s :=
          add_le_add (mul_le_mul_of_nonneg_left (hW_by_SW s hs) (abs_nonneg _)) (hfrc_bd s hs)
      _ = (|lam - μ| * S_W + M_f) * expSq (a / (2 * ν)) s := by ring
  have hcomb_cont : ContinuousOn (fun s => (lam - μ) * W s + h_frc s) (Icc 0 x_c) :=
    (continuousOn_const.mul hWc).add hfrcc
  have hlm_le2 : |lam - μ| ≤ 2 := by
    calc |lam - μ| ≤ |lam| + |μ| := abs_sub _ _
      _ = |lam| + μ := by rw [abs_of_pos hμ0]
      _ ≤ 2 := by linarith only [hlam, hμ1]
  have hSW_le : S_W ≤ 2 * M_f / a := by
    have hpt : ∀ x ∈ Icc 0 x_c, gw (a / ν) x * |W x| ≤ (|lam - μ| * S_W + M_f) / a := by
      intro x hx
      have h2 := (coldK_weighted_bound ha hν0 (by positivity) hcomb_cont hcomb_bd hx).2
      rw [← (hW_eq x hx).2] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (gw_pos (a / ν) x).le
      have he : gw (a / ν) x * (((|lam - μ| * S_W + M_f) / a) * expSq (a / (2 * ν)) x) =
          (|lam - μ| * S_W + M_f) / a := by
        calc gw (a / ν) x * (((|lam - μ| * S_W + M_f) / a) * expSq (a / (2 * ν)) x)
            = ((|lam - μ| * S_W + M_f) / a) * (expSq (a / ν / 2) x * gw (a / ν) x) := by
                rw [div_div, mul_comm ν 2]; ring
          _ = (|lam - μ| * S_W + M_f) / a := by rw [expSq_mul_gw, mul_one]
      rwa [he] at h3
    have hsup : S_W ≤ (|lam - μ| * S_W + M_f) / a :=
      Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hpt x hx) (by positivity)
    have h1 : |lam - μ| * S_W ≤ (a / 2) * S_W :=
      mul_le_mul_of_nonneg_right (by linarith only [hlm_le2, ha800]) hSW0
    rw [le_div_iff₀ ha] at hsup ⊢
    linarith only [hsup, h1]
  have hW'_nat : ∀ x ∈ Icc 0 x_c, gw (a / ν) x * |W' x| ≤ 4 * M_f := by
    intro x hx
    have h1 := (coldK_weighted_bound ha hν0 (by positivity) hcomb_cont hcomb_bd hx).1
    rw [(hW_eq x hx).1, abs_mul, abs_mul, abs_of_pos hν0, abs_of_pos (gw_pos _ _)] at h1
    have h2 : gw (a / ν) x * |W' x| ≤ ν⁻¹ * ((|lam - μ| * S_W + M_f) * x) := by
      have : a * ν⁻¹ = a / ν := by ring
      rw [← this, ← div_eq_inv_mul, le_div_iff₀ hν0, mul_comm]; exact h1
    have h3 : |lam - μ| * S_W ≤ M_f := by
      calc |lam - μ| * S_W ≤ 2 * (2 * M_f / a) :=
            mul_le_mul hlm_le2 hSW_le hSW0 (by norm_num)
        _ = (4 / a) * M_f := by ring
        _ ≤ 1 * M_f := mul_le_mul_of_nonneg_right (by rw [div_le_one ha]; linarith only [ha800]) hMf0
        _ = M_f := one_mul _
    have h4 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
    have hx1 : x ≤ 1 := hx.2.trans hxc1
    calc gw (a / ν) x * |W' x| ≤ ν⁻¹ * ((|lam - μ| * S_W + M_f) * x) := h2
      _ ≤ 2 * ((M_f + M_f) * 1) :=
          mul_le_mul h4 (mul_le_mul (by linarith only [h3]) hx1 hx.1 (by positivity))
            (mul_nonneg (by positivity) hx.1) (by norm_num)
      _ = 4 * M_f := by ring
  -- Convert `expSq (a / (2 * ν)) x ≤ 14400 * P ^ 2` for unweighted `|W(x_c)|` and `|W'(x)|`
  have hexp_P2 : exp (a / (2 * ν)) ≤ 14400 * P ^ 2 := by
    have hL0 : 0 ≤ 1 / ν := by positivity
    have hL2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith only [hν1]
    have hea : exp (a / 2) ≤ 120 * P := by
      have := mul_le_mul_of_nonneg_right H.hm1.1 (exp_pos (a / 2)).le
      have e : P * exp (-(a / 2)) * exp (a / 2) = P := by rw [mul_assoc, ← exp_add]; simp
      rw [e] at this; linarith only [this]
    have heq : exp (a / (2 * ν)) = exp (a / 2) ^ (1 / ν) := by rw [← Real.exp_mul]; congr 1; ring
    rw [heq]
    calc exp (a / 2) ^ (1 / ν) ≤ (120 * P) ^ (1 / ν) := rpow_le_rpow (exp_pos _).le hea hL0
      _ ≤ (120 * P) ^ (2 : ℝ) := rpow_le_rpow_of_exponent_le (by linarith only [hP1]) hL2
      _ = 14400 * P ^ 2 := by rw [Real.rpow_two]; ring
  have hMf_P2 : 4 * M_f * (14400 * P ^ 2) ≤ 1 := by
    have he : 4 * M_f * (14400 * P ^ 2) =
        8 * 14400 * Cq * Cp * P ^ (-(95 : ℝ)) := by
      have hP95 : P ^ (-(97 : ℝ)) * P ^ 2 = P ^ (-(95 : ℝ)) := by
        rw [← rpow_natCast P 2, ← rpow_add hP0]; congr 1; push_cast; ring
      calc 4 * M_f * (14400 * P ^ 2) = 8 * 14400 * Cq * Cp * (P ^ (-(97 : ℝ)) * P ^ 2) := by
            simp only [M_f]; ring
        _ = 8 * 14400 * Cq * Cp * P ^ (-(95 : ℝ)) := by rw [hP95]
    rw [he]; exact hP_W_err
  have hW_xc_le1 : |W x_c| ≤ 1 := by
    have h1 := hW_by_SW x_c ⟨hxc0, le_rfl⟩
    have hex : expSq (a / (2 * ν)) x_c ≤ exp (a / (2 * ν)) := by
      unfold expSq; apply exp_le_exp.mpr
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hxc0 hxc1)
    have hSW_4Mf : S_W ≤ 4 * M_f := hSW_le.trans (by
      rw [div_le_iff₀ ha]; nlinarith only [hMf0, ha800])
    calc |W x_c| ≤ (4 * M_f) * (14400 * P ^ 2) :=
          h1.trans (mul_le_mul hSW_4Mf (hex.trans hexp_P2) (exp_pos _).le (by positivity))
      _ ≤ 1 := hMf_P2
  have hW'_le1 : ∀ x ∈ Icc 0 x_c, |W' x| ≤ 1 := by
    intro x hx
    have h1 := hW'_nat x hx
    have hex : expSq (a / (2 * ν)) x ≤ exp (a / (2 * ν)) := by
      unfold expSq; apply exp_le_exp.mpr
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx.1 (hx.2.trans hxc1))
    have h2 : |W' x| ≤ (4 * M_f) * expSq (a / (2 * ν)) x := by
      have hexp_pos : 0 < expSq (a / (2 * ν)) x := exp_pos _
      have := mul_le_mul_of_nonneg_left h1 hexp_pos.le
      have he : expSq (a / (2 * ν)) x * (gw (a / ν) x * |W' x|) = |W' x| := by
        calc expSq (a / (2 * ν)) x * (gw (a / ν) x * |W' x|)
            = (expSq (a / ν / 2) x * gw (a / ν) x) * |W' x| := by rw [div_div, mul_comm ν 2]; ring
          _ = |W' x| := by rw [expSq_mul_gw, one_mul]
      rwa [he, mul_comm] at this
    exact (h2.trans (mul_le_mul_of_nonneg_left (hex.trans hexp_P2) (by positivity))).trans hMf_P2
  have h4Mf_le_μ : 4 * M_f ≤ μ := by
    have hP95_le : P ^ (-(97 : ℝ)) ≤ P ^ (-(95 : ℝ)) * P ^ (-(1 / ν)) := by
      have hL2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith only [hν1]
      rw [← rpow_add hP0]
      exact rpow_le_rpow_of_exponent_le hP1 (by linarith only [hL2])
    have h1 : 4 * M_f ≤ (8 * 10 ^ 5 * Cq * Cp * P ^ (-(95 : ℝ))) * (P ^ (-(1 / ν)) / 10 ^ 5) := by
      calc 4 * M_f = 8 * Cq * Cp * P ^ (-(97 : ℝ)) := by simp only [M_f]; ring
        _ ≤ 8 * Cq * Cp * (P ^ (-(95 : ℝ)) * P ^ (-(1 / ν))) :=
            mul_le_mul_of_nonneg_left hP95_le (by positivity)
        _ = (8 * 10 ^ 5 * Cq * Cp * P ^ (-(95 : ℝ))) * (P ^ (-(1 / ν)) / 10 ^ 5) := by ring
    calc 4 * M_f ≤ 1 * (P ^ (-(1 / ν)) / 10 ^ 5) :=
          h1.trans (mul_le_mul_of_nonneg_right hP_W_nat (by positivity))
      _ = P ^ (-(1 / ν)) / 10 ^ 5 := one_mul _
      _ ≤ μ := H.hμ.1
  -- Kummer smallness & scale comparison at `s_c`
  set s_c : ℝ := a * x_c ^ 2 / (2 * ν)
  have hsc0 : 0 ≤ s_c := by positivity
  have hsc_le_a : s_c ≤ a := by
    have hx2 : x_c ^ 2 ≤ 1 := pow_le_one₀ hxc0 hxc1
    have : a * x_c ^ 2 ≤ a := by nlinarith only [hx2, ha]
    exact (div_le_div_of_nonneg_right this (by positivity)).trans
      (by rw [div_le_iff₀ (by positivity)]; nlinarith only [hν1, ha])
  have hdiff_sc : a / (2 * ν) - s_c ≤ 1 := by
    have h1mx : 1 - x_c ≤ (100 * log P + 2) / P := by
      have hc0 : -5 / 4 ≤ innerC0 ∧ innerC0 ≤ 1 := innerC0_bounds
      have hxeq : 1 - x_c = (100 * log P + innerC0) / P := by
        simp only [x_c, stripX]; ring
      rw [hxeq]
      exact div_le_div_of_nonneg_right (by linarith only [hc0.2]) hP0.le
    have h1mx2 : 1 - x_c ^ 2 ≤ (200 * log P + 4) / P := by
      have : 1 - x_c ^ 2 = (1 + x_c) * (1 - x_c) := by ring
      rw [this]
      calc (1 + x_c) * (1 - x_c) ≤ 2 * ((100 * log P + 2) / P) :=
            mul_le_mul (by linarith only [hxc1]) h1mx (by linarith only [hxc1]) (by norm_num)
        _ = (200 * log P + 4) / P := by ring
    have heq : a / (2 * ν) - s_c = a * (1 - x_c ^ 2) / (2 * ν) := by simp only [s_c]; ring
    rw [heq, div_le_one (by positivity)]
    calc a * (1 - x_c ^ 2) ≤ a * ((200 * log P + 4) / P) :=
          mul_le_mul_of_nonneg_left h1mx2 ha.le
      _ = a * (200 * log P + 4) / P := by ring
      _ ≤ ν := by rw [div_le_iff₀ hP0]; exact hP_xc_diff
      _ ≤ 2 * ν := by linarith only [hν0]
  obtain ⟨hμG_lo, hμG_hi⟩ := kumG_sc_bounds ha800 hν1 hν2 hP1 hxc0 hxc1 H.hm1.1 H.hm1.2
    H.hμ.1 H.hμ.2 hdiff_sc
  have hblam_abs : |b_lam| ≤ (|lam| + μ) / (2 * a) := by
    simp only [b_lam, abs_div, abs_of_pos (by linarith only [ha] : 0 < 2 * a)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc |lam - μ| ≤ |lam| + |μ| := abs_sub _ _
      _ = |lam| + μ := by rw [abs_of_pos hμ0]
  have hblam_small : |b_lam| * (4 * s_c + 3) ≤ 1 / 24 := by
    have h1 : 4 * s_c + 3 ≤ 4 * a + 3 := by linarith only [hsc_le_a]
    calc |b_lam| * (4 * s_c + 3) ≤ ((|lam| + μ) / (2 * a)) * (4 * a + 3) :=
          mul_le_mul hblam_abs h1 (by positivity) (by positivity)
      _ ≤ 1 / 24 := hP_b_small
  obtain ⟨hb_norm, hkumW_sc⟩ := kumW_small_of_b hsc0 hblam_small
  have hbn : ‖(b_lam : ℂ)‖ = |b_lam| := by rw [Complex.norm_real, Real.norm_eq_abs]
  -- Core bounds `(A)` `|c * b_lam| * kumG s_c` and `(B)` `|c * b_lam| / μ` for BOTH modes
  have hcb_bounds :
      |c * b_lam| * kumG s_c ≤ (4 * (N_mode + 1) + B_cb * 10 ^ 12) * (a + 1) ^ 28 ∧
      |c * b_lam| ≤ (4 * (N_mode + 1) * 10 ^ 12 + B_cb) * (a + 1) ^ 34 * μ := by
    have ha_pow22 : (a + 1) ^ 22 ≤ (a + 1) ^ 28 := pow_le_pow_right₀ ha1 (by norm_num)
    have ha_pow22' : (a + 1) ^ 22 ≤ (a + 1) ^ 34 := pow_le_pow_right₀ ha1 (by norm_num)
    have ha_pow0 : (1 : ℝ) ≤ (a + 1) ^ 22 := one_le_pow₀ ha1
    have ha6 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ ha.le (by linarith only [ha]) 6
    have ha5 : a ^ 5 ≤ (a + 1) ^ 12 := (pow_le_pow_left₀ ha.le (by linarith only [ha]) 5).trans
      (pow_le_pow_right₀ ha1 (by norm_num))
    have hG_pos : 0 < kumG s_c := by
      have : 0 < 1 / (10 ^ 12 * a ^ 5) := by positivity
      have h1 : 0 < μ * kumG s_c := lt_of_lt_of_le this hμG_lo
      exact pos_of_mul_pos_right h1 hμ0.le
    rcases hmode_case with hA | hS
    · have hA' : |c * b_lam| ≤ B_cb * (a + 1) ^ 22 * μ := hA
      constructor
      · calc |c * b_lam| * kumG s_c ≤ (B_cb * (a + 1) ^ 22 * μ) * kumG s_c :=
              mul_le_mul_of_nonneg_right hA' hG_pos.le
          _ = B_cb * (a + 1) ^ 22 * (μ * kumG s_c) := by ring
          _ ≤ B_cb * (a + 1) ^ 22 * (10 ^ 12 * a ^ 6) :=
              mul_le_mul_of_nonneg_left hμG_hi (by positivity)
          _ ≤ B_cb * (a + 1) ^ 22 * (10 ^ 12 * (a + 1) ^ 6) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha6 (by norm_num)) (by positivity)
          _ = B_cb * 10 ^ 12 * (a + 1) ^ 28 := by ring
          _ ≤ (4 * (N_mode + 1) + B_cb * 10 ^ 12) * (a + 1) ^ 28 := by
              have : 0 ≤ 4 * (N_mode + 1) * (a + 1) ^ 28 := by positivity
              linarith only [this]
      · calc |c * b_lam| ≤ B_cb * (a + 1) ^ 22 * μ := hA'
          _ ≤ B_cb * (a + 1) ^ 34 * μ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_pow22' hBcb) hμ0.le
          _ ≤ (4 * (N_mode + 1) * 10 ^ 12 + B_cb) * (a + 1) ^ 34 * μ := by
              have : 0 ≤ 4 * (N_mode + 1) * 10 ^ 12 * (a + 1) ^ 34 * μ := by positivity
              linarith only [this]
    · -- Weak case: `4 ≤ |b_lam| * kumG s_c` -> `|K_lam x_c| ≥ (1/4) |b_lam| kumG s_c`
      have hMs := kumM_small (b := (b_lam : ℂ)) (s := s_c) hb_norm hsc0
      have hK_norm : ‖kumM (b_lam : ℂ) s_c‖ = |K_lam x_c| := by
        rw [hK_eq x_c]
        have him := kumM_ofReal_im b_lam s_c
        rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, Real.sqrt_mul_self_eq_abs]
      have hK_lo : (1 / 4) * |b_lam| * kumG s_c ≤ |K_lam x_c| := by
        have hrem : 4 * ‖(b_lam : ℂ)‖ ^ 2 * kumW (b_lam : ℂ) s_c * kumG s_c ≤
            (1 / 2) * |b_lam| * kumG s_c := by
          have he : 4 * ‖(b_lam : ℂ)‖ ^ 2 * kumW (b_lam : ℂ) s_c * kumG s_c =
              (4 * ‖(b_lam : ℂ)‖ * kumW (b_lam : ℂ) s_c) * (‖(b_lam : ℂ)‖ * kumG s_c) := by ring
          rw [he, hbn]
          calc (4 * |b_lam| * kumW (b_lam : ℂ) s_c) * (|b_lam| * kumG s_c)
              ≤ (1 / 2) * (|b_lam| * kumG s_c) :=
                mul_le_mul_of_nonneg_right (by rwa [hbn] at hkumW_sc) (by positivity)
            _ = (1 / 2) * |b_lam| * kumG s_c := by ring
        have h1 : ‖(b_lam : ℂ) * (kumG s_c : ℂ)‖ - 1 - ‖kumM (b_lam : ℂ) s_c‖ ≤
            ‖kumM (b_lam : ℂ) s_c - 1 - (b_lam : ℂ) * (kumG s_c : ℂ)‖ := by
          have ht1 := norm_sub_norm_le ((b_lam : ℂ) * (kumG s_c : ℂ)) (kumM (b_lam : ℂ) s_c - 1)
          have ht2 : ‖kumM (b_lam : ℂ) s_c - 1‖ ≤ ‖kumM (b_lam : ℂ) s_c‖ + 1 := by
            have := norm_sub_le (kumM (b_lam : ℂ) s_c) (1 : ℂ); rwa [norm_one] at this
          rw [norm_sub_rev ((b_lam : ℂ) * (kumG s_c : ℂ))] at ht1
          linarith only [ht1, ht2]
        have hbnG : ‖(b_lam : ℂ) * (kumG s_c : ℂ)‖ = |b_lam| * kumG s_c := by
          rw [norm_mul, hbn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hG_pos]
        rw [hbnG, hK_norm] at h1
        linarith only [h1, hMs, hrem, hS]
      have hu_xc : |u x_c| ≤ N_mode * (a + 1) ^ 22 := by
        have h := hw_xc; rwa [(h1_0 x_c hxc0).2] at h
      have hcK_bd : |c| * |K_lam x_c| ≤ (N_mode + 1) * (a + 1) ^ 22 := by
        have h1 : c * K_lam x_c = u x_c - W x_c := by simp only [W]; ring
        have h2 : |c| * |K_lam x_c| ≤ |u x_c| + |W x_c| := by
          rw [← abs_mul, h1]; exact abs_sub _ _
        linarith only [h2, hu_xc, hW_xc_le1, ha_pow0]
      have hcbG : |c * b_lam| * kumG s_c ≤ 4 * (N_mode + 1) * (a + 1) ^ 22 := by
        rw [abs_mul]
        have h1 := mul_le_mul_of_nonneg_left hK_lo (abs_nonneg c)
        linarith only [h1, hcK_bd]
      constructor
      · calc |c * b_lam| * kumG s_c ≤ 4 * (N_mode + 1) * (a + 1) ^ 22 := hcbG
          _ ≤ 4 * (N_mode + 1) * (a + 1) ^ 28 :=
              mul_le_mul_of_nonneg_left ha_pow22 (by positivity)
          _ ≤ (4 * (N_mode + 1) + B_cb * 10 ^ 12) * (a + 1) ^ 28 := by
              have : 0 ≤ B_cb * 10 ^ 12 * (a + 1) ^ 28 := by positivity
              linarith only [this]
      · have hinvG : (kumG s_c)⁻¹ ≤ 10 ^ 12 * a ^ 5 * μ := by
          rw [inv_eq_one_div, div_le_iff₀ hG_pos]
          have : 1 / (10 ^ 12 * a ^ 5) / μ ≤ kumG s_c := by
            rw [div_le_iff₀ hμ0, mul_comm (kumG s_c)]; exact hμG_lo
          calc (1 : ℝ) = (10 ^ 12 * a ^ 5 * μ) * (1 / (10 ^ 12 * a ^ 5) / μ) := by
                field_simp [ha.ne', hμ0.ne']
            _ ≤ (10 ^ 12 * a ^ 5 * μ) * kumG s_c :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = 10 ^ 12 * a ^ 5 * μ * kumG s_c := by ring
        calc |c * b_lam| = (|c * b_lam| * kumG s_c) * (kumG s_c)⁻¹ := by field_simp [hG_pos.ne']
          _ ≤ (4 * (N_mode + 1) * (a + 1) ^ 22) * (10 ^ 12 * a ^ 5 * μ) :=
              mul_le_mul hcbG hinvG (inv_nonneg.mpr hG_pos.le) (by positivity)
          _ ≤ (4 * (N_mode + 1) * (a + 1) ^ 22) * (10 ^ 12 * (a + 1) ^ 12 * μ) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha5 (by norm_num)) hμ0.le)
                (by positivity)
          _ = 4 * (N_mode + 1) * 10 ^ 12 * (a + 1) ^ 34 * μ := by ring
          _ ≤ (4 * (N_mode + 1) * 10 ^ 12 + B_cb) * (a + 1) ^ 34 * μ := by
              have : 0 ≤ B_cb * (a + 1) ^ 34 * μ := by positivity
              linarith only [this]
  -- Pointwise Kummer derivative bound `|(kumM1 b s).re| ≤ 2 * |b| * kumF s` for `s ∈ [0, s_c]`
  have hM1_bd : ∀ s ∈ Icc 0 s_c, |(kumM1 (b_lam : ℂ) s).re| ≤ 2 * |b_lam| * kumF s := by
    intro s hs
    have hW_le : kumW (b_lam : ℂ) s ≤ kumW (b_lam : ℂ) s_c := by
      unfold kumW
      exact kum_weight_mono (b_lam : ℂ) (Nat.add_le_add_right (Nat.ceil_mono (by linarith only [hs.2])) 1)
    have h1 := kumM1_small (b := (b_lam : ℂ)) (s := s) hb_norm hs.1
    have hF0 : 0 ≤ kumF s := (kumF_pos hs.1).le
    have hrem : 4 * ‖(b_lam : ℂ)‖ ^ 2 * kumW (b_lam : ℂ) s * kumF s ≤ (1 / 2) * |b_lam| * kumF s := by
      have he : 4 * ‖(b_lam : ℂ)‖ ^ 2 * kumW (b_lam : ℂ) s * kumF s =
          (4 * ‖(b_lam : ℂ)‖ * kumW (b_lam : ℂ) s) * (‖(b_lam : ℂ)‖ * kumF s) := by ring
      rw [he, hbn]
      have h2 : 4 * |b_lam| * kumW (b_lam : ℂ) s ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left hW_le (by positivity)).trans (by rwa [hbn] at hkumW_sc)
      calc (4 * |b_lam| * kumW (b_lam : ℂ) s) * (|b_lam| * kumF s)
          ≤ (1 / 2) * (|b_lam| * kumF s) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (1 / 2) * |b_lam| * kumF s := by ring
    have hnorm : ‖kumM1 (b_lam : ℂ) s‖ ≤ 2 * |b_lam| * kumF s := by
      have ht : ‖kumM1 (b_lam : ℂ) s‖ - ‖(b_lam : ℂ) * (kumF s : ℂ)‖ ≤
          ‖kumM1 (b_lam : ℂ) s - (b_lam : ℂ) * (kumF s : ℂ)‖ := norm_sub_norm_le _ _
      have hbF : ‖(b_lam : ℂ) * (kumF s : ℂ)‖ = |b_lam| * kumF s := by
        rw [norm_mul, hbn, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hF0]
      rw [hbF] at ht
      nlinarith only [ht, h1, hrem, abs_nonneg b_lam, hF0]
    exact (Complex.abs_re_le_norm _).trans hnorm
  have hu'_norm_eq : ∀ x ∈ Icc 0 x_c,
      ‖ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ = |u' x| := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hxp
    · rw [hu'_dom.2.1, norm_zero, hu'_0, abs_zero]
    · exact (h1_d x hxp).2.2
  have hu'_split : ∀ x ∈ Icc 0 x_c, |u' x| ≤ |c * K_lam' x| + |W' x| := by
    intro x _
    have he : u' x = c * K_lam' x + W' x := by simp only [W']; ring
    rw [he]; exact abs_add_le _ _
  -- Assemble BOTH conclusions: natural fuel derivative bound + cold fuel TV
  constructor
  · intro x hx
    rw [hu'_norm_eq x hx]
    have hx_sc : a * x ^ 2 / (2 * ν) ∈ Icc 0 s_c := by
      refine ⟨by positivity, div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 2) ha.le) (by positivity)⟩
    have hK'_nat : gw (a / ν) x * |c * K_lam' x| ≤ 24 * a * |c * b_lam| := by
      have hx0 : 0 ≤ x := hx.1
      rw [hK'_eq x, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a * x / ν)]
      have hm1 := hM1_bd _ hx_sc
      have hf6 := kumF_le_six_exp hx_sc.1
      have hge : gw (a / ν) x * exp (a * x ^ 2 / (2 * ν)) = 1 := by
        have : exp (a * x ^ 2 / (2 * ν)) = expSq (a / ν / 2) x := by unfold expSq; congr 1; ring
        rw [this, mul_comm, expSq_mul_gw]
      have hx_le : x / ν ≤ 2 := by
        rw [div_le_iff₀ hν0]; linarith only [hx.2, hxc1, hν1]
      calc gw (a / ν) x * (|c| * (a * x / ν * |(kumM1 (b_lam : ℂ) (a * x ^ 2 / (2 * ν))).re|))
          ≤ gw (a / ν) x * (|c| * (a * x / ν * (2 * |b_lam| * (6 * exp (a * x ^ 2 / (2 * ν)))))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hm1.trans (mul_le_mul_of_nonneg_left hf6 (by positivity)))
                (by positivity)) (abs_nonneg _)) (gw_pos _ _).le
        _ = 12 * a * (x / ν) * (|c| * |b_lam|) * (gw (a / ν) x * exp (a * x ^ 2 / (2 * ν))) := by ring
        _ = 12 * a * (x / ν) * |c * b_lam| := by rw [hge, mul_one, abs_mul]
        _ ≤ 12 * a * 2 * |c * b_lam| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_le (by positivity)) (abs_nonneg _)
        _ = 24 * a * |c * b_lam| := by ring
    have hK'_nat2 : 24 * a * |c * b_lam| ≤
        24 * (4 * (N_mode + 1) * 10 ^ 12 + B_cb) * (a + 1) ^ 35 * μ := by
      calc 24 * a * |c * b_lam| ≤ 24 * (a + 1) * ((4 * (N_mode + 1) * 10 ^ 12 + B_cb) * (a + 1) ^ 34 * μ) :=
            mul_le_mul (by linarith only [ha]) hcb_bounds.2 (abs_nonneg _) (by positivity)
        _ = 24 * (4 * (N_mode + 1) * 10 ^ 12 + B_cb) * (a + 1) ^ 35 * μ := by ring
    have hW'_μ : gw (a / ν) x * |W' x| ≤ (a + 1) ^ 35 * μ := by
      have hp35 : (1 : ℝ) ≤ (a + 1) ^ 35 := one_le_pow₀ ha1
      calc gw (a / ν) x * |W' x| ≤ 4 * M_f := hW'_nat x hx
        _ ≤ μ := h4Mf_le_μ
        _ ≤ (a + 1) ^ 35 * μ := le_mul_of_one_le_left hμ0.le hp35
    calc gw (a / ν) x * |u' x| ≤ gw (a / ν) x * (|c * K_lam' x| + |W' x|) :=
          mul_le_mul_of_nonneg_left (hu'_split x hx) (gw_pos _ _).le
      _ = gw (a / ν) x * |c * K_lam' x| + gw (a / ν) x * |W' x| := by ring
      _ ≤ 24 * (4 * (N_mode + 1) * 10 ^ 12 + B_cb) * (a + 1) ^ 35 * μ + (a + 1) ^ 35 * μ :=
          add_le_add (hK'_nat.trans hK'_nat2) hW'_μ
      _ = (24 * (4 * (N_mode + 1) * 10 ^ 12 + B_cb) + 1) * (a + 1) ^ 35 * μ := by ring
  · -- Cold fuel TV via FTC on `2 * |c * b_lam| * kumG (a x^2 / (2 ν))` + `∫ |W'| ≤ 1`
    have hnorm_eq_uIcc : EqOn (fun x => ‖ouRepD ha (w : Lp ℂ 2 (ouMeasure a) ×
        Lp ℂ 2 (ouMeasure a)).1 x‖) (fun x => |u' x|) (uIcc 0 x_c) := by
      intro x hx; rw [uIcc_of_le hxc0] at hx; exact hu'_norm_eq x hx
    rw [intervalIntegral.integral_congr hnorm_eq_uIcc]
    have hG_deriv : ∀ x, HasDerivAt (fun t => 2 * |c * b_lam| * kumG (a * t ^ 2 / (2 * ν)))
        (2 * |c * b_lam| * ((a * x / ν) * kumF (a * x ^ 2 / (2 * ν)))) x := by
      intro x
      have harg : HasDerivAt (fun t : ℝ => a * t ^ 2 / (2 * ν)) (a * x / ν) x := by
        have := ((hasDerivAt_pow 2 x).const_mul a).div_const (2 * ν)
        refine this.congr_deriv ?_; field_simp [hν0.ne']; ring
      have hc1 := (kumG_hasDerivAt (a * x ^ 2 / (2 * ν))).comp x harg
      refine (hc1.const_mul (2 * |c * b_lam|)).congr_deriv ?_; ring
    have hF_cont : Continuous fun x => 2 * |c * b_lam| * ((a * x / ν) * kumF (a * x ^ 2 / (2 * ν))) := by
      have hFc : Continuous kumF := continuous_iff_continuousAt.mpr fun s => (kumF_hasDerivAt s).continuousAt
      fun_prop
    have hmono : ∫ x in (0 : ℝ)..x_c, |u' x| ≤
        ∫ x in (0 : ℝ)..x_c, (2 * |c * b_lam| * ((a * x / ν) * kumF (a * x ^ 2 / (2 * ν))) + 1) := by
      refine intervalIntegral.integral_mono_on hxc0
        (hu'_cont.abs.intervalIntegrable_of_Icc hxc0)
        ((hF_cont.add continuous_const).intervalIntegrable _ _) fun x hx => ?_
      have hx_sc : a * x ^ 2 / (2 * ν) ∈ Icc 0 s_c :=
        ⟨by positivity, div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 2) ha.le) (by positivity)⟩
      have hK_x : |c * K_lam' x| ≤ 2 * |c * b_lam| * ((a * x / ν) * kumF (a * x ^ 2 / (2 * ν))) := by
        have hx0 : 0 ≤ x := hx.1
        rw [hK'_eq x, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a * x / ν)]
        have hm1 := hM1_bd _ hx_sc
        calc |c| * (a * x / ν * |(kumM1 (b_lam : ℂ) (a * x ^ 2 / (2 * ν))).re|)
            ≤ |c| * (a * x / ν * (2 * |b_lam| * kumF (a * x ^ 2 / (2 * ν)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm1 (by positivity)) (abs_nonneg _)
          _ = 2 * (|c| * |b_lam|) * ((a * x / ν) * kumF (a * x ^ 2 / (2 * ν))) := by ring
          _ = 2 * |c * b_lam| * ((a * x / ν) * kumF (a * x ^ 2 / (2 * ν))) := by rw [abs_mul]
      exact (hu'_split x hx).trans (add_le_add hK_x (hW'_le1 x hx))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hG_deriv x)
      (hF_cont.intervalIntegrable 0 x_c)
    rw [intervalIntegral.integral_add (hF_cont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), hftc,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hmono
    rw [show a * (0 : ℝ) ^ 2 / (2 * ν) = 0 by ring, kumG_zero', mul_zero, sub_zero] at hmono
    have hp28 : (1 : ℝ) ≤ (a + 1) ^ 28 := one_le_pow₀ ha1
    have h1 : 2 * |c * b_lam| * kumG s_c ≤
        2 * (4 * (N_mode + 1) + B_cb * 10 ^ 12) * (a + 1) ^ 28 := by
      calc 2 * |c * b_lam| * kumG s_c = 2 * (|c * b_lam| * kumG s_c) := by ring
        _ ≤ 2 * ((4 * (N_mode + 1) + B_cb * 10 ^ 12) * (a + 1) ^ 28) :=
            mul_le_mul_of_nonneg_left hcb_bounds.1 (by norm_num)
        _ = 2 * (4 * (N_mode + 1) + B_cb * 10 ^ 12) * (a + 1) ^ 28 := by ring
    have h2 : x_c ≤ (a + 1) ^ 28 := hxc1.trans hp28
    linarith only [hmono, h1, h2]

/-- **Fuel total variation on any fixed interval `[0, R_end]`** (`centralspacev4:fuelTV`):
splits `[0, R_end]` across the cold interval `[0, x_c]`, the strip `[x_c, x_h]`, and the hot
segment `[x_h, R_end]` (when `R_end > x_h`). -/
lemma fuel_tv_on_Icc_at {a P K_h N_tv N_mode N_h R_end : ℝ}
    (ha : 0 < a) (hP1 : 1 ≤ P) (hP_a : log P ≤ a)
    (hKh : 100 ≤ K_h) (_hNtv : 0 ≤ N_tv) (hNmode : 0 ≤ N_mode) (hNh : 0 ≤ N_h) (hR0 : 0 ≤ R_end)
    {u1 : ouDomain ha}
    (hxc0 : 0 ≤ stripX P (-(100 * log P))) (hxc1 : stripX P (-(100 * log P)) ≤ 1)
    (hxh1 : 1 ≤ xof P innerC0 (K_h * log P))
    (hcold : (∫ x in (0 : ℝ)..stripX P (-(100 * log P)), ‖ouRepD ha u1 x‖) ≤ N_tv)
    (hstrip : ∀ η : ℝ, |η| ≤ K_h * log P →
      ‖ouRepD ha u1 (xof P innerC0 η) / (P : ℂ)‖ ≤ N_mode)
    (hhot : ∀ x ≥ xof P innerC0 (K_h * log P),
      ‖ouRepD ha u1 x‖ ≤ N_h * (1 + x) ^ (-(1 / 2 : ℝ))) :
    (∫ x in (0 : ℝ)..R_end, ‖ouRepD ha u1 x‖) ≤
      N_tv + N_mode * (K_h + 100) * a + N_h * R_end := by
  have hP0 : 0 < P := by linarith only [hP1]
  have hlogP0 : 0 ≤ log P := Real.log_nonneg hP1
  set x_c := stripX P (-(100 * log P))
  set x_h := xof P innerC0 (K_h * log P)
  have hcont : ContinuousOn (fun x => ‖ouRepD ha u1 x‖) (Ici 0) :=
    (ouRep_domain ha u1).1.norm
  have hint_all : ∀ {p q : ℝ}, 0 ≤ p → 0 ≤ q →
      IntervalIntegrable (fun x => ‖ouRepD ha u1 x‖) volume p q := fun hp hq =>
    (hcont.mono fun x hx => le_trans (le_min hp hq) (by
      rw [uIcc] at hx; exact hx.1)).intervalIntegrable
  have hxc_eq : x_c = xof P innerC0 (-(100 * log P)) := rfl
  have hxc_le_xh : x_c ≤ x_h := hxc1.trans hxh1
  -- Strip bound on `[x_c, x_h]`
  have hstrip_int : ∫ x in x_c..x_h, ‖ouRepD ha u1 x‖ ≤ N_mode * (K_h + 100) * a := by
    have hpt : ∀ x ∈ uIcc x_c x_h, ‖‖ouRepD ha u1 x‖‖ ≤ N_mode * P := by
      intro x hx
      rw [uIcc_of_le hxc_le_xh] at hx
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      set η := innerC0 + P * (x - 1)
      have hxη : x = xof P innerC0 η := by simp only [η, xof]; field_simp [hP0.ne']; ring
      have hη_lo : -(100 * log P) ≤ η := by
        have h1 : (-(100 * log P) - innerC0) / P ≤ x - 1 := by
          have := hx.1; simp only [x_c, stripX] at this; linarith only [this]
        rw [div_le_iff₀ hP0] at h1; simp only [η]; linarith only [h1]
      have hη_hi : η ≤ K_h * log P := by
        have h1 : x - 1 ≤ (K_h * log P - innerC0) / P := by
          have := hx.2; simp only [x_h, xof] at this; linarith only [this]
        rw [le_div_iff₀ hP0] at h1; simp only [η]; linarith only [h1]
      have hη_abs : |η| ≤ K_h * log P := abs_le.mpr ⟨by nlinarith only [hKh, hlogP0, hη_lo], hη_hi⟩
      have hb := hstrip η hη_abs
      rw [← hxη, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0, div_le_iff₀ hP0] at hb
      exact hb
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := N_mode * P)
      (fun x hx => hpt x (uIoc_subset_uIcc hx))
    have hlen : x_h - x_c = (K_h + 100) * log P / P := by
      simp only [x_h, x_c, xof, stripX]; ring
    have h1 := (Real.le_norm_self _).trans hnorm
    rw [abs_of_nonneg (sub_nonneg.mpr hxc_le_xh), hlen] at h1
    calc ∫ x in x_c..x_h, ‖ouRepD ha u1 x‖ ≤ N_mode * P * ((K_h + 100) * log P / P) := h1
      _ = N_mode * (K_h + 100) * log P := by field_simp [hP0.ne']
      _ ≤ N_mode * (K_h + 100) * a :=
          mul_le_mul_of_nonneg_left hP_a (by positivity)
  -- Compare `R_end` against `x_h`
  have hmono_nonneg : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q →
      (∫ x in (0 : ℝ)..p, ‖ouRepD ha u1 x‖) ≤ ∫ x in (0 : ℝ)..q, ‖ouRepD ha u1 x‖ := by
    intro p q hp hpq
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all le_rfl hp) (hint_all hp (hp.trans hpq))]
    have : 0 ≤ ∫ x in p..q, ‖ouRepD ha u1 x‖ :=
      intervalIntegral.integral_nonneg hpq fun _ _ => norm_nonneg _
    linarith only [this]
  have h0_xh : ∫ x in (0 : ℝ)..x_h, ‖ouRepD ha u1 x‖ ≤ N_tv + N_mode * (K_h + 100) * a := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all le_rfl hxc0)
      (hint_all hxc0 (by linarith only [hxh1]))]
    exact add_le_add hcold hstrip_int
  by_cases hR_xh : R_end ≤ x_h
  · have h1 := (hmono_nonneg hR0 hR_xh).trans h0_xh
    have : 0 ≤ N_h * R_end := mul_nonneg hNh hR0
    linarith only [h1, this]
  · push Not at hR_xh
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all le_rfl (by linarith only [hxh1]))
      (hint_all (by linarith only [hxh1]) hR0)]
    have hhot_int : ∫ x in x_h..R_end, ‖ouRepD ha u1 x‖ ≤ N_h * R_end := by
      have hpt : ∀ x ∈ uIoc x_h R_end, ‖‖ouRepD ha u1 x‖‖ ≤ N_h := by
        intro x hx
        rw [uIoc_of_le hR_xh.le] at hx
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have h1 := hhot x hx.1.le
        have hpow : (1 + x) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
          have := rpow_le_rpow_of_exponent_le (by linarith only [hxh1, hx.1] : (1 : ℝ) ≤ 1 + x)
            (by norm_num : -(1 / 2 : ℝ) ≤ 0)
          rwa [rpow_zero] at this
        exact h1.trans (mul_le_of_le_one_right hNh hpow)
      have h1 := (Real.le_norm_self _).trans
        (intervalIntegral.norm_integral_le_of_norm_le_const (C := N_h) hpt)
      rw [abs_of_nonneg (sub_nonneg.mpr hR_xh.le)] at h1
      have hlen : R_end - x_h ≤ R_end := by linarith only [hxh1]
      exact h1.trans (mul_le_mul_of_nonneg_left hlen hNh)
    linarith only [h0_xh, hhot_int]

set_option maxHeartbeats 2000000 in
/-- **Temperature weighted total variation** (`centralspacev4:tempTV`) for ANY fixed polynomial
weight `J ≥ 0`:
`∫_0^∞ (1 + x)^J m(x) |x| ‖ouRepD φ.2 x‖ dx ≤ N_J(a) / P`. -/
theorem temp_tv_at {a ν μ P Cq lam N_col N_D N_mode N_h K_h C_lam J : ℝ}
    {Pr : CoupledProfile} {f f' : ℝ → ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (H : DirectHyp a ν μ P innerC0 Cq Pr.E Pr.F f f')
    (_hPr_μ : Pr.μ = μ) (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hCq0 : 0 ≤ Cq) (hNcol : 0 ≤ N_col) (hND : 0 ≤ N_D) (hNmode : 0 ≤ N_mode) (hNh : 0 ≤ N_h)
    (hClam : 0 ≤ C_lam) (hJ : 0 ≤ J) (hKh : 100 ≤ K_h)
    (haJ : 2 * (J + 1) ≤ a) (hlam_P : |lam| ≤ C_lam / P) (hlam1 : |lam| ≤ 1)
    (hP_xc_a : a * (200 * log P + 4) ≤ P)
    (hP_Ec : 4 * Cq * P ^ (-(96 : ℝ)) ≤ 1)
    (hxh1 : 1 ≤ xof P innerC0 (K_h * log P)) (hxh2 : xof P innerC0 (K_h * log P) ≤ 3 / 2)
    (w : (ouDomain ha).prod (ouDomain ha))
    (hw_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
      (Pr.Rm (ν := ν) (by linarith)) w =
      (lam : ℂ) • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hw_star : star (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
      (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hw_norm : ‖(w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ N_col * (a + 1) ^ 2)
    (hw_f1 : formNormSq ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 ≤
      (N_D * (a + 1) ^ 17) ^ 2)
    (hw_f2 : formNormSq ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 ≤
      (N_D * (a + 1) ^ 17) ^ 2)
    (hstrip_v' : ∀ η : ℝ, |η| ≤ K_h * log P →
      ‖ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2
        (xof P innerC0 η) / (P : ℂ)‖ ≤ N_mode * (a + 1) ^ 22)
    (hhot_v' : ∀ x ≥ xof P innerC0 (K_h * log P),
      ‖ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        N_h * (a + 1) ^ 22 * (|lam| + P ^ (-(2 : ℝ))) * (1 + x) ^ (-(1 / 2 : ℝ))) :
    IntegrableOn (fun x => (1 + x) ^ J * gw a x * |x| *
        ‖ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), (1 + x) ^ J * gw a x * |x| *
          ‖ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        (2 ^ J * (C_lam + 1) * (2 * N_col + 2 * N_D) +
          3 ^ (J + 1) * 360 * (K_h + 100) * N_mode +
          3 ^ (J + 2) * 240 * N_h) * (a + 1) ^ 25 / P := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hPl : 160801 ≤ P := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith only [hPl]
  have hP1 : 1 ≤ P := by linarith only [hPl]
  have ha1 : 1 ≤ a + 1 := by linarith only [ha800]
  have hlogP0 : 0 ≤ log P := Real.log_nonneg hP1
  have hlogPa : log P ≤ a := by
    have := Real.log_le_log hP0 H.hPa.2; rwa [Real.log_exp] at this
  set x_c := stripX P (-(100 * log P))
  set x_h := xof P innerC0 (K_h * log P)
  have hxc0 : 0 ≤ x_c := (xi_minus_facts H).1
  have hxc1 : x_c ≤ 1 := (xi_minus_le_one H).1
  have hxc_lt_xh : x_c ≤ x_h := hxc1.trans hxh1
  set w1 : ouDomain ha := ⟨(w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
    (Submodule.mem_prod.mp w.2).1⟩
  set w2 : ouDomain ha := ⟨(w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
    (Submodule.mem_prod.mp w.2).2⟩
  obtain ⟨h1_0, _⟩ := ouRep_re_of_star ha w1 (congrArg Prod.fst hw_star)
  obtain ⟨h2_0, h2_d⟩ := ouRep_re_of_star ha w2 (congrArg Prod.snd hw_star)
  obtain ⟨_, hode_v⟩ := real_coupled_ode Pr ha hν1 hν2.le hPEc hPFc w hw_star hw_eig
  set u : ℝ → ℝ := fun x => (ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
  set v : ℝ → ℝ := fun x => (ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
  set v' : ℝ → ℝ := fun x => (ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
  have hu_cont : ContinuousOn u (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_spec ha (mem_formDomain_of_ouDomain ha w1)).1
  have hv_cont : ContinuousOn v (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_spec ha (mem_formDomain_of_ouDomain ha w2)).1
  have hv'_dom := ouRep_domain ha w2
  have hv'_cont : ContinuousOn v' (Ici 0) :=
    Complex.continuous_re.comp_continuousOn hv'_dom.1
  have hv'_0 : v' 0 = 0 := by
    change (ouRepD ha (w2 : Lp ℂ 2 (ouMeasure a)) 0).re = 0
    rw [hv'_dom.2.1, Complex.zero_re]
  set G : ℝ → ℝ := fun x => (1 + x) ^ J * gw a x * |x| *
    ‖ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖
  have hG_cont : ContinuousOn G (Ici 0) := by
    have h1 : ContinuousOn (fun x : ℝ => (1 + x) ^ J) (Ici 0) :=
      (continuousOn_const.add continuousOn_id).rpow_const fun x hx =>
        Or.inl (by linarith only [mem_Ici.mp hx] : (0 : ℝ) < 1 + x).ne'
    exact ((h1.mul (continuous_gw a).continuousOn).mul continuousOn_id.abs).mul hv'_dom.1.norm
  have hG_nn' : ∀ x ≥ 0, 0 ≤ G x := fun x hx =>
    mul_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg (by linarith only [hx]) _) (gw_pos _ _).le)
      (abs_nonneg _)) (norm_nonneg _)
  -- 1. Cold bound on `Ioc 0 x_c` via exact Neumann flux
  set Cp : ℝ := (2 * N_col + 2 * N_D) * (a + 1) ^ 17
  have hCp0 : 0 ≤ Cp := by positivity
  have h1_norm : ‖(w1 : Lp ℂ 2 (ouMeasure a))‖ ≤ N_col * (a + 1) ^ 2 := (le_max_left _ _).trans hw_norm
  have h2_norm : ‖(w2 : Lp ℂ 2 (ouMeasure a))‖ ≤ N_col * (a + 1) ^ 2 := (le_max_right _ _).trans hw_norm
  have huv_bd : ∀ t ∈ Icc 0 x_c, gw a t * |u t| ≤ Cp ∧ gw a t * |v t| ≤ Cp := by
    intro t ht
    have hpow : (a + 1) ^ 3 ≤ (a + 1) ^ 17 := pow_le_pow_right₀ ha1 (by norm_num)
    have hcoeff : 2 * (N_col * (a + 1) ^ 2) * (a + 1) + 2 * Real.sqrt ((N_D * (a + 1) ^ 17) ^ 2) ≤ Cp := by
      rw [Real.sqrt_sq (by positivity)]
      have h1 : 2 * (N_col * (a + 1) ^ 2) * (a + 1) = 2 * N_col * (a + 1) ^ 3 := by ring
      have h2 := mul_le_mul_of_nonneg_left hpow (by linarith only [hNcol] : 0 ≤ 2 * N_col)
      have h3 : 2 * N_col * (a + 1) ^ 17 + 2 * (N_D * (a + 1) ^ 17) = Cp := by simp only [Cp]; ring
      linarith only [h1, h2, h3]
    have hge1 : gw a t * exp (a * t ^ 2 / 4) ≤ 1 := by
      unfold gw; rw [← exp_add, Real.exp_le_one_iff]
      have : 0 ≤ a * t ^ 2 := by positivity
      linarith only [this]
    have hb1 := norm_ouRep_le_of_norm_form ha (mem_formDomain_of_ouDomain ha w1) ht.1 h1_norm hw_f1
    have hb2 := norm_ouRep_le_of_norm_form ha (mem_formDomain_of_ouDomain ha w2) ht.1 h2_norm hw_f2
    rw [(h1_0 t ht.1).2] at hb1; rw [(h2_0 t ht.1).2] at hb2
    have hbu : |u t| ≤ Cp * exp (a * t ^ 2 / 4) :=
      hb1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hcoeff (exp_pos _).le)
    have hbv : |v t| ≤ Cp * exp (a * t ^ 2 / 4) :=
      hb2.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hcoeff (exp_pos _).le)
    exact ⟨(mul_le_mul_of_nonneg_left hbu (gw_pos _ _).le).trans
        (by rw [← mul_assoc, mul_comm (gw a t) Cp, mul_assoc]; exact mul_le_of_le_one_right hCp0 hge1),
      (mul_le_mul_of_nonneg_left hbv (gw_pos _ _).le).trans
        (by rw [← mul_assoc, mul_comm (gw a t) Cp, mul_assoc]; exact mul_le_of_le_one_right hCp0 hge1)⟩
  have hcold_flux : ∀ x ∈ Ioc 0 x_c, gw a x * |v' x| ≤ (C_lam + 1) * Cp / P := by
    intro x hx
    have hsub : Icc 0 x ⊆ Icc 0 x_c := Icc_subset_Icc_right hx.2
    have hsub0 : Icc 0 x ⊆ Ici 0 := fun _ ht => ht.1
    set rhs : ℝ → ℝ := fun t => (lam - ν⁻¹ * Pr.F t) * v t - ν⁻¹ * Pr.E t * u t
    have hrhs_c : ContinuousOn rhs (Icc 0 x) :=
      ((continuousOn_const.sub (continuousOn_const.mul hPFc.continuousOn)).mul (hv_cont.mono hsub0)).sub
        ((continuousOn_const.mul hPEc.continuousOn).mul (hu_cont.mono hsub0))
    have hcF : ContinuousOn (fun t => gw a t * v' t) (Icc 0 x) :=
      (continuous_gw a).continuousOn.mul (hv'_cont.mono hsub0)
    have hdF : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t => gw a t * v' t) (gw a t * rhs t) t := by
      intro t ht
      refine ((hasDerivAt_gw a t).mul (hode_v t ht.1).2).congr_deriv ?_
      simp only [rhs]; ring
    have hint : IntervalIntegrable (fun t => gw a t * rhs t) volume 0 x :=
      ((continuous_gw a).continuousOn.mul hrhs_c).intervalIntegrable_of_Icc hx.1.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1.le hcF hdF hint
    rw [hv'_0, mul_zero, sub_zero] at hftc
    have hpt : ∀ t ∈ uIoc 0 x, ‖gw a t * rhs t‖ ≤ (C_lam + 1) * Cp / P := by
      intro t ht
      rw [uIoc_of_le hx.1.le] at ht
      have htm : t ∈ Icc 0 x_c := hsub ⟨ht.1.le, ht.2⟩
      obtain ⟨hut, hvt⟩ := huv_bd t htm
      have hE0 := (H.hE t htm.1).1
      have hEs : Pr.E t ≤ Cq * P ^ (-(98 : ℝ)) := by
        have h1 := H.hH4 t htm
        have he : P ^ 2 * exp (-(100 * log P)) = P ^ (-(98 : ℝ)) := by
          rw [rpow_def_of_pos hP0, show (P ^ 2 : ℝ) = exp (2 * log P) by
            rw [show (2 : ℝ) * log P = log P + log P by ring, exp_add, exp_log hP0]; ring, ← exp_add]
          congr 1; ring
        calc Pr.E t ≤ Cq * (P ^ 2 * exp (-(100 * log P))) := by linarith only [h1]
          _ = Cq * P ^ (-(98 : ℝ)) := by rw [he]
      have hfs : f t ≤ P := (H.hfcold t htm).trans H.hf0
      have hf0 := (H.henv t htm.1).1.le
      have hFs : Pr.F t = Pr.E t * f t := H.hF t htm.1
      have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
      have hE_sum : ν⁻¹ * Pr.F t + ν⁻¹ * Pr.E t ≤ 1 / P := by
        have hP96 : P ^ (-(98 : ℝ)) * (1 + P) ≤ 2 * P ^ (-(97 : ℝ)) := by
          have he : P ^ (-(98 : ℝ)) * P = P ^ (-(97 : ℝ)) := by
            rw [← rpow_add_one hP0.ne']; congr 1; ring
          calc P ^ (-(98 : ℝ)) * (1 + P) ≤ P ^ (-(98 : ℝ)) * (2 * P) :=
                mul_le_mul_of_nonneg_left (by linarith only [hP1]) (rpow_nonneg hP0.le _)
            _ = 2 * P ^ (-(97 : ℝ)) := by rw [← mul_assoc, mul_comm _ 2, mul_assoc, he]
        have hP97_eq : P ^ (-(97 : ℝ)) = P ^ (-(96 : ℝ)) / P := by
          rw [eq_div_iff hP0.ne', ← rpow_add_one hP0.ne']; congr 1; ring
        calc ν⁻¹ * Pr.F t + ν⁻¹ * Pr.E t = ν⁻¹ * Pr.E t * (f t + 1) := by rw [hFs]; ring
          _ ≤ 2 * (Cq * P ^ (-(98 : ℝ))) * (1 + P) := by
              refine mul_le_mul (mul_le_mul hνi hEs hE0 (by norm_num)) (by linarith only [hfs])
                (by positivity) (by positivity)
          _ = 2 * Cq * (P ^ (-(98 : ℝ)) * (1 + P)) := by ring
          _ ≤ 2 * Cq * (2 * P ^ (-(97 : ℝ))) := mul_le_mul_of_nonneg_left hP96 (by positivity)
          _ = (4 * Cq * P ^ (-(96 : ℝ))) / P := by rw [hP97_eq]; ring
          _ ≤ 1 / P := div_le_div_of_nonneg_right hP_Ec hP0.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos _ _)]
      have htri : |rhs t| ≤ |lam| * |v t| + ν⁻¹ * Pr.F t * |v t| + ν⁻¹ * Pr.E t * |u t| := by
        have h1 : rhs t = lam * v t - (ν⁻¹ * Pr.F t) * v t - (ν⁻¹ * Pr.E t) * u t := by
          simp only [rhs]; ring
        rw [h1]
        have a1 := abs_sub (lam * v t - ν⁻¹ * Pr.F t * v t) (ν⁻¹ * Pr.E t * u t)
        have a2 := abs_sub (lam * v t) (ν⁻¹ * Pr.F t * v t)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ν⁻¹ * Pr.E t)] at a1
        rw [abs_mul, abs_mul, abs_of_nonneg (by rw [hFs]; positivity : 0 ≤ ν⁻¹ * Pr.F t)] at a2
        linarith only [a1, a2]
      calc gw a t * |rhs t|
          ≤ |lam| * (gw a t * |v t|) + (ν⁻¹ * Pr.F t) * (gw a t * |v t|) +
              (ν⁻¹ * Pr.E t) * (gw a t * |u t|) := by
            have := mul_le_mul_of_nonneg_left htri (gw_pos a t).le
            linarith only [this]
        _ ≤ |lam| * Cp + (ν⁻¹ * Pr.F t) * Cp + (ν⁻¹ * Pr.E t) * Cp := by
            refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left hvt (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hvt (by rw [hFs]; positivity)))
              (mul_le_mul_of_nonneg_left hut (by positivity))
        _ = (|lam| + (ν⁻¹ * Pr.F t + ν⁻¹ * Pr.E t)) * Cp := by ring
        _ ≤ (C_lam / P + 1 / P) * Cp :=
            mul_le_mul_of_nonneg_right (add_le_add hlam_P hE_sum) hCp0
        _ = (C_lam + 1) * Cp / P := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [hftc, Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos _ _), sub_zero,
      abs_of_pos hx.1] at hnorm
    exact hnorm.trans (mul_le_of_le_one_right (by positivity) (hx.2.trans hxc1))
  have hI_cold : IntegrableOn G (Ioc 0 x_c) ∧
      ∫ x in Ioc 0 x_c, G x ≤ 2 ^ J * (C_lam + 1) * Cp / P := by
    have hI : IntegrableOn G (Ioc 0 x_c) :=
      (hG_cont.mono (t := Icc 0 x_c) fun _ hx => hx.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine ⟨hI, ?_⟩
    have hpt : ∀ x ∈ Ioc 0 x_c, ‖G x‖ ≤ 2 ^ J * (C_lam + 1) * Cp / P := by
      intro x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn' x hx.1.le)]
      simp only [G]
      rw [(h2_d x hx.1).2.2, abs_of_pos hx.1]
      have hx1 : x ≤ 1 := hx.2.trans hxc1
      have h1xJ : (1 + x) ^ J ≤ 2 ^ J := rpow_le_rpow (by linarith only [hx.1]) (by linarith only [hx1]) hJ
      calc (1 + x) ^ J * gw a x * x * |v' x| = (1 + x) ^ J * x * (gw a x * |v' x|) := by ring
        _ ≤ 2 ^ J * 1 * ((C_lam + 1) * Cp / P) :=
            mul_le_mul (mul_le_mul h1xJ hx1 hx.1.le (by positivity)) (hcold_flux x hx)
              (mul_nonneg (gw_pos _ _).le (abs_nonneg _)) (by positivity)
        _ = 2 ^ J * (C_lam + 1) * Cp / P := by ring
    have h1 := (Real.le_norm_self _).trans
      (norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hpt)
    rw [Real.volume_real_Ioc_of_le hxc0, sub_zero] at h1
    exact h1.trans (mul_le_of_le_one_right (by positivity) hxc1)
  -- 2. Strip bound on `Ioc x_c x_h`
  have hgw_xc : gw a x_c ≤ 3 * 120 * a ^ 2 / P := by
    have h1mx : 1 - x_c ≤ (100 * log P + 2) / P := by
      have hc0 : -5 / 4 ≤ innerC0 ∧ innerC0 ≤ 1 := innerC0_bounds
      have hxeq : 1 - x_c = (100 * log P + innerC0) / P := by simp only [x_c, stripX]; ring
      rw [hxeq]; exact div_le_div_of_nonneg_right (by linarith only [hc0.2]) hP0.le
    have h1mx2 : a * (1 - x_c ^ 2) / 2 ≤ 1 := by
      have : 1 - x_c ^ 2 = (1 + x_c) * (1 - x_c) := by ring
      rw [this]
      have h2 : (1 + x_c) * (1 - x_c) ≤ (200 * log P + 4) / P := by
        calc (1 + x_c) * (1 - x_c) ≤ 2 * ((100 * log P + 2) / P) :=
              mul_le_mul (by linarith only [hxc1]) h1mx (by linarith only [hxc1]) (by norm_num)
          _ = (200 * log P + 4) / P := by ring
      have h3 : a * ((1 + x_c) * (1 - x_c)) ≤ 1 := by
        calc a * ((1 + x_c) * (1 - x_c)) ≤ a * ((200 * log P + 4) / P) :=
              mul_le_mul_of_nonneg_left h2 ha.le
          _ = a * (200 * log P + 4) / P := by ring
          _ ≤ 1 := by rw [div_le_one hP0]; exact hP_xc_a
      linarith only [h3]
    have hsplit : gw a x_c = exp (-(a / 2)) * exp (a * (1 - x_c ^ 2) / 2) := by
      unfold gw; rw [← exp_add]; congr 1; ring
    have he1 : exp (a * (1 - x_c ^ 2) / 2) ≤ 3 :=
      (exp_le_exp.mpr h1mx2).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    have hea : exp (-(a / 2)) ≤ 120 * a ^ 2 / P := by
      rw [le_div_iff₀ hP0, mul_comm]; exact H.hm1.2
    rw [hsplit]
    calc exp (-(a / 2)) * exp (a * (1 - x_c ^ 2) / 2) ≤ (120 * a ^ 2 / P) * 3 :=
          mul_le_mul hea he1 (exp_pos _).le (by positivity)
      _ = 3 * 120 * a ^ 2 / P := by ring
  have hI_strip : IntegrableOn G (Ioc x_c x_h) ∧
      ∫ x in Ioc x_c x_h, G x ≤ 3 ^ (J + 1) * 360 * (K_h + 100) * N_mode * (a + 1) ^ 25 / P := by
    have hI : IntegrableOn G (Ioc x_c x_h) :=
      (hG_cont.mono (t := Icc x_c x_h) fun _ hx => hxc0.trans hx.1).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    refine ⟨hI, ?_⟩
    have hpt : ∀ x ∈ Ioc x_c x_h,
        ‖G x‖ ≤ 3 ^ (J + 1) * (360 * a ^ 2 / P) * (N_mode * (a + 1) ^ 22 * P) := by
      intro x hx
      have hx0 : 0 ≤ x := hxc0.trans hx.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn' x hx0)]
      simp only [G]
      rw [abs_of_nonneg hx0]
      have hx3 : 1 + x ≤ 3 := by linarith only [hx.2, hxh2]
      have h1xJ : (1 + x) ^ J * x ≤ 3 ^ (J + 1) := by
        have h1 : (1 + x) ^ J ≤ 3 ^ J := rpow_le_rpow (by linarith only [hx0]) hx3 hJ
        have h2 : x ≤ 3 := by linarith only [hx.2, hxh2]
        calc (1 + x) ^ J * x ≤ 3 ^ J * 3 := mul_le_mul h1 h2 hx0 (by positivity)
          _ = 3 ^ (J + 1) := by rw [rpow_add_one (by norm_num)]
      have hgw_x : gw a x ≤ 360 * a ^ 2 / P := by
        have h1 := gw_le_gw ha.le hxc0 hx.1.le
        exact h1.trans (hgw_xc.trans_eq (by ring))
      set η := innerC0 + P * (x - 1)
      have hxη : x = xof P innerC0 η := by simp only [η, xof]; field_simp [hP0.ne']; ring
      have hη_lo : -(100 * log P) ≤ η := by
        have h1 : (-(100 * log P) - innerC0) / P ≤ x - 1 := by
          have := hx.1.le; simp only [x_c, stripX] at this; linarith only [this]
        rw [div_le_iff₀ hP0] at h1; simp only [η]; linarith only [h1]
      have hη_hi : η ≤ K_h * log P := by
        have h1 : x - 1 ≤ (K_h * log P - innerC0) / P := by
          have := hx.2; simp only [x_h, xof] at this; linarith only [this]
        rw [le_div_iff₀ hP0] at h1; simp only [η]; linarith only [h1]
      have hη_abs : |η| ≤ K_h * log P := abs_le.mpr ⟨by nlinarith only [hKh, hlogP0, hη_lo], hη_hi⟩
      have hv'_x : ‖ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
          N_mode * (a + 1) ^ 22 * P := by
        have hb := hstrip_v' η hη_abs
        rwa [← hxη, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0, div_le_iff₀ hP0] at hb
      calc (1 + x) ^ J * gw a x * x * ‖ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖
          = ((1 + x) ^ J * x) * gw a x * ‖ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ := by ring
        _ ≤ 3 ^ (J + 1) * (360 * a ^ 2 / P) * (N_mode * (a + 1) ^ 22 * P) :=
            mul_le_mul (mul_le_mul h1xJ hgw_x (gw_pos _ _).le (by positivity)) hv'_x
              (norm_nonneg _) (by positivity)
    have h1 := (Real.le_norm_self _).trans
      (norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hpt)
    rw [Real.volume_real_Ioc_of_le hxc_lt_xh] at h1
    have hlen : x_h - x_c = (K_h + 100) * log P / P := by simp only [x_h, x_c, xof, stripX]; ring
    rw [hlen] at h1
    have ha3 : a ^ 2 * log P ≤ (a + 1) ^ 3 := by
      have h1 : a ^ 2 * log P ≤ a ^ 2 * a := mul_le_mul_of_nonneg_left hlogPa (sq_nonneg _)
      have h2 : a ^ 3 ≤ (a + 1) ^ 3 := pow_le_pow_left₀ ha.le (by linarith only [ha]) 3
      linarith only [h1, h2]
    calc ∫ x in Ioc x_c x_h, G x
        ≤ 3 ^ (J + 1) * (360 * a ^ 2 / P) * (N_mode * (a + 1) ^ 22 * P) * ((K_h + 100) * log P / P) := h1
      _ = 3 ^ (J + 1) * 360 * (K_h + 100) * N_mode * (a + 1) ^ 22 * (a ^ 2 * log P) / P := by
          field_simp [hP0.ne']
      _ ≤ 3 ^ (J + 1) * 360 * (K_h + 100) * N_mode * (a + 1) ^ 22 * (a + 1) ^ 3 / P :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left ha3 (by positivity)) hP0.le
      _ = 3 ^ (J + 1) * 360 * (K_h + 100) * N_mode * (a + 1) ^ 25 / P := by ring
  -- 3. Hot bound on `Ioi x_h` via `gw_poly_tail_le`
  have hI_hot : IntegrableOn G (Ioi x_h) ∧
      ∫ x in Ioi x_h, G x ≤ 3 ^ (J + 2) * 240 * N_h * (a + 1) ^ 25 / P := by
    have htail := gw_poly_tail_le (q := J + 1) (d := a) (x := x_h) ha (by linarith only [hxh1])
      (by
        have hx2 : (1 : ℝ) ≤ x_h * (1 + x_h) := by nlinarith only [hxh1]
        have ha_le : a ≤ a * x_h * (1 + x_h) := by rw [mul_assoc]; exact le_mul_of_one_le_right ha.le hx2
        linarith only [haJ, ha_le])
    set B_hot : ℝ := 2 * N_h * (a + 1) ^ 22
    have hBhot0 : 0 ≤ B_hot := by positivity
    have hdom : ∀ x ∈ Ioi x_h, ‖G x‖ ≤ B_hot * (gw a x * (1 + x) ^ (J + 1)) := by
      intro x hx
      have hx0 : 0 < x := by linarith only [hxh1, mem_Ioi.mp hx]
      rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn' x hx0.le)]
      simp only [G]
      rw [abs_of_pos hx0]
      have hlamP2 : |lam| + P ^ (-(2 : ℝ)) ≤ 2 := by
        have h1 : P ^ (-(2 : ℝ)) ≤ 1 := by
          have := rpow_le_rpow_of_exponent_le hP1 (by norm_num : -(2 : ℝ) ≤ 0); rwa [rpow_zero] at this
        linarith only [hlam1, h1]
      have hv'x : ‖ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ B_hot := by
        have h1 := hhot_v' x (mem_Ioi.mp hx).le
        have hp : (1 + x) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
          have := rpow_le_rpow_of_exponent_le (by linarith only [hx0] : (1 : ℝ) ≤ 1 + x)
            (by norm_num : -(1 / 2 : ℝ) ≤ 0)
          rwa [rpow_zero] at this
        calc ‖ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖
            ≤ N_h * (a + 1) ^ 22 * 2 * 1 :=
              h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hlamP2 (by positivity)) hp
                (rpow_nonneg (by linarith only [hx0]) _) (by positivity))
          _ = B_hot := by simp only [B_hot]; ring
      have h1x : (1 + x) ^ J * x ≤ (1 + x) ^ (J + 1) := by
        rw [rpow_add_one (by linarith only [hx0])]
        exact mul_le_mul_of_nonneg_left (by linarith only [hx0]) (rpow_nonneg (by linarith only [hx0]) _)
      calc (1 + x) ^ J * gw a x * x * ‖ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖
          = gw a x * ((1 + x) ^ J * x) * ‖ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ := by ring
        _ ≤ gw a x * (1 + x) ^ (J + 1) * B_hot :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1x (gw_pos _ _).le) hv'x (norm_nonneg _)
              (mul_nonneg (gw_pos _ _).le (rpow_nonneg (by linarith only [hx0]) _))
        _ = B_hot * (gw a x * (1 + x) ^ (J + 1)) := by ring
    have hI : IntegrableOn G (Ioi x_h) := (htail.1.const_mul B_hot).mono'
      ((hG_cont.mono (t := Ioi x_h) fun _ hx =>
        mem_Ici.mpr (by linarith only [hxh1, mem_Ioi.mp hx])).aestronglyMeasurable
        measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hdom))
    refine ⟨hI, ?_⟩
    have hmono : ∫ x in Ioi x_h, G x ≤ B_hot * ∫ x in Ioi x_h, gw a x * (1 + x) ^ (J + 1) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hI (htail.1.const_mul B_hot) measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := by linarith only [hxh1, mem_Ioi.mp hx]
      have := hdom x hx
      rwa [Real.norm_eq_abs, abs_of_nonneg (hG_nn' x hx0.le)] at this
    have hgw_xh : gw a x_h ≤ 120 * a ^ 2 / P := by
      have h1 : gw a x_h ≤ exp (-(a / 2)) := by
        unfold gw; apply exp_le_exp.mpr
        have : 1 ≤ x_h ^ 2 := by nlinarith only [hxh1]
        nlinarith only [this, ha]
      have h2 : exp (-(a / 2)) ≤ 120 * a ^ 2 / P := by
        rw [le_div_iff₀ hP0, mul_comm]; exact H.hm1.2
      exact h1.trans h2
    have htail_bd : ∫ x in Ioi x_h, gw a x * (1 + x) ^ (J + 1) ≤ 3 ^ (J + 2) * (120 * a ^ 2 / P) := by
      have h1 : (1 + x_h) ^ (J + 1) ≤ 3 ^ (J + 2) := by
        have h3 : 1 + x_h ≤ 3 := by linarith only [hxh2]
        have h1' : (1 + x_h) ^ (J + 1) ≤ 3 ^ (J + 1) :=
          rpow_le_rpow (by linarith only [hxh1]) h3 (by linarith only [hJ])
        have h2' : (3 : ℝ) ^ (J + 1) ≤ 3 ^ (J + 2) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        exact h1'.trans h2'
      have hden : 2 / (a * x_h) ≤ 1 := by
        rw [div_le_one (by nlinarith only [ha, hxh1])]; nlinarith only [ha800, hxh1]
      calc ∫ x in Ioi x_h, gw a x * (1 + x) ^ (J + 1)
          ≤ 2 / (a * x_h) * gw a x_h * (1 + x_h) ^ (J + 1) := htail.2
        _ ≤ 1 * (120 * a ^ 2 / P) * 3 ^ (J + 2) :=
            mul_le_mul (mul_le_mul hden hgw_xh (gw_pos _ _).le zero_le_one) h1
              (rpow_nonneg (by linarith only [hxh1]) _) (by positivity)
        _ = 3 ^ (J + 2) * (120 * a ^ 2 / P) := by ring
    have ha2 : a ^ 2 ≤ (a + 1) ^ 3 :=
      (pow_le_pow_left₀ ha.le (by linarith only [ha]) 2).trans (pow_le_pow_right₀ ha1 (by norm_num))
    calc ∫ x in Ioi x_h, G x ≤ B_hot * (3 ^ (J + 2) * (120 * a ^ 2 / P)) :=
          hmono.trans (mul_le_mul_of_nonneg_left htail_bd hBhot0)
      _ = 3 ^ (J + 2) * 240 * N_h * (a + 1) ^ 22 * a ^ 2 / P := by simp only [B_hot]; ring
      _ ≤ 3 ^ (J + 2) * 240 * N_h * (a + 1) ^ 22 * (a + 1) ^ 3 / P :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 (by positivity)) hP0.le
      _ = 3 ^ (J + 2) * 240 * N_h * (a + 1) ^ 25 / P := by ring
  -- Glue `Ioi 0 = Ioc 0 x_c ∪ Ioc x_c x_h ∪ Ioi x_h`
  have hu1 : Ioc 0 x_c ∪ Ioc x_c x_h = Ioc 0 x_h := Ioc_union_Ioc_eq_Ioc hxc0 hxc_lt_xh
  have hu2 : Ioc 0 x_h ∪ Ioi x_h = Ioi 0 := Ioc_union_Ioi_eq_Ioi (by linarith only [hxh1])
  have hI_0xh : IntegrableOn G (Ioc 0 x_h) := by rw [← hu1]; exact hI_cold.1.union hI_strip.1
  have hI_all : IntegrableOn G (Ioi 0) := by rw [← hu2]; exact hI_0xh.union hI_hot.1
  refine ⟨hI_all, ?_⟩
  rw [← hu2, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi hI_0xh hI_hot.1,
    ← hu1, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hI_cold.1 hI_strip.1]
  have hCp_25 : Cp ≤ (2 * N_col + 2 * N_D) * (a + 1) ^ 25 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num)) (by positivity)
  have hcold' : ∫ x in Ioc 0 x_c, G x ≤
      2 ^ J * (C_lam + 1) * (2 * N_col + 2 * N_D) * (a + 1) ^ 25 / P := by
    refine hI_cold.2.trans (div_le_div_of_nonneg_right ?_ hP0.le)
    calc 2 ^ J * (C_lam + 1) * Cp
        ≤ 2 ^ J * (C_lam + 1) * ((2 * N_col + 2 * N_D) * (a + 1) ^ 25) :=
          mul_le_mul_of_nonneg_left hCp_25 (by positivity)
      _ = 2 ^ J * (C_lam + 1) * (2 * N_col + 2 * N_D) * (a + 1) ^ 25 := by ring
  have hsum := add_le_add (add_le_add hcold' hI_strip.2) hI_hot.2
  exact hsum.trans_eq (by ring)

end VariationSteps

section DilationAndDrift

/-! ### Section 3: Opaque-`a` dilation norm (`centralspacev4:dilationnorm`) and amplitude-row
alignment & sharp dilation pairings (`centralspacev4:ampdrift`) -/

private lemma ouW_eq_gw (a x : ℝ) : ouW a x = gw a x := by
  unfold ouW gw; congr 1; ring

/-- **Single-component dilation norm bound** (`centralspacev4:dilationnorm`):
for any `u : ouDomain ha` with `formNormSq ha u ≤ F ^ 2` and hot derivative bound
`‖ouRepD ha u x‖ ≤ D_h * (1 + x)^{-1/2}` on `[2, ∞)`, `‖dilOp ha u‖ ≤ 2 * F + 3 * D_h`. -/
lemma dilation_norm_comp_at {a F D_h : ℝ} (ha : 0 < a) (ha1 : 1 ≤ a) (hF : 0 ≤ F) (hDh : 0 ≤ D_h)
    (u : ouDomain ha)
    (hform : formNormSq ha (u : Lp ℂ 2 (ouMeasure a)) ≤ F ^ 2)
    (hhot : ∀ x ≥ (2 : ℝ), ‖ouRepD ha u x‖ ≤ D_h * (1 + x) ^ (-(1 / 2 : ℝ))) :
    ‖dilOp ha u‖ ≤ 2 * F + 3 * D_h := by
  have hnorm_sq : ‖dilOp ha u‖ ^ 2 = ∫ x in Ioi (0 : ℝ), gw a x * ‖(x : ℂ) * ouRepD ha u x‖ ^ 2 := by
    have h1 : ‖dilOp ha u‖ ^ 2 = ∫ x, ‖(dilOp ha u : ℝ → ℂ) x‖ ^ 2 ∂(ouMeasure a) := by
      rw [norm_sq_eq_integral]
    rw [h1]
    have hae : (fun x => ‖(dilOp ha u : ℝ → ℂ) x‖ ^ 2) =ᵐ[ouMeasure a]
        fun x => ‖(x : ℂ) * ouRepD ha u x‖ ^ 2 :=
      (dilOp_ae ha u).mono fun x hx => by simp only [hx]
    rw [integral_congr_ae hae, integral_ouMeasure]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [smul_eq_mul, ouW_eq_gw]
  have hint_all : IntegrableOn (fun x => gw a x * ‖(x : ℂ) * ouRepD ha u x‖ ^ 2) (Ioi 0) := by
    have h1 : Integrable (fun x => ‖(dilOp ha u : ℝ → ℂ) x‖ ^ 2) (ouMeasure a) :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp (dilOp ha u)).aestronglyMeasurable).mp
        (Lp.memLp (dilOp ha u))
    have hae : (fun x => ‖(dilOp ha u : ℝ → ℂ) x‖ ^ 2) =ᵐ[ouMeasure a]
        fun x => ‖(x : ℂ) * ouRepD ha u x‖ ^ 2 :=
      (dilOp_ae ha u).mono fun x hx => by simp only [hx]
    have h2 : Integrable (fun x : ℝ => ‖(x : ℂ) * ouRepD ha u x‖ ^ 2) (ouMeasure a) := h1.congr hae
    unfold ouMeasure at h2
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)] at h2
    exact IntegrableOn.congr_fun h2
      (fun x _ => by simp only [ouW_eq_gw, ENNReal.toReal_ofReal (gw_pos a x).le, mul_comm])
      measurableSet_Ioi
  have hu2 : Ioc (0 : ℝ) 2 ∪ Ioi 2 = Ioi 0 := Ioc_union_Ioi_eq_Ioi (by norm_num)
  have hI_02 : IntegrableOn (fun x => gw a x * ‖(x : ℂ) * ouRepD ha u x‖ ^ 2) (Ioc 0 2) :=
    hint_all.mono_set Ioc_subset_Ioi_self
  have hI_2inf : IntegrableOn (fun x => gw a x * ‖(x : ℂ) * ouRepD ha u x‖ ^ 2) (Ioi 2) :=
    hint_all.mono_set (Ioi_subset_Ioi (by norm_num))
  -- Region 1: `(0, 2]` bounded by `4 * formNormSq ha u ≤ 4 * F^2`
  have h02 : ∫ x in Ioc (0 : ℝ) 2, gw a x * ‖(x : ℂ) * ouRepD ha u x‖ ^ 2 ≤ 4 * F ^ 2 := by
    obtain ⟨hmemD, hD_eq⟩ := ouRepD_L2 ha u
    have hD_int : IntegrableOn (fun x => gw a x * ‖ouRepD ha u x‖ ^ 2) (Ioi 0) := by
      have h1 : Integrable (fun x => ‖ouRepD ha u x‖ ^ 2) (ouMeasure a) :=
        (memLp_two_iff_integrable_sq_norm hmemD.aestronglyMeasurable).mp hmemD
      unfold ouMeasure at h1
      rw [integrable_withDensity_iff (measurable_ouDensity a)
        (ae_of_all _ fun x => ENNReal.ofReal_lt_top)] at h1
      exact IntegrableOn.congr_fun h1
        (fun x _ => by simp only [ouW_eq_gw, ENNReal.toReal_ofReal (gw_pos a x).le, mul_comm])
        measurableSet_Ioi
    have hD_val : ∫ x in Ioi (0 : ℝ), gw a x * ‖ouRepD ha u x‖ ^ 2 =
        formNormSq ha (u : Lp ℂ 2 (ouMeasure a)) := by
      rw [← hD_eq, integral_ouMeasure]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [smul_eq_mul, ouW_eq_gw]
    have hmono1 : ∫ x in Ioc (0 : ℝ) 2, gw a x * ‖(x : ℂ) * ouRepD ha u x‖ ^ 2 ≤
        ∫ x in Ioc (0 : ℝ) 2, 4 * (gw a x * ‖ouRepD ha u x‖ ^ 2) := by
      refine setIntegral_mono_on hI_02 ((hD_int.mono_set Ioc_subset_Ioi_self).const_mul 4)
        measurableSet_Ioc fun x hx => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hx2 : x ^ 2 ≤ 4 := by nlinarith only [hx.1, hx.2]
      calc gw a x * (x ^ 2 * ‖ouRepD ha u x‖ ^ 2) = x ^ 2 * (gw a x * ‖ouRepD ha u x‖ ^ 2) := by ring
        _ ≤ 4 * (gw a x * ‖ouRepD ha u x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hx2 (mul_nonneg (gw_pos _ _).le (sq_nonneg _))
    rw [integral_const_mul] at hmono1
    have hmono2 : ∫ x in Ioc (0 : ℝ) 2, gw a x * ‖ouRepD ha u x‖ ^ 2 ≤
        ∫ x in Ioi (0 : ℝ), gw a x * ‖ouRepD ha u x‖ ^ 2 :=
      setIntegral_mono_set hD_int
        ((ae_restrict_iff' measurableSet_Ioi).mpr
          (Eventually.of_forall fun _ _ => mul_nonneg (gw_pos _ _).le (sq_nonneg _)))
        (Eventually.of_forall Ioc_subset_Ioi_self)
    rw [hD_val] at hmono2
    linarith only [hmono1, hmono2, hform]
  -- Region 2: `(2, ∞)` bounded by `9 * D_h ^ 2` via `gw_poly_tail_le`
  have h2inf : ∫ x in Ioi (2 : ℝ), gw a x * ‖(x : ℂ) * ouRepD ha u x‖ ^ 2 ≤ 9 * D_h ^ 2 := by
    have htail := gw_poly_tail_le (q := 1) (d := a) (x := 2) ha (by norm_num) (by linarith only [ha1])
    have hmono : ∫ x in Ioi (2 : ℝ), gw a x * ‖(x : ℂ) * ouRepD ha u x‖ ^ 2 ≤
        ∫ x in Ioi (2 : ℝ), D_h ^ 2 * (gw a x * (1 + x) ^ (1 : ℝ)) := by
      refine setIntegral_mono_on hI_2inf (htail.1.const_mul (D_h ^ 2)) measurableSet_Ioi fun x hx => ?_
      have hx2 : (2 : ℝ) < x := mem_Ioi.mp hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, rpow_one]
      have h1 := hhot x hx2.le
      have h2 : ‖ouRepD ha u x‖ ^ 2 ≤ D_h ^ 2 * (1 + x) ^ (-(1 : ℝ)) := by
        have hs := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [mul_pow, ← rpow_natCast ((1 + x) ^ (-(1 / 2 : ℝ))) 2, ← rpow_mul (by linarith only [hx2])] at hs
        exact hs.trans_eq (by norm_num)
      have h3 : x ^ 2 * (1 + x) ^ (-(1 : ℝ)) ≤ 1 + x := by
        rw [rpow_neg (by linarith only [hx2]), rpow_one, ← div_eq_mul_inv,
          div_le_iff₀ (by linarith only [hx2])]
        nlinarith only [hx2]
      calc gw a x * (x ^ 2 * ‖ouRepD ha u x‖ ^ 2)
          ≤ gw a x * (x ^ 2 * (D_h ^ 2 * (1 + x) ^ (-(1 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) (gw_pos _ _).le
        _ = D_h ^ 2 * (gw a x * (x ^ 2 * (1 + x) ^ (-(1 : ℝ)))) := by ring
        _ ≤ D_h ^ 2 * (gw a x * (1 + x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (gw_pos _ _).le) (sq_nonneg _)
    rw [integral_const_mul] at hmono
    have htail_9 : ∫ x in Ioi (2 : ℝ), gw a x * (1 + x) ^ (1 : ℝ) ≤ 9 := by
      refine htail.2.trans ?_
      have hg1 : gw a 2 ≤ 1 := gw_le_one' ha.le 2
      have hden : 2 / (a * 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [ha1]
      rw [rpow_one]
      calc 2 / (a * 2) * gw a 2 * (1 + 2) ≤ 1 * 1 * 3 :=
            mul_le_mul (mul_le_mul hden hg1 (gw_pos _ _).le zero_le_one) (by norm_num) (by norm_num) (by norm_num)
        _ ≤ 9 := by norm_num
    exact hmono.trans (by nlinarith only [htail_9, sq_nonneg D_h])
  have hsq_le : ‖dilOp ha u‖ ^ 2 ≤ (2 * F + 3 * D_h) ^ 2 := by
    rw [hnorm_sq, ← hu2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hI_02 hI_2inf]
    nlinarith only [h02, h2inf, hF, hDh]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le

/-- Two `CoupledProfile`s with the same `E, F, μ` induce the exact same `coupledOp`. -/
lemma coupledOp_eq_of_eq_EFmu {a ν : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {P₁ P₂ : CoupledProfile} (hE : P₁.E = P₂.E) (hF : ∀ x, P₁.F x = P₂.F x) (hμ : P₁.μ = P₂.μ)
    (U : (ouDomain ha).prod (ouDomain ha)) :
    coupledOp ha hν1 hν2 P₁.Vm P₁.Bm (P₁.Cm (ν := ν) (by linarith)) (P₁.Rm (ν := ν) (by linarith)) U =
    coupledOp ha hν1 hν2 P₂.Vm P₂.Bm (P₂.Cm (ν := ν) (by linarith)) (P₂.Rm (ν := ν) (by linarith)) U := by
  have hop_eq : ∀ (M₁ M₂ : Mult) (g : Lp ℂ 2 (ouMeasure a)),
      (∀ x, M₁.f x = M₂.f x) → M₁.op g = M₂.op g := fun M₁ M₂ g h => by
    apply Lp.ext
    filter_upwards [M₁.op_ae g, M₂.op_ae g] with x h1 h2
    rw [h1, h2, h x]
  have hVm : P₁.Vm.op (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 =
      P₂.Vm.op (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 :=
    hop_eq _ _ _ fun x => by simp only [CoupledProfile.Vm, hE, hμ]
  have hBm : P₁.Bm.op (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 =
      P₂.Bm.op (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 :=
    hop_eq _ _ _ fun x => by simp only [CoupledProfile.Bm, hF x]
  have hCm : (P₁.Cm (ν := ν) (by linarith)).op (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 =
      (P₂.Cm (ν := ν) (by linarith)).op (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 :=
    hop_eq _ _ _ fun x => by simp only [CoupledProfile.Cm, hE]
  have hRm : (P₁.Rm (ν := ν) (by linarith)).op (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 =
      (P₂.Rm (ν := ν) (by linarith)).op (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 :=
    hop_eq _ _ _ fun x => by simp only [CoupledProfile.Rm, hF x]
  refine Prod.ext ?_ ?_
  · show (hermOp ha _ (ouGen ha ⟨U.1.1, _⟩) + P₁.Vm.op U.1.1) + P₁.Bm.op U.1.2 =
      (hermOp ha _ (ouGen ha ⟨U.1.1, _⟩) + P₂.Vm.op U.1.1) + P₂.Bm.op U.1.2
    rw [hVm, hBm]
  · show ouGen ha ⟨U.1.2, _⟩ + ((P₁.Cm (ν := ν) (by linarith)).op U.1.1 +
        (P₁.Rm (ν := ν) (by linarith)).op U.1.2) =
      ouGen ha ⟨U.1.2, _⟩ + ((P₂.Cm (ν := ν) (by linarith)).op U.1.1 +
        (P₂.Rm (ν := ν) (by linarith)).op U.1.2)
    rw [hCm, hRm]

set_option maxHeartbeats 800000 in
/-- **Amplitude row alignment**: if `ψ' : X² →L[ℂ] ℂ` is a left eigenfunctional of `coupledOp` at
`lamA'` (`|lamA'| < ra`) with `ψ' φ' = 1`, `φ'` is a right eigenvector at `lamA'` with `φ'.1(0) = 1`,
and `rieszP R 0 ra g = ψA g • φA` with `φA.1(0) = 1`, then `lamA' = lamA`, `φ' = φA`, and `ψ' = ψA`. -/
lemma amp_row_align {a ν ra lamA lamA' : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {Pr : CoupledProfile}
    {R : ℂ → ((Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)))
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)))) R)
    (hra : 0 < ra)
    (hSa : sphere (0 : ℂ) ra ⊆
      nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith))))
    {φA φ' : (ouDomain ha).prod (ouDomain ha)}
    {ψA ψ' : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ}
    (hφA_eig : coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
      (Pr.Rm (ν := ν) (by linarith)) φA = (lamA : ℂ) • (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφA0 : ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0 = 1)
    (hlamA : |lamA| < ra)
    (hψAP : ∀ g, rieszP R 0 ra g = ψA g • (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (honly : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (z : ℂ),
      (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0 →
      coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)) w = z • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →
      ‖z‖ < ra → z = (lamA' : ℂ))
    (hφ'_eig : coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
      (Pr.Rm (ν := ν) (by linarith)) φ' = (lamA' : ℂ) • (φ' : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφ'0 : ouRep ha (φ' : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0 = 1)
    (hψ'1 : ψ' (φ' : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 1)
    (hψ'e : ∀ U : (ouDomain ha).prod (ouDomain ha),
      ψ' (coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)) U) =
        (lamA' : ℂ) * ψ' (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) :
    lamA' = lamA ∧
      (φ' : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
        (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∧
      ψ' = ψA := by
  set L := coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
    (Pr.Rm (ν := ν) (by linarith))
  have hφA_ne : (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0 := by
    intro h0
    have h1 : ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0 = 0 := by
      rw [h0]; simp [ouRep_zero]
    rw [hφA0] at h1; exact one_ne_zero h1
  have hlam_eqC : (lamA : ℂ) = (lamA' : ℂ) :=
    honly φA (lamA : ℂ) hφA_ne hφA_eig (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hlamA)
  have hlam_eq : lamA' = lamA := (Complex.ofReal_injective hlam_eqC).symm
  -- Canonical resolvent `R₀` (continuous on `sphere 0 ra`)
  obtain ⟨R₀, H₀, hR₀d, -, -⟩ := coupled_resolvent ha hν1 hν2 Pr.Vm Pr.Bm
    (Pr.Cm (ν := ν) (by linarith)) (Pr.Rm (ν := ν) (by linarith))
  have hR₀c : ContinuousOn R₀ (sphere (0 : ℂ) ra) := hR₀d.continuousOn.mono hSa
  have hPi_eq : ∀ g, rieszP R₀ 0 ra g = ψA g • (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) :=
    fun g => by rw [← rieszP_congr_res HR H₀ hra.le hSa]; exact hψAP g
  have hball : (lamA' : ℂ) ∈ ball (0 : ℂ) ra := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, hlam_eq]; exact hlamA
  -- Step 1: `rieszP R₀ 0 ra φ' = φ'` hence `φ' = φA`
  have hPφ' : rieszP R₀ 0 ra (φ' : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
      (φ' : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
    have hRφ' : ∀ z ∈ sphere (0 : ℂ) ra,
        R₀ z (φ' : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
          (z - (lamA' : ℂ))⁻¹ • (φ' : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
      intro z hz
      have hne : z - (lamA' : ℂ) ≠ 0 := by
        intro h0
        have hez : z = (lamA' : ℂ) := sub_eq_zero.mp h0
        have h1 : ‖z‖ = ra := mem_sphere_zero_iff_norm.mp hz
        have h2 : ‖(lamA' : ℂ)‖ < ra := mem_ball_zero_iff.mp hball
        rw [hez] at h1; linarith only [h1, h2]
      have hLφ' : z • (φ' : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) -
          L φ' = (z - (lamA' : ℂ)) • (φ' : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
        change z • (φ' : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) -
          coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith)) φ' = _
        rw [hφ'_eig, sub_smul]
      have hleft := (H₀.left z (hSa hz) φ')
      rw [hLφ', map_smul] at hleft
      calc R₀ z (φ' : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))
          = (z - (lamA' : ℂ))⁻¹ • ((z - (lamA' : ℂ)) •
              R₀ z (φ' : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = (z - (lamA' : ℂ))⁻¹ • (φ' : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
            rw [hleft]
    have hci : CircleIntegrable (fun z => (1 : ℂ) • R₀ z) 0 ra := by
      have h1 : (fun z => (1 : ℂ) • R₀ z) = R₀ := by funext z; exact one_smul ℂ (R₀ z)
      rw [h1]; exact hR₀c.circleIntegrable hra.le
    show (2 * Real.pi * Complex.I : ℂ)⁻¹ • cInt R₀ (fun _ => 1) 0 ra φ' = _
    rw [cInt_apply hci]
    have hcongr : ∮ z in C(0, ra), (1 : ℂ) • R₀ z φ' =
        ∮ z in C(0, ra), (z - (lamA' : ℂ))⁻¹ • (φ' : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
      refine circleIntegral.integral_congr hra.le fun z hz => ?_
      rw [one_smul, hRφ' z hz]
    rw [hcongr, circleIntegral.integral_smul_const,
      circleIntegral.integral_sub_inv_of_mem_ball hball, smul_smul,
      inv_mul_cancel₀ (by have := Real.pi_pos; exact mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr this.ne')) Complex.I_ne_zero), one_smul]
  have hφ'_eq : (φ' : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
      (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
    have hsc : (φ' : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
        ψA (φ' : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) •
          (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) :=
      hPφ'.symm.trans (hPi_eq _)
    have h1 := congrArg (fun U => ouRep ha U.1 0) hsc
    rw [hφ'0, Prod.smul_fst, ouRep_smul_of_mem ha _ (mem_formDomain_of_ouDomain ha ⟨φA.1.1, (Submodule.mem_prod.mp φA.2).1⟩)
      (smul_mem_formDomain ha _ (mem_formDomain_of_ouDomain ha ⟨φA.1.1, (Submodule.mem_prod.mp φA.2).1⟩)) le_rfl,
      hφA0, mul_one] at h1
    rw [hsc, ← h1, one_smul]
  -- Step 2: `ψ' (rieszP R₀ 0 ra g) = ψ' g` for all `g`, hence `ψ' = ψA`
  have hψ_eq : ψ' = ψA := by
    refine ContinuousLinearMap.ext fun g => ?_
    have hci : CircleIntegrable (fun z => (1 : ℂ) • R₀ z) 0 ra := by
      have h1 : (fun z => (1 : ℂ) • R₀ z) = R₀ := by funext z; exact one_smul ℂ (R₀ z)
      rw [h1]; exact hR₀c.circleIntegrable hra.le
    have hci_g : CircleIntegrable (fun z => R₀ z g) 0 ra :=
      (hR₀c.clm_apply continuousOn_const).circleIntegrable hra.le
    have hψR : ∀ z ∈ sphere (0 : ℂ) ra, ψ' (R₀ z g) = (z - (lamA' : ℂ))⁻¹ * ψ' g := by
      intro z hz
      have hne : z - (lamA' : ℂ) ≠ 0 := by
        intro h0
        have hez : z = (lamA' : ℂ) := sub_eq_zero.mp h0
        have h1 : ‖z‖ = ra := mem_sphere_zero_iff_norm.mp hz
        have h2 : ‖(lamA' : ℂ)‖ < ra := mem_ball_zero_iff.mp hball
        rw [hez] at h1; linarith only [h1, h2]
      have hmem := H₀.mem z (hSa hz) g
      have hright := H₀.right z (hSa hz) g
      have h1 := congrArg ψ' hright
      rw [map_sub, map_smul, smul_eq_mul] at h1
      have h2 := hψ'e ⟨R₀ z g, hmem⟩
      change z * ψ' (R₀ z g) - ψ' (coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)) ⟨R₀ z g, hmem⟩) = ψ' g at h1
      rw [h2] at h1
      have h3 : (z - (lamA' : ℂ)) * ψ' (R₀ z g) = ψ' g := by linear_combination h1
      rw [← h3, inv_mul_cancel_left₀ hne]
    have hval : ψ' (rieszP R₀ 0 ra g) = ψ' g := by
      show ψ' ((2 * Real.pi * Complex.I : ℂ)⁻¹ • cInt R₀ (fun _ => 1) 0 ra g) = _
      rw [map_smul, cInt_apply hci g]
      simp only [one_smul, smul_eq_mul]
      rw [← clm_circleIntegral ψ' hci_g]
      have hcongr : ∮ z in C(0, ra), ψ' (R₀ z g) =
          ∮ z in C(0, ra), (z - (lamA' : ℂ))⁻¹ • ψ' g :=
        circleIntegral.integral_congr hra.le fun z hz => by rw [smul_eq_mul]; exact hψR z hz
      rw [hcongr, circleIntegral.integral_smul_const, smul_eq_mul,
        circleIntegral.integral_sub_inv_of_mem_ball hball, ← mul_assoc,
        inv_mul_cancel₀ (by have := Real.pi_pos; exact mul_ne_zero (mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.mpr this.ne')) Complex.I_ne_zero), one_mul]
    rw [hPi_eq g, map_smul, smul_eq_mul, ← hφ'_eq, hψ'1, mul_one] at hval
    exact hval.symm
  exact ⟨hlam_eq, hφ'_eq, hψ_eq⟩

set_option maxHeartbeats 2400000 in
/-- **Sharp amplitude-row dilation pairing** (`centralspacev4:ampdrift`, opaque-`a`):
proves absolute integrability of both pairing densities `gw a x * ‖ouRep wu x‖ * ‖x u' x‖` and
`gw a x * ‖ouRep wv x‖ * ‖x v' x‖` on `(0, ∞)`, AND bounds their sum (hence `‖ψA (D φ)‖`) by
`N(a) * μ`. Works cleanly even when `AmpAdjFinal`'s `DirectHyp` scale `Pd` differs from `Ps`! -/
theorem amp_drift_pairing_at {a ν μ Ps Pd Cq_s K_h c_amp N_c N_J N_tv N_nat N_hot N_v : ℝ}
    {f f' : ℝ → ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Es Fs : ℝ → ℝ}
    (Hs : DirectHyp a ν μ Ps innerC0 Cq_s Es Fs f f')
    (hmPd2 : Pd * exp (-(a / 2)) ≤ 120 * a ^ 2)
    (hPd_big : 160801 ≤ Pd)
    (hPd_xc_a : a * (200 * log Pd + 4) ≤ Pd)
    (hPs_xc_a : a * (200 * log Ps + 4) ≤ ν * Ps)
    (hPs_mu : 14400 * a ^ 2 * Ps ^ (-(2 : ℝ)) ≤ 1)
    (hμ0 : 0 < μ)
    (hNc : 0 ≤ N_c) (hNJ : 0 ≤ N_J) (_hNtv : 0 ≤ N_tv) (hNnat : 0 ≤ N_nat)
    (hNhot : 0 ≤ N_hot) (hNv : 0 ≤ N_v)
    (hxc_s0 : 0 ≤ stripX Ps (-(100 * log Ps))) (hxc_s1 : stripX Ps (-(100 * log Ps)) ≤ 1)
    (hxc_d0 : 0 ≤ stripX Pd (-(100 * log Pd))) (hxc_d1 : stripX Pd (-(100 * log Pd)) ≤ 1)
    (hxh1 : 1 ≤ xof Ps innerC0 (K_h * log Ps)) (hxh2 : xof Ps innerC0 (K_h * log Ps) ≤ 3 / 2)
    -- Amplitude row densities `(wu, wv)` and `AmpAdjFinal` bounds
    (ψA : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ)
    (wu wv : ouDomain ha)
    (hrep : ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
      ψA g = inner ℂ (wu : Lp ℂ 2 (ouMeasure a)) g.1 + inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) g.2)
    (hwu_star : star (wu : Lp ℂ 2 (ouMeasure a)) = wu)
    (hwv_star : star (wv : Lp ℂ 2 (ouMeasure a)) = wv)
    (_hc_amp : c_amp = (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) 0).re)
    (hc_bd : 0 ≤ c_amp ∧ c_amp ≤ N_c)
    (hJu_cold : ∀ x ∈ Icc 0 (stripX Pd (-(100 * log Pd))),
      gw a x * |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re -
        c_amp * (f x / f 0) / hRat a ν x| ≤ N_J * μ)
    (hJu_hot : ∀ x, stripX Pd (-(100 * log Pd)) ≤ x →
      |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re -
        c_amp * (f x / f 0) / hRat a ν x| ≤ N_J * μ * Pd * (1 + x))
    (hwv_cold : ∀ x ∈ Icc 0 (stripX Pd (-(100 * log Pd))),
      |(ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re| ≤ N_J * μ * Pd)
    (hwv_hot : ∀ x, stripX Pd (-(100 * log Pd)) ≤ x →
      |(ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re| ≤ N_J * μ * Pd * (1 + x))
    -- Central column `φ` variation & hot bounds
    (φ : (ouDomain ha).prod (ouDomain ha))
    (hφ_nat : ∀ x ∈ Icc 0 (stripX Ps (-(100 * log Ps))),
      gw (a / ν) x * ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ N_nat * μ)
    (hφ_tv2 : (∫ x in (0 : ℝ)..2,
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖) ≤ N_tv)
    (hφ_hot_u' : IntegrableOn (fun x => gw a x * (1 + x) ^ (2 : ℝ) *
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖)
        (Ioi (xof Ps innerC0 (K_h * log Ps))) ∧
      ∫ x in Ioi (xof Ps innerC0 (K_h * log Ps)), gw a x * (1 + x) ^ (2 : ℝ) *
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        N_hot * Ps ^ (-(3 : ℝ)))
    (hφ_tv_v : IntegrableOn (fun x => (1 + x) ^ (1 : ℝ) * gw a x * |x| *
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), (1 + x) ^ (1 : ℝ) * gw a x * |x| *
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ N_v / Ps) :
    let φ1 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
      (Submodule.mem_prod.mp φ.2).1⟩
    let φ2 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
      (Submodule.mem_prod.mp φ.2).2⟩
    let B_tot := N_c * (N_nat + 6 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * N_tv + 10 ^ 5 * N_hot) +
      N_J * (N_tv + 2160 * a ^ 2 * N_tv + N_hot + 14400 * a ^ 2 * N_v)
    IntegrableOn (fun x => gw a x * ‖ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x‖ *
        ‖(x : ℂ) * ouRepD ha φ1 x‖) (Ioi 0) ∧
    IntegrableOn (fun x => gw a x * ‖ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x‖ *
        ‖(x : ℂ) * ouRepD ha φ2 x‖) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), gw a x * ‖ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x‖ *
        ‖(x : ℂ) * ouRepD ha φ1 x‖) +
      (∫ x in Ioi (0 : ℝ), gw a x * ‖ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x‖ *
        ‖(x : ℂ) * ouRepD ha φ2 x‖) ≤ B_tot * μ ∧
    ‖ψA (dilOp ha φ1, dilOp ha φ2)‖ ≤ B_tot * μ := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hPs_l : 160801 ≤ Ps := P_large Hs.ha Hs.hPa.1
  have hPs0 : 0 < Ps := by linarith only [hPs_l]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs_l]
  have hPd0 : 0 < Pd := by linarith only [hPd_big]
  have hPd1 : 1 ≤ Pd := by linarith only [hPd_big]
  have ha1 : 1 ≤ a := by linarith only [ha800]
  set φ1 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
    (Submodule.mem_prod.mp φ.2).1⟩
  set φ2 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
    (Submodule.mem_prod.mp φ.2).2⟩
  set x_cs := stripX Ps (-(100 * log Ps))
  set x_cd := stripX Pd (-(100 * log Pd))
  set x_h := xof Ps innerC0 (K_h * log Ps)
  -- Ratio `Pd / Ps ≤ 14400 * a^2` and `Ps^{-3} ≤ 10^5 * μ`
  have hPd_Ps : Pd / Ps ≤ 14400 * a ^ 2 := by
    have h1 : Pd * exp (-(a / 2)) ≤ 120 * a ^ 2 := hmPd2
    have h2 : 1 / 120 ≤ Ps * exp (-(a / 2)) := Hs.hm1.1
    rw [div_le_iff₀ hPs0]
    have h3 : Pd * exp (-(a / 2)) ≤ 14400 * a ^ 2 * (Ps * exp (-(a / 2))) := by
      have : 120 * a ^ 2 = 14400 * a ^ 2 * (1 / 120) := by ring
      rw [this] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    exact le_of_mul_le_mul_right (by linarith only [h3]) (exp_pos (-(a / 2)))
  have hPs3_μ : Ps ^ (-(3 : ℝ)) ≤ 10 ^ 5 * μ := by
    have hL2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith only [hν1]
    have h1 : Ps ^ (-(3 : ℝ)) ≤ Ps ^ (-(1 / ν)) :=
      rpow_le_rpow_of_exponent_le hPs1 (by linarith only [hL2])
    linarith only [h1, Hs.hμ.1]
  have hPdPs3 : Pd * Ps ^ (-(3 : ℝ)) ≤ 1 := by
    have he : Ps ^ (-(3 : ℝ)) = Ps ^ (-(2 : ℝ)) / Ps := by
      rw [eq_div_iff hPs0.ne', ← rpow_add_one hPs0.ne']; congr 1; ring
    rw [he]
    calc Pd * (Ps ^ (-(2 : ℝ)) / Ps) = (Pd / Ps) * Ps ^ (-(2 : ℝ)) := by ring
      _ ≤ (14400 * a ^ 2) * Ps ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_right hPd_Ps (rpow_nonneg hPs0.le _)
      _ ≤ 1 := hPs_mu
  -- Real norms of `ouRep wu`, `ouRep wv`
  have hwu_re := (ouRep_re_of_star ha wu hwu_star).1
  have hwv_re := (ouRep_re_of_star ha wv hwv_star).1
  -- Auxiliary: `∫_{Ioc p q} ‖ouRepD φ1‖ ≤ N_tv` for `0 ≤ p ≤ q ≤ 2`
  have htv_sub : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ 2 →
      ∫ x in Ioc p q, ‖ouRepD ha φ1 x‖ ≤ N_tv := by
    intro p q hp hpq hq2
    have hcont := (ouRep_domain ha φ1).1.norm
    have hI2 : IntegrableOn (fun x => ‖ouRepD ha φ1 x‖) (Ioc 0 2) :=
      (hcont.mono (t := Icc 0 2) fun _ hx => hx.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hsub : Ioc p q ⊆ Ioc 0 2 := fun x hx => ⟨lt_of_le_of_lt hp hx.1, hx.2.trans hq2⟩
    have h1 : ∫ x in Ioc p q, ‖ouRepD ha φ1 x‖ ≤ ∫ x in Ioc (0 : ℝ) 2, ‖ouRepD ha φ1 x‖ :=
      setIntegral_mono_set hI2
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun _ _ => norm_nonneg _))
        (Eventually.of_forall hsub)
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)] at h1
    exact h1.trans hφ_tv2
  -- Growth of `f(x) / f(0)` on `[0, ∞)`: `≤ 1` on `[0, x_h]` and `≤ 1 + x` on `[x_h, ∞)`
  have hf0_pos : 0 < f 0 := (Hs.henv 0 le_rfl).1
  have hf_ratio_le : ∀ x ≥ 0, f x / f 0 ≤ 1 + x := by
    intro x hx
    by_cases hxh : x ≤ x_h
    · by_cases hxc : x ≤ x_cs
      · have := Hs.hfcold x ⟨hx, hxc⟩
        calc f x / f 0 ≤ f 0 / f 0 := div_le_div_of_nonneg_right this hf0_pos.le
          _ = 1 := div_self hf0_pos.ne'
          _ ≤ 1 + x := by linarith only [hx]
      · -- Wait: for `x ∈ [x_cs, x_h]`, is `f x ≤ f 0`? Check `Hs.henv x hx`: `f x ≤ f 0 * (1 + x)^{1/4}`!!
        have h1 := (Hs.henv x hx).2
        have hq : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
          have := rpow_le_rpow_of_exponent_le (by linarith only [hx] : (1 : ℝ) ≤ 1 + x)
            (by norm_num : (1 / 4 : ℝ) ≤ 1)
          rwa [rpow_one] at this
        rw [div_le_iff₀ hf0_pos]
        exact h1.trans ((mul_le_mul_of_nonneg_left hq hf0_pos.le).trans_eq (mul_comm _ _))
    · have h1 := (Hs.henv x hx).2
      have hq : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
        have := rpow_le_rpow_of_exponent_le (by linarith only [hx] : (1 : ℝ) ≤ 1 + x)
          (by norm_num : (1 / 4 : ℝ) ≤ 1)
        rwa [rpow_one] at this
      rw [div_le_iff₀ hf0_pos]
      exact h1.trans ((mul_le_mul_of_nonneg_left hq hf0_pos.le).trans_eq (mul_comm _ _))
  -- Even better: `f x / f 0 ≤ (1 + x)^{1/4}` holds EVERYWHERE on `[0, ∞)` by `Hs.henv`!!
  -- And on `[0, x_cs]`, `f x ≤ f 0`, while on `[x_cs, x_h]`, `f x / f 0 ≤ (1 + 3/2)^{1/4} ≤ 2`!
  have hf_ratio_strip : ∀ x ∈ Icc 0 x_h, f x / f 0 ≤ 2 := by
    intro x hx
    have h1 := (Hs.henv x hx.1).2
    have hq : (1 + x) ^ (1 / 4 : ℝ) ≤ 2 := by
      have : (1 + x) ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) :=
        rpow_le_rpow (by linarith only [hx.1]) (by linarith only [hx.2, hxh2]) (by norm_num)
      have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
      linarith only [this, h16]
    rw [div_le_iff₀ hf0_pos]
    exact h1.trans ((mul_le_mul_of_nonneg_left hq hf0_pos.le).trans_eq (mul_comm _ _))
  -- Integrability & bound for the fuel pairing `F_u(x) = gw a x * ‖ouRep wu x‖ * ‖x * ouRepD φ1 x‖`
  set Fu : ℝ → ℝ := fun x => gw a x * ‖ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x‖ *
    ‖(x : ℂ) * ouRepD ha φ1 x‖
  set Fv : ℝ → ℝ := fun x => gw a x * ‖ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x‖ *
    ‖(x : ℂ) * ouRepD ha φ2 x‖
  have hFu_cont : ContinuousOn Fu (Ici 0) :=
    ((continuous_gw a).continuousOn.mul (ouRep_spec ha (mem_formDomain_of_ouDomain ha wu)).1.norm).mul
      ((Complex.continuous_ofReal.continuousOn.mul (ouRep_domain ha φ1).1).norm)
  have hFv_cont : ContinuousOn Fv (Ici 0) :=
    ((continuous_gw a).continuousOn.mul (ouRep_spec ha (mem_formDomain_of_ouDomain ha wv)).1.norm).mul
      ((Complex.continuous_ofReal.continuousOn.mul (ouRep_domain ha φ2).1).norm)
  -- Helper: `gw (a / ν) x_cs ≤ 3 * 10^5 * (120 * a^2)^2 * μ`
  have hgwν_xcs : gw (a / ν) x_cs ≤ 3 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * μ := by
    have h1mx : 1 - x_cs ≤ (100 * log Ps + 2) / Ps := by
      have hc0 : -5 / 4 ≤ innerC0 ∧ innerC0 ≤ 1 := innerC0_bounds
      have hxeq : 1 - x_cs = (100 * log Ps + innerC0) / Ps := by simp only [x_cs, stripX]; ring
      rw [hxeq]; exact div_le_div_of_nonneg_right (by linarith only [hc0.2]) hPs0.le
    have hdiff : a / (2 * ν) * (1 - x_cs ^ 2) ≤ 1 := by
      have : 1 - x_cs ^ 2 = (1 + x_cs) * (1 - x_cs) := by ring
      rw [this]
      have h2 : (1 + x_cs) * (1 - x_cs) ≤ (200 * log Ps + 4) / Ps := by
        calc (1 + x_cs) * (1 - x_cs) ≤ 2 * ((100 * log Ps + 2) / Ps) :=
              mul_le_mul (by linarith only [hxc_s1]) h1mx (by linarith only [hxc_s1]) (by norm_num)
          _ = (200 * log Ps + 4) / Ps := by ring
      calc a / (2 * ν) * ((1 + x_cs) * (1 - x_cs))
          ≤ a / (2 * ν) * ((200 * log Ps + 4) / Ps) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (a * (200 * log Ps + 4)) / (2 * ν * Ps) := by ring
        _ ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hPs_xc_a, hν0, hPs0]
    have hsplit : gw (a / ν) x_cs = exp (-(a / ν / 2)) * exp (a / (2 * ν) * (1 - x_cs ^ 2)) := by
      unfold gw; rw [← exp_add]; congr 1; ring
    have he3 : exp (a / (2 * ν) * (1 - x_cs ^ 2)) ≤ 3 :=
      (exp_le_exp.mpr hdiff).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    have hng := natural_gauss_le ha1 hν1 hν2.le hPs0 Hs.hμ.1 Hs.hm1.2
    rw [hsplit]
    calc exp (-(a / ν / 2)) * exp (a / (2 * ν) * (1 - x_cs ^ 2))
        ≤ (10 ^ 5 * (120 * a ^ 2) ^ 2 * μ) * 3 := mul_le_mul hng he3 (exp_pos _).le (by positivity)
      _ = 3 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * μ := by ring
  -- Helper: `gw a x_cd ≤ 360 * a ^ 2 / Pd`
  have hgw_xcd : gw a x_cd ≤ 360 * a ^ 2 / Pd := by
    have h1mx : 1 - x_cd ≤ (100 * log Pd + 2) / Pd := by
      have hc0 : -5 / 4 ≤ innerC0 ∧ innerC0 ≤ 1 := innerC0_bounds
      have hxeq : 1 - x_cd = (100 * log Pd + innerC0) / Pd := by simp only [x_cd, stripX]; ring
      rw [hxeq]; exact div_le_div_of_nonneg_right (by linarith only [hc0.2]) hPd0.le
    have hdiff : a * (1 - x_cd ^ 2) / 2 ≤ 1 := by
      have : 1 - x_cd ^ 2 = (1 + x_cd) * (1 - x_cd) := by ring
      rw [this]
      have h2 : (1 + x_cd) * (1 - x_cd) ≤ (200 * log Pd + 4) / Pd := by
        calc (1 + x_cd) * (1 - x_cd) ≤ 2 * ((100 * log Pd + 2) / Pd) :=
              mul_le_mul (by linarith only [hxc_d1]) h1mx (by linarith only [hxc_d1]) (by norm_num)
          _ = (200 * log Pd + 4) / Pd := by ring
      have h3 : a * ((1 + x_cd) * (1 - x_cd)) ≤ 1 := by
        calc a * ((1 + x_cd) * (1 - x_cd)) ≤ a * ((200 * log Pd + 4) / Pd) :=
              mul_le_mul_of_nonneg_left h2 ha.le
          _ = a * (200 * log Pd + 4) / Pd := by ring
          _ ≤ 1 := by rw [div_le_one hPd0]; exact hPd_xc_a
      linarith only [h3]
    have hsplit : gw a x_cd = exp (-(a / 2)) * exp (a * (1 - x_cd ^ 2) / 2) := by
      unfold gw; rw [← exp_add]; congr 1; ring
    have he3 : exp (a * (1 - x_cd ^ 2) / 2) ≤ 3 :=
      (exp_le_exp.mpr hdiff).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    have hea : exp (-(a / 2)) ≤ 120 * a ^ 2 / Pd := by rw [le_div_iff₀ hPd0, mul_comm]; exact hmPd2
    rw [hsplit]
    calc exp (-(a / 2)) * exp (a * (1 - x_cd ^ 2) / 2) ≤ (120 * a ^ 2 / Pd) * 3 :=
          mul_le_mul hea he3 (exp_pos _).le (by positivity)
      _ = 360 * a ^ 2 / Pd := by ring
  -- Decompose `Fu x ≤ H_part x + J_part x` for all `x > 0`
  set Hpart : ℝ → ℝ := fun x =>
    c_amp * gw (a / ν) x * (f x / f 0) * (x * ‖ouRepD ha φ1 x‖)
  set Jpart : ℝ → ℝ := fun x =>
    gw a x * |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re - c_amp * (f x / f 0) / hRat a ν x| *
      (x * ‖ouRepD ha φ1 x‖)
  have hFu_le_HJ : ∀ x > 0, Fu x ≤ Hpart x + Jpart x := by
    intro x hx
    simp only [Fu, Hpart, Jpart]
    rw [(hwu_re x hx.le).2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    have htri : |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re| ≤
        c_amp * (f x / f 0) / hRat a ν x +
          |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re - c_amp * (f x / f 0) / hRat a ν x| := by
      have hfpos : 0 ≤ c_amp * (f x / f 0) / hRat a ν x :=
        div_nonneg (mul_nonneg hc_bd.1 (div_nonneg (Hs.henv x hx.le).1.le hf0_pos.le)) (exp_pos _).le
      have h1 := abs_add_le (c_amp * (f x / f 0) / hRat a ν x)
        ((ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re - c_amp * (f x / f 0) / hRat a ν x)
      rw [add_sub_cancel, abs_of_nonneg hfpos] at h1; exact h1
    have hrat : gw a x * (c_amp * (f x / f 0) / hRat a ν x) = c_amp * gw (a / ν) x * (f x / f 0) := by
      have hinv := gw_div_eq_inv_hRat a ν x
      have hne : gw a x ≠ 0 := (gw_pos a x).ne'
      calc gw a x * (c_amp * (f x / f 0) / hRat a ν x)
          = c_amp * (gw a x * (hRat a ν x)⁻¹) * (f x / f 0) := by rw [div_eq_mul_inv]; ring
        _ = c_amp * (gw a x * (gw (a / ν) x / gw a x)) * (f x / f 0) := by rw [← hinv]
        _ = c_amp * gw (a / ν) x * (f x / f 0) := by rw [mul_div_cancel₀ _ hne]
    calc gw a x * |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re| * (x * ‖ouRepD ha φ1 x‖)
        ≤ gw a x * (c_amp * (f x / f 0) / hRat a ν x +
            |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re - c_amp * (f x / f 0) / hRat a ν x|) *
            (x * ‖ouRepD ha φ1 x‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri (gw_pos _ _).le)
            (mul_nonneg hx.le (norm_nonneg _))
      _ = gw a x * (c_amp * (f x / f 0) / hRat a ν x) * (x * ‖ouRepD ha φ1 x‖) +
          gw a x * |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re - c_amp * (f x / f 0) / hRat a ν x| *
            (x * ‖ouRepD ha φ1 x‖) := by ring
      _ = _ := by rw [hrat]
  -- Continuity of `Hpart` and `Jpart` on `Ici 0`
  have hf_cont : ContinuousOn f (Ici 0) := fun x hx =>
    (Hs.hode x hx).1.continuousAt.continuousWithinAt
  have hHpart_c : ContinuousOn Hpart (Ici 0) :=
    ((continuousOn_const.mul (continuous_gw (a / ν)).continuousOn).mul (hf_cont.div_const (f 0))).mul
      (continuousOn_id.mul (ouRep_domain ha φ1).1.norm)
  have hJpart_c : ContinuousOn Jpart (Ici 0) := by
    have hhrat_c : ContinuousOn (hRat a ν) (Ici 0) :=
      (differentiable_expSq _).continuous.continuousOn
    have hwu_c := Complex.continuous_re.comp_continuousOn
      (ouRep_spec ha (mem_formDomain_of_ouDomain ha wu)).1
    have hdiff_c : ContinuousOn (fun x => (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re -
        c_amp * (f x / f 0) / hRat a ν x) (Ici 0) :=
      hwu_c.sub ((continuousOn_const.mul (hf_cont.div_const (f 0))).div hhrat_c fun x _ =>
        by unfold hRat expSq; exact (exp_pos _).ne')
    exact ((continuous_gw a).continuousOn.mul hdiff_c.abs).mul
      (continuousOn_id.mul (ouRep_domain ha φ1).1.norm)
  -- Bound `Hpart` on `(0, x_cs]`, `(x_cs, x_h]`, `(x_h, ∞)`
  have hH_all : IntegrableOn Hpart (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), Hpart x ≤
        N_c * (N_nat + 6 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * N_tv + 10 ^ 5 * N_hot) * μ := by
    have hI1 : IntegrableOn Hpart (Ioc 0 x_cs) :=
      (hHpart_c.mono (t := Icc 0 x_cs) fun _ hx => hx.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hI2 : IntegrableOn Hpart (Ioc x_cs x_h) :=
      (hHpart_c.mono (t := Icc x_cs x_h) fun _ hx => hxc_s0.trans hx.1).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hdom3 : ∀ x ∈ Ioi x_h, ‖Hpart x‖ ≤
        N_c * (gw a x * (1 + x) ^ (2 : ℝ) * ‖ouRepD ha φ1 x‖) := by
      intro x hx
      have hx0 : 0 < x := by linarith only [hxh1, mem_Ioi.mp hx]
      have hfpos := (Hs.henv x hx0.le).1
      have hH_nn : 0 ≤ Hpart x :=
        mul_nonneg (mul_nonneg (mul_nonneg hc_bd.1 (gw_pos _ _).le) (div_nonneg hfpos.le hf0_pos.le))
          (mul_nonneg hx0.le (norm_nonneg _))
      rw [Real.norm_eq_abs, abs_of_nonneg hH_nn]
      simp only [Hpart]
      have hgw_le : gw (a / ν) x ≤ gw a x := by
        unfold gw; apply exp_le_exp.mpr
        have h1 : a ≤ a / ν := by rw [le_div_iff₀ hν0]; nlinarith only [ha, hν2]
        nlinarith only [h1, sq_nonneg x]
      have hfr := hf_ratio_le x hx0.le
      have hx12 : (1 + x) * x ≤ (1 + x) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; nlinarith only [hx0]
      calc c_amp * gw (a / ν) x * (f x / f 0) * (x * ‖ouRepD ha φ1 x‖)
          ≤ N_c * gw a x * (1 + x) * (x * ‖ouRepD ha φ1 x‖) :=
            mul_le_mul (mul_le_mul (mul_le_mul hc_bd.2 hgw_le (gw_pos _ _).le hNc) hfr
              (div_nonneg hfpos.le hf0_pos.le) (mul_nonneg hNc (gw_pos _ _).le)) le_rfl
              (mul_nonneg hx0.le (norm_nonneg _))
              (mul_nonneg (mul_nonneg hNc (gw_pos _ _).le) (by linarith only [hx0]))
        _ = N_c * (gw a x * ((1 + x) * x) * ‖ouRepD ha φ1 x‖) := by ring
        _ ≤ N_c * (gw a x * (1 + x) ^ (2 : ℝ) * ‖ouRepD ha φ1 x‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hx12 (gw_pos _ _).le) (norm_nonneg _)) hNc
    have hI3 : IntegrableOn Hpart (Ioi x_h) :=
      (hφ_hot_u'.1.const_mul N_c).mono'
        ((hHpart_c.mono (t := Ioi x_h) fun _ hx =>
          mem_Ici.mpr (by linarith only [hxh1, mem_Ioi.mp hx])).aestronglyMeasurable
          measurableSet_Ioi)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hdom3))
    have hu1 : Ioc 0 x_cs ∪ Ioc x_cs x_h = Ioc 0 x_h := Ioc_union_Ioc_eq_Ioc hxc_s0 (hxc_s1.trans hxh1)
    have hu2 : Ioc 0 x_h ∪ Ioi x_h = Ioi 0 := Ioc_union_Ioi_eq_Ioi (by linarith only [hxh1])
    have hI12 : IntegrableOn Hpart (Ioc 0 x_h) := by rw [← hu1]; exact hI1.union hI2
    have hI_all : IntegrableOn Hpart (Ioi 0) := by rw [← hu2]; exact hI12.union hI3
    refine ⟨hI_all, ?_⟩
    rw [← hu2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hI12 hI3,
      ← hu1, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hI1 hI2]
    have hb1 : ∫ x in Ioc 0 x_cs, Hpart x ≤ N_c * N_nat * μ := by
      have hpt : ∀ x ∈ Ioc 0 x_cs, ‖Hpart x‖ ≤ N_c * N_nat * μ := by
        intro x hx
        have hfpos := (Hs.henv x hx.1.le).1
        have hH_nn : 0 ≤ Hpart x :=
          mul_nonneg (mul_nonneg (mul_nonneg hc_bd.1 (gw_pos _ _).le) (div_nonneg hfpos.le hf0_pos.le))
            (mul_nonneg hx.1.le (norm_nonneg _))
        rw [Real.norm_eq_abs, abs_of_nonneg hH_nn]
        simp only [Hpart]
        have hf1 : f x / f 0 ≤ 1 := (div_le_one hf0_pos).mpr (Hs.hfcold x ⟨hx.1.le, hx.2⟩)
        have hnat := hφ_nat x ⟨hx.1.le, hx.2⟩
        calc c_amp * gw (a / ν) x * (f x / f 0) * (x * ‖ouRepD ha φ1 x‖)
            = c_amp * (f x / f 0) * x * (gw (a / ν) x * ‖ouRepD ha φ1 x‖) := by ring
          _ ≤ N_c * 1 * 1 * (N_nat * μ) :=
              mul_le_mul (mul_le_mul (mul_le_mul hc_bd.2 hf1 (div_nonneg hfpos.le hf0_pos.le) hNc)
                (hx.2.trans hxc_s1) hx.1.le (by linarith only [hNc])) hnat
                (mul_nonneg (gw_pos _ _).le (norm_nonneg _)) (by linarith only [hNc])
          _ = N_c * N_nat * μ := by ring
      have h1 := (Real.le_norm_self _).trans
        (norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hpt)
      rw [Real.volume_real_Ioc_of_le hxc_s0, sub_zero] at h1
      exact h1.trans (mul_le_of_le_one_right (by positivity) hxc_s1)
    have hb2 : ∫ x in Ioc x_cs x_h, Hpart x ≤ N_c * (6 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * N_tv) * μ := by
      have hI_u' : IntegrableOn (fun x => ‖ouRepD ha φ1 x‖) (Ioc x_cs x_h) :=
        ((ouRep_domain ha φ1).1.norm.mono (t := Icc x_cs x_h) fun _ hx =>
          hxc_s0.trans hx.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hmono : ∫ x in Ioc x_cs x_h, Hpart x ≤
          ∫ x in Ioc x_cs x_h, (N_c * (6 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * μ)) * ‖ouRepD ha φ1 x‖ := by
        refine setIntegral_mono_on hI2 (hI_u'.const_mul _) measurableSet_Ioc fun x hx => ?_
        have hx0 : 0 ≤ x := hxc_s0.trans hx.1.le
        have hfpos := (Hs.henv x hx0).1
        simp only [Hpart]
        have hgw : gw (a / ν) x ≤ 3 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * μ :=
          (gw_le_gw (by positivity) hxc_s0 hx.1.le).trans hgwν_xcs
        have hfr_43 : f x / f 0 ≤ 4 / 3 := by
          have h1 := (Hs.henv x hx0).2
          have hq : (1 + x) ^ (1 / 4 : ℝ) ≤ 4 / 3 := by
            have hle : (1 + x) ^ (1 / 4 : ℝ) ≤ ((4 / 3 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
              rpow_le_rpow (by linarith only [hx0]) (by norm_num; linarith only [hx.2, hxh2]) (by norm_num)
            rw [← rpow_mul (by norm_num)] at hle; norm_num at hle; exact hle
          rw [div_le_iff₀ hf0_pos]
          exact h1.trans ((mul_le_mul_of_nonneg_left hq hf0_pos.le).trans_eq (mul_comm _ _))
        have hprod : f x / f 0 * x ≤ 2 := by
          calc f x / f 0 * x ≤ (4 / 3) * (3 / 2) :=
                mul_le_mul hfr_43 (hx.2.trans hxh2) hx0 (by norm_num)
            _ = 2 := by norm_num
        calc c_amp * gw (a / ν) x * (f x / f 0) * (x * ‖ouRepD ha φ1 x‖)
            = c_amp * gw (a / ν) x * (f x / f 0 * x) * ‖ouRepD ha φ1 x‖ := by ring
          _ ≤ N_c * (3 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * μ) * 2 * ‖ouRepD ha φ1 x‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul hc_bd.2 hgw (gw_pos _ _).le hNc) hprod
                  (mul_nonneg (div_nonneg hfpos.le hf0_pos.le) hx0) (by positivity)) (norm_nonneg _)
          _ = N_c * (6 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * μ) * ‖ouRepD ha φ1 x‖ := by ring
      rw [integral_const_mul] at hmono
      have htv := htv_sub hxc_s0 (hxc_s1.trans hxh1) (by linarith only [hxh2])
      exact (hmono.trans (mul_le_mul_of_nonneg_left htv (by positivity))).trans_eq (by ring)
    have hb3 : ∫ x in Ioi x_h, Hpart x ≤ N_c * (10 ^ 5 * N_hot) * μ := by
      have hmono : ∫ x in Ioi x_h, Hpart x ≤
          N_c * ∫ x in Ioi x_h, gw a x * (1 + x) ^ (2 : ℝ) * ‖ouRepD ha φ1 x‖ := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hI3 (hφ_hot_u'.1.const_mul N_c) measurableSet_Ioi fun x hx => ?_
        have hx0 : 0 < x := by linarith only [hxh1, mem_Ioi.mp hx]
        have hfpos := (Hs.henv x hx0.le).1
        have hH_nn : 0 ≤ Hpart x :=
          mul_nonneg (mul_nonneg (mul_nonneg hc_bd.1 (gw_pos _ _).le) (div_nonneg hfpos.le hf0_pos.le))
            (mul_nonneg hx0.le (norm_nonneg _))
        have h1 := hdom3 x hx
        rwa [Real.norm_eq_abs, abs_of_nonneg hH_nn] at h1
      calc ∫ x in Ioi x_h, Hpart x ≤ N_c * (N_hot * Ps ^ (-(3 : ℝ))) :=
            hmono.trans (mul_le_mul_of_nonneg_left hφ_hot_u'.2 hNc)
        _ ≤ N_c * (N_hot * (10 ^ 5 * μ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPs3_μ hNhot) hNc
        _ = N_c * (10 ^ 5 * N_hot) * μ := by ring
    exact (add_le_add (add_le_add hb1 hb2) hb3).trans_eq (by ring)
  -- Bound `Jpart` on `(0, x_cd]`, `(x_cd, x_h]`, `(x_h, ∞)`
  have hJ_all : IntegrableOn Jpart (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), Jpart x ≤ N_J * (N_tv + 2160 * a ^ 2 * N_tv + N_hot) * μ := by
    have hI1 : IntegrableOn Jpart (Ioc 0 x_cd) :=
      (hJpart_c.mono (t := Icc 0 x_cd) fun _ hx => hx.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hI2 : IntegrableOn Jpart (Ioc x_cd x_h) :=
      (hJpart_c.mono (t := Icc x_cd x_h) fun _ hx => hxc_d0.trans hx.1).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hdom3 : ∀ x ∈ Ioi x_h, ‖Jpart x‖ ≤
        (N_J * μ * Pd) * (gw a x * (1 + x) ^ (2 : ℝ) * ‖ouRepD ha φ1 x‖) := by
      intro x hx
      have hx0 : 0 < x := by linarith only [hxh1, mem_Ioi.mp hx]
      have hJ_nn : 0 ≤ Jpart x :=
        mul_nonneg (mul_nonneg (gw_pos _ _).le (abs_nonneg _)) (mul_nonneg hx0.le (norm_nonneg _))
      rw [Real.norm_eq_abs, abs_of_nonneg hJ_nn]
      simp only [Jpart]
      have hJh := hJu_hot x (hxc_d1.trans (hxh1.trans (mem_Ioi.mp hx).le))
      have hx12 : (1 + x) * x ≤ (1 + x) ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith only [hx0]
      calc gw a x * |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re - c_amp * (f x / f 0) / hRat a ν x| *
            (x * ‖ouRepD ha φ1 x‖)
          ≤ gw a x * (N_J * μ * Pd * (1 + x)) * (x * ‖ouRepD ha φ1 x‖) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJh (gw_pos _ _).le)
              (mul_nonneg hx0.le (norm_nonneg _))
        _ = (N_J * μ * Pd) * (gw a x * ((1 + x) * x) * ‖ouRepD ha φ1 x‖) := by ring
        _ ≤ (N_J * μ * Pd) * (gw a x * (1 + x) ^ (2 : ℝ) * ‖ouRepD ha φ1 x‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hx12 (gw_pos _ _).le) (norm_nonneg _)) (by positivity)
    have hI3 : IntegrableOn Jpart (Ioi x_h) :=
      (hφ_hot_u'.1.const_mul (N_J * μ * Pd)).mono'
        ((hJpart_c.mono (t := Ioi x_h) fun _ hx =>
          mem_Ici.mpr (by linarith only [hxh1, mem_Ioi.mp hx])).aestronglyMeasurable
          measurableSet_Ioi)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hdom3))
    have hu1 : Ioc 0 x_cd ∪ Ioc x_cd x_h = Ioc 0 x_h := Ioc_union_Ioc_eq_Ioc hxc_d0 (hxc_d1.trans hxh1)
    have hu2 : Ioc 0 x_h ∪ Ioi x_h = Ioi 0 := Ioc_union_Ioi_eq_Ioi (by linarith only [hxh1])
    have hI12 : IntegrableOn Jpart (Ioc 0 x_h) := by rw [← hu1]; exact hI1.union hI2
    have hI_all : IntegrableOn Jpart (Ioi 0) := by rw [← hu2]; exact hI12.union hI3
    refine ⟨hI_all, ?_⟩
    rw [← hu2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hI12 hI3,
      ← hu1, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hI1 hI2]
    have hb1 : ∫ x in Ioc 0 x_cd, Jpart x ≤ N_J * N_tv * μ := by
      have hI_u' : IntegrableOn (fun x => ‖ouRepD ha φ1 x‖) (Ioc 0 x_cd) :=
        ((ouRep_domain ha φ1).1.norm.mono (t := Icc 0 x_cd) fun _ hx => hx.1).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      have hmono : ∫ x in Ioc 0 x_cd, Jpart x ≤ ∫ x in Ioc 0 x_cd, (N_J * μ) * ‖ouRepD ha φ1 x‖ := by
        refine setIntegral_mono_on hI1 (hI_u'.const_mul _) measurableSet_Ioc fun x hx => ?_
        simp only [Jpart]
        have h1 := hJu_cold x ⟨hx.1.le, hx.2⟩
        calc gw a x * |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re - c_amp * (f x / f 0) / hRat a ν x| *
              (x * ‖ouRepD ha φ1 x‖)
            = (gw a x * |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re -
                c_amp * (f x / f 0) / hRat a ν x|) * x * ‖ouRepD ha φ1 x‖ := by ring
          _ ≤ (N_J * μ) * 1 * ‖ouRepD ha φ1 x‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul h1 (hx.2.trans hxc_d1) hx.1.le (by positivity))
                (norm_nonneg _)
          _ = (N_J * μ) * ‖ouRepD ha φ1 x‖ := by rw [mul_one]
      rw [integral_const_mul] at hmono
      exact (hmono.trans (mul_le_mul_of_nonneg_left (htv_sub le_rfl hxc_d0 (by linarith only [hxc_d1]))
        (by positivity))).trans_eq (by ring)
    have hb2 : ∫ x in Ioc x_cd x_h, Jpart x ≤ N_J * (2160 * a ^ 2 * N_tv) * μ := by
      have hI_u' : IntegrableOn (fun x => ‖ouRepD ha φ1 x‖) (Ioc x_cd x_h) :=
        ((ouRep_domain ha φ1).1.norm.mono (t := Icc x_cd x_h) fun _ hx =>
          hxc_d0.trans hx.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hmono : ∫ x in Ioc x_cd x_h, Jpart x ≤
          ∫ x in Ioc x_cd x_h, (N_J * 2160 * a ^ 2 * μ) * ‖ouRepD ha φ1 x‖ := by
        refine setIntegral_mono_on hI2 (hI_u'.const_mul _) measurableSet_Ioc fun x hx => ?_
        have hx0 : 0 ≤ x := hxc_d0.trans hx.1.le
        simp only [Jpart]
        have hgw : gw a x ≤ 360 * a ^ 2 / Pd := (gw_le_gw ha.le hxc_d0 hx.1.le).trans hgw_xcd
        have hJh := hJu_hot x hx.1.le
        have hx1 : (1 + x) * x ≤ 6 := by nlinarith only [hx0, hx.2, hxh2]
        calc gw a x * |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re - c_amp * (f x / f 0) / hRat a ν x| *
              (x * ‖ouRepD ha φ1 x‖)
            ≤ (360 * a ^ 2 / Pd) * (N_J * μ * Pd * (1 + x)) * (x * ‖ouRepD ha φ1 x‖) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hgw hJh (abs_nonneg _) (by positivity))
                (mul_nonneg hx0 (norm_nonneg _))
          _ = N_J * 360 * a ^ 2 * μ * ((1 + x) * x) * ‖ouRepD ha φ1 x‖ := by
              field_simp [hPd0.ne']
          _ ≤ N_J * 360 * a ^ 2 * μ * 6 * ‖ouRepD ha φ1 x‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx1 (by positivity)) (norm_nonneg _)
          _ = (N_J * 2160 * a ^ 2 * μ) * ‖ouRepD ha φ1 x‖ := by ring
      rw [integral_const_mul] at hmono
      exact (hmono.trans (mul_le_mul_of_nonneg_left
        (htv_sub hxc_d0 (hxc_d1.trans hxh1) (by linarith only [hxh2])) (by positivity))).trans_eq (by ring)
    have hb3 : ∫ x in Ioi x_h, Jpart x ≤ N_J * N_hot * μ := by
      have hmono : ∫ x in Ioi x_h, Jpart x ≤
          (N_J * μ * Pd) * ∫ x in Ioi x_h, gw a x * (1 + x) ^ (2 : ℝ) * ‖ouRepD ha φ1 x‖ := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hI3 (hφ_hot_u'.1.const_mul _) measurableSet_Ioi fun x hx => ?_
        have hx0 : 0 < x := by linarith only [hxh1, mem_Ioi.mp hx]
        have hJ_nn : 0 ≤ Jpart x :=
          mul_nonneg (mul_nonneg (gw_pos _ _).le (abs_nonneg _)) (mul_nonneg hx0.le (norm_nonneg _))
        have h1 := hdom3 x hx
        rwa [Real.norm_eq_abs, abs_of_nonneg hJ_nn] at h1
      calc ∫ x in Ioi x_h, Jpart x ≤ (N_J * μ * Pd) * (N_hot * Ps ^ (-(3 : ℝ))) :=
            hmono.trans (mul_le_mul_of_nonneg_left hφ_hot_u'.2 (by positivity))
        _ = N_J * N_hot * μ * (Pd * Ps ^ (-(3 : ℝ))) := by ring
        _ ≤ N_J * N_hot * μ * 1 := mul_le_mul_of_nonneg_left hPdPs3 (by positivity)
        _ = N_J * N_hot * μ := mul_one _
    exact (add_le_add (add_le_add hb1 hb2) hb3).trans_eq (by ring)
  -- Combine `Fu ≤ Hpart + Jpart`
  have hFu_int : IntegrableOn Fu (Ioi 0) :=
    (hH_all.1.add hJ_all.1).mono'
      ((hFu_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => by
        have hFu_nn : 0 ≤ Fu x :=
          mul_nonneg (mul_nonneg (gw_pos _ _).le (norm_nonneg _)) (norm_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg hFu_nn]
        exact hFu_le_HJ x (mem_Ioi.mp hx)))
  have hFu_bd : ∫ x in Ioi (0 : ℝ), Fu x ≤
      (N_c * (N_nat + 6 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * N_tv + 10 ^ 5 * N_hot) +
        N_J * (N_tv + 2160 * a ^ 2 * N_tv + N_hot)) * μ := by
    have h1 : ∫ x in Ioi (0 : ℝ), Fu x ≤ ∫ x in Ioi (0 : ℝ), (Hpart x + Jpart x) :=
      setIntegral_mono_on hFu_int (hH_all.1.add hJ_all.1) measurableSet_Ioi
        fun x hx => hFu_le_HJ x (mem_Ioi.mp hx)
    rw [integral_add hH_all.1 hJ_all.1] at h1
    exact (h1.trans (add_le_add hH_all.2 hJ_all.2)).trans_eq (by ring)
  -- Bound temperature pairing `Fv` globally using `|wv(x)| ≤ N_J * μ * Pd * (1 + x)` + `tempTV (J=1)`
  have hFv_dom : ∀ x ∈ Ioi (0 : ℝ), ‖Fv x‖ ≤
      (N_J * μ * Pd) * ((1 + x) ^ (1 : ℝ) * gw a x * |x| * ‖ouRepD ha φ2 x‖) := by
    intro x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hFv_nn : 0 ≤ Fv x :=
      mul_nonneg (mul_nonneg (gw_pos _ _).le (norm_nonneg _)) (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hFv_nn]
    simp only [Fv]
    rw [(hwv_re x hx0.le).2, norm_mul, Complex.norm_real, Real.norm_eq_abs, rpow_one]
    have hwv_x : |(ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re| ≤ N_J * μ * Pd * (1 + x) := by
      rcases le_or_gt x x_cd with hle | hgt
      · exact (hwv_cold x ⟨hx0.le, hle⟩).trans
          (le_mul_of_one_le_right (by positivity) (by linarith only [hx0]))
      · exact hwv_hot x hgt.le
    calc gw a x * |(ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re| * (|x| * ‖ouRepD ha φ2 x‖)
        ≤ gw a x * (N_J * μ * Pd * (1 + x)) * (|x| * ‖ouRepD ha φ2 x‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwv_x (gw_pos _ _).le)
            (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      _ = (N_J * μ * Pd) * ((1 + x) * gw a x * |x| * ‖ouRepD ha φ2 x‖) := by ring
  have hFv_int : IntegrableOn Fv (Ioi 0) :=
    (hφ_tv_v.1.const_mul (N_J * μ * Pd)).mono'
      ((hFv_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hFv_dom))
  have hFv_bd : ∫ x in Ioi (0 : ℝ), Fv x ≤ N_J * (14400 * a ^ 2 * N_v) * μ := by
    have hmono : ∫ x in Ioi (0 : ℝ), Fv x ≤
        (N_J * μ * Pd) * ∫ x in Ioi (0 : ℝ), (1 + x) ^ (1 : ℝ) * gw a x * |x| * ‖ouRepD ha φ2 x‖ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hFv_int (hφ_tv_v.1.const_mul _) measurableSet_Ioi fun x hx => ?_
      have hFv_nn : 0 ≤ Fv x :=
        mul_nonneg (mul_nonneg (gw_pos _ _).le (norm_nonneg _)) (norm_nonneg _)
      have h1 := hFv_dom x hx
      rwa [Real.norm_eq_abs, abs_of_nonneg hFv_nn] at h1
    calc ∫ x in Ioi (0 : ℝ), Fv x ≤ (N_J * μ * Pd) * (N_v / Ps) :=
          hmono.trans (mul_le_mul_of_nonneg_left hφ_tv_v.2 (by positivity))
      _ = N_J * N_v * μ * (Pd / Ps) := by ring
      _ ≤ N_J * N_v * μ * (14400 * a ^ 2) := mul_le_mul_of_nonneg_left hPd_Ps (by positivity)
      _ = N_J * (14400 * a ^ 2 * N_v) * μ := by ring
  have hsum_bd : (∫ x in Ioi (0 : ℝ), Fu x) + (∫ x in Ioi (0 : ℝ), Fv x) ≤
      (N_c * (N_nat + 6 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * N_tv + 10 ^ 5 * N_hot) +
        N_J * (N_tv + 2160 * a ^ 2 * N_tv + N_hot + 14400 * a ^ 2 * N_v)) * μ :=
    (add_le_add hFu_bd hFv_bd).trans_eq (by ring)
  -- Connect `‖ψA (dilOp ha φ1, dilOp ha φ2)‖` to `∫ Fu + ∫ Fv`
  have hψ_le_sum : ‖ψA (dilOp ha φ1, dilOp ha φ2)‖ ≤
      (∫ x in Ioi (0 : ℝ), Fu x) + (∫ x in Ioi (0 : ℝ), Fv x) := by
    rw [hrep]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [L2.inner_def]
      have hae : (fun x => inner ℂ ((wu : Lp ℂ 2 (ouMeasure a)) x) ((dilOp ha φ1 : Lp ℂ 2 (ouMeasure a)) x))
          =ᵐ[ouMeasure a]
          fun x => conj (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x) * ((x : ℂ) * ouRepD ha φ1 x) := by
        filter_upwards [(ouRep_spec ha (mem_formDomain_of_ouDomain ha wu)).2.1, dilOp_ae ha φ1]
          with x h1 h2
        rw [h1, h2, RCLike.inner_apply']
      rw [integral_congr_ae hae, integral_ouMeasure]
      refine norm_integral_le_of_norm_le hFu_int ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun x _ => ?_))
      simp only [Fu, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_conj, ouW_eq_gw, abs_of_pos (gw_pos a x)]
      exact le_of_eq (by ring)
    · rw [L2.inner_def]
      have hae : (fun x => inner ℂ ((wv : Lp ℂ 2 (ouMeasure a)) x) ((dilOp ha φ2 : Lp ℂ 2 (ouMeasure a)) x))
          =ᵐ[ouMeasure a]
          fun x => conj (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x) * ((x : ℂ) * ouRepD ha φ2 x) := by
        filter_upwards [(ouRep_spec ha (mem_formDomain_of_ouDomain ha wv)).2.1, dilOp_ae ha φ2]
          with x h1 h2
        rw [h1, h2, RCLike.inner_apply']
      rw [integral_congr_ae hae, integral_ouMeasure]
      refine norm_integral_le_of_norm_le hFv_int ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun x _ => ?_))
      simp only [Fv, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_conj, ouW_eq_gw, abs_of_pos (gw_pos a x)]
      exact le_of_eq (by ring)
  exact ⟨hFu_int, hFv_int, hsum_bd, hψ_le_sum.trans hsum_bd⟩

end DilationAndDrift

section VariationFamily

/-! ### Section 4: Family theorems `centralspacev4:variation`, `centralspacev4:dilationnorm`,
and `centralspacev4:ampdrift` -/

variable {K K' : ℝ → ℝ → ℝ}

/-- Exponential-scale thresholds needed for `variation` and `ampdrift` (for fixed `ν ∈ [1/2, 1)`
and any fixed positive constants). -/
lemma variation_scale_thresholds {ν C₁ C₂ C₃ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) :
    ∃ A₀ : ℝ, ∀ a ≥ A₀, ∀ P : ℝ, exp (a / 3) ≤ P → P ≤ exp a →
      a * (200 * log P + 4) ≤ ν * P ∧
      C₁ * (a + 1) ^ 22 * P ^ (-(95 : ℝ)) ≤ 1 ∧
      C₂ * (a + 1) ^ 22 / P ≤ 1 / 24 ∧
      C₃ * (a + 1) ^ 15 ≤ P ^ (1 / ν - 1) ∧
      14400 * a ^ 2 * P ^ (-(2 : ℝ)) ≤ 1 := by
  have hν0 : 0 < ν := by linarith
  have hδ : 0 < 1 / ν - 1 := by rw [sub_pos, one_lt_div hν0]; exact hν2
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ) (1 / 3) (by norm_num)).eventually
    (gt_mem_nhds (show (0 : ℝ) < ν / 204 by positivity))
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (22 : ℝ) (95 / 3) (by norm_num)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (C₁ * 2 ^ 22 + 1) by positivity))
  have h3 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (22 : ℝ) (1 / 3) (by norm_num)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (24 * (C₂ * 2 ^ 22 + 1)) by positivity))
  have h4 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (15 : ℝ) ((1 / ν - 1) / 3)
    (by positivity)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (C₃ * 2 ^ 15 + 1) by positivity))
  have h5 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ) (2 / 3) (by norm_num)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 14400 by norm_num))
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp ((((h1.and h2).and h3).and h4).and h5)
  refine ⟨max A₁ 2, fun a ha P hP1 hP2 => ?_⟩
  have ha1 : A₁ ≤ a := le_trans (le_max_left _ _) ha
  have ha2 : 2 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) hP1
  have hlogP : log P ≤ a := by
    calc log P ≤ log (exp a) := Real.log_le_log hP0 hP2
      _ = a := Real.log_exp a
  obtain ⟨⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩, hs5⟩ := hA₁ a ha1
  have ha1_le : ∀ n : ℕ, (a + 1) ^ n ≤ 2 ^ n * a ^ n := fun n => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) n
  have hP_neg : ∀ r : ℝ, 0 ≤ r → P ^ (-r) ≤ exp (-(r / 3) * a) := fun r hr => by
    have h1 : exp (r / 3 * a) ≤ P ^ r := by
      have : exp (r / 3 * a) = exp (a / 3) ^ r := by rw [← Real.exp_mul]; congr 1; ring
      rw [this]; exact rpow_le_rpow (exp_pos _).le hP1 hr
    rw [rpow_neg hP0.le, show -(r / 3) * a = -(r / 3 * a) by ring, Real.exp_neg]
    exact inv_anti₀ (exp_pos _) h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.rpow_two, show -(1 / 3 : ℝ) * a = -(a / 3) by ring, Real.exp_neg, ← div_eq_mul_inv] at hs1
    rw [div_lt_div_iff₀ (exp_pos _) (by norm_num)] at hs1
    have h204 : 204 * a ^ 2 ≤ ν * P := by nlinarith [hP1, hν0]
    have h4a : 4 ≤ 4 * a := by linarith
    calc a * (200 * log P + 4) ≤ a * (200 * a + 4 * a) :=
          mul_le_mul_of_nonneg_left (by linarith [hlogP, h4a]) ha0.le
      _ = 204 * a ^ 2 := by ring
      _ ≤ ν * P := h204
  · rw [show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hs2
    have hle : C₁ * 2 ^ 22 * (a ^ 22 * exp (-(95 / 3) * a)) ≤ 1 := by
      rw [lt_div_iff₀ (by positivity)] at hs2
      have hnn : 0 ≤ a ^ 22 * exp (-(95 / 3) * a) := by positivity
      nlinarith
    calc C₁ * (a + 1) ^ 22 * P ^ (-(95 : ℝ))
        ≤ C₁ * (2 ^ 22 * a ^ 22) * exp (-(95 / 3) * a) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (ha1_le 22) hC₁) (hP_neg 95 (by norm_num))
            (rpow_nonneg hP0.le _) (by positivity)
      _ = C₁ * 2 ^ 22 * (a ^ 22 * exp (-(95 / 3) * a)) := by ring
      _ ≤ 1 := hle
  · rw [show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hs3
    have hle : C₂ * 2 ^ 22 * (a ^ 22 * exp (-(1 / 3) * a)) ≤ 1 / 24 := by
      rw [lt_div_iff₀ (by positivity)] at hs3
      have hnn : 0 ≤ a ^ 22 * exp (-(1 / 3) * a) := by positivity
      nlinarith
    have hPinv : P⁻¹ ≤ exp (-(1 / 3) * a) := by
      have := hP_neg 1 zero_le_one; rwa [rpow_neg_one] at this
    calc C₂ * (a + 1) ^ 22 / P = C₂ * (a + 1) ^ 22 * P⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ C₂ * (2 ^ 22 * a ^ 22) * exp (-(1 / 3) * a) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (ha1_le 22) hC₂) hPinv (inv_nonneg.mpr hP0.le)
            (by positivity)
      _ = C₂ * 2 ^ 22 * (a ^ 22 * exp (-(1 / 3) * a)) := by ring
      _ ≤ 1 / 24 := hle
  · rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hs4
    have hle : C₃ * 2 ^ 15 * (a ^ 15 * exp (-((1 / ν - 1) / 3) * a)) ≤ 1 := by
      rw [lt_div_iff₀ (by positivity)] at hs4
      have hnn : 0 ≤ a ^ 15 * exp (-((1 / ν - 1) / 3) * a) := by positivity
      nlinarith
    have hPm := hP_neg (1 / ν - 1) hδ.le
    have h1 : C₃ * (a + 1) ^ 15 * P ^ (-(1 / ν - 1)) ≤ 1 :=
      calc C₃ * (a + 1) ^ 15 * P ^ (-(1 / ν - 1))
          ≤ C₃ * (2 ^ 15 * a ^ 15) * exp (-((1 / ν - 1) / 3) * a) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (ha1_le 15) hC₃) hPm (rpow_nonneg hP0.le _)
              (by positivity)
        _ = C₃ * 2 ^ 15 * (a ^ 15 * exp (-((1 / ν - 1) / 3) * a)) := by ring
        _ ≤ 1 := hle
    have hmul : P ^ (-(1 / ν - 1)) * P ^ (1 / ν - 1) = 1 := by
      rw [rpow_neg hP0.le, inv_mul_cancel₀ (rpow_pos_of_pos hP0 _).ne']
    have h2 := mul_le_mul_of_nonneg_right h1 (rpow_pos_of_pos hP0 (1 / ν - 1)).le
    rw [mul_assoc, hmul, mul_one, one_mul] at h2
    exact h2
  · rw [Real.rpow_two] at hs5
    have hle : 14400 * (a ^ 2 * exp (-(2 / 3) * a)) ≤ 1 := by
      rw [lt_div_iff₀ (by norm_num)] at hs5; linarith
    calc 14400 * a ^ 2 * P ^ (-(2 : ℝ)) ≤ 14400 * a ^ 2 * exp (-(2 / 3) * a) :=
          mul_le_mul_of_nonneg_left (hP_neg 2 (by norm_num)) (by positivity)
      _ = 14400 * (a ^ 2 * exp (-(2 / 3) * a)) := by ring
      _ ≤ 1 := hle

set_option maxHeartbeats 3600000 in
/-- **Theorem `centralspacev4:variation` for the constructed family (`paper.txt` lines 10970–10989)**:
for every fixed `ν ∈ [1/2, 1)`, `N₀ ≥ pocketN0`, `r ∈ (0, 1/4]`, positive endpoint `R_end > 0`,
polynomial temperature weight `J ≥ 0`, hot decay exponent `Hexp > 0`, and hot moment weight `q ≥ 0`,
there exist `K_h ≥ 100` and fixed polynomial amplitudes such that for all sufficiently large `β`,
the `centralspacev4:hot` witness (`Pr, R, Ps, lamS, lamA, φS, φA, ψA`) satisfies for BOTH
normalized central columns `φ ∈ {φS, φA}`:
1. **`centralspacev4:fuelTV`** (both on `[0, 2]` and on `[0, R_end]`):
   `∫_0^2 ‖ouRepD φ.1‖ ≤ C_tv2 * (a + 1)^28` and `∫_0^{R_end} ‖ouRepD φ.1‖ ≤ C_tvR * (a + 1)^28`;
2. **`centralspacev4:tempTV`**:
   `IntegrableOn (x ↦ (1 + x)^J gw a x |x| ‖ouRepD φ.2 x‖) (Ioi 0)` and
   `∫_0^∞ (1 + x)^J gw a x |x| ‖ouRepD φ.2 x‖ ≤ C_vJ * (a + 1)^29 / Ps`;
3. **`centralspacev4:naturalfuel`**:
   `∀ x ∈ [0, stripX Ps (-100 log Ps)], gw (a / ν) x * ‖ouRepD φ.1 x‖ ≤ C_nat * (a + 1)^35 * Pr.μ`;
4. **Hot Gaussian-weighted fuel derivative tail**:
   `IntegrableOn (x ↦ gw a x (1 + x)^q ‖ouRepD φ.1 x‖) (Ioi x_h)` and
   `∫_{x_h}^∞ gw a x (1 + x)^q ‖ouRepD φ.1 x‖ ≤ 3^(q + 1) C_h (a + 1)^22 Ps^{-Hexp}`. -/
theorem centralspacev4_variation_family (hF : ColdFamily K K') {ν N₀ r R_end J Hexp q : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) (hRend : 0 < R_end)
    (hJ : 0 ≤ J) (_hHexp : 0 < Hexp) (hq : 0 ≤ q) :
    ∃ (K_h C_h C_tv2 C_tvR C_vJ C_nat KA KN Cq : ℝ),
      100 ≤ K_h ∧ 0 ≤ C_h ∧ 0 ≤ C_tv2 ∧ 0 ≤ C_tvR ∧ 0 ≤ C_vJ ∧ 0 ≤ C_nat ∧
      0 ≤ KA ∧ 0 ≤ KN ∧ 0 < Cq ∧
      ∃ β₀ : ℝ, ∀ β ≥ β₀,
        ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile)
          (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
          (Ps lamS lamA : ℝ)
          (φS φA : (ouDomain ha).prod (ouDomain ha))
          (ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
          -- Profile, scale, `DirectHyp`, eigenpairs, and cut locations
          Pr.E = profE K K' β ν (mZero K K' β ν) ∧
          Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
            asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
          Continuous Pr.E ∧ Continuous Pr.F ∧ 800 ≤ (mZero K K' β ν).2.2.2.1 ∧ 0 < Ps ∧
          DirectHyp (mZero K K' β ν).2.2.2.1 ν Pr.μ Ps innerC0 Cq Pr.E Pr.F
            (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) ∧
          IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
              (Pr.Rm (ν := ν) (by linarith)))
            (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
              (Pr.Rm (ν := ν) (by linarith)))) R ∧
          lamS < 0 ∧ |lamS| ≤ 1 ∧ |lamS * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) + 1| ≤ 1 / 2 ∧
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith)) φS = (lamS : ℂ) •
            (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
          ‖(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ = 1 ∧
          star (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φS ∧
          |lamA| ≤ KA * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * Pr.μ ∧
          |lamA| < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) ∧
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith)) φA = (lamA : ℂ) •
            (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
          ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0 = 1 ∧
          star (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA ∧
          ψA (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 1 ∧
          (∀ g, rieszP R 0 (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
              kumG ((mZero K K' β ν).2.2.2.1 / 2)) g =
            ψA g • (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
          1 ≤ xof Ps innerC0 (K_h * Real.log Ps) ∧
          xof Ps innerC0 (K_h * Real.log Ps) ≤ 3 / 2 ∧
          -- (1) `centralspacev4:fuelTV` on `[0, 2]` and `[0, R_end]` for BOTH `φS, φA`
          (∫ x in (0 : ℝ)..2,
            ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖) ≤
            C_tv2 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28 ∧
          (∫ x in (0 : ℝ)..R_end,
            ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖) ≤
            C_tvR * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28 ∧
          (∫ x in (0 : ℝ)..2,
            ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖) ≤
            C_tv2 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28 ∧
          (∫ x in (0 : ℝ)..R_end,
            ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖) ≤
            C_tvR * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28 ∧
          -- (2) `centralspacev4:tempTV` for weight `(1 + x)^J` for BOTH `φS, φA`
          (IntegrableOn (fun x => (1 + x) ^ J * gw (mZero K K' β ν).2.2.2.1 x * |x| *
              ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖) (Ioi 0) ∧
            ∫ x in Ioi (0 : ℝ), (1 + x) ^ J * gw (mZero K K' β ν).2.2.2.1 x * |x| *
              ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖ ≤
              C_vJ * ((mZero K K' β ν).2.2.2.1 + 1) ^ 29 / Ps) ∧
          (IntegrableOn (fun x => (1 + x) ^ J * gw (mZero K K' β ν).2.2.2.1 x * |x| *
              ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖) (Ioi 0) ∧
            ∫ x in Ioi (0 : ℝ), (1 + x) ^ J * gw (mZero K K' β ν).2.2.2.1 x * |x| *
              ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖ ≤
              C_vJ * ((mZero K K' β ν).2.2.2.1 + 1) ^ 29 / Ps) ∧
          -- (3) `centralspacev4:naturalfuel` on `[0, stripX Ps (-100 log Ps)]` for BOTH `φS, φA`
          (∀ x ∈ Icc 0 (stripX Ps (-(100 * Real.log Ps))),
            gw ((mZero K K' β ν).2.2.2.1 / ν) x *
              ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ ≤
              C_nat * ((mZero K K' β ν).2.2.2.1 + 1) ^ 35 * Pr.μ) ∧
          (∀ x ∈ Icc 0 (stripX Ps (-(100 * Real.log Ps))),
            gw ((mZero K K' β ν).2.2.2.1 / ν) x *
              ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ ≤
              C_nat * ((mZero K K' β ν).2.2.2.1 + 1) ^ 35 * Pr.μ) ∧
          -- (4) Hot Gaussian-weighted fuel derivative tail of order `q` and decay `Ps^{-Hexp}`
          (IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ q *
              ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖)
              (Ioi (xof Ps innerC0 (K_h * Real.log Ps))) ∧
            ∫ x in Ioi (xof Ps innerC0 (K_h * Real.log Ps)),
              gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ q *
                ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ ≤
              3 ^ (q + 1) * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-Hexp)) ∧
          (IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ q *
              ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖)
              (Ioi (xof Ps innerC0 (K_h * Real.log Ps))) ∧
            ∫ x in Ioi (xof Ps innerC0 (K_h * Real.log Ps)),
              gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ q *
                ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ ≤
              3 ^ (q + 1) * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-Hexp)) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have h1mν : 0 < 1 - ν := by linarith
  -- Call `centralspacev4_hot_family` with `K_strip = 100` and `H_use = max Hexp 2`
  set H_use : ℝ := max Hexp 2
  have hHuse : 0 < H_use := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨K_h, C_h, N_mode, N_D, KA, KN, Cq, hKh_100, _, hCh0, hNmode0, hND0, hKA0, hKN0, hCq0,
    β₁, hhot⟩ := centralspacev4_hot_family hF hν1 hν2 hN₀ hr0 hr (K_strip := 100) (by norm_num)
    hHuse hq
  obtain ⟨β₂, hcore⟩ := core_facts hF
  set N_col : ℝ := max KN 1
  set B_cb : ℝ := KA + 1
  set C_nat : ℝ := 24 * (4 * (N_mode + 1) * 10 ^ 12 + B_cb) + 1
  set C_tv0 : ℝ := 2 * (4 * (N_mode + 1) + B_cb * 10 ^ 12) + 1
  set C_tv2 : ℝ := C_tv0 + N_mode * (K_h + 100) + 2 * C_h
  set C_tvR : ℝ := C_tv0 + N_mode * (K_h + 100) + R_end * C_h
  set C_lam_c : ℝ := 2 / (1 - ν) + 12 * max N₀ 0
  set C_vJ : ℝ := 2 ^ J * (C_lam_c + 1) * (2 * N_col + 2 * N_D) +
    3 ^ (J + 1) * 360 * (K_h + 100) * N_mode + 3 ^ (J + 2) * 240 * C_h
  have hNcol0 : 0 ≤ N_col := by positivity
  have hBcb0 : 0 ≤ B_cb := by positivity
  have hCnat0 : 0 ≤ C_nat := by positivity
  have hCtv0 : 0 ≤ C_tv0 := by positivity
  have hCtv20 : 0 ≤ C_tv2 := by positivity
  have hCtvR0 : 0 ≤ C_tvR := by positivity
  have hClamc0 : 0 ≤ C_lam_c := by positivity
  have hCvJ0 : 0 ≤ C_vJ := by positivity
  set C₁_thr : ℝ := max (8 * 10 ^ 5 * Cq * (2 * N_col + 2 * N_D)) (4 * Cq)
  set C₂_thr : ℝ := 5 * (C_lam_c + 10 ^ 5)
  set C₃_thr : ℝ := 16 * 10 ^ 17
  obtain ⟨A₀, hA₀⟩ := variation_scale_thresholds hν1 hν2 (C₁ := C₁_thr) (C₂ := C₂_thr) (C₃ := C₃_thr)
    (by positivity) (by positivity) (by positivity)
  set A_need : ℝ := max (max A₀ (2 * (J + 1))) 800
  refine ⟨K_h, C_h, C_tv2, C_tvR, C_vJ, C_nat, KA, KN, Cq, hKh_100, hCh0, hCtv20, hCtvR0, hCvJ0,
    hCnat0, hKA0, hKN0, hCq0, max (max β₁ β₂) (exp A_need), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ₁, hβ₂⟩, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (exp_pos _) hβe
  obtain ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψA, hPE, hPμ, hPF, hPEc, hPFc, ha800, hPs0, hDir,
    HR, hlamS_neg, hlamS_le1, hlamS_asymp, hφS_eig, hφS_norm, hφS_star, _, hlamA_μ, hlamA_lt,
    hra_Ps, hlamA_le1, hφA_eig, hφA0, _, hφA_hi, hφA_star, hψA1, hψAP, _, hφS_modes, hφA_modes,
    hφS_f1, hφS_f2, hφA_f1, hφA_f2, hxh1, hxh2, hS_pt, hA_pt, _, hS_mu', _, _, _, hA_mu', _, _⟩ :=
    hhot β hβ₁
  obtain ⟨-, hla, -, -, -, -, hμpos, hμle, -⟩ := hcore β hβ₂ ν hνI
  have ha_need : A_need ≤ (mZero K K' β ν).2.2.2.1 :=
    ((Real.le_log_iff_exp_le hβ0).mpr hβe).trans hla
  have hA0_a : A₀ ≤ (mZero K K' β ν).2.2.2.1 :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ha_need)
  have haJ : 2 * (J + 1) ≤ (mZero K K' β ν).2.2.2.1 :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ha_need)
  obtain ⟨hP_xc_diff, hP_C1, hP_C2, hP_C3, _⟩ :=
    hA₀ (mZero K K' β ν).2.2.2.1 hA0_a Ps hDir.hPa.1 hDir.hPa.2
  have hPl : 160801 ≤ Ps := P_large hDir.ha hDir.hPa.1
  have hP1 : 1 ≤ Ps := by linarith only [hPl]
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 + 1 := by linarith only [ha800]
  have hlogP0 : 0 ≤ log Ps := Real.log_nonneg hP1
  have hlogPa : log Ps ≤ (mZero K K' β ν).2.2.2.1 := by
    have := Real.log_le_log hPs0 hDir.hPa.2; rwa [Real.log_exp] at this
  have hμ0 : 0 < Pr.μ := by rw [hPμ]; exact hμpos
  have hμ1 : Pr.μ ≤ 1 := by
    have h1 : Pr.μ ≤ 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * Ps ^ (-(1 / ν)) := hDir.hμ.2
    have hL1 : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith only [hν2]
    have hP1v : Ps ^ (-(1 / ν)) ≤ Ps ^ (-(1 : ℝ)) := rpow_le_rpow_of_exponent_le hP1 (by linarith only [hL1])
    rw [rpow_neg_one] at hP1v
    have ha6 : (mZero K K' β ν).2.2.2.1 ^ 6 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 :=
      (pow_le_pow_left₀ ha.le (by linarith only [ha]) 6).trans (pow_le_pow_right₀ ha1 (by norm_num))
    have h105 : 10 ^ 5 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 / Ps ≤ 1 / 24 := by
      have : (10 ^ 5 : ℝ) ≤ C₂_thr := by simp only [C₂_thr]; linarith only [hClamc0]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) hPs0.le).trans hP_C2
    calc Pr.μ ≤ 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * Ps⁻¹ :=
          h1.trans (mul_le_mul_of_nonneg_left hP1v (by positivity))
      _ ≤ 10 ^ 5 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 / Ps := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha6 (by norm_num))
            (inv_nonneg.mpr hPs0.le)
      _ ≤ 1 := by linarith only [h105]
  -- Eigenvalue `O(a^4 / Ps)` bounds for BOTH `lamS` and `lamA`
  have hlamS_P : |lamS| ≤ C_lam_c * ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 / Ps := by
    have h1 : |lamS * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4)| ≤ 3 / 2 := by
      have ht := norm_sub_norm_le (lamS * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4)) (-1 : ℝ)
      simp only [sub_neg_eq_add, Real.norm_eq_abs, abs_neg, abs_one] at ht
      linarith only [ht, hlamS_asymp]
    rw [abs_mul, abs_of_pos (by positivity : 0 < (1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4)] at h1
    have ha4 : (mZero K K' β ν).2.2.2.1 ^ 4 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 :=
      pow_le_pow_left₀ ha.le (by linarith only [ha]) 4
    have h2 : |lamS| ≤ (3 / 2) / (1 - ν) * (mZero K K' β ν).2.2.2.1 ^ 4 / Ps := by
      rw [le_div_iff₀ hPs0]
      have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (mZero K K' β ν).2.2.2.1 ^ 4 / (1 - ν) by positivity)
      have he : |lamS| * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) *
          ((mZero K K' β ν).2.2.2.1 ^ 4 / (1 - ν)) = |lamS| * Ps := by
        field_simp [h1mν.ne', ha.ne']
      rw [he] at h3
      exact h3.trans_eq (by ring)
    have h3 : (3 / 2) / (1 - ν) ≤ C_lam_c := by
      simp only [C_lam_c]
      have h4 : (3 / 2) / (1 - ν) ≤ 2 / (1 - ν) := div_le_div_of_nonneg_right (by norm_num) h1mν.le
      have h5 : 0 ≤ 12 * max N₀ 0 := by positivity
      linarith only [h4, h5]
    exact h2.trans (div_le_div_of_nonneg_right (mul_le_mul h3 ha4 (by positivity) hClamc0) hPs0.le)
  have hlamA_P : |lamA| ≤ C_lam_c * ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 / Ps := by
    have h1 : |lamA| ≤ 12 * N₀ * (mZero K K' β ν).2.2.2.1 ^ 2 / Ps := hlamA_lt.le.trans hra_Ps
    have hN0_le : 12 * N₀ ≤ C_lam_c := by
      simp only [C_lam_c]
      have h2 : N₀ ≤ max N₀ 0 := le_max_left _ _
      have h3 : 0 ≤ 2 / (1 - ν) := by positivity
      linarith only [h2, h3]
    have ha2 : (mZero K K' β ν).2.2.2.1 ^ 2 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 :=
      (pow_le_pow_left₀ ha.le (by linarith only [ha]) 2).trans (pow_le_pow_right₀ ha1 (by norm_num))
    exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul hN0_le ha2 (sq_nonneg _) hClamc0) hPs0.le)
  -- Verify `cold_fuel_variation_at` thresholds
  have hP_W_err : 8 * 14400 * Cq * ((2 * N_col + 2 * N_D) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 17) *
      Ps ^ (-(95 : ℝ)) ≤ 1 := by
    have hp17 : ((mZero K K' β ν).2.2.2.1 + 1) ^ 17 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 :=
      pow_le_pow_right₀ ha1 (by norm_num)
    have hc : 8 * 14400 * Cq * (2 * N_col + 2 * N_D) ≤ C₁_thr := by
      have : 8 * 14400 * Cq * (2 * N_col + 2 * N_D) ≤ 8 * 10 ^ 5 * Cq * (2 * N_col + 2 * N_D) := by
        have : 0 ≤ Cq * (2 * N_col + 2 * N_D) := by positivity
        linarith only [this]
      exact this.trans (le_max_left _ _)
    calc 8 * 14400 * Cq * ((2 * N_col + 2 * N_D) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 17) * Ps ^ (-(95 : ℝ))
        = (8 * 14400 * Cq * (2 * N_col + 2 * N_D)) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 17 * Ps ^ (-(95 : ℝ)) := by ring
      _ ≤ C₁_thr * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-(95 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hc hp17 (by positivity) (by positivity))
            (rpow_nonneg hPs0.le _)
      _ ≤ 1 := hP_C1
  have hP_W_nat : 8 * 10 ^ 5 * Cq * ((2 * N_col + 2 * N_D) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 17) *
      Ps ^ (-(95 : ℝ)) ≤ 1 := by
    have hp17 : ((mZero K K' β ν).2.2.2.1 + 1) ^ 17 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 :=
      pow_le_pow_right₀ ha1 (by norm_num)
    calc 8 * 10 ^ 5 * Cq * ((2 * N_col + 2 * N_D) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 17) * Ps ^ (-(95 : ℝ))
        = (8 * 10 ^ 5 * Cq * (2 * N_col + 2 * N_D)) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 17 * Ps ^ (-(95 : ℝ)) := by ring
      _ ≤ C₁_thr * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-(95 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) hp17 (by positivity) (by positivity))
            (rpow_nonneg hPs0.le _)
      _ ≤ 1 := hP_C1
  have hP_Ec : 4 * Cq * Ps ^ (-(96 : ℝ)) ≤ 1 := by
    have hP96 : Ps ^ (-(96 : ℝ)) ≤ Ps ^ (-(95 : ℝ)) := rpow_le_rpow_of_exponent_le hP1 (by norm_num)
    have hp22 : (1 : ℝ) ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 := one_le_pow₀ ha1
    calc 4 * Cq * Ps ^ (-(96 : ℝ)) ≤ C₁_thr * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-(95 : ℝ)) :=
          mul_le_mul ((le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) hp22))
            hP96 (rpow_nonneg hPs0.le _) (by positivity)
      _ ≤ 1 := hP_C1
  have hP_b_small_aux : ∀ {lam : ℝ}, |lam| ≤ C_lam_c * ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 / Ps →
      (|lam| + Pr.μ) / (2 * (mZero K K' β ν).2.2.2.1) * (4 * (mZero K K' β ν).2.2.2.1 + 3) ≤ 1 / 24 := by
    intro lam hlamP
    have hμP : Pr.μ ≤ 10 ^ 5 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 / Ps := by
      have h1 := hDir.hμ.2
      have hL1 : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith only [hν2]
      have hP1v : Ps ^ (-(1 / ν)) ≤ Ps⁻¹ := by
        rw [← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le hP1 (by linarith only [hL1])
      have ha6 : (mZero K K' β ν).2.2.2.1 ^ 6 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 :=
        pow_le_pow_left₀ ha.le (by linarith only [ha]) 6
      calc Pr.μ ≤ 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * Ps⁻¹ :=
            h1.trans (mul_le_mul_of_nonneg_left hP1v (by positivity))
        _ ≤ 10 ^ 5 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 / Ps := by
            rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha6 (by norm_num))
              (inv_nonneg.mpr hPs0.le)
    have h4a : (4 * (mZero K K' β ν).2.2.2.1 + 3) / (2 * (mZero K K' β ν).2.2.2.1) ≤ 5 := by
      rw [div_le_iff₀ (by positivity)]; linarith only [ha800]
    have hp4 : ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 :=
      pow_le_pow_right₀ ha1 (by norm_num)
    have hp6 : ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 :=
      pow_le_pow_right₀ ha1 (by norm_num)
    have hsum : |lam| + Pr.μ ≤ (C_lam_c + 10 ^ 5) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 / Ps := by
      have h1 := hlamP.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp4 hClamc0) hPs0.le)
      have h2 := hμP.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp6 (by norm_num)) hPs0.le)
      exact (add_le_add h1 h2).trans_eq (by ring)
    calc (|lam| + Pr.μ) / (2 * (mZero K K' β ν).2.2.2.1) * (4 * (mZero K K' β ν).2.2.2.1 + 3)
        = (|lam| + Pr.μ) * ((4 * (mZero K K' β ν).2.2.2.1 + 3) / (2 * (mZero K K' β ν).2.2.2.1)) := by ring
      _ ≤ ((C_lam_c + 10 ^ 5) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 / Ps) * 5 :=
          mul_le_mul hsum h4a (by positivity) (by positivity)
      _ = C₂_thr * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 / Ps := by simp only [C₂_thr]; ring
      _ ≤ 1 / 24 := hP_C2
  -- Mode hypotheses for `φS` (Case S) and `φA` (Case A)
  have hmode_S : 4 ≤ |(lamS - Pr.μ) / (2 * (mZero K K' β ν).2.2.2.1)| *
      kumG ((mZero K K' β ν).2.2.2.1 * stripX Ps (-(100 * log Ps)) ^ 2 / (2 * ν)) := by
    have hxc0 : 0 ≤ stripX Ps (-(100 * log Ps)) := (xi_minus_facts hDir).1
    have hxc1 : stripX Ps (-(100 * log Ps)) ≤ 1 := (xi_minus_le_one hDir).1
    have hdiff_sc : (mZero K K' β ν).2.2.2.1 / (2 * ν) -
        (mZero K K' β ν).2.2.2.1 * stripX Ps (-(100 * log Ps)) ^ 2 / (2 * ν) ≤ 1 := by
      have hc0 : -5 / 4 ≤ innerC0 ∧ innerC0 ≤ 1 := innerC0_bounds
      have h1mx : 1 - stripX Ps (-(100 * log Ps)) ≤ (100 * log Ps + 2) / Ps := by
        have hxeq : 1 - stripX Ps (-(100 * log Ps)) = (100 * log Ps + innerC0) / Ps := by
          unfold stripX; ring
        rw [hxeq]; exact div_le_div_of_nonneg_right (by linarith only [hc0.2]) hPs0.le
      have h1mx2 : 1 - stripX Ps (-(100 * log Ps)) ^ 2 ≤ (200 * log Ps + 4) / Ps := by
        have : 1 - stripX Ps (-(100 * log Ps)) ^ 2 = (1 + stripX Ps (-(100 * log Ps))) *
            (1 - stripX Ps (-(100 * log Ps))) := by ring
        rw [this]
        calc (1 + stripX Ps (-(100 * log Ps))) * (1 - stripX Ps (-(100 * log Ps)))
            ≤ 2 * ((100 * log Ps + 2) / Ps) :=
              mul_le_mul (by linarith only [hxc1]) h1mx (by linarith only [hxc1]) (by norm_num)
          _ = (200 * log Ps + 4) / Ps := by ring
      have heq : (mZero K K' β ν).2.2.2.1 / (2 * ν) -
          (mZero K K' β ν).2.2.2.1 * stripX Ps (-(100 * log Ps)) ^ 2 / (2 * ν) =
          (mZero K K' β ν).2.2.2.1 * (1 - stripX Ps (-(100 * log Ps)) ^ 2) / (2 * ν) := by ring
      rw [heq, div_le_one (by positivity)]
      calc (mZero K K' β ν).2.2.2.1 * (1 - stripX Ps (-(100 * log Ps)) ^ 2)
          ≤ (mZero K K' β ν).2.2.2.1 * ((200 * log Ps + 4) / Ps) :=
            mul_le_mul_of_nonneg_left h1mx2 ha.le
        _ = (mZero K K' β ν).2.2.2.1 * (200 * log Ps + 4) / Ps := by ring
        _ ≤ ν := by rw [div_le_iff₀ hPs0]; exact hP_xc_diff
        _ ≤ 2 * ν := by linarith only [hν0]
    obtain ⟨hμG_lo, _⟩ := kumG_sc_bounds ha800 hν1 hν2 hP1 hxc0 hxc1 hDir.hm1.1 hDir.hm1.2
      hDir.hμ.1 hDir.hμ.2 hdiff_sc
    have hlamS_lo : (mZero K K' β ν).2.2.2.1 ^ 4 / (2 * Ps) ≤ |lamS| := by
      have h1 := (abs_le.mp hlamS_asymp).2
      have h2 : (1 / 2 : ℝ) ≤ -lamS * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) := by linarith only [h1]
      rw [abs_of_neg hlamS_neg]
      have h3 : (1 - ν) ≤ 1 := by linarith only [hν0]
      have h4 : -lamS * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) ≤
          (-lamS) * (Ps / (mZero K K' β ν).2.2.2.1 ^ 4) := by
        have : (1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4 ≤ Ps / (mZero K K' β ν).2.2.2.1 ^ 4 :=
          div_le_div_of_nonneg_right (by nlinarith only [h3, hPs0]) (by positivity)
        exact mul_le_mul_of_nonneg_left this (by linarith only [hlamS_neg])
      have h5 : 1 / 2 ≤ (-lamS) * (Ps / (mZero K K' β ν).2.2.2.1 ^ 4) := h2.trans h4
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 2 * (mZero K K' β ν).2.2.2.1 ^ 4)
      have he : (-lamS) * (Ps / (mZero K K' β ν).2.2.2.1 ^ 4) * (2 * (mZero K K' β ν).2.2.2.1 ^ 4) =
          (-lamS) * (2 * Ps) := by field_simp [ha.ne']
      rw [he] at this; linarith only [this]
    have hb_lo : (mZero K K' β ν).2.2.2.1 ^ 3 / (4 * Ps) ≤
        |(lamS - Pr.μ) / (2 * (mZero K K' β ν).2.2.2.1)| := by
      rw [abs_div, abs_of_pos (by linarith only [ha] : 0 < 2 * (mZero K K' β ν).2.2.2.1),
        abs_of_neg (by linarith only [hlamS_neg, hμ0])]
      have h1 : |lamS| ≤ -(lamS - Pr.μ) := by rw [abs_of_neg hlamS_neg]; linarith only [hμ0]
      calc (mZero K K' β ν).2.2.2.1 ^ 3 / (4 * Ps)
          = ((mZero K K' β ν).2.2.2.1 ^ 4 / (2 * Ps)) / (2 * (mZero K K' β ν).2.2.2.1) := by
            field_simp [ha.ne', hPs0.ne']; ring
        _ ≤ -(lamS - Pr.μ) / (2 * (mZero K K' β ν).2.2.2.1) :=
            div_le_div_of_nonneg_right (hlamS_lo.trans h1) (by positivity)
    have hG_lo : Ps ^ (1 / ν) / (10 ^ 17 * (mZero K K' β ν).2.2.2.1 ^ 11) ≤
        kumG ((mZero K K' β ν).2.2.2.1 * stripX Ps (-(100 * log Ps)) ^ 2 / (2 * ν)) := by
      have h1 : 1 / (10 ^ 12 * (mZero K K' β ν).2.2.2.1 ^ 5) / Pr.μ ≤
          kumG ((mZero K K' β ν).2.2.2.1 * stripX Ps (-(100 * log Ps)) ^ 2 / (2 * ν)) := by
        rw [div_le_iff₀ hμ0, mul_comm (kumG _)]; exact hμG_lo
      have h2 : Ps ^ (1 / ν) / (10 ^ 17 * (mZero K K' β ν).2.2.2.1 ^ 11) ≤
          1 / (10 ^ 12 * (mZero K K' β ν).2.2.2.1 ^ 5) / Pr.μ := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hPinv : Ps ^ (1 / ν) * Ps ^ (-(1 / ν)) = 1 := by
          rw [rpow_neg hPs0.le, mul_inv_cancel₀ (rpow_pos_of_pos hPs0 _).ne']
        calc Ps ^ (1 / ν) * (10 ^ 12 * (mZero K K' β ν).2.2.2.1 ^ 5 * Pr.μ)
            ≤ Ps ^ (1 / ν) * (10 ^ 12 * (mZero K K' β ν).2.2.2.1 ^ 5 *
                (10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * Ps ^ (-(1 / ν)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDir.hμ.2 (by positivity))
                (rpow_nonneg hPs0.le _)
          _ = 1 * (10 ^ 17 * (mZero K K' β ν).2.2.2.1 ^ 11) * (Ps ^ (1 / ν) * Ps ^ (-(1 / ν))) := by ring
          _ = 1 * (10 ^ 17 * (mZero K K' β ν).2.2.2.1 ^ 11) := by rw [hPinv, mul_one]
      exact h2.trans h1
    have hPsub : Ps ^ (1 / ν) / Ps = Ps ^ (1 / ν - 1) := by
      rw [rpow_sub hPs0, rpow_one]
    have ha8 : (mZero K K' β ν).2.2.2.1 ^ 8 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 15 :=
      (pow_le_pow_left₀ ha.le (by linarith only [ha]) 8).trans (pow_le_pow_right₀ ha1 (by norm_num))
    calc (4 : ℝ) ≤ Ps ^ (1 / ν - 1) / (4 * 10 ^ 17 * (mZero K K' β ν).2.2.2.1 ^ 8) := by
          rw [le_div_iff₀ (by positivity)]
          calc 4 * (4 * 10 ^ 17 * (mZero K K' β ν).2.2.2.1 ^ 8)
              = C₃_thr * (mZero K K' β ν).2.2.2.1 ^ 8 := by simp only [C₃_thr]; ring
            _ ≤ C₃_thr * ((mZero K K' β ν).2.2.2.1 + 1) ^ 15 :=
                mul_le_mul_of_nonneg_left ha8 (by positivity)
            _ ≤ Ps ^ (1 / ν - 1) := hP_C3
      _ = ((mZero K K' β ν).2.2.2.1 ^ 3 / (4 * Ps)) *
            (Ps ^ (1 / ν) / (10 ^ 17 * (mZero K K' β ν).2.2.2.1 ^ 11)) := by
          rw [← hPsub]; field_simp [ha.ne', hPs0.ne']
      _ ≤ |(lamS - Pr.μ) / (2 * (mZero K K' β ν).2.2.2.1)| *
            kumG ((mZero K K' β ν).2.2.2.1 * stripX Ps (-(100 * log Ps)) ^ 2 / (2 * ν)) :=
          mul_le_mul hb_lo hG_lo (by positivity) (abs_nonneg _)
  have hmode_A : |(ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0).re *
      ((lamA - Pr.μ) / (2 * (mZero K K' β ν).2.2.2.1))| ≤
      B_cb * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Pr.μ := by
    rw [hφA0, Complex.one_re, one_mul, abs_div,
      abs_of_pos (by linarith only [ha] : 0 < 2 * (mZero K K' β ν).2.2.2.1)]
    have h2a : 1 ≤ 2 * (mZero K K' β ν).2.2.2.1 := by linarith only [ha800]
    have hp21 : ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 :=
      pow_le_pow_right₀ ha1 (by norm_num)
    have hp0 : (1 : ℝ) ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 := one_le_pow₀ ha1
    calc |lamA - Pr.μ| / (2 * (mZero K K' β ν).2.2.2.1) ≤ |lamA - Pr.μ| := div_le_self (abs_nonneg _) h2a
      _ ≤ |lamA| + |Pr.μ| := abs_sub _ _
      _ = |lamA| + Pr.μ := by rw [abs_of_pos hμ0]
      _ ≤ KA * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Pr.μ + ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Pr.μ :=
          add_le_add (hlamA_μ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp21 hKA0) hμ0.le))
            (le_mul_of_one_le_left hμ0.le hp0)
      _ = B_cb * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Pr.μ := by simp only [B_cb]; ring
  -- Helper bounds for norms & strip evaluations at `η = -100 log Ps`
  have hφS_nle : ‖(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
      N_col * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 := by
    rw [hφS_norm]
    have h1 : (1 : ℝ) ≤ N_col := le_max_right KN 1
    have h2 : (1 : ℝ) ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 := one_le_pow₀ ha1
    nlinarith only [h1, h2]
  have hφA_nle : ‖(φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
      N_col * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 :=
    hφA_hi.trans (mul_le_mul_of_nonneg_right (le_max_left KN 1) (sq_nonneg _))
  have hηc_mem : |-(100 * log Ps)| ≤ K_h * log Ps := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hKh_100 hlogP0
  have hφS_xc : ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (stripX Ps (-(100 * log Ps)))‖ ≤
      N_mode * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 := by
    have h := hφS_modes (-(100 * log Ps)) hηc_mem
    change ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 (-(100 * log Ps)))‖ ≤ _
    linarith only [h, norm_nonneg (ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 (-(100 * log Ps)))),
      norm_nonneg (ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 (-(100 * log Ps))) / (Ps : ℂ)),
      norm_nonneg (ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 (-(100 * log Ps))) / (Ps : ℂ))]
  have hφA_xc : ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (stripX Ps (-(100 * log Ps)))‖ ≤
      N_mode * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 := by
    have h := hφA_modes (-(100 * log Ps)) hηc_mem
    change ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 (-(100 * log Ps)))‖ ≤ _
    linarith only [h, norm_nonneg (ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 (-(100 * log Ps)))),
      norm_nonneg (ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 (-(100 * log Ps))) / (Ps : ℂ)),
      norm_nonneg (ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 (-(100 * log Ps))) / (Ps : ℂ))]
  -- Apply `cold_fuel_variation_at` to `φS` and `φA`
  obtain ⟨hS_nat, hS_coldtv⟩ := cold_fuel_variation_at ha ha800 hν1 hν2 hDir rfl hPEc hPFc
    hμ0 hμ1 hlamS_le1 hCq0.le hNcol0 hND0 hNmode0 hBcb0 hP_xc_diff (hP_b_small_aux hlamS_P)
    hP_W_err hP_W_nat φS hφS_eig hφS_star hφS_nle hφS_f1 hφS_f2 hφS_xc (Or.inr hmode_S)
  obtain ⟨hA_nat, hA_coldtv⟩ := cold_fuel_variation_at ha ha800 hν1 hν2 hDir rfl hPEc hPFc
    hμ0 hμ1 hlamA_le1 hCq0.le hNcol0 hND0 hNmode0 hBcb0 hP_xc_diff (hP_b_small_aux hlamA_P)
    hP_W_err hP_W_nat φA hφA_eig hφA_star hφA_nle hφA_f1 hφA_f2 hφA_xc (Or.inl hmode_A)
  -- Assemble `centralspacev4:fuelTV` on `[0, 2]` and `[0, R_end]`
  have hP_Huse_le1 : Ps ^ (-H_use) ≤ 1 := by
    have := rpow_le_rpow_of_exponent_le hP1 (by linarith only [hHuse] : -H_use ≤ 0)
    rwa [rpow_zero] at this
  have hP_Huse_Hexp : Ps ^ (-H_use) ≤ Ps ^ (-Hexp) :=
    rpow_le_rpow_of_exponent_le hP1 (by linarith only [le_max_left Hexp 2])
  have hP_Huse_2 : Ps ^ (-H_use) ≤ Ps ^ (-(2 : ℝ)) :=
    rpow_le_rpow_of_exponent_le hP1 (by linarith only [le_max_right Hexp 2])
  have hfuel_tv_aux : ∀ (φ : (ouDomain ha).prod (ouDomain ha))
      (hmodes : ∀ η : ℝ, |η| ≤ K_h * log Ps →
        ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 η)‖ +
        ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 η)‖ +
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤
          N_mode * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22)
      (hpt : ∀ x ≥ xof Ps innerC0 (K_h * log Ps),
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ ≤
          C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-H_use) * (1 + x) ^ (-(1 / 2 : ℝ)))
      (hcold : (∫ x in (0 : ℝ)..stripX Ps (-(100 * log Ps)),
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖) ≤
        C_tv0 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28)
      {R_e : ℝ} (hRe0 : 0 ≤ R_e),
      (∫ x in (0 : ℝ)..R_e,
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖) ≤
        (C_tv0 + N_mode * (K_h + 100) + R_e * C_h) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28 := by
    intro φ hmodes hpt hcold R_e hRe0
    set φ1 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1, (Submodule.mem_prod.mp φ.2).1⟩
    have h1 := fuel_tv_on_Icc_at
      (N_tv := C_tv0 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28)
      (N_mode := N_mode * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22)
      (N_h := C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22)
      (u1 := φ1) ha hP1 hlogPa hKh_100 (by positivity) (by positivity)
      (by positivity) hRe0 (xi_minus_facts hDir).1 (xi_minus_le_one hDir).1 hxh1 hcold
      (fun η hη => by
        have hm := hmodes η hη
        change ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤ _
        linarith only [hm, norm_nonneg (ouRep ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 η)),
          norm_nonneg (ouRep ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 η)),
          norm_nonneg (ouRepD ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 η) / (Ps : ℂ))])
      (fun x hx => (hpt x hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) hP_Huse_le1)
        (rpow_nonneg (by linarith only [hxh1, hx]) _)))
    have hp23 : ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * (mZero K K' β ν).2.2.2.1 ≤
        ((mZero K K' β ν).2.2.2.1 + 1) ^ 28 := by
      have : ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * (mZero K K' β ν).2.2.2.1 ≤
          ((mZero K K' β ν).2.2.2.1 + 1) ^ 23 := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
      exact this.trans (pow_le_pow_right₀ ha1 (by norm_num))
    have hp22 : ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 28 :=
      pow_le_pow_right₀ ha1 (by norm_num)
    refine h1.trans ?_
    have h2 : N_mode * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * (K_h + 100) * (mZero K K' β ν).2.2.2.1 ≤
        N_mode * (K_h + 100) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28 := by
      calc N_mode * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * (K_h + 100) * (mZero K K' β ν).2.2.2.1
          = N_mode * (K_h + 100) * (((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * (mZero K K' β ν).2.2.2.1) := by
            generalize ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 = T; ring
        _ ≤ N_mode * (K_h + 100) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28 :=
            mul_le_mul_of_nonneg_left hp23 (by positivity)
    have h3 : C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * R_e ≤
        R_e * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28 := by
      calc C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * R_e
          = R_e * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 := by
            generalize ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 = T; ring
        _ ≤ R_e * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28 :=
            mul_le_mul_of_nonneg_left hp22 (by positivity)
    exact (add_le_add (add_le_add le_rfl h2) h3).trans_eq
      (by generalize ((mZero K K' β ν).2.2.2.1 + 1) ^ 28 = T; ring)
  -- Assemble `centralspacev4:tempTV` via `temp_tv_at` for BOTH `φS` and `φA`
  have hP_xc_a : (mZero K K' β ν).2.2.2.1 * (200 * log Ps + 4) ≤ Ps :=
    hP_xc_diff.trans (by nlinarith only [hν2, hPs0])
  have htemp_aux : ∀ (φ : (ouDomain ha).prod (ouDomain ha)) (lam : ℝ),
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)) φ = (lam : ℂ) •
        (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →
      star (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φ →
      ‖(φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
        N_col * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 →
      formNormSq ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 ≤
        (N_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 17) ^ 2 →
      formNormSq ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 ≤
        (N_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 17) ^ 2 →
      |lam| ≤ C_lam_c * ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 / Ps → |lam| ≤ 1 →
      (∀ η : ℝ, |η| ≤ K_h * log Ps →
        ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 η)‖ +
        ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 η)‖ +
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤
          N_mode * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22) →
      (∀ x ≥ xof Ps innerC0 (K_h * log Ps),
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖ ≤
          C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * (|lam| + Ps ^ (-H_use)) *
            (1 + x) ^ (-(1 / 2 : ℝ))) →
      IntegrableOn (fun x => (1 + x) ^ J * gw (mZero K K' β ν).2.2.2.1 x * |x| *
          ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖) (Ioi 0) ∧
        ∫ x in Ioi (0 : ℝ), (1 + x) ^ J * gw (mZero K K' β ν).2.2.2.1 x * |x| *
          ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖ ≤
          C_vJ * ((mZero K K' β ν).2.2.2.1 + 1) ^ 29 / Ps := by
    intro φ lam heig hst hnl hf1 hf2 hlamP hlam1 hmodes hptv
    have h1 := temp_tv_at (C_lam := C_lam_c * ((mZero K K' β ν).2.2.2.1 + 1) ^ 4) (J := J)
      ha ha800 hν1 hν2 hDir rfl hPEc hPFc hCq0.le hNcol0 hND0 hNmode0 hCh0 (by positivity) hJ
      hKh_100 haJ hlamP hlam1 hP_xc_a hP_Ec hxh1 hxh2 φ heig hst hnl hf1 hf2
      (fun η hη => by
        have hm := hmodes η hη
        linarith only [hm, norm_nonneg (ouRep ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 η)),
          norm_nonneg (ouRep ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 η)),
          norm_nonneg (ouRepD ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 η) / (Ps : ℂ))])
      (fun x hx => (hptv x hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hP_Huse_2) (by positivity))
        (rpow_nonneg (by linarith only [hxh1, hx]) _)))
    refine ⟨h1.1, h1.2.trans (div_le_div_of_nonneg_right ?_ hPs0.le)⟩
    have hp4 : (1 : ℝ) ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 := one_le_pow₀ ha1
    have hcoeff : 2 ^ J * (C_lam_c * ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 + 1) * (2 * N_col + 2 * N_D) +
        3 ^ (J + 1) * 360 * (K_h + 100) * N_mode + 3 ^ (J + 2) * 240 * C_h ≤
        C_vJ * ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 := by
      have ha4_1 : C_lam_c * ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 + 1 ≤
          (C_lam_c + 1) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 := by linarith only [hp4]
      have hterm1 : 2 ^ J * (C_lam_c * ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 + 1) * (2 * N_col + 2 * N_D) ≤
          2 ^ J * (C_lam_c + 1) * (2 * N_col + 2 * N_D) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ha4_1 (by positivity : 0 ≤ (2 : ℝ) ^ J))
          (by positivity : 0 ≤ 2 * N_col + 2 * N_D)
        exact this.trans_eq (by generalize ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 = T; ring)
      have hterm2 : 3 ^ (J + 1) * 360 * (K_h + 100) * N_mode + 3 ^ (J + 2) * 240 * C_h ≤
          (3 ^ (J + 1) * 360 * (K_h + 100) * N_mode + 3 ^ (J + 2) * 240 * C_h) *
            ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 :=
        le_mul_of_one_le_right (by positivity) hp4
      have heq : 2 ^ J * (C_lam_c + 1) * (2 * N_col + 2 * N_D) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 +
          (3 ^ (J + 1) * 360 * (K_h + 100) * N_mode + 3 ^ (J + 2) * 240 * C_h) *
            ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 = C_vJ * ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 := by
        simp only [C_vJ]; generalize ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 = T; ring
      linarith only [hterm1, hterm2, heq]
    calc _ ≤ (C_vJ * ((mZero K K' β ν).2.2.2.1 + 1) ^ 4) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 25 :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = C_vJ * ((mZero K K' β ν).2.2.2.1 + 1) ^ 29 := by
          rw [mul_assoc, ← pow_add]
  refine ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψA, hPE, hPμ, hPF, hPEc, hPFc, ha800, hPs0, hDir,
    HR, hlamS_neg, hlamS_le1, hlamS_asymp, hφS_eig, hφS_norm, hφS_star, hlamA_μ, hlamA_lt,
    hφA_eig, hφA0, hφA_star, hψA1, hψAP, hxh1, hxh2,
    hfuel_tv_aux φS hφS_modes (fun x hx => (hS_pt x hx).2.2.1) hS_coldtv (by norm_num),
    hfuel_tv_aux φS hφS_modes (fun x hx => (hS_pt x hx).2.2.1) hS_coldtv hRend.le,
    hfuel_tv_aux φA hφA_modes (fun x hx => (hA_pt x hx).2.2.1) hA_coldtv (by norm_num),
    hfuel_tv_aux φA hφA_modes (fun x hx => (hA_pt x hx).2.2.1) hA_coldtv hRend.le,
    htemp_aux φS lamS hφS_eig hφS_star hφS_nle hφS_f1 hφS_f2 hlamS_P hlamS_le1 hφS_modes
      (fun x hx => (hS_pt x hx).2.2.2.2),
    htemp_aux φA lamA hφA_eig hφA_star hφA_nle hφA_f1 hφA_f2 hlamA_P hlamA_le1 hφA_modes
      (fun x hx => (hA_pt x hx).2.2.2.2),
    hS_nat, hA_nat,
    ⟨hS_mu'.1, hS_mu'.2.trans (mul_le_mul_of_nonneg_left hP_Huse_Hexp (by positivity))⟩,
    ⟨hA_mu'.1, hA_mu'.2.trans (mul_le_mul_of_nonneg_left hP_Huse_Hexp (by positivity))⟩⟩

set_option maxHeartbeats 2400000 in
/-- **Corollary `centralspacev4:dilationnorm` for the constructed family (`paper.txt` lines
11147–11162)**: for BOTH normalized real central columns `φ ∈ {φS, φA}`, the dilation
`D φ = (dilOp ha φ.1, dilOp ha φ.2)` (with `(dilOp ha u : ℝ → ℂ) =ᵐ[ouMeasure a] x ↦ x * u'(x)`)
satisfies `‖D φ‖_{X²} ≤ C_dil * (a + 1)^22` (and identically for `-D φ = (-dilOp ha φ.1, -dilOp ha φ.2)`). -/
theorem centralspacev4_dilationnorm_family (hF : ColdFamily K K') {ν N₀ r : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) :
    ∃ (C_dil : ℝ), 0 ≤ C_dil ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile)
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
        (Ps lamS lamA : ℝ)
        (φS φA : (ouDomain ha).prod (ouDomain ha))
        (ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        Pr.E = profE K K' β ν (mZero K K' β ν) ∧
        Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
          (Pr.Rm (ν := ν) (by linarith)) φS = (lamS : ℂ) •
          (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
        ‖(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ = 1 ∧
        star (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φS ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
          (Pr.Rm (ν := ν) (by linarith)) φA = (lamA : ℂ) •
          (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
        ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0 = 1 ∧
        star (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA ∧
        ‖(dilOp ha ⟨(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1, (Submodule.mem_prod.mp φS.2).1⟩,
          dilOp ha ⟨(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2, (Submodule.mem_prod.mp φS.2).2⟩)‖ ≤
          C_dil * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 ∧
        ‖(dilOp ha ⟨(φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1, (Submodule.mem_prod.mp φA.2).1⟩,
          dilOp ha ⟨(φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2, (Submodule.mem_prod.mp φA.2).2⟩)‖ ≤
          C_dil * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 := by
  obtain ⟨K_h, C_h, _, N_D, _, _, _, _, _, hCh0, _, hND0, _, _, _, β₁, hhot⟩ :=
    centralspacev4_hot_family hF hν1 hν2 hN₀ hr0 hr (K_strip := 0) le_rfl (Hexp := 1) one_pos
      (q := 0) le_rfl
  refine ⟨2 * N_D + 6 * C_h, by positivity, β₁, fun β hβ => ?_⟩
  obtain ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψA, hPE, hPμ, hPF, _, _, ha800, _, hDir, _, _,
    hlamS_le1, _, hφS_eig, hφS_norm, hφS_star, _, _, _, _, hlamA_le1, hφA_eig, hφA0, _, _,
    hφA_star, _, _, _, _, _, hφS_f1, hφS_f2, hφA_f1, hφA_f2, _, hxh2, hS_pt, hA_pt,
    _, _, _, _, _, _, _, _⟩ := hhot β hβ
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith only [ha800]
  have ha1' : 1 ≤ (mZero K K' β ν).2.2.2.1 + 1 := by linarith only [ha800]
  have hP1 : 1 ≤ Ps := by linarith only [P_large hDir.ha hDir.hPa.1]
  have hPm1 : Ps ^ (-(1 : ℝ)) ≤ 1 := by
    have := rpow_le_rpow_of_exponent_le hP1 (by norm_num : -(1 : ℝ) ≤ 0); rwa [rpow_zero] at this
  have hp17 : ((mZero K K' β ν).2.2.2.1 + 1) ^ 17 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 :=
    pow_le_pow_right₀ ha1' (by norm_num)
  have hcol : ∀ (φ : (ouDomain ha).prod (ouDomain ha)) (lam : ℝ),
      |lam| ≤ 1 →
      formNormSq ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 ≤
        (N_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 17) ^ 2 →
      formNormSq ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 ≤
        (N_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 17) ^ 2 →
      (∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ ≤
          C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps ^ (-(1 : ℝ)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖ ≤
          C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * (|lam| + Ps ^ (-(1 : ℝ))) *
            (1 + x) ^ (-(1 / 2 : ℝ))) →
      ‖(dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1, (Submodule.mem_prod.mp φ.2).1⟩,
        dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2, (Submodule.mem_prod.mp φ.2).2⟩)‖ ≤
        (2 * N_D + 6 * C_h) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 := by
    intro φ lam hlam1 hf1 hf2 hpt
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have h1 := dilation_norm_comp_at ha ha1 (by positivity) (by positivity)
        ⟨(φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1, (Submodule.mem_prod.mp φ.2).1⟩
        hf1 (fun x hx => (hpt x (by linarith only [hxh2, hx])).1.trans
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hPm1)
            (rpow_nonneg (by linarith only [hx]) _)))
      refine h1.trans ?_
      have h2 := mul_le_mul_of_nonneg_left hp17 (by linarith only [hND0] : 0 ≤ 2 * N_D)
      have h3 : 0 ≤ 3 * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 := by positivity
      linarith only [h2, h3]
    · have h1 := dilation_norm_comp_at
        (F := N_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 17)
        (D_h := 2 * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22)
        ha ha1 (by positivity) (by positivity)
        ⟨(φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2, (Submodule.mem_prod.mp φ.2).2⟩
        hf2 (fun x hx => (hpt x (by linarith only [hxh2, hx])).2.trans
          (mul_le_mul_of_nonneg_right
            (by
              calc C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * (|lam| + Ps ^ (-(1 : ℝ)))
                  ≤ C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * 2 :=
                    mul_le_mul_of_nonneg_left (by linarith only [hlam1, hPm1]) (by positivity)
                _ = 2 * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 := by ring)
            (rpow_nonneg (by linarith only [hx]) _)))
      refine h1.trans ?_
      have h2 := mul_le_mul_of_nonneg_left hp17 (by linarith only [hND0] : 0 ≤ 2 * N_D)
      calc 2 * (N_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 17) +
            3 * (2 * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22)
          = 2 * N_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 17 +
            6 * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 := by
            generalize ((mZero K K' β ν).2.2.2.1 + 1) ^ 17 = T1
            generalize ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 = T2; ring
        _ ≤ 2 * N_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 +
            6 * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 := add_le_add h2 le_rfl
        _ = (2 * N_D + 6 * C_h) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 := (add_mul _ _ _).symm
  exact ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψA, hPE, hPμ, hPF, hφS_eig, hφS_norm, hφS_star,
    hφA_eig, hφA0, hφA_star,
    hcol φS lamS hlamS_le1 hφS_f1 hφS_f2 (fun x hx => ⟨(hS_pt x hx).2.2.1, (hS_pt x hx).2.2.2.2⟩),
    hcol φA lamA hlamA_le1 hφA_f1 hφA_f2 (fun x hx => ⟨(hA_pt x hx).2.2.1, (hA_pt x hx).2.2.2.2⟩)⟩

set_option maxHeartbeats 3600000 in
/-- **Corollary `centralspacev4:ampdrift` for the constructed family (`paper.txt` lines 11108–11145)**:
for the normalized actual central columns `φS, φA` and the actual amplitude row `ψA` (represented by
its classical real Riesz densities `(wu, wv)` from `AmpAdjFinal.ampadjv4_theorem_family`),
BOTH dilation pairings `ψA (D φS)` and `ψA (D φA)` are absolutely convergent (`IntegrableOn` on
`(0, ∞)`) and satisfy
`‖ψA (D φS)‖ + ‖ψA (D φA)‖ ≤ C_drift * (a + 1)^291 * Pr.μ`
(and the same bound holds for the integrals of the absolute values of the pairing densities). -/
theorem centralspacev4_ampdrift_family (hF : ColdFamily K K') {ν N₀ r : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) :
    ∃ (C_drift : ℝ), 0 ≤ C_drift ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile)
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
        (Ps lamS lamA : ℝ)
        (φS φA : (ouDomain ha).prod (ouDomain ha))
        (ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ)
        (wu wv : ouDomain ha),
        Pr.E = profE K K' β ν (mZero K K' β ν) ∧
        Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
          (Pr.Rm (ν := ν) (by linarith)) φS = (lamS : ℂ) •
          (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
        ‖(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ = 1 ∧
        star (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φS ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
          (Pr.Rm (ν := ν) (by linarith)) φA = (lamA : ℂ) •
          (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
        ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0 = 1 ∧
        star (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA ∧
        ψA (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 1 ∧
        (∀ g, ψA g = inner ℂ (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) g.1 +
          inner ℂ (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) g.2) ∧
        -- Absolute convergence of pairing integrands for BOTH `φS` and `φA`
        IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x *
            ‖ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x‖ *
            ‖(x : ℂ) * ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖) (Ioi 0) ∧
        IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x *
            ‖ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x‖ *
            ‖(x : ℂ) * ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖) (Ioi 0) ∧
        IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x *
            ‖ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x‖ *
            ‖(x : ℂ) * ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖) (Ioi 0) ∧
        IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x *
            ‖ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x‖ *
            ‖(x : ℂ) * ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖) (Ioi 0) ∧
        -- Sharp amplitude-row dilation pairing bound `|ψ_amp(D φ_s)| + |ψ_amp(D φ_amp)| ≤ N(a) μ`
        ‖ψA (dilOp ha ⟨(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1, (Submodule.mem_prod.mp φS.2).1⟩,
            dilOp ha ⟨(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2, (Submodule.mem_prod.mp φS.2).2⟩)‖ +
        ‖ψA (dilOp ha ⟨(φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1, (Submodule.mem_prod.mp φA.2).1⟩,
            dilOp ha ⟨(φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2, (Submodule.mem_prod.mp φA.2).2⟩)‖ ≤
          C_drift * ((mZero K K' β ν).2.2.2.1 + 1) ^ 291 * Pr.μ := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨K_h, C_h, C_tv2, _, C_v1, C_nat, _, _, _, _, hCh0, hCtv20, _, hCv10, hCnat0, _, _, _,
    β₁, hvar⟩ := centralspacev4_variation_family hF hν1 hν2 hN₀ hr0 hr (R_end := 2) two_pos
    (J := 1) zero_le_one (Hexp := 3) (by norm_num) (q := 2) (by norm_num)
  obtain ⟨_, _, Kp, _, _, _, hKp0, _, hamp_eps⟩ := ampadjv4_theorem_family hF hν1 hν2 hN₀
  obtain ⟨β₂, hamp⟩ := hamp_eps (1 / 2) (by norm_num)
  obtain ⟨_, _, _, _, β₃, hnorm_amp⟩ := ampv4_normal_family hF hν1 hν2 hN₀
  obtain ⟨β₄, hcore⟩ := core_facts hF
  obtain ⟨β₅, hZ⟩ := mZero_spec hF
  obtain ⟨β₆, hasm⟩ := asm_facts hF
  obtain ⟨A₀, hA₀⟩ := variation_scale_thresholds hν1 hν2 (C₁ := 0) (C₂ := 0) (C₃ := 0)
    le_rfl le_rfl le_rfl
  set C_one : ℝ := Kp * (C_nat + 6 * 10 ^ 5 * 14400 * C_tv2 + 10 ^ 5 * (27 * C_h)) +
    Kp * (C_tv2 + 2160 * C_tv2 + 27 * C_h + 14400 * C_v1)
  have hCone0 : 0 ≤ C_one := by positivity
  refine ⟨2 * C_one, by positivity,
    max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) (exp (max A₀ 800))), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, hβ₃, hβ₄⟩, ⟨hβ₅, hβ₆⟩, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (exp_pos _) hβe
  obtain ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψA, hPE, hPμ, hPF, _, _, ha800, _, hDir, HR,
    _, _, _, hφS_eig, hφS_norm, hφS_star, _, hlamA_lt, hφA_eig, hφA0, hφA_star, hψA1, hψAP,
    hxh1, hxh2, hS_tv2, _, hA_tv2, _, hS_tvv, hA_tvv, hS_nat, hA_nat, hS_hotu', hA_hotu'⟩ :=
    hvar β hβ₁
  obtain ⟨ha', P', lamA', φ', ψ', wu', wv', _, _, Pd, hD, honly, _, _, _, Hpd, _, _, _, _, _, _, _,
    _, hc_hi, hJu_cold, hwv_cold, hJu_hot, hwv_hot, _, _, _, hc_pos, _⟩ := hamp β hβ₂
  obtain ⟨ha'', P'', _, _, _, _, hP''E, hP''μ, hP''F, _, _, _, _, _, _, _, _, _, _, _, _, hSa'',
    _, _, _, _⟩ := hnorm_amp β hβ₃
  obtain ⟨-, hla, -, -, -, -, hμpos, -, -⟩ := hcore β hβ₄ ν hνI
  obtain ⟨hy, hG⟩ := hZ β hβ₅ ν hνI
  have hAsm := hasm β hβ₆ ν hνI _ hy hG
  have ha_need : max A₀ 800 ≤ (mZero K K' β ν).2.2.2.1 :=
    ((Real.le_log_iff_exp_le hβ0).mpr hβe).trans hla
  have hA0_a : A₀ ≤ (mZero K K' β ν).2.2.2.1 := (le_max_left _ _).trans ha_need
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 + 1 := by linarith only [ha800]
  have hμ0 : 0 < Pr.μ := by rw [hPμ]; exact hμpos
  have hμa4 : 4 * Pr.μ ≤ (mZero K K' β ν).2.2.2.1 := by rw [hPμ]; exact hAsm.hμ.2
  -- Align `P'`, `P''` with `Pr` (all three share identical `E, F, μ`, hence identical `coupledOp`)
  have hop_eq1 : ∀ U : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le P'.Vm P'.Bm (P'.Cm (ν := ν) (by linarith))
        (P'.Rm (ν := ν) (by linarith)) U =
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)) U := fun U =>
    coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hD.hPE.trans hPE.symm)
      (fun x => (hD.hPF x).trans (hPF x).symm) (hD.hPμ.trans hPμ.symm) U
  have hop_eq2 : ∀ U : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le P''.Vm P''.Bm (P''.Cm (ν := ν) (by linarith))
        (P''.Rm (ν := ν) (by linarith)) U =
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)) U := fun U =>
    coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hP''E.trans hPE.symm)
      (fun x => (hP''F x).trans (hPF x).symm) (hP''μ.trans hPμ.symm) U
  have hSa : sphere (0 : ℂ) (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
      kumG ((mZero K K' β ν).2.2.2.1 / 2)) ⊆
      nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith))) := by
    intro z hz
    have hz' := hSa'' hz
    intro U hU
    apply hz' U
    change coupledOp ha hν1 hν2.le P''.Vm P''.Bm (P''.Cm (ν := ν) (by linarith))
        (P''.Rm (ν := ν) (by linarith)) U =
      z • (U : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
    rw [hop_eq2 U]; exact hU
  have hra0 : 0 < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) :=
    lt_of_le_of_lt (abs_nonneg _) hlamA_lt
  obtain ⟨_, _, hψ_eq⟩ := amp_row_align ha hν1 hν2.le HR hra0 hSa hφA_eig hφA0 hlamA_lt hψAP
    (fun w z hne heig hz => honly w z hne (by rw [hop_eq1]; exact heig) hz)
    (by rw [← hop_eq1]; exact hD.hφe) hD.hφ0 hD.hψ1
    (fun U => by rw [← hop_eq1]; exact hD.hψe U)
  have hrep_ψA : ∀ g : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
      ψA g = inner ℂ (wu' : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) g.1 +
        inner ℂ (wv' : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) g.2 := fun g => by
    rw [← hψ_eq]; exact hD.hrep g
  -- Scale hypotheses for `Ps` and `Pd`
  obtain ⟨hPs_xc_a, _, _, _, hPs_mu⟩ :=
    hA₀ (mZero K K' β ν).2.2.2.1 hA0_a Ps hDir.hPa.1 hDir.hPa.2
  obtain ⟨hPd_xc_a', _, _, _, _⟩ :=
    hA₀ (mZero K K' β ν).2.2.2.1 hA0_a Pd Hpd.hPa.1 Hpd.hPa.2
  have hPd_big : 160801 ≤ Pd := P_large Hpd.ha Hpd.hPa.1
  have hPd_log : log Pd ≤ (mZero K K' β ν).2.2.2.1 := by
    have := Real.log_le_log (by linarith only [hPd_big]) Hpd.hPa.2; rwa [Real.log_exp] at this
  have hPd_xc_a : (mZero K K' β ν).2.2.2.1 * (200 * log Pd + 4) ≤ Pd :=
    hPd_xc_a'.trans (by nlinarith only [hν2, hPd_big])
  -- Consolidate `N_J := Kp * (a + 1)^260` (since `a^130 ≤ a^260`) and `3^3 * C_h = 27 * C_h`
  have hp130 : ((mZero K K' β ν).2.2.2.1 + 1) ^ 130 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 :=
    pow_le_pow_right₀ ha1 (by norm_num)
  have hJu_cold' : ∀ x ∈ Icc 0 (stripX Pd (-(100 * log Pd))),
      gw (mZero K K' β ν).2.2.2.1 x * |(ouRep ha (wu' : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re -
        (ouRep ha (wu' : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re *
          (asmF K K' β ν (mZero K K' β ν) x / asmF K K' β ν (mZero K K' β ν) 0) /
          hRat (mZero K K' β ν).2.2.2.1 ν x| ≤
        Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 * Pr.μ := fun x hx => by
    rw [hPμ]
    exact (hJu_cold x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp130 hKp0) hμpos.le)
  have hJu_hot' : ∀ x, stripX Pd (-(100 * log Pd)) ≤ x →
      |(ouRep ha (wu' : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re -
        (ouRep ha (wu' : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re *
          (asmF K K' β ν (mZero K K' β ν) x / asmF K K' β ν (mZero K K' β ν) 0) /
          hRat (mZero K K' β ν).2.2.2.1 ν x| ≤
        Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 * Pr.μ * Pd * (1 + x) := fun x hx => by
    rw [hPμ]; exact hJu_hot x hx
  have hwv_cold' : ∀ x ∈ Icc 0 (stripX Pd (-(100 * log Pd))),
      |(ouRep ha (wv' : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re| ≤
        Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 * Pr.μ * Pd := fun x hx => by
    rw [hPμ]; exact hwv_cold x hx
  have hwv_hot' : ∀ x, stripX Pd (-(100 * log Pd)) ≤ x →
      |(ouRep ha (wv' : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re| ≤
        Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 * Pr.μ * Pd * (1 + x) := fun x hx => by
    rw [hPμ]; exact hwv_hot x hx
  have h3cube : (3 : ℝ) ^ ((2 : ℝ) + 1) = 27 := by
    rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]; norm_num
  have hS_drift := amp_drift_pairing_at (N_c := Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 65)
    (N_J := Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260)
    (N_tv := C_tv2 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28)
    (N_nat := C_nat * ((mZero K K' β ν).2.2.2.1 + 1) ^ 35)
    (N_hot := 27 * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22)
    (N_v := C_v1 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 29)
    ha ha800 hν1 hν2 hDir Hpd.hm1.2 hPd_big hPd_xc_a hPs_xc_a hPs_mu
    hμ0 (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (xi_minus_facts hDir).1 (xi_minus_le_one hDir).1 (xi_minus_facts Hpd).1
    (xi_minus_le_one Hpd).1 hxh1 hxh2 ψA wu' wv' hrep_ψA hD.hwu hD.hwv rfl
    ⟨hc_pos.le, hc_hi⟩ hJu_cold' hJu_hot' hwv_cold' hwv_hot' φS hS_nat hS_tv2
    ⟨hS_hotu'.1, by have h := hS_hotu'.2; rwa [h3cube] at h⟩ hS_tvv
  have hA_drift := amp_drift_pairing_at (N_c := Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 65)
    (N_J := Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260)
    (N_tv := C_tv2 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28)
    (N_nat := C_nat * ((mZero K K' β ν).2.2.2.1 + 1) ^ 35)
    (N_hot := 27 * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22)
    (N_v := C_v1 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 29)
    ha ha800 hν1 hν2 hDir Hpd.hm1.2 hPd_big hPd_xc_a hPs_xc_a hPs_mu
    hμ0 (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (xi_minus_facts hDir).1 (xi_minus_le_one hDir).1 (xi_minus_facts Hpd).1
    (xi_minus_le_one Hpd).1 hxh1 hxh2 ψA wu' wv' hrep_ψA hD.hwu hD.hwv rfl
    ⟨hc_pos.le, hc_hi⟩ hJu_cold' hJu_hot' hwv_cold' hwv_hot' φA hA_nat hA_tv2
    ⟨hA_hotu'.1, by have h := hA_hotu'.2; rwa [h3cube] at h⟩ hA_tvv
  -- Collapse the polynomial factor in `B_tot` to `C_one * (a + 1)^291`
  have hB_le :
      (Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 65 *
        (C_nat * ((mZero K K' β ν).2.2.2.1 + 1) ^ 35 +
          6 * 10 ^ 5 * (120 * (mZero K K' β ν).2.2.2.1 ^ 2) ^ 2 *
            (C_tv2 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28) +
          10 ^ 5 * (27 * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22)) +
      Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 *
        (C_tv2 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28 +
          2160 * (mZero K K' β ν).2.2.2.1 ^ 2 * (C_tv2 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28) +
          27 * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 +
          14400 * (mZero K K' β ν).2.2.2.1 ^ 2 * (C_v1 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 29))) ≤
      C_one * ((mZero K K' β ν).2.2.2.1 + 1) ^ 291 := by
    have ha_le : (mZero K K' β ν).2.2.2.1 ≤ (mZero K K' β ν).2.2.2.1 + 1 :=
      le_add_of_nonneg_right zero_le_one
    have ha2 : (mZero K K' β ν).2.2.2.1 ^ 2 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 :=
      pow_le_pow_left₀ ha.le ha_le 2
    have ha4 : (mZero K K' β ν).2.2.2.1 ^ 4 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 :=
      pow_le_pow_left₀ ha.le ha_le 4
    have hp := fun (k : ℕ) (hk : k ≤ 291) => pow_le_pow_right₀ ha1 hk
    set T := (mZero K K' β ν).2.2.2.1 + 1
    have hT0 : 0 ≤ T := by linarith only [ha1]
    have t1 : Kp * T ^ 65 * (C_nat * T ^ 35) ≤ Kp * C_nat * T ^ 291 := by
      calc Kp * T ^ 65 * (C_nat * T ^ 35) = Kp * C_nat * (T ^ 65 * T ^ 35) := by
            generalize T ^ 65 = A1; generalize T ^ 35 = A2; ring
        _ = Kp * C_nat * T ^ 100 := by rw [← pow_add]
        _ ≤ Kp * C_nat * T ^ 291 := mul_le_mul_of_nonneg_left (hp 100 (by norm_num)) (by positivity)
    have t2 : Kp * T ^ 65 * (6 * 10 ^ 5 * (120 * (mZero K K' β ν).2.2.2.1 ^ 2) ^ 2 * (C_tv2 * T ^ 28)) ≤
        Kp * (6 * 10 ^ 5 * 14400 * C_tv2) * T ^ 291 := by
      have hpow : T ^ 65 * (mZero K K' β ν).2.2.2.1 ^ 4 * T ^ 28 ≤ T ^ 291 := by
        calc T ^ 65 * (mZero K K' β ν).2.2.2.1 ^ 4 * T ^ 28
            ≤ T ^ 65 * T ^ 4 * T ^ 28 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha4 (by positivity)) (by positivity)
          _ = T ^ 97 := by rw [← pow_add, ← pow_add]
          _ ≤ T ^ 291 := hp 97 (by norm_num)
      calc _ = Kp * (6 * 10 ^ 5 * 14400 * C_tv2) * (T ^ 65 * (mZero K K' β ν).2.2.2.1 ^ 4 * T ^ 28) := by
            generalize T ^ 65 = A1; generalize T ^ 28 = A2; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    have t3 : Kp * T ^ 65 * (10 ^ 5 * (27 * C_h * T ^ 22)) ≤ Kp * (10 ^ 5 * (27 * C_h)) * T ^ 291 := by
      calc _ = Kp * (10 ^ 5 * (27 * C_h)) * (T ^ 65 * T ^ 22) := by
            generalize T ^ 65 = A1; generalize T ^ 22 = A2; ring
        _ = Kp * (10 ^ 5 * (27 * C_h)) * T ^ 87 := by rw [← pow_add]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hp 87 (by norm_num)) (by positivity)
    have t4 : Kp * T ^ 260 * (C_tv2 * T ^ 28) ≤ Kp * C_tv2 * T ^ 291 := by
      calc _ = Kp * C_tv2 * (T ^ 260 * T ^ 28) := by
            generalize T ^ 260 = A1; generalize T ^ 28 = A2; ring
        _ = Kp * C_tv2 * T ^ 288 := by rw [← pow_add]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hp 288 (by norm_num)) (by positivity)
    have t5 : Kp * T ^ 260 * (2160 * (mZero K K' β ν).2.2.2.1 ^ 2 * (C_tv2 * T ^ 28)) ≤
        Kp * (2160 * C_tv2) * T ^ 291 := by
      have hpow : T ^ 260 * (mZero K K' β ν).2.2.2.1 ^ 2 * T ^ 28 ≤ T ^ 291 := by
        calc T ^ 260 * (mZero K K' β ν).2.2.2.1 ^ 2 * T ^ 28
            ≤ T ^ 260 * T ^ 2 * T ^ 28 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 (by positivity)) (by positivity)
          _ = T ^ 290 := by rw [← pow_add, ← pow_add]
          _ ≤ T ^ 291 := hp 290 (by norm_num)
      calc _ = Kp * (2160 * C_tv2) * (T ^ 260 * (mZero K K' β ν).2.2.2.1 ^ 2 * T ^ 28) := by
            generalize T ^ 260 = A1; generalize T ^ 28 = A2; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    have t6 : Kp * T ^ 260 * (27 * C_h * T ^ 22) ≤ Kp * (27 * C_h) * T ^ 291 := by
      calc _ = Kp * (27 * C_h) * (T ^ 260 * T ^ 22) := by
            generalize T ^ 260 = A1; generalize T ^ 22 = A2; ring
        _ = Kp * (27 * C_h) * T ^ 282 := by rw [← pow_add]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hp 282 (by norm_num)) (by positivity)
    have t7 : Kp * T ^ 260 * (14400 * (mZero K K' β ν).2.2.2.1 ^ 2 * (C_v1 * T ^ 29)) ≤
        Kp * (14400 * C_v1) * T ^ 291 := by
      have hpow : T ^ 260 * (mZero K K' β ν).2.2.2.1 ^ 2 * T ^ 29 ≤ T ^ 291 := by
        calc T ^ 260 * (mZero K K' β ν).2.2.2.1 ^ 2 * T ^ 29
            ≤ T ^ 260 * T ^ 2 * T ^ 29 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 (by positivity)) (by positivity)
          _ = T ^ 291 := by rw [← pow_add, ← pow_add]
      calc _ = Kp * (14400 * C_v1) * (T ^ 260 * (mZero K K' β ν).2.2.2.1 ^ 2 * T ^ 29) := by
            generalize T ^ 260 = A1; generalize T ^ 29 = A2; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    have hsum := add_le_add (add_le_add (add_le_add t1 t2) t3)
      (add_le_add (add_le_add (add_le_add t4 t5) t6) t7)
    have heq_l :
        Kp * T ^ 65 * (C_nat * T ^ 35 + 6 * 10 ^ 5 * (120 * (mZero K K' β ν).2.2.2.1 ^ 2) ^ 2 *
          (C_tv2 * T ^ 28) + 10 ^ 5 * (27 * C_h * T ^ 22)) +
        Kp * T ^ 260 * (C_tv2 * T ^ 28 + 2160 * (mZero K K' β ν).2.2.2.1 ^ 2 * (C_tv2 * T ^ 28) +
          27 * C_h * T ^ 22 + 14400 * (mZero K K' β ν).2.2.2.1 ^ 2 * (C_v1 * T ^ 29)) =
        (Kp * T ^ 65 * (C_nat * T ^ 35) +
          Kp * T ^ 65 * (6 * 10 ^ 5 * (120 * (mZero K K' β ν).2.2.2.1 ^ 2) ^ 2 * (C_tv2 * T ^ 28)) +
          Kp * T ^ 65 * (10 ^ 5 * (27 * C_h * T ^ 22))) +
        (Kp * T ^ 260 * (C_tv2 * T ^ 28) +
          Kp * T ^ 260 * (2160 * (mZero K K' β ν).2.2.2.1 ^ 2 * (C_tv2 * T ^ 28)) +
          Kp * T ^ 260 * (27 * C_h * T ^ 22) +
          Kp * T ^ 260 * (14400 * (mZero K K' β ν).2.2.2.1 ^ 2 * (C_v1 * T ^ 29))) := by
      simp only [mul_add]
    have heq_r :
        (Kp * C_nat * T ^ 291 + Kp * (6 * 10 ^ 5 * 14400 * C_tv2) * T ^ 291 +
          Kp * (10 ^ 5 * (27 * C_h)) * T ^ 291) +
        (Kp * C_tv2 * T ^ 291 + Kp * (2160 * C_tv2) * T ^ 291 +
          Kp * (27 * C_h) * T ^ 291 + Kp * (14400 * C_v1) * T ^ 291) = C_one * T ^ 291 := by
      simp only [C_one]; generalize T ^ 291 = A291; ring
    exact heq_l.trans_le (hsum.trans_eq heq_r)
  refine ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψA, wu', wv', hPE, hPμ, hPF, hφS_eig, hφS_norm,
    hφS_star, hφA_eig, hφA0, hφA_star, hψA1, hrep_ψA,
    hS_drift.1, hS_drift.2.1, hA_drift.1, hA_drift.2.1, ?_⟩
  have h1 := hS_drift.2.2.2.trans (mul_le_mul_of_nonneg_right hB_le hμ0.le)
  have h2 := hA_drift.2.2.2.trans (mul_le_mul_of_nonneg_right hB_le hμ0.le)
  exact (add_le_add h1 h2).trans_eq (by generalize ((mZero K K' β ν).2.2.2.1 + 1) ^ 291 = T; ring)

end VariationFamily

end ThermoBlowup.CentralSp
