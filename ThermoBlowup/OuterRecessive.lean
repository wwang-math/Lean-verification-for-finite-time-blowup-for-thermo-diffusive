/-
Copyright (c) 2026. All rights reserved.

# The recessive outer solution and the denominator of `c_out` (`outv4:theorem`)

Let `g₋` solve `g'' + axg' = λg` on `[1, ∞)` (`g₋ = e^{-ax²/2}Y` for the polynomial branch `Y`
of `Y'' - axY' = zY`, `λ = z - a`). The properties of `Y` at infinity that are used are:
the flux `e^{ax²/2}g₋'\overline{g₋}` tends to `0`, `g₋` has no zero near infinity, and
`e₋ = g₋'/g₋ - v₋ → 0` (from `Y'/Y = -z/(ax) + O(x⁻³)`).

* `recessive_nonvanishing`: `g₋` has no zero on `[1, ∞)` when `λ ∉ (-∞, 0]` (the integrated
  identity from a zero to infinity).
* `factor_ratio_gauss`, `mills_finite`, `vc_backward_gauss`: backward variation of constants
  with a Gaussian decay rate `Re ω ≥ cy`.
* `recessive_error_bound`: `|e₋(x)| ≤ 12/x` on `[1, ∞)` for `a ≥ 200` (the backward bootstrap
  continued from infinity), so `|e₋(1)| ≤ 12`.
-/
import ThermoBlowup.OuterNumerator

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace ThermoBlowup

/-- **Zero-freeness of the recessive solution** (`outv4:theorem`): if the flux
`e^{ax²/2}g'ḡ` tends to `0` at infinity, `g` has no zero near infinity and `λ ∉ (-∞, 0]`, then
`g` has no zero on `[1, ∞)`. -/
theorem recessive_nonvanishing {g g1 g2 : ℝ → ℂ} {a : ℝ} {lam : ℂ}
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hgc : Continuous g) (hg1c : Continuous g1)
    (hode : ∀ x, 1 ≤ x → g2 x + (a * x : ℝ) * g1 x = lam * g x)
    (hlam : lam.im ≠ 0 ∨ 0 < lam.re)
    (hlim : Tendsto (fun x => ((Real.exp (a * x ^ 2 / 2) : ℝ) : ℂ) * (g1 x * conj (g x)))
      atTop (𝓝 0))
    (hfar : ∃ X₀, ∀ x, X₀ ≤ x → g x ≠ 0) :
    ∀ x, 1 ≤ x → g x ≠ 0 := by
  intro x₀ hx₀ hzero
  obtain ⟨X₀, hX₀⟩ := hfar
  have hm : ∀ y, HasDerivAt (fun y => Real.exp (a * y ^ 2 / 2))
      (Real.exp (a * y ^ 2 / 2) * (a * y)) y := by
    intro y
    have k := (((hasDerivAt_pow 2 y).const_mul a).div_const 2).exp
    refine k.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hconj : ∀ y, HasDerivAt (fun y => conj (g y)) (conj (g1 y)) y := by
    intro y; have := (hg y).star; simpa [Complex.star_def] using this
  have hF : ∀ y, 1 ≤ y → HasDerivAt
      (fun y => ((Real.exp (a * y ^ 2 / 2) : ℝ) : ℂ) * (g1 y * conj (g y)))
      (((Real.exp (a * y ^ 2 / 2) * ‖g1 y‖ ^ 2 : ℝ) : ℂ) +
        lam * ((Real.exp (a * y ^ 2 / 2) * ‖g y‖ ^ 2 : ℝ) : ℂ)) y := by
    intro y hy
    have k := (hm y).ofReal_comp.mul ((hg1 y).fun_mul (hconj y))
    refine (k.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hg2 : g2 y = lam * g y - (a * y : ℝ) * g1 y := by linear_combination hode y hy
    have e1 : g1 y * conj (g1 y) = ((‖g1 y‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have e2 : g y * conj (g y) = ((‖g y‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hg2]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow] at e1 e2 ⊢
    linear_combination ((Real.exp (a * y ^ 2 / 2) : ℝ) : ℂ) * e1 +
      (((Real.exp (a * y ^ 2 / 2) : ℝ) : ℂ) * lam) * e2
  -- the integrals `A`, `B`
  have hc1 : Continuous fun y => Real.exp (a * y ^ 2 / 2) * ‖g1 y‖ ^ 2 := by
    have := hg1c.norm; fun_prop
  have hc2 : Continuous fun y => Real.exp (a * y ^ 2 / 2) * ‖g y‖ ^ 2 := by
    have := hgc.norm; fun_prop
  have hid : ∀ X, x₀ ≤ X →
      ((Real.exp (a * X ^ 2 / 2) : ℝ) : ℂ) * (g1 X * conj (g X)) =
        ((∫ y in x₀..X, Real.exp (a * y ^ 2 / 2) * ‖g1 y‖ ^ 2 : ℝ) : ℂ) +
          lam * ((∫ y in x₀..X, Real.exp (a * y ^ 2 / 2) * ‖g y‖ ^ 2 : ℝ) : ℂ) := by
    intro X hX
    have hder : ∀ y ∈ uIcc x₀ X, HasDerivAt
        (fun y => ((Real.exp (a * y ^ 2 / 2) : ℝ) : ℂ) * (g1 y * conj (g y)))
        (((Real.exp (a * y ^ 2 / 2) * ‖g1 y‖ ^ 2 : ℝ) : ℂ) +
          lam * ((Real.exp (a * y ^ 2 / 2) * ‖g y‖ ^ 2 : ℝ) : ℂ)) y := by
      intro y hy
      rw [uIcc_of_le hX] at hy
      exact hF y (hx₀.trans hy.1)
    have hcont : Continuous fun y => ((Real.exp (a * y ^ 2 / 2) * ‖g1 y‖ ^ 2 : ℝ) : ℂ) +
        lam * ((Real.exp (a * y ^ 2 / 2) * ‖g y‖ ^ 2 : ℝ) : ℂ) :=
      (Complex.continuous_ofReal.comp hc1).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hc2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (hcont.intervalIntegrable _ _)
    rw [hzero, map_zero, mul_zero, mul_zero, sub_zero] at hftc
    have hca : Continuous fun y => ((Real.exp (a * y ^ 2 / 2) * ‖g1 y‖ ^ 2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp hc1
    have hcb : Continuous fun y => lam * ((Real.exp (a * y ^ 2 / 2) * ‖g y‖ ^ 2 : ℝ) : ℂ) :=
      continuous_const.mul (Complex.continuous_ofReal.comp hc2)
    rw [← hftc, intervalIntegral.integral_add (hca.intervalIntegrable _ _)
      (hcb.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
  -- positivity of `B` past `X₁`
  obtain ⟨X₂, hX₂⟩ : ∃ X₂, X₂ = max X₀ x₀ := ⟨_, rfl⟩
  have hB1 : 0 < ∫ y in x₀..(X₂ + 1), Real.exp (a * y ^ 2 / 2) * ‖g y‖ ^ 2 := by
    have hx₀X₂ : x₀ ≤ X₂ := by rw [hX₂]; exact le_max_right _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc2.intervalIntegrable x₀ X₂)
      (hc2.intervalIntegrable X₂ (X₂ + 1))]
    have k1 : 0 ≤ ∫ y in x₀..X₂, Real.exp (a * y ^ 2 / 2) * ‖g y‖ ^ 2 :=
      intervalIntegral.integral_nonneg hx₀X₂ fun y _ => by positivity
    have k2 : 0 < ∫ y in X₂..(X₂ + 1), Real.exp (a * y ^ 2 / 2) * ‖g y‖ ^ 2 := by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on (hc2.intervalIntegrable _ _) _
        (by linarith)
      intro y hy
      have hgy : g y ≠ 0 := hX₀ y (by rw [hX₂] at hy; exact (le_max_left _ _).trans hy.1.le)
      have := norm_pos_iff.mpr hgy
      positivity
    linarith
  have hBmono : ∀ X, X₂ + 1 ≤ X → ∫ y in x₀..(X₂ + 1), Real.exp (a * y ^ 2 / 2) * ‖g y‖ ^ 2 ≤
      ∫ y in x₀..X, Real.exp (a * y ^ 2 / 2) * ‖g y‖ ^ 2 := by
    intro X hX
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc2.intervalIntegrable x₀ (X₂ + 1))
      (hc2.intervalIntegrable (X₂ + 1) X)]
    have : 0 ≤ ∫ y in (X₂ + 1)..X, Real.exp (a * y ^ 2 / 2) * ‖g y‖ ^ 2 :=
      intervalIntegral.integral_nonneg hX fun y _ => by positivity
    linarith
  have hx₀X : x₀ ≤ X₂ + 1 := by
    have : x₀ ≤ X₂ := by rw [hX₂]; exact le_max_right _ _
    linarith
  -- the flux stays away from zero
  obtain ⟨δ, hδ, hfar'⟩ : ∃ δ > 0, ∀ X, X₂ + 1 ≤ X →
      δ ≤ ‖((Real.exp (a * X ^ 2 / 2) : ℝ) : ℂ) * (g1 X * conj (g X))‖ := by
    rcases hlam with him | hre
    · refine ⟨|lam.im| * ∫ y in x₀..(X₂ + 1), Real.exp (a * y ^ 2 / 2) * ‖g y‖ ^ 2,
        mul_pos (abs_pos.mpr him) hB1, fun X hX => ?_⟩
      rw [hid X (hx₀X.trans hX)]
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        mul_zero, zero_add, add_zero]
      rw [abs_mul]
      have hB := hBmono X hX
      have hBX : 0 ≤ ∫ y in x₀..(X₂ + 1), Real.exp (a * y ^ 2 / 2) * ‖g y‖ ^ 2 := hB1.le
      rw [abs_of_nonneg (hBX.trans hB)]
      exact mul_le_mul_of_nonneg_left hB (abs_nonneg _)
    · refine ⟨lam.re * ∫ y in x₀..(X₂ + 1), Real.exp (a * y ^ 2 / 2) * ‖g y‖ ^ 2,
        mul_pos hre hB1, fun X hX => ?_⟩
      rw [hid X (hx₀X.trans hX)]
      refine le_trans ?_ (Complex.re_le_norm _)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      have hA : 0 ≤ ∫ y in x₀..X, Real.exp (a * y ^ 2 / 2) * ‖g1 y‖ ^ 2 :=
        intervalIntegral.integral_nonneg (hx₀X.trans hX) fun y _ => by positivity
      have := mul_le_mul_of_nonneg_left (hBmono X hX) hre.le
      linarith
  have hev := hlim.eventually (Metric.ball_mem_nhds 0 hδ)
  obtain ⟨X, hXb, hXge⟩ := (hev.and (eventually_ge_atTop (X₂ + 1))).exists
  have h1 := hfar' X hXge
  simp only [Metric.mem_ball, dist_zero_right] at hXb
  linarith

/-! ### Backward variation of constants with a Gaussian rate -/

/-- **Gaussian ratio**: if `I' = -ωI` and `Re ω ≥ cy` on `[x, X]`, then
`|I(t)| ≤ |I(x)|e^{-c(t² - x²)/2}`. -/
theorem factor_ratio_gauss {ω I : ℝ → ℂ} {x X c : ℝ} (hx : x ≤ X)
    (hI : ∀ y ∈ Icc x X, HasDerivAt I (-(ω y) * I y) y)
    (hω : ∀ y ∈ Icc x X, c * y ≤ (ω y).re) :
    ∀ t ∈ Icc x X, ‖I t‖ ≤ ‖I x‖ * Real.exp (-(c * (t ^ 2 - x ^ 2) / 2)) := by
  have hDer : ∀ y ∈ Icc x X, HasDerivAt (fun y => ‖I y‖ ^ 2 * Real.exp (c * y ^ 2))
      (2 * (-(ω y)).re * ‖I y‖ ^ 2 * Real.exp (c * y ^ 2) +
        ‖I y‖ ^ 2 * (Real.exp (c * y ^ 2) * (c * (↑2 * y ^ (2 - 1))))) y := fun y hy =>
    (normSq_hasDerivAt_of_linear (hI y hy)).fun_mul ((hasDerivAt_pow 2 y).const_mul c).exp
  have hanti : AntitoneOn (fun y => ‖I y‖ ^ 2 * Real.exp (c * y ^ 2)) (Icc x X) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc x X)
    · intro y hy
      exact (hDer y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hDer y (Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hyI := Ioo_subset_Icc_self hy
      rw [(hDer y hyI).deriv]
      have h1 := hω y hyI
      have h2 : 0 ≤ ‖I y‖ ^ 2 := sq_nonneg _
      have h3 := Real.exp_pos (c * y ^ 2)
      have : 2 * (-(ω y)).re * ‖I y‖ ^ 2 * Real.exp (c * y ^ 2) +
          ‖I y‖ ^ 2 * (Real.exp (c * y ^ 2) * (c * (↑2 * y ^ (2 - 1)))) =
          -(2 * ((ω y).re - c * y) * ‖I y‖ ^ 2 * Real.exp (c * y ^ 2)) := by
        simp only [Complex.neg_re, Nat.cast_ofNat]; ring
      rw [this]
      have : 0 ≤ (ω y).re - c * y := by linarith
      have : 0 ≤ 2 * ((ω y).re - c * y) * ‖I y‖ ^ 2 * Real.exp (c * y ^ 2) := by positivity
      linarith
  intro t ht
  have h := hanti (left_mem_Icc.mpr hx) ht ht.1
  simp only at h
  have hsq : ‖I t‖ ^ 2 ≤ (‖I x‖ * Real.exp (-(c * (t ^ 2 - x ^ 2) / 2))) ^ 2 := by
    have e1 : (‖I x‖ * Real.exp (-(c * (t ^ 2 - x ^ 2) / 2))) ^ 2 =
        ‖I x‖ ^ 2 * Real.exp (c * x ^ 2) * Real.exp (-(c * t ^ 2)) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2
      push_cast; ring
    rw [e1]
    have h2 := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(c * t ^ 2))).le
    calc ‖I t‖ ^ 2 = ‖I t‖ ^ 2 * Real.exp (c * t ^ 2) * Real.exp (-(c * t ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ _ := h2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **A finite Mills bound**: `∫_x^X e^{-c(t² - x²)/2} dt ≤ 1/(cx)` for `0 < x ≤ X`, `c > 0`. -/
lemma mills_finite {x X c : ℝ} (hx : 0 < x) (hxX : x ≤ X) (hc : 0 < c) :
    ∫ t in x..X, Real.exp (-(c * (t ^ 2 - x ^ 2) / 2)) ≤ 1 / (c * x) := by
  have hd : ∀ t ∈ uIcc x X, HasDerivAt
      (fun t => -(Real.exp (-(c * (t ^ 2 - x ^ 2) / 2)) / (c * x)))
      (t / x * Real.exp (-(c * (t ^ 2 - x ^ 2) / 2))) t := by
    intro t _
    have k := ((((hasDerivAt_pow 2 t).sub_const (x ^ 2)).const_mul c).div_const 2).neg.exp
    have k2 := (k.div_const (c * x)).neg
    refine (k2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    simp only [Pi.neg_apply, Nat.cast_ofNat]
    field_simp
    ring
  have hcont : Continuous fun t => t / x * Real.exp (-(c * (t ^ 2 - x ^ 2) / 2)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
  have hmono : ∫ t in x..X, Real.exp (-(c * (t ^ 2 - x ^ 2) / 2)) ≤
      ∫ t in x..X, t / x * Real.exp (-(c * (t ^ 2 - x ^ 2) / 2)) := by
    apply intervalIntegral.integral_mono_on hxX
      ((by fun_prop : Continuous fun t => Real.exp (-(c * (t ^ 2 - x ^ 2) / 2))).intervalIntegrable
        (μ := volume) _ _) (hcont.intervalIntegrable _ _)
    intro t ht
    have h1 : 1 ≤ t / x := by rw [le_div_iff₀ hx]; linarith [ht.1]
    have h2 := Real.exp_pos (-(c * (t ^ 2 - x ^ 2) / 2))
    nlinarith
  rw [hftc] at hmono
  have : x ^ 2 - x ^ 2 = 0 := by ring
  simp only [this, mul_zero, zero_div, neg_zero, Real.exp_zero] at hmono
  have h3 : 0 ≤ Real.exp (-(c * (X ^ 2 - x ^ 2) / 2)) / (c * x) := by positivity
  linarith

/-- **Backward variation of constants with a Gaussian rate**: for `e' = ωe - f`, `I' = -ωI`,
`Re ω ≥ cy`, `|f| ≤ F` on `[x, X]` (`0 < x`): `|e(x)| ≤ |e(X)| + F/(cx)`. -/
theorem vc_backward_gauss {e ω f I : ℝ → ℂ} {x X c F : ℝ} (hx0 : 0 < x) (hxX : x ≤ X)
    (hc : 0 < c)
    (he : ∀ y ∈ Icc x X, HasDerivAt e (ω y * e y - f y) y)
    (hI : ∀ y ∈ Icc x X, HasDerivAt I (-(ω y) * I y) y) (hI0 : I x ≠ 0)
    (hfc : ContinuousOn f (Icc x X))
    (hω : ∀ y ∈ Icc x X, c * y ≤ (ω y).re) (hf : ∀ y ∈ Icc x X, ‖f y‖ ≤ F) :
    ‖e x‖ ≤ ‖e X‖ + F / (c * x) := by
  have hF : 0 ≤ F := le_trans (norm_nonneg _) (hf x (left_mem_Icc.mpr hxX))
  have hr := factor_ratio_gauss hxX hI hω
  have hJ : ∀ y ∈ uIcc x X, HasDerivAt (fun y => e y * I y) (-(f y * I y)) y := by
    intro y hy
    rw [uIcc_of_le hxX] at hy
    refine ((he y hy).fun_mul (hI y hy)).congr_deriv ?_
    ring
  have hIc : ContinuousOn I (Icc x X) := fun y hy => (hI y hy).continuousAt.continuousWithinAt
  have hfI : IntervalIntegrable (fun y => -(f y * I y)) volume x X :=
    (((hfc.mul hIc).neg).mono (by rw [uIcc_of_le hxX])).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hJ hfI
  rw [intervalIntegral.integral_neg] at hFTC
  have hJx : e x * I x = e X * I X + ∫ y in x..X, f y * I y := by linear_combination hFTC
  have hIx : 0 < ‖I x‖ := norm_pos_iff.mpr hI0
  have hint : ‖∫ y in x..X, f y * I y‖ ≤
      ∫ y in x..X, F * (‖I x‖ * Real.exp (-(c * (y ^ 2 - x ^ 2) / 2))) := by
    apply intervalIntegral.norm_integral_le_of_norm_le hxX
    · filter_upwards with y hy
      have hy' : y ∈ Icc x X := ⟨hy.1.le, hy.2⟩
      rw [norm_mul]
      exact mul_le_mul (hf y hy') (hr y hy') (norm_nonneg _) hF
    · exact (by fun_prop : Continuous fun y =>
        F * (‖I x‖ * Real.exp (-(c * (y ^ 2 - x ^ 2) / 2)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  have hmills := mills_finite hx0 hxX hc
  have hIX : ‖I X‖ ≤ ‖I x‖ := by
    have := hr X (right_mem_Icc.mpr hxX)
    have h2 : Real.exp (-(c * (X ^ 2 - x ^ 2) / 2)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have : 0 ≤ X ^ 2 - x ^ 2 := by nlinarith
      have : 0 ≤ c * (X ^ 2 - x ^ 2) := by positivity
      linarith
    nlinarith [norm_nonneg (I x)]
  have h1 : ‖e x * I x‖ ≤ ‖e X * I X‖ + ‖∫ y in x..X, f y * I y‖ := by
    rw [hJx]; exact norm_add_le _ _
  rw [norm_mul, norm_mul] at h1
  have h3 : ‖e X‖ * ‖I X‖ ≤ ‖e X‖ * ‖I x‖ := mul_le_mul_of_nonneg_left hIX (norm_nonneg _)
  have h4 : F * (‖I x‖ * ∫ y in x..X, Real.exp (-(c * (y ^ 2 - x ^ 2) / 2))) ≤
      F * (‖I x‖ * (1 / (c * x))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmills hIx.le) hF
  have h5 : ‖e x‖ * ‖I x‖ ≤ (‖e X‖ + F / (c * x)) * ‖I x‖ := by
    have : (‖e X‖ + F / (c * x)) * ‖I x‖ = ‖e X‖ * ‖I x‖ + F * (‖I x‖ * (1 / (c * x))) := by
      ring
    rw [this]; linarith
  exact le_of_mul_le_mul_right h5 hIx

/-! ### The recessive root and the backward bootstrap -/

/-- The recessive root `v₋ = (-ax - Q)/2` (`d = 1`). -/
noncomputable def rootVm (a : ℝ) (lam : ℂ) (x : ℝ) : ℂ :=
  (-((a * x : ℝ) : ℂ) - rootQ a 1 lam x) / 2

/-- The backward phase `Ψ(y) = ∫₀^y (Q(t) - at)/2 dt`. -/
noncomputable def rootPsi (a : ℝ) (lam : ℂ) (y : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..y, (rootQ a 1 lam t - ((a * t : ℝ) : ℂ)) / 2

section Recessive

variable {a : ℝ} {lam : ℂ}

lemma rootVm_quadratic (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (x : ℝ) :
    rootVm a lam x ^ 2 + ((a * x : ℝ) : ℂ) * rootVm a lam x = lam := by
  obtain ⟨hsq, -, -⟩ := rootQ_facts (a := a) one_pos (by norm_num) (by norm_num) hsec x
  unfold rootVm
  unfold rootW at hsq
  push_cast at hsq ⊢
  linear_combination hsq / 4

lemma rootVm_hasDerivAt (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) (x : ℝ) :
    HasDerivAt (rootVm a lam) ((a : ℂ) * rootVm a lam x / rootQ a 1 lam x) x := by
  have hQd := rootQ_hasDerivAt (a := a) one_pos (by norm_num) (by norm_num) hsec hlam0 x
  have hQ0 := rootQ_ne_zero (a := a) one_pos (by norm_num) (by norm_num) hsec hlam0 x
  have hlin : HasDerivAt (fun x : ℝ => -(((a * x : ℝ)) : ℂ)) (-(a : ℂ)) x := by
    have := ((hasDerivAt_id' x).const_mul a).ofReal_comp.neg
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    simp
  have h := (hlin.sub hQd).div_const (2 : ℂ)
  unfold rootVm
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  field_simp
  push_cast
  ring

lemma rootVm_continuous (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) :
    Continuous (rootVm a lam) :=
  continuous_iff_continuousAt.mpr fun x => (rootVm_hasDerivAt hsec hlam0 x).continuousAt

lemma rootQ_ge_half (ha : 0 ≤ a) (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) {x : ℝ} (hx : 0 ≤ x) :
    a * x / 2 ≤ ‖rootQ a 1 lam x‖ := by
  have h := (rootQ_norm_lower (a := a) one_pos (by norm_num) (by norm_num) hsec x).2
  rw [abs_of_nonneg hx] at h
  have hs2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have := mul_le_mul_of_nonneg_right hs2 (norm_nonneg (rootQ a 1 lam x))
  linarith

lemma rootVm_norm_le (ha : 0 ≤ a) (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) {x : ℝ} (hx : 0 ≤ x) :
    ‖rootVm a lam x‖ ≤ 3 * ‖rootQ a 1 lam x‖ / 2 := by
  have h := rootQ_ge_half ha hsec hx
  unfold rootVm
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by simp]
  have h3 : ‖-(((a * x : ℝ)) : ℂ) - rootQ a 1 lam x‖ ≤ a * x + ‖rootQ a 1 lam x‖ := by
    calc _ ≤ ‖-(((a * x : ℝ)) : ℂ)‖ + ‖rootQ a 1 lam x‖ := norm_sub_le _ _
      _ = a * x + ‖rootQ a 1 lam x‖ := by
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha hx)]
  linarith

/-- The error `e₋ = g'/g - v₋` solves `e₋' = (Q - e₋)e₋ - av₋/Q`. -/
lemma recessive_error_hasDerivAt {g g1 g2 : ℝ → ℂ} {y : ℝ}
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0)
    (hg : HasDerivAt g (g1 y) y) (hg1 : HasDerivAt g1 (g2 y) y) (hgy : g y ≠ 0)
    (hode : g2 y + (a * y : ℝ) * g1 y = lam * g y) :
    HasDerivAt (fun x => g1 x / g x - rootVm a lam x)
      ((rootQ a 1 lam y - (g1 y / g y - rootVm a lam y)) * (g1 y / g y - rootVm a lam y) -
        (a : ℂ) * rootVm a lam y / rootQ a 1 lam y) y := by
  have hV := hg1.div hg hgy
  have hv := rootVm_hasDerivAt (a := a) hsec hlam0 y
  refine ((hV.sub hv).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hquad := rootVm_quadratic (a := a) hsec y
  have hQv : rootQ a 1 lam y = -2 * rootVm a lam y - ((a * y : ℝ) : ℂ) := by
    unfold rootVm; ring
  have hg2 : g2 y = lam * g y - (a * y : ℝ) * g1 y := by linear_combination hode
  have e1 : (g2 y * g y - g1 y * g1 y) / g y ^ 2 =
      lam - ((a * y : ℝ) : ℂ) * (g1 y / g y) - (g1 y / g y) ^ 2 := by
    rw [hg2]; field_simp
  rw [e1, hQv]
  generalize g1 y / g y = U
  linear_combination -hquad

lemma rootPsi_hasDerivAt (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) (y : ℝ) :
    HasDerivAt (rootPsi a lam) ((rootQ a 1 lam y - ((a * y : ℝ) : ℂ)) / 2) y := by
  have hQc := rootQ_continuous (a := a) one_pos (by norm_num) (by norm_num) hsec hlam0
  have hc : Continuous (fun t : ℝ => (rootQ a 1 lam t - ((a * t : ℝ) : ℂ)) / 2) :=
    (hQc.sub (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).div_const _
  exact (hc.integral_hasStrictDerivAt 0 y).hasDerivAt

/-- The backward integrating factor `I = g e^{-Ψ}` solves `I' = -(Q - e₋)I`. -/
lemma recessive_factor_hasDerivAt {g g1 : ℝ → ℂ} {y : ℝ}
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0)
    (hg : HasDerivAt g (g1 y) y) (hgy : g y ≠ 0) :
    HasDerivAt (fun x => g x * Complex.exp (-rootPsi a lam x))
      (-(rootQ a 1 lam y - (g1 y / g y - rootVm a lam y)) *
        (g y * Complex.exp (-rootPsi a lam y))) y := by
  have hΨ := rootPsi_hasDerivAt (a := a) hsec hlam0 y
  have h := hg.mul hΨ.neg.cexp
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  simp only [Pi.neg_apply]
  unfold rootVm
  field_simp
  ring

/-- **One backward step**: if `|e₋| ≤ |Q|/4` on `[x, ∞)`, then `|e₋(x)| ≤ 12/x`. -/
lemma recessive_step {g g1 g2 : ℝ → ℂ} {x x₁ : ℝ} (hx₁ : 0 < x₁) (ha : 1 ≤ a)
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hode : ∀ x, x₁ ≤ x → g2 x + (a * x : ℝ) * g1 x = lam * g x)
    (hnz : ∀ x, x₁ ≤ x → g x ≠ 0)
    (hlim : Tendsto (fun x => g1 x / g x - rootVm a lam x) atTop (𝓝 0))
    (hx : x₁ ≤ x)
    (hP : ∀ t, x ≤ t → ‖g1 t / g t - rootVm a lam t‖ ≤ ‖rootQ a 1 lam t‖ / 4) :
    ‖g1 x / g x - rootVm a lam x‖ ≤ 12 / x := by
  have ha0 : 0 ≤ a := by linarith
  have hx0 : 0 < x := by linarith
  have hQc := rootQ_continuous (a := a) one_pos (by norm_num) (by norm_num) hsec hlam0
  have hQ0 := rootQ_ne_zero (a := a) one_pos (by norm_num) (by norm_num) hsec hlam0
  have hvc := rootVm_continuous (a := a) hsec hlam0
  have hstep : ∀ X, x ≤ X → ‖g1 x / g x - rootVm a lam x‖ ≤
      ‖g1 X / g X - rootVm a lam X‖ + (3 * a / 2) / (a / 8 * x) := by
    intro X hX
    have hsub : ∀ y ∈ Icc x X, x₁ ≤ y := fun y hy => hx.trans hy.1
    apply vc_backward_gauss (e := fun y => g1 y / g y - rootVm a lam y)
      (ω := fun y => rootQ a 1 lam y - (g1 y / g y - rootVm a lam y))
      (f := fun y => (a : ℂ) * rootVm a lam y / rootQ a 1 lam y)
      (I := fun y => g y * Complex.exp (-rootPsi a lam y)) hx0 hX (by positivity)
    · intro y hy
      exact recessive_error_hasDerivAt hsec hlam0 (hg y) (hg1 y) (hnz y (hsub y hy))
        (hode y (hsub y hy))
    · intro y hy
      exact recessive_factor_hasDerivAt hsec hlam0 (hg y) (hnz y (hsub y hy))
    · exact mul_ne_zero (hnz x hx) (Complex.exp_ne_zero _)
    · exact ((continuous_const.mul hvc).div hQc hQ0).continuousOn
    · intro y hy
      have hy0 : 0 ≤ y := by linarith [hsub y hy]
      obtain ⟨-, -, hQre⟩ := rootQ_facts (a := a) one_pos (by norm_num) (by norm_num) hsec y
      have hQh := rootQ_ge_half ha0 hsec hy0
      have he := hP y hy.1
      have hre := Complex.re_le_norm (g1 y / g y - rootVm a lam y)
      show a / 8 * y ≤ (rootQ a 1 lam y - (g1 y / g y - rootVm a lam y)).re
      rw [Complex.sub_re]
      linarith
    · intro y hy
      have hy0 : 0 ≤ y := by linarith [hsub y hy]
      have hvn := rootVm_norm_le ha0 hsec hy0
      have hQpos : 0 < ‖rootQ a 1 lam y‖ := norm_pos_iff.mpr (hQ0 y)
      show ‖(a : ℂ) * rootVm a lam y / rootQ a 1 lam y‖ ≤ 3 * a / 2
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0,
        div_le_iff₀ hQpos]
      have := mul_le_mul_of_nonneg_left hvn ha0
      linarith
  have hconst : (3 * a / 2) / (a / 8 * x) = 12 / x := by
    field_simp; ring
  by_contra hcon
  push Not at hcon
  have hη : 0 < ‖g1 x / g x - rootVm a lam x‖ - 12 / x := by linarith
  have hev := hlim.eventually (Metric.ball_mem_nhds 0 hη)
  obtain ⟨X, hXb, hXge⟩ := (hev.and (eventually_ge_atTop x)).exists
  simp only [dist_zero_right] at hXb
  have := hstep X hXge
  rw [hconst] at this
  linarith

/-- **The recessive error bound** (`outv4:den`): for `0 < x₁ ≤ 1` with `ax₁² ≥ 200`,
`|e₋(x)| ≤ 12/x` on `[x₁, ∞)`, by the backward bootstrap `|e₋| ≤ |Q|/4` continued from
infinity. -/
theorem recessive_error_bound {g g1 g2 : ℝ → ℂ} {x₁ : ℝ} (hx₁ : 0 < x₁) (hx₁1 : x₁ ≤ 1)
    (hax : 200 ≤ a * x₁ ^ 2)
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hgc : Continuous g) (hg1c : Continuous g1)
    (hode : ∀ x, x₁ ≤ x → g2 x + (a * x : ℝ) * g1 x = lam * g x)
    (hnz : ∀ x, x₁ ≤ x → g x ≠ 0)
    (hlim : Tendsto (fun x => g1 x / g x - rootVm a lam x) atTop (𝓝 0)) :
    ∀ x, x₁ ≤ x → ‖g1 x / g x - rootVm a lam x‖ ≤ 12 / x := by
  have ha0 : 0 ≤ a := by
    by_contra hneg
    push Not at hneg
    have : a * x₁ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg _)
    linarith
  have hx₁sq : x₁ ^ 2 ≤ 1 := by nlinarith
  have ha200 : 200 ≤ a := by
    have : a * x₁ ^ 2 ≤ a * 1 := mul_le_mul_of_nonneg_left hx₁sq ha0
    linarith
  have hax1 : 200 ≤ a * x₁ := by
    have : a * x₁ ^ 2 ≤ a * x₁ := by
      have : x₁ ^ 2 ≤ x₁ := by nlinarith
      exact mul_le_mul_of_nonneg_left this ha0
    linarith
  have hQ0 := rootQ_ne_zero (a := a) one_pos (by norm_num) (by norm_num) hsec hlam0
  have hQc := rootQ_continuous (a := a) one_pos (by norm_num) (by norm_num) hsec hlam0
  have hvc := rootVm_continuous (a := a) hsec hlam0
  have hQ25 : ∀ t, x₁ ≤ t → 25 ≤ ‖rootQ a 1 lam t‖ / 4 := by
    intro t ht
    have h1 := rootQ_ge_half ha0 hsec (by linarith : (0 : ℝ) ≤ t)
    have h2 : a * x₁ ≤ a * t := mul_le_mul_of_nonneg_left ht ha0
    linarith
  -- a starting point near infinity
  obtain ⟨T₀, hT₀⟩ :=
    (hlim.eventually (Metric.closedBall_mem_nhds 0 one_pos)).exists_forall_of_atTop
  obtain ⟨T, hT⟩ : ∃ T, T = max T₀ x₁ := ⟨_, rfl⟩
  have hT1 : x₁ ≤ T := by rw [hT]; exact le_max_right _ _
  have hPT : ∀ t, T ≤ t → ‖g1 t / g t - rootVm a lam t‖ ≤ 1 := by
    intro t ht
    have := hT₀ t ((le_max_left _ _).trans (hT ▸ ht))
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  -- the bootstrap on `[x₁, T]`, reflected to `[0, T - x₁]`
  have hcont : ContinuousOn (fun s => g1 (T - s) / g (T - s) - rootVm a lam (T - s))
      (Icc 0 (T - x₁)) := by
    intro s hs
    have hTs : x₁ ≤ T - s := by linarith [hs.2]
    have h1 : ContinuousAt (fun s => g1 (T - s) / g (T - s)) s :=
      ((hg1c.comp (continuous_const.sub continuous_id)).continuousAt).div
        ((hgc.comp (continuous_const.sub continuous_id)).continuousAt) (hnz _ hTs)
    exact (h1.sub ((hvc.comp (continuous_const.sub continuous_id)).continuousAt)).continuousWithinAt
  have hboot := first_exit_bootstrap (e := fun s => g1 (T - s) / g (T - s) - rootVm a lam (T - s))
    (q := fun s => ‖rootQ a 1 lam (T - s)‖ / 4) (B := 1) (by linarith) one_pos hcont
    ((hQc.comp (continuous_const.sub continuous_id)).norm.div_const 4).continuousOn
    (fun s _ => div_pos (norm_pos_iff.mpr (hQ0 _)) (by norm_num))
    (by
      show ‖g1 (T - 0) / g (T - 0) - rootVm a lam (T - 0)‖ < 1 * (‖rootQ a 1 lam (T - 0)‖ / 4)
      rw [sub_zero]
      have := hPT T le_rfl
      have := hQ25 T hT1
      linarith)
    (by
      intro s hs hb
      show ‖g1 (T - s) / g (T - s) - rootVm a lam (T - s)‖ ≤
        1 / 2 * (‖rootQ a 1 lam (T - s)‖ / 4)
      have hTs : x₁ ≤ T - s := by linarith [hs.2]
      have hP : ∀ t, T - s ≤ t → ‖g1 t / g t - rootVm a lam t‖ ≤ ‖rootQ a 1 lam t‖ / 4 := by
        intro t ht
        rcases le_or_gt T t with htT | htT
        · have := hPT t htT
          have := hQ25 t (hT1.trans htT)
          linarith
        · have := hb (T - t) ⟨by linarith, by linarith⟩
          simp only [sub_sub_cancel, one_mul] at this
          exact this
      have k := recessive_step hx₁ (by linarith) hsec hlam0 hg hg1 hode hnz hlim hTs hP
      have hQh := rootQ_ge_half ha0 hsec (by linarith : (0 : ℝ) ≤ T - s)
      have h12 : 12 / (T - s) ≤ a * (T - s) / 16 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        have hsq : x₁ ^ 2 ≤ (T - s) * (T - s) := by nlinarith
        have := mul_le_mul_of_nonneg_left hsq ha0
        nlinarith
      linarith)
  have hP1 : ∀ t, x₁ ≤ t → ‖g1 t / g t - rootVm a lam t‖ ≤ ‖rootQ a 1 lam t‖ / 4 := by
    intro t ht
    rcases le_or_gt T t with htT | htT
    · have := hPT t htT
      have := hQ25 t ht
      linarith
    · have := hboot (T - t) ⟨by linarith, by linarith⟩
      simp only [sub_sub_cancel, one_mul] at this
      exact this
  intro x hx
  exact recessive_step hx₁ (by linarith) hsec hlam0 hg hg1 hode hnz hlim hx
    (fun t ht => hP1 t (hx.trans ht))

end Recessive

/-! ### The denominator and the bounds on `c_out` -/

/-- `te^{-t/48} ≤ 18` for `t ≥ 0`. -/
lemma mul_exp_neg_div48_le {t : ℝ} (ht : 0 ≤ t) : t * Real.exp (-(t / 48)) ≤ 18 := by
  have h1 : t / 48 ≤ Real.exp (t / 48 - 1) := by linarith [Real.add_one_le_exp (t / 48 - 1)]
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos 1)] at h1
  have he : 2.7 < Real.exp 1 := by
    have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have hpos := Real.exp_pos (t / 48)
  nlinarith

/-- `aρ ≤ t³/2` when `t² = a² + ρ`, `a, ρ ≥ 0`, `t ≥ 0`. -/
lemma mul_le_cube_half {a ρ t : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (ht0 : 0 ≤ t)
    (ht : t ^ 2 = a ^ 2 + ρ) : a * ρ ≤ t ^ 3 / 2 := by
  obtain ⟨r, hr⟩ : ∃ r, r = √ρ := ⟨_, rfl⟩
  have hr2 : r ^ 2 = ρ := by rw [hr]; exact Real.sq_sqrt hρ
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have hrt : r ≤ t := (sq_le_sq₀ hr0 ht0).mp (by rw [ht, hr2]; nlinarith)
  have h1 : 2 * a * r ≤ t ^ 2 := by rw [ht, ← hr2]; nlinarith [sq_nonneg (a - r)]
  have h2 : 2 * a * r * r ≤ t ^ 2 * t := mul_le_mul h1 hrt hr0 (by positivity)
  rw [← hr2]
  nlinarith

/-- **The even error at `x = 1`, uniformly** (`outv4:even-error`): for `d = 1`, `a ≥ 25`,
`λ` in the `1/48`-sector, `|λ| ≥ 96a`: `|V₁(1) - v_{+,1}(1)| ≤ 1080`. -/
theorem even_error_one_bounded {a : ℝ} {lam : ℂ} {g g1 g2 : ℝ → ℂ} (ha : 25 ≤ a)
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hM : 96 * a ≤ ‖lam‖)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hgc : Continuous g) (hg1c : Continuous g1)
    (hodeg : ∀ x ∈ Icc (0 : ℝ) 1, g2 x + (a * x : ℝ) * g1 x = lam * g x)
    (hneug : g1 0 = 0) (hg0 : g 0 = 1) :
    g 1 ≠ 0 ∧ ‖g1 1 / g 1 - rootV a 1 lam 1‖ ≤ 1080 := by
  have ha0 : 0 ≤ a := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖lam‖ := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact norm_nonneg _
  have hlam0 : lam ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hM; linarith
  have hl8 : 8 * a + 4 * 0 ≤ ‖lam‖ := by linarith
  have hodeg' : ∀ x ∈ Icc (0 : ℝ) 1, ((1 : ℝ) : ℂ) * g2 x + (a * x : ℝ) * g1 x -
      (((fun _ : ℝ => (0 : ℝ)) x : ℝ) : ℂ) * g x = lam * g x := by
    intro x hx; have := hodeg x hx
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero]; exact this
  have hr1 := riccati_even_root (E := fun _ => 0) (ε := 0) one_pos ha0 (by norm_num) (by norm_num)
    hsec hlam0 hl8 hg hg1 hgc hg1c continuous_const (fun _ => le_rfl) (fun _ => le_rfl) hodeg'
    hneug hg0
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨(hr1 1 h1mem).1, ?_⟩
  obtain ⟨q1, hq1⟩ : ∃ q, q = √(((a * (1 / 2)) ^ 2 + 4 * 1 * ‖lam‖) / 2) := ⟨_, rfl⟩
  have hR1 := riccati_even_restart (E := fun _ => 0) (ε := 0) (X := 1) one_pos ha0 (by norm_num)
    (by norm_num) hsec hlam0 hl8 hg hg1 hgc hg1c continuous_const (fun _ => le_rfl)
    (fun _ => le_rfl) hodeg' hneug hg0 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) le_rfl hq1
  obtain ⟨t, ht⟩ : ∃ t, t = √(a ^ 2 + ρ) := ⟨_, rfl⟩
  have ht2 : t ^ 2 = a ^ 2 + ρ := by rw [ht]; exact Real.sq_sqrt (add_nonneg (sq_nonneg a) hρ0)
  have ht0 : 0 ≤ t := by rw [ht]; exact Real.sqrt_nonneg _
  have hat : a ≤ t := (sq_le_sq₀ ha0 ht0).mp (by rw [ht2]; linarith)
  have htpos : 0 < t := by linarith
  have hlam2 : ‖lam‖ ≤ 2 * ρ := by rw [← hρ]; linarith
  have hlamh : ρ / 2 ≤ ‖lam‖ := by rw [← hρ]; linarith
  have hq1t := outer_q_lower (d := 1) (by norm_num) hlamh hρ0 hq1 ht2 ht0
  have hX1 := restart_exp_piece one_pos le_rfl ht0 (norm_nonneg _) (hr1 (1 / 2) hhalf).2.1
    (outer_Q_upper ha0 one_pos le_rfl hsec hlam2 hhalf ht2 ht0) hq1t
  have hX2 := restart_poly_piece ha0 one_pos le_rfl (norm_nonneg _) hlam2 htpos hq1t
  have hE := mul_exp_neg_div48_le ht0
  have hC := mul_le_cube_half ha0 hρ0 ht0 ht2
  have hX2' : 1728 * a * ρ / t ^ 3 ≤ 864 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hX1' : 12 * t / 1 * Real.exp (-(t / 48)) ≤ 216 := by
    rw [div_one]; nlinarith
  linarith

/-- The upper bound `|Δ| ≤ 8(1 - ν)|λ|²/(m₁m₂m₃)` from lower bounds on the three factors. -/
lemma Delta_norm_upper {a ν s m : ℝ} {lam : ℂ} (ha : 0 ≤ a) (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) (hsec : -(s * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0)
    (hm : 0 < m) (h1 : m ≤ ‖rootQ a 1 lam 1‖) (hνm : m ≤ ‖rootQ a ν lam 1‖) :
    ‖rootV a ν lam 1 - rootV a 1 lam 1‖ ≤ 8 * (1 - ν) * ‖lam‖ ^ 2 / (m * (m / 2) * (m / 2)) := by
  have hν : 0 < ν := by linarith
  obtain ⟨hsq1, -, hre1⟩ := rootQ_facts (a := a) one_pos hs0 hs1 hsec 1
  obtain ⟨hsqν, -, hreν⟩ := rootQ_facts (a := a) hν hs0 hs1 hsec 1
  have hre_a1 : ‖rootQ a 1 lam 1‖ / 2 + a ≤ ‖rootQ a 1 lam 1 + (a : ℂ)‖ := by
    have := Complex.re_le_norm (rootQ a 1 lam 1 + (a : ℂ))
    rw [Complex.add_re, Complex.ofReal_re] at this; linarith
  have hre_aν : ‖rootQ a ν lam 1‖ / 2 + a ≤ ‖rootQ a ν lam 1 + (a : ℂ)‖ := by
    have := Complex.re_le_norm (rootQ a ν lam 1 + (a : ℂ))
    rw [Complex.add_re, Complex.ofReal_re] at this; linarith
  have hre_s : (‖rootQ a 1 lam 1‖ + ‖rootQ a ν lam 1‖) / 2 ≤
      ‖rootQ a 1 lam 1 + rootQ a ν lam 1‖ := by
    have := Complex.re_le_norm (rootQ a 1 lam 1 + rootQ a ν lam 1)
    rw [Complex.add_re] at this; linarith
  have hh1 : rootQ a 1 lam 1 + (a : ℂ) ≠ 0 := by
    intro h; rw [h, norm_zero] at hre_a1; linarith
  have hνa : rootQ a ν lam 1 + (a : ℂ) ≠ 0 := by
    intro h; rw [h, norm_zero] at hre_aν; linarith
  have hs : rootQ a 1 lam 1 + rootQ a ν lam 1 ≠ 0 := by
    intro h; rw [h, norm_zero] at hre_s; linarith
  have hQ1sq : rootQ a 1 lam 1 ^ 2 = (a : ℂ) ^ 2 + 4 * lam := by
    rw [hsq1]; unfold rootW; push_cast; ring
  have hQνsq : rootQ a ν lam 1 ^ 2 = (a : ℂ) ^ 2 + 4 * (ν : ℂ) * lam := by
    rw [hsqν]; unfold rootW; push_cast; ring
  have hΔ := Delta_identity hQ1sq hQνsq (Complex.ofReal_ne_zero.mpr hν.ne') hh1 hνa hs
  have hv1 : rootV a 1 lam 1 = (rootQ a 1 lam 1 - a) / (2 * 1) := by
    unfold rootV; push_cast; ring
  have hvν : rootV a ν lam 1 = (rootQ a ν lam 1 - a) / (2 * ν) := by
    unfold rootV; push_cast; ring
  rw [hv1, hvν, hΔ, norm_div]
  have hnum : ‖(8 : ℂ) * (1 - ν) * lam ^ 2‖ = 8 * (1 - ν) * ‖lam‖ ^ 2 := by
    rw [show (8 : ℂ) * (1 - ν) * lam ^ 2 = ((8 * (1 - ν) : ℝ) : ℂ) * lam ^ 2 by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), norm_pow]
  rw [hnum, norm_mul, norm_mul]
  have e1 : m ≤ ‖rootQ a 1 lam 1 + rootQ a ν lam 1‖ := by linarith
  have e2 : m / 2 ≤ ‖(a : ℂ) + rootQ a ν lam 1‖ := by rw [add_comm]; linarith
  have e3 : m / 2 ≤ ‖(a : ℂ) + rootQ a 1 lam 1‖ := by rw [add_comm]; linarith
  apply div_le_div_of_nonneg_left (by have : 0 < 1 - ν := by linarith
                                      positivity) (by positivity)
  exact mul_le_mul (mul_le_mul e1 e2 (by positivity) (by positivity)) e3 (by positivity)
    (by positivity)

/-- **The denominator of `c_out`** (`outv4:den`): `V₁(1) - U(1) = Q₁(1) + 𝓔_D` with
`|𝓔_D| ≤ 1092`, for `a ≥ 200`, `λ` in the `1/48`-sector, `|λ| ≥ 96a`, where `U = g₋'/g₋` for the
recessive solution. -/
theorem outer_denominator_error {a : ℝ} {lam : ℂ} {g g1 g2 gm gm1 gm2 : ℝ → ℂ} (ha : 200 ≤ a)
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re) (hM : 96 * a ≤ ‖lam‖)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hgc : Continuous g) (hg1c : Continuous g1)
    (hodeg : ∀ x ∈ Icc (0 : ℝ) 1, g2 x + (a * x : ℝ) * g1 x = lam * g x)
    (hneug : g1 0 = 0) (hg0 : g 0 = 1)
    (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hmc : Continuous gm) (hm1c : Continuous gm1)
    (hodem : ∀ x, 1 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = lam * gm x)
    (hmnz : ∀ x, 1 ≤ x → gm x ≠ 0)
    (hmlim : Tendsto (fun x => gm1 x / gm x - rootVm a lam x) atTop (𝓝 0)) :
    ‖(g1 1 / g 1 - gm1 1 / gm 1) - rootQ a 1 lam 1‖ ≤ 1092 := by
  have hlam0 : lam ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hM; linarith
  obtain ⟨-, he1⟩ := even_error_one_bounded (by linarith) hsec hM hg hg1 hgc hg1c hodeg hneug hg0
  have hem := recessive_error_bound (x₁ := 1) one_pos le_rfl (by linarith) hsec hlam0 hm hm1 hmc
    hm1c hodem hmnz hmlim 1 le_rfl
  have hdiff : rootV a 1 lam 1 - rootVm a lam 1 = rootQ a 1 lam 1 := by
    unfold rootV rootVm; push_cast; ring
  have hdec : (g1 1 / g 1 - gm1 1 / gm 1) - rootQ a 1 lam 1 =
      (g1 1 / g 1 - rootV a 1 lam 1) - (gm1 1 / gm 1 - rootVm a lam 1) := by
    rw [← hdiff]; ring
  rw [hdec]
  have := norm_sub_le (g1 1 / g 1 - rootV a 1 lam 1) (gm1 1 / gm 1 - rootVm a lam 1)
  norm_num at hem
  linarith

/-- **Quantitative scalar transition exclusion** (`outv4:theorem`, `outv4:bound`), sector form,
given the recessive solution: for `ν ∈ [1/2, 1)`, `0 ≤ μ ≤ 1`, `a ≥ 200`, `Re λ ≥ -|λ|/96` and
`|λ| ≥ 248832a/(1 - ν)`, the coefficient `c_out = (V_ν(1) - V₁(1))/(V₁(1) - U(1))` is defined and

`(1 - ν)|λ|²/(108(a² + |λ|)²) ≤ |c_out| ≤ 1536(1 - ν)|λ|²/(a² + |λ|)²`. -/
theorem outer_cout_bounds_sec {a ν μ : ℝ} {lam : ℂ} {g g1 g2 h h1 h2 gm gm1 gm2 : ℝ → ℂ}
    (ha : 200 ≤ a) (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hsec96 : -(1 / 96 * ‖lam‖) ≤ lam.re) (hM : 248832 * a ≤ (1 - ν) * ‖lam‖)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hgc : Continuous g) (hg1c : Continuous g1)
    (hodeg : ∀ x ∈ Icc (0 : ℝ) 1, g2 x + (a * x : ℝ) * g1 x = lam * g x)
    (hneug : g1 0 = 0) (hg0 : g 0 = 1)
    (hh : ∀ x, HasDerivAt h (h1 x) x) (hh1 : ∀ x, HasDerivAt h1 (h2 x) x)
    (hhc : Continuous h) (hh1c : Continuous h1)
    (hodeh : ∀ x ∈ Icc (0 : ℝ) 1, (ν : ℂ) * h2 x + (a * x : ℝ) * h1 x = (lam - μ) * h x)
    (hneuh : h1 0 = 0) (hh0 : h 0 = 1)
    (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hmc : Continuous gm) (hm1c : Continuous gm1)
    (hodem : ∀ x, 1 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = lam * gm x)
    (hmnz : ∀ x, 1 ≤ x → gm x ≠ 0)
    (hmlim : Tendsto (fun x => gm1 x / gm x - rootVm a lam x) atTop (𝓝 0)) :
    g1 1 / g 1 - gm1 1 / gm 1 ≠ 0 ∧
      (1 - ν) * ‖lam‖ ^ 2 / (108 * (a ^ 2 + ‖lam‖) ^ 2) ≤
        ‖(h1 1 / h 1 - g1 1 / g 1) / (g1 1 / g 1 - gm1 1 / gm 1)‖ ∧
      ‖(h1 1 / h 1 - g1 1 / g 1) / (g1 1 / g 1 - gm1 1 / gm 1)‖ ≤
        1536 * (1 - ν) * ‖lam‖ ^ 2 / (a ^ 2 + ‖lam‖) ^ 2 := by
  have ha0 : 0 ≤ a := by linarith
  have hνpos : 0 < 1 - ν := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖lam‖ := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact norm_nonneg _
  have hρa : 248832 * a ≤ ρ := by
    rw [hρ]
    have : (1 - ν) * ‖lam‖ ≤ 1 * ‖lam‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  have hM96 : 96 * a ≤ ‖lam‖ := by rw [← hρ]; linarith
  have hlam0 : lam ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hM96; linarith
  have hsec : -(1 / 48 * ‖lam‖) ≤ lam.re := by linarith [norm_nonneg lam]
  -- numerator and denominator
  obtain ⟨-, -, hN⟩ := outer_numerator_error_sec (by linarith) hν0 hν1 hμ0 hμ1 hsec96 hM hg hg1
    hgc hg1c hodeg hneug hg0 hh hh1 hhc hh1c hodeh hneuh hh0
  have hD := outer_denominator_error ha hsec hM96 hg hg1 hgc hg1c hodeg hneug hg0 hm hm1 hmc
    hm1c hodem hmnz hmlim
  -- the scale
  obtain ⟨t, ht⟩ : ∃ t, t = √(a ^ 2 + ρ) := ⟨_, rfl⟩
  have ht2 : t ^ 2 = a ^ 2 + ρ := by rw [ht]; exact Real.sq_sqrt (add_nonneg (sq_nonneg a) hρ0)
  have ht0 : 0 ≤ t := by rw [ht]; exact Real.sqrt_nonneg _
  have ht4368 : 4368 ≤ t := by
    have : (4368 : ℝ) ^ 2 ≤ t ^ 2 := by rw [ht2]; nlinarith
    exact (sq_le_sq₀ (by norm_num) ht0).mp this
  have htpos : 0 < t := by linarith
  have hlam2 : ‖lam‖ ≤ 2 * ρ := by rw [← hρ]; linarith
  have hlamh : ρ / 2 ≤ ‖lam‖ := by rw [← hρ]; linarith
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hQ1up := outer_Q_upper ha0 one_pos le_rfl hsec hlam2 h1mem ht2 ht0
  have hQνup := outer_Q_upper ha0 (by linarith : (0 : ℝ) < ν) hν1.le hsec hlam2 h1mem ht2 ht0
  have hQ1lo := outer_Q_lower (d := 1) (by norm_num) hsec hlamh ht2 ht0
  have hQνlo := outer_Q_lower hν0 hsec hlamh ht2 ht0
  -- `Δ` from both sides
  have hΔlo : (1 - ν) * ρ ^ 2 / (12 * t ^ 3) ≤ ‖rootV a ν lam 1 - rootV a 1 lam 1‖ := by
    refine le_trans ?_ (Delta_norm_lower (a := a) (s := 1 / 48) ha0 hν0 hν1 (by norm_num)
      (by norm_num) hsec hlam0)
    rw [← hρ]
    have hden : (‖rootQ a 1 lam 1‖ + ‖rootQ a ν lam 1‖) * (a + ‖rootQ a ν lam 1‖) *
        (a + ‖rootQ a 1 lam 1‖) ≤ (6 * t) * (4 * t) * (4 * t) := by
      have e1 : ‖rootQ a 1 lam 1‖ + ‖rootQ a ν lam 1‖ ≤ 6 * t := by linarith
      have hat : a ≤ t := (sq_le_sq₀ ha0 ht0).mp (by rw [ht2]; linarith)
      have e2 : a + ‖rootQ a ν lam 1‖ ≤ 4 * t := by linarith
      have e3 : a + ‖rootQ a 1 lam 1‖ ≤ 4 * t := by linarith
      exact mul_le_mul (mul_le_mul e1 e2 (by positivity) (by positivity)) e3 (by positivity)
        (by positivity)
    have hdenpos : 0 < (‖rootQ a 1 lam 1‖ + ‖rootQ a ν lam 1‖) * (a + ‖rootQ a ν lam 1‖) *
        (a + ‖rootQ a 1 lam 1‖) := by
      have p1 : 0 < ‖rootQ a 1 lam 1‖ + ‖rootQ a ν lam 1‖ := by linarith
      have p2 : 0 < a + ‖rootQ a ν lam 1‖ := by linarith
      have p3 : 0 < a + ‖rootQ a 1 lam 1‖ := by linarith
      exact mul_pos (mul_pos p1 p2) p3
    have hnum0 : 0 ≤ 8 * (1 - ν) * ρ ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hνpos.le) (sq_nonneg ρ)
    calc (1 - ν) * ρ ^ 2 / (12 * t ^ 3) =
          8 * (1 - ν) * ρ ^ 2 / ((6 * t) * (4 * t) * (4 * t)) := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left hnum0 hdenpos hden
  have hΔup := Delta_norm_upper (a := a) (s := 1 / 48) (m := t / 2) ha0 hν0 hν1 (by norm_num)
    (by norm_num) hsec hlam0 (by positivity) hQ1lo hQνlo
  rw [← hρ] at hΔup
  have hΔup' : ‖rootV a ν lam 1 - rootV a 1 lam 1‖ ≤ 256 * (1 - ν) * ρ ^ 2 / t ^ 3 := by
    refine hΔup.trans (le_of_eq ?_)
    field_simp; ring
  -- the perturbations
  obtain ⟨hNlo, hNup⟩ := perturb_bounds hN
  have hDsmall : ‖(g1 1 / g 1 - gm1 1 / gm 1) - rootQ a 1 lam 1‖ ≤ ‖rootQ a 1 lam 1‖ / 2 := by
    have : 1092 ≤ ‖rootQ a 1 lam 1‖ / 2 := by linarith
    linarith
  obtain ⟨hDlo, hDup⟩ := perturb_bounds hDsmall
  have hQ1pos : 0 < ‖rootQ a 1 lam 1‖ := by linarith
  have hDpos : 0 < ‖g1 1 / g 1 - gm1 1 / gm 1‖ := by linarith
  have hΔpos : 0 < ‖rootV a ν lam 1 - rootV a 1 lam 1‖ := by
    refine lt_of_lt_of_le ?_ hΔlo
    have : 0 < ρ := by linarith
    positivity
  refine ⟨norm_pos_iff.mp hDpos, ?_, ?_⟩
  · rw [norm_div, le_div_iff₀ hDpos]
    -- `(1 - ν)ρ²/(108 t⁴) · |D| ≤ (1 - ν)ρ²/(108 t⁴) · (3/2)·3t ≤ |Δ|/2 ≤ |N|`
    have ht4 : (a ^ 2 + ‖lam‖) ^ 2 = t ^ 4 := by rw [← hρ, ← ht2]; ring
    rw [ht4, ← hρ]
    have k1 : ‖g1 1 / g 1 - gm1 1 / gm 1‖ ≤ 9 * t / 2 := by linarith
    have hc0 : 0 ≤ (1 - ν) * ρ ^ 2 / (108 * t ^ 4) := by positivity
    calc (1 - ν) * ρ ^ 2 / (108 * t ^ 4) * ‖g1 1 / g 1 - gm1 1 / gm 1‖
        ≤ (1 - ν) * ρ ^ 2 / (108 * t ^ 4) * (9 * t / 2) := mul_le_mul_of_nonneg_left k1 hc0
      _ = (1 - ν) * ρ ^ 2 / (12 * t ^ 3) / 2 := by field_simp; ring
      _ ≤ ‖rootV a ν lam 1 - rootV a 1 lam 1‖ / 2 := by linarith
      _ ≤ ‖h1 1 / h 1 - g1 1 / g 1‖ := hNlo
  · rw [norm_div, div_le_iff₀ hDpos]
    have ht4 : (a ^ 2 + ‖lam‖) ^ 2 = t ^ 4 := by rw [← hρ, ← ht2]; ring
    rw [ht4, ← hρ]
    have k1 : t / 4 ≤ ‖g1 1 / g 1 - gm1 1 / gm 1‖ := by linarith
    have hc0 : 0 ≤ 1536 * (1 - ν) * ρ ^ 2 / t ^ 4 := by positivity
    calc ‖h1 1 / h 1 - g1 1 / g 1‖ ≤ 3 * ‖rootV a ν lam 1 - rootV a 1 lam 1‖ / 2 := hNup
      _ ≤ 3 * (256 * (1 - ν) * ρ ^ 2 / t ^ 3) / 2 := by linarith
      _ = 1536 * (1 - ν) * ρ ^ 2 / t ^ 4 * (t / 4) := by field_simp; ring
      _ ≤ 1536 * (1 - ν) * ρ ^ 2 / t ^ 4 * ‖g1 1 / g 1 - gm1 1 / gm 1‖ :=
          mul_le_mul_of_nonneg_left k1 hc0

/-- **Quantitative scalar transition exclusion** (`outv4:theorem`, `outv4:bound`) on the strip
`Re λ ≥ -2a`, given the recessive solution. -/
theorem outer_cout_bounds {a ν μ : ℝ} {lam : ℂ} {g g1 g2 h h1 h2 gm gm1 gm2 : ℝ → ℂ}
    (ha : 200 ≤ a) (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hre : -(2 * a) ≤ lam.re) (hM : 248832 * a ≤ (1 - ν) * ‖lam‖)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hgc : Continuous g) (hg1c : Continuous g1)
    (hodeg : ∀ x ∈ Icc (0 : ℝ) 1, g2 x + (a * x : ℝ) * g1 x = lam * g x)
    (hneug : g1 0 = 0) (hg0 : g 0 = 1)
    (hh : ∀ x, HasDerivAt h (h1 x) x) (hh1 : ∀ x, HasDerivAt h1 (h2 x) x)
    (hhc : Continuous h) (hh1c : Continuous h1)
    (hodeh : ∀ x ∈ Icc (0 : ℝ) 1, (ν : ℂ) * h2 x + (a * x : ℝ) * h1 x = (lam - μ) * h x)
    (hneuh : h1 0 = 0) (hh0 : h 0 = 1)
    (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hmc : Continuous gm) (hm1c : Continuous gm1)
    (hodem : ∀ x, 1 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = lam * gm x)
    (hmnz : ∀ x, 1 ≤ x → gm x ≠ 0)
    (hmlim : Tendsto (fun x => gm1 x / gm x - rootVm a lam x) atTop (𝓝 0)) :
    g1 1 / g 1 - gm1 1 / gm 1 ≠ 0 ∧
      (1 - ν) * ‖lam‖ ^ 2 / (108 * (a ^ 2 + ‖lam‖) ^ 2) ≤
        ‖(h1 1 / h 1 - g1 1 / g 1) / (g1 1 / g 1 - gm1 1 / gm 1)‖ ∧
      ‖(h1 1 / h 1 - g1 1 / g 1) / (g1 1 / g 1 - gm1 1 / gm 1)‖ ≤
        1536 * (1 - ν) * ‖lam‖ ^ 2 / (a ^ 2 + ‖lam‖) ^ 2 := by
  have hsec96 : -(1 / 96 * ‖lam‖) ≤ lam.re := by
    have : (1 - ν) * ‖lam‖ ≤ 1 * ‖lam‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  exact outer_cout_bounds_sec ha hν0 hν1 hμ0 hμ1 hsec96 hM hg hg1 hgc hg1c hodeg hneug hg0
    hh hh1 hhc hh1c hodeh hneuh hh0 hm hm1 hmc hm1c hodem hmnz hmlim

end ThermoBlowup
