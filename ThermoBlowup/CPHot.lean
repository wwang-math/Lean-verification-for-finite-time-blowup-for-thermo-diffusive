/-
Copyright (c) 2026. All rights reserved.

# The hot continuation of the fuel columns (`centralprojv4:fuelcolumn`)

Beyond the reaction strip the source of a fuel column vanishes, and the column solves
`νu'' = axu' + c₀u` with `c₀ = z - μ + E`, `E ≥ 0`. When `Re z < 0` (the weak circle) the potential
is not accretive at infinity, where `E → 0`; the Gaussian weight is restored by the substitution
`w = e^{-θx²}u`: `w` solves `νw'' = (a - 4νθ)xw' + cw` with
`c = c₀ + (2aθ - 4νθ²)x² - 2νθ`, and `Re c ≥ 0` on `[X, ∞)` as soon as
`(2aθ - 4νθ²)X² ≥ |Re z| + 2νθ` (`θ = |z|/a` suffices). The monotonicity beyond the sources
(`far_norm_antitone`) then gives `|u(x)| ≤ e^{θ(x² - X²)}|u(X)|` (`hot_weighted_antitone`).
-/
import ThermoBlowup.RedThermal
import ThermoBlowup.HermiteBasis

open MeasureTheory Set Filter Topology Real

namespace ThermoBlowup

lemma hasDerivAt_exp_neg_sq (θ x : ℝ) :
    HasDerivAt (fun t : ℝ => ((Real.exp (-(θ * t ^ 2)) : ℝ) : ℂ))
      (((-(2 * θ * x)) * Real.exp (-(θ * x ^ 2)) : ℝ) : ℂ) x := by
  have h1 : HasDerivAt (fun t : ℝ => -(θ * t ^ 2)) (-(2 * θ * x)) x := by
    have := ((hasDerivAt_pow 2 x).const_mul θ).neg
    convert this using 1
    push_cast; ring
  have h2 := h1.exp
  have h3 := h2.ofReal_comp
  convert h3 using 1
  push_cast; ring

set_option maxHeartbeats 1000000 in
/-- **The weighted monotonicity beyond the sources**: if `νu'' = axu' + c₀u` on `[X, ∞)` and
`Re c₀ + (2aθ - 4νθ²)x² - 2νθ ≥ 0` there, with the square integrability of
`u`, `u' - 2θxu` and `(c₀ + (2aθ - 4νθ²)x² - 2νθ)u` against `e^{-ax²/(2ν)}`, then
`|u(x)| ≤ e^{θ(x² - X²)}|u(X)|` for `x ≥ X`. -/
theorem hot_weighted_antitone {a ν θ X : ℝ} (hν : 0 < ν) {u u₁ : ℝ → ℂ} {c₀ : ℝ → ℂ}
    (hu : ∀ x ∈ Ici X, HasDerivAt u (u₁ x) x)
    (hu₁ : ∀ x ∈ Ici X, HasDerivAt u₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * u₁ x + c₀ x * u x)) x)
    (hcre : ∀ x ∈ Ici X, 0 ≤ (c₀ x).re + ((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ))
    (hcc : ContinuousOn c₀ (Ici X))
    (hy2 : IntegrableOn (fun x => Real.exp (-(a * x ^ 2 / (2 * ν))) * ‖u x‖ ^ 2) (Ioi X))
    (hy12 : IntegrableOn (fun x => Real.exp (-(a * x ^ 2 / (2 * ν))) *
      ‖u₁ x - ((2 * θ * x : ℝ) : ℂ) * u x‖ ^ 2) (Ioi X))
    (hcy2 : IntegrableOn (fun x => Real.exp (-(a * x ^ 2 / (2 * ν))) *
      ‖(c₀ x + (((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ : ℝ) : ℂ)) * u x‖ ^ 2) (Ioi X)) :
    ∀ x ∈ Ici X, ‖u x‖ ≤ Real.exp (θ * (x ^ 2 - X ^ 2)) * ‖u X‖ := by
  set g : ℝ → ℝ := fun t => Real.exp (-(θ * t ^ 2)) with hg
  set w : ℝ → ℂ := fun t => (g t : ℂ) * u t with hw
  set w₁ : ℝ → ℂ := fun t => (g t : ℂ) * (u₁ t - ((2 * θ * t : ℝ) : ℂ) * u t) with hw₁
  set c : ℝ → ℂ := fun t => c₀ t + (((2 * a * θ - 4 * ν * θ ^ 2) * t ^ 2 - 2 * ν * θ : ℝ) : ℂ)
    with hc
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hgd : ∀ x, HasDerivAt (fun t => (g t : ℂ)) (((-(2 * θ * x)) * g x : ℝ) : ℂ) x :=
    fun x => hasDerivAt_exp_neg_sq θ x
  have hwd : ∀ x ∈ Ici X, HasDerivAt w (w₁ x) x := by
    intro x hx
    have h := (hgd x).mul (hu x hx)
    refine h.congr_deriv ?_
    simp only [hw₁]
    push_cast
    ring
  have hlin : ∀ x, HasDerivAt (fun t : ℝ => ((2 * θ * t : ℝ) : ℂ)) ((2 * θ : ℝ) : ℂ) x := by
    intro x
    have : HasDerivAt (fun t : ℝ => 2 * θ * t) (2 * θ) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * θ)
    exact this.ofReal_comp
  have hw₁d : ∀ x ∈ Ici X, HasDerivAt w₁
      ((ν : ℂ)⁻¹ * ((((a - 4 * ν * θ) * x : ℝ) : ℂ) * w₁ x + c x * w x)) x := by
    intro x hx
    have h := (hgd x).mul ((hu₁ x hx).sub ((hlin x).mul (hu x hx)))
    refine h.congr_deriv ?_
    simp only [hw₁, hw, hc, Pi.sub_apply, Pi.mul_apply]
    field_simp
    push_cast
    ring
  have hcre' : ∀ x ∈ Ici X, 0 ≤ (c x).re := by
    intro x hx
    simp only [hc, Complex.add_re, Complex.ofReal_re]
    exact hcre x hx
  have hccont : ContinuousOn c (Ici X) := by
    refine hcc.add ?_
    exact (Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_pow 2)).sub
      continuous_const)).continuousOn
  -- the weights agree: `e^{-(a - 4νθ)x²/(2ν)}g(x)² = e^{-ax²/(2ν)}`
  have hwt : ∀ x, Real.exp (-((a - 4 * ν * θ) * x ^ 2 / (2 * ν))) * g x ^ 2 =
      Real.exp (-(a * x ^ 2 / (2 * ν))) := by
    intro x
    simp only [hg]
    rw [show Real.exp (-(θ * x ^ 2)) ^ 2 = Real.exp (-(θ * x ^ 2)) * Real.exp (-(θ * x ^ 2)) from
      sq _, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hnorm : ∀ x (v : ℂ), Real.exp (-((a - 4 * ν * θ) * x ^ 2 / (2 * ν))) * ‖(g x : ℂ) * v‖ ^ 2 =
      Real.exp (-(a * x ^ 2 / (2 * ν))) * ‖v‖ ^ 2 := by
    intro x v
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
      ← mul_assoc, hwt]
  have h1 : IntegrableOn (fun x => Real.exp (-((a - 4 * ν * θ) * x ^ 2 / (2 * ν))) * ‖w x‖ ^ 2)
      (Ioi X) := by
    refine hy2.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [hw]; rw [hnorm]
  have h2 : IntegrableOn (fun x => Real.exp (-((a - 4 * ν * θ) * x ^ 2 / (2 * ν))) * ‖w₁ x‖ ^ 2)
      (Ioi X) := by
    refine hy12.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [hw₁]; rw [hnorm]
  have h3 : IntegrableOn (fun x => Real.exp (-((a - 4 * ν * θ) * x ^ 2 / (2 * ν))) *
      ‖c x * w x‖ ^ 2) (Ioi X) := by
    refine hcy2.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [hw, hc]
    rw [mul_left_comm, hnorm]
  have hanti := far_norm_antitone (a := a - 4 * ν * θ) hν hwd hw₁d hcre' hccont h1 h2 h3
  intro x hx
  have hle := hanti (mem_Ici.mpr le_rfl) hx (mem_Ici.mp hx)
  simp only [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    hg] at hle
  have e1 : Real.exp (θ * (x ^ 2 - X ^ 2)) = Real.exp (-(θ * X ^ 2)) / Real.exp (-(θ * x ^ 2)) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [e1, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hle

/-- **The Mills estimate** `∫_x^∞e^{-ct²} ≤ e^{-cx²}/(2cx)`. -/
theorem mills_tail {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    ∫ t in Ioi x, Real.exp (-c * t ^ 2) ≤ Real.exp (-c * x ^ 2) / (2 * c * x) := by
  have hderiv : ∀ t ∈ Ici x, HasDerivAt (fun t => -Real.exp (-c * t ^ 2) / (2 * c))
      (t * Real.exp (-c * t ^ 2)) t := by
    intro t _
    have h := (((hasDerivAt_pow 2 t).const_mul (-c)).exp).neg.div_const (2 * c)
    convert h using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [eq_div_iff (by positivity)]
    ring
  have hlim : Tendsto (fun t => -Real.exp (-c * t ^ 2) / (2 * c)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -c * t ^ 2) atTop atBot := by
      have := (tendsto_pow_atTop (two_ne_zero (α := ℕ))).const_mul_atTop hc
      exact tendsto_neg_atTop_atBot.comp this |>.congr fun t => by simp [neg_mul]
    have h2 := (Real.tendsto_exp_atBot.comp h1).neg.div_const (2 * c)
    simpa using h2
  have hint : IntegrableOn (fun t => t * Real.exp (-c * t ^ 2)) (Ioi x) :=
    (integrable_mul_exp_neg_mul_sq hc).integrableOn
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  have hcmp : ∫ t in Ioi x, Real.exp (-c * t ^ 2) ≤
      ∫ t in Ioi x, x⁻¹ * (t * Real.exp (-c * t ^ 2)) := by
    refine setIntegral_mono_on (integrable_exp_neg_mul_sq hc).integrableOn
      (hint.const_mul _) measurableSet_Ioi fun t ht => ?_
    have ht' : x < t := ht
    have hE := Real.exp_pos (-c * t ^ 2)
    rw [← mul_assoc]
    have : 1 ≤ x⁻¹ * t := by
      rw [le_inv_mul_iff₀ hx]; linarith
    nlinarith
  rw [integral_const_mul, hval] at hcmp
  calc ∫ t in Ioi x, Real.exp (-c * t ^ 2) ≤ x⁻¹ * (0 - -Real.exp (-c * x ^ 2) / (2 * c)) := hcmp
    _ = Real.exp (-c * x ^ 2) / (2 * c * x) := by field_simp; ring

/-- `(1 + x²)e^{-κx²} ≤ 1 + 1/κ` for `κ > 0`. -/
lemma one_add_sq_mul_exp_neg_le {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    (1 + x ^ 2) * Real.exp (-(κ * x ^ 2)) ≤ 1 + 1 / κ := by
  have h1 : Real.exp (-(κ * x ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ κ * x ^ 2 := by positivity
    linarith)
  have h2 : x ^ 2 * Real.exp (-(κ * x ^ 2)) ≤ 1 / κ := by
    have h := Real.add_one_le_exp (κ * x ^ 2)
    have hp := Real.exp_pos (κ * x ^ 2)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hp hκ]
    nlinarith
  nlinarith [Real.exp_pos (-(κ * x ^ 2))]

set_option maxHeartbeats 2000000 in
/-- **The hot continuation, pointwise**: if the source vanishes on `[X, ∞)`, `0 ≤ E ≤ K_E` there,
`ν < 1`, `θ ≥ 0` and `Re λ + (2aθ - 4νθ²)x² - 2νθ ≥ 0` for `x ≥ X`, then
`|u(x)| ≤ e^{θ(x² - X²)}|u(X)|` for `x ≥ X`. -/
theorem hot_pointwise_bound {a ν θ X KE : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hX : 0 < X) (hθ0 : 0 ≤ θ) (hθa : 8 * θ ≤ a) {u u₁ : ℝ → ℂ} {E : ℝ → ℝ} {lam : ℂ}
    (hu : ∀ x ∈ Ici X, HasDerivAt u (u₁ x) x)
    (hu₁ : ∀ x ∈ Ici X,
      HasDerivAt u₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * u₁ x + (lam + E x) * u x)) x)
    (hEc : ContinuousOn E (Ici X)) (hE0 : ∀ x ∈ Ici X, 0 ≤ E x) (hEK : ∀ x ∈ Ici X, E x ≤ KE)
    (hre : ∀ x ∈ Ici X, 0 ≤ lam.re + ((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ))
    (hu2 : IntegrableOn (fun x => ouW a x * ‖u x‖ ^ 2) (Ioi X))
    (hu12 : IntegrableOn (fun x => ouW a x * ‖u₁ x‖ ^ 2) (Ioi X))
    (hxu2 : IntegrableOn (fun x => ouW a x * ‖(x : ℂ) * u x‖ ^ 2) (Ioi X)) :
    ∀ x ∈ Ici X, ‖u x‖ ≤ Real.exp (θ * (x ^ 2 - X ^ 2)) * ‖u X‖ := by
  have hν : 0 < ν := by linarith
  have hsub : Ioi X ⊆ Ici X := Ioi_subset_Ici_self
  have huc : ContinuousOn u (Ici X) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hu₁c : ContinuousOn u₁ (Ici X) := fun x hx => (hu₁ x hx).continuousAt.continuousWithinAt
  -- the weights
  set κ := a * (1 / ν - 1) / 2 with hκd
  have hκ : 0 < κ := by
    rw [hκd]
    have : 1 < 1 / ν := by rw [lt_div_iff₀ hν]; linarith
    have : 0 < 1 / ν - 1 := by linarith
    positivity
  have hwν : ∀ x, Real.exp (-(a * x ^ 2 / (2 * ν))) = ouW a x * Real.exp (-(κ * x ^ 2)) := by
    intro x; unfold ouW; rw [← Real.exp_add]; congr 1; rw [hκd]; field_simp; ring
  have hwle : ∀ x, Real.exp (-(a * x ^ 2 / (2 * ν))) ≤ ouW a x := by
    intro x; rw [hwν]
    have : Real.exp (-(κ * x ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ κ * x ^ 2 := by positivity
      linarith)
    exact mul_le_of_le_one_right (ouW_pos a x).le this
  -- the integrability of the transformed quantities
  have hm1 : AEStronglyMeasurable (fun x => Real.exp (-(a * x ^ 2 / (2 * ν))) * ‖u x‖ ^ 2)
      (volume.restrict (Ioi X)) :=
    ((Continuous.continuousOn (by fun_prop)).mul ((continuous_norm.comp_continuousOn
      (huc.mono hsub)).pow 2)).aestronglyMeasurable measurableSet_Ioi
  have hy2 : IntegrableOn (fun x => Real.exp (-(a * x ^ 2 / (2 * ν))) * ‖u x‖ ^ 2) (Ioi X) := by
    refine Integrable.mono' hu2 hm1 (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hwle x) (by positivity)
  have hy12 : IntegrableOn (fun x => Real.exp (-(a * x ^ 2 / (2 * ν))) *
      ‖u₁ x - ((2 * θ * x : ℝ) : ℂ) * u x‖ ^ 2) (Ioi X) := by
    have hint : IntegrableOn (fun x => 2 * (ouW a x * ‖u₁ x‖ ^ 2) +
        8 * θ ^ 2 * (ouW a x * ‖(x : ℂ) * u x‖ ^ 2)) (Ioi X) :=
      (hu12.const_mul 2).add (hxu2.const_mul _)
    refine Integrable.mono' hint ?_ (Eventually.of_forall fun x => ?_)
    · exact ((Continuous.continuousOn (by fun_prop)).mul ((continuous_norm.comp_continuousOn
        ((hu₁c.mono hsub).sub ((Continuous.continuousOn (by fun_prop)).mul (huc.mono hsub)))).pow
        2)).aestronglyMeasurable measurableSet_Ioi
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : ‖u₁ x - ((2 * θ * x : ℝ) : ℂ) * u x‖ ^ 2 ≤
          2 * ‖u₁ x‖ ^ 2 + 8 * θ ^ 2 * ‖(x : ℂ) * u x‖ ^ 2 := by
        have e : ‖((2 * θ * x : ℝ) : ℂ) * u x‖ = 2 * θ * ‖(x : ℂ) * u x‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hθ0]
          norm_num; ring
        have h2 := norm_sub_le (u₁ x) (((2 * θ * x : ℝ) : ℂ) * u x)
        rw [e] at h2
        have h3 : 0 ≤ ‖u₁ x - ((2 * θ * x : ℝ) : ℂ) * u x‖ := norm_nonneg _
        nlinarith [sq_nonneg (‖u₁ x‖ - 2 * θ * ‖(x : ℂ) * u x‖), norm_nonneg (u₁ x),
          norm_nonneg ((x : ℂ) * u x)]
      have hw := hwle x
      have hw0 := (Real.exp_pos (-(a * x ^ 2 / (2 * ν)))).le
      calc Real.exp (-(a * x ^ 2 / (2 * ν))) * ‖u₁ x - ((2 * θ * x : ℝ) : ℂ) * u x‖ ^ 2
          ≤ ouW a x * (2 * ‖u₁ x‖ ^ 2 + 8 * θ ^ 2 * ‖(x : ℂ) * u x‖ ^ 2) :=
            mul_le_mul hw h1 (by positivity) (ouW_pos a x).le
        _ = _ := by ring
  set C₁ := ‖lam‖ + KE + 2 * ν * θ + (2 * a * θ + 4 * ν * θ ^ 2) with hC₁d
  have hKE : ∀ x ∈ Ici X, 0 ≤ KE := fun x hx => (hE0 x hx).trans (hEK x hx)
  have hKE0 : 0 ≤ KE := hKE X (mem_Ici.mpr le_rfl)
  have hC₁ : 0 ≤ C₁ := by rw [hC₁d]; positivity
  have hcy2 : IntegrableOn (fun x => Real.exp (-(a * x ^ 2 / (2 * ν))) *
      ‖((lam + E x) + (((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ : ℝ) : ℂ)) * u x‖ ^ 2)
      (Ioi X) := by
    have hint : IntegrableOn (fun x => C₁ ^ 2 * (1 + 1 / κ) *
        (ouW a x * ‖u x‖ ^ 2 + ouW a x * ‖(x : ℂ) * u x‖ ^ 2)) (Ioi X) :=
      (hu2.add hxu2).const_mul _
    have hcfun : ContinuousOn (fun x => Real.exp (-(a * x ^ 2 / (2 * ν))) *
        ‖((lam + E x) + (((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ : ℝ) : ℂ)) * u x‖ ^ 2)
        (Ioi X) := by
      have hA : ContinuousOn (fun x => (lam + (E x : ℂ)) +
          (((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ : ℝ) : ℂ)) (Ioi X) :=
        (continuousOn_const.add (Complex.continuous_ofReal.comp_continuousOn (hEc.mono hsub))).add
          (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun x : ℝ =>
            (2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ)).continuousOn
      exact (Continuous.continuousOn (by fun_prop)).mul ((hA.mul (huc.mono hsub)).norm.pow 2)
    refine Integrable.mono' hint ?_ ?_
    · exact hcfun.aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
      have hxI : x ∈ Ici X := hsub hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hcb : ‖((lam + E x) + (((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ : ℝ) : ℂ))‖ ≤
          C₁ * (1 + x ^ 2) := by
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖lam + (E x : ℂ)‖ ≤ ‖lam‖ + KE := by
          refine (norm_add_le _ _).trans ?_
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hE0 x hxI)]
          linarith [hEK x hxI]
        have h2 : ‖((((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ : ℝ)) : ℂ)‖ ≤
            (2 * a * θ + 4 * ν * θ ^ 2) * x ^ 2 + 2 * ν * θ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_nonneg (by positivity : 0 ≤ 2 * ν * θ)]
          have : |2 * a * θ - 4 * ν * θ ^ 2| ≤ 2 * a * θ + 4 * ν * θ ^ 2 := by
            refine (abs_sub _ _).trans ?_
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          have hx2 := sq_nonneg x
          nlinarith
        have hx2 := sq_nonneg x
        have hA : (2 * a * θ + 4 * ν * θ ^ 2) * x ^ 2 ≤ C₁ * x ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ hx2
          rw [hC₁d]; have := norm_nonneg lam; nlinarith
        have hB : ‖lam‖ + KE + 2 * ν * θ ≤ C₁ := by
          rw [hC₁d]; nlinarith
        calc ‖lam + (E x : ℂ)‖ + ‖((((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ : ℝ)) : ℂ)‖
            ≤ (‖lam‖ + KE) + ((2 * a * θ + 4 * ν * θ ^ 2) * x ^ 2 + 2 * ν * θ) := add_le_add h1 h2
          _ ≤ C₁ * (1 + x ^ 2) := by nlinarith
      have hxu : ‖(x : ℂ) * u x‖ ^ 2 = x ^ 2 * ‖u x‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hfac := one_add_sq_mul_exp_neg_le hκ x
      rw [norm_mul, hwν]
      have hu0 := norm_nonneg (u x)
      have hc0 := norm_nonneg ((lam + E x) +
        (((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ : ℝ) : ℂ))
      have hsq : (‖((lam + E x) + (((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ : ℝ) : ℂ))‖ *
          ‖u x‖) ^ 2 ≤ (C₁ * (1 + x ^ 2)) ^ 2 * ‖u x‖ ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 hcb 2) (sq_nonneg _)
      have hm := (ouW_pos a x).le
      have he := (Real.exp_pos (-(κ * x ^ 2))).le
      calc ouW a x * Real.exp (-(κ * x ^ 2)) *
            (‖((lam + E x) + (((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ : ℝ) : ℂ))‖ *
              ‖u x‖) ^ 2
          ≤ ouW a x * Real.exp (-(κ * x ^ 2)) * ((C₁ * (1 + x ^ 2)) ^ 2 * ‖u x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = C₁ ^ 2 * ((1 + x ^ 2) * Real.exp (-(κ * x ^ 2))) * (ouW a x * (1 + x ^ 2) *
              ‖u x‖ ^ 2) := by ring
        _ ≤ C₁ ^ 2 * (1 + 1 / κ) * (ouW a x * (1 + x ^ 2) * ‖u x‖ ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hfac (sq_nonneg _)
        _ = C₁ ^ 2 * (1 + 1 / κ) * (ouW a x * ‖u x‖ ^ 2 + ouW a x * ‖(x : ℂ) * u x‖ ^ 2) := by
            rw [hxu]; ring
  -- the weighted monotonicity
  exact hot_weighted_antitone (c₀ := fun x => lam + E x) hν hu hu₁
    (fun x hx => by simp only [Complex.add_re, Complex.ofReal_re]; linarith [hre x hx, hE0 x hx])
    (continuousOn_const.add (Complex.continuous_ofReal.comp_continuousOn hEc)) hy2 hy12 hcy2

set_option maxHeartbeats 2000000 in
/-- **The hot continuation in the Gaussian norm**: if the source vanishes on `[X, ∞)`,
`0 ≤ E ≤ K_E` there, `ν < 1`, `0 ≤ θ ≤ a/8` and `Re λ + (2aθ - 4νθ²)x² - 2νθ ≥ 0` for `x ≥ X`, then
`∫_X^∞ m|u|² ≤ (e^{-aX²/4}|u(X)|)²·2/(aX)`. -/
theorem hot_integral_bound {a ν θ X KE : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hX : 0 < X) (hθ0 : 0 ≤ θ) (hθa : 8 * θ ≤ a) {u u₁ : ℝ → ℂ} {E : ℝ → ℝ} {lam : ℂ}
    (hu : ∀ x ∈ Ici X, HasDerivAt u (u₁ x) x)
    (hu₁ : ∀ x ∈ Ici X,
      HasDerivAt u₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * u₁ x + (lam + E x) * u x)) x)
    (hEc : ContinuousOn E (Ici X)) (hE0 : ∀ x ∈ Ici X, 0 ≤ E x) (hEK : ∀ x ∈ Ici X, E x ≤ KE)
    (hre : ∀ x ∈ Ici X, 0 ≤ lam.re + ((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ))
    (hu2 : IntegrableOn (fun x => ouW a x * ‖u x‖ ^ 2) (Ioi X))
    (hu12 : IntegrableOn (fun x => ouW a x * ‖u₁ x‖ ^ 2) (Ioi X))
    (hxu2 : IntegrableOn (fun x => ouW a x * ‖(x : ℂ) * u x‖ ^ 2) (Ioi X)) :
    ∫ x in Ioi X, ouW a x * ‖u x‖ ^ 2 ≤
      (Real.exp (-(a * X ^ 2) / 4) * ‖u X‖) ^ 2 * (2 / (a * X)) := by
  have hsub : Ioi X ⊆ Ici X := Ioi_subset_Ici_self
  have hmono := hot_pointwise_bound ha hν1 hν2 hX hθ0 hθa hu hu₁ hEc hE0 hEK hre hu2 hu12 hxu2
  -- the pointwise Gaussian bound and the Mills estimate
  have hc4 : 0 < a / 4 := by positivity
  have hpt : ∀ x ∈ Ioi X, ouW a x * ‖u x‖ ^ 2 ≤
      ‖u X‖ ^ 2 * Real.exp (-(a * X ^ 2) / 4) * Real.exp (-(a / 4) * x ^ 2) := by
    intro x hx
    have hxX : X ≤ x := (mem_Ioi.mp hx).le
    have h1 := hmono x (hsub hx)
    have h2 : ‖u x‖ ^ 2 ≤ (Real.exp (θ * (x ^ 2 - X ^ 2)) * ‖u X‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : ouW a x * Real.exp (θ * (x ^ 2 - X ^ 2)) ^ 2 ≤
        Real.exp (-(a * X ^ 2) / 4) * Real.exp (-(a / 4) * x ^ 2) := by
      unfold ouW
      rw [show Real.exp (θ * (x ^ 2 - X ^ 2)) ^ 2 = Real.exp (2 * (θ * (x ^ 2 - X ^ 2))) by
        rw [← Real.exp_nat_mul]; norm_num, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hX2 : X ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hX.le hxX 2
      have : 2 * θ * (x ^ 2 - X ^ 2) ≤ a / 4 * (x ^ 2 - X ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      nlinarith
    calc ouW a x * ‖u x‖ ^ 2 ≤ ouW a x * (Real.exp (θ * (x ^ 2 - X ^ 2)) * ‖u X‖) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (ouW_pos a x).le
      _ = (ouW a x * Real.exp (θ * (x ^ 2 - X ^ 2)) ^ 2) * ‖u X‖ ^ 2 := by ring
      _ ≤ (Real.exp (-(a * X ^ 2) / 4) * Real.exp (-(a / 4) * x ^ 2)) * ‖u X‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = _ := by ring
  have hgi : IntegrableOn (fun x => ‖u X‖ ^ 2 * Real.exp (-(a * X ^ 2) / 4) *
      Real.exp (-(a / 4) * x ^ 2)) (Ioi X) :=
    ((integrable_exp_neg_mul_sq hc4).const_mul _).integrableOn
  have hle := setIntegral_mono_on hu2 hgi measurableSet_Ioi hpt
  rw [integral_const_mul] at hle
  have hmills := mills_tail hc4 hX
  calc ∫ x in Ioi X, ouW a x * ‖u x‖ ^ 2
      ≤ ‖u X‖ ^ 2 * Real.exp (-(a * X ^ 2) / 4) * ∫ x in Ioi X, Real.exp (-(a / 4) * x ^ 2) := hle
    _ ≤ ‖u X‖ ^ 2 * Real.exp (-(a * X ^ 2) / 4) *
          (Real.exp (-(a / 4) * X ^ 2) / (2 * (a / 4) * X)) :=
        mul_le_mul_of_nonneg_left hmills (by positivity)
    _ = (Real.exp (-(a * X ^ 2) / 4) * ‖u X‖) ^ 2 * (2 / (a * X)) := by
        rw [show -(a / 4) * X ^ 2 = -(a * X ^ 2) / 4 by ring]
        field_simp
        ring

end ThermoBlowup
