/-
Copyright (c) 2026. All rights reserved.

# The cold even solutions (Step 1 of the transition reduction, `transv4:theorem`)

On `[0, X]` let `y` solve `νy'' - axy' = (λ + E)y` with `y'(0) = 0`, real `E ≥ 0` and
`Re λ > 0` (for the fuel `λ = z - μ`, `Re z ≥ a/2`). Then (with derivatives only on `(0, X)`,
which is what the Hermite realization provides):
* **the cone property** `Re(y'ȳ) ≥ 0`, and `y` has no zero if `y(0) ≠ 0` (`cone_re_nonneg`),
  from `(e^{-ax²/(2ν)}y'ȳ)' = e^{-ax²/(2ν)}(|y'|² + ν⁻¹(λ + E)|y|²)`;
* **the Riccati comparison**: for two such solutions with potentials `E₁`, `E₂`, the logarithmic
  derivatives `L = y'/y`, `M = Y'/Y` satisfy `ν(L - M)' = E₁ - E₂ + (ax - ν(L + M))(L - M)`
  with `Re(L + M) ≥ 0`, hence `|L(x) - M(x)| ≤ sup|E₁ - E₂|·e^{(1 + 2aX)x/(2ν)}`
  (`riccati_compare`).

These replace the even Riccati bootstrap with the forcing `E/ν` of Step 1: only the sign of
`Re(L + M)` is needed, so no a priori bound on `L` enters.
-/
import ThermoBlowup.RedEnergy

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace ThermoBlowup

section Cone

variable {y y₁ : ℝ → ℂ} {E : ℝ → ℝ} {ν a X : ℝ} {lam : ℂ}

/-- The cone function `W = e^{-ax²/(2ν)} y'ȳ` and its derivative. -/
lemma cone_W_hasDerivAt (hν : 0 < ν) {x : ℝ} (hy : HasDerivAt y (y₁ x) x)
    (hy₁ : HasDerivAt y₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * y₁ x + (lam + E x) * y x)) x) :
    HasDerivAt (fun t => (Real.exp (-(a * t ^ 2 / (2 * ν))) : ℂ) * (y₁ t * conj (y t)))
      ((Real.exp (-(a * x ^ 2 / (2 * ν))) : ℂ) *
        (y₁ x * conj (y₁ x) + (ν : ℂ)⁻¹ * (lam + E x) * (y x * conj (y x)))) x := by
  have he : HasDerivAt (fun t => (Real.exp (-(a * t ^ 2 / (2 * ν))) : ℂ))
      ((Real.exp (-(a * x ^ 2 / (2 * ν))) * (-(a * x / ν)) : ℝ) : ℂ) x := by
    have h1 : HasDerivAt (fun t : ℝ => -(a * t ^ 2 / (2 * ν))) (-(a * x / ν)) x := by
      have := ((hasDerivAt_pow 2 x).const_mul a).div_const (2 * ν) |>.neg
      convert this using 1
      field_simp
      ring
    exact h1.exp.ofReal_comp
  have hc : HasDerivAt (fun t => conj (y t)) (conj (y₁ x)) x := hy.star
  have := he.mul (hy₁.mul hc)
  convert this using 1
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  simp only [Pi.mul_apply]
  push_cast
  field_simp
  ring

/-- **The cone property on `[0, X]`**: `Re(y'ȳ) ≥ 0`, and no zero when `y(0) ≠ 0`. -/
theorem cone_re_nonneg (hν : 0 < ν) (hlam : 0 < lam.re)
    (hy : ∀ x ∈ Ioo 0 X, HasDerivAt y (y₁ x) x)
    (hy₁ : ∀ x ∈ Ioo 0 X,
      HasDerivAt y₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * y₁ x + (lam + E x) * y x)) x)
    (hyc : ContinuousOn y (Icc 0 X)) (hy₁c : ContinuousOn y₁ (Icc 0 X))
    (hEc : ContinuousOn E (Icc 0 X)) (hE : ∀ x ∈ Icc 0 X, 0 ≤ E x) (hneu : y₁ 0 = 0) :
    ∀ x ∈ Icc 0 X, 0 ≤ (y₁ x * conj (y x)).re ∧ (y 0 ≠ 0 → y x ≠ 0) := by
  intro x hx
  set w : ℝ → ℝ := fun t => Real.exp (-(a * t ^ 2 / (2 * ν))) *
    (‖y₁ t‖ ^ 2 + ν⁻¹ * (lam.re + E t) * ‖y t‖ ^ 2) with hwdef
  have hwc : ContinuousOn w (Icc 0 X) := by
    refine ((Real.continuous_exp.comp (by fun_prop)).continuousOn).mul ?_
    exact (hy₁c.norm.pow 2).add ((continuousOn_const.mul (continuousOn_const.add hEc)).mul
      (hyc.norm.pow 2))
  have hw0 : ∀ t ∈ Icc 0 X, 0 ≤ w t := by
    intro t ht
    have := hE t ht
    have : 0 ≤ ν⁻¹ * (lam.re + E t) := mul_nonneg (inv_nonneg.mpr hν.le) (by linarith)
    positivity
  -- `Re W(x) = ∫_0^x w`
  have hWre : (Real.exp (-(a * x ^ 2 / (2 * ν))) * (y₁ x * conj (y x)).re) = ∫ t in (0 : ℝ)..x, w t := by
    have hx0 : 0 ≤ x := hx.1
    set W : ℝ → ℂ := fun t => (Real.exp (-(a * t ^ 2 / (2 * ν))) : ℂ) * (y₁ t * conj (y t))
    have hWd : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t => (W t).re) (w t) t := by
      intro t ht
      have htX : t ∈ Ioo 0 X := ⟨ht.1, ht.2.trans_le hx.2⟩
      have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        (cone_W_hasDerivAt hν (hy t htX) (hy₁ t htX))
      simp only [Function.comp_def, Complex.reCLM_apply] at h
      convert h using 1
      simp only [hwdef]
      rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re,
        Complex.re_mul_ofReal, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
    have hWc : ContinuousOn (fun t => (W t).re) (Icc 0 x) := by
      have h1 : ContinuousOn W (Icc 0 X) := by
        refine ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).continuousOn).mul
          (hy₁c.mul (Complex.continuous_conj.comp_continuousOn hyc))
      exact (Complex.continuous_re.comp_continuousOn h1).mono (Icc_subset_Icc le_rfl hx.2)
    have hint : IntervalIntegrable w volume 0 x :=
      (hwc.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx0
    have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx0 hWc
      (fun t ht => (hWd t ht).hasDerivWithinAt) hint
    rw [this]
    simp only [W, hneu, zero_mul, mul_zero, Complex.zero_re, sub_zero]
    rw [Complex.re_ofReal_mul]
  have hint0 : 0 ≤ ∫ t in (0 : ℝ)..x, w t :=
    intervalIntegral.integral_nonneg hx.1 fun t ht => hw0 t ⟨ht.1, ht.2.trans hx.2⟩
  have hexp : 0 < Real.exp (-(a * x ^ 2 / (2 * ν))) := Real.exp_pos _
  refine ⟨?_, fun hy0 hyx => ?_⟩
  · rw [← hWre] at hint0
    exact nonneg_of_mul_nonneg_right (by linarith) hexp
  · -- `w(0) > 0`, so `∫_0^x w > 0` and `Re W(x) > 0`
    rcases eq_or_lt_of_le hx.1 with hx0 | hx0
    · rw [← hx0] at hyx; exact hy0 hyx
    have hw00 : 0 < w 0 := by
      simp only [hwdef, hneu, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add]
      have hc : 0 < ν⁻¹ * (lam.re + E 0) :=
        mul_pos (inv_pos.mpr hν) (by linarith [hE 0 ⟨le_rfl, hx.1.trans hx.2⟩])
      have : 0 < ‖y 0‖ ^ 2 := by positivity
      positivity
    have hcont : ContinuousWithinAt w (Icc 0 x) 0 :=
      (hwc.mono (Icc_subset_Icc le_rfl hx.2)) 0 ⟨le_rfl, hx.1⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hcont (Ioi_mem_nhds hw00))
    set δ := min x (ε / 2) with hδ
    have hδ0 : 0 < δ := lt_min hx0 (by linarith)
    have hδx : δ ≤ x := min_le_left _ _
    have hpos : ∀ t ∈ Ioo 0 δ, 0 < w t := by
      intro t ht
      have := hball ⟨?_, ⟨ht.1.le, ht.2.le.trans hδx⟩⟩
      · exact this
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
        linarith [ht.2, min_le_right x (ε / 2)]
    have hI1 : 0 < ∫ t in (0 : ℝ)..δ, w t :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        ((hwc.mono (Icc_subset_Icc le_rfl (hδx.trans hx.2))).intervalIntegrable_of_Icc hδ0.le)
        hpos hδ0
    have hI2 : 0 ≤ ∫ t in δ..x, w t :=
      intervalIntegral.integral_nonneg hδx fun t ht => hw0 t ⟨hδ0.le.trans ht.1, ht.2.trans hx.2⟩
    have hsplit : ∫ t in (0 : ℝ)..x, w t = (∫ t in (0 : ℝ)..δ, w t) + ∫ t in δ..x, w t :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hwc.mono (Icc_subset_Icc le_rfl (hδx.trans hx.2))).intervalIntegrable_of_Icc hδ0.le)
        ((hwc.mono (Icc_subset_Icc hδ0.le hx.2)).intervalIntegrable_of_Icc hδx)).symm
    rw [← hWre, hyx, map_zero, mul_zero, Complex.zero_re, mul_zero] at hsplit
    linarith

/-- **The Riccati comparison of two cold solutions**: with potentials `E₁, E₂ ≥ 0`,
`|L(x) - M(x)| ≤ sup|E₁ - E₂| e^{(1 + 2aX)x/(2ν)}` for the logarithmic derivatives. -/
theorem riccati_compare (hν : 0 < ν) (ha : 0 ≤ a) (hX : 0 ≤ X) (hlam : 0 < lam.re) {Y Y₁ : ℝ → ℂ}
    {E₂ : ℝ → ℝ} {e : ℝ}
    (hy : ∀ x ∈ Ioo 0 X, HasDerivAt y (y₁ x) x)
    (hy₁ : ∀ x ∈ Ioo 0 X,
      HasDerivAt y₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * y₁ x + (lam + E x) * y x)) x)
    (hyc : ContinuousOn y (Icc 0 X)) (hy₁c : ContinuousOn y₁ (Icc 0 X))
    (hEc : ContinuousOn E (Icc 0 X)) (hE : ∀ x ∈ Icc 0 X, 0 ≤ E x) (hneu : y₁ 0 = 0)
    (hY : ∀ x ∈ Ioo 0 X, HasDerivAt Y (Y₁ x) x)
    (hY₁ : ∀ x ∈ Ioo 0 X,
      HasDerivAt Y₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * Y₁ x + (lam + E₂ x) * Y x)) x)
    (hYc : ContinuousOn Y (Icc 0 X)) (hY₁c : ContinuousOn Y₁ (Icc 0 X))
    (hE₂c : ContinuousOn E₂ (Icc 0 X)) (hE₂ : ∀ x ∈ Icc 0 X, 0 ≤ E₂ x) (hneu₂ : Y₁ 0 = 0)
    (hy0 : y 0 ≠ 0) (hY0 : Y 0 ≠ 0) (he : ∀ x ∈ Icc 0 X, |E x - E₂ x| ≤ e) :
    ∀ x ∈ Icc 0 X, ‖y₁ x / y x - Y₁ x / Y x‖ ≤ e * Real.exp ((1 + 2 * a * X) * x / (2 * ν)) := by
  have hc1 := cone_re_nonneg hν hlam hy hy₁ hyc hy₁c hEc hE hneu
  have hc2 := cone_re_nonneg hν hlam hY hY₁ hYc hY₁c hE₂c hE₂ hneu₂
  have hyne : ∀ x ∈ Icc 0 X, y x ≠ 0 := fun x hx => (hc1 x hx).2 hy0
  have hYne : ∀ x ∈ Icc 0 X, Y x ≠ 0 := fun x hx => (hc2 x hx).2 hY0
  -- `Re L ≥ 0`, `Re M ≥ 0`
  have hreL : ∀ x ∈ Icc 0 X, 0 ≤ (y₁ x / y x).re := by
    intro x hx
    have h := (hc1 x hx).1
    have hne := hyne x hx
    have : y₁ x / y x = (y₁ x * conj (y x)) / ((‖y x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      have hc : conj (y x) ≠ 0 := (map_ne_zero _).mpr hne
      field_simp
    rw [this, Complex.div_ofReal_re]
    exact div_nonneg h (sq_nonneg _)
  have hreM : ∀ x ∈ Icc 0 X, 0 ≤ (Y₁ x / Y x).re := by
    intro x hx
    have h := (hc2 x hx).1
    have hne := hYne x hx
    have : Y₁ x / Y x = (Y₁ x * conj (Y x)) / ((‖Y x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      have hc : conj (Y x) ≠ 0 := (map_ne_zero _).mpr hne
      field_simp
    rw [this, Complex.div_ofReal_re]
    exact div_nonneg h (sq_nonneg _)
  -- the difference `D = L - M` and `R = |D|²`
  set D : ℝ → ℂ := fun x => y₁ x / y x - Y₁ x / Y x with hD
  have hDd : ∀ x ∈ Ioo 0 X, HasDerivAt D ((ν : ℂ)⁻¹ * ((E x - E₂ x : ℝ) : ℂ) +
      ((((a * x / ν) : ℝ) : ℂ) - (y₁ x / y x + Y₁ x / Y x)) * D x) x := by
    intro x hx
    have hxI : x ∈ Icc 0 X := Ioo_subset_Icc_self hx
    have h1 := (hy₁ x hx).div (hy x hx) (hyne x hxI)
    have h2 := (hY₁ x hx).div (hY x hx) (hYne x hxI)
    refine (h1.sub h2).congr_deriv ?_
    have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
    have hyx := hyne x hxI
    have hYx := hYne x hxI
    simp only [hD]
    push_cast
    field_simp
    ring
  set K := (1 + 2 * a * X) / ν with hK
  have hK0 : 0 < K := div_pos (by nlinarith [mul_nonneg ha hX]) hν
  set R : ℝ → ℝ := fun x => ‖D x‖ ^ 2 with hR
  have hRd : ∀ x ∈ Ioo 0 X, HasDerivAt R (2 * (conj (D x) *
      ((ν : ℂ)⁻¹ * ((E x - E₂ x : ℝ) : ℂ) +
        ((((a * x / ν) : ℝ) : ℂ) - (y₁ x / y x + Y₁ x / Y x)) * D x)).re) x := by
    intro x hx
    have h := hDd x hx
    have hn : HasDerivAt (fun t => D t * conj (D t)) (_ * conj (D x) + D x * conj _) x :=
      h.mul h.star
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hn
    simp only [Function.comp_def, Complex.reCLM_apply] at hre
    refine hre.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
    · exact Eventually.of_forall fun t => by
        simp only [hR]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    · have key : ∀ D W : ℂ, (W * conj D + D * conj W).re = 2 * (conj D * W).re := by
        intro D W
        simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      exact key _ _
  -- the bound `R' ≤ KR + e²/ν`
  have hRbound : ∀ x ∈ Ioo 0 X, 2 * (conj (D x) *
      ((ν : ℂ)⁻¹ * ((E x - E₂ x : ℝ) : ℂ) +
        ((((a * x / ν) : ℝ) : ℂ) - (y₁ x / y x + Y₁ x / Y x)) * D x)).re ≤ K * R x + e ^ 2 / ν := by
    intro x hx
    have hxI : x ∈ Icc 0 X := Ioo_subset_Icc_self hx
    have hEx := he x hxI
    rw [mul_add, Complex.add_re]
    have t1 : (conj (D x) * ((ν : ℂ)⁻¹ * ((E x - E₂ x : ℝ) : ℂ))).re ≤ ν⁻¹ * (‖D x‖ * e) := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hν, Complex.norm_real, Real.norm_eq_abs]
      have := mul_le_mul_of_nonneg_left hEx (norm_nonneg (D x))
      have hν0 : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν.le
      nlinarith [mul_le_mul_of_nonneg_left this hν0]
    have t2 : (conj (D x) * (((((a * x / ν) : ℝ) : ℂ) - (y₁ x / y x + Y₁ x / Y x)) * D x)).re ≤
        a * X / ν * ‖D x‖ ^ 2 := by
      have e1 : conj (D x) * (((((a * x / ν) : ℝ) : ℂ) - (y₁ x / y x + Y₁ x / Y x)) * D x) =
          ((((a * x / ν) : ℝ) : ℂ) - (y₁ x / y x + Y₁ x / Y x)) * ((‖D x‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; ring
      rw [e1, Complex.re_mul_ofReal, Complex.sub_re, Complex.ofReal_re, Complex.add_re]
      have hL := hreL x hxI
      have hM := hreM x hxI
      have hax : a * x / ν ≤ a * X / ν :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2.le ha) hν.le
      have hsq : 0 ≤ ‖D x‖ ^ 2 := sq_nonneg _
      nlinarith
    have t3 : 2 * (ν⁻¹ * (‖D x‖ * e)) ≤ ν⁻¹ * (‖D x‖ ^ 2 + e ^ 2) := by
      have : 2 * (‖D x‖ * e) ≤ ‖D x‖ ^ 2 + e ^ 2 := by nlinarith [sq_nonneg (‖D x‖ - e)]
      nlinarith [inv_nonneg.mpr hν.le]
    have hKR : K * R x = (1 + 2 * a * X) / ν * ‖D x‖ ^ 2 := rfl
    rw [hKR]
    have : (1 + 2 * a * X) / ν * ‖D x‖ ^ 2 + e ^ 2 / ν =
        ν⁻¹ * (‖D x‖ ^ 2 + e ^ 2) + 2 * (a * X / ν * ‖D x‖ ^ 2) := by
      field_simp; ring
    rw [this]
    linarith
  -- Grönwall through `Ψ = e^{-Kx}(R + ε/K)`
  set ε := e ^ 2 / ν with hε
  set Ψ : ℝ → ℝ := fun x => Real.exp (-K * x) * (R x + ε / K) with hΨ
  have hDc : ContinuousOn D (Icc 0 X) := by
    refine (hy₁c.div hyc hyne).sub (hY₁c.div hYc hYne)
  have hRc : ContinuousOn R (Icc 0 X) := hDc.norm.pow 2
  have hΨc : ContinuousOn Ψ (Icc 0 X) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hRc.add continuousOn_const)
  have hanti : AntitoneOn Ψ (Icc 0 X) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 X) hΨc
    · intro x hx
      rw [interior_Icc] at hx
      have he' : HasDerivAt (fun x => Real.exp (-K * x)) (Real.exp (-K * x) * (-K)) x := by
        have := ((hasDerivAt_id x).const_mul (-K)).exp
        simpa using this
      exact (he'.mul ((hRd x hx).add_const (ε / K))).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hb := hRbound x hx
      have hE0 : 0 < Real.exp (-K * x) := Real.exp_pos _
      have : Real.exp (-K * x) * (-K) * (R x + ε / K) +
          Real.exp (-K * x) * (2 * (conj (D x) * ((ν : ℂ)⁻¹ * ((E x - E₂ x : ℝ) : ℂ) +
            ((((a * x / ν) : ℝ) : ℂ) - (y₁ x / y x + Y₁ x / Y x)) * D x)).re) =
          Real.exp (-K * x) * (2 * (conj (D x) * ((ν : ℂ)⁻¹ * ((E x - E₂ x : ℝ) : ℂ) +
            ((((a * x / ν) : ℝ) : ℂ) - (y₁ x / y x + Y₁ x / Y x)) * D x)).re - (K * R x + ε)) := by
        field_simp; ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos hE0.le (by linarith)
  intro x hx
  have h0 : Ψ 0 = ε / K := by
    simp only [hΨ, hR, hD, hneu, hneu₂, zero_div, sub_zero, norm_zero, mul_zero, Real.exp_zero,
      one_mul]
    norm_num
  have hle := hanti ⟨le_rfl, hX⟩ hx hx.1
  rw [h0] at hle
  simp only [hΨ] at hle
  have hEpos : 0 < Real.exp (-K * x) := Real.exp_pos _
  have hRle : R x ≤ ε / K * Real.exp (K * x) := by
    have h1 : Real.exp (-K * x) * Real.exp (K * x) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have h2 : R x + ε / K ≤ ε / K * Real.exp (K * x) := by
      have := mul_le_mul_of_nonneg_left hle (Real.exp_pos (K * x)).le
      rw [← mul_assoc, mul_comm (Real.exp (K * x)), h1, one_mul] at this
      linarith
    have : 0 ≤ ε / K := div_nonneg (div_nonneg (sq_nonneg e) hν.le) hK0.le
    linarith
  have hεK : ε / K ≤ e ^ 2 := by
    rw [hε, hK, div_div_div_cancel_right₀ hν.ne']
    rw [div_le_iff₀ (by nlinarith [hX] : (0 : ℝ) < 1 + 2 * a * X)]
    nlinarith [sq_nonneg e, mul_nonneg ha hX]
  have hRle' : ‖D x‖ ^ 2 ≤ (e * Real.exp ((1 + 2 * a * X) * x / (2 * ν))) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * ((1 + 2 * a * X) * x / (2 * ν)) = K * x := by
      rw [hK]; push_cast; field_simp
    rw [this]
    calc ‖D x‖ ^ 2 = R x := rfl
      _ ≤ ε / K * Real.exp (K * x) := hRle
      _ ≤ e ^ 2 * Real.exp (K * x) := mul_le_mul_of_nonneg_right hεK (Real.exp_pos _).le
  have he0 : 0 ≤ e := (abs_nonneg _).trans (he 0 ⟨le_rfl, hX⟩)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hRle'

/-- `|y|` is nondecreasing on `[0, X]` (from `Re(y'ȳ) ≥ 0`). -/
theorem cone_norm_mono (hν : 0 < ν) (hlam : 0 < lam.re)
    (hy : ∀ x ∈ Ioo 0 X, HasDerivAt y (y₁ x) x)
    (hy₁ : ∀ x ∈ Ioo 0 X,
      HasDerivAt y₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * y₁ x + (lam + E x) * y x)) x)
    (hyc : ContinuousOn y (Icc 0 X)) (hy₁c : ContinuousOn y₁ (Icc 0 X))
    (hEc : ContinuousOn E (Icc 0 X)) (hE : ∀ x ∈ Icc 0 X, 0 ≤ E x) (hneu : y₁ 0 = 0) :
    MonotoneOn (fun x => ‖y x‖) (Icc 0 X) := by
  have hc := cone_re_nonneg hν hlam hy hy₁ hyc hy₁c hEc hE hneu
  have hsq : MonotoneOn (fun x => ‖y x‖ ^ 2) (Icc 0 X) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 X) (hyc.norm.pow 2)
    · intro x hx
      rw [interior_Icc] at hx
      have hn : HasDerivAt (fun t => y t * conj (y t)) (y₁ x * conj (y x) + y x * conj (y₁ x)) x :=
        (hy x hx).mul (hy x hx).star
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hn
      simp only [Function.comp_def, Complex.reCLM_apply] at hre
      refine (hre.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).hasDerivWithinAt
      simp only [Pi.pow_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    · intro x hx
      rw [interior_Icc] at hx
      have h := (hc x (Ioo_subset_Icc_self hx)).1
      have : (y₁ x * conj (y x) + y x * conj (y₁ x)).re = 2 * (y₁ x * conj (y x)).re := by
        simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [this]; linarith
  intro x hx x' hx' hxx'
  have := hsq hx hx' hxx'
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

/-- **The cold Robin condition** (Step 1 of the transition reduction): if `y` solves the cold
equation with a small potential `0 ≤ E ≤ ε` and `H` the free one (`E = 0`, `H(0) ≠ 0`), both with
`y'(0) = H'(0) = 0`, then `H(X) ≠ 0` and
`|y'(X) - (H'(X)/H(X)) y(X)| ≤ ν⁻¹ X e^{aX²/(2ν)} ε |y(X)|`, through the Wronskian
`(e^{-ax²/(2ν)}(yH' - y'H))' = -ν⁻¹e^{-ax²/(2ν)}EyH` and the monotonicity of `|y|`, `|H|`. -/
theorem cold_robin (hν : 0 < ν) (ha : 0 ≤ a) (hX : 0 ≤ X) (hlam : 0 < lam.re) {H H₁ : ℝ → ℂ}
    {ε : ℝ}
    (hy : ∀ x ∈ Ioo 0 X, HasDerivAt y (y₁ x) x)
    (hy₁ : ∀ x ∈ Ioo 0 X,
      HasDerivAt y₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * y₁ x + (lam + E x) * y x)) x)
    (hyc : ContinuousOn y (Icc 0 X)) (hy₁c : ContinuousOn y₁ (Icc 0 X))
    (hEc : ContinuousOn E (Icc 0 X)) (hE : ∀ x ∈ Icc 0 X, 0 ≤ E x) (hEε : ∀ x ∈ Icc 0 X, E x ≤ ε)
    (hneu : y₁ 0 = 0)
    (hH : ∀ x ∈ Ioo 0 X, HasDerivAt H (H₁ x) x)
    (hH₁ : ∀ x ∈ Ioo 0 X,
      HasDerivAt H₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * H₁ x + (lam + ((0 : ℝ) : ℂ)) * H x)) x)
    (hHc : ContinuousOn H (Icc 0 X)) (hH₁c : ContinuousOn H₁ (Icc 0 X)) (hneuH : H₁ 0 = 0)
    (hH0 : H 0 ≠ 0) :
    H X ≠ 0 ∧ ‖y₁ X - H₁ X / H X * y X‖ ≤
      ν⁻¹ * X * Real.exp (a * X ^ 2 / (2 * ν)) * ε * ‖y X‖ := by
  have h0c : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 X) := continuousOn_const
  have h00 : ∀ x ∈ Icc 0 X, (0 : ℝ) ≤ (fun _ : ℝ => (0 : ℝ)) x := fun _ _ => le_rfl
  have hconeH := cone_re_nonneg (E := fun _ => (0 : ℝ)) hν hlam hH hH₁ hHc hH₁c h0c h00 hneuH
  have hHX : H X ≠ 0 := (hconeH X ⟨hX, le_rfl⟩).2 hH0
  refine ⟨hHX, ?_⟩
  have hmy := cone_norm_mono hν hlam hy hy₁ hyc hy₁c hEc hE hneu
  have hmH := cone_norm_mono (E := fun _ => (0 : ℝ)) hν hlam hH hH₁ hHc hH₁c h0c h00 hneuH
  -- the weighted Wronskian `Ω = e^{-ax²/(2ν)}(yH' - y'H)`
  set Ω : ℝ → ℂ := fun x => (Real.exp (-(a * x ^ 2 / (2 * ν))) : ℂ) * (y x * H₁ x - y₁ x * H x)
    with hΩ
  set Ω' : ℝ → ℂ := fun x => -((ν : ℂ)⁻¹ * (Real.exp (-(a * x ^ 2 / (2 * ν))) : ℂ) *
    ((E x : ℂ) * y x * H x)) with hΩ'
  have hΩd : ∀ x ∈ Ioo 0 X, HasDerivAt Ω (Ω' x) x := by
    intro x hx
    have he : HasDerivAt (fun t => (Real.exp (-(a * t ^ 2 / (2 * ν))) : ℂ))
        ((Real.exp (-(a * x ^ 2 / (2 * ν))) * (-(a * x / ν)) : ℝ) : ℂ) x := by
      have h1 : HasDerivAt (fun t : ℝ => -(a * t ^ 2 / (2 * ν))) (-(a * x / ν)) x := by
        have := ((hasDerivAt_pow 2 x).const_mul a).div_const (2 * ν) |>.neg
        convert this using 1
        field_simp
        ring
      exact h1.exp.ofReal_comp
    have := he.mul (((hy x hx).mul (hH₁ x hx)).sub ((hy₁ x hx).mul (hH x hx)))
    refine this.congr_deriv ?_
    have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
    simp only [hΩ', Pi.mul_apply, Pi.sub_apply]
    push_cast
    field_simp
    ring
  have hΩc : ContinuousOn Ω (Icc 0 X) :=
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).continuousOn).mul
      ((hyc.mul hH₁c).sub (hy₁c.mul hHc))
  have hΩ'c : ContinuousOn Ω' (Icc 0 X) := by
    refine ContinuousOn.neg ?_
    refine (continuousOn_const.mul
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).continuousOn)).mul
      (((Complex.continuous_ofReal.comp_continuousOn hEc).mul hyc).mul hHc)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hX hΩc
    (fun x hx => (hΩd x hx).hasDerivWithinAt) (hΩ'c.intervalIntegrable_of_Icc hX)
  have hΩ0 : Ω 0 = 0 := by simp [hΩ, hneu, hneuH]
  rw [hΩ0, sub_zero] at hFTC
  -- `|Ω(X)| ≤ ν⁻¹ X ε |y(X)||H(X)|`
  have hbound : ‖Ω X‖ ≤ ν⁻¹ * X * ε * (‖y X‖ * ‖H X‖) := by
    rw [← hFTC]
    have hε0 : 0 ≤ ε := (hE 0 ⟨le_rfl, hX⟩).trans (hEε 0 ⟨le_rfl, hX⟩)
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := X)
      (C := ν⁻¹ * ε * (‖y X‖ * ‖H X‖)) (f := Ω') ?_
    · rw [sub_zero, abs_of_nonneg hX] at this
      calc _ ≤ ν⁻¹ * ε * (‖y X‖ * ‖H X‖) * X := this
        _ = _ := by ring
    · intro x hx
      rw [uIoc_of_le hX] at hx
      have hxI : x ∈ Icc 0 X := ⟨hx.1.le, hx.2⟩
      simp only [hΩ', norm_neg, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hν, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hE x hxI)]
      have h1 : Real.exp (-(a * x ^ 2 / (2 * ν))) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have : 0 ≤ a * x ^ 2 / (2 * ν) := by positivity
        linarith
      have h2 := hmy ⟨hx.1.le, hx.2⟩ ⟨hX, le_rfl⟩ hx.2
      have h3 := hmH ⟨hx.1.le, hx.2⟩ ⟨hX, le_rfl⟩ hx.2
      simp only at h2 h3
      have hEx := hEε x hxI
      have hν0 : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν.le
      have hp : E x * ‖y x‖ * ‖H x‖ ≤ ε * ‖y X‖ * ‖H X‖ := by
        have := hE x hxI
        gcongr
      calc ν⁻¹ * Real.exp (-(a * x ^ 2 / (2 * ν))) * (E x * ‖y x‖ * ‖H x‖)
          ≤ ν⁻¹ * 1 * (ε * ‖y X‖ * ‖H X‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hν0) hp
              (mul_nonneg (mul_nonneg (hE x hxI) (norm_nonneg _)) (norm_nonneg _)) (by positivity)
        _ = _ := by ring
  -- conclude
  have hW : y₁ X - H₁ X / H X * y X = -(y X * H₁ X - y₁ X * H X) / H X := by
    field_simp; ring
  rw [hW, norm_div, norm_neg]
  have hΩX : y X * H₁ X - y₁ X * H X = (Real.exp (a * X ^ 2 / (2 * ν)) : ℂ) * Ω X := by
    simp only [hΩ]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    simp
  rw [hΩX, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hHpos : 0 < ‖H X‖ := norm_pos_iff.mpr hHX
  rw [div_le_iff₀ hHpos]
  calc Real.exp (a * X ^ 2 / (2 * ν)) * ‖Ω X‖
      ≤ Real.exp (a * X ^ 2 / (2 * ν)) * (ν⁻¹ * X * ε * (‖y X‖ * ‖H X‖)) :=
        mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = _ := by ring

end Cone

end ThermoBlowup
