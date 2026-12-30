/-
Copyright (c) 2026. All rights reserved.

# The scalar Kato inequality as a comparison principle (`centralenvv4:hot`)

For a complex solution `U` of `-dU'' + bU' + (κ + is)U = G` (`b, κ, s` real, `κ > 0`) and a real
supersolution `Ω` with `‖G‖ ≤ -dΩ'' + bΩ' + κΩ`, the bounds `‖U‖ ≤ Ω` at the two ends of an
interval propagate to the whole interval (`complex_interval_comparison`). This is the comparison
form of the scalar Kato inequality `[-d∂² + b∂ + κ]|U| ≤ |G|` used in Theorem `centralenvv4:hot`
(with `κ = E + Re λ - μ`, `s = Im λ`): at a positive interior maximum of `‖U‖ - Ω`, the real
part `y = Re(e^{-iθ}U)` (`θ = arg U(x₀)`) touches `‖U‖` from below, the imaginary potential drops
out because `Im(e^{-iθ}U(x₀)) = 0`, and the minimum principle for `Ω + k - y` gives the
contradiction.
-/
import ThermoBlowup.ODEComparison

open Real Set Filter Topology Complex
open scoped ComplexConjugate

namespace ThermoBlowup

/-- The complex operator `-dU'' + bU' + (κ + is)U`. -/
noncomputable def odeOpC (d : ℝ) (b κ s : ℝ → ℝ) (U : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(d : ℂ) * deriv (deriv U) x + (b x : ℂ) * deriv U x + ((κ x : ℂ) + (s x : ℂ) * I) * U x

/-- **The comparison principle for complex solutions** (scalar Kato inequality). -/
theorem complex_interval_comparison {α β d : ℝ} {b κ s Ω : ℝ → ℝ} {U : ℝ → ℂ} {V : Set ℝ}
    (hd : 0 ≤ d) (hV : IsOpen V) (hIV : Icc α β ⊆ V)
    (hU1 : ∀ x ∈ V, DifferentiableAt ℝ U x) (hU2 : ∀ x ∈ Ioo α β, DifferentiableAt ℝ (deriv U) x)
    (hΩ1 : ∀ x ∈ V, DifferentiableAt ℝ Ω x) (hΩ2 : ∀ x ∈ Ioo α β, DifferentiableAt ℝ (deriv Ω) x)
    (hκ : ∀ x ∈ Ioo α β, 0 < κ x)
    (hsuper : ∀ x ∈ Ioo α β, ‖odeOpC d b κ s U x‖ ≤ odeOp d b κ Ω x)
    (hα : ‖U α‖ ≤ Ω α) (hβ : ‖U β‖ ≤ Ω β) : ∀ x ∈ Icc α β, ‖U x‖ ≤ Ω x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x₁, hx₁, hgt⟩ := hcon
  have hcont : ContinuousOn (fun x => ‖U x‖ - Ω x) (Icc α β) := fun x hx =>
    ((hU1 x (hIV hx)).continuousAt.norm.sub (hΩ1 x (hIV hx)).continuousAt).continuousWithinAt
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x₁, hx₁⟩ hcont
  rw [isMaxOn_iff] at hmax
  set k := ‖U x₀‖ - Ω x₀ with hk
  have hkpos : 0 < k := lt_of_lt_of_le (by linarith) (hmax x₁ hx₁)
  have h1 : α < x₀ := lt_of_le_of_ne hx₀.1 (fun h => by
    have : ‖U x₀‖ - Ω x₀ ≤ 0 := by rw [← h]; linarith
    linarith)
  have h2 : x₀ < β := lt_of_le_of_ne hx₀.2 (fun h => by
    have : ‖U x₀‖ - Ω x₀ ≤ 0 := by rw [h]; linarith
    linarith)
  -- the rotation making `U(x₀)` nonnegative
  classical
  set e : ℂ := if U x₀ = 0 then 1 else conj (U x₀) / (‖U x₀‖ : ℂ) with he
  have heU : e * U x₀ = (‖U x₀‖ : ℂ) := by
    by_cases hU0 : U x₀ = 0
    · rw [he, if_pos hU0, hU0, norm_zero]; simp
    · have hnorm0 : (‖U x₀‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hU0).ne'
      rw [he, if_neg hU0, div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow]
      field_simp
      norm_cast
  have hen : ‖e‖ = 1 := by
    by_cases hU0 : U x₀ = 0
    · rw [he, if_pos hU0, norm_one]
    · rw [he, if_neg hU0, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_pos_iff.mpr hU0).ne']
  set y : ℝ → ℝ := fun x => (e * U x).re with hy
  have hyle : ∀ x, y x ≤ ‖U x‖ := fun x => by
    calc y x ≤ ‖e * U x‖ := Complex.re_le_norm _
      _ = ‖U x‖ := by rw [norm_mul, hen, one_mul]
  have hyx₀ : y x₀ = ‖U x₀‖ := by simp only [hy, heU, Complex.ofReal_re]
  -- derivatives of `y`
  have hyd : ∀ x ∈ V, HasDerivAt y (e * deriv U x).re x := by
    intro x hx
    have h := ((hU1 x hx).hasDerivAt.const_mul e)
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h)
  have hyd' : deriv y =ᶠ[𝓝 x₀] fun x => (e * deriv U x).re := by
    filter_upwards [hV.mem_nhds (hIV hx₀)] with x hx
    exact (hyd x hx).deriv
  have hy2 : HasDerivAt (fun x => (e * deriv U x).re) (e * deriv (deriv U) x₀).re x₀ := by
    have h := ((hU2 x₀ ⟨h1, h2⟩).hasDerivAt.const_mul e)
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x₀ h)
  have hyy : deriv (deriv y) x₀ = (e * deriv (deriv U) x₀).re := by
    rw [hyd'.deriv_eq]; exact hy2.deriv
  have hy1 : deriv y x₀ = (e * deriv U x₀).re := (hyd x₀ (hIV hx₀)).deriv
  -- the operator applied to `y` at `x₀`
  have hopy : odeOp d b κ y x₀ = (e * odeOpC d b κ s U x₀).re := by
    unfold odeOp odeOpC
    rw [hyy, hy1]
    have hIm : (e * U x₀).im = 0 := by rw [heU, Complex.ofReal_im]
    simp only [hy, mul_add, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, Complex.add_im, Complex.I_re, Complex.I_im, Complex.mul_im,
      mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one, one_mul]
    simp only [Complex.mul_re, Complex.mul_im] at hIm
    linear_combination (s x₀) * hIm
  have hopy_le : odeOp d b κ y x₀ ≤ odeOp d b κ Ω x₀ := by
    rw [hopy]
    calc (e * odeOpC d b κ s U x₀).re ≤ ‖e * odeOpC d b κ s U x₀‖ := Complex.re_le_norm _
      _ = ‖odeOpC d b κ s U x₀‖ := by rw [norm_mul, hen, one_mul]
      _ ≤ odeOp d b κ Ω x₀ := hsuper x₀ ⟨h1, h2⟩
  -- the minimum of `Z = Ω + k - y` at `x₀`
  set Z : ℝ → ℝ := fun x => Ω x + k - y x with hZ
  have hZ0 : ∀ x ∈ Icc α β, 0 ≤ Z x := by
    intro x hx
    have := hmax x hx
    have := hyle x
    simp only [hZ]; linarith
  have hZx₀ : Z x₀ = 0 := by simp only [hZ, hyx₀, hk]; ring
  have hnhds : Icc α β ∈ 𝓝 x₀ := Icc_mem_nhds h1 h2
  have hloc : IsLocalMin Z x₀ := by
    filter_upwards [hnhds] with x hx
    rw [hZx₀]; exact hZ0 x hx
  have hZcont : ContinuousAt Z x₀ := by
    have hyc : ContinuousAt y x₀ := (hyd x₀ (hIV hx₀)).continuousAt
    exact ((hΩ1 x₀ (hIV hx₀)).continuousAt.add continuousAt_const).sub hyc
  have hZd1 : deriv Z x₀ = 0 := hloc.deriv_eq_zero
  have hZd2 : 0 ≤ deriv (deriv Z) x₀ := deriv_deriv_nonneg_of_isLocalMin hloc hZcont
  -- `𝔏Z(x₀) = 𝔏Ω(x₀) + κk - 𝔏y(x₀)`
  have hyV : ∀ z ∈ V, DifferentiableAt ℝ y z := fun z hz => (hyd z hz).differentiableAt
  have hΩk : ∀ z ∈ V, DifferentiableAt ℝ (fun x => Ω x + k) z := fun z hz =>
    (hΩ1 z hz).add_const k
  have hyy2 : DifferentiableAt ℝ (deriv y) x₀ := by
    have := hy2.differentiableAt
    exact this.congr_of_eventuallyEq hyd'
  have hΩk2 : DifferentiableAt ℝ (deriv (fun x => Ω x + k)) x₀ := by
    have hev : deriv (fun x => Ω x + k) =ᶠ[𝓝 x₀] deriv Ω := by
      filter_upwards [hV.mem_nhds (hIV hx₀)] with z hz
      exact ((hΩ1 z hz).hasDerivAt.add_const k).deriv
    exact (hΩ2 x₀ ⟨h1, h2⟩).congr_of_eventuallyEq hev
  have hopZ := odeOp_sub_smul (d := d) (b := b) (κ := κ) (s := 1) hV (hIV hx₀) hΩk hyV hΩk2 hyy2
  simp only [one_mul] at hopZ
  have hopΩk : odeOp d b κ (fun x => Ω x + k) x₀ = odeOp d b κ Ω x₀ + κ x₀ * k :=
    odeOp_add_const hV (hIV hx₀) hΩ1
  have hZop : odeOp d b κ Z x₀ = odeOp d b κ Ω x₀ + κ x₀ * k - odeOp d b κ y x₀ := by
    rw [← hopΩk, ← hopZ]
  -- at the minimum, `𝔏Z(x₀) = -dZ''(x₀) ≤ 0`
  have hZle : odeOp d b κ Z x₀ ≤ 0 := by
    unfold odeOp
    rw [hZd1, hZx₀]
    nlinarith [mul_nonneg hd hZd2]
  have hκ0 := hκ x₀ ⟨h1, h2⟩
  have := mul_pos hκ0 hkpos
  linarith

/-- **The real-potential case** as a corollary of the real comparison principle: if `s = 0`,
the bound follows from `interval_comparison` applied to every rotation `Re(e^{-iθ}U)`. -/
theorem complex_interval_comparison_real {α β d : ℝ} {b κ Ω : ℝ → ℝ} {U : ℝ → ℂ} {V : Set ℝ}
    (hd : 0 ≤ d) (hV : IsOpen V) (hIV : Icc α β ⊆ V)
    (hU1 : ∀ x ∈ V, DifferentiableAt ℝ U x) (hU2 : ∀ x ∈ Ioo α β, DifferentiableAt ℝ (deriv U) x)
    (hΩ1 : ∀ x ∈ V, DifferentiableAt ℝ Ω x) (hΩ2 : ∀ x ∈ Ioo α β, DifferentiableAt ℝ (deriv Ω) x)
    (hκ : ∀ x ∈ Ioo α β, 0 < κ x)
    (hsuper : ∀ x ∈ Ioo α β, ‖odeOpC d b κ (fun _ => 0) U x‖ ≤ odeOp d b κ Ω x)
    (hα : ‖U α‖ ≤ Ω α) (hβ : ‖U β‖ ≤ Ω β) : ∀ x ∈ Icc α β, ‖U x‖ ≤ Ω x :=
  complex_interval_comparison hd hV hIV hU1 hU2 hΩ1 hΩ2 hκ hsuper hα hβ

end ThermoBlowup
