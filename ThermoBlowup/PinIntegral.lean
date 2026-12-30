/-
Copyright (c) 2026. All rights reserved.

# Differentiating the pin under the integral (`pinparamv4:row`)

For a `C¹` kernel `ω` with bounded derivative and a parameter-dependent scale `P_b` that is
differentiable with bounded derivative near `s`, the raw pin
`ℓ_raw(t) = ∫_α^β ω(c₀ + P_b(t)(x - 1))U(x)dx` on a fixed compact interval is differentiable at `s`
with `ℓ̇_raw = ∫_α^β (Ṗ_b/P_b)(ζ - c₀)ω'(ζ)U(x)dx`, `ζ = c₀ + P_b(s)(x - 1)` (equation
`pinparamv4:exact`; `pin_raw_deriv`, by dominated differentiation under the integral). Combined
with `pin_normalized_deriv` this gives the derivative of the normalized pin
(`pin_normalized_integral_deriv`).
-/
import ThermoBlowup.WeakGauge

open Real MeasureTheory Set Filter Topology
open scoped Interval

namespace ThermoBlowup

/-- **Equation `pinparamv4:exact`.** Differentiation of the raw pin under the integral. -/
theorem pin_raw_deriv {ω ω' Pb Pbd U : ℝ → ℝ} {c₀ s α β ε Cω CP : ℝ} (hε : 0 < ε)
    (hω : ∀ ζ, HasDerivAt ω (ω' ζ) ζ) (hω'c : Continuous ω') (hω'b : ∀ ζ, |ω' ζ| ≤ Cω)
    (hP : ∀ t ∈ Metric.ball s ε, HasDerivAt Pb (Pbd t) t)
    (hPb : ∀ t ∈ Metric.ball s ε, |Pbd t| ≤ CP) (hU : IntervalIntegrable U volume α β)
    (hP0 : Pb s ≠ 0) :
    HasDerivAt (fun t => ∫ x in α..β, ω (c₀ + Pb t * (x - 1)) * U x)
      (∫ x in α..β, Pbd s / Pb s * ((c₀ + Pb s * (x - 1)) - c₀) * ω' (c₀ + Pb s * (x - 1)) *
        U x) s := by
  have hωc : Continuous ω := continuous_iff_continuousAt.2 fun ζ => (hω ζ).continuousAt
  set F : ℝ → ℝ → ℝ := fun t x => ω (c₀ + Pb t * (x - 1)) * U x with hF
  set F' : ℝ → ℝ → ℝ := fun t x => Pbd t * (x - 1) * ω' (c₀ + Pb t * (x - 1)) * U x with hF'
  set Kx := max |α - 1| |β - 1| with hKx
  have hUm : AEStronglyMeasurable U (volume.restrict (Ι α β)) := hU.def'.aestronglyMeasurable
  have hball : Metric.ball s ε ∈ 𝓝 s := Metric.ball_mem_nhds s hε
  have hPc : ContinuousAt Pb s := (hP s (Metric.mem_ball_self hε)).continuousAt
  -- measurability of the kernels in `x` for fixed `t`
  have hmeasF : ∀ t, AEStronglyMeasurable (F t) (volume.restrict (Ι α β)) := fun t =>
    ((hωc.comp (by fun_prop : Continuous fun x : ℝ => c₀ + Pb t * (x - 1))).aestronglyMeasurable).mul
      hUm
  have hmeasF' : AEStronglyMeasurable (F' s) (volume.restrict (Ι α β)) :=
    (((continuous_const.mul (continuous_id.sub continuous_const)).mul
      (hω'c.comp (by fun_prop : Continuous fun x : ℝ => c₀ + Pb s * (x - 1)))).aestronglyMeasurable).mul
      hUm
  have hint : IntervalIntegrable (F s) volume α β := by
    have hb : ContinuousOn (fun x => ω (c₀ + Pb s * (x - 1))) (uIcc α β) :=
      (hωc.comp (by fun_prop : Continuous fun x : ℝ => c₀ + Pb s * (x - 1))).continuousOn
    exact hU.continuousOn_mul hb
  have hbound_int : IntervalIntegrable (fun x => CP * Kx * Cω * |U x|) volume α β :=
    hU.abs.const_mul _
  have hbd : ∀ᵐ x ∂volume, x ∈ Ι α β → ∀ t ∈ Metric.ball s ε, ‖F' t x‖ ≤ CP * Kx * Cω * |U x| := by
    filter_upwards with x hx t ht
    have hx1 : |x - 1| ≤ Kx := by
      rcases le_total α β with h | h
      · rw [uIoc_of_le h] at hx
        rcases le_total 0 (x - 1) with h' | h'
        · rw [abs_of_nonneg h']
          exact le_trans (by rw [abs_of_nonneg (by linarith [hx.2])]; linarith [hx.2])
            (le_max_right _ _)
        · rw [abs_of_nonpos h']
          exact le_trans (by rw [abs_of_nonpos (by linarith [hx.1])]; linarith [hx.1])
            (le_max_left _ _)
      · rw [uIoc_of_ge h] at hx
        rcases le_total 0 (x - 1) with h' | h'
        · rw [abs_of_nonneg h']
          exact le_trans (by rw [abs_of_nonneg (by linarith [hx.2])]; linarith [hx.2])
            (le_max_left _ _)
        · rw [abs_of_nonpos h']
          exact le_trans (by rw [abs_of_nonpos (by linarith [hx.1])]; linarith [hx.1])
            (le_max_right _ _)
    rw [hF', Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have h1 := hPb t ht
    have h2 := hω'b (c₀ + Pb t * (x - 1))
    have hCP : 0 ≤ CP := (abs_nonneg _).trans h1
    have hCω : 0 ≤ Cω := (abs_nonneg _).trans h2
    have hK0 : 0 ≤ Kx := (abs_nonneg _).trans hx1
    gcongr
  have hdiff : ∀ᵐ x ∂volume, x ∈ Ι α β → ∀ t ∈ Metric.ball s ε,
      HasDerivAt (fun t => F t x) (F' t x) t := by
    filter_upwards with x _ t ht
    have h1 : HasDerivAt (fun t => c₀ + Pb t * (x - 1)) (Pbd t * (x - 1)) t :=
      ((hP t ht).mul_const (x - 1)).const_add c₀
    have h2 := (HasDerivAt.comp (h₂ := ω) (h := fun t => c₀ + Pb t * (x - 1)) t
      (hω (c₀ + Pb t * (x - 1))) h1).mul_const (U x)
    simp only [Function.comp_def] at h2
    simp only [hF, hF']
    convert h2 using 1
    ring
  obtain ⟨-, hd⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := s) (bound := fun x => CP * Kx * Cω * |U x|) hball
    (Eventually.of_forall hmeasF) hint hmeasF' hbd hbound_int hdiff
  convert hd using 1
  apply intervalIntegral.integral_congr
  intro x _
  simp only [hF']
  field_simp
  ring

/-- **Equation `pinparamv4:normalized`** for the integral pin: `ℓ = j⁻¹ℓ_raw` has derivative
`j⁻¹ℓ̇_raw - j⁻¹j̇ℓ` with `ℓ̇_raw` given by `pin_raw_deriv`. -/
theorem pin_normalized_integral_deriv {ω ω' Pb Pbd U j : ℝ → ℝ} {c₀ s α β ε Cω CP jd : ℝ}
    (hε : 0 < ε) (hω : ∀ ζ, HasDerivAt ω (ω' ζ) ζ) (hω'c : Continuous ω')
    (hω'b : ∀ ζ, |ω' ζ| ≤ Cω) (hP : ∀ t ∈ Metric.ball s ε, HasDerivAt Pb (Pbd t) t)
    (hPb : ∀ t ∈ Metric.ball s ε, |Pbd t| ≤ CP) (hU : IntervalIntegrable U volume α β)
    (hP0 : Pb s ≠ 0) (hj : HasDerivAt j jd s) (hj0 : j s ≠ 0) :
    HasDerivAt (fun t => (j t)⁻¹ * ∫ x in α..β, ω (c₀ + Pb t * (x - 1)) * U x)
      ((j s)⁻¹ * (∫ x in α..β, Pbd s / Pb s * ((c₀ + Pb s * (x - 1)) - c₀) *
          ω' (c₀ + Pb s * (x - 1)) * U x) -
        (j s)⁻¹ * jd * ((j s)⁻¹ * ∫ x in α..β, ω (c₀ + Pb s * (x - 1)) * U x)) s :=
  pin_normalized_deriv hj (pin_raw_deriv hε hω hω'c hω'b hP hPb hU hP0) hj0

end ThermoBlowup
