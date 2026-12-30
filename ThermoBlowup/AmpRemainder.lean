/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Proposition `rc9:amp`: the remaining assertions

With `θ_amp = N(a)/P` and the column estimates (A1)–(A3) as hypotheses (`Dχ = xχ'`):

* `amp_strip`: on the strip (`x ≥ ½`), `|χ| + |∂_ηχ| ≤ 3N/P`, from `|χ| ≤ N/P` and `|Dχ| ≤ N`.
* `amp_hot`: for `x ≥ x_Z ≥ ½`, `|χ_v'| ≤ 2NP⁻¹(1 + x)²` and `|χ_v| ≤ 2NP⁻¹(1 + x)³`, from
  `|(Dχ)_v| ≤ NP⁻¹(1 + x)²` (A3) and `|χ_v(x_Z)| ≤ N/P`.
* `amp_cold_grad`: on `[a^{−1/2}, x_c]`, `m_ν|χ_u'| ≤ N√aμ` and `m|χ_v'| ≤ N√a/P` (A2); on
  `[0, a^{−1/2}]`, `m_ν|χ_u'| ≤ LNμ` and `m|χ_v'| ≤ N/P` from the integrated equations.
* `amp_cold_temp`: for `½ ≤ x ≤ x_c`, `|χ_v(x)| ≤ NP⁻¹(1 + 2(d(x) + C)/√a)`, using
  `V_a(t) ≥ √a/m(t)` (`thermalV_ge`) and `|d − d_a| ≤ C`.
-/
import ThermoBlowup.EdgeLayerShape

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- **Proposition `rc9:amp`, the strip.** If `|χ| ≤ N/P` and `|xχ'| ≤ N` at a point `x ≥ ½`,
then `|χ| + |∂_ηχ| ≤ 3N/P`, where `∂_η = P⁻¹∂_x`. -/
theorem amp_strip {N P x χx χ'x : ℝ} (hP : 0 < P) (hx : 1 / 2 ≤ x) (hχ : |χx| ≤ N / P)
    (hD : |x * χ'x| ≤ N) : |χx| + |χ'x / P| ≤ 3 * N / P := by
  have hx0 : 0 < x := by linarith
  have h1 : |χ'x| ≤ 2 * N := by
    rw [abs_mul, abs_of_pos hx0] at hD
    have : x * |χ'x| ≤ N := hD
    nlinarith [abs_nonneg χ'x]
  rw [abs_div, abs_of_pos hP]
  have h2 : |χ'x| / P ≤ 2 * N / P := div_le_div_of_nonneg_right h1 hP.le
  have e : 3 * N / P = N / P + 2 * N / P := by ring
  linarith

/-- **Proposition `rc9:amp`, the hot side.** -/
theorem amp_hot {N P xZ : ℝ} {χ χ' : ℝ → ℝ} (hP : 0 < P) (hN : 0 ≤ N) (hxZ : 1 / 2 ≤ xZ)
    (hd : ∀ x ≥ xZ, HasDerivAt χ (χ' x) x)
    (hA3 : ∀ x ≥ xZ, |x * χ' x| ≤ N / P * (1 + x) ^ 2) (hZ : |χ xZ| ≤ N / P) :
    ∀ x ≥ xZ, |χ' x| ≤ 2 * N / P * (1 + x) ^ 2 ∧ |χ x| ≤ 2 * N / P * (1 + x) ^ 3 := by
  have hgrad : ∀ x ≥ xZ, |χ' x| ≤ 2 * N / P * (1 + x) ^ 2 := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have h := hA3 x hx
    rw [abs_mul, abs_of_pos hx0] at h
    have hNP : 0 ≤ N / P * (1 + x) ^ 2 := by positivity
    have : |χ' x| ≤ 2 * (N / P * (1 + x) ^ 2) := by nlinarith [abs_nonneg (χ' x)]
    calc |χ' x| ≤ 2 * (N / P * (1 + x) ^ 2) := this
      _ = 2 * N / P * (1 + x) ^ 2 := by ring
  refine fun x hx => ⟨hgrad x hx, ?_⟩
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := χ) (f' := χ')
    (C := 2 * N / P * (1 + x) ^ 2) (s := Icc xZ x)
    (fun t ht => (hd t ht.1).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      refine (hgrad t ht.1).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) 2)
    (convex_Icc xZ x) ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - xZ)] at hmv
  have h1 : |χ x| ≤ N / P + 2 * N / P * (1 + x) ^ 2 * (x - xZ) := by
    have := abs_sub_abs_le_abs_sub (χ x) (χ xZ)
    linarith
  have h2 : 2 * N / P * (1 + x) ^ 2 * (x - xZ) ≤ 2 * N / P * (1 + x) ^ 2 * x :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : N / P ≤ 2 * N / P * (1 + x) ^ 2 := by
    have : 1 ≤ (1 + x) ^ 2 := by nlinarith
    have hNP : 0 ≤ N / P := by positivity
    calc N / P ≤ 2 * (N / P) * (1 + x) ^ 2 := by nlinarith
      _ = 2 * N / P * (1 + x) ^ 2 := by ring
  calc |χ x| ≤ N / P + 2 * N / P * (1 + x) ^ 2 * x := by linarith
    _ ≤ 2 * N / P * (1 + x) ^ 2 + 2 * N / P * (1 + x) ^ 2 * x := by linarith
    _ = 2 * N / P * (1 + x) ^ 3 := by ring

/-- **Proposition `rc9:amp`, the cold gradients away from the origin.** If `|xχ'| ≤ K/w(x)` and
`x ≥ a^{−1/2}`, then `w|χ'| ≤ √a K`. -/
theorem amp_cold_grad {a K w x χ'x : ℝ} (ha : 0 < a) (hw : 0 < w) (hx : 1 / √a ≤ x)
    (hD : |x * χ'x| ≤ K / w) : w * |χ'x| ≤ √a * K := by
  have hsa : 0 < √a := sqrt_pos.mpr ha
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  rw [abs_mul, abs_of_pos hx0, le_div_iff₀ hw] at hD
  have h1 : 1 ≤ √a * x := by
    rw [div_le_iff₀ hsa] at hx
    linarith
  have hK : 0 ≤ K := le_trans (by positivity) hD
  nlinarith [abs_nonneg χ'x]

/-- **Proposition `rc9:amp`, the cold gradients near the origin.** From the integrated equation
`ν w(x)χ'(x) = ∫₀ˣ w g` with `0 < w ≤ 1` and `|g| ≤ K`: `w|χ'| ≤ Kx/ν`. -/
theorem amp_cold_grad_origin {ν K x : ℝ} {w g : ℝ → ℝ} {χ'x : ℝ} (hν : 0 < ν) (hx : 0 ≤ x)
    (hwc : ContinuousOn w (Icc 0 x)) (hgc : ContinuousOn g (Icc 0 x))
    (hw : ∀ t ∈ Icc 0 x, 0 < w t ∧ w t ≤ 1) (hg : ∀ t ∈ Icc 0 x, |g t| ≤ K)
    (hflux : ν * w x * χ'x = ∫ t in (0)..x, w t * g t) : w x * |χ'x| ≤ K * x / ν := by
  have hint : IntervalIntegrable (fun t => w t * g t) volume 0 x :=
    (hwc.mul hgc).intervalIntegrable_of_Icc hx
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := K)
    (f := fun t => w t * g t) (fun t ht => by
      rw [uIoc_of_le hx] at ht
      have htI : t ∈ Icc 0 x := ⟨ht.1.le, ht.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw t htI).1]
      have := hg t htI
      have := (hw t htI).2
      nlinarith [abs_nonneg (g t), (hw t htI).1])
  rw [sub_zero, abs_of_nonneg hx, Real.norm_eq_abs, ← hflux] at hb
  have hwx : 0 < w x := (hw x ⟨hx, le_rfl⟩).1
  rw [abs_mul, abs_mul, abs_of_pos hν, abs_of_pos hwx] at hb
  rw [le_div_iff₀ hν]
  linarith

/-- **Proposition `rc9:amp`, the cold temperature.** For `½ ≤ x ≤ x_c ≤ 1` and `a ≥ 4`: if
`|tχ'(t)| ≤ NP⁻¹e^{at²/2}` on `[x, x_c]` (A2), `|χ(x_c)| ≤ N/P` and `|d − d_a| ≤ C` with
`d_a(x) = ∫ₓ¹V_a`, then `|χ(x)| ≤ NP⁻¹(1 + 2(d(x) + C)/√a)`. -/
theorem amp_cold_temp {N P a C xc x : ℝ} {χ χ' : ℝ → ℝ} {dx : ℝ} (ha : 4 ≤ a) (hP : 0 < P)
    (hN : 0 ≤ N) (hx : 1 / 2 ≤ x) (hxc : x ≤ xc) (hxc1 : xc ≤ 1)
    (hd' : ∀ t ∈ Icc x xc, HasDerivAt χ (χ' t) t)
    (hA2 : ∀ t ∈ Icc x xc, |t * χ' t| ≤ N / P * exp (a * t ^ 2 / 2))
    (hc : |χ xc| ≤ N / P) (hdepth : |dx - ∫ t in x..1, thermalV a t| ≤ C) :
    |χ x| ≤ N / P * (1 + 2 * (dx + C) / √a) := by
  have ha0 : 0 < a := by linarith
  have hsa : 0 < √a := sqrt_pos.mpr ha0
  have hsa2 : 2 ≤ √a := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt ha
  set g : ℝ → ℝ := fun t => 2 * (N / P) * exp (a * t ^ 2 / 2) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  -- `|χ'| ≤ g` on `[x, x_c]`
  have hgrad : ∀ t ∈ Icc x xc, |χ' t| ≤ g t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h := hA2 t ht
    rw [abs_mul, abs_of_pos ht0] at h
    have hE : 0 ≤ N / P * exp (a * t ^ 2 / 2) := by positivity
    have : |χ' t| ≤ 2 * (N / P * exp (a * t ^ 2 / 2)) := by
      nlinarith [abs_nonneg (χ' t), ht.1]
    simp only [hg]
    linarith
  -- integrate the gradient bound from `x`
  have hBd : ∀ t, HasDerivAt (fun t => ∫ s in x..t, g s) (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      hgc.aestronglyMeasurable.stronglyMeasurableAtFilter hgc.continuousAt
  have hχc : ContinuousOn χ (Icc x xc) := fun t ht => (hd' t ht).continuousAt.continuousWithinAt
  have hcmp := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun t => χ t - χ x) (f' := χ') (a := x) (b := xc)
    (hχc.sub continuousOn_const)
    (fun t ht => ((hd' t ⟨ht.1, ht.2.le⟩).sub_const (χ x)).hasDerivWithinAt)
    (B := fun t => ∫ s in x..t, g s) (B' := g)
    (by simp) hBd
    (fun t ht => by rw [Real.norm_eq_abs]; exact hgrad t ⟨ht.1, ht.2.le⟩)
    ⟨hxc, le_rfl⟩
  simp only [Real.norm_eq_abs] at hcmp
  -- `∫ g ≤ 2NP⁻¹(d_a(x))/√a`
  have hVc := continuous_thermalV a
  have hgV : ∀ t ∈ Icc x xc, g t ≤ 2 * (N / P) / √a * thermalV a t := by
    intro t ht
    have h := thermalV_ge ha0 (show 1 / √a ≤ t by
      have : 1 / √a ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hsa (by norm_num)]; linarith
      linarith [ht.1])
    simp only [hg]
    have e : 2 * (N / P) / √a * (√a * exp (a * t ^ 2 / 2)) = 2 * (N / P) * exp (a * t ^ 2 / 2) := by
      field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hint : ∫ s in x..xc, g s ≤ 2 * (N / P) / √a * ∫ t in x..1, thermalV a t := by
    have h1 : ∫ s in x..xc, g s ≤ ∫ s in x..xc, 2 * (N / P) / √a * thermalV a s :=
      intervalIntegral.integral_mono_on hxc (hgc.intervalIntegrable _ _)
        ((continuous_const.mul hVc).intervalIntegrable _ _) hgV
    have e1 : ∫ s in x..xc, 2 * (N / P) / √a * thermalV a s =
        2 * (N / P) / √a * ∫ s in x..xc, thermalV a s := intervalIntegral.integral_const_mul _ _
    have h2 : ∫ t in x..xc, thermalV a t ≤ ∫ t in x..1, thermalV a t := by
      have hsplit : ∫ t in x..1, thermalV a t =
          (∫ t in x..xc, thermalV a t) + ∫ t in xc..1, thermalV a t :=
        (intervalIntegral.integral_add_adjacent_intervals (hVc.intervalIntegrable _ _)
          (hVc.intervalIntegrable _ _)).symm
      have : 0 ≤ ∫ t in xc..1, thermalV a t := by
        refine intervalIntegral.integral_nonneg hxc1 fun t ht => ?_
        exact le_trans (by positivity) (thermalV_ge ha0 (show 1 / √a ≤ t by
          have : 1 / √a ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hsa (by norm_num)]; linarith
          linarith [ht.1, hx, hxc]))
      linarith
    have hc : (0 : ℝ) ≤ 2 * (N / P) / √a := by positivity
    exact h1.trans (e1.le.trans (mul_le_mul_of_nonneg_left h2 hc))
  have hda : ∫ t in x..1, thermalV a t ≤ dx + C := by
    have := neg_abs_le (dx - ∫ t in x..1, thermalV a t)
    linarith
  have hfin : |χ x| ≤ N / P + 2 * (N / P) / √a * (dx + C) := by
    have h1 := abs_sub_abs_le_abs_sub (χ x) (χ xc)
    rw [abs_sub_comm] at hcmp
    have h3 : 2 * (N / P) / √a * ∫ t in x..1, thermalV a t ≤ 2 * (N / P) / √a * (dx + C) :=
      mul_le_mul_of_nonneg_left hda (by positivity)
    linarith
  calc |χ x| ≤ N / P + 2 * (N / P) / √a * (dx + C) := hfin
    _ = N / P * (1 + 2 * (dx + C) / √a) := by field_simp

end ThermoBlowup
