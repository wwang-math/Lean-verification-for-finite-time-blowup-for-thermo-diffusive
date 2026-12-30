/-
Copyright (c) 2026. All rights reserved.

# The data of the constructed family on the pocket circles (`pocketv4:two`)

For fixed `ν ∈ [1/2, 1)`, `N₀ ≥ N₀*` and `0 < r ≤ 1/4`, for all large `β`, from one witness of the
constructed family (`pocket_count_family_data`): on the weak circles `|z - z₀| = r|z₀|` and
`|z - z₀| = |z₀|/4` (`z₀ = -(2a/ℰ_a)(1 + a²/(2(1 - ν)))`) and on the central pocket circle
`|z| = 2aN₀/ℰ_a`

* the circles lie in the scalar resolvent sets and in the reduction annulus, so the reduction
  error is `≤ a⁻³` there;
* the outer coefficient satisfies the smallness conditions of the model inverse
  (`model_inverse_small`) with the threshold constants, is holomorphic nearby and winds `+1`
  (weak circles) and `-1` (pocket circle);
* the scalar Riesz projections have ranks `0, 0` on the weak circles (the closed weak disc avoids
  the scalar spectrum, so they vanish by Cauchy's theorem) and `1, 1` on the pocket circle (the
  two scalar zero modes).

These are the inputs of the `det₂`-free count with model winding (`pocket_circle_count`).
-/
import ThermoBlowup.RedPocketFinal
import ThermoBlowup.CentralTraceFamily
import ThermoBlowup.PocketModel

open MeasureTheory Set Filter Topology Complex Metric Real
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

/-- The threshold constants: `M = ‖B₀⁻¹‖`, `N = ‖u‖‖v‖`, `T = ‖I - S₀‖`. -/
noncomputable def thrM : ℝ := ‖Ring.inverse thresholdB0‖
noncomputable def thrN : ℝ := ‖uL‖ * ‖vL‖
noncomputable def thrT : ℝ := ‖(1 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) -
  thresholdOp‖

lemma thrM_nonneg : 0 ≤ thrM := norm_nonneg _
lemma thrN_nonneg : 0 ≤ thrN := mul_nonneg (norm_nonneg _) (norm_nonneg _)
lemma thrT_nonneg : 0 ≤ thrT := norm_nonneg _

/-- The size `N₀*` of the central pocket circle making the model inverse bound uniform. -/
noncomputable def pocketN0 : ℝ := max 4 (max (24 * thrM * thrN + 1) (576 * thrM * thrN ^ 2 + 1))

lemma four_le_pocketN0 : 4 ≤ pocketN0 := le_max_left _ _

/-- **A Riesz projection over a holomorphic disc vanishes** (Cauchy's theorem): if `F` is
holomorphic on an open set containing the closed disc `B̄(z₀, r)`, then `rieszP F z₀ r = 0`. -/
theorem rieszP_eq_zero_of_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F : ℂ → E →L[ℂ] E} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) {z₀ : ℂ} {r : ℝ} (hr : 0 ≤ r) (hB : closedBall z₀ r ⊆ U) :
    rieszP F z₀ r = 0 := by
  have h0 : (∮ z in C(z₀, r), F z) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr countable_empty
      ((hF.mono hB).continuousOn)
      (fun z hz => (hF.differentiableAt (hU.mem_nhds (hB (ball_subset_closedBall hz.1)))))
  simp only [rieszP, cInt, one_smul, h0, smul_zero]

/-- **`ℰ_a = G(a/2)` beats every polynomial**: `Da^k ≤ ℰ_a` for large `a`. -/
theorem kumG_half_large (k : ℕ) (D : ℝ) : ∃ A : ℝ, ∀ a, A ≤ a → D * a ^ k ≤ kumG (a / 2) := by
  have hS := kumS_ge
  have hK₀ : 0 < kumG kumS * Real.exp (-(kumS / 2)) :=
    mul_pos (kumG_pos (by linarith)) (Real.exp_pos _)
  have hD1 : 0 < |D| + 1 := by positivity
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp (eventually_pow_mul_exp_le k
    (by norm_num : (0 : ℝ) < 1 / 4)
    (by positivity : (0 : ℝ) < kumG kumS * Real.exp (-(kumS / 2)) / (|D| + 1)))
  refine ⟨max (max A₁ (2 * kumS)) 0, fun a ha => ?_⟩
  have haA₁ : A₁ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have haS : 2 * kumS ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have ha0 : 0 ≤ a := le_trans (le_max_right _ _) ha
  have h4 := pow_le_mul_exp_of (hA₁ a haA₁)
  rw [show (1 : ℝ) / 4 * a = a / 4 by ring] at h4
  have hE := kumG_half_lower haS
  have hak : 0 ≤ a ^ k := pow_nonneg ha0 k
  calc D * a ^ k ≤ (|D| + 1) * a ^ k :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self D]) hak
    _ ≤ (|D| + 1) * (kumG kumS * Real.exp (-(kumS / 2)) / (|D| + 1) * Real.exp (a / 4)) :=
        mul_le_mul_of_nonneg_left h4 hD1.le
    _ = kumG kumS * Real.exp (-(kumS / 2)) * Real.exp (a / 4) := by
        field_simp
    _ ≤ kumG (a / 2) := hE

lemma norm_pocketZ0 {a ν : ℝ} (ha : 0 < a) (hν : ν < 1) :
    ‖pocketZ0 a ν‖ = 2 * a / kumG (a / 2) * (1 + a ^ 2 / (2 * (1 - ν))) := by
  have hE := kumG_pos (show 0 < a / 2 by positivity)
  have h1ν : 0 < 1 - ν := by linarith
  have hpos : 0 < 2 * a / kumG (a / 2) * (1 + a ^ 2 / (2 * (1 - ν))) := by positivity
  unfold pocketZ0
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
  ring

lemma norm_div_two_a_mul {a : ℝ} (ha : 0 < a) (E : ℝ) (z : ℂ) :
    ‖z / (2 * (a : ℂ))‖ * E = ‖z‖ * E / (2 * a) := by
  have h2a : ‖(2 : ℂ) * a‖ = 2 * a := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]; norm_num
  rw [norm_div, h2a]; ring

/-- **The geometry of the pocket circles**: for fixed `ν ∈ [1/2, 1)` and `N₀ ≥ 4`, for large `a`:
the closed weak disc `|z - z₀| ≤ |z₀|/4` lies in `{Re z ≥ -a/16, z ≠ 0}` and in the reduction
annulus `4 ≤ |z/(2a)|ℰ_a ≤ a²/(1 - ν)`; the central pocket circle `|z| = 2aN₀/ℰ_a` has radius
`< a/16` and lies in the reduction annulus. -/
theorem pocket_geometry {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {N₀ : ℝ} (hN₀ : 4 ≤ N₀) :
    ∃ A : ℝ, 0 < A ∧ ∀ a, A ≤ a →
      0 < ‖pocketZ0 a ν‖ ∧
      (∀ z ∈ closedBall (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖),
        -(a / 16) ≤ z.re ∧ z ≠ 0 ∧ 4 ≤ ‖z / (2 * a)‖ * kumG (a / 2) ∧
          ‖z / (2 * a)‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν)) ∧
      0 < 2 * a * N₀ / kumG (a / 2) ∧ 2 * a * N₀ / kumG (a / 2) < a / 16 ∧
      (∀ z ∈ sphere (0 : ℂ) (2 * a * N₀ / kumG (a / 2)),
        -(a / 16) ≤ z.re ∧ z ≠ 0 ∧ 4 ≤ ‖z / (2 * a)‖ * kumG (a / 2) ∧
          ‖z / (2 * a)‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν)) := by
  have h1ν : 0 < 1 - ν := by linarith
  have hN₀0 : 0 < N₀ := by linarith
  obtain ⟨A₁, hA₁⟩ := kumG_half_large 2 (40 * (1 + 1 / (2 * (1 - ν))) + 32 * N₀ + 1)
  refine ⟨max (max 5 (N₀ + 1)) A₁, lt_of_lt_of_le (by norm_num)
    (le_trans (le_max_left _ _) (le_max_left _ _)), fun a ha => ?_⟩
  have ha5 : 5 ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have haN : N₀ + 1 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have haA₁ : A₁ ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have hEb := hA₁ a haA₁
  set E := kumG (a / 2) with hE
  have hEp : 0 < E := kumG_pos (by positivity)
  set t := a ^ 2 / (2 * (1 - ν)) with ht
  have hta : a ^ 2 ≤ t := by
    rw [ht, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (show 2 * (1 - ν) ≤ 1 by linarith) (sq_nonneg a)
    linarith
  have ha2 : 25 ≤ a ^ 2 := by nlinarith
  have hat : a ≤ a ^ 2 := by nlinarith
  -- `40(1 + t) ≤ ℰ_a` and `32N₀ + 1 ≤ ℰ_a`
  have h1t : 1 + t ≤ (1 + 1 / (2 * (1 - ν))) * a ^ 2 := by
    have : t = 1 / (2 * (1 - ν)) * a ^ 2 := by rw [ht]; ring
    rw [this]; nlinarith
  have hE40 : 40 * (1 + t) ≤ E := by
    have h0 : 0 ≤ (32 * N₀ + 1) * a ^ 2 := by positivity
    calc 40 * (1 + t) ≤ 40 * ((1 + 1 / (2 * (1 - ν))) * a ^ 2) := by linarith
      _ ≤ (40 * (1 + 1 / (2 * (1 - ν))) + 32 * N₀ + 1) * a ^ 2 := by nlinarith
      _ ≤ E := hEb
  have hE32 : 32 * N₀ + 1 ≤ E := by
    have h0 : 0 ≤ 40 * (1 + 1 / (2 * (1 - ν))) * a ^ 2 := by positivity
    have h1 : 32 * N₀ + 1 ≤ (32 * N₀ + 1) * a ^ 2 := by
      have : 0 ≤ 32 * N₀ + 1 := by linarith
      nlinarith
    calc 32 * N₀ + 1 ≤ (40 * (1 + 1 / (2 * (1 - ν))) + 32 * N₀ + 1) * a ^ 2 := by nlinarith
      _ ≤ E := hEb
  have hz₀n : ‖pocketZ0 a ν‖ = 2 * a / E * (1 + t) := norm_pocketZ0 ha0 hν2
  have hq0 : 0 < 2 * a / E := by positivity
  have hz₀pos : 0 < ‖pocketZ0 a ν‖ := by rw [hz₀n]; positivity
  -- `(5/4)|z₀| ≤ a/16`
  have hz₀small : 5 / 4 * ‖pocketZ0 a ν‖ ≤ a / 16 := by
    rw [hz₀n]
    have : 2 * a / E * (1 + t) ≤ a / 20 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hEp (by norm_num)]
      nlinarith
    linarith
  -- the scaled modulus
  have hscal : ∀ z : ℂ, ‖z / (2 * a)‖ * E = ‖z‖ / (2 * a / E) := by
    intro z
    rw [norm_div_two_a_mul ha0 E z, div_div_eq_mul_div]
  refine ⟨hz₀pos, fun z hz => ?_, div_pos (mul_pos (mul_pos two_pos ha0) hN₀0) hEp, ?_,
    fun z hz => ?_⟩
  · have hd : ‖z - pocketZ0 a ν‖ ≤ 1 / 4 * ‖pocketZ0 a ν‖ := by
      rw [← dist_eq_norm]; exact mem_closedBall.mp hz
    have k1 := norm_sub_norm_le z (pocketZ0 a ν)
    have k2 := norm_sub_norm_le (pocketZ0 a ν) z
    rw [norm_sub_rev] at k2
    have hzlo : 3 / 4 * ‖pocketZ0 a ν‖ ≤ ‖z‖ := by linarith
    have hzhi : ‖z‖ ≤ 5 / 4 * ‖pocketZ0 a ν‖ := by linarith
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hzlo
    have hre : -(a / 16) ≤ z.re := by
      have := Complex.abs_re_le_norm z
      linarith [(abs_le.mp this).1]
    refine ⟨hre, norm_pos_iff.mp hzpos, ?_, ?_⟩
    · rw [hscal z, le_div_iff₀ hq0]
      rw [hz₀n] at hzlo
      have : 4 * (2 * a / E) ≤ 3 / 4 * (2 * a / E * (1 + t)) := by
        have : (4 : ℝ) ≤ 3 / 4 * (1 + t) := by nlinarith
        nlinarith
      linarith
    · rw [hscal z, div_le_iff₀ hq0]
      rw [hz₀n] at hzhi
      have e : a ^ 2 / (1 - ν) = 2 * t := by
        rw [ht, mul_div_assoc', mul_div_mul_left _ _ (two_ne_zero' ℝ)]
      rw [e]
      have : 5 / 4 * (2 * a / E * (1 + t)) ≤ 2 * t * (2 * a / E) := by
        have : 5 / 4 * (1 + t) ≤ 2 * t := by nlinarith
        nlinarith
      linarith
  · rw [div_lt_iff₀ hEp]
    have : 2 * a * N₀ * 16 < a * E := by nlinarith
    linarith
  · have hzn : ‖z‖ = 2 * a * N₀ / E := mem_sphere_zero_iff_norm.mp hz
    have hρpos : 0 < 2 * a * N₀ / E := div_pos (mul_pos (mul_pos two_pos ha0) hN₀0) hEp
    have hρsmall : 2 * a * N₀ / E < a / 16 := by
      rw [div_lt_iff₀ hEp]
      have : 2 * a * N₀ * 16 < a * E := by nlinarith
      linarith
    have hre : -(a / 16) ≤ z.re := by
      have := Complex.abs_re_le_norm z
      linarith [(abs_le.mp this).1]
    have hbE : ‖z / (2 * a)‖ * E = N₀ := by
      rw [hscal z, hzn, div_eq_iff hq0.ne']; ring
    refine ⟨hre, ?_, by rw [hbE]; exact hN₀, ?_⟩
    · intro h0; rw [h0, norm_zero] at hzn; linarith
    · rw [hbE, le_div_iff₀ h1ν]
      have : N₀ ≤ a ^ 2 := by linarith
      nlinarith

/-- **The data of one pocket circle** `C(z₀, ρ)` used by the count with model winding: the circle
lies in both scalar resolvent sets, the reduction error is `≤ a⁻³` on it, the outer coefficient
satisfies the conditions of the model inverse with the threshold constants and winds `w` times,
and the scalar Riesz projections have ranks `n_Γ`, `n_Φ`. -/
structure PocketCircle {a : ℝ} (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν : 0 < ν)
    (P : CoupledProfile) (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
    (U : Lp ℂ 2 (ouMeasure a) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ)) (z₀ : ℂ) (ρ : ℝ)
    (nΓ nΦ : ℕ) (w : ℂ) : Prop where
  hr : 0 < ρ
  hΓS : sphere z₀ ρ ⊆ nonEig (ouGenLin ha)
  hΦS : sphere z₀ ρ ⊆ nonEig (commonLin ha hν1 hν2 P.Vm)
  hred : ∀ z ∈ sphere z₀ ρ,
    ‖conjU U.symm (schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) - thresholdOp -
      cOut a ν P.μ z • (innerSL ℂ vL).smulRight uL‖ ≤ 1 / a ^ 3
  hc : ∀ z ∈ sphere z₀ ρ, cOut a ν P.μ z ≠ 0 ∧
    8 * thrM * (‖cOut a ν P.μ z‖ * thrN + 1 / a ^ 3) ≤ 1 ∧
    16 * thrM * (‖cOut a ν P.μ z‖ * thrN + 1 / a ^ 3) ^ 2 + 1 / a ^ 3 ≤ ‖cOut a ν P.μ z‖ / 2 ∧
    (1 + (thrT + (‖cOut a ν P.μ z‖ * thrN + 1 / a ^ 3)) * (4 * thrM)) ^ 2 *
      (1 / ‖cOut a ν P.μ z‖ + 4 * thrM) * (1 / a ^ 3) < 1
  hcU : ∃ V : Set ℂ, IsOpen V ∧ sphere z₀ ρ ⊆ V ∧ DifferentiableOn ℂ (cOut a ν P.μ) V
  hwind : (∮ z in C(z₀, ρ), deriv (cOut a ν P.μ) z / cOut a ν P.μ z) = w * (2 * π * I)
  hfΓ : FiniteDimensional ℂ (LinearMap.range (rieszP Γ z₀ ρ :
    Lp ℂ 2 (ouMeasure a) →ₗ[ℂ] Lp ℂ 2 (ouMeasure a)))
  hfΦ : FiniteDimensional ℂ (LinearMap.range (rieszP Φ z₀ ρ :
    Lp ℂ 2 (ouMeasure a) →ₗ[ℂ] Lp ℂ 2 (ouMeasure a)))
  hrankΓ : Module.finrank ℂ (LinearMap.range (rieszP Γ z₀ ρ :
    Lp ℂ 2 (ouMeasure a) →ₗ[ℂ] Lp ℂ 2 (ouMeasure a))) = nΓ
  hrankΦ : Module.finrank ℂ (LinearMap.range (rieszP Φ z₀ ρ :
    Lp ℂ 2 (ouMeasure a) →ₗ[ℂ] Lp ℂ 2 (ouMeasure a))) = nΦ

lemma finiteDimensional_range_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    FiniteDimensional ℂ (LinearMap.range ((0 : E →L[ℂ] E) : E →ₗ[ℂ] E)) := by
  rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
  infer_instance

lemma finrank_range_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Module.finrank ℂ (LinearMap.range ((0 : E →L[ℂ] E) : E →ₗ[ℂ] E)) = 0 := by
  rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot]

/-- **The data of the pocket circles, abstract in `a`**: for fixed `ν ∈ [1/2, 1)`, `N₀ ≥ N₀*` and
`0 < r ≤ 1/4`, for large `a`, every coupled profile with `0 ≤ μ`, `μℰ_a ≤ 4`, scalar resolvent
families and a unitary for which the reduction estimate holds on the pocket annulus
`4 ≤ |b|ℰ_a ≤ a²/(1 - ν)` (and whose fuel operator has the common-weight spectral facts) has the
pocket data on the weak circles `|z - z₀| = r|z₀|`, `|z - z₀| = |z₀|/4` (ranks `0, 0`, winding
`+1`) and on the central pocket circle `|z| = 2aN₀/ℰ_a` (ranks `1, 1`, winding `-1`). -/
theorem pocket_circles_uniform {ν N₀ r : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a : ℝ) (ha : 0 < a), A ≤ a → ∀ (P : CoupledProfile), 0 ≤ P.μ →
      P.μ * kumG (a / 2) ≤ 4 →
      ∀ {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
        (_HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
        (_hΓd : DifferentiableOn ℂ Γ (nonEig (ouGenLin ha)))
        (_hΓo : IsOpen (nonEig (ouGenLin ha)))
        (_hΦd : DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2.le P.Vm)))
        (_hΦo : IsOpen (nonEig (commonLin ha hν1 hν2.le P.Vm)))
        (_hΦne : ∀ z : ℂ, -(a / 16) ≤ z.re → z ≠ 0 → z ∈ nonEig (commonLin ha hν1 hν2.le P.Vm))
        (_hΦrank : ∀ ρ : ℝ, 0 < ρ → ρ < a / 16 → Module.finrank ℂ (LinearMap.range
          (rieszP Φ 0 ρ : Lp ℂ 2 (ouMeasure a) →ₗ[ℂ] Lp ℂ 2 (ouMeasure a))) = 1)
        (U : Lp ℂ 2 (ouMeasure a) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
        (_hred : ∀ b : ℂ, 4 ≤ ‖b‖ * kumG (a / 2) → ‖b‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν) →
          ‖conjU U.symm (schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ (2 * a * b))
              (Φ (2 * a * b))) - thresholdOp - cOut a ν P.μ (2 * a * b) •
            (innerSL ℂ vL).smulRight uL‖ ≤ 1 / a ^ 3),
      PocketCircle ha hν1 hν2.le (by linarith) P Γ Φ U (pocketZ0 a ν) (r * ‖pocketZ0 a ν‖) 0 0 1 ∧
      PocketCircle ha hν1 hν2.le (by linarith) P Γ Φ U (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖)
        0 0 1 ∧
      PocketCircle ha hν1 hν2.le (by linarith) P Γ Φ U 0 (2 * a * N₀ / kumG (a / 2)) 1 1 (-1) := by
  have hν0 : 0 < ν := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hN₀4 : 4 ≤ N₀ := le_trans four_le_pocketN0 hN₀
  have hN₀0 : 0 < N₀ := by linarith
  obtain ⟨A₁, hA₁⟩ := pocket_windings hν1 hν2 hN₀4 hr0 hr
  obtain ⟨A₂, hA₂⟩ := pocket_windings hν1 hν2 hN₀4 (by norm_num : (0 : ℝ) < 1 / 4) le_rfl
  obtain ⟨A₃, hA₃0, hA₃⟩ := pocket_geometry hν1 hν2 hN₀4
  have hL₁ : 0 < (1 - ν) * r / (1 + r) := by positivity
  have hL₂ : 0 < (1 - ν) * (1 / 4) / (1 + 1 / 4) := by positivity
  obtain ⟨A₄, -, hA₄⟩ := weak_circle_conditions thrM_nonneg thrN_nonneg thrT_nonneg hL₁
  obtain ⟨A₅, -, hA₅⟩ := weak_circle_conditions thrM_nonneg thrN_nonneg thrT_nonneg hL₂
  obtain ⟨A₆, -, hA₆⟩ := pocket_circle_conditions thrM_nonneg thrN_nonneg thrT_nonneg hN₀
  refine ⟨max (max (max A₁ A₂) (max A₃ A₄)) (max A₅ A₆), lt_of_lt_of_le hA₃0
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))), ?_⟩
  intro a ha haA P hμ0 hμE Γ Φ HΓ hΓd hΓo hΦd hΦo hΦne hΦrank U hred
  have haA₁ : A₁ ≤ a := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) haA
  have haA₂ : A₂ ≤ a := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) haA
  have haA₃ : A₃ ≤ a := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) haA
  have haA₄ : A₄ ≤ a := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) haA
  have haA₅ : A₅ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) haA
  have haA₆ : A₆ ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) haA
  obtain ⟨w1low, w1wind, -, -, w1up, w1U⟩ := hA₁ a haA₁ P.μ hμ0 hμE
  obtain ⟨w2low, w2wind, wcen, wcwind, w2up, w2U⟩ := hA₂ a haA₂ P.μ hμ0 hμE
  obtain ⟨hz₀pos, hball, hρp, hρps, hsph⟩ := hA₃ a haA₃
  have hscale : ∀ z : ℂ, 2 * (a : ℂ) * (z / (2 * a)) = z := fun z => by
    have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    field_simp
  -- the reduction estimate at the points of the annulus
  have hredz : ∀ z : ℂ, 4 ≤ ‖z / (2 * a)‖ * kumG (a / 2) →
      ‖z / (2 * a)‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν) →
      ‖conjU U.symm (schurOp (P.Sr hν0) P.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν P.μ z • (innerSL ℂ vL).smulRight uL‖ ≤ 1 / a ^ 3 := by
    intro z h1 h2
    have := hred (z / (2 * a)) h1 h2
    rwa [hscale z] at this
  -- the scalar resolvent sets
  have hΓne : ∀ z : ℂ, -(a / 16) ≤ z.re → z ≠ 0 → z ∈ nonEig (ouGenLin ha) := fun z h1 h2 =>
    mem_nonEig_ouGenLin ha (by linarith) h2
  -- one weak circle of radius `s|z₀|`, `s ≤ 1/4`
  have hweak : ∀ s : ℝ, 0 < s → s ≤ 1 / 4 →
      (∀ z ∈ sphere (pocketZ0 a ν) (s * ‖pocketZ0 a ν‖),
        (1 - ν) * s / ((1 + s) * a ^ 2) ≤ ‖cOut a ν P.μ z‖) →
      (∮ z in C(pocketZ0 a ν, s * ‖pocketZ0 a ν‖), deriv (cOut a ν P.μ) z / cOut a ν P.μ z) =
        2 * π * I →
      (∀ z ∈ sphere (pocketZ0 a ν) (s * ‖pocketZ0 a ν‖), ‖cOut a ν P.μ z‖ ≤ 1 / a ^ 2) →
      (∃ V : Set ℂ, IsOpen V ∧ sphere (pocketZ0 a ν) (s * ‖pocketZ0 a ν‖) ⊆ V ∧
        DifferentiableOn ℂ (cOut a ν P.μ) V) →
      (∀ c : ℝ, (1 - ν) * s / (1 + s) / a ^ 2 ≤ c → c ≤ 1 / a ^ 2 →
        8 * thrM * (c * thrN + 1 / a ^ 3) ≤ 1 ∧
        16 * thrM * (c * thrN + 1 / a ^ 3) ^ 2 + 1 / a ^ 3 ≤ c / 2 ∧
        (1 + (thrT + (c * thrN + 1 / a ^ 3)) * (4 * thrM)) ^ 2 * (1 / c + 4 * thrM) *
          (1 / a ^ 3) < 1) →
      PocketCircle ha hν1 hν2.le hν0 P Γ Φ U (pocketZ0 a ν) (s * ‖pocketZ0 a ν‖) 0 0 1 := by
    intro s hs0 hs hlow hwind hup hU hcond
    have hsub : closedBall (pocketZ0 a ν) (s * ‖pocketZ0 a ν‖) ⊆
        closedBall (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) :=
      closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    have hsph : ∀ z ∈ sphere (pocketZ0 a ν) (s * ‖pocketZ0 a ν‖),
        z ∈ closedBall (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) := fun z hz =>
      hsub (sphere_subset_closedBall hz)
    have hρ0 : 0 ≤ s * ‖pocketZ0 a ν‖ := by positivity
    have hBΓ : closedBall (pocketZ0 a ν) (s * ‖pocketZ0 a ν‖) ⊆ nonEig (ouGenLin ha) :=
      fun z hz => hΓne z (hball z (hsub hz)).1 (hball z (hsub hz)).2.1
    have hBΦ : closedBall (pocketZ0 a ν) (s * ‖pocketZ0 a ν‖) ⊆
        nonEig (commonLin ha hν1 hν2.le P.Vm) :=
      fun z hz => hΦne z (hball z (hsub hz)).1 (hball z (hsub hz)).2.1
    have hPΓ := rieszP_eq_zero_of_closedBall hΓo hΓd hρ0 hBΓ
    have hPΦ := rieszP_eq_zero_of_closedBall hΦo hΦd hρ0 hBΦ
    refine ⟨by positivity, fun z hz => hBΓ (sphere_subset_closedBall hz),
      fun z hz => hBΦ (sphere_subset_closedBall hz), fun z hz => ?_, fun z hz => ?_, hU,
      by rw [hwind, one_mul], by rw [hPΓ]; exact finiteDimensional_range_zero,
      by rw [hPΦ]; exact finiteDimensional_range_zero, by rw [hPΓ]; exact finrank_range_zero,
      by rw [hPΦ]; exact finrank_range_zero⟩
    · obtain ⟨-, -, h1, h2⟩ := hball z (hsph z hz)
      exact hredz z h1 h2
    · have hl := hlow z hz
      have hlpos : 0 < (1 - ν) * s / ((1 + s) * a ^ 2) := by positivity
      have hc0 : cOut a ν P.μ z ≠ 0 := by
        intro h; rw [h, norm_zero] at hl; linarith
      have hl' : (1 - ν) * s / (1 + s) / a ^ 2 ≤ ‖cOut a ν P.μ z‖ := by
        rw [div_div]; exact hl
      exact ⟨hc0, hcond _ hl' (hup z hz)⟩
  refine ⟨hweak r hr0 hr w1low w1wind w1up ⟨w1U.choose, w1U.choose_spec.1,
      w1U.choose_spec.2.1, w1U.choose_spec.2.2.2⟩ (fun c h1 h2 => hA₄ a haA₄ c h1 h2),
    hweak (1 / 4) (by norm_num) le_rfl w2low w2wind w2up ⟨w2U.choose, w2U.choose_spec.1,
      w2U.choose_spec.2.1, w2U.choose_spec.2.2.2⟩ (fun c h1 h2 => hA₅ a haA₅ c h1 h2), ?_⟩
  -- the central pocket circle
  have hρ8 : 2 * a * N₀ / kumG (a / 2) ≤ a / 8 := by linarith
  have hEp : 0 < kumG (a / 2) := kumG_pos (by positivity)
  have hΓS : sphere (0 : ℂ) (2 * a * N₀ / kumG (a / 2)) ⊆ nonEig (ouGenLin ha) :=
    fun z hz => hΓne z (hsph z hz).1 (hsph z hz).2.1
  refine ⟨hρp, hΓS, fun z hz => hΦne z (hsph z hz).1 (hsph z hz).2.1,
    fun z hz => hredz z (hsph z hz).2.2.1 (hsph z hz).2.2.2, fun z hz => ?_,
    ⟨w2U.choose, w2U.choose_spec.1, w2U.choose_spec.2.2.1, w2U.choose_spec.2.2.2⟩,
    by rw [wcwind]; ring, ?_, ?_,
    finrank_rieszP_thermal ha HΓ hρp hρ8 hΓS (hΓd.continuousOn.mono hΓS),
    hΦrank _ hρp hρps⟩
  · -- `1/(2N₀) ≤ |c_out| ≤ 3/(2N₀)`
    have hzn : ‖z‖ = 2 * a * N₀ / kumG (a / 2) := mem_sphere_zero_iff_norm.mp hz
    have h2a0 : 0 < 2 * a := by positivity
    have hβn : ‖z / (2 * a) * (kumG (a / 2) : ℂ)‖ = N₀ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hEp,
        norm_div, hzn]
      have h2a : ‖(2 : ℂ) * a‖ = 2 * a := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]; norm_num
      rw [h2a, div_div, div_mul_eq_mul_div, div_eq_iff (by positivity)]
      ring
    have hw := wcen z hz
    have hcN : ‖cOut a ν P.μ z‖ * N₀ = ‖cOut a ν P.μ z * (z / (2 * a) * kumG (a / 2))‖ := by
      rw [norm_mul, hβn]
    have k1 := norm_sub_norm_le (cOut a ν P.μ z * (z / (2 * a) * kumG (a / 2))) 1
    have k2 := norm_sub_norm_le 1 (cOut a ν P.μ z * (z / (2 * a) * kumG (a / 2)))
    rw [norm_sub_rev] at k2
    rw [norm_one, ← hcN] at k1 k2
    have hlo : 1 / (2 * N₀) ≤ ‖cOut a ν P.μ z‖ := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hhi : ‖cOut a ν P.μ z‖ ≤ 3 / (2 * N₀) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hc0 : cOut a ν P.μ z ≠ 0 := by
      intro h; rw [h, norm_zero] at hlo
      have : 0 < 1 / (2 * N₀) := by positivity
      linarith
    exact ⟨hc0, hA₆ a haA₆ _ hlo hhi⟩
  · exact Module.finite_of_finrank_pos (by
      rw [finrank_rieszP_thermal ha HΓ hρp hρ8 hΓS (hΓd.continuousOn.mono hΓS)]; norm_num)
  · exact Module.finite_of_finrank_pos (by rw [hΦrank _ hρp hρps]; norm_num)

set_option maxHeartbeats 1600000 in
/-- **The pocket data of the constructed family** (Theorem `pocketv4:two`, the inputs of the
count): for fixed `ν ∈ [1/2, 1)`, `N₀ ≥ N₀*` and `0 < r ≤ 1/4`, for all large `β`, one witness of
the constructed family (profile, scalar and coupled resolvent families, inner-scaling unitary of
the maximum scale `P_s`) carries the pocket data on the weak circles `|z - z₀| = r|z₀|`,
`|z - z₀| = |z₀|/4` and on the central pocket circle `|z| = 2aN₀/ℰ_a`. -/
theorem pocket_count_family_data {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν N₀ r : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) (hr0 : 0 < r) (hr : r ≤ 1 / 4) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        |Ps / Pstar (mZero K K' β ν).2.2.2.1 - 1| ≤ 10 ^ 28 * (2 * cutZ β ^ 2 / β) ∧
        Real.log β ≤ (mZero K K' β ν).2.2.2.1 ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        DifferentiableOn ℂ Γ (nonEig (ouGenLin ha)) ∧ IsOpen (nonEig (ouGenLin ha)) ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2.le P.Vm)) ∧
        IsOpen (nonEig (commonLin ha hν1 hν2.le P.Vm)) ∧
        IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith))) (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) R ∧
        DifferentiableOn ℂ R (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) ∧
        IsOpen (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) ∧
        (∀ z, IsCompactOperator (R z)) ∧
        PocketCircle ha hν1 hν2.le (by linarith) P Γ Φ
          (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs)
          (pocketZ0 (mZero K K' β ν).2.2.2.1 ν) (r * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) 0 0 1 ∧
        PocketCircle ha hν1 hν2.le (by linarith) P Γ Φ
          (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs)
          (pocketZ0 (mZero K K' β ν).2.2.2.1 ν) (1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖)
          0 0 1 ∧
        PocketCircle ha hν1 hν2.le (by linarith) P Γ Φ
          (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs) 0
          (2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)) 1 1 (-1) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨A, -, hA⟩ := pocket_circles_uniform hν1 hν2 hN₀ hr0 hr
  obtain ⟨β₁, hred⟩ := pocketv4_reduction_family hF hν1 hν2 (le_refl (4 : ℝ))
  obtain ⟨β₂, hfuel⟩ := fuelcommonv4_family_uniform hF
  refine ⟨max (max β₁ β₂) (Real.exp A), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ₁, hβ₂⟩, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  obtain ⟨ha, P, Γ, Φ, -, Ps, hPs, hPE, hPμ, hPF, hμ0, hμE, hratio, hla, HΓ, HΦ, -, hξ, hredb⟩ :=
    hred β hβ₁
  obtain ⟨ha', hEm, KEf, hEK, hcn, H, -, -, -⟩ := hfuel β hβ₂ ν hνI
  obtain ⟨Γ', HΓ', hΓ'd, hΓo, -⟩ := thermal_resolvent_family ha
  obtain ⟨Φ', HΦ', hΦ'd, hΦo, -⟩ := fuel_resolvent_family ha hν1 hν2.le P.Vm
  obtain ⟨R, HR, hRd, hRo, hRc⟩ := coupled_resolvent ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0)
  have hΓd : DifferentiableOn ℂ Γ (nonEig (ouGenLin ha)) :=
    hΓ'd.congr fun z hz => HΓ.eq_of_isResolventOn HΓ' hz
  have hΦd : DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2.le P.Vm)) :=
    hΦ'd.congr fun z hz => HΦ.eq_of_isResolventOn HΦ' hz
  have hVm : P.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x
    show P.μ - P.E x = _
    rw [hPE, hPμ]
  have haA : A ≤ (mZero K K' β ν).2.2.2.1 := by
    have h1 : A ≤ Real.log β := by rw [Real.le_log_iff_exp_le hβ0]; exact hβe
    exact h1.trans hla
  have hΦne : ∀ z : ℂ, -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → z ≠ 0 →
      z ∈ nonEig (commonLin ha hν1 hν2.le P.Vm) := fun z h1 h2 =>
    mem_nonEig_commonLin ha hν1 hν2.le H P.Vm hVm h1 h2
  have hΦrank : ∀ ρ : ℝ, 0 < ρ → ρ < (mZero K K' β ν).2.2.2.1 / 16 →
      Module.finrank ℂ (LinearMap.range (rieszP Φ 0 ρ :
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →ₗ[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) = 1 := by
    intro ρ hρ0 hρ
    rw [rieszP_fuel_eq H P.Vm hVm HΦ hρ0 hρ]
    exact finrank_range_commonProj H
  obtain ⟨c1, c2, c3⟩ := hA _ ha haA P hμ0 hμE HΓ hΓd hΓo hΦd hΦo hΦne hΦrank
    (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs) hredb
  exact ⟨ha, P, Γ, Φ, R, Ps, hPs, hPE, hPμ, hPF, hratio, hla, HΓ, hΓd, hΓo, HΦ, hΦd, hΦo, HR,
    hRd, hRo, hRc, c1, c2, c3⟩

end ThermoBlowup
