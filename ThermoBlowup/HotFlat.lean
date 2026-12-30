import ThermoBlowup.HotProfile
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The flattened exterior supersolution and the hot value comparisons: `hotflatv5:reference`,
`hotflatv5:theorem`, `hottempv5:theorem`

* Theorem `hotflatv5:theorem`, the explicit flattening: with `ζ(t) = S(1 - t)` for Mathlib's
  smooth transition `S` (`S = j(t)/(j(t) + j(1 - t))`, `j(t) = e^{-1/t}`):
  `transition_symm` (`S(t) + S(1 - t) = 1`), `transition_integral` (`∫_0^1S = 1/2`),
  `flatten_value` (`ℓ(X) = 4R + 4R∫_0^{(X-4R)/(4R)}ζ` equals `6R` for `X ≥ 8R`),
  `flatten_deriv` (`ℓ' = ζ((X - 4R)/(4R)) ∈ [0, 1]`), `fraction_limit_chain`.
* Lemma `hotflatv5:reference`: `free_thermal_ode` (`v_a = -2aT_a1` satisfies
  `v_a' = axv_a + 2a`) and `free_thermal_lower` (`v_a ≥ -2/x`).
* Theorem `hottempv5:theorem`: `plus_residual` (the exact residual `(hottempv5:plusres)` of
  `V₊ = δ(2 - θ)`, `θ = (b_h/x)^{1/2}`), `plus_residual_lower`.
-/

open Real Set MeasureTheory

namespace ThermoBlowup

/-! ### Theorem `hotflatv5:theorem` -/

/-- **Theorem `hotflatv5:theorem`, the symmetry of the smooth step.** `S(t) + S(1 - t) = 1`. -/
theorem transition_symm (t : ℝ) : smoothTransition t + smoothTransition (1 - t) = 1 := by
  unfold smoothTransition
  have h1 := smoothTransition.pos_denom t
  have h2 := smoothTransition.pos_denom (1 - t)
  rw [show (1 : ℝ) - (1 - t) = t by ring] at h2 ⊢
  rw [div_add_div _ _ h1.ne' h2.ne', div_eq_one_iff_eq (mul_pos h1 h2).ne']
  ring

/-- **Theorem `hotflatv5:theorem`, `∫_0^1S = 1/2`.** -/
theorem transition_integral : ∫ t in (0 : ℝ)..1, smoothTransition t = 1 / 2 := by
  have hc := smoothTransition.continuous
  have h1 : ∫ t in (0 : ℝ)..1, smoothTransition (1 - t) = ∫ t in (0 : ℝ)..1, smoothTransition t := by
    rw [intervalIntegral.integral_comp_sub_left (fun t => smoothTransition t) 1]
    norm_num
  have h2 : ∫ t in (0 : ℝ)..1, (smoothTransition t + smoothTransition (1 - t)) = 1 := by
    simp only [transition_symm]
    simp
  have i1 : IntervalIntegrable (fun t => smoothTransition t) volume 0 1 := hc.intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun t => smoothTransition (1 - t)) volume 0 1 :=
    (hc.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add i1 i2, h1] at h2
  linarith

/-- **Theorem `hotflatv5:theorem`, the flattening value.** With `ζ(t) = S(1 - t)`,
`∫_0^uζ = 1/2` for `u ≥ 1`; hence `ℓ(X) = 4R + 4R∫_0^{(X-4R)/(4R)}ζ = 6R` for `X ≥ 8R`. -/
theorem flatten_value {R X : ℝ} (hR : 0 < R) (hX : 8 * R ≤ X) :
    4 * R + 4 * R * ∫ t in (0 : ℝ)..(X - 4 * R) / (4 * R), smoothTransition (1 - t) = 6 * R := by
  have hc : Continuous fun t : ℝ => smoothTransition (1 - t) :=
    smoothTransition.continuous.comp (continuous_const.sub continuous_id)
  have hu : 1 ≤ (X - 4 * R) / (4 * R) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h0 : ∫ t in (0 : ℝ)..1, smoothTransition (1 - t) = 1 / 2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun t => smoothTransition t) 1]
    norm_num
    exact transition_integral
  have h1 : ∫ t in (1 : ℝ)..(X - 4 * R) / (4 * R), smoothTransition (1 - t) = 0 := by
    have : ∀ t ∈ uIcc (1 : ℝ) ((X - 4 * R) / (4 * R)), smoothTransition (1 - t) = 0 := by
      intro t ht
      rw [uIcc_of_le hu] at ht
      exact smoothTransition.zero_of_nonpos (by linarith [ht.1])
    rw [intervalIntegral.integral_congr this]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
    (hc.intervalIntegrable 1 _), h0, h1]
  ring

/-- **Theorem `hotflatv5:theorem`, the flattening derivative.**
`ℓ'(X) = ζ((X - 4R)/(4R)) ∈ [0, 1]`. -/
theorem flatten_deriv {R X : ℝ} (hR : 0 < R) :
    HasDerivAt (fun X => 4 * R + 4 * R * ∫ t in (0 : ℝ)..(X - 4 * R) / (4 * R),
        smoothTransition (1 - t)) (smoothTransition (1 - (X - 4 * R) / (4 * R))) X ∧
      0 ≤ smoothTransition (1 - (X - 4 * R) / (4 * R)) ∧
      smoothTransition (1 - (X - 4 * R) / (4 * R)) ≤ 1 := by
  have hc : Continuous fun t : ℝ => smoothTransition (1 - t) :=
    smoothTransition.continuous.comp (continuous_const.sub continuous_id)
  refine ⟨?_, smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hin : HasDerivAt (fun X : ℝ => (X - 4 * R) / (4 * R)) (1 / (4 * R)) X :=
    ((hasDerivAt_id' X).sub_const (4 * R)).div_const (4 * R)
  have hF := HasDerivAt.comp (h := fun X : ℝ => (X - 4 * R) / (4 * R)) X
    (hc.integral_hasStrictDerivAt 0 ((X - 4 * R) / (4 * R))).hasDerivAt hin
  have h := (hF.const_mul (4 * R)).const_add (4 * R)
  refine h.congr_deriv ?_
  field_simp

/-- **Theorem `hotflatv5:theorem`, equation `hotflatv5:fraction`.** If
`|T̄/Θ - (1 - 1/ρ)| ≤ η ≤ (1 - 1/ρ)/2` and `ρ > 1`, then `σ₋Θ ≤ T̄ ≤ σ_ρΘ` with
`σ₋ = (1 - 1/ρ)/2`, `σ_ρ = 1 - 1/(2ρ)` (for `η ≤ 1/(2ρ)`). -/
theorem fraction_limit_chain {T Θ ρ η : ℝ} (hΘ : 0 < Θ) (hρ : 1 < ρ)
    (hT : |T / Θ - (1 - 1 / ρ)| ≤ η) (hη1 : η ≤ (1 - 1 / ρ) / 2) (hη2 : η ≤ 1 / (2 * ρ)) :
    (1 - 1 / ρ) / 2 * Θ ≤ T ∧ T ≤ (1 - 1 / (2 * ρ)) * Θ := by
  rw [abs_le] at hT
  have hρ0 : 0 < ρ := by linarith
  constructor
  · have : (1 - 1 / ρ) / 2 ≤ T / Θ := by linarith
    rwa [le_div_iff₀ hΘ] at this
  · have h1 : T / Θ ≤ 1 - 1 / (2 * ρ) := by
      have : 1 - 1 / ρ + 1 / (2 * ρ) = 1 - 1 / (2 * ρ) := by field_simp; ring
      linarith
    rwa [div_le_iff₀ hΘ] at h1

/-! ### Lemma `hotflatv5:reference` -/

/-- **Lemma `hotflatv5:reference`, the free thermal equation.** `v_a = -2aT_a1` satisfies
`v_a' = axv_a + 2a`. -/
theorem free_thermal_ode {a x : ℝ} (ha : 0 < a) :
    HasDerivAt (fun x => -2 * a * (Real.exp (a / 2 * x ^ 2) *
        ∫ t in Ioi x, Real.exp (-(a / 2) * t ^ 2) * 1))
      (a * x * (-2 * a * (Real.exp (a / 2 * x ^ 2) *
        ∫ t in Ioi x, Real.exp (-(a / 2) * t ^ 2) * 1)) + 2 * a) x := by
  have hint : Integrable (fun t : ℝ => Real.exp (-(a / 2) * t ^ 2) * 1) := by
    simpa using integrable_exp_neg_mul_sq (by positivity : 0 < a / 2)
  have h := (Tq_hasDerivAt (a := a) (x := x) (g := fun _ => 1) continuous_const hint).const_mul
    (-2 * a)
  refine h.congr_deriv ?_
  ring

/-- **Lemma `hotflatv5:reference`, `v_a ≥ -2/x`.** From the Mills bound `T_a1 ≤ 1/(ax)`. -/
theorem free_thermal_lower {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    -2 / x ≤ -2 * a * (Real.exp (a / 2 * x ^ 2) *
        ∫ t in Ioi x, Real.exp (-(a / 2) * t ^ 2) * 1) := by
  have h := gaussian_tail_power (q := 0) ha hx le_rfl
  simp only [neg_zero, Real.rpow_zero, zero_sub, Real.rpow_neg_one] at h
  have h3 : -2 * a * (a⁻¹ * x⁻¹) = -2 / x := by field_simp
  have := mul_le_mul_of_nonpos_left h (by linarith : -2 * a ≤ 0)
  linarith

/-! ### Theorem `hottempv5:theorem` -/

/-- **Theorem `hottempv5:theorem`, equation `hottempv5:plusres`.** For `V₊ = δ(2 - θ)` with
`θ_s = ½θ(b_h)_s/b_h`, `θ_x = -θ/(2x)`, `θ_xx = (3/4)θ/x²`, the operator
`𝓛 = ∂_s - ∂_x² + a_effx∂_x - ε` gives
`𝓛V₊ = ½δ(a_eff - (b_h)_s/b_h)θ + ¾δθ/x² + (δ_s - εδ)(2 - θ)`. -/
theorem plus_residual {δ δs θ θs θx θxx bh bhs x aeff ε : ℝ} (hx : x ≠ 0) (hbh : bh ≠ 0)
    (hθs : θs = θ * bhs / (2 * bh)) (hθx : θx = -(θ / (2 * x))) (hθxx : θxx = 3 / 4 * θ / x ^ 2) :
    (δs * (2 - θ) - δ * θs) - (-(δ * θxx)) + aeff * x * (-(δ * θx)) - ε * (δ * (2 - θ)) =
      1 / 2 * δ * (aeff - bhs / bh) * θ + 3 / 4 * δ * θ / x ^ 2 + (δs - ε * δ) * (2 - θ) := by
  rw [hθs, hθx, hθxx]
  field_simp
  ring

/-- **Theorem `hottempv5:theorem`, the lower bound.** If `a_eff - (b_h)_s/b_h ≥ (2/3)a`,
`δ, θ ≥ 0`, `|δ_s| ≤ Ceδ` with `Ce ≤ ε`-type smallness `|δ_s - εδ| ≤ C'εδ`, `0 ≤ 2 - θ ≤ 2`,
then `𝓛V₊ ≥ ⅓aδθ - 2C'εδ`. -/
theorem plus_residual_lower {δ θ a aeffb δεs ε C' x : ℝ} (hδ : 0 ≤ δ) (hθ : 0 ≤ θ)
    (hθ2 : θ ≤ 2) (haeff : 2 / 3 * a ≤ aeffb) (hδε : |δεs| ≤ C' * ε * δ) :
    1 / 3 * a * δ * θ - 2 * (C' * ε * δ) ≤
      1 / 2 * δ * aeffb * θ + 3 / 4 * δ * θ / x ^ 2 + δεs * (2 - θ) := by
  have h1 : 1 / 3 * a * δ * θ ≤ 1 / 2 * δ * aeffb * θ := by
    have := mul_le_mul_of_nonneg_left haeff (mul_nonneg hδ hθ)
    nlinarith
  have h2 : 0 ≤ 3 / 4 * δ * θ / x ^ 2 := by positivity
  have h3 : -(2 * (C' * ε * δ)) ≤ δεs * (2 - θ) := by
    have h4 : |δεs * (2 - θ)| ≤ C' * ε * δ * 2 := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 - θ)]
      exact mul_le_mul hδε (by linarith) (by linarith) (le_trans (abs_nonneg _) hδε)
    linarith [neg_abs_le (δεs * (2 - θ))]
  linarith

end ThermoBlowup
