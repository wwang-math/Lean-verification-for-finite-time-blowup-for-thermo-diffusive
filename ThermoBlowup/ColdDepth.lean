import ThermoBlowup.ColdTraj

/-!
# Cold depth and cold gradients: `coldtrajv5:depth`, `coldgradv5:theorem`, `coldgradv5:physical`

* Theorem `coldtrajv5:depth`: the barrier
  `G(x) = ∫_x^ζ m̄(t)⁻¹∫_0^t[m̄(r) + r²]dr dt`, `m̄ = e^{-āx²/2}` (`depthBarrier`), with
  `depthBarrier_hasDerivAt` (`G' = -m̄⁻¹∫_0^x[m̄ + r²]`), `depthBarrier_deriv2`, and
  `depthBarrier_source` (`-(G'' - āxG') = 1 + x²/m̄`, equation `coldtrajv5:Gsource`),
  `depthBarrier_zero` (`G(ζ) = 0`, `G'(0) = 0`), `depthBarrier_nonneg`.
* Theorem `coldgradv5:theorem`: `gradient_equation` (`w = z_x` solves
  `w_s = dw_xx - Axw_x - (A - ε)w + ∂_xG`), `weighted_coefficient`.
* Corollary `coldgradv5:physical`: `volterra_weighted_sup`
  (`m_ν(ξ)|𝒱F(ξ)| ≤ Lξ²sup m_ν|F|`, no positive power of `P`).
-/

open Real Set MeasureTheory

namespace ThermoBlowup

/-! ### Theorem `coldtrajv5:depth` -/

/-- The inner integral `I(t) = ∫_0^t[m̄(r) + r²]dr`. -/
noncomputable def depthInner (ab t : ℝ) : ℝ := ∫ r in (0 : ℝ)..t, (gw ab r + r ^ 2)

/-- The depth barrier `G(x) = ∫_x^ζ m̄(t)⁻¹I(t)dt` with `m̄⁻¹ = e^{āt²/2}`. -/
noncomputable def depthBarrier (ab ζ x : ℝ) : ℝ :=
  ∫ t in x..ζ, expSq (ab / 2) t * depthInner ab t

lemma continuous_depthInner (ab : ℝ) : Continuous (depthInner ab) := by
  have hc : Continuous fun r => gw ab r + r ^ 2 := by
    have := continuous_gw ab; fun_prop
  exact continuous_iff_continuousAt.mpr fun t =>
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt

lemma hasDerivAt_depthInner (ab t : ℝ) :
    HasDerivAt (depthInner ab) (gw ab t + t ^ 2) t := by
  have hc : Continuous fun r => gw ab r + r ^ 2 := by
    have := continuous_gw ab; fun_prop
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- **Theorem `coldtrajv5:depth`, `G' = -m̄⁻¹I`.** -/
theorem depthBarrier_hasDerivAt (ab ζ x : ℝ) :
    HasDerivAt (depthBarrier ab ζ) (-(expSq (ab / 2) x * depthInner ab x)) x := by
  have hc : Continuous fun t => expSq (ab / 2) t * depthInner ab t :=
    (differentiable_expSq _).continuous.mul (continuous_depthInner ab)
  have h := (hc.integral_hasStrictDerivAt x ζ)
  unfold depthBarrier
  have e : (fun x => ∫ t in x..ζ, expSq (ab / 2) t * depthInner ab t) =
      fun x => -∫ t in ζ..x, expSq (ab / 2) t * depthInner ab t := by
    funext x; rw [intervalIntegral.integral_symm]
  rw [e]
  exact (hc.integral_hasStrictDerivAt ζ x).hasDerivAt.neg

/-- **Theorem `coldtrajv5:depth`, the second derivative.**
`G'' = -(āx m̄⁻¹I + m̄⁻¹(m̄ + x²)) = -āxm̄⁻¹I - 1 - x²m̄⁻¹`. -/
theorem depthBarrier_deriv2 (ab x : ℝ) :
    HasDerivAt (fun x => -(expSq (ab / 2) x * depthInner ab x))
      (-(ab * x * expSq (ab / 2) x * depthInner ab x) - 1 - x ^ 2 * expSq (ab / 2) x) x := by
  have h := ((hasDerivAt_expSq (ab / 2) x).mul (hasDerivAt_depthInner ab x)).neg
  refine h.congr_deriv ?_
  have e := expSq_mul_gw ab x
  linear_combination (-1 : ℝ) * e

/-- **Theorem `coldtrajv5:depth`, equation `coldtrajv5:Gsource`.** With
`𝒜_{1,ā} = ∂² - āx∂`: `-(G'' - āxG') = 1 + x²/m̄(x)`. -/
theorem depthBarrier_source (ab x : ℝ) :
    -((-(ab * x * expSq (ab / 2) x * depthInner ab x) - 1 - x ^ 2 * expSq (ab / 2) x) -
        ab * x * (-(expSq (ab / 2) x * depthInner ab x))) = 1 + x ^ 2 / gw ab x := by
  have e := expSq_mul_gw ab x
  have hg := gw_pos ab x
  have : expSq (ab / 2) x = 1 / gw ab x := by field_simp; linarith
  rw [this]
  ring

/-- **Theorem `coldtrajv5:depth`, the boundary values.** `G(ζ) = 0` and `G'(0) = 0`. -/
theorem depthBarrier_zero (ab ζ : ℝ) :
    depthBarrier ab ζ ζ = 0 ∧ -(expSq (ab / 2) 0 * depthInner ab 0) = 0 := by
  constructor
  · simp [depthBarrier]
  · simp [depthInner]

/-- **Theorem `coldtrajv5:depth`, positivity.** For `0 ≤ x ≤ ζ`, `G(x) ≥ 0` and `G'(x) ≤ 0`. -/
theorem depthBarrier_nonneg {ab ζ x : ℝ} (hx : 0 ≤ x) (hxζ : x ≤ ζ) :
    0 ≤ depthBarrier ab ζ x ∧ -(expSq (ab / 2) x * depthInner ab x) ≤ 0 := by
  have hI : ∀ t, 0 ≤ t → 0 ≤ depthInner ab t := fun t ht =>
    intervalIntegral.integral_nonneg ht fun r _ => add_nonneg (gw_pos ab r).le (sq_nonneg r)
  constructor
  · exact intervalIntegral.integral_nonneg hxζ fun t ht =>
      mul_nonneg (expSq_pos _ _).le (hI t (hx.trans ht.1))
  · have := mul_nonneg (expSq_pos (ab / 2) x).le (hI x hx)
    linarith

/-! ### Theorem `coldgradv5:theorem` -/

/-- **Theorem `coldgradv5:theorem`, the equation of `w = z_x`.** Differentiating
`z_s = dz_xx - Axz_x + εz + G` in `x` (with `w = z_x`, `w_x = z_xx`, `w_xx = z_xxx`,
`w_s = (z_s)_x`): `w_s = dw_xx - Axw_x - (A - ε)w + ∂_xG`. -/
theorem gradient_equation {ws d wxx A x wx w ε Gx : ℝ}
    (hw : ws = d * wxx - A * (w + x * wx) + ε * w + Gx) :
    ws = d * wxx - A * x * wx - (A - ε) * w + Gx := by
  rw [hw]; ring

/-- **Theorem `coldgradv5:theorem`, the weighted interior coefficient.** If `0 < d ≤ k`,
`0 ≤ x ≤ 2`, `a > 0` and `|A - a| + |ε| + |a_s| ≤ η` with `η(4a/k + 2/k + 1) ≤ da/(2k)`, then
`-da/k + (a/k)(da/k - A)x² - a_sx²/(2k) + ε ≤ -da/(2k)`. -/
theorem weighted_coefficient {d k a A x ε as η : ℝ} (hd : 0 < d) (hdk : d ≤ k) (ha : 0 < a)
    (hx0 : 0 ≤ x) (hx : x ≤ 2) (hη : |A - a| + |ε| + |as| ≤ η)
    (hsmall : η * (4 * a / k + 2 / k + 1) ≤ d * a / (2 * k)) :
    -(d * a / k) + a / k * (d * a / k - A) * x ^ 2 - as * x ^ 2 / (2 * k) + ε ≤ -(d * a / (2 * k)) := by
  have hk : 0 < k := lt_of_lt_of_le hd hdk
  have hx2 : x ^ 2 ≤ 4 := by nlinarith
  have hAa : |A - a| ≤ η := by linarith [abs_nonneg ε, abs_nonneg as]
  have hε : |ε| ≤ η := by linarith [abs_nonneg (A - a), abs_nonneg as]
  have has : |as| ≤ η := by linarith [abs_nonneg (A - a), abs_nonneg ε]
  have h1 : a / k * (d * a / k - A) * x ^ 2 ≤ 4 * a / k * η := by
    have h2 : d * a / k - A ≤ |A - a| := by
      have : d * a / k ≤ a := by rw [div_le_iff₀ hk]; nlinarith
      linarith [neg_abs_le (A - a), le_abs_self (A - a)]
    have h3 : a / k * (d * a / k - A) ≤ a / k * η :=
      mul_le_mul_of_nonneg_left (h2.trans hAa) (by positivity)
    rcases le_total 0 (a / k * (d * a / k - A)) with h4 | h4
    · calc a / k * (d * a / k - A) * x ^ 2 ≤ a / k * η * 4 :=
            mul_le_mul h3 hx2 (sq_nonneg x) (le_trans h4 h3)
        _ = 4 * a / k * η := by ring
    · have : a / k * (d * a / k - A) * x ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h4 (sq_nonneg x)
      have hη0 : 0 ≤ η := le_trans (abs_nonneg _) hε
      have : 0 ≤ 4 * a / k * η := by positivity
      linarith
  have h5 : -(as * x ^ 2 / (2 * k)) ≤ 2 / k * η := by
    have h6 : |as * x ^ 2 / (2 * k)| ≤ 2 / k * η := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_pos (by positivity : 0 < 2 * k),
        div_le_iff₀ (by positivity)]
      have := mul_le_mul has hx2 (sq_nonneg x) (le_trans (abs_nonneg _) has)
      have e : 2 / k * η * (2 * k) = η * 4 := by field_simp; ring
      linarith
    linarith [neg_abs_le (as * x ^ 2 / (2 * k))]
  have h7 : ε ≤ η := le_trans (le_abs_self ε) hε
  have e : η * (4 * a / k + 2 / k + 1) = 4 * a / k * η + 2 / k * η + η := by ring
  have e2 : -(d * a / k) = -(d * a / (2 * k)) - d * a / (2 * k) := by field_simp; ring
  linarith

/-! ### Corollary `coldgradv5:physical` -/

/-- **Corollary `coldgradv5:physical`, the zero-Cauchy operator.** With
`𝒱F = coldK a L F`, `m_ν = e^{-aLx²/2}`: if `m_ν|F| ≤ S` on `[0, ξ]`, then
`m_ν(ξ)|𝒱F(ξ)| ≤ Lξ²S`. -/
theorem volterra_weighted_sup {a L ξ S : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hξ : 0 ≤ ξ) {F : ℝ → ℝ}
    (hF : Continuous F) (hS : ∀ x ∈ Icc 0 ξ, gw (a * L) x * |F x| ≤ S) :
    gw (a * L) ξ * |coldK a L F ξ| ≤ L * ξ ^ 2 * S := by
  have h1 := coldK_L1 ha hL hξ hF
  have h2 : ∫ s in (0 : ℝ)..ξ, gw (a * L) s * |F s| ≤ ξ * S := by
    have hc : Continuous fun s => gw (a * L) s * |F s| :=
      (continuous_gw _).mul (continuous_abs.comp hF)
    have := intervalIntegral.integral_mono_on (μ := volume) (f := fun s => gw (a * L) s * |F s|)
      (g := fun _ => S) hξ (hc.intervalIntegrable 0 ξ) (intervalIntegrable_const (c := S)) hS
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    linarith
  calc gw (a * L) ξ * |coldK a L F ξ| ≤ ξ * L * ∫ s in (0 : ℝ)..ξ, gw (a * L) s * |F s| := h1
    _ ≤ ξ * L * (ξ * S) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = L * ξ ^ 2 * S := by ring

end ThermoBlowup
