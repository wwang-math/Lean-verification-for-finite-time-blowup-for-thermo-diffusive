/-
# The exact reaction mass (Lemma `centralprojv4:profile`, second display)

> **Lemma `centralprojv4:profile`.** For the constructed family,
> `‖F - 1‖_X + ‖F'‖_X ≤ N(a)P^{-1/2}` and
> `∫₀^∞ r(x)m(x) dx = 2aM_a`, `‖√r h₀‖_X = √(2a)`.

Here `m = e^{-ax²/2}` (`gw a`), `M_a = ∫₀^∞ m`, `h₀ = M_a^{-1/2}`. The paper proves the mass
identity by integrating the temperature equation `(mw')' = m(2a - r)`: the flux `mw'` vanishes at
`0` and tends to `0` at infinity (by the hot asymptotics `w' = -2/x + o(1/x)`). `reaction_mass`
is that integration; the equation, written as `w'' - axw' = 2a - r` on `(0, ∞)`, `w'(0) = 0`,
`mw' → 0` and `rm ∈ L¹` are the hypotheses. The Gaussian closeness `‖F - 1‖_X + ‖F'‖_X ≤
N(a)P^{-1/2}`, which compares `F` with a Kummer function, is not formalized.
-/
import ThermoBlowup.GaussPoincare
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open Real Set Filter MeasureTheory Topology

namespace ThermoBlowup

/-- **Lemma `centralprojv4:profile`, the exact reaction mass.** If the temperature satisfies
`w'' - axw' = 2a - r` on `(0, ∞)` (that is, `(mw')' = m(2a - r)`), with `w'` continuous at `0`
from the right, `w'(0) = 0`, `mw' → 0` at infinity and `rm ∈ L¹(0, ∞)`, then
`∫₀^∞ rm = 2aM_a`. -/
theorem reaction_mass {a : ℝ} (ha : 0 < a) {w' w'' r : ℝ → ℝ}
    (hw' : ∀ x, 0 < x → HasDerivAt w' (w'' x) x) (hc0 : ContinuousWithinAt w' (Ici 0) 0)
    (hw0 : w' 0 = 0) (heq : ∀ x, 0 < x → w'' x - a * x * w' x = 2 * a - r x)
    (hinf : Tendsto (fun x => gw a x * w' x) atTop (𝓝 0))
    (hr : IntegrableOn (fun x => r x * gw a x) (Ioi 0)) :
    ∫ x in Ioi 0, r x * gw a x = 2 * a * ∫ x in Ioi 0, gw a x := by
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun y => gw a y * w' y)
      (2 * a * gw a x - r x * gw a x) x := by
    intro x hx
    have h := (hasDerivAt_gw a x).mul (hw' x hx)
    refine h.congr_deriv ?_
    have := heq x hx
    linear_combination gw a x * this
  have hcont : ContinuousWithinAt (fun y => gw a y * w' y) (Ici 0) 0 :=
    (continuous_gw a).continuousWithinAt.mul hc0
  have hint : IntegrableOn (fun x => 2 * a * gw a x - r x * gw a x) (Ioi 0) :=
    ((integrableOn_gw ha).const_mul (2 * a)).sub hr
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hinf
  rw [hw0, mul_zero, sub_zero, integral_sub ((integrableOn_gw ha).const_mul (2 * a)) hr,
    integral_const_mul] at hftc
  linarith

/-- **Lemma `centralprojv4:profile`, the normalized form.** With `h₀ = M_a^{-1/2}` and `r ≥ 0`,
`‖√r h₀‖_X = √(2a)`. -/
theorem reaction_mass_norm {a : ℝ} (ha : 0 < a) {w' w'' r : ℝ → ℝ}
    (hw' : ∀ x, 0 < x → HasDerivAt w' (w'' x) x) (hc0 : ContinuousWithinAt w' (Ici 0) 0)
    (hw0 : w' 0 = 0) (heq : ∀ x, 0 < x → w'' x - a * x * w' x = 2 * a - r x)
    (hinf : Tendsto (fun x => gw a x * w' x) atTop (𝓝 0))
    (hr : IntegrableOn (fun x => r x * gw a x) (Ioi 0)) (hr0 : ∀ x, 0 < x → 0 ≤ r x) :
    √(∫ x in Ioi 0, (√(r x) * (∫ y in Ioi 0, gw a y) ^ (-(1 / 2 : ℝ))) ^ 2 * gw a x) =
      √(2 * a) := by
  set M := ∫ y in Ioi 0, gw a y with hM
  have hM0 : 0 < M := integral_gw_pos ha
  have hmass := reaction_mass ha hw' hc0 hw0 heq hinf hr
  rw [← hM] at hmass
  have hpow : (M ^ (-(1 / 2 : ℝ))) ^ 2 = M⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hM0.le]; norm_num; exact rpow_neg_one M
  have e : ∫ x in Ioi 0, (√(r x) * M ^ (-(1 / 2 : ℝ))) ^ 2 * gw a x =
      ∫ x in Ioi 0, M⁻¹ * (r x * gw a x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [mul_pow, sq_sqrt (hr0 x hx), hpow]; ring
  rw [e, integral_const_mul, hmass]
  congr 1
  field_simp

end ThermoBlowup
