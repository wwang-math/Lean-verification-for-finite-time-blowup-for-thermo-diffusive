/-
# The limit `∫_{-Z}^Zϑ'qϑ → -1/2` of Theorem `centralpinv4:theorem`

In the proof of Theorem `centralpinv4:theorem` the nonzero coefficient of `d_*` is
`∫_{-Z}^Zϑ'qϑ dη → -½∫_0^∞se^{-s}ds = -1/2`. Here `ϑ' = -√F(ϑ)` (`fundY1`,
`hasDerivAt_innerTheta`) and `qϑ = fundY1'`; the integrand is absolutely integrable on `ℝ` with
integral `-1/2` (`integral_V_dtheta`), so the symmetric truncations converge.
-/
import ThermoBlowup.DirectAlpha
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- **The limit of Theorem `centralpinv4:theorem`**: `∫_{-Z}^Z ϑ'(η)q(η)ϑ(η) dη → -1/2` as
`Z → ∞`, with `ϑ' = -√F(ϑ)` the derivative of the inner profile. -/
theorem centralpin_limit :
    (∀ η, HasDerivAt innerTheta (fundY1 η) η) ∧
    Tendsto (fun Z : ℝ => ∫ η in (-Z)..Z, fundY1 η * innerQ η * innerTheta η) atTop
      (𝓝 (-1 / 2)) := by
  refine ⟨fun η => hasDerivAt_innerTheta η, ?_⟩
  obtain ⟨hI, hV⟩ := integral_V_dtheta
  have e : (fun η => fundY1 η * innerQ η * innerTheta η) = fun η => fundY1' η * fundY1 η := by
    funext η; simp only [innerQ, fundY1']; ring
  rw [e, ← hV]
  exact intervalIntegral_tendsto_integral hI tendsto_neg_atTop_atBot tendsto_id

end ThermoBlowup
