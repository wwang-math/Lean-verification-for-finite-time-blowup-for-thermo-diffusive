/-
# The sign of the exterior reference forcing (Lemma `hottempv5:forcing`)

> **Lemma `hottempv5:forcing`.** For any fixed `A_* > 0`, enlarge `K_h` first. The actual profile
> then satisfies, on `x ≥ b_h`, `|y_h + 2 log x| ≤ C₀`, `|ẇ₀| ≤ C₀`,
> `0 ≤ r = LEf ≤ P_b^{-A_*}x^{-7/4}` and `|F_{a,v}| ≤ C₀/(ax²) + P_b^{-A_*}x^{-7/4}`. Let
> `g = -r - eẇ₀ + εy_h + cF_{a,v}`. There is a fixed `C₁` such that
> `g ≤ ε(C₁ - 2 log x) + |c|(C₁/(ax²) + P_b^{-A_*}x^{-7/4})` and
> `g ≥ -P_b^{-A_*}x^{-7/4} - ε(C₁ + 2 log x) - |c|(C₁/(ax²) + P_b^{-A_*}x^{-7/4})`.
> In particular the non-phase part of the upper forcing is at most `-ε` once
> `x ≥ R_* = exp((C₁+1)/2)`.

The hot shape and tail estimates (`hottempv5:hotshape`, `hottempv5:tailshape`) come from
Lemma `hotfuelv5:profile` and the cut choice; they are the hypotheses here, together with
`0 ≤ e ≤ ε`. The proof is the paper's: keep the sign of `εy_h` and drop `-r` in the upper bound.
The constant is explicit, `C₁ = 2C₀`.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real

namespace ThermoBlowup

/-- **Lemma `hottempv5:forcing`.** -/
theorem hot_forcing_sign {C₀ ε e c a P A bh : ℝ} {yh w0dot r Fav : ℝ → ℝ} (hbh : 0 < bh)
    (ha : 0 < a) (he0 : 0 ≤ e) (heε : e ≤ ε)
    (hyh : ∀ x, bh ≤ x → |yh x + 2 * log x| ≤ C₀) (hw : ∀ x, bh ≤ x → |w0dot x| ≤ C₀)
    (hr : ∀ x, bh ≤ x → 0 ≤ r x ∧ r x ≤ P ^ (-A) * x ^ (-(7 / 4 : ℝ)))
    (hF : ∀ x, bh ≤ x → |Fav x| ≤ C₀ / (a * x ^ 2) + P ^ (-A) * x ^ (-(7 / 4 : ℝ))) :
    ∃ C₁ : ℝ,
      (∀ x, bh ≤ x →
        -r x - e * w0dot x + ε * yh x + c * Fav x ≤
            ε * (C₁ - 2 * log x) + |c| * (C₁ / (a * x ^ 2) + P ^ (-A) * x ^ (-(7 / 4 : ℝ))) ∧
          -(P ^ (-A) * x ^ (-(7 / 4 : ℝ))) - ε * (C₁ + 2 * log x) -
              |c| * (C₁ / (a * x ^ 2) + P ^ (-A) * x ^ (-(7 / 4 : ℝ))) ≤
            -r x - e * w0dot x + ε * yh x + c * Fav x) ∧
      ∀ x, exp ((C₁ + 1) / 2) ≤ x → ε * (C₁ - 2 * log x) ≤ -ε := by
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (hw bh le_rfl)
  have hε : 0 ≤ ε := he0.trans heε
  refine ⟨2 * C₀, fun x hx => ?_, fun x hx => ?_⟩
  · have hx0 : 0 < x := lt_of_lt_of_le hbh hx
    obtain ⟨hr0, hr1⟩ := hr x hx
    have hy := abs_le.mp (hyh x hx)
    have hwx := hw x hx
    set Q := P ^ (-A) * x ^ (-(7 / 4 : ℝ)) with hQ
    have hax : 0 < a * x ^ 2 := by positivity
    have hC : C₀ / (a * x ^ 2) ≤ 2 * C₀ / (a * x ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) hax.le
    have hew : |e * w0dot x| ≤ ε * C₀ := by
      rw [abs_mul, abs_of_nonneg he0]
      exact mul_le_mul heε hwx (abs_nonneg _) hε
    have hew' := abs_le.mp hew
    have hcF : |c * Fav x| ≤ |c| * (2 * C₀ / (a * x ^ 2) + Q) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hF x hx).trans (by linarith)) (abs_nonneg _)
    have hcF' := abs_le.mp hcF
    have hyu : ε * yh x ≤ ε * (C₀ - 2 * log x) :=
      mul_le_mul_of_nonneg_left (by linarith) hε
    have hyl : ε * (-C₀ - 2 * log x) ≤ ε * yh x :=
      mul_le_mul_of_nonneg_left (by linarith) hε
    constructor
    · nlinarith
    · nlinarith
  · have hlog : (2 * C₀ + 1) / 2 ≤ log x := by
      rw [le_log_iff_exp_le (lt_of_lt_of_le (exp_pos _) hx)]; exact hx
    have : 2 * C₀ - 2 * log x ≤ -1 := by linarith
    nlinarith

end ThermoBlowup
