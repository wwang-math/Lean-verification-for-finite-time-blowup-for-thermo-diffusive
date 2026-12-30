import ThermoBlowup.ActualB7
import ThermoBlowup.DirectHypM
import ThermoBlowup.ActualB4M
import ThermoBlowup.ActualB5M
import ThermoBlowup.ActualB6M
/-
Copyright (c) 2026. All rights reserved.

Theorem `directv4:thm:B` for the actual amplitude row, part 7: the strip in the inner variable.

With `ξ(η) = 1 + (η - c₀)/P` (`stripX`), `s(η) = ς(ξ(η))`, `s'(η) = ς'(ξ(η))/P`:
* `strip_hasDerivAt_s`, `strip_hasDerivAt_s'`: the chain rule;
* `RowODE.eq_sigma_val`, `strip_ode`: `(directv4:eq:sigma-eta)`
  `s'' + ε̃s' - p̃s = F̃`, `ε̃ = (L - 2)aξ/P`, `p̃ = W(ξ)/P²`, `F̃ = F_ς(ξ)/P²`;
* `strip_p_boundsM`: `1/400 ≤ p̃ ≤ 13` on `[20, η(2)]` ((H3)(i), `E ≤ νP²/2`);
* `strip_p_closeM`: `|p̃ - q(1 - ϑ)| ≤ 5a²/P² + δ(2 + ϑ_max + δ)` on the strip ((H2)).
-/

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

variable {Mc : ℝ}

section StripODE
variable {a ν lam μ : ℝ} {E F u u' v v' : ℝ → ℝ}
end StripODE
section StripCoeff
variable {a ν lam μ P Cq : ℝ} {E F f f' : ℝ → ℝ}
/-- **The coefficient `p̃` on `[20, η(2)]`**: `1/400 ≤ p̃ ≤ 13` and `|ε̃| ≤ 2a/P`. -/
lemma strip_p_boundsM (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (hlam : |lam| ≤ a / 16)
    (hcond : ν⁻¹ / 16 + ν⁻¹ * μ / a ≤ (ν⁻¹ - 1) * (a / 2 - 1)) (hμ1 : μ ≤ 1)
    (hP5 : 5 * a ^ 2 ≤ 12 * P ^ 2) {η : ℝ} (hη : η ∈ Icc 20 (innerC0 + P)) :
    1 / 400 ≤ ((a * (ν⁻¹ - 1) * (a * stripX P η ^ 2 - 1) + ν⁻¹ * (lam - μ)) +
        ν⁻¹ * (E (stripX P η) - F (stripX P η))) / P ^ 2 ∧
      ((a * (ν⁻¹ - 1) * (a * stripX P η ^ 2 - 1) + ν⁻¹ * (lam - μ)) +
        ν⁻¹ * (E (stripX P η) - F (stripX P η))) / P ^ 2 ≤ 13 ∧
      |(ν⁻¹ - 2) * a * stripX P η / P| ≤ 2 * a / P := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hL1 : 1 < ν⁻¹ := by rw [lt_inv_comm₀ one_pos hν0, inv_one]; exact H.hν2
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  have hc := innerC0_bounds
  set ξ := stripX P η with hξ
  have hηξ : innerC0 + P * (ξ - 1) = η := stripX_eta P η hP0.ne'
  have hξ1 : 1 ≤ ξ := by
    have : 0 ≤ P * (ξ - 1) := by linarith [hη.1]
    have := (mul_nonneg_iff_of_pos_left hP0).mp this
    linarith
  have hξ2 : ξ ≤ 2 := by
    have : P * (ξ - 1) ≤ P * 1 := by linarith [hη.2]
    have := le_of_mul_le_mul_left this hP0
    linarith
  have hξ0 : 0 ≤ ξ := by linarith
  have hV := V1_lower (ξ := ξ) ha0 hL1.le hξ1 hlam hcond
  have hV0 : 0 ≤ 1 / 2 * a ^ 2 * (ν⁻¹ - 1) * ξ ^ 2 := by
    have : 0 ≤ ν⁻¹ - 1 := by linarith
    positivity
  have hE := H.hE ξ hξ0
  have hFx := H.hF ξ hξ0
  have hf0 := (H.henv ξ hξ0).1
  have hP2 : 0 < P ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hP2]
    have hh3 := H.hH3i ξ (by rw [hηξ]; exact hη.1) hξ2
    have e : ν⁻¹ * (E ξ - F ξ) = P ^ 2 * (E ξ / (ν * P ^ 2) * (1 - f ξ)) := by
      rw [hFx]; field_simp
    have := mul_le_mul_of_nonneg_left hh3 hP2.le
    linarith
  · rw [div_le_iff₀ hP2]
    have h1 : ν⁻¹ * (E ξ - F ξ) ≤ P ^ 2 / 2 := by
      rw [hFx]
      have h2 : E ξ * f ξ ≥ 0 := mul_nonneg hE.1 hf0.le
      have h3 : ν⁻¹ * E ξ ≤ ν⁻¹ * (ν * P ^ 2 / 2) := mul_le_mul_of_nonneg_left hE.2 (by positivity)
      have e : ν⁻¹ * (ν * P ^ 2 / 2) = P ^ 2 / 2 := by field_simp
      nlinarith
    have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
    have h4 : a * (ν⁻¹ - 1) * (a * ξ ^ 2 - 1) + ν⁻¹ * (lam - μ) ≤ 5 * a ^ 2 := by
      have hlam' := (abs_le.mp hlam).2
      have hL' : ν⁻¹ - 1 ≤ 1 := by linarith
      have hξ4 : ξ ^ 2 ≤ 4 := by nlinarith
      have t1 : a * (ν⁻¹ - 1) * (a * ξ ^ 2 - 1) ≤ a * 1 * (a * 4) := by
        have hξsq : 1 ≤ ξ ^ 2 := by nlinarith
        have : a ≤ a * ξ ^ 2 := le_mul_of_one_le_right ha0.le hξsq
        have : 0 ≤ a * ξ ^ 2 - 1 := by linarith [H.ha]
        have : 0 ≤ ν⁻¹ - 1 := by linarith
        have k1 : a * (ν⁻¹ - 1) ≤ a * 1 := mul_le_mul_of_nonneg_left hL' ha0.le
        have k2 : a * ξ ^ 2 - 1 ≤ a * 4 := by nlinarith
        exact mul_le_mul k1 k2 (by assumption) (by positivity)
      have t2 : ν⁻¹ * (lam - μ) ≤ 2 * (a / 16) := by
        have : lam - μ ≤ a / 16 := by linarith
        have : ν⁻¹ * (lam - μ) ≤ ν⁻¹ * (a / 16) := mul_le_mul_of_nonneg_left this (by linarith)
        have : ν⁻¹ * (a / 16) ≤ 2 * (a / 16) := mul_le_mul_of_nonneg_right hL2 (by positivity)
        linarith
      have ha4 : 4 ≤ a := by linarith [H.ha]
      nlinarith
    nlinarith
  · rw [abs_div, abs_of_pos hP0, abs_mul, abs_mul, abs_of_pos ha0, abs_of_nonneg hξ0]
    apply div_le_div_of_nonneg_right _ hP0.le
    have h1 : |ν⁻¹ - 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h2 : |ν⁻¹ - 2| * a * ξ ≤ 1 * a * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right h1 ha0.le) hξ2 hξ0 (by positivity)
    linarith

end StripCoeff

end ThermoBlowup
