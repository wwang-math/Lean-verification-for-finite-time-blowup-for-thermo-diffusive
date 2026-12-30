/-
# The absolute estimate `profile:bridge-result`

For the constructed family, the relative estimate of Lemma `extcutv4:relative` also gives the
absolute estimate on the same strip: since `q ≤ 1/2` and `ϑ(η) ≤ 1 + |η|`,

`|q_β(η) - q(η)| + |f_β(η) - ϑ(η)| ≤ 2Ca⁶(1 + |η|)/P` on `|η| ≤ K log P` (`ext_bridge`).
-/
import ThermoBlowup.RelFinal

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- **Equation `profile:bridge-result`** for the constructed family. -/
theorem ext_bridge (hF : ColdFamily K K') {Kc : ℝ} (hK : 0 < Kc) :
    ∃ C : ℝ, 0 < C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ y ∈ (matchData K K' β ν).box, (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        ∀ η, |η| ≤ Kc * log (asmP K K' β ν y ξm) →
          |momQ K K' β ν y (asmP K K' β ν y ξm) η - innerQ η| +
              |momF K K' β ν y (asmP K K' β ν y ξm) η - innerTheta η| ≤
            C * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξm * (1 + |η|) := by
  obtain ⟨C, hC, β₀, h⟩ := ext_relative hF hK
  refine ⟨2 * C, by positivity, β₀, fun β hβ ν hν y hy hG => ?_⟩
  obtain ⟨ξm, hξm, hmax, hη⟩ := h β hβ ν hν y hy hG
  refine ⟨ξm, hξm, hmax, fun η hηK => ?_⟩
  obtain ⟨h1, -⟩ := hη η hηK
  set X := C * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξm with hX
  have hq0 : 0 < innerQ η := by unfold innerQ; positivity
  have hq1 : innerQ η ≤ 1 / 2 := by
    unfold innerQ
    have : exp (-innerTheta η) ≤ 1 := exp_le_one_iff.mpr (by linarith [innerTheta_pos η])
    linarith
  have hθ0 := innerTheta_pos η
  have hθ1 := innerTheta_le_one_add_abs η
  have hA := abs_nonneg (asmF' K K' β ν y (1 + (η - innerC0) / asmP K K' β ν y ξm) /
    asmP K K' β ν y ξm / -thw η - 1)
  have hQ : |momQ K K' β ν y (asmP K K' β ν y ξm) η / innerQ η - 1| ≤ X := by
    have := abs_nonneg (momF K K' β ν y (asmP K K' β ν y ξm) η / innerTheta η - 1); linarith
  have hF' : |momF K K' β ν y (asmP K K' β ν y ξm) η / innerTheta η - 1| ≤ X := by
    have := abs_nonneg (momQ K K' β ν y (asmP K K' β ν y ξm) η / innerQ η - 1); linarith
  have hX0 : 0 ≤ X := (abs_nonneg _).trans hQ
  have e1 : momQ K K' β ν y (asmP K K' β ν y ξm) η - innerQ η =
      innerQ η * (momQ K K' β ν y (asmP K K' β ν y ξm) η / innerQ η - 1) := by
    field_simp
  have e2 : momF K K' β ν y (asmP K K' β ν y ξm) η - innerTheta η =
      innerTheta η * (momF K K' β ν y (asmP K K' β ν y ξm) η / innerTheta η - 1) := by
    field_simp
  rw [e1, e2, abs_mul, abs_mul, abs_of_pos hq0, abs_of_pos hθ0]
  have k1 := mul_le_mul hq1 hQ (abs_nonneg _) (by norm_num)
  have k2 := mul_le_mul hθ1 hF' (abs_nonneg _) (by positivity)
  have k3 : 0 ≤ X * |η| := mul_nonneg hX0 (abs_nonneg _)
  have e3 : 2 * C * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξm * (1 + |η|) = 2 * X * (1 + |η|) := by
    rw [hX]; ring
  rw [e3]
  nlinarith

end ThermoBlowup
