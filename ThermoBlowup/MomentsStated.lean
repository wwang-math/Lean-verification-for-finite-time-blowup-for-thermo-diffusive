/-
Copyright (c) 2026. All rights reserved.

# Proposition `momv4:theorem`, as stated, for the constructed family

The assertions of Proposition `momv4:theorem` are proved separately in `Moments.lean`,
`MomentsTail.lean`, `MomentsCold.lean` and `MomentsFourth.lean`, each with its own maximizer `ξ_m`
of `w`. The scale `P = (2e^{max w}/ν)^{1/2}` depends only on `max w`, so all of them hold for one
maximizer; this file states the proposition as one theorem.
-/
import ThermoBlowup.MomentsFourth

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- Two maximizers of `w` give the same scale `P`. -/
lemma asmP_eq_of_maxima {β ν : ℝ} {y : V5} {ξ₁ ξ₂ : ℝ} (h₁ : 0 ≤ ξ₁) (h₂ : 0 ≤ ξ₂)
    (hm₁ : ∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξ₁)
    (hm₂ : ∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξ₂) :
    asmP K K' β ν y ξ₁ = asmP K K' β ν y ξ₂ := by
  unfold asmP
  rw [le_antisymm (hm₂ ξ₁ h₁) (hm₁ ξ₂ h₂)]

/-- **Proposition `momv4:theorem`, as stated, for the constructed family.** With `P` the scale of
the maximum of `w`, `x(η) = 1 + (η - c₀)/P`, `q_β = e^{w(x)}/(νP²)`, `f_β = f(x)`, `q₀ = ½e^{-ϑ}`:
for every `δ > 0` and `B > 0` there is `K_B` such that for all large `β`, uniformly in
`ν ∈ [1/2, 1]`, at the matching zero,
`|∫_{c₀-P}^∞ q_βf_β - 1| ≤ δ` (`momv4:mass`),
`|∫_{c₀-P}^{P/2} η⁴q_βf_β - ∫_ℝ η⁴q₀ϑ| ≤ δ` with `η⁴q₀ϑ` integrable (`momv4:fourth`),
`∫_{c₀-P}^0(1 + |η|)²|q_β - q₀| + ∫_{-∞}^{c₀-P}(1 + |η|)²q₀ ≤ δ` (`momv4:cold`),
`q_β ≥ 1/9` on `[0, P]`, `∫_0^∞ q_β ≤ 15P`, `P²∫_{P/2}^∞ q_βf_β ≤ 2400/β³` (`momv4:hot`), and
`√(e^w) + √(Le^wf) ≤ P^{-B}` for `0 ≤ ξ ≤ 1 - K_B log P/P` (`momv4:cold-tail`, `L = 1/ν`). -/
theorem momv4_theorem_family (hF : ColdFamily K K') :
    Integrable (fun η => η ^ 4 * (innerQ η * innerTheta η)) ∧
    ∀ δ > 0, ∀ B : ℝ, 0 < B → ∃ KB β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ y ∈ (matchData K K' β ν).box, (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        |(∫ η in Ioi (innerC0 - asmP K K' β ν y ξm),
            momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) -
          1| ≤ δ ∧
        |(∫ η in (innerC0 - asmP K K' β ν y ξm)..(asmP K K' β ν y ξm / 2),
            η ^ 4 * (momQ K K' β ν y (asmP K K' β ν y ξm) η *
              momF K K' β ν y (asmP K K' β ν y ξm) η)) -
          ∫ η, η ^ 4 * (innerQ η * innerTheta η)| ≤ δ ∧
        (∫ η in (innerC0 - asmP K K' β ν y ξm)..0,
            (1 + |η|) ^ 2 * |momQ K K' β ν y (asmP K K' β ν y ξm) η - innerQ η|) +
          ∫ η in Iic (innerC0 - asmP K K' β ν y ξm), (1 + |η|) ^ 2 * innerQ η ≤ δ ∧
        (∀ η ∈ Icc 0 (asmP K K' β ν y ξm), 1 / 9 ≤ momQ K K' β ν y (asmP K K' β ν y ξm) η) ∧
        ∫ η in Ioi 0, momQ K K' β ν y (asmP K K' β ν y ξm) η ≤ 15 * asmP K K' β ν y ξm ∧
        asmP K K' β ν y ξm ^ 2 * ∫ η in Ioi (asmP K K' β ν y ξm / 2),
          momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η ≤
          2400 / β ^ 3 ∧
        ∀ ξ ∈ Icc 0 (1 - KB * log (asmP K K' β ν y ξm) / asmP K K' β ν y ξm),
          √(exp (asmW K K' β ν y ξ)) + √(1 / ν * exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ) ≤
            asmP K K' β ν y ξm ^ (-B) := by
  refine ⟨(mom_fourth hF).1, fun δ hδ B hB => ?_⟩
  obtain ⟨β₁, h1⟩ := mom_mass hF δ hδ
  obtain ⟨β₂, h2⟩ := (mom_fourth hF).2 δ hδ
  obtain ⟨β₃, h3⟩ := mom_cold hF δ hδ
  obtain ⟨β₄, h4⟩ := mom_hot_lower hF
  obtain ⟨β₅, h5⟩ := mom_hot_integral hF
  obtain ⟨β₆, h6⟩ := mom_hot_tail hF
  obtain ⟨KB, β₇, h7⟩ := mom_cold_tail hF hB
  refine ⟨KB, max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) β₇),
    fun β hβ ν hν y hy hG => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ1, hβ2⟩, hβ3, hβ4⟩, ⟨hβ5, hβ6⟩, hβ7⟩ := hβ
  obtain ⟨ξ₁, hξ₁, hm₁, c1⟩ := h1 β hβ1 ν hν y hy hG
  obtain ⟨ξ₂, hξ₂, hm₂, c2⟩ := h2 β hβ2 ν hν y hy hG
  obtain ⟨ξ₃, hξ₃, hm₃, c3⟩ := h3 β hβ3 ν hν y hy hG
  obtain ⟨ξ₄, hξ₄, hm₄, c4⟩ := h4 β hβ4 ν hν y hy hG
  obtain ⟨ξ₅, hξ₅, hm₅, c5⟩ := h5 β hβ5 ν hν y hy hG
  obtain ⟨ξ₆, hξ₆, hm₆, c6⟩ := h6 β hβ6 ν hν y hy hG
  obtain ⟨ξ₇, hξ₇, hm₇, c7⟩ := h7 β hβ7 ν hν y hy hG
  rw [asmP_eq_of_maxima hξ₂ hξ₁ hm₂ hm₁] at c2
  rw [asmP_eq_of_maxima hξ₃ hξ₁ hm₃ hm₁] at c3
  rw [asmP_eq_of_maxima hξ₄ hξ₁ hm₄ hm₁] at c4
  rw [asmP_eq_of_maxima hξ₅ hξ₁ hm₅ hm₁] at c5
  rw [asmP_eq_of_maxima hξ₆ hξ₁ hm₆ hm₁] at c6
  rw [asmP_eq_of_maxima hξ₇ hξ₁ hm₇ hm₁] at c7
  exact ⟨ξ₁, hξ₁, hm₁, c1, c2, c3, c4, c5, c6, c7⟩

end ThermoBlowup
