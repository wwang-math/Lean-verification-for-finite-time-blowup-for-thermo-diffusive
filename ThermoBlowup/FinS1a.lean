/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track S (Part S-a1): `Need.profile_H1_H9_Q Φ.PF` (N8)

Assembles `Dyn.VIIB.Need.profile_H1_H9_Q Φ.PF` for `Φ : FinalData ν wPin` from:
- `canon_profileHypH1_H9_uniform` (`FinS1a0.lean`),
- `qualHypQ'_cont_final` (`DynPF4.canon_qualHypQ'_at`),
- `qualHypQ_final` (`Φ.isNamed.mode_bounds` + `Φ.isNamed.columns_classical`).
-/
import ThermoBlowup.FinalFamily
import ThermoBlowup.FinS1a0
import ThermoBlowup.DynPF4
import ThermoBlowup.DynVIIB3c1

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Dyn.Final.S

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.PF ThermoBlowup.Modes

/-- The derivative at `0` of any even function `f : ℝ → ℝ` is `0`. -/
lemma deriv_even_zero {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x) : deriv f 0 = 0 := by
  by_cases hd : DifferentiableAt ℝ f 0
  · have h0 : HasDerivAt f (deriv f 0) (-(0 : ℝ)) := by rw [neg_zero]; exact hd.hasDerivAt
    have h1 := h0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have h2 : f ∘ Neg.neg = f := funext heven
    rw [h2] at h1
    linarith [h1.deriv]
  · exact deriv_zero_of_not_differentiableAt hd

/-- `QualHypQ'_cont` holds for `Φ.PF.coupled β hβ` for all large `β`. -/
theorem qualHypQ'_cont_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧
      ∀ β (hβ : Φ.β₁ ≤ β), βstar ≤ β → Dyn.VIIB.QualHypQ'_cont (Φ.PF.coupled β hβ) := by
  obtain ⟨β₀, _, hQ'⟩ := canon_qualHypQ'_at
  refine ⟨max Φ.β₁ β₀, le_max_left _ _, fun β hβ hβs => ?_⟩
  intro lam Y gu gv hlam hgu hgv ⟨Cg, kg, hgb⟩ heq
  obtain ⟨CY, hCY⟩ := hQ' β ((le_max_right _ _).trans hβs) ν ⟨Φ.hν1, Φ.hν2.le⟩
    (Φ.PF.coupled β hβ) lam Cg kg gu gv hlam hgu.continuousOn hgv.continuousOn hgb Y heq
  exact ⟨CY, kg, hCY⟩

/-- `QualHypQ` holds for all five modes of `Φ.PF` for all large `β`. -/
theorem qualHypQ_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧
      ∀ β (hβ : Φ.β₁ ≤ β), βstar ≤ β → ∀ j : ModeIdx, QualHypQ (Φ.PF.five β hβ) j := by
  obtain ⟨C, n, β₁, hC, hmb⟩ := Φ.isNamed.mode_bounds
  obtain ⟨β₂, hcl⟩ := Φ.isNamed.columns_classical
  refine ⟨max Φ.β₁ (max β₁ β₂), le_max_left _ _, fun β hβ hβs j => ?_⟩
  have hb1 : β₁ ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβs
  have hb2 : β₂ ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβs
  obtain ⟨hcnU, hcnV⟩ := hcl β hβ hb2 j
  set S := Φ.PF.five β hβ
  refine ⟨C * refA ν β ^ n * (refP ν β + refP ν β ^ 3), fun x hx => ?_⟩
  obtain ⟨hv, hd⟩ := hmb β hβ hb1 j x hx
  have hdu : |deriv (S.phiU j) x| ≤ |phiU1 S j x| := by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · rw [deriv_even_zero (fun t => by unfold FiveModeData.phiU; simp [abs_neg]), abs_zero]
      exact abs_nonneg _
    · rw [(hcnU.deriv1 x hpos).deriv]
  have hdv : |deriv (S.phiV j) x| ≤ |phiV1 S j x| := by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · rw [deriv_even_zero (fun t => by unfold FiveModeData.phiV; simp [abs_neg]), abs_zero]
      exact abs_nonneg _
    · rw [(hcnV.deriv1 x hpos).deriv]
  linarith only [hv, hd, hdu, hdv]

/-- **Track S-a1 headline theorem (`N8`)**: `Dyn.VIIB.Need.profile_H1_H9_Q Φ.PF` holds unconditionally
for every `Φ : FinalData ν wPin`. -/
theorem profile_H1_H9_Q_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    Dyn.VIIB.Need.profile_H1_H9_Q Φ.PF := by
  intro hν1 hν2
  obtain ⟨Np₀, ch₀, Cf₀, cf₀, ηh₀, hch, hCf, hcf, hc0, hProf⟩ := canon_profileHypH1_H9_uniform
  obtain ⟨βQ', hβQ'_min, hQ'⟩ := qualHypQ'_cont_final Φ
  obtain ⟨βQ, hβQ_min, hQ⟩ := qualHypQ_final Φ
  refine ⟨Np₀, ch₀, Cf₀, cf₀, ηh₀, hch, hCf, hcf, hc0, fun C => ?_⟩
  obtain ⟨βP, hP⟩ := hProf C
  refine ⟨max βP (max βQ' βQ), le_trans hβQ'_min ((le_max_left _ _).trans (le_max_right _ _)),
    fun β hβ hβs => ?_⟩
  exact ⟨hP β ((le_max_left _ _).trans hβs) ν ⟨by linarith only [hν1], hν2.le⟩,
    hQ' β hβ (((le_max_left _ _).trans (le_max_right _ _)).trans hβs),
    fun j _ => hQ β hβ (((le_max_right _ _).trans (le_max_right _ _)).trans hβs) j⟩

end ThermoBlowup.Dyn.Final.S
