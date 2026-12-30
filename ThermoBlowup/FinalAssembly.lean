import ThermoBlowup.FinalAdmissible
import ThermoBlowup.FinalMainsec
import ThermoBlowup.FinalInit
import ThermoBlowup.FinalCont
import ThermoBlowup.FinalInst
import ThermoBlowup.EvoFinal
import ThermoBlowup.DynVIIC11

/-!
# Theorem A from the remaining statements on the final profile family

Everything that is already proved for the final profile family is inserted into the assembly of Part VII: the existence
of the family, the column statements, the main-section bounds, `rc9:reg`, `rc9:admissible` (from `uc8:familylemma`),
`rc9:chart` and `rc9:initialstate` (from `uc8:familylemma`), `rc9:cont` (for families restricted to large parameters),
`rc9:physical`, `evo:origin`, `evo:terminal`. What remains is listed in the structure `Remaining`; `theoremA_of_remaining` is
Theorem A from it.
-/

open Real Set Filter Topology MeasureTheory
open ThermoBlowup.Dyn ThermoBlowup.Dyn.PF

namespace ThermoBlowup.Dyn.Final

/-- **What remains for Theorem A**, for the final family, one choice of the cuts and one cutoff. -/
structure Remaining {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop where
  cutsK2 : CutsK2 Φ.PF C
  phase : fimiv7_phase_statement' Φ.PF ρ C χ
  weak : uc8_weak_statement' Φ.PF ρ C χ
  amp : uc8_amp_statement' Φ.PF ρ C χ
  outgoing : uc8_outgoing_statement' Φ.PF ρ C χ
  ambient : uc8_ambient_statement' Φ.PF ρ C χ
  familylemma : uc8_familylemma_statement' Φ.PF ρ C χ
  tubeimplies : VIIC.rc9_tubeimplies_statement'' Φ.PF ρ C χ

/-- The remaining statements, uniformly in a window for `ν⁻¹`: for one pin weight, every final family has cuts for which
they hold. -/
def RemainingFinal : Prop :=
  ∃ (wPin : ℝ → ℝ) (ε : ℝ), IsPinWeight wPin ∧ 0 < ε ∧ ∀ {ν : ℝ} (ρ : ℕ), 1 < ν⁻¹ → ν⁻¹ < 1 + ε → 2 ≤ ρ →
    pExp ρ < ν⁻¹ → ∀ Φ : FinalData ν wPin, ∃ (C : CutsData) (χ : ℝ → ℝ), IsPhysCutoff C.R χ ∧ Remaining Φ ρ C χ

/-- The seventeen statements of the assembly of Part VII for the final family. -/
lemma partVII_of_remaining {ν : ℝ} {wPin : ℝ → ℝ} {Φ : FinalData ν wPin} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hF : FinalColumns Φ.PF) (hcont : rc9_cont_statement' Φ.PF ρ C χ) (hχ : IsPhysCutoff C.R χ)
    (h : Remaining Φ ρ C χ) :
    IsPhysCutoff C.R χ ∧ CutsK2 Φ.PF C ∧ ProfileMainsecBounds Φ.PF C ∧ fimiv7_phase_statement' Φ.PF ρ C χ ∧
    uc8_weak_statement' Φ.PF ρ C χ ∧ uc8_amp_statement' Φ.PF ρ C χ ∧ uc8_outgoing_statement' Φ.PF ρ C χ ∧
    uc8_ambient_statement' Φ.PF ρ C χ ∧ uc8_familylemma_statement' Φ.PF ρ C χ ∧
    rc9_admissible_statement' Φ.PF ρ C χ ∧ rc9_reg_statement' Φ.PF ∧ rc9_chart_statement' Φ.PF ρ C χ ∧
    rc9_cont_statement' Φ.PF ρ C χ ∧ VIIC.rc9_tubeimplies_statement'' Φ.PF ρ C χ ∧
    rc9_initialstate_statement' Φ.PF ρ C χ ∧ evo_origin_statement' Φ.PF ρ C χ ∧
    evo_terminal_statement' Φ.PF ρ C χ ∧ VIIC.Need.OriginInputs ν Φ.β₁ :=
  ⟨hχ, h.cutsK2, final_mainsec Φ C, h.phase, h.weak, h.amp, h.outgoing, h.ambient, h.familylemma,
    rc9_admissible_final Φ hF ρ C χ h.familylemma, hF.reg,
    rc9_chart_final Φ hF ρ C χ h.familylemma, hcont, h.tubeimplies,
    rc9_initialstate_final Φ hF ρ C χ h.familylemma, Terminal.evo_origin_final Φ.PF ρ C χ,
    Terminal.evo_terminal_final Φ.PF ρ C χ, canonPF_originInputs ν Φ.β₁⟩

/-- The assembly input of Part VII from the remaining statements. -/
theorem partVII_input (hRem : RemainingFinal) : ∃ εstar : ℝ, 0 < εstar ∧
    ∀ (ν : ℝ) (ρ : ℕ), 2 / 3 < ν → ν < 1 → ν⁻¹ < 1 + εstar → 2 ≤ ρ → pExp ρ < ν⁻¹ →
      ∃ (wPin : ℝ → ℝ) (βmin : ℝ) (PF : ProfileFamily ν wPin βmin) (C : CutsData) (χ : ℝ → ℝ),
        IsPhysCutoff C.R χ ∧ CutsK2 PF C ∧ ProfileMainsecBounds PF C ∧ fimiv7_phase_statement' PF ρ C χ ∧
        uc8_weak_statement' PF ρ C χ ∧ uc8_amp_statement' PF ρ C χ ∧ uc8_outgoing_statement' PF ρ C χ ∧
        uc8_ambient_statement' PF ρ C χ ∧ uc8_familylemma_statement' PF ρ C χ ∧
        rc9_admissible_statement' PF ρ C χ ∧ rc9_reg_statement' PF ∧ rc9_chart_statement' PF ρ C χ ∧
        rc9_cont_statement' PF ρ C χ ∧ VIIC.rc9_tubeimplies_statement'' PF ρ C χ ∧
        rc9_initialstate_statement' PF ρ C χ ∧ evo_origin_statement' PF ρ C χ ∧
        evo_terminal_statement' PF ρ C χ ∧ VIIC.Need.OriginInputs ν βmin := by
  obtain ⟨ε₁, hε₁, hfam⟩ := final_columns
  obtain ⟨wPin, ε₂, hw, hε₂, hR⟩ := hRem
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ν ρ hν1 hν2 hε hρ hpL => ?_⟩
  have hν0 : 0 < ν := by linarith
  have hL1 : 1 < ν⁻¹ := (one_lt_inv₀ hν0).mpr hν2
  obtain ⟨⟨Φ⟩, hcol⟩ := hfam hL1 (hε.trans_le (by linarith [min_le_left ε₁ ε₂])) hw
  -- restrict the family to parameters for which `rc9:cont` holds
  obtain ⟨βc, hc⟩ := rc9_cont_final Φ hρ
  obtain ⟨Φ', hΦ'⟩ : ∃ Φ' : FinalData ν wPin, Φ' = Φ.restrict (le_max_left Φ.β₁ βc) := ⟨_, rfl⟩
  obtain ⟨C, χ, hχ, h⟩ := hR ρ hL1 (hε.trans_le (by linarith [min_le_right ε₁ ε₂])) hρ hpL Φ'
  have hcont : rc9_cont_statement' Φ'.PF ρ C χ := by rw [hΦ']; exact hc _ (le_max_left _ _) (le_max_right _ _) C χ
  exact ⟨wPin, Φ'.β₁, Φ'.PF, C, χ, partVII_of_remaining (hcol Φ') hcont hχ h⟩

/-- **Theorem `rc9:main` from the remaining statements on the final family.** -/
theorem rc9_main_of_remaining (hRem : RemainingFinal) : rc9_main_statement' :=
  VIIC.rc9_main_of_statements'' VIIC.rc9_physical_proved' (partVII_input hRem)

/-- `PaperResults` from the remaining statements on the final family. -/
theorem paperResults_of_remaining (hRem : RemainingFinal) : PaperResults := by
  refine VIIC.paperResults_of_partVII'' VIIC.rc9_physical_proved' ?_
  obtain ⟨ε, hε, h⟩ := partVII_input hRem
  refine ⟨ε, hε, fun ν ρ h1 h2 h3 h4 h5 => ?_⟩
  obtain ⟨w, βm, PF, C, χ, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, -⟩ :=
    h ν ρ h1 h2 h3 h4 h5
  exact ⟨w, βm, PF, C, χ, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17⟩

/-- **Theorem A from the remaining statements on the final family.** -/
theorem theoremA_of_remaining (hRem : RemainingFinal) : TheoremA :=
  theoremA_of_paperResults (paperResults_of_remaining hRem)

/-- **Corollary `evo:vanishing` from the remaining statements on the final family.** -/
theorem evo_vanishing_of_remaining (hRem : RemainingFinal) : evo_vanishing_statement' :=
  evo_vanishing_of_theoremA (theoremA_of_remaining hRem)

end ThermoBlowup.Dyn.Final
