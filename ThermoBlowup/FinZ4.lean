/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track Z (Part 4): Unconditional Final Assembly — `theoremA_proved : TheoremA`

Wires ALL 12 Round 12 helper tracks (`0, K, M, S, C, D, G, T, F, E, A, B`) together with the
integration-side `update1` deliverables (`FinalInst.final_columns` and
`FinalAdmissible.rc9_admissible_final`), proving EVERY main theorem of the paper with **ZERO
hypotheses**, **ZERO `Need.*`**, **ZERO `sorry`**, and strictly standard axioms
(`[propext, Classical.choice, Quot.sound]`):

Headline zero-hypothesis exports in namespace `ThermoBlowup.Dyn.Final`:
- `paperResults_proved : PaperResults`
- `theoremA_proved : TheoremA`
- `rc9_main_proved : rc9_main_statement'` (paper Theorem `rc9:main`, line 30584)
- `evo_vanishing_proved : evo_vanishing_statement'` (paper Corollary `evo:vanishing`, line 30777)
- `sharpness_proved` (sharpness across diffusivities)
- `intervals_proved` (paper Proposition `ct20:intervals`)

Also retains the modular `*_of_integration` variants (which do not use `FinalInst` / `FinalAdmissible`
and instead take the 6 integration-side hypotheses explicitly).
-/
import ThermoBlowup.FinZ3
import ThermoBlowup.FinA2a
import ThermoBlowup.FinB1c
import ThermoBlowup.FinB1d
import ThermoBlowup.FinB2
import ThermoBlowup.FinB4c
import ThermoBlowup.FinB5b
import ThermoBlowup.FinalInst
import ThermoBlowup.FinalAdmissible

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup ThermoBlowup.Dyn

/-! ### 1. Discharging Track B (`uc8:outgoing`, `uc8:ambient`) with Track A (`FinA2a`, `FinA7c`, `FinA8h`) -/

/-- Unconditional `uc8:outgoing` in exact paper cut order (`6 ≤ H → ∃ K_o, K_o ≤ C.Kin`),
combining Track B `FinB4c.uc8_outgoing_final_at_kernelEpsStar` with Track A
`FinA2a.fimiv7_unstableODE_final`. -/
theorem uc8_outgoing_of_tracks {ν : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hν : ν⁻¹ < 1 + K.kernelEpsStar)
    {H : ℝ} (hH : 6 ≤ H) :
    ∃ K_o : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
      C.H = H → K_o ≤ C.Kin → uc8_outgoing_statement' Φ.PF ρ C χ := by
  obtain ⟨K₀, hOut⟩ := B.uc8_outgoing_final_at_kernelEpsStar Φ hν hH
  exact ⟨K₀, fun ρ C χ hCH hKin =>
    hOut ρ C χ hCH hKin (A.fimiv7_unstableODE_final Φ ρ C.R χ)⟩

/-- Unconditional `uc8:ambient` (`FinStmt2.uc8_ambient_final_statement`) in exact paper cut order
(`6 ≤ H → ∃ K_amb, K_amb ≤ C.Kin`), combining Track B `FinB5b.uc8_ambient_final_at_kernelEpsStar`
with Track A `FinA7c.fimiv7_interior_final`, `FinA2a.fimiv7_unstableODE_final`, and
`FinA8h.trajsourcev6_sharpX_final_proved_all`. -/
theorem uc8_ambient_of_tracks {ν : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hν : ν⁻¹ < 1 + K.kernelEpsStar)
    {H : ℝ} (hH : 6 ≤ H) :
    ∃ K_amb : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
      C.H = H → K_amb ≤ C.Kin → uc8_ambient_final_statement Φ.PF ρ C χ := by
  obtain ⟨K₀, hAmb⟩ := B.uc8_ambient_final_at_kernelEpsStar Φ hν hH
  obtain ⟨K_int, _, hInt⟩ := A.fimiv7_interior_final Φ hν hH
  obtain ⟨K_sharp, _, hSharp⟩ := A.trajsourcev6_sharpX_final_proved_all Φ hν hH
  refine ⟨max K₀ (max K_int K_sharp), fun ρ C χ hCH hKin => ?_⟩
  exact hAmb ρ C χ hCH
    ((le_max_left K₀ _).trans hKin)
    (hInt ρ C χ hCH (((le_max_left K_int K_sharp).trans (le_max_right K₀ _)).trans hKin))
    (A.fimiv7_unstableODE_final Φ ρ C.R χ)
    (hSharp ρ C χ hCH (((le_max_right K_int K_sharp).trans (le_max_right K₀ _)).trans hKin))

/-! ### 2. Full ZERO-HYPOTHESIS Part VII assembly (combining all helper tracks + `update1`) -/

/-- All Part VII final statements and `OriginInputs` on a uniform diffusivity window
`ν⁻¹ < 1 + εstar`, with **ZERO hypotheses** (combining `FinalInst.final_columns`,
`FinalAdmissible.rc9_admissible_final`, and all Round 12 helper tracks). -/
theorem finalPartVII_and_origin_proved :
    ∃ εstar : ℝ, 0 < εstar ∧
      ∀ (ν : ℝ) (ρ : ℕ), 2 / 3 < ν → ν < 1 → ν⁻¹ < 1 + εstar → 2 ≤ ρ → pExp ρ < ν⁻¹ →
        ∃ (wPin : ℝ → ℝ) (βmin : ℝ) (PF : ProfileFamily ν wPin βmin) (C : CutsData) (χ : ℝ → ℝ),
          FinalPartVIIStatements PF ρ C χ ∧ Dyn.VIIC.Need.OriginInputs ν βmin := by
  -- Step 1: Fix smooth pin weight `wPin₀` and uniform diffusivity window `εstar` BEFORE `ν, ρ, C`
  obtain ⟨wPin₀, hwPin₀⟩ := exists_pinWeight
  obtain ⟨ε_col, hε_col_pos, hcol_all⟩ := final_columns
  obtain ⟨ε_ker, hker_win⟩ := K.kernelWindow_proved hwPin₀
  refine ⟨min ε_col (min ε_ker K.kernelEpsStar),
    lt_min hε_col_pos (lt_min hker_win.pos K.kernelEpsStar_pos), ?_⟩
  intro ν ρ hν1 hν2 hε_lt _hρ hpL
  have hν0 : 0 < ν := by linarith only [hν1]
  have hL1 : 1 < ν⁻¹ := one_lt_inv_iff₀.mpr ⟨hν0, hν2⟩
  have hL2_col : ν⁻¹ < 1 + ε_col :=
    lt_of_lt_of_le hε_lt (by linarith [min_le_left ε_col (min ε_ker K.kernelEpsStar)])
  have hL2_ker : ν⁻¹ < 1 + K.kernelEpsStar :=
    lt_of_lt_of_le hε_lt
      (by linarith [min_le_right ε_col (min ε_ker K.kernelEpsStar),
                    min_le_right ε_ker K.kernelEpsStar])
  -- Step 2: Instantiate the final profile family `Φ` and `FinalColumns Φ.PF` unconditionally
  obtain ⟨⟨Φ⟩, hF_all⟩ := hcol_all hL1 hL2_col hwPin₀
  have hF : FinalColumns Φ.PF := hF_all Φ
  -- Step 3: Choose cuts in strict paper order (`ROUND12_OVERVIEW.md` §3):
  -- Level 1: `H = 6, Jsp = 4, H0 = 8, R = 1, Kminus = 1, Kplus = 2`
  have hH : (6 : ℝ) ≤ 6 := le_rfl
  have hJsp : (4 : ℝ) ≤ 4 := le_rfl
  have hH0 : (8 : ℝ) ≤ 8 := le_rfl
  have hR : (0 : ℝ) < 1 := one_pos
  have hKm : (0 : ℝ) < 1 := one_pos
  have hKmp : (1 : ℝ) ≤ 2 := by norm_num
  -- Level 2 (`Kf`): Track S (`cutsK2_final`)
  obtain ⟨Kf_S, hKf_S⟩ := S.cutsK2_final Φ 6 8
  -- Level 4 (`Kin`): Track C (`rc9_tubeimplies`), Track A (`fimiv7_phase`), Track B+A (`uc8_outgoing`, `uc8_ambient`)
  obtain ⟨K_hot, _, hTube_all⟩ := C.rc9_tubeimplies_final_exists_Kin Φ hH
  obtain ⟨K_phase, _, hPhase_all⟩ := A.fimiv7_phase_final Φ hH
  obtain ⟨K_o, hOut_all⟩ := uc8_outgoing_of_tracks Φ hL2_ker hH
  obtain ⟨K_amb, hAmb_all⟩ := uc8_ambient_of_tracks Φ hL2_ker hH
  let Kin_lb : ℝ := max (max K_hot K_phase) (max K_o K_amb)
  -- Assemble `Ccut : CutsData` and `χ := physCutoff Ccut.R`
  let Ccut : CutsData :=
    mkCutsData_final 6 4 8 1 1 2 hH hJsp hH0 hR hKm hKmp Kf_S Kin_lb 0 0
  let χ : ℝ → ℝ := physCutoff Ccut.R
  have hCH : Ccut.H = 6 := mkCutsData_final_H ..
  have hCH0 : Ccut.H0 = 8 := mkCutsData_final_H0 ..
  have hKin_lb : Kin_lb ≤ Ccut.Kin := le_mkCutsData_final_Kin ..
  -- Step 4: Discharge all 17 Part VII statements + `OriginInputs` at `(Φ.PF, Ccut, χ)`
  have hK2 : CutsK2 Φ.PF Ccut :=
    hKf_S Ccut hCH hCH0 (le_mkCutsData_final_Kf ..)
  have hFamC : uc8_familylemma_final_statement Φ.PF ρ Ccut χ :=
    B.uc8_familylemma_final_of_cutsK2 Φ ρ Ccut χ hK2
  have hAdmC : rc9_admissible_statement' Φ.PF ρ Ccut χ :=
    rc9_admissible_final Φ hF ρ Ccut χ (uc8_familylemma_final_imp hFamC)
  have hTubeC : rc9_tubeimplies_final_statement Φ.PF ρ Ccut χ :=
    hTube_all ρ Ccut χ hCH.le
      (mkCutsData_final_Kc_ge21 ..)
      (mkCutsData_final_Kh_hot ..)
      (((le_max_left K_hot K_phase).trans (le_max_left _ _)).trans hKin_lb)
      (mkCutsData_final_M_hot ..)
      hAdmC
      (S.tubeImpliesInputs_part1_final Φ ρ Ccut χ)
  have hPhaseC : fimiv7_phase_statement' Φ.PF ρ Ccut χ :=
    hPhase_all ρ Ccut χ hCH (((le_max_right K_hot K_phase).trans (le_max_left _ _)).trans hKin_lb)
  have hOutC : uc8_outgoing_statement' Φ.PF ρ Ccut χ :=
    hOut_all ρ Ccut χ hCH (((le_max_left K_o K_amb).trans (le_max_right _ _)).trans hKin_lb)
  have hAmbC : uc8_ambient_final_statement Φ.PF ρ Ccut χ :=
    hAmb_all ρ Ccut χ hCH (((le_max_right K_o K_amb).trans (le_max_right _ _)).trans hKin_lb)
  exact ⟨wPin₀, Φ.β₁, Φ.PF, Ccut, χ,
    ⟨mkCutsData_final_Kh_cut _ _ _ _ _ _ hH hJsp hH0 hR hKm hKmp _ _ _ _ hν1 hpL,
     mkCutsData_final_Kin_ge_pin ..,
     isPhysCutoff_physCutoff Ccut.hR_pos,
     hK2,
     K.profileMainsecBounds_final Φ Ccut,
     hPhaseC,
     B.uc8_weak_final Φ ρ Ccut χ,
     B.uc8_amp_final Φ ρ Ccut χ,
     hOutC,
     hAmbC,
     hFamC,
     hAdmC,
     ⟨G.betaCont Φ,
      G.rc9_chart_above_final Φ ρ Ccut χ hAdmC (G.betaCont Φ),
      G.rc9_cont_at_betaCont Φ ρ Ccut χ⟩,
     hTubeC,
     G.rc9_initialstate_final Φ hFamC hAdmC,
     K.evo_origin_final Φ ρ Ccut χ,
     E.evo_terminal_final Φ ρ Ccut χ⟩,
    K.originInputs_final Φ⟩

/-- Projection to `FinalPartVIIAll` with **ZERO hypotheses**. -/
theorem finalPartVIIAll_proved : FinalPartVIIAll := by
  obtain ⟨εstar, hε, hall⟩ := finalPartVII_and_origin_proved
  refine ⟨εstar, hε, fun ν ρ hν1 hν2 hε' hρ hpL => ?_⟩
  obtain ⟨wPin, βmin, PF, C, χ, h1, _⟩ := hall ν ρ hν1 hν2 hε' hρ hpL
  exact ⟨wPin, βmin, PF, C, χ, h1⟩

/-! ### 3. Unconditional Headline Theorems (ZERO HYPOTHESES, ZERO `Need.*`, ZERO `sorry`) -/

/-- **Unconditional `PaperResults`** (zero hypotheses). -/
theorem paperResults_proved : PaperResults :=
  paperResults_of_finalPartVII finalPartVIIAll_proved

/-- **THE GOAL OF ROUND 12 — Unconditional `TheoremA` with ZERO hypotheses!** -/
theorem theoremA_proved : TheoremA :=
  theoremA_of_finalPartVII finalPartVIIAll_proved

/-- **Unconditional Theorem `rc9:main` (`Dyn.rc9_main_statement'`, paper line 30584)**
(zero hypotheses). -/
theorem rc9_main_proved : rc9_main_statement' :=
  rc9_main_of_finalPartVII finalPartVII_and_origin_proved

/-- **Unconditional Corollary `evo:vanishing` (`Dyn.evo_vanishing_statement'`, paper line 30777)**
(zero hypotheses). -/
theorem evo_vanishing_proved : evo_vanishing_statement' :=
  evo_vanishing_of_finalPartVII finalPartVIIAll_proved

/-- **Unconditional Sharpness across diffusivities** (`Corollaries.sharpness_of_theoremA`)
(zero hypotheses beyond `0 < δ`, `ν₀ < 1`). -/
theorem sharpness_proved {δ : ℝ} (hδ : 0 < δ) {ν₀ : ℝ} (hν₀ : ν₀ < 1) :
    ∃ ν : ℝ, ν₀ < ν ∧ ν < 1 ∧ ∃ ρ : ℕ, rhoStar ν < ρ ∧ (ρ : ℝ) < rhoStar ν + δ ∧
      ∃ F₀ T₀ : ℝ → ℝ, IsAdmissibleDatum F₀ ∧ IsAdmissibleDatum T₀ ∧
        ∃ τstar : ℝ, ∃ F T : ℝ → ℝ → ℝ,
          IsMaximalClassicalSolution ν (expPow ρ) F₀ T₀ τstar F T ∧
          (∀ τ ∈ Ico 0 τstar, ∀ X, 0 ≤ F τ X ∧ F τ X ≤ ⨆ x, F₀ x) ∧
          Tendsto (fun τ => T τ 0) (𝓝[<] τstar) atTop :=
  sharpness_of_finalPartVII finalPartVIIAll_proved hδ hν₀

/-- **Unconditional Proposition `ct20:intervals`** (`NeumannIntervals.intervals_of_theoremA`)
(zero hypotheses). -/
theorem intervals_proved :
    ∃ εstar : ℝ, 0 < εstar ∧
      ∀ (ν : ℝ) (ρ : ℕ), 1 < ν⁻¹ → ν⁻¹ < min (3 / 2) (1 + εstar) → 1 / (1 - ν) < (ρ : ℝ) →
        ∃ F₀ T₀ : ℝ → ℝ, IsAdmissibleDatum F₀ ∧ IsAdmissibleDatum T₀ ∧
          ∃ r : ℝ, 0 ≤ r ∧ (∀ X, r < |X| → F₀ X = 0 ∧ T₀ X = 0) ∧
          ∀ (τR : ℝ → EReal) (FR TR : ℝ → ℝ → ℝ → ℝ),
            (∀ R > r, ∀ τ' : ℝ, 0 < τ' → (τ' : EReal) ≤ τR R →
              IsNeumannSolution ν (expPow ρ) F₀ T₀ R τ' (FR R) (TR R)) →
            (∀ R > r, τR R ≠ ⊤ → ∀ M : ℝ,
              ∃ τ : ℝ, 0 ≤ τ ∧ (τ : EReal) < τR R ∧ ∃ X ∈ Icc (-R) R, M < TR R τ X) →
            ∀ N : ℝ, ∃ R₀, ∀ R ≥ R₀,
              ∃ τ : ℝ, 0 ≤ τ ∧ (τ : EReal) < τR R ∧ ∃ X ∈ Icc (-R) R, N ≤ TR R τ X :=
  intervals_of_finalPartVII finalPartVIIAll_proved

/-! ### 4. Modular `*_of_integration` variant (all 12 helper tracks discharged, parametric over integration inputs) -/

/-- Modular `TheoremA` with all 12 helper tracks discharged, taking the 6 integration-side
statements explicitly (does not depend on `update1`). -/
theorem theoremA_of_integration
    (hfam : ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∀ {wPin : ℝ → ℝ}, IsPinWeight wPin → Nonempty (FinalData ν wPin))
    (hQfree : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_Qfree_statement' Φ.PF)
    (hFrames : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_frames_statement' Φ.PF)
    (hFast : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_fast_statement' Φ.PF)
    (hAmpCol : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (C' : CutsData),
      rc9_amp_statement' Φ.PF C')
    (hRel : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_relfour_statement' Φ.PF) :
    TheoremA :=
  theoremA_of_tracks hfam hQfree hFrames hFast hAmpCol hRel
    (fun {_ _} Φ => B.uc8_fastcol_final Φ)
    (fun {_ _} Φ _ {_} _ => ⟨0, fun ρ C χ _ _ => B.uc8_weak_final Φ ρ C χ⟩)
    (fun {_ _} Φ _ {_} _ => ⟨0, fun ρ C χ _ _ => B.uc8_amp_final Φ ρ C χ⟩)
    (fun {_ _} Φ hν {_} hH => uc8_outgoing_of_tracks Φ hν hH)
    (fun {_ _} Φ hν {_} hH => uc8_ambient_of_tracks Φ hν hH)
    (fun {_ _} Φ _ {_ _} _ _ => ⟨0, fun ρ C χ _ _ _ hK2 => B.uc8_familylemma_final_of_cutsK2 Φ ρ C χ hK2⟩)

end ThermoBlowup.Dyn.Final
