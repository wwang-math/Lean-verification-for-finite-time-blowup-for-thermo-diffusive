/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track Z (Part 3): Stage Z1.5 End-to-End Assembly & Interface Acceptance Test

Instantiates ALL **eleven** completed Round 12 tracks (`0, K, M, S, C, T, D, F, A, E, G`) together
with `FinZ1` (`exists_pinWeight`, `rc9_physical_proved`, `mkCutsData_final`, `physCutoff`),
`Reg.scalars_C1` (eliminating `rc9_reg_statement'` unconditionally!), and `FinZ2a`/`FinZ2b`
(`shooting_family_of_final`, `paperResults_of_finalPartVII`, `theoremA_of_finalPartVII`,
`rc9_main_of_finalPartVII`, `evo_vanishing_of_finalPartVII`, `sharpness_of_finalPartVII`,
`intervals_of_finalPartVII`), leaving as explicit
hypotheses ONLY:
1. `hfam`: integration-side `exists_finalData` (exact signature from `ROUND12_OVERVIEW.md` §1),
2. 6 integration-side column statements (`rc9_{Qfree, frames, fast, amp, relfour}_statement'`
   and `uc8_fastcol_statement'` for `Φ.PF`, consumed by Track F `FinF5.rc9_admissible_final_of_famFinal`),
3. The 5 Track B statements in strict paper cut order (`uc8_{weak, amp, outgoing}_statement'`,
   `uc8_{ambient, familylemma}_final_statement`), to be discharged in Stage Z2 once Track B completes.

Also includes `delivered_tracks_interface_check`, which machine-verifies simultaneous paper-order
instantiation of Tracks `0, K, M, S, C, T, D, F, A, E, G` (including Track B's upstream dependencies
`FinA7c.fimiv7_interior_final`, `FinA8h.trajsourcev6_sharpX_final_proved_all`,
`FinT4b.uc8_initial_final_at_kernelEpsStar`, `FinF3.rc9_negl_final`, `FinE6.evo_terminal_final`,
and `FinG4.rc9_cont_at_betaCont`) at one common `C : CutsData`.
-/
import ThermoBlowup.FinZ1
import ThermoBlowup.FinZ2b
import ThermoBlowup.FinK5
import ThermoBlowup.FinK7
import ThermoBlowup.FinS1c
import ThermoBlowup.FinS7b
import ThermoBlowup.FinF3
import ThermoBlowup.FinF5
import ThermoBlowup.FinC6
import ThermoBlowup.FinA3c
import ThermoBlowup.FinA7c
import ThermoBlowup.FinA8h
import ThermoBlowup.FinT4b
import ThermoBlowup.FinE6
import ThermoBlowup.FinG3
import ThermoBlowup.FinG4
import ThermoBlowup.FinG5

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup ThermoBlowup.Dyn

/-! ### 1. Delivered-track interface compatibility check (`0, K, M, S, C, T, D, F, A, E, G`) -/

/-- **Stage Z1.5 Interface Acceptance Test for all 11 completed tracks (`0, K, M, S, C, T, D, F, A, E, G`)**:
verifies that for any `Φ : FinalData ν wPin` in Track K's uniform diffusivity window
`ν⁻¹ < 1 + K.kernelEpsStar` and any `ρ` with `2 ≤ ρ`, `pExp ρ < ν⁻¹`, there exists a single
paper-order `Ccut : CutsData` (with `χ := physCutoff Ccut.R`) at which all unconditional
deliverables of Tracks `0, K, M, S, C, T, D, F, A, E, G` hold simultaneously. -/
theorem delivered_tracks_interface_check {ν : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hν_ker : ν⁻¹ < 1 + K.kernelEpsStar)
    (ρ : ℕ) (hpL : pExp ρ < ν⁻¹) :
    ∃ (Ccut : CutsData) (χ : ℝ → ℝ),
      KernelWindow wPin K.kernelEpsStar ∧
      IsPhysCutoff Ccut.R χ ∧
      21 ≤ Ccut.Kc ∧
      200 * (Ccut.Jf + 7) + 1 ≤ Ccut.Kh ∧
      20 * (Ccut.Jf + 2 * pExp ρ + 4) + 7 ≤ Ccut.Kh ∧
      22 + 220 * (Ccut.H + 10) ≤ Ccut.Kin ∧
      Ccut.Kh + 200 * (Ccut.Jf + 7) ≤ Ccut.M ∧
      CutsK2 Φ.PF Ccut ∧
      ProfileMainsecBounds Φ.PF Ccut ∧
      evo_origin_statement' Φ.PF ρ Ccut χ ∧
      Dyn.VIIC.Need.OriginInputs ν Φ.β₁ ∧
      C.TrackS_Sg Φ.PF ρ Ccut χ ∧
      rc9_negl_final_statement Φ.PF ρ Ccut χ ∧
      fimiv7_phase_statement' Φ.PF ρ Ccut χ ∧
      fimiv7_interior_final_statement Φ.PF ρ Ccut χ ∧
      trajsourcev6_sharpX_final Φ.PF ρ Ccut χ ∧
      uc8_initial_final_statement Φ.PF ρ ∧
      G.rc9_cont_at_threshold Φ.PF ρ Ccut χ (G.betaCont Φ) ∧
      evo_terminal_statement' Φ.PF ρ Ccut χ := by
  have hH : (6 : ℝ) ≤ 6 := le_rfl
  have hJsp : (4 : ℝ) ≤ 4 := le_rfl
  have hH0 : (8 : ℝ) ≤ 8 := le_rfl
  have hR : (0 : ℝ) < 1 := one_pos
  have hKm : (0 : ℝ) < 1 := one_pos
  have hKmp : (1 : ℝ) ≤ 2 := by norm_num
  -- Level 2 (`Kf`): Track S `CutsK2`
  obtain ⟨Kf_S, hKf_S⟩ := S.cutsK2_final Φ 6 8
  -- Level 4 (`Kin`): Tracks C, A (phase, interior, sharpX)
  obtain ⟨K_hot, _, _⟩ := C.rc9_tubeimplies_final_exists_Kin Φ hH
  obtain ⟨K_phase, _, hPhase_all⟩ := A.fimiv7_phase_final Φ hH
  obtain ⟨K_int, _, hInt_all⟩ := A.fimiv7_interior_final Φ hν_ker hH
  obtain ⟨K_sharp, _, hSharp_all⟩ := A.trajsourcev6_sharpX_final_proved_all Φ hν_ker hH
  let Kin_lb : ℝ := max (max K_hot K_phase) (max K_int K_sharp)
  let Ccut : CutsData :=
    mkCutsData_final 6 4 8 1 1 2 hH hJsp hH0 hR hKm hKmp Kf_S Kin_lb 0 0
  let χ : ℝ → ℝ := physCutoff Ccut.R
  have hCH : Ccut.H = 6 := mkCutsData_final_H ..
  have hCH0 : Ccut.H0 = 8 := mkCutsData_final_H0 ..
  have hKin_lb : Kin_lb ≤ Ccut.Kin := le_mkCutsData_final_Kin ..
  refine ⟨Ccut, χ,
    K.kernelWindow_at_kernelEpsStar Φ.hwPin,
    isPhysCutoff_physCutoff Ccut.hR_pos,
    mkCutsData_final_Kc_ge21 ..,
    mkCutsData_final_Kh_hot ..,
    mkCutsData_final_Kh_cut _ _ _ _ _ _ hH hJsp hH0 hR hKm hKmp _ _ _ _ Φ.two_thirds_lt hpL,
    mkCutsData_final_Kin_ge_pin ..,
    mkCutsData_final_M_hot ..,
    hKf_S Ccut hCH hCH0 (le_mkCutsData_final_Kf ..),
    K.profileMainsecBounds_final Φ Ccut,
    K.evo_origin_final Φ ρ Ccut χ,
    K.originInputs_final Φ,
    S.tubeImpliesInputs_part1_final Φ ρ Ccut χ,
    F.rc9_negl_final Φ ρ Ccut χ,
    hPhase_all ρ Ccut χ hCH (((le_max_right K_hot K_phase).trans (le_max_left _ _)).trans hKin_lb),
    hInt_all ρ Ccut χ hCH (((le_max_left K_int K_sharp).trans (le_max_right _ _)).trans hKin_lb),
    hSharp_all ρ Ccut χ hCH (((le_max_right K_int K_sharp).trans (le_max_right _ _)).trans hKin_lb),
    T.uc8_initial_final_at_kernelEpsStar Φ hν_ker ρ,
    G.rc9_cont_at_betaCont Φ ρ Ccut χ,
    E.evo_terminal_final Φ ρ Ccut χ⟩

/-! ### 2. Master assembly of `FinalPartVIIStatements` + `OriginInputs` from tracks -/

/-- **Stage Z1.5 Core Assembly**: wires ALL 11 completed tracks (`0, K, M, S, C, T, D, F, A, E, G`),
`exists_pinWeight`, `rc9_physical_proved`, `Reg.scalars_C1`, `mkCutsData_final`, and `physCutoff`
together with explicit hypotheses ONLY for:
- `hfam` (integration-side `exists_finalData`),
- the 6 integration-side column statements (`rc9_{Qfree, frames, fast, amp, relfour}_statement'`,
  `uc8_fastcol_statement'`),
- the 5 Track B statements (`hWeak`, `hAmp`, `hOut`, `hAmb`, `hFam`). -/
theorem finalPartVII_and_origin_of_tracks
    (hfam : ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∀ {wPin : ℝ → ℝ}, IsPinWeight wPin → Nonempty (FinalData ν wPin))
    -- Integration-side column statements (`ROUND12_OVERVIEW.md` §4; `rc9_reg` eliminated via `Reg.scalars_C1`!)
    (hQfree : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_Qfree_statement' Φ.PF)
    (hFrames : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_frames_statement' Φ.PF)
    (hFast : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_fast_statement' Φ.PF)
    (hAmpCol : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (C' : CutsData),
      rc9_amp_statement' Φ.PF C')
    (hRel : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_relfour_statement' Φ.PF)
    (hFastCol : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), uc8_fastcol_statement' Φ.PF)
    -- Track B hypotheses (paper cut order, uniform Track K diffusivity window)
    (hWeak : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_w : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_w ≤ C.Kin → uc8_weak_statement' Φ.PF ρ C χ)
    (hAmp : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_a : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_a ≤ C.Kin → uc8_amp_statement' Φ.PF ρ C χ)
    (hOut : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_o : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_o ≤ C.Kin → uc8_outgoing_statement' Φ.PF ρ C χ)
    (hAmb : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_amb : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_amb ≤ C.Kin → uc8_ambient_final_statement Φ.PF ρ C χ)
    (hFam : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H H0 : ℝ}, 6 ≤ H → 8 ≤ H0 → ∃ Kf_fam : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → C.H0 = H0 → Kf_fam ≤ C.Kf → CutsK2 Φ.PF C →
          uc8_familylemma_final_statement Φ.PF ρ C χ) :
    ∃ εstar : ℝ, 0 < εstar ∧
      ∀ (ν : ℝ) (ρ : ℕ), 2 / 3 < ν → ν < 1 → ν⁻¹ < 1 + εstar → 2 ≤ ρ → pExp ρ < ν⁻¹ →
        ∃ (wPin : ℝ → ℝ) (βmin : ℝ) (PF : ProfileFamily ν wPin βmin) (C : CutsData) (χ : ℝ → ℝ),
          FinalPartVIIStatements PF ρ C χ ∧ Dyn.VIIC.Need.OriginInputs ν βmin := by
  -- Step 1: Fix smooth pin weight `wPin₀` and uniform diffusivity window `εstar` BEFORE `ν, ρ, C`
  obtain ⟨wPin₀, hwPin₀⟩ := exists_pinWeight
  obtain ⟨ε_fam, hε_fam_pos, hfam_all⟩ := hfam
  obtain ⟨ε_ker, hker_win⟩ := K.kernelWindow_proved hwPin₀
  refine ⟨min ε_fam (min ε_ker K.kernelEpsStar),
    lt_min hε_fam_pos (lt_min hker_win.pos K.kernelEpsStar_pos), ?_⟩
  intro ν ρ hν1 hν2 hε_lt _hρ hpL
  have hν0 : 0 < ν := by linarith only [hν1]
  have hL1 : 1 < ν⁻¹ := one_lt_inv_iff₀.mpr ⟨hν0, hν2⟩
  have hL2_fam : ν⁻¹ < 1 + ε_fam :=
    lt_of_lt_of_le hε_lt (by linarith [min_le_left ε_fam (min ε_ker K.kernelEpsStar)])
  have hL2_ker : ν⁻¹ < 1 + K.kernelEpsStar :=
    lt_of_lt_of_le hε_lt
      (by linarith [min_le_right ε_fam (min ε_ker K.kernelEpsStar),
                    min_le_right ε_ker K.kernelEpsStar])
  -- Step 2: Instantiate the single profile family `Φ.PF` from `hfam`
  obtain ⟨Φ⟩ := hfam_all hL1 hL2_fam hwPin₀
  -- Step 3: Choose cuts in strict paper order (`ROUND12_OVERVIEW.md` §3):
  -- Level 1: `H = 6, Jsp = 4, H0 = 8, R = 1, Kminus = 1, Kplus = 2`
  have hH : (6 : ℝ) ≤ 6 := le_rfl
  have hJsp : (4 : ℝ) ≤ 4 := le_rfl
  have hH0 : (8 : ℝ) ≤ 8 := le_rfl
  have hR : (0 : ℝ) < 1 := one_pos
  have hKm : (0 : ℝ) < 1 := one_pos
  have hKmp : (1 : ℝ) ≤ 2 := by norm_num
  -- Level 2 (`Kf`): Track S (`cutsK2_final`) and Track B (`hFam`)
  obtain ⟨Kf_S, hKf_S⟩ := S.cutsK2_final Φ 6 8
  obtain ⟨Kf_fam, hFam_all⟩ := hFam Φ hL2_ker hH hH0
  let Kf_lb : ℝ := max Kf_S Kf_fam
  -- Level 4 (`Kin`): Track C (`rc9_tubeimplies_final_exists_Kin`), Track A (`fimiv7_phase_final`),
  -- and Track B (`hWeak, hAmp, hOut, hAmb`)
  obtain ⟨K_hot, _, hTube_all⟩ := C.rc9_tubeimplies_final_exists_Kin Φ hH
  obtain ⟨K_phase, _, hPhase_all⟩ := A.fimiv7_phase_final Φ hH
  obtain ⟨K_w, hWeak_all⟩ := hWeak Φ hL2_ker hH
  obtain ⟨K_a, hAmp_all⟩ := hAmp Φ hL2_ker hH
  obtain ⟨K_o, hOut_all⟩ := hOut Φ hL2_ker hH
  obtain ⟨K_amb, hAmb_all⟩ := hAmb Φ hL2_ker hH
  let Kin_lb : ℝ := max (max K_hot K_phase) (max (max K_w K_a) (max K_o K_amb))
  -- Assemble `Ccut : CutsData` and `χ := physCutoff Ccut.R`
  let Ccut : CutsData :=
    mkCutsData_final 6 4 8 1 1 2 hH hJsp hH0 hR hKm hKmp Kf_lb Kin_lb 0 0
  let χ : ℝ → ℝ := physCutoff Ccut.R
  have hCH : Ccut.H = 6 := mkCutsData_final_H ..
  have hCH0 : Ccut.H0 = 8 := mkCutsData_final_H0 ..
  have hKf_lb : Kf_lb ≤ Ccut.Kf := le_mkCutsData_final_Kf ..
  have hKin_lb : Kin_lb ≤ Ccut.Kin := le_mkCutsData_final_Kin ..
  -- Step 4: Discharge all Part VII statements + `OriginInputs` at `(Φ.PF, Ccut, χ)`
  have hK2 : CutsK2 Φ.PF Ccut :=
    hKf_S Ccut hCH hCH0 ((le_max_left Kf_S Kf_fam).trans hKf_lb)
  have hFamC : uc8_familylemma_final_statement Φ.PF ρ Ccut χ :=
    hFam_all ρ Ccut χ hCH hCH0 ((le_max_right Kf_S Kf_fam).trans hKf_lb) hK2
  have hAdmC : rc9_admissible_statement' Φ.PF ρ Ccut χ :=
    F.rc9_admissible_final_of_famFinal Φ ρ Ccut χ
      (hQfree Φ) (hFrames Φ) (hFast Φ) (hAmpCol Φ) (hRel Φ) (hFastCol Φ) hFamC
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
  have hWeakC : uc8_weak_statement' Φ.PF ρ Ccut χ :=
    hWeak_all ρ Ccut χ hCH
      (((le_max_left K_w K_a).trans (le_max_left _ _)).trans
        ((le_max_right _ _).trans hKin_lb))
  have hAmpC : uc8_amp_statement' Φ.PF ρ Ccut χ :=
    hAmp_all ρ Ccut χ hCH
      (((le_max_right K_w K_a).trans (le_max_left _ _)).trans
        ((le_max_right _ _).trans hKin_lb))
  have hOutC : uc8_outgoing_statement' Φ.PF ρ Ccut χ :=
    hOut_all ρ Ccut χ hCH
      (((le_max_left K_o K_amb).trans (le_max_right _ _)).trans
        ((le_max_right _ _).trans hKin_lb))
  have hAmbC : uc8_ambient_final_statement Φ.PF ρ Ccut χ :=
    hAmb_all ρ Ccut χ hCH
      (((le_max_right K_o K_amb).trans (le_max_right _ _)).trans
        ((le_max_right _ _).trans hKin_lb))
  exact ⟨wPin₀, Φ.β₁, Φ.PF, Ccut, χ,
    ⟨mkCutsData_final_Kh_cut _ _ _ _ _ _ hH hJsp hH0 hR hKm hKmp _ _ _ _ hν1 hpL,
     mkCutsData_final_Kin_ge_pin ..,
     isPhysCutoff_physCutoff Ccut.hR_pos,
     hK2,
     K.profileMainsecBounds_final Φ Ccut,
     hPhaseC,
     hWeakC,
     hAmpC,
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

/-- Projection to `FinalPartVIIAll` from `finalPartVII_and_origin_of_tracks`. -/
theorem finalPartVIIAll_of_tracks
    (hfam : ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∀ {wPin : ℝ → ℝ}, IsPinWeight wPin → Nonempty (FinalData ν wPin))
    (hQfree : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_Qfree_statement' Φ.PF)
    (hFrames : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_frames_statement' Φ.PF)
    (hFast : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_fast_statement' Φ.PF)
    (hAmpCol : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (C' : CutsData),
      rc9_amp_statement' Φ.PF C')
    (hRel : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_relfour_statement' Φ.PF)
    (hFastCol : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), uc8_fastcol_statement' Φ.PF)
    (hWeak : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_w : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_w ≤ C.Kin → uc8_weak_statement' Φ.PF ρ C χ)
    (hAmp : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_a : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_a ≤ C.Kin → uc8_amp_statement' Φ.PF ρ C χ)
    (hOut : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_o : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_o ≤ C.Kin → uc8_outgoing_statement' Φ.PF ρ C χ)
    (hAmb : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_amb : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_amb ≤ C.Kin → uc8_ambient_final_statement Φ.PF ρ C χ)
    (hFam : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H H0 : ℝ}, 6 ≤ H → 8 ≤ H0 → ∃ Kf_fam : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → C.H0 = H0 → Kf_fam ≤ C.Kf → CutsK2 Φ.PF C →
          uc8_familylemma_final_statement Φ.PF ρ C χ) :
    FinalPartVIIAll := by
  obtain ⟨εstar, hε, hall⟩ :=
    finalPartVII_and_origin_of_tracks hfam hQfree hFrames hFast hAmpCol hRel hFastCol
      hWeak hAmp hOut hAmb hFam
  refine ⟨εstar, hε, fun ν ρ hν1 hν2 hε' hρ hpL => ?_⟩
  obtain ⟨wPin, βmin, PF, C, χ, h1, _⟩ := hall ν ρ hν1 hν2 hε' hρ hpL
  exact ⟨wPin, βmin, PF, C, χ, h1⟩

/-! ### 3. Headline Stage Z1.5 Theorems (`theoremA_of_tracks` & companions) -/

/-- **Stage Z1.5 Headline (`TRACK_Z_final.md` Z1): `TheoremA`** with Tracks
`0, K, M, S, C, T, D, F, A, E, G`, `rc9:physical`, and `rc9:reg` (`Reg.scalars_C1`) instantiated
unconditionally, leaving only `hfam`, the 6 integration-side column statements, and the 5 Track B
statements. -/
theorem theoremA_of_tracks
    (hfam : ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∀ {wPin : ℝ → ℝ}, IsPinWeight wPin → Nonempty (FinalData ν wPin))
    (hQfree : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_Qfree_statement' Φ.PF)
    (hFrames : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_frames_statement' Φ.PF)
    (hFast : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_fast_statement' Φ.PF)
    (hAmpCol : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (C' : CutsData),
      rc9_amp_statement' Φ.PF C')
    (hRel : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_relfour_statement' Φ.PF)
    (hFastCol : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), uc8_fastcol_statement' Φ.PF)
    (hWeak : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_w : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_w ≤ C.Kin → uc8_weak_statement' Φ.PF ρ C χ)
    (hAmp : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_a : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_a ≤ C.Kin → uc8_amp_statement' Φ.PF ρ C χ)
    (hOut : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_o : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_o ≤ C.Kin → uc8_outgoing_statement' Φ.PF ρ C χ)
    (hAmb : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_amb : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_amb ≤ C.Kin → uc8_ambient_final_statement Φ.PF ρ C χ)
    (hFam : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H H0 : ℝ}, 6 ≤ H → 8 ≤ H0 → ∃ Kf_fam : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → C.H0 = H0 → Kf_fam ≤ C.Kf → CutsK2 Φ.PF C →
          uc8_familylemma_final_statement Φ.PF ρ C χ) :
    TheoremA :=
  theoremA_of_finalPartVII
    (finalPartVIIAll_of_tracks hfam hQfree hFrames hFast hAmpCol hRel hFastCol
      hWeak hAmp hOut hAmb hFam)

/-- **Stage Z1.5 Headline: Theorem `rc9:main` (`rc9_main_statement'`)** from tracks. -/
theorem rc9_main_of_tracks
    (hfam : ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∀ {wPin : ℝ → ℝ}, IsPinWeight wPin → Nonempty (FinalData ν wPin))
    (hQfree : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_Qfree_statement' Φ.PF)
    (hFrames : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_frames_statement' Φ.PF)
    (hFast : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_fast_statement' Φ.PF)
    (hAmpCol : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (C' : CutsData),
      rc9_amp_statement' Φ.PF C')
    (hRel : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_relfour_statement' Φ.PF)
    (hFastCol : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), uc8_fastcol_statement' Φ.PF)
    (hWeak : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_w : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_w ≤ C.Kin → uc8_weak_statement' Φ.PF ρ C χ)
    (hAmp : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_a : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_a ≤ C.Kin → uc8_amp_statement' Φ.PF ρ C χ)
    (hOut : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_o : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_o ≤ C.Kin → uc8_outgoing_statement' Φ.PF ρ C χ)
    (hAmb : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_amb : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_amb ≤ C.Kin → uc8_ambient_final_statement Φ.PF ρ C χ)
    (hFam : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H H0 : ℝ}, 6 ≤ H → 8 ≤ H0 → ∃ Kf_fam : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → C.H0 = H0 → Kf_fam ≤ C.Kf → CutsK2 Φ.PF C →
          uc8_familylemma_final_statement Φ.PF ρ C χ) :
    rc9_main_statement' :=
  rc9_main_of_finalPartVII
    (finalPartVII_and_origin_of_tracks hfam hQfree hFrames hFast hAmpCol hRel hFastCol
      hWeak hAmp hOut hAmb hFam)

/-- **Stage Z1.5 Headline: Corollary `evo:vanishing` (`evo_vanishing_statement'`)** from tracks. -/
theorem evo_vanishing_of_tracks
    (hfam : ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∀ {wPin : ℝ → ℝ}, IsPinWeight wPin → Nonempty (FinalData ν wPin))
    (hQfree : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_Qfree_statement' Φ.PF)
    (hFrames : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_frames_statement' Φ.PF)
    (hFast : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_fast_statement' Φ.PF)
    (hAmpCol : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (C' : CutsData),
      rc9_amp_statement' Φ.PF C')
    (hRel : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_relfour_statement' Φ.PF)
    (hFastCol : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), uc8_fastcol_statement' Φ.PF)
    (hWeak : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_w : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_w ≤ C.Kin → uc8_weak_statement' Φ.PF ρ C χ)
    (hAmp : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_a : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_a ≤ C.Kin → uc8_amp_statement' Φ.PF ρ C χ)
    (hOut : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_o : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_o ≤ C.Kin → uc8_outgoing_statement' Φ.PF ρ C χ)
    (hAmb : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_amb : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_amb ≤ C.Kin → uc8_ambient_final_statement Φ.PF ρ C χ)
    (hFam : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H H0 : ℝ}, 6 ≤ H → 8 ≤ H0 → ∃ Kf_fam : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → C.H0 = H0 → Kf_fam ≤ C.Kf → CutsK2 Φ.PF C →
          uc8_familylemma_final_statement Φ.PF ρ C χ) :
    evo_vanishing_statement' :=
  evo_vanishing_of_finalPartVII
    (finalPartVIIAll_of_tracks hfam hQfree hFrames hFast hAmpCol hRel hFastCol
      hWeak hAmp hOut hAmb hFam)

/-- **Stage Z1.5 Headline: Sharpness across diffusivities** from tracks. -/
theorem sharpness_of_tracks
    (hfam : ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∀ {wPin : ℝ → ℝ}, IsPinWeight wPin → Nonempty (FinalData ν wPin))
    (hQfree : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_Qfree_statement' Φ.PF)
    (hFrames : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_frames_statement' Φ.PF)
    (hFast : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_fast_statement' Φ.PF)
    (hAmpCol : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (C' : CutsData),
      rc9_amp_statement' Φ.PF C')
    (hRel : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_relfour_statement' Φ.PF)
    (hFastCol : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), uc8_fastcol_statement' Φ.PF)
    (hWeak : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_w : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_w ≤ C.Kin → uc8_weak_statement' Φ.PF ρ C χ)
    (hAmp : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_a : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_a ≤ C.Kin → uc8_amp_statement' Φ.PF ρ C χ)
    (hOut : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_o : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_o ≤ C.Kin → uc8_outgoing_statement' Φ.PF ρ C χ)
    (hAmb : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_amb : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_amb ≤ C.Kin → uc8_ambient_final_statement Φ.PF ρ C χ)
    (hFam : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H H0 : ℝ}, 6 ≤ H → 8 ≤ H0 → ∃ Kf_fam : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → C.H0 = H0 → Kf_fam ≤ C.Kf → CutsK2 Φ.PF C →
          uc8_familylemma_final_statement Φ.PF ρ C χ)
    {δ : ℝ} (hδ : 0 < δ) {ν₀ : ℝ} (hν₀ : ν₀ < 1) :
    ∃ ν : ℝ, ν₀ < ν ∧ ν < 1 ∧ ∃ ρ : ℕ, rhoStar ν < ρ ∧ (ρ : ℝ) < rhoStar ν + δ ∧
      ∃ F₀ T₀ : ℝ → ℝ, IsAdmissibleDatum F₀ ∧ IsAdmissibleDatum T₀ ∧
        ∃ τstar : ℝ, ∃ F T : ℝ → ℝ → ℝ,
          IsMaximalClassicalSolution ν (expPow ρ) F₀ T₀ τstar F T ∧
          (∀ τ ∈ Ico 0 τstar, ∀ X, 0 ≤ F τ X ∧ F τ X ≤ ⨆ x, F₀ x) ∧
          Tendsto (fun τ => T τ 0) (𝓝[<] τstar) atTop :=
  sharpness_of_finalPartVII
    (finalPartVIIAll_of_tracks hfam hQfree hFrames hFast hAmpCol hRel hFastCol
      hWeak hAmp hOut hAmb hFam) hδ hν₀

/-- **Stage Z1.5 Headline: Proposition `ct20:intervals`** from tracks. -/
theorem intervals_of_tracks
    (hfam : ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∀ {wPin : ℝ → ℝ}, IsPinWeight wPin → Nonempty (FinalData ν wPin))
    (hQfree : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_Qfree_statement' Φ.PF)
    (hFrames : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_frames_statement' Φ.PF)
    (hFast : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_fast_statement' Φ.PF)
    (hAmpCol : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (C' : CutsData),
      rc9_amp_statement' Φ.PF C')
    (hRel : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), rc9_relfour_statement' Φ.PF)
    (hFastCol : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), uc8_fastcol_statement' Φ.PF)
    (hWeak : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_w : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_w ≤ C.Kin → uc8_weak_statement' Φ.PF ρ C χ)
    (hAmp : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_a : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_a ≤ C.Kin → uc8_amp_statement' Φ.PF ρ C χ)
    (hOut : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_o : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_o ≤ C.Kin → uc8_outgoing_statement' Φ.PF ρ C χ)
    (hAmb : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H : ℝ}, 6 ≤ H → ∃ K_amb : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → K_amb ≤ C.Kin → uc8_ambient_final_statement Φ.PF ρ C χ)
    (hFam : ∀ {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin), ν⁻¹ < 1 + K.kernelEpsStar →
      ∀ {H H0 : ℝ}, 6 ≤ H → 8 ≤ H0 → ∃ Kf_fam : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H = H → C.H0 = H0 → Kf_fam ≤ C.Kf → CutsK2 Φ.PF C →
          uc8_familylemma_final_statement Φ.PF ρ C χ) :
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
  intervals_of_finalPartVII
    (finalPartVIIAll_of_tracks hfam hQfree hFrames hFast hAmpCol hRel hFastCol
      hWeak hAmp hOut hAmb hFam)

end ThermoBlowup.Dyn.Final
