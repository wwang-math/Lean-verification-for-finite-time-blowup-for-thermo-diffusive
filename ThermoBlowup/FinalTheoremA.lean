import ThermoBlowup.FinZ4
import ThermoBlowup.FinalAdmissible
import ThermoBlowup.FinalInst

/-!
# Theorem A without hypotheses

The assembly in `FinZ3.lean` takes the existence of the final profile family and five statements on its columns as
hypotheses; the column statements are used for Theorem `rc9:admissible` only. Here these hypotheses are removed: the final
family exists and satisfies the column statements (`final_columns`), and `rc9:admissible` follows from them and from Lemma
`uc8:familylemma` (`rc9_admissible_final`). `FinZ4.lean` removes them in the same way (`theoremA_proved`). The statement
`partVII_final` of this file is the one that the later modules use.

* `partVII_final`: all statements of Part VII for one profile family, one choice of the cuts and one cutoff, for
  `1 < ν⁻¹ < 1 + ε_*`, `ρ ≥ 2`, `ρ/(ρ − 1) < ν⁻¹`;
* **`theoremA_unconditional : TheoremA`**;
* `rc9_main_unconditional`, `evo_vanishing_unconditional`, `intervals_unconditional`, `sharpness_unconditional`.
-/

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup ThermoBlowup.Dyn

/-- **All statements of Part VII** hold for a profile family, cuts `(K1)`–`(K4)` and a cutoff, uniformly in a window
`ν⁻¹ < 1 + ε_*` for the diffusivity. The cuts are chosen in the order of the paper. -/
theorem partVII_final :
    ∃ εstar : ℝ, 0 < εstar ∧
      ∀ (ν : ℝ) (ρ : ℕ), 2 / 3 < ν → ν < 1 → ν⁻¹ < 1 + εstar → 2 ≤ ρ → pExp ρ < ν⁻¹ →
        ∃ (wPin : ℝ → ℝ) (βmin : ℝ) (PF : ProfileFamily ν wPin βmin) (C : CutsData) (χ : ℝ → ℝ),
          FinalPartVIIStatements PF ρ C χ ∧ Dyn.VIIC.Need.OriginInputs ν βmin := by
  -- the pin weight and the window
  obtain ⟨wPin₀, hwPin₀⟩ := exists_pinWeight
  obtain ⟨ε_fam, hε_fam_pos, hfam_all⟩ := final_columns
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
  -- the profile family and its columns
  obtain ⟨⟨Φ⟩, hcol⟩ := hfam_all hL1 hL2_fam hwPin₀
  have hF : FinalColumns Φ.PF := hcol Φ
  -- the cuts in the order of the paper
  have hH : (6 : ℝ) ≤ 6 := le_rfl
  have hJsp : (4 : ℝ) ≤ 4 := le_rfl
  have hH0 : (8 : ℝ) ≤ 8 := le_rfl
  have hR : (0 : ℝ) < 1 := one_pos
  have hKm : (0 : ℝ) < 1 := one_pos
  have hKmp : (1 : ℝ) ≤ 2 := by norm_num
  obtain ⟨Kf_S, hKf_S⟩ := S.cutsK2_final Φ 6 8
  obtain ⟨K_hot, _, hTube_all⟩ := C.rc9_tubeimplies_final_exists_Kin Φ hH
  obtain ⟨K_phase, _, hPhase_all⟩ := A.fimiv7_phase_final Φ hH
  obtain ⟨K_o, hOut_all⟩ := uc8_outgoing_of_tracks Φ hL2_ker hH
  obtain ⟨K_amb, hAmb_all⟩ := uc8_ambient_of_tracks Φ hL2_ker hH
  let Kin_lb : ℝ := max (max K_hot K_phase) (max K_o K_amb)
  let Ccut : CutsData :=
    mkCutsData_final 6 4 8 1 1 2 hH hJsp hH0 hR hKm hKmp Kf_S Kin_lb 0 0
  let χ : ℝ → ℝ := physCutoff Ccut.R
  have hCH : Ccut.H = 6 := mkCutsData_final_H ..
  have hCH0 : Ccut.H0 = 8 := mkCutsData_final_H0 ..
  have hKf_lb : Kf_S ≤ Ccut.Kf := le_mkCutsData_final_Kf ..
  have hKin_lb : Kin_lb ≤ Ccut.Kin := le_mkCutsData_final_Kin ..
  -- the statements of Part VII
  have hK2 : CutsK2 Φ.PF Ccut := hKf_S Ccut hCH hCH0 hKf_lb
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

/-- All statements of Part VII, without the inputs of `evo:origin`. -/
theorem partVIIAll_final : FinalPartVIIAll := by
  obtain ⟨εstar, hε, hall⟩ := partVII_final
  refine ⟨εstar, hε, fun ν ρ hν1 hν2 hε' hρ hpL => ?_⟩
  obtain ⟨wPin, βmin, PF, C, χ, h1, _⟩ := hall ν ρ hν1 hν2 hε' hρ hpL
  exact ⟨wPin, βmin, PF, C, χ, h1⟩

/-- **The analytic results of the paper** in the form used by the shooting argument. -/
theorem paperResults_unconditional : PaperResults :=
  paperResults_of_finalPartVII partVIIAll_final

/-- **Theorem A** (finite-time blowup of the thermo-diffusive system near equal diffusivities), without hypotheses. -/
theorem theoremA_unconditional : TheoremA :=
  theoremA_of_finalPartVII partVIIAll_final

/-- **Theorem `rc9:main`** (paper line 30584), without hypotheses. -/
theorem rc9_main_unconditional : rc9_main_statement' :=
  rc9_main_of_finalPartVII partVII_final

/-- **Corollary `evo:vanishing`** (paper line 30777), without hypotheses. -/
theorem evo_vanishing_unconditional : evo_vanishing_statement' :=
  evo_vanishing_of_finalPartVII partVIIAll_final

/-- **Sharpness across diffusivities**, without hypotheses. -/
theorem sharpness_unconditional {δ : ℝ} (hδ : 0 < δ) {ν₀ : ℝ} (hν₀ : ν₀ < 1) :
    ∃ ν : ℝ, ν₀ < ν ∧ ν < 1 ∧ ∃ ρ : ℕ, rhoStar ν < ρ ∧ (ρ : ℝ) < rhoStar ν + δ ∧
      ∃ F₀ T₀ : ℝ → ℝ, IsAdmissibleDatum F₀ ∧ IsAdmissibleDatum T₀ ∧
        ∃ τstar : ℝ, ∃ F T : ℝ → ℝ → ℝ,
          IsMaximalClassicalSolution ν (expPow ρ) F₀ T₀ τstar F T ∧
          (∀ τ ∈ Ico 0 τstar, ∀ X, 0 ≤ F τ X ∧ F τ X ≤ ⨆ x, F₀ x) ∧
          Tendsto (fun τ => T τ 0) (𝓝[<] τstar) atTop :=
  sharpness_of_finalPartVII partVIIAll_final hδ hν₀

/-- **Proposition `ct20:intervals`**, without hypotheses. -/
theorem intervals_unconditional :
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
  intervals_of_finalPartVII partVIIAll_final

end ThermoBlowup.Dyn.Final
