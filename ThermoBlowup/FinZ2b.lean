/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track Z (Part 2b): Downstream Assembly Wrappers from `shooting_family_of_final`

Derives all seven headline assembly theorems directly from `FinZ2a.shooting_family_of_final`
(with `rc9_physical_statement'` already discharged unconditionally via `FinZ1.rc9_physical_proved`):
1. `blowupFramework_of_finalPartVII` (`Nonempty (BlowupFramework ν ρ)`)
2. `paperResults_of_finalPartVII` (`PaperResults`)
3. `theoremA_of_finalPartVII` (`TheoremA`)
4. `rc9_main_of_finalPartVII` (`rc9_main_statement'`, paper Theorem `rc9:main`, line 30584)
5. `evo_vanishing_of_finalPartVII` (`evo_vanishing_statement'`, paper Corollary `evo:vanishing`, line 30777)
6. `sharpness_of_finalPartVII` (sharpness across diffusivities, `Corollaries.sharpness_of_theoremA`)
7. `intervals_of_finalPartVII` (paper Proposition `ct20:intervals`, `NeumannIntervals.intervals_of_theoremA`)
-/
import ThermoBlowup.FinZ2a
import ThermoBlowup.DynVIIC10
import ThermoBlowup.Corollaries
import ThermoBlowup.NeumannIntervals

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup ThermoBlowup.Dyn

/-- Transparent bundle of the 16 Part VII statements (with SEAMS S7, S8, & S12 repaired statements
`uc8_ambient_final_statement`, `uc8_familylemma_final_statement`, `rc9_tubeimplies_final_statement`,
`rc9_initialstate_final_statement`, `rc9_chart_above_statement`, `G.rc9_cont_at_threshold`,
and both `rc9:physical` and `rc9:reg` discharged unconditionally via `rc9_physical_proved` and
`Reg.scalars_C1`) plus the two cut lower bounds `hKh`, `hKin` at a fixed
`(ν, ρ, wPin, βmin, PF, C, χ)`. -/
abbrev FinalPartVIIStatements {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh ∧
  22 + 220 * (C.H + 10) ≤ C.Kin ∧
  IsPhysCutoff C.R χ ∧
  CutsK2 PF C ∧
  ProfileMainsecBounds PF C ∧
  fimiv7_phase_statement' PF ρ C χ ∧
  uc8_weak_statement' PF ρ C χ ∧
  uc8_amp_statement' PF ρ C χ ∧
  uc8_outgoing_statement' PF ρ C χ ∧
  uc8_ambient_final_statement PF ρ C χ ∧
  uc8_familylemma_final_statement PF ρ C χ ∧
  rc9_admissible_statement' PF ρ C χ ∧
  (∃ β_floor : ℝ,
    rc9_chart_above_statement PF ρ C χ β_floor ∧
    G.rc9_cont_at_threshold PF ρ C χ β_floor) ∧
  rc9_tubeimplies_final_statement PF ρ C χ ∧
  rc9_initialstate_final_statement PF ρ C χ ∧
  evo_origin_statement' PF ρ C χ ∧
  evo_terminal_statement' PF ρ C χ

/-- Uniform existential over a diffusivity window `ν⁻¹ < 1 + εstar` supplying
`FinalPartVIIStatements`. -/
abbrev FinalPartVIIAll : Prop :=
  ∃ εstar : ℝ, 0 < εstar ∧
    ∀ (ν : ℝ) (ρ : ℕ), 2 / 3 < ν → ν < 1 → ν⁻¹ < 1 + εstar → 2 ≤ ρ → pExp ρ < ν⁻¹ →
      ∃ (wPin : ℝ → ℝ) (βmin : ℝ) (PF : ProfileFamily ν wPin βmin) (C : CutsData) (χ : ℝ → ℝ),
        FinalPartVIIStatements PF ρ C χ

/-- **`BlowupFramework ν ρ`** from the repaired Part VII final statements (with `rc9:physical`
discharged unconditionally). -/
theorem blowupFramework_of_finalPartVII {ν : ℝ} {ρ : ℕ}
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹)
    {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) (χ : ℝ → ℝ)
    (h : FinalPartVIIStatements PF ρ C χ) :
    Nonempty (BlowupFramework ν ρ) := by
  rcases h with ⟨hKh, hKin, hχ, hK2, hProf, hPhase, hWeak, hAmp, hOut, hAmb, hFam,
    hAdm, ⟨β_floor, hChart, hCont⟩, hTube, hInit, hOrig, hTerm⟩
  obtain ⟨_, _, _, _, _, _, _, βstar, _, _, _, _, _, _, hfam⟩ :=
    shooting_family_of_final hν1 hν2 hρ hpL PF C χ β_floor hKh hKin hχ hK2 hProf hPhase hWeak hAmp
      hOut hAmb hFam hAdm hChart hCont hTube hInit hOrig hTerm
  obtain ⟨fw, -⟩ := hfam βstar C.Kminus le_rfl le_rfl C.hKmp
  exact ⟨fw⟩

/-- **`PaperResults`** from `FinalPartVIIAll` (with `rc9:physical` discharged unconditionally). -/
theorem paperResults_of_finalPartVII (hAll : FinalPartVIIAll) : PaperResults := by
  obtain ⟨εstar, hε, hMain⟩ := hAll
  refine ⟨εstar, hε, fun ν ρ hν1 hν2 hε' hρ hpL => ?_⟩
  obtain ⟨wPin, βmin, PF, C, χ, h⟩ := hMain ν ρ hν1 hν2 hε' hρ hpL
  exact blowupFramework_of_finalPartVII hν1 hν2 hρ hpL PF C χ h

/-- **`TheoremA`** from `FinalPartVIIAll` (with `rc9:physical` discharged unconditionally). -/
theorem theoremA_of_finalPartVII (hAll : FinalPartVIIAll) : TheoremA :=
  theoremA_of_paperResults (paperResults_of_finalPartVII hAll)

/-- **Corollary `evo:vanishing` (`evo_vanishing_statement'`, paper line 30777)** from
`FinalPartVIIAll`. -/
theorem evo_vanishing_of_finalPartVII (hAll : FinalPartVIIAll) : evo_vanishing_statement' :=
  evo_vanishing_of_theoremA (theoremA_of_finalPartVII hAll)

/-- **Sharpness across diffusivities** (`Corollaries.sharpness_of_theoremA`) from
`FinalPartVIIAll`. -/
theorem sharpness_of_finalPartVII (hAll : FinalPartVIIAll)
    {δ : ℝ} (hδ : 0 < δ) {ν₀ : ℝ} (hν₀ : ν₀ < 1) :
    ∃ ν : ℝ, ν₀ < ν ∧ ν < 1 ∧ ∃ ρ : ℕ, rhoStar ν < ρ ∧ (ρ : ℝ) < rhoStar ν + δ ∧
      ∃ F₀ T₀ : ℝ → ℝ, IsAdmissibleDatum F₀ ∧ IsAdmissibleDatum T₀ ∧
        ∃ τstar : ℝ, ∃ F T : ℝ → ℝ → ℝ,
          IsMaximalClassicalSolution ν (expPow ρ) F₀ T₀ τstar F T ∧
          (∀ τ ∈ Ico 0 τstar, ∀ X, 0 ≤ F τ X ∧ F τ X ≤ ⨆ x, F₀ x) ∧
          Tendsto (fun τ => T τ 0) (𝓝[<] τstar) atTop :=
  sharpness_of_theoremA (theoremA_of_finalPartVII hAll) hδ hν₀

/-- **Proposition `ct20:intervals`** (`NeumannIntervals.intervals_of_theoremA`) from
`FinalPartVIIAll`. -/
theorem intervals_of_finalPartVII (hAll : FinalPartVIIAll) :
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
  intervals_of_theoremA (theoremA_of_finalPartVII hAll)

set_option maxHeartbeats 800000 in
/-- **Theorem `rc9:main` (`rc9_main_statement'`, paper line 30584)** from the repaired final
Part VII statements and `Dyn.VIIC.Need.OriginInputs` (discharged unconditionally for `Φ.PF` by
Track K's `FinK5.originInputs_final`), with `rc9:physical` discharged unconditionally. -/
theorem rc9_main_of_finalPartVII
    (hAll : ∃ εstar : ℝ, 0 < εstar ∧
      ∀ (ν : ℝ) (ρ : ℕ), 2 / 3 < ν → ν < 1 → ν⁻¹ < 1 + εstar → 2 ≤ ρ → pExp ρ < ν⁻¹ →
        ∃ (wPin : ℝ → ℝ) (βmin : ℝ) (PF : ProfileFamily ν wPin βmin) (C : CutsData) (χ : ℝ → ℝ),
          FinalPartVIIStatements PF ρ C χ ∧ Dyn.VIIC.Need.OriginInputs ν βmin) :
    rc9_main_statement' := by
  obtain ⟨εstar, hε, hMain⟩ := hAll
  refine ⟨εstar, hε, fun ν ρ hν1 hν2 hε' hρ hpL => ?_⟩
  have hν0 : 0 < ν := by linarith
  have hρ1 : (1 : ℝ) < (ρ : ℝ) := by
    have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp hρ1
  obtain ⟨wPin, βmin, PF, C, χ,
    ⟨hKh, hKin, hχ, hK2, hProf, hPhase, hWeak, hAmp, hOut, hAmb, hFam,
     hAdm, ⟨β_floor, hChart, hCont⟩, hTube, hInit, hOrig, hTerm⟩, hOrigIn⟩ :=
    hMain ν ρ hν1 hν2 hε' hρ hpL
  obtain ⟨sc, Nδ, Nn, Cstar, S0, Ccap, Cbd, βstar0,
    hsc_cuts, _hCstar, _hS0, hCcap, hCbd, hβs0_gt, hfam⟩ :=
    shooting_family_of_final hν1 hν2 hρ hpL PF C χ β_floor hKh hKin hχ hK2 hProf hPhase hWeak hAmp
      hOut hAmb hFam hAdm hChart hCont hTube hInit hOrig hTerm
  -- Use `Need.OriginInputs` to construct a uniform constant `Nlow := 2 * C.Kplus + 1` and threshold `βlow`
  obtain ⟨hw_lim, NP, βo, hβo_gt, hprof_o⟩ := hOrigIn hν1 hν2
  have hKp_pos : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  let Nlow : PosPoly := PosPoly.const (2 * C.Kplus + 1) (by positivity)
  let Qv : PosPoly :=
    (PosPoly.const C.Kplus hKp_pos).mul
      (Nn.mul (sc.M0.mul (PosPoly.add (PosPoly.const 1 one_pos) (Nn.mul NP))))
  have hQv_lim : Tendsto (fun β => Qv.eval (3 * Real.log β) * β ^ (-(pExp ρ - 1))) atTop (𝓝 0) :=
    Qv.tendsto_eval_three_log_mul_rpow_neg (sub_pos.mpr hp1)
  have hlogP_lim : Tendsto (fun P : ℝ => (|C.Kc| * Real.log P + |innerC0|) / P) atTop (𝓝 0) := by
    have h1 : Tendsto (fun P : ℝ => |C.Kc| * (Real.log P / P)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((isLittleO_log_rpow_atTop (r := 1) one_pos).tendsto_div_nhds_zero.congr'
          (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _; simp [rpow_one])).const_mul |C.Kc|
    have h2 : Tendsto (fun P : ℝ => |innerC0| / P) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [add_zero] using (h1.add h2).congr (fun P => by ring)
  obtain ⟨Pcut, hPcut⟩ := eventually_atTop.mp (hlogP_lim.eventually (Iic_mem_nhds one_pos))
  obtain ⟨βw, hβw⟩ := eventually_atTop.mp
    (hw_lim.eventually (Ici_mem_nhds (by norm_num : (-2 : ℝ) < -1)))
  obtain ⟨βv, hβv⟩ := eventually_atTop.mp
    (hQv_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let βstar : ℝ := max (max βstar0 (max βo (max Pcut 1))) (max (max βw βv) C.Kplus)
  have hβs_0 : βstar0 ≤ βstar := (le_max_left _ _).trans (le_max_left _ _)
  have hβs_o : βo ≤ βstar := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hβs_P : Pcut ≤ βstar :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hβs_1 : 1 ≤ βstar :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hβs_w : βw ≤ βstar := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hβs_v : βv ≤ βstar := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hβs_K : C.Kplus ≤ βstar := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨wPin, βmin, PF, C, χ, sc, Nlow, Cbd, Ccap, βstar,
    hχ, hsc_cuts, hCbd, hCcap, lt_of_lt_of_le hβs0_gt hβs_0, ?_⟩
  intro β₀ K₀ hβ₀_star hK₀_lo hK₀_hi
  obtain ⟨fw, y, hs0_eq, hK0_eq, hβ_eq, hK_eq, hτ_eq, hinit_eq, hcaps, htrapped_ext⟩ :=
    hfam β₀ K₀ (le_trans hβs_0 hβ₀_star) hK₀_lo hK₀_hi
  -- Brouwer selection of a trapped trajectory `θ ∈ cube 4`
  obtain ⟨θ, hθ, htrap⟩ := fw.shoot.exists_trapped'
  have hchart := fw.chart θ hθ htrap
  obtain ⟨τinf, hτlim_fw, hτlt_fw⟩ := hchart.tendsto_tau
  have hτlim : Tendsto (y θ).τ atTop (𝓝 τinf) := by rwa [hτ_eq] at hτlim_fw
  have hτinf_pos : 0 < τinf := by
    have := hτlt_fw fw.shoot.s₀ le_rfl
    rwa [fw.tau_init θ hθ] at this
  -- Classical solution on `[0, τinf)`
  have hsol : IsClassicalSolution ν (expPow ρ) (fw.F₀ θ) (fw.T₀ θ) τinf (fw.F θ) (fw.T θ) := by
    refine IsClassicalSolution.of_forall_lt hτinf_pos fun t ht => ?_
    obtain ⟨s₁, hs₁⟩ := eventually_atTop.mp (hτlim_fw.eventually (lt_mem_nhds ht.2))
    set s := max s₁ (fw.shoot.s₀ + 1)
    have hs0 : fw.shoot.s₀ < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    exact ⟨fw.τ θ s, hs₁ s (le_max_left _ _), fw.solution θ hθ s hs0 (htrap s hs0.le).1⟩
  -- Divergence at the origin `T(τ, 0) → ∞` as `τ ↑ τinf`
  have hblow : Tendsto (fun t => fw.T θ t 0) (𝓝[<] τinf) atTop := by
    obtain ⟨Kinf, -, hKinf⟩ := fw.origin θ hθ htrap τinf hτlim_fw
    have hρpos : (0 : ℝ) < 1 / (ρ : ℝ) := by positivity
    have := hKinf.add_atTop (tendsto_log_inv_rpow_atTop (τinf := τinf) hρpos)
    refine this.congr' (Eventually.of_forall fun t => ?_)
    simp
  have hdatF := fw.datum_F θ hθ
  have hdatT := fw.datum_T θ hθ
  obtain ⟨hTraj_inf, htube_all, hH2_all, hβ_ge_β0⟩ := htrapped_ext θ hθ htrap τinf hτlim
  have hβlim : Tendsto (y θ).β atTop atTop := by
    have := hchart.tendsto_beta
    rwa [hβ_eq] at this
  have hTheta_lim : Tendsto (fun s => ((y θ).state s).Theta ρ) atTop atTop := by
    have hK₀_pos : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hK₀_lo
    have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by linarith
    have hexp_pos : (0 : ℝ) < 1 / ((ρ : ℝ) - 1) := div_pos one_pos (sub_pos.mpr hρ1)
    have hbase : Tendsto (fun s => (y θ).β s / ((ρ : ℝ) * K₀)) atTop atTop :=
      hβlim.atTop_div_const (mul_pos hρ_pos hK₀_pos)
    have hlow_lim : Tendsto (fun s => ((y θ).β s / ((ρ : ℝ) * K₀)) ^ (1 / ((ρ : ℝ) - 1)))
        atTop atTop := (tendsto_rpow_atTop hexp_pos).comp hbase
    refine tendsto_atTop_mono' atTop ?_ hlow_lim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have hKs := hchart.K_bounds s (by rwa [hs0_eq])
    rw [hK_eq, hK0_eq] at hKs
    have hKt_pos : 0 < (y θ).K s := lt_trans (half_pos hK₀_pos) hKs.1
    have hβs_pos : 0 < (y θ).β s := by
      have : 1 ≤ β₀ := le_trans hβs_1 hβ₀_star
      linarith [hβ_ge_β0 s hs]
    unfold ChartState.Theta
    dsimp only [ChartTraj.state]
    exact rpow_le_rpow (div_nonneg hβs_pos.le (mul_pos hρ_pos hK₀_pos).le)
      (div_le_div_of_nonneg_left hβs_pos.le (mul_pos hρ_pos hKt_pos)
        (mul_le_mul_of_nonneg_left hKs.2 hρ_pos.le)) hexp_pos.le
  have hsup_lim : Tendsto (fun τ => ⨆ X, fw.T θ τ X) (𝓝[<] τinf) atTop := by
    refine tendsto_atTop_mono' (𝓝[<] τinf) ?_ hblow
    have hIoo_mem : Ioo 0 τinf ∈ 𝓝[<] τinf := Ioo_mem_nhdsLT hτinf_pos
    filter_upwards [hIoo_mem] with τ hτ
    obtain ⟨s_hi, hs_hi⟩ := eventually_atTop.mp (hτlim.eventually (lt_mem_nhds hτ.2))
    let s1 : ℝ := max s_hi 1
    have hs1_pos : 0 ≤ s1 := le_trans zero_le_one (le_max_right _ _)
    have hτ_le_s1 : τ ≤ (y θ).τ s1 := (hs_hi s1 (le_max_left _ _)).le
    have hcont_τ : ContinuousOn (y θ).τ (Icc 0 s1) :=
      hTraj_inf.1.2.2.2.2.2.2.1.mono fun r hr => hr.1
    have hmem_im : τ ∈ (y θ).τ '' Icc 0 s1 :=
      intermediate_value_Icc hs1_pos hcont_τ ⟨by rw [(hinit_eq θ hθ).2.2]; exact hτ.1.le, hτ_le_s1⟩
    obtain ⟨s, hs, hs_eq⟩ := hmem_im
    have hbdd : BddAbove (Set.range (fw.T θ τ)) := by
      refine ⟨Ccap * ((y θ).state s).Theta ρ, ?_⟩
      rintro _ ⟨X, rfl⟩
      rw [← hs_eq]
      exact ((hH2_all s hs.1 s ⟨hs.1, le_rfl⟩).2.1 X).2
    exact le_ciSup hbdd 0
  have henv : ∀ s ≥ 0,
      ((y θ).state s).Theta ρ - Nlow.eval (((y θ).state s).a ν) ≤ ⨆ X, fw.T θ ((y θ).τ s) X ∧
      ∀ X, fw.T θ ((y θ).τ s) X ≤ Ccap * ((y θ).state s).Theta ρ := by
    intro s hs
    have hupper : ∀ X, fw.T θ ((y θ).τ s) X ≤ Ccap * ((y θ).state s).Theta ρ :=
      fun X => ((hH2_all s hs s ⟨hs, le_rfl⟩).2.1 X).2
    refine ⟨?_, hupper⟩
    have hbdd : BddAbove (Set.range (fw.T θ ((y θ).τ s))) :=
      ⟨Ccap * ((y θ).state s).Theta ρ, by rintro _ ⟨X, rfl⟩; exact hupper X⟩
    refine le_trans ?_ (le_ciSup hbdd 0)
    have hβ_ge_s : βstar ≤ (y θ).β s := le_trans hβ₀_star (hβ_ge_β0 s hs)
    have hβ_o : βo ≤ (y θ).β s := le_trans hβs_o hβ_ge_s
    have hβ_P : Pcut ≤ (y θ).β s := le_trans hβs_P hβ_ge_s
    have hβ_1 : 1 ≤ (y θ).β s := le_trans hβs_1 hβ_ge_s
    have hβ_w : βw ≤ (y θ).β s := le_trans hβs_w hβ_ge_s
    have hβ_v : βv ≤ (y θ).β s := le_trans hβs_v hβ_ge_s
    have hβ_K : C.Kplus ≤ (y θ).β s := le_trans hβs_K hβ_ge_s
    have hβpos : 0 < (y θ).β s := by linarith
    have hpr := hprof_o ((y θ).β s) hβ_o
    have hPpos : 0 < refP ν ((y θ).β s) := lt_of_lt_of_le hβpos hpr.2.2.1
    have hK₀_pos : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hK₀_lo
    have hKs := hchart.K_bounds s (by rwa [hs0_eq])
    rw [hK_eq, hK0_eq] at hKs
    have hKpos : 0 < (y θ).K s := lt_trans (half_pos hK₀_pos) hKs.1
    have hK_le_Kp : (y θ).K s ≤ C.Kplus := le_trans hKs.2 hK₀_hi
    have hqpos : 0 < ((y θ).state s).q := div_pos hβpos hKpos
    have hdecomp : fw.T θ ((y θ).τ s) 0 - ((y θ).state s).Theta ρ =
        (y θ).K s * ((profW ν ((y θ).β s) 0 - calW ((y θ).β s)) / (y θ).β s) -
          2 * (y θ).h s * (y θ).K s / (y θ).β s +
          ((y θ).state s).rawZv ν ρ (fw.T θ) 0 / ((y θ).state s).q := by
      have hzv : ((y θ).state s).rawZv ν ρ (fw.T θ) 0 =
          ((y θ).state s).q * (fw.T θ ((y θ).τ s) 0 - ((y θ).state s).Theta ρ) -
            profW ν ((y θ).β s) 0 + (calW ((y θ).β s) + 2 * (y θ).h s) := by
        unfold ChartState.rawZv ChartState.Wh
        simp only [ChartTraj.state, mul_zero]
      have hq_def : ((y θ).state s).q = (y θ).β s / (y θ).K s := rfl
      rw [hzv, hq_def]
      field_simp [hβpos.ne', hKpos.ne']
      ring
    have hterm1 : -(2 * C.Kplus) ≤
        (y θ).K s * ((profW ν ((y θ).β s) 0 - calW ((y θ).β s)) / (y θ).β s) := by
      have hw1 : (-2 : ℝ) ≤ (profW ν ((y θ).β s) 0 - calW ((y θ).β s)) / (y θ).β s :=
        hβw ((y θ).β s) hβ_w
      have h1 : (y θ).K s * (-2) ≤
          (y θ).K s * ((profW ν ((y θ).β s) 0 - calW ((y θ).β s)) / (y θ).β s) :=
        mul_le_mul_of_nonneg_left hw1 hKpos.le
      nlinarith
    have hterm2 : |2 * (y θ).h s * (y θ).K s / (y θ).β s| ≤ 1 / 2 := by
      have hdom_s := hTraj_inf.1.1 s hs
      dsimp only [ChartState.memDomain, ChartTraj.state] at hdom_s
      have hh : |(y θ).h s| ≤ 1 / 4 :=
        abs_le.mpr ⟨by linarith [hdom_s.2.2.2.1], by linarith [hdom_s.2.2.2.2.1]⟩
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hKpos, abs_of_pos hβpos, div_le_iff₀ hβpos]
      nlinarith
    have hterm3 : |((y θ).state s).rawZv ν ρ (fw.T θ) 0 / ((y θ).state s).q| ≤ 1 / 2 := by
      have h0_le_ζ : 0 ≤ cutPoint (-C.Kc) (refP ν ((y θ).β s)) := by
        unfold cutPoint
        have hPge : Pcut ≤ refP ν ((y θ).β s) := le_trans hβ_P hpr.2.2.1
        have h1 := hPcut (refP ν ((y θ).β s)) hPge
        have hlog_nn : 0 ≤ Real.log (refP ν ((y θ).β s)) :=
          Real.log_nonneg (le_trans hβ_1 hpr.2.2.1)
        have hnum : -(|C.Kc| * Real.log (refP ν ((y θ).β s)) + |innerC0|) ≤
            -C.Kc * Real.log (refP ν ((y θ).β s)) - innerC0 := by
          have := le_abs_self C.Kc; have := neg_abs_le C.Kc
          have := le_abs_self innerC0; have := neg_abs_le innerC0
          nlinarith
        have hdiv := div_le_div_of_nonneg_right hnum hPpos.le
        rw [neg_div] at hdiv
        linarith
      have hN1 := ((hH2_all s hs s ⟨hs, le_rfl⟩).1.1).2 0 ⟨le_rfl, h0_le_ζ⟩
      rw [abs_div, abs_of_pos hqpos]
      have h1d : 1 + (sSup (profW ν ((y θ).β s) '' Ici 0) - profW ν ((y θ).β s) 0) ≤
          (1 + Nn.eval (refA ν ((y θ).β s)) * NP.eval (refA ν ((y θ).β s))) * (y θ).β s := by
        have hd_le : sSup (profW ν ((y θ).β s) '' Ici 0) - profW ν ((y θ).β s) 0 ≤
            Nn.eval (refA ν ((y θ).β s)) * refP ν ((y θ).β s) := hN1.2.1
        have hmul := mul_le_mul_of_nonneg_left hpr.2.2.2 (Nn.eval_pos hpr.1).le
        nlinarith
      have hΔ_nn : 0 ≤ deltaScale sc.M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
        unfold deltaScale
        exact mul_nonneg (sc.M0.eval_pos hpr.1).le (rpow_pos_of_pos hβpos _).le
      have hv_le : |((y θ).state s).rawZv ν ρ (fw.T θ) 0| ≤
          Nn.eval (refA ν ((y θ).β s)) * deltaScale sc.M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) *
            ((1 + Nn.eval (refA ν ((y θ).β s)) * NP.eval (refA ν ((y θ).β s))) * (y θ).β s) :=
        hN1.1.trans (mul_le_mul_of_nonneg_left h1d (mul_nonneg (Nn.eval_pos hpr.1).le hΔ_nn))
      have hq_inv : (((y θ).state s).q)⁻¹ ≤ C.Kplus / (y θ).β s := by
        change ((y θ).β s / (y θ).K s)⁻¹ ≤ C.Kplus / (y θ).β s
        rw [inv_div]
        exact div_le_div_of_nonneg_right hK_le_Kp hβpos.le
      have hcalc : |((y θ).state s).rawZv ν ρ (fw.T θ) 0| / ((y θ).state s).q ≤
          Qv.eval (refA ν ((y θ).β s)) * ((y θ).β s) ^ (-(pExp ρ - 1)) := by
        rw [div_eq_mul_inv]
        have hstep1 := mul_le_mul hv_le hq_inv (inv_nonneg.mpr hqpos.le) (by
          have : 0 ≤ Nn.eval (refA ν ((y θ).β s)) := (Nn.eval_pos hpr.1).le
          have : 0 ≤ NP.eval (refA ν ((y θ).β s)) := (NP.eval_pos hpr.1).le
          positivity)
        have hstep2 : Nn.eval (refA ν ((y θ).β s)) *
              deltaScale sc.M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) *
              ((1 + Nn.eval (refA ν ((y θ).β s)) * NP.eval (refA ν ((y θ).β s))) * (y θ).β s) *
              (C.Kplus / (y θ).β s) =
            Qv.eval (refA ν ((y θ).β s)) * ((y θ).β s) ^ (-(pExp ρ - 1)) := by
          unfold deltaScale
          have hexp : (1 : ℝ) - pExp ρ = -(pExp ρ - 1) := by ring
          rw [hexp]
          simp only [Qv, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
          field_simp [hβpos.ne']
        linarith
      exact hcalc.trans ((mul_le_mul_of_nonneg_right (Qv.eval_mono hpr.1 hpr.2.1)
        (rpow_pos_of_pos hβpos _).le).trans (hβv ((y θ).β s) hβ_v))
    have hNlow_eval : Nlow.eval (((y θ).state s).a ν) = 2 * C.Kplus + 1 := by
      simp only [Nlow, PosPoly.eval_const]
    rw [hNlow_eval]
    have h2' := (abs_le.mp hterm2).2
    have h3' := (abs_le.mp hterm3).1
    linarith
  refine ⟨fw.F₀ θ, fw.T₀ θ, fw.F θ, fw.T θ, τinf, y θ,
    hdatF, hdatT, hcaps θ hθ, isMaximal_of_tendsto_atTop hsol hblow,
    (hinit_eq θ hθ).1, (hinit_eq θ hθ).2.1, (hinit_eq θ hθ).2.2,
    hTraj_inf,
    hsol.fuel_bound hν0.le (fun z => (expPow_pos ρ z).le) hdatF.nonneg
      hdatF.smooth.continuous hdatF.compactSupport,
    htube_all, hβlim, hτlim, hTheta_lim, hsup_lim, henv⟩

end ThermoBlowup.Dyn.Final
