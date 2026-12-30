/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track A (Part 7a2): A4 HJ Sum Decomposition (`interior_HJ_sum_eq_final`, `interior_HJ_decomposition_final`)

Namespace: `ThermoBlowup.Dyn.Final.A`
-/
import ThermoBlowup.FinA7a1

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real InnerProductSpace ComplexConjugate

namespace ThermoBlowup.Dyn.Final.A

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA ThermoBlowup.Dyn.Final

set_option maxHeartbeats 2400000 in
/-- **Part B of `interior_HJ_decomposition`: exact 16-row algebraic identity**
`((Js : ℝ) : ℂ) • Ss.splitKernel (s - t) (gHJ t) = ∑ k : Fin 16, interiorHJRows ... k t`. -/
lemma interior_HJ_sum_eq_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hBurn : fimiv7_allpairinterface_final_statement PF ρ C χ)
    (hphase_stmt : fimiv7_phase_statement' PF ρ C χ)
    (hpinned : filteredprepv6_pinned_statement' PF C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn Ncut : PosPoly) (mcut : ℕ) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (hH' : 0 < H') :
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        (∀ s ∈ Icc s₀ S,
          prepFnNorm ((y.state s).a ν) ((y.state s).P ν) C.H C.Jsp C.Kin
            (y.cutResU' ν ρ χ F T (Icc s₀ S) s) (y.cutResV' ν ρ χ F T (Icc s₀ S) s) ≤
            ((y.state s).P ν) ^ (-H') ∧
          ∀ x ≥ 0,
            |y.cutResU' ν ρ χ F T (Icc s₀ S) s x| + |y.cutResV' ν ρ χ F T (Icc s₀ S) s x| ≤
              Ncut.eval ((y.state s).a ν) * ((y.state s).P ν) ^ 4 * (1 + x) ^ mcut) →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let as := refA ν (y.β s)
          let Ss := PF.five (y.β s) hβs
          let Js := y.factorJ ν ρ s₀ s
          let gHJ : ℝ → AugSpace as := fun t =>
            if ht : βmin ≤ y.β t then
              let HJu := fun x => dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t ht x +
                defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht x
              let HJv := fun x => dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t ht x +
                defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht x
              ((R10.toLpOU as (fun x => (HJu x : ℂ)), R10.toLpOU as (fun x => (HJv x : ℂ))), 0)
            else 0
          ∀ t ∈ Icc s₀ S,
            ((Js : ℝ) : ℂ) • Ss.splitKernel (s - t) (gHJ t) =
              ∑ k : Fin 16, interiorHJRows PF ρ χ F T y s₀ S s hβs k t := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  have hν0 : 0 < ν := by linarith only [PF.hν1]
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  obtain ⟨βgpA, hβgpA_min, hgpA⟩ :=
    interior_groupA_facts_final PF C hBurn hphase_stmt hpinned hcols hraw hP34 hρ hpν hχ
      M₀ Ng Nδ Nn Ncut mcut Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  have hcols' := hcols; obtain ⟨Ncol, βcol, _, hcol⟩ := hcols'
  obtain ⟨Nprof, βp32, _, hp32⟩ := fimiv7_P32_profiles_proved PF.hν1 PF.hν2 C
  have hP34' := hP34; obtain ⟨N34, _, β34, _, _, _, _, h34_g, _, h34_m, _, _⟩ := hP34'
  obtain ⟨βreg, _, _, hreg⟩ :=
    interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsc, _, _, hsc⟩ :=
    interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨βhh1, _, hh1⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le (Ng.mul M₀) (r := pExp ρ - 1) (by linarith only [hp1]) one_pos
  obtain ⟨βEF, _, hEF⟩ := profEvalE_and_profF_global_upper
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  obtain ⟨βAs, hAs⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨βpc, _, hpc⟩ := interior_profile_cont hν
  set βstar : ℝ :=
    max (max (max (max βgpA βcol) (max βp32 β34)) (max (max βreg βsc) (max βhh1 βEF)))
      (max (max βF βC) (max (max βAs βpc) 16))
  have hβstar_min : βmin ≤ βstar :=
    hβgpA_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  refine ⟨βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube hcut s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  have hβ_gpA : βgpA ≤ y.β s₀ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)))
  have hβ_col : ∀ t ∈ Icc s₀ S, βcol ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ_p32 : ∀ t ∈ Icc s₀ S, βp32 ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ_34 : ∀ t ∈ Icc s₀ S, β34 ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ_reg : ∀ t ∈ Icc s₀ S, βreg ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ_sc : βsc ≤ y.β s₀ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))
  have hβ_hh1 : ∀ t ∈ Icc s₀ S, βhh1 ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ_EF : ∀ t ∈ Icc s₀ S, βEF ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ_F : ∀ t ∈ Icc s₀ S, βF ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))
  have hβ_C : ∀ t ∈ Icc s₀ S, βC ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))
  have hβ_As : ∀ t ∈ Icc s₀ S, βAs ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
  have hβ_pc : ∀ t ∈ Icc s₀ S, βpc ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
  have hβ_16 : ∀ t ∈ Icc s₀ S, 16 ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))
  set as := refA ν (y.β s); set Ps := refP ν (y.β s); set μs := refMu ν (y.β s)
  set Es := profEvalE ν (y.β s); set fs := profF ν (y.β s)
  set Ss := PF.five (y.β s) hβs; set Js := y.factorJ ν ρ s₀ s
  have hFs := hF (y.β s) (hβ_F s hs) ν hν
  have has50 : 50000 ≤ as := hFs.1
  have has0 : 0 < as := by linarith only [has50]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ_reg hH1 hH2 hH3 hTube
  have hsc_all := hsc y s₀ S hctx.toChartPathCtx hβ_sc hH1
  obtain ⟨hgu_sum, _, _, _, hA_mem_any⟩ :=
    hgpA F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ_gpA hH1 hH2 hH3 hTube hcut
  let gU := interiorGroupAU ν ρ χ F T y s₀ S
  let gV := interiorGroupAV ν ρ χ F T y s₀ S
  have hA_mem : ∀ k : Fin 9, ∀ t ∈ Icc s₀ S,
      MemLp (fun x => (gU k t x : ℂ)) 2 (ouMeasure (refA ν (y.β t))) ∧
      MemLp (fun x => (gV k t x : ℂ)) 2 (ouMeasure (refA ν (y.β t))) ∧
      MemLp (fun x => (gU k t x : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun x => (gV k t x : ℂ)) 2 (ouMeasure as) := fun k t ht =>
    let hat0 : 0 < refA ν (y.β t) := by linarith only [(hF (y.β t) (hβ_F t ht) ν hν).1]
    ⟨(hA_mem_any k t ht (refA ν (y.β t)) hat0).1, (hA_mem_any k t ht (refA ν (y.β t)) hat0).2,
     (hA_mem_any k t ht as has0).1, (hA_mem_any k t ht as has0).2⟩
  have hca : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, _, _, _, da, _, _, _, _, _, _, _, _⟩ := hC (y.β t) (hβ_C t ht) ν hν
    exact da.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hcμ : ContinuousOn (fun t => refMu ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, _, _, _, _, _, _, _, _, dμ, _, _, _⟩ := hC (y.β t) (hβ_C t ht) ν hν
    exact dμ.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hcP : ContinuousOn (fun t => refP ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, hPd, _⟩ := (hF (y.β t) (hβ_F t ht) ν hν).2.2.2.2.2.2.2.2.2.2
    exact hPd.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hceps : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) := by
    refine chartPathCtx_continuousOn_eps hctx.toChartPathCtx (fun β hβ' => ?_) hβ_C
    obtain ⟨_, _, _, _, da, _, _, _, _, dμ, _, _, _⟩ := hC β hβ' ν hν
    exact ⟨da.continuousAt, dμ.continuousAt⟩
  have hcJ : ContinuousOn (fun t => y.factorJ ν ρ s₀ t) (Icc s₀ S) := fun t ht =>
    (chartPathCtx_hasDerivWithinAt_factorJ hctx.s₀_lt_s₁ hceps ht).continuousWithinAt
  have hcJinv : ContinuousOn (fun t => (y.factorJ ν ρ s₀ t)⁻¹) (Icc s₀ S) :=
    hcJ.inv₀ fun t _ => (Real.exp_pos _).ne'
  have hmaj_cont : ContinuousOn (fun t =>
      y.β t + refA ν (y.β t) + refP ν (y.β t) + refMu ν (y.β t) + (y.factorJ ν ρ s₀ t)⁻¹) (Icc s₀ S) :=
    (((hctx.cont_β.add hca).add hcP).add hcμ).add hcJinv
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hmaj_cont
  set U : ℝ := max (max 1 M0) (max as (max Ps (max μs (y.β s))))
  have hU1 : 1 ≤ U := (le_max_left 1 M0).trans (le_max_left _ _)
  have hU0 : 0 < U := by linarith only [hU1]
  have has_U : as ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hPs_U : Ps ≤ U := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hμs_U : μs ≤ U := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hβs_U : y.β s ≤ U := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hU_t : ∀ t ∈ Icc s₀ S,
      y.β t ≤ U ∧ refA ν (y.β t) ≤ U ∧ refP ν (y.β t) ≤ U ∧ refMu ν (y.β t) ≤ U ∧
      (y.factorJ ν ρ s₀ t)⁻¹ ≤ U := fun t ht => by
    have hFt := hF (y.β t) (hβ_F t ht) ν hν
    have hβt0 : 0 < y.β t := by linarith only [hβ_16 t ht]
    have hat0 : 0 < refA ν (y.β t) := by linarith only [hFt.1]
    have hPt0 : 0 < refP ν (y.β t) := by linarith only [hFt.2.2.2.1]
    have hμt0 : 0 < refMu ν (y.β t) := hFt.2.2.2.2.2.2.2.1
    have hJi0 : 0 < (y.factorJ ν ρ s₀ t)⁻¹ := inv_pos.mpr (Real.exp_pos _)
    have hbd : y.β t + refA ν (y.β t) + refP ν (y.β t) + refMu ν (y.β t) + (y.factorJ ν ρ s₀ t)⁻¹ ≤ U :=
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM0 t ht)).trans
        ((le_max_right 1 M0).trans (le_max_left _ _))
    exact ⟨by linarith only [hbd, hat0, hPt0, hμt0, hJi0], by linarith only [hbd, hβt0, hPt0, hμt0, hJi0],
      by linarith only [hbd, hβt0, hat0, hμt0, hJi0], by linarith only [hbd, hβt0, hat0, hPt0, hJi0],
      by linarith only [hbd, hβt0, hat0, hPt0, hμt0]⟩
  have hbhc1 : ∀ t ∈ Icc s₀ S, |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ S) t| ≤ 1 := fun t ht => by
    have h1 := hh1 ν hν (y.β t) (hβ_hh1 t ht)
    rw [PosPoly.eval_mul, show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h1
    have h2 := (hH1 t ht).2.2.2.2
    change |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ S) t| ≤
      Ng.eval (refA ν (y.β t)) * (M₀.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ)) at h2
    linarith only [h1, h2]
  have hjm_cont : ∀ G : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry G) (Icc s₀ S ×ˢ univ) →
      Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then G t x else 0) := fun G hG => by
    have h1 : Measurable ((Icc s₀ S ×ˢ (univ : Set ℝ)).piecewise (Function.uncurry G) (fun _ => 0)) :=
      hG.measurable_piecewise continuousOn_const (measurableSet_Icc.prod MeasurableSet.univ)
    have heq : (Icc s₀ S ×ˢ (univ : Set ℝ)).piecewise (Function.uncurry G) (fun _ => 0) =
        Function.uncurry fun t x => if t ∈ Icc s₀ S then G t x else 0 := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · have htx : (t, x) ∈ Icc s₀ S ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ x⟩
        simp only [Set.piecewise_eq_of_mem _ _ _ htx, Function.uncurry, ite_eq_left ht]
      · have htx : (t, x) ∉ Icc s₀ S ×ˢ (univ : Set ℝ) := fun h => ht h.1
        simp only [Set.piecewise_eq_of_notMem _ _ _ htx, Function.uncurry, ite_eq_right ht]
    exact heq ▸ h1
  have hc_profFW := hpc y s₀ S hctx.cont_β hβ_pc
  have hm_Et := hjm_cont (fun t x => profEvalE ν (y.β t) x) (Real.continuous_exp.comp_continuousOn hc_profFW.2)
  have hm_ft := hjm_cont _ hc_profFW.1
  have hEs_m : Measurable Es := (Real.continuous_exp.comp (continuousOn_univ.mp
    (((hAs ν hν).2.2.2.2.2.2.2 (y.β s) (hβ_As s hs)).2.2.2.2.2.2.1.2.continuousOn.comp
      continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _)))).measurable
  have hfs_m : Measurable fs := (continuousOn_univ.mp
    (((hAs ν hν).2.2.2.2.2.2.2 (y.β s) (hβ_As s hs)).2.2.2.2.2.2.1.1.continuousOn.comp
      continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _))).measurable
  have hFaUs_m : Measurable (refFaU ν (y.β s)) := by
    have heq : (fun x => if s ∈ Icc s₀ S then refFaU ν (y.β s) x else 0) = refFaU ν (y.β s) := by funext x; rw [ite_eq_left hs]
    exact heq ▸ hreg_all.hm_FaU.comp (measurable_const.prodMk measurable_id)
  have hFaVs_m : Measurable (refFaV ν (y.β s)) := by
    have heq : (fun x => if s ∈ Icc s₀ S then refFaV ν (y.β s) x else 0) = refFaV ν (y.β s) := by funext x; rw [ite_eq_left hs]
    exact heq ▸ hreg_all.hm_FaV.comp (measurable_const.prodMk measurable_id)
  have hF0Us_m : Measurable (refF0U ν (y.β s)) := by
    have heq : (fun x => if s ∈ Icc s₀ S then refF0U ν (y.β s) x else 0) = refF0U ν (y.β s) := by funext x; rw [ite_eq_left hs]
    exact heq ▸ hreg_all.hm_F0U.comp (measurable_const.prodMk measurable_id)
  have hm_mask : ∀ (f : ℝ → ℝ → ℝ), Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then f t x else 0) →
      Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then f t x else 0) := fun f hf => by
    have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then f t x else 0) =
        (univ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry fun t x => if t ∈ Icc s₀ S then f t x else 0) := by
      ext ⟨t, x⟩; by_cases hx : 0 < x
      · have hmem : (t, x) ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := ⟨mem_univ t, hx⟩
        by_cases ht : t ∈ Icc s₀ S
        · simp only [Function.uncurry, Set.indicator_of_mem hmem, ite_eq_left (And.intro ht hx), ite_eq_left ht]
        · simp only [Function.uncurry, Set.indicator_of_mem hmem, ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => ht h.1), ite_eq_right ht]
      · have hnmem : (t, x) ∉ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := fun h => hx h.2
        simp only [Function.uncurry, Set.indicator_of_notMem hnmem, ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => hx h.2)]
    rw [heq]; exact hf.indicator (MeasurableSet.univ.prod measurableSet_Ioi)
  have hphi_mem_s : ∀ t ∈ Icc s₀ S, ∀ (hβt : βmin ≤ y.β t), ∀ i ∈ centralModes,
      MemLp (fun x => ((PF.five (y.β t) hβt).phiU i x : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun x => ((PF.five (y.β t) hβt).phiV i x : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun x => (projPhiDotU PF (y.β t) hβt i x : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun x => (projPhiDotV PF (y.β t) hβt i x : ℂ)) 2 (ouMeasure as) := fun t ht hβt i hi => by
    have hm_t := hreg_all.hm_modes i hi
    have h34_t := h34_m (y.β t) hβt (hβ_34 t ht) i hi
    have h1 : Measurable ((PF.five (y.β t) hβt).phiU i) := by
      have heq : (fun x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (PF.five (y.β t) h).phiU i x else 0 else 0) = (PF.five (y.β t) hβt).phiU i := by funext x; rw [ite_eq_left ht, dite_eq_left hβt]
      exact heq ▸ hm_t.1.comp (measurable_const.prodMk measurable_id)
    have h2 : Measurable ((PF.five (y.β t) hβt).phiV i) := by
      have heq : (fun x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (PF.five (y.β t) h).phiV i x else 0 else 0) = (PF.five (y.β t) hβt).phiV i := by funext x; rw [ite_eq_left ht, dite_eq_left hβt]
      exact heq ▸ hm_t.2.1.comp (measurable_const.prodMk measurable_id)
    have h3 : Measurable (projPhiDotU PF (y.β t) hβt i) := by
      have heq : (fun x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then projPhiDotU PF (y.β t) h i x else 0 else 0) = projPhiDotU PF (y.β t) hβt i := by funext x; rw [ite_eq_left ht, dite_eq_left hβt]
      exact heq ▸ hm_t.2.2.1.comp (measurable_const.prodMk measurable_id)
    have h4 : Measurable (projPhiDotV PF (y.β t) hβt i) := by
      have heq : (fun x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then projPhiDotV PF (y.β t) h i x else 0 else 0) = projPhiDotV PF (y.β t) hβt i := by funext x; rw [ite_eq_left ht, dite_eq_left hβt]
      exact heq ▸ hm_t.2.2.2.comp (measurable_const.prodMk measurable_id)
    exact ⟨memLp_ouMeasure_of_poly_bound (M := N34.eval (refA ν (y.β t)) * √(refP ν (y.β t))) has0 2 h1 fun x hx => by linarith only [h34_t.1 x hx, abs_nonneg ((PF.five (y.β t) hβt).phiV i x)],
      memLp_ouMeasure_of_poly_bound (M := N34.eval (refA ν (y.β t)) * √(refP ν (y.β t))) has0 2 h2 fun x hx => by linarith only [h34_t.1 x hx, abs_nonneg ((PF.five (y.β t) hβt).phiU i x)],
      memLp_ouMeasure_of_poly_bound (M := N34.eval (refA ν (y.β t)) * √(refP ν (y.β t))) has0 2 h3 fun x hx => by linarith only [h34_t.2.2.1 x hx, abs_nonneg (projPhiDotV PF (y.β t) hβt i x)],
      memLp_ouMeasure_of_poly_bound (M := N34.eval (refA ν (y.β t)) * √(refP ν (y.β t))) has0 2 h4 fun x hx => by linarith only [h34_t.2.2.1 x hx, abs_nonneg (projPhiDotU PF (y.β t) hβt i x)]⟩
  let c3u : ℝ → ℝ → ℝ := fun t x =>
    if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then
      (y.state t).remRu PF ρ χ F T h x - y.k t * (refFaU ν (y.β t) x - refFaU ν (y.β s) x) else 0 else 0
  let c3v : ℝ → ℝ → ℝ := fun t x =>
    if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then
      (y.state t).remRv PF ρ χ F T h x - y.k t * (refFaV ν (y.β t) x - refFaV ν (y.β s) x) else 0 else 0
  have hc3u_m : Measurable (Function.uncurry c3u) := by
    have heq : Function.uncurry c3u = fun (p : ℝ × ℝ) =>
        (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (y.state p.1).remRu PF ρ χ F T h p.2 else 0 else 0) -
        (if p.1 ∈ Icc s₀ S then y.k p.1 else 0) * ((if p.1 ∈ Icc s₀ S then refFaU ν (y.β p.1) p.2 else 0) - refFaU ν (y.β s) p.2) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · have hβt := hβ_min t ht; simp only [Function.uncurry, c3u, ite_eq_left ht, dite_eq_left hβt]
      · simp only [Function.uncurry, c3u, ite_eq_right ht, zero_mul, sub_zero]
    rw [heq]; exact hreg_all.hm_Ru.sub ((hreg_all.hm_k.comp measurable_fst).mul (hreg_all.hm_FaU.sub (hFaUs_m.comp measurable_snd)))
  have hc3v_m : Measurable (Function.uncurry c3v) := by
    have heq : Function.uncurry c3v = fun (p : ℝ × ℝ) =>
        (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (y.state p.1).remRv PF ρ χ F T h p.2 else 0 else 0) -
        (if p.1 ∈ Icc s₀ S then y.k p.1 else 0) * ((if p.1 ∈ Icc s₀ S then refFaV ν (y.β p.1) p.2 else 0) - refFaV ν (y.β s) p.2) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · have hβt := hβ_min t ht; simp only [Function.uncurry, c3v, ite_eq_left ht, dite_eq_left hβt]
      · simp only [Function.uncurry, c3v, ite_eq_right ht, zero_mul, sub_zero]
    rw [heq]; exact hreg_all.hm_Rv.sub ((hreg_all.hm_k.comp measurable_fst).mul (hreg_all.hm_FaV.sub (hFaVs_m.comp measurable_snd)))
  set C_c3_in : ℝ := tp.CP.eval U * U + tp.K.eval U * (2 * Ncol.eval U * U)
  have hc3_bd : ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |c3u t x| + |c3v t x| ≤ C_c3_in * (1 + x) ^ 2 := fun t ht x hx => by
    have hβt := hβ_min t ht
    have hFt := hF (y.β t) (hβ_F t ht) ν hν
    have hPt0 : 0 < refP ν (y.β t) := by linarith only [hFt.2.2.2.1]
    have hT := hTube t ht hβt; simp only [state_a_eq, state_P_eq] at hT
    have hΔ1 : deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ≤ 1 := (hsc_all t ht).2.2.2.2.1
    have hR_le : |(y.state t).remRu PF ρ χ F T hβt x| + |(y.state t).remRv PF ρ χ F T hβt x| ≤ tp.CP.eval U * U * (1 + x) ^ 2 := by
      have h1 : |(y.state t).remRu PF ρ χ F T hβt x| + |(y.state t).remRv PF ρ χ F T hβt x| ≤
          tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * (1 + x) ^ 2 := by
        linarith only [hT.2.2.2.1 x hx, abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt x), abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt x)]
      have h2 := mul_le_of_le_one_right (mul_nonneg (tp.CP.eval_nonneg (by linarith only [hFt.1])) hPt0.le) hΔ1
      exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul (tp.CP.eval_mono (by linarith only [hFt.1]) (hU_t t ht).2.1)
        (hU_t t ht).2.2.1 hPt0.le (tp.CP.eval_nonneg hU0.le))) (sq_nonneg _))
    have hk_le : |y.k t| ≤ tp.K.eval U :=
      (hT.2.2.2.2.1.trans (mul_le_of_le_one_right (tp.K.eval_nonneg (by linarith only [hFt.1])) hΔ1)).trans
        (tp.K.eval_mono (by linarith only [hFt.1]) (hU_t t ht).2.1)
    have hFat := ((hcol (y.β t) hβt (hβ_col t ht)).2.1 x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (Ncol.eval_mono (by linarith only [hFt.1]) (hU_t t ht).2.1) (hU_t t ht).2.2.1 hPt0.le (Ncol.eval_nonneg hU0.le)) (by linarith only [hx]))
    have hFas := ((hcol (y.β s) hβs (hβ_col s hs)).2.1 x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (Ncol.eval_mono has0.le has_U) hPs_U hPs0.le (Ncol.eval_nonneg hU0.le)) (by linarith only [hx]))
    have hFdiff : |refFaU ν (y.β t) x - refFaU ν (y.β s) x| + |refFaV ν (y.β t) x - refFaV ν (y.β s) x| ≤ 2 * Ncol.eval U * U * (1 + x) ^ 2 := by
      have h1x : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [hx]
      have h1 : |refFaU ν (y.β t) x - refFaU ν (y.β s) x| + |refFaV ν (y.β t) x - refFaV ν (y.β s) x| ≤ 2 * Ncol.eval U * U * (1 + x) := by
        linarith only [abs_sub (refFaU ν (y.β t) x) (refFaU ν (y.β s) x), abs_sub (refFaV ν (y.β t) x) (refFaV ν (y.β s) x), hFat, hFas]
      exact h1.trans (mul_le_mul_of_nonneg_left h1x (by have := Ncol.eval_nonneg hU0.le; positivity))
    simp only [c3u, c3v, ite_eq_left ht, dite_eq_left hβt]
    have htu := abs_sub ((y.state t).remRu PF ρ χ F T hβt x) (y.k t * (refFaU ν (y.β t) x - refFaU ν (y.β s) x))
    have htv := abs_sub ((y.state t).remRv PF ρ χ F T hβt x) (y.k t * (refFaV ν (y.β t) x - refFaV ν (y.β s) x))
    rw [abs_mul] at htu htv
    have hm := mul_le_mul hk_le hFdiff (add_nonneg (abs_nonneg _) (abs_nonneg _)) (tp.K.eval_nonneg hU0.le)
    rw [mul_add] at hm
    simp only [C_c3_in, add_mul, mul_assoc] at hR_le hm ⊢; linarith only [htu, htv, hR_le, hm]
  have hc3_mem_s : ∀ t ∈ Icc s₀ S,
      MemLp (fun x => (c3u t x : ℂ)) 2 (ouMeasure as) ∧ MemLp (fun x => (c3v t x : ℂ)) 2 (ouMeasure as) := fun t ht =>
    ⟨memLp_ouMeasure_of_poly_bound (M := C_c3_in) has0 2 (hc3u_m.comp (measurable_const.prodMk measurable_id))
        fun x hx => by linarith only [hc3_bd t ht x hx, abs_nonneg (c3v t x)],
     memLp_ouMeasure_of_poly_bound (M := C_c3_in) has0 2 (hc3v_m.comp (measurable_const.prodMk measurable_id))
        fun x hx => by linarith only [hc3_bd t ht x hx, abs_nonneg (c3u t x)]⟩
  have hdil_div : ∀ (f : ℝ → ℝ) (c x : ℝ), dilOp (fun z => f z / c) x = dilOp f x / c := fun f c x => by
    unfold dilOp; rw [deriv_div_const]; ring
  have hc3_psi_eq : ∀ t ∈ Icc s₀ S, ∀ (hβt : βmin ≤ y.β t), ∀ i ∈ centralModes,
      Ss.psiFn i
        (fun z => (y.state t).remRu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
          (y.k t / y.factorJ ν ρ s₀ t) * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
        (fun z => (y.state t).remRv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
          (y.k t / y.factorJ ν ρ s₀ t) * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) =
      (y.factorJ ν ρ s₀ t)⁻¹ * Ss.psiFn i (c3u t) (c3v t) := fun t ht hβt i _ => by
    have h1 : (fun z => (y.state t).remRu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
        (y.k t / y.factorJ ν ρ s₀ t) * (refFaU ν (y.β t) z - refFaU ν (y.β s) z)) =
        fun z => (y.factorJ ν ρ s₀ t)⁻¹ * c3u t z := by
      funext z; dsimp only [c3u]; rw [ite_eq_left ht, dite_eq_left hβt]; ring
    have h2 : (fun z => (y.state t).remRv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
        (y.k t / y.factorJ ν ρ s₀ t) * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) =
        fun z => (y.factorJ ν ρ s₀ t)⁻¹ * c3v t z := by
      funext z; dsimp only [c3v]; rw [ite_eq_left ht, dite_eq_left hβt]; ring
    rw [h1, h2]
    exact psiFn_smul_of_memLp Ss i (y.factorJ ν ρ s₀ t)⁻¹ (hc3_mem_s t ht).1 (hc3_mem_s t ht).2
  set C_C1 : ℝ := (2 * U) * (tp.CD.eval U * U) +
    (2 * U + (1 + ν⁻¹) * (2 * Real.exp 10 * U ^ 2 + 4 * Real.exp 10 * U ^ 3)) * (tp.CP.eval U * U)
  let gHJ : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then
      let HJu := fun x => dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t ht x +
        defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht x
      let HJv := fun x => dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t ht x +
        defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht x
      ((R10.toLpOU as (fun x => (HJu x : ℂ)), R10.toLpOU as (fun x => (HJv x : ℂ))), 0)
    else 0
  dsimp only
  intro t ht
  have hβt := hβ_min t ht
  have hFt := hF (y.β t) (hβ_F t ht) ν hν
  have hat0 : 0 < refA ν (y.β t) := by linarith only [hFt.1]
  have hPt0 : 0 < refP ν (y.β t) := by linarith only [hFt.2.2.2.1]
  have hT := hTube t ht hβt; simp only [state_a_eq, state_P_eq] at hT
  have hJt_pos : 0 < y.factorJ ν ρ s₀ t := Real.exp_pos _
  have hJt_inv_pos : 0 < (y.factorJ ν ρ s₀ t)⁻¹ := inv_pos.mpr hJt_pos
  -- Define the 16 raw unscaled (except C1 already `1/Jt`) real terms `rawU, rawV : Fin 16 → ℝ → ℝ`
  -- Wait: define `termU, termV : Fin 16 → ℝ → ℝ` = the EXACT 16 summands of `HJu, HJv`!
  let Qgu : Fin 9 → ℝ → ℝ := fun k x =>
    gU k t x - ∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (gU k t) (gV k t) * (PF.five (y.β t) hβt).phiU i x
  let Qgv : Fin 9 → ℝ → ℝ := fun k x =>
    gV k t x - ∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (gU k t) (gV k t) * (PF.five (y.β t) hβt).phiV i x
  have hQ_mem : ∀ k : Fin 9, MemLp (fun x => (Qgu k x : ℂ)) 2 (ouMeasure as) ∧ MemLp (fun x => (Qgv k x : ℂ)) 2 (ouMeasure as) := fun k => by
    have hA := hA_mem k t ht
    constructor
    · have h1 : (fun x => (Qgu k x : ℂ)) = fun x => (gU k t x : ℂ) -
          ∑ i ∈ centralModes, (((PF.five (y.β t) hβt).psiFn i (gU k t) (gV k t) : ℝ) : ℂ) * ((PF.five (y.β t) hβt).phiU i x : ℂ) := by
        funext x; dsimp only [Qgu]; push_cast; rfl
      rw [h1]; exact hA.2.2.1.sub (memLp_finset_sum' centralModes fun i hi => (hphi_mem_s t ht hβt i hi).1.const_mul _)
    · have h1 : (fun x => (Qgv k x : ℂ)) = fun x => (gV k t x : ℂ) -
          ∑ i ∈ centralModes, (((PF.five (y.β t) hβt).psiFn i (gU k t) (gV k t) : ℝ) : ℂ) * ((PF.five (y.β t) hβt).phiV i x : ℂ) := by
        funext x; dsimp only [Qgv]; push_cast; rfl
      rw [h1]; exact hA.2.2.2.sub (memLp_finset_sum' centralModes fun i hi => (hphi_mem_s t ht hβt i hi).2.1.const_mul _)
  -- `St.psiFn i (sourceGU_u' t) (sourceGU_v' t) = ∑ k : Fin 9, St.psiFn i (gU k t) (gV k t)`
  have hpsi_sum : ∀ i ∈ centralModes,
      (PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t) (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) =
        ∑ k : Fin 9, (PF.five (y.β t) hβt).psiFn i (gU k t) (gV k t) := fun i _ => by
    have hu : y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t = fun x => ∑ k : Fin 9, gU k t x := funext fun x => (hgu_sum t ht x).1
    have hv : y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t = fun x => ∑ k : Fin 9, gV k t x := funext fun x => (hgu_sum t ht x).2
    rw [hu, hv]
    exact psiFn_finset_sum_of_memLp (PF.five (y.β t) hβt) i Finset.univ (fun k => gU k t) (fun k => gV k t)
      (fun k _ => (hA_mem k t ht).1) (fun k _ => (hA_mem k t ht).2.1)
  let rawU : Fin 16 → ℝ → ℝ := fin16
    (Qgu ⟨0, by decide⟩) (Qgu ⟨1, by decide⟩) (Qgu ⟨2, by decide⟩) (Qgu ⟨3, by decide⟩)
    (Qgu ⟨4, by decide⟩) (Qgu ⟨5, by decide⟩) (Qgu ⟨6, by decide⟩) (Qgu ⟨7, by decide⟩)
    (Qgu ⟨8, by decide⟩)
    (fun x => -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
      psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T hβt) ((y.state t).remRv PF ρ χ F T hβt) * (PF.five (y.β t) hβt).phiU i x))
    (fun x => -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
      (y.state t).modeQ PF ρ χ F T hβt i * projPhiDotU PF (y.β t) hβt i x))
    (fun x =>
      let barWu := fun z => (y.state t).filtWu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t
      let barWv := fun z => (y.state t).filtWv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t
      (refA ν (y.β t) - as) * dilOp barWu x + (refMu ν (y.β t) - μs) * barWu x -
        ((profEvalE ν (y.β t) x - Es x) * barWu x + (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * barWv x))
    (fun x => y.k t * (2 * refA ν (y.β t) * refFaU ν (y.β t) x + 2 * refMu ν (y.β t) * refF0U ν (y.β t) x -
      2 * as * refFaU ν (y.β s) x - 2 * μs * refF0U ν (y.β s) x))
    (fun x => ∑ i ∈ centralModes, (Ss.eig i + as) * Ss.psiFn i (c3u t) (c3v t) * Ss.phiU i x)
    (fun x => -(y.k t * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x))
    (fun x => -((derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t) * (refFaU ν (y.β t) x - refFaU ν (y.β s) x)))
  let rawV : Fin 16 → ℝ → ℝ := fin16
    (Qgv ⟨0, by decide⟩) (Qgv ⟨1, by decide⟩) (Qgv ⟨2, by decide⟩) (Qgv ⟨3, by decide⟩)
    (Qgv ⟨4, by decide⟩) (Qgv ⟨5, by decide⟩) (Qgv ⟨6, by decide⟩) (Qgv ⟨7, by decide⟩)
    (Qgv ⟨8, by decide⟩)
    (fun x => -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
      psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T hβt) ((y.state t).remRv PF ρ χ F T hβt) * (PF.five (y.β t) hβt).phiV i x))
    (fun x => -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
      (y.state t).modeQ PF ρ χ F T hβt i * projPhiDotV PF (y.β t) hβt i x))
    (fun x =>
      let barWu := fun z => (y.state t).filtWu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t
      let barWv := fun z => (y.state t).filtWv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t
      (refA ν (y.β t) - as) * dilOp barWv x +
        ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * barWu x + (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * barWv x))
    (fun x => y.k t * (2 * refA ν (y.β t) * refFaV ν (y.β t) x - 2 * as * refFaV ν (y.β s) x))
    (fun x => ∑ i ∈ centralModes, (Ss.eig i + as) * Ss.psiFn i (c3u t) (c3v t) * Ss.phiV i x)
    (fun x => -(y.k t * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x))
    (fun x => -((derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t) * (refFaV ν (y.β t) x - refFaV ν (y.β s) x)))
  let Jinv : ℝ := (y.factorJ ν ρ s₀ t)⁻¹
  let sc : Fin 16 → ℝ := fin16 Jinv Jinv Jinv Jinv Jinv Jinv Jinv Jinv Jinv Jinv Jinv 1 Jinv Jinv Jinv Jinv
  let termU : Fin 16 → ℝ → ℝ := fun k x => sc k * rawU k x
  let termV : Fin 16 → ℝ → ℝ := fun k x => sc k * rawV k x
  -- `MemLp 2 (ouMeasure as)` for all 16 `rawU k, rawV k`
  have hraw_mem : ∀ k : Fin 16,
      MemLp (fun x => (rawU k x : ℂ)) 2 (ouMeasure as) ∧ MemLp (fun x => (rawV k x : ℂ)) 2 (ouMeasure as) := by
    have hFaUt_m : Measurable (refFaU ν (y.β t)) := by
      have heq : (fun x => if t ∈ Icc s₀ S then refFaU ν (y.β t) x else 0) = refFaU ν (y.β t) := by funext x; rw [ite_eq_left ht]
      exact heq ▸ hreg_all.hm_FaU.comp (measurable_const.prodMk measurable_id)
    have hFaVt_m : Measurable (refFaV ν (y.β t)) := by
      have heq : (fun x => if t ∈ Icc s₀ S then refFaV ν (y.β t) x else 0) = refFaV ν (y.β t) := by funext x; rw [ite_eq_left ht]
      exact heq ▸ hreg_all.hm_FaV.comp (measurable_const.prodMk measurable_id)
    have hF0Ut_m : Measurable (refF0U ν (y.β t)) := by
      have heq : (fun x => if t ∈ Icc s₀ S then refF0U ν (y.β t) x else 0) = refF0U ν (y.β t) := by funext x; rw [ite_eq_left ht]
      exact heq ▸ hreg_all.hm_F0U.comp (measurable_const.prodMk measurable_id)
    have hFaDotUt_m : Measurable (refFaDotU ν (y.β t)) := by
      have heq : (fun x => if t ∈ Icc s₀ S then refFaDotU ν (y.β t) x else 0) = refFaDotU ν (y.β t) := by funext x; rw [ite_eq_left ht]
      exact heq ▸ hreg_all.hm_FaDotU.comp (measurable_const.prodMk measurable_id)
    have hFaDotVt_m : Measurable (refFaDotV ν (y.β t)) := by
      have heq : (fun x => if t ∈ Icc s₀ S then refFaDotV ν (y.β t) x else 0) = refFaDotV ν (y.β t) := by funext x; rw [ite_eq_left ht]
      exact heq ▸ hreg_all.hm_FaDotV.comp (measurable_const.prodMk measurable_id)
    have hFa_mem : MemLp (fun x => (refFaU ν (y.β t) x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (refFaV ν (y.β t) x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (refFaU ν (y.β s) x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (refFaV ν (y.β s) x : ℂ)) 2 (ouMeasure as) := by
      have hct := (hcol (y.β t) hβt (hβ_col t ht)).2.1
      have hcs := (hcol (y.β s) hβs (hβ_col s hs)).2.1
      refine ⟨memLp_ouMeasure_of_poly_bound (M := Ncol.eval (refA ν (y.β t)) * refP ν (y.β t)) has0 1 hFaUt_m fun x hx => by rw [pow_one]; linarith only [hct x hx, abs_nonneg (refFaV ν (y.β t) x)],
        memLp_ouMeasure_of_poly_bound (M := Ncol.eval (refA ν (y.β t)) * refP ν (y.β t)) has0 1 hFaVt_m fun x hx => by rw [pow_one]; linarith only [hct x hx, abs_nonneg (refFaU ν (y.β t) x)],
        memLp_ouMeasure_of_poly_bound (M := Ncol.eval as * Ps) has0 1 hFaUs_m fun x hx => by rw [pow_one]; linarith only [hcs x hx, abs_nonneg (refFaV ν (y.β s) x)],
        memLp_ouMeasure_of_poly_bound (M := Ncol.eval as * Ps) has0 1 hFaVs_m fun x hx => by rw [pow_one]; linarith only [hcs x hx, abs_nonneg (refFaU ν (y.β s) x)]⟩
    have hF0_mem : MemLp (fun x => (refF0U ν (y.β t) x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (refF0U ν (y.β s) x : ℂ)) 2 (ouMeasure as) := by
      have hht : |y.h t| ≤ 1 := by linarith only [hbhc1 t ht, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ S) t)]
      have hhs : |y.h s| ≤ 1 := by linarith only [hbhc1 s hs, abs_nonneg (y.state s).b, abs_nonneg (y.cVelOn ν (Icc s₀ S) s)]
      exact ⟨memLp_ouMeasure_of_poly_bound (M := Nprof.eval (refA ν (y.β t)) * refP ν (y.β t) ^ 2) has0 2 hF0Ut_m fun x hx => by
          linarith only [(hp32 (y.β t) (hβ_p32 t ht) (y.h t) hht).2 x hx, abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * y.h t))],
        memLp_ouMeasure_of_poly_bound (M := Nprof.eval as * Ps ^ 2) has0 2 hF0Us_m fun x hx => by
          linarith only [(hp32 (y.β s) (hβ_p32 s hs) (y.h s) hhs).2 x hx, abs_nonneg (refSdotU ν (y.β s) x), abs_nonneg (refSdotV ν (y.β s) x), abs_nonneg (profW ν (y.β s) x - (calW (y.β s) + 2 * y.h s))]⟩
    intro k; fin_cases k
    · simp only [rawU, rawV, fin16]; exact hQ_mem 0
    · simp only [rawU, rawV, fin16]; exact hQ_mem 1
    · simp only [rawU, rawV, fin16]; exact hQ_mem 2
    · simp only [rawU, rawV, fin16]; exact hQ_mem 3
    · simp only [rawU, rawV, fin16]; exact hQ_mem 4
    · simp only [rawU, rawV, fin16]; exact hQ_mem 5
    · simp only [rawU, rawV, fin16]; exact hQ_mem 6
    · simp only [rawU, rawV, fin16]; exact hQ_mem 7
    · simp only [rawU, rawV, fin16]; exact hQ_mem 8
    · -- k = 9 (B1)
      simp only [rawU, rawV, fin16, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sum]
      exact ⟨((memLp_finset_sum' centralModes fun i hi => (hphi_mem_s t ht hβt i hi).1.const_mul _).const_mul _).neg,
        ((memLp_finset_sum' centralModes fun i hi => (hphi_mem_s t ht hβt i hi).2.1.const_mul _).const_mul _).neg⟩
    · -- k = 10 (B2)
      simp only [rawU, rawV, fin16, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sum]
      exact ⟨((memLp_finset_sum' centralModes fun i hi => (hphi_mem_s t ht hβt i hi).2.2.1.const_mul _).const_mul _).neg,
        ((memLp_finset_sum' centralModes fun i hi => (hphi_mem_s t ht hβt i hi).2.2.2.const_mul _).const_mul _).neg⟩
    · -- k = 11 (C1)
      simp only [rawU, rawV, fin16]
      have hWu_m : Measurable (fun x => if 0 < x then (y.state t).filtWu PF ρ χ F T hβt x else 0) := by
        have heq : (fun x => if t ∈ Icc s₀ S ∧ 0 < x then if h : βmin ≤ y.β t then (y.state t).filtWu PF ρ χ F T h x else 0 else 0) =
            fun x => if 0 < x then (y.state t).filtWu PF ρ χ F T hβt x else 0 := by
          funext x; by_cases hx : 0 < x
          · rw [ite_eq_left (And.intro ht hx), dite_eq_left hβt, ite_eq_left hx]
          · rw [ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => hx h.2), ite_eq_right hx]
        exact heq ▸ (hm_mask _ hreg_all.hm_Wu).comp (measurable_const.prodMk measurable_id)
      have hWv_m : Measurable (fun x => if 0 < x then (y.state t).filtWv PF ρ χ F T hβt x else 0) := by
        have heq : (fun x => if t ∈ Icc s₀ S ∧ 0 < x then if h : βmin ≤ y.β t then (y.state t).filtWv PF ρ χ F T h x else 0 else 0) =
            fun x => if 0 < x then (y.state t).filtWv PF ρ χ F T hβt x else 0 := by
          funext x; by_cases hx : 0 < x
          · rw [ite_eq_left (And.intro ht hx), dite_eq_left hβt, ite_eq_left hx]
          · rw [ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => hx h.2), ite_eq_right hx]
        exact heq ▸ (hm_mask _ hreg_all.hm_Wv).comp (measurable_const.prodMk measurable_id)
      have hDWu_m : Measurable (fun x => if 0 < x then dilOp ((y.state t).filtWu PF ρ χ F T hβt) x else 0) := by
        have heq : (fun x => if t ∈ Icc s₀ S ∧ 0 < x then if h : βmin ≤ y.β t then dilOp ((y.state t).filtWu PF ρ χ F T h) x else 0 else 0) =
            fun x => if 0 < x then dilOp ((y.state t).filtWu PF ρ χ F T hβt) x else 0 := by
          funext x; by_cases hx : 0 < x
          · rw [ite_eq_left (And.intro ht hx), dite_eq_left hβt, ite_eq_left hx]
          · rw [ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => hx h.2), ite_eq_right hx]
        exact heq ▸ hreg_all.hm_DWu.comp (measurable_const.prodMk measurable_id)
      have hDWv_m : Measurable (fun x => if 0 < x then dilOp ((y.state t).filtWv PF ρ χ F T hβt) x else 0) := by
        have heq : (fun x => if t ∈ Icc s₀ S ∧ 0 < x then if h : βmin ≤ y.β t then dilOp ((y.state t).filtWv PF ρ χ F T h) x else 0 else 0) =
            fun x => if 0 < x then dilOp ((y.state t).filtWv PF ρ χ F T hβt) x else 0 := by
          funext x; by_cases hx : 0 < x
          · rw [ite_eq_left (And.intro ht hx), dite_eq_left hβt, ite_eq_left hx]
          · rw [ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => hx h.2), ite_eq_right hx]
        exact heq ▸ hreg_all.hm_DWv.comp (measurable_const.prodMk measurable_id)
      have hEt_m : Measurable (profEvalE ν (y.β t)) := by
        have heq : (fun x => if t ∈ Icc s₀ S then profEvalE ν (y.β t) x else 0) = profEvalE ν (y.β t) := by funext x; rw [ite_eq_left ht]
        exact heq ▸ hm_Et.comp (measurable_const.prodMk measurable_id)
      have hft_m : Measurable (profF ν (y.β t)) := by
        have heq : (fun x => if t ∈ Icc s₀ S then profF ν (y.β t) x else 0) = profF ν (y.β t) := by funext x; rw [ite_eq_left ht]
        exact heq ▸ hm_ft.comp (measurable_const.prodMk measurable_id)
      have hc1_bd : ∀ x > 0, |rawU ⟨11, by decide⟩ x| + |rawV ⟨11, by decide⟩ x| ≤ (U * C_C1) * (1 + x) ^ 4 := fun x hx => by
        simp only [rawU, rawV, fin16]
        rw [hdil_div, hdil_div]
        have h1 : |((refA ν (y.β t) - as) * (dilOp ((y.state t).filtWu PF ρ χ F T hβt) x / y.factorJ ν ρ s₀ t) +
            (refMu ν (y.β t) - μs) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) -
            ((profEvalE ν (y.β t) x - Es x) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) +
              (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * ((y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t)))| +
          |((refA ν (y.β t) - as) * (dilOp ((y.state t).filtWv PF ρ χ F T hβt) x / y.factorJ ν ρ s₀ t) +
            ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) +
              (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * ((y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t)))| =
          (y.factorJ ν ρ s₀ t)⁻¹ * (|(refA ν (y.β t) - as) * dilOp ((y.state t).filtWu PF ρ χ F T hβt) x + (refMu ν (y.β t) - μs) * (y.state t).filtWu PF ρ χ F T hβt x -
            ((profEvalE ν (y.β t) x - Es x) * (y.state t).filtWu PF ρ χ F T hβt x + (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * (y.state t).filtWv PF ρ χ F T hβt x)| +
          |(refA ν (y.β t) - as) * dilOp ((y.state t).filtWv PF ρ χ F T hβt) x +
            ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * (y.state t).filtWu PF ρ χ F T hβt x + (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * (y.state t).filtWv PF ρ χ F T hβt x)|) := by
          rw [ring_c1u_inv, ring_c1v_inv, abs_mul, abs_mul, abs_of_pos hJt_inv_pos, ← mul_add]
        rw [h1]
        have hEFt := hEF ν hν (y.β t) (hβ_EF t ht)
        have hEFs := hEF ν hν (y.β s) (hβ_EF s hs)
        have hΔ1 : deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ≤ 1 := (hsc_all t ht).2.2.2.2.1
        have h1x : 1 ≤ 1 + x := by linarith only [hx]
        have h12 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ h1x (by norm_num)
        have h13 : (1 + x) ^ 3 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ h1x (by norm_num)
        have hDW_le : |dilOp ((y.state t).filtWu PF ρ χ F T hβt) x| + |dilOp ((y.state t).filtWv PF ρ χ F T hβt) x| ≤ tp.CD.eval U * U * (1 + x) ^ 4 :=
          (hT.2.1 x hx.le).trans (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (mul_nonneg (tp.CD.eval_nonneg hat0.le) hPt0.le) hΔ1).trans
            (mul_le_mul (tp.CD.eval_mono hat0.le (hU_t t ht).2.1) (hU_t t ht).2.2.1 hPt0.le (tp.CD.eval_nonneg hU0.le))) (by positivity))
        have hW_le : |(y.state t).filtWu PF ρ χ F T hβt x| + |(y.state t).filtWv PF ρ χ F T hβt x| ≤ tp.CP.eval U * U * (1 + x) ^ 2 := by
          have hA : |(y.state t).filtWu PF ρ χ F T hβt x| + |(y.state t).filtWv PF ρ χ F T hβt x| ≤
              tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * (1 + x) ^ 2 := by
            linarith only [hT.2.2.2.1 x hx.le, abs_nonneg ((y.state t).remRu PF ρ χ F T hβt x), abs_nonneg ((y.state t).remRv PF ρ χ F T hβt x)]
          exact hA.trans (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (mul_nonneg (tp.CP.eval_nonneg hat0.le) hPt0.le) hΔ1).trans
            (mul_le_mul (tp.CP.eval_mono hat0.le (hU_t t ht).2.1) (hU_t t ht).2.2.1 hPt0.le (tp.CP.eval_nonneg hU0.le))) (sq_nonneg _))
        have ha_d : |refA ν (y.β t) - as| ≤ 2 * U := by rw [abs_le]; constructor <;> linarith only [hat0, has0, (hU_t t ht).2.1, has_U]
        have hμ_d : |refMu ν (y.β t) - μs| ≤ 2 * U := by rw [abs_le]; constructor <;> linarith only [hFt.2.2.2.2.2.2.2.1, hFs.2.2.2.2.2.2.2.1, (hU_t t ht).2.2.2.1, hμs_U]
        have hEd : |profEvalE ν (y.β t) x - Es x| ≤ 2 * Real.exp 10 * U ^ 2 := by
          have hA := abs_sub (profEvalE ν (y.β t) x) (Es x); rw [abs_of_pos (hEFt.1 x hx.le).1, abs_of_pos (hEFs.1 x hx.le).1] at hA
          have hPt2 : refP ν (y.β t) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hPt0.le (hU_t t ht).2.2.1 2
          have hPs2 : Ps ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hPs0.le hPs_U 2
          nlinarith only [hA, (hEFt.1 x hx.le).2, (hEFs.1 x hx.le).2, hPt2, hPs2, Real.exp_pos 10]
        have hEfd : |profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x| ≤ 4 * Real.exp 10 * U ^ 3 * (1 + x) := by
          have hA := abs_sub (profEvalE ν (y.β t) x * profF ν (y.β t) x) (Es x * fs x)
          rw [abs_of_pos (mul_pos (hEFt.1 x hx.le).1 (hEFt.2 x hx.le).1), abs_of_pos (mul_pos (hEFs.1 x hx.le).1 (hEFs.2 x hx.le).1)] at hA
          have h2 : profEvalE ν (y.β t) x * profF ν (y.β t) x ≤ 2 * Real.exp 10 * U ^ 3 * (1 + x) := by
            have hP2 := pow_le_pow_left₀ hPt0.le (hU_t t ht).2.2.1 2
            have hB : refP ν (y.β t) ^ 2 * y.β t ≤ U ^ 3 := (mul_le_mul hP2 (hU_t t ht).1 (by linarith only [hβ_16 t ht]) (sq_nonneg U)).trans_eq (by ring)
            have hM := mul_le_mul (hEFt.1 x hx.le).2 (hEFt.2 x hx.le).2 (hEFt.2 x hx.le).1.le (by positivity)
            calc profEvalE ν (y.β t) x * profF ν (y.β t) x ≤ (2 * Real.exp 10 * (refP ν (y.β t) ^ 2 * y.β t)) * (1 + x) := by linarith only [hM]
              _ ≤ (2 * Real.exp 10 * U ^ 3) * (1 + x) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity)) (by linarith only [hx])
              _ = 2 * Real.exp 10 * U ^ 3 * (1 + x) := by ring
          have h3 : Es x * fs x ≤ 2 * Real.exp 10 * U ^ 3 * (1 + x) := by
            have hP2 := pow_le_pow_left₀ hPs0.le hPs_U 2
            have hB : Ps ^ 2 * y.β s ≤ U ^ 3 := (mul_le_mul hP2 hβs_U (by linarith only [hβ_16 s hs]) (sq_nonneg U)).trans_eq (by ring)
            have hM := mul_le_mul (hEFs.1 x hx.le).2 (hEFs.2 x hx.le).2 (hEFs.2 x hx.le).1.le (by positivity)
            calc Es x * fs x ≤ (2 * Real.exp 10 * (Ps ^ 2 * y.β s)) * (1 + x) := by linarith only [hM]
              _ ≤ (2 * Real.exp 10 * U ^ 3) * (1 + x) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity)) (by linarith only [hx])
              _ = 2 * Real.exp 10 * U ^ 3 * (1 + x) := by ring
          linarith only [hA, h2, h3]
        set react := (profEvalE ν (y.β t) x - Es x) * (y.state t).filtWu PF ρ χ F T hβt x +
          (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * (y.state t).filtWv PF ρ χ F T hβt x
        have hreact : |react| ≤ (2 * Real.exp 10 * U ^ 2 + 4 * Real.exp 10 * U ^ 3) * (tp.CP.eval U * U) * (1 + x) ^ 4 := by
          have htri := abs_add_le ((profEvalE ν (y.β t) x - Es x) * (y.state t).filtWu PF ρ χ F T hβt x)
            ((profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * (y.state t).filtWv PF ρ χ F T hβt x)
          rw [abs_mul, abs_mul] at htri
          have hWu : |(y.state t).filtWu PF ρ χ F T hβt x| ≤ tp.CP.eval U * U * (1 + x) ^ 4 :=
            (by linarith only [hW_le, abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt x)] : |(y.state t).filtWu PF ρ χ F T hβt x| ≤ tp.CP.eval U * U * (1 + x) ^ 2).trans
              (mul_le_mul_of_nonneg_left h12 (by have := tp.CP.eval_nonneg hU0.le; positivity))
          have hWv : |(y.state t).filtWv PF ρ χ F T hβt x| ≤ tp.CP.eval U * U * (1 + x) ^ 2 := by
            linarith only [hW_le, abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt x)]
          have hA := mul_le_mul hEd hWu (abs_nonneg _) (by positivity)
          have hB : |profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x| * |(y.state t).filtWv PF ρ χ F T hβt x| ≤
              4 * Real.exp 10 * U ^ 3 * (tp.CP.eval U * U) * (1 + x) ^ 4 :=
            ((mul_le_mul hEfd hWv (abs_nonneg _) (by positivity)).trans_eq (by ring :
              4 * Real.exp 10 * U ^ 3 * (1 + x) * (tp.CP.eval U * U * (1 + x) ^ 2) =
              4 * Real.exp 10 * U ^ 3 * (tp.CP.eval U * U) * (1 + x) ^ 3)).trans
              (mul_le_mul_of_nonneg_left h13 (by have := tp.CP.eval_nonneg hU0.le; positivity))
          simp only [add_mul, mul_assoc] at hA hB ⊢
          linarith only [htri, hA, hB]
        have hu1 := (abs_sub ((refA ν (y.β t) - as) * dilOp ((y.state t).filtWu PF ρ χ F T hβt) x +
            (refMu ν (y.β t) - μs) * (y.state t).filtWu PF ρ χ F T hβt x) react).trans
          (add_le_add (abs_add_le ((refA ν (y.β t) - as) * dilOp ((y.state t).filtWu PF ρ χ F T hβt) x)
            ((refMu ν (y.β t) - μs) * (y.state t).filtWu PF ρ χ F T hβt x)) le_rfl)
        have hv1 := abs_add_le ((refA ν (y.β t) - as) * dilOp ((y.state t).filtWv PF ρ χ F T hβt) x) (ν⁻¹ * react)
        have hν_abs : |ν⁻¹| = ν⁻¹ := abs_of_pos (inv_pos.mpr hν0)
        rw [abs_mul, abs_mul] at hu1; rw [abs_mul, abs_mul, hν_abs] at hv1
        have hA := mul_le_mul ha_d hDW_le (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
        rw [mul_add] at hA
        have hB := mul_le_mul hμ_d ((by linarith only [hW_le, abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt x)] :
          |(y.state t).filtWu PF ρ χ F T hβt x| ≤ tp.CP.eval U * U * (1 + x) ^ 2).trans
            (mul_le_mul_of_nonneg_left h12 (by have := tp.CP.eval_nonneg hU0.le; positivity))) (abs_nonneg _) (by positivity)
        have hC := mul_le_mul_of_nonneg_left hreact (show 0 ≤ 1 + ν⁻¹ by positivity)
        rw [add_mul, one_mul] at hC
        have htot : |(refA ν (y.β t) - as) * dilOp ((y.state t).filtWu PF ρ χ F T hβt) x +
              (refMu ν (y.β t) - μs) * (y.state t).filtWu PF ρ χ F T hβt x - react| +
            |(refA ν (y.β t) - as) * dilOp ((y.state t).filtWv PF ρ χ F T hβt) x + ν⁻¹ * react| ≤
            C_C1 * (1 + x) ^ 4 := by
          simp only [C_C1, add_mul, mul_assoc] at hA hB hC ⊢
          linarith only [hu1, hv1, hA, hB, hC]
        exact (mul_le_mul (hU_t t ht).2.2.2.2 htot (add_nonneg (abs_nonneg _) (abs_nonneg _)) hU0.le).trans_eq (by ring)
      constructor
      · refine memLp_of_poly_bound_pos (M := U * C_C1) has0 4 ?_ fun x hx => by
          have h1 := hc1_bd x hx; simp only [rawU, rawV, fin16] at h1
          linarith only [h1, abs_nonneg ((refA ν (y.β t) - as) * dilOp (fun z => (y.state t).filtWv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t) x +
            ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) +
              (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * ((y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t)))]
        have heq : (fun x => if 0 < x then
            (refA ν (y.β t) - as) * dilOp (fun z => (y.state t).filtWu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t) x +
              (refMu ν (y.β t) - μs) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) -
              ((profEvalE ν (y.β t) x - Es x) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) +
                (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * ((y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t)) else 0) = fun x =>
            (y.factorJ ν ρ s₀ t)⁻¹ * ((refA ν (y.β t) - as) * (if 0 < x then dilOp ((y.state t).filtWu PF ρ χ F T hβt) x else 0) +
              (refMu ν (y.β t) - μs) * (if 0 < x then (y.state t).filtWu PF ρ χ F T hβt x else 0) -
              ((profEvalE ν (y.β t) x - Es x) * (if 0 < x then (y.state t).filtWu PF ρ χ F T hβt x else 0) +
                (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * (if 0 < x then (y.state t).filtWv PF ρ χ F T hβt x else 0))) := by
          funext x; rw [hdil_div]; by_cases hx : 0 < x
          · simp only [ite_eq_left hx]; exact ring_c1u_inv _ _ _ _ _ _ _ _
          · simp only [ite_eq_right hx, mul_zero, add_zero, sub_self]
        rw [heq]; exact measurable_const.mul (((measurable_const.mul hDWu_m).add (measurable_const.mul hWu_m)).sub
          (((hEt_m.sub hEs_m).mul hWu_m).add (((hEt_m.mul hft_m).sub (hEs_m.mul hfs_m)).mul hWv_m)))
      · refine memLp_of_poly_bound_pos (M := U * C_C1) has0 4 ?_ fun x hx => by
          have h1 := hc1_bd x hx; simp only [rawU, rawV, fin16] at h1
          linarith only [h1, abs_nonneg ((refA ν (y.β t) - as) * dilOp (fun z => (y.state t).filtWu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t) x +
            (refMu ν (y.β t) - μs) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) -
            ((profEvalE ν (y.β t) x - Es x) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) +
              (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * ((y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t)))]
        have heq : (fun x => if 0 < x then
            (refA ν (y.β t) - as) * dilOp (fun z => (y.state t).filtWv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t) x +
              ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) +
                (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * ((y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t)) else 0) = fun x =>
            (y.factorJ ν ρ s₀ t)⁻¹ * ((refA ν (y.β t) - as) * (if 0 < x then dilOp ((y.state t).filtWv PF ρ χ F T hβt) x else 0) +
              ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * (if 0 < x then (y.state t).filtWu PF ρ χ F T hβt x else 0) +
                (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * (if 0 < x then (y.state t).filtWv PF ρ χ F T hβt x else 0))) := by
          funext x; rw [hdil_div]; by_cases hx : 0 < x
          · simp only [ite_eq_left hx]; exact ring_c1v_inv _ _ _ _ _ _ _ _
          · simp only [ite_eq_right hx, mul_zero, add_zero]
        rw [heq]; exact measurable_const.mul ((measurable_const.mul hDWv_m).add
          (measurable_const.mul (((hEt_m.sub hEs_m).mul hWu_m).add (((hEt_m.mul hft_m).sub (hEs_m.mul hfs_m)).mul hWv_m))))
    · -- k = 12 (C2)
      simp only [rawU, rawV, fin16, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add]
      exact ⟨((((hFa_mem.1.const_mul _).add (hF0_mem.1.const_mul _)).sub (hFa_mem.2.2.1.const_mul _)).sub (hF0_mem.2.const_mul _)).const_mul _,
        ((hFa_mem.2.1.const_mul _).sub (hFa_mem.2.2.2.const_mul _)).const_mul _⟩
    · -- k = 13 (C3)
      simp only [rawU, rawV, fin16, Complex.ofReal_sum, Complex.ofReal_mul]
      exact ⟨memLp_finset_sum' centralModes fun i hi => (hphi_mem_s s hs hβs i hi).1.const_mul _,
        memLp_finset_sum' centralModes fun i hi => (hphi_mem_s s hs hβs i hi).2.1.const_mul _⟩
    · -- k = 14 (C4)
      simp only [rawU, rawV, fin16, Complex.ofReal_neg, Complex.ofReal_mul]
      have hfd := (h34_g (y.β t) (hβ_34 t ht)).2.2
      have hfdU := memLp_ouMeasure_of_poly_bound (M := N34.eval (refA ν (y.β t)) * refP ν (y.β t) ^ 2) has0 2 hFaDotUt_m fun x hx => by linarith only [hfd x hx, abs_nonneg (refFaDotV ν (y.β t) x)]
      have hfdV := memLp_ouMeasure_of_poly_bound (M := N34.eval (refA ν (y.β t)) * refP ν (y.β t) ^ 2) has0 2 hFaDotVt_m fun x hx => by linarith only [hfd x hx, abs_nonneg (refFaDotU ν (y.β t) x)]
      exact ⟨(hfdU.const_mul _).neg, (hfdV.const_mul _).neg⟩
    · -- k = 15 (C5)
      simp only [rawU, rawV, fin16, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sub]
      exact ⟨((hFa_mem.1.sub hFa_mem.2.2.1).const_mul _).neg,
        ((hFa_mem.2.1.sub hFa_mem.2.2.2).const_mul _).neg⟩
  have hterm_mem : ∀ k : Fin 16,
      MemLp (fun x => (termU k x : ℂ)) 2 (ouMeasure as) ∧ MemLp (fun x => (termV k x : ℂ)) 2 (ouMeasure as) := fun k => by
    have hu : (fun x => (termU k x : ℂ)) = fun x => ((sc k : ℝ) : ℂ) * (rawU k x : ℂ) := by funext x; dsimp only [termU]; push_cast; rfl
    have hv : (fun x => (termV k x : ℂ)) = fun x => ((sc k : ℝ) : ℂ) * (rawV k x : ℂ) := by funext x; dsimp only [termV]; push_cast; rfl
    rw [hu, hv]; exact ⟨(hraw_mem k).1.const_mul _, (hraw_mem k).2.const_mul _⟩
  -- Pointwise equality `HJu = ∑ k : Fin 16, termU k` and `HJv = ∑ k : Fin 16, termV k`
  have hHJ_eq_sum : (fun x => dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t hβt x + defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs hβt x) =
      (fun x => ∑ k : Fin 16, termU k x) ∧
      (fun x => dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t hβt x + defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs hβt x) =
      (fun x => ∑ k : Fin 16, termV k x) := by
    constructor <;> funext x
    · have hQsum : y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x -
          ∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t)
            (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiU i x =
          ∑ k : Fin 9, Qgu k x := by
        rw [(hgu_sum t ht x).1]
        have h1 : (∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t)
            (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiU i x) =
            ∑ k : Fin 9, ∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (gU k t) (gV k t) * (PF.five (y.β t) hβt).phiU i x := by
          calc ∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t)
                (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiU i x
              = ∑ i ∈ centralModes, (∑ k : Fin 9, (PF.five (y.β t) hβt).psiFn i (gU k t) (gV k t)) * (PF.five (y.β t) hβt).phiU i x :=
                Finset.sum_congr rfl fun i hi => by rw [hpsi_sum i hi]
            _ = ∑ i ∈ centralModes, ∑ k : Fin 9, (PF.five (y.β t) hβt).psiFn i (gU k t) (gV k t) * (PF.five (y.β t) hβt).phiU i x :=
                Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
            _ = _ := Finset.sum_comm
        rw [h1, ← Finset.sum_sub_distrib]
      have hsum3 : (∑ i ∈ centralModes, (Ss.eig i + as) *
          Ss.psiFn i (fun z => (y.state t).remRu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
            y.k t / y.factorJ ν ρ s₀ t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
            (fun z => (y.state t).remRv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
            y.k t / y.factorJ ν ρ s₀ t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiU i x) =
          (y.factorJ ν ρ s₀ t)⁻¹ * ∑ i ∈ centralModes, (Ss.eig i + as) * Ss.psiFn i (c3u t) (c3v t) * Ss.phiU i x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_; rw [hc3_psi_eq t ht hβt i hi]; ring
      unfold dividedH_u' defectJstU; dsimp only; simp only [state_a_eq, state_mu_eq]
      rw [hQsum, hsum3, sum_fin9, sum_fin16]
      simp only [termU, sc, rawU, Jinv, fin16, one_mul]
      rw [div_mul_eq_mul_div (y.k t), div_mul_eq_mul_div (y.k t), div_mul_eq_mul_div (y.k t * _),
        mul_comm (refFaU ν (y.β t) x - refFaU ν (y.β s) x), div_mul_eq_mul_div]
      exact ring16_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · have hQsum : y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x -
          ∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t)
            (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiV i x =
          ∑ k : Fin 9, Qgv k x := by
        rw [(hgu_sum t ht x).2]
        have h1 : (∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t)
            (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiV i x) =
            ∑ k : Fin 9, ∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (gU k t) (gV k t) * (PF.five (y.β t) hβt).phiV i x := by
          calc ∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t)
                (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiV i x
              = ∑ i ∈ centralModes, (∑ k : Fin 9, (PF.five (y.β t) hβt).psiFn i (gU k t) (gV k t)) * (PF.five (y.β t) hβt).phiV i x :=
                Finset.sum_congr rfl fun i hi => by rw [hpsi_sum i hi]
            _ = ∑ i ∈ centralModes, ∑ k : Fin 9, (PF.five (y.β t) hβt).psiFn i (gU k t) (gV k t) * (PF.five (y.β t) hβt).phiV i x :=
                Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
            _ = _ := Finset.sum_comm
        rw [h1, ← Finset.sum_sub_distrib]
      have hsum3 : (∑ i ∈ centralModes, (Ss.eig i + as) *
          Ss.psiFn i (fun z => (y.state t).remRu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
            y.k t / y.factorJ ν ρ s₀ t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
            (fun z => (y.state t).remRv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
            y.k t / y.factorJ ν ρ s₀ t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiV i x) =
          (y.factorJ ν ρ s₀ t)⁻¹ * ∑ i ∈ centralModes, (Ss.eig i + as) * Ss.psiFn i (c3u t) (c3v t) * Ss.phiV i x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_; rw [hc3_psi_eq t ht hβt i hi]; ring
      unfold dividedH_v' defectJstV; dsimp only; simp only [state_a_eq]
      rw [hQsum, hsum3, sum_fin9, sum_fin16]
      simp only [termV, sc, rawV, Jinv, fin16, one_mul]
      rw [div_mul_eq_mul_div (y.k t), div_mul_eq_mul_div (y.k t), div_mul_eq_mul_div (y.k t * _),
        mul_comm (refFaV ν (y.β t) x - refFaV ν (y.β s) x), div_mul_eq_mul_div]
      exact ring16_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  -- Now distribute `toH2`, `Ss.splitKernel`, and `((Js : ℝ) : ℂ) •` across `∑ k : Fin 16`!
  rw [dite_eq_left hβt]
  change ((Js : ℝ) : ℂ) • Ss.splitKernel (s - t)
    (toH2 as (fun x => dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t hβt x + defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs hβt x)
      (fun x => dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t hβt x + defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs hβt x), 0) = _
  rw [hHJ_eq_sum.1, hHJ_eq_sum.2,
    toH2_finset_sum_of_memLp Finset.univ termU termV (fun k _ => (hterm_mem k).1) (fun k _ => (hterm_mem k).2)]
  have hprod_sum : (∑ k : Fin 16, toH2 as (termU k) (termV k), (0 : ℂ)) =
      ∑ k : Fin 16, (toH2 as (termU k) (termV k), (0 : ℂ)) :=
    Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  rw [hprod_sum, splitKernel_finset_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsm_k : ((Js : ℝ) : ℂ) • Ss.splitKernel (s - t) (toH2 as (termU k) (termV k), 0) =
      (((Js * sc k : ℝ)) : ℂ) • Ss.splitKernel (s - t) (toH2 as (rawU k) (rawV k), 0) := by
    have h1 : (toH2 as (termU k) (termV k), (0 : ℂ)) = ((sc k : ℝ) : ℂ) • (toH2 as (rawU k) (rawV k), (0 : ℂ)) := by
      dsimp only [termU, termV]
      rw [toH2_smul_of_memLp (sc k) (hraw_mem k).1 (hraw_mem k).2]
      exact Prod.ext rfl (by simp)
    rw [h1, splitKernel_smul, smul_smul, ← Complex.ofReal_mul]
  rw [hsm_k]
  have hJs_div : Js * (y.factorJ ν ρ s₀ t)⁻¹ = Js / y.factorJ ν ρ s₀ t := div_eq_mul_inv _ _ |>.symm
  have hc3_fn_eq : (c3u t = fun z => (y.state t).remRu PF ρ χ F T hβt z - y.k t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z)) ∧
      (c3v t = fun z => (y.state t).remRv PF ρ χ F T hβt z - y.k t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) :=
    ⟨funext fun z => by dsimp only [c3u]; rw [ite_eq_left ht, dite_eq_left hβt],
     funext fun z => by dsimp only [c3v]; rw [ite_eq_left ht, dite_eq_left hβt]⟩
  fin_cases k
  · simp only [interiorHJRows, projRowKernel, toH2, sc, Jinv, rawU, rawV, Qgu, Qgv, gU, gV, interiorGroupAU, interiorGroupAV, fin16, fin9, dite_eq_left hβt]; rw [hJs_div]
  · simp only [interiorHJRows, projRowKernel, toH2, sc, Jinv, rawU, rawV, Qgu, Qgv, gU, gV, interiorGroupAU, interiorGroupAV, fin16, fin9, dite_eq_left hβt]; rw [hJs_div]
  · simp only [interiorHJRows, projRowKernel, toH2, sc, Jinv, rawU, rawV, Qgu, Qgv, gU, gV, interiorGroupAU, interiorGroupAV, fin16, fin9, dite_eq_left hβt]; rw [hJs_div]
  · simp only [interiorHJRows, projRowKernel, toH2, sc, Jinv, rawU, rawV, Qgu, Qgv, gU, gV, interiorGroupAU, interiorGroupAV, fin16, fin9, dite_eq_left hβt]; rw [hJs_div]
  · simp only [interiorHJRows, projRowKernel, toH2, sc, Jinv, rawU, rawV, Qgu, Qgv, gU, gV, interiorGroupAU, interiorGroupAV, fin16, fin9, dite_eq_left hβt]; rw [hJs_div]
  · simp only [interiorHJRows, projRowKernel, toH2, sc, Jinv, rawU, rawV, Qgu, Qgv, gU, gV, interiorGroupAU, interiorGroupAV, fin16, fin9, dite_eq_left hβt]; rw [hJs_div]
  · simp only [interiorHJRows, projRowKernel, toH2, sc, Jinv, rawU, rawV, Qgu, Qgv, gU, gV, interiorGroupAU, interiorGroupAV, fin16, fin9, dite_eq_left hβt]; rw [hJs_div]
  · simp only [interiorHJRows, projRowKernel, toH2, sc, Jinv, rawU, rawV, Qgu, Qgv, gU, gV, interiorGroupAU, interiorGroupAV, fin16, fin9, dite_eq_left hβt]; rw [hJs_div]
  · simp only [interiorHJRows, projRowKernel, toH2, sc, Jinv, rawU, rawV, Qgu, Qgv, gU, gV, interiorGroupAU, interiorGroupAV, fin16, fin9, dite_eq_left hβt]; rw [hJs_div]
  · simp only [interiorHJRows, rawRowKernel, toH2, sc, Jinv, rawU, rawV, fin16, dite_eq_left hβt]; rw [hJs_div]
  · simp only [interiorHJRows, rawRowKernel, toH2, sc, Jinv, rawU, rawV, fin16, dite_eq_left hβt]; rw [hJs_div]
  · simp only [interiorHJRows, toH2, sc, rawU, rawV, fin16, dite_eq_left hβt, mul_one]; rfl
  · simp only [interiorHJRows, rawRowKernel, toH2, sc, Jinv, rawU, rawV, fin16]; rw [hJs_div]
  · simp only [interiorHJRows, rawRowKernel, toH2, sc, Jinv, rawU, rawV, fin16, dite_eq_left hβt, hc3_fn_eq.1, hc3_fn_eq.2]; rw [hJs_div]
  · simp only [interiorHJRows, rawRowKernel, toH2, sc, Jinv, rawU, rawV, fin16]; rw [hJs_div]
  · simp only [interiorHJRows, rawRowKernel, toH2, sc, Jinv, rawU, rawV, fin16]; rw [hJs_div]

/-- **Algebraic 16-row decomposition, `AEStronglyMeasurable`, and uniform `X²`-norm bound**
for the forcing `g_HJ t = (HJ t, 0)` on `Icc s₀ S`. -/
lemma interior_HJ_decomposition_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hBurn : fimiv7_allpairinterface_final_statement PF ρ C χ)
    (hphase_stmt : fimiv7_phase_statement' PF ρ C χ)
    (hpinned : filteredprepv6_pinned_statement' PF C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcr : M.central_row_bounds_static PF)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn Ncut : PosPoly) (mcut : ℕ) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (hH' : 0 < H') :
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        (∀ s ∈ Icc s₀ S,
          prepFnNorm ((y.state s).a ν) ((y.state s).P ν) C.H C.Jsp C.Kin
            (y.cutResU' ν ρ χ F T (Icc s₀ S) s) (y.cutResV' ν ρ χ F T (Icc s₀ S) s) ≤
            ((y.state s).P ν) ^ (-H') ∧
          ∀ x ≥ 0,
            |y.cutResU' ν ρ χ F T (Icc s₀ S) s x| + |y.cutResV' ν ρ χ F T (Icc s₀ S) s x| ≤
              Ncut.eval ((y.state s).a ν) * ((y.state s).P ν) ^ 4 * (1 + x) ^ mcut) →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let as := refA ν (y.β s)
          let Ss := PF.five (y.β s) hβs
          let Js := y.factorJ ν ρ s₀ s
          let gHJ : ℝ → AugSpace as := fun t =>
            if ht : βmin ≤ y.β t then
              let HJu := fun x => dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t ht x +
                defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht x
              let HJv := fun x => dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t ht x +
                defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht x
              ((R10.toLpOU as (fun x => (HJu x : ℂ)), R10.toLpOU as (fun x => (HJv x : ℂ))), 0)
            else 0
          AEStronglyMeasurable gHJ (volume.restrict (Icc s₀ S)) ∧
          (∃ M_HJ : ℝ, ∀ t ∈ Icc s₀ S, ‖gHJ t‖ ≤ M_HJ) ∧
          (∀ t ∈ Icc s₀ S,
            ((Js : ℝ) : ℂ) • Ss.splitKernel (s - t) (gHJ t) =
              ∑ k : Fin 16, interiorHJRows PF ρ χ F T y s₀ S s hβs k t) := by
  obtain ⟨β₁, hβ₁, h1⟩ :=
    interior_HJ_meas_bd_final PF C hBurn hphase_stmt hpinned hcols hraw hcr hP34 hρ hpν hχ
      M₀ Ng Nδ Nn Ncut mcut Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨β₂, _, h2⟩ :=
    interior_HJ_sum_eq_final PF C hBurn hphase_stmt hpinned hcols hraw hP34 hρ hpν hχ
      M₀ Ng Nδ Nn Ncut mcut Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  refine ⟨max β₁ β₂, hβ₁.trans (le_max_left _ _), fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube hcut s hs hβs => ?_⟩
  have hA := h1 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_left _ _).trans hβ₀) hH1 hH2 hH3 hTube hcut s hs hβs
  have hB := h2 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_right _ _).trans hβ₀) hH1 hH2 hH3 hTube hcut s hs hβs
  exact ⟨hA.1, hA.2, hB⟩

private lemma integrableOn_finset_sum' {ι : Type*} [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set ℝ} (F : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ F, IntegrableOn (f i) S) :
    IntegrableOn (fun t => ∑ i ∈ F, f i t) S := by
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrableOn_zero
  | @insert k s hks ih =>
    simp only [Finset.sum_insert hks]
    exact (hf k (Finset.mem_insert_self k s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma projRowKernel_mem_pairFormDomain {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (y : ChartTraj) (s₀ s : ℝ) (hβs : βmin ≤ y.β s)
    (Gu Gv : ℝ → ℝ → ℝ) {t : ℝ} (hne : s - t ≠ 0) :
    R10.pairFormDomain (PF.coupled (y.β s) hβs).ha
      (projRowKernel PF ρ y s₀ s hβs Gu Gv t).1 := by
  have hPhi : ∀ j ∈ unstableModes, (PF.five (y.β s) hβs).PhiAug j ∈ SemigroupReal.augDom (PF.coupled (y.β s) hβs).ha :=
    fun j _ => Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ ((PF.five (y.β s) hβs).phi j).2 (Submodule.smul_mem _ _ (PF.five (y.β s) hβs).hFa_dom), Submodule.mem_top⟩
  exact (splitKernel_mem_pairFormDomain (PF.five (y.β s) hβs) hPhi hne _).smul _

lemma rawRowKernel_mem_pairFormDomain {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (y : ChartTraj) (s₀ s : ℝ) (hβs : βmin ≤ y.β s)
    (Gu Gv : ℝ → ℝ → ℝ) {t : ℝ} (hne : s - t ≠ 0) :
    R10.pairFormDomain (PF.coupled (y.β s) hβs).ha
      (rawRowKernel PF ρ y s₀ s hβs Gu Gv t).1 := by
  have hPhi : ∀ j ∈ unstableModes, (PF.five (y.β s) hβs).PhiAug j ∈ SemigroupReal.augDom (PF.coupled (y.β s) hβs).ha :=
    fun j _ => Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ ((PF.five (y.β s) hβs).phi j).2 (Submodule.smul_mem _ _ (PF.five (y.β s) hβs).hFa_dom), Submodule.mem_top⟩
  exact (splitKernel_mem_pairFormDomain (PF.five (y.β s) hβs) hPhi hne _).smul _

private lemma setIntegral_finset_sum' {ι : Type*} [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {S : Set ℝ} (F : Finset ι)
    (f : ι → ℝ → E) (hf : ∀ i ∈ F, IntegrableOn (f i) S) :
    (∫ t in S, ∑ i ∈ F, f i t) = ∑ i ∈ F, ∫ t in S, f i t := by
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero]
  | @insert k s hks ih =>
    have hk := hf k (Finset.mem_insert_self k s)
    have hs : ∀ i ∈ s, IntegrableOn (f i) S := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hks]
    rw [integral_add hk (integrableOn_finset_sum' s f hs), ih hs]

lemma interiorHJRows_mem_pairFormDomain {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (s₀ S s : ℝ) (hβs : βmin ≤ y.β s) (k : Fin 16)
    {t : ℝ} (hβt : βmin ≤ y.β t) (hne : s - t ≠ 0) :
    R10.pairFormDomain (PF.coupled (y.β s) hβs).ha
      (interiorHJRows PF ρ χ F T y s₀ S s hβs k t).1 := by
  have hPhi : ∀ j ∈ unstableModes, (PF.five (y.β s) hβs).PhiAug j ∈ SemigroupReal.augDom (PF.coupled (y.β s) hβs).ha :=
    fun j _ => Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ ((PF.five (y.β s) hβs).phi j).2 (Submodule.smul_mem _ _ (PF.five (y.β s) hβs).hFa_dom), Submodule.mem_top⟩
  fin_cases k <;> simp only [interiorHJRows, fin16]
  · exact projRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact projRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact projRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact projRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact projRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact projRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact projRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact projRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact projRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact rawRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact rawRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · rw [dite_eq_left hβt]
    exact (splitKernel_mem_pairFormDomain (PF.five (y.β s) hβs) hPhi hne _).smul _
  · exact rawRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact rawRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact rawRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact rawRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne


end ThermoBlowup.Dyn.Final.A
