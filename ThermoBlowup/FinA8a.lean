/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track A (Part 8a): S12-Repaired `prepared_row_sharpX_bound_static` (Track B Bridge)

Namespace: `ThermoBlowup.Dyn.Final.A`

Replaces `Need.central_row_bounds PF` (false under S12) in `FinD7.prepared_row_sharpX_bound`
with `M.central_row_bounds_static PF` (proved in Track S `FinS3b`).
-/
import ThermoBlowup.FinM8
import ThermoBlowup.FinD7

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real InnerProductSpace ComplexConjugate

namespace ThermoBlowup.Dyn.Final.A

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA ThermoBlowup.Dyn.Final ThermoBlowup.Dyn.Final.D

section PreparedRowSharpX

set_option maxHeartbeats 1600000 in
/-- **Sharp `X²` prepared-row causal bound on `Icc s₀ s`**:
gains the full `1 / √Ps` factor over `DynVIIA9.prepared_row_bound` for BOTH raw and
`Q_t`-projected prepared rows, using ONLY `trajsourcev6_theorem_final_statement`,
`Need.artificialv4_opnorm_kernel`, `causal_nearby_prepFnNorm_le`, and literal `NEEDS.md`
modal bounds (`hcr`, `hFaRows`, `hP34`). -/
theorem prepared_row_sharpX_bound_static {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData)
    (hThm : trajsourcev6_theorem_final_statement PF ρ C)
    (hOp : Need.artificialv4_opnorm_kernel PF C)
    (hCR : M.central_row_bounds_static PF)
    (hFaR : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (M₀ Ng : PosPoly)
    (c Mexp : ℝ) (m : ℕ) (N : PosPoly) (J' : ℝ)
    (_hMexp : 0 ≤ Mexp) (_hJ' : 0 < J') :
    ∃ (Nout : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (y : ChartTraj) (s₀ s₁ : ℝ) (Gu Gv : ℝ → ℝ → ℝ),
        ChartPathCtx ν ρ y s₀ s₁ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
        Measurable (Function.uncurry Gu) →
        Measurable (Function.uncurry Gv) →
        (∀ t ∈ Icc s₀ s₁,
          let at' := refA ν (y.β t)
          let Pt := refP ν (y.β t)
          IsPrepFinite Pt C.Jsp C.Kin (Gu t) (Gv t) ∧
          prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N.eval at' * Real.exp (c * at') ∧
          ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤
            N.eval at' * Real.exp (c * at') * Pt ^ Mexp * (1 + x) ^ m) →
        ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ y.β s,
          let as := refA ν (y.β s)
          let Ps := refP ν (y.β s)
          let Ss := PF.five (y.β s) hβs
          let Js := y.factorJ ν ρ s₀ s
          let QGu := fun t x =>
            if ht : βmin ≤ y.β t then
              Gu t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiU i x
            else 0
          let QGv := fun t x =>
            if ht : βmin ≤ y.β t then
              Gv t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiV i x
            else 0
          let fRaw : ℝ → AugSpace as := fun t =>
            let rJ := Js / y.factorJ ν ρ s₀ t
            let src : H2Space as :=
              (R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ)))
            ((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t) (src, 0)
          let fProj : ℝ → AugSpace as := fun t =>
            let rJ := Js / y.factorJ ν ρ s₀ t
            let src : H2Space as :=
              (R10.toLpOU as (fun x => (QGu t x : ℂ)), R10.toLpOU as (fun x => (QGv t x : ℂ)))
            ((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t) (src, 0)
          let farSet := Icc s₀ s ∩ {t | 1 < |refA ν (y.β t) - as|}
          (IntegrableOn fRaw (Icc s₀ s) ∧
            IntegrableOn (fun t => ‖(fRaw t).1‖) (Icc s₀ s) ∧
            (∫ t in Icc s₀ s, ‖(fRaw t).1‖) ≤ Nout.eval as * Real.exp (c * as) / √Ps ∧
            (∫ t in farSet, ‖(fRaw t).1‖) ≤ Nout.eval as * Real.exp (c * as) / Ps ^ J') ∧
          (IntegrableOn fProj (Icc s₀ s) ∧
            IntegrableOn (fun t => ‖(fProj t).1‖) (Icc s₀ s) ∧
            (∫ t in Icc s₀ s, ‖(fProj t).1‖) ≤ Nout.eval as * Real.exp (c * as) / √Ps ∧
            (∫ t in farSet, ‖(fProj t).1‖) ≤ Nout.eval as * Real.exp (c * as) / Ps ^ J') := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨Ncr, βcr, hβcr_min, hcr⟩ := hCR
  obtain ⟨Nfa, βfa, hβfa_min, hfa_bds, _⟩ := hFaR
  obtain ⟨N34, _, β34, _, _, hβ34_min, _, _, _, h34_m, _, h34_meas⟩ := hP34
  obtain ⟨σ_op, βop, NqOp, hσop_pos, hβop_min, hop⟩ := hOp
  obtain ⟨Cv, βsp, hCv_pos, _, hsp⟩ := isSlowPathOnPow_exp PF.hν1 PF.hν2 hρ C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨βF, hβF1, hF⟩ := refA_facts_eventually
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  -- Combined prepared polynomial for `Q_t G`
  set N_Q : PosPoly := ((PosPoly.const 2 two_pos).mul N).add
    ((PosPoly.const 8 (by norm_num)).mul ((Ncr.mul (Nfa.add (N34.add (PosPoly.const 1 one_pos)))).mul N))
  set M_Q : ℝ := max Mexp 1
  set m_Q : ℕ := max m 2
  have hMQ_nn : 0 ≤ M_Q := le_max_of_le_right zero_le_one
  set J'' : ℝ := max J' 1
  have hJ''_pos : 0 < J'' := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨σ_th, βth, hσth_pos, hβth_min, hth_q⟩ := hThm hρ ((Ng.deg : ℝ) + 4) Cv |c| M_Q m_Q N_Q
    (by positivity) hCv_pos (abs_nonneg c) hMQ_nn
  obtain ⟨Nq, NqJ, hth_spec⟩ := hth_q 0 J'' hJ''_pos
  set σ_min : ℝ := min σ_th σ_op
  have hσmin_pos : 0 < σ_min := lt_min hσth_pos hσop_pos
  obtain ⟨βJ, _, hJ_rat⟩ := factorJ_ratio_bounds PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng hσmin_pos
  set Cnear : ℝ := (2 : ℝ) ^ C.H * Real.exp |c|
  have hCnear_pos : 0 < Cnear := by positivity
  set Nout : PosPoly := ((PosPoly.const Cnear hCnear_pos).mul (N_Q.mul (NqOp 0))).add (Nq.add NqJ)
  set βlog : ℝ := Real.exp (2 * |innerC0| + 1)
  set βstar : ℝ := max (max (max βcr βfa) (max β34 βsp))
    (max (max βth (max βop βJ)) (max βF (max βC (max βlog 16))))
  have hβstar_min : βmin ≤ βstar :=
    hβcr_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nout, βstar, hβstar_min, fun y s₀ s₁ Gu Gv hctx hβ₀ hH1 hGu_m hGv_m hG_bds s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ s₁, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ s₁, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  have hsub_s : Icc s₀ s ⊆ Icc s₀ s₁ := Icc_subset_Icc_right hs.2
  have hpath := hsp c y s₀ s₁ hctx
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀))) hH1
  have hrat := hJ_rat y s₀ s₁ hctx
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 s hs
  set Ds := PF.coupled (y.β s) hβs
  set Ss := PF.five (y.β s) hβs
  set as := refA ν (y.β s)
  set Ps := refP ν (y.β s)
  set Js := y.factorJ ν ρ s₀ s
  have hβF_le : ∀ t ∈ Icc s₀ s₁, βF ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))
  have hβC_le : ∀ t ∈ Icc s₀ s₁, βC ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
  have hFs := hF (y.β s) (hβF_le s hs) ν hν
  have has50 : 50000 ≤ as := hFs.1
  have has_pos : 0 < as := by linarith only [has50]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hPs_pos : 0 < Ps := by linarith only [hPs8]
  have hsqPs_pos : 0 < √Ps := Real.sqrt_pos.mpr hPs_pos
  -- Monotonicity of `refA ν` on `Ici βF`, hence `refA ν (y.β t) ≤ as` for `t ∈ Icc s₀ s`
  have hrefA_mono : MonotoneOn (refA ν) (Ici βF) :=
    monotoneOn_refA_of_deriv fun β hβ => by
      obtain ⟨a', ha', hlo, _⟩ := (hF β hβ ν hν).2.2.2.2.2.2.2.2.2.1
      have hβ0 : 0 < β := lt_of_lt_of_le (by linarith only [hβF1]) hβ
      exact ⟨a', ha', by nlinarith only [hlo, hβ0]⟩
  have ha_le_as : ∀ t ∈ Icc s₀ s, refA ν (y.β t) ≤ as := fun t ht => by
    have hβ_le : y.β t ≤ y.β s := chartPathCtx_monotoneOn_beta hctx hH1 (hsub_s ht) hs ht.2
    exact hrefA_mono (hβF_le t (hsub_s ht)) (hβF_le s hs) hβ_le
  -- Continuity of `a, P, eps, J` on `Icc s₀ s₁`
  have hca : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ s₁) := fun t ht => by
    obtain ⟨_, _, _, _, da, _, _, _, _, _, _, _, _⟩ := hC (y.β t) (hβC_le t ht) ν hν
    exact da.continuousAt.comp_continuousWithinAt (chartPathCtx_continuousOn_β hctx t ht)
  have hcP : ContinuousOn (fun t => refP ν (y.β t)) (Icc s₀ s₁) := fun t ht => by
    obtain ⟨P', hPd, _⟩ := (hF (y.β t) (hβF_le t ht) ν hν).2.2.2.2.2.2.2.2.2.2
    exact hPd.continuousAt.comp_continuousWithinAt (chartPathCtx_continuousOn_β hctx t ht)
  have hceps : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ s₁) :=
    chartPathCtx_continuousOn_eps hctx (fun β hβ' => by
      obtain ⟨_, _, _, _, da, _, _, _, _, dμ, _, _, _⟩ := hC β hβ' ν hν
      exact ⟨da.continuousAt, dμ.continuousAt⟩) hβC_le
  have hcJ : ContinuousOn (fun t => y.factorJ ν ρ s₀ t) (Icc s₀ s₁) := fun t ht =>
    (chartPathCtx_hasDerivWithinAt_factorJ hctx.s₀_lt_s₁ hceps ht).continuousWithinAt
  have hrJ_aesm : AEStronglyMeasurable (fun t => ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ)) (volume.restrict (Icc s₀ s)) :=
    (Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_const.div hcJ fun t _ => (Real.exp_pos _).ne').mono hsub_s)).aestronglyMeasurable
      measurableSet_Icc
  have hPhi_dom : ∀ j ∈ unstableModes, Ss.PhiAug j ∈ SemigroupReal.augDom Ds.ha := fun j _ =>
    Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ (Ss.phi j).2 (Submodule.smul_mem _ _ Ss.hFa_dom), Submodule.mem_top⟩
  have hne_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ s)), s - t ≠ 0 := by
    have hsing : volume ({s} : Set ℝ) = 0 := Real.volume_singleton
    have h1 : ∀ᵐ t ∂volume, t ∉ ({s} : Set ℝ) := by rw [ae_iff]; simp [hsing]
    filter_upwards [ae_restrict_of_ae h1] with t ht hst; exact ht (by simp [sub_eq_zero.mp hst])
  -- Operator-norm kernel at `β = y.β s`
  obtain ⟨kY, kX, hk_nn, hk_mom, hk_op⟩ := hop (y.β s) hβs
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))
  obtain ⟨_, hkX_int, _, hkX_bd⟩ := hk_mom 0
  simp only [pow_zero, one_mul, mul_one] at hkX_int hkX_bd
  -- Measurable near/far partition of `Icc s₀ s`
  set nearSet : Set ℝ := Icc s₀ s ∩ {t | |refA ν (y.β t) - as| ≤ 1}
  set farSet : Set ℝ := Icc s₀ s ∩ {t | 1 < |refA ν (y.β t) - as|}
  have hfar_m : MeasurableSet farSet := by
    let a_ext : ℝ → ℝ := (Icc s₀ s).piecewise (fun t => |refA ν (y.β t) - as|) (fun _ => 0)
    have ha_ext_m : Measurable a_ext :=
      (((hca.mono hsub_s).sub continuousOn_const).abs).measurable_piecewise continuousOn_const measurableSet_Icc
    have heq : farSet = Icc s₀ s ∩ a_ext ⁻¹' Ioi 1 := by
      ext t; by_cases ht : t ∈ Icc s₀ s <;> simp [farSet, a_ext, ht]
    rw [heq]; exact measurableSet_Icc.inter (ha_ext_m measurableSet_Ioi)
  have hnear_m : MeasurableSet nearSet := by
    have heq : nearSet = Icc s₀ s \ farSet := by
      ext t; simp only [nearSet, farSet, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq, not_and, not_lt]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩⟩
    rw [heq]; exact measurableSet_Icc.diff hfar_m
  have hunion : nearSet ∪ farSet = Icc s₀ s := by
    ext t; simp only [nearSet, farSet, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases le_or_gt |refA ν (y.β t) - as| 1 with h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h1⟩
  have hdisj : Disjoint nearSet farSet := by
    rw [Set.disjoint_left]; intro t h1 h2
    have h1' : |refA ν (y.β t) - as| ≤ 1 := h1.2
    have h2' : 1 < |refA ν (y.β t) - as| := h2.2
    linarith only [h1', h2']
  -- Core runner: given ANY jointly measurable `(Hu, Hv)` obeying `(N_Q, M_Q, m_Q)` + `IsPrepFinite`, prove all 4 bounds!
  have hrun : ∀ (Hu Hv : ℝ → ℝ → ℝ),
      Measurable (Function.uncurry Hu) → Measurable (Function.uncurry Hv) →
      (∀ t ∈ Icc s₀ s₁,
        let at' := refA ν (y.β t)
        let Pt := refP ν (y.β t)
        IsPrepFinite Pt C.Jsp C.Kin (Hu t) (Hv t) ∧
        prepFnNorm at' Pt C.H C.Jsp C.Kin (Hu t) (Hv t) ≤ N_Q.eval at' * Real.exp (c * at') ∧
        ∀ x ≥ 0, |Hu t x| + |Hv t x| ≤ N_Q.eval at' * Real.exp (c * at') * Pt ^ M_Q * (1 + x) ^ m_Q) →
      let f : ℝ → AugSpace as := fun t =>
        let rJ := Js / y.factorJ ν ρ s₀ t
        let src : H2Space as :=
          (R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ)))
        ((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t) (src, 0)
      IntegrableOn f (Icc s₀ s) ∧
      IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ s) ∧
      (∫ t in Icc s₀ s, ‖(f t).1‖) ≤ Nout.eval as * Real.exp (c * as) / √Ps ∧
      (∫ t in farSet, ‖(f t).1‖) ≤ Nout.eval as * Real.exp (c * as) / Ps ^ J' := by
    intro Hu Hv hHum hHvm hHbds
    have hth := (hth_spec s₀ s₁ y.β (fun a => Real.exp (c * a))
      (fun t ht => (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
      hpath).1 Hu Hv hHum hHvm hHbds (Icc s₀ s) measurableSet_Icc hsub_s s hs hβs
    obtain ⟨hintY_th, hintX_th, _, _, hbdFar_th⟩ := hth
    simp only [pow_zero, one_mul, mul_one] at hintY_th hintX_th hbdFar_th
    -- Measurability & integrability on `Icc s₀ s`
    have hcont_env : ContinuousOn (fun t => N_Q.eval (refA ν (y.β t)) * Real.exp (c * refA ν (y.β t)) *
        (refP ν (y.β t)) ^ M_Q) (Icc s₀ s₁) :=
      ((N_Q.continuous_eval.comp_continuousOn hca).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hca))).mul
        (hcP.rpow_const fun t ht => Or.inl (by linarith only [(hF (y.β t) (hβF_le t ht) ν hν).2.2.2.1]))
    obtain ⟨M_unif, hM_unif⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_env
    have hsrc_m : AEStronglyMeasurable (fun t =>
        ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))) : H2Space as))
        (volume.restrict (Icc s₀ s)) :=
      aestronglyMeasurable_toLpOU_pair_of_joint has_pos m_Q hHum hHvm fun t ht x hx => by
        refine (hHbds t (hsub_s ht)).2.2 x hx |>.trans ?_
        have h1 := hM_unif t (hsub_s ht); rw [Real.norm_eq_abs] at h1
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans h1) (by positivity)
    have hsk_m : AEStronglyMeasurable (fun t =>
        Ss.splitKernel (s - t) ((R10.toLpOU as (fun x => (Hu t x : ℂ)),
          R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)) (volume.restrict (Icc s₀ s)) :=
      aestronglyMeasurable_splitKernel_of Ss s measurableSet_Icc (hsrc_m.prodMk aestronglyMeasurable_const)
    have hf_m : AEStronglyMeasurable (fun t =>
        ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0))
        (volume.restrict (Icc s₀ s)) := hrJ_aesm.smul hsk_m
    have hf_dom_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ s)),
        R10.pairFormDomain Ds.ha ((((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1) := by
      filter_upwards [hne_ae] with t hne
      exact (splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _
    have hf_Y_m : AEStronglyMeasurable (fun t => Ss.augYNorm C.M
        (((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)))
        (volume.restrict (Icc s₀ s)) :=
      aestronglyMeasurable_augYNorm_of_aestronglyMeasurable Ss C
        (by linarith only [hPs8]) (by linarith only [hPs8, innerC0_bounds.2]) hf_m hf_dom_ae
    have hf_X_m : AEStronglyMeasurable (fun t => ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖)
        (volume.restrict (Icc s₀ s)) :=
      (continuous_fst.comp_aestronglyMeasurable hf_m).norm
    have hrat_th : ∀ t ∈ Icc s₀ s, Js / y.factorJ ν ρ s₀ t ≤ Real.exp (σ_th * as * |s - t|) := fun t ht =>
      (hrat t (hsub_s ht)).2.1.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) has_pos.le) (abs_nonneg _)))
    have hrat_op : ∀ t ∈ Icc s₀ s, Js / y.factorJ ν ρ s₀ t ≤ Real.exp (σ_op * as * |s - t|) := fun t ht =>
      (hrat t (hsub_s ht)).2.1.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) has_pos.le) (abs_nonneg _)))
    have hpt_Y : ∀ᵐ t ∂(volume.restrict (Icc s₀ s)),
        Ss.augYNorm C.M (((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)) ≤
        Real.exp (σ_th * as * |s - t|) * Ss.augYNorm C.M (Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne_ae] with t ht hne
      have hd := splitKernel_mem_pairFormDomain Ss hPhi_dom hne
        ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)
      have hsc := augYNorm_smul_le_of Ss C.M ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) hd
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrat t (hsub_s ht)).1] at hsc
      exact hsc.trans (mul_le_mul_of_nonneg_right (hrat_th t ht) (augYNorm_nonneg_of Ss C.M _))
    have hpt_X : ∀ᵐ t ∂(volume.restrict (Icc s₀ s)),
        ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖ ≤
        Real.exp (σ_th * as * |s - t|) * ‖(Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrat t (hsub_s ht)).1]
      exact mul_le_mul_of_nonneg_right (hrat_th t ht) (norm_nonneg _)
    have hY_int : IntegrableOn (fun t => Ss.augYNorm C.M
        (((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0))) (Icc s₀ s) :=
      hintY_th.mono' hf_Y_m (hpt_Y.mono fun t ht => by
        rw [Real.norm_of_nonneg (augYNorm_nonneg_of Ss C.M _)]; exact ht)
    have hX_int : IntegrableOn (fun t => ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖) (Icc s₀ s) :=
      hintX_th.mono' hf_X_m (hpt_X.mono fun t ht => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact ht)
    have hf_int := integrableOn_augSpace_of_augYNorm_and_fst Ss C.M hf_m hY_int hX_int
    -- Far-set bound (both `/ Ps ^ J''` and `/ Ps ^ J'`)
    have hI_far_J'' : (∫ t in farSet, ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖) ≤
        NqJ.eval as * Real.exp (c * as) / Ps ^ J'' := by
      have hsub_f : farSet ⊆ Icc s₀ s := inter_subset_left
      have hpt_far : ∀ᵐ t ∂(volume.restrict farSet),
          ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖ ≤
          Real.exp (σ_th * as * |s - t|) * Ss.augYNorm C.M (Ss.splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)) +
          Real.exp (σ_th * as * |s - t|) * ‖(Ss.splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖ := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_f hpt_X] with t h2
        have hY_nn : 0 ≤ Real.exp (σ_th * as * |s - t|) * Ss.augYNorm C.M (Ss.splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)) :=
          mul_nonneg (Real.exp_pos _).le (augYNorm_nonneg_of Ss C.M _)
        linarith only [h2, hY_nn]
      exact (integral_mono_ae (hX_int.mono_set hsub_f) ((hintY_th.add hintX_th).mono_set hsub_f) hpt_far).trans hbdFar_th
    have hNqJ_le : NqJ.eval as ≤ Nout.eval as := by
      dsimp only [Nout]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
      have := N_Q.eval_nonneg has_pos.le; have := (NqOp 0).eval_nonneg has_pos.le
      have := Nq.eval_nonneg has_pos.le
      have hprod : 0 ≤ Cnear * (N_Q.eval as * (NqOp 0).eval as) := by positivity
      linarith only [this, hprod]
    have hI_far_J' : (∫ t in farSet, ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖) ≤
        Nout.eval as * Real.exp (c * as) / Ps ^ J' := by
      have hP_le : Ps ^ J' ≤ Ps ^ J'' := Real.rpow_le_rpow_of_exponent_le hPs1 (le_max_left _ _)
      calc _ ≤ NqJ.eval as * Real.exp (c * as) / Ps ^ J'' := hI_far_J''
        _ ≤ NqJ.eval as * Real.exp (c * as) / Ps ^ J' :=
            div_le_div_of_nonneg_left (mul_nonneg (NqJ.eval_nonneg has_pos.le) (Real.exp_pos _).le)
              (Real.rpow_pos_of_pos hPs_pos _) hP_le
        _ ≤ Nout.eval as * Real.exp (c * as) / Ps ^ J' :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNqJ_le (Real.exp_pos _).le)
              (Real.rpow_pos_of_pos hPs_pos _).le
    have hI_far_sqrt : (∫ t in farSet, ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖) ≤
        NqJ.eval as * Real.exp (c * as) / √Ps := by
      have hP_le : √Ps ≤ Ps ^ J'' := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hPs1 ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans (le_max_right _ _))
      exact hI_far_J''.trans (div_le_div_of_nonneg_left
        (mul_nonneg (NqJ.eval_nonneg has_pos.le) (Real.exp_pos _).le) hsqPs_pos hP_le)
    -- Near-set bound via `causal_nearby_prepFnNorm_le` + `hOp`!
    have hI_near : (∫ t in nearSet, ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖) ≤
        Cnear * (N_Q.eval as * (NqOp 0).eval as) * Real.exp (c * as) / √Ps := by
      set B_near : ℝ := Cnear * N_Q.eval as * Real.exp (c * as)
      have hB_nn : 0 ≤ B_near := mul_nonneg (mul_nonneg hCnear_pos.le (N_Q.eval_nonneg has_pos.le)) (Real.exp_pos _).le
      have hshift_int : Integrable (fun t : ℝ => Real.exp (σ_op * as * |s - t|) * kX (s - t)) :=
        hkX_int.comp_sub_left s
      have hpt_near : ∀ t ∈ nearSet,
          ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖ ≤
          B_near * (Real.exp (σ_op * as * |s - t|) * kX (s - t)) := by
        intro t ⟨ht_s, hdiff_t⟩
        have ht_1 : t ∈ Icc s₀ s₁ := hsub_s ht_s
        set at' := refA ν (y.β t)
        set Pt := refP ν (y.β t)
        have hFt := hF (y.β t) (hβF_le t ht_1) ν hν
        have hat'100 : 100 ≤ at' := by linarith only [hFt.1]
        have hat'_le : at' ≤ as := ha_le_as t ht_s
        have hlogPt : 2 * |innerC0| + 1 ≤ Real.log Pt := by
          have hβlog_le : βlog ≤ y.β t :=
            (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht_1)))))
          have h1 : βlog ≤ Pt := hβlog_le.trans hFt.2.2.2.2.1
          have h2 := Real.log_le_log (Real.exp_pos _) h1
          rwa [Real.log_exp] at h2
        have hgu_t : Measurable (Hu t) := hHum.comp (measurable_const.prodMk measurable_id)
        have hgv_t : Measurable (Hv t) := hHvm.comp (measurable_const.prodMk measurable_id)
        obtain ⟨hfin_out, hprep_out⟩ := causal_nearby_prepFnNorm_le C m_Q hat'100 hat'_le hdiff_t hlogPt
          hgu_t hgv_t (hHbds t ht_1).2.2 (hHbds t ht_1).1
        -- `toLpOU as` agrees a.e. with `(Hu t, Hv t)` via polynomial envelope
        have hHu_mem : MemLp (fun x => (Hu t x : ℂ)) 2 (ouMeasure as) :=
          memLp_ouMeasure_of_poly_bound (M := N_Q.eval at' * Real.exp (c * at') * Pt ^ M_Q) has_pos m_Q hgu_t fun x hx => by
            linarith only [(hHbds t ht_1).2.2 x hx, abs_nonneg (Hv t x)]
        have hHv_mem : MemLp (fun x => (Hv t x : ℂ)) 2 (ouMeasure as) :=
          memLp_ouMeasure_of_poly_bound (M := N_Q.eval at' * Real.exp (c * at') * Pt ^ M_Q) has_pos m_Q hgv_t fun x hx => by
            linarith only [(hHbds t ht_1).2.2 x hx, abs_nonneg (Hu t x)]
        have hcoe1 : (R10.toLpOU as (fun x => (Hu t x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure as] fun x => (Hu t x : ℂ) := by
          rw [R10.toLpOU_eq_of_memLp hHu_mem]; exact hHu_mem.coeFn_toLp
        have hcoe2 : (R10.toLpOU as (fun x => (Hv t x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure as] fun x => (Hv t x : ℂ) := by
          rw [R10.toLpOU_eq_of_memLp hHv_mem]; exact hHv_mem.coeFn_toLp
        have hop_t := (hk_op (s - t) (R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ)))
          (Hu t) (Hv t) hgu_t hgv_t hfin_out hcoe1 hcoe2).2
        have hNQ_mono : N_Q.eval at' ≤ N_Q.eval as := D.posPoly_eval_mono N_Q (by linarith only [hat'100]) hat'_le
        have hexp_near : Real.exp (c * at') ≤ Real.exp |c| * Real.exp (c * as) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have h1 : c * (at' - as) ≤ |c| :=
            (le_abs_self _).trans ((abs_mul c (at' - as)).le.trans (mul_le_of_le_one_right (abs_nonneg c) hdiff_t))
          linarith only [h1]
        have hprep_B : prepFnNorm as Ps C.H C.Jsp C.Kout (Hu t) (Hv t) ≤ B_near := by
          calc prepFnNorm as Ps C.H C.Jsp C.Kout (Hu t) (Hv t)
              ≤ (2 : ℝ) ^ C.H * prepFnNorm at' Pt C.H C.Jsp C.Kin (Hu t) (Hv t) := hprep_out
            _ ≤ (2 : ℝ) ^ C.H * (N_Q.eval at' * Real.exp (c * at')) :=
                mul_le_mul_of_nonneg_left (hHbds t ht_1).2.1 (by positivity)
            _ ≤ (2 : ℝ) ^ C.H * (N_Q.eval as * (Real.exp |c| * Real.exp (c * as))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hNQ_mono hexp_near (Real.exp_pos _).le (N_Q.eval_nonneg has_pos.le)) (by positivity)
            _ = B_near := by dsimp only [B_near, Cnear]; ring
        rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrat t ht_1).1]
        calc (Js / y.factorJ ν ρ s₀ t) * ‖(Ss.splitKernel (s - t)
                ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖
            ≤ Real.exp (σ_op * as * |s - t|) * (kX (s - t) * prepFnNorm as Ps C.H C.Jsp C.Kout (Hu t) (Hv t)) :=
              mul_le_mul (hrat_op t ht_s) hop_t (norm_nonneg _) (Real.exp_pos _).le
          _ ≤ Real.exp (σ_op * as * |s - t|) * (kX (s - t) * B_near) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprep_B (hk_nn (s - t)).2) (Real.exp_pos _).le
          _ = B_near * (Real.exp (σ_op * as * |s - t|) * kX (s - t)) := by ring
      have h1 : (∫ t in nearSet, ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖) ≤
          ∫ t in nearSet, B_near * (Real.exp (σ_op * as * |s - t|) * kX (s - t)) :=
        setIntegral_mono_on (hX_int.mono_set inter_subset_left) (hshift_int.const_mul B_near).integrableOn hnear_m hpt_near
      have h2 : (∫ t in nearSet, B_near * (Real.exp (σ_op * as * |s - t|) * kX (s - t))) =
          B_near * ∫ t in nearSet, Real.exp (σ_op * as * |s - t|) * kX (s - t) := integral_const_mul _ _
      have h3 : (∫ t in nearSet, Real.exp (σ_op * as * |s - t|) * kX (s - t)) ≤
          ∫ t : ℝ, Real.exp (σ_op * as * |s - t|) * kX (s - t) :=
        setIntegral_le_integral hshift_int (ae_of_all _ fun t => mul_nonneg (Real.exp_pos _).le (hk_nn (s - t)).2)
      have h4 : (∫ t : ℝ, Real.exp (σ_op * as * |s - t|) * kX (s - t)) =
          ∫ τ : ℝ, Real.exp (σ_op * as * |τ|) * kX τ :=
        MeasureTheory.integral_sub_left_eq_self (fun τ => Real.exp (σ_op * as * |τ|) * kX τ) volume s
      calc _ ≤ B_near * ∫ t in nearSet, Real.exp (σ_op * as * |s - t|) * kX (s - t) := h1.trans_eq h2
        _ ≤ B_near * ∫ τ : ℝ, Real.exp (σ_op * as * |τ|) * kX τ :=
            mul_le_mul_of_nonneg_left (h3.trans_eq h4) hB_nn
        _ ≤ B_near * ((NqOp 0).eval as / √Ps) := mul_le_mul_of_nonneg_left hkX_bd hB_nn
        _ = Cnear * (N_Q.eval as * (NqOp 0).eval as) * Real.exp (c * as) / √Ps := by dsimp only [B_near]; ring
    -- Sum `nearSet` + `farSet`
    have hI_tot : (∫ t in Icc s₀ s, ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖) ≤
        Nout.eval as * Real.exp (c * as) / √Ps := by
      rw [← hunion, setIntegral_union hdisj hfar_m (hX_int.mono_set inter_subset_left) (hX_int.mono_set inter_subset_left)]
      have hNout_eq : Nout.eval as = Cnear * (N_Q.eval as * (NqOp 0).eval as) + (Nq.eval as + NqJ.eval as) := by
        dsimp only [Nout]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
      have hNq_nn : 0 ≤ Nq.eval as * Real.exp (c * as) / √Ps :=
        div_nonneg (mul_nonneg (Nq.eval_nonneg has_pos.le) (Real.exp_pos _).le) hsqPs_pos.le
      rw [hNout_eq, add_mul, add_mul, add_div, add_div]
      linarith only [hI_near, hI_far_sqrt, hNq_nn]
    exact ⟨hf_int, hX_int, hI_tot, hI_far_J'⟩
  -- 1. Raw row
  have hraw_res := hrun Gu Gv hGu_m hGv_m fun t ht => by
    have hFt := hF (y.β t) (hβF_le t ht) ν hν
    have hat0 : 0 < refA ν (y.β t) := by linarith only [hFt.1]
    have hPt1 : 1 ≤ refP ν (y.β t) := by linarith only [hFt.2.2.2.1]
    have hN_le : N.eval (refA ν (y.β t)) ≤ N_Q.eval (refA ν (y.β t)) := by
      dsimp only [N_Q]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
      have h1 := Ncr.eval_nonneg hat0.le; have h2 := Nfa.eval_nonneg hat0.le
      have h3 := N34.eval_nonneg hat0.le; have h4 := N.eval_nonneg hat0.le
      have hprod : 0 ≤ 8 * (Ncr.eval (refA ν (y.β t)) * (Nfa.eval (refA ν (y.β t)) + (N34.eval (refA ν (y.β t)) + 1)) * N.eval (refA ν (y.β t))) := by positivity
      linarith only [h4, hprod]
    refine ⟨(hG_bds t ht).1, (hG_bds t ht).2.1.trans (mul_le_mul_of_nonneg_right hN_le (Real.exp_pos _).le), fun x hx => ?_⟩
    refine (hG_bds t ht).2.2 x hx |>.trans ?_
    have hP_le : (refP ν (y.β t)) ^ Mexp ≤ (refP ν (y.β t)) ^ M_Q :=
      Real.rpow_le_rpow_of_exponent_le hPt1 (le_max_left _ _)
    have hx_le : (1 + x) ^ m ≤ (1 + x) ^ m_Q := pow_le_pow_right₀ (by linarith only [hx]) (le_max_left _ _)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hN_le (Real.exp_pos (c * refA ν (y.β t))).le) hP_le
      (Real.rpow_nonneg (by linarith only [hPt1]) _)
      (mul_nonneg (N_Q.eval_nonneg hat0.le) (Real.exp_pos (c * refA ν (y.β t))).le)
    have hNQ_nn := N_Q.eval_nonneg hat0.le
    exact mul_le_mul h1 hx_le (by positivity) (by positivity)
  -- 2. Projected row `Q_t G`
  have hQ_res :
      let QGu := fun t x =>
        if ht : βmin ≤ y.β t then
          Gu t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiU i x
        else 0
      let QGv := fun t x =>
        if ht : βmin ≤ y.β t then
          Gv t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiV i x
        else 0
      let fProj : ℝ → AugSpace as := fun t =>
        let rJ := Js / y.factorJ ν ρ s₀ t
        let src : H2Space as :=
          (R10.toLpOU as (fun x => (QGu t x : ℂ)), R10.toLpOU as (fun x => (QGv t x : ℂ)))
        ((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t) (src, 0)
      IntegrableOn fProj (Icc s₀ s) ∧
      IntegrableOn (fun t => ‖(fProj t).1‖) (Icc s₀ s) ∧
      (∫ t in Icc s₀ s, ‖(fProj t).1‖) ≤ Nout.eval as * Real.exp (c * as) / √Ps ∧
      (∫ t in farSet, ‖(fProj t).1‖) ≤ Nout.eval as * Real.exp (c * as) / Ps ^ J' := by
    let Hu : ℝ → ℝ → ℝ := fun t x =>
      if t ∈ Icc s₀ s₁ then
        if ht : βmin ≤ y.β t then
          Gu t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiU i x
        else 0
      else 0
    let Hv : ℝ → ℝ → ℝ := fun t x =>
      if t ∈ Icc s₀ s₁ then
        if ht : βmin ≤ y.β t then
          Gv t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiV i x
        else 0
      else 0
    have hcont_G : ContinuousOn (fun t => N.eval (refA ν (y.β t)) * Real.exp (c * refA ν (y.β t)) *
        (refP ν (y.β t)) ^ Mexp) (Icc s₀ s₁) :=
      ((N.continuous_eval.comp_continuousOn hca).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hca))).mul
        (hcP.rpow_const fun t ht => Or.inl (by linarith only [(hF (y.β t) (hβF_le t ht) ν hν).2.2.2.1]))
    obtain ⟨MG, hMG⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_G
    have hβ34_le : ∀ t ∈ Icc s₀ s₁, β34 ≤ y.β t := fun t ht =>
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))
    have hphi_m : ∀ i ∈ centralModes,
        Measurable (Function.uncurry fun t x =>
          if t ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiU i x else 0 else 0) ∧
        Measurable (Function.uncurry fun t x =>
          if t ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiV i x else 0 else 0) := by
      intro i hi
      obtain ⟨hφu_m, hφv_m, _, _, _⟩ := h34_meas.2.2.2.2.2.2.2 i hi
      let β_ext : ℝ → ℝ := (Icc s₀ s₁).piecewise y.β (fun _ => β34)
      have hβ_ext_m : Measurable β_ext :=
        (chartPathCtx_continuousOn_β hctx).measurable_piecewise continuousOn_const measurableSet_Icc
      have hcomp_u : Measurable (fun p : ℝ × ℝ =>
          ((Ici β34 ×ˢ univ).indicator (Function.uncurry fun β x =>
            if h : βmin ≤ β then (PF.five β h).phiU i x else 0)) (β_ext p.1, p.2)) :=
        hφu_m.comp ((hβ_ext_m.comp measurable_fst).prodMk measurable_snd)
      have hcomp_v : Measurable (fun p : ℝ × ℝ =>
          ((Ici β34 ×ˢ univ).indicator (Function.uncurry fun β x =>
            if h : βmin ≤ β then (PF.five β h).phiV i x else 0)) (β_ext p.1, p.2)) :=
        hφv_m.comp ((hβ_ext_m.comp measurable_fst).prodMk measurable_snd)
      constructor
      · have heq : (Icc s₀ s₁ ×ˢ univ).indicator (fun p : ℝ × ℝ =>
            ((Ici β34 ×ˢ univ).indicator (Function.uncurry fun β x =>
              if h : βmin ≤ β then (PF.five β h).phiU i x else 0)) (β_ext p.1, p.2)) =
            Function.uncurry fun t x =>
              if t ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiU i x else 0 else 0 := by
          ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ s₁
          · have htx : (t, x) ∈ Icc s₀ s₁ ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ x⟩
            have h34x : (y.β t, x) ∈ Ici β34 ×ˢ (univ : Set ℝ) := ⟨hβ34_le t ht, mem_univ x⟩
            simp only [Set.indicator_of_mem htx, β_ext, Set.piecewise_eq_of_mem _ _ _ ht,
              Set.indicator_of_mem h34x, Function.uncurry, ite_eq_left ht]
          · have htx : (t, x) ∉ Icc s₀ s₁ ×ˢ (univ : Set ℝ) := fun h => ht h.1
            simp only [Set.indicator_of_notMem htx, Function.uncurry, ite_eq_right ht]
        rw [← heq]; exact hcomp_u.indicator (measurableSet_Icc.prod MeasurableSet.univ)
      · have heq : (Icc s₀ s₁ ×ˢ univ).indicator (fun p : ℝ × ℝ =>
            ((Ici β34 ×ˢ univ).indicator (Function.uncurry fun β x =>
              if h : βmin ≤ β then (PF.five β h).phiV i x else 0)) (β_ext p.1, p.2)) =
            Function.uncurry fun t x =>
              if t ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiV i x else 0 else 0 := by
          ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ s₁
          · have htx : (t, x) ∈ Icc s₀ s₁ ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ x⟩
            have h34x : (y.β t, x) ∈ Ici β34 ×ˢ (univ : Set ℝ) := ⟨hβ34_le t ht, mem_univ x⟩
            simp only [Set.indicator_of_mem htx, β_ext, Set.piecewise_eq_of_mem _ _ _ ht,
              Set.indicator_of_mem h34x, Function.uncurry, ite_eq_left ht]
          · have htx : (t, x) ∉ Icc s₀ s₁ ×ˢ (univ : Set ℝ) := fun h => ht h.1
            simp only [Set.indicator_of_notMem htx, Function.uncurry, ite_eq_right ht]
        rw [← heq]; exact hcomp_v.indicator (measurableSet_Icc.prod MeasurableSet.univ)
    have hpsi_m : ∀ i ∈ centralModes,
        Measurable (fun t => if t ∈ Icc s₀ s₁ then
          if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) else 0 else 0) := by
      intro i hi
      have h1 := ((h34_meas.2.2.2.2.2.2.2 i hi).2.2.2.2 s₀ s₁ y.β Gu Gv MG m hctx.s₀_lt_s₁
        (chartPathCtx_continuousOn_β hctx) hβ34_le hGu_m hGv_m fun t ht x hx =>
          (hG_bds t ht).2.2 x hx |>.trans (mul_le_mul_of_nonneg_right
            ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMG t ht)) (by positivity))).1
      have heq : (Icc s₀ s₁).indicator (fun t =>
          if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) else 0) =
          fun t => if t ∈ Icc s₀ s₁ then
            if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) else 0 else 0 := by
        ext t; by_cases ht : t ∈ Icc s₀ s₁ <;> simp [ht, Set.indicator]
      rwa [← heq]
    have hHum : Measurable (Function.uncurry Hu) := by
      have heq : Function.uncurry Hu = fun p : ℝ × ℝ =>
          (Icc s₀ s₁ ×ˢ univ).indicator (Function.uncurry Gu) p -
          ∑ i ∈ centralModes,
            (if p.1 ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).psiFn i (Gu p.1) (Gv p.1) else 0 else 0) *
            (if p.1 ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).phiU i p.2 else 0 else 0) := by
        ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ s₁
        · have hβt := hβ_min t ht
          have htx : (t, x) ∈ Icc s₀ s₁ ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ x⟩
          simp only [Function.uncurry, Hu, ite_eq_left ht, dite_eq_left hβt, Set.indicator_of_mem htx]
        · have htx : (t, x) ∉ Icc s₀ s₁ ×ˢ (univ : Set ℝ) := fun h => ht h.1
          simp only [Function.uncurry, Hu, ite_eq_right ht, Set.indicator_of_notMem htx, zero_mul,
            Finset.sum_const_zero, sub_zero]
      rw [heq]
      exact (hGu_m.indicator (measurableSet_Icc.prod MeasurableSet.univ)).sub
        (Finset.measurable_sum centralModes fun i hi => ((hpsi_m i hi).comp measurable_fst).mul (hphi_m i hi).1)
    have hHvm : Measurable (Function.uncurry Hv) := by
      have heq : Function.uncurry Hv = fun p : ℝ × ℝ =>
          (Icc s₀ s₁ ×ˢ univ).indicator (Function.uncurry Gv) p -
          ∑ i ∈ centralModes,
            (if p.1 ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).psiFn i (Gu p.1) (Gv p.1) else 0 else 0) *
            (if p.1 ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).phiV i p.2 else 0 else 0) := by
        ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ s₁
        · have hβt := hβ_min t ht
          have htx : (t, x) ∈ Icc s₀ s₁ ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ x⟩
          simp only [Function.uncurry, Hv, ite_eq_left ht, dite_eq_left hβt, Set.indicator_of_mem htx]
        · have htx : (t, x) ∉ Icc s₀ s₁ ×ˢ (univ : Set ℝ) := fun h => ht h.1
          simp only [Function.uncurry, Hv, ite_eq_right ht, Set.indicator_of_notMem htx, zero_mul,
            Finset.sum_const_zero, sub_zero]
      rw [heq]
      exact (hGv_m.indicator (measurableSet_Icc.prod MeasurableSet.univ)).sub
        (Finset.measurable_sum centralModes fun i hi => ((hpsi_m i hi).comp measurable_fst).mul (hphi_m i hi).2)
    have hHbds : ∀ t ∈ Icc s₀ s₁,
        let at' := refA ν (y.β t)
        let Pt := refP ν (y.β t)
        IsPrepFinite Pt C.Jsp C.Kin (Hu t) (Hv t) ∧
        prepFnNorm at' Pt C.H C.Jsp C.Kin (Hu t) (Hv t) ≤ N_Q.eval at' * Real.exp (c * at') ∧
        ∀ x ≥ 0, |Hu t x| + |Hv t x| ≤ N_Q.eval at' * Real.exp (c * at') * Pt ^ M_Q * (1 + x) ^ m_Q := by
      intro t ht
      have hβt := hβ_min t ht
      set at' := refA ν (y.β t); set Pt := refP ν (y.β t)
      set Dt := PF.coupled (y.β t) hβt; set St := PF.five (y.β t) hβt
      have hFt := hF (y.β t) (hβF_le t ht) ν hν
      have hat0 : 0 < at' := by linarith only [hFt.1]
      have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
      have hPt1 : 1 ≤ Pt := by linarith only [hPt8]
      have hPt0 : 0 < Pt := by linarith only [hPt8]
      have hsqPt0 : 0 < √Pt := Real.sqrt_pos.mpr hPt0
      have hcut_nn : 0 ≤ cutPoint C.Kin Pt := by
        unfold cutPoint
        have hlogP8 : 8 ≤ Real.log Pt := by
          have h1' : Real.exp 8 ≤ Pt := by
            have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
            have : Real.exp 1 ^ 8 < 3 ^ 8 := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num)
            rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hPt8]
          have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
        have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
        linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] : 0 ≤ C.Kin * Real.log Pt - innerC0) hPt0.le]
      have hGu_mem : MemLp (fun x => (Gu t x : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := N.eval at' * Real.exp (c * at') * Pt ^ Mexp) hat0 m
          (hGu_m.comp (measurable_const.prodMk measurable_id))
          fun x hx => by linarith only [(hG_bds t ht).2.2 x hx, abs_nonneg (Gv t x)]
      have hGv_mem : MemLp (fun x => (Gv t x : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := N.eval at' * Real.exp (c * at') * Pt ^ Mexp) hat0 m
          (hGv_m.comp (measurable_const.prodMk measurable_id))
          fun x hx => by linarith only [(hG_bds t ht).2.2 x hx, abs_nonneg (Gu t x)]
      have hx2_G : x2Norm at' (Gu t) (Gv t) ≤ N.eval at' * Real.exp (c * at') / √Pt := by
        rw [le_div_iff₀' hsqPt0]
        exact (x2Norm_le_of_prepFnNorm hPt0.le hcut_nn).trans (hG_bds t ht).2.1
      have hpsi_bd : ∀ i ∈ centralModes,
          |St.psiFn i (Gu t) (Gv t)| ≤ Ncr.eval at' * N.eval at' * Real.exp (c * at') / √Pt := fun i hi => by
        have hcr_i := (hcr (y.β t) hβt ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))).1 i hi
        calc |St.psiFn i (Gu t) (Gv t)|
            ≤ ‖St.psi i‖ * x2Norm at' (Gu t) (Gv t) := abs_psiFn_le_opNorm_mul_x2Norm St i hGu_mem hGv_mem
          _ ≤ Ncr.eval at' * (N.eval at' * Real.exp (c * at') / √Pt) :=
              mul_le_mul hcr_i.2.2.1 hx2_G (x2Norm_nonneg _ _ _) (Ncr.eval_nonneg hat0.le)
          _ = Ncr.eval at' * N.eval at' * Real.exp (c * at') / √Pt := by ring
      have hfa_t := hfa_bds (y.β t) hβt ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
      have h34_t := h34_m (y.β t) hβt (hβ34_le t ht)
      have hHu_eq : Hu t = fun x => Gu t x -
          (St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x) := by
        funext x; dsimp only [Hu, St]; rw [ite_eq_left ht, dite_eq_left hβt]; simp [centralModes]
      have hHv_eq : Hv t = fun x => Gv t x -
          (St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x) := by
        funext x; dsimp only [Hv, St]; rw [ite_eq_left ht, dite_eq_left hβt]; simp [centralModes]
      have hNQ_eval : N_Q.eval at' = 2 * N.eval at' + 8 * (Ncr.eval at' * (Nfa.eval at' + N34.eval at' + 1) * N.eval at') := by
        dsimp only [N_Q]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]; ring
      have hfin_phi : ∀ i ∈ centralModes,
          IsPrepFinite Pt C.Jsp C.Kin (fun x => St.phiU i x / √Pt) (fun x => St.phiV i x / √Pt) := fun i hi => by
        refine isPrepFinite_of_poly_bound (k := 2) (N34.eval_nonneg hat0.le)
          (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => ?_
        have h1 := (h34_t i hi).1 x hx
        rw [abs_div, abs_div, abs_of_pos hsqPt0, ← add_div]
        exact (div_le_div_of_nonneg_right h1 hsqPt0.le).trans_eq (by field_simp [hsqPt0.ne']; ring)
      have hprep_mode : ∀ i ∈ centralModes,
          prepFnNorm at' Pt C.H C.Jsp C.Kin
            (fun x => St.psiFn i (Gu t) (Gv t) * St.phiU i x)
            (fun x => St.psiFn i (Gu t) (Gv t) * St.phiV i x) ≤
            Ncr.eval at' * Nfa.eval at' * N.eval at' * Real.exp (c * at') := fun i hi => by
        set sc : ℝ := St.psiFn i (Gu t) (Gv t) * √Pt
        have hfnU : (fun x => St.psiFn i (Gu t) (Gv t) * St.phiU i x) = fun x => sc * (St.phiU i x / √Pt) := by
          funext x; dsimp only [sc]; field_simp [hsqPt0.ne']
        have hfnV : (fun x => St.psiFn i (Gu t) (Gv t) * St.phiV i x) = fun x => sc * (St.phiV i x / √Pt) := by
          funext x; dsimp only [sc]; field_simp [hsqPt0.ne']
        rw [hfnU, hfnV]
        have hsmul := prepFnNorm_smul_le (a := at') (H := C.H) (c := sc) hPt0.le hcut_nn (hfin_phi i hi)
        have hsc_le : |sc| ≤ Ncr.eval at' * N.eval at' * Real.exp (c * at') := by
          dsimp only [sc]; rw [abs_mul, abs_of_pos hsqPt0]
          calc |St.psiFn i (Gu t) (Gv t)| * √Pt
              ≤ (Ncr.eval at' * N.eval at' * Real.exp (c * at') / √Pt) * √Pt :=
                mul_le_mul_of_nonneg_right (hpsi_bd i hi) hsqPt0.le
            _ = Ncr.eval at' * N.eval at' * Real.exp (c * at') := div_mul_cancel₀ _ hsqPt0.ne'
        have hNcr_nn := Ncr.eval_nonneg hat0.le; have hN_nn := N.eval_nonneg hat0.le
        calc _ ≤ |sc| * prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => St.phiU i x / √Pt) (fun x => St.phiV i x / √Pt) := hsmul
          _ ≤ (Ncr.eval at' * N.eval at' * Real.exp (c * at')) * Nfa.eval at' :=
              mul_le_mul hsc_le (hfa_t i hi).2.2 (prepFnNorm_nonneg hPt0.le hcut_nn _ _) (by positivity)
          _ = Ncr.eval at' * Nfa.eval at' * N.eval at' * Real.exp (c * at') := by ring
      have hmode_pt : ∀ i ∈ centralModes, ∀ x ≥ 0,
          |St.psiFn i (Gu t) (Gv t) * St.phiU i x| + |St.psiFn i (Gu t) (Gv t) * St.phiV i x| ≤
            Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at') * (1 + x) ^ 2 := fun i hi x hx => by
        rw [abs_mul, abs_mul, ← mul_add]
        have hNcr_nn := Ncr.eval_nonneg hat0.le; have hN_nn := N.eval_nonneg hat0.le
        calc _ ≤ (Ncr.eval at' * N.eval at' * Real.exp (c * at') / √Pt) * (N34.eval at' * √Pt * (1 + x) ^ 2) :=
              mul_le_mul (hpsi_bd i hi) ((h34_t i hi).1 x hx) (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
          _ = Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at') * (1 + x) ^ 2 := by
              field_simp [hsqPt0.ne']
      have hw_mem : ModeIdx.weak ∈ centralModes := by simp [centralModes]
      have ha_mem : ModeIdx.amp ∈ centralModes := by simp [centralModes]
      have hphi_mem : ∀ i ∈ centralModes,
          MemLp (fun x => ((St.psiFn i (Gu t) (Gv t) * St.phiU i x : ℝ) : ℂ)) 2 (ouMeasure at') ∧
          MemLp (fun x => ((St.psiFn i (Gu t) (Gv t) * St.phiV i x : ℝ) : ℂ)) 2 (ouMeasure at') := fun i hi => by
        have hcm : ∀ (u : ℝ → ℝ), Continuous u → (∀ x ≥ 0, |u x| ≤ Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at') * (1 + x) ^ 2) →
            MemLp (fun x => (u x : ℂ)) 2 (ouMeasure at') := fun u hcu hbu =>
          memLp_ouMeasure_of_poly_bound hat0 2 hcu.measurable hbu
        have hcU : Continuous (St.phiU i) := by
          unfold FiveModeData.phiU
          have h1 := (ouRep_spec Dt.ha (R10.pairFormDomain.of_ouDomain (St.phi i).2).1).1
          exact Complex.continuous_re.comp (continuousOn_univ.mp (h1.comp continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _)))
        have hcV : Continuous (St.phiV i) := by
          unfold FiveModeData.phiV
          have h1 := (ouRep_spec Dt.ha (R10.pairFormDomain.of_ouDomain (St.phi i).2).2).1
          exact Complex.continuous_re.comp (continuousOn_univ.mp (h1.comp continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _)))
        exact ⟨hcm _ (continuous_const.mul hcU) fun x hx => by linarith only [hmode_pt i hi x hx, abs_nonneg (St.psiFn i (Gu t) (Gv t) * St.phiV i x)],
          hcm _ (continuous_const.mul hcV) fun x hx => by linarith only [hmode_pt i hi x hx, abs_nonneg (St.psiFn i (Gu t) (Gv t) * St.phiU i x)]⟩
      have hfin_mode : ∀ i ∈ centralModes,
          IsPrepFinite Pt C.Jsp C.Kin
            (fun x => St.psiFn i (Gu t) (Gv t) * St.phiU i x)
            (fun x => St.psiFn i (Gu t) (Gv t) * St.phiV i x) := fun i hi =>
        isPrepFinite_of_poly_bound (k := 2)
          (by have := Ncr.eval_nonneg hat0.le; have := N34.eval_nonneg hat0.le; have := N.eval_nonneg hat0.le; positivity)
          (by norm_num; linarith only [C.hJsp]) hcut_nn (hmode_pt i hi)
      have hfin_sum : IsPrepFinite Pt C.Jsp C.Kin
          (fun x => -(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
            St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x))
          (fun x => -(St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x +
            St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x)) := by
        refine isPrepFinite_of_poly_bound (M := 2 * (Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at')))
          (k := 2)
          (by have := Ncr.eval_nonneg hat0.le; have := N34.eval_nonneg hat0.le; have := N.eval_nonneg hat0.le; positivity)
          (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => ?_
        rw [abs_neg, abs_neg]
        have h1 := add_le_add (abs_add_le (St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x)
            (St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x))
          (abs_add_le (St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x)
            (St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x))
        linarith only [h1, hmode_pt .weak hw_mem x hx, hmode_pt .amp ha_mem x hx]
      have hprep_sum : prepFnNorm at' Pt C.H C.Jsp C.Kin
          (fun x => -(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
            St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x))
          (fun x => -(St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x +
            St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x)) ≤
          4 * Ncr.eval at' * Nfa.eval at' * N.eval at' * Real.exp (c * at') := by
        rw [prepFnNorm_neg_eq]
        have hadd := prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le hcut_nn
          (hphi_mem .weak hw_mem).1 (hphi_mem .weak hw_mem).2
          (hphi_mem .amp ha_mem).1 (hphi_mem .amp ha_mem).2
          (hfin_mode .weak hw_mem) (hfin_mode .amp ha_mem)
        linarith only [hadd, hprep_mode .weak hw_mem, hprep_mode .amp ha_mem]
      have hfin_Hu : IsPrepFinite Pt C.Jsp C.Kin (Hu t) (Hv t) := by
        rw [hHu_eq, hHv_eq]
        simpa only [sub_eq_add_neg] using isPrepFinite_add hcut_nn (hG_bds t ht).1 hfin_sum
      refine ⟨hfin_Hu, ?_, ?_⟩
      · rw [hHu_eq, hHv_eq]
        have hsubU : (fun x => Gu t x - (St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)) =
            fun x => Gu t x + (-(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)) := by
          funext x; ring
        have hsubV : (fun x => Gv t x - (St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x)) =
            fun x => Gv t x + (-(St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x)) := by
          funext x; ring
        rw [hsubU, hsubV]
        have hsumU_m : MemLp (fun x => ((-(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x) : ℝ) : ℂ)) 2 (ouMeasure at') := by
          have heq : (fun x => ((-(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x) : ℝ) : ℂ)) =
              fun x => -((St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x : ℝ) : ℂ) - ((St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x : ℝ) : ℂ) := by
            funext x; push_cast; ring
          rw [heq]; exact (hphi_mem .weak hw_mem).1.neg.sub (hphi_mem .amp ha_mem).1
        have hsumV_m : MemLp (fun x => ((-(St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x) : ℝ) : ℂ)) 2 (ouMeasure at') := by
          have heq : (fun x => ((-(St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x) : ℝ) : ℂ)) =
              fun x => -((St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x : ℝ) : ℂ) - ((St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x : ℝ) : ℂ) := by
            funext x; push_cast; ring
          rw [heq]; exact (hphi_mem .weak hw_mem).2.neg.sub (hphi_mem .amp ha_mem).2
        have hadd := prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le hcut_nn
          hGu_mem hGv_mem hsumU_m hsumV_m (hG_bds t ht).1 hfin_sum
        have hnn : 0 ≤ 8 * (Ncr.eval at' * (N34.eval at' + 1) * N.eval at') * Real.exp (c * at') := by
          have := Ncr.eval_nonneg hat0.le; have := N34.eval_nonneg hat0.le; have := N.eval_nonneg hat0.le; positivity
        rw [hNQ_eval]
        linarith only [hadd, (hG_bds t ht).2.1, hprep_sum, hnn]
      · intro x hx
        rw [hHu_eq, hHv_eq]
        have htriU := abs_sub (Gu t x) (St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)
        have htriV := abs_sub (Gv t x) (St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x)
        have hsumU := abs_add_le (St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x) (St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)
        have hsumV := abs_add_le (St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x) (St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x)
        have hP_M : Pt ^ Mexp ≤ Pt ^ M_Q := Real.rpow_le_rpow_of_exponent_le hPt1 (le_max_left _ _)
        have hP_1 : (1 : ℝ) ≤ Pt ^ M_Q := Real.one_le_rpow hPt1 hMQ_nn
        have hx_m : (1 + x) ^ m ≤ (1 + x) ^ m_Q := pow_le_pow_right₀ (by linarith only [hx]) (le_max_left _ _)
        have hx_2 : (1 + x) ^ 2 ≤ (1 + x) ^ m_Q := pow_le_pow_right₀ (by linarith only [hx]) (le_max_right _ _)
        have hG_m := (hG_bds t ht).2.2 x hx
        have h1 : N.eval at' * Real.exp (c * at') * Pt ^ Mexp * (1 + x) ^ m ≤
            N.eval at' * Real.exp (c * at') * Pt ^ M_Q * (1 + x) ^ m_Q := by
          have hN_nn := N.eval_nonneg hat0.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hP_M (by positivity)) hx_m (by positivity) (by positivity)
        have h2 : 2 * (Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at') * (1 + x) ^ 2) ≤
            2 * (Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at') * Pt ^ M_Q * (1 + x) ^ m_Q) := by
          have := Ncr.eval_nonneg hat0.le; have := N34.eval_nonneg hat0.le; have := N.eval_nonneg hat0.le
          have hA : Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at') * (1 + x) ^ 2 ≤
              Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at') * Pt ^ M_Q * (1 + x) ^ m_Q := by
            have hstep1 : (1 + x) ^ 2 ≤ Pt ^ M_Q * (1 + x) ^ m_Q :=
              hx_2.trans (le_mul_of_one_le_left (by positivity) hP_1)
            calc _ ≤ (Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at')) * (Pt ^ M_Q * (1 + x) ^ m_Q) :=
                  mul_le_mul_of_nonneg_left hstep1 (by positivity)
              _ = _ := by ring
          linarith only [hA]
        have hcoeff : N.eval at' + 2 * (Ncr.eval at' * N34.eval at' * N.eval at') ≤ N_Q.eval at' := by
          rw [hNQ_eval]
          have h1 := Ncr.eval_nonneg hat0.le; have h2 := Nfa.eval_nonneg hat0.le
          have h3 := N34.eval_nonneg hat0.le; have h4 := N.eval_nonneg hat0.le
          have hA : 0 ≤ Ncr.eval at' * Nfa.eval at' * N.eval at' := by positivity
          have hB : 0 ≤ Ncr.eval at' * N34.eval at' * N.eval at' := by positivity
          have hC : 0 ≤ Ncr.eval at' * N.eval at' := by positivity
          linarith only [h4, hA, hB, hC]
        have hfinal := mul_le_mul_of_nonneg_right hcoeff
          (show 0 ≤ Real.exp (c * at') * Pt ^ M_Q * (1 + x) ^ m_Q by positivity)
        have htot : |Gu t x - (St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)| +
            |Gv t x - (St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x)| ≤
            (N.eval at' + 2 * (Ncr.eval at' * N34.eval at' * N.eval at')) * (Real.exp (c * at') * Pt ^ M_Q * (1 + x) ^ m_Q) := by
          linarith only [htriU, htriV, hsumU, hsumV, hG_m, h1, h2, hmode_pt .weak hw_mem x hx, hmode_pt .amp ha_mem x hx]
        exact htot.trans (by linarith only [hfinal])
    obtain ⟨h1, h2, h3, h4⟩ := hrun Hu Hv hHum hHvm hHbds
    have hcongr : ∀ t ∈ Icc s₀ s,
        let rJ := Js / y.factorJ ν ρ s₀ t
        ((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0) =
        ((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => ((if ht : βmin ≤ y.β t then
              Gu t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiU i x else 0 : ℝ) : ℂ)),
            R10.toLpOU as (fun x => ((if ht : βmin ≤ y.β t then
              Gv t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiV i x else 0 : ℝ) : ℂ))), 0) := by
      intro t ht
      have hU : Hu t = fun x => if ht' : βmin ≤ y.β t then
          Gu t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht').psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht').phiU i x else 0 := by
        funext x; dsimp only [Hu]; rw [ite_eq_left (hsub_s ht)]
      have hV : Hv t = fun x => if ht' : βmin ≤ y.β t then
          Gv t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht').psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht').phiV i x else 0 := by
        funext x; dsimp only [Hv]; rw [ite_eq_left (hsub_s ht)]
      rw [hU, hV]
    have hcongr_norm : ∀ t ∈ Icc s₀ s,
        let rJ := Js / y.factorJ ν ρ s₀ t
        ‖(((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖ =
        ‖(((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => ((if ht : βmin ≤ y.β t then
              Gu t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiU i x else 0 : ℝ) : ℂ)),
            R10.toLpOU as (fun x => ((if ht : βmin ≤ y.β t then
              Gv t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiV i x else 0 : ℝ) : ℂ))), 0)).1‖ :=
      fun t ht => congrArg (fun z : AugSpace as => ‖z.1‖) (hcongr t ht)
    refine ⟨h1.congr_fun hcongr measurableSet_Icc,
      h2.congr_fun hcongr_norm measurableSet_Icc, ?_, ?_⟩
    · rw [← setIntegral_congr_fun measurableSet_Icc hcongr_norm]; exact h3
    · rw [← setIntegral_congr_fun hfar_m (fun t ht => hcongr_norm t ht.1)]; exact h4
  exact ⟨hraw_res, hQ_res⟩

end PreparedRowSharpX


end ThermoBlowup.Dyn.Final.A
