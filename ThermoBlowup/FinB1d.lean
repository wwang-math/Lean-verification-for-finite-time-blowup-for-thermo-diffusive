/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track B (Part 1d): `uc8:amp` (`uc8_amp_final`, Theorem A target)

Adapts `DynVIIB2.uc8_amp_of` to Track M's `FinM4.centralgraphv4_rows_final` and instantiates
`uc8_amp_statement' Φ.PF ρ C χ` unconditionally for every `Φ : FinalData ν wPin`.
-/
import ThermoBlowup.FinB1c

open Real Set Filter Topology MeasureTheory Complex Metric
open ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIB ThermoBlowup.Dyn.Final
open ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.Final.B

section AmpModeFinal

set_option maxHeartbeats 1000000 in
private lemma uc8_amp_boundary_deriv {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ}
    {y : ChartTraj} {s₀ s₁ δ βrow : ℝ}
    (hν12 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hρ : 2 ≤ ρ) (hχ : IsPhysCutoff C.R χ)
    (hδ0 : 0 < δ) (hCtx' : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ (s₀ + δ))
    (hβs : βmin ≤ y.β s₀)
    (hβ_min_all : ∀ t ∈ Icc s₀ (s₀ + δ), βmin ≤ y.β t)
    (hβ_row_all : ∀ t ∈ Icc s₀ (s₀ + δ), βrow ≤ y.β t)
    (hβ_2_all : ∀ t ∈ Icc s₀ (s₀ + δ), 2 ≤ y.β t)
    (hsrc_eq0 : ∀ x,
      y.sourceGU_u' ν ρ χ F T (Icc s₀ (s₀ + δ)) s₀ x = y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) s₀ x ∧
      y.sourceGU_v' ν ρ χ F T (Icc s₀ (s₀ + δ)) s₀ x = y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) s₀ x)
    (hqa_cont_in : ContinuousOn (fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .amp else 0) (Icc s₀ (s₀ + δ)))
    (hqw_cont_in : ContinuousOn (fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .weak else 0) (Icc s₀ (s₀ + δ)))
    (hsrc_cont_in :
      (∀ t ∈ Icc s₀ (s₀ + δ),
        Measurable (y.sourceGU_u' ν ρ χ F T (Icc s₀ (s₀ + δ)) t) ∧
        Measurable (y.sourceGU_v' ν ρ χ F T (Icc s₀ (s₀ + δ)) t)) ∧
      (∀ x ≥ 0,
        ContinuousOn (fun t => y.sourceGU_u' ν ρ χ F T (Icc s₀ (s₀ + δ)) t x) (Icc s₀ (s₀ + δ)) ∧
        ContinuousOn (fun t => y.sourceGU_v' ν ρ χ F T (Icc s₀ (s₀ + δ)) t x) (Icc s₀ (s₀ + δ))) ∧
      (∃ M : ℝ, ∀ t ∈ Icc s₀ (s₀ + δ), ∀ x ≥ 0,
        |y.sourceGU_u' ν ρ χ F T (Icc s₀ (s₀ + δ)) t x| + |y.sourceGU_v' ν ρ χ F T (Icc s₀ (s₀ + δ)) t x| ≤ M * (1 + x) ^ 4))
    (hcont_rows_s :
      (∀ i ∈ centralModes,
        ContinuousOn (fun t => if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).eig i else 0) (Icc s₀ (s₀ + δ)) ∧
        ∀ i' ∈ centralModes,
          ContinuousOn (fun t => if ht : βmin ≤ y.β t then
            psiDotFn PF (y.β t) i ((PF.five (y.β t) ht).phiU i') ((PF.five (y.β t) ht).phiV i') else 0) (Icc s₀ (s₀ + δ))) ∧
      True ∧ True ∧
      (∀ (u v : ℝ → ℝ → ℝ),
        (∀ t ∈ Icc s₀ (s₀ + δ), Measurable (u t) ∧ Measurable (v t)) →
        (∀ x ≥ 0, Tendsto (fun t => u t x) (𝓝[>] s₀) (𝓝 (u s₀ x)) ∧ Tendsto (fun t => v t x) (𝓝[>] s₀) (𝓝 (v s₀ x))) →
        (∃ δ' M : ℝ, ∃ k : ℕ, 0 < δ' ∧ δ' ≤ (s₀ + δ) - s₀ ∧
          ∀ t ∈ Icc s₀ (s₀ + δ'), ∀ x ≥ 0, |u t x| + |v t x| ≤ M * (1 + x) ^ k) →
        ∀ hβ0 : βmin ≤ y.β s₀, ∀ i ∈ centralModes,
          Tendsto (fun t => if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).psiFn i (u t) (v t) else 0)
            (𝓝[>] s₀) (𝓝 ((PF.five (y.β s₀) hβ0).psiFn i (u s₀) (v s₀))) ∧
          Tendsto (fun t => psiDotFn PF (y.β t) i (u t) (v t))
            (𝓝[>] s₀) (𝓝 (psiDotFn PF (y.β s₀) i (u s₀) (v s₀)))))
    (hprof_reg_in : ∀ β₁ β₂ : ℝ, βrow ≤ β₁ → β₁ ≤ β₂ →
      (∀ x ≥ 0,
        ContinuousOn (fun β => profF ν β x) (Icc β₁ β₂) ∧
        ContinuousOn (fun β => profW ν β x) (Icc β₁ β₂) ∧
        ContinuousOn (fun β => refFaU ν β x) (Icc β₁ β₂) ∧
        ContinuousOn (fun β => refFaV ν β x) (Icc β₁ β₂) ∧
        ContinuousOn (fun β => refSdotU ν β x) (Icc β₁ β₂) ∧
        ContinuousOn (fun β => refSdotV ν β x) (Icc β₁ β₂) ∧
        ContinuousOn (fun β => refFaDotU ν β x) (Icc β₁ β₂) ∧
        ContinuousOn (fun β => refFaDotV ν β x) (Icc β₁ β₂) ∧
        ∀ i ∈ centralModes,
          ContinuousOn (fun β => if hβ : βmin ≤ β then (PF.five β hβ).phiU i x else 0) (Icc β₁ β₂) ∧
          ContinuousOn (fun β => if hβ : βmin ≤ β then (PF.five β hβ).phiV i x else 0) (Icc β₁ β₂)) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ β ∈ Icc β₁ β₂, ∀ x ≥ 0,
        (|profF ν β x| + |profW ν β x| + |profF' ν β x| + |profW' ν β x| +
          |refFaU ν β x| + |refFaV ν β x| + |refSdotU ν β x| + |refSdotV ν β x| +
          |refFaDotU ν β x| + |refFaDotV ν β x| ≤ M * (1 + x) ^ 4) ∧
        (∀ hβ : βmin ≤ β, ∀ i ∈ centralModes,
          |(PF.five β hβ).phiU i x| + |(PF.five β hβ).phiV i x| ≤ M * (1 + x) ^ 4))
    (hst_t : ∀ t ∈ Icc s₀ (s₀ + δ),
      SteadyProfile (refA ν (y.β t)) (refMu ν (y.β t)) ν
        (asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
        (asmF' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
        (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
        (asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν)))
    (ha_cont_t : ContinuousOn (fun t => (y.state t).a ν) (Icc s₀ (s₀ + δ)))
    (hμ_cont_t : ContinuousOn (fun t => (y.state t).mu ν) (Icc s₀ (s₀ + δ)))
    (h_ode_amp : ∀ t ∈ Ioo s₀ (s₀ + δ), ∀ htβ : βmin ≤ y.β t,
      let qi : ℝ → ℝ := fun u => if hu : βmin ≤ y.β u then (y.state u).modeQ PF ρ χ F T hu .amp else 0
      HasDerivAt qi
        (((PF.five (y.β t) htβ).eig .amp + (y.state t).eps ν ρ) * qi t +
          uc8ForcingCentral PF ρ χ F T y (Icc s₀ (s₀ + δ)) t htβ .amp) t) :
    let qa : ℝ → ℝ := fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .amp else 0
    HasDerivWithinAt qa
      (((PF.five (y.β s₀) hβs).eig .amp + (y.state s₀).eps ν ρ) * qa s₀ +
        uc8ForcingCentral PF ρ χ F T y (Icc s₀ s₁) s₀ hβs .amp) (Ici s₀) s₀ := by
  intro qa
  let qw : ℝ → ℝ := fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .weak else 0
  have hν0 : 0 < ν := by linarith
  obtain ⟨hcont_eig, _, _, hright_lim⟩ :=
    hcont_rows_s
  have hqa_cont : ContinuousOn qa (Icc s₀ (s₀ + δ)) := hqa_cont_in
  have hqw_cont : ContinuousOn qw (Icc s₀ (s₀ + δ)) := hqw_cont_in
  obtain ⟨hsrc_meas, hsrc_cont, Msrc, hMsrc⟩ := hsrc_cont_in
  have hnhds_sub : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc s₀ (s₀ + δ)) →
      Tendsto g (𝓝[>] s₀) (𝓝 (g s₀)) := fun {g} hg => by
    have hmem : Icc s₀ (s₀ + δ) ∈ 𝓝[>] s₀ := by
      rw [mem_nhdsWithin]
      exact ⟨Iio (s₀ + δ), isOpen_Iio, show s₀ < s₀ + δ by linarith [hδ0], fun t ht => ⟨ht.2.le, ht.1.le⟩⟩
    exact (hg s₀ ⟨le_rfl, by linarith⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)
  -- Right-limit of `ψ_amp(sourceGU_u' t, sourceGU_v' t)` at `s₀`
  have hpsi_src_lim : Tendsto
      (fun t => if ht : βmin ≤ y.β t then
        (PF.five (y.β t) ht).psiFn .amp (y.sourceGU_u' ν ρ χ F T (Icc s₀ (s₀ + δ)) t)
          (y.sourceGU_v' ν ρ χ F T (Icc s₀ (s₀ + δ)) t) else 0)
      (𝓝[>] s₀)
      (𝓝 ((PF.five (y.β s₀) hβs).psiFn .amp (y.sourceGU_u' ν ρ χ F T (Icc s₀ (s₀ + δ)) s₀)
        (y.sourceGU_v' ν ρ χ F T (Icc s₀ (s₀ + δ)) s₀))) :=
    (hright_lim (y.sourceGU_u' ν ρ χ F T (Icc s₀ (s₀ + δ)))
      (y.sourceGU_v' ν ρ χ F T (Icc s₀ (s₀ + δ))) hsrc_meas
      (fun x hx => ⟨hnhds_sub (hsrc_cont x hx).1, hnhds_sub (hsrc_cont x hx).2⟩)
      ⟨δ, Msrc, 4, hδ0, by linarith, hMsrc⟩ hβs .amp (by simp [centralModes])).1
  -- Right-limit of `ψ̇_amp(Ru t, Rv t)` at `s₀`
  let Ru_fn : ℝ → ℝ → ℝ := fun t x => if ht : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T ht x else 0
  let Rv_fn : ℝ → ℝ → ℝ := fun t x => if ht : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T ht x else 0
  -- Use `hright_lim` on `Ru_fn, Rv_fn` and continuity of `eig, e, ε, qa, qw, psiDotFn(phi)` to finish `hqa_deriv`!
  have hne : (Icc s₀ (s₀ + δ)).Nonempty := nonempty_Icc.mpr (by linarith)
  obtain ⟨t_βmin, ht_βmin, hβmin_is⟩ := isCompact_Icc.exists_isMinOn hne hCtx'.cont_β
  obtain ⟨t_βmax, ht_βmax, hβmax_is⟩ := isCompact_Icc.exists_isMaxOn hne hCtx'.cont_β
  obtain ⟨t_Kmin, ht_Kmin, hKmin_is⟩ := isCompact_Icc.exists_isMinOn hne hCtx'.cont_K
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn hCtx'.cont_h
  obtain ⟨Mqa, hMqa⟩ := isCompact_Icc.exists_bound_of_continuousOn hqa_cont
  obtain ⟨Mqw, hMqw⟩ := isCompact_Icc.exists_bound_of_continuousOn hqw_cont
  set β₁ := y.β t_βmin
  set β₂ := y.β t_βmax
  have hβ_sub : ∀ t ∈ Icc s₀ (s₀ + δ), y.β t ∈ Icc β₁ β₂ := fun t ht => ⟨hβmin_is ht, hβmax_is ht⟩
  obtain ⟨hprof_cont, Mprof, hMprof0, hMprof⟩ := hprof_reg_in β₁ β₂ (hβ_row_all t_βmin ht_βmin) (hβmax_is ht_βmin)
  set τ' : ℝ := y.τ (s₀ + δ)
  have hτ'_pos : 0 < τ' := lt_of_le_of_lt (hCtx'.τ_mem s₀ ⟨le_rfl, by linarith⟩).1
    (hCtx'.strictMonoOn_τ ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith))
  have hτ'_lt : τ' < τmax := (hCtx'.τ_mem (s₀ + δ) ⟨by linarith, le_rfl⟩).2
  obtain ⟨Mb, hMb⟩ := hCtx'.sol.bounded τ' ⟨hτ'_pos.le, hτ'_lt⟩
  have hMb0 : 0 ≤ Mb := le_trans (abs_nonneg _) (hMb τ' ⟨hτ'_pos.le, le_rfl⟩ 0).1
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hKmin0 : 0 < y.K t_Kmin := hCtx'.K_pos t_Kmin ht_Kmin
  have hβ₂0 : 0 < β₂ := lt_trans zero_lt_one (hCtx'.β_gt_one t_βmax ht_βmax)
  have hR_meas : ∀ t ∈ Icc s₀ (s₀ + δ), Measurable (Ru_fn t) ∧ Measurable (Rv_fn t) := by
    intro t ht
    have htβ := hβ_min_all t ht
    have hSP := hst_t t ht
    have hF_m : Measurable (F (y.τ t)) :=
      (hCtx'.sol.cont_F.comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => ⟨hCtx'.τ_mem t ht, mem_univ _⟩)).measurable
    have hT_m : Measurable (T (y.τ t)) :=
      (hCtx'.sol.cont_T.comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => ⟨hCtx'.τ_mem t ht, mem_univ _⟩)).measurable
    have hf_m : Measurable (profF ν (y.β t)) :=
      (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).1.continuousAt).measurable
    have hw_m : Measurable (profW ν (y.β t)) :=
      (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.1.continuousAt).measurable
    have hFaU_m : Measurable (refFaU ν (y.β t)) :=
      (measurable_id.mul (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.1.continuousAt).measurable).neg
    have hFaV_m : Measurable (refFaV ν (y.β t)) :=
      ((measurable_id.mul (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.2.1.continuousAt).measurable).neg).sub_const 2
    have hχ_m : Measurable (fun x => χ ((y.state t).lam ρ * x)) :=
      (hχ.1.continuous.comp (continuous_const.mul continuous_id)).measurable
    have hphi_m : ∀ i : ModeIdx, Measurable ((PF.five (y.β t) htβ).phiU i) ∧ Measurable ((PF.five (y.β t) htβ).phiV i) := fun i => by
      have hdom := ((PF.five (y.β t) htβ).phi i).2
      constructor
      · unfold FiveModeData.phiU
        exact (Complex.continuous_re.comp ((continuousOn_ouRep _ (mem_formDomain_of_ouDomain _ ⟨_, hdom.1⟩)).comp_continuous
          continuous_abs fun x => abs_nonneg x)).measurable
      · unfold FiveModeData.phiV
        exact (Complex.continuous_re.comp ((continuousOn_ouRep _ (mem_formDomain_of_ouDomain _ ⟨_, hdom.2⟩)).comp_continuous
          continuous_abs fun x => abs_nonneg x)).measurable
    constructor
    · have heq : Ru_fn t = (y.state t).remRu PF ρ χ F T htβ := funext fun x => by simp [Ru_fn, htβ]
      rw [heq]; unfold ChartState.remRu ChartState.augUu ChartState.cutVu ChartState.rawZu
      exact (((hχ_m.mul (((hF_m.comp (measurable_const.mul measurable_id)).const_mul _).sub hf_m)).add
        (hFaU_m.const_mul _)).sub ((hphi_m .weak).1.const_mul _)).sub ((hphi_m .amp).1.const_mul _)
    · have heq : Rv_fn t = (y.state t).remRv PF ρ χ F T htβ := funext fun x => by simp [Rv_fn, htβ]
      rw [heq]; unfold ChartState.remRv ChartState.augUv ChartState.cutVv ChartState.rawZv
      exact (((hχ_m.mul (((((hT_m.comp (measurable_const.mul measurable_id)).sub_const _).const_mul _).sub hw_m).add_const _)).add
        (hFaV_m.const_mul _)).sub ((hphi_m .weak).2.const_mul _)).sub ((hphi_m .amp).2.const_mul _)
  have hR_cont : ∀ x ≥ 0, ContinuousOn (fun t => Ru_fn t x) (Icc s₀ (s₀ + δ)) ∧
      ContinuousOn (fun t => Rv_fn t x) (Icc s₀ (s₀ + δ)) := by
    intro x hx
    have hc_q : ContinuousOn (fun t => (y.state t).q) (Icc s₀ (s₀ + δ)) :=
      hCtx'.cont_β.div hCtx'.cont_K fun t ht => (hCtx'.K_pos t ht).ne'
    have hc_b : ContinuousOn (fun t => (y.state t).b) (Icc s₀ (s₀ + δ)) :=
      ((Real.continuous_exp.comp_continuousOn (hCtx'.cont_h.const_mul 2)).sub continuousOn_const).div_const 2
    have hc_Wh : ContinuousOn (fun t => (y.state t).Wh) (Icc s₀ (s₀ + δ)) := by
      unfold ChartState.Wh calW
      have hlogβ := hCtx'.cont_β.log fun t ht => (lt_trans zero_lt_one (hCtx'.β_gt_one t ht)).ne'
      exact ((hlogβ.const_mul 2).add ((hlogβ.log fun t ht => (Real.log_pos (hCtx'.β_gt_one t ht)).ne').const_mul 2)).add
        (hCtx'.cont_h.const_mul 2)
    have hc_B : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ (s₀ + δ)) := by
      unfold ChartState.B chartB
      exact (hCtx'.cont_β.div (hCtx'.cont_K.const_mul (ρ : ℝ)) fun t ht => (mul_pos hρ0 (hCtx'.K_pos t ht)).ne').rpow_const
        fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hCtx'.β_gt_one t ht)) (mul_pos hρ0 (hCtx'.K_pos t ht))).ne'
    have hc_lam : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ (s₀ + δ)) := by
      unfold ChartState.lam calW
      have hlogβ := hCtx'.cont_β.log fun t ht => (lt_trans zero_lt_one (hCtx'.β_gt_one t ht)).ne'
      have hloglog := hlogβ.log fun t ht => (Real.log_pos (hCtx'.β_gt_one t ht)).ne'
      exact Real.continuous_exp.comp_continuousOn
        ((((((hlogβ.const_mul 2).add (hloglog.const_mul 2)).sub hc_B).div_const 2).add hCtx'.cont_h))
    have hc_Θ : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc s₀ (s₀ + δ)) := by
      unfold ChartState.Theta
      exact (hCtx'.cont_β.div (hCtx'.cont_K.const_mul (ρ : ℝ)) fun t ht => (mul_pos hρ0 (hCtx'.K_pos t ht)).ne').rpow_const
        fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hCtx'.β_gt_one t ht)) (mul_pos hρ0 (hCtx'.K_pos t ht))).ne'
    have hc_χ := hχ.1.continuous.comp_continuousOn (hc_lam.mul (continuousOn_const (c := x)))
    have hc_F := hCtx'.sol.cont_F.comp (hCtx'.cont_τ.prodMk (hc_lam.mul (continuousOn_const (c := x))))
      fun t ht => ⟨hCtx'.τ_mem t ht, mem_univ _⟩
    have hc_T := hCtx'.sol.cont_T.comp (hCtx'.cont_τ.prodMk (hc_lam.mul (continuousOn_const (c := x))))
      fun t ht => ⟨hCtx'.τ_mem t ht, mem_univ _⟩
    have hp := hprof_cont x hx
    have hc_phiU : ∀ i ∈ centralModes, ContinuousOn (fun t => if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiU i x else 0) (Icc s₀ (s₀ + δ)) :=
      fun i hi => (hp.2.2.2.2.2.2.2.2 i hi).1.comp hCtx'.cont_β hβ_sub
    have hc_phiV : ∀ i ∈ centralModes, ContinuousOn (fun t => if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiV i x else 0) (Icc s₀ (s₀ + δ)) :=
      fun i hi => (hp.2.2.2.2.2.2.2.2 i hi).2.comp hCtx'.cont_β hβ_sub
    constructor
    · refine ((((hc_χ.mul (((hc_q.mul (continuousOn_const (c := ν))).mul hc_F).sub (hp.1.comp hCtx'.cont_β hβ_sub))).add
        (hc_b.mul (hp.2.2.1.comp hCtx'.cont_β hβ_sub))).sub
        (hqw_cont.mul (hc_phiU .weak (by simp [centralModes])))).sub
        (hqa_cont.mul (hc_phiU .amp (by simp [centralModes])))).congr fun t ht => ?_
      have htβ := hβ_min_all t ht
      simp only [Ru_fn, qw, qa, htβ, ↓reduceDIte, ChartState.remRu, ChartState.augUu, ChartState.cutVu, ChartState.rawZu,
        Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply, Function.uncurry_apply_pair]
      rfl
    · refine ((((hc_χ.mul (((hc_q.mul (hc_T.sub hc_Θ)).sub (hp.2.1.comp hCtx'.cont_β hβ_sub)).add hc_Wh)).add
        (hc_b.mul (hp.2.2.2.1.comp hCtx'.cont_β hβ_sub))).sub
        (hqw_cont.mul (hc_phiV .weak (by simp [centralModes])))).sub
        (hqa_cont.mul (hc_phiV .amp (by simp [centralModes])))).congr fun t ht => ?_
      have htβ := hβ_min_all t ht
      simp only [Rv_fn, qw, qa, htβ, ↓reduceDIte, ChartState.remRv, ChartState.augUv, ChartState.cutVv, ChartState.rawZv,
        Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply, Function.uncurry_apply_pair]
      rfl
  have hR_env : ∃ M : ℝ, ∀ t ∈ Icc s₀ (s₀ + δ), ∀ x ≥ 0, |Ru_fn t x| + |Rv_fn t x| ≤ M * (1 + x) ^ 4 := by
    have hMh0 : 0 ≤ Mh := le_trans (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hMh s₀ ⟨le_rfl, by linarith⟩)
    have hMqa0 : 0 ≤ Mqa := le_trans (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hMqa s₀ ⟨le_rfl, by linarith⟩)
    have hMqw0 : 0 ≤ Mqw := le_trans (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hMqw s₀ ⟨le_rfl, by linarith⟩)
    set Mq : ℝ := β₂ / y.K t_Kmin
    set Mb_sc : ℝ := (Real.exp (2 * Mh) + 1) / 2
    set MΘ : ℝ := (β₂ / ((ρ : ℝ) * y.K t_Kmin)) ^ (1 / ((ρ : ℝ) - 1)) + 1
    set MWh : ℝ := 2 * Real.log (β₂ + 2) + 2 * Real.log (Real.log (β₂ + 2) + 2) + 2 * Mh + 10
    have hMq0 : 0 ≤ Mq := by positivity
    have hMb_sc0 : 0 ≤ Mb_sc := by positivity
    have hMΘ0 : 0 ≤ MΘ := by positivity
    have hMWh0 : 0 ≤ MWh := by
      have l1 : 0 ≤ Real.log (β₂ + 2) := Real.log_nonneg (by linarith)
      have l2 : 0 ≤ Real.log (Real.log (β₂ + 2) + 2) := Real.log_nonneg (by linarith)
      linarith
    refine ⟨Mq * ν * Mb + Mq * (Mb + MΘ) + MWh + (2 * (1 + Mb_sc) + Mqw + Mqa) * Mprof, fun t ht x hx => ?_⟩
    have htβ := hβ_min_all t ht
    have h1x : 1 ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith)
    have hχ1 : |χ ((y.state t).lam ρ * x)| ≤ 1 := by
      rw [abs_of_nonneg (hχ.2.2.1 _).1]; exact (hχ.2.2.1 _).2
    have hqt : 0 < (y.state t).q ∧ (y.state t).q ≤ Mq :=
      ⟨hCtx'.q_pos ht, div_le_div₀ hβ₂0.le (hβmax_is ht) hKmin0 (hKmin_is ht)⟩
    have hht : |y.h t| ≤ Mh := by simpa [Real.norm_eq_abs] using hMh t ht
    have hbt : |(y.state t).b| ≤ Mb_sc := by
      unfold ChartState.b
      have hA := Real.exp_le_exp.mpr (show 2 * y.h t ≤ 2 * Mh by linarith [(abs_le.mp hht).2])
      rw [abs_div, abs_two]
      change |Real.exp (2 * y.h t) - 1| / 2 ≤ (Real.exp (2 * Mh) + 1) / 2
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos _), abs_one]; linarith)) two_pos.le
    have hΘt : 0 < (y.state t).Theta ρ ∧ (y.state t).Theta ρ ≤ MΘ := by
      refine ⟨hCtx'.Theta_pos hρ ht, ?_⟩
      unfold ChartState.Theta
      have h1 := div_le_div₀ hβ₂0.le (hβmax_is ht) (mul_pos hρ0 hKmin0) (mul_le_mul_of_nonneg_left (hKmin_is ht) hρ0.le)
      have hρ1 : (0 : ℝ) < (ρ : ℝ) - 1 := by linarith
      have h2 := Real.rpow_le_rpow (div_nonneg (by linarith [hCtx'.β_gt_one t ht]) (mul_pos hρ0 (hCtx'.K_pos t ht)).le)
        h1 (show (0 : ℝ) ≤ 1 / ((ρ : ℝ) - 1) by positivity)
      change (y.β t / ((ρ : ℝ) * y.K t)) ^ (1 / ((ρ : ℝ) - 1)) ≤ _; linarith
    have hWht : |(y.state t).Wh| ≤ MWh := by
      unfold ChartState.Wh calW
      have hβ2 : 2 ≤ y.β t := hβ_2_all t ht
      have hl1 : 0 ≤ Real.log (y.β t) := Real.log_nonneg (by linarith)
      have hl2 : Real.log (y.β t) ≤ Real.log (β₂ + 2) := by
        have hle : y.β t ≤ β₂ := hβmax_is ht
        exact Real.log_le_log (by linarith [hβ2]) (by linarith)
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log (y.β t) := by
        have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          have := Real.exp_one_lt_d9; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have := Real.log_le_log (Real.exp_pos _) (h1.trans hβ2); rwa [Real.log_exp] at this
      have hl3 : -1 ≤ Real.log (Real.log (y.β t)) := by
        have h1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith [Real.exp_one_gt_d9]
        have := Real.log_le_log (Real.exp_pos _) (h1.trans hlog2); rwa [Real.log_exp] at this
      have hl4 : Real.log (Real.log (y.β t)) ≤ Real.log (Real.log (β₂ + 2) + 2) := Real.log_le_log (by linarith) (by linarith)
      have hht' := abs_le.mp hht
      change |2 * Real.log (y.β t) + 2 * Real.log (Real.log (y.β t)) + 2 * y.h t| ≤ _
      rw [abs_le]; constructor <;> linarith
    have hFT := hMb (y.τ t) ⟨(hCtx'.τ_mem t ht).1, hCtx'.strictMonoOn_τ.monotoneOn ht ⟨by linarith, le_rfl⟩ ht.2⟩ ((y.state t).lam ρ * x)
    obtain ⟨hpr1, hpr2⟩ := hMprof (y.β t) (hβ_sub t ht) x hx
    have hphw := hpr2 htβ .weak (by simp [centralModes])
    have hpha := hpr2 htβ .amp (by simp [centralModes])
    have hqwt : |(y.state t).modeQ PF ρ χ F T htβ .weak| ≤ Mqw := by
      have := hMqw t ht; simp only [qw, htβ, ↓reduceDIte, Real.norm_eq_abs] at this; exact this
    have hqat : |(y.state t).modeQ PF ρ χ F T htβ .amp| ≤ Mqa := by
      have := hMqa t ht; simp only [qa, htβ, ↓reduceDIte, Real.norm_eq_abs] at this; exact this
    have hf : |profF ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 := by
      linarith [abs_nonneg (profW ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x),
        abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
        abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
    have hw : |profW ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 := by
      linarith [abs_nonneg (profF ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x),
        abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
        abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
    have hFaU : |refFaU ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 := by
      linarith [abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x),
        abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
        abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
    have hFaV : |refFaV ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 := by
      linarith [abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x),
        abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
        abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
    have hτt : (y.state t).τ = y.τ t := rfl
    have hβt : (y.state t).β = y.β t := rfl
    have hRu_bd : |Ru_fn t x| ≤ (Mq * ν * Mb + (1 + Mb_sc) * Mprof) * (1 + x) ^ 4 +
        Mqw * |(PF.five (y.β t) htβ).phiU .weak x| + Mqa * |(PF.five (y.β t) htβ).phiU .amp x| := by
      have hRu_eq : Ru_fn t x =
          χ ((y.state t).lam ρ * x) * ((y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x) - profF ν (y.β t) x) +
            (y.state t).b * refFaU ν (y.β t) x -
            (y.state t).modeQ PF ρ χ F T htβ .weak * (PF.five (y.β t) htβ).phiU .weak x -
            (y.state t).modeQ PF ρ χ F T htβ .amp * (PF.five (y.β t) htβ).phiU .amp x := by
        simp only [Ru_fn, htβ, ↓reduceDIte, ChartState.remRu, ChartState.augUu, ChartState.cutVu, ChartState.rawZu]
        rfl
      rw [hRu_eq]
      have t1 := abs_sub (χ ((y.state t).lam ρ * x) * ((y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x) - profF ν (y.β t) x) +
        (y.state t).b * refFaU ν (y.β t) x - (y.state t).modeQ PF ρ χ F T htβ .weak * (PF.five (y.β t) htβ).phiU .weak x)
        ((y.state t).modeQ PF ρ χ F T htβ .amp * (PF.five (y.β t) htβ).phiU .amp x)
      have t2 := abs_sub (χ ((y.state t).lam ρ * x) * ((y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x) - profF ν (y.β t) x) +
        (y.state t).b * refFaU ν (y.β t) x)
        ((y.state t).modeQ PF ρ χ F T htβ .weak * (PF.five (y.β t) htβ).phiU .weak x)
      have t3 := abs_add_le (χ ((y.state t).lam ρ * x) * ((y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x) - profF ν (y.β t) x))
        ((y.state t).b * refFaU ν (y.β t) x)
      rw [abs_mul] at t1 t2; rw [abs_mul, abs_mul] at t3
      have h2 : |(y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x) - profF ν (y.β t) x| ≤
          Mq * ν * Mb + Mprof * (1 + x) ^ 4 := by
        have s1 := abs_sub ((y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x)) (profF ν (y.β t) x)
        rw [abs_mul, abs_mul, abs_of_pos hqt.1, abs_of_pos hν0] at s1
        have hm := mul_le_mul (mul_le_mul_of_nonneg_right hqt.2 hν0.le) hFT.1 (abs_nonneg _) (by positivity)
        linarith
      have h3 := (mul_le_mul hχ1 h2 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      have h4 := mul_le_mul hbt hFaU (abs_nonneg _) hMb_sc0
      have h5 : Mq * ν * Mb ≤ Mq * ν * Mb * (1 + x) ^ 4 := le_mul_of_one_le_right (by positivity) h1x
      have h6 := mul_le_mul_of_nonneg_right hqwt (abs_nonneg ((PF.five (y.β t) htβ).phiU .weak x))
      have h7 := mul_le_mul_of_nonneg_right hqat (abs_nonneg ((PF.five (y.β t) htβ).phiU .amp x))
      linarith
    have hRv_bd : |Rv_fn t x| ≤ (Mq * (Mb + MΘ) + MWh + (1 + Mb_sc) * Mprof) * (1 + x) ^ 4 +
        Mqw * |(PF.five (y.β t) htβ).phiV .weak x| + Mqa * |(PF.five (y.β t) htβ).phiV .amp x| := by
      have hRv_eq : Rv_fn t x =
          χ ((y.state t).lam ρ * x) * ((y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) - profW ν (y.β t) x + (y.state t).Wh) +
            (y.state t).b * refFaV ν (y.β t) x -
            (y.state t).modeQ PF ρ χ F T htβ .weak * (PF.five (y.β t) htβ).phiV .weak x -
            (y.state t).modeQ PF ρ χ F T htβ .amp * (PF.five (y.β t) htβ).phiV .amp x := by
        simp only [Rv_fn, htβ, ↓reduceDIte, ChartState.remRv, ChartState.augUv, ChartState.cutVv, ChartState.rawZv]
        rfl
      rw [hRv_eq]
      have t1 := abs_sub (χ ((y.state t).lam ρ * x) * ((y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) - profW ν (y.β t) x + (y.state t).Wh) +
        (y.state t).b * refFaV ν (y.β t) x - (y.state t).modeQ PF ρ χ F T htβ .weak * (PF.five (y.β t) htβ).phiV .weak x)
        ((y.state t).modeQ PF ρ χ F T htβ .amp * (PF.five (y.β t) htβ).phiV .amp x)
      have t2 := abs_sub (χ ((y.state t).lam ρ * x) * ((y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) - profW ν (y.β t) x + (y.state t).Wh) +
        (y.state t).b * refFaV ν (y.β t) x)
        ((y.state t).modeQ PF ρ χ F T htβ .weak * (PF.five (y.β t) htβ).phiV .weak x)
      have t3 := abs_add_le (χ ((y.state t).lam ρ * x) * ((y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) - profW ν (y.β t) x + (y.state t).Wh))
        ((y.state t).b * refFaV ν (y.β t) x)
      rw [abs_mul] at t1 t2; rw [abs_mul, abs_mul] at t3
      have h2 : |(y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) - profW ν (y.β t) x + (y.state t).Wh| ≤
          Mq * (Mb + MΘ) + MWh + Mprof * (1 + x) ^ 4 := by
        have s1 := abs_add_le ((y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) - profW ν (y.β t) x) (y.state t).Wh
        have s2 := abs_sub ((y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ)) (profW ν (y.β t) x)
        rw [abs_mul, abs_of_pos hqt.1] at s2
        have s3 := abs_sub (T (y.τ t) ((y.state t).lam ρ * x)) ((y.state t).Theta ρ)
        rw [abs_of_pos hΘt.1] at s3
        have hm := mul_le_mul hqt.2 (show |T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ| ≤ Mb + MΘ by linarith) (abs_nonneg _) hMq0
        linarith
      have h3 := (mul_le_mul hχ1 h2 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      have h4 := mul_le_mul hbt hFaV (abs_nonneg _) hMb_sc0
      have h5 : Mq * (Mb + MΘ) + MWh ≤ (Mq * (Mb + MΘ) + MWh) * (1 + x) ^ 4 := le_mul_of_one_le_right (by positivity) h1x
      have h6 := mul_le_mul_of_nonneg_right hqwt (abs_nonneg ((PF.five (y.β t) htβ).phiV .weak x))
      have h7 := mul_le_mul_of_nonneg_right hqat (abs_nonneg ((PF.five (y.β t) htβ).phiV .amp x))
      linarith
    have hw_sum := mul_le_mul_of_nonneg_left hphw hMqw0
    have ha_sum := mul_le_mul_of_nonneg_left hpha hMqa0
    linarith
  obtain ⟨MR, hMR⟩ := hR_env
  have hpsidot_R_lim : Tendsto
      (fun t => psiDotFn PF (y.β t) .amp (Ru_fn t) (Rv_fn t))
      (𝓝[>] s₀) (𝓝 (psiDotFn PF (y.β s₀) .amp (Ru_fn s₀) (Rv_fn s₀))) :=
    (hright_lim Ru_fn Rv_fn hR_meas
      (fun x hx => ⟨hnhds_sub (hR_cont x hx).1, hnhds_sub (hR_cont x hx).2⟩)
      ⟨δ, MR, 4, hδ0, by linarith, hMR⟩ hβs .amp (by simp [centralModes])).2
  -- Continuity of `e` and `ε` on `Icc s₀ (s₀ + δ)`
  have hc_a := ha_cont_t
  have hc_μ := hμ_cont_t
  have hc_A : ContinuousOn (fun t => (y.state t).A) (Icc s₀ (s₀ + δ)) :=
    Real.continuous_exp.comp_continuousOn (hCtx'.cont_h.const_mul 2)
  have hc_B : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ (s₀ + δ)) := by
    unfold ChartState.B chartB
    exact (hCtx'.cont_β.div (hCtx'.cont_K.const_mul (ρ : ℝ)) fun t ht => (mul_pos hρ0 (hCtx'.K_pos t ht)).ne').rpow_const
      fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hCtx'.β_gt_one t ht)) (mul_pos hρ0 (hCtx'.K_pos t ht))).ne'
  have hc_e : ContinuousOn (fun t => (y.state t).speedE ν ρ) (Icc s₀ (s₀ + δ)) := by
    unfold ChartState.speedE chartSpeed
    have hc_Wd : ContinuousOn (fun t => calWdot (y.β t)) (Icc s₀ (s₀ + δ)) := by
      unfold calWdot
      have hlogβ := hCtx'.cont_β.log fun t ht => (lt_trans zero_lt_one (hCtx'.β_gt_one t ht)).ne'
      exact continuousOn_const.add (continuousOn_const.div hlogβ fun t ht => (Real.log_pos (hCtx'.β_gt_one t ht)).ne')
    exact (hc_A.mul ((hc_a.const_mul 2).sub ((hc_B.const_mul (pExp ρ)).mul hc_μ))).div
      ((hc_B.const_mul (pExp ρ)).sub hc_Wd) fun t ht => (sub_pos.mpr (hCtx'.denom_pos t ht)).ne'
  have hc_ε : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ (s₀ + δ)) := hc_e.add (hc_A.mul hc_μ)
  -- Assemble right-limit of `qa'(t)` on `Ioo s₀ (s₀ + δ)`
  let qa' : ℝ → ℝ := fun t =>
    ((if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).eig .amp else 0) + (y.state t).eps ν ρ) * qa t +
    (if ht : βmin ≤ y.β t then
      (PF.five (y.β t) ht).psiFn .amp (y.sourceGU_u' ν ρ χ F T (Icc s₀ (s₀ + δ)) t)
        (y.sourceGU_v' ν ρ χ F T (Icc s₀ (s₀ + δ)) t) else 0) +
    (y.state t).speedE ν ρ *
      (qw t * (if ht : βmin ≤ y.β t then
          psiDotFn PF (y.β t) .amp ((PF.five (y.β t) ht).phiU .weak) ((PF.five (y.β t) ht).phiV .weak) else 0) +
       qa t * (if ht : βmin ≤ y.β t then
          psiDotFn PF (y.β t) .amp ((PF.five (y.β t) ht).phiU .amp) ((PF.five (y.β t) ht).phiV .amp) else 0) +
       psiDotFn PF (y.β t) .amp (Ru_fn t) (Rv_fn t))
  have hqa'_lim : Tendsto qa' (𝓝[>] s₀)
      (𝓝 (((PF.five (y.β s₀) hβs).eig .amp + (y.state s₀).eps ν ρ) * qa s₀ +
        uc8ForcingCentral PF ρ χ F T y (Icc s₀ s₁) s₀ hβs .amp)) := by
    have h1 := ((hnhds_sub (hcont_eig .amp (by simp [centralModes])).1).add (hnhds_sub hc_ε)).mul (hnhds_sub hqa_cont)
    have h2 := hpsi_src_lim
    have h3 := (hnhds_sub hc_e).mul
      ((((hnhds_sub hqw_cont).mul (hnhds_sub ((hcont_eig .amp (by simp [centralModes])).2 .weak (by simp [centralModes])))).add
        ((hnhds_sub hqa_cont).mul (hnhds_sub ((hcont_eig .amp (by simp [centralModes])).2 .amp (by simp [centralModes]))))).add
        hpsidot_R_lim)
    have htot := (h1.add h2).add h3
    convert htot using 2
    have hF_eq : uc8ForcingCentral PF ρ χ F T y (Icc s₀ (s₀ + δ)) s₀ hβs .amp =
        uc8ForcingCentral PF ρ χ F T y (Icc s₀ s₁) s₀ hβs .amp := by
      unfold uc8ForcingCentral
      have hu : y.sourceGU_u' ν ρ χ F T (Icc s₀ (s₀ + δ)) s₀ = y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) s₀ :=
        funext fun x => (hsrc_eq0 x).1
      have hv : y.sourceGU_v' ν ρ χ F T (Icc s₀ (s₀ + δ)) s₀ = y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) s₀ :=
        funext fun x => (hsrc_eq0 x).2
      rw [hu, hv]
    rw [← hF_eq]; unfold uc8ForcingCentral centralModes
    dsimp only
    rw [Finset.sum_pair (by decide)]
    have hRu0 : Ru_fn s₀ = (y.state s₀).remRu PF ρ χ F T hβs := funext fun x => by simp [Ru_fn, hβs]
    have hRv0 : Rv_fn s₀ = (y.state s₀).remRv PF ρ χ F T hβs := funext fun x => by simp [Rv_fn, hβs]
    simp only [qw, qa, hβs, ↓reduceDIte, hRu0, hRv0]; ring
  refine hasDerivWithinAt_Ici_of_tendsto_Ioo hCtx'.s₀_lt_s₁ hqa_cont (fun t ht => ?_) hqa'_lim
  have ht_cc := Ioo_subset_Icc_self ht
  have htβ := hβ_min_all t ht_cc
  have h_at := h_ode_amp t ht htβ
  refine h_at.congr_deriv ?_
  have hRut : Ru_fn t = (y.state t).remRu PF ρ χ F T htβ := funext fun x => by simp [Ru_fn, htβ]
  have hRvt : Rv_fn t = (y.state t).remRv PF ρ χ F T htβ := funext fun x => by simp [Rv_fn, htβ]
  have hqwt : qw t = (y.state t).modeQ PF ρ χ F T htβ .weak := by simp only [qw, htβ, ↓reduceDIte]
  have hqat : qa t = (y.state t).modeQ PF ρ χ F T htβ .amp := by simp only [qa, htβ, ↓reduceDIte]
  have hsum : (∑ i' ∈ centralModes,
        (y.state t).modeQ PF ρ χ F T htβ i' *
          psiDotFn PF (y.β t) .amp ((PF.five (y.β t) htβ).phiU i') ((PF.five (y.β t) htβ).phiV i')) =
      qw t * psiDotFn PF (y.β t) .amp ((PF.five (y.β t) htβ).phiU .weak) ((PF.five (y.β t) htβ).phiV .weak) +
      qa t * psiDotFn PF (y.β t) .amp ((PF.five (y.β t) htβ).phiU .amp) ((PF.five (y.β t) htβ).phiV .amp) := by
    unfold centralModes; rw [Finset.sum_pair (by decide), ← hqwt, ← hqat]
  change (((PF.five (y.β t) htβ).eig .amp + (y.state t).eps ν ρ) * qa t +
    ((PF.five (y.β t) htβ).psiFn .amp (y.sourceGU_u' ν ρ χ F T (Icc s₀ (s₀ + δ)) t)
      (y.sourceGU_v' ν ρ χ F T (Icc s₀ (s₀ + δ)) t) +
    (y.state t).speedE ν ρ *
      ((∑ i' ∈ centralModes,
        (y.state t).modeQ PF ρ χ F T htβ i' *
          psiDotFn PF (y.β t) .amp ((PF.five (y.β t) htβ).phiU i') ((PF.five (y.β t) htβ).phiV i')) +
        psiDotFn PF (y.β t) .amp ((y.state t).remRu PF ρ χ F T htβ) ((y.state t).remRv PF ρ χ F T htβ)))) = qa' t
  rw [hsum]
  simp only [qa', htβ, ↓reduceDIte, hRut, hRvt]; ring

set_option maxHeartbeats 1200000 in
/-- **#53 Proposition `uc8:amp` (`DynStmtR5.uc8_amp_statement'`) [D4 PRIORITY].**
Chains `#51 uc8_centralODE_of`, `central_forcing_terms_bound`, `dSpace_cont_zero_of_admissible`,
`hasDerivWithinAt_Ici_of_tendsto_Ioo`, `hasDerivWithinAt_P_mul_delta`, `CoefficientBarriers.amp_bracket`,
and `CoefficientBarriers.amp_outgoing` from `Need.frozenallv4_five`, `Need.centralgraphv4_rows`, and
`Need.uc8_pairings_PF`. The polynomial `Na` depends ONLY on `PF` (independent of `M₀, ..., sp`). -/
theorem uc8_amp_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hCutId : cutresv6_identity_statement' ν ρ C.R χ)
    (hfive : Need.frozenallv4_five PF)
    (hrows : M.centralgraphv4_rows_final PF)
    (hpair : Need.uc8_pairings_PF PF C) :
    uc8_amp_statement' PF ρ C χ := by
  intro hν23 hν1 hρ hpν hχ
  have hν12 : 1 / 2 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  have hp1 : 1 < pExp ρ := pExp_gt_one hρ
  have hinv_eq : ν⁻¹ = 1 / ν := (one_div ν).symm
  obtain ⟨hα0, _, Na, hcf⟩ := central_forcing_terms_bound_final PF ρ C χ hν23 hν1 hρ hpν hχ hrows hpair
  set α : ℝ := min (pExp ρ - 1) (min (ν⁻¹ - pExp ρ) (1 / 2)) / 2
  obtain ⟨_, β_ode, hβ_ode_min, h_ode⟩ := uc8_centralODE_final_of PF ρ C.R χ hCutId hrows hν23 hν1 hρ hpν C.hR_pos hχ
  obtain ⟨_, _, _, β_five, _, _, _, hfive_all⟩ := hfive
  obtain ⟨Nrow, βrow, hβrow_min, hrow_stat, _, hcont_rows, hprof_reg⟩ := hrows hν23 hν1
  obtain ⟨βq, _, hq_cont_thm⟩ := modeQ_continuousOn_final PF hν23 hν1 hρ hχ hrows
  obtain ⟨βsrc, _, hsrc_cont_thm⟩ := sourceGU_cont_env_final PF (C := C) hν23 hν1 hρ hχ hrows
  obtain ⟨βsc, hβsc1, hsc⟩ := ref_profile_scales hν12 hν1
  obtain ⟨βst, hst⟩ := steady_profile_family canonColdFamily
  obtain ⟨βsh, hsharp⟩ := fixedCut_sharp canonColdFamily
  refine ⟨Na, fun M₀ Ng Nδ Nn Cstar S0 Ccap H' sp hCs hS0 hCc hH' => ?_⟩
  obtain ⟨β_cf, hβ_cf_min, _, hcf_all⟩ := hcf M₀ Ng Nδ Nn Cstar S0 Ccap H' sp hCs hS0 hCc hH'
  obtain ⟨_, _, _, βsp, _, hsp⟩ := chart_speed_bounds_explicit hν12 hν1 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  let c_e : ℝ := (1 / 2) * (pExp ρ)⁻¹ * ((ρ : ℝ) * (C.Kminus / 2)) ^ pExp ρ
  have hc_e : 0 < c_e := by
    have hKm : 0 < C.Kminus := C.hKminus_pos
    have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
    have hp0 : 0 < pExp ρ := by linarith
    positivity
  let Kμ : ℝ := 16 * Real.exp 7
  have hKμ : 0 < Kμ := by positivity
  let Cerr : ℝ := 4 * 10 ^ 4 + 3 * (M₀.deg : ℝ)
  let N_b : PosPoly := Nrow.add (PosPoly.const (2 * ν⁻¹) (by positivity))
  let A3 : PosPoly := (PosPoly.linear 1 1 one_pos zero_le_one).pow 3
  -- Smallness thresholds for `amp_bracket` and `amp_outgoing`
  let a_min_err : ℝ := 12 * Cerr / (pExp ρ - 1) + 1
  let β_err : ℝ := Real.exp a_min_err
  obtain ⟨β_μe, hβ_μe⟩ := eventually_poly_rpow_neg_le hν12 hν1
    (show 0 < 1 / ν - pExp ρ by linarith)
    (show 0 < (pExp ρ - 1) * c_e / (12 * Kμ) by have := sub_pos.mpr hp1; positivity) (N_b.mul A3)
  obtain ⟨β_μP, hβ_μP⟩ := eventually_poly_rpow_neg_le hν12 hν1
    (show 0 < 1 / ν - 1 by linarith)
    (show 0 < (pExp ρ - 1) / (12 * Kμ) by have := sub_pos.mpr hp1; positivity) (N_b.mul A3)
  obtain ⟨β_pamp, hβ_pamp⟩ := eventually_poly_rpow_neg_le hν12 hν1 hα0
    (show 0 < (pExp ρ - 1) / 8 by have := sub_pos.mpr hp1; positivity) (sp.Pamp.mul (frakCPoly sp))
  -- Base threshold `βbase` for `[s₀, s + δ]`, and `βstar := max (βbase + 1) ...` so we get right-margin!
  let βbase : ℝ := max (max (max β_ode βrow) (max βq βsrc)) (max (max βsc βmin) (max βst (max βsh 2)))
  let βstar : ℝ := max (max (βbase + 1) (max β_cf β_five))
    (max (max βsp β_err) (max (max β_μe β_μP) β_pamp))
  have hβstar_min : βmin ≤ βstar :=
    le_trans hβ_cf_min (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  let ϑa : ℝ → ℝ := fun β => β ^ (-α)
  refine ⟨ϑa, βstar, tendsto_rpow_neg_mul_frakC hν12 hν1 hα0 sp, hβstar_min,
    fun F₀ T₀ F T τmax y s₀ s s₁ hCtx hF₀ hT₀ hs₀ hs₁ hβ₀ hH3 hH1 hH2 hCut hTube hβs => ?_⟩
  have hF₀_c1 : ContDiff ℝ 1 F₀ := hF₀.smooth.of_le (by simp)
  have hT₀_c1 : ContDiff ℝ 1 T₀ := hT₀.smooth.of_le (by simp)
  -- `y.β` is monotone on `[s₀, s]`, so `βstar ≤ y.β t` for all `t ∈ Icc s₀ s`
  have hβ_mono : MonotoneOn y.β (Icc s₀ s) := beta_monoOn_of_chartGaugeH1 hCtx hs₁.le hH1
  have hβ_ge_s : ∀ t ∈ Icc s₀ s, βstar ≤ y.β t := fun t ht =>
    le_trans hβ₀ (hβ_mono ⟨le_rfl, hs₀⟩ ht ht.1)
  have hβs_star : βstar ≤ y.β s := hβ_ge_s s ⟨hs₀, le_rfl⟩
  have hβs_cf : β_cf ≤ y.β s :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβs_star
  have hβs_five : β_five ≤ y.β s :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβs_star
  have hβs_sp : βsp ≤ y.β s :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβs_star
  have hβs_err : β_err ≤ y.β s :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβs_star
  have hβs_μe : β_μe ≤ y.β s :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hβs_star
  have hβs_μP : β_μP ≤ y.β s :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hβs_star
  have hβs_pamp : β_pamp ≤ y.β s :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβs_star
  have hβs_base1 : βbase + 1 ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβs_star
  have hβs_sc : βsc ≤ y.β s :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) (by linarith : βbase ≤ y.β s)
  have hβs_row : βrow ≤ y.β s :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) (by linarith : βbase ≤ y.β s)
  -- Assertion 1: `|uc8ForcingAmpShifted| ≤ e * P * Δ * (Na.eval a * sp.Ps.recip a + ϑa (y.β s) * sp.frakC a)`
  have hFamp_bd : |uc8ForcingAmpShifted PF ρ χ F T y (Icc s₀ s₁) s hβs| ≤
      (y.state s).speedE ν ρ * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) *
        (Na.eval ((y.state s).a ν) * sp.Ps.recip ((y.state s).a ν) + ϑa (y.β s) * sp.frakC ((y.state s).a ν)) :=
    (hcf_all F₀ T₀ F T τmax y s₀ s s₁ hCtx hF₀_c1 hT₀_c1 ⟨hs₀, hs₁.le⟩ hβs_cf
      (fun u hu => hH1 u (by have : u = s := le_antisymm hu.2 hu.1; subst this; exact ⟨hs₀, le_rfl⟩))
      (fun u hu => hH2 u (by have : u = s := le_antisymm hu.2 hu.1; subst this; exact ⟨hs₀, le_rfl⟩))
      (fun u hu => hCut u (by have : u = s := le_antisymm hu.2 hu.1; subst this; exact ⟨hs₀, le_rfl⟩))
      (fun u hu => hTube u (by have : u = s := le_antisymm hu.2 hu.1; subst this; exact ⟨hs₀, le_rfl⟩)) hβs).2
  refine ⟨hFamp_bd, fun hNa_hyp hqamp_eq => ?_⟩
  -- Assertion 2: outgoing right derivative on `Ici s` at `|q_amp(s)| = sp.Pamp.recip a * P * Δ`
  -- Step 1: Choose `δ > 0` with `s + δ ≤ s₁` so `βbase ≤ y.β t` on ALL of `Icc s₀ (s + δ)`!
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ s + δ ≤ s₁ ∧ ∀ t ∈ Icc s₀ (s + δ), βbase ≤ y.β t := by
    have hcont_s : ContinuousWithinAt y.β (Icc s₀ s₁) s := hCtx.cont_β s ⟨hs₀, hs₁.le⟩
    rw [Metric.continuousWithinAt_iff] at hcont_s
    obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := hcont_s (1 / 2) (by norm_num)
    let δ : ℝ := min (δ₁ / 2) (s₁ - s)
    refine ⟨δ, lt_min (half_pos hδ₁) (sub_pos.mpr hs₁), by linarith [min_le_right (δ₁ / 2) (s₁ - s)], fun t ht => ?_⟩
    rcases le_or_gt t s with hts | hts
    · have hbase_star : βbase ≤ βstar :=
        le_trans (by linarith : βbase ≤ βbase + 1) (le_trans (le_max_left _ _) (le_max_left _ _))
      exact le_trans hbase_star (hβ_ge_s t ⟨ht.1, hts⟩)
    · have ht_cc : t ∈ Icc s₀ s₁ := ⟨ht.1, le_trans ht.2 (by linarith [min_le_right (δ₁ / 2) (s₁ - s)])⟩
      have hdist : dist t s < δ₁ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]
        have : t - s ≤ δ₁ / 2 := by linarith [ht.2, min_le_left (δ₁ / 2) (s₁ - s)]
        linarith
      have hβd : |y.β t - y.β s| < 1 / 2 := by simpa [Real.dist_eq] using hδ₁_bd ht_cc hdist
      linarith [(abs_le.mp hβd.le).1]
  obtain ⟨δ, hδ0, hsδ_le, hβ_base_all⟩ := hδ_ex
  have hsub_cc : Icc s₀ (s + δ) ⊆ Icc s₀ s₁ := Icc_subset_Icc le_rfl hsδ_le
  have hCtx' : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ (s + δ) := hCtx.mono le_rfl (by linarith) hsδ_le
  have hH3' : ExactGaugeH3On PF ρ χ F T y (Icc s₀ (s + δ)) s₀ (s + δ) :=
    ⟨fun t ht => hH3.1 t (hsub_cc ht),
     fun t ht hβt => hH3.2.1 t (hsub_cc ht) hβt,
     fun t ht hβt => (hH3.2.2.1 t (hsub_cc ht) hβt).mono hsub_cc,
     hH3.2.2.2⟩
  have hβ_ode_all : ∀ t ∈ Icc s₀ (s + δ), β_ode ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) (hβ_base_all t ht)
  have hβ_row_all : ∀ t ∈ Icc s₀ (s + δ), βrow ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) (hβ_base_all t ht)
  have hβ_q_all : ∀ t ∈ Icc s₀ (s + δ), βq ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) (hβ_base_all t ht)
  have hβ_src_all : ∀ t ∈ Icc s₀ (s + δ), βsrc ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) (hβ_base_all t ht)
  have hβ_sc_all : ∀ t ∈ Icc s₀ (s + δ), βsc ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) (hβ_base_all t ht)
  have hβ_min_all : ∀ t ∈ Icc s₀ (s + δ), βmin ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) (hβ_base_all t ht)
  have hβ_st_all : ∀ t ∈ Icc s₀ (s + δ), βst ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (hβ_base_all t ht)
  have hβ_sh_all : ∀ t ∈ Icc s₀ (s + δ), βsh ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (hβ_base_all t ht)
  -- `derivWithin y.h` and `cVelOn` agree between `Icc s₀ (s + δ)` and `Icc s₀ s₁` on `Icc s₀ (s + δ)`
  have hh'_eq : ∀ t ∈ Icc s₀ (s + δ),
      derivWithin y.h (Icc s₀ (s + δ)) t = derivWithin y.h (Icc s₀ s₁) t := fun t ht =>
    (hCtx.hasDerivWithinAt_h (hsub_cc ht) |>.mono hsub_cc).derivWithin (uniqueDiffOn_Icc (by linarith) t ht)
  have hcVel_eq : ∀ t ∈ Icc s₀ (s + δ),
      y.cVelOn ν (Icc s₀ (s + δ)) t = y.cVelOn ν (Icc s₀ s₁) t := fun t ht =>
    hCtx.cVelWithin_eq_of_subset le_rfl (by linarith) hsδ_le ht
  have hsrc_eq : ∀ t ∈ Icc s₀ (s + δ), ∀ x,
      y.sourceGU_u' ν ρ χ F T (Icc s₀ (s + δ)) t x = y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) t x ∧
      y.sourceGU_v' ν ρ χ F T (Icc s₀ (s + δ)) t x = y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) t x := by
    intro t ht x
    unfold ChartTraj.sourceGU_u' ChartTraj.sourceGU_v' ChartTraj.cutResU' ChartTraj.cutResV'
    dsimp only; rw [hh'_eq t ht, hcVel_eq t ht]; exact ⟨rfl, rfl⟩
  -- Step 2: Obtain `HasDerivWithinAt qa ((λ_amp + ε) * qa s + 𝔉_amp(s)) (Ici s) s`
  let qa : ℝ → ℝ := fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .amp else 0
  let qw : ℝ → ℝ := fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .weak else 0
  have hqa_deriv : HasDerivWithinAt qa
      (((PF.five (y.β s) hβs).eig .amp + (y.state s).eps ν ρ) * qa s +
        uc8ForcingCentral PF ρ χ F T y (Icc s₀ s₁) s hβs .amp) (Ici s) s := by
    rcases lt_or_eq_of_le hs₀ with hs_gt | hs_eq
    · -- Interior case `s₀ < s`: `uc8_centralODE_of` on `[s₀, s + δ]` directly gives `HasDerivAt` at `s`!
      have h_at := (h_ode F₀ T₀ F T τmax y s₀ (s + δ) hCtx' hβ_ode_all hH3' s ⟨hs_gt, by linarith⟩ hβs).2.2.2.2 .amp (by simp [centralModes])
      have hF_eq : uc8ForcingCentral PF ρ χ F T y (Icc s₀ (s + δ)) s hβs .amp =
          uc8ForcingCentral PF ρ χ F T y (Icc s₀ s₁) s hβs .amp := by
        unfold uc8ForcingCentral
        have hu : y.sourceGU_u' ν ρ χ F T (Icc s₀ (s + δ)) s = y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) s :=
          funext fun x => (hsrc_eq s ⟨hs₀, by linarith⟩ x).1
        have hv : y.sourceGU_v' ν ρ χ F T (Icc s₀ (s + δ)) s = y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) s :=
          funext fun x => (hsrc_eq s ⟨hs₀, by linarith⟩ x).2
        rw [hu, hv]
      rw [hF_eq] at h_at
      exact h_at.hasDerivWithinAt
    · subst hs_eq
      obtain ⟨hce, _, _, hrl⟩ := hcont_rows s₀ (s₀ + δ) y.β hCtx'.s₀_lt_s₁ hCtx'.cont_β hβ_row_all
      exact uc8_amp_boundary_deriv PF hν12 hν1 hρ hχ hδ0 hCtx' hβs hβ_min_all hβ_row_all
        (fun t ht => le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (hβ_base_all t ht))
        (fun x => hsrc_eq s₀ ⟨le_rfl, by linarith⟩ x)
        (hq_cont_thm hCtx' hβ_q_all .amp (by simp [centralModes]))
        (hq_cont_thm hCtx' hβ_q_all .weak (by simp [centralModes]))
        (hsrc_cont_thm hCtx' hF₀ hT₀ hβ_src_all)
        ⟨hce, trivial, trivial, fun u v hm ht henv => hrl u v hm ht (by
          obtain ⟨δ', M, k, h1, h2, h3⟩ := henv
          exact ⟨δ', M, k, h1, by linarith, h3⟩)⟩
        hprof_reg
        (fun t ht => hst (y.β t) (hβ_st_all t ht) ν ⟨hν12, hν1.le⟩)
        (fun t ht => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨a', ha', _, _, _⟩, _⟩ := hsc (y.β t) (hβ_sc_all t ht)
          exact ha'.continuousAt.comp_continuousWithinAt (hCtx'.cont_β t ht))
        (fun t ht => by
          obtain ⟨_, _, μ', _, _, hμ', _, _, _, _, _⟩ := hsharp (y.β t) (hβ_sh_all t ht) ν ⟨hν12, hν1.le⟩
          exact hμ'.continuousAt.comp_continuousWithinAt (hCtx'.cont_β t ht))
        (fun t ht htβ => (h_ode F₀ T₀ F T τmax y s₀ (s₀ + δ) hCtx' hβ_ode_all hH3' t ht htβ).2.2.2.2 .amp (by simp [centralModes]))
  -- Step 3: Differentiate `Y(t) = qa(t) / (P(t) * Δ(t))` on `Ici s`, apply `amp_bracket` & `amp_outgoing`!
  set ys := y.state s
  set a := refA ν (y.β s)
  set P := refP ν (y.β s)
  set μ := refMu ν (y.β s)
  set e := ys.speedE ν ρ
  set ε := ys.eps ν ρ
  set Δ := deltaScale M₀ ρ a (y.β s)
  obtain ⟨ha50, halog, _, _, hP8, hPβ, _, _, _, _, hμ0, hμP, _, ⟨a', ha', ha1', ha2', _⟩, ⟨P', hP', _, hPerr⟩⟩ :=
    hsc (y.β s) hβs_sc
  have hβpos : 0 < y.β s := lt_trans zero_lt_one (hCtx.β_gt_one s ⟨hs₀, hs₁.le⟩)
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hM0pos : 0 < M₀.eval a := M₀.eval_pos ha0.le
  have hΔpos : 0 < Δ := mul_pos hM0pos (Real.rpow_pos_of_pos hβpos _)
  have hPΔ0 : 0 < P * Δ := mul_pos hP0 hΔpos
  obtain ⟨_, hAlo, _, _, _, he_lo, _, _⟩ := hsp y (Icc s₀ s₁) s₀ s hH1 s ⟨hs₀, le_rfl⟩ hβs_sp
  have he0 : 0 < e :=
    lt_of_lt_of_le (mul_pos (mul_pos hc_e ha0) (Real.rpow_pos_of_pos hβpos _)) he_lo
  have hA0 : 0 < ys.A := lt_of_lt_of_le (by norm_num) hAlo
  -- Right derivative of `PΔ(t) = P(t) * Δ(t)` on `Ici s`
  let PΔ : ℝ → ℝ := fun t => (y.state t).P ν * deltaScale M₀ ρ ((y.state t).a ν) (y.β t)
  have hβ_Ici : HasDerivWithinAt y.β (ys.phiBeta ν ρ) (Ici s) s :=
    hasDerivWithinAt_Ici_of_hasDerivWithinAt_Icc hs₀ hs₁ (hCtx.deriv_β s ⟨hs₀, hs₁.le⟩)
  have hM0_d : HasDerivAt (fun β => M₀.eval (refA ν β)) (M₀.derivEval a * a') (y.β s) :=
    (M₀.hasDerivAt_eval (refA ν (y.β s))).comp (y.β s) ha'
  have hrpow_d : HasDerivAt (fun β => β ^ (1 - pExp ρ)) ((1 - pExp ρ) * (y.β s) ^ (1 - pExp ρ - 1)) (y.β s) :=
    ((hasDerivAt_id (y.β s)).rpow_const (Or.inl hβpos.ne')).congr_deriv (by simp only [id_eq]; ring)
  have hPΔ_d_β : HasDerivAt (fun β => refP ν β * deltaScale M₀ ρ (refA ν β) β)
      (P' * Δ + P * ((M₀.derivEval a * a') * (y.β s) ^ (1 - pExp ρ) +
        M₀.eval a * ((1 - pExp ρ) * (y.β s) ^ (1 - pExp ρ - 1)))) (y.β s) :=
    hP'.mul (hM0_d.mul hrpow_d)
  set err : ℝ := (y.β s * P' / P - 1) + (y.β s * a') * (M₀.derivEval a / M₀.eval a)
  have herr_bd : |err| ≤ Cerr / a := by
    have hMlog : M₀.derivEval a / M₀.eval a ≤ (M₀.deg : ℝ) / a := M₀.derivEval_div_eval_le ha0
    have hMnn : 0 ≤ M₀.derivEval a / M₀.eval a := div_nonneg (M₀.derivEval_nonneg ha0.le) hM0pos.le
    have h2 : |(y.β s * a') * (M₀.derivEval a / M₀.eval a)| ≤ 3 * (M₀.deg : ℝ) / a := by
      rw [abs_of_nonneg (mul_nonneg (by linarith) hMnn)]
      calc y.β s * a' * (M₀.derivEval a / M₀.eval a)
          ≤ (11 / 5) * ((M₀.deg : ℝ) / a) := mul_le_mul ha2' hMlog hMnn (by norm_num)
        _ ≤ 3 * (M₀.deg : ℝ) / a := by
            rw [show (11 / 5 : ℝ) * ((M₀.deg : ℝ) / a) = ((11 / 5 : ℝ) * (M₀.deg : ℝ)) / a by ring]
            exact div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ M₀.deg by positivity]) ha0.le
    calc |err| ≤ |y.β s * P' / P - 1| + |(y.β s * a') * (M₀.derivEval a / M₀.eval a)| := abs_add_le _ _
      _ ≤ 4 * 10 ^ 4 / a + 3 * (M₀.deg : ℝ) / a := add_le_add hPerr h2
      _ = Cerr / a := by simp only [Cerr]; rw [← add_div]
  have hPΔ_Ici : HasDerivWithinAt PΔ (e * (2 - pExp ρ + err) * PΔ s) (Ici s) s := by
    refine (hPΔ_d_β.comp_hasDerivWithinAt s hβ_Ici).congr_deriv ?_
    have hphi : ys.phiBeta ν ρ = y.β s * e := rfl
    have hrpow_mul : y.β s * (y.β s) ^ (1 - pExp ρ - 1) = (y.β s) ^ (1 - pExp ρ) := by
      conv_lhs => arg 1; rw [show y.β s = (y.β s) ^ (1 : ℝ) from (Real.rpow_one _).symm]
      rw [← Real.rpow_add hβpos]; congr 1; ring
    have hPΔ_eq : PΔ s = P * (M₀.eval a * (y.β s) ^ (1 - pExp ρ)) := rfl
    rw [hphi, hPΔ_eq]; simp only [err, Δ, deltaScale]
    have hmul : P * (M₀.eval a * ((1 - pExp ρ) * (y.β s) ^ (1 - pExp ρ - 1))) * (y.β s * e) =
        P * M₀.eval a * (1 - pExp ρ) * (y.β s) ^ (1 - pExp ρ) * e := by rw [← hrpow_mul]; ring
    have hLHS : (P' * (M₀.eval a * (y.β s) ^ (1 - pExp ρ)) +
          P * (M₀.derivEval a * a' * (y.β s) ^ (1 - pExp ρ) +
            M₀.eval a * ((1 - pExp ρ) * (y.β s) ^ (1 - pExp ρ - 1)))) * (y.β s * e) =
        P' * (M₀.eval a * (y.β s) ^ (1 - pExp ρ)) * (y.β s * e) +
        P * (M₀.derivEval a * a' * (y.β s) ^ (1 - pExp ρ)) * (y.β s * e) +
        P * M₀.eval a * (1 - pExp ρ) * (y.β s) ^ (1 - pExp ρ) * e := by rw [← hmul]; ring
    rw [hLHS]; field_simp [hP0.ne', hM0pos.ne']; ring
  -- Set `Y(t) = qa(t) / PΔ(t)` and compute `Y'` at `s` via quotient rule
  let Y : ℝ → ℝ := fun t => qa t / PΔ t
  let lam_a : ℝ := (PF.five (y.β s) hβs).eig .amp
  let gam_a : ℝ := modeGamma PF (y.β s) .amp
  let bco : ℝ := e * (pExp ρ - 1) + lam_a + ys.A * μ - e * gam_a - e * err
  let G : ℝ := uc8ForcingAmpShifted PF ρ χ F T y (Icc s₀ s₁) s hβs / (P * Δ)
  have hY_Ici : HasDerivWithinAt Y (bco * Y s + G) (Ici s) s := by
    refine (hqa_deriv.div hPΔ_Ici hPΔ0.ne').congr_deriv ?_
    have hPΔ_eq : PΔ s = P * Δ := rfl
    have hε_eq : ε = e + ys.A * μ := rfl
    have hqa_eq : qa s = ys.modeQ PF ρ χ F T hβs .amp := by simp only [qa, hβs, ↓reduceDIte]; rfl
    unfold Y bco G uc8ForcingAmpShifted
    rw [hPΔ_eq, hε_eq, hqa_eq]
    field_simp [hPΔ0.ne']; ring
  -- Verify all hypotheses of `CoefficientBarriers.amp_bracket` and `CoefficientBarriers.amp_outgoing`
  have hlam_bd : |lam_a| ≤ N_b.eval a * μ := by
    have h5 := hfive_all (y.β s) hβs hβs_five
    have h1 : |lam_a| ≤ 2 * ν⁻¹ * μ := by rw [abs_of_pos h5.2.2.2.1]; exact h5.2.2.2.2.1
    have h2 : 2 * ν⁻¹ ≤ N_b.eval a := by
      simp only [N_b, PosPoly.eval_add, PosPoly.eval_const]; linarith [Nrow.eval_nonneg ha0.le]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hμ0.le)
  have hgam_bd : |gam_a| ≤ N_b.eval a * μ * P := by
    have h1 := (hrow_stat (y.β s) hβs hβs_row).2.1
    have h2 : Nrow.eval a ≤ N_b.eval a := by
      simp only [N_b, PosPoly.eval_add, PosPoly.eval_const]; linarith [inv_pos.mpr hν0]
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hμ0.le) hP0.le)
  have hCerr_sm : Cerr / a ≤ (pExp ρ - 1) / 12 := by
    have ha_ge : a_min_err ≤ a := by
      have h1 : a_min_err ≤ Real.log (y.β s) := by
        have := Real.log_le_log (Real.exp_pos _) hβs_err; rwa [Real.log_exp] at this
      linarith
    rw [div_le_iff₀ ha0]
    have h1 : 12 * Cerr / (pExp ρ - 1) ≤ a := by simp only [a_min_err] at ha_ge; linarith
    have h2 : 12 * Cerr ≤ (pExp ρ - 1) * a := by
      have := (div_le_iff₀ (sub_pos.mpr hp1)).mp h1; linarith
    linarith
  have ha3_le : a ^ 3 ≤ A3.eval a := by
    simp only [A3, PosPoly.eval_pow, PosPoly.eval_linear, one_mul]
    exact pow_le_pow_left₀ ha0.le (by linarith) 3
  have ha2_le : a ^ 2 ≤ A3.eval a := (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ a) (by norm_num : 2 ≤ 3)).trans ha3_le
  have hμe_sm : N_b.eval a * μ ≤ (pExp ρ - 1) / 12 * e := by
    have hμ_bd : μ ≤ Kμ * a ^ 3 * (y.β s) ^ (-1 / ν) := by
      have h1 : μ ≤ μ * P / y.β s := by rw [le_div_iff₀ hβpos]; exact mul_le_mul_of_nonneg_left hPβ hμ0.le
      have h2 := div_le_div_of_nonneg_right hμP hβpos.le
      have h3 : (y.β s) ^ (1 - 1 / ν) / y.β s = (y.β s) ^ (-1 / ν) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hβpos]; congr 1; ring
      calc μ ≤ Kμ * a ^ 3 * (y.β s) ^ (1 - 1 / ν) / y.β s := h1.trans h2
        _ = Kμ * a ^ 3 * ((y.β s) ^ (1 - 1 / ν) / y.β s) := by ring
        _ = Kμ * a ^ 3 * (y.β s) ^ (-1 / ν) := by rw [h3]
    have hμe : μ / e ≤ (Kμ / c_e) * A3.eval a * (y.β s) ^ (-(1 / ν - pExp ρ)) := by
      have h1 := div_le_div₀ (by positivity) hμ_bd
        (mul_pos (mul_pos hc_e ha0) (Real.rpow_pos_of_pos hβpos _)) he_lo
      have h2 : Kμ * a ^ 3 * (y.β s) ^ (-1 / ν) / (c_e * a * (y.β s) ^ (-pExp ρ)) =
          (Kμ / c_e) * a ^ 2 * (y.β s) ^ (-(1 / ν - pExp ρ)) := by
        have hp' : (y.β s) ^ (-1 / ν) = (y.β s) ^ (-(1 / ν - pExp ρ)) * (y.β s) ^ (-pExp ρ) := by
          rw [← Real.rpow_add hβpos]; congr 1; ring
        rw [hp']
        field_simp [hc_e.ne', ha0.ne', (Real.rpow_pos_of_pos hβpos _).ne']
      calc μ / e ≤ Kμ * a ^ 3 * (y.β s) ^ (-1 / ν) / (c_e * a * (y.β s) ^ (-pExp ρ)) := h1
        _ = (Kμ / c_e) * a ^ 2 * (y.β s) ^ (-(1 / ν - pExp ρ)) := h2
        _ ≤ (Kμ / c_e) * A3.eval a * (y.β s) ^ (-(1 / ν - pExp ρ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2_le (by positivity))
              (Real.rpow_nonneg hβpos.le _)
    have hbd := hβ_μe (y.β s) hβs_μe
    rw [PosPoly.eval_mul] at hbd
    rw [← div_le_iff₀ he0, mul_div_assoc]
    calc N_b.eval a * (μ / e)
        ≤ N_b.eval a * ((Kμ / c_e) * A3.eval a * (y.β s) ^ (-(1 / ν - pExp ρ))) :=
          mul_le_mul_of_nonneg_left hμe (N_b.eval_nonneg ha0.le)
      _ = (Kμ / c_e) * (N_b.eval a * A3.eval a * (y.β s) ^ (-(1 / ν - pExp ρ))) := by ring
      _ ≤ (Kμ / c_e) * ((pExp ρ - 1) * c_e / (12 * Kμ)) := mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = (pExp ρ - 1) / 12 := by field_simp [hc_e.ne', hKμ.ne']
  have hμP_sm : N_b.eval a * μ * P ≤ (pExp ρ - 1) / 12 := by
    have hbd := hβ_μP (y.β s) hβs_μP
    rw [PosPoly.eval_mul] at hbd
    have hrp : (y.β s) ^ (1 - 1 / ν) = (y.β s) ^ (-(1 / ν - 1)) := by congr 1; ring
    rw [hrp] at hμP
    calc N_b.eval a * μ * P = N_b.eval a * (μ * P) := by ring
      _ ≤ N_b.eval a * (Kμ * A3.eval a * (y.β s) ^ (-(1 / ν - 1))) :=
          mul_le_mul_of_nonneg_left (hμP.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ha3_le hKμ.le) (Real.rpow_nonneg hβpos.le _))) (N_b.eval_nonneg ha0.le)
      _ = Kμ * (N_b.eval a * A3.eval a * (y.β s) ^ (-(1 / ν - 1))) := by ring
      _ ≤ Kμ * ((pExp ρ - 1) / (12 * Kμ)) := mul_le_mul_of_nonneg_left hbd hKμ.le
      _ = (pExp ρ - 1) / 12 := by field_simp [hKμ.ne']
  have hbco_ge : 3 / 4 * (pExp ρ - 1) * e ≤ bco :=
    amp_bracket he0.le (mul_nonneg hA0.le hμ0.le) hlam_bd hgam_bd herr_bd hCerr_sm hμe_sm hμP_sm
  let Kval : ℝ := Na.eval a * sp.Ps.recip a + ϑa (y.β s) * sp.frakC a
  have hG_bd : |G| ≤ e * Kval := by
    unfold G; rw [abs_div, abs_of_pos hPΔ0, div_le_iff₀ hPΔ0]
    exact hFamp_bd.trans_eq (by change e * P * Δ * Kval = e * Kval * (P * Δ); ring)
  have hY_abs : |Y s| = sp.Pamp.recip a := by
    have hPΔ_eq : PΔ s = P * Δ := rfl
    have hqa_eq : qa s = ys.modeQ PF ρ χ F T hβs .amp := by simp only [qa, hβs, ↓reduceDIte]; rfl
    have hqamp_eq' : |ys.modeQ PF ρ χ F T hβs .amp| = sp.Pamp.recip a * P * Δ := hqamp_eq
    unfold Y; rw [hqa_eq, hPΔ_eq, abs_div, abs_of_pos hPΔ0, hqamp_eq']
    field_simp [hPΔ0.ne']
  have hK_sm : Kval ≤ 1 / 4 * (pExp ρ - 1) * sp.Pamp.recip a := by
    have h1 := hNa_hyp a (by linarith)
    have h2 : ϑa (y.β s) * sp.frakC a ≤ (pExp ρ - 1) / 8 * sp.Pamp.recip a := by
      have hpa := hβ_pamp (y.β s) hβs_pamp
      rw [PosPoly.eval_mul, frakCPoly_eval] at hpa
      have hPamp0 : 0 < sp.Pamp.eval a := sp.Pamp.eval_pos ha0.le
      unfold PosPoly.recip ϑa
      rw [← div_eq_mul_inv, le_div_iff₀ hPamp0]
      linarith
    simp only [Kval]; linarith
  have hout := (amp_outgoing he0.le hp1.le rfl hbco_ge hG_bd hY_abs hK_sm).2
  -- Square `Y` on `Ici s`: `HasDerivWithinAt (fun t => Y t ^ 2) (2 * (Y s * (bco * Y s + G))) (Ici s) s`
  have hY2_deriv : HasDerivWithinAt (fun t => Y t ^ 2) (2 * (Y s * (bco * Y s + G))) (Ici s) s :=
    (hY_Ici.pow 2).congr_deriv (by norm_num; ring)
  have hfn_eq : (fun t => if ht : βmin ≤ y.β t then
      ((y.state t).modeQ PF ρ χ F T ht .amp /
        ((y.state t).P ν * deltaScale M₀ ρ ((y.state t).a ν) (y.β t))) ^ 2 else 0) =
      fun t => Y t ^ 2 := by
    funext t; unfold Y qa PΔ
    by_cases ht : βmin ≤ y.β t <;> simp [ht]
  rw [hfn_eq]
  have hYs_eq : Y s = ys.modeQ PF ρ χ F T hβs .amp / (P * Δ) := by
    unfold Y qa PΔ; simp only [hβs, ↓reduceDIte]; rfl
  have hpos_d : 0 < (pExp ρ - 1) / 2 * e * (ys.modeQ PF ρ χ F T hβs .amp / (P * Δ)) ^ 2 := by
    have hY2_pos : 0 < (ys.modeQ PF ρ χ F T hβs .amp / (P * Δ)) ^ 2 := by
      rw [← hYs_eq, ← sq_abs, hY_abs]
      exact sq_pos_of_pos (inv_pos.mpr (sp.Pamp.eval_pos ha0.le))
    have : 0 < pExp ρ - 1 := sub_pos.mpr hp1
    positivity
  refine ⟨2 * (Y s * (bco * Y s + G)), ?_, ?_, hY2_deriv⟩
  · change 2 * (Y s * (bco * Y s + G)) ≥ (pExp ρ - 1) / 2 * e * (ys.modeQ PF ρ χ F T hβs .amp / (P * Δ)) ^ 2
    rw [← hYs_eq]; linarith
  · rw [← hYs_eq] at hpos_d; linarith



/-- **B1 Headline (Theorem A target): Proposition `uc8:amp` (`uc8_amp_statement' Φ.PF ρ C χ`,
paper line 28075)**, unconditional for every `Φ : FinalData ν wPin` (zero `Need.*` hypotheses). -/
theorem uc8_amp_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    uc8_amp_statement' Φ.PF ρ C χ :=
  uc8_amp_final_of Φ.PF ρ C χ
    (ThermoBlowup.Dyn.VI.cutresv6_identity_proved ν ρ C.R χ)
    (K.frozenallv4_five_final Φ)
    (M.centralgraphv4_rows_final_proved Φ)
    (S.uc8_pairings_PF_final Φ C)

end AmpModeFinal

end ThermoBlowup.Dyn.Final.B
