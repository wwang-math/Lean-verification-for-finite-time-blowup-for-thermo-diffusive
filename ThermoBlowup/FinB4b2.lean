/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track B (Part 4b2): Fast-Forcing Half of `uc8:forcing` (`uc8_forcing_fast_core`)

Split from `FinB4b1.lean` (`uc8_forcing_frame_core`) so every module compiles fast with peak
RSS well below 5.5 GiB.
-/
import ThermoBlowup.FinB4b0

open Real Set Filter Topology MeasureTheory Complex Metric
open scoped ContDiff
open ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIB ThermoBlowup.Dyn.Final
open ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.Final.B

section ForcingFastFinal

set_option maxHeartbeats 2500000 in
/-- **#49 Proposition `uc8:forcing` (`DynStmtR5.uc8_forcing_statement'`, paper line 27774)**
chaining `uc8_pinned_of`, `uc8_E3frame_of_continuous`, `uc8_fast_of_continuous`,
`fimiv7_residues_statement'`, `fimiv7_P32_statement'`, `filteredprepv6_pinned_statement'`,
`burnDensity_xNorm_single`, `nonlinComm_x2_small`, `R_norms_in_sharpTube`, and the literal
Parts III–IV `Need.*` predicates. -/
theorem uc8_forcing_fast_core {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hres : ∀ C', fimiv7_residues_final_statement PF C')
    (hP32 : fimiv7_P32_statement' PF ρ C χ)
    (hpin6 : filteredprepv6_pinned_statement' PF C)
    (hfive : Need.frozenallv4_five PF)
    (hE3_cont : 2 / 3 ≤ ν → ν < 1 →
      ∀ (Np : PosPoly) (ch Cf cf ηh Htarget : ℝ), 0 < ch → 0 < Cf → 0 < cf → 0 ≤ Htarget →
        ∃ Kstar : ℝ, 0 < Kstar ∧
          ∀ (C' : CutsData), C'.H ≤ Htarget → Kstar ≤ C'.Kin →
            ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
              ∀ β (hβ : βmin ≤ β), βstar ≤ β →
                ProfileHypH1_H9 ν β C' Np ch Cf cf ηh →
                let a := refA ν β; let P := refP ν β
                let D := PF.coupled β hβ; let S := PF.five β hβ
                QualHypQ'_cont D →
                ∀ j ∈ frameModes, QualHypQ S j →
                  ∀ (Ru Rv : ℝ → ℝ),
                    Continuous Ru → Continuous Rv → PolyGrowth Ru → PolyGrowth Rv →
                    IsPrepFinite P C'.Jsp C'.Kin Ru Rv →
                    let RX : H2Space a :=
                      (R10.toLpOU a (fun x => (Ru x : ℂ)), R10.toLpOU a (fun x => (Rv x : ℂ)))
                    S.projCentral RX = 0 →
                    let nPhi := S.augYNormWithDeriv C'.M (S.PhiAug j)
                      (((S.eig j * S.kMode j : ℝ) : ℂ))
                    nPhi * |modeLdotSjR PF β hβ j Ru Rv| ≤
                      N.eval a * frameVarpi ν β (S.eig j) Np *
                        (x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) +
                          prepFnNorm a P C'.H C'.Jsp C'.Kin Ru Rv / √P))
    (hfast_cont : 2 / 3 ≤ ν → ν < 1 →
      ∀ (Np : PosPoly) (ch Cf cf ηh : ℝ), 0 < ch → 0 < Cf → 0 < cf →
        ∃ (C0 : ℝ) (N : PosPoly) (βstar : ℝ), 0 < C0 ∧ βmin ≤ βstar ∧
          ∀ β (hβ : βmin ≤ β), βstar ≤ β →
            ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
            let a := refA ν β; let P := refP ν β
            let D := PF.coupled β hβ; let S := PF.five β hβ
            QualHypQ'_cont D →
            ‖S.psi .fast‖ ≤ C0 ∧
            ‖S.reducedRes .fast‖ ≤ C0 * P ^ (-2 : ℝ) ∧
            S.augYNormWithDeriv C.M (S.PhiAug .fast)
                (((S.eig .fast * S.kMode .fast : ℝ) : ℂ)) ≤ N.eval a * P ∧
            |modeGamma PF β .fast| ≤ N.eval a ∧
            ∀ (Ru Rv : ℝ → ℝ),
              Continuous Ru → Continuous Rv → PolyGrowth Ru → PolyGrowth Rv →
              |modeLdotSjR PF β hβ .fast Ru Rv| ≤
                N.eval a * x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x))
    (hFaF0_sm : 2 / 3 ≤ ν → ν < 1 →
      ∃ βfast : ℝ, βmin ≤ βfast ∧
        ∀ β (_hβ : βmin ≤ β), βfast ≤ β →
          ContDiff ℝ ∞ (refFaU ν β) ∧ ContDiff ℝ ∞ (refFaV ν β) ∧ ContDiff ℝ ∞ (refF0U ν β))
    (hpair : Need.uc8_pairings_PF PF C)
    (hprof : Need.profile_H1_H9_Q PF)
    (hrows_id_part : 2 / 3 < ν → ν < 1 →
      ∃ βrows : ℝ, βmin ≤ βrows ∧
        ∀ β (hβ : βmin ≤ β), βrows ≤ β →
          (∀ j ∈ frameModes, uc8Kappa PF β hβ j = -modeGamma PF β j) ∧
          (∀ i ∈ centralModes, ∀ u v : ℝ → ℝ,
            ((PF.five β hβ).psi i (R10.toLpOU (refA ν β) (fun x => (u x : ℂ)),
              R10.toLpOU (refA ν β) (fun x => (v x : ℂ)))).im = 0))
    (hrowsC_part : 2 / 3 < ν → ν < 1 →
      ∃ (N : PosPoly) (βC : ℝ), βmin ≤ βC ∧
        ∀ β (hβ : βmin ≤ β), βC ≤ β →
          let a := refA ν β; let P := refP ν β; let S := PF.five β hβ
          (∀ i ∈ centralModes,
            MemLp (fun x => (phiDotU PF β i x : ℂ)) 2 (ouMeasure a) ∧
            MemLp (fun x => (phiDotV PF β i x : ℂ)) 2 (ouMeasure a) ∧
            Measurable (projPhiDotU PF β hβ i) ∧ Measurable (projPhiDotV PF β hβ i) ∧
            IsPrepFinite P C.Jsp C.Kout (projPhiDotU PF β hβ i) (projPhiDotV PF β hβ i) ∧
            prepFnNorm a P C.H C.Jsp C.Kout (projPhiDotU PF β hβ i) (projPhiDotV PF β hβ i) ≤
              N.eval a * √P ∧
            x2Norm a (phiDotU PF β i) (phiDotV PF β i) ≤ N.eval a ∧
            Measurable (S.chiU i) ∧
            IsPrepFinite P C.Jsp C.Kout (S.chiU i) (fun _ => 0) ∧
            prepFnNorm a P C.H C.Jsp C.Kout (S.chiU i) (fun _ => 0) ≤ N.eval a * √P ∧
            Measurable (dilOp (S.chiU i)) ∧ Measurable (dilOp (S.chiV i)) ∧
            ContDiff ℝ ∞ (S.phiU i) ∧ ContDiff ℝ ∞ (S.phiV i) ∧
            (∀ x ≥ 0, |S.phiU i x| + |S.phiV i x| ≤ N.eval a * P * (1 + x) ^ 2)) ∧
          Measurable (refSdotU ν β) ∧ Measurable (refSdotV ν β) ∧
          Measurable (refFaDotU ν β) ∧ Measurable (refFaDotV ν β) ∧
          IsPrepFinite P C.Jsp C.Kout (refFaDotU ν β) (refFaDotV ν β) ∧
          prepFnNorm a P C.H C.Jsp C.Kout (refFaDotU ν β) (refFaDotV ν β) ≤ N.eval a * P ^ 2 ∧
          (∀ j ∈ frameModes, |S.psiFn j (refFaU ν β) (refFaV ν β)| ≤ N.eval a)) :
    2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
    ∀ (M₀ Ng Nδ Nn Np : PosPoly) (Cstar S0 Ccap H' : ℝ) (sp : SharpTubeParams),
      0 < Cstar → 4 ≤ S0 → 0 < Ccap → 2 ≤ H' →
      ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
        ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s s₁ : ℝ),
          ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
          ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
          s₀ ≤ s → s ≤ s₁ → βstar ≤ y.β s₀ →
          (∀ t ∈ Icc s₀ s, (Np.eval (refA ν (y.β t)))⁻¹ ≤ refP ν (y.β t) * gw (refA ν (y.β t)) 1) →
          ChartGaugeH1On ν ρ C.Kminus C.Kplus M₀ Ng y (Icc s₀ s₁) s₀ s →
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s →
          CutResSmallOn ν ρ C χ H' F T y (Icc s₀ s₁) s₀ s →
          ExactGaugeH3On PF ρ χ F T y (Icc s₀ s₁) s₀ s →
          SharpTubeOn PF ρ C χ M₀ sp F T y (Icc s₀ s₁) s₀ s →
          ∀ hβ : βmin ≤ y.β s,
            let ys := y.state s
            let a := ys.a ν; let P := ys.P ν; let e := ys.speedE ν ρ
            let μ := ys.mu ν; let B := ys.B ρ
            let Δ := deltaScale M₀ ρ a (y.β s); let calS := ambientS P Δ
            let θf := N.eval a * (Δ + (B * Δ)⁻¹ + (e + μ) / Δ + e + e * calS / (P * Δ))
            |uc8ForcingFast PF ρ χ F T y (Icc s₀ s₁) s hβ| ≤ θf * sp.frakC a * P * Δ := by
  intro hν23 hν1 hρ hpν hχ M₀ Ng Nδ Nn Np Cstar S0 Ccap H' sp hCs hS0 hCc hH'
  have hν23le : 2 / 3 ≤ ν := hν23.le
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  have hν0 : 0 < ν := by linarith only [hν23]
  have hp1 : 1 < pExp ρ := pExp_gt_one hρ
  obtain ⟨Np₀, ch₀, Cf₀, cf₀, ηh₀, hch₀, hCf₀, hcf₀, hNp₀_c0, hprof_C⟩ := hprof hν23le hν1
  obtain ⟨Kpin, _, hpin_K⟩ := uc8_pinned_of PF hfive hν23le hν1 Np₀ ch₀ Cf₀ cf₀ ηh₀ C.H hch₀ hCf₀ hcf₀ (by linarith only [C.hH])
  obtain ⟨KE3, _, hE3_K⟩ := hE3_cont hν23le hν1 Np₀ ch₀ Cf₀ cf₀ ηh₀ C.H hch₀ hCf₀ hcf₀ (by linarith only [C.hH])
  let C_pin : CutsData := enlargeCuts C Kpin
  let C_E3 : CutsData := enlargeCuts C KE3
  obtain ⟨Npin, βpin, _, hpin_all⟩ := hpin_K C_pin le_rfl (enlargeCuts_Kin_ge_star C Kpin)
  obtain ⟨NE3, βE3, _, hE3_all⟩ := hE3_K C_E3 le_rfl (enlargeCuts_Kin_ge_star C KE3)
  obtain ⟨C0, Nfast, βfast_u, hC0, _, hfast_u_all⟩ := hfast_cont hν23le hν1 Np₀ ch₀ Cf₀ cf₀ ηh₀ hch₀ hCf₀ hcf₀
  obtain ⟨Nres, βres, _, hres_all⟩ := hres C
  obtain ⟨Nprof, βprof32, _, hP32_prof, _⟩ := hP32 hχ
  obtain ⟨Npin6, βpin6, _, hpin6_q⟩ := hpin6
  obtain ⟨Npin60, hpin6_0⟩ := hpin6_q 0
  obtain ⟨Nburn, βburn, _, hburn_all⟩ := burnDensity_xNorm_single (C := C) hν12 hν1 hρ hpν hχ
    M₀ Ng Nδ Nn Cstar S0 Ccap hCs hS0 hCc
  obtain ⟨βcomm, _, hcomm_all⟩ := nonlinComm_x2_small (C := C) hν12 hν1 hρ hpν hχ
    M₀ Ng Nδ Nn Cstar S0 Ccap H' hCs hS0 hCc (by linarith only [hH'])
  obtain ⟨βRn, _, hRn_all⟩ := R_norms_in_sharpTube PF C χ hν23 hν1 hρ hpν M₀ sp
  obtain ⟨βprofC, _, hprofC_all⟩ := hprof_C C
  obtain ⟨βprofCp, _, hprofCp_all⟩ := hprof_C C_pin
  obtain ⟨βprofCe, _, hprofCe_all⟩ := hprof_C C_E3
  obtain ⟨βrows, _, hrows_id⟩ := hrows_id_part hν23 hν1
  obtain ⟨Nrows, βrowsC, _, hrowsC_all⟩ := hrowsC_part hν23 hν1
  obtain ⟨Npair, βpair, _, hpair_all⟩ := hpair hν23 hν1
  obtain ⟨_, _, _, βfive, _, _, _, hfive_all⟩ := hfive
  obtain ⟨βfast, _, hfast_all⟩ := hFaF0_sm hν23le hν1
  obtain ⟨Cy, βyh, hCy, _, hyh_all⟩ := yh_xNorm_le hν12 hν1
  obtain ⟨βreg, _, hreg_all⟩ := profile_baseline_large hν12 hν1
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  obtain ⟨βst, hst⟩ := steady_profile_family canonColdFamily
  obtain ⟨βc, hcold⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨_, _, _, βsp, _, hsp_all⟩ := chart_speed_bounds_explicit hν12 hν1 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  -- Smallness thresholds: `Ng * Δ ≤ 1/4`, `Δ ≤ 1`, `B ≤ P^2` (via `B ≤ cBhi * β^p ≤ P^2` since `p < 2`), `P^{-2} ≤ B⁻¹`
  have hρ0 : (0 : ℝ) < ρ := by positivity
  let cBhi : ℝ := ((ρ : ℝ) * (C.Kminus / 2)) ^ (-pExp ρ)
  have hcBhi_pos : 0 < cBhi := by unfold cBhi; have := C.hKminus_pos; positivity
  have h2mp : 0 < 2 - pExp ρ := by
    have hνinv : ν⁻¹ < 3 / 2 := by rw [inv_lt_comm₀ hν0 (by norm_num)]; linarith only [hν23]
    linarith only [hpν, hνinv]
  obtain ⟨β_B, hβ_B⟩ := eventually_poly_rpow_neg_le hν12 hν1 h2mp (inv_pos.mpr hcBhi_pos) (PosPoly.const 1 one_pos)
  obtain ⟨β_Δ, hβ_Δ⟩ := eventually_poly_rpow_neg_le hν12 hν1 (sub_pos.mpr hp1) (by norm_num : (0 : ℝ) < 1 / 4)
    (PosPoly.mul (PosPoly.add Ng (PosPoly.const 1 one_pos)) M₀)
  let C_q : ℝ := (sp.Ps.coeff 0)⁻¹ + (sp.Pamp.coeff 0)⁻¹
  have hCq_pos : 0 < C_q := add_pos (inv_pos.mpr sp.Ps.pos_zero) (inv_pos.mpr sp.Pamp.pos_zero)
  -- Dominating polynomial `N` (absorbing `Np₀ ^ 2` for `frameVarpi_le_of_H1`!)
  -- Keep `B_dom, K_dom, Ktot` opaque so `B_dom ^ 5` never expands in `whnf`/`ring`!
  obtain ⟨B_dom, hB_dom_eq⟩ : ∃ B : ℝ, B = 1 + C0 + Cy + C_q + Nres.eval 1 + Nburn.eval 1 + Nprof.eval 1 +
      Npin6.eval 1 + Npin60.eval 1 + Npin.eval 1 + NE3.eval 1 + Nfast.eval 1 +
      Nrows.eval 1 + Npair.eval 1 + Ng.eval 1 := ⟨_, rfl⟩
  let D_dom : ℕ := 2 * (Nres.deg + Nburn.deg + Nprof.deg + Npin6.deg + Npin60.deg +
    Npin.deg + NE3.deg + Nfast.deg + Nrows.deg + Npair.deg + Ng.deg + 4)
  obtain ⟨K_dom, hK_dom_eq⟩ : ∃ K : ℝ, K = 200 * B_dom ^ 5 := ⟨_, rfl⟩
  have hB_dom_pos : 0 < B_dom := by
    have h1 := Nres.eval_pos zero_le_one; have h2 := Nburn.eval_pos zero_le_one
    have h3 := Nprof.eval_pos zero_le_one; have h4 := Npin6.eval_pos zero_le_one
    have h5 := Npin60.eval_pos zero_le_one; have h6 := Npin.eval_pos zero_le_one
    have h7 := NE3.eval_pos zero_le_one; have h8 := Nfast.eval_pos zero_le_one
    have h9 := Nrows.eval_pos zero_le_one; have h10 := Npair.eval_pos zero_le_one
    have h11 := Ng.eval_pos zero_le_one
    rw [hB_dom_eq]; positivity
  have hK_dom_pos : 0 < K_dom := by rw [hK_dom_eq]; positivity
  let Dtot : ℕ := D_dom + 2 * Np₀.deg
  obtain ⟨Ktot, hKtot_eq⟩ : ∃ K : ℝ, K = K_dom * (Np₀.eval 1) ^ 2 + K_dom := ⟨_, rfl⟩
  have hKtot_pos : 0 < Ktot := by rw [hKtot_eq]; have := Np₀.eval_pos zero_le_one; positivity
  let N : PosPoly := polyDom Ktot hKtot_pos Dtot
  let βstar : ℝ := max (max (max (max (max βmin βpin) (max βE3 βfast_u))
      (max (max βres βprof32) (max βpin6 βburn)))
    (max (max (max βcomm βRn) (max βprofC βprofCp))
      (max (max βprofCe βrows) (max βrowsC βpair))))
    (max (max (max (max βfive βfast) (max βyh βreg))
      (max (max βsc βst) (max βsp β_B)))
      (max β_Δ (max βc (Real.exp 10))))
  have hβstar_min : βmin ≤ βstar :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_max_left _ _))))
  refine ⟨N, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ s s₁ hCtx hF₀ hT₀ hs₀ hs₁ hβ₀ hNp_H1 hH1 hH2 hCut hH3 hST hβ => ?_⟩
  -- Monotonicity of `y.β` along `[s₀, s]` from `ChartGaugeH1On`
  have hβ_mono : MonotoneOn y.β (Icc s₀ s) := beta_monoOn_of_chartGaugeH1 hCtx hs₁ hH1
  have hβs_star : βstar ≤ y.β s := hβ₀.trans (hβ_mono ⟨le_rfl, hs₀⟩ ⟨hs₀, le_rfl⟩ hs₀)
  have hs_cc : s ∈ Icc s₀ s₁ := ⟨hs₀, hs₁⟩
  have hs_s : s ∈ Icc s₀ s := ⟨hs₀, le_rfl⟩
  -- Extract individual thresholds at `y.β s`
  have hbL := le_trans (le_max_left _ _) hβs_star
  have hbR := le_trans (le_max_right _ _) hβs_star
  have hβs_pin : βpin ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hbL
  have hβs_E3 : βE3 ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hbL
  have hβs_fu : βfast_u ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hbL
  have hβs_res : βres ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hbL
  have hβs_p32 : βprof32 ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hbL
  have hβs_pin6 : βpin6 ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hbL
  have hβs_burn : βburn ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hbL
  have hβs_comm : βcomm ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) |>.trans hbL
  have hβs_Rn : βRn ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) |>.trans hbL
  have hβs_pC : βprofC ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) |>.trans hbL
  have hβs_pCp : βprofCp ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) |>.trans hbL
  have hβs_pCe : βprofCe ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans hbL
  have hβs_rows : βrows ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans hbL
  have hβs_rowsC : βrowsC ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans hbL
  have hβs_pair : βpair ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans hbL
  have hβs_five : βfive ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hbR
  have hβs_fast : βfast ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hbR
  have hβs_yh : βyh ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hbR
  have hβs_reg : βreg ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hbR
  have hβs_sc : βsc ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hbR
  have hβs_st : βst ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hbR
  have hβs_sp : βsp ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hbR
  have hβs_B : β_B ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hbR
  have hβs_Δ : β_Δ ≤ y.β s := le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hbR
  have hβs_c : βc ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) |>.trans hbR
  have hβs_e10 : Real.exp 10 ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) |>.trans hbR
  set ys := y.state s
  set β := y.β s
  set a := refA ν β
  set P := refP ν β
  set e := ys.speedE ν ρ
  set μ := refMu ν β
  set ε := ys.eps ν ρ
  set B := ys.B ρ
  set Δ := deltaScale M₀ ρ a β
  set calS := ambientS P Δ
  set Δb := deltaFlat ρ P Δ
  set Ds := PF.coupled β hβ
  set Ss := PF.five β hβ
  set c := y.cVelOn ν (Icc s₀ s₁) s
  set hs_d := derivWithin y.h (Icc s₀ s₁) s
  set Ru := ys.remRu PF ρ χ F T hβ
  set Rv := ys.remRv PF ρ χ F T hβ
  set Wu := ys.filtWu PF ρ χ F T hβ
  set Wv := ys.filtWv PF ρ χ F T hβ
  set Vu := ys.cutVu ν ρ χ F
  set Vv := ys.cutVv ν ρ χ T
  have hreg_s := hreg_all β hβs_reg
  have hsc_s := hsc_all β hβs_sc
  have ha5 : 50000 ≤ a := hreg_s.1
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP8 : 10 ^ 8 ≤ P := hreg_s.2.1
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP8]
  have hsqP0 : 0 < √P := Real.sqrt_pos.mpr hP0
  have hP_div_sqP : P / √P = √P := by rw [div_eq_iff hsqP0.ne', Real.mul_self_sqrt hP0.le]
  have hsqP1 : 1 ≤ √P := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hP1
  have hsqP_le_P : √P ≤ P := by rw [Real.sqrt_le_left hP0.le]; nlinarith only [hP8]
  have hβpos : 0 < β := lt_trans zero_lt_one (hCtx.β_gt_one s hs_cc)
  have hβP : β ≤ P := hreg_s.2.2.1
  have hμ0 : 0 < μ := hreg_s.2.2.2.2.2.2.1
  have hμ1 : μ ≤ a / 4 := hreg_s.2.2.2.2.2.2.2.1
  have hlogP10 : 10 ≤ Real.log P := by
    have h1 : 10 ≤ Real.log β := by rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos _) hβs_e10
    have h2 : Real.log β ≤ Real.log P := Real.log_le_log hβpos hreg_s.2.2.1
    linarith only [h1, h2]
  have hΔpos : 0 < Δ := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβpos _)
  have hcalS_pos : 0 < calS := by unfold calS ambientS; positivity
  -- Chart gauge, speed bounds, `Δ ≤ 1/4`, `|h| ≤ 1/4`, `ε ≤ e + 2 μ`, `B ≤ P^2`
  have hH1_s := hH1 s hs_s
  have he_nn : 0 ≤ e := hH1_s.2.2.1
  have hbhc : |ys.b| + |y.h s| + |c| ≤ Ng.eval a * Δ := hH1_s.2.2.2.2
  have hb_bd : |ys.b| ≤ Ng.eval a * Δ := by linarith only [hbhc, abs_nonneg (y.h s), abs_nonneg c]
  have hc_bd : |c| ≤ Ng.eval a * Δ := by linarith only [hbhc, abs_nonneg ys.b, abs_nonneg (y.h s)]
  have hhs_bd : |hs_d| ≤ (2 * a + 1) * Ng.eval a * Δ := by
    have heq : hs_d = 2 * a * ys.b - c := by
      unfold c ChartTraj.cVelOn hs_d
      have ha_eq : a = refA ν (y.β s) := rfl
      rw [ha_eq]; ring
    rw [heq]
    calc |2 * a * ys.b - c| ≤ |2 * a * ys.b| + |c| := abs_sub _ _
      _ = 2 * a * |ys.b| + |c| := by rw [abs_mul, abs_of_pos (show 0 < 2 * a by positivity)]
      _ ≤ 2 * a * (Ng.eval a * Δ) + Ng.eval a * Δ := add_le_add (mul_le_mul_of_nonneg_left hb_bd (by positivity)) hc_bd
      _ = (2 * a + 1) * Ng.eval a * Δ := by ring
  have hNgΔ : (Ng.eval a + 1) * Δ ≤ 1 / 4 := by
    have h1 := hβ_Δ β hβs_Δ
    rw [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, mul_assoc] at h1
    have hrp : β ^ (-(pExp ρ - 1)) = β ^ (1 - pExp ρ) := by congr 1; ring
    rw [hrp] at h1
    exact h1
  have hΔ_le1 : Δ ≤ 1 := by
    have h1 : Δ ≤ (Ng.eval a + 1) * Δ := le_mul_of_one_le_left hΔpos.le (by linarith only [Ng.eval_nonneg ha0.le])
    linarith only [h1, hNgΔ]
  have hh_le1 : |y.h s| ≤ 1 := by
    have h1 : |y.h s| ≤ Ng.eval a * Δ := by linarith only [hbhc, abs_nonneg ys.b, abs_nonneg c]
    have h2 : Ng.eval a * Δ ≤ (Ng.eval a + 1) * Δ := mul_le_mul_of_nonneg_right (by linarith only []) hΔpos.le
    linarith only [h1, h2, hNgΔ]
  have hsp_s := hsp_all y (Icc s₀ s₁) s₀ s hH1 s hs_s hβs_sp
  have hBpos : 0 < B := lt_of_lt_of_le (by
    have hKm : 0 < C.Kminus := C.hKminus_pos
    have hKp : 0 < C.Kplus := lt_of_lt_of_le hKm C.hKmp
    exact Real.rpow_pos_of_pos (div_pos hβpos (mul_pos hρ0 hKp)) _) hsp_s.2.2.2.1
  have hε_nn : 0 ≤ ε := by
    unfold ε ChartState.eps; exact add_nonneg he_nn (mul_nonneg (Real.exp_pos _).le hμ0.le)
  have hε_le : ε ≤ 2 * (e + μ) := by
    have hA2 : ys.A ≤ 2 := hsp_s.2.2.1
    change e + ys.A * μ ≤ 2 * (e + μ)
    nlinarith only [hA2, he_nn, hμ0]
  have hB_le_P2 : B ≤ P ^ 2 := by
    have hBhi : B ≤ cBhi * β ^ pExp ρ := by
      have h1 := hsp_s.2.2.2.2.1
      refine h1.trans (le_of_eq ?_)
      rw [div_eq_mul_inv, Real.mul_rpow hβpos.le (by have := C.hKminus_pos; positivity),
        Real.inv_rpow (by have := C.hKminus_pos; positivity), ← Real.rpow_neg (by have := C.hKminus_pos; positivity),
        mul_comm]
    have h2 := hβ_B β hβs_B
    rw [PosPoly.eval_const, one_mul] at h2
    have h3 : cBhi * β ^ pExp ρ ≤ β ^ (2 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hβpos.le 2)
      rw [← Real.rpow_add hβpos, show -(2 - pExp ρ) + 2 = pExp ρ by ring] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left hmul hcBhi_pos.le
      have hcancel : cBhi * (cBhi⁻¹ * β ^ (2 : ℝ)) = β ^ (2 : ℝ) := by field_simp [hcBhi_pos.ne']
      linarith only [hmul2, hcancel]
    have hβ2_P2 : β ^ (2 : ℝ) ≤ P ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ hβpos.le hβP 2
    exact hBhi.trans (h3.trans hβ2_P2)
  have hP2_le_Binv : P ^ (-2 : ℝ) ≤ B⁻¹ := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hP0.le, Real.rpow_natCast]
    exact inv_anti₀ hBpos hB_le_P2
  -- SharpTube bounds at `s`, `sp.frakC a ≥ 1`, `C_q` bounds on `|q_s|, |q_amp|`
  have hst_s := hST s hs_s hβ
  dsimp only [ChartState.a, ChartState.P, ChartState.mu, ChartTraj.state] at hst_s
  have hT3_s : ∀ x ≥ 0, |Wu x| + |Wv x| + |Ru x| + |Rv x| ≤ sp.CP.eval a * P * Δ * (1 + x) ^ 2 :=
    hst_s.2.2.2.1
  have hfrakC1 : 1 ≤ sp.frakC a := one_le_frakC sp ha0.le
  have hCD_le : sp.CD.eval a ≤ sp.frakC a := by
    unfold SharpTubeParams.frakC
    have h1 := sp.CP.eval_nonneg ha0.le; have h2 := sp.CG.eval_nonneg ha0.le
    have h3 := sp.K1.eval_nonneg ha0.le; have h4 := sp.Xstar.eval_nonneg ha0.le
    have h5 := sp.CD.eval_nonneg ha0.le; have h6 := sp.CZ.eval_nonneg ha0.le
    have h7 := sp.K.eval_nonneg ha0.le
    nlinarith only [h1, h2, h3, h4, h5, h6, h7]
  have hCP_le : sp.CP.eval a ≤ sp.frakC a := by
    unfold SharpTubeParams.frakC
    have h2 := sp.CG.eval_nonneg ha0.le; have h3 := sp.K1.eval_nonneg ha0.le
    have h4 := sp.Xstar.eval_nonneg ha0.le; have h5 : 0 ≤ (1 + sp.CD.eval a + sp.CZ.eval a + sp.K.eval a + 1) ^ 2 := sq_nonneg _
    linarith only [h2, h3, h4, h5]
  have hK_le : sp.K.eval a ≤ sp.frakC a := by
    unfold SharpTubeParams.frakC
    have h1 := sp.CP.eval_nonneg ha0.le; have h2 := sp.CG.eval_nonneg ha0.le
    have h3 := sp.K1.eval_nonneg ha0.le; have h4 := sp.Xstar.eval_nonneg ha0.le
    have h5 := sp.CD.eval_nonneg ha0.le; have h6 := sp.CZ.eval_nonneg ha0.le
    have h7 := sp.K.eval_nonneg ha0.le
    nlinarith only [h1, h2, h3, h4, h5, h6, h7]
  have hXstar_le : sp.Xstar.eval a ≤ sp.frakC a := Xstar_le_frakC sp ha0.le
  have hq_bd : |ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp| ≤ C_q * P * Δ := by
    have hqw : |ys.modeQ PF ρ χ F T hβ .weak| ≤ (sp.Ps.coeff 0)⁻¹ * P * Δ := by
      refine hst_s.2.2.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hP0.le) hΔpos.le)
      unfold PosPoly.recip
      apply inv_anti₀ sp.Ps.pos_zero
      unfold PosPoly.eval
      have h0 : 0 ∈ Finset.range (sp.Ps.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => sp.Ps.coeff k * a ^ k)
        (fun k _ => mul_nonneg (sp.Ps.nonneg k) (pow_nonneg ha0.le k)) h0
    have hqa : |ys.modeQ PF ρ χ F T hβ .amp| ≤ (sp.Pamp.coeff 0)⁻¹ * P * Δ := by
      refine hst_s.2.2.2.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hP0.le) hΔpos.le)
      unfold PosPoly.recip
      apply inv_anti₀ sp.Pamp.pos_zero
      unfold PosPoly.eval
      have h0 : 0 ∈ Finset.range (sp.Pamp.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => sp.Pamp.coeff k * a ^ k)
        (fun k _ => mul_nonneg (sp.Pamp.nonneg k) (pow_nonneg ha0.le k)) h0
    unfold C_q; linarith only [hqw, hqa]
  have hcalS_le : calS ≤ 2 * P * Δ := by
    unfold calS ambientS
    have h1 : Δ ≤ P * Δ := le_mul_of_one_le_left hΔpos.le hP1
    have h2 : P * Δ ^ 2 ≤ P * Δ := by
      have := mul_le_mul_of_nonneg_left hΔ_le1 hΔpos.le
      rw [mul_one, ← sq] at this
      exact mul_le_mul_of_nonneg_left this hP0.le
    linarith only [h1, h2]
  -- Gather static/single-time analytic results at `s`
  have hSP := hst β hβs_st ν ⟨hν12, hν1.le⟩
  obtain ⟨hZu_c1, hZv_c1, hdVu_meas, hdVv_meas, hVu_m, hVv_m, hdVu_m, hdVv_m, hdiffU_m, hdiffV_m⟩ :=
    cut_fields_c1_memLp (C := C) hν0 hχ hCtx hF₀ hT₀ hs_cc hSP ha0
  have hH1_single : ChartGaugeH1On ν ρ C.Kminus C.Kplus M₀ Ng y (Icc s₀ s₁) s s :=
    fun t ht => hH1 t (by have heq : t = s := le_antisymm ht.2 ht.1; rwa [heq])
  have hH2_single : RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s s :=
    fun t ht => hH2 t (by have heq : t = s := le_antisymm ht.2 ht.1; rwa [heq])
  obtain ⟨hburn_meas, hburn_m, hburn_xN, _⟩ :=
    hburn_all F₀ T₀ F T τmax y s₀ s s₁ hCtx hF₀ hT₀ hs_cc hβs_burn hH1_single hH2_single
  obtain ⟨hcommU_meas, hcommV_meas, hcommU_m, hcommV_m, hcomm_x2⟩ :=
    hcomm_all F₀ T₀ F T τmax y s₀ s s₁ hCtx hs_cc hβs_comm hH1_single hH2_single
  obtain ⟨hNexpU_m, hNexpV_m, hNexp_eq⟩ := toLpOU_nonlinExp_eq_burnSource (D := Ds) (y := ys) rfl hburn_m
  obtain ⟨hyh_meas, hyh_pt, hyh_m, hyh_xN⟩ := hyh_all β hβs_yh (y.h s) hh_le1
  have hpair_s := hpair_all β hβ hβs_pair
  have hprof_m := hpair_s.2.2.2.2.2
  have hrowsC_s := hrowsC_all β hβ hβs_rowsC
  have hprofC_s := hprofC_all β hβ hβs_pC
  have hprofCp_s := hprofCp_all β hβ hβs_pCp
  have hprofCe_s := hprofCe_all β hβ hβs_pCe
  have hfive_s := hfive_all β hβ hβs_five
  have hfast_s := hfast_all β hβ hβs_fast
  have hres_s := hres_all β hβ hβs_res
  have hP32_s := hP32_prof β hβs_p32 (y.h s) hh_le1
  have hpin6_s := hpin6_0 β hβ hβs_pin6
  have hfu_s := hfast_u_all β hβ hβs_fu hprofC_s.1 hprofC_s.2.1
  have hpsi_f_C0 : ‖Ss.psi .fast‖ ≤ C0 := hfu_s.1
  -- `MemLp` of `cutResU'`, `cutResV'`, `Ru`, `Rv`, `Wu`, `Wv`, and `IsPrepFinite` for `cutRes'`, `DW`, `Wu`, `P32`
  have hadd_m : ∀ {f g : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => ((f x + g x : ℝ) : ℂ)) 2 (ouMeasure a) := fun hf hg => by
    convert hf.add hg using 1; ext x; simp [Pi.add_apply]
  have hsub_m : ∀ {f g : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => ((f x - g x : ℝ) : ℂ)) 2 (ouMeasure a) := fun hf hg => by
    convert hf.sub hg using 1; ext x; simp [Pi.sub_apply]
  have hsmul_m : ∀ (r : ℝ) {f : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => ((r * f x : ℝ) : ℂ)) 2 (ouMeasure a) := fun r _ hf => by
    simpa only [Complex.ofReal_mul] using hf.const_mul (r : ℂ)
  have h0_m : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a) :=
    (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure a)).ae_eq (Eventually.of_forall fun _ => by simp)
  have hmul1χ : ∀ f : ℝ → ℝ, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => (((1 - χ (ys.lam ρ * x)) * f x : ℝ) : ℂ)) 2 (ouMeasure a) := fun f hf => by
    have hc1χ : Continuous (fun x => (1 - χ (ys.lam ρ * x) : ℝ)) :=
      continuous_const.sub (hχ.1.continuous.comp (continuous_const.mul continuous_id))
    have hmeas : AEStronglyMeasurable (fun x => (((1 - χ (ys.lam ρ * x)) * f x : ℝ) : ℂ)) (ouMeasure a) :=
      ((Complex.continuous_ofReal.comp hc1χ).measurable.aestronglyMeasurable).mul
        hf.aestronglyMeasurable |>.congr (Eventually.of_forall fun x => by simp [Complex.ofReal_mul])
    refine hf.mono hmeas (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hχb := hχ.2.2.1 (ys.lam ρ * x)
    have h1χ : |1 - χ (ys.lam ρ * x)| ≤ 1 := by rw [abs_of_nonneg (by linarith only [hχb.2])]; linarith only [hχb.1]
    exact mul_le_of_le_one_left (abs_nonneg _) h1χ
  have hcutResU_m : MemLp (fun x => (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x : ℂ)) 2 (ouMeasure a) := by
    have heq : y.cutResU' ν ρ χ F T (Icc s₀ s₁) s = fun x =>
        (((-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))) +
          nonlinCommU ν ρ χ F T ys x) -
          (1 - χ (ys.lam ρ * x)) * (c * refFaU ν β x)) -
          (1 - χ (ys.lam ρ * x)) * (2 * μ * ys.b * refF0U ν β x) -
          (1 - χ (ys.lam ρ * x)) * (e * (refF0U ν β x - refSdotU ν β x)) := by
      funext x; unfold ChartTraj.cutResU' nonlinCommU; dsimp only [ys, c, e, μ, β, ChartState.mu]
      have hβ_eq : (y.state s).β = y.β s := rfl
      rw [hβ_eq]; ring
    rw [heq]
    exact hsub_m (hsub_m (hsub_m (hadd_m hdiffU_m hcommU_m) (hmul1χ _ (hsmul_m _ hprof_m.2.2.2.2.1)))
      (hmul1χ _ (hsmul_m _ hprof_m.2.2.2.2.2.2.1))) (hmul1χ _ (hsmul_m _ hprof_m.1))
  have hcutResV_m : MemLp (fun x => (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x : ℂ)) 2 (ouMeasure a) := by
    have heq : y.cutResV' ν ρ χ F T (Icc s₀ s₁) s = fun x =>
        (((-(ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x)) +
          nonlinCommV ν ρ χ F T ys x) -
          (1 - χ (ys.lam ρ * x)) * (c * refFaV ν β x)) -
          (1 - χ (ys.lam ρ * x)) * (ε * ys.yh ν x) -
          (1 - χ (ys.lam ρ * x)) * (e * (-(refSdotV ν β x))) := by
      funext x; unfold ChartTraj.cutResV' nonlinCommV; dsimp only [ys, c, e, ε, β]
      have hβ_eq : (y.state s).β = y.β s := rfl
      rw [hβ_eq]; ring
    rw [heq]
    exact hsub_m (hsub_m (hsub_m (hadd_m hdiffV_m hcommV_m) (hmul1χ _ (hsmul_m _ hprof_m.2.2.2.2.2.1)))
      (hmul1χ _ (hsmul_m _ hyh_m))) (hmul1χ _ (hsmul_m _ hprof_m.2.1))
  have hphi_w := phi_memLp_of_five Ss .weak
  have hphi_a := phi_memLp_of_five Ss .amp
  have hRu_m : MemLp (fun x => (Ru x : ℂ)) 2 (ouMeasure a) := by
    have heq : Ru = fun x => ((Vu x + ys.b * refFaU ν β x) -
        ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak x) -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.phiU .amp x := by
      funext x; change (Vu x + ys.b * refFaU ν β x -
        ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak x -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.phiU .amp x) = _; ring
    rw [heq]
    exact hsub_m (hsub_m (hadd_m hVu_m (hsmul_m _ hprof_m.2.2.2.2.1)) (hsmul_m _ hphi_w.1)) (hsmul_m _ hphi_a.1)
  have hRv_m : MemLp (fun x => (Rv x : ℂ)) 2 (ouMeasure a) := by
    have heq : Rv = fun x => ((Vv x + ys.b * refFaV ν β x) -
        ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak x) -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.phiV .amp x := by
      funext x; change (Vv x + ys.b * refFaV ν β x -
        ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak x -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.phiV .amp x) = _; ring
    rw [heq]
    exact hsub_m (hsub_m (hadd_m hVv_m (hsmul_m _ hprof_m.2.2.2.2.2.1)) (hsmul_m _ hphi_w.2)) (hsmul_m _ hphi_a.2)
  have hWu_m : MemLp (fun x => (Wu x : ℂ)) 2 (ouMeasure a) :=
    hsub_m hRu_m (hsmul_m _ hprof_m.2.2.2.2.1)
  have hWv_m : MemLp (fun x => (Wv x : ℂ)) 2 (ouMeasure a) :=
    hsub_m hRv_m (hsmul_m _ hprof_m.2.2.2.2.2.1)
  -- `Ru, Rv` are `Continuous`, `PolyGrowth`, and satisfy `Ss.projCentral RX = 0`
  have hVu_c : Continuous Vu := (hχ.1.continuous.comp (continuous_const.mul continuous_id)).mul hZu_c1.continuous
  have hVv_c : Continuous Vv := (hχ.1.continuous.comp (continuous_const.mul continuous_id)).mul hZv_c1.continuous
  have hFaU_sm := hfast_s.1
  have hFaV_sm := hfast_s.2.1
  have hF0_sm := hfast_s.2.2
  have hφw_sm := (hrowsC_s.1 .weak (by simp [centralModes])).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hφwV_sm := (hrowsC_s.1 .weak (by simp [centralModes])).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hφa_sm := (hrowsC_s.1 .amp (by simp [centralModes])).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hφaV_sm := (hrowsC_s.1 .amp (by simp [centralModes])).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRu_c : Continuous Ru :=
    ((hVu_c.add (continuous_const.mul hFaU_sm.continuous)).sub (continuous_const.mul hφw_sm.continuous)).sub
      (continuous_const.mul hφa_sm.continuous)
  have hRv_c : Continuous Rv :=
    ((hVv_c.add (continuous_const.mul hFaV_sm.continuous)).sub (continuous_const.mul hφwV_sm.continuous)).sub
      (continuous_const.mul hφaV_sm.continuous)
  have hWu_c : Continuous Wu := hRu_c.sub (continuous_const.mul hFaU_sm.continuous)
  have hT3_R : ∀ x ≥ 0, |Ru x| + |Rv x| ≤ sp.CP.eval a * P * Δ * (1 + x) ^ 2 := fun x hx => by
    have h := hT3_s x hx; linarith only [h, abs_nonneg (Wu x), abs_nonneg (Wv x)]
  have pRu : PolyGrowth Ru := ⟨sp.CP.eval a * P * Δ, 2, fun x hx => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hT3_R x hx)⟩
  have pRv : PolyGrowth Rv := ⟨sp.CP.eval a * P * Δ, 2, fun x hx => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hT3_R x hx)⟩
  have hR_cent : Ss.projCentral
      (R10.toLpOU a (fun x => (Ru x : ℂ)), R10.toLpOU a (fun x => (Rv x : ℂ))) = 0 := by
    have hUu_m : MemLp (fun x => (ys.augUu ν ρ χ F x : ℂ)) 2 (ouMeasure (refA ν β)) :=
      hadd_m hVu_m (hsmul_m _ hprof_m.2.2.2.2.1)
    have hUv_m : MemLp (fun x => (ys.augUv ν ρ χ T x : ℂ)) 2 (ouMeasure (refA ν β)) :=
      hadd_m hVv_m (hsmul_m _ hprof_m.2.2.2.2.2.1)
    have hpw_m1 : MemLp (fun x => (Ss.phiU .weak x : ℂ)) 2 (ouMeasure (refA ν β)) := hphi_w.1
    have hpw_m2 : MemLp (fun x => (Ss.phiV .weak x : ℂ)) 2 (ouMeasure (refA ν β)) := hphi_w.2
    have hpa_m1 : MemLp (fun x => (Ss.phiU .amp x : ℂ)) 2 (ouMeasure (refA ν β)) := hphi_a.1
    have hpa_m2 : MemLp (fun x => (Ss.phiV .amp x : ℂ)) 2 (ouMeasure (refA ν β)) := hphi_a.2
    set UX : H2Space (refA ν β) := (R10.toLpOU (refA ν β) (fun x => (ys.augUu ν ρ χ F x : ℂ)),
      R10.toLpOU (refA ν β) (fun x => (ys.augUv ν ρ χ T x : ℂ)))
    have hpw_eq := (pair_eq_toLpOU_of_real Ds.ha (R10.pairFormDomain.of_ouDomain (Ss.phi .weak).2) (Ss.hphi_real .weak)).symm
    have hpa_eq := (pair_eq_toLpOU_of_real Ds.ha (R10.pairFormDomain.of_ouDomain (Ss.phi .amp).2) (Ss.hphi_real .amp)).symm
    have hRX_eq : (R10.toLpOU (refA ν β) (fun x => (Ru x : ℂ)), R10.toLpOU (refA ν β) (fun x => (Rv x : ℂ))) =
        UX - ((ys.modeQ PF ρ χ F T hβ .weak : ℝ) : ℂ) • (Ss.phi .weak : H2Space (refA ν β)) -
          ((ys.modeQ PF ρ χ F T hβ .amp : ℝ) : ℂ) • (Ss.phi .amp : H2Space (refA ν β)) := by
      set qw := ys.modeQ PF ρ χ F T hβ .weak
      set qa := ys.modeQ PF ρ χ F T hβ .amp
      have hu : Ru = fun x => (ys.augUu ν ρ χ F x - qw * Ss.phiU .weak x) - qa * Ss.phiU .amp x := rfl
      have hv : Rv = fun x => (ys.augUv ν ρ χ T x - qw * Ss.phiV .weak x) - qa * Ss.phiV .amp x := rfl
      have hm_w1 : MemLp (fun x => (((qw * Ss.phiU .weak x : ℝ)) : ℂ)) 2 (ouMeasure (refA ν β)) := hsmul_m qw hpw_m1
      have hm_w2 : MemLp (fun x => (((qw * Ss.phiV .weak x : ℝ)) : ℂ)) 2 (ouMeasure (refA ν β)) := hsmul_m qw hpw_m2
      have hm_a1 : MemLp (fun x => (((qa * Ss.phiU .amp x : ℝ)) : ℂ)) 2 (ouMeasure (refA ν β)) := hsmul_m qa hpa_m1
      have hm_a2 : MemLp (fun x => (((qa * Ss.phiV .amp x : ℝ)) : ℂ)) 2 (ouMeasure (refA ν β)) := hsmul_m qa hpa_m2
      have hm_s1 : MemLp (fun x => (((ys.augUu ν ρ χ F x - qw * Ss.phiU .weak x : ℝ)) : ℂ)) 2 (ouMeasure (refA ν β)) :=
        hsub_m hUu_m hm_w1
      have hm_s2 : MemLp (fun x => (((ys.augUv ν ρ χ T x - qw * Ss.phiV .weak x : ℝ)) : ℂ)) 2 (ouMeasure (refA ν β)) :=
        hsub_m hUv_m hm_w2
      rw [hu, hv]; dsimp only
      rw [toLpOU_sub hm_s1 hm_a1, toLpOU_sub hm_s2 hm_a2,
        toLpOU_sub hUu_m hm_w1, toLpOU_sub hUv_m hm_w2,
        toLpOU_smul qw hpw_m1, toLpOU_smul qw hpw_m2,
        toLpOU_smul qa hpa_m1, toLpOU_smul qa hpa_m2]
      rw [← hpw_eq, ← hpa_eq]; rfl
    have hψ_re : ∀ i ∈ centralModes, Ss.psi i UX = ((ys.modeQ PF ρ χ F T hβ i : ℝ) : ℂ) := fun i hi =>
      Complex.ext rfl ((hrows_id β hβ hβs_rows).2 i hi (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T))
    change Ss.projCentral (R10.toLpOU (refA ν β) (fun x => (Ru x : ℂ)), R10.toLpOU (refA ν β) (fun x => (Rv x : ℂ))) = 0
    rw [hRX_eq]
    unfold FiveModeData.projCentral
    rw [Ss.hcentral_split]
    simp only [add_apply, Ss.hpsi_riesz, map_sub, map_smul,
      hψ_re .weak (by simp [centralModes]), hψ_re .amp (by simp [centralModes]),
      Ss.hbiorth, ↓reduceIte, show ModeIdx.weak ≠ ModeIdx.amp by decide,
      show ModeIdx.amp ≠ ModeIdx.weak by decide]
    module
  -- Obtain `(uc8:Rnorms)` at `s`
  obtain ⟨hR_fin, hR_wx2, hR_prep_div⟩ := hRn_all F T y (Icc s₀ s₁) s₀ s s hs_s hβs_Rn hST hβ hRu_c hRv_c
  dsimp only [ChartState.a, ChartState.P, ChartTraj.state] at hR_fin hR_wx2 hR_prep_div
  -- Gauge-exact decomposition `V = W + q_s χ_s + q_amp χ_amp` and `D V = D W + q_s D χ_s + q_amp D χ_amp`
  have hgauge : ys.b - y.k s = Ss.pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
      Ss.pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp := by
    have hG := hH3.2.1 s hs_s hβ
    change ys.b - y.k s - (Ss.pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
      Ss.pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp) = 0 at hG
    linarith only [hG]
  have hVu_dec : Vu = fun x => (Wu x + ys.modeQ PF ρ χ F T hβ .weak * Ss.chiU .weak x) +
      ys.modeQ PF ρ χ F T hβ .amp * Ss.chiU .amp x := by
    funext x
    change Vu x = ((ys.cutVu ν ρ χ F x + ys.b * refFaU ν β x -
      ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak x - ys.modeQ PF ρ χ F T hβ .amp * Ss.phiU .amp x -
      y.k s * refFaU ν β x) + ys.modeQ PF ρ χ F T hβ .weak * (Ss.phiU .weak x - Ss.pinCoeff .weak * refFaU ν β x)) +
      ys.modeQ PF ρ χ F T hβ .amp * (Ss.phiU .amp x - Ss.pinCoeff .amp * refFaU ν β x)
    linear_combination -(refFaU ν β x) * hgauge
  have hVv_dec : Vv = fun x => (Wv x + ys.modeQ PF ρ χ F T hβ .weak * Ss.chiV .weak x) +
      ys.modeQ PF ρ χ F T hβ .amp * Ss.chiV .amp x := by
    funext x
    change Vv x = ((ys.cutVv ν ρ χ T x + ys.b * refFaV ν β x -
      ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak x - ys.modeQ PF ρ χ F T hβ .amp * Ss.phiV .amp x -
      y.k s * refFaV ν β x) + ys.modeQ PF ρ χ F T hβ .weak * (Ss.phiV .weak x - Ss.pinCoeff .weak * refFaV ν β x)) +
      ys.modeQ PF ρ χ F T hβ .amp * (Ss.phiV .amp x - Ss.pinCoeff .amp * refFaV ν β x)
    linear_combination -(refFaV ν β x) * hgauge
  have hchi_diff : ∀ i ∈ centralModes, Differentiable ℝ (Ss.chiU i) ∧ Differentiable ℝ (Ss.chiV i) := fun i hi => by
    have hsm := (hrowsC_s.1 i hi).2.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨(hsm.1.differentiable (by norm_num)).sub (differentiable_const _ |>.mul (hFaU_sm.differentiable (by norm_num))),
      (hsm.2.1.differentiable (by norm_num)).sub (differentiable_const _ |>.mul (hFaV_sm.differentiable (by norm_num)))⟩
  have hVu_diff : Differentiable ℝ Vu := ((hχ.1.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id) |>.mul hZu_c1).differentiable (by norm_num)
  have hVv_diff : Differentiable ℝ Vv := ((hχ.1.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id) |>.mul hZv_c1).differentiable (by norm_num)
  have hWu_diff : Differentiable ℝ Wu := by
    have heq : Wu = fun x => (Vu x - ys.modeQ PF ρ χ F T hβ .weak * Ss.chiU .weak x) -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.chiU .amp x := by funext x; rw [hVu_dec]; ring
    rw [heq]
    exact (hVu_diff.sub ((differentiable_const _).mul (hchi_diff .weak (by simp [centralModes])).1)).sub
      ((differentiable_const _).mul (hchi_diff .amp (by simp [centralModes])).1)
  have hWv_diff : Differentiable ℝ Wv := by
    have heq : Wv = fun x => (Vv x - ys.modeQ PF ρ χ F T hβ .weak * Ss.chiV .weak x) -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.chiV .amp x := by funext x; rw [hVv_dec]; ring
    rw [heq]
    exact (hVv_diff.sub ((differentiable_const _).mul (hchi_diff .weak (by simp [centralModes])).2)).sub
      ((differentiable_const _).mul (hchi_diff .amp (by simp [centralModes])).2)
  have hdVu_dec : dilOp Vu = fun x => (dilOp Wu x + ys.modeQ PF ρ χ F T hβ .weak * dilOp (Ss.chiU .weak) x) +
      ys.modeQ PF ρ χ F T hβ .amp * dilOp (Ss.chiU .amp) x := by
    funext x; unfold dilOp
    have hd1 : HasDerivAt (fun z => (Wu z + ys.modeQ PF ρ χ F T hβ .weak * Ss.chiU .weak z) +
          ys.modeQ PF ρ χ F T hβ .amp * Ss.chiU .amp z)
        ((deriv Wu x + ys.modeQ PF ρ χ F T hβ .weak * deriv (Ss.chiU .weak) x) +
          ys.modeQ PF ρ χ F T hβ .amp * deriv (Ss.chiU .amp) x) x :=
      ((hWu_diff x).hasDerivAt.add (((hchi_diff .weak (by simp [centralModes])).1 x).hasDerivAt.const_mul _)).add
        (((hchi_diff .amp (by simp [centralModes])).1 x).hasDerivAt.const_mul _)
    rw [hVu_dec, hd1.deriv]; ring
  have hdVv_dec : dilOp Vv = fun x => (dilOp Wv x + ys.modeQ PF ρ χ F T hβ .weak * dilOp (Ss.chiV .weak) x) +
      ys.modeQ PF ρ χ F T hβ .amp * dilOp (Ss.chiV .amp) x := by
    funext x; unfold dilOp
    have hd1 : HasDerivAt (fun z => (Wv z + ys.modeQ PF ρ χ F T hβ .weak * Ss.chiV .weak z) +
          ys.modeQ PF ρ χ F T hβ .amp * Ss.chiV .amp z)
        ((deriv Wv x + ys.modeQ PF ρ χ F T hβ .weak * deriv (Ss.chiV .weak) x) +
          ys.modeQ PF ρ χ F T hβ .amp * deriv (Ss.chiV .amp) x) x :=
      ((hWv_diff x).hasDerivAt.add (((hchi_diff .weak (by simp [centralModes])).2 x).hasDerivAt.const_mul _)).add
        (((hchi_diff .amp (by simp [centralModes])).2 x).hasDerivAt.const_mul _)
    rw [hVv_dec, hd1.deriv]; ring
  -- Useful `cutPoint` nonnegativity facts
  have hcutKin0 : 0 ≤ cutPoint C.Kin P := by
    unfold cutPoint
    have hKin0 : 0 ≤ C.Kin := by linarith only [C.hH, C.hKin_gt_prof]
    have hc0 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith only [innerC0_bounds.1], by linarith only [innerC0_bounds.2]⟩
    have h1 : -(P / 2) ≤ C.Kin * Real.log P - innerC0 := by
      have hc0_le : innerC0 ≤ |innerC0| := le_abs_self innerC0
      have hKlog : 0 ≤ C.Kin * Real.log P := by positivity
      linarith only [hc0_le, hKlog, hc0, hP8]
    have h2 : -(1 / 2 : ℝ) ≤ (C.Kin * Real.log P - innerC0) / P := (le_div_iff₀ hP0).mpr (by linarith only [h1])
    linarith only [h2]
  have hcutKout0 : 0 ≤ cutPoint C.Kout P := hcutKin0.trans (cutPoint_mono hP1 C.Kin_le_Kout)
  -- Helper: `|Ss.psiFn j gu gv| ≤ Nres.eval a / P * prepFnNorm a P C.H C.Jsp C.Kout gu gv` for `j ∈ frameModes`
  have hframe_prep : ∀ j ∈ frameModes, ∀ (gu gv : ℝ → ℝ),
      Measurable gu → Measurable gv →
      IsPrepFinite P C.Jsp C.Kout gu gv →
      MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure a) → MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure a) →
      |Ss.psiFn j gu gv| ≤ Nres.eval a / P * prepFnNorm a P C.H C.Jsp C.Kout gu gv := fun j hj gu gv hmu hmv hfin hlu hlv => by
    set g : H2Space a := (R10.toLpOU a (fun x => (gu x : ℂ)), R10.toLpOU a (fun x => (gv x : ℂ)))
    have hbd := (hres_s g gu gv 0 hmu hmv hfin (R10.toLpOU_coeFn_of_memLp hlu) (R10.toLpOU_coeFn_of_memLp hlv)).1 j hj
    have hobs1 : 1 ≤ R10.y0Norm Ds.ha Ds.prof P C.M (Ss.chiX2 j) + |Ss.pinCoeff j| + |Ss.eig j * Ss.kMode j| := by
      have hy0 : 0 ≤ R10.y0Norm Ds.ha Ds.prof P C.M (Ss.chiX2 j) := R10.y0Norm_nonneg Ds.ha Ds.prof P C.M _
      rw [pinCoeff_frame_eq_one Ss hj, abs_one]
      linarith only [hy0, abs_nonneg (Ss.eig j * Ss.kMode j)]
    have hle : ‖Ss.psi j g‖ ≤ Nres.eval a / P * prepFnNorm a P C.H C.Jsp C.Kout gu gv :=
      (le_mul_of_one_le_right (norm_nonneg _) hobs1).trans hbd.2.2.1
    exact (Complex.abs_re_le_norm _).trans hle
  -- `MemLp` of `D χ_i`, `D W`, `χ_i`
  have hDchi_m : ∀ i ∈ centralModes,
      MemLp (fun x => (dilOp (Ss.chiU i) x : ℂ)) 2 (ouMeasure a) ∧
      MemLp (fun x => (dilOp (Ss.chiV i) x : ℂ)) 2 (ouMeasure a) ∧
      IsPrepFinite P C.Jsp C.Kin (dilOp (Ss.chiU i)) (dilOp (Ss.chiV i)) := fun i hi => by
    have hp := hpin6_s i hi
    have hm := (hrowsC_s.1 i hi).2.2.2.2.2.2.2.2.2.2
    have hpt := hp.2.2.1
    refine ⟨memLp_of_poly_bound ha0 (Npin6.eval_nonneg ha0.le) hm.1
        (fun x hx => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hpt x hx)),
      memLp_of_poly_bound ha0 (Npin6.eval_nonneg ha0.le) hm.2.1
        (fun x hx => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hpt x hx)),
      isPrepFinite_of_poly4 (M := Npin6.eval a) C.hJsp hcutKin0 (Npin6.eval_nonneg ha0.le)
        (fun x hx => (hpt x hx).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num : (3 : ℕ) ≤ 4)) (Npin6.eval_nonneg ha0.le)))⟩
  have hDWu_m : MemLp (fun x => (dilOp Wu x : ℂ)) 2 (ouMeasure a) := by
    have heq : dilOp Wu = fun x => (dilOp Vu x - ys.modeQ PF ρ χ F T hβ .weak * dilOp (Ss.chiU .weak) x) -
        ys.modeQ PF ρ χ F T hβ .amp * dilOp (Ss.chiU .amp) x := by funext x; rw [hdVu_dec]; ring
    rw [heq]
    exact hsub_m (hsub_m hdVu_m (hsmul_m _ (hDchi_m .weak (by simp [centralModes])).1))
      (hsmul_m _ (hDchi_m .amp (by simp [centralModes])).1)
  have hDWv_m : MemLp (fun x => (dilOp Wv x : ℂ)) 2 (ouMeasure a) := by
    have heq : dilOp Wv = fun x => (dilOp Vv x - ys.modeQ PF ρ χ F T hβ .weak * dilOp (Ss.chiV .weak) x) -
        ys.modeQ PF ρ χ F T hβ .amp * dilOp (Ss.chiV .amp) x := by funext x; rw [hdVv_dec]; ring
    rw [heq]
    exact hsub_m (hsub_m hdVv_m (hsmul_m _ (hDchi_m .weak (by simp [centralModes])).2.1))
      (hsmul_m _ (hDchi_m .amp (by simp [centralModes])).2.1)
  have hDW_meas : Measurable (dilOp Wu) ∧ Measurable (dilOp Wv) := by
    have hequ : dilOp Wu = fun x => (dilOp Vu x - ys.modeQ PF ρ χ F T hβ .weak * dilOp (Ss.chiU .weak) x) -
        ys.modeQ PF ρ χ F T hβ .amp * dilOp (Ss.chiU .amp) x := by funext x; rw [hdVu_dec]; ring
    have heqv : dilOp Wv = fun x => (dilOp Vv x - ys.modeQ PF ρ χ F T hβ .weak * dilOp (Ss.chiV .weak) x) -
        ys.modeQ PF ρ χ F T hβ .amp * dilOp (Ss.chiV .amp) x := by funext x; rw [hdVv_dec]; ring
    have hmw := (hrowsC_s.1 .weak (by simp [centralModes])).2.2.2.2.2.2.2.2.2.2
    have hma := (hrowsC_s.1 .amp (by simp [centralModes])).2.2.2.2.2.2.2.2.2.2
    rw [hequ, heqv]
    exact ⟨(hdVu_meas.sub (measurable_const.mul hmw.1)).sub (measurable_const.mul hma.1),
      (hdVv_meas.sub (measurable_const.mul hmw.2.1)).sub (measurable_const.mul hma.2.1)⟩
  have hDW_fin : IsPrepFinite P C.Jsp C.Kin (dilOp Wu) (dilOp Wv) :=
    isPrepFinite_of_poly4 (M := sp.CD.eval a * P * Δ) C.hJsp hcutKin0 (by have := sp.CD.eval_nonneg ha0.le; positivity) hst_s.2.1
  have hDW_prep : prepFnNorm a P C.H C.Jsp C.Kin (dilOp Wu) (dilOp Wv) ≤ sp.CD.eval a * P * Δ := by
    have hsc_pos : 0 < P * Δ := mul_pos hP0 hΔpos
    have h1 := hst_s.1
    have hequ : dilOp Wu = fun x => (P * Δ) * (dilOp Wu x / (P * Δ)) := by
      funext x; field_simp [hsc_pos.ne']
    have heqv : dilOp Wv = fun x => (P * Δ) * (dilOp Wv x / (P * Δ)) := by
      funext x; field_simp [hsc_pos.ne']
    rw [hequ, heqv, prepFnNorm_smul_real hP0 hcutKin0 (P * Δ), abs_of_pos hsc_pos]
    exact (mul_le_mul_of_nonneg_left h1 hsc_pos.le).trans_eq (by ring)
  have hchiU_m : ∀ i ∈ centralModes, MemLp (fun x => (Ss.chiU i x : ℂ)) 2 (ouMeasure a) := fun i hi => by
    have heq : Ss.chiU i = fun x => Ss.phiU i x - Ss.pinCoeff i * refFaU ν β x := rfl
    rw [heq]
    exact hsub_m (phi_memLp_of_five Ss i).1 (hsmul_m _ hprof_m.2.2.2.2.1)
  -- `prepFnNorm` bound on `(Wu, 0)` and `x2Norm` bound on `(Wu, 0)`
  have hWu_x2 : x2Norm a Wu (fun _ => 0) ≤ (2 * sp.Xstar.eval a + sp.K.eval a * Npair.eval a) * P * Δ := by
    have h1 : x2Norm a Wu (fun _ => 0) ≤ x2Norm a Wu Wv := by
      unfold x2Norm; apply Real.sqrt_le_sqrt
      refine setIntegral_mono_on (integrableOn_sq_of_memLp hWu_m |>.congr_fun (fun x _ => by ring) measurableSet_Ioi)
        ((integrableOn_sq_of_memLp hWu_m).add (integrableOn_sq_of_memLp hWv_m) |>.congr_fun (fun x _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi)
        measurableSet_Ioi fun x _ => by nlinarith only [sq_nonneg (Wv x), (gw_pos a x).le]
    have h2 : x2Norm a Wu Wv ≤ x2Norm a Ru Rv + |y.k s| * x2Norm a (refFaU ν β) (refFaV ν β) := by
      have hequ : Wu = fun x => Ru x + (-(y.k s)) * refFaU ν β x := by
        funext x; change Ru x - y.k s * refFaU ν β x = _; ring
      have heqv : Wv = fun x => Rv x + (-(y.k s)) * refFaV ν β x := by
        funext x; change Rv x - y.k s * refFaV ν β x = _; ring
      rw [hequ, heqv]
      have hi1 : IntegrableOn (fun x => (Ru x ^ 2 + Rv x ^ 2) * gw a x) (Ioi 0) :=
        ((integrableOn_sq_of_memLp hRu_m).add (integrableOn_sq_of_memLp hRv_m)).congr_fun
          (fun x _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
      have hi2 : IntegrableOn (fun x => (((-(y.k s)) * refFaU ν β x) ^ 2 + ((-(y.k s)) * refFaV ν β x) ^ 2) * gw a x) (Ioi 0) :=
        ((integrableOn_sq_of_memLp (hsmul_m (-(y.k s)) hprof_m.2.2.2.2.1)).add
          (integrableOn_sq_of_memLp (hsmul_m (-(y.k s)) hprof_m.2.2.2.2.2.1))).congr_fun
          (fun x _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
      have htri := x2Norm_add_le hRu_c.measurable (measurable_const.mul hFaU_sm.continuous.measurable)
        hRv_c.measurable (measurable_const.mul hFaV_sm.continuous.measurable) hi1 hi2
      have hsm : x2Norm a (fun x => (-(y.k s)) * refFaU ν β x) (fun x => (-(y.k s)) * refFaV ν β x) =
          |y.k s| * x2Norm a (refFaU ν β) (refFaV ν β) := by
        unfold x2Norm
        have hf : (fun x => ((-(y.k s) * refFaU ν β x) ^ 2 + (-(y.k s) * refFaV ν β x) ^ 2) * gw a x) =
            fun x => (y.k s) ^ 2 * ((refFaU ν β x ^ 2 + refFaV ν β x ^ 2) * gw a x) := by funext x; ring
        rw [hf, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
      rw [← hsm]; exact htri
    have hR_le : x2Norm a Ru Rv ≤ 2 * sp.Xstar.eval a * P * Δ :=
      hst_s.2.2.2.2.2.2.2.1.trans ((mul_le_mul_of_nonneg_left hcalS_le (sp.Xstar.eval_nonneg ha0.le)).trans_eq (by ring))
    have hk_Fa : |y.k s| * x2Norm a (refFaU ν β) (refFaV ν β) ≤ sp.K.eval a * Npair.eval a * P * Δ := by
      have h1' := mul_le_mul hst_s.2.2.2.2.2.1 hprof_m.2.2.2.2.2.2.2.2.2 (x2Norm_nonneg _ _ _) (mul_nonneg (sp.K.eval_nonneg ha0.le) hΔpos.le)
      calc |y.k s| * x2Norm a (refFaU ν β) (refFaV ν β)
          ≤ sp.K.eval a * Δ * (Npair.eval a * √P) := h1'
        _ ≤ sp.K.eval a * Δ * (Npair.eval a * P) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqP_le_P (Npair.eval_nonneg ha0.le)) (mul_nonneg (sp.K.eval_nonneg ha0.le) hΔpos.le)
        _ = sp.K.eval a * Npair.eval a * P * Δ := by ring
    have hsum : 2 * sp.Xstar.eval a * P * Δ + sp.K.eval a * Npair.eval a * P * Δ =
        (2 * sp.Xstar.eval a + sp.K.eval a * Npair.eval a) * P * Δ := by ring
    linarith only [h1, h2, hR_le, hk_Fa, hsum]
  have hWu_fin : IsPrepFinite P C.Jsp C.Kin Wu (fun _ => 0) :=
    isPrepFinite_of_poly4 (M := sp.CP.eval a * P * Δ) C.hJsp hcutKin0 (by have := sp.CP.eval_nonneg ha0.le; positivity) (fun x hx => by
      rw [abs_zero, add_zero]
      have h1 := hT3_s x hx
      have h2 : |Wu x| ≤ sp.CP.eval a * P * Δ * (1 + x) ^ 2 := by
        linarith only [h1, abs_nonneg (Wv x), abs_nonneg (Ru x), abs_nonneg (Rv x)]
      exact h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num : (2 : ℕ) ≤ 4))
        (by have := sp.CP.eval_nonneg ha0.le; positivity)))
  have hWu_prep : prepFnNorm a P C.H C.Jsp C.Kin Wu (fun _ => 0) ≤
      (2 * sp.Xstar.eval a + sp.K.eval a * Npair.eval a + 17 * sp.CP.eval a) * (P * √P * Δ) := by
    have hs1 : sSup ((fun x => |Wu x| + |(0 : ℝ)|) '' Icc (0 : ℝ) 3) ≤ 16 * sp.CP.eval a * P * Δ := by
      refine csSup_le ⟨|Wu 0| + |(0 : ℝ)|, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only; rw [abs_zero, add_zero]
      have h1 : |Wu x| ≤ sp.CP.eval a * P * Δ * (1 + x) ^ 2 := by
        have hstx := hT3_s x hx.1; linarith only [hstx, abs_nonneg (Wv x), abs_nonneg (Ru x), abs_nonneg (Rv x)]
      calc |Wu x| ≤ sp.CP.eval a * P * Δ * 16 := h1.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hx.1, hx.2])
            (by have := sp.CP.eval_nonneg ha0.le; positivity))
        _ = 16 * sp.CP.eval a * P * Δ := by ring
    have hs2 : P ^ C.H * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |Wu x|) '' Ici (cutPoint C.Kin P)) ≤
        sp.CP.eval a * P * Δ := by
      have hPH0 : 0 < P ^ C.H := Real.rpow_pos_of_pos hP0 C.H
      rw [← le_div_iff₀' hPH0]
      refine csSup_le ⟨(1 + cutPoint C.Kin P) ^ (-C.Jsp) * |Wu (cutPoint C.Kin P)|,
        ⟨cutPoint C.Kin P, self_mem_Ici, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [le_div_iff₀' hPH0, ← mul_assoc]
      have h1 := hst_s.2.2.2.2.1 x hx
      have hnn : 0 ≤ P ^ C.H * (1 + x) ^ (-C.Jsp) :=
        mul_nonneg hPH0.le (Real.rpow_nonneg (by linarith only [hcutKin0, show cutPoint C.Kin P ≤ x from hx]) _)
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg (Ru x))) hnn).trans h1
    unfold prepFnNorm prepNorm
    change √P * x2Norm a Wu (fun _ => 0) + sSup ((fun x => |Wu x| + |(0 : ℝ)|) '' Icc 0 3) +
        P ^ C.H * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |Wu x|) '' Ici (cutPoint C.Kin P)) ≤ _
    have h1 : √P * x2Norm a Wu (fun _ => 0) ≤ (2 * sp.Xstar.eval a + sp.K.eval a * Npair.eval a) * (P * √P * Δ) :=
      (mul_le_mul_of_nonneg_left hWu_x2 hsqP0.le).trans_eq (by ring)
    have h2 : 17 * sp.CP.eval a * P * Δ ≤ 17 * sp.CP.eval a * (P * √P * Δ) := by
      have hnn : 0 ≤ 17 * sp.CP.eval a * P * Δ := by have := sp.CP.eval_nonneg ha0.le; positivity
      exact (le_mul_of_one_le_right hnn hsqP1).trans_eq (by ring)
    linarith only [h1, hs1, hs2, h2]
  -- `IsPrepFinite` & `Measurable` for `cutResU'`, `cutResV'`
  have hSdU_meas : Measurable (refSdotU ν β) := hrowsC_s.2.1
  have hSdV_meas : Measurable (refSdotV ν β) := hrowsC_s.2.2.1
  have hcutRes_meas : Measurable (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) ∧
      Measurable (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) := by
    have hχ_c : Continuous (fun x => χ (ys.lam ρ * x)) := hχ.1.continuous.comp (continuous_const.mul continuous_id)
    have hχ'_c : Continuous (fun x => deriv χ (ys.lam ρ * x)) :=
      (hχ.1.continuous_deriv (by norm_num)).comp (continuous_const.mul continuous_id)
    have hχ''_c : Continuous (fun x => deriv (deriv χ) (ys.lam ρ * x)) := by
      have h2 : ContDiff ℝ 1 (deriv χ) := (contDiff_succ_iff_deriv.mp (hχ.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞))).2.2
      exact (h2.continuous_deriv (by norm_num)).comp (continuous_const.mul continuous_id)
    have hdZu_c : Continuous (deriv (ys.rawZu ν ρ F)) := hZu_c1.continuous_deriv (by norm_num)
    have hdZv_c : Continuous (deriv (ys.rawZv ν ρ T)) := hZv_c1.continuous_deriv (by norm_num)
    constructor
    · have heq : y.cutResU' ν ρ χ F T (Icc s₀ s₁) s = fun x =>
          (-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))) +
          nonlinCommU ν ρ χ F T ys x -
          (1 - χ (ys.lam ρ * x)) * (c * refFaU ν β x + 2 * μ * ys.b * refF0U ν β x +
            e * (refF0U ν β x - refSdotU ν β x)) := by
        funext x; unfold ChartTraj.cutResU' nonlinCommU; dsimp only [ys, c, e, μ, β, ChartState.mu]
        have hβ_eq : (y.state s).β = y.β s := rfl; rw [hβ_eq]; ring
      rw [heq]
      refine ((((((measurable_const.mul hχ''_c.measurable).mul hZu_c1.continuous.measurable).add
        ((measurable_const.mul hχ'_c.measurable).mul hdZu_c.measurable)).const_mul ν).neg).add hcommU_meas).sub
        ((measurable_const.sub hχ_c.measurable).mul
          (((measurable_const.mul hFaU_sm.continuous.measurable).add (measurable_const.mul hF0_sm.continuous.measurable)).add
            (measurable_const.mul (hF0_sm.continuous.measurable.sub hSdU_meas))))
    · have heq : y.cutResV' ν ρ χ F T (Icc s₀ s₁) s = fun x =>
          (-(ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x)) +
          nonlinCommV ν ρ χ F T ys x -
          (1 - χ (ys.lam ρ * x)) * (c * refFaV ν β x + ε * ys.yh ν x - e * refSdotV ν β x) := by
        funext x; unfold ChartTraj.cutResV' nonlinCommV; dsimp only [ys, c, e, ε, β]
        have hβ_eq : (y.state s).β = y.β s := rfl; rw [hβ_eq]; ring
      rw [heq]
      refine ((((((measurable_const.mul hχ''_c.measurable).mul hZv_c1.continuous.measurable).add
        ((measurable_const.mul hχ'_c.measurable).mul hdZv_c.measurable)).neg).add hcommV_meas).sub
        ((measurable_const.sub hχ_c.measurable).mul
          (((measurable_const.mul hFaV_sm.continuous.measurable).add (measurable_const.mul hyh_meas)).sub
            (measurable_const.mul hSdV_meas))))
  have hcutRes_fin : IsPrepFinite P C.Jsp C.Kin
      (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) :=
    cutRes_isPrepFinite_b4 hχ
      (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.1.continuousAt))
      (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).1.continuousAt)
      ((continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.1.continuousAt).sub continuous_const)
      hZu_c1 hZv_c1 hVu_c hVv_c
      hprofC_s.1.2.2.2.2.2.2.2.2.2 (fun x hx => hP32_s.2 x hx) ha0 hP0 hμ0 he_nn hε_nn hcutKin0
  have hpsi_split : ∀ i : ModeIdx,
      Ss.psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) s) (y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) s) =
        c * Ss.psiFn i (dilOp Vu) (dilOp Vv) +
        Ss.psiFn i (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys) -
        Ss.psiFn i (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys) +
        e * Ss.psiFn i (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x)) -
        μ * Ss.psiFn i Vu (fun _ => 0) +
        ε * Ss.psiFn i (fun _ => 0) (ys.yh ν) +
        (ys.b * e) * Ss.psiFn i (refFaDotU ν β) (refFaDotV ν β) +
        (ys.b * (2 * hs_d - ε)) * Ss.psiFn i (refFaU ν β) (refFaV ν β) +
        Ss.psiFn i (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) := fun i =>
    psiFn_sourceGU_split_b4 (PF := PF) (ρ := ρ) (χ := χ) (F := F) (T := T) (y := y) (s₀ := s₀) (s₁ := s₁) (s := s) (hβ := hβ) i hdVu_m hdVv_m hNexpU_m hNexpV_m hcommU_m hcommV_m
      hprof_m.1 hprof_m.2.1 hVu_m hyh_m hprof_m.2.2.1 hprof_m.2.2.2.1 hprof_m.2.2.2.2.1 hprof_m.2.2.2.2.2.1
      hcutResU_m hcutResV_m
  -- Global profile bound `profEvalE ν β x ≤ 6 * P^2` (from `cold_facts`)
  have hE6 : ∀ x ≥ 0, profEvalE ν β x ≤ 6 * P ^ 2 := fun x _ => by
    have CF := hcold β hβs_c ν ⟨hν12, hν1.le⟩
    have h1 : Real.exp (profW ν β x) ≤ 2 * P ^ 2 := by
      have hd : 0 ≤ refWmax canonK canonK' ν β - profW ν β x := CF.hd0 x
      exact (Real.exp_le_exp.mpr (by linarith only [hd])).trans CF.hEmax
    show Real.exp (profW ν β x) ≤ 6 * P ^ 2
    nlinarith only [h1, hP0]
  -- Shared `MemLp`, `Measurable`, `IsPrepFinite`, and `prepFnNorm` bounds for source terms
  have hSdU_m : MemLp (fun x => (refSdotU ν β x : ℂ)) 2 (ouMeasure a) := by
    have heq : refSdotU ν β = fun x => refF0U ν β x - (refF0U ν β x - refSdotU ν β x) := by funext x; ring
    rw [heq]; exact hsub_m hprof_m.2.2.2.2.2.2.1 hprof_m.1
  have hSdV_m : MemLp (fun x => (refSdotV ν β x : ℂ)) 2 (ouMeasure a) := by
    have heq : refSdotV ν β = fun x => (-1 : ℝ) * (-(refSdotV ν β x)) := by funext x; ring
    rw [heq]; exact hsmul_m (-1) hprof_m.2.1
  obtain ⟨hP32_fin_F0, hP32_fin_Sd, hP32_fin_yh, hprep_F0, hprep_Sd, hprep_yh⟩ :=
    forcing_p32_prep_bounds_b4 (ν := ν) (β := β) (C := C) (ys := ys) (Nprof := Nprof) ha0 hP1 hcutKin0 hP32_s.1 (fun x hx => hP32_s.2 x hx)
  have hcutRes_prep : prepFnNorm a P C.H C.Jsp C.Kout
      (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) ≤ B⁻¹ := by
    have h1 := prepFnNorm_mono_K (a := a) (H := C.H) hP0 hP1 C.Kin_le_Kout hcutRes_fin
    have h2 : prepFnNorm a P C.H C.Jsp C.Kin (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s)
        (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) ≤ P ^ (-H') := hCut s hs_s
    have h3 : P ^ (-H') ≤ P ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH'])
    exact h1.trans (h2.trans (h3.trans hP2_le_Binv))
  have hcomm_B : x2Norm a (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys) ≤ B⁻¹ := by
    have h1 : P ^ (-H' - 4) ≤ P ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH'])
    exact hcomm_x2.trans (h1.trans hP2_le_Binv)
  -- Polynomial domination evaluation at `a`
  obtain ⟨hdom_fr, hdom_fa⟩ :
      Ng.eval a * Nres.eval a * (1 + C_q * Npin6.eval a) +
        Nres.eval a * Nburn.eval a + 2 * Npin.eval a +
        4 * Nres.eval a * Nprof.eval a +
        Nres.eval a * (2 + Npair.eval a + 17 + C_q * Nrows.eval a) +
        Ng.eval a * Nres.eval a * Nrows.eval a +
        Ng.eval a * (4 * a * Ng.eval a + 2 * Ng.eval a + 1) * Nrows.eval a +
        Nres.eval a + C_q * Nres.eval a * Nrows.eval a +
        2 * NE3.eval a * (6 + 18) ≤ K_dom * a ^ D_dom ∧
      C0 * Ng.eval a * (1 + C_q * Npin60.eval a) +
        4 * C0 * Nburn.eval a + C0 +
        C0 * (Npair.eval a + 2 * Cy) +
        C0 * (2 + Npair.eval a + C_q * Nrows.eval a) +
        C0 * Ng.eval a * Npair.eval a +
        2 * C0 * Ng.eval a * (4 * a * Ng.eval a + 2 * Ng.eval a + 1) * Npair.eval a +
        C0 + C0 * C_q * Nrows.eval a +
        Nfast.eval a * 6 ≤ K_dom * a ^ D_dom := by
    rw [hK_dom_eq, hB_dom_eq]
    exact uc8_forcing_poly_dom
      (Nres := Nres) (Nburn := Nburn) (Nprof := Nprof) (Npin6 := Npin6) (Npin60 := Npin60)
      (Npin := Npin) (NE3 := NE3) (Nfast := Nfast) (Nrows := Nrows) (Npair := Npair) (Ng := Ng)
      ha1 hC0 hCy hCq_pos
  have hN_ge_dom_Np0 : K_dom * a ^ D_dom * (Np₀.eval a) ^ 2 ≤ N.eval a := by
    have hNp0_le : Np₀.eval a ≤ Np₀.eval 1 * a ^ Np₀.deg := PosPoly.eval_le_eval_one_mul_pow Np₀ ha1
    have hsq : (Np₀.eval a) ^ 2 ≤ (Np₀.eval 1) ^ 2 * a ^ (2 * Np₀.deg) := by
      calc (Np₀.eval a) ^ 2 ≤ (Np₀.eval 1 * a ^ Np₀.deg) ^ 2 := pow_le_pow_left₀ (Np₀.eval_nonneg ha0.le) hNp0_le 2
        _ = (Np₀.eval 1) ^ 2 * a ^ (2 * Np₀.deg) := by rw [mul_pow, ← pow_mul]; ring
    have hK_le' : K_dom * (Np₀.eval 1) ^ 2 ≤ Ktot := by rw [hKtot_eq]; linarith only [hK_dom_pos]
    calc K_dom * a ^ D_dom * (Np₀.eval a) ^ 2
        ≤ K_dom * a ^ D_dom * ((Np₀.eval 1) ^ 2 * a ^ (2 * Np₀.deg)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = K_dom * (Np₀.eval 1) ^ 2 * a ^ Dtot := by unfold Dtot; rw [pow_add]; ring
      _ ≤ Ktot * a ^ Dtot := mul_le_mul_of_nonneg_right hK_le' (by positivity)
      _ ≤ N.eval a := polyDom_eval_ge hKtot_pos Dtot ha1
  have hNp0_ge1 : 1 ≤ Np₀.eval a := by
    have h0 : 0 ∈ Finset.range (Np₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have hle : Np₀.coeff 0 ≤ Np₀.eval a := by
      unfold PosPoly.eval
      simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => Np₀.coeff k * a ^ k)
        (fun k _ => mul_nonneg (Np₀.nonneg k) (pow_nonneg ha0.le k)) h0
    exact hNp₀_c0.trans hle
  have hN_ge_dom : K_dom * a ^ D_dom ≤ N.eval a := by
    have hsq1 : 1 ≤ (Np₀.eval a) ^ 2 := by nlinarith only [hNp0_ge1]
    exact (le_mul_of_one_le_right (by positivity) hsq1).trans hN_ge_dom_Np0
  -- Helper: `Ss.psiFn i (phiDotU i') (phiDotV i') = Ss.psiFn i (projPhiDotU i') (projPhiDotV i')` for `i ∈ unstableModes`, `i' ∈ centralModes`
  have hpsi_projPhiDot : ∀ i ∈ unstableModes, ∀ i' ∈ centralModes,
      Ss.psiFn i (phiDotU PF β i') (phiDotV PF β i') =
        Ss.psiFn i (projPhiDotU PF β hβ i') (projPhiDotV PF β hβ i') := fun i hi i' hi' => by
    have hzero : ∀ k ∈ centralModes, Ss.psiFn i (Ss.phiU k) (Ss.phiV k) = 0 := fun k hk => by
      have hne : i ≠ k := by
        simp only [unstableModes, centralModes, Finset.mem_insert, Finset.mem_singleton] at hi hk
        rcases hi with rfl | rfl | rfl <;> rcases hk with rfl | rfl <;> decide
      have htoLp := (pair_eq_toLpOU_of_real Ds.ha (R10.pairFormDomain.of_ouDomain (Ss.phi k).2) (Ss.hphi_real k)).symm
      unfold FiveModeData.psiFn FiveModeData.phiU FiveModeData.phiV
      rw [htoLp, Ss.hbiorth i k]
      simp only [hne, ↓reduceIte, Complex.zero_re]
    have hi_m := hrowsC_s.1 i' hi'
    set cw := Ss.psiFn .weak (phiDotU PF β i') (phiDotV PF β i')
    set ca := Ss.psiFn .amp (phiDotU PF β i') (phiDotV PF β i')
    have hequ : projPhiDotU PF β hβ i' = fun x =>
        (phiDotU PF β i' x - cw * Ss.phiU .weak x) - ca * Ss.phiU .amp x := by
      funext x; unfold projPhiDotU centralModes; dsimp only; rw [Finset.sum_pair (by decide)]; ring
    have heqv : projPhiDotV PF β hβ i' = fun x =>
        (phiDotV PF β i' x - cw * Ss.phiV .weak x) - ca * Ss.phiV .amp x := by
      funext x; unfold projPhiDotV centralModes; dsimp only; rw [Finset.sum_pair (by decide)]; ring
    have mu1 := hsub_m hi_m.1 (hsmul_m cw hphi_w.1)
    have mv1 := hsub_m hi_m.2.1 (hsmul_m cw hphi_w.2)
    rw [hequ, heqv]
    rw [psiFn_sub Ss i mu1 mv1 (hsmul_m ca hphi_a.1) (hsmul_m ca hphi_a.2),
      psiFn_sub Ss i hi_m.1 hi_m.2.1 (hsmul_m cw hphi_w.1) (hsmul_m cw hphi_w.2),
      psiFn_smul Ss i cw hphi_w.1 hphi_w.2, psiFn_smul Ss i ca hphi_a.1 hphi_a.2,
      hzero .weak (by simp [centralModes]), hzero .amp (by simp [centralModes])]
    ring
  -- Helper: `|Ss.psiFn i (dilOp Vu) (dilOp Vv)|` split via gauge-exact `D V = D W + q_w D χ_w + q_a D χ_a`
  have hpsi_DV : ∀ i : ModeIdx,
      Ss.psiFn i (dilOp Vu) (dilOp Vv) =
        Ss.psiFn i (dilOp Wu) (dilOp Wv) +
        ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn i (dilOp (Ss.chiU .weak)) (dilOp (Ss.chiV .weak)) +
        ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn i (dilOp (Ss.chiU .amp)) (dilOp (Ss.chiV .amp)) := fun i => by
    have mw := hDchi_m .weak (by simp [centralModes])
    have ma := hDchi_m .amp (by simp [centralModes])
    rw [hdVu_dec, hdVv_dec,
      psiFn_add Ss i (hadd_m hDWu_m (hsmul_m _ mw.1)) (hadd_m hDWv_m (hsmul_m _ mw.2.1)) (hsmul_m _ ma.1) (hsmul_m _ ma.2.1),
      psiFn_add Ss i hDWu_m hDWv_m (hsmul_m _ mw.1) (hsmul_m _ mw.2.1),
      psiFn_smul Ss i _ mw.1 mw.2.1, psiFn_smul Ss i _ ma.1 ma.2.1]
  -- Helper: `Ss.psiFn i Vu 0` split via gauge-exact `Vu = Wu + q_w χ_{w,u} + q_a χ_{a,u}`
  have hpsi_Vu0 : ∀ i : ModeIdx,
      Ss.psiFn i Vu (fun _ => 0) =
        Ss.psiFn i Wu (fun _ => 0) +
        ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn i (Ss.chiU .weak) (fun _ => 0) +
        ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn i (Ss.chiU .amp) (fun _ => 0) := fun i => by
    have mw := hchiU_m .weak (by simp [centralModes])
    have ma := hchiU_m .amp (by simp [centralModes])
    have h0eq : (fun _ : ℝ => (0 : ℝ)) = fun _ => (0 + ys.modeQ PF ρ χ F T hβ .weak * 0) +
        ys.modeQ PF ρ χ F T hβ .amp * 0 := by funext _; ring
    conv_lhs => rw [hVu_dec, h0eq]
    rw [psiFn_add Ss i (hadd_m hWu_m (hsmul_m _ mw)) (by simpa only [mul_zero, add_zero] using h0_m)
        (hsmul_m _ ma) (by simpa only [mul_zero] using h0_m),
      psiFn_add Ss i hWu_m h0_m (hsmul_m _ mw) (by simpa only [mul_zero] using h0_m),
      show Ss.psiFn i (fun x => ys.modeQ PF ρ χ F T hβ .weak * Ss.chiU .weak x) (fun _ => ys.modeQ PF ρ χ F T hβ .weak * 0) =
        ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn i (Ss.chiU .weak) (fun _ => 0) from psiFn_smul Ss i _ mw h0_m,
      show Ss.psiFn i (fun x => ys.modeQ PF ρ χ F T hβ .amp * Ss.chiU .amp x) (fun _ => ys.modeQ PF ρ χ F T hβ .amp * 0) =
        ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn i (Ss.chiU .amp) (fun _ => 0) from psiFn_smul Ss i _ ma h0_m]
  -- Helper: `Ss.psiFn i (refF0U - refSdotU) (-refSdotV) = Ss.psiFn i refF0U 0 - Ss.psiFn i refSdotU refSdotV`
  have hpsi_F0Sd : ∀ i : ModeIdx,
      Ss.psiFn i (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x)) =
        Ss.psiFn i (refF0U ν β) (fun _ => 0) - Ss.psiFn i (refSdotU ν β) (refSdotV ν β) := fun i => by
    have hveq : (fun x => -(refSdotV ν β x)) = fun x => 0 - refSdotV ν β x := by funext x; ring
    rw [hveq, psiFn_sub Ss i hprof_m.2.2.2.2.2.2.1 h0_m hSdU_m hSdV_m]
  set S_fa : ℝ := P * Δ ^ 2 + P * B⁻¹ + (e + μ) * P + e * P * Δ + e * calS
  have hS_fa_nn : 0 ≤ S_fa := by positivity
  have hfast_x2 : ∀ (gu gv : ℝ → ℝ), MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure a) →
      |Ss.psiFn .fast gu gv| ≤ C0 * x2Norm a gu gv := fun gu gv hlu hlv => by
    have h1 : |Ss.psiFn .fast gu gv| ≤ ‖Ss.psi .fast (R10.toLpOU a (fun x => (gu x : ℂ)),
        R10.toLpOU a (fun x => (gv x : ℂ)))‖ := Complex.abs_re_le_norm _
    have h2 := ContinuousLinearMap.le_opNorm (Ss.psi .fast)
      (R10.toLpOU a (fun x => (gu x : ℂ)), R10.toLpOU a (fun x => (gv x : ℂ)))
    have h3 := mul_le_mul hpsi_f_C0 (norm_pair_toLpOU_le_x2Norm hlu hlv) (norm_nonneg _) hC0.le
    exact h1.trans (h2.trans h3)
  -- (G1) `|c * psiFn .fast (D Vu) (D Vv)|`
  have hG1 : |c * Ss.psiFn .fast (dilOp Vu) (dilOp Vv)| ≤
      C0 * Ng.eval a * (1 + C_q * Npin60.eval a) * sp.frakC a * S_fa := by
    have hDW_x2 : x2Norm a (dilOp Wu) (dilOp Wv) ≤ sp.frakC a * P * Δ := by
      have h1 := (sqrt_mul_x2Norm_le_prepFnNorm hP0 hcutKin0 (dilOp Wu) (dilOp Wv)).trans hDW_prep
      have h2 : x2Norm a (dilOp Wu) (dilOp Wv) ≤ sp.CD.eval a * √P * Δ := by
        refine ((le_div_iff₀' hsqP0).mpr h1).trans_eq ?_
        calc sp.CD.eval a * P * Δ / √P = sp.CD.eval a * (P / √P) * Δ := by ring
          _ = sp.CD.eval a * √P * Δ := by rw [hP_div_sqP]
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul hCD_le hsqP_le_P hsqP0.le (by positivity)) hΔpos.le
      exact h2.trans h3
    have hDchi_x2 : ∀ i ∈ centralModes, x2Norm a (dilOp (Ss.chiU i)) (dilOp (Ss.chiV i)) ≤ Npin60.eval a := fun i hi => by
      have h := (hpin6_s i hi).2.1
      have hfun : x2Norm a (fun x => (1 + x) ^ 0 * dilOp (Ss.chiU i) x) (fun x => (1 + x) ^ 0 * dilOp (Ss.chiV i) x) =
          x2Norm a (dilOp (Ss.chiU i)) (dilOp (Ss.chiV i)) := by simp [pow_zero, one_mul]
      rw [hfun] at h
      exact h.trans (div_le_self (Npin60.eval_nonneg ha0.le) hsqP1)
    have hDV_f : |Ss.psiFn .fast (dilOp Vu) (dilOp Vv)| ≤ C0 * (1 + C_q * Npin60.eval a) * sp.frakC a * P * Δ := by
      rw [hpsi_DV .fast]
      have htri := abs_add3_le (Ss.psiFn .fast (dilOp Wu) (dilOp Wv))
        (ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn .fast (dilOp (Ss.chiU .weak)) (dilOp (Ss.chiV .weak)))
        (ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn .fast (dilOp (Ss.chiU .amp)) (dilOp (Ss.chiV .amp)))
      rw [abs_mul, abs_mul] at htri
      have h0 := (hfast_x2 _ _ hDWu_m hDWv_m).trans (mul_le_mul_of_nonneg_left hDW_x2 hC0.le)
      have hw := (hfast_x2 _ _ (hDchi_m .weak (by simp [centralModes])).1 (hDchi_m .weak (by simp [centralModes])).2.1).trans
        (mul_le_mul_of_nonneg_left (hDchi_x2 .weak (by simp [centralModes])) hC0.le)
      have ha' := (hfast_x2 _ _ (hDchi_m .amp (by simp [centralModes])).1 (hDchi_m .amp (by simp [centralModes])).2.1).trans
        (mul_le_mul_of_nonneg_left (hDchi_x2 .amp (by simp [centralModes])) hC0.le)
      have hq1 := mul_le_mul_of_nonneg_left hw (abs_nonneg (ys.modeQ PF ρ χ F T hβ .weak))
      have hq2 := mul_le_mul_of_nonneg_left ha' (abs_nonneg (ys.modeQ PF ρ χ F T hβ .amp))
      have hq3 := mul_le_mul_of_nonneg_right hq_bd (show 0 ≤ C0 * Npin60.eval a by have := Npin60.eval_nonneg ha0.le; positivity)
      have hq4 : C0 * C_q * Npin60.eval a * P * Δ ≤ C0 * C_q * Npin60.eval a * sp.frakC a * P * Δ := by
        have hnn : 0 ≤ C0 * C_q * Npin60.eval a * P * Δ := by have := Npin60.eval_nonneg ha0.le; positivity
        exact (le_mul_of_one_le_right hnn hfrakC1).trans_eq (by ring)
      linarith only [htri, h0, hq1, hq2, hq3, hq4]
    rw [abs_mul]
    have hm := mul_le_mul hc_bd hDV_f (abs_nonneg _) (by have := Ng.eval_nonneg ha0.le; positivity)
    have hPΔ2 : P * Δ ^ 2 ≤ S_fa := by
      unfold S_fa; linarith only [show 0 ≤ P * B⁻¹ + (e + μ) * P + e * P * Δ + e * calS by positivity]
    exact (hm.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hPΔ2
      (by have := Ng.eval_nonneg ha0.le; have := Npin60.eval_nonneg ha0.le; positivity))
  -- (G2) `|psiFn .fast nonlinExpU nonlinExpV|`
  have hG2 : |Ss.psiFn .fast (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| ≤
      4 * C0 * Nburn.eval a * S_fa := by
    set hB : HSpace a := R10.toLpOU a (fun x => (burnDensity ν ρ χ F T ys x : ℂ))
    have h1 : |Ss.psiFn .fast (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| ≤
        ‖Ss.psi .fast (R10.burnSource ν Ds.prof hB)‖ := by
      unfold FiveModeData.psiFn; rw [hNexp_eq]; exact Complex.abs_re_le_norm _
    have h2 := ContinuousLinearMap.le_opNorm (Ss.psi .fast) (R10.burnSource ν Ds.prof hB)
    have h3 := burnSource_norm_le (D := Ds) hν23le hP0 hE6 hB
    have h4 : ‖hB‖ ≤ Nburn.eval a * (Δ ^ 2 + B⁻¹) := (norm_toLpOU_le_xNorm a _).trans hburn_xN
    have h5 : |Ss.psiFn .fast (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| ≤
        4 * C0 * Nburn.eval a * (P * Δ ^ 2 + P * B⁻¹) := by
      have hm1 := mul_le_mul hpsi_f_C0 (h3.trans (mul_le_mul_of_nonneg_left h4 (show 0 ≤ 4 * P by positivity))) (norm_nonneg _) hC0.le
      exact (h1.trans (h2.trans hm1)).trans_eq (by ring)
    have hle : P * Δ ^ 2 + P * B⁻¹ ≤ S_fa := by
      unfold S_fa; linarith only [show 0 ≤ (e + μ) * P + e * P * Δ + e * calS by positivity]
    exact h5.trans (mul_le_mul_of_nonneg_left hle (show 0 ≤ 4 * C0 * Nburn.eval a by have := Nburn.eval_nonneg ha0.le; positivity))
  -- (G3) `|psiFn .fast nonlinCommU nonlinCommV|`
  have hG3 : |Ss.psiFn .fast (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys)| ≤ C0 * S_fa := by
    have h1 := (hfast_x2 _ _ hcommU_m hcommV_m).trans (mul_le_mul_of_nonneg_left hcomm_B hC0.le)
    have h2 : B⁻¹ ≤ S_fa := by
      have hB_PB : B⁻¹ ≤ P * B⁻¹ := le_mul_of_one_le_left (inv_nonneg.mpr hBpos.le) hP1
      unfold S_fa; linarith only [hB_PB, show 0 ≤ P * Δ ^ 2 + (e + μ) * P + e * P * Δ + e * calS by positivity]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC0.le)
  -- (G4 + G6) `|e * psiFn .fast (refF0U - refSdotU) (-refSdotV)| + |ε * psiFn .fast 0 (ys.yh)|`
  have hG46 : |e * Ss.psiFn .fast (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x))| +
      |ε * Ss.psiFn .fast (fun _ => 0) (ys.yh ν)| ≤ C0 * (Npair.eval a + 2 * Cy) * S_fa := by
    have h4 : |e * Ss.psiFn .fast (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x))| ≤
        C0 * Npair.eval a * ((e + μ) * P) := by
      rw [abs_mul, abs_of_nonneg he_nn]
      have h1 := (hfast_x2 _ _ hprof_m.1 hprof_m.2.1).trans (mul_le_mul_of_nonneg_left hprof_m.2.2.2.2.2.2.2.1 hC0.le)
      have h2 := mul_le_mul_of_nonneg_left h1 he_nn
      have he_le : e ≤ e + μ := by linarith only [hμ0]
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_le (show 0 ≤ C0 * Npair.eval a by have := Npair.eval_nonneg ha0.le; positivity)) hP0.le
      linarith only [h2, h3]
    have h6 : |ε * Ss.psiFn .fast (fun _ => 0) (ys.yh ν)| ≤ C0 * (2 * Cy) * ((e + μ) * P) := by
      rw [abs_mul, abs_of_nonneg hε_nn]
      have hy_x2 : x2Norm a (fun _ => 0) (ys.yh ν) ≤ Cy * P := by
        have heq : x2Norm a (fun _ => 0) (ys.yh ν) = xNorm a (ys.yh ν) := by
          unfold x2Norm xNorm; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        rw [heq]; exact hyh_xN
      have hyh_m' : MemLp (fun x => (ys.yh ν x : ℂ)) 2 (ouMeasure a) := hyh_m
      have h1 := (hfast_x2 _ _ h0_m hyh_m').trans (mul_le_mul_of_nonneg_left hy_x2 hC0.le)
      exact (mul_le_mul hε_le h1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have heμP : (e + μ) * P ≤ S_fa := by
      unfold S_fa; linarith only [show 0 ≤ P * Δ ^ 2 + P * B⁻¹ + e * P * Δ + e * calS by positivity]
    have hsum : C0 * (Npair.eval a + 2 * Cy) * ((e + μ) * P) ≤ C0 * (Npair.eval a + 2 * Cy) * S_fa :=
      mul_le_mul_of_nonneg_left heμP (by have := Npair.eval_nonneg ha0.le; positivity)
    linarith only [h4, h6, hsum]
  -- (G5) `|μ * psiFn .fast Vu 0|`
  have hG5 : |μ * Ss.psiFn .fast Vu (fun _ => 0)| ≤
      C0 * (2 + Npair.eval a + C_q * Nrows.eval a) * sp.frakC a * S_fa := by
    have hchi_x2 : ∀ i ∈ centralModes, x2Norm a (Ss.chiU i) (fun _ => 0) ≤ Nrows.eval a := fun i hi => by
      have hr2 : prepFnNorm a P C.H C.Jsp C.Kout (Ss.chiU i) (fun _ => 0) ≤ Nrows.eval a * √P :=
        (hrowsC_s.1 i hi).2.2.2.2.2.2.2.2.2.1
      have h1 := (sqrt_mul_x2Norm_le_prepFnNorm hP0 hcutKout0 (Ss.chiU i) (fun _ => 0)).trans hr2
      exact ((le_div_iff₀' hsqP0).mpr h1).trans_eq (by field_simp [hsqP0.ne'])
    have hVu_f : |Ss.psiFn .fast Vu (fun _ => 0)| ≤
        C0 * (2 + Npair.eval a + C_q * Nrows.eval a) * sp.frakC a * P := by
      rw [hpsi_Vu0 .fast]
      have htri := abs_add3_le (Ss.psiFn .fast Wu (fun _ => 0))
        (ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn .fast (Ss.chiU .weak) (fun _ => 0))
        (ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn .fast (Ss.chiU .amp) (fun _ => 0))
      rw [abs_mul, abs_mul] at htri
      have hWu_le : x2Norm a Wu (fun _ => 0) ≤ (2 + Npair.eval a) * sp.frakC a * P := by
        have hcoef : 2 * sp.Xstar.eval a + sp.K.eval a * Npair.eval a ≤ (2 + Npair.eval a) * sp.frakC a := by
          have := mul_le_mul_of_nonneg_right hK_le (Npair.eval_nonneg ha0.le); linarith only [hXstar_le, this]
        have hPΔ : P * Δ ≤ P := mul_le_of_le_one_right hP0.le hΔ_le1
        calc x2Norm a Wu (fun _ => 0)
            ≤ (2 * sp.Xstar.eval a + sp.K.eval a * Npair.eval a) * (P * Δ) := by
              have heq : (2 * sp.Xstar.eval a + sp.K.eval a * Npair.eval a) * P * Δ =
                  (2 * sp.Xstar.eval a + sp.K.eval a * Npair.eval a) * (P * Δ) := by ring
              linarith only [hWu_x2, heq]
          _ ≤ ((2 + Npair.eval a) * sp.frakC a) * P :=
              mul_le_mul hcoef hPΔ (by positivity) (by have := Npair.eval_nonneg ha0.le; positivity)
          _ = (2 + Npair.eval a) * sp.frakC a * P := by ring
      have h0 := (hfast_x2 _ _ hWu_m h0_m).trans (mul_le_mul_of_nonneg_left hWu_le hC0.le)
      have hw := (hfast_x2 _ _ (hchiU_m .weak (by simp [centralModes])) h0_m).trans
        (mul_le_mul_of_nonneg_left (hchi_x2 .weak (by simp [centralModes])) hC0.le)
      have ha' := (hfast_x2 _ _ (hchiU_m .amp (by simp [centralModes])) h0_m).trans
        (mul_le_mul_of_nonneg_left (hchi_x2 .amp (by simp [centralModes])) hC0.le)
      have hq1 := mul_le_mul_of_nonneg_left hw (abs_nonneg (ys.modeQ PF ρ χ F T hβ .weak))
      have hq2 := mul_le_mul_of_nonneg_left ha' (abs_nonneg (ys.modeQ PF ρ χ F T hβ .amp))
      have hq3 := mul_le_mul_of_nonneg_right hq_bd (show 0 ≤ C0 * Nrows.eval a by have := Nrows.eval_nonneg ha0.le; positivity)
      have hq4 : C0 * (C_q * Nrows.eval a) * (P * Δ) ≤ C0 * (C_q * Nrows.eval a) * sp.frakC a * P := by
        have h1 : P * Δ ≤ sp.frakC a * P := by
          calc P * Δ ≤ P := mul_le_of_le_one_right hP0.le hΔ_le1
            _ ≤ sp.frakC a * P := le_mul_of_one_le_left hP0.le hfrakC1
        exact (mul_le_mul_of_nonneg_left h1 (show 0 ≤ C0 * (C_q * Nrows.eval a) by have := Nrows.eval_nonneg ha0.le; positivity)).trans_eq (by ring)
      linarith only [htri, h0, hq1, hq2, hq3, hq4]
    rw [abs_mul, abs_of_pos hμ0]
    have hμP : μ * P ≤ S_fa := by
      unfold S_fa; linarith only [show 0 ≤ P * Δ ^ 2 + P * B⁻¹ + e * P + e * P * Δ + e * calS by positivity]
    exact ((mul_le_mul_of_nonneg_left hVu_f hμ0.le).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hμP (show 0 ≤ C0 * (2 + Npair.eval a + C_q * Nrows.eval a) * sp.frakC a by have := Npair.eval_nonneg ha0.le; have := Nrows.eval_nonneg ha0.le; positivity))
  -- (G7) `|(ys.b * e) * psiFn .fast refFaDotU refFaDotV|`
  have hG7 : |(ys.b * e) * Ss.psiFn .fast (refFaDotU ν β) (refFaDotV ν β)| ≤
      C0 * Ng.eval a * Npair.eval a * S_fa := by
    rw [abs_mul, abs_mul, abs_of_nonneg he_nn]
    have h1 := (hfast_x2 _ _ hprof_m.2.2.1 hprof_m.2.2.2.1).trans (mul_le_mul_of_nonneg_left hprof_m.2.2.2.2.2.2.2.2.1 hC0.le)
    have hbe := mul_le_mul_of_nonneg_right hb_bd he_nn
    have hm := mul_le_mul hbe h1 (abs_nonneg _) (by have := Ng.eval_nonneg ha0.le; positivity)
    have hePΔ : e * P * Δ ≤ S_fa := by
      unfold S_fa; linarith only [show 0 ≤ P * Δ ^ 2 + P * B⁻¹ + (e + μ) * P + e * calS by positivity]
    exact (hm.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hePΔ
      (by have := Ng.eval_nonneg ha0.le; have := Npair.eval_nonneg ha0.le; positivity))
  -- (G8) `|(ys.b * (2 * hs_d - ε)) * psiFn .fast refFaU refFaV|`
  have hG8 : |(ys.b * (2 * hs_d - ε)) * Ss.psiFn .fast (refFaU ν β) (refFaV ν β)| ≤
      2 * C0 * Ng.eval a * (4 * a * Ng.eval a + 2 * Ng.eval a + 1) * Npair.eval a * S_fa := by
    rw [abs_mul, abs_mul]
    have hFa_f : |Ss.psiFn .fast (refFaU ν β) (refFaV ν β)| ≤ C0 * Npair.eval a * P := by
      have hx2 : x2Norm a (refFaU ν β) (refFaV ν β) ≤ Npair.eval a * √P := hprof_m.2.2.2.2.2.2.2.2.2
      have hx2' : x2Norm a (refFaU ν β) (refFaV ν β) ≤ Npair.eval a * P :=
        hx2.trans (mul_le_mul_of_nonneg_left hsqP_le_P (Npair.eval_nonneg ha0.le))
      exact ((hfast_x2 _ _ hprof_m.2.2.2.2.1 hprof_m.2.2.2.2.2.1).trans
        (mul_le_mul_of_nonneg_left hx2' hC0.le)).trans_eq (by ring)
    have h2hs : |2 * hs_d - ε| ≤ (4 * a * Ng.eval a + 2 * Ng.eval a) * Δ + 2 * (e + μ) := by
      have h1 := abs_sub (2 * hs_d) ε
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hε_nn] at h1
      have h2 := mul_le_mul_of_nonneg_left hhs_bd (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [h1, h2, hε_le]
    have hm1 := mul_le_mul hb_bd h2hs (abs_nonneg _) (by have := Ng.eval_nonneg ha0.le; positivity)
    have hm2 := mul_le_mul hm1 hFa_f (abs_nonneg _) (by have := Ng.eval_nonneg ha0.le; positivity)
    have hstep : Ng.eval a * Δ * ((4 * a * Ng.eval a + 2 * Ng.eval a) * Δ + 2 * (e + μ)) * (C0 * Npair.eval a * P) =
        C0 * Ng.eval a * (4 * a * Ng.eval a + 2 * Ng.eval a) * Npair.eval a * (P * Δ ^ 2) +
        2 * C0 * Ng.eval a * Npair.eval a * (Δ * ((e + μ) * P)) := by ring
    have h1 : P * Δ ^ 2 ≤ S_fa := by unfold S_fa; linarith only [show 0 ≤ P * B⁻¹ + (e + μ) * P + e * P * Δ + e * calS by positivity]
    have h2 : Δ * ((e + μ) * P) ≤ S_fa := by
      have h2a : Δ * ((e + μ) * P) ≤ (e + μ) * P := mul_le_of_le_one_left (by positivity) hΔ_le1
      unfold S_fa; linarith only [h2a, show 0 ≤ P * Δ ^ 2 + P * B⁻¹ + e * P * Δ + e * calS by positivity]
    have hA := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C0 * Ng.eval a * (4 * a * Ng.eval a + 2 * Ng.eval a) * Npair.eval a by have := Ng.eval_nonneg ha0.le; have := Npair.eval_nonneg ha0.le; positivity)
    have hB' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * C0 * Ng.eval a * Npair.eval a by have := Ng.eval_nonneg ha0.le; have := Npair.eval_nonneg ha0.le; positivity)
    have hnn_extra : 0 ≤ C0 * Ng.eval a * (4 * a * Ng.eval a + 2 * Ng.eval a) * Npair.eval a * S_fa := by
      have := Ng.eval_nonneg ha0.le; have := Npair.eval_nonneg ha0.le; positivity
    linarith only [hm2, hstep, hA, hB', hnn_extra]
  -- (G9) `|psiFn .fast cutResU' cutResV'|`
  have hG9 : |Ss.psiFn .fast (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s)| ≤
      C0 * S_fa := by
    have hx2_c : x2Norm a (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) ≤ B⁻¹ := by
      have h1 := (sqrt_mul_x2Norm_le_prepFnNorm hP0 hcutKout0 _ _).trans hcutRes_prep
      have h2 : x2Norm a (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) ≤ B⁻¹ / √P :=
        (le_div_iff₀' hsqP0).mpr h1
      exact h2.trans (div_le_self (inv_nonneg.mpr hBpos.le) hsqP1)
    have hB_le : B⁻¹ ≤ S_fa := by
      have hB_PB : B⁻¹ ≤ P * B⁻¹ := le_mul_of_one_le_left (inv_nonneg.mpr hBpos.le) hP1
      unfold S_fa; linarith only [hB_PB, show 0 ≤ P * Δ ^ 2 + (e + μ) * P + e * P * Δ + e * calS by positivity]
    exact ((hfast_x2 _ _ hcutResU_m hcutResV_m).trans (mul_le_mul_of_nonneg_left hx2_c hC0.le)).trans
      (mul_le_mul_of_nonneg_left hB_le hC0.le)
  -- (G10) `|e * (q_w * psiFn .fast (phiDot .weak) + q_a * psiFn .fast (phiDot .amp))|`
  have hG10 : |e * (ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn .fast (phiDotU PF β .weak) (phiDotV PF β .weak) +
      ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn .fast (phiDotU PF β .amp) (phiDotV PF β .amp))| ≤
      C0 * C_q * Nrows.eval a * S_fa := by
    have hpd_f : ∀ i ∈ centralModes, |Ss.psiFn .fast (phiDotU PF β i) (phiDotV PF β i)| ≤ C0 * Nrows.eval a := fun i hi => by
      have hr := hrowsC_s.1 i hi
      exact (hfast_x2 _ _ hr.1 hr.2.1).trans (mul_le_mul_of_nonneg_left hr.2.2.2.2.2.2.1 hC0.le)
    rw [abs_mul, abs_of_nonneg he_nn]
    have htri := abs_add_le (ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn .fast (phiDotU PF β .weak) (phiDotV PF β .weak))
      (ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn .fast (phiDotU PF β .amp) (phiDotV PF β .amp))
    rw [abs_mul, abs_mul] at htri
    have hw := mul_le_mul_of_nonneg_left (hpd_f .weak (by simp [centralModes])) (abs_nonneg (ys.modeQ PF ρ χ F T hβ .weak))
    have ha' := mul_le_mul_of_nonneg_left (hpd_f .amp (by simp [centralModes])) (abs_nonneg (ys.modeQ PF ρ χ F T hβ .amp))
    have hsum := mul_le_mul_of_nonneg_right hq_bd (show 0 ≤ C0 * Nrows.eval a by have := Nrows.eval_nonneg ha0.le; positivity)
    have hinner : |ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn .fast (phiDotU PF β .weak) (phiDotV PF β .weak) +
        ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn .fast (phiDotU PF β .amp) (phiDotV PF β .amp)| ≤
        C0 * C_q * Nrows.eval a * (P * Δ) := by linarith only [htri, hw, ha', hsum]
    have hePΔ : e * P * Δ ≤ S_fa := by
      unfold S_fa; linarith only [show 0 ≤ P * Δ ^ 2 + P * B⁻¹ + (e + μ) * P + e * calS by positivity]
    exact ((mul_le_mul_of_nonneg_left hinner he_nn).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hePΔ (show 0 ≤ C0 * C_q * Nrows.eval a by have := Nrows.eval_nonneg ha0.le; positivity))
  -- (G11) `|e * modeLdotSjR PF β hβ .fast Ru Rv|`
  have hG11 : |e * modeLdotSjR PF β hβ .fast Ru Rv| ≤ Nfast.eval a * 6 * sp.frakC a * S_fa := by
    have h1 := hfu_s.2.2.2.2 Ru Rv hRu_c hRv_c pRu pRv
    have hwx2_6 : x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) ≤ 6 * sp.frakC a * calS :=
      hR_wx2.trans (mul_le_mul_of_nonneg_right (by linarith only [hXstar_le, hCP_le]) hcalS_pos.le)
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hwx2_6 (Nfast.eval_nonneg ha0.le))
    rw [abs_mul, abs_of_nonneg he_nn]
    have heS : e * calS ≤ S_fa := by
      unfold S_fa; linarith only [show 0 ≤ P * Δ ^ 2 + P * B⁻¹ + (e + μ) * P + e * P * Δ by positivity]
    exact ((mul_le_mul_of_nonneg_left h2 he_nn).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left heS (show 0 ≤ Nfast.eval a * 6 * sp.frakC a by have := Nfast.eval_nonneg ha0.le; positivity))
  -- Combine all 10 fast bounds!
  have hG_split : uc8ForcingFast PF ρ χ F T y (Icc s₀ s₁) s hβ =
      c * Ss.psiFn .fast (dilOp Vu) (dilOp Vv) +
      Ss.psiFn .fast (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys) -
      Ss.psiFn .fast (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys) +
      e * Ss.psiFn .fast (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x)) -
      μ * Ss.psiFn .fast Vu (fun _ => 0) +
      ε * Ss.psiFn .fast (fun _ => 0) (ys.yh ν) +
      (ys.b * e) * Ss.psiFn .fast (refFaDotU ν β) (refFaDotV ν β) +
      (ys.b * (2 * hs_d - ε)) * Ss.psiFn .fast (refFaU ν β) (refFaV ν β) +
      Ss.psiFn .fast (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) -
      e * (ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn .fast (phiDotU PF β .weak) (phiDotV PF β .weak) +
        ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn .fast (phiDotU PF β .amp) (phiDotV PF β .amp)) +
      e * modeLdotSjR PF β hβ .fast Ru Rv := by
    unfold uc8ForcingFast uc8PsiHNat centralModes
    dsimp only [ys, β, Ds, Ss, Ru, Rv]
    rw [Finset.sum_pair (by decide), hpsi_split .fast]
  have hG_tri : |uc8ForcingFast PF ρ χ F T y (Icc s₀ s₁) s hβ| ≤
      |c * Ss.psiFn .fast (dilOp Vu) (dilOp Vv)| +
      |Ss.psiFn .fast (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| +
      |Ss.psiFn .fast (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys)| +
      (|e * Ss.psiFn .fast (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x))| +
        |ε * Ss.psiFn .fast (fun _ => 0) (ys.yh ν)|) +
      |μ * Ss.psiFn .fast Vu (fun _ => 0)| +
      |(ys.b * e) * Ss.psiFn .fast (refFaDotU ν β) (refFaDotV ν β)| +
      |(ys.b * (2 * hs_d - ε)) * Ss.psiFn .fast (refFaU ν β) (refFaV ν β)| +
      |Ss.psiFn .fast (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s)| +
      |e * (ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn .fast (phiDotU PF β .weak) (phiDotV PF β .weak) +
        ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn .fast (phiDotU PF β .amp) (phiDotV PF β .amp))| +
      |e * modeLdotSjR PF β hβ .fast Ru Rv| := by
    rw [hG_split]
    exact abs_sum11_le _ _ _ _ _ _ _ _ _ _ _
  have hlift_fa : ∀ {X : ℝ}, 0 ≤ X → X * S_fa ≤ X * sp.frakC a * S_fa := fun hX =>
    (le_mul_of_one_le_right (mul_nonneg hX hS_fa_nn) hfrakC1).trans_eq (by ring)
  have hG_sum : |uc8ForcingFast PF ρ χ F T y (Icc s₀ s₁) s hβ| ≤ K_dom * a ^ D_dom * sp.frakC a * S_fa := by
    have c2 := hG2.trans (hlift_fa (by have := Nburn.eval_nonneg ha0.le; positivity))
    have c3 := hG3.trans (hlift_fa hC0.le)
    have c4 := hG46.trans (hlift_fa (by have := Npair.eval_nonneg ha0.le; positivity))
    have c6 := hG7.trans (hlift_fa (by have := Ng.eval_nonneg ha0.le; have := Npair.eval_nonneg ha0.le; positivity))
    have c7 := hG8.trans (hlift_fa (by have := Ng.eval_nonneg ha0.le; have := Npair.eval_nonneg ha0.le; positivity))
    have c8 := hG9.trans (hlift_fa hC0.le)
    have c9 := hG10.trans (hlift_fa (by have := Nrows.eval_nonneg ha0.le; positivity))
    have hfac := mul_le_mul_of_nonneg_right hdom_fa (show 0 ≤ sp.frakC a * S_fa by positivity)
    linarith only [hG_tri, hG1, c2, c3, c4, hG5, c6, c7, c8, c9, hG11, hfac]
  have htarget_eq : (N.eval a * (Δ + (B * Δ)⁻¹ + (e + μ) / Δ + e + e * calS / (P * Δ))) * sp.frakC a * P * Δ =
      N.eval a * sp.frakC a * S_fa := by
    have hinner : (Δ + (B * Δ)⁻¹ + (e + μ) / Δ + e + e * calS / (P * Δ)) * (P * Δ) = S_fa := by
      unfold S_fa; field_simp [hP0.ne', hΔpos.ne', hBpos.ne']
    calc (N.eval a * (Δ + (B * Δ)⁻¹ + (e + μ) / Δ + e + e * calS / (P * Δ))) * sp.frakC a * P * Δ
        = N.eval a * sp.frakC a * ((Δ + (B * Δ)⁻¹ + (e + μ) / Δ + e + e * calS / (P * Δ)) * (P * Δ)) := by ring
      _ = N.eval a * sp.frakC a * S_fa := by rw [hinner]
  change |uc8ForcingFast PF ρ χ F T y (Icc s₀ s₁) s hβ| ≤
    (N.eval a * (Δ + (B * Δ)⁻¹ + (e + μ) / Δ + e + e * calS / (P * Δ))) * sp.frakC a * P * Δ
  rw [htarget_eq]
  have hmul := mul_le_mul_of_nonneg_right hN_ge_dom (show 0 ≤ sp.frakC a * S_fa by positivity)
  linarith only [hG_sum, hmul]



end ForcingFastFinal

end ThermoBlowup.Dyn.Final.B
