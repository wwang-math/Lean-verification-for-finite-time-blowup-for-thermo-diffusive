/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track B (Part 5b): B3 Headline `uc8:ambient` (`uc8_ambient_final`, Theorem A target)

Adapts `DynVIIB4b1.uc8_ambient_of` to consume:
- SEAMS S6 `FinK8a.fimiv7_identification_final`,
- SEAMS S7 Track T `FinT4a`/`FinT4b` (`uc8_initial_uniform_final`, `uc8_initial_negligible_C_final`,
  `FinT1.ct17_memLp_domain_final`, `FinT3.ct17_transfer_diff_final`) with `IsNegligible'` & `InitFormI0'`,
- SEAMS S8 `FinStmt2.fimiv7_interior_final_statement` & `FinStmt2.trajsourcev6_sharpX_final` with `CutResSmallOn'`,
- Track B `uc8_fast_final` (`FinB3a`), `uc8_exactODE_final` (`FinB4a`), `ct17_causal_final` (`FinB5a`),
- Track K (`FinK5`, `FinK7`, `KernelWindow`), Track M (`FinM5`), Track S (`FinS1a`, `FinS1b`, `FinS2b`, `FinS5b`),
delivering the Theorem A target `FinStmt2.uc8_ambient_final_statement Φ.PF ρ C χ` in exact paper cut order!
-/
import ThermoBlowup.FinStmt2
import ThermoBlowup.FinB5b1

open Real Set Filter Topology MeasureTheory Complex Metric
open ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIB ThermoBlowup.Dyn.Final
open ThermoBlowup.Dyn.Final.B.AmbHelpers
open ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.Final.B

section AmbientFinal

set_option maxHeartbeats 4000000 in
/-- **#58 Theorem `uc8:ambient` (`DynStmtR5.uc8_ambient_statement'`, UNCHANGED, D4 PRIORITY,
paper line 28759)** chaining `#41 uc8_pinned_of`, `#46 uc8_fast_of`, `#47 uc8_exactODE_of`,
`#54 uc8_trick_of`, `#55 uc8_fastcol_of`, `#56 uc8_initial_uniform`, `#57 ct17_causal_of`,
`chart_path_growth_bounds`, `chart_path_absorption`, `fimiv7_spectral_statement'`,
`fimiv7_identification_statement'`, `fimiv7_interior_statement'`, `fimiv7_unstableODE_statement'`,
and the literal Parts III–IV `Need.*` predicates (`Need.trajsourcev6_sharpX`). -/
theorem uc8_ambient_final_core {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hode : uc8_exactODE_statement'' PF ρ C χ)
    (hfast_u : uc8_fast_statement' PF C)
    (hcausal : ct17_causal_final_statement PF ρ C χ)
    (hInitU : 2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ →
      ∀ (Np : PosPoly) (ch Cf cf ηh Htarget : ℝ),
        0 < ch → 0 < Cf → 0 < cf → 0 ≤ Htarget →
        ∃ Kstar : ℝ, 0 < Kstar ∧
          ∀ C' : CutsData, C'.H ≤ Htarget → Kstar ≤ C'.Kin →
            ∃ (c : ℝ) (N : PosPoly), 0 < c ∧
              ∀ (M₀ Ng : PosPoly), ∃ βstar : ℝ, βmin ≤ βstar ∧
                ∀ (y : ChartTraj) (s₀ s₁ : ℝ),
                  ChartPathCtx ν ρ y s₀ s₁ →
                  βstar ≤ y.β s₀ →
                  (∀ s ∈ Icc s₀ s₁, βmin ≤ y.β s) →
                  ChartGaugeH1' ν ρ C'.Kminus C'.Kplus M₀ Ng y s₀ s₁ →
                  (∀ s ∈ Icc s₀ s₁, ProfileHypH1_H9 ν (y.β s) C' Np ch Cf cf ηh) →
                  (∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s, ∀ j ∈ unstableModes,
                    QualHypQ (PF.five (y.β s) hβ) j) →
                  ∀ hβ₀ : βmin ≤ y.β s₀, ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ y.β s,
                    let a₀ := refA ν (y.β s₀); let P₀ := refP ν (y.β s₀)
                    let as := refA ν (y.β s); let Ps := refP ν (y.β s)
                    let e₀ := (y.state s₀).speedE ν ρ
                    let S₀ := PF.five (y.β s₀) hβ₀; let Ss := PF.five (y.β s) hβs
                    let t := s - s₀
                    let embAug : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → AugSpace as := fun u v k =>
                      ((R10.toLpOU as (fun x => (u x : ℂ)), R10.toLpOU as (fun x => (v x : ℂ))), (k : ℂ))
                    (∀ j ∈ frameModes,
                      let Φ0 := embAug
                        (fun x => S₀.phiU j x - S₀.kMode j * refFaU ν (y.β s₀) x)
                        (fun x => S₀.phiV j x - S₀.kMode j * refFaV ν (y.β s₀) x) (S₀.kMode j)
                      let out := Ss.augSemigroup t (Ss.projStable Φ0)
                      let ϖj := frameVarpi ν (y.β s₀) (S₀.eig j) Np
                      Ss.augYNorm C'.M out ≤
                        N.eval a₀ * ϖj * e₀ * P₀ * |S₀.pinCoeff j| * Real.exp (-(c * a₀ * t)) ∧
                      ‖out.1‖ ≤
                        N.eval a₀ * ϖj * e₀ * P₀ ^ 2 * |S₀.pinCoeff j| * Real.exp (-(c * a₀ * t))) ∧
                    (let Φf := embAug
                        (fun x => S₀.phiU .fast x - S₀.kMode .fast * refFaU ν (y.β s₀) x)
                        (fun x => S₀.phiV .fast x - S₀.kMode .fast * refFaV ν (y.β s₀) x) (S₀.kMode .fast)
                     let out := Ss.augSemigroup t (Ss.projStable Φf)
                     Ss.augYNorm C'.M out ≤ N.eval a₀ * e₀ * P₀ * Real.exp (-(c * a₀ * t)) ∧
                     ‖out.1‖ ≤ N.eval a₀ * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t))) ∧
                    (let pair0 := embAug (fun x => -(refFaU ν (y.β s₀) x))
                        (fun x => -(refFaV ν (y.β s₀) x)) 1
                     let out := Ss.augSemigroup t (Ss.projStable pair0)
                     Ss.augYNorm C'.M out ≤
                       N.eval a₀ * P₀ * (Real.exp (-(Ps * t)) + e₀ * Real.exp (-(c * a₀ * t))) ∧
                     ‖out.1‖ ≤
                       N.eval a₀ * √P₀ *
                         (Real.exp (-(Ps * t)) + e₀ * P₀ ^ (3 / 2 : ℝ) * Real.exp (-(c * a₀ * t)))) ∧
                    (∀ (ρu ρv : ℝ → ℝ), IsNegligible' PF C' (y.β s₀) ρu ρv →
                      let out := Ss.augSemigroup t (Ss.projStable (embAug ρu ρv 0))
                      Ss.augYNorm C'.M out + ‖out.1‖ ≤
                        N.eval a₀ * P₀ ^ (-C'.H0) * Real.exp (-(c * a₀ * t))))
    (hInitN : 2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ →
      ∀ (M₀ Ng : PosPoly),
        ∃ (c_neg : ℝ) (N_neg : PosPoly) (βneg : ℝ), 0 < c_neg ∧ βmin ≤ βneg ∧
          ∀ (y : ChartTraj) (s₀ s₁ : ℝ),
            ChartPathCtx ν ρ y s₀ s₁ →
            βneg ≤ y.β s₀ →
            (∀ s ∈ Icc s₀ s₁, βmin ≤ y.β s) →
            ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
            ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ y.β s,
              ∀ (ρu ρv : ℝ → ℝ), IsNegligible' PF C (y.β s₀) ρu ρv →
                let a₀ := refA ν (y.β s₀); let P₀ := refP ν (y.β s₀)
                let as := refA ν (y.β s); let Ss := PF.five (y.β s) hβs
                let out := Ss.augSemigroup (s - s₀)
                  (Ss.projStable ((R10.toLpOU as (fun x => (ρu x : ℂ)),
                    R10.toLpOU as (fun x => (ρv x : ℂ))), (0 : ℂ)))
                Ss.augYNorm C.M out + ‖out.1‖ ≤
                  N_neg.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c_neg * a₀ * (s - s₀))))
    (hUnst : fimiv7_unstableODE_statement' PF ρ C.R χ)
    (hfive : Need.frozenallv4_five PF)
    (hprof : Need.profile_H1_H9_Q PF)
    (hrows1 : S.unstableparamv4_rows_part1 PF)
    (hnormsC : ct17_norms PF C)
    (hmemDom : ∃ β₁ : ℝ, βmin ≤ β₁ ∧
      ∀ (β₀ β : ℝ) (hβ₀ : βmin ≤ β₀) (hβ : βmin ≤ β), β₁ ≤ β₀ →
        let as := refA ν β
        let S₀ := PF.five β₀ hβ₀
        let Ds := PF.coupled β hβ
        let emb : (ℝ → ℝ) → (ℝ → ℝ) → H2Space as := fun u v =>
          (R10.toLpOU as (fun x => (u x : ℂ)), R10.toLpOU as (fun x => (v x : ℂ)))
        let F0 : H2Space as := emb (refFaU ν β₀) (refFaV ν β₀)
        MemLp (fun x => (refFaU ν β₀ x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (refFaV ν β₀ x : ℂ)) 2 (ouMeasure as) ∧
        F0 ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) ∧
        ∀ j ∈ unstableModes,
          MemLp (fun x => (S₀.phiU j x : ℂ)) 2 (ouMeasure as) ∧
          MemLp (fun x => (S₀.phiV j x : ℂ)) 2 (ouMeasure as) ∧
          emb (S₀.phiU j) (S₀.phiV j) ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha))
    (hsharpX : trajsourcev6_sharpX_final PF ρ C χ) :
    uc8_ambient_final_statement PF ρ C χ := by
  intro hν23 hν1 hρ hpν hχ
  have hν23le : 2 / 3 ≤ ν := hν23.le
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  have hν0 : 0 < ν := by linarith only [hν23]
  have hp1 : 1 < pExp ρ := pExp_gt_one hρ
  have hνinv_lt : ν⁻¹ < 3 / 2 := by
    rw [inv_lt_comm₀ hν0 (by norm_num : (0 : ℝ) < 3 / 2)]; linarith only [hν23]
  have hνinv_gt1 : 1 < ν⁻¹ := by rw [one_lt_inv₀ hν0]; exact hν1
  have hp32 : pExp ρ < 3 / 2 := lt_trans hpν hνinv_lt
  have hω0_pos : 0 < omega0 ρ := by unfold omega0; linarith only [hp1]
  have hω0_le2 : omega0 ρ ≤ 2 := by unfold omega0; linarith only [hp32]
  -- Extract tube-independent profile constants & polynomials `(N_ode, N_init, Nfc)` BEFORE `(M₀, ..., sp)`!
  obtain ⟨Np₀, ch₀, Cf₀, cf₀, ηh₀, hch₀, hCf₀, hcf₀, hNp₀_c0, hprof_C⟩ := hprof hν23le hν1
  have hCH0 : (0 : ℝ) ≤ C.H := by linarith only [C.hH]
  obtain ⟨N_ode, βode, _, hode_all⟩ :=
    hode hν23 hν1 hρ hpν hχ Np₀
  obtain ⟨Kstar_i, _, hInit_K⟩ :=
    hInitU hν23 hν1 hρ hpν Np₀ ch₀ Cf₀ cf₀ ηh₀ C.H hch₀ hCf₀ hcf₀ hCH0
  obtain ⟨Kf_fc, Kstar_fc, _, _, hfc_K⟩ :=
    uc8_fastcol_of PF hfive hν23le hν1 Np₀ ch₀ Cf₀ cf₀ ηh₀ C.H hch₀ hCf₀ hcf₀ hCH0
  obtain ⟨Kstar_p, _, hpin_K⟩ :=
    uc8_pinned_of PF hfive hν23le hν1 Np₀ ch₀ Cf₀ cf₀ ηh₀ C.H hch₀ hCf₀ hcf₀ hCH0
  let Kmax : ℝ := max Kstar_i (max (max Kf_fc Kstar_fc) Kstar_p)
  let C' : CutsData := enlargeCuts C Kmax
  have hK_i : Kstar_i ≤ C'.Kin := (le_max_left _ _).trans (enlargeCuts_Kin_ge_star C Kmax)
  have hK_fc1 : Kf_fc ≤ C'.Kin :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans (enlargeCuts_Kin_ge_star C Kmax)
  have hK_fc2 : Kstar_fc ≤ C'.K :=
    (((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans (enlargeCuts_Kin_ge_star C Kmax)).trans
      (C'.Kin_le_Kout.trans (by linarith only [C'.hK_ge_out]))
  have hK_p : Kstar_p ≤ C'.Kin := ((le_max_right _ _).trans (le_max_right _ _)).trans (enlargeCuts_Kin_ge_star C Kmax)
  obtain ⟨c_init, N_init, hc_init, hInit_MN⟩ := hInit_K C' le_rfl hK_i
  obtain ⟨Nfc, βfc, _, hfc_all⟩ := hfc_K C' le_rfl hK_fc1 hK_fc2
  obtain ⟨Npin, βpin, _, hpin_all⟩ := hpin_K C' le_rfl hK_p
  obtain ⟨C0, _, βfast_u, hC0, _, hfast_u_all⟩ :=
    hfast_u hν23le hν1 Np₀ ch₀ Cf₀ cf₀ ηh₀ hch₀ hCf₀ hcf₀
  obtain ⟨NFa, βFa, _, hFa_all⟩ := hnormsC
  obtain ⟨βϖ, _, hϖ_all⟩ := amb_frameVarpi_rpow_bound PF hfive hrows1 hν23 hν1 Np₀ hNp₀_c0 hω0_pos hω0_le2
  obtain ⟨_, _, _, βfive, _, _, _, hfive_all⟩ := hfive
  obtain ⟨βunst, _, hunst_all⟩ := hUnst hρ C.hR_pos hχ
  obtain ⟨βprofC, _, hprofC_all⟩ := hprof_C C
  obtain ⟨βprofC', _, hprofC'_all⟩ := hprof_C C'
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  -- Deliver tube-independent `(Nf, NX)`!
  let Nf : PosPoly := PosPoly.add N_ode (PosPoly.mul (PosPoly.const 2 (by norm_num)) (PosPoly.mul N_init Nfc))
  let NX : PosPoly := PosPoly.const 1 one_pos
  refine ⟨Nf, NX, fun M₀ Ng Nδ Nn Ncut Ninit Cstar S0 Ccap H' sp hCs hS0 hCc hH' => ?_⟩
  -- Build exponent `η`, `ξ₀ = η / 2`, `ϑo(β) = P(β)^{-ξ₀}`, `Ntube = 1`
  let m5 : ℝ := min (ν⁻¹ - 1) (1 / 2)
  let m4 : ℝ := min (pExp ρ - 1) m5
  let m3 : ℝ := min (ν⁻¹ - pExp ρ) m4
  let m2 : ℝ := min (3 / 2 - pExp ρ) m3
  let m1 : ℝ := min (omega0 ρ) m2
  let η : ℝ := (1 / 2) * m1
  have hm5_pos : 0 < m5 := lt_min (sub_pos.mpr hνinv_gt1) (by norm_num)
  have hm4_pos : 0 < m4 := lt_min (sub_pos.mpr hp1) hm5_pos
  have hm3_pos : 0 < m3 := lt_min (sub_pos.mpr hpν) hm4_pos
  have hm2_pos : 0 < m2 := lt_min (sub_pos.mpr hp32) hm3_pos
  have hη_pos : 0 < η := mul_pos (by norm_num) (lt_min hω0_pos hm2_pos)
  let ξ₀ : ℝ := η / 2
  have hξ₀_pos : 0 < ξ₀ := half_pos hη_pos
  have h2η_ω0 : 2 * η ≤ omega0 ρ := by dsimp only [η, m1]; linarith only [min_le_left (omega0 ρ) m2]
  have h2η_32 : 2 * η ≤ 3 / 2 - pExp ρ := by dsimp only [η, m1, m2]; linarith only [min_le_right (omega0 ρ) m2, min_le_left (3 / 2 - pExp ρ) m3]
  have h2η_νp : 2 * η ≤ ν⁻¹ - pExp ρ := by
    dsimp only [η, m1, m2, m3]
    linarith only [min_le_right (omega0 ρ) m2, min_le_right (3 / 2 - pExp ρ) m3, min_le_left (ν⁻¹ - pExp ρ) m4]
  have h2η_p1 : 2 * η ≤ pExp ρ - 1 := by
    dsimp only [η, m1, m2, m3, m4]
    linarith only [min_le_right (omega0 ρ) m2, min_le_right (3 / 2 - pExp ρ) m3, min_le_right (ν⁻¹ - pExp ρ) m4, min_le_left (pExp ρ - 1) m5]
  have h2η_ν1 : 2 * η ≤ ν⁻¹ - 1 := by
    dsimp only [η, m1, m2, m3, m4, m5]
    linarith only [min_le_right (omega0 ρ) m2, min_le_right (3 / 2 - pExp ρ) m3, min_le_right (ν⁻¹ - pExp ρ) m4,
      min_le_right (pExp ρ - 1) m5, min_le_left (ν⁻¹ - 1) (1 / 2 : ℝ)]
  have h2η_half : 2 * η ≤ 1 / 2 := by
    dsimp only [η, m1, m2, m3, m4, m5]
    linarith only [min_le_right (omega0 ρ) m2, min_le_right (3 / 2 - pExp ρ) m3, min_le_right (ν⁻¹ - pExp ρ) m4,
      min_le_right (pExp ρ - 1) m5, min_le_right (ν⁻¹ - 1) (1 / 2 : ℝ)]
  have hξ₀_le1 : ξ₀ ≤ 1 := by dsimp only [ξ₀]; linarith only [h2η_half]
  -- Coarse tube parameters `tp` induced by `sp`
  let tp : CoarseTubeParams :=
    { CD := sp.CD, CZ := sp.CZ, CP := sp.CP, K := sp.K, K1 := sp.K1,
      Qstar := PosPoly.const 2 (by norm_num), Xstar := sp.Xstar }
  -- Instantiate all tube-dependent theorems
  obtain ⟨βinit, _, hInit_all⟩ := hInit_MN M₀ Ng
  obtain ⟨c_neg, N_neg, βneg, hc_neg, _, hNeg_all⟩ :=
    hInitN hν23 hν1 hρ hpν M₀ Ng
  let c_comb : ℝ := min (min c_init c_neg) 1
  have hc_comb : 0 < c_comb := lt_min (lt_min hc_init hc_neg) one_pos
  have hc_comb_init : c_comb ≤ c_init := (min_le_left _ _).trans (min_le_left _ _)
  have hc_comb_neg : c_comb ≤ c_neg := (min_le_left _ _).trans (min_le_right _ _)
  have hc_comb_le1 : c_comb ≤ 1 := min_le_right _ _
  obtain ⟨_, hct17_part2⟩ := hcausal hν23 hν1 hρ hpν hχ
  obtain ⟨Nθ, βct, _, hct_all⟩ := hct17_part2 M₀ Ng Nδ Nn Ncut Cstar S0 Ccap H' tp hCs hS0 hCc (by linarith only [hH'])
  obtain ⟨Nsharp, βshX, _, hshX_all⟩ := hsharpX hν23 hν1 hρ hpν hχ M₀ Ng Nδ Nn Ncut Cstar S0 Ccap H' sp hCs hS0 hCc hH'
  obtain ⟨βg, _, _, hg_all⟩ := chart_path_growth_bounds (M₀ := M₀) (Ng := Ng) hν12 hν1 hρ hpν C.hKminus_pos C.hKmp
  obtain ⟨βabs, _, habs_all⟩ := chart_path_absorption (M₀ := M₀) (Ng := Ng) (Q := sp.Pf)
    hν12 hν1 hρ hpν C.hKminus_pos C.hKmp hc_comb (by norm_num : (0 : ℝ) ≤ 7)
  obtain ⟨_, hce_hi_pos, _, βsp, _, hsp_all⟩ :=
    chart_speed_bounds_explicit hν12 hν1 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨βtrC, _, htrC_all⟩ := hmemDom
  let ce_hi : ℝ := 8 * (pExp ρ)⁻¹ * ((ρ : ℝ) * C.Kplus) ^ pExp ρ
  have hce_hi : 0 < ce_hi := hce_hi_pos
  let cM0 : ℝ := M₀.coeff 0
  have hcM0 : 0 < cM0 := M₀.pos_zero
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKp0 : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  let cBlo : ℝ := ((ρ : ℝ) * C.Kplus) ^ (-pExp ρ)
  have hcBlo : 0 < cBlo := Real.rpow_pos_of_pos (mul_pos hρ0 hKp0) _
  obtain ⟨βsm, hβsm⟩ := ambient_decay_thresholds hν12 hν1 hp1 M₀ Np₀ N_ode N_init N_neg Nfc Npin NFa Nθ Nsharp sp
    hξ₀_pos hce_hi hcM0 hcBlo hC0
  -- Pack all thresholds into one opaque `βstar`
  obtain ⟨βstar, hβstar_min, hβ_pack⟩ : ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ β, βstar ≤ β →
        (βode ≤ β ∧ βfc ≤ β ∧ βpin ≤ β ∧ βfast_u ≤ β ∧ βFa ≤ β ∧ βfive ≤ β ∧ βunst ≤ β) ∧
        (βprofC ≤ β ∧ βprofC' ≤ β ∧ βsc ≤ β ∧ βϖ ≤ β ∧ βinit ≤ β ∧ βneg ≤ β ∧ βct ≤ β) ∧
        (βshX ≤ β ∧ βg ≤ β ∧ βabs ≤ β ∧ βsp ≤ β ∧ βtrC ≤ β ∧ βsm ≤ β) := by
    let b1 := max (max (max βmin βode) (max βfc βpin)) (max (max βfast_u βFa) (max βfive βunst))
    let b2 := max (max (max βprofC βprofC') (max βsc βϖ)) (max (max βinit βneg) βct)
    let b3 := max (max (max βshX βg) (max βabs βsp)) (max βtrC βsm)
    refine ⟨max b1 (max b2 b3), le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _),
      fun β hβ => ?_⟩
    have hb1 : b1 ≤ β := (le_max_left _ _).trans hβ
    have hb2 : b2 ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
    have hb3 : b3 ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hb1
    · exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hb1
    · exact ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hb1
    · exact ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hb1
    · exact ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hb1
    · exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hb1
    · exact ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hb1
    · exact ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hb2
    · exact ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hb2
    · exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hb2
    · exact ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hb2
    · exact ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hb2
    · exact ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hb2
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans hb2
    · exact ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hb3
    · exact ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hb3
    · exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hb3
    · exact ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hb3
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hb3
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans hb3
  let ϑo : ℝ → ℝ := fun β => (refP ν β) ^ (-ξ₀)
  let Ntube : PosPoly := PosPoly.const 1 one_pos
  refine ⟨ϑo, ξ₀, Ntube, βstar, tendsto_vartheta_frakC hν12 hν1 hξ₀_pos sp, hξ₀_pos, hβstar_min,
    fun F₀ T₀ F T τmax y s₀ s₁ α₁ α₂ αf hCtx hF₀ hT₀ hβ₀ hH1 hH2 hCut hH3 hST hInit => ?_⟩
  have hs₀_mem : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hCtx.s₀_lt_s₁.le⟩
  have hβ_mono : MonotoneOn y.β (Icc s₀ s₁) := beta_monoOn_of_pathCtx hCtx.toChartPathCtx hH1
  have hβ_ge_star : ∀ s ∈ Icc s₀ s₁, βstar ≤ y.β s := fun s hs => hβ₀.trans (hβ_mono hs₀_mem hs hs.1)
  have hβ_min_all : ∀ s ∈ Icc s₀ s₁, βmin ≤ y.β s := fun s hs => hβstar_min.trans (hβ_ge_star s hs)
  have hβ₀_min : βmin ≤ y.β s₀ := hβ_min_all s₀ hs₀_mem
  obtain ⟨⟨hβ₀_ode, hβ₀_fc, hβ₀_pin, hβ₀_fu, hβ₀_Fa, hβ₀_five, hβ₀_unst⟩,
    ⟨hβ₀_pC, hβ₀_pC', hβ₀_sc, hβ₀_ϖ, hβ₀_init, hβ₀_neg, hβ₀_ct⟩,
    ⟨hβ₀_shX, hβ₀_g, hβ₀_abs, hβ₀_sp, hβ₀_trC, hβ₀_sm⟩⟩ := hβ_pack (y.β s₀) hβ₀
  -- Convert `SharpTube'` to `CoarseTube'` for `#57 ct17_causal_of`
  have hCoarse : CoarseTube' PF ρ C χ M₀ tp F T y s₀ s₁ := fun s hs hβs => by
    have hst := hST s hs hβs
    have hp := hβ_pack (y.β s) (hβ_ge_star s hs)
    have hsc := hsc_all (y.β s) hp.2.1.2.2.1
    have hsm := hβsm (y.β s) hp.2.2.2.2.2.2.2
    have ha0 : 0 < refA ν (y.β s) := by linarith only [hsc.1]
    have hP8 : 10 ^ 8 ≤ refP ν (y.β s) := hsc.2.2.2.2.1
    have hΔ_half : deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ≤ 1 / 2 := by
      unfold deltaScale; rw [show (1 : ℝ) - pExp ρ = -(pExp ρ - 1) by ring]; exact hsm.1
    have hPs_le1 : sp.Ps.recip (refA ν (y.β s)) ≤ 1 := by
      unfold PosPoly.recip
      have h1 : 1 ≤ sp.Ps.eval (refA ν (y.β s)) := by
        have h0 : 0 ∈ Finset.range (sp.Ps.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
        have hle : sp.Ps.coeff 0 ≤ sp.Ps.eval (refA ν (y.β s)) := by
          unfold PosPoly.eval
          simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => sp.Ps.coeff k * (refA ν (y.β s)) ^ k)
            (fun k _ => mul_nonneg (sp.Ps.nonneg k) (pow_nonneg ha0.le k)) h0
        exact sp.hPs1.trans hle
      exact inv_le_one_of_one_le₀ h1
    have hPamp_le1 : sp.Pamp.recip (refA ν (y.β s)) ≤ 1 := by
      unfold PosPoly.recip
      have h1 : 1 ≤ sp.Pamp.eval (refA ν (y.β s)) := by
        have h0 : 0 ∈ Finset.range (sp.Pamp.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
        have hle : sp.Pamp.coeff 0 ≤ sp.Pamp.eval (refA ν (y.β s)) := by
          unfold PosPoly.eval
          simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => sp.Pamp.coeff k * (refA ν (y.β s)) ^ k)
            (fun k _ => mul_nonneg (sp.Pamp.nonneg k) (pow_nonneg ha0.le k)) h0
        exact sp.hPamp1.trans hle
      exact inv_le_one_of_one_le₀ h1
    have hβpos : 0 < y.β s := lt_trans zero_lt_one (hCtx.β_gt_one s hs)
    have hΔpos : 0 < deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) :=
      mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβpos _)
    have hS_le : ambientS (refP ν (y.β s)) (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) ≤
        refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) := by
      unfold ambientS
      have hPΔ : 0 ≤ refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) :=
        mul_nonneg (by linarith only [hP8]) hΔpos.le
      have h1 : refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ^ 2 ≤
          (1 / 2) * (refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) := by
        nlinarith only [hΔ_half, hPΔ]
      nlinarith only [hP8, hΔpos, h1]
    refine ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1, ?_, ?_⟩
    · have hq := add_le_add hst.2.2.2.2.2.2.2.2.1 hst.2.2.2.2.2.2.2.2.2.1
      dsimp only [ChartTraj.state, ChartState.a, ChartState.P, ChartState.β] at hq ⊢
      have hsum : sp.Ps.recip (refA ν (y.β s)) + sp.Pamp.recip (refA ν (y.β s)) ≤ tp.Qstar.eval (refA ν (y.β s)) := by
        dsimp only [tp]; rw [PosPoly.eval_const]; linarith only [hPs_le1, hPamp_le1]
      have hPΔ_nn : 0 ≤ refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) :=
        mul_nonneg (by linarith only [hP8]) hΔpos.le
      calc _ ≤ (sp.Ps.recip (refA ν (y.β s)) + sp.Pamp.recip (refA ν (y.β s))) *
              (refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) := by linarith only [hq]
        _ ≤ tp.Qstar.eval (refA ν (y.β s)) * (refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) :=
            mul_le_mul_of_nonneg_right hsum hPΔ_nn
        _ = _ := by ring
    · dsimp only [ChartTraj.state, ChartState.a, ChartState.P, ChartState.β, tp]
      exact hst.2.2.2.2.2.2.2.1.trans ((mul_le_mul_of_nonneg_left hS_le (sp.Xstar.eval_nonneg ha0.le)).trans_eq (by ring))
  -- Unpack `InitFormI0` at `s₀` and get `Ninit`-independent `|α₁|, |α₂|, |αf|, |κ₀|` bounds
  obtain ⟨κ₀, ρ₀u, ρ₀v, hNeg₀, _, hWu₀, hWv₀, hk₀_eq⟩ := hInit hβ₀_min
  set β₀ := y.β s₀; set a₀ := refA ν β₀; set P₀ := refP ν β₀
  set Δ₀ := deltaScale M₀ ρ a₀ β₀; set Δb₀ := deltaFlat ρ P₀ Δ₀; set S₀_sc := ambientS P₀ Δ₀
  set S₀ := PF.five β₀ hβ₀_min
  have hsc₀ := hsc_all β₀ hβ₀_sc
  have ha₀5 : 50000 ≤ a₀ := hsc₀.1
  have ha₀0 : 0 < a₀ := by linarith only [ha₀5]
  have hP₀8 : 10 ^ 8 ≤ P₀ := hsc₀.2.2.2.2.1
  have hP₀1 : 1 ≤ P₀ := by linarith only [hP₀8]
  have hP₀0 : 0 < P₀ := by linarith only [hP₀8]
  have hβ₀_pos : 0 < β₀ := lt_trans zero_lt_one (hCtx.β_gt_one s₀ hs₀_mem)
  have hΔ₀_pos : 0 < Δ₀ := mul_pos (M₀.eval_pos ha₀0.le) (Real.rpow_pos_of_pos hβ₀_pos _)
  have hfive₀ := hfive_all β₀ hβ₀_min hβ₀_five
  have hprofC'₀ := hprofC'_all β₀ hβ₀_min hβ₀_pC'
  have hprofC₀ := hprofC_all β₀ hβ₀_min hβ₀_pC
  have hfc₀ := hfc_all β₀ hβ₀_min hβ₀_fc hprofC'₀.1 (hprofC'₀.2.2 .fast (by simp [unstableModes]))
  have hfu₀ := hfast_u_all β₀ hβ₀_min hβ₀_fu hprofC₀.1 hprofC₀.2.1.toQualHypQ'
  have hpsi_fr₀ : ∀ j ∈ frameModes, ‖S₀.psi j‖ ≤ 2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * P₀ := fun j hj => by
    have hj_u : j ∈ unstableModes := by
      simp only [frameModes, unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj ⊢; rcases hj with rfl | rfl <;> simp
    have hp := hpin_all β₀ hβ₀_min hβ₀_pin hprofC'₀.1 j hj (hprofC'₀.2.2 j hj_u)
    have hcj : S₀.pinCoeff j = 1 := pinCoeff_frame_eq_one S₀ hj
    have hϖ := hϖ_all β₀ hβ₀_min hβ₀_ϖ j hj
    have hϖ_P : frameVarpi ν β₀ (S₀.eig j) Np₀ ≤ Np₀.eval a₀ * P₀ :=
      hϖ.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hP₀1 (by linarith only [hω0_le2])).trans_eq (Real.rpow_one _))
        (Np₀.eval_nonneg ha₀0.le))
    have hn1 : (1 / 2 : ℝ) ≤ S₀.augYNormWithDeriv C'.M (S₀.PhiAug j) (((S₀.eig j * S₀.kMode j : ℝ) : ℂ)) := by
      have h := hp.2.2.2.2.2.2.2.2.2.1; rw [hcj, abs_one] at h; linarith only [h]
    have hprod := hp.2.2.2.2.2.2.2.2.2.2.2
    have hsq1 : 1 ≤ √P₀ := by have := Real.sqrt_le_sqrt hP₀1; rwa [Real.sqrt_one] at this
    have hϖ_nn : 0 ≤ frameVarpi ν β₀ (S₀.eig j) Np₀ :=
      Real.rpow_nonneg (mul_nonneg (Np₀.eval_nonneg ha₀0.le) hP₀0.le) _
    have hdiv_le : Npin.eval a₀ * frameVarpi ν β₀ (S₀.eig j) Np₀ * a₀ / √P₀ ≤ Npin.eval a₀ * (Np₀.eval a₀ * P₀) * a₀ :=
      (div_le_self (mul_nonneg (mul_nonneg (Npin.eval_nonneg ha₀0.le) hϖ_nn) ha₀0.le) hsq1).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hϖ_P (Npin.eval_nonneg ha₀0.le)) ha₀0.le)
    nlinarith only [hn1, hprod, hdiv_le, norm_nonneg (S₀.psi j)]
  have hST₀ := hST s₀ hs₀_mem hβ₀_min
  obtain ⟨hρu_m0, hρv_m0, hα1_bd, hα2_bd, hαf_bd, hκ₀_bd⟩ :=
    init_coords_and_kappa0_bound (M₀ := M₀) (Nfc := Nfc) (Npin := Npin) (Np₀ := Np₀)
      (sp := sp) (C0 := C0) hβ₀_min ha₀5 hP₀8 hC0 hΔ₀_pos (hH3.2.2.2 hβ₀_min)
      hST₀.2.2.2.1 ⟨hST₀.2.2.2.2.2.2.2.2.2.2.1, hST₀.2.2.2.2.2.2.2.2.2.2.2.1, hST₀.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      hNeg₀.toIsNegligible hWu₀ hWv₀ hk₀_eq
      ⟨hfive₀.2.2.2.2.2.2.1, hfive₀.2.2.2.2.2.2.2.1⟩
      ⟨hfive₀.2.2.2.2.2.2.2.2.1, hfive₀.2.2.2.2.2.2.2.2.2.1⟩
      hfc₀.2.2.2.2.2.1 hfc₀.2.2.2.2.2.2 hpsi_fr₀ hfu₀.1
  -- Unpack `Need.trajsourcev6_sharpX` on `[s₀, s₁]`
  obtain ⟨hshX_int, hcont_y0, hcont_x2W, hcont_x2R, hcont_dk⟩ :=
    hshX_all F₀ T₀ F T τmax y s₀ s₁ hCtx hF₀ hT₀ hβ₀_shX hH1 hH2 hCut hH3 hST
  -- Prove all three bounds on the open interior `s ∈ Ioo s₀ s₁` first!
  have hIoo_all : ∀ s ∈ Ioo s₀ s₁, ∀ hβs : βmin ≤ y.β s,
      let ys := y.state s
      let a := ys.a ν
      let P := ys.P ν
      let Δ := deltaScale M₀ ρ a (y.β s)
      let calS := ambientS P Δ
      y0FnNorm a P C.M (profEvalE ν (y.β s)) (ys.filtWu PF ρ χ F T hβs) (ys.filtWv PF ρ χ F T hβs) +
          |y.k s| + |derivWithin y.k (Icc s₀ s₁) s| ≤
        (Nf.eval a * sp.Pf.recip a + ϑo (y.β s) * sp.frakC a) * Δ ∧
      x2Norm a (ys.filtWu PF ρ χ F T hβs) (ys.filtWv PF ρ χ F T hβs) +
          x2Norm a (ys.remRu PF ρ χ F T hβs) (ys.remRv PF ρ χ F T hβs) ≤
        Ntube.eval a * P ^ (-ξ₀) * calS := by
    intro s hs hβs
    have hs_cc : s ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hs
    obtain ⟨⟨hβs_ode, hβs_fc, hβs_pin, hβs_fu, hβs_Fa, hβs_five, hβs_unst⟩,
      ⟨hβs_pC, hβs_pC', hβs_sc, hβs_ϖ, _, _, _⟩,
      ⟨_, _, _, hβs_sp, hβs_trC, hβs_sm⟩⟩ := hβ_pack (y.β s) (hβ_ge_star s hs_cc)
    set ys := y.state s; set βs := y.β s; set as := refA ν βs; set Ps := refP ν βs; set μs := refMu ν βs
    set es := ys.speedE ν ρ; set εs := ys.eps ν ρ; set Bs := ys.B ρ
    set Δs := deltaScale M₀ ρ as βs; set calS := ambientS Ps Δs; set Δbs := deltaFlat ρ Ps Δs
    set Ds := PF.coupled βs hβs; set Ss := PF.five βs hβs; set Js := y.factorJ ν ρ s₀ s; set t := s - s₀
    have ht_pos : 0 < t := sub_pos.mpr hs.1
    have hgs := hg_all hCtx.toChartPathCtx hβ₀_g hH1 s hs_cc
    have hβ0_s : β₀ ≤ βs := hgs.1; have ha0_s : a₀ ≤ as := hgs.2.1; have hP0_s : P₀ ≤ Ps := hgs.2.2.1
    have habs_s := habs_all hCtx.toChartPathCtx hβ₀_abs hH1 s hs_cc
    have hscs := hsc_all βs hβs_sc
    have has5 : 50000 ≤ as := hscs.1; have has0 : 0 < as := by linarith only [has5]
    have hPs8 : 10 ^ 8 ≤ Ps := hscs.2.2.2.2.1
    have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
    have hPs0 : 0 < Ps := by linarith only [hPs8]
    have hsqPs0 : 0 < √Ps := Real.sqrt_pos.mpr hPs0
    have hβs_pos : 0 < βs := lt_trans zero_lt_one (hCtx.β_gt_one s hs_cc)
    have hβs1 : 1 ≤ βs := (hCtx.β_gt_one s hs_cc).le
    have hβ01 : 1 ≤ β₀ := (hCtx.β_gt_one s₀ hs₀_mem).le
    have hβsP : βs ≤ Ps := hscs.2.2.2.2.2.1
    have hβ0P : β₀ ≤ P₀ := hsc₀.2.2.2.2.2.1
    have hPs_ub : Ps ≤ 2 * βs * as := hscs.2.2.2.2.2.2.1
    have hP0_ub : P₀ ≤ 2 * β₀ * a₀ := hsc₀.2.2.2.2.2.2.1
    have hμs0 : 0 < μs := hscs.2.2.2.2.2.2.2.2.2.2.1
    have hes_nn : 0 ≤ es := (hH1 s hs_cc).2.2.1
    have hΔs_pos : 0 < Δs := mul_pos (M₀.eval_pos has0.le) (Real.rpow_pos_of_pos hβs_pos _)
    have hcalS_pos : 0 < calS := by dsimp only [calS, ambientS]; positivity
    have hS0_pos : 0 < S₀_sc := by dsimp only [S₀_sc, ambientS]; positivity
    have hJs_pos : 0 < Js := Real.exp_pos _
    have hST_s := hST s hs_cc hβs
    have hsp_s := hsp_all y (Icc s₀ s₁) s₀ s₁ hH1 s hs_cc hβs_sp
    have hsp_0 := hsp_all y (Icc s₀ s₁) s₀ s₁ hH1 s₀ hs₀_mem hβ₀_sp
    have hfive_s := hfive_all βs hβs hβs_five
    have hprofC_s := hprofC_all βs hβs hβs_pC
    have hprofC'_s := hprofC'_all βs hβs hβs_pC'
    have hFa_s := hFa_all βs hβs hβs_Fa
    have hfc_s := hfc_all βs hβs hβs_fc hprofC'_s.1 (hprofC'_s.2.2 .fast (by simp [unstableModes]))
    -- Unpack `fimiv7_unstableODE_statement'`, `ct17_causal_of`, `uc8_exactODE_of`, `Need.trajsourcev6_sharpX`
    have hUnst_s := hunst_all F₀ T₀ F T τmax y s₀ s₁ hCtx (fun r hr => (hβ_pack (y.β r) (hβ_ge_star r hr)).1.2.2.2.2.2.2) hH3 s hs hβs
    have hct_s := hct_all F₀ T₀ F T τmax y s₀ s₁ hCtx hF₀ hT₀ hβ₀_ct hH1 hH2 hCut hH3 hCoarse s hs_cc hβs
    have hode_s := hode_all F₀ T₀ F T τmax y s₀ s₁ hCtx
      (fun r hr => ⟨(hβ_pack (y.β r) (hβ_ge_star r hr)).1.1,
        (hprofC_all (y.β r) (hβ_min_all r hr) (hβ_pack (y.β r) (hβ_ge_star r hr)).2.1.1).1.1.1⟩)
      hH3 s hs hβs
    obtain ⟨hdom_intOut, hsharp_intOut, hWu_cont, hWv_cont, hdom_WX, houRep_WX⟩ := hshX_int s hs hβs
    -- `MemLp` of `refFa` at `βs` and `β₀ → βs`, and `Wu, Wv, Ru, Rv` at `βs`
    have htr_ss := htrC_all βs βs hβs hβs hβs_trC
    have htr_0s := htrC_all β₀ βs hβ₀_min hβs hβ₀_trC
    have hFaU_m : MemLp (fun x => (refFaU ν βs x : ℂ)) 2 (ouMeasure as) := htr_ss.1
    have hFaV_m : MemLp (fun x => (refFaV ν βs x : ℂ)) 2 (ouMeasure as) := htr_ss.2.1
    set Wu := ys.filtWu PF ρ χ F T hβs; set Wv := ys.filtWv PF ρ χ F T hβs
    set Ru := ys.remRu PF ρ χ F T hβs; set Rv := ys.remRv PF ρ χ F T hβs
    set WX : H2Space as := (R10.toLpOU as (fun x => (Wu x : ℂ)), R10.toLpOU as (fun x => (Wv x : ℂ)))
    have hMs_nn : 0 ≤ sp.CP.eval as * Ps * Δs := mul_nonneg (mul_nonneg (sp.CP.eval_nonneg has0.le) hPs0.le) hΔs_pos.le
    have hWu_m : MemLp (fun x => (Wu x : ℂ)) 2 (ouMeasure as) :=
      memLp_of_contOn_poly (k := 2) has0 hMs_nn hWu_cont fun x hx => by
        have h : |Wu x| + |Wv x| + |Ru x| + |Rv x| ≤ sp.CP.eval as * Ps * Δs * (1 + x) ^ 2 := hST_s.2.2.2.1 x hx
        linarith only [h, abs_nonneg (Wv x), abs_nonneg (Ru x), abs_nonneg (Rv x)]
    have hWv_m : MemLp (fun x => (Wv x : ℂ)) 2 (ouMeasure as) :=
      memLp_of_contOn_poly (k := 2) has0 hMs_nn hWv_cont fun x hx => by
        have h : |Wu x| + |Wv x| + |Ru x| + |Rv x| ≤ sp.CP.eval as * Ps * Δs * (1 + x) ^ 2 := hST_s.2.2.2.1 x hx
        linarith only [h, abs_nonneg (Wu x), abs_nonneg (Ru x), abs_nonneg (Rv x)]
    have hRu_m : MemLp (fun x => (Ru x : ℂ)) 2 (ouMeasure as) := by
      have hfun : (fun x => (Ru x : ℂ)) = fun x => (Wu x : ℂ) + (y.k s : ℂ) * (refFaU ν βs x : ℂ) := by
        funext x; have h : Wu x = Ru x - y.k s * refFaU ν βs x := rfl; push_cast [show Ru x = Wu x + y.k s * refFaU ν βs x by linarith only [h]]; ring
      rw [hfun]; exact hWu_m.add (hFaU_m.const_mul _)
    have hRv_m : MemLp (fun x => (Rv x : ℂ)) 2 (ouMeasure as) := by
      have hfun : (fun x => (Rv x : ℂ)) = fun x => (Wv x : ℂ) + (y.k s : ℂ) * (refFaV ν βs x : ℂ) := by
        funext x; have h : Wv x = Rv x - y.k s * refFaV ν βs x := rfl; push_cast [show Rv x = Wv x + y.k s * refFaV ν βs x by linarith only [h]]; ring
      rw [hfun]; exact hWv_m.add (hFaV_m.const_mul _)
    -- Key decomposition of `(WX, y.k s)` and `(Ps : ℂ) * Ss.ellCLM WX = (derivWithin y.k : ℂ)`
    let fCausal : ℝ → AugSpace as := fun r =>
      if hr : βmin ≤ y.β r then
        Ss.causalKernel (s - r) (frozenForcingF' PF ρ χ F T y (Icc s₀ s₁) s₀ s r hβs hr)
      else 0
    let intOut : AugSpace as := ∫ r in Icc s₀ s, fCausal r
    let barState0 : AugSpace as :=
      ((R10.toLpOU as (fun x => ((y.state s₀).filtWu PF ρ χ F T hβ₀_min x : ℂ)),
        R10.toLpOU as (fun x => ((y.state s₀).filtWv PF ρ χ F T hβ₀_min x : ℂ))), (y.k s₀ : ℂ))
    let init : AugSpace as := Ss.augSemigroup t (Ss.projStable barState0)
    let u1 : AugSpace as := (((ys.frameA PF ρ χ F T hβs .frame1 / Ss.pinCoeff .frame1 : ℝ) : ℂ)) • Ss.PhiAug .frame1
    let u2 : AugSpace as := (((ys.frameA PF ρ χ F T hβs .frame2 / Ss.pinCoeff .frame2 : ℝ) : ℂ)) • Ss.PhiAug .frame2
    let uf : AugSpace as := ((ys.fastZf PF ρ χ F T hβs : ℝ) : ℂ) • Ss.PhiAug .fast
    let d1 : ℂ := ((Ss.eig .frame1 * ys.frameA PF ρ χ F T hβs .frame1 / Ss.pinCoeff .frame1 * Ss.kMode .frame1 : ℝ) : ℂ)
    let d2 : ℂ := ((Ss.eig .frame2 * ys.frameA PF ρ χ F T hβs .frame2 / Ss.pinCoeff .frame2 * Ss.kMode .frame2 : ℝ) : ℂ)
    let df : ℂ := ((Ss.eig .fast * ys.fastZf PF ρ χ F T hβs * Ss.kMode .fast : ℝ) : ℂ)
    let kDeriv_int : ℂ := (Ps : ℂ) * Ss.ellCLM intOut.1 + ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ)
    have hsplit_W : (WX, (y.k s : ℂ)) = ((Js : ℝ) : ℂ) • init + ((Js : ℝ) : ℂ) • intOut + (u1 + u2 + uf) := by
      have hu := hUnst_s.2.2
      have hbar_s : (if ht : βmin ≤ y.β s then
          ((R10.toLpOU as (fun x => ((y.state s).filtWu PF ρ χ F T ht x / y.factorJ ν ρ s₀ s : ℂ)),
            R10.toLpOU as (fun x => ((y.state s).filtWv PF ρ χ F T ht x / y.factorJ ν ρ s₀ s : ℂ))),
           ((y.k s / y.factorJ ν ρ s₀ s : ℝ) : ℂ)) else (0, 0)) =
          ((Js⁻¹ : ℝ) : ℂ) • (WX, (y.k s : ℂ)) := by
        rw [dite_eq_left_of_eq_true (eq_true hβs)]
        have h1 : (fun x => (((y.state s).filtWu PF ρ χ F T hβs x : ℂ) / (y.factorJ ν ρ s₀ s : ℂ))) =
            fun x => ((Js⁻¹ * Wu x : ℝ) : ℂ) := by
          funext x; rw [← Complex.ofReal_div, div_eq_inv_mul]
        have h2 : (fun x => (((y.state s).filtWv PF ρ χ F T hβs x : ℂ) / (y.factorJ ν ρ s₀ s : ℂ))) =
            fun x => ((Js⁻¹ * Wv x : ℝ) : ℂ) := by
          funext x; rw [← Complex.ofReal_div, div_eq_inv_mul]
        rw [h1, h2, toLpOU_smul_ne_zero (inv_ne_zero hJs_pos.ne'), toLpOU_smul_ne_zero (inv_ne_zero hJs_pos.ne')]
        ext1; · rfl
        · change ((y.k s / Js : ℝ) : ℂ) = ((Js⁻¹ : ℝ) : ℂ) * (y.k s : ℂ)
          rw [div_eq_inv_mul, Complex.ofReal_mul]
      have hbar_0 : (if ht : βmin ≤ y.β s₀ then
          ((R10.toLpOU as (fun x => ((y.state s₀).filtWu PF ρ χ F T ht x / y.factorJ ν ρ s₀ s₀ : ℂ)),
            R10.toLpOU as (fun x => ((y.state s₀).filtWv PF ρ χ F T ht x / y.factorJ ν ρ s₀ s₀ : ℂ))),
           ((y.k s₀ / y.factorJ ν ρ s₀ s₀ : ℝ) : ℂ)) else (0, 0)) = barState0 := by
        have hJ0 : y.factorJ ν ρ s₀ s₀ = 1 := by unfold ChartTraj.factorJ; simp
        rw [dite_eq_left_of_eq_true (eq_true hβ₀_min)]
        simp only [hJ0, Complex.ofReal_one, div_one]; rfl
      have hzeta : ∀ j ∈ unstableModes,
          Js * (if ht : βmin ≤ y.β s then
            (PF.five (y.β s) ht).psiFn j
              (fun x => (y.state s).remRu PF ρ χ F T ht x / y.factorJ ν ρ s₀ s)
              (fun x => (y.state s).remRv PF ρ χ F T ht x / y.factorJ ν ρ s₀ s)
          else 0) = Ss.psiFn j Ru Rv := fun j _ => by
        rw [dite_eq_left_of_eq_true (eq_true hβs)]
        have h1 : (fun x => (y.state s).remRu PF ρ χ F T hβs x / y.factorJ ν ρ s₀ s) = fun x => Js⁻¹ * Ru x := by
          funext x; rw [div_eq_inv_mul]
        have h2 : (fun x => (y.state s).remRv PF ρ χ F T hβs x / y.factorJ ν ρ s₀ s) = fun x => Js⁻¹ * Rv x := by
          funext x; rw [div_eq_inv_mul]
        rw [h1, h2, psiFn_smul_ne_zero Ss j (inv_ne_zero hJs_pos.ne'), ← mul_assoc, mul_inv_cancel₀ hJs_pos.ne', one_mul]
      dsimp only at hu
      rw [hbar_s, hbar_0] at hu
      have hmul := congrArg (((Js : ℝ) : ℂ) • ·) hu
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hJs_pos.ne', Complex.ofReal_one, one_smul,
        smul_add, smul_add, Finset.smul_sum] at hmul
      rw [hmul]
      congr 1
      unfold unstableModes
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      have hc1 : Ss.pinCoeff .frame1 = 1 := pinCoeff_frame_eq_one Ss (by simp [frameModes])
      have hc2 : Ss.pinCoeff .frame2 = 1 := pinCoeff_frame_eq_one Ss (by simp [frameModes])
      have ht1 : ((Js : ℝ) : ℂ) • ((if ht : βmin ≤ y.β s then (PF.five (y.β s) ht).psiFn .frame1
          (fun x => (y.state s).remRu PF ρ χ F T ht x / y.factorJ ν ρ s₀ s)
          (fun x => (y.state s).remRv PF ρ χ F T ht x / y.factorJ ν ρ s₀ s) else 0 : ℝ) : ℂ) • Ss.PhiAug .frame1 = u1 := by
        rw [smul_smul, ← Complex.ofReal_mul, hzeta .frame1 (by simp [unstableModes])]
        dsimp only [u1]; unfold ChartState.frameA; change _ = ((Ss.pinCoeff .frame1 * Ss.psiFn .frame1 Ru Rv / Ss.pinCoeff .frame1 : ℝ) : ℂ) • _
        rw [hc1, one_mul, div_one]
      have ht2 : ((Js : ℝ) : ℂ) • ((if ht : βmin ≤ y.β s then (PF.five (y.β s) ht).psiFn .frame2
          (fun x => (y.state s).remRu PF ρ χ F T ht x / y.factorJ ν ρ s₀ s)
          (fun x => (y.state s).remRv PF ρ χ F T ht x / y.factorJ ν ρ s₀ s) else 0 : ℝ) : ℂ) • Ss.PhiAug .frame2 = u2 := by
        rw [smul_smul, ← Complex.ofReal_mul, hzeta .frame2 (by simp [unstableModes])]
        dsimp only [u2]; unfold ChartState.frameA; change _ = ((Ss.pinCoeff .frame2 * Ss.psiFn .frame2 Ru Rv / Ss.pinCoeff .frame2 : ℝ) : ℂ) • _
        rw [hc2, one_mul, div_one]
      have htf : ((Js : ℝ) : ℂ) • ((if ht : βmin ≤ y.β s then (PF.five (y.β s) ht).psiFn .fast
          (fun x => (y.state s).remRu PF ρ χ F T ht x / y.factorJ ν ρ s₀ s)
          (fun x => (y.state s).remRv PF ρ χ F T ht x / y.factorJ ν ρ s₀ s) else 0 : ℝ) : ℂ) • Ss.PhiAug .fast = uf := by
        rw [smul_smul, ← Complex.ofReal_mul, hzeta .fast (by simp [unstableModes])]; rfl
      rw [ht1, ht2, htf]; abel
    have hdk_eq : (Ps : ℂ) * Ss.ellCLM WX = ((derivWithin y.k (Icc s₀ s₁) s : ℝ) : ℂ) := by
      have hd1 : derivWithin y.k (Icc s₀ s₁) s = ys.phik PF ρ χ F T hβs :=
        (hH3.2.2.1 s hs_cc hβs).derivWithin (hCtx.uniqueDiffOn s hs_cc)
      have hW_eq_R : WX = (R10.toLpOU as (fun x => (Ru x : ℂ)), R10.toLpOU as (fun x => (Rv x : ℂ))) -
          ((y.k s : ℝ) : ℂ) • refColAt ν βs as := by
        ext1
        · change R10.toLpOU as (fun x => (Wu x : ℂ)) = R10.toLpOU as (fun x => (Ru x : ℂ)) - ((y.k s : ℝ) : ℂ) • R10.toLpOU as (fun x => (refFaU ν βs x : ℂ))
          rw [R10.toLpOU_eq_of_memLp hWu_m, R10.toLpOU_eq_of_memLp hRu_m, R10.toLpOU_eq_of_memLp hFaU_m,
            ← MemLp.toLp_const_smul, ← MemLp.toLp_sub]; congr 1; funext x
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          change ((Ru x - y.k s * refFaU ν βs x : ℝ) : ℂ) = _; push_cast; ring
        · change R10.toLpOU as (fun x => (Wv x : ℂ)) = R10.toLpOU as (fun x => (Rv x : ℂ)) - ((y.k s : ℝ) : ℂ) • R10.toLpOU as (fun x => (refFaV ν βs x : ℂ))
          rw [R10.toLpOU_eq_of_memLp hWv_m, R10.toLpOU_eq_of_memLp hRv_m, R10.toLpOU_eq_of_memLp hFaV_m,
            ← MemLp.toLp_const_smul, ← MemLp.toLp_sub]; congr 1; funext x
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          change ((Rv x - y.k s * refFaV ν βs x : ℝ) : ℂ) = _; push_cast; ring
      rw [hd1, hW_eq_R, map_sub, map_smul, smul_eq_mul, ellCLM_toLpOU_eq_pinFnAt Ss hRv_m]
      have hell_Fa : Ss.ellCLM (refColAt ν βs as) = 1 := by
        change Ss.ellCLM (R10.toLpOU as (fun x => (refFaU ν βs x : ℂ)), R10.toLpOU as (fun x => (refFaV ν βs x : ℂ))) = 1
        rw [ellCLM_toLpOU_eq_pinFnAt Ss hFaV_m, pinFnAt_refFa_eq_one Ss Ss.hnorm_frame1, Complex.ofReal_one]
      rw [hell_Fa, mul_one]; unfold ChartState.phik; push_cast; rfl
    have hd_split : (Ps : ℂ) * Ss.ellCLM WX =
        (Ps : ℂ) * Ss.ellCLM (((Js : ℝ) : ℂ) • init).1 + ((Js : ℝ) : ℂ) * kDeriv_int +
        ((εs * y.k s : ℝ) : ℂ) + (d1 + d2 + df) := by
      have hW1 : WX = (((Js : ℝ) : ℂ) • init).1 + (((Js : ℝ) : ℂ) • intOut).1 + (u1.1 + u2.1 + uf.1) :=
        congrArg Prod.fst hsplit_W
      have he1 := ellCLM_PhiAug_eq Ss hPs0 (Ss.heig_pos .frame1 (by simp [unstableModes])) hFaV_m
      have he2 := ellCLM_PhiAug_eq Ss hPs0 (Ss.heig_pos .frame2 (by simp [unstableModes])) hFaV_m
      have hef := ellCLM_PhiAug_eq Ss hPs0 (Ss.heig_pos .fast (by simp [unstableModes])) hFaV_m
      have hatom : ((Js : ℝ) : ℂ) * ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ) = -((εs * y.k s : ℝ) : ℂ) := by
        have hr : Js * pairDefectE PF ρ χ F T y s₀ s s hβs = -(εs * y.k s) := by
          unfold pairDefectE; dsimp only [Js, εs, ys]; rw [sub_self, zero_sub]
          have hJne : y.factorJ ν ρ s₀ s ≠ 0 := hJs_pos.ne'
          field_simp [hJne]
        rw [← Complex.ofReal_mul, hr, Complex.ofReal_neg]
      rw [hW1, map_add, map_add, map_add, map_add, mul_add, mul_add, mul_add, mul_add]
      have hu1_e : (Ps : ℂ) * Ss.ellCLM u1.1 = d1 := by
        dsimp only [u1, d1]; rw [Prod.smul_fst, map_smul, smul_eq_mul, mul_left_comm, he1]; push_cast; ring
      have hu2_e : (Ps : ℂ) * Ss.ellCLM u2.1 = d2 := by
        dsimp only [u2, d2]; rw [Prod.smul_fst, map_smul, smul_eq_mul, mul_left_comm, he2]; push_cast; ring
      have huf_e : (Ps : ℂ) * Ss.ellCLM uf.1 = df := by
        dsimp only [uf, df]; rw [Prod.smul_fst, map_smul, smul_eq_mul, mul_left_comm, hef]; push_cast; ring
      have hint_e : (Ps : ℂ) * Ss.ellCLM (((Js : ℝ) : ℂ) • intOut).1 =
          ((Js : ℝ) : ℂ) * kDeriv_int + ((εs * y.k s : ℝ) : ℂ) := by
        dsimp only [kDeriv_int]; rw [Prod.smul_fst, map_smul, smul_eq_mul, mul_add, hatom]; ring
      rw [hu1_e, hu2_e, huf_e, hint_e]; ring
    -- Apply `ambient_y0C2_split` to get the 6-term `Y` inequality!
    have hdom_init : R10.pairFormDomain Ds.ha init.1 := augSemigroup_mem_pairFormDomain Ss ht_pos _
    have hdom_Jinit : R10.pairFormDomain Ds.ha (((Js : ℝ) : ℂ) • init).1 := by
      rw [Prod.smul_fst]; exact hdom_init.smul _
    have hdom_Jint : R10.pairFormDomain Ds.ha (((Js : ℝ) : ℂ) • intOut).1 := by
      rw [Prod.smul_fst]; exact hdom_intOut.smul _
    have hdom_Phi : ∀ j, R10.pairFormDomain Ds.ha (Ss.PhiAug j).1 := fun j =>
      pairFormDomain_of_ouDomain (Submodule.sub_mem _ (Ss.phi j).2 (Submodule.smul_mem _ _ Ss.hFa_dom))
    have hdom_u1 : R10.pairFormDomain Ds.ha u1.1 := by dsimp only [u1]; rw [Prod.smul_fst]; exact (hdom_Phi .frame1).smul _
    have hdom_u2 : R10.pairFormDomain Ds.ha u2.1 := by dsimp only [u2]; rw [Prod.smul_fst]; exact (hdom_Phi .frame2).smul _
    have hdom_uf : R10.pairFormDomain Ds.ha uf.1 := by dsimp only [uf]; rw [Prod.smul_fst]; exact (hdom_Phi .fast).smul _
    have hy0_LHS : y0FnNorm as Ps C.M (profEvalE ν βs) Wu Wv + |y.k s| + |derivWithin y.k (Icc s₀ s₁) s| =
        R10.y0C2Norm Ds.ha Ds.prof Ps C.M (WX, (y.k s : ℂ), (Ps : ℂ) * Ss.ellCLM WX) := by
      unfold R10.y0C2Norm
      rw [y0Norm_eq_y0FnNorm_of_real hdom_WX (fun x hx => (houRep_WX x hx).1) (fun x hx => (houRep_WX x hx).2),
        hdk_eq, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hY_6 := ambient_y0C2_split (Pr := Ds.prof) (M := C.M) hPs0 hsplit_W hd_split
      hdom_Jinit hdom_Jint hdom_u1 hdom_u2 hdom_uf
    have hstrip_ne_C : (R10.obsStrip Ps C.M).Nonempty := ⟨1, zero_le_one, by
      have h1 : 10 ^ 6 ≤ Real.log Ps := hscs.2.2.2.1.trans (Real.log_le_log hβs_pos hβsP)
      have hM1 : 1 ≤ C.M := by linarith only [C.hH, C.hKin_gt_prof, C.hM_gt_Kin]
      rw [sub_self, mul_zero, add_zero]
      nlinarith only [abs_innerC0_le, h1, hM1]⟩
    have hJinit_Y : R10.y0C2Norm Ds.ha Ds.prof Ps C.M ((((Js : ℝ) : ℂ) • init).1, (((Js : ℝ) : ℂ) • init).2,
        (Ps : ℂ) * Ss.ellCLM (((Js : ℝ) : ℂ) • init).1) ≤ Js * Ss.augYNorm C.M init := by
      have h1 := augYNorm_smul_le Ss (M := C.M) ((Js : ℝ) : ℂ) hdom_init
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hJs_pos] at h1
    have hJint_Y : R10.y0C2Norm Ds.ha Ds.prof Ps C.M ((((Js : ℝ) : ℂ) • intOut).1, (((Js : ℝ) : ℂ) • intOut).2,
        ((Js : ℝ) : ℂ) * kDeriv_int) = Js * Ss.augYNormWithDeriv C.M intOut kDeriv_int := by
      have h1 := augYNormWithDeriv_smul Ss hPs0 hstrip_ne_C ((Js : ℝ) : ℂ) intOut kDeriv_int hdom_intOut
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hJs_pos] at h1
    -- Common scale comparisons at `βs` and `β₀`
    obtain ⟨_, _, hsmY1, hsmY2, hsmY3, _, _, _, _, hsmX1, hsmX2, _, _, _, _⟩ := hβsm βs hβs_sm
    obtain ⟨_, hsm0_e1, _, _, _, hsmY4a, hsmY4b, hsmY4c, hsmY4d, _, _, hsmX3a, hsmX3b, hsmX3c, hsmX3d⟩ := hβsm β₀ hβ₀_sm
    have hfrakC_s_ge : 1 ≤ sp.frakC as ∧ sp.K.eval as ≤ sp.frakC as := by
      unfold SharpTubeParams.frakC
      have h1 := sp.CP.eval_nonneg has0.le; have h2 := sp.CG.eval_nonneg has0.le
      have h3 := sp.K1.eval_nonneg has0.le; have h4 := sp.Xstar.eval_nonneg has0.le
      have h5 := sp.CD.eval_nonneg has0.le; have h6 := sp.CZ.eval_nonneg has0.le; have h7 := sp.K.eval_nonneg has0.le
      have hsq : 1 + sp.K.eval as ≤ (1 + sp.CD.eval as + sp.CZ.eval as + sp.K.eval as + 1) ^ 2 := by nlinarith only [h5, h6, h7]
      exact ⟨by nlinarith only [h1, h2, h3, h4, hsq], by nlinarith only [h1, h2, h3, h4, hsq]⟩
    have htp_le_4sp : tp.frakC as ≤ 4 * sp.frakC as := by
      unfold CoarseTubeParams.frakC SharpTubeParams.frakC; dsimp only [tp]; rw [PosPoly.eval_const]
      have h1 := sp.CP.eval_nonneg has0.le; have h2 := sp.CG.eval_nonneg has0.le
      have h3 := sp.K1.eval_nonneg has0.le; have h4 := sp.Xstar.eval_nonneg has0.le
      have h5 := sp.CD.eval_nonneg has0.le; have h6 := sp.CZ.eval_nonneg has0.le; have h7 := sp.K.eval_nonneg has0.le
      nlinarith only [h1, h2, h3, h4, h5, h6, h7]
    have hβ_P_rpow : ∀ {β P a : ℝ}, 1 ≤ β → β ≤ P → P ≤ 2 * β * a → 1 ≤ a →
        P ^ (-ξ₀) ≤ β ^ (-ξ₀) ∧ β ^ (-ξ₀) ≤ 2 * (1 + a) * P ^ (-ξ₀) := fun {β P a} hβ1' hβP' hPub' ha1' => by
      have hβp : 0 < β := by linarith only [hβ1']
      have hPp : 0 < P := lt_of_lt_of_le hβp hβP'
      refine ⟨Real.rpow_le_rpow_of_nonpos hβp hβP' (by linarith only [hξ₀_pos]), ?_⟩
      have h1 : P ^ ξ₀ ≤ (2 * (1 + a)) * β ^ ξ₀ := by
        have h2a1 : 1 ≤ 2 * (1 + a) := by linarith only [ha1']
        have hP2 : P ≤ (2 * (1 + a)) * β := by nlinarith only [hPub', hβ1']
        calc P ^ ξ₀ ≤ ((2 * (1 + a)) * β) ^ ξ₀ := Real.rpow_le_rpow hPp.le hP2 hξ₀_pos.le
          _ = (2 * (1 + a)) ^ ξ₀ * β ^ ξ₀ := Real.mul_rpow (by linarith only [h2a1]) hβp.le
          _ ≤ (2 * (1 + a)) * β ^ ξ₀ := mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le h2a1 hξ₀_le1).trans_eq (Real.rpow_one _)) (Real.rpow_nonneg hβp.le _)
      rw [Real.rpow_neg hβp.le, Real.rpow_neg hPp.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hPp _)]
      calc (β ^ ξ₀)⁻¹ * P ^ ξ₀
          ≤ (β ^ ξ₀)⁻¹ * (2 * (1 + a) * β ^ ξ₀) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.rpow_nonneg hβp.le _))
        _ = 2 * (1 + a) * ((β ^ ξ₀)⁻¹ * β ^ ξ₀) := by ring
        _ = 2 * (1 + a) := by rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hβp _).ne', mul_one]
    have hβs_P := hβ_P_rpow hβs1 hβsP hPs_ub (by linarith only [has5])
    have hβ0_P := hβ_P_rpow hβ01 hβ0P hP0_ub (by linarith only [ha₀5])
    have hΔs_lo : cM0 * βs ^ (1 - pExp ρ) ≤ Δs ∧ cM0 * Ps ^ (1 - pExp ρ) ≤ Δs := by
      have hM : cM0 ≤ M₀.eval as := by
        dsimp only [cM0]; unfold PosPoly.eval
        simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => M₀.coeff k * as ^ k)
          (fun k _ => mul_nonneg (M₀.nonneg k) (pow_nonneg has0.le k)) (Finset.mem_range.mpr (Nat.succ_pos _))
      have h1 : cM0 * βs ^ (1 - pExp ρ) ≤ Δs := mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hβs_pos.le _)
      have h2 : Ps ^ (1 - pExp ρ) ≤ βs ^ (1 - pExp ρ) := Real.rpow_le_rpow_of_nonpos hβs_pos hβsP (by linarith only [hp1])
      exact ⟨h1, (mul_le_mul_of_nonneg_left h2 hcM0.le).trans h1⟩
    have hΔ0_lo : cM0 * β₀ ^ (1 - pExp ρ) ≤ Δ₀ ∧ cM0 * P₀ ^ (1 - pExp ρ) ≤ Δ₀ := by
      have hM : cM0 ≤ M₀.eval a₀ := by
        dsimp only [cM0]; unfold PosPoly.eval
        simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => M₀.coeff k * a₀ ^ k)
          (fun k _ => mul_nonneg (M₀.nonneg k) (pow_nonneg ha₀0.le k)) (Finset.mem_range.mpr (Nat.succ_pos _))
      have h1 : cM0 * β₀ ^ (1 - pExp ρ) ≤ Δ₀ := mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hβ₀_pos.le _)
      have h2 : P₀ ^ (1 - pExp ρ) ≤ β₀ ^ (1 - pExp ρ) := Real.rpow_le_rpow_of_nonpos hβ₀_pos hβ0P (by linarith only [hp1])
      exact ⟨h1, (mul_le_mul_of_nonneg_left h2 hcM0.le).trans h1⟩
    have hcalS_lo : cM0 ^ 2 ≤ calS := by
      have h1 : cM0 ^ 2 * Ps ^ (3 - 2 * pExp ρ) ≤ Ps * Δs ^ 2 := by
        have hsq : (cM0 * Ps ^ (1 - pExp ρ)) ^ 2 ≤ Δs ^ 2 := pow_le_pow_left₀ (by positivity) hΔs_lo.2 2
        have hp_e : Ps * (Ps ^ (1 - pExp ρ)) ^ 2 = Ps ^ (3 - 2 * pExp ρ) := by
          calc Ps * (Ps ^ (1 - pExp ρ)) ^ 2
              = Ps ^ (1 : ℝ) * (Ps ^ (1 - pExp ρ) * Ps ^ (1 - pExp ρ)) := by rw [Real.rpow_one, sq]
            _ = Ps ^ (1 + ((1 - pExp ρ) + (1 - pExp ρ))) := by rw [← Real.rpow_add hPs0, ← Real.rpow_add hPs0]
            _ = Ps ^ (3 - 2 * pExp ρ) := by congr 1; ring
        calc cM0 ^ 2 * Ps ^ (3 - 2 * pExp ρ) = cM0 ^ 2 * (Ps * (Ps ^ (1 - pExp ρ)) ^ 2) := by rw [hp_e]
          _ = Ps * (cM0 * Ps ^ (1 - pExp ρ)) ^ 2 := by ring
          _ ≤ Ps * Δs ^ 2 := mul_le_mul_of_nonneg_left hsq hPs0.le
      have h2 : 1 ≤ Ps ^ (3 - 2 * pExp ρ) := Real.one_le_rpow hPs1 (by linarith only [hp32])
      have h3 : cM0 ^ 2 ≤ cM0 ^ 2 * Ps ^ (3 - 2 * pExp ρ) := le_mul_of_one_le_right (sq_nonneg _) h2
      have h4 : Ps * Δs ^ 2 ≤ calS := by dsimp only [calS, ambientS]; linarith only [hΔs_pos]
      linarith only [h1, h3, h4]
    have hS0_lo : cM0 ^ 2 ≤ S₀_sc := by
      have h1 : cM0 ^ 2 * P₀ ^ (3 - 2 * pExp ρ) ≤ P₀ * Δ₀ ^ 2 := by
        have hsq : (cM0 * P₀ ^ (1 - pExp ρ)) ^ 2 ≤ Δ₀ ^ 2 := pow_le_pow_left₀ (by positivity) hΔ0_lo.2 2
        have hp_e : P₀ * (P₀ ^ (1 - pExp ρ)) ^ 2 = P₀ ^ (3 - 2 * pExp ρ) := by
          calc P₀ * (P₀ ^ (1 - pExp ρ)) ^ 2
              = P₀ ^ (1 : ℝ) * (P₀ ^ (1 - pExp ρ) * P₀ ^ (1 - pExp ρ)) := by rw [Real.rpow_one, sq]
            _ = P₀ ^ (1 + ((1 - pExp ρ) + (1 - pExp ρ))) := by rw [← Real.rpow_add hP₀0, ← Real.rpow_add hP₀0]
            _ = P₀ ^ (3 - 2 * pExp ρ) := by congr 1; ring
        calc cM0 ^ 2 * P₀ ^ (3 - 2 * pExp ρ) = cM0 ^ 2 * (P₀ * (P₀ ^ (1 - pExp ρ)) ^ 2) := by rw [hp_e]
          _ = P₀ * (cM0 * P₀ ^ (1 - pExp ρ)) ^ 2 := by ring
          _ ≤ P₀ * Δ₀ ^ 2 := mul_le_mul_of_nonneg_left hsq hP₀0.le
      have h2 : 1 ≤ P₀ ^ (3 - 2 * pExp ρ) := Real.one_le_rpow hP₀1 (by linarith only [hp32])
      have h3 : cM0 ^ 2 ≤ cM0 ^ 2 * P₀ ^ (3 - 2 * pExp ρ) := le_mul_of_one_le_right (sq_nonneg _) h2
      have h4 : P₀ * Δ₀ ^ 2 ≤ S₀_sc := by dsimp only [S₀_sc, ambientS]; linarith only [hΔ₀_pos]
      linarith only [h1, h3, h4]
    have hμs_P : μs ≤ 1024 * as ^ 3 * Ps ^ (-ν⁻¹) ∧ μs ≤ 1024 * as ^ 3 * βs ^ (-pExp ρ) := by
      have h1 : μs * Ps ^ (1 / ν) ≤ 1024 * as ^ 3 := hscs.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [one_div] at h1
      have hA : μs ≤ 1024 * as ^ 3 * Ps ^ (-ν⁻¹) := by
        rw [Real.rpow_neg hPs0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hPs0 _)]; exact h1
      have hB : μs ≤ 1024 * as ^ 3 * βs ^ (-pExp ρ) := by
        have hP_ge : βs ^ (pExp ρ) ≤ Ps ^ ν⁻¹ :=
          (Real.rpow_le_rpow hβs_pos.le hβsP (by linarith only [hp1])).trans (Real.rpow_le_rpow_of_exponent_le hPs1 hpν.le)
        rw [Real.rpow_neg hβs_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hβs_pos _)]
        exact (mul_le_mul_of_nonneg_left hP_ge hμs0.le).trans h1
      exact ⟨hA, hB⟩
    have hes_ub : es ≤ ce_hi * as * βs ^ (-pExp ρ) := hsp_s.2.2.2.2.2.2.1
    have he0_ub : (y.state s₀).speedE ν ρ ≤ ce_hi * a₀ * β₀ ^ (-pExp ρ) := hsp_0.2.2.2.2.2.2.1
    have he0_le1 : (y.state s₀).speedE ν ρ ≤ 1 :=
      he0_ub.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [ha₀0] : a₀ ≤ 1 + a₀) hce_hi.le)
        (Real.rpow_nonneg hβ₀_pos.le _)).trans hsm0_e1)
    have hPf0_le1 : sp.Pf.recip a₀ ≤ 1 := by
      unfold PosPoly.recip
      have hle : sp.Pf.coeff 0 ≤ sp.Pf.eval a₀ := by
        unfold PosPoly.eval
        simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => sp.Pf.coeff k * a₀ ^ k)
          (fun k _ => mul_nonneg (sp.Pf.nonneg k) (pow_nonneg ha₀0.le k)) (Finset.mem_range.mpr (Nat.succ_pos _))
      exact inv_le_one_of_one_le₀ (sp.hPf1.trans hle)
    have hPfs_le1 : sp.Pf.recip as ≤ 1 := by
      unfold PosPoly.recip
      have hle : sp.Pf.coeff 0 ≤ sp.Pf.eval as := by
        unfold PosPoly.eval
        simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => sp.Pf.coeff k * as ^ k)
          (fun k _ => mul_nonneg (sp.Pf.nonneg k) (pow_nonneg has0.le k)) (Finset.mem_range.mpr (Nat.succ_pos _))
      exact inv_le_one_of_one_le₀ (sp.hPf1.trans hle)
    -- Absorption helpers from `chart_path_absorption` (`0 ≤ ξ₀ ≤ 7`)
    have habs_Δ : Js * P₀ ^ (-ξ₀) * Δ₀ * Real.exp (-(c_comb * a₀ * t)) ≤ Ps ^ (-ξ₀) * Δs := by
      have hrat1 : 1 ≤ Ps / P₀ := (one_le_div hP₀0).mpr hP0_s
      have hpow : (Ps / P₀) ^ ξ₀ ≤ (Ps / P₀) ^ (7 : ℝ) := Real.rpow_le_rpow_of_exponent_le hrat1 (by linarith only [hξ₀_le1])
      have h1 : Js * (Ps / P₀) ^ ξ₀ * (Δ₀ / Δs) * Real.exp (-(c_comb * a₀ * t)) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hJs_pos.le)
          (div_nonneg hΔ₀_pos.le hΔs_pos.le)) (Real.exp_pos _).le).trans habs_s.1
      have hrp : P₀ ^ (-ξ₀) = (Ps / P₀) ^ ξ₀ * Ps ^ (-ξ₀) := by
        rw [Real.div_rpow hPs0.le hP₀0.le, Real.rpow_neg hP₀0.le, Real.rpow_neg hPs0.le]
        have hne : Ps ^ ξ₀ ≠ 0 := (Real.rpow_pos_of_pos hPs0 _).ne'
        field_simp [hne]
      calc Js * P₀ ^ (-ξ₀) * Δ₀ * Real.exp (-(c_comb * a₀ * t))
          = (Js * (Ps / P₀) ^ ξ₀ * (Δ₀ / Δs) * Real.exp (-(c_comb * a₀ * t))) * (Ps ^ (-ξ₀) * Δs) := by
            rw [hrp]; field_simp [hΔs_pos.ne']
        _ ≤ 1 * (Ps ^ (-ξ₀) * Δs) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = Ps ^ (-ξ₀) * Δs := one_mul _
    have habs_S : Js * P₀ ^ (-ξ₀) * S₀_sc * Real.exp (-(c_comb * a₀ * t)) ≤ Ps ^ (-ξ₀) * calS := by
      have hrat1 : 1 ≤ Ps / P₀ := (one_le_div hP₀0).mpr hP0_s
      have hpow : (Ps / P₀) ^ ξ₀ ≤ (Ps / P₀) ^ (7 : ℝ) := Real.rpow_le_rpow_of_exponent_le hrat1 (by linarith only [hξ₀_le1])
      have h1 : Js * (Ps / P₀) ^ ξ₀ * (S₀_sc / calS) * Real.exp (-(c_comb * a₀ * t)) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hJs_pos.le)
          (div_nonneg hS0_pos.le hcalS_pos.le)) (Real.exp_pos _).le).trans habs_s.2.1
      have hrp : P₀ ^ (-ξ₀) = (Ps / P₀) ^ ξ₀ * Ps ^ (-ξ₀) := by
        rw [Real.div_rpow hPs0.le hP₀0.le, Real.rpow_neg hP₀0.le, Real.rpow_neg hPs0.le]
        have hne : Ps ^ ξ₀ ≠ 0 := (Real.rpow_pos_of_pos hPs0 _).ne'
        field_simp [hne]
      calc Js * P₀ ^ (-ξ₀) * S₀_sc * Real.exp (-(c_comb * a₀ * t))
          = (Js * (Ps / P₀) ^ ξ₀ * (S₀_sc / calS) * Real.exp (-(c_comb * a₀ * t))) * (Ps ^ (-ξ₀) * calS) := by
            rw [hrp]; field_simp [hcalS_pos.ne']
        _ ≤ 1 * (Ps ^ (-ξ₀) * calS) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = Ps ^ (-ξ₀) * calS := one_mul _
    have hexp_Ps_c : Real.exp (-(Ps * t)) ≤ Real.exp (-(c_comb * a₀ * t)) := by
      apply Real.exp_le_exp.mpr
      have haP₀ : a₀ ≤ P₀ := by
        have h1 : (a₀ / 2) ^ 2 / 2 ≤ Real.exp (a₀ / 2) := by
          have := Real.sum_le_exp_of_nonneg (show 0 ≤ a₀ / 2 by positivity) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this, ha₀0]
        nlinarith only [h1, hsc₀.2.2.2.2.2.2.2.1, ha₀5]
      have h1 : c_comb * a₀ ≤ Ps := by nlinarith only [hc_comb_le1, haP₀, hP0_s, ha₀0]
      have h2 := mul_le_mul_of_nonneg_right h1 ht_pos.le
      linarith only [h2]
    -- Unpack `uc8_initial_uniform` on `C'` and `uc8_initial_negligible_C` on `C`
    have hInit_s := hInit_all y s₀ s₁ hCtx.toChartPathCtx hβ₀_init hβ_min_all hH1
      (fun r hr => (hprofC'_all (y.β r) (hβ_min_all r hr) (hβ_pack (y.β r) (hβ_ge_star r hr)).2.1.2.1).1)
      (fun r hr hβr j hj => (hprofC'_all (y.β r) hβr (hβ_pack (y.β r) (hβ_ge_star r hr)).2.1.2.1).2.2 j hj)
      hβ₀_min s hs_cc hβs
    have hNeg_s := hNeg_all y s₀ s₁ hCtx.toChartPathCtx hβ₀_neg hβ_min_all hH1 s hs_cc hβs ρ₀u ρ₀v hNeg₀
    -- Decompose `barState0` into the 5 pieces of `InitFormI0` in `AugSpace as`!
    let embAug : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → AugSpace as := fun u v k =>
      ((R10.toLpOU as (fun x => (u x : ℂ)), R10.toLpOU as (fun x => (v x : ℂ))), (k : ℂ))
    let Φ0_1 := embAug (fun x => S₀.phiU .frame1 x - S₀.kMode .frame1 * refFaU ν β₀ x)
      (fun x => S₀.phiV .frame1 x - S₀.kMode .frame1 * refFaV ν β₀ x) (S₀.kMode .frame1)
    let Φ0_2 := embAug (fun x => S₀.phiU .frame2 x - S₀.kMode .frame2 * refFaU ν β₀ x)
      (fun x => S₀.phiV .frame2 x - S₀.kMode .frame2 * refFaV ν β₀ x) (S₀.kMode .frame2)
    let Φ0_f := embAug (fun x => S₀.phiU .fast x - S₀.kMode .fast * refFaU ν β₀ x)
      (fun x => S₀.phiV .fast x - S₀.kMode .fast * refFaV ν β₀ x) (S₀.kMode .fast)
    let pair0 := embAug (fun x => -(refFaU ν β₀ x)) (fun x => -(refFaV ν β₀ x)) 1
    let ρ0_aug := embAug ρ₀u ρ₀v 0
    have hbar0_eq : barState0 = (α₁ : ℂ) • Φ0_1 + (α₂ : ℂ) • Φ0_2 + (αf : ℂ) • Φ0_f + (κ₀ : ℂ) • pair0 + ρ0_aug := by
      have hFaU0_m : MemLp (fun x => (refFaU ν β₀ x : ℂ)) 2 (ouMeasure as) := htr_0s.1
      have hFaV0_m : MemLp (fun x => (refFaV ν β₀ x : ℂ)) 2 (ouMeasure as) := htr_0s.2.1
      have hφ1_0 := htr_0s.2.2.2 .frame1 (by simp [unstableModes])
      have hφ2_0 := htr_0s.2.2.2 .frame2 (by simp [unstableModes])
      have hφf_0 := htr_0s.2.2.2 .fast (by simp [unstableModes])
      have hρu_ms : MemLp (fun x => (ρ₀u x : ℂ)) 2 (ouMeasure as) := memLp_ouMeasure_of_le ha0_s hρu_m0
      have hρv_ms : MemLp (fun x => (ρ₀v x : ℂ)) 2 (ouMeasure as) := memLp_ouMeasure_of_le ha0_s hρv_m0
      have hm_sub : ∀ {f g : ℝ → ℝ} (c : ℝ), MemLp (fun x => (f x : ℂ)) 2 (ouMeasure as) →
          MemLp (fun x => (g x : ℂ)) 2 (ouMeasure as) →
          MemLp (fun x => ((f x - c * g x : ℝ) : ℂ)) 2 (ouMeasure as) := fun c hf hg => by
        convert hf.sub (hg.const_mul (c : ℂ)) using 1; ext x; simp [Pi.sub_apply]
      have hm_neg : ∀ {f : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure as) →
          MemLp (fun x => ((-(f x) : ℝ) : ℂ)) 2 (ouMeasure as) := fun hf => by
        convert hf.neg using 1; ext x; simp
      have hm1u := hm_sub (S₀.kMode .frame1) hφ1_0.1 hFaU0_m
      have hm2u := hm_sub (S₀.kMode .frame2) hφ2_0.1 hFaU0_m
      have hmfu := hm_sub (S₀.kMode .fast) hφf_0.1 hFaU0_m
      have hmpu := hm_neg hFaU0_m
      have hm1v := hm_sub (S₀.kMode .frame1) hφ1_0.2.1 hFaV0_m
      have hm2v := hm_sub (S₀.kMode .frame2) hφ2_0.2.1 hFaV0_m
      have hmfv := hm_sub (S₀.kMode .fast) hφf_0.2.1 hFaV0_m
      have hmpv := hm_neg hFaV0_m
      have hWu0_ms : MemLp (fun x => ((y.state s₀).filtWu PF ρ χ F T hβ₀_min x : ℂ)) 2 (ouMeasure as) := by
        convert ((((hm1u.const_mul (α₁ : ℂ)).add (hm2u.const_mul (α₂ : ℂ))).add (hmfu.const_mul (αf : ℂ))).add
          (hmpu.const_mul (κ₀ : ℂ))).add hρu_ms using 1
        ext x; simp only [Pi.add_apply, hWu₀ x]; dsimp only [S₀, β₀, ChartTraj.state, ChartState.β]; push_cast; ring
      have hWv0_ms : MemLp (fun x => ((y.state s₀).filtWv PF ρ χ F T hβ₀_min x : ℂ)) 2 (ouMeasure as) := by
        convert ((((hm1v.const_mul (α₁ : ℂ)).add (hm2v.const_mul (α₂ : ℂ))).add (hmfv.const_mul (αf : ℂ))).add
          (hmpv.const_mul (κ₀ : ℂ))).add hρv_ms using 1
        ext x; simp only [Pi.add_apply, hWv₀ x]; dsimp only [S₀, β₀, ChartTraj.state, ChartState.β]; push_cast; ring
      ext1
      · ext1
        · change R10.toLpOU as (fun x => ((y.state s₀).filtWu PF ρ χ F T hβ₀_min x : ℂ)) =
            (α₁ : ℂ) • R10.toLpOU as _ + (α₂ : ℂ) • R10.toLpOU as _ + (αf : ℂ) • R10.toLpOU as _ +
            (κ₀ : ℂ) • R10.toLpOU as _ + R10.toLpOU as _
          rw [R10.toLpOU_eq_of_memLp hWu0_ms, R10.toLpOU_eq_of_memLp (a := as) hm1u,
            R10.toLpOU_eq_of_memLp (a := as) hm2u, R10.toLpOU_eq_of_memLp (a := as) hmfu,
            R10.toLpOU_eq_of_memLp (a := as) hmpu, R10.toLpOU_eq_of_memLp hρu_ms]
          rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul,
            ← MemLp.toLp_add, ← MemLp.toLp_add, ← MemLp.toLp_add, ← MemLp.toLp_add]
          congr 1; funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hWu₀ x]
          dsimp only [S₀, β₀, ChartTraj.state, ChartState.β]; push_cast; ring
        · change R10.toLpOU as (fun x => ((y.state s₀).filtWv PF ρ χ F T hβ₀_min x : ℂ)) =
            (α₁ : ℂ) • R10.toLpOU as _ + (α₂ : ℂ) • R10.toLpOU as _ + (αf : ℂ) • R10.toLpOU as _ +
            (κ₀ : ℂ) • R10.toLpOU as _ + R10.toLpOU as _
          rw [R10.toLpOU_eq_of_memLp hWv0_ms, R10.toLpOU_eq_of_memLp (a := as) hm1v,
            R10.toLpOU_eq_of_memLp (a := as) hm2v, R10.toLpOU_eq_of_memLp (a := as) hmfv,
            R10.toLpOU_eq_of_memLp (a := as) hmpv, R10.toLpOU_eq_of_memLp hρv_ms]
          rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul,
            ← MemLp.toLp_add, ← MemLp.toLp_add, ← MemLp.toLp_add, ← MemLp.toLp_add]
          congr 1; funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hWv₀ x]
          dsimp only [S₀, β₀, ChartTraj.state, ChartState.β]; push_cast; ring
      · change ((y.state s₀).k : ℂ) = (α₁ : ℂ) * (S₀.kMode .frame1 : ℂ) + (α₂ : ℂ) * (S₀.kMode .frame2 : ℂ) +
          (αf : ℂ) * (S₀.kMode .fast : ℂ) + (κ₀ : ℂ) * (1 : ℂ) + (0 : ℂ)
        rw [hk₀_eq]; dsimp only [S₀, β₀, ChartTraj.state, ChartState.β]; push_cast; ring
    let out1 : AugSpace as := Ss.augSemigroup t (Ss.projStable Φ0_1)
    let out2 : AugSpace as := Ss.augSemigroup t (Ss.projStable Φ0_2)
    let outf : AugSpace as := Ss.augSemigroup t (Ss.projStable Φ0_f)
    let outp : AugSpace as := Ss.augSemigroup t (Ss.projStable pair0)
    let outρ : AugSpace as := Ss.augSemigroup t (Ss.projStable ρ0_aug)
    have hinit_eq : init = (α₁ : ℂ) • out1 + (α₂ : ℂ) • out2 + (αf : ℂ) • outf + (κ₀ : ℂ) • outp + outρ := by
      dsimp only [init, out1, out2, outf, outp, outρ]
      rw [hbar0_eq]
      exact clm_lin5 ((Ss.augSemigroup t).comp Ss.projStable) (α₁ : ℂ) (α₂ : ℂ) (αf : ℂ) (κ₀ : ℂ)
        Φ0_1 Φ0_2 Φ0_f pair0 ρ0_aug
    have hdom_o1 : R10.pairFormDomain Ds.ha out1.1 := augSemigroup_mem_pairFormDomain Ss ht_pos _
    have hdom_o2 : R10.pairFormDomain Ds.ha out2.1 := augSemigroup_mem_pairFormDomain Ss ht_pos _
    have hdom_of : R10.pairFormDomain Ds.ha outf.1 := augSemigroup_mem_pairFormDomain Ss ht_pos _
    have hdom_op : R10.pairFormDomain Ds.ha outp.1 := augSemigroup_mem_pairFormDomain Ss ht_pos _
    have hdom_oρ : R10.pairFormDomain Ds.ha outρ.1 := augSemigroup_mem_pairFormDomain Ss ht_pos _
    have hinit_Y_tri : Ss.augYNorm C.M init ≤
        |α₁| * Ss.augYNorm C'.M out1 + |α₂| * Ss.augYNorm C'.M out2 +
        |αf| * Ss.augYNorm C'.M outf + |κ₀| * Ss.augYNorm C'.M outp + Ss.augYNorm C.M outρ := by
      rw [hinit_eq]
      exact augYNorm_lin5_le Ss hPs1 (enlargeCuts_M_ge_self C Kmax) hstrip_ne_C α₁ α₂ αf κ₀
        hdom_o1 hdom_o2 hdom_of hdom_op hdom_oρ
    have hinit_X_tri : ‖init.1‖ ≤
        |α₁| * ‖out1.1‖ + |α₂| * ‖out2.1‖ + |αf| * ‖outf.1‖ + |κ₀| * ‖outp.1‖ + ‖outρ.1‖ := by
      rw [hinit_eq]
      exact fst_norm_lin5_le α₁ α₂ αf κ₀ out1 out2 outf outp outρ
    -- Exponential rate comparisons `c_comb ≤ c_init, c_neg`
    have hexp_ci : Real.exp (-(c_init * a₀ * t)) ≤ Real.exp (-(c_comb * a₀ * t)) :=
      Real.exp_le_exp.mpr (by have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_comb_init ha₀0.le) ht_pos.le; linarith only [h])
    have hexp_cn : Real.exp (-(c_neg * a₀ * t)) ≤ Real.exp (-(c_comb * a₀ * t)) :=
      Real.exp_le_exp.mpr (by have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_comb_neg ha₀0.le) ht_pos.le; linarith only [h])
    -- Convenient `e₀ * P₀` and `P₀` power helpers at `β₀`
    have he0_P0 : (y.state s₀).speedE ν ρ * P₀ ≤ 2 * ce_hi * (1 + a₀) ^ 2 := by
      have hβp : β₀ ^ (-pExp ρ) * β₀ ≤ 1 := by
        have h1 : β₀ ^ (-pExp ρ) * β₀ = β₀ ^ (-(pExp ρ - 1)) := by
          calc β₀ ^ (-pExp ρ) * β₀ = β₀ ^ (-pExp ρ) * β₀ ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = β₀ ^ (-pExp ρ + 1) := (Real.rpow_add hβ₀_pos (-pExp ρ) 1).symm
            _ = β₀ ^ (-(pExp ρ - 1)) := by congr 1; ring
        rw [h1]; exact Real.rpow_le_one_of_one_le_of_nonpos hβ01 (by linarith only [hp1])
      calc (y.state s₀).speedE ν ρ * P₀ ≤ (ce_hi * a₀ * β₀ ^ (-pExp ρ)) * (2 * β₀ * a₀) :=
            mul_le_mul he0_ub hP0_ub hP₀0.le (by positivity)
        _ = 2 * ce_hi * a₀ ^ 2 * (β₀ ^ (-pExp ρ) * β₀) := by ring
        _ ≤ 2 * ce_hi * (1 + a₀) ^ 2 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha₀0.le (by linarith only [ha₀0]) 2) (by positivity)) hβp (by positivity) (by positivity)
        _ = 2 * ce_hi * (1 + a₀) ^ 2 := mul_one _
    have he0_div_Δ0 : (y.state s₀).speedE ν ρ / Δ₀ ≤ 2 * ce_hi * (1 + a₀) ^ 2 / cM0 * P₀ ^ (-1 : ℝ) := by
      have h1 : (y.state s₀).speedE ν ρ / Δ₀ ≤ (ce_hi * a₀ / cM0) * β₀⁻¹ := by
        rw [div_le_iff₀ hΔ₀_pos]
        have hr : β₀ ^ (-pExp ρ) = β₀⁻¹ * β₀ ^ (1 - pExp ρ) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hβ₀_pos]; congr 1; ring
        calc (y.state s₀).speedE ν ρ ≤ ce_hi * a₀ * β₀ ^ (-pExp ρ) := he0_ub
          _ = (ce_hi * a₀ / cM0) * β₀⁻¹ * (cM0 * β₀ ^ (1 - pExp ρ)) := by rw [hr]; field_simp [hcM0.ne']
          _ ≤ (ce_hi * a₀ / cM0) * β₀⁻¹ * Δ₀ := mul_le_mul_of_nonneg_left hΔ0_lo.1 (by positivity)
      have hβinv : β₀⁻¹ ≤ 2 * (1 + a₀) * P₀ ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hβ₀_pos hP₀0, one_mul]
        nlinarith only [hP0_ub, hβ₀_pos]
      calc (y.state s₀).speedE ν ρ / Δ₀ ≤ (ce_hi * a₀ / cM0) * (2 * (1 + a₀) * P₀ ^ (-1 : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_left hβinv (by positivity))
        _ ≤ 2 * ce_hi * (1 + a₀) ^ 2 / cM0 * P₀ ^ (-1 : ℝ) := by
            have hle : a₀ * (1 + a₀) ≤ (1 + a₀) ^ 2 := by nlinarith only [ha₀0]
            have h2 : ce_hi * a₀ / cM0 * (2 * (1 + a₀)) ≤ 2 * ce_hi * (1 + a₀) ^ 2 / cM0 := by
              have hm := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * ce_hi / cM0 by positivity)
              exact (le_of_eq (by ring)).trans (hm.trans (le_of_eq (by ring)))
            exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hP₀0.le (-1 : ℝ)))
    have hP0_m7_Δ0 : P₀ ^ (-7 : ℝ) ≤ cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀ := by
      have h1 : cM0 * P₀ ^ (-1 : ℝ) ≤ Δ₀ :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP₀1 (by linarith only [hp32])) hcM0.le).trans hΔ0_lo.2
      have hp : P₀ ^ (-7 : ℝ) = P₀ ^ (-6 : ℝ) * P₀ ^ (-1 : ℝ) := by rw [← Real.rpow_add hP₀0]; norm_num
      calc P₀ ^ (-7 : ℝ) = cM0⁻¹ * P₀ ^ (-6 : ℝ) * (cM0 * P₀ ^ (-1 : ℝ)) := by rw [hp]; field_simp [hcM0.ne']
        _ ≤ cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀ := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hP0_m8_Δ0 : P₀ ^ (-8 : ℝ) ≤ cM0⁻¹ * P₀ ^ (-7 : ℝ) * Δ₀ := by
      have h1 : cM0 * P₀ ^ (-1 : ℝ) ≤ Δ₀ :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP₀1 (by linarith only [hp32])) hcM0.le).trans hΔ0_lo.2
      have hp : P₀ ^ (-8 : ℝ) = P₀ ^ (-7 : ℝ) * P₀ ^ (-1 : ℝ) := by rw [← Real.rpow_add hP₀0]; norm_num
      calc P₀ ^ (-8 : ℝ) = cM0⁻¹ * P₀ ^ (-7 : ℝ) * (cM0 * P₀ ^ (-1 : ℝ)) := by rw [hp]; field_simp [hcM0.ne']
        _ ≤ cM0⁻¹ * P₀ ^ (-7 : ℝ) * Δ₀ := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hP0_mH0_8 : P₀ ^ (-C.H0) ≤ P₀ ^ (-8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP₀1 (by linarith only [C.hH0])
    have hP0_2ξ : ∀ {r : ℝ}, 2 * ξ₀ ≤ r → P₀ ^ (-r) ≤ β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀) := fun {r} hr => by
      have h1 : P₀ ^ (-r) ≤ P₀ ^ (-(2 * ξ₀)) := Real.rpow_le_rpow_of_exponent_le hP₀1 (by linarith only [hr])
      have h2 : P₀ ^ (-(2 * ξ₀)) = P₀ ^ (-ξ₀) * P₀ ^ (-ξ₀) := by rw [← Real.rpow_add hP₀0]; congr 1; ring
      exact h1.trans (by rw [h2]; exact mul_le_mul_of_nonneg_right hβ0_P.1 (Real.rpow_nonneg hP₀0.le _))
    have hPs_2ξ : ∀ {r : ℝ}, 2 * ξ₀ ≤ r → Ps ^ (-r) ≤ βs ^ (-ξ₀) * Ps ^ (-ξ₀) := fun {r} hr => by
      have h1 : Ps ^ (-r) ≤ Ps ^ (-(2 * ξ₀)) := Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith only [hr])
      have h2 : Ps ^ (-(2 * ξ₀)) = Ps ^ (-ξ₀) * Ps ^ (-ξ₀) := by rw [← Real.rpow_add hPs0]; congr 1; ring
      exact h1.trans (by rw [h2]; exact mul_le_mul_of_nonneg_right hβs_P.1 (Real.rpow_nonneg hPs0.le _))
    have hβs_2ξ : ∀ {r : ℝ}, 2 * ξ₀ ≤ r → βs ^ (-r) ≤ 2 * (1 + as) * βs ^ (-ξ₀) * Ps ^ (-ξ₀) := fun {r} hr => by
      have h1 : βs ^ (-r) ≤ βs ^ (-(2 * ξ₀)) := Real.rpow_le_rpow_of_exponent_le hβs1 (by linarith only [hr])
      have h2 : βs ^ (-(2 * ξ₀)) = βs ^ (-ξ₀) * βs ^ (-ξ₀) := by rw [← Real.rpow_add hβs_pos]; congr 1; ring
      calc βs ^ (-r) ≤ βs ^ (-ξ₀) * βs ^ (-ξ₀) := h1.trans_eq h2
        _ ≤ βs ^ (-ξ₀) * (2 * (1 + as) * Ps ^ (-ξ₀)) := mul_le_mul_of_nonneg_left hβs_P.2 (Real.rpow_nonneg hβs_pos.le _)
        _ = 2 * (1 + as) * βs ^ (-ξ₀) * Ps ^ (-ξ₀) := by ring
    have hβ0_2ξ : ∀ {r : ℝ}, 2 * ξ₀ ≤ r → β₀ ^ (-r) ≤ 2 * (1 + a₀) * β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀) := fun {r} hr => by
      have h1 : β₀ ^ (-r) ≤ β₀ ^ (-(2 * ξ₀)) := Real.rpow_le_rpow_of_exponent_le hβ01 (by linarith only [hr])
      have h2 : β₀ ^ (-(2 * ξ₀)) = β₀ ^ (-ξ₀) * β₀ ^ (-ξ₀) := by rw [← Real.rpow_add hβ₀_pos]; congr 1; ring
      calc β₀ ^ (-r) ≤ β₀ ^ (-ξ₀) * β₀ ^ (-ξ₀) := h1.trans_eq h2
        _ ≤ β₀ ^ (-ξ₀) * (2 * (1 + a₀) * P₀ ^ (-ξ₀)) := mul_le_mul_of_nonneg_left hβ0_P.2 (Real.rpow_nonneg hβ₀_pos.le _)
        _ = 2 * (1 + a₀) * β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀) := by ring
    -- =========================================================================
    -- PART A: `(uc8:closeY)` on `s ∈ Ioo s₀ s₁`
    -- =========================================================================
    -- (A0) Leading fast unstable term `u_f`
    have hY_uf : Ss.augYNormWithDeriv C.M uf df ≤ N_ode.eval as * sp.Pf.recip as * Δs := by
      have h1 := hode_s.2.2.2.2.1
      have h2 := hST_s.2.2.2.2.2.2.2.2.2.2.2.2.1
      calc Ss.augYNormWithDeriv C.M uf df ≤ N_ode.eval as * Ps * |ys.fastZf PF ρ χ F T hβs| := h1
        _ ≤ N_ode.eval as * Ps * (sp.Pf.recip as * Δs / Ps) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (N_ode.eval_nonneg has0.le) hPs0.le)
        _ = N_ode.eval as * sp.Pf.recip as * Δs := by field_simp [hPs0.ne']
    -- (A1) Unstable frame modes `u1 + u2 ≤ (1/4) P_s^{-ξ₀} Δ_s`
    have hY_u12 : Ss.augYNormWithDeriv C.M u1 d1 + Ss.augYNormWithDeriv C.M u2 d2 ≤
        (1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs := by
      have hfr : ∀ j ∈ frameModes,
          Ss.augYNormWithDeriv C.M
            ((((ys.frameA PF ρ χ F T hβs j / Ss.pinCoeff j : ℝ) : ℂ)) • Ss.PhiAug j)
            (((Ss.eig j * ys.frameA PF ρ χ F T hβs j / Ss.pinCoeff j * Ss.kMode j : ℝ) : ℂ)) ≤
          (if j = .frame1 then sp.eps1 else sp.eps2) *
            N_ode.eval as * Np₀.eval as * (1 + as) * βs ^ (-ξ₀) * Ps ^ (-ξ₀) * Δs := fun j hj => by
        have ho := (hode_s.2.2.2.1 j hj).1
        have hϖ := hϖ_all βs hβs hβs_ϖ j hj
        have hT8j : |ys.frameA PF ρ χ F T hβs j| ≤ (if j = .frame1 then sp.eps1 else sp.eps2) * (Δs * Ps ^ (-omega0 ρ)) := by
          simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · simp only [↓reduceIte]; exact hST_s.2.2.2.2.2.2.2.2.2.2.1
          · simp only [show ModeIdx.frame2 ≠ .frame1 by decide, ↓reduceIte]; exact hST_s.2.2.2.2.2.2.2.2.2.2.2.1
        have hpow : Ps ^ (omega0 ρ / 2) * Ps ^ (-omega0 ρ) ≤ βs ^ (-ξ₀) * Ps ^ (-ξ₀) := by
          rw [← Real.rpow_add hPs0, show omega0 ρ / 2 + -omega0 ρ = -(omega0 ρ / 2) by ring]
          exact hPs_2ξ (by dsimp only [ξ₀]; linarith only [h2η_ω0])
        have heps_nn : 0 ≤ (if j = .frame1 then sp.eps1 else sp.eps2) := by split_ifs <;> linarith only [sp.heps1, sp.heps2]
        calc _ ≤ N_ode.eval as * (Np₀.eval as * Ps ^ (omega0 ρ / 2)) * (1 + as) *
                ((if j = .frame1 then sp.eps1 else sp.eps2) * (Δs * Ps ^ (-omega0 ρ))) :=
              ho.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hϖ (N_ode.eval_nonneg has0.le))
                (by linarith only [has0] : as ≤ 1 + as) has0.le (by have := N_ode.eval_nonneg has0.le; have := Np₀.eval_nonneg has0.le; positivity))
                hT8j (abs_nonneg _) (by have := N_ode.eval_nonneg has0.le; have := Np₀.eval_nonneg has0.le; positivity))
          _ = (if j = .frame1 then sp.eps1 else sp.eps2) * N_ode.eval as * Np₀.eval as * (1 + as) *
                (Ps ^ (omega0 ρ / 2) * Ps ^ (-omega0 ρ)) * Δs := by ring
          _ ≤ (if j = .frame1 then sp.eps1 else sp.eps2) * N_ode.eval as * Np₀.eval as * (1 + as) *
                (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) * Δs :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
                (by have := N_ode.eval_nonneg has0.le; have := Np₀.eval_nonneg has0.le; positivity)) hΔs_pos.le
          _ = _ := by ring
      have h1 := hfr .frame1 (by simp [frameModes]); simp only [↓reduceIte] at h1
      have h2 := hfr .frame2 (by simp [frameModes]); simp only [show ModeIdx.frame2 ≠ .frame1 by decide, ↓reduceIte] at h2
      have hsum : Ss.augYNormWithDeriv C.M u1 d1 + Ss.augYNormWithDeriv C.M u2 d2 ≤
          ((sp.eps1 + sp.eps2) * N_ode.eval as * Np₀.eval as * (1 + as) * βs ^ (-ξ₀)) * (Ps ^ (-ξ₀) * Δs) := by
        linarith only [h1, h2]
      have h3 : ((sp.eps1 + sp.eps2) * N_ode.eval as * Np₀.eval as * (1 + as) * βs ^ (-ξ₀)) * (Ps ^ (-ξ₀) * Δs) ≤
          (1 / 4) * (Ps ^ (-ξ₀) * Δs) := mul_le_mul_of_nonneg_right hsmY1 (by positivity)
      have h4 : (1 / 4 : ℝ) * (Ps ^ (-ξ₀) * Δs) ≤ (1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs := by
        have := mul_le_mul_of_nonneg_left hfrakC_s_ge.1 (show 0 ≤ (1 / 4) * Ps ^ (-ξ₀) * Δs by positivity)
        linarith only [this]
      linarith only [hsum, h3, h4]
    -- (A2) Causal interior `Js * augYNormWithDeriv intOut kDeriv ≤ (1/4) P_s^{-ξ₀} sp.frakC Δ_s`
    have hY_int : Js * Ss.augYNormWithDeriv C.M intOut kDeriv_int ≤ (1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs := by
      have hBlo : cBlo * βs ^ pExp ρ ≤ Bs := by
        refine le_trans (le_of_eq ?_) hsp_s.2.2.2.1
        dsimp only [cBlo]; rw [div_eq_mul_inv, Real.mul_rpow hβs_pos.le (by positivity), Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), mul_comm]
      exact ambient_interior_Y_bound (ν := ν) (ρ := ρ) (M₀ := M₀) (Nθ := Nθ) (H' := H')
        (ys := ys) (tp := tp) (sp := sp) (as := as) (Ps := Ps) (Bs := Bs) (es := es) (μs := μs)
        (Δs := Δs) (ce_hi := ce_hi) (cM0 := cM0) (cBlo := cBlo) (η := η) (ξ₀ := ξ₀)
        rfl rfl has0 hPs1 hPs0 hsqPs0 hβs_pos hβs1 hβsP hPs_ub
        hμs0 hes_nn hΔs_pos hce_hi hcM0 hcBlo hp1 hνinv_gt1 hH' hη_pos rfl h2η_p1 h2η_ν1 h2η_half
        hβs_2ξ hΔs_lo.1 hes_ub hμs_P.1 hμs_P.2 hBlo rfl rfl rfl rfl htp_le_4sp hfrakC_s_ge.1
        (by rw [← mul_assoc]; exact hsmY2) hct_s.2.1
    -- (A3) Pair atom `‖((εs * y.k s : ℝ) : ℂ)‖ ≤ (1/4) P_s^{-ξ₀} sp.frakC Δ_s`
    have hY_eps : ‖((εs * y.k s : ℝ) : ℂ)‖ ≤ (1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs :=
      ambient_eps_Y_bound (ρ := ρ) (as := as) (Ps := Ps) (βs := βs) (es := es) (μs := μs)
        (As := ys.A) (Δs := Δs) (ks := y.k s) (ce_hi := ce_hi) (frakC := sp.frakC as) (η := η) (ξ₀ := ξ₀)
        has0 hPs0 hβs_pos hμs0 hes_nn (Real.exp_pos _).le hsp_s.2.2.1 hce_hi
        hp1 rfl h2η_half hes_ub hμs_P.2 hβs_2ξ hsmY3
        (hST_s.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hfrakC_s_ge.2 hΔs_pos.le))
    -- (A4) Initial `Js * Ss.augYNorm C.M init ≤ (2 * N_init * Nfc * sp.Pf.recip + (1/4) P_s^{-ξ₀}) Δ_s`
    have hNeg_s' : Ss.augYNorm C.M outρ + ‖outρ.1‖ ≤ N_neg.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c_neg * a₀ * t)) := hNeg_s
    have hY_init : Js * Ss.augYNorm C.M init ≤
        2 * N_init.eval as * Nfc.eval as * sp.Pf.recip as * Δs + (1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs := by
      have ho1 := (hInit_s.1 .frame1 (by simp [frameModes])).1
      have ho2 := (hInit_s.1 .frame2 (by simp [frameModes])).1
      rw [pinCoeff_frame_eq_one S₀ (by simp [frameModes]), abs_one, mul_one] at ho1
      rw [pinCoeff_frame_eq_one S₀ (by simp [frameModes]), abs_one, mul_one] at ho2
      exact ambient_initial_Y
        ha₀0 hP₀1 hP₀0 hPs0 hβ01 hβ₀_pos hΔ₀_pos hΔs_pos hJs_pos (hH1 s₀ hs₀_mem).2.2.1 he0_le1
        hcM0 hce_hi hC0 (inv_pos.mpr (sp.Pf.eval_pos has0.le)) hPf0_le1 (inv_nonneg.mpr (sp.Pf.eval_nonneg ha₀0.le))
        sp.heps1 sp.heps2 hfrakC_s_ge.1
        (N_init.eval_nonneg ha₀0.le) (N_init.eval_nonneg has0.le) (N_init.eval_mono ha₀0.le ha0_s)
        (N_neg.eval_nonneg ha₀0.le) (Nfc.eval_nonneg ha₀0.le) (Nfc.eval_nonneg has0.le) (Nfc.eval_mono ha₀0.le ha0_s)
        (Npin.eval_nonneg ha₀0.le) (Np₀.eval_nonneg ha₀0.le) (augYNorm_nonneg Ss C'.M outp)
        hξ₀_pos (by dsimp only [ξ₀]; linarith only [h2η_ω0]) hω0_le2 (by dsimp only [ξ₀]; linarith only [h2η_half]) hp1
        hP0_2ξ hβ0_2ξ hP0_m7_Δ0 hP0_m8_Δ0 hP0_mH0_8 hexp_ci hexp_cn hexp_Ps_c he0_ub he0_P0
        habs_Δ habs_s.2.2 hinit_Y_tri
        (hϖ_all β₀ hβ₀_min hβ₀_ϖ .frame1 (by simp [frameModes]))
        (hϖ_all β₀ hβ₀_min hβ₀_ϖ .frame2 (by simp [frameModes]))
        ho1 ho2 hInit_s.2.1.1 hInit_s.2.2.1.1 (by linarith only [hNeg_s', norm_nonneg outρ.1])
        hα1_bd hα2_bd hαf_bd hκ₀_bd hsmY4a hsmY4b hsmY4c hsmY4d
    -- Combine (A0)–(A4) into `(uc8:closeY)`!
    have hCloseY : y0FnNorm as Ps C.M (profEvalE ν βs) Wu Wv + |y.k s| + |derivWithin y.k (Icc s₀ s₁) s| ≤
        (Nf.eval as * sp.Pf.recip as + ϑo βs * sp.frakC as) * Δs := by
      have hNf_eq : Nf.eval as = N_ode.eval as + 2 * N_init.eval as * Nfc.eval as := by
        dsimp only [Nf]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]; ring
      rw [hy0_LHS, hNf_eq]
      dsimp only [ϑo]
      have hy_u12 : R10.y0C2Norm Ds.ha Ds.prof Ps C.M (u1.1, u1.2, d1) +
          R10.y0C2Norm Ds.ha Ds.prof Ps C.M (u2.1, u2.2, d2) ≤ (1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs := hY_u12
      have hy_uf : R10.y0C2Norm Ds.ha Ds.prof Ps C.M (uf.1, uf.2, df) ≤ N_ode.eval as * sp.Pf.recip as * Δs := hY_uf
      calc R10.y0C2Norm Ds.ha Ds.prof Ps C.M (WX, (y.k s : ℂ), (Ps : ℂ) * Ss.ellCLM WX)
          ≤ R10.y0C2Norm Ds.ha Ds.prof Ps C.M ((((Js : ℝ) : ℂ) • init).1, (((Js : ℝ) : ℂ) • init).2, (Ps : ℂ) * Ss.ellCLM (((Js : ℝ) : ℂ) • init).1) +
            R10.y0C2Norm Ds.ha Ds.prof Ps C.M ((((Js : ℝ) : ℂ) • intOut).1, (((Js : ℝ) : ℂ) • intOut).2, ((Js : ℝ) : ℂ) * kDeriv_int) +
            ‖((εs * y.k s : ℝ) : ℂ)‖ +
            R10.y0C2Norm Ds.ha Ds.prof Ps C.M (u1.1, u1.2, d1) +
            R10.y0C2Norm Ds.ha Ds.prof Ps C.M (u2.1, u2.2, d2) +
            R10.y0C2Norm Ds.ha Ds.prof Ps C.M (uf.1, uf.2, df) := hY_6
        _ ≤ (Js * Ss.augYNorm C.M init) + (Js * Ss.augYNormWithDeriv C.M intOut kDeriv_int) +
            ‖((εs * y.k s : ℝ) : ℂ)‖ +
            (R10.y0C2Norm Ds.ha Ds.prof Ps C.M (u1.1, u1.2, d1) + R10.y0C2Norm Ds.ha Ds.prof Ps C.M (u2.1, u2.2, d2)) +
            R10.y0C2Norm Ds.ha Ds.prof Ps C.M (uf.1, uf.2, df) := by
              rw [hJint_Y]; linarith only [hJinit_Y]
        _ ≤ (2 * N_init.eval as * Nfc.eval as * sp.Pf.recip as * Δs + (1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs) +
            ((1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs) +
            ((1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs) +
            ((1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs) +
            (N_ode.eval as * sp.Pf.recip as * Δs) :=
              add_le_add (add_le_add (add_le_add (add_le_add hY_init hY_int) hY_eps) hy_u12) hy_uf
        _ = ((N_ode.eval as + 2 * N_init.eval as * Nfc.eval as) * sp.Pf.recip as + Ps ^ (-ξ₀) * sp.frakC as) * Δs := by ring
    -- =========================================================================
    -- PART B: `(check:strictfield)` on `s ∈ Ioo s₀ s₁` (`Ntube = 1`)
    -- =========================================================================
    have hx2_sum : x2Norm as Wu Wv + x2Norm as Ru Rv ≤ 4 * ‖WX‖ + 2 * |y.k s| * ‖refColAt ν βs as‖ := by
      have hW_x2 : x2Norm as Wu Wv ≤ 2 * ‖WX‖ := x2Norm_le_two_mul_norm_pair hWu_m hWv_m
      have hR_x2 : x2Norm as Ru Rv ≤ 2 * ‖(R10.toLpOU as (fun x => (Ru x : ℂ)), R10.toLpOU as (fun x => (Rv x : ℂ)))‖ :=
        x2Norm_le_two_mul_norm_pair hRu_m hRv_m
      have hR_eq : (R10.toLpOU as (fun x => (Ru x : ℂ)), R10.toLpOU as (fun x => (Rv x : ℂ))) =
          WX + ((y.k s : ℝ) : ℂ) • refColAt ν βs as := by
        ext1
        · change R10.toLpOU as (fun x => (Ru x : ℂ)) = R10.toLpOU as (fun x => (Wu x : ℂ)) + ((y.k s : ℝ) : ℂ) • R10.toLpOU as (fun x => (refFaU ν βs x : ℂ))
          rw [R10.toLpOU_eq_of_memLp hRu_m, R10.toLpOU_eq_of_memLp hWu_m, R10.toLpOU_eq_of_memLp hFaU_m,
            ← MemLp.toLp_const_smul, ← MemLp.toLp_add]; congr 1; funext x; have h : Wu x = Ru x - y.k s * refFaU ν βs x := rfl
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast [show Ru x = Wu x + y.k s * refFaU ν βs x by linarith only [h]]; ring
        · change R10.toLpOU as (fun x => (Rv x : ℂ)) = R10.toLpOU as (fun x => (Wv x : ℂ)) + ((y.k s : ℝ) : ℂ) • R10.toLpOU as (fun x => (refFaV ν βs x : ℂ))
          rw [R10.toLpOU_eq_of_memLp hRv_m, R10.toLpOU_eq_of_memLp hWv_m, R10.toLpOU_eq_of_memLp hFaV_m,
            ← MemLp.toLp_const_smul, ← MemLp.toLp_add]; congr 1; funext x; have h : Wv x = Rv x - y.k s * refFaV ν βs x := rfl
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast [show Rv x = Wv x + y.k s * refFaV ν βs x by linarith only [h]]; ring
      have hR_n : ‖(R10.toLpOU as (fun x => (Ru x : ℂ)), R10.toLpOU as (fun x => (Rv x : ℂ)))‖ ≤
          ‖WX‖ + |y.k s| * ‖refColAt ν βs as‖ := by
        rw [hR_eq]
        exact (norm_add_le _ _).trans (by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs])
      linarith only [hW_x2, hR_x2, hR_n]
    have hWX_tri : ‖WX‖ ≤ Js * ‖init.1‖ + Js * ‖intOut.1‖ + ‖u1.1‖ + ‖u2.1‖ + ‖uf.1‖ := by
      have hW1 : WX = (((Js : ℝ) : ℂ) • init).1 + (((Js : ℝ) : ℂ) • intOut).1 + (u1.1 + u2.1 + uf.1) :=
        congrArg Prod.fst hsplit_W
      rw [hW1]
      have t1 := norm_add_le ((((Js : ℝ) : ℂ) • init).1 + (((Js : ℝ) : ℂ) • intOut).1) (u1.1 + u2.1 + uf.1)
      have t2 := norm_add_le (((Js : ℝ) : ℂ) • init).1 (((Js : ℝ) : ℂ) • intOut).1
      have t3 := norm_add_le (u1.1 + u2.1) uf.1
      have t4 := norm_add_le u1.1 u2.1
      simp only [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hJs_pos] at t1 t2 ⊢
      linarith only [t1, t2, t3, t4]
    -- (B1) `2 * |k| * ‖Fa‖ + 4 * (‖u1.1‖ + ‖u2.1‖ + ‖uf.1‖) ≤ (1/4) P_s^{-ξ₀} calS`
    have hsqP_Δ : √Ps * Δs ≤ cM0⁻¹ * (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) * calS :=
      ambient_sqP_delta_bound (ρ := ρ) (Ps := Ps) (βs := βs) (Δs := Δs) (cM0 := cM0) (η := η) (ξ₀ := ξ₀)
        hPs0 hsqPs0 hβs_pos hΔs_pos hcM0 hη_pos rfl h2η_32 hΔs_lo.2 hPs_2ξ
    have hX_B1 : 2 * |y.k s| * ‖refColAt ν βs as‖ + 4 * (‖u1.1‖ + ‖u2.1‖ + ‖uf.1‖) ≤ (1 / 4) * Ps ^ (-ξ₀) * calS := by
      have hkFa : 2 * |y.k s| * ‖refColAt ν βs as‖ ≤ 2 * sp.K.eval as * NFa.eval as * (√Ps * Δs) := by
        have hk_s : |y.k s| ≤ sp.K.eval as * Δs := hST_s.2.2.2.2.2.1
        have h1 := mul_le_mul hk_s hFa_s.2.1 (norm_nonneg _) (mul_nonneg (sp.K.eval_nonneg has0.le) hΔs_pos.le)
        exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)).trans (le_of_eq (by ring)))
      have hPhi_fr : ∀ j ∈ frameModes, ‖(Ss.PhiAug j).1‖ ≤ (Npin.eval as + NFa.eval as) * √Ps := fun j hj => by
        have hj_u : j ∈ unstableModes := by
          simp only [frameModes, unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj ⊢; rcases hj with rfl | rfl <;> simp
        have hpin := hpin_all βs hβs hβs_pin hprofC'_s.1 j hj (hprofC'_s.2.2 j hj_u)
        have hcj : Ss.pinCoeff j = 1 := pinCoeff_frame_eq_one Ss hj
        have hphi_n : ‖(Ss.phi j : H2Space as)‖ ≤ Npin.eval as * √Ps := by
          have htoLp := (pair_eq_toLpOU_of_real Ds.ha (R10.pairFormDomain.of_ouDomain (Ss.phi j).2) (Ss.hphi_real j)).symm
          have h1 : ‖(Ss.phi j : H2Space as)‖ ≤ x2Norm as (Ss.phiU j) (Ss.phiV j) := by
            rw [← htoLp]; exact norm_pair_toLpOU_le_x2Norm (phi_memLp_of_five Ss j).1 (phi_memLp_of_five Ss j).2
          have h2 := hpin.2.2.2.2.1; rw [hcj, abs_one, mul_one] at h2; exact h1.trans h2
        have hkj : |Ss.kMode j| ≤ 1 := by
          unfold FiveModeData.kMode; rw [hcj, mul_one, abs_div, abs_of_pos hPs0]
          have hlam : 0 < Ss.eig j := Ss.heig_pos j hj_u
          rw [abs_of_pos (add_pos hlam hPs0), div_le_one (add_pos hlam hPs0)]; linarith only [hlam]
        change ‖(Ss.phi j : H2Space as) - ((Ss.kMode j : ℝ) : ℂ) • refColAt ν βs as‖ ≤ _
        have htri := norm_sub_le (Ss.phi j : H2Space as) (((Ss.kMode j : ℝ) : ℂ) • refColAt ν βs as)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs] at htri
        have h2 := (mul_le_mul hkj hFa_s.2.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        linarith only [htri, hphi_n, h2]
      have hu1_n : ‖u1.1‖ ≤ sp.eps1 * (Npin.eval as + NFa.eval as) * (√Ps * Δs) := by
        dsimp only [u1]; rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, pinCoeff_frame_eq_one Ss (by simp [frameModes]), div_one]
        have hΔb : Δbs ≤ Δs := mul_le_of_le_one_right hΔs_pos.le (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by linarith only [hω0_pos]))
        have h1 : |ys.frameA PF ρ χ F T hβs .frame1| ≤ sp.eps1 * Δs :=
          hST_s.2.2.2.2.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hΔb sp.heps1.le)
        exact (mul_le_mul h1 (hPhi_fr .frame1 (by simp [frameModes])) (norm_nonneg _) (mul_nonneg sp.heps1.le hΔs_pos.le)).trans_eq (by ring)
      have hu2_n : ‖u2.1‖ ≤ sp.eps2 * (Npin.eval as + NFa.eval as) * (√Ps * Δs) := by
        dsimp only [u2]; rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, pinCoeff_frame_eq_one Ss (by simp [frameModes]), div_one]
        have hΔb : Δbs ≤ Δs := mul_le_of_le_one_right hΔs_pos.le (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by linarith only [hω0_pos]))
        have h1 : |ys.frameA PF ρ χ F T hβs .frame2| ≤ sp.eps2 * Δs :=
          hST_s.2.2.2.2.2.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hΔb sp.heps2.le)
        exact (mul_le_mul h1 (hPhi_fr .frame2 (by simp [frameModes])) (norm_nonneg _) (mul_nonneg sp.heps2.le hΔs_pos.le)).trans_eq (by ring)
      have huf_n : ‖uf.1‖ ≤ (1 + Nfc.eval as * NFa.eval as) * (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) * calS := by
        dsimp only [uf]; rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have hPhi_f : ‖(Ss.PhiAug .fast).1‖ ≤ 1 + Nfc.eval as * NFa.eval as := by
          change ‖(Ss.phi .fast : H2Space as) - ((Ss.kMode .fast : ℝ) : ℂ) • refColAt ν βs as‖ ≤ _
          have htri := norm_sub_le (Ss.phi .fast : H2Space as) (((Ss.kMode .fast : ℝ) : ℂ) • refColAt ν βs as)
          rw [Ss.hnorm_fast, norm_smul, Complex.norm_real, Real.norm_eq_abs] at htri
          have hsq : √Ps ≤ Ps := by have := Real.sqrt_le_sqrt (show Ps ≤ Ps ^ 2 by nlinarith only [hPs8]); rwa [Real.sqrt_sq hPs0.le] at this
          have h2 : |Ss.kMode .fast| * ‖refColAt ν βs as‖ ≤ Nfc.eval as * NFa.eval as := by
            calc |Ss.kMode .fast| * ‖refColAt ν βs as‖ ≤ (Nfc.eval as / Ps) * (NFa.eval as * Ps) :=
                  mul_le_mul hfc_s.2.2.2.2.2.2 (hFa_s.2.1.trans (mul_le_mul_of_nonneg_left hsq (NFa.eval_nonneg has0.le)))
                    (norm_nonneg _) (div_nonneg (Nfc.eval_nonneg has0.le) hPs0.le)
              _ = Nfc.eval as * NFa.eval as := by field_simp [hPs0.ne']
          linarith only [htri, h2]
        have hzf : |ys.fastZf PF ρ χ F T hβs| ≤ (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) * calS := by
          have hΔS : Δs ≤ calS := by dsimp only [calS, ambientS]; linarith only [mul_nonneg hPs0.le (sq_nonneg Δs)]
          have hPinv : Ps⁻¹ ≤ βs ^ (-ξ₀) * Ps ^ (-ξ₀) := by
            rw [← Real.rpow_neg_one]; exact hPs_2ξ (by dsimp only [ξ₀]; linarith only [h2η_half])
          calc |ys.fastZf PF ρ χ F T hβs| ≤ sp.Pf.recip as * Δs / Ps := hST_s.2.2.2.2.2.2.2.2.2.2.2.2.1
            _ ≤ 1 * Δs / Ps := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hPfs_le1 hΔs_pos.le) hPs0.le
            _ = Ps⁻¹ * Δs := by ring
            _ ≤ (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) * calS := mul_le_mul hPinv hΔS hΔs_pos.le (by positivity)
        exact (mul_le_mul hzf hPhi_f (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hcomb1 : 2 * |y.k s| * ‖refColAt ν βs as‖ + 4 * (‖u1.1‖ + ‖u2.1‖ + ‖uf.1‖) ≤
          ((2 * sp.K.eval as * NFa.eval as * cM0⁻¹ + 4 * (sp.eps1 + sp.eps2) * (Npin.eval as + NFa.eval as) * cM0⁻¹ +
            4 * (1 + Nfc.eval as * NFa.eval as)) * βs ^ (-ξ₀)) * (Ps ^ (-ξ₀) * calS) := by
        have h12 := mul_le_mul_of_nonneg_left hsqP_Δ
          (show 0 ≤ 2 * sp.K.eval as * NFa.eval as + 4 * (sp.eps1 + sp.eps2) * (Npin.eval as + NFa.eval as) by
            have := sp.K.eval_nonneg has0.le; have := NFa.eval_nonneg has0.le; have := Npin.eval_nonneg has0.le; have := sp.heps1; have := sp.heps2; positivity)
        linarith only [hkFa, hu1_n, hu2_n, huf_n, h12]
      exact hcomb1.trans ((mul_le_mul_of_nonneg_right hsmX1 (by positivity)).trans_eq (by ring))
    -- (B2) `4 * Js * ‖intOut.1‖ ≤ (1/4) P_s^{-ξ₀} calS` from `Need.trajsourcev6_sharpX`
    have hX_B2 : 4 * (Js * ‖intOut.1‖) ≤ (1 / 4) * Ps ^ (-ξ₀) * calS :=
      ambient_sharpX_B2_bound (ν := ν) (ρ := ρ) (as := as) (Ps := Ps) (βs := βs) (es := es) (μs := μs)
        (calS := calS) (ce_hi := ce_hi) (cM0 := cM0) (H' := H') (nSharp := Nsharp.eval as)
        (frakC := sp.frakC as) (η := η) (ξ₀ := ξ₀)
        has0 hPs0 hsqPs0 hβs_pos hcalS_pos hce_hi hcM0
        (Nsharp.eval_nonneg has0.le) hfrakC_s_ge.1 hp1 hνinv_gt1 hH' hη_pos rfl h2η_32 h2η_half
        hPs_ub hes_ub hμs_P.1 hμs_P.2 hcalS_lo hPs_2ξ hβs_2ξ hsmX2 hsharp_intOut
    -- (B3) `4 * Js * ‖init.1‖ ≤ (1/2) P_s^{-ξ₀} calS`
    have hX_B3 : 4 * (Js * ‖init.1‖) ≤ (1 / 2) * Ps ^ (-ξ₀) * calS := by
      have ho1 := (hInit_s.1 .frame1 (by simp [frameModes])).2
      have ho2 := (hInit_s.1 .frame2 (by simp [frameModes])).2
      rw [pinCoeff_frame_eq_one S₀ (by simp [frameModes]), abs_one, mul_one] at ho1
      rw [pinCoeff_frame_eq_one S₀ (by simp [frameModes]), abs_one, mul_one] at ho2
      exact ambient_initial_X
        ha₀0 hP₀8 hP₀1 hP₀0 hβ₀_pos hΔ₀_pos hS0_pos hJs_pos (hH1 s₀ hs₀_mem).2.2.1
        hcM0 hce_hi hC0 hPf0_le1 sp.heps1 sp.heps2
        (N_init.eval_nonneg ha₀0.le) (N_neg.eval_nonneg ha₀0.le) (Nfc.eval_nonneg ha₀0.le)
        (Npin.eval_nonneg ha₀0.le) (Np₀.eval_nonneg ha₀0.le)
        hω0_pos (by dsimp only [ξ₀]; linarith only [h2η_ω0]) hω0_le2 (by dsimp only [ξ₀]; linarith only [h2η_half])
        hS0_lo (by dsimp only [S₀_sc, ambientS]; linarith only [mul_nonneg hP₀0.le (sq_nonneg Δ₀)]) (by dsimp only [S₀_sc, ambientS]; linarith only [hΔ₀_pos])
        hP0_2ξ hP0_mH0_8 hexp_ci hexp_cn hexp_Ps_c he0_P0 he0_div_Δ0 habs_S hinit_X_tri
        (hϖ_all β₀ hβ₀_min hβ₀_ϖ .frame1 (by simp [frameModes]))
        (hϖ_all β₀ hβ₀_min hβ₀_ϖ .frame2 (by simp [frameModes]))
        ho1 ho2 hInit_s.2.1.2 hInit_s.2.2.1.2 (by linarith only [hNeg_s', augYNorm_nonneg Ss C.M outρ])
        hα1_bd hα2_bd hαf_bd hκ₀_bd hsmX3a hsmX3b hsmX3c hsmX3d
    have hStrict : x2Norm as Wu Wv + x2Norm as Ru Rv ≤ Ntube.eval as * Ps ^ (-ξ₀) * calS := by
      dsimp only [Ntube]; rw [PosPoly.eval_const]
      linarith only [hx2_sum, hWX_tri, hX_B1, hX_B2, hX_B3]
    exact ⟨hCloseY, hStrict⟩
  -- =========================================================================
  -- PART C: Density transfer from `Ioo s₀ s₁` to `Icc s₀ s₁` & `(uc8:closeX)`
  exact ambient_partC_density hξ₀_pos hCtx hβ_min_all hH3
    (fun s hs => by
      have h := hsc_all (y.β s) (hβ_pack (y.β s) (hβ_ge_star s hs)).2.1.2.2.1
      exact ⟨h.1, h.2.2.2.2.1, ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1⟩,
        ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.choose, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.choose_spec.1⟩⟩)
    hcont_y0 hcont_x2W hcont_x2R hcont_dk hIoo_all

end AmbientFinal

end ThermoBlowup.Dyn.Final.B
