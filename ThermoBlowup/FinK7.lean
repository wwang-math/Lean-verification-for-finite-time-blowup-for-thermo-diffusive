/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track K (Part 7): Uniform-Window Kernels for `Φ.PF` (Part 2), `ct17_moments_final`,
`ct17_negligible_final`, and Headline `kernelWindow_proved`

Proves the remaining uniform-window kernel discharges for `Φ.PF` (`Φ : FinalData ν wPin`,
`ν⁻¹ < 1 + kernelEpsStar`) and assembles the headline uniform window theorem:
1. `artificialv4_fullkernel_VIIA_final : artificialv4_fullkernel_final Φ.PF C`
2. `allpairv4_kernel_VI5_final : allpairv4_kernel_final Φ.PF C`
3. `ct17_moments_final_proved : ct17_moments_final Φ.PF C`
4. `ct17_negligible_final_proved : ct17_negligible_final Φ.PF C`
5. `kernelWindow_at_kernelEpsStar {wPin} (hwPin : IsPinWeight wPin) : KernelWindow wPin kernelEpsStar`
6. `kernelWindow_proved {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) : ∃ ε : ℝ, KernelWindow wPin ε`
-/
import ThermoBlowup.FinK6

open Real Set Filter Topology MeasureTheory Metric Complex
open scoped Real NNReal ENNReal ContDiff ComplexConjugate InnerProductSpace
open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.PF ThermoBlowup.Dyn.Final

namespace ThermoBlowup.Dyn.Final.K

/-! ### Section 1: Private helpers -/

private lemma prepFnNorm_nonneg {a P H J Kc : ℝ} (hP : 0 ≤ P) (hxc : 0 < cutPoint Kc P)
    (gu gv : ℝ → ℝ) : 0 ≤ prepFnNorm a P H J Kc gu gv := by
  unfold prepFnNorm prepNorm
  have h1 : 0 ≤ √P * √(∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw a x) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h2 : 0 ≤ sSup ((fun x : ℝ => |gu x| + |gv x|) '' Icc 0 3) :=
    Real.sSup_nonneg fun y ⟨x, _, hx⟩ => by rw [← hx]; positivity
  have h3 : 0 ≤ P ^ H * sSup ((fun x : ℝ => (1 + x) ^ (-J) * |gu x|) ''
      Ici (1 + (Kc * Real.log P - innerC0) / P)) := by
    refine mul_nonneg (Real.rpow_nonneg hP H) (Real.sSup_nonneg fun y ⟨x, hx, hxy⟩ => ?_)
    rw [← hxy]
    have hx0 : 0 ≤ 1 + x := by
      have : 1 + (Kc * Real.log P - innerC0) / P ≤ x := mem_Ici.mp hx
      unfold cutPoint at hxc
      linarith only [hxc, this]
    exact mul_nonneg (Real.rpow_nonneg hx0 _) (abs_nonneg _)
  exact add_nonneg (add_nonneg h1 h2) h3

private lemma augYNorm_smul_eq {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (M : ℝ)
    (c : ℂ) {out : AugSpace a} (hdom : R10.pairFormDomain D.ha out.1) :
    S.augYNorm M (c • out) = ‖c‖ * S.augYNorm M out := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, norm_zero, zero_mul]
    have h0 : R10.y0Norm D.ha D.prof (refP ν β) M (0 : H2Space a) = 0 :=
      le_antisymm
        (by simpa [zero_smul] using R10.y0Norm_smul_le (Pr := D.prof) (P := refP ν β) (M := M) S.hP_pos (0 : ℂ) hdom)
        (R10.y0Norm_nonneg _ _ _ _ _)
    unfold FiveModeData.augYNorm R10.y0C2Norm
    simp only [Prod.fst_zero, Prod.snd_zero, map_zero, mul_zero, norm_zero, add_zero]
    exact h0
  · have h1 := ThermoBlowup.Dyn.VIIB.augYNorm_smul_le S (M := M) (u := out) c hdom
    have h2 := ThermoBlowup.Dyn.VIIB.augYNorm_smul_le S (M := M) (u := c • out) c⁻¹ (hdom.smul c)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h2
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have h3 : ‖c‖ * S.augYNorm M out ≤ S.augYNorm M (c • out) := by
      have := mul_le_mul_of_nonneg_left h2 hc_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at this
    exact le_antisymm h1 h3

private lemma integrableOn_Ioi_of_integrable_abs {σ₁ σ₂ a : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hσ : σ₁ ≤ σ₂) (hf_nn : ∀ t, 0 ≤ f t)
    (hint : Integrable (fun t : ℝ => |t| ^ 0 * Real.exp (σ₂ * a * |t|) * f t) volume) :
    IntegrableOn (fun τ : ℝ => Real.exp (σ₁ * a * τ) * f τ) (Ioi 0) volume ∧
    (∫ τ in Ioi (0 : ℝ), Real.exp (σ₁ * a * τ) * f τ) ≤
      ∫ t : ℝ, |t| ^ 0 * Real.exp (σ₂ * a * |t|) * f t := by
  have hint0 : Integrable (fun t : ℝ => Real.exp (σ₂ * a * |t|) * f t) volume := by
    simpa only [pow_zero, one_mul] using hint
  have hle_on : ∀ τ ∈ Ioi (0 : ℝ), Real.exp (σ₁ * a * τ) * f τ ≤ Real.exp (σ₂ * a * |τ|) * f τ := by
    intro τ hτ
    have hτ0 : 0 < τ := mem_Ioi.mp hτ
    rw [abs_of_pos hτ0]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ ha.le) hτ0.le))
      (hf_nn τ)
  have hmeas : AEStronglyMeasurable (fun τ : ℝ => Real.exp (σ₁ * a * τ) * f τ) (volume.restrict (Ioi 0)) := by
    have hratio : AEStronglyMeasurable (fun τ : ℝ => Real.exp ((σ₁ - σ₂) * a * τ)) (volume.restrict (Ioi 0)) :=
      (by fun_prop : Continuous fun τ : ℝ => Real.exp ((σ₁ - σ₂) * a * τ)).aestronglyMeasurable
    refine (hratio.mul hint0.integrableOn.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ0 : 0 < τ := mem_Ioi.mp hτ
    simp only [Pi.mul_apply, abs_of_pos hτ0]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hint_on : IntegrableOn (fun τ : ℝ => Real.exp (σ₁ * a * τ) * f τ) (Ioi 0) volume :=
    hint0.integrableOn.mono' hmeas (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hf_nn τ))]
      exact hle_on τ hτ)
  refine ⟨hint_on, ?_⟩
  have hmono : (∫ τ in Ioi (0 : ℝ), Real.exp (σ₁ * a * τ) * f τ) ≤
      ∫ τ in Ioi (0 : ℝ), Real.exp (σ₂ * a * |τ|) * f τ :=
    setIntegral_mono_on hint_on hint0.integrableOn measurableSet_Ioi hle_on
  have hsub : (∫ τ in Ioi (0 : ℝ), Real.exp (σ₂ * a * |τ|) * f τ) ≤
      ∫ t : ℝ, Real.exp (σ₂ * a * |t|) * f t :=
    setIntegral_le_integral hint0 (Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (hf_nn t))
  simpa only [pow_zero, one_mul] using hmono.trans hsub

/-! ### Section 2: `artificialv4_fullkernel_VIIA_final` (explicit `S.splitKernel` form + `FinStmt1` wrapper) -/

set_option maxHeartbeats 2800000 in
/-- Uniform-window explicit `S.splitKernel` form of `artificialv4_fullkernel_final` for `Φ.base`
(proving all bounds directly on `fun t => S.splitKernel t (src, 0)` so BOTH
`artificialv4_fullkernel_VIIA_final` AND `ct17_moments_final` branches 1 & 2 follow directly). -/
private theorem base_artificialv4_fullkernel_VIIA_explicit {ν : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hν : ν⁻¹ < 1 + kernelEpsStar) (C : CutsData) :
    ∃ (σ : ℝ) (Npt : PosPoly) (β₀ : ℝ), 0 < σ ∧ Φ.β₁ ≤ β₀ ∧
      ∃ NqFam : ℕ → PosPoly,
        ∀ β (hβ : Φ.β₁ ≤ β), β₀ ≤ β →
          let a := refA ν β
          let P := refP ν β
          let D := Φ.base.coupled β hβ
          let S := Φ.base.five β hβ
          (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
            Measurable gu → Measurable gv →
            IsPrepFinite P C.Jsp C.Kout gu gv →
            (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
            (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
            let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
            let K := fun t : ℝ => S.splitKernel t (g, 0)
            Integrable K ∧
            (∀ t ≠ 0, ContinuousAt K t) ∧
            (∀ ω' : ℝ, (∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * Complex.I)) • K t) =
              S.resB ((ω' : ℂ) * Complex.I) (g, 0)) ∧
            (∀ q : ℕ,
              let fY := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * S.augYNorm C.M (K t)
              let fX := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * ‖(K t).1‖
              Integrable fY ∧ Integrable fX ∧
              (∫ t : ℝ, fY t) ≤ (NqFam q).eval a / (P * a ^ q) * ng ∧
              (∫ t : ℝ, fX t) ≤ (NqFam q).eval a / (√P * a ^ q) * ng) ∧
            (∀ τ > 0, S.augYNorm C.M (K (-τ)) ≤ Npt.eval a * Real.exp (-(σ * a * τ)) / (P * τ) * ng)) ∧
          (∀ (h : HSpace a),
            let src := R10.burnSource ν D.prof h
            let K := fun t : ℝ => S.splitKernel t (src, 0)
            Integrable K ∧
            (∀ t ≠ 0, ContinuousAt K t) ∧
            (∀ ω' : ℝ, (∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * Complex.I)) • K t) =
              S.resB ((ω' : ℂ) * Complex.I) (src, 0)) ∧
            (∀ q : ℕ,
              let fY := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * S.augYNorm C.M (K t)
              let fX := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * ‖(K t).1‖
              Integrable fY ∧ Integrable fX ∧
              (∫ t : ℝ, fY t) ≤ (NqFam q).eval a / a ^ q * ‖h‖ ∧
              (∫ t : ℝ, fX t) ≤ (NqFam q).eval a / a ^ q * ‖h‖) ∧
            (∀ τ > 0, S.augYNorm C.M (K (-τ)) ≤ Npt.eval a * Real.exp (-(σ * a * τ)) / τ * ‖h‖)) := by
  have hKout_nn : 0 ≤ C.Kout := le_trans (by linarith [C.hKf, C.hKh, C.hKhg, C.hKin_gt_Kg]) C.Kin_le_Kout
  have hJsp_nn : 0 ≤ C.Jsp := by linarith [C.hJsp]
  have hL1 : 1 < ν⁻¹ := Φ.hL1
  have hL2c : ν⁻¹ < 1 + canonEpsStar := Φ.hL2
  have hL2u : ν⁻¹ < 1 + unifEpsStar canonColdFamily := lt_unif_of_kernelEpsStar hν
  have hwPin : IsPinWeight wPin := Φ.hwPin
  let β₁ := Φ.β₁
  have hβ₁ : canonBetaMin ν ≤ β₁ := Φ.hβ₁
  have hpin := Φ.hpin
  obtain ⟨N_Fa, β_Fa, _, hFa_bd⟩ := canon_norm_Fa_le_sqrtP
  obtain ⟨hν1, hν2, b_a, c_a, C_pt_a, C_mom_a, D_N_a, β_act, hc_a, hcb_a, _, hCpt_a, hCm_a, hact_fam⟩ :=
    artificialv4_fullkernel_actual_at_unifEpsStar canonColdFamily hL1 hL2u
      C.hM_pos C.hH hJsp_nn hKout_nn one_pos le_rfl
      hwPin.1.continuous hwPin.2.1 hwPin.2.2
  obtain ⟨c_m, KN_m, DN_m, C_mom_m, β_amb, hc_m, hKNm1, hCm_m, hamb_fam⟩ :=
    ambientkernelv4_theorem_actual_at_unifEpsStar canonColdFamily hL1 hL2u
      C.hM_pos C.hH hJsp_nn hKout_nn one_pos le_rfl
      hwPin.1.continuous hwPin.2.1 hwPin.2.2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_br, _, hbr⟩ := actual_fourier_bridge_of_canonPF hL1 hL2c hwPin hβ₁ hpin C
  let σ : ℝ := min c_a c_m
  have hσ_pos : 0 < σ := lt_min hc_a hc_m
  have hσ_le_ca : σ ≤ c_a := min_le_left _ _
  have hσ_le_cm : σ ≤ c_m := min_le_right _ _
  have hσ_le_ba : σ ≤ b_a := hσ_le_ca.trans hcb_a.le
  let C_mol : ℝ := 2 + 2 ^ C.Jsp
  have hCmol_pos : 0 < C_mol := by
    dsimp only [C_mol]; have : 0 < (2 : ℝ) ^ C.Jsp := Real.rpow_pos_of_pos two_pos _; linarith
  let Npt : PosPoly := PosPoly.oneAddPow (4 * C_mol * C_pt_a) (by positivity) D_N_a
  let NqFam : ℕ → PosPoly := fun q =>
    (PosPoly.oneAddPow (4 * C_mol * C_mom_a q) (by have := hCm_a q; positivity) D_N_a).add
      ((PosPoly.oneAddPow (C_mol * C_mom_m q * KN_m) (by have := hCm_m q; positivity) DN_m).add
        ((PosPoly.oneAddPow (C_mol * C_mom_a q) (by have := hCm_a q; positivity) D_N_a).mul N_Fa))
  let β₀ : ℝ := max (max β₁ β_br) (max (max β_act β_amb) β_Fa)
  refine ⟨σ, Npt, β₀, hσ_pos, le_trans (le_max_left _ _) (le_max_left _ _), NqFam, fun β hβ hβ0 => ?_⟩
  have hβbr' : β_br ≤ β := le_trans (le_max_right _ _) ((le_max_left _ _).trans hβ0)
  have hβact' : β_act ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ((le_max_right _ _).trans hβ0))
  have hβamb' : β_amb ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ((le_max_right _ _).trans hβ0))
  have hβFa' : β_Fa ≤ β := le_trans (le_max_right _ _) ((le_max_right _ _).trans hβ0)
  let a := refA ν β
  let P := refP ν β
  let D := Φ.base.coupled β hβ
  let S := Φ.base.five β hβ
  have ha0 : 0 < a := D.ha
  have hP0 : 0 < P := S.hP_pos
  obtain ⟨_, hP1, h2aP, hci, hxc_pos, hxc_le2, h5J, hE_eq, hFa_ell, himagB, himagL,
    hRart_eq, hUobsArt_eq, hpinY0_eq, hFaY0_eq, hfourier⟩ := hbr β hβ hβbr'
  obtain ⟨_, _, _, _, _, _, hϖ_a⟩ := hact_fam β hβact'
  obtain ⟨hKprep_ifc, hKburn_ifc, hK_pt_a, hK_mom_a⟩ := hϖ_a P h2aP
    (show 1 * Actual.famP canonK canonK' ν β ≤ P by rw [one_mul]; rfl)
    (show P ≤ 1 * Actual.famP canonK canonK' ν β by rw [one_mul]; rfl)
  obtain ⟨_, _, _, _, _, hϖ_m⟩ := hamb_fam β hβamb'
  obtain ⟨_, hUprep_ifc, _, _, _, _, _, hWprep_ifc, _, hWburn_ifc, _, hK_mom_m⟩ := hϖ_m P h2aP
    (show 1 * Actual.famP canonK canonK' ν β ≤ P by rw [one_mul]; rfl)
    (show P ≤ 1 * Actual.famP canonK canonK' ν β by rw [one_mul]; rfl)
  have hW_norm := (WprepFull_eq_and_norm_le hUprep_ifc hKprep_ifc hWprep_ifc).2
  have hFa_le : ‖Actual.Fa canonK canonK' ν β‖ ≤ N_Fa.eval a * √P := hFa_bd β hβFa' ν hνI
  have hNFa_nn : 0 ≤ N_Fa.eval a := N_Fa.eval_nonneg ha0.le
  have haugY_asm : ∀ src : H2Space a,
      AEStronglyMeasurable (fun t : ℝ => S.augYNorm C.M (S.splitKernel t (src, 0))) volume := by
    intro src
    have hloc : ∀ n : ℕ, AEStronglyMeasurable
        (fun t : ℝ => S.augYNorm C.M (S.splitKernel (0 - t) (src, 0)))
        (volume.restrict (Icc (-(n : ℝ) - 1) ((n : ℝ) + 1))) := fun n =>
      (aestronglyMeasurable_augYNorm_splitKernel (D := D) S hP1 C.hM_pos hci
        (aestronglyMeasurable_const (b := src))).1
    have hcov : AEStronglyMeasurable
        (fun t : ℝ => S.augYNorm C.M (S.splitKernel (0 - t) (src, 0))) volume := by
      have hunion : (⋃ n : ℕ, Icc (-(n : ℝ) - 1) ((n : ℝ) + 1)) = univ := by
        ext t; simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_gt |t|
        exact ⟨n, by linarith [(abs_le.mp hn.le).1], by linarith [(abs_le.mp hn.le).2]⟩
      have hvol : (volume : Measure ℝ) = volume.restrict (⋃ n : ℕ, Icc (-(n : ℝ) - 1) ((n : ℝ) + 1)) := by
        rw [hunion, Measure.restrict_univ]
      rw [hvol]
      exact aestronglyMeasurable_iUnion_iff.mpr hloc
    have hneg_eq : (fun t : ℝ => S.augYNorm C.M (S.splitKernel t (src, 0))) =
        (fun t : ℝ => S.augYNorm C.M (S.splitKernel (0 - t) (src, 0))) ∘ Neg.neg := by
      funext t; simp
    rw [hneg_eq]
    exact hcov.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hNq_eval : ∀ q : ℕ, (NqFam q).eval a =
      4 * C_mol * C_mom_a q * (1 + a) ^ D_N_a +
      (C_mol * C_mom_m q * KN_m * (1 + a) ^ DN_m +
        C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a) := fun q => by
    dsimp only [NqFam]
    rw [PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_mul,
      PosPoly.eval_oneAddPow, PosPoly.eval_oneAddPow, PosPoly.eval_oneAddPow]
  constructor
  · -- (1) Prepared branch (with `IsPrepFinite`)
    intro g gu gv _ _ hfin hgu_ae hgv_ae
    let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
    have hng_nn : 0 ≤ ng := prepFnNorm_nonneg hP0.le hxc_pos gu gv
    have hF_g := (hfourier g).1
    refine ⟨hF_g.1,
      fun t ht => hF_g.2.1.continuousAt (isOpen_compl_singleton.mem_nhds ht),
      hF_g.2.2.2, ?_, ?_⟩
    · intro q
      have hK_a_int := (hK_mom_a q).1
      have hK_a_le := (hK_mom_a q).2.1
      have hU_m_int := (hK_mom_m q).2.1
      have hU_m_le := (hK_mom_m q).2.2.2.2.2.2.2.2.2.2.2.1
      have hW_m_int := (hK_mom_m q).2.2.2.2.2.2.2.2.1
      obtain ⟨hK_σ_int, hK_σ_le⟩ := integrable_exp_mono_rate ha0 hσ_le_ca q (fun _ => norm_nonneg _) hK_a_int
      obtain ⟨hU_σ_int, hU_σ_le⟩ := integrable_exp_mono_rate ha0 hσ_le_cm q (fun _ => norm_nonneg _) hU_m_int
      obtain ⟨hW_σ_int, _⟩ := integrable_exp_mono_rate ha0 hσ_le_cm q (fun _ => norm_nonneg _) hW_m_int
      have hCma_pos : 0 < C_mom_a q := hCm_a q
      have hCmm_pos : 0 < C_mom_m q := hCm_m q
      have hpt_bd : ∀ t : ℝ,
          S.augYNorm C.M (S.splitKernel t (g, 0)) ≤
            4 * C_mol * ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * ng ∧
          ‖(S.splitKernel t (g, 0)).1‖ ≤
            C_mol * ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ * ng :=
        fun t => splitKernel_prep_opnorm_bounds C S hν1 hν2 hP1 hci hxc_pos hxc_le2 h5J hE_eq
          hFa_ell hRart_eq hUobsArt_eq hpinY0_eq hFaY0_eq himagB himagL (fun x => (hfourier x).1)
          hKprep_ifc hWprep_ifc t g gu gv hfin hgu_ae hgv_ae
      have hwt_asm : AEStronglyMeasurable (fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|)) volume :=
        ((continuous_abs.pow q).mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_abs))).aestronglyMeasurable
      have hfY_int : Integrable (fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) *
          S.augYNorm C.M (S.splitKernel t (g, 0))) volume := by
        refine (hK_σ_int.const_mul (4 * C_mol * ng)).mono' (hwt_asm.mul (haugY_asm g))
          (Eventually.of_forall fun t => ?_)
        have hy_nn : 0 ≤ S.augYNorm C.M (S.splitKernel t (g, 0)) := by
          unfold FiveModeData.augYNorm R10.y0C2Norm
          exact add_nonneg (add_nonneg
            (R10.y0Norm_nonneg (ha := D.ha) (Pr := D.prof) (P := P) (M := C.M) _) (norm_nonneg _))
            (norm_nonneg _)
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) q)
          (Real.exp_pos (σ * a * |t|)).le) hy_nn)]
        have h1 := mul_le_mul_of_nonneg_left (hpt_bd t).1
          (mul_nonneg (pow_nonneg (abs_nonneg t) q) (Real.exp_pos (σ * a * |t|)).le)
        exact h1.trans_eq (by ring)
      have hfX_int : Integrable (fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) *
          ‖(S.splitKernel t (g, 0)).1‖) volume := by
        have hX_asm : AEStronglyMeasurable (fun t : ℝ => ‖(S.splitKernel t (g, 0)).1‖) volume :=
          (continuous_fst.comp_aestronglyMeasurable hF_g.1.aestronglyMeasurable).norm
        refine (hW_σ_int.const_mul (C_mol * ng)).mono' (hwt_asm.mul hX_asm)
          (Eventually.of_forall fun t => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 := mul_le_mul_of_nonneg_left (hpt_bd t).2
          (mul_nonneg (pow_nonneg (abs_nonneg t) q) (Real.exp_pos (σ * a * |t|)).le)
        exact h1.trans_eq (by ring)
      refine ⟨hfY_int, hfX_int, ?_, ?_⟩
      · have hle : (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) * S.augYNorm C.M (S.splitKernel t (g, 0))) ≤
            ∫ t : ℝ, (4 * C_mol * ng) * (|t| ^ q * Real.exp (σ * a * |t|) *
              ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖) :=
          integral_mono hfY_int (hK_σ_int.const_mul (4 * C_mol * ng)) fun t => by
            have h1 := mul_le_mul_of_nonneg_left (hpt_bd t).1
              (mul_nonneg (pow_nonneg (abs_nonneg t) q) (Real.exp_pos (σ * a * |t|)).le)
            exact h1.trans_eq (by ring)
        rw [integral_const_mul] at hle
        refine hle.trans ?_
        rw [hNq_eval q]
        have h1 : 4 * C_mol * ng * (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) *
              ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖) ≤
            (4 * C_mol * C_mom_a q * (1 + a) ^ D_N_a / (P * a ^ q)) * ng := by
          calc 4 * C_mol * ng * (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) *
                  ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖)
              ≤ 4 * C_mol * ng * (∫ t : ℝ, |t| ^ q * Real.exp (c_a * a * |t|) *
                  ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖) :=
                mul_le_mul_of_nonneg_left hK_σ_le (by positivity)
            _ ≤ 4 * C_mol * ng * (C_mom_a q * (a + 1) ^ D_N_a / (P * a ^ q)) :=
                mul_le_mul_of_nonneg_left hK_a_le (by positivity)
            _ = (4 * C_mol * C_mom_a q * (1 + a) ^ D_N_a / (P * a ^ q)) * ng := by rw [add_comm a 1]; ring
        exact h1.trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by
            have : 0 ≤ C_mol * C_mom_m q * KN_m * (1 + a) ^ DN_m +
                C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a := by positivity
            linarith only [this]) (by positivity)) hng_nn)
      · have hdom_int : Integrable (fun τ : ℝ =>
            (C_mol * ng) * (|τ| ^ q * Real.exp (σ * a * |τ|) *
              ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖) +
            (C_mol * (N_Fa.eval a * √P) * ng) * (|τ| ^ q * Real.exp (σ * a * |τ|) *
              ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖)) volume :=
          (hU_σ_int.const_mul (C_mol * ng)).add (hK_σ_int.const_mul (C_mol * (N_Fa.eval a * √P) * ng))
        have hle : (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) * ‖(S.splitKernel τ (g, 0)).1‖) ≤
            ∫ τ : ℝ, ((C_mol * ng) * (|τ| ^ q * Real.exp (σ * a * |τ|) *
                ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖) +
              (C_mol * (N_Fa.eval a * √P) * ng) * (|τ| ^ q * Real.exp (σ * a * |τ|) *
                ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖)) :=
          integral_mono hfX_int hdom_int fun τ => by
            have h1 : ‖(S.splitKernel τ (g, 0)).1‖ ≤
                C_mol * (‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖ +
                  ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖ * (N_Fa.eval a * √P)) * ng :=
              (hpt_bd τ).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                ((hW_norm τ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFa_le (norm_nonneg _))))
                hCmol_pos.le) hng_nn)
            have h2 := mul_le_mul_of_nonneg_left h1
              (mul_nonneg (pow_nonneg (abs_nonneg τ) q) (Real.exp_pos (σ * a * |τ|)).le)
            exact h2.trans_eq (by ring)
        rw [integral_add (hU_σ_int.const_mul (C_mol * ng))
          (hK_σ_int.const_mul (C_mol * (N_Fa.eval a * √P) * ng)),
          integral_const_mul, integral_const_mul] at hle
        have hterm1 : C_mol * ng * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
              ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖) ≤
            (C_mol * C_mom_m q * KN_m * (1 + a) ^ DN_m / (√P * a ^ q)) * ng := by
          calc C_mol * ng * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
                  ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖)
              ≤ C_mol * ng * (∫ τ : ℝ, |τ| ^ q * Real.exp (c_m * a * |τ|) *
                  ‖Actual.UprepFull canonK canonK' ν β C.H C.Jsp C.Kout τ‖) :=
                mul_le_mul_of_nonneg_left hU_σ_le (by positivity)
            _ ≤ C_mol * ng * (C_mom_m q * (KN_m * (a + 1) ^ DN_m) / (√P * a ^ q)) :=
                mul_le_mul_of_nonneg_left hU_m_le (by positivity)
            _ = (C_mol * C_mom_m q * KN_m * (1 + a) ^ DN_m / (√P * a ^ q)) * ng := by rw [add_comm a 1]; ring
        have hterm2 : C_mol * (N_Fa.eval a * √P) * ng * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
              ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖) ≤
            (C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a / (√P * a ^ q)) * ng := by
          have hsqP : √P * √P = P := Real.mul_self_sqrt hP0.le
          have hsqP0 : 0 < √P := Real.sqrt_pos.mpr hP0
          calc C_mol * (N_Fa.eval a * √P) * ng * (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) *
                  ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖)
              ≤ C_mol * (N_Fa.eval a * √P) * ng * (∫ τ : ℝ, |τ| ^ q * Real.exp (c_a * a * |τ|) *
                  ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P τ‖) :=
                mul_le_mul_of_nonneg_left hK_σ_le (by positivity)
            _ ≤ C_mol * (N_Fa.eval a * √P) * ng * (C_mom_a q * (a + 1) ^ D_N_a / (P * a ^ q)) :=
                mul_le_mul_of_nonneg_left hK_a_le (by positivity)
            _ = (C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a / (√P * a ^ q)) * ng := by
                rw [add_comm a 1]
                have hrat : √P / P = 1 / √P := by
                  rw [div_eq_div_iff hP0.ne' hsqP0.ne', one_mul, hsqP]
                calc C_mol * (N_Fa.eval a * √P) * ng * (C_mom_a q * (1 + a) ^ D_N_a / (P * a ^ q))
                    = (C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a * ng / a ^ q) * (√P / P) := by ring
                  _ = (C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a * ng / a ^ q) * (1 / √P) := by rw [hrat]
                  _ = (C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a / (√P * a ^ q)) * ng := by ring
        refine (hle.trans (add_le_add hterm1 hterm2)).trans ?_
        rw [← add_mul, ← add_div, hNq_eval q]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by
            have : 0 ≤ 4 * C_mol * C_mom_a q * (1 + a) ^ D_N_a := by positivity
            linarith only [this]) (by positivity)) hng_nn
    · -- Pointwise `t = -τ < 0` bound for prepared input
      intro τ hτ
      have hne : -τ ≠ 0 := neg_ne_zero.mpr hτ.ne'
      have hbd := (splitKernel_prep_opnorm_bounds C S hν1 hν2 hP1 hci hxc_pos hxc_le2 h5J hE_eq
        hFa_ell hRart_eq hUobsArt_eq hpinY0_eq hFaY0_eq himagB himagL (fun x => (hfourier x).1)
        hKprep_ifc hWprep_ifc (-τ) g gu gv hfin hgu_ae hgv_ae).1
      have hpt := (hK_pt_a (-τ) hne).1
      rw [abs_neg, abs_of_pos hτ] at hpt
      have hK_le : ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P (-τ)‖ ≤
          C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / (P * τ) := by
        have hexp_le : Real.exp (σ * a * τ) ≤ Real.exp (b_a * a * τ) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ_le_ba ha0.le) hτ.le)
        have h1 : τ * Real.exp (σ * a * τ) *
              ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P (-τ)‖ ≤
            C_pt_a * (a + 1) ^ D_N_a / P :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hτ.le) (norm_nonneg _)).trans hpt
        have h2 : ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P (-τ)‖ ≤
            (C_pt_a * (a + 1) ^ D_N_a / P) / (τ * Real.exp (σ * a * τ)) :=
          (le_div_iff₀ (show 0 < τ * Real.exp (σ * a * τ) by positivity)).mpr
            (by rw [mul_comm]; exact h1)
        refine h2.trans_eq ?_
        rw [Real.exp_neg]; field_simp [hP0.ne', hτ.ne', (Real.exp_pos (σ * a * τ)).ne']
      refine hbd.trans ?_
      dsimp only [Npt]; rw [PosPoly.eval_oneAddPow, add_comm 1 a]
      calc 4 * C_mol * ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P (-τ)‖ * ng
          ≤ 4 * C_mol * (C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / (P * τ)) * ng :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (by positivity)) hng_nn
        _ = 4 * C_mol * C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / (P * τ) * ng := by ring
  · -- (2) Burning branch (unconditional for ALL `h : HSpace a`)
    intro h
    let src := R10.burnSource ν D.prof h
    have hsrc_act : src = Actual.burnOp canonK canonK' ν β h :=
      congrArg (fun op => op h) (Actual.prof_burnSource_eq hE_eq.symm)
    have hF_src := (hfourier src).1
    have hburn_pt : ∀ t : ℝ,
        S.augYNorm C.M (S.splitKernel t (src, 0)) ≤
          4 * ‖Actual.KburnFull canonK canonK' ν β C.M wPin P t‖ * ‖h‖ ∧
        ‖(S.splitKernel t (src, 0)).1‖ ≤
          ‖Actual.WburnFull canonK canonK' ν β C.M wPin P t‖ * ‖h‖ := fun t =>
      splitKernel_burn_opnorm_bounds S hν1 hν2 hP1 C.hM_pos hci hE_eq
        hFa_ell hRart_eq hUobsArt_eq hpinY0_eq hFaY0_eq himagB himagL hKburn_ifc hWburn_ifc
        hsrc_act hF_src t
    have hY_pt := fun t => (hburn_pt t).1
    have hX_pt := fun t => (hburn_pt t).2
    refine ⟨hF_src.1,
      fun t ht => hF_src.2.1.continuousAt (isOpen_compl_singleton.mem_nhds ht),
      hF_src.2.2.2, ?_, ?_⟩
    · intro q
      have hKb_int := (hK_mom_a q).2.2.1
      have hKb_le := (hK_mom_a q).2.2.2
      have hWb_int := (hK_mom_m q).2.2.2.2.2.2.2.2.2.1
      have hWp_int := (hK_mom_m q).2.2.2.2.2.2.2.2.1
      have hW_sum_le := (hK_mom_m q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      obtain ⟨hKb_σ_int, hKb_σ_le⟩ := integrable_exp_mono_rate ha0 hσ_le_ca q (fun _ => norm_nonneg _) hKb_int
      obtain ⟨hWb_σ_int, hWb_σ_le⟩ := integrable_exp_mono_rate ha0 hσ_le_cm q (fun _ => norm_nonneg _) hWb_int
      have hCma_pos : 0 < C_mom_a q := hCm_a q
      have hCmm_pos : 0 < C_mom_m q := hCm_m q
      have hCmol_ge1 : 1 ≤ C_mol := by
        dsimp only [C_mol]; have : 0 < (2 : ℝ) ^ C.Jsp := Real.rpow_pos_of_pos two_pos _; linarith
      have hwt_asm : AEStronglyMeasurable (fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|)) volume :=
        ((continuous_abs.pow q).mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_abs))).aestronglyMeasurable
      have hfY_int : Integrable (fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) *
          S.augYNorm C.M (S.splitKernel t (src, 0))) volume := by
        refine (hKb_σ_int.const_mul (4 * ‖h‖)).mono' (hwt_asm.mul (haugY_asm src))
          (Eventually.of_forall fun t => ?_)
        have hy_nn : 0 ≤ S.augYNorm C.M (S.splitKernel t (src, 0)) := by
          unfold FiveModeData.augYNorm R10.y0C2Norm
          exact add_nonneg (add_nonneg
            (R10.y0Norm_nonneg (ha := D.ha) (Pr := D.prof) (P := P) (M := C.M) _) (norm_nonneg _))
            (norm_nonneg _)
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) q)
          (Real.exp_pos (σ * a * |t|)).le) hy_nn)]
        have h1 := mul_le_mul_of_nonneg_left (hY_pt t)
          (mul_nonneg (pow_nonneg (abs_nonneg t) q) (Real.exp_pos (σ * a * |t|)).le)
        exact h1.trans_eq (by ring)
      have hfX_int : Integrable (fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) *
          ‖(S.splitKernel t (src, 0)).1‖) volume := by
        have hX_asm : AEStronglyMeasurable (fun t : ℝ => ‖(S.splitKernel t (src, 0)).1‖) volume :=
          (continuous_fst.comp_aestronglyMeasurable hF_src.1.aestronglyMeasurable).norm
        refine (hWb_σ_int.const_mul ‖h‖).mono' (hwt_asm.mul hX_asm)
          (Eventually.of_forall fun t => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 := mul_le_mul_of_nonneg_left (hX_pt t)
          (mul_nonneg (pow_nonneg (abs_nonneg t) q) (Real.exp_pos (σ * a * |t|)).le)
        exact h1.trans_eq (by ring)
      refine ⟨hfY_int, hfX_int, ?_, ?_⟩
      · have hle : (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) * S.augYNorm C.M (S.splitKernel t (src, 0))) ≤
            ∫ t : ℝ, (4 * ‖h‖) * (|t| ^ q * Real.exp (σ * a * |t|) *
              ‖Actual.KburnFull canonK canonK' ν β C.M wPin P t‖) :=
          integral_mono hfY_int (hKb_σ_int.const_mul (4 * ‖h‖)) fun t => by
            have h1 := mul_le_mul_of_nonneg_left (hY_pt t)
              (mul_nonneg (pow_nonneg (abs_nonneg t) q) (Real.exp_pos (σ * a * |t|)).le)
            exact h1.trans_eq (by ring)
        rw [integral_const_mul] at hle
        refine hle.trans ?_
        rw [hNq_eval q]
        have h1 : 4 * ‖h‖ * (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) *
              ‖Actual.KburnFull canonK canonK' ν β C.M wPin P t‖) ≤
            (4 * C_mom_a q * (1 + a) ^ D_N_a / a ^ q) * ‖h‖ := by
          calc 4 * ‖h‖ * (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) *
                  ‖Actual.KburnFull canonK canonK' ν β C.M wPin P t‖)
              ≤ 4 * ‖h‖ * (∫ t : ℝ, |t| ^ q * Real.exp (c_a * a * |t|) *
                  ‖Actual.KburnFull canonK canonK' ν β C.M wPin P t‖) :=
                mul_le_mul_of_nonneg_left hKb_σ_le (by positivity)
            _ ≤ 4 * ‖h‖ * (C_mom_a q * (a + 1) ^ D_N_a / a ^ q) :=
                mul_le_mul_of_nonneg_left hKb_le (by positivity)
            _ = (4 * C_mom_a q * (1 + a) ^ D_N_a / a ^ q) * ‖h‖ := by rw [add_comm a 1]; ring
        have hcoef : 4 * C_mom_a q * (1 + a) ^ D_N_a ≤ 4 * C_mol * C_mom_a q * (1 + a) ^ D_N_a := by
          have := mul_le_mul_of_nonneg_left hCmol_ge1 (show 0 ≤ 4 * C_mom_a q * (1 + a) ^ D_N_a by positivity)
          linarith only [this]
        exact h1.trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by
            have : 0 ≤ C_mol * C_mom_m q * KN_m * (1 + a) ^ DN_m +
                C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a := by positivity
            linarith only [hcoef, this]) (by positivity)) (norm_nonneg h))
      · have hWb_le : (∫ t : ℝ, |t| ^ q * Real.exp (c_m * a * |t|) *
              ‖Actual.WburnFull canonK canonK' ν β C.M wPin P t‖) ≤
            C_mom_m q * (KN_m * (a + 1) ^ DN_m) / a ^ q := by
          have hsum_int : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c_m * a * |t|) *
              (‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ +
               ‖Actual.WburnFull canonK canonK' ν β C.M wPin P t‖)) volume := by
            have hrew : (fun t : ℝ => |t| ^ q * Real.exp (c_m * a * |t|) *
                (‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ +
                 ‖Actual.WburnFull canonK canonK' ν β C.M wPin P t‖)) =
                fun t : ℝ => |t| ^ q * Real.exp (c_m * a * |t|) *
                  ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ +
                |t| ^ q * Real.exp (c_m * a * |t|) *
                  ‖Actual.WburnFull canonK canonK' ν β C.M wPin P t‖ := by funext t; ring
            rw [hrew]; exact hWp_int.add hWb_int
          refine (integral_mono hWb_int hsum_int fun t => ?_).trans hW_sum_le
          have h1 : ‖Actual.WburnFull canonK canonK' ν β C.M wPin P t‖ ≤
              ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin P t‖ +
              ‖Actual.WburnFull canonK canonK' ν β C.M wPin P t‖ :=
            le_add_of_nonneg_left (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have hle : (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) * ‖(S.splitKernel t (src, 0)).1‖) ≤
            ∫ t : ℝ, ‖h‖ * (|t| ^ q * Real.exp (σ * a * |t|) *
              ‖Actual.WburnFull canonK canonK' ν β C.M wPin P t‖) :=
          integral_mono hfX_int (hWb_σ_int.const_mul ‖h‖) fun t => by
            have h1 := mul_le_mul_of_nonneg_left (hX_pt t)
              (mul_nonneg (pow_nonneg (abs_nonneg t) q) (Real.exp_pos (σ * a * |t|)).le)
            exact h1.trans_eq (by ring)
        rw [integral_const_mul] at hle
        refine hle.trans ?_
        rw [hNq_eval q]
        have h1 : ‖h‖ * (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) *
              ‖Actual.WburnFull canonK canonK' ν β C.M wPin P t‖) ≤
            (C_mom_m q * KN_m * (1 + a) ^ DN_m / a ^ q) * ‖h‖ := by
          calc ‖h‖ * (∫ t : ℝ, |t| ^ q * Real.exp (σ * a * |t|) *
                  ‖Actual.WburnFull canonK canonK' ν β C.M wPin P t‖)
              ≤ ‖h‖ * (∫ t : ℝ, |t| ^ q * Real.exp (c_m * a * |t|) *
                  ‖Actual.WburnFull canonK canonK' ν β C.M wPin P t‖) :=
                mul_le_mul_of_nonneg_left hWb_σ_le (norm_nonneg h)
            _ ≤ ‖h‖ * (C_mom_m q * (KN_m * (a + 1) ^ DN_m) / a ^ q) :=
                mul_le_mul_of_nonneg_left hWb_le (norm_nonneg h)
            _ = (C_mom_m q * KN_m * (1 + a) ^ DN_m / a ^ q) * ‖h‖ := by rw [add_comm a 1]; ring
        have hcoef : C_mom_m q * KN_m * (1 + a) ^ DN_m ≤ C_mol * C_mom_m q * KN_m * (1 + a) ^ DN_m := by
          have := mul_le_mul_of_nonneg_left hCmol_ge1 (show 0 ≤ C_mom_m q * KN_m * (1 + a) ^ DN_m by positivity)
          linarith only [this]
        exact h1.trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by
            have : 0 ≤ 4 * C_mol * C_mom_a q * (1 + a) ^ D_N_a := by positivity
            have : 0 ≤ C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a := by positivity
            linarith only [hcoef, ‹0 ≤ 4 * C_mol * C_mom_a q * (1 + a) ^ D_N_a›,
              ‹0 ≤ C_mol * C_mom_a q * (1 + a) ^ D_N_a * N_Fa.eval a›]) (by positivity)) (norm_nonneg h))
    · -- Pointwise `t = -τ < 0` bound for burning input
      intro τ hτ
      have hne : -τ ≠ 0 := neg_ne_zero.mpr hτ.ne'
      have hpt := (hK_pt_a (-τ) hne).2
      rw [abs_neg, abs_of_pos hτ] at hpt
      have hK_le : ‖Actual.KburnFull canonK canonK' ν β C.M wPin P (-τ)‖ ≤
          C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / τ := by
        have hexp_le : Real.exp (σ * a * τ) ≤ Real.exp (b_a * a * τ) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ_le_ba ha0.le) hτ.le)
        have h1 : τ * Real.exp (σ * a * τ) *
              ‖Actual.KburnFull canonK canonK' ν β C.M wPin P (-τ)‖ ≤
            C_pt_a * (a + 1) ^ D_N_a :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hτ.le) (norm_nonneg _)).trans hpt
        have h2 : ‖Actual.KburnFull canonK canonK' ν β C.M wPin P (-τ)‖ ≤
            (C_pt_a * (a + 1) ^ D_N_a) / (τ * Real.exp (σ * a * τ)) :=
          (le_div_iff₀ (show 0 < τ * Real.exp (σ * a * τ) by positivity)).mpr
            (by rw [mul_comm]; exact h1)
        refine h2.trans_eq ?_
        rw [Real.exp_neg]; field_simp [hτ.ne', (Real.exp_pos (σ * a * τ)).ne']
      have hCmol_ge1 : 1 ≤ C_mol := by
        dsimp only [C_mol]; have : 0 < (2 : ℝ) ^ C.Jsp := Real.rpow_pos_of_pos two_pos _; linarith
      refine (hY_pt (-τ)).trans ?_
      dsimp only [Npt]; rw [PosPoly.eval_oneAddPow, add_comm 1 a]
      have h1 : 4 * (C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / τ) ≤
          4 * C_mol * C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / τ := by
        have h' := mul_le_mul_of_nonneg_left hCmol_ge1
          (show 0 ≤ 4 * C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / τ by positivity)
        calc 4 * (C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / τ)
            = (4 * C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / τ) * 1 := by ring
          _ ≤ (4 * C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / τ) * C_mol := h'
          _ = 4 * C_mol * C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / τ := by ring
      calc 4 * ‖Actual.KburnFull canonK canonK' ν β C.M wPin P (-τ)‖ * ‖h‖
          ≤ 4 * (C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / τ) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (by norm_num)) (norm_nonneg h)
        _ ≤ 4 * C_mol * C_pt_a * (a + 1) ^ D_N_a * Real.exp (-(σ * a * τ)) / τ * ‖h‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg h)

/-- **Uniform-window `artificialv4_fullkernel_final` for `Φ.PF`** (`ν⁻¹ < 1 + kernelEpsStar`). -/
theorem artificialv4_fullkernel_VIIA_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hν : ν⁻¹ < 1 + kernelEpsStar) (C : CutsData) :
    artificialv4_fullkernel_final Φ.PF C := by
  refine flip_artificialv4_fullkernel_final Φ.base Φ.σ Φ.hσ ?_
  obtain ⟨σ, Npt, β₀, hσ, hβ, NqFam, hall⟩ := base_artificialv4_fullkernel_VIIA_explicit Φ hν C
  refine ⟨σ, Npt, β₀, hσ, hβ, NqFam, fun β hβm hβ0 => ?_⟩
  obtain ⟨hprep, hburn⟩ := hall β hβm hβ0
  exact ⟨fun g gu gv h1 h2 hfin hae1 hae2 => ⟨_, hprep g gu gv h1 h2 hfin hae1 hae2⟩,
    fun h => ⟨_, hburn h⟩⟩

/-! ### Section 3: `allpairv4_kernel_VI5_final` (+ complex ordinary `L¹` moments) -/

set_option maxHeartbeats 3200000 in
/-- Uniform-window `allpairv4_kernel_final` for `Φ.base` together with the complex-valued ordinary
source `L¹(ℝ)` exponential moment bound (used directly by `ct17_moments_final` Branch 3). -/
private theorem base_allpairv4_kernel_VI5_ext {ν : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hν : ν⁻¹ < 1 + kernelEpsStar) (C : CutsData) :
    allpairv4_kernel_final Φ.base C ∧
    ∃ (σo βo : ℝ) (No : PosPoly), 0 < σo ∧ Φ.β₁ ≤ βo ∧
      ∀ β (hβ : Φ.β₁ ≤ β), βo ≤ β →
        let a := refA ν β
        let P := refP ν β
        let S := Φ.base.five β hβ
        ∀ g : H2Space a,
          Integrable (fun t : ℝ => |t| ^ 0 * Real.exp (σo * a * |t|) * S.augYNorm C.M (S.splitKernel t (g, 0))) volume ∧
          Integrable (fun t : ℝ => |t| ^ 0 * Real.exp (σo * a * |t|) * ‖(S.splitKernel t (g, 0)).1‖) volume ∧
          (∫ t : ℝ, |t| ^ 0 * Real.exp (σo * a * |t|) * S.augYNorm C.M (S.splitKernel t (g, 0))) ≤ No.eval a * P * ‖g‖ ∧
          (∫ t : ℝ, |t| ^ 0 * Real.exp (σo * a * |t|) * ‖(S.splitKernel t (g, 0)).1‖) ≤ No.eval a * P * ‖g‖ := by
  have hKout_nn : 0 ≤ C.Kout := le_trans (by linarith [C.hKf, C.hKh, C.hKhg, C.hKin_gt_Kg]) C.Kin_le_Kout
  have hJsp_nn : 0 ≤ C.Jsp := by linarith [C.hJsp]
  have hL1 : 1 < ν⁻¹ := Φ.hL1
  have hL2c : ν⁻¹ < 1 + canonEpsStar := Φ.hL2
  have hL2u : ν⁻¹ < 1 + unifEpsStar canonColdFamily := lt_unif_of_kernelEpsStar hν
  have hwPin : IsPinWeight wPin := Φ.hwPin
  let β₁ := Φ.β₁
  have hβ₁ : canonBetaMin ν ≤ β₁ := Φ.hβ₁
  have hpin := Φ.hpin
  obtain ⟨hν1, hν2, _, c_a, _, C_mom_a, D_N_a, β_act, hc_a, _, _, _, hCm_a, hact_fam⟩ :=
    artificialv4_fullkernel_actual_at_unifEpsStar canonColdFamily hL1 hL2u
      C.hM_pos C.hH hJsp_nn hKout_nn one_pos le_rfl
      hwPin.1.continuous hwPin.2.1 hwPin.2.2
  obtain ⟨c_m, KN_m, DN_m, C_mom_m, β_amb, hc_m, hKNm1, hCm_m, hamb_fam⟩ :=
    ambientkernelv4_theorem_actual_at_unifEpsStar canonColdFamily hL1 hL2u
      C.hM_pos C.hH hJsp_nn hKout_nn one_pos le_rfl
      hwPin.1.continuous hwPin.2.1 hwPin.2.2
  obtain ⟨b_o, hb_o, _, hord_c⟩ :=
    ordinarykernelv4_theorem_actual_at_unifEpsStar canonColdFamily hL1 hL2u
      C.hM_pos one_pos le_rfl hwPin.1.continuous hwPin.2.1 hwPin.2.2
  obtain ⟨b_f, hb_f, _, hfld_c⟩ :=
    ordinarykernelv4_field_actual_at_unifEpsStar canonColdFamily hL1 hL2u
      (H := C.H) (J := C.Jsp) (Kg := C.Kout) C.hM_pos one_pos le_rfl
      hwPin.1.continuous hwPin.2.1 hwPin.2.2
  let cKer : ℝ := min (min c_a c_m) (min (b_o / 2) (b_f / 2))
  have hcKer_pos : 0 < cKer := lt_min (lt_min hc_a hc_m) (lt_min (by positivity) (by positivity))
  have hcKer_le_ca : cKer ≤ c_a := (min_le_left _ _).trans (min_le_left _ _)
  have hcKer_le_cm : cKer ≤ c_m := (min_le_left _ _).trans (min_le_right _ _)
  have hcKer_lt_bo : cKer < b_o :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith only [hb_o])
  have hcKer_lt_bf : cKer < b_f :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith only [hb_f])
  obtain ⟨KN_o, DN_o, _, C_mom_o, β_ord, hKNo1, _, hCm_o, hord_fam⟩ := hord_c hcKer_pos hcKer_lt_bo
  obtain ⟨KN_f, DN_f, C_mom_f, β_fld, hKNf1, hCm_f, hfld_fam⟩ := hfld_c hcKer_pos hcKer_lt_bf
  obtain ⟨β_br, _, hbr⟩ := actual_fourier_bridge_of_canonPF hL1 hL2c hwPin hβ₁ hpin C
  let C_mol : ℝ := 2 + 2 ^ C.Jsp
  have hCmol_pos : 0 < C_mol := by
    dsimp only [C_mol]; have : 0 < (2 : ℝ) ^ C.Jsp := Real.rpow_pos_of_pos two_pos _; linarith
  let Nprep : ℕ → PosPoly := fun q =>
    (PosPoly.oneAddPow (4 * C_mol * C_mom_a q) (by have := hCm_a q; positivity) D_N_a).add
      (PosPoly.oneAddPow (C_mol * C_mom_m q * KN_m) (by have := hCm_m q; positivity) DN_m)
  let Nburn : ℕ → PosPoly := fun q =>
    (PosPoly.oneAddPow (4 * C_mom_a q) (by have := hCm_a q; positivity) D_N_a).add
      (PosPoly.oneAddPow (C_mom_m q * KN_m) (by have := hCm_m q; positivity) DN_m)
  let Nord : ℕ → PosPoly := fun q =>
    (PosPoly.oneAddPow (4 * C_mom_o q * KN_o) (by have := hCm_o q; positivity) DN_o).add
      (PosPoly.oneAddPow (C_mom_f q * KN_f) (by have := hCm_f q; positivity) DN_f)
  let βKer : ℝ := max (max β₁ β_br) (max (max β_act β_amb) (max β_ord β_fld))
  have hβKer_ge : β₁ ≤ βKer := le_trans (le_max_left _ _) (le_max_left _ _)
  -- Shared per-`β` construction yielding BOTH the `allpairv4_kernel_final` witness AND complex ordinary moments
  have hperBeta : ∀ (β : ℝ) (hβ : β₁ ≤ β), βKer ≤ β →
      let as := refA ν β
      let Ps := refP ν β
      let Es := profEvalE ν β
      let Ds := Φ.base.coupled β hβ
      let Ss := Φ.base.five β hβ
      (∃ (KprepY KprepX Kburn Kord : ℝ → ℝ),
        (∀ T, 0 ≤ KprepY T ∧ 0 ≤ KprepX T ∧ 0 ≤ Kburn T ∧ 0 ≤ Kord T) ∧
        (∀ (T : ℝ) (gu gv : ℝ → ℝ),
          AEStronglyMeasurable gu (volume.restrict (Ioi 0)) →
          AEStronglyMeasurable gv (volume.restrict (Ioi 0)) →
          IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) →
          IsPrepFinite Ps C.Jsp C.Kout gu gv →
          let src : H2Space as :=
            (R10.toLpOU as (fun x => (gu x : ℂ)), R10.toLpOU as (fun x => (gv x : ℂ)))
          Ss.augYNorm C.M (Ss.splitKernel T (src, 0)) ≤
            KprepY T * prepFnNorm as Ps C.H C.Jsp C.Kout gu gv ∧
          ‖(Ss.splitKernel T (src, 0)).1‖ ≤
            KprepX T * prepFnNorm as Ps C.H C.Jsp C.Kout gu gv) ∧
        (∀ (T : ℝ) (r : ℝ → ℝ),
          AEStronglyMeasurable r (volume.restrict (Ioi 0)) →
          IntegrableOn (fun x => ((√(Es x))⁻¹ * r x) ^ 2 * gw as x) (Ioi 0) →
          let src : H2Space as :=
            (R10.toLpOU as (fun x => (-(r x) : ℂ)), R10.toLpOU as (fun x => (ν⁻¹ * r x : ℂ)))
          Ss.augYNorm C.M (Ss.splitKernel T (src, 0)) + ‖(Ss.splitKernel T (src, 0)).1‖ ≤
            Kburn T * xNorm as (fun x => (√(Es x))⁻¹ * r x)) ∧
        (∀ (T : ℝ) (gu gv : ℝ → ℝ),
          AEStronglyMeasurable gu (volume.restrict (Ioi 0)) →
          AEStronglyMeasurable gv (volume.restrict (Ioi 0)) →
          IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) →
          let src : H2Space as :=
            (R10.toLpOU as (fun x => (gu x : ℂ)), R10.toLpOU as (fun x => (gv x : ℂ)))
          Ss.augYNorm C.M (Ss.splitKernel T (src, 0)) + ‖(Ss.splitKernel T (src, 0)).1‖ ≤
            Kord T * x2Norm as gu gv) ∧
        (∀ (T : ℝ) (src : H2Space as), R10.pairFormDomain Ds.ha (Ss.splitKernel T (src, 0)).1) ∧
        (∀ q : ℕ,
          Integrable (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * KprepY T) ∧
          (∫ T, |T| ^ q * Real.exp (cKer * as * |T|) * KprepY T) ≤ (Nprep q).eval as / (Ps * as ^ q)) ∧
        (∀ q : ℕ,
          Integrable (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * KprepX T) ∧
          (∫ T, |T| ^ q * Real.exp (cKer * as * |T|) * KprepX T) ≤ (Nprep q).eval as / as ^ q) ∧
        (∀ q : ℕ,
          Integrable (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * Kburn T) ∧
          (∫ T, |T| ^ q * Real.exp (cKer * as * |T|) * Kburn T) ≤ (Nburn q).eval as / as ^ q) ∧
        (∀ q : ℕ,
          Integrable (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * Kord T) ∧
          (∫ T, |T| ^ q * Real.exp (cKer * as * |T|) * Kord T) ≤ (Nord q).eval as * Ps / as ^ q) ∧
        (∀ (s₀ s₁ s : ℝ) (Gu Gv : ℝ → ℝ → ℝ),
          s₀ < s₁ → s ∈ Icc s₀ s₁ →
          Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Gu)) →
          Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Gv)) →
          (∀ t ∈ Icc s₀ s₁, IntegrableOn (fun x => (Gu t x ^ 2 + Gv t x ^ 2) * gw as x) (Ioi 0)) →
          AEStronglyMeasurable (fun t =>
            let src : H2Space as :=
              (R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ)))
            Ss.augYNorm C.M (Ss.splitKernel (s - t) (src, 0))) (volume.restrict (Icc s₀ s₁)) ∧
          AEStronglyMeasurable (fun t =>
            let src : H2Space as :=
              (R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ)))
            ‖(Ss.splitKernel (s - t) (src, 0)).1‖) (volume.restrict (Icc s₀ s₁)))) ∧
      (∀ g : H2Space as,
        Integrable (fun t : ℝ => |t| ^ 0 * Real.exp (cKer * as * |t|) * Ss.augYNorm C.M (Ss.splitKernel t (g, 0))) volume ∧
        Integrable (fun t : ℝ => |t| ^ 0 * Real.exp (cKer * as * |t|) * ‖(Ss.splitKernel t (g, 0)).1‖) volume ∧
        (∫ t : ℝ, |t| ^ 0 * Real.exp (cKer * as * |t|) * Ss.augYNorm C.M (Ss.splitKernel t (g, 0))) ≤ (Nord 0).eval as * Ps * ‖g‖ ∧
        (∫ t : ℝ, |t| ^ 0 * Real.exp (cKer * as * |t|) * ‖(Ss.splitKernel t (g, 0)).1‖) ≤ (Nord 0).eval as * Ps * ‖g‖) := by
    intro β hβ hβKer
    have hβbr' : β_br ≤ β := le_trans (le_max_right _ _) ((le_max_left _ _).trans hβKer)
    have hβact' : β_act ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ((le_max_right _ _).trans hβKer))
    have hβamb' : β_amb ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ((le_max_right _ _).trans hβKer))
    have hβord' : β_ord ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans hβKer))
    have hβfld' : β_fld ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans hβKer))
    let as := refA ν β
    let Ps := refP ν β
    let Es := profEvalE ν β
    let Ds := Φ.base.coupled β hβ
    let Ss := Φ.base.five β hβ
    have ha0 : 0 < as := Ds.ha
    have hP0 : 0 < Ps := Ss.hP_pos
    obtain ⟨_, hP1, h2aP, hci, hxc_pos, hxc_le2, h5J, hE_eq, hFa_ell, himagB, himagL,
      hRart_eq, hUobsArt_eq, hpinY0_eq, hFaY0_eq, hfourier⟩ := hbr β hβ hβbr'
    obtain ⟨_, _, _, _, _, _, hϖ_a⟩ := hact_fam β hβact'
    obtain ⟨hKprep_ifc, hKburn_ifc, _, hK_mom_a⟩ := hϖ_a Ps h2aP
      (show 1 * Actual.famP canonK canonK' ν β ≤ Ps by rw [one_mul]; rfl)
      (show Ps ≤ 1 * Actual.famP canonK canonK' ν β by rw [one_mul]; rfl)
    obtain ⟨_, _, _, _, _, hϖ_m⟩ := hamb_fam β hβamb'
    obtain ⟨_, _, _, _, _, _, _, hWprep_ifc, _, hWburn_ifc, _, hK_mom_m⟩ := hϖ_m Ps h2aP
      (show 1 * Actual.famP canonK canonK' ν β ≤ Ps by rw [one_mul]; rfl)
      (show Ps ≤ 1 * Actual.famP canonK canonK' ν β by rw [one_mul]; rfl)
    obtain ⟨_, _, _, _, _, hϖ_o⟩ := hord_fam β hβord'
    obtain ⟨_, _, hKord_ifc, _, _, hK_mom_o⟩ := hϖ_o Ps h2aP
      (show 1 * Actual.famP canonK canonK' ν β ≤ Ps by rw [one_mul]; rfl)
      (show Ps ≤ 1 * Actual.famP canonK canonK' ν β by rw [one_mul]; rfl)
    obtain ⟨_, _, _, _, _, hϖ_f⟩ := hfld_fam β hβfld'
    obtain ⟨_, _, _, hKW_ifc, _, hK_mom_f⟩ := hϖ_f Ps h2aP
      (show 1 * Actual.famP canonK canonK' ν β ≤ Ps by rw [one_mul]; rfl)
      (show Ps ≤ 1 * Actual.famP canonK canonK' ν β by rw [one_mul]; rfl)
    let KprepY : ℝ → ℝ := fun T =>
      4 * C_mol * ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖
    let KprepX : ℝ → ℝ := fun T =>
      C_mol * ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖
    let Kburn : ℝ → ℝ := fun T =>
      4 * ‖Actual.KburnFull canonK canonK' ν β C.M wPin Ps T‖ +
      ‖Actual.WburnFull canonK canonK' ν β C.M wPin Ps T‖
    let Kord : ℝ → ℝ := fun T =>
      4 * ‖Actual.KordFull canonK canonK' ν β C.M wPin Ps T‖ +
      ‖Actual.KWFull canonK canonK' ν β C.M wPin Ps T‖
    have haugY_zero : Ss.augYNorm C.M (0 : AugSpace as) = 0 := by
      have h0dom : R10.pairFormDomain Ds.ha (0 : H2Space as) :=
        R10.pairFormDomain.of_ouDomain (Submodule.zero_mem _)
      have hy00 : R10.y0Norm Ds.ha Ds.prof Ps C.M (0 : H2Space as) = 0 := by
        have h := Actual.y0Norm_le_two_mul_norm_toY0 (M := C.M) (Pr := Ds.prof) (hP0 := hP0) h0dom
        have hto0 : Actual.toY0 (M := C.M) Ds.ha Ds.prof hP0 (0 : H2Space as) h0dom = 0 := by
          simpa using Actual.toY0_smul (M := C.M) (Pr := Ds.prof) (hP0 := hP0) (0 : ℂ) h0dom
        rw [hto0, norm_zero, mul_zero] at h
        exact le_antisymm h (R10.y0Norm_nonneg (ha := Ds.ha) (Pr := Ds.prof) (P := Ps) (M := C.M) (0 : H2Space as))
      change R10.y0Norm Ds.ha Ds.prof Ps C.M (0 : H2Space as) + ‖(0 : ℂ)‖ +
        ‖(Ps : ℂ) * Ss.ellCLM (0 : H2Space as)‖ = 0
      rw [hy00, map_zero, mul_zero, norm_zero]; ring
    have hmem_pair : ∀ (gu gv : ℝ → ℝ),
        AEStronglyMeasurable gu (volume.restrict (Ioi 0)) →
        AEStronglyMeasurable gv (volume.restrict (Ioi 0)) →
        IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) →
        MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure as) ∧
        ‖((R10.toLpOU as (fun x => (gu x : ℂ)), R10.toLpOU as (fun x => (gv x : ℂ))) : H2Space as)‖ ≤
          x2Norm as gu gv := by
      intro gu gv hgu_m hgv_m hpair_int
      have hgu_sq_int : IntegrableOn (fun x => gu x ^ 2 * gw as x) (Ioi 0) :=
        hpair_int.mono' ((hgu_m.pow 2).mul (continuous_gw as).aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos as x).le)]
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (gw_pos as x).le)
      have hgv_sq_int : IntegrableOn (fun x => gv x ^ 2 * gw as x) (Ioi 0) :=
        hpair_int.mono' ((hgv_m.pow 2).mul (continuous_gw as).aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos as x).le)]
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (gw_pos as x).le)
      have hgu_asm : AEStronglyMeasurable (fun x : ℝ => (gu x : ℂ)) (ouMeasure as) :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hgu_m).mono_ac
          (withDensity_absolutelyContinuous (volume.restrict (Ioi 0)) (fun x => ENNReal.ofReal (ouW as x)))
      have hgv_asm : AEStronglyMeasurable (fun x : ℝ => (gv x : ℂ)) (ouMeasure as) :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hgv_m).mono_ac
          (withDensity_absolutelyContinuous (volume.restrict (Ioi 0)) (fun x => ENNReal.ofReal (ouW as x)))
      have hgu_mem : MemLp (fun x : ℝ => (gu x : ℂ)) 2 (ouMeasure as) := by
        rw [memLp_two_iff_integrable_sq_norm hgu_asm, ouMeasure,
          integrable_withDensity_iff (measurable_ouDensity as) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        refine IntegrableOn.congr_fun hgu_sq_int (fun x _ => ?_) measurableSet_Ioi
        have hgw : ouW as x = gw as x := by unfold ouW gw; congr 1; ring
        rw [ENNReal.toReal_ofReal (ouW_pos as x).le, hgw, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hgv_mem : MemLp (fun x : ℝ => (gv x : ℂ)) 2 (ouMeasure as) := by
        rw [memLp_two_iff_integrable_sq_norm hgv_asm, ouMeasure,
          integrable_withDensity_iff (measurable_ouDensity as) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        refine IntegrableOn.congr_fun hgv_sq_int (fun x _ => ?_) measurableSet_Ioi
        have hgw : ouW as x = gw as x := by unfold ouW gw; congr 1; ring
        rw [ENNReal.toReal_ofReal (ouW_pos as x).le, hgw, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      refine ⟨hgu_mem, hgv_mem, ?_⟩
      let src : H2Space as := (R10.toLpOU as (fun x => (gu x : ℂ)), R10.toLpOU as (fun x => (gv x : ℂ)))
      have hsq1 : ‖src.1‖ ^ 2 = ∫ x in Ioi (0 : ℝ), gu x ^ 2 * gw as x := by
        rw [norm_sq_eq_integral src.1, integral_ouMeasure as]
        refine setIntegral_congr_ae measurableSet_Ioi ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
          (ouMeasure_ac as (R10.toLpOU_coeFn_of_memLp hgu_mem))] with x hx hxi
        have hgw : ouW as x = gw as x := by unfold ouW gw; congr 1; ring
        rw [smul_eq_mul, mul_comm, hx hxi, hgw, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hsq2 : ‖src.2‖ ^ 2 = ∫ x in Ioi (0 : ℝ), gv x ^ 2 * gw as x := by
        rw [norm_sq_eq_integral src.2, integral_ouMeasure as]
        refine setIntegral_congr_ae measurableSet_Ioi ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
          (ouMeasure_ac as (R10.toLpOU_coeFn_of_memLp hgv_mem))] with x hx hxi
        have hgw : ouW as x = gw as x := by unfold ouW gw; congr 1; ring
        rw [smul_eq_mul, mul_comm, hx hxi, hgw, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hsum_sq : ‖src.1‖ ^ 2 + ‖src.2‖ ^ 2 =
          ∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw as x := by
        rw [hsq1, hsq2, ← integral_add hgu_sq_int hgv_sq_int]
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
      unfold x2Norm; rw [← hsum_sq]
      have hmax_sq : ‖src‖ ^ 2 ≤ ‖src.1‖ ^ 2 + ‖src.2‖ ^ 2 := by
        rw [Prod.norm_def]
        rcases max_cases ‖src.1‖ ‖src.2‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        · linarith only [sq_nonneg ‖src.2‖]
        · linarith only [sq_nonneg ‖src.1‖]
      exact Real.le_sqrt_of_sq_le hmax_sq
    have hKord_mom_all : ∀ q : ℕ,
        Integrable (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * Kord T) ∧
        (∫ T, |T| ^ q * Real.exp (cKer * as * |T|) * Kord T) ≤ (Nord q).eval as * Ps / as ^ q := by
      intro q
      have hKo_int : Integrable (fun T : ℝ => |T| ^ q * Real.exp (cKer * as * |T|) *
          ‖Actual.KordFull canonK canonK' ν β C.M wPin Ps T‖) volume := (hK_mom_o q).2.2.1
      have hKo_le := (hK_mom_o q).2.2.2.2.2.2.1
      have hKW_int : Integrable (fun T : ℝ => |T| ^ q * Real.exp (cKer * as * |T|) *
          ‖Actual.KWFull canonK canonK' ν β C.M wPin Ps T‖) volume := (hK_mom_f q).2.1
      have hKW_le := (hK_mom_f q).2.2.2.2.2.2.2.1
      have hrew : (fun T : ℝ => |T| ^ q * Real.exp (cKer * as * |T|) * Kord T) =
          fun T : ℝ => 4 * (|T| ^ q * Real.exp (cKer * as * |T|) *
            ‖Actual.KordFull canonK canonK' ν β C.M wPin Ps T‖) +
            |T| ^ q * Real.exp (cKer * as * |T|) *
            ‖Actual.KWFull canonK canonK' ν β C.M wPin Ps T‖ := by
        funext T; dsimp only [Kord]; ring
      refine ⟨by rw [hrew]; exact (hKo_int.const_mul 4).add hKW_int, ?_⟩
      rw [hrew, integral_add (hKo_int.const_mul 4) hKW_int, integral_const_mul]
      dsimp only [Nord]
      rw [PosPoly.eval_add, PosPoly.eval_oneAddPow, PosPoly.eval_oneAddPow, add_mul, add_div]
      have h1 : 4 * (∫ T : ℝ, |T| ^ q * Real.exp (cKer * as * |T|) *
            ‖Actual.KordFull canonK canonK' ν β C.M wPin Ps T‖) ≤
          4 * C_mom_o q * KN_o * (1 + as) ^ DN_o * Ps / as ^ q := by
        calc _ ≤ 4 * (C_mom_o q * (KN_o * (as + 1) ^ DN_o) * Ps / as ^ q) :=
              mul_le_mul_of_nonneg_left hKo_le (by norm_num)
          _ = 4 * C_mom_o q * KN_o * (1 + as) ^ DN_o * Ps / as ^ q := by rw [add_comm as 1]; ring
      have h2 : (∫ T : ℝ, |T| ^ q * Real.exp (cKer * as * |T|) *
            ‖Actual.KWFull canonK canonK' ν β C.M wPin Ps T‖) ≤
          C_mom_f q * KN_f * (1 + as) ^ DN_f * Ps / as ^ q := by
        calc _ ≤ C_mom_f q * (KN_f * (as + 1) ^ DN_f) * Ps / as ^ q := hKW_le
          _ = C_mom_f q * KN_f * (1 + as) ^ DN_f * Ps / as ^ q := by rw [add_comm as 1]; ring
      exact add_le_add h1 h2
    constructor
    · refine ⟨KprepY, KprepX, Kburn, Kord,
        fun T => ⟨by positivity, by positivity, by positivity, by positivity⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, hKord_mom_all, ?_⟩
      · -- (1) Prepared operator bounds
        intro T gu gv hgu_m hgv_m hpair_int hfin src
        obtain ⟨hgu_mem, hgv_mem, _⟩ := hmem_pair gu gv hgu_m hgv_m hpair_int
        exact splitKernel_prep_opnorm_bounds C Ss hν1 hν2 hP1 hci hxc_pos hxc_le2 h5J hE_eq
          hFa_ell hRart_eq hUobsArt_eq hpinY0_eq hFaY0_eq himagB himagL (fun x => (hfourier x).1)
          hKprep_ifc hWprep_ifc T src gu gv hfin
          (R10.toLpOU_coeFn_of_memLp hgu_mem) (R10.toLpOU_coeFn_of_memLp hgv_mem)
      · -- (2) Burning operator bound
        intro T r hr_m hr_int src
        by_cases hT : T = 0
        · subst hT
          have h0 : Ss.splitKernel 0 (src, 0) = 0 := by simp [FiveModeData.splitKernel]
          rw [h0, haugY_zero, Prod.fst_zero, norm_zero, add_zero]
          exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
        · have hE_pos : ∀ x : ℝ, 0 < Es x := fun x => Real.exp_pos _
          have hE_eq_prof : ∀ x ∈ Ioi (0 : ℝ), Ds.prof.E x = Es x := fun x hx => by
            rw [Ds.hE_eq]; unfold Es profEvalE profW profE
            rw [abs_of_pos (mem_Ioi.mp hx), max_eq_left (mem_Ioi.mp hx).le]
          have hh_asm : AEStronglyMeasurable (fun x : ℝ => (((√(Es x))⁻¹ * r x : ℝ) : ℂ)) (ouMeasure as) := by
            have h1 : AEStronglyMeasurable (fun x : ℝ => (((√(Ds.prof.E x))⁻¹ * r x : ℝ) : ℂ))
                (volume.restrict (Ioi 0)) :=
              Complex.continuous_ofReal.comp_aestronglyMeasurable
                ((Ds.prof.hE.sqrt.inv).aestronglyMeasurable.mul hr_m)
            have h2 : (fun x : ℝ => (((√(Ds.prof.E x))⁻¹ * r x : ℝ) : ℂ)) =ᵐ[volume.restrict (Ioi 0)]
                (fun x : ℝ => (((√(Es x))⁻¹ * r x : ℝ) : ℂ)) :=
              ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by dsimp only; rw [hE_eq_prof x hx]
            exact (h1.congr h2).mono_ac (withDensity_absolutelyContinuous _ _)
          have hh_mem : MemLp (fun x : ℝ => (((√(Es x))⁻¹ * r x : ℝ) : ℂ)) 2 (ouMeasure as) := by
            rw [memLp_two_iff_integrable_sq_norm hh_asm, ouMeasure,
              integrable_withDensity_iff (measurable_ouDensity as) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
            refine IntegrableOn.congr_fun hr_int (fun x _ => ?_) measurableSet_Ioi
            have hgw : ouW as x = gw as x := by unfold ouW gw; congr 1; ring
            rw [ENNReal.toReal_ofReal (ouW_pos as x).le, hgw, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          let h : HSpace as := R10.toLpOU as (fun x => (((√(Es x))⁻¹ * r x : ℝ) : ℂ))
          have hh_norm : ‖h‖ = xNorm as (fun x => (√(Es x))⁻¹ * r x) := by
            have hsq : ‖h‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ((√(Es x))⁻¹ * r x) ^ 2 * gw as x := by
              rw [norm_sq_eq_integral h, integral_ouMeasure as]
              refine setIntegral_congr_ae measurableSet_Ioi ?_
              filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
                (ouMeasure_ac as (R10.toLpOU_coeFn_of_memLp hh_mem))] with x hx hxi
              have hgw : ouW as x = gw as x := by unfold ouW gw; congr 1; ring
              rw [smul_eq_mul, mul_comm, hx hxi, hgw, Complex.norm_real, Real.norm_eq_abs, sq_abs]
            unfold xNorm; rw [← hsq, Real.sqrt_sq (norm_nonneg h)]
          have hSE_h : ((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) h : ℝ → ℂ) =ᵐ[ouMeasure as]
              fun x => (r x : ℂ) := by
            filter_upwards [Mult.op_ae Ds.prof.SE h, R10.toLpOU_coeFn_of_memLp hh_mem,
              (ae_pos_ouMeasure as).mono fun x hx => hE_eq_prof x hx] with x h1 h2 h3
            rw [h1, h2]
            change ((√(Ds.prof.E x) : ℝ) : ℂ) * (((√(Es x))⁻¹ * r x : ℝ) : ℂ) = (r x : ℂ)
            rw [h3, ← Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hE_pos x)).ne', one_mul]
          have hsrc1_mem : MemLp (fun x : ℝ => (-(r x) : ℂ)) 2 (ouMeasure as) := by
            have hmem := Lp.memLp (-((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) h))
            refine hmem.ae_eq ?_
            filter_upwards [Lp.coeFn_neg ((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) h), hSE_h] with x h1 h2
            rw [h1, Pi.neg_apply, h2]
          have hsrc2_mem : MemLp (fun x : ℝ => (ν⁻¹ * r x : ℂ)) 2 (ouMeasure as) := by
            have hmem := Lp.memLp (((ν : ℂ)⁻¹) • ((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) h))
            refine hmem.ae_eq ?_
            filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹) ((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) h), hSE_h] with x h1 h2
            rw [h1, Pi.smul_apply, smul_eq_mul, h2]; push_cast; rfl
          have hburn_eq : R10.burnSource ν Ds.prof h = src := by
            apply Prod.ext
            · apply Lp.ext
              filter_upwards [Lp.coeFn_neg ((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) h),
                hSE_h, R10.toLpOU_coeFn_of_memLp hsrc1_mem] with x h1 h2 h3
              rw [R10.burnSource_fst, h1, Pi.neg_apply, h2, h3]
            · apply Lp.ext
              filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹) ((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) h),
                hSE_h, R10.toLpOU_coeFn_of_memLp hsrc2_mem] with x h1 h2 h3
              rw [R10.burnSource_snd, h1, Pi.smul_apply, smul_eq_mul, h2, h3]; push_cast; rfl
          have hsrc_act : src = Actual.burnOp canonK canonK' ν β h := by
            rw [← hburn_eq]
            change R10.burnSource ν Ds.prof h = R10.burnSource ν (Actual.prof canonK canonK' ν β) h
            exact congrArg (fun op => op h) (Actual.prof_burnSource_eq hE_eq.symm)
          obtain ⟨h1, h2⟩ := splitKernel_burn_opnorm_bounds Ss hν1 hν2 hP1 C.hM_pos hci hE_eq
            hFa_ell hRart_eq hUobsArt_eq hpinY0_eq hFaY0_eq himagB himagL hKburn_ifc hWburn_ifc
            hsrc_act (hfourier src).1 T
          rw [← hh_norm]; dsimp only [Kburn]; linarith only [h1, h2]
      · -- (3) Ordinary `X²` operator bound
        intro T gu gv hgu_m hgv_m hpair_int src
        obtain ⟨_, _, hsrc_norm⟩ := hmem_pair gu gv hgu_m hgv_m hpair_int
        obtain ⟨h1, h2⟩ := splitKernel_ord_opnorm_bounds Ss hν1 hν2 hP1 C.hM_pos hci hE_eq
          hFa_ell hRart_eq hUobsArt_eq hpinY0_eq hFaY0_eq himagB himagL hKord_ifc hKW_ifc
          src (hfourier src).1 T
        calc Ss.augYNorm C.M (Ss.splitKernel T (src, 0)) + ‖(Ss.splitKernel T (src, 0)).1‖
            ≤ Kord T * ‖src‖ := by dsimp only [Kord]; linarith only [h1, h2]
          _ ≤ Kord T * x2Norm as gu gv := mul_le_mul_of_nonneg_left hsrc_norm (by positivity)
      · -- (4) Form-domain regularity
        intro T src
        by_cases hT : T = 0
        · subst hT
          have h0 : Ss.splitKernel 0 (src, 0) = 0 := by simp [FiveModeData.splitKernel]
          rw [h0, Prod.fst_zero]
          exact R10.pairFormDomain.of_ouDomain (Submodule.zero_mem _)
        · exact R10.pairFormDomain.of_ouDomain (ThermoBlowup.Dyn.VIIB.splitKernel_mem_dom Ss hT src)
      · -- (5) `KprepY` `q`-th time moment
        intro q
        obtain ⟨hK_σ_int, hK_σ_le⟩ := integrable_exp_mono_rate ha0 hcKer_le_ca q (fun _ => norm_nonneg _) (hK_mom_a q).1
        have hrew : (fun T : ℝ => |T| ^ q * Real.exp (cKer * as * |T|) * KprepY T) =
            fun T : ℝ => (4 * C_mol) * (|T| ^ q * Real.exp (cKer * as * |T|) *
              ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖) := by
          funext T; dsimp only [KprepY]; ring
        refine ⟨by rw [hrew]; exact hK_σ_int.const_mul (4 * C_mol), ?_⟩
        rw [hrew, integral_const_mul]
        have hCma_pos : 0 < C_mom_a q := hCm_a q
        have hCmm_pos : 0 < C_mom_m q := hCm_m q
        have h1 : 4 * C_mol * (∫ T : ℝ, |T| ^ q * Real.exp (cKer * as * |T|) *
              ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖) ≤
            4 * C_mol * C_mom_a q * (1 + as) ^ D_N_a / (Ps * as ^ q) := by
          calc _ ≤ 4 * C_mol * (∫ T : ℝ, |T| ^ q * Real.exp (c_a * as * |T|) *
                  ‖Actual.KprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖) :=
                mul_le_mul_of_nonneg_left hK_σ_le (by positivity)
            _ ≤ 4 * C_mol * (C_mom_a q * (as + 1) ^ D_N_a / (Ps * as ^ q)) :=
                mul_le_mul_of_nonneg_left (hK_mom_a q).2.1 (by positivity)
            _ = 4 * C_mol * C_mom_a q * (1 + as) ^ D_N_a / (Ps * as ^ q) := by rw [add_comm as 1]; ring
        dsimp only [Nprep]
        rw [PosPoly.eval_add, PosPoly.eval_oneAddPow, PosPoly.eval_oneAddPow]
        exact h1.trans (div_le_div_of_nonneg_right (by
          have : 0 ≤ C_mol * C_mom_m q * KN_m * (1 + as) ^ DN_m := by positivity
          linarith only [this]) (by positivity))
      · -- (6) `KprepX` `q`-th time moment
        intro q
        have hWp_int := (hK_mom_m q).2.2.2.2.2.2.2.2.1
        have hWb_int := (hK_mom_m q).2.2.2.2.2.2.2.2.2.1
        have hW_sum_le := (hK_mom_m q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        obtain ⟨hWp_σ_int, hWp_σ_le⟩ := integrable_exp_mono_rate ha0 hcKer_le_cm q (fun _ => norm_nonneg _) hWp_int
        have hWp_le : (∫ T : ℝ, |T| ^ q * Real.exp (c_m * as * |T|) *
              ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖) ≤
            C_mom_m q * (KN_m * (as + 1) ^ DN_m) / as ^ q := by
          have hsum_int : Integrable (fun T : ℝ => |T| ^ q * Real.exp (c_m * as * |T|) *
              (‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖ +
               ‖Actual.WburnFull canonK canonK' ν β C.M wPin Ps T‖)) volume := by
            have hrew : (fun T : ℝ => |T| ^ q * Real.exp (c_m * as * |T|) *
                (‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖ +
                 ‖Actual.WburnFull canonK canonK' ν β C.M wPin Ps T‖)) =
                fun T : ℝ => |T| ^ q * Real.exp (c_m * as * |T|) *
                  ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖ +
                |T| ^ q * Real.exp (c_m * as * |T|) *
                  ‖Actual.WburnFull canonK canonK' ν β C.M wPin Ps T‖ := by funext T; ring
            rw [hrew]; exact hWp_int.add hWb_int
          refine (integral_mono hWp_int hsum_int fun T => ?_).trans hW_sum_le
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)
        have hrew : (fun T : ℝ => |T| ^ q * Real.exp (cKer * as * |T|) * KprepX T) =
            fun T : ℝ => C_mol * (|T| ^ q * Real.exp (cKer * as * |T|) *
              ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖) := by
          funext T; dsimp only [KprepX]; ring
        refine ⟨by rw [hrew]; exact hWp_σ_int.const_mul C_mol, ?_⟩
        rw [hrew, integral_const_mul]
        have hCma_pos : 0 < C_mom_a q := hCm_a q
        have hCmm_pos : 0 < C_mom_m q := hCm_m q
        have h1 : C_mol * (∫ T : ℝ, |T| ^ q * Real.exp (cKer * as * |T|) *
              ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖) ≤
            C_mol * C_mom_m q * KN_m * (1 + as) ^ DN_m / as ^ q := by
          calc _ ≤ C_mol * (∫ T : ℝ, |T| ^ q * Real.exp (c_m * as * |T|) *
                  ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖) :=
                mul_le_mul_of_nonneg_left hWp_σ_le hCmol_pos.le
            _ ≤ C_mol * (C_mom_m q * (KN_m * (as + 1) ^ DN_m) / as ^ q) :=
                mul_le_mul_of_nonneg_left hWp_le hCmol_pos.le
            _ = C_mol * C_mom_m q * KN_m * (1 + as) ^ DN_m / as ^ q := by rw [add_comm as 1]; ring
        dsimp only [Nprep]
        rw [PosPoly.eval_add, PosPoly.eval_oneAddPow, PosPoly.eval_oneAddPow]
        exact h1.trans (div_le_div_of_nonneg_right (by
          have : 0 ≤ 4 * C_mol * C_mom_a q * (1 + as) ^ D_N_a := by positivity
          linarith only [this]) (by positivity))
      · -- (7) `Kburn` `q`-th time moment
        intro q
        have hKb_int := (hK_mom_a q).2.2.1
        have hKb_le := (hK_mom_a q).2.2.2
        have hWp_int := (hK_mom_m q).2.2.2.2.2.2.2.2.1
        have hWb_int := (hK_mom_m q).2.2.2.2.2.2.2.2.2.1
        have hW_sum_le := (hK_mom_m q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        obtain ⟨hKb_σ_int, hKb_σ_le⟩ := integrable_exp_mono_rate ha0 hcKer_le_ca q (fun _ => norm_nonneg _) hKb_int
        obtain ⟨hWb_σ_int, hWb_σ_le⟩ := integrable_exp_mono_rate ha0 hcKer_le_cm q (fun _ => norm_nonneg _) hWb_int
        have hWb_le : (∫ T : ℝ, |T| ^ q * Real.exp (c_m * as * |T|) *
              ‖Actual.WburnFull canonK canonK' ν β C.M wPin Ps T‖) ≤
            C_mom_m q * (KN_m * (as + 1) ^ DN_m) / as ^ q := by
          have hsum_int : Integrable (fun T : ℝ => |T| ^ q * Real.exp (c_m * as * |T|) *
              (‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖ +
               ‖Actual.WburnFull canonK canonK' ν β C.M wPin Ps T‖)) volume := by
            have hrew : (fun T : ℝ => |T| ^ q * Real.exp (c_m * as * |T|) *
                (‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖ +
                 ‖Actual.WburnFull canonK canonK' ν β C.M wPin Ps T‖)) =
                fun T : ℝ => |T| ^ q * Real.exp (c_m * as * |T|) *
                  ‖Actual.WprepFull canonK canonK' ν β C.M C.H C.Jsp C.Kout wPin Ps T‖ +
                |T| ^ q * Real.exp (c_m * as * |T|) *
                  ‖Actual.WburnFull canonK canonK' ν β C.M wPin Ps T‖ := by funext T; ring
            rw [hrew]; exact hWp_int.add hWb_int
          refine (integral_mono hWb_int hsum_int fun T => ?_).trans hW_sum_le
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)
        have hrew : (fun T : ℝ => |T| ^ q * Real.exp (cKer * as * |T|) * Kburn T) =
            fun T : ℝ => 4 * (|T| ^ q * Real.exp (cKer * as * |T|) *
              ‖Actual.KburnFull canonK canonK' ν β C.M wPin Ps T‖) +
              |T| ^ q * Real.exp (cKer * as * |T|) *
              ‖Actual.WburnFull canonK canonK' ν β C.M wPin Ps T‖ := by
          funext T; dsimp only [Kburn]; ring
        refine ⟨by rw [hrew]; exact (hKb_σ_int.const_mul 4).add hWb_σ_int, ?_⟩
        rw [hrew, integral_add (hKb_σ_int.const_mul 4) hWb_σ_int, integral_const_mul]
        dsimp only [Nburn]
        rw [PosPoly.eval_add, PosPoly.eval_oneAddPow, PosPoly.eval_oneAddPow, add_div]
        have h1 : 4 * (∫ T : ℝ, |T| ^ q * Real.exp (cKer * as * |T|) *
              ‖Actual.KburnFull canonK canonK' ν β C.M wPin Ps T‖) ≤
            4 * C_mom_a q * (1 + as) ^ D_N_a / as ^ q := by
          calc _ ≤ 4 * (∫ T : ℝ, |T| ^ q * Real.exp (c_a * as * |T|) *
                  ‖Actual.KburnFull canonK canonK' ν β C.M wPin Ps T‖) :=
                mul_le_mul_of_nonneg_left hKb_σ_le (by norm_num)
            _ ≤ 4 * (C_mom_a q * (as + 1) ^ D_N_a / as ^ q) :=
                mul_le_mul_of_nonneg_left hKb_le (by norm_num)
            _ = 4 * C_mom_a q * (1 + as) ^ D_N_a / as ^ q := by rw [add_comm as 1]; ring
        have h2 : (∫ T : ℝ, |T| ^ q * Real.exp (cKer * as * |T|) *
              ‖Actual.WburnFull canonK canonK' ν β C.M wPin Ps T‖) ≤
            C_mom_m q * KN_m * (1 + as) ^ DN_m / as ^ q := by
          calc _ ≤ ∫ T : ℝ, |T| ^ q * Real.exp (c_m * as * |T|) *
                  ‖Actual.WburnFull canonK canonK' ν β C.M wPin Ps T‖ := hWb_σ_le
            _ ≤ C_mom_m q * (KN_m * (as + 1) ^ DN_m) / as ^ q := hWb_le
            _ = C_mom_m q * KN_m * (1 + as) ^ DN_m / as ^ q := by rw [add_comm as 1]; ring
        exact add_le_add h1 h2
      · -- (9) Joint `(Gu, Gv)` measurability
        intro s₀ s₁ s Gu Gv _ _ hGu_m hGv_m hpair_int
        have hGu_int : ∀ t ∈ Icc s₀ s₁, IntegrableOn (fun x => Gu t x ^ 2 * gw as x) (Ioi 0) := fun t ht => by
          have hm_t : Measurable (fun x => (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Gu) (t, x)) :=
            hGu_m.comp (measurable_const.prodMk measurable_id)
          have hae : AEStronglyMeasurable (Gu t) (volume.restrict (Ioi 0)) :=
            hm_t.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
              dsimp only
              rw [Set.indicator_of_mem (show (t, x) ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ) from ⟨ht, hx⟩)]; rfl)
          exact (hpair_int t ht).mono' ((hae.pow 2).mul (continuous_gw as).aestronglyMeasurable)
            (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => by
              rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos as x).le)]
              exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (gw_pos as x).le)
        have hGv_int : ∀ t ∈ Icc s₀ s₁, IntegrableOn (fun x => Gv t x ^ 2 * gw as x) (Ioi 0) := fun t ht => by
          have hm_t : Measurable (fun x => (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Gv) (t, x)) :=
            hGv_m.comp (measurable_const.prodMk measurable_id)
          have hae : AEStronglyMeasurable (Gv t) (volume.restrict (Ioi 0)) :=
            hm_t.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
              dsimp only
              rw [Set.indicator_of_mem (show (t, x) ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ) from ⟨ht, hx⟩)]; rfl)
          exact (hpair_int t ht).mono' ((hae.pow 2).mul (continuous_gw as).aestronglyMeasurable)
            (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => by
              rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos as x).le)]
              exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (gw_pos as x).le)
        have hsrc_m : AEStronglyMeasurable (fun t : ℝ =>
            ((R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ))) : H2Space as))
            (volume.restrict (Icc s₀ s₁)) :=
          (aestronglyMeasurable_toLpOU_of_measurable ha0 hGu_m hGu_int).prodMk
            (aestronglyMeasurable_toLpOU_of_measurable ha0 hGv_m hGv_int)
        exact aestronglyMeasurable_augYNorm_splitKernel (D := Ds) Ss hP1 C.hM_pos hci hsrc_m
    · -- Complex ordinary source `L¹(ℝ)` exponential moment (`q = 0`)
      intro g
      have hF_g := (hfourier g).1
      have haugY_asm : AEStronglyMeasurable (fun t : ℝ => Ss.augYNorm C.M (Ss.splitKernel t (g, 0))) volume := by
        have hloc : ∀ n : ℕ, AEStronglyMeasurable
            (fun t : ℝ => Ss.augYNorm C.M (Ss.splitKernel (0 - t) (g, 0)))
            (volume.restrict (Icc (-(n : ℝ) - 1) ((n : ℝ) + 1))) := fun n =>
          (aestronglyMeasurable_augYNorm_splitKernel (D := Ds) Ss hP1 C.hM_pos hci
            (aestronglyMeasurable_const (b := g))).1
        have hcov : AEStronglyMeasurable
            (fun t : ℝ => Ss.augYNorm C.M (Ss.splitKernel (0 - t) (g, 0))) volume := by
          have hunion : (⋃ n : ℕ, Icc (-(n : ℝ) - 1) ((n : ℝ) + 1)) = univ := by
            ext t; simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
            obtain ⟨n, hn⟩ := exists_nat_gt |t|
            exact ⟨n, by linarith [(abs_le.mp hn.le).1], by linarith [(abs_le.mp hn.le).2]⟩
          have hvol : (volume : Measure ℝ) = volume.restrict (⋃ n : ℕ, Icc (-(n : ℝ) - 1) ((n : ℝ) + 1)) := by
            rw [hunion, Measure.restrict_univ]
          rw [hvol]
          exact aestronglyMeasurable_iUnion_iff.mpr hloc
        have hneg_eq : (fun t : ℝ => Ss.augYNorm C.M (Ss.splitKernel t (g, 0))) =
            (fun t : ℝ => Ss.augYNorm C.M (Ss.splitKernel (0 - t) (g, 0))) ∘ Neg.neg := by
          funext t; simp
        rw [hneg_eq]
        exact hcov.comp_measurePreserving (Measure.measurePreserving_neg volume)
      have hX_asm : AEStronglyMeasurable (fun t : ℝ => ‖(Ss.splitKernel t (g, 0)).1‖) volume :=
        (continuous_fst.comp_aestronglyMeasurable hF_g.1.aestronglyMeasurable).norm
      have hwt_asm : AEStronglyMeasurable (fun t : ℝ => |t| ^ 0 * Real.exp (cKer * as * |t|)) volume :=
        ((continuous_abs.pow 0).mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_abs))).aestronglyMeasurable
      obtain ⟨hKord_int, hKord_le⟩ := hKord_mom_all 0
      rw [pow_zero, div_one] at hKord_le
      have hpt : ∀ t : ℝ,
          Ss.augYNorm C.M (Ss.splitKernel t (g, 0)) ≤ Kord t * ‖g‖ ∧
          ‖(Ss.splitKernel t (g, 0)).1‖ ≤ Kord t * ‖g‖ := fun t => by
        obtain ⟨h1, h2⟩ := splitKernel_ord_opnorm_bounds Ss hν1 hν2 hP1 C.hM_pos hci hE_eq
          hFa_ell hRart_eq hUobsArt_eq hpinY0_eq hFaY0_eq himagB himagL hKord_ifc hKW_ifc g hF_g t
        refine ⟨h1.trans ?_, h2.trans ?_⟩
        · dsimp only [Kord]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg g)
        · dsimp only [Kord]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (norm_nonneg g)
      have hintY : Integrable (fun t : ℝ => |t| ^ 0 * Real.exp (cKer * as * |t|) *
          Ss.augYNorm C.M (Ss.splitKernel t (g, 0))) volume :=
        (hKord_int.const_mul ‖g‖).mono' (hwt_asm.mul haugY_asm) (Eventually.of_forall fun t => by
          have hy_nn : 0 ≤ Ss.augYNorm C.M (Ss.splitKernel t (g, 0)) := R10.y0C2Norm_nonneg _ _ _ _ _
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hy_nn)]
          have h1 := mul_le_mul_of_nonneg_left (hpt t).1 (show 0 ≤ |t| ^ 0 * Real.exp (cKer * as * |t|) by positivity)
          exact h1.trans_eq (by ring))
      have hintX : Integrable (fun t : ℝ => |t| ^ 0 * Real.exp (cKer * as * |t|) *
          ‖(Ss.splitKernel t (g, 0)).1‖) volume :=
        (hKord_int.const_mul ‖g‖).mono' (hwt_asm.mul hX_asm) (Eventually.of_forall fun t => by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
          have h1 := mul_le_mul_of_nonneg_left (hpt t).2 (show 0 ≤ |t| ^ 0 * Real.exp (cKer * as * |t|) by positivity)
          exact h1.trans_eq (by ring))
      refine ⟨hintY, hintX, ?_, ?_⟩
      · have hle : (∫ t : ℝ, |t| ^ 0 * Real.exp (cKer * as * |t|) * Ss.augYNorm C.M (Ss.splitKernel t (g, 0))) ≤
            ∫ t : ℝ, ‖g‖ * (|t| ^ 0 * Real.exp (cKer * as * |t|) * Kord t) :=
          integral_mono hintY (hKord_int.const_mul ‖g‖) fun t => by
            have h1 := mul_le_mul_of_nonneg_left (hpt t).1 (show 0 ≤ |t| ^ 0 * Real.exp (cKer * as * |t|) by positivity)
            exact h1.trans_eq (by ring)
        rw [integral_const_mul] at hle
        exact hle.trans ((mul_le_mul_of_nonneg_left hKord_le (norm_nonneg g)).trans_eq (by ring))
      · have hle : (∫ t : ℝ, |t| ^ 0 * Real.exp (cKer * as * |t|) * ‖(Ss.splitKernel t (g, 0)).1‖) ≤
            ∫ t : ℝ, ‖g‖ * (|t| ^ 0 * Real.exp (cKer * as * |t|) * Kord t) :=
          integral_mono hintX (hKord_int.const_mul ‖g‖) fun t => by
            have h1 := mul_le_mul_of_nonneg_left (hpt t).2 (show 0 ≤ |t| ^ 0 * Real.exp (cKer * as * |t|) by positivity)
            exact h1.trans_eq (by ring)
        rw [integral_const_mul] at hle
        exact hle.trans ((mul_le_mul_of_nonneg_left hKord_le (norm_nonneg g)).trans_eq (by ring))
  exact ⟨⟨cKer, βKer, Nprep, Nburn, Nord, hcKer_pos, hβKer_ge, fun β hβ hβK => (hperBeta β hβ hβK).1⟩,
    ⟨cKer, βKer, Nord 0, hcKer_pos, hβKer_ge, fun β hβ hβK => (hperBeta β hβ hβK).2⟩⟩

/-- **Uniform-window `allpairv4_kernel_final` for `Φ.PF`** (`ν⁻¹ < 1 + kernelEpsStar`). -/
theorem allpairv4_kernel_VI5_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hν : ν⁻¹ < 1 + kernelEpsStar) (C : CutsData) :
    allpairv4_kernel_final Φ.PF C :=
  flip_allpairv4_kernel_final Φ.base Φ.σ Φ.hσ (base_allpairv4_kernel_VI5_ext Φ hν C).1

/-! ### Section 4: K4 Parts (2) & (4): `ct17_moments_final` and `ct17_negligible_final` -/

set_option maxHeartbeats 1200000 in
/-- Abstract sign-flip assembly of `ct17_moments_final (PF.flip σ hσ) C` over an opaque
`PF : ProfileFamily ν wPin βmin` (preventing `whnf` from unfolding `Φ.PF` or `Φ.base`). -/
private lemma ct17_moments_flip_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (σ : ℝ → ModeIdx → ℝ) (hσ : ∀ β, IsSign (σ β))
    (C : CutsData)
    (hArtExp :
      ∃ (σ_art : ℝ) (Npt : PosPoly) (β_art : ℝ), 0 < σ_art ∧ βmin ≤ β_art ∧
        ∃ NqArt : ℕ → PosPoly,
          ∀ β (hβ : βmin ≤ β), β_art ≤ β →
            let a := refA ν β
            let P := refP ν β
            let D := PF.coupled β hβ
            let S := PF.five β hβ
            (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
              Measurable gu → Measurable gv →
              IsPrepFinite P C.Jsp C.Kout gu gv →
              (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
              (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
              let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
              let K : ℝ → AugSpace a := fun t => S.splitKernel t (g, 0)
              Integrable K ∧
              (∀ t ≠ 0, ContinuousAt K t) ∧
              (∀ ω' : ℝ, (∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * Complex.I)) • K t) =
                S.resB ((ω' : ℂ) * Complex.I) (g, 0)) ∧
              (∀ q : ℕ,
                let fY := fun t : ℝ => |t| ^ q * Real.exp (σ_art * a * |t|) * S.augYNorm C.M (K t)
                let fX := fun t : ℝ => |t| ^ q * Real.exp (σ_art * a * |t|) * ‖(K t).1‖
                Integrable fY ∧ Integrable fX ∧
                (∫ t : ℝ, fY t) ≤ (NqArt q).eval a / (P * a ^ q) * ng ∧
                (∫ t : ℝ, fX t) ≤ (NqArt q).eval a / (√P * a ^ q) * ng) ∧
              (∀ τ > 0, S.augYNorm C.M (K (-τ)) ≤ Npt.eval a * Real.exp (-(σ_art * a * τ)) / (P * τ) * ng)) ∧
            (∀ (h : HSpace a),
              let src := R10.burnSource ν D.prof h
              let K : ℝ → AugSpace a := fun t => S.splitKernel t (src, 0)
              Integrable K ∧
              (∀ t ≠ 0, ContinuousAt K t) ∧
              (∀ ω' : ℝ, (∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * Complex.I)) • K t) =
                S.resB ((ω' : ℂ) * Complex.I) (src, 0)) ∧
              (∀ q : ℕ,
                let fY := fun t : ℝ => |t| ^ q * Real.exp (σ_art * a * |t|) * S.augYNorm C.M (K t)
                let fX := fun t : ℝ => |t| ^ q * Real.exp (σ_art * a * |t|) * ‖(K t).1‖
                Integrable fY ∧ Integrable fX ∧
                (∫ t : ℝ, fY t) ≤ (NqArt q).eval a / a ^ q * ‖h‖ ∧
                (∫ t : ℝ, fX t) ≤ (NqArt q).eval a / a ^ q * ‖h‖) ∧
              (∀ τ > 0, S.augYNorm C.M (K (-τ)) ≤ Npt.eval a * Real.exp (-(σ_art * a * τ)) / τ * ‖h‖)))
    (hAllExt :
      allpairv4_kernel_final PF C ∧
      ∃ (σ_ord : ℝ) (β_ord : ℝ) (No : PosPoly), 0 < σ_ord ∧ βmin ≤ β_ord ∧
        ∀ β (hβ : βmin ≤ β), β_ord ≤ β →
          let a := refA ν β
          let P := refP ν β
          let S := PF.five β hβ
          ∀ g : H2Space a,
            Integrable (fun t : ℝ => |t| ^ 0 * Real.exp (σ_ord * a * |t|) * S.augYNorm C.M (S.splitKernel t (g, 0))) ∧
            Integrable (fun t : ℝ => |t| ^ 0 * Real.exp (σ_ord * a * |t|) * ‖(S.splitKernel t (g, 0)).1‖) ∧
            (∫ t : ℝ, |t| ^ 0 * Real.exp (σ_ord * a * |t|) * S.augYNorm C.M (S.splitKernel t (g, 0))) ≤
              No.eval a * P * ‖g‖ ∧
            (∫ t : ℝ, |t| ^ 0 * Real.exp (σ_ord * a * |t|) * ‖(S.splitKernel t (g, 0)).1‖) ≤
              No.eval a * P * ‖g‖)
    (hImp : central_impulse_moments (PF.flip σ hσ) C)
    (hEig : ThermoBlowup.Dyn.VIIA.Need.frozenallv4_eig_loc (PF.flip σ hσ)) :
    ct17_moments_final (PF.flip σ hσ) C := by
  obtain ⟨σ_art, _, β_art, hσ_art, hβ_art_ge, NqArt, hart⟩ := hArtExp
  obtain ⟨hall_base, σ_ordK, β_ordK, No, hσ_ordK, hβ_ordK_ge, hordK⟩ := hAllExt
  obtain ⟨_, βKer_dom, _, _, _, _, _, hdom_all⟩ :=
    flip_allpairv4_kernel_final PF σ hσ hall_base
  obtain ⟨σ_imp, β_imp, Nimp, hσ_imp, hβ_imp_ge, _, himp⟩ := hImp
  obtain ⟨_, β_eig, _, hβ_eig_ge, heig⟩ := hEig
  let σ_ord : ℝ := min (min σ_art σ_ordK) σ_imp
  have hσ_ord : 0 < σ_ord := lt_min (lt_min hσ_art hσ_ordK) hσ_imp
  have hσ_le_art : σ_ord ≤ σ_art := (min_le_left _ _).trans (min_le_left _ _)
  have hσ_le_ordK : σ_ord ≤ σ_ordK := (min_le_left _ _).trans (min_le_right _ _)
  have hσ_le_imp : σ_ord ≤ σ_imp := min_le_right _ _
  let NimpLift : PosPoly := (PosPoly.linear 2 2 two_pos (by norm_num)).mul (Nimp 0)
  let Nord : PosPoly := ((NqArt 0).add No).add NimpLift
  let βord : ℝ := max (max β_art β_ordK) (max (max β_imp β_eig) βKer_dom)
  refine ⟨σ_ord, Nord, βord, hσ_ord,
    le_trans hβ_art_ge (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun β hβ hβo => ?_⟩
  have hβ_art' : β_art ≤ β := le_trans (le_max_left _ _) ((le_max_left _ _).trans hβo)
  have hβ_ordK' : β_ordK ≤ β := le_trans (le_max_right _ _) ((le_max_left _ _).trans hβo)
  have hβ_imp' : β_imp ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ((le_max_right _ _).trans hβo))
  have hβ_eig' : β_eig ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ((le_max_right _ _).trans hβo))
  have hβ_dom' : βKer_dom ≤ β := le_trans (le_max_right _ _) ((le_max_right _ _).trans hβo)
  let a := refA ν β
  let P := refP ν β
  let D := (PF.flip σ hσ).coupled β hβ
  let S := (PF.flip σ hσ).five β hβ
  have ha0 : 0 < a := D.ha
  have hP0 : 0 < P := S.hP_pos
  have hNord_eval : Nord.eval a = (NqArt 0).eval a + No.eval a + (2 + 2 * a) * (Nimp 0).eval a := by
    dsimp only [Nord, NimpLift]
    rw [PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_linear]
  have hNqArt_le : (NqArt 0).eval a ≤ Nord.eval a := by
    rw [hNord_eval]
    have h1 := No.eval_nonneg ha0.le
    have h2 := (Nimp 0).eval_nonneg ha0.le
    nlinarith only [h1, h2, ha0]
  have hNo_le : No.eval a ≤ Nord.eval a := by
    rw [hNord_eval]
    have h1 := (NqArt 0).eval_nonneg ha0.le
    have h2 := (Nimp 0).eval_nonneg ha0.le
    nlinarith only [h1, h2, ha0]
  have h2Nimp_le : 2 * (Nimp 0).eval a ≤ Nord.eval a := by
    rw [hNord_eval]
    have h1 := (NqArt 0).eval_nonneg ha0.le
    have h2 := No.eval_nonneg ha0.le
    have h3 := (Nimp 0).eval_nonneg ha0.le
    nlinarith only [h1, h2, h3, ha0]
  have h2aNimp_le : 2 * a * (Nimp 0).eval a ≤ Nord.eval a := by
    rw [hNord_eval]
    have h1 := (NqArt 0).eval_nonneg ha0.le
    have h2 := No.eval_nonneg ha0.le
    have h3 := (Nimp 0).eval_nonneg ha0.le
    nlinarith only [h1, h2, h3, ha0]
  have hsplit_eq : ∀ (τ : ℝ) (x : AugSpace a),
      ((PF.flip σ hσ).five β hβ).splitKernel τ x = (PF.five β hβ).splitKernel τ x := fun τ x =>
    (PF.five β hβ).flip_splitKernel (hσ β) τ x
  have haugY_eq : ∀ (out : AugSpace a),
      ((PF.flip σ hσ).five β hβ).augYNorm C.M out = (PF.five β hβ).augYNorm C.M out := fun _ => rfl
  have hprof_eq : ((PF.flip σ hσ).coupled β hβ).prof = (PF.coupled β hβ).prof := rfl
  obtain ⟨hprep_art, hburn_art⟩ := hart β hβ hβ_art'
  have hord_base := hordK β hβ hβ_ordK'
  obtain ⟨_, _, _, _, _, _, _, _, hdom_T, _, _, _, _, _⟩ := hdom_all β hβ hβ_dom'
  obtain ⟨hlam_w, hlam_a, _, _, _, _, _, _⟩ := heig β hβ hβ_eig'
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Prepared branch
    intro g gu gv hgu hgv hfin hae1 hae2
    let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
    obtain ⟨_, _, _, hmom, _⟩ := hprep_art g gu gv hgu hgv hfin hae1 hae2
    obtain ⟨hiY, hiX, hbY, hbX⟩ := hmom 0
    rw [pow_zero, mul_one] at hbY hbX
    have hng_nn : 0 ≤ ng := by
      have h0 : 0 ≤ ∫ t : ℝ, |t| ^ 0 * Real.exp (σ_art * a * |t|) *
          (PF.five β hβ).augYNorm C.M ((PF.five β hβ).splitKernel t (g, 0)) :=
        integral_nonneg fun t => mul_nonneg (by positivity) (R10.y0C2Norm_nonneg _ _ _ _ _)
      have hpos : 0 < (NqArt 0).eval a / P := div_pos ((NqArt 0).eval_pos ha0.le) hP0
      exact nonneg_of_mul_nonneg_right (h0.trans hbY) hpos
    obtain ⟨hY_on, hY_le⟩ := integrableOn_Ioi_of_integrable_abs ha0 hσ_le_art
      (fun t => R10.y0C2Norm_nonneg _ _ _ _ _) hiY
    obtain ⟨hX_on, hX_le⟩ := integrableOn_Ioi_of_integrable_abs ha0 hσ_le_art
      (fun t => norm_nonneg _) hiX
    simp only [haugY_eq, hsplit_eq]
    exact ⟨hY_on, hX_on,
      hY_le.trans (hbY.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hNqArt_le hP0.le) hng_nn)),
      hX_le.trans (hbX.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hNqArt_le (Real.sqrt_nonneg _)) hng_nn))⟩
  · -- (2) Burning branch
    intro h
    obtain ⟨_, _, _, hmom, _⟩ := hburn_art h
    obtain ⟨hiY, hiX, hbY, hbX⟩ := hmom 0
    rw [pow_zero, div_one] at hbY hbX
    obtain ⟨hY_on, hY_le⟩ := integrableOn_Ioi_of_integrable_abs ha0 hσ_le_art
      (fun t => R10.y0C2Norm_nonneg _ _ _ _ _) hiY
    obtain ⟨hX_on, hX_le⟩ := integrableOn_Ioi_of_integrable_abs ha0 hσ_le_art
      (fun t => norm_nonneg _) hiX
    simp only [haugY_eq, hsplit_eq, hprof_eq]
    exact ⟨hY_on, hX_on,
      hY_le.trans (hbY.trans (mul_le_mul_of_nonneg_right hNqArt_le (norm_nonneg h))),
      hX_le.trans (hbX.trans (mul_le_mul_of_nonneg_right hNqArt_le (norm_nonneg h)))⟩
  · -- (3) Ordinary complex `g : H2Space a` branch
    intro g
    obtain ⟨hiY, hiX, hbY, hbX⟩ := hord_base g
    obtain ⟨hY_on, hY_le⟩ := integrableOn_Ioi_of_integrable_abs ha0 hσ_le_ordK
      (fun t => R10.y0C2Norm_nonneg _ _ _ _ _) hiY
    obtain ⟨hX_on, hX_le⟩ := integrableOn_Ioi_of_integrable_abs ha0 hσ_le_ordK
      (fun t => norm_nonneg _) hiX
    simp only [haugY_eq, hsplit_eq]
    exact ⟨hY_on, hX_on,
      hY_le.trans (hbY.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNo_le hP0.le) (norm_nonneg g))),
      hX_le.trans (hbX.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNo_le hP0.le) (norm_nonneg g)))⟩
  · -- (4) Central impulse `(S.eig i + a) • S.phi i` branch
    intro i hi
    let c : ℝ := S.eig i + a
    have hc_abs : |c| ≤ 2 * a := by
      have hi_cases : i = .weak ∨ i = .amp := by simpa [centralModes] using hi
      have hlam_bd : |S.eig i| ≤ a := by
        rcases hi_cases with rfl | rfl
        · rw [abs_of_neg S.heig_weak_neg]; linarith only [hlam_w, ha0]
        · linarith only [hlam_a, ha0]
      calc |S.eig i + a| ≤ |S.eig i| + |a| := abs_add_le _ _
        _ ≤ a + a := add_le_add hlam_bd (by rw [abs_of_pos ha0])
        _ = 2 * a := by ring
    obtain ⟨hiY, hiX, hbY, hbX⟩ := himp β hβ hβ_imp' i hi 0
    rw [pow_zero, mul_one] at hbY
    rw [pow_zero, div_one] at hbX
    obtain ⟨hY_on, hY_le⟩ := integrableOn_Ioi_of_integrable_abs ha0 hσ_le_imp
      (fun t => R10.y0C2Norm_nonneg _ _ _ _ _) hiY
    obtain ⟨hX_on, hX_le⟩ := integrableOn_Ioi_of_integrable_abs ha0 hσ_le_imp
      (fun t => norm_nonneg _) hiX
    have hsmul_ker : ∀ τ : ℝ, S.splitKernel τ ((((c : ℝ) : ℂ) • (S.phi i : H2Space a)), 0) =
        ((c : ℝ) : ℂ) • S.splitKernel τ ((S.phi i : H2Space a), 0) := fun τ => by
      have hpair : ((((c : ℝ) : ℂ) • (S.phi i : H2Space a)), (0 : ℂ)) =
          ((c : ℝ) : ℂ) • (((S.phi i : H2Space a), (0 : ℂ)) : AugSpace a) := by
        ext <;> simp
      rw [hpair, flip_splitKernel_smul]
    have hY_fn : (fun τ : ℝ => Real.exp (σ_ord * a * τ) *
        S.augYNorm C.M (S.splitKernel τ ((((c : ℝ) : ℂ) • (S.phi i : H2Space a)), 0))) =
        fun τ : ℝ => |c| * (Real.exp (σ_ord * a * τ) *
          S.augYNorm C.M (S.splitKernel τ ((S.phi i : H2Space a), 0))) := by
      funext τ
      rw [hsmul_ker τ, augYNorm_smul_eq S C.M ((c : ℝ) : ℂ) (hdom_T τ (S.phi i : H2Space a)),
        Complex.norm_real, Real.norm_eq_abs]
      ring
    have hX_fn : (fun τ : ℝ => Real.exp (σ_ord * a * τ) *
        ‖(S.splitKernel τ ((((c : ℝ) : ℂ) • (S.phi i : H2Space a)), 0)).1‖) =
        fun τ : ℝ => |c| * (Real.exp (σ_ord * a * τ) *
          ‖(S.splitKernel τ ((S.phi i : H2Space a), 0)).1‖) := by
      funext τ
      rw [hsmul_ker τ, Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      ring
    rw [hY_fn, hX_fn]
    refine ⟨hY_on.const_mul |c|, hX_on.const_mul |c|, ?_, ?_⟩
    · rw [integral_const_mul]
      calc |c| * (∫ τ in Ioi (0 : ℝ), Real.exp (σ_ord * a * τ) *
              S.augYNorm C.M (S.splitKernel τ ((S.phi i : H2Space a), 0)))
          ≤ |c| * ((Nimp 0).eval a / P) := mul_le_mul_of_nonneg_left (hY_le.trans hbY) (abs_nonneg c)
        _ ≤ (2 * a) * ((Nimp 0).eval a / P) :=
            mul_le_mul_of_nonneg_right hc_abs (div_nonneg ((Nimp 0).eval_nonneg ha0.le) hP0.le)
        _ = (2 * (Nimp 0).eval a) * a / P := by ring
        _ ≤ Nord.eval a * a / P :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2Nimp_le ha0.le) hP0.le
    · rw [integral_const_mul]
      calc |c| * (∫ τ in Ioi (0 : ℝ), Real.exp (σ_ord * a * τ) *
              ‖(S.splitKernel τ ((S.phi i : H2Space a), 0)).1‖)
          ≤ |c| * (Nimp 0).eval a := mul_le_mul_of_nonneg_left (hX_le.trans hbX) (abs_nonneg c)
        _ ≤ (2 * a) * (Nimp 0).eval a := mul_le_mul_of_nonneg_right hc_abs ((Nimp 0).eval_nonneg ha0.le)
        _ = 2 * a * (Nimp 0).eval a := by ring
        _ ≤ Nord.eval a := h2aNimp_le

/-- **Uniform-window `ct17_moments_final` for `Φ.PF`** (`ν⁻¹ < 1 + kernelEpsStar`):
assembles all 4 source classes (prepared, burning, ordinary complex `X²`, and central impulse
`(λ_i + a) φ_i`) on `Ioi 0` with a single exponential rate `σ_ord > 0` and uniform `PosPoly` `Nord`. -/
theorem ct17_moments_final_proved {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hν : ν⁻¹ < 1 + kernelEpsStar) (C : CutsData) :
    ct17_moments_final Φ.PF C := by
  rw [Φ.PF_eq]
  exact ct17_moments_flip_of Φ.base Φ.σ Φ.hσ C
    (base_artificialv4_fullkernel_VIIA_explicit Φ hν C)
    (base_allpairv4_kernel_VI5_ext Φ hν C)
    (Φ.PF_eq ▸ central_impulse_moments_final Φ C)
    (Φ.PF_eq ▸ frozenallv4_eig_loc_final Φ)

/-- **Uniform-window `ct17_negligible_final` for `Φ.PF`** (`ν⁻¹ < 1 + kernelEpsStar`):
direct one-line consequence of `ct17_moments_final_proved` via `ct17_negligible_of_moments`. -/
theorem ct17_negligible_final_proved {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hν : ν⁻¹ < 1 + kernelEpsStar) (C : CutsData) :
    ct17_negligible_final Φ.PF C :=
  ct17_negligible_of_moments (ct17_moments_final_proved Φ hν C)

/-! ### Section 5: Headline Uniform Kernel Window (`KernelWindow wPin kernelEpsStar` & `kernelWindow_proved`) -/

/-- **Uniform kernel window at `kernelEpsStar`**:
all 10 kernel facts of `FinStmt1.KernelWindow` hold simultaneously for every `ν` with
`ν⁻¹ < 1 + kernelEpsStar`, every `Φ : FinalData ν wPin`, and every `C : CutsData`. -/
theorem kernelWindow_at_kernelEpsStar {wPin : ℝ → ℝ} (_hwPin : IsPinWeight wPin) :
    KernelWindow wPin kernelEpsStar :=
  ⟨kernelEpsStar_pos, fun {_ν} Φ hν C =>
    ⟨allpairv4_burning_kernel_final Φ hν C,
     allpairv4_kernel_VI5_final Φ hν C,
     artificialv4_fullkernel_VIIA_final Φ hν C,
     prelowv4_circle_final_proved Φ C,
     artificialv4_opnorm_kernel_final Φ hν C,
     artificialv4_fullkernel_VIIB_final Φ hν C,
     frozenallv4_kernel_final Φ hν,
     ct17_moments_final_proved Φ hν C,
     ct17_negligible_final_proved Φ hν C,
     central_impulse_moments_final Φ C⟩⟩

/-- **Headline Track K Theorem (`TRACK_K_kernels.md` K2, SEAMS S9)**:
for any pinning weight `wPin` with `IsPinWeight wPin`, there exists a single positive diffusivity
window `ε > 0` (independent of all cuts `C : CutsData`, `ν`, and `Φ`) on which all 10 kernel
statements in `KernelWindow wPin ε` hold for `Φ.PF`. -/
theorem kernelWindow_proved {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) :
    ∃ ε : ℝ, KernelWindow wPin ε :=
  ⟨kernelEpsStar, kernelWindow_at_kernelEpsStar hwPin⟩

end ThermoBlowup.Dyn.Final.K
