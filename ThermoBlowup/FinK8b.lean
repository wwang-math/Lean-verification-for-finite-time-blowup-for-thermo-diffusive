/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track K (Part 8b): K3 Direct Consumers (`fimiv7:residues`, `fimiv7:lambda2`,
`reactbridgev5:convolution`, `uc8:rawobs`, `uc8:Sj`)

Proves:
1. `fimiv7_residues_final_of` and `fimiv7_residues_final` (from `KernelWindow wPin ε`)
2. `fimiv7_lambda2_final_of` and `fimiv7_lambda2_final` (valid on all of `canonEpsStar`)
3. `reactbridgev5_convolution_gen_final` and `reactbridgev5_convolution_final` (from `KernelWindow`)
4. `uc8_rawobs_final` and `uc8_Sj_final` (from `KernelWindow`).
-/
import ThermoBlowup.FinK8a
import ThermoBlowup.DynVIIA4
import ThermoBlowup.DynVIIB1
import ThermoBlowup.DynV4

open Real Complex Set Filter Topology MeasureTheory
open scoped ContDiff
open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA ThermoBlowup.Dyn.Final

namespace ThermoBlowup.Dyn.Final.K

theorem fimiv7_residues_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (hcol : filteredprepv6_columns_statement' PF C)
    (heig : ThermoBlowup.Dyn.VIIA.Need.frozenallv4_eig_loc PF)
    (hArt : artificialv4_fullkernel_final PF C) :
    fimiv7_residues_final_statement PF C := by
  obtain ⟨βspec, hβspec_ge, hspec⟩ := fimiv7_spectral_proved PF
  obtain ⟨βFa, _hβFa1, hFa_ell⟩ := refColAt_ouRep_and_ell_eq_one PF.hwPin
  obtain ⟨Ncol, βcol, hβcol_ge, hcols⟩ := hcol
  obtain ⟨Ω₁, βe, hΩ₁, hβe_ge, hloc⟩ := heig
  obtain ⟨σ, Npt, βid, hσ_pos, hβid_ge, hpt_neg⟩ :=
    (fimiv7_identification_and_pointwise_final_of PF C hArt).2
  obtain ⟨βF, _hβF1, hF⟩ := refA_facts_eventually
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  let d : ℝ := Real.exp (-2.2) * (Real.exp (-1.1) - Real.exp (-1.8))
  have hd_pos : 0 < d := (residues_det (x₁ := Real.exp (-1.1)) (x₂ := Real.exp (-1.8)) le_rfl
    (Real.exp_le_exp.mpr (by norm_num)) le_rfl).1
  let y₀ : ℝ := Real.exp (-(2 * Ω₁))
  have hy₀_pos : 0 < y₀ := Real.exp_pos _
  let C_v : ℝ := 2 / d
  let C_f : ℝ := 1 / y₀
  have hCv_pos : 0 < C_v := by positivity
  have hCf_pos : 0 < C_f := by positivity
  let β_exp : ℝ := max 2 (max (24 * (C_v * C_f + C_v + 1) / Ω₁ ^ 3 + 1) (1 / Ω₁ + 1))
  let βstar : ℝ := max (max (max βspec βFa) (max βcol βe)) (max (max βid βF) β_exp)
  have hβstar_ge : βmin ≤ βstar :=
    le_trans hβspec_ge (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  let L_frame : PosPoly := PosPoly.linear (2 * C_f + 4) (4 * C_v) (by positivity) (by positivity)
  let P_frame : PosPoly := L_frame.mul Npt
  let C_fast_poly : PosPoly := PosPoly.const (C_f + 2 * C_f * (2 * C_f + 4) + 1) (by positivity)
  let P_fast : PosPoly := C_fast_poly.mul P_frame
  let L_obs : PosPoly := PosPoly.linear 2 5 (by norm_num) (by norm_num)
  let P_obs : PosPoly := ((L_obs.mul Ncol).add (PosPoly.const 2 (by norm_num))).mul P_frame
  let N : PosPoly := P_obs.maxPoly P_fast
  refine ⟨N, βstar, hβstar_ge, fun β hβ hβs => ?_⟩
  dsimp only
  intro g gu gv h hgu hgv hfin h1g h2g
  have hβ_spec : βspec ≤ β :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβs
  have hβ_Fa : βFa ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβs
  have hβ_col : βcol ≤ β :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβs
  have hβ_e : βe ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβs
  have hβ_id : βid ≤ β :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβs
  have hβ_F : βF ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβs
  have hβ_exp : β_exp ≤ β :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβs)
  let a := refA ν β
  let P := refP ν β
  let D := PF.coupled β hβ
  let S := PF.five β hβ
  have ha_pos : 0 < a := D.ha
  have hP_pos : 0 < P := S.hP_pos
  have hFs := hF β hβ_F ν hν
  have ha_ge : 50000 ≤ a := hFs.1
  have hP_ge_β : β ≤ P := hFs.2.2.2.2.1
  have hP_ge_a : a ≤ P := by
    have h1 := hFs.2.2.2.2.2.2.1
    have h3 := lt_exp_half_of_ge (by linarith only [ha_ge] : 10 ≤ a)
    linarith only [h1, h3]
  have hP_ge_1 : 1 ≤ P := by linarith only [ha_ge, hP_ge_a]
  obtain ⟨_, _, _, hspec_unst⟩ := hspec β hβ hβ_spec
  obtain ⟨_, _hlama, _hlam1_lo, hlam1_hi, hlam2_lo, hlam2_hi, hlamf_lo, hlamf_hi⟩ := hloc β hβ hβ_e
  obtain ⟨hpt_prep, hpt_burn⟩ := hpt_neg β hβ hβ_id
  have hFa_y0 : R10.y0Norm D.ha D.prof P C.M (refColAt ν β a) ≤ Ncol.eval a * P :=
    refColAt_y0Norm_le_of S C (hcols β hβ hβ_col).2.2.2 (hFa_ell S hβ_Fa).1
  have hx₁_lo : Real.exp (-1.1) ≤ Real.exp (-(S.eig .frame1 / a)) := Real.exp_le_exp.mpr (by
    have h1 : S.eig .frame1 / a ≤ 1.1 := (div_le_iff₀ ha_pos).mpr (by linarith only [hlam1_hi])
    linarith only [h1])
  have hx₁_le1 : Real.exp (-(S.eig .frame1 / a)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (div_nonneg (S.heig_pos .frame1 (by simp [unstableModes])).le ha_pos.le))
  have hx₂_lo : Real.exp (-2.2) ≤ Real.exp (-(S.eig .frame2 / a)) := Real.exp_le_exp.mpr (by
    have h1 : S.eig .frame2 / a ≤ 2.2 := (div_le_iff₀ ha_pos).mpr (by linarith only [hlam2_hi])
    linarith only [h1])
  have hx₂_hi : Real.exp (-(S.eig .frame2 / a)) ≤ Real.exp (-1.8) := Real.exp_le_exp.mpr (by
    have h1 : 1.8 ≤ S.eig .frame2 / a := (le_div_iff₀ ha_pos).mpr (by linarith only [hlam2_lo])
    linarith only [h1])
  have hx₂_le1 : Real.exp (-(S.eig .frame2 / a)) ≤ 1 := hx₂_hi.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hxf_small : Real.exp (-(S.eig .fast / a)) * P ^ 2 ≤ 1 / (4 * (C_v * C_f + C_v + 1)) := by
    have hPa : P ≤ P ^ 2 / a := (le_div_iff₀ ha_pos).mpr (by nlinarith only [hP_ge_a, hP_pos])
    have harg : Ω₁ * P ≤ S.eig .fast / a := by
      calc Ω₁ * P ≤ Ω₁ * (P ^ 2 / a) := mul_le_mul_of_nonneg_left hPa hΩ₁.le
        _ = Ω₁ * P ^ 2 / a := by ring
        _ ≤ S.eig .fast / a := div_le_div_of_nonneg_right hlamf_lo ha_pos.le
    have hxf_le : Real.exp (-(S.eig .fast / a)) ≤ Real.exp (-(Ω₁ * P)) :=
      Real.exp_le_exp.mpr (by linarith only [harg])
    have hexp_lb : (Ω₁ * P) ^ 3 / 6 ≤ Real.exp (Ω₁ * P) := by
      have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hΩ₁.le hP_pos.le) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      have h1 : 0 ≤ Ω₁ * P := mul_nonneg hΩ₁.le hP_pos.le
      nlinarith only [hsum, h1, sq_nonneg (Ω₁ * P)]
    have hΩP_pos : 0 < Ω₁ * P := mul_pos hΩ₁ hP_pos
    have h1 : Real.exp (-(Ω₁ * P)) ≤ 6 / (Ω₁ * P) ^ 3 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr (by linarith only [hexp_lb])
    have hP_big : 24 * (C_v * C_f + C_v + 1) ≤ Ω₁ ^ 3 * P := by
      have h1' : 24 * (C_v * C_f + C_v + 1) / Ω₁ ^ 3 + 1 ≤ β_exp :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have h2' : 24 * (C_v * C_f + C_v + 1) / Ω₁ ^ 3 ≤ P := by linarith only [h1', hβ_exp, hP_ge_β]
      have h3' := (div_le_iff₀ (pow_pos hΩ₁ 3)).mp h2'
      linarith only [h3']
    calc Real.exp (-(S.eig .fast / a)) * P ^ 2 ≤ (6 / (Ω₁ * P) ^ 3) * P ^ 2 :=
          mul_le_mul_of_nonneg_right (hxf_le.trans h1) (sq_nonneg _)
      _ = 6 / (Ω₁ ^ 3 * P) := by field_simp [hΩ₁.ne', hP_pos.ne']
      _ ≤ 1 / (4 * (C_v * C_f + C_v + 1)) :=
          (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith only [hP_big])
  have hxf_le1 : Real.exp (-(S.eig .fast / a)) ≤ 1 := by
    have : Real.exp (-(S.eig .fast / a)) * 1 ≤ 1 / (4 * (C_v * C_f + C_v + 1)) :=
      (mul_le_mul_of_nonneg_left (by nlinarith only [hP_ge_1] : (1 : ℝ) ≤ P ^ 2) (Real.exp_pos _).le).trans hxf_small
    have hden : (1 : ℝ) ≤ 4 * (C_v * C_f + C_v + 1) := by linarith only [hCv_pos, mul_pos hCv_pos hCf_pos]
    have hle1 : 1 / (4 * (C_v * C_f + C_v + 1)) ≤ 1 := div_le_one_of_le₀ hden (by positivity)
    linarith only [this, hle1]
  have hP_ge_3a : 3 * a ≤ P := by
    have h1 := hFs.2.2.2.2.2.2.1
    have h2 : 3 * a < Real.exp (a / 2) := by
      have h3 := lt_exp_half_of_ge (by linarith only [ha_ge] : 10 ≤ a / 2)
      have hsq : Real.exp (a / 2) = Real.exp (a / 4) * Real.exp (a / 4) := by
        rw [← Real.exp_add]; ring_nf
      have h4 : a / 2 < Real.exp (a / 4) := by
        simpa only [show a / 2 / 2 = a / 4 by ring] using h3
      nlinarith only [h4, hsq, ha_ge]
    linarith only [h1, h2]
  have hPframe_eval : P_frame.eval a = (4 * C_v * a + 2 * C_f + 4) * Npt.eval a := by
    have h1 : P_frame.eval a = L_frame.eval a * Npt.eval a := PosPoly.eval_mul L_frame Npt a
    have h2 : L_frame.eval a = (2 * C_f + 4) + 4 * C_v * a :=
      PosPoly.eval_linear (2 * C_f + 4) (4 * C_v) (by positivity) (by positivity) a
    calc P_frame.eval a = L_frame.eval a * Npt.eval a := h1
      _ = ((2 * C_f + 4) + 4 * C_v * a) * Npt.eval a := congrArg (· * Npt.eval a) h2
      _ = (4 * C_v * a + 2 * C_f + 4) * Npt.eval a := by ring
  have hPobs_eval : P_obs.eval a = ((2 + 5 * a) * Ncol.eval a + 2) * P_frame.eval a := by
    have h1 : P_obs.eval a = ((L_obs.mul Ncol).add (PosPoly.const 2 (by norm_num))).eval a * P_frame.eval a :=
      PosPoly.eval_mul _ P_frame a
    have h2 : ((L_obs.mul Ncol).add (PosPoly.const 2 (by norm_num))).eval a =
        (L_obs.mul Ncol).eval a + (PosPoly.const 2 (by norm_num)).eval a :=
      PosPoly.eval_add _ _ a
    have h3 : (L_obs.mul Ncol).eval a = L_obs.eval a * Ncol.eval a := PosPoly.eval_mul L_obs Ncol a
    have h4 : L_obs.eval a = 2 + 5 * a := PosPoly.eval_linear 2 5 (by norm_num) (by norm_num) a
    have h5 : (PosPoly.const 2 (by norm_num)).eval a = 2 := PosPoly.eval_const 2 (by norm_num) a
    calc P_obs.eval a = ((L_obs.mul Ncol).add (PosPoly.const 2 (by norm_num))).eval a * P_frame.eval a := h1
      _ = ((L_obs.mul Ncol).eval a + (PosPoly.const 2 (by norm_num)).eval a) * P_frame.eval a :=
          congrArg (· * P_frame.eval a) h2
      _ = ((2 + 5 * a) * Ncol.eval a + 2) * P_frame.eval a := by
          congr 1; exact congrArg₂ (· + ·) (h3.trans (congrArg (· * Ncol.eval a) h4)) h5
  have hPfast_eval : P_fast.eval a = (C_f + 2 * C_f * (2 * C_f + 4) + 1) * P_frame.eval a :=
    (PosPoly.eval_mul C_fast_poly P_frame a).trans
      (congrArg (· * P_frame.eval a) (PosPoly.eval_const _ _ a))
  have hPobs_le_N : P_obs.eval a ≤ N.eval a := PosPoly.eval_le_maxPoly_left P_obs P_fast ha_pos.le
  have hPfast_le_N : P_fast.eval a ≤ N.eval a := PosPoly.eval_le_maxPoly_right P_obs P_fast ha_pos.le
  exact residues_assemble_of S C hσ_pos hd_pos hy₀_pos hCv_pos hCf_pos rfl rfl rfl rfl
    hPframe_eval hPobs_eval hPfast_eval hPobs_le_N hPfast_le_N
    hP_ge_1 hP_ge_3a hlam1_hi hlam2_hi hlamf_hi hx₁_lo hx₁_le1 hx₂_lo hx₂_hi hx₂_le1 hxf_small hxf_le1
    hFa_y0 hspec_unst g gu gv h (hpt_prep g gu gv hgu hgv hfin h1g h2g) (hpt_burn h)


private lemma lambda2_core_final_of {ν β a P μ M Ncol_val Nred_val Nobs_val NF0_val : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    (hP_eq : P = refP ν β)
    (ha_pos : 0 < a) (hP_pos : 0 < P) (hμ_pos : 0 < μ)
    (hLFa : D.linOp ⟨refColAt ν β a, S.hFa_dom⟩ =
      ((2 * a : ℝ) : ℂ) • refColAt ν β a +
      ((2 * μ : ℝ) : ℂ) • ((R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0) : H2Space a))
    (hell_Fa : R10.pinX D.ha wPin P (profW' ν β) (refColAt ν β a) = 1)
    (hFa_y0 : R10.y0Norm D.ha D.prof P M (refColAt ν β a) ≤ Ncol_val * P)
    (hlam2_lo : a ≤ S.eig .frame2) (hlam2_hi : S.eig .frame2 ≤ 3 * a)
    (hnot_other : ∀ i : ModeIdx, i ≠ .frame2 → 2 * a ≠ S.eig i)
    (hred_op : ‖S.reducedRes .frame2‖ ≤ Nred_val ∧
      ((2 * a : ℂ) ∈ nonEig D.linOp →
        ‖D.res (2 * a : ℂ) * (ContinuousLinearMap.id ℂ (H2Space a) -
          rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2))‖ ≤ Nred_val))
    (hred_obs :
      let F0 : H2Space a := (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
      let Pi2 := rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2)
      let Q2 := ContinuousLinearMap.id ℂ (H2Space a) - Pi2
      (R10.y0Norm D.ha D.prof P M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.reducedRes .frame2 F0)) +
        ‖R10.pinX D.ha wPin P (profW' ν β) (S.reducedRes .frame2 F0)‖ ≤ Nobs_val * √P) ∧
      ((2 * a : ℂ) ∈ nonEig D.linOp →
        R10.y0Norm D.ha D.prof P M
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) ((D.res (2 * a : ℂ) * Q2) F0)) +
          ‖R10.pinX D.ha wPin P (profW' ν β) ((D.res (2 * a : ℂ) * Q2) F0)‖ ≤ Nobs_val * √P))
    (hF0_norm : ‖((R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0) : H2Space a)‖ ≤ NF0_val * P)
    (hsmall : 2 * Nobs_val * μ * √P ≤ 1)
    (_hNcol_nn : 0 ≤ Ncol_val) (hNred_nn : 0 ≤ Nred_val) (_hNobs_nn : 0 ≤ Nobs_val)
    (_hNF0_nn : 0 ≤ NF0_val) (ha_ge1 : 1 ≤ a) :
    let Fa := refColAt ν β a
    let F0 : H2Space a := (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
    let Pi2 := rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2)
    let phi2t := Pi2 Fa
    let rho2 := phi2t - Fa
    let c2t := (R10.pinX D.ha wPin P (profW' ν β) phi2t).re
    let chi2t := R10.pinProj D.ha wPin P (profW' ν β) Fa phi2t
    let k2t := P * c2t / (S.eig .frame2 + P)
    let Phi2t : AugSpace a := (phi2t - (k2t : ℂ) • Fa, (k2t : ℂ))
    ((2 * a : ℂ) ∈ nonEig D.linOp →
      rho2 = ((2 * μ : ℝ) : ℂ) • (D.res (2 * a : ℂ) ((ContinuousLinearMap.id ℂ (H2Space a) - Pi2) F0))) ∧
    ‖rho2‖ ≤ (2 * Nred_val * NF0_val) * μ * P ∧
    R10.y0Norm D.ha D.prof P M (R10.pinProj D.ha wPin P (profW' ν β) Fa rho2) +
      ‖R10.pinX D.ha wPin P (profW' ν β) rho2‖ ≤ (2 * Nobs_val) * μ * √P ∧
    |c2t - 1| ≤ (2 * Nobs_val) * μ * √P ∧
    R10.y0Norm D.ha D.prof P M chi2t ≤ (2 * Nobs_val) * μ * √P ∧
    S.augYNormWithDeriv M Phi2t ((S.eig .frame2 * k2t : ℝ) : ℂ) ≤ (6 * Ncol_val + 9) * a := by
  subst hP_eq
  let Fa := refColAt ν β a
  let F0 : H2Space a := (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
  let Pi2 := rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2)
  let Q2 := ContinuousLinearMap.id ℂ (H2Space a) - Pi2
  let phi2t := Pi2 Fa
  let rho2 := phi2t - Fa
  let c2t := (R10.pinX D.ha wPin (refP ν β) (profW' ν β) phi2t).re
  let chi2t := R10.pinProj D.ha wPin (refP ν β) (profW' ν β) Fa phi2t
  let k2t := refP ν β * c2t / (S.eig .frame2 + refP ν β)
  let Phi2t : AugSpace a := (phi2t - (k2t : ℂ) • Fa, (k2t : ℂ))
  have hphi2t_eq : phi2t = S.psi .frame2 Fa • (S.phi .frame2 : H2Space a) := S.hpsi_riesz .frame2 Fa
  have hphi2t_dom : phi2t ∈ (ouDomain D.ha).prod (ouDomain D.ha) := by
    rw [hphi2t_eq]; exact Submodule.smul_mem _ _ (S.phi .frame2).2
  have hrho2_dom : rho2 ∈ (ouDomain D.ha).prod (ouDomain D.ha) :=
    Submodule.sub_mem _ hphi2t_dom S.hFa_dom
  have hL_phi2t : D.linOp ⟨phi2t, hphi2t_dom⟩ = Pi2 (D.linOp ⟨Fa, S.hFa_dom⟩) := by
    have h1 : ⟨phi2t, hphi2t_dom⟩ = S.psi .frame2 Fa • S.phi .frame2 := Subtype.ext hphi2t_eq
    rw [h1, LinearMap.map_smul, S.hphi_eig .frame2, S.hpsi_riesz .frame2,
      fiveMode_psi_linOp S .frame2 ⟨Fa, S.hFa_dom⟩, smul_smul, mul_comm]
  have hrho2_eq_op : ((2 * a : ℝ) : ℂ) • rho2 - D.linOp ⟨rho2, hrho2_dom⟩ =
      ((2 * μ : ℝ) : ℂ) • Q2 F0 := by
    have hsub_dom : ⟨rho2, hrho2_dom⟩ = (⟨phi2t, hphi2t_dom⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) -
        ⟨Fa, S.hFa_dom⟩ := Subtype.ext rfl
    rw [hsub_dom, LinearMap.map_sub, hL_phi2t, hLFa]
    simp only [Q2, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, map_add, map_smul]
    dsimp only [rho2, phi2t]; module
  -- Case 1: `(2a : ℂ) ∈ nonEig D.linOp`
  have hcase1 : (2 * a : ℂ) ∈ nonEig D.linOp →
      rho2 = ((2 * μ : ℝ) : ℂ) • (D.res (2 * a : ℂ) (Q2 F0)) := fun h2a => by
    have hL : D.res (2 * a : ℂ) ((2 * a : ℂ) • rho2 - D.linOp ⟨rho2, hrho2_dom⟩) = rho2 :=
      D.hres.left (2 * a : ℂ) h2a ⟨rho2, hrho2_dom⟩
    have hcast : ((2 * a : ℝ) : ℂ) = (2 * a : ℂ) := by push_cast; rfl
    rw [hcast] at hrho2_eq_op
    rw [← hL, hrho2_eq_op, map_smul]
  -- Case 2: `(2a : ℂ) ∉ nonEig D.linOp` implies `2a = λ₂` and `rho2 = (2μ) • S.reducedRes .frame2 F0`
  have hcase2 : (2 * a : ℂ) ∉ nonEig D.linOp →
      rho2 = ((2 * μ : ℝ) : ℂ) • S.reducedRes .frame2 F0 := fun hnot => by
    unfold nonEig at hnot
    simp only [mem_ofPred_eq, not_forall] at hnot
    obtain ⟨u, hu_eig, hu_ne⟩ := hnot
    have hre : -(a / 32) ≤ (2 * a : ℂ).re := by
      have : (2 * a : ℂ).re = 2 * a := by simp
      linarith only [this, ha_pos]
    obtain ⟨i, hi_eq⟩ := S.hspec_only u (2 * a : ℂ) hu_ne hu_eig hre
    have hi_real : 2 * a = S.eig i := by
      have := congrArg Complex.re hi_eq; simpa using this
    have hi2 : i = .frame2 := by
      by_contra hne; exact hnot_other i hne hi_real
    subst hi2
    obtain ⟨⟨hw_dom, hw_eq⟩, hw_psi⟩ := fiveMode_reducedRes_eq S .frame2 F0
    let diff := rho2 - ((2 * μ : ℝ) : ℂ) • S.reducedRes .frame2 F0
    have hdiff_dom : diff ∈ (ouDomain D.ha).prod (ouDomain D.ha) :=
      Submodule.sub_mem _ hrho2_dom (Submodule.smul_mem _ _ hw_dom)
    have hdiff_eig : D.linOp ⟨diff, hdiff_dom⟩ = (S.eig .frame2 : ℂ) • diff := by
      have hsub_d : ⟨diff, hdiff_dom⟩ = (⟨rho2, hrho2_dom⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) -
          ((2 * μ : ℝ) : ℂ) • ⟨S.reducedRes .frame2 F0, hw_dom⟩ := Subtype.ext rfl
      rw [hsub_d, LinearMap.map_sub, LinearMap.map_smul]
      have hQ2_F0 : Q2 F0 = F0 - S.psi .frame2 F0 • (S.phi .frame2 : H2Space a) := by
        simp only [Q2, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, Pi2, S.hpsi_riesz .frame2]
      have h1 : D.linOp ⟨rho2, hrho2_dom⟩ = (S.eig .frame2 : ℂ) • rho2 - ((2 * μ : ℝ) : ℂ) • Q2 F0 := by
        have hcast : ((2 * a : ℝ) : ℂ) = (S.eig .frame2 : ℂ) := by exact_mod_cast hi_real
        rw [hcast] at hrho2_eq_op
        rw [sub_eq_iff_eq_add] at hrho2_eq_op
        rw [eq_sub_iff_add_eq, add_comm]; exact hrho2_eq_op.symm
      have h2 : D.linOp ⟨S.reducedRes .frame2 F0, hw_dom⟩ =
          (S.eig .frame2 : ℂ) • S.reducedRes .frame2 F0 - Q2 F0 := by
        rw [hQ2_F0]
        rw [sub_eq_iff_eq_add] at hw_eq
        rw [hw_eq]; abel
      rw [h1, h2]; dsimp only [diff]; module
    have hdiff_psi : S.psi .frame2 diff = 0 := by
      have hpsi_rho : S.psi .frame2 rho2 = 0 := by
        dsimp only [rho2]; rw [map_sub, hphi2t_eq, map_smul, S.hbiorth .frame2 .frame2]
        simp
      dsimp only [diff]; rw [map_sub, map_smul, hpsi_rho, hw_psi]; ring
    have hPi2_diff : Pi2 diff = diff :=
      rieszP_eigen_in D.hres (S.hrad_pos .frame2).le (S.hcirc .frame2)
        (D.hres_diff.continuousOn.mono (S.hcirc .frame2)) ⟨diff, hdiff_dom⟩ hdiff_eig
        (by simp [S.hrad_pos .frame2])
    have hPi2_zero : Pi2 diff = 0 := by
      dsimp only [Pi2]; rw [S.hpsi_riesz .frame2, hdiff_psi, zero_smul]
    exact sub_eq_zero.mp (hPi2_diff.symm.trans hPi2_zero)
  -- Bounds (2) and (3) uniformly across Case 1 & Case 2!
  have h2μ_norm : ‖((2 * μ : ℝ) : ℂ)‖ = 2 * μ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [hμ_pos])]
  have hrho2_norm : ‖rho2‖ ≤ 2 * Nred_val * NF0_val * μ * refP ν β := by
    by_cases h2a : (2 * a : ℂ) ∈ nonEig D.linOp
    · rw [hcase1 h2a, norm_smul, h2μ_norm]
      have h1 : ‖D.res (2 * a : ℂ) (Q2 F0)‖ ≤ Nred_val * ‖F0‖ := by
        have hcomp : D.res (2 * a : ℂ) (Q2 F0) = (D.res (2 * a : ℂ) * Q2) F0 := rfl
        rw [hcomp]
        exact ((D.res (2 * a : ℂ) * Q2).le_opNorm F0).trans
          (mul_le_mul_of_nonneg_right (hred_op.2 h2a) (norm_nonneg _))
      have h2 : ‖D.res (2 * a : ℂ) (Q2 F0)‖ ≤ Nred_val * (NF0_val * refP ν β) :=
        h1.trans (mul_le_mul_of_nonneg_left hF0_norm hNred_nn)
      nlinarith only [h2, hμ_pos]
    · rw [hcase2 h2a, norm_smul, h2μ_norm]
      have h1 : ‖S.reducedRes .frame2 F0‖ ≤ Nred_val * ‖F0‖ :=
        ((S.reducedRes .frame2).le_opNorm F0).trans
          (mul_le_mul_of_nonneg_right hred_op.1 (norm_nonneg _))
      have h2 : ‖S.reducedRes .frame2 F0‖ ≤ Nred_val * (NF0_val * refP ν β) :=
        h1.trans (mul_le_mul_of_nonneg_left hF0_norm hNred_nn)
      nlinarith only [h2, hμ_pos]
  have hFa_fd : R10.pairFormDomain D.ha Fa := R10.pairFormDomain.of_ouDomain S.hFa_dom
  have hpinX_eq : ∀ u : H2Space a, u.2 ∈ formDomain D.ha →
      R10.pinX D.ha wPin (refP ν β) (profW' ν β) u = S.ellCLM u := fun u hu =>
    R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 (w' := profW' ν β) hu
  have hpinProj_smul : ∀ (c : ℂ) (u : H2Space a), R10.pairFormDomain D.ha u →
      R10.pinProj D.ha wPin (refP ν β) (profW' ν β) Fa (c • u) =
        c • R10.pinProj D.ha wPin (refP ν β) (profW' ν β) Fa u := fun c u hu => by
    unfold R10.pinProj
    have hcu : (c • u).2 ∈ formDomain D.ha := (hu.smul c).2
    rw [hpinX_eq (c • u) hcu, hpinX_eq u hu.2, map_smul, smul_eq_mul, smul_sub, smul_smul]
  have hrho2_obs : R10.y0Norm D.ha D.prof (refP ν β) M
        (R10.pinProj D.ha wPin (refP ν β) (profW' ν β) Fa rho2) +
      ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) rho2‖ ≤ 2 * Nobs_val * μ * √(refP ν β) := by
    by_cases h2a : (2 * a : ℂ) ∈ nonEig D.linOp
    · have hu_dom : D.res (2 * a : ℂ) (Q2 F0) ∈ (ouDomain D.ha).prod (ouDomain D.ha) :=
        D.hres.mem (2 * a : ℂ) h2a (Q2 F0)
      have hu_fd : R10.pairFormDomain D.ha (D.res (2 * a : ℂ) (Q2 F0)) :=
        R10.pairFormDomain.of_ouDomain hu_dom
      have hpu_fd : R10.pairFormDomain D.ha
          (R10.pinProj D.ha wPin (refP ν β) (profW' ν β) Fa (D.res (2 * a : ℂ) (Q2 F0))) :=
        hu_fd.sub (hFa_fd.smul _)
      have hcu2 : (((2 * μ : ℝ) : ℂ) • D.res (2 * a : ℂ) (Q2 F0)).2 ∈ formDomain D.ha :=
        (hu_fd.smul _).2
      rw [hcase1 h2a, hpinProj_smul _ _ hu_fd, hpinX_eq _ hcu2, map_smul, ← hpinX_eq _ hu_fd.2,
        smul_eq_mul, norm_mul]
      have h1 := R10.y0Norm_smul_le (Pr := D.prof) (P := refP ν β) (M := M) hP_pos ((2 * μ : ℝ) : ℂ) hpu_fd
      rw [h2μ_norm] at h1 ⊢
      have h2 : R10.y0Norm D.ha D.prof (refP ν β) M
            (R10.pinProj D.ha wPin (refP ν β) (profW' ν β) Fa (D.res (2 * a : ℂ) (Q2 F0))) +
          ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (D.res (2 * a : ℂ) (Q2 F0))‖ ≤
          Nobs_val * √(refP ν β) := hred_obs.2 h2a
      nlinarith only [h1, h2, hμ_pos]
    · obtain ⟨⟨hw_dom, _⟩, _⟩ := fiveMode_reducedRes_eq S .frame2 F0
      have hw_fd : R10.pairFormDomain D.ha (S.reducedRes .frame2 F0) :=
        R10.pairFormDomain.of_ouDomain hw_dom
      have hpw_fd : R10.pairFormDomain D.ha
          (R10.pinProj D.ha wPin (refP ν β) (profW' ν β) Fa (S.reducedRes .frame2 F0)) :=
        hw_fd.sub (hFa_fd.smul _)
      have hcw2 : (((2 * μ : ℝ) : ℂ) • S.reducedRes .frame2 F0).2 ∈ formDomain D.ha :=
        (hw_fd.smul _).2
      rw [hcase2 h2a, hpinProj_smul _ _ hw_fd, hpinX_eq _ hcw2, map_smul, ← hpinX_eq _ hw_fd.2,
        smul_eq_mul, norm_mul]
      have h1 := R10.y0Norm_smul_le (Pr := D.prof) (P := refP ν β) (M := M) hP_pos ((2 * μ : ℝ) : ℂ) hpw_fd
      rw [h2μ_norm] at h1 ⊢
      have h2 := hred_obs.1
      nlinarith only [h1, h2, hμ_pos]
  -- Bounds (4) and (5): `|c2t - 1|` and `y0Norm chi2t`
  have hphi2t_fd : R10.pairFormDomain D.ha phi2t := R10.pairFormDomain.of_ouDomain hphi2t_dom
  have hrho2_fd : R10.pairFormDomain D.ha rho2 := R10.pairFormDomain.of_ouDomain hrho2_dom
  have hphi2t_split : phi2t = Fa + rho2 := by dsimp only [rho2]; abel
  have hpinX_phi2t : R10.pinX D.ha wPin (refP ν β) (profW' ν β) phi2t =
      1 + R10.pinX D.ha wPin (refP ν β) (profW' ν β) rho2 := by
    rw [hpinX_eq phi2t hphi2t_fd.2, hphi2t_split, map_add,
      ← hpinX_eq Fa hFa_fd.2, ← hpinX_eq rho2 hrho2_fd.2, hell_Fa]
  have hc2t_sub1 : |c2t - 1| ≤ 2 * Nobs_val * μ * √(refP ν β) := by
    have hre : c2t - 1 = (R10.pinX D.ha wPin (refP ν β) (profW' ν β) rho2).re := by
      dsimp only [c2t]; rw [hpinX_phi2t]; simp
    rw [hre]
    have hnn := R10.y0Norm_nonneg (ha := D.ha) (Pr := D.prof) (P := refP ν β) (M := M)
      (R10.pinProj D.ha wPin (refP ν β) (profW' ν β) Fa rho2)
    exact (Complex.abs_re_le_norm _).trans (by linarith only [hrho2_obs, hnn])
  have hchi2t_eq : chi2t = R10.pinProj D.ha wPin (refP ν β) (profW' ν β) Fa rho2 := by
    dsimp only [chi2t]; unfold R10.pinProj
    rw [hpinX_phi2t, add_smul, one_smul]; dsimp only [rho2]; abel
  have hchi2t_y0 : R10.y0Norm D.ha D.prof (refP ν β) M chi2t ≤ 2 * Nobs_val * μ * √(refP ν β) := by
    rw [hchi2t_eq]
    linarith only [hrho2_obs, norm_nonneg (R10.pinX D.ha wPin (refP ν β) (profW' ν β) rho2)]
  -- Exact reality of `R10.pinX phi2t = (c2t : ℂ)` (zero imaginary residual!)
  have hpinX_phi2t_real : R10.pinX D.ha wPin (refP ν β) (profW' ν β) phi2t = (c2t : ℂ) := by
    have h1 : R10.pinX D.ha wPin (refP ν β) (profW' ν β) phi2t =
        S.psi .frame2 Fa * S.ellCLM (S.phi .frame2 : H2Space a) := by
      rw [hpinX_eq phi2t hphi2t_fd.2, hphi2t_eq, map_smul, smul_eq_mul]
    have hpsi_re : S.psi .frame2 Fa = ((S.psiFn .frame2 (refFaU ν β) (refFaV ν β) : ℝ) : ℂ) := by
      have hFa_eq : Fa = (R10.toLpOU a (fun x => (refFaU ν β x : ℂ)),
          R10.toLpOU a (fun x => (refFaV ν β x : ℂ))) := rfl
      rw [hFa_eq]
      exact fiveMode_psi_ofReal_eq S .frame2 (refFaU ν β) (refFaV ν β)
    have hprod_re : R10.pinX D.ha wPin (refP ν β) (profW' ν β) phi2t =
        ((S.psiFn .frame2 (refFaU ν β) (refFaV ν β) * S.pinCoeff .frame2 : ℝ) : ℂ) := by
      rw [h1, hpsi_re, fiveMode_ellCLM_phi_eq_pinCoeff S .frame2]; push_cast; rfl
    dsimp only [c2t]; rw [hprod_re]; simp
  -- Bound (6): `S.augYNormWithDeriv M Phi2t (λ₂ k̃₂) ≤ (6 Ncol + 9) a`
  have hPhi2t_bd : S.augYNormWithDeriv M Phi2t ((S.eig .frame2 * k2t : ℝ) : ℂ) ≤ (6 * Ncol_val + 9) * a := by
    have hPhi1_eq : Phi2t.1 = chi2t + ((c2t - k2t : ℝ) : ℂ) • Fa := by
      have hchi_unfold : chi2t = phi2t - (c2t : ℂ) • Fa := by
        dsimp only [chi2t]; unfold R10.pinProj; rw [hpinX_phi2t_real]
      dsimp only [Phi2t]; rw [hchi_unfold]; push_cast; module
    have hchi2t_fd : R10.pairFormDomain D.ha chi2t := hphi2t_fd.sub (hFa_fd.smul _)
    have hPhi1_y0 : R10.y0Norm D.ha D.prof (refP ν β) M Phi2t.1 ≤
        R10.y0Norm D.ha D.prof (refP ν β) M chi2t +
          |c2t - k2t| * R10.y0Norm D.ha D.prof (refP ν β) M Fa := by
      rw [hPhi1_eq]
      have h1 := R10.y0Norm_add_le (Pr := D.prof) (P := refP ν β) (M := M) hP_pos
        hchi2t_fd (hFa_fd.smul ((c2t - k2t : ℝ) : ℂ))
      have h2 := R10.y0Norm_smul_le (Pr := D.prof) (P := refP ν β) (M := M) hP_pos
        ((c2t - k2t : ℝ) : ℂ) hFa_fd
      rw [Complex.norm_real, Real.norm_eq_abs] at h2
      linarith only [h1, h2]
    have hc2t_le2 : |c2t| ≤ 2 := by
      have h1 := abs_le.mp (hc2t_sub1.trans hsmall)
      exact abs_le.mpr ⟨by linarith only [h1.1], by linarith only [h1.2]⟩
    have hden_pos : 0 < S.eig .frame2 + refP ν β := by linarith only [hlam2_lo, ha_pos, hP_pos]
    have hk2t_le2 : |k2t| ≤ 2 := by
      dsimp only [k2t]
      rw [abs_div, abs_mul, abs_of_pos hP_pos, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      have : refP ν β * |c2t| ≤ refP ν β * 2 := mul_le_mul_of_nonneg_left hc2t_le2 hP_pos.le
      nlinarith only [this, hlam2_lo, ha_pos]
    have hdiff_ck : |c2t - k2t| ≤ 6 * a / refP ν β := by
      have heq : c2t - k2t = S.eig .frame2 / (S.eig .frame2 + refP ν β) * c2t := by
        dsimp only [k2t]; field_simp [hden_pos.ne']; ring
      rw [heq, abs_mul, abs_div, abs_of_pos (by linarith only [hlam2_lo, ha_pos] : 0 < S.eig .frame2),
        abs_of_pos hden_pos]
      have hfrac : S.eig .frame2 / (S.eig .frame2 + refP ν β) ≤ 3 * a / refP ν β := by
        rw [div_le_div_iff₀ hden_pos hP_pos]
        nlinarith only [hlam2_lo, hlam2_hi, ha_pos, hP_pos]
      calc S.eig .frame2 / (S.eig .frame2 + refP ν β) * |c2t|
          ≤ (3 * a / refP ν β) * 2 := mul_le_mul hfrac hc2t_le2 (abs_nonneg _) (by positivity)
        _ = 6 * a / refP ν β := by ring
    have hterm_Fa : |c2t - k2t| * R10.y0Norm D.ha D.prof (refP ν β) M Fa ≤ 6 * Ncol_val * a := by
      calc |c2t - k2t| * R10.y0Norm D.ha D.prof (refP ν β) M Fa
          ≤ (6 * a / refP ν β) * (Ncol_val * refP ν β) :=
            mul_le_mul hdiff_ck hFa_y0
              (R10.y0Norm_nonneg (ha := D.ha) (Pr := D.prof) (P := refP ν β) (M := M) Fa) (by positivity)
        _ = 6 * Ncol_val * a := by field_simp [hP_pos.ne']
    have hterm_k' : |S.eig .frame2 * k2t| ≤ 6 * a := by
      rw [abs_mul, abs_of_pos (by linarith only [hlam2_lo, ha_pos] : 0 < S.eig .frame2)]
      nlinarith only [hlam2_lo, hlam2_hi, hk2t_le2, ha_pos, abs_nonneg k2t]
    unfold FiveModeData.augYNormWithDeriv R10.y0C2Norm
    have hk_norm : ‖Phi2t.2‖ = |k2t| := by
      dsimp only [Phi2t]; rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hk_norm, Complex.norm_real, Real.norm_eq_abs]
    have hchi1 : R10.y0Norm D.ha D.prof (refP ν β) M chi2t ≤ 1 := hchi2t_y0.trans hsmall
    linarith only [hPhi1_y0, hchi1, hterm_Fa, hk2t_le2, hterm_k', ha_ge1]
  exact ⟨hcase1, hrho2_norm, hrho2_obs, hc2t_sub1, hchi2t_y0, hPhi2t_bd⟩

set_option maxHeartbeats 2400000 in
/-- **#38 Corollary `fimiv7:lambda2` (Structure of the `λ_2` column, paper line 26822).**
Chains `fimiv7_reduced_of` (#37), `fiveMode_linOp_refColAt`, `fiveMode_reducedRes_eq`,
`F0_family`, `P32_family`, `filteredprepv6_columns_statement'` (Track EVI),
`ChartIdentities.lambda2_k_limit`, and `Need.prelowv4_lambda2_asymp`. -/
theorem fimiv7_lambda2_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (heig : ThermoBlowup.Dyn.VIIA.Need.frozenallv4_eig_loc PF)
    (hcirc : prelowv4_circle_final PF C)
    (hcol : filteredprepv6_columns_statement' PF C)
    (hlasymp : ThermoBlowup.Dyn.VIIA.Need.prelowv4_lambda2_asymp PF) :
    fimiv7_lambda2_final_statement PF C := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨εred, Nred, βred, hεred_pos, hβred_ge, hred⟩ := fimiv7_reduced_final_of PF C heig hcirc
  obtain ⟨Ω₁, βeig, hΩ₁_pos, hβeig_ge, heig'⟩ := heig
  obtain ⟨Ncol, βcol, hβcol_ge, hcol'⟩ := hcol
  obtain ⟨βLFa, hβLFa_ge, hLFa⟩ := fiveMode_linOp_refColAt PF
  obtain ⟨βell, _, hell⟩ := refColAt_ouRep_and_ell_eq_one PF.hwPin
  obtain ⟨CF0, hCF0_nn, βF0, hF0⟩ := F0_family canonColdFamily
  obtain ⟨Cp32, hCp32_nn, βp32, hP32⟩ := P32_family canonColdFamily (H := C.H) (J := C.Jsp) (Kc := C.Kout)
    (by linarith [C.hH]) (by linarith [C.hJsp]) (le_trans C.hKin_gt_prof C.Kin_le_Kout)
  obtain ⟨βcf, hcf⟩ := canon_cold_facts
  obtain ⟨_, _, βamp, hamp, _⟩ := ampv4_family_stated canonColdFamily PF.hν1 PF.hν2
  obtain ⟨βcont, _, hcont⟩ := profile_continuousOn_eventually PF.hν1 PF.hν2
  obtain ⟨βFu, _, hFu⟩ := ThermoBlowup.Dyn.V.profF_global_upper
  -- Ensure `|λ₂ / (2a) - 1| ≤ min (εred / 4) (1 / 2)` so `|λ₂ - 2a| ≤ εred * a / 2` and `a ≤ λ₂ ≤ 3a`!
  let δlam : ℝ := min (εred / 4) (1 / 2)
  have hδlam_pos : 0 < δlam := lt_min (by positivity) (by norm_num)
  obtain ⟨βlam, hβlam_ge, hlam⟩ := hlasymp δlam hδlam_pos
  -- Polynomials for `NF0`, `Nobs`, `N`
  let NF0 : PosPoly := PosPoly.linear (CF0 + 1) (CF0 + 1) (by linarith only [hCF0_nn]) (by linarith only [hCF0_nn])
  let Np32 : PosPoly := PosPoly.linear (Cp32 + 1) (Cp32 + 1) (by linarith only [hCp32_nn]) (by linarith only [hCp32_nn])
  let Nobs : PosPoly := Nred.mul Np32
  let N : PosPoly := (((Nred.mul NF0).smulPos 2 two_pos).add (Nobs.smulPos 2 two_pos)).add
    ((Ncol.smulPos 6 (by norm_num)).add (PosPoly.const 9 (by norm_num)))
  -- Ensure `2 * Nobs(a) * μ * √P ≤ 1` and `2 * a < Ω₁ * P²` for `β ≥ βstar`
  have hsmall_lim : Tendsto (fun β => (Nobs.smulPos 2 two_pos).eval (refA ν β) * refMu ν β * √(refP ν β)) atTop (𝓝 0) :=
    posPoly_refA_mul_mu_sqrtP_tendsto_zero (Nobs.smulPos 2 two_pos) PF.hν1 PF.hν2
  obtain ⟨βsm, hβsm⟩ := Filter.eventually_atTop.mp (hsmall_lim.eventually (Iio_mem_nhds zero_lt_one))
  have haP_lim : Tendsto (fun β => refA ν β / refP ν β) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (posPoly_refA_mul_exp_neg_tendsto_zero (PosPoly.linear 1 1 one_pos zero_le_one) hν (by norm_num : (0 : ℝ) < 1 / 2))
    · filter_upwards [Filter.eventually_ge_atTop βcf] with β hβ
      have hCF := hcf β hβ ν hν
      have ha_ge : 50000 ≤ refA ν β := hCF.ha
      have hP_ge : (10 : ℝ) ^ 8 ≤ refP ν β := hCF.hPb
      exact div_nonneg (by linarith only [ha_ge]) (by linarith only [hP_ge])
    · filter_upwards [Filter.eventually_ge_atTop βcf] with β hβ
      have hCF := hcf β hβ ν hν
      have ha_ge : 50000 ≤ refA ν β := hCF.ha
      have ha_pos : 0 < refA ν β := by linarith only [ha_ge]
      have hexpP : Real.exp (refA ν β / 2) ≤ refP ν β := hCF.hexpP
      rw [PosPoly.eval_linear, Real.exp_neg, ← div_eq_mul_inv]
      have h12 : 1 / 2 * refA ν β = refA ν β / 2 := by ring
      rw [h12]
      exact div_le_div₀ (by linarith only [ha_pos]) (by linarith only [ha_pos]) (Real.exp_pos _) hexpP
  obtain ⟨βfast, hβfast⟩ := Filter.eventually_atTop.mp
    (haP_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < Ω₁ / 2)))
  let βstar : ℝ := max (max (max (max βred βeig) (max βcol βLFa)) (max (max βell βF0) (max βp32 βcf)))
    (max (max βcont βlam) (max (max βsm βfast) (max βamp βFu)))
  have hβstar_ge : βmin ≤ βstar :=
    le_trans hβred_ge (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))
  have hmain : ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      let Fa := refColAt ν β a
      let F0 : H2Space a := (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
      let Pi2 := rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2)
      let phi2t := Pi2 Fa
      let rho2 := phi2t - Fa
      let c2t := (R10.pinX D.ha wPin P (profW' ν β) phi2t).re
      let chi2t := R10.pinProj D.ha wPin P (profW' ν β) Fa phi2t
      let k2t := P * c2t / (S.eig .frame2 + P)
      let Phi2t : AugSpace a := (phi2t - (k2t : ℂ) • Fa, (k2t : ℂ))
      ((2 * a : ℂ) ∈ nonEig D.linOp →
        rho2 = ((2 * μ : ℝ) : ℂ) • (D.res (2 * a : ℂ) ((ContinuousLinearMap.id ℂ (H2Space a) - Pi2) F0))) ∧
      ‖rho2‖ ≤ N.eval a * μ * P ∧
      R10.y0Norm D.ha D.prof P C.M (R10.pinProj D.ha wPin P (profW' ν β) Fa rho2) +
        ‖R10.pinX D.ha wPin P (profW' ν β) rho2‖ ≤ N.eval a * μ * √P ∧
      |c2t - 1| ≤ N.eval a * μ * √P ∧
      R10.y0Norm D.ha D.prof P C.M chi2t ≤ N.eval a * μ * √P ∧
      S.augYNormWithDeriv C.M Phi2t ((S.eig .frame2 * k2t : ℝ) : ℂ) ≤ N.eval a * a := by
    intro β hβ hβs
    have hβ_red : βred ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hβs
    have hβ_eig : βeig ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hβs
    have hβ_col : βcol ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hβs
    have hβ_LFa : βLFa ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hβs
    have hβ_ell : βell ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hβs
    have hβ_F0 : βF0 ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hβs
    have hβ_p32 : βp32 ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hβs
    have hβ_cf : βcf ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hβs
    have hβ_cont : βcont ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβs
    have hβ_lam : βlam ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβs
    have hβ_sm : βsm ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hβs
    have hβ_fast : βfast ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hβs
    have hβ_amp : βamp ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hβs
    have hβ_Fu : βFu ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hβs
    let a := refA ν β
    let P := refP ν β
    let μ := refMu ν β
    let D := PF.coupled β hβ
    let S := PF.five β hβ
    have hCF := hcf β hβ_cf ν hν
    have ha_pos : 0 < a := D.ha
    have ha_ge : 50000 ≤ a := hCF.ha
    have ha_ge1 : 1 ≤ a := by linarith only [ha_ge]
    have hP_pos : 0 < P := S.hP_pos
    have hP_ge : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
    have hP_ge1 : 1 ≤ P := by linarith only [hP_ge]
    have hμ_pos : 0 < μ := hCF.hmu
    -- Pin of `Fa` and `y0Norm Fa`
    have hell_Fa : R10.pinX D.ha wPin P (profW' ν β) (refColAt ν β a) = 1 :=
      (hell S hβ_ell).2.2.1
    have hFa_y0 : R10.y0Norm D.ha D.prof P C.M (refColAt ν β a) ≤ Ncol.eval a * P :=
      refColAt_y0Norm_le_of S C (hcol' β hβ hβ_col).2.2.2 (hell S hβ_ell).1
    -- Eigenvalue location & separation from `2 * a`
    have hlam_d := hlam β hβ hβ_lam
    have hlam2_close : |S.eig .frame2 - 2 * a| ≤ 2 * a * δlam := by
      have h2a_pos : 0 < 2 * a := by linarith only [ha_pos]
      have h1 : |S.eig .frame2 - 2 * a| = 2 * a * |S.eig .frame2 / (2 * a) - 1| := by
        rw [← abs_of_pos h2a_pos, ← abs_mul]
        congr 1; field_simp [h2a_pos.ne']; rw [abs_of_pos h2a_pos]
      rw [h1]; exact mul_le_mul_of_nonneg_left hlam_d h2a_pos.le
    have hlam2_lo : a ≤ S.eig .frame2 := by
      have h1 := (abs_le.mp hlam2_close).1
      have h2 : δlam ≤ 1 / 2 := min_le_right _ _
      nlinarith only [h1, h2, ha_pos]
    have hlam2_hi : S.eig .frame2 ≤ 3 * a := by
      have h1 := (abs_le.mp hlam2_close).2
      have h2 : δlam ≤ 1 / 2 := min_le_right _ _
      nlinarith only [h1, h2, ha_pos]
    have hlam2_in_ball : ‖(2 * a : ℂ) - (S.eig .frame2 : ℂ)‖ ≤ εred * a / 2 := by
      have hnorm : ‖(2 * a : ℂ) - (S.eig .frame2 : ℂ)‖ = |S.eig .frame2 - 2 * a| := by
        rw [show (2 * a : ℂ) - (S.eig .frame2 : ℂ) = ((2 * a - S.eig .frame2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      rw [hnorm]
      have h1 : δlam ≤ εred / 4 := min_le_left _ _
      nlinarith only [hlam2_close, h1, ha_pos]
    have hnot_other : ∀ i : ModeIdx, i ≠ .frame2 → 2 * a ≠ S.eig i := by
      obtain ⟨hw, hamp, hf1_lo, hf1_hi, _, _, hfast_lo, _⟩ := heig' β hβ hβ_eig
      have h2a_lt_fast : 2 * a < Ω₁ * P ^ 2 := by
        have h1 : a / P < Ω₁ / 2 := hβfast β hβ_fast
        have h2 : 2 * a < Ω₁ * P := by
          have := (div_lt_iff₀ hP_pos).mp h1; linarith only [this]
        have hP12 : P ≤ P ^ 2 := by nlinarith only [hP_ge1]
        nlinarith only [h2, hP12, hΩ₁_pos]
      intro i hi
      cases i with
      | weak => have := S.heig_weak_neg; linarith only [this, ha_pos]
      | amp => have := (abs_le.mp hamp).2; linarith only [this, ha_pos]
      | frame1 => linarith only [hf1_hi, ha_pos]
      | frame2 => exact absurd rfl hi
      | fast => linarith only [hfast_lo, h2a_lt_fast]
    -- `F0` measurability, `ae`-agreement, `X²` norm, and `prepFnNorm` at `C.Kout`
    obtain ⟨hF0_int, _, hF0_bd⟩ := hF0 β hβ_F0 ν hν
    have hF0_cont : Continuous (refF0U ν β) := by
      have h1 : ContinuousOn (profF ν β) (Ici 0) := (hcont β hβ_cont).1
      have heq : refF0U ν β = fun x => profF ν β |x| := by
        funext x; simp only [refF0U, profF, abs_abs]
      rw [heq]
      exact h1.comp_continuous continuous_abs fun x => abs_nonneg x
    have hF0_memLp : MemLp (fun x => (refF0U ν β x : ℂ)) 2 (ouMeasure a) := by
      obtain ⟨ha_amp, hS_amp, _, _, _, _⟩ := hamp β hβ_amp
      refine (memLp_complex (hS_amp.cnF.memLp0 ha_amp)).ae_eq ?_
      filter_upwards [ouMeasure_ae_pos a] with x hx
      simp only [refF0U, profF, abs_of_pos hx]
    have hF0_ae : ((R10.toLpOU a (fun x => (refF0U ν β x : ℂ))) : ℝ → ℂ) =ᵐ[ouMeasure a]
        (fun x => (refF0U ν β x : ℂ)) := by
      rw [R10.toLpOU_eq_of_memLp hF0_memLp]; exact hF0_memLp.coeFn_toLp
    have h0_ae : ((0 : HSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a] (fun _ => ((0 : ℝ) : ℂ)) :=
      Lp.coeFn_zero ℂ 2 (ouMeasure a)
    have hF0_norm : ‖((R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0) : H2Space a)‖ ≤ NF0.eval a * P := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      have hsq : ‖R10.toLpOU a (fun x => (refF0U ν β x : ℂ))‖ ^ 2 =
          ∫ x in Ioi (0 : ℝ), asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ^ 2 * gw a x := by
        rw [norm_sq_eq_integral, integral_ouMeasure a]
        have hae : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
            ‖(R10.toLpOU a (fun x => (refF0U ν β x : ℂ)) : ℝ → ℂ) x‖ ^ 2 * ouW a x =
              asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ^ 2 * gw a x := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi, ouMeasure_ac a hF0_ae] with x hx hval
          have hgx : ouW a x = gw a x := by unfold ouW gw; ring_nf
          rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs, hgx]
          simp only [refF0U, profF, abs_of_pos (mem_Ioi.mp hx)]
        refine setIntegral_congr_ae measurableSet_Ioi ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hae] with x hx hxi
        rw [smul_eq_mul, mul_comm (ouW a x), hx hxi]
      have hnorm_eq : ‖R10.toLpOU a (fun x => (refF0U ν β x : ℂ))‖ =
          √(∫ x in Ioi (0 : ℝ), asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ^ 2 * gw a x) := by
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      rw [hnorm_eq]
      have hF0_bd' : √(∫ x in Ioi (0 : ℝ), asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ^ 2 * gw a x) +
          √(∫ x in Ioi (0 : ℝ), (β * deriv (fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x) β) ^ 2 * gw a x) ≤
          CF0 * (1 + a) * P := hF0_bd
      have h1 : √(∫ x in Ioi (0 : ℝ), asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ^ 2 * gw a x) ≤
          CF0 * (1 + a) * P := by linarith only [hF0_bd', Real.sqrt_nonneg (∫ x in Ioi (0 : ℝ), (β * deriv (fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x) β) ^ 2 * gw a x)]
      have hNF0_eval : NF0.eval a = (CF0 + 1) * (1 + a) := by
        dsimp only [NF0]; rw [PosPoly.eval_linear]; ring
      rw [hNF0_eval]; nlinarith only [h1, ha_pos, hP_pos]
    have hF0_prep : prepFnNorm a P C.H C.Jsp C.Kout (refF0U ν β) (fun _ => 0) ≤
        Np32.eval a * P ^ (3 / 2 : ℝ) := by
      have hP32_F0 : prepNorm a P C.H C.Jsp C.Kout
          (fun x => asmF canonK canonK' β ν (mZero canonK canonK' β ν) x / P ^ (3 / 2 : ℝ)) (fun _ => 0) ≤
          Cp32 * (1 + a) := (hP32 β hβ_p32 ν hν).1
      have hP32_pos : 0 < P ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hP_pos _
      -- `prepNorm` scales linearly by `P^{3/2}`!
      have hscale : prepFnNorm a P C.H C.Jsp C.Kout (refF0U ν β) (fun _ => 0) =
          P ^ (3 / 2 : ℝ) * prepFnNorm a P C.H C.Jsp C.Kout (fun x => refF0U ν β x / P ^ (3 / 2 : ℝ)) (fun _ => 0) := by
        unfold prepFnNorm prepNorm
        have h1 : √(∫ x in Ioi (0 : ℝ), (refF0U ν β x ^ 2 + (0 : ℝ) ^ 2) * gw a x) =
            P ^ (3 / 2 : ℝ) * √(∫ x in Ioi (0 : ℝ), ((refF0U ν β x / P ^ (3 / 2 : ℝ)) ^ 2 + (0 : ℝ) ^ 2) * gw a x) := by
          have hs := sqrt_integral_div_sq (a := a) hP32_pos (refF0U ν β) (fun _ => 0)
          simp only [zero_div] at hs
          rw [hs]; field_simp [hP32_pos.ne']
        have h2 : sSup ((fun x => |refF0U ν β x| + |(0 : ℝ)|) '' Icc 0 3) =
            P ^ (3 / 2 : ℝ) * sSup ((fun x => |refF0U ν β x / P ^ (3 / 2 : ℝ)| + |(0 : ℝ)|) '' Icc 0 3) := by
          rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hP32_pos.le]
          congr 1; ext y; simp only [mem_image, smul_eq_mul, mem_smul_set, abs_zero, add_zero]
          constructor
          · rintro ⟨x, hx, rfl⟩
            refine ⟨|refF0U ν β x / P ^ (3 / 2 : ℝ)|, ⟨x, hx, rfl⟩, ?_⟩
            rw [abs_div, abs_of_pos hP32_pos]; field_simp [hP32_pos.ne']
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            refine ⟨x, hx, ?_⟩
            rw [abs_div, abs_of_pos hP32_pos]; field_simp [hP32_pos.ne']
        have h3 : sSup ((fun x => (1 + x) ^ (-C.Jsp) * |refF0U ν β x|) '' Ici (1 + (C.Kout * Real.log P - innerC0) / P)) =
            P ^ (3 / 2 : ℝ) * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |refF0U ν β x / P ^ (3 / 2 : ℝ)|) '' Ici (1 + (C.Kout * Real.log P - innerC0) / P)) := by
          conv_rhs => rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hP32_pos.le]
          congr 1; ext y; simp only [mem_image, smul_eq_mul, mem_smul_set]
          constructor
          · rintro ⟨x, hx, rfl⟩
            refine ⟨(1 + x) ^ (-C.Jsp) * |refF0U ν β x / P ^ (3 / 2 : ℝ)|, ⟨x, hx, rfl⟩, ?_⟩
            rw [abs_div, abs_of_pos hP32_pos]; field_simp [hP32_pos.ne']
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            refine ⟨x, hx, ?_⟩
            rw [abs_div, abs_of_pos hP32_pos]; field_simp [hP32_pos.ne']
        rw [h1, h2, h3]; ring
      have heq_f : prepFnNorm a P C.H C.Jsp C.Kout (fun x => refF0U ν β x / P ^ (3 / 2 : ℝ)) (fun _ => 0) =
          prepNorm a P C.H C.Jsp C.Kout
            (fun x => asmF canonK canonK' β ν (mZero canonK canonK' β ν) x / P ^ (3 / 2 : ℝ)) (fun _ => 0) := by
        unfold prepFnNorm prepNorm
        have h1 : ∫ x in Ioi (0 : ℝ), ((refF0U ν β x / P ^ (3 / 2 : ℝ)) ^ 2 + (0 : ℝ) ^ 2) * gw a x =
            ∫ x in Ioi (0 : ℝ), ((asmF canonK canonK' β ν (mZero canonK canonK' β ν) x / P ^ (3 / 2 : ℝ)) ^ 2 + (0 : ℝ) ^ 2) * gw a x :=
          setIntegral_congr_fun measurableSet_Ioi fun x hx => by
            simp only [refF0U, profF, abs_of_pos (mem_Ioi.mp hx)]
        have h2 : (fun x => |refF0U ν β x / P ^ (3 / 2 : ℝ)| + |(0 : ℝ)|) '' Icc 0 3 =
            (fun x => |asmF canonK canonK' β ν (mZero canonK canonK' β ν) x / P ^ (3 / 2 : ℝ)| + |(0 : ℝ)|) '' Icc 0 3 := by
          ext y; simp only [mem_image]
          exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, by simpa only [refF0U, profF, abs_of_nonneg hx.1] using h⟩,
            fun ⟨x, hx, h⟩ => ⟨x, hx, by simpa only [refF0U, profF, abs_of_nonneg hx.1] using h⟩⟩
        have hcut_nn : 0 ≤ 1 + (C.Kout * Real.log P - innerC0) / P := by
          have hlogP : 0 ≤ Real.log P := Real.log_nonneg hP_ge1
          have hKout_pos : 0 ≤ C.Kout := le_trans (by linarith [C.hH, C.hKin_gt_prof]) C.Kin_le_Kout
          have h1 : -innerC0 / P ≥ -1 := by
            rw [ge_iff_le, neg_div, neg_le_neg_iff, div_le_one hP_pos]
            linarith [innerC0_bounds.2, hCF.hPb]
          have h2 : 0 ≤ C.Kout * Real.log P / P := by positivity
          have : (C.Kout * Real.log P - innerC0) / P = C.Kout * Real.log P / P + (-innerC0 / P) := by ring
          linarith only [this, h1, h2]
        have h3 : (fun x => (1 + x) ^ (-C.Jsp) * |refF0U ν β x / P ^ (3 / 2 : ℝ)|) '' Ici (1 + (C.Kout * Real.log P - innerC0) / P) =
            (fun x => (1 + x) ^ (-C.Jsp) * |asmF canonK canonK' β ν (mZero canonK canonK' β ν) x / P ^ (3 / 2 : ℝ)|) '' Ici (1 + (C.Kout * Real.log P - innerC0) / P) := by
          ext y; simp only [mem_image]
          exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, by simpa only [refF0U, profF, abs_of_nonneg (le_trans hcut_nn hx)] using h⟩,
            fun ⟨x, hx, h⟩ => ⟨x, hx, by simpa only [refF0U, profF, abs_of_nonneg (le_trans hcut_nn hx)] using h⟩⟩
        rw [h1, h2, h3]
      rw [hscale, heq_f]
      have hNp32_eval : Np32.eval a = (Cp32 + 1) * (1 + a) := by
        dsimp only [Np32]; rw [PosPoly.eval_linear]; ring
      rw [hNp32_eval]
      nlinarith only [hP32_F0, hP32_pos, ha_pos]
    have hF0_fin : IsPrepFinite P C.Jsp C.Kout (refF0U ν β) (fun _ => 0) := by
      constructor
      · obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 3) hF0_cont.continuousOn
        refine ⟨M₁, fun x hx => ?_⟩
        rw [abs_zero, add_zero]
        simpa only [Real.norm_eq_abs] using hM₁ x hx
      · have hcut_nn' : 0 ≤ cutPoint C.Kout P := by
          unfold cutPoint
          have hlogP : 0 ≤ Real.log P := Real.log_nonneg hP_ge1
          have hKout_pos : 0 ≤ C.Kout := le_trans (by linarith [C.hH, C.hKin_gt_prof]) C.Kin_le_Kout
          have h1 : -innerC0 / P ≥ -1 := by
            rw [ge_iff_le, neg_div, neg_le_neg_iff, div_le_one hP_pos]
            linarith [innerC0_bounds.2, hCF.hPb]
          have h2 : 0 ≤ C.Kout * Real.log P / P := by positivity
          have : (C.Kout * Real.log P - innerC0) / P = C.Kout * Real.log P / P + (-innerC0 / P) := by ring
          linarith only [this, h1, h2]
        have hFu_pt := (hFu ν hν β hβ_Fu).1
        refine ⟨2 * β, fun x hx => ?_⟩
        have hx0 : 0 ≤ x := hcut_nn'.trans hx
        have hval : refF0U ν β x = profF ν β x := by unfold refF0U profF; rw [abs_of_nonneg hx0]
        rw [hval, abs_of_pos (hFu_pt x hx0).1]
        have h1 : (1 + x) ^ (-C.Jsp) * profF ν β x ≤
            (1 + x) ^ (-C.Jsp) * (2 * β * (1 + x) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hFu_pt x hx0).2 (Real.rpow_nonneg (by linarith) _)
        have hpow : (1 + x) ^ (-C.Jsp) * (1 + x) ^ (1 / 4 : ℝ) ≤ 1 := by
          rw [← Real.rpow_add (by linarith : (0 : ℝ) < 1 + x)]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [C.hJsp])
        calc (1 + x) ^ (-C.Jsp) * profF ν β x
            ≤ 2 * β * ((1 + x) ^ (-C.Jsp) * (1 + x) ^ (1 / 4 : ℝ)) := by linarith only [h1]
          _ ≤ 2 * β * 1 := mul_le_mul_of_nonneg_left hpow (by linarith [hCF.hβ])
          _ = 2 * β := mul_one _
    -- Unpack `fimiv7_reduced_final_of` at `j = .frame2`
    obtain ⟨hred_S_norm, hred_S_obs, hred_z⟩ := hred β hβ hβ_red .frame2 (by simp)
    have hPinv_P32 : P⁻¹ * (Np32.eval a * P ^ (3 / 2 : ℝ)) = Np32.eval a * √P := by
      rw [rpow_three_halves_eq hP_pos.le]; field_simp [hP_pos.ne']
    have hNobs_eval : Nobs.eval a = Nred.eval a * Np32.eval a := PosPoly.eval_mul Nred Np32 a
    have hred_op : ‖S.reducedRes .frame2‖ ≤ Nred.eval a ∧
        ((2 * a : ℂ) ∈ nonEig D.linOp →
          ‖D.res (2 * a : ℂ) * (ContinuousLinearMap.id ℂ (H2Space a) -
            rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2))‖ ≤ Nred.eval a) :=
      ⟨hred_S_norm, fun h2a => (hred_z (2 * a : ℂ) hlam2_in_ball h2a).1⟩
    have hred_obs :
        let F0 : H2Space a := (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
        let Pi2 := rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2)
        let Q2 := ContinuousLinearMap.id ℂ (H2Space a) - Pi2
        (R10.y0Norm D.ha D.prof P C.M
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.reducedRes .frame2 F0)) +
          ‖R10.pinX D.ha wPin P (profW' ν β) (S.reducedRes .frame2 F0)‖ ≤ Nobs.eval a * √P) ∧
        ((2 * a : ℂ) ∈ nonEig D.linOp →
          R10.y0Norm D.ha D.prof P C.M
              (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) ((D.res (2 * a : ℂ) * Q2) F0)) +
            ‖R10.pinX D.ha wPin P (profW' ν β) ((D.res (2 * a : ℂ) * Q2) F0)‖ ≤ Nobs.eval a * √P) := by
      refine ⟨?_, fun h2a => ?_⟩
      · have h1 := (hred_S_obs (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
            (refF0U ν β) (fun _ => 0) hF0_cont.measurable measurable_const hF0_fin hF0_ae h0_ae).1
        have h2 : Nred.eval a * P⁻¹ * prepFnNorm a P C.H C.Jsp C.Kout (refF0U ν β) (fun _ => 0) ≤
            Nobs.eval a * √P := by
          rw [hNobs_eval, mul_assoc (Nred.eval a) (Np32.eval a) √P, ← hPinv_P32, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF0_prep (inv_nonneg.mpr hP_pos.le))
            (Nred.eval_nonneg ha_pos.le)
        exact h1.trans h2
      · have h1 := (hred_z (2 * a : ℂ) hlam2_in_ball h2a).2 (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
            (refF0U ν β) (fun _ => 0) hF0_cont.measurable measurable_const hF0_fin hF0_ae h0_ae
        have h2 : Nred.eval a * P⁻¹ * prepFnNorm a P C.H C.Jsp C.Kout (refF0U ν β) (fun _ => 0) ≤
            Nobs.eval a * √P := by
          rw [hNobs_eval, mul_assoc (Nred.eval a) (Np32.eval a) √P, ← hPinv_P32, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF0_prep (inv_nonneg.mpr hP_pos.le))
            (Nred.eval_nonneg ha_pos.le)
        exact h1.trans h2
    have hsmall : 2 * Nobs.eval a * μ * √P ≤ 1 := by
      have h1 := (hβsm β hβ_sm).le
      rw [PosPoly.eval_smulPos] at h1
      linarith only [h1]
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := lambda2_core_final_of S rfl ha_pos hP_pos hμ_pos
      (hLFa β hβ hβ_LFa) hell_Fa hFa_y0 hlam2_lo hlam2_hi hnot_other hred_op hred_obs hF0_norm
      hsmall (Ncol.eval_nonneg ha_pos.le) (Nred.eval_nonneg ha_pos.le)
      (Nobs.eval_nonneg ha_pos.le) (NF0.eval_nonneg ha_pos.le) ha_ge1
    have hN_eval : N.eval a = 2 * (Nred.eval a * NF0.eval a) + 2 * Nobs.eval a + (6 * Ncol.eval a + 9) := by
      dsimp only [N]
      rw [PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_mul,
        PosPoly.eval_smulPos, PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_const]
    have h1_le : 2 * Nred.eval a * NF0.eval a ≤ N.eval a := by
      rw [hN_eval]
      have := Nobs.eval_nonneg ha_pos.le; have := Ncol.eval_nonneg ha_pos.le; linarith only [this, ‹0 ≤ Nobs.eval a›]
    have h2_le : 2 * Nobs.eval a ≤ N.eval a := by
      rw [hN_eval]
      have h1 : 0 ≤ Nred.eval a * NF0.eval a := mul_nonneg (Nred.eval_nonneg ha_pos.le) (NF0.eval_nonneg ha_pos.le)
      have h2 := Ncol.eval_nonneg ha_pos.le; linarith only [h1, h2]
    have h3_le : 6 * Ncol.eval a + 9 ≤ N.eval a := by
      rw [hN_eval]
      have h1 : 0 ≤ Nred.eval a * NF0.eval a := mul_nonneg (Nred.eval_nonneg ha_pos.le) (NF0.eval_nonneg ha_pos.le)
      have h2 := Nobs.eval_nonneg ha_pos.le; linarith only [h1, h2]
    exact ⟨hc1,
      hc2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1_le hμ_pos.le) hP_pos.le),
      hc3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le hμ_pos.le) (Real.sqrt_nonneg _)),
      hc4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le hμ_pos.le) (Real.sqrt_nonneg _)),
      hc5.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le hμ_pos.le) (Real.sqrt_nonneg _)),
      hc6.trans (mul_le_mul_of_nonneg_right h3_le ha_pos.le)⟩
  refine ⟨N, βstar, hβstar_ge, hmain, ?_⟩
  -- Part 2: `λ₂ k̃₂ / (2a) → 1` via `ChartIdentities.lambda2_k_limit`!
  let lamFn : ℝ → ℝ := fun β => if h : βmin ≤ β then (PF.five β h).eig .frame2 else 2
  let aFn : ℝ → ℝ := fun β => if βstar ≤ β then refA ν β else 1
  let PFn : ℝ → ℝ := fun β => if βstar ≤ β then refP ν β else 1
  let ellFn : ℝ → ℝ := fun β => if h : βmin ≤ β then
    (R10.pinX (PF.coupled β h).ha wPin (refP ν β) (profW' ν β)
      (rieszP (PF.coupled β h).res ((PF.five β h).eig .frame2 : ℂ) ((PF.five β h).rad .frame2)
        (refColAt ν β (refA ν β)))).re else 1
  have hP_pos_all : ∀ β, 0 < PFn β := fun β => by
    dsimp only [PFn]; split_ifs with h
    · exact (PF.five β (le_trans hβstar_ge h)).hP_pos
    · exact one_pos
  have ha_pos_all : ∀ β, 0 < aFn β := fun β => by
    dsimp only [aFn]; split_ifs with h
    · exact (PF.coupled β (le_trans hβstar_ge h)).ha
    · exact one_pos
  have h1_lim : Tendsto (fun β => lamFn β / (2 * aFn β)) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨β₁, hβ₁_ge, hβ₁⟩ := hlasymp (ε / 2) (by positivity)
    refine ⟨max βstar β₁, fun β hβ => ?_⟩
    have hβs : βstar ≤ β := le_trans (le_max_left _ _) hβ
    have hβm : βmin ≤ β := le_trans hβstar_ge hβs
    have hβ1 : β₁ ≤ β := le_trans (le_max_right _ _) hβ
    dsimp only [lamFn, aFn]
    simp only [hβm, hβs, ↓reduceDIte, ↓reduceIte, Real.dist_eq]
    exact lt_of_le_of_lt (hβ₁ β hβm hβ1) (by linarith only [hε])
  have h2_lim : Tendsto ellFn atTop (𝓝 1) := by
    have hN_lim : Tendsto (fun β => N.eval (refA ν β) * refMu ν β * √(refP ν β)) atTop (𝓝 0) :=
      posPoly_refA_mul_mu_sqrtP_tendsto_zero N PF.hν1 PF.hν2
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨β₁, hβ₁⟩ := Filter.eventually_atTop.mp (hN_lim.eventually (Iio_mem_nhds hε))
    refine ⟨max βstar β₁, fun β hβ => ?_⟩
    have hβs : βstar ≤ β := le_trans (le_max_left _ _) hβ
    have hβm : βmin ≤ β := le_trans hβstar_ge hβs
    have hβ1 : β₁ ≤ β := le_trans (le_max_right _ _) hβ
    dsimp only [ellFn]
    simp only [hβm, ↓reduceDIte, Real.dist_eq]
    have hc4 := (hmain β hβm hβs).2.2.2.1
    exact lt_of_le_of_lt hc4 (hβ₁ β hβ1)
  have h3_lim : Tendsto (fun β => aFn β / PFn β) atTop (𝓝 0) := by
    refine haP_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop βstar] with β hβ
    dsimp only [aFn, PFn]; simp only [hβ, ↓reduceIte]
  have hk_lim := lambda2_k_limit hP_pos_all ha_pos_all h1_lim h2_lim h3_lim
  intro ε hε
  obtain ⟨β₁, hβ₁⟩ := Filter.eventually_atTop.mp (hk_lim.eventually (Metric.closedBall_mem_nhds 1 hε))
  refine ⟨max βstar β₁, le_max_left _ _, fun β hβ hβ1 => ?_⟩
  have hβs : βstar ≤ β := le_trans (le_max_left _ _) hβ1
  have h1 := hβ₁ β (le_trans (le_max_right _ _) hβ1)
  rw [Real.dist_eq] at h1
  dsimp only [lamFn, aFn, PFn, ellFn] at h1
  simp only [hβ, hβs, ↓reduceDIte, ↓reduceIte] at h1
  exact h1


/-! ### K3 Direct Consumer Specializations to `Φ.PF` -/

/-- **K3 Consumer (`fimiv7:lambda2` for `Φ.PF`, paper line 26822)**:
valid on the full `canonEpsStar` window (no smaller diffusivity window needed). -/
theorem fimiv7_lambda2_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (C : CutsData) :
    fimiv7_lambda2_final_statement Φ.PF C :=
  fimiv7_lambda2_final_of Φ.PF C
    (frozenallv4_eig_loc_final Φ)
    (prelowv4_circle_final_proved Φ C)
    (filteredprepv6_columns_final Φ C)
    (prelowv4_lambda2_asymp_final Φ)

/-- **K3 Consumer (`fimiv7:residues` for `Φ.PF`, paper line 26734)**. -/
theorem fimiv7_residues_final {ν ε : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε) (C : CutsData) :
    fimiv7_residues_final_statement Φ.PF C :=
  fimiv7_residues_final_of Φ.PF C
    (filteredprepv6_columns_final Φ C)
    (frozenallv4_eig_loc_final Φ)
    (hker.artFullVIIA hν C)

/-- **K3 Consumer (`reactbridgev5:convolution` general `k ≥ 0` for `Φ.PF`, paper line 21904)**. -/
theorem reactbridgev5_convolution_gen_final {ν ε : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε) (ρ : ℕ) (C : CutsData) :
    ThermoBlowup.Dyn.V.reactbridgev5_convolution_gen_statement Φ.PF ρ C :=
  ThermoBlowup.Dyn.V.reactbridgev5_convolution_gen_of Φ.PF ρ C (hker.burning hν C)

/-- **K3 Consumer (`reactbridgev5:convolution` `k = 2` for `Φ.PF`, paper line 21904)**. -/
theorem reactbridgev5_convolution_final {ν ε : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε) (ρ : ℕ) (C : CutsData) :
    ThermoBlowup.Dyn.V.reactbridgev5_convolution_statement'' Φ.PF ρ C :=
  ThermoBlowup.Dyn.V.reactbridgev5_convolution_of Φ.PF ρ C (hker.burning hν C)

/-- **K3 Consumer (`uc8:rawobs` for `Φ.PF`, paper line 27473)**. -/
theorem uc8_rawobs_final {ν ε : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε) (C : CutsData) :
    uc8_rawobs_statement' Φ.PF C :=
  ThermoBlowup.Dyn.VIIB.uc8_rawobs_of Φ.PF C
    (ThermoBlowup.Dyn.VIIA.fimiv7_spectral_proved Φ.PF)
    (hker.artFullVIIB hν C)

/-- **K3 Consumer (`uc8:Sj` for `Φ.PF`, paper line 27496)**. -/
theorem uc8_Sj_final {ν ε : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε) (C : CutsData) :
    uc8_Sj_statement' Φ.PF C :=
  ThermoBlowup.Dyn.VIIB.uc8_Sj_of Φ.PF C
    (ThermoBlowup.Dyn.VIIA.fimiv7_spectral_proved Φ.PF)
    (frozenallv4_five_final Φ)
    (hker.frozenKer hν C)
    (hker.artFullVIIB hν C)

end ThermoBlowup.Dyn.Final.K
