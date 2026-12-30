/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track F (File 3b): `u₀ = V_base - ϱ` prepared-norm & S7 residual core

Split out from `FinF3.lean` into three modular theorems (`u0_pieceA_bound`, `u0_pieceS_and_T_bound`,
and `u0_negl_core_of_cutsK2`) so every module compiles quickly with peak RSS well below 5.5 GiB.
-/
import ThermoBlowup.FinF2b
import ThermoBlowup.FinF3a

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.F

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.PF ThermoBlowup.Dyn.V
open ThermoBlowup.Dyn.Final.S
open ThermoBlowup.Modes
open ThermoBlowup.CentralCol
open ThermoBlowup.FrameCol
open ThermoBlowup.FastCol

/-- Gaussian moment integral `I_k = ∫₀^∞ (1 + t)^(2k) gw 1 t dt`. -/
noncomputable def gaussMoment (k : ℕ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (1 + t) ^ (2 * k) * gw 1 t

lemma gaussMoment_nonneg (k : ℕ) : 0 ≤ gaussMoment k :=
  setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (pow_nonneg (by linarith only [mem_Ioi.mp ht]) _) (gw_pos 1 t).le

/-! ### 1. Piece A (`x2Norm`) bound for `(λ_* - 𝒜_β) u₀` -/

set_option maxHeartbeats 800000 in
/-- Piece A (`L²(gw_a)`) bound for `artResPtU/V S lamStar u0u u0v`. -/
lemma u0_pieceA_bound {ν β : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β (refA ν β)} (S : FiveModeData ν β (refA ν β) wPin D)
    (C : CutsData) {a₀ P₀ P : ℝ} (ha₀0 : 0 < a₀) (hP₀1 : 1 ≤ P₀) (hP1 : 1 ≤ P)
    (ha_mono : a₀ ≤ refA ν β) (hP_mono : P₀ ≤ P)
    (ha1 : 1 ≤ refA ν β) (ha_le_P : refA ν β ≤ P)
    (hν0 : 0 < ν) (hL2 : ν⁻¹ ≤ 2)
    {lamStar : ℝ} (hlam_abs : |lamStar| ≤ 3 * refA ν β)
    {Cv NrV Np1V NM0V Nu0V NbigV : ℝ}
    (hCv1 : 1 ≤ Cv) (hNrV : 0 ≤ NrV) (hNp1V : 0 ≤ Np1V)
    (hNM0V : 0 ≤ NM0V) (hNu0V : 0 ≤ Nu0V) (hNbigV : 0 ≤ NbigV)
    (hM0_eq : NM0V = NrV + Cv)
    (hNu0_eq : Nu0V = (1 + √(gaussMoment 1) + √(gaussMoment 2) + √(gaussMoment 3) + √(gaussMoment 4)) *
      (1 + C.Xc + 1) ^ 4 * NM0V * ((Np1V + 1) ^ Nat.ceil (C.H0 + C.H + 7) + (Np1V + 1) ^ Nat.ceil (C.H0 + C.H + 12)))
    (hNbig_ge : 10 ^ 5 * (1 + √(gaussMoment 1) + √(gaussMoment 2) + √(gaussMoment 3) + √(gaussMoment 4)) *
      (1 + C.Xc + 1) ^ 4 * (1 + Cv) * (Nu0V + NM0V) ≤ NbigV)
    (hNbig_le_P0 : 16 * NbigV ≤ P₀)
    (hH1₀ : P₀ * gw a₀ 1 ≤ Np1V)
    (hPM : ProfileModesC1Poly S)
    (hE73 : ∀ x ≥ 0, 0 < profEvalE ν β x ∧ profEvalE ν β x ≤ 73 * P ^ 2 ∧
      0 ≤ profEvalE ν β x * profF ν β x ∧ profEvalE ν β x * profF ν β x ≤ 73 * P ^ 2)
    {u0u u0v VbaseV varrhoV : ℝ → ℝ}
    (hu0v_def : ∀ x, u0v x = VbaseV x - varrhoV x)
    (hu0u_poly : PolyC3Neumann u0u) (hu0v_poly : PolyC3Neumann u0v)
    (hVbV_poly : PolyC3Neumann VbaseV) (hrv_poly : PolyC3Neumann varrhoV)
    (hVbV_zXc1 : ∀ x ∈ Icc (0 : ℝ) (C.Xc + 1), VbaseV x = 0)
    (hrv_zXc : ∀ x ∈ Icc (0 : ℝ) C.Xc, varrhoV x = 0)
    (hVb_bdV : ∀ x ≥ 0, |VbaseV x| + |deriv VbaseV x| + |deriv (deriv VbaseV) x| ≤ Cv * P₀ ^ 2 * (1 + x))
    (hrho_bdV : ∀ x ≥ 0, |varrhoV x| ≤ NrV * (1 + x) ∧
      |deriv varrhoV x| + |deriv (deriv varrhoV) x| ≤ NrV * P₀ ^ 4 * (1 + x) ^ 3)
    (hgu_u_part : ∀ x ≥ 0,
      |lamStar * u0u x| + |ν * deriv (deriv u0u) x| + |refA ν β * x * deriv u0u x| +
      |refMu ν β * u0u x| + |profEvalE ν β x * u0u x| + |ν⁻¹ * profEvalE ν β x * u0u x| ≤
        230 * NM0V * P ^ 2 * P₀ ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 3)
    (hEf_u0v_hot : ∀ x ≥ 0,
      |profEvalE ν β x * (profF ν β x * u0v x)| ≤
        6 * NM0V * P ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 2)
    (hcen_u0 : ∀ x ≥ 0,
      |(S.eig .weak + refA ν β) * S.psiFn .weak u0u u0v * S.phiU .weak x| +
      |(S.eig .amp + refA ν β) * S.psiFn .amp u0u u0v * S.phiU .amp x| +
      |(S.eig .weak + refA ν β) * S.psiFn .weak u0u u0v * S.phiV .weak x| +
      |(S.eig .amp + refA ν β) * S.psiFn .amp u0u u0v * S.phiV .amp x| ≤
        Nu0V * P ^ 2 * P₀ ^ (-(C.H0 + C.H + 7)) * (1 + x)) :
    x2Norm (refA ν β) (artResPtU S lamStar u0u u0v) (artResPtV S lamStar u0u u0v) ≤
      (1 / 12) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) / √P := by
  let a := refA ν β
  have ha0 : 0 < a := by linarith only [ha1]
  have hP₀0 : 0 < P₀ := by linarith only [hP₀1]
  have hP0 : 0 < P := by linarith only [hP1]
  set I1 := gaussMoment 1
  set I2 := gaussMoment 2
  set I3 := gaussMoment 3
  set I4 := gaussMoment 4
  set Ig : ℝ := 1 + √I1 + √I2 + √I3 + √I4
  have hIg_ge1 : 1 ≤ Ig := by
    have : 0 ≤ √I1 + √I2 + √I3 + √I4 := by positivity
    dsimp only [Ig]; linarith only [this]
  set r_c : ℝ := C.H0 + C.H + 7
  set r_v : ℝ := C.H0 + C.H + 12
  have hr_c_nn : 0 ≤ r_c := by dsimp only [r_c]; linarith only [C.hH0, C.hH]
  have hr_v_nn : 0 ≤ r_v := by dsimp only [r_v]; linarith only [C.hH0, C.hH]
  set kc : ℕ := Nat.ceil r_c
  set kv : ℕ := Nat.ceil r_v
  have hXc1_sq : 2 * r_v ≤ (C.Xc + 1) ^ 2 := by
    have h1 := C.hXc_sq; have h2 := C.five_lt_Xc
    dsimp only [r_v]; nlinarith only [h1, h2]
  have hPP₀ : 1 ≤ P / P₀ := (one_le_div hP₀0).mpr hP_mono
  have hP_split : ∀ γ : ℝ, 0 ≤ γ → γ ≤ C.H + 4 →
      P ^ γ = P₀ ^ γ * (P / P₀) ^ γ ∧ (P / P₀) ^ γ ≤ (P / P₀) ^ (C.H + 4) := fun γ _ hγhi =>
    ⟨by rw [Real.div_rpow hP0.le hP₀0.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hP₀0 γ).ne'],
     Real.rpow_le_rpow_of_exponent_le hPP₀ hγhi⟩
  have hX1_4 : (1 : ℝ) ≤ (1 + C.Xc + 1) ^ 4 := one_le_pow₀ (by linarith only [C.hXc_pos])
  have hBigConst : (1 : ℝ) ≤ Ig * (1 + C.Xc + 1) ^ 4 * (1 + Cv) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hIg_ge1 hX1_4) (by linarith only [hCv1])
  have hX1Cv : (1 : ℝ) ≤ (1 + C.Xc + 1) ^ 4 * (1 + Cv) :=
    one_le_mul_of_one_le_of_one_le hX1_4 (by linarith only [hCv1])
  let gu := artResPtU S lamStar u0u u0v
  let gv := artResPtV S lamStar u0u u0v
  let gv_rV : ℝ → ℝ := fun x =>
    lamStar * varrhoV x - (deriv (deriv varrhoV) x - a * x * deriv varrhoV x +
      ν⁻¹ * profEvalE ν β x * (profF ν β x * varrhoV x))
  let gv_VbV : ℝ → ℝ := fun x =>
    lamStar * VbaseV x - (deriv (deriv VbaseV) x - a * x * deriv VbaseV x +
      ν⁻¹ * profEvalE ν β x * (profF ν β x * VbaseV x))
  let gv_rem : ℝ → ℝ := fun x => gv x - gv_VbV x + gv_rV x
  have hgv_eq : gv = fun x => gv_rem x + (gv_VbV x - gv_rV x) := funext fun x => by dsimp only [gv_rem]; ring
  have hgv_rem_eq : ∀ x, gv_rem x =
      -(ν⁻¹ * profEvalE ν β x * u0u x) +
      (S.eig .weak + a) * S.psiFn .weak u0u u0v * S.phiV .weak x +
      (S.eig .amp + a) * S.psiFn .amp u0u u0v * S.phiV .amp x := fun x => by
    have hu0v_fn : u0v = fun t => VbaseV t - varrhoV t := funext hu0v_def
    have hd1 : deriv u0v x = deriv VbaseV x - deriv varrhoV x := by
      rw [hu0v_fn]
      exact ((hVbV_poly.contDiff.differentiable (by norm_num) x).hasDerivAt.fun_sub
        (hrv_poly.contDiff.differentiable (by norm_num) x).hasDerivAt).deriv
    have hd2 : deriv (deriv u0v) x = deriv (deriv VbaseV) x - deriv (deriv varrhoV) x := by
      have hfun : deriv u0v = fun t => deriv VbaseV t - deriv varrhoV t := funext fun t => by
        rw [hu0v_fn]
        exact ((hVbV_poly.contDiff.differentiable (by norm_num) t).hasDerivAt.fun_sub
          (hrv_poly.contDiff.differentiable (by norm_num) t).hasDerivAt).deriv
      rw [hfun]
      exact ((hVbV_poly.contDiff1.differentiable one_ne_zero x).hasDerivAt.fun_sub
        (hrv_poly.contDiff1.differentiable one_ne_zero x).hasDerivAt).deriv
    dsimp only [gv_rem, gv, gv_VbV, gv_rV, artResPtV, linOpPtV]
    rw [hd1, hd2, hu0v_def x]; ring
  -- Continuity of `gu, gv_rem, gv_VbV, gv_rV`
  have hgu_cont : Continuous gu := by
    have h1 : ContDiff ℝ 1 gu := by
      unfold gu artResPtU linOpPtU
      exact (((contDiff_const.mul (hu0u_poly.contDiff.of_le (by norm_num))).sub
        ((((contDiff_const.mul hu0u_poly.contDiff_deriv2).sub
          ((contDiff_const.mul contDiff_id).mul hu0u_poly.contDiff1)).add
          (contDiff_const.mul (hu0u_poly.contDiff.of_le (by norm_num)))).sub
          (hPM.hE_cd.mul ((hu0u_poly.contDiff.of_le (by norm_num)).add
            (hPM.hf_cd.mul (hu0v_poly.contDiff.of_le (by norm_num))))))).add
        (contDiff_const.mul (hPM.hphi_cd .weak (by simp [centralModes])).1)).add
        (contDiff_const.mul (hPM.hphi_cd .amp (by simp [centralModes])).1)
    exact h1.continuous
  have hgv_rem_cont : Continuous gv_rem := by
    rw [show gv_rem = _ from funext hgv_rem_eq]
    exact ((((contDiff_const.mul hPM.hE_cd).mul (hu0u_poly.contDiff.of_le (by norm_num))).neg).add
      (contDiff_const.mul (hPM.hphi_cd .weak (by simp [centralModes])).2)).add
      (contDiff_const.mul (hPM.hphi_cd .amp (by simp [centralModes])).2) |>.continuous
  have hgv_VbV_cont : Continuous gv_VbV := by
    unfold gv_VbV
    exact (contDiff_const.mul (hVbV_poly.contDiff.of_le (by norm_num))).sub
      ((hVbV_poly.contDiff_deriv2.sub ((contDiff_const.mul contDiff_id).mul hVbV_poly.contDiff1)).add
        ((contDiff_const.mul hPM.hE_cd).mul (hPM.hf_cd.mul (hVbV_poly.contDiff.of_le (by norm_num))))) |>.continuous
  have hgv_rV_cont : Continuous gv_rV := by
    unfold gv_rV
    exact (contDiff_const.mul (hrv_poly.contDiff.of_le (by norm_num))).sub
      ((hrv_poly.contDiff_deriv2.sub ((contDiff_const.mul contDiff_id).mul hrv_poly.contDiff1)).add
        ((contDiff_const.mul hPM.hE_cd).mul (hPM.hf_cd.mul (hrv_poly.contDiff.of_le (by norm_num))))) |>.continuous
  -- Pointwise bounds on `(gu, gv_rem)`, `gv_VbV`, `gv_rV`
  have hb_rem : ∀ x ≥ 0, |gu x| + |gv_rem x| ≤
      (236 * NM0V + Nu0V) * P ^ 2 * P₀ ^ (-r_c) * (1 + x) ^ 3 := by
    intro x hx
    have h1 := hgu_u_part x hx
    have h2 := hEf_u0v_hot x hx
    have h3 := hcen_u0 x hx
    have h1x : 1 + x ≤ (1 + x) ^ 3 := le_self_pow₀ (by linarith only [hx]) (by norm_num)
    have h1x2 : (1 + x) ^ 2 ≤ (1 + x) ^ 3 := pow_le_pow_right₀ (by linarith only [hx]) (by norm_num)
    have hP_le1 : P₀ ^ (-(C.H0 + C.H + 10)) ≤ P₀ ^ (-r_c) :=
      Real.rpow_le_rpow_of_exponent_le hP₀1 (by dsimp only [r_c]; linarith)
    have hP_le2 : P ^ (-(C.H0 + C.H + 10)) ≤ P ^ 2 * P₀ ^ (-r_c) := by
      have hle1 : P ^ (-(C.H0 + C.H + 10)) ≤ P₀ ^ (-(C.H0 + C.H + 10)) :=
        Real.rpow_le_rpow_of_nonpos hP₀0 hP_mono (by linarith only [C.hH0, C.hH])
      exact (hle1.trans hP_le1).trans (le_mul_of_one_le_left (Real.rpow_nonneg hP₀0.le _) (one_le_pow₀ hP1))
    have hgu_tri : |gu x| ≤
        |lamStar * u0u x| + |ν * deriv (deriv u0u) x| + |a * x * deriv u0u x| +
        |refMu ν β * u0u x| + |profEvalE ν β x * u0u x| +
        |profEvalE ν β x * (profF ν β x * u0v x)| +
        |(S.eig .weak + a) * S.psiFn .weak u0u u0v * S.phiU .weak x| +
        |(S.eig .amp + a) * S.psiFn .amp u0u u0v * S.phiU .amp x| := by
      unfold gu artResPtU linOpPtU
      have ha1 := abs_add_le (lamStar * u0u x -
        (ν * deriv (deriv u0u) x - a * x * deriv u0u x + refMu ν β * u0u x -
          profEvalE ν β x * (u0u x + profF ν β x * u0v x)) +
        (S.eig .weak + a) * S.psiFn .weak u0u u0v * S.phiU .weak x)
        ((S.eig .amp + a) * S.psiFn .amp u0u u0v * S.phiU .amp x)
      have ha2 := abs_add_le (lamStar * u0u x -
        (ν * deriv (deriv u0u) x - a * x * deriv u0u x + refMu ν β * u0u x -
          profEvalE ν β x * (u0u x + profF ν β x * u0v x)))
        ((S.eig .weak + a) * S.psiFn .weak u0u u0v * S.phiU .weak x)
      have ha3 := abs_sub (lamStar * u0u x)
        (ν * deriv (deriv u0u) x - a * x * deriv u0u x + refMu ν β * u0u x -
          profEvalE ν β x * (u0u x + profF ν β x * u0v x))
      have ha4 := abs_sub (ν * deriv (deriv u0u) x - a * x * deriv u0u x + refMu ν β * u0u x)
        (profEvalE ν β x * (u0u x + profF ν β x * u0v x))
      have ha5 := abs_add_le (ν * deriv (deriv u0u) x - a * x * deriv u0u x) (refMu ν β * u0u x)
      have ha6 := abs_sub (ν * deriv (deriv u0u) x) (a * x * deriv u0u x)
      have ha7 : |profEvalE ν β x * (u0u x + profF ν β x * u0v x)| ≤
          |profEvalE ν β x * u0u x| + |profEvalE ν β x * (profF ν β x * u0v x)| := by
        rw [mul_add]; exact abs_add_le _ _
      linarith only [ha1, ha2, ha3, ha4, ha5, ha6, ha7]
    have hgr_tri : |gv_rem x| ≤
        |ν⁻¹ * profEvalE ν β x * u0u x| +
        |(S.eig .weak + a) * S.psiFn .weak u0u u0v * S.phiV .weak x| +
        |(S.eig .amp + a) * S.psiFn .amp u0u u0v * S.phiV .amp x| := by
      rw [hgv_rem_eq x]
      have ha1 := abs_add_le (-(ν⁻¹ * profEvalE ν β x * u0u x) +
        (S.eig .weak + a) * S.psiFn .weak u0u u0v * S.phiV .weak x)
        ((S.eig .amp + a) * S.psiFn .amp u0u u0v * S.phiV .amp x)
      have ha2 := abs_add_le (-(ν⁻¹ * profEvalE ν β x * u0u x))
        ((S.eig .weak + a) * S.psiFn .weak u0u u0v * S.phiV .weak x)
      rw [abs_neg] at ha2; linarith only [ha1, ha2]
    have h1' : 230 * NM0V * P ^ 2 * P₀ ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 3 ≤
        230 * NM0V * P ^ 2 * P₀ ^ (-r_c) * (1 + x) ^ 3 := by gcongr
    have h2' : 6 * NM0V * P ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 2 ≤
        6 * NM0V * P ^ 2 * P₀ ^ (-r_c) * (1 + x) ^ 3 := by
      calc 6 * NM0V * P ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 2
          ≤ 6 * NM0V * (P ^ 2 * P₀ ^ (-r_c)) * (1 + x) ^ 3 := by gcongr
        _ = _ := by ring
    have h3' : Nu0V * P ^ 2 * P₀ ^ (-r_c) * (1 + x) ≤
        Nu0V * P ^ 2 * P₀ ^ (-r_c) * (1 + x) ^ 3 := by gcongr
    linarith only [hgu_tri, hgr_tri, h1, h1', h2, h2', h3, h3']
  have hb_VbV : ∀ x ≥ 0, |gv_VbV x| ≤ 151 * Cv * P ^ 2 * P₀ ^ 2 * (1 + x) ^ 2 := by
    intro x hx
    have hvb := hVb_bdV x hx
    have hE := hE73 x hx
    have h1x : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [hx]
    have hP12 : P ≤ P ^ 2 := le_self_pow₀ hP1 (by norm_num)
    have h1P2 : (1 : ℝ) ≤ P ^ 2 := one_le_pow₀ hP1
    have h0 : |VbaseV x| ≤ Cv * P₀ ^ 2 * (1 + x) := by linarith only [hvb, abs_nonneg (deriv VbaseV x), abs_nonneg (deriv (deriv VbaseV) x)]
    have h1 : |deriv VbaseV x| ≤ Cv * P₀ ^ 2 * (1 + x) := by linarith only [hvb, abs_nonneg (VbaseV x), abs_nonneg (deriv (deriv VbaseV) x)]
    have h2 : |deriv (deriv VbaseV) x| ≤ Cv * P₀ ^ 2 * (1 + x) := by linarith only [hvb, abs_nonneg (VbaseV x), abs_nonneg (deriv VbaseV x)]
    have ht1 : |lamStar * VbaseV x| ≤ 3 * Cv * P ^ 2 * P₀ ^ 2 * (1 + x) ^ 2 := by
      rw [abs_mul]
      calc |lamStar| * |VbaseV x| ≤ (3 * P ^ 2) * (Cv * P₀ ^ 2 * (1 + x)) :=
            mul_le_mul (hlam_abs.trans (by nlinarith only [ha_le_P, hP12])) h0 (abs_nonneg _) (by positivity)
        _ = 3 * Cv * P ^ 2 * P₀ ^ 2 * (1 + x) := by ring
        _ ≤ 3 * Cv * P ^ 2 * P₀ ^ 2 * (1 + x) ^ 2 := by gcongr
    have ht2 : |deriv (deriv VbaseV) x| ≤ Cv * P ^ 2 * P₀ ^ 2 * (1 + x) ^ 2 := by
      calc |deriv (deriv VbaseV) x| ≤ Cv * 1 * P₀ ^ 2 * (1 + x) := by rw [mul_one]; exact h2
        _ ≤ Cv * P ^ 2 * P₀ ^ 2 * (1 + x) ^ 2 := by gcongr
    have ht3 : |a * x * deriv VbaseV x| ≤ Cv * P ^ 2 * P₀ ^ 2 * (1 + x) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos ha0, abs_of_nonneg hx]
      calc a * x * |deriv VbaseV x| ≤ (P ^ 2 * (1 + x)) * (Cv * P₀ ^ 2 * (1 + x)) :=
            mul_le_mul (mul_le_mul (ha_le_P.trans hP12) (by linarith only [hx]) hx (by positivity)) h1 (abs_nonneg _) (by positivity)
        _ = Cv * P ^ 2 * P₀ ^ 2 * (1 + x) ^ 2 := by ring
    have ht4 : |ν⁻¹ * profEvalE ν β x * (profF ν β x * VbaseV x)| ≤ 146 * Cv * P ^ 2 * P₀ ^ 2 * (1 + x) ^ 2 := by
      rw [show ν⁻¹ * profEvalE ν β x * (profF ν β x * VbaseV x) =
          ν⁻¹ * (profEvalE ν β x * profF ν β x) * VbaseV x by ring,
        abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_nonneg hE.2.2.1]
      calc ν⁻¹ * (profEvalE ν β x * profF ν β x) * |VbaseV x|
          ≤ (146 * P ^ 2) * (Cv * P₀ ^ 2 * (1 + x)) :=
            mul_le_mul (by nlinarith only [hL2, hE.2.2.2, hE.2.2.1]) h0 (abs_nonneg _) (by positivity)
        _ = 146 * Cv * P ^ 2 * P₀ ^ 2 * (1 + x) := by ring
        _ ≤ 146 * Cv * P ^ 2 * P₀ ^ 2 * (1 + x) ^ 2 := by gcongr
    unfold gv_VbV
    have htri := (abs_sub (lamStar * VbaseV x)
      (deriv (deriv VbaseV) x - a * x * deriv VbaseV x + ν⁻¹ * profEvalE ν β x * (profF ν β x * VbaseV x))).trans
      (add_le_add le_rfl ((abs_add_le (deriv (deriv VbaseV) x - a * x * deriv VbaseV x)
        (ν⁻¹ * profEvalE ν β x * (profF ν β x * VbaseV x))).trans (add_le_add (abs_sub _ _) le_rfl)))
    linarith only [htri, ht1, ht2, ht3, ht4]
  have hb_rV : ∀ x ≥ 0, |gv_rV x| ≤ 151 * NrV * (P * P₀ ^ 4 + P ^ 2) * (1 + x) ^ 4 := by
    intro x hx
    have hrh0 := (hrho_bdV x hx).1
    have hrh12 := (hrho_bdV x hx).2
    have hE := hE73 x hx
    have h1x : 1 + x ≤ (1 + x) ^ 4 := le_self_pow₀ (by linarith only [hx]) (by norm_num)
    have h1x3 : (1 + x) ^ 3 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ (by linarith only [hx]) (by norm_num)
    have hP12 : P ≤ P ^ 2 := le_self_pow₀ hP1 (by norm_num)
    have hd1 : |deriv varrhoV x| ≤ NrV * P₀ ^ 4 * (1 + x) ^ 3 := by linarith only [hrh12, abs_nonneg (deriv (deriv varrhoV) x)]
    have hd2 : |deriv (deriv varrhoV) x| ≤ NrV * P₀ ^ 4 * (1 + x) ^ 3 := by linarith only [hrh12, abs_nonneg (deriv varrhoV x)]
    have ht1 : |lamStar * varrhoV x| ≤ 3 * NrV * P ^ 2 * (1 + x) ^ 4 := by
      rw [abs_mul]
      calc |lamStar| * |varrhoV x| ≤ (3 * P ^ 2) * (NrV * (1 + x)) :=
            mul_le_mul (hlam_abs.trans (by nlinarith only [ha_le_P, hP12])) hrh0 (abs_nonneg _) (by positivity)
        _ = 3 * NrV * P ^ 2 * (1 + x) := by ring
        _ ≤ 3 * NrV * P ^ 2 * (1 + x) ^ 4 := by gcongr
    have ht2 : |deriv (deriv varrhoV) x| ≤ NrV * (P * P₀ ^ 4) * (1 + x) ^ 4 := by
      calc |deriv (deriv varrhoV) x| ≤ NrV * (1 * P₀ ^ 4) * (1 + x) ^ 3 := by rw [one_mul]; exact hd2
        _ ≤ NrV * (P * P₀ ^ 4) * (1 + x) ^ 4 := by gcongr
    have ht3 : |a * x * deriv varrhoV x| ≤ NrV * (P * P₀ ^ 4) * (1 + x) ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos ha0, abs_of_nonneg hx]
      calc a * x * |deriv varrhoV x| ≤ (P * (1 + x)) * (NrV * P₀ ^ 4 * (1 + x) ^ 3) :=
            mul_le_mul (mul_le_mul ha_le_P (by linarith only [hx]) hx hP0.le) hd1 (abs_nonneg _) (by positivity)
        _ = NrV * (P * P₀ ^ 4) * (1 + x) ^ 4 := by ring
    have ht4 : |ν⁻¹ * profEvalE ν β x * (profF ν β x * varrhoV x)| ≤ 146 * NrV * P ^ 2 * (1 + x) ^ 4 := by
      rw [show ν⁻¹ * profEvalE ν β x * (profF ν β x * varrhoV x) =
          ν⁻¹ * (profEvalE ν β x * profF ν β x) * varrhoV x by ring,
        abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_nonneg hE.2.2.1]
      calc ν⁻¹ * (profEvalE ν β x * profF ν β x) * |varrhoV x|
          ≤ (146 * P ^ 2) * (NrV * (1 + x)) :=
            mul_le_mul (by nlinarith only [hL2, hE.2.2.2, hE.2.2.1]) hrh0 (abs_nonneg _) (by positivity)
        _ = 146 * NrV * P ^ 2 * (1 + x) := by ring
        _ ≤ 146 * NrV * P ^ 2 * (1 + x) ^ 4 := by gcongr
    unfold gv_rV
    have htri := (abs_sub (lamStar * varrhoV x)
      (deriv (deriv varrhoV) x - a * x * deriv varrhoV x + ν⁻¹ * profEvalE ν β x * (profF ν β x * varrhoV x))).trans
      (add_le_add le_rfl ((abs_add_le (deriv (deriv varrhoV) x - a * x * deriv varrhoV x)
        (ν⁻¹ * profEvalE ν β x * (profF ν β x * varrhoV x))).trans (add_le_add (abs_sub _ _) le_rfl)))
    have hnn1 : 0 ≤ NrV * (P * P₀ ^ 4) * (1 + x) ^ 4 := by positivity
    have hnn2 : 0 ≤ NrV * P ^ 2 * (1 + x) ^ 4 := by positivity
    linarith only [htri, ht1, ht2, ht3, ht4, hnn1, hnn2]
  -- Vanishing of `gv_VbV` on `(0, C.Xc + 1)` and `gv_rV` on `(0, C.Xc)`
  have hVbV_z : ∀ x ∈ Ioo (0 : ℝ) (C.Xc + 1), gv_VbV x = 0 := fun x hx => by
    have hev : VbaseV =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using hVbV_zXc1 t ⟨ht.1.le, ht.2.le⟩
    have hd1 : deriv VbaseV =ᶠ[𝓝 x] fun _ => (0 : ℝ) := hev.deriv.mono fun t ht => by rw [ht, deriv_const]
    dsimp only [gv_VbV]
    rw [hev.self_of_nhds, hd1.self_of_nhds, hd1.deriv_eq, deriv_const]; simp
  have hrV_z : ∀ x ∈ Ioo (0 : ℝ) C.Xc, gv_rV x = 0 := fun x hx => by
    have hev : varrhoV =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using hrv_zXc t ⟨ht.1.le, ht.2.le⟩
    have hd1 : deriv varrhoV =ᶠ[𝓝 x] fun _ => (0 : ℝ) := hev.deriv.mono fun t ht => by rw [ht, deriv_const]
    dsimp only [gv_rV]
    rw [hev.self_of_nhds, hd1.self_of_nhds, hd1.deriv_eq, deriv_const]; simp
  -- Triangle inequality for `x2Norm a gu gv`
  have hpg_u : ∃ C k, ∀ x ≥ 0, |gu x| ≤ C * (1 + x) ^ k :=
    ⟨(236 * NM0V + Nu0V) * P ^ 2 * P₀ ^ (-r_c), 3,
      fun x hx => by linarith only [hb_rem x hx, abs_nonneg (gv_rem x)]⟩
  have hpg_rem : ∃ C k, ∀ x ≥ 0, |gv_rem x| ≤ C * (1 + x) ^ k :=
    ⟨(236 * NM0V + Nu0V) * P ^ 2 * P₀ ^ (-r_c), 3,
      fun x hx => by linarith only [hb_rem x hx, abs_nonneg (gu x)]⟩
  have hpg_VbV : ∃ C k, ∀ x ≥ 0, |gv_VbV x| ≤ C * (1 + x) ^ k := ⟨_, 2, hb_VbV⟩
  have hpg_rV : ∃ C k, ∀ x ≥ 0, |gv_rV x| ≤ C * (1 + x) ^ k := ⟨_, 4, hb_rV⟩
  have hx2_split : x2Norm a gu gv ≤
      x2Norm a gu gv_rem + x2Norm a (fun _ => 0) gv_VbV + x2Norm a (fun _ => 0) gv_rV := by
    have h1 : x2Norm a gu gv ≤ x2Norm a gu gv_rem + x2Norm a (fun _ => 0) (fun x => gv_VbV x - gv_rV x) := by
      have h := x2Norm_add_le (a := a) (u₁ := gu) (v₁ := gv_rem)
        (u₂ := fun _ => 0) (v₂ := fun x => gv_VbV x - gv_rV x)
        (integrableOn_sq_gw_of_poly ha0 hgu_cont.continuousOn hgv_rem_cont.continuousOn hpg_u hpg_rem)
        (integrableOn_sq_gw_of_poly ha0 continuousOn_const (hgv_VbV_cont.sub hgv_rV_cont).continuousOn
          ⟨0, 0, fun _ _ => by simp⟩ (poly_sub hpg_VbV hpg_rV))
        (integrableOn_cross_gw_of_poly ha0 hgu_cont.continuousOn hgv_rem_cont.continuousOn
          continuousOn_const (hgv_VbV_cont.sub hgv_rV_cont).continuousOn
          hpg_u hpg_rem ⟨0, 0, fun _ _ => by simp⟩ (poly_sub hpg_VbV hpg_rV))
      have heq1 : (fun x => gu x + 0) = gu := funext fun _ => add_zero _
      rw [heq1, ← hgv_eq] at h; exact h
    have h2 : x2Norm a (fun _ => 0) (fun x => gv_VbV x - gv_rV x) ≤
        x2Norm a (fun _ => 0) gv_VbV + x2Norm a (fun _ => 0) gv_rV := by
      have h := x2Norm_add_le (a := a) (u₁ := fun _ => 0) (v₁ := gv_VbV)
        (u₂ := fun _ => 0) (v₂ := fun x => (-1) * gv_rV x)
        (integrableOn_sq_gw_of_poly ha0 continuousOn_const hgv_VbV_cont.continuousOn ⟨0, 0, fun _ _ => by simp⟩ hpg_VbV)
        (integrableOn_sq_gw_of_poly ha0 continuousOn_const (continuous_const.mul hgv_rV_cont).continuousOn
          ⟨0, 0, fun _ _ => by simp⟩ (poly_const_mul (-1) hpg_rV))
        (integrableOn_cross_gw_of_poly ha0 continuousOn_const hgv_VbV_cont.continuousOn
          continuousOn_const (continuous_const.mul hgv_rV_cont).continuousOn
          ⟨0, 0, fun _ _ => by simp⟩ hpg_VbV ⟨0, 0, fun _ _ => by simp⟩ (poly_const_mul (-1) hpg_rV))
      have heq1 : (fun _ : ℝ => (0 : ℝ) + 0) = fun _ : ℝ => (0 : ℝ) := funext fun _ => add_zero 0
      have heq2 : (fun x => gv_VbV x + (-1) * gv_rV x) = fun x => gv_VbV x - gv_rV x := funext fun _ => by ring
      have hsc : x2Norm a (fun _ => 0) (fun x => (-1) * gv_rV x) = x2Norm a (fun _ => 0) gv_rV := by
        have := x2Norm_const_mul a (-1) (fun _ => 0) gv_rV
        simp only [mul_zero, abs_neg, abs_one, one_mul] at this; exact this
      rw [heq1, heq2, hsc] at h; exact h
    linarith only [h1, h2]
  -- Bound each of the 3 `x2Norm` pieces and multiply by `√P`
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hP0)]
  have hP2_eq : P ^ 2 * √P = P₀ ^ (5 / 2 : ℝ) * (P / P₀) ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_two P, Real.sqrt_eq_rpow, ← Real.rpow_add hP0]
    convert (hP_split (5 / 2) (by norm_num) (by linarith only [C.hH])).1 using 2; norm_num
  have hP25_rat : (P / P₀) ^ (5 / 2 : ℝ) ≤ (P / P₀) ^ (C.H + 4) :=
    (hP_split (5 / 2) (by norm_num) (by linarith only [C.hH])).2
  have hP15_eq : P * √P = P₀ ^ (3 / 2 : ℝ) * (P / P₀) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hP0.le (by norm_num)]
    convert (hP_split (3 / 2) (by norm_num) (by linarith only [C.hH])).1 using 2; norm_num
  have hP15_rat : (P / P₀) ^ (3 / 2 : ℝ) ≤ (P / P₀) ^ (C.H + 4) :=
    (hP_split (3 / 2) (by norm_num) (by linarith only [C.hH])).2
  -- Piece A1: `x2Norm a gu gv_rem * √P`
  have hA1 : x2Norm a gu gv_rem * √P ≤ (1 / 36) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by
    have h := x2Norm_tail_poly_le (a := a) (X₀ := 0)
      (M := (236 * NM0V + Nu0V) * P ^ 2 * P₀ ^ (-r_c)) 3 ha1 le_rfl (by positivity)
      hgu_cont.continuousOn hgv_rem_cont.continuousOn
      (fun x hx => by exfalso; linarith only [hx.1, hx.2]) hb_rem
    have hgw0 : gw a 0 = 1 := by unfold gw; simp
    rw [hgw0, Real.sqrt_one, mul_one, add_zero, one_pow, mul_one] at h
    have hP_exp : P₀ ^ (-r_c) * P₀ ^ (5 / 2 : ℝ) ≤ P₀ ^ (-1 : ℝ) * P₀ ^ (-C.H0) := by
      rw [← Real.rpow_add hP₀0, ← Real.rpow_add hP₀0]
      exact Real.rpow_le_rpow_of_exponent_le hP₀1 (by dsimp only [r_c]; linarith only [C.hH])
    have hC_le : (236 * NM0V + Nu0V) * √I3 ≤ (1 / 36) * P₀ := by
      have hI3_Ig : √I3 ≤ Ig := by dsimp only [Ig]; linarith only [Real.sqrt_nonneg I1, Real.sqrt_nonneg I2, Real.sqrt_nonneg I4]
      have h1 : (236 * NM0V + Nu0V) * √I3 ≤ 236 * Ig * (Nu0V + NM0V) := by
        have hI3n := Real.sqrt_nonneg I3
        nlinarith only [hI3_Ig, hI3n, hNM0V, hNu0V]
      have h2a : 36 * 236 * Ig ≤ 10 ^ 5 * Ig * (1 + C.Xc + 1) ^ 4 * (1 + Cv) := by nlinarith only [hIg_ge1, hX1Cv]
      have h2' : 36 * (236 * Ig * (Nu0V + NM0V)) ≤ NbigV := by
        have hsum_nn : 0 ≤ Nu0V + NM0V := add_nonneg hNu0V hNM0V
        exact (mul_le_mul_of_nonneg_right h2a hsum_nn).trans' (by linarith only) |>.trans hNbig_ge
      linarith only [h1, h2', hNbig_le_P0, hNbigV]
    calc x2Norm a gu gv_rem * √P
        ≤ ((236 * NM0V + Nu0V) * P ^ 2 * P₀ ^ (-r_c) * √I3) * √P :=
          mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg P)
      _ = ((236 * NM0V + Nu0V) * √I3) * P₀ ^ (-r_c) * (P ^ 2 * √P) := by ring
      _ = ((236 * NM0V + Nu0V) * √I3) * (P₀ ^ (-r_c) * P₀ ^ (5 / 2 : ℝ)) * (P / P₀) ^ (5 / 2 : ℝ) := by
          rw [hP2_eq]; ring
      _ ≤ ((1 / 36) * P₀) * (P₀ ^ (-1 : ℝ) * P₀ ^ (-C.H0)) * (P / P₀) ^ (C.H + 4) := by gcongr
      _ = (1 / 36) * (P₀ * P₀ ^ (-1 : ℝ)) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by ring
      _ = (1 / 36) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by
          rw [Real.rpow_neg_one, mul_inv_cancel₀ hP₀0.ne', mul_one]
  -- Piece A2: `x2Norm a 0 gv_VbV * √P`
  have hA2 : x2Norm a (fun _ => 0) gv_VbV * √P ≤ (1 / 36) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by
    have h := x2Norm_tail_poly_le (a := a) (X₀ := C.Xc + 1) (M := 151 * Cv * P ^ 2 * P₀ ^ 2) 2 ha1
      (by linarith only [C.hXc_pos]) (by positivity) continuousOn_const hgv_VbV_cont.continuousOn
      (fun x hx => ⟨rfl, hVbV_z x hx⟩)
      (fun x hx => by rw [abs_zero, zero_add]; exact hb_VbV x (by linarith only [hx, C.hXc_pos]))
    have hgw := sqrt_gw_le_rpow_of_H1 (X₀ := C.Xc + 1) ha₀0 ha_mono hP₀0 hNp1V hH1₀ hr_v_nn hXc1_sq
    have hP_exp : P₀ ^ 2 * P₀ ^ (-r_v) * P₀ ^ (5 / 2 : ℝ) ≤ P₀ ^ (-1 : ℝ) * P₀ ^ (-C.H0) := by
      rw [← Real.rpow_two P₀, ← Real.rpow_add hP₀0, ← Real.rpow_add hP₀0, ← Real.rpow_add hP₀0]
      exact Real.rpow_le_rpow_of_exponent_le hP₀1 (by dsimp only [r_v]; linarith only [C.hH])
    have hC_le : 151 * Cv * (1 + (C.Xc + 1)) ^ 2 * √I2 * (Np1V + 1) ^ kv ≤ (1 / 36) * P₀ := by
      have h1 : 151 * Cv * (1 + (C.Xc + 1)) ^ 2 * √I2 * (Np1V + 1) ^ kv ≤ 151 * Nu0V := by
        have hI2_Ig : √I2 ≤ Ig := by dsimp only [Ig]; linarith only [Real.sqrt_nonneg I1, Real.sqrt_nonneg I3, Real.sqrt_nonneg I4]
        have hX24 : (1 + (C.Xc + 1)) ^ 2 ≤ (1 + C.Xc + 1) ^ 4 := by
          have hEq : 1 + (C.Xc + 1) = 1 + C.Xc + 1 := by ring
          rw [hEq]; exact pow_le_pow_right₀ (by linarith only [C.hXc_pos]) (by norm_num)
        have hCv_M0 : Cv ≤ NM0V := by linarith only [hM0_eq, hNrV]
        have hkv_le : (Np1V + 1) ^ kv ≤ (Np1V + 1) ^ kc + (Np1V + 1) ^ kv := by
          linarith only [pow_nonneg (by linarith only [hNp1V] : 0 ≤ Np1V + 1) kc]
        rw [hNu0_eq]
        calc 151 * Cv * (1 + (C.Xc + 1)) ^ 2 * √I2 * (Np1V + 1) ^ kv
            = 151 * (√I2 * (1 + (C.Xc + 1)) ^ 2 * Cv * (Np1V + 1) ^ kv) := by ring
          _ ≤ 151 * (Ig * (1 + C.Xc + 1) ^ 4 * NM0V * ((Np1V + 1) ^ kc + (Np1V + 1) ^ kv)) := by
              have := C.hXc_pos; gcongr
      have h2a : (36 * 151 : ℝ) ≤ 10 ^ 5 * Ig * (1 + C.Xc + 1) ^ 4 * (1 + Cv) := by linarith only [hBigConst]
      have h2 : 36 * (151 * Nu0V) ≤ NbigV := by
        have h2c : Nu0V ≤ Nu0V + NM0V := by linarith only [hNM0V]
        calc 36 * (151 * Nu0V) = (36 * 151) * Nu0V := by ring
          _ ≤ (10 ^ 5 * Ig * (1 + C.Xc + 1) ^ 4 * (1 + Cv)) * (Nu0V + NM0V) := by
              have : 0 ≤ Nu0V + NM0V := add_nonneg hNu0V hNM0V; gcongr
          _ ≤ NbigV := hNbig_ge
      linarith only [h1, h2, hNbig_le_P0, hNbigV]
    calc x2Norm a (fun _ => 0) gv_VbV * √P
        ≤ (151 * Cv * P ^ 2 * P₀ ^ 2 * (1 + (C.Xc + 1)) ^ 2 * √I2 * √(gw a (C.Xc + 1))) * √P :=
          mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg P)
      _ ≤ (151 * Cv * P ^ 2 * P₀ ^ 2 * (1 + (C.Xc + 1)) ^ 2 * √I2 * ((Np1V + 1) ^ kv * P₀ ^ (-r_v))) * √P := by
          have := C.hXc_pos; gcongr
      _ = (151 * Cv * (1 + (C.Xc + 1)) ^ 2 * √I2 * (Np1V + 1) ^ kv) *
            (P₀ ^ 2 * P₀ ^ (-r_v)) * (P ^ 2 * √P) := by ring
      _ = (151 * Cv * (1 + (C.Xc + 1)) ^ 2 * √I2 * (Np1V + 1) ^ kv) *
            (P₀ ^ 2 * P₀ ^ (-r_v) * P₀ ^ (5 / 2 : ℝ)) * (P / P₀) ^ (5 / 2 : ℝ) := by rw [hP2_eq]; ring
      _ ≤ ((1 / 36) * P₀) * (P₀ ^ (-1 : ℝ) * P₀ ^ (-C.H0)) * (P / P₀) ^ (C.H + 4) := by
          have := C.hXc_pos; gcongr
      _ = (1 / 36) * (P₀ * P₀ ^ (-1 : ℝ)) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by ring
      _ = (1 / 36) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by
          rw [Real.rpow_neg_one, mul_inv_cancel₀ hP₀0.ne', mul_one]
  -- Piece A3: `x2Norm a 0 gv_rV * √P`
  have hA3 : x2Norm a (fun _ => 0) gv_rV * √P ≤ (1 / 36) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by
    have h := x2Norm_tail_poly_le (a := a) (X₀ := C.Xc)
      (M := 151 * NrV * (P * P₀ ^ 4 + P ^ 2)) 4 ha1 C.hXc_pos.le (by positivity)
      continuousOn_const hgv_rV_cont.continuousOn
      (fun x hx => ⟨rfl, hrV_z x hx⟩)
      (fun x hx => by rw [abs_zero, zero_add]; exact hb_rV x (C.hXc_pos.le.trans hx))
    have hgw := sqrt_gw_le_rpow_of_H1 (X₀ := C.Xc) ha₀0 ha_mono hP₀0 hNp1V hH1₀ hr_c_nn
      (by dsimp only [r_c]; linarith only [C.hXc_sq])
    have hPP : (P * P₀ ^ 4 + P ^ 2) * √P * P₀ ^ (-r_c) ≤ 2 * P₀ ^ (-1 : ℝ) * P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4) := by
      have ht1 : (P * P₀ ^ 4) * √P * P₀ ^ (-r_c) ≤ P₀ ^ (-1 : ℝ) * P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4) := by
        have he1 : P₀ ^ 4 * P₀ ^ (3 / 2 : ℝ) * P₀ ^ (-r_c) ≤ P₀ ^ (-1 : ℝ) * P₀ ^ (-C.H0) := by
          rw [← Real.rpow_natCast P₀ 4, ← Real.rpow_add hP₀0, ← Real.rpow_add hP₀0, ← Real.rpow_add hP₀0]
          exact Real.rpow_le_rpow_of_exponent_le hP₀1 (by dsimp only [r_c]; norm_num; linarith only [C.hH])
        calc (P * P₀ ^ 4) * √P * P₀ ^ (-r_c) = (P * √P) * (P₀ ^ 4 * P₀ ^ (-r_c)) := by ring
          _ = (P₀ ^ 4 * P₀ ^ (3 / 2 : ℝ) * P₀ ^ (-r_c)) * (P / P₀) ^ (3 / 2 : ℝ) := by rw [hP15_eq]; ring
          _ ≤ (P₀ ^ (-1 : ℝ) * P₀ ^ (-C.H0)) * (P / P₀) ^ (C.H + 4) := by gcongr
      have ht2 : P ^ 2 * √P * P₀ ^ (-r_c) ≤ P₀ ^ (-1 : ℝ) * P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4) := by
        have he2 : P₀ ^ (5 / 2 : ℝ) * P₀ ^ (-r_c) ≤ P₀ ^ (-1 : ℝ) * P₀ ^ (-C.H0) := by
          rw [← Real.rpow_add hP₀0, ← Real.rpow_add hP₀0]
          exact Real.rpow_le_rpow_of_exponent_le hP₀1 (by dsimp only [r_c]; linarith only [C.hH])
        calc P ^ 2 * √P * P₀ ^ (-r_c) = (P₀ ^ (5 / 2 : ℝ) * P₀ ^ (-r_c)) * (P / P₀) ^ (5 / 2 : ℝ) := by rw [hP2_eq]; ring
          _ ≤ (P₀ ^ (-1 : ℝ) * P₀ ^ (-C.H0)) * (P / P₀) ^ (C.H + 4) := by gcongr
      linarith only [ht1, ht2]
    have hC_le : 302 * NrV * (1 + C.Xc) ^ 4 * √I4 * (Np1V + 1) ^ kc ≤ (1 / 36) * P₀ := by
      have h1 : 302 * NrV * (1 + C.Xc) ^ 4 * √I4 * (Np1V + 1) ^ kc ≤ 302 * Nu0V := by
        have hI4_Ig : √I4 ≤ Ig := by dsimp only [Ig]; linarith only [Real.sqrt_nonneg I1, Real.sqrt_nonneg I2, Real.sqrt_nonneg I3]
        have hX4 : (1 + C.Xc) ^ 4 ≤ (1 + C.Xc + 1) ^ 4 :=
          pow_le_pow_left₀ (by linarith only [C.hXc_pos]) (by linarith) 4
        have hNr_M0 : NrV ≤ NM0V := by linarith only [hM0_eq, hCv1]
        have hkc_le : (Np1V + 1) ^ kc ≤ (Np1V + 1) ^ kc + (Np1V + 1) ^ kv := by
          linarith only [pow_nonneg (by linarith only [hNp1V] : 0 ≤ Np1V + 1) kv]
        rw [hNu0_eq]
        calc 302 * NrV * (1 + C.Xc) ^ 4 * √I4 * (Np1V + 1) ^ kc
            = 302 * (√I4 * (1 + C.Xc) ^ 4 * NrV * (Np1V + 1) ^ kc) := by ring
          _ ≤ 302 * (Ig * (1 + C.Xc + 1) ^ 4 * NM0V * ((Np1V + 1) ^ kc + (Np1V + 1) ^ kv)) := by
              have := C.hXc_pos; gcongr
      have h2a : (36 * 302 : ℝ) ≤ 10 ^ 5 * Ig * (1 + C.Xc + 1) ^ 4 * (1 + Cv) := by linarith only [hBigConst]
      have h2 : 36 * (302 * Nu0V) ≤ NbigV := by
        have h2c : Nu0V ≤ Nu0V + NM0V := by linarith only [hNM0V]
        calc 36 * (302 * Nu0V) = (36 * 302) * Nu0V := by ring
          _ ≤ (10 ^ 5 * Ig * (1 + C.Xc + 1) ^ 4 * (1 + Cv)) * (Nu0V + NM0V) := by
              have : 0 ≤ Nu0V + NM0V := add_nonneg hNu0V hNM0V; gcongr
          _ ≤ NbigV := hNbig_ge
      linarith only [h1, h2, hNbig_le_P0, hNbigV]
    calc x2Norm a (fun _ => 0) gv_rV * √P
        ≤ (151 * NrV * (P * P₀ ^ 4 + P ^ 2) * (1 + C.Xc) ^ 4 * √I4 * √(gw a C.Xc)) * √P :=
          mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg P)
      _ ≤ (151 * NrV * (P * P₀ ^ 4 + P ^ 2) * (1 + C.Xc) ^ 4 * √I4 * ((Np1V + 1) ^ kc * P₀ ^ (-r_c))) * √P := by
          have := C.hXc_pos; gcongr
      _ = (151 * NrV * (1 + C.Xc) ^ 4 * √I4 * (Np1V + 1) ^ kc) * ((P * P₀ ^ 4 + P ^ 2) * √P * P₀ ^ (-r_c)) := by ring
      _ ≤ (151 * NrV * (1 + C.Xc) ^ 4 * √I4 * (Np1V + 1) ^ kc) *
            (2 * P₀ ^ (-1 : ℝ) * P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by
          have := C.hXc_pos; gcongr
      _ = (302 * NrV * (1 + C.Xc) ^ 4 * √I4 * (Np1V + 1) ^ kc) *
            (P₀ ^ (-1 : ℝ) * P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by ring
      _ ≤ ((1 / 36) * P₀) * (P₀ ^ (-1 : ℝ) * P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by gcongr
      _ = (1 / 36) * (P₀ * P₀ ^ (-1 : ℝ)) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by ring
      _ = (1 / 36) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by
          rw [Real.rpow_neg_one, mul_inv_cancel₀ hP₀0.ne', mul_one]
  have htot := mul_le_mul_of_nonneg_right hx2_split (Real.sqrt_nonneg P)
  linarith only [htot, hA1, hA2, hA3]

/-! ### 2. Pieces S (`[0, 3]`) and T (`x ≥ cutPoint C.Kout P`) for `(λ_* - 𝒜_β) u₀` -/

set_option maxHeartbeats 800000 in
/-- Pieces S and T bounds for `artResPtU/V S lamStar u0u u0v`. -/
lemma u0_pieceS_and_T_bound {ν β : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β (refA ν β)} (S : FiveModeData ν β (refA ν β) wPin D)
    (C : CutsData) {P₀ P : ℝ} (hP₀1 : 1 ≤ P₀) (hP1 : 1 ≤ P) (hP_mono : P₀ ≤ P)
    (hKout_nn : 0 ≤ cutPoint C.Kout P)
    {Cv NM0V Nu0V NbigV : ℝ} (hCv1 : 1 ≤ Cv) (hNM0V : 0 ≤ NM0V) (hNu0V : 0 ≤ Nu0V) (hNbigV : 0 ≤ NbigV)
    (hNbig_ge : 10 ^ 5 * (1 + √(gaussMoment 1) + √(gaussMoment 2) + √(gaussMoment 3) + √(gaussMoment 4)) *
      (1 + C.Xc + 1) ^ 4 * (1 + Cv) * (Nu0V + NM0V) ≤ NbigV)
    (hNbig_le_P0 : 16 * NbigV ≤ P₀)
    {lamStar : ℝ} {u0u u0v : ℝ → ℝ}
    (hu0v_poly : PolyC3Neumann u0v)
    (hu0v_zXc : ∀ x ∈ Icc (0 : ℝ) C.Xc, u0v x = 0)
    (hgu_u_part : ∀ x ≥ 0,
      |lamStar * u0u x| + |ν * deriv (deriv u0u) x| + |refA ν β * x * deriv u0u x| +
      |refMu ν β * u0u x| + |profEvalE ν β x * u0u x| + |ν⁻¹ * profEvalE ν β x * u0u x| ≤
        230 * NM0V * P ^ 2 * P₀ ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 3)
    (hEf_u0v_hot : ∀ x ≥ 0,
      |profEvalE ν β x * (profF ν β x * u0v x)| ≤
        6 * NM0V * P ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 2)
    (hcen_u0 : ∀ x ≥ 0,
      |(S.eig .weak + refA ν β) * S.psiFn .weak u0u u0v * S.phiU .weak x| +
      |(S.eig .amp + refA ν β) * S.psiFn .amp u0u u0v * S.phiU .amp x| +
      |(S.eig .weak + refA ν β) * S.psiFn .weak u0u u0v * S.phiV .weak x| +
      |(S.eig .amp + refA ν β) * S.psiFn .amp u0u u0v * S.phiV .amp x| ≤
        Nu0V * P ^ 2 * P₀ ^ (-(C.H0 + C.H + 7)) * (1 + x)) :
    (∀ x ∈ Icc (0 : ℝ) 3,
      |artResPtU S lamStar u0u u0v x| + |artResPtV S lamStar u0u u0v x| ≤
        (1 / 12) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4))) ∧
    (∀ x ≥ cutPoint C.Kout P,
      (1 + x) ^ (-C.Jsp) * |artResPtU S lamStar u0u u0v x| ≤
        (1 / 12) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) / P ^ C.H) := by
  let a := refA ν β
  have hP₀0 : 0 < P₀ := by linarith only [hP₀1]
  have hP0 : 0 < P := by linarith only [hP1]
  set Ig : ℝ := 1 + √(gaussMoment 1) + √(gaussMoment 2) + √(gaussMoment 3) + √(gaussMoment 4)
  have hIg_ge1 : 1 ≤ Ig := by
    have : 0 ≤ √(gaussMoment 1) + √(gaussMoment 2) + √(gaussMoment 3) + √(gaussMoment 4) := by positivity
    dsimp only [Ig]; linarith only [this]
  set r_c : ℝ := C.H0 + C.H + 7
  have hPP₀ : 1 ≤ P / P₀ := (one_le_div hP₀0).mpr hP_mono
  have hP_split : ∀ γ : ℝ, 0 ≤ γ → γ ≤ C.H + 4 →
      P ^ γ = P₀ ^ γ * (P / P₀) ^ γ ∧ (P / P₀) ^ γ ≤ (P / P₀) ^ (C.H + 4) := fun γ _ hγhi =>
    ⟨by rw [Real.div_rpow hP0.le hP₀0.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hP₀0 γ).ne'],
     Real.rpow_le_rpow_of_exponent_le hPP₀ hγhi⟩
  have hX1_4 : (1 : ℝ) ≤ (1 + C.Xc + 1) ^ 4 := one_le_pow₀ (by linarith only [C.hXc_pos])
  have hBigConst : (1 : ℝ) ≤ Ig * (1 + C.Xc + 1) ^ 4 * (1 + Cv) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hIg_ge1 hX1_4) (by linarith only [hCv1])
  let gu := artResPtU S lamStar u0u u0v
  let gv := artResPtV S lamStar u0u u0v
  constructor
  · -- Piece S: `x ∈ [0, 3]`
    intro x hx
    have hx_lt : x < C.Xc := lt_of_le_of_lt hx.2 (by linarith only [C.five_lt_Xc])
    have hu0v_012 : u0v x = 0 ∧ deriv u0v x = 0 ∧ deriv (deriv u0v) x = 0 := by
      have hpos_0 : ∀ t ∈ Ioo (0 : ℝ) C.Xc, u0v t = 0 ∧ deriv u0v t = 0 ∧ deriv (deriv u0v) t = 0 := by
        intro t ht
        have hev : u0v =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hu0v_zXc s ⟨hs.1.le, hs.2.le⟩
        have hd1 : deriv u0v =ᶠ[𝓝 t] fun _ => (0 : ℝ) := hev.deriv.mono fun s hs => by rw [hs, deriv_const]
        exact ⟨hev.self_of_nhds, hd1.self_of_nhds, by rw [hd1.deriv_eq, deriv_const]⟩
      rcases eq_or_lt_of_le hx.1 with rfl | hpos
      · have h0 : u0v 0 = 0 := hu0v_zXc 0 ⟨le_rfl, C.hXc_pos.le⟩
        have h1 : deriv u0v 0 = 0 := hu0v_poly.neumann
        have h2 : deriv (deriv u0v) 0 = 0 := by
          have htend := (hu0v_poly.contDiff_deriv2.continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
          have hev : (fun t => deriv (deriv u0v) t) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => (0 : ℝ) := by
            filter_upwards [Ioo_mem_nhdsGT C.hXc_pos] with t ht using (hpos_0 t ht).2.2
          exact tendsto_nhds_unique (htend.congr' hev) tendsto_const_nhds
        exact ⟨h0, h1, h2⟩
      · exact hpos_0 x ⟨hpos, hx_lt⟩
    have hgu_tri : |gu x| ≤
        |lamStar * u0u x| + |ν * deriv (deriv u0u) x| + |a * x * deriv u0u x| +
        |refMu ν β * u0u x| + |profEvalE ν β x * u0u x| +
        |(S.eig .weak + a) * S.psiFn .weak u0u u0v * S.phiU .weak x| +
        |(S.eig .amp + a) * S.psiFn .amp u0u u0v * S.phiU .amp x| := by
      unfold gu artResPtU linOpPtU
      rw [hu0v_012.1, mul_zero, add_zero]
      have ha1 := abs_add_le (lamStar * u0u x -
        (ν * deriv (deriv u0u) x - a * x * deriv u0u x + refMu ν β * u0u x - profEvalE ν β x * u0u x) +
        (S.eig .weak + a) * S.psiFn .weak u0u u0v * S.phiU .weak x)
        ((S.eig .amp + a) * S.psiFn .amp u0u u0v * S.phiU .amp x)
      have ha2 := abs_add_le (lamStar * u0u x -
        (ν * deriv (deriv u0u) x - a * x * deriv u0u x + refMu ν β * u0u x - profEvalE ν β x * u0u x))
        ((S.eig .weak + a) * S.psiFn .weak u0u u0v * S.phiU .weak x)
      have ha3 := abs_sub (lamStar * u0u x)
        (ν * deriv (deriv u0u) x - a * x * deriv u0u x + refMu ν β * u0u x - profEvalE ν β x * u0u x)
      have ha4 := abs_sub (ν * deriv (deriv u0u) x - a * x * deriv u0u x + refMu ν β * u0u x)
        (profEvalE ν β x * u0u x)
      have ha5 := abs_add_le (ν * deriv (deriv u0u) x - a * x * deriv u0u x) (refMu ν β * u0u x)
      have ha6 := abs_sub (ν * deriv (deriv u0u) x) (a * x * deriv u0u x)
      linarith only [ha1, ha2, ha3, ha4, ha5, ha6]
    have hgv_tri : |gv x| ≤
        |ν⁻¹ * profEvalE ν β x * u0u x| +
        |(S.eig .weak + a) * S.psiFn .weak u0u u0v * S.phiV .weak x| +
        |(S.eig .amp + a) * S.psiFn .amp u0u u0v * S.phiV .amp x| := by
      unfold gv artResPtV linOpPtV
      rw [hu0v_012.1, hu0v_012.2.1, hu0v_012.2.2]
      simp only [mul_zero, sub_zero, zero_sub, zero_add, add_zero]
      have ha1 := abs_add_le (-(ν⁻¹ * profEvalE ν β x * u0u x) +
        (S.eig .weak + a) * S.psiFn .weak u0u u0v * S.phiV .weak x)
        ((S.eig .amp + a) * S.psiFn .amp u0u u0v * S.phiV .amp x)
      have ha2 := abs_add_le (-(ν⁻¹ * profEvalE ν β x * u0u x))
        ((S.eig .weak + a) * S.psiFn .weak u0u u0v * S.phiV .weak x)
      rw [abs_neg] at ha2; linarith only [ha1, ha2]
    have h1 := hgu_u_part x hx.1
    have h2 := hcen_u0 x hx.1
    have h1x_le4 : 1 + x ≤ 4 := by linarith only [hx.2]
    have h1x3_le : (1 + x) ^ 3 ≤ 64 := by
      calc (1 + x) ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ (by linarith only [hx.1]) h1x_le4 3
        _ = 64 := by norm_num
    have h1x_le64 : 1 + x ≤ 64 := by linarith only [h1x_le4]
    have hP0_rc : P₀ ^ (-(C.H0 + C.H + 10)) ≤ P₀ ^ (-r_c) :=
      Real.rpow_le_rpow_of_exponent_le hP₀1 (by dsimp only [r_c]; linarith)
    have hP2_sp : P ^ 2 = P₀ ^ (2 : ℝ) * (P / P₀) ^ (2 : ℝ) := by
      rw [← Real.rpow_two P]; exact (hP_split 2 (by norm_num) (by linarith only [C.hH])).1
    have hP2_rat : (P / P₀) ^ (2 : ℝ) ≤ (P / P₀) ^ (C.H + 4) :=
      (hP_split 2 (by norm_num) (by linarith only [C.hH])).2
    have hP_exp : P₀ ^ (2 : ℝ) * P₀ ^ (-r_c) ≤ P₀ ^ (-1 : ℝ) * P₀ ^ (-C.H0) := by
      rw [← Real.rpow_add hP₀0, ← Real.rpow_add hP₀0]
      exact Real.rpow_le_rpow_of_exponent_le hP₀1 (by dsimp only [r_c]; linarith only [C.hH])
    have hC_le : 64 * (230 * NM0V + Nu0V) ≤ (1 / 12) * P₀ := by
      have ha : (12 * 64 * 230 : ℝ) ≤ 2 * (10 ^ 5 * Ig * (1 + C.Xc + 1) ^ 4 * (1 + Cv)) := by linarith only [hBigConst]
      have h1' : 12 * (64 * (230 * NM0V + Nu0V)) ≤ 2 * NbigV := by
        have hc : 12 * 64 * (230 * NM0V + Nu0V) ≤ (12 * 64 * 230) * (Nu0V + NM0V) := by linarith only [hNM0V, hNu0V]
        have hsum_nn : 0 ≤ Nu0V + NM0V := add_nonneg hNu0V hNM0V
        have hmul := mul_le_mul_of_nonneg_right ha hsum_nn
        linarith only [hc, hmul, hNbig_ge]
      linarith only [h1', hNbig_le_P0, hNbigV]
    have hsum : |gu x| + |gv x| ≤ 64 * (230 * NM0V + Nu0V) * (P ^ 2 * P₀ ^ (-r_c)) := by
      have ht1 : 230 * NM0V * P ^ 2 * P₀ ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 3 ≤
          64 * (230 * NM0V) * (P ^ 2 * P₀ ^ (-r_c)) := by
        have : 0 ≤ 1 + x := by linarith only [hx.1]
        calc 230 * NM0V * P ^ 2 * P₀ ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 3
            ≤ 230 * NM0V * P ^ 2 * P₀ ^ (-r_c) * 64 := by gcongr
          _ = _ := by ring
      have ht2 : Nu0V * P ^ 2 * P₀ ^ (-r_c) * (1 + x) ≤ 64 * Nu0V * (P ^ 2 * P₀ ^ (-r_c)) := by
        calc Nu0V * P ^ 2 * P₀ ^ (-r_c) * (1 + x)
            ≤ Nu0V * P ^ 2 * P₀ ^ (-r_c) * 64 := by gcongr
          _ = _ := by ring
      linarith only [hgu_tri, hgv_tri, h1, h2, ht1, ht2]
    calc |gu x| + |gv x|
        ≤ 64 * (230 * NM0V + Nu0V) * (P₀ ^ (2 : ℝ) * P₀ ^ (-r_c)) * (P / P₀) ^ (2 : ℝ) := by
          rw [hP2_sp] at hsum; linarith only [hsum]
      _ ≤ ((1 / 12) * P₀) * (P₀ ^ (-1 : ℝ) * P₀ ^ (-C.H0)) * (P / P₀) ^ (C.H + 4) := by gcongr
      _ = (1 / 12) * (P₀ * P₀ ^ (-1 : ℝ)) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by ring
      _ = (1 / 12) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by
          rw [Real.rpow_neg_one, mul_inv_cancel₀ hP₀0.ne', mul_one]
  · -- Piece T: `x ≥ cutPoint C.Kout P`
    intro x hx
    have hx0 : 0 ≤ x := hKout_nn.trans hx
    have h1x_pos : 0 < 1 + x := by linarith only [hx0]
    have h1x_ge1 : 1 ≤ 1 + x := by linarith only [hx0]
    have hJ3 : (1 + x) ^ (-C.Jsp) * (1 + x) ^ 3 ≤ 1 := by
      rw [← Real.rpow_natCast (1 + x) 3, ← Real.rpow_add h1x_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos h1x_ge1 (by norm_num; linarith only [C.hJsp])
    have hJ2 : (1 + x) ^ (-C.Jsp) * (1 + x) ^ 2 ≤ 1 := by
      rw [← Real.rpow_natCast (1 + x) 2, ← Real.rpow_add h1x_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos h1x_ge1 (by norm_num; linarith only [C.hJsp])
    have hJ1 : (1 + x) ^ (-C.Jsp) * (1 + x) ≤ 1 := by
      have heq : (1 + x) ^ (-C.Jsp) * (1 + x) = (1 + x) ^ (-C.Jsp + 1) := by
        rw [Real.rpow_add h1x_pos, Real.rpow_one]
      rw [heq]
      exact Real.rpow_le_one_of_one_le_of_nonpos h1x_ge1 (by linarith only [C.hJsp])
    have hgu_tri : |gu x| ≤
        |lamStar * u0u x| + |ν * deriv (deriv u0u) x| + |a * x * deriv u0u x| +
        |refMu ν β * u0u x| + |profEvalE ν β x * u0u x| +
        |profEvalE ν β x * (profF ν β x * u0v x)| +
        |(S.eig .weak + a) * S.psiFn .weak u0u u0v * S.phiU .weak x| +
        |(S.eig .amp + a) * S.psiFn .amp u0u u0v * S.phiU .amp x| := by
      unfold gu artResPtU linOpPtU
      have ha1 := abs_add_le (lamStar * u0u x -
        (ν * deriv (deriv u0u) x - a * x * deriv u0u x + refMu ν β * u0u x -
          profEvalE ν β x * (u0u x + profF ν β x * u0v x)) +
        (S.eig .weak + a) * S.psiFn .weak u0u u0v * S.phiU .weak x)
        ((S.eig .amp + a) * S.psiFn .amp u0u u0v * S.phiU .amp x)
      have ha2 := abs_add_le (lamStar * u0u x -
        (ν * deriv (deriv u0u) x - a * x * deriv u0u x + refMu ν β * u0u x -
          profEvalE ν β x * (u0u x + profF ν β x * u0v x)))
        ((S.eig .weak + a) * S.psiFn .weak u0u u0v * S.phiU .weak x)
      have ha3 := abs_sub (lamStar * u0u x)
        (ν * deriv (deriv u0u) x - a * x * deriv u0u x + refMu ν β * u0u x -
          profEvalE ν β x * (u0u x + profF ν β x * u0v x))
      have ha4 := abs_sub (ν * deriv (deriv u0u) x - a * x * deriv u0u x + refMu ν β * u0u x)
        (profEvalE ν β x * (u0u x + profF ν β x * u0v x))
      have ha5 := abs_add_le (ν * deriv (deriv u0u) x - a * x * deriv u0u x) (refMu ν β * u0u x)
      have ha6 := abs_sub (ν * deriv (deriv u0u) x) (a * x * deriv u0u x)
      have ha7 : |profEvalE ν β x * (u0u x + profF ν β x * u0v x)| ≤
          |profEvalE ν β x * u0u x| + |profEvalE ν β x * (profF ν β x * u0v x)| := by
        rw [mul_add]; exact abs_add_le _ _
      linarith only [ha1, ha2, ha3, ha4, ha5, ha6, ha7]
    have h1 := hgu_u_part x hx0
    have h2 := hEf_u0v_hot x hx0
    have h3 := hcen_u0 x hx0
    have hP_le1 : P₀ ^ (-(C.H0 + C.H + 10)) ≤ P₀ ^ (-r_c) :=
      Real.rpow_le_rpow_of_exponent_le hP₀1 (by dsimp only [r_c]; linarith)
    have hP_le2 : P ^ (-(C.H0 + C.H + 10)) ≤ P ^ 2 * P₀ ^ (-r_c) := by
      have hle1 : P ^ (-(C.H0 + C.H + 10)) ≤ P₀ ^ (-(C.H0 + C.H + 10)) :=
        Real.rpow_le_rpow_of_nonpos hP₀0 hP_mono (by linarith only [C.hH0, C.hH])
      exact (hle1.trans hP_le1).trans (le_mul_of_one_le_left (Real.rpow_nonneg hP₀0.le _) (one_le_pow₀ hP1))
    have hgu_J : (1 + x) ^ (-C.Jsp) * |gu x| ≤ (236 * NM0V + Nu0V) * P ^ 2 * P₀ ^ (-r_c) := by
      have hm1 : (1 + x) ^ (-C.Jsp) * (230 * NM0V * P ^ 2 * P₀ ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 3) ≤
          230 * NM0V * P ^ 2 * P₀ ^ (-r_c) := by
        calc _ = (230 * NM0V * P ^ 2 * P₀ ^ (-(C.H0 + C.H + 10))) * ((1 + x) ^ (-C.Jsp) * (1 + x) ^ 3) := by ring
          _ ≤ (230 * NM0V * P ^ 2 * P₀ ^ (-r_c)) * 1 := by gcongr
          _ = _ := mul_one _
      have hm2 : (1 + x) ^ (-C.Jsp) * (6 * NM0V * P ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 2) ≤
          6 * NM0V * P ^ 2 * P₀ ^ (-r_c) := by
        calc _ = (6 * NM0V * P ^ (-(C.H0 + C.H + 10))) * ((1 + x) ^ (-C.Jsp) * (1 + x) ^ 2) := by ring
          _ ≤ (6 * NM0V * (P ^ 2 * P₀ ^ (-r_c))) * 1 := by gcongr
          _ = _ := by ring
      have hm3 : (1 + x) ^ (-C.Jsp) * (Nu0V * P ^ 2 * P₀ ^ (-r_c) * (1 + x)) ≤
          Nu0V * P ^ 2 * P₀ ^ (-r_c) := by
        calc _ = (Nu0V * P ^ 2 * P₀ ^ (-r_c)) * ((1 + x) ^ (-C.Jsp) * (1 + x)) := by ring
          _ ≤ (Nu0V * P ^ 2 * P₀ ^ (-r_c)) * 1 := by gcongr
          _ = _ := mul_one _
      have hsum_gu : |gu x| ≤ 230 * NM0V * P ^ 2 * P₀ ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 3 +
          6 * NM0V * P ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 2 +
          Nu0V * P ^ 2 * P₀ ^ (-r_c) * (1 + x) := by
        linarith only [hgu_tri, h1, h2, h3,
          abs_nonneg (ν⁻¹ * profEvalE ν β x * u0u x),
          abs_nonneg ((S.eig .weak + a) * S.psiFn .weak u0u u0v * S.phiV .weak x),
          abs_nonneg ((S.eig .amp + a) * S.psiFn .amp u0u u0v * S.phiV .amp x)]
      have hmul := mul_le_mul_of_nonneg_left hsum_gu (Real.rpow_nonneg h1x_pos.le (-C.Jsp))
      linarith only [hmul, hm1, hm2, hm3]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hP0 C.H)]
    have hPH2_eq : P ^ 2 * P ^ C.H = P₀ ^ (C.H + 2) * (P / P₀) ^ (C.H + 2) := by
      rw [← Real.rpow_two P, ← Real.rpow_add hP0, add_comm (2 : ℝ) C.H]
      exact (hP_split (C.H + 2) (by linarith only [C.hH]) (by linarith)).1
    have hPH2_rat : (P / P₀) ^ (C.H + 2) ≤ (P / P₀) ^ (C.H + 4) :=
      (hP_split (C.H + 2) (by linarith only [C.hH]) (by linarith)).2
    have hP_exp : P₀ ^ (-r_c) * P₀ ^ (C.H + 2) ≤ P₀ ^ (-1 : ℝ) * P₀ ^ (-C.H0) := by
      rw [← Real.rpow_add hP₀0, ← Real.rpow_add hP₀0]
      exact Real.rpow_le_rpow_of_exponent_le hP₀1 (by dsimp only [r_c]; linarith)
    have hC_le : 236 * NM0V + Nu0V ≤ (1 / 12) * P₀ := by
      have ha : (12 * 236 : ℝ) ≤ 10 ^ 5 * Ig * (1 + C.Xc + 1) ^ 4 * (1 + Cv) := by linarith only [hBigConst]
      have h1' : 12 * (236 * NM0V + Nu0V) ≤ NbigV := by
        have hc : 12 * (236 * NM0V + Nu0V) ≤ (12 * 236) * (Nu0V + NM0V) := by linarith only [hNM0V, hNu0V]
        have hsum_nn : 0 ≤ Nu0V + NM0V := add_nonneg hNu0V hNM0V
        exact hc.trans ((mul_le_mul_of_nonneg_right ha hsum_nn).trans hNbig_ge)
      linarith only [h1', hNbig_le_P0, hNbigV]
    calc (1 + x) ^ (-C.Jsp) * |gu x| * P ^ C.H
        ≤ ((236 * NM0V + Nu0V) * P ^ 2 * P₀ ^ (-r_c)) * P ^ C.H :=
          mul_le_mul_of_nonneg_right hgu_J (Real.rpow_nonneg hP0.le C.H)
      _ = (236 * NM0V + Nu0V) * P₀ ^ (-r_c) * (P ^ 2 * P ^ C.H) := by ring
      _ = (236 * NM0V + Nu0V) * (P₀ ^ (-r_c) * P₀ ^ (C.H + 2)) * (P / P₀) ^ (C.H + 2) := by
          rw [hPH2_eq]; ring
      _ ≤ ((1 / 12) * P₀) * (P₀ ^ (-1 : ℝ) * P₀ ^ (-C.H0)) * (P / P₀) ^ (C.H + 4) := by gcongr
      _ = (1 / 12) * (P₀ * P₀ ^ (-1 : ℝ)) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by ring
      _ = (1 / 12) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by
          rw [Real.rpow_neg_one, mul_inv_cancel₀ hP₀0.ne', mul_one]

/-! ### 3. Combined `u₀` core theorem `u0_negl_core_of_cutsK2` -/

set_option maxHeartbeats 1200000 in
/-- Complete `u₀ = V_base - ϱ` operator, `x2Norm`, `pinFnAt = 0`, coefficient decay, and S7
`IsNegligible'` core at every later profile `β ≥ β₀` and every `λ_* ∈ [a/2, 3a]`. -/
theorem u0_negl_core_of_cutsK2 {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹) (C : CutsData) (hK2 : CutsK2 Φ.PF C)
    {χ : ℝ → ℝ} (hχ : IsPhysCutoff C.R χ)
    (M₀ Pf Pamp Nc : PosPoly) (hPf : 1 ≤ Pf.coeff 0) (hPamp : 1 ≤ Pamp.coeff 0) :
    ∃ βu0 : ℝ, Φ.β₁ ≤ βu0 ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : Φ.β₁ ≤ β₀),
        βu0 ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        ∀ α : Fin 4 → ℝ, InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
          let S₀ := Φ.PF.five β₀ hβ₀
          let P₀ := refP ν β₀
          let a₀ := refA ν β₀
          let y₀ := initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α
          let lam0 := y₀.lam ρ
          let VbaseU := fun x => χ (lam0 * x) * (χ (lam0 * x) - 1) * profF ν β₀ x
          let VbaseV := fun x => χ (lam0 * x) * (χ (lam0 * x) - 1) * ((ρ : ℝ) * y₀.B ρ + y₀.yh ν x)
          let sumU := fun x =>
            α 0 * S₀.chiU .frame1 x + α 1 * S₀.chiU .frame2 x +
              α 2 * S₀.chiU .fast x + α 3 * S₀.chiU .amp x
          let sumV := fun x =>
            α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x +
              α 2 * S₀.chiV .fast x + α 3 * S₀.chiV .amp x
          let z := familyZ Φ.PF C β₀ hβ₀ α
          let u0u := fun x => VbaseU x - (sumU x - z.1 x)
          let u0v := fun x => VbaseV x - (sumV x - z.2 x)
          PolyC3Neumann u0u ∧ PolyC3Neumann u0v ∧
          (∀ i ∈ centralModes, |S₀.psiFn i u0u u0v| ≤ P₀ ^ 2 * x2Norm a₀ u0u u0v) ∧
          (∀ i ∈ centralModes,
            |S₀.psiFn i u0u u0v| * (384 * (1 + √(gaussMoment 2)) * (Nc.eval a₀ + 1)) ≤
              P₀ * P₀ ^ (-(C.H0 + C.H + 7))) ∧
          ∀ β (hβ : Φ.β₁ ≤ β), β₀ ≤ β →
            let a := refA ν β
            let P := refP ν β
            let D := Φ.PF.coupled β hβ
            let S := Φ.PF.five β hβ
            let u0X : H2Space a := (R10.toLpOU a (fun x => (u0u x : ℂ)), R10.toLpOU a (fun x => (u0v x : ℂ)))
            MemLp (fun x => (u0u x : ℂ)) 2 (ouMeasure a) ∧
            MemLp (fun x => (u0v x : ℂ)) 2 (ouMeasure a) ∧
            pinFnAt wPin ν β u0u u0v = 0 ∧
            (P * |pinFnAt wPin ν β u0u u0v| + √P * x2Norm a u0u u0v ≤
              (1 / 4) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4))) ∧
            (∃ hdom : u0X ∈ (ouDomain D.ha).prod (ouDomain D.ha),
              ∀ lamStar ∈ Icc (a / 2) (3 * a),
                let res := (lamStar : ℂ) • u0X - S.artOp ⟨u0X, hdom⟩
                let resU := fun x => (ouRep D.ha res.1 |x|).re
                let resV := fun x => (ouRep D.ha res.2 |x|).re
                let gu := artResPtU S lamStar u0u u0v
                let gv := artResPtV S lamStar u0u u0v
                x2Norm a gu gv ≤ (1 / 12) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) / √P ∧
                (∀ x ∈ Icc (0 : ℝ) 3, |gu x| + |gv x| ≤ (1 / 12) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4))) ∧
                (∀ x ≥ cutPoint C.Kout P,
                  (1 + x) ^ (-C.Jsp) * |gu x| ≤ (1 / 12) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) / P ^ C.H) ∧
                Measurable resU ∧ Measurable resV ∧
                IsPrepFinite P C.Jsp C.Kout resU resV ∧
                (res.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (resU x : ℂ)) ∧
                (res.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (resV x : ℂ)) ∧
                prepFnNorm a P C.H C.Jsp C.Kout resU resV ≤
                  (1 / 2) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4))) := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hν0 : 0 < ν := by linarith only [hν1]
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num : (0 : ℝ) < 2)]; linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨Nr, β_r, hβ_r_min, hr⟩ := varrho_C2_bounds_of_cutsK2 Φ hρ C hK2 M₀ Pf Pamp hPf hPamp
  obtain ⟨Cv, β_v, hCv1, hβ_v_min, hv⟩ := vbase_C2_bounds_final Φ hρ hp C hχ M₀ Pf Pamp hPf hPamp
  obtain ⟨β_mono, hβ_mono_min, hmono⟩ := refA_refP_mono_final Φ
  obtain ⟨β_pm, hβ_pm_min, hpm⟩ := profile_and_modes_polyC3_final Φ
  obtain ⟨Npsi, β_psi, hβ_psi_min, hpsi⟩ := psi_opNorm_bounds_final Φ
  obtain ⟨Cmb, nmb, β_mb, hCmb1, hmb⟩ := Φ.isNamed.mode_bounds
  obtain ⟨_, _, β_eb, _, heb⟩ := Φ.isNamed.named.central.eig
  let Ml : ℝ := 1
  have hMl : 0 < Ml := one_pos
  obtain ⟨β_E, hE73⟩ := profE_profEF_le_73_Psq
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β_R, hR_rel⟩ := rel_facts canonColdFamily
  set B_hot : ℝ := C.H0 + C.H + 14
  have hB_hot_pos : 0 < B_hot := by dsimp only [B_hot]; linarith only [C.hH0, C.hH]
  obtain ⟨β_hp, hhp⟩ := hot_profile_family canonColdFamily (B := B_hot) hB_hot_pos
  obtain ⟨Np1, _, _, _, _, _, _, _, _, hProfAll⟩ := canon_profileHypH1_H9_uniform
  obtain ⟨β_H1, hH1_all⟩ := hProfAll C
  set I1 : ℝ := gaussMoment 1
  set I2 : ℝ := gaussMoment 2
  set I3 : ℝ := gaussMoment 3
  set I4 : ℝ := gaussMoment 4
  set Ig : ℝ := 1 + √I1 + √I2 + √I3 + √I4
  have hIg_ge1 : 1 ≤ Ig := by
    have : 0 ≤ √I1 + √I2 + √I3 + √I4 := by positivity
    dsimp only [Ig]; linarith only [this]
  set r_c : ℝ := C.H0 + C.H + 7
  set r_v : ℝ := C.H0 + C.H + 12
  have hr_c_nn : 0 ≤ r_c := by dsimp only [r_c]; linarith only [C.hH0, C.hH]
  have hr_v_nn : 0 ≤ r_v := by dsimp only [r_v]; linarith only [C.hH0, C.hH]
  set kc : ℕ := Nat.ceil r_c
  set kv : ℕ := Nat.ceil r_v
  let Np1_1 : PosPoly := Np1.add (PosPoly.const 1 one_pos)
  let N_M0 : PosPoly := Nr.add (PosPoly.const Cv (by positivity))
  let N_u0 : PosPoly :=
    ((PosPoly.const (Ig * (1 + C.Xc + 1) ^ 4) (by have := C.hXc_pos; positivity)).mul N_M0).mul
      ((Np1_1.pow kc).add (Np1_1.pow kv))
  let N_big : PosPoly :=
    (PosPoly.const (10 ^ 5 * Ig * (1 + C.Xc + 1) ^ 4 * (1 + Cv)) (by have := C.hXc_pos; positivity)).mul
      ((N_u0.add N_M0).mul ((Npsi.add (PosPoly.const 1 one_pos)).mul (Nc.add (PosPoly.const 1 one_pos))))
  let N_cen : PosPoly :=
    (PosPoly.const (4 * (Ml + 1) * Cmb * Ig + 1) (by positivity)).mul
      ((PosPoly.oneAddPow 1 one_pos (nmb + 1)).mul Npsi)
  obtain ⟨A_big, _, hA_big⟩ := Dyn.VIIC.exists_poly_le_exp_half N_big 16
  obtain ⟨A_psi, _, hA_psi⟩ := Dyn.VIIC.exists_poly_le_exp_half Npsi 1
  obtain ⟨A_cen, _, hA_cen⟩ := Dyn.VIIC.exists_poly_le_exp_half N_cen 1
  set A_req : ℝ := max (max A_big A_psi) A_cen
  set β_A : ℝ := Real.exp (2 * A_req)
  have hβ_A : ∀ β, β_A ≤ β → A_req ≤ Real.log β * (1 / 2) := fun β hβ => by
    have h1 := Real.log_le_log (Real.exp_pos _) hβ
    rw [Real.log_exp] at h1; linarith only [h1]
  set β_log : ℝ := (40 * B_hot + 10) ^ 2
  have hβ_log : ∀ β, β_log ≤ β → 40 * B_hot + 10 ≤ √β := fun β hβ =>
    Real.le_sqrt_of_sq_le hβ
  set βu0 : ℝ :=
    max (max (max (max β_mono β_r) (max β_v β_pm))
             (max (max β_psi β_mb) (max β_eb β_E)))
        (max (max (max β_cf β_Z) (max β_R β_hp))
             (max (max β_H1 β_A) (max β_log (Real.exp (2 * |innerC0| + 4)))))
  refine ⟨βu0,
    hβ_mono_min.trans ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)),
    fun β₀ K₀ hβ₀ hβ₀s hKm hKp α hα => ?_⟩
  have h1 := (le_max_left _ _).trans hβ₀s
  have h2 := (le_max_right _ _).trans hβ₀s
  have hβ_mono' : β_mono ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans h1
  have hβ_r' : β_r ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans h1
  have hβ_v' : β_v ≤ β₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans h1
  have hβ_pm0 : β_pm ≤ β₀ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans h1
  have hβ_psi0 : β_psi ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans h1
  have hβ_mb0 : β_mb ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans h1
  have hβ_eb0 : β_eb ≤ β₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h1
  have hβ_E0 : β_E ≤ β₀ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h1
  have hβ_cf0 : β_cf ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans h2
  have hβ_Z0 : β_Z ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans h2
  have hβ_R0 : β_R ≤ β₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans h2
  have hβ_hp0 : β_hp ≤ β₀ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans h2
  have hβ_H10 : β_H1 ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans h2
  have hβ_A0 : β_A ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans h2
  have hβ_log0 : β_log ≤ β₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h2
  have hβ_c0 : Real.exp (2 * |innerC0| + 4) ≤ β₀ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h2
  let S₀ := Φ.PF.five β₀ hβ₀
  let P₀ := refP ν β₀
  let a₀ := refA ν β₀
  let y₀ := initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α
  let lam0 := y₀.lam ρ
  let VbaseU := fun x => χ (lam0 * x) * (χ (lam0 * x) - 1) * profF ν β₀ x
  let VbaseV := fun x => χ (lam0 * x) * (χ (lam0 * x) - 1) * ((ρ : ℝ) * y₀.B ρ + y₀.yh ν x)
  let sumU := fun x =>
    α 0 * S₀.chiU .frame1 x + α 1 * S₀.chiU .frame2 x +
      α 2 * S₀.chiU .fast x + α 3 * S₀.chiU .amp x
  let sumV := fun x =>
    α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x +
      α 2 * S₀.chiV .fast x + α 3 * S₀.chiV .amp x
  let z := familyZ Φ.PF C β₀ hβ₀ α
  let varrhoU := fun x => sumU x - z.1 x
  let varrhoV := fun x => sumV x - z.2 x
  let u0u := fun x => VbaseU x - varrhoU x
  let u0v := fun x => VbaseV x - varrhoV x
  have hCF₀ := hcf β₀ hβ_cf0 ν hνI
  have ha₀50 : (50000 : ℝ) ≤ a₀ := hCF₀.ha
  have ha₀0 : 0 < a₀ := by linarith only [ha₀50]
  have ha₀1 : 1 ≤ a₀ := by linarith only [ha₀50]
  have hP₀8 : (10 : ℝ) ^ 8 ≤ P₀ := hCF₀.hPb
  have hP₀0 : 0 < P₀ := by linarith only [hP₀8]
  have hP₀1 : 1 ≤ P₀ := by linarith only [hP₀8]
  have ha₀_ge_A : A_req ≤ a₀ := by
    have hlogβ_nn : 0 ≤ Real.log β₀ := by have := hCF₀.hlogβ; linarith only [this]
    have h1a : Real.log β₀ ≤ a₀ := hCF₀.hloga
    have h1 : (1 / 2 : ℝ) * Real.log β₀ ≤ a₀ := by linarith only [h1a, hlogβ_nn]
    have h2 : A_req ≤ Real.log β₀ * (1 / 2) := hβ_A β₀ hβ_A0
    linarith only [h1, h2]
  have hH1₀ : P₀ * gw a₀ 1 ≤ Np1.eval a₀ := (hH1_all β₀ hβ_H10 ν hνI).1.2.1
  have hNbig_nn : 0 ≤ N_big.eval a₀ := N_big.eval_nonneg ha₀0.le
  have hNbig_le_P0 : 16 * N_big.eval a₀ ≤ P₀ := by
    have h1 := hA_big a₀ (((le_max_left _ _).trans (le_max_left _ _)).trans ha₀_ge_A)
    have h2 : Real.exp (a₀ / 2) ≤ P₀ := hCF₀.hexpP
    linarith only [h1, h2]
  have hNpsi0_le_P0 : Npsi.eval a₀ ≤ P₀ := by
    have h1 := hA_psi a₀ (((le_max_right _ _).trans (le_max_left _ _)).trans ha₀_ge_A)
    have h2 : Real.exp (a₀ / 2) ≤ P₀ := hCF₀.hexpP
    linarith only [h1, h2]
  obtain ⟨hru_poly, hrv_poly, hru_z01, hrv_zXc, hrho_bd⟩ := hr β₀ hβ₀ hβ_r' α hα
  obtain ⟨hVbU_poly, hVbV_poly, hVb_zXc1, hVb_bd⟩ := hv β₀ K₀ hβ₀ hβ_v' hKm hKp α hα
  have hVbV_zXc1 : ∀ x ∈ Icc (0 : ℝ) (C.Xc + 1), VbaseV x = 0 := fun x hx => (hVb_zXc1 x hx).2
  have hrv_zXc' : ∀ x ∈ Icc (0 : ℝ) C.Xc, varrhoV x = 0 := fun x hx => hrv_zXc x hx
  have hu0v_zXc : ∀ x ∈ Icc (0 : ℝ) C.Xc, u0v x = 0 := fun x hx => by
    dsimp only [u0v]
    rw [hVbV_zXc1 x ⟨hx.1, by linarith only [hx.2]⟩, hrv_zXc' x hx, sub_zero]
  have hu0u_poly : PolyC3Neumann u0u := hVbU_poly.sub hru_poly
  have hu0v_poly : PolyC3Neumann u0v := hVbV_poly.sub hrv_poly
  have hXc1_sq : 2 * r_v ≤ (C.Xc + 1) ^ 2 := by
    have h1 := C.hXc_sq; have h2 := C.five_lt_Xc
    dsimp only [r_v]; nlinarith only [h1, h2]
  have hM0_eval : N_M0.eval a₀ = Nr.eval a₀ + Cv := by
    simp only [N_M0, PosPoly.eval_add, PosPoly.eval_const]
  have hNp11_eval : Np1_1.eval a₀ = Np1.eval a₀ + 1 := by
    simp only [Np1_1, PosPoly.eval_add, PosPoly.eval_const]
  have hNu0_eval : N_u0.eval a₀ = Ig * (1 + C.Xc + 1) ^ 4 * N_M0.eval a₀ *
      ((Np1.eval a₀ + 1) ^ kc + (Np1.eval a₀ + 1) ^ kv) := by
    simp only [N_u0, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_pow, PosPoly.eval_const, hNp11_eval]
  have hNbig_ge : 10 ^ 5 * Ig * (1 + C.Xc + 1) ^ 4 * (1 + Cv) * (N_u0.eval a₀ + N_M0.eval a₀) ≤ N_big.eval a₀ := by
    simp only [N_big, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
    have hb : (1 : ℝ) ≤ (Npsi.eval a₀ + 1) * (Nc.eval a₀ + 1) :=
      one_le_mul_of_one_le_of_one_le (by linarith only [Npsi.eval_nonneg ha₀0.le]) (by linarith only [Nc.eval_nonneg ha₀0.le])
    have hsum_nn : 0 ≤ N_u0.eval a₀ + N_M0.eval a₀ := add_nonneg (N_u0.eval_nonneg ha₀0.le) (N_M0.eval_nonneg ha₀0.le)
    have hconst_nn : 0 ≤ 10 ^ 5 * Ig * (1 + C.Xc + 1) ^ 4 * (1 + Cv) := by have := C.hXc_pos; positivity
    calc 10 ^ 5 * Ig * (1 + C.Xc + 1) ^ 4 * (1 + Cv) * (N_u0.eval a₀ + N_M0.eval a₀)
        = (10 ^ 5 * Ig * (1 + C.Xc + 1) ^ 4 * (1 + Cv)) * ((N_u0.eval a₀ + N_M0.eval a₀) * 1) := by ring
      _ ≤ (10 ^ 5 * Ig * (1 + C.Xc + 1) ^ 4 * (1 + Cv)) *
            ((N_u0.eval a₀ + N_M0.eval a₀) * ((Npsi.eval a₀ + 1) * (Nc.eval a₀ + 1))) := by gcongr
  -- Sharp `x2Norm a u0u u0v ≤ N_u0.eval a₀ * P₀ ^ (-r_c)` for EVERY `a ≥ a₀`
  have hx2_u0_all : ∀ a : ℝ, a₀ ≤ a → x2Norm a u0u u0v ≤ N_u0.eval a₀ * P₀ ^ (-r_c) := by
    intro a ha_ge
    have ha1 : 1 ≤ a := ha₀1.trans ha_ge
    have ha0 : 0 < a := by linarith only [ha1]
    have h1 : x2Norm a u0u u0v ≤
        x2Norm a u0u (fun _ => 0) + x2Norm a (fun _ => 0) VbaseV + x2Norm a (fun _ => 0) varrhoV := by
      have h_split1 : x2Norm a u0u u0v ≤ x2Norm a u0u (fun _ => 0) + x2Norm a (fun _ => 0) u0v := by
        have h := x2Norm_add_le (a := a) (u₁ := u0u) (v₁ := fun _ => 0) (u₂ := fun _ => 0) (v₂ := u0v)
          (integrableOn_sq_gw_of_poly ha0 hu0u_poly.contDiff.continuous.continuousOn continuousOn_const
            hu0u_poly.poly0 ⟨0, 0, fun _ _ => by simp⟩)
          (integrableOn_sq_gw_of_poly ha0 continuousOn_const hu0v_poly.contDiff.continuous.continuousOn
            ⟨0, 0, fun _ _ => by simp⟩ hu0v_poly.poly0)
          (integrableOn_cross_gw_of_poly ha0 hu0u_poly.contDiff.continuous.continuousOn continuousOn_const
            continuousOn_const hu0v_poly.contDiff.continuous.continuousOn
            hu0u_poly.poly0 ⟨0, 0, fun _ _ => by simp⟩ ⟨0, 0, fun _ _ => by simp⟩ hu0v_poly.poly0)
        have heq1 : (fun x => u0u x + 0) = u0u := funext fun _ => add_zero _
        have heq2 : (fun x => (0 : ℝ) + u0v x) = u0v := funext fun _ => zero_add _
        rw [heq1, heq2] at h; exact h
      have h_split2 : x2Norm a (fun _ => 0) u0v ≤ x2Norm a (fun _ => 0) VbaseV + x2Norm a (fun _ => 0) varrhoV := by
        have h := x2Norm_add_le (a := a) (u₁ := fun _ => 0) (v₁ := VbaseV)
          (u₂ := fun _ => 0) (v₂ := fun x => (-1) * varrhoV x)
          (integrableOn_sq_gw_of_poly ha0 continuousOn_const hVbV_poly.contDiff.continuous.continuousOn
            ⟨0, 0, fun _ _ => by simp⟩ hVbV_poly.poly0)
          (integrableOn_sq_gw_of_poly ha0 continuousOn_const (hrv_poly.const_mul (-1)).contDiff.continuous.continuousOn
            ⟨0, 0, fun _ _ => by simp⟩ (hrv_poly.const_mul (-1)).poly0)
          (integrableOn_cross_gw_of_poly ha0 continuousOn_const hVbV_poly.contDiff.continuous.continuousOn
            continuousOn_const (hrv_poly.const_mul (-1)).contDiff.continuous.continuousOn
            ⟨0, 0, fun _ _ => by simp⟩ hVbV_poly.poly0 ⟨0, 0, fun _ _ => by simp⟩ (hrv_poly.const_mul (-1)).poly0)
        have heq1 : (fun _ : ℝ => (0 : ℝ) + 0) = fun _ : ℝ => (0 : ℝ) := funext fun _ => add_zero 0
        have heq2 : (fun x => VbaseV x + (-1) * varrhoV x) = u0v := funext fun x => by dsimp only [u0v]; ring
        have hsc : x2Norm a (fun _ => 0) (fun x => (-1) * varrhoV x) = x2Norm a (fun _ => 0) varrhoV := by
          have := x2Norm_const_mul a (-1) (fun _ => 0) varrhoV
          simp only [mul_zero, abs_neg, abs_one, one_mul] at this; exact this
        rw [heq1, heq2, hsc] at h; exact h
      linarith only [h_split1, h_split2]
    have hx2_u : x2Norm a u0u (fun _ => 0) ≤ N_M0.eval a₀ * √I3 * P₀ ^ (-r_c) := by
      have h := x2Norm_tail_poly_le (a := a) (X₀ := 0) (M := N_M0.eval a₀ * P₀ ^ (-(C.H0 + C.H + 12))) 3 ha1 le_rfl
        (by have := N_M0.eval_nonneg ha₀0.le; positivity) hu0u_poly.contDiff.continuous.continuousOn continuousOn_const
        (fun x hx => by exfalso; linarith only [hx.1, hx.2])
        (fun x hx => by
          rw [abs_zero, add_zero]
          have h1x : 1 + x ≤ (1 + x) ^ 3 := le_self_pow₀ (by linarith only [hx]) (by norm_num)
          have hP0_le : P₀ ^ (-(C.H0 + C.H + 14)) ≤ P₀ ^ (-(C.H0 + C.H + 12)) :=
            Real.rpow_le_rpow_of_exponent_le hP₀1 (by linarith)
          have hvb : |VbaseU x| ≤ Cv * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
            have h := (hVb_bd x hx).1
            calc |VbaseU x| ≤ 1 * P₀ ^ (-(C.H0 + C.H + 14)) * (1 + x) := by rw [one_mul]; exact h
              _ ≤ Cv * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by gcongr
          have hrh : |varrhoU x| ≤ Nr.eval a₀ * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := (hrho_bd x hx).1
          have htri := abs_sub (VbaseU x) (varrhoU x)
          rw [hM0_eval]; linarith only [htri, hvb, hrh])
      have hgw0 : gw a 0 = 1 := by unfold gw; simp
      rw [hgw0, Real.sqrt_one, mul_one, add_zero, one_pow, mul_one] at h
      have hP_le : P₀ ^ (-(C.H0 + C.H + 12)) ≤ P₀ ^ (-r_c) :=
        Real.rpow_le_rpow_of_exponent_le hP₀1 (by dsimp only [r_c]; linarith)
      calc x2Norm a u0u (fun _ => 0) ≤ N_M0.eval a₀ * P₀ ^ (-(C.H0 + C.H + 12)) * √I3 := h
        _ = N_M0.eval a₀ * √I3 * P₀ ^ (-(C.H0 + C.H + 12)) := by ring
        _ ≤ N_M0.eval a₀ * √I3 * P₀ ^ (-r_c) := by have := N_M0.eval_nonneg ha₀0.le; gcongr
    have hx2_VbV : x2Norm a (fun _ => 0) VbaseV ≤
        Cv * (1 + (C.Xc + 1)) * √I1 * (Np1.eval a₀ + 1) ^ kv * P₀ ^ (-r_c) := by
      have h := x2Norm_tail_poly_le (a := a) (X₀ := C.Xc + 1) (M := Cv * P₀ ^ 2) 1 ha1
        (by linarith only [C.hXc_pos]) (by positivity) continuousOn_const hVbV_poly.contDiff.continuous.continuousOn
        (fun x hx => ⟨rfl, hVbV_zXc1 x ⟨hx.1.le, hx.2.le⟩⟩)
        (fun x hx => by
          rw [abs_zero, zero_add, pow_one]
          have hbd := (hVb_bd x (by linarith only [hx, C.hXc_pos])).2.2.2
          linarith only [hbd, abs_nonneg (deriv VbaseV x), abs_nonneg (deriv (deriv VbaseV) x)])
      have hgw := sqrt_gw_le_rpow_of_H1 (X₀ := C.Xc + 1) ha₀0 ha_ge hP₀0 (Np1.eval_nonneg ha₀0.le) hH1₀ hr_v_nn hXc1_sq
      have hP_cancel : P₀ ^ 2 * P₀ ^ (-r_v) ≤ P₀ ^ (-r_c) := by
        rw [← Real.rpow_two P₀, ← Real.rpow_add hP₀0]
        exact Real.rpow_le_rpow_of_exponent_le hP₀1 (by dsimp only [r_v, r_c]; linarith)
      rw [pow_one] at h
      calc x2Norm a (fun _ => 0) VbaseV
          ≤ Cv * P₀ ^ 2 * (1 + (C.Xc + 1)) * √I1 * √(gw a (C.Xc + 1)) := h
        _ ≤ Cv * P₀ ^ 2 * (1 + (C.Xc + 1)) * √I1 * ((Np1.eval a₀ + 1) ^ kv * P₀ ^ (-r_v)) :=
            mul_le_mul_of_nonneg_left hgw (by have := C.hXc_pos; positivity)
        _ = Cv * (1 + (C.Xc + 1)) * √I1 * (Np1.eval a₀ + 1) ^ kv * (P₀ ^ 2 * P₀ ^ (-r_v)) := by ring
        _ ≤ Cv * (1 + (C.Xc + 1)) * √I1 * (Np1.eval a₀ + 1) ^ kv * P₀ ^ (-r_c) :=
            mul_le_mul_of_nonneg_left hP_cancel (by have := C.hXc_pos; have := Np1.eval_nonneg ha₀0.le; positivity)
    have hx2_rV : x2Norm a (fun _ => 0) varrhoV ≤
        Nr.eval a₀ * (1 + C.Xc) * √I1 * (Np1.eval a₀ + 1) ^ kc * P₀ ^ (-r_c) := by
      have h := x2Norm_tail_poly_le (a := a) (X₀ := C.Xc) (M := Nr.eval a₀) 1 ha1
        C.hXc_pos.le (Nr.eval_nonneg ha₀0.le) continuousOn_const hrv_poly.contDiff.continuous.continuousOn
        (fun x hx => ⟨rfl, hrv_zXc x ⟨hx.1.le, hx.2.le⟩⟩)
        (fun x hx => by
          rw [abs_zero, zero_add, pow_one]
          exact (hrho_bd x (C.hXc_pos.le.trans hx)).2.2.2.1)
      have hgw := sqrt_gw_le_rpow_of_H1 (X₀ := C.Xc) ha₀0 ha_ge hP₀0 (Np1.eval_nonneg ha₀0.le) hH1₀ hr_c_nn
        (by dsimp only [r_c]; linarith only [C.hXc_sq])
      rw [pow_one] at h
      calc x2Norm a (fun _ => 0) varrhoV
          ≤ Nr.eval a₀ * (1 + C.Xc) * √I1 * √(gw a C.Xc) := h
        _ ≤ Nr.eval a₀ * (1 + C.Xc) * √I1 * ((Np1.eval a₀ + 1) ^ kc * P₀ ^ (-r_c)) :=
            mul_le_mul_of_nonneg_left hgw (by have := C.hXc_pos; have := Nr.eval_nonneg ha₀0.le; positivity)
        _ = _ := by ring
    have hX1 : (1 : ℝ) ≤ 1 + C.Xc + 1 := by linarith only [C.hXc_pos]
    have hX14 : 1 + (C.Xc + 1) ≤ (1 + C.Xc + 1) ^ 4 := by
      have h1 : 1 + (C.Xc + 1) = 1 + C.Xc + 1 := by ring
      rw [h1]; exact le_self_pow₀ hX1 (by norm_num)
    have hXc4 : 1 + C.Xc ≤ (1 + C.Xc + 1) ^ 4 := (by linarith : 1 + C.Xc ≤ 1 + (C.Xc + 1)).trans hX14
    have h1_X4 : (1 : ℝ) ≤ (1 + C.Xc + 1) ^ 4 := one_le_pow₀ hX1
    have hI1_Ig : √I1 ≤ Ig := by dsimp only [Ig]; linarith only [Real.sqrt_nonneg I2, Real.sqrt_nonneg I3, Real.sqrt_nonneg I4]
    have hNp1_nn : 0 ≤ Np1.eval a₀ := Np1.eval_nonneg ha₀0.le
    have hN1_ge1 : (1 : ℝ) ≤ (Np1.eval a₀ + 1) ^ kc := one_le_pow₀ (by linarith only [hNp1_nn])
    have hN1_nn : 0 ≤ (Np1.eval a₀ + 1) ^ kc := by positivity
    have hN2_nn : 0 ≤ (Np1.eval a₀ + 1) ^ kv := by positivity
    have hM0_nn : 0 ≤ N_M0.eval a₀ := N_M0.eval_nonneg ha₀0.le
    have hNr_nn : 0 ≤ Nr.eval a₀ := Nr.eval_nonneg ha₀0.le
    have hCv_nn : 0 ≤ Cv := by linarith only [hCv1]
    have hXc_nn : 0 ≤ C.Xc := C.hXc_pos.le
    have hcoef_tot : N_M0.eval a₀ * √I3 + Cv * (1 + (C.Xc + 1)) * √I1 * (Np1.eval a₀ + 1) ^ kv +
        Nr.eval a₀ * (1 + C.Xc) * √I1 * (Np1.eval a₀ + 1) ^ kc ≤ N_u0.eval a₀ := by
      rw [hNu0_eval]
      have ha2 : Cv * (1 + (C.Xc + 1)) * √I1 * (Np1.eval a₀ + 1) ^ kv ≤
          Ig * (1 + C.Xc + 1) ^ 4 * N_M0.eval a₀ * (Np1.eval a₀ + 1) ^ kv := by
        have hCv_le : Cv ≤ N_M0.eval a₀ := by rw [hM0_eval]; linarith only [hNr_nn]
        calc Cv * (1 + (C.Xc + 1)) * √I1 * (Np1.eval a₀ + 1) ^ kv
            = √I1 * (1 + (C.Xc + 1)) * Cv * (Np1.eval a₀ + 1) ^ kv := by ring
          _ ≤ Ig * (1 + C.Xc + 1) ^ 4 * N_M0.eval a₀ * (Np1.eval a₀ + 1) ^ kv := by gcongr
      have hI13_Ig : √I3 + √I1 ≤ Ig := by
        dsimp only [Ig]; linarith only [Real.sqrt_nonneg I2, Real.sqrt_nonneg I4]
      have ha13 : N_M0.eval a₀ * √I3 + Nr.eval a₀ * (1 + C.Xc) * √I1 * (Np1.eval a₀ + 1) ^ kc ≤
          Ig * (1 + C.Xc + 1) ^ 4 * N_M0.eval a₀ * (Np1.eval a₀ + 1) ^ kc := by
        have hNr_le : Nr.eval a₀ ≤ N_M0.eval a₀ := by rw [hM0_eval]; linarith only [hCv1]
        have hb1 : N_M0.eval a₀ * √I3 ≤ √I3 * (1 + C.Xc + 1) ^ 4 * N_M0.eval a₀ * (Np1.eval a₀ + 1) ^ kc := by
          calc N_M0.eval a₀ * √I3 = √I3 * 1 * N_M0.eval a₀ * 1 := by ring
            _ ≤ √I3 * (1 + C.Xc + 1) ^ 4 * N_M0.eval a₀ * (Np1.eval a₀ + 1) ^ kc := by gcongr
        have hb3 : Nr.eval a₀ * (1 + C.Xc) * √I1 * (Np1.eval a₀ + 1) ^ kc ≤
            √I1 * (1 + C.Xc + 1) ^ 4 * N_M0.eval a₀ * (Np1.eval a₀ + 1) ^ kc := by
          calc Nr.eval a₀ * (1 + C.Xc) * √I1 * (Np1.eval a₀ + 1) ^ kc
              = √I1 * (1 + C.Xc) * Nr.eval a₀ * (Np1.eval a₀ + 1) ^ kc := by ring
            _ ≤ √I1 * (1 + C.Xc + 1) ^ 4 * N_M0.eval a₀ * (Np1.eval a₀ + 1) ^ kc := by gcongr
        have hcomb := mul_le_mul_of_nonneg_right hI13_Ig
          (show 0 ≤ (1 + C.Xc + 1) ^ 4 * N_M0.eval a₀ * (Np1.eval a₀ + 1) ^ kc by positivity)
        linarith only [hb1, hb3, hcomb]
      linarith only [ha13, ha2]
    have hmul := mul_le_mul_of_nonneg_right hcoef_tot (Real.rpow_nonneg hP₀0.le (-r_c))
    linarith only [h1, hx2_u, hx2_VbV, hx2_rV, hmul]
  -- Central mode coefficient bounds
  have hpsi0_u0 : ∀ i ∈ centralModes, |S₀.psiFn i u0u u0v| ≤ Npsi.eval a₀ * x2Norm a₀ u0u u0v := fun i _ =>
    (psiFn_abs_le_opNorm_x2Norm S₀ i
      (memLp_poly_of_contOn ha₀0 hu0u_poly.contDiff.continuous.continuousOn hu0u_poly.poly0)
      (memLp_poly_of_contOn ha₀0 hu0v_poly.contDiff.continuous.continuousOn hu0v_poly.poly0)).trans
      (mul_le_mul_of_nonneg_right ((hpsi β₀ hβ₀ hβ_psi0).1 i) (x2Norm_nonneg _ _ _))
  have hpsi0_P2 : ∀ i ∈ centralModes, |S₀.psiFn i u0u u0v| ≤ P₀ ^ 2 * x2Norm a₀ u0u u0v := fun i hi =>
    (hpsi0_u0 i hi).trans (mul_le_mul_of_nonneg_right
      (hNpsi0_le_P0.trans (le_self_pow₀ hP₀1 (by norm_num))) (x2Norm_nonneg _ _ _))
  have hX1_4 : (1 : ℝ) ≤ (1 + C.Xc + 1) ^ 4 := one_le_pow₀ (by linarith only [C.hXc_pos])
  have hX1Cv : (1 : ℝ) ≤ (1 + C.Xc + 1) ^ 4 * (1 + Cv) :=
    one_le_mul_of_one_le_of_one_le hX1_4 (by linarith only [hCv1])
  have hBigConst : (1 : ℝ) ≤ Ig * (1 + C.Xc + 1) ^ 4 * (1 + Cv) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hIg_ge1 hX1_4) (by linarith only [hCv1])
  have hpsi0_small : ∀ i ∈ centralModes,
      |S₀.psiFn i u0u u0v| * (384 * (1 + √I2) * (Nc.eval a₀ + 1)) ≤ P₀ * P₀ ^ (-r_c) := by
    intro i hi
    have hci : |S₀.psiFn i u0u u0v| ≤ Npsi.eval a₀ * N_u0.eval a₀ * P₀ ^ (-r_c) := by
      calc |S₀.psiFn i u0u u0v| ≤ Npsi.eval a₀ * x2Norm a₀ u0u u0v := hpsi0_u0 i hi
        _ ≤ Npsi.eval a₀ * (N_u0.eval a₀ * P₀ ^ (-r_c)) :=
            mul_le_mul_of_nonneg_left (hx2_u0_all a₀ le_rfl) (Npsi.eval_nonneg ha₀0.le)
        _ = _ := by ring
    have h1I2 : 1 + √I2 ≤ Ig := by
      dsimp only [Ig]; linarith only [Real.sqrt_nonneg I1, Real.sqrt_nonneg I3, Real.sqrt_nonneg I4]
    have hprod_le : (Npsi.eval a₀ * N_u0.eval a₀) * (384 * (1 + √I2) * (Nc.eval a₀ + 1)) ≤ 16 * N_big.eval a₀ := by
      simp only [N_big, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
      have hNpsi_nn := Npsi.eval_nonneg ha₀0.le
      have hNu0_nn := N_u0.eval_nonneg ha₀0.le
      have hNc_nn := Nc.eval_nonneg ha₀0.le
      have hM0_nn := N_M0.eval_nonneg ha₀0.le
      have h1a : 384 * (1 + √I2) ≤ 16 * (10 ^ 5 * Ig * (1 + C.Xc + 1) ^ 4 * (1 + Cv)) := by
        nlinarith only [h1I2, hIg_ge1, hX1Cv]
      have h1b : N_u0.eval a₀ ≤ N_u0.eval a₀ + N_M0.eval a₀ := by linarith only [hM0_nn]
      have h1c : Npsi.eval a₀ ≤ Npsi.eval a₀ + 1 := by linarith
      have hsum_nn : 0 ≤ N_u0.eval a₀ + N_M0.eval a₀ := add_nonneg hNu0_nn hM0_nn
      calc (Npsi.eval a₀ * N_u0.eval a₀) * (384 * (1 + √I2) * (Nc.eval a₀ + 1))
          = (384 * (1 + √I2)) * (N_u0.eval a₀ * (Npsi.eval a₀ * (Nc.eval a₀ + 1))) := by ring
        _ ≤ (16 * (10 ^ 5 * Ig * (1 + C.Xc + 1) ^ 4 * (1 + Cv))) *
              ((N_u0.eval a₀ + N_M0.eval a₀) * ((Npsi.eval a₀ + 1) * (Nc.eval a₀ + 1))) := by gcongr
        _ = _ := by ring
    have hcoef_le : (Npsi.eval a₀ * N_u0.eval a₀) * (384 * (1 + √I2) * (Nc.eval a₀ + 1)) ≤ P₀ :=
      hprod_le.trans hNbig_le_P0
    have hfac_nn : 0 ≤ 384 * (1 + √I2) * (Nc.eval a₀ + 1) := by have := Nc.eval_nonneg ha₀0.le; positivity
    calc |S₀.psiFn i u0u u0v| * (384 * (1 + √I2) * (Nc.eval a₀ + 1))
        ≤ (Npsi.eval a₀ * N_u0.eval a₀ * P₀ ^ (-r_c)) * (384 * (1 + √I2) * (Nc.eval a₀ + 1)) :=
          mul_le_mul_of_nonneg_right hci hfac_nn
      _ = ((Npsi.eval a₀ * N_u0.eval a₀) * (384 * (1 + √I2) * (Nc.eval a₀ + 1))) * P₀ ^ (-r_c) := by ring
      _ ≤ P₀ * P₀ ^ (-r_c) := mul_le_mul_of_nonneg_right hcoef_le (Real.rpow_nonneg hP₀0.le _)
  -- Now prove the `∀ β ≥ β₀` conclusions
  refine ⟨hu0u_poly, hu0v_poly, hpsi0_P2, hpsi0_small, fun β hβ hβ_ge => ?_⟩
  let a := refA ν β
  let P := refP ν β
  let D := Φ.PF.coupled β hβ
  let S := Φ.PF.five β hβ
  have ⟨ha_mono, hP_mono⟩ := hmono β₀ β hβ_mono' hβ_ge
  have hCF := hcf β (hβ_cf0.trans hβ_ge) ν hνI
  have ha50 : (50000 : ℝ) ≤ a := hCF.ha
  have ha0 : 0 < a := by linarith only [ha50]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have ha_le_P : a ≤ P := by
    have h1 : Real.exp (a / 2) ≤ P := hCF.hexpP
    have h3 : 1 + a / 2 + (a / 2) ^ 2 / 2 ≤ Real.exp (a / 2) := by
      have := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ a / 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this]
    nlinarith only [h1, h3, ha50]
  have hP_c0 : |innerC0| + 1 ≤ P := by
    have h1 : Real.exp (2 * |innerC0| + 4) ≤ β := hβ_c0.trans hβ_ge
    have h2 : 2 * |innerC0| + 4 + 1 ≤ Real.exp (2 * |innerC0| + 4) := by
      linarith only [Real.add_one_le_exp (2 * |innerC0| + 4)]
    have h3 : β ≤ P := hCF.hPβ
    linarith only [h1, h2, h3, abs_nonneg innerC0]
  have hμ_le_P : refMu ν β ≤ P := by
    have hμa : refMu ν β / a ≤ 1 / 4 := (hhp β (hβ_hp0.trans hβ_ge) ν hνI).1
    have h1 : refMu ν β ≤ a / 4 := by have := (div_le_iff₀ ha0).mp hμa; linarith only [this]
    linarith only [h1, ha_le_P, ha0]
  have hNcen_le_P : N_cen.eval a ≤ P := by
    have ha_ge_A : A_req ≤ a := ha₀_ge_A.trans ha_mono
    have h1 := hA_cen a ((le_max_right _ _).trans ha_ge_A)
    have h2 : Real.exp (a / 2) ≤ P := hCF.hexpP
    linarith only [h1, h2]
  have hPP₀ : 1 ≤ P / P₀ := (one_le_div hP₀0).mpr hP_mono
  have hKout_nn : 0 ≤ cutPoint C.Kout P := by
    unfold cutPoint
    have hKout_pos : 0 < C.Kout := by
      rw [C.hKout_eq]; have := C.hKin_gt_prof; have := C.hH; have := abs_nonneg innerC0; linarith
    have h1 : innerC0 / P ≤ 1 := by
      rw [div_le_one hP0]; have := le_abs_self innerC0; linarith only [this, hP_c0]
    have h2 : 0 ≤ C.Kout * Real.log P / P := by have := Real.log_nonneg hP1; positivity
    have heq : (C.Kout * Real.log P - innerC0) / P = C.Kout * Real.log P / P - innerC0 / P := by ring
    linarith only [h1, h2, heq]
  have hpin_u0 : pinFnAt wPin ν β u0u u0v = 0 :=
    pinFnAt_eq_zero_of_support Φ.hwPin hP0 hP_c0 fun x hx =>
      hu0v_zXc x ⟨hx.1, hx.2.trans (by linarith only [C.five_lt_Xc])⟩
  have hx2_u0 : x2Norm a u0u u0v ≤ N_u0.eval a₀ * P₀ ^ (-r_c) := hx2_u0_all a ha_mono
  have hu0_px : P * |pinFnAt wPin ν β u0u u0v| + √P * x2Norm a u0u u0v ≤
      (1 / 4) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by
    rw [hpin_u0, abs_zero, mul_zero, zero_add]
    have hsqrt : √P = P₀ ^ (1 / 2 : ℝ) * (P / P₀) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.div_rpow hP0.le hP₀0.le,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hP₀0 _).ne']
    have hrat : (P / P₀) ^ (1 / 2 : ℝ) ≤ (P / P₀) ^ (C.H + 4) :=
      Real.rpow_le_rpow_of_exponent_le hPP₀ (by linarith only [C.hH])
    have hP_exp : P₀ ^ (1 / 2 : ℝ) * P₀ ^ (-r_c) ≤ P₀ ^ (-1 : ℝ) * P₀ ^ (-C.H0) := by
      rw [← Real.rpow_add hP₀0, ← Real.rpow_add hP₀0]
      exact Real.rpow_le_rpow_of_exponent_le hP₀1 (by dsimp only [r_c]; linarith only [C.hH])
    have hNu0_le_Nbig : N_u0.eval a₀ ≤ N_big.eval a₀ := by
      have h1 : (1 : ℝ) ≤ 10 ^ 5 * Ig * (1 + C.Xc + 1) ^ 4 * (1 + Cv) := by linarith only [hBigConst]
      have h2 : N_u0.eval a₀ ≤ N_u0.eval a₀ + N_M0.eval a₀ := by linarith only [N_M0.eval_nonneg ha₀0.le]
      have hnn := N_u0.eval_nonneg ha₀0.le
      calc N_u0.eval a₀ = 1 * N_u0.eval a₀ := (one_mul _).symm
        _ ≤ (10 ^ 5 * Ig * (1 + C.Xc + 1) ^ 4 * (1 + Cv)) * (N_u0.eval a₀ + N_M0.eval a₀) := by
            have : 0 ≤ N_u0.eval a₀ + N_M0.eval a₀ := add_nonneg hnn (N_M0.eval_nonneg ha₀0.le); gcongr
        _ ≤ N_big.eval a₀ := hNbig_ge
    have hN_P0 : N_u0.eval a₀ * P₀ ^ (-1 : ℝ) ≤ 1 / 4 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hP₀0]
      linarith only [hNu0_le_Nbig, hNbig_le_P0, hNbig_nn]
    calc √P * x2Norm a u0u u0v
        ≤ (P₀ ^ (1 / 2 : ℝ) * (P / P₀) ^ (1 / 2 : ℝ)) * (N_u0.eval a₀ * P₀ ^ (-r_c)) := by
          rw [hsqrt]; exact mul_le_mul_of_nonneg_left hx2_u0 (by positivity)
      _ = (N_u0.eval a₀ * (P₀ ^ (1 / 2 : ℝ) * P₀ ^ (-r_c))) * (P / P₀) ^ (1 / 2 : ℝ) := by ring
      _ ≤ (N_u0.eval a₀ * (P₀ ^ (-1 : ℝ) * P₀ ^ (-C.H0))) * (P / P₀) ^ (C.H + 4) := by
          have := N_u0.eval_nonneg ha₀0.le; gcongr
      _ = (N_u0.eval a₀ * P₀ ^ (-1 : ℝ)) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by ring
      _ ≤ (1 / 4) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) :=
          mul_le_mul_of_nonneg_right hN_P0 (by positivity)
  obtain ⟨hPM, _, _, _⟩ := hpm β hβ (hβ_pm0.trans hβ_ge)
  obtain ⟨hmu_u0, hmv_u0, hdom_u0, hS7_u0⟩ := artOp_res_pointwise_S7 S hPM hu0u_poly hu0v_poly
  -- Common `u0` pointwise bounds for every `lamStar ∈ [a/2, 3a]`
  have hu0_C2 : ∀ x ≥ 0,
      |u0u x| ≤ N_M0.eval a₀ * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 ∧
      |deriv u0u x| + |x * deriv u0u x| ≤ N_M0.eval a₀ * P₀ ^ (-(C.H0 + C.H + 11)) * (1 + x) ^ 3 ∧
      |deriv (deriv u0u) x| ≤ N_M0.eval a₀ * P₀ ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 3 := by
    intro x hx
    have hvb := hVb_bd x hx
    have hrh := hrho_bd x hx
    have h1x : 1 + x ≤ (1 + x) ^ 3 := le_self_pow₀ (by linarith only [hx]) (by norm_num)
    have h1x23 : (1 + x) ^ 2 ≤ (1 + x) ^ 3 := pow_le_pow_right₀ (by linarith only [hx]) (by norm_num)
    have hd1 : deriv u0u x = deriv VbaseU x - deriv varrhoU x :=
      ((hVbU_poly.contDiff.differentiable (by norm_num) x).hasDerivAt.fun_sub
        (hru_poly.contDiff.differentiable (by norm_num) x).hasDerivAt).deriv
    have hd2 : deriv (deriv u0u) x = deriv (deriv VbaseU) x - deriv (deriv varrhoU) x := by
      have hfun : deriv u0u = fun t => deriv VbaseU t - deriv varrhoU t := funext fun t =>
        ((hVbU_poly.contDiff.differentiable (by norm_num) t).hasDerivAt.fun_sub
          (hru_poly.contDiff.differentiable (by norm_num) t).hasDerivAt).deriv
      rw [hfun]
      exact ((hVbU_poly.contDiff1.differentiable one_ne_zero x).hasDerivAt.fun_sub
        (hru_poly.contDiff1.differentiable one_ne_zero x).hasDerivAt).deriv
    have hP0' : P₀ ^ (-(C.H0 + C.H + 14)) ≤ P₀ ^ (-(C.H0 + C.H + 12)) :=
      Real.rpow_le_rpow_of_exponent_le hP₀1 (by linarith)
    have hP1' : P₀ ^ (1 - (C.H0 + C.H + 14)) ≤ P₀ ^ (-(C.H0 + C.H + 11)) :=
      Real.rpow_le_rpow_of_exponent_le hP₀1 (by linarith)
    have hP2' : P₀ ^ (2 - (C.H0 + C.H + 14)) ≤ P₀ ^ (-(C.H0 + C.H + 10)) :=
      Real.rpow_le_rpow_of_exponent_le hP₀1 (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · have htri := abs_sub (VbaseU x) (varrhoU x)
      have h1 : |VbaseU x| ≤ Cv * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
        calc |VbaseU x| ≤ 1 * P₀ ^ (-(C.H0 + C.H + 14)) * (1 + x) := by rw [one_mul]; exact hvb.1
          _ ≤ Cv * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by gcongr
      rw [hM0_eval]; linarith only [htri, h1, hrh.1]
    · have ht1 : |deriv u0u x| ≤ |deriv VbaseU x| + |deriv varrhoU x| := by rw [hd1]; exact abs_sub _ _
      have ht2 : |x * deriv u0u x| ≤ |x * deriv VbaseU x| + |x * deriv varrhoU x| := by
        rw [hd1, mul_sub]; exact abs_sub _ _
      have h1 : |deriv VbaseU x| + |x * deriv VbaseU x| ≤ Cv * P₀ ^ (-(C.H0 + C.H + 11)) * (1 + x) ^ 3 :=
        hvb.2.1.trans (by gcongr)
      rw [hM0_eval]; linarith only [ht1, ht2, h1, hrh.2.1]
    · have ht := abs_sub (deriv (deriv VbaseU) x) (deriv (deriv varrhoU) x)
      rw [← hd2] at ht
      have h1 : |deriv (deriv VbaseU) x| ≤ Cv * P₀ ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 3 :=
        hvb.2.2.1.trans (by gcongr)
      rw [hM0_eval]; linarith only [ht, h1, hrh.2.2.1]
  have hcen_u0 : ∀ x ≥ 0,
      |(S.eig .weak + a) * S.psiFn .weak u0u u0v * S.phiU .weak x| +
      |(S.eig .amp + a) * S.psiFn .amp u0u u0v * S.phiU .amp x| +
      |(S.eig .weak + a) * S.psiFn .weak u0u u0v * S.phiV .weak x| +
      |(S.eig .amp + a) * S.psiFn .amp u0u u0v * S.phiV .amp x| ≤
        N_u0.eval a₀ * P ^ 2 * P₀ ^ (-r_c) * (1 + x) := by
    intro x hx
    have h1k : ∀ k ∈ centralModes,
        |(S.eig k + a) * S.psiFn k u0u u0v * S.phiU k x| +
        |(S.eig k + a) * S.psiFn k u0u u0v * S.phiV k x| ≤
          (1 / 2) * N_u0.eval a₀ * P ^ 2 * P₀ ^ (-r_c) * (1 + x) := by
      intro k hk
      simp only [abs_mul]; rw [← mul_add]
      have hek : |S.eig k + a| ≤ (Ml + 1) * a := by
        have h1 := heb β (hβ_eb0.trans hβ_ge)
        have h2 : |S.eig k| ≤ Ml * a := by
          rw [Φ.isNamed.eig_eq β hβ k]
          simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hk
          dsimp only [Ml]; rw [one_mul]
          rcases hk with rfl | rfl
          · linarith only [h1.2.2.2.1, ha0]
          · rw [abs_of_pos h1.2.2.1]; linarith only [h1.2.2.2.2.1, ha0]
        have htri := abs_add_le (S.eig k) a
        rw [abs_of_pos ha0] at htri; linarith only [htri, h2]
      have hpsik : |S.psiFn k u0u u0v| ≤ Npsi.eval a * (N_u0.eval a₀ * P₀ ^ (-r_c)) :=
        (psiFn_abs_le_opNorm_x2Norm S k hmu_u0 hmv_u0).trans
          (mul_le_mul ((hpsi β hβ (hβ_psi0.trans hβ_ge)).1 k) hx2_u0 (x2Norm_nonneg _ _ _) (Npsi.eval_nonneg ha0.le))
      have hphik := (hmb β hβ (hβ_mb0.trans hβ_ge) k x hx).1
      have hNpsi_nn : 0 ≤ Npsi.eval a := Npsi.eval_nonneg ha0.le
      have hNu0_nn : 0 ≤ N_u0.eval a₀ := N_u0.eval_nonneg ha₀0.le
      have ha_fac : 2 * ((Ml + 1) * a * Npsi.eval a * Cmb * a ^ nmb) ≤ P := by
        have h1 : a * a ^ nmb ≤ (1 + a) ^ (nmb + 1) := by
          rw [pow_succ, mul_comm]; exact pow_le_pow_left₀ ha0.le (by linarith only) (nmb + 1)
        have h2 : 2 * ((Ml + 1) * Cmb) ≤ 4 * (Ml + 1) * Cmb * Ig + 1 := by
          nlinarith only [hMl, hCmb1, hIg_ge1]
        have h3 : 2 * ((Ml + 1) * a * Npsi.eval a * Cmb * a ^ nmb) =
            (2 * ((Ml + 1) * Cmb)) * ((a * a ^ nmb) * Npsi.eval a) := by ring
        have h4 : (4 * (Ml + 1) * Cmb * Ig + 1) * ((1 + a) ^ (nmb + 1) * Npsi.eval a) = N_cen.eval a := by
          simp only [N_cen, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_oneAddPow, one_mul]
        rw [h3]
        exact (mul_le_mul h2 (mul_le_mul_of_nonneg_right h1 hNpsi_nn)
          (by positivity) (by positivity)).trans (h4 ▸ hNcen_le_P)
      calc |S.eig k + a| * |S.psiFn k u0u u0v| * (|S.phiU k x| + |S.phiV k x|)
          ≤ ((Ml + 1) * a) * (Npsi.eval a * (N_u0.eval a₀ * P₀ ^ (-r_c))) * (Cmb * a ^ nmb * P * (1 + x)) :=
            mul_le_mul (mul_le_mul hek hpsik (abs_nonneg _) (by positivity)) hphik (by positivity) (by positivity)
        _ = ((Ml + 1) * a * Npsi.eval a * Cmb * a ^ nmb) * (N_u0.eval a₀ * P * P₀ ^ (-r_c) * (1 + x)) := by ring
        _ ≤ (P / 2) * (N_u0.eval a₀ * P * P₀ ^ (-r_c) * (1 + x)) :=
            mul_le_mul_of_nonneg_right (by linarith only [ha_fac]) (by have := N_u0.eval_nonneg ha₀0.le; positivity)
        _ = (1 / 2) * N_u0.eval a₀ * P ^ 2 * P₀ ^ (-r_c) * (1 + x) := by ring
    linarith only [h1k .weak (by simp [centralModes]), h1k .amp (by simp [centralModes])]
  have hEf_u0v_hot : ∀ x ≥ 0,
      |profEvalE ν β x * (profF ν β x * u0v x)| ≤
        6 * N_M0.eval a₀ * P ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 2 := by
    intro x hx
    rcases lt_or_ge x C.Xc with hlt | hge
    · rw [hu0v_zXc x ⟨hx, hlt.le⟩, mul_zero, mul_zero, abs_zero]
      have := N_M0.eval_nonneg ha₀0.le; positivity
    · have hx5 : 5 < x := lt_of_lt_of_le C.five_lt_Xc hge
      obtain ⟨hyZ, hyZ0⟩ := hZ β (hβ_Z0.trans hβ_ge) ν hνI
      obtain ⟨F_rel, _⟩ := hR_rel β (hβ_R0.trans hβ_ge) ν hνI _ hyZ hyZ0
      obtain ⟨hμa, hhot⟩ := hhp β (hβ_hp0.trans hβ_ge) ν hνI
      have hlog_le : 20 * B_hot * Real.log P / P ≤ 1 := by
        have h1 := log_le_two_sqrt hP0
        have h2 : 40 * B_hot + 10 ≤ √P :=
          (hβ_log β (hβ_log0.trans hβ_ge)).trans (Real.sqrt_le_sqrt hCF.hPβ)
        rw [div_le_one hP0]; nlinarith only [h1, h2, Real.mul_self_sqrt hP0.le, hB_hot_pos]
      have hx_hot : aR β (mZero canonK canonK' β ν) + 20 * B_hot * Real.log P / P ≤ x := by
        linarith only [F_rel.hR2, hlog_le, hx5]
      obtain ⟨hf_h, _, _, hE_h⟩ := hhot x hx_hot
      have hf_le : |profF ν β x| ≤ P ^ (-B_hot) * (1 + x) := by
        have hfeq : profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
          unfold profF; rw [abs_of_nonneg hx]
        have hE_b := hE73 β (hβ_E0.trans hβ_ge) ν hνI x hx
        have hf_nn : 0 ≤ profF ν β x := nonneg_of_mul_nonneg_right hE_b.2.2.1 hE_b.1
        rw [abs_of_nonneg hf_nn, hfeq]
        have h1x : (1 + x) ^ (mMu canonK ν (mZero canonK canonK' β ν).2.2.2.1
            (mZero canonK canonK' β ν).2.2.1 / (mZero canonK canonK' β ν).2.2.2.1) ≤ 1 + x := by
          have h := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx] : (1 : ℝ) ≤ 1 + x)
            (hμa.trans (by norm_num : (1 / 4 : ℝ) ≤ 1))
          rwa [Real.rpow_one] at h
        exact hf_h.trans (mul_le_mul_of_nonneg_left h1x (Real.rpow_nonneg hP0.le _))
      have hE_le : profEvalE ν β x ≤ 6 * P ^ 2 := by
        have hEeq : profEvalE ν β x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
          unfold profEvalE profW; rw [abs_of_nonneg hx]
        rw [hEeq]; exact hE_h.trans (div_le_self (by positivity) (by nlinarith only [hx5]))
      have hu0v_le : |u0v x| ≤ N_M0.eval a₀ * P ^ 2 * (1 + x) := by
        have h1 := (hVb_bd x hx).2.2.2
        have h2 := (hrho_bd x hx).2.2.2.1
        have hvb : |VbaseV x| ≤ Cv * P ^ 2 * (1 + x) := by
          have h3 : |VbaseV x| ≤ Cv * P₀ ^ 2 * (1 + x) := by
            linarith only [h1, abs_nonneg (deriv VbaseV x), abs_nonneg (deriv (deriv VbaseV) x)]
          have hP2 : P₀ ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hP₀0.le hP_mono 2
          exact h3.trans (by gcongr)
        have hrh : |varrhoV x| ≤ Nr.eval a₀ * P ^ 2 * (1 + x) := by
          have h1P2 : (1 : ℝ) ≤ P ^ 2 := one_le_pow₀ hP1
          calc |varrhoV x| ≤ Nr.eval a₀ * 1 * (1 + x) := by rw [mul_one]; exact h2
            _ ≤ Nr.eval a₀ * P ^ 2 * (1 + x) := by have := Nr.eval_nonneg ha₀0.le; gcongr
        have htri := abs_sub (VbaseV x) (varrhoV x)
        rw [hM0_eval]; linarith only [htri, hvb, hrh]
      have hP_exp : P ^ 2 * P ^ (-B_hot) * P ^ 2 = P ^ (-(C.H0 + C.H + 10)) := by
        rw [← Real.rpow_two P, ← Real.rpow_add hP0, ← Real.rpow_add hP0]
        congr 1; dsimp only [B_hot]; ring
      rw [abs_mul, abs_mul, abs_of_pos (show 0 < profEvalE ν β x from Real.exp_pos _)]
      calc profEvalE ν β x * (|profF ν β x| * |u0v x|)
          ≤ (6 * P ^ 2) * ((P ^ (-B_hot) * (1 + x)) * (N_M0.eval a₀ * P ^ 2 * (1 + x))) :=
            mul_le_mul hE_le (mul_le_mul hf_le hu0v_le (abs_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = 6 * N_M0.eval a₀ * (P ^ 2 * P ^ (-B_hot) * P ^ 2) * (1 + x) ^ 2 := by ring
        _ = 6 * N_M0.eval a₀ * P ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 2 := by rw [hP_exp]
  refine ⟨hmu_u0, hmv_u0, hpin_u0, hu0_px, hdom_u0, fun lamStar hlam => ?_⟩
  have hlam_abs : |lamStar| ≤ 3 * a := by rw [abs_le]; constructor <;> linarith only [hlam.1, hlam.2, ha0]
  have hgu_u_part : ∀ x ≥ 0,
      |lamStar * u0u x| + |ν * deriv (deriv u0u) x| + |a * x * deriv u0u x| +
      |refMu ν β * u0u x| + |profEvalE ν β x * u0u x| + |ν⁻¹ * profEvalE ν β x * u0u x| ≤
        230 * N_M0.eval a₀ * P ^ 2 * P₀ ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 3 := by
    intro x hx
    obtain ⟨hu0, hu1, hu2⟩ := hu0_C2 x hx
    have hE := hE73 β (hβ_E0.trans hβ_ge) ν hνI x hx
    have hP0_12 : P₀ ^ (-(C.H0 + C.H + 12)) ≤ P₀ ^ (-(C.H0 + C.H + 10)) :=
      Real.rpow_le_rpow_of_exponent_le hP₀1 (by linarith)
    have hP0_11 : P₀ ^ (-(C.H0 + C.H + 11)) ≤ P₀ ^ (-(C.H0 + C.H + 10)) :=
      Real.rpow_le_rpow_of_exponent_le hP₀1 (by linarith)
    have hP12 : P ≤ P ^ 2 := le_self_pow₀ hP1 (by norm_num)
    have h1P2 : (1 : ℝ) ≤ P ^ 2 := one_le_pow₀ hP1
    have hu0' : |u0u x| ≤ N_M0.eval a₀ * P₀ ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 3 :=
      hu0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP0_12 (N_M0.eval_nonneg ha₀0.le)) (by positivity))
    have hxu1' : |x * deriv u0u x| ≤ N_M0.eval a₀ * P₀ ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 3 :=
      (by linarith only [hu1, abs_nonneg (deriv u0u x)] : |x * deriv u0u x| ≤ _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP0_11 (N_M0.eval_nonneg ha₀0.le)) (by positivity))
    set B0 : ℝ := N_M0.eval a₀ * P₀ ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 3
    have hB0_nn : 0 ≤ B0 := by have := N_M0.eval_nonneg ha₀0.le; positivity
    have ht1 : |lamStar * u0u x| ≤ 3 * P ^ 2 * B0 := by
      rw [abs_mul]; exact mul_le_mul (hlam_abs.trans (by nlinarith only [ha_le_P, hP12])) hu0' (abs_nonneg _) (by positivity)
    have ht2 : |ν * deriv (deriv u0u) x| ≤ 1 * P ^ 2 * B0 := by
      rw [abs_mul, abs_of_pos hν0, one_mul]; exact mul_le_mul (hν2.le.trans h1P2) hu2 (abs_nonneg _) (by positivity)
    have ht3 : |a * x * deriv u0u x| ≤ 1 * P ^ 2 * B0 := by
      rw [mul_assoc, abs_mul, abs_of_pos ha0]
      exact mul_le_mul (ha_le_P.trans (by linarith only [hP12])) hxu1' (abs_nonneg _) (by positivity)
    have ht4 : |refMu ν β * u0u x| ≤ 1 * P ^ 2 * B0 := by
      have hμpos : 0 < refMu ν β := hCF.hmu
      rw [abs_mul, abs_of_pos hμpos]; exact mul_le_mul (hμ_le_P.trans (by linarith only [hP12])) hu0' (abs_nonneg _) (by positivity)
    have ht5 : |profEvalE ν β x * u0u x| ≤ 73 * P ^ 2 * B0 := by
      rw [abs_mul, abs_of_pos hE.1]; exact mul_le_mul hE.2.1 hu0' (abs_nonneg _) (by positivity)
    have ht6 : |ν⁻¹ * profEvalE ν β x * u0u x| ≤ 146 * P ^ 2 * B0 := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_pos hE.1]
      exact mul_le_mul (by nlinarith only [hL2, hE.2.1, hE.1]) hu0' (abs_nonneg _) (by positivity)
    have hnn : 0 ≤ P ^ 2 * B0 := by positivity
    linarith only [ht1, ht2, ht3, ht4, ht5, ht6, hnn]
  have hA := u0_pieceA_bound S C ha₀0 hP₀1 hP1 ha_mono hP_mono ha1 ha_le_P hν0 hL2 hlam_abs
    hCv1 (Nr.eval_nonneg ha₀0.le) (Np1.eval_nonneg ha₀0.le) (N_M0.eval_nonneg ha₀0.le)
    (N_u0.eval_nonneg ha₀0.le) hNbig_nn hM0_eval hNu0_eval hNbig_ge hNbig_le_P0 hH1₀ hPM
    (fun x hx => hE73 β (hβ_E0.trans hβ_ge) ν hνI x hx)
    (fun _ => rfl) hu0u_poly hu0v_poly hVbV_poly hrv_poly hVbV_zXc1 hrv_zXc
    (fun x hx => (hVb_bd x hx).2.2.2) (fun x hx => (hrho_bd x hx).2.2.2)
    hgu_u_part hEf_u0v_hot hcen_u0
  obtain ⟨hS, hT⟩ := u0_pieceS_and_T_bound S C hP₀1 hP1 hP_mono hKout_nn
    hCv1 (N_M0.eval_nonneg ha₀0.le) (N_u0.eval_nonneg ha₀0.le) hNbig_nn
    hNbig_ge hNbig_le_P0 hu0v_poly hu0v_zXc hgu_u_part hEf_u0v_hot hcen_u0
  obtain ⟨hptU, hptV, hmeasU, hmeasV, hae1, hae2⟩ := hS7_u0 lamStar
  set resU := fun x => (ouRep D.ha (((lamStar : ℂ) • (R10.toLpOU a (fun x => (u0u x : ℂ)),
    R10.toLpOU a (fun x => (u0v x : ℂ))) - S.artOp ⟨_, hdom_u0⟩).1) |x|).re
  set resV := fun x => (ouRep D.ha (((lamStar : ℂ) • (R10.toLpOU a (fun x => (u0u x : ℂ)),
    R10.toLpOU a (fun x => (u0v x : ℂ))) - S.artOp ⟨_, hdom_u0⟩).2) |x|).re
  have hres_pos : ∀ x ≥ 0, resU x = artResPtU S lamStar u0u u0v x ∧
      resV x = artResPtV S lamStar u0u u0v x := fun x hx =>
    ⟨by rw [hptU x, abs_of_nonneg hx], by rw [hptV x, abs_of_nonneg hx]⟩
  have hx2_eq : x2Norm a resU resV = x2Norm a (artResPtU S lamStar u0u u0v) (artResPtV S lamStar u0u u0v) := by
    unfold x2Norm; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [(hres_pos x (mem_Ioi.mp hx).le).1, (hres_pos x (mem_Ioi.mp hx).le).2]
  obtain ⟨hfin, hnorm⟩ := isPrepFinite_and_prepFnNorm_le (a := a) (P := P) (H := C.H) (J := C.Jsp) (Kc := C.Kout)
    hP0.le (hx2_eq ▸ hA)
    (fun x hx => by rw [(hres_pos x hx.1).1, (hres_pos x hx.1).2]; exact hS x hx)
    (fun x hx => by rw [(hres_pos x (hKout_nn.trans hx)).1]; exact hT x hx)
  have hsum_le : √P * ((1 / 12) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) / √P) +
      (1 / 12) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) +
      P ^ C.H * ((1 / 12) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) / P ^ C.H) ≤
      (1 / 2) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hP0).ne', mul_div_cancel₀ _ (Real.rpow_pos_of_pos hP0 C.H).ne']
    have : 0 ≤ P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4) := by positivity
    linarith only [this]
  exact ⟨hA, hS, hT, hmeasU, hmeasV, hfin, hae1, hae2, hnorm.trans hsum_le⟩

end ThermoBlowup.Dyn.Final.F
