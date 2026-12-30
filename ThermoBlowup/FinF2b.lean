/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track F (File 2b): Sharp `C²` and `PolyC3Neumann` Bounds on `ϱ = sum - z`

Dedicated module for `varrho_C2_bounds_of_cutsK2`, split from `FinF2.lean` to keep per-file
peak RSS well below 5.5 GiB.
-/
import ThermoBlowup.FinF2

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.F

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.PF ThermoBlowup.Dyn.V
open ThermoBlowup.Dyn.Final.S
open ThermoBlowup.Modes
open ThermoBlowup.CentralCol
open ThermoBlowup.FrameCol
open ThermoBlowup.FastCol

/-! ### 3. Sharp `C²` and `PolyC3Neumann` bounds on `ϱ = sum - z` -/

set_option maxHeartbeats 1600000 in
/-- Sharp `C²` and `PolyC3Neumann` bounds on `ϱ = sum - z` (`ϱ_u` via `CutsK2` and `ϱ_v` via
`CentralCore`, `FrameCore`, `FastColumnNorms`, and `mode_bounds`). -/
theorem varrho_C2_bounds_of_cutsK2 {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} (hρ : 2 ≤ ρ) (C : CutsData) (hK2 : CutsK2 Φ.PF C)
    (M₀ Pf Pamp : PosPoly) (hPf : 1 ≤ Pf.coeff 0) (hPamp : 1 ≤ Pamp.coeff 0) :
    ∃ (Nr : PosPoly) (βstar : ℝ), Φ.β₁ ≤ βstar ∧
      ∀ β₀ (hβ₀ : Φ.β₁ ≤ β₀), βstar ≤ β₀ →
        ∀ α : Fin 4 → ℝ, InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
          let a₀ := refA ν β₀
          let P₀ := refP ν β₀
          let S₀ := Φ.PF.five β₀ hβ₀
          let sumU := fun x =>
            α 0 * S₀.chiU .frame1 x + α 1 * S₀.chiU .frame2 x +
              α 2 * S₀.chiU .fast x + α 3 * S₀.chiU .amp x
          let sumV := fun x =>
            α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x +
              α 2 * S₀.chiV .fast x + α 3 * S₀.chiV .amp x
          let z := familyZ Φ.PF C β₀ hβ₀ α
          let varrhoU := fun x => sumU x - z.1 x
          let varrhoV := fun x => sumV x - z.2 x
          PolyC3Neumann varrhoU ∧ PolyC3Neumann varrhoV ∧
          (∀ x ∈ Icc (0 : ℝ) 1, varrhoU x = 0) ∧
          (∀ x ∈ Icc (0 : ℝ) C.Xc, varrhoV x = 0) ∧
          (∀ x ≥ 0,
            |varrhoU x| ≤ Nr.eval a₀ * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 ∧
            |deriv varrhoU x| + |x * deriv varrhoU x| ≤ Nr.eval a₀ * P₀ ^ (-(C.H0 + C.H + 11)) * (1 + x) ^ 3 ∧
            |deriv (deriv varrhoU) x| ≤ Nr.eval a₀ * P₀ ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 3 ∧
            |varrhoV x| ≤ Nr.eval a₀ * (1 + x) ∧
            |deriv varrhoV x| + |deriv (deriv varrhoV) x| ≤ Nr.eval a₀ * P₀ ^ 4 * (1 + x) ^ 3) := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hω0 : 0 < omega0 ρ := by unfold omega0; linarith only [hp1]
  obtain ⟨M₁, M₂, hM₁, hM₂, hst1, hst2⟩ := smoothTransition_deriv12_bounds
  obtain ⟨NpK, NK, β_K2, _, hK2_spec⟩ := hK2
  obtain ⟨β_vp, _, hvp⟩ := frameVarpi_frame1_le_final Φ hρ NpK
  obtain ⟨β_pm, _, hpm⟩ := profile_and_modes_polyC3_final Φ
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β_hp, hhp⟩ := hot_profile_family canonColdFamily (B := 1) one_pos
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β_R, hR_rel⟩ := rel_facts canonColdFamily
  obtain ⟨β_E, hE73⟩ := profE_profEF_le_73_Psq
  obtain ⟨β_sm, _, hsm⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨Cmb, nmb, β_mb, hCmb1, hmb⟩ := Φ.isNamed.mode_bounds
  obtain ⟨β_cl, hcl⟩ := Φ.isNamed.columns_classical
  obtain ⟨Ml, β_eb, hMl, heb⟩ := Reg.eig_bounds Φ.isNamed.named ⟨hν1, hν2⟩
  -- CentralCore (`H = 0`), FrameCore (`H = 0, K = 2500`), FastPin
  obtain ⟨Kc₀, _, hccore⟩ := CentralCol.central_core_family hν1 hν2 Φ.isNamed.named.central
    Φ.hwPin.1.continuous Φ.hwPin.2.1 Φ.hwPin.2.2 (H := 0) le_rfl
  obtain ⟨_, _, Cc, nc, _, _, hCc1, β_cc, hcc⟩ := hccore Kc₀ le_rfl
  obtain ⟨_, _, Nfr, _, _, _, hNfr1, _, β_fr, hfr⟩ := FrameCol.frame_core_family
    Φ.hwPin.1.continuous Φ.hwPin.2.1 Φ.hwPin.2.2 (H := 0) le_rfl (K := 2500) (by norm_num)
  obtain ⟨_, _, _, _, β5, _, _, _, _, _, _, _, ht1, ht2, _⟩ :=
    PF.canonPF'_frozenall_five Φ.hL1 Φ.hL2 Φ.hwPin
  obtain ⟨β_e1, he1⟩ := Filter.eventually_atTop.mp (ht1.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 10)))
  obtain ⟨β_e2, he2⟩ := Filter.eventually_atTop.mp (ht2.eventually (Metric.ball_mem_nhds 2 (by norm_num : (0 : ℝ) < 1 / 10)))
  obtain ⟨Cf_pin, β_fp, hCf_pin1, _, hfp⟩ := fast_pinCoeff_bound_final Φ
  obtain ⟨Namp, β_ap, _, hap⟩ := amp_pinCoeff_bound_final Φ
  -- Cut-size threshold so `C.Kf * log P₀ + |innerC0| + 1 ≤ P₀` and `Kc₀ * log P₀ + |innerC0| ≤ P₀` and `2500 * log P₀ + |innerC0| ≤ P₀`
  set Kmax : ℝ := max (max C.Kf Kc₀) 2500
  have hKmax_pos : 0 < Kmax := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨β_log, hβ_log⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (2 * (Kmax + |innerC0| + 10)))
  -- Assemble single polynomial envelope `Nr`
  let Cst : ℝ := 100 * (1 + C.Xc + 1) * (1 + M₁ + M₂ + M₁ ^ 2)
  have hCst_pos : 0 < Cst := by dsimp only [Cst]; have := C.hXc_pos; positivity
  let Nr_u : PosPoly := (PosPoly.const (8 * Cst) (by positivity)).mul (NK.mul M₀)
  let N_v0 : PosPoly := M₀.mul
    (((PosPoly.oneAddPow (2 * Cc + 4 * Nfr + 20 + 2 * Cmb + 10 * Cf_pin) (by positivity) (max nc (max 9 nmb)))) )
  let N_v2 : PosPoly :=
    ((PosPoly.const (40000 * (1 + M₁ + M₂) * (1 + Cf_pin) * (1 + Ml)) (by positivity)).mul
      (M₀.mul ((PosPoly.oneAddPow Cmb (by positivity) (nmb + 1)).add
        (Namp.add (PosPoly.const 1 one_pos))))).add
      (N_v0.smulPos (1 + M₁ + M₂) (by positivity))
  let Nr : PosPoly := (Nr_u.add N_v0).add N_v2
  set βstar : ℝ :=
    max (max (max (max Φ.β₁ β_K2) (max β_vp β_pm)) (max (max β_cf β_hp) (max β_Z β_R)))
      (max (max (max β_E β_sm) (max β_mb (max β_cl β_eb)))
        (max (max (max β_cc β_fr) (max β_e1 β_e2)) (max (max β_fp β_ap) (max β_log (max (Real.exp (2 / C.Kf + 2)) 100)))))
  refine ⟨Nr, βstar,
    ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)),
    fun β₀ hβ₀ hβs α hα => ?_⟩
  -- Unpack all thresholds
  have h1 := (le_max_left _ _).trans hβs
  have h2 := (le_max_right _ _).trans hβs
  have hβ_K2' : β_K2 ≤ β₀ := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans h1
  have hβ_vp' : β_vp ≤ β₀ := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans h1
  have hβ_pm' : β_pm ≤ β₀ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans h1
  have hβ_cf' : β_cf ≤ β₀ := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans h1
  have hβ_hp' : β_hp ≤ β₀ := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans h1
  have hβ_Z' : β_Z ≤ β₀ := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h1
  have hβ_R' : β_R ≤ β₀ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h1
  have h21 := (le_max_left _ _).trans h2
  have h22 := (le_max_right _ _).trans h2
  have hβ_E' : β_E ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h21
  have hβ_sm' : β_sm ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h21
  have hβ_mb' : β_mb ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans h21
  have hβ_cl' : β_cl ≤ β₀ := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h21
  have hβ_eb' : β_eb ≤ β₀ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h21
  have hβ_cc' : β_cc ≤ β₀ := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans h22
  have hβ_fr' : β_fr ≤ β₀ := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans h22
  have hβ_e1' : β_e1 ≤ β₀ := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans h22
  have hβ_e2' : β_e2 ≤ β₀ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans h22
  have hβ_fp' : β_fp ≤ β₀ := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans h22
  have hβ_ap' : β_ap ≤ β₀ := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans h22
  have hβ_log' : β_log ≤ β₀ := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h22
  have hβ_exp : Real.exp (2 / C.Kf + 2) ≤ β₀ :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans h22
  have hβ_100 : 100 ≤ β₀ :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans h22
  -- Basic scale facts
  have hCF := hcf β₀ hβ_cf' ν hνI
  let a₀ := refA ν β₀
  let P₀ := refP ν β₀
  let S₀ := Φ.PF.five β₀ hβ₀
  let D₀ := Φ.PF.coupled β₀ hβ₀
  change InAlphaRange ρ M₀ Pf Pamp a₀ P₀ β₀ α at hα
  have ha50 : (50000 : ℝ) ≤ a₀ := hCF.ha
  have ha0 : 0 < a₀ := by linarith only [ha50]
  have ha1 : 1 ≤ a₀ := by linarith only [ha50]
  have hP8 : (10 : ℝ) ^ 8 ≤ P₀ := hCF.hPb
  have hP0 : 0 < P₀ := by linarith only [hP8]
  have hP1 : 1 ≤ P₀ := by linarith only [hP8]
  have hPβ : β₀ ≤ P₀ := hCF.hPβ
  have ha_le_P : a₀ ≤ P₀ := by
    have h1 : Real.exp (a₀ / 2) ≤ P₀ := hCF.hexpP
    have h3 : 1 + a₀ / 2 + (a₀ / 2) ^ 2 / 2 ≤ Real.exp (a₀ / 2) := by
      have := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ a₀ / 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this]
    nlinarith only [h1, h3, ha50]
  have hlogP_pos : 0 < Real.log P₀ := Real.log_pos (by linarith only [hP8])
  have hKmax_log : Kmax * Real.log P₀ + |innerC0| + 10 ≤ P₀ := by
    have h1 := log_le_two_sqrt hP0
    have h2 : 2 * (Kmax + |innerC0| + 10) ≤ √P₀ := by
      have h3 := hβ_log β₀ hβ_log'
      rw [← Real.sqrt_eq_rpow] at h3
      exact h3.trans (Real.sqrt_le_sqrt hPβ)
    have hsq := Real.mul_self_sqrt hP0.le
    have hs1 : 1 ≤ √P₀ := Real.one_le_sqrt.mpr hP1
    nlinarith only [h1, h2, hsq, hs1, hKmax_pos, abs_nonneg innerC0]
  have hZf_big : 2 ≤ C.Kf * Real.log P₀ := by
    have hl := Real.log_le_log (Real.exp_pos _) (hβ_exp.trans hPβ)
    rw [Real.log_exp] at hl
    have := mul_le_mul_of_nonneg_left hl C.hKf.le
    have heq : C.Kf * (2 / C.Kf + 2) = 2 + 2 * C.Kf := by field_simp [C.hKf.ne']
    linarith only [this, heq, C.hKf]
  -- Define `sumU, sumV, z, varrhoU, varrhoV`
  let sumU := fun x => α 0 * S₀.chiU .frame1 x + α 1 * S₀.chiU .frame2 x +
    α 2 * S₀.chiU .fast x + α 3 * S₀.chiU .amp x
  let sumV := fun x => α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x +
    α 2 * S₀.chiV .fast x + α 3 * S₀.chiV .amp x
  let Zf := C.Kf * Real.log P₀
  let κ₁ := kappa1Cutoff C.Xc
  let κ₂ := kappa2Cutoff Zf
  let ψu := fun x => 1 - κ₁ x * κ₂ (etaCoord P₀ x)
  let ψv := fun x => 1 - κ₁ x
  let z := familyZ Φ.PF C β₀ hβ₀ α
  let varrhoU := fun x => sumU x - z.1 x
  let varrhoV := fun x => sumV x - z.2 x
  have hru_eq : varrhoU = fun x => ψu x * sumU x := by
    funext x
    dsimp only [varrhoU, z, familyZ, truncOp, ψu, κ₁, κ₂, Zf, etaCoord, sumU, S₀, P₀]
    ring
  have hrv_eq : varrhoV = fun x => ψv x * sumV x := by
    funext x
    dsimp only [varrhoV, z, familyZ, truncOp, ψv, κ₁, sumV, S₀]
    ring
  -- 1. `PolyC3Neumann` for `sumU, sumV, varrhoU, varrhoV`
  obtain ⟨_, hFaU_p, hFaV_p, hphi_p⟩ := hpm β₀ hβ₀ hβ_pm'
  have hchi_p : ∀ i : ModeIdx, PolyC3Neumann (S₀.chiU i) ∧ PolyC3Neumann (S₀.chiV i) := fun i =>
    ⟨(hphi_p i).1.sub (hFaU_p.const_mul (S₀.pinCoeff i)),
     (hphi_p i).2.sub (hFaV_p.const_mul (S₀.pinCoeff i))⟩
  have hsumU_p : PolyC3Neumann sumU :=
    ((((hchi_p .frame1).1.const_mul _).add ((hchi_p .frame2).1.const_mul _)).add
      ((hchi_p .fast).1.const_mul _)).add ((hchi_p .amp).1.const_mul _)
  have hsumV_p : PolyC3Neumann sumV :=
    ((((hchi_p .frame1).2.const_mul _).add ((hchi_p .frame2).2.const_mul _)).add
      ((hchi_p .fast).2.const_mul _)).add ((hchi_p .amp).2.const_mul _)
  have hκ₁_cd : ContDiff ℝ ∞ κ₁ := (isKappa1_kappa1Cutoff C.Xc).1
  have hκ₂_cd : ContDiff ℝ ∞ (fun x => κ₂ (etaCoord P₀ x)) :=
    (isKappa2_kappa2Cutoff Zf).1.comp (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hzu_p : PolyC3Neumann z.1 := by
    have hcd : ContDiff ℝ 3 (fun x => κ₁ x * κ₂ (etaCoord P₀ x)) :=
      (hκ₁_cd.mul hκ₂_cd).of_le (by simp)
    have hz1_eq : z.1 = fun x => (κ₁ x * κ₂ (etaCoord P₀ x)) * sumU x := by
      funext x
      dsimp only [z, familyZ, truncOp, κ₁, κ₂, Zf, etaCoord, sumU, S₀, P₀]
    rw [hz1_eq]
    have hneu : deriv (fun x => κ₁ x * κ₂ (etaCoord P₀ x) * sumU x) 0 = 0 := by
      have hev : (fun x => κ₁ x * κ₂ (etaCoord P₀ x) * sumU x) =ᶠ[𝓝 (0 : ℝ)] sumU := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
        have hx1 : x ≤ 1 := by linarith only [(abs_lt.mp hx).2]
        have h1 : κ₁ x = 1 := (isKappa1_kappa1Cutoff C.Xc).2.2.1 x (by linarith only [hx1, C.five_lt_Xc])
        have h2 : κ₂ (etaCoord P₀ x) = 1 := by
          apply (isKappa2_kappa2Cutoff Zf).2.2.1
          have hmul : P₀ * (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hP0.le (by linarith only [hx1])
          have hc0 := innerC0_bounds
          unfold etaCoord; linarith only [hmul, hc0.2, hZf_big]
        rw [h1, h2, mul_one, one_mul]
      rw [hev.deriv_eq, hsumU_p.neumann]
    exact PolyC3Neumann.mul_of_support_left hcd (by linarith only [C.hXc_pos] : 0 ≤ C.Xc + 1)
      (fun x hx => by dsimp only [κ₁]; rw [(isKappa1_kappa1Cutoff C.Xc).2.2.2 x hx.le, zero_mul]) hneu hsumU_p.contDiff
  have hzv_p : PolyC3Neumann z.2 := by
    have hz2_eq : z.2 = fun x => κ₁ x * sumV x := by
      funext x
      dsimp only [z, familyZ, truncOp, κ₁, sumV, S₀]
    rw [hz2_eq]
    have hneu : deriv (fun x => κ₁ x * sumV x) 0 = 0 := by
      have hev : (fun x => κ₁ x * sumV x) =ᶠ[𝓝 (0 : ℝ)] sumV := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
        have h1 : κ₁ x = 1 := (isKappa1_kappa1Cutoff C.Xc).2.2.1 x (by linarith only [(abs_lt.mp hx).2, C.five_lt_Xc])
        rw [h1, one_mul]
      rw [hev.deriv_eq, hsumV_p.neumann]
    exact PolyC3Neumann.mul_of_support_left (hκ₁_cd.of_le (by simp)) (by linarith only [C.hXc_pos] : 0 ≤ C.Xc + 1)
      (fun x hx => (isKappa1_kappa1Cutoff C.Xc).2.2.2 x hx.le) hneu hsumV_p.contDiff
  have hru_poly : PolyC3Neumann varrhoU := hsumU_p.sub hzu_p
  have hrv_poly : PolyC3Neumann varrhoV := hsumV_p.sub hzv_p
  -- 2. Vanishing of `varrhoU` on `[0, 1]` and `varrhoV` on `[0, C.Xc]`
  have hru_zero_below : ∀ x ≥ 0, etaCoord P₀ x < Zf → varrhoU x = 0 ∧ deriv varrhoU x = 0 ∧ deriv (deriv varrhoU) x = 0 := by
    intro x hx hη
    have hopen : varrhoU =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      have hη_cont : Continuous (etaCoord P₀) :=
        continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
      have hxlt : x < C.Xc := by
        have h1 : x - 1 < (Zf - innerC0) / P₀ := (lt_div_iff₀ hP0).mpr (by unfold etaCoord at hη; linarith only [hη])
        have hKf_le : C.Kf ≤ Kmax := (le_max_left _ _).trans (le_max_left _ _)
        have h2 : (Zf - innerC0) / P₀ ≤ 1 := by
          rw [div_le_one hP0]
          have h3 : C.Kf * Real.log P₀ ≤ Kmax * Real.log P₀ := mul_le_mul_of_nonneg_right hKf_le hlogP_pos.le
          have hc0 : -innerC0 ≤ |innerC0| := neg_le_abs innerC0
          linarith only [h3, hc0, hKmax_log]
        linarith only [h1, h2, C.five_lt_Xc]
      filter_upwards [hη_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hη),
        isOpen_Iio.mem_nhds hxlt] with t ht1 ht2
      have ht1' : etaCoord P₀ t < Zf := ht1
      have h1 : κ₁ t = 1 := (isKappa1_kappa1Cutoff C.Xc).2.2.1 t (le_of_lt ht2)
      have h2 : κ₂ (etaCoord P₀ t) = 1 := (isKappa2_kappa2Cutoff Zf).2.2.1 _ (by dsimp only [Zf] at ht1' ⊢; linarith only [ht1', hZf_big])
      rw [hru_eq]; simp only [ψu, h1, h2]; ring
    have hd1 : deriv varrhoU =ᶠ[𝓝 x] fun _ => 0 := hopen.deriv.mono fun t ht => by rw [ht, deriv_const]
    exact ⟨hopen.self_of_nhds, hd1.self_of_nhds, by rw [hd1.deriv_eq, deriv_const]⟩
  have hru_zero01 : ∀ x ∈ Icc (0 : ℝ) 1, varrhoU x = 0 := fun x hx =>
    (hru_zero_below x hx.1 (by
      have hmul : P₀ * (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hP0.le (by linarith only [hx.2])
      unfold etaCoord; dsimp only [Zf]; linarith only [hmul, innerC0_bounds.2, hZf_big])).1
  have hrv_zero_below : ∀ x ≤ C.Xc, varrhoV x = 0 := fun x hx => by
    rw [hrv_eq]; dsimp only [ψv, κ₁]; rw [(isKappa1_kappa1Cutoff C.Xc).2.2.1 x hx]; ring
  -- 3. `α_i * θ_i` sum bound `≤ 8 * NK.eval a₀ * M₀.eval a₀`
  set Δ₀ := deltaScale M₀ ρ a₀ β₀
  have hΔ0_le : Δ₀ ≤ M₀.eval a₀ := by
    unfold Δ₀ deltaScale
    have h1 : β₀ ^ (1 - pExp ρ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hβ_100]) (by linarith only [hp1])
    exact mul_le_of_le_one_right (M₀.eval_nonneg ha0.le) h1
  have hPf_r : Pf.recip a₀ ≤ 1 := by unfold PosPoly.recip; exact inv_le_one_of_one_le₀ (hPf.trans (Pf.eval_ge_const ha0.le))
  have hPamp_r : Pamp.recip a₀ ≤ 1 := by unfold PosPoly.recip; exact inv_le_one_of_one_le₀ (hPamp.trans (Pamp.eval_ge_const ha0.le))
  have hvp_le : frameVarpi ν β₀ (S₀.eig .frame1) NpK ≤ P₀ ^ (omega0 ρ / 2) := hvp β₀ hβ₀ hβ_vp'
  have hsum_θ : ∀ x ≥ 0, Zf ≤ etaCoord P₀ x →
      |sumU x| + |deriv sumU x| + |deriv (deriv sumU) x| + |x * deriv sumU x| ≤
        8 * NK.eval a₀ * M₀.eval a₀ * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
    intro x hx hη
    have hK2_i := fun i (hi : i ∈ selectedModes) => hK2_spec β₀ hβ₀ hβ_K2' i hi x hx hη
    have hd_sumU : ∀ t, deriv sumU t =
        α 0 * deriv (S₀.chiU .frame1) t + α 1 * deriv (S₀.chiU .frame2) t +
        α 2 * deriv (S₀.chiU .fast) t + α 3 * deriv (S₀.chiU .amp) t := fun t => by
      have h0 := ((hchi_p .frame1).1.contDiff.differentiable (by norm_num) t).hasDerivAt.const_mul (α 0)
      have h1 := ((hchi_p .frame2).1.contDiff.differentiable (by norm_num) t).hasDerivAt.const_mul (α 1)
      have h2 := ((hchi_p .fast).1.contDiff.differentiable (by norm_num) t).hasDerivAt.const_mul (α 2)
      have h3 := ((hchi_p .amp).1.contDiff.differentiable (by norm_num) t).hasDerivAt.const_mul (α 3)
      exact (((h0.fun_add h1).fun_add h2).fun_add h3).deriv
    have hd2_sumU : deriv (deriv sumU) x =
        α 0 * deriv (deriv (S₀.chiU .frame1)) x + α 1 * deriv (deriv (S₀.chiU .frame2)) x +
        α 2 * deriv (deriv (S₀.chiU .fast)) x + α 3 * deriv (deriv (S₀.chiU .amp)) x := by
      rw [show deriv sumU = _ from funext hd_sumU]
      have h0 := ((hchi_p .frame1).1.contDiff1.differentiable one_ne_zero x).hasDerivAt.const_mul (α 0)
      have h1 := ((hchi_p .frame2).1.contDiff1.differentiable one_ne_zero x).hasDerivAt.const_mul (α 1)
      have h2 := ((hchi_p .fast).1.contDiff1.differentiable one_ne_zero x).hasDerivAt.const_mul (α 2)
      have h3 := ((hchi_p .amp).1.contDiff1.differentiable one_ne_zero x).hasDerivAt.const_mul (α 3)
      exact (((h0.fun_add h1).fun_add h2).fun_add h3).deriv
    -- Bound each `|α_k| * θ_k ≤ 2 * NK.eval a₀ * M₀.eval a₀`
    have hθ_sum :
        |α 0| * colScale ν β₀ NpK NK (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1 +
        |α 1| * colScale ν β₀ NpK NK (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2 +
        |α 2| * colScale ν β₀ NpK NK (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast +
        |α 3| * colScale ν β₀ NpK NK (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp ≤
        8 * NK.eval a₀ * M₀.eval a₀ := by
      have hNK_nn : 0 ≤ NK.eval a₀ := NK.eval_nonneg ha0.le
      have hM0_nn : 0 ≤ M₀.eval a₀ := M₀.eval_nonneg ha0.le
      have hΔ0_nn : 0 ≤ Δ₀ := mul_nonneg hM0_nn (Real.rpow_nonneg (by linarith only [hβ_100]) _)
      have ht0 : |α 0| * colScale ν β₀ NpK NK (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1 ≤
          2 * NK.eval a₀ * M₀.eval a₀ := by
        unfold colScale FiveModeData.pinCoeff; dsimp only; rw [S₀.hnorm_frame1, abs_one, mul_one]
        have hpow : P₀ ^ (-omega0 ρ) * P₀ ^ (omega0 ρ / 2) ≤ 1 := by
          rw [← Real.rpow_add hP0]
          exact Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hω0])
        have h1 : |α 0| * (NK.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame1) NpK) ≤
            (2 * (Δ₀ * P₀ ^ (-omega0 ρ))) * (NK.eval a₀ * P₀ ^ (omega0 ρ / 2)) :=
          mul_le_mul hα.1 (mul_le_mul_of_nonneg_left hvp_le hNK_nn)
            (mul_nonneg hNK_nn (by unfold frameVarpi; exact Real.rpow_nonneg (mul_nonneg (NpK.eval_nonneg ha0.le) hP0.le) _)) (by positivity)
        calc |α 0| * (NK.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame1) NpK)
            ≤ 2 * NK.eval a₀ * Δ₀ * (P₀ ^ (-omega0 ρ) * P₀ ^ (omega0 ρ / 2)) := by linarith only [h1]
          _ ≤ 2 * NK.eval a₀ * Δ₀ * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ ≤ 2 * NK.eval a₀ * M₀.eval a₀ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hΔ0_le (by positivity)
      have ht1 : |α 1| * colScale ν β₀ NpK NK (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2 ≤
          2 * NK.eval a₀ * M₀.eval a₀ := by
        unfold colScale FiveModeData.pinCoeff; dsimp only; rw [S₀.hnorm_frame2, abs_one, mul_one]
        have hΔb : deltaFlat ρ P₀ Δ₀ ≤ M₀.eval a₀ := by
          unfold deltaFlat
          exact (mul_le_of_le_one_right hΔ0_nn (Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hω0]))).trans hΔ0_le
        have h1 : |α 1| ≤ 2 * M₀.eval a₀ := hα.2.1.trans (by linarith only [hΔb])
        calc |α 1| * NK.eval a₀ ≤ (2 * M₀.eval a₀) * NK.eval a₀ := mul_le_mul_of_nonneg_right h1 hNK_nn
          _ = 2 * NK.eval a₀ * M₀.eval a₀ := by ring
      have ht2 : |α 2| * colScale ν β₀ NpK NK (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast ≤
          2 * NK.eval a₀ * M₀.eval a₀ := by
        unfold colScale; dsimp only
        have h1 : |α 2| ≤ 2 * M₀.eval a₀ / P₀ := by
          have h2 : 2 * Pf.recip a₀ * Δ₀ ≤ 2 * M₀.eval a₀ := by nlinarith only [hPf_r, hΔ0_le, hΔ0_nn, hM0_nn]
          exact hα.2.2.1.trans (div_le_div_of_nonneg_right h2 hP0.le)
        calc |α 2| * (NK.eval a₀ * P₀) ≤ (2 * M₀.eval a₀ / P₀) * (NK.eval a₀ * P₀) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 2 * NK.eval a₀ * M₀.eval a₀ := by field_simp [hP0.ne']
      have ht3 : |α 3| * colScale ν β₀ NpK NK (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp ≤
          2 * NK.eval a₀ * M₀.eval a₀ := by
        unfold colScale; dsimp only
        have h1 : |α 3| ≤ 2 * P₀ * M₀.eval a₀ := by
          have h2 : 2 * Pamp.recip a₀ * P₀ * Δ₀ ≤ 2 * P₀ * M₀.eval a₀ := by
            have h3 : Pamp.recip a₀ * Δ₀ ≤ M₀.eval a₀ := by nlinarith only [hPamp_r, hΔ0_le, hΔ0_nn, hM0_nn]
            nlinarith only [h3, hP0]
          exact hα.2.2.2.trans h2
        calc |α 3| * (NK.eval a₀ / P₀) ≤ (2 * P₀ * M₀.eval a₀) * (NK.eval a₀ / P₀) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 2 * NK.eval a₀ * M₀.eval a₀ := by field_simp [hP0.ne']
      linarith only [ht0, ht1, ht2, ht3]
    have habs4 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ℝ,
        |a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3| ≤ |a0| * |b0| + |a1| * |b1| + |a2| * |b2| + |a3| * |b3| := fun a0 a1 a2 a3 b0 b1 b2 b3 => by
      calc |a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3|
          ≤ |a0 * b0 + a1 * b1 + a2 * b2| + |a3 * b3| := abs_add_le _ _
        _ ≤ |a0 * b0 + a1 * b1| + |a2 * b2| + |a3 * b3| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ |a0 * b0| + |a1 * b1| + |a2 * b2| + |a3 * b3| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ = _ := by simp only [abs_mul]
    have h0 := habs4 (α 0) (α 1) (α 2) (α 3) (S₀.chiU .frame1 x) (S₀.chiU .frame2 x) (S₀.chiU .fast x) (S₀.chiU .amp x)
    have h1 := habs4 (α 0) (α 1) (α 2) (α 3) (deriv (S₀.chiU .frame1) x) (deriv (S₀.chiU .frame2) x) (deriv (S₀.chiU .fast) x) (deriv (S₀.chiU .amp) x)
    have h2 := habs4 (α 0) (α 1) (α 2) (α 3) (deriv (deriv (S₀.chiU .frame1)) x) (deriv (deriv (S₀.chiU .frame2)) x) (deriv (deriv (S₀.chiU .fast)) x) (deriv (deriv (S₀.chiU .amp)) x)
    have h3 : |x * deriv sumU x| ≤
        |α 0| * |dilOp (S₀.chiU .frame1) x| + |α 1| * |dilOp (S₀.chiU .frame2) x| +
        |α 2| * |dilOp (S₀.chiU .fast) x| + |α 3| * |dilOp (S₀.chiU .amp) x| := by
      rw [hd_sumU x]
      have heq : x * (α 0 * deriv (S₀.chiU .frame1) x + α 1 * deriv (S₀.chiU .frame2) x +
            α 2 * deriv (S₀.chiU .fast) x + α 3 * deriv (S₀.chiU .amp) x) =
          -(α 0 * dilOp (S₀.chiU .frame1) x + α 1 * dilOp (S₀.chiU .frame2) x +
            α 2 * dilOp (S₀.chiU .fast) x + α 3 * dilOp (S₀.chiU .amp) x) := by unfold dilOp; ring
      rw [heq, abs_neg]; exact habs4 _ _ _ _ _ _ _ _
    have hk0 := mul_le_mul_of_nonneg_left (hK2_i .frame1 (by simp [selectedModes])) (abs_nonneg (α 0))
    have hk1 := mul_le_mul_of_nonneg_left (hK2_i .frame2 (by simp [selectedModes])) (abs_nonneg (α 1))
    have hk2 := mul_le_mul_of_nonneg_left (hK2_i .fast (by simp [selectedModes])) (abs_nonneg (α 2))
    have hk3 := mul_le_mul_of_nonneg_left (hK2_i .amp (by simp [selectedModes])) (abs_nonneg (α 3))
    have hcomb : |sumU x| + |deriv sumU x| + |deriv (deriv sumU) x| + |x * deriv sumU x| ≤
        (|α 0| * colScale ν β₀ NpK NK (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1 +
         |α 1| * colScale ν β₀ NpK NK (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2 +
         |α 2| * colScale ν β₀ NpK NK (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast +
         |α 3| * colScale ν β₀ NpK NK (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp) *
        (P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3) := by
      have h1' : |deriv sumU x| ≤ |α 0| * |deriv (S₀.chiU .frame1) x| + |α 1| * |deriv (S₀.chiU .frame2) x| +
          |α 2| * |deriv (S₀.chiU .fast) x| + |α 3| * |deriv (S₀.chiU .amp) x| := by rw [hd_sumU x]; exact h1
      have h2' : |deriv (deriv sumU) x| ≤ |α 0| * |deriv (deriv (S₀.chiU .frame1)) x| +
          |α 1| * |deriv (deriv (S₀.chiU .frame2)) x| + |α 2| * |deriv (deriv (S₀.chiU .fast)) x| +
          |α 3| * |deriv (deriv (S₀.chiU .amp)) x| := by rw [hd2_sumU]; exact h2
      linarith only [h0, h1', h2', h3, hk0, hk1, hk2, hk3]
    exact hcomb.trans (by
      have := mul_le_mul_of_nonneg_right hθ_sum (by positivity : 0 ≤ P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3)
      linarith only [this])
  -- Derivative bounds on `ψu = 1 - κ₁ * (κ₂ ∘ η₀)`
  have hst_cd : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hκ₁_d1 : ∀ x, |deriv κ₁ x| ≤ M₁ := fun x => by
    have h := ((hst_cd.differentiable (by simp) _).hasDerivAt.comp x
      ((hasDerivAt_id' x).const_sub (C.Xc + 1))).deriv
    change |deriv (smoothTransition ∘ fun t => C.Xc + 1 - t) x| ≤ M₁
    rw [h, mul_neg_one, abs_neg]; exact hst1 _
  have hκ₁_d2 : ∀ x, |deriv (deriv κ₁) x| ≤ M₂ := fun x => by
    have hfun : deriv κ₁ = fun t => -deriv smoothTransition (C.Xc + 1 - t) := by
      funext t
      have h := ((hst_cd.differentiable (by simp) _).hasDerivAt.comp t
        ((hasDerivAt_id' t).const_sub (C.Xc + 1))).deriv
      change deriv (smoothTransition ∘ fun s => C.Xc + 1 - s) t = _
      rw [h]; ring
    rw [hfun]
    have hd1_st : ContDiff ℝ ∞ (deriv smoothTransition) := (contDiff_infty_iff_deriv.mp hst_cd).2
    have h := (((hd1_st.differentiable (by simp) _).hasDerivAt.comp x
      ((hasDerivAt_id' x).const_sub (C.Xc + 1))).fun_neg).deriv
    dsimp only [Function.comp_def] at h
    rw [h, mul_neg_one, neg_neg]; exact hst2 _
  have hκ₂_d1 : ∀ x, |deriv (fun t => κ₂ (etaCoord P₀ t)) x| ≤ M₁ * P₀ := fun x => by
    have hηd : HasDerivAt (fun t => 2 * Zf + 1 - etaCoord P₀ t) (-P₀) x := by
      have h1 : HasDerivAt (etaCoord P₀) P₀ x := by
        unfold etaCoord
        exact (((hasDerivAt_id' x).sub_const 1).const_mul P₀).const_add innerC0 |>.congr_deriv (by ring)
      exact h1.const_sub (2 * Zf + 1)
    have h := ((hst_cd.differentiable (by simp) _).hasDerivAt.comp x hηd).deriv
    change |deriv (smoothTransition ∘ fun t => 2 * Zf + 1 - etaCoord P₀ t) x| ≤ M₁ * P₀
    rw [h, abs_mul, abs_neg, abs_of_pos hP0]
    exact mul_le_mul_of_nonneg_right (hst1 _) hP0.le
  have hκ₂_d2 : ∀ x, |deriv (deriv (fun t => κ₂ (etaCoord P₀ t))) x| ≤ M₂ * P₀ ^ 2 := fun x => by
    have hfun : deriv (fun t => κ₂ (etaCoord P₀ t)) = fun t => -P₀ * deriv smoothTransition (2 * Zf + 1 - etaCoord P₀ t) := by
      funext t
      have hηd : HasDerivAt (fun s => 2 * Zf + 1 - etaCoord P₀ s) (-P₀) t := by
        have h1 : HasDerivAt (etaCoord P₀) P₀ t := by
          unfold etaCoord
          exact (((hasDerivAt_id' t).sub_const 1).const_mul P₀).const_add innerC0 |>.congr_deriv (by ring)
        exact h1.const_sub (2 * Zf + 1)
      have h := ((hst_cd.differentiable (by simp) _).hasDerivAt.comp t hηd).deriv
      change deriv (smoothTransition ∘ fun s => 2 * Zf + 1 - etaCoord P₀ s) t = _
      rw [h]; ring
    rw [hfun]
    have hd1_st : ContDiff ℝ ∞ (deriv smoothTransition) := (contDiff_infty_iff_deriv.mp hst_cd).2
    have hηd : HasDerivAt (fun s => 2 * Zf + 1 - etaCoord P₀ s) (-P₀) x := by
      have h1 : HasDerivAt (etaCoord P₀) P₀ x := by
        unfold etaCoord
        exact (((hasDerivAt_id' x).sub_const 1).const_mul P₀).const_add innerC0 |>.congr_deriv (by ring)
      exact h1.const_sub (2 * Zf + 1)
    have h := (((hd1_st.differentiable (by simp) _).hasDerivAt.comp x hηd).const_mul (-P₀)).deriv
    dsimp only [Function.comp_def] at h
    rw [h, show -P₀ * (deriv (deriv smoothTransition) (2 * Zf + 1 - etaCoord P₀ x) * -P₀) =
        deriv (deriv smoothTransition) (2 * Zf + 1 - etaCoord P₀ x) * P₀ ^ 2 by ring,
      abs_mul, abs_of_nonneg (sq_nonneg P₀)]
    exact mul_le_mul_of_nonneg_right (hst2 _) (sq_nonneg P₀)
  have hψu_d : ∀ x ≥ 0, |ψu x| ≤ 1 ∧ |deriv ψu x| ≤ 2 * M₁ * P₀ ∧
      |x * deriv ψu x| ≤ (C.Xc + 1) * (2 * M₁ * P₀) ∧
      |deriv (deriv ψu) x| ≤ (2 * M₂ + 2 * M₁ ^ 2) * P₀ ^ 2 := by
    intro x hx
    have hk1_01 := (isKappa1_kappa1Cutoff C.Xc).2.1 x
    have hk2_01 := (isKappa2_kappa2Cutoff Zf).2.1 (etaCoord P₀ x)
    have h0 : |ψu x| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith only [hk1_01.1, hk1_01.2, hk2_01.1, hk2_01.2]
    have hd1_eq : ∀ t, deriv ψu t = -(deriv κ₁ t * κ₂ (etaCoord P₀ t) + κ₁ t * deriv (fun s => κ₂ (etaCoord P₀ s)) t) := fun t => by
      have h := ((hκ₁_cd.differentiable (by simp) t).hasDerivAt.fun_mul
        (hκ₂_cd.differentiable (by simp) t).hasDerivAt).const_sub 1
      simpa only [ψu] using h.deriv
    have h1 : |deriv ψu x| ≤ 2 * M₁ * P₀ := by
      rw [hd1_eq x, abs_neg]
      have ha1' := abs_add_le (deriv κ₁ x * κ₂ (etaCoord P₀ x)) (κ₁ x * deriv (fun s => κ₂ (etaCoord P₀ s)) x)
      rw [abs_mul, abs_mul, abs_of_nonneg hk2_01.1, abs_of_nonneg hk1_01.1] at ha1'
      have hb1 : |deriv κ₁ x| * κ₂ (etaCoord P₀ x) ≤ M₁ * P₀ := by
        calc |deriv κ₁ x| * κ₂ (etaCoord P₀ x) ≤ M₁ * 1 := mul_le_mul (hκ₁_d1 x) hk2_01.2 hk2_01.1 hM₁
          _ = M₁ := mul_one _
          _ ≤ M₁ * P₀ := le_mul_of_one_le_right hM₁ hP1
      have hb2 : κ₁ x * |deriv (fun s => κ₂ (etaCoord P₀ s)) x| ≤ M₁ * P₀ := by
        calc κ₁ x * |deriv (fun s => κ₂ (etaCoord P₀ s)) x| ≤ 1 * (M₁ * P₀) :=
              mul_le_mul hk1_01.2 (hκ₂_d1 x) (abs_nonneg _) zero_le_one
          _ = M₁ * P₀ := one_mul _
      linarith only [ha1', hb1, hb2]
    have hx1 : |x * deriv ψu x| ≤ (C.Xc + 1) * (2 * M₁ * P₀) := by
      rcases le_or_gt x (C.Xc + 1) with hle | hgt
      · rw [abs_mul, abs_of_nonneg hx]
        exact mul_le_mul hle h1 (abs_nonneg _) (by linarith only [C.hXc_pos])
      · have hev : ψu =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          filter_upwards [lt_mem_nhds hgt] with t ht
          dsimp only [ψu, κ₁]; rw [(isKappa1_kappa1Cutoff C.Xc).2.2.2 t ht.le, zero_mul, sub_zero]
        rw [hev.deriv_eq, deriv_const, mul_zero, abs_zero]
        have := C.hXc_pos; positivity
    have h2 : |deriv (deriv ψu) x| ≤ (2 * M₂ + 2 * M₁ ^ 2) * P₀ ^ 2 := by
      have hκ₁'_cd : ContDiff ℝ ∞ (deriv κ₁) := (contDiff_infty_iff_deriv.mp hκ₁_cd).2
      have hκ₂'_cd : ContDiff ℝ ∞ (deriv (fun s => κ₂ (etaCoord P₀ s))) := (contDiff_infty_iff_deriv.mp hκ₂_cd).2
      have hd2_eq : deriv (deriv ψu) x =
          -(deriv (deriv κ₁) x * κ₂ (etaCoord P₀ x) + 2 * deriv κ₁ x * deriv (fun s => κ₂ (etaCoord P₀ s)) x +
            κ₁ x * deriv (deriv (fun s => κ₂ (etaCoord P₀ s))) x) := by
        conv_lhs => rw [show deriv ψu = _ from funext hd1_eq]
        have ha := (hκ₁'_cd.differentiable (by simp) x).hasDerivAt.fun_mul (hκ₂_cd.differentiable (by simp) x).hasDerivAt
        have hb := (hκ₁_cd.differentiable (by simp) x).hasDerivAt.fun_mul (hκ₂'_cd.differentiable (by simp) x).hasDerivAt
        have h := (ha.fun_add hb).fun_neg.deriv
        linarith only [h]
      rw [hd2_eq, abs_neg]
      have ht1 : |deriv (deriv κ₁) x * κ₂ (etaCoord P₀ x)| ≤ M₂ * P₀ ^ 2 := by
        rw [abs_mul, abs_of_nonneg hk2_01.1]
        calc |deriv (deriv κ₁) x| * κ₂ (etaCoord P₀ x) ≤ M₂ * 1 := mul_le_mul (hκ₁_d2 x) hk2_01.2 hk2_01.1 hM₂
          _ = M₂ := mul_one _
          _ ≤ M₂ * P₀ ^ 2 := le_mul_of_one_le_right hM₂ (one_le_pow₀ hP1)
      have ht2 : |2 * deriv κ₁ x * deriv (fun s => κ₂ (etaCoord P₀ s)) x| ≤ 2 * M₁ ^ 2 * P₀ ^ 2 := by
        rw [abs_mul, abs_mul, abs_two]
        calc 2 * |deriv κ₁ x| * |deriv (fun s => κ₂ (etaCoord P₀ s)) x|
            ≤ 2 * M₁ * (M₁ * P₀) := mul_le_mul (mul_le_mul_of_nonneg_left (hκ₁_d1 x) zero_le_two) (hκ₂_d1 x) (abs_nonneg _) (by positivity)
          _ = 2 * M₁ ^ 2 * P₀ := by ring
          _ ≤ 2 * M₁ ^ 2 * P₀ ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hP1 (by norm_num)) (by positivity)
      have ht3 : |κ₁ x * deriv (deriv (fun s => κ₂ (etaCoord P₀ s))) x| ≤ M₂ * P₀ ^ 2 := by
        rw [abs_mul, abs_of_nonneg hk1_01.1]
        calc κ₁ x * |deriv (deriv (fun s => κ₂ (etaCoord P₀ s))) x|
            ≤ 1 * (M₂ * P₀ ^ 2) := mul_le_mul hk1_01.2 (hκ₂_d2 x) (abs_nonneg _) zero_le_one
          _ = M₂ * P₀ ^ 2 := one_mul _
      have htri := (abs_add_le (deriv (deriv κ₁) x * κ₂ (etaCoord P₀ x) +
          2 * deriv κ₁ x * deriv (fun s => κ₂ (etaCoord P₀ s)) x)
          (κ₁ x * deriv (deriv (fun s => κ₂ (etaCoord P₀ s))) x)).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      linarith only [htri, ht1, ht2, ht3]
    exact ⟨h0, h1, hx1, h2⟩
  -- 4. Sharp bound on `|sumV x|` for `x ≥ C.Xc` (ZERO `P₀` factor!)
  have hsumV_hot_val : ∀ x ≥ C.Xc, |sumV x| ≤ N_v0.eval a₀ * (1 + x) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith only [hx, C.hXc_pos]
    have hx5 : 5 < x := lt_of_lt_of_le C.five_lt_Xc hx
    -- Hot profile `|refFaV ν β₀ x| ≤ 5` on `x ≥ C.Xc > 5`
    obtain ⟨hyZ, hyZ0⟩ := hZ β₀ hβ_Z' ν hνI
    obtain ⟨F_rel, _⟩ := hR_rel β₀ hβ_R' ν hνI _ hyZ hyZ0
    obtain ⟨_, hhot⟩ := hhp β₀ hβ_hp' ν hνI
    have hlog_le : 20 * 1 * Real.log P₀ / P₀ ≤ 1 := by
      have h1 := log_le_two_sqrt hP0
      have h2 : (10 : ℝ) ^ 4 ≤ √P₀ := by
        have hsq : ((10 : ℝ) ^ 4) ^ 2 ≤ P₀ := by linarith only [hP8]
        exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
      rw [div_le_one hP0]; nlinarith only [h1, h2, Real.mul_self_sqrt hP0.le]
    have hx_hot : aR β₀ (mZero canonK canonK' β₀ ν) + 20 * 1 * Real.log P₀ / P₀ ≤ x := by
      linarith only [F_rel.hR2, hlog_le, hx5]
    have hxw' : |x * profW' ν β₀ x| ≤ 3 := by
      have h1 := (hhot x hx_hot).2.2.1
      unfold profW'; simp only [hx0, ↓reduceIte]; exact h1
    have hFaV_le5 : |refFaV ν β₀ x| ≤ 5 := by
      unfold refFaV
      calc |-(x * profW' ν β₀ x) - 2| ≤ |-(x * profW' ν β₀ x)| + |2| := abs_sub _ _
        _ = |x * profW' ν β₀ x| + 2 := by rw [abs_neg, abs_two]
        _ ≤ 5 := by linarith only [hxw']
    -- Cutpoints `cutPoint Kc₀ P₀ ≤ 2 ≤ x` and `cutPoint 2500 P₀ ≤ 2 ≤ x`
    have hcut_le2 : ∀ K : ℝ, K ≤ Kmax → cutPoint K P₀ ≤ x := fun K hK => by
      unfold cutPoint
      have h1 : (K * Real.log P₀ - innerC0) / P₀ ≤ 1 := by
        rw [div_le_one hP0]
        have h2 := mul_le_mul_of_nonneg_right hK hlogP_pos.le
        have h3 : -innerC0 ≤ |innerC0| := neg_le_abs innerC0
        linarith only [h2, h3, hKmax_log]
      linarith only [h1, hx5]
    -- Mode `.amp` via `CentralCore.central_core_family`: `|S₀.chiV .amp x| ≤ (Cc * a₀^nc / P₀) * (1 + x)`
    have hamp_v : |α 3 * S₀.chiV .amp x| ≤ 2 * Cc * a₀ ^ nc * M₀.eval a₀ * (1 + x) := by
      obtain ⟨_, _, _, _, _, hall⟩ := hcc β₀ hβ_cc'
      have hS0 : ouRep D₀.ha (S₀.phi .amp : H2Space a₀).1 0 = 1 :=
        Complex.ext S₀.hnorm_amp (S₀.hphi_real .amp 0 le_rfl).1
      have hCB := (hall D₀ (S₀.eig .amp) (S₀.phi .amp) (S₀.hphi_eig .amp)
        (Or.inr ⟨Φ.isNamed.eig_eq β₀ hβ₀ .amp, hS0⟩)
        (R10.pinX D₀.ha wPin P₀ (profW' ν β₀) (S₀.phi .amp : H2Space a₀)) rfl).2.2.2
      have hchiV_c := (hCB.hot x (hcut_le2 Kc₀ ((le_max_right _ _).trans (le_max_left _ _)))).2.1
      have hchiV_eq : S₀.chiV .amp x =
          (ouRep D₀.ha (S₀.phi .amp : H2Space a₀).2 x -
            R10.pinX D₀.ha wPin P₀ (profW' ν β₀) (S₀.phi .amp : H2Space a₀) * (refFaV ν β₀ x : ℂ)).re := by
        unfold FiveModeData.chiV FiveModeData.phiV FiveModeData.pinCoeff
        dsimp only [P₀]
        rw [abs_of_nonneg hx0]; simp [Complex.sub_re, Complex.mul_re]
      have hchiV_le : |S₀.chiV .amp x| ≤ Cc * a₀ ^ nc / P₀ * (1 + x) := by
        rw [hchiV_eq]; exact (Complex.abs_re_le_norm _).trans hchiV_c
      have hα3 : |α 3| ≤ 2 * P₀ * M₀.eval a₀ := by
        have hΔ0_nn : 0 ≤ Δ₀ := mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg (by linarith only [hβ_100]) _)
        have h1 : Pamp.recip a₀ * Δ₀ ≤ M₀.eval a₀ := by nlinarith only [hPamp_r, hΔ0_le, hΔ0_nn, M₀.eval_nonneg ha0.le]
        exact hα.2.2.2.trans (by nlinarith only [h1, hP0])
      rw [abs_mul]
      calc |α 3| * |S₀.chiV .amp x| ≤ (2 * P₀ * M₀.eval a₀) * (Cc * a₀ ^ nc / P₀ * (1 + x)) :=
            mul_le_mul hα3 hchiV_le (abs_nonneg _) (by have := M₀.eval_nonneg ha0.le; positivity)
        _ = 2 * Cc * a₀ ^ nc * M₀.eval a₀ * (1 + x) := by field_simp [hP0.ne']
    -- Frame modes `.frame1`, `.frame2` via `FrameCore.frame_core_family`
    obtain ⟨_, _, _, _, _, hfr_all⟩ := hfr β₀ hβ_fr' ν hν1 hν2
    have hfr_v : ∀ j : ModeIdx, (j = .frame1 ∨ j = .frame2) →
        |S₀.chiV j x| ≤ (Nfr * a₀ ^ 9 + 5) * (1 + x) := by
      intro j hj
      have hne : (S₀.phi j : H2Space a₀) ≠ 0 := by
        intro h0; have := S₀.hbiorth j j; simp only [↓reduceIte, h0, map_zero] at this; exact zero_ne_one this
      have heig_rng : 9 / 10 * a₀ ≤ S₀.eig j ∧ S₀.eig j ≤ 3 * a₀ := by
        rcases hj with rfl | rfl
        · have hb := abs_lt.mp (by simpa [Real.dist_eq] using he1 β₀ hβ_e1')
          rw [Φ.eig_eq β₀ hβ₀ .frame1]
          change 9 / 10 * a₀ ≤ Canon.lam1 canonK canonK' ν β₀ ∧ Canon.lam1 canonK canonK' ν β₀ ≤ 3 * a₀
          exact ⟨by have := (lt_div_iff₀ ha0).mp (by linarith only [hb.1] : (9/10 : ℝ) < Canon.lam1 canonK canonK' ν β₀ / a₀); linarith only [this],
                 by have := (div_lt_iff₀ ha0).mp (by linarith only [hb.2] : Canon.lam1 canonK canonK' ν β₀ / a₀ < 3); linarith only [this]⟩
        · have hb := abs_lt.mp (by simpa [Real.dist_eq] using he2 β₀ hβ_e2')
          rw [Φ.eig_eq β₀ hβ₀ .frame2]
          change 9 / 10 * a₀ ≤ Canon.lam2 canonK canonK' ν β₀ ∧ Canon.lam2 canonK canonK' ν β₀ ≤ 3 * a₀
          exact ⟨by have := (lt_div_iff₀ ha0).mp (by linarith only [hb.1] : (9/10 : ℝ) < Canon.lam2 canonK canonK' ν β₀ / a₀); linarith only [this],
                 by have := (div_lt_iff₀ ha0).mp (by linarith only [hb.2] : Canon.lam2 canonK canonK' ν β₀ / a₀ < 3); linarith only [this]⟩
      have hFB := hfr_all D₀ (S₀.phi j) (S₀.eig j) (S₀.hphi_eig j) hne heig_rng.1 heig_rng.2
      have hc1 : S₀.pinCoeff j = 1 := by rcases hj with rfl | rfl; exact S₀.hnorm_frame1; exact S₀.hnorm_frame2
      have hcnorm : ‖R10.pinX D₀.ha wPin P₀ (profW' ν β₀) (S₀.phi j : H2Space a₀)‖ = 1 := by
        have hre : (R10.pinX D₀.ha wPin P₀ (profW' ν β₀) (S₀.phi j : H2Space a₀)).re = 1 := hc1
        have him : (R10.pinX D₀.ha wPin P₀ (profW' ν β₀) (S₀.phi j : H2Space a₀)).im = 0 := by
          unfold R10.pinX R10.pinRawX R10.pinRawC
          have hreal : ∀ t ∈ Ioi (0 : ℝ),
              (wPin (innerC0 + P₀ * (t - 1)) : ℂ) * ouRep D₀.ha (S₀.phi j : H2Space a₀).2 t =
              ((wPin (innerC0 + P₀ * (t - 1)) * (ouRep D₀.ha (S₀.phi j : H2Space a₀).2 t).re : ℝ) : ℂ) := by
            intro t ht
            have h0 : ouRep D₀.ha (S₀.phi j : H2Space a₀).2 t = ((ouRep D₀.ha (S₀.phi j : H2Space a₀).2 t).re : ℂ) :=
              Complex.ext rfl (by simp [(S₀.hphi_real j t (mem_Ioi.mp ht).le).2])
            conv_lhs => rw [h0]
            rw [← Complex.ofReal_mul]
          have hint : ∫ t in Ioi (0 : ℝ), (wPin (innerC0 + P₀ * (t - 1)) : ℂ) * ouRep D₀.ha (S₀.phi j : H2Space a₀).2 t =
              ((∫ t in Ioi (0 : ℝ), wPin (innerC0 + P₀ * (t - 1)) * (ouRep D₀.ha (S₀.phi j : H2Space a₀).2 t).re : ℝ) : ℂ) := by
            rw [setIntegral_congr_fun measurableSet_Ioi hreal]; exact integral_ofReal
          rw [hint, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_im]
        have hEq : R10.pinX D₀.ha wPin P₀ (profW' ν β₀) (S₀.phi j : H2Space a₀) = 1 := Complex.ext hre him
        rw [hEq, norm_one]
      have hv_bd : |S₀.phiV j x| ≤ Nfr * a₀ ^ 9 * (1 + x) := by
        have h1 := (hFB.hot x (hcut_le2 2500 (le_max_right _ _))).2.2.1
        rw [hcnorm, mul_one] at h1
        unfold FiveModeData.phiV; rw [abs_of_nonneg hx0]; exact (Complex.abs_re_le_norm _).trans h1
      unfold FiveModeData.chiV
      rw [hc1, one_mul]
      calc |S₀.phiV j x - refFaV ν β₀ x| ≤ |S₀.phiV j x| + |refFaV ν β₀ x| := abs_sub _ _
        _ ≤ Nfr * a₀ ^ 9 * (1 + x) + 5 * (1 + x) := by nlinarith only [hv_bd, hFaV_le5, hx0]
        _ = (Nfr * a₀ ^ 9 + 5) * (1 + x) := by ring
    -- Fast mode `.fast` via `mode_bounds` + `fast_pinCoeff_bound_final`
    have hfast_v : |α 2 * S₀.chiV .fast x| ≤ 2 * (Cmb * a₀ ^ nmb + 5 * Cf_pin) * M₀.eval a₀ * (1 + x) := by
      have hmb_f := (hmb β₀ hβ₀ hβ_mb' .fast x hx0).1
      have hφv : |S₀.phiV .fast x| ≤ Cmb * a₀ ^ nmb * P₀ * (1 + x) := by linarith only [hmb_f, abs_nonneg (S₀.phiU .fast x)]
      have hcf_bd : |S₀.pinCoeff .fast| ≤ Cf_pin := hfp β₀ hβ₀ hβ_fp'
      have hχv : |S₀.chiV .fast x| ≤ (Cmb * a₀ ^ nmb + 5 * Cf_pin) * P₀ * (1 + x) := by
        unfold FiveModeData.chiV
        have h1 : |S₀.pinCoeff .fast * refFaV ν β₀ x| ≤ 5 * Cf_pin * P₀ * (1 + x) := by
          rw [abs_mul]
          have h2 : |S₀.pinCoeff .fast| * |refFaV ν β₀ x| ≤ Cf_pin * 5 := mul_le_mul hcf_bd hFaV_le5 (abs_nonneg _) (by positivity)
          have h3 : (1 : ℝ) ≤ P₀ * (1 + x) := one_le_mul_of_one_le_of_one_le hP1 (by linarith only [hx0])
          nlinarith only [h2, h3, hCf_pin1]
        have htri := abs_sub (S₀.phiV .fast x) (S₀.pinCoeff .fast * refFaV ν β₀ x)
        linarith only [htri, hφv, h1]
      have hα2 : |α 2| ≤ 2 * M₀.eval a₀ / P₀ := by
        have hΔ0_nn : 0 ≤ Δ₀ := mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg (by linarith only [hβ_100]) _)
        have h1 : 2 * Pf.recip a₀ * Δ₀ ≤ 2 * M₀.eval a₀ := by nlinarith only [hPf_r, hΔ0_le, hΔ0_nn, M₀.eval_nonneg ha0.le]
        exact hα.2.2.1.trans (div_le_div_of_nonneg_right h1 hP0.le)
      rw [abs_mul]
      calc |α 2| * |S₀.chiV .fast x| ≤ (2 * M₀.eval a₀ / P₀) * ((Cmb * a₀ ^ nmb + 5 * Cf_pin) * P₀ * (1 + x)) :=
            mul_le_mul hα2 hχv (abs_nonneg _) (by have := M₀.eval_nonneg ha0.le; positivity)
        _ = 2 * (Cmb * a₀ ^ nmb + 5 * Cf_pin) * M₀.eval a₀ * (1 + x) := by field_simp [hP0.ne']
    -- Combine all 4 terms of `sumV`
    have hΔb_le : deltaFlat ρ P₀ Δ₀ ≤ M₀.eval a₀ := by
      unfold deltaFlat
      have hΔ0_nn : 0 ≤ Δ₀ := mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg (by linarith only [hβ_100]) _)
      exact (mul_le_of_le_one_right hΔ0_nn (Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hω0]))).trans hΔ0_le
    have hfr0 : |α 0 * S₀.chiV .frame1 x| ≤ 2 * (Nfr * a₀ ^ 9 + 5) * M₀.eval a₀ * (1 + x) := by
      rw [abs_mul]
      calc |α 0| * |S₀.chiV .frame1 x| ≤ (2 * M₀.eval a₀) * ((Nfr * a₀ ^ 9 + 5) * (1 + x)) :=
            mul_le_mul (hα.1.trans (by linarith only [hΔb_le])) (hfr_v .frame1 (Or.inl rfl)) (abs_nonneg _)
              (by have := M₀.eval_nonneg ha0.le; positivity)
        _ = _ := by ring
    have hfr1 : |α 1 * S₀.chiV .frame2 x| ≤ 2 * (Nfr * a₀ ^ 9 + 5) * M₀.eval a₀ * (1 + x) := by
      rw [abs_mul]
      calc |α 1| * |S₀.chiV .frame2 x| ≤ (2 * M₀.eval a₀) * ((Nfr * a₀ ^ 9 + 5) * (1 + x)) :=
            mul_le_mul (hα.2.1.trans (by linarith only [hΔb_le])) (hfr_v .frame2 (Or.inr rfl)) (abs_nonneg _)
              (by have := M₀.eval_nonneg ha0.le; positivity)
        _ = _ := by ring
    have htri : |sumV x| ≤ |α 0 * S₀.chiV .frame1 x| + |α 1 * S₀.chiV .frame2 x| +
        |α 2 * S₀.chiV .fast x| + |α 3 * S₀.chiV .amp x| := by
      dsimp only [sumV]
      calc |α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x + α 2 * S₀.chiV .fast x + α 3 * S₀.chiV .amp x|
          ≤ |α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x + α 2 * S₀.chiV .fast x| + |α 3 * S₀.chiV .amp x| := abs_add_le _ _
        _ ≤ |α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x| + |α 2 * S₀.chiV .fast x| + |α 3 * S₀.chiV .amp x| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ _ := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    have ha_pow : ∀ k : ℕ, k ≤ max nc (max 9 nmb) → a₀ ^ k ≤ (1 + a₀) ^ max nc (max 9 nmb) := fun k hk =>
      (pow_le_pow_left₀ ha0.le (by linarith only) k).trans (pow_le_pow_right₀ (by linarith only [ha1]) hk)
    have hpow_nc := ha_pow nc (le_max_left _ _)
    have hpow_9 := ha_pow 9 ((le_max_left _ _).trans (le_max_right _ _))
    have hpow_nmb := ha_pow nmb ((le_max_right _ _).trans (le_max_right _ _))
    have hpow_0 : (1 : ℝ) ≤ (1 + a₀) ^ max nc (max 9 nmb) := one_le_pow₀ (by linarith only [ha1])
    have hsum_coef : 2 * (Nfr * a₀ ^ 9 + 5) + 2 * (Nfr * a₀ ^ 9 + 5) +
        2 * (Cmb * a₀ ^ nmb + 5 * Cf_pin) + 2 * Cc * a₀ ^ nc ≤
        (2 * Cc + 4 * Nfr + 20 + 2 * Cmb + 10 * Cf_pin) * (1 + a₀) ^ max nc (max 9 nmb) := by
      have h1 : 2 * Cc * a₀ ^ nc ≤ 2 * Cc * (1 + a₀) ^ max nc (max 9 nmb) := mul_le_mul_of_nonneg_left hpow_nc (by positivity)
      have h2 : 4 * Nfr * a₀ ^ 9 ≤ 4 * Nfr * (1 + a₀) ^ max nc (max 9 nmb) := mul_le_mul_of_nonneg_left hpow_9 (by positivity)
      have h3 : 2 * Cmb * a₀ ^ nmb ≤ 2 * Cmb * (1 + a₀) ^ max nc (max 9 nmb) := mul_le_mul_of_nonneg_left hpow_nmb (by positivity)
      have h4 : (20 + 10 * Cf_pin) * 1 ≤ (20 + 10 * Cf_pin) * (1 + a₀) ^ max nc (max 9 nmb) :=
        mul_le_mul_of_nonneg_left hpow_0 (by positivity)
      linarith only [h1, h2, h3, h4]
    have hNv0_eval : N_v0.eval a₀ = M₀.eval a₀ *
        ((2 * Cc + 4 * Nfr + 20 + 2 * Cmb + 10 * Cf_pin) * (1 + a₀) ^ max nc (max 9 nmb)) := by
      simp only [N_v0, PosPoly.eval_mul, PosPoly.eval_oneAddPow]
    rw [hNv0_eval]
    have htot : |sumV x| ≤ (2 * (Nfr * a₀ ^ 9 + 5) + 2 * (Nfr * a₀ ^ 9 + 5) +
        2 * (Cmb * a₀ ^ nmb + 5 * Cf_pin) + 2 * Cc * a₀ ^ nc) * M₀.eval a₀ * (1 + x) := by
      linarith only [htri, hfr0, hfr1, hfast_v, hamp_v]
    have hmul_le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_coef (M₀.eval_nonneg ha0.le))
      (by linarith only [hx0] : 0 ≤ 1 + x)
    linarith only [htot, hmul_le]
  -- 5. Crude derivative bound `|deriv sumV x| + |deriv (deriv sumV) x| ≤ ... * P₀^4 * (1 + x)^3` for `x ≥ C.Xc`
  have hsumV_hot_d12 : ∀ x ≥ C.Xc,
      |deriv sumV x| + |deriv (deriv sumV) x| ≤
        (18000 * (1 + Cf_pin) * (1 + Ml)) * M₀.eval a₀ *
          (Cmb * (1 + a₀) ^ (nmb + 1) + Namp.eval a₀ + 1) * P₀ ^ 4 * (1 + x) ^ 2 := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith only [hx, C.hXc_pos]
    have hx1 : 1 ≤ x := by linarith only [hx, C.five_lt_Xc]
    have hx_pos : 0 < x := by linarith only [hx1]
    have hx5 : 5 < x := lt_of_lt_of_le C.five_lt_Xc hx
    obtain ⟨hode, hF_sm, hW_sm⟩ := hsm ν hνI β₀ hβ_sm'
    obtain ⟨hyZ, hyZ0⟩ := hZ β₀ hβ_Z' ν hνI
    obtain ⟨F_rel, _⟩ := hR_rel β₀ hβ_R' ν hνI _ hyZ hyZ0
    obtain ⟨_, hhot⟩ := hhp β₀ hβ_hp' ν hνI
    have hE_bd := hE73 β₀ hβ_E' ν hνI x hx0
    have hlog_le : 20 * 1 * Real.log P₀ / P₀ ≤ 1 := by
      have h1 := log_le_two_sqrt hP0
      have h2 : (10 : ℝ) ^ 4 ≤ √P₀ := by
        have hsq : ((10 : ℝ) ^ 4) ^ 2 ≤ P₀ := by linarith only [hP8]
        exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
      rw [div_le_one hP0]; nlinarith only [h1, h2, Real.mul_self_sqrt hP0.le]
    have hx_hot : aR β₀ (mZero canonK canonK' β₀ ν) + 20 * 1 * Real.log P₀ / P₀ ≤ x := by
      linarith only [F_rel.hR2, hlog_le, hx5]
    -- Derivatives of `refFaV ν β₀` at `x ≥ C.Xc > 5`
    have hW'_sm : ContDiff ℝ ∞ (profW' ν β₀) := by
      have h : profW' ν β₀ = deriv (profW ν β₀) := funext fun t => (hode t).2.2.1.deriv.symm
      rw [h]; exact (contDiff_infty_iff_deriv.mp hW_sm).2
    have hW''_sm : ContDiff ℝ ∞ (deriv (profW' ν β₀)) := (contDiff_infty_iff_deriv.mp hW'_sm).2
    have hE_sm : ContDiff ℝ ∞ (profEvalE ν β₀) := Real.contDiff_exp.comp hW_sm
    have hxw' : |x * profW' ν β₀ x| ≤ 3 := by
      have h1 := (hhot x hx_hot).2.2.1; unfold profW'; simp only [hx0, ↓reduceIte]; exact h1
    have hw' : |profW' ν β₀ x| ≤ 3 := by
      have h1 : |profW' ν β₀ x| ≤ |x * profW' ν β₀ x| := by
        rw [abs_mul, abs_of_nonneg hx0]; exact le_mul_of_one_le_left (abs_nonneg _) hx1
      exact h1.trans hxw'
    have hw''_eq : deriv (profW' ν β₀) x = a₀ * x * profW' ν β₀ x - ν⁻¹ * profEvalE ν β₀ x * profF ν β₀ x + 2 * a₀ := by
      have h := (hode x).2.2.2.deriv
      change deriv (profW' ν β₀) x = a₀ * x * profW' ν β₀ x - 1 / ν * profEvalE ν β₀ x * profF ν β₀ x + 2 * a₀ at h
      rw [one_div] at h; exact h
    have hw'' : |deriv (profW' ν β₀) x| ≤ 5 * a₀ + 146 * P₀ ^ 2 := by
      rw [hw''_eq]
      have h1 : |a₀ * x * profW' ν β₀ x| ≤ 3 * a₀ := by
        rw [mul_assoc, abs_mul, abs_of_pos ha0]
        linarith only [mul_le_mul_of_nonneg_left hxw' ha0.le]
      have h2 : |ν⁻¹ * profEvalE ν β₀ x * profF ν β₀ x| ≤ 146 * P₀ ^ 2 := by
        have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
        rw [mul_assoc, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_nonneg hE_bd.2.2.1]
        nlinarith only [hL2, hE_bd.2.2.2, hE_bd.2.2.1]
      have htri := (abs_add_le (a₀ * x * profW' ν β₀ x - ν⁻¹ * profEvalE ν β₀ x * profF ν β₀ x)
          (2 * a₀)).trans (add_le_add (abs_sub _ _) le_rfl)
      rw [abs_of_pos (by positivity : 0 < 2 * a₀)] at htri
      linarith only [htri, h1, h2]
    -- `deriv (deriv (profW' ν β₀)) x` from differentiating `w''`
    have hW_d3 : |deriv (deriv (profW' ν β₀)) x| ≤ 10 * a₀ ^ 2 * (1 + x) + 1500 * P₀ ^ 3 * (1 + x) := by
      have hfun : deriv (profW' ν β₀) = fun t => a₀ * t * profW' ν β₀ t - ν⁻¹ * profEvalE ν β₀ t * profF ν β₀ t + 2 * a₀ := by
        funext t
        have h := (hode t).2.2.2.deriv
        change deriv (profW' ν β₀) t = a₀ * t * profW' ν β₀ t - 1 / ν * profEvalE ν β₀ t * profF ν β₀ t + 2 * a₀ at h
        rw [one_div] at h; exact h
      have hdE : deriv (profEvalE ν β₀) x = profW' ν β₀ x * profEvalE ν β₀ x := by
        unfold profEvalE; have h := ((Real.hasDerivAt_exp (profW ν β₀ x)).comp x (hode x).2.2.1).deriv
        change deriv (Real.exp ∘ profW ν β₀) x = _; rw [h]; ring
      have hd3_eq : deriv (deriv (profW' ν β₀)) x =
          a₀ * profW' ν β₀ x + a₀ * x * deriv (profW' ν β₀) x -
            (ν⁻¹ * (profW' ν β₀ x * profEvalE ν β₀ x) * profF ν β₀ x + ν⁻¹ * profEvalE ν β₀ x * profF' ν β₀ x) := by
        conv_lhs => rw [hfun]
        have hd1 := ((hasDerivAt_id' x).const_mul a₀).fun_mul (hW'_sm.differentiable (by simp) x).hasDerivAt
        have hd2 := ((hE_sm.differentiable (by simp) x).hasDerivAt.const_mul ν⁻¹).fun_mul (hode x).1
        have h := ((hd1.fun_sub hd2).add_const (2 * a₀)).deriv
        rw [hdE] at h; simpa only [mul_one] using h
      rw [hd3_eq]
      have hxf' : |profF' ν β₀ x| ≤ 5 * P₀ * profF ν β₀ x := by
        have h1 := (hhot x hx_hot).2.1
        have hpeq : profF' ν β₀ x = asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x := by
          unfold profF'; simp only [hx0, ↓reduceIte]
        have hfeq : profF ν β₀ x = asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x := by
          unfold profF; rw [abs_of_nonneg hx0]
        rw [hpeq, hfeq]
        have hxabs : |asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x| ≤
            |x * asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x| := by
          rw [abs_mul, abs_of_nonneg hx0]; exact le_mul_of_one_le_left (abs_nonneg _) hx1
        exact hxabs.trans h1
      have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
      have ht1 : |a₀ * profW' ν β₀ x| ≤ 3 * a₀ := by
        rw [abs_mul, abs_of_pos ha0]; linarith only [mul_le_mul_of_nonneg_left hw' ha0.le]
      have ht2 : |a₀ * x * deriv (profW' ν β₀) x| ≤ (5 * a₀ ^ 2 + 146 * P₀ ^ 3) * (1 + x) := by
        rw [abs_mul, abs_mul, abs_of_pos ha0, abs_of_nonneg hx0]
        have haP2 : a₀ * (146 * P₀ ^ 2) ≤ 146 * P₀ ^ 3 := by nlinarith only [ha_le_P, sq_nonneg P₀]
        have h1 := mul_le_mul_of_nonneg_left hw'' (mul_nonneg ha0.le hx0)
        have h2 : a₀ * x * (5 * a₀ + 146 * P₀ ^ 2) ≤ a₀ * (1 + x) * (5 * a₀ + 146 * P₀ ^ 2) := by
          have : 0 ≤ a₀ * (5 * a₀ + 146 * P₀ ^ 2) := by positivity
          nlinarith only [this]
        nlinarith only [h1, h2, haP2, hx0]
      have ht3 : |ν⁻¹ * (profW' ν β₀ x * profEvalE ν β₀ x) * profF ν β₀ x| ≤ 438 * P₀ ^ 2 := by
        have h1 : ν⁻¹ * (profW' ν β₀ x * profEvalE ν β₀ x) * profF ν β₀ x =
            ν⁻¹ * profW' ν β₀ x * (profEvalE ν β₀ x * profF ν β₀ x) := by ring
        rw [h1, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_nonneg hE_bd.2.2.1]
        have h2 : ν⁻¹ * |profW' ν β₀ x| ≤ 6 := by nlinarith only [hL2, hw', abs_nonneg (profW' ν β₀ x)]
        nlinarith only [h2, hE_bd.2.2.2, hE_bd.2.2.1]
      have ht4 : |ν⁻¹ * profEvalE ν β₀ x * profF' ν β₀ x| ≤ 730 * P₀ ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_pos hE_bd.1]
        have h1 : ν⁻¹ * profEvalE ν β₀ x * |profF' ν β₀ x| ≤ 2 * profEvalE ν β₀ x * (5 * P₀ * profF ν β₀ x) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right hL2 hE_bd.1.le) hxf' (abs_nonneg _)
            (mul_nonneg zero_le_two hE_bd.1.le)
        have h2 : 2 * profEvalE ν β₀ x * (5 * P₀ * profF ν β₀ x) = 10 * P₀ * (profEvalE ν β₀ x * profF ν β₀ x) := by ring
        nlinarith only [h1, h2, hE_bd.2.2.2, hP0]
      have htri := (abs_sub (a₀ * profW' ν β₀ x + a₀ * x * deriv (profW' ν β₀) x)
          (ν⁻¹ * (profW' ν β₀ x * profEvalE ν β₀ x) * profF ν β₀ x +
            ν⁻¹ * profEvalE ν β₀ x * profF' ν β₀ x)).trans
        (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      have ha1x : 3 * a₀ ≤ 3 * a₀ ^ 2 * (1 + x) := by nlinarith only [ha1, hx0]
      have hP2x : 438 * P₀ ^ 2 + 730 * P₀ ^ 3 ≤ 1300 * P₀ ^ 3 * (1 + x) := by
        have : P₀ ^ 2 ≤ P₀ ^ 3 := by nlinarith only [hP1, sq_nonneg P₀]
        nlinarith only [this, hx0, hP0]
      have ha2_nn : 0 ≤ a₀ ^ 2 * (1 + x) := by positivity
      have hP3_nn : 0 ≤ P₀ ^ 3 * (1 + x) := by positivity
      linarith only [htri, ht1, ht2, ht3, ht4, ha1x, hP2x, ha2_nn, hP3_nn]
    have hFaV_d12 : |deriv (refFaV ν β₀) x| + |deriv (deriv (refFaV ν β₀)) x| ≤
        30 * a₀ ^ 2 * (1 + x) ^ 2 + 2000 * P₀ ^ 3 * (1 + x) ^ 2 := by
      have hd1 : ∀ t, deriv (refFaV ν β₀) t = -(profW' ν β₀ t + t * deriv (profW' ν β₀) t) := fun t => by
        have h := (((hasDerivAt_id' t).fun_mul (hW'_sm.differentiable (by simp) t).hasDerivAt).fun_neg).sub_const 2
        change deriv (fun s => -(s * profW' ν β₀ s) - 2) t = _; simpa only [one_mul] using h.deriv
      have hd2 : deriv (deriv (refFaV ν β₀)) x = -(2 * deriv (profW' ν β₀) x + x * deriv (deriv (profW' ν β₀)) x) := by
        conv_lhs => rw [show deriv (refFaV ν β₀) = _ from funext hd1]
        have h := ((hW'_sm.differentiable (by simp) x).hasDerivAt.fun_add
          ((hasDerivAt_id' x).fun_mul (hW''_sm.differentiable (by simp) x).hasDerivAt)).fun_neg
        have h' := h.deriv; linarith only [h']
      have h1 : |deriv (refFaV ν β₀) x| ≤ 3 + (5 * a₀ + 146 * P₀ ^ 2) * (1 + x) := by
        rw [hd1 x, abs_neg]
        have htri := abs_add_le (profW' ν β₀ x) (x * deriv (profW' ν β₀) x)
        rw [abs_mul, abs_of_nonneg hx0] at htri
        have hx_mul : x * |deriv (profW' ν β₀) x| ≤ (1 + x) * (5 * a₀ + 146 * P₀ ^ 2) :=
          mul_le_mul (by linarith only) hw'' (abs_nonneg _) (by linarith only [hx0])
        linarith only [htri, hw', hx_mul]
      have h2 : |deriv (deriv (refFaV ν β₀)) x| ≤
          2 * (5 * a₀ + 146 * P₀ ^ 2) + (10 * a₀ ^ 2 * (1 + x) + 1500 * P₀ ^ 3 * (1 + x)) * (1 + x) := by
        rw [hd2, abs_neg]
        have htri := abs_add_le (2 * deriv (profW' ν β₀) x) (x * deriv (deriv (profW' ν β₀)) x)
        rw [abs_mul, abs_two, abs_mul, abs_of_nonneg hx0] at htri
        have hx_mul : x * |deriv (deriv (profW' ν β₀)) x| ≤
            (1 + x) * (10 * a₀ ^ 2 * (1 + x) + 1500 * P₀ ^ 3 * (1 + x)) :=
          mul_le_mul (by linarith only) hW_d3 (abs_nonneg _) (by linarith only [hx0])
        linarith only [htri, hw'', hx_mul]
      have h1x : 1 ≤ 1 + x := by linarith only [hx0]
      have h1x2 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [hx0]
      have hP23 : P₀ ^ 2 ≤ P₀ ^ 3 := by nlinarith only [hP1, sq_nonneg P₀]
      have ha12 : a₀ ≤ a₀ ^ 2 := by nlinarith only [ha1]
      nlinarith only [h1, h2, h1x, h1x2, hP23, ha12, ha50, hP8]
    -- Derivatives of `S₀.phiV i` for all 4 selected modes via `mode_bounds` + `phiV2`
    have hphiV_d12 : ∀ i : ModeIdx,
        |deriv (S₀.phiV i) x| + |deriv (deriv (S₀.phiV i)) x| ≤
          300 * (1 + Ml) * Cmb * a₀ ^ (nmb + 1) * P₀ ^ 3 * (1 + x) ^ 2 := by
      intro i
      obtain ⟨_, hcnV⟩ := hcl β₀ hβ₀ hβ_cl' i
      have hde := Exact.ClassicalNeumann.deriv_eq hcnV hx_pos
      have hmb_i := hmb β₀ hβ₀ hβ_mb' i x hx0
      have hu_b : |S₀.phiU i x| ≤ Cmb * a₀ ^ nmb * P₀ * (1 + x) := by linarith only [hmb_i.1, abs_nonneg (S₀.phiV i x)]
      have hv_b : |S₀.phiV i x| ≤ Cmb * a₀ ^ nmb * P₀ * (1 + x) := by linarith only [hmb_i.1, abs_nonneg (S₀.phiU i x)]
      have hv'_b : |deriv (S₀.phiV i) x| ≤ Cmb * a₀ ^ nmb * P₀ ^ 3 * (1 + x) := by
        rw [hde.1]; linarith only [hmb_i.2, abs_nonneg (phiU1 S₀ i x)]
      have heig_le : |S₀.eig i| ≤ (1 + Ml) * P₀ ^ 2 := by
        have hi := (heb β₀ hβ_eb').2.2 i
        rw [Φ.isNamed.eig_eq β₀ hβ₀ i, abs_le]
        have hP2 : (1 : ℝ) ≤ P₀ ^ 2 := one_le_pow₀ hP1
        exact ⟨by nlinarith only [hi.1, hMl, hP2], by nlinarith only [hi.2, hP2]⟩
      have hpe := Exact.prof_eval D₀ hx_pos
      have hv''_eq : deriv (deriv (S₀.phiV i)) x =
          a₀ * x * deriv (S₀.phiV i) x + S₀.eig i * S₀.phiV i x -
            ν⁻¹ * profEvalE ν β₀ x * S₀.phiU i x -
            ν⁻¹ * (profEvalE ν β₀ x * profF ν β₀ x) * S₀.phiV i x := by
        rw [hde.2, hde.1]; unfold phiV2; rw [hpe.1, hpe.2.1]
      have ha_pow : a₀ ^ nmb ≤ a₀ ^ (nmb + 1) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg ha0.le nmb) ha1
      have h1x : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [hx0]
      have hv''_b : |deriv (deriv (S₀.phiV i)) x| ≤
          (2 + Ml + 292) * Cmb * a₀ ^ (nmb + 1) * P₀ ^ 3 * (1 + x) ^ 2 := by
        rw [hv''_eq]
        have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
        have ht1 : |a₀ * x * deriv (S₀.phiV i) x| ≤ Cmb * a₀ ^ (nmb + 1) * P₀ ^ 3 * (1 + x) ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos ha0, abs_of_nonneg hx0]
          have h1 := mul_le_mul_of_nonneg_left hv'_b (mul_nonneg ha0.le hx0)
          calc a₀ * x * |deriv (S₀.phiV i) x| ≤ a₀ * x * (Cmb * a₀ ^ nmb * P₀ ^ 3 * (1 + x)) := h1
            _ ≤ a₀ * (1 + x) * (Cmb * a₀ ^ nmb * P₀ ^ 3 * (1 + x)) := by gcongr; linarith only [hx0]
            _ = Cmb * a₀ ^ (nmb + 1) * P₀ ^ 3 * (1 + x) ^ 2 := by rw [pow_succ]; ring
        have ht2 : |S₀.eig i * S₀.phiV i x| ≤ (1 + Ml) * Cmb * a₀ ^ (nmb + 1) * P₀ ^ 3 * (1 + x) ^ 2 := by
          rw [abs_mul]
          have h1 := mul_le_mul heig_le hv_b (abs_nonneg _) (by positivity)
          calc |S₀.eig i| * |S₀.phiV i x| ≤ ((1 + Ml) * P₀ ^ 2) * (Cmb * a₀ ^ nmb * P₀ * (1 + x)) := h1
            _ = (1 + Ml) * Cmb * a₀ ^ nmb * P₀ ^ 3 * (1 + x) := by ring
            _ ≤ (1 + Ml) * Cmb * a₀ ^ (nmb + 1) * P₀ ^ 3 * (1 + x) ^ 2 := by gcongr
        have ht3 : |ν⁻¹ * profEvalE ν β₀ x * S₀.phiU i x| ≤ 146 * Cmb * a₀ ^ (nmb + 1) * P₀ ^ 3 * (1 + x) ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_pos hE_bd.1]
          have h1 : ν⁻¹ * profEvalE ν β₀ x ≤ 146 * P₀ ^ 2 := by nlinarith only [hL2, hE_bd.2.1, hE_bd.1]
          calc ν⁻¹ * profEvalE ν β₀ x * |S₀.phiU i x|
              ≤ (146 * P₀ ^ 2) * (Cmb * a₀ ^ nmb * P₀ * (1 + x)) := mul_le_mul h1 hu_b (abs_nonneg _) (by positivity)
            _ = 146 * Cmb * a₀ ^ nmb * P₀ ^ 3 * (1 + x) := by ring
            _ ≤ 146 * Cmb * a₀ ^ (nmb + 1) * P₀ ^ 3 * (1 + x) ^ 2 := by gcongr
        have ht4 : |ν⁻¹ * (profEvalE ν β₀ x * profF ν β₀ x) * S₀.phiV i x| ≤ 146 * Cmb * a₀ ^ (nmb + 1) * P₀ ^ 3 * (1 + x) ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_nonneg hE_bd.2.2.1]
          have h1 : ν⁻¹ * (profEvalE ν β₀ x * profF ν β₀ x) ≤ 146 * P₀ ^ 2 := by nlinarith only [hL2, hE_bd.2.2.2, hE_bd.2.2.1]
          calc ν⁻¹ * (profEvalE ν β₀ x * profF ν β₀ x) * |S₀.phiV i x|
              ≤ (146 * P₀ ^ 2) * (Cmb * a₀ ^ nmb * P₀ * (1 + x)) := mul_le_mul h1 hv_b (abs_nonneg _) (by positivity)
            _ = 146 * Cmb * a₀ ^ nmb * P₀ ^ 3 * (1 + x) := by ring
            _ ≤ 146 * Cmb * a₀ ^ (nmb + 1) * P₀ ^ 3 * (1 + x) ^ 2 := by gcongr
        have htri := (abs_sub (a₀ * x * deriv (S₀.phiV i) x + S₀.eig i * S₀.phiV i x -
            ν⁻¹ * profEvalE ν β₀ x * S₀.phiU i x)
            (ν⁻¹ * (profEvalE ν β₀ x * profF ν β₀ x) * S₀.phiV i x)).trans
          (add_le_add ((abs_sub (a₀ * x * deriv (S₀.phiV i) x + S₀.eig i * S₀.phiV i x)
            (ν⁻¹ * profEvalE ν β₀ x * S₀.phiU i x)).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
        linarith only [htri, ht1, ht2, ht3, ht4]
      have hv'_b2 : |deriv (S₀.phiV i) x| ≤ Cmb * a₀ ^ (nmb + 1) * P₀ ^ 3 * (1 + x) ^ 2 := by
        calc |deriv (S₀.phiV i) x| ≤ Cmb * a₀ ^ nmb * P₀ ^ 3 * (1 + x) := hv'_b
          _ ≤ Cmb * a₀ ^ (nmb + 1) * P₀ ^ 3 * (1 + x) ^ 2 := by gcongr
      have hpos_f : 0 ≤ Cmb * a₀ ^ (nmb + 1) * P₀ ^ 3 * (1 + x) ^ 2 := by positivity
      have hcoef : (2 + Ml + 292) + 1 ≤ 300 * (1 + Ml) := by linarith only [hMl]
      have hmul := mul_le_mul_of_nonneg_right hcoef hpos_f
      linarith only [hv'_b2, hv''_b, hmul]
    -- Combine `S₀.chiV i = S₀.phiV i - S₀.pinCoeff i * refFaV` for `i ∈ selectedModes`
    have hchiV_d12 : ∀ i ∈ selectedModes,
        |deriv (S₀.chiV i) x| + |deriv (deriv (S₀.chiV i)) x| ≤
          2250 * (1 + Cf_pin) * (1 + Ml) * (Cmb * (1 + a₀) ^ (nmb + 1) + Namp.eval a₀ + 1) *
            P₀ ^ 3 * (1 + x) ^ 2 := by
      intro i hi
      have hpin_le : |S₀.pinCoeff i| ≤ (1 + Cf_pin) * (Namp.eval a₀ + 1) := by
        simp only [selectedModes, Finset.mem_insert, Finset.mem_singleton] at hi
        have hNa_nn : 0 ≤ Namp.eval a₀ := Namp.eval_nonneg ha0.le
        rcases hi with rfl | rfl | rfl | rfl
        · unfold FiveModeData.pinCoeff; rw [S₀.hnorm_frame1, abs_one]; nlinarith only [hCf_pin1, hNa_nn]
        · unfold FiveModeData.pinCoeff; rw [S₀.hnorm_frame2, abs_one]; nlinarith only [hCf_pin1, hNa_nn]
        · have h1 := hfp β₀ hβ₀ hβ_fp'; nlinarith only [h1, hCf_pin1, hNa_nn]
        · have h1 := hap β₀ hβ₀ hβ_ap'
          have h2 : Namp.eval a₀ / P₀ ≤ Namp.eval a₀ := div_le_self hNa_nn hP1
          nlinarith only [h1, h2, hCf_pin1, hNa_nn]
      have hd1_chi : ∀ t, deriv (S₀.chiV i) t = deriv (S₀.phiV i) t - S₀.pinCoeff i * deriv (refFaV ν β₀) t := fun t => by
        have h := ((hphi_p i).2.contDiff.differentiable (by norm_num) t).hasDerivAt.fun_sub
          ((hFaV_p.contDiff.differentiable (by norm_num) t).hasDerivAt.const_mul (S₀.pinCoeff i))
        exact h.deriv
      have hd2_chi : deriv (deriv (S₀.chiV i)) x =
          deriv (deriv (S₀.phiV i)) x - S₀.pinCoeff i * deriv (deriv (refFaV ν β₀)) x := by
        rw [show deriv (S₀.chiV i) = _ from funext hd1_chi]
        have h := ((hphi_p i).2.contDiff1.differentiable one_ne_zero x).hasDerivAt.fun_sub
          ((hFaV_p.contDiff1.differentiable one_ne_zero x).hasDerivAt.const_mul (S₀.pinCoeff i))
        exact h.deriv
      have htri1 : |deriv (S₀.chiV i) x| ≤ |deriv (S₀.phiV i) x| + |S₀.pinCoeff i| * |deriv (refFaV ν β₀) x| := by
        rw [hd1_chi x, ← abs_mul]; exact abs_sub _ _
      have htri2 : |deriv (deriv (S₀.chiV i)) x| ≤ |deriv (deriv (S₀.phiV i)) x| +
          |S₀.pinCoeff i| * |deriv (deriv (refFaV ν β₀)) x| := by
        rw [hd2_chi, ← abs_mul]; exact abs_sub _ _
      have hFa_clean : |deriv (refFaV ν β₀) x| + |deriv (deriv (refFaV ν β₀)) x| ≤ 2030 * P₀ ^ 3 * (1 + x) ^ 2 := by
        have ha2_P3 : a₀ ^ 2 ≤ P₀ ^ 3 := by
          calc a₀ ^ 2 ≤ P₀ ^ 2 := pow_le_pow_left₀ ha0.le ha_le_P 2
            _ ≤ P₀ ^ 3 := by nlinarith only [hP1, sq_nonneg P₀]
        nlinarith only [hFaV_d12, ha2_P3, sq_nonneg (1 + x)]
      have hprod_Fa : |S₀.pinCoeff i| * (|deriv (refFaV ν β₀) x| + |deriv (deriv (refFaV ν β₀)) x|) ≤
          2030 * (1 + Cf_pin) * (1 + Ml) * (Namp.eval a₀ + 1) * P₀ ^ 3 * (1 + x) ^ 2 := by
        have h1 := mul_le_mul hpin_le hFa_clean (by positivity) (by have := Namp.eval_nonneg ha0.le; positivity)
        have hMl1 : 1 ≤ 1 + Ml := by linarith only [hMl]
        have h2 : 2030 * (1 + Cf_pin) * (Namp.eval a₀ + 1) * P₀ ^ 3 * (1 + x) ^ 2 ≤
            2030 * (1 + Cf_pin) * (1 + Ml) * (Namp.eval a₀ + 1) * P₀ ^ 3 * (1 + x) ^ 2 := by
          have hnn : 0 ≤ 2030 * (1 + Cf_pin) * (Namp.eval a₀ + 1) * P₀ ^ 3 * (1 + x) ^ 2 := by
            have := Namp.eval_nonneg ha0.le; positivity
          nlinarith only [hMl1, hnn]
        linarith only [h1, h2]
      have hphi_clean : |deriv (S₀.phiV i) x| + |deriv (deriv (S₀.phiV i)) x| ≤
          300 * (1 + Cf_pin) * (1 + Ml) * (Cmb * (1 + a₀) ^ (nmb + 1)) * P₀ ^ 3 * (1 + x) ^ 2 := by
        have h1 := hphiV_d12 i
        have hap : a₀ ^ (nmb + 1) ≤ (1 + a₀) ^ (nmb + 1) := pow_le_pow_left₀ ha0.le (by linarith only) _
        have hCf2 : 1 ≤ 1 + Cf_pin := by linarith only [hCf_pin1]
        calc |deriv (S₀.phiV i) x| + |deriv (deriv (S₀.phiV i)) x|
            ≤ 1 * (300 * (1 + Ml) * Cmb * a₀ ^ (nmb + 1) * P₀ ^ 3 * (1 + x) ^ 2) := by rw [one_mul]; exact h1
          _ ≤ (1 + Cf_pin) * (300 * (1 + Ml) * Cmb * (1 + a₀) ^ (nmb + 1) * P₀ ^ 3 * (1 + x) ^ 2) := by gcongr
          _ = _ := by ring
      have hbase_nn : 0 ≤ (1 + Cf_pin) * (1 + Ml) * (Cmb * (1 + a₀) ^ (nmb + 1)) * P₀ ^ 3 * (1 + x) ^ 2 := by positivity
      have hbase2_nn : 0 ≤ (1 + Cf_pin) * (1 + Ml) * (Namp.eval a₀ + 1) * P₀ ^ 3 * (1 + x) ^ 2 := by
        have := Namp.eval_nonneg ha0.le; positivity
      linarith only [htri1, htri2, hprod_Fa, hphi_clean, hbase_nn, hbase2_nn]
    -- Sum over the 4 selected modes using `|α k| ≤ 2 * P₀ * M₀.eval a₀`
    have hα_all : |α 0| + |α 1| + |α 2| + |α 3| ≤ 8 * P₀ * M₀.eval a₀ := by
      have hΔ0_nn : 0 ≤ Δ₀ := mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg (by linarith only [hβ_100]) _)
      have hM0_nn : 0 ≤ M₀.eval a₀ := M₀.eval_nonneg ha0.le
      have hΔb_le : deltaFlat ρ P₀ Δ₀ ≤ M₀.eval a₀ := by
        unfold deltaFlat
        exact (mul_le_of_le_one_right hΔ0_nn (Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hω0]))).trans hΔ0_le
      have h0 : |α 0| ≤ 2 * P₀ * M₀.eval a₀ := hα.1.trans (by nlinarith only [hΔb_le, hP1, hM0_nn])
      have h1 : |α 1| ≤ 2 * P₀ * M₀.eval a₀ := hα.2.1.trans (by nlinarith only [hΔb_le, hP1, hM0_nn])
      have h2 : |α 2| ≤ 2 * P₀ * M₀.eval a₀ := by
        have ha2 : 2 * Pf.recip a₀ * Δ₀ / P₀ ≤ 2 * M₀.eval a₀ := by
          have : 2 * Pf.recip a₀ * Δ₀ ≤ 2 * M₀.eval a₀ := by nlinarith only [hPf_r, hΔ0_le, hΔ0_nn, hM0_nn]
          exact (div_le_self (mul_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr (Pf.eval_pos ha0.le).le)) hΔ0_nn) hP1).trans this
        exact hα.2.2.1.trans (by nlinarith only [ha2, hP1, hM0_nn])
      have h3 : |α 3| ≤ 2 * P₀ * M₀.eval a₀ := by
        have : Pamp.recip a₀ * Δ₀ ≤ M₀.eval a₀ := by nlinarith only [hPamp_r, hΔ0_le, hΔ0_nn, hM0_nn]
        exact hα.2.2.2.trans (by nlinarith only [this, hP0])
      linarith only [h0, h1, h2, h3]
    have hd1_sV : ∀ t, deriv sumV t =
        α 0 * deriv (S₀.chiV .frame1) t + α 1 * deriv (S₀.chiV .frame2) t +
        α 2 * deriv (S₀.chiV .fast) t + α 3 * deriv (S₀.chiV .amp) t := fun t => by
      have h0 := ((hchi_p .frame1).2.contDiff.differentiable (by norm_num) t).hasDerivAt.const_mul (α 0)
      have h1 := ((hchi_p .frame2).2.contDiff.differentiable (by norm_num) t).hasDerivAt.const_mul (α 1)
      have h2 := ((hchi_p .fast).2.contDiff.differentiable (by norm_num) t).hasDerivAt.const_mul (α 2)
      have h3 := ((hchi_p .amp).2.contDiff.differentiable (by norm_num) t).hasDerivAt.const_mul (α 3)
      exact (((h0.fun_add h1).fun_add h2).fun_add h3).deriv
    have hd2_sV : deriv (deriv sumV) x =
        α 0 * deriv (deriv (S₀.chiV .frame1)) x + α 1 * deriv (deriv (S₀.chiV .frame2)) x +
        α 2 * deriv (deriv (S₀.chiV .fast)) x + α 3 * deriv (deriv (S₀.chiV .amp)) x := by
      rw [show deriv sumV = _ from funext hd1_sV]
      have h0 := ((hchi_p .frame1).2.contDiff1.differentiable one_ne_zero x).hasDerivAt.const_mul (α 0)
      have h1 := ((hchi_p .frame2).2.contDiff1.differentiable one_ne_zero x).hasDerivAt.const_mul (α 1)
      have h2 := ((hchi_p .fast).2.contDiff1.differentiable one_ne_zero x).hasDerivAt.const_mul (α 2)
      have h3 := ((hchi_p .amp).2.contDiff1.differentiable one_ne_zero x).hasDerivAt.const_mul (α 3)
      exact (((h0.fun_add h1).fun_add h2).fun_add h3).deriv
    have habs4 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ℝ,
        |a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3| ≤ |a0| * |b0| + |a1| * |b1| + |a2| * |b2| + |a3| * |b3| := fun a0 a1 a2 a3 b0 b1 b2 b3 => by
      calc |a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3|
          ≤ |a0 * b0 + a1 * b1 + a2 * b2| + |a3 * b3| := abs_add_le _ _
        _ ≤ |a0 * b0 + a1 * b1| + |a2 * b2| + |a3 * b3| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ |a0 * b0| + |a1 * b1| + |a2 * b2| + |a3 * b3| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ = _ := by simp only [abs_mul]
    set B := 2250 * (1 + Cf_pin) * (1 + Ml) * (Cmb * (1 + a₀) ^ (nmb + 1) + Namp.eval a₀ + 1) * P₀ ^ 3 * (1 + x) ^ 2
    have hB_nn : 0 ≤ B := by have := Namp.eval_nonneg ha0.le; positivity
    have hb0 := mul_le_mul_of_nonneg_left (hchiV_d12 .frame1 (by simp [selectedModes])) (abs_nonneg (α 0))
    have hb1 := mul_le_mul_of_nonneg_left (hchiV_d12 .frame2 (by simp [selectedModes])) (abs_nonneg (α 1))
    have hb2 := mul_le_mul_of_nonneg_left (hchiV_d12 .fast (by simp [selectedModes])) (abs_nonneg (α 2))
    have hb3 := mul_le_mul_of_nonneg_left (hchiV_d12 .amp (by simp [selectedModes])) (abs_nonneg (α 3))
    have htri1 := habs4 (α 0) (α 1) (α 2) (α 3) (deriv (S₀.chiV .frame1) x) (deriv (S₀.chiV .frame2) x) (deriv (S₀.chiV .fast) x) (deriv (S₀.chiV .amp) x)
    have htri2 := habs4 (α 0) (α 1) (α 2) (α 3) (deriv (deriv (S₀.chiV .frame1)) x) (deriv (deriv (S₀.chiV .frame2)) x) (deriv (deriv (S₀.chiV .fast)) x) (deriv (deriv (S₀.chiV .amp)) x)
    rw [← hd1_sV x] at htri1
    rw [← hd2_sV] at htri2
    have hsum_le : |deriv sumV x| + |deriv (deriv sumV) x| ≤ (|α 0| + |α 1| + |α 2| + |α 3|) * B := by
      linarith only [htri1, htri2, hb0, hb1, hb2, hb3]
    calc |deriv sumV x| + |deriv (deriv sumV) x|
        ≤ (8 * P₀ * M₀.eval a₀) * B := hsum_le.trans (mul_le_mul_of_nonneg_right hα_all hB_nn)
      _ = 18000 * (1 + Cf_pin) * (1 + Ml) * M₀.eval a₀ *
            (Cmb * (1 + a₀) ^ (nmb + 1) + Namp.eval a₀ + 1) * P₀ ^ 4 * (1 + x) ^ 2 := by dsimp only [B]; ring
  -- 6. Combine all pieces into the 5 inequalities for `x ≥ 0`
  have hNr_u_le : Nr_u.eval a₀ ≤ Nr.eval a₀ := by
    simp only [Nr, PosPoly.eval_add]
    have := N_v0.eval_nonneg ha0.le; have := N_v2.eval_nonneg ha0.le; linarith
  have hNv0_le : N_v0.eval a₀ ≤ Nr.eval a₀ := by
    simp only [Nr, PosPoly.eval_add]
    have := Nr_u.eval_nonneg ha0.le; have := N_v2.eval_nonneg ha0.le; linarith
  have hNv2_le : N_v2.eval a₀ ≤ Nr.eval a₀ := by
    simp only [Nr, PosPoly.eval_add]
    have := Nr_u.eval_nonneg ha0.le; have := N_v0.eval_nonneg ha0.le; linarith
  refine ⟨hru_poly, hrv_poly, hru_zero01, fun x hx => hrv_zero_below x hx.2, fun x hx => ?_⟩
  have hru_3 : |varrhoU x| ≤ Nr.eval a₀ * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 ∧
      |deriv varrhoU x| + |x * deriv varrhoU x| ≤ Nr.eval a₀ * P₀ ^ (-(C.H0 + C.H + 11)) * (1 + x) ^ 3 ∧
      |deriv (deriv varrhoU) x| ≤ Nr.eval a₀ * P₀ ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 3 := by
    rcases lt_or_ge (etaCoord P₀ x) Zf with hlt | hge
    · obtain ⟨hz0, hz1, hz2⟩ := hru_zero_below x hx hlt
      rw [hz0, hz1, hz2, mul_zero, abs_zero, add_zero]
      have := Nr.eval_nonneg ha0.le
      exact ⟨by positivity, by positivity, by positivity⟩
    · have hs := hsum_θ x hx hge
      obtain ⟨hp0, hp1, hpx1, hp2⟩ := hψu_d x hx
      have hψu_cd : ContDiff ℝ ∞ ψu := contDiff_const.sub (hκ₁_cd.mul hκ₂_cd)
      have hd1_ru : ∀ t, deriv varrhoU t = deriv ψu t * sumU t + ψu t * deriv sumU t := fun t => by
        rw [hru_eq]
        exact ((hψu_cd.differentiable (by simp) t).hasDerivAt.fun_mul
          (hsumU_p.contDiff.differentiable (by norm_num) t).hasDerivAt).deriv
      have hd2_ru : deriv (deriv varrhoU) x =
          deriv (deriv ψu) x * sumU x + 2 * deriv ψu x * deriv sumU x + ψu x * deriv (deriv sumU) x := by
        conv_lhs => rw [show deriv varrhoU = _ from funext hd1_ru]
        have hψu'_cd : ContDiff ℝ ∞ (deriv ψu) := (contDiff_infty_iff_deriv.mp hψu_cd).2
        have ha := (hψu'_cd.differentiable (by simp) x).hasDerivAt.fun_mul
          (hsumU_p.contDiff.differentiable (by norm_num) x).hasDerivAt
        have hb := (hψu_cd.differentiable (by simp) x).hasDerivAt.fun_mul
          (hsumU_p.contDiff1.differentiable one_ne_zero x).hasDerivAt
        have h := (ha.fun_add hb).deriv; linarith only [h]
      set S0 : ℝ := 8 * NK.eval a₀ * M₀.eval a₀ * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3
      have hS0_nn : 0 ≤ S0 := by have := NK.eval_nonneg ha0.le; have := M₀.eval_nonneg ha0.le; positivity
      have hsu0 : |sumU x| ≤ S0 := by linarith only [hs, abs_nonneg (deriv sumU x), abs_nonneg (deriv (deriv sumU) x), abs_nonneg (x * deriv sumU x)]
      have hsu1 : |deriv sumU x| ≤ S0 := by linarith only [hs, abs_nonneg (sumU x), abs_nonneg (deriv (deriv sumU) x), abs_nonneg (x * deriv sumU x)]
      have hsu2 : |deriv (deriv sumU) x| ≤ S0 := by linarith only [hs, abs_nonneg (sumU x), abs_nonneg (deriv sumU x), abs_nonneg (x * deriv sumU x)]
      have hsux1 : |x * deriv sumU x| ≤ S0 := by linarith only [hs, abs_nonneg (sumU x), abs_nonneg (deriv sumU x), abs_nonneg (deriv (deriv sumU) x)]
      have hNru_eval : Nr_u.eval a₀ = 8 * Cst * NK.eval a₀ * M₀.eval a₀ := by
        simp only [Nr_u, PosPoly.eval_mul, PosPoly.eval_const]; ring
      have hCst_ge1 : 1 ≤ Cst := by
        dsimp only [Cst]; have := C.hXc_pos; nlinarith only [this, hM₁, hM₂, sq_nonneg M₁]
      have hCst_d1 : 2 * M₁ + 1 + (C.Xc + 1) * (2 * M₁) + 1 ≤ Cst := by
        dsimp only [Cst]; have := C.hXc_pos; nlinarith only [this, hM₁, hM₂, sq_nonneg M₁]
      have hCst_d2 : (2 * M₂ + 2 * M₁ ^ 2) + 4 * M₁ + 1 ≤ Cst := by
        dsimp only [Cst]; have := C.hXc_pos; nlinarith only [this, hM₁, hM₂, sq_nonneg M₁]
      have hP_add1 : P₀ ^ (-(C.H0 + C.H + 12)) * P₀ = P₀ ^ (-(C.H0 + C.H + 11)) := by
        rw [← Real.rpow_add_one hP0.ne']; congr 1; ring
      have hP_add2 : P₀ ^ (-(C.H0 + C.H + 12)) * P₀ ^ 2 = P₀ ^ (-(C.H0 + C.H + 10)) := by
        rw [show P₀ ^ 2 = P₀ ^ (2 : ℝ) by rw [Real.rpow_two], ← Real.rpow_add hP0]; congr 1; ring
      have h0 : |varrhoU x| ≤ Nr.eval a₀ * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
        rw [hru_eq, abs_mul]
        have h1 : |ψu x| * |sumU x| ≤ 1 * S0 := mul_le_mul hp0 hsu0 (abs_nonneg _) zero_le_one
        have h2 : S0 ≤ Nr_u.eval a₀ * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
          rw [hNru_eval]; have hnn : 0 ≤ 8 * NK.eval a₀ * M₀.eval a₀ * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := hS0_nn
          nlinarith only [hCst_ge1, hnn]
        have h3 : Nr_u.eval a₀ * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 ≤ Nr.eval a₀ * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
          gcongr
        linarith only [h1, h2, h3]
      have h1 : |deriv varrhoU x| + |x * deriv varrhoU x| ≤ Nr.eval a₀ * P₀ ^ (-(C.H0 + C.H + 11)) * (1 + x) ^ 3 := by
        have hd1_b : |deriv varrhoU x| ≤ (2 * M₁ + 1) * P₀ * S0 := by
          rw [hd1_ru x]
          have htri := abs_add_le (deriv ψu x * sumU x) (ψu x * deriv sumU x)
          rw [abs_mul, abs_mul] at htri
          have ha := mul_le_mul hp1 hsu0 (abs_nonneg _) (by positivity)
          have hb : |ψu x| * |deriv sumU x| ≤ 1 * (P₀ * S0) := by
            have := mul_le_mul hp0 hsu1 (abs_nonneg _) zero_le_one
            nlinarith only [this, hP1, hS0_nn]
          linarith only [htri, ha, hb]
        have hxd1_b : |x * deriv varrhoU x| ≤ ((C.Xc + 1) * (2 * M₁) + 1) * P₀ * S0 := by
          have heq : x * deriv varrhoU x = (x * deriv ψu x) * sumU x + ψu x * (x * deriv sumU x) := by rw [hd1_ru x]; ring
          rw [heq]
          have htri := abs_add_le ((x * deriv ψu x) * sumU x) (ψu x * (x * deriv sumU x))
          rw [abs_mul (x * deriv ψu x), abs_mul (ψu x)] at htri
          have ha := (mul_le_mul hpx1 hsu0 (abs_nonneg _) (by have := C.hXc_pos; positivity)).trans
            (le_of_eq (by ring : (C.Xc + 1) * (2 * M₁ * P₀) * S0 = (C.Xc + 1) * (2 * M₁) * P₀ * S0))
          have hb : |ψu x| * |x * deriv sumU x| ≤ 1 * (P₀ * S0) := by
            have := mul_le_mul hp0 hsux1 (abs_nonneg _) zero_le_one
            nlinarith only [this, hP1, hS0_nn]
          linarith only [htri, ha, hb]
        have htot : |deriv varrhoU x| + |x * deriv varrhoU x| ≤ Cst * P₀ * S0 := by
          have := mul_le_mul_of_nonneg_right hCst_d1 (mul_nonneg hP0.le hS0_nn)
          linarith only [hd1_b, hxd1_b, this]
        have heq_S : Cst * P₀ * S0 = Nr_u.eval a₀ * P₀ ^ (-(C.H0 + C.H + 11)) * (1 + x) ^ 3 := by
          rw [hNru_eval]; dsimp only [S0]
          calc Cst * P₀ * (8 * NK.eval a₀ * M₀.eval a₀ * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3)
              = 8 * Cst * NK.eval a₀ * M₀.eval a₀ * (P₀ ^ (-(C.H0 + C.H + 12)) * P₀) * (1 + x) ^ 3 := by ring
            _ = _ := by rw [hP_add1]
        have h3 : Nr_u.eval a₀ * P₀ ^ (-(C.H0 + C.H + 11)) * (1 + x) ^ 3 ≤ Nr.eval a₀ * P₀ ^ (-(C.H0 + C.H + 11)) * (1 + x) ^ 3 := by gcongr
        linarith only [htot, heq_S, h3]
      have h2 : |deriv (deriv varrhoU) x| ≤ Nr.eval a₀ * P₀ ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 3 := by
        have htri := (abs_add_le (deriv (deriv ψu) x * sumU x + 2 * deriv ψu x * deriv sumU x)
          (ψu x * deriv (deriv sumU) x)).trans (add_le_add (abs_add_le _ _) le_rfl)
        have ha : |deriv (deriv ψu) x * sumU x| ≤ (2 * M₂ + 2 * M₁ ^ 2) * P₀ ^ 2 * S0 := by
          rw [abs_mul]; exact mul_le_mul hp2 hsu0 (abs_nonneg _) (by positivity)
        have hb : |2 * deriv ψu x * deriv sumU x| ≤ 4 * M₁ * P₀ ^ 2 * S0 := by
          rw [abs_mul, abs_mul, abs_two]
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hp1 zero_le_two) hsu1 (abs_nonneg _) (by positivity)
          have h2 : 4 * M₁ * P₀ * S0 ≤ 4 * M₁ * P₀ ^ 2 * S0 := by
            have := le_self_pow₀ hP1 (by norm_num : 2 ≠ 0)
            gcongr
          linarith only [h1, h2]
        have hc : |ψu x * deriv (deriv sumU) x| ≤ 1 * P₀ ^ 2 * S0 := by
          rw [abs_mul]
          have h1 := mul_le_mul hp0 hsu2 (abs_nonneg _) zero_le_one
          have h2 : S0 ≤ P₀ ^ 2 * S0 := le_mul_of_one_le_left hS0_nn (one_le_pow₀ hP1)
          linarith only [h1, h2]
        have htot : |deriv (deriv varrhoU) x| ≤ Cst * P₀ ^ 2 * S0 := by
          rw [hd2_ru]
          have := mul_le_mul_of_nonneg_right hCst_d2 (mul_nonneg (sq_nonneg P₀) hS0_nn)
          linarith only [htri, ha, hb, hc, this]
        have heq_S : Cst * P₀ ^ 2 * S0 = Nr_u.eval a₀ * P₀ ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 3 := by
          rw [hNru_eval]; dsimp only [S0]
          calc Cst * P₀ ^ 2 * (8 * NK.eval a₀ * M₀.eval a₀ * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3)
              = 8 * Cst * NK.eval a₀ * M₀.eval a₀ * (P₀ ^ (-(C.H0 + C.H + 12)) * P₀ ^ 2) * (1 + x) ^ 3 := by ring
            _ = _ := by rw [hP_add2]
        have h3 : Nr_u.eval a₀ * P₀ ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 3 ≤ Nr.eval a₀ * P₀ ^ (-(C.H0 + C.H + 10)) * (1 + x) ^ 3 := by gcongr
        linarith only [htot, heq_S, h3]
      exact ⟨h0, h1, h2⟩
  -- `varrhoV` bounds on `x ≥ 0`
  have hrv_2 : |varrhoV x| ≤ Nr.eval a₀ * (1 + x) ∧
      |deriv varrhoV x| + |deriv (deriv varrhoV) x| ≤ Nr.eval a₀ * P₀ ^ 4 * (1 + x) ^ 3 := by
    rcases lt_or_ge x C.Xc with hlt | hge
    · have hev : varrhoV =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht using hrv_zero_below t (le_of_lt ht)
      have hd1 : deriv varrhoV =ᶠ[𝓝 x] fun _ => (0 : ℝ) := hev.deriv.mono fun t ht => by rw [ht, deriv_const]
      rw [hev.self_of_nhds, hd1.self_of_nhds, hd1.deriv_eq, deriv_const, abs_zero, add_zero]
      have := Nr.eval_nonneg ha0.le
      exact ⟨by positivity, by positivity⟩
    · have hsv0 := hsumV_hot_val x hge
      have hsv12 := hsumV_hot_d12 x hge
      have hk1_01 := (isKappa1_kappa1Cutoff C.Xc).2.1 x
      have hψv0 : |ψv x| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hk1_01.1, hk1_01.2]
      have hψv_cd : ContDiff ℝ ∞ ψv := contDiff_const.sub hκ₁_cd
      have hψv1 : |deriv ψv x| ≤ M₁ := by
        have h : deriv ψv x = -deriv κ₁ x := ((hκ₁_cd.differentiable (by simp) x).hasDerivAt.const_sub 1).deriv
        rw [h, abs_neg]; exact hκ₁_d1 x
      have hψv2 : |deriv (deriv ψv) x| ≤ M₂ := by
        have hfun : deriv ψv = fun t => -deriv κ₁ t := funext fun t =>
          ((hκ₁_cd.differentiable (by simp) t).hasDerivAt.const_sub 1).deriv
        rw [hfun]
        have hκ₁'_cd : ContDiff ℝ ∞ (deriv κ₁) := (contDiff_infty_iff_deriv.mp hκ₁_cd).2
        have h := (hκ₁'_cd.differentiable (by simp) x).hasDerivAt.fun_neg.deriv
        rw [h, abs_neg]; exact hκ₁_d2 x
      have hd1_rv : ∀ t, deriv varrhoV t = deriv ψv t * sumV t + ψv t * deriv sumV t := fun t => by
        rw [hrv_eq]
        exact ((hψv_cd.differentiable (by simp) t).hasDerivAt.fun_mul
          (hsumV_p.contDiff.differentiable (by norm_num) t).hasDerivAt).deriv
      have hd2_rv : deriv (deriv varrhoV) x =
          deriv (deriv ψv) x * sumV x + 2 * deriv ψv x * deriv sumV x + ψv x * deriv (deriv sumV) x := by
        conv_lhs => rw [show deriv varrhoV = _ from funext hd1_rv]
        have hψv'_cd : ContDiff ℝ ∞ (deriv ψv) := (contDiff_infty_iff_deriv.mp hψv_cd).2
        have ha := (hψv'_cd.differentiable (by simp) x).hasDerivAt.fun_mul
          (hsumV_p.contDiff.differentiable (by norm_num) x).hasDerivAt
        have hb := (hψv_cd.differentiable (by simp) x).hasDerivAt.fun_mul
          (hsumV_p.contDiff1.differentiable one_ne_zero x).hasDerivAt
        have h := (ha.fun_add hb).deriv; linarith only [h]
      have h0 : |varrhoV x| ≤ Nr.eval a₀ * (1 + x) := by
        rw [hrv_eq, abs_mul]
        calc |ψv x| * |sumV x| ≤ 1 * (N_v0.eval a₀ * (1 + x)) := mul_le_mul hψv0 hsv0 (abs_nonneg _) zero_le_one
          _ = N_v0.eval a₀ * (1 + x) := one_mul _
          _ ≤ Nr.eval a₀ * (1 + x) := mul_le_mul_of_nonneg_right hNv0_le (by linarith only [hx])
      have h12 : |deriv varrhoV x| + |deriv (deriv varrhoV) x| ≤ Nr.eval a₀ * P₀ ^ 4 * (1 + x) ^ 3 := by
        have htri1 : |deriv varrhoV x| ≤ M₁ * |sumV x| + |deriv sumV x| := by
          rw [hd1_rv x]
          have h := abs_add_le (deriv ψv x * sumV x) (ψv x * deriv sumV x)
          rw [abs_mul, abs_mul] at h
          have ha := mul_le_mul_of_nonneg_right hψv1 (abs_nonneg (sumV x))
          have hb := mul_le_mul_of_nonneg_right hψv0 (abs_nonneg (deriv sumV x))
          linarith only [h, ha, hb]
        have htri2 : |deriv (deriv varrhoV) x| ≤ M₂ * |sumV x| + 2 * M₁ * |deriv sumV x| + |deriv (deriv sumV) x| := by
          rw [hd2_rv]
          have h := (abs_add_le (deriv (deriv ψv) x * sumV x + 2 * deriv ψv x * deriv sumV x)
            (ψv x * deriv (deriv sumV) x)).trans (add_le_add (abs_add_le _ _) le_rfl)
          have ha : |deriv (deriv ψv) x * sumV x| ≤ M₂ * |sumV x| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hψv2 (abs_nonneg _)
          have hb : |2 * deriv ψv x * deriv sumV x| ≤ 2 * M₁ * |deriv sumV x| := by
            rw [abs_mul, abs_mul, abs_two]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψv1 zero_le_two) (abs_nonneg _)
          have hc : |ψv x * deriv (deriv sumV) x| ≤ |deriv (deriv sumV) x| := by
            rw [abs_mul]; have := mul_le_mul_of_nonneg_right hψv0 (abs_nonneg (deriv (deriv sumV) x)); linarith only [this]
          linarith only [h, ha, hb, hc]
        have hcomb : |deriv varrhoV x| + |deriv (deriv varrhoV) x| ≤
            (1 + M₁ + M₂) * |sumV x| + (1 + 2 * M₁) * (|deriv sumV x| + |deriv (deriv sumV) x|) := by
          nlinarith only [htri1, htri2, hM₁, hM₂, abs_nonneg (sumV x), abs_nonneg (deriv sumV x), abs_nonneg (deriv (deriv sumV) x)]
        have hpart1 : (1 + M₁ + M₂) * |sumV x| ≤ (1 + M₁ + M₂) * N_v0.eval a₀ * P₀ ^ 4 * (1 + x) ^ 3 := by
          have h1x : 1 + x ≤ (1 + x) ^ 3 := le_self_pow₀ (by linarith only [hx]) (by norm_num)
          have hP4 : (1 : ℝ) ≤ P₀ ^ 4 := one_le_pow₀ hP1
          have h1 := mul_le_mul_of_nonneg_left hsv0 (by positivity : 0 ≤ 1 + M₁ + M₂)
          have h2 : (1 + M₁ + M₂) * N_v0.eval a₀ * (1 + x) ≤ (1 + M₁ + M₂) * N_v0.eval a₀ * P₀ ^ 4 * (1 + x) ^ 3 := by
            have hnn : 0 ≤ (1 + M₁ + M₂) * N_v0.eval a₀ := by have := N_v0.eval_nonneg ha0.le; positivity
            calc (1 + M₁ + M₂) * N_v0.eval a₀ * (1 + x)
                = (1 + M₁ + M₂) * N_v0.eval a₀ * 1 * (1 + x) := by ring
              _ ≤ (1 + M₁ + M₂) * N_v0.eval a₀ * P₀ ^ 4 * (1 + x) ^ 3 := by gcongr
          linarith only [h1, h2]
        have hpart2 : (1 + 2 * M₁) * (|deriv sumV x| + |deriv (deriv sumV) x|) ≤
            40000 * (1 + M₁ + M₂) * (1 + Cf_pin) * (1 + Ml) * M₀.eval a₀ *
              (Cmb * (1 + a₀) ^ (nmb + 1) + Namp.eval a₀ + 1) * P₀ ^ 4 * (1 + x) ^ 3 := by
          have h1 := mul_le_mul_of_nonneg_left hsv12 (by positivity : 0 ≤ 1 + 2 * M₁)
          have h1x : (1 + x) ^ 2 ≤ (1 + x) ^ 3 := pow_le_pow_right₀ (by linarith only [hx]) (by norm_num)
          have hM_le : (1 + 2 * M₁) * 18000 ≤ 40000 * (1 + M₁ + M₂) := by linarith only [hM₁, hM₂]
          have hnn : 0 ≤ (1 + Cf_pin) * (1 + Ml) * M₀.eval a₀ *
              (Cmb * (1 + a₀) ^ (nmb + 1) + Namp.eval a₀ + 1) * P₀ ^ 4 := by
            have := M₀.eval_nonneg ha0.le; have := Namp.eval_nonneg ha0.le; positivity
          calc (1 + 2 * M₁) * (|deriv sumV x| + |deriv (deriv sumV) x|)
              ≤ ((1 + 2 * M₁) * 18000) * ((1 + Cf_pin) * (1 + Ml) * M₀.eval a₀ *
                  (Cmb * (1 + a₀) ^ (nmb + 1) + Namp.eval a₀ + 1) * P₀ ^ 4) * (1 + x) ^ 2 := by linarith only [h1]
            _ ≤ (40000 * (1 + M₁ + M₂)) * ((1 + Cf_pin) * (1 + Ml) * M₀.eval a₀ *
                  (Cmb * (1 + a₀) ^ (nmb + 1) + Namp.eval a₀ + 1) * P₀ ^ 4) * (1 + x) ^ 3 := by gcongr
            _ = _ := by ring
        have hNv2_eval : N_v2.eval a₀ =
            40000 * (1 + M₁ + M₂) * (1 + Cf_pin) * (1 + Ml) * M₀.eval a₀ *
              (Cmb * (1 + a₀) ^ (nmb + 1) + Namp.eval a₀ + 1) +
            (1 + M₁ + M₂) * N_v0.eval a₀ := by
          simp only [N_v2, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const,
            PosPoly.eval_oneAddPow, PosPoly.eval_smulPos]; ring
        have htot : |deriv varrhoV x| + |deriv (deriv varrhoV) x| ≤ N_v2.eval a₀ * P₀ ^ 4 * (1 + x) ^ 3 := by
          rw [hNv2_eval]; linarith only [hcomb, hpart1, hpart2]
        exact htot.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNv2_le (by positivity)) (by positivity))
      exact ⟨h0, h12⟩
  exact ⟨hru_3.1, hru_3.2.1, hru_3.2.2, hrv_2.1, hrv_2.2⟩


end ThermoBlowup.Dyn.Final.F
