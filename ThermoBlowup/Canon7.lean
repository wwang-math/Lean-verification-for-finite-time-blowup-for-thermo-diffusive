/-
Copyright (c) 2026. All rights reserved.

# Track R (Items 9 & 11): Named Fuel Resolvent Drift-Source Lemma & Strengthened Track S Theorems

This file provides:
1. Named single-parameter fuel resolvent `Canon.fuelRes` (with characterization and uniqueness
   lemmas `fuelRes_spec`, `fuelRes_isResolventOn`, `fuelRes_eq_of_isResolventOn`,
   `commonLin_eq_canon`) and named dilation sources `Canon.dilUS`, `Canon.dilUA`
   (`D u_i = -x u_i'` for `Canon.phiS`, `Canon.phiA`).
2. **Item 9 — `driftsourcev4_fuel_canon`** (`driftsourcev4:fuel`, paper lines 16217–16380):
   instantiated directly on BOTH actual dilation sources `g_u = D u_s` (`Canon.dilUS`) and
   `g_u = D u_amp` (`Canon.dilUA`), for every fixed `A ≥ 0`, with ZERO hypotheses on `g_u` and
   existential binders restricted strictly to real constants.
3. **Item 11a — `fasttransferv4_theorem_family'`** (`fasttransferv4:theorem`, paper lines
   8694–8726): restated for the named canonical objects `innerOmega1`, `Canon.prof`, `Canon.L`,
   `Canon.res`, `Canon.Ps`, `Canon.lamF`, `Canon.rieszF`, `Canon.phiF`, and strengthened with
   the explicit lower bound `A₀ * a ^ 2 ≤ Canon.lamF K K' ν β`.
4. **Item 11b — `frozenallv4_five_family'`** (`frozenallv4:five`, paper lines 8927–8947):
   restated for the named canonical objects `innerOmega1`, `Canon.prof`, `Canon.L`, `Canon.res`,
   `Canon.Ps`, `Canon.lamS/lamA/lam1/lam2/lamF`, `Canon.rieszS/rieszA/riesz1/riesz2/rieszF`,
   and strengthened with the explicit lower bound `-(a / 32) ≤ Canon.lamS K K' ν β`.
-/
import ThermoBlowup.Canon2
import ThermoBlowup.Wave2_W5
import ThermoBlowup.CentralSp9
import ThermoBlowup.CentralSp7
import ThermoBlowup.SpecChain9
import ThermoBlowup.SpecChain10

open MeasureTheory Set Filter Topology Metric Complex ThermoBlowup.Wave2
open scoped Real ComplexConjugate InnerProductSpace Interval

namespace ThermoBlowup.Canon

/-! ### Section 1: Named Fuel Resolvent and Dilation Sources -/

section FuelAndDilation

variable (K K' : ℝ → ℝ → ℝ)

/-- Canonical fuel-operator resolvent `Φ_β(z) = (z - T_β)⁻¹` of
`commonLin ha hν1 hν2 (Canon.prof K K' ν β).Vm` on its resolvent set. -/
noncomputable def fuelRes (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) :
    ℂ → Lp ℂ 2 (ouMeasure (Canon.a K K' ν β)) →L[ℂ] Lp ℂ 2 (ouMeasure (Canon.a K K' ν β)) :=
  (fuel_resolvent_family ha hν1 hν2 (Canon.prof K K' ν β).Vm).choose

lemma fuelRes_spec {K K' : ℝ → ℝ → ℝ} {ν β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) :
    let T := commonLin ha hν1 hν2 (Canon.prof K K' ν β).Vm
    IsResolventOn T (nonEig T) (Canon.fuelRes K K' ν β hν1 hν2 ha) ∧
    DifferentiableOn ℂ (Canon.fuelRes K K' ν β hν1 hν2 ha) (nonEig T) ∧
    IsOpen (nonEig T) ∧
    ∀ z, IsCompactOperator (Canon.fuelRes K K' ν β hν1 hν2 ha z) :=
  (fuel_resolvent_family ha hν1 hν2 (Canon.prof K K' ν β).Vm).choose_spec

lemma fuelRes_isResolventOn {K K' : ℝ → ℝ → ℝ} {ν β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) :
    IsResolventOn (commonLin ha hν1 hν2 (Canon.prof K K' ν β).Vm)
      (nonEig (commonLin ha hν1 hν2 (Canon.prof K K' ν β).Vm))
      (Canon.fuelRes K K' ν β hν1 hν2 ha) :=
  (fuelRes_spec hν1 hν2 ha).1

lemma commonLin_eq_canon {K K' : ℝ → ℝ → ℝ} {ν β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) {Pr : CoupledProfile}
    (hE : Pr.E = profE K K' β ν (mZero K K' β ν))
    (hμ : Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
    (hF : ∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0)) :
    commonLin ha hν1 hν2 Pr.Vm = commonLin ha hν1 hν2 (Canon.prof K K' ν β).Vm := by
  have hc := isCanonProf_of_exists hE hμ hF
  ext1 u
  have hVm : Pr.Vm.op (u : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β))) =
      (Canon.prof K K' ν β).Vm.op (u : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β))) := by
    apply Lp.ext
    filter_upwards [Pr.Vm.op_ae u, (Canon.prof K K' ν β).Vm.op_ae u] with x h1 h2
    rw [h1, h2]
    simp only [CoupledProfile.Vm, hE, hμ, hc.1, hc.2.1]
    rfl
  change hermOp ha _ (ouGen ha u) + Pr.Vm.op u =
    hermOp ha _ (ouGen ha u) + (Canon.prof K K' ν β).Vm.op u
  rw [hVm]

lemma fuelRes_eq_of_isResolventOn {K K' : ℝ → ℝ → ℝ} {ν β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) {U : Set ℂ}
    {Φ : ℂ → Lp ℂ 2 (ouMeasure (Canon.a K K' ν β)) →L[ℂ] Lp ℂ 2 (ouMeasure (Canon.a K K' ν β))}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 (Canon.prof K K' ν β).Vm) U Φ)
    {z : ℂ} (hzU : z ∈ U) (hzN : z ∈ nonEig (commonLin ha hν1 hν2 (Canon.prof K K' ν β).Vm)) :
    Φ z = Canon.fuelRes K K' ν β hν1 hν2 ha z := by
  apply ContinuousLinearMap.ext; intro g
  have h1 := HΦ.right z hzU g
  have h2 := (fuelRes_isResolventOn hν1 hν2 ha).left z hzN ⟨Φ z g, HΦ.mem z hzU g⟩
  simpa [h1] using h2.symm

/-- Canonical fuel dilation source `D u_s = -x u_s'` in `X_β` for the weak column `Canon.phiS`. -/
noncomputable def dilUS (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β)) :=
  -dilOp ha ⟨(Canon.phiS K K' ν β hν1 hν2 ha : H2 (Canon.a K K' ν β)).1,
    (Submodule.mem_prod.mp (Canon.phiS K K' ν β hν1 hν2 ha).2).1⟩

/-- Canonical fuel dilation source `D u_amp = -x u_amp'` in `X_β` for the amplitude column
`Canon.phiA`. -/
noncomputable def dilUA (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β)) :=
  -dilOp ha ⟨(Canon.phiA K K' ν β hν1 hν2 ha : H2 (Canon.a K K' ν β)).1,
    (Submodule.mem_prod.mp (Canon.phiA K K' ν β hν1 hν2 ha).2).1⟩

private lemma ouRepD_smul_nonneg {a : ℝ} (ha : 0 < a) (c : ℂ) (u : ouDomain ha)
    {x : ℝ} (hx : 0 ≤ x) :
    ouRepD ha (c • u : ouDomain ha) x = c * ouRepD ha u x := by
  rcases hx.eq_or_lt with rfl | hpos
  · rw [(ouRep_domain ha (c • u)).2.1, (ouRep_domain ha u).2.1, mul_zero]
  · have h1 := (ouRep_domain ha (c • u)).2.2.1 x hpos
    have h2 := ((ouRep_domain ha u).2.2.1 x hpos).const_mul c
    have hev : ouRep ha (c • u : ouDomain ha) =ᶠ[𝓝 x] fun t => c * ouRep ha u t := by
      filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hpos)] with t ht
      exact ouRep_smul_of_mem ha c (mem_formDomain_of_ouDomain ha u)
        (mem_formDomain_of_ouDomain ha (c • u)) (mem_Ioi.mp ht).le
    exact h1.unique (h2.congr_of_eventuallyEq hev)

private lemma log_div_le_of_three_le {x y : ℝ} (hx3 : 3 ≤ x) (hxy : x ≤ y) :
    Real.log y / y ≤ Real.log x / x := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h1lx : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hx3
  have hlog_div := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at hlog_div
  have hmul : x * (Real.log y - Real.log x) ≤ y - x := by
    have := mul_le_mul_of_nonneg_left hlog_div hx0.le
    have hrhs : x * (y / x - 1) = y - x := by field_simp [hx0.ne']
    linarith only [this, hrhs]
  have hyx : y - x ≤ (y - x) * Real.log x :=
    le_mul_of_one_le_right (by linarith) h1lx
  have hcross : x * Real.log y ≤ y * Real.log x := by linarith
  rw [div_le_div_iff₀ hy0 hx0]
  linarith

private lemma one_le_hilbNorm_of_prod_norm_one {a : ℝ} {U : H2 a} (hU : ‖U‖ = 1) :
    1 ≤ hilbNorm U := by
  have hmax : max ‖U.1‖ ‖U.2‖ = 1 := by simpa [Prod.norm_def] using hU
  have hsq : 1 ≤ hilbNormSq U := by
    unfold hilbNormSq
    rcases le_total ‖U.1‖ ‖U.2‖ with h | h
    · rw [max_eq_right h] at hmax; rw [hmax, one_pow]; linarith [sq_nonneg ‖U.1‖]
    · rw [max_eq_left h] at hmax; rw [hmax, one_pow]; linarith [sq_nonneg ‖U.2‖]
  unfold hilbNorm
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (hilbNormSq U) := Real.sqrt_le_sqrt hsq

private lemma add_one_pow_le_two_pow_mul {a : ℝ} (ha1 : 1 ≤ a) (n : ℕ) :
    (a + 1) ^ n ≤ 2 ^ n * a ^ n := by
  calc (a + 1) ^ n ≤ (2 * a) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    _ = 2 ^ n * a ^ n := mul_pow 2 a n

end FuelAndDilation

/-! ### Section 2: Track R Item 9 — Lemma `driftsourcev4:fuel` for `D u_s` and `D u_amp` -/

section DriftSourceFuelCanon

set_option maxHeartbeats 1600000 in
/-- **Track R Item 9 — Lemma `driftsourcev4:fuel` (`paper.txt` lines 16217–16380)** instantiated
on BOTH actual dilation sources `D u_s = Canon.dilUS` and `D u_amp = Canon.dilUA`, for every
fixed `ν ∈ [1/2, 1)`, `0 < ρ ≤ 1/32`, `M ≥ 0`, and `A ≥ 0`.

Existential binders: ONLY the real constants `Cout, Dout, β_min`. -/
theorem driftsourcev4_fuel_canon {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν ρ M A : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) (hM : 0 ≤ M) (hA : 0 ≤ A) :
    ∃ Cout Dout : ℝ, 0 ≤ Cout ∧ 0 ≤ Dout ∧ ∃ β_min : ℝ, ∀ β ≥ β_min,
      0 < Canon.a K K' ν β ∧
      ∀ (ha : 0 < Canon.a K K' ν β),
        let a := Canon.a K K' ν β
        let Ps := Canon.Ps K K' ν β
        let Pr := Canon.prof K K' ν β
        let Φ := Canon.fuelRes K K' ν β hν1 hν2.le ha
        let gS := Canon.dilUS K K' ν β hν1 hν2.le ha
        let gA := Canon.dilUA K K' ν β hν1 hν2.le ha
        0 < Ps ∧
        IsCanonProf K K' ν β Pr ∧
        ∀ z : ℂ, ‖z‖ = ρ * a →
          z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) ∧
          -- All four assertions of Lemma `driftsourcev4:fuel` for `Y_s = Φ(z) (D u_s)`
          ‖Φ z gS‖ ≤ Cout * a ^ Dout ∧
          (∀ x ∈ R10.obsStrip Ps M, ‖ouRep ha (Φ z gS) x‖ ≤ Cout * a ^ Dout / Ps) ∧
          (∫ x in (0 : ℝ)..2, Pr.E x * ‖ouRep ha (Φ z gS) x‖) ≤ Cout * a ^ Dout ∧
          (∀ x ≥ 2, ‖ouRep ha (Φ z gS) x‖ ≤ Ps ^ (-A) * (1 + x) ^ 2) ∧
          -- All four assertions of Lemma `driftsourcev4:fuel` for `Y_amp = Φ(z) (D u_amp)`
          ‖Φ z gA‖ ≤ Cout * a ^ Dout ∧
          (∀ x ∈ R10.obsStrip Ps M, ‖ouRep ha (Φ z gA) x‖ ≤ Cout * a ^ Dout / Ps) ∧
          (∫ x in (0 : ℝ)..2, Pr.E x * ‖ouRep ha (Φ z gA) x‖) ≤ Cout * a ^ Dout ∧
          (∀ x ≥ 2, ‖ouRep ha (Φ z gA) x‖ ≤ Ps ^ (-A) * (1 + x) ^ 2) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hN₀ : pocketN0 ≤ pocketN0 := le_rfl
  -- (1) Forcing family gives dilation `X`-norms and hot derivative decay `Ps^{-(A+11)}`
  obtain ⟨K_h9, _, _, _, _, _, C_h9, _, N_D9, _, _, _,
      _, hKh9_100, _, _, _, _, _, _, hCh9_0, _, hND9_0, _, _, _, β_9, hfor9⟩ :=
    CentralSp.centralenvv4_forcing_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
      (K_strip := 0) le_rfl (H := A + 6) (by linarith) (C_ld := 0) (k_ld := 0) le_rfl
  -- (2) Variation family gives `∫₀² ‖u_i'‖ ≤ C_tv2 * (a + 1)^28`
  obtain ⟨_, _, C_tv2, _, _, _, _, _, _, _, _, hCtv2_0, _, _, _, _, _, _, β_7, hvar7⟩ :=
    CentralSp.centralspacev4_variation_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
      (R_end := 2) (by norm_num) (J := 1) zero_le_one (Hexp := 10) (by norm_num) (q := 0) le_rfl
  -- (3) Static canonical identification bundle + uniform fuel common family
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := canon_central_static_family hF hν1 hν2
  obtain ⟨β_fc, hfc⟩ := fuelcommonv4_family_uniform hF
  -- (4) Concrete polynomial input constants for `Wave2.driftsourcev4_fuel_family`
  let Cg : ℝ := max ((2 * N_D9 + 2 * C_h9 + 1) * 2 ^ 24) (2 * C_tv2 * 2 ^ 28)
  let Dg : ℝ := 28
  let Kh : ℝ := K_h9 + 4
  let H_in : ℝ := A + 6
  let CH : ℝ := C_h9 * 2 ^ 22
  let DH : ℝ := 22
  have hCg : 0 ≤ Cg := le_trans (by positivity) (le_max_left _ _)
  have hKh : 0 ≤ Kh := by dsimp only [Kh]; linarith
  have hCH : 0 ≤ CH := by dsimp only [CH]; positivity
  obtain ⟨Cout, Dout, hCout0, hDout0, β_w5, hw5⟩ :=
    Wave2.driftsourcev4_fuel_family hF hν1 hν2 hρ0 hρ1 hM hA hCg (by norm_num : (0 : ℝ) ≤ Dg)
      hKh (le_refl (A + 6)) hCH (by norm_num : (0 : ℝ) ≤ DH)
  refine ⟨Cout, Dout, hCout0, hDout0,
    max (max (max β_9 β_7) (max β_st β_fc)) (max β_w5 100), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ9, hβ7⟩, ⟨hβst, hβfc⟩⟩, ⟨hβw5, _⟩⟩ := hβ
  obtain ⟨ha0, hst_at⟩ := hst β hβst
  refine ⟨ha0, fun ha => ?_⟩
  let a := Canon.a K K' ν β
  let Ps := Canon.Ps K K' ν β
  let Pr := Canon.prof K K' ν β
  obtain ⟨ha800, hc, _, _, _, _, hPs0, _, _, _,
      hlamS_neg, _, hlamA_pos, _, _,
      hSs, hdistS, hks, _,
      hSa, habsA, hka, honlyA, _, honlyC,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hst_at ha
  have ha1 : 1 ≤ a := by linarith only [ha800]
  -- Extract `driftsourcev4_fuel_family`, `centralenvv4_forcing_family`, `centralspacev4_variation_family`, `fuelcommon`
  obtain ⟨ha_w5, Pr_w5, Φ_w5, Ps_w5, hPs_w5_0, hPE_w5, hPμ_w5, hPF_w5, HΦ_w5,
      ⟨ξm_w5, hξm_w5_0, hξm_w5_max, hPs_w5_eq⟩, hw5_use⟩ := hw5 β hβw5
  obtain ⟨ha_9, Pr_9, _, Ps_9, lamS_9, lamA_9, _, _, _, φS_9, φA_9, _,
      hPE_9, hPμ_9, hPF_9, _, _, _, hPs9_100, hDir_9,
      _, _, _, _, _,
      hlamS9_neg, hlamS9_le1, _, hφS9_eig, hφS9_norm, hφS9_star,
      _, _, hlamA9_rad, _, hφA9_eig, hφA9_0, _, _, _, _,
      _, _, hS9_hot, hA9_hot, ⟨hS9_dil, _⟩, ⟨hA9_dil, _⟩, _, _⟩ := hfor9 β hβ9
  obtain ⟨ha_7, Pr_7, _, Ps_7, lamS_7, lamA_7, φS_7, φA_7, _,
      hPE_7, hPμ_7, hPF_7, _, _, _, _, _, _,
      hlamS7_neg, hlamS7_le1, _, hφS7_eig, hφS7_norm, hφS7_star,
      _, hlamA7_rad, hφA7_eig, hφA7_0, _, _, _, _, _,
      hS7_tv2, _, hA7_tv2, _, _, _, _, _, _, _⟩ := hvar7 β hβ7
  obtain ⟨ha_fc, _, _, _, _, Hc_fc, _, _, _⟩ := hfc β hβfc ν hνI
  -- Align `Ps_w5 = Ps` and prove `Ps ≤ Ps_9`
  have hPs_w5_canon : Ps_w5 = Ps := by
    rw [hPs_w5_eq]; exact (Ps_eq_of_maximizer hξm_w5_0 hξm_w5_max).symm
  have hPs_le_Ps9 : Ps ≤ Ps_9 := by
    have hE_le := (hDir_9.hE ξm_w5 hξm_w5_0).2
    rw [hPE_9, profE, max_eq_left hξm_w5_0] at hE_le
    have hPs9_0 : 0 < Ps_9 := by linarith only [hPs9_100]
    have hsq : 2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm_w5) / ν ≤ Ps_9 ^ 2 := by
      rw [div_le_iff₀ hν0]; linarith
    calc Ps = Real.sqrt (2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm_w5) / ν) := by
          rw [← hPs_w5_canon, hPs_w5_eq]; rfl
      _ ≤ Real.sqrt (Ps_9 ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Ps_9 := Real.sqrt_sq hPs9_0.le
  have hPs_ge_3 : 3 ≤ Ps := by
    have hPb_le : Pstar a ≤ 2 * Ps := (hst_at ha).2.2.2.2.2.2.2.2.2.1
    have hP4 : a ^ 4 / 384 ≤ Pstar a := Pstar_ge_pow4 ha1
    have ha4 : (800 : ℝ) ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (by norm_num) ha800 4
    linarith only [hPb_le, hP4, ha4]
  -- Align `φS_9, φA_9` and `φS_7, φA_7` with `Canon.phiS, Canon.phiA`
  have hL_eq_9 : ∀ w : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le Pr_9.Vm Pr_9.Bm (Pr_9.Cm hν0) (Pr_9.Rm hν0) w =
        Canon.L K K' ν β hν1 hν2.le ha w :=
    coupledOp_eq_canonL hν1 hν2.le ha hPE_9 hPμ_9 hPF_9
  have hL_eq_7 : ∀ w : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le Pr_7.Vm Pr_7.Bm (Pr_7.Cm hν0) (Pr_7.Rm hν0) w =
        Canon.L K K' ν β hν1 hν2.le ha w :=
    coupledOp_eq_canonL hν1 hν2.le ha hPE_7 hPμ_7 hPF_7
  let φS9' : (ouDomain ha).prod (ouDomain ha) := φS_9
  let φA9' : (ouDomain ha).prod (ouDomain ha) := φA_9
  let φS7' : (ouDomain ha).prod (ouDomain ha) := φS_7
  let φA7' : (ouDomain ha).prod (ouDomain ha) := φA_7
  have hφS9_norm' : ‖(φS9' : H2 a)‖ = 1 := hφS9_norm
  have hφS7_norm' : ‖(φS7' : H2 a)‖ = 1 := hφS7_norm
  have hφA9_0' : ouRep ha (φA9' : H2 a).1 0 = 1 := hφA9_0
  have hφA7_0' : ouRep ha (φA7' : H2 a).1 0 = 1 := hφA7_0
  have hφS9_star' : star (φS9' : H2 a) = φS9' := hφS9_star
  have hφS7_star' : star (φS7' : H2 a) = φS7' := hφS7_star
  have hφS9_ne : (φS9' : H2 a) ≠ 0 := by
    intro h0; have := hφS9_norm'; rw [h0, norm_zero] at this; norm_num at this
  have hφS7_ne : (φS7' : H2 a) ≠ 0 := by
    intro h0; have := hφS7_norm'; rw [h0, norm_zero] at this; norm_num at this
  have hφS9_L : Canon.L K K' ν β hν1 hν2.le ha φS9' = (lamS_9 : ℂ) • (φS9' : H2 a) := by
    rw [← hL_eq_9]; exact hφS9_eig
  have hφS7_L : Canon.L K K' ν β hν1 hν2.le ha φS7' = (lamS_7 : ℂ) • (φS7' : H2 a) := by
    rw [← hL_eq_7]; exact hφS7_eig
  have hlamS9_eq : lamS_9 = Canon.lamS K K' ν β := by
    have hlt : ‖(lamS_9 : ℂ)‖ < 1 / 32 * a := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS9_le1, ha800]
    rcases honlyC φS9' (lamS_9 : ℂ) hφS9_ne hφS9_L hlt with h | h
    · exact Complex.ofReal_injective h
    · exfalso; have h' := Complex.ofReal_injective h; linarith only [h', hlamS9_neg, hlamA_pos]
  have hlamS7_eq : lamS_7 = Canon.lamS K K' ν β := by
    have hlt : ‖(lamS_7 : ℂ)‖ < 1 / 32 * a := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS7_le1, ha800]
    rcases honlyC φS7' (lamS_7 : ℂ) hφS7_ne hφS7_L hlt with h | h
    · exact Complex.ofReal_injective h
    · exfalso; have h' := Complex.ofReal_injective h; linarith only [h', hlamS7_neg, hlamA_pos]
  have hφA9_L : Canon.L K K' ν β hν1 hν2.le ha φA9' = (lamA_9 : ℂ) • (φA9' : H2 a) := by
    rw [← hL_eq_9]; exact hφA9_eig
  have hφA7_L : Canon.L K K' ν β hν1 hν2.le ha φA7' = (lamA_7 : ℂ) • (φA7' : H2 a) := by
    rw [← hL_eq_7]; exact hφA7_eig
  have hφA9_ne : (φA9' : H2 a) ≠ 0 := by
    intro h0; have := hφA9_0'
    rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha le_rfl] at this; exact zero_ne_one this
  have hφA7_ne : (φA7' : H2 a) ≠ 0 := by
    intro h0; have := hφA7_0'
    rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha le_rfl] at this; exact zero_ne_one this
  have hlamA9_eq : lamA_9 = Canon.lamA K K' ν β :=
    Complex.ofReal_injective (honlyA φA9' (lamA_9 : ℂ) hφA9_ne hφA9_L
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hlamA9_rad))
  have hlamA7_eq : lamA_7 = Canon.lamA K K' ν β :=
    Complex.ofReal_injective (honlyA φA7' (lamA_7 : ℂ) hφA7_ne hφA7_L
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hlamA7_rad))
  have hphiA_eq_9 : Canon.phiA K K' ν β hν1 hν2.le ha = φA9' :=
    phiA_eq hν1 hν2 ha hSa hka habsA (by rw [← hlamA9_eq]; exact hφA9_L) hφA9_0'
  have hphiA_eq_7 : Canon.phiA K K' ν β hν1 hν2.le ha = φA7' :=
    phiA_eq hν1 hν2 ha hSa hka habsA (by rw [← hlamA7_eq]; exact hφA7_L) hφA7_0'
  -- Scaling relation `Canon.phiS = (c9 : ℂ) • φS9'` (`|c9| ≤ 1`) and `Canon.phiS = (c7 : ℂ) • φS7'` (`|c7| ≤ 1`)
  have hrs_pos : 0 < 1 / 4 * ‖pocketZ0 a ν‖ := lt_of_le_of_lt dist_nonneg hdistS
  obtain ⟨s9, hs9_pm, hφS9_sc⟩ := real_eigen_eq_smul_canonUnitEigen hν1 hν2.le ha hrs_pos hSs hks
    hdistS (by rw [← hlamS9_eq]; exact hφS9_L) hφS9_star' hφS9_ne
  obtain ⟨s7, hs7_pm, hφS7_sc⟩ := real_eigen_eq_smul_canonUnitEigen hν1 hν2.le ha hrs_pos hSs hks
    hdistS (by rw [← hlamS7_eq]; exact hφS7_L) hφS7_star' hφS7_ne
  have hhn9 : 1 ≤ hilbNorm (φS9' : H2 a) := one_le_hilbNorm_of_prod_norm_one hφS9_norm'
  have hhn7 : 1 ≤ hilbNorm (φS7' : H2 a) := one_le_hilbNorm_of_prod_norm_one hφS7_norm'
  let c9 : ℝ := s9 / hilbNorm (φS9' : H2 a)
  let c7 : ℝ := s7 / hilbNorm (φS7' : H2 a)
  have hc9_abs : |c9| ≤ 1 := by
    have hs9_abs : |s9| = 1 := by rcases hs9_pm with rfl | rfl <;> norm_num
    rw [abs_div, hs9_abs, abs_of_pos (by linarith only [hhn9]), div_le_one (by linarith only [hhn9])]
    exact hhn9
  have hc7_abs : |c7| ≤ 1 := by
    have hs7_abs : |s7| = 1 := by rcases hs7_pm with rfl | rfl <;> norm_num
    rw [abs_div, hs7_abs, abs_of_pos (by linarith only [hhn7]), div_le_one (by linarith only [hhn7])]
    exact hhn7
  have hphiS_eq_9 : Canon.phiS K K' ν β hν1 hν2.le ha = (c9 : ℂ) • φS9' := by
    apply Subtype.ext
    show (Canon.phiS K K' ν β hν1 hν2.le ha : H2 a) = (c9 : ℂ) • (φS9' : H2 a)
    change (canonUnitEigen K K' ν β hν1 hν2.le ha (Canon.lamS K K' ν β) : H2 a) = _
    rw [hφS9_sc, smul_smul]
    have hmul : (c9 : ℂ) * ((s9 * hilbNorm (φS9' : H2 a) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      have hs9_sq : s9 * s9 = 1 := by rcases hs9_pm with rfl | rfl <;> norm_num
      have hne : hilbNorm (φS9' : H2 a) ≠ 0 := by linarith only [hhn9]
      have h1 : c9 * (s9 * hilbNorm (φS9' : H2 a)) = 1 := by
        dsimp only [c9]; field_simp [hne]; linarith
      rw [h1, Complex.ofReal_one]
    rw [hmul, one_smul]
  have hphiS_eq_7 : Canon.phiS K K' ν β hν1 hν2.le ha = (c7 : ℂ) • φS7' := by
    apply Subtype.ext
    show (Canon.phiS K K' ν β hν1 hν2.le ha : H2 a) = (c7 : ℂ) • (φS7' : H2 a)
    change (canonUnitEigen K K' ν β hν1 hν2.le ha (Canon.lamS K K' ν β) : H2 a) = _
    rw [hφS7_sc, smul_smul]
    have hmul : (c7 : ℂ) * ((s7 * hilbNorm (φS7' : H2 a) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      have hs7_sq : s7 * s7 = 1 := by rcases hs7_pm with rfl | rfl <;> norm_num
      have hne : hilbNorm (φS7' : H2 a) ≠ 0 := by linarith only [hhn7]
      have h1 : c7 * (s7 * hilbNorm (φS7' : H2 a)) = 1 := by
        dsimp only [c7]; field_simp [hne]; linarith
      rw [h1, Complex.ofReal_one]
    rw [hmul, one_smul]
  -- Pointwise representatives for `gS` and `gA`
  let uS : ouDomain ha := ⟨(Canon.phiS K K' ν β hν1 hν2.le ha : H2 a).1,
    (Submodule.mem_prod.mp (Canon.phiS K K' ν β hν1 hν2.le ha).2).1⟩
  let uA : ouDomain ha := ⟨(Canon.phiA K K' ν β hν1 hν2.le ha : H2 a).1,
    (Submodule.mem_prod.mp (Canon.phiA K K' ν β hν1 hν2.le ha).2).1⟩
  let fS : ℝ → ℂ := fun x => -(x : ℂ) * ouRepD ha uS x
  let fA : ℝ → ℂ := fun x => -(x : ℂ) * ouRepD ha uA x
  have hfS_cont : ContinuousOn fS (Ici 0) :=
    (Complex.continuous_ofReal.neg.continuousOn).mul (ouRep_domain ha uS).1
  have hfA_cont : ContinuousOn fA (Ici 0) :=
    (Complex.continuous_ofReal.neg.continuousOn).mul (ouRep_domain ha uA).1
  have hgS_ae : (Canon.dilUS K K' ν β hν1 hν2.le ha : ℝ → ℂ) =ᵐ[ouMeasure a] fS := by
    change ((-dilOp ha uS : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a] fS
    filter_upwards [Lp.coeFn_neg (dilOp ha uS), dilOp_ae ha uS] with x h1 h2
    rw [h1, Pi.neg_apply, h2]; simp only [fS, neg_mul]
  have hgA_ae : (Canon.dilUA K K' ν β hν1 hν2.le ha : ℝ → ℂ) =ᵐ[ouMeasure a] fA := by
    change ((-dilOp ha uA : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a] fA
    filter_upwards [Lp.coeFn_neg (dilOp ha uA), dilOp_ae ha uA] with x h1 h2
    rw [h1, Pi.neg_apply, h2]; simp only [fA, neg_mul]
  -- Helper: `a ^ (24 : ℝ) ≤ a ^ Dg` and `(a + 1) ^ n ≤ 2 ^ n * a ^ n`
  have ha24_le : a ^ (24 : ℕ) ≤ a ^ Dg := by
    rw [show Dg = ((28 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_right₀ ha1 (by norm_num)
  have ha28_eq : a ^ Dg = a ^ (28 : ℕ) := by
    rw [show Dg = ((28 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have ha22_eq : a ^ DH = a ^ (22 : ℕ) := by
    rw [show DH = ((22 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  -- (A) `X`-norm bounds for `gS` and `gA`
  have hgS_L2 : ‖Canon.dilUS K K' ν β hν1 hν2.le ha‖ ≤ Cg * a ^ Dg := by
    have huS_eq : uS = (c9 : ℂ) • (⟨(φS9' : H2 a).1, (Submodule.mem_prod.mp φS9'.2).1⟩ : ouDomain ha) :=
      Subtype.ext (congrArg (fun p : H2 a => p.1) (congrArg Subtype.val hphiS_eq_9))
    have hd_eq : Canon.dilUS K K' ν β hν1 hν2.le ha =
        -((c9 : ℂ) • dilOp ha ⟨(φS9' : H2 a).1, (Submodule.mem_prod.mp φS9'.2).1⟩) := by
      show -dilOp ha uS = _
      rw [huS_eq, dilOp_smul]
    rw [hd_eq, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |c9| * ‖dilOp ha ⟨(φS9' : H2 a).1, (Submodule.mem_prod.mp φS9'.2).1⟩‖
        ≤ 1 * ((2 * N_D9 + 2 * C_h9 + 1) * (a + 1) ^ 24) :=
          mul_le_mul hc9_abs hS9_dil (norm_nonneg _) zero_le_one
      _ ≤ (2 * N_D9 + 2 * C_h9 + 1) * (2 ^ 24 * a ^ 24) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left (add_one_pow_le_two_pow_mul ha1 24) (by positivity)
      _ = ((2 * N_D9 + 2 * C_h9 + 1) * 2 ^ 24) * a ^ 24 := by ring
      _ ≤ Cg * a ^ Dg := mul_le_mul (le_max_left _ _) ha24_le (by positivity) hCg
  have hgA_L2 : ‖Canon.dilUA K K' ν β hν1 hν2.le ha‖ ≤ Cg * a ^ Dg := by
    have huA_eq : uA = ⟨(φA9' : H2 a).1, (Submodule.mem_prod.mp φA9'.2).1⟩ :=
      Subtype.ext (congrArg (fun p : H2 a => p.1) (congrArg Subtype.val hphiA_eq_9))
    have hd_eq : Canon.dilUA K K' ν β hν1 hν2.le ha =
        -dilOp ha ⟨(φA9' : H2 a).1, (Submodule.mem_prod.mp φA9'.2).1⟩ := by
      show -dilOp ha uA = _; rw [huA_eq]
    rw [hd_eq, norm_neg]
    calc ‖dilOp ha ⟨(φA9' : H2 a).1, (Submodule.mem_prod.mp φA9'.2).1⟩‖
        ≤ (2 * N_D9 + 2 * C_h9 + 1) * (a + 1) ^ 24 := hA9_dil
      _ ≤ (2 * N_D9 + 2 * C_h9 + 1) * (2 ^ 24 * a ^ 24) :=
          mul_le_mul_of_nonneg_left (add_one_pow_le_two_pow_mul ha1 24) (by positivity)
      _ = ((2 * N_D9 + 2 * C_h9 + 1) * 2 ^ 24) * a ^ 24 := by ring
      _ ≤ Cg * a ^ Dg := mul_le_mul (le_max_left _ _) ha24_le (by positivity) hCg
  -- (B) `L¹(0, 2)` bounds for `fS` and `fA`
  have hgS_L1 : (∫ x in (0 : ℝ)..2, ‖fS x‖) ≤ Cg * a ^ Dg := by
    have huS_eq : uS = (c7 : ℂ) • (⟨(φS7' : H2 a).1, (Submodule.mem_prod.mp φS7'.2).1⟩ : ouDomain ha) :=
      Subtype.ext (congrArg (fun p : H2 a => p.1) (congrArg Subtype.val hphiS_eq_7))
    have hpt : ∀ x ∈ Icc (0 : ℝ) 2, ‖fS x‖ ≤ 2 * ‖ouRepD ha (φS7' : H2 a).1 x‖ := fun x hx => by
      dsimp only [fS]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1,
        huS_eq, ouRepD_smul_nonneg ha (c7 : ℂ) _ hx.1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc x * (|c7| * ‖ouRepD ha (φS7' : H2 a).1 x‖)
          ≤ 2 * (1 * ‖ouRepD ha (φS7' : H2 a).1 x‖) :=
            mul_le_mul hx.2 (mul_le_mul_of_nonneg_right hc7_abs (norm_nonneg _))
              (by positivity) (by norm_num)
        _ = 2 * ‖ouRepD ha (φS7' : H2 a).1 x‖ := by ring
    have hi1 : IntervalIntegrable (fun x => ‖fS x‖) volume 0 2 :=
      (hfS_cont.norm.mono fun x (hx : x ∈ Icc (0 : ℝ) 2) => hx.1).intervalIntegrable_of_Icc (by norm_num)
    have hi2 : IntervalIntegrable (fun x => 2 * ‖ouRepD ha (φS7' : H2 a).1 x‖) volume 0 2 :=
      ((continuousOn_const.mul ((ouRep_domain ha ⟨(φS7' : H2 a).1,
        (Submodule.mem_prod.mp φS7'.2).1⟩).1.norm)).mono fun x (hx : x ∈ Icc (0 : ℝ) 2) => hx.1).intervalIntegrable_of_Icc
        (by norm_num)
    have hint := intervalIntegral.integral_mono_on (by norm_num) hi1 hi2 hpt
    rw [intervalIntegral.integral_const_mul] at hint
    calc ∫ x in (0 : ℝ)..2, ‖fS x‖
        ≤ 2 * ∫ x in (0 : ℝ)..2, ‖ouRepD ha (φS7' : H2 a).1 x‖ := hint
      _ ≤ 2 * (C_tv2 * (a + 1) ^ 28) := mul_le_mul_of_nonneg_left hS7_tv2 (by norm_num)
      _ ≤ 2 * (C_tv2 * (2 ^ 28 * a ^ 28)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_one_pow_le_two_pow_mul ha1 28) hCtv2_0)
            (by norm_num)
      _ = (2 * C_tv2 * 2 ^ 28) * a ^ Dg := by rw [ha28_eq]; ring
      _ ≤ Cg * a ^ Dg := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hgA_L1 : (∫ x in (0 : ℝ)..2, ‖fA x‖) ≤ Cg * a ^ Dg := by
    have huA_eq : uA = ⟨(φA7' : H2 a).1, (Submodule.mem_prod.mp φA7'.2).1⟩ :=
      Subtype.ext (congrArg (fun p : H2 a => p.1) (congrArg Subtype.val hphiA_eq_7))
    have hpt : ∀ x ∈ Icc (0 : ℝ) 2, ‖fA x‖ ≤ 2 * ‖ouRepD ha (φA7' : H2 a).1 x‖ := fun x hx => by
      dsimp only [fA]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1, huA_eq]
      exact mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _)
    have hi1 : IntervalIntegrable (fun x => ‖fA x‖) volume 0 2 :=
      (hfA_cont.norm.mono fun x (hx : x ∈ Icc (0 : ℝ) 2) => hx.1).intervalIntegrable_of_Icc (by norm_num)
    have hi2 : IntervalIntegrable (fun x => 2 * ‖ouRepD ha (φA7' : H2 a).1 x‖) volume 0 2 :=
      ((continuousOn_const.mul ((ouRep_domain ha ⟨(φA7' : H2 a).1,
        (Submodule.mem_prod.mp φA7'.2).1⟩).1.norm)).mono fun x (hx : x ∈ Icc (0 : ℝ) 2) => hx.1).intervalIntegrable_of_Icc
        (by norm_num)
    have hint := intervalIntegral.integral_mono_on (by norm_num) hi1 hi2 hpt
    rw [intervalIntegral.integral_const_mul] at hint
    calc ∫ x in (0 : ℝ)..2, ‖fA x‖
        ≤ 2 * ∫ x in (0 : ℝ)..2, ‖ouRepD ha (φA7' : H2 a).1 x‖ := hint
      _ ≤ 2 * (C_tv2 * (a + 1) ^ 28) := mul_le_mul_of_nonneg_left hA7_tv2 (by norm_num)
      _ ≤ 2 * (C_tv2 * (2 ^ 28 * a ^ 28)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_one_pow_le_two_pow_mul ha1 28) hCtv2_0)
            (by norm_num)
      _ = (2 * C_tv2 * 2 ^ 28) * a ^ Dg := by rw [ha28_eq]; ring
      _ ≤ Cg * a ^ Dg := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  -- (C) Hot-tail bounds on `x ≥ xof Ps innerC0 (Kh * log Ps)`
  have hxh_mono : xof Ps_9 innerC0 (K_h9 * Real.log Ps_9) ≤ xof Ps innerC0 (Kh * Real.log Ps) := by
    unfold xof
    have hld := log_div_le_of_three_le hPs_ge_3 hPs_le_Ps9
    have hc0 := innerC0_bounds
    have hPs9_0 : 0 < Ps_9 := by linarith only [hPs9_100]
    have hlogPs1 : 1 ≤ Real.log Ps := by
      rw [Real.le_log_iff_exp_le hPs0]
      exact (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hPs_ge_3
    have h1 : (K_h9 * Real.log Ps_9 - innerC0) / Ps_9 =
        K_h9 * (Real.log Ps_9 / Ps_9) + (-innerC0) / Ps_9 := by ring
    have h2 : (-innerC0) / Ps_9 ≤ 2 / Ps := by
      calc (-innerC0) / Ps_9 ≤ 2 / Ps_9 := div_le_div_of_nonneg_right (by linarith only [hc0.1]) hPs9_0.le
        _ ≤ 2 / Ps := div_le_div_of_nonneg_left (by norm_num) hPs0 hPs_le_Ps9
    have h3 : (Kh * Real.log Ps - innerC0) / Ps =
        K_h9 * (Real.log Ps / Ps) + (4 * Real.log Ps - innerC0) / Ps := by
      dsimp only [Kh]; ring
    have h4 : 2 / Ps ≤ (4 * Real.log Ps - innerC0) / Ps :=
      div_le_div_of_nonneg_right (by linarith only [hlogPs1, hc0.2]) hPs0.le
    have h5 : K_h9 * (Real.log Ps_9 / Ps_9) ≤ K_h9 * (Real.log Ps / Ps) :=
      mul_le_mul_of_nonneg_left hld (by linarith only [hKh9_100])
    linarith only [h1, h2, h3, h4, h5]
  have hPs_pow_le : Ps_9 ^ (-(A + 6 + 5)) ≤ Ps ^ (-H_in) := by
    have hPs1 : 1 ≤ Ps := by linarith only [hPs_ge_3]
    have hPs9_0 : 0 < Ps_9 := by linarith only [hPs9_100]
    have h1 : Ps_9 ^ (-(A + 6 + 5)) ≤ Ps ^ (-(A + 6 + 5)) := by
      rw [Real.rpow_neg hPs9_0.le, Real.rpow_neg hPs0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hPs0 _)
        (Real.rpow_le_rpow hPs0.le hPs_le_Ps9 (by linarith only [hA]))
    have h2 : Ps ^ (-(A + 6 + 5)) ≤ Ps ^ (-H_in) :=
      Real.rpow_le_rpow_of_exponent_le hPs1 (by dsimp only [H_in]; linarith)
    exact h1.trans h2
  have hxh_pos : 0 ≤ xof Ps innerC0 (Kh * Real.log Ps) := by
    have hlogPs0 : 0 ≤ Real.log Ps := Real.log_nonneg (by linarith only [hPs_ge_3])
    have hc0 := innerC0_bounds
    have hnum : 0 ≤ Kh * Real.log Ps - innerC0 := by
      have h1 : 1 ≤ Real.log Ps := by
        rw [Real.le_log_iff_exp_le hPs0]
        exact (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hPs_ge_3
      have : 104 ≤ Kh := by dsimp only [Kh]; linarith only [hKh9_100]
      nlinarith only [h1, this, hc0.2]
    unfold xof
    have : 0 ≤ (Kh * Real.log Ps - innerC0) / Ps := div_nonneg hnum hPs0.le
    linarith
  have hgS_tail : ∀ x ≥ xof Ps_w5 innerC0 (Kh * Real.log Ps_w5),
      ‖fS x‖ ≤ CH * a ^ DH * Ps_w5 ^ (-H_in) * (1 + x) ^ (1 / 2 : ℝ) := by
    rw [hPs_w5_canon]
    intro x hx
    have hx0 : 0 ≤ x := hxh_pos.trans hx
    have hx9 : x ≥ xof Ps_9 innerC0 (K_h9 * Real.log Ps_9) := hxh_mono.trans hx
    have huS_eq : uS = (c9 : ℂ) • (⟨(φS9' : H2 a).1, (Submodule.mem_prod.mp φS9'.2).1⟩ : ouDomain ha) :=
      Subtype.ext (congrArg (fun p : H2 a => p.1) (congrArg Subtype.val hphiS_eq_9))
    have hD_bd := (hS9_hot x hx9).2.2.1
    have hx_rpow : x * (1 + x) ^ (-(1 / 2 : ℝ)) ≤ (1 + x) ^ (1 / 2 : ℝ) := by
      have h1x : 0 < 1 + x := by linarith
      calc x * (1 + x) ^ (-(1 / 2 : ℝ))
          ≤ (1 + x) * (1 + x) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h1x.le _)
        _ = (1 + x) ^ (1 : ℝ) * (1 + x) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = (1 + x) ^ (1 + -(1 / 2 : ℝ)) := (Real.rpow_add h1x _ _).symm
        _ = (1 + x) ^ (1 / 2 : ℝ) := by norm_num
    dsimp only [fS]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0,
      huS_eq, ouRepD_smul_nonneg ha (c9 : ℂ) _ hx0, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc x * (|c9| * ‖ouRepD ha (φS9' : H2 a).1 x‖)
        ≤ x * (1 * (C_h9 * (a + 1) ^ 22 * Ps_9 ^ (-(A + 6 + 5)) * (1 + x) ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hc9_abs hD_bd (norm_nonneg _) zero_le_one) hx0
      _ = C_h9 * (a + 1) ^ 22 * Ps_9 ^ (-(A + 6 + 5)) * (x * (1 + x) ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ C_h9 * (2 ^ 22 * a ^ 22) * Ps ^ (-H_in) * (1 + x) ^ (1 / 2 : ℝ) := by
          have h1 : C_h9 * (a + 1) ^ 22 ≤ C_h9 * (2 ^ 22 * a ^ 22) :=
            mul_le_mul_of_nonneg_left (add_one_pow_le_two_pow_mul ha1 22) hCh9_0
          exact mul_le_mul (mul_le_mul h1 hPs_pow_le (Real.rpow_nonneg (by linarith only [hPs9_100]) _)
            (by positivity)) hx_rpow (by positivity) (by positivity)
      _ = CH * a ^ DH * Ps ^ (-H_in) * (1 + x) ^ (1 / 2 : ℝ) := by
          rw [ha22_eq]; dsimp only [CH]; ring
  have hgA_tail : ∀ x ≥ xof Ps_w5 innerC0 (Kh * Real.log Ps_w5),
      ‖fA x‖ ≤ CH * a ^ DH * Ps_w5 ^ (-H_in) * (1 + x) ^ (1 / 2 : ℝ) := by
    rw [hPs_w5_canon]
    intro x hx
    have hx0 : 0 ≤ x := hxh_pos.trans hx
    have hx9 : x ≥ xof Ps_9 innerC0 (K_h9 * Real.log Ps_9) := hxh_mono.trans hx
    have huA_eq : uA = ⟨(φA9' : H2 a).1, (Submodule.mem_prod.mp φA9'.2).1⟩ :=
      Subtype.ext (congrArg (fun p : H2 a => p.1) (congrArg Subtype.val hphiA_eq_9))
    have hD_bd := (hA9_hot x hx9).2.2.1
    have hx_rpow : x * (1 + x) ^ (-(1 / 2 : ℝ)) ≤ (1 + x) ^ (1 / 2 : ℝ) := by
      have h1x : 0 < 1 + x := by linarith
      calc x * (1 + x) ^ (-(1 / 2 : ℝ))
          ≤ (1 + x) * (1 + x) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h1x.le _)
        _ = (1 + x) ^ (1 : ℝ) * (1 + x) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = (1 + x) ^ (1 + -(1 / 2 : ℝ)) := (Real.rpow_add h1x _ _).symm
        _ = (1 + x) ^ (1 / 2 : ℝ) := by norm_num
    dsimp only [fA]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0, huA_eq]
    calc x * ‖ouRepD ha (φA9' : H2 a).1 x‖
        ≤ x * (C_h9 * (a + 1) ^ 22 * Ps_9 ^ (-(A + 6 + 5)) * (1 + x) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hD_bd hx0
      _ = C_h9 * (a + 1) ^ 22 * Ps_9 ^ (-(A + 6 + 5)) * (x * (1 + x) ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ C_h9 * (2 ^ 22 * a ^ 22) * Ps ^ (-H_in) * (1 + x) ^ (1 / 2 : ℝ) := by
          have h1 : C_h9 * (a + 1) ^ 22 ≤ C_h9 * (2 ^ 22 * a ^ 22) :=
            mul_le_mul_of_nonneg_left (add_one_pow_le_two_pow_mul ha1 22) hCh9_0
          exact mul_le_mul (mul_le_mul h1 hPs_pow_le (Real.rpow_nonneg (by linarith only [hPs9_100]) _)
            (by positivity)) hx_rpow (by positivity) (by positivity)
      _ = CH * a ^ DH * Ps ^ (-H_in) * (1 + x) ^ (1 / 2 : ℝ) := by
          rw [ha22_eq]; dsimp only [CH]; ring
  -- Align `Φ_w5 z = Canon.fuelRes ... z` and `Pr_w5.E = Pr.E` on `‖z‖ = ρ * a`
  have hT_eq : commonLin ha_w5 hν1 hν2.le Pr_w5.Vm = commonLin ha hν1 hν2.le Pr.Vm :=
    commonLin_eq_canon hν1 hν2.le ha hPE_w5 hPμ_w5 hPF_w5
  have hE_w5_eq : Pr_w5.E = Pr.E := hPE_w5.trans hc.1.symm
  have hVm_canon : Pr.Vm.f = fun x => mMu K ν a (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := funext fun x => by
    show Pr.μ - Pr.E x = _; rw [hc.1, hc.2.1]; rfl
  refine ⟨hPs0, hc, fun z hz => ?_⟩
  have hz_pos : 0 < ‖z‖ := by rw [hz]; positivity
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hz16 : -(a / 16) ≤ z.re := by
    have h1 := (abs_le.mp (Complex.abs_re_le_norm z)).1
    have h2 : ρ * a ≤ a / 32 := by nlinarith only [hρ1, ha]
    linarith only [h1, hz, h2, ha]
  have hzN : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) :=
    mem_nonEig_commonLin ha hν1 hν2.le Hc_fc Pr.Vm hVm_canon hz16 hz0
  have HΦ_canon : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm)
      (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ_w5 := by
    rwa [hT_eq] at HΦ_w5
  have hΦ_eq : Φ_w5 z = Canon.fuelRes K K' ν β hν1 hν2.le ha z :=
    fuelRes_eq_of_isResolventOn hν1 hν2.le ha HΦ_canon hzN hzN
  obtain ⟨hS1, hS2, hS3, hS4⟩ := hw5_use z hz fS (Canon.dilUS K K' ν β hν1 hν2.le ha)
    hfS_cont hgS_ae hgS_L2 hgS_L1 hgS_tail
  obtain ⟨hA1, hA2, hA3, hA4⟩ := hw5_use z hz fA (Canon.dilUA K K' ν β hν1 hν2.le ha)
    hfA_cont hgA_ae hgA_L2 hgA_L1 hgA_tail
  rw [hΦ_eq] at hS1 hS2 hS3 hS4 hA1 hA2 hA3 hA4
  rw [hPs_w5_canon] at hS2 hS4 hA2 hA4
  rw [hE_w5_eq] at hS3 hA3
  exact ⟨hzN, hS1, hS2, hS3, hS4, hA1, hA2, hA3, hA4⟩

end DriftSourceFuelCanon

/-! ### Section 3: Track R Item 11 — Strengthened Track S Theorems for Named Canonical Objects -/

section StrengthenedTrackS

/-- Extract a nonzero real eigenvector of `Canon.L` for a real eigenvalue `lam` from any nonzero
complex eigenvector `u₀`. -/
private lemma exists_real_eigen_of_complex {K K' : ℝ → ℝ → ℝ} {ν β lam : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha : 0 < Canon.a K K' ν β)
    {u₀ : (ouDomain ha).prod (ouDomain ha)}
    (hu₀_ne : (u₀ : H2 (Canon.a K K' ν β)) ≠ 0)
    (hu₀_eig : Canon.L K K' ν β hν1 hν2 ha u₀ = (lam : ℂ) • (u₀ : H2 (Canon.a K K' ν β))) :
    ∃ v : (ouDomain ha).prod (ouDomain ha),
      Canon.L K K' ν β hν1 hν2 ha v = (lam : ℂ) • (v : H2 (Canon.a K K' ν β)) ∧
      star (v : H2 (Canon.a K K' ν β)) = v ∧
      (v : H2 (Canon.a K K' ν β)) ≠ 0 := by
  let uStar : (ouDomain ha).prod (ouDomain ha) := starProdDom ha u₀
  have huStar_eig : Canon.L K K' ν β hν1 hν2 ha uStar =
      (lam : ℂ) • (uStar : H2 (Canon.a K K' ν β)) := by
    have hst := coupledOp_star ha hν1 hν2 (Canon.prof K K' ν β).Vm (Canon.prof K K' ν β).Bm
      ((Canon.prof K K' ν β).Cm (lt_of_lt_of_le (by norm_num) hν1))
      ((Canon.prof K K' ν β).Rm (lt_of_lt_of_le (by norm_num) hν1)) u₀
    change coupledOp ha hν1 hν2 _ _ _ _ uStar = _
    rw [hst]
    change star (Canon.L K K' ν β hν1 hν2 ha u₀) = _
    rw [hu₀_eig, Prod_Lp_star_smul, Complex.conj_ofReal]; rfl
  let v₁ : (ouDomain ha).prod (ouDomain ha) := u₀ + uStar
  let v₂ : (ouDomain ha).prod (ouDomain ha) := (-Complex.I) • (u₀ - uStar)
  have hv₁_eig : Canon.L K K' ν β hν1 hν2 ha v₁ = (lam : ℂ) • (v₁ : H2 (Canon.a K K' ν β)) := by
    show Canon.L K K' ν β hν1 hν2 ha (u₀ + uStar) = _
    rw [map_add, hu₀_eig, huStar_eig, ← smul_add]; rfl
  have hv₁_r : star (v₁ : H2 (Canon.a K K' ν β)) = v₁ := by
    show star ((u₀ : H2 (Canon.a K K' ν β)) + star (u₀ : H2 (Canon.a K K' ν β))) =
      (u₀ : H2 (Canon.a K K' ν β)) + star (u₀ : H2 (Canon.a K K' ν β))
    rw [Prod_Lp_star_add, star_star, add_comm]
  have hv₂_eig : Canon.L K K' ν β hν1 hν2 ha v₂ = (lam : ℂ) • (v₂ : H2 (Canon.a K K' ν β)) := by
    show Canon.L K K' ν β hν1 hν2 ha ((-Complex.I) • (u₀ - uStar)) = _
    rw [map_smul, map_sub, hu₀_eig, huStar_eig, ← smul_sub, smul_comm]; rfl
  have hv₂_r : star (v₂ : H2 (Canon.a K K' ν β)) = v₂ := by
    show star ((-Complex.I) • ((u₀ : H2 (Canon.a K K' ν β)) - star (u₀ : H2 (Canon.a K K' ν β)))) =
      (-Complex.I) • ((u₀ : H2 (Canon.a K K' ν β)) - star (u₀ : H2 (Canon.a K K' ν β)))
    rw [Prod_Lp_star_smul, map_neg, Complex.conj_I, neg_neg]
    have hsub : star ((u₀ : H2 (Canon.a K K' ν β)) - star (u₀ : H2 (Canon.a K K' ν β))) =
        -((u₀ : H2 (Canon.a K K' ν β)) - star (u₀ : H2 (Canon.a K K' ν β))) := by
      rw [sub_eq_add_neg, Prod_Lp_star_add, Prod_Lp_star_neg, star_star, neg_add, neg_neg, add_comm]
    rw [hsub, smul_neg, neg_smul]
  by_cases h1 : (v₁ : H2 (Canon.a K K' ν β)) ≠ 0
  · exact ⟨v₁, hv₁_eig, hv₁_r, h1⟩
  · push Not at h1
    refine ⟨v₂, hv₂_eig, hv₂_r, fun h2 => hu₀_ne ?_⟩
    have hsum : (2 : ℂ) • (u₀ : H2 (Canon.a K K' ν β)) =
        (v₁ : H2 (Canon.a K K' ν β)) + Complex.I • (v₂ : H2 (Canon.a K K' ν β)) := by
      show (2 : ℂ) • (u₀ : H2 (Canon.a K K' ν β)) =
        ((u₀ : H2 (Canon.a K K' ν β)) + star (u₀ : H2 (Canon.a K K' ν β))) +
          Complex.I • ((-Complex.I) • ((u₀ : H2 (Canon.a K K' ν β)) - star (u₀ : H2 (Canon.a K K' ν β))))
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, two_smul]
      abel
    rw [h1, h2, smul_zero, add_zero] at hsum
    exact (smul_eq_zero.mp hsum).resolve_left two_ne_zero

set_option maxHeartbeats 1600000 in
/-- **Track R Item 11a — Strengthened Theorem `fasttransferv4:theorem` (`paper.txt` lines
8694–8726)** for the named canonical objects `innerOmega1`, `Canon.prof`, `Canon.L`, `Canon.res`,
`Canon.Ps`, `Canon.lamF`, `Canon.rieszF`, `Canon.phiF`, including the explicit lower bound
`A₀ * a ^ 2 ≤ Canon.lamF K K' ν β`.

Existential binders: ONLY the real constants `ε_star, ρ, C, CN, C_poly, β₀` (plus the proofs
`hν1, hν2` and the maximizer/scalar witnesses inside standard existence predicates). -/
theorem fasttransferv4_theorem_family' {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν c_strip A₀ : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        0 < c_strip → c_strip ≤ 1 / 4 → 2 ≤ A₀ →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ ρ C CN C_poly β₀ : ℝ,
          0 < innerOmega1 ν ∧ 0 < ρ ∧ ρ < innerOmega1 ν / 4 ∧ 0 < C ∧ 0 < CN ∧ 0 < C_poly ∧
          (∀ Ω : ℂ, 0 ≤ Ω.re → (InnerCount.IsInnerEigenvalue ν⁻¹ Ω ↔ Ω = (innerOmega1 ν : ℂ))) ∧
          ∀ β ≥ β₀,
            0 < Canon.a K K' ν β ∧
            ∀ (ha : 0 < Canon.a K K' ν β),
              let a := Canon.a K K' ν β
              let Pr := Canon.prof K K' ν β
              let L := Canon.L K K' ν β hν1 hν2.le ha
              let R := Canon.res K K' ν β hν1 hν2.le ha
              let Ps := Canon.Ps K K' ν β
              let lam_f := Canon.lamF K K' ν β
              let Pf := Canon.rieszF K K' ν β hν1 hν2.le ha ρ
              let phi_f := Canon.phiF K K' ν β hν1 hν2.le ha
              IsCanonProf K K' ν β Pr ∧
              Pr.μ ∈ Icc (0 : ℝ) 1 ∧
              0 < Ps ∧
              (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
                  asmW K K' β ν (mZero K K' β ν) ξm) ∧
                Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
              -- (1) Unique real positive eigenvalue `λ_f` in `{Re z ≥ -c_strip a, |z| ≥ A₀ a²}`
              0 < lam_f ∧
              A₀ * a ^ 2 ≤ lam_f ∧
              |lam_f / Ps ^ 2 - innerOmega1 ν| ≤ CN * a ^ 44 / Ps ∧
              |lam_f / Ps ^ 2 - innerOmega1 ν| < ρ ∧
              (∀ z : ℂ, -(c_strip * a) ≤ z.re → A₀ * a ^ 2 ≤ ‖z‖ →
                (z ∉ nonEig L ↔ z = (lam_f : ℂ))) ∧
              -- (2) Algebraic simplicity with named `Pf = Canon.rieszF`, `phi_f = Canon.phiF`
              sphere (((Ps ^ 2 * innerOmega1 ν : ℝ) : ℂ)) (ρ * Ps ^ 2) ⊆ nonEig L ∧
              (∀ z ∈ sphere (((Ps ^ 2 * innerOmega1 ν : ℝ) : ℂ)) (ρ * Ps ^ 2), ‖R z‖ ≤ C / Ps ^ 2) ∧
              ‖Pf‖ ≤ C ∧
              Pf * Pf = Pf ∧
              Module.finrank ℂ (LinearMap.range (Pf : H2 a →ₗ[ℂ] H2 a)) = 1 ∧
              (phi_f : H2 a) ≠ 0 ∧
              star (phi_f : H2 a) = phi_f ∧
              hilbNormSq (phi_f : H2 a) = 1 ∧
              L phi_f = (lam_f : ℂ) • (phi_f : H2 a) ∧
              (∀ u : (ouDomain ha).prod (ouDomain ha),
                L u = (lam_f : ℂ) • (u : H2 a) → ∃ c : ℂ, u = c • phi_f) ∧
              (∀ w u : (ouDomain ha).prod (ouDomain ha),
                L u = (lam_f : ℂ) • (u : H2 a) →
                L w - (lam_f : ℂ) • (w : H2 a) = (u : H2 a) →
                L w = (lam_f : ℂ) • (w : H2 a)) ∧
              -- (3) Off-disc ordinary resolvent bounds
              (∀ z : ℂ, -(c_strip * a) ≤ z.re → A₀ * a ^ 2 ≤ ‖z‖ →
                ρ ≤ ‖z / ((Ps ^ 2 : ℝ) : ℂ) - (innerOmega1 ν : ℂ)‖ →
                z ∈ nonEig L ∧
                (Ps ^ 2 / a ^ 12 ≤ ‖z‖ → ‖R z‖ ≤ C * a ^ 24 / Ps ^ 2) ∧
                (SpecChain.C_ext * Ps ^ 2 ≤ ‖z‖ → ‖R z‖ ≤ C / ‖z‖) ∧
                (‖z‖ ≤ Ps ^ 2 / a ^ 12 →
                  ‖R z‖ ≤ C_poly / ‖z‖ + C_poly * Real.sqrt a * (1 + a ^ 2 / ‖z‖) ^ 2 *
                    ‖z‖ ^ (-(3 / 4 : ℝ)) ∧
                  ‖R z‖ ≤ 2 * C_poly * (a + 1) ^ 3)) := by
  obtain ⟨ε_star, hε_star, hfast_all⟩ := SpecChain.fasttransferv4_theorem_family hF
  refine ⟨ε_star, hε_star, fun {ν c_strip A₀} hL1 hL2 hcs0 hcs hA₀ => ?_⟩
  obtain ⟨hν1, hν2, Ω₁, ρ, C, CN, C_poly, β_f, hΩ₁, hρ, hρ_lt, hC, hCN, hCpoly, huniq_Ω, hfast⟩ :=
    hfast_all hL1 hL2 hcs0 hcs hA₀
  obtain ⟨_, _, _, _, _, _, _, β_f2, _, _, _, _, _, _, _, hfast2⟩ :=
    hfast_all hL1 hL2 hcs0 hcs (le_refl (2 : ℝ))
  have hΩ₁_eq : innerOmega1 ν = Ω₁ := innerOmega1_eq hΩ₁ huniq_Ω
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨KN, _, hsc⟩ := family_scale_data hF 2 (by norm_num)
  obtain ⟨_, _, β_d, hdat⟩ := hsc KN le_rfl
  let L_thr : ℝ := max 10 (72 * A₀ / Ω₁ + 1)
  refine ⟨hν1, hν2, ρ, C, CN, C_poly, max (max β_f β_f2) (max β_d (Real.exp L_thr)),
    by rwa [hΩ₁_eq], hρ, by rwa [hΩ₁_eq], hC, hCN, hCpoly,
    by simpa only [hΩ₁_eq] using huniq_Ω, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβf, hβf2⟩, ⟨hβd, hβe⟩⟩ := hβ
  obtain ⟨ha_f, Pr_f, R_f, Ps_f, lam_f, hPs_f0, hPE_f, hPμ_f, hPμ_f_Icc, hPF_f, HR_f,
      ⟨ξm_f, hξm_f0, hξm_f_max, hPs_f_eq⟩,
      hlam_f_pos, hlam_f_asy, hlam_f_lt, hspec_iff, hsp_nonEig, hsp_bd,
      hPf_norm, hPf_idem, hPf_rank, ⟨u₀, hu₀_ne, hu₀_eig, hu₀_1d, hu₀_noJ⟩, hoff⟩ := hfast β hβf
  obtain ⟨ha_f2, Pr_f2, _, _, lam_f2, _, hPE_f2, hPμ_f2, _, hPF_f2, _, _,
      _, _, _, hspec_iff2, _, _, _, _, _, _, _⟩ := hfast2 β hβf2
  obtain ⟨ξm_d, hξm_d0, hξm_d_max, -, -, _, _, hβP_d, _, _, ha3_d, -, -, -, -, -, -⟩ :=
    hdat β hβd ν hνI
  refine ⟨ha_f, fun ha => ?_⟩
  set a := Canon.a K K' ν β
  set Pr := Canon.prof K K' ν β
  set L := Canon.L K K' ν β hν1 hν2.le ha
  set R := Canon.res K K' ν β hν1 hν2.le ha
  set Ps := Canon.Ps K K' ν β
  have hc : IsCanonProf K K' ν β Pr := isCanonProf_of_exists hPE_f hPμ_f hPF_f
  have hPμ_Icc : Pr.μ ∈ Icc (0 : ℝ) 1 := by
    rw [hc.2.1]; change mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∈ Icc 0 1
    rwa [← hPμ_f]
  have hPs_eq : Ps_f = Ps := by rw [hPs_f_eq]; exact (Ps_eq_of_maximizer hξm_f0 hξm_f_max).symm
  have hPs_d_eq : asmP K K' β ν (mZero K K' β ν) ξm_d = Ps :=
    (Ps_eq_of_maximizer hξm_d0 hξm_d_max).symm
  rw [hPs_d_eq] at hβP_d ha3_d
  have hPs0 : 0 < Ps := by rwa [← hPs_eq]
  -- (1) Explicit lower bound `A₀ * a ^ 2 ≤ lam_f` (and hence `2 * a ^ 2 ≤ lam_f`)
  have hA0_le_lamf : A₀ * a ^ 2 ≤ lam_f := by
    have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
    have hL_ge : L_thr ≤ Real.log Ps :=
      ((Real.le_log_iff_exp_le hβ0).mpr hβe).trans (Real.log_le_log hβ0 hβP_d)
    set L_s := Real.log Ps
    have hLs10 : 10 ≤ L_s := le_trans (le_max_left _ _) hL_ge
    have hLs_A0 : 72 * A₀ / Ω₁ ≤ L_s := by
      have := le_trans (le_max_right _ _) hL_ge; linarith
    have hPs_ge1 : 1 ≤ Ps := by
      have := Real.add_one_le_exp L_s; rw [Real.exp_log hPs0] at this; linarith
    have hPs_sq : Ps ≤ Ps ^ 2 := by nlinarith only [hPs_ge1]
    have hL3 : L_s ^ 3 / 6 ≤ Ps := by
      have h3 := Real.pow_div_factorial_le_exp L_s (by linarith) 3
      norm_num [Nat.factorial] at h3
      rwa [Real.exp_log hPs0] at h3
    have ha2 : a ^ 2 ≤ 9 * L_s ^ 2 := by
      calc a ^ 2 ≤ (3 * L_s) ^ 2 := pow_le_pow_left₀ ha.le ha3_d 2
        _ = 9 * L_s ^ 2 := by ring
    have hA0_Ps : A₀ * a ^ 2 ≤ (3 / 4) * Ω₁ * Ps ^ 2 := by
      have h1 : 72 * A₀ ≤ Ω₁ * L_s := by rw [div_le_iff₀ hΩ₁] at hLs_A0; linarith only [hLs_A0]
      have h2 : A₀ * (9 * L_s ^ 2) ≤ (3 / 4) * Ω₁ * (L_s ^ 3 / 6) := by
        have hm := mul_le_mul_of_nonneg_right h1 (sq_nonneg L_s)
        linarith [show (3 / 4) * Ω₁ * (L_s ^ 3 / 6) = (1 / 8) * (Ω₁ * L_s * L_s ^ 2) by ring,
          show A₀ * (9 * L_s ^ 2) = (1 / 8) * (72 * A₀ * L_s ^ 2) by ring]
      have h3 : A₀ * a ^ 2 ≤ A₀ * (9 * L_s ^ 2) :=
        mul_le_mul_of_nonneg_left ha2 (by linarith only [hA₀])
      have h4 : (3 / 4) * Ω₁ * (L_s ^ 3 / 6) ≤ (3 / 4) * Ω₁ * Ps ^ 2 :=
        mul_le_mul_of_nonneg_left (hL3.trans hPs_sq) (by positivity)
      exact (h3.trans h2).trans h4
    have hlam_lo : (3 / 4) * Ω₁ * Ps ^ 2 ≤ lam_f := by
      have h1 := (abs_lt.mp hlam_f_lt).1
      rw [hPs_eq] at h1
      have h2 : (3 / 4) * Ω₁ ≤ lam_f / Ps ^ 2 := by linarith only [h1, hρ_lt]
      rwa [le_div_iff₀ (sq_pos_of_pos hPs0)] at h2
    exact hA0_Ps.trans hlam_lo
  -- (2) Align operators, resolvents, `lam_f = Canon.lamF`, `Pf = Canon.rieszF`, `phi_f = Canon.phiF`
  have hLf_eq : coupledLin ha_f hν1 hν2.le Pr_f.Vm Pr_f.Bm (Pr_f.Cm hν0) (Pr_f.Rm hν0) = L :=
    coupledLin_eq_canonL hν1 hν2.le ha hPE_f hPμ_f hPF_f
  have hLf2_eq : coupledLin ha_f2 hν1 hν2.le Pr_f2.Vm Pr_f2.Bm (Pr_f2.Cm hν0) (Pr_f2.Rm hν0) = L :=
    coupledLin_eq_canonL hν1 hν2.le ha hPE_f2 hPμ_f2 hPF_f2
  rw [hLf_eq] at HR_f hspec_iff hsp_nonEig hu₀_eig hu₀_1d hu₀_noJ hoff
  rw [hLf2_eq] at hspec_iff2
  have hspec_iff' : ∀ z : ℂ, -(c_strip * a) ≤ z.re → A₀ * a ^ 2 ≤ ‖z‖ →
      (z ∉ nonEig L ↔ z = (lam_f : ℂ)) := hspec_iff
  have hspec_iff2' : ∀ z : ℂ, -(c_strip * a) ≤ z.re → 2 * a ^ 2 ≤ ‖z‖ →
      (z ∉ nonEig L ↔ z = (lam_f2 : ℂ)) := hspec_iff2
  have hoff' : ∀ z : ℂ, -(c_strip * a) ≤ z.re → A₀ * a ^ 2 ≤ ‖z‖ →
      ρ ≤ ‖z / ((Ps_f ^ 2 : ℝ) : ℂ) - (Ω₁ : ℂ)‖ →
      z ∈ nonEig L ∧
      (Ps_f ^ 2 / a ^ 12 ≤ ‖z‖ → ‖R_f z‖ ≤ C * a ^ 24 / Ps_f ^ 2) ∧
      (SpecChain.C_ext * Ps_f ^ 2 ≤ ‖z‖ → ‖R_f z‖ ≤ C / ‖z‖) ∧
      (‖z‖ ≤ Ps_f ^ 2 / a ^ 12 →
        ‖R_f z‖ ≤ C_poly / ‖z‖ + C_poly * Real.sqrt a * (1 + a ^ 2 / ‖z‖) ^ 2 *
          ‖z‖ ^ (-(3 / 4 : ℝ)) ∧
        ‖R_f z‖ ≤ 2 * C_poly * (a + 1) ^ 3) := hoff
  let u₀' : (ouDomain ha).prod (ouDomain ha) := u₀
  have hu₀'_ne : (u₀' : H2 a) ≠ 0 := hu₀_ne
  have hu₀'_eig : L u₀' = (lam_f : ℂ) • (u₀' : H2 a) := hu₀_eig
  have hu₀'_1d : ∀ u : (ouDomain ha).prod (ouDomain ha),
      L u = (lam_f : ℂ) • (u : H2 a) → ∃ c : ℂ, u = c • u₀' := hu₀_1d
  have hu₀'_noJ : ∀ w u : (ouDomain ha).prod (ouDomain ha),
      L u = (lam_f : ℂ) • (u : H2 a) → L w - (lam_f : ℂ) • (w : H2 a) = (u : H2 a) →
        L w = (lam_f : ℂ) • (w : H2 a) := hu₀_noJ
  have hlamf_eq_f2 : lam_f = lam_f2 := by
    have hnot : (lam_f : ℂ) ∉ nonEig L :=
      (hspec_iff' (lam_f : ℂ) (by simp only [Complex.ofReal_re]; nlinarith only [hcs0, ha, hlam_f_pos])
        (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_f_pos]; exact hA0_le_lamf)).mpr rfl
    have heq := (hspec_iff2' (lam_f : ℂ)
      (by simp only [Complex.ofReal_re]; nlinarith only [hcs0, ha, hlam_f_pos])
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_f_pos]; nlinarith only [hA₀, hA0_le_lamf, sq_nonneg a])).mp hnot
    exact Complex.ofReal_injective heq
  have hlamF_eq : Canon.lamF K K' ν β = lam_f := by
    refine lamF_eq hν1 hν2.le ⟨u₀', hu₀'_ne, hu₀'_eig⟩ hlam_f_pos (by nlinarith only [hA₀, hA0_le_lamf, sq_nonneg a]) ?_
    intro w μ hw_ne hw_eig hre hnorm
    have hnot : μ ∉ nonEig L := fun hmem => hw_ne (hmem w hw_eig)
    have hre' : -(c_strip * a) ≤ μ.re := by nlinarith only [hcs0, ha, hre]
    rw [hlamf_eq_f2]
    exact (hspec_iff2' μ hre' hnorm).mp hnot
  have hRf_eq : ∀ z ∈ nonEig L, R_f z = R z := fun z hz =>
    res_eq_of_isResolventOn hν1 hν2.le ha HR_f hz hz
  have hsp_nonEig' : sphere (((Ps ^ 2 * innerOmega1 ν : ℝ) : ℂ)) (ρ * Ps ^ 2) ⊆ nonEig L := by
    rwa [hΩ₁_eq, ← hPs_eq]
  have hPf_eq : rieszP R_f (((Ps_f ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ * Ps_f ^ 2) =
      Canon.rieszF K K' ν β hν1 hν2.le ha ρ := by
    change rieszP R_f (((Ps_f ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ * Ps_f ^ 2) =
      rieszP R (((Ps ^ 2 * innerOmega1 ν : ℝ) : ℂ)) (ρ * Ps ^ 2)
    rw [hΩ₁_eq, ← hPs_eq]
    exact rieszP_res_eq hν1 hν2.le ha HR_f (by positivity) hsp_nonEig
  -- Construct real Hilbert-unit eigenvector `Canon.phiF` and verify 1D eigenspace
  obtain ⟨v_r, hv_r_eig, hv_r_star, hv_r_ne⟩ := exists_real_eigen_of_complex hν1 hν2.le ha hu₀'_ne hu₀'_eig
  obtain ⟨hphiF_eig, hphiF_star, hphiF_hilb, _⟩ :=
    canonUnitEigen_spec (lam := Canon.lamF K K' ν β) hν1 hν2.le ha
      ⟨v_r, by rw [hlamF_eq]; exact hv_r_eig, hv_r_star, hv_r_ne⟩
  have hphiF_eig' : L (Canon.phiF K K' ν β hν1 hν2.le ha) =
      (Canon.lamF K K' ν β : ℂ) • (Canon.phiF K K' ν β hν1 hν2.le ha : H2 a) := hphiF_eig
  have hphiF_star' : star (Canon.phiF K K' ν β hν1 hν2.le ha : H2 a) =
      Canon.phiF K K' ν β hν1 hν2.le ha := hphiF_star
  have hphiF_hilb' : hilbNormSq (Canon.phiF K K' ν β hν1 hν2.le ha : H2 a) = 1 := hphiF_hilb
  have hphiF_ne : (Canon.phiF K K' ν β hν1 hν2.le ha : H2 a) ≠ 0 := by
    intro h0; have := hphiF_hilb'
    rw [h0, (hilbNormSq_eq_zero_iff 0).mpr rfl] at this; norm_num at this
  obtain ⟨c_f, hc_f⟩ := hu₀'_1d (Canon.phiF K K' ν β hν1 hν2.le ha) (by rw [← hlamF_eq]; exact hphiF_eig')
  have hc_f_ne : c_f ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hc_f
    exact hphiF_ne (congrArg Subtype.val hc_f)
  refine ⟨hc, hPμ_Icc, hPs0, ⟨ξm_f, hξm_f0, hξm_f_max, by rw [← hPs_f_eq, hPs_eq]⟩,
    by rwa [hlamF_eq], by rwa [hlamF_eq],
    by rwa [hlamF_eq, hΩ₁_eq, ← hPs_eq], by rwa [hlamF_eq, hΩ₁_eq, ← hPs_eq],
    by simpa only [hlamF_eq] using hspec_iff',
    hsp_nonEig', fun z hz => by
      have hz' : z ∈ sphere (((Ps_f ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ * Ps_f ^ 2) := by
        rwa [hΩ₁_eq, ← hPs_eq] at hz
      rw [← hRf_eq z (hsp_nonEig hz'), ← hPs_eq]; exact hsp_bd z hz',
    by rwa [← hPf_eq], by rwa [← hPf_eq], by rwa [← hPf_eq],
    hphiF_ne, hphiF_star', hphiF_hilb', hphiF_eig',
    fun u hu => by
      obtain ⟨c, hc_u⟩ := hu₀'_1d u (by rwa [← hlamF_eq])
      refine ⟨c * c_f⁻¹, ?_⟩
      rw [hc_u, hc_f, smul_smul, mul_assoc, inv_mul_cancel₀ hc_f_ne, mul_one],
    fun w u hu hwu => by
      rw [hlamF_eq] at hu hwu ⊢; exact hu₀'_noJ w u hu hwu,
    fun z hzre hzlo hfar => ?_⟩
  have hfar' : ρ ≤ ‖z / ((Ps_f ^ 2 : ℝ) : ℂ) - (Ω₁ : ℂ)‖ := by rwa [hPs_eq, ← hΩ₁_eq]
  obtain ⟨hzL, hmid, hext, hlow⟩ := hoff' z hzre hzlo hfar'
  rw [hRf_eq z hzL, hPs_eq] at hmid hext hlow
  exact ⟨hzL, hmid, hext, hlow⟩

set_option maxHeartbeats 1600000 in
/-- **Track R Item 11b — Strengthened Theorem `frozenallv4:five` (`paper.txt` lines 8927–8947)**
for the named canonical objects `innerOmega1`, `Canon.prof`, `Canon.L`, `Canon.res`, `Canon.Ps`,
`Canon.lamS`, `Canon.lamA`, `Canon.lam1`, `Canon.lam2`, `Canon.lamF`, and their five Riesz
projections `Canon.rieszS/A/1/2/F`, including the explicit lower bound
`-(a / 32) ≤ Canon.lamS K K' ν β`.

Existential binders: ONLY the real/natural constants `ε_star, ρ_f, C_f, CN_f, KN, DN, β₀`
(plus the proofs `hν1, hν2` and the maximizer witness `ξm` inside the `Ps` characterization). -/
theorem frozenallv4_five_family' {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ ρ_f C_f CN_f KN : ℝ, ∃ DN : ℕ, ∃ β₀ : ℝ,
          0 < innerOmega1 ν ∧ 0 < ρ_f ∧ ρ_f < innerOmega1 ν / 4 ∧
          0 < C_f ∧ 0 < CN_f ∧ 1 ≤ KN ∧
          (∀ Ω : ℂ, 0 ≤ Ω.re → (InnerCount.IsInnerEigenvalue ν⁻¹ Ω ↔ Ω = (innerOmega1 ν : ℂ))) ∧
          Tendsto (fun β => Canon.lamS K K' ν β * ((1 - ν) * Canon.Ps K K' ν β / Canon.a K K' ν β ^ 4))
            atTop (𝓝 (-1)) ∧
          Tendsto (fun β => Canon.lamA K K' ν β / Canon.mu K K' ν β) atTop (𝓝 ν⁻¹) ∧
          Tendsto (fun β => Canon.lam1 K K' ν β / Canon.a K K' ν β) atTop (𝓝 1) ∧
          Tendsto (fun β => Canon.lam2 K K' ν β / Canon.a K K' ν β) atTop (𝓝 2) ∧
          ∀ β ≥ β₀,
            0 < Canon.a K K' ν β ∧
            ∀ (ha : 0 < Canon.a K K' ν β),
              let a := Canon.a K K' ν β
              let Pr := Canon.prof K K' ν β
              let L := Canon.L K K' ν β hν1 hν2.le ha
              let Ps := Canon.Ps K K' ν β
              let lamS := Canon.lamS K K' ν β
              let lamA := Canon.lamA K K' ν β
              let lam1 := Canon.lam1 K K' ν β
              let lam2 := Canon.lam2 K K' ν β
              let lamF := Canon.lamF K K' ν β
              let Ps_p := Canon.rieszS K K' ν β hν1 hν2.le ha
              let Pa_p := Canon.rieszA K K' ν β hν1 hν2.le ha
              let P1_p := Canon.riesz1 K K' ν β hν1 hν2.le ha
              let P2_p := Canon.riesz2 K K' ν β hν1 hν2.le ha
              let Pf_p := Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f
              IsCanonProf K K' ν β Pr ∧
              0 < Ps ∧
              (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
                  asmW K K' β ν (mZero K K' β ν) ξm) ∧
                Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
              -(a / 32) ≤ lamS ∧
              lamS < 0 ∧ 0 < lamA ∧ lamA < lam1 ∧ lam1 < lam2 ∧ lam2 < lamF ∧
              (∀ z : ℂ, -(a / 32) ≤ z.re →
                (z ∉ nonEig L ↔ z = (lamS : ℂ) ∨ z = (lamA : ℂ) ∨ z = (lam1 : ℂ) ∨
                  z = (lam2 : ℂ) ∨ z = (lamF : ℂ))) ∧
              sphere (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) ⊆ nonEig L ∧
              dist (lamS : ℂ) (pocketZ0 a ν) < 1 / 4 * ‖pocketZ0 a ν‖ ∧
              Ps_p * Ps_p = Ps_p ∧
              Module.finrank ℂ (LinearMap.range (Ps_p : H2 a →ₗ[ℂ] H2 a)) = 1 ∧
              sphere (0 : ℂ) (2 * a * pocketN0 / kumG (a / 2)) ⊆ nonEig L ∧
              |lamA| < 2 * a * pocketN0 / kumG (a / 2) ∧
              Pa_p * Pa_p = Pa_p ∧
              Module.finrank ℂ (LinearMap.range (Pa_p : H2 a →ₗ[ℂ] H2 a)) = 1 ∧
              sphere (a : ℂ) (a / 8) ⊆ nonEig L ∧
              dist (lam1 : ℂ) (a : ℂ) < a / 8 ∧
              P1_p * P1_p = P1_p ∧
              Module.finrank ℂ (LinearMap.range (P1_p : H2 a →ₗ[ℂ] H2 a)) = 1 ∧
              sphere (2 * (a : ℂ)) (a / 8) ⊆ nonEig L ∧
              dist (lam2 : ℂ) (2 * (a : ℂ)) < a / 8 ∧
              P2_p * P2_p = P2_p ∧
              Module.finrank ℂ (LinearMap.range (P2_p : H2 a →ₗ[ℂ] H2 a)) = 1 ∧
              sphere (((Ps ^ 2 * innerOmega1 ν : ℝ) : ℂ)) (ρ_f * Ps ^ 2) ⊆ nonEig L ∧
              |lamF / Ps ^ 2 - innerOmega1 ν| ≤ CN_f * a ^ 44 / Ps ∧
              Pf_p * Pf_p = Pf_p ∧
              Module.finrank ℂ (LinearMap.range (Pf_p : H2 a →ₗ[ℂ] H2 a)) = 1 ∧
              ‖Ps_p‖ + ‖Pa_p‖ + ‖P1_p‖ + ‖P2_p‖ ≤ KN * (a + 1) ^ DN ∧
              ‖Pf_p‖ ≤ C_f := by
  obtain ⟨ε₁, hε₁, hfive⟩ := SpecChain.frozenallv4_five_family hF
  obtain ⟨ε₂, hε₂, hfast'⟩ := fasttransferv4_theorem_family' hF
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, Ω₁, ρ_f, C_f, CN_f, KN, DN, β_5,
      hΩ₁, hρ_f, hρ_f_lt, hCf, hCNf, hKN, huniq_Ω,
      Ps_fn, lamS_fn, lamA_fn, lam1_fn, lam2_fn, lamF_fn,
      htend_S, htend_A, htend_1, htend_2, hfive_at⟩ :=
    hfive hL1 (by linarith only [hL2, min_le_left ε₁ ε₂])
  obtain ⟨_, _, _, _, _, _, β_f', _, _, _, _, _, _, _, hfast'_at⟩ :=
    hfast' hL1 (by linarith only [hL2, min_le_right ε₁ ε₂]) (c_strip := 1 / 32) (by norm_num) (by norm_num)
      (A₀ := 2) le_rfl
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := canon_central_static_family hF hν1 hν2
  have hΩ₁_eq : innerOmega1 ν = Ω₁ := innerOmega1_eq hΩ₁ huniq_Ω
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  let β_min : ℝ := max (max β_5 β_f') β_st
  -- Pointwise identification on `β ≥ β_min` of all 6 functions (`Ps, lamS, lamA, lam1, lam2, lamF`)
  have hident : ∀ β ≥ β_min,
      Ps_fn β = Canon.Ps K K' ν β ∧
      lamS_fn β = Canon.lamS K K' ν β ∧
      lamA_fn β = Canon.lamA K K' ν β ∧
      lam1_fn β = Canon.lam1 K K' ν β ∧
      lam2_fn β = Canon.lam2 K K' ν β ∧
      lamF_fn β = Canon.lamF K K' ν β := by
    intro β hβ
    simp only [β_min, ge_iff_le, max_le_iff] at hβ
    obtain ⟨⟨hβ5, hβf'⟩, hβst⟩ := hβ
    obtain ⟨ha_5, P_5, R_5, hPE_5, hPμ_5, hPF_5, HR_5, _,
        ⟨ξm_5, hξm_50, hξm_5_max, hPs_5_eq⟩,
        hS_neg, hA_pos, _, _, h2F, hexh,
        _, _, _, _, _, _, _, _,
        _, hd1, _, _, _, hd2, _, _, _, _, _, _, _, _⟩ := hfive_at β hβ5
    obtain ⟨ha0, hst_at⟩ := hst β hβst
    obtain ⟨_, hfast_at⟩ := hfast'_at β hβf'
    let a := Canon.a K K' ν β
    let L := Canon.L K K' ν β hν1 hν2.le ha0
    have hL5_eq : coupledLin ha_5 hν1 hν2.le P_5.Vm P_5.Bm (P_5.Cm hν0) (P_5.Rm hν0) = L :=
      coupledLin_eq_canonL hν1 hν2.le ha0 hPE_5 hPμ_5 hPF_5
    rw [hL5_eq] at hexh
    have hexh' : ∀ z : ℂ, -(a / 32) ≤ z.re →
        (z ∉ nonEig L ↔ z = (lamS_fn β : ℂ) ∨ z = (lamA_fn β : ℂ) ∨ z = (lam1_fn β : ℂ) ∨
          z = (lam2_fn β : ℂ) ∨ z = (lamF_fn β : ℂ)) := hexh
    have hd1' : dist (lam1_fn β : ℂ) (a : ℂ) < a / 8 := hd1
    have hd2' : dist (lam2_fn β : ℂ) (2 * (a : ℂ)) < a / 8 := hd2
    obtain ⟨ha800, _, _, _, _, _, _, _, _, _,
        hcS_neg, hcS_le1, hcA_pos, hcA_le1, _,
        _, _, _, _, _, _, _, _, _, _,
        hφS_eig, hφS_hilb, _, _, _, _,
        hφA_eig, hφA_0, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hst_at ha0
    obtain ⟨_, _, _, _, hcF_pos, hcF_2a2, _, _, _, _, _, _, _, _, hφF_ne, _, _, hφF_eig, _, _, _⟩ :=
      hfast_at ha0
    have hPs_eq : Ps_fn β = Canon.Ps K K' ν β := by
      rw [hPs_5_eq]; exact (Ps_eq_of_maximizer hξm_50 hξm_5_max).symm
    have hφS_ne : (Canon.phiS K K' ν β hν1 hν2.le ha0 : H2 a) ≠ 0 := by
      intro h0; rw [h0, (hilbNormSq_eq_zero_iff 0).mpr rfl] at hφS_hilb; norm_num at hφS_hilb
    have hφA_ne : (Canon.phiA K K' ν β hν1 hν2.le ha0 : H2 a) ≠ 0 := by
      intro h0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha0 le_rfl] at hφA_0; exact zero_ne_one hφA_0
    have hnot_cS : (Canon.lamS K K' ν β : ℂ) ∉ nonEig L := fun hm => hφS_ne (hm _ hφS_eig)
    have hnot_cA : (Canon.lamA K K' ν β : ℂ) ∉ nonEig L := fun hm => hφA_ne (hm _ hφA_eig)
    have hnot_cF : (Canon.lamF K K' ν β : ℂ) ∉ nonEig L := fun hm => hφF_ne (hm _ hφF_eig)
    have h1_bounds : 7 * a / 8 < lam1_fn β ∧ lam1_fn β < 9 * a / 8 := by
      have h1 := hd1'
      rw [dist_eq_norm, show (lam1_fn β : ℂ) - (a : ℂ) = ((lam1_fn β - a : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs] at h1
      exact ⟨by linarith only [(abs_lt.mp h1).1], by linarith only [(abs_lt.mp h1).2]⟩
    have h2_bounds : 15 * a / 8 < lam2_fn β ∧ lam2_fn β < 17 * a / 8 := by
      have h2 := hd2'
      rw [dist_eq_norm, show (lam2_fn β : ℂ) - 2 * (a : ℂ) = ((lam2_fn β - 2 * a : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs] at h2
      exact ⟨by linarith only [(abs_lt.mp h2).1], by linarith only [(abs_lt.mp h2).2]⟩
    -- `lamS_fn β = Canon.lamS`: unique negative eigenvalue in `Re ≥ -a / 32`
    have hlamS_eq : lamS_fn β = Canon.lamS K K' ν β := by
      have hcS_ge : -(a / 32) ≤ ((Canon.lamS K K' ν β : ℂ)).re := by
        simp only [Complex.ofReal_re]; linarith only [(abs_le.mp hcS_le1).1, ha800]
      rcases (hexh' _ hcS_ge).mp hnot_cS with h | h | h | h | h
      · exact (Complex.ofReal_injective h).symm
      · exfalso; have := Complex.ofReal_injective h; linarith only [this, hcS_neg, hA_pos]
      · exfalso; have := Complex.ofReal_injective h; linarith only [this, hcS_neg, h1_bounds.1, ha800]
      · exfalso; have := Complex.ofReal_injective h; linarith only [this, hcS_neg, h2_bounds.1, ha800]
      · exfalso; have := Complex.ofReal_injective h; linarith only [this, hcS_neg, h2_bounds.1, h2F, ha800]
    -- `lamA_fn β = Canon.lamA`: `Canon.lamA ∈ (0, 1]`, while `lamS < 0` and `lam1, lam2, lamF > 7a/8 > 1`
    have hlamA_eq : lamA_fn β = Canon.lamA K K' ν β := by
      have hcA_ge : -(a / 32) ≤ ((Canon.lamA K K' ν β : ℂ)).re := by
        simp only [Complex.ofReal_re]; linarith only [hcA_pos, ha800]
      rcases (hexh' _ hcA_ge).mp hnot_cA with h | h | h | h | h
      · exfalso; have := Complex.ofReal_injective h; linarith only [this, hcA_pos, hS_neg]
      · exact (Complex.ofReal_injective h).symm
      · exfalso; have := Complex.ofReal_injective h; linarith only [this, (abs_le.mp hcA_le1).2, h1_bounds.1, ha800]
      · exfalso; have := Complex.ofReal_injective h; linarith only [this, (abs_le.mp hcA_le1).2, h2_bounds.1, ha800]
      · exfalso; have := Complex.ofReal_injective h
        linarith only [this, (abs_le.mp hcA_le1).2, h2_bounds.1, h2F, ha800]
    -- `lamF_fn β = Canon.lamF`: `Canon.lamF ≥ 2a² > 17a/8`
    have hlamF_eq : lamF_fn β = Canon.lamF K K' ν β := by
      have hcF_ge : -(a / 32) ≤ ((Canon.lamF K K' ν β : ℂ)).re := by
        simp only [Complex.ofReal_re]; linarith only [hcF_pos, ha800]
      rcases (hexh' _ hcF_ge).mp hnot_cF with h | h | h | h | h
      · exfalso; have := Complex.ofReal_injective h; linarith only [this, hcF_pos, hS_neg]
      · exfalso; have := Complex.ofReal_injective h
        rw [hlamA_eq] at this; nlinarith only [this, (abs_le.mp hcA_le1).2, hcF_2a2, ha800]
      · exfalso; have := Complex.ofReal_injective h; nlinarith only [this, h1_bounds.2, hcF_2a2, ha800]
      · exfalso; have := Complex.ofReal_injective h; nlinarith only [this, h2_bounds.2, hcF_2a2, ha800]
      · exact (Complex.ofReal_injective h).symm
    -- Helper: any `z ∉ nonEig L` gives a nonzero eigenvector
    have hnonEig_eig : ∀ z : ℂ, z ∉ nonEig L →
        ∃ w : (ouDomain ha0).prod (ouDomain ha0), (w : H2 a) ≠ 0 ∧ L w = z • (w : H2 a) := by
      intro z hnot
      by_contra hno; push Not at hno
      exact hnot fun w hw => by by_contra hw0; exact hno w hw0 hw
    -- `lam1_fn β = Canon.lam1` via `Canon1.lam1_eq`
    have hlam1_eq : lam1_fn β = Canon.lam1 K K' ν β := by
      have hnot1 : (lam1_fn β : ℂ) ∉ nonEig L :=
        (hexh' _ (by simp only [Complex.ofReal_re]; linarith only [h1_bounds.1, ha800])).mpr
          (Or.inr (Or.inr (Or.inl rfl)))
      refine (lam1_eq hν1 hν2.le (hnonEig_eig _ hnot1) hd1' ?_).symm
      intro w μ hw_ne hw_eig hμd
      have hμ_re : 7 * a / 8 < μ.re ∧ μ.re < 9 * a / 8 := by
        have h1 := Complex.abs_re_le_norm (μ - (a : ℂ))
        rw [Complex.sub_re, Complex.ofReal_re] at h1
        rw [dist_eq_norm] at hμd
        have h2 := abs_lt.mp (lt_of_le_of_lt h1 hμd)
        exact ⟨by linarith only [h2.1], by linarith only [h2.2]⟩
      have hnotμ : μ ∉ nonEig L := fun hm => hw_ne (hm w hw_eig)
      rcases (hexh' μ (by linarith only [hμ_re.1, ha800])).mp hnotμ with h | h | h | h | h
      · exfalso; rw [h, Complex.ofReal_re] at hμ_re; linarith only [hμ_re.1, hS_neg, ha800]
      · exfalso; rw [h, Complex.ofReal_re, hlamA_eq] at hμ_re
        linarith only [hμ_re.1, (abs_le.mp hcA_le1).2, ha800]
      · exact h
      · exfalso; rw [h, Complex.ofReal_re] at hμ_re; linarith only [hμ_re.2, h2_bounds.1, ha800]
      · exfalso; rw [h, Complex.ofReal_re, hlamF_eq] at hμ_re; nlinarith only [hμ_re.2, hcF_2a2, ha800]
    -- `lam2_fn β = Canon.lam2` via `Canon1.lam2_eq`
    have hlam2_eq : lam2_fn β = Canon.lam2 K K' ν β := by
      have hnot2 : (lam2_fn β : ℂ) ∉ nonEig L :=
        (hexh' _ (by simp only [Complex.ofReal_re]; linarith only [h2_bounds.1, ha800])).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      refine (lam2_eq hν1 hν2.le (hnonEig_eig _ hnot2) hd2' ?_).symm
      intro w μ hw_ne hw_eig hμd
      have hμ_re : 15 * a / 8 < μ.re ∧ μ.re < 17 * a / 8 := by
        have h1 := Complex.abs_re_le_norm (μ - 2 * (a : ℂ))
        rw [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h1
        rw [dist_eq_norm] at hμd
        have h2 := abs_lt.mp (lt_of_le_of_lt h1 hμd)
        exact ⟨by linarith only [h2.1], by linarith only [h2.2]⟩
      have hnotμ : μ ∉ nonEig L := fun hm => hw_ne (hm w hw_eig)
      rcases (hexh' μ (by linarith only [hμ_re.1, ha800])).mp hnotμ with h | h | h | h | h
      · exfalso; rw [h, Complex.ofReal_re] at hμ_re; linarith only [hμ_re.1, hS_neg, ha800]
      · exfalso; rw [h, Complex.ofReal_re, hlamA_eq] at hμ_re
        linarith only [hμ_re.1, (abs_le.mp hcA_le1).2, ha800]
      · exfalso; rw [h, Complex.ofReal_re] at hμ_re; linarith only [hμ_re.1, h1_bounds.2, ha800]
      · exact h
      · exfalso; rw [h, Complex.ofReal_re, hlamF_eq] at hμ_re; nlinarith only [hμ_re.2, hcF_2a2, ha800]
    exact ⟨hPs_eq, hlamS_eq, hlamA_eq, hlam1_eq, hlam2_eq, hlamF_eq⟩
  -- Transfer the four `Tendsto` limits from `*_fn` to `Canon.*`
  have htend_S' : Tendsto (fun β => Canon.lamS K K' ν β *
      ((1 - ν) * Canon.Ps K K' ν β / Canon.a K K' ν β ^ 4)) atTop (𝓝 (-1)) :=
    htend_S.congr' (Filter.eventually_atTop.mpr ⟨β_min, fun β hβ => by
      obtain ⟨hPs, hS, _, _, _, _⟩ := hident β hβ; rw [hPs, hS]; rfl⟩)
  have htend_A' : Tendsto (fun β => Canon.lamA K K' ν β / Canon.mu K K' ν β) atTop (𝓝 ν⁻¹) :=
    htend_A.congr' (Filter.eventually_atTop.mpr ⟨β_min, fun β hβ => by
      obtain ⟨_, _, hA, _, _, _⟩ := hident β hβ; rw [hA]; rfl⟩)
  have htend_1' : Tendsto (fun β => Canon.lam1 K K' ν β / Canon.a K K' ν β) atTop (𝓝 1) :=
    htend_1.congr' (Filter.eventually_atTop.mpr ⟨β_min, fun β hβ => by
      obtain ⟨_, _, _, h1, _, _⟩ := hident β hβ; rw [h1]; rfl⟩)
  have htend_2' : Tendsto (fun β => Canon.lam2 K K' ν β / Canon.a K K' ν β) atTop (𝓝 2) :=
    htend_2.congr' (Filter.eventually_atTop.mpr ⟨β_min, fun β hβ => by
      obtain ⟨_, _, _, _, h2, _⟩ := hident β hβ; rw [h2]; rfl⟩)
  refine ⟨hν1, hν2, ρ_f, C_f, CN_f, KN, DN, β_min,
    by rwa [hΩ₁_eq], hρ_f, by rwa [hΩ₁_eq], hCf, hCNf, hKN,
    by simpa only [hΩ₁_eq] using huniq_Ω,
    htend_S', htend_A', htend_1', htend_2', fun β hβ => ?_⟩
  obtain ⟨hPs_eq, hlamS_eq, hlamA_eq, hlam1_eq, hlam2_eq, hlamF_eq⟩ := hident β hβ
  simp only [β_min, ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ5, _⟩, hβst⟩ := hβ
  obtain ⟨ha0, hst_at⟩ := hst β hβst
  refine ⟨ha0, fun ha => ?_⟩
  obtain ⟨ha_5, P_5, R_5, hPE_5, hPμ_5, hPF_5, HR_5, hPs5_0, hPs5_max,
      hS_neg, hA_pos, hA1, h12, h2F, hexh,
      hSpS, hdS, hPs_idem, hPs_rk,
      hSpA, hdA, hPa_idem, hPa_rk,
      hSp1, hd1, hP1_idem, hP1_rk,
      hSp2, hd2, hP2_idem, hP2_rk,
      hSpF, hrF, hPf_idem, hPf_rk, hsum, hPf_bd⟩ := hfive_at β hβ5
  obtain ⟨ha800, hc, _, _, _, _, _, _, _, _, _, hcS_le1, _⟩ := hst_at ha
  let a := Canon.a K K' ν β
  let L := Canon.L K K' ν β hν1 hν2.le ha
  have hL5_eq : coupledLin ha_5 hν1 hν2.le P_5.Vm P_5.Bm (P_5.Cm hν0) (P_5.Rm hν0) = L :=
    coupledLin_eq_canonL hν1 hν2.le ha hPE_5 hPμ_5 hPF_5
  rw [hL5_eq] at HR_5 hexh hSpS hSpA hSp1 hSp2 hSpF
  -- Rewrite all five Riesz projections to `Canon.rieszS/A/1/2/F`
  have hRS : rieszP R_5 (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
        (1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) =
      Canon.rieszS K K' ν β hν1 hν2.le ha :=
    rieszP_res_eq hν1 hν2.le ha HR_5 (by positivity) hSpS
  have hRA : rieszP R_5 0 (2 * (mZero K K' β ν).2.2.2.1 * pocketN0 / kumG ((mZero K K' β ν).2.2.2.1 / 2)) =
      Canon.rieszA K K' ν β hν1 hν2.le ha :=
    rieszP_res_eq hν1 hν2.le ha HR_5
      (div_nonneg (mul_nonneg (mul_nonneg zero_le_two ha.le)
        (le_trans (by norm_num) four_le_pocketN0)) (kumG_pos (half_pos ha)).le) hSpA
  have hR1 : rieszP R_5 ((mZero K K' β ν).2.2.2.1 : ℂ) ((mZero K K' β ν).2.2.2.1 / 8) =
      Canon.riesz1 K K' ν β hν1 hν2.le ha :=
    rieszP_res_eq hν1 hν2.le ha HR_5 (by positivity) hSp1
  have hR2 : rieszP R_5 (2 * ((mZero K K' β ν).2.2.2.1 : ℂ)) ((mZero K K' β ν).2.2.2.1 / 8) =
      Canon.riesz2 K K' ν β hν1 hν2.le ha :=
    rieszP_res_eq hν1 hν2.le ha HR_5 (by positivity) hSp2
  have hRF : rieszP R_5 (((Ps_fn β ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ_f * Ps_fn β ^ 2) =
      Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f := by
    unfold Canon.rieszF
    rw [hΩ₁_eq, ← hPs_eq]
    exact rieszP_res_eq hν1 hν2.le ha HR_5 (by positivity) hSpF
  rw [hRS] at hPs_idem hPs_rk hsum
  rw [hRA] at hPa_idem hPa_rk hsum
  rw [hR1] at hP1_idem hP1_rk hsum
  rw [hR2] at hP2_idem hP2_rk hsum
  rw [hRF] at hPf_idem hPf_rk hPf_bd
  rw [hPs_eq] at hPs5_0 hPs5_max hSpF hrF
  rw [hlamS_eq] at hS_neg hexh hdS
  rw [hlamA_eq] at hA_pos hA1 hexh hdA
  rw [hlam1_eq] at hA1 h12 hexh hd1
  rw [hlam2_eq] at h12 h2F hexh hd2
  rw [hlamF_eq] at h2F hexh hrF
  rw [← hΩ₁_eq] at hSpF hrF
  have hlamS_ge : -(a / 32) ≤ Canon.lamS K K' ν β := by
    linarith only [(abs_le.mp hcS_le1).1, ha800]
  exact ⟨hc, hPs5_0, hPs5_max, hlamS_ge, hS_neg, hA_pos, hA1, h12, h2F, hexh,
    hSpS, hdS, hPs_idem, hPs_rk,
    hSpA, hdA, hPa_idem, hPa_rk,
    hSp1, hd1, hP1_idem, hP1_rk,
    hSp2, hd2, hP2_idem, hP2_rk,
    hSpF, hrF, hPf_idem, hPf_rk, hsum, hPf_bd⟩

end StrengthenedTrackS

end ThermoBlowup.Canon
