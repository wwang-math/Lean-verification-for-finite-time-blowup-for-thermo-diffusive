/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track C (File 5b): Algebraic Filter Identities, Hot Tail `(T3^+)`, and Degenerate `s₀ = s₁` Initial-Slice Package

Lightweight helper module supporting `FinC5.lean` (`ClosureInputs_final'`):
1. Exact filter algebraic identities (`remR_eq_filtW_add`, `cutV_eq_filtW_add`, `abs_k_le_of_gaugeG_zero`).
2. Exponential `μ` scale helper `refMu_le_exp_nu` (`refMu ν β ≤ 10^6 * a^6 * exp(-a / (2ν))`).
3. `hot_tail_T3p_of_hot`: pointwise hot tail `(T3^+)` `P^H (1+x)^(-Jsp) (|Wu| + |Ru|) ≤ N_T3p(a) P Δ`
   on `x ≥ cutPoint C.Kin P` from `Dyn.VIIA.Need.centralspacev4_hot`, `FinC5a.refFaU_hot_decay`,
   `AsmFacts.hotE`/`fpos`, `DynVI_3.lawQB_nonneg_of_ge_neg_rho_mul`, and `(N3)`.
4. `cutResSmallOn'_single_point`: degenerate `s₀ = s₁` `CutResSmallOn'` at `s₀` by restricting
   `FinC2.extendH_toDynCold` to `Icc s₀ s₀` and calling `DynCold.fimiv7_cutprepared_chart` +
   `FinC2.cutres_quartic_envelope_chart`.
5. `init_slice_T1_T3_T9_at_s0`: degenerate `s₀ = s₁` initial-slice bounds `(T1)` (`prepFnNorm` +
   quartic `|DW|`), `|W| ≤ CPr₀ P Δ (1 + x)^2`, and `|DVu| + |DVv| ≤ CG₀ P Δ (1 + x)^4` directly
   from `rc9_admissible_statement'`, `DynVI_2.filteredprepv6_columns_of`, and
   `DynVI_3.filteredprepv6_pinned_core`.
-/
import ThermoBlowup.FinC1
import ThermoBlowup.FinC2
import ThermoBlowup.FinC3
import ThermoBlowup.FinC5a

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final.C

open ThermoBlowup
open ThermoBlowup.Dyn
open ThermoBlowup.Dyn.Final

/-! ### 1. Exact filter algebraic identities & `refMu` exponential scale -/

lemma remR_eq_filtW_add {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {ys : ChartState} {hβ : βmin ≤ ys.β} (x : ℝ) :
    ys.remRu PF ρ χ F T hβ x = ys.filtWu PF ρ χ F T hβ x + ys.k * refFaU ν ys.β x ∧
    ys.remRv PF ρ χ F T hβ x = ys.filtWv PF ρ χ F T hβ x + ys.k * refFaV ν ys.β x := by
  unfold ChartState.filtWu ChartState.filtWv
  exact ⟨by ring, by ring⟩

lemma cutV_eq_filtW_add {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {ys : ChartState} {hβ : βmin ≤ ys.β}
    (hG : ys.gaugeG PF ρ χ F T hβ = 0) (x : ℝ) :
    ys.cutVu ν ρ χ F x = ys.filtWu PF ρ χ F T hβ x +
      ys.modeQ PF ρ χ F T hβ .weak * (PF.five ys.β hβ).chiU .weak x +
      ys.modeQ PF ρ χ F T hβ .amp * (PF.five ys.β hβ).chiU .amp x ∧
    ys.cutVv ν ρ χ T x = ys.filtWv PF ρ χ F T hβ x +
      ys.modeQ PF ρ χ F T hβ .weak * (PF.five ys.β hβ).chiV .weak x +
      ys.modeQ PF ρ χ F T hβ .amp * (PF.five ys.β hβ).chiV .amp x := by
  unfold ChartState.gaugeG FiveModeData.sigmaFn at hG
  unfold ChartState.filtWu ChartState.filtWv ChartState.remRu ChartState.remRv
    ChartState.augUu ChartState.augUv FiveModeData.chiU FiveModeData.chiV ChartState.modeQ
  exact ⟨by linear_combination -(hG * refFaU ν ys.β x),
    by linear_combination -(hG * refFaV ν ys.β x)⟩

lemma abs_k_le_of_gaugeG_zero {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {ys : ChartState} {hβ : βmin ≤ ys.β}
    (hG : ys.gaugeG PF ρ χ F T hβ = 0) :
    |ys.k| ≤ |ys.b| +
      |(PF.five ys.β hβ).pinCoeff .weak| * |ys.modeQ PF ρ χ F T hβ .weak| +
      |(PF.five ys.β hβ).pinCoeff .amp| * |ys.modeQ PF ρ χ F T hβ .amp| := by
  unfold ChartState.gaugeG FiveModeData.sigmaFn at hG
  have hk : ys.k = ys.b -
      ((PF.five ys.β hβ).pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
       (PF.five ys.β hβ).pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp) := by
    unfold ChartState.modeQ; linarith only [hG]
  rw [hk]
  have h1 := abs_sub ys.b
    ((PF.five ys.β hβ).pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
     (PF.five ys.β hβ).pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp)
  have h2 := abs_add_le
    ((PF.five ys.β hβ).pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak)
    ((PF.five ys.β hβ).pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp)
  rw [abs_mul, abs_mul] at h2
  linarith only [h1, h2]

/-- Exponential upper bound `refMu ν β ≤ 10 ^ 6 * a ^ 6 * exp (-(a / (2 * ν)))`. -/
lemma refMu_le_exp_nu {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₀ : ℝ, 1 < β₀ ∧
      ∀ β ≥ β₀,
        let a := refA ν β
        refMu ν β ≤ 10 ^ 6 * a ^ 6 * Real.exp (-(a / (2 * ν))) := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hL2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith only [hν1]
  obtain ⟨βCF, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βH1, hH1⟩ := profile_H1_scales canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  refine ⟨max (max βCF βH1) (max βZ 2),
    lt_of_lt_of_le one_lt_two (le_trans (le_max_right _ _) (le_max_right _ _)), fun β hβ => ?_⟩
  have hF := hCF β (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ) ν hνI
  obtain ⟨hy, hy0⟩ := hZ β (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ) ν hνI
  obtain ⟨ξm, hξm, hmax, _, _, _, _, _, hμhi1, _, _, _⟩ :=
    hH1 β (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ) ν hνI _ hy hy0
  dsimp only
  set a := refA ν β
  set P := refP ν β
  set Q := asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm
  have ha0 : 0 < a := by have : 50000 ≤ a := hF.ha; linarith only [this]
  have hP0 : 0 < P := by have : 10 ^ 8 ≤ P := hF.hPb; linarith only [this]
  have hQ_eq : Q = ThermoBlowup.refP canonK canonK' ν β := by
    unfold Q ThermoBlowup.refP asmP; rw [refWmax_eq hξm hmax]
  have hQP1 : P / 2 ≤ Q := by rw [hQ_eq]; exact hF.hP.1
  have h1' : Q ^ (-(1 / ν)) ≤ (P / 2) ^ (-(1 / ν)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hQP1 (by linarith only [div_pos one_pos hν0])
  have h2' : (P / 2) ^ (-(1 / ν)) = (2 : ℝ) ^ (1 / ν) * P ^ (-(1 / ν)) := by
    rw [Real.div_rpow hP0.le (by norm_num),
      show (2 : ℝ) ^ (-(1 / ν)) = ((2 : ℝ) ^ (1 / ν))⁻¹ from Real.rpow_neg (by norm_num) _,
      div_inv_eq_mul, mul_comm]
  have h2_le : (2 : ℝ) ^ (1 / ν) ≤ 4 := by
    calc (2 : ℝ) ^ (1 / ν) ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hL2
      _ = 4 := by rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hP_exp : P ^ (-(1 / ν)) ≤ Real.exp (-(a / (2 * ν))) := by
    have h := Real.rpow_le_rpow_of_nonpos (z := -(1 / ν)) (Real.exp_pos _) hF.hexpP
      (by linarith only [div_pos one_pos hν0])
    rw [← Real.exp_mul] at h
    change P ^ (-(1 / ν)) ≤ Real.exp (a / 2 * -(1 / ν)) at h
    rwa [show a / 2 * -(1 / ν) = -(a / (2 * ν)) by ring] at h
  have h3 : Q ^ (-(1 / ν)) ≤ 4 * Real.exp (-(a / (2 * ν))) := by
    calc Q ^ (-(1 / ν)) ≤ (2 : ℝ) ^ (1 / ν) * P ^ (-(1 / ν)) := by rwa [h2'] at h1'
      _ ≤ 4 * Real.exp (-(a / (2 * ν))) :=
          mul_le_mul h2_le hP_exp (Real.rpow_pos_of_pos hP0 _).le (by norm_num)
  calc refMu ν β = mMu canonK ν (mZero canonK canonK' β ν).2.2.2.1 (mZero canonK canonK' β ν).2.2.1 := rfl
    _ ≤ 10 ^ 5 * a ^ 6 * Q ^ (-(1 / ν)) := hμhi1
    _ ≤ 10 ^ 5 * a ^ 6 * (4 * Real.exp (-(a / (2 * ν)))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ 10 ^ 6 * a ^ 6 * Real.exp (-(a / (2 * ν))) := by
        have : 0 ≤ a ^ 6 * Real.exp (-(a / (2 * ν))) := by positivity
        nlinarith only [this]

/-! ### 2. Single-state hot tail `(T3^+)` -/

/-- Pointwise hot-tail bound `(T3^+)` on `x ≥ cutPoint C.Kin P` at any chart state satisfying
`(N3)`, `gaugeG = 0`, `|b| ≤ Ng Δ`, and `|q_s| + |q_amp| ≤ P Δ`. -/
theorem hot_tail_T3p_of_hot {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hρ : 2 ≤ ρ) (hχ : IsPhysCutoff C.R χ)
    (hHot : Dyn.VIIA.Need.centralspacev4_hot Φ.PF C)
    (M₀ Ng Nδ : PosPoly) :
    ∃ (N_T3p : PosPoly) (β_T3p : ℝ), Φ.β₁ ≤ β_T3p ∧
      ∀ (F T : ℝ → ℝ → ℝ) (ys : ChartState) (hβ : Φ.β₁ ≤ ys.β),
        β_T3p ≤ ys.β →
        |ys.h| ≤ 1 / 8 → C.Kminus / 2 ≤ ys.K → ys.K ≤ C.Kplus →
        let a := ys.a ν; let P := ys.P ν; let B := ys.B ρ
        let Δ := deltaScale M₀ ρ a ys.β; let δ := Nδ.eval a * Δ
        let bh := cutPoint C.Kh P
        ys.gaugeG Φ.PF ρ χ F T hβ = 0 →
        |ys.b| ≤ Ng.eval a * Δ →
        |ys.modeQ Φ.PF ρ χ F T hβ .weak| + |ys.modeQ Φ.PF ρ χ F T hβ .amp| ≤ P * Δ →
        (∀ x ∈ Icc bh (2 * ys.Xi ρ C.R),
          let E0 := profEvalE ν ys.β x * Real.exp (lawQB ρ B (ys.yh ν x))
          0 ≤ ys.fullFuel ν ρ F x ∧
          ys.fullFuel ν ρ F x ≤ 1 * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x) ∧
          profF ν ys.β x ≤ 1 * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x)) →
        ∀ x ≥ cutPoint C.Kin P,
          P ^ C.H * (1 + x) ^ (-C.Jsp) *
            (|ys.filtWu Φ.PF ρ χ F T hβ x| + |ys.remRu Φ.PF ρ χ F T hβ x|) ≤
            N_T3p.eval a * P * Δ := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  have hKp : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  obtain ⟨Nhot, βhot, hβhot_m, hHot_bd⟩ := hHot
  obtain ⟨Npin, βpin, _, hPin_bd⟩ := finalData_centralpinv4_theorem_all Φ 1 le_rfl
  obtain ⟨βfa, _, hFa_hot⟩ := refFaU_hot_decay hν1 hν2 C
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  obtain ⟨βδ, _, hδ_sm⟩ := DynCold.posPoly_prod_small Nδ M₀ 0 1 zero_le_one
    (κ := pExp ρ - 1) (η := 1) (by linarith only [hp1]) one_pos
  set cB : ℝ := (1 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ
  have hcB0 : 0 < cB := Real.rpow_pos_of_pos (by positivity) _
  set Bmin : ℝ := 2 * |Real.log (2 * C.R)| + 20
  let N_T3p : PosPoly :=
    ((Nδ.smulPos 200 (by norm_num)).add (Nhot.smulPos 2 two_pos)).add
      ((Ng.add Npin).smulPos 5 (by norm_num))
  set β_T3p : ℝ := max (max (max Φ.β₁ βhot) (max βpin βfa))
    (max (max (max βZ βA) (max βcf βδ)) (max (Bmin / cB) 2))
  have hβ_min : Φ.β₁ ≤ β_T3p := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨N_T3p, β_T3p, hβ_min, fun F T ys hβ hβs hh18 hKlo hKhi hG hb_le hQ_le hN3 x hx => ?_⟩
  have hβ_hot : βhot ≤ ys.β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβs
  have hβ_pin : βpin ≤ ys.β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβs
  have hβ_fa : βfa ≤ ys.β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβs
  have hβ_Z : βZ ≤ ys.β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hβs
  have hβ_A : βA ≤ ys.β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hβs
  have hβ_cf : βcf ≤ ys.β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hβs
  have hβ_δ : βδ ≤ ys.β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hβs
  have hβ_B : Bmin / cB ≤ ys.β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβs
  have hβ2 : 2 ≤ ys.β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβs
  set a := ys.a ν
  set P := ys.P ν
  set B := ys.B ρ
  set Δ := deltaScale M₀ ρ a ys.β
  set δ := Nδ.eval a * Δ
  set bh := cutPoint C.Kh P
  set S := Φ.PF.five ys.β hβ
  have hCF := hcf ys.β hβ_cf ν hνI
  obtain ⟨hy, hy0⟩ := hZ ys.β hβ_Z ν hνI
  have Fasm := hA ys.β hβ_A ν hνI _ hy hy0
  have ha50 : 50000 ≤ a := hCF.ha
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have ha0 : 0 ≤ a := by linarith only [ha1]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP1]
  have hβ0 : 0 < ys.β := by linarith only [hβ2]
  have hΔ0 : 0 ≤ Δ := mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_nonneg hβ0.le _)
  have hδ0 : 0 ≤ δ := mul_nonneg (Nδ.eval_nonneg ha0) hΔ0
  have hK0 : 0 < ys.K := by linarith only [C.hKminus_pos, hKlo]
  have hlogP_ge10 : 10 ≤ Real.log P := by
    have he : Real.exp 10 ≤ P := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]; exact (pow_le_pow_left₀ (Real.exp_pos _).le h1 10).trans (by linarith only [hP8])
    exact (Real.le_log_iff_exp_le hP0).mpr he
  -- `aR ≤ cutPoint C.Kin P` and `bh ≤ cutPoint C.Kin P`
  have haR_le_Kin : aR ys.β (mZero canonK canonK' ys.β ν) ≤ cutPoint C.Kin P := by
    have hR_eq : aR ys.β (mZero canonK canonK' ys.β ν) = 1 + (cutZ ys.β - innerC0) / P := by
      have hηR : innerC0 + P * (aR ys.β (mZero canonK canonK' ys.β ν) - 1) = cutZ ys.β := Fasm.hηR
      have h1 : aR ys.β (mZero canonK canonK' ys.β ν) - 1 = (cutZ ys.β - innerC0) / P :=
        (eq_div_iff hP0.ne').mpr (by linarith only [hηR])
      linarith only [h1]
    have hZ_le : cutZ ys.β ≤ 6 * Real.log P := by
      unfold cutZ
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [hβ2]) hCF.hPβ) (by norm_num)
    unfold cutPoint; rw [hR_eq]
    have hdiv : (cutZ ys.β - innerC0) / P ≤ (C.Kin * Real.log P - innerC0) / P := by
      refine div_le_div_of_nonneg_right ?_ hP0.le
      nlinarith only [hZ_le, C.hKin_gt_prof, C.hH, hlogP_ge10]
    linarith only [hdiv]
  have hbh_le_Kin : bh ≤ cutPoint C.Kin P :=
    cutPoint_mono hP1 (lt_trans C.hKhg C.hKin_gt_Kg).le
  have hx_ge_aR : aR ys.β (mZero canonK canonK' ys.β ν) ≤ x := haR_le_Kin.trans hx
  have hx1 : 1 ≤ x := Fasm.hR1.trans hx_ge_aR
  have hx0 : 0 ≤ x := by linarith only [hx1]
  have h1x : 1 ≤ 1 + x := by linarith only [hx0]
  have hPH0 : 0 ≤ P ^ C.H := Real.rpow_nonneg hP0.le _
  have h1xJ0 : 0 ≤ (1 + x) ^ (-C.Jsp) := Real.rpow_nonneg (by linarith only [h1x]) _
  -- Decompose `|Wu x| + |Ru x| ≤ 2 |cutVu x| + 2 (|qs| |chiU_w| + |qa| |chiU_a|) + |k| |refFaU|`
  have hdecomp : |ys.filtWu Φ.PF ρ χ F T hβ x| + |ys.remRu Φ.PF ρ χ F T hβ x| ≤
      2 * |ys.cutVu ν ρ χ F x| +
      2 * (|ys.modeQ Φ.PF ρ χ F T hβ .weak| * |S.chiU .weak x| +
           |ys.modeQ Φ.PF ρ χ F T hβ .amp| * |S.chiU .amp x|) +
      |ys.k| * |refFaU ν ys.β x| := by
    have hR := (remR_eq_filtW_add Φ.PF (ρ := ρ) (χ := χ) (F := F) (T := T) (ys := ys) (hβ := hβ) x).1
    have hV := (cutV_eq_filtW_add Φ.PF hG x).1
    have hW_eq : ys.filtWu Φ.PF ρ χ F T hβ x =
        ys.cutVu ν ρ χ F x -
          (ys.modeQ Φ.PF ρ χ F T hβ .weak * S.chiU .weak x +
           ys.modeQ Φ.PF ρ χ F T hβ .amp * S.chiU .amp x) := by linarith only [hV]
    have hW_abs : |ys.filtWu Φ.PF ρ χ F T hβ x| ≤ |ys.cutVu ν ρ χ F x| +
        (|ys.modeQ Φ.PF ρ χ F T hβ .weak| * |S.chiU .weak x| +
         |ys.modeQ Φ.PF ρ χ F T hβ .amp| * |S.chiU .amp x|) := by
      rw [hW_eq]
      have h1 := abs_sub (ys.cutVu ν ρ χ F x)
        (ys.modeQ Φ.PF ρ χ F T hβ .weak * S.chiU .weak x +
         ys.modeQ Φ.PF ρ χ F T hβ .amp * S.chiU .amp x)
      have h2 := abs_add_le (ys.modeQ Φ.PF ρ χ F T hβ .weak * S.chiU .weak x)
        (ys.modeQ Φ.PF ρ χ F T hβ .amp * S.chiU .amp x)
      rw [abs_mul, abs_mul] at h2
      linarith only [h1, h2]
    have hR_abs : |ys.remRu Φ.PF ρ χ F T hβ x| ≤ |ys.filtWu Φ.PF ρ χ F T hβ x| + |ys.k| * |refFaU ν ys.β x| := by
      rw [hR]; exact (abs_add_le _ _).trans (by rw [abs_mul])
    linarith only [hW_abs, hR_abs]
  -- Term 1: `P^H (1+x)^(-Jsp) * (2 |cutVu x|) ≤ 200 Nδ(a) P Δ`
  have hT1 : P ^ C.H * (1 + x) ^ (-C.Jsp) * (2 * |ys.cutVu ν ρ χ F x|) ≤ 200 * Nδ.eval a * P * Δ := by
    by_cases hxXi : x ≤ 2 * ys.Xi ρ C.R
    · have hmem : x ∈ Icc bh (2 * ys.Xi ρ C.R) := ⟨hbh_le_Kin.trans hx, hxXi⟩
      obtain ⟨hF0, hFbar, hfbar⟩ := hN3 x hmem
      have hf0 : 0 ≤ profF ν ys.β x := by
        unfold profF; rw [abs_of_nonneg hx0]; exact (Fasm.fpos x hx0).le
      have hχ1 : |χ (ys.lam ρ * x)| ≤ 1 := by
        have hb := hχ.2.2.1 (ys.lam ρ * x)
        rw [abs_of_nonneg hb.1]; exact hb.2
      have hcut_le : |ys.cutVu ν ρ χ F x| ≤
          2 * (1 * a * δ ^ 2 * P ^ (-C.Jf) *
            (profEvalE ν ys.β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(bh / x)) := by
        change |χ (ys.lam ρ * x) * (ys.fullFuel ν ρ F x - profF ν ys.β x)| ≤ _
        rw [abs_mul]
        have h1 : |ys.fullFuel ν ρ F x - profF ν ys.β x| ≤ ys.fullFuel ν ρ F x + profF ν ys.β x := by
          have := abs_sub (ys.fullFuel ν ρ F x) (profF ν ys.β x)
          rw [abs_of_nonneg hF0, abs_of_nonneg hf0] at this; exact this
        have h2 : |χ (ys.lam ρ * x)| * |ys.fullFuel ν ρ F x - profF ν ys.β x| ≤
            1 * (ys.fullFuel ν ρ F x + profF ν ys.β x) :=
          mul_le_mul hχ1 h1 (abs_nonneg _) zero_le_one
        linarith only [h2, hFbar, hfbar]
      -- Show `lawQB ρ B (ys.yh ν x) ≥ 0` via `Fasm.hotE` and `B ≥ Bmin`
      have hB_lo : cB * ys.β ^ pExp ρ ≤ B := by
        dsimp only [cB, B]; unfold ChartState.B chartB
        rw [← Real.mul_rpow (by positivity) hβ0.le]
        apply Real.rpow_le_rpow (by positivity) _ hp0.le
        rw [one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left hβ0.le (mul_pos hρ0 hK0) (mul_le_mul_of_nonneg_left hKhi hρ0.le)
      have hB_ge_min : Bmin ≤ B := by
        rw [div_le_iff₀ hcB0] at hβ_B
        have hβp : ys.β ≤ ys.β ^ pExp ρ := Real.self_le_rpow_of_one_le (by linarith only [hβ2]) hp1.le
        nlinarith only [hβ_B, hβp, hB_lo, hcB0]
      have hB0 : 0 < B := by
        have : 0 < Bmin := by dsimp only [Bmin]; linarith only [abs_nonneg (Real.log (2 * C.R))]
        linarith only [this, hB_ge_min]
      have hE_lo : P ^ 2 / (50 * x ^ 2) ≤ profEvalE ν ys.β x := by
        unfold profEvalE profW; rw [abs_of_nonneg hx0]; exact (Fasm.hotE x hx_ge_aR).1
      have hE_pos : 0 < profEvalE ν ys.β x := Real.exp_pos _
      have hyh_ge : -((ρ : ℝ) * B) ≤ ys.yh ν x := by
        have hlogE := Real.log_le_log (by positivity : 0 < P ^ 2 / (50 * x ^ 2)) hE_lo
        have hlogW : Real.log (profEvalE ν ys.β x) = profW ν ys.β x := Real.log_exp _
        rw [hlogW] at hlogE
        have hlog_div : Real.log (P ^ 2 / (50 * x ^ 2)) = 2 * Real.log P - Real.log 50 - 2 * Real.log x := by
          rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_pow]; push_cast; ring
        have hlogx : Real.log x ≤ Real.log (2 * ys.Xi ρ C.R) :=
          Real.log_le_log (by linarith only [hx1]) hxXi
        have hlog2Xi : Real.log (2 * ys.Xi ρ C.R) = Real.log (2 * C.R) + (B - calW ys.β) / 2 - ys.h := by
          change Real.log (2 * (C.R / Real.exp ((calW ys.β - B) / 2 + ys.h))) = _
          have heq : 2 * (C.R / Real.exp ((calW ys.β - B) / 2 + ys.h)) =
              (2 * C.R) / Real.exp ((calW ys.β - B) / 2 + ys.h) := by ring
          rw [heq, Real.log_div (mul_ne_zero two_ne_zero C.hR_pos.ne') (Real.exp_pos _).ne', Real.log_exp]; ring
        have hlog50 : Real.log 50 ≤ 4 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h2]; exact (by norm_num : (50 : ℝ) ≤ 2.7 ^ 4).trans (pow_le_pow_left₀ (by norm_num) h1 4)
        have h2B : 2 * B ≤ (ρ : ℝ) * B := mul_le_mul_of_nonneg_right hρ2 hB0.le
        have hW_eq : ys.yh ν x = profW ν ys.β x - calW ys.β - 2 * ys.h := by
          unfold ChartState.yh ChartState.Wh; ring
        have hlogP0 : 0 ≤ Real.log P := by linarith only [hlogP_ge10]
        linarith only [hlogE, hlog_div, hlogx, hlog2Xi, hlog50, h2B, hW_eq, hlogP0,
          hB_ge_min, le_abs_self (Real.log (2 * C.R)), (abs_le.mp hh18).2]
      have hQB_nn : 0 ≤ lawQB ρ B (ys.yh ν x) :=
        Dyn.VI.lawQB_nonneg_of_ge_neg_rho_mul hρ hB0 hyh_ge
      have hE0_inv : (profEvalE ν ys.β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ ≤ 50 * x ^ 2 / P ^ 2 := by
        have hge : P ^ 2 / (50 * x ^ 2) ≤ profEvalE ν ys.β x * Real.exp (lawQB ρ B (ys.yh ν x)) :=
          hE_lo.trans (le_mul_of_one_le_right hE_pos.le (Real.one_le_exp hQB_nn))
        have hinv := inv_anti₀ (by positivity : 0 < P ^ 2 / (50 * x ^ 2)) hge
        rwa [inv_div] at hinv
      have hδ_le1 : δ ≤ 1 := by
        have h := hδ_sm ys.β hβ_δ a ha1 hCF.halog
        simp only [pow_zero, mul_one] at h
        have heq : Nδ.eval a * M₀.eval a * ys.β ^ (-(pExp ρ - 1)) = δ := by
          dsimp only [δ, Δ]; unfold deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
        rwa [heq] at h
      have hδ_sq : δ ^ 2 ≤ δ := by nlinarith only [hδ0, hδ_le1]
      have hsqrt_le1 : √(bh / x) ≤ 1 := by
        rw [Real.sqrt_le_one]; exact (div_le_one (by linarith only [hx1])).mpr hmem.1
      have ha_le_P : a ≤ P := by
        have h4 : a ^ 4 / 384 ≤ P := Pstar_ge_pow4 (a := a) ha1
        have h5 : a ≤ a ^ 4 / 384 := by
          have : (384 : ℝ) ≤ a ^ 3 := (by norm_num : (384 : ℝ) ≤ 50000 ^ 3).trans (pow_le_pow_left₀ (by norm_num) ha50 3)
          nlinarith only [this, ha0]
        exact h5.trans h4
      have hPHf : P ^ C.H * P ^ (-C.Jf) ≤ 1 := by
        rw [← Real.rpow_add hP0]
        exact Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [C.hJf])
      have hx2_J : (1 + x) ^ (-C.Jsp) * x ^ 2 ≤ 1 := by
        have h1 : x ^ 2 ≤ (1 + x) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
          exact pow_le_pow_left₀ hx0 (by linarith only) 2
        calc (1 + x) ^ (-C.Jsp) * x ^ 2
            ≤ (1 + x) ^ (-C.Jsp) * (1 + x) ^ (2 : ℝ) := mul_le_mul_of_nonneg_left h1 h1xJ0
          _ = (1 + x) ^ (-C.Jsp + 2) := (Real.rpow_add (by linarith only [h1x]) _ _).symm
          _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1x (by linarith only [C.hJsp])
      have hFbar_le : 1 * a * δ ^ 2 * P ^ (-C.Jf) *
          (profEvalE ν ys.β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(bh / x) ≤
          50 * δ * P ^ (-C.Jf) * x ^ 2 / P := by
        calc 1 * a * δ ^ 2 * P ^ (-C.Jf) *
              (profEvalE ν ys.β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(bh / x)
            ≤ 1 * P * δ * P ^ (-C.Jf) * (50 * x ^ 2 / P ^ 2) * 1 := by
              apply mul_le_mul _ hsqrt_le1 (Real.sqrt_nonneg _) (by positivity)
              apply mul_le_mul _ hE0_inv (by positivity) (by positivity)
              apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hP0.le _)
              apply mul_le_mul (show 1 * a ≤ 1 * P by linarith only [ha_le_P]) hδ_sq (sq_nonneg δ) (by linarith only [hP0])
          _ = 50 * δ * P ^ (-C.Jf) * x ^ 2 / P := by field_simp [hP0.ne']
      calc P ^ C.H * (1 + x) ^ (-C.Jsp) * (2 * |ys.cutVu ν ρ χ F x|)
          ≤ P ^ C.H * (1 + x) ^ (-C.Jsp) * (4 * (50 * δ * P ^ (-C.Jf) * x ^ 2 / P)) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hPH0 h1xJ0)
            linarith only [hcut_le, hFbar_le]
        _ = (200 * δ / P) * (P ^ C.H * P ^ (-C.Jf)) * ((1 + x) ^ (-C.Jsp) * x ^ 2) := by ring
        _ ≤ (200 * δ / P) * 1 * 1 := by
            apply mul_le_mul _ hx2_J (mul_nonneg h1xJ0 (sq_nonneg x)) (by positivity)
            exact mul_le_mul_of_nonneg_left hPHf (by positivity)
        _ = 200 * δ / P := by ring
        _ ≤ 200 * δ * P := by
            rw [div_le_iff₀ hP0]
            have hP2 : 1 ≤ P * P := by nlinarith only [hP1]
            nlinarith only [hδ0, hP2]
        _ = 200 * Nδ.eval a * P * Δ := by dsimp only [δ]; ring
    · push Not at hxXi
      have hχ0 : χ (ys.lam ρ * x) = 0 := by
        have hlam0 : 0 < ys.lam ρ := Real.exp_pos _
        have hgt : 2 * C.R ≤ ys.lam ρ * x := by
          have h1 : C.R / ys.lam ρ < x / 2 := by
            change ys.Xi ρ C.R < x / 2; linarith only [hxXi]
          have h2 := (div_lt_iff₀ hlam0).mp h1
          linarith only [h2]
        exact hχ.2.2.2.2 _ (by rw [abs_of_nonneg (mul_nonneg hlam0.le hx0)]; exact hgt)
      have hcz : ys.cutVu ν ρ χ F x = 0 := by unfold ChartState.cutVu; rw [hχ0, zero_mul]
      rw [hcz, abs_zero, mul_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nδ.eval_nonneg ha0)) hP0.le) hΔ0
  -- Term 2: `P^H (1+x)^(-Jsp) * 2 (|qs||chiU_w| + |qa||chiU_a|) ≤ 2 Nhot(a) P Δ`
  have hT2 : P ^ C.H * (1 + x) ^ (-C.Jsp) *
      (2 * (|ys.modeQ Φ.PF ρ χ F T hβ .weak| * |S.chiU .weak x| +
            |ys.modeQ Φ.PF ρ χ F T hβ .amp| * |S.chiU .amp x|)) ≤
      2 * Nhot.eval a * P * Δ := by
    have hw := hHot_bd ys.β hβ hβ_hot .weak (by simp [centralModes]) x hx
    have ha_m := hHot_bd ys.β hβ hβ_hot .amp (by simp [centralModes]) x hx
    have hPP : P ^ C.H * P ^ (-C.H) = 1 := by
      rw [← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero]
    have hw' : P ^ C.H * (1 + x) ^ (-C.Jsp) * |S.chiU .weak x| ≤ Nhot.eval a := by
      calc P ^ C.H * (1 + x) ^ (-C.Jsp) * |S.chiU .weak x|
          = P ^ C.H * ((1 + x) ^ (-C.Jsp) * |S.chiU .weak x|) := by ring
        _ ≤ P ^ C.H * (Nhot.eval a * P ^ (-C.H)) := mul_le_mul_of_nonneg_left hw hPH0
        _ = Nhot.eval a * (P ^ C.H * P ^ (-C.H)) := by ring
        _ = Nhot.eval a := by rw [hPP, mul_one]
    have ha' : P ^ C.H * (1 + x) ^ (-C.Jsp) * |S.chiU .amp x| ≤ Nhot.eval a := by
      calc P ^ C.H * (1 + x) ^ (-C.Jsp) * |S.chiU .amp x|
          = P ^ C.H * ((1 + x) ^ (-C.Jsp) * |S.chiU .amp x|) := by ring
        _ ≤ P ^ C.H * (Nhot.eval a * P ^ (-C.H)) := mul_le_mul_of_nonneg_left ha_m hPH0
        _ = Nhot.eval a * (P ^ C.H * P ^ (-C.H)) := by ring
        _ = Nhot.eval a := by rw [hPP, mul_one]
    calc P ^ C.H * (1 + x) ^ (-C.Jsp) *
          (2 * (|ys.modeQ Φ.PF ρ χ F T hβ .weak| * |S.chiU .weak x| +
                |ys.modeQ Φ.PF ρ χ F T hβ .amp| * |S.chiU .amp x|))
        = 2 * (|ys.modeQ Φ.PF ρ χ F T hβ .weak| * (P ^ C.H * (1 + x) ^ (-C.Jsp) * |S.chiU .weak x|) +
               |ys.modeQ Φ.PF ρ χ F T hβ .amp| * (P ^ C.H * (1 + x) ^ (-C.Jsp) * |S.chiU .amp x|)) := by ring
      _ ≤ 2 * (|ys.modeQ Φ.PF ρ χ F T hβ .weak| * Nhot.eval a +
               |ys.modeQ Φ.PF ρ χ F T hβ .amp| * Nhot.eval a) := by
          apply mul_le_mul_of_nonneg_left _ zero_le_two
          exact add_le_add (mul_le_mul_of_nonneg_left hw' (abs_nonneg _))
            (mul_le_mul_of_nonneg_left ha' (abs_nonneg _))
      _ = 2 * Nhot.eval a * (|ys.modeQ Φ.PF ρ χ F T hβ .weak| + |ys.modeQ Φ.PF ρ χ F T hβ .amp|) := by ring
      _ ≤ 2 * Nhot.eval a * (P * Δ) :=
          mul_le_mul_of_nonneg_left hQ_le (mul_nonneg zero_le_two (Nhot.eval_nonneg ha0))
      _ = 2 * Nhot.eval a * P * Δ := by ring
  -- Term 3: `P^H (1+x)^(-Jsp) * |k| * |refFaU x| ≤ 5 (Ng + Npin) P Δ`
  have hT3 : P ^ C.H * (1 + x) ^ (-C.Jsp) * (|ys.k| * |refFaU ν ys.β x|) ≤
      5 * (Ng.eval a + Npin.eval a) * P * Δ := by
    have hcw := (hPin_bd ys.β hβ hβ_pin .weak (by simp [centralModes])).1
    have hca := (hPin_bd ys.β hβ hβ_pin .amp (by simp [centralModes])).1
    have hk_bd : |ys.k| ≤ (Ng.eval a + Npin.eval a) * Δ := by
      have hk1 := abs_k_le_of_gaugeG_zero Φ.PF hG
      have hcq : |S.pinCoeff .weak| * |ys.modeQ Φ.PF ρ χ F T hβ .weak| +
          |S.pinCoeff .amp| * |ys.modeQ Φ.PF ρ χ F T hβ .amp| ≤ Npin.eval a * Δ := by
        calc |S.pinCoeff .weak| * |ys.modeQ Φ.PF ρ χ F T hβ .weak| +
              |S.pinCoeff .amp| * |ys.modeQ Φ.PF ρ χ F T hβ .amp|
            ≤ (Npin.eval a / P) * |ys.modeQ Φ.PF ρ χ F T hβ .weak| +
              (Npin.eval a / P) * |ys.modeQ Φ.PF ρ χ F T hβ .amp| :=
              add_le_add (mul_le_mul_of_nonneg_right hcw (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hca (abs_nonneg _))
          _ = (Npin.eval a / P) * (|ys.modeQ Φ.PF ρ χ F T hβ .weak| + |ys.modeQ Φ.PF ρ χ F T hβ .amp|) := by ring
          _ ≤ (Npin.eval a / P) * (P * Δ) :=
              mul_le_mul_of_nonneg_left hQ_le (div_nonneg (Npin.eval_nonneg ha0) hP0.le)
          _ = Npin.eval a * Δ := by field_simp [hP0.ne']
      linarith only [hk1, hb_le, hcq]
    have hfa := hFa_hot ys.β hβ_fa x hx
    have hPP : P ^ C.H * P ^ (-C.H) = 1 := by
      rw [← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero]
    have h1x_le1 : (1 + x) ^ (-C.Jsp) * (1 + x) ^ (1 / 4 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add (by linarith only [h1x])]
      exact Real.rpow_le_one_of_one_le_of_nonpos h1x (by linarith only [C.hJsp])
    have hfa' : P ^ C.H * (1 + x) ^ (-C.Jsp) * |refFaU ν ys.β x| ≤ 5 := by
      calc P ^ C.H * (1 + x) ^ (-C.Jsp) * |refFaU ν ys.β x|
          ≤ P ^ C.H * (1 + x) ^ (-C.Jsp) * (5 * P ^ (-C.H) * (1 + x) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hfa (mul_nonneg hPH0 h1xJ0)
        _ = 5 * (P ^ C.H * P ^ (-C.H)) * ((1 + x) ^ (-C.Jsp) * (1 + x) ^ (1 / 4 : ℝ)) := by ring
        _ ≤ 5 * 1 * 1 := by
            rw [hPP, mul_one]; exact mul_le_mul_of_nonneg_left h1x_le1 (by norm_num)
        _ = 5 := by ring
    calc P ^ C.H * (1 + x) ^ (-C.Jsp) * (|ys.k| * |refFaU ν ys.β x|)
        = |ys.k| * (P ^ C.H * (1 + x) ^ (-C.Jsp) * |refFaU ν ys.β x|) := by ring
      _ ≤ ((Ng.eval a + Npin.eval a) * Δ) * 5 :=
          mul_le_mul hk_bd hfa' (by positivity) (mul_nonneg (add_nonneg (Ng.eval_nonneg ha0) (Npin.eval_nonneg ha0)) hΔ0)
      _ = 5 * (Ng.eval a + Npin.eval a) * Δ := by ring
      _ ≤ 5 * (Ng.eval a + Npin.eval a) * P * Δ := by
          have : 0 ≤ 5 * (Ng.eval a + Npin.eval a) * Δ :=
            mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (Ng.eval_nonneg ha0) (Npin.eval_nonneg ha0))) hΔ0
          nlinarith only [this, hP1]
  have hmul := mul_le_mul_of_nonneg_left hdecomp (mul_nonneg hPH0 h1xJ0)
  have hN_eq : N_T3p.eval a = 200 * Nδ.eval a + 2 * Nhot.eval a + 5 * (Ng.eval a + Npin.eval a) := by
    simp only [N_T3p, PosPoly.eval_add, PosPoly.eval_smulPos]
  rw [hN_eq]
  linarith only [hmul, hT1, hT2, hT3]

/-! ### 3. Degenerate `s₀ = s₁` single-point `CutResSmallOn'` -/

/-- Restrict `FinC2.extendH_toDynCold hctx` from `Icc s₀ s_ext` to the singleton `Icc s₀ s₀`. -/
private lemma extendH_toDynCold_single {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ}
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s_ext : ℝ}
    (hctx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s_ext) :
    DynCold.ChartCtx ν ρ F₀ T₀ τmax F T (extendH y s₀ s_ext) s₀ s₀ := by
  have hfull := extendH_toDynCold hctx
  have hsub : Icc s₀ s₀ ⊆ Icc s₀ s_ext := Icc_subset_Icc_right hctx.s₀_lt_s₁.le
  exact
    { sol := hfull.sol
      even_F := hfull.even_F
      even_T := hfull.even_T
      nonneg_T := hfull.nonneg_T
      τ_mem := fun s hs => hfull.τ_mem s (hsub hs)
      cont_β := hfull.cont_β.mono hsub
      cont_K := hfull.cont_K.mono hsub
      cont_h := hfull.cont_h.mono hsub
      cont_τ := hfull.cont_τ.mono hsub
      dβ := fun _ hs => False.elim (not_lt_of_ge hs.1.le hs.2)
      dK := fun _ hs => False.elim (not_lt_of_ge hs.1.le hs.2)
      dτ := fun _ hs => False.elim (not_lt_of_ge hs.1.le hs.2)
      dh := fun _ hs => False.elim (not_lt_of_ge hs.1.le hs.2) }

set_option maxHeartbeats 1600000 in
/-- Degenerate `s₀ = s₁` proof of `CutResSmallOn' ν ρ C χ C.H Ncut₀ F T y (Icc s₀ s_ext) s₀ s₀`
using `DynCold.fimiv7_cutprepared_chart` + `FinC2.cutres_quartic_envelope_chart` on `extendH y s₀ s_ext`. -/
theorem cutResSmallOn'_single_point {ν : ℝ} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ)
    (hKh : 20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn Ngi : PosPoly) :
    ∃ (Ncut₀ : PosPoly) (βcut0 : ℝ), 1 < βcut0 ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s_ext : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s_ext →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βcut0 ≤ y.β s₀ →
        ChartGaugeH1On ν ρ C.Kminus C.Kplus M₀ Ng y (Icc s₀ s_ext) s₀ s₀ →
        (let ys := y.state s₀; let a := ys.a ν; let P := ys.P ν; let B := ys.B ρ
         let Δ := deltaScale M₀ ρ a (y.β s₀); let δ := Nδ.eval a * Δ; let bh := cutPoint C.Kh P
         ∀ x ∈ Icc bh (4 * ys.Xi ρ C.R),
           let E0 := profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ B (ys.yh ν x))
           0 ≤ ys.fullFuel ν ρ F x ∧
           ys.fullFuel ν ρ F x ≤ 1 * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x) ∧
           -(Nn.eval a * δ * √(x / bh)) ≤ ys.rawZv ν ρ T x ∧
           ys.rawZv ν ρ T x ≤ δ * (2 - √(bh / x))) →
        (let ys₀ := y.state s₀; let a₀ := ys₀.a ν; let P₀ := ys₀.P ν; let B₀ := ys₀.B ρ
         let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀); let δ₀ := Nδ.eval a₀ * Δ₀; let bh₀ := cutPoint C.Kh P₀
         (∀ x ∈ Ioo bh₀ (bh₀ + 3 / a₀), |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * P₀ * δ₀) ∧
         (∀ x ∈ Ioo (bh₀ + 1 / a₀) (4 * ys₀.Xi ρ C.R),
           |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * δ₀ * (1 + x) ^ (3 / 2 : ℝ)) ∧
         (∀ x ∈ Ioo bh₀ (4 * ys₀.Xi ρ C.R),
           let E0 := profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ B₀ (ys₀.yh ν x))
           |deriv (ys₀.fullFuel ν ρ F) x| ≤
             Ngi.eval a₀ * (P₀ + a₀ * x) *
               (1 * a₀ * δ₀ ^ 2 * P₀ ^ (-C.Jf) * E0⁻¹ * √(bh₀ / x)))) →
        CutResSmallOn' ν ρ C χ C.H Ncut₀ F T y (Icc s₀ s_ext) s₀ s₀ := by
  set Nδ' : PosPoly := Nδ.mul (Nn.add (PosPoly.const 1 one_pos))
  have hH_nn : 0 ≤ C.H := by linarith only [C.hH]
  have hKin_nn : 0 ≤ C.Kin := by
    have h1 : 0 < C.Kh := lt_trans (by linarith only [C.hKf]) C.hKh
    linarith only [h1, C.hKhg, C.hKin_gt_Kg]
  have hJf_nn : 0 ≤ C.Jf := le_trans hH_nn C.hJf
  obtain ⟨β₁, hβ₁, hprep⟩ := DynCold.fimiv7_cutprepared_chart hν1 hν2 hρ C.hKminus_pos C.hKmp
    M₀ Ng Nδ' Ngi Ngi C.hR_pos zero_le_one one_pos hJf_nn hKh C.hKhg hχ hH_nn C.hJsp hKin_nn hH_nn
  obtain ⟨Ncut₀, β₂, hβ₂, henv⟩ := cutres_quartic_envelope_chart hν1 hν2 hρ C.hKminus_pos C.hKmp
    M₀ Ng Nδ' Ngi Ngi C.hR_pos zero_le_one one_pos hJf_nn hKh C.hKhg hχ
  obtain ⟨β₃, hβ₃⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₄, hS₄⟩ := steady_profile_family canonColdFamily
  set βcut0 : ℝ := max (max β₁ β₂) (max (max β₃ β₄) (|innerC0| + 2))
  refine ⟨Ncut₀, βcut0, lt_of_lt_of_le hβ₁ ((le_max_left _ _).trans (le_max_left _ _)),
    fun F₀ T₀ F T τmax y s₀ s_ext hctx hF₀ hT₀ hβ₀ hG hhot hinit => ?_⟩
  have hβ1_le : β₁ ≤ y.β s₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ₀
  have hβ2_le : β₂ ≤ y.β s₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ₀
  have hβ3_le : β₃ ≤ y.β s₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ₀
  have hβ4_le : β₄ ≤ y.β s₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ₀
  have hβc0_le : |innerC0| + 2 ≤ y.β s₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ₀
  set y' : ChartTraj := extendH y s₀ s_ext
  have hctx' : DynCold.ChartCtx ν ρ F₀ T₀ τmax F T y' s₀ s₀ := extendH_toDynCold_single hctx
  have hs0_ext : s₀ ∈ Icc s₀ s_ext := left_mem_Icc.mpr hctx.s₀_lt_s₁.le
  have hst0 : y'.state s₀ = y.state s₀ := extendH_state_eq hs0_ext
  have hy'β : ∀ s, y'.β s = y.β s := fun _ => rfl
  have hcvel0 : y'.cVel ν s₀ = y.cVelOn ν (Icc s₀ s_ext) s₀ := extendH_cVel_eq hctx hs0_ext
  have hG' : ChartGaugeH1 ν ρ C.Kminus C.Kplus M₀ Ng y' s₀ s₀ := by
    intro s hs
    have hse : s = s₀ := le_antisymm hs.2 hs.1
    rw [hse]
    have horig := hG s₀ (left_mem_Icc.mpr le_rfl)
    have hh0 : y'.h s₀ = y.h s₀ := by
      have := congrArg ChartState.h hst0; exact this
    refine ⟨horig.1, horig.2.1, by simpa only [hst0] using horig.2.2.1,
      by simpa only [hst0, hy'β] using horig.2.2.2.1,
      by simpa only [hst0, hy'β, hh0, hcvel0] using horig.2.2.2.2⟩
  have hCF0 : ColdFacts canonK canonK' ν 7 (y.β s₀) := hβ₃ (y.β s₀) hβ3_le ν ⟨hν1, hν2.le⟩
  have ha50 : (50000 : ℝ) ≤ (y.state s₀).a ν := hCF0.ha
  have ha0 : 0 ≤ (y.state s₀).a ν := by linarith only [ha50]
  have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s₀).P ν := hCF0.hPb
  have hP1 : 1 ≤ (y.state s₀).P ν := by linarith only [hP8]
  have hP0 : 0 < (y.state s₀).P ν := by linarith only [hP1]
  have hβpos : 0 < y.β s₀ := by linarith only [hCF0.hβ]
  have hΔ0 : 0 ≤ deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) :=
    mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_nonneg hβpos.le _)
  have hNδ'_eq : Nδ'.eval ((y.state s₀).a ν) = Nδ.eval ((y.state s₀).a ν) * (Nn.eval ((y.state s₀).a ν) + 1) := by
    simp only [Nδ', PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
  have hδle : Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) ≤
      Nδ'.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) := by
    rw [hNδ'_eq]
    have h1 : Nδ.eval ((y.state s₀).a ν) ≤ Nδ.eval ((y.state s₀).a ν) * (Nn.eval ((y.state s₀).a ν) + 1) :=
      le_mul_of_one_le_right (Nδ.eval_nonneg ha0) (by linarith only [Nn.eval_nonneg ha0])
    exact mul_le_mul_of_nonneg_right h1 hΔ0
  have hNnδ : Nn.eval ((y.state s₀).a ν) * (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) ≤
      Nδ'.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) := by
    rw [hNδ'_eq]
    have h1 : Nn.eval ((y.state s₀).a ν) * Nδ.eval ((y.state s₀).a ν) ≤
        Nδ.eval ((y.state s₀).a ν) * (Nn.eval ((y.state s₀).a ν) + 1) := by nlinarith only [Nδ.eval_nonneg ha0]
    have h2 := mul_le_mul_of_nonneg_right h1 hΔ0
    linarith only [h2]
  have hbh0_pos : 0 < cutPoint C.Kh ((y.state s₀).P ν) := by
    have hlogP : 0 ≤ Real.log ((y.state s₀).P ν) := Real.log_nonneg hP1
    have hc0 : |innerC0| < (y.state s₀).P ν := by
      have hPβ : y.β s₀ ≤ (y.state s₀).P ν := hCF0.hPβ; linarith only [hPβ, hβc0_le]
    have h1 : -(y.state s₀).P ν < C.Kh * Real.log ((y.state s₀).P ν) - innerC0 := by
      have hKh0 : 0 ≤ C.Kh := by linarith only [C.hKf, C.hKh]
      have := mul_nonneg hKh0 hlogP; linarith only [this, hc0, le_abs_self innerC0]
    unfold cutPoint; have h2 : -1 < (C.Kh * Real.log ((y.state s₀).P ν) - innerC0) / (y.state s₀).P ν := by
      rw [lt_div_iff₀ hP0]; linarith only [h1]
    linarith only [h2]
  have hFT0_diff : Differentiable ℝ (F (y.τ s₀)) ∧ Differentiable ℝ (T (y.τ s₀)) := by
    have hτm := hctx.τ_mem s₀ hs0_ext
    rcases hτm.1.eq_or_lt with h0 | hpos
    · have hFeq : F (y.τ s₀) = F₀ := funext fun X => by rw [← h0]; exact hctx.sol.initial_F X
      have hTeq : T (y.τ s₀) = T₀ := funext fun X => by rw [← h0]; exact hctx.sol.initial_T X
      rw [hFeq, hTeq]; exact ⟨hF₀.differentiable one_ne_zero, hT₀.differentiable one_ne_zero⟩
    · exact ⟨(hctx.sol.contDiffSpace_F (y.τ s₀) ⟨hpos, hτm.2⟩).differentiable (by simp),
        (hctx.sol.contDiffSpace_T (y.τ s₀) ⟨hpos, hτm.2⟩).differentiable (by simp)⟩
  have hS0 := hS₄ (y.β s₀) hβ4_le ν ⟨hν1, hν2.le⟩
  have hW0_diff : ∀ x > 0, DifferentiableAt ℝ (profW ν (y.β s₀)) x := fun x _ =>
    (steady_even hS0 (by linarith only [hν1]) x).2.2.1.differentiableAt
  have htv' : ∀ s ∈ Icc s₀ s₀, ∀ x ∈ Icc (cutPoint C.Kh ((y'.state s).P ν)) (4 * (y'.state s).Xi ρ C.R),
      -(1 * (Nδ'.eval ((y'.state s).a ν) * deltaScale M₀ ρ ((y'.state s).a ν) (y'.β s)) *
        √(x / cutPoint C.Kh ((y'.state s).P ν))) ≤ (y'.state s).rawZv ν ρ T x ∧
      (y'.state s).rawZv ν ρ T x ≤
        Nδ'.eval ((y'.state s).a ν) * deltaScale M₀ ρ ((y'.state s).a ν) (y'.β s) *
          (2 - √(cutPoint C.Kh ((y'.state s).P ν) / x)) := by
    intro s hs x hx
    have hse : s = s₀ := le_antisymm hs.2 hs.1
    rw [hse, hst0] at hx ⊢; rw [hy'β s₀]
    obtain ⟨_, _, hlo, hhi⟩ := hhot x hx
    have h2sub : 0 ≤ 2 - √(cutPoint C.Kh ((y.state s₀).P ν) / x) := by
      have : √(cutPoint C.Kh ((y.state s₀).P ν) / x) ≤ 1 := by
        rw [Real.sqrt_le_one]; exact (div_le_one (lt_of_lt_of_le hbh0_pos hx.1)).mpr hx.1
      linarith only [this]
    exact ⟨by have h1 := mul_le_mul_of_nonneg_right hNnδ (Real.sqrt_nonneg (x / cutPoint C.Kh ((y.state s₀).P ν))); linarith only [hlo, h1],
      hhi.trans (mul_le_mul_of_nonneg_right hδle h2sub)⟩
  have hfv' : ∀ s ∈ Icc s₀ s₀, ∀ x ∈ Icc (cutPoint C.Kh ((y'.state s).P ν)) (4 * (y'.state s).Xi ρ C.R),
      0 ≤ (y'.state s).fullFuel ν ρ F x ∧
      (y'.state s).fullFuel ν ρ F x ≤
        1 * (y'.state s).a ν *
          (Nδ'.eval ((y'.state s).a ν) * deltaScale M₀ ρ ((y'.state s).a ν) (y'.β s)) ^ 2 *
          (y'.state s).P ν ^ (-C.Jf) /
          (profEvalE ν (y'.β s) x * Real.exp (lawQB ρ ((y'.state s).B ρ) ((y'.state s).yh ν x))) *
          √(cutPoint C.Kh ((y'.state s).P ν) / x) := by
    intro s hs x hx
    have hse : s = s₀ := le_antisymm hs.2 hs.1
    rw [hse, hst0] at hx ⊢; rw [hy'β s₀]
    obtain ⟨h0, hup, _, _⟩ := hhot x hx
    have hsq : (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) ^ 2 ≤
        (Nδ'.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nδ.eval_nonneg ha0) hΔ0) hδle 2
    have hE0_nn : 0 ≤ (profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ ((y.state s₀).B ρ) ((y.state s₀).yh ν x)))⁻¹ := by
      unfold profEvalE; positivity
    refine ⟨h0, hup.trans ?_⟩
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by linarith only [ha0]))
        (Real.rpow_nonneg hP0.le (-C.Jf))) hE0_nn)
      (Real.sqrt_nonneg (cutPoint C.Kh ((y.state s₀).P ν) / x))
  have hhin1' : ∀ x ∈ Ioo (cutPoint C.Kh ((y'.state s₀).P ν)) (cutPoint C.Kh ((y'.state s₀).P ν) + 3 / (y'.state s₀).a ν),
      DifferentiableAt ℝ ((y'.state s₀).rawZv ν ρ T) x ∧
      |deriv ((y'.state s₀).rawZv ν ρ T) x| ≤
        Ngi.eval ((y'.state s₀).a ν) * (y'.state s₀).P ν *
          (Nδ'.eval ((y'.state s₀).a ν) * deltaScale M₀ ρ ((y'.state s₀).a ν) (y'.β s₀)) := by
    intro x hx; rw [hst0] at hx ⊢; rw [hy'β s₀]
    exact ⟨(((((hFT0_diff.2 _).comp x ((differentiableAt_id).const_mul _)).sub_const _).const_mul _).sub
        (hW0_diff x (lt_trans hbh0_pos hx.1))).add_const _,
      (hinit.1 x hx).trans (mul_le_mul_of_nonneg_left hδle (mul_nonneg (Ngi.eval_nonneg ha0) hP0.le))⟩
  have hhin2' : ∀ x ∈ Ioo (cutPoint C.Kh ((y'.state s₀).P ν) + 1 / (y'.state s₀).a ν) (4 * (y'.state s₀).Xi ρ C.R),
      DifferentiableAt ℝ ((y'.state s₀).rawZv ν ρ T) x ∧
      |deriv ((y'.state s₀).rawZv ν ρ T) x| ≤
        Ngi.eval ((y'.state s₀).a ν) *
          (Nδ'.eval ((y'.state s₀).a ν) * deltaScale M₀ ρ ((y'.state s₀).a ν) (y'.β s₀)) *
          (1 + x) ^ (3 / 2 : ℝ) := by
    intro x hx; rw [hst0] at hx ⊢; rw [hy'β s₀]
    have hx_pos : 0 < x := by
      have : 0 < 1 / (y.state s₀).a ν := div_pos one_pos (by linarith only [ha50])
      linarith only [hbh0_pos, this, hx.1]
    exact ⟨(((((hFT0_diff.2 _).comp x ((differentiableAt_id).const_mul _)).sub_const _).const_mul _).sub
        (hW0_diff x hx_pos)).add_const _,
      (hinit.2.1 x hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hδle (Ngi.eval_nonneg ha0)) (Real.rpow_nonneg (by linarith only [hx_pos]) _))⟩
  have hfin' : ∀ x ∈ Ioo (cutPoint C.Kh ((y'.state s₀).P ν)) (4 * (y'.state s₀).Xi ρ C.R),
      DifferentiableAt ℝ ((y'.state s₀).fullFuel ν ρ F) x ∧
      |deriv ((y'.state s₀).fullFuel ν ρ F) x| ≤
        Ngi.eval ((y'.state s₀).a ν) * ((y'.state s₀).P ν + (y'.state s₀).a ν * x) *
          (1 * (y'.state s₀).a ν *
            (Nδ'.eval ((y'.state s₀).a ν) * deltaScale M₀ ρ ((y'.state s₀).a ν) (y'.β s₀)) ^ 2 *
            (y'.state s₀).P ν ^ (-C.Jf) /
            (profEvalE ν (y'.β s₀) x * Real.exp (lawQB ρ ((y'.state s₀).B ρ) ((y'.state s₀).yh ν x))) *
            √(cutPoint C.Kh ((y'.state s₀).P ν) / x)) := by
    intro x hx; rw [hst0] at hx ⊢; rw [hy'β s₀]
    have hx_pos : 0 < x := lt_trans hbh0_pos hx.1
    have hsq : (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) ^ 2 ≤
        (Nδ'.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nδ.eval_nonneg ha0) hΔ0) hδle 2
    have hE0_nn : 0 ≤ (profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ ((y.state s₀).B ρ) ((y.state s₀).yh ν x)))⁻¹ := by
      unfold profEvalE; positivity
    refine ⟨((hFT0_diff.1 _).comp x ((differentiableAt_id).const_mul _)).const_mul _, (hinit.2.2 x hx).trans ?_⟩
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by linarith only [ha0]))
        (Real.rpow_nonneg hP0.le (-C.Jf))) hE0_nn)
        (Real.sqrt_nonneg (cutPoint C.Kh ((y.state s₀).P ν) / x)))
      (mul_nonneg (Ngi.eval_nonneg ha0) (by linarith only [hP0, mul_nonneg ha0 hx_pos.le]))
  have hprep_out := hprep F₀ T₀ F T τmax y' s₀ s₀ le_rfl (by rw [hy'β]; exact hβ1_le) hctx' hG' htv' hfv' hhin1' hhin2' hfin'
  have henv_out := henv F₀ T₀ F T τmax y' s₀ s₀ le_rfl (by rw [hy'β]; exact hβ2_le) hctx' hG' htv' hfv' hhin1' hhin2' hfin'
  have hU0 : y.cutResU' ν ρ χ F T (Icc s₀ s_ext) s₀ = DynCold.cutResPaperU ν ρ χ F T y' s₀ :=
    funext (extendH_cutResU_eq hctx hs0_ext)
  have hV0 : y.cutResV' ν ρ χ F T (Icc s₀ s_ext) s₀ = DynCold.cutResPaperV ν ρ χ F T y' s₀ :=
    funext (extendH_cutResV_eq hctx hs0_ext)
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have hse : s = s₀ := le_antisymm hs.2 hs.1
    rw [hse, hU0, hV0]
    have hout := (hprep_out s₀ (left_mem_Icc.mpr le_rfl)).2.2.2.2.2
    simpa only [hst0, hy'β s₀] using hout
  · have hse : s = s₀ := le_antisymm hs.2 hs.1
    rw [hse, hU0, hV0]
    obtain ⟨_, _, hzero, hΞ4, htail, _⟩ := hprep_out s₀ (left_mem_Icc.mpr le_rfl)
    rw [hst0] at hzero hΞ4 htail
    constructor
    · refine ⟨⟨0, fun x hx => ?_⟩, ⟨(y.state s₀).P ν ^ (-C.H - C.H) / 2, fun x hx => ?_⟩⟩
      · obtain ⟨hz1, hz2⟩ := hzero x hx.1 (lt_of_le_of_lt hx.2 (by linarith only [hΞ4]))
        rw [hz1, hz2, abs_zero, add_zero]
      · have hx0 : 0 ≤ x := by
          have hlogP : 0 ≤ Real.log ((y.state s₀).P ν) := Real.log_nonneg hP1
          have hc0 : |innerC0| < (y.state s₀).P ν := by
            have hPβ : y.β s₀ ≤ (y.state s₀).P ν := hCF0.hPβ; linarith only [hPβ, hβc0_le]
          have h1 : -(y.state s₀).P ν < C.Kin * Real.log ((y.state s₀).P ν) - innerC0 := by
            have := mul_nonneg hKin_nn hlogP; linarith only [this, hc0, le_abs_self innerC0]
          have h2 : -1 < (C.Kin * Real.log ((y.state s₀).P ν) - innerC0) / (y.state s₀).P ν := by
            rw [lt_div_iff₀ hP0]; linarith only [h1]
          unfold cutPoint at hx; linarith only [h2, hx]
        have hPH : 0 < (y.state s₀).P ν ^ C.H := Real.rpow_pos_of_pos hP0 _
        have h1 : (1 + x) ^ (-C.Jsp) * |DynCold.cutResPaperU ν ρ χ F T y' s₀ x| ≤
            ((y.state s₀).P ν ^ (-C.H) / 2) / (y.state s₀).P ν ^ C.H :=
          (le_div_iff₀' hPH).mpr (htail x hx0)
        refine h1.trans (le_of_eq ?_)
        rw [div_div, mul_comm 2, ← div_div, ← Real.rpow_sub hP0]
    · intro x hx0
      have he := henv_out s₀ (left_mem_Icc.mpr le_rfl) x hx0
      rw [hst0] at he
      have hP2_le_P4 : (y.state s₀).P ν ^ 2 ≤ (y.state s₀).P ν ^ 4 := pow_le_pow_right₀ hP1 (by norm_num)
      exact he.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hP2_le_P4 (Ncut₀.eval_nonneg ha0)) (by positivity))

/-! ### 4. Degenerate `s₀ = s₁` initial-slice `(T1)`, `|W|`, and `(T9)` at `s₀` -/

/-- Differentiability of `S.chiU i` and `S.chiV i` on `x > 0` for any `ProfileFamily`. -/
lemma chi_diff_pos {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {β : ℝ} (hβm : βmin ≤ β)
    (hSteady : SteadyProfile (refA ν β) (refMu ν β) ν
      (asmF canonK canonK' β ν (mZero canonK canonK' β ν)) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW canonK canonK' β ν (mZero canonK canonK' β ν)) (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)))
    (i : ModeIdx) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ ((PF.five β hβm).chiU i) x ∧
    DifferentiableAt ℝ ((PF.five β hβm).chiV i) x := by
  have hν0 : 0 < ν := by linarith only [PF.hν1]
  set D := PF.coupled β hβm
  set S := PF.five β hβm
  obtain ⟨hdU, _, hdV, _, _, _⟩ := Dyn.VI.refFa_linOpPt_eq hν0 hSteady x
  have hmem := Submodule.mem_prod.mp (S.phi i).2
  let w1 : ouDomain D.ha := ⟨((S.phi i : H2Space (refA ν β))).1, hmem.1⟩
  let w2 : ouDomain D.ha := ⟨((S.phi i : H2Space (refA ν β))).2, hmem.2⟩
  have hd_p1 : DifferentiableAt ℝ (S.phiU i) x := by
    have h1 : HasDerivAt (fun t => (ouRep D.ha w1 t).re) (ouRepD D.ha w1 x).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((ouRep_domain D.ha w1).2.2.1 x hx)
    have hev : S.phiU i =ᶠ[𝓝 x] fun t => (ouRep D.ha w1 t).re :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht => by unfold FiveModeData.phiU; rw [abs_of_pos ht]
    exact (h1.congr_of_eventuallyEq hev).differentiableAt
  have hd_p2 : DifferentiableAt ℝ (S.phiV i) x := by
    have h1 : HasDerivAt (fun t => (ouRep D.ha w2 t).re) (ouRepD D.ha w2 x).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((ouRep_domain D.ha w2).2.2.1 x hx)
    have hev : S.phiV i =ᶠ[𝓝 x] fun t => (ouRep D.ha w2 t).re :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht => by unfold FiveModeData.phiV; rw [abs_of_pos ht]
    exact (h1.congr_of_eventuallyEq hev).differentiableAt
  exact ⟨hd_p1.sub (hdU.differentiableAt.const_mul _), hd_p2.sub (hdV.differentiableAt.const_mul _)⟩


end ThermoBlowup.Dyn.Final.C
