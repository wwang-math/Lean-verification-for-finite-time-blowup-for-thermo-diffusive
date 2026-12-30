/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track F (File 3): Lemma `rc9:negl` (F1, N18, S7)

Proves all F1 deliverables for `Φ : FinalData ν wPin`:
1. `mode_prep_bound`: sharp Pieces A/S/T bounds for `c * (λ_* - 𝒜_β) φ_i^{(β₀)}`.
2. `negl_core_of_cutsK2`: combined S7 `IsNegligible'` and `NeglInputs` operator bounds for
   both `u₀ = V_base - ϱ` and `Q u₀` at every later profile `β ≥ β₀` and every `λ_* ∈ [a/2, 3a]`.
3. **Headline theorems**:
   - `neglInputs_of_cutsK2 : CutsK2 Φ.PF C → Dyn.VIIC.Need.NeglInputs Φ.PF ρ C χ`
   - `neglInputs_final`: cut-order wrapper (`K₀(Φ, H, H₀) ≤ C.Kf`) via `FinS1c.cutsK2_final`
   - `rc9_negl_final : rc9_negl_final_statement Φ.PF ρ C χ` (SEAMS S7 `IsNegligible'`, 100% unconditional)
   - `rc9_negl_proved : rc9_negl_statement' Φ.PF ρ C χ` (1-line via `rc9_negl_final_imp`)
   - `rc9_negl_of_cols_proved`: compatibility confirmation via `DynVIIC5.rc9_negl_of_cols`.
-/
import ThermoBlowup.FinF3b
import ThermoBlowup.DynVIIC5
import ThermoBlowup.FinS1c

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.F

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.PF ThermoBlowup.Dyn.V
open ThermoBlowup.Dyn.Final.S
open ThermoBlowup.Modes
open ThermoBlowup.CentralCol
open ThermoBlowup.FrameCol
open ThermoBlowup.FastCol

/-! ### 1. Central-mode prepared-norm piece bound `mode_prep_bound` -/

/-- Uniform contribution of `c * artResPt S lamStar (S₀.phiU i) (S₀.phiV i)` to Pieces A, S, T. -/
lemma mode_prep_bound {ν β₀ β : ℝ} {wPin : ℝ → ℝ}
    {D₀ : ProfileCoupledData ν β₀ (refA ν β₀)} (S₀ : FiveModeData ν β₀ (refA ν β₀) wPin D₀)
    {D : ProfileCoupledData ν β (refA ν β)} (S : FiveModeData ν β (refA ν β) wPin D)
    (C : CutsData) {P₀ P NcV c lamStar : ℝ}
    (hP₀1 : 1 ≤ P₀) (hP1 : 1 ≤ P) (hP_mono : P₀ ≤ P) (ha1 : 1 ≤ refA ν β)
    (hNcV : 0 ≤ NcV) (hKout_nn : 0 ≤ cutPoint C.Kout P)
    (hPM : ProfileModesC1Poly S)
    {i : ModeIdx} (hphiU : PolyC3Neumann (S₀.phiU i)) (hphiV : PolyC3Neumann (S₀.phiV i))
    (hc : |c| * (384 * (1 + √(gaussMoment 2)) * (NcV + 1)) ≤ P₀ * P₀ ^ (-(C.H0 + C.H + 7)))
    (hpt : ∀ x ≥ 0,
      |artResPtU S lamStar (S₀.phiU i) (S₀.phiV i) x| +
      |artResPtV S lamStar (S₀.phiU i) (S₀.phiV i) x| ≤ NcV * P ^ 4 * (1 + x) ^ 2) :
    let giU := artResPtU S lamStar (S₀.phiU i) (S₀.phiV i)
    let giV := artResPtV S lamStar (S₀.phiU i) (S₀.phiV i)
    |c| * x2Norm (refA ν β) giU giV ≤ (1 / 24) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) / √P ∧
    (∀ x ∈ Icc (0 : ℝ) 3, |c| * (|giU x| + |giV x|) ≤ (1 / 24) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4))) ∧
    (∀ x ≥ cutPoint C.Kout P, |c| * ((1 + x) ^ (-C.Jsp) * |giU x|) ≤
      (1 / 24) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) / P ^ C.H) := by
  let a := refA ν β
  have hP₀0 : 0 < P₀ := by linarith only [hP₀1]
  have hP0 : 0 < P := by linarith only [hP1]
  set r_c : ℝ := C.H0 + C.H + 7
  set I2 : ℝ := gaussMoment 2
  have hPP₀ : 1 ≤ P / P₀ := (one_le_div hP₀0).mpr hP_mono
  have hP_split : ∀ γ : ℝ, 0 ≤ γ → γ ≤ C.H + 4 →
      P ^ γ = P₀ ^ γ * (P / P₀) ^ γ ∧ (P / P₀) ^ γ ≤ (P / P₀) ^ (C.H + 4) := fun γ _ hγhi =>
    ⟨by rw [Real.div_rpow hP0.le hP₀0.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hP₀0 γ).ne'],
     Real.rpow_le_rpow_of_exponent_le hPP₀ hγhi⟩
  let giU := artResPtU S lamStar (S₀.phiU i) (S₀.phiV i)
  let giV := artResPtV S lamStar (S₀.phiU i) (S₀.phiV i)
  have hgiU_cont : Continuous giU := by
    unfold giU artResPtU linOpPtU
    exact (((contDiff_const.mul (hphiU.contDiff.of_le (by norm_num))).sub
      ((((contDiff_const.mul hphiU.contDiff_deriv2).sub
        ((contDiff_const.mul contDiff_id).mul hphiU.contDiff1)).add
        (contDiff_const.mul (hphiU.contDiff.of_le (by norm_num)))).sub
        (hPM.hE_cd.mul ((hphiU.contDiff.of_le (by norm_num)).add
          (hPM.hf_cd.mul (hphiV.contDiff.of_le (by norm_num))))))).add
      (contDiff_const.mul (hPM.hphi_cd .weak (by simp [centralModes])).1)).add
      (contDiff_const.mul (hPM.hphi_cd .amp (by simp [centralModes])).1) |>.continuous
  have hgiV_cont : Continuous giV := by
    unfold giV artResPtV linOpPtV
    exact (((contDiff_const.mul (hphiV.contDiff.of_le (by norm_num))).sub
      (((hphiV.contDiff_deriv2).sub
        ((contDiff_const.mul contDiff_id).mul hphiV.contDiff1)).add
        ((contDiff_const.mul hPM.hE_cd).mul ((hphiU.contDiff.of_le (by norm_num)).add
          (hPM.hf_cd.mul (hphiV.contDiff.of_le (by norm_num))))))).add
      (contDiff_const.mul (hPM.hphi_cd .weak (by simp [centralModes])).2)).add
      (contDiff_const.mul (hPM.hphi_cd .amp (by simp [centralModes])).2) |>.continuous
  have hc_Nc_I2 : |c| * NcV * √I2 ≤ (1 / 24) * (P₀ * P₀ ^ (-r_c)) := by
    have h1 : 24 * (NcV * √I2) ≤ 384 * (1 + √I2) * (NcV + 1) := by
      have := Real.sqrt_nonneg I2; nlinarith only [hNcV, this]
    have h2 : 24 * (|c| * NcV * √I2) ≤ |c| * (384 * (1 + √I2) * (NcV + 1)) := by
      have := mul_le_mul_of_nonneg_left h1 (abs_nonneg c); linarith only [this]
    linarith only [h2, hc]
  have hc_Nc_16 : |c| * NcV * 16 ≤ (1 / 24) * (P₀ * P₀ ^ (-r_c)) := by
    have h1 : 24 * (NcV * 16) ≤ 384 * (1 + √I2) * (NcV + 1) := by
      have := Real.sqrt_nonneg I2; nlinarith only [hNcV, this]
    have h2 : 24 * (|c| * NcV * 16) ≤ |c| * (384 * (1 + √I2) * (NcV + 1)) := by
      have := mul_le_mul_of_nonneg_left h1 (abs_nonneg c); linarith only [this]
    linarith only [h2, hc]
  have hc_Nc : |c| * NcV ≤ (1 / 24) * (P₀ * P₀ ^ (-r_c)) := by
    have h1 : 24 * NcV ≤ 384 * (1 + √I2) * (NcV + 1) := by
      have := Real.sqrt_nonneg I2; nlinarith only [hNcV, this]
    have h2 : 24 * (|c| * NcV) ≤ |c| * (384 * (1 + √I2) * (NcV + 1)) := by
      have := mul_le_mul_of_nonneg_left h1 (abs_nonneg c); linarith only [this]
    linarith only [h2, hc]
  refine ⟨?_, ?_, ?_⟩
  · -- Piece A
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hP0)]
    have hx2_i := x2Norm_tail_poly_le (a := a) (X₀ := 0) (M := NcV * P ^ 4) 2 ha1 le_rfl
      (by positivity) hgiU_cont.continuousOn hgiV_cont.continuousOn
      (fun x hx => by exfalso; linarith only [hx.1, hx.2]) hpt
    have hgw0 : gw a 0 = 1 := by unfold gw; simp
    rw [hgw0, Real.sqrt_one, mul_one, add_zero, one_pow, mul_one] at hx2_i
    have hP45_eq : P ^ 4 * √P = P₀ ^ (9 / 2 : ℝ) * (P / P₀) ^ (9 / 2 : ℝ) := by
      rw [← Real.rpow_natCast P 4, Real.sqrt_eq_rpow, ← Real.rpow_add hP0]
      convert (hP_split (9 / 2) (by norm_num) (by linarith only [C.hH])).1 using 2; norm_num
    have hP45_rat : (P / P₀) ^ (9 / 2 : ℝ) ≤ (P / P₀) ^ (C.H + 4) :=
      (hP_split (9 / 2) (by norm_num) (by linarith only [C.hH])).2
    have hP_exp : P₀ * P₀ ^ (-r_c) * P₀ ^ (9 / 2 : ℝ) ≤ P₀ ^ (-C.H0) := by
      have h1r : P₀ * P₀ ^ (-r_c) = P₀ ^ (1 + (-r_c)) := by rw [Real.rpow_add hP₀0, Real.rpow_one]
      rw [h1r, ← Real.rpow_add hP₀0]
      exact Real.rpow_le_rpow_of_exponent_le hP₀1 (by dsimp only [r_c]; linarith only [C.hH])
    calc |c| * x2Norm a giU giV * √P
        ≤ |c| * (NcV * P ^ 4 * √I2) * √P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2_i (abs_nonneg c)) (Real.sqrt_nonneg P)
      _ = (|c| * NcV * √I2) * (P ^ 4 * √P) := by ring
      _ = (|c| * NcV * √I2) * P₀ ^ (9 / 2 : ℝ) * (P / P₀) ^ (9 / 2 : ℝ) := by rw [hP45_eq]; ring
      _ ≤ ((1 / 24) * (P₀ * P₀ ^ (-r_c))) * P₀ ^ (9 / 2 : ℝ) * (P / P₀) ^ (C.H + 4) := by gcongr
      _ = (1 / 24) * (P₀ * P₀ ^ (-r_c) * P₀ ^ (9 / 2 : ℝ)) * (P / P₀) ^ (C.H + 4) := by ring
      _ ≤ (1 / 24) * P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4) := by gcongr
      _ = (1 / 24) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by ring
  · -- Piece S
    intro x hx
    have h1x2 : (1 + x) ^ 2 ≤ 16 := by
      have : 1 + x ≤ 4 := by linarith only [hx.2]
      calc (1 + x) ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (by linarith only [hx.1]) this 2
        _ = 16 := by norm_num
    have hP4_eq : P ^ 4 = P₀ ^ (4 : ℝ) * (P / P₀) ^ (4 : ℝ) := by
      rw [← Real.rpow_natCast P 4]; exact (hP_split 4 (by norm_num) (by linarith only [C.hH])).1
    have hP4_rat : (P / P₀) ^ (4 : ℝ) ≤ (P / P₀) ^ (C.H + 4) :=
      (hP_split 4 (by norm_num) (by linarith only [C.hH])).2
    have hP_exp : P₀ * P₀ ^ (-r_c) * P₀ ^ (4 : ℝ) ≤ P₀ ^ (-C.H0) := by
      have h1r : P₀ * P₀ ^ (-r_c) = P₀ ^ (1 + (-r_c)) := by rw [Real.rpow_add hP₀0, Real.rpow_one]
      rw [h1r, ← Real.rpow_add hP₀0]
      exact Real.rpow_le_rpow_of_exponent_le hP₀1 (by dsimp only [r_c]; linarith only [C.hH])
    calc |c| * (|giU x| + |giV x|)
        ≤ |c| * (NcV * P ^ 4 * (1 + x) ^ 2) := mul_le_mul_of_nonneg_left (hpt x hx.1) (abs_nonneg c)
      _ ≤ |c| * (NcV * P ^ 4 * 16) := by gcongr
      _ = (|c| * NcV * 16) * P₀ ^ (4 : ℝ) * (P / P₀) ^ (4 : ℝ) := by rw [hP4_eq]; ring
      _ ≤ ((1 / 24) * (P₀ * P₀ ^ (-r_c))) * P₀ ^ (4 : ℝ) * (P / P₀) ^ (C.H + 4) := by gcongr
      _ = (1 / 24) * (P₀ * P₀ ^ (-r_c) * P₀ ^ (4 : ℝ)) * (P / P₀) ^ (C.H + 4) := by ring
      _ ≤ (1 / 24) * P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4) := by gcongr
      _ = (1 / 24) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by ring
  · -- Piece T
    intro x hx
    have hx0 : 0 ≤ x := hKout_nn.trans hx
    have h1x_pos : 0 < 1 + x := by linarith only [hx0]
    have hJ2 : (1 + x) ^ (-C.Jsp) * (1 + x) ^ 2 ≤ 1 := by
      rw [← Real.rpow_natCast (1 + x) 2, ← Real.rpow_add h1x_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hx0]) (by norm_num; linarith only [C.hJsp])
    have hgi_J : (1 + x) ^ (-C.Jsp) * |giU x| ≤ NcV * P ^ 4 := by
      have hu : |giU x| ≤ NcV * P ^ 4 * (1 + x) ^ 2 := by
        linarith only [hpt x hx0, abs_nonneg (giV x)]
      calc (1 + x) ^ (-C.Jsp) * |giU x|
          ≤ (1 + x) ^ (-C.Jsp) * (NcV * P ^ 4 * (1 + x) ^ 2) :=
            mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg h1x_pos.le _)
        _ = (NcV * P ^ 4) * ((1 + x) ^ (-C.Jsp) * (1 + x) ^ 2) := by ring
        _ ≤ (NcV * P ^ 4) * 1 := mul_le_mul_of_nonneg_left hJ2 (by positivity)
        _ = NcV * P ^ 4 := mul_one _
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hP0 C.H)]
    have hPH4_eq : P ^ 4 * P ^ C.H = P₀ ^ (C.H + 4) * (P / P₀) ^ (C.H + 4) := by
      rw [← Real.rpow_natCast P 4, ← Real.rpow_add hP0]; push_cast; rw [add_comm (4 : ℝ) C.H]
      exact (hP_split (C.H + 4) (by linarith only [C.hH]) le_rfl).1
    have hP_exp : P₀ * P₀ ^ (-r_c) * P₀ ^ (C.H + 4) ≤ P₀ ^ (-C.H0) := by
      have h1r : P₀ * P₀ ^ (-r_c) = P₀ ^ (1 + (-r_c)) := by rw [Real.rpow_add hP₀0, Real.rpow_one]
      rw [h1r, ← Real.rpow_add hP₀0]
      exact Real.rpow_le_rpow_of_exponent_le hP₀1 (by dsimp only [r_c]; linarith)
    calc |c| * ((1 + x) ^ (-C.Jsp) * |giU x|) * P ^ C.H
        ≤ |c| * (NcV * P ^ 4) * P ^ C.H :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgi_J (abs_nonneg c)) (Real.rpow_nonneg hP0.le C.H)
      _ = (|c| * NcV) * (P ^ 4 * P ^ C.H) := by ring
      _ = (|c| * NcV) * P₀ ^ (C.H + 4) * (P / P₀) ^ (C.H + 4) := by rw [hPH4_eq]; ring
      _ ≤ ((1 / 24) * (P₀ * P₀ ^ (-r_c))) * P₀ ^ (C.H + 4) * (P / P₀) ^ (C.H + 4) := by gcongr
      _ = (1 / 24) * (P₀ * P₀ ^ (-r_c) * P₀ ^ (C.H + 4)) * (P / P₀) ^ (C.H + 4) := by ring
      _ ≤ (1 / 24) * P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4) := by gcongr
      _ = (1 / 24) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by ring

/-! ### 2. Combined `u₀` and `Q u₀` core theorem `negl_core_of_cutsK2` -/

set_option maxHeartbeats 800000 in
/-- Core operator, `x2Norm`, `pinFnAt`, and S7 `IsNegligible'` bounds for `u₀ = V_base - ϱ`
and `Q u₀` at every later profile `β ≥ β₀` and every `λ_* ∈ [a/2, 3a]`. -/
theorem negl_core_of_cutsK2 {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹) (C : CutsData) (hK2 : CutsK2 Φ.PF C)
    {χ : ℝ → ℝ} (hχ : IsPhysCutoff C.R χ)
    (M₀ Pf Pamp : PosPoly) (hPf : 1 ≤ Pf.coeff 0) (hPamp : 1 ≤ Pamp.coeff 0) :
    ∃ βop : ℝ, Φ.β₁ ≤ βop ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : Φ.β₁ ≤ β₀),
        βop ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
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
          let Qu0u := fun x => u0u x - S₀.psiFn .weak u0u u0v * S₀.phiU .weak x -
            S₀.psiFn .amp u0u u0v * S₀.phiU .amp x
          let Qu0v := fun x => u0v x - S₀.psiFn .weak u0u u0v * S₀.phiV .weak x -
            S₀.psiFn .amp u0u u0v * S₀.phiV .amp x
          ContDiff ℝ 2 u0u ∧ ContDiff ℝ 2 u0v ∧
          ContDiff ℝ 2 Qu0u ∧ ContDiff ℝ 2 Qu0v ∧
          (∀ i ∈ centralModes, |S₀.psiFn i u0u u0v| ≤ P₀ ^ 2 * x2Norm a₀ u0u u0v) ∧
          ∀ β (hβ : Φ.β₁ ≤ β), β₀ ≤ β →
            let a := refA ν β
            let P := refP ν β
            let D := Φ.PF.coupled β hβ
            let S := Φ.PF.five β hβ
            let u0X : H2Space a := (R10.toLpOU a (fun x => (u0u x : ℂ)), R10.toLpOU a (fun x => (u0v x : ℂ)))
            let Qu0X : H2Space a := (R10.toLpOU a (fun x => (Qu0u x : ℂ)), R10.toLpOU a (fun x => (Qu0v x : ℂ)))
            MemLp (fun x => (u0u x : ℂ)) 2 (ouMeasure a) ∧
            MemLp (fun x => (u0v x : ℂ)) 2 (ouMeasure a) ∧
            MemLp (fun x => (Qu0u x : ℂ)) 2 (ouMeasure a) ∧
            MemLp (fun x => (Qu0v x : ℂ)) 2 (ouMeasure a) ∧
            (P * |pinFnAt wPin ν β u0u u0v| + √P * x2Norm a u0u u0v ≤
              (1 / 2) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4))) ∧
            (P * |pinFnAt wPin ν β Qu0u Qu0v| + √P * x2Norm a Qu0u Qu0v ≤
              (1 / 2) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4))) ∧
            (∀ i ∈ centralModes,
              P * |pinFnAt wPin ν β (S₀.phiU i) (S₀.phiV i)| +
                √P * x2Norm a (S₀.phiU i) (S₀.phiV i) ≤
                P₀ ^ 3 * (P / P₀) ^ (C.H + 4)) ∧
            pinFnAt wPin ν β Qu0u Qu0v =
              pinFnAt wPin ν β u0u u0v -
                S₀.psiFn .weak u0u u0v * pinFnAt wPin ν β (S₀.phiU .weak) (S₀.phiV .weak) -
                S₀.psiFn .amp u0u u0v * pinFnAt wPin ν β (S₀.phiU .amp) (S₀.phiV .amp) ∧
            x2Norm a Qu0u Qu0v ≤
              x2Norm a u0u u0v +
                |S₀.psiFn .weak u0u u0v| * x2Norm a (S₀.phiU .weak) (S₀.phiV .weak) +
                |S₀.psiFn .amp u0u u0v| * x2Norm a (S₀.phiU .amp) (S₀.phiV .amp) ∧
            (∃ hdom : u0X ∈ (ouDomain D.ha).prod (ouDomain D.ha),
              ∀ lamStar ∈ Icc (a / 2) (3 * a),
                let res := (lamStar : ℂ) • u0X - S.artOp ⟨u0X, hdom⟩
                let resU := fun x => (ouRep D.ha res.1 |x|).re
                let resV := fun x => (ouRep D.ha res.2 |x|).re
                Measurable resU ∧ Measurable resV ∧
                IsPrepFinite P C.Jsp C.Kout resU resV ∧
                (res.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (resU x : ℂ)) ∧
                (res.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (resV x : ℂ)) ∧
                prepFnNorm a P C.H C.Jsp C.Kout resU resV ≤
                  (1 / 2) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4))) ∧
            (∃ hdomQ : Qu0X ∈ (ouDomain D.ha).prod (ouDomain D.ha),
              ∀ lamStar ∈ Icc (a / 2) (3 * a),
                let res := (lamStar : ℂ) • Qu0X - S.artOp ⟨Qu0X, hdomQ⟩
                let resU := fun x => (ouRep D.ha res.1 |x|).re
                let resV := fun x => (ouRep D.ha res.2 |x|).re
                Measurable resU ∧ Measurable resV ∧
                IsPrepFinite P C.Jsp C.Kout resU resV ∧
                (res.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (resU x : ℂ)) ∧
                (res.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (resV x : ℂ)) ∧
                prepFnNorm a P C.H C.Jsp C.Kout resU resV ≤
                  (1 / 2) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4))) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩
  obtain ⟨Nc, β_tr, hβ_tr_min, htr⟩ := central_mode_transfer_final Φ C
  obtain ⟨β_u0, hβ_u0_min, hu0_core⟩ := u0_negl_core_of_cutsK2 Φ hρ hp C hK2 hχ M₀ Pf Pamp Nc hPf hPamp
  obtain ⟨β_mono, _, hmono⟩ := refA_refP_mono_final Φ
  obtain ⟨β_pm, _, hpm⟩ := profile_and_modes_polyC3_final Φ
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β_pl, hpin_lin⟩ := Exact.pin_linear hνI Φ.hwPin
  set βop : ℝ := max (max (max β_u0 β_tr) (max β_mono β_pm))
    (max (max β_cf (β_pl + 1)) (Real.exp (2 * |innerC0| + 4)))
  refine ⟨βop,
    hβ_u0_min.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
    fun β₀ K₀ hβ₀ hβ₀s hKm hKp α hα => ?_⟩
  have h1 := (le_max_left _ _).trans hβ₀s
  have h2 := (le_max_right _ _).trans hβ₀s
  have hβ_u0' : β_u0 ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h1
  have hβ_tr' : β_tr ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h1
  have hβ_mono' : β_mono ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans h1
  have hβ_pm0 : β_pm ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans h1
  have hβ_cf0 : β_cf ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h2
  have hβ_pl0 : β_pl + 1 ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h2
  have hβ_c0 : Real.exp (2 * |innerC0| + 4) ≤ β₀ := (le_max_right _ _).trans h2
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
  let cw := S₀.psiFn .weak u0u u0v
  let ca := S₀.psiFn .amp u0u u0v
  let Qu0u := fun x => u0u x - cw * S₀.phiU .weak x - ca * S₀.phiU .amp x
  let Qu0v := fun x => u0v x - cw * S₀.phiV .weak x - ca * S₀.phiV .amp x
  obtain ⟨hu0u_poly, hu0v_poly, hpsi0_P2, hpsi0_small, hu0_β⟩ :=
    hu0_core β₀ K₀ hβ₀ hβ_u0' hKm hKp α hα
  obtain ⟨_, _, _, hphi₀_p⟩ := hpm β₀ hβ₀ hβ_pm0
  have hQu0u_poly : PolyC3Neumann Qu0u :=
    (hu0u_poly.sub ((hphi₀_p .weak).1.const_mul cw)).sub ((hphi₀_p .amp).1.const_mul ca)
  have hQu0v_poly : PolyC3Neumann Qu0v :=
    (hu0v_poly.sub ((hphi₀_p .weak).2.const_mul cw)).sub ((hphi₀_p .amp).2.const_mul ca)
  have hCF₀ := hcf β₀ hβ_cf0 ν hνI
  have ha₀50 : (50000 : ℝ) ≤ a₀ := hCF₀.ha
  have ha₀0 : 0 < a₀ := by linarith only [ha₀50]
  have hP₀8 : (10 : ℝ) ^ 8 ≤ P₀ := hCF₀.hPb
  have hP₀1 : 1 ≤ P₀ := by linarith only [hP₀8]
  have hP₀0 : 0 < P₀ := by linarith only [hP₀1]
  have hcw_sm := hpsi0_small .weak (by simp [centralModes])
  have hca_sm := hpsi0_small .amp (by simp [centralModes])
  refine ⟨hu0u_poly.contDiff.of_le (by norm_num), hu0v_poly.contDiff.of_le (by norm_num),
    hQu0u_poly.contDiff.of_le (by norm_num), hQu0v_poly.contDiff.of_le (by norm_num),
    hpsi0_P2, fun β hβ hβ_ge => ?_⟩
  let a := refA ν β
  let P := refP ν β
  let D := Φ.PF.coupled β hβ
  let S := Φ.PF.five β hβ
  have ⟨_, hP_mono⟩ := hmono β₀ β hβ_mono' hβ_ge
  have hCF := hcf β (hβ_cf0.trans hβ_ge) ν hνI
  have ha50 : (50000 : ℝ) ≤ a := hCF.ha
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have ha0 : 0 < a := by linarith only [ha1]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP1]
  have hP_c0 : |innerC0| + 1 ≤ P := by
    have h1 : Real.exp (2 * |innerC0| + 4) ≤ β := hβ_c0.trans hβ_ge
    have h2 : 2 * |innerC0| + 4 + 1 ≤ Real.exp (2 * |innerC0| + 4) := by
      linarith only [Real.add_one_le_exp (2 * |innerC0| + 4)]
    have h3 : β ≤ P := hCF.hPβ
    linarith only [h1, h2, h3, abs_nonneg innerC0]
  have hKout_nn : 0 ≤ cutPoint C.Kout P := by
    unfold cutPoint
    have hKout_pos : 0 < C.Kout := by
      rw [C.hKout_eq]; have := C.hKin_gt_prof; have := C.hH; have := abs_nonneg innerC0; linarith
    have h1 : innerC0 / P ≤ 1 := by
      rw [div_le_one hP0]; have := le_abs_self innerC0; linarith only [this, hP_c0]
    have h2 : 0 ≤ C.Kout * Real.log P / P := by have := Real.log_nonneg hP1; positivity
    have heq : (C.Kout * Real.log P - innerC0) / P = C.Kout * Real.log P / P - innerC0 / P := by ring
    linarith only [h1, h2, heq]
  obtain ⟨hmu_u0, hmv_u0, _, hu0_px, hdom_u0, hu0_res⟩ := hu0_β β hβ hβ_ge
  have htr_β := htr β₀ β hβ₀ hβ hβ_tr' hβ_ge
  have htr_w := htr_β .weak (by simp [centralModes])
  have htr_a := htr_β .amp (by simp [centralModes])
  obtain ⟨hPM, _, _, _⟩ := hpm β hβ (hβ_pm0.trans hβ_ge)
  obtain ⟨hmu_Qu0, hmv_Qu0, hdom_Qu0, hS7_Qu0⟩ := artOp_res_pointwise_S7 S hPM hQu0u_poly hQu0v_poly
  -- Pin linearity for `Qu0`
  have hpin_Qu0_eq : pinFnAt wPin ν β Qu0u Qu0v =
      pinFnAt wPin ν β u0u u0v -
        cw * pinFnAt wPin ν β (S₀.phiU .weak) (S₀.phiV .weak) -
        ca * pinFnAt wPin ν β (S₀.phiU .amp) (S₀.phiV .amp) := by
    have hpl := (hpin_lin β (by linarith only [hβ_pl0, hβ_ge])).1
    have hc_u0 : ContinuousOn u0v (Icc (1 / 2) 2) := hu0v_poly.contDiff.continuous.continuousOn
    have hc_w : ContinuousOn (S₀.phiV .weak) (Icc (1 / 2) 2) := (hphi₀_p .weak).2.contDiff.continuous.continuousOn
    have hc_a : ContinuousOn (S₀.phiV .amp) (Icc (1 / 2) 2) := (hphi₀_p .amp).2.contDiff.continuous.continuousOn
    have h1 := hpl (-cw) u0u (S₀.phiU .weak) u0v (S₀.phiV .weak) hc_u0 hc_w
    have h2 := hpl (-ca) (fun x => u0u x + (-cw) * S₀.phiU .weak x) (S₀.phiU .amp)
      (fun x => u0v x + (-cw) * S₀.phiV .weak x) (S₀.phiV .amp)
      (hc_u0.add (continuousOn_const.mul hc_w)) hc_a
    have heqU : Qu0u = fun x => (u0u x + (-cw) * S₀.phiU .weak x) + (-ca) * S₀.phiU .amp x :=
      funext fun x => by dsimp only [Qu0u]; ring
    have heqV : Qu0v = fun x => (u0v x + (-cw) * S₀.phiV .weak x) + (-ca) * S₀.phiV .amp x :=
      funext fun x => by dsimp only [Qu0v]; ring
    rw [heqU, heqV, h2, h1]; ring
  -- `x2Norm` triangle inequality for `Qu0`
  have hx2_Qu0_le : x2Norm a Qu0u Qu0v ≤
      x2Norm a u0u u0v + |cw| * x2Norm a (S₀.phiU .weak) (S₀.phiV .weak) +
        |ca| * x2Norm a (S₀.phiU .amp) (S₀.phiV .amp) := by
    have hpw := hphi₀_p .weak
    have hpa := hphi₀_p .amp
    have hsub1 : PolyC3Neumann (fun x => u0u x - cw * S₀.phiU .weak x) := hu0u_poly.sub (hpw.1.const_mul cw)
    have hsub2 : PolyC3Neumann (fun x => u0v x - cw * S₀.phiV .weak x) := hu0v_poly.sub (hpw.2.const_mul cw)
    have hstep1 : x2Norm a (fun x => u0u x + (-cw) * S₀.phiU .weak x) (fun x => u0v x + (-cw) * S₀.phiV .weak x) ≤
        x2Norm a u0u u0v + |cw| * x2Norm a (S₀.phiU .weak) (S₀.phiV .weak) := by
      have h := x2Norm_add_le (a := a) (u₁ := u0u) (v₁ := u0v)
        (u₂ := fun x => (-cw) * S₀.phiU .weak x) (v₂ := fun x => (-cw) * S₀.phiV .weak x)
        (integrableOn_sq_gw_of_poly ha0 hu0u_poly.contDiff.continuous.continuousOn hu0v_poly.contDiff.continuous.continuousOn
          hu0u_poly.poly0 hu0v_poly.poly0)
        (integrableOn_sq_gw_of_poly ha0 (hpw.1.const_mul (-cw)).contDiff.continuous.continuousOn
          (hpw.2.const_mul (-cw)).contDiff.continuous.continuousOn (hpw.1.const_mul (-cw)).poly0 (hpw.2.const_mul (-cw)).poly0)
        (integrableOn_cross_gw_of_poly ha0 hu0u_poly.contDiff.continuous.continuousOn hu0v_poly.contDiff.continuous.continuousOn
          (hpw.1.const_mul (-cw)).contDiff.continuous.continuousOn (hpw.2.const_mul (-cw)).contDiff.continuous.continuousOn
          hu0u_poly.poly0 hu0v_poly.poly0 (hpw.1.const_mul (-cw)).poly0 (hpw.2.const_mul (-cw)).poly0)
      rw [x2Norm_const_mul, abs_neg] at h; exact h
    have hstep2 : x2Norm a Qu0u Qu0v ≤
        x2Norm a (fun x => u0u x - cw * S₀.phiU .weak x) (fun x => u0v x - cw * S₀.phiV .weak x) +
          |ca| * x2Norm a (S₀.phiU .amp) (S₀.phiV .amp) := by
      have h := x2Norm_add_le (a := a)
        (u₁ := fun x => u0u x - cw * S₀.phiU .weak x) (v₁ := fun x => u0v x - cw * S₀.phiV .weak x)
        (u₂ := fun x => (-ca) * S₀.phiU .amp x) (v₂ := fun x => (-ca) * S₀.phiV .amp x)
        (integrableOn_sq_gw_of_poly ha0 hsub1.contDiff.continuous.continuousOn hsub2.contDiff.continuous.continuousOn
          hsub1.poly0 hsub2.poly0)
        (integrableOn_sq_gw_of_poly ha0 (hpa.1.const_mul (-ca)).contDiff.continuous.continuousOn
          (hpa.2.const_mul (-ca)).contDiff.continuous.continuousOn (hpa.1.const_mul (-ca)).poly0 (hpa.2.const_mul (-ca)).poly0)
        (integrableOn_cross_gw_of_poly ha0 hsub1.contDiff.continuous.continuousOn hsub2.contDiff.continuous.continuousOn
          (hpa.1.const_mul (-ca)).contDiff.continuous.continuousOn (hpa.2.const_mul (-ca)).contDiff.continuous.continuousOn
          hsub1.poly0 hsub2.poly0 (hpa.1.const_mul (-ca)).poly0 (hpa.2.const_mul (-ca)).poly0)
      have heqU : (fun x => (u0u x - cw * S₀.phiU .weak x) + (-ca) * S₀.phiU .amp x) = Qu0u :=
        funext fun x => by dsimp only [Qu0u]; ring
      have heqV : (fun x => (u0v x - cw * S₀.phiV .weak x) + (-ca) * S₀.phiV .amp x) = Qu0v :=
        funext fun x => by dsimp only [Qu0v]; ring
      rw [heqU, heqV, x2Norm_const_mul, abs_neg] at h; exact h
    have heq1 : (fun x => u0u x - cw * S₀.phiU .weak x) = fun x => u0u x + (-cw) * S₀.phiU .weak x :=
      funext fun x => by ring
    have heq2 : (fun x => u0v x - cw * S₀.phiV .weak x) = fun x => u0v x + (-cw) * S₀.phiV .weak x :=
      funext fun x => by ring
    rw [heq1, heq2] at hstep2; linarith only [hstep1, hstep2]
  -- `Qu0` pin + `√P * x2Norm` bound
  have hQu0_px : P * |pinFnAt wPin ν β Qu0u Qu0v| + √P * x2Norm a Qu0u Qu0v ≤
      (1 / 2) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by
    have hpin_tri : |pinFnAt wPin ν β Qu0u Qu0v| ≤
        |pinFnAt wPin ν β u0u u0v| + |cw| * |pinFnAt wPin ν β (S₀.phiU .weak) (S₀.phiV .weak)| +
          |ca| * |pinFnAt wPin ν β (S₀.phiU .amp) (S₀.phiV .amp)| := by
      rw [hpin_Qu0_eq]
      have h1 := (abs_sub (pinFnAt wPin ν β u0u u0v - cw * pinFnAt wPin ν β (S₀.phiU .weak) (S₀.phiV .weak))
        (ca * pinFnAt wPin ν β (S₀.phiU .amp) (S₀.phiV .amp))).trans (add_le_add (abs_sub _ _) le_rfl)
      simp only [abs_mul] at h1; exact h1
    have hmode_px : ∀ c : ℝ,
        |c| * (384 * (1 + √(gaussMoment 2)) * (Nc.eval a₀ + 1)) ≤ P₀ * P₀ ^ (-(C.H0 + C.H + 7)) →
        |c| * (P₀ ^ 3 * (P / P₀) ^ (C.H + 4)) ≤ (1 / 8) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by
      intro c hc
      have h8 : 8 * |c| ≤ P₀ * P₀ ^ (-(C.H0 + C.H + 7)) := by
        have hfac : (8 : ℝ) ≤ 384 * (1 + √(gaussMoment 2)) * (Nc.eval a₀ + 1) := by
          have := Real.sqrt_nonneg (gaussMoment 2); have := Nc.eval_nonneg ha₀0.le
          nlinarith only [this, ‹0 ≤ √(gaussMoment 2)›]
        have := mul_le_mul_of_nonneg_left hfac (abs_nonneg c)
        linarith only [this, hc]
      have hP_exp : P₀ * P₀ ^ (-(C.H0 + C.H + 7)) * P₀ ^ 3 ≤ P₀ ^ (-C.H0) := by
        have h1r : P₀ * P₀ ^ (-(C.H0 + C.H + 7)) = P₀ ^ (1 + (-(C.H0 + C.H + 7))) := by
          rw [Real.rpow_add hP₀0, Real.rpow_one]
        rw [h1r, ← Real.rpow_natCast P₀ 3, ← Real.rpow_add hP₀0]
        exact Real.rpow_le_rpow_of_exponent_le hP₀1 (by norm_num; linarith only [C.hH])
      have hle : |c| * P₀ ^ 3 ≤ (1 / 8) * P₀ ^ (-C.H0) := by
        calc |c| * P₀ ^ 3 ≤ ((1 / 8) * (P₀ * P₀ ^ (-(C.H0 + C.H + 7)))) * P₀ ^ 3 :=
              mul_le_mul_of_nonneg_right (by linarith only [h8]) (by positivity)
          _ = (1 / 8) * (P₀ * P₀ ^ (-(C.H0 + C.H + 7)) * P₀ ^ 3) := by ring
          _ ≤ (1 / 8) * P₀ ^ (-C.H0) := mul_le_mul_of_nonneg_left hP_exp (by norm_num)
      calc |c| * (P₀ ^ 3 * (P / P₀) ^ (C.H + 4)) = (|c| * P₀ ^ 3) * (P / P₀) ^ (C.H + 4) := by ring
        _ ≤ ((1 / 8) * P₀ ^ (-C.H0)) * (P / P₀) ^ (C.H + 4) := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (1 / 8) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by ring
    have h1 := mul_le_mul_of_nonneg_left hpin_tri hP0.le
    have h2 := mul_le_mul_of_nonneg_left hx2_Qu0_le (Real.sqrt_nonneg P)
    have hcw_t := (mul_le_mul_of_nonneg_left htr_w.1 (abs_nonneg cw)).trans (hmode_px cw hcw_sm)
    have hca_t := (mul_le_mul_of_nonneg_left htr_a.1 (abs_nonneg ca)).trans (hmode_px ca hca_sm)
    linarith only [h1, h2, hu0_px, hcw_t, hca_t]
  refine ⟨hmu_u0, hmv_u0, hmu_Qu0, hmv_Qu0,
    hu0_px.trans (by linarith only [show (0 : ℝ) ≤ P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4) by positivity]),
    hQu0_px, fun i hi => (htr_β i hi).1, hpin_Qu0_eq, hx2_Qu0_le,
    ⟨hdom_u0, fun lamStar hlam =>
      let r := hu0_res lamStar hlam
      ⟨r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2⟩⟩,
    ⟨hdom_Qu0, fun lamStar hlam => ?_⟩⟩
  -- S7 `Qu0` residual
  obtain ⟨hA_u0, hS_u0, hT_u0, _⟩ := hu0_res lamStar hlam
  obtain ⟨hptU, hptV, hmeasU, hmeasV, hae1, hae2⟩ := hS7_Qu0 lamStar
  set resQU := fun x => (ouRep D.ha (((lamStar : ℂ) • (R10.toLpOU a (fun x => (Qu0u x : ℂ)),
    R10.toLpOU a (fun x => (Qu0v x : ℂ))) - S.artOp ⟨_, hdom_Qu0⟩).1) |x|).re
  set resQV := fun x => (ouRep D.ha (((lamStar : ℂ) • (R10.toLpOU a (fun x => (Qu0u x : ℂ)),
    R10.toLpOU a (fun x => (Qu0v x : ℂ))) - S.artOp ⟨_, hdom_Qu0⟩).2) |x|).re
  have hlin1 := artResPt_sub_const_mul S lamStar cw hu0u_poly hu0v_poly (hphi₀_p .weak).1 (hphi₀_p .weak).2
  have hlin2 := artResPt_sub_const_mul S lamStar ca
    (hu0u_poly.sub ((hphi₀_p .weak).1.const_mul cw)) (hu0v_poly.sub ((hphi₀_p .weak).2.const_mul cw))
    (hphi₀_p .amp).1 (hphi₀_p .amp).2
  have hQ_pt : ∀ x ≥ 0,
      resQU x = artResPtU S lamStar u0u u0v x - cw * artResPtU S lamStar (S₀.phiU .weak) (S₀.phiV .weak) x -
        ca * artResPtU S lamStar (S₀.phiU .amp) (S₀.phiV .amp) x ∧
      resQV x = artResPtV S lamStar u0u u0v x - cw * artResPtV S lamStar (S₀.phiU .weak) (S₀.phiV .weak) x -
        ca * artResPtV S lamStar (S₀.phiU .amp) (S₀.phiV .amp) x := fun x hx =>
    ⟨by rw [hptU x, abs_of_nonneg hx]; exact (hlin2.2.1 x).trans (by rw [hlin1.2.1 x]),
     by rw [hptV x, abs_of_nonneg hx]; exact (hlin2.2.2 x).trans (by rw [hlin1.2.2 x])⟩
  obtain ⟨hAw, hSw, hTw⟩ := mode_prep_bound S₀ S C hP₀1 hP1 hP_mono ha1 (Nc.eval_nonneg ha₀0.le) hKout_nn hPM
    (hphi₀_p .weak).1 (hphi₀_p .weak).2 hcw_sm (htr_w.2 lamStar hlam)
  obtain ⟨hAa, hSa, hTa⟩ := mode_prep_bound S₀ S C hP₀1 hP1 hP_mono ha1 (Nc.eval_nonneg ha₀0.le) hKout_nn hPM
    (hphi₀_p .amp).1 (hphi₀_p .amp).2 hca_sm (htr_a.2 lamStar hlam)
  have hx2_Q : x2Norm a resQU resQV ≤ (1 / 6) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) / √P := by
    let gu0 := artResPtU S lamStar u0u u0v; let gv0 := artResPtV S lamStar u0u u0v
    let gwU := artResPtU S lamStar (S₀.phiU .weak) (S₀.phiV .weak)
    let gwV := artResPtV S lamStar (S₀.phiU .weak) (S₀.phiV .weak)
    let gaU := artResPtU S lamStar (S₀.phiU .amp) (S₀.phiV .amp)
    let gaV := artResPtV S lamStar (S₀.phiU .amp) (S₀.phiV .amp)
    have heq_x2 : x2Norm a resQU resQV =
        x2Norm a (fun x => (gu0 x + (-cw) * gwU x) + (-ca) * gaU x)
          (fun x => (gv0 x + (-cw) * gwV x) + (-ca) * gaV x) := by
      unfold x2Norm; congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [(hQ_pt x (mem_Ioi.mp hx).le).1, (hQ_pt x (mem_Ioi.mp hx).le).2]; ring
    have hpg_art : ∀ {u v : ℝ → ℝ}, PolyC3Neumann u → PolyC3Neumann v →
        Continuous (artResPtU S lamStar u v) ∧ Continuous (artResPtV S lamStar u v) ∧
        (∃ C k, ∀ x ≥ 0, |artResPtU S lamStar u v x| ≤ C * (1 + x) ^ k) ∧
        (∃ C k, ∀ x ≥ 0, |artResPtV S lamStar u v x| ≤ C * (1 + x) ^ k) := by
      intro u v hu hv
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold artResPtU linOpPtU
        exact (((contDiff_const.mul (hu.contDiff.of_le (by norm_num))).sub
          ((((contDiff_const.mul hu.contDiff_deriv2).sub
            ((contDiff_const.mul contDiff_id).mul hu.contDiff1)).add
            (contDiff_const.mul (hu.contDiff.of_le (by norm_num)))).sub
            (hPM.hE_cd.mul ((hu.contDiff.of_le (by norm_num)).add
              (hPM.hf_cd.mul (hv.contDiff.of_le (by norm_num))))))).add
          (contDiff_const.mul (hPM.hphi_cd .weak (by simp [centralModes])).1)).add
          (contDiff_const.mul (hPM.hphi_cd .amp (by simp [centralModes])).1) |>.continuous
      · unfold artResPtV linOpPtV
        exact (((contDiff_const.mul (hv.contDiff.of_le (by norm_num))).sub
          (((hv.contDiff_deriv2).sub ((contDiff_const.mul contDiff_id).mul hv.contDiff1)).add
            ((contDiff_const.mul hPM.hE_cd).mul ((hu.contDiff.of_le (by norm_num)).add
              (hPM.hf_cd.mul (hv.contDiff.of_le (by norm_num))))))).add
          (contDiff_const.mul (hPM.hphi_cd .weak (by simp [centralModes])).2)).add
          (contDiff_const.mul (hPM.hphi_cd .amp (by simp [centralModes])).2) |>.continuous
      · unfold artResPtU linOpPtU
        exact poly_add (poly_add (poly_sub (poly_const_mul _ hu.poly0)
          (poly_sub (poly_add (poly_sub (poly_const_mul _ hu.poly2)
            (poly_mul (poly_const_mul _ poly_id) hu.poly1)) (poly_const_mul _ hu.poly0))
            (poly_mul hPM.hE0 (poly_add hu.poly0 (poly_mul hPM.hf0 hv.poly0)))))
          (poly_const_mul _ (hPM.hphi0 .weak (by simp [centralModes])).1))
          (poly_const_mul _ (hPM.hphi0 .amp (by simp [centralModes])).1)
      · unfold artResPtV linOpPtV
        exact poly_add (poly_add (poly_sub (poly_const_mul _ hv.poly0)
          (poly_add (poly_sub hv.poly2 (poly_mul (poly_const_mul _ poly_id) hv.poly1))
            (poly_mul (poly_const_mul _ hPM.hE0) (poly_add hu.poly0 (poly_mul hPM.hf0 hv.poly0)))))
          (poly_const_mul _ (hPM.hphi0 .weak (by simp [centralModes])).2))
          (poly_const_mul _ (hPM.hphi0 .amp (by simp [centralModes])).2)
    obtain ⟨hc_u0, hc_v0, hp_u0, hp_v0⟩ := hpg_art hu0u_poly hu0v_poly
    obtain ⟨hc_wU, hc_wV, hp_wU, hp_wV⟩ := hpg_art (hphi₀_p .weak).1 (hphi₀_p .weak).2
    obtain ⟨hc_aU, hc_aV, hp_aU, hp_aV⟩ := hpg_art (hphi₀_p .amp).1 (hphi₀_p .amp).2
    have hs1 := x2Norm_add_le (a := a) (u₁ := gu0) (v₁ := gv0)
      (u₂ := fun x => (-cw) * gwU x) (v₂ := fun x => (-cw) * gwV x)
      (integrableOn_sq_gw_of_poly ha0 hc_u0.continuousOn hc_v0.continuousOn hp_u0 hp_v0)
      (integrableOn_sq_gw_of_poly ha0 (continuous_const.mul hc_wU).continuousOn (continuous_const.mul hc_wV).continuousOn
        (poly_const_mul _ hp_wU) (poly_const_mul _ hp_wV))
      (integrableOn_cross_gw_of_poly ha0 hc_u0.continuousOn hc_v0.continuousOn
        (continuous_const.mul hc_wU).continuousOn (continuous_const.mul hc_wV).continuousOn
        hp_u0 hp_v0 (poly_const_mul _ hp_wU) (poly_const_mul _ hp_wV))
    have hs2 := x2Norm_add_le (a := a)
      (u₁ := fun x => gu0 x + (-cw) * gwU x) (v₁ := fun x => gv0 x + (-cw) * gwV x)
      (u₂ := fun x => (-ca) * gaU x) (v₂ := fun x => (-ca) * gaV x)
      (integrableOn_sq_gw_of_poly ha0 (hc_u0.add (continuous_const.mul hc_wU)).continuousOn
        (hc_v0.add (continuous_const.mul hc_wV)).continuousOn
        (poly_add hp_u0 (poly_const_mul _ hp_wU)) (poly_add hp_v0 (poly_const_mul _ hp_wV)))
      (integrableOn_sq_gw_of_poly ha0 (continuous_const.mul hc_aU).continuousOn (continuous_const.mul hc_aV).continuousOn
        (poly_const_mul _ hp_aU) (poly_const_mul _ hp_aV))
      (integrableOn_cross_gw_of_poly ha0 (hc_u0.add (continuous_const.mul hc_wU)).continuousOn
        (hc_v0.add (continuous_const.mul hc_wV)).continuousOn
        (continuous_const.mul hc_aU).continuousOn (continuous_const.mul hc_aV).continuousOn
        (poly_add hp_u0 (poly_const_mul _ hp_wU)) (poly_add hp_v0 (poly_const_mul _ hp_wV))
        (poly_const_mul _ hp_aU) (poly_const_mul _ hp_aV))
    rw [x2Norm_const_mul, abs_neg] at hs1 hs2
    rw [heq_x2]
    dsimp only [gu0, gv0, gwU, gwV, gaU, gaV] at hs1 hs2 ⊢
    rw [mul_div_assoc] at hA_u0 hAw hAa ⊢
    linarith only [hs1, hs2, hA_u0, hAw, hAa]
  have hS_Q : ∀ x ∈ Icc (0 : ℝ) 3, |resQU x| + |resQV x| ≤ (1 / 6) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hQ_pt x hx.1
    have ht1 : |resQU x| ≤ |artResPtU S lamStar u0u u0v x| +
        |cw| * |artResPtU S lamStar (S₀.phiU .weak) (S₀.phiV .weak) x| +
        |ca| * |artResPtU S lamStar (S₀.phiU .amp) (S₀.phiV .amp) x| := by
      rw [h1]
      have := (abs_sub (artResPtU S lamStar u0u u0v x - cw * artResPtU S lamStar (S₀.phiU .weak) (S₀.phiV .weak) x)
        (ca * artResPtU S lamStar (S₀.phiU .amp) (S₀.phiV .amp) x)).trans (add_le_add (abs_sub _ _) le_rfl)
      simp only [abs_mul] at this; exact this
    have ht2 : |resQV x| ≤ |artResPtV S lamStar u0u u0v x| +
        |cw| * |artResPtV S lamStar (S₀.phiU .weak) (S₀.phiV .weak) x| +
        |ca| * |artResPtV S lamStar (S₀.phiU .amp) (S₀.phiV .amp) x| := by
      rw [h2]
      have := (abs_sub (artResPtV S lamStar u0u u0v x - cw * artResPtV S lamStar (S₀.phiU .weak) (S₀.phiV .weak) x)
        (ca * artResPtV S lamStar (S₀.phiU .amp) (S₀.phiV .amp) x)).trans (add_le_add (abs_sub _ _) le_rfl)
      simp only [abs_mul] at this; exact this
    linarith only [ht1, ht2, hS_u0 x hx, hSw x hx, hSa x hx]
  have hT_Q : ∀ x ≥ cutPoint C.Kout P,
      (1 + x) ^ (-C.Jsp) * |resQU x| ≤ (1 / 6) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) / P ^ C.H := by
    intro x hx
    have hx0 : 0 ≤ x := hKout_nn.trans hx
    have ht1 : |resQU x| ≤ |artResPtU S lamStar u0u u0v x| +
        |cw| * |artResPtU S lamStar (S₀.phiU .weak) (S₀.phiV .weak) x| +
        |ca| * |artResPtU S lamStar (S₀.phiU .amp) (S₀.phiV .amp) x| := by
      rw [(hQ_pt x hx0).1]
      have := (abs_sub (artResPtU S lamStar u0u u0v x - cw * artResPtU S lamStar (S₀.phiU .weak) (S₀.phiV .weak) x)
        (ca * artResPtU S lamStar (S₀.phiU .amp) (S₀.phiV .amp) x)).trans (add_le_add (abs_sub _ _) le_rfl)
      simp only [abs_mul] at this; exact this
    have hmul := mul_le_mul_of_nonneg_left ht1 (Real.rpow_nonneg (by linarith only [hx0] : 0 ≤ 1 + x) (-C.Jsp))
    have hdist : (1 + x) ^ (-C.Jsp) *
        (|artResPtU S lamStar u0u u0v x| +
          |cw| * |artResPtU S lamStar (S₀.phiU .weak) (S₀.phiV .weak) x| +
          |ca| * |artResPtU S lamStar (S₀.phiU .amp) (S₀.phiV .amp) x|) =
        (1 + x) ^ (-C.Jsp) * |artResPtU S lamStar u0u u0v x| +
          |cw| * ((1 + x) ^ (-C.Jsp) * |artResPtU S lamStar (S₀.phiU .weak) (S₀.phiV .weak) x|) +
          |ca| * ((1 + x) ^ (-C.Jsp) * |artResPtU S lamStar (S₀.phiU .amp) (S₀.phiV .amp) x|) := by ring
    have hT0 := hT_u0 x hx; have hTw' := hTw x hx; have hTa' := hTa x hx
    rw [mul_div_assoc] at hT0 hTw' hTa' ⊢
    linarith only [hmul, hdist, hT0, hTw', hTa']
  obtain ⟨hfin, hnorm⟩ := isPrepFinite_and_prepFnNorm_le (a := a) (P := P) (H := C.H) (J := C.Jsp) (Kc := C.Kout)
    hP0.le hx2_Q hS_Q hT_Q
  have hsum_le : √P * ((1 / 6) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) / √P) +
      (1 / 6) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) +
      P ^ C.H * ((1 / 6) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) / P ^ C.H) =
      (1 / 2) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hP0).ne', mul_div_cancel₀ _ (Real.rpow_pos_of_pos hP0 C.H).ne']
    ring
  exact ⟨hmeasU, hmeasV, hfin, hae1, hae2, hnorm.trans hsum_le.le⟩

/-! ### 3. F1 Headline Theorems (`NeglInputs`, `rc9_negl_final`, `rc9_negl_proved`) -/

/-- **Track F1 headline (N18)**: `Dyn.VIIC.Need.NeglInputs Φ.PF ρ C χ` given `CutsK2 Φ.PF C`. -/
theorem neglInputs_of_cutsK2 {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (hK2 : CutsK2 Φ.PF C) :
    Dyn.VIIC.Need.NeglInputs Φ.PF ρ C χ := by
  intro hν1 hν2 hρ hp hχ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith only [hν1], hν2.le⟩
  obtain ⟨Np, ch, Cf, cf, ηh, hch, hCf, hcf, _, hProfAll⟩ := canon_profileHypH1_H9_uniform
  obtain ⟨β_mono, hβ_mono_min, hmono⟩ := refA_refP_mono_final Φ
  obtain ⟨β_e2, _, he2⟩ := eig_frame2_ge_final Φ
  obtain ⟨β_vp, _, hvp⟩ := frameVarpi_frame1_le_final Φ hρ Np
  obtain ⟨Namp, β_ap, _, hap⟩ := amp_pinCoeff_bound_final Φ
  obtain ⟨β_phi, _, hphi_sm⟩ := phi_contDiff_top_final Φ
  obtain ⟨β_chi, _, hchi_sm⟩ := chi_contDiff_top_final Φ
  obtain ⟨β_sm, hβ_sm_gt1, hsm⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨β_ann, _, hann⟩ := base_annulus_and_yh_bounds_final Φ hρ hp C
  obtain ⟨β_cf, hcf_cold⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  let Naux : PosPoly := Namp.add (PosPoly.const ((ρ : ℝ) + 70) (by positivity))
  set βmono : ℝ := max (max (max β_mono β_e2) (max β_vp β_ap))
    (max (max β_phi β_chi) (max β_sm (max β_ann β_cf)))
  refine ⟨Np, ch, Cf, cf, ηh, Naux, hch, hCf, hcf, ?_, ⟨βmono, ?_, ?_⟩, ?_⟩
  · intro Cbig
    obtain ⟨βP, hP⟩ := hProfAll Cbig
    exact ⟨max Φ.β₁ βP, le_max_left _ _, fun β hβ => hP β ((le_max_right _ _).trans hβ) ν hνI⟩
  · exact hβ_mono_min.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  · intro β₀ β hβ₀ hβ hβs hβ_ge
    have h1 := (le_max_left _ _).trans hβs
    have h2 := (le_max_right _ _).trans hβs
    have ha0 : 0 ≤ refA ν β₀ := (Φ.PF.coupled β₀ hβ₀).ha.le
    have hNamp_le : Namp.eval (refA ν β₀) ≤ Naux.eval (refA ν β₀) := by
      simp only [Naux, PosPoly.eval_add, PosPoly.eval_const]; linarith only [(Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ)]
    have hρ_le : (ρ : ℝ) + 70 ≤ Naux.eval (refA ν β₀) := by
      simp only [Naux, PosPoly.eval_add, PosPoly.eval_const]; linarith only [Namp.eval_nonneg ha0]
    have hP₀0 : 0 < refP ν β₀ := by
      have hP8 : (10 : ℝ) ^ 8 ≤ refP ν β₀ :=
        (hcf_cold β₀ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)) |>.trans h2) ν hνI).hPb
      linarith only [hP8]
    have hm := hmono β₀ β (((le_max_left _ _).trans (le_max_left _ _)).trans h1) hβ_ge
    have hprof_sm := hsm ν hνI β₀ (((le_max_left _ _).trans (le_max_right _ _)).trans h2)
    refine ⟨hm.1, hm.2,
      he2 β₀ hβ₀ (((le_max_right _ _).trans (le_max_left _ _)).trans h1),
      hvp β₀ hβ₀ (((le_max_left _ _).trans (le_max_right _ _)).trans h1),
      (hap β₀ hβ₀ (((le_max_right _ _).trans (le_max_right _ _)).trans h1)).trans
        (div_le_div_of_nonneg_right hNamp_le hP₀0.le),
      fun i _ => hphi_sm β₀ hβ₀ (((le_max_left _ _).trans (le_max_left _ _)).trans h2) i,
      fun i _ => hchi_sm β₀ hβ₀ (((le_max_right _ _).trans (le_max_left _ _)).trans h2) i,
      hprof_sm.2.1, hprof_sm.2.2,
      fun K₀ hK₀ h₀ hh₀ => ?_⟩
    obtain ⟨hXi, _, _, _, henv⟩ :=
      hann β₀ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)) |>.trans h2) K₀ hK₀ h₀ hh₀
    refine ⟨hXi, fun x hx => (henv x hx).trans ?_⟩
    have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le (by linarith only [hβ_sm_gt1]) (((le_max_left _ _).trans (le_max_right _ _)).trans h2)
    have hK₀_pos : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hK₀.1
    have hB_nn : 0 ≤ ({ β := β₀, K := K₀, h := h₀, k := 0, τ := 0 } : ChartState).B ρ + 1 := by
      unfold ChartState.B chartB
      have : 0 ≤ (β₀ / ((ρ : ℝ) * K₀)) ^ pExp ρ := by
        apply Real.rpow_nonneg; positivity
      linarith only [this]
    have hx_nn : 0 ≤ 1 + x := by linarith only [hx.1, hXi, C.hXc_pos]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ_le hB_nn) hx_nn
  · intro M₀ Pf Pamp hPf hPamp
    obtain ⟨βop, hβop_min, hcore⟩ := negl_core_of_cutsK2 Φ hρ hp C hK2 hχ M₀ Pf Pamp hPf hPamp
    refine ⟨βop, hβop_min, fun β₀ K₀ hβ₀ hβ₀s hKm hKp α hα => ?_⟩
    obtain ⟨_, _, _, _, hpsi, hβall⟩ := hcore β₀ K₀ hβ₀ hβ₀s hKm hKp α hα
    refine ⟨hpsi, fun β hβ hβ_ge => ?_⟩
    obtain ⟨_, _, _, _, _, _, htr, hpinQ, hx2Q, ⟨hdom, hres⟩, ⟨hdomQ, hresQ⟩⟩ := hβall β hβ hβ_ge
    exact ⟨⟨hdom, fun lamStar hl => (hres lamStar hl).2.2.2.2.2⟩,
      ⟨hdomQ, htr, fun lamStar hl => ⟨(hresQ lamStar hl).2.2.2.2.2, hpinQ, hx2Q⟩⟩⟩

/-- **Track F1 cut-order wrapper (N18 + N13)**: `Dyn.VIIC.Need.NeglInputs Φ.PF ρ C χ` holds
for every `C : CutsData` with `C.H = H`, `C.H0 = H0`, and `K₀(Φ, H, H₀) ≤ C.Kf`. -/
theorem neglInputs_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (H H0 : ℝ) :
    ∃ K₀ : ℝ, ∀ (C : CutsData) (χ : ℝ → ℝ),
      C.H = H → C.H0 = H0 → K₀ ≤ C.Kf → Dyn.VIIC.Need.NeglInputs Φ.PF ρ C χ := by
  obtain ⟨K₀, hK2⟩ := cutsK2_final Φ H H0
  exact ⟨K₀, fun C χ hH hH0 hKf => neglInputs_of_cutsK2 Φ ρ C χ (hK2 C hH hH0 hKf)⟩

/-- **Track F1 S7 Headline Theorem (`rc9:negl`, paper line 29745, SEAMS S7)**:
proves `rc9_negl_final_statement Φ.PF ρ C χ` (`IsNegligible'` for `u₀` and `Q u₀`)
**100% unconditionally** for every `Φ : FinalData ν wPin` (zero `rc9_*`/`uc8_*` hypotheses). -/
theorem rc9_negl_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    rc9_negl_final_statement Φ.PF ρ C χ := by
  intro _hν1 _hν2 hρ hp hK2 hχ M₀ Pf Pamp hPf hPamp
  obtain ⟨βop, hβop_min, hcore⟩ := negl_core_of_cutsK2 Φ hρ hp C hK2 hχ M₀ Pf Pamp hPf hPamp
  refine ⟨βop, hβop_min, fun β₀ K₀ hβ₀ hβ₀s hKm hKp α hα => ?_⟩
  obtain ⟨hcu, hcv, hcQu, hcQv, _, hβall⟩ := hcore β₀ K₀ hβ₀ hβ₀s hKm hKp α hα
  constructor
  · refine ⟨hcu, hcv, fun β hβ hβ_ge => ?_⟩
    obtain ⟨hmu, hmv, _, _, hpx, _, _, _, _, ⟨hdom, hres⟩, _⟩ := hβall β hβ hβ_ge
    refine ⟨hmu, hmv, hdom, fun lamStar hl => ?_⟩
    obtain ⟨hmU, hmV, hfin, hae1, hae2, hprep⟩ := hres lamStar hl
    exact ⟨hmU, hmV, hfin, hae1, hae2, by linarith only [hprep, hpx]⟩
  · refine ⟨hcQu, hcQv, fun β hβ hβ_ge => ?_⟩
    obtain ⟨_, _, hmQu, hmQv, _, hpxQ, _, _, _, _, ⟨hdomQ, hresQ⟩⟩ := hβall β hβ hβ_ge
    refine ⟨hmQu, hmQv, hdomQ, fun lamStar hl => ?_⟩
    obtain ⟨hmU, hmV, hfin, hae1, hae2, hprep⟩ := hresQ lamStar hl
    exact ⟨hmU, hmV, hfin, hae1, hae2, by linarith only [hprep, hpxQ]⟩

/-- **Track F1 Headline Theorem (`rc9:negl`, paper line 29745)**:
`rc9_negl_statement' Φ.PF ρ C χ`, deduced in one line from `rc9_negl_final` via `rc9_negl_final_imp`. -/
theorem rc9_negl_proved {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    rc9_negl_statement' Φ.PF ρ C χ :=
  rc9_negl_final_imp (rc9_negl_final Φ ρ C χ)

/-- Compatibility confirmation: `Dyn.VIIC.rc9_negl_of_cols` applied to `neglInputs_of_cutsK2`. -/
theorem rc9_negl_of_cols_proved {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hQfree : rc9_Qfree_statement' Φ.PF)
    (hFrames : rc9_frames_statement' Φ.PF)
    (hFast : rc9_fast_statement' Φ.PF)
    (hAmp : ∀ C' : CutsData, rc9_amp_statement' Φ.PF C')
    (hFastCol : uc8_fastcol_statement' Φ.PF) :
    rc9_negl_statement' Φ.PF ρ C χ := by
  intro hν1 hν2 hρ hp hK2 hχ M₀ Pf Pamp hPf hPamp
  exact Dyn.VIIC.rc9_negl_of_cols Φ.PF ρ C χ hQfree hFrames hFast hAmp hFastCol
    (neglInputs_of_cutsK2 Φ ρ C χ hK2) hν1 hν2 hρ hp hK2 hχ M₀ Pf Pamp hPf hPamp

end ThermoBlowup.Dyn.Final.F
