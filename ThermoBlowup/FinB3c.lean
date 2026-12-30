/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track B (Part 3c): B2 Headline `uc8:kappa` (`uc8_kappa_final`)

Adapts `DynVIIB3b3.uc8_kappa_of` to consume SEAMS S12 `fasttransferv4_contour_boundedM_final`
at `M₀ = C.M` (`FinB3a`), `DynVIIA2.fimiv7_pinderivative_proved`, `FinK5.frozenallv4_five_final`,
and uniform `KernelWindow wPin ε` + `hν : ν⁻¹ < 1 + ε`.
-/
import ThermoBlowup.FinB3a
import ThermoBlowup.FinStmt1
import ThermoBlowup.FinK6
import ThermoBlowup.FinK7
import ThermoBlowup.DynVIIB3b3
import ThermoBlowup.DynVIIA2

open Real Set Filter Topology MeasureTheory Complex Metric
open scoped ContDiff
open ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIB ThermoBlowup.Dyn.Final
open ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.Final.B

section KappaFinal

/-- Product-rule bound `|ℓ̇(φ_j)| ≤ (3 * NpinD_v + 3) * P * |c_j|`. -/
private lemma uc8_kappa_dEllPhi_bound {ν β P P' cj NpinD_v : ℝ} {wPin φu φv : ℝ → ℝ}
    (hP1 : 1 ≤ P) (hNpinD : 0 ≤ NpinD_v)
    (hP_eq : refP ν β = P) (hP_d : HasDerivAt (refP ν) P' β) (hP'_bd : |β * P'| ≤ 3 * P)
    (hcj_eq : cj = pinFnAt wPin ν β φu φv)
    (hpinD_bd : |refDot (fun β' => refP ν β' * pinFnAt wPin ν β' φu φv) β| ≤
      NpinD_v * (3 * P * |cj|)) :
    |refDot (fun β' => pinFnAt wPin ν β' φu φv) β| ≤ (3 * NpinD_v + 3) * P * |cj| := by
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP1
  let g : ℝ → ℝ := fun β' => pinFnAt wPin ν β' φu φv
  by_cases hd : DifferentiableAt ℝ g β
  · have hmul_d : HasDerivAt (fun β' => refP ν β' * g β') (P' * g β + refP ν β * deriv g β) β :=
      hP_d.mul hd.hasDerivAt
    have hdot_mul : refDot (fun β' => refP ν β' * g β') β =
        (β * P') * cj + P * refDot g β := by
      unfold refDot
      rw [hmul_d.deriv, hP_eq, show g β = cj from hcj_eq.symm]; ring
    have hP_dot : P * |refDot g β| ≤ (3 * NpinD_v + 3) * P * |cj| := by
      have h1 : P * |refDot g β| = |P * refDot g β| := by rw [abs_mul, abs_of_pos hP0]
      have h2 : P * refDot g β = refDot (fun β' => refP ν β' * g β') β - (β * P') * cj := by
        linarith only [hdot_mul]
      have h3 : |(β * P') * cj| ≤ 3 * P * |cj| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hP'_bd (abs_nonneg cj)
      rw [h1, h2]
      have htri := abs_sub (refDot (fun β' => refP ν β' * g β') β) ((β * P') * cj)
      linarith only [htri, hpinD_bd, h3]
    have hstep1 : |refDot g β| ≤ (3 * NpinD_v + 3) * |cj| :=
      (mul_le_mul_iff_right₀ hP0).mp (by
        linarith only [hP_dot, show (3 * NpinD_v + 3) * P * |cj| = ((3 * NpinD_v + 3) * |cj|) * P by ring,
          show P * |refDot g β| = |refDot g β| * P by ring])
    exact hstep1.trans (by
      have hnn : 0 ≤ (3 * NpinD_v + 3) * |cj| := mul_nonneg (by linarith only [hNpinD]) (abs_nonneg cj)
      have hm := le_mul_of_one_le_right hnn hP1
      linarith only [hm, show (3 * NpinD_v + 3) * |cj| * P = (3 * NpinD_v + 3) * P * |cj| by ring])
  · have h0 : refDot g β = 0 := by unfold refDot; rw [deriv_zero_of_not_differentiableAt hd, mul_zero]
    rw [h0, abs_zero]
    have hnn1 : 0 ≤ 3 * NpinD_v + 3 := by linarith only [hNpinD]
    exact mul_nonneg (mul_nonneg hnn1 hP0.le) (abs_nonneg cj)

/-- Threshold bundle for `uc8_kappa_of`. -/
private lemma uc8_kappa_thresholds {ν : ℝ} {βmin : ℝ}
    (C : CutsData) (hν23 : 2 / 3 ≤ ν) (_hν1 : ν < 1)
    (Np Npar : PosPoly) (Cf cf ηh : ℝ)
    (βfive βfast βreg βsc βpin βSj βpinD βcold βhot : ℝ)
    (hCf : 0 < Cf) (hcf : 0 < cf)
    (hreg_P : ∀ β ≥ βreg, β ≤ refP ν β ∧ refP ν β ≤ Real.exp (refA ν β) ∧
      Real.log β ≤ Real.log (refP ν β) ∧ Real.log (refP ν β) ≤ refA ν β)
    (hsc_core : ∀ β ≥ βsc,
      50000 ≤ refA ν β ∧ Real.log β ≤ refA ν β ∧ 10 ^ 8 ≤ refP ν β ∧
      Real.exp (refA ν β / 2) ≤ refP ν β ∧ Real.log (refP ν β) ≤ refA ν β) :
    ∃ β0 : ℝ, βmin ≤ β0 ∧ ∀ β ≥ β0,
      let a := refA ν β
      let P := refP ν β
      βfive ≤ β ∧ βfast ≤ β ∧ βreg ≤ β ∧ βsc ≤ β ∧ βpin ≤ β ∧ βSj ≤ β ∧ βpinD ≤ β ∧
      βcold ≤ β ∧ βhot ≤ β ∧
      10 ≤ Real.log P ∧
      Cf * P ^ (1 - C.K) ≤ 1 ∧
      |ηh| ≤ Real.log P ∧
      6 * Cf * Real.exp (cf * |ηh|) ≤ P ^ (1 / 4 : ℝ) ∧
      4 * (C.M * Real.log P + |innerC0|) ≤ P ∧
      a * (C.M * Real.log P + |innerC0|) ≤ P / 2 ∧
      4 * Npar.eval a ≤ P ∧
      Np.eval a * P⁻¹ * (1 + C.K * Real.log P) ^ Np.deg * (10 + C.K * Real.log P + |innerC0|) ≤ 1 / 4 ∧
      (C.K - 7) * Real.log P ≥ 0 ∧
      C.K * Real.log P - innerC0 ≥ 0 ∧
      2 * Real.exp (14 - innerC0) ≤ P ∧
      12 * P * Real.exp (-(P / 25)) ≤ P ^ (-6 : ℝ) ∧
      1 ≤ Np.eval a * P ∧
      4 * (C.K * Real.log P + |innerC0|) ≤ P := by
  have hCK10 : 10 ≤ C.K := by
    have := C.hH; have := C.hKin_gt_prof; have := C.hKout_eq; have := C.hK_ge_out
    linarith [abs_nonneg innerC0]
  have hCM10 : 10 ≤ C.M := by
    have := C.hH; have := C.hKin_gt_prof; have := C.hM_gt_Kin; linarith
  have hNp1 : 0 < Np.eval 1 := Np.eval_pos zero_le_one
  let M_dom : ℝ := max (4 * (C.K + C.M + |innerC0| + 1))
    (max (4 * Npar.eval 1) (max (4 * (10 + C.K + |innerC0|) * Np.eval 1 * (1 + C.K) ^ Np.deg)
      (max (6 * Cf * Real.exp (cf * |ηh|) + 1)
        (max (2 * Real.exp (14 - innerC0) + 1) (max (48 / cf + 2500) (Np.eval 1)⁻¹)))))
  let D_dom : ℕ := max 4 (max (Npar.deg + 2) (2 * Np.deg + 4))
  have hM_dom_pos : 0 < M_dom := by
    have : 0 < 4 * (C.K + C.M + |innerC0| + 1) := by linarith only [hCK10, hCM10, abs_nonneg innerC0]
    exact lt_of_lt_of_le this (le_max_left _ _)
  obtain ⟨A0, _, hA0_dom⟩ := exists_A0_dom (M := M_dom) hM_dom_pos D_dom (cf := 1) (H := 1) one_pos zero_le_one
  let β_exp : ℝ := Real.exp (max (max A0 100) (max (|ηh| + 10) (|innerC0| + 10)))
  let β0 : ℝ := max (max (max (max (max βmin βfive) (max βfast βreg))
    (max (max βsc βpin) (max βSj βpinD))) (max βcold βhot))
    (max (max β_exp (Real.exp 10)) (max (Cf + 1) 1000))
  refine ⟨β0, le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _)))), fun β hβ => ?_⟩
  have hβ_five : βfive ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) |>.trans hβ
  have hβ_fast : βfast ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) |>.trans hβ
  have hβ_reg : βreg ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) |>.trans hβ
  have hβ_sc : βsc ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) |>.trans hβ
  have hβ_pin : βpin ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) |>.trans hβ
  have hβ_Sj : βSj ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) |>.trans hβ
  have hβ_pinD : βpinD ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) |>.trans hβ
  have hβ_cold : βcold ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)) |>.trans hβ
  have hβ_hot : βhot ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)) |>.trans hβ
  have hβ_e : β_exp ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) |>.trans hβ
  have hβ_e10 : Real.exp 10 ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) |>.trans hβ
  have hβ_Cf : Cf + 1 ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) |>.trans hβ
  let a := refA ν β
  let P := refP ν β
  obtain ⟨hβP, _, hlogβ_logP, _⟩ := hreg_P β hβ_reg
  obtain ⟨ha5, hlogβ_a, hP8, hexp_P, hlogP_a⟩ := hsc_core β hβ_sc
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP8]
  have hlogβ_ge : max (max A0 100) (max (|ηh| + 10) (|innerC0| + 10)) ≤ Real.log β := by
    rw [← Real.log_exp (max (max A0 100) (max (|ηh| + 10) (|innerC0| + 10)))]
    exact Real.log_le_log (Real.exp_pos _) hβ_e
  have ha_A0 : A0 ≤ a := (le_trans (le_max_left _ _) (le_max_left _ _)).trans (hlogβ_ge.trans hlogβ_a)
  have hdom : M_dom * a ^ D_dom ≤ Real.exp (a / 12) := (hA0_dom a ha_A0).1
  have hexp_a12_le : Real.exp (a / 12) ≤ P ^ (1 / 6 : ℝ) := by
    rw [Real.rpow_def_of_pos hP0, Real.exp_le_exp]
    have h1 : a / 2 ≤ Real.log P := by rw [← Real.log_exp (a / 2)]; exact Real.log_le_log (Real.exp_pos _) hexp_P
    linarith only [h1]
  have hP16_P : P ^ (1 / 6 : ℝ) ≤ P := (Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)).trans_eq (Real.rpow_one P)
  have hP16_P14 : P ^ (1 / 6 : ℝ) ≤ P ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  have hdom_P14 : M_dom * a ^ D_dom ≤ P ^ (1 / 4 : ℝ) := hdom.trans (hexp_a12_le.trans hP16_P14)
  have hdom_P : M_dom * a ^ D_dom ≤ P := hdom.trans (hexp_a12_le.trans hP16_P)
  have hlogP10 : 10 ≤ Real.log P := by
    have h1 : 10 ≤ Real.log β := by rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos _) hβ_e10
    linarith only [h1, hlogβ_logP]
  have hCfK : Cf * P ^ (1 - C.K) ≤ 1 := by
    have h1 : P ^ (1 - C.K) ≤ P ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hCK10])
    rw [Real.rpow_neg_one] at h1
    have h2 : Cf * P⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hP0]; linarith only [hβ_Cf, hβP]
    exact (mul_le_mul_of_nonneg_left h1 hCf.le).trans h2
  have hηh_logP : |ηh| ≤ Real.log P := by
    have h1 : |ηh| + 10 ≤ Real.log β := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hlogβ_ge
    linarith only [h1, hlogβ_logP]
  have hCf_P14 : 6 * Cf * Real.exp (cf * |ηh|) ≤ P ^ (1 / 4 : ℝ) := by
    have h1 : 6 * Cf * Real.exp (cf * |ηh|) ≤ M_dom :=
      (by linarith : 6 * Cf * Real.exp (cf * |ηh|) ≤ 6 * Cf * Real.exp (cf * |ηh|) + 1).trans
        (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))))
    exact (h1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha1))).trans hdom_P14
  have haM_half : a * (C.M * Real.log P + |innerC0|) ≤ P / 2 := by
    have h1 : 4 * (C.K + C.M + |innerC0| + 1) ≤ M_dom := le_max_left _ _
    have h2 : 2 * a * (C.M * Real.log P + |innerC0|) ≤ 4 * (C.K + C.M + |innerC0| + 1) * a ^ 2 := by
      have h3 : C.M * Real.log P + |innerC0| ≤ (C.K + C.M + |innerC0| + 1) * a := by
        have h4 : C.M * Real.log P ≤ C.M * a := mul_le_mul_of_nonneg_left hlogP_a (by linarith only [hCM10])
        have h5 : |innerC0| ≤ |innerC0| * a := le_mul_of_one_le_right (abs_nonneg _) ha1
        have h6 : 0 ≤ C.K * a := by positivity
        linarith only [h4, h5, h6, ha1]
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * a by positivity)
      have h5 : 0 ≤ 2 * (C.K + C.M + |innerC0| + 1) * a ^ 2 := by positivity
      linarith only [h4, h5, show 2 * a * ((C.K + C.M + |innerC0| + 1) * a) = 2 * (C.K + C.M + |innerC0| + 1) * a ^ 2 by ring]
    have h3 : 4 * (C.K + C.M + |innerC0| + 1) * a ^ 2 ≤ M_dom * a ^ D_dom :=
      mul_le_mul h1 (pow_le_pow_right₀ ha1 (by omega)) (sq_nonneg _) (by positivity)
    linarith only [h2, h3, hdom_P]
  have h4M : 4 * (C.M * Real.log P + |innerC0|) ≤ P := by
    have hnn : 0 ≤ C.M * Real.log P + |innerC0| := by positivity
    nlinarith only [haM_half, ha5, hnn]
  have h4Npar : 4 * Npar.eval a ≤ P := by
    have h1 : 4 * Npar.eval 1 ≤ M_dom := le_max_left _ _ |>.trans (le_max_right _ _)
    have h2 : Npar.eval a ≤ Npar.eval 1 * a ^ Npar.deg := PosPoly.eval_le_eval_one_mul_pow Npar ha1
    have h3 : 4 * Npar.eval a ≤ M_dom * a ^ D_dom :=
      calc 4 * Npar.eval a ≤ 4 * Npar.eval 1 * a ^ Npar.deg := by linarith only [h2]
        _ ≤ M_dom * a ^ D_dom := mul_le_mul h1 (pow_le_pow_right₀ ha1 (by omega)) (by positivity) (by positivity)
    exact h3.trans hdom_P
  have hH2_sm : Np.eval a * P⁻¹ * (1 + C.K * Real.log P) ^ Np.deg * (10 + C.K * Real.log P + |innerC0|) ≤ 1 / 4 := by
    have h1 : 4 * (10 + C.K + |innerC0|) * Np.eval 1 * (1 + C.K) ^ Np.deg ≤ M_dom :=
      le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))
    have h2 : Np.eval a ≤ Np.eval 1 * a ^ Np.deg := PosPoly.eval_le_eval_one_mul_pow Np ha1
    have h3a : 1 + C.K * Real.log P ≤ (1 + C.K) * a := by nlinarith only [hlogP_a, ha1, hCK10]
    have h3 : (1 + C.K * Real.log P) ^ Np.deg ≤ (1 + C.K) ^ Np.deg * a ^ Np.deg := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h3a Np.deg
    have h4a : 10 + C.K * Real.log P + |innerC0| ≤ (10 + C.K + |innerC0|) * a := by
      nlinarith only [hlogP_a, ha1, hCK10, abs_nonneg innerC0]
    have h4 : 4 * (Np.eval a * (1 + C.K * Real.log P) ^ Np.deg * (10 + C.K * Real.log P + |innerC0|)) ≤ M_dom * a ^ D_dom := by
      have hm1 := mul_le_mul h2 h3 (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 h4a (by positivity) (by positivity)
      have ha2 : a ^ Np.deg * a ^ Np.deg * a = a ^ (2 * Np.deg + 1) := by rw [← pow_add, ← pow_succ, two_mul]
      calc 4 * (Np.eval a * (1 + C.K * Real.log P) ^ Np.deg * (10 + C.K * Real.log P + |innerC0|))
          ≤ 4 * (Np.eval 1 * a ^ Np.deg * ((1 + C.K) ^ Np.deg * a ^ Np.deg) * ((10 + C.K + |innerC0|) * a)) := by linarith only [hm2]
        _ = (4 * (10 + C.K + |innerC0|) * Np.eval 1 * (1 + C.K) ^ Np.deg) * (a ^ Np.deg * a ^ Np.deg * a) := by ring
        _ = (4 * (10 + C.K + |innerC0|) * Np.eval 1 * (1 + C.K) ^ Np.deg) * a ^ (2 * Np.deg + 1) := by rw [ha2]
        _ ≤ M_dom * a ^ D_dom := mul_le_mul h1 (pow_le_pow_right₀ ha1 (by omega)) (by positivity) (by positivity)
    have h5 : 4 * (Np.eval a * (1 + C.K * Real.log P) ^ Np.deg * (10 + C.K * Real.log P + |innerC0|)) ≤ P := h4.trans hdom_P
    have h6 : Np.eval a * P⁻¹ * (1 + C.K * Real.log P) ^ Np.deg * (10 + C.K * Real.log P + |innerC0|) =
        (Np.eval a * (1 + C.K * Real.log P) ^ Np.deg * (10 + C.K * Real.log P + |innerC0|)) / P := by
      rw [div_eq_mul_inv]; ring
    rw [h6, div_le_iff₀ hP0]; linarith only [h5]
  have hcut7K : (C.K - 7) * Real.log P ≥ 0 := mul_nonneg (by linarith only [hCK10]) (by linarith only [hlogP10])
  have hCK_c0 : C.K * Real.log P - innerC0 ≥ 0 := by
    have h1 : |innerC0| + 10 ≤ Real.log β := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hlogβ_ge
    have h2 : innerC0 ≤ |innerC0| := le_abs_self innerC0
    nlinarith only [h1, h2, hlogβ_logP, hCK10, hlogP10]
  have hcold_P : 2 * Real.exp (14 - innerC0) ≤ P := by
    have h1 : 2 * Real.exp (14 - innerC0) ≤ M_dom :=
      (by linarith : 2 * Real.exp (14 - innerC0) ≤ 2 * Real.exp (14 - innerC0) + 1).trans
        (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans
          (le_max_right _ _ |>.trans (le_max_right _ _)))))
    exact (h1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha1))).trans hdom_P
  have hhot_P : 12 * P * Real.exp (-(P / 25)) ≤ P ^ (-6 : ℝ) := by
    have h1 : 2500 ≤ M_dom := by
      have hpos : 0 ≤ 48 / cf := by positivity
      exact (by linarith only [hpos] : (2500 : ℝ) ≤ 48 / cf + 2500).trans
        (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans
          (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))))))
    have h2 : 2500 * a ≤ P :=
      (mul_le_mul h1 (by simpa only [pow_one] using pow_le_pow_right₀ ha1 (show 1 ≤ D_dom by omega))
        ha0.le (by positivity)).trans hdom_P
    have h3 : 10 * Real.log P ≤ P / 25 := by linarith only [h2, hlogP_a, ha0]
    have h4 : Real.exp (-(P / 25)) ≤ P ^ (-10 : ℝ) := by
      rw [Real.rpow_def_of_pos hP0, Real.exp_le_exp]; linarith only [h3]
    have h5 : 12 * P * P ^ (-10 : ℝ) ≤ P ^ (-6 : ℝ) := by
      have h12 : (12 : ℝ) ≤ P ^ (3 : ℝ) := by
        rw [show P ^ (3 : ℝ) = P ^ 3 by norm_cast]; nlinarith only [hP8, sq_nonneg P]
      calc 12 * P * P ^ (-10 : ℝ) ≤ P ^ (3 : ℝ) * P ^ (1 : ℝ) * P ^ (-10 : ℝ) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 hP0.le) (Real.rpow_nonneg hP0.le _)
        _ = P ^ ((3 : ℝ) + 1 + -10) := by rw [← Real.rpow_add hP0, ← Real.rpow_add hP0]
        _ = P ^ (-6 : ℝ) := by norm_num
    exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans h5
  have hNp_P1 : 1 ≤ Np.eval a * P := by
    have h1 : Np.eval 1 ≤ Np.eval a := by
      unfold PosPoly.eval
      exact Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (by rw [one_pow]; exact one_le_pow₀ ha1) (Np.nonneg k)
    have h2 : (Np.eval 1)⁻¹ ≤ M_dom :=
      le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans
        (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _)))))
    have h3 : (Np.eval 1)⁻¹ ≤ P :=
      (h2.trans (le_mul_of_one_le_right hM_dom_pos.le (one_le_pow₀ ha1))).trans hdom_P
    have h4 : 1 ≤ Np.eval 1 * P := by
      have := mul_le_mul_of_nonneg_left h3 hNp1.le
      rwa [mul_inv_cancel₀ hNp1.ne'] at this
    exact h4.trans (mul_le_mul_of_nonneg_right h1 hP0.le)
  have h4K : 4 * (C.K * Real.log P + |innerC0|) ≤ P := by
    have h1 : 4 * (C.K + C.M + |innerC0| + 1) ≤ M_dom := le_max_left _ _
    have h2 : C.K * Real.log P + |innerC0| ≤ (C.K + C.M + |innerC0| + 1) * a := by
      have h4 : C.K * Real.log P ≤ C.K * a := mul_le_mul_of_nonneg_left hlogP_a (by linarith only [hCK10])
      have h5 : |innerC0| ≤ |innerC0| * a := le_mul_of_one_le_right (abs_nonneg _) ha1
      have h6 : 0 ≤ C.M * a := by positivity
      linarith only [h4, h5, h6, ha1]
    have h3 : 4 * (C.K * Real.log P + |innerC0|) ≤ M_dom * a ^ D_dom :=
      calc 4 * (C.K * Real.log P + |innerC0|) ≤ 4 * ((C.K + C.M + |innerC0| + 1) * a) := by linarith only [h2]
        _ = 4 * (C.K + C.M + |innerC0| + 1) * a ^ 1 := by ring
        _ ≤ M_dom * a ^ D_dom := mul_le_mul h1 (pow_le_pow_right₀ ha1 (by omega)) (by positivity) (by positivity)
    exact h3.trans hdom_P
  exact ⟨hβ_five, hβ_fast, hβ_reg, hβ_sc, hβ_pin, hβ_Sj, hβ_pinD, hβ_cold, hβ_hot,
    hlogP10, hCfK, hηh_logP, hCf_P14, h4M, haM_half, h4Npar, hH2_sm,
    hcut7K, hCK_c0, hcold_P, hhot_P, hNp_P1, h4K⟩

set_option maxHeartbeats 1200000 in
/-- Pointwise fixed-`β` core bound for `uc8_kappa_of`: decomposes `𝓛̇ φ_j = ȧ D φ_j + μ̇ (φ_{j,u}, 0) + C_r h[φ_j]`,
applies `reducedRes_pinX_central_bound` + `uc8_Sj` + `uc8_hY_bound` + `refFa_y0FnNorm_le` + `phi_frame_weighted_norm`,
and combines with `uc8_kappa_dEllPhi_bound` via `UnstableForcing.kappa_bound`. -/
private lemma uc8_kappa_core {ν β : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) (hβ : βmin ≤ β)
    {Np : PosPoly} {ch Cf cf ηh Cpar Npar_v Npin_v NSj_v NpinD_v P' : ℝ}
    (hν23 : 2 / 3 ≤ ν) (ha5 : 50000 ≤ refA ν β) (hP8 : 10 ^ 8 ≤ refP ν β)
    (hP_ea : refP ν β ≤ Real.exp (refA ν β))
    (hlogP10 : 10 ≤ Real.log (refP ν β)) (hlogP_a : Real.log (refP ν β) ≤ refA ν β)
    (hμ0 : 0 < refMu ν β) (hμ1 : refMu ν β ≤ 1)
    (hCf : 0 < Cf) (hcf : 0 < cf) (hCpar : 0 < Cpar)
    (hNpar : 1 ≤ Npar_v) (hNpin : 1 ≤ Npin_v) (hNSj : 1 ≤ NSj_v) (hNpinD : 1 ≤ NpinD_v)
    (hCM15 : 15 ≤ C.M) (hM_cf : 20 / cf + 2 ≤ C.M)
    (hηh_logP : |ηh| ≤ Real.log (refP ν β))
    (hCf_P14 : 6 * Cf * Real.exp (cf * |ηh|) ≤ (refP ν β) ^ (1 / 4 : ℝ))
    (haM_half : refA ν β * (C.M * Real.log (refP ν β) + |innerC0|) ≤ refP ν β / 2)
    (h4Npar : 4 * Npar_v ≤ refP ν β)
    (hcutM_lo : 1 / 2 ≤ cutPoint (-C.M) (refP ν β)) (hcutMp_2 : cutPoint C.M (refP ν β) ≤ 2)
    (hNp_P1 : 1 ≤ Np.eval (refA ν β) * refP ν β)
    (hcold_E : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-C.M) (refP ν β)),
      profEvalE ν β x ≤ (refP ν β) ^ (-12 : ℝ) ∧ profF ν β x ≤ 2 * refP ν β)
    (hhot_sqrtEf : ∀ x ≥ 2, √(profEvalE ν β x) * profF ν β x ≤ (refP ν β) ^ (-6 : ℝ))
    (hhot_Fa : ∀ x ≥ cutPoint C.M (refP ν β), |refFaU ν β x| ≤ 5 * refP ν β * profF ν β x)
    (hH : ProfileHypH1_H9 ν β C Np ch Cf cf ηh)
    (hf'c : ContinuousOn (profF' ν β) (Ici 0)) (hEc : ContinuousOn (profEvalE ν β) (Ici 0))
    (hEf_pos : ∀ x ≥ 0, 0 < profF ν β x ∧ 0 < profEvalE ν β x)
    (hE_glob : ∀ x ≥ 0, profEvalE ν β x ≤ 6 * (refP ν β) ^ 2)
    (hadot_bd : |refDot (refA ν) β| ≤ 3) (hμdot_bd : |refDot (refMu ν) β| ≤ Cpar * refMu ν β)
    (hP_d : HasDerivAt (refP ν) P' β) (hP'_bd : |β * P'| ≤ 3 * refP ν β)
    (hEdot_m : Measurable (fun x => refDot (fun β' => profEvalE ν β' x) β))
    (hEfdot_m : Measurable (fun x => refDot (fun β' => profEvalE ν β' x * profF ν β' x) β))
    (hEdot_strip : ∀ x ≥ 0, |etaCoord (refP ν β) x| ≤ C.M * Real.log (refP ν β) →
      |refDot (fun β' => profEvalE ν β' x) β| ≤ Npar_v * (1 + C.M * Real.log (refP ν β)) * profEvalE ν β x ∧
      |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| ≤ Npar_v * (1 + C.M * Real.log (refP ν β)) * profEvalE ν β x)
    (hEdot_cold : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-C.M) (refP ν β)),
      |refDot (fun β' => profEvalE ν β' x) β| ≤ Npar_v * refP ν β * profEvalE ν β x ∧
      |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| ≤ Npar_v * (refP ν β) ^ 2 * profEvalE ν β x)
    (hEdot_hot : ∀ x ≥ cutPoint C.M (refP ν β),
      |refDot (fun β' => profEvalE ν β' x) β| ≤ Npar_v * profEvalE ν β x ∧
      |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| ≤
        Npar_v * refP ν β * (1 + x) * profEvalE ν β x * profF ν β x)
    (hFa_sm : ContDiff ℝ ∞ (refFaU ν β) ∧ ContDiff ℝ ∞ (refFaV ν β))
    (hcent_par : ∀ i ∈ centralModes,
      ‖(PF.five β hβ).psi i‖ ≤ Npar_v ∧ |(PF.five β hβ).pinCoeff i| ≤ Npar_v / refP ν β ∧
      ∀ h : HSpace (refA ν β),
        ‖(PF.five β hβ).psi i (R10.burnSource ν (PF.coupled β hβ).prof h)‖ ≤ Npar_v / refP ν β * ‖h‖)
    (hlam_amp : (PF.five β hβ).eig .amp ≤ 2 * ν⁻¹ * refMu ν β)
    {j : ModeIdx} (hj : j ∈ frameModes) (hQ : QualHypQ (PF.five β hβ) j)
    (hlam_j : (9 / 10) * refA ν β ≤ (PF.five β hβ).eig j)
    (hphi_sm : ContDiff ℝ ∞ ((PF.five β hβ).phiU j) ∧ ContDiff ℝ ∞ ((PF.five β hβ).phiV j))
    (hcj_ne : (PF.five β hβ).pinCoeff j ≠ 0)
    (hpinD_bd : |refDot (fun β' => refP ν β' * pinFnAt wPin ν β' ((PF.five β hβ).phiU j) ((PF.five β hβ).phiV j)) β| ≤
      NpinD_v * (3 * refP ν β * |(PF.five β hβ).pinCoeff j|))
    (hchi_y0 : y0FnNorm (refA ν β) (refP ν β) C.M (profEvalE ν β)
      ((PF.five β hβ).chiU j) ((PF.five β hβ).chiV j) ≤
      Npin_v * frameVarpi ν β ((PF.five β hβ).eig j) Np * |(PF.five β hβ).pinCoeff j|)
    (hpin2_phi : x2Norm (refA ν β) ((PF.five β hβ).phiU j) ((PF.five β hβ).phiV j) ≤
      Npin_v * √(refP ν β) * |(PF.five β hβ).pinCoeff j|)
    (hpin2_D : x2Norm (refA ν β) (dilOp ((PF.five β hβ).phiU j)) (dilOp ((PF.five β hβ).phiV j)) ≤
      Npin_v * refP ν β * |(PF.five β hβ).pinCoeff j|)
    (hpin3_phi : prepFnNorm (refA ν β) (refP ν β) C.H C.Jsp C.Kin ((PF.five β hβ).phiU j) ((PF.five β hβ).phiV j) ≤
      Npin_v * refP ν β * |(PF.five β hβ).pinCoeff j|)
    (hpin3_D : prepFnNorm (refA ν β) (refP ν β) C.H C.Jsp C.Kin (dilOp ((PF.five β hβ).phiU j)) (dilOp ((PF.five β hβ).phiV j)) ≤
      Npin_v * (refP ν β) ^ 2 * |(PF.five β hβ).pinCoeff j|)
    (hhot_phi : ∀ x ≥ 2, |(PF.five β hβ).phiU j x| ≤ (refP ν β) ^ (1 - C.H) * |(PF.five β hβ).pinCoeff j| * (1 + x) ∧
      |(PF.five β hβ).phiV j x| ≤ Npin_v * frameVarpi ν β ((PF.five β hβ).eig j) Np * |(PF.five β hβ).pinCoeff j| * (1 + x))
    (hSj_prep : ∀ (g : H2Space (refA ν β)) (gu gv : ℝ → ℝ),
      (g.1 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] (fun x => (gu x : ℂ)) →
      (g.2 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] (fun x => (gv x : ℂ)) →
      IsPrepFinite (refP ν β) C.Jsp C.Kout gu gv →
      R10.y0Norm (PF.coupled β hβ).ha (PF.coupled β hβ).prof (refP ν β) C.M
          (R10.pinProj (PF.coupled β hβ).ha wPin (refP ν β) (profW' ν β) (refColAt ν β (refA ν β))
            ((PF.five β hβ).artRedInv' j g)) +
        ‖R10.pinX (PF.coupled β hβ).ha wPin (refP ν β) (profW' ν β) ((PF.five β hβ).artRedInv' j g)‖ ≤
        NSj_v / refP ν β * prepFnNorm (refA ν β) (refP ν β) C.H C.Jsp C.Kout gu gv)
    (hSj_burn : ∀ h : HSpace (refA ν β),
      ‖R10.pinX (PF.coupled β hβ).ha wPin (refP ν β) (profW' ν β)
        ((PF.five β hβ).artRedInv' j (R10.burnSource ν (PF.coupled β hβ).prof h))‖ ≤
        NSj_v / refP ν β * ‖h‖) :
    let a := refA ν β
    let P := refP ν β
    let Np_v := Np.eval a
    let Npin' : ℝ := max Npin_v Np_v
    let C_h : ℝ := 4 * Npar_v * (1 + C.M * a) * (a ^ (1 / 4 : ℝ) + 6 * √(C.M * a * Np_v))
    let C_y0 : ℝ := Npin_v * Np_v + (4 * Np_v + 20 * Np_v * √(C.M * a * Np_v) + 10)
    |uc8Kappa PF β hβ j| ≤
      ((3 * NpinD_v + 3) + (3 + Cpar) * (NSj_v * Npin_v + Npar_v ^ 2 * Npin_v) +
        (NSj_v + Npar_v ^ 2) * (C_h * C_y0 + (3 * Npin' + 40 * Npin' ^ 2))) * P := by
  let a := refA ν β
  let P := refP ν β
  let μ := refMu ν β
  let D := PF.coupled β hβ
  let S := PF.five β hβ
  let E := profEvalE ν β
  let φu := S.phiU j
  let φv := S.phiV j
  let cj := S.pinCoeff j
  let ϖj := frameVarpi ν β (S.eig j) Np
  let Np_v := Np.eval a
  let Npin' : ℝ := max Npin_v Np_v
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP8]
  have hCM10 : 10 ≤ C.M := by linarith only [hCM15]
  have hNpa : 0 < Np_v := Np.eval_pos ha0.le
  have hNpin'_ge1 : 1 ≤ Npin' := le_trans hNpin (le_max_left _ _)
  have hμa10 : μ ≤ a / 10 := by linarith only [hμ1, ha5]
  have ⟨hϖ_ge1, hϖ_le⟩ := frameVarpi_bounds hν23 ha5 hP8 hμ0 hμa10 hlam_j hlogP10 hNp_P1
  have hϖ_le_pin : ϖj ≤ Npin' * P := hϖ_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hP0.le)
  have hsqP_pos : 0 < √P := Real.sqrt_pos.mpr hP0
  have hsqP_le_P : √P ≤ P := by
    calc √P ≤ √(P ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hP1])
      _ = P := Real.sqrt_sq hP0.le
  -- Step 1: `dEllPhi` bound
  have hdEll_bd : |refDot (fun β' => pinFnAt wPin ν β' φu φv) β| ≤ (3 * NpinD_v + 3) * P * |cj| :=
    uc8_kappa_dEllPhi_bound hP1 (by linarith only [hNpinD]) rfl hP_d hP'_bd
      (pinCoeff_eq_pinFnAt S j) hpinD_bd
  -- Step 2: `PolyGrowth` and `Ldot` decomposition for `(φu, φv)`
  obtain ⟨Cφ, hCφ⟩ := hQ
  have hCφ_nn : 0 ≤ max Cφ 0 := le_max_right _ _
  have pφu : PolyGrowth φu := ⟨max Cφ 0, 1, fun x hx => by
    rw [pow_one]
    exact (le_trans (by linarith [abs_nonneg (φv x), abs_nonneg (deriv φu x), abs_nonneg (deriv φv x)])
      (hCφ x hx)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hx]))⟩
  have pφv : PolyGrowth φv := ⟨max Cφ 0, 1, fun x hx => by
    rw [pow_one]
    exact (le_trans (by linarith [abs_nonneg (φu x), abs_nonneg (deriv φu x), abs_nonneg (deriv φv x)])
      (hCφ x hx)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hx]))⟩
  have pφu1 : PolyGrowth (deriv φu) := ⟨max Cφ 0, 1, fun x hx => by
    rw [pow_one]
    exact (le_trans (by linarith [abs_nonneg (φu x), abs_nonneg (φv x), abs_nonneg (deriv φv x)])
      (hCφ x hx)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hx]))⟩
  have pφv1 : PolyGrowth (deriv φv) := ⟨max Cφ 0, 1, fun x hx => by
    rw [pow_one]
    exact (le_trans (by linarith [abs_nonneg (φu x), abs_nonneg (φv x), abs_nonneg (deriv φu x)])
      (hCφ x hx)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hx]))⟩
  have hφu_c : ContinuousOn φu (Ici 0) := hphi_sm.1.continuous.continuousOn
  have hφv_c : ContinuousOn φv (Ici 0) := hphi_sm.2.continuous.continuousOn
  have hφu1_c : ContinuousOn (deriv φu) (Ici 0) := (hphi_sm.1.continuous_deriv (by norm_num)).continuousOn
  have hφv1_c : ContinuousOn (deriv φv) (Ici 0) := (hphi_sm.2.continuous_deriv (by norm_num)).continuousOn
  have hφ_d : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt φu (deriv φu x) x ∧ HasDerivAt φv (deriv φv x) x := fun x _ =>
    ⟨(hphi_sm.1.differentiable (by norm_num) x).hasDerivAt,
     (hphi_sm.2.differentiable (by norm_num) x).hasDerivAt⟩
  obtain ⟨hhPhi_mem, hhPhi_norm, _, _, hLdotPhi_eq⟩ := hY_memLp_and_Ldot_decomp (D := D)
    ha0 hP8 hCM10 hCf hcf (by linarith only [hNpar]) hlogP10 hηh_logP hcutM_lo
    hEc hEf_pos hE_glob (fun x hx hη hx2 => (hH.2.2.1.1 x hx hη hx2).2) hhot_sqrtEf
    hEdot_m hEfdot_m hEdot_strip hEdot_cold hEdot_hot hφ_d hφu_c hφv_c hφu1_c hφv1_c
    pφu pφv pφu1 pφv1
  let hPhi : ℝ → ℝ := fun x =>
    (refDot (fun β' => profEvalE ν β' x) β * φu x +
      refDot (fun β' => profEvalE ν β' x * profF ν β' x) β * φv x) / √(E x)
  let DPhi : H2Space a :=
    (R10.toLpOU a (fun x => (dilOp φu x : ℂ)), R10.toLpOU a (fun x => (dilOp φv x : ℂ)))
  let E11Phi : H2Space a := (R10.toLpOU a (fun x => (φu x : ℂ)), (0 : HSpace a))
  let BurnPhi : H2Space a := R10.burnSource ν D.prof (R10.toLpOU a (fun x => (hPhi x : ℂ)))
  let LdotPhi : H2Space a :=
    (R10.toLpOU a (fun x => (linOpDotPtU ν β φu φv x : ℂ)),
     R10.toLpOU a (fun x => (linOpDotPtV ν β φu φv x : ℂ)))
  -- Split `ellSLdot = A + B + C` via linearity of `S.reducedRes j` and `R10.pinX`
  let A : ℝ := refDot (refA ν) β * (R10.pinX D.ha wPin P (profW' ν β) (S.reducedRes j DPhi)).re
  let B : ℝ := (R10.pinX D.ha wPin P (profW' ν β) (S.reducedRes j BurnPhi)).re
  let Cterm : ℝ := refDot (refMu ν) β * (R10.pinX D.ha wPin P (profW' ν β) (S.reducedRes j E11Phi)).re
  have hell_split : (R10.pinX D.ha wPin P (profW' ν β) (S.reducedRes j LdotPhi)).re = A + B + Cterm := by
    have hfd_D := (R10.pairFormDomain.of_ouDomain (reducedRes_dom_and_eq S j DPhi).1).2
    have hfd_E := (R10.pairFormDomain.of_ouDomain (reducedRes_dom_and_eq S j E11Phi).1).2
    have hfd_B := (R10.pairFormDomain.of_ouDomain (reducedRes_dom_and_eq S j BurnPhi).1).2
    have hred_eq : S.reducedRes j LdotPhi =
        ((refDot (refA ν) β : ℂ) • S.reducedRes j DPhi +
          (refDot (refMu ν) β : ℂ) • S.reducedRes j E11Phi) +
          S.reducedRes j BurnPhi := by
      unfold LdotPhi DPhi E11Phi BurnPhi
      rw [hLdotPhi_eq, map_add, map_add, map_smul, map_smul]
    have hp1 : R10.pinX D.ha wPin P (profW' ν β)
          (((refDot (refA ν) β : ℂ) • S.reducedRes j DPhi +
            (refDot (refMu ν) β : ℂ) • S.reducedRes j E11Phi) + S.reducedRes j BurnPhi) =
        R10.pinX D.ha wPin P (profW' ν β)
          ((refDot (refA ν) β : ℂ) • S.reducedRes j DPhi +
            (refDot (refMu ν) β : ℂ) • S.reducedRes j E11Phi) +
        R10.pinX D.ha wPin P (profW' ν β) (S.reducedRes j BurnPhi) :=
      R10.pinX_add hP0 S.hwPin.1.continuous S.hwPin.2.1
        (add_mem_formDomain D.ha (smul_mem_formDomain D.ha _ hfd_D) (smul_mem_formDomain D.ha _ hfd_E)) hfd_B
    have hp2 : R10.pinX D.ha wPin P (profW' ν β)
          ((refDot (refA ν) β : ℂ) • S.reducedRes j DPhi +
            (refDot (refMu ν) β : ℂ) • S.reducedRes j E11Phi) =
        R10.pinX D.ha wPin P (profW' ν β) ((refDot (refA ν) β : ℂ) • S.reducedRes j DPhi) +
        R10.pinX D.ha wPin P (profW' ν β) ((refDot (refMu ν) β : ℂ) • S.reducedRes j E11Phi) :=
      R10.pinX_add hP0 S.hwPin.1.continuous S.hwPin.2.1
        (smul_mem_formDomain D.ha _ hfd_D) (smul_mem_formDomain D.ha _ hfd_E)
    have hp3 : R10.pinX D.ha wPin P (profW' ν β) ((refDot (refA ν) β : ℂ) • S.reducedRes j DPhi) =
        (refDot (refA ν) β : ℂ) * R10.pinX D.ha wPin P (profW' ν β) (S.reducedRes j DPhi) :=
      R10.pinX_smul hP0 S.hwPin.1.continuous S.hwPin.2.1 _ hfd_D
    have hp4 : R10.pinX D.ha wPin P (profW' ν β) ((refDot (refMu ν) β : ℂ) • S.reducedRes j E11Phi) =
        (refDot (refMu ν) β : ℂ) * R10.pinX D.ha wPin P (profW' ν β) (S.reducedRes j E11Phi) :=
      R10.pinX_smul hP0 S.hwPin.1.continuous S.hwPin.2.1 _ hfd_E
    rw [hred_eq, hp1, hp2, hp3, hp4]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    unfold A B Cterm; ring
  -- Helper: `cutPoint C.Kin P ≥ 0` and `C.Jsp ≥ 2`
  have hKin0 : 0 ≤ C.Kin := by have := C.hH; have := C.hKin_gt_prof; linarith
  have hcutKin0 : 0 ≤ cutPoint C.Kin P := by
    have := cutPoint_mono hP1 (show -C.M ≤ C.Kin by linarith only [hCM10, hKin0])
    linarith only [hcutM_lo, this]
  have hJsp2 : 2 ≤ C.Jsp := by have := C.hJsp; linarith
  -- Step 3: Bound drift term `|A|`
  have hA_bd : |A| ≤ 3 * (NSj_v * Npin_v + Npar_v ^ 2 * Npin_v) * P * |cj| := by
    have hD_fin_in : IsPrepFinite P C.Jsp C.Kin (dilOp φu) (dilOp φv) :=
      isPrepFinite_of_quad hJsp2 hcutKin0 hCφ_nn fun x hx => by
        unfold dilOp
        rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg hx]
        have h1 : |deriv φu x| + |deriv φv x| ≤ max Cφ 0 * (1 + x) := by
          have hq := hCφ x hx
          have hnn : 0 ≤ |φu x| + |φv x| := by positivity
          exact (by linarith only [hq, hnn] : |deriv φu x| + |deriv φv x| ≤ Cφ * (1 + x)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hx]))
        have h2 : x * |deriv φu x| + x * |deriv φv x| ≤ (1 + x) * (|deriv φu x| + |deriv φv x|) := by
          have hnn : 0 ≤ |deriv φu x| + |deriv φv x| := by positivity
          nlinarith only [hnn]
        have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + x by linarith only [hx])
        linarith only [h2, h3, show (1 + x) * (max Cφ 0 * (1 + x)) = max Cφ 0 * (1 + x) ^ 2 by ring]
    have hDu_mem : MemLp (fun x => (dilOp φu x : ℂ)) 2 (ouMeasure a) :=
      (memLp_of_polyGrowth ha0 (continuousOn_id.mul hφu1_c).neg (PolyGrowth.id'.mul pφu1).neg).1
    have hDv_mem : MemLp (fun x => (dilOp φv x : ℂ)) 2 (ouMeasure a) :=
      (memLp_of_polyGrowth ha0 (continuousOn_id.mul hφv1_c).neg (PolyGrowth.id'.mul pφv1).neg).1
    have hD_norm : ‖DPhi‖ ≤ Npin_v * P * |cj| :=
      (norm_pair_toLpOU_le_x2Norm hDu_mem hDv_mem).trans hpin2_D
    have hD_art : ‖R10.pinX D.ha wPin P (profW' ν β) (S.artRedInv' j DPhi)‖ ≤ NSj_v * Npin_v * P * |cj| := by
      have h1 := hSj_prep DPhi (dilOp φu) (dilOp φv)
        (R10.toLpOU_coeFn_of_memLp hDu_mem) (R10.toLpOU_coeFn_of_memLp hDv_mem)
        (isPrepFinite_mono_K hP1 C.Kin_le_Kout hD_fin_in)
      have h2 : ‖R10.pinX D.ha wPin P (profW' ν β) (S.artRedInv' j DPhi)‖ ≤
          NSj_v / P * prepFnNorm a P C.H C.Jsp C.Kin (dilOp φu) (dilOp φv) :=
        (le_add_of_nonneg_left (R10.y0Norm_nonneg D.ha D.prof P C.M _)).trans
          (h1.trans (mul_le_mul_of_nonneg_left (prepFnNorm_mono_K hP0 hP1 C.Kin_le_Kout hD_fin_in) (by positivity)))
      have h3 := h2.trans (mul_le_mul_of_nonneg_left hpin3_D (by positivity))
      have hr : NSj_v / P * (Npin_v * P ^ 2 * |cj|) = NSj_v * Npin_v * P * |cj| := by field_simp [hP0.ne']
      rwa [hr] at h3
    have hred_D := reducedRes_pinX_central_bound S hj hν23 ha5 hP0 hμ0 hμa10 hlam_j hlam_amp
      (fun i hi => (hcent_par i hi).2.1) DPhi
    have hpsi_D : ∀ i ∈ centralModes, ‖S.psi i DPhi‖ ≤ Npar_v * (Npin_v * P * |cj|) := fun i hi =>
      (ContinuousLinearMap.le_opNorm _ DPhi).trans (mul_le_mul (hcent_par i hi).1 hD_norm (norm_nonneg _) (by positivity))
    have hcent_D : (4 / a) * (Npar_v / P) * (‖S.psi .weak DPhi‖ + ‖S.psi .amp DPhi‖) ≤
        Npar_v ^ 2 * Npin_v * P * |cj| := by
      have hsum := add_le_add (hpsi_D .weak (by simp [centralModes])) (hpsi_D .amp (by simp [centralModes]))
      have h8a : 8 / a ≤ P := by
        have h1 : 8 / a ≤ 1 := by rw [div_le_one ha0]; linarith only [ha5]
        linarith only [h1, hP1]
      calc (4 / a) * (Npar_v / P) * (‖S.psi .weak DPhi‖ + ‖S.psi .amp DPhi‖)
          ≤ (4 / a) * (Npar_v / P) * (Npar_v * (Npin_v * P * |cj|) + Npar_v * (Npin_v * P * |cj|)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (8 / a) * (Npar_v ^ 2 * Npin_v * |cj|) := by field_simp [hP0.ne']; ring
        _ ≤ P * (Npar_v ^ 2 * Npin_v * |cj|) := mul_le_mul_of_nonneg_right h8a (by positivity)
        _ = Npar_v ^ 2 * Npin_v * P * |cj| := by ring
    have hpin_D : |(R10.pinX D.ha wPin P (profW' ν β) (S.reducedRes j DPhi)).re| ≤
        (NSj_v * Npin_v + Npar_v ^ 2 * Npin_v) * P * |cj| := by
      have h1 := (Complex.abs_re_le_norm _).trans hred_D
      linarith only [h1, hD_art, hcent_D]
    unfold A; rw [abs_mul]
    calc |refDot (refA ν) β| * |(R10.pinX D.ha wPin P (profW' ν β) (S.reducedRes j DPhi)).re|
        ≤ 3 * ((NSj_v * Npin_v + Npar_v ^ 2 * Npin_v) * P * |cj|) :=
          mul_le_mul hadot_bd hpin_D (abs_nonneg _) (by norm_num)
      _ = 3 * (NSj_v * Npin_v + Npar_v ^ 2 * Npin_v) * P * |cj| := by ring
  -- Step 4: Bound `μ̇` term `|Cterm|`
  have hC_bd : |Cterm| ≤ Cpar * (NSj_v * Npin_v + Npar_v ^ 2 * Npin_v) * |cj| := by
    have hE11_fin_in : IsPrepFinite P C.Jsp C.Kin φu (fun _ => 0) :=
      isPrepFinite_of_quad hJsp2 hcutKin0 hCφ_nn fun x hx => by
        rw [abs_zero, add_zero]
        have hq := hCφ x hx
        have hnn : 0 ≤ |φv x| + |deriv φu x| + |deriv φv x| := by positivity
        have h1 : |φu x| ≤ max Cφ 0 * (1 + x) :=
          (by linarith only [hq, hnn] : |φu x| ≤ Cφ * (1 + x)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hx]))
        exact h1.trans (by
          have h1x : 1 ≤ 1 + x := by linarith only [hx]
          have hsq : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [h1x]
          exact mul_le_mul_of_nonneg_left hsq hCφ_nn)
    have hφu_mem : MemLp (fun x => (φu x : ℂ)) 2 (ouMeasure a) := (memLp_of_polyGrowth ha0 hφu_c pφu).1
    have h0_ae : ((0 : HSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a] fun _ => ((0 : ℝ) : ℂ) :=
      (Lp.coeFn_zero ℂ 2 (ouMeasure a)).mono fun _ h => by simpa only [Pi.zero_apply, Complex.ofReal_zero] using h
    have hE11_norm : ‖E11Phi‖ ≤ Npin_v * √P * |cj| := by
      unfold E11Phi; rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact (norm_toLpOU_le_xNorm a φu).trans ((xNorm_le_x2Norm_left
        ((pφu.pow 2).integrableOn ha0 (hφu_c.pow 2)) ((pφv.pow 2).integrableOn ha0 (hφv_c.pow 2))).trans hpin2_phi)
    have hE11_art : ‖R10.pinX D.ha wPin P (profW' ν β) (S.artRedInv' j E11Phi)‖ ≤ NSj_v * Npin_v * |cj| := by
      have h1 := hSj_prep E11Phi φu (fun _ => 0)
        (R10.toLpOU_coeFn_of_memLp hφu_mem) h0_ae
        (isPrepFinite_mono_K hP1 C.Kin_le_Kout hE11_fin_in)
      have hmono1 := prepFnNorm_mono_K (a := a) (H := C.H) hP0 hP1 C.Kin_le_Kout hE11_fin_in
      have hmono2 := prepFnNorm_zero_snd_le (a := a) (P := P) (H := C.H) (J := C.Jsp) (K := C.Kin)
        hφu_c hφv_c ((pφu.pow 2).integrableOn ha0 (hφu_c.pow 2)) ((pφv.pow 2).integrableOn ha0 (hφv_c.pow 2))
      have h2 : ‖R10.pinX D.ha wPin P (profW' ν β) (S.artRedInv' j E11Phi)‖ ≤
          NSj_v / P * (Npin_v * P * |cj|) :=
        (le_add_of_nonneg_left (R10.y0Norm_nonneg D.ha D.prof P C.M _)).trans
          (h1.trans (mul_le_mul_of_nonneg_left ((hmono1.trans hmono2).trans hpin3_phi) (by positivity)))
      rwa [show NSj_v / P * (Npin_v * P * |cj|) = NSj_v * Npin_v * |cj| by field_simp [hP0.ne']] at h2
    have hred_E := reducedRes_pinX_central_bound S hj hν23 ha5 hP0 hμ0 hμa10 hlam_j hlam_amp
      (fun i hi => (hcent_par i hi).2.1) E11Phi
    have hpsi_E : ∀ i ∈ centralModes, ‖S.psi i E11Phi‖ ≤ Npar_v * (Npin_v * √P * |cj|) := fun i hi =>
      (ContinuousLinearMap.le_opNorm _ E11Phi).trans (mul_le_mul (hcent_par i hi).1 hE11_norm (norm_nonneg _) (by positivity))
    have hcent_E : (4 / a) * (Npar_v / P) * (‖S.psi .weak E11Phi‖ + ‖S.psi .amp E11Phi‖) ≤
        Npar_v ^ 2 * Npin_v * |cj| := by
      have hsum := add_le_add (hpsi_E .weak (by simp [centralModes])) (hpsi_E .amp (by simp [centralModes]))
      have hfac : 8 * √P / (a * P) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith only [ha5, hsqP_le_P, hP8]
      calc (4 / a) * (Npar_v / P) * (‖S.psi .weak E11Phi‖ + ‖S.psi .amp E11Phi‖)
          ≤ (4 / a) * (Npar_v / P) * (Npar_v * (Npin_v * √P * |cj|) + Npar_v * (Npin_v * √P * |cj|)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (8 * √P / (a * P)) * (Npar_v ^ 2 * Npin_v * |cj|) := by ring
        _ ≤ 1 * (Npar_v ^ 2 * Npin_v * |cj|) := mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = Npar_v ^ 2 * Npin_v * |cj| := one_mul _
    have hpin_E : |(R10.pinX D.ha wPin P (profW' ν β) (S.reducedRes j E11Phi)).re| ≤
        (NSj_v * Npin_v + Npar_v ^ 2 * Npin_v) * |cj| := by
      have h1 := (Complex.abs_re_le_norm _).trans hred_E
      linarith only [h1, hE11_art, hcent_E]
    have hμdot_le : |refDot (refMu ν) β| ≤ Cpar := hμdot_bd.trans (by nlinarith only [hCpar, hμ1])
    unfold Cterm; rw [abs_mul]
    calc |refDot (refMu ν) β| * |(R10.pinX D.ha wPin P (profW' ν β) (S.reducedRes j E11Phi)).re|
        ≤ Cpar * ((NSj_v * Npin_v + Npar_v ^ 2 * Npin_v) * |cj|) :=
          mul_le_mul hμdot_le hpin_E (abs_nonneg _) hCpar.le
      _ = Cpar * (NSj_v * Npin_v + Npar_v ^ 2 * Npin_v) * |cj| := by ring
  -- Step 5: Bound burning term `|B|` via `uc8_hY_bound` + `refFa_y0FnNorm_le` + `phi_frame_weighted_norm`
  obtain ⟨C_h, hCh_eq⟩ : ∃ C_h : ℝ, C_h = 4 * Npar_v * (1 + C.M * a) * (a ^ (1 / 4 : ℝ) + 6 * √(C.M * a * Np_v)) := ⟨_, rfl⟩
  obtain ⟨C_y0, hCy0_eq⟩ : ∃ C_y0 : ℝ, C_y0 = Npin_v * Np_v + (4 * Np_v + 20 * Np_v * √(C.M * a * Np_v) + 10) := ⟨_, rfl⟩
  have hCh_nn : 0 ≤ C_h := by rw [hCh_eq]; positivity
  have hCy0_nn : 0 ≤ C_y0 := by rw [hCy0_eq]; positivity
  have hB_bd : |B| ≤ (NSj_v + Npar_v ^ 2) * (C_h * C_y0 + (3 * Npin' + 40 * Npin' ^ 2)) * |cj| := by
    have hcold_sqE : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-C.M) P), √(E x) ≤ P ^ (-6 : ℝ) := fun x hx => by
      calc √(E x) ≤ √(P ^ (-12 : ℝ)) := Real.sqrt_le_sqrt (hcold_E x hx).1
        _ = √((P ^ (-6 : ℝ)) ^ 2) := by
            rw [show (P ^ (-6 : ℝ)) ^ 2 = P ^ ((-6 : ℝ) * 2) by rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le]; norm_num]
            norm_num
        _ = P ^ (-6 : ℝ) := Real.sqrt_sq (Real.rpow_nonneg hP0.le _)
    have hFa_y0 : y0FnNorm a P C.M E (refFaU ν β) (refFaV ν β) ≤
        (4 * Np_v + 20 * Np_v * √(C.M * a * Np_v) + 10) * P :=
      refFa_y0FnNorm_le ha1 hP8 hCM10 hCf hcf hNpa hlogP10 hlogP_a hηh_logP hM_cf hCf_P14
        haM_half hH.1.2.1 hcutM_lo hcutMp_2 hcold_sqE hhot_sqrtEf hhot_Fa hEc hf'c hEf_pos
        hE_glob (fun x hx hη hx2 => (hH.2.2.1.1 x hx hη hx2).2) hH.2.2.2.2.2.2.2.2.2
    have hphi_y0 : y0FnNorm a P C.M E φu φv ≤ C_y0 * P * |cj| := by
      have pFaU : PolyGrowth (refFaU ν β) :=
        ⟨Np_v * P, 1, fun x hx => by rw [pow_one]; exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hH.2.2.2.2.2.2.2.2.2 x hx)⟩
      have pχu : PolyGrowth (S.chiU j) := pφu.sub (pFaU.const_mul cj)
      have hχu_c : ContinuousOn (S.chiU j) (Ici 0) := hφu_c.sub (continuousOn_const.mul hFa_sm.1.continuous.continuousOn)
      have hχv_c : ContinuousOn (S.chiV j) (Ici 0) := hφv_c.sub (continuousOn_const.mul hFa_sm.2.continuous.continuousOn)
      have hi_E : ∀ (u : ℝ → ℝ), ContinuousOn u (Ici 0) → PolyGrowth u →
          IntegrableOn (fun x => (√(E x) * u x) ^ 2 * gw a x) (Ioi 0) := fun u huc pu =>
        (((pu.pow 2).integrableOn ha0 (huc.pow 2)).const_mul (6 * P ^ 2)).mono'
          ((((Real.continuous_sqrt.comp_continuousOn (hEc.mono Ioi_subset_Ici_self)).mul
            (huc.mono Ioi_subset_Ici_self)).pow 2).mul (continuous_gw a).continuousOn |>.aestronglyMeasurable measurableSet_Ioi)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le), mul_pow,
              Real.sq_sqrt (hEf_pos x (mem_Ioi.mp hx).le).2.le]
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hE_glob x (mem_Ioi.mp hx).le)
              (mul_nonneg (sq_nonneg (u x)) (gw_pos a x).le)))
      have hsub := y0FnNorm_sub_smul_le (a := a) (P := P) (M := C.M) (c := -cj) (E := E)
        (u₁ := S.chiU j) (v₁ := S.chiV j) (u₂ := refFaU ν β) (v₂ := refFaV ν β)
        ha0 hP1 (by linarith only [hCM10]) (by linarith only [hcutM_lo])
        hEc hχu_c hχv_c hFa_sm.1.continuous.continuousOn hFa_sm.2.continuous.continuousOn
        (hi_E (S.chiU j) hχu_c pχu) (hi_E (refFaU ν β) hFa_sm.1.continuous.continuousOn pFaU)
      have heq_u : (fun x => S.chiU j x - (-cj) * refFaU ν β x) = φu := funext fun x => by
        unfold FiveModeData.chiU; ring
      have heq_v : (fun x => S.chiV j x - (-cj) * refFaV ν β x) = φv := funext fun x => by
        unfold FiveModeData.chiV; ring
      rw [heq_u, heq_v, abs_neg] at hsub
      have h1 : Npin_v * ϖj * |cj| ≤ Npin_v * Np_v * P * |cj| := by
        have hϖ_le' : ϖj ≤ Np_v * P := hϖ_le
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hϖ_le' (show 0 ≤ Npin_v by positivity)) (abs_nonneg cj)
        linarith only [hm, show Npin_v * (Np_v * P) * |cj| = Npin_v * Np_v * P * |cj| by ring]
      have h2 : |cj| * y0FnNorm a P C.M E (refFaU ν β) (refFaV ν β) ≤
          (4 * Np_v + 20 * Np_v * √(C.M * a * Np_v) + 10) * P * |cj| := by
        have hm := mul_le_mul_of_nonneg_left hFa_y0 (abs_nonneg cj)
        linarith only [hm, show |cj| * ((4 * Np_v + 20 * Np_v * √(C.M * a * Np_v) + 10) * P) =
          (4 * Np_v + 20 * Np_v * √(C.M * a * Np_v) + 10) * P * |cj| by ring]
      rw [hCy0_eq]; linarith only [hsub, hchi_y0, h1, h2]
    have hphi_wx2 : x2Norm a (fun x => (1 + x) * φu x) (fun x => (1 + x) * φv x) ≤
        (3 * Npin' + 40 * Npin' ^ 2) * √P * |cj| :=
      phi_frame_weighted_norm ha5 hP8 hP_ea (by linarith only [C.hH]) hNpin'_ge1 hϖ_ge1 hϖ_le_pin
        hφu_c hφv_c (hpin2_phi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hsqP_pos.le) (abs_nonneg _)))
        (fun x hx => ⟨(hhot_phi x hx).1, (hhot_phi x hx).2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hϖ_ge1])) (abs_nonneg _))
          (by linarith only [hx]))⟩)
    have hi_1x : IntegrableOn (fun x => (((1 + x) * φu x) ^ 2 + ((1 + x) * φv x) ^ 2) * gw a x) (Ioi 0) :=
      (((((PolyGrowth.const 1).add PolyGrowth.id').mul pφu).pow 2).add
        ((((PolyGrowth.const 1).add PolyGrowth.id').mul pφv).pow 2)).integrableOn ha0
        ((((continuousOn_const.add continuousOn_id).mul hφu_c).pow 2).add
          (((continuousOn_const.add continuousOn_id).mul hφv_c).pow 2))
    have hi_Eφu : IntegrableOn (fun x => (√(E x) * φu x) ^ 2 * gw a x) (Ioi 0) :=
      (((pφu.pow 2).integrableOn ha0 (hφu_c.pow 2)).const_mul (6 * P ^ 2)).mono'
        ((((Real.continuous_sqrt.comp_continuousOn (hEc.mono Ioi_subset_Ici_self)).mul
          (hφu_c.mono Ioi_subset_Ici_self)).pow 2).mul (continuous_gw a).continuousOn |>.aestronglyMeasurable measurableSet_Ioi)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le), mul_pow,
            Real.sq_sqrt (hEf_pos x (mem_Ioi.mp hx).le).2.le]
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hE_glob x (mem_Ioi.mp hx).le)
            (mul_nonneg (sq_nonneg (φu x)) (gw_pos a x).le)))
    have hh_bd : xNorm a hPhi ≤ (C_h * C_y0 + (3 * Npin' + 40 * Npin' ^ 2)) * P * |cj| := by
      have hh1 := uc8_hY_bound ha1 hP8 hCM10 hCf hcf hNpa (by linarith only [hNpar]) hlogP10 hlogP_a
        hηh_logP hM_cf hCf_P14 haM_half hH.1.2.1 hcutM_lo hcutMp_2 hcold_sqE hhot_sqrtEf h4Npar
        hEc hEf_pos hE_glob (fun x hx hη hx2 => (hH.2.2.1.1 x hx hη hx2).2)
        hEdot_m hEfdot_m hEdot_strip hEdot_cold hEdot_hot hφu_c hφv_c hi_1x hi_Eφu
      have h1 : C_h * y0FnNorm a P C.M E φu φv ≤ C_h * C_y0 * P * |cj| := by
        have hm := mul_le_mul_of_nonneg_left hphi_y0 hCh_nn
        linarith only [hm, show C_h * (C_y0 * P * |cj|) = C_h * C_y0 * P * |cj| by ring]
      have hP3_1 : P ^ (-3 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg hP0.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hP1 (by norm_num))
      have h2 : P ^ (-3 : ℝ) * x2Norm a (fun x => (1 + x) * φu x) (fun x => (1 + x) * φv x) ≤
          (3 * Npin' + 40 * Npin' ^ 2) * P * |cj| := by
        have hNpin'_nn : 0 ≤ Npin' := by linarith only [hNpin'_ge1]
        have hm1 := mul_le_mul hP3_1 hphi_wx2 (x2Norm_nonneg _ _ _) zero_le_one
        rw [one_mul] at hm1
        have hm2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqP_le_P (show 0 ≤ 3 * Npin' + 40 * Npin' ^ 2 by positivity)) (abs_nonneg cj)
        exact hm1.trans hm2
      rw [← hCh_eq] at hh1
      linarith only [hh1, h1, h2]
    have hred_B := reducedRes_pinX_central_bound S hj hν23 ha5 hP0 hμ0 hμa10 hlam_j hlam_amp
      (fun i hi => (hcent_par i hi).2.1) BurnPhi
    have hhPhi_norm' : ‖R10.toLpOU a (fun x => (hPhi x : ℂ))‖ = xNorm a hPhi := hhPhi_norm
    have hB_art : ‖R10.pinX D.ha wPin P (profW' ν β) (S.artRedInv' j BurnPhi)‖ ≤ NSj_v / P * xNorm a hPhi := by
      rw [← hhPhi_norm']
      exact hSj_burn (R10.toLpOU a (fun x => (hPhi x : ℂ)))
    have hpsi_B : ∀ i ∈ centralModes, ‖S.psi i BurnPhi‖ ≤ Npar_v / P * xNorm a hPhi := fun i hi => by
      rw [← hhPhi_norm']
      exact (hcent_par i hi).2.2 (R10.toLpOU a (fun x => (hPhi x : ℂ)))
    have hcent_B : (4 / a) * (Npar_v / P) * (‖S.psi .weak BurnPhi‖ + ‖S.psi .amp BurnPhi‖) ≤
        Npar_v ^ 2 / P * xNorm a hPhi := by
      have hsum := add_le_add (hpsi_B .weak (by simp [centralModes])) (hpsi_B .amp (by simp [centralModes]))
      have hfac : 8 / (a * P) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [ha5, hP8]
      calc (4 / a) * (Npar_v / P) * (‖S.psi .weak BurnPhi‖ + ‖S.psi .amp BurnPhi‖)
          ≤ (4 / a) * (Npar_v / P) * (Npar_v / P * xNorm a hPhi + Npar_v / P * xNorm a hPhi) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (8 / (a * P)) * (Npar_v ^ 2 / P * xNorm a hPhi) := by ring
        _ ≤ 1 * (Npar_v ^ 2 / P * xNorm a hPhi) := mul_le_mul_of_nonneg_right hfac (mul_nonneg (by positivity) (xNorm_nonneg _ _))
        _ = Npar_v ^ 2 / P * xNorm a hPhi := one_mul _
    have hpin_B : |B| ≤ (NSj_v + Npar_v ^ 2) / P * xNorm a hPhi := by
      have h1 := (Complex.abs_re_le_norm _).trans hred_B
      have hr : NSj_v / P * xNorm a hPhi + Npar_v ^ 2 / P * xNorm a hPhi = (NSj_v + Npar_v ^ 2) / P * xNorm a hPhi := by ring
      unfold B; linarith only [h1, hB_art, hcent_B, hr]
    have hstep := hpin_B.trans (mul_le_mul_of_nonneg_left hh_bd (by positivity))
    have hcancel : (NSj_v + Npar_v ^ 2) / P * ((C_h * C_y0 + (3 * Npin' + 40 * Npin' ^ 2)) * P * |cj|) =
        (NSj_v + Npar_v ^ 2) * (C_h * C_y0 + (3 * Npin' + 40 * Npin' ^ 2)) * |cj| := by
      field_simp [hP0.ne']
    rwa [hcancel] at hstep
  -- Step 6: Combine via `UnstableForcing.kappa_bound`
  have hκ_eq : uc8Kappa PF β hβ j =
      (refDot (fun β' => pinFnAt wPin ν β' φu φv) β + (A + B + Cterm)) / cj := by
    unfold uc8Kappa
    dsimp only
    rw [show (R10.pinX D.ha wPin P (profW' ν β) (S.reducedRes j LdotPhi)).re = A + B + Cterm from hell_split]
  have hκ_bd := kappa_bound hcj_ne hκ_eq hdEll_bd hA_bd hB_bd hC_bd
  have hN3_nn : 0 ≤ (NSj_v + Npar_v ^ 2) * (C_h * C_y0 + (3 * Npin' + 40 * Npin' ^ 2)) := by
    have : 0 ≤ Npin' := by linarith only [hNpin'_ge1]
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg hCh_nn hCy0_nn) (by positivity))
  have hN4_nn : 0 ≤ Cpar * (NSj_v * Npin_v + Npar_v ^ 2 * Npin_v) := by positivity
  have hN3_P := le_mul_of_one_le_right hN3_nn hP1
  have hN4_P := le_mul_of_one_le_right hN4_nn hP1
  have hfinal : |uc8Kappa PF β hβ j| ≤
      ((3 * NpinD_v + 3) + (3 + Cpar) * (NSj_v * Npin_v + Npar_v ^ 2 * Npin_v) +
        (NSj_v + Npar_v ^ 2) * (C_h * C_y0 + (3 * Npin' + 40 * Npin' ^ 2))) * P := by
    linarith only [hκ_bd, hN3_P, hN4_P,
      show (3 * NpinD_v + 3) * P + 3 * (NSj_v * Npin_v + Npar_v ^ 2 * Npin_v) * P +
          (NSj_v + Npar_v ^ 2) * (C_h * C_y0 + (3 * Npin' + 40 * Npin' ^ 2)) * P +
          Cpar * (NSj_v * Npin_v + Npar_v ^ 2 * Npin_v) * P =
        ((3 * NpinD_v + 3) + (3 + Cpar) * (NSj_v * Npin_v + Npar_v ^ 2 * Npin_v) +
          (NSj_v + Npar_v ^ 2) * (C_h * C_y0 + (3 * Npin' + 40 * Npin' ^ 2))) * P by ring]
  rw [hCh_eq, hCy0_eq] at hfinal
  exact hfinal

set_option maxHeartbeats 600000 in
/-- Polynomial dominance helper for `uc8_kappa_of` (opaque parameters for zero `whnf` blowup). -/
private lemma uc8_kappa_poly_dom {a Cpar CM : ℝ} {Np Npar Npin NSj NpinD : PosPoly}
    (ha1 : 1 ≤ a) (hCpar : 0 < Cpar) (hCM15 : 15 ≤ CM) :
    let Np_v := Np.eval a
    let Npar_v := max (Npar.eval a) 1
    let Npin_v := max (Npin.eval a) 1
    let NSj_v := max (NSj.eval a) 1
    let NpinD_v := max (NpinD.eval a) 1
    let Npin' : ℝ := max Npin_v Np_v
    let C_h : ℝ := 4 * Npar_v * (1 + CM * a) * (a ^ (1 / 4 : ℝ) + 6 * √(CM * a * Np_v))
    let C_y0 : ℝ := Npin_v * Np_v + (4 * Np_v + 20 * Np_v * √(CM * a * Np_v) + 10)
    let Dmax : ℕ := 3 * max Npin.deg Np.deg + 3 * Npar.deg + NSj.deg + NpinD.deg + 6
    let B0 : ℝ := 1 + max (Npin.eval 1) (Np.eval 1) + Npar.eval 1 + NSj.eval 1 + NpinD.eval 1 + Cpar + CM
    ((3 * NpinD_v + 3) + (3 + Cpar) * (NSj_v * Npin_v + Npar_v ^ 2 * Npin_v) +
      (NSj_v + Npar_v ^ 2) * (C_h * C_y0 + (3 * Npin' + 40 * Npin' ^ 2))) ≤
      (100000 * B0 ^ 9) * a ^ Dmax := by
  intro Np_v Npar_v Npin_v NSj_v NpinD_v Npin' C_h C_y0 Dmax B0
  suffices h : ∀ (Np_o Npar_o Npin_o NSj_o NpinD_o Npin'_o C_ho C_y0o B0_o K_o : ℝ) (dp_o Dmax_o : ℕ),
      0 < Np_o → 1 ≤ Npar_o → 1 ≤ Npin_o → 1 ≤ NSj_o → 1 ≤ NpinD_o →
      Npin'_o = max Npin_o Np_o →
      C_ho = 4 * Npar_o * (1 + CM * a) * (a ^ (1 / 4 : ℝ) + 6 * √(CM * a * Np_o)) →
      C_y0o = Npin_o * Np_o + (4 * Np_o + 20 * Np_o * √(CM * a * Np_o) + 10) →
      1 ≤ B0_o → K_o = 100000 * B0_o ^ 9 →
      dp_o = max Npin.deg Np.deg →
      Dmax_o = 3 * dp_o + 3 * Npar.deg + NSj.deg + NpinD.deg + 6 →
      Np_o ≤ B0_o * a ^ dp_o → Npin_o ≤ B0_o * a ^ dp_o →
      Npar_o ≤ B0_o * a ^ Npar.deg → NSj_o ≤ B0_o * a ^ NSj.deg → NpinD_o ≤ B0_o * a ^ NpinD.deg →
      Cpar ≤ B0_o → CM ≤ B0_o →
      ((3 * NpinD_o + 3) + (3 + Cpar) * (NSj_o * Npin_o + Npar_o ^ 2 * Npin_o) +
        (NSj_o + Npar_o ^ 2) * (C_ho * C_y0o + (3 * Npin'_o + 40 * Npin'_o ^ 2))) ≤ K_o * a ^ Dmax_o by
    have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
    have hB1 : 1 ≤ B0 := by
      have := Npin.eval_pos zero_le_one; have := Np.eval_pos zero_le_one
      have := Npar.eval_pos zero_le_one; have := NSj.eval_pos zero_le_one; have := NpinD.eval_pos zero_le_one
      linarith [le_max_left (Npin.eval 1) (Np.eval 1), hCpar, hCM15]
    have hB0_pos : 0 < B0 := lt_of_lt_of_le zero_lt_one hB1
    exact h Np_v Npar_v Npin_v NSj_v NpinD_v Npin' C_h C_y0 B0 (100000 * B0 ^ 9) (max Npin.deg Np.deg) Dmax
      (Np.eval_pos ha0.le) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
      rfl rfl rfl hB1 rfl rfl rfl
      ((PosPoly.eval_le_eval_one_mul_pow Np ha1).trans (mul_le_mul (by
        have := Npin.eval_pos zero_le_one; have := Npar.eval_pos zero_le_one
        have := NSj.eval_pos zero_le_one; have := NpinD.eval_pos zero_le_one
        linarith [le_max_right (Npin.eval 1) (Np.eval 1), hCpar, hCM15])
        (pow_le_pow_right₀ ha1 (le_max_right _ _)) (by positivity) hB0_pos.le))
      (max_le ((PosPoly.eval_le_eval_one_mul_pow Npin ha1).trans (mul_le_mul (by
        have := Np.eval_pos zero_le_one; have := Npar.eval_pos zero_le_one
        have := NSj.eval_pos zero_le_one; have := NpinD.eval_pos zero_le_one
        linarith [le_max_left (Npin.eval 1) (Np.eval 1), hCpar, hCM15])
        (pow_le_pow_right₀ ha1 (le_max_left _ _)) (by positivity) hB0_pos.le))
        (one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ ha1)))
      (max_le ((PosPoly.eval_le_eval_one_mul_pow Npar ha1).trans (mul_le_mul_of_nonneg_right (by
        have := Npin.eval_pos zero_le_one; have := Np.eval_pos zero_le_one
        have := NSj.eval_pos zero_le_one; have := NpinD.eval_pos zero_le_one
        linarith [le_max_left (Npin.eval 1) (Np.eval 1), hCpar, hCM15]) (by positivity)))
        (one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ ha1)))
      (max_le ((PosPoly.eval_le_eval_one_mul_pow NSj ha1).trans (mul_le_mul_of_nonneg_right (by
        have := Npin.eval_pos zero_le_one; have := Np.eval_pos zero_le_one
        have := Npar.eval_pos zero_le_one; have := NpinD.eval_pos zero_le_one
        linarith [le_max_left (Npin.eval 1) (Np.eval 1), hCpar, hCM15]) (by positivity)))
        (one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ ha1)))
      (max_le ((PosPoly.eval_le_eval_one_mul_pow NpinD ha1).trans (mul_le_mul_of_nonneg_right (by
        have := Npin.eval_pos zero_le_one; have := Np.eval_pos zero_le_one
        have := Npar.eval_pos zero_le_one; have := NSj.eval_pos zero_le_one
        linarith [le_max_left (Npin.eval 1) (Np.eval 1), hCpar, hCM15]) (by positivity)))
        (one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ ha1)))
      (by have := Npin.eval_pos zero_le_one; have := Np.eval_pos zero_le_one
          have := Npar.eval_pos zero_le_one; have := NSj.eval_pos zero_le_one; have := NpinD.eval_pos zero_le_one
          linarith [le_max_left (Npin.eval 1) (Np.eval 1), hCM15])
      (by have := Npin.eval_pos zero_le_one; have := Np.eval_pos zero_le_one
          have := Npar.eval_pos zero_le_one; have := NSj.eval_pos zero_le_one; have := NpinD.eval_pos zero_le_one
          linarith [le_max_left (Npin.eval 1) (Np.eval 1), hCpar])
  intro Np_v Npar_v Npin_v NSj_v NpinD_v Npin' C_h C_y0 B0 K_coef dp Dmax
    hNp_pos hNpar_1 hNpin_1 hNSj_1 hNpinD_1 hNpin'_eq hCh_eq hCy0_eq hB1 hK_eq hdp_eq hDmax_eq
    hNp_le hNpin_le hNpar_le hNSj_le hNpinD_le hCpar_le hCM_le
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hB0_pos : 0 < B0 := lt_of_lt_of_le zero_lt_one hB1
  have hNpin'_ge1 : 1 ≤ Npin' := by rw [hNpin'_eq]; exact le_trans hNpin_1 (le_max_left _ _)
  have hNpin'_le : Npin' ≤ B0 * a ^ dp := by rw [hNpin'_eq]; exact max_le hNpin_le hNp_le
  have ha14 : a ^ (1 / 4 : ℝ) ≤ a :=
    (Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)).trans_eq (Real.rpow_one a)
  have hdom_mon : ∀ {k d : ℕ}, k ≤ 9 → d ≤ Dmax → B0 ^ k * a ^ d ≤ B0 ^ 9 * a ^ Dmax := fun hk hd =>
    mul_le_mul (pow_le_pow_right₀ hB1 hk) (pow_le_pow_right₀ ha1 hd) (by positivity) (by positivity)
  have hsq_rad : √(CM * a * Np_v) ≤ B0 * a ^ (dp + 1) := by
    have h1 : CM * a * Np_v ≤ (B0 * a ^ (dp + 1)) ^ 2 := by
      have hB12 : CM * B0 ≤ B0 ^ 2 := by nlinarith only [hCM_le, hB0_pos]
      have ha_p : a * a ^ dp ≤ a ^ (2 * (dp + 1)) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ ha1 (by omega)
      calc CM * a * Np_v ≤ CM * a * (B0 * a ^ dp) := mul_le_mul_of_nonneg_left hNp_le (by positivity)
        _ = (CM * B0) * (a * a ^ dp) := by ring
        _ ≤ B0 ^ 2 * a ^ (2 * (dp + 1)) := mul_le_mul hB12 ha_p (by positivity) (sq_nonneg _)
        _ = (B0 * a ^ (dp + 1)) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm (dp + 1) 2]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hCh_le : C_h ≤ 56 * B0 ^ 3 * a ^ (Npar.deg + dp + 2) := by
    have h1CM : 1 + CM * a ≤ 2 * B0 * a := by
      have h1 : (1 : ℝ) ≤ B0 * a := one_le_mul_of_one_le_of_one_le hB1 ha1
      have h2 : CM * a ≤ B0 * a := mul_le_mul_of_nonneg_right hCM_le ha0.le
      linarith only [h1, h2]
    have hbr : a ^ (1 / 4 : ℝ) + 6 * √(CM * a * Np_v) ≤ 7 * B0 * a ^ (dp + 1) := by
      have h1 : a ≤ B0 * a ^ (dp + 1) := by
        have ha_p : a ≤ a ^ (dp + 1) := by simpa only [pow_one] using pow_le_pow_right₀ ha1 (by omega : 1 ≤ dp + 1)
        exact ha_p.trans (le_mul_of_one_le_left (by positivity) hB1)
      linarith only [ha14, h1, hsq_rad]
    have h1 := mul_le_mul (mul_le_mul hNpar_le h1CM (by positivity) (by positivity)) hbr (by positivity) (by positivity)
    rw [hCh_eq]
    calc 4 * Npar_v * (1 + CM * a) * (a ^ (1 / 4 : ℝ) + 6 * √(CM * a * Np_v))
        = 4 * (Npar_v * (1 + CM * a) * (a ^ (1 / 4 : ℝ) + 6 * √(CM * a * Np_v))) := by ring
      _ ≤ 4 * (B0 * a ^ Npar.deg * (2 * B0 * a) * (7 * B0 * a ^ (dp + 1))) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 56 * B0 ^ 3 * (a ^ Npar.deg * a * a ^ (dp + 1)) := by ring
      _ = 56 * B0 ^ 3 * a ^ (Npar.deg + dp + 2) := by rw [← pow_succ, ← pow_add]; congr 2; omega
  have hCy0_le : C_y0 ≤ 35 * B0 ^ 2 * a ^ (2 * dp + 1) := by
    have h1 : Npin_v * Np_v ≤ B0 ^ 2 * a ^ (2 * dp + 1) := by
      have hm := mul_le_mul hNpin_le hNp_le hNp_pos.le (by positivity)
      have ha_p : a ^ dp * a ^ dp ≤ a ^ (2 * dp + 1) := by rw [← pow_add]; exact pow_le_pow_right₀ ha1 (by omega)
      calc Npin_v * Np_v ≤ B0 * a ^ dp * (B0 * a ^ dp) := hm
        _ = B0 ^ 2 * (a ^ dp * a ^ dp) := by ring
        _ ≤ B0 ^ 2 * a ^ (2 * dp + 1) := mul_le_mul_of_nonneg_left ha_p (sq_nonneg _)
    have h2 : 4 * Np_v ≤ 4 * B0 ^ 2 * a ^ (2 * dp + 1) := by
      have hB12 : B0 ≤ B0 ^ 2 := by nlinarith only [hB1]
      have ha_p : a ^ dp ≤ a ^ (2 * dp + 1) := pow_le_pow_right₀ ha1 (by omega)
      have hm := hNp_le.trans (mul_le_mul hB12 ha_p (by positivity) (sq_nonneg _))
      linarith only [hm]
    have h3 : 20 * Np_v * √(CM * a * Np_v) ≤ 20 * B0 ^ 2 * a ^ (2 * dp + 1) := by
      have hm := mul_le_mul hNp_le hsq_rad (Real.sqrt_nonneg _) (by positivity)
      have ha_p : a ^ dp * a ^ (dp + 1) = a ^ (2 * dp + 1) := by rw [← pow_add]; congr 1; omega
      calc 20 * Np_v * √(CM * a * Np_v) = 20 * (Np_v * √(CM * a * Np_v)) := by ring
        _ ≤ 20 * (B0 * a ^ dp * (B0 * a ^ (dp + 1))) := mul_le_mul_of_nonneg_left hm (by norm_num)
        _ = 20 * B0 ^ 2 * (a ^ dp * a ^ (dp + 1)) := by ring
        _ = 20 * B0 ^ 2 * a ^ (2 * dp + 1) := by rw [ha_p]
    have h4 : (10 : ℝ) ≤ 10 * B0 ^ 2 * a ^ (2 * dp + 1) := by
      have h1' : (1 : ℝ) ≤ B0 ^ 2 * a ^ (2 * dp + 1) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB1) (one_le_pow₀ ha1)
      linarith only [h1']
    rw [hCy0_eq]; linarith only [h1, h2, h3, h4]
  have hSj_par : NSj_v + Npar_v ^ 2 ≤ 2 * B0 ^ 2 * a ^ (NSj.deg + 2 * Npar.deg) := by
    have h1 : NSj_v ≤ B0 ^ 2 * a ^ (NSj.deg + 2 * Npar.deg) := by
      have hB12 : B0 ≤ B0 ^ 2 := by nlinarith only [hB1]
      exact hNSj_le.trans (mul_le_mul hB12 (pow_le_pow_right₀ ha1 (by omega)) (by positivity) (sq_nonneg _))
    have h2 : Npar_v ^ 2 ≤ B0 ^ 2 * a ^ (NSj.deg + 2 * Npar.deg) := by
      have hsq : Npar_v ^ 2 ≤ (B0 * a ^ Npar.deg) ^ 2 := pow_le_pow_left₀ (by linarith only [hNpar_1]) hNpar_le 2
      have heq : (B0 * a ^ Npar.deg) ^ 2 = B0 ^ 2 * a ^ (2 * Npar.deg) := by rw [mul_pow, ← pow_mul, mul_comm Npar.deg 2]
      rw [heq] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by omega)) (sq_nonneg _))
    linarith only [h1, h2]
  have hT1 : 3 * NpinD_v + 3 ≤ 10 * B0 ^ 9 * a ^ Dmax := by
    have hmon := hdom_mon (k := 1) (d := NpinD.deg) (by omega) (by omega)
    rw [pow_one] at hmon
    have h1 : (1 : ℝ) ≤ B0 ^ 9 * a ^ Dmax := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB1) (one_le_pow₀ ha1)
    linarith only [hNpinD_le, hmon, h1]
  have hT2 : (3 + Cpar) * (NSj_v * Npin_v + Npar_v ^ 2 * Npin_v) ≤ 100 * B0 ^ 9 * a ^ Dmax := by
    have h3C : 3 + Cpar ≤ 4 * B0 := by linarith only [hB1, hCpar_le]
    have hbr : NSj_v * Npin_v + Npar_v ^ 2 * Npin_v ≤ 2 * B0 ^ 3 * a ^ (NSj.deg + 2 * Npar.deg + dp) := by
      have heq : NSj_v * Npin_v + Npar_v ^ 2 * Npin_v = (NSj_v + Npar_v ^ 2) * Npin_v := by ring
      rw [heq]
      have hm := mul_le_mul hSj_par hNpin_le (by linarith only [hNpin_1]) (by positivity)
      calc (NSj_v + Npar_v ^ 2) * Npin_v
          ≤ 2 * B0 ^ 2 * a ^ (NSj.deg + 2 * Npar.deg) * (B0 * a ^ dp) := hm
        _ = 2 * B0 ^ 3 * (a ^ (NSj.deg + 2 * Npar.deg) * a ^ dp) := by ring
        _ = 2 * B0 ^ 3 * a ^ (NSj.deg + 2 * Npar.deg + dp) := by rw [← pow_add]
    have hbr_nn : 0 ≤ NSj_v * Npin_v + Npar_v ^ 2 * Npin_v := by
      have : 0 < NSj_v := by linarith only [hNSj_1]
      have : 0 < Npin_v := by linarith only [hNpin_1]
      have : 0 < Npar_v := by linarith only [hNpar_1]
      positivity
    have hm := mul_le_mul h3C hbr hbr_nn (by positivity)
    have hmon := hdom_mon (k := 4) (d := NSj.deg + 2 * Npar.deg + dp) (by omega) (by omega)
    calc (3 + Cpar) * (NSj_v * Npin_v + Npar_v ^ 2 * Npin_v)
        ≤ 4 * B0 * (2 * B0 ^ 3 * a ^ (NSj.deg + 2 * Npar.deg + dp)) := hm
      _ = 8 * (B0 ^ 4 * a ^ (NSj.deg + 2 * Npar.deg + dp)) := by ring
      _ ≤ 8 * (B0 ^ 9 * a ^ Dmax) := mul_le_mul_of_nonneg_left hmon (by norm_num)
      _ ≤ 100 * B0 ^ 9 * a ^ Dmax := by
          have : 0 ≤ B0 ^ 9 * a ^ Dmax := by positivity
          linarith only [this]
  have hT3 : (NSj_v + Npar_v ^ 2) * (C_h * C_y0 + (3 * Npin' + 40 * Npin' ^ 2)) ≤ 10000 * B0 ^ 9 * a ^ Dmax := by
    have hCh_nn : 0 ≤ C_h := by
      rw [hCh_eq]; have : 0 < Npar_v := by linarith only [hNpar_1]
      positivity
    have hCy0_nn : 0 ≤ C_y0 := by
      rw [hCy0_eq]; have : 0 < Npin_v := by linarith only [hNpin_1]
      positivity
    have hChCy0 : C_h * C_y0 ≤ 1960 * B0 ^ 5 * a ^ (Npar.deg + 3 * dp + 3) := by
      have hm := mul_le_mul hCh_le hCy0_le hCy0_nn (by positivity)
      calc C_h * C_y0 ≤ 56 * B0 ^ 3 * a ^ (Npar.deg + dp + 2) * (35 * B0 ^ 2 * a ^ (2 * dp + 1)) := hm
        _ = 1960 * B0 ^ 5 * (a ^ (Npar.deg + dp + 2) * a ^ (2 * dp + 1)) := by ring
        _ = 1960 * B0 ^ 5 * a ^ (Npar.deg + 3 * dp + 3) := by rw [← pow_add]; congr 2; omega
    have hquad : 3 * Npin' + 40 * Npin' ^ 2 ≤ 43 * B0 ^ 5 * a ^ (Npar.deg + 3 * dp + 3) := by
      have h1 : 3 * Npin' + 40 * Npin' ^ 2 ≤ 43 * Npin' ^ 2 := by nlinarith only [hNpin'_ge1]
      have hsq : Npin' ^ 2 ≤ B0 ^ 2 * a ^ (2 * dp) := by
        calc Npin' ^ 2 ≤ (B0 * a ^ dp) ^ 2 := pow_le_pow_left₀ (by linarith only [hNpin'_ge1]) hNpin'_le 2
          _ = B0 ^ 2 * a ^ (2 * dp) := by rw [mul_pow, ← pow_mul, mul_comm dp 2]
      have hB25 : B0 ^ 2 ≤ B0 ^ 5 := pow_le_pow_right₀ hB1 (by omega)
      have ha_p : a ^ (2 * dp) ≤ a ^ (Npar.deg + 3 * dp + 3) := pow_le_pow_right₀ ha1 (by omega)
      have h2 := hsq.trans (mul_le_mul hB25 ha_p (by positivity) (by positivity))
      linarith only [h1, h2]
    have hbr : C_h * C_y0 + (3 * Npin' + 40 * Npin' ^ 2) ≤ 2003 * B0 ^ 5 * a ^ (Npar.deg + 3 * dp + 3) := by
      linarith only [hChCy0, hquad]
    have hbr_nn : 0 ≤ C_h * C_y0 + (3 * Npin' + 40 * Npin' ^ 2) := by
      have : 0 < Npin' := by linarith only [hNpin'_ge1]
      positivity
    have hm := mul_le_mul hSj_par hbr hbr_nn (by positivity)
    have hmon := hdom_mon (k := 7) (d := NSj.deg + 3 * Npar.deg + 3 * dp + 3) (by omega) (by omega)
    calc (NSj_v + Npar_v ^ 2) * (C_h * C_y0 + (3 * Npin' + 40 * Npin' ^ 2))
        ≤ 2 * B0 ^ 2 * a ^ (NSj.deg + 2 * Npar.deg) * (2003 * B0 ^ 5 * a ^ (Npar.deg + 3 * dp + 3)) := hm
      _ = 4006 * (B0 ^ 7 * (a ^ (NSj.deg + 2 * Npar.deg) * a ^ (Npar.deg + 3 * dp + 3))) := by ring
      _ = 4006 * (B0 ^ 7 * a ^ (NSj.deg + 3 * Npar.deg + 3 * dp + 3)) := by rw [← pow_add]; congr 3; omega
      _ ≤ 4006 * (B0 ^ 9 * a ^ Dmax) := mul_le_mul_of_nonneg_left hmon (by norm_num)
      _ ≤ 10000 * B0 ^ 9 * a ^ Dmax := by
          have : 0 ≤ B0 ^ 9 * a ^ Dmax := by positivity
          linarith only [this]
  have hnn : 0 ≤ B0 ^ 9 * a ^ Dmax := by positivity
  rw [hK_eq]; linarith only [hT1, hT2, hT3, hnn]

set_option maxHeartbeats 800000 in
/-- **Proof of Lemma `uc8:kappa` (`DynStmtR5.uc8_kappa_statement'`)** chaining
`uc8_pinned_of`, `uc8_Sj_of`, `fimiv7_spectral_statement'`, `fimiv7_pinderivative_statement'`,
and the literal Parts III–IV `Need.*` predicates (note: requires ONLY `QualHypQ`, NOT `QualHypQ'`). -/
theorem uc8_kappa_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin)
    (hspec : fimiv7_spectral_statement' PF)
    (hpinD : fimiv7_pinderivative_statement' ν wPin)
    (hfive : Need.frozenallv4_five PF)
    (hkern : Need.frozenallv4_kernel PF)
    (hfk : ∀ C, Need.artificialv4_fullkernel PF C)
    (hfast : ∀ M₀ > 0, fasttransferv4_contour_boundedM_final PF M₀) :
    uc8_kappa_statement' PF := by
  intro hν23 hν1 Np ch Cf cf ηh Htarget hch hCf hcf hHt
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  obtain ⟨Kpin, hKpin_pos, hpin_K⟩ := uc8_pinned_of PF hfive hν23 hν1 Np ch Cf cf ηh Htarget hch hCf hcf hHt
  let Kstar : ℝ := max Kpin (max 15 (20 / cf + 2))
  refine ⟨Kstar, lt_of_lt_of_le hKpin_pos (le_max_left _ _), fun C hCH hCKin => ?_⟩
  have hCKin_pin : Kpin ≤ C.Kin := le_trans (le_max_left _ _) hCKin
  have hCM15 : 15 ≤ C.M := by have := C.hM_gt_Kin; have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hCKin; linarith
  have hM_cf : 20 / cf + 2 ≤ C.M := by have := C.hM_gt_Kin; have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hCKin; linarith
  have hCM10 : 10 ≤ C.M := by linarith only [hCM15]
  obtain ⟨Npin, βpin, _, hpin_all⟩ := hpin_K C hCH hCKin_pin
  obtain ⟨NSj, βSj, _, hSj_all⟩ := uc8_Sj_of PF C hspec hfive hkern (hfk C) hν23 hν1
  obtain ⟨NpinD, βpinD, _, hpinD_all⟩ := (hpinD hν12 hν1 PF.hwPin).2
  obtain ⟨_, _, _, βfive, _, _, _, hfive_all⟩ := hfive
  obtain ⟨_, Cpar, Npar, βfast, _, hCpar, _, hfast_all⟩ := hfast C.M (by linarith only [hCM15]) hν23 hν1
  obtain ⟨βreg, _, hreg_all⟩ := profile_baseline_large hν12 hν1
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  obtain ⟨βcold, _, hcold_all⟩ := cold_E_f_bound_M hν12 hν1 (by linarith only [hCM15])
  obtain ⟨βhot, _, hhot_all⟩ := hot_f_sqrtE_bound hν12 hν1
  obtain ⟨β0, hβ0_min, hβ0⟩ := uc8_kappa_thresholds (βmin := βmin) C hν23 hν1
    Np Npar Cf cf ηh βfive βfast βreg βsc βpin βSj (max βpinD 10) βcold βhot hCf hcf
    (fun β hβ => let h := hreg_all β hβ; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
    (fun β hβ => let h := hsc_all β hβ; ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩)
  let Dmax : ℕ := 3 * max Npin.deg Np.deg + 3 * Npar.deg + NSj.deg + NpinD.deg + 6
  let B0 : ℝ := 1 + max (Npin.eval 1) (Np.eval 1) + Npar.eval 1 + NSj.eval 1 + NpinD.eval 1 + Cpar + C.M
  have hB0_pos : 0 < B0 := by
    have := Npin.eval_pos zero_le_one; have := Np.eval_pos zero_le_one
    have := Npar.eval_pos zero_le_one; have := NSj.eval_pos zero_le_one; have := NpinD.eval_pos zero_le_one
    linarith [le_max_left (Npin.eval 1) (Np.eval 1), hCpar, hCM15]
  let K_coef : ℝ := 100000 * B0 ^ 9
  have hK_pos : 0 < K_coef := by positivity
  let N : PosPoly := polyDom K_coef hK_pos Dmax
  refine ⟨N, β0, hβ0_min, fun β hβ hβs hH j hj hQ => ?_⟩
  obtain ⟨hβfive, hβfast, hβreg, hβsc, hβpin, hβSj, hβpinD10, hβcold, hβhot,
    hlogP10, hCfK, hηh_logP, hCf_P14, h4M, haM_half, h4Npar, hH2_sm,
    hcut7K, hCK_c0, hcold_P, hhot_P, hNp_P1, h4K⟩ := hβ0 β hβs
  let a := refA ν β; let P := refP ν β; let μ := refMu ν β; let S := PF.five β hβ
  have hfive_b := hfive_all β hβ hβfive
  have hfast_b := hfast_all β hβ hβfast
  have hpin_b := hpin_all β hβ hβpin hH j hj hQ
  have hSj_b := hSj_all β hβ hβSj j hj
  obtain ⟨ha5, hP8, _, hP_ea, _, hlogP_a, hμ0, _, hEf_pos, _, hf'c, _, _, hEc, _, _, hhot_reg⟩ := hreg_all β hβreg
  have hsc_b := hsc_all β hβsc
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP8]
  have hμ1 : μ ≤ 1 := by
    have h3 : μ * P ^ (1 / ν) ≤ 1024 * a ^ 3 := hsc_b.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h5 : P ≤ P ^ (1 / ν) := by
      conv_lhs => rw [← Real.rpow_one P]
      exact Real.rpow_le_rpow_of_exponent_le hP1
        (by rw [one_div]; exact (one_le_inv₀ (by linarith only [hν23])).mpr hν1.le)
    have h8 : Real.exp (a / 2) ≤ P := hsc_b.2.2.2.2.2.2.2.1
    have h9 : (a / 2) ^ 5 / 120 ≤ Real.exp (a / 2) := by
      have := Real.pow_div_factorial_le_exp (a / 2) (by positivity) 5
      simpa [Nat.factorial] using this
    have h10 : 1024 * a ^ 3 ≤ (a / 2) ^ 5 / 120 := by
      have h11 : 1024 * 3840 ≤ a ^ 2 := by nlinarith only [ha5]
      have h12 := mul_le_mul_of_nonneg_left h11 (show 0 ≤ a ^ 3 by positivity)
      linarith only [h12, show (a / 2) ^ 5 / 120 = a ^ 3 * a ^ 2 / 3840 by ring]
    have hPν : 0 < P ^ (1 / ν) := Real.rpow_pos_of_pos hP0 _
    nlinarith only [h3, h5, h8, h9, h10, hPν]
  obtain ⟨a', ha'd, ha'_lo, ha'_hi, -⟩ := hsc_b.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨P', hP'd, hP'_bd, -⟩ := hsc_b.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hadot_bd : |refDot (refA ν) β| ≤ 3 := by
    unfold refDot; rw [ha'd.deriv, abs_le]; constructor <;> linarith only [ha'_lo, ha'_hi]
  have hcut7_le_K : cutPoint 7 P ≤ cutPoint C.K P := by
    unfold cutPoint
    have h1 : 7 * Real.log P - innerC0 ≤ C.K * Real.log P - innerC0 := by linarith only [hcut7K]
    linarith only [div_le_div_of_nonneg_right h1 hP0.le]
  have hcut1_le_K : 1 ≤ cutPoint C.K P := by unfold cutPoint; linarith only [div_nonneg hCK_c0 hP0.le]
  have hηh_CK : ηh ≤ C.K * Real.log P := by
    have hCK1 : 1 ≤ C.K := by
      have := C.hH; have := C.hKin_gt_prof; have := C.hKout_eq; have := C.hK_ge_out
      linarith [abs_nonneg innerC0]
    exact (le_abs_self ηh).trans (hηh_logP.trans (by nlinarith only [hCK1, hlogP10]))
  have hCf_hot : Cf * Real.exp (-(cf * (C.K * Real.log P - ηh))) ≤ 1 := by
    have hCK_ge_M : C.M ≤ C.K := by have := C.hK_ge_M; linarith [abs_nonneg innerC0, hCM10]
    have hcfK : 20 ≤ cf * C.K := by
      have h1 : 20 / cf ≤ C.K := by linarith only [hM_cf, hCK_ge_M]
      have h2 := mul_le_mul_of_nonneg_left h1 hcf.le
      rwa [show cf * (20 / cf) = 20 by field_simp [hcf.ne']] at h2
    have hexp_split : Real.exp (-(cf * (C.K * Real.log P - ηh))) ≤ Real.exp (cf * |ηh|) * P ^ (-20 : ℝ) := by
      rw [Real.rpow_def_of_pos hP0, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 := le_abs_self ηh
      have h2 : 20 * Real.log P ≤ cf * C.K * Real.log P := mul_le_mul_of_nonneg_right hcfK (by linarith only [hlogP10])
      nlinarith only [h1, h2, hcf]
    have hCf_le : Cf * Real.exp (cf * |ηh|) ≤ P ^ (1 / 4 : ℝ) := by
      have : 0 ≤ Cf * Real.exp (cf * |ηh|) := by positivity
      linarith only [hCf_P14, this]
    calc Cf * Real.exp (-(cf * (C.K * Real.log P - ηh)))
        ≤ Cf * (Real.exp (cf * |ηh|) * P ^ (-20 : ℝ)) := mul_le_mul_of_nonneg_left hexp_split hCf.le
      _ = (Cf * Real.exp (cf * |ηh|)) * P ^ (-20 : ℝ) := by ring
      _ ≤ P ^ (1 / 4 : ℝ) * P ^ (-20 : ℝ) := mul_le_mul_of_nonneg_right hCf_le (Real.rpow_nonneg hP0.le _)
      _ = P ^ ((1 / 4 : ℝ) + -20) := by rw [← Real.rpow_add hP0]
      _ ≤ P ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
      _ = 1 := Real.rpow_zero P
  have ⟨hE_glob, _⟩ := profile_E_Ef_global hν12 hν1 ha5 hP8 hCf hcf hH hEf_pos
    (fun x hx => (hhot_reg x hx).2.2) hCfK hH2_sm hcut7_le_K hcut1_le_K hηh_CK hCf_hot
    (Real.exp_le_one_iff.mpr (by nlinarith only [hcf, hP0]))
  have hcutM_lo : 1 / 2 ≤ cutPoint (-C.M) P := (hcold_all β hβcold).1
  have hcutMp_2 : cutPoint C.M P ≤ 2 := by
    unfold cutPoint
    have h1 : C.M * Real.log P - innerC0 ≤ P / 4 := by
      have := neg_le_abs innerC0; linarith only [h4M, this]
    have h2 : (C.M * Real.log P - innerC0) / P ≤ 1 / 4 := (div_le_iff₀ hP0).mpr (by linarith only [h1])
    linarith only [h2]
  have hcold_E : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-C.M) P), profEvalE ν β x ≤ P ^ (-12 : ℝ) ∧ profF ν β x ≤ 2 * P := by
    intro x hx
    obtain ⟨hE1, hf1⟩ := (hcold_all β hβcold).2.2 x hx
    refine ⟨?_, hf1⟩
    have h1 : 2 * Real.exp (14 - innerC0) * P ^ (2 - C.M) ≤ P ^ (1 : ℝ) * P ^ (2 - C.M) := by
      rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hcold_P (Real.rpow_nonneg hP0.le _)
    have h2 : P ^ (1 : ℝ) * P ^ (2 - C.M) = P ^ (3 - C.M) := by rw [← Real.rpow_add hP0]; congr 1; ring
    have h3 : P ^ (3 - C.M) ≤ P ^ (-12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hCM15])
    exact hE1.trans (h1.trans (h2 ▸ h3))
  have hhot_sqrtEf : ∀ x ≥ 2, √(profEvalE ν β x) * profF ν β x ≤ P ^ (-6 : ℝ) := fun x hx =>
    (hhot_all β hβhot x hx).trans hhot_P
  have hhot_Fa : ∀ x ≥ cutPoint C.M P, |refFaU ν β x| ≤ 5 * P * profF ν β x := fun x hx =>
    (hhot_reg x ((cutPoint_mono hP1 (by linarith only [hCM10])).trans hx)).1
  -- Unpack `hfast_b`
  obtain ⟨_, ⟨hμdot_bd, hEdot_m, hEfdot_m, _, hEdot_strip_all, hEdot_cold_all, hEdot_hot_all⟩,
    ⟨hphi_sm_all, hFaU_sm, hFaV_sm, _, _, _, _, _⟩, ⟨hcent_par_raw, _, _, _⟩⟩ := hfast_b
  have hj_unst : j ∈ unstableModes := by
    simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp [unstableModes]
  have hlam_j : (9 / 10) * a ≤ S.eig j := by
    simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact hfive_b.2.2.2.2.2.2.1
    · linarith only [hfive_b.2.2.2.2.2.2.2.2.1, ha0]
  have hlam_amp : S.eig .amp ≤ 2 * ν⁻¹ * μ := hfive_b.2.2.2.2.1
  have hNpar_le1 : Npar.eval a ≤ max (Npar.eval a) 1 := le_max_left _ _
  have hNpin_le1 : Npin.eval a ≤ max (Npin.eval a) 1 := le_max_left _ _
  have hNSj_le1 : NSj.eval a ≤ max (NSj.eval a) 1 := le_max_left _ _
  have hNpinD_le1 : NpinD.eval a ≤ max (NpinD.eval a) 1 := le_max_left _ _
  have hpinD_bd : |refDot (fun β' => refP ν β' * pinFnAt wPin ν β' (S.phiU j) (S.phiV j)) β| ≤
      max (NpinD.eval a) 1 * (3 * P * |S.pinCoeff j|) := by
    have h1 := hpinD_all β ((le_max_left _ _).trans hβpinD10) (S.phiU j) (S.phiV j) (3 * P * |S.pinCoeff j|)
      ((hphi_sm_all j hj_unst).2.continuous.continuousOn)
      (fun x hx hη1 => by
        have hCK10 : 10 ≤ C.K := by
          have := C.hH; have := C.hKin_gt_prof; have := C.hKout_eq; have := C.hK_ge_out
          linarith [abs_nonneg innerC0]
        have hηZ : |etaCoord P x| ≤ C.K * Real.log P := hη1.trans (by nlinarith only [hCK10, hlogP10])
        exact le_trans (le_max_right _ _) (hpin_b.2.1 x hx hηZ))
    exact h1.trans (mul_le_mul_of_nonneg_right hNpinD_le1 (by positivity))
  have hcutK_le_2 : cutPoint C.K P ≤ 2 := by
    unfold cutPoint
    have h1 : C.K * Real.log P - innerC0 ≤ P / 4 := by
      have := neg_le_abs innerC0; linarith only [h4K, this]
    have h2 : (C.K * Real.log P - innerC0) / P ≤ 1 / 4 := (div_le_iff₀ hP0).mpr (by linarith only [h1])
    linarith only [h2]
  have hhot_phi : ∀ x ≥ 2, |S.phiU j x| ≤ P ^ (1 - C.H) * |S.pinCoeff j| * (1 + x) ∧
      |S.phiV j x| ≤ max (Npin.eval a) 1 * frameVarpi ν β (S.eig j) Np * |S.pinCoeff j| * (1 + x) := fun x hx => by
    have hηZ : C.K * Real.log P ≤ etaCoord P x := by
      have h1 : cutPoint C.K P ≤ x := hcutK_le_2.trans hx
      unfold cutPoint at h1; unfold etaCoord
      have h2 : C.K * Real.log P - innerC0 ≤ (x - 1) * P := (div_le_iff₀ hP0).mp (by linarith only [h1])
      linarith only [h2]
    have hp := hpin_b.2.2.2.2.2.2.2.2.1 x (by linarith only [hx]) hηZ
    refine ⟨le_trans (le_add_of_nonneg_right (abs_nonneg _)) hp.1,
      hp.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hNpin_le1 (by unfold frameVarpi; positivity)) (abs_nonneg _)) (by linarith only [hx]))⟩
  have h4Npar' : 4 * max (Npar.eval a) 1 ≤ P := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
    exact max_le h4Npar (by linarith only [hP8])
  have hcore := uc8_kappa_core PF C hβ hν23 ha5 hP8 hP_ea hlogP10 hlogP_a hμ0 hμ1 hCf hcf hCpar
    (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
    hCM15 hM_cf hηh_logP hCf_P14 haM_half h4Npar' hcutM_lo hcutMp_2 hNp_P1 hcold_E hhot_sqrtEf hhot_Fa
    hH hf'c hEc hEf_pos hE_glob hadot_bd hμdot_bd hP'd hP'_bd hEdot_m hEfdot_m
    (fun x hx hη => ⟨(hEdot_strip_all C.M (by linarith only [hCM15]) le_rfl x hx hη).1.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNpar_le1 (by positivity)) (hEf_pos x hx).2.le),
      (hEdot_strip_all C.M (by linarith only [hCM15]) le_rfl x hx hη).2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNpar_le1 (by positivity)) (hEf_pos x hx).2.le)⟩)
    (fun x hx => ⟨(hEdot_cold_all C.M (by linarith only [hCM15]) x hx).1.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNpar_le1 hP0.le) (hEf_pos x hx.1).2.le),
      (hEdot_cold_all C.M (by linarith only [hCM15]) x hx).2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNpar_le1 (sq_nonneg _)) (hEf_pos x hx.1).2.le)⟩)
    (fun x hx => ⟨(hEdot_hot_all x ((cutPoint_mono hP1 (by linarith only [hCM10])).trans hx)).1.trans
        (mul_le_mul_of_nonneg_right hNpar_le1 (hEf_pos x (by linarith only [hcutM_lo, cutPoint_mono hP1 (show -C.M ≤ C.M by linarith only [hCM10]), hx])).2.le),
      (hEdot_hot_all x ((cutPoint_mono hP1 (by linarith only [hCM10])).trans hx)).2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hNpar_le1 hP0.le) (by linarith only [hcutM_lo, cutPoint_mono hP1 (show -C.M ≤ C.M by linarith only [hCM10]), hx]))
          (hEf_pos x (by linarith only [hcutM_lo, cutPoint_mono hP1 (show -C.M ≤ C.M by linarith only [hCM10]), hx])).2.le)
          (hEf_pos x (by linarith only [hcutM_lo, cutPoint_mono hP1 (show -C.M ≤ C.M by linarith only [hCM10]), hx])).1.le)⟩)
    ⟨hFaU_sm, hFaV_sm⟩
    (fun i hi => ⟨(hcent_par_raw i hi).1.trans hNpar_le1,
      (hcent_par_raw i hi).2.1.trans (div_le_div_of_nonneg_right hNpar_le1 hP0.le),
      fun h => (hcent_par_raw i hi).2.2 h |>.trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hNpar_le1 hP0.le) (norm_nonneg h))⟩)
    hlam_amp hj hQ hlam_j (hphi_sm_all j hj_unst) hpin_b.1 hpinD_bd
    (hpin_b.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNpin_le1 (by unfold frameVarpi; positivity)) (abs_nonneg _)))
    (hpin_b.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNpin_le1 (Real.sqrt_nonneg _)) (abs_nonneg _)))
    (hpin_b.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNpin_le1 hP0.le) (abs_nonneg _)))
    (hpin_b.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNpin_le1 hP0.le) (abs_nonneg _)))
    (hpin_b.2.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNpin_le1 (sq_nonneg _)) (abs_nonneg _)))
    hhot_phi
    (fun g gu gv h1 h2 hf => (hSj_b.2.2.2.1 g gu gv h1 h2 hf).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hNSj_le1 hP0.le)
        (prepFnNorm_nonneg hP0.le (by
          have hKout0 : 0 ≤ C.Kout := by have := C.hH; have := C.hKin_gt_prof; have := C.hKout_eq; linarith [abs_nonneg innerC0]
          have := cutPoint_mono hP1 (show -C.M ≤ C.Kout by linarith only [hCM10, hKout0])
          linarith only [hcutM_lo, this]) gu gv)))
    (fun h => (hSj_b.2.2.2.2 h).2.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hNSj_le1 hP0.le) (norm_nonneg h)))
  have hdom := uc8_kappa_poly_dom (Np := Np) (Npar := Npar) (Npin := Npin) (NSj := NSj) (NpinD := NpinD) ha1 hCpar hCM15
  exact hcore.trans (mul_le_mul_of_nonneg_right (hdom.trans (polyDom_eval_ge hK_pos Dmax ha1)) hP0.le)


/-- **B2 Headline: Lemma `uc8:kappa` (`uc8_kappa_statement' Φ.PF`, paper line 27662)**,
discharged from any `hker : KernelWindow wPin ε` and `hν : ν⁻¹ < 1 + ε`. -/
theorem uc8_kappa_final {ν ε : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε) :
    uc8_kappa_statement' Φ.PF :=
  uc8_kappa_final_of Φ.PF
    (ThermoBlowup.Dyn.VIIA.fimiv7_spectral_proved Φ.PF)
    (ThermoBlowup.Dyn.VIIA.fimiv7_pinderivative_proved ν wPin)
    (K.frozenallv4_five_final Φ)
    (hker.frozenKer hν defaultCutsData)
    (fun C => hker.artFullVIIB hν C)
    (fun _ hM₀ => fasttransferv4_contour_boundedM_final_proved Φ hM₀)

/-- `uc8_kappa_final` specialized at `K.kernelEpsStar`. -/
theorem uc8_kappa_final_at_kernelEpsStar {ν : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hν : ν⁻¹ < 1 + K.kernelEpsStar) :
    uc8_kappa_statement' Φ.PF :=
  uc8_kappa_final Φ (K.kernelWindow_at_kernelEpsStar Φ.hwPin) hν

end KappaFinal

end ThermoBlowup.Dyn.Final.B
