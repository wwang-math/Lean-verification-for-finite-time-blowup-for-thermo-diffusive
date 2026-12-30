/-
Copyright (c) 2026. All rights reserved.

The weak (stable) central row, part 6: the sizes of the direct inputs for a row with
`|λ| ≤ K_S(a + 1)⁶/P`, under `FinHyp` (with the amplitude data `K_A = 0`, `λ = 0` as placeholders):
`X ≤ 10⁸(1 + K_S)R³/P`, `U_w ≤ 5·10¹⁰(1 + K_S)R⁴√P`, `S̄_w ≤ 4·10¹¹(1 + K_S)R⁵√P`,
`Σ̄_w ≤ 1.3·10²⁸(1 + M₄)(1 + K_S)R⁷/P`, `K̄_w ≤ 1.4·10³⁵(1 + M₄)(1 + K_S)R⁸/(P√P)`.
-/
import ThermoBlowup.ActualW5

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

section WeakSizes

variable {a ν μ P Cq K KN Np lamS KS : ℝ}

/-- `|λ_s| ≤ 1`. -/
lemma FinHyp.lamS_le (h : FinHyp a ν μ P Cq K 0 KN 0 Np) (hKS : 0 ≤ KS)
    (hPS : (1 + KS) * (a + 1) ^ 6 ≤ P) (hlS : |lamS| ≤ KS * (a + 1) ^ 6 / P) : |lamS| ≤ 1 := by
  have hP0 := h.P0
  refine hlS.trans ?_
  rw [div_le_one hP0]
  have : KS * (a + 1) ^ 6 ≤ (1 + KS) * (a + 1) ^ 6 :=
    mul_le_mul_of_nonneg_right (by linarith) (by have := h.A1; positivity)
  linarith

/-- `X ≤ 10⁸(1 + K_S)R³/P`. -/
lemma FinHyp.Xw_le (h : FinHyp a ν μ P Cq K 0 KN 0 Np) (hKS : 0 ≤ KS)
    (hlS : |lamS| ≤ KS * (a + 1) ^ 6 / P) :
    clX a ν P Cq lamS Np ≤ 10 ^ 8 * (1 + KS) * finR a Cq K 0 KN ^ 3 / P := by
  obtain ⟨hR1, -, -, -, hN, -, -, -⟩ := h.R_bounds
  obtain ⟨-, hEP⟩ := h.Ec_R
  have hR6 := h.R_poly (k := 6) (by norm_num)
  have hinv := h.inv_νPm
  have hμ := h.μ_le
  set R := finR a Cq K 0 KN with hRdef
  have hP0 := h.P0
  have hμ0 := h.μ0
  have hA := h.A1
  have ha0 := h.a0
  have hR0 : 0 ≤ R := by linarith
  have hA6R : (a + 1) ^ 6 ≤ R := by
    have : (a + 1) ^ 6 ≤ 10 ^ 14 * (a + 1) ^ 6 := le_mul_of_one_le_left (by positivity) (by norm_num)
    linarith
  have ha6R : a ^ 6 ≤ R := le_trans (pow_le_pow_left₀ ha0.le (by linarith) 6) hA6R
  have hL1 := h.L1
  have hL2 := h.L2
  have hN0 : 0 ≤ 1 + Np ^ 2 := by positivity
  -- the numerator
  have k1 : |lamS| * (1 + Np ^ 2) ≤ KS * (a + 1) ^ 6 / P * R :=
    mul_le_mul hlS hN hN0 (by positivity)
  have k1' : KS * (a + 1) ^ 6 / P * R ≤ KS * R ^ 2 / P := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hP0]
    have := mul_le_mul_of_nonneg_left hA6R hKS
    nlinarith
  have hEc0 : 0 ≤ Cq * P ^ 2 * exp (-(100 * log P)) := by have := h.hCq; positivity
  have k2 : Cq * P ^ 2 * exp (-(100 * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2) ≤
      R * μ * 3 * R := by
    have h1 : 1 + ν⁻¹ ≤ 3 := by linarith
    have h2 : Cq * P ^ 2 * exp (-(100 * log P)) * P * (1 + ν⁻¹) ≤ R * μ * 3 :=
      mul_le_mul hEP h1 (by linarith) (by positivity)
    exact mul_le_mul h2 hN hN0 (by positivity)
  have k2' : R * μ * 3 * R ≤ 3 * 10 ^ 5 * R ^ 3 / P := by
    have h1 : μ ≤ 10 ^ 5 * R / P := hμ.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha6R (by norm_num)) hP0.le)
    have h2 : R * μ * 3 * R = 3 * R ^ 2 * μ := by ring
    rw [h2]
    calc 3 * R ^ 2 * μ ≤ 3 * R ^ 2 * (10 ^ 5 * R / P) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 3 * 10 ^ 5 * R ^ 3 / P := by ring
  have hnum : |lamS| * (1 + Np ^ 2) + Cq * P ^ 2 * exp (-(100 * log P)) * P * (1 + ν⁻¹) *
      (1 + Np ^ 2) ≤ (KS * R ^ 2 + 3 * 10 ^ 5 * R ^ 3) / P := by
    rw [add_div]; linarith
  have hnum0 : 0 ≤ |lamS| * (1 + Np ^ 2) + Cq * P ^ 2 * exp (-(100 * log P)) * P * (1 + ν⁻¹) *
      (1 + Np ^ 2) := by
    have := mul_nonneg (mul_nonneg (mul_nonneg hEc0 hP0.le) (by linarith : (0 : ℝ) ≤ 1 + ν⁻¹)) hN0
    positivity
  unfold clX
  have hX : (|lamS| * (1 + Np ^ 2) + Cq * P ^ 2 * exp (-(100 * log P)) * P * (1 + ν⁻¹) *
      (1 + Np ^ 2)) / (ν * P * gw a 1) ≤ (KS * R ^ 2 + 3 * 10 ^ 5 * R ^ 3) / P * 240 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hnum hinv (by have := h.ν0; have := gw_pos a 1; positivity)
      (by positivity)
  refine hX.trans ?_
  have hR2 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR1 (by norm_num)
  have h3 : KS * R ^ 2 + 3 * 10 ^ 5 * R ^ 3 ≤ (1 + KS) * (3 * 10 ^ 5 + 1) * R ^ 3 := by
    have := mul_le_mul_of_nonneg_left hR2 hKS
    nlinarith [pow_nonneg hR0 3]
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hP0]
  nlinarith [pow_nonneg hR0 3]

/-- `√(a/m(1)) ≤ 120a√P`. -/
lemma FinHyp.sqrt_am (h : FinHyp a ν μ P Cq K 0 KN 0 Np) :
    √(a / gw a 1) ≤ 120 * a * √P := by
  obtain ⟨he, -⟩ := h.exp_bounds
  have hg1 : gw a 1 = exp (-(a / 2)) := by unfold gw; congr 1; ring
  have ha1 : 1 ≤ a := by linarith [h.ha]
  have hP0 := h.P0
  have h1 : a / gw a 1 = a * exp (a / 2) := by
    rw [hg1, div_eq_mul_inv, ← exp_neg, neg_neg]
  rw [h1]
  have h2 : a * exp (a / 2) ≤ (120 * a) * P := by
    have := mul_le_mul_of_nonneg_left he (by linarith : (0 : ℝ) ≤ a)
    linarith
  calc √(a * exp (a / 2)) ≤ √((120 * a) * P) := Real.sqrt_le_sqrt h2
    _ = √(120 * a) * √P := Real.sqrt_mul (by positivity) P
    _ ≤ 120 * a * √P := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        have h3 : 1 ≤ 120 * a := by linarith
        calc √(120 * a) ≤ √((120 * a) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = 120 * a := Real.sqrt_sq (by linarith)

/-- `U_w ≤ 5·10¹⁰(1 + K_S)R⁴√P`. -/
lemma FinHyp.Uw_le (h : FinHyp a ν μ P Cq K 0 KN 0 Np) (hKS : 0 ≤ KS)
    (hlS : |lamS| ≤ KS * (a + 1) ^ 6 / P) :
    clUw a ν P Cq lamS Np ≤ 5 * 10 ^ 10 * (1 + KS) * finR a Cq K 0 KN ^ 4 * √P := by
  obtain ⟨hR1, hRa, hRA, -, hN, -, -, -⟩ := h.R_bounds
  have hX := h.Xw_le hKS hlS
  have hs := h.sqrt_am
  set R := finR a Cq K 0 KN with hRdef
  have hP0 := h.P0
  have hP1 : 1 ≤ P := by linarith [h.P1]
  have ha1 : 1 ≤ a := by linarith [h.ha]
  have hR0 : 0 ≤ R := by linarith
  have hsP : 1 ≤ √P := by rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hP1
  have haR : a ≤ R := by nlinarith
  have hNR : Np ≤ R := by nlinarith [sq_nonneg (Np - 1)]
  have hNp0 := h.hNp0
  unfold clUw
  have k1 : 5 * Np * √(a / gw a 1) ≤ 5 * R * (120 * a * √P) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hNR (by norm_num)) hs (Real.sqrt_nonneg _)
      (by positivity)
  have k1' : 5 * R * (120 * a * √P) ≤ 600 * R ^ 2 * √P := by
    have := mul_le_mul_of_nonneg_left haR (by positivity : (0 : ℝ) ≤ 600 * R * √P)
    nlinarith
  have hlog : log P ≤ a := by
    have := Real.log_le_log h.P0 h.hPa.2
    rwa [Real.log_exp] at this
  have hlog0 : 0 ≤ log P := Real.log_nonneg hP1
  have hν1 : ν ≤ 1 := by linarith [h.hν2]
  have hX0 : 0 ≤ clX a ν P Cq lamS Np := by
    unfold clX
    have := h.hCq; have := h.ν0; have := gw_pos a 1; have := h.hNp0
    exact div_nonneg (by positivity) (by positivity)
  have k2 : 400 * ν * log P * clX a ν P Cq lamS Np ≤
      400 * 1 * a * (10 ^ 8 * (1 + KS) * R ^ 3 / P) := by
    apply mul_le_mul _ hX hX0 (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hν1 (by norm_num)) hlog hlog0 (by positivity)
  have k2' : 400 * 1 * a * (10 ^ 8 * (1 + KS) * R ^ 3 / P) ≤ 4 * 10 ^ 10 * (1 + KS) * R ^ 4 * √P := by
    have e : 400 * 1 * a * (10 ^ 8 * (1 + KS) * R ^ 3 / P) =
        4 * 10 ^ 10 * (1 + KS) * (a * R ^ 3) / P := by ring
    rw [e, div_le_iff₀ hP0]
    have h1 : a * R ^ 3 ≤ R ^ 4 := by
      have := mul_le_mul_of_nonneg_right haR (pow_nonneg hR0 3)
      linarith [show R * R ^ 3 = R ^ 4 by ring]
    have h2 : 1 ≤ √P * P := one_le_mul_of_one_le_of_one_le hsP hP1
    have h3 : 0 ≤ 4 * 10 ^ 10 * (1 + KS) := by positivity
    have i1 : 4 * 10 ^ 10 * (1 + KS) * (a * R ^ 3) ≤ 4 * 10 ^ 10 * (1 + KS) * R ^ 4 :=
      mul_le_mul_of_nonneg_left h1 h3
    have i2 : 4 * 10 ^ 10 * (1 + KS) * R ^ 4 ≤ 4 * 10 ^ 10 * (1 + KS) * R ^ 4 * (√P * P) :=
      le_mul_of_one_le_right (by positivity) h2
    linarith [show 4 * 10 ^ 10 * (1 + KS) * R ^ 4 * √P * P =
      4 * 10 ^ 10 * (1 + KS) * R ^ 4 * (√P * P) by ring]
  have k3 : 600 * R ^ 2 * √P ≤ 10 ^ 10 * (1 + KS) * R ^ 4 * √P := by
    have h1 : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR1 (by norm_num)
    have h2 : 600 ≤ 10 ^ 10 * (1 + KS) := by nlinarith
    have := mul_le_mul h2 h1 (by positivity) (by positivity)
    nlinarith [Real.sqrt_nonneg P]
  linarith

/-- `c_w ≤ 1201a`. -/
lemma FinHyp.Cw_le (h : FinHyp a ν μ P Cq K 0 KN 0 Np) : clCw a ν P ≤ 1201 * a := by
  have hr := h.regime
  have hρ := clRho_le hr
  have hτ := clTau_le hr
  have hP1 : 10 ^ 40 ≤ P := h.P1
  have hP0 := h.P0
  have ha1 : 1 ≤ a := by linarith [h.ha]
  have hlog : log P ≤ a := by
    have := Real.log_le_log h.P0 h.hPa.2
    rwa [Real.log_exp] at this
  have hν1 : ν ≤ 1 := by linarith [h.hν2]
  have hν0 := h.ν0
  have hlog0 : 0 ≤ log P := Real.log_nonneg (by linarith)
  unfold clCw
  have k1 : 1200 * ν * log P ≤ 1200 * a := by nlinarith
  have k2 : (1 + 1 / a) ≤ 2 := by
    have : 1 / a ≤ 1 := by rw [div_le_one (by linarith)]; exact ha1
    linarith
  have hτ' : clTau P / (2 * a) ≤ 1 / P ^ 2 := by
    have h0 : 0 ≤ clTau P := by unfold clTau; positivity
    calc clTau P / (2 * a) ≤ clTau P := div_le_self h0 (by linarith)
      _ ≤ 1 / P ^ 2 := hτ
  have k3 : clRho ν P + clTau P / (2 * a) ≤ 1 / 2 := by
    have h1 : 1200 / P ≤ 1 / 4 := by rw [div_le_iff₀ hP0]; linarith
    have h2 : 1 / P ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hρ0 := clRho_nonneg hν0.le hP0.le
  have hτ0 : 0 ≤ clTau P / (2 * a) := by unfold clTau; positivity
  have k4 : (1 + 1 / a) * (clRho ν P + clTau P / (2 * a)) ≤ 2 * (1 / 2) :=
    mul_le_mul k2 k3 (by positivity) (by norm_num)
  linarith

/-- `S̄_w ≤ 4·10¹¹(1 + K_S)R⁵√P`. -/
lemma FinHyp.SvW_le (h : FinHyp a ν μ P Cq K 0 KN 0 Np) (hKS : 0 ≤ KS)
    (hlS : |lamS| ≤ KS * (a + 1) ^ 6 / P) :
    clSvW a ν P Cq lamS Np K ≤ 4 * 10 ^ 11 * (1 + KS) * finR a Cq K 0 KN ^ 5 * √P := by
  obtain ⟨hR1, hRa, -, -, -, -, -, -⟩ := h.R_bounds
  have hU := h.Uw_le hKS hlS
  have hX := h.Xw_le hKS hlS
  have hc := h.Cw_le
  obtain ⟨hC1, -⟩ := h.C1_Csg_le
  set R := finR a Cq K 0 KN with hRdef
  have hP0 := h.P0
  have hP1 : 1 ≤ P := by linarith [h.P1]
  have ha1 : 1 ≤ a := by linarith [h.ha]
  have hR0 : 0 ≤ R := by linarith
  have haR : a ≤ R := by nlinarith
  have hsP : 1 ≤ √P := by rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hP1
  have hX0 : 0 ≤ clX a ν P Cq lamS Np := by
    unfold clX
    have := h.hCq; have := h.ν0; have := gw_pos a 1; have := h.hNp0
    exact div_nonneg (by positivity) (by positivity)
  have hC10 : 0 ≤ clC1 a ν P K := by
    unfold clC1; have := clKap_nonneg (P := P) h.hK
    have := clβ₂_nonneg (a := a) (ν := ν) (P := P) h.a0.le h.ν0.le hP0.le
    positivity
  have hcw0 : 0 ≤ clCw a ν P := by
    unfold clCw
    have := clRho_nonneg h.ν0.le hP0.le
    have := h.ν0
    have : 0 ≤ log P := Real.log_nonneg hP1
    unfold clTau; have := h.a0; positivity
  have k1 : clC1 a ν P K * clX a ν P Cq lamS Np ≤ R * (10 ^ 8 * (1 + KS) * R ^ 3 / P) :=
    mul_le_mul hC1 hX hX0 hR0
  have k2 : clCw a ν P * (clC1 a ν P K * clX a ν P Cq lamS Np) ≤
      1201 * a * (R * (10 ^ 8 * (1 + KS) * R ^ 3 / P)) :=
    mul_le_mul hc k1 (mul_nonneg hC10 hX0) (by positivity)
  have k3 : 1201 * a * (R * (10 ^ 8 * (1 + KS) * R ^ 3 / P)) ≤
      1.201 * 10 ^ 11 * (1 + KS) * R ^ 5 * √P := by
    have e : 1201 * a * (R * (10 ^ 8 * (1 + KS) * R ^ 3 / P)) =
        1.201 * 10 ^ 11 * (1 + KS) * (a * R ^ 4) / P := by ring
    rw [e, div_le_iff₀ hP0]
    have h1 : a * R ^ 4 ≤ R ^ 5 := by
      have := mul_le_mul_of_nonneg_right haR (pow_nonneg hR0 4)
      linarith [show R * R ^ 4 = R ^ 5 by ring]
    have h2 : 1 ≤ √P * P := one_le_mul_of_one_le_of_one_le hsP hP1
    have h3 : 0 ≤ 1.201 * 10 ^ 11 * (1 + KS) := by positivity
    have i1 : 1.201 * 10 ^ 11 * (1 + KS) * (a * R ^ 4) ≤ 1.201 * 10 ^ 11 * (1 + KS) * R ^ 5 :=
      mul_le_mul_of_nonneg_left h1 h3
    have i2 : 1.201 * 10 ^ 11 * (1 + KS) * R ^ 5 ≤
        1.201 * 10 ^ 11 * (1 + KS) * R ^ 5 * (√P * P) :=
      le_mul_of_one_le_right (by positivity) h2
    linarith [show 1.201 * 10 ^ 11 * (1 + KS) * R ^ 5 * √P * P =
      1.201 * 10 ^ 11 * (1 + KS) * R ^ 5 * (√P * P) by ring]
  have k4 : 5 * 10 ^ 10 * (1 + KS) * R ^ 4 * √P ≤ 5 * 10 ^ 10 * (1 + KS) * R ^ 5 * √P := by
    have h1 : R ^ 4 ≤ R ^ 5 := pow_le_pow_right₀ hR1 (by norm_num)
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 5 * 10 ^ 10 * (1 + KS))
    nlinarith [Real.sqrt_nonneg P]
  have hT : 0 ≤ (1 + KS) * R ^ 5 * √P := by positivity
  unfold clSvW
  linarith

end WeakSizes

end ThermoBlowup
