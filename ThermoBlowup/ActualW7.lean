/-
Copyright (c) 2026. All rights reserved.

The weak (stable) central row, part 7: `Σ̄_w`, `K̄_w`, the absorption condition and the burning
bound `∫_0^∞mEς² ≤ 10⁷⁹(1 + M₁₀)(1 + M₄)²(1 + K_S)²R¹⁷/P²` for a row with `|λ| ≤ K_S(a+1)⁶/P`
(`weak_burning_core`), i.e. `‖C_r^*ψ‖ ≤ N(a)/P`.
-/
import ThermoBlowup.ActualW6

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

section WeakSizes2

variable {a ν μ P Cq K KN Np lamS KS : ℝ}

/-- `(1 + K)(a + 1)⁴ ≤ R²`. -/
lemma FinHyp.KA4_le (h : FinHyp a ν μ P Cq K 0 KN 0 Np) :
    (1 + K) * (a + 1) ^ 4 ≤ finR a Cq K 0 KN ^ 2 := by
  obtain ⟨hR1, -, -, -, -, -, hRK, -⟩ := h.R_bounds
  have hR2 := h.R_poly (k := 2) (by norm_num)
  have hA := h.A1
  have hK := h.hK
  have h1 : (a + 1) ^ 2 ≤ finR a Cq K 0 KN := by
    have : (a + 1) ^ 2 ≤ 10 ^ 14 * (a + 1) ^ 2 := le_mul_of_one_le_left (by positivity) (by norm_num)
    linarith
  have h2 : (1 + K) * (a + 1) ^ 2 ≤ finR a Cq K 0 KN := by
    have : (1 + K) * (a + 1) ^ 2 ≤ 4 * 10 ^ 6 * (1 + K) * (a + 1) ^ 2 := by
      have h0 : 0 ≤ (1 + K) * (a + 1) ^ 2 := by positivity
      nlinarith
    linarith
  have h3 := mul_le_mul h2 h1 (by positivity) (by linarith)
  linarith [show (1 + K) * (a + 1) ^ 2 * (a + 1) ^ 2 = (1 + K) * (a + 1) ^ 4 by ring,
    show finR a Cq K 0 KN * finR a Cq K 0 KN = finR a Cq K 0 KN ^ 2 by ring]

/-- `Σ̄_w = C₁X + C₂S̄_w ≤ 1.3·10²⁸(1 + M₄)(1 + K_S)R⁷/P`. -/
lemma FinHyp.SgbW_le (h : FinHyp a ν μ P Cq K 0 KN 0 Np) (hKS : 0 ≤ KS)
    (hPS : (1 + KS) * (a + 1) ^ 6 ≤ P) (hlS : |lamS| ≤ KS * (a + 1) ^ 6 / P) :
    clC1 a ν P K * clX a ν P Cq lamS Np + clC2 a ν P K lamS * clSvW a ν P Cq lamS Np K ≤
      1.3 * 10 ^ 28 * (1 + clM4) * (1 + KS) * finR a Cq K 0 KN ^ 7 / P := by
  obtain ⟨hR1, -, -, -, -, -, -, -⟩ := h.R_bounds
  obtain ⟨hC1, -⟩ := h.C1_Csg_le
  have hX := h.Xw_le hKS hlS
  have hSv := h.SvW_le hKS hlS
  have hl1 := h.lamS_le hKS hPS hlS
  have hc2 := C2_small h.regime h.hK hl1
  have hKA4 := h.KA4_le
  set R := finR a Cq K 0 KN with hRdef
  have hP0 := h.P0
  have hP1 : 1 ≤ P := by linarith [h.P1]
  have hR0 : 0 ≤ R := by linarith
  have hM := clM4_nonneg
  have hX0 : 0 ≤ clX a ν P Cq lamS Np := by
    unfold clX
    have := h.hCq; have := h.ν0; have := gw_pos a 1; have := h.hNp0
    exact div_nonneg (by positivity) (by positivity)
  have hC20 : 0 ≤ clC2 a ν P K lamS := by
    unfold clC2
    have := clKap_nonneg (P := P) h.hK
    have := clγ₁_nonneg (a := a) (ν := ν) (P := P) h.a0 h.hν1 h.hν2 (by linarith)
    have := clγ₂_nonneg (a := a) (ν := ν) (P := P) (lam := lamS) h.a0 h.hν1 h.hν2 (by linarith)
    positivity
  have hsP0 : 0 ≤ √P := Real.sqrt_nonneg P
  have hsPP : √P ≤ P := by
    calc √P ≤ √(P ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = P := Real.sqrt_sq hP0.le
  -- `C₁X`
  have k1 : clC1 a ν P K * clX a ν P Cq lamS Np ≤ R * (10 ^ 8 * (1 + KS) * R ^ 3 / P) :=
    mul_le_mul hC1 hX hX0 hR0
  have k1' : R * (10 ^ 8 * (1 + KS) * R ^ 3 / P) ≤ 10 ^ 8 * (1 + clM4) * (1 + KS) * R ^ 7 / P := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hP0]
    have h4 : R ^ 4 ≤ R ^ 7 := pow_le_pow_right₀ hR1 (by norm_num)
    have h5 : 1 ≤ 1 + clM4 := by linarith
    have h6 : 0 ≤ 10 ^ 8 * (1 + KS) := by positivity
    have i1 : 10 ^ 8 * (1 + KS) * R ^ 4 ≤ 10 ^ 8 * (1 + KS) * R ^ 7 := mul_le_mul_of_nonneg_left h4 h6
    have i2 : 10 ^ 8 * (1 + KS) * R ^ 7 ≤ 10 ^ 8 * (1 + KS) * R ^ 7 * (1 + clM4) :=
      le_mul_of_one_le_right (by positivity) h5
    linarith [show R * (10 ^ 8 * (1 + KS) * R ^ 3) = 10 ^ 8 * (1 + KS) * R ^ 4 by ring,
      show 10 ^ 8 * (1 + clM4) * (1 + KS) * R ^ 7 = 10 ^ 8 * (1 + KS) * R ^ 7 * (1 + clM4) by ring]
  -- `C₂S̄_w`
  have hSv0 : 0 ≤ clSvW a ν P Cq lamS Np K := by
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
    have hU0 : 0 ≤ clUw a ν P Cq lamS Np := by
      unfold clUw
      have := h.ν0
      have : 0 ≤ log P := Real.log_nonneg hP1
      have := h.hNp0
      have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 400) h.ν0.le)
        (Real.log_nonneg hP1)) hX0
      positivity
    unfold clSvW
    have := mul_nonneg hcw0 (mul_nonneg hC10 hX0)
    positivity
  have k2 : clC2 a ν P K lamS * clSvW a ν P Cq lamS Np K ≤
      3 * 10 ^ 16 * (1 + K) * (1 + clM4) * (a + 1) ^ 4 / P ^ 2 *
        (4 * 10 ^ 11 * (1 + KS) * R ^ 5 * √P) :=
    mul_le_mul hc2 hSv hSv0 (by have := h.hK; positivity)
  have k2' : 3 * 10 ^ 16 * (1 + K) * (1 + clM4) * (a + 1) ^ 4 / P ^ 2 *
      (4 * 10 ^ 11 * (1 + KS) * R ^ 5 * √P) ≤
      1.2 * 10 ^ 28 * (1 + clM4) * (1 + KS) * R ^ 7 / P := by
    have e : 3 * 10 ^ 16 * (1 + K) * (1 + clM4) * (a + 1) ^ 4 / P ^ 2 *
        (4 * 10 ^ 11 * (1 + KS) * R ^ 5 * √P) =
        1.2 * 10 ^ 28 * (1 + clM4) * (1 + KS) * R ^ 5 * ((1 + K) * (a + 1) ^ 4) * √P / P ^ 2 := by
      ring
    rw [e, div_le_div_iff₀ (by positivity) hP0]
    have i1 : (1 + K) * (a + 1) ^ 4 * √P ≤ R ^ 2 * P :=
      mul_le_mul hKA4 hsPP hsP0 (by positivity)
    have hc0 : 0 ≤ 1.2 * 10 ^ 28 * (1 + clM4) * (1 + KS) * R ^ 5 := by positivity
    have i2 := mul_le_mul_of_nonneg_left i1 hc0
    have i3 : 1.2 * 10 ^ 28 * (1 + clM4) * (1 + KS) * R ^ 5 * (R ^ 2 * P) * P =
        1.2 * 10 ^ 28 * (1 + clM4) * (1 + KS) * R ^ 7 * P ^ 2 := by ring
    have i4 := mul_le_mul_of_nonneg_right i2 hP0.le
    linarith [show 1.2 * 10 ^ 28 * (1 + clM4) * (1 + KS) * R ^ 5 * ((1 + K) * (a + 1) ^ 4) * √P * P =
      1.2 * 10 ^ 28 * (1 + clM4) * (1 + KS) * R ^ 5 * ((1 + K) * (a + 1) ^ 4 * √P) * P by ring]
  have hsum : 10 ^ 8 * (1 + clM4) * (1 + KS) * R ^ 7 / P +
      1.2 * 10 ^ 28 * (1 + clM4) * (1 + KS) * R ^ 7 / P ≤
      1.3 * 10 ^ 28 * (1 + clM4) * (1 + KS) * R ^ 7 / P := by
    rw [← add_div, div_le_div_iff_of_pos_right hP0]
    have : 0 ≤ (1 + clM4) * (1 + KS) * R ^ 7 := by positivity
    nlinarith
  linarith

/-- `k_SS̄_w + k_GΣ̄_w ≤ 1.4·10³⁵(1 + M₄)(1 + K_S)R⁸/(P√P)`. -/
lemma FinHyp.KbarW_le (h : FinHyp a ν μ P Cq K 0 KN 0 Np) (hKS : 0 ≤ KS)
    (hPS : (1 + KS) * (a + 1) ^ 6 ≤ P) (hlS : |lamS| ≤ KS * (a + 1) ^ 6 / P) :
    clKhS a ν P * clSvW a ν P Cq lamS Np K +
        clKhG a ν P * (clC1 a ν P K * clX a ν P Cq lamS Np +
          clC2 a ν P K lamS * clSvW a ν P Cq lamS Np K) ≤
      1.4 * 10 ^ 35 * (1 + clM4) * (1 + KS) * finR a Cq K 0 KN ^ 8 / (P * √P) := by
  obtain ⟨hR1, -, -, -, -, -, -, -⟩ := h.R_bounds
  have hSv := h.SvW_le hKS hlS
  have hSg := h.SgbW_le hKS hPS hlS
  have hkS := clKhS_le h.regime
  have hkG := clKhG_le h.regime
  have hkS0 := clKhS_nonneg h.a0 h.hν1 h.hν2 h.P0.le
  have hkG0 := clKhG_nonneg h.a0 h.hν1 h.hν2 h.P0.le
  have hR2 := h.R_poly (k := 2) (by norm_num)
  set R := finR a Cq K 0 KN with hRdef
  set SvW := clSvW a ν P Cq lamS Np K with hSvWdef
  set Sg := clC1 a ν P K * clX a ν P Cq lamS Np + clC2 a ν P K lamS * SvW with hSgdef
  have hP0 := h.P0
  have hP1 : 1 ≤ P := by linarith [h.P1]
  have hA := h.A1
  have hR0 : 0 ≤ R := by linarith
  have hM := clM4_nonneg
  have hs1 : 1 ≤ √P := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hP1
  have hss : √P * √P = P := Real.mul_self_sqrt hP0.le
  set s := √P with hsdef
  have hs0 : 0 < s := by linarith
  have hA2R : (a + 1) ^ 2 ≤ R := by
    have : (a + 1) ^ 2 ≤ 10 ^ 14 * (a + 1) ^ 2 := le_mul_of_one_le_left (by positivity) (by norm_num)
    linarith
  have hAR : a + 1 ≤ R := le_trans (by nlinarith) hA2R
  have hSv0 : 0 ≤ SvW := by
    have hC10 : 0 ≤ clC1 a ν P K := by
      unfold clC1; have := clKap_nonneg (P := P) h.hK
      have := clβ₂_nonneg (a := a) (ν := ν) (P := P) h.a0.le h.ν0.le hP0.le
      positivity
    have hX0 : 0 ≤ clX a ν P Cq lamS Np := by
      unfold clX
      have := h.hCq; have := h.ν0; have := gw_pos a 1; have := h.hNp0
      exact div_nonneg (by positivity) (by positivity)
    have hcw0 : 0 ≤ clCw a ν P := by
      unfold clCw
      have := clRho_nonneg h.ν0.le hP0.le
      have := h.ν0
      have : 0 ≤ log P := Real.log_nonneg hP1
      unfold clTau; have := h.a0; positivity
    have hU0 : 0 ≤ clUw a ν P Cq lamS Np := by
      unfold clUw
      have := h.hNp0
      have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 400) h.ν0.le)
        (Real.log_nonneg hP1)) hX0
      positivity
    rw [hSvWdef]; unfold clSvW
    have := mul_nonneg hcw0 (mul_nonneg hC10 hX0)
    positivity
  have hSg0 : 0 ≤ Sg := by
    have hC10 : 0 ≤ clC1 a ν P K := by
      unfold clC1; have := clKap_nonneg (P := P) h.hK
      have := clβ₂_nonneg (a := a) (ν := ν) (P := P) h.a0.le h.ν0.le hP0.le
      positivity
    have hX0 : 0 ≤ clX a ν P Cq lamS Np := by
      unfold clX
      have := h.hCq; have := h.ν0; have := gw_pos a 1; have := h.hNp0
      exact div_nonneg (by positivity) (by positivity)
    have hC20 : 0 ≤ clC2 a ν P K lamS := by
      unfold clC2
      have := clKap_nonneg (P := P) h.hK
      have := clγ₁_nonneg (a := a) (ν := ν) (P := P) h.a0 h.hν1 h.hν2 (by linarith)
      have := clγ₂_nonneg (a := a) (ν := ν) (P := P) (lam := lamS) h.a0 h.hν1 h.hν2 (by linarith)
      positivity
    exact add_nonneg (mul_nonneg hC10 hX0) (mul_nonneg hC20 hSv0)
  -- `k_SS̄_w`
  have k1 : clKhS a ν P * SvW ≤ 2 * 10 ^ 4 * (a + 1) ^ 2 / P ^ 2 *
      (4 * 10 ^ 11 * (1 + KS) * R ^ 5 * s) := mul_le_mul hkS hSv hSv0 (by positivity)
  have k1' : 2 * 10 ^ 4 * (a + 1) ^ 2 / P ^ 2 * (4 * 10 ^ 11 * (1 + KS) * R ^ 5 * s) ≤
      8 * 10 ^ 15 * (1 + clM4) * (1 + KS) * R ^ 8 / (P * s) := by
    rw [← hss]
    have e : 2 * 10 ^ 4 * (a + 1) ^ 2 / (s * s) ^ 2 * (4 * 10 ^ 11 * (1 + KS) * R ^ 5 * s) =
        8 * 10 ^ 15 * (1 + KS) * ((a + 1) ^ 2 * R ^ 5) / (s * s * s) := by
      first | (field_simp; ring) | field_simp
    rw [e, div_le_div_iff_of_pos_right (by positivity)]
    have i1 : (a + 1) ^ 2 * R ^ 5 ≤ R ^ 8 := by
      have h1 : (a + 1) ^ 2 * R ^ 5 ≤ R * R ^ 5 :=
        mul_le_mul_of_nonneg_right hA2R (pow_nonneg hR0 5)
      have h2 : R * R ^ 5 ≤ R ^ 8 := by
        have : R ^ 6 ≤ R ^ 8 := pow_le_pow_right₀ hR1 (by norm_num)
        linarith [show R * R ^ 5 = R ^ 6 by ring]
      linarith
    have i2 : 8 * 10 ^ 15 * (1 + KS) * ((a + 1) ^ 2 * R ^ 5) ≤ 8 * 10 ^ 15 * (1 + KS) * R ^ 8 :=
      mul_le_mul_of_nonneg_left i1 (by positivity)
    have i3 : 8 * 10 ^ 15 * (1 + KS) * R ^ 8 ≤ 8 * 10 ^ 15 * (1 + KS) * R ^ 8 * (1 + clM4) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith [show 8 * 10 ^ 15 * (1 + clM4) * (1 + KS) * R ^ 8 =
      8 * 10 ^ 15 * (1 + KS) * R ^ 8 * (1 + clM4) by ring]
  -- `k_GΣ̄_w`
  have k2 : clKhG a ν P * Sg ≤ 10 ^ 7 * (a + 1) / P ^ 3 *
      (1.3 * 10 ^ 28 * (1 + clM4) * (1 + KS) * R ^ 7 / P) := mul_le_mul hkG hSg hSg0 (by positivity)
  have k2' : 10 ^ 7 * (a + 1) / P ^ 3 * (1.3 * 10 ^ 28 * (1 + clM4) * (1 + KS) * R ^ 7 / P) ≤
      1.3 * 10 ^ 35 * (1 + clM4) * (1 + KS) * R ^ 8 / (P * s) := by
    rw [← hss]
    have e : 10 ^ 7 * (a + 1) / (s * s) ^ 3 * (1.3 * 10 ^ 28 * (1 + clM4) * (1 + KS) * R ^ 7 /
        (s * s)) = 1.3 * 10 ^ 35 * (1 + clM4) * (1 + KS) * ((a + 1) * R ^ 7) /
          (s * s * s * (s * s * s * s * s)) := by
      first | (field_simp; ring) | field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have i1 : (a + 1) * R ^ 7 ≤ R ^ 8 := by
      have := mul_le_mul_of_nonneg_right hAR (pow_nonneg hR0 7)
      linarith [show R * R ^ 7 = R ^ 8 by ring]
    have i2 : 1 ≤ s * s * s * s * s := by
      have h1 : 1 ≤ s * s := one_le_mul_of_one_le_of_one_le hs1 hs1
      have h2 : 1 ≤ s * s * s := one_le_mul_of_one_le_of_one_le h1 hs1
      have h3 : 1 ≤ s * s * s * s := one_le_mul_of_one_le_of_one_le h2 hs1
      exact one_le_mul_of_one_le_of_one_le h3 hs1
    have hc : 0 ≤ 1.3 * 10 ^ 35 * (1 + clM4) * (1 + KS) := by positivity
    have i3 : 1.3 * 10 ^ 35 * (1 + clM4) * (1 + KS) * ((a + 1) * R ^ 7) * (s * s * s) ≤
        1.3 * 10 ^ 35 * (1 + clM4) * (1 + KS) * R ^ 8 * (s * s * s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left i1 hc) (by positivity)
    have i4 : 1.3 * 10 ^ 35 * (1 + clM4) * (1 + KS) * R ^ 8 * (s * s * s) ≤
        1.3 * 10 ^ 35 * (1 + clM4) * (1 + KS) * R ^ 8 * (s * s * s * (s * s * s * s * s)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_mul_of_one_le_right (by positivity) i2
    linarith
  have hsum : 8 * 10 ^ 15 * (1 + clM4) * (1 + KS) * R ^ 8 / (P * s) +
      1.3 * 10 ^ 35 * (1 + clM4) * (1 + KS) * R ^ 8 / (P * s) ≤
      1.4 * 10 ^ 35 * (1 + clM4) * (1 + KS) * R ^ 8 / (P * s) := by
    rw [← add_div, div_le_div_iff_of_pos_right (by positivity)]
    have : 0 ≤ (1 + clM4) * (1 + KS) * R ^ 8 := by positivity
    nlinarith
  linarith

/-- **The absorption condition** `c_wC₂ + (1 + 1/a)θ_v ≤ ½`. -/
lemma FinHyp.thetaW (h : FinHyp a ν μ P Cq K 0 KN 0 Np) (hl1 : |lamS| ≤ 1) :
    clCw a ν P * clC2 a ν P K lamS + (1 + 1 / a) * clThv a ν P lamS ≤ 1 / 2 := by
  have hr := h.regime
  have hc := h.Cw_le
  have hc2 := C2_small hr h.hK hl1
  have hth := clThv_le hr (lam := lamS)
  have hP0 := h.P0
  have hP1 : 10 ^ 40 ≤ P := h.P1
  have ha := h.ha
  have hA := h.A1
  have hK := h.hK
  have hCq := h.hCq
  have hM := clM4_nonneg
  have hD := h.hPD
  unfold clDbig at hD
  have hC20 : 0 ≤ clC2 a ν P K lamS := by
    unfold clC2
    have := clKap_nonneg (P := P) h.hK
    have := clγ₁_nonneg (a := a) (ν := ν) (P := P) h.a0 h.hν1 h.hν2 (by linarith)
    have := clγ₂_nonneg (a := a) (ν := ν) (P := P) (lam := lamS) h.a0 h.hν1 h.hν2 (by linarith)
    positivity
  -- `c_wC₂ ≤ ¼`
  set Q := (1 + K) * (1 + clM4) * (a + 1) ^ 5 with hQ
  have hQP : 10 ^ 30 * Q ≤ P := by
    have h5 : (a + 1) ^ 5 ≤ (a + 1) ^ 12 := pow_le_pow_right₀ hA (by norm_num)
    have hKM : 0 ≤ (1 + K) * (1 + clM4) := by
      have : (0 : ℝ) ≤ 1 + K := by linarith
      have : (0 : ℝ) ≤ 1 + clM4 := by linarith
      positivity
    have k1 : Q ≤ (1 + K) * (1 + clM4) * (a + 1) ^ 12 := mul_le_mul_of_nonneg_left h5 hKM
    have k2 : (1 + K) * (1 + clM4) * (a + 1) ^ 12 ≤ (1 + K) * (1 + Cq) * (1 + clM4) * (a + 1) ^ 12 := by
      have := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (1 + K) * (1 + clM4) * (a + 1) ^ 12)
        (by linarith : (1 : ℝ) ≤ 1 + Cq)
      linarith [show (1 + K) * (1 + clM4) * (a + 1) ^ 12 * (1 + Cq) =
        (1 + K) * (1 + Cq) * (1 + clM4) * (a + 1) ^ 12 by ring]
    have k3 := mul_le_mul_of_nonneg_left (k1.trans k2) (by norm_num : (0 : ℝ) ≤ 10 ^ 30)
    linarith [show 10 ^ 30 * ((1 + K) * (1 + Cq) * (1 + clM4) * (a + 1) ^ 12) =
      10 ^ 30 * (1 + K) * (1 + Cq) * (1 + clM4) * (a + 1) ^ 12 by ring]
  have hcwC2 : clCw a ν P * clC2 a ν P K lamS ≤ 1 / 4 := by
    have hcw0 : 0 ≤ clCw a ν P := by
      unfold clCw
      have := clRho_nonneg h.ν0.le hP0.le
      have := h.ν0
      have : 0 ≤ log P := Real.log_nonneg (by linarith)
      unfold clTau; have := h.a0; positivity
    have k1 : clCw a ν P * clC2 a ν P K lamS ≤
        1201 * a * (3 * 10 ^ 16 * (1 + K) * (1 + clM4) * (a + 1) ^ 4 / P ^ 2) :=
      mul_le_mul hc hc2 hC20 (by linarith)
    have k2 : 1201 * a * (3 * 10 ^ 16 * (1 + K) * (1 + clM4) * (a + 1) ^ 4 / P ^ 2) ≤
        3.603 * 10 ^ 19 * Q / P ^ 2 := by
      have e : 1201 * a * (3 * 10 ^ 16 * (1 + K) * (1 + clM4) * (a + 1) ^ 4 / P ^ 2) =
          3.603 * 10 ^ 19 * ((1 + K) * (1 + clM4) * (a * (a + 1) ^ 4)) / P ^ 2 := by ring
      rw [e]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have i1 : a * (a + 1) ^ 4 ≤ (a + 1) ^ 5 := by
        have := mul_le_mul_of_nonneg_right (by linarith : a ≤ a + 1)
          (by positivity : (0 : ℝ) ≤ (a + 1) ^ 4)
        linarith [show (a + 1) * (a + 1) ^ 4 = (a + 1) ^ 5 by ring]
      have hKM : 0 ≤ (1 + K) * (1 + clM4) := by
        have : (0 : ℝ) ≤ 1 + K := by linarith
        have : (0 : ℝ) ≤ 1 + clM4 := by linarith
        positivity
      have := mul_le_mul_of_nonneg_left i1 hKM
      rw [hQ]
      nlinarith
    have k3 : 3.603 * 10 ^ 19 * Q / P ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have hQ0 : 0 ≤ Q := by
        rw [hQ]
        have : (0 : ℝ) ≤ 1 + K := by linarith
        have : (0 : ℝ) ≤ 1 + clM4 := by linarith
        positivity
      nlinarith
    linarith
  -- `(1 + 1/a)θ_v ≤ ¼`
  have hθ : (1 + 1 / a) * clThv a ν P lamS ≤ 1 / 4 := by
    have h1 : 1 / a ≤ 1 / 400 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h2 : 3 * |lamS| / a ≤ 3 / 400 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      have := abs_nonneg lamS
      nlinarith
    have h3 : 43206 / P ≤ 1 / 1000 := by rw [div_le_iff₀ hP0]; linarith
    have hth0 : 0 ≤ clThv a ν P lamS := by
      unfold clThv
      have := clRho_nonneg h.ν0.le hP0.le
      have := h.ν0
      unfold clTau; have := h.a0; positivity
    have h4 : clThv a ν P lamS ≤ 1 / 100 := by linarith
    have h5 : 1 + 1 / a ≤ 2 := by linarith
    nlinarith
  linarith

end WeakSizes2

end ThermoBlowup
