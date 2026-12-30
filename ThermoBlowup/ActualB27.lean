/-
Copyright (c) 2026. All rights reserved.

Corollary `directv4:cor:239` for the actual amplitude row, part 4: the sizes.

Under `FinHyp` (`R = finR`): `S̄ ≤ 2052R⁴μP`, `C₂ ≤ 3·10¹⁶(1 + K)(1 + M₄)(a + 1)⁴/P²`,
hence `C₂S̄ ≤ R⁴μ`, `Σ̄ ≤ 961R⁴μ`, `k_SS̄ + k_GΣ̄ ≤ R⁵μ/P`, and the three pieces of
`∫_0^∞ mEς²` are at most `18R²μ²`, `1.7·10¹⁰R⁹μ²` and `4·10¹⁶(1 + M₁₀)R¹¹μ²`.
-/
import ThermoBlowup.ActualB26

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

section Sizes

variable {a ν μ P Cq K KA KN lam Np : ℝ}

/-- `10¹⁴(a + 1)^k ≤ R` for `k ≤ 65`. -/
lemma FinHyp.R_poly (h : FinHyp a ν μ P Cq K KA KN lam Np) {k : ℕ} (hk : k ≤ 65) :
    10 ^ 14 * (a + 1) ^ k ≤ finR a Cq K KA KN := by
  have hA := h.A1
  have hKA := h.hKA
  have hKN := h.hKN
  have hCq := h.hCq
  have hK := h.hK
  have h1 : (a + 1) ^ k ≤ (a + 1) ^ 65 := pow_le_pow_right₀ hA hk
  have hW : 1 ≤ (1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (1 + K) := by
    have a1 : 1 ≤ 1 + KA := by linarith
    have a2 : 1 ≤ (1 + KN) ^ 2 := one_le_pow₀ (by linarith)
    have a3 : 1 ≤ 1 + Cq := by linarith
    have a4 : 1 ≤ 1 + K := by linarith
    have b1 : 1 ≤ (1 + KA) * (1 + KN) ^ 2 := one_le_mul_of_one_le_of_one_le a1 a2
    have b2 : 1 ≤ (1 + KA) * (1 + KN) ^ 2 * (1 + Cq) := one_le_mul_of_one_le_of_one_le b1 a3
    exact one_le_mul_of_one_le_of_one_le b2 a4
  have e : finR a Cq K KA KN =
      10 ^ 14 * ((1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (1 + K)) * (a + 1) ^ 65 := by
    unfold finR; ring
  rw [e]
  have h65 : 0 ≤ (a + 1) ^ 65 := by positivity
  have h2 : 10 ^ 14 * (a + 1) ^ 65 ≤
      10 ^ 14 * ((1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (1 + K)) * (a + 1) ^ 65 := by
    have := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ 10 ^ 14 * (a + 1) ^ 65)
    linarith [show 10 ^ 14 * ((1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (1 + K)) * (a + 1) ^ 65 =
      10 ^ 14 * (a + 1) ^ 65 * ((1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (1 + K)) by ring]
  have h3 : 10 ^ 14 * (a + 1) ^ k ≤ 10 ^ 14 * (a + 1) ^ 65 :=
    mul_le_mul_of_nonneg_left h1 (by norm_num)
  linarith

/-- `0 ≤ S̄ ≤ 2052R⁴μP`. -/
lemma FinHyp.SvB_le (h : FinHyp a ν μ P Cq K KA KN lam Np) :
    0 ≤ clSvB a ν P Cq lam μ (1 + KA * (a + 1) ^ 21) Np K ∧
      clSvB a ν P Cq lam μ (1 + KA * (a + 1) ^ 21) Np K ≤
        2052 * finR a Cq K KA KN ^ 4 * (μ * P) := by
  obtain ⟨hR1, -, -, -, -, -, -, -⟩ := h.R_bounds
  have hX := h.X_le
  have hU := h.U_le
  obtain ⟨hC1, hCs⟩ := h.C1_Csg_le
  set R := finR a Cq K KA KN with hRdef
  set C₀ := 1 + KA * (a + 1) ^ 21 with hC₀
  have hμ0 := h.μ0
  have hν0 := h.ν0
  have hP0 := h.P0
  have hP1 : 1 ≤ P := by linarith [h.P1]
  have hμle : μ ≤ μ * P := le_mul_of_one_le_right hμ0.le hP1
  have hR0 : 0 ≤ R := by linarith
  have hR3 : R ^ 3 ≤ R ^ 4 := pow_le_pow_right₀ hR1 (by norm_num)
  have hX0 : 0 ≤ clX a ν P Cq lam Np := by
    unfold clX
    have := h.hCq; have := h.ν0; have := gw_pos a 1
    exact div_nonneg (by positivity) (by positivity)
  have hC10 : 0 ≤ clC1 a ν P K := by
    unfold clC1; have := clKap_nonneg (P := P) h.hK
    have := clβ₂_nonneg (a := a) (ν := ν) (P := P) h.a0.le (by linarith [h.hν1]) hP0.le
    positivity
  have hCs0 : 0 ≤ clCsg a ν P := by
    unfold clCsg; have := clRho_nonneg (by linarith [h.hν1] : (0 : ℝ) ≤ ν) hP0.le
    unfold clTau; have := h.a0; positivity
  constructor
  · unfold clSvB clU
    have := h.Psi_le
    have hΨ0 : 0 ≤ clPsiM a ν P Cq C₀ Np := by
      unfold clPsiM; have := h.hKA; have := h.hNp0; have := h.hCq; have := h.a0
      have := expSq_pos (a * ν⁻¹ / 2) 1
      rw [hC₀]; positivity
    have := clSt_nonneg h.regime.P1
    have := gw_pos a 1
    have := h.hCq
    have := mul_nonneg hCs0 (mul_nonneg hC10 hX0)
    positivity
  · unfold clSvB
    have k1 : clC1 a ν P K * clX a ν P Cq lam Np ≤ R * (960 * R ^ 2 * μ) :=
      mul_le_mul hC1 hX hX0 hR0
    have k2 : clCsg a ν P * (clC1 a ν P K * clX a ν P Cq lam Np) ≤ R * (R * (960 * R ^ 2 * μ)) :=
      mul_le_mul hCs k1 (mul_nonneg hC10 hX0) hR0
    have e1 : R * (R * (960 * R ^ 2 * μ)) = 960 * R ^ 4 * μ := by ring
    have k3 : 960 * R ^ 4 * μ ≤ 960 * R ^ 4 * (μ * P) :=
      mul_le_mul_of_nonneg_left hμle (by positivity)
    have k4 : 66 * R ^ 3 * μ * P ≤ 66 * R ^ 4 * (μ * P) := by
      have := mul_le_mul_of_nonneg_right hR3 (by positivity : (0 : ℝ) ≤ 66 * (μ * P))
      linarith [show 66 * R ^ 3 * μ * P = R ^ 3 * (66 * (μ * P)) by ring,
        show 66 * R ^ 4 * (μ * P) = R ^ 4 * (66 * (μ * P)) by ring]
    have e2 : 2052 * R ^ 4 * (μ * P) = 2 * (66 * R ^ 4 * (μ * P) + 960 * R ^ 4 * (μ * P)) := by
      ring
    linarith

/-- `C₂ ≤ 3·10¹⁶(1 + K)(1 + M₄)(a + 1)⁴/P²`. -/
lemma C2_small (hr : Regime a ν P) (hK : 0 ≤ K) (hlam : |lam| ≤ 1) :
    clC2 a ν P K lam ≤ 3 * 10 ^ 16 * (1 + K) * (1 + clM4) * (a + 1) ^ 4 / P ^ 2 := by
  have hP0 := hr.P0
  have hκ := clKap_le hr hK
  have hg1 := clγ₁_le hr
  have hg2 := clγ₂_le hr hlam
  have hM := clM4_nonneg
  have hA1 : 1 ≤ (a + 1) ^ 2 := one_le_pow₀ (by linarith [hr.a0])
  have hκ0 := clKap_nonneg (P := P) hK
  have hg10 := clγ₁_nonneg (a := a) (ν := ν) (P := P) hr.a0 hr.hν1 hr.hν2 hr.P1
  have hg20 := clγ₂_nonneg (a := a) (ν := ν) (P := P) (lam := lam) hr.a0 hr.hν1 hr.hν2 hr.P1
  have k1 : 72 * clKap P K + 4 ≤ 8 * 10 ^ 5 * (1 + K) * (a + 1) ^ 2 := by
    have : 72 * clKap P K ≤ 72 * (10 ^ 4 * K * (a + 1) ^ 2) := by linarith
    nlinarith
  have k2 : clγ₁ a ν P + clγ₂ a ν P lam ≤
      3.1 * 10 ^ 10 * (1 + clM4) * (a + 1) ^ 2 / P ^ 2 := by
    have e : (3 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (a + 1) ^ 2 / P ^ 2 +
        3 * 10 ^ 6 * (a + 1) ^ 2 / P ^ 2 =
        (3.0003 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (a + 1) ^ 2 / P ^ 2 := by ring
    have h3 : (3.0003 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (a + 1) ^ 2 / P ^ 2 ≤
        3.1 * 10 ^ 10 * (1 + clM4) * (a + 1) ^ 2 / P ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith
    linarith
  have hb0 : 0 ≤ 72 * clKap P K + 4 := by positivity
  unfold clC2
  calc (72 * clKap P K + 4) * (clγ₁ a ν P + clγ₂ a ν P lam) ≤
        8 * 10 ^ 5 * (1 + K) * (a + 1) ^ 2 * (3.1 * 10 ^ 10 * (1 + clM4) * (a + 1) ^ 2 / P ^ 2) :=
        mul_le_mul k1 k2 (add_nonneg hg10 hg20) (by positivity)
    _ = 2.48 * 10 ^ 16 * ((1 + K) * (1 + clM4) * (a + 1) ^ 4) / P ^ 2 := by ring
    _ ≤ 3 * 10 ^ 16 * ((1 + K) * (1 + clM4) * (a + 1) ^ 4) / P ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right (by norm_num)
        have : (0 : ℝ) ≤ 1 + K := by linarith
        have : (0 : ℝ) ≤ 1 + clM4 := by linarith
        positivity
    _ = 3 * 10 ^ 16 * (1 + K) * (1 + clM4) * (a + 1) ^ 4 / P ^ 2 := by ring

/-- `C₂S̄ ≤ R⁴μ`. -/
lemma FinHyp.C2SvB_le (h : FinHyp a ν μ P Cq K KA KN lam Np) :
    clC2 a ν P K lam * clSvB a ν P Cq lam μ (1 + KA * (a + 1) ^ 21) Np K ≤
      finR a Cq K KA KN ^ 4 * μ := by
  obtain ⟨-, hlam1, -, -, -⟩ := h.misc
  have hc := C2_small h.regime h.hK hlam1
  obtain ⟨hS0, hS⟩ := h.SvB_le
  have hC20 : 0 ≤ clC2 a ν P K lam := by
    unfold clC2
    have := clKap_nonneg (P := P) h.hK
    have := clγ₁_nonneg (a := a) (ν := ν) (P := P) h.a0 h.hν1 h.hν2 (by linarith [h.P1])
    have := clγ₂_nonneg (a := a) (ν := ν) (P := P) (lam := lam) h.a0 h.hν1 h.hν2
      (by linarith [h.P1])
    positivity
  set R := finR a Cq K KA KN with hRdef
  obtain ⟨hR1, -, -, -, -, -, -, -⟩ := h.R_bounds
  have hP0 := h.P0
  have hμ0 := h.μ0
  have hA := h.A1
  have hM := clM4_nonneg
  have hK := h.hK
  have hCq := h.hCq
  set Q := (1 + K) * (1 + clM4) * (a + 1) ^ 4 with hQ
  have hQ0 : 0 ≤ Q := by
    have : (0 : ℝ) ≤ 1 + K := by linarith
    have : (0 : ℝ) ≤ 1 + clM4 := by linarith
    positivity
  have hQP : 6.156 * 10 ^ 19 * Q ≤ P := by
    have hD := h.hPD
    unfold clDbig at hD
    have h4 : (a + 1) ^ 4 ≤ (a + 1) ^ 12 := pow_le_pow_right₀ hA (by norm_num)
    have h5 : (1 + K) * (1 + clM4) * (a + 1) ^ 4 ≤ (1 + K) * (1 + Cq) * (1 + clM4) * (a + 1) ^ 12 := by
      have hKM : 0 ≤ (1 + K) * (1 + clM4) := by
        have : (0 : ℝ) ≤ 1 + K := by linarith
        have : (0 : ℝ) ≤ 1 + clM4 := by linarith
        positivity
      have k1 : (1 + K) * (1 + clM4) * (a + 1) ^ 4 ≤ (1 + K) * (1 + clM4) * (a + 1) ^ 12 :=
        mul_le_mul_of_nonneg_left h4 hKM
      have k2 : (1 + K) * (1 + clM4) * (a + 1) ^ 12 ≤
          (1 + K) * (1 + clM4) * (a + 1) ^ 12 * (1 + Cq) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      linarith [show (1 + K) * (1 + clM4) * (a + 1) ^ 12 * (1 + Cq) =
        (1 + K) * (1 + Cq) * (1 + clM4) * (a + 1) ^ 12 by ring]
    have h6 : 6.156 * 10 ^ 19 * Q ≤ 10 ^ 30 * ((1 + K) * (1 + Cq) * (1 + clM4) * (a + 1) ^ 12) := by
      rw [hQ]
      nlinarith
    linarith [show 10 ^ 30 * (1 + K) * (1 + Cq) * (1 + clM4) * (a + 1) ^ 12 =
      10 ^ 30 * ((1 + K) * (1 + Cq) * (1 + clM4) * (a + 1) ^ 12) by ring]
  have hc' : clC2 a ν P K lam ≤ 3 * 10 ^ 16 * Q / P ^ 2 := by
    rw [hQ]; linarith [show 3 * 10 ^ 16 * ((1 + K) * (1 + clM4) * (a + 1) ^ 4) / P ^ 2 =
      3 * 10 ^ 16 * (1 + K) * (1 + clM4) * (a + 1) ^ 4 / P ^ 2 by ring]
  have hR4 : 0 ≤ R ^ 4 := by positivity
  calc clC2 a ν P K lam * clSvB a ν P Cq lam μ (1 + KA * (a + 1) ^ 21) Np K ≤
        3 * 10 ^ 16 * Q / P ^ 2 * (2052 * R ^ 4 * (μ * P)) :=
        mul_le_mul hc' hS hS0 (by positivity)
    _ = 6.156 * 10 ^ 19 * Q * (R ^ 4 * μ) / P := by field_simp; ring
    _ ≤ P * (R ^ 4 * μ) / P := by
        apply div_le_div_of_nonneg_right _ hP0.le
        exact mul_le_mul_of_nonneg_right hQP (by positivity)
    _ = R ^ 4 * μ := by field_simp

/-- `Σ̄ ≤ 961R⁴μ`. -/
lemma FinHyp.SgB_le (h : FinHyp a ν μ P Cq K KA KN lam Np) :
    0 ≤ clSgB a ν P Cq lam μ (1 + KA * (a + 1) ^ 21) Np K ∧
      clSgB a ν P Cq lam μ (1 + KA * (a + 1) ^ 21) Np K ≤ 961 * finR a Cq K KA KN ^ 4 * μ := by
  have hX := h.X_le
  obtain ⟨hC1, -⟩ := h.C1_Csg_le
  have hCS := h.C2SvB_le
  obtain ⟨hS0, -⟩ := h.SvB_le
  obtain ⟨hR1, -, -, -, -, -, -, -⟩ := h.R_bounds
  set R := finR a Cq K KA KN with hRdef
  have hμ0 := h.μ0
  have hP0 := h.P0
  have hν0 := h.ν0
  have hR0 : 0 ≤ R := by linarith
  have hX0 : 0 ≤ clX a ν P Cq lam Np := by
    unfold clX
    have := h.hCq; have := gw_pos a 1
    exact div_nonneg (by positivity) (by positivity)
  have hC10 : 0 ≤ clC1 a ν P K := by
    unfold clC1; have := clKap_nonneg (P := P) h.hK
    have := clβ₂_nonneg (a := a) (ν := ν) (P := P) h.a0.le hν0.le hP0.le
    positivity
  have hC20 : 0 ≤ clC2 a ν P K lam := by
    unfold clC2
    have := clKap_nonneg (P := P) h.hK
    have := clγ₁_nonneg (a := a) (ν := ν) (P := P) h.a0 h.hν1 h.hν2 (by linarith [h.P1])
    have := clγ₂_nonneg (a := a) (ν := ν) (P := P) (lam := lam) h.a0 h.hν1 h.hν2
      (by linarith [h.P1])
    positivity
  unfold clSgB
  constructor
  · exact add_nonneg (mul_nonneg hC10 hX0) (mul_nonneg hC20 hS0)
  · have k1 : clC1 a ν P K * clX a ν P Cq lam Np ≤ R * (960 * R ^ 2 * μ) :=
      mul_le_mul hC1 hX hX0 hR0
    have hR3 : R ^ 3 ≤ R ^ 4 := pow_le_pow_right₀ hR1 (by norm_num)
    have k2 : R * (960 * R ^ 2 * μ) ≤ 960 * R ^ 4 * μ := by
      have := mul_le_mul_of_nonneg_right hR3 (by positivity : (0 : ℝ) ≤ 960 * μ)
      linarith [show R * (960 * R ^ 2 * μ) = R ^ 3 * (960 * μ) by ring,
        show 960 * R ^ 4 * μ = R ^ 4 * (960 * μ) by ring]
    linarith

/-- `k_SS̄ + k_GΣ̄ ≤ R⁵μ/P`. -/
lemma FinHyp.Kbar_le (h : FinHyp a ν μ P Cq K KA KN lam Np) :
    0 ≤ clKhS a ν P * clSvB a ν P Cq lam μ (1 + KA * (a + 1) ^ 21) Np K +
        clKhG a ν P * clSgB a ν P Cq lam μ (1 + KA * (a + 1) ^ 21) Np K ∧
      clKhS a ν P * clSvB a ν P Cq lam μ (1 + KA * (a + 1) ^ 21) Np K +
        clKhG a ν P * clSgB a ν P Cq lam μ (1 + KA * (a + 1) ^ 21) Np K ≤
        finR a Cq K KA KN ^ 5 * μ / P := by
  obtain ⟨hS0, hS⟩ := h.SvB_le
  obtain ⟨hG0, hG⟩ := h.SgB_le
  have hkS := clKhS_le h.regime
  have hkG := clKhG_le h.regime
  have hkS0 := clKhS_nonneg h.a0 h.hν1 h.hν2 h.P0.le
  have hkG0 := clKhG_nonneg h.a0 h.hν1 h.hν2 h.P0.le
  have hRp := h.R_poly (k := 2) (by norm_num)
  obtain ⟨hR1, -, -, -, -, -, -, -⟩ := h.R_bounds
  set R := finR a Cq K KA KN with hRdef
  set SvB := clSvB a ν P Cq lam μ (1 + KA * (a + 1) ^ 21) Np K
  set SgB := clSgB a ν P Cq lam μ (1 + KA * (a + 1) ^ 21) Np K
  have hP0 := h.P0
  have hP1 : 1 ≤ P := by linarith [h.P1]
  have hμ0 := h.μ0
  have hA := h.A1
  have hR0 : 0 ≤ R := by linarith
  have hR4 : 0 ≤ R ^ 4 := by positivity
  refine ⟨add_nonneg (mul_nonneg hkS0 hS0) (mul_nonneg hkG0 hG0), ?_⟩
  have k1 : clKhS a ν P * SvB ≤ 2 * 10 ^ 4 * (a + 1) ^ 2 / P ^ 2 * (2052 * R ^ 4 * (μ * P)) :=
    mul_le_mul hkS hS hS0 (by positivity)
  have e1 : 2 * 10 ^ 4 * (a + 1) ^ 2 / P ^ 2 * (2052 * R ^ 4 * (μ * P)) =
      4.104 * 10 ^ 7 * (a + 1) ^ 2 * (R ^ 4 * μ) / P := by field_simp; ring
  have k2 : clKhG a ν P * SgB ≤ 10 ^ 7 * (a + 1) / P ^ 3 * (961 * R ^ 4 * μ) :=
    mul_le_mul hkG hG hG0 (by positivity)
  have e2 : 10 ^ 7 * (a + 1) / P ^ 3 * (961 * R ^ 4 * μ) =
      9.61 * 10 ^ 9 * (a + 1) * (R ^ 4 * μ) / P / P ^ 2 := by field_simp; ring
  have k3 : 9.61 * 10 ^ 9 * (a + 1) * (R ^ 4 * μ) / P / P ^ 2 ≤
      9.61 * 10 ^ 9 * (a + 1) ^ 2 * (R ^ 4 * μ) / P := by
    rw [div_div, div_le_div_iff₀ (by positivity) hP0]
    have h1 : (a + 1) ≤ (a + 1) ^ 2 := by nlinarith
    have h2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
    have h3 : 0 ≤ R ^ 4 * μ := by positivity
    have h4 : 9.61 * 10 ^ 9 * (a + 1) * (R ^ 4 * μ) * P ≤ 9.61 * 10 ^ 9 * (a + 1) ^ 2 * (R ^ 4 * μ) * P :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 (by norm_num)) h3) hP0.le
    have h5 : 9.61 * 10 ^ 9 * (a + 1) ^ 2 * (R ^ 4 * μ) * P ≤
        9.61 * 10 ^ 9 * (a + 1) ^ 2 * (R ^ 4 * μ) * (P * P ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    linarith
  have k4 : 4.104 * 10 ^ 7 * (a + 1) ^ 2 * (R ^ 4 * μ) / P +
      9.61 * 10 ^ 9 * (a + 1) ^ 2 * (R ^ 4 * μ) / P ≤ R ^ 5 * μ / P := by
    rw [← add_div, div_le_div_iff_of_pos_right hP0]
    have h1 : (4.104 * 10 ^ 7 + 9.61 * 10 ^ 9) * (a + 1) ^ 2 ≤ R := by
      have : (4.104 * 10 ^ 7 + 9.61 * 10 ^ 9) * (a + 1) ^ 2 ≤ 10 ^ 14 * (a + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ R ^ 4 * μ)
    linarith [show R * (R ^ 4 * μ) = R ^ 5 * μ by ring,
      show (4.104 * 10 ^ 7 + 9.61 * 10 ^ 9) * (a + 1) ^ 2 * (R ^ 4 * μ) =
        4.104 * 10 ^ 7 * (a + 1) ^ 2 * (R ^ 4 * μ) + 9.61 * 10 ^ 9 * (a + 1) ^ 2 * (R ^ 4 * μ) by ring]
  linarith

end Sizes

end ThermoBlowup
