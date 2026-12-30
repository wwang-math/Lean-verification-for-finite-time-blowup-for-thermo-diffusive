/-
Copyright (c) 2026. All rights reserved.

Theorem `ampadjv4:theorem` for the actual amplitude row, part 21: the size of the remainder.

With `R = 10¹⁴(1 + K_A)(1 + K_N)²(1 + C_q)(1 + K)(a + 1)⁶⁵` every polynomial ingredient
(`Ψ̄`, `C₁`, `c_Σ`, `|λ|/μ`, `1 + N²`, …) is at most `R`, and then
`S̄ ≤ 2052R⁴μP`, `Σ̄ ≤ 3012R⁴μP`, `B_c ≤ 10R²μ`, `C_h ≤ 23534R⁴μP`, `V_c ≤ 8212R⁴μP`, so that
`√B_U + √B_V ≤ 35400R⁴μP` (`final_sizes`).
-/
import ThermoBlowup.ActualB20

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- **Polynomials are eventually below exponentials.** -/
lemma eventually_poly_le_exp (D c : ℝ) (k : ℕ) (hc : 0 < c) :
    ∀ᶠ a in atTop, D * (a + 1) ^ k ≤ exp (c * a) := by
  have h := isLittleO_pow_exp_pos_mul_atTop k hc
  have hε : 0 < 1 / ((|D| + 1) * 2 ^ k) := by positivity
  have hb := h.bound hε
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with a ha ha1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos (exp_pos _)]
    at ha
  have h1 : (a + 1) ^ k ≤ 2 ^ k * a ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) k
  have h2 : D * (a + 1) ^ k ≤ (|D| + 1) * (2 ^ k * a ^ k) := by
    have : D ≤ |D| + 1 := by linarith [le_abs_self D]
    calc D * (a + 1) ^ k ≤ (|D| + 1) * (a + 1) ^ k :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ (|D| + 1) * (2 ^ k * a ^ k) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : (|D| + 1) * (2 ^ k * a ^ k) ≤ exp (c * a) := by
    have := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ (|D| + 1) * 2 ^ k)
    rw [show (|D| + 1) * 2 ^ k * (1 / ((|D| + 1) * 2 ^ k) * exp (c * a)) = exp (c * a) by
      field_simp] at this
    linarith
  linarith

/-- The standing hypotheses for the size of the remainder. -/
structure FinHyp (a ν μ P Cq K KA KN lam Np : ℝ) : Prop where
  ha : 400 ≤ a
  hν1 : 1 / 2 ≤ ν
  hν2 : ν < 1
  hPa : exp (a / 3) ≤ P ∧ P ≤ exp a
  hm1 : 1 / 120 ≤ P * exp (-(a / 2)) ∧ P * exp (-(a / 2)) ≤ 120 * a ^ 2
  hμ : P ^ (-(1 / ν)) / 10 ^ 5 ≤ μ ∧ μ ≤ 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν))
  hCq : 0 ≤ Cq
  hK : 0 ≤ K
  hKA : 0 ≤ KA
  hKN : 0 ≤ KN
  hlam : |lam| ≤ KA * (a + 1) ^ 21 * μ
  hNp0 : 0 ≤ Np
  hNp : Np ≤ KN * (a + 1) ^ 19
  hPbig : 10 ^ 40 * (1 + KA) * (1 + Cq) * (a + 1) ^ 30 ≤ P
  hPD : clDbig K Cq * (a + 1) ^ 12 ≤ P

/-- `R = 10¹⁴(1 + K_A)(1 + K_N)²(1 + C_q)(1 + K)(a + 1)⁶⁵`. -/
noncomputable def finR (a Cq K KA KN : ℝ) : ℝ :=
  10 ^ 14 * (1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (1 + K) * (a + 1) ^ 65

section Fin

variable {a ν μ P Cq K KA KN lam Np : ℝ}

lemma FinHyp.P0 (h : FinHyp a ν μ P Cq K KA KN lam Np) : 0 < P :=
  lt_of_lt_of_le (exp_pos _) h.hPa.1
lemma FinHyp.a0 (h : FinHyp a ν μ P Cq K KA KN lam Np) : 0 < a := by linarith [h.ha]
lemma FinHyp.ν0 (h : FinHyp a ν μ P Cq K KA KN lam Np) : 0 < ν := by linarith [h.hν1]
lemma FinHyp.L1 (h : FinHyp a ν μ P Cq K KA KN lam Np) : 1 ≤ ν⁻¹ := by
  rw [le_inv_comm₀ one_pos h.ν0, inv_one]; linarith [h.hν2]
lemma FinHyp.L2 (h : FinHyp a ν μ P Cq K KA KN lam Np) : ν⁻¹ ≤ 2 := by
  rw [inv_le_comm₀ h.ν0 (by norm_num)]; linarith [h.hν1]
lemma FinHyp.A1 (h : FinHyp a ν μ P Cq K KA KN lam Np) : 1 ≤ a + 1 := by linarith [h.ha]

lemma FinHyp.Pbig' (h : FinHyp a ν μ P Cq K KA KN lam Np) : 10 ^ 40 * (a + 1) ^ 30 ≤ P := by
  have h1 : (1 : ℝ) ≤ (1 + KA) * (1 + Cq) := by nlinarith [h.hKA, h.hCq]
  have h2 : 10 ^ 40 * (a + 1) ^ 30 ≤ 10 ^ 40 * (1 + KA) * (1 + Cq) * (a + 1) ^ 30 := by
    have := h.A1
    have h3 : 0 ≤ 10 ^ 40 * (a + 1) ^ 30 := by positivity
    nlinarith
  linarith [h.hPbig]

lemma FinHyp.P1 (h : FinHyp a ν μ P Cq K KA KN lam Np) : 10 ^ 40 ≤ P := by
  have := h.Pbig'
  have : (1 : ℝ) ≤ (a + 1) ^ 30 := one_le_pow₀ h.A1
  nlinarith

lemma FinHyp.μ0 (h : FinHyp a ν μ P Cq K KA KN lam Np) : 0 < μ :=
  lt_of_lt_of_le (by have := h.P0; positivity) h.hμ.1

/-- `μ ≤ 10⁵a⁶/P`. -/
lemma FinHyp.μ_le (h : FinHyp a ν μ P Cq K KA KN lam Np) : μ ≤ 10 ^ 5 * a ^ 6 / P := by
  have hP0 := h.P0
  have hL1 := h.L1
  have hrp : P ^ (-(1 / ν)) ≤ P ^ (-1 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith [h.P1])
    rw [one_div]; linarith
  have : P ^ (-1 : ℝ) = 1 / P := by rw [Real.rpow_neg_one, one_div]
  calc μ ≤ 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν)) := h.hμ.2
    _ ≤ 10 ^ 5 * a ^ 6 * (1 / P) := by rw [← this]; gcongr
    _ = 10 ^ 5 * a ^ 6 / P := by ring

/-- `μ ≥ 1/(10⁵P²)`. -/
lemma FinHyp.μ_ge (h : FinHyp a ν μ P Cq K KA KN lam Np) : 1 / (10 ^ 5 * P ^ 2) ≤ μ := by
  have hP0 := h.P0
  have hL2 := h.L2
  have hrp : P ^ (-2 : ℝ) ≤ P ^ (-(1 / ν)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith [h.P1])
    rw [one_div]; linarith
  have : P ^ (-2 : ℝ) = 1 / P ^ 2 := by
    rw [Real.rpow_neg hP0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      one_div]
  have h1 := h.hμ.1
  rw [this] at hrp
  calc 1 / (10 ^ 5 * P ^ 2) = 1 / P ^ 2 / 10 ^ 5 := by ring
    _ ≤ P ^ (-(1 / ν)) / 10 ^ 5 := div_le_div_of_nonneg_right hrp (by norm_num)
    _ ≤ μ := h1

/-- `C_qP²e^{-Z} ≤ C_qμ/P⁹⁰` (very small). -/
lemma FinHyp.Ec_le (h : FinHyp a ν μ P Cq K KA KN lam Np) :
    Cq * P ^ 2 * exp (-(100 * log P)) ≤ Cq * μ / P ^ 90 := by
  have hP0 := h.P0
  have hP1 := h.P1
  rw [exp_cutZ hP0]
  have hμ := h.μ_ge
  have hCq := h.hCq
  have e : Cq * P ^ 2 * (1 / P ^ 100) = Cq * (1 / P ^ 98) := by field_simp
  rw [e]
  have h1 : 1 / P ^ 98 ≤ μ / P ^ 90 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : 1 ≤ μ * (10 ^ 5 * P ^ 2) := by
      rw [div_le_iff₀ (by positivity)] at hμ; linarith
    have h3 : P ^ 90 * (10 ^ 5 * P ^ 2) ≤ P ^ 98 := by
      have : 10 ^ 5 ≤ P ^ 6 := by
        have : (10 : ℝ) ^ 40 ≤ P := hP1
        have : (10 : ℝ) ^ 5 ≤ P := by linarith
        nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 5) this 6,
          show ((10 : ℝ) ^ 5) ≤ (10 ^ 5) ^ 6 by norm_num]
      have e2 : P ^ 98 = P ^ 90 * P ^ 2 * P ^ 6 := by ring
      rw [e2]
      have : 0 ≤ P ^ 90 * P ^ 2 := by positivity
      nlinarith
    have hμ0 := h.μ0
    have h4 : P ^ 90 * 1 ≤ P ^ 90 * (μ * (10 ^ 5 * P ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 : μ * (P ^ 90 * (10 ^ 5 * P ^ 2)) ≤ μ * P ^ 98 := mul_le_mul_of_nonneg_left h3 hμ0.le
    have e : P ^ 90 * (μ * (10 ^ 5 * P ^ 2)) = μ * (P ^ 90 * (10 ^ 5 * P ^ 2)) := by ring
    linarith
  calc Cq * (1 / P ^ 98) ≤ Cq * (μ / P ^ 90) := mul_le_mul_of_nonneg_left h1 hCq
    _ = Cq * μ / P ^ 90 := by ring

/-- `e^{-a(L-1)/2} ≤ 1.2·10⁷a²μP`. -/
lemma FinHyp.expL_le (h : FinHyp a ν μ P Cq K KA KN lam Np) :
    exp (-(a * (ν⁻¹ - 1) / 2)) ≤ 1.2 * 10 ^ 7 * a ^ 2 * μ * P := by
  have hP0 := h.P0
  have hL1 := h.L1
  have hL2 := h.L2
  have ha0 := h.a0
  have hm := h.hm1.2
  -- `e^{-a/2} ≤ 120a²/P`
  have hm' : exp (-(a / 2)) ≤ 120 * a ^ 2 / P := by rw [le_div_iff₀ hP0]; linarith
  have hb1 : 1 ≤ 120 * a ^ 2 := by nlinarith [h.ha]
  have e1 : exp (-(a * (ν⁻¹ - 1) / 2)) = exp (-(a / 2)) ^ (ν⁻¹ - 1) := by
    rw [← Real.exp_mul]; congr 1; ring
  rw [e1]
  have k1 : exp (-(a / 2)) ^ (ν⁻¹ - 1) ≤ (120 * a ^ 2 / P) ^ (ν⁻¹ - 1) :=
    Real.rpow_le_rpow (exp_pos _).le hm' (by linarith)
  have k2 : (120 * a ^ 2 / P) ^ (ν⁻¹ - 1) = (120 * a ^ 2) ^ (ν⁻¹ - 1) / P ^ (ν⁻¹ - 1) :=
    Real.div_rpow (by positivity) hP0.le _
  have k3 : (120 * a ^ 2) ^ (ν⁻¹ - 1) ≤ 120 * a ^ 2 := by
    calc (120 * a ^ 2) ^ (ν⁻¹ - 1) ≤ (120 * a ^ 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
      _ = 120 * a ^ 2 := Real.rpow_one _
  have k4 : 1 / P ^ (ν⁻¹ - 1) ≤ 10 ^ 5 * μ * P := by
    have e : P ^ (ν⁻¹ - 1) = P ^ ν⁻¹ / P := by
      rw [Real.rpow_sub hP0, Real.rpow_one]
    rw [e, one_div_div]
    have hμ1 := h.hμ.1
    have e2 : P ^ (-(1 / ν)) = 1 / P ^ ν⁻¹ := by
      rw [one_div ν, Real.rpow_neg hP0.le, one_div]
    rw [e2, div_div] at hμ1
    have hPL : 0 < P ^ ν⁻¹ := Real.rpow_pos_of_pos hP0 _
    have h1 : 1 ≤ μ * (P ^ ν⁻¹ * 10 ^ 5) := by rwa [div_le_iff₀ (by positivity)] at hμ1
    rw [div_le_iff₀ hPL]
    have h2 := mul_le_mul_of_nonneg_left h1 hP0.le
    have e3 : P * (μ * (P ^ ν⁻¹ * 10 ^ 5)) = 10 ^ 5 * μ * P * P ^ ν⁻¹ := by ring
    linarith
  calc exp (-(a / 2)) ^ (ν⁻¹ - 1) ≤ (120 * a ^ 2) ^ (ν⁻¹ - 1) / P ^ (ν⁻¹ - 1) := by
        rw [← k2]; exact k1
    _ = (120 * a ^ 2) ^ (ν⁻¹ - 1) * (1 / P ^ (ν⁻¹ - 1)) := by ring
    _ ≤ (120 * a ^ 2) * (10 ^ 5 * μ * P) :=
        mul_le_mul k3 k4 (by positivity) (by positivity)
    _ = 1.2 * 10 ^ 7 * a ^ 2 * μ * P := by ring

/-- The regime of the coefficient bounds. -/
lemma FinHyp.regime (h : FinHyp a ν μ P Cq K KA KN lam Np) : Regime a ν P where
  ha := h.ha
  hν1 := h.hν1
  hν2 := h.hν2
  hlog := by
    have := Real.log_le_log h.P0 h.hPa.2
    rwa [Real.log_exp] at this
  hP := by linarith [h.P1]
  hPA := by
    have := h.Pbig'
    have h1 : (a + 1) ^ 12 ≤ (a + 1) ^ 30 := pow_le_pow_right₀ h.A1 (by norm_num)
    have h2 : 10 ^ 30 * (a + 1) ^ 12 ≤ 10 ^ 40 * (a + 1) ^ 30 := by
      have : (0 : ℝ) ≤ (a + 1) ^ 12 := by positivity
      nlinarith
    linarith

/-- `e^{a/2} ≤ 120P` and `e^a ≤ P³`. -/
lemma FinHyp.exp_bounds (h : FinHyp a ν μ P Cq K KA KN lam Np) :
    exp (a / 2) ≤ 120 * P ∧ exp a ≤ P ^ 3 := by
  have hP0 := h.P0
  constructor
  · have h1 := h.hm1.1
    have e : exp (a / 2) * exp (-(a / 2)) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (a / 2), exp_pos (-(a / 2))]
  · have h1 := h.hPa.1
    have e : exp a = exp (a / 3) ^ 3 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [e]
    exact pow_le_pow_left₀ (exp_pos _).le h1 3

/-- `1/(νPm(1)) ≤ 240`. -/
lemma FinHyp.inv_νPm (h : FinHyp a ν μ P Cq K KA KN lam Np) : 1 / (ν * P * gw a 1) ≤ 240 := by
  have hg1 : gw a 1 = exp (-(a / 2)) := by unfold gw; congr 1; ring
  rw [hg1, div_le_iff₀ (by have := h.P0; have := h.ν0; positivity)]
  have h1 := h.hm1.1
  have h2 := h.hν1
  have h3 : 0 ≤ P * exp (-(a / 2)) := by have := h.P0; positivity
  nlinarith

set_option maxHeartbeats 2000000 in
/-- The ingredient bounds by `R`. -/
lemma FinHyp.R_bounds (h : FinHyp a ν μ P Cq K KA KN lam Np) :
    1 ≤ finR a Cq K KA KN ∧ 1.2 * 10 ^ 7 * a ^ 2 ≤ finR a Cq K KA KN ∧
      12000 * (a + 1) ≤ finR a Cq K KA KN ∧ 1 + KA * (a + 1) ^ 21 ≤ finR a Cq K KA KN ∧
      1 + Np ^ 2 ≤ finR a Cq K KA KN ∧ 1 + Cq ≤ finR a Cq K KA KN ∧
      4 * 10 ^ 6 * (1 + K) * (a + 1) ^ 2 ≤ finR a Cq K KA KN ∧
      3.4 * 10 ^ 11 * (1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (a + 1) ^ 65 ≤ finR a Cq K KA KN := by
  have hA := h.A1
  have hKA := h.hKA
  have hKN := h.hKN
  have hCq := h.hCq
  have hK := h.hK
  set A := a + 1 with hAdef
  have hA65 : 1 ≤ A ^ 65 := one_le_pow₀ hA
  have hW1 : 1 ≤ (1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (1 + K) := by
    have h1 : 1 ≤ (1 + KN) ^ 2 := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ (1 + KA) * (1 + KN) ^ 2 := by nlinarith
    have h3 : 1 ≤ (1 + KA) * (1 + KN) ^ 2 * (1 + Cq) := by nlinarith
    nlinarith
  set W := (1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (1 + K) with hWdef
  have hR : finR a Cq K KA KN = 10 ^ 14 * W * A ^ 65 := by unfold finR; rw [hWdef, hAdef]; ring
  have hAk : ∀ k : ℕ, k ≤ 65 → A ^ k ≤ A ^ 65 := fun k hk => pow_le_pow_right₀ hA hk
  have hWge : ∀ x : ℝ, 0 ≤ x → x ≤ W → ∀ k : ℕ, k ≤ 65 → ∀ c : ℝ, 0 ≤ c → c ≤ 10 ^ 14 →
      c * x * A ^ k ≤ finR a Cq K KA KN := by
    intro x hx hxW k hk c hc hc'
    rw [hR]
    have h1 := hAk k hk
    calc c * x * A ^ k ≤ 10 ^ 14 * W * A ^ 65 := by
          apply mul_le_mul (mul_le_mul hc' hxW hx (by norm_num)) h1 (by positivity) (by positivity)
      _ = 10 ^ 14 * W * A ^ 65 := rfl
  -- the factor bounds `x ≤ W`
  have hKA1 : 0 ≤ 1 + KA := by linarith
  have hKN1 : 1 ≤ (1 + KN) ^ 2 := one_le_pow₀ (by linarith)
  have hCq1 : 1 ≤ 1 + Cq := by linarith
  have hK1 : 1 ≤ 1 + K := by linarith
  have hY1 : 1 ≤ (1 + KN) ^ 2 * (1 + Cq) * (1 + K) := by
    have : 1 ≤ (1 + KN) ^ 2 * (1 + Cq) := one_le_mul_of_one_le_of_one_le hKN1 hCq1
    exact one_le_mul_of_one_le_of_one_le this hK1
  have hxKA : 1 + KA ≤ W := by
    rw [hWdef, show (1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (1 + K) =
      (1 + KA) * ((1 + KN) ^ 2 * (1 + Cq) * (1 + K)) by ring]
    exact le_mul_of_one_le_right hKA1 hY1
  have hxKN : (1 + KN) ^ 2 ≤ W := by
    have h1 : 1 ≤ (1 + KA) * (1 + Cq) * (1 + K) := by
      have : 1 ≤ (1 + KA) * (1 + Cq) := one_le_mul_of_one_le_of_one_le (by linarith) hCq1
      exact one_le_mul_of_one_le_of_one_le this hK1
    rw [hWdef, show (1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (1 + K) =
      (1 + KN) ^ 2 * ((1 + KA) * (1 + Cq) * (1 + K)) by ring]
    exact le_mul_of_one_le_right (sq_nonneg _) h1
  have hxCq : 1 + Cq ≤ W := by
    have h1 : 1 ≤ (1 + KA) * (1 + KN) ^ 2 * (1 + K) := by
      have : 1 ≤ (1 + KA) * (1 + KN) ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) hKN1
      exact one_le_mul_of_one_le_of_one_le this hK1
    rw [hWdef, show (1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (1 + K) =
      (1 + Cq) * ((1 + KA) * (1 + KN) ^ 2 * (1 + K)) by ring]
    exact le_mul_of_one_le_right (by linarith) h1
  have hxK : 1 + K ≤ W := by
    have h1 : 1 ≤ (1 + KA) * (1 + KN) ^ 2 * (1 + Cq) := by
      have : 1 ≤ (1 + KA) * (1 + KN) ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) hKN1
      exact one_le_mul_of_one_le_of_one_le this hCq1
    rw [hWdef, show (1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (1 + K) =
      (1 + K) * ((1 + KA) * (1 + KN) ^ 2 * (1 + Cq)) by ring]
    exact le_mul_of_one_le_right (by linarith) h1
  have hxP : (1 + KA) * (1 + KN) ^ 2 * (1 + Cq) ≤ W := by
    rw [hWdef]; exact le_mul_of_one_le_right (by positivity) hK1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hWge 1 zero_le_one hW1 0 (by norm_num) 1 zero_le_one (by norm_num)
    simpa using this
  · have h1 := hWge 1 zero_le_one hW1 2 (by norm_num) (1.2 * 10 ^ 7) (by norm_num) (by norm_num)
    have h2 : a ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by linarith [h.ha]) (by linarith) 2
    have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1.2 * 10 ^ 7)
    have e : 1.2 * 10 ^ 7 * 1 * A ^ 2 = 1.2 * 10 ^ 7 * A ^ 2 := by ring
    linarith
  · have h1 := hWge 1 zero_le_one hW1 1 (by norm_num) 12000 (by norm_num) (by norm_num)
    simpa using h1
  · have h1 := hWge (1 + KA) hKA1 hxKA 21 (by norm_num) 1 zero_le_one (by norm_num)
    have h2 : 1 ≤ A ^ 21 := one_le_pow₀ hA
    have h3 : 0 ≤ KA * A ^ 21 := by positivity
    have e : 1 * (1 + KA) * A ^ 21 = A ^ 21 + KA * A ^ 21 := by ring
    linarith
  · have h1 := hWge ((1 + KN) ^ 2) (sq_nonneg _) hxKN 38 (by norm_num) 1 zero_le_one (by norm_num)
    have hNp := h.hNp
    have hNp0 := h.hNp0
    have h2 : Np ^ 2 ≤ (KN * A ^ 19) ^ 2 := pow_le_pow_left₀ hNp0 hNp 2
    have h4 : 1 ≤ A ^ 38 := one_le_pow₀ hA
    have h5 : 0 ≤ KN * A ^ 38 := by positivity
    have e1 : (KN * A ^ 19) ^ 2 = KN ^ 2 * A ^ 38 := by ring
    have e2 : 1 * (1 + KN) ^ 2 * A ^ 38 = A ^ 38 + 2 * (KN * A ^ 38) + KN ^ 2 * A ^ 38 := by ring
    linarith
  · have h1 := hWge (1 + Cq) (by linarith : (0 : ℝ) ≤ 1 + Cq) hxCq 0 (by norm_num) 1 zero_le_one
      (by norm_num)
    simpa using h1
  · have h1 := hWge (1 + K) (by linarith : (0 : ℝ) ≤ 1 + K) hxK 2 (by norm_num) (4 * 10 ^ 6)
      (by norm_num) (by norm_num)
    linarith
  · have h1 := hWge ((1 + KA) * (1 + KN) ^ 2 * (1 + Cq)) (by positivity) hxP 65 le_rfl
      (3.4 * 10 ^ 11) (by norm_num) (by norm_num)
    linarith

lemma FinHyp.μ1 (h : FinHyp a ν μ P Cq K KA KN lam Np) : μ ≤ 1 := by
  have h1 := h.μ_le
  have hP0 := h.P0
  have h2 : 10 ^ 5 * a ^ 6 ≤ P := by
    have hb := h.Pbig'
    have h3 : a ^ 6 ≤ (a + 1) ^ 30 := by
      calc a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ h.a0.le (by linarith) 6
        _ ≤ (a + 1) ^ 30 := pow_le_pow_right₀ h.A1 (by norm_num)
    have : 10 ^ 5 * a ^ 6 ≤ 10 ^ 40 * (a + 1) ^ 30 := by
      have : (0 : ℝ) ≤ a ^ 6 := by positivity
      nlinarith
    linarith
  calc μ ≤ 10 ^ 5 * a ^ 6 / P := h1
    _ ≤ 1 := by rw [div_le_one hP0]; exact h2

lemma FinHyp.lam_le (h : FinHyp a ν μ P Cq K KA KN lam Np) :
    |lam| ≤ finR a Cq K KA KN * μ ∧ |lam - μ| ≤ finR a Cq K KA KN * μ := by
  obtain ⟨-, -, -, hC0, -, -, -, -⟩ := h.R_bounds
  have hμ0 := h.μ0
  have h1 := h.hlam
  have hKA : KA * (a + 1) ^ 21 ≤ 1 + KA * (a + 1) ^ 21 := by linarith
  constructor
  · calc |lam| ≤ KA * (a + 1) ^ 21 * μ := h1
      _ ≤ finR a Cq K KA KN * μ := mul_le_mul_of_nonneg_right (hKA.trans hC0) hμ0.le
  · calc |lam - μ| ≤ |lam| + |μ| := abs_sub _ _
      _ ≤ KA * (a + 1) ^ 21 * μ + μ := by rw [abs_of_pos hμ0]; linarith
      _ = (1 + KA * (a + 1) ^ 21) * μ := by ring
      _ ≤ finR a Cq K KA KN * μ := mul_le_mul_of_nonneg_right hC0 hμ0.le

/-- `E_c ≤ Rμ` and `E_cP ≤ Rμ`. -/
lemma FinHyp.Ec_R (h : FinHyp a ν μ P Cq K KA KN lam Np) :
    Cq * P ^ 2 * exp (-(100 * log P)) ≤ finR a Cq K KA KN * μ ∧
      Cq * P ^ 2 * exp (-(100 * log P)) * P ≤ finR a Cq K KA KN * μ := by
  obtain ⟨hR1, -, -, -, -, hCqR, -, -⟩ := h.R_bounds
  have h1 := h.Ec_le
  have hP0 := h.P0
  have hP1 := h.P1
  have hμ0 := h.μ0
  have hCq := h.hCq
  have hP90 : 1 ≤ P ^ 90 := one_le_pow₀ (by linarith)
  have hP89 : P ≤ P ^ 90 := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 90 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have k1 : Cq * μ / P ^ 90 ≤ Cq * μ := div_le_self (by positivity) hP90
  have k2 : Cq * μ ≤ finR a Cq K KA KN * μ := mul_le_mul_of_nonneg_right (by linarith) hμ0.le
  constructor
  · linarith
  · have k3 : Cq * P ^ 2 * exp (-(100 * log P)) * P ≤ Cq * μ / P ^ 90 * P :=
      mul_le_mul_of_nonneg_right h1 hP0.le
    have k4 : Cq * μ / P ^ 90 * P ≤ Cq * μ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hP89 (by positivity)
    linarith

/-- The first factor of `Ψ̄`. -/
lemma psi_factor1 {a KA : ℝ} (ha : 0 ≤ a) (hKA : 0 ≤ KA) :
    1 + 3 * 10 ^ 9 * a ^ 6 * exp 1 * (1 + KA * (a + 1) ^ 21) ≤ 10 ^ 10 * (1 + KA) * (a + 1) ^ 27 := by
  have hA : 1 ≤ a + 1 := by linarith
  have he3 : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have ha6 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ ha (by linarith) 6
  have hA21 : 1 ≤ (a + 1) ^ 21 := one_le_pow₀ hA
  have hA27 : 1 ≤ (a + 1) ^ 27 := one_le_pow₀ hA
  have hC0' : 1 + KA * (a + 1) ^ 21 ≤ (1 + KA) * (a + 1) ^ 21 := by
    have e : (1 + KA) * (a + 1) ^ 21 = (a + 1) ^ 21 + KA * (a + 1) ^ 21 := by ring
    linarith
  have k1 : 3 * 10 ^ 9 * a ^ 6 * exp 1 * (1 + KA * (a + 1) ^ 21) ≤
      3 * 10 ^ 9 * (a + 1) ^ 6 * 3 * ((1 + KA) * (a + 1) ^ 21) := by
    have : 0 ≤ 1 + KA * (a + 1) ^ 21 := by positivity
    gcongr
  have e : 3 * 10 ^ 9 * (a + 1) ^ 6 * 3 * ((1 + KA) * (a + 1) ^ 21) =
      9 * 10 ^ 9 * ((1 + KA) * (a + 1) ^ 27) := by ring
  have k2 : 1 ≤ (1 + KA) * (a + 1) ^ 27 := one_le_mul_of_one_le_of_one_le (by linarith) hA27
  have e2 : 10 ^ 10 * (1 + KA) * (a + 1) ^ 27 = 10 ^ 10 * ((1 + KA) * (a + 1) ^ 27) := by ring
  linarith

/-- The centre term of `Ψ̄`: `2N/√(e^{-1}/a) ≤ 4K_NA²⁰`. -/
lemma psi_centre {a Np KN : ℝ} (ha : 0 < a) (hNp0 : 0 ≤ Np) (hNp : Np ≤ KN * (a + 1) ^ 19) :
    2 * Np / √(exp (-1) * (1 / a)) ≤ 4 * KN * (a + 1) ^ 20 := by
  have hA : 0 < a + 1 := by linarith
  have h3a : 3 * a ≤ 4 * (a + 1) ^ 2 := by nlinarith
  have hs : 1 / (2 * (a + 1)) ≤ √(exp (-1) * (1 / a)) := by
    apply Real.le_sqrt_of_sq_le
    have h2 : 1 / 3 ≤ exp (-1 : ℝ) := by
      rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos 1)]
      have := Real.exp_one_lt_d9; linarith
    have h3 : (1 / (2 * (a + 1))) ^ 2 ≤ 1 / 3 * (1 / a) := by
      rw [show (1 / (2 * (a + 1))) ^ 2 = 1 / (4 * (a + 1) ^ 2) by
          rw [div_pow, one_pow, mul_pow]; norm_num,
        show 1 / 3 * (1 / a) = 1 / (3 * a) by rw [one_div_mul_one_div]]
      exact one_div_le_one_div_of_le (by positivity) h3a
    exact h3.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hs0 : 0 < 1 / (2 * (a + 1)) := by positivity
  calc 2 * Np / √(exp (-1) * (1 / a)) ≤ 2 * Np / (1 / (2 * (a + 1))) :=
        div_le_div_of_nonneg_left (by positivity) hs0 hs
    _ = 4 * Np * (a + 1) := by field_simp; ring
    _ ≤ 4 * (KN * (a + 1) ^ 19) * (a + 1) := by gcongr
    _ = 4 * KN * (a + 1) ^ 20 := by ring

/-- `1 + N² ≤ (1 + K_N)²A³⁸`. -/
lemma aux_N2 {KN Np A : ℝ} (hKN : 0 ≤ KN) (hNp0 : 0 ≤ Np) (hNp : Np ≤ KN * A ^ 19)
    (hA : 1 ≤ A) : 1 + Np ^ 2 ≤ (1 + KN) ^ 2 * A ^ 38 := by
  have h2 : Np ^ 2 ≤ (KN * A ^ 19) ^ 2 := pow_le_pow_left₀ hNp0 hNp 2
  have h4 : 1 ≤ A ^ 38 := one_le_pow₀ hA
  have h5 : 0 ≤ KN * A ^ 38 := by positivity
  have e1 : (KN * A ^ 19) ^ 2 = KN ^ 2 * A ^ 38 := by ring
  have e2 : (1 + KN) ^ 2 * A ^ 38 = A ^ 38 + 2 * (KN * A ^ 38) + KN ^ 2 * A ^ 38 := by ring
  linarith

/-- The forcing term of `Ψ̄`. -/
lemma psi_forcing {L e Ec P Cq KN Np A : ℝ} (hL0 : 0 ≤ L) (hL2 : L ≤ 2) (he0 : 0 ≤ e)
    (he : e ≤ P ^ 3) (hE0 : 0 ≤ Ec) (hE : Ec ≤ Cq / P ^ 90) (hP : 1 ≤ P) (hCq : 0 ≤ Cq)
    (hN : 1 + Np ^ 2 ≤ (1 + KN) ^ 2 * A ^ 38) (hKN : 0 ≤ KN) (hA : 1 ≤ A) :
    5 * (L * e * Ec * (1 + L) * (1 + Np ^ 2)) ≤ 30 * (1 + Cq) * (1 + KN) ^ 2 * A ^ 38 := by
  have hP0 : 0 < P := by linarith
  have k1 : e * Ec ≤ P ^ 3 * (Cq / P ^ 90) := mul_le_mul he hE hE0 (by positivity)
  have k2 : P ^ 3 * (Cq / P ^ 90) ≤ Cq := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have h1 : P ^ 3 ≤ P ^ 90 := pow_le_pow_right₀ hP (by norm_num)
    calc P ^ 3 * Cq ≤ P ^ 90 * Cq := mul_le_mul_of_nonneg_right h1 hCq
      _ = Cq * P ^ 90 := by ring
  have k3 : e * Ec ≤ Cq := k1.trans k2
  have k4 : L * (1 + L) ≤ 6 := by nlinarith
  have k5 : L * e * Ec * (1 + L) * (1 + Np ^ 2) = (L * (1 + L)) * (e * Ec) * (1 + Np ^ 2) := by ring
  have k6 : (L * (1 + L)) * (e * Ec) * (1 + Np ^ 2) ≤ 6 * Cq * ((1 + KN) ^ 2 * A ^ 38) := by
    apply mul_le_mul (mul_le_mul k4 k3 (by positivity) (by norm_num)) hN (by positivity)
      (by positivity)
  have k7 : 6 * Cq * ((1 + KN) ^ 2 * A ^ 38) ≤ 6 * (1 + Cq) * ((1 + KN) ^ 2 * A ^ 38) := by
    have : 0 ≤ (1 + KN) ^ 2 * A ^ 38 := by positivity
    have : 6 * Cq ≤ 6 * (1 + Cq) := by linarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have e : 30 * (1 + Cq) * (1 + KN) ^ 2 * A ^ 38 = 5 * (6 * (1 + Cq) * ((1 + KN) ^ 2 * A ^ 38)) := by
    ring
  rw [k5, e]
  linarith

/-- `4K_NA²⁰ ≤ 4(1 + C_q)(1 + K_N)²A³⁸`. -/
lemma aux_k1 {KN Cq A : ℝ} (hKN : 0 ≤ KN) (hCq : 0 ≤ Cq) (hA : 1 ≤ A) :
    4 * KN * A ^ 20 ≤ 4 * (1 + Cq) * (1 + KN) ^ 2 * A ^ 38 := by
  have h1 : KN ≤ (1 + Cq) * (1 + KN) ^ 2 := by
    have : KN ≤ (1 + KN) ^ 2 := by nlinarith
    have : (1 + KN) ^ 2 ≤ (1 + Cq) * (1 + KN) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by linarith)
    linarith
  have h2 : A ^ 20 ≤ A ^ 38 := pow_le_pow_right₀ hA (by norm_num)
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  have e : 4 * (1 + Cq) * (1 + KN) ^ 2 * A ^ 38 = 4 * ((1 + Cq) * (1 + KN) ^ 2 * A ^ 38) := by ring
  have e2 : 4 * KN * A ^ 20 = 4 * (KN * A ^ 20) := by ring
  linarith

/-- `Ψ̄ ≤ R`. -/
lemma FinHyp.Psi_le (h : FinHyp a ν μ P Cq K KA KN lam Np) :
    clPsiM a ν P Cq (1 + KA * (a + 1) ^ 21) Np ≤ finR a Cq K KA KN := by
  obtain ⟨-, -, -, -, -, -, -, hR65⟩ := h.R_bounds
  have hA := h.A1
  have ha0 := h.a0
  have f1 := psi_factor1 ha0.le h.hKA
  have f2 := psi_centre ha0 h.hNp0 h.hNp
  have hN := aux_N2 h.hKN h.hNp0 h.hNp hA
  obtain ⟨-, hP3⟩ := h.exp_bounds
  have hex : expSq (a * ν⁻¹ / 2) 1 ≤ P ^ 3 := by
    unfold expSq
    have : a * ν⁻¹ / 2 * 1 ^ 2 ≤ a := by
      have : a * ν⁻¹ ≤ a * 2 := mul_le_mul_of_nonneg_left h.L2 ha0.le
      linarith
    exact (exp_le_exp.mpr this).trans hP3
  have hEc : Cq * P ^ 2 * exp (-(100 * log P)) ≤ Cq / P ^ 90 := by
    refine h.Ec_le.trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_of_le_one_right h.hCq h.μ1
  have hE0 : 0 ≤ Cq * P ^ 2 * exp (-(100 * log P)) := by have := h.hCq; positivity
  have f3 := psi_forcing (by linarith [h.L1]) h.L2 (expSq_pos _ _).le hex hE0 hEc
    (by linarith [h.P1]) h.hCq hN h.hKN hA
  have k1 := aux_k1 h.hKN h.hCq hA
  have f4 : 2 * Np / √(exp (-1) * (1 / a)) + 5 * (ν⁻¹ * expSq (a * ν⁻¹ / 2) 1 *
      (Cq * P ^ 2 * exp (-(100 * log P))) * (1 + ν⁻¹) * (1 + Np ^ 2)) ≤
      34 * (1 + Cq) * (1 + KN) ^ 2 * (a + 1) ^ 38 := by
    have e : 34 * (1 + Cq) * (1 + KN) ^ 2 * (a + 1) ^ 38 =
        4 * (1 + Cq) * (1 + KN) ^ 2 * (a + 1) ^ 38 + 30 * (1 + Cq) * (1 + KN) ^ 2 * (a + 1) ^ 38 := by
      ring
    linarith
  have f40 : 0 ≤ 2 * Np / √(exp (-1) * (1 / a)) + 5 * (ν⁻¹ * expSq (a * ν⁻¹ / 2) 1 *
      (Cq * P ^ 2 * exp (-(100 * log P))) * (1 + ν⁻¹) * (1 + Np ^ 2)) := by
    have := expSq_pos (a * ν⁻¹ / 2) 1
    have := h.hNp0
    have := h.L1
    positivity
  unfold clPsiM
  calc (1 + 3 * 10 ^ 9 * a ^ 6 * exp 1 * (1 + KA * (a + 1) ^ 21)) *
        (2 * Np / √(exp (-1) * (1 / a)) + 5 * (ν⁻¹ * expSq (a * ν⁻¹ / 2) 1 *
          (Cq * P ^ 2 * exp (-(100 * log P))) * (1 + ν⁻¹) * (1 + Np ^ 2))) ≤
        (10 ^ 10 * (1 + KA) * (a + 1) ^ 27) * (34 * (1 + Cq) * (1 + KN) ^ 2 * (a + 1) ^ 38) :=
        mul_le_mul f1 f4 f40 (by have := h.hKA; positivity)
    _ = 3.4 * 10 ^ 11 * (1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (a + 1) ^ 65 := by ring
    _ ≤ finR a Cq K KA KN := hR65

/-- `X ≤ 960R²μ`. -/
lemma FinHyp.X_le (h : FinHyp a ν μ P Cq K KA KN lam Np) :
    clX a ν P Cq lam Np ≤ 960 * finR a Cq K KA KN ^ 2 * μ := by
  obtain ⟨hR1, -, -, -, hN, -, -, -⟩ := h.R_bounds
  obtain ⟨hlam, -⟩ := h.lam_le
  obtain ⟨-, hEP⟩ := h.Ec_R
  set R := finR a Cq K KA KN
  have hμ0 := h.μ0
  have hL2 := h.L2
  have hL0 : 0 ≤ ν⁻¹ := by linarith [h.L1]
  have hinv := h.inv_νPm
  unfold clX
  set Y := |lam| * (1 + Np ^ 2) +
    Cq * P ^ 2 * exp (-(100 * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2) with hY
  have hEP0 : 0 ≤ Cq * P ^ 2 * exp (-(100 * log P)) * P := by
    have := h.hCq; have := h.P0; positivity
  have hY' : Y ≤ 4 * R ^ 2 * μ := by
    have e : Y = (|lam| + Cq * P ^ 2 * exp (-(100 * log P)) * P * (1 + ν⁻¹)) * (1 + Np ^ 2) := by
      rw [hY]; ring
    rw [e]
    have k1 : |lam| + Cq * P ^ 2 * exp (-(100 * log P)) * P * (1 + ν⁻¹) ≤ R * μ + R * μ * 3 := by
      have := mul_le_mul hEP (show 1 + ν⁻¹ ≤ 3 by linarith) (by linarith) (by positivity)
      linarith
    have k2 := mul_le_mul k1 hN (by positivity) (by positivity)
    have e2 : (R * μ + R * μ * 3) * R = 4 * R ^ 2 * μ := by ring
    linarith
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  calc Y / (ν * P * gw a 1) = Y * (1 / (ν * P * gw a 1)) := by ring
    _ ≤ (4 * R ^ 2 * μ) * 240 := mul_le_mul hY' hinv
        (div_nonneg zero_le_one (mul_pos (mul_pos h.ν0 h.P0) (gw_pos a 1)).le) (by positivity)
    _ = 960 * R ^ 2 * μ := by ring

/-- `st/m(1) ≤ 12000(a + 1)`. -/
lemma FinHyp.st_m1 (h : FinHyp a ν μ P Cq K KA KN lam Np) :
    clSt P / gw a 1 ≤ 12000 * (a + 1) := by
  have hst := clSt_le h.regime
  have hP0 := h.P0
  have hg1 : gw a 1 = exp (-(a / 2)) := by unfold gw; congr 1; ring
  obtain ⟨he, -⟩ := h.exp_bounds
  have hinv : 1 / gw a 1 = exp (a / 2) := by rw [hg1, exp_neg, one_div, inv_inv]
  have hst0 := clSt_nonneg h.regime.P1
  calc clSt P / gw a 1 = clSt P * (1 / gw a 1) := by ring
    _ ≤ (100 * (a + 1) / P) * (120 * P) := by
        rw [hinv]; exact mul_le_mul hst he (exp_pos _).le (div_nonneg (by linarith [h.A1]) hP0.le)
    _ = 12000 * (a + 1) := by field_simp; ring

/-- `U ≤ 66R³μP`. -/
lemma FinHyp.U_le (h : FinHyp a ν μ P Cq K KA KN lam Np) :
    clU a ν P Cq lam μ (1 + KA * (a + 1) ^ 21) Np ≤ 66 * finR a Cq K KA KN ^ 3 * μ * P := by
  obtain ⟨hR1, hRa, hRA, -, hN, -, -, -⟩ := h.R_bounds
  obtain ⟨-, hlm⟩ := h.lam_le
  obtain ⟨hE, -⟩ := h.Ec_R
  have hΨ := h.Psi_le
  have hexp := h.expL_le
  have hsm := h.st_m1
  set R := finR a Cq K KA KN
  have hμ0 := h.μ0
  have hP0 := h.P0
  have hP1 : 1 ≤ P := by linarith [h.P1]
  have hL2 := h.L2
  have hL0 : 0 ≤ ν⁻¹ := by linarith [h.L1]
  have hm1 := gw_pos a 1
  unfold clU
  have k1 : exp (-(a * (ν⁻¹ - 1) / 2)) ≤ R * μ * P := by
    refine hexp.trans ?_
    have := mul_le_mul_of_nonneg_right hRa (by positivity : (0 : ℝ) ≤ μ * P)
    linarith [show 1.2 * 10 ^ 7 * a ^ 2 * μ * P = 1.2 * 10 ^ 7 * a ^ 2 * (μ * P) by ring,
      show R * μ * P = R * (μ * P) by ring]
  have hΨ0 : 0 ≤ clPsiM a ν P Cq (1 + KA * (a + 1) ^ 21) Np := by
    unfold clPsiM; have := h.hKA; have := h.hNp0; have := h.hCq; have := h.a0
    have := expSq_pos (a * ν⁻¹ / 2) 1
    positivity
  have t1 : 2 * exp (-(a * (ν⁻¹ - 1) / 2)) * clPsiM a ν P Cq (1 + KA * (a + 1) ^ 21) Np ≤
      2 * (R * μ * P) * R := by
    have := mul_le_mul k1 hΨ hΨ0 (by positivity)
    linarith
  have k2 : |lam - μ| + Cq * P ^ 2 * exp (-(100 * log P)) * (1 + ν⁻¹) ≤ 4 * (R * μ) := by
    have := mul_le_mul hE (show 1 + ν⁻¹ ≤ 3 by linarith) (by linarith)
      (by positivity)
    linarith
  have hst0 := clSt_nonneg h.regime.P1
  have k3 : 8 * ν⁻¹ * clSt P * ((|lam - μ| + Cq * P ^ 2 * exp (-(100 * log P)) * (1 + ν⁻¹)) *
      (1 + Np ^ 2) / gw a 1) ≤ 16 * R * (4 * (R * μ)) * R := by
    have e : 8 * ν⁻¹ * clSt P * ((|lam - μ| + Cq * P ^ 2 * exp (-(100 * log P)) * (1 + ν⁻¹)) *
        (1 + Np ^ 2) / gw a 1) = 8 * ν⁻¹ * (clSt P / gw a 1) *
          (|lam - μ| + Cq * P ^ 2 * exp (-(100 * log P)) * (1 + ν⁻¹)) * (1 + Np ^ 2) := by
      field_simp
    rw [e]
    have hE0 : 0 ≤ |lam - μ| + Cq * P ^ 2 * exp (-(100 * log P)) * (1 + ν⁻¹) := by
      have := h.hCq; positivity
    have k4 : 8 * ν⁻¹ * (clSt P / gw a 1) ≤ 16 * R := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left hL2 (by norm_num : (0 : ℝ) ≤ 8)) (hsm.trans hRA)
        (by positivity) (by norm_num)
      linarith
    apply mul_le_mul (mul_le_mul k4 k2 hE0 (by positivity)) hN (by positivity) (by positivity)
  have hR2 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR1 (by norm_num)
  have hμP : μ ≤ μ * P := le_mul_of_one_le_right hμ0.le hP1
  have e1 : 2 * (R * μ * P) * R = 2 * R ^ 2 * (μ * P) := by ring
  have e2 : 16 * R * (4 * (R * μ)) * R = 64 * R ^ 3 * μ := by ring
  have k5 : 2 * R ^ 2 * (μ * P) ≤ 2 * R ^ 3 * (μ * P) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have k6 : 64 * R ^ 3 * μ ≤ 64 * R ^ 3 * (μ * P) := mul_le_mul_of_nonneg_left hμP (by positivity)
  have e3 : 66 * R ^ 3 * μ * P = 2 * R ^ 3 * (μ * P) + 64 * R ^ 3 * (μ * P) := by ring
  linarith

/-- `C₁ ≤ R` and `c_Σ ≤ R`. -/
lemma FinHyp.C1_Csg_le (h : FinHyp a ν μ P Cq K KA KN lam Np) :
    clC1 a ν P K ≤ finR a Cq K KA KN ∧ clCsg a ν P ≤ finR a Cq K KA KN := by
  obtain ⟨-, -, -, -, -, -, hR6, -⟩ := h.R_bounds
  have hr := h.regime
  have hK := h.hK
  have hA2 : 1 ≤ (a + 1) ^ 2 := one_le_pow₀ h.A1
  have hκ := clKap_le hr hK
  have hβ := clβ₂_le hr
  have hβ1 : clβ₂ a ν P ≤ 1 := by
    refine hβ.trans ?_
    rw [div_le_one hr.P0]
    have := hr.AP
    have h1 : 10 ^ 30 * (a + 1) ≤ 10 ^ 30 * (a + 1) ^ 12 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ h.A1 (by norm_num)) (by norm_num)
    linarith [hr.hPA]
  have hβ0 := clβ₂_nonneg (a := a) (ν := ν) (P := P) hr.a0.le (by linarith [h.hν1]) hr.P0.le
  have hκ0 := clKap_nonneg (P := P) hK
  constructor
  · unfold clC1
    have k1 : 72 * clKap P K + 4 ≤ 72 * (10 ^ 4 * K * (a + 1) ^ 2) + 4 := by linarith
    have k2 := mul_le_mul k1 (show 4 + clβ₂ a ν P ≤ 5 by linarith) (by positivity) (by positivity)
    have k3 : (72 * (10 ^ 4 * K * (a + 1) ^ 2) + 4) * 5 ≤ 4 * 10 ^ 6 * (1 + K) * (a + 1) ^ 2 := by
      have : 0 ≤ K * (a + 1) ^ 2 := by positivity
      nlinarith
    linarith
  · have := clCsg_le hr
    have k1 : 1.3 * 10 ^ 5 * (a + 1) ^ 2 ≤ 4 * 10 ^ 6 * (1 + K) * (a + 1) ^ 2 := by
      have : 0 ≤ K * (a + 1) ^ 2 := by positivity
      nlinarith
    linarith

set_option maxHeartbeats 2000000 in
/-- **The size of the remainder**: `B_U ≤ (23535R⁴μP)²` and `B_V ≤ (13800R⁴μP)²`. -/
lemma FinHyp.final_sizes (h : FinHyp a ν μ P Cq K KA KN lam Np)
    (hC2 : clC2 a ν P K lam ≤ 1) (hC20 : 0 ≤ clC2 a ν P K lam) :
    clBU a ν P Cq lam μ (1 + KA * (a + 1) ^ 21) Np K ≤
        (23535 * finR a Cq K KA KN ^ 4 * (μ * P)) ^ 2 ∧
      clBV a ν P Cq lam μ (1 + KA * (a + 1) ^ 21) Np K ≤
        (13800 * finR a Cq K KA KN ^ 4 * (μ * P)) ^ 2 := by
  obtain ⟨hR1, hRa, -, -, hN, -, -, -⟩ := h.R_bounds
  obtain ⟨hlam, -⟩ := h.lam_le
  obtain ⟨hE, -⟩ := h.Ec_R
  have hΨ := h.Psi_le
  have hX := h.X_le
  have hU := h.U_le
  obtain ⟨hC1, hCs⟩ := h.C1_Csg_le
  have hexp := h.expL_le
  obtain ⟨he2, -⟩ := h.exp_bounds
  set R := finR a Cq K KA KN with hRdef
  set C₀ := 1 + KA * (a + 1) ^ 21 with hC₀
  set μP := μ * P with hμPdef
  have hμ0 := h.μ0
  have hP0 := h.P0
  have hP1 : 1 ≤ P := by linarith [h.P1]
  have ha1 : 1 ≤ a := by linarith [h.ha]
  have hL2 := h.L2
  have hL0 : 0 ≤ ν⁻¹ := by linarith [h.L1]
  have hμP0 : 0 ≤ μP := by positivity
  have hμle : μ ≤ μP := le_mul_of_one_le_right hμ0.le hP1
  have hR0 : 0 ≤ R := by linarith
  have hR2 : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR1 (by norm_num)
  have hR3 : R ^ 3 ≤ R ^ 4 := pow_le_pow_right₀ hR1 (by norm_num)
  have hR4 : 0 ≤ R ^ 4 := by positivity
  -- `S̄ ≤ 2052R⁴μP`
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
  have hSv : clSvB a ν P Cq lam μ C₀ Np K ≤ 2052 * R ^ 4 * μP := by
    unfold clSvB
    have k1 : clC1 a ν P K * clX a ν P Cq lam Np ≤ R * (960 * R ^ 2 * μ) :=
      mul_le_mul hC1 hX hX0 hR0
    have k2 : clCsg a ν P * (clC1 a ν P K * clX a ν P Cq lam Np) ≤ R * (R * (960 * R ^ 2 * μ)) :=
      mul_le_mul hCs k1 (mul_nonneg hC10 hX0) hR0
    have e1 : R * (R * (960 * R ^ 2 * μ)) = 960 * R ^ 4 * μ := by ring
    have k3 : 960 * R ^ 4 * μ ≤ 960 * R ^ 4 * μP := mul_le_mul_of_nonneg_left hμle (by positivity)
    have k4 : 66 * R ^ 3 * μ * P ≤ 66 * R ^ 4 * μP := by
      rw [hμPdef]
      have := mul_le_mul_of_nonneg_right hR3 (by positivity : (0 : ℝ) ≤ 66 * (μ * P))
      linarith [show 66 * R ^ 3 * μ * P = R ^ 3 * (66 * (μ * P)) by ring,
        show 66 * R ^ 4 * (μ * P) = R ^ 4 * (66 * (μ * P)) by ring]
    have e2 : 2052 * R ^ 4 * μP = 2 * (66 * R ^ 4 * μP + 960 * R ^ 4 * μP) := by ring
    linarith
  set SvB := clSvB a ν P Cq lam μ C₀ Np K with hSvBdef
  have hSv0 : 0 ≤ SvB := by
    rw [hSvBdef]; unfold clSvB clU
    have := h.Psi_le
    have hΨ0 : 0 ≤ clPsiM a ν P Cq C₀ Np := by
      unfold clPsiM; have := h.hKA; have := h.hNp0; have := h.hCq; have := h.a0
      have := expSq_pos (a * ν⁻¹ / 2) 1
      rw [hC₀]; positivity
    have := clSt_nonneg h.regime.P1
    have := gw_pos a 1
    have := h.hCq
    positivity
  -- `Σ̄ ≤ 3012R⁴μP`
  have hSg : clSgB a ν P Cq lam μ C₀ Np K ≤ 3012 * R ^ 4 * μP := by
    unfold clSgB
    rw [← hSvBdef]
    have k1 : clC1 a ν P K * clX a ν P Cq lam Np ≤ R * (960 * R ^ 2 * μ) :=
      mul_le_mul hC1 hX hX0 hR0
    have k2 : clC2 a ν P K lam * SvB ≤ 1 * (2052 * R ^ 4 * μP) := mul_le_mul hC2 hSv hSv0 zero_le_one
    have e1 : R * (960 * R ^ 2 * μ) = 960 * R ^ 3 * μ := by ring
    have k3 : 960 * R ^ 3 * μ ≤ 960 * R ^ 4 * μP := by
      have h1 := mul_le_mul hR3 hμle hμ0.le hR4
      nlinarith
    linarith
  -- `B_c ≤ 10R²μ`
  have hΨ0 : 0 ≤ clPsiM a ν P Cq C₀ Np := by
    unfold clPsiM; have := h.hKA; have := h.hNp0; have := h.hCq; have := h.a0
    have := expSq_pos (a * ν⁻¹ / 2) 1
    rw [hC₀]; positivity
  have hBc : clBc a ν P Cq lam C₀ Np ≤ 10 * R ^ 2 * μ := by
    unfold clBc
    have k1 : |lam| * clPsiM a ν P Cq C₀ Np / a ≤ (R * μ) * R := by
      have h1 : |lam| * clPsiM a ν P Cq C₀ Np / a ≤ |lam| * clPsiM a ν P Cq C₀ Np :=
        div_le_self (by positivity) ha1
      exact h1.trans (mul_le_mul hlam hΨ hΨ0 (by positivity))
    have k2 : ν⁻¹ * ν⁻¹ * (Cq * P ^ 2 * exp (-(100 * log P))) * (1 + Np ^ 2) ≤ 4 * (R * μ) * R := by
      have hLL : ν⁻¹ * ν⁻¹ ≤ 4 := by nlinarith
      have hE0 : 0 ≤ Cq * P ^ 2 * exp (-(100 * log P)) := by have := h.hCq; positivity
      exact mul_le_mul (mul_le_mul hLL hE hE0 (by norm_num)) hN (by positivity) (by positivity)
    have e : 10 * R ^ 2 * μ = 2 * ((R * μ) * R + 4 * (R * μ) * R) := by ring
    linarith
  -- `C_h ≤ 23534R⁴μP`
  have hCh : clCh a ν P Cq lam μ C₀ Np K ≤ 23534 * R ^ 4 * μP := by
    unfold clCh
    rw [← hSvBdef]
    have k1 : exp (-(a * (ν⁻¹ - 1) / 2)) ≤ R * μP := by
      refine hexp.trans ?_
      have := mul_le_mul_of_nonneg_right hRa hμP0
      linarith [show 1.2 * 10 ^ 7 * a ^ 2 * μ * P = 1.2 * 10 ^ 7 * a ^ 2 * μP by rw [hμPdef]; ring]
    have k2 : 2 * clPsiM a ν P Cq C₀ Np * exp (-(a * (ν⁻¹ - 1) / 2)) ≤ 2 * R * (R * μP) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hΨ (by norm_num)) k1 (exp_pos _).le (by positivity)
    have k3 : 2 * R * (R * μP) ≤ 2 * R ^ 4 * μP := by
      have := mul_le_mul_of_nonneg_right hR2 (by positivity : (0 : ℝ) ≤ 2 * μP)
      linarith [show 2 * R * (R * μP) = R ^ 2 * (2 * μP) by ring,
        show 2 * R ^ 4 * μP = R ^ 4 * (2 * μP) by ring]
    linarith
  -- `V_c ≤ 9648R⁴μP`
  have hVc : clVc a ν P Cq lam μ C₀ Np K ≤ 9648 * R ^ 4 * μP := by
    unfold clVc
    rw [← hSvBdef]
    have hex : expSq (a * 1 / 2) 1 ≤ 120 * P := by
      unfold expSq; rw [show a * 1 / 2 * 1 ^ 2 = a / 2 by ring]; exact he2
    have hE90 := h.Ec_le
    have hε : expSq (a * 1 / 2) 1 * (P * (Cq * P ^ 2 * exp (-(100 * log P)) *
        ((1 + ν⁻¹) * (1 + Np ^ 2)))) ≤ 360 * R ^ 4 * μP := by
      have hCqR : Cq ≤ R := by
        obtain ⟨-, -, -, -, -, h6, -, -⟩ := h.R_bounds; linarith
      have hE0 : 0 ≤ Cq * P ^ 2 * exp (-(100 * log P)) := by have := h.hCq; positivity
      have k1 : P * (Cq * P ^ 2 * exp (-(100 * log P))) ≤ Cq * μ := by
        have := mul_le_mul_of_nonneg_left hE90 hP0.le
        have h2 : P * (Cq * μ / P ^ 90) ≤ Cq * μ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          have : P ≤ P ^ 90 := by
            calc P = P ^ 1 := (pow_one P).symm
              _ ≤ P ^ 90 := pow_le_pow_right₀ hP1 (by norm_num)
          have := mul_le_mul_of_nonneg_right this (by have := h.hCq; positivity : (0 : ℝ) ≤ Cq * μ)
          linarith [show P * (Cq * μ) = P * (Cq * μ) by ring, show Cq * μ * P ^ 90 = P ^ 90 * (Cq * μ) by ring]
        linarith
      have k2 : (1 + ν⁻¹) * (1 + Np ^ 2) ≤ 3 * R :=
        mul_le_mul (by linarith) hN (by positivity) (by norm_num)
      have k3 : expSq (a * 1 / 2) 1 * (P * (Cq * P ^ 2 * exp (-(100 * log P)) *
          ((1 + ν⁻¹) * (1 + Np ^ 2)))) = expSq (a * 1 / 2) 1 * (P * (Cq * P ^ 2 *
            exp (-(100 * log P)))) * ((1 + ν⁻¹) * (1 + Np ^ 2)) := by ring
      rw [k3]
      have k4 : expSq (a * 1 / 2) 1 * (P * (Cq * P ^ 2 * exp (-(100 * log P)))) ≤
          (120 * P) * (Cq * μ) :=
        mul_le_mul hex k1 (by positivity) (by positivity)
      have k5 := mul_le_mul k4 k2 (mul_nonneg (by linarith) (by positivity))
        (mul_nonneg (by linarith) (mul_nonneg h.hCq hμ0.le))
      have k6 : (120 * P) * (Cq * μ) * (3 * R) ≤ 360 * R ^ 4 * μP := by
        have : Cq * R ≤ R ^ 4 := by
          have := mul_le_mul_of_nonneg_right hCqR hR0
          nlinarith
        rw [hμPdef]
        have e : (120 * P) * (Cq * μ) * (3 * R) = 360 * (Cq * R) * (μ * P) := by ring
        rw [e]
        have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 360 * (μ * P))
        linarith [show 360 * (Cq * R) * (μ * P) = Cq * R * (360 * (μ * P)) by ring,
          show 360 * R ^ 4 * (μ * P) = R ^ 4 * (360 * (μ * P)) by ring]
      linarith
    have e : 9648 * R ^ 4 * μP = 2 * (2 * (2052 * R ^ 4 * μP) + 2 * (360 * R ^ 4 * μP)) := by ring
    linarith
  -- the squares
  have hBc0 : 0 ≤ clBc a ν P Cq lam C₀ Np := by
    unfold clBc; have := h.hCq; have := h.a0; positivity
  have hCh0 : 0 ≤ clCh a ν P Cq lam μ C₀ Np K := by
    unfold clCh; rw [← hSvBdef]
    have : 0 ≤ clSgB a ν P Cq lam μ C₀ Np K := by
      unfold clSgB; rw [← hSvBdef]; positivity
    positivity
  have hVc0 : 0 ≤ clVc a ν P Cq lam μ C₀ Np K := by
    unfold clVc; rw [← hSvBdef]; have := h.hCq; have := expSq_pos (a * 1 / 2) 1; positivity
  constructor
  · unfold clBU
    have k1 : clBc a ν P Cq lam C₀ Np ^ 2 ≤ (10 * R ^ 2 * μ) ^ 2 := pow_le_pow_left₀ hBc0 hBc 2
    have k2 : clCh a ν P Cq lam μ C₀ Np K ^ 2 ≤ (23534 * R ^ 4 * μP) ^ 2 :=
      pow_le_pow_left₀ hCh0 hCh 2
    have k3 : 2 * clBc a ν P Cq lam C₀ Np ^ 2 * exp (a / 2) ≤ 2 * (10 * R ^ 2 * μ) ^ 2 * (120 * P) :=
      mul_le_mul (mul_le_mul_of_nonneg_left k1 (by norm_num)) he2 (exp_pos _).le (by positivity)
    have k4 : 2 * (10 * R ^ 2 * μ) ^ 2 * (120 * P) ≤ 24000 * (R ^ 4 * μP) ^ 2 := by
      have e : 2 * (10 * R ^ 2 * μ) ^ 2 * (120 * P) = 24000 * (R ^ 4 * (μ * μP)) := by
        rw [hμPdef]; ring
      have e2 : 24000 * (R ^ 4 * μP) ^ 2 = 24000 * (R ^ 4 * R ^ 4 * (μP * μP)) := by ring
      rw [e, e2]
      have h1 : μ * μP ≤ μP * μP := mul_le_mul_of_nonneg_right hμle hμP0
      have h2 : R ^ 4 ≤ R ^ 4 * R ^ 4 := le_mul_of_one_le_right hR4 (one_le_pow₀ hR1)
      have := mul_le_mul h2 h1 (by positivity) (by positivity)
      linarith
    have e3 : (23535 * R ^ 4 * μP) ^ 2 = (23534 * R ^ 4 * μP) ^ 2 + 47069 * (R ^ 4 * μP) ^ 2 := by
      ring
    have k5 : 0 ≤ (R ^ 4 * μP) ^ 2 := sq_nonneg _
    linarith
  · unfold clBV
    rw [← hSvBdef]
    have k1 : clVc a ν P Cq lam μ C₀ Np K ^ 2 ≤ (9648 * R ^ 4 * μP) ^ 2 := pow_le_pow_left₀ hVc0 hVc 2
    have k2 : SvB ^ 2 ≤ (2052 * R ^ 4 * μP) ^ 2 := pow_le_pow_left₀ hSv0 hSv 2
    have e : (13800 * R ^ 4 * μP) ^ 2 = 190440000 * (R ^ 4 * μP) ^ 2 := by ring
    have e1 : (9648 * R ^ 4 * μP) ^ 2 = 93083904 * (R ^ 4 * μP) ^ 2 := by ring
    have e2 : (2052 * R ^ 4 * μP) ^ 2 = 4210704 * (R ^ 4 * μP) ^ 2 := by ring
    have k5 : 0 ≤ (R ^ 4 * μP) ^ 2 := sq_nonneg _
    linarith

end Fin

end ThermoBlowup
