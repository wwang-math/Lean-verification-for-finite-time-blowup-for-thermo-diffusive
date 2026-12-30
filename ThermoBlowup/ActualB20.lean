/-
Copyright (c) 2026. All rights reserved.

Theorem `ampadjv4:theorem` for the actual amplitude row, part 20: the size of the coefficients
for large profiles.

Every coefficient of the closing (`clα₁`, …, `clγ₂`) is bounded by an explicit polynomial in
`A = a + 1` divided by a power of `P`; with `e^{a/3} ≤ P`, all of them are small once `a` is
large. The cut exponentials are computed exactly: `e^{-(Z-20)/50} = e^{2/5}/P²`,
`e^{-Z} = P^{-100}`.
-/
import ThermoBlowup.ActualB19

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

section Exps

variable {P : ℝ}

lemma exp_cut50 (hP : 0 < P) : exp (-((100 * log P - 20) / 50)) = exp (2 / 5) / P ^ 2 := by
  rw [show -((100 * log P - 20) / 50) = 2 / 5 - 2 * log P by ring, exp_sub, exp_two_log hP]

lemma exp_cutZ (hP : 0 < P) : exp (-(100 * log P)) = 1 / P ^ 100 := by
  rw [exp_neg, show 100 * log P = ((100 : ℕ) : ℝ) * log P by norm_num, exp_nat_mul, exp_log hP]
  simp

lemma exp_cut40 (hP : 1 ≤ P) : exp (-(1 / 40) * (100 * log P - 20)) ≤ 2 / P ^ 2 := by
  have hP0 : 0 < P := by linarith
  have hl := Real.log_nonneg hP
  have h1 : -(1 / 40) * (100 * log P - 20) ≤ 1 / 2 - 2 * log P := by nlinarith
  have h2 : exp (1 / 2 - 2 * log P) = exp (1 / 2) / P ^ 2 := by rw [exp_sub, exp_two_log hP0]
  have h3 : exp (1 / 2 : ℝ) ≤ 2 := by
    have := Real.exp_one_lt_d9
    have h7 : exp (1 / 2 : ℝ) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_pos (1 / 2 : ℝ)]
  calc exp (-(1 / 40) * (100 * log P - 20)) ≤ exp (1 / 2 - 2 * log P) := exp_le_exp.mpr h1
    _ = exp (1 / 2) / P ^ 2 := h2
    _ ≤ 2 / P ^ 2 := div_le_div_of_nonneg_right h3 (by positivity)

lemma exp_cutsqrt2 (hP : 1 ≤ P) : exp (-(100 * log P / √2)) ≤ 1 / P ^ 2 := by
  have hP0 : 0 < P := by linarith
  have hl := Real.log_nonneg hP
  have hs : √2 ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have h1 : 2 * log P ≤ 100 * log P / √2 := by
    rw [le_div_iff₀ hs0]; nlinarith
  calc exp (-(100 * log P / √2)) ≤ exp (-(2 * log P)) := exp_le_exp.mpr (by linarith)
    _ = 1 / P ^ 2 := by rw [exp_neg, exp_two_log hP0, one_div]

/-- `e^{-x} ≤ 1/P²` for `x ≥ P/80` and `P ≥ 10⁷`. -/
lemma exp_neg_le_inv_sq {x : ℝ} (hP : 10 ^ 7 ≤ P) (hx : P / 80 ≤ x) : exp (-x) ≤ 1 / P ^ 2 := by
  have hP0 : 0 < P := by linarith
  have h1 : (P / 80) ^ 3 / 6 ≤ exp (P / 80) := by
    have := Real.pow_div_factorial_le_exp (x := P / 80) (by positivity) 3
    simpa [Nat.factorial] using this
  have h2 : P ^ 2 ≤ (P / 80) ^ 3 / 6 := by
    have : (P / 80) ^ 3 / 6 = P ^ 2 * (P / 3072000) := by ring
    rw [this]
    have : 1 ≤ P / 3072000 := by rw [le_div_iff₀ (by norm_num)]; linarith
    nlinarith [sq_nonneg P]
  have h3 : P ^ 2 ≤ exp x := h2.trans (h1.trans (exp_le_exp.mpr hx))
  rw [exp_neg, one_div]
  exact inv_anti₀ (by positivity) h3

end Exps

section Coef

variable {a ν P : ℝ}

/-- The standing assumptions on the scale: `a ≥ 400`, `ν ∈ [½, 1)`, `log P ≤ a`, `P ≥ 10⁷`. -/
structure Regime (a ν P : ℝ) : Prop where
  ha : 400 ≤ a
  hν1 : 1 / 2 ≤ ν
  hν2 : ν < 1
  hlog : log P ≤ a
  hP : 10 ^ 7 ≤ P
  hPA : 10 ^ 30 * (a + 1) ^ 12 ≤ P

lemma Regime.P0 (h : Regime a ν P) : 0 < P := by linarith [h.hP]
lemma Regime.P1 (h : Regime a ν P) : 1 ≤ P := by linarith [h.hP]
lemma Regime.a0 (h : Regime a ν P) : 0 < a := by linarith [h.ha]
lemma Regime.L1 (h : Regime a ν P) : 1 ≤ ν⁻¹ := by
  rw [le_inv_comm₀ one_pos (by linarith [h.hν1]), inv_one]; linarith [h.hν2]
lemma Regime.L2 (h : Regime a ν P) : ν⁻¹ ≤ 2 := by
  rw [inv_le_comm₀ (by linarith [h.hν1]) (by norm_num)]; linarith [h.hν1]
lemma Regime.logP0 (h : Regime a ν P) : 0 ≤ log P := Real.log_nonneg h.P1
lemma Regime.AP (h : Regime a ν P) : a + 1 ≤ P := by
  have hA : 1 ≤ a + 1 := by linarith [h.ha]
  have h1 : a + 1 ≤ (a + 1) ^ 12 := le_self_pow₀ hA (by norm_num)
  have h2 : (a + 1) ^ 12 ≤ 10 ^ 30 * (a + 1) ^ 12 := le_mul_of_one_le_left (by positivity) (by norm_num)
  linarith [h.hPA]

lemma exp_two_fifths_le : exp (2 / 5 : ℝ) ≤ 3 / 2 := by
  have := Real.exp_one_lt_d9
  have h2 : exp (2 / 5 : ℝ) ^ 5 = exp 2 := by rw [← exp_nat_mul]; norm_num
  have h3 : exp (2 : ℝ) = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
  have h4 : exp (2 / 5 : ℝ) ^ 5 ≤ (3 / 2) ^ 5 := by
    rw [h2, h3]
    have : exp 1 ^ 2 ≤ 2.7182818286 ^ 2 := pow_le_pow_left₀ (exp_pos 1).le this.le 2
    norm_num at this ⊢; linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h4

lemma clRho_le (h : Regime a ν P) : clRho ν P ≤ 1200 / P := by
  have hP0 := h.P0
  unfold clRho
  rw [exp_cut50 hP0]
  have he := exp_two_fifths_le
  have hν1 : ν ≤ 1 := h.hν2.le
  have hν0 : 0 ≤ ν := by linarith [h.hν1]
  calc 575 * ν * P * (exp (2 / 5) / P ^ 2) = 575 * ν * exp (2 / 5) / P := by field_simp
    _ ≤ 575 * 1 * (3 / 2) / P := by
        apply div_le_div_of_nonneg_right _ hP0.le
        gcongr
    _ ≤ 1200 / P := div_le_div_of_nonneg_right (by norm_num) hP0.le

lemma clRho'_le (h : Regime a ν P) : clRho' P ≤ 1200 / P ^ 2 := by
  have hP0 := h.P0
  unfold clRho'
  rw [exp_cut50 hP0]
  have he := exp_two_fifths_le
  calc 575 * (exp (2 / 5) / P ^ 2) = 575 * exp (2 / 5) / P ^ 2 := by ring
    _ ≤ 575 * (3 / 2) / P ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 1200 / P ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)

lemma clTau_le (h : Regime a ν P) : clTau P ≤ 1 / P ^ 2 :=
  exp_neg_le_inv_sq h.hP (by have := h.P0; linarith)

lemma clE1_le (h : Regime a ν P) : clE1 P ≤ 3 / P ^ 2 := by
  unfold clE1
  have h1 := exp_cut40 h.P1
  have h2 : exp (1 / 40 : ℝ) ≤ 3 / 2 := by
    have := exp_two_fifths_le
    have : exp (1 / 40 : ℝ) ≤ exp (2 / 5) := exp_le_exp.mpr (by norm_num)
    linarith
  calc exp (1 / 40) * exp (-(1 / 40) * (100 * log P - 20)) ≤ 3 / 2 * (2 / P ^ 2) :=
        mul_le_mul h2 h1 (exp_pos _).le (by norm_num)
    _ = 3 / P ^ 2 := by ring

lemma clE2_le (h : Regime a ν P) : clE2 P ≤ 2 / P ^ 2 := by
  unfold clE2
  have hP0 := h.P0
  have hZP := log_cut_small (show (160801 : ℝ) ≤ P by linarith [h.hP])
  have hc := innerC0_bounds
  have h1 : exp (-(1 / 40) * ((innerC0 + P) - 100 * log P)) ≤ 1 / P ^ 2 := by
    rw [show -(1 / 40) * ((innerC0 + P) - 100 * log P) = -((innerC0 + P - 100 * log P) / 40) by
      ring]
    exact exp_neg_le_inv_sq h.hP (by linarith)
  have h2 : exp (1 / 40 : ℝ) ≤ 2 := by
    have := exp_two_fifths_le
    have : exp (1 / 40 : ℝ) ≤ exp (2 / 5) := exp_le_exp.mpr (by norm_num)
    linarith
  calc exp (1 / 40) * exp (-(1 / 40) * ((innerC0 + P) - 100 * log P)) ≤ 2 * (1 / P ^ 2) :=
        mul_le_mul h2 h1 (exp_pos _).le (by norm_num)
    _ = 2 / P ^ 2 := by ring

lemma clSt_le (h : Regime a ν P) : clSt P ≤ 100 * (a + 1) / P := by
  unfold clSt
  have hP0 := h.P0
  have hc := innerC0_bounds
  have habs : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  apply div_le_div_of_nonneg_right _ hP0.le
  linarith [h.hlog]

lemma clKhG_le (h : Regime a ν P) : clKhG a ν P ≤ 10 ^ 7 * (a + 1) / P ^ 3 := by
  have hP0 := h.P0
  have ha0 := h.a0
  have hL1 := h.L1
  have hL2 := h.L2
  have hρ := clRho_le h
  have hτ := clTau_le h
  have hτ0 : 0 ≤ clTau P := by unfold clTau; positivity
  have hρ0 := clRho_nonneg (by linarith [h.hν1] : (0 : ℝ) ≤ ν) hP0.le
  unfold clKhG
  have hb : ν⁻¹ * (ν⁻¹ - 1) ≤ 2 := by nlinarith
  have hb0 : 0 ≤ ν⁻¹ * (ν⁻¹ - 1) := by nlinarith
  have hτa : clTau P / (2 * a) ≤ 1 / P ^ 2 := by
    calc clTau P / (2 * a) ≤ clTau P := div_le_self hτ0 (by linarith [h.ha])
      _ ≤ 1 / P ^ 2 := hτ
  have hs : clRho ν P + clTau P / (2 * a) ≤ 1201 / P := by
    have : 1 / P ^ 2 ≤ 1 / P := by
      apply one_div_le_one_div_of_le hP0; nlinarith [h.P1]
    have : (1200 : ℝ) / P + 1 / P = 1201 / P := by ring
    linarith
  have hs0 : 0 ≤ clRho ν P + clTau P / (2 * a) := by positivity
  calc 4 / (1 / 400 * P ^ 2) * (ν⁻¹ * (ν⁻¹ - 1) * a * (clRho ν P + clTau P / (2 * a))) ≤
        4 / (1 / 400 * P ^ 2) * (2 * a * (1201 / P)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul (mul_le_mul_of_nonneg_right hb ha0.le) hs hs0 (by positivity)
    _ = 3843200 * a / P ^ 3 := by field_simp; ring
    _ ≤ 10 ^ 7 * (a + 1) / P ^ 3 := by
        apply div_le_div_of_nonneg_right _ (by positivity); nlinarith

lemma clKhS_le (h : Regime a ν P) : clKhS a ν P ≤ 2 * 10 ^ 4 * (a + 1) ^ 2 / P ^ 2 := by
  have hP0 := h.P0
  have ha0 := h.a0
  have hL1 := h.L1
  have hL2 := h.L2
  have hρ := clRho_le h
  have hτ := clTau_le h
  have hτ0 : 0 ≤ clTau P := by unfold clTau; positivity
  have hρ0 := clRho_nonneg (by linarith [h.hν1] : (0 : ℝ) ≤ ν) hP0.le
  unfold clKhS
  have hb : ν⁻¹ * (ν⁻¹ - 1) ≤ 2 := by nlinarith
  have hb0 : 0 ≤ ν⁻¹ * (ν⁻¹ - 1) := by nlinarith
  have hc : 3 * ν⁻¹ * (ν⁻¹ - 1) / 16 + ν⁻¹ * 3 ≤ 7 := by nlinarith
  have hτa : 6 * ν⁻¹ * clTau P / (2 * a) ≤ 12 / P ^ 2 := by
    have h1 : 6 * ν⁻¹ * clTau P / (2 * a) ≤ 6 * ν⁻¹ * clTau P :=
      div_le_self (by positivity) (by linarith [h.ha])
    have h2 : 6 * ν⁻¹ * clTau P ≤ 6 * 2 * (1 / P ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hL2 (by norm_num)) hτ hτ0 (by norm_num)
    have e : 6 * 2 * (1 / P ^ 2) = 12 / P ^ 2 := by ring
    linarith
  have hP7 : 10 ^ 7 ≤ P := h.hP
  have hs : 18 * ν⁻¹ * clRho ν P + 6 * ν⁻¹ * clTau P / (2 * a) ≤ 1 := by
    have h1 : 18 * ν⁻¹ * clRho ν P ≤ 18 * 2 * (1200 / P) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hL2 (by norm_num)) hρ hρ0 (by norm_num)
    have h2 : 18 * 2 * (1200 / P) ≤ 1 / 2 := by
      rw [show 18 * 2 * (1200 / P) = 43200 / P by ring, div_le_iff₀ hP0]; linarith
    have h3 : (12 : ℝ) / P ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hs0 : 0 ≤ 18 * ν⁻¹ * clRho ν P + 6 * ν⁻¹ * clTau P / (2 * a) := by positivity
  calc 4 / (1 / 400 * P ^ 2) * ((3 * ν⁻¹ * (ν⁻¹ - 1) / 16 + ν⁻¹ * 3) * a ^ 2 +
        ν⁻¹ * (ν⁻¹ - 1) * a * (18 * ν⁻¹ * clRho ν P + 6 * ν⁻¹ * clTau P / (2 * a))) ≤
        4 / (1 / 400 * P ^ 2) * (7 * a ^ 2 + 2 * a * 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have k1 := mul_le_mul_of_nonneg_right hc (sq_nonneg a)
        have k2 := mul_le_mul (mul_le_mul_of_nonneg_right hb ha0.le) hs hs0 (by positivity)
        linarith
    _ = 1600 * (7 * a ^ 2 + 2 * a) / P ^ 2 := by field_simp; ring
    _ ≤ 2 * 10 ^ 4 * (a + 1) ^ 2 / P ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity); nlinarith

lemma clPc_le (h : Regime a ν P) {Cq : ℝ} (hCq : 0 ≤ Cq)
    (hδ : Cq * a ^ 6 / P * (1 + 100 * log P) ≤ 1) :
    clPc a P Cq ≤ (5 + 11110 * Cq) * (a + 1) ^ 8 / P := by
  have hP0 := h.P0
  have ha0 := h.a0
  have hl := h.hlog
  have hl0 := h.logP0
  have hc := innerC0_bounds
  have habs : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  unfold clPc
  set δ := Cq * a ^ 6 / P * (1 + 100 * log P) with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  have hδb : δ ≤ Cq * (a + 1) ^ 7 * 101 / P := by
    rw [hδdef]
    have h1 : 1 + 100 * log P ≤ 101 * (a + 1) := by linarith
    have h2 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ ha0.le (by linarith) 6
    calc Cq * a ^ 6 / P * (1 + 100 * log P) ≤ Cq * (a + 1) ^ 6 / P * (101 * (a + 1)) := by
          gcongr
      _ = Cq * (a + 1) ^ 7 * 101 / P := by ring
  have h2 : 2 + (6 + |innerC0| + 100 * log P) + δ ≤ 110 * (a + 1) := by linarith
  have h3 : δ * (2 + (6 + |innerC0| + 100 * log P) + δ) ≤
      Cq * (a + 1) ^ 7 * 101 / P * (110 * (a + 1)) :=
    mul_le_mul hδb h2 (by positivity) (by positivity)
  have h4 : 5 * a ^ 2 / P ^ 2 ≤ 5 * (a + 1) ^ 8 / P := by
    have hP1 : P ≤ P ^ 2 := by nlinarith [h.P1]
    have ha8 : a ^ 2 ≤ (a + 1) ^ 8 := by
      calc a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha0.le (by linarith) 2
        _ ≤ (a + 1) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc 5 * a ^ 2 / P ^ 2 ≤ 5 * a ^ 2 / P :=
          div_le_div_of_nonneg_left (by positivity) hP0 hP1
      _ ≤ 5 * (a + 1) ^ 8 / P := div_le_div_of_nonneg_right (by linarith) hP0.le
  have e : Cq * (a + 1) ^ 7 * 101 / P * (110 * (a + 1)) = 11110 * Cq * (a + 1) ^ 8 / P := by
    ring
  have e2 : (5 + 11110 * Cq) * (a + 1) ^ 8 / P = 5 * (a + 1) ^ 8 / P +
      11110 * Cq * (a + 1) ^ 8 / P := by ring
  linarith

lemma clKap_le (h : Regime a ν P) {K : ℝ} (hK : 0 ≤ K) :
    clKap P K ≤ 10 ^ 4 * K * (a + 1) ^ 2 := by
  unfold clKap
  have hl := h.hlog
  have hl0 := h.logP0
  have h1 : (100 * log P) ^ 2 ≤ (100 * a) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : 1 + (100 * log P) ^ 2 ≤ 10 ^ 4 * (a + 1) ^ 2 := by nlinarith [h.ha]
  calc K * (1 + (100 * log P) ^ 2) ≤ K * (10 ^ 4 * (a + 1) ^ 2) := mul_le_mul_of_nonneg_left h2 hK
    _ = 10 ^ 4 * K * (a + 1) ^ 2 := by ring

end Coef

end ThermoBlowup

namespace ThermoBlowup

section Small

variable {a ν P : ℝ}

/-- The size parameter `D = 10³⁰(1 + K)(1 + C_q)(1 + M₄)`. -/
noncomputable def clDbig (K Cq : ℝ) : ℝ := 10 ^ 30 * (1 + K) * (1 + Cq) * (1 + clM4)

lemma clDbig_ge (K Cq : ℝ) (hK : 0 ≤ K) (hCq : 0 ≤ Cq) : 10 ^ 30 ≤ clDbig K Cq := by
  unfold clDbig
  have := clM4_nonneg
  have h1 : (1 : ℝ) ≤ (1 + K) * (1 + Cq) * (1 + clM4) := by
    have : 1 ≤ (1 + K) * (1 + Cq) := by nlinarith
    nlinarith
  nlinarith

/-- `cA^k/P ≤ ε` once `P ≥ DA¹²` and `c ≤ εD`, `k ≤ 12`. -/
lemma small_of_poly {x c ε D : ℝ} {k : ℕ} (hk : k ≤ 12) (ha : 0 ≤ a) (hP : 0 < P)
    (hx : x ≤ c * (a + 1) ^ k / P) (hc : c ≤ ε * D) (hc0 : 0 ≤ c) (hε : 0 ≤ ε)
    (hPbig : D * (a + 1) ^ 12 ≤ P) : x ≤ ε := by
  have hA : 1 ≤ a + 1 := by linarith
  have hAk : (a + 1) ^ k ≤ (a + 1) ^ 12 := pow_le_pow_right₀ hA hk
  have h1 : c * (a + 1) ^ k ≤ ε * (D * (a + 1) ^ 12) := by
    calc c * (a + 1) ^ k ≤ (ε * D) * (a + 1) ^ 12 :=
          mul_le_mul hc hAk (by positivity) (by nlinarith)
      _ = ε * (D * (a + 1) ^ 12) := by ring
  have h2 : ε * (D * (a + 1) ^ 12) ≤ ε * P := mul_le_mul_of_nonneg_left hPbig hε
  have h3 : c * (a + 1) ^ k / P ≤ ε := by rw [div_le_iff₀ hP]; linarith
  linarith

/-- In the regime, `1/P ≤ 10^{-7}` and `1/P² ≤ 1/P`. -/
lemma inv_sq_le_inv (h : Regime a ν P) : 1 / P ^ 2 ≤ 1 / P := by
  apply one_div_le_one_div_of_le h.P0; nlinarith [h.P1]

lemma clα₁_le (h : Regime a ν P) :
    clα₁ a ν P ≤ (2400 + 1200 * 1000 + 1920 * clM4) * (a + 1) ^ 2 / P := by
  have hP0 := h.P0
  have ha0 := h.a0
  have hA : 1 ≤ (a + 1) ^ 2 := by nlinarith
  have hM := clM4_nonneg
  have hst := clSt_le h
  have hr := clRho'_le h
  have hkg := clKhG_le h
  have ht := clTau_le h
  have hkg0 := clKhG_nonneg ha0 h.hν1 h.hν2 hP0.le
  have hr0 : 0 ≤ clRho' P := by unfold clRho'; positivity
  have ht0 : 0 ≤ clTau P := by unfold clTau; positivity
  have hkg1 : clKhG a ν P ≤ 1 := by
    refine hkg.trans ?_
    rw [div_le_one (by positivity)]
    have hAP := h.AP
    have : P ^ 2 ≥ 10 ^ 14 := by nlinarith [h.hP]
    nlinarith
  have hii := inv_sq_le_inv h
  unfold clα₁
  have k1 : 24 * a * clSt P ≤ 2400 * (a + 1) ^ 2 / P := by
    calc 24 * a * clSt P ≤ 24 * a * (100 * (a + 1) / P) := mul_le_mul_of_nonneg_left hst (by positivity)
      _ = 2400 * (a * (a + 1)) / P := by ring
      _ ≤ 2400 * (a + 1) ^ 2 / P := by
          apply div_le_div_of_nonneg_right _ hP0.le; nlinarith
  have k2 : 4 * clRho' P * (1 + 243 * clKhG a ν P) ≤ 1200 * 1000 / P := by
    have : 4 * clRho' P * (1 + 243 * clKhG a ν P) ≤ 4 * (1200 / P ^ 2) * 244 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) (by linarith) (by positivity)
        (by positivity)
    have e : 4 * (1200 / P ^ 2) * 244 = 1171200 * (1 / P ^ 2) := by ring
    have e2 : (1200 * 1000 : ℝ) / P = 1200000 * (1 / P) := by ring
    nlinarith
  have k3 : 960 * clTau P * clM4 * (1 + clKhG a ν P) ≤ 1920 * clM4 / P := by
    have : 960 * clTau P * clM4 * (1 + clKhG a ν P) ≤ 960 * (1 / P ^ 2) * clM4 * 2 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) hM)
        (by linarith) (by positivity) (by positivity)
    have e : 960 * (1 / P ^ 2) * clM4 * 2 = 1920 * clM4 * (1 / P ^ 2) := by ring
    have e2 : 1920 * clM4 / P = 1920 * clM4 * (1 / P) := by ring
    have := mul_le_mul_of_nonneg_left hii (by positivity : (0 : ℝ) ≤ 1920 * clM4)
    linarith
  have k4 : (1200 * 1000 : ℝ) / P ≤ 1200 * 1000 * (a + 1) ^ 2 / P :=
    div_le_div_of_nonneg_right (by nlinarith) hP0.le
  have k5 : 1920 * clM4 / P ≤ 1920 * clM4 * (a + 1) ^ 2 / P :=
    div_le_div_of_nonneg_right (by nlinarith) hP0.le
  have e : (2400 + 1200 * 1000 + 1920 * clM4) * (a + 1) ^ 2 / P =
      2400 * (a + 1) ^ 2 / P + 1200 * 1000 * (a + 1) ^ 2 / P + 1920 * clM4 * (a + 1) ^ 2 / P := by
    ring
  linarith

lemma clα₂_le (h : Regime a ν P) {Cq : ℝ} (hCq : 0 ≤ Cq)
    (hδ : Cq * a ^ 6 / P * (1 + 100 * log P) ≤ 1) :
    clα₂ a ν P Cq ≤ (4 * 10 ^ 5 + 11110 * Cq) * (a + 1) ^ 8 / P := by
  have hP0 := h.P0
  have ha0 := h.a0
  have hA1 : 1 ≤ a + 1 := by linarith
  have hA8 : a + 1 ≤ (a + 1) ^ 8 := le_self_pow₀ hA1 (by norm_num)
  have hA81 : 1 ≤ (a + 1) ^ 8 := one_le_pow₀ hA1
  have hρ := clRho_le h
  have hτ := clTau_le h
  have hτ0 : 0 ≤ clTau P := by unfold clTau; positivity
  have hρ0 := clRho_nonneg (by linarith [h.hν1] : (0 : ℝ) ≤ ν) hP0.le
  have hkg := clKhG_le h
  have hkg0 := clKhG_nonneg ha0 h.hν1 h.hν2 hP0.le
  have hkg1 : clKhG a ν P ≤ 1 := by
    refine hkg.trans ?_
    rw [div_le_one (by positivity)]
    have hAP := h.AP
    have : P ^ 2 ≥ 10 ^ 14 := by nlinarith [h.hP]
    nlinarith
  have he2 := clE2_le h
  have he20 : 0 ≤ clE2 P := by unfold clE2; positivity
  have hpc := clPc_le h hCq hδ
  have hii := inv_sq_le_inv h
  unfold clα₂
  have hν1 : ν ≤ 1 := h.hν2.le
  have k1 : 6 * ν * P + clRho ν P + clTau P / (2 * a) ≤ 7 * P := by
    have h1 : clTau P / (2 * a) ≤ 1 := by
      have : clTau P / (2 * a) ≤ clTau P := div_le_self hτ0 (by linarith [h.ha])
      have : 1 / P ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [h.P1]
      linarith
    have h2 : clRho ν P ≤ P - 1 := by
      have : 1200 / P ≤ 1 := by rw [div_le_one hP0]; linarith [h.hP]
      linarith [h.hP]
    nlinarith
  have k2 : 12403 * (4 * a / P ^ 2 * (6 * ν * P + clRho ν P + clTau P / (2 * a))) ≤
      347284 * (a + 1) / P := by
    have h0 : 0 ≤ 4 * a / P ^ 2 := by positivity
    calc 12403 * (4 * a / P ^ 2 * (6 * ν * P + clRho ν P + clTau P / (2 * a))) ≤
          12403 * (4 * a / P ^ 2 * (7 * P)) := by gcongr
      _ = 347284 * a / P := by field_simp; ring
      _ ≤ 347284 * (a + 1) / P := div_le_div_of_nonneg_right (by linarith) hP0.le
  have k3 : 31 * clE2 P * (1 + 243 * clKhG a ν P) ≤ 15128 / P := by
    have : 31 * clE2 P * (1 + 243 * clKhG a ν P) ≤ 31 * (2 / P ^ 2) * 244 :=
      mul_le_mul (mul_le_mul_of_nonneg_left he2 (by norm_num)) (by linarith) (by positivity)
        (by positivity)
    have e : 31 * (2 / P ^ 2) * 244 = 15128 * (1 / P ^ 2) := by ring
    have e2 : (15128 : ℝ) / P = 15128 * (1 / P) := by ring
    nlinarith
  have k4 : 2 * a / P ≤ 2 * (a + 1) / P := div_le_div_of_nonneg_right (by linarith) hP0.le
  have k5 : 347284 * (a + 1) / P + 2 * (a + 1) / P + (5 + 11110 * Cq) * (a + 1) ^ 8 / P +
      15128 / P ≤ (4 * 10 ^ 5 + 11110 * Cq) * (a + 1) ^ 8 / P := by
    have e : 347284 * (a + 1) / P + 2 * (a + 1) / P + (5 + 11110 * Cq) * (a + 1) ^ 8 / P +
        15128 / P = (347284 * (a + 1) + 2 * (a + 1) + (5 + 11110 * Cq) * (a + 1) ^ 8 + 15128) / P := by
      ring
    rw [e]
    apply div_le_div_of_nonneg_right _ hP0.le
    nlinarith
  linarith

lemma clα₃_le (h : Regime a ν P) : clα₃ P ≤ 93 / P ^ 2 := by
  unfold clα₃; have := clE1_le h; linarith [show 31 * (3 / P ^ 2) = 93 / P ^ 2 by ring]

lemma clα₄_le (h : Regime a ν P) {K : ℝ} (hK : 0 ≤ K) : clα₄ P K ≤ 37293 * K / P ^ 2 := by
  unfold clα₄
  have h1 := clE1_le h
  have h0 : 0 ≤ clE1 P := by unfold clE1; positivity
  calc 31 * clE1 P * (401 * K) ≤ 31 * (3 / P ^ 2) * (401 * K) := by gcongr
    _ = 37293 * K / P ^ 2 := by ring

lemma clβ₂_le (h : Regime a ν P) : clβ₂ a ν P ≤ 10 ^ 5 * (a + 1) / P := by
  unfold clβ₂
  have hP0 := h.P0
  have hν1 : ν ≤ 1 := h.hν2.le
  have hν0 : 0 ≤ ν := by linarith [h.hν1]
  have ha0 := h.a0
  calc 12403 * (8 * a * ν / P) ≤ 12403 * (8 * (a + 1) * 1 / P) := by gcongr; linarith
    _ = 99224 * (a + 1) / P := by ring
    _ ≤ 10 ^ 5 * (a + 1) / P := div_le_div_of_nonneg_right (by nlinarith) hP0.le

lemma clγ₁_le (h : Regime a ν P) :
    clγ₁ a ν P ≤ (3 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (a + 1) ^ 2 / P ^ 2 := by
  have hP0 := h.P0
  have hM := clM4_nonneg
  have hr := clRho'_le h
  have hr0 : 0 ≤ clRho' P := by unfold clRho'; positivity
  have ht := clTau_le h
  have ht0 : 0 ≤ clTau P := by unfold clTau; positivity
  have hks := clKhS_le h
  have hks0 := clKhS_nonneg h.a0 h.hν1 h.hν2 hP0.le
  have hP2 : 1 ≤ P ^ 2 := by nlinarith [h.P1]
  unfold clγ₁
  calc 4 * clRho' P * 243 * clKhS a ν P + 960 * clTau P * clM4 * clKhS a ν P =
        (4 * 243 * clRho' P + 960 * clM4 * clTau P) * clKhS a ν P := by ring
    _ ≤ (4 * 243 * (1200 / P ^ 2) + 960 * clM4 * (1 / P ^ 2)) *
          (2 * 10 ^ 4 * (a + 1) ^ 2 / P ^ 2) := by gcongr
    _ = (1166400 + 960 * clM4) * (2 * 10 ^ 4) * (a + 1) ^ 2 / P ^ 2 / P ^ 2 := by
        field_simp; ring
    _ ≤ (1166400 + 960 * clM4) * (2 * 10 ^ 4) * (a + 1) ^ 2 / P ^ 2 :=
        div_le_self (by positivity) hP2
    _ ≤ (3 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (a + 1) ^ 2 / P ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hA : 0 ≤ (a + 1) ^ 2 := sq_nonneg _
        have : (1166400 + 960 * clM4) * (2 * 10 ^ 4) ≤ 3 * 10 ^ 10 + 2 * 10 ^ 7 * clM4 := by
          nlinarith
        exact mul_le_mul_of_nonneg_right this hA

lemma clγ₂_le (h : Regime a ν P) {lam : ℝ} (hlam : |lam| ≤ 1) :
    clγ₂ a ν P lam ≤ 3 * 10 ^ 6 * (a + 1) ^ 2 / P ^ 2 := by
  have hP0 := h.P0
  have ha0 := h.a0
  have hL2 := h.L2
  have hL1 := h.L1
  have hρ := clRho_le h
  have hρ0 := clRho_nonneg (by linarith [h.hν1] : (0 : ℝ) ≤ ν) hP0.le
  have ht := clTau_le h
  have ht0 : 0 ≤ clTau P := by unfold clTau; positivity
  have he2 := clE2_le h
  have he20 : 0 ≤ clE2 P := by unfold clE2; positivity
  have hks := clKhS_le h
  have hks0 := clKhS_nonneg ha0 h.hν1 h.hν2 hP0.le
  have hA1 : 1 ≤ (a + 1) ^ 2 := by nlinarith
  have hAP := h.AP
  have hP7 := h.hP
  unfold clγ₂
  -- the pieces
  have k1 : 4 * a / P ^ 2 * (3 * |lam| / a) ≤ 12 / P ^ 2 := by
    have : 4 * a / P ^ 2 * (3 * |lam| / a) = 12 * |lam| / P ^ 2 := by field_simp; ring
    rw [this]; apply div_le_div_of_nonneg_right _ (by positivity); linarith
  have k2 : 4 * a / P ^ 2 * (18 * ν⁻¹ * clRho ν P) ≤ (a + 1) ^ 2 / P ^ 2 := by
    have h1 : 18 * ν⁻¹ * clRho ν P ≤ 43200 / P := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left hL2 (by norm_num : (0 : ℝ) ≤ 18)) hρ hρ0
        (by norm_num)
      linarith [show 18 * 2 * (1200 / P) = 43200 / P by ring]
    have h2 : 4 * a * (43200 / P) ≤ (a + 1) ^ 2 := by
      have : 43200 / P ≤ 1 / 4 := by rw [div_le_iff₀ hP0]; linarith
      nlinarith
    calc 4 * a / P ^ 2 * (18 * ν⁻¹ * clRho ν P) ≤ 4 * a / P ^ 2 * (43200 / P) := by gcongr
      _ = 4 * a * (43200 / P) / P ^ 2 := by ring
      _ ≤ (a + 1) ^ 2 / P ^ 2 := div_le_div_of_nonneg_right h2 (by positivity)
  have k3 : 4 * a / P ^ 2 * (6 * ν⁻¹ * clTau P / (2 * a)) ≤ 24 / P ^ 2 := by
    have : 4 * a / P ^ 2 * (6 * ν⁻¹ * clTau P / (2 * a)) = 12 * ν⁻¹ * clTau P / P ^ 2 := by
      field_simp; ring
    rw [this]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : clTau P ≤ 1 := ht.trans (by rw [div_le_one (by positivity)]; nlinarith)
    nlinarith
  have k4 : 162 * a ^ 2 / P ^ 2 ≤ 162 * (a + 1) ^ 2 / P ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have k5 : 31 * clE2 P * 243 * clKhS a ν P ≤ (a + 1) ^ 2 / P ^ 2 := by
    calc 31 * clE2 P * 243 * clKhS a ν P ≤ 31 * (2 / P ^ 2) * 243 * (2 * 10 ^ 4 * (a + 1) ^ 2 / P ^ 2) := by
          gcongr
      _ = (301320000 / P ^ 2) * ((a + 1) ^ 2 / P ^ 2) := by ring
      _ ≤ 1 * ((a + 1) ^ 2 / P ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_one (by positivity)]; nlinarith
      _ = (a + 1) ^ 2 / P ^ 2 := by ring
  have e1 : (12 : ℝ) / P ^ 2 ≤ 12 * (a + 1) ^ 2 / P ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e2 : (24 : ℝ) / P ^ 2 ≤ 24 * (a + 1) ^ 2 / P ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hsum : 4 * a / P ^ 2 * (3 * |lam| / a + 18 * ν⁻¹ * clRho ν P + 6 * ν⁻¹ * clTau P / (2 * a)) +
      162 * a ^ 2 / P ^ 2 ≤ 199 * (a + 1) ^ 2 / P ^ 2 := by
    have e : 4 * a / P ^ 2 * (3 * |lam| / a + 18 * ν⁻¹ * clRho ν P + 6 * ν⁻¹ * clTau P / (2 * a)) =
        4 * a / P ^ 2 * (3 * |lam| / a) + 4 * a / P ^ 2 * (18 * ν⁻¹ * clRho ν P) +
          4 * a / P ^ 2 * (6 * ν⁻¹ * clTau P / (2 * a)) := by ring
    have e3 : 199 * (a + 1) ^ 2 / P ^ 2 = 12 * (a + 1) ^ 2 / P ^ 2 + (a + 1) ^ 2 / P ^ 2 +
        24 * (a + 1) ^ 2 / P ^ 2 + 162 * (a + 1) ^ 2 / P ^ 2 := by ring
    linarith
  have e4 : 3 * 10 ^ 6 * (a + 1) ^ 2 / P ^ 2 = 12403 * (199 * (a + 1) ^ 2 / P ^ 2) +
      (3 * 10 ^ 6 - 12403 * 199) * (a + 1) ^ 2 / P ^ 2 := by ring
  have e5 : (a + 1) ^ 2 / P ^ 2 ≤ (3 * 10 ^ 6 - 12403 * 199) * (a + 1) ^ 2 / P ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  linarith

lemma clCsg_le (h : Regime a ν P) : clCsg a ν P ≤ 1.3 * 10 ^ 5 * (a + 1) ^ 2 := by
  have hP0 := h.P0
  have hst := clSt_le h
  have hst0 := clSt_nonneg h.P1
  have hρ := clRho_le h
  have ht := clTau_le h
  have ht0 : 0 ≤ clTau P := by unfold clTau; positivity
  have hA1 : 1 ≤ (a + 1) ^ 2 := by nlinarith [h.ha]
  unfold clCsg
  have k1 : 12 * clSt P ^ 2 * P ^ 2 ≤ 12 * (10 ^ 4 * (a + 1) ^ 2) := by
    have h1 : clSt P * P ≤ 100 * (a + 1) := by rwa [le_div_iff₀ hP0] at hst
    have h2 : (clSt P * P) ^ 2 ≤ (100 * (a + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  have k2 : clRho ν P ≤ 1 := hρ.trans (by rw [div_le_one hP0]; linarith [h.hP])
  have k3 : clTau P / (2 * a) ≤ 1 := by
    have : clTau P / (2 * a) ≤ clTau P := div_le_self ht0 (by linarith [h.ha])
    have : clTau P ≤ 1 := ht.trans (by rw [div_le_one (by positivity)]; nlinarith [h.P1])
    linarith
  nlinarith

lemma clThv_le (h : Regime a ν P) {lam : ℝ} : clThv a ν P lam ≤ 3 * |lam| / a + 43206 / P := by
  have hP0 := h.P0
  have hL2 := h.L2
  have hρ := clRho_le h
  have hρ0 := clRho_nonneg (by linarith [h.hν1] : (0 : ℝ) ≤ ν) hP0.le
  have ht := clTau_le h
  have ht0 : 0 ≤ clTau P := by unfold clTau; positivity
  unfold clThv
  have k1 : 18 * ν⁻¹ * clRho ν P ≤ 43200 / P := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left hL2 (by norm_num : (0 : ℝ) ≤ 18)) hρ hρ0
      (by norm_num)
    linarith [show 18 * 2 * (1200 / P) = 43200 / P by ring]
  have k2 : 6 * ν⁻¹ * clTau P / (2 * a) ≤ 6 / P := by
    have h1 : 6 * ν⁻¹ * clTau P / (2 * a) ≤ 6 * ν⁻¹ * clTau P :=
      div_le_self (by have := h.L1; positivity) (by linarith [h.ha])
    have h2 : 6 * ν⁻¹ * clTau P ≤ 6 * 2 * (1 / P ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hL2 (by norm_num)) ht ht0 (by norm_num)
    have h4 : 6 * 2 * (1 / P ^ 2) ≤ 6 / P := by
      rw [show 6 * 2 * (1 / P ^ 2) = 12 / P ^ 2 by ring, div_le_div_iff₀ (by positivity) hP0]
      nlinarith [h.hP]
    linarith
  have e : (43206 : ℝ) / P = 43200 / P + 6 / P := by ring
  linarith

end Small

end ThermoBlowup

namespace ThermoBlowup

section Conditions

variable {a ν P : ℝ}

lemma CV_le : Cplus + 2 * (6 + |innerC0|) * exp (-innerC0) ≤ 60 := by
  have hc := innerC0_bounds
  have habs : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have h1 := Cplus_lt_two
  have h2 : exp (-innerC0) ≤ 4 := by
    have : exp (-innerC0) ≤ exp (5 / 4) := exp_le_exp.mpr (by linarith)
    have h3 : exp (5 / 4 : ℝ) ≤ 4 := by
      have := Real.exp_one_lt_d9
      have h4 : exp (5 / 4 : ℝ) ^ 4 = exp 5 := by rw [← exp_nat_mul]; norm_num
      have h5 : exp (5 : ℝ) = exp 1 ^ 5 := by rw [← exp_nat_mul]; norm_num
      have h6 : exp 1 ^ 5 ≤ 2.7182818286 ^ 5 := pow_le_pow_left₀ (exp_pos 1).le this.le 5
      refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by norm_num) ?_
      rw [h4, h5]; norm_num at h6 ⊢; linarith
    linarith
  have h3 : 0 ≤ exp (-innerC0) := (exp_pos _).le
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **The smallness conditions of the closing hold for large profiles.** -/
theorem coef_conditions (h : Regime a ν P) {K Cq lam : ℝ} (hK : 0 ≤ K) (hCq : 0 ≤ Cq)
    (hlam : |lam| ≤ 1) (hPbig : clDbig K Cq * (a + 1) ^ 12 ≤ P) :
    clα₁ a ν P ≤ 1 / 4 ∧
    4 * clα₂ a ν P Cq + 2 * clα₃ P ≤ 1 ∧
    36 * clKap P K * clα₂ a ν P Cq + 17 * clKap P K * clα₃ P + clα₄ P K ≤ 1 / 2 ∧
    clCsg a ν P * clC2 a ν P K lam + clThv a ν P lam ≤ 1 / 2 ∧
    2 * (100 * log P) * (Cq * a ^ 6 / P * (1 + 100 * log P) *
      (1 / 2 + (6 + |innerC0| + 100 * log P) + Cq * a ^ 6 / P * (1 + 100 * log P))) ≤ 1 / 16 ∧
    (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(100 * log P / √2)) ≤ 1 / 16 ∧
    a * clSt P ≤ 1 / 6 ∧ 5 * a ^ 2 ≤ 12 * P ^ 2 ∧ 80 * a ≤ 3 * P ∧
    23 * exp (-((100 * log P - 20) / 50)) ≤ 1 / 2 ∧
    Cq * a ^ 6 / P * (1 + 100 * log P) ≤ 1 := by
  have hP0 := h.P0
  have ha0 := h.a0
  have hA1 : 1 ≤ a + 1 := by linarith
  have hl := h.hlog
  have hl0 := h.logP0
  have hM := clM4_nonneg
  set D := clDbig K Cq with hDdef
  have hD : D = 10 ^ 30 * (1 + K) * (1 + Cq) * (1 + clM4) := rfl
  have hKCM : 1 ≤ (1 + K) * (1 + Cq) * (1 + clM4) := by
    have : 1 ≤ (1 + K) * (1 + Cq) := by nlinarith
    nlinarith
  set W := (1 + K) * (1 + Cq) * (1 + clM4) with hWdef
  have hDW : D = 10 ^ 30 * W := by rw [hD, hWdef]; ring
  have hWexp : W = 1 + K + Cq + clM4 + K * Cq + K * clM4 + Cq * clM4 + K * Cq * clM4 := by
    rw [hWdef]; ring
  have hKCq : 0 ≤ K * Cq := mul_nonneg hK hCq
  have hKM : 0 ≤ K * clM4 := mul_nonneg hK hM
  have hCqM : 0 ≤ Cq * clM4 := mul_nonneg hCq hM
  have hKCqM : 0 ≤ K * Cq * clM4 := by positivity
  have hW1 : 1 ≤ W := by linarith
  have hWK : K ≤ W := by linarith
  have hWC : Cq ≤ W := by linarith
  have hWM : clM4 ≤ W := by linarith
  have hWKC : K * Cq ≤ W := by linarith
  have hWKM : K * clM4 ≤ W := by linarith
  -- auxiliary: `C_qa⁶(1 + Z)/P ≤ 101C_qA⁷/P ≤ 1`
  have hδb : Cq * a ^ 6 / P * (1 + 100 * log P) ≤ 101 * Cq * (a + 1) ^ 7 / P := by
    have h1 : 1 + 100 * log P ≤ 101 * (a + 1) := by linarith
    have h2 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ ha0.le (by linarith) 6
    calc Cq * a ^ 6 / P * (1 + 100 * log P) ≤ Cq * (a + 1) ^ 6 / P * (101 * (a + 1)) := by
          gcongr
      _ = 101 * Cq * (a + 1) ^ 7 / P := by ring
  have hδ1 : Cq * a ^ 6 / P * (1 + 100 * log P) ≤ 1 :=
    hδb.trans (small_of_poly (k := 7) (by norm_num) ha0.le hP0 le_rfl
      (show 101 * Cq ≤ 1 * D by rw [hDW]; linarith)
      (by positivity) zero_le_one hPbig)
  have hα₂ := clα₂_le h hCq hδ1
  have hα₃ := clα₃_le h
  have hα₄ := clα₄_le h hK
  have hκ := clKap_le h hK
  have hκ0 := clKap_nonneg (P := P) hK
  have hα₂0 := clα₂_nonneg ha0 h.hν1 h.hν2 h.P1 hCq
  have hα₃0 := clα₃_nonneg P
  have hii := inv_sq_le_inv h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hδ1⟩
  · -- `α₁ ≤ ¼`
    refine small_of_poly (k := 2) (by norm_num) ha0.le hP0 (clα₁_le h) ?_ (by positivity)
      (by norm_num) hPbig
    rw [hDW]; linarith
  · -- `4α₂ + 2α₃ ≤ 1`
    have k1 : 4 * clα₂ a ν P Cq + 2 * clα₃ P ≤ (16 * 10 ^ 5 + 44440 * Cq + 186) * (a + 1) ^ 8 / P := by
      have h2 : 2 * clα₃ P ≤ 186 / P := by
        have := mul_le_mul_of_nonneg_left hii (by norm_num : (0 : ℝ) ≤ 186)
        linarith [show 186 * (1 / P ^ 2) = 186 / P ^ 2 by ring, show 186 * (1 / P) = 186 / P by ring,
          show 2 * (93 / P ^ 2) = 186 / P ^ 2 by ring]
      have h3 : (186 : ℝ) / P ≤ 186 * (a + 1) ^ 8 / P :=
        div_le_div_of_nonneg_right (by nlinarith [one_le_pow₀ (n := 8) hA1]) hP0.le
      have e : (16 * 10 ^ 5 + 44440 * Cq + 186) * (a + 1) ^ 8 / P =
          4 * ((4 * 10 ^ 5 + 11110 * Cq) * (a + 1) ^ 8 / P) + 186 * (a + 1) ^ 8 / P := by ring
      linarith
    refine small_of_poly (k := 8) (by norm_num) ha0.le hP0 k1 ?_ (by positivity) (by norm_num) hPbig
    rw [hDW]; linarith
  · -- `36κα₂ + 17κα₃ + α₄ ≤ ½`
    have k1 : 36 * clKap P K * clα₂ a ν P Cq ≤
        36 * (10 ^ 4 * K) * (4 * 10 ^ 5 + 11110 * Cq) * (a + 1) ^ 10 / P := by
      calc 36 * clKap P K * clα₂ a ν P Cq ≤
            36 * (10 ^ 4 * K * (a + 1) ^ 2) * ((4 * 10 ^ 5 + 11110 * Cq) * (a + 1) ^ 8 / P) := by
            gcongr
        _ = 36 * (10 ^ 4 * K) * (4 * 10 ^ 5 + 11110 * Cq) * (a + 1) ^ 10 / P := by ring
    have k2 : 17 * clKap P K * clα₃ P ≤ 17 * (10 ^ 4 * K) * 93 * (a + 1) ^ 10 / P := by
      have hA2 : (a + 1) ^ 2 ≤ (a + 1) ^ 10 := pow_le_pow_right₀ hA1 (by norm_num)
      have h93 : (93 : ℝ) / P ^ 2 ≤ 93 / P :=
        div_le_div_of_nonneg_left (by norm_num) hP0 (by nlinarith [h.P1])
      have hKA : 10 ^ 4 * K * (a + 1) ^ 2 ≤ 10 ^ 4 * K * (a + 1) ^ 10 :=
        mul_le_mul_of_nonneg_left hA2 (by positivity)
      calc 17 * clKap P K * clα₃ P ≤ 17 * (10 ^ 4 * K * (a + 1) ^ 2) * (93 / P ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hκ (by norm_num)) hα₃ hα₃0 (by positivity)
        _ ≤ 17 * (10 ^ 4 * K * (a + 1) ^ 10) * (93 / P) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hKA (by norm_num)) h93 (by positivity)
              (by positivity)
        _ = 17 * (10 ^ 4 * K) * 93 * (a + 1) ^ 10 / P := by ring
    have k3 : clα₄ P K ≤ 37293 * K * (a + 1) ^ 10 / P := by
      calc clα₄ P K ≤ 37293 * K / P ^ 2 := hα₄
        _ ≤ 37293 * K / P := div_le_div_of_nonneg_left (by positivity) hP0 (by nlinarith [h.P1])
        _ ≤ 37293 * K * (a + 1) ^ 10 / P :=
            div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
              (one_le_pow₀ hA1)) hP0.le
    have k4 : 36 * clKap P K * clα₂ a ν P Cq + 17 * clKap P K * clα₃ P + clα₄ P K ≤
        (36 * (10 ^ 4 * K) * (4 * 10 ^ 5 + 11110 * Cq) + 17 * (10 ^ 4 * K) * 93 + 37293 * K) *
          (a + 1) ^ 10 / P := by
      have e : (36 * (10 ^ 4 * K) * (4 * 10 ^ 5 + 11110 * Cq) + 17 * (10 ^ 4 * K) * 93 +
          37293 * K) * (a + 1) ^ 10 / P = 36 * (10 ^ 4 * K) * (4 * 10 ^ 5 + 11110 * Cq) *
            (a + 1) ^ 10 / P + 17 * (10 ^ 4 * K) * 93 * (a + 1) ^ 10 / P +
            37293 * K * (a + 1) ^ 10 / P := by ring
      linarith
    refine small_of_poly (k := 10) (by norm_num) ha0.le hP0 k4 ?_ (by positivity) (by norm_num)
      hPbig
    rw [hDW]
    have e : 36 * (10 ^ 4 * K) * (4 * 10 ^ 5 + 11110 * Cq) + 17 * (10 ^ 4 * K) * 93 + 37293 * K =
        (36 * 10 ^ 4 * 4 * 10 ^ 5 + 17 * 10 ^ 4 * 93 + 37293) * K +
          36 * 10 ^ 4 * 11110 * (K * Cq) := by ring
    rw [e]; linarith
  · -- `c_ΣC₂ + θ_v ≤ ½`
    have hγ₁ := clγ₁_le h
    have hγ₂ := clγ₂_le h hlam
    have hγ₁0 := clγ₁_nonneg ha0 h.hν1 h.hν2 h.P1
    have hγ₂0 := clγ₂_nonneg (lam := lam) ha0 h.hν1 h.hν2 h.P1
    have hcs := clCsg_le h
    have hcs0 : 0 ≤ clCsg a ν P := by unfold clCsg; have := clRho_nonneg (by linarith [h.hν1] : (0:ℝ) ≤ ν) hP0.le; unfold clTau; positivity
    have hth := clThv_le h (lam := lam)
    have hC2 : clC2 a ν P K lam ≤ (72 * (10 ^ 4 * K * (a + 1) ^ 2) + 4) *
        ((3 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (a + 1) ^ 2 / P ^ 2 + 3 * 10 ^ 6 * (a + 1) ^ 2 / P ^ 2) := by
      unfold clC2; gcongr
    have k1 : clCsg a ν P * clC2 a ν P K lam ≤
        (1.3 * 10 ^ 5) * (72 * 10 ^ 4 * K + 4) * (3.1 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) *
          (a + 1) ^ 6 / P := by
      have hC2' : clC2 a ν P K lam ≤ (72 * 10 ^ 4 * K + 4) * (3.1 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) *
          (a + 1) ^ 4 / P := by
        refine hC2.trans ?_
        have hA2 : 1 ≤ (a + 1) ^ 2 := by nlinarith
        have e : (72 * (10 ^ 4 * K * (a + 1) ^ 2) + 4) *
            ((3 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (a + 1) ^ 2 / P ^ 2 +
              3 * 10 ^ 6 * (a + 1) ^ 2 / P ^ 2) = (72 * 10 ^ 4 * K * (a + 1) ^ 2 + 4) *
            (3.0003 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (a + 1) ^ 2 / P ^ 2 := by ring
        rw [e]
        have h1 : (72 * 10 ^ 4 * K * (a + 1) ^ 2 + 4) ≤ (72 * 10 ^ 4 * K + 4) * (a + 1) ^ 2 := by
          nlinarith
        have h2 : (3.0003 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) ≤ (3.1 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) := by
          norm_num
        calc (72 * 10 ^ 4 * K * (a + 1) ^ 2 + 4) * (3.0003 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) *
              (a + 1) ^ 2 / P ^ 2 ≤ (72 * 10 ^ 4 * K + 4) * (a + 1) ^ 2 *
              (3.1 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (a + 1) ^ 2 / P ^ 2 := by gcongr
          _ = (72 * 10 ^ 4 * K + 4) * (3.1 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (a + 1) ^ 4 / P ^ 2 := by
              ring
          _ ≤ (72 * 10 ^ 4 * K + 4) * (3.1 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (a + 1) ^ 4 / P :=
              div_le_div_of_nonneg_left (by positivity) hP0 (by nlinarith [h.P1])
      have hC20 : 0 ≤ clC2 a ν P K lam := by
        unfold clC2; positivity
      calc clCsg a ν P * clC2 a ν P K lam ≤ (1.3 * 10 ^ 5 * (a + 1) ^ 2) *
            ((72 * 10 ^ 4 * K + 4) * (3.1 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (a + 1) ^ 4 / P) :=
            mul_le_mul hcs hC2' hC20 (by positivity)
        _ = _ := by ring
    have k2 : clCsg a ν P * clC2 a ν P K lam ≤ 1 / 8 := by
      refine small_of_poly (k := 6) (by norm_num) ha0.le hP0 k1 ?_ (by positivity) (by norm_num)
        hPbig
      rw [hDW]
      have e : (1.3 * 10 ^ 5) * (72 * 10 ^ 4 * K + 4) * (3.1 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) =
          (1.3 * 10 ^ 5 * 72 * 10 ^ 4 * 3.1 * 10 ^ 10) * K +
          (1.3 * 10 ^ 5 * 72 * 10 ^ 4 * 2 * 10 ^ 7) * (K * clM4) +
          (1.3 * 10 ^ 5 * 4 * 3.1 * 10 ^ 10) + (1.3 * 10 ^ 5 * 4 * 2 * 10 ^ 7) * clM4 := by ring
      rw [e]; linarith
    have k3 : clThv a ν P lam ≤ 1 / 8 := by
      have h1 : 3 * |lam| / a ≤ 3 / 400 := by
        rw [div_le_div_iff₀ ha0 (by norm_num)]; nlinarith [h.ha]
      have h2 : (43206 : ℝ) / P ≤ 1 / 100 := by rw [div_le_iff₀ hP0]; linarith [h.hP]
      linarith
    linarith
  · -- `(hc)`
    have hZ : 100 * log P ≤ 100 * (a + 1) := by linarith
    have hδ0 : 0 ≤ Cq * a ^ 6 / P * (1 + 100 * log P) := by positivity
    have hc := innerC0_bounds
    have habs : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have k1 : 2 * (100 * log P) * (Cq * a ^ 6 / P * (1 + 100 * log P) *
        (1 / 2 + (6 + |innerC0| + 100 * log P) + Cq * a ^ 6 / P * (1 + 100 * log P))) ≤
        2 * (100 * (a + 1)) * (101 * Cq * (a + 1) ^ 7 / P * (110 * (a + 1))) := by
      gcongr
      linarith
    have e : 2 * (100 * (a + 1)) * (101 * Cq * (a + 1) ^ 7 / P * (110 * (a + 1))) =
        2222000 * Cq * (a + 1) ^ 9 / P := by ring
    rw [e] at k1
    refine small_of_poly (k := 9) (by norm_num) ha0.le hP0 k1 ?_ (by positivity) (by norm_num)
      hPbig
    rw [hDW]; linarith
  · -- `(hCV)`
    have h1 := CV_le
    have h2 := exp_cutsqrt2 h.P1
    have hCV0 : 0 ≤ Cplus + 2 * (6 + |innerC0|) * exp (-innerC0) := by
      have := Cplus_pos; positivity
    calc (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(100 * log P / √2)) ≤
          60 * (1 / P ^ 2) := mul_le_mul h1 h2 (exp_pos _).le (by norm_num)
      _ ≤ 1 / 16 := by
          rw [show 60 * (1 / P ^ 2) = 60 / P ^ 2 by ring, div_le_iff₀ (by positivity)]
          nlinarith [h.hP]
  · -- `as̃ ≤ 1/6`
    have k1 : a * clSt P ≤ 100 * (a + 1) ^ 2 / P := by
      calc a * clSt P ≤ (a + 1) * (100 * (a + 1) / P) :=
            mul_le_mul (by linarith) (clSt_le h) (clSt_nonneg h.P1) (by linarith)
        _ = 100 * (a + 1) ^ 2 / P := by ring
    refine small_of_poly (k := 2) (by norm_num) ha0.le hP0 k1 ?_ (by norm_num) (by norm_num) hPbig
    rw [hDW]; linarith
  · have := h.AP; nlinarith
  · have := h.AP
    have h1 : 10 ^ 30 * (a + 1) ^ 12 ≥ 10 ^ 30 * (a + 1) := by
      apply mul_le_mul_of_nonneg_left (le_self_pow₀ hA1 (by norm_num)) (by norm_num)
    linarith [h.hPA]
  · rw [exp_cut50 hP0]
    have := exp_two_fifths_le
    have h1 : 23 * (exp (2 / 5) / P ^ 2) ≤ 23 * (3 / 2 / P ^ 2) := by gcongr
    have h2 : 23 * (3 / 2 / P ^ 2) ≤ 1 / 2 := by
      rw [show 23 * (3 / 2 / P ^ 2) = 34.5 / P ^ 2 by ring, div_le_iff₀ (by positivity)]
      nlinarith [h.hP]
    linarith

end Conditions

end ThermoBlowup
