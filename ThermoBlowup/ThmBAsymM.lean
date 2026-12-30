/-
Copyright (c) 2026. All rights reserved.

Theorem `directv4:thm:B` at a general strip width `M`: the sizes of the closing coefficients.

With the cut `Z = Mc log P`, `100 ≤ Mc`, every coefficient of the closing of Lemma
`directv4:lem:strip` (`clα₁M`, …, `clγ₂M`, `clC1M`, `clC2M`, `clCwM`) is bounded by an explicit
polynomial in `A = a + 1` and `Mc` divided by a power of `P`. The exponentials of the cut are
bounded through `Mc log P ≥ 100 log P`, the polynomial factors through `Z ≤ Mc a`. The closing
conditions of `weak_direct_inputsM` and `burning_from_inputsM` then hold for every eigenvalue
`|λ| ≤ a/16` once `P ≥ D_M(a + 1)¹²`.
-/
import ThermoBlowup.ActualW5M

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

section CutCompare

variable {Mc a ν P : ℝ}

lemma cutM_ge (hMc : 100 ≤ Mc) (hl : 0 ≤ log P) : 100 * log P ≤ Mc * log P :=
  mul_le_mul_of_nonneg_right hMc hl

lemma cutM_le (hMc : 100 ≤ Mc) (h : Regime a ν P) : Mc * log P ≤ Mc * a :=
  mul_le_mul_of_nonneg_left h.hlog (by linarith)

lemma clRhoM_le_orig (hMc : 100 ≤ Mc) (h : Regime a ν P) : clRhoM Mc ν P ≤ clRho ν P := by
  unfold clRhoM clRho
  have hν0 : 0 ≤ ν := by linarith [h.hν1]
  have hc := cutM_ge hMc h.logP0
  have he : exp (-((Mc * log P - 20) / 50)) ≤ exp (-((100 * log P - 20) / 50)) :=
    exp_le_exp.mpr (by linarith)
  exact mul_le_mul_of_nonneg_left he (by have := h.P0; positivity)

lemma clRhoM_le (hMc : 100 ≤ Mc) (h : Regime a ν P) : clRhoM Mc ν P ≤ 1200 / P :=
  (clRhoM_le_orig hMc h).trans (clRho_le h)

lemma clRhoM_nonneg' (h : Regime a ν P) : 0 ≤ clRhoM Mc ν P := by
  unfold clRhoM; have := h.P0; have : 0 ≤ ν := by linarith [h.hν1]
  positivity

lemma clRho'M_le (hMc : 100 ≤ Mc) (h : Regime a ν P) : clRho'M Mc P ≤ 1200 / P ^ 2 := by
  have h1 : clRho'M Mc P ≤ clRho' P := by
    unfold clRho'M clRho'
    have hc := cutM_ge hMc h.logP0
    have he : exp (-((Mc * log P - 20) / 50)) ≤ exp (-((100 * log P - 20) / 50)) :=
      exp_le_exp.mpr (by linarith)
    linarith
  exact h1.trans (clRho'_le h)

lemma clE1M_le (hMc : 100 ≤ Mc) (h : Regime a ν P) : clE1M Mc P ≤ 3 / P ^ 2 := by
  have h1 : clE1M Mc P ≤ clE1 P := by
    unfold clE1M clE1
    have hc := cutM_ge hMc h.logP0
    have he : exp (-(1 / 40) * (Mc * log P - 20)) ≤ exp (-(1 / 40) * (100 * log P - 20)) :=
      exp_le_exp.mpr (by linarith)
    exact mul_le_mul_of_nonneg_left he (exp_pos _).le
  exact h1.trans (clE1_le h)

lemma clE1M_nonneg : 0 ≤ clE1M Mc P := by unfold clE1M; positivity

lemma clE2M_le (h : Regime a ν P) (hcut : Mc * log P + 2 ≤ P / 2) : clE2M Mc P ≤ 2 / P ^ 2 := by
  unfold clE2M
  have hP0 := h.P0
  have hc := innerC0_bounds
  have h1 : exp (-(1 / 40) * ((innerC0 + P) - Mc * log P)) ≤ 1 / P ^ 2 := by
    rw [show -(1 / 40) * ((innerC0 + P) - Mc * log P) = -((innerC0 + P - Mc * log P) / 40) by
      ring]
    exact exp_neg_le_inv_sq h.hP (by linarith)
  have h2 : exp (1 / 40 : ℝ) ≤ 2 := by
    have := exp_two_fifths_le
    have : exp (1 / 40 : ℝ) ≤ exp (2 / 5) := exp_le_exp.mpr (by norm_num)
    linarith
  calc exp (1 / 40) * exp (-(1 / 40) * ((innerC0 + P) - Mc * log P)) ≤ 2 * (1 / P ^ 2) :=
        mul_le_mul h2 h1 (exp_pos _).le (by norm_num)
    _ = 2 / P ^ 2 := by ring

lemma clE2M_nonneg : 0 ≤ clE2M Mc P := by unfold clE2M; positivity

lemma clKhSM_le (hMc : 100 ≤ Mc) (h : Regime a ν P) :
    clKhSM Mc a ν P ≤ 2 * 10 ^ 4 * (a + 1) ^ 2 / P ^ 2 := by
  have h1 : clKhSM Mc a ν P ≤ clKhS a ν P := by
    unfold clKhSM clKhS
    have hρ := clRhoM_le_orig hMc h (ν := ν)
    have hL1 := h.L1
    have hb : 0 ≤ ν⁻¹ * (ν⁻¹ - 1) * a :=
      mul_nonneg (mul_nonneg (by linarith [h.L1]) (by linarith [h.L1])) h.a0.le
    have hc : 0 ≤ 4 / (1 / 400 * P ^ 2) := by have := h.P0; positivity
    have h18 : 18 * ν⁻¹ * clRhoM Mc ν P ≤ 18 * ν⁻¹ * clRho ν P :=
      mul_le_mul_of_nonneg_left hρ (by linarith)
    gcongr
  exact h1.trans (clKhS_le h)

lemma clKhSM_nonneg' (h : Regime a ν P) : 0 ≤ clKhSM Mc a ν P := by
  have := clRhoM_nonneg' h (Mc := Mc)
  have hL1 := h.L1
  have ha0 := h.a0
  have hP0 := h.P0
  have : 0 ≤ ν⁻¹ - 1 := by linarith
  unfold clKhSM clTau
  positivity

lemma clKhGM_le (hMc : 100 ≤ Mc) (h : Regime a ν P) :
    clKhGM Mc a ν P ≤ 10 ^ 7 * (a + 1) / P ^ 3 := by
  have h1 : clKhGM Mc a ν P ≤ clKhG a ν P := by
    unfold clKhGM clKhG
    have hρ := clRhoM_le_orig hMc h (ν := ν)
    have hL1 := h.L1
    have hb : 0 ≤ ν⁻¹ * (ν⁻¹ - 1) * a :=
      mul_nonneg (mul_nonneg (by linarith [h.L1]) (by linarith [h.L1])) h.a0.le
    have hc : 0 ≤ 4 / (1 / 400 * P ^ 2) := by have := h.P0; positivity
    gcongr
  exact h1.trans (clKhG_le h)

lemma clKhGM_nonneg' (h : Regime a ν P) : 0 ≤ clKhGM Mc a ν P := by
  have := clRhoM_nonneg' h (Mc := Mc)
  have hL1 := h.L1
  have ha0 := h.a0
  have hP0 := h.P0
  have : 0 ≤ ν⁻¹ - 1 := by linarith
  unfold clKhGM clTau
  positivity

lemma clStM_le (hMc : 100 ≤ Mc) (h : Regime a ν P) : clStM Mc P ≤ Mc * (a + 1) / P := by
  unfold clStM
  have hc := innerC0_bounds
  have habs : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  apply div_le_div_of_nonneg_right _ h.P0.le
  have := cutM_le hMc h
  nlinarith

lemma clStM_nonneg' (hMc : 100 ≤ Mc) (h : Regime a ν P) : 0 ≤ clStM Mc P := by
  unfold clStM
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ Mc) h.logP0
  have := h.P0
  positivity

lemma clKapM_le (hMc : 100 ≤ Mc) (h : Regime a ν P) {K : ℝ} (hK : 0 ≤ K) :
    clKapM Mc P K ≤ 2 * Mc ^ 2 * K * (a + 1) ^ 2 := by
  unfold clKapM
  have hZ0 : 0 ≤ Mc * log P := mul_nonneg (by linarith) h.logP0
  have hZ := cutM_le hMc h
  have ha0 := h.a0
  have h1 : (Mc * log P) ^ 2 ≤ (Mc * (a + 1)) ^ 2 :=
    pow_le_pow_left₀ hZ0 (by nlinarith) 2
  have h2 : 1 ≤ (Mc * (a + 1)) ^ 2 := by
    have : 1 ≤ Mc * (a + 1) := by nlinarith
    nlinarith
  have h3 : 1 + (Mc * log P) ^ 2 ≤ 2 * Mc ^ 2 * (a + 1) ^ 2 := by nlinarith
  calc K * (1 + (Mc * log P) ^ 2) ≤ K * (2 * Mc ^ 2 * (a + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left h3 hK
    _ = 2 * Mc ^ 2 * K * (a + 1) ^ 2 := by ring

lemma clKapM_nonneg' (hMc : 100 ≤ Mc) (h : Regime a ν P) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ clKapM Mc P K := by unfold clKapM; positivity

lemma clPcM_le (hMc : 100 ≤ Mc) (h : Regime a ν P) {Cq : ℝ} (hCq : 0 ≤ Cq)
    (hδ : Cq * a ^ 6 / P * (1 + Mc * log P) ≤ 1) :
    clPcM Mc a P Cq ≤ (5 + 11 * Mc ^ 2 * Cq) * (a + 1) ^ 8 / P := by
  have hP0 := h.P0
  have ha0 := h.a0
  have hc := innerC0_bounds
  have habs : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hZ0 : 0 ≤ Mc * log P := mul_nonneg (by linarith) h.logP0
  have hZ := cutM_le hMc h
  unfold clPcM
  set δ := Cq * a ^ 6 / P * (1 + Mc * log P) with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  have hA1 : 1 ≤ a + 1 := by linarith
  have hδb : δ ≤ Mc * Cq * (a + 1) ^ 7 / P := by
    rw [hδdef]
    have h1 : 1 + Mc * log P ≤ Mc * (a + 1) := by nlinarith
    have h2 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ ha0.le (by linarith) 6
    calc Cq * a ^ 6 / P * (1 + Mc * log P) ≤ Cq * (a + 1) ^ 6 / P * (Mc * (a + 1)) := by
          gcongr
      _ = Mc * Cq * (a + 1) ^ 7 / P := by ring
  have h2 : 2 + (6 + |innerC0| + Mc * log P) + δ ≤ 11 * Mc * (a + 1) := by nlinarith
  have h3 : δ * (2 + (6 + |innerC0| + Mc * log P) + δ) ≤
      Mc * Cq * (a + 1) ^ 7 / P * (11 * Mc * (a + 1)) :=
    mul_le_mul hδb h2 (by positivity) (by positivity)
  have h4 : 5 * a ^ 2 / P ^ 2 ≤ 5 * (a + 1) ^ 8 / P := by
    have hP1 : P ≤ P ^ 2 := by nlinarith [h.P1]
    have ha8 : a ^ 2 ≤ (a + 1) ^ 8 := by
      calc a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha0.le (by linarith) 2
        _ ≤ (a + 1) ^ 8 := pow_le_pow_right₀ hA1 (by norm_num)
    calc 5 * a ^ 2 / P ^ 2 ≤ 5 * a ^ 2 / P :=
          div_le_div_of_nonneg_left (by positivity) hP0 hP1
      _ ≤ 5 * (a + 1) ^ 8 / P := div_le_div_of_nonneg_right (by linarith) hP0.le
  have e : Mc * Cq * (a + 1) ^ 7 / P * (11 * Mc * (a + 1)) =
      11 * Mc ^ 2 * Cq * (a + 1) ^ 8 / P := by ring
  have e2 : (5 + 11 * Mc ^ 2 * Cq) * (a + 1) ^ 8 / P = 5 * (a + 1) ^ 8 / P +
      11 * Mc ^ 2 * Cq * (a + 1) ^ 8 / P := by ring
  linarith

lemma clPcM_nonneg' (hMc : 100 ≤ Mc) (h : Regime a ν P) {Cq : ℝ} (hCq : 0 ≤ Cq) :
    0 ≤ clPcM Mc a P Cq := by
  have hZ0 : 0 ≤ Mc * log P := mul_nonneg (by linarith) h.logP0
  have := h.P0
  unfold clPcM
  positivity

lemma inv_le_inv_of_regime (h : Regime a ν P) : 1 / P ^ 2 ≤ 1 / P := inv_sq_le_inv h

lemma clα₁M_le (hMc : 100 ≤ Mc) (h : Regime a ν P) :
    clα₁M Mc a ν P ≤ (24 * Mc + 9600 + 1920 * clM4) * (a + 1) ^ 2 / P := by
  have hP0 := h.P0
  have ha0 := h.a0
  have hA1 : 1 ≤ a + 1 := by linarith
  have hA2 : 1 ≤ (a + 1) ^ 2 := by nlinarith
  have hM := clM4_nonneg
  have hst := clStM_le hMc h
  have hρ := clRho'M_le hMc h
  have hρ0 : 0 ≤ clRho'M Mc P := by unfold clRho'M; positivity
  have hτ := clTau_le h
  have hτ0 : 0 ≤ clTau P := by unfold clTau; positivity
  have hkg := clKhGM_le hMc h (ν := ν)
  have hkg0 := clKhGM_nonneg' h (Mc := Mc) (ν := ν)
  have hP3 : 243 * (10 ^ 7 * (a + 1) / P ^ 3) ≤ 1 := by
    have hPA := h.hPA
    have h1 : a + 1 ≤ (a + 1) ^ 12 := le_self_pow₀ hA1 (by norm_num)
    have h2 : P ≤ P ^ 3 := by nlinarith [h.P1]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hk1 : 1 + 243 * clKhGM Mc a ν P ≤ 2 := by linarith
  have hk2 : 1 + clKhGM Mc a ν P ≤ 2 := by linarith
  have hinv := inv_le_inv_of_regime h
  unfold clα₁M
  have t1 : 24 * a * clStM Mc P ≤ 24 * Mc * (a + 1) ^ 2 / P := by
    calc 24 * a * clStM Mc P ≤ 24 * (a + 1) * (Mc * (a + 1) / P) :=
          mul_le_mul (by linarith) hst (clStM_nonneg' hMc h) (by linarith)
      _ = 24 * Mc * (a + 1) ^ 2 / P := by ring
  have t2 : 4 * clRho'M Mc P * (1 + 243 * clKhGM Mc a ν P) ≤ 9600 * (a + 1) ^ 2 / P := by
    calc 4 * clRho'M Mc P * (1 + 243 * clKhGM Mc a ν P) ≤ 4 * (1200 / P ^ 2) * 2 :=
          mul_le_mul (by linarith) hk1 (by positivity) (by positivity)
      _ = 9600 * (1 / P ^ 2) := by ring
      _ ≤ 9600 * (1 / P) := by linarith
      _ ≤ 9600 * (a + 1) ^ 2 / P := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right (by nlinarith) hP0.le
  have t3 : 960 * clTau P * clM4 * (1 + clKhGM Mc a ν P) ≤ 1920 * clM4 * (a + 1) ^ 2 / P := by
    calc 960 * clTau P * clM4 * (1 + clKhGM Mc a ν P) ≤ 960 * (1 / P ^ 2) * clM4 * 2 := by
          gcongr
      _ = 1920 * clM4 * (1 / P ^ 2) := by ring
      _ ≤ 1920 * clM4 * (1 / P) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ 1920 * clM4 * (a + 1) ^ 2 / P := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hA2) hP0.le
  have e : (24 * Mc + 9600 + 1920 * clM4) * (a + 1) ^ 2 / P =
      24 * Mc * (a + 1) ^ 2 / P + 9600 * (a + 1) ^ 2 / P + 1920 * clM4 * (a + 1) ^ 2 / P := by
    ring
  linarith

lemma clγ₁M_le (hMc : 100 ≤ Mc) (h : Regime a ν P) :
    clγ₁M Mc a ν P ≤ (3 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (a + 1) ^ 2 / P ^ 2 := by
  have h1 : clγ₁M Mc a ν P ≤ clγ₁ a ν P := by
    unfold clγ₁M clγ₁
    have hρ : clRho'M Mc P ≤ clRho' P := by
      unfold clRho'M clRho'
      have hc := cutM_ge hMc h.logP0
      have he : exp (-((Mc * log P - 20) / 50)) ≤ exp (-((100 * log P - 20) / 50)) :=
        exp_le_exp.mpr (by linarith)
      linarith
    have hρ0 : 0 ≤ clRho'M Mc P := by unfold clRho'M; positivity
    have hks : clKhSM Mc a ν P ≤ clKhS a ν P := by
      unfold clKhSM clKhS
      have hρ' := clRhoM_le_orig hMc h (ν := ν)
      have hL1 := h.L1
      have hb : 0 ≤ ν⁻¹ * (ν⁻¹ - 1) * a :=
      mul_nonneg (mul_nonneg (by linarith [h.L1]) (by linarith [h.L1])) h.a0.le
      have hc : 0 ≤ 4 / (1 / 400 * P ^ 2) := by have := h.P0; positivity
      have h18 : 18 * ν⁻¹ * clRhoM Mc ν P ≤ 18 * ν⁻¹ * clRho ν P :=
        mul_le_mul_of_nonneg_left hρ' (by linarith)
      gcongr
    have hks0 := clKhSM_nonneg' h (Mc := Mc) (ν := ν) (a := a)
    have hτ0 : 0 ≤ clTau P := by unfold clTau; positivity
    have hM := clM4_nonneg
    have hρ'0 : 0 ≤ clRho' P := by unfold clRho'; positivity
    gcongr
  exact h1.trans (clγ₁_le h)

lemma clγ₁M_nonneg' (h : Regime a ν P) : 0 ≤ clγ₁M Mc a ν P := by
  have := clKhSM_nonneg' h (Mc := Mc) (ν := ν) (a := a)
  have := clM4_nonneg
  unfold clγ₁M clRho'M clTau
  positivity

lemma clα₂M_le (hMc : 100 ≤ Mc) (h : Regime a ν P) (hcut : Mc * log P + 2 ≤ P / 2) {Cq : ℝ}
    (hCq : 0 ≤ Cq) (hδ : Cq * a ^ 6 / P * (1 + Mc * log P) ≤ 1) :
    clα₂M Mc a ν P Cq ≤ (4 * 10 ^ 5 + 11 * Mc ^ 2 * Cq) * (a + 1) ^ 8 / P := by
  have hP0 := h.P0
  have ha0 := h.a0
  have hA1 : 1 ≤ a + 1 := by linarith
  have hA8 : 1 ≤ (a + 1) ^ 8 := one_le_pow₀ hA1
  have haA8 : a ≤ (a + 1) ^ 8 := (by linarith : a ≤ a + 1).trans (le_self_pow₀ hA1 (by norm_num))
  have hν1 : ν ≤ 1 := h.hν2.le
  have hν0 : 0 ≤ ν := by linarith [h.hν1]
  have hρ := clRhoM_le hMc h (ν := ν)
  have hρ0 := clRhoM_nonneg' h (Mc := Mc) (ν := ν)
  have hτ := clTau_le h
  have hτ0 : 0 ≤ clTau P := by unfold clTau; positivity
  have hpc := clPcM_le hMc h hCq hδ
  have he2 := clE2M_le h hcut
  have he20 := clE2M_nonneg (Mc := Mc) (P := P)
  have hkg := clKhGM_le hMc h (ν := ν)
  have hkg0 := clKhGM_nonneg' h (Mc := Mc) (ν := ν)
  have hinv := inv_le_inv_of_regime h
  have hP1 := h.P1
  have hP7 : 10 ^ 7 ≤ P := h.hP
  have hP3 : 243 * (10 ^ 7 * (a + 1) / P ^ 3) ≤ 1 := by
    have hPA := h.hPA
    have h1 : a + 1 ≤ (a + 1) ^ 12 := le_self_pow₀ hA1 (by norm_num)
    have h2 : P ≤ P ^ 3 := by nlinarith
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  unfold clα₂M
  -- the first term
  have hτa : clTau P / (2 * a) ≤ 1 / P ^ 2 := by
    calc clTau P / (2 * a) ≤ clTau P := div_le_self hτ0 (by linarith [h.ha])
      _ ≤ 1 / P ^ 2 := hτ
  have hin : 6 * ν * P + clRhoM Mc ν P + clTau P / (2 * a) ≤ 7 * P := by
    have : 1200 / P ≤ P / 2 := by rw [div_le_iff₀ hP0]; nlinarith
    have : 1 / P ^ 2 ≤ P / 2 := by
      have : 1 / P ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      linarith
    nlinarith
  have t1 : 12403 * (4 * a / P ^ 2 * (6 * ν * P + clRhoM Mc ν P + clTau P / (2 * a))) ≤
      347284 * (a + 1) ^ 8 / P := by
    have h4 : 0 ≤ 4 * a / P ^ 2 := by positivity
    calc 12403 * (4 * a / P ^ 2 * (6 * ν * P + clRhoM Mc ν P + clTau P / (2 * a))) ≤
          12403 * (4 * a / P ^ 2 * (7 * P)) := by gcongr
      _ = 347284 * a / P := by field_simp; ring
      _ ≤ 347284 * (a + 1) ^ 8 / P := by
          apply div_le_div_of_nonneg_right _ hP0.le; linarith
  have t2 : 2 * a / P ≤ 2 * (a + 1) ^ 8 / P :=
    div_le_div_of_nonneg_right (by linarith) hP0.le
  have t3 : 31 * clE2M Mc P * (1 + 243 * clKhGM Mc a ν P) ≤ 124 * (a + 1) ^ 8 / P := by
    calc 31 * clE2M Mc P * (1 + 243 * clKhGM Mc a ν P) ≤ 31 * (2 / P ^ 2) * 2 :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = 124 * (1 / P ^ 2) := by ring
      _ ≤ 124 * (1 / P) := by linarith
      _ ≤ 124 * (a + 1) ^ 8 / P := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hP0.le
  have e : (4 * 10 ^ 5 + 11 * Mc ^ 2 * Cq) * (a + 1) ^ 8 / P =
      (4 * 10 ^ 5 - 5) * (a + 1) ^ 8 / P + (5 + 11 * Mc ^ 2 * Cq) * (a + 1) ^ 8 / P := by ring
  have e2 : (4 * 10 ^ 5 - 5 : ℝ) * (a + 1) ^ 8 / P ≥
      347284 * (a + 1) ^ 8 / P + 2 * (a + 1) ^ 8 / P + 124 * (a + 1) ^ 8 / P := by
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hP0.le
    nlinarith
  linarith

lemma clα₂M_nonneg' (hMc : 100 ≤ Mc) (h : Regime a ν P) {Cq : ℝ} (hCq : 0 ≤ Cq) :
    0 ≤ clα₂M Mc a ν P Cq := by
  have := clKhGM_nonneg' h (Mc := Mc) (ν := ν) (a := a)
  have := clPcM_nonneg' hMc h hCq (a := a)
  have := clRhoM_nonneg' h (Mc := Mc) (ν := ν)
  have := h.P0
  have := h.a0
  have : 0 ≤ ν := by linarith [h.hν1]
  unfold clα₂M clE2M clTau
  positivity

lemma clα₃M_le (hMc : 100 ≤ Mc) (h : Regime a ν P) : clα₃M Mc P ≤ 93 / P ^ 2 := by
  unfold clα₃M
  have := clE1M_le hMc h
  linarith [show 31 * (3 / P ^ 2) = 93 / P ^ 2 by ring]

lemma clα₄M_le (hMc : 100 ≤ Mc) (h : Regime a ν P) {K : ℝ} (hK : 0 ≤ K) :
    clα₄M Mc P K ≤ 37293 * K / P ^ 2 := by
  unfold clα₄M
  have h1 := clE1M_le hMc h
  have h0 := clE1M_nonneg (Mc := Mc) (P := P)
  calc 31 * clE1M Mc P * (401 * K) ≤ 31 * (3 / P ^ 2) * (401 * K) := by gcongr
    _ = 37293 * K / P ^ 2 := by ring

/-- `γ₂ ≤ 3·10⁶A²/P²` for every `|λ| ≤ a/16`. -/
lemma clγ₂M_le (hMc : 100 ≤ Mc) (h : Regime a ν P) (hcut : Mc * log P + 2 ≤ P / 2) {lam : ℝ}
    (hlam : |lam| ≤ a / 16) : clγ₂M Mc a ν P lam ≤ 3 * 10 ^ 6 * (a + 1) ^ 2 / P ^ 2 := by
  have hP0 := h.P0
  have ha0 := h.a0
  have hA1 : 1 ≤ a + 1 := by linarith
  have hL2 := h.L2
  have hL1 := h.L1
  have hρ := clRhoM_le hMc h (ν := ν)
  have hρ0 := clRhoM_nonneg' h (Mc := Mc) (ν := ν)
  have hτ := clTau_le h
  have hτ0 : 0 ≤ clTau P := by unfold clTau; positivity
  have he2 := clE2M_le h hcut
  have he20 := clE2M_nonneg (Mc := Mc) (P := P)
  have hks := clKhSM_le hMc h (ν := ν)
  have hks0 := clKhSM_nonneg' h (Mc := Mc) (ν := ν) (a := a)
  have hP7 : 10 ^ 7 ≤ P := h.hP
  have hl : 3 * |lam| / a ≤ 3 / 16 := by
    rw [div_le_iff₀ ha0]; nlinarith
  have hin : 3 * |lam| / a + 18 * ν⁻¹ * clRhoM Mc ν P + 6 * ν⁻¹ * clTau P / (2 * a) ≤ 1 := by
    have h1 : 18 * ν⁻¹ * clRhoM Mc ν P ≤ 18 * 2 * (1200 / P) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hL2 (by norm_num)) hρ hρ0 (by norm_num)
    have h2 : 18 * 2 * (1200 / P) ≤ 1 / 4 := by
      rw [show 18 * 2 * (1200 / P) = 43200 / P by ring, div_le_iff₀ hP0]; linarith
    have h3 : 6 * ν⁻¹ * clTau P / (2 * a) ≤ 6 * ν⁻¹ * clTau P :=
      div_le_self (by positivity) (by linarith [h.ha])
    have h4 : 6 * ν⁻¹ * clTau P ≤ 6 * 2 * (1 / P ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hL2 (by norm_num)) hτ hτ0 (by norm_num)
    have h5 : 6 * 2 * (1 / P ^ 2) ≤ 1 / 4 := by
      rw [show 6 * 2 * (1 / P ^ 2) = 12 / P ^ 2 by ring, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hin0 : 0 ≤ 3 * |lam| / a + 18 * ν⁻¹ * clRhoM Mc ν P + 6 * ν⁻¹ * clTau P / (2 * a) := by
    positivity
  unfold clγ₂M
  have t1 : 12403 * (4 * a / P ^ 2 * (3 * |lam| / a + 18 * ν⁻¹ * clRhoM Mc ν P +
      6 * ν⁻¹ * clTau P / (2 * a)) + 162 * a ^ 2 / P ^ 2) ≤
      2058898 * (a + 1) ^ 2 / P ^ 2 := by
    have h4 : 4 * a / P ^ 2 * (3 * |lam| / a + 18 * ν⁻¹ * clRhoM Mc ν P +
        6 * ν⁻¹ * clTau P / (2 * a)) ≤ 4 * a / P ^ 2 :=
      mul_le_of_le_one_right (by positivity) hin
    have h5 : 4 * a / P ^ 2 + 162 * a ^ 2 / P ^ 2 ≤ 166 * (a + 1) ^ 2 / P ^ 2 := by
      rw [← add_div]; apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
    calc 12403 * (4 * a / P ^ 2 * (3 * |lam| / a + 18 * ν⁻¹ * clRhoM Mc ν P +
          6 * ν⁻¹ * clTau P / (2 * a)) + 162 * a ^ 2 / P ^ 2) ≤
          12403 * (166 * (a + 1) ^ 2 / P ^ 2) := by linarith
      _ = 2058898 * (a + 1) ^ 2 / P ^ 2 := by ring
  have t2 : 31 * clE2M Mc P * 243 * clKhSM Mc a ν P ≤ (a + 1) ^ 2 / P ^ 2 := by
    calc 31 * clE2M Mc P * 243 * clKhSM Mc a ν P ≤
          31 * (2 / P ^ 2) * 243 * (2 * 10 ^ 4 * (a + 1) ^ 2 / P ^ 2) := by gcongr
      _ = (a + 1) ^ 2 / P ^ 2 * (301320000 / P ^ 2) := by ring
      _ ≤ (a + 1) ^ 2 / P ^ 2 * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one (by positivity)]; nlinarith
      _ = (a + 1) ^ 2 / P ^ 2 := mul_one _
  have e : 3 * 10 ^ 6 * (a + 1) ^ 2 / P ^ 2 ≥ 2058898 * (a + 1) ^ 2 / P ^ 2 + (a + 1) ^ 2 / P ^ 2 := by
    rw [← add_div]; apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
  linarith

lemma clγ₂M_nonneg' (h : Regime a ν P) {lam : ℝ} : 0 ≤ clγ₂M Mc a ν P lam := by
  have := clKhSM_nonneg' h (Mc := Mc) (ν := ν) (a := a)
  have := clRhoM_nonneg' h (Mc := Mc) (ν := ν)
  have := h.P0
  have := h.a0
  have := h.L1
  unfold clγ₂M clE2M clTau
  positivity

lemma clThvM_le (hMc : 100 ≤ Mc) (h : Regime a ν P) {lam : ℝ} :
    clThvM Mc a ν P lam ≤ 3 * |lam| / a + 43206 / P := by
  have h1 : clThvM Mc a ν P lam ≤ clThv a ν P lam := by
    unfold clThvM clThv
    have hρ := clRhoM_le_orig hMc h (ν := ν)
    have hL1 := h.L1
    have : 18 * ν⁻¹ * clRhoM Mc ν P ≤ 18 * ν⁻¹ * clRho ν P :=
      mul_le_mul_of_nonneg_left hρ (by linarith)
    linarith
  exact h1.trans (clThv_le h)

lemma clCwM_le (hMc : 100 ≤ Mc) (h : Regime a ν P) : clCwM Mc a ν P ≤ 12 * Mc * (a + 1) := by
  unfold clCwM
  have hP0 := h.P0
  have ha0 := h.a0
  have hν1 : ν ≤ 1 := h.hν2.le
  have hν0 : 0 ≤ ν := by linarith [h.hν1]
  have hZ := cutM_le hMc h
  have hZ0 : 0 ≤ Mc * log P := mul_nonneg (by linarith) h.logP0
  have hρ := clRhoM_le hMc h (ν := ν)
  have hρ0 := clRhoM_nonneg' h (Mc := Mc) (ν := ν)
  have hτ := clTau_le h
  have hτ0 : 0 ≤ clTau P := by unfold clTau; positivity
  have hP7 : 10 ^ 7 ≤ P := h.hP
  have hτa : clTau P / (2 * a) ≤ 1 / P ^ 2 := by
    calc clTau P / (2 * a) ≤ clTau P := div_le_self hτ0 (by linarith [h.ha])
      _ ≤ 1 / P ^ 2 := hτ
  have h1 : 12 * ν * (Mc * log P) ≤ 12 * Mc * a := by nlinarith
  have h2 : clRhoM Mc ν P + clTau P / (2 * a) ≤ 1 / 4 := by
    have : 1200 / P ≤ 1 / 8 := by rw [div_le_iff₀ hP0]; linarith
    have : 1 / P ^ 2 ≤ 1 / 8 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have h3 : (1 + 1 / a) * (clRhoM Mc ν P + clTau P / (2 * a)) ≤ 2 * (1 / 4) := by
    have : 1 / a ≤ 1 := by rw [div_le_one ha0]; linarith [h.ha]
    apply mul_le_mul (by linarith) h2 (by positivity) (by norm_num)
  nlinarith

lemma clβ₂_le_one (h : Regime a ν P) : clβ₂ a ν P ≤ 1 := by
  unfold clβ₂
  have hP0 := h.P0
  have hν1 : ν ≤ 1 := h.hν2.le
  have hν0 : 0 ≤ ν := by linarith [h.hν1]
  have hA1 : 1 ≤ a + 1 := by linarith [h.ha]
  have hPA := h.hPA
  have h1 : a + 1 ≤ (a + 1) ^ 12 := le_self_pow₀ hA1 (by norm_num)
  have h2 : 8 * a * ν ≤ 8 * (a + 1) := by nlinarith
  rw [mul_div_assoc', div_le_one hP0]
  nlinarith

lemma clβ₂_nonneg' (h : Regime a ν P) : 0 ≤ clβ₂ a ν P := by
  unfold clβ₂
  have := h.P0
  have := h.a0
  have : 0 ≤ ν := by linarith [h.hν1]
  positivity

lemma clC1M_le (hMc : 100 ≤ Mc) (h : Regime a ν P) {K : ℝ} (hK : 0 ≤ K) :
    clC1M Mc a ν P K ≤ 740 * Mc ^ 2 * (1 + K) * (a + 1) ^ 2 := by
  unfold clC1M
  have hk := clKapM_le hMc h hK
  have hk0 := clKapM_nonneg' hMc h hK
  have hb := clβ₂_le_one h
  have hb0 := clβ₂_nonneg' h
  have hA1 : 1 ≤ a + 1 := by linarith [h.ha]
  have hA2 : 1 ≤ (a + 1) ^ 2 := one_le_pow₀ hA1
  have hM2 : 1 ≤ Mc ^ 2 := by nlinarith
  calc (72 * clKapM Mc P K + 4) * (4 + clβ₂ a ν P) ≤
        (72 * (2 * Mc ^ 2 * K * (a + 1) ^ 2) + 4) * 5 := by
        apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ ≤ 740 * Mc ^ 2 * (1 + K) * (a + 1) ^ 2 := by nlinarith [mul_nonneg hK (sq_nonneg Mc)]

lemma clC1M_nonneg' (hMc : 100 ≤ Mc) (h : Regime a ν P) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ clC1M Mc a ν P K := by
  unfold clC1M
  have := clKapM_nonneg' hMc h hK
  have := clβ₂_nonneg' h
  positivity

/-- `C₂ ≤ c_γM²(1 + K)A⁴/P²` for every `|λ| ≤ a/16`. -/
lemma clC2M_le (hMc : 100 ≤ Mc) (h : Regime a ν P) (hcut : Mc * log P + 2 ≤ P / 2) {K : ℝ}
    (hK : 0 ≤ K) {lam : ℝ} (hlam : |lam| ≤ a / 16) :
    clC2M Mc a ν P K lam ≤
      148 * (4 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * Mc ^ 2 * (1 + K) * (a + 1) ^ 4 / P ^ 2 := by
  unfold clC2M
  have hk := clKapM_le hMc h hK
  have hk0 := clKapM_nonneg' hMc h hK
  have hg1 := clγ₁M_le hMc h (ν := ν)
  have hg10 := clγ₁M_nonneg' h (Mc := Mc) (ν := ν) (a := a)
  have hg2 := clγ₂M_le hMc h hcut hlam (ν := ν)
  have hg20 := clγ₂M_nonneg' h (Mc := Mc) (ν := ν) (a := a) (lam := lam)
  have hP0 := h.P0
  have hM := clM4_nonneg
  have hA1 : 1 ≤ a + 1 := by linarith [h.ha]
  have hA2 : 1 ≤ (a + 1) ^ 2 := one_le_pow₀ hA1
  have hM2 : 1 ≤ Mc ^ 2 := by nlinarith
  have h1 : 72 * clKapM Mc P K + 4 ≤ 148 * Mc ^ 2 * (1 + K) * (a + 1) ^ 2 := by
    nlinarith [mul_nonneg hK (sq_nonneg Mc), mul_nonneg (mul_nonneg hK (sq_nonneg Mc)) (sq_nonneg (a + 1))]
  have h2 : clγ₁M Mc a ν P + clγ₂M Mc a ν P lam ≤
      (4 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (a + 1) ^ 2 / P ^ 2 := by
    have e : (4 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (a + 1) ^ 2 / P ^ 2 =
        (3 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (a + 1) ^ 2 / P ^ 2 +
          10 ^ 10 * (a + 1) ^ 2 / P ^ 2 := by ring
    have e2 : 3 * 10 ^ 6 * (a + 1) ^ 2 / P ^ 2 ≤ 10 ^ 10 * (a + 1) ^ 2 / P ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  calc (72 * clKapM Mc P K + 4) * (clγ₁M Mc a ν P + clγ₂M Mc a ν P lam) ≤
        (148 * Mc ^ 2 * (1 + K) * (a + 1) ^ 2) *
          ((4 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (a + 1) ^ 2 / P ^ 2) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 148 * (4 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * Mc ^ 2 * (1 + K) * (a + 1) ^ 4 / P ^ 2 := by
        ring

lemma clC2M_nonneg' (hMc : 100 ≤ Mc) (h : Regime a ν P) {K : ℝ} (hK : 0 ≤ K) {lam : ℝ} :
    0 ≤ clC2M Mc a ν P K lam := by
  unfold clC2M
  have := clKapM_nonneg' hMc h hK
  have := clγ₁M_nonneg' h (Mc := Mc) (ν := ν) (a := a)
  have := clγ₂M_nonneg' h (Mc := Mc) (ν := ν) (a := a) (lam := lam)
  positivity

end CutCompare

section ThmBCond

variable {Mc a ν P : ℝ}

lemma clCwM_nonneg' (hMc : 100 ≤ Mc) (h : Regime a ν P) : 0 ≤ clCwM Mc a ν P := by
  unfold clCwM
  have := clRhoM_nonneg' h (Mc := Mc) (ν := ν)
  have := h.P0
  have := h.a0
  have : 0 ≤ ν := by linarith [h.hν1]
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ Mc) h.logP0
  unfold clTau
  positivity

/-- `Q_M = M_c⁴(1 + K)(1 + C_q)(1 + M₄)`. -/
noncomputable def thmBQ (Mc K Cq : ℝ) : ℝ := Mc ^ 4 * ((1 + K) * (1 + Cq) * (1 + clM4))

/-- The size parameter `D_M = 10³⁰Q_M`. -/
noncomputable def thmBD (Mc K Cq : ℝ) : ℝ := 10 ^ 30 * thmBQ Mc K Cq

lemma delta_le (hMc : 100 ≤ Mc) (h : Regime a ν P) {Cq : ℝ} (hCq : 0 ≤ Cq) :
    Cq * a ^ 6 / P * (1 + Mc * log P) ≤ Mc * Cq * (a + 1) ^ 7 / P := by
  have hP0 := h.P0
  have ha0 := h.a0
  have hZ := cutM_le hMc h
  have hZ0 : 0 ≤ Mc * log P := mul_nonneg (by linarith) h.logP0
  have h1 : 1 + Mc * log P ≤ Mc * (a + 1) := by nlinarith
  have h2 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ ha0.le (by linarith) 6
  calc Cq * a ^ 6 / P * (1 + Mc * log P) ≤ Cq * (a + 1) ^ 6 / P * (Mc * (a + 1)) := by
        gcongr
    _ = Mc * Cq * (a + 1) ^ 7 / P := by ring

/-- The monomials of the closing coefficients are bounded by `Q_M`. -/
lemma thmBQ_facts {K Cq : ℝ} (hMc : 100 ≤ Mc) (hK : 0 ≤ K) (hCq : 0 ≤ Cq) :
    1 ≤ thmBQ Mc K Cq ∧ Mc ≤ thmBQ Mc K Cq ∧ Mc ^ 2 * K ≤ thmBQ Mc K Cq ∧
    Mc ^ 4 * (K * Cq) ≤ thmBQ Mc K Cq ∧ Mc ^ 3 * (1 + K) ≤ thmBQ Mc K Cq ∧
    clM4 * (Mc ^ 3 * (1 + K)) ≤ thmBQ Mc K Cq ∧ Mc ^ 3 * Cq ≤ thmBQ Mc K Cq ∧
    Mc * Cq ≤ thmBQ Mc K Cq ∧ K ≤ thmBQ Mc K Cq ∧ clM4 ≤ thmBQ Mc K Cq ∧
    Mc ^ 2 * Cq ≤ thmBQ Mc K Cq := by
  have hM := clM4_nonneg
  have hMc1 : 1 ≤ Mc := by linarith
  set W := (1 + K) * (1 + Cq) * (1 + clM4) with hWdef
  have hKC1 : 1 ≤ (1 + K) * (1 + Cq) := by nlinarith
  have hW1 : 1 ≤ W := by nlinarith
  have hKW : 1 + K ≤ W := by
    have : (1 + K) * 1 ≤ (1 + K) * ((1 + Cq) * (1 + clM4)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    rw [hWdef]; nlinarith
  have hCW : Cq ≤ W := by nlinarith
  have hKCW : K * Cq ≤ W := by nlinarith
  have hKMW : (1 + K) * (1 + clM4) ≤ W := by
    rw [hWdef]
    have : (1 + K) * (1 + clM4) * 1 ≤ (1 + K) * (1 + clM4) * (1 + Cq) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have hMW : clM4 ≤ W := by nlinarith
  have hM2 : Mc ≤ Mc ^ 2 := by nlinarith
  have hM3 : Mc ^ 2 ≤ Mc ^ 3 := by nlinarith
  have hM4 : Mc ^ 3 ≤ Mc ^ 4 := by nlinarith
  have hQ : thmBQ Mc K Cq = Mc ^ 4 * W := rfl
  rw [hQ]
  have hM41 : 1 ≤ Mc ^ 4 := by nlinarith
  have h5 : clM4 * (Mc ^ 3 * (1 + K)) ≤ Mc ^ 4 * W := by
    have h0 : 0 ≤ Mc ^ 3 * (1 + K) := by positivity
    have : clM4 * (Mc ^ 3 * (1 + K)) ≤ Mc ^ 3 * ((1 + K) * (1 + clM4)) :=
      calc clM4 * (Mc ^ 3 * (1 + K)) = (Mc ^ 3 * (1 + K)) * clM4 := by ring
        _ ≤ (Mc ^ 3 * (1 + K)) * (1 + clM4) := mul_le_mul_of_nonneg_left (by linarith) h0
        _ = Mc ^ 3 * ((1 + K) * (1 + clM4)) := by ring
    exact this.trans (mul_le_mul hM4 hKMW (by positivity) (by positivity))
  refine ⟨by nlinarith, by nlinarith,
    mul_le_mul (by linarith) (by linarith) hK (by positivity),
    mul_le_mul_of_nonneg_left hKCW (by positivity),
    mul_le_mul hM4 hKW (by linarith) (by positivity), h5,
    mul_le_mul hM4 hCW hCq (by positivity),
    mul_le_mul (by linarith) hCW hCq (by positivity), by nlinarith, by nlinarith,
    mul_le_mul (by linarith) hCW hCq (by positivity)⟩

/-- `x ≤ cA^k/P ≤ ε` once `c ≤ 10²⁰Q_M`, `ε ≥ 1/16`, `k ≤ 12` and `P ≥ D_M A¹²`. -/
lemma thmB_small {K Cq x c ε : ℝ} {k : ℕ} (hMc : 100 ≤ Mc) (hK : 0 ≤ K) (hCq : 0 ≤ Cq)
    (ha : 0 ≤ a) (hP : 0 < P) (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) (hk : k ≤ 12)
    (hx : x ≤ c * (a + 1) ^ k / P) (hc : c ≤ 10 ^ 20 * thmBQ Mc K Cq) (hc0 : 0 ≤ c)
    (hε : 1 / 16 ≤ ε) : x ≤ ε := by
  have hQ1 := (thmBQ_facts hMc hK hCq).1
  exact small_of_poly hk ha hP hx (by unfold thmBD at hPbig ⊢; nlinarith) hc0 (by linarith)
    hPbig

lemma cond_delta (hMc : 100 ≤ Mc) (h : Regime a ν P) {K Cq : ℝ} (hK : 0 ≤ K) (hCq : 0 ≤ Cq)
    (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) : Cq * a ^ 6 / P * (1 + Mc * log P) ≤ 1 := by
  obtain ⟨hQ1, -, -, -, -, -, -, q7, -⟩ := thmBQ_facts hMc hK hCq
  have := h.a0
  exact thmB_small (k := 7) hMc hK hCq h.a0.le h.P0 hPbig (by norm_num) (delta_le hMc h hCq)
    (by linarith) (by positivity) (by norm_num)

lemma cond_α₁ (hMc : 100 ≤ Mc) (h : Regime a ν P) {K Cq : ℝ} (hK : 0 ≤ K) (hCq : 0 ≤ Cq)
    (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) : clα₁M Mc a ν P ≤ 1 / 4 := by
  obtain ⟨hQ1, q1, -, -, -, -, -, -, -, q9, -⟩ := thmBQ_facts hMc hK hCq
  have hM := clM4_nonneg
  exact thmB_small (k := 2) hMc hK hCq h.a0.le h.P0 hPbig (by norm_num) (clα₁M_le hMc h)
    (by linarith) (by positivity) (by norm_num)

lemma cond_α23 (hMc : 100 ≤ Mc) (h : Regime a ν P) (hcut : Mc * log P + 2 ≤ P / 2) {K Cq : ℝ}
    (hK : 0 ≤ K) (hCq : 0 ≤ Cq) (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) :
    4 * clα₂M Mc a ν P Cq + 2 * clα₃M Mc P ≤ 1 := by
  obtain ⟨hQ1, -, -, -, -, -, -, -, -, -, q10⟩ := thmBQ_facts hMc hK hCq
  have hP0 := h.P0
  have hA1 : 1 ≤ a + 1 := by linarith [h.ha]
  have hPP : P ≤ P ^ 2 := by nlinarith [h.P1]
  have hδ := cond_delta hMc h hK hCq hPbig
  have hα₂b := clα₂M_le hMc h hcut hCq hδ (ν := ν)
  have hα₃b := clα₃M_le hMc h (ν := ν)
  have h1 : 4 * clα₂M Mc a ν P Cq + 2 * clα₃M Mc P ≤
      (1600186 + 44 * (Mc ^ 2 * Cq)) * (a + 1) ^ 8 / P := by
    have hA8 : 1 ≤ (a + 1) ^ 8 := one_le_pow₀ hA1
    have k1 : 186 / P ^ 2 ≤ 186 / P := div_le_div_of_nonneg_left (by norm_num) hP0 hPP
    have k2 : 186 / P ≤ 186 * (a + 1) ^ 8 / P :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hA8) hP0.le
    have e : (1600186 + 44 * (Mc ^ 2 * Cq)) * (a + 1) ^ 8 / P =
        4 * ((4 * 10 ^ 5 + 11 * Mc ^ 2 * Cq) * (a + 1) ^ 8 / P) + 186 * (a + 1) ^ 8 / P := by
      ring
    linarith [show 2 * (93 / P ^ 2) = 186 / P ^ 2 by ring]
  exact thmB_small (k := 8) hMc hK hCq h.a0.le hP0 hPbig (by norm_num) h1 (by linarith)
    (by positivity) (by norm_num)

lemma cond_θ (hMc : 100 ≤ Mc) (h : Regime a ν P) (hcut : Mc * log P + 2 ≤ P / 2) {K Cq : ℝ}
    (hK : 0 ≤ K) (hCq : 0 ≤ Cq) (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) :
    36 * clKapM Mc P K * clα₂M Mc a ν P Cq + 17 * clKapM Mc P K * clα₃M Mc P +
      clα₄M Mc P K ≤ 1 / 2 := by
  obtain ⟨hQ1, -, q2, q3, -, -, -, -, q8, -⟩ := thmBQ_facts hMc hK hCq
  have hP0 := h.P0
  have hA1 : 1 ≤ a + 1 := by linarith [h.ha]
  have hinv := inv_le_inv_of_regime h
  have hδ := cond_delta hMc h hK hCq hPbig
  have hα₂b := clα₂M_le hMc h hcut hCq hδ (ν := ν)
  have hα₂0 := clα₂M_nonneg' hMc h hCq (ν := ν) (a := a)
  have hα₃b := clα₃M_le hMc h (ν := ν)
  have hα₃0 : 0 ≤ clα₃M Mc P := by
    have := clE1M_nonneg (Mc := Mc) (P := P); unfold clα₃M; positivity
  have hα₄b := clα₄M_le hMc h hK (ν := ν)
  have hκb := clKapM_le hMc h hK (ν := ν)
  have hκ0 := clKapM_nonneg' hMc h hK (ν := ν)
  have hA10 : (a + 1) ^ 2 ≤ (a + 1) ^ 10 := pow_le_pow_right₀ hA1 (by norm_num)
  have hA10' : 1 ≤ (a + 1) ^ 10 := one_le_pow₀ hA1
  have t1 : 36 * clKapM Mc P K * clα₂M Mc a ν P Cq ≤
      72 * (Mc ^ 2 * K) * (4 * 10 ^ 5 + 11 * Mc ^ 2 * Cq) * (a + 1) ^ 10 / P := by
    calc 36 * clKapM Mc P K * clα₂M Mc a ν P Cq ≤
          36 * (2 * Mc ^ 2 * K * (a + 1) ^ 2) *
            ((4 * 10 ^ 5 + 11 * Mc ^ 2 * Cq) * (a + 1) ^ 8 / P) := by gcongr
      _ = 72 * (Mc ^ 2 * K) * (4 * 10 ^ 5 + 11 * Mc ^ 2 * Cq) * (a + 1) ^ 10 / P := by ring
  have t2 : 17 * clKapM Mc P K * clα₃M Mc P ≤ 3162 * (Mc ^ 2 * K) * (a + 1) ^ 10 / P := by
    calc 17 * clKapM Mc P K * clα₃M Mc P ≤ 17 * (2 * Mc ^ 2 * K * (a + 1) ^ 2) * (93 / P ^ 2) := by
          gcongr
      _ = 3162 * (Mc ^ 2 * K) * (a + 1) ^ 2 * (1 / P ^ 2) := by ring
      _ ≤ 3162 * (Mc ^ 2 * K) * (a + 1) ^ 10 * (1 / P) := by
          apply mul_le_mul _ hinv (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hA10 (by positivity)
      _ = 3162 * (Mc ^ 2 * K) * (a + 1) ^ 10 / P := by ring
  have t3 : clα₄M Mc P K ≤ 37293 * K * (a + 1) ^ 10 / P := by
    calc clα₄M Mc P K ≤ 37293 * K / P ^ 2 := hα₄b
      _ = 37293 * K * (1 / P ^ 2) := by ring
      _ ≤ 37293 * K * (a + 1) ^ 10 * (1 / P) := by
          apply mul_le_mul _ hinv (by positivity) (by positivity)
          exact le_mul_of_one_le_right (by positivity) hA10'
      _ = 37293 * K * (a + 1) ^ 10 / P := by ring
  have h1 : 36 * clKapM Mc P K * clα₂M Mc a ν P Cq + 17 * clKapM Mc P K * clα₃M Mc P +
      clα₄M Mc P K ≤ (28803162 * (Mc ^ 2 * K) + 792 * (Mc ^ 4 * (K * Cq)) + 37293 * K) *
        (a + 1) ^ 10 / P := by
    have e : (28803162 * (Mc ^ 2 * K) + 792 * (Mc ^ 4 * (K * Cq)) + 37293 * K) *
        (a + 1) ^ 10 / P = 72 * (Mc ^ 2 * K) * (4 * 10 ^ 5 + 11 * Mc ^ 2 * Cq) *
          (a + 1) ^ 10 / P + 3162 * (Mc ^ 2 * K) * (a + 1) ^ 10 / P +
          37293 * K * (a + 1) ^ 10 / P := by ring
    linarith
  exact thmB_small (k := 10) hMc hK hCq h.a0.le hP0 hPbig (by norm_num) h1 (by linarith)
    (by positivity) (by norm_num)

lemma cond_θw (hMc : 100 ≤ Mc) (h : Regime a ν P) (hcut : Mc * log P + 2 ≤ P / 2) {K Cq lam : ℝ}
    (hK : 0 ≤ K) (hCq : 0 ≤ Cq) (hlam : |lam| ≤ a / 16)
    (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) :
    clCwM Mc a ν P * clC2M Mc a ν P K lam + (1 + 1 / a) * clThvM Mc a ν P lam ≤ 1 / 2 := by
  obtain ⟨hQ1, -, -, -, q4, q5, -⟩ := thmBQ_facts hMc hK hCq
  have hP0 := h.P0
  have ha0 := h.a0
  have hM := clM4_nonneg
  have hinv := inv_le_inv_of_regime h
  have hcw := clCwM_le hMc h (ν := ν)
  have hcw0 := clCwM_nonneg' hMc h (ν := ν)
  have hc2 := clC2M_le hMc h hcut hK hlam (ν := ν)
  have hc20 := clC2M_nonneg' hMc h hK (ν := ν) (a := a) (lam := lam)
  have hth := clThvM_le hMc h (ν := ν) (lam := lam)
  have t1 : clCwM Mc a ν P * clC2M Mc a ν P K lam ≤
      1776 * (4 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (Mc ^ 3 * (1 + K)) * (a + 1) ^ 5 / P := by
    calc clCwM Mc a ν P * clC2M Mc a ν P K lam ≤ (12 * Mc * (a + 1)) *
          (148 * (4 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * Mc ^ 2 * (1 + K) * (a + 1) ^ 4 / P ^ 2) :=
          mul_le_mul hcw hc2 hc20 (by have := h.ha; positivity)
      _ = 1776 * (4 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (Mc ^ 3 * (1 + K)) * (a + 1) ^ 5 *
          (1 / P ^ 2) := by ring
      _ ≤ 1776 * (4 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (Mc ^ 3 * (1 + K)) * (a + 1) ^ 5 *
          (1 / P) := mul_le_mul_of_nonneg_left hinv (by have := h.ha; positivity)
      _ = 1776 * (4 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (Mc ^ 3 * (1 + K)) * (a + 1) ^ 5 / P := by
          ring
  have hcb : 1776 * (4 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (Mc ^ 3 * (1 + K)) ≤
      10 ^ 20 * thmBQ Mc K Cq := by
    have e : 1776 * (4 * 10 ^ 10 + 2 * 10 ^ 7 * clM4) * (Mc ^ 3 * (1 + K)) =
        71040000000000 * (Mc ^ 3 * (1 + K)) + 35520000000 * (clM4 * (Mc ^ 3 * (1 + K))) := by
      ring
    rw [e]; linarith
  have hpart1 : clCwM Mc a ν P * clC2M Mc a ν P K lam ≤ 1 / 4 :=
    thmB_small (k := 5) hMc hK hCq ha0.le hP0 hPbig (by norm_num) t1 hcb
      (by have : (0 : ℝ) ≤ Mc := by linarith
          positivity) (by norm_num)
  have hl : 3 * |lam| / a ≤ 3 / 16 := by rw [div_le_iff₀ ha0]; nlinarith
  have hpart2 : (1 + 1 / a) * clThvM Mc a ν P lam ≤ 1 / 4 := by
    have hP7 : 10 ^ 7 ≤ P := h.hP
    have h43 : 43206 / P ≤ 1 / 200 := by rw [div_le_iff₀ hP0]; linarith
    have hth' : clThvM Mc a ν P lam ≤ 3 / 16 + 1 / 200 := by linarith
    have ha1 : 1 / a ≤ 1 / 400 := one_div_le_one_div_of_le (by norm_num) h.ha
    have h1a : 0 ≤ 1 + 1 / a := by positivity
    calc (1 + 1 / a) * clThvM Mc a ν P lam ≤ (1 + 1 / a) * (3 / 16 + 1 / 200) :=
          mul_le_mul_of_nonneg_left hth' h1a
      _ ≤ (1 + 1 / 400) * (3 / 16 + 1 / 200) :=
          mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
      _ ≤ 1 / 4 := by norm_num
  linarith

lemma cond_hc (hMc : 100 ≤ Mc) (h : Regime a ν P) {K Cq : ℝ} (hK : 0 ≤ K) (hCq : 0 ≤ Cq)
    (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) :
    2 * (Mc * log P) * (Cq * a ^ 6 / P * (1 + Mc * log P) *
      (1 / 2 + (6 + |innerC0| + Mc * log P) + Cq * a ^ 6 / P * (1 + Mc * log P))) ≤ 1 / 16 := by
  obtain ⟨hQ1, -, -, -, -, -, q6, -⟩ := thmBQ_facts hMc hK hCq
  have hP0 := h.P0
  have ha0 := h.a0
  have hZ := cutM_le hMc h
  have hZ0 : 0 ≤ Mc * log P := mul_nonneg (by linarith) h.logP0
  have hδ := cond_delta hMc h hK hCq hPbig
  set δ := Cq * a ^ 6 / P * (1 + Mc * log P) with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  have hc := innerC0_bounds
  have habs : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hδb := delta_le hMc h hCq
  have h2 : 1 / 2 + (6 + |innerC0| + Mc * log P) + δ ≤ 11 * Mc * (a + 1) := by nlinarith
  have h3 : 2 * (Mc * log P) ≤ 2 * Mc * (a + 1) := by nlinarith
  have h1 : 2 * (Mc * log P) * (δ * (1 / 2 + (6 + |innerC0| + Mc * log P) + δ)) ≤
      22 * (Mc ^ 3 * Cq) * (a + 1) ^ 9 / P := by
    calc 2 * (Mc * log P) * (δ * (1 / 2 + (6 + |innerC0| + Mc * log P) + δ)) ≤
          (2 * Mc * (a + 1)) * ((Mc * Cq * (a + 1) ^ 7 / P) * (11 * Mc * (a + 1))) := by
          apply mul_le_mul h3 _ (by positivity) (by positivity)
          exact mul_le_mul hδb h2 (by positivity) (by positivity)
      _ = 22 * (Mc ^ 3 * Cq) * (a + 1) ^ 9 / P := by ring
  exact thmB_small (k := 9) hMc hK hCq ha0.le hP0 hPbig (by norm_num) h1 (by linarith)
    (by have : (0 : ℝ) ≤ Mc := by linarith
        positivity) (by norm_num)

lemma cond_hCV (hMc : 100 ≤ Mc) (h : Regime a ν P) :
    (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Mc * log P / √2)) ≤ 1 / 16 := by
  have hP0 := h.P0
  have h1 := CV_le
  have h2 : exp (-(Mc * log P / √2)) ≤ exp (-(100 * log P / √2)) := by
    apply exp_le_exp.mpr
    have := cutM_ge hMc h.logP0
    have hs : 0 < √2 := by positivity
    have : 100 * log P / √2 ≤ Mc * log P / √2 := div_le_div_of_nonneg_right this hs.le
    linarith
  have h3 := exp_cutsqrt2 h.P1
  have hP7 : 10 ^ 7 ≤ P := h.hP
  have h4 : 60 * (1 / P ^ 2) ≤ 1 / 16 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
  calc (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Mc * log P / √2)) ≤
        60 * (1 / P ^ 2) := mul_le_mul h1 (h2.trans h3) (exp_pos _).le (by norm_num)
    _ ≤ 1 / 16 := h4

lemma cond_has (hMc : 100 ≤ Mc) (h : Regime a ν P) {K Cq : ℝ} (hK : 0 ≤ K) (hCq : 0 ≤ Cq)
    (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) : a * clStM Mc P ≤ 1 / 6 := by
  obtain ⟨hQ1, q1, -⟩ := thmBQ_facts hMc hK hCq
  have hP0 := h.P0
  have ha0 := h.a0
  have hst := clStM_le hMc h
  have hst0 := clStM_nonneg' hMc h
  have h1 : a * clStM Mc P ≤ Mc * (a + 1) ^ 2 / P := by
    calc a * clStM Mc P ≤ (a + 1) * (Mc * (a + 1) / P) :=
          mul_le_mul (by linarith) hst hst0 (by linarith)
      _ = Mc * (a + 1) ^ 2 / P := by ring
  exact thmB_small (k := 2) hMc hK hCq ha0.le hP0 hPbig (by norm_num) h1 (by linarith)
    (by linarith) (by norm_num)

lemma cond_fsmall (hMc : 100 ≤ Mc) (h : Regime a ν P) :
    23 * exp (-((Mc * log P - 20) / 50)) ≤ 1 / 2 := by
  have hP0 := h.P0
  have hP7 : 10 ^ 7 ≤ P := h.hP
  have h1 : exp (-((Mc * log P - 20) / 50)) ≤ exp (-((100 * log P - 20) / 50)) := by
    apply exp_le_exp.mpr
    have := cutM_ge hMc h.logP0
    linarith
  rw [exp_cut50 hP0] at h1
  have he := exp_two_fifths_le
  have h2 : exp (2 / 5) / P ^ 2 ≤ (3 / 2) / P ^ 2 :=
    div_le_div_of_nonneg_right he (by positivity)
  have h3 : 23 * ((3 / 2) / P ^ 2) ≤ 1 / 2 := by
    rw [show 23 * ((3 / 2) / P ^ 2) = (69 / 2) / P ^ 2 by ring, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

lemma cond_P (h : Regime a ν P) : 5 * a ^ 2 ≤ 12 * P ^ 2 ∧ 80 * a ≤ 3 * P ∧ 40 * a ≤ P := by
  have ha0 := h.a0
  have hA1 : 1 ≤ a + 1 := by linarith
  have hAP := h.AP
  have h1 : a ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ ha0.le (by linarith) 2
  have hA12 : a + 1 ≤ (a + 1) ^ 12 := le_self_pow₀ hA1 (by norm_num)
  have hPA := h.hPA
  refine ⟨by linarith [sq_nonneg P], by linarith, by linarith⟩

/-- **The closing conditions for every `|λ| ≤ a/16`** at the strip width `Mc ≥ 100`: once
`P ≥ D_M(a + 1)¹²`, all the smallness hypotheses of `weak_direct_inputsM`,
`actual_strip_closeM` and `burning_from_inputsM` hold. -/
theorem thmB_conditionsM (hMc : 100 ≤ Mc) (h : Regime a ν P) (hcut : Mc * log P + 2 ≤ P / 2)
    {K Cq lam : ℝ} (hK : 0 ≤ K) (hCq : 0 ≤ Cq) (hlam : |lam| ≤ a / 16)
    (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) :
    clα₁M Mc a ν P ≤ 1 / 4 ∧
    4 * clα₂M Mc a ν P Cq + 2 * clα₃M Mc P ≤ 1 ∧
    36 * clKapM Mc P K * clα₂M Mc a ν P Cq + 17 * clKapM Mc P K * clα₃M Mc P +
      clα₄M Mc P K ≤ 1 / 2 ∧
    clCwM Mc a ν P * clC2M Mc a ν P K lam + (1 + 1 / a) * clThvM Mc a ν P lam ≤ 1 / 2 ∧
    2 * (Mc * log P) * (Cq * a ^ 6 / P * (1 + Mc * log P) *
      (1 / 2 + (6 + |innerC0| + Mc * log P) + Cq * a ^ 6 / P * (1 + Mc * log P))) ≤ 1 / 16 ∧
    (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Mc * log P / √2)) ≤ 1 / 16 ∧
    a * clStM Mc P ≤ 1 / 6 ∧ 5 * a ^ 2 ≤ 12 * P ^ 2 ∧ 80 * a ≤ 3 * P ∧ 40 * a ≤ P ∧
    23 * exp (-((Mc * log P - 20) / 50)) ≤ 1 / 2 ∧
    Cq * a ^ 6 / P * (1 + Mc * log P) ≤ 1 := by
  obtain ⟨p1, p2, p3⟩ := cond_P h
  exact ⟨cond_α₁ hMc h hK hCq hPbig, cond_α23 hMc h hcut hK hCq hPbig,
    cond_θ hMc h hcut hK hCq hPbig, cond_θw hMc h hcut hK hCq hlam hPbig,
    cond_hc hMc h hK hCq hPbig, cond_hCV hMc h, cond_has hMc h hK hCq hPbig, p1, p2, p3,
    cond_fsmall hMc h, cond_delta hMc h hK hCq hPbig⟩

end ThmBCond

end ThermoBlowup
