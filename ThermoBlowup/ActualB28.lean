/-
Copyright (c) 2026. All rights reserved.

Corollary `directv4:cor:239` for the actual amplitude row, part 5: the arithmetic of the three
pieces and the bound `∫_0^∞ mEς² ≤ 5·10¹³(1 + M₁₀)R¹¹μ²` under `FinHyp`.
-/
import ThermoBlowup.ActualB27

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

section Arith

/-- The cold piece: `E_c(1 + L)²·2N² ≤ 18R²μ²`. -/
lemma Tc_arith {Cq μ P R Np L Ec : ℝ} (hCq : 0 ≤ Cq) (hCqR : Cq ≤ R) (hμ : 0 < μ)
    (hP : 10 ^ 40 ≤ P) (hμge : 1 / (10 ^ 5 * P ^ 2) ≤ μ) (hEc : Ec ≤ Cq * μ / P ^ 90)
    (hEc0 : 0 ≤ Ec) (hL0 : 0 ≤ L) (hL : L ≤ 2) (hNp : 1 + Np ^ 2 ≤ R) :
    Ec * (1 + L) ^ 2 * (2 * Np ^ 2) ≤ 18 * R ^ 2 * μ ^ 2 := by
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hR0 : 0 ≤ R := by nlinarith [sq_nonneg Np]
  -- `1 ≤ μP⁹⁰`
  have h1 : 1 ≤ 10 ^ 5 * P ^ 2 * μ := by
    rw [div_le_iff₀ (by positivity)] at hμge; linarith
  have h2 : 10 ^ 5 * P ^ 2 ≤ P ^ 90 := by
    have h3 : (10 : ℝ) ^ 5 ≤ P ^ 88 := by
      calc (10 : ℝ) ^ 5 ≤ 10 ^ 40 := by norm_num
        _ ≤ P := hP
        _ = P ^ 1 := (pow_one P).symm
        _ ≤ P ^ 88 := pow_le_pow_right₀ hP1 (by norm_num)
    have := mul_le_mul_of_nonneg_right h3 (sq_nonneg P)
    linarith [show P ^ 88 * P ^ 2 = P ^ 90 by ring]
  have h4 : 1 ≤ μ * P ^ 90 := by
    have := mul_le_mul_of_nonneg_right h2 hμ.le
    linarith [show 10 ^ 5 * P ^ 2 * μ = μ * (10 ^ 5 * P ^ 2) by ring]
  have h5 : Cq * μ / P ^ 90 ≤ R * μ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have k1 : Cq * μ ≤ Cq * μ * (μ * P ^ 90) := le_mul_of_one_le_right (by positivity) h4
    have k2 : Cq * μ * (μ * P ^ 90) ≤ R * μ ^ 2 * P ^ 90 := by
      have := mul_le_mul_of_nonneg_right hCqR (by positivity : (0 : ℝ) ≤ μ ^ 2 * P ^ 90)
      linarith [show Cq * μ * (μ * P ^ 90) = Cq * (μ ^ 2 * P ^ 90) by ring,
        show R * μ ^ 2 * P ^ 90 = R * (μ ^ 2 * P ^ 90) by ring]
    linarith
  have h6 : (1 + L) ^ 2 ≤ 9 := by nlinarith
  have h7 : 2 * Np ^ 2 ≤ 2 * R := by nlinarith [sq_nonneg Np]
  have h8 : Ec * (1 + L) ^ 2 ≤ R * μ ^ 2 * 9 :=
    mul_le_mul (hEc.trans h5) h6 (sq_nonneg _) (by positivity)
  have h9 : Ec * (1 + L) ^ 2 * (2 * Np ^ 2) ≤ R * μ ^ 2 * 9 * (2 * R) :=
    mul_le_mul h8 h7 (by positivity) (by positivity)
  linarith [show R * μ ^ 2 * 9 * (2 * R) = 18 * R ^ 2 * μ ^ 2 by ring]

/-- The strip piece: `(3m(1)/2)(νP²/2)Σ̄²(200 log P/P) ≤ 1.7·10¹⁰R⁹μ²`. -/
lemma Ts_arith {ν g P lP a S R μ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hg : 0 ≤ g)
    (hPg : P * g ≤ 120 * a ^ 2) (hP : 0 < P) (hlP0 : 0 ≤ lP) (hlP : lP ≤ a) (ha : 0 ≤ a)
    (hS0 : 0 ≤ S) (hS : S ≤ 961 * R ^ 4 * μ) (hR : (a + 1) ^ 3 ≤ R) (hμ : 0 ≤ μ) :
    3 / 2 * g * (ν * P ^ 2 / 2) * S ^ 2 * (200 * lP / P) ≤ 1.7 * 10 ^ 10 * R ^ 9 * μ ^ 2 := by
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  have e1 : 3 / 2 * g * (ν * P ^ 2 / 2) * S ^ 2 * (200 * lP / P) =
      150 * ν * (P * g) * lP * S ^ 2 := by field_simp; ring
  rw [e1]
  have k1 : ν * (P * g) ≤ 1 * (120 * a ^ 2) :=
    mul_le_mul hν1 hPg (by positivity) zero_le_one
  have k2 : ν * (P * g) * lP ≤ 120 * a ^ 2 * a :=
    mul_le_mul (by linarith) hlP hlP0 (by positivity)
  have k3 : 120 * a ^ 2 * a ≤ 120 * (a + 1) ^ 3 := by
    have : a ^ 3 ≤ (a + 1) ^ 3 := pow_le_pow_left₀ ha (by linarith) 3
    nlinarith
  have k4 : S ^ 2 ≤ (961 * R ^ 4 * μ) ^ 2 := pow_le_pow_left₀ hS0 hS 2
  have k5 : 150 * ν * (P * g) * lP * S ^ 2 ≤ 150 * (120 * (a + 1) ^ 3) * (961 * R ^ 4 * μ) ^ 2 := by
    have := mul_le_mul (k2.trans k3) k4 (sq_nonneg _) (by positivity)
    nlinarith
  have k6 : 150 * (120 * (a + 1) ^ 3) * (961 * R ^ 4 * μ) ^ 2 ≤
      150 * (120 * R) * (961 * R ^ 4 * μ) ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith
  have e2 : 150 * (120 * R) * (961 * R ^ 4 * μ) ^ 2 = 1.6623378 * 10 ^ 10 * R ^ 9 * μ ^ 2 := by
    ring
  have k7 : 1.6623378 * 10 ^ 10 * R ^ 9 * μ ^ 2 ≤ 1.7 * 10 ^ 10 * R ^ 9 * μ ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith

/-- The hot piece: `c_hN₀(Σ̄² + K̄²P) ≤ 4·10¹³(1 + M₁₀)R¹¹μ²`. -/
lemma Th_arith {ν a M S Kb P R μ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hS0 : 0 ≤ S) (hS : S ≤ 961 * R ^ 4 * μ) (hK0 : 0 ≤ Kb) (hK : Kb ≤ R ^ 5 * μ / P)
    (hP : 1 ≤ P) (hR1 : 1 ≤ R) (hR : (a + 1) ^ 2 ≤ R) (hμ : 0 ≤ μ) :
    (3 * ν / 2 * (20 + 2 * 3 ^ 10 + 1) + ν) * (240 * a ^ 2 * (1 + M) + 2) *
        (S ^ 2 + Kb ^ 2 * P) ≤ 4 * 10 ^ 13 * (1 + M) * R ^ 11 * μ ^ 2 := by
  have hP0 : 0 < P := by linarith
  have hR0 : 0 ≤ R := by linarith
  have c1 : 3 * ν / 2 * (20 + 2 * 3 ^ 10 + 1) + ν ≤ 177180 := by nlinarith
  have c0 : 0 ≤ 3 * ν / 2 * (20 + 2 * 3 ^ 10 + 1) + ν := by positivity
  have n1 : 240 * a ^ 2 * (1 + M) + 2 ≤ 242 * ((a + 1) ^ 2 * (1 + M)) := by
    have h1 : a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha (by linarith) 2
    have h2 : 1 ≤ (a + 1) ^ 2 := one_le_pow₀ (by linarith)
    have h3 : 1 ≤ 1 + M := by linarith
    have h4 : 1 ≤ (a + 1) ^ 2 * (1 + M) := one_le_mul_of_one_le_of_one_le h2 h3
    have h5 : 240 * a ^ 2 * (1 + M) ≤ 240 * ((a + 1) ^ 2 * (1 + M)) := by
      have := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + M)
      nlinarith
    linarith
  have n0 : 0 ≤ 240 * a ^ 2 * (1 + M) + 2 := by positivity
  have s1 : S ^ 2 ≤ 923521 * R ^ 8 * μ ^ 2 := by
    have := pow_le_pow_left₀ hS0 hS 2
    linarith [show (961 * R ^ 4 * μ) ^ 2 = 923521 * R ^ 8 * μ ^ 2 by ring]
  have s2 : Kb ^ 2 * P ≤ R ^ 10 * μ ^ 2 := by
    have h1 : Kb ^ 2 ≤ (R ^ 5 * μ / P) ^ 2 := pow_le_pow_left₀ hK0 hK 2
    have h2 : (R ^ 5 * μ / P) ^ 2 * P = R ^ 10 * μ ^ 2 / P := by field_simp
    have h3 : R ^ 10 * μ ^ 2 / P ≤ R ^ 10 * μ ^ 2 := div_le_self (by positivity) hP
    have := mul_le_mul_of_nonneg_right h1 hP0.le
    linarith
  have s3 : S ^ 2 + Kb ^ 2 * P ≤ 923522 * R ^ 10 * μ ^ 2 := by
    have h1 : R ^ 8 ≤ R ^ 10 := pow_le_pow_right₀ hR1 (by norm_num)
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 923521 * μ ^ 2)
    nlinarith
  have s0 : 0 ≤ S ^ 2 + Kb ^ 2 * P := by positivity
  have k1 : (3 * ν / 2 * (20 + 2 * 3 ^ 10 + 1) + ν) * (240 * a ^ 2 * (1 + M) + 2) ≤
      177180 * (242 * ((a + 1) ^ 2 * (1 + M))) := mul_le_mul c1 n1 n0 (by norm_num)
  have k2 := mul_le_mul k1 s3 s0 (by positivity)
  have k3 : 177180 * (242 * ((a + 1) ^ 2 * (1 + M))) * (923522 * R ^ 10 * μ ^ 2) ≤
      177180 * (242 * (R * (1 + M))) * (923522 * R ^ 10 * μ ^ 2) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul_of_nonneg_right hR (by linarith)
  have e : 177180 * (242 * (R * (1 + M))) * (923522 * R ^ 10 * μ ^ 2) =
      3.959836996632 * 10 ^ 13 * (1 + M) * R ^ 11 * μ ^ 2 := by ring
  have k4 : 3.959836996632 * 10 ^ 13 * (1 + M) * R ^ 11 * μ ^ 2 ≤
      4 * 10 ^ 13 * (1 + M) * R ^ 11 * μ ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
  linarith

end Arith


section BurnCore

variable {a ν lam μ P Cq K KA KN Np : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

/-- `18R²μ² + 1.7·10¹⁰R⁹μ² + 4·10¹³(1 + M)R¹¹μ² ≤ 5·10¹³(1 + M)R¹¹μ²`. -/
lemma burn_total {R μ M : ℝ} (hR1 : 1 ≤ R) (hM : 0 ≤ M) :
    18 * R ^ 2 * μ ^ 2 + 1.7 * 10 ^ 10 * R ^ 9 * μ ^ 2 + 4 * 10 ^ 13 * (1 + M) * R ^ 11 * μ ^ 2 ≤
      5 * 10 ^ 13 * (1 + M) * R ^ 11 * μ ^ 2 := by
  have h2 : R ^ 2 ≤ R ^ 11 := pow_le_pow_right₀ hR1 (by norm_num)
  have h9 : R ^ 9 ≤ R ^ 11 := pow_le_pow_right₀ hR1 (by norm_num)
  have hμ2 := sq_nonneg μ
  have hR11 : 0 ≤ R ^ 11 := by positivity
  have k1 : 18 * R ^ 2 * μ ^ 2 ≤ 18 * R ^ 11 * μ ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ hμ2; linarith
  have k2 : 1.7 * 10 ^ 10 * R ^ 9 * μ ^ 2 ≤ 1.7 * 10 ^ 10 * R ^ 11 * μ ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ hμ2; linarith
  have k3 : (18 + 1.7 * 10 ^ 10) * R ^ 11 * μ ^ 2 ≤ 10 ^ 13 * (1 + M) * R ^ 11 * μ ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ hμ2
    apply mul_le_mul_of_nonneg_right _ hR11
    nlinarith
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **Corollary `directv4:cor:239` for one actual amplitude row** (under `FinHyp` and the two
thresholds in `a`): `∫_0^∞ mEς² ≤ 5·10¹³(1 + M₁₀)R¹¹μ²`, i.e. `‖C_r^*ψ‖ ≤ N(a)μ`. -/
theorem actual_burning_core (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v')
    (FH : FinHyp a ν μ P Cq K KA KN lam Np)
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2)
    (hK : ∀ (Z Rt : ℝ) (ς ς' r : ℝ → ℝ), 20 ≤ Z →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς (ς' η) η) →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς' (stripQ η * ς η + r η) η) →
      (∀ η ∈ Icc (-Z) Z, |r η| ≤ Rt) →
      ∀ η ∈ Icc (-Z) Z,
        |ς η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1 η| ≤
            K * (1 + η ^ 2) * (Rt + |ς Z| + |ς' Z|) ∧
        |ς' η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1' η| ≤
            K * (1 + |η|) * (Rt + |ς Z| + |ς' Z|))
    (haν : 2 + 400 / (ν⁻¹ - 1) ≤ a) :
    IntegrableOn (fun x => gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2) (Ioi 0) ∧
      ∫ x in Ioi 0, gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2 ≤
        5 * 10 ^ 13 * (1 + clM10) * finR a Cq K KA KN ^ 11 * μ ^ 2 := by
  have hreg := FH.regime
  obtain ⟨hC₀μ, hlam1, hlama, hℓ, -⟩ := FH.misc
  obtain ⟨hα₁, hα23, hθ, hθv, hc, hCV, has, hP5, hPa, hfsmall, -⟩ :=
    coef_conditions hreg FH.hK FH.hCq hlam1 FH.hPD
  obtain ⟨hcond, hcond2, hcond3, hcond4⟩ :=
    nu_conditions FH.hν1 FH.hν2 FH.ha haν FH.μ0.le FH.μ1
  have hC₀0 : 0 ≤ 1 + KA * (a + 1) ^ 21 := by have := FH.hKA; have := FH.A1; positivity
  have hP40 : 40 * a ≤ P := by
    have h1 := FH.Pbig'
    have hA := FH.A1
    have h2 : a ≤ (a + 1) ^ 30 := by
      have : a ≤ a + 1 := by linarith
      have h3 : a + 1 ≤ (a + 1) ^ 30 := by
        calc a + 1 = (a + 1) ^ 1 := (pow_one _).symm
          _ ≤ (a + 1) ^ 30 := pow_le_pow_right₀ hA (by norm_num)
      linarith
    have h4 : 40 * a ≤ 10 ^ 40 * (a + 1) ^ 30 := by
      have : 0 ≤ (a + 1) ^ 30 := by positivity
      nlinarith
    linarith
  obtain ⟨hint, hb⟩ := actual_burning R H G FH.hNp0 hu hu2 hv hv2 FH.hK hK hC₀0 hℓ hC₀μ hlama
    FH.μ1 hcond hcond2 hcond3 hcond4 hfsmall hc hCV has hP5 hPa hα₁ hθ hα23 hθv hP40
  refine ⟨hint, hb.trans ?_⟩
  obtain ⟨hG0, hG⟩ := FH.SgB_le
  obtain ⟨hKb0, hKb⟩ := FH.Kbar_le
  obtain ⟨hR1, -, -, -, hN, hCqR, -, -⟩ := FH.R_bounds
  have hR3 := FH.R_poly (k := 3) (by norm_num)
  have hR2 := FH.R_poly (k := 2) (by norm_num)
  have hA := FH.A1
  have hR3' : (a + 1) ^ 3 ≤ finR a Cq K KA KN := by
    have : (a + 1) ^ 3 ≤ 10 ^ 14 * (a + 1) ^ 3 := le_mul_of_one_le_left (by positivity) (by norm_num)
    linarith
  have hR2' : (a + 1) ^ 2 ≤ finR a Cq K KA KN := by
    have : (a + 1) ^ 2 ≤ 10 ^ 14 * (a + 1) ^ 2 := le_mul_of_one_le_left (by positivity) (by norm_num)
    linarith
  have hEc0 : 0 ≤ Cq * P ^ 2 * exp (-(100 * log P)) := by have := FH.hCq; positivity
  have hL0 : 0 ≤ ν⁻¹ := by linarith [FH.L1]
  have tc := Tc_arith FH.hCq (by linarith) FH.μ0 FH.P1 FH.μ_ge FH.Ec_le hEc0 hL0 FH.L2 hN
  have hP0 := FH.P0
  have hlog0 : 0 ≤ log P := Real.log_nonneg (by linarith [FH.P1])
  have hloga : log P ≤ a := by
    have := Real.log_le_log hP0 FH.hPa.2
    rwa [Real.log_exp] at this
  have hg1 : gw a 1 = exp (-(a / 2)) := by unfold gw; congr 1; ring
  have hPg : P * gw a 1 ≤ 120 * a ^ 2 := by rw [hg1]; exact FH.hm1.2
  have ts := Ts_arith FH.ν0.le (by linarith [FH.hν2]) (gw_pos a 1).le hPg hP0 hlog0 hloga
    FH.a0.le hG0 hG hR3' FH.μ0.le
  have th := Th_arith FH.ν0.le (by linarith [FH.hν2]) FH.a0.le clM10_nonneg hG0 hG hKb0 hKb
    (by linarith [FH.P1]) hR1 hR2' FH.μ0.le
  have tot := burn_total (μ := μ) hR1 clM10_nonneg
  linarith

/-- `R¹¹ = 10¹⁵⁴W¹¹(a + 1)⁷¹⁵`. -/
lemma pow11_aux (x y z w B : ℝ) :
    (10 ^ 14 * x * y ^ 2 * z * w * B ^ 65) ^ 11 = 10 ^ 154 * (x * y ^ 2 * z * w) ^ 11 * B ^ 715 := by
  ring

lemma assoc6 (c T W B m : ℝ) : c * (T * W * B) * m = c * T * W * B * m := by ring

/-- **The constant of the burning row**:
`5·10¹³(1 + M₁₀)R¹¹μ² = 5·10¹³(1 + M₁₀)10¹⁵⁴W¹¹(a + 1)⁷¹⁵μ²`. -/
lemma burn_constant (a Cq K KA KN μ : ℝ) :
    5 * 10 ^ 13 * (1 + clM10) * finR a Cq K KA KN ^ 11 * μ ^ 2 =
      5 * 10 ^ 13 * (1 + clM10) * 10 ^ 154 *
        ((1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (1 + K)) ^ 11 * (a + 1) ^ 715 * μ ^ 2 := by
  have e3 : finR a Cq K KA KN ^ 11 =
      10 ^ 154 * ((1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (1 + K)) ^ 11 * (a + 1) ^ 715 := by
    unfold finR; exact pow11_aux _ _ _ _ _
  rw [e3]
  exact assoc6 _ _ _ _ _

end BurnCore

end ThermoBlowup
