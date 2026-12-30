/-
Copyright (c) 2026. All rights reserved.

The weak (stable) central row, part 8: the arithmetic of the weak burning bound and
`weak_burning_core`: `∫_0^∞mEς² ≤ 10⁷⁸(1 + M₁₀)(1 + M₄)²(1 + K_S)²R¹⁷/P²` (Theorem
`directv4:thm:B`(b) and Corollary `directv4:cor:239` for a row with `|λ| ≤ K_S(a + 1)⁶/P`).
-/
import ThermoBlowup.ActualW7

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

section WeakArith

/-- The strip piece for the weak row. -/
lemma TsW_arith {ν g P lP a S R Y : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hg : 0 ≤ g)
    (hPg : P * g ≤ 120 * a ^ 2) (hP : 0 < P) (hlP0 : 0 ≤ lP) (hlP : lP ≤ a) (ha : 0 ≤ a)
    (hS0 : 0 ≤ S) (hS : S ≤ Y / P) (hR : (a + 1) ^ 3 ≤ R) :
    3 / 2 * g * (ν * P ^ 2 / 2) * S ^ 2 * (200 * lP / P) ≤ 18000 * R * Y ^ 2 / P ^ 2 := by
  have e1 : 3 / 2 * g * (ν * P ^ 2 / 2) * S ^ 2 * (200 * lP / P) =
      150 * ν * (P * g) * lP * S ^ 2 := by field_simp; ring
  rw [e1]
  have k1 : ν * (P * g) ≤ 1 * (120 * a ^ 2) := mul_le_mul hν1 hPg (by positivity) zero_le_one
  have k2 : ν * (P * g) * lP ≤ 120 * a ^ 2 * a := mul_le_mul (by linarith) hlP hlP0 (by positivity)
  have k3 : 120 * a ^ 2 * a ≤ 120 * R := by
    have : a ^ 3 ≤ (a + 1) ^ 3 := pow_le_pow_left₀ ha (by linarith) 3
    nlinarith
  have hY0 : 0 ≤ Y / P := le_trans hS0 hS
  have k4 : S ^ 2 ≤ (Y / P) ^ 2 := pow_le_pow_left₀ hS0 hS 2
  have k5 : ν * (P * g) * lP * S ^ 2 ≤ 120 * R * (Y / P) ^ 2 :=
    mul_le_mul (k2.trans k3) k4 (sq_nonneg _) (by nlinarith)
  have e2 : 150 * (120 * R * (Y / P) ^ 2) = 18000 * R * Y ^ 2 / P ^ 2 := by field_simp; ring
  nlinarith

/-- The hot piece for the weak row. -/
lemma ThW_arith {ν a M S Kb P R Y Z : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hS0 : 0 ≤ S) (hS : S ≤ Y / P) (hK0 : 0 ≤ Kb) (hK : Kb ≤ Z / (P * √P)) (hP : 1 ≤ P)
    (hR : (a + 1) ^ 2 ≤ R) :
    (3 * ν / 2 * (20 + 2 * 3 ^ 10 + 1) + ν) * (240 * a ^ 2 * (1 + M) + 2) *
        (S ^ 2 + Kb ^ 2 * P) ≤ 4.3 * 10 ^ 7 * (1 + M) * R * (Y ^ 2 + Z ^ 2) / P ^ 2 := by
  have hP0 : 0 < P := by linarith
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  have c1 : 3 * ν / 2 * (20 + 2 * 3 ^ 10 + 1) + ν ≤ 177180 := by nlinarith
  have c0 : 0 ≤ 3 * ν / 2 * (20 + 2 * 3 ^ 10 + 1) + ν := by positivity
  have n1 : 240 * a ^ 2 * (1 + M) + 2 ≤ 242 * (R * (1 + M)) := by
    have h1 : a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha (by linarith) 2
    have h2 : 1 ≤ (a + 1) ^ 2 := one_le_pow₀ (by linarith)
    have h3 : 1 ≤ 1 + M := by linarith
    have h4 : (a + 1) ^ 2 * (1 + M) ≤ R * (1 + M) := mul_le_mul_of_nonneg_right hR (by linarith)
    have h5 : 1 ≤ (a + 1) ^ 2 * (1 + M) := one_le_mul_of_one_le_of_one_le h2 h3
    have h6 : 240 * a ^ 2 * (1 + M) ≤ 240 * ((a + 1) ^ 2 * (1 + M)) := by
      have := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + M)
      nlinarith
    linarith
  have n0 : 0 ≤ 240 * a ^ 2 * (1 + M) + 2 := by positivity
  have hY : 0 ≤ Y / P := le_trans hS0 hS
  have s1 : S ^ 2 ≤ Y ^ 2 / P ^ 2 := by
    have := pow_le_pow_left₀ hS0 hS 2
    rwa [div_pow] at this
  have hss : √P * √P = P := Real.mul_self_sqrt hP0.le
  have s2 : Kb ^ 2 * P ≤ Z ^ 2 / P ^ 2 := by
    have h1 : Kb ^ 2 ≤ (Z / (P * √P)) ^ 2 := pow_le_pow_left₀ hK0 hK 2
    have h2 : (Z / (P * √P)) ^ 2 * P = Z ^ 2 / P ^ 2 := by
      rw [div_pow, mul_pow, sq (√P), hss]; field_simp
    have := mul_le_mul_of_nonneg_right h1 hP0.le
    linarith
  have s3 : S ^ 2 + Kb ^ 2 * P ≤ (Y ^ 2 + Z ^ 2) / P ^ 2 := by rw [add_div]; linarith
  have s0 : 0 ≤ S ^ 2 + Kb ^ 2 * P := by positivity
  have k1 : (3 * ν / 2 * (20 + 2 * 3 ^ 10 + 1) + ν) * (240 * a ^ 2 * (1 + M) + 2) ≤
      177180 * (242 * (R * (1 + M))) := mul_le_mul c1 n1 n0 (by norm_num)
  have k2 := mul_le_mul k1 s3 s0 (by positivity)
  have e : 177180 * (242 * (R * (1 + M))) * ((Y ^ 2 + Z ^ 2) / P ^ 2) =
      4.287756 * 10 ^ 7 * (1 + M) * R * (Y ^ 2 + Z ^ 2) / P ^ 2 := by ring
  have k3 : 4.287756 * 10 ^ 7 * (1 + M) * R * (Y ^ 2 + Z ^ 2) / P ^ 2 ≤
      4.3 * 10 ^ 7 * (1 + M) * R * (Y ^ 2 + Z ^ 2) / P ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hR0
    apply mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
  linarith

/-- The total for the weak row. -/
lemma weak_total {R P A B C Tc Ts Th : ℝ} (hR : 1 ≤ R) (hP : 0 < P) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hC : 1 ≤ C)
    (hTc : Tc ≤ 1.8 * 10 ^ 11 * R ^ 4 / P ^ 2)
    (hTs : Ts ≤ 18000 * R * (1.3 * 10 ^ 28 * A * B * R ^ 7) ^ 2 / P ^ 2)
    (hTh : Th ≤ 4.3 * 10 ^ 7 * C * R * ((1.3 * 10 ^ 28 * A * B * R ^ 7) ^ 2 +
      (1.4 * 10 ^ 35 * A * B * R ^ 8) ^ 2) / P ^ 2) :
    Tc + Ts + Th ≤ 10 ^ 78 * C * A ^ 2 * B ^ 2 * R ^ 17 / P ^ 2 := by
  have hR0 : 0 ≤ R := by linarith
  have hAB : 1 ≤ A ^ 2 * B ^ 2 := by
    have := one_le_pow₀ hA (n := 2)
    have := one_le_pow₀ hB (n := 2)
    exact one_le_mul_of_one_le_of_one_le (by assumption) (by assumption)
  have hCAB : 1 ≤ C * (A ^ 2 * B ^ 2) := one_le_mul_of_one_le_of_one_le hC hAB
  set Q := C * (A ^ 2 * B ^ 2) with hQ
  have r4 : R ^ 4 ≤ R ^ 17 := pow_le_pow_right₀ hR (by norm_num)
  have r15 : R ^ 15 ≤ R ^ 17 := pow_le_pow_right₀ hR (by norm_num)
  have m1 : R ^ 4 ≤ Q * R ^ 17 := le_trans r4 (le_mul_of_one_le_left (by positivity) hCAB)
  have m2 : A ^ 2 * B ^ 2 * R ^ 15 ≤ Q * R ^ 17 := by
    have h1 : A ^ 2 * B ^ 2 * R ^ 15 ≤ A ^ 2 * B ^ 2 * R ^ 17 :=
      mul_le_mul_of_nonneg_left r15 (by positivity)
    have h2 : A ^ 2 * B ^ 2 * R ^ 17 ≤ C * (A ^ 2 * B ^ 2) * R ^ 17 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_mul_of_one_le_left (by positivity) hC
    linarith
  have m3 : C * (A ^ 2 * B ^ 2 * R ^ 15) ≤ Q * R ^ 17 := by
    have h1 : A ^ 2 * B ^ 2 * R ^ 15 ≤ A ^ 2 * B ^ 2 * R ^ 17 :=
      mul_le_mul_of_nonneg_left r15 (by positivity)
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ C)
    linarith [show C * (A ^ 2 * B ^ 2 * R ^ 17) = Q * R ^ 17 by rw [hQ]; ring]
  have eTs : 18000 * R * (1.3 * 10 ^ 28 * A * B * R ^ 7) ^ 2 =
      3.042 * 10 ^ 60 * (A ^ 2 * B ^ 2 * R ^ 15) := by ring
  have eTh : 4.3 * 10 ^ 7 * C * R * ((1.3 * 10 ^ 28 * A * B * R ^ 7) ^ 2 +
      (1.4 * 10 ^ 35 * A * B * R ^ 8) ^ 2) =
      7.267 * 10 ^ 63 * (C * (A ^ 2 * B ^ 2 * R ^ 15)) + 8.428 * 10 ^ 77 * (Q * R ^ 17) := by
    rw [hQ]; ring
  rw [eTs] at hTs
  rw [eTh] at hTh
  have hP2 : 0 < P ^ 2 := by positivity
  have hQR0 : 0 ≤ Q * R ^ 17 := by positivity
  have hsum : Tc + Ts + Th ≤ (1.8 * 10 ^ 11 * R ^ 4 + 3.042 * 10 ^ 60 * (A ^ 2 * B ^ 2 * R ^ 15) +
      (7.267 * 10 ^ 63 * (C * (A ^ 2 * B ^ 2 * R ^ 15)) + 8.428 * 10 ^ 77 * (Q * R ^ 17))) /
        P ^ 2 := by
    rw [add_div, add_div]; linarith
  have hfin : 1.8 * 10 ^ 11 * R ^ 4 + 3.042 * 10 ^ 60 * (A ^ 2 * B ^ 2 * R ^ 15) +
      (7.267 * 10 ^ 63 * (C * (A ^ 2 * B ^ 2 * R ^ 15)) + 8.428 * 10 ^ 77 * (Q * R ^ 17)) ≤
      10 ^ 78 * (Q * R ^ 17) := by linarith
  have e : 10 ^ 78 * C * A ^ 2 * B ^ 2 * R ^ 17 = 10 ^ 78 * (Q * R ^ 17) := by rw [hQ]; ring
  rw [e]
  exact hsum.trans (div_le_div_of_nonneg_right hfin hP2.le)

end WeakArith


section WeakNonneg

variable {a ν lamS μ P Cq K KN Np : ℝ}

/-- Signs of the weak-row size constants. -/
lemma FinHyp.weak_nonneg (h : FinHyp a ν μ P Cq K 0 KN 0 Np) :
    0 ≤ clSvW a ν P Cq lamS Np K ∧
      0 ≤ clC1 a ν P K * clX a ν P Cq lamS Np + clC2 a ν P K lamS * clSvW a ν P Cq lamS Np K := by
  have hP0 := h.P0
  have hP1 : 1 ≤ P := by linarith [h.P1]
  have hX0 : 0 ≤ clX a ν P Cq lamS Np := by
    unfold clX
    have := h.hCq; have := h.ν0; have := gw_pos a 1; have := h.hNp0
    exact div_nonneg (by positivity) (by positivity)
  have hC10 : 0 ≤ clC1 a ν P K := by
    unfold clC1; have := clKap_nonneg (P := P) h.hK
    have := clβ₂_nonneg (a := a) (ν := ν) (P := P) h.a0.le h.ν0.le hP0.le
    positivity
  have hC20 : 0 ≤ clC2 a ν P K lamS := by
    unfold clC2
    have := clKap_nonneg (P := P) h.hK
    have := clγ₁_nonneg (a := a) (ν := ν) (P := P) h.a0 h.hν1 h.hν2 (by linarith)
    have := clγ₂_nonneg (a := a) (ν := ν) (P := P) (lam := lamS) h.a0 h.hν1 h.hν2 (by linarith)
    positivity
  have hSv0 : 0 ≤ clSvW a ν P Cq lamS Np K := by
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
  exact ⟨hSv0, add_nonneg (mul_nonneg hC10 hX0) (mul_nonneg hC20 hSv0)⟩

end WeakNonneg

section WeakCore

variable {a ν lamS μ P Cq K KN Np KS : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **Theorem `directv4:thm:B`(b) and Corollary `directv4:cor:239` for a row with small
eigenvalue** `|λ| ≤ K_S(a + 1)⁶/P` (the weak row): under `FinHyp` (amplitude placeholders `0`),
`∫_0^∞mEς² ≤ 10⁷⁸(1 + M₁₀)(1 + M₄)²(1 + K_S)²R¹⁷/P²`, i.e. `‖C_r^*ψ‖ ≤ N(a)/P`. -/
theorem weak_burning_core (R : RowODE a ν lamS μ E F u u' v v')
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v')
    (FH : FinHyp a ν μ P Cq K 0 KN 0 Np)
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
    (haν : 2 + 400 / (ν⁻¹ - 1) ≤ a) (hKS : 0 ≤ KS) (hPS : (1 + KS) * (a + 1) ^ 6 ≤ P)
    (hlS : |lamS| ≤ KS * (a + 1) ^ 6 / P) :
    IntegrableOn (fun x => gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2) (Ioi 0) ∧
      ∫ x in Ioi 0, gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2 ≤
        10 ^ 78 * (1 + clM10) * (1 + clM4) ^ 2 * (1 + KS) ^ 2 * finR a Cq K 0 KN ^ 17 / P ^ 2 := by
  have hreg := FH.regime
  have hl1 := FH.lamS_le hKS hPS hlS
  have hlama : |lamS| ≤ a / 16 := by linarith [FH.ha]
  obtain ⟨hα₁, hα23, hθ, -, hc, hCV, has, hP5, hPa, hfsmall, -⟩ :=
    coef_conditions hreg FH.hK FH.hCq hl1 FH.hPD
  obtain ⟨hcond, hcond2, hcond3, hcond4⟩ :=
    nu_conditions FH.hν1 FH.hν2 FH.ha haν FH.μ0.le FH.μ1
  have hθw := FH.thetaW hl1
  obtain ⟨hDI1, hDI2⟩ := weak_direct_inputs R H G FH.hNp0 hu hu2 hv hv2 FH.hK hK hlama FH.μ1
    hcond hcond2 hcond3 hcond4 hfsmall hc hCV has hP5 hPa hα₁ hθ hα23 hθw
  have hP40 : 40 * a ≤ P := by
    have h1 := FH.Pbig'
    have hA := FH.A1
    have h3 : a + 1 ≤ (a + 1) ^ 30 := by
      calc a + 1 = (a + 1) ^ 1 := (pow_one _).symm
        _ ≤ (a + 1) ^ 30 := pow_le_pow_right₀ hA (by norm_num)
    have h4 : 40 * a ≤ 10 ^ 40 * (a + 1) ^ 30 := by nlinarith
    linarith
  obtain ⟨hint, hb⟩ := burning_from_inputs R H G FH.hNp0 hu hu2 hv hv2 hDI1 hDI2 hlama FH.μ1
    hcond hcond2 hcond3 hcond4 hfsmall has hPa hP40
  refine ⟨hint, hb.trans ?_⟩
  -- the sizes
  have hSg := FH.SgbW_le hKS hPS hlS
  have hKb := FH.KbarW_le hKS hPS hlS
  obtain ⟨hR1, -, -, -, hN, hCqR, -, -⟩ := FH.R_bounds
  have hR3 := FH.R_poly (k := 3) (by norm_num)
  have hR2 := FH.R_poly (k := 2) (by norm_num)
  have hR6 := FH.R_poly (k := 6) (by norm_num)
  have hA := FH.A1
  set R' := finR a Cq K 0 KN with hR'def
  have hR3' : (a + 1) ^ 3 ≤ R' := by
    have : (a + 1) ^ 3 ≤ 10 ^ 14 * (a + 1) ^ 3 := le_mul_of_one_le_left (by positivity) (by norm_num)
    linarith
  have hR2' : (a + 1) ^ 2 ≤ R' := by
    have : (a + 1) ^ 2 ≤ 10 ^ 14 * (a + 1) ^ 2 := le_mul_of_one_le_left (by positivity) (by norm_num)
    linarith
  have hR6' : a ^ 6 ≤ R' := by
    have h1 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ FH.a0.le (by linarith) 6
    have : (a + 1) ^ 6 ≤ 10 ^ 14 * (a + 1) ^ 6 := le_mul_of_one_le_left (by positivity) (by norm_num)
    linarith
  have hP0 := FH.P0
  have hEc0 : 0 ≤ Cq * P ^ 2 * exp (-(100 * log P)) := by have := FH.hCq; positivity
  have hL0 : 0 ≤ ν⁻¹ := by linarith [FH.L1]
  -- the cold piece
  have tc := Tc_arith FH.hCq (by linarith) FH.μ0 FH.P1 FH.μ_ge FH.Ec_le hEc0 hL0 FH.L2 hN
  have hμ := FH.μ_le
  have hμR : μ ≤ 10 ^ 5 * R' / P := hμ.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hR6' (by norm_num)) hP0.le)
  have tc' : 18 * R' ^ 2 * μ ^ 2 ≤ 1.8 * 10 ^ 11 * R' ^ 4 / P ^ 2 := by
    have h1 : μ ^ 2 ≤ (10 ^ 5 * R' / P) ^ 2 := pow_le_pow_left₀ FH.μ0.le hμR 2
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 18 * R' ^ 2)
    have e : 18 * R' ^ 2 * (10 ^ 5 * R' / P) ^ 2 = 1.8 * 10 ^ 11 * R' ^ 4 / P ^ 2 := by
      field_simp; ring
    linarith
  -- the strip piece
  have hlog0 : 0 ≤ log P := Real.log_nonneg (by linarith [FH.P1])
  have hloga : log P ≤ a := by
    have := Real.log_le_log hP0 FH.hPa.2
    rwa [Real.log_exp] at this
  have hg1 : gw a 1 = exp (-(a / 2)) := by rw [gw, one_pow, mul_one, neg_div]
  have hPg : P * gw a 1 ≤ 120 * a ^ 2 := by rw [hg1]; exact FH.hm1.2
  obtain ⟨hSv0, hSg0⟩ := FH.weak_nonneg (lamS := lamS)
  have ts := TsW_arith (Y := 1.3 * 10 ^ 28 * (1 + clM4) * (1 + KS) * R' ^ 7) FH.ν0.le
    (by linarith [FH.hν2]) (gw_pos a 1).le hPg hP0 hlog0 hloga FH.a0.le hSg0 hSg hR3'
  -- the hot piece
  have hKb0 : 0 ≤ clKhS a ν P * clSvW a ν P Cq lamS Np K +
      clKhG a ν P * (clC1 a ν P K * clX a ν P Cq lamS Np +
        clC2 a ν P K lamS * clSvW a ν P Cq lamS Np K) := by
    have hkS0 := clKhS_nonneg FH.a0 FH.hν1 FH.hν2 hP0.le
    have hkG0 := clKhG_nonneg FH.a0 FH.hν1 FH.hν2 hP0.le
    exact add_nonneg (mul_nonneg hkS0 hSv0) (mul_nonneg hkG0 hSg0)
  have th := ThW_arith (Y := 1.3 * 10 ^ 28 * (1 + clM4) * (1 + KS) * R' ^ 7)
    (Z := 1.4 * 10 ^ 35 * (1 + clM4) * (1 + KS) * R' ^ 8) FH.ν0.le (by linarith [FH.hν2])
    FH.a0.le clM10_nonneg hSg0 hSg hKb0 hKb (by linarith [FH.P1]) hR2'
  have tot := weak_total (R := R') (A := 1 + clM4) (B := 1 + KS) (C := 1 + clM10) hR1 hP0
    (by linarith [clM4_nonneg]) (by linarith) (by linarith [clM10_nonneg]) (tc.trans tc')
    ts th
  exact tot

end WeakCore

end ThermoBlowup
