/-
Copyright (c) 2026. All rights reserved.

# Theorem `lowv4:theorem` for the constructed family with the error `N(a)/P`

The block error `blockErrP` (`RedBlockP.lean`) is bounded for the family scales by
`2·10⁸Λ¹⁸/P` (`blockErrP_le`, `Λ = C log P`), the tail error by `560Λ²/P` (`tailErrL1_le_P`), so
with `log P ≤ a` the reduction error is `≤ C_N a¹⁸/P ≤ a⁻³` (`reduction_error_eventually_P`). The
family theorem `lowv4_annulus_family_P` states the reduction estimate of Theorem `lowv4:theorem`
with this error, `‖US_{2ab}U⁻¹ - S₀ - c_out(2ab)u⟨v,·⟩‖ ≤ C_N a¹⁸/P` on the low annulus, together
with the two frame eigenvalues of `lowv4_annulus_family`.
-/
import ThermoBlowup.RedOpNormP
import ThermoBlowup.RedFamilyFrame

open MeasureTheory Set Filter Topology Complex Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section ErrorsP

set_option maxHeartbeats 2000000 in
/-- **The block error `blockErrP` for the family scales**: `ε_B ≤ 2·10⁸Λ¹⁸/P` (no `√P` loss). -/
lemma blockErrP_le {a P c₀ Z δ M εE Λ : ℝ} (hΛ : 1 ≤ Λ) (hP : 1 ≤ P) (ha : 64 ≤ a)
    (haΛ : a ≤ Λ) (hZ : 1 ≤ Z) (hZΛ : Z ≤ Λ) (hM0 : 0 ≤ M) (hMΛ : M ≤ Λ) (hc : |c₀| ≤ Λ)
    (hCr : Real.sqrt Crho ≤ Λ) (hCr' : Crho ≤ Λ) (hCp : Real.sqrt Cplus ≤ Λ)
    (hCv : Real.sqrt Cvv ≤ Λ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 3 * Λ ^ 7 / P)
    (hεE : 0 ≤ εE) (hεa : 2 * Real.exp a * εE ≤ 1 / P ^ 2) (hεP : εE ≤ 1 / P ^ 4)
    (he2 : Real.exp (-(Z / 2)) ≤ 1 / P ^ 2) (he23 : Real.exp (-(2 * Z / 3)) ≤ 1 / P ^ 4)
    (he3 : Real.exp (-(Z / 3)) ≤ 1 / P ^ 2) :
    blockErrP a P c₀ Z δ M (1 / 2) (1 / 9) εE (200 * M ^ 2 * (Z + |c₀|) / P) 1 ≤
      200000000 * (Λ ^ 18 / P) := by
  have hP0 : 0 < P := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have ha0 : 0 < a := by linarith
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
  have hsP1 : 1 ≤ Real.sqrt P := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hP
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP
  have hεa1 : 2 * Real.exp a * εE ≤ 1 :=
    hεa.trans (by rw [div_le_one (by positivity)]; exact hP2)
  have hD := fuelD_le hΛ hP ha haΛ hZ hZΛ hM0 hMΛ hc hCr hCp hδ0 hδ hεE hεa1 he2 he23 he3
  have hD0 : 0 ≤ fuelD a P c₀ Z δ M (1 / 2) (1 / 9) εE := by
    have := Crho_nonneg
    unfold fuelD; positivity
  simp only [blockErrP]
  set D := fuelD a P c₀ Z δ M (1 / 2) (1 / 9) εE with hDdef
  set W := 6 * (1 + Z) * Real.sqrt Crho with hWdef
  set s := 9 * a * Z / (2 * P) + δ with hsdef
  have hsC := Real.sqrt_nonneg Crho
  have hsV := Real.sqrt_nonneg Cvv
  have hCrho0 := Crho_nonneg
  have hW0 : 0 ≤ W := by rw [hWdef]; positivity
  have hW : W ≤ 12 * Λ ^ 2 := by
    have h1 : 1 + Z ≤ 2 * Λ := by linarith
    calc W = 6 * (1 + Z) * Real.sqrt Crho := rfl
      _ ≤ 6 * (2 * Λ) * Λ := by gcongr
      _ = 12 * Λ ^ 2 := by ring
  have hDb : D ≤ 40000 * Λ ^ 11 := hD.trans (div_le_self (by positivity) hP)
  have hWD : W + D ≤ 40012 * Λ ^ 11 := by
    have : Λ ^ 2 ≤ Λ ^ 11 := pow_le_pow_right₀ hΛ (by norm_num)
    linarith
  have hWD0 : 0 ≤ W + D := by linarith
  have hs0 : 0 ≤ s := by rw [hsdef]; positivity
  have hs : s ≤ 8 * Λ ^ 7 / P := by
    have h1 : 9 * a * Z / (2 * P) ≤ 5 * Λ ^ 7 / P := by
      rw [div_le_div_iff₀ (by positivity) hP0]
      have h2 : a * Z ≤ Λ ^ 7 := by
        calc a * Z ≤ Λ * Λ := by gcongr
          _ = Λ ^ 2 := by ring
          _ ≤ Λ ^ 7 := pow_le_pow_right₀ hΛ (by norm_num)
      have h3 := mul_le_mul_of_nonneg_right h2 hP0.le
      have h4 : 0 ≤ Λ ^ 7 * P := by positivity
      nlinarith
    calc s = 9 * a * Z / (2 * P) + δ := rfl
      _ ≤ 5 * Λ ^ 7 / P + 3 * Λ ^ 7 / P := add_le_add h1 hδ
      _ = 8 * Λ ^ 7 / P := by ring
  have hs2Z : Real.sqrt (2 * Z) ≤ 2 * Λ := by
    have := sqrt_le_self_of_one_le (show 1 ≤ 2 * Z by linarith); linarith
  have hk : ∀ {k : ℕ}, k ≤ 18 → Λ ^ k / P ≤ Λ ^ 18 / P := fun hk =>
    div_le_div_of_nonneg_right (pow_le_pow_right₀ hΛ hk) hP0.le
  -- the terms
  have hT1 : 2 * Real.sqrt (2 * Z) * D ≤ 160000 * (Λ ^ 18 / P) := by
    calc 2 * Real.sqrt (2 * Z) * D ≤ 2 * (2 * Λ) * (40000 * Λ ^ 11 / P) := by gcongr
      _ = 160000 * (Λ ^ 12 / P) := by ring
      _ ≤ 160000 * (Λ ^ 18 / P) :=
          mul_le_mul_of_nonneg_left (hk (by norm_num)) (by norm_num)
  have hT2 : 9 * s * Crho ≤ 72 * (Λ ^ 18 / P) := by
    calc 9 * s * Crho ≤ 9 * (8 * Λ ^ 7 / P) * Λ := by gcongr
      _ = 72 * (Λ ^ 8 / P) := by ring
      _ ≤ 72 * (Λ ^ 18 / P) :=
          mul_le_mul_of_nonneg_left (hk (by norm_num)) (by norm_num)
  have hT3 : 200 * M ^ 2 * (Z + |c₀|) / P * (W + D) * 3 ≤
      48014400 * (Λ ^ 18 / P) := by
    have hZc : Z + |c₀| ≤ 2 * Λ := by linarith
    calc 200 * M ^ 2 * (Z + |c₀|) / P * (W + D) * 3 ≤
          200 * Λ ^ 2 * (2 * Λ) / P * (40012 * Λ ^ 11) * 3 := by gcongr
      _ = 48014400 * (Λ ^ 14 / P) := by ring
      _ ≤ 48014400 * (Λ ^ 18 / P) :=
          mul_le_mul_of_nonneg_left (hk (by norm_num)) (by norm_num)
  have hT4 : 1 * ((D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv + s * Real.sqrt Cvv) * 3 +
      Real.sqrt Cvv * (6 * (M + a) * Z / P + δ)) ≤ 120057 * (Λ ^ 18 / P) := by
    have he2' : Real.exp (-(Z / 2)) ≤ 1 / P := by
      refine he2.trans ?_
      rw [div_le_div_iff₀ (by positivity) hP0]; nlinarith
    have h2Z : 2 + Z ≤ 3 * Λ := by linarith
    have hMa : M + a ≤ 2 * Λ := by linarith
    calc 1 * ((D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv + s * Real.sqrt Cvv) * 3 +
          Real.sqrt Cvv * (6 * (M + a) * Z / P + δ)) ≤
          (40000 * Λ ^ 11 / P + 2 * (3 * Λ) * (1 / P) * Λ + 8 * Λ ^ 7 / P * Λ) * 3 +
            Λ * (6 * (2 * Λ) * Λ / P + 3 * Λ ^ 7 / P) := by
          rw [one_mul]; gcongr
      _ = 120000 * (Λ ^ 11 / P) + 18 * (Λ ^ 2 / P) + 24 * (Λ ^ 8 / P) +
          12 * (Λ ^ 3 / P) + 3 * (Λ ^ 8 / P) := by ring
      _ ≤ 120000 * (Λ ^ 18 / P) + 18 * (Λ ^ 18 / P) + 24 * (Λ ^ 18 / P) +
          12 * (Λ ^ 18 / P) + 3 * (Λ ^ 18 / P) := by
          have h11 := hk (k := 11) (by norm_num)
          have h2 := hk (k := 2) (by norm_num)
          have h8 := hk (k := 8) (by norm_num)
          have h3 := hk (k := 3) (by norm_num)
          linarith
      _ = 120057 * (Λ ^ 18 / P) := by ring
  have hT6 : 5 * M * Real.sqrt P * (2 * Real.exp a * εE) * (W + D) ≤
      200060 * (Λ ^ 18 / P) := by
    have h0 : 0 ≤ 2 * Real.exp a * εE := by positivity
    have hsq : Real.sqrt P * (1 / P ^ 2) ≤ 1 / P := by
      rw [show Real.sqrt P * (1 / P ^ 2) = Real.sqrt P / P * (1 / P) by field_simp]
      have : Real.sqrt P / P ≤ 1 := by
        rw [div_le_one hP0]; exact sqrt_le_self_of_one_le hP
      have h1P : 0 ≤ 1 / P := by positivity
      nlinarith
    calc 5 * M * Real.sqrt P * (2 * Real.exp a * εE) * (W + D) ≤
          5 * Λ * (Real.sqrt P * (1 / P ^ 2)) * (40012 * Λ ^ 11) := by
          have := mul_le_mul_of_nonneg_left hεa hsP.le
          have h2 : Real.sqrt P * (2 * Real.exp a * εE) ≤ Real.sqrt P * (1 / P ^ 2) := this
          calc 5 * M * Real.sqrt P * (2 * Real.exp a * εE) * (W + D) =
              5 * M * (Real.sqrt P * (2 * Real.exp a * εE)) * (W + D) := by ring
            _ ≤ 5 * Λ * (Real.sqrt P * (1 / P ^ 2)) * (40012 * Λ ^ 11) := by gcongr
      _ ≤ 5 * Λ * (1 / P) * (40012 * Λ ^ 11) := by gcongr
      _ = 200060 * (Λ ^ 12 / P) := by ring
      _ ≤ 200060 * (Λ ^ 18 / P) :=
          mul_le_mul_of_nonneg_left (hk (by norm_num)) (by norm_num)
  have hT7 : M * εE * P ^ 3 ≤ 1 * (Λ ^ 18 / P) := by
    have h1 : M * εE * P ^ 3 ≤ Λ / P := by
      calc M * εE * P ^ 3 ≤ Λ * (1 / P ^ 4) * P ^ 3 := by gcongr
        _ = Λ / P := by field_simp
    have h2 : Λ / P ≤ Λ ^ 18 / P := by
      have := hk (k := 1) (by norm_num); simpa using this
    rw [one_mul]; exact h1.trans h2
  have hT8 : 105 * M ^ 3 * a ^ 2 * Real.sqrt (2 * Z) * (91 / 6 * Z * (W + D) / P +
      28 / (a - 3 / 2) * (2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) *
        Real.sqrt (2 * Z) + D)) ≤ 136000000 * (Λ ^ 18 / P) := by
    have h28 : 28 / (a - 3 / 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h280 : 0 ≤ 28 / (a - 3 / 2) := div_nonneg (by norm_num) (by linarith)
    have hcp := Real.sqrt_nonneg Cplus
    have he3' : Real.exp (-(Z / 3)) ≤ 1 / P := by
      refine he3.trans ?_
      rw [div_le_div_iff₀ (by positivity) hP0]; nlinarith
    have hin : 2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) + D ≤
        40020 * Λ ^ 11 / P := by
      have h3c : 3 * Real.sqrt Cplus + 2 ≤ 5 * Λ := by linarith
      calc 2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) + D ≤
            2 * (5 * Λ) * (1 / P) * (2 * Λ) + 40000 * Λ ^ 11 / P := by gcongr
        _ = 20 * Λ ^ 2 / P + 40000 * Λ ^ 11 / P := by ring
        _ ≤ 20 * Λ ^ 11 / P + 40000 * Λ ^ 11 / P := by
            have : Λ ^ 2 ≤ Λ ^ 11 := pow_le_pow_right₀ hΛ (by norm_num)
            have h' : 20 * Λ ^ 2 / P ≤ 20 * Λ ^ 11 / P :=
              div_le_div_of_nonneg_right (by linarith) hP0.le
            linarith
        _ = 40020 * Λ ^ 11 / P := by ring
    have hin0 : 0 ≤ 2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) + D := by
      positivity
    have hA : 28 / (a - 3 / 2) * (2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) *
        Real.sqrt (2 * Z) + D) ≤ 40020 * Λ ^ 12 / P := by
      have : 40020 * Λ ^ 11 / P ≤ 40020 * Λ ^ 12 / P := by
        have : Λ ^ 11 ≤ Λ ^ 12 := pow_le_pow_right₀ hΛ (by norm_num)
        exact div_le_div_of_nonneg_right (by linarith) hP0.le
      calc 28 / (a - 3 / 2) * (2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) *
            Real.sqrt (2 * Z) + D) ≤ 1 * (40020 * Λ ^ 11 / P) := by gcongr
        _ ≤ 40020 * Λ ^ 12 / P := by rw [one_mul]; exact this
    have hB : 91 / 6 * Z * (W + D) / P ≤ 606849 * Λ ^ 12 / P := by
      calc 91 / 6 * Z * (W + D) / P ≤ 91 / 6 * Λ * (40012 * Λ ^ 11) / P := by gcongr
        _ ≤ 606849 * Λ ^ 12 / P := by
            apply div_le_div_of_nonneg_right _ hP0.le
            have : 0 ≤ Λ ^ 12 := by positivity
            nlinarith
    have hC : 91 / 6 * Z * (W + D) / P + 28 / (a - 3 / 2) * (2 * (3 * Real.sqrt Cplus + 2) *
        Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) + D) ≤ 646869 * Λ ^ 12 / P := by
      calc _ ≤ 606849 * Λ ^ 12 / P + 40020 * Λ ^ 12 / P := add_le_add hB hA
        _ = 646869 * Λ ^ 12 / P := by ring
    have hC0 : 0 ≤ 91 / 6 * Z * (W + D) / P + 28 / (a - 3 / 2) * (2 * (3 * Real.sqrt Cplus + 2) *
        Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) + D) := by positivity
    have hM3 : M ^ 3 ≤ Λ ^ 3 := pow_le_pow_left₀ hM0 hMΛ 3
    have ha2 : a ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ ha0.le haΛ 2
    calc _ ≤ 105 * Λ ^ 3 * Λ ^ 2 * (2 * Λ) * (646869 * Λ ^ 12 / P) := by gcongr
      _ = 135842490 * (Λ ^ 18 / P) := by ring
      _ ≤ 136000000 * (Λ ^ 18 / P) := by gcongr; norm_num
  have hX0 : 0 ≤ Λ ^ 18 / P := by positivity
  linarith [hT1, hT2, hT3, hT4, hT6, hT7, hT8]

set_option maxHeartbeats 1000000 in
/-- **The tail error for the family scales**: `ε_T ≤ 560Λ²/P`. -/
lemma tailErrL1_le_P {a M ρi KE Kf Cf T Z₁ P Λ : ℝ} (hΛ : 1 ≤ Λ) (hP : 1 ≤ P) (ha : 64 ≤ a)
    (hM0 : 0 ≤ M) (hMΛ : M ≤ Λ) (hKE0 : 0 ≤ KE) (hKE : KE ≤ P ^ 2) (hKf0 : 0 ≤ Kf)
    (hKf : Kf ≤ P) (hCf0 : 0 ≤ Cf) (hCf : Cf ≤ Λ) (hρ0 : 0 ≤ ρi)
    (hρ : ρi ≤ 20 * P) (hT : Real.sqrt T ≤ 1 / P ^ 6)
    (he : Real.exp (-(Z₁ / 48)) ≤ 2 / P ^ 2) (hCr : Real.sqrt Crho ≤ Λ)
    (hCv : Real.sqrt Cvv ≤ Λ) :
    tailErrL1 a M ρi KE Kf Cf T Z₁ ≤ 560 * (Λ ^ 2 / P) := by
  have hP0 : 0 < P := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have ha0 : 0 < a := by linarith
  have hP2 : 1 ≤ P ^ 2 := by nlinarith
  have hP3 : 1 ≤ P ^ 3 := one_le_pow₀ hP
  unfold tailErrL1
  have h2a : 2 * M / a ≤ Λ := by
    rw [div_le_iff₀ ha0]; nlinarith
  have h1 : 3 * M * (1 + KE * Kf) + Cf * KE * (2 * M / a) ≤ 7 * Λ ^ 2 * P ^ 3 := by
    have e1 : KE * Kf ≤ P ^ 3 := by
      calc KE * Kf ≤ P ^ 2 * P := mul_le_mul hKE hKf hKf0 (by positivity)
        _ = P ^ 3 := by ring
    have e2 : 3 * M * (1 + KE * Kf) ≤ 6 * Λ * P ^ 3 := by
      have h1' : 1 + KE * Kf ≤ 2 * P ^ 3 := by linarith
      have h0 : 0 ≤ 1 + KE * Kf := by positivity
      calc 3 * M * (1 + KE * Kf) ≤ 3 * Λ * (2 * P ^ 3) := by gcongr
        _ = 6 * Λ * P ^ 3 := by ring
    have e3 : Cf * KE * (2 * M / a) ≤ Λ * P ^ 2 * Λ := by gcongr
    have e4 : Λ * P ^ 2 * Λ ≤ Λ ^ 2 * P ^ 3 := by
      have h' : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP (by norm_num)
      have := mul_le_mul_of_nonneg_left h' (sq_nonneg Λ)
      linarith
    have e5 : 6 * Λ * P ^ 3 ≤ 6 * Λ ^ 2 * P ^ 3 := by
      have h' : Λ ≤ Λ ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right h' (by positivity : (0 : ℝ) ≤ 6 * P ^ 3)
      linarith
    linarith
  have hsT := Real.sqrt_nonneg T
  have hA : (3 * M * (1 + KE * Kf) + Cf * KE * (2 * M / a)) * ρi * Real.sqrt T ≤
      140 * Λ ^ 2 / P := by
    have h0 : 0 ≤ 3 * M * (1 + KE * Kf) + Cf * KE * (2 * M / a) := by positivity
    calc (3 * M * (1 + KE * Kf) + Cf * KE * (2 * M / a)) * ρi * Real.sqrt T ≤
          (7 * Λ ^ 2 * P ^ 3) * (20 * P) * (1 / P ^ 6) := by gcongr
      _ = 140 * Λ ^ 2 / P ^ 2 := by field_simp; ring
      _ ≤ 140 * Λ ^ 2 / P := by
          gcongr
          calc P = P ^ 1 := (pow_one P).symm
            _ ≤ P ^ 2 := pow_le_pow_right₀ hP (by norm_num)
  have hB : (3 * Real.sqrt Crho + Real.sqrt Cvv + 1) * (42 * Real.exp (-(Z₁ / 48))) ≤
      420 * Λ / P := by
    have hc : 3 * Real.sqrt Crho + Real.sqrt Cvv + 1 ≤ 5 * Λ := by linarith
    have h0 : 0 ≤ 3 * Real.sqrt Crho + Real.sqrt Cvv + 1 := by positivity
    calc (3 * Real.sqrt Crho + Real.sqrt Cvv + 1) * (42 * Real.exp (-(Z₁ / 48))) ≤
          (5 * Λ) * (42 * (2 / P ^ 2)) := by gcongr
      _ = 420 * Λ / P ^ 2 := by field_simp; ring
      _ ≤ 420 * Λ / P := by
          gcongr
          calc P = P ^ 1 := (pow_one P).symm
            _ ≤ P ^ 2 := pow_le_pow_right₀ hP (by norm_num)
  have hΛ2 : Λ ≤ Λ ^ 2 := by nlinarith
  have hB' : 420 * Λ / P ≤ 420 * Λ ^ 2 / P :=
    div_le_div_of_nonneg_right (by linarith) hP0.le
  calc _ ≤ 140 * Λ ^ 2 / P + 420 * Λ / P := add_le_add hA hB
    _ ≤ 140 * Λ ^ 2 / P + 420 * Λ ^ 2 / P := by linarith
    _ = 560 * (Λ ^ 2 / P) := by ring

set_option maxHeartbeats 4000000 in
/-- **The reduction error `N(a)/P` for the family scales**: with `Z = K_Z log P`, `δ = 3Ca⁶/P`,
`ε_E = P⁻¹³`, `T = P⁻¹²` and `ρ ≤ 20P`, for `log P` large and `64 ≤ a ≤ 3 log P`, `log P ≤ a`, the
window conditions of `BlockHyp` hold, `MC_f ≤ P`, the cold suppression `P^{-(12M+30)}` is below the
cold threshold, and `ε_B + 2ε_T ≤ C_N a¹⁸/P ≤ a⁻³` (block error `blockErrP`, a fixed polynomial
over `P`). -/
theorem reduction_error_eventually_P (M c₀ C Cf KZ : ℝ) (hM : 1 ≤ M) (hKZ : 96 ≤ KZ)
    (hC : 0 ≤ C) (hCf : 0 ≤ Cf) :
    ∃ L₀ CN : ℝ, 1 ≤ L₀ ∧ 0 < CN ∧ ∀ a P ν ρi : ℝ, 0 < P → L₀ ≤ Real.log P → 64 ≤ a →
      a ≤ 3 * Real.log P → Real.log P ≤ a → ν ∈ Icc (1 / 2 : ℝ) 1 → 0 ≤ ρi → ρi ≤ 20 * P →
      (21 ≤ KZ * Real.log P ∧ |c₀| + 1 ≤ KZ * Real.log P ∧ 4 * (KZ * Real.log P) ≤ P ∧
        8 * (M + a) * (KZ * Real.log P) ≤ P ∧ 18 * a * (KZ * Real.log P) ≤ P ∧
        3 * C * a ^ 6 / P ≤ 1 / 4 ∧ 2 * Real.exp a * (1 / P ^ 13) ≤ 1 ∧
        KZ * Real.log P + 1 ≤ P ∧ 1 ≤ P ∧ M * Cf ≤ P ∧
        Real.exp (-((12 * M + 30) * Real.log P)) ≤
          1 / P ^ 13 * Real.exp (-((4 * M + 5) * a + 13)) / (2 * (1 + M + 2 * a) ^ 2)) ∧
      blockErrP a P c₀ (KZ * Real.log P) (3 * C * a ^ 6 / P) M (1 / 2) (1 / 9) (1 / P ^ 13)
          (200 * M ^ 2 * (KZ * Real.log P + |c₀|) / P) 1 +
        2 * tailErrL1 a M ρi (ν * P ^ 2 * (1 / 2)) P Cf (1 / P ^ 12) (KZ * Real.log P - 1) ≤
        CN * a ^ 18 / P ∧ CN * a ^ 18 / P ≤ 1 / a ^ 3 := by
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = KZ + M + |c₀| + C + Cf + Crho + Cvv + Cplus + 4 := ⟨_, rfl⟩
  have hCrho := Crho_nonneg
  have hCvv := Cvv_nonneg
  have hCplus := Cplus_pos
  have hCb4 : 4 ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
  have hCb0 : 0 < Cb := by linarith
  obtain ⟨L₁, hL₁⟩ := eventually_pow_le_exp_half 18 (c := 300000000 * Cb ^ 18) (by positivity)
  obtain ⟨CN, hCN⟩ : ∃ CN : ℝ, CN = 300000000 * Cb ^ 18 := ⟨_, rfl⟩
  have hCN0 : 0 < CN := by rw [hCN]; positivity
  obtain ⟨L₂, hL₂⟩ := eventually_pow_le_exp_half 21 (c := CN * 3 ^ 21) (by positivity)
  refine ⟨max (max L₁ L₂) (max 13 (|c₀| + 1)), CN,
    le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_right _ _)), hCN0,
    fun a P ν ρi hP0 hL ha ha3 hLa hν hρ0 hρ => ?_⟩
  set L := Real.log P with hLdef
  have hL13 : 13 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL1 : 1 ≤ L := by linarith
  have hLc : |c₀| + 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hLL₁ : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLL₂ : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL0 : 0 ≤ L := by linarith
  have hPexp : P = Real.exp L := (Real.exp_log hP0).symm
  have hP1 : 1 ≤ P := by rw [hPexp]; exact Real.one_le_exp hL0
  have hP2 : 2 ≤ P := by
    rw [hPexp]
    have := Real.add_one_le_exp L
    linarith
  have hsP : Real.sqrt P = Real.exp (L / 2) := by
    rw [hPexp, show L = L / 2 + L / 2 by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    ring_nf
  have hsP1 : Real.sqrt P ≤ P := sqrt_le_self_of_one_le hP1
  set Λ := Cb * L with hΛdef
  have hΛ1 : 1 ≤ Λ := by rw [hΛdef]; nlinarith
  have hΛ0 : 0 < Λ := by linarith
  have hbig : 300000000 * Λ ^ 18 ≤ Real.sqrt P := by
    rw [hsP, hΛdef, mul_pow, ← mul_assoc]; exact hL₁ L hLL₁
  -- the atoms
  have ha0 : 0 < a := by linarith
  have haΛ : a ≤ Λ := by rw [hΛdef]; nlinarith
  set Z := KZ * L with hZdef
  have hZ1 : 96 ≤ Z := by rw [hZdef]; nlinarith
  have hZΛ : Z ≤ Λ := by
    rw [hZdef, hΛdef]
    have : KZ ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    nlinarith
  have hMΛ : M ≤ Λ := by
    rw [hΛdef]
    have : M ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    nlinarith
  have hcΛ : |c₀| ≤ Λ := by
    rw [hΛdef]
    have : |c₀| ≤ Cb := by rw [hCb]; linarith
    nlinarith [abs_nonneg c₀]
  have hCΛ : C ≤ Λ := by
    rw [hΛdef]
    have : C ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    nlinarith
  have hCfΛ : Cf ≤ Λ := by
    rw [hΛdef]
    have : Cf ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    nlinarith
  have hCbΛ : Cb ≤ Λ := by rw [hΛdef]; nlinarith
  have hCrΛ : Real.sqrt Crho ≤ Λ := by
    have := sqrt_le_one_add hCrho
    have : 1 + Crho ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    linarith
  have hCrΛ' : Crho ≤ Λ := by
    have : Crho ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    linarith
  have hCpΛ : Real.sqrt Cplus ≤ Λ := by
    have := sqrt_le_one_add hCplus.le
    have : 1 + Cplus ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    linarith
  have hCvΛ : Real.sqrt Cvv ≤ Λ := by
    have := sqrt_le_one_add hCvv
    have : 1 + Cvv ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    linarith
  -- the powers of `Λ` against `√P`
  have hΛk : ∀ {k : ℕ}, k ≤ 18 → 300000000 * Λ ^ k ≤ Real.sqrt P := fun hk =>
    le_trans (by gcongr) hbig
  have hδ0 : 0 ≤ 3 * C * a ^ 6 / P := by positivity
  have hδ : 3 * C * a ^ 6 / P ≤ 3 * Λ ^ 7 / P := by
    refine div_le_div_of_nonneg_right ?_ hP0.le
    calc 3 * C * a ^ 6 = 3 * (C * a ^ 6) := by ring
      _ ≤ 3 * (Λ * Λ ^ 6) := by gcongr
      _ = 3 * Λ ^ 7 := by ring
  -- the exponentials
  have he2 : Real.exp (-(Z / 2)) ≤ 1 / P ^ 2 :=
    exp_neg_le_one_div_pow hP0 hL0 2 (by rw [hZdef]; push_cast; nlinarith)
  have he23 : Real.exp (-(2 * Z / 3)) ≤ 1 / P ^ 4 :=
    exp_neg_le_one_div_pow hP0 hL0 4 (by rw [hZdef]; push_cast; nlinarith)
  have he3 : Real.exp (-(Z / 3)) ≤ 1 / P ^ 2 :=
    exp_neg_le_one_div_pow hP0 hL0 2 (by rw [hZdef]; push_cast; nlinarith)
  have he48 : Real.exp (-((Z - 1) / 48)) ≤ 2 / P ^ 2 := by
    have e : -((Z - 1) / 48) = 1 / 48 + -(Z / 48) := by ring
    rw [e, Real.exp_add]
    have h1 : Real.exp (1 / 48) ≤ 2 := by
      have := Real.log_two_gt_d9
      calc Real.exp (1 / 48) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
        _ = 2 := Real.exp_log (by norm_num)
    have h2 : Real.exp (-(Z / 48)) ≤ 1 / P ^ 2 :=
      exp_neg_le_one_div_pow hP0 hL0 2 (by rw [hZdef]; push_cast; nlinarith)
    calc Real.exp (1 / 48) * Real.exp (-(Z / 48)) ≤ 2 * (1 / P ^ 2) := by gcongr
      _ = 2 / P ^ 2 := by ring
  have hea : Real.exp a ≤ P ^ 3 := by
    rw [hPexp, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hP9 : 2 ≤ P ^ 9 := by
    calc (2 : ℝ) ≤ P := hP2
      _ = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 9 := pow_le_pow_right₀ hP1 (by norm_num)
  have hP8 : 2 ≤ P ^ 8 := by
    calc (2 : ℝ) ≤ P := hP2
      _ = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 8 := pow_le_pow_right₀ hP1 (by norm_num)
  have hεa : 2 * Real.exp a * (1 / P ^ 13) ≤ 1 / P ^ 2 := by
    calc 2 * Real.exp a * (1 / P ^ 13) ≤ 2 * P ^ 3 * (1 / P ^ 13) := by gcongr
      _ = 2 / P ^ 8 * (1 / P ^ 2) := by field_simp
      _ ≤ 1 * (1 / P ^ 2) := by
          gcongr
          rw [div_le_one (by positivity)]; exact hP8
      _ = 1 / P ^ 2 := one_mul _
  have hεa1 : 2 * Real.exp a * (1 / P ^ 13) ≤ 1 :=
    hεa.trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ hP1)
  have hεP : 1 / P ^ 13 ≤ 1 / P ^ 4 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hP1 (by norm_num))
  have hT : Real.sqrt (1 / P ^ 12) ≤ 1 / P ^ 6 := by
    rw [show (1 : ℝ) / P ^ 12 = (1 / P ^ 6) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  -- the window
  have hw2 : ∀ {x : ℝ}, x ≤ 18 * Λ ^ 2 → x ≤ P := by
    intro x hx
    have := hΛk (k := 2) (by norm_num)
    linarith
  have hMCf : M * Cf ≤ P := by
    have h1 := hΛk (k := 2) (by norm_num)
    have h2 : M * Cf ≤ Λ * Λ := mul_le_mul hMΛ hCfΛ hCf hΛ0.le
    nlinarith
  have hcold : Real.exp (-((12 * M + 30) * L)) ≤
      1 / P ^ 13 * Real.exp (-((4 * M + 5) * a + 13)) / (2 * (1 + M + 2 * a) ^ 2) := by
    have hR0 : 0 < 1 + M + 2 * a := by linarith
    have hR2 : 2 * (1 + M + 2 * a) ^ 2 ≤ Real.exp L := by
      have h1 : 1 + M + 2 * a ≤ 4 * Λ := by linarith
      have h2 : 2 * (1 + M + 2 * a) ^ 2 ≤ 32 * Λ ^ 2 := by nlinarith
      have h3 := hΛk (k := 2) (by norm_num)
      rw [← hPexp]; nlinarith
    rw [one_div_pow_eq_exp hP0 13, ← hLdef, ← Real.exp_add, le_div_iff₀ (by positivity)]
    calc Real.exp (-((12 * M + 30) * L)) * (2 * (1 + M + 2 * a) ^ 2)
        ≤ Real.exp (-((12 * M + 30) * L)) * Real.exp L := by gcongr
      _ = Real.exp (-((12 * M + 30) * L) + L) := by rw [Real.exp_add]
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          push_cast
          nlinarith [mul_le_mul_of_nonneg_left ha3 (by linarith : (0 : ℝ) ≤ 4 * M + 5)]
  refine ⟨⟨by linarith, by rw [hZdef]; nlinarith, hw2 (by nlinarith),
    hw2 (by nlinarith), hw2 (by nlinarith), ?_, hεa1, hw2 (by nlinarith), hP1, hMCf, hcold⟩, ?_⟩
  · refine hδ.trans ?_
    rw [div_le_iff₀ hP0]
    have := hΛk (k := 7) (by norm_num)
    nlinarith
  -- the errors
  have hB := blockErrP_le (c₀ := c₀) hΛ1 hP1 ha haΛ (by linarith) hZΛ (by linarith) hMΛ hcΛ hCrΛ
    hCrΛ' hCpΛ hCvΛ hδ0 hδ (by positivity) hεa hεP he2 he23 he3
  have hKE0 : 0 ≤ ν * P ^ 2 * (1 / 2) := by have := hν.1; positivity
  have hKE : ν * P ^ 2 * (1 / 2) ≤ P ^ 2 := by
    have := hν.2; have := sq_nonneg P; nlinarith
  have hTl := tailErrL1_le_P (a := a) (M := M) (Kf := P) (Z₁ := Z - 1) hΛ1 hP1 ha (by linarith)
    hMΛ hKE0 hKE hP0.le le_rfl hCf hCfΛ hρ0 hρ hT he48 hCrΛ hCvΛ
  have hX0 : 0 ≤ Λ ^ 18 / P := by positivity
  have hΛ2 : Λ ^ 2 / P ≤ Λ ^ 18 / P :=
    div_le_div_of_nonneg_right (pow_le_pow_right₀ hΛ1 (by norm_num)) hP0.le
  have hsum : blockErrP a P c₀ Z (3 * C * a ^ 6 / P) M (1 / 2) (1 / 9) (1 / P ^ 13)
        (200 * M ^ 2 * (Z + |c₀|) / P) 1 +
      2 * tailErrL1 a M ρi (ν * P ^ 2 * (1 / 2)) P Cf (1 / P ^ 12) (Z - 1) ≤
      300000000 * (Λ ^ 18 / P) := by linarith
  have hΛa : Λ ^ 18 ≤ Cb ^ 18 * a ^ 18 := by
    rw [hΛdef, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hLa 18) (by positivity)
  refine ⟨hsum.trans ?_, ?_⟩
  · rw [hCN]
    calc 300000000 * (Λ ^ 18 / P) ≤ 300000000 * (Cb ^ 18 * a ^ 18 / P) := by gcongr
      _ = 300000000 * Cb ^ 18 * a ^ 18 / P := by ring
  · -- `C_N a²¹ ≤ C_N 3²¹ L²¹ ≤ e^{L/2} ≤ P`
    have h1 : CN * a ^ 21 ≤ CN * 3 ^ 21 * L ^ 21 := by
      have : a ^ 21 ≤ (3 * L) ^ 21 := pow_le_pow_left₀ ha0.le ha3 21
      rw [mul_pow] at this
      have := mul_le_mul_of_nonneg_left this hCN0.le
      linarith
    have h2 := hL₂ L hLL₂
    have h3 : Real.exp (L / 2) ≤ P := by
      rw [hPexp]; exact Real.exp_le_exp.mpr (by linarith)
    have h4 : CN * a ^ 21 ≤ P := by linarith
    rw [div_le_div_iff₀ hP0 (by positivity)]
    calc CN * a ^ 18 * a ^ 3 = CN * a ^ 21 := by ring
      _ ≤ P := h4
      _ = 1 * P := (one_mul P).symm



/-- `log P ≤ a` for `P ≤ 8√a e^{a/2}`, `a ≥ 400`. -/
lemma log_le_of_le_sqrt_exp {a Ps : ℝ} (ha : 400 ≤ a) (hPs0 : 0 < Ps)
    (hP : Ps ≤ 8 * Real.sqrt a * Real.exp (a / 2)) : Real.log Ps ≤ a := by
  have ha0 : 0 < a := by linarith
  have hs20 : 20 ≤ Real.sqrt a := by
    have := Real.sqrt_le_sqrt (show (20 : ℝ) ^ 2 ≤ a by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0.le
  have h8 : 8 * Real.sqrt a ≤ Real.exp (a / 2) := by
    have h := Real.add_one_le_exp (a / 2)
    nlinarith [Real.sqrt_nonneg a]
  have h1 : Ps ≤ Real.exp a := by
    calc Ps ≤ 8 * Real.sqrt a * Real.exp (a / 2) := hP
      _ ≤ Real.exp (a / 2) * Real.exp (a / 2) :=
          mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
      _ = Real.exp a := by rw [← Real.exp_add]; congr 1; ring
  calc Real.log Ps ≤ Real.log (Real.exp a) := Real.log_le_log hPs0 h1
    _ = a := Real.log_exp a

end ErrorsP

section FamilyP

set_option maxHeartbeats 8000000 in
/-- **The reduction estimate at a matching zero with the error `N(a)/P`**: as
`family_reduction_at`, with the block error `blockErrP` (`red_opnorm_P`): `lowv4:reduction` holds on
the low annulus `Ω(ρ, B)` with any error `ε` bounding `ε_B + 2ε_T`. -/
theorem family_reduction_at_P {K K' : ℝ → ℝ → ℝ} {β ν μ₀ ρ B : ℝ} {y : V5} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (hμ₀1 : μ₀ ≤ 1) (ha : 0 < y.2.2.2.1) (Pr : CoupledProfile)
    (hPE : Pr.E = profE K K' β ν y) (hPμ0 : Pr.μ ∈ Icc 0 μ₀)
    (hPF : ∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0))
    (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hPFb : ∀ x, Pr.F x ≤ 100 * ν * Pstar y.2.2.2.1 ^ 2)
    {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure y.2.2.2.1) →L[ℂ] Lp ℂ 2 (ouMeasure y.2.2.2.1)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {Cf : ℝ} (hCf0 : 0 ≤ Cf) {M M₀ : ℝ} (hM₀1 : 1 ≤ M₀) (hM₀M : M₀ ≤ M)
    (haM : 8 * M ≤ y.2.2.2.1) (hMρ : 2 ≤ M * ρ) (hMB : 2 * B ≤ M)
    (hzΦ : ∀ z : ℂ, -(y.2.2.2.1 / 16) ≤ z.re → z ≠ 0 →
      z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (hΦadj : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -(y.2.2.2.1 / 16) ≤ z.re → y.2.2.2.1 ≤ M * ‖z‖ →
      ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
        ∀ t, 0 ≤ t → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) t‖ ≤ Cf * ‖g‖)
    {ξm KN C : ℝ}
    (hΦP : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -(y.2.2.2.1 / 16) ≤ z.re → y.2.2.2.1 ≤ M * ‖z‖ → ‖Φ z‖ ≤ asmP K K' β ν y ξm)
    (hout : ∀ b ∈ lowAnnulusCl ρ B, ∀ μ ∈ Icc 0 μ₀,
      (∀ x, 1 / 2 ≤ x → serSol ν y.2.2.2.1 0 (2 * y.2.2.2.1 * b - y.2.2.2.1 - μ) x ≠ 0 ∧
        serSol 1 y.2.2.2.1 0 (2 * y.2.2.2.1 * b - y.2.2.2.1) x ≠ 0 ∧
        ‖serSol1 ν y.2.2.2.1 0 (2 * y.2.2.2.1 * b - y.2.2.2.1 - μ) x /
          serSol ν y.2.2.2.1 0 (2 * y.2.2.2.1 * b - y.2.2.2.1 - μ) x‖ ≤ M₀ ∧
        ‖serSol1 1 y.2.2.2.1 0 (2 * y.2.2.2.1 * b - y.2.2.2.1) x /
          serSol 1 y.2.2.2.1 0 (2 * y.2.2.2.1 * b - y.2.2.2.1) x‖ ≤ M₀) ∧
      ∃ gm gm1 gm2 : ℝ → ℂ, (∀ x, HasDerivAt gm (gm1 x) x) ∧ (∀ x, HasDerivAt gm1 (gm2 x) x) ∧
        (∀ x, 1 / 2 ≤ x → gm2 x + ((y.2.2.2.1 * x : ℝ) : ℂ) * gm1 x =
          (2 * y.2.2.2.1 * b - y.2.2.2.1) * gm x) ∧
        (∀ x, gm x ≠ 0) ∧ recU1 y.2.2.2.1 (2 * y.2.2.2.1 * b - y.2.2.2.1) = gm1 1 / gm 1 ∧
        (∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((y.2.2.2.1 * x : ℝ) : ℂ)‖ ≤ M₀))
    (hmax : ∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm)
    (Fa : AsmFacts K K' β ν y) (hPs0 : 0 < asmP K K' β ν y ξm) (ha64 : 64 ≤ y.2.2.2.1)
    (hPstar : Pstar y.2.2.2.1 ≤ 2 * asmP K K' β ν y ξm)
    (hrel : ∀ η, |η| ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) →
      |momQ K K' β ν y (asmP K K' β ν y ξm) η / innerQ η - 1| ≤
        C * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξm ∧
      |momF K K' β ν y (asmP K K' β ν y ξm) η / innerTheta η - 1| ≤
        C * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξm)
    (hhot : ∀ η ∈ Icc 0 (asmP K K' β ν y ξm),
      1 / 9 ≤ momQ K K' β ν y (asmP K K' β ν y ξm) η)
    (hc0 : innerC0 - asmP K K' β ν y ξm < -(KN * Real.log (asmP K K' β ν y ξm)))
    (htail : (∫ η in (innerC0 - asmP K K' β ν y ξm)..(-(KN *
        Real.log (asmP K K' β ν y ξm))),
        momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) +
      (∫ η in Ioi (KN * Real.log (asmP K K' β ν y ξm)),
        momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) ≤
      asmP K K' β ν y ξm ^ (-(13 : ℝ)))
    (hcold : ∀ ξ ∈ Icc 0 (1 + (-(KN * Real.log (asmP K K' β ν y ξm)) - innerC0) /
        asmP K K' β ν y ξm),
      Real.exp (asmW K K' β ν y ξ) ≤ asmP K K' β ν y ξm ^ (-(12 * M + 30)))
    (hKN0 : 0 < KN) (hlog1 : 1 ≤ Real.log (asmP K K' β ν y ξm))
    (hwin : 21 ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) ∧
      |innerC0| + 1 ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) ∧
      4 * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      8 * (M + y.2.2.2.1) * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      18 * y.2.2.2.1 * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      3 * C * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξm ≤ 1 / 4 ∧
      2 * Real.exp y.2.2.2.1 * (1 / asmP K K' β ν y ξm ^ 13) ≤ 1 ∧
      (KN + 96) * Real.log (asmP K K' β ν y ξm) + 1 ≤ asmP K K' β ν y ξm ∧
      1 ≤ asmP K K' β ν y ξm ∧ M * Cf ≤ asmP K K' β ν y ξm ∧
      Real.exp (-((12 * M + 30) * Real.log (asmP K K' β ν y ξm))) ≤
        1 / asmP K K' β ν y ξm ^ 13 * Real.exp (-((4 * M + 5) * y.2.2.2.1 + 13)) /
          (2 * (1 + M + 2 * y.2.2.2.1) ^ 2))
    {εr : ℝ}
    (hfin : blockErrP y.2.2.2.1 (asmP K K' β ν y ξm) innerC0
        ((KN + 96) * Real.log (asmP K K' β ν y ξm)) (3 * C * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξm)
        M (1 / 2) (1 / 9) (1 / asmP K K' β ν y ξm ^ 13)
        (200 * M ^ 2 * ((KN + 96) * Real.log (asmP K K' β ν y ξm) + |innerC0|) /
          asmP K K' β ν y ξm) 1 +
      2 * tailErrL1 y.2.2.2.1 M (10 * Pstar y.2.2.2.1) (ν * asmP K K' β ν y ξm ^ 2 * (1 / 2))
        (asmP K K' β ν y ξm) Cf (1 / asmP K K' β ν y ξm ^ 12)
        ((KN + 96) * Real.log (asmP K K' β ν y ξm) - 1) ≤ εr) :
    ∀ b ∈ lowAnnulus ρ B,
      ‖conjU (gaugeU (a := y.2.2.2.1) (c₀ := innerC0) hPs0).symm
          (schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME (Γ (2 * y.2.2.2.1 * b))
            (Φ (2 * y.2.2.2.1 * b))) -
        thresholdOp - cOut y.2.2.2.1 ν Pr.μ (2 * y.2.2.2.1 * b) • (innerSL ℂ vL).smulRight uL‖ ≤
        εr := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨hZ21, hc0Z, h4Z, hLPw, hτP, hδ14, hεEa, hZ1P, hP1, -, hcoldε⟩ := hwin
  have hM1 : 1 ≤ M := hM₀1.trans hM₀M
  set Ps := asmP K K' β ν y ξm with hPsdef
  set Z := (KN + 96) * Real.log Ps with hZdef
  have hPstar0 : 0 ≤ Pstar y.2.2.2.1 := Fa.Pb_pos.le
  -- the window
  have hxc : 1 / 2 ≤ xof Ps innerC0 (-Z) := by
    unfold xof
    have : -(1 / 2 : ℝ) ≤ (-Z - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; linarith [le_abs_self innerC0]
    linarith
  have hx : ∀ η ∈ Icc (-Z) Z, 0 ≤ xof Ps innerC0 η := by
    intro η hη
    have : xof Ps innerC0 (-Z) ≤ xof Ps innerC0 η := by
      unfold xof
      have := div_le_div_of_nonneg_right (show -Z - innerC0 ≤ η - innerC0 by linarith [hη.1])
        hPs0.le
      linarith
    linarith
  have hε0 : 0 ≤ C * y.2.2.2.1 ^ 6 / Ps := by
    have := hδ14
    have h3 : 3 * C * y.2.2.2.1 ^ 6 / Ps = 3 * (C * y.2.2.2.1 ^ 6 / Ps) := by ring
    by_contra hneg
    push_neg at hneg
    -- if `C a⁶/P < 0` the relative bounds fail at `η = 0`
    have h0 := (hrel 0 (by rw [abs_zero]; positivity)).1
    linarith [abs_nonneg (momQ K K' β ν y Ps 0 / innerQ 0 - 1)]
  have hrel' : ∀ η ∈ Icc (-Z) Z,
      |momQ K K' β ν y Ps η / innerQ η - 1| ≤ C * y.2.2.2.1 ^ 6 / Ps ∧
      |momF K K' β ν y Ps η / innerTheta η - 1| ≤ C * y.2.2.2.1 ^ 6 / Ps :=
    fun η hη => hrel η (abs_le.mpr ⟨hη.1, hη.2⟩)
  have h3e : 3 * C * y.2.2.2.1 ^ 6 / Ps = 3 * (C * y.2.2.2.1 ^ 6 / Ps) := by ring
  have hε1 : C * y.2.2.2.1 ^ 6 / Ps ≤ 1 := by linarith
  have hεδ : 3 * (C * y.2.2.2.1 ^ 6 / Ps) ≤ 3 * C * y.2.2.2.1 ^ 6 / Ps := le_of_eq h3e.symm
  have hKNZ : KN * Real.log Ps ≤ Z - 1 := by rw [hZdef]; nlinarith
  have hFR : ∀ x, 0 < x → Pr.F x = asmR K K' β ν y x := by
    intro x hx0
    rw [hPF]
    unfold profE asmR
    rw [max_eq_left hx0.le]
  obtain ⟨hTi, hT⟩ := family_tail_mass Fa hPs0 hKNZ (by positivity) hc0 htail hFR
  intro b hb
  have hbc : b ∈ lowAnnulusCl ρ B := lowAnnulus_subset ρ B hb
  obtain ⟨hbre, hbρ, hbB⟩ := hb
  have hzre : -(y.2.2.2.1 / 16) ≤ (2 * (y.2.2.2.1 : ℂ) * b).re := by
    rw [scaled_re]; nlinarith
  have hzM : y.2.2.2.1 ≤ M * ‖2 * (y.2.2.2.1 : ℂ) * b‖ := by
    rw [scaled_norm ha.le]
    have h1 : M * (ρ / 4) ≤ M * ‖b‖ := mul_le_mul_of_nonneg_left hbρ.le (by linarith)
    nlinarith
  have hzn : ‖2 * (y.2.2.2.1 : ℂ) * b‖ ≤ M * y.2.2.2.1 := by
    rw [scaled_norm ha.le]; nlinarith
  have hzpos : 0 < ‖2 * (y.2.2.2.1 : ℂ) * b‖ := by
    by_contra hneg
    push_neg at hneg
    have : M * ‖2 * (y.2.2.2.1 : ℂ) * b‖ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
    linarith
  have hz0 : 2 * (y.2.2.2.1 : ℂ) * b ≠ 0 := norm_pos_iff.mp hzpos
  have hzΓ : 2 * (y.2.2.2.1 : ℂ) * b ∈ nonEig (ouGenLin ha) :=
    mem_nonEig_ouGenLin ha (by linarith) hz0
  have hzΓ' : (starRingEnd ℂ) (2 * (y.2.2.2.1 : ℂ) * b) ∈ nonEig (ouGenLin ha) := by
    refine mem_nonEig_ouGenLin ha (by rw [Complex.conj_re]; linarith) fun h => ?_
    have := congrArg norm h
    rw [Complex.norm_conj, norm_zero] at this
    linarith
  have hzΦ' := hzΦ _ (by linarith) hz0
  obtain ⟨hV, gm, gm1, gm2, hm, hm1, hgode, hgnz, hrec, hgU⟩ := hout b hbc Pr.μ hPμ0
  have B : BlockHyp y.2.2.2.1 ν Pr.μ Ps innerC0 Z (3 * C * y.2.2.2.1 ^ 6 / Ps) M (1 / 2) (1 / 9)
      (1 / Ps ^ 13) (2 * (y.2.2.2.1 : ℂ) * b) Pr.E Pr.F := by
    refine ⟨ha64, hM1, haM, hν1, hν2, hPμ0.1, hPμ0.2.trans hμ₀1, hzre, hzn, hP1, hZ21, hc0Z,
      h4Z, hLPw, hτP, by rw [h3e]; linarith, hδ14, hPEc, Pr.hE0, by norm_num, ?_, hPFc, Pr.hF0,
      ?_, ?_,
      by norm_num, ?_, by positivity, hεEa, ?_, ?_⟩
    · intro x; rw [hPE]; exact family_hEb hν0 hmax x
    · rw [hPE]; exact family_hq hx (fun η hη => (hrel' η hη).1) (by linarith)
    · exact family_hw Fa hν0 hPs0 hx hrel' hε1 hεδ hPF
    · rw [hPE]; exact family_hmass hPs0 (by linarith) (by positivity) hZ1P hhot
    · rw [hPE]; exact family_hcold hPs0 (by linarith) hcold hcoldε
    · intro x hx'
      obtain ⟨h1, h2, h3, -⟩ := hV x (le_trans hxc hx'.1)
      exact ⟨h1, h2, h3.trans hM₀M⟩
  have hρ : ∀ x, 0 < x → Real.sqrt (ν⁻¹ * Pr.F x) ≤ 10 * Pstar y.2.2.2.1 := fun x _ =>
    family_hρ hν0 hPstar0 hPFb x
  have hmainb := red_opnorm_P Pr ha hν1 hν2 HΓ HΦ hzΓ hzΓ' hzΦ' B (hΦP _ hzΦ' hz0 hzre hzM)
    hzM (fun x hx' => by
      obtain ⟨h1, h2, h3, h4⟩ := hV x hx'.1
      exact ⟨h1, h2, h3.trans hM₀M, h4.trans hM₀M⟩)
    hm hm1 hgode hgnz (fun x hx => (hgU x hx).trans hM₀M) hrec
    (Z₁ := Z - 1) (by linarith) (by linarith) hρ hTi hT hCf0
    (hΦadj _ hzΦ' hz0 hzre hzM)
  exact hmainb.trans hfin

set_option maxHeartbeats 16000000 in
/-- **Theorem `lowv4:theorem` for the constructed family with the paper's error `N(a)/P`**:
as `lowv4_annulus_family`, with the reduction estimate
`‖US_{2ab}U⁻¹ - S₀ - c_out(2ab)u⟨v,·⟩‖ ≤ C_N a¹⁸/P_s` on the low annulus `Ω(ρ, B)` (a fixed
polynomial in `a` over the maximum scale `P_s`, and `C_N a¹⁸/P_s ≤ a⁻³ = o(a⁻²)`): consequently,
about `2ap` (`p = 1, 1/2`), the circle of radius `a/8` lies in the resolvent set of `𝓛`, the disc
contains exactly one eigenvalue `z_p`, real and positive, `|z_p/(2a) - p| ≤ K(a⁻¹ + μ)`, and the
Riesz projection has rank one. -/
theorem lowv4_annulus_family_P {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν μ₀ ρ B : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ₀ : 0 < μ₀) (hμ₀s : μ₀ ≤ (1 - ν) / 400)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hB : 3 / 2 ≤ B) :
    ∃ β₀ Kc CN : ℝ, 0 < Kc ∧ 0 < CN ∧ ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧ P.μ ∈ Icc 0 μ₀ ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith))) (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) R ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        (∀ b ∈ lowAnnulus ρ B,
          ‖conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
              (schurOp (P.Sr (ν := ν) (by linarith)) P.ME
                (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))) -
            thresholdOp - cOut (mZero K K' β ν).2.2.2.1 ν P.μ (2 * (mZero K K' β ν).2.2.2.1 * b) •
              (innerSL ℂ vL).smulRight uL‖ ≤ CN * (mZero K K' β ν).2.2.2.1 ^ 18 / Ps) ∧
        CN * (mZero K K' β ν).2.2.2.1 ^ 18 / Ps ≤ 1 / (mZero K K' β ν).2.2.2.1 ^ 3 ∧
        ∀ p : ℂ, p = 1 ∨ p = 1 / 2 →
            sphere (2 * (mZero K K' β ν).2.2.2.1 * p) ((mZero K K' β ν).2.2.2.1 / 8) ⊆
              nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
                (P.Rm (ν := ν) (by linarith))) ∧
            (∃ z₀ ∈ ball (2 * (mZero K K' β ν).2.2.2.1 * p) ((mZero K K' β ν).2.2.2.1 / 8),
              (∃ w : (ouDomain ha).prod (ouDomain ha),
                (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 ∧
                coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
                  (P.Rm (ν := ν) (by linarith)) w = z₀ • (w : Lp ℂ 2 (ouMeasure
                    (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
              (z₀.im = 0 ∧ 0 < z₀.re) ∧
              ‖z₀ / (2 * (mZero K K' β ν).2.2.2.1) - p‖ ≤
                Kc * (1 / (mZero K K' β ν).2.2.2.1 + P.μ) ∧
              ∀ z ∈ ball (2 * (mZero K K' β ν).2.2.2.1 * p) ((mZero K K' β ν).2.2.2.1 / 8),
                (∃ w : (ouDomain ha).prod (ouDomain ha),
                  (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 ∧
                  coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
                    (P.Rm (ν := ν) (by linarith)) w = z • (w : Lp ℂ 2 (ouMeasure
                      (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) →
                z = z₀) ∧
            Module.finrank ℂ (LinearMap.range (rieszP R (2 * (mZero K K' β ν).2.2.2.1 * p)
              ((mZero K K' β ν).2.2.2.1 / 8) :
              (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →ₗ[ℂ]
              (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))) = 1 := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hμ₀1 : μ₀ ≤ 1 := by linarith
  obtain ⟨hΩo, hΩK, hΩ0, hΩs, hΩ1, hΩ2⟩ := lowAnnulus_facts hρ0 hρ1 hB
  obtain ⟨β₁, Kc, hKc, hmain⟩ :=
    lowv4_threshold_family hF hν1 hν2 hμ₀ hμ₀s hΩo hΩK hΩ0 hΩs hΩ1 hΩ2
  obtain ⟨A₀, M₀, hA₀, hM₀1, hout⟩ := local_outer (ν := ν) (μ₀ := μ₀) hν0 hμ₀.le
    (Kb := lowAnnulusCl ρ B) (isCompact_lowAnnulusCl ρ B)
    (fun b hb => lowAnnulusCl_ne hρ0 hb) (fun b hb => by have := hb.1; linarith)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max M₀ (max (2 / ρ) (2 * B)) := ⟨_, rfl⟩
  have hM₀M : M₀ ≤ M := by rw [hM]; exact le_max_left _ _
  have hM1 : 1 ≤ M := hM₀1.trans hM₀M
  have hM0 : 0 ≤ M := by linarith
  have hMρ : 2 ≤ M * ρ := by
    have : 2 / ρ ≤ M := by rw [hM]; exact (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hρ0] at this; linarith
  have hMB : 2 * B ≤ M := by rw [hM]; exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF (12 * M + 30) (by linarith)
  obtain ⟨C, hC, β₂, hdat⟩ := hdata (KN + 96) (by linarith)
  obtain ⟨β₃, hfuel⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = Real.sqrt (12 * resN) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; exact Real.sqrt_nonneg _
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = 2 + 5 * M ^ 4 * C₁ ^ 4 + 116352 * (1 + C₁) ^ 4 := ⟨_, rfl⟩
  have hCf0 : 0 ≤ Cf := by rw [hCf]; positivity
  obtain ⟨L₀, CN, hL₀1, hCN0, herr⟩ := reduction_error_eventually_P M innerC0 C Cf (KN + 96) hM1
    (by linarith) hC.le hCf0
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  refine ⟨max (max (max β₁ β₂) β₄) (max β₃ (Real.exp (max (max L₀ A₀) (8 * M + 64)))), Kc, CN, hKc,
    hCN0, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, hβ₄⟩, hβ₃, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  have hlogβ : max (max L₀ A₀) (8 * M + 64) ≤ Real.log β := by
    rw [Real.le_log_iff_exp_le hβ0]; exact hβe
  simp only [max_le_iff] at hlogβ
  obtain ⟨⟨hlL₀, hlA₀⟩, hlM⟩ := hlogβ
  obtain ⟨ha, Pr, Γ, Φ, R, hPE, hPμ, hPμ0, hPF, hPEc, hPFc, hPFb, HΓ, HΦ, HR, hrest⟩ :=
    hmain β hβ₁
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, ha5, hla, ha3, hPstar, hrel, hhot, hc0, htail,
    hcold⟩ := hdat β hβ₂ ν hνI
  obtain ⟨-, ξm', hξm', hmax', hPs0', hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  -- the two maxima give the same scale, `P ≤ 2P_*`, hence `log P ≤ a`
  have hPs' : asmP K K' β ν (mZero K K' β ν) ξm' = asmP K K' β ν (mZero K K' β ν) ξm := by
    have h1 := hmax ξm' hξm'
    have h2 := hmax' ξm hξm
    simp only [asmP]
    rw [le_antisymm h1 h2]
  have hcz : 1 ≤ cutZ β := by
    unfold cutZ; have := Fa.hlog; linarith
  have hsmallF := Fa.hsmall
  have hε0 := Fa.hε0
  have hcz5 : 1 ≤ cutZ β ^ 5 := one_le_pow₀ hcz
  have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 := by
    have : 10 ^ 25 * asmEps K K' β ν ≤ 1 / 1000 := by
      have h1 : 10 ^ 25 * asmEps K K' β ν * 1 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
        mul_le_mul_of_nonneg_left hcz5 (by positivity)
      linarith
    linarith
  have hPup : (asmP K K' β ν (mZero K K' β ν) ξm) ≤ 2 * Pstar (mZero K K' β ν).2.2.2.1 := by
    rw [hPs'] at hratio
    have hPb := Fa.Pb_pos
    have := (abs_le.mp (hratio.trans hεs)).2
    rw [div_sub_one hPb.ne', div_le_iff₀ hPb] at this
    linarith
  have hlogPa : Real.log (asmP K K' β ν (mZero K K' β ν) ξm) ≤ (mZero K K' β ν).2.2.2.1 := by
    obtain ⟨-, hPhi⟩ := Pstar_bounds (show (1 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 by linarith)
    exact log_le_of_le_sqrt_exp (by linarith) hPs0 (by linarith)
  obtain ⟨ha', hEm, KEf, hEK, hcn, H, -, hPf, -⟩ := hfuel β hβ₃ ν hνI
  have hlogP : Real.log β ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) :=
    Real.log_le_log hβ0 hβP
  have hLP : L₀ ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := le_trans hlL₀ hlogP
  have ha64 : 64 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have haA : A₀ ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have haM : 8 * M ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have hPstar0 : 0 ≤ Pstar (mZero K K' β ν).2.2.2.1 := Fa.Pb_pos.le
  obtain ⟨hwin, hfin, hsmall⟩ := herr (mZero K K' β ν).2.2.2.1 (asmP K K' β ν (mZero K K' β ν) ξm)
    ν (10 * Pstar (mZero K K' β ν).2.2.2.1) hPs0 hLP ha64 ha3 hlogPa hνI (by positivity)
    (by linarith)
  have hVm : Pr.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x
    show Pr.μ - Pr.E x = _
    rw [hPE, hPμ]
  have hzΦ : ∀ z : ℂ, -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → z ≠ 0 →
      z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) := fun z hz hz0 =>
    mem_nonEig_commonLin ha hν1 hν2.le H Pr.Vm hVm hz hz0
  have hPf' : ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ C₁ := by
    rw [hC₁]; exact hPf
  have hr : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
      commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ 1 + C₁ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hPf')
  have hΦadj : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → (mZero K K' β ν).2.2.2.1 ≤ M * ‖z‖ →
      ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
        ∀ t, 0 ≤ t → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) t‖ ≤ Cf * ‖g‖ := by
    intro z hzΦ' hz0 hzre hzM g
    obtain ⟨hmem, hpt⟩ := fuel_adjoint_point H Pr.Vm hVm HΦ hzΦ' hz0 hzre g
    refine ⟨hmem, fun t ht => (hpt t ht).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have hzn' : (mZero K K' β ν).2.2.2.1 / M ≤ ‖z‖ := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [hCf]
    exact fuel_const_le (by linarith) hM1 hzn' (norm_nonneg _) hPf' (norm_nonneg _) hr
  have hMCf : M * Cf ≤ asmP K K' β ν (mZero K K' β ν) ξm := hwin.2.2.2.2.2.2.2.2.2.1
  have hP1w : 1 ≤ asmP K K' β ν (mZero K K' β ν) ξm := hwin.2.2.2.2.2.2.2.2.1
  have hΦP : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → (mZero K K' β ν).2.2.2.1 ≤ M * ‖z‖ →
      ‖Φ z‖ ≤ asmP K K' β ν (mZero K K' β ν) ξm := by
    intro z hzΦ' hz0 hzre hzM
    have h1 := fuel_opNorm_le H Pr.Vm hVm HΦ hzΦ' hz0 hzre
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hnum : ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ +
        12 * ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
          commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ 13 * (1 + C₁) := by
      linarith
    have hinv : 1 / ‖z‖ ≤ M / (mZero K K' β ν).2.2.2.1 := by
      rw [div_le_div_iff₀ hzn ha]; linarith
    have hCfge : 1 + C₁ ≤ Cf := by
      have h1' : 1 ≤ 1 + C₁ := by linarith
      have h2' : 1 + C₁ ≤ (1 + C₁) ^ 4 := by
        calc 1 + C₁ = (1 + C₁) ^ 1 := (pow_one _).symm
          _ ≤ (1 + C₁) ^ 4 := pow_le_pow_right₀ h1' (by norm_num)
      have h3' : 0 ≤ 5 * M ^ 4 * C₁ ^ 4 := by positivity
      rw [hCf]; linarith
    have k1 : M * (1 + C₁) ≤ M * Cf := mul_le_mul_of_nonneg_left hCfge hM0
    have k0 : 0 ≤ M * Cf := by positivity
    have k2 : M * Cf * 64 ≤ M * Cf * (mZero K K' β ν).2.2.2.1 :=
      mul_le_mul_of_nonneg_left ha64 k0
    calc ‖Φ z‖ ≤ _ := h1
      _ = (‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ +
          12 * ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
            commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖) * (1 / ‖z‖) := by ring
      _ ≤ (13 * (1 + C₁)) * (M / (mZero K K' β ν).2.2.2.1) :=
          mul_le_mul hnum hinv (by positivity) (by positivity)
      _ ≤ M * Cf := by
          rw [mul_div_assoc', div_le_iff₀ ha]
          nlinarith
      _ ≤ _ := hMCf
  have htail13 := htail.trans
    (Real.rpow_le_rpow_of_exponent_le (z := -(13 : ℝ)) hP1w (by linarith))
  have hredP := family_reduction_at_P hν1 hν2 hμ₀1 ha Pr hPE hPμ0 hPF hPEc hPFc hPFb HΓ HΦ hCf0
    hM₀1 hM₀M haM hMρ hMB hzΦ hΦadj hΦP (hout _ haA) hmax Fa hPs0 ha64 hPstar hrel hhot hc0
    htail13 hcold hKN0 (le_trans hL₀1 hLP) hwin hfin
  have hred : ∀ b ∈ lowAnnulus ρ B,
      ‖conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs0).symm
          (schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME
            (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))) -
        thresholdOp - cOut (mZero K K' β ν).2.2.2.1 ν Pr.μ (2 * (mZero K K' β ν).2.2.2.1 * b) •
          (innerSL ℂ vL).smulRight uL‖ ≤ 1 / (mZero K K' β ν).2.2.2.1 ^ 3 :=
    fun b hb => (hredP b hb).trans hsmall
  exact ⟨ha, Pr, Γ, Φ, R, _, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, HR, ⟨ξm, hξm, hmax, rfl⟩, hredP,
    hsmall, hrest _ _ hred le_rfl⟩

end FamilyP

end ThermoBlowup
