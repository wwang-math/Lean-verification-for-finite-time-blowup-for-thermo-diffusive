/-
Copyright (c) 2026. All rights reserved.

# Theorem `transv4:theorem`, part 4: the constructed family (`transv4_family_uniform`, `transv4_family`)

* `transFuelD_le`, `transBlockErr_le`, `transTailErr_le`, `trans_reduction_error_eventually`:
  for the constructed family scales (`Z = K_Z log P`, `δ = 3 C a⁶ / P`, `ε_E = P⁻¹³`, `T = P⁻¹²`,
  `ρ ≤ 20 P`), the transition reduction error satisfies
  `transBlockErr + 2 * transTailErr ≤ C_N a¹⁸ / P`, which is simultaneously `≤ a⁻³` and below
  the perturbation threshold `1 / (4(K_rk(1 + 108(1 + C₀)²) + 1)a²)` of `trans_inverse_at`.
* `transv4_family_uniform`: **Theorem `transv4:theorem` for the constructed family, uniform in
  `ν ∈ [1/2, 1)`**: for any `ColdFamily K K'` and `0 < C₀`, for all large `β` and every
  `ν ∈ [1/2, 1)`, at the matching zero `mZero K K' β ν` with maximum scale `P_s`, throughout
  `Re z ≥ -(a/16)`, `248832 a ≤ (1 - ν)|z - a|`, `|z - a| ≤ C₀ a²`:
  1. `z ∈ nonEig (ouGenLin ha)` and `z ∈ nonEig (commonLin …)`;
  2. (`transv4:reduction`) `‖Š_z - S₀ - c_out(z)(v ⊗ u)‖ ≤ C_N a¹⁸ / P_s ≤ a⁻³`;
  3. (`transv4:inverse`) `I - Š_z` (and `I - S_z`) is invertible with
     `‖(I - Š_z)⁻¹‖ ≤ (218 K_rk / (1 - ν)) · (a² + |z - a|)² / |z - a|² ≤ (218 K_rk / (1 - ν)) a²`
     and uniformly in `ν ∈ [1/2, 1)` also `‖(I - Š_z)⁻¹‖ ≤ K_inv a²`.
* `transv4_family`: fixed `ν ∈ [1/2, 1)` specialization in the literal statement shape of
  Theorem `transv4:theorem` (`M = 248832 / (1 - ν)`).
-/
import ThermoBlowup.TransRed3
import ThermoBlowup.RedFamilyP

open MeasureTheory Set Filter Topology Complex
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.TransRed

/-! ### Family-scale error estimates for `transBlockErr` and `transTailErr` -/

section TransErrors

set_option maxHeartbeats 2000000 in
/-- **The fuel-comparison constant `transFuelD` for the family scales**:
`transFuelD ≤ 70000 Λ¹¹ / P`. -/
lemma transFuelD_le {a P c₀ Z δ C₀ εE Λ : ℝ} (hΛ : 1 ≤ Λ) (hP : 1 ≤ P) (ha : 64 ≤ a)
    (haΛ : a ≤ Λ) (hZ : 1 ≤ Z) (hZΛ : Z ≤ Λ) (hC₀ : 0 ≤ C₀)
    (hKzΛ : C₀ + 1 ≤ Λ) (hBMΛ : 4 * (C₀ + 1) + 36 * √(C₀ + 1) + 13 ≤ Λ)
    (hc : |c₀| ≤ Λ) (hCr : Real.sqrt Crho ≤ Λ) (hCp : Real.sqrt Cplus ≤ Λ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 3 * Λ ^ 7 / P) (hεE : 0 ≤ εE) (hεa : 2 * Real.exp a * εE ≤ 1)
    (he2 : Real.exp (-(Z / 2)) ≤ 1 / P ^ 2) (he23 : Real.exp (-(2 * Z / 3)) ≤ 1 / P ^ 4)
    (he3 : Real.exp (-(Z / 3)) ≤ 1 / P ^ 2) :
    transFuelD a P c₀ Z δ C₀ (1 / 2) (1 / 9) εE ≤ 70000 * Λ ^ 11 / P := by
  have hP0 : 0 < P := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have ha0 : 0 < a := by linarith
  set Kz := C₀ + 1 with hKzd
  set BM := 4 * Kz + 36 * √Kz + 13 with hBMd
  have hKz0 : 0 ≤ Kz := by rw [hKzd]; linarith
  have hBM0 : 0 ≤ BM := by rw [hBMd]; positivity
  unfold transFuelD
  rw [sqrt_inv_nine]
  have hA1 : 3 + Real.sqrt (2 * Z + 1) ≤ 6 * Λ := by
    have := sqrt_le_self_of_one_le (show 1 ≤ 2 * Z + 1 by linarith); linarith
  have hA2 : 3 + Real.sqrt (21 + Z) ≤ 25 * Λ := by
    have := sqrt_le_self_of_one_le (show 1 ≤ 21 + Z by linarith); linarith
  have hsC := Real.sqrt_nonneg Crho
  have hW : 6 * (1 + Z) * Real.sqrt Crho ≤ 12 * Λ ^ 2 := by
    have h1 : 1 + Z ≤ 2 * Λ := by linarith
    calc 6 * (1 + Z) * Real.sqrt Crho ≤ 6 * (2 * Λ) * Λ := by gcongr
      _ = 12 * Λ ^ 2 := by ring
  have hΛ12 : Λ ≤ Λ ^ 2 := by nlinarith
  have h1Λ2 : 1 ≤ Λ ^ 2 := by nlinarith
  have hB : (BM + 2) * a / P + a / P + 2 * Real.exp (-(Z / 2)) + 2 * Real.exp a * εE / P ≤
      7 * Λ ^ 2 / P := by
    have h1 : (BM + 2) * a / P ≤ 3 * Λ ^ 2 / P := by
      have : BM + 2 ≤ 3 * Λ := by linarith
      calc (BM + 2) * a / P ≤ (3 * Λ) * Λ / P := by gcongr
        _ = 3 * Λ ^ 2 / P := by ring
    have h2 : a / P ≤ Λ ^ 2 / P := by gcongr; linarith
    have h3 : 2 * Real.exp (-(Z / 2)) ≤ 2 * Λ ^ 2 / P := by
      have : 1 / P ^ 2 ≤ Λ ^ 2 / P := by
        rw [div_le_div_iff₀ (by positivity) hP0]; nlinarith
      calc 2 * Real.exp (-(Z / 2)) ≤ 2 * (Λ ^ 2 / P) := by linarith
        _ = 2 * Λ ^ 2 / P := by ring
    have h4 : 2 * Real.exp a * εE / P ≤ Λ ^ 2 / P := by gcongr; linarith
    calc _ ≤ 3 * Λ ^ 2 / P + Λ ^ 2 / P + 2 * Λ ^ 2 / P + Λ ^ 2 / P :=
          add_le_add (add_le_add (add_le_add h1 h2) h3) h4
      _ = 7 * Λ ^ 2 / P := by ring
  have hfirst : 2 * (((BM + 2) * a / P + a / P + 2 * Real.exp (-(Z / 2)) +
      2 * Real.exp a * εE / P) * (6 * (1 + Z) * Real.sqrt Crho)) * (3 + Real.sqrt (21 + Z)) ≤
      4200 * Λ ^ 5 / P := by
    calc _ ≤ 2 * ((7 * Λ ^ 2 / P) * (12 * Λ ^ 2)) * (25 * Λ) := by gcongr
      _ = 4200 * Λ ^ 5 / P := by ring
  -- inside the square root
  have hδ2 : δ ^ 2 ≤ 9 * Λ ^ 14 / P ^ 2 := by
    calc δ ^ 2 ≤ (3 * Λ ^ 7 / P) ^ 2 := pow_le_pow_left₀ hδ0 hδ 2
      _ = 9 * Λ ^ 14 / P ^ 2 := by ring
  have hKz2 : 2 * Kz + 4 ≤ 6 * Λ := by linarith
  have hX1b : 64 * (2 * Kz + 4) ^ 2 * a ^ 2 / P ^ 2 ≤ 2304 * Λ ^ 14 / P ^ 2 := by
    have h414 : Λ ^ 4 ≤ Λ ^ 14 := pow_le_pow_right₀ hΛ (by norm_num)
    calc 64 * (2 * Kz + 4) ^ 2 * a ^ 2 / P ^ 2
        ≤ 64 * (6 * Λ) ^ 2 * Λ ^ 2 / P ^ 2 := by gcongr
      _ = 2304 * Λ ^ 4 / P ^ 2 := by ring
      _ ≤ 2304 * Λ ^ 14 / P ^ 2 := by gcongr
  have hX1 : 4 * δ ^ 2 + 64 * (2 * Kz + 4) ^ 2 * a ^ 2 / P ^ 2 ≤ 2340 * Λ ^ 14 / P ^ 2 := by
    calc _ ≤ 4 * (9 * Λ ^ 14 / P ^ 2) + 2304 * Λ ^ 14 / P ^ 2 := by linarith
      _ = 2340 * Λ ^ 14 / P ^ 2 := by ring
  have hW2 : (6 * (1 + Z) * Real.sqrt Crho) ^ 2 ≤ 144 * Λ ^ 4 := by
    calc _ ≤ (12 * Λ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hW 2
      _ = 144 * Λ ^ 4 := by ring
  have hXa : (4 * δ ^ 2 + 64 * (2 * Kz + 4) ^ 2 * a ^ 2 / P ^ 2) * (2 * Z) *
      (6 * (1 + Z) * Real.sqrt Crho) ^ 2 ≤ 673920 * Λ ^ 19 / P ^ 2 := by
    calc _ ≤ (2340 * Λ ^ 14 / P ^ 2) * (2 * Λ) * (144 * Λ ^ 4) := by gcongr
      _ = 673920 * Λ ^ 19 / P ^ 2 := by ring
  have hsZ : Real.sqrt (2 * Z) ^ 2 = 2 * Z := Real.sq_sqrt (by linarith)
  have hcp := Real.sqrt_nonneg Cplus
  have hXb1 : (2 * (3 * Real.sqrt Cplus + 2) * Real.sqrt (2 * Z)) ^ 2 ≤ 200 * Λ ^ 3 := by
    have e : (2 * (3 * Real.sqrt Cplus + 2) * Real.sqrt (2 * Z)) ^ 2 =
        4 * (3 * Real.sqrt Cplus + 2) ^ 2 * (2 * Z) := by rw [mul_pow, hsZ]; ring
    rw [e]
    have h1 : 3 * Real.sqrt Cplus + 2 ≤ 5 * Λ := by linarith
    calc 4 * (3 * Real.sqrt Cplus + 2) ^ 2 * (2 * Z) ≤ 4 * (5 * Λ) ^ 2 * (2 * Λ) := by gcongr
      _ = 200 * Λ ^ 3 := by ring
  have hXb2 : (3 * (1 / 2) + 6 * P ^ 2 / a ^ 2) * (3 / 2) * Real.exp (-(2 * Z / 3)) +
      324 * (8 * Kz + 5) ^ 2 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(Z / 3)) ≤
      219036 * Λ ^ 6 / P ^ 2 := by
    have h1 : 6 * P ^ 2 / a ^ 2 ≤ 6 * P ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ a ^ 2 := by nlinarith
      nlinarith [sq_nonneg P]
    have hP2 : 1 ≤ P ^ 2 := by nlinarith
    have h2 : (3 * (1 / 2) + 6 * P ^ 2 / a ^ 2) * (3 / 2) * Real.exp (-(2 * Z / 3)) ≤
        12 / P ^ 2 := by
      calc _ ≤ (3 * (1 / 2) + 6 * P ^ 2) * (3 / 2) * (1 / P ^ 4) := by gcongr
        _ ≤ (8 * P ^ 2) * (3 / 2) * (1 / P ^ 4) := by gcongr; linarith
        _ = 12 / P ^ 2 := by field_simp; ring
    have h3 : 324 * (8 * Kz + 5) ^ 2 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(Z / 3)) ≤
        219024 * Λ ^ 6 / P ^ 2 := by
      have hk8 : 8 * Kz + 5 ≤ 13 * Λ := by linarith
      have hc1 : 1 + |c₀| ≤ 2 * Λ := by linarith
      have he1 : Real.exp (-(Z / 3)) ≤ 1 := by
        refine he3.trans ?_
        rw [div_le_one (by positivity)]; exact hP2
      calc _ ≤ 324 * (13 * Λ) ^ 2 * (2 * Λ) ^ 2 * (Λ ^ 2 / P ^ 2) * 1 := by gcongr
        _ = 219024 * Λ ^ 6 / P ^ 2 := by ring
    have h4 : 12 / P ^ 2 ≤ 12 * Λ ^ 6 / P ^ 2 := by
      gcongr
      calc (12 : ℝ) = 12 * 1 := by ring
        _ ≤ 12 * Λ ^ 6 := by gcongr; exact one_le_pow₀ hΛ
    calc _ ≤ 12 * Λ ^ 6 / P ^ 2 + 219024 * Λ ^ 6 / P ^ 2 := by linarith
      _ = 219036 * Λ ^ 6 / P ^ 2 := by ring
  have hXb : (2 * (3 * Real.sqrt Cplus + 2) * Real.sqrt (2 * Z)) ^ 2 *
      ((3 * (1 / 2) + 6 * P ^ 2 / a ^ 2) * (3 / 2) * Real.exp (-(2 * Z / 3)) +
        324 * (8 * Kz + 5) ^ 2 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(Z / 3))) ≤
      43807200 * Λ ^ 19 / P ^ 2 := by
    have h0 : 0 ≤ (3 * (1 / 2) + 6 * P ^ 2 / a ^ 2) * (3 / 2) * Real.exp (-(2 * Z / 3)) +
        324 * (8 * Kz + 5) ^ 2 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(Z / 3)) := by
      positivity
    have hl : Λ ^ 9 ≤ Λ ^ 19 := pow_le_pow_right₀ hΛ (by norm_num)
    calc _ ≤ (200 * Λ ^ 3) * (219036 * Λ ^ 6 / P ^ 2) := mul_le_mul hXb1 hXb2 h0 (by positivity)
      _ = 43807200 * Λ ^ 9 / P ^ 2 := by ring
      _ ≤ 43807200 * Λ ^ 19 / P ^ 2 := by gcongr
  have hX : (4 * δ ^ 2 + 64 * (2 * Kz + 4) ^ 2 * a ^ 2 / P ^ 2) * (2 * Z) *
      (6 * (1 + Z) * Real.sqrt Crho) ^ 2 +
      (2 * (3 * Real.sqrt Cplus + 2) * Real.sqrt (2 * Z)) ^ 2 *
        ((3 * (1 / 2) + 6 * P ^ 2 / a ^ 2) * (3 / 2) * Real.exp (-(2 * Z / 3)) +
          324 * (8 * Kz + 5) ^ 2 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(Z / 3))) ≤
      (7000 * Λ ^ 10 / P) ^ 2 := by
    have hl : Λ ^ 19 ≤ Λ ^ 20 := pow_le_pow_right₀ hΛ (by norm_num)
    have e : (7000 * Λ ^ 10 / P) ^ 2 = 49000000 * Λ ^ 20 / P ^ 2 := by ring
    rw [e]
    have : 44481120 * Λ ^ 19 / P ^ 2 ≤ 49000000 * Λ ^ 20 / P ^ 2 := by
      gcongr
      nlinarith [pow_pos hΛ0 19]
    calc _ ≤ 673920 * Λ ^ 19 / P ^ 2 + 43807200 * Λ ^ 19 / P ^ 2 := add_le_add hXa hXb
      _ = 44481120 * Λ ^ 19 / P ^ 2 := by ring
      _ ≤ _ := this
  have hsq : Real.sqrt ((4 * δ ^ 2 + 64 * (2 * Kz + 4) ^ 2 * a ^ 2 / P ^ 2) * (2 * Z) *
      (6 * (1 + Z) * Real.sqrt Crho) ^ 2 +
      (2 * (3 * Real.sqrt Cplus + 2) * Real.sqrt (2 * Z)) ^ 2 *
        ((3 * (1 / 2) + 6 * P ^ 2 / a ^ 2) * (3 / 2) * Real.exp (-(2 * Z / 3)) +
          324 * (8 * Kz + 5) ^ 2 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(Z / 3)))) ≤
      7000 * Λ ^ 10 / P := by
    calc _ ≤ Real.sqrt ((7000 * Λ ^ 10 / P) ^ 2) := Real.sqrt_le_sqrt hX
      _ = _ := Real.sqrt_sq (by positivity)
  have hS0 : 0 ≤ 2 * (((BM + 2) * a / P + a / P + 2 * Real.exp (-(Z / 2)) +
      2 * Real.exp a * εE / P) * (6 * (1 + Z) * Real.sqrt Crho)) * (3 + Real.sqrt (21 + Z)) +
      Real.sqrt ((4 * δ ^ 2 + 64 * (2 * Kz + 4) ^ 2 * a ^ 2 / P ^ 2) * (2 * Z) *
        (6 * (1 + Z) * Real.sqrt Crho) ^ 2 +
        (2 * (3 * Real.sqrt Cplus + 2) * Real.sqrt (2 * Z)) ^ 2 *
          ((3 * (1 / 2) + 6 * P ^ 2 / a ^ 2) * (3 / 2) * Real.exp (-(2 * Z / 3)) +
            324 * (8 * Kz + 5) ^ 2 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(Z / 3)))) := by
    positivity
  have hl6 : Λ ^ 6 ≤ Λ ^ 11 := pow_le_pow_right₀ hΛ (by norm_num)
  calc _ ≤ (6 * Λ) * (4200 * Λ ^ 5 / P + 7000 * Λ ^ 10 / P) :=
        mul_le_mul hA1 (add_le_add hfirst hsq) hS0 (by positivity)
    _ = (25200 * Λ ^ 6 + 42000 * Λ ^ 11) / P := by ring
    _ ≤ (25200 * Λ ^ 11 + 42000 * Λ ^ 11) / P := by gcongr
    _ ≤ 70000 * Λ ^ 11 / P := by
        gcongr
        nlinarith [pow_pos hΛ0 11]

set_option maxHeartbeats 2000000 in
/-- **The transition block error `transBlockErr` for the family scales**:
`transBlockErr ≤ 1.1 · 10⁹ Λ¹⁸ / P`. -/
lemma transBlockErr_le {a P c₀ Z δ C₀ εE Λ : ℝ} (hΛ : 1 ≤ Λ) (hP : 1 ≤ P) (ha : 64 ≤ a)
    (haΛ : a ≤ Λ) (hZ : 1 ≤ Z) (hZΛ : Z ≤ Λ) (hC₀ : 0 ≤ C₀)
    (hKzΛ : C₀ + 1 ≤ Λ) (hBMΛ : 4 * (C₀ + 1) + 36 * √(C₀ + 1) + 13 ≤ Λ)
    (hc : |c₀| ≤ Λ) (hCr : Real.sqrt Crho ≤ Λ) (hCr' : Crho ≤ Λ)
    (hCp : Real.sqrt Cplus ≤ Λ) (hCv : Real.sqrt Cvv ≤ Λ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 3 * Λ ^ 7 / P)
    (hεE : 0 ≤ εE) (hεa : 2 * Real.exp a * εE ≤ 1 / P ^ 2) (hεP : εE ≤ 1 / P ^ 4)
    (he2 : Real.exp (-(Z / 2)) ≤ 1 / P ^ 2) (he23 : Real.exp (-(2 * Z / 3)) ≤ 1 / P ^ 4)
    (he3 : Real.exp (-(Z / 3)) ≤ 1 / P ^ 2) :
    transBlockErr a P c₀ Z δ C₀ (1 / 2) (1 / 9) εE ≤ 1100000000 * (Λ ^ 18 / P) := by
  have hP0 : 0 < P := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have ha0 : 0 < a := by linarith
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP
  have hεa1 : 2 * Real.exp a * εE ≤ 1 :=
    hεa.trans (by rw [div_le_one (by positivity)]; exact hP2)
  have hD := transFuelD_le hΛ hP ha haΛ hZ hZΛ hC₀ hKzΛ hBMΛ hc hCr hCp hδ0 hδ hεE hεa1
    he2 he23 he3
  set Kz := C₀ + 1 with hKzd
  set BM := 4 * Kz + 36 * √Kz + 13 with hBMd
  have hKz1 : 1 ≤ Kz := by rw [hKzd]; linarith
  have hKz0 : 0 ≤ Kz := by linarith
  have hsKz : √Kz ≤ Λ := (sqrt_le_self_of_one_le hKz1).trans hKzΛ
  have hBM0 : 0 ≤ BM := by rw [hBMd]; positivity
  have hD0 : 0 ≤ transFuelD a P c₀ Z δ C₀ (1 / 2) (1 / 9) εE := by
    have := Crho_nonneg; unfold transFuelD; positivity
  simp only [transBlockErr]
  set D := transFuelD a P c₀ Z δ C₀ (1 / 2) (1 / 9) εE with hDdef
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
  have hDb : D ≤ 70000 * Λ ^ 11 := hD.trans (div_le_self (by positivity) hP)
  have hWD : W + D ≤ 70012 * Λ ^ 11 := by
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
  -- Term 1: 2 √(2Z) D
  have hT1 : 2 * Real.sqrt (2 * Z) * D ≤ 280000 * (Λ ^ 18 / P) := by
    calc 2 * Real.sqrt (2 * Z) * D ≤ 2 * (2 * Λ) * (70000 * Λ ^ 11 / P) := by gcongr
      _ = 280000 * (Λ ^ 12 / P) := by ring
      _ ≤ 280000 * (Λ ^ 18 / P) := mul_le_mul_of_nonneg_left (hk (by norm_num)) (by norm_num)
  -- Term 2: 9 s Crho
  have hT2 : 9 * s * Crho ≤ 72 * (Λ ^ 18 / P) := by
    calc 9 * s * Crho ≤ 9 * (8 * Λ ^ 7 / P) * Λ := by gcongr
      _ = 72 * (Λ ^ 8 / P) := by ring
      _ ≤ 72 * (Λ ^ 18 / P) := mul_le_mul_of_nonneg_left (hk (by norm_num)) (by norm_num)
  -- Term 3: 840 BM³ a (Z + |c₀|) / P * (W + D) * 3
  have hT3 : 840 * BM ^ 3 * a * (Z + |c₀|) / P * (W + D) * 3 ≤ 353000000 * (Λ ^ 18 / P) := by
    have hZc : Z + |c₀| ≤ 2 * Λ := by linarith
    calc 840 * BM ^ 3 * a * (Z + |c₀|) / P * (W + D) * 3
        ≤ 840 * Λ ^ 3 * Λ * (2 * Λ) / P * (70012 * Λ ^ 11) * 3 := by gcongr
      _ = 352860480 * (Λ ^ 16 / P) := by ring
      _ ≤ 352860480 * (Λ ^ 18 / P) := mul_le_mul_of_nonneg_left (hk (by norm_num)) (by norm_num)
      _ ≤ 353000000 * (Λ ^ 18 / P) := by gcongr; norm_num
  -- Term 4: 1536 * ((D + 2(2+Z)e^{-Z/2}√Cvv + s√Cvv) * 3 + √Cvv * (6(4 Kz + 2)aZ/P + δ))
  have hT4 : 1536 * ((D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv + s * Real.sqrt Cvv) * 3 +
      Real.sqrt Cvv * (6 * (4 * Kz + 2) * a * Z / P + δ)) ≤ 323000000 * (Λ ^ 18 / P) := by
    have he2' : Real.exp (-(Z / 2)) ≤ 1 / P := by
      refine he2.trans ?_; rw [div_le_div_iff₀ (by positivity) hP0]; nlinarith
    have h2Z : 2 + Z ≤ 3 * Λ := by linarith
    have h4K : 4 * Kz + 2 ≤ 6 * Λ := by linarith
    have hin : (D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv + s * Real.sqrt Cvv) * 3 +
        Real.sqrt Cvv * (6 * (4 * Kz + 2) * a * Z / P + δ) ≤ 210081 * (Λ ^ 18 / P) := by
      calc _ ≤ (70000 * Λ ^ 11 / P + 2 * (3 * Λ) * (1 / P) * Λ + 8 * Λ ^ 7 / P * Λ) * 3 +
            Λ * (6 * (6 * Λ) * Λ * Λ / P + 3 * Λ ^ 7 / P) := by gcongr
        _ = 210000 * (Λ ^ 11 / P) + 18 * (Λ ^ 2 / P) + 24 * (Λ ^ 8 / P) +
            36 * (Λ ^ 4 / P) + 3 * (Λ ^ 8 / P) := by ring
        _ ≤ 210000 * (Λ ^ 18 / P) + 18 * (Λ ^ 18 / P) + 24 * (Λ ^ 18 / P) +
            36 * (Λ ^ 18 / P) + 3 * (Λ ^ 18 / P) := by
            have h11 := hk (k := 11) (by norm_num)
            have h2 := hk (k := 2) (by norm_num)
            have h8 := hk (k := 8) (by norm_num)
            have h4 := hk (k := 4) (by norm_num)
            linarith
        _ = 210081 * (Λ ^ 18 / P) := by ring
    calc 1536 * _ ≤ 1536 * (210081 * (Λ ^ 18 / P)) := mul_le_mul_of_nonneg_left hin (by norm_num)
      _ = 322684416 * (Λ ^ 18 / P) := by ring
      _ ≤ 323000000 * (Λ ^ 18 / P) := by gcongr; norm_num
  -- Term 5: 5 √P (2 e^a εE) (W + D)
  have hT5 : 5 * Real.sqrt P * (2 * Real.exp a * εE) * (W + D) ≤ 351000 * (Λ ^ 18 / P) := by
    have hsq : Real.sqrt P * (1 / P ^ 2) ≤ 1 / P := by
      rw [show Real.sqrt P * (1 / P ^ 2) = Real.sqrt P / P * (1 / P) by field_simp]
      have : Real.sqrt P / P ≤ 1 := by
        rw [div_le_one hP0]; exact sqrt_le_self_of_one_le hP
      have h1P : 0 ≤ 1 / P := by positivity
      nlinarith
    calc 5 * Real.sqrt P * (2 * Real.exp a * εE) * (W + D)
        = 5 * (Real.sqrt P * (2 * Real.exp a * εE)) * (W + D) := by ring
      _ ≤ 5 * (Real.sqrt P * (1 / P ^ 2)) * (70012 * Λ ^ 11) := by gcongr
      _ ≤ 5 * (1 / P) * (70012 * Λ ^ 11) := by gcongr
      _ = 350060 * (Λ ^ 11 / P) := by ring
      _ ≤ 350060 * (Λ ^ 18 / P) := mul_le_mul_of_nonneg_left (hk (by norm_num)) (by norm_num)
      _ ≤ 351000 * (Λ ^ 18 / P) := by gcongr; norm_num
  -- Term 6: 15 εE P²
  have hT6 : 15 * εE * P ^ 2 ≤ 15 * (Λ ^ 18 / P) := by
    have h1 : 15 * εE * P ^ 2 ≤ 15 * (1 / P) := by
      calc 15 * εE * P ^ 2 ≤ 15 * (1 / P ^ 4) * P ^ 2 := by gcongr
        _ = 15 / P ^ 2 := by field_simp
        _ ≤ 15 / P := by
            gcongr
            calc P = P ^ 1 := (pow_one P).symm
              _ ≤ P ^ 2 := pow_le_pow_right₀ hP (by norm_num)
        _ = 15 * (1 / P) := by ring
    have h2 : 1 / P ≤ Λ ^ 18 / P := by
      have := hk (k := 0) (by norm_num); simpa using this
    linarith
  -- Term 7: hot remainder
  have hT7 : 5 * (3 * Kz + 4) * (3 * √Kz + 2) * a ^ 2 * Real.sqrt (2 * Z) *
      (91 / 6 * Z * (W + D) / P + 28 / (a - 3 / 2) * (2 * (3 * Real.sqrt Cplus + 2) *
        Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) + D)) ≤ 397000000 * (Λ ^ 18 / P) := by
    have h28 : 28 / (a - 3 / 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h280 : 0 ≤ 28 / (a - 3 / 2) := div_nonneg (by norm_num) (by linarith)
    have hcp := Real.sqrt_nonneg Cplus
    have he3' : Real.exp (-(Z / 3)) ≤ 1 / P := by
      refine he3.trans ?_; rw [div_le_div_iff₀ (by positivity) hP0]; nlinarith
    have hin : 2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) + D ≤
        70020 * Λ ^ 11 / P := by
      have h3c : 3 * Real.sqrt Cplus + 2 ≤ 5 * Λ := by linarith
      calc _ ≤ 2 * (5 * Λ) * (1 / P) * (2 * Λ) + 70000 * Λ ^ 11 / P := by gcongr
        _ = 20 * Λ ^ 2 / P + 70000 * Λ ^ 11 / P := by ring
        _ ≤ 20 * Λ ^ 11 / P + 70000 * Λ ^ 11 / P := by
            have : Λ ^ 2 ≤ Λ ^ 11 := pow_le_pow_right₀ hΛ (by norm_num)
            have h' : 20 * Λ ^ 2 / P ≤ 20 * Λ ^ 11 / P :=
              div_le_div_of_nonneg_right (by linarith) hP0.le
            linarith
        _ = 70020 * Λ ^ 11 / P := by ring
    have hin0 : 0 ≤ 2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) + D := by
      positivity
    have hA : 28 / (a - 3 / 2) * (2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) *
        Real.sqrt (2 * Z) + D) ≤ 70020 * Λ ^ 12 / P := by
      have : 70020 * Λ ^ 11 / P ≤ 70020 * Λ ^ 12 / P := by
        have : Λ ^ 11 ≤ Λ ^ 12 := pow_le_pow_right₀ hΛ (by norm_num)
        exact div_le_div_of_nonneg_right (by linarith) hP0.le
      calc _ ≤ 1 * (70020 * Λ ^ 11 / P) := by gcongr
        _ ≤ 70020 * Λ ^ 12 / P := by rw [one_mul]; exact this
    have hB : 91 / 6 * Z * (W + D) / P ≤ 1061849 * Λ ^ 12 / P := by
      calc 91 / 6 * Z * (W + D) / P ≤ 91 / 6 * Λ * (70012 * Λ ^ 11) / P := by gcongr
        _ ≤ 1061849 * Λ ^ 12 / P := by
            apply div_le_div_of_nonneg_right _ hP0.le
            have : 0 ≤ Λ ^ 12 := by positivity
            nlinarith
    have hC : 91 / 6 * Z * (W + D) / P + 28 / (a - 3 / 2) * (2 * (3 * Real.sqrt Cplus + 2) *
        Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) + D) ≤ 1131869 * Λ ^ 12 / P := by
      calc _ ≤ 1061849 * Λ ^ 12 / P + 70020 * Λ ^ 12 / P := add_le_add hB hA
        _ = 1131869 * Λ ^ 12 / P := by ring
    have hC0 : 0 ≤ 91 / 6 * Z * (W + D) / P + 28 / (a - 3 / 2) * (2 * (3 * Real.sqrt Cplus + 2) *
        Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) + D) := by positivity
    have h3K : 3 * Kz + 4 ≤ 7 * Λ := by linarith
    have h3s : 3 * √Kz + 2 ≤ 5 * Λ := by linarith
    have ha2 : a ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ ha0.le haΛ 2
    calc _ ≤ 5 * (7 * Λ) * (5 * Λ) * Λ ^ 2 * (2 * Λ) * (1131869 * Λ ^ 12 / P) := by gcongr
      _ = 396154150 * (Λ ^ 17 / P) := by ring
      _ ≤ 396154150 * (Λ ^ 18 / P) := mul_le_mul_of_nonneg_left (hk (by norm_num)) (by norm_num)
      _ ≤ 397000000 * (Λ ^ 18 / P) := by gcongr; norm_num
  have hX0 : 0 ≤ Λ ^ 18 / P := by positivity
  linarith only [hT1, hT2, hT3, hT4, hT5, hT6, hT7, hX0]

set_option maxHeartbeats 1000000 in
/-- **The transition tail error `transTailErr` for the family scales**:
`transTailErr ≤ 260000 Λ² / P`. -/
lemma transTailErr_le {a ρi KE T Z₁ P Λ : ℝ} (hΛ : 1 ≤ Λ) (hP : 1 ≤ P) (ha : 64 ≤ a)
    (hKE0 : 0 ≤ KE) (hKE : KE ≤ P ^ 2) (hρ0 : 0 ≤ ρi) (hρ : ρi ≤ 20 * P)
    (hT : Real.sqrt T ≤ 1 / P ^ 6) (he : Real.exp (-(Z₁ / 48)) ≤ 2 / P ^ 2)
    (hCr : Real.sqrt Crho ≤ Λ) (hCv : Real.sqrt Cvv ≤ Λ) :
    transTailErr a ρi KE T Z₁ ≤ 260000 * (Λ ^ 2 / P) := by
  have hP0 : 0 < P := by linarith
  have ha0 : 0 < a := by linarith
  have hP2 : 1 ≤ P ^ 2 := by nlinarith
  unfold transTailErr tailErrG
  have h4a : 4 / a ≤ 1 := by rw [div_le_one ha0]; linarith
  have h2a : 2 / a ≤ 1 := by rw [div_le_one ha0]; linarith
  have h1 : 3 * (1 + KE * (4 / a)) + 9 * KE * (2 / a) ≤ 15 * P ^ 2 := by
    have e1 : KE * (4 / a) ≤ P ^ 2 := by nlinarith
    have e2 : KE * (2 / a) ≤ P ^ 2 := by nlinarith
    nlinarith
  have hsT := Real.sqrt_nonneg T
  have hA : (3 * (1 + KE * (4 / a)) + 9 * KE * (2 / a)) * ρi * Real.sqrt T ≤
      300 * Λ ^ 2 / P := by
    have h0 : 0 ≤ 3 * (1 + KE * (4 / a)) + 9 * KE * (2 / a) := by positivity
    have h1Λ : (1 : ℝ) ≤ Λ ^ 2 := by nlinarith
    calc _ ≤ (15 * P ^ 2) * (20 * P) * (1 / P ^ 6) := by gcongr
      _ = 300 / P ^ 3 := by field_simp; ring
      _ ≤ 300 / P := by
          gcongr
          calc P = P ^ 1 := (pow_one P).symm
            _ ≤ P ^ 3 := pow_le_pow_right₀ hP (by norm_num)
      _ ≤ 300 * Λ ^ 2 / P := by
          apply div_le_div_of_nonneg_right _ hP0.le; nlinarith
  have hB : (3 * Real.sqrt Crho + 1536 * (Real.sqrt Cvv + 1)) * (42 * Real.exp (-(Z₁ / 48))) ≤
      258300 * Λ ^ 2 / P := by
    have hc : 3 * Real.sqrt Crho + 1536 * (Real.sqrt Cvv + 1) ≤ 3075 * Λ := by linarith
    have h0 : 0 ≤ 3 * Real.sqrt Crho + 1536 * (Real.sqrt Cvv + 1) := by positivity
    have hΛ2 : Λ ≤ Λ ^ 2 := by nlinarith
    calc _ ≤ (3075 * Λ) * (42 * (2 / P ^ 2)) := by gcongr
      _ = 258300 * Λ / P ^ 2 := by field_simp; ring
      _ ≤ 258300 * Λ / P := by
          gcongr
          calc P = P ^ 1 := (pow_one P).symm
            _ ≤ P ^ 2 := pow_le_pow_right₀ hP (by norm_num)
      _ ≤ 258300 * Λ ^ 2 / P := div_le_div_of_nonneg_right (by linarith) hP0.le
  calc _ ≤ 300 * Λ ^ 2 / P + 258300 * Λ ^ 2 / P := add_le_add hA hB
    _ = 258600 * (Λ ^ 2 / P) := by ring
    _ ≤ 260000 * (Λ ^ 2 / P) := by gcongr; norm_num

set_option maxHeartbeats 4000000 in
/-- **The transition reduction error `C_N a¹⁸ / P` for the family scales**: with `Z = K_Z log P`,
`δ = 3 C a⁶ / P`, `ε_E = P⁻¹³`, `T = P⁻¹²`, `ρ ≤ 20 P`, for `log P` large and
`9216 ≤ a ≤ 3 log P`, `log P ≤ a`, all window conditions of `TransBlockHyp` hold and
`transBlockErr + 2 * transTailErr ≤ C_N a¹⁸ / P`, simultaneously `≤ 1 / a³` and
`≤ 1 / (4(K_rk(1 + 108(1 + C₀)²) + 1)a²)`. -/
theorem trans_reduction_error_eventually (C₀ c₀ C KZ : ℝ) (hC₀ : 0 ≤ C₀) (hKZ : 96 ≤ KZ)
    (hC : 0 ≤ C) :
    ∃ L₀ CN : ℝ, 1 ≤ L₀ ∧ 0 < CN ∧ ∀ a P ν ρi : ℝ, 0 < P → L₀ ≤ Real.log P → 9216 ≤ a →
      a ≤ 3 * Real.log P → Real.log P ≤ a → ν ∈ Icc (1 / 2 : ℝ) 1 → 0 ≤ ρi → ρi ≤ 20 * P →
      (21 ≤ KZ * Real.log P ∧ |c₀| + 1 ≤ KZ * Real.log P ∧ 8 * (KZ * Real.log P) ≤ P ∧
        8 * (4 * (C₀ + 1) + 2) * a * (KZ * Real.log P) ≤ P ∧ 18 * a * (KZ * Real.log P) ≤ P ∧
        3 * C * a ^ 6 / P ≤ 1 / 4 ∧ 2 * Real.exp a * (1 / P ^ 13) ≤ 1 ∧
        KZ * Real.log P + 1 ≤ P ∧ 1 ≤ P) ∧
      transBlockErr a P c₀ (KZ * Real.log P) (3 * C * a ^ 6 / P) C₀ (1 / 2) (1 / 9) (1 / P ^ 13) +
        2 * transTailErr a ρi (ν * P ^ 2 * (1 / 2)) (1 / P ^ 12) (KZ * Real.log P - 1) ≤
        CN * a ^ 18 / P ∧
      CN * a ^ 18 / P ≤ 1 / a ^ 3 ∧
      CN * a ^ 18 / P ≤ 1 / (4 * (rankOneConst * (1 + 108 * (1 + C₀) ^ 2) + 1) * a ^ 2) := by
  set Kz := C₀ + 1 with hKzd
  set BM := 4 * Kz + 36 * √Kz + 13 with hBMd
  have hKz0 : 0 ≤ Kz := by rw [hKzd]; linarith
  have hBM0 : 0 ≤ BM := by rw [hBMd]; positivity
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = KZ + BM + |c₀| + C + Crho + Cvv + Cplus + 4 := ⟨_, rfl⟩
  have hCrho := Crho_nonneg
  have hCvv := Cvv_nonneg
  have hCplus := Cplus_pos
  have hCb4 : 4 ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
  have hCb0 : 0 < Cb := by linarith
  obtain ⟨L₁, hL₁⟩ := eventually_pow_le_exp_half 18 (c := 1200000000 * Cb ^ 18) (by positivity)
  obtain ⟨CN, hCN⟩ : ∃ CN : ℝ, CN = 1200000000 * Cb ^ 18 := ⟨_, rfl⟩
  have hCN0 : 0 < CN := by rw [hCN]; positivity
  obtain ⟨L₂, hL₂⟩ := eventually_pow_le_exp_half 21 (c := CN * 3 ^ 21) (by positivity)
  set Kth : ℝ := 4 * (rankOneConst * (1 + 108 * (1 + C₀) ^ 2) + 1) with hKthd
  have hKth0 : 0 < Kth := by have := rankOneConst_pos; rw [hKthd]; positivity
  obtain ⟨L₃, hL₃⟩ := eventually_pow_le_exp_half 20 (c := CN * Kth * 3 ^ 20) (by positivity)
  refine ⟨max (max L₁ (max L₂ L₃)) (max 13 (|c₀| + 1)), CN,
    le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_right _ _)), hCN0,
    fun a P ν ρi hP0 hL ha ha3 hLa hν hρ0 hρ => ?_⟩
  set L := Real.log P with hLdef
  have hL13 : 13 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL1 : 1 ≤ L := by linarith
  have hLc : |c₀| + 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hLL₁ : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLL₂ : L₂ ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL
  have hLL₃ : L₃ ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL
  have hL0 : 0 ≤ L := by linarith
  have hPexp : P = Real.exp L := (Real.exp_log hP0).symm
  have hP1 : 1 ≤ P := by rw [hPexp]; exact Real.one_le_exp hL0
  have hP2 : 2 ≤ P := by
    rw [hPexp]; have := Real.add_one_le_exp L; linarith
  have hsP : Real.sqrt P = Real.exp (L / 2) := by
    rw [hPexp, show L = L / 2 + L / 2 by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    ring_nf
  have hsP1 : Real.sqrt P ≤ P := sqrt_le_self_of_one_le hP1
  set Λ := Cb * L with hΛdef
  have hΛ1 : 1 ≤ Λ := by rw [hΛdef]; nlinarith only [hCb4, hL1]
  have hΛ0 : 0 < Λ := by linarith only [hΛ1]
  have hbig : 1200000000 * Λ ^ 18 ≤ Real.sqrt P := by
    rw [hsP, hΛdef, mul_pow, ← mul_assoc]; exact hL₁ L hLL₁
  have ha0 : 0 < a := by linarith only [ha]
  have ha64 : 64 ≤ a := by linarith only [ha]
  have haΛ : a ≤ Λ := by rw [hΛdef]; nlinarith only [ha3, hCb4, hL1]
  set Z := KZ * L with hZdef
  have hZ1 : 96 ≤ Z := by rw [hZdef]; nlinarith only [hKZ, hL1]
  have hZΛ : Z ≤ Λ := by
    rw [hZdef, hΛdef]
    have hKZC : KZ ≤ Cb := by
      have habs := abs_nonneg c₀
      linarith only [hCb, hBM0, hC, hCrho, hCvv, hCplus, habs]
    nlinarith only [hKZC, hL1]
  have hBMΛ : BM ≤ Λ := by
    rw [hΛdef]
    have hBMC : BM ≤ Cb := by
      have habs := abs_nonneg c₀
      linarith only [hCb, hKZ, hC, hCrho, hCvv, hCplus, habs]
    nlinarith only [hBMC, hL1, hBM0]
  have hKzΛ : Kz ≤ Λ := by
    have hKBM : Kz ≤ BM := by
      have hs := Real.sqrt_nonneg Kz
      rw [hBMd]; linarith only [hKz0, hs]
    linarith only [hKBM, hBMΛ]
  have hcΛ : |c₀| ≤ Λ := by
    rw [hΛdef]
    have hcC : |c₀| ≤ Cb := by linarith only [hCb, hKZ, hBM0, hC, hCrho, hCvv, hCplus]
    have habs := abs_nonneg c₀
    nlinarith only [hcC, hL1, habs]
  have hCΛ : C ≤ Λ := by
    rw [hΛdef]
    have hCC : C ≤ Cb := by
      have habs := abs_nonneg c₀
      linarith only [hCb, hKZ, hBM0, hCrho, hCvv, hCplus, habs]
    nlinarith only [hCC, hL1, hC]
  have hCrΛ : Real.sqrt Crho ≤ Λ := by
    have hs := sqrt_le_one_add hCrho
    have h1 : 1 + Crho ≤ Cb := by
      have habs := abs_nonneg c₀
      linarith only [hCb, hKZ, hBM0, hC, hCvv, hCplus, habs]
    have h2 : Cb ≤ Λ := by rw [hΛdef]; nlinarith only [hCb4, hL1]
    linarith only [hs, h1, h2]
  have hCrΛ' : Crho ≤ Λ := by
    have h1 : Crho ≤ Cb := by
      have habs := abs_nonneg c₀
      linarith only [hCb, hKZ, hBM0, hC, hCvv, hCplus, habs]
    have h2 : Cb ≤ Λ := by rw [hΛdef]; nlinarith only [hCb4, hL1]
    linarith only [h1, h2]
  have hCpΛ : Real.sqrt Cplus ≤ Λ := by
    have hs := sqrt_le_one_add hCplus.le
    have h1 : 1 + Cplus ≤ Cb := by
      have habs := abs_nonneg c₀
      linarith only [hCb, hKZ, hBM0, hC, hCrho, hCvv, habs]
    have h2 : Cb ≤ Λ := by rw [hΛdef]; nlinarith only [hCb4, hL1]
    linarith only [hs, h1, h2]
  have hCvΛ : Real.sqrt Cvv ≤ Λ := by
    have hs := sqrt_le_one_add hCvv
    have h1 : 1 + Cvv ≤ Cb := by
      have habs := abs_nonneg c₀
      linarith only [hCb, hKZ, hBM0, hC, hCrho, hCplus, habs]
    have h2 : Cb ≤ Λ := by rw [hΛdef]; nlinarith only [hCb4, hL1]
    linarith only [hs, h1, h2]
  have hΛk : ∀ {k : ℕ}, k ≤ 18 → 1200000000 * Λ ^ k ≤ Real.sqrt P := fun hk =>
    le_trans (by gcongr) hbig
  have hδ0 : 0 ≤ 3 * C * a ^ 6 / P := by positivity
  have hδ : 3 * C * a ^ 6 / P ≤ 3 * Λ ^ 7 / P := by
    refine div_le_div_of_nonneg_right ?_ hP0.le
    calc 3 * C * a ^ 6 = 3 * (C * a ^ 6) := by ring
      _ ≤ 3 * (Λ * Λ ^ 6) := by gcongr
      _ = 3 * Λ ^ 7 := by ring
  have he2 : Real.exp (-(Z / 2)) ≤ 1 / P ^ 2 :=
    exp_neg_le_one_div_pow hP0 hL0 2 (by rw [hZdef]; push_cast; nlinarith only [hKZ, hL1])
  have he23 : Real.exp (-(2 * Z / 3)) ≤ 1 / P ^ 4 :=
    exp_neg_le_one_div_pow hP0 hL0 4 (by rw [hZdef]; push_cast; nlinarith only [hKZ, hL1])
  have he3 : Real.exp (-(Z / 3)) ≤ 1 / P ^ 2 :=
    exp_neg_le_one_div_pow hP0 hL0 2 (by rw [hZdef]; push_cast; nlinarith only [hKZ, hL1])
  have he48 : Real.exp (-((Z - 1) / 48)) ≤ 2 / P ^ 2 := by
    have e : -((Z - 1) / 48) = 1 / 48 + -(Z / 48) := by ring
    rw [e, Real.exp_add]
    have h1 : Real.exp (1 / 48) ≤ 2 := by
      have := Real.log_two_gt_d9
      calc Real.exp (1 / 48) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith only [this])
        _ = 2 := Real.exp_log (by norm_num)
    have h2 : Real.exp (-(Z / 48)) ≤ 1 / P ^ 2 :=
      exp_neg_le_one_div_pow hP0 hL0 2 (by rw [hZdef]; push_cast; nlinarith only [hKZ, hL1])
    calc Real.exp (1 / 48) * Real.exp (-(Z / 48)) ≤ 2 * (1 / P ^ 2) := by gcongr
      _ = 2 / P ^ 2 := by ring
  have hea : Real.exp a ≤ P ^ 3 := by
    rw [hPexp, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; linarith only [ha3])
  have hP8 : 2 ≤ P ^ 8 := by
    calc (2 : ℝ) ≤ P := hP2
      _ = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 8 := pow_le_pow_right₀ hP1 (by norm_num)
  have hεa : 2 * Real.exp a * (1 / P ^ 13) ≤ 1 / P ^ 2 := by
    calc 2 * Real.exp a * (1 / P ^ 13) ≤ 2 * P ^ 3 * (1 / P ^ 13) := by gcongr
      _ = 2 / P ^ 8 * (1 / P ^ 2) := by field_simp
      _ ≤ 1 * (1 / P ^ 2) := by
          gcongr; rw [div_le_one (by positivity)]; exact hP8
      _ = 1 / P ^ 2 := one_mul _
  have hεa1 : 2 * Real.exp a * (1 / P ^ 13) ≤ 1 :=
    hεa.trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ hP1)
  have hεP : 1 / P ^ 13 ≤ 1 / P ^ 4 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hP1 (by norm_num))
  have hT : Real.sqrt (1 / P ^ 12) ≤ 1 / P ^ 6 := by
    rw [show (1 : ℝ) / P ^ 12 = (1 / P ^ 6) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hw3 : ∀ {x : ℝ}, x ≤ 48 * Λ ^ 3 → x ≤ P := by
    intro x hx; have := hΛk (k := 3) (by norm_num); have hΛ3 : 0 ≤ Λ ^ 3 := by positivity
    linarith only [hx, this, hsP1, hΛ3]
  have hLP_le : 8 * (4 * Kz + 2) * a * Z ≤ 48 * Λ ^ 3 := by
    have h4K : 4 * Kz + 2 ≤ 6 * Λ := by linarith only [hKzΛ, hΛ1]
    calc 8 * (4 * Kz + 2) * a * Z ≤ 8 * (6 * Λ) * Λ * Λ := by gcongr
      _ = 48 * Λ ^ 3 := by ring
  have hΛ13 : Λ ≤ Λ ^ 3 := by simpa using pow_le_pow_right₀ hΛ1 (show 1 ≤ 3 by norm_num)
  have hΛ23 : Λ ^ 2 ≤ Λ ^ 3 := pow_le_pow_right₀ hΛ1 (show 2 ≤ 3 by norm_num)
  have h8Z_le : 8 * Z ≤ 48 * Λ ^ 3 := by linarith only [hZΛ, hΛ13, hΛ1]
  have h18aZ_le : 18 * a * Z ≤ 48 * Λ ^ 3 := by
    have h1 : a * Z ≤ Λ ^ 2 := by calc a * Z ≤ Λ * Λ := by gcongr
      _ = Λ ^ 2 := by ring
    linarith only [h1, hΛ23, hΛ13, hΛ1]
  have hZ1_le : Z + 1 ≤ 48 * Λ ^ 3 := by linarith only [hZΛ, hΛ1, hΛ13]
  refine ⟨⟨by linarith only [hZ1], by rw [hZdef]; nlinarith only [hKZ, hLc, hL1], hw3 h8Z_le,
    hw3 hLP_le, hw3 h18aZ_le, ?_, hεa1, hw3 hZ1_le, hP1⟩, ?_, ?_, ?_⟩
  · refine hδ.trans ?_
    rw [div_le_iff₀ hP0]
    have h7 := hΛk (k := 7) (by norm_num)
    have h70 : 0 ≤ Λ ^ 7 := by positivity
    linarith only [h7, hsP1, h70]
  · -- error ≤ CN a^18 / P
    have hB := transBlockErr_le (c₀ := c₀) hΛ1 hP1 ha64 haΛ (by linarith only [hZ1]) hZΛ hC₀
      hKzΛ hBMΛ hcΛ hCrΛ hCrΛ' hCpΛ hCvΛ hδ0 hδ (by positivity) hεa hεP he2 he23 he3
    have hKE0 : 0 ≤ ν * P ^ 2 * (1 / 2) := by have := hν.1; positivity
    have hKE : ν * P ^ 2 * (1 / 2) ≤ P ^ 2 := by
      have hν2' := hν.2; have hPsq := sq_nonneg P; nlinarith only [hν2', hPsq]
    have hTl := transTailErr_le (a := a) (Z₁ := Z - 1) hΛ1 hP1 ha64 hKE0 hKE hρ0 hρ hT he48
      hCrΛ hCvΛ
    have hΛ2 : Λ ^ 2 / P ≤ Λ ^ 18 / P :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ hΛ1 (by norm_num)) hP0.le
    have hΛ18P : 0 ≤ Λ ^ 18 / P := by positivity
    have hsum : transBlockErr a P c₀ Z (3 * C * a ^ 6 / P) C₀ (1 / 2) (1 / 9) (1 / P ^ 13) +
        2 * transTailErr a ρi (ν * P ^ 2 * (1 / 2)) (1 / P ^ 12) (Z - 1) ≤
        1200000000 * (Λ ^ 18 / P) := by linarith only [hB, hTl, hΛ2, hΛ18P]
    have hΛa : Λ ^ 18 ≤ Cb ^ 18 * a ^ 18 := by
      rw [hΛdef, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hLa 18) (by positivity)
    refine hsum.trans ?_
    rw [hCN]
    calc 1200000000 * (Λ ^ 18 / P) ≤ 1200000000 * (Cb ^ 18 * a ^ 18 / P) := by gcongr
      _ = 1200000000 * Cb ^ 18 * a ^ 18 / P := by ring
  · -- CN a^18 / P ≤ 1 / a^3
    have h1 : CN * a ^ 21 ≤ CN * 3 ^ 21 * L ^ 21 := by
      have hpow : a ^ 21 ≤ (3 * L) ^ 21 := pow_le_pow_left₀ ha0.le ha3 21
      rw [mul_pow] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow hCN0.le
      linarith only [hmul]
    have h2 := hL₂ L hLL₂
    have h3 : Real.exp (L / 2) ≤ P := by rw [hPexp]; exact Real.exp_le_exp.mpr (by linarith only [hL0])
    have h4 : CN * a ^ 21 ≤ P := by linarith only [h1, h2, h3]
    rw [div_le_div_iff₀ hP0 (by positivity)]
    calc CN * a ^ 18 * a ^ 3 = CN * a ^ 21 := by ring
      _ ≤ P := h4
      _ = 1 * P := (one_mul P).symm
  · -- CN a^18 / P ≤ 1 / (Kth * a^2)
    have h1 : CN * Kth * a ^ 20 ≤ CN * Kth * 3 ^ 20 * L ^ 20 := by
      have hpow : a ^ 20 ≤ (3 * L) ^ 20 := pow_le_pow_left₀ ha0.le ha3 20
      rw [mul_pow] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ CN * Kth)
      linarith only [hmul]
    have h2 := hL₃ L hLL₃
    have h3 : Real.exp (L / 2) ≤ P := by rw [hPexp]; exact Real.exp_le_exp.mpr (by linarith only [hL0])
    have h4 : CN * Kth * a ^ 20 ≤ P := by linarith only [h1, h2, h3]
    rw [div_le_div_iff₀ hP0 (by positivity)]
    calc CN * a ^ 18 * (Kth * a ^ 2) = CN * Kth * a ^ 20 := by ring
      _ ≤ P := h4
      _ = 1 * P := (one_mul P).symm

end TransErrors

/-! ### Q3.4: Theorem `transv4:theorem` for the constructed family -/

section TransFamily

/-- Per-`z` assembly helper for `transv4_family_uniform`, keeping `mZero`/`asmP` out of the
operator-norm and inversion unification context. -/
private lemma transv4_at_z {a ν C₀ Ps Z δ CN ρi : ℝ}
    (ha : 0 < a) (ha9 : 9216 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hC₀ : 0 ≤ C₀)
    (hPs0 : 0 < Ps) (hP1 : 1 ≤ Ps) (hZ21 : 21 ≤ Z) (hc0Z : |innerC0| + 1 ≤ Z)
    (h8Z : 8 * Z ≤ Ps) (hLPw : 8 * (4 * (C₀ + 1) + 2) * a * Z ≤ Ps) (hτP : 18 * a * Z ≤ Ps)
    (hδ0 : 0 ≤ δ) (hδ14 : δ ≤ 1 / 4) (hεEa : 2 * Real.exp a * (1 / Ps ^ 13) ≤ 1)
    (Pr : CoupledProfile) (hPμ0 : Pr.μ ∈ Icc (0 : ℝ) 1)
    (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hEb : ∀ x, Pr.E x ≤ ν * Ps ^ 2 * (1 / 2))
    (hq : ∀ η ∈ Icc (-Z) Z, |Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) - innerQ η| ≤ δ * innerQ η)
    (hw : ∀ η ∈ Icc (-Z) Z,
      |Real.sqrt (ν⁻¹ * Pr.F (xof Ps innerC0 η)) / Ps - uVec η| ≤ δ * uVec η)
    (hmass : ∀ η ∈ Icc 20 (Z + 1), 1 / 9 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2))
    (hcold : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ 1 / Ps ^ 13)
    (hρ : ∀ x, 0 < x → Real.sqrt (ν⁻¹ * Pr.F x) ≤ ρi)
    (hTi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet Ps innerC0 (Z - 1)))
    (hT : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 (Z - 1), ν⁻¹ * Pr.F x ≤ 1 / Ps ^ 12)
    {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm)
      (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    (hfin : transBlockErr a Ps innerC0 Z δ C₀ (1 / 2) (1 / 9) (1 / Ps ^ 13) +
        2 * transTailErr a ρi (ν * Ps ^ 2 * (1 / 2)) (1 / Ps ^ 12) (Z - 1) ≤ CN * a ^ 18 / Ps)
    (hth : CN * a ^ 18 / Ps ≤ 1 / (4 * (rankOneConst * (1 + 108 * (1 + C₀) ^ 2) + 1) * a ^ 2))
    {z : ℂ} (hzre : -(a / 16) ≤ z.re) (hM : 248832 * a ≤ (1 - ν) * ‖z - (a : ℂ)‖)
    (hCz : ‖z - (a : ℂ)‖ ≤ C₀ * a ^ 2) :
    z ∈ nonEig (ouGenLin ha) ∧
    z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) ∧
    ‖conjU (gaugeU (a := a) (c₀ := innerC0) hPs0).symm
        (schurOp (Pr.Sr (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) Pr.ME (Γ z) (Φ z)) -
      thresholdOp - cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL‖ ≤ CN * a ^ 18 / Ps ∧
    IsUnit (1 - conjU (gaugeU (a := a) (c₀ := innerC0) hPs0).symm
      (schurOp (Pr.Sr (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) Pr.ME (Γ z) (Φ z))) ∧
    IsUnit (1 - schurOp (Pr.Sr (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) Pr.ME (Γ z) (Φ z)) ∧
    ‖Ring.inverse (1 - conjU (gaugeU (a := a) (c₀ := innerC0) hPs0).symm
      (schurOp (Pr.Sr (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) Pr.ME (Γ z) (Φ z)))‖ ≤
      (218 * rankOneConst / (1 - ν)) * ((a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 / ‖z - (a : ℂ)‖ ^ 2) ∧
    (218 * rankOneConst / (1 - ν)) * ((a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 / ‖z - (a : ℂ)‖ ^ 2) ≤
      (218 * rankOneConst / (1 - ν)) * a ^ 2 ∧
    ‖Ring.inverse (1 - conjU (gaugeU (a := a) (c₀ := innerC0) hPs0).symm
      (schurOp (Pr.Sr (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) Pr.ME (Γ z) (Φ z)))‖ ≤
      2 * rankOneConst * (1 + 108 * (1 + C₀) ^ 2) * a ^ 2 := by
  have hre' : -((1 / 16 : ℝ) * a) ≤ z.re := by linarith only [hzre]
  obtain ⟨-, -, -, -, -, hz0, -, h4c, -, -⟩ :=
    trans_region_facts (by linarith only [ha9]) hν1 hν2 (by norm_num) (by norm_num) hC₀
      hre' hM hCz
  have hzΓ : z ∈ nonEig (ouGenLin ha) := mem_nonEig_ouGenLin ha (by linarith only [hzre, ha9]) hz0
  have hVμ : ∀ x, Pr.Vm.f x ≤ Pr.μ := fun x => by
    show Pr.μ - Pr.E x ≤ Pr.μ; linarith only [Pr.hE0 x]
  have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) :=
    mem_nonEig_commonLin_trans ha hν1 hν2.le Pr.Vm hVμ (by linarith only [ha9, hPμ0.2])
      (by norm_num) hre' h4c
  have B : TransBlockHyp a ν Pr.μ Ps innerC0 Z δ C₀ (1 / 2) (1 / 9) (1 / Ps ^ 13) z Pr.E Pr.F :=
    ⟨ha9, hC₀, hν1, hν2, hPμ0.1, hPμ0.2, hzre, hM, hCz, hP1, hZ21, hc0Z, h8Z, hLPw, hτP,
      hδ0, hδ14, hPEc, Pr.hE0, by norm_num, hEb, hPFc, Pr.hF0, hq, hw, by norm_num, hmass,
      by positivity, hεEa, hcold⟩
  have hred : ‖conjU (gaugeU (a := a) (c₀ := innerC0) hPs0).symm
        (schurOp (Pr.Sr (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) Pr.ME (Γ z) (Φ z)) -
      thresholdOp - cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL‖ ≤ CN * a ^ 18 / Ps :=
    (trans_opnorm Pr ha hν1 hν2 HΓ HΦ B (Z₁ := Z - 1) (by linarith only [hZ21])
      (le_of_eq (sub_add_cancel Z 1)) hρ hTi hT).trans hfin
  have hred_th := hred.trans hth
  obtain ⟨huŠ, hinv1, hinv2, hinv3⟩ :=
    trans_inverse_at (by linarith only [ha9]) hν1 hν2 hPμ0.1 hPμ0.2 hC₀ hzre hM hCz _ hred_th
  obtain ⟨huS, -, -⟩ :=
    trans_inverse_schur_at hPs0 (by linarith only [ha9]) hν1 hν2 hPμ0.1 hPμ0.2 hC₀ hzre hM hCz
      _ hred_th
  exact ⟨hzΓ, hzΦ, hred, huŠ, huS, hinv1, hinv2, hinv3⟩

set_option maxHeartbeats 2000000 in
/-- **Theorem `transv4:theorem` for the constructed family, uniform in `ν ∈ [1/2, 1)`** (Q3.4):
for any `ColdFamily K K'` and `0 < C₀`, there exist `β₀, C_N, K_inv` such that for all `β ≥ β₀`
and every `ν ∈ [1/2, 1)`, at the matching zero `mZero K K' β ν` with maximum scale `P_s` and
exact profile identifications, throughout `transv4:region`
(`Re z ≥ -(a/16)`, `248832 a ≤ (1 - ν)|z - a|`, `|z - a| ≤ C₀ a²`):
* `z ∈ nonEig` for both scalar operators;
* (`transv4:reduction`) `‖Š_z - S₀ - c_out(z)(v ⊗ u)‖ ≤ C_N a¹⁸ / P_s ≤ a⁻³`;
* (`transv4:inverse`) `I - Š_z` (and `I - S_z`) is invertible with
  `‖(I - Š_z)⁻¹‖ ≤ (218 K_rk / (1 - ν)) · (a² + |z - a|)² / |z - a|² ≤ (218 K_rk / (1 - ν)) a²`
  and uniformly in `ν ∈ [1/2, 1)` also `‖(I - Š_z)⁻¹‖ ≤ K_inv a²`. -/
theorem transv4_family_uniform {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {C₀ : ℝ}
    (hC₀ : 0 < C₀) :
    ∃ β₀ CN Kinv : ℝ, 0 < CN ∧ 0 < Kinv ∧ ∀ β ≥ β₀, ∀ (ν : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        P.μ ∈ Icc (0 : ℝ) 1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm)
          (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        CN * (mZero K K' β ν).2.2.2.1 ^ 18 / Ps ≤ 1 / (mZero K K' β ν).2.2.2.1 ^ 3 ∧
        ∀ z : ℂ, -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re →
          248832 * (mZero K K' β ν).2.2.2.1 ≤ (1 - ν) * ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ →
          ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ ≤ C₀ * (mZero K K' β ν).2.2.2.1 ^ 2 →
          z ∈ nonEig (ouGenLin ha) ∧
          z ∈ nonEig (commonLin ha hν1 hν2.le P.Vm) ∧
          ‖conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
              (schurOp (P.Sr (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)) -
            thresholdOp - cOut (mZero K K' β ν).2.2.2.1 ν P.μ z •
              (innerSL ℂ vL).smulRight uL‖ ≤ CN * (mZero K K' β ν).2.2.2.1 ^ 18 / Ps ∧
          IsUnit (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
            (schurOp (P.Sr (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z))) ∧
          IsUnit (1 - schurOp (P.Sr (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)) ∧
          ‖Ring.inverse (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
            (schurOp (P.Sr (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)))‖ ≤
            (218 * rankOneConst / (1 - ν)) *
              (((mZero K K' β ν).2.2.2.1 ^ 2 + ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖) ^ 2 /
                ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ ^ 2) ∧
          (218 * rankOneConst / (1 - ν)) *
              (((mZero K K' β ν).2.2.2.1 ^ 2 + ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖) ^ 2 /
                ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ ^ 2) ≤
            (218 * rankOneConst / (1 - ν)) * (mZero K K' β ν).2.2.2.1 ^ 2 ∧
          ‖Ring.inverse (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
            (schurOp (P.Sr (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)))‖ ≤
            Kinv * (mZero K K' β ν).2.2.2.1 ^ 2 := by
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF 13 (by norm_num)
  obtain ⟨C, hC, β₁, hdat⟩ := hdata (KN + 96) (by linarith only [hKN0])
  obtain ⟨β₂, hcp⟩ := coupledProfile_family hF
  obtain ⟨β₃, hmu⟩ := family_a_mu_large hF 9216 one_pos
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  obtain ⟨L₀, CN, hL₀1, hCN0, herr⟩ :=
    trans_reduction_error_eventually C₀ innerC0 C (KN + 96) hC₀.le (by linarith only [hKN0]) hC.le
  refine ⟨max (max β₁ β₂) (max (max β₃ β₄) (Real.exp L₀)), CN,
    2 * rankOneConst * (1 + 108 * (1 + C₀) ^ 2), hCN0,
    by have := rankOneConst_pos; positivity,
    fun β hβ ν hν1 hν2 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ₁, hβ₂⟩, ⟨hβ₃, hβ₄⟩, hβe⟩ := hβ
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  have hlL₀ : L₀ ≤ Real.log β := by rw [Real.le_log_iff_exp_le hβ0]; exact hβe
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, _ha5, _hla, ha3, hPstar, hrel, hhot, hc0, htail,
    hcold⟩ := hdat β hβ₁ ν hνI
  obtain ⟨Pr, hPE, -, hPμ, hPF, hPEc, hPFc, hPFb⟩ := hcp β hβ₂ ν hνI
  obtain ⟨ha9, hμpos, hμ1⟩ := hmu β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', -, hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  have ha : 0 < (mZero K K' β ν).2.2.2.1 := by linarith only [ha9]
  have hPμ0 : Pr.μ ∈ Icc (0 : ℝ) 1 := by rw [hPμ]; exact ⟨hμpos.le, hμ1⟩
  obtain ⟨Γ, HΓ, -, -, -⟩ := thermal_resolvent_family ha
  obtain ⟨Φ, HΦ, -, -, -⟩ := fuel_resolvent_family ha hν1 hν2.le Pr.Vm
  set Ps := asmP K K' β ν (mZero K K' β ν) ξm with hPsdef
  set Z := (KN + 96) * Real.log Ps with hZdef
  -- `P_s ≤ 2 P_*(a)` so `log P_s ≤ a`
  have hPs' : asmP K K' β ν (mZero K K' β ν) ξm' = Ps := by
    have h1 := hmax ξm' hξm'
    have h2 := hmax' ξm hξm
    simp only [hPsdef, asmP]
    rw [le_antisymm h1 h2]
  have hcz : 1 ≤ cutZ β := by unfold cutZ; have := Fa.hlog; linarith only [this]
  have hcz5 : 1 ≤ cutZ β ^ 5 := one_le_pow₀ hcz
  have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 := by
    have hsmallF := Fa.hsmall; have hε0 := Fa.hε0
    have h1 : 10 ^ 25 * asmEps K K' β ν * 1 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
      mul_le_mul_of_nonneg_left hcz5 (by positivity)
    linarith only [hsmallF, h1]
  have hPup : Ps ≤ 2 * Pstar (mZero K K' β ν).2.2.2.1 := by
    rw [hPs'] at hratio
    have hPb := Fa.Pb_pos
    have h1 := (abs_le.mp (hratio.trans hεs)).2
    rw [div_sub_one hPb.ne', div_le_iff₀ hPb] at h1
    linarith only [h1]
  have hlogPa : Real.log Ps ≤ (mZero K K' β ν).2.2.2.1 := by
    obtain ⟨-, hPhi⟩ := Pstar_bounds (show (1 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 by linarith only [ha9])
    exact log_le_of_le_sqrt_exp (by linarith only [ha9]) hPs0 (by linarith only [hPup, hPhi])
  have hlogP : Real.log β ≤ Real.log Ps := Real.log_le_log hβ0 hβP
  have hLP : L₀ ≤ Real.log Ps := le_trans hlL₀ hlogP
  have hPstar0 : 0 ≤ Pstar (mZero K K' β ν).2.2.2.1 := Fa.Pb_pos.le
  obtain ⟨hwin, hfin, hsmall, hth⟩ := herr (mZero K K' β ν).2.2.2.1 Ps ν
    (10 * Pstar (mZero K K' β ν).2.2.2.1) hPs0 hLP ha9 ha3 hlogPa hνI
    (by positivity) (by linarith only [hPstar])
  obtain ⟨hZ21, hc0Z, h8Z, hLPw, hτP, hδ14, hεEa, hZ1P, hP1⟩ := hwin
  rw [← hZdef] at hZ21 hc0Z h8Z hLPw hτP hZ1P hfin
  have hlog1 : 1 ≤ Real.log Ps := le_trans hL₀1 hLP
  have hKNZ : KN * Real.log Ps ≤ Z - 1 := by rw [hZdef]; nlinarith only [hlog1]
  have hFR : ∀ x, 0 < x → Pr.F x = asmR K K' β ν (mZero K K' β ν) x := fun x hx0 => by
    rw [hPF]; unfold profE asmR; rw [max_eq_left hx0.le]
  obtain ⟨hTi, hT⟩ := family_tail_mass Fa hPs0 hKNZ (by positivity) hc0 htail hFR
  have hxc : 1 / 2 ≤ xof Ps innerC0 (-Z) := by
    unfold xof
    have h1 : -(1 / 2 : ℝ) ≤ (-Z - innerC0) / Ps := by
      have habs := le_abs_self innerC0
      rw [le_div_iff₀ hPs0]; linarith only [h8Z, hc0Z, habs, hPs0]
    linarith only [h1]
  have hx : ∀ η ∈ Icc (-Z) Z, 0 ≤ xof Ps innerC0 η := fun η hη => by
    have h1 : xof Ps innerC0 (-Z) ≤ xof Ps innerC0 η := by
      unfold xof
      have h2 := div_le_div_of_nonneg_right
        (show -Z - innerC0 ≤ η - innerC0 by linarith only [hη.1]) hPs0.le
      linarith only [h2]
    linarith only [hxc, h1]
  have hrel' : ∀ η ∈ Icc (-Z) Z,
      |momQ K K' β ν (mZero K K' β ν) Ps η / innerQ η - 1| ≤
        C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps ∧
      |momF K K' β ν (mZero K K' β ν) Ps η / innerTheta η - 1| ≤
        C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps :=
    fun η hη => hrel η (abs_le.mpr ⟨hη.1, hη.2⟩)
  have h3e : 3 * C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps =
      3 * (C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps) := by ring
  have hε0' : 0 ≤ C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps := by positivity
  have hε1 : C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps ≤ 1 := by linarith only [hδ14, h3e, hε0']
  have hεδ : 3 * (C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps) ≤
      3 * C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps := le_of_eq h3e.symm
  have hεδ1 : C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps ≤
      3 * C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps := by linarith only [hε0', h3e]
  have hρ : ∀ x, 0 < x → Real.sqrt (ν⁻¹ * Pr.F x) ≤ 10 * Pstar (mZero K K' β ν).2.2.2.1 :=
    fun x _ => family_hρ hν0 hPstar0 hPFb x
  have hcoldε : Real.exp (-((13 : ℝ) * Real.log Ps)) ≤ 1 / Ps ^ 13 := by
    rw [one_div_pow_eq_exp hPs0 13]; push_cast; exact le_rfl
  have hEb' : ∀ x, Pr.E x ≤ ν * Ps ^ 2 * (1 / 2) := fun x => by
    rw [hPE]; exact family_hEb hν0 hmax x
  have hq' : ∀ η ∈ Icc (-Z) Z, |Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) - innerQ η| ≤
      (3 * C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps) * innerQ η := by
    rw [hPE]; exact family_hq hx (fun η hη => (hrel' η hη).1) hεδ1
  have hw' : ∀ η ∈ Icc (-Z) Z, |Real.sqrt (ν⁻¹ * Pr.F (xof Ps innerC0 η)) / Ps - uVec η| ≤
      (3 * C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps) * uVec η :=
    family_hw Fa hν0 hPs0 hx hrel' hε1 hεδ hPF
  have hmass' : ∀ η ∈ Icc 20 (Z + 1), 1 / 9 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) := by
    rw [hPE]; exact family_hmass hPs0 (by linarith only [hxc]) (by positivity) hZ1P hhot
  have hcold' : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ 1 / Ps ^ 13 := by
    rw [hPE]; exact family_hcold hPs0 (by linarith only [hKNZ]) hcold hcoldε
  exact ⟨ha, Pr, Γ, Φ, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, ⟨ξm, hξm, hmax, rfl⟩,
    hsmall, fun z hzre hM hCz =>
      transv4_at_z ha ha9 hν1 hν2 hC₀.le hPs0 hP1 hZ21 hc0Z h8Z hLPw hτP
        (by positivity) hδ14 hεEa Pr hPμ0 hPEc hPFc hEb' hq' hw' hmass' hcold'
        hρ hTi hT HΓ HΦ hfin hth hzre hM hCz⟩

/-- **Theorem `transv4:theorem` for the constructed family** (fixed `ν ∈ [1/2, 1)`, literal paper
statement with `M = 248832 / (1 - ν)` and `c_strip = 1/16`):
for `β ≥ β₀`, on `Re z ≥ -(a/16)`, `M a ≤ |z - a| ≤ C₀ a²`:
* (`transv4:reduction`) `‖Š_z - S₀ - c_out(z) w⟨ϑw, ·⟩‖ ≤ C_N a¹⁸ / P_s ≤ a⁻³`;
* (`transv4:inverse`) `I - Š_z` is invertible with
  `‖(I - Š_z)⁻¹‖ ≤ C · (a² + |z - a|)² / |z - a|² ≤ C · a²`. -/
theorem transv4_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν C₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hC₀ : 0 < C₀) :
    ∃ M β₀ CN Cinv : ℝ, 0 < M ∧ 0 < CN ∧ 0 < Cinv ∧ ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        P.μ ∈ Icc (0 : ℝ) 1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm)
          (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        CN * (mZero K K' β ν).2.2.2.1 ^ 18 / Ps ≤ 1 / (mZero K K' β ν).2.2.2.1 ^ 3 ∧
        ∀ z : ℂ, -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re →
          M * (mZero K K' β ν).2.2.2.1 ≤ ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ →
          ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ ≤ C₀ * (mZero K K' β ν).2.2.2.1 ^ 2 →
          z ∈ nonEig (ouGenLin ha) ∧
          z ∈ nonEig (commonLin ha hν1 hν2.le P.Vm) ∧
          ‖conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
              (schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ z) (Φ z)) -
            thresholdOp - cOut (mZero K K' β ν).2.2.2.1 ν P.μ z •
              (innerSL ℂ vL).smulRight uL‖ ≤ CN * (mZero K K' β ν).2.2.2.1 ^ 18 / Ps ∧
          IsUnit (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
            (schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ z) (Φ z))) ∧
          IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ z) (Φ z)) ∧
          ‖Ring.inverse (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
            (schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ z) (Φ z)))‖ ≤
            Cinv * (((mZero K K' β ν).2.2.2.1 ^ 2 + ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖) ^ 2 /
              ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ ^ 2) ∧
          Cinv * (((mZero K K' β ν).2.2.2.1 ^ 2 + ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖) ^ 2 /
              ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ ^ 2) ≤
            Cinv * (mZero K K' β ν).2.2.2.1 ^ 2 := by
  have h1ν : 0 < 1 - ν := by linarith
  obtain ⟨β₀, CN, _Kinv, hCN0, -, hfam⟩ := transv4_family_uniform hF hC₀
  refine ⟨248832 / (1 - ν), β₀, CN, 218 * rankOneConst / (1 - ν), by positivity, hCN0,
    by have := rankOneConst_pos; positivity, fun β hβ => ?_⟩
  obtain ⟨ha, Pr, Γ, Φ, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, hξ, hsmall, hz⟩ :=
    hfam β hβ ν hν1 hν2
  refine ⟨ha, Pr, Γ, Φ, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, hξ, hsmall,
    fun z hzre hM hC => ?_⟩
  have hM' : 248832 * (mZero K K' β ν).2.2.2.1 ≤
      (1 - ν) * ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h1ν] at hM; linarith
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hz z hzre hM' hC
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end TransFamily

end ThermoBlowup.TransRed
