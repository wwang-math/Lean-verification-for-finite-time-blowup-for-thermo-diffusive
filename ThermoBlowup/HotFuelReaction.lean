/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Corollary `hotfuelv5:reaction`: the first two assertions

Under Theorem `hotfuelv5:theorem`, `0 ≤ 𝓕 ≤ F̄` with the barrier
`F̄ = C_*aδ²P_b^{−J}E₀^{−1}(b_h/x)^{1/2}` (equation `hotfuelv5:barrier`, `k_f = 1/2`). Then
`E₀𝓕 ≤ C_*aδ²P_b^{−J}(b_h/x)^{1/2}`, and with the reference lower bound
`E₀ ≥ c_hP_b²x^{−2}` and `b_h ≤ 2`, `𝓕 ≤ (2C_*a/c_h)δ²P_b^{−J−2}x^{3/2}`
(`hot_fuel_reaction`).
-/
import ThermoBlowup.CrossingReaction

open Real Set

namespace ThermoBlowup

/-- **Corollary `hotfuelv5:reaction`, the first two assertions.** -/
theorem hot_fuel_reaction {Cs a δ P J bh x E₀ F ch : ℝ} (hCs : 0 ≤ Cs) (ha : 0 ≤ a)
    (hP : 0 < P) (hbh : 0 < bh) (hbh2 : bh ≤ 2) (hx : bh ≤ x) (hE₀ : 0 < E₀) (hch : 0 < ch)
    (hF : F ≤ Cs * a * δ ^ 2 * P ^ (-J) * E₀⁻¹ * (bh / x) ^ ((1 : ℝ) / 2))
    (hElow : ch * P ^ 2 * x⁻¹ ^ 2 ≤ E₀) :
    E₀ * F ≤ Cs * a * δ ^ 2 * P ^ (-J) * (bh / x) ^ ((1 : ℝ) / 2) ∧
      F ≤ 2 * Cs * a / ch * δ ^ 2 * P ^ (-J - 2) * x ^ ((3 : ℝ) / 2) := by
  have hx0 : 0 < x := lt_of_lt_of_le hbh hx
  have hA : 0 ≤ Cs * a * δ ^ 2 * P ^ (-J) := by positivity
  have hr : 0 ≤ (bh / x) ^ ((1 : ℝ) / 2) := by positivity
  constructor
  · have := mul_le_mul_of_nonneg_left hF hE₀.le
    calc E₀ * F ≤ E₀ * (Cs * a * δ ^ 2 * P ^ (-J) * E₀⁻¹ * (bh / x) ^ ((1 : ℝ) / 2)) := this
      _ = Cs * a * δ ^ 2 * P ^ (-J) * (bh / x) ^ ((1 : ℝ) / 2) := by
          field_simp
  · -- `E₀⁻¹ ≤ x²/(c_hP²)` and `(b_h/x)^{1/2} ≤ √2 x^{−1/2}`
    have hinv : E₀⁻¹ ≤ x ^ 2 / (ch * P ^ 2) := by
      rw [inv_le_comm₀ hE₀ (by positivity), inv_div]
      calc ch * P ^ 2 / x ^ 2 = ch * P ^ 2 * x⁻¹ ^ 2 := by rw [inv_pow, div_eq_mul_inv]
        _ ≤ E₀ := hElow
    have hroot : (bh / x) ^ ((1 : ℝ) / 2) ≤ 2 * x ^ (-((1 : ℝ) / 2)) := by
      rw [div_rpow hbh.le hx0.le, rpow_neg hx0.le, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc bh ^ ((1 : ℝ) / 2) ≤ 2 ^ ((1 : ℝ) / 2) := rpow_le_rpow hbh.le hbh2 (by norm_num)
        _ ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := rpow_one 2
    have hPJ : P ^ (-J) = P ^ (-J - 2) * P ^ 2 := by
      rw [← rpow_natCast P 2, ← rpow_add hP]
      congr 1
      push_cast
      ring
    have hx32 : x ^ 2 * x ^ (-((1 : ℝ) / 2)) = x ^ ((3 : ℝ) / 2) := by
      rw [show ((3 : ℝ) / 2) = (2 : ℝ) + -((1 : ℝ) / 2) by norm_num, rpow_add hx0]
      norm_cast
    calc F ≤ Cs * a * δ ^ 2 * P ^ (-J) * E₀⁻¹ * (bh / x) ^ ((1 : ℝ) / 2) := hF
      _ ≤ Cs * a * δ ^ 2 * P ^ (-J) * (x ^ 2 / (ch * P ^ 2)) * (2 * x ^ (-((1 : ℝ) / 2))) := by
          gcongr
      _ = 2 * Cs * a / ch * δ ^ 2 * (P ^ (-J) / P ^ 2) * (x ^ 2 * x ^ (-((1 : ℝ) / 2))) := by
          field_simp
      _ = 2 * Cs * a / ch * δ ^ 2 * P ^ (-J - 2) * x ^ ((3 : ℝ) / 2) := by
          rw [hx32, hPJ]
          field_simp

end ThermoBlowup
