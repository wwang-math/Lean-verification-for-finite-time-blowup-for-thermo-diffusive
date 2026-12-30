/-
# Lemma `hotflatv5:reference`, the profile part, for the constructed family

Past the hot cut `b_h = R + 80 log P/P` (Lemma `hotfuelv5:profile` with `A_* = 1`), the actual
reference profile satisfies `(hotflatv5:depth)` in the form `w₀ = 2 log P - 2 log x + O(1)`
(`|w₀ - (2 log P - 2 log x)| ≤ log 50`) and `(hotflatv5:spatial)`:
`|w₀'| + x|w₀''| ≤ 6/x`, `|xw₀' + 2| ≤ 3/a` (`= o(1)`) and `|β∂_βw₀| ≤ 450`.
The phase identities and the slow parameters of the lemma concern the moving frame and are not
part of this statement.
-/
import ThermoBlowup.HotFuelFamily

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 8000000 in
/-- **Lemma `hotflatv5:reference`, `(hotflatv5:depth)` and `(hotflatv5:spatial)`, for the
constructed family**: past `b_h = R + 80 log P/P`, `|w₀ - (2 log P - 2 log x)| ≤ log 50`,
`|w₀'| + x|w₀''| ≤ 6/x`, `|xw₀' + 2| ≤ 3/a` and `|β∂_βw₀| ≤ 450`. -/
theorem hot_flat_reference_family (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ x ≥ aR β (mZero K K' β ν) + 20 * (1 + 3) * log (Pstar (famA K K' ν β)) /
          Pstar (famA K K' ν β),
        |asmW K K' β ν (mZero K K' β ν) x -
          (2 * log (Pstar (famA K K' ν β)) - 2 * log x)| ≤ log 50 ∧
        (∃ w'', HasDerivAt (asmW' K K' β ν (mZero K K' β ν)) w'' x ∧
          |asmW' K K' β ν (mZero K K' β ν) x| + x * |w''| ≤ 6 / x) ∧
        |x * asmW' K K' β ν (mZero K K' β ν) x + 2| ≤ 3 / famA K K' ν β ∧
        (∃ wd, HasDerivAt (fun β => asmW K K' β ν (mZero K K' β ν) x) wd β ∧ |β * wd| ≤ 450) := by
  obtain ⟨βH, hH⟩ := hot_fuel_profile_family hF (Astar := 1) le_rfl
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨max βH (max βZ βA), fun β hβ ν hν x hx => ?_⟩
  have bH := le_of_max_le_left hβ
  have bZ := le_of_max_le_left (le_of_max_le_right hβ)
  have bA := le_of_max_le_right (le_of_max_le_right hβ)
  obtain ⟨hy, hy0⟩ := hZ β bZ ν hν
  have F := hA β bA ν hν _ hy hy0
  obtain ⟨-, hα, hpt⟩ := hH β bH ν hν
  obtain ⟨-, -, hlog, hwd, -, -, -, hw1, -, hFav, w'', hw'', hw2⟩ := hpt x hx
  have ha : (50000 : ℝ) ≤ famA K K' ν β := F.ha
  have hP8 : (10 : ℝ) ^ 8 ≤ Pstar (famA K K' ν β) := F.hPb
  have hPβ := F.hPβ
  have hβ0 := F.hβ
  have hbig := F.hbig
  have hZ := F.Z_ge
  have hβ2 : 2 ≤ β := by
    have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ (by linarith)
    nlinarith
  have hPa : famA K K' ν β ≤ Pstar (famA K K' ν β) := by
    have h := (abs_le.mp hPβ).1
    have h' : β * famA K K' ν β - 4 * β ≤ Pstar (famA K K' ν β) := by
      have : β * (mZero K K' β ν).2.2.2.1 - 4 * β ≤ Pstar (mZero K K' β ν).2.2.2.1 := by linarith
      exact this
    nlinarith
  have hcut : 0 ≤ 20 * (1 + 3) * log (Pstar (famA K K' ν β)) / Pstar (famA K K' ν β) := by
    have : 0 ≤ log (Pstar (famA K K' ν β)) := Real.log_nonneg (by linarith)
    have : 0 < Pstar (famA K K' ν β) := by linarith
    positivity
  have hx1 : 1 ≤ x := by
    have hR : (1 : ℝ) ≤ aR β (mZero K K' β ν) := F.hR1
    have : x ≥ aR β (mZero K K' β ν) + 20 * (1 + 3) * log (Pstar (famA K K' ν β)) /
      Pstar (famA K K' ν β) := hx
    linarith
  have hx0 : 0 < x := by linarith
  set a := famA K K' ν β with hadef
  set P := Pstar a with hPdef
  set α := famMu K K' ν β / a with hαdef
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hQ1 : P ^ (-(1 : ℝ)) = P⁻¹ := Real.rpow_neg_one P
  rw [hQ1] at hw1 hFav
  have hPi : P⁻¹ ≤ 1 / a := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le ha0 hPa
  have hPi0 : 0 < P⁻¹ := inv_pos.mpr hP0
  -- `|w₀'| ≤ 3/x`
  have hxr : x ^ (-3 + α) ≤ x⁻¹ := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hx1 (show -3 + α ≤ -1 by linarith)
    rwa [Real.rpow_neg_one] at h1
  have hx3 : 1 / x ^ 3 ≤ 1 / x := one_div_le_one_div_of_le hx0 (le_self_pow₀ hx1 (by norm_num))
  have hw' : |asmW' K K' β ν (mZero K K' β ν) x| ≤ 3 / x := by
    have h1 : 2 / (a * x ^ 3) ≤ 2 / a * (1 / x) := by
      rw [show 2 / (a * x ^ 3) = 2 / a * (1 / x ^ 3) by field_simp]
      exact mul_le_mul_of_nonneg_left hx3 (by positivity)
    have h2 : P⁻¹ * x ^ (-3 + α) / a ≤ 1 / a * (1 / x) := by
      have h3 : P⁻¹ * x ^ (-3 + α) ≤ 1 * x⁻¹ :=
        mul_le_mul (by linarith [hPi, show 1 / a ≤ 1 by rw [div_le_one ha0]; linarith])
          hxr (Real.rpow_nonneg hx0.le _) zero_le_one
      rw [one_mul, inv_eq_one_div x] at h3
      calc P⁻¹ * x ^ (-3 + α) / a ≤ (1 / x) / a := div_le_div_of_nonneg_right h3 ha0.le
        _ = 1 / a * (1 / x) := by ring
    have h4 : 3 / a ≤ 1 := by rw [div_le_one ha0]; linarith
    have h5 := abs_sub (asmW' K K' β ν (mZero K K' β ν) x + 2 / x) (2 / x)
    rw [show asmW' K K' β ν (mZero K K' β ν) x + 2 / x - 2 / x =
      asmW' K K' β ν (mZero K K' β ν) x by ring, abs_of_pos (by positivity : (0 : ℝ) < 2 / x)] at h5
    have h6 : 2 / a * (1 / x) + 1 / a * (1 / x) = 3 / a * (1 / x) := by ring
    have h7 : 3 / a * (1 / x) ≤ 1 / x := by
      calc 3 / a * (1 / x) ≤ 1 * (1 / x) := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = 1 / x := one_mul _
    have h8 : 2 / x + 1 / x = 3 / x := by ring
    linarith
  refine ⟨hlog, ⟨w'', hw'', ?_⟩, ?_, hwd⟩
  · have h1 : x * |w''| ≤ 3 / x := by
      calc x * |w''| ≤ x * (3 / x ^ 2) := mul_le_mul_of_nonneg_left hw2 hx0.le
        _ = 3 / x := by field_simp
    have h2 : 3 / x + 3 / x = 6 / x := by ring
    linarith
  · have h1 : 2 / (a * x ^ 2) ≤ 2 / a := by
      apply div_le_div_of_nonneg_left (by norm_num) ha0
      exact le_mul_of_one_le_right ha0.le (one_le_pow₀ hx1)
    have h2 : P⁻¹ * x ^ (-(7 / 4 : ℝ)) ≤ 1 / a := by
      have h3 : x ^ (-(7 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
      calc P⁻¹ * x ^ (-(7 / 4 : ℝ)) ≤ P⁻¹ * 1 := mul_le_mul_of_nonneg_left h3 hPi0.le
        _ ≤ 1 / a := by rw [mul_one]; exact hPi
    have h4 : 2 / a + 1 / a = 3 / a := by ring
    linarith

end ThermoBlowup
