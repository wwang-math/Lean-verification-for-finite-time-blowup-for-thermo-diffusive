/-
# The profile comparison (H5) for the constructed family

Hypothesis (H5) of Section `uc8:profile` (used in Theorem `centralpinv4:theorem` and in the
pinned estimates): on every strip `|η| ≤ K log P`, `|F_a/P - (h, -h)| ≤ N(a)/P`, where
`F_a = (-xf', -xw' - 2)`, `h = -ϑ' = √F(ϑ)` (`thw`) and `x = 1 + (η - c₀)/P`. For the
constructed family this follows from the relative comparison of `extcutv4:relative`
(`ext_relative`): `f'/P = -h(1 + δ₁)`, `w'/P = h + δ₂`, `|δ₁|, |δ₂| ≤ Ca⁶/P`, with
`|x - 1| ≤ (K log P + 2)/P`, `0 < h ≤ 1` and `log P ≤ a + 2`.
-/
import ThermoBlowup.HighCoeffFamily
import ThermoBlowup.RelFinal

open Real Set Filter Topology

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **(H5) for the constructed family.** For every `K > 0` there is `C` such that for all large
`β`, uniformly in `ν ∈ [1/2, 1]`, at the matching zero (with a maximum point `ξm` of `w` and the
maximum-defined scale `P`), on `|η| ≤ K log P`, with `x = 1 + (η - c₀)/P`:
`|(F_a)_u/P - h(η)| + |(F_a)_v/P + h(η)| ≤ 2(K(a + 2) + 3)(1 + Ca⁶)/P`, `h = thw = -ϑ'`. -/
theorem profile_H5 (hF : ColdFamily K K') {Kc : ℝ} (hK : 0 < Kc) :
    ∃ C : ℝ, 0 < C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ y ∈ (matchData K K' β ν).box, (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        ∀ η, |η| ≤ Kc * log (asmP K K' β ν y ξm) →
          |-((1 + (η - innerC0) / asmP K K' β ν y ξm) *
                asmF' K K' β ν y (1 + (η - innerC0) / asmP K K' β ν y ξm)) /
              asmP K K' β ν y ξm - thw η| +
            |(-((1 + (η - innerC0) / asmP K K' β ν y ξm) *
                asmW' K K' β ν y (1 + (η - innerC0) / asmP K K' β ν y ξm)) - 2) /
              asmP K K' β ν y ξm + thw η| ≤
          2 * (Kc * (y.2.2.2.1 + 2) + 2 + 1) * (1 + C * y.2.2.2.1 ^ 6) / asmP K K' β ν y ξm := by
  obtain ⟨C, hC, β₁, hR⟩ := ext_relative hF hK
  obtain ⟨β₂, hS⟩ := asm_scale hF
  refine ⟨C, hC, max β₁ β₂, fun β hβ ν hν y hy hG => ?_⟩
  obtain ⟨ξm, hξm, hmax, hrel⟩ := hR β (le_trans (le_max_left _ _) hβ) ν hν y hy hG
  obtain ⟨F, ξm', hξm', hmax', hP0, hPr⟩ := hS β (le_trans (le_max_right _ _) hβ) ν hν y hy hG
  have hww : asmW K K' β ν y ξm = asmW K K' β ν y ξm' :=
    le_antisymm (hmax' ξm hξm) (hmax ξm' hξm')
  have hPP : asmP K K' β ν y ξm = asmP K K' β ν y ξm' := by unfold asmP; rw [hww]
  rw [← hPP] at hP0 hPr
  refine ⟨ξm, hξm, hmax, fun η hη => ?_⟩
  obtain ⟨h1, h2⟩ := hrel η hη
  set P := asmP K K' β ν y ξm with hPdef
  set x := 1 + (η - innerC0) / P with hx
  set a := y.2.2.2.1 with ha
  have ha1 : 1 ≤ a := by linarith [F.ha]
  have hc := innerC0_bounds
  -- `log P ≤ a + 2`
  have hPb := F.Pb_pos
  obtain ⟨hεZ, hε1⟩ := F.eps_tiny
  have hε0 := F.hε0
  have hP2 : P ≤ 2 * Pstar a := by
    have h := (abs_le.mp hPr).2
    have h3 : P / Pstar a ≤ 2 := by linarith
    rwa [div_le_iff₀ hPb] at h3
  have hlogP : log P ≤ a + 2 := by
    have h1' := (log_Pstar ha1).2
    have h2' := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < a)
    have h3 : log P ≤ log (2 * Pstar a) := Real.log_le_log hP0 hP2
    rw [Real.log_mul (by norm_num) hPb.ne'] at h3
    have h4 := Real.log_two_lt_d9
    have h5 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hP1 : 1 ≤ P := by
    have h := (abs_le.mp hPr).1
    have h3 : 1 / 2 ≤ P / Pstar a := by linarith
    rw [le_div_iff₀ hPb] at h3
    linarith [F.hPb]
  have hlogP0 : 0 ≤ log P := Real.log_nonneg hP1
  -- `|x - 1| ≤ (K(a + 2) + 2)/P`
  set D := Kc * (a + 2) + 2 with hD
  have hD0 : 0 ≤ D := by positivity
  have hx1 : |x - 1| ≤ D / P := by
    have e : x - 1 = (η - innerC0) / P := by rw [hx]; ring
    rw [e, abs_div, abs_of_pos hP0]
    apply div_le_div_of_nonneg_right _ hP0.le
    have h3 := abs_sub η innerC0
    have h4 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h5 : Kc * log P ≤ Kc * (a + 2) := mul_le_mul_of_nonneg_left hlogP hK.le
    linarith
  -- the relative errors
  have hth := thw_pos η
  have hth1 := thw_le_one η
  set δ₁ := asmF' K K' β ν y x / P / -thw η - 1 with hδ₁
  set δ₂ := asmW' K K' β ν y x / P - thw η with hδ₂
  have hδ1 : |δ₁| ≤ C * a ^ 6 / P := by
    have := abs_nonneg (momQ K K' β ν y P η / innerQ η - 1)
    have := abs_nonneg (momF K K' β ν y P η / innerTheta η - 1)
    linarith
  have hδ2 : |δ₂| ≤ C * a ^ 6 / P := by
    have := abs_nonneg (asmF' K K' β ν y x / (P * asmF K K' β ν y x) + thw η / innerTheta η)
    linarith
  have hq : asmF' K K' β ν y x / P / -thw η * -thw η = asmF' K K' β ν y x / P :=
    div_mul_cancel₀ _ (neg_ne_zero.mpr hth.ne')
  have hf' : asmF' K K' β ν y x / P = -thw η * (1 + δ₁) := by
    rw [hδ₁]; linarith [hq]
  have hw' : asmW' K K' β ν y x / P = thw η + δ₂ := by rw [hδ₂]; ring
  have hCa : 0 ≤ C * a ^ 6 / P := by positivity
  -- the two components
  have hu : -(x * asmF' K K' β ν y x) / P - thw η = thw η * ((x - 1) + x * δ₁) := by
    have e : -(x * asmF' K K' β ν y x) / P = -x * (asmF' K K' β ν y x / P) := by ring
    rw [e, hf']; ring
  have hv : (-(x * asmW' K K' β ν y x) - 2) / P + thw η =
      -(thw η * (x - 1)) - x * δ₂ - 2 / P := by
    have e : (-(x * asmW' K K' β ν y x) - 2) / P = -x * (asmW' K K' β ν y x / P) - 2 / P := by
      ring
    rw [e, hw']; ring
  have hxabs : |x| ≤ 1 + |x - 1| := by
    have := abs_add_le (x - 1) 1
    rw [sub_add_cancel, abs_one] at this
    linarith
  have hcross : |x - 1| * |δ₁| ≤ D / P * (C * a ^ 6) := by
    have h3 : |δ₁| ≤ C * a ^ 6 := by
      have : C * a ^ 6 / P ≤ C * a ^ 6 := div_le_self (by positivity) hP1
      linarith
    exact mul_le_mul hx1 h3 (abs_nonneg _) (by positivity)
  have hcross2 : |x - 1| * |δ₂| ≤ D / P * (C * a ^ 6) := by
    have h3 : |δ₂| ≤ C * a ^ 6 := by
      have : C * a ^ 6 / P ≤ C * a ^ 6 := div_le_self (by positivity) hP1
      linarith
    exact mul_le_mul hx1 h3 (abs_nonneg _) (by positivity)
  have hbu : |-(x * asmF' K K' β ν y x) / P - thw η| ≤ D / P + C * a ^ 6 / P + D / P * (C * a ^ 6) := by
    rw [hu, abs_mul, abs_of_pos hth]
    have h3 : |(x - 1) + x * δ₁| ≤ |x - 1| + |x| * |δ₁| := by
      rw [← abs_mul]; exact abs_add_le _ _
    have h4 : |x| * |δ₁| ≤ |δ₁| + |x - 1| * |δ₁| := by
      have := mul_le_mul_of_nonneg_right hxabs (abs_nonneg δ₁)
      linarith
    have h5 : |(x - 1) + x * δ₁| ≤ D / P + C * a ^ 6 / P + D / P * (C * a ^ 6) := by linarith
    calc thw η * |(x - 1) + x * δ₁| ≤ 1 * |(x - 1) + x * δ₁| :=
          mul_le_mul_of_nonneg_right hth1 (abs_nonneg _)
      _ ≤ D / P + C * a ^ 6 / P + D / P * (C * a ^ 6) := by linarith
  have hbv : |(-(x * asmW' K K' β ν y x) - 2) / P + thw η| ≤
      D / P + C * a ^ 6 / P + D / P * (C * a ^ 6) + 2 / P := by
    rw [hv]
    have h3 := abs_sub (-(thw η * (x - 1)) - x * δ₂) (2 / P)
    have h4 := abs_sub (-(thw η * (x - 1))) (x * δ₂)
    have h5 : |-(thw η * (x - 1))| ≤ D / P := by
      rw [abs_neg, abs_mul, abs_of_pos hth]
      calc thw η * |x - 1| ≤ 1 * |x - 1| := mul_le_mul_of_nonneg_right hth1 (abs_nonneg _)
        _ ≤ D / P := by linarith
    have h6 : |x * δ₂| ≤ C * a ^ 6 / P + D / P * (C * a ^ 6) := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_right hxabs (abs_nonneg δ₂)
      linarith
    have h7 : |2 / P| = 2 / P := abs_of_pos (by positivity)
    linarith
  -- the total
  have htot : D / P + C * a ^ 6 / P + D / P * (C * a ^ 6) +
      (D / P + C * a ^ 6 / P + D / P * (C * a ^ 6) + 2 / P) = 2 * (D + 1) * (1 + C * a ^ 6) / P := by
    ring
  linarith

end ThermoBlowup
