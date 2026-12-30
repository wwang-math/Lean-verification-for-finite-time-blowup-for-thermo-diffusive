/-
Copyright (c) 2026. All rights reserved.

# Lemma `mixedreactv4:thermal` as stated for the constructed family

The derivative bounds `0 ≤ ∂_a log d_a(x) ≤ 1/2 + 1/a` (`0 ≤ x < 1`) and
`0 ≤ ∂_a log P_*(a) ≤ 1/2 + 1/a` follow from the parameter derivatives of the depth and of
`P_*` and the integrated ratio bounds `(a'/a)d_a ≤ d_{a'} ≤ (a'/a)e^{(a'-a)/2}d_a`. With the cold
and hot shapes and the half ratio this gives the lemma as one statement.
-/
import ThermoBlowup.ThermalShape
import ThermoBlowup.ColdC1Bounds

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `V_a(y) > 0` for `a > 0`, `y > 0`. -/
lemma thermalV_pos {a y : ℝ} (ha : 0 < a) (hy : 0 < y) : 0 < thermalV a y := by
  unfold thermalV
  have h : 0 < ∫ z in (0 : ℝ)..y, Real.exp (a * (y ^ 2 - z ^ 2) / 2) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((by fun_prop : Continuous fun z : ℝ => Real.exp (a * (y ^ 2 - z ^ 2) / 2)).intervalIntegrable
        _ _) (fun z _ => Real.exp_pos _) hy
  positivity

/-- `d_a(x) > 0` for `a > 0`, `0 ≤ x < 1`. -/
lemma depth_pos {a x : ℝ} (ha : 0 < a) (hx0 : 0 ≤ x) (hx1 : x < 1) : 0 < depth a 1 x := by
  rw [depth_one_eq_integral]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((thermalV_continuous a).intervalIntegrable _ _)
    (fun y hy => thermalV_pos ha (lt_of_le_of_lt hx0 hy.1)) hx1

/-- **`0 ≤ ∂_a log d_a(x) ≤ 1/2 + 1/a`** for `a > 0` and `0 ≤ x < 1` (indeed `≥ 1/a`). -/
theorem depth_log_deriv {a x : ℝ} (ha : 0 < a) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∃ D : ℝ, HasDerivAt (fun c => Real.log (depth c 1 x)) D a ∧ 1 / a ≤ D ∧ 0 ≤ D ∧
      D ≤ 1 / 2 + 1 / a := by
  set f : ℝ → ℝ := fun c => depth c 1 x with hf
  obtain ⟨D, hD⟩ : ∃ D, HasDerivAt f D a := ⟨_, hasDerivAt_depth_param a ⟨hx0, hx1.le⟩⟩
  have hpos : 0 < f a := depth_pos ha hx0 hx1
  have hslope := hD.tendsto_slope_zero_right
  -- the lower bound `D ≥ f(a)/a`
  have hlow : f a / a ≤ D := by
    refine ge_of_tendsto hslope (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_)
    have hr := (depth_ratio_bounds ha (by linarith : a ≤ a + t) hx0 hx1.le).1
    simp only [smul_eq_mul, hf]
    rw [le_inv_mul_iff₀ ht]
    have e : (a + t) / a * depth a 1 x = depth a 1 x + t * (depth a 1 x / a) := by
      field_simp
    rw [e] at hr
    linarith
  -- the upper bound `D ≤ (1/a + 1/2)f(a)`
  set g : ℝ → ℝ := fun t => (a + t) / a * Real.exp (t / 2) with hg
  have hgd : HasDerivAt g (1 / a + 1 / 2) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (a + t) / a) (1 / a) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_add a).div_const a
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (t / 2)) (Real.exp (0 / 2) * (1 / 2)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).div_const 2).exp
    have h3 := h1.mul h2
    refine h3.congr_deriv ?_
    simp [ha.ne']
  have hg0 : g 0 = 1 := by simp [hg, ha.ne']
  have hgs := hgd.tendsto_slope_zero_right
  have hup : D ≤ (1 / a + 1 / 2) * f a := by
    have hlim : Tendsto (fun t => t⁻¹ • (g (0 + t) - g 0) * f a) (𝓝[>] 0)
        (𝓝 ((1 / a + 1 / 2) * f a)) := hgs.mul_const _
    refine le_of_tendsto_of_tendsto hslope hlim
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_)
    have hr := (depth_ratio_bounds ha (by linarith : a ≤ a + t) hx0 hx1.le).2
    simp only [smul_eq_mul, hf, hg0, zero_add]
    have e : (a + t) / a * Real.exp ((a + t - a) / 2) = g t := by
      simp only [hg]; congr 2; ring
    rw [e] at hr
    have ht' : 0 < t⁻¹ := inv_pos.mpr ht
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right hr (depth a 1 x)) ht'.le
    have e2 : t⁻¹ * (g t * depth a 1 x - depth a 1 x) = t⁻¹ * (g t - 1) * depth a 1 x := by ring
    linarith
  refine ⟨D / f a, hD.log hpos.ne', ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hpos]
    calc 1 / a * f a = f a / a := by ring
      _ ≤ D := hlow
  · exact div_nonneg (le_trans (by positivity) hlow) hpos.le
  · rw [div_le_iff₀ hpos]; linarith

/-- **`0 ≤ ∂_a log P_*(a) ≤ 1/2 + 1/a`** for `a ≥ 10`. -/
theorem Pstar_log_deriv {a : ℝ} (ha : 10 ≤ a) :
    ∃ D : ℝ, HasDerivAt (fun c => Real.log (Pstar c)) D a ∧ 0 ≤ D ∧ D ≤ 1 / 2 + 1 / a := by
  have ha0 : 0 < a := by linarith
  have hP := hasDerivAt_Pstar ha0
  have hP0 : 0 < Pstar a := Pstar_pos ha0
  have hP4 := Pstar_ge_pow4 (by linarith : (1 : ℝ) ≤ a)
  have h2a : 2 * a ≤ Pstar a := by
    have : 2 * a ≤ a ^ 4 / 384 := by nlinarith [sq_nonneg (a - 10), sq_nonneg a]
    linarith
  refine ⟨(Pstar a * (1 / 2 + 1 / (2 * a)) + 1) / Pstar a, hP.log hP0.ne', by positivity, ?_⟩
  rw [div_le_iff₀ hP0]
  have e : (1 / 2 + 1 / a) * Pstar a = Pstar a * (1 / 2 + 1 / (2 * a)) + Pstar a / (2 * a) := by
    field_simp; ring
  rw [e]
  have : 1 ≤ Pstar a / (2 * a) := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith

/-- **Lemma `mixedreactv4:thermal`, as stated, for the constructed family**: for all large `β`,
uniformly in `ν ∈ [1/2, 1]`, with `E = e^w` at the matching zero, `P = P_*(a)` and
`d_a(x) = ∫_x^1 V_a`: `cP²e^{-d_a} ≤ E ≤ CP²e^{-d_a}` on `[0, 1]`, `cP²(1 + x)⁻² ≤ E ≤ CP²(1 + x)⁻²`
on `[1, ∞)`; for `0 ≤ x < 1`, `0 ≤ ∂_a log d_a(x) ≤ 1/2 + 1/a` and `0 ≤ ∂_a log P_*(a) ≤ 1/2 + 1/a`;
and if `|a_r - a_s| ≤ 1` then, with the fixed `θ = e^{-11/20} - 1/2 > 0`,
`E_r ≤ CP_se^{-θd_{a_s}}√E_s` on `[0, 1]` and `E_r ≤ CP_s(1 + x)⁻¹√E_s` on `[1, ∞)`. -/
theorem mixedreactv4_thermal_stated (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, 0 < exp (-(11 / 20)) - 1 / 2 ∧
      (∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
        (∀ x ∈ Icc (0 : ℝ) 1,
          Pstar (mZero K K' β ν).2.2.2.1 ^ 2 * exp (-depth (mZero K K' β ν).2.2.2.1 1 x) / 10 ^ 4 ≤
              exp (asmW K K' β ν (mZero K K' β ν) x) ∧
            exp (asmW K K' β ν (mZero K K' β ν) x) ≤
              10 ^ 4 * Pstar (mZero K K' β ν).2.2.2.1 ^ 2 *
                exp (-depth (mZero K K' β ν).2.2.2.1 1 x)) ∧
        (∀ x ≥ (1 : ℝ),
          Pstar (mZero K K' β ν).2.2.2.1 ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤
              exp (asmW K K' β ν (mZero K K' β ν) x) ∧
            exp (asmW K K' β ν (mZero K K' β ν) x) ≤
              24 * Pstar (mZero K K' β ν).2.2.2.1 ^ 2 / (1 + x) ^ 2) ∧
        (∀ x, 0 ≤ x → x < 1 → ∃ D : ℝ,
          HasDerivAt (fun c => Real.log (depth c 1 x)) D (mZero K K' β ν).2.2.2.1 ∧ 0 ≤ D ∧
            D ≤ 1 / 2 + 1 / (mZero K K' β ν).2.2.2.1) ∧
        ∃ D : ℝ, HasDerivAt (fun c => Real.log (Pstar c)) D (mZero K K' β ν).2.2.2.1 ∧ 0 ≤ D ∧
          D ≤ 1 / 2 + 1 / (mZero K K' β ν).2.2.2.1) ∧
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ βs βr : ℝ, β₁ ≤ βs → β₁ ≤ βr →
        |(mZero K K' βr ν).2.2.2.1 - (mZero K K' βs ν).2.2.2.1| ≤ 1 →
        (∀ x ∈ Icc (0 : ℝ) 1,
          exp (asmW K K' βr ν (mZero K K' βr ν) x) ≤
            4 * 10 ^ 6 * Pstar (mZero K K' βs ν).2.2.2.1 *
              exp (-((exp (-(11 / 20)) - 1 / 2) * depth (mZero K K' βs ν).2.2.2.1 1 x)) *
              √(exp (asmW K K' βs ν (mZero K K' βs ν) x))) ∧
        (∀ x ≥ (1 : ℝ),
          exp (asmW K K' βr ν (mZero K K' βr ν) x) ≤
            10 ^ 4 * Pstar (mZero K K' βs ν).2.2.2.1 / (1 + x) *
              √(exp (asmW K K' βs ν (mZero K K' βs ν) x))) := by
  obtain ⟨β₁, hT⟩ := thermal_shapes hF
  obtain ⟨β₂, hκ, hH⟩ := thermal_halfratio hF
  refine ⟨max β₁ β₂, by linarith, fun β hβ ν hν => ?_, fun ν hν βs βr hs hr hrs => ?_⟩
  · obtain ⟨ha, h1, h2⟩ := hT β (le_trans (le_max_left _ _) hβ) ν hν
    have ha0 : 0 < (mZero K K' β ν).2.2.2.1 := by linarith
    refine ⟨h1, h2, fun x hx0 hx1 => ?_, Pstar_log_deriv (by linarith)⟩
    obtain ⟨D, hD, -, hD0, hD1⟩ := depth_log_deriv ha0 hx0 hx1
    exact ⟨D, hD, hD0, hD1⟩
  · obtain ⟨-, h1, h2⟩ := hH ν hν βs βr (le_trans (le_max_right _ _) hs)
      (le_trans (le_max_right _ _) hr) hrs
    exact ⟨fun x hx => (h1 x hx).2, h2⟩

end ThermoBlowup
