/-
Copyright (c) 2026. All rights reserved.

# Lemma `extcutv4:relative`, as stated, for the constructed family

`ext_relative` (`RelFinal.lean`) proves the two main inequalities of Lemma `extcutv4:relative`
with `N_K(a) = Ca⁶`. Here the "in particular" assertions are added:
`|√V_β/√V - 1| ≤ N_K(a)/P` for `V_β = q_βf_β`, `V = qϑ`, and `|q_β' - q'| ≤ (N_K(a)/P)q` on
`|η| ≤ K log P`, with `q_β' = q_β·w'(x)/P` and `q' = q|ϑ'|` identified as the `η`-derivatives.
The scale `P` of the maximizer is the scale of `asm_scale`, so `P ≥ β`; this places the strip in
`x ≥ 1/2` and gives `P ≥ 1`.
-/
import ThermoBlowup.RelFinal
import ThermoBlowup.ExtTails

open Real Set Filter Topology

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `|√(xy) - 1| ≤ δ` when `x, y ≥ 0` and `|x - 1|, |y - 1| ≤ δ`. -/
lemma sqrt_prod_ratio_le {x y δ : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : |x - 1| ≤ δ)
    (hy : |y - 1| ≤ δ) : |√(x * y) - 1| ≤ δ := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) hx
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  have hup : √(x * y) ≤ 1 + δ := by
    have h1 : x * y ≤ (1 + δ) ^ 2 := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) hy0 (by linarith)
    calc √(x * y) ≤ √((1 + δ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 1 + δ := Real.sqrt_sq (by linarith)
  have hlow : 1 - δ ≤ √(x * y) := by
    by_cases hδ1 : δ ≤ 1
    · have h1 : (1 - δ) ^ 2 ≤ x * y := by
        rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) hx0
      calc 1 - δ = √((1 - δ) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ √(x * y) := Real.sqrt_le_sqrt h1
    · have := Real.sqrt_nonneg (x * y)
      linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `q = e^{-ϑ}/2` has derivative `q|ϑ'|`. -/
lemma hasDerivAt_innerQ (η : ℝ) : HasDerivAt innerQ (innerQ η * thw η) η := by
  have h := ((hasDerivAt_innerTheta' η).neg.exp).div_const 2
  exact h.congr_deriv (by unfold innerQ; simp only [Pi.neg_apply]; ring)

set_option maxHeartbeats 4000000 in
/-- **Lemma `extcutv4:relative`, as stated, for the constructed family.** For each `K > 0` there is
`C` such that for all large `β`, uniformly in `ν ∈ [1/2, 1]`, at the matching zero, with `P` the
scale of the maximum of `w` and `N_K(a) = 2Ca⁶ + C²a¹²`, on `|η| ≤ K log P`:
`|q_β/q - 1| + |f_β/ϑ - 1| + |f_β'/ϑ' - 1| ≤ Ca⁶/P`,
`|∂_η log(q_β/q)| + |∂_η log(f_β/ϑ)| ≤ Ca⁶/P` (`ext_relative`), and, in particular,
`|√V_β/√V - 1| ≤ Ca⁶/P` (`V_β = q_βf_β`, `V = qϑ`) and `|q_β' - q'| ≤ (N_K(a)/P)q`, where
`q_β' = q_β·w'(x)/P` and `q' = q|ϑ'|` are the `η`-derivatives of `q_β` and `q`. -/
theorem extcutv4_relative_stated (hF : ColdFamily K K') {Kc : ℝ} (hK : 0 < Kc) :
    ∃ C : ℝ, 0 < C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ y ∈ (matchData K K' β ν).box, (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        ∀ η, |η| ≤ Kc * log (asmP K K' β ν y ξm) →
          (|momQ K K' β ν y (asmP K K' β ν y ξm) η / innerQ η - 1| +
              |momF K K' β ν y (asmP K K' β ν y ξm) η / innerTheta η - 1| +
              |asmF' K K' β ν y (1 + (η - innerC0) / asmP K K' β ν y ξm) /
                asmP K K' β ν y ξm / -thw η - 1| ≤
            C * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξm) ∧
          (|asmW' K K' β ν y (1 + (η - innerC0) / asmP K K' β ν y ξm) /
                asmP K K' β ν y ξm - thw η| +
              |asmF' K K' β ν y (1 + (η - innerC0) / asmP K K' β ν y ξm) /
                  (asmP K K' β ν y ξm *
                    asmF K K' β ν y (1 + (η - innerC0) / asmP K K' β ν y ξm)) +
                thw η / innerTheta η| ≤
            C * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξm) ∧
          |√(momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) /
              √(innerQ η * innerTheta η) - 1| ≤ C * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξm ∧
          HasDerivAt (momQ K K' β ν y (asmP K K' β ν y ξm))
            (momQ K K' β ν y (asmP K K' β ν y ξm) η *
              (asmW' K K' β ν y (1 + (η - innerC0) / asmP K K' β ν y ξm) /
                asmP K K' β ν y ξm)) η ∧
          HasDerivAt innerQ (innerQ η * thw η) η ∧
          |momQ K K' β ν y (asmP K K' β ν y ξm) η *
              (asmW' K K' β ν y (1 + (η - innerC0) / asmP K K' β ν y ξm) /
                asmP K K' β ν y ξm) - innerQ η * thw η| ≤
            (2 * C * y.2.2.2.1 ^ 6 + C ^ 2 * y.2.2.2.1 ^ 12) / asmP K K' β ν y ξm *
              innerQ η := by
  obtain ⟨C, hC, β₁, hrel⟩ := ext_relative hF hK
  obtain ⟨β₂, hS⟩ := asm_scale hF
  refine ⟨C, hC, max (max β₁ β₂) ((4 * Kc + 2) ^ 2), fun β hβ ν hν y hy hG => ?_⟩
  have hβ1 : β₁ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβ2 : β₂ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ3 : (4 * Kc + 2) ^ 2 ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨ξm, hξm, hmax, hbd⟩ := hrel β hβ1 ν hν y hy hG
  obtain ⟨F, ξ', hξ', hmax', hP', hρ⟩ := hS β hβ2 ν hν y hy hG
  -- the two maximizers give the same scale
  have hWeq : asmW K K' β ν y ξm = asmW K K' β ν y ξ' :=
    le_antisymm (hmax' ξm hξm) (hmax ξ' hξ')
  have hPeq : asmP K K' β ν y ξm = asmP K K' β ν y ξ' := by unfold asmP; rw [hWeq]
  refine ⟨ξm, hξm, hmax, fun η hη => ?_⟩
  obtain ⟨hb1, hb2⟩ := hbd η hη
  rw [hPeq] at hb1 hb2 hη ⊢
  set P := asmP K K' β ν y ξ' with hPdef
  clear_value P
  have hν0 : 0 < ν := by linarith [hν.1]
  -- `P ≥ β ≥ (4K + 2)²` and `P ≥ 1`
  have ht := F.t_small
  have hPb := F.Pb_pos
  have hPb8 := F.hPb
  have hρ2 := abs_le.mp hρ
  have hPP1 : (1 - 1 / 10 ^ 5) * Pstar y.2.2.2.1 ≤ P := by
    have : 1 - 1 / 10 ^ 5 ≤ P / Pstar y.2.2.2.1 := by linarith
    rwa [le_div_iff₀ hPb] at this
  have hPP2 : P ≤ (1 + 1 / 10 ^ 5) * Pstar y.2.2.2.1 := by
    have : P / Pstar y.2.2.2.1 ≤ 1 + 1 / 10 ^ 5 := by linarith
    rwa [div_le_iff₀ hPb] at this
  obtain ⟨hβP, -⟩ := F.P_bounds hPP1 hPP2
  have hP1 : 1 ≤ P := by nlinarith
  have hP : 0 < P := by linarith
  -- the strip lies in `x ≥ 1/2`
  have hsP : 4 * Kc + 2 ≤ √P := Real.le_sqrt_of_sq_le (by linarith)
  have hlogP : log P ≤ 2 * √P := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hP)
    rw [Real.log_sqrt hP.le] at h1
    linarith
  have hsq : √P * √P = P := Real.mul_self_sqrt hP.le
  have hηc : |η - innerC0| ≤ P / 2 := by
    have hcc := innerC0_bounds
    have h1 : |η - innerC0| ≤ |η| + |innerC0| := abs_sub _ _
    have h2 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hcc.1], by linarith [hcc.2]⟩
    have h3 : Kc * log P ≤ Kc * (2 * √P) := mul_le_mul_of_nonneg_left hlogP hK.le
    nlinarith
  have hx0 : 0 ≤ 1 + (η - innerC0) / P := by
    have := (abs_le.mp hηc).1
    have : -(1 / 2) ≤ (η - innerC0) / P := by rw [le_div_iff₀ hP]; linarith
    linarith
  -- the pieces
  set δ := C * y.2.2.2.1 ^ 6 / P with hδdef
  set q := innerQ η with hqdef
  set qb := momQ K K' β ν y P η with hqbdef
  set fb := momF K K' β ν y P η with hfbdef
  set L := asmW' K K' β ν y (1 + (η - innerC0) / P) / P with hLdef
  have hq0 : 0 < q := by rw [hqdef]; unfold innerQ; positivity
  have hqbpos : ∀ t, 0 < momQ K K' β ν y P t := fun t => by unfold momQ; positivity
  have hqb0 : 0 < qb := hqbpos η
  have hfb0 : 0 < fb := F.fpos _ hx0
  have hϑ0 : 0 < innerTheta η := innerTheta_pos η
  have hr1 : |qb / q - 1| ≤ δ := by
    have := abs_nonneg (momF K K' β ν y P η / innerTheta η - 1)
    have := abs_nonneg (asmF' K K' β ν y (1 + (η - innerC0) / P) / P / -thw η - 1)
    linarith
  have hr2 : |fb / innerTheta η - 1| ≤ δ := by
    have := abs_nonneg (momQ K K' β ν y P η / innerQ η - 1)
    have := abs_nonneg (asmF' K K' β ν y (1 + (η - innerC0) / P) / P / -thw η - 1)
    linarith
  have hL : |L - thw η| ≤ δ := by
    have := abs_nonneg (asmF' K K' β ν y (1 + (η - innerC0) / P) /
      (P * asmF K K' β ν y (1 + (η - innerC0) / P)) + thw η / innerTheta η)
    linarith
  refine ⟨hb1, hb2, ?_, ?_, hasDerivAt_innerQ η, ?_⟩
  · -- `|√V_β/√V - 1| ≤ δ`
    have e : √(qb * fb) / √(q * innerTheta η) = √((qb / q) * (fb / innerTheta η)) := by
      rw [← Real.sqrt_div (by positivity)]
      congr 1
      field_simp
    rw [e]
    exact sqrt_prod_ratio_le (by positivity) (by positivity) hr1 hr2
  · -- `q_β' = q_β w'(x)/P`
    have h := (F.hasDerivAt_log_momQ hP hx0).exp
    have e : (fun t => exp (log (momQ K K' β ν y P t))) = momQ K K' β ν y P := by
      funext t; exact Real.exp_log (hqbpos t)
    rw [e, Real.exp_log hqb0] at h
    exact h
  · -- `|q_β' - q'| ≤ (N_K(a)/P)q`
    have hdiff : |qb - q| ≤ δ * q := by
      have e : qb - q = q * (qb / q - 1) := by field_simp
      rw [e, abs_mul, abs_of_pos hq0]
      nlinarith [abs_nonneg (qb / q - 1)]
    have hqb : qb ≤ (1 + δ) * q := by
      have h1 := (abs_le.mp hr1).2
      have e : qb = q * (qb / q) := by field_simp
      have h2 : q * (qb / q) ≤ q * (1 + δ) := mul_le_mul_of_nonneg_left (by linarith) hq0.le
      linarith
    have hthw : |thw η| ≤ 1 := by rw [abs_of_pos (thw_pos η)]; exact thw_le_one η
    have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) hr1
    have e : qb * L - q * thw η = (qb - q) * thw η + qb * (L - thw η) := by ring
    have h1 : |qb * L - q * thw η| ≤ (2 * δ + δ ^ 2) * q := by
      rw [e]
      calc |(qb - q) * thw η + qb * (L - thw η)|
          ≤ |(qb - q) * thw η| + |qb * (L - thw η)| := abs_add_le _ _
        _ = |qb - q| * |thw η| + qb * |L - thw η| := by
            rw [abs_mul, abs_mul, abs_of_pos hqb0]
        _ ≤ δ * q * 1 + (1 + δ) * q * δ :=
            add_le_add (mul_le_mul hdiff hthw (abs_nonneg _) (by positivity))
              (mul_le_mul hqb hL (abs_nonneg _) (by positivity))
        _ = (2 * δ + δ ^ 2) * q := by ring
    have hδ2 : δ ^ 2 ≤ C ^ 2 * y.2.2.2.1 ^ 12 / P := by
      rw [hδdef, div_pow]
      have e2 : (C * y.2.2.2.1 ^ 6) ^ 2 = C ^ 2 * y.2.2.2.1 ^ 12 := by ring
      rw [e2]
      exact div_le_div_of_nonneg_left (by positivity) hP (by nlinarith)
    have h2 : 2 * δ + δ ^ 2 ≤ (2 * C * y.2.2.2.1 ^ 6 + C ^ 2 * y.2.2.2.1 ^ 12) / P := by
      have e3 : (2 * C * y.2.2.2.1 ^ 6 + C ^ 2 * y.2.2.2.1 ^ 12) / P =
          2 * (C * y.2.2.2.1 ^ 6 / P) + C ^ 2 * y.2.2.2.1 ^ 12 / P := by ring
      rw [e3, ← hδdef]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hq0.le)

end ThermoBlowup
