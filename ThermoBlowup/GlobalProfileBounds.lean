/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Global bounds for the reference profile of the constructed family

On the whole half-line `x ≥ 0` (cold interval, logarithmic strip and hot half-line together),
for all large `β` and `ν ∈ [1/2, 1]`:

  `0 < f ≤ 2β + C a + (1 + x)`,  `0 ≤ w_f − w₀ ≤ P_b + C a + 2x`

(`global_profile_bounds`), from the cold facts (`ColdFacts`), the strip facts (`StripFacts`) and
the hot-side hypotheses (H3) of the constructed profile.  These are the coarse "actual
reference envelopes" used in Corollary `hottempv5:reserve`.
-/
import ThermoBlowup.StripFacts

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 3200000 in
/-- **Global bounds for the reference profile of the constructed family** on the half-line
`x ≥ 0`: `0 < f ≤ 2β + C a + (1 + x)` and `0 ≤ w_f − w₀ ≤ P_b + C a + 2x` (cold interval,
logarithmic strip and hot half-line together). -/
theorem global_profile_bounds (hF : ColdFamily K K') :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ x : ℝ, 0 ≤ x →
      0 < refF K K' ν β x ∧
      refF K K' ν β x ≤ 2 * β + CG * famA K K' ν β + (1 + x) ∧
      0 ≤ refWmax K K' ν β - refW K K' ν β x ∧
      refWmax K K' ν β - refW K K' ν β x
        ≤ Pstar (famA K K' ν β) + CG * famA K K' ν β + 2 * x := by
  obtain ⟨CS, hCS, βS, hS⟩ := log_strip_facts hF (Ko := 50) (by norm_num)
  obtain ⟨C₂, hC₂, β₂, hH⟩ := profile_hyp_H hF (M := 10) le_rfl
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨CS + 23, by linarith, max (max βS β₂) (max βZ βA), fun β hβ ν hν x hx0 => ?_⟩
  have hβS : βS ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβ2 : β₂ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβZ : βZ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβA : βA ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  have Fs := hS β hβS ν hν
  have cf := Fs.cf
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  have FA := hA β hβA ν hν _ hy hy0
  obtain ⟨ξm, hξm, hmax, -, -, ⟨k1, k2, k3, k4⟩, -⟩ := hH β hβ2 ν hν _ hy hy0
  have hwmax : refWmax K K' ν β = asmW K K' β ν (mZero K K' β ν) ξm := refWmax_eq hξm hmax
  have hrefP : refP K K' ν β = asmP K K' β ν (mZero K K' β ν) ξm := by
    unfold refP asmP; rw [hwmax]
  rw [← hrefP] at k1 k2 k3 k4
  have hν0 : 0 < ν := by linarith [hν.1]
  have ha : 50000 ≤ famA K K' ν β := cf.ha
  have hβ1 : 1 < β := cf.hβ
  have hPb8 : 10 ^ 8 ≤ Pstar (famA K K' ν β) := cf.hPb
  have hPb0 : 0 < Pstar (famA K K' ν β) := by linarith
  obtain ⟨hP1, hP2⟩ := cf.hP
  have hP0 : 0 < refP K K' ν β := by linarith
  have hc0 := innerC0_bounds
  have hwf : exp (refWmax K K' ν β) = ν * refP K K' ν β ^ 2 / 2 := by
    unfold refP
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hrF : refF K K' ν β x = asmF K K' β ν (mZero K K' β ν) x := by
    rw [refF_eq_abs, abs_of_nonneg hx0]
  have hrW : refW K K' ν β x = asmW K K' β ν (mZero K K' β ν) x := by
    rw [refW_eq_abs, abs_of_nonneg hx0]
  have hfpos : 0 < refF K K' ν β x := by rw [hrF]; exact FA.fpos x hx0
  have hd0 := cf.hd0 x
  -- `log P_b ≥ 18`
  have hL18 : 18 ≤ log (Pstar (famA K K' ν β)) := by
    have h1 : exp 18 ≤ 10 ^ 8 := by
      have h := Real.exp_one_lt_d9
      have e : exp (18 : ℝ) = exp 1 ^ 18 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [e]
      have : exp 1 ^ 18 ≤ (2.7182818286 : ℝ) ^ 18 := pow_le_pow_left₀ (exp_pos _).le h.le 18
      norm_num at this ⊢
      linarith
    have h2 := Real.log_le_log (exp_pos _) (h1.trans hPb8)
    rwa [Real.log_exp] at h2
  have he6 : (200 : ℝ) ≤ exp 6 := by
    have h := Real.exp_one_gt_d9
    have e : exp (6 : ℝ) = exp 1 ^ 6 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    have : (2.7182818283 : ℝ) ^ 6 ≤ exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) h.le 6
    norm_num at this ⊢
    linarith
  have ha0 : 0 < famA K K' ν β := by linarith
  have hCa : 0 ≤ CS * famA K K' ν β := by positivity
  refine ⟨hfpos, ?_, hd0, ?_⟩
  all_goals
    rcases lt_or_ge (innerC0 + Pstar (famA K K' ν β) * (x - 1))
        (-(50 * log (Pstar (famA K K' ν β)))) with hcold | hnc
  · -- the cold interval: fuel
    have hxζ : x ≤ coldZeta 50 (famA K K' ν β) := by
      unfold coldZeta
      have h4 : (50 * log (Pstar (famA K K' ν β)) + innerC0) / Pstar (famA K K' ν β) ≤ 1 - x := by
        rw [div_le_iff₀ hPb0]
        nlinarith
      linarith
    have hf := (cf.hf x (by rw [abs_of_nonneg hx0]; exact hxζ)).2
    nlinarith
  · rcases le_or_gt (innerC0 + Pstar (famA K K' ν β) * (x - 1))
        (50 * log (Pstar (famA K K' ν β))) with hstr | hhot
    · -- the strip: fuel
      obtain ⟨-, hfle, -⟩ := Fs.hstrip x hx0 (by rw [abs_le]; exact ⟨hnc, hstr⟩)
      nlinarith
    · -- the hot side: fuel
      have hx1 : 1 < x := by
        by_contra hneg
        push Not at hneg
        have : Pstar (famA K K' ν β) * (x - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hPb0.le (by linarith)
        nlinarith
      have hηP : 20 ≤ innerC0 + refP K K' ν β * (x - 1) := by
        have h1 : Pstar (famA K K' ν β) / 2 * (x - 1) ≤ refP K K' ν β * (x - 1) :=
          mul_le_mul_of_nonneg_right hP1 (by linarith)
        nlinarith
      rcases le_or_gt x 2 with hx2 | hx2
      · have h3 := k3 x hηP hx2
        rw [← hrF] at h3
        have h4 : exp (-((innerC0 + refP K K' ν β * (x - 1) - 20) / 50)) ≤ 1 := by
          rw [exp_le_one_iff]
          have : 0 ≤ (innerC0 + refP K K' ν β * (x - 1) - 20) / 50 := by
            apply div_nonneg _ (by norm_num); linarith
          linarith
        nlinarith
      · obtain ⟨hE1, -⟩ := k2 x hx2.le
        have h4 := k4 x hx2.le
        rw [← hrF] at h4
        have hE0 : 0 < refP K K' ν β ^ 2 / (400 * (1 + x) ^ 2) := by positivity
        have h5 : refP K K' ν β ^ 2 / (400 * (1 + x) ^ 2) * refF K K' ν β x
            ≤ exp (-(refP K K' ν β / 50)) / (1 + x) :=
          le_trans (mul_le_mul_of_nonneg_right hE1 hfpos.le) h4
        have h6 : exp (-(refP K K' ν β / 50)) ≤ 1 := by
          rw [exp_le_one_iff]
          have : 0 ≤ refP K K' ν β / 50 := by positivity
          linarith
        have h7 : exp (-(refP K K' ν β / 50)) / (1 + x) ≤ 1 / (1 + x) :=
          div_le_div_of_nonneg_right h6 (by linarith)
        have h8 : refF K K' ν β x ≤ 1 / (1 + x) / (refP K K' ν β ^ 2 / (400 * (1 + x) ^ 2)) := by
          rw [le_div_iff₀ hE0]
          linarith
        have h9 : 1 / (1 + x) / (refP K K' ν β ^ 2 / (400 * (1 + x) ^ 2))
            = 400 * (1 + x) / refP K K' ν β ^ 2 := by
          field_simp
        have h10 : 400 * (1 + x) / refP K K' ν β ^ 2 ≤ 1 + x := by
          rw [div_le_iff₀ (by positivity)]
          have h11 : (400 : ℝ) ≤ refP K K' ν β ^ 2 := by nlinarith
          nlinarith
        nlinarith
  · -- the cold interval: depth
    have hx1 : x ≤ 1 := by
      by_contra hneg
      push Not at hneg
      have : 0 ≤ Pstar (famA K K' ν β) * (x - 1) := mul_nonneg hPb0.le (by linarith)
      nlinarith
    have hsh := (cf.hshape x (by rw [abs_of_nonneg hx0]; exact hx1)).2
    rw [abs_of_nonneg hx0] at hsh
    have hdp := cf.hdepth0 x ⟨hx0, hx1⟩
    nlinarith
  · rcases le_or_gt (innerC0 + Pstar (famA K K' ν β) * (x - 1))
        (50 * log (Pstar (famA K K' ν β))) with hstr | hhot
    · -- the strip: depth
      obtain ⟨-, -, hwle, -⟩ := Fs.hstrip x hx0 (by rw [abs_le]; exact ⟨hnc, hstr⟩)
      have := (abs_le.mp hwle).1
      nlinarith
    · -- the hot side: depth
      have hx1 : 1 < x := by
        by_contra hneg
        push Not at hneg
        have : Pstar (famA K K' ν β) * (x - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hPb0.le (by linarith)
        nlinarith
      have hηP : 20 ≤ innerC0 + refP K K' ν β * (x - 1) := by
        have h1 : Pstar (famA K K' ν β) / 2 * (x - 1) ≤ refP K K' ν β * (x - 1) :=
          mul_le_mul_of_nonneg_right hP1 (by linarith)
        nlinarith
      have hEW : 0 < exp (refW K K' ν β x) := exp_pos _
      rcases le_or_gt x 2 with hx2 | hx2
      · have h1 := k1 x hηP hx2
        rw [← hrW, ← hrF] at h1
        have hq0 : 0 < exp (refW K K' ν β x) / (ν * refP K K' ν β ^ 2) := by positivity
        have h1f : 1 - refF K K' ν β x ≤ 1 := by linarith
        have h2 : 1 / 400 ≤ exp (refW K K' ν β x) / (ν * refP K K' ν β ^ 2) := by
          by_contra hneg
          push Not at hneg
          have h3 : 0 < 1 - refF K K' ν β x := by
            by_contra hn2
            push Not at hn2
            have := mul_nonpos_of_nonneg_of_nonpos hq0.le hn2
            linarith
          have := mul_le_mul_of_nonneg_left h1f hq0.le
          nlinarith
        rw [le_div_iff₀ (by positivity)] at h2
        have h5 : exp (refWmax K K' ν β - refW K K' ν β x) ≤ 200 := by
          rw [exp_sub, hwf, div_le_iff₀ hEW]
          linarith
        have h6 : refWmax K K' ν β - refW K K' ν β x ≤ 6 := exp_le_exp.mp (h5.trans he6)
        nlinarith
      · obtain ⟨hE1, -⟩ := k2 x hx2.le
        rw [← hrW] at hE1
        have h5 : exp (refWmax K K' ν β - refW K K' ν β x) ≤ 200 * (1 + x) ^ 2 := by
          rw [exp_sub, hwf, div_le_iff₀ hEW]
          rw [div_le_iff₀ (by positivity)] at hE1
          have hν1 := hν.2
          have h6 : ν * refP K K' ν β ^ 2 ≤ 1 * refP K K' ν β ^ 2 :=
            mul_le_mul_of_nonneg_right hν1 (by positivity)
          nlinarith
        have h7 : 200 * (1 + x) ^ 2 ≤ exp (6 + 2 * x) := by
          rw [exp_add]
          have h8 : (1 + x) ^ 2 ≤ exp (2 * x) := by
            have h9 : 1 + x ≤ exp x := by linarith [Real.add_one_le_exp x]
            have h10 : exp (2 * x) = exp x ^ 2 := by
              rw [← Real.exp_nat_mul]; norm_num
            rw [h10]
            exact pow_le_pow_left₀ (by linarith) h9 2
          exact mul_le_mul he6 h8 (by positivity) (exp_pos _).le
        have h11 : refWmax K K' ν β - refW K K' ν β x ≤ 6 + 2 * x :=
          exp_le_exp.mp (h5.trans h7)
        nlinarith

end ThermoBlowup
