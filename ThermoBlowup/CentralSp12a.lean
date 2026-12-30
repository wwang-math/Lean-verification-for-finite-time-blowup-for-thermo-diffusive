/-
Copyright (c) 2026. All rights reserved.

# Physical Left Derivative Action (`centralgraphv4:left`)

Formalizes Lemma `centralgraphv4:left` (`paper.txt` lines 15721–15787) for the constructed family
(`hF : ColdFamily K K'`):

* Splits the physical `β ∂_β` operator derivative (`Wave2.physOpDomDeriv`) on the common local
  domain `𝒟₀ = Wave2.dom0Submodule ha` into:
    `β • physOpDomDeriv K K' ν ha β w = ȧ (-dom0Dil ha w) + μ̇ (w.1, 0) + C_r (B_loc w) + E_far w`,
  where `B_loc : 𝓗 × 𝓗 →L[ℂ] 𝓗` and `E_far : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗` are explicit bounded multipliers
  obeying (`centralgraphv4:boundedfactor`)
    `‖B_loc‖ ≤ C_B * (a + 1)^8 * Ps`,   `‖E_far‖ ≤ Ps ^ (-A)`
  for any prescribed fixed tail exponent `A > 0`!
* Using `CentralAdj.{weak_adjoint_family, amp_adjoint_family, row_dil_pairing}`,
  `ActualW12.weak_row_family`, `ActualB29.amp_burning_family`, and `CentralGraph.left_action_bound`,
  constructs explicit bounded linear functionals `ψS_Ldot, ψA_Ldot : (𝓗 × 𝓗) →L[ℂ] ℂ` extending
  `ψ_i ∘ (β • physOpDomDeriv)` from `𝒟₀` to all of `X²`, with polynomial operator norms
    `‖ψS_Ldot‖ ≤ C_left * (a + 1)^k_left`,   `‖ψA_Ldot‖ ≤ C_left * (a + 1)^k_left`
  (`centralgraphv4:left-est`).
-/
import ThermoBlowup.CentralAdj
import ThermoBlowup.CentralGraph
import ThermoBlowup.Wave2_W7
import ThermoBlowup.R10Defs
import ThermoBlowup.ProfileC1_11
import ThermoBlowup.ActualW12
import ThermoBlowup.ActualB29
import ThermoBlowup.AmpF0

open MeasureTheory Set Filter Topology Metric Real
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup.CentralSp

section LeftActionHelpers

/-! ### Section 1: Pointwise multiplier bounds and exact `B_loc + E_far` splitting -/

private lemma exp_ge_two_pow (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
  calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h1 n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

/-- Pointwise bound on `√E · ẇ`, `1_{[0,2]} √E f (ṙ / r)`, and `1_{(2,∞)} (Ef)˙`. -/
lemma left_mult_pointwise_bounds {a ν μ Ps P Cq A : ℝ} {E Ff f f' wdot rdot : ℝ → ℝ}
    (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq E Ff f f')
    (hCq0 : 0 ≤ Cq) (hP100 : 100 ≤ P) (hP_le_Ps : P ≤ Ps) (hA0 : 0 < A)
    (hE_max : ∀ x ≥ 0, E x ≤ ν * P ^ 2 / 2)
    (hCq_cold : Cq * Ps ^ (-90 : ℝ) ≤ 1)
    (hP_far : 100 * (A * a + 26) ≤ P)
    (hwdot_bd : ∀ x ≥ 0, |wdot x| ≤ 1000 * (1 + max 0 (-(innerC0 + P * (x - 1)))))
    (hrdot_bd : ∀ x ≥ 0, |rdot x| ≤ 51000 * (1 + |innerC0 + P * (x - 1)|) * (ν⁻¹ * E x * f x))
    (h3c : ∀ x, 20 ≤ innerC0 + P * (x - 1) → x ≤ 2 →
      f x ≤ 23 * Real.exp (-((innerC0 + P * (x - 1) - 20) / 50)))
    (h3d : ∀ x ≥ 2, E x * f x ≤ Real.exp (-(P / 50)) / (1 + x)) :
    (∀ x ≥ 0, |Real.sqrt (E x) * wdot x| ≤ 2 * 10 ^ 5 * (a + 1) * Ps) ∧
    (∀ x ∈ Icc (0 : ℝ) 2, |ν * rdot x / Real.sqrt (E x)| ≤
      6 * 10 ^ 8 * (1 + Cq) * (a + 1) ^ 8 * Ps) ∧
    (∀ x > 2, |ν * rdot x| ≤ Ps ^ (-A) / 4) := by
  have ha0 : 0 < a := by linarith only [ha800]
  have hν0 : 0 < ν := by linarith only [hν1]
  have hP0 : 0 < P := by linarith only [hP100]
  have hP1 : 1 ≤ P := by linarith only [hP100]
  have hPs100 : 100 ≤ Ps := hP100.trans hP_le_Ps
  have hPs0 : 0 < Ps := by linarith only [hPs100]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs100]
  have hlogPs_le : Real.log Ps ≤ a := (Real.log_le_iff_le_exp hPs0).mpr hDir.hPa.2
  have hlogPs1 : 1 ≤ Real.log Ps := by
    rw [Real.le_log_iff_exp_le hPs0]; have := Real.exp_one_lt_d9; linarith only [this, hPs100]
  have hlogP1 : 1 ≤ Real.log P := by
    rw [Real.le_log_iff_exp_le hP0]; have := Real.exp_one_lt_d9; linarith only [this, hP100]
  have hlogP_le : Real.log P ≤ a := (Real.log_le_log hP0 hP_le_Ps).trans hlogPs_le
  have hc0 := innerC0_bounds
  have hc0_abs : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
  have hE_le_P2 : ∀ x ≥ 0, Real.sqrt (E x) ≤ P := fun x hx => by
    have h1 : E x ≤ P ^ 2 := by nlinarith only [hE_max x hx, hν2, sq_nonneg P]
    exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq hP0.le])
  let x_c : ℝ := 1 + (-(100 * Real.log Ps) - innerC0) / Ps
  have hsqrtE_cold : ∀ x ∈ Icc 0 x_c, Real.sqrt (E x) ≤ Ps ^ (-4 : ℝ) := fun x hx => by
    have hE := hDir.hH4 x hx
    have hexp : Real.exp (-(100 * Real.log Ps)) = Ps ^ (-100 : ℝ) := by
      rw [Real.rpow_def_of_pos hPs0]; congr 1; ring
    rw [hexp] at hE
    have hE8 : E x ≤ Ps ^ (-8 : ℝ) := by
      have hmul : Cq * Ps ^ 2 * Ps ^ (-100 : ℝ) = (Cq * Ps ^ (-90 : ℝ)) * Ps ^ (-8 : ℝ) := by
        rw [show Ps ^ (2 : ℕ) = Ps ^ (2 : ℝ) by exact_mod_cast (Real.rpow_natCast Ps 2).symm,
          mul_assoc, ← Real.rpow_add hPs0, mul_assoc, ← Real.rpow_add hPs0]
        congr 2; norm_num
      rw [hmul] at hE
      exact hE.trans (mul_le_of_le_one_left (Real.rpow_nonneg hPs0.le _) hCq_cold)
    have hsq : Real.sqrt (Ps ^ (-8 : ℝ)) = Ps ^ (-4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hPs0.le]; congr 1; norm_num
    exact (Real.sqrt_le_sqrt hE8).trans_eq hsq
  have hP4_le1 : Ps ^ (-4 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · -- (1) `|√(E x) * wdot x| ≤ 2 * 10^5 * (a + 1) * Ps` on `x ≥ 0`
    intro x hx
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rcases le_or_gt x x_c with hxc | hxc
    · have hsE := (hsqrtE_cold x ⟨hx, hxc⟩).trans hP4_le1
      have hxc1 : x_c ≤ 1 := by
        simp only [x_c]
        have : (-(100 * Real.log Ps) - innerC0) / Ps ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith only [hlogPs1, hc0.1]) hPs0.le
        linarith only [this]
      have hx1 : x ≤ 1 := hxc.trans hxc1
      have hneg : -(innerC0 + P * (x - 1)) ≤ 2 + P := by
        have h1 : P * (1 - x) ≤ P := mul_le_of_le_one_right hP0.le (by linarith only [hx])
        linarith only [h1, hc0.1]
      have hw : |wdot x| ≤ 1000 * (3 + P) := by
        have h1 : 1 + max 0 (-(innerC0 + P * (x - 1))) ≤ 3 + P := by
          have := max_le (by linarith only [hP0] : (0 : ℝ) ≤ 2 + P) hneg; linarith only [this]
        exact (hwdot_bd x hx).trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
      have h3P : 1000 * (3 + P) ≤ 2 * 10 ^ 5 * (a + 1) * Ps := by
        have h1 : 3 + P ≤ 2 * Ps := by linarith only [hP100, hP_le_Ps]
        have h2 : 1000 * (2 * Ps) ≤ 2 * 10 ^ 5 * (a + 1) * Ps := by
          have : (2000 : ℝ) ≤ 2 * 10 ^ 5 * (a + 1) := by linarith only [ha800]
          nlinarith only [this, hPs0]
        linarith only [h1, h2]
      exact (mul_le_of_le_one_left (abs_nonneg _) hsE).trans (hw.trans h3P)
    · have hsE := (hE_le_P2 x hx).trans hP_le_Ps
      have hneg : -(innerC0 + P * (x - 1)) ≤ 104 * (a + 1) := by
        rcases le_or_gt 1 x with h1x | hx1
        · have : 0 ≤ P * (x - 1) := mul_nonneg hP0.le (by linarith only [h1x])
          linarith only [this, hc0.1, ha800]
        · have h1 : (-(100 * Real.log Ps) - innerC0) / Ps ≤ x - 1 := by
            simp only [x_c] at hxc; linarith only [hxc]
          have h2 : Ps * (1 - x) ≤ 100 * Real.log Ps + innerC0 := by
            have := (div_le_iff₀ hPs0).mp h1; linarith only [this]
          have h3 : P * (1 - x) ≤ Ps * (1 - x) := mul_le_mul_of_nonneg_right hP_le_Ps (by linarith only [hx1])
          linarith only [h2, h3, hlogPs_le, hc0.1, hc0.2, ha800]
      have hw : |wdot x| ≤ 2 * 10 ^ 5 * (a + 1) := by
        have h1 := hwdot_bd x hx
        have h2 : max 0 (-(innerC0 + P * (x - 1))) ≤ 104 * (a + 1) :=
          max_le (by linarith only [ha800]) hneg
        linarith only [h1, h2, ha800]
      calc Real.sqrt (E x) * |wdot x| ≤ Ps * (2 * 10 ^ 5 * (a + 1)) :=
            mul_le_mul hsE hw (abs_nonneg _) hPs0.le
        _ = 2 * 10 ^ 5 * (a + 1) * Ps := by ring
  · -- (2) `|ν * rdot x / √(E x)| ≤ 6 * 10^8 * (1 + Cq) * (a + 1)^8 * Ps` on `x ∈ [0, 2]`
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hE0 : 0 ≤ E x := (hDir.hE x hx0).1
    have hf0 : 0 ≤ f x := (hDir.henv x hx0).1.le
    by_cases hEz : E x = 0
    · have hrd0 : rdot x = 0 := by
        have := hrdot_bd x hx0; rw [hEz, mul_zero, zero_mul, mul_zero] at this
        exact abs_nonpos_iff.mp this
      rw [hrd0, mul_zero, zero_div, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hCq0]))
        (pow_nonneg (by linarith only [ha800]) 8)) hPs0.le
    · have hEpos : 0 < E x := lt_of_le_of_ne hE0 (Ne.symm hEz)
      have hsEpos : 0 < Real.sqrt (E x) := Real.sqrt_pos.mpr hEpos
      have hmain : |ν * rdot x / Real.sqrt (E x)| ≤
          51000 * (1 + |innerC0 + P * (x - 1)|) * (Real.sqrt (E x) * f x) := by
        rw [abs_div, abs_mul, abs_of_pos hν0, abs_of_pos hsEpos, div_le_iff₀ hsEpos]
        have h1 := mul_le_mul_of_nonneg_left (hrdot_bd x hx0) hν0.le
        have hcan : ν * (51000 * (1 + |innerC0 + P * (x - 1)|) * (ν⁻¹ * E x * f x)) =
            51000 * (1 + |innerC0 + P * (x - 1)|) * (E x * f x) := by
          field_simp [hν0.ne']
        have hsq : Real.sqrt (E x) * f x * Real.sqrt (E x) = E x * f x := by
          rw [mul_right_comm, Real.mul_self_sqrt hE0]
        rw [hcan, ← hsq, ← mul_assoc] at h1
        exact h1
      refine hmain.trans ?_
      have hη_glob : |innerC0 + P * (x - 1)| ≤ 2 + P := by
        have hx1 : |x - 1| ≤ 1 := abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
        calc |innerC0 + P * (x - 1)| ≤ |innerC0| + |P * (x - 1)| := abs_add_le _ _
          _ = |innerC0| + P * |x - 1| := by rw [abs_mul, abs_of_pos hP0]
          _ ≤ 2 + P * 1 := add_le_add hc0_abs (mul_le_mul_of_nonneg_left hx1 hP0.le)
          _ = 2 + P := by ring
      rcases le_or_gt x x_c with hxc | hxc
      · -- Cold `[0, x_c]`
        have hsE := hsqrtE_cold x ⟨hx0, hxc⟩
        have hfP : f x ≤ Ps := (hDir.hfcold x ⟨hx0, hxc⟩).trans hDir.hf0
        have h1η : 1 + |innerC0 + P * (x - 1)| ≤ 2 * Ps := by linarith only [hη_glob, hP100, hP_le_Ps]
        have hprod : 51000 * (1 + |innerC0 + P * (x - 1)|) * (Real.sqrt (E x) * f x) ≤ 102000 * Ps ^ (-2 : ℝ) := by
          have h1 : Real.sqrt (E x) * f x ≤ Ps ^ (-4 : ℝ) * Ps := mul_le_mul hsE hfP hf0 (Real.rpow_nonneg hPs0.le _)
          have h2 : 51000 * (1 + |innerC0 + P * (x - 1)|) * (Real.sqrt (E x) * f x) ≤
              51000 * (2 * Ps) * (Ps ^ (-4 : ℝ) * Ps) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1η (by norm_num)) h1 (mul_nonneg hsEpos.le hf0) (by positivity)
          have he : 51000 * (2 * Ps) * (Ps ^ (-4 : ℝ) * Ps) = 102000 * Ps ^ (-2 : ℝ) := by
            have hsp : Ps * (Ps ^ (-4 : ℝ) * Ps) = Ps ^ (-2 : ℝ) := by
              rw [show Ps * (Ps ^ (-4 : ℝ) * Ps) = Ps ^ (1 : ℝ) * Ps ^ (-4 : ℝ) * Ps ^ (1 : ℝ) by
                rw [Real.rpow_one]; ring, ← Real.rpow_add hPs0, ← Real.rpow_add hPs0]
              congr 1; norm_num
            linarith only [hsp]
          linarith only [h2, he]
        have hP2_le : Ps ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
        have hbig : (102000 : ℝ) ≤ 6 * 10 ^ 8 * (1 + Cq) * (a + 1) ^ 8 * Ps := by
          have h1 : (1 : ℝ) ≤ (1 + Cq) * (a + 1) ^ 8 * Ps :=
            one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith only [hCq0])
              (one_le_pow₀ (by linarith only [ha800]))) hPs1
          linarith only [h1]
        linarith only [hprod, hP2_le, hbig]
      · rcases le_or_gt (innerC0 + P * (x - 1)) (100 * Real.log P) with hη_hi | hη_hi
        · -- Strip `[x_c, x_h]` using `CentralAdj.DirectHyp.Ef2_le`
          have hη_lo : -(104 * (a + 1)) ≤ innerC0 + P * (x - 1) := by
            rcases le_or_gt 1 x with h1x | hx1
            · have : 0 ≤ P * (x - 1) := mul_nonneg hP0.le (by linarith only [h1x])
              linarith only [this, hc0.1, ha800]
            · have h1 : (-(100 * Real.log Ps) - innerC0) / Ps ≤ x - 1 := by
                simp only [x_c] at hxc; linarith only [hxc]
              have h2 : Ps * (1 - x) ≤ 100 * Real.log Ps + innerC0 := by
                have := (div_le_iff₀ hPs0).mp h1; linarith only [this]
              have h3 : P * (1 - x) ≤ Ps * (1 - x) :=
                mul_le_mul_of_nonneg_right hP_le_Ps (by linarith only [hx1])
              linarith only [h2, h3, hlogPs_le, hc0.1, hc0.2, ha800]
          have hη_abs : |innerC0 + P * (x - 1)| ≤ 104 * (a + 1) :=
            abs_le.mpr ⟨hη_lo, hη_hi.trans (by linarith only [hlogP_le, ha800])⟩
          have hEf2 := hDir.Ef2_le hCq0 hx0
          have hsEf : Real.sqrt (E x) * f x ≤ 100 * (1 + Cq) * (a + 1) ^ 7 * Ps := by
            have hsq : (Real.sqrt (E x) * f x) ^ 2 ≤ (100 * (1 + Cq) * (a + 1) ^ 7 * Ps) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hE0]
              exact hEf2.trans_eq (by ring)
            exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
          have h1η : 51000 * (1 + |innerC0 + P * (x - 1)|) ≤ 6 * 10 ^ 6 * (a + 1) := by
            linarith only [hη_abs, ha800]
          calc 51000 * (1 + |innerC0 + P * (x - 1)|) * (Real.sqrt (E x) * f x)
              ≤ (6 * 10 ^ 6 * (a + 1)) * (100 * (1 + Cq) * (a + 1) ^ 7 * Ps) :=
                mul_le_mul h1η hsEf (mul_nonneg hsEpos.le hf0) (by positivity)
            _ = 6 * 10 ^ 8 * (1 + Cq) * (a + 1) ^ 8 * Ps := by ring
        · -- Hot-to-2 `(x_h, 2]` via `h3c`
          have hη20 : 20 ≤ innerC0 + P * (x - 1) := by linarith only [hη_hi, hlogP1]
          have hfx := h3c x hη20 hx.2
          have hdec : Real.exp (-((innerC0 + P * (x - 1) - 20) / 50)) ≤ Real.exp (2 / 5) * P ^ (-2 : ℝ) := by
            have hle : -((innerC0 + P * (x - 1) - 20) / 50) ≤ 2 / 5 + -(2 * Real.log P) := by
              linarith only [hη_hi]
            calc Real.exp (-((innerC0 + P * (x - 1) - 20) / 50))
                ≤ Real.exp (2 / 5 + -(2 * Real.log P)) := Real.exp_le_exp.mpr hle
              _ = Real.exp (2 / 5) * Real.exp (-(2 * Real.log P)) := Real.exp_add _ _
              _ = Real.exp (2 / 5) * P ^ (-2 : ℝ) := by
                  congr 1; rw [Real.rpow_def_of_pos hP0]; congr 1; ring
          have he25 : 23 * Real.exp (2 / 5 : ℝ) ≤ 40 := by
            have h1 := Real.exp_bound (x := (2 / 5 : ℝ)) (n := 3) (by norm_num) (by norm_num)
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
              Nat.factorial, pow_one, Nat.cast_one, div_one, zero_add] at h1
            norm_num at h1; linarith only [(abs_le.mp h1).2]
          have hfx' : f x ≤ 40 * P ^ (-2 : ℝ) := by
            calc f x ≤ 23 * (Real.exp (2 / 5) * P ^ (-2 : ℝ)) :=
                  hfx.trans (mul_le_mul_of_nonneg_left hdec (by norm_num))
              _ = (23 * Real.exp (2 / 5)) * P ^ (-2 : ℝ) := by ring
              _ ≤ 40 * P ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right he25 (Real.rpow_nonneg hP0.le _)
          have hsE := hE_le_P2 x hx0
          have h1η : 1 + |innerC0 + P * (x - 1)| ≤ 2 * P := by linarith only [hη_glob, hP100]
          have hprod : 51000 * (1 + |innerC0 + P * (x - 1)|) * (Real.sqrt (E x) * f x) ≤ 4080000 := by
            have h1 := mul_le_mul (mul_le_mul_of_nonneg_left h1η (by norm_num : (0 : ℝ) ≤ 51000))
              (mul_le_mul hsE hfx' hf0 hP0.le) (mul_nonneg hsEpos.le hf0) (by positivity)
            have hcan : P * (P * (40 * P ^ (-2 : ℝ))) = 40 := by
              rw [show P * (P * (40 * P ^ (-2 : ℝ))) = 40 * (P ^ (2 : ℝ) * P ^ (-2 : ℝ)) by
                rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
                ← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero, mul_one]
            rw [show 51000 * (2 * P) * (P * (40 * P ^ (-2 : ℝ))) = 102000 * (P * (P * (40 * P ^ (-2 : ℝ)))) by ring,
              hcan] at h1
            linarith only [h1]
          have hbig : (4080000 : ℝ) ≤ 6 * 10 ^ 8 * (1 + Cq) * (a + 1) ^ 8 * Ps := by
            have h1 : (1 : ℝ) ≤ (1 + Cq) * (a + 1) ^ 8 * Ps :=
              one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith only [hCq0])
                (one_le_pow₀ (by linarith only [ha800]))) hPs1
            linarith only [h1]
          exact hprod.trans hbig
  · -- (3) `|ν * rdot x| ≤ Ps^{-A} / 4` for ALL `x > 2` via `CentralGraph.far_tail_pointwise`!
    intro x hx
    have hx0 : 0 ≤ x := by linarith only [hx]
    have hrd : |ν * rdot x| ≤ 51000 * (1 + |innerC0 + P * (x - 1)|) * (E x * f x) := by
      rw [abs_mul, abs_of_pos hν0]
      exact (mul_le_mul_of_nonneg_left (hrdot_bd x hx0) hν0.le).trans_eq (by field_simp [hν0.ne'])
    have h1η : 51000 * (1 + |innerC0 + P * (x - 1)|) ≤ 102000 * P * (1 + x) := by
      have hpos : 0 ≤ P * (x - 1) := mul_nonneg hP0.le (by linarith only [hx])
      have habs : |innerC0 + P * (x - 1)| ≤ 2 + P * (x - 1) :=
        (abs_add_le _ _).trans (add_le_add hc0_abs (by rw [abs_of_nonneg hpos]))
      have h1 : 1 + (2 + P * (x - 1)) ≤ 2 * P * (1 + x) := by nlinarith only [hP100, hx]
      linarith only [habs, h1]
    have hEfd : |ν * rdot x| ≤ 102000 * P * (1 + x) * (E x * f x) :=
      hrd.trans (mul_le_mul_of_nonneg_right h1η (mul_nonneg (hDir.hE x hx0).1 (hDir.henv x hx0).1.le))
    have hfar := far_tail_pointwise (C := 102000) (c := 1 / 50) hx0 (by positivity)
      (by simpa [div_eq_mul_inv, mul_comm] using h3d x hx.le) hEfd
    -- Bound `102000 * P * exp (-(P / 50)) ≤ Ps ^ (-A) / 4`
    have hP_exp : P * Real.exp (-(P / 100)) ≤ 100 := by
      have h1 : P / 100 ≤ Real.exp (P / 100) := by linarith only [Real.add_one_le_exp (P / 100)]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(P / 100))).le
      have hcan2 : Real.exp (P / 100) * Real.exp (-(P / 100)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [hcan2] at h2; linarith only [h2]
    have hsplit : Real.exp (-(1 / 50 * P)) = Real.exp (-(P / 100)) * Real.exp (-(P / 100)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : 4 * (102000 * P * Real.exp (-(1 / 50 * P))) ≤ Real.exp (-(A * a)) := by
      rw [hsplit]
      have h1 : 4 * (102000 * P * (Real.exp (-(P / 100)) * Real.exp (-(P / 100)))) ≤
          40800000 * Real.exp (-(P / 100)) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_exp (by norm_num : (0 : ℝ) ≤ 408000))
          (Real.exp_pos (-(P / 100))).le
        linarith only [this]
      have h2 : Real.exp (-(P / 100)) ≤ Real.exp (-26) * Real.exp (-(A * a)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hP_far])
      have h26 : (40800000 : ℝ) * Real.exp (-26) ≤ 1 := by
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos 26), one_mul]
        have h2pow := exp_ge_two_pow 26
        norm_num at h2pow; linarith only [h2pow]
      calc 4 * (102000 * P * (Real.exp (-(P / 100)) * Real.exp (-(P / 100))))
          ≤ 40800000 * Real.exp (-(P / 100)) := h1
        _ ≤ 40800000 * (Real.exp (-26) * Real.exp (-(A * a))) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = (40800000 * Real.exp (-26)) * Real.exp (-(A * a)) := by ring
        _ ≤ 1 * Real.exp (-(A * a)) := mul_le_mul_of_nonneg_right h26 (Real.exp_pos _).le
        _ = Real.exp (-(A * a)) := one_mul _
    have hPs_A : Real.exp (-(A * a)) ≤ Ps ^ (-A) := by
      rw [Real.rpow_def_of_pos hPs0]
      exact Real.exp_le_exp.mpr (by nlinarith only [hA0, hlogPs_le])
    linarith only [hfar, h4, hPs_A]

/-- Construct the bounded operators `B_loc : 𝓗 × 𝓗 →L[ℂ] 𝓗` and `E_far : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗`
splitting `β • physOpDomDeriv K K' ν ha β` on `dom0Submodule ha` (`centralgraphv4:boundedfactor`). -/
lemma left_deriv_split_at {K K' : ℝ → ℝ → ℝ} {a ν μ Ps P Cq A β₁ β : ℝ} {f f' : ℝ → ℝ}
    (Pr : CoupledProfile) (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq Pr.E Pr.F f f')
    (hCq0 : 0 ≤ Cq) (hP100 : 100 ≤ P) (hP_le_Ps : P ≤ Ps) (hA0 : 0 < A) (hβ_lt : β₁ < β)
    (hE_cd : ContDiffOn ℝ 1 (ProfileC1.refEBcf K K' ν) (Ici β₁))
    (hR_cd : ContDiffOn ℝ 1 (ProfileC1.refRBcf K K' ν) (Ici β₁))
    (hE_val : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν t ξ = ProfileC1.refE K K' ν t ξ)
    (hR_val : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν t ξ = ProfileC1.refR K K' ν t ξ)
    (hW_pt : ∀ ξ ≥ 0, DifferentiableAt ℝ (fun t => ProfileC1.refW K K' ν t ξ) β)
    (hPE_ref : ∀ x ≥ 0, Pr.E x = ProfileC1.refE K K' ν β x)
    (hPf_ref : ∀ x ≥ 0, f x = ProfileC1.refF K K' ν β x)
    (hW_cont : ContinuousOn (ProfileC1.refW K K' ν β) (Ici 0))
    (hE_max : ∀ x ≥ 0, Pr.E x ≤ ν * P ^ 2 / 2)
    (hCq_cold : Cq * Ps ^ (-90 : ℝ) ≤ 1)
    (hP_far : 100 * (A * a + 26) ≤ P)
    (hwdot_bd : ∀ x ≥ 0, |β * deriv (fun t => ProfileC1.refW K K' ν t x) β| ≤
      1000 * (1 + max 0 (-(innerC0 + P * (x - 1)))))
    (hrdot_bd : ∀ x ≥ 0, |β * deriv (fun t => ProfileC1.refR K K' ν t x) β| ≤
      51000 * (1 + |innerC0 + P * (x - 1)|) * ProfileC1.refR K K' ν β x)
    (h3c : ∀ x, 20 ≤ innerC0 + P * (x - 1) → x ≤ 2 →
      f x ≤ 23 * Real.exp (-((innerC0 + P * (x - 1) - 20) / 50)))
    (h3d : ∀ x ≥ 2, Pr.E x * f x ≤ Real.exp (-(P / 50)) / (1 + x)) :
    ∃ (B_loc : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] Lp ℂ 2 (ouMeasure a))
      (E_far : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
        (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))),
      ‖B_loc‖ ≤ 10 ^ 9 * (1 + Cq) * (a + 1) ^ 8 * Ps ∧
      ‖E_far‖ ≤ Ps ^ (-A) ∧
      ∀ w : Wave2.dom0Submodule ha,
        β • Wave2.physOpDomDeriv K K' ν ha β w =
          ((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • (-Wave2.dom0Dil ha w) +
          ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • ((Wave2.dom0Incl ha w).1, 0) +
          R10.burnSource ν Pr (B_loc (Wave2.dom0Incl ha w)) +
          E_far (Wave2.dom0Incl ha w) := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hPs0 : 0 < Ps := by linarith only [hP100, hP_le_Ps]
  have hnhds : Ici β₁ ∈ 𝓝 β := Filter.mem_of_superset (Ioi_mem_nhds hβ_lt) Ioi_subset_Ici_self
  have hEd : HasDerivAt (ProfileC1.refEBcf K K' ν) (deriv (ProfileC1.refEBcf K K' ν) β) β :=
    ((hE_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hRd : HasDerivAt (ProfileC1.refRBcf K K' ν) (deriv (ProfileC1.refRBcf K K' ν) β) β :=
    ((hR_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hE_pt : ∀ x : Ici (0 : ℝ),
      deriv (ProfileC1.refEBcf K K' ν) β x =
        ProfileC1.refE K K' ν β x * deriv (fun t => ProfileC1.refW K K' ν t x) β := fun x => by
    let ev : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
    have h1 : HasDerivAt (fun t => ProfileC1.refEBcf K K' ν t x)
        (deriv (ProfileC1.refEBcf K K' ν) β x) β := ev.hasFDerivAt.comp_hasDerivAt β hEd
    have heq : (fun t => ProfileC1.refEBcf K K' ν t x) =ᶠ[𝓝 β]
        (fun t => ProfileC1.refE K K' ν t x) := by
      filter_upwards [hnhds] with t ht; exact hE_val t ht x
    have h2 : HasDerivAt (fun t => ProfileC1.refE K K' ν t x)
        (ProfileC1.refE K K' ν β x * deriv (fun t => ProfileC1.refW K K' ν t x) β) β := by
      unfold ProfileC1.refE; exact (hW_pt x x.2).hasDerivAt.exp
    exact (h1.congr_of_eventuallyEq heq.symm).unique h2
  have hR_pt : ∀ x : Ici (0 : ℝ),
      deriv (ProfileC1.refRBcf K K' ν) β x = deriv (fun t => ProfileC1.refR K K' ν t x) β := fun x => by
    let ev : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
    have h1 : HasDerivAt (fun t => ProfileC1.refRBcf K K' ν t x)
        (deriv (ProfileC1.refRBcf K K' ν) β x) β := ev.hasFDerivAt.comp_hasDerivAt β hRd
    have heq : (fun t => ProfileC1.refRBcf K K' ν t x) =ᶠ[𝓝 β]
        (fun t => ProfileC1.refR K K' ν t x) := by
      filter_upwards [hnhds] with t ht; exact hR_val t ht x
    exact (h1.congr_of_eventuallyEq heq.symm).deriv.symm
  -- Pointwise bounds from `left_mult_pointwise_bounds`
  have hrdot_bd' : ∀ x ≥ 0, |β * deriv (fun t => ProfileC1.refR K K' ν t x) β| ≤
      51000 * (1 + |innerC0 + P * (x - 1)|) * (ν⁻¹ * Pr.E x * f x) := fun x hx => by
    have h := hrdot_bd x hx
    have hreq : ProfileC1.refR K K' ν β x = ν⁻¹ * Pr.E x * f x := by
      rw [hPE_ref x hx, hPf_ref x hx]; unfold ProfileC1.refR ProfileC1.refE; rw [one_div]
    rwa [← hreq]
  obtain ⟨hbd1, hbd2, hbd3⟩ := left_mult_pointwise_bounds ha800 hν1 hν2 hDir hCq0 hP100 hP_le_Ps hA0
    hE_max hCq_cold hP_far hwdot_bd hrdot_bd' h3c h3d
  -- Continuous positive `√(refE β (max x 0))` on `ℝ`
  have hmax_cont : Continuous (fun x : ℝ => (⟨max x 0, le_max_right x 0⟩ : Ici (0 : ℝ))) :=
    Continuous.subtype_mk (continuous_id.max continuous_const) _
  have hsE_cont : Continuous (fun x : ℝ => Real.sqrt (ProfileC1.refE K K' ν β (max x 0))) := by
    have h1 : Continuous (fun x : ℝ => ProfileC1.refW K K' ν β (max x 0)) :=
      hW_cont.comp_continuous (continuous_id.max continuous_const) fun x => le_max_right x 0
    exact Real.continuous_sqrt.comp (Real.continuous_exp.comp h1)
  have hsE_pos : ∀ x : ℝ, 0 < Real.sqrt (ProfileC1.refE K K' ν β (max x 0)) := fun x =>
    Real.sqrt_pos.mpr (Real.exp_pos _)
  set dE := deriv (ProfileC1.refEBcf K K' ν) β
  set dR := deriv (ProfileC1.refRBcf K K' ν) β
  -- Build the three bounded `Mult` multipliers `m1`, `m2`, `m_far`
  have hK1_0 : 0 ≤ 2 * 10 ^ 5 * (a + 1) * Ps := by positivity
  have hK2_0 : 0 ≤ 6 * 10 ^ 8 * (1 + Cq) * (a + 1) ^ 8 * Ps := by positivity
  have hKf_0 : 0 ≤ Ps ^ (-A) / 4 := div_nonneg (Real.rpow_nonneg hPs0.le _) (by norm_num)
  let m1 : Mult :=
    { f := (Ici (0 : ℝ)).indicator (fun x =>
        β * dE ⟨max x 0, le_max_right x 0⟩ / Real.sqrt (ProfileC1.refE K K' ν β (max x 0)))
      meas := (((continuous_const.mul (dE.continuous.comp hmax_cont)).div hsE_cont
        fun x => (hsE_pos x).ne').measurable).indicator measurableSet_Ici
      K := 2 * 10 ^ 5 * (a + 1) * Ps
      K0 := hK1_0
      bound := fun x => by
        by_cases hx : 0 ≤ x
        · rw [indicator_of_mem hx]
          have hm : (⟨max x 0, le_max_right x 0⟩ : Ici (0 : ℝ)) = ⟨x, hx⟩ := Subtype.ext (max_eq_left hx)
          rw [hm, max_eq_left hx, hE_pt ⟨x, hx⟩]
          have hEpos : 0 < ProfileC1.refE K K' ν β x := Real.exp_pos _
          have heq : β * (ProfileC1.refE K K' ν β x * deriv (fun t => ProfileC1.refW K K' ν t x) β) /
              Real.sqrt (ProfileC1.refE K K' ν β x) =
              Real.sqrt (Pr.E x) * (β * deriv (fun t => ProfileC1.refW K K' ν t x) β) := by
            rw [hPE_ref x hx]
            have hsq : Real.sqrt (ProfileC1.refE K K' ν β x) * Real.sqrt (ProfileC1.refE K K' ν β x) =
                ProfileC1.refE K K' ν β x := Real.mul_self_sqrt hEpos.le
            have hsne : Real.sqrt (ProfileC1.refE K K' ν β x) ≠ 0 := (Real.sqrt_pos.mpr hEpos).ne'
            rw [div_eq_iff hsne]
            calc β * (ProfileC1.refE K K' ν β x * deriv (fun t => ProfileC1.refW K K' ν t x) β)
                = β * ((Real.sqrt (ProfileC1.refE K K' ν β x) * Real.sqrt (ProfileC1.refE K K' ν β x)) *
                    deriv (fun t => ProfileC1.refW K K' ν t x) β) := by rw [hsq]
              _ = Real.sqrt (ProfileC1.refE K K' ν β x) *
                    (β * deriv (fun t => ProfileC1.refW K K' ν t x) β) *
                    Real.sqrt (ProfileC1.refE K K' ν β x) := by ring
          rw [heq]; exact hbd1 x hx
        · rw [indicator_of_notMem hx, abs_zero]; exact hK1_0 }
  let m2 : Mult :=
    { f := (Icc (0 : ℝ) 2).indicator (fun x =>
        ν * (β * dR ⟨max x 0, le_max_right x 0⟩) / Real.sqrt (ProfileC1.refE K K' ν β (max x 0)))
      meas := (((continuous_const.mul (continuous_const.mul (dR.continuous.comp hmax_cont))).div hsE_cont
        fun x => (hsE_pos x).ne').measurable).indicator measurableSet_Icc
      K := 6 * 10 ^ 8 * (1 + Cq) * (a + 1) ^ 8 * Ps
      K0 := hK2_0
      bound := fun x => by
        by_cases hx : x ∈ Icc (0 : ℝ) 2
        · rw [indicator_of_mem hx]
          have hm : (⟨max x 0, le_max_right x 0⟩ : Ici (0 : ℝ)) = ⟨x, hx.1⟩ := Subtype.ext (max_eq_left hx.1)
          rw [hm, max_eq_left hx.1, hR_pt ⟨x, hx.1⟩, ← hPE_ref x hx.1]
          exact hbd2 x hx
        · rw [indicator_of_notMem hx, abs_zero]; exact hK2_0 }
  let m_far : Mult :=
    { f := (Ioi (2 : ℝ)).indicator (fun x => ν * (β * dR ⟨max x 0, le_max_right x 0⟩))
      meas := (continuous_const.mul (continuous_const.mul (dR.continuous.comp hmax_cont))).measurable.indicator
        measurableSet_Ioi
      K := Ps ^ (-A) / 4
      K0 := hKf_0
      bound := fun x => by
        by_cases hx : 2 < x
        · rw [indicator_of_mem hx]
          have hx0 : 0 ≤ x := by linarith only [hx]
          have hm : (⟨max x 0, le_max_right x 0⟩ : Ici (0 : ℝ)) = ⟨x, hx0⟩ := Subtype.ext (max_eq_left hx0)
          rw [hm, hR_pt ⟨x, hx0⟩]
          exact hbd3 x hx
        · rw [indicator_of_notMem hx, abs_zero]; exact hKf_0 }
  -- Define `B_loc` and `E_far`
  let H := Lp ℂ 2 (ouMeasure a)
  let B_loc : (H × H) →L[ℂ] H :=
    m1.op.comp (ContinuousLinearMap.fst ℂ H H) + m2.op.comp (ContinuousLinearMap.snd ℂ H H)
  let E_far : (H × H) →L[ℂ] (H × H) :=
    ((-m_far.op).prod (((ν : ℂ)⁻¹) • m_far.op)).comp (ContinuousLinearMap.snd ℂ H H)
  have hB_norm : ‖B_loc‖ ≤ 10 ^ 9 * (1 + Cq) * (a + 1) ^ 8 * Ps := by
    have h1 : ‖m1.op.comp (ContinuousLinearMap.fst ℂ H H)‖ ≤ m1.K :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul m1.norm_op_le (ContinuousLinearMap.norm_fst_le ℂ H H) (norm_nonneg _) m1.K0).trans_eq
          (mul_one _))
    have h2 : ‖m2.op.comp (ContinuousLinearMap.snd ℂ H H)‖ ≤ m2.K :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul m2.norm_op_le (ContinuousLinearMap.norm_snd_le ℂ H H) (norm_nonneg _) m2.K0).trans_eq
          (mul_one _))
    have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
    have hm1_le : m1.K ≤ 2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 8 * Ps := by
      simp only [m1]
      have hT18 : a + 1 ≤ (a + 1) ^ 8 := le_self_pow₀ (by linarith only [ha800]) (by norm_num)
      have hCq1 : 1 ≤ 1 + Cq := by linarith only [hCq0]
      have h1' : a + 1 ≤ (1 + Cq) * (a + 1) ^ 8 :=
        hT18.trans (le_mul_of_one_le_left (by positivity) hCq1)
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 5)) hPs0.le
      linarith only [this]
    have hsum : 2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 8 * Ps + 6 * 10 ^ 8 * (1 + Cq) * (a + 1) ^ 8 * Ps ≤
        10 ^ 9 * (1 + Cq) * (a + 1) ^ 8 * Ps := by
      have hpos : 0 ≤ (1 + Cq) * (a + 1) ^ 8 * Ps := by positivity
      linarith only [hpos]
    exact htri.trans (by linarith only [hm1_le, hsum])
  have hE_norm : ‖E_far‖ ≤ Ps ^ (-A) := by
    have hνi : ‖((ν : ℂ)⁻¹)‖ ≤ 2 := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0, inv_le_comm₀ hν0 two_pos]
      linarith only [hν1]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg hPs0.le _) fun U => ?_
    change ‖(-(m_far.op U.2), ((ν : ℂ)⁻¹) • m_far.op U.2)‖ ≤ Ps ^ (-A) * ‖U‖
    rw [Prod.norm_def, norm_neg, norm_smul]
    have hm : ‖m_far.op U.2‖ ≤ Ps ^ (-A) / 4 * ‖U‖ :=
      (m_far.op.le_opNorm U.2).trans (mul_le_mul m_far.norm_op_le (norm_snd_le U) (norm_nonneg _) m_far.K0)
    have hP0' : 0 ≤ Ps ^ (-A) * ‖U‖ := mul_nonneg (Real.rpow_nonneg hPs0.le _) (norm_nonneg U)
    refine max_le (by linarith only [hm, hP0']) ?_
    calc ‖((ν : ℂ)⁻¹)‖ * ‖m_far.op U.2‖ ≤ 2 * (Ps ^ (-A) / 4 * ‖U‖) :=
          mul_le_mul hνi hm (norm_nonneg _) zero_le_two
      _ ≤ Ps ^ (-A) * ‖U‖ := by linarith only [hP0']
  refine ⟨B_loc, E_far, hB_norm, hE_norm, fun w => ?_⟩
  -- Exact componentwise a.e. equality on `ouMeasure a`!
  let u : H := (Wave2.dom0Incl ha w).1
  let v : H := (Wave2.dom0Incl ha w).2
  have hpos : ∀ᵐ x ∂(ouMeasure a), 0 < x :=
    (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)
  -- Expand LHS: `β • physOpDomDeriv = ȧ (-dom0Dil w) + β • physMultPertDeriv (u, v)`
  have hlhs : β • Wave2.physOpDomDeriv K K' ν ha β w =
      ((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • (-Wave2.dom0Dil ha w) +
      ((β : ℝ) : ℂ) • Wave2.physMultPertDeriv K K' ν ha β (u, v) := by
    unfold Wave2.physOpDomDeriv
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_add, smul_neg, neg_smul]
    rw [← mul_smul, Complex.coe_smul, Complex.coe_smul]
    rfl
  rw [hlhs, add_assoc, add_assoc]
  congr 1
  -- Now compare `β • physMultPertDeriv (u, v)` with `μ̇ (u, 0) + C_r (B_loc (u, v)) + E_far (u, v)`
  have hpm : Wave2.physMultPertDeriv K K' ν ha β (u, v) =
      (deriv (ProfileC1.refMu K K' ν) β • u - Wave2.multOfBcf ha dE u + (-ν) • Wave2.multOfBcf ha dR v,
       ν⁻¹ • Wave2.multOfBcf ha dE u + Wave2.multOfBcf ha dR v) := by
    simp only [Wave2.physMultPertDeriv, Wave2.block2x2L_apply, sub_apply,
      smul_apply, one_apply_eq_self, dE, dR]
    rfl
  rw [hpm]
  refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
  · -- Component 1 a.e. equality
    have hsm1 : (((β : ℝ) : ℂ) • (deriv (ProfileC1.refMu K K' ν) β • u - Wave2.multOfBcf ha dE u +
        (-ν) • Wave2.multOfBcf ha dR v,
        ν⁻¹ • Wave2.multOfBcf ha dE u + Wave2.multOfBcf ha dR v)).1 =
      ((β : ℝ) : ℂ) • (deriv (ProfileC1.refMu K K' ν) β • u - Wave2.multOfBcf ha dE u +
        (-ν) • Wave2.multOfBcf ha dR v) := rfl
    rw [hsm1]
    have hrhs1 : (((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • (u, (0 : H)) +
        (R10.burnSource ν Pr (B_loc (u, v)) + E_far (u, v))).1 =
      ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • u +
        (-(Pr.SE.op (m1.op u + m2.op v)) + -(m_far.op v)) := rfl
    rw [hrhs1]
    filter_upwards [Lp.coeFn_smul ((β : ℝ) : ℂ)
        (deriv (ProfileC1.refMu K K' ν) β • u - Wave2.multOfBcf ha dE u + (-ν) • Wave2.multOfBcf ha dR v),
      Lp.coeFn_add (deriv (ProfileC1.refMu K K' ν) β • u - Wave2.multOfBcf ha dE u) ((-ν) • Wave2.multOfBcf ha dR v),
      Lp.coeFn_sub (deriv (ProfileC1.refMu K K' ν) β • u) (Wave2.multOfBcf ha dE u),
      Lp.coeFn_smul (deriv (ProfileC1.refMu K K' ν) β) u,
      Lp.coeFn_smul (-ν) (Wave2.multOfBcf ha dR v),
      Wave2.multOfBcf_ae ha dE u, Wave2.multOfBcf_ae ha dR v,
      Lp.coeFn_add (((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • u)
        (-(Pr.SE.op (m1.op u + m2.op v)) + -(m_far.op v)),
      Lp.coeFn_smul ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) u,
      Lp.coeFn_add (-(Pr.SE.op (m1.op u + m2.op v))) (-(m_far.op v)),
      Lp.coeFn_neg (Pr.SE.op (m1.op u + m2.op v)), Lp.coeFn_neg (m_far.op v),
      Pr.SE.op_ae (m1.op u + m2.op v), Lp.coeFn_add (m1.op u) (m2.op v),
      m1.op_ae u, m2.op_ae v, m_far.op_ae v, hpos] with
      x c1 c2 c3 c4 c5 cdE cdR r1 r2 r3 r4 r5 rSE r12 rm1 rm2 rmf hx
    rw [c1, Pi.smul_apply, c2, Pi.add_apply, c3, Pi.sub_apply, c4, Pi.smul_apply, c5, Pi.smul_apply,
      cdE, cdR, r1, Pi.add_apply, r2, Pi.smul_apply, r3, Pi.add_apply, r4, Pi.neg_apply, r5, Pi.neg_apply,
      rSE, r12, Pi.add_apply, rm1, rm2, rmf]
    simp only [Complex.real_smul, smul_eq_mul, CoupledProfile.SE, m1, m2, m_far]
    have hE_mx : ProfileC1.refE K K' ν β (max x 0) = ProfileC1.refE K K' ν β x := by
      rw [max_eq_left hx.le]
    rw [indicator_of_mem hx.le, hPE_ref x hx.le]
    have hEpos : 0 < ProfileC1.refE K K' ν β x := Real.exp_pos _
    have hsne : (Real.sqrt (ProfileC1.refE K K' ν β x) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hEpos).ne'
    rcases le_or_gt x 2 with hx2 | hx2
    · rw [indicator_of_mem (⟨hx.le, hx2⟩ : x ∈ Icc (0 : ℝ) 2),
        indicator_of_notMem (not_lt.mpr hx2 : x ∉ Ioi (2 : ℝ)), hE_mx]
      push_cast; field_simp [hsne]; ring
    · rw [indicator_of_notMem (fun h : x ∈ Icc (0 : ℝ) 2 => not_le.mpr hx2 h.2),
        indicator_of_mem hx2, hE_mx]
      push_cast; field_simp [hsne]; ring
  · -- Component 2 a.e. equality
    have hsm2 : (((β : ℝ) : ℂ) • (deriv (ProfileC1.refMu K K' ν) β • u - Wave2.multOfBcf ha dE u +
        (-ν) • Wave2.multOfBcf ha dR v,
        ν⁻¹ • Wave2.multOfBcf ha dE u + Wave2.multOfBcf ha dR v)).2 =
      ((β : ℝ) : ℂ) • (ν⁻¹ • Wave2.multOfBcf ha dE u + Wave2.multOfBcf ha dR v) := rfl
    rw [hsm2]
    have hrhs2 : (((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • (u, (0 : H)) +
        (R10.burnSource ν Pr (B_loc (u, v)) + E_far (u, v))).2 =
      (0 : H) + (((ν : ℂ)⁻¹) • Pr.SE.op (m1.op u + m2.op v) + ((ν : ℂ)⁻¹) • m_far.op v) := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_zero]
      rfl
    rw [hrhs2, zero_add]
    filter_upwards [Lp.coeFn_smul ((β : ℝ) : ℂ)
        (ν⁻¹ • Wave2.multOfBcf ha dE u + Wave2.multOfBcf ha dR v),
      Lp.coeFn_add (ν⁻¹ • Wave2.multOfBcf ha dE u) (Wave2.multOfBcf ha dR v),
      Lp.coeFn_smul ν⁻¹ (Wave2.multOfBcf ha dE u),
      Wave2.multOfBcf_ae ha dE u, Wave2.multOfBcf_ae ha dR v,
      Lp.coeFn_add (((ν : ℂ)⁻¹) • Pr.SE.op (m1.op u + m2.op v)) (((ν : ℂ)⁻¹) • m_far.op v),
      Lp.coeFn_smul ((ν : ℂ)⁻¹) (Pr.SE.op (m1.op u + m2.op v)),
      Lp.coeFn_smul ((ν : ℂ)⁻¹) (m_far.op v),
      Pr.SE.op_ae (m1.op u + m2.op v), Lp.coeFn_add (m1.op u) (m2.op v),
      m1.op_ae u, m2.op_ae v, m_far.op_ae v, hpos] with
      x c1 c2 c3 cdE cdR r1 r2 r3 rSE r12 rm1 rm2 rmf hx
    rw [c1, Pi.smul_apply, c2, Pi.add_apply, c3, Pi.smul_apply, cdE, cdR,
      r1, Pi.add_apply, r2, Pi.smul_apply, r3, Pi.smul_apply, rSE, r12, Pi.add_apply, rm1, rm2, rmf]
    simp only [Complex.real_smul, smul_eq_mul, CoupledProfile.SE, m1, m2, m_far]
    have hE_mx : ProfileC1.refE K K' ν β (max x 0) = ProfileC1.refE K K' ν β x := by
      rw [max_eq_left hx.le]
    rw [indicator_of_mem hx.le, hPE_ref x hx.le]
    have hEpos : 0 < ProfileC1.refE K K' ν β x := Real.exp_pos _
    have hsne : (Real.sqrt (ProfileC1.refE K K' ν β x) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hEpos).ne'
    have hνne : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
    rcases le_or_gt x 2 with hx2 | hx2
    · rw [indicator_of_mem (⟨hx.le, hx2⟩ : x ∈ Icc (0 : ℝ) 2),
        indicator_of_notMem (not_lt.mpr hx2 : x ∉ Ioi (2 : ℝ)), hE_mx]
      push_cast; field_simp [hsne, hνne]; ring
    · rw [indicator_of_notMem (fun h : x ∈ Icc (0 : ℝ) 2 => not_le.mpr hx2 h.2),
        indicator_of_mem hx2, hE_mx]
      push_cast; field_simp [hsne, hνne]; ring

/-! ### Section 2: Continuous extension `ψ_Ldot : (𝓗 × 𝓗) →L[ℂ] ℂ` for any real row -/

/-- Burning-row operator norm bound: `‖ψ ∘ C_r‖ ≤ b` whenever `∫ gw E ς² ≤ b²`. -/
lemma norm_row_comp_burnSource_le {a ν B : ℝ} (ha : 0 < a) (_hν0 : 0 < ν) (hB0 : 0 ≤ B)
    (Pr : CoupledProfile)
    (ψ : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ) (wu wv : ouDomain ha)
    (hrep : ∀ g, ψ g = inner ℂ (wu : Lp ℂ 2 (ouMeasure a)) g.1 +
      inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) g.2)
    (hwu : star (wu : Lp ℂ 2 (ouMeasure a)) = wu)
    (hwv : star (wv : Lp ℂ 2 (ouMeasure a)) = wv)
    (_hI : IntegrableOn (fun x => gw a x * Pr.E x *
      (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
        ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2) (Ioi 0))
    (hB : ∫ x in Ioi 0, gw a x * Pr.E x *
      (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
        ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2 ≤ B ^ 2) :
    ‖ψ.comp (R10.burnSource ν Pr)‖ ≤ B := by
  let ς : Lp ℂ 2 (ouMeasure a) :=
    -(Pr.SE.op (wu : Lp ℂ 2 (ouMeasure a))) + ((ν : ℂ)⁻¹) • (Pr.SE.op (wv : Lp ℂ 2 (ouMeasure a)))
  have hς_eq : ∀ h : Lp ℂ 2 (ouMeasure a), ψ (R10.burnSource ν Pr h) = inner ℂ ς h := fun h => by
    rw [hrep, R10.burnSource_apply]
    have h1 : inner ℂ (wu : Lp ℂ 2 (ouMeasure a)) (-(Pr.SE.op h)) =
        inner ℂ (-(Pr.SE.op (wu : Lp ℂ 2 (ouMeasure a)))) h := by
      rw [inner_neg_right, inner_neg_left]
      exact congrArg Neg.neg (inner_mulOp Pr.SE.f Pr.SE.meas Pr.SE.K0 Pr.SE.bound _ _)
    have h2 : inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) (((ν : ℂ)⁻¹) • Pr.SE.op h) =
        inner ℂ (((ν : ℂ)⁻¹) • Pr.SE.op (wv : Lp ℂ 2 (ouMeasure a))) h := by
      rw [inner_smul_right, inner_smul_left, map_inv₀, Complex.conj_ofReal]
      exact congrArg (((ν : ℂ)⁻¹) * ·) (inner_mulOp Pr.SE.f Pr.SE.meas Pr.SE.K0 Pr.SE.bound _ _)
    rw [h1, h2, inner_add_left]
  have hς_ae : (ς : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((Real.sqrt (Pr.E x) * (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
        ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re) : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_add (-(Pr.SE.op (wu : Lp ℂ 2 (ouMeasure a))))
        (((ν : ℂ)⁻¹) • Pr.SE.op (wv : Lp ℂ 2 (ouMeasure a))),
      Lp.coeFn_neg (Pr.SE.op (wu : Lp ℂ 2 (ouMeasure a))),
      Lp.coeFn_smul ((ν : ℂ)⁻¹) (Pr.SE.op (wv : Lp ℂ 2 (ouMeasure a))),
      Pr.SE.op_ae (wu : Lp ℂ 2 (ouMeasure a)), Pr.SE.op_ae (wv : Lp ℂ 2 (ouMeasure a)),
      real_rep ha wu hwu, real_rep ha wv hwv] with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, Pi.add_apply, h2, Pi.neg_apply, h3, Pi.smul_apply, h4, h5, h6, h7]
    simp only [CoupledProfile.SE, smul_eq_mul]; push_cast; ring
  have hς_norm : ‖ς‖ ≤ B := by
    have hsq := norm_sq_of_real_rep ς hς_ae
    have heq : ∫ x in Ioi 0, gw a x * (Real.sqrt (Pr.E x) *
        (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
          ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re)) ^ 2 =
      ∫ x in Ioi 0, gw a x * Pr.E x *
        (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
          ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      rw [mul_pow, Real.sq_sqrt (Pr.hE0 x)]; ring
    have hle : ‖ς‖ ^ 2 ≤ B ^ 2 := by rw [hsq, heq]; exact hB
    exact le_of_pow_le_pow_left₀ two_ne_zero hB0 hle
  refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun h => ?_
  change ‖ψ (R10.burnSource ν Pr h)‖ ≤ B * ‖h‖
  rw [hς_eq h]
  exact (norm_inner_le_norm ς h).trans (mul_le_mul_of_nonneg_right hς_norm (norm_nonneg h))

/-- Explicit bounded extension `ψ_Ldot : (𝓗 × 𝓗) →L[ℂ] ℂ` of `ψ ∘ (β • physOpDomDeriv)` on `𝒟₀`. -/
lemma left_action_ext_at {K K' : ℝ → ℝ → ℝ} {a ν β B M_D M_ψ B_n E_n N μ P PA : ℝ}
    (ha : 0 < a) (hν0 : 0 < ν) (hB0 : 0 ≤ B) (hMD0 : 0 ≤ M_D) (hMψ0 : 0 ≤ M_ψ)
    (Pr : CoupledProfile)
    (B_loc : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] Lp ℂ 2 (ouMeasure a))
    (E_far : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hsplit : ∀ w : Wave2.dom0Submodule ha,
      β • Wave2.physOpDomDeriv K K' ν ha β w =
        ((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • (-Wave2.dom0Dil ha w) +
        ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • ((Wave2.dom0Incl ha w).1, 0) +
        R10.burnSource ν Pr (B_loc (Wave2.dom0Incl ha w)) +
        E_far (Wave2.dom0Incl ha w))
    (ψ : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ) (wu wv : ouDomain ha)
    (hrep : ∀ g, ψ g = inner ℂ (wu : Lp ℂ 2 (ouMeasure a)) g.1 +
      inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) g.2)
    (hwu : star (wu : Lp ℂ 2 (ouMeasure a)) = wu)
    (hwv : star (wv : Lp ℂ 2 (ouMeasure a)) = wv)
    (hI : IntegrableOn (fun x => gw a x * Pr.E x *
      (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
        ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2) (Ioi 0))
    (hB : ∫ x in Ioi 0, gw a x * Pr.E x *
      (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
        ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2 ≤ B ^ 2)
    (hD_le : ‖DstarOp ha wu‖ + ‖DstarOp ha wv‖ ≤ M_D)
    (hψ_le : ‖ψ‖ ≤ M_ψ)
    (hBn : ‖B_loc‖ ≤ B_n) (hEn : ‖E_far‖ ≤ E_n)
    (had : |β * deriv (ProfileC1.refA K K' ν) β| ≤ N)
    (hμd : |β * deriv (ProfileC1.refMu K K' ν) β| ≤ N * μ)
    (hMD_N : M_D ≤ N) (hMψ_N : M_ψ ≤ N) (hBn_NP : B_n ≤ N * P) (hEn_PA : E_n ≤ PA) :
    ∃ ψ_Ldot : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ,
      (∀ w : Wave2.dom0Submodule ha,
        ψ_Ldot (Wave2.dom0Incl ha w) = ψ (β • Wave2.physOpDomDeriv K K' ν ha β w)) ∧
      ‖ψ_Ldot‖ ≤ N ^ 2 + N ^ 2 * μ + N * P * B + N * PA := by
  let H := Lp ℂ 2 (ouMeasure a)
  let aDot : ℝ := β * deriv (ProfileC1.refA K K' ν) β
  let μDot : ℝ := β * deriv (ProfileC1.refMu K K' ν) β
  let T_D : (H × H) →L[ℂ] ℂ :=
    (innerSL ℂ (DstarOp ha wu)).comp (ContinuousLinearMap.fst ℂ H H) +
    (innerSL ℂ (DstarOp ha wv)).comp (ContinuousLinearMap.snd ℂ H H)
  let T_M : (H × H) →L[ℂ] ℂ :=
    ψ.comp ((ContinuousLinearMap.fst ℂ H H).prod 0)
  let ψ_Ldot : (H × H) →L[ℂ] ℂ :=
    (aDot : ℂ) • T_D + (μDot : ℂ) • T_M + (ψ.comp (R10.burnSource ν Pr)).comp B_loc + ψ.comp E_far
  have hTD_norm : ‖T_D‖ ≤ M_D := by
    refine ContinuousLinearMap.opNorm_le_bound _ hMD0 fun U => ?_
    change ‖inner ℂ (DstarOp ha wu) U.1 + inner ℂ (DstarOp ha wv) U.2‖ ≤ M_D * ‖U‖
    calc ‖inner ℂ (DstarOp ha wu) U.1 + inner ℂ (DstarOp ha wv) U.2‖
        ≤ ‖inner ℂ (DstarOp ha wu) U.1‖ + ‖inner ℂ (DstarOp ha wv) U.2‖ := norm_add_le _ _
      _ ≤ ‖DstarOp ha wu‖ * ‖U.1‖ + ‖DstarOp ha wv‖ * ‖U.2‖ :=
          add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ ‖DstarOp ha wu‖ * ‖U‖ + ‖DstarOp ha wv‖ * ‖U‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le U) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (norm_snd_le U) (norm_nonneg _))
      _ = (‖DstarOp ha wu‖ + ‖DstarOp ha wv‖) * ‖U‖ := by ring
      _ ≤ M_D * ‖U‖ := mul_le_mul_of_nonneg_right hD_le (norm_nonneg U)
  have hTM_norm : ‖T_M‖ ≤ M_ψ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hMψ0 fun U => ?_
    change ‖ψ (U.1, (0 : H))‖ ≤ M_ψ * ‖U‖
    have hU1 : ‖(U.1, (0 : H))‖ ≤ ‖U‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]; exact norm_fst_le U
    exact (ψ.le_opNorm _).trans (mul_le_mul hψ_le hU1 (norm_nonneg _) hMψ0)
  have hCr_norm : ‖ψ.comp (R10.burnSource ν Pr)‖ ≤ B :=
    norm_row_comp_burnSource_le ha hν0 hB0 Pr ψ wu wv hrep hwu hwv hI hB
  have hℓ : ‖ψ_Ldot‖ ≤ |aDot| * M_D + |μDot| * M_ψ + B * B_n + M_ψ * E_n := by
    have t1 : ‖(aDot : ℂ) • T_D‖ ≤ |aDot| * M_D := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hTD_norm (abs_nonneg _)
    have t2 : ‖(μDot : ℂ) • T_M‖ ≤ |μDot| * M_ψ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hTM_norm (abs_nonneg _)
    have t3 : ‖(ψ.comp (R10.burnSource ν Pr)).comp B_loc‖ ≤ B * B_n :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hCr_norm hBn (norm_nonneg _) hB0)
    have t4 : ‖ψ.comp E_far‖ ≤ M_ψ * E_n :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hψ_le hEn (norm_nonneg _) hMψ0)
    have htri : ‖ψ_Ldot‖ ≤ ‖(aDot : ℂ) • T_D‖ + ‖(μDot : ℂ) • T_M‖ +
        ‖(ψ.comp (R10.burnSource ν Pr)).comp B_loc‖ + ‖ψ.comp E_far‖ := by
      unfold ψ_Ldot
      have a1 := norm_add_le ((aDot : ℂ) • T_D + (μDot : ℂ) • T_M + (ψ.comp (R10.burnSource ν Pr)).comp B_loc)
        (ψ.comp E_far)
      have a2 := norm_add_le ((aDot : ℂ) • T_D + (μDot : ℂ) • T_M) ((ψ.comp (R10.burnSource ν Pr)).comp B_loc)
      have a3 := norm_add_le ((aDot : ℂ) • T_D) ((μDot : ℂ) • T_M)
      linarith only [a1, a2, a3]
    linarith only [htri, t1, t2, t3, t4]
  refine ⟨ψ_Ldot, fun w => ?_,
    left_action_bound hℓ had hμd hMD_N hMψ_N hB0 hBn_NP hMψ_N hEn_PA hMD0 hMψ0
      (le_trans (norm_nonneg _) hEn)⟩
  rw [hsplit w, map_add, map_add, map_add, map_smul, map_smul]
  have hdil_eq : T_D (Wave2.dom0Incl ha w) = ψ (-Wave2.dom0Dil ha w) := by
    let U₁ : ouDomain ha := ⟨(Wave2.dom0Incl ha w).1, (Submodule.mem_prod.mp (Wave2.dom0ToDom ha w).2).1⟩
    let U₂ : ouDomain ha := ⟨(Wave2.dom0Incl ha w).2, (Submodule.mem_prod.mp (Wave2.dom0ToDom ha w).2).2⟩
    have hneg : -Wave2.dom0Dil ha w = (-dilOp ha U₁, -dilOp ha U₂) := rfl
    rw [hneg, row_dil_pairing ha ψ wu wv hrep U₁ U₂]
    rfl
  change (aDot : ℂ) * T_D (Wave2.dom0Incl ha w) + (μDot : ℂ) * T_M (Wave2.dom0Incl ha w) +
      ψ (R10.burnSource ν Pr (B_loc (Wave2.dom0Incl ha w))) + ψ (E_far (Wave2.dom0Incl ha w)) = _
  rw [hdil_eq]
  rfl

/-! ### Section 3: Complete Lemma `centralgraphv4:left` for the constructed family -/

/-- Helper: transfer `AmpRowData` across two `CoupledProfile`s with identical `E`, `F`, `μ`. -/
lemma ampRowData_congr_profile {K K' : ℝ → ℝ → ℝ} {ν N₀ β : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν < 1}
    {ha : 0 < (mZero K K' β ν).2.2.2.1} {P₁ P₂ : CoupledProfile} {lamA : ℝ}
    {φ : (ouDomain ha).prod (ouDomain ha)}
    {ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ} {wu wv : ouDomain ha}
    (hD : AmpRowData K K' ν N₀ β hν1 hν2 ha P₂ lamA φ ψ wu wv)
    (hPE : P₁.E = profE K K' β ν (mZero K K' β ν))
    (hPμ : P₁.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
    (hPF : ∀ x, P₁.F x = profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0)) :
    AmpRowData K K' ν N₀ β hν1 hν2 ha P₁ lamA φ ψ wu wv := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hEeq : P₁.E = P₂.E := hPE.trans hD.hPE.symm
  have hFeq : P₁.F = P₂.F := funext fun x => (hPF x).trans (hD.hPF x).symm
  have hμeq : P₁.μ = P₂.μ := hPμ.trans hD.hPμ.symm
  have hop : ∀ U : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le P₁.Vm P₁.Bm (P₁.Cm hν0) (P₁.Rm hν0) U =
      coupledOp ha hν1 hν2.le P₂.Vm P₂.Bm (P₂.Cm hν0) (P₂.Rm hν0) U := fun U =>
    coupledOp_eq_of_eq_EFmu ha hν1 hν2.le hEeq (fun x => congrFun hFeq x) hμeq U
  refine ⟨hPE, hPμ, hPF, (hop φ).trans hD.hφe, hD.hφ0, hD.hφr, hD.hψ1,
    fun U => by rw [hop U]; exact hD.hψe U, hD.hreal, by rw [hEeq]; exact hD.hEc,
    by rw [hFeq]; exact hD.hFc, hD.hlam, hD.hrep, hD.hwu, hD.hwv, hD.hDu0, hD.hDv0,
    hD.hWuc, hD.hWvc, hD.hDuc, hD.hDvc, fun x hx => ?_⟩
  have ho := hD.hode x hx
  rw [← hEeq, ← hFeq, ← hμeq] at ho
  exact ho

private lemma weak_row_burning_with_lamS {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∃ Kw : ℝ, 0 ≤ Kw ∧ ∃ Kb : ℝ, ∃ kb : ℕ, ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamS : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha) (Pd : ℝ),
        WeakRowData K K' ν N₀ β hν1 hν2 ha P lamS φ ψ wu wv ∧
        ‖ψ‖ ≤ Kw * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 ∧ lamS < 0 ∧ |lamS| ≤ 1 ∧
        DirectHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) Pd innerC0 Cq
          (profE K K' β ν (mZero K K' β ν))
          (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
          (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) ∧
        IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * P.E x *
          (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
            ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2)
          (Ioi 0) ∧
        ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * P.E x *
          (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
            ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2 ≤
          Kb * ((mZero K K' β ν).2.2.2.1 + 1) ^ kb / Pstar (mZero K K' β ν).2.2.2.1 ^ 2 := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have h1ν : 0 < 1 - ν := by linarith
  obtain ⟨Kw, hKw0, βW, hW⟩ := weakRowData_exists hF hν1 hν2 hN₀
  obtain ⟨Cq, hCq, βH, hH⟩ := directHyp_family hF
  obtain ⟨βG, hG⟩ := weakRowGrowth_of_data hF (N₀ := N₀) hν1 hν2
  obtain ⟨Ksv, hKsv0, hKsv⟩ := strip_variation (ηh := 20) (by norm_num)
  obtain ⟨βE, hβE⟩ := scale_error_eventually (δ := 1 / 2) (by norm_num)
  set KS : ℝ := 720 / (1 - ν) with hKSdef
  have hKS0 : 0 ≤ KS := by positivity
  obtain ⟨a₀, ha₀⟩ := Filter.eventually_atTop.1
    (((eventually_poly_le_exp (10 ^ 40 * (1 + 0) * (1 + Cq)) (1 / 3) 30 (by norm_num)).and
      (eventually_poly_le_exp (clDbig Ksv Cq) (1 / 3) 12 (by norm_num))).and
      (eventually_poly_le_exp (2 * (1 + KS)) (1 / 3) 6 (by norm_num)))
  obtain ⟨βA, hAβ⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF ⟨hν1, hν2.le⟩).eventually_ge_atTop (max a₀ (2 + 400 / (ν⁻¹ - 1))))
  refine ⟨Cq, hCq, Kw, hKw0, 230400 * (10 ^ 78 * (1 + clM10) * (1 + clM4) ^ 2 * (1 + KS) ^ 2) *
    (10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) ^ 17, 1106,
    max (max (max βW βH) (max βG βE)) βA, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβW, hβH⟩, hβG, hβE'⟩, hβA⟩ := hβ
  obtain ⟨ha, P, lamS, φ, ψ, wu, wv, Ps, D, hψ, hlamS0, hPs0, hratio, hlamS⟩ := hW β hβW
  obtain ⟨Pd, H⟩ := hH β hβH ν hν1 hν2
  have G := hG β hβG ha P lamS φ ψ wu wv D
  have hAa : max a₀ (2 + 400 / (ν⁻¹ - 1)) ≤ (mZero K K' β ν).2.2.2.1 := hAβ β hβA
  have ha₀a : a₀ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_left _ _) hAa
  have haν : 2 + 400 / (ν⁻¹ - 1) ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_right _ _) hAa
  obtain ⟨⟨e1, e2⟩, e3⟩ := ha₀ _ ha₀a
  obtain ⟨hPbig, hPD⟩ := fin_thresholds H.hPa.1 e1 e2
  have hPd0 : 0 < Pd := lt_of_lt_of_le (Real.exp_pos _) H.hPa.1
  have hPS : (1 + KS) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 ≤ Pd := by
    have e : 1 / 3 * (mZero K K' β ν).2.2.2.1 = (mZero K K' β ν).2.2.2.1 / 3 := by ring
    rw [e] at e3
    have hPS2 : 2 * (1 + KS) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 ≤ Pd := e3.trans H.hPa.1
    have : 0 ≤ (1 + KS) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 := by
      have : 0 < (mZero K K' β ν).2.2.2.1 + 1 := by linarith
      positivity
    linarith
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith [H.ha]
  have hlS : |lamS| ≤ KS * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 / Pd := by
    have hPst : Real.exp ((mZero K K' β ν).2.2.2.1 / 2) ≤ Pstar (mZero K K' β ν).2.2.2.1 := by
      have h1 := (Pstar_bounds ha1).1
      have hsa : 1 ≤ Real.sqrt (mZero K K' β ν).2.2.2.1 := by
        rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
      have := mul_le_mul_of_nonneg_right hsa (Real.exp_pos ((mZero K K' β ν).2.2.2.1 / 2)).le
      linarith
    exact weak_lam_bound ha1 hν2 hPs0 (hratio.trans (hβE β hβE')) hPst hPd0 H.hm1.2 hlamS
  have hlamS_le1 : |lamS| ≤ 1 := by
    refine hlS.trans ((div_le_one hPd0).mpr ?_)
    have h1 : KS * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 ≤ (1 + KS) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact h1.trans hPS
  have hA0 : 0 ≤ (mZero K K' β ν).2.2.2.1 + 1 := (add_pos ha one_pos).le
  have hψ19 : ‖ψ‖ ≤ Kw * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 :=
    hψ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) hKw0)
  have FH : FinHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) Pd Cq Ksv 0 Kw 0 ‖ψ‖ :=
    { ha := H.ha, hν1 := hν1, hν2 := hν2, hPa := H.hPa, hm1 := H.hm1, hμ := H.hμ,
      hCq := hCq.le, hK := hKsv0, hKA := le_rfl, hKN := hKw0,
      hlam := by simp, hNp0 := norm_nonneg _, hNp := hψ19, hPbig := hPbig, hPD := hPD }
  have R : RowODE (mZero K K' β ν).2.2.2.1 ν lamS (famMu K K' ν β)
      (profE K K' β ν (mZero K K' β ν))
      (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
      (fun x => (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
      (fun x => (ouRepD ha wu x).re)
      (fun x => (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
      (fun x => (ouRepD ha wv x).re) := by
    have R0 := weakRowODE_of_data D
    have hPF' : P.F = fun x =>
        profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0) :=
      funext D.hPF
    rw [D.hPE, D.hPμ, hPF'] at R0; exact R0
  obtain ⟨hIu, hu⟩ := re_sq_integral_le ha wu
  obtain ⟨hIv, hv⟩ := re_sq_integral_le ha wv
  obtain ⟨hnu, hnv⟩ := density_norm_le ψ _ _ D.hrep
  obtain ⟨hint, hb⟩ := weak_burning_core R H G FH hIu (hu.trans (pow_le_pow_left₀ (norm_nonneg _) hnu 2))
    hIv (hv.trans (pow_le_pow_left₀ (norm_nonneg _) hnv 2)) hKsv haν hKS0 hPS hlS
  have hPP := Pstar_sq_le ha1 H.hm1.1
  have hPst0 : 0 < Pstar (mZero K K' β ν).2.2.2.1 :=
    lt_of_lt_of_le (mul_pos (Real.sqrt_pos.2 ha) (Real.exp_pos _)) (Pstar_bounds ha1).1
  have hT0 : 0 ≤ 10 ^ 78 * (1 + clM10) * (1 + clM4) ^ 2 * (1 + KS) ^ 2 := by
    have := clM10_nonneg; have := clM4_nonneg; positivity
  have hc0 : 0 ≤ 10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv)) := by
    have := hCq.le; positivity
  have hR : finR (mZero K K' β ν).2.2.2.1 Cq Ksv 0 Kw ^ 17 =
      (10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) ^ 17 *
        ((mZero K K' β ν).2.2.2.1 + 1) ^ 1105 := by
    rw [finR_zero_eq]; exact pow17_aux _ _
  rw [hR] at hb
  refine ⟨ha, P, lamS, φ, ψ, wu, wv, Pd, D, hψ, hlamS0, hlamS_le1, H, ?_, ?_⟩
  · rwa [D.hPE]
  · rw [D.hPE, pow1106_aux]
    exact hb.trans (weak_final_aux (T := 10 ^ 78 * (1 + clM10) * (1 + clM4) ^ 2 * (1 + KS) ^ 2)
      (c := 10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) hT0 hc0
      (pow_nonneg hA0 _) hPd0 hPst0 (le_add_of_nonneg_right zero_le_one) hPP)

set_option maxHeartbeats 1600000 in
/-- **Complete Lemma `centralgraphv4:left` for the constructed family** (`paper.txt` lines
15721–15787): for every fixed `ν ∈ [1/2, 1)`, `N₀ ≥ pocketN0`, and prescribed tail exponent
`A > 0`, there exist `C_B, C_left ≥ 0`, `k_left : ℕ`, and `β₀ : ℝ` such that for all `β ≥ β₀`:
1. The physical operator derivative `β • physOpDomDeriv K K' ν ha β` on `𝒟₀ = dom0Submodule ha`
   splits exactly as
     `β • physOpDomDeriv = ȧ (-dom0Dil) + μ̇ M + C_r B_loc + E_far`,
   with bounded operators `B_loc : 𝓗 × 𝓗 →L[ℂ] 𝓗` and `E_far : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗` obeying
   `‖B_loc‖ ≤ C_B * (a + 1)^8 * Ps` and `‖E_far‖ ≤ Ps ^ (-A)` (`centralgraphv4:boundedfactor`).
2. Both actual central rows `ψS` (weak, `lamS < 0`) and `ψA` (amplitude, `lamA > 0`) admit
   continuous linear extensions `ψS_Ldot, ψA_Ldot : (𝓗 × 𝓗) →L[ℂ] ℂ` agreeing with
   `ψ_i ∘ (β • physOpDomDeriv)` on ALL of `𝒟₀` and obeying (`centralgraphv4:left-est`)
     `‖ψS_Ldot‖ ≤ C_left * (a + 1)^k_left`,   `‖ψA_Ldot‖ ≤ C_left * (a + 1)^k_left`.
3. Also exposes the adjoint graph bounds `‖D* wu‖ + ‖D* wv‖ + ‖a x² wu‖ + ‖a x² wv‖ ≤ C_left (a + 1)^k_left`
   for both rows (reused by `centralgraphv4:rows`). -/
theorem centralgraphv4_left_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν N₀ A : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) (hA0 : 0 < A) :
    ∃ (C_B C_left : ℝ) (k_left : ℕ), 0 ≤ C_B ∧ 0 ≤ C_left ∧
      ∃ β₀ : ℝ, ∀ β ≥ β₀,
        ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (Ps lamS lamA : ℝ)
          (φS φA : (ouDomain ha).prod (ouDomain ha))
          (ψS ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ)
          (wuS wvS wuA wvA : ouDomain ha)
          (B_loc : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
          (E_far : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))
          (ψS_Ldot ψA_Ldot : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
          let a := (mZero K K' β ν).2.2.2.1
          WeakRowData K K' ν N₀ β hν1 hν2 ha Pr lamS φS ψS wuS wvS ∧ lamS < 0 ∧ |lamS| ≤ 1 ∧
          AmpRowData K K' ν N₀ β hν1 hν2 ha Pr lamA φA ψA wuA wvA ∧ 0 < lamA ∧ lamA ≤ 3 * Pr.μ ∧
          100 ≤ Ps ∧
          ‖B_loc‖ ≤ C_B * (a + 1) ^ 8 * Ps ∧
          ‖E_far‖ ≤ Ps ^ (-A) ∧
          (∀ w : Wave2.dom0Submodule ha,
            β • Wave2.physOpDomDeriv K K' ν ha β w =
              ((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • (-Wave2.dom0Dil ha w) +
              ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • ((Wave2.dom0Incl ha w).1, 0) +
              R10.burnSource ν Pr (B_loc (Wave2.dom0Incl ha w)) +
              E_far (Wave2.dom0Incl ha w)) ∧
          (∀ w : Wave2.dom0Submodule ha,
            ψS_Ldot (Wave2.dom0Incl ha w) = ψS (β • Wave2.physOpDomDeriv K K' ν ha β w)) ∧
          (∀ w : Wave2.dom0Submodule ha,
            ψA_Ldot (Wave2.dom0Incl ha w) = ψA (β • Wave2.physOpDomDeriv K K' ν ha β w)) ∧
          ‖ψS_Ldot‖ ≤ C_left * (a + 1) ^ k_left ∧
          ‖ψA_Ldot‖ ≤ C_left * (a + 1) ^ k_left ∧
          ‖DstarOp ha wuS‖ + ‖DstarOp ha wvS‖ + ‖ax2Op ha wuS‖ + ‖ax2Op ha wvS‖ ≤
            C_left * (a + 1) ^ k_left ∧
          ‖DstarOp ha wuA‖ + ‖DstarOp ha wvA‖ + ‖ax2Op ha wuA‖ + ‖ax2Op ha wvA‖ ≤
            C_left * (a + 1) ^ k_left ∧
          ‖ψS‖ ≤ C_left * (a + 1) ^ k_left ∧
          ‖ψA‖ ≤ C_left * (a + 1) ^ k_left := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨Cq, hCq, Kw, hKw0, KbS, kbS, β_W, hW⟩ := weak_row_burning_with_lamS hF hν1 hν2 hN₀
  obtain ⟨KN, hKN0, β_F0, hF0⟩ := amp_F0_family hF hν1 hν2 hN₀ (ε := 1) one_pos
  obtain ⟨KbA, kbA, β_bA, hbA⟩ := amp_burning_family (N₀ := N₀) hF hν1 hν2 3 KN
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, hE_cd, hR_cd, _, hFW_pt, hasm⟩ := hasm_all ν hνI
  obtain ⟨β_core, hcore⟩ := core_facts hF
  -- Uniform polynomial constants (matching `weak_adjoint_core` & `amp_adjoint_core` directly!)
  let C_B : ℝ := 10 ^ 9 * (1 + Cq)
  let KgS : ℝ := 10 ^ 6 * Kw + 4 * (12000 * (1 + Cq) * (1 + |KbS|))
  let kgS : ℕ := kbS + 24
  let KgA : ℝ := 10 ^ 6 * KN + 4 * (10 ^ 7 * (1 + Cq) * (1 + |KbA|))
  let kgA : ℕ := kbA + 25
  let N_c : ℝ := max (max (max 10 Kw) (max KN (max KgS KgA))) C_B
  have hNc10 : 10 ≤ N_c :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hNc0 : 0 ≤ N_c := by linarith only [hNc10]
  let k_N : ℕ := max (max 19 (max kgS kgA)) 8
  let k_bmax : ℕ := max kbS kbA
  let B_c : ℝ := 120 * (1 + |KbS|) + 10 ^ 5 * (1 + |KbA|)
  have hBc0 : 0 ≤ B_c := by positivity
  let C_left : ℝ := 3 * N_c ^ 2 + N_c * B_c + N_c + KgS + KgA + Kw + KN
  let k_left : ℕ := max (2 * k_N) (k_N + k_bmax + 6)
  -- Large-`a` thresholds (`800 ≤ a`, `Cq * Ps^{-90} ≤ 1`, `100 * (A * a + 26) ≤ Pstar a / 2`, `10^32 * a^3 / Pstar a ≤ 1/2`)
  obtain ⟨A_thr, hA_thr⟩ := eventually_atTop.mp (show ∀ᶠ a : ℝ in atTop,
      800 ≤ a ∧ Cq ≤ Real.exp (30 * a) ∧ 200 * (A * a + 26) ≤ Real.exp (a / 2) ∧
      2 * 10 ^ 32 * a ^ 3 ≤ Real.exp (a / 2) by
    have h1 : Tendsto (fun a : ℝ => Real.exp (30 * a)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 30))
    have h2 : Tendsto (fun a : ℝ => a * Real.exp (-(1 / 2 * a))) atTop (𝓝 0) := by
      simpa [pow_one] using poly_exp_decay (n := 1) (c := 1 / 2) (by norm_num)
    have h3 : Tendsto (fun a : ℝ => Real.exp (a / 2)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have h4 := (poly_exp_decay (n := 3) (c := 1 / 2) (by norm_num)).const_mul (2 * 10 ^ 32)
    have ha2 := (h2.const_mul (400 * A)).eventually (gt_mem_nhds (by rw [mul_zero]; exact one_pos))
    have ha4 := h4.eventually (gt_mem_nhds (by rw [mul_zero]; exact one_pos))
    filter_upwards [eventually_ge_atTop (800 : ℝ), h1.eventually (eventually_ge_atTop Cq),
      h3.eventually (eventually_ge_atTop 10400), ha2, ha4] with a ha8 hCq_e he104 c1 c4
    refine ⟨ha8, hCq_e, ?_, ?_⟩
    · have hA_le : 200 * A * a ≤ Real.exp (a / 2) / 2 := by
        have hmul := mul_le_mul_of_nonneg_right c1.le (Real.exp_pos (a / 2)).le
        have heq : 400 * A * (a * Real.exp (-(1 / 2 * a))) * Real.exp (a / 2) = 400 * A * a := by
          rw [show 400 * A * (a * Real.exp (-(1 / 2 * a))) * Real.exp (a / 2) =
            400 * A * a * (Real.exp (-(1 / 2 * a)) * Real.exp (a / 2)) by ring,
            ← Real.exp_add, show -(1 / 2 * a) + a / 2 = 0 by ring, Real.exp_zero, mul_one]
        linarith only [hmul, heq]
      linarith only [hA_le, he104]
    · have hmul := mul_le_mul_of_nonneg_right c4.le (Real.exp_pos (a / 2)).le
      have heq : 2 * 10 ^ 32 * (a ^ 3 * Real.exp (-(1 / 2 * a))) * Real.exp (a / 2) = 2 * 10 ^ 32 * a ^ 3 := by
        rw [show 2 * 10 ^ 32 * (a ^ 3 * Real.exp (-(1 / 2 * a))) * Real.exp (a / 2) =
          2 * 10 ^ 32 * a ^ 3 * (Real.exp (-(1 / 2 * a)) * Real.exp (a / 2)) by ring,
          ← Real.exp_add, show -(1 / 2 * a) + a / 2 = 0 by ring, Real.exp_zero, mul_one]
      linarith only [hmul, heq])
  let β_0 : ℝ := max (max β_W (max β_F0 β_bA)) (max (max (β_asm + 1) β_core) (Real.exp A_thr + 2))
  refine ⟨C_B, C_left, k_left, by positivity, by positivity, β_0, fun β hβ => ?_⟩
  have hβ_W : β_W ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβ)
  have hβ_F0 : β_F0 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hβ)
  have hβ_bA : β_bA ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hβ)
  have hβ_asm_lt : β_asm < β := by
    have := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hβ)
    linarith only [this]
  have hβ_core : β_core ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hβ)
  have hβ_exp : Real.exp A_thr + 2 ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβ)
  -- Unpack all upstream theorems at `β`
  obtain ⟨ha, Pr, lamS, φS, ψS, wuS, wvS, Ps, D_S, hψSn, hlamS_neg, hlamS_le1, hDir_raw, hIS, hBS⟩ := hW β hβ_W
  obtain ⟨_, P_A, lamA, φA, ψA, wuA, wvA, D_A_raw, hψAn, hratioA, hlamA_pos, -⟩ := hF0 β hβ_F0
  obtain ⟨-, hlogβ_le_a, -, -, -, -, hμpos, -, -⟩ := hcore β hβ_core ν hνI
  obtain ⟨_, _, _, _, _, _, ⟨_, hW_smooth⟩, _, hvel, _, _, _,
    ⟨ξm, hξm0, hmaxm, _, _, hP_rat_poly, _, hderiv_bd, _, _, h3c_ref, h3d_ref⟩, hER_eval⟩ :=
    hasm β hβ_asm_lt.le
  -- Transfer `D_A_raw` and burning bound to `Pr`
  have D_A := ampRowData_congr_profile D_A_raw D_S.hPE D_S.hPμ D_S.hPF
  have hEeq_PA : P_A.E = Pr.E := D_A_raw.hPE.trans D_S.hPE.symm
  have hlamA3 : |lamA| ≤ 3 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * famMu K K' ν β := by
    have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
    have hr : lamA / famMu K K' ν β ≤ 3 := by linarith only [(abs_le.mp hratioA).2, hνi]
    have hl : lamA ≤ 3 * famMu K K' ν β := (div_le_iff₀ hμpos).mp hr
    have hA21 : (1 : ℝ) ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 := one_le_pow₀ (by linarith only [ha])
    rw [abs_of_pos hlamA_pos]
    calc lamA ≤ 3 * famMu K K' ν β := hl
      _ = 3 * 1 * famMu K K' ν β := by ring
      _ ≤ 3 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * famMu K K' ν β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA21 (by norm_num)) hμpos.le
  obtain ⟨hIA_raw, hBA_raw⟩ := hbA β hβ_bA ha P_A lamA φA ψA wuA wvA D_A_raw hψAn hlamA3
  have hIA : IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * Pr.E x *
      (-(ouRep ha (wuA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
        ν⁻¹ * (ouRep ha (wvA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2) (Ioi 0) := by
    rwa [← hEeq_PA]
  have hBA : ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * Pr.E x *
      (-(ouRep ha (wuA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
        ν⁻¹ * (ouRep ha (wvA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2 ≤
      KbA * ((mZero K K' β ν).2.2.2.1 + 1) ^ kbA * Pr.μ ^ 2 := by
    have hμ_eq : Pr.μ = famMu K K' ν β := D_S.hPμ
    rw [← hEeq_PA, hμ_eq]; exact hBA_raw
  -- Adjoint graph bounds on BOTH rows directly via `weak_adjoint_core` and `amp_adjoint_core`
  have hDir : DirectHyp (mZero K K' β ν).2.2.2.1 ν Pr.μ Ps innerC0 Cq Pr.E Pr.F
      (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) := by
    have hFeq : Pr.F = fun x => profE K K' β ν (mZero K K' β ν) x *
        asmF K K' β ν (mZero K K' β ν) (max x 0) := funext D_S.hPF
    rw [D_S.hPE, D_S.hPμ, hFeq]; exact hDir_raw
  have hadj_S_bd : ‖DstarOp ha wuS‖ + ‖DstarOp ha wvS‖ + ‖ax2Op ha wuS‖ + ‖ax2Op ha wvS‖ ≤
      KgS * ((mZero K K' β ν).2.2.2.1 + 1) ^ kgS :=
    weak_adjoint_core ha hν1 hν2 Pr ψS wuS wvS lamS D_S.hψe D_S.hrep D_S.hwu D_S.hwv
      hDir_raw hCq.le D_S.hPE (fun x hx => by rw [D_S.hPF x, max_eq_left hx.le]) D_S.hPμ
      D_S.hlam hψSn hIS hBS
  have hadj_A_bd : ‖DstarOp ha wuA‖ + ‖DstarOp ha wvA‖ + ‖ax2Op ha wuA‖ + ‖ax2Op ha wvA‖ ≤
      KgA * ((mZero K K' β ν).2.2.2.1 + 1) ^ kgA :=
    amp_adjoint_core ha hν1 hν2 Pr ψA wuA wvA lamA D_A.hψe D_A.hrep D_A.hwu D_A.hwv
      hDir_raw hCq.le D_A.hPE (fun x hx => by rw [D_A.hPF x, max_eq_left hx.le]) D_A.hPμ
      D_A.hlam hψAn hIA (by rwa [hEeq_PA] at hBA_raw)
  -- Large-`a` thresholds and scale bounds
  have hβ_pos : 0 < β := by linarith only [Real.exp_pos A_thr, hβ_exp]
  have ha_ge : A_thr ≤ (mZero K K' β ν).2.2.2.1 :=
    ((Real.le_log_iff_exp_le hβ_pos).mpr (by linarith only [hβ_exp])).trans hlogβ_le_a
  obtain ⟨ha800, hCq_exp, h200_exp, h32_exp⟩ := hA_thr _ ha_ge
  have hT1 : (1 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 + 1 := by linarith only [ha800]
  have hT0 : 0 < (mZero K K' β ν).2.2.2.1 + 1 := by linarith only [ha800]
  have hPs_big : 160801 ≤ Ps := P_large hDir.ha hDir.hPa.1
  have hPs0 : 0 < Ps := by linarith only [hPs_big]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs_big]
  have hPstar_lo : Real.exp ((mZero K K' β ν).2.2.2.1 / 2) ≤ Pstar (mZero K K' β ν).2.2.2.1 := by
    have h1 := (Pstar_bounds (by linarith only [ha800] : 1 ≤ (mZero K K' β ν).2.2.2.1)).1
    have hsq : 1 ≤ Real.sqrt (mZero K K' β ν).2.2.2.1 := Real.one_le_sqrt.mpr (by linarith only [ha800])
    nlinarith only [h1, hsq, Real.exp_pos ((mZero K K' β ν).2.2.2.1 / 2)]
  have hPstar_pos : 0 < Pstar (mZero K K' β ν).2.2.2.1 := Pstar_pos ha
  set P_an : ℝ := Real.sqrt (2 * Real.exp (ProfileC1.refW K K' ν β ξm) / ν)
  have hPE_ref : ∀ x ≥ 0, Pr.E x = ProfileC1.refE K K' ν β x := fun x hx => by
    rw [D_S.hPE]; unfold profE ProfileC1.refE ProfileC1.refW; rw [max_eq_left hx]
  have hPf_ref : ∀ x ≥ 0, asmF K K' β ν (mZero K K' β ν) x = ProfileC1.refF K K' ν β x := fun _ _ => rfl
  have hPan_le_Ps : P_an ≤ Ps := by
    have h1 : Real.exp (ProfileC1.refW K K' ν β ξm) ≤ ν * Ps ^ 2 / 2 := by
      have := (hDir.hE ξm hξm0).2; rwa [hPE_ref ξm hξm0] at this
    have hsq : P_an ^ 2 ≤ Ps ^ 2 := by
      rw [Real.sq_sqrt (by positivity), div_le_iff₀ hν0]; linarith only [h1]
    exact le_of_pow_le_pow_left₀ two_ne_zero hPs0.le hsq
  have hPan_lo : Pstar (mZero K K' β ν).2.2.2.1 / 2 ≤ P_an := by
    have hrat : 10 ^ 32 * (mZero K K' β ν).2.2.2.1 ^ 3 / Pstar (mZero K K' β ν).2.2.2.1 ≤ 1 / 2 := by
      rw [div_le_iff₀ hPstar_pos]; linarith only [h32_exp, hPstar_lo]
    have h1 := (abs_le.mp (hP_rat_poly.trans hrat)).1
    change -(1 / 2 : ℝ) ≤ P_an / Pstar (mZero K K' β ν).2.2.2.1 - 1 at h1
    have h2 : (1 / 2 : ℝ) ≤ P_an / Pstar (mZero K K' β ν).2.2.2.1 := by linarith only [h1]
    have h3 := (le_div_iff₀ hPstar_pos).mp h2
    linarith only [h3]
  have hP_far : 100 * (A * (mZero K K' β ν).2.2.2.1 + 26) ≤ P_an := by
    linarith only [h200_exp, hPstar_lo, hPan_lo]
  have hP100 : 100 ≤ P_an := by
    have : 0 < A * (mZero K K' β ν).2.2.2.1 := mul_pos hA0 ha
    linarith only [hP_far, this]
  have hCq_cold : Cq * Ps ^ (-90 : ℝ) ≤ 1 := by
    have hPs90 : Ps ^ (-90 : ℝ) ≤ Real.exp (-(30 * (mZero K K' β ν).2.2.2.1)) := by
      have h1 : Ps ^ (-90 : ℝ) ≤ (Real.exp ((mZero K K' β ν).2.2.2.1 / 3)) ^ (-90 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hDir.hPa.1 (by norm_num)
      rw [← Real.exp_mul, show (mZero K K' β ν).2.2.2.1 / 3 * (-90 : ℝ) =
        -(30 * (mZero K K' β ν).2.2.2.1) by ring] at h1
      exact h1
    have h2 := mul_le_mul hCq_exp hPs90 (Real.rpow_nonneg hPs0.le _) (Real.exp_pos _).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    exact h2
  have hE_max : ∀ x ≥ 0, Pr.E x ≤ ν * P_an ^ 2 / 2 := fun x hx => by
    rw [hPE_ref x hx, Real.sq_sqrt (by positivity)]
    have h1 : ProfileC1.refE K K' ν β x ≤ Real.exp (ProfileC1.refW K K' ν β ξm) :=
      Real.exp_le_exp.mpr (hmaxm x hx)
    have h2 : ν * (2 * Real.exp (ProfileC1.refW K K' ν β ξm) / ν) / 2 =
        Real.exp (ProfileC1.refW K K' ν β ξm) := by field_simp [hν0.ne']
    linarith only [h1, h2]
  have hnhds_asm : Ici β_asm ∈ 𝓝 β := Filter.mem_of_superset (Ioi_mem_nhds hβ_asm_lt) Ioi_subset_Ici_self
  -- Step 1: Build `B_loc` and `E_far` via `left_deriv_split_at`
  obtain ⟨B_loc, E_far, hB_norm, hE_norm, hsplit⟩ := left_deriv_split_at
    (P := P_an) (A := A) (β₁ := β_asm) Pr ha ha800 hν1 hν2 hDir hCq.le hP100 hPan_le_Ps hA0 hβ_asm_lt
    hE_cd hR_cd
    (fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).1)
    (fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).2)
    (fun ξ hξ => ((hFW_pt ξ hξ).2.contDiffAt hnhds_asm).differentiableAt one_ne_zero)
    hPE_ref hPf_ref hW_smooth.continuousOn hE_max hCq_cold hP_far
    (fun x hx => (hderiv_bd x hx).1) (fun x hx => (hderiv_bd x hx).2)
    h3c_ref (fun x hx => by rw [hPE_ref x (by linarith only [hx])]; exact h3d_ref x hx)
  -- Step 2: Apply `left_action_ext_at` to BOTH `ψS` and `ψA`!
  obtain ⟨hPs_Pstar, hμ0, hPs_μ, hμ_le⟩ := hDir.scale_facts
  have hμ_le1 : Pr.μ ≤ 1 := by
    have h1 := hDir.hμ.2
    have hνi : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith only [hν2]
    have hP_le : Ps ^ (-(1 / ν)) ≤ Ps ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith only [hνi])
    rw [Real.rpow_neg_one] at hP_le
    have h105 : 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 ≤ Ps := by
      have h14 := Real.pow_div_factorial_le_exp ((mZero K K' β ν).2.2.2.1 / 3) (by linarith only [ha800]) 14
      have hf14 : (Nat.factorial 14 : ℝ) = 87178291200 := by norm_num [Nat.factorial]
      rw [hf14] at h14
      have h8 := pow_le_pow_left₀ (by norm_num) (show (266 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 / 3 by linarith only [ha800]) 8
      have ha6 : (266 : ℝ) ^ 8 * ((mZero K K' β ν).2.2.2.1 / 3) ^ 6 ≤ ((mZero K K' β ν).2.2.2.1 / 3) ^ 14 := by
        rw [show ((mZero K K' β ν).2.2.2.1 / 3) ^ 14 = ((mZero K K' β ν).2.2.2.1 / 3) ^ 8 *
          ((mZero K K' β ν).2.2.2.1 / 3) ^ 6 by ring]
        exact mul_le_mul_of_nonneg_right h8 (pow_nonneg (by linarith only [ha800]) 6)
      have hnum : (10 : ℝ) ^ 5 ≤ (266 : ℝ) ^ 8 / (3 ^ 6 * 87178291200) := by norm_num
      have h3 := mul_le_mul_of_nonneg_right hnum (pow_nonneg ha.le 6)
      have he : (266 : ℝ) ^ 8 / (3 ^ 6 * 87178291200) * (mZero K K' β ν).2.2.2.1 ^ 6 =
          (266 : ℝ) ^ 8 * ((mZero K K' β ν).2.2.2.1 / 3) ^ 6 / 87178291200 := by ring
      rw [he] at h3
      have hdiv := div_le_div_of_nonneg_right ha6 (by norm_num : (0 : ℝ) ≤ 87178291200)
      exact (h3.trans (hdiv.trans h14)).trans hDir.hPa.1
    calc Pr.μ ≤ 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * Ps ^ (-(1 / ν)) := h1
      _ ≤ 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * Ps⁻¹ :=
          mul_le_mul_of_nonneg_left hP_le (by positivity)
      _ ≤ Ps * Ps⁻¹ := mul_le_mul_of_nonneg_right h105 (inv_nonneg.mpr hPs0.le)
      _ = 1 := mul_inv_cancel₀ hPs0.ne'
  let N_val : ℝ := N_c * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_N
  have hNval0 : 0 ≤ N_val := mul_nonneg hNc0 (pow_nonneg hT0.le _)
  have hNc_le : 10 ≤ N_val := by
    have hp : (1 : ℝ) ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ k_N := one_le_pow₀ hT1
    calc (10 : ℝ) ≤ N_c := hNc10
      _ = N_c * 1 := (mul_one _).symm
      _ ≤ N_c * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_N := mul_le_mul_of_nonneg_left hp hNc0
  have had_N : |β * deriv (ProfileC1.refA K K' ν) β| ≤ N_val :=
    (abs_le.mpr ⟨by linarith only [hvel.1], hvel.2.1⟩).trans (by linarith only [hNc_le])
  have hμd_N : |β * deriv (ProfileC1.refMu K K' ν) β| ≤ N_val * Pr.μ := by
    rw [D_S.hPμ]
    exact hvel.2.2.1.trans (mul_le_mul_of_nonneg_right (by linarith only [hNc_le]) hμpos.le)
  have hBn_NP : 10 ^ 9 * (1 + Cq) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 8 * Ps ≤ N_val * Ps := by
    have h1 : C_B ≤ N_c := le_max_right _ _
    have h2 : ((mZero K K' β ν).2.2.2.1 + 1) ^ 8 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ k_N :=
      pow_le_pow_right₀ hT1 (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (pow_nonneg hT0.le _) hNc0) hPs0.le
  have hPA_le1 : Ps ^ (-A) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by linarith only [hA0])
  -- Weak row `ψS_Ldot`
  set BS : ℝ := (1 + |KbS|) * ((mZero K K' β ν).2.2.2.1 + 1) ^ kbS / Pstar (mZero K K' β ν).2.2.2.1
  have hBS0 : 0 ≤ BS := by positivity
  have hBS_sq : ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * Pr.E x *
      (-(ouRep ha (wuS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
        ν⁻¹ * (ouRep ha (wvS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2 ≤ BS ^ 2 := by
    refine hBS.trans ?_
    simp only [BS, div_pow]
    exact div_le_div_of_nonneg_right (burn_sq_le (one_le_pow₀ hT1)) (sq_nonneg _)
  have hDS_N : KgS * ((mZero K K' β ν).2.2.2.1 + 1) ^ kgS ≤ N_val := by
    have h1 : KgS ≤ N_c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_left _ _))
    have h2 : ((mZero K K' β ν).2.2.2.1 + 1) ^ kgS ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ k_N :=
      pow_le_pow_right₀ hT1 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
    exact mul_le_mul h1 h2 (pow_nonneg hT0.le _) hNc0
  have hψS_N : Kw * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 ≤ N_val := by
    have h1 : Kw ≤ N_c := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have h2 : ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ k_N :=
      pow_le_pow_right₀ hT1 (by simp only [k_N]; omega)
    exact mul_le_mul h1 h2 (pow_nonneg hT0.le _) hNc0
  obtain ⟨ψS_Ldot, hψS_ext, hψS_bd⟩ := left_action_ext_at (B := BS)
    (M_D := KgS * ((mZero K K' β ν).2.2.2.1 + 1) ^ kgS)
    (M_ψ := Kw * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18)
    (B_n := 10 ^ 9 * (1 + Cq) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 8 * Ps)
    (E_n := Ps ^ (-A)) (N := N_val) (μ := Pr.μ) (P := Ps) (PA := 1)
    ha hν0 hBS0 (by positivity) (by positivity) Pr B_loc E_far hsplit ψS wuS wvS
    D_S.hrep D_S.hwu D_S.hwv hIS hBS_sq
    (by linarith only [hadj_S_bd, norm_nonneg (ax2Op ha wuS), norm_nonneg (ax2Op ha wvS)])
    hψSn hB_norm hE_norm had_N hμd_N hDS_N hψS_N hBn_NP hPA_le1
  -- Amplitude row `ψA_Ldot`
  set BA : ℝ := (1 + |KbA|) * ((mZero K K' β ν).2.2.2.1 + 1) ^ kbA * Pr.μ
  have hBA0 : 0 ≤ BA := by positivity
  have hBA_sq : ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * Pr.E x *
      (-(ouRep ha (wuA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
        ν⁻¹ * (ouRep ha (wvA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2 ≤ BA ^ 2 := by
    refine hBA.trans ?_
    have heq : BA ^ 2 = ((1 + |KbA|) * ((mZero K K' β ν).2.2.2.1 + 1) ^ kbA) ^ 2 * Pr.μ ^ 2 := by
      simp only [BA]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (burn_sq_le (one_le_pow₀ hT1)) (sq_nonneg _)
  have hDA_N : KgA * ((mZero K K' β ν).2.2.2.1 + 1) ^ kgA ≤ N_val := by
    have h1 : KgA ≤ N_c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_left _ _))
    have h2 : ((mZero K K' β ν).2.2.2.1 + 1) ^ kgA ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ k_N :=
      pow_le_pow_right₀ hT1 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
    exact mul_le_mul h1 h2 (pow_nonneg hT0.le _) hNc0
  have hψA_N : KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 ≤ N_val := by
    have h1 : KN ≤ N_c := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have h2 : ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ k_N :=
      pow_le_pow_right₀ hT1 (le_trans (le_max_left _ _) (le_max_left _ _))
    exact mul_le_mul h1 h2 (pow_nonneg hT0.le _) hNc0
  obtain ⟨ψA_Ldot, hψA_ext, hψA_bd⟩ := left_action_ext_at (B := BA)
    (M_D := KgA * ((mZero K K' β ν).2.2.2.1 + 1) ^ kgA)
    (M_ψ := KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19)
    (B_n := 10 ^ 9 * (1 + Cq) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 8 * Ps)
    (E_n := Ps ^ (-A)) (N := N_val) (μ := Pr.μ) (P := Ps) (PA := 1)
    ha hν0 hBA0 (by positivity) (by positivity) Pr B_loc E_far hsplit ψA wuA wvA
    D_A.hrep D_A.hwu D_A.hwv hIA hBA_sq
    (by linarith only [hadj_A_bd, norm_nonneg (ax2Op ha wuA), norm_nonneg (ax2Op ha wvA)])
    hψAn hB_norm hE_norm had_N hμd_N hDA_N hψA_N hBn_NP hPA_le1
  -- Collapse polynomial bounds into `C_left * (a + 1)^k_left`
  have hPs_BS : Ps * BS ≤ B_c * ((mZero K K' β ν).2.2.2.1 + 1) ^ (k_bmax + 6) := by
    have hq : Ps / Pstar (mZero K K' β ν).2.2.2.1 ≤ 120 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 := by
      rw [div_le_iff₀ hPstar_pos]
      have ha2 : (mZero K K' β ν).2.2.2.1 ^ 2 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 :=
        pow_le_pow_left₀ ha.le (by linarith only) 2
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 (by norm_num : (0 : ℝ) ≤ 120)) hPstar_pos.le
      linarith only [hPs_Pstar, this]
    have hp : ((mZero K K' β ν).2.2.2.1 + 1) ^ (2 + kbS) ≤
        ((mZero K K' β ν).2.2.2.1 + 1) ^ (k_bmax + 6) :=
      pow_le_pow_right₀ hT1 (by simp only [k_bmax]; omega)
    have hc : 120 * (1 + |KbS|) ≤ B_c := by simp only [B_c]; linarith only [abs_nonneg KbA]
    calc Ps * BS = Ps / Pstar (mZero K K' β ν).2.2.2.1 *
          ((1 + |KbS|) * ((mZero K K' β ν).2.2.2.1 + 1) ^ kbS) := by simp only [BS]; ring
      _ ≤ (120 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2) *
          ((1 + |KbS|) * ((mZero K K' β ν).2.2.2.1 + 1) ^ kbS) :=
          mul_le_mul_of_nonneg_right hq (by positivity)
      _ = 120 * (1 + |KbS|) * ((mZero K K' β ν).2.2.2.1 + 1) ^ (2 + kbS) := by rw [pow_add]; ring
      _ ≤ B_c * ((mZero K K' β ν).2.2.2.1 + 1) ^ (k_bmax + 6) :=
          mul_le_mul hc hp (pow_nonneg hT0.le _) hBc0
  have hPs_BA : Ps * BA ≤ B_c * ((mZero K K' β ν).2.2.2.1 + 1) ^ (k_bmax + 6) := by
    have hq : Ps * Pr.μ ≤ 10 ^ 5 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 := by
      have ha6 : (mZero K K' β ν).2.2.2.1 ^ 6 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 :=
        pow_le_pow_left₀ ha.le (by linarith only) 6
      linarith only [hPs_μ, mul_le_mul_of_nonneg_left ha6 (by norm_num : (0 : ℝ) ≤ 10 ^ 5)]
    have hp : ((mZero K K' β ν).2.2.2.1 + 1) ^ (6 + kbA) ≤
        ((mZero K K' β ν).2.2.2.1 + 1) ^ (k_bmax + 6) :=
      pow_le_pow_right₀ hT1 (by simp only [k_bmax]; omega)
    have hc : 10 ^ 5 * (1 + |KbA|) ≤ B_c := by simp only [B_c]; linarith only [abs_nonneg KbS]
    calc Ps * BA = (Ps * Pr.μ) * ((1 + |KbA|) * ((mZero K K' β ν).2.2.2.1 + 1) ^ kbA) := by
          simp only [BA]; ring
      _ ≤ (10 ^ 5 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6) *
          ((1 + |KbA|) * ((mZero K K' β ν).2.2.2.1 + 1) ^ kbA) :=
          mul_le_mul_of_nonneg_right hq (by positivity)
      _ = 10 ^ 5 * (1 + |KbA|) * ((mZero K K' β ν).2.2.2.1 + 1) ^ (6 + kbA) := by rw [pow_add]; ring
      _ ≤ B_c * ((mZero K K' β ν).2.2.2.1 + 1) ^ (k_bmax + 6) :=
          mul_le_mul hc hp (pow_nonneg hT0.le _) hBc0
  have hcollapse : ∀ {B : ℝ}, Ps * B ≤ B_c * ((mZero K K' β ν).2.2.2.1 + 1) ^ (k_bmax + 6) →
      N_val ^ 2 + N_val ^ 2 * Pr.μ + N_val * Ps * B + N_val * 1 ≤
        C_left * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_left := fun {B} hPB => by
    have h1 : N_val ^ 2 ≤ N_c ^ 2 * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_left := by
      have hp : ((mZero K K' β ν).2.2.2.1 + 1) ^ (2 * k_N) ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ k_left :=
        pow_le_pow_right₀ hT1 (le_max_left _ _)
      calc N_val ^ 2 = N_c ^ 2 * ((mZero K K' β ν).2.2.2.1 + 1) ^ (2 * k_N) := by
            simp only [N_val, mul_pow, ← pow_mul, mul_comm k_N 2]
        _ ≤ N_c ^ 2 * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_left :=
            mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    have h2 : N_val ^ 2 * Pr.μ ≤ N_c ^ 2 * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_left :=
      (mul_le_of_le_one_right (sq_nonneg _) hμ_le1).trans h1
    have h3 : N_val * Ps * B ≤ N_c * B_c * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_left := by
      have hp : ((mZero K K' β ν).2.2.2.1 + 1) ^ (k_N + (k_bmax + 6)) ≤
          ((mZero K K' β ν).2.2.2.1 + 1) ^ k_left :=
        pow_le_pow_right₀ hT1 (by simp only [k_left]; omega)
      calc N_val * Ps * B = N_val * (Ps * B) := mul_assoc _ _ _
        _ ≤ N_val * (B_c * ((mZero K K' β ν).2.2.2.1 + 1) ^ (k_bmax + 6)) :=
            mul_le_mul_of_nonneg_left hPB hNval0
        _ = N_c * B_c * ((mZero K K' β ν).2.2.2.1 + 1) ^ (k_N + (k_bmax + 6)) := by
            simp only [N_val, pow_add]; ring
        _ ≤ N_c * B_c * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_left :=
            mul_le_mul_of_nonneg_left hp (mul_nonneg hNc0 hBc0)
    have h4 : N_val * 1 ≤ N_c * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_left := by
      rw [mul_one]
      have hp : ((mZero K K' β ν).2.2.2.1 + 1) ^ k_N ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ k_left :=
        pow_le_pow_right₀ hT1 (by simp only [k_left]; omega)
      exact mul_le_mul_of_nonneg_left hp hNc0
    have hpos : 0 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ k_left := pow_nonneg hT0.le _
    have hsum : (2 * N_c ^ 2 + N_c * B_c + N_c) ≤ C_left := by
      simp only [C_left]
      have : 0 ≤ KgS := by positivity
      have : 0 ≤ KgA := by positivity
      linarith only [sq_nonneg N_c, ‹0 ≤ KgS›, ‹0 ≤ KgA›, hKw0, hKN0]
    have hmul := mul_le_mul_of_nonneg_right hsum hpos
    linarith only [h1, h2, h3, h4, hmul]
  have hKgS_le : KgS * ((mZero K K' β ν).2.2.2.1 + 1) ^ kgS ≤
      C_left * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_left := by
    have h1 : KgS ≤ C_left := by
      simp only [C_left]
      have : 0 ≤ KgA := by positivity
      linarith only [sq_nonneg N_c, mul_nonneg hNc0 hBc0, hNc0, this, hKw0, hKN0]
    have h2 : ((mZero K K' β ν).2.2.2.1 + 1) ^ kgS ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ k_left :=
      pow_le_pow_right₀ hT1 (by simp only [k_left, k_N]; omega)
    exact mul_le_mul h1 h2 (pow_nonneg hT0.le _) (by positivity)
  have hKgA_le : KgA * ((mZero K K' β ν).2.2.2.1 + 1) ^ kgA ≤
      C_left * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_left := by
    have h1 : KgA ≤ C_left := by
      simp only [C_left]
      have : 0 ≤ KgS := by positivity
      linarith only [sq_nonneg N_c, mul_nonneg hNc0 hBc0, hNc0, this, hKw0, hKN0]
    have h2 : ((mZero K K' β ν).2.2.2.1 + 1) ^ kgA ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ k_left :=
      pow_le_pow_right₀ hT1 (by simp only [k_left, k_N]; omega)
    exact mul_le_mul h1 h2 (pow_nonneg hT0.le _) (by positivity)
  have hKw_le : Kw * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 ≤
      C_left * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_left := by
    have h1 : Kw ≤ C_left := by
      simp only [C_left]
      have : 0 ≤ KgS := by positivity
      have : 0 ≤ KgA := by positivity
      linarith only [sq_nonneg N_c, mul_nonneg hNc0 hBc0, hNc0, ‹0 ≤ KgS›, ‹0 ≤ KgA›, hKN0]
    have h2 : ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ k_left :=
      pow_le_pow_right₀ hT1 (by simp only [k_left, k_N]; omega)
    exact mul_le_mul h1 h2 (pow_nonneg hT0.le _) (by positivity)
  have hKN_le : KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 ≤
      C_left * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_left := by
    have h1 : KN ≤ C_left := by
      simp only [C_left]
      have : 0 ≤ KgS := by positivity
      have : 0 ≤ KgA := by positivity
      linarith only [sq_nonneg N_c, mul_nonneg hNc0 hBc0, hNc0, ‹0 ≤ KgS›, ‹0 ≤ KgA›, hKw0]
    have h2 : ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ k_left :=
      pow_le_pow_right₀ hT1 (by simp only [k_left, k_N]; omega)
    exact mul_le_mul h1 h2 (pow_nonneg hT0.le _) (by positivity)
  have hlamA_3μ : lamA ≤ 3 * Pr.μ := by
    have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
    have hr : lamA / famMu K K' ν β ≤ 3 := by linarith only [(abs_le.mp hratioA).2, hνi]
    have hl : lamA ≤ 3 * famMu K K' ν β := (div_le_iff₀ hμpos).mp hr
    rw [D_S.hPμ]; exact hl
  exact ⟨ha, Pr, Ps, lamS, lamA, φS, φA, ψS, ψA, wuS, wvS, wuA, wvA, B_loc, E_far, ψS_Ldot, ψA_Ldot,
    D_S, hlamS_neg, hlamS_le1, D_A, hlamA_pos, hlamA_3μ, by linarith only [hPs_big], hB_norm, hE_norm, hsplit,
    hψS_ext, hψA_ext, hψS_bd.trans (hcollapse hPs_BS), hψA_bd.trans (hcollapse hPs_BA),
    hadj_S_bd.trans hKgS_le, hadj_A_bd.trans hKgA_le, hψSn.trans hKw_le, hψAn.trans hKN_le⟩

end LeftActionHelpers

end ThermoBlowup.CentralSp
