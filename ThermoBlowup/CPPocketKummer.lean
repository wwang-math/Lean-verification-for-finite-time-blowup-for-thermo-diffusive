/-
Copyright (c) 2026. All rights reserved.

# The cold Kummer data at the cut on the pocket annulus (Lemma `centralprojv4:fuelcolumn`)

On the pocket annulus `N₀ ≤ |b|ℰ_a ≤ a²/(1 - ν)` (`ℰ_a = G(a/2)`), with `0 ≤ μ`, `μℰ_a ≤ 4`, the
shifted Kummer parameter `b' = (2ab - μ)/(2a)` of the cold fuel continuation is small,
`16|b'|W(b', s) ≤ 1`, while `B_c = |b'|G(s) ≥ 4` at every cut level
`a/(2ν) - 2/a ≤ s ≤ a/(2ν)`: `G(s)/G(a/2) ≥ (√π/4)e^{s - a/2}/√s` grows like `e^{a(1/ν - 1)/2}`
(equation `centralprojv4:coldshape`, `B_c → ∞`). Also `|2ab - μ| ≤ 1`, which fixes the Grönwall
rate of the cold continuation, and `8(|2ab| + μ) ≤ a²` for the hot weight (`pocket_cut_kummer`).
-/
import ThermoBlowup.PocketAsymp
import ThermoBlowup.CPCold
import ThermoBlowup.RedFamily

open MeasureTheory Set Filter Topology Real

namespace ThermoBlowup

lemma kumW_le_poly {b : ℂ} {s : ℝ} (hs : 0 ≤ s) :
    kumW b s ≤ (4 * s + 2) * Real.exp (‖b‖ * (4 * s + 2)) := by
  unfold kumW
  have h1 : harmR (⌈4 * s⌉₊ + 1) ≤ 4 * s + 2 := by
    refine (harmR_le_nat _).trans ?_
    push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * s by linarith)
    linarith
  have h0 : 0 ≤ harmR (⌈4 * s⌉₊ + 1) := harmR_nonneg _
  exact mul_le_mul h1 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))
    (Real.exp_pos _).le (by linarith)

set_option maxHeartbeats 2000000 in
/-- **The cold Kummer data at the cut on the pocket annulus.** -/
theorem pocket_cut_kummer {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : 4 ≤ N₀) :
    ∃ A : ℝ, 400 ≤ A ∧ ∀ a, A ≤ a → ∀ μ : ℝ, 0 ≤ μ → μ * kumG (a / 2) ≤ 4 → ∀ b : ℂ,
      N₀ ≤ ‖b‖ * kumG (a / 2) → ‖b‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν) →
      ∀ s : ℝ, a / (2 * ν) - 2 / a ≤ s → s ≤ a / (2 * ν) →
      ‖2 * (a : ℂ) * b - μ‖ ≤ 1 ∧
      ‖(2 * (a : ℂ) * b - μ) / (2 * a)‖ ≤ 1 / 4 ∧
      16 * ‖(2 * (a : ℂ) * b - μ) / (2 * a)‖ * kumW ((2 * (a : ℂ) * b - μ) / (2 * a)) s ≤ 1 ∧
      4 ≤ ‖(2 * (a : ℂ) * b - μ) / (2 * a)‖ * kumG s ∧
      12 ≤ s ∧ 2 * (7 * (672 * Real.exp 6 + 12) + 12) ≤ s ^ 3 ∧
      8 * (‖2 * (a : ℂ) * b‖ + μ) ≤ a ^ 2 := by
  have hν0 : 0 < ν := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hκ : 0 < 1 / ν - 1 := by
    have : 1 < 1 / ν := by rw [lt_div_iff₀ hν0]; linarith
    linarith
  -- the thresholds
  obtain ⟨L₁, hL₁⟩ := eventually_pow_le_exp_half 4 (c := 8 * Real.exp 3 * 6 * (2 / (1 - ν) + 4) + 1)
    (by positivity)
  obtain ⟨L₂, hL₂⟩ := eventually_pow_le_exp_half 4 (c := 2 / (1 - ν) + 4 + 1) (by positivity)
  obtain ⟨L₃, hL₃⟩ := eventually_pow_le_exp_half 1
    (c := 16 * Real.exp 1 / (3 * Real.sqrt π * (1 / ν - 1)) + 1) (by positivity)
  refine ⟨max (max 400 (2 * kumK0)) (max (max L₁ L₂) (L₃ / (1 / ν - 1))),
    le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro a ha μ hμ0 hμE b hb1 hb2 s hs1 hs2
  have ha400 : 400 ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have haK : 2 * kumK0 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have haL₁ : L₁ ≤ a := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_right _ _)) ha
  have haL₂ : L₂ ≤ a := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _)) ha
  have haL₃ : L₃ ≤ a * (1 / ν - 1) := by
    have h := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha
    rwa [div_le_iff₀ hκ] at h
  have ha0 : 0 < a := by linarith
  set ℰ := kumG (a / 2) with hℰd
  obtain ⟨hEl, -, -⟩ := kumG_half_vs_Pstar (by linarith) haK
  -- `ℰ ≥ e^{a/2}/a`
  have hsq : 1 ≤ Real.sqrt (2 * π * a) / 2 := by
    rw [le_div_iff₀ (by norm_num), one_mul]
    have hp := Real.pi_gt_three
    have h4 : (4 : ℝ) ≤ 2 * π * a := by nlinarith
    have h44 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have := Real.sqrt_le_sqrt h4
    rw [h44] at this
    exact this
  have hea : Real.exp (a / 2) ≤ ℰ * a := by
    have h := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (a / 2)).le
    rw [one_mul] at h
    calc Real.exp (a / 2) ≤ Real.sqrt (2 * π * a) / 2 * Real.exp (a / 2) := h
      _ = Real.sqrt (2 * π * a) * Real.exp (a / 2) / 2 := by ring
      _ ≤ ℰ * a := hEl
  have hℰ0 : 0 < ℰ := by
    have := Real.exp_pos (a / 2)
    by_contra hneg; push_neg at hneg
    nlinarith
  have hℰu : ℰ ≤ 2 * Real.exp (a / 2) := KummerFrame.kumG_le_two_exp (by linarith)
  -- `|b|`, `μ`
  have hbu : ‖b‖ ≤ a ^ 2 / (1 - ν) / ℰ := by rw [le_div_iff₀ hℰ0]; exact hb2
  have hbl : N₀ / ℰ ≤ ‖b‖ := by rw [div_le_iff₀ hℰ0]; exact hb1
  have hμu : μ ≤ 4 / ℰ := by rw [le_div_iff₀ hℰ0]; exact hμE
  have h2ab : ‖2 * (a : ℂ) * b‖ = 2 * a * ‖b‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; norm_num
  have hnum : ‖2 * (a : ℂ) * b - μ‖ ≤ (2 * a ^ 3 / (1 - ν) + 4) / ℰ := by
    refine (norm_sub_le _ _).trans ?_
    rw [h2ab, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
    have : 2 * a * ‖b‖ ≤ 2 * a * (a ^ 2 / (1 - ν) / ℰ) := mul_le_mul_of_nonneg_left hbu (by positivity)
    have e : 2 * a * (a ^ 2 / (1 - ν) / ℰ) + 4 / ℰ = (2 * a ^ 3 / (1 - ν) + 4) / ℰ := by
      field_simp
      try ring
    linarith
  -- `(2a³/(1-ν) + 4)a ≤ e^{a/2}`
  have ha4 : a ≤ a ^ 4 := by
    have h1a : (1 : ℝ) ≤ a := by linarith
    have := pow_le_pow_right₀ h1a (show 1 ≤ 4 by norm_num)
    simpa using this
  have hpoly2 : (2 * a ^ 3 / (1 - ν) + 4) * a ≤ Real.exp (a / 2) := by
    have h := hL₂ a haL₂
    have h1 : 2 * a ^ 3 / (1 - ν) * a = 2 / (1 - ν) * a ^ 4 := by ring
    have h2 : 4 * a ≤ 4 * a ^ 4 := by linarith
    have h3 : 0 ≤ a ^ 4 := by positivity
    have e : (2 * a ^ 3 / (1 - ν) + 4) * a = 2 * a ^ 3 / (1 - ν) * a + 4 * a := by ring
    rw [e, h1]
    nlinarith
  have hnum1 : ‖2 * (a : ℂ) * b - μ‖ ≤ 1 := by
    refine hnum.trans ?_
    rw [div_le_one hℰ0]
    have h1 : (2 * a ^ 3 / (1 - ν) + 4) * a ≤ ℰ * a := hpoly2.trans hea
    exact le_of_mul_le_mul_right h1 ha0
  have hb' : ‖(2 * (a : ℂ) * b - μ) / (2 * a)‖ = ‖2 * (a : ℂ) * b - μ‖ / (2 * a) := by
    rw [norm_div, show ((2 : ℂ) * a) = ((2 * a : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hb'u : ‖(2 * (a : ℂ) * b - μ) / (2 * a)‖ ≤ 1 / (2 * a) := by
    rw [hb']; exact div_le_div_of_nonneg_right hnum1 (by positivity)
  have hs0 : 0 ≤ s := by
    have : a / (2 * ν) ≥ a / 2 := by
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    have : 2 / a ≤ 1 := by rw [div_le_one ha0]; linarith
    linarith
  have hsa : s ≤ a := by
    refine hs2.trans ?_
    rw [div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨hnum1, hb'u.trans (by rw [div_le_iff₀ (by positivity)]; linarith), ?_, ?_, ?_, ?_, ?_⟩
  · -- `16|b'|W ≤ 1`
    have hW := kumW_le_poly (b := (2 * (a : ℂ) * b - μ) / (2 * a)) hs0
    have hexp : Real.exp (‖(2 * (a : ℂ) * b - μ) / (2 * a)‖ * (4 * s + 2)) ≤ Real.exp 3 := by
      apply Real.exp_le_exp.mpr
      have h1 : ‖(2 * (a : ℂ) * b - μ) / (2 * a)‖ * (4 * s + 2) ≤ 1 / (2 * a) * (4 * a + 2) :=
        mul_le_mul hb'u (by linarith) (by positivity) (by positivity)
      have h2 : 1 / (2 * a) * (4 * a + 2) ≤ 3 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have hW' : kumW ((2 * (a : ℂ) * b - μ) / (2 * a)) s ≤ 6 * a * Real.exp 3 := by
      refine hW.trans ?_
      exact mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)
    have hbb : ‖(2 * (a : ℂ) * b - μ) / (2 * a)‖ ≤ (2 * a ^ 3 / (1 - ν) + 4) / ℰ / (2 * a) := by
      rw [hb']; exact div_le_div_of_nonneg_right hnum (by positivity)
    have hpoly1 := hL₁ a haL₁
    have hW0 := kumW_nonneg ((2 * (a : ℂ) * b - μ) / (2 * a)) s
    calc 16 * ‖(2 * (a : ℂ) * b - μ) / (2 * a)‖ * kumW ((2 * (a : ℂ) * b - μ) / (2 * a)) s
        ≤ 16 * ((2 * a ^ 3 / (1 - ν) + 4) / ℰ / (2 * a)) * (6 * a * Real.exp 3) := by
          gcongr
      _ = 8 * Real.exp 3 * 6 * (2 * a ^ 3 / (1 - ν) + 4) / ℰ := by
          field_simp; ring
      _ ≤ 1 := by
          rw [div_le_one hℰ0]
          have h1 : 8 * Real.exp 3 * 6 * (2 * a ^ 3 / (1 - ν) + 4) * a ≤ Real.exp (a / 2) := by
            have h3 : 2 * a ^ 3 / (1 - ν) * a = 2 / (1 - ν) * a ^ 4 := by ring
            have h4 : 4 * a ≤ 4 * a ^ 4 := by linarith
            have hc : 0 ≤ 8 * Real.exp 3 * 6 := by positivity
            have e : 8 * Real.exp 3 * 6 * (2 * a ^ 3 / (1 - ν) + 4) * a =
                8 * Real.exp 3 * 6 * (2 / (1 - ν) * a ^ 4 + 4 * a) := by rw [← h3]; ring
            rw [e]
            have h5 : 8 * Real.exp 3 * 6 * (2 / (1 - ν) * a ^ 4 + 4 * a) ≤
                8 * Real.exp 3 * 6 * (2 / (1 - ν) * a ^ 4 + 4 * a ^ 4) :=
              mul_le_mul_of_nonneg_left (by linarith) hc
            have h6 := hpoly1
            have h7 : 0 ≤ a ^ 4 := by positivity
            nlinarith
          have h2 := h1.trans hea
          exact le_of_mul_le_mul_right (by linarith) ha0
  · -- `B_c ≥ 4`
    have hs12 : 12 ≤ s := by
      have : a / (2 * ν) ≥ a / 2 := by
        rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
      have : 2 / a ≤ 1 := by rw [div_le_one ha0]; linarith
      linarith
    have hs3 : 2 * (7 * (672 * Real.exp 6 + 12) + 12) ≤ s ^ 3 := by
      have he6 : Real.exp 6 ≤ 404 := by
        have := Real.exp_one_lt_d9
        have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h6]; nlinarith [Real.exp_pos 1, pow_le_pow_left₀ (Real.exp_pos 1).le this.le 6]
      have hs199 : 199 ≤ s := by
        have : a / (2 * ν) ≥ a / 2 := by
          rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
        have : 2 / a ≤ 1 := by rw [div_le_one ha0]; linarith
        linarith
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 199) hs199 3]
    have hGl := kumG_lower hs12 hs3
    have hb'l : 3 / ℰ ≤ ‖(2 * (a : ℂ) * b - μ) / (2 * a)‖ := by
      rw [hb', le_div_iff₀ (by positivity)]
      have h1 : 2 * a * ‖b‖ - μ ≤ ‖2 * (a : ℂ) * b - μ‖ := by
        have := norm_sub_norm_le (2 * (a : ℂ) * b) (μ : ℂ)
        rw [h2ab, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0] at this
        exact this
      have h2 : 2 * a * (N₀ / ℰ) ≤ 2 * a * ‖b‖ := mul_le_mul_of_nonneg_left hbl (by positivity)
      have h3 : 3 / ℰ * (2 * a) ≤ 2 * a * (N₀ / ℰ) - 4 / ℰ := by
        have e : 2 * a * (N₀ / ℰ) - 4 / ℰ = (2 * a * N₀ - 4) / ℰ := by field_simp
        rw [e, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hℰ0]
        nlinarith
      linarith
    -- `e^{s - a/2}/√s ≥ …`
    have hsq0 : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by linarith)
    have hsqa : Real.sqrt s ≤ a := by
      have := Real.sqrt_le_sqrt (show s ≤ a ^ 2 by nlinarith)
      rwa [Real.sqrt_sq ha0.le] at this
    have hgap : a * (1 / ν - 1) / 2 - 1 ≤ s - a / 2 := by
      have e : a / (2 * ν) - a / 2 = a * (1 / ν - 1) / 2 := by
        field_simp
        try ring
      have : 2 / a ≤ 1 := by rw [div_le_one ha0]; linarith
      linarith
    have hL := hL₃ (a * (1 / ν - 1)) haL₃
    set Cκ := 16 * Real.exp 1 / (3 * Real.sqrt π * (1 / ν - 1)) + 1 with hCκ
    have hpi := Real.sqrt_pos.mpr Real.pi_pos
    -- `16e a/(3√π) ≤ e^{a(1/ν - 1)/2}`
    have hkey : 16 * Real.exp 1 * a / (3 * Real.sqrt π) ≤ Real.exp (a * (1 / ν - 1) / 2) := by
      refine le_trans ?_ hL
      rw [pow_one]
      have e : 16 * Real.exp 1 * a / (3 * Real.sqrt π) =
          16 * Real.exp 1 / (3 * Real.sqrt π * (1 / ν - 1)) * (a * (1 / ν - 1)) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hexp : 16 * a / (3 * Real.sqrt π) ≤ Real.exp (s - a / 2) := by
      have h1 : Real.exp (a * (1 / ν - 1) / 2) = Real.exp 1 * Real.exp (a * (1 / ν - 1) / 2 - 1) := by
        rw [← Real.exp_add]; ring_nf
      have h2 : Real.exp (a * (1 / ν - 1) / 2 - 1) ≤ Real.exp (s - a / 2) := Real.exp_le_exp.mpr hgap
      rw [h1] at hkey
      have he1 := Real.exp_pos 1
      have h3 : 16 * a / (3 * Real.sqrt π) ≤ Real.exp (a * (1 / ν - 1) / 2 - 1) := by
        rw [div_le_iff₀ (by positivity)] at hkey ⊢
        nlinarith
      linarith
    calc (4 : ℝ) ≤ 3 / ℰ * (Real.sqrt π * Real.exp s / (2 * Real.sqrt s)) := by
          rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
          have h1 : ℰ * (2 * Real.sqrt s) ≤ 2 * Real.exp (a / 2) * (2 * a) :=
            mul_le_mul hℰu (by linarith) (by positivity) (by positivity)
          have h2 : Real.exp s = Real.exp (a / 2) * Real.exp (s - a / 2) := by
            rw [← Real.exp_add]; ring_nf
          rw [h2]
          have h3 := mul_le_mul_of_nonneg_left hexp
            (show 0 ≤ 3 * Real.sqrt π * Real.exp (a / 2) by positivity)
          have e : 3 * Real.sqrt π * Real.exp (a / 2) * (16 * a / (3 * Real.sqrt π)) =
              16 * a * Real.exp (a / 2) := by field_simp
          nlinarith [Real.exp_pos (a / 2)]
      _ ≤ ‖(2 * (a : ℂ) * b - μ) / (2 * a)‖ * kumG s :=
          mul_le_mul hb'l hGl (by positivity) (norm_nonneg _)
  · have : a / (2 * ν) ≥ a / 2 := by
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    have : 2 / a ≤ 1 := by rw [div_le_one ha0]; linarith
    linarith
  · have he6 : Real.exp 6 ≤ 404 := by
      have := Real.exp_one_lt_d9
      have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h6]; nlinarith [Real.exp_pos 1, pow_le_pow_left₀ (Real.exp_pos 1).le this.le 6]
    have hs199 : 199 ≤ s := by
      have : a / (2 * ν) ≥ a / 2 := by
        rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
      have : 2 / a ≤ 1 := by rw [div_le_one ha0]; linarith
      linarith
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 199) hs199 3]
  · -- `8(|2ab| + μ) ≤ a²`
    rw [h2ab]
    have h1 : 2 * a * ‖b‖ ≤ (2 * a ^ 3 / (1 - ν) + 4) / ℰ := by
      have : 2 * a * ‖b‖ ≤ 2 * a * (a ^ 2 / (1 - ν) / ℰ) := mul_le_mul_of_nonneg_left hbu (by positivity)
      have e : 2 * a * (a ^ 2 / (1 - ν) / ℰ) = 2 * a ^ 3 / (1 - ν) / ℰ := by field_simp
      have : 2 * a ^ 3 / (1 - ν) / ℰ ≤ (2 * a ^ 3 / (1 - ν) + 4) / ℰ :=
        div_le_div_of_nonneg_right (by linarith) hℰ0.le
      linarith
    have h2 : (2 * a ^ 3 / (1 - ν) + 4) / ℰ ≤ 1 := by
      rw [div_le_one hℰ0]
      have h1 : (2 * a ^ 3 / (1 - ν) + 4) * a ≤ ℰ * a := hpoly2.trans hea
      exact le_of_mul_le_mul_right h1 ha0
    have h3 : μ ≤ 1 := by
      refine hμu.trans ?_
      rw [div_le_one hℰ0]
      have h4 : (4 : ℝ) ≤ 2 * a ^ 3 / (1 - ν) + 4 := by
        have : 0 ≤ 2 * a ^ 3 / (1 - ν) := by positivity
        linarith
      have h5 : (2 * a ^ 3 / (1 - ν) + 4) ≤ ℰ := by
        have h1 : (2 * a ^ 3 / (1 - ν) + 4) * a ≤ ℰ * a := hpoly2.trans hea
        exact le_of_mul_le_mul_right h1 ha0
      linarith
    nlinarith

end ThermoBlowup
