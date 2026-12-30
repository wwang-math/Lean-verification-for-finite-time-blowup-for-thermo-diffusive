/-
Copyright (c) 2026. All rights reserved.

# Track EVIIB (Part 2b): Burning Density, Nonlinear Cutoff Commutator, and `toLpOU`/`psiFn` Helpers

Proves `burnDensity_xNorm_single`, defines `nonlinCommU`/`nonlinCommV`, proves
`nonlinComm_x2_small`, and provides the `LpAndPsiHelpers` algebra/linearity lemmas.
-/
import ThermoBlowup.DynVIIB2a

open Real Set Filter Topology MeasureTheory Complex Metric
open ThermoBlowup.Dyn ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.VIIB

section ProfileAndChartScales

private lemma burnDensity_depth_le_P15 {ν β : ℝ} {bh wf : ℝ}
    (hP0 : 0 < refP ν β) (hbh_le2 : bh ≤ 2)
    (hwf_eq : wf = refWmax canonK canonK' ν β)
    (CF : ColdFacts canonK canonK' ν 7 β)
    (hhot : ∀ x ≥ 1,
      Pstar (mZero canonK canonK' β ν).2.2.2.1 ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤
        Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) ∧
      Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) ≤
        24 * Pstar (mZero canonK canonK' β ν).2.2.2.1 ^ 2 / (1 + x) ^ 2)
    {x : ℝ} (hx : x ∈ Icc 0 bh) :
    wf - profW ν β x ≤ refP ν β + 15 := by
  set P := refP ν β
  have hPa_eq : Pstar (famA canonK canonK' ν β) = P := rfl
  have hPm_eq : Pstar (mZero canonK canonK' β ν).2.2.2.1 = P := rfl
  have hW_eq : ∀ t, refW canonK canonK' ν β t = profW ν β t := fun _ => rfl
  rcases le_or_gt x 1 with hx1 | hx1
  · have hsh := CF.hshape x (by rwa [abs_of_nonneg hx.1])
    have hdep := CF.hdepth0 x ⟨hx.1, hx1⟩
    rw [hPa_eq] at hdep
    rw [hW_eq x, abs_of_nonneg hx.1] at hsh
    rw [hwf_eq]
    linarith
  · obtain ⟨hlo, _⟩ := hhot x hx1.le
    rw [hPm_eq] at hlo
    have hEeq : profW ν β x = asmW canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      unfold profW; rw [abs_of_nonneg hx.1]
    have hwf_hi : wf ≤ Real.log 2 + 2 * Real.log P := by
      rw [hwf_eq]
      have hEm := CF.hEmax; rw [hPa_eq] at hEm
      have := Real.log_le_log (Real.exp_pos _) hEm
      rw [Real.log_exp, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
      push_cast at this; linarith
    have hw_lo : 2 * Real.log P - Real.log (10 ^ 4 * 9) ≤ profW ν β x := by
      rw [hEeq]
      have h1x : (1 + x) ^ 2 ≤ 9 := by
        calc (1 + x) ^ 2 ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2, hbh_le2]) 2
          _ = 9 := by norm_num
      have hlo' : P ^ 2 / (10 ^ 4 * 9) ≤ Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) :=
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left h1x (by positivity))).trans hlo
      have := Real.log_le_log (by positivity) hlo'
      rw [Real.log_exp, Real.log_div (by positivity) (by positivity), Real.log_pow] at this
      push_cast at this; linarith
    have hlog9 : Real.log 2 + Real.log (10 ^ 4 * 9 : ℝ) ≤ 15 := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      have h1 : (2 : ℝ) * (10 ^ 4 * 9) ≤ Real.exp 15 := by
        have := exp_nat_ge 15; norm_num at this ⊢; linarith
      have := Real.log_le_log (by positivity) h1
      rwa [Real.log_exp] at this
    linarith

set_option maxHeartbeats 600000 in
private lemma burnDensity_N4_unif {ν : ℝ} {ρ : ℕ} {β B Δ δB N bh wf A0 cB hs_val : ℝ}
    {M₀ NδB N4q : PosPoly}
    (hρ2 : (2 : ℝ) ≤ ρ) (hcB : 0 < cB) (hβpos : 0 < β)
    (ha50 : 50000 ≤ refA ν β) (hP8 : 10 ^ 8 ≤ refP ν β) (hlogP : Real.log (refP ν β) ≤ refA ν β)
    (hBpos : 0 < B) (hBfac : cB * β ^ pExp ρ ≤ B)
    (hΔpos : 0 < Δ) (hΔ_eq : Δ = deltaScale M₀ ρ (refA ν β) β)
    (hδB_eq : δB = NδB.eval (refA ν β) * Δ)
    (hN_ge_pow3 : 1024 * (1 + refA ν β) ^ 3 ≤ N) (hN1_le : 1 ≤ N)
    (hNδs : N * δB ≤ 1 / 16)
    (hbh_le2 : bh ≤ 2) (hΛP_le_B : burnΛ (ρ : ℝ) N * (refP ν β + 16) ≤ B)
    (hwf_eq : wf = refWmax canonK canonK' ν β)
    (hwf_ge : ∀ x ≥ 0, profW ν β x ≤ wf)
    (hA0_def : A0 = wf - calW β - 2 * hs_val) (hh14 : |hs_val| ≤ 1 / 4)
    (hN4q_eq : N4q = (PosPoly.linear 6 20 (by norm_num) (by norm_num)).pow 2)
    (hN4_bd : N4q.eval (refA ν β) * β ^ (-pExp ρ) ≤ cB / (Kρ (ρ : ℝ) + 1))
    (hN4d_bd : ((NδB.mul M₀).mul (PosPoly.linear 1 1 one_pos zero_le_one)).eval (refA ν β) *
      β ^ (-(pExp ρ - 1)) ≤ 1 / 160)
    (CF : ColdFacts canonK canonK' ν 7 β)
    (hhot : ∀ x ≥ 1,
      Pstar (mZero canonK canonK' β ν).2.2.2.1 ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤
        Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) ∧
      Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) ≤
        24 * Pstar (mZero canonK canonK' β ν).2.2.2.1 ^ 2 / (1 + x) ^ 2) :
    ∀ x ∈ Icc 0 bh,
      √(Real.exp (profW ν β x)) * Real.exp (QBf (ρ : ℝ) B (A0 - (wf - profW ν β x))) *
        (1 + (wf - profW ν β x)) ^ 2 * Real.exp (2 * δB * (wf - profW ν β x)) ≤
      N * √(Real.exp (profW ν β x)) + 1 / refP ν β := by
  set a := refA ν β
  set P := refP ν β
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hPa_eq : Pstar (famA canonK canonK' ν β) = P := rfl
  intro x hx
  have hd0 : 0 ≤ wf - profW ν β x := by linarith [hwf_ge x hx.1]
  set d := wf - profW ν β x with hd_def
  have hd_le_P15 : d ≤ P + 15 := burnDensity_depth_le_P15 hP0 hbh_le2 hwf_eq CF hhot hx
  have hyh_abs : |A0 - d| ≤ 6 + d := by
    have hA6 : |A0| ≤ 6 := by
      rw [hA0_def, hwf_eq]
      have hw := abs_le.mp CF.hW; have hh := abs_le.mp hh14
      rw [abs_le]; constructor <;> linarith
    calc |A0 - d| ≤ |A0| + |d| := abs_sub _ _
      _ = |A0| + d := by rw [abs_of_nonneg hd0]
      _ ≤ 6 + d := by linarith
  have hyh_le_B2 : |A0 - d| ≤ (ρ : ℝ) * B / 2 := by
    have hΛ2 : 2 ≤ burnΛ (ρ : ℝ) N := by
      unfold burnΛ
      have hK0 : 0 ≤ Kρ (ρ : ℝ) := Kρ_nonneg (by linarith : (1 : ℝ) ≤ ρ)
      have hsq0 : 0 ≤ (32 * Kρ (ρ : ℝ) + 4) * N ^ 2 := mul_nonneg (by linarith) (sq_nonneg N)
      linarith
    have h1 : 2 * (P + 16) ≤ B :=
      (mul_le_mul_of_nonneg_right hΛ2 (by linarith : (0 : ℝ) ≤ P + 16)).trans hΛP_le_B
    have h2 : B ≤ (ρ : ℝ) * B / 2 := by
      have := mul_le_mul_of_nonneg_right hρ2 hBpos.le; linarith
    linarith [hP8, hyh_abs, hd_le_P15]
  have hQB_le : QBf (ρ : ℝ) B (A0 - d) ≤ Kρ (ρ : ℝ) * (6 + d) ^ 2 / B := by
    refine (QBf_le (by linarith) hBpos hyh_le_B2).trans ?_
    refine div_le_div_of_nonneg_right ?_ hBpos.le
    exact mul_le_mul_of_nonneg_left
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hyh_abs 2)
      (Kρ_nonneg (by linarith))
  rcases le_or_gt d (20 * Real.log P) with hd_sm | hd_lg
  · -- Subcase `d ≤ 20 * log P`
    have h6d : 6 + d ≤ 6 + 20 * a := by linarith [hlogP]
    have hQB1 : QBf (ρ : ℝ) B (A0 - d) ≤ 1 := by
      refine hQB_le.trans ?_
      have h1 : (6 + d) ^ 2 ≤ N4q.eval a := by
        rw [hN4q_eq]; simp only [PosPoly.eval_pow, PosPoly.eval_linear]
        exact pow_le_pow_left₀ (by linarith) h6d 2
      have h2 := hN4_bd
      have hBinv : B⁻¹ ≤ cB⁻¹ * β ^ (-pExp ρ) := by
        have := inv_anti₀ (by positivity) hBfac
        refine this.trans_eq ?_
        rw [mul_inv, Real.rpow_neg hβpos.le]
      have hK0 : 0 ≤ Kρ (ρ : ℝ) := Kρ_nonneg (by linarith)
      have hK1 : Kρ (ρ : ℝ) / (Kρ (ρ : ℝ) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      calc Kρ (ρ : ℝ) * (6 + d) ^ 2 / B
          = Kρ (ρ : ℝ) * ((6 + d) ^ 2 * B⁻¹) := by ring
        _ ≤ Kρ (ρ : ℝ) * (N4q.eval a * (cB⁻¹ * β ^ (-pExp ρ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 hBinv (by positivity) (N4q.eval_nonneg ha0.le)) hK0
        _ = Kρ (ρ : ℝ) * cB⁻¹ * (N4q.eval a * β ^ (-pExp ρ)) := by ring
        _ ≤ Kρ (ρ : ℝ) * cB⁻¹ * (cB / (Kρ (ρ : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Kρ (ρ : ℝ) / (Kρ (ρ : ℝ) + 1) := by field_simp [hcB.ne']
        _ ≤ 1 := hK1
    have h2δd : 2 * δB * d ≤ 1 := by
      have h1 := hN4d_bd
      have hd_le_a : d ≤ 20 * a := by linarith [hlogP]
      have h2 : δB * (1 + a) ≤ 1 / 160 := by
        have e : ((NδB.mul M₀).mul (PosPoly.linear 1 1 one_pos zero_le_one)).eval a * β ^ (-(pExp ρ - 1)) =
            δB * (1 + a) := by
          rw [hδB_eq, hΔ_eq]; simp only [deltaScale, PosPoly.eval_mul, PosPoly.eval_linear, one_mul]
          rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
        rwa [← e]
      have h3 : 2 * δB * d ≤ 2 * (δB * (20 * (1 + a))) := by
        have : d ≤ 20 * (1 + a) := by linarith
        have hδB0 : 0 ≤ δB := by rw [hδB_eq]; exact mul_nonneg (NδB.eval_nonneg ha0.le) hΔpos.le
        have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 2 * δB)
        linarith
      linarith
    have h1d2 : (1 + d) ^ 2 ≤ (1 + 20 * a) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith [hlogP]) 2
    have hcoeff : Real.exp 1 * (1 + 20 * a) ^ 2 * Real.exp 1 ≤ N := by
      have h1 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      have h2 : (1 + 20 * a) ^ 2 ≤ 400 * (1 + a) ^ 2 := by
        have h2a : (1 + 20 * a) ^ 2 ≤ (20 * (1 + a)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        calc (1 + 20 * a) ^ 2 ≤ (20 * (1 + a)) ^ 2 := h2a
          _ = 400 * (1 + a) ^ 2 := by ring
      have h3 : Real.exp 2 * (400 * (1 + a) ^ 2) ≤ Real.exp 2 * 400 * (1 + a) ^ 2 := le_of_eq (by ring)
      have h4 : Real.exp 2 * 400 * (1 + a) ^ 2 ≤ (1 + a) ^ 3 := by
        have he2 : Real.exp 2 ≤ 8 := by
          have := Real.exp_one_lt_d9
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          have : Real.exp 1 ^ 2 ≤ (2.72 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 2
          norm_num at this ⊢; linarith
        have h4a : Real.exp 2 * 400 ≤ 1 + a := by linarith [ha50]
        have h4b := mul_le_mul_of_nonneg_right h4a (sq_nonneg (1 + a))
        have e : (1 + a) * (1 + a) ^ 2 = (1 + a) ^ 3 := by ring
        linarith
      calc Real.exp 1 * (1 + 20 * a) ^ 2 * Real.exp 1
          = Real.exp 2 * (1 + 20 * a) ^ 2 := by rw [← h1]; ring
        _ ≤ Real.exp 2 * (400 * (1 + a) ^ 2) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 2).le
        _ ≤ (1 + a) ^ 3 := by linarith
        _ ≤ N := by linarith [hN_ge_pow3, pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + a) 3]
    have hE_nn : 0 ≤ √(Real.exp (profW ν β x)) := Real.sqrt_nonneg _
    have hmul : √(Real.exp (profW ν β x)) * Real.exp (QBf (ρ : ℝ) B (A0 - d)) *
          (1 + d) ^ 2 * Real.exp (2 * δB * d) ≤
        √(Real.exp (profW ν β x)) * Real.exp 1 * (1 + 20 * a) ^ 2 * Real.exp 1 := by
      gcongr
    calc _ ≤ (Real.exp 1 * (1 + 20 * a) ^ 2 * Real.exp 1) * √(Real.exp (profW ν β x)) := by linarith
      _ ≤ N * √(Real.exp (profW ν β x)) := mul_le_mul_of_nonneg_right hcoeff hE_nn
      _ ≤ N * √(Real.exp (profW ν β x)) + 1 / P := by linarith [div_nonneg zero_le_one hP0.le]
  · -- Subcase `d > 20 * log P`
    have hQB_d : QBf (ρ : ℝ) B (A0 - d) ≤ d / 8 + 1 := by
      refine hQB_le.trans ?_
      have hK0 : 0 ≤ Kρ (ρ : ℝ) := Kρ_nonneg (by linarith)
      have h6d : (6 + d) ^ 2 ≤ (P + 21) * (6 + d) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have hKP : Kρ (ρ : ℝ) * (P + 21) ≤ B / 8 := by
        have h1 : 8 * Kρ (ρ : ℝ) * (P + 21) ≤ burnΛ (ρ : ℝ) N * (P + 16) := by
          unfold burnΛ
          have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1_le
          have hK32 : 32 * Kρ (ρ : ℝ) ≤ (32 * Kρ (ρ : ℝ) + 4) * N ^ 2 + N + 2 := by
            have := mul_le_mul_of_nonneg_left hN2 (by linarith : (0 : ℝ) ≤ 32 * Kρ (ρ : ℝ) + 4)
            linarith
          have hP21 : 8 * (P + 21) ≤ 32 * (P + 16) := by linarith [hP8]
          calc 8 * Kρ (ρ : ℝ) * (P + 21) = Kρ (ρ : ℝ) * (8 * (P + 21)) := by ring
            _ ≤ Kρ (ρ : ℝ) * (32 * (P + 16)) := mul_le_mul_of_nonneg_left hP21 hK0
            _ = (32 * Kρ (ρ : ℝ)) * (P + 16) := by ring
            _ ≤ ((32 * Kρ (ρ : ℝ) + 4) * N ^ 2 + N + 2) * (P + 16) :=
                mul_le_mul_of_nonneg_right hK32 (by linarith)
        linarith [hΛP_le_B]
      have h1 : Kρ (ρ : ℝ) * (6 + d) ^ 2 / B ≤ (6 + d) / 8 := by
        rw [div_le_iff₀ hBpos]
        calc Kρ (ρ : ℝ) * (6 + d) ^ 2 ≤ Kρ (ρ : ℝ) * ((P + 21) * (6 + d)) :=
              mul_le_mul_of_nonneg_left h6d hK0
          _ = (Kρ (ρ : ℝ) * (P + 21)) * (6 + d) := by ring
          _ ≤ (B / 8) * (6 + d) := mul_le_mul_of_nonneg_right hKP (by linarith)
          _ = (6 + d) / 8 * B := by ring
      linarith
    have h2δd : 2 * δB * d ≤ d / 8 := by
      have hδB0 : 0 ≤ δB := by rw [hδB_eq]; exact mul_nonneg (NδB.eval_nonneg ha0.le) hΔpos.le
      have hδ16 : δB ≤ 1 / 16 := by
        have : δB ≤ N * δB := le_mul_of_one_le_left hδB0 hN1_le
        linarith [hNδs]
      have := mul_le_mul_of_nonneg_right hδ16 hd0
      linarith
    have hpoly_exp' : (1 + d) ^ 2 ≤ 256 * Real.exp (d / 8) := by
      have h1 : 1 + d / 16 ≤ Real.exp (d / 16) := by linarith [Real.add_one_le_exp (d / 16)]
      have h2 : (1 + d / 16) ^ 2 ≤ Real.exp (d / 8) := by
        have := pow_le_pow_left₀ (by linarith) h1 2
        rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (d / 16) = d / 8 by ring] at this
      have h3 : (1 + d) ^ 2 ≤ (16 * (1 + d / 16)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      calc (1 + d) ^ 2 ≤ (16 * (1 + d / 16)) ^ 2 := h3
        _ = 256 * (1 + d / 16) ^ 2 := by ring
        _ ≤ 256 * Real.exp (d / 8) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    have hS_eq : √(Real.exp (profW ν β x)) = Real.exp (wf / 2) * Real.exp (-d / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add]
      congr 1; simp only [hd_def]; ring
    have hwf_bd : Real.exp (wf / 2) ≤ 2 * P := by
      rw [hwf_eq]
      have h1 : Real.exp (refWmax canonK canonK' ν β / 2) ^ 2 = Real.exp (refWmax canonK canonK' ν β) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h2 : Real.exp (refWmax canonK canonK' ν β) ≤ (2 * P) ^ 2 := by
        have hEm := CF.hEmax; rw [hPa_eq] at hEm
        have e : (2 * P) ^ 2 = 4 * P ^ 2 := by ring
        linarith [sq_nonneg P]
      exact le_of_sq_le_sq (by linarith) (by positivity)
    have hbound : √(Real.exp (profW ν β x)) * Real.exp (QBf (ρ : ℝ) B (A0 - d)) *
          (1 + d) ^ 2 * Real.exp (2 * δB * d) ≤ 512 * Real.exp 1 * P * Real.exp (-d / 8) := by
      rw [hS_eq]
      have h1 : Real.exp (wf / 2) * Real.exp (-d / 2) * Real.exp (QBf (ρ : ℝ) B (A0 - d)) *
            (1 + d) ^ 2 * Real.exp (2 * δB * d) ≤
          (2 * P) * Real.exp (-d / 2) * Real.exp (d / 8 + 1) * (256 * Real.exp (d / 8)) *
            Real.exp (d / 8) := by gcongr
      refine h1.trans (le_of_eq ?_)
      have he : Real.exp (-d / 2) * Real.exp (d / 8 + 1) * Real.exp (d / 8) * Real.exp (d / 8) =
          Real.exp 1 * Real.exp (-d / 8) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linear_combination (512 * P) * he
    have hexp_P : Real.exp (-d / 8) ≤ P ^ (-(5 / 2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hP0]
      apply Real.exp_le_exp.mpr; linarith
    have hP_sm : 512 * Real.exp 1 * P * P ^ (-(5 / 2 : ℝ)) ≤ 1 / P := by
      have hpow : P * P ^ (-(5 / 2 : ℝ)) = P ^ (-(3 / 2 : ℝ)) := by
        conv_lhs => arg 1; rw [show P = P ^ (1 : ℝ) from (Real.rpow_one _).symm]
        rw [← Real.rpow_add hP0]; congr 1; ring
      have hpow2 : P ^ (-(3 / 2 : ℝ)) = (P ^ (1 / 2 : ℝ))⁻¹ * P⁻¹ := by
        rw [← Real.rpow_neg hP0.le, ← Real.rpow_neg_one, ← Real.rpow_add hP0]; congr 1; ring
      rw [mul_assoc, hpow, hpow2, ← Real.sqrt_eq_rpow, one_div]
      have hsqP : 512 * Real.exp 1 ≤ √P := by
        rw [Real.le_sqrt' (by positivity)]
        have : (512 * Real.exp 1) ^ 2 ≤ 10 ^ 8 := by
          have := Real.exp_one_lt_d9
          have : (512 * Real.exp 1) ^ 2 ≤ (512 * 2.72 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
          norm_num at this ⊢; linarith
        linarith [hP8]
      have hinv : 512 * Real.exp 1 * (√P)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (Real.sqrt_pos.mpr hP0)]; exact hsqP
      calc 512 * Real.exp 1 * ((√P)⁻¹ * P⁻¹) = (512 * Real.exp 1 * (√P)⁻¹) * P⁻¹ := by ring
        _ ≤ 1 * P⁻¹ := mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = P⁻¹ := one_mul _
    calc _ ≤ 512 * Real.exp 1 * P * Real.exp (-d / 8) := hbound
      _ ≤ 512 * Real.exp 1 * P * P ^ (-(5 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_P (by positivity)
      _ ≤ 1 / P := hP_sm
      _ ≤ N * √(Real.exp (profW ν β x)) + 1 / P := by linarith [mul_nonneg (by linarith : 0 ≤ N) (Real.sqrt_nonneg (Real.exp (profW ν β x)))]

set_option maxHeartbeats 600000 in
private lemma burnDensity_N4y {ν : ℝ} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    {y : ChartTraj} {s N wf A0 : ℝ}
    (hχ : IsPhysCutoff C.R χ) (hρ2 : (2 : ℝ) ≤ ρ)
    (hβpos : 0 < y.β s) (hP0 : 0 < refP ν (y.β s)) (hP8 : 10 ^ 8 ≤ refP ν (y.β s))
    (hPβ : y.β s ≤ refP ν (y.β s)) (hN0 : 0 ≤ N)
    (hΛP_le_B : burnΛ (ρ : ℝ) N * (refP ν (y.β s) + 16) ≤ (y.state s).B ρ)
    (hh14 : |y.h s| ≤ 1 / 4)
    (hR_exp : Real.exp (Real.log (4 * C.R + 1) + 25) ≤ y.β s)
    (hA0_eq : ∀ x, A0 - (wf - profW ν (y.β s) x) = (y.state s).yh ν x)
    (CF : ColdFacts canonK canonK' ν 7 (y.β s))
    (hhot : ∀ x ≥ 1,
      Pstar (mZero canonK canonK' (y.β s) ν).2.2.2.1 ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤
        Real.exp (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x) ∧
      Real.exp (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x) ≤
        24 * Pstar (mZero canonK canonK' (y.β s) ν).2.2.2.1 ^ 2 / (1 + x) ^ 2) :
    ∀ x, 0 ≤ x → χ ((y.state s).lam ρ * x) ≠ 0 → -(y.state s).B ρ ≤ A0 - (wf - profW ν (y.β s) x) := by
  set ys := y.state s
  set β := y.β s
  set P := refP ν β
  set B := ys.B ρ
  have hPa_eq : Pstar (famA canonK canonK' ν β) = P := rfl
  have hPm_eq : Pstar (mZero canonK canonK' β ν).2.2.2.1 = P := rfl
  have hW_eq : ∀ t, refW canonK canonK' ν β t = profW ν β t := fun _ => rfl
  intro x hx hχne
  rw [hA0_eq]
  have hx_le : x ≤ 2 * ys.Xi ρ C.R := by
    by_contra hgt; push Not at hgt
    apply hχne
    apply hχ.2.2.2.2
    have hlam0 : 0 < ys.lam ρ := Real.exp_pos _
    rw [abs_of_nonneg (mul_nonneg hlam0.le hx)]
    unfold ChartState.Xi at hgt
    rw [mul_div_assoc', div_lt_iff₀ hlam0] at hgt
    linarith
  rcases le_or_gt x 1 with hx1 | hx1
  · have hsh := CF.hshape x (by rwa [abs_of_nonneg hx])
    have hdep := CF.hdepth0 x ⟨hx, hx1⟩
    rw [hPa_eq] at hdep
    rw [hW_eq x, abs_of_nonneg hx] at hsh
    have hW := (abs_le.mp CF.hW).1
    have hh := (abs_le.mp hh14).2
    have h2P : 2 * P ≤ B := by
      have hΛ2 : 2 ≤ burnΛ (ρ : ℝ) N := by
        unfold burnΛ
        have hK0 : 0 ≤ Kρ (ρ : ℝ) := Kρ_nonneg (by linarith : (1 : ℝ) ≤ ρ)
        have hsq0 : 0 ≤ (32 * Kρ (ρ : ℝ) + 4) * N ^ 2 := mul_nonneg (by linarith) (sq_nonneg N)
        linarith
      have h1 : 2 * P ≤ burnΛ (ρ : ℝ) N * (P + 16) := mul_le_mul hΛ2 (by linarith) hP0.le (by linarith)
      linarith [hΛP_le_B]
    show -B ≤ profW ν β x - (calW β + 2 * y.h s)
    linarith [hP8]
  · obtain ⟨hlo, _⟩ := hhot x hx1.le
    rw [hPm_eq] at hlo
    have hEeq : profW ν β x = asmW canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      unfold profW; rw [abs_of_nonneg hx]
    have hw_lo : 2 * Real.log P - Real.log (10 ^ 4) - 2 * Real.log (1 + x) ≤ profW ν β x := by
      rw [hEeq]
      have := Real.log_le_log (by positivity) hlo
      rw [Real.log_exp, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at this
      have h104 : Real.log (10 ^ 4 : ℝ) = 4 * Real.log 10 := by rw [Real.log_pow]; norm_num
      push_cast at this; linarith
    have h1x_le : 1 + x ≤ 4 * ys.Xi ρ C.R := by linarith
    have hXi_hi : 4 * ys.Xi ρ C.R ≤ (4 * C.R + 1) * Real.exp (B / 2 - calW β / 2 + 1 / 4) := by
      unfold ChartState.Xi
      have hlam_lo : Real.exp (calW β / 2 - B / 2 - 1 / 4) ≤ ys.lam ρ := by
        unfold ChartState.lam; apply Real.exp_le_exp.mpr
        have hBeq : chartB ρ β (y.K s) = B := rfl
        change calW β / 2 - B / 2 - 1 / 4 ≤ (calW β - chartB ρ β (y.K s)) / 2 + y.h s
        rw [hBeq]
        linarith [(abs_le.mp hh14).1]
      have hlam0 : 0 < ys.lam ρ := Real.exp_pos _
      rw [mul_div_assoc', div_le_iff₀ hlam0]
      calc 4 * C.R ≤ (4 * C.R + 1) * 1 := by linarith [C.hR_pos]
        _ = (4 * C.R + 1) * (Real.exp (B / 2 - calW β / 2 + 1 / 4) *
              Real.exp (calW β / 2 - B / 2 - 1 / 4)) := by
            rw [← Real.exp_add, show B / 2 - calW β / 2 + 1 / 4 + (calW β / 2 - B / 2 - 1 / 4) = 0 by ring,
              Real.exp_zero]
        _ ≤ (4 * C.R + 1) * (Real.exp (B / 2 - calW β / 2 + 1 / 4) * ys.lam ρ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlam_lo (Real.exp_pos _).le)
              (by positivity [C.hR_pos])
        _ = (4 * C.R + 1) * Real.exp (B / 2 - calW β / 2 + 1 / 4) * ys.lam ρ := by ring
    have hlog1x : 2 * Real.log (1 + x) ≤ 2 * Real.log (4 * C.R + 1) + B - calW β + 1 / 2 := by
      have := Real.log_le_log (by linarith) (h1x_le.trans hXi_hi)
      rw [Real.log_mul (by positivity [C.hR_pos]) (Real.exp_pos _).ne', Real.log_exp] at this
      linarith
    have hlogP_ge : Real.log β ≤ Real.log P := Real.log_le_log hβpos hPβ
    have hlog104 : Real.log (10 ^ 4 : ℝ) ≤ 10 := by
      have h1 : (10 ^ 4 : ℝ) ≤ Real.exp 10 := by
        have := exp_nat_ge 10; norm_num at this ⊢; linarith
      have := Real.log_le_log (by positivity) h1; rwa [Real.log_exp] at this
    have hRlog : Real.log (4 * C.R + 1) + 25 ≤ Real.log β := by
      have h1 : Real.exp (Real.log (4 * C.R + 1) + 25) ≤ β := hR_exp
      have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
    show -B ≤ profW ν β x - (calW β + 2 * y.h s)
    linarith [(abs_le.mp hh14).2]

set_option maxHeartbeats 1000000 in
/-- **Single-time burning density bound** (works at EVERY `s ∈ Icc s₀ s₁`, including `s = s₀`!):
under `ChartCtx`, `ContDiff ℝ 1 F₀`, `ContDiff ℝ 1 T₀`, `ChartGaugeH1On` at `s`, and
`RegionalHypH2` at `s`, `burnDensity` is `MemLp 2 (ouMeasure a)` with
`xNorm a (burnDensity s) ≤ Nburn.eval a * (Δ^2 + B⁻¹)` and pointwise bound
`≤ Nburn.eval a * P^2 * (Δ^2 + B⁻¹) * (1 + x)`. -/
lemma burnDensity_xNorm_single {ν : ℝ} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ) (hCs : 0 < Cstar) (hS0 : 4 ≤ S0) (_hCc : 0 < Ccap) :
    ∃ (Nburn : PosPoly) (β₁ : ℝ), 1 < β₁ ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        s ∈ Icc s₀ s₁ → β₁ ≤ y.β s →
        ChartGaugeH1On ν ρ C.Kminus C.Kplus M₀ Ng y (Icc s₀ s₁) s s →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s s →
        let ys := y.state s
        let a := ys.a ν
        let P := ys.P ν
        let B := ys.B ρ
        let Δ := deltaScale M₀ ρ a (y.β s)
        let hs := burnDensity ν ρ χ F T ys
        Measurable hs ∧
        MemLp (fun x => (hs x : ℂ)) 2 (ouMeasure a) ∧
        xNorm a hs ≤ Nburn.eval a * (Δ ^ 2 + B⁻¹) ∧
        ∀ x ≥ 0, |hs x| ≤ Nburn.eval a * P ^ 2 * (Δ ^ 2 + B⁻¹) * (1 + x) := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hν0 : 0 < ν := by linarith
  have hνIcc : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hp1 : 1 < pExp ρ := pExp_gt_one hρ
  obtain ⟨Cbd, hCbd, hbd_poly⟩ := burning_density_poly hρ2
  obtain ⟨βsc, hβsc1, hsc⟩ := ref_profile_scales hν1 hν2
  obtain ⟨βc, hcold⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βt, htherm⟩ := thermal_shapes canonColdFamily
  obtain ⟨βst, hst⟩ := steady_profile_family canonColdFamily
  obtain ⟨βA, hAsm⟩ := asm_facts canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨CF0, hCF0, βF0, hF0⟩ := F0_family canonColdFamily
  obtain ⟨_, _, _, βsp, hβsp1, hsp⟩ := chart_speed_bounds_explicit hν1 hν2 hρ hpν
    C.hKminus_pos C.hKmp M₀ Ng
  -- Assemble the single polynomial `N_B(a)` dominating all `BurnInputs` constants
  let Kconst : ℝ := max (max Cstar (C.Kh + C.Kc + 10)) (max (4 * 10 ^ 4) (1024 + Real.exp 2 * 400 + 20))
  have hKc_pos : 0 < Kconst := by positivity
  let NB : PosPoly := ((((PosPoly.const Kconst hKc_pos).mul
    (PosPoly.linear 1 1 one_pos zero_le_one)).add
    (PosPoly.oneAddPow 1024 (by norm_num) 3)).add Nδ).add Nn
  let Nburn : PosPoly := (NB.pow 8).smulPos Cbd hCbd
  -- Asymptotic thresholds for `NB(a) * δ_B ≤ 1/16`, `burnΛ ρ NB(a) * (P + 16) ≤ B`, etc.
  let NδB : PosPoly := (PosPoly.const 1 one_pos).add (Nδ.add Nn)
  let Nprod : PosPoly := (NB.mul NδB).mul M₀
  obtain ⟨βδ, hβδ⟩ := eventually_poly_rpow_neg_le hν1 hν2 (sub_pos.mpr hp1) (by norm_num : (0 : ℝ) < 1 / 16) Nprod
  have hKp_pos : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  let cB : ℝ := ((ρ : ℝ) * C.Kplus) ^ (-pExp ρ)
  have hcB : 0 < cB := Real.rpow_pos_of_pos (mul_pos hρ0 hKp_pos) _
  let NΛ : PosPoly := ((NB.pow 2).smulPos (32 * Kρ (ρ : ℝ) + 4) (by have := Kρ_nonneg (by linarith : (1 : ℝ) ≤ ρ); positivity)).add
    (NB.add (PosPoly.const 2 two_pos))
  let NΛa : PosPoly := NΛ.mul (PosPoly.linear 1 4 one_pos (by norm_num))
  obtain ⟨βΛ, hβΛ⟩ := eventually_poly_rpow_neg_le hν1 hν2 (sub_pos.mpr hp1)
    (show 0 < cB / 8 by positivity) NΛa
  have hKh_pos : 0 < C.Kh := by linarith [C.hKf, C.hKh]
  let NK : PosPoly := PosPoly.const (max C.Kc C.Kh + |innerC0| + 1) (by positivity [C.hKc, hKh_pos])
  obtain ⟨βcut, hβcut⟩ := eventually_poly_rpow_neg_le hν1 hν2 one_pos (by norm_num : (0 : ℝ) < 1 / 4)
    ((NK.mul (PosPoly.linear 1 1 one_pos zero_le_one)).add (PosPoly.const 1 one_pos))
  -- Also `2 * log (4 * C.R) + 40 ≤ 2 * log β` and `P ≥ (200 * e)^2` and `(6 + 20 a)^2 * Kρ / B ≤ 1`
  let N4q : PosPoly := (PosPoly.linear 6 20 (by norm_num) (by norm_num)).pow 2
  obtain ⟨βN4, hβN4⟩ := eventually_poly_rpow_neg_le hν1 hν2 (by linarith : (0 : ℝ) < pExp ρ)
    (show 0 < cB / (Kρ (ρ : ℝ) + 1) by have := Kρ_nonneg (by linarith : (1 : ℝ) ≤ ρ); positivity) N4q
  obtain ⟨βN4d, hβN4d⟩ := eventually_poly_rpow_neg_le hν1 hν2 (sub_pos.mpr hp1)
    (by norm_num : (0 : ℝ) < 1 / 160) ((NδB.mul M₀).mul (PosPoly.linear 1 1 one_pos zero_le_one))
  let βR : ℝ := max (max (Real.exp (Real.log (4 * C.R + 1) + 25))
    (Real.exp (3 / min C.Kc C.Kh + 10)))
    (max ((200 * Real.exp 1) ^ 2 + 10) (2 * Real.log (1 / C.R + 2) + 20))
  let β₁ : ℝ := max (max (max βsc βc) (max βt βst))
    (max (max (max βA βZ) (max βF0 βsp)) (max (max βδ βΛ) (max (max βcut βN4) (max βN4d βR))))
  refine ⟨Nburn, β₁, ?_, ?_⟩
  · exact lt_of_lt_of_le hβsc1 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  intro F₀ T₀ F T τmax y s₀ s s₁ hCtx hF₀ hT₀ hs hβs hH1 hH2
  -- Extract all threshold inequalities
  have hL1 := le_trans (le_max_left _ _) hβs
  have hR1 := le_trans (le_max_right _ _) hβs
  have hβsc' : βsc ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL1
  have hβc' : βc ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL1
  have hβt' : βt ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL1
  have hβst' : βst ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL1
  have hRL := le_trans (le_max_left _ _) hR1
  have hRR := le_trans (le_max_right _ _) hR1
  have hβA' : βA ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRL
  have hβZ' : βZ ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRL
  have hβF0' : βF0 ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hRL
  have hβsp' : βsp ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hRL
  have hRRL := le_trans (le_max_left _ _) hRR
  have hRRR := le_trans (le_max_right _ _) hRR
  have hβδ' : βδ ≤ y.β s := le_trans (le_max_left _ _) hRRL
  have hβΛ' : βΛ ≤ y.β s := le_trans (le_max_right _ _) hRRL
  have hβcut' : βcut ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRRR
  have hβN4' : βN4 ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRRR
  have hβN4d' : βN4d ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hRRR
  have hβR' : βR ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hRRR
  -- Unpack state, profile facts, chart bounds, regional inputs
  set ys := y.state s
  set β := y.β s
  set a := refA ν β
  set P := refP ν β
  set B := ys.B ρ
  set μ := refMu ν β
  have ha_ys : ys.a ν = a := rfl
  have hP_ys : ys.P ν = P := rfl
  have hμ_ys : ys.mu ν = μ := rfl
  have hβ_ys : ys.β = β := rfl
  have hB_ys : ys.B ρ = B := rfl
  have hPa_eq : Pstar (famA canonK canonK' ν β) = P := rfl
  have hPm_eq : Pstar (mZero canonK canonK' β ν).2.2.2.1 = P := rfl
  have hW_eq : ∀ x, refW canonK canonK' ν β x = profW ν β x := fun _ => rfl
  set Δ := deltaScale M₀ ρ a β
  set N := NB.eval a
  set δB := NδB.eval a * Δ
  obtain ⟨ha50, hloga, ha3, hlog6, hP8, hPβ, hP2, hexpP, _, hlogP, hμ0, _, hμPL, _, _⟩ := hsc β hβsc'
  have CF := hcold β hβc' ν hνIcc
  obtain ⟨_, _, hhot⟩ := htherm β hβt' ν hνIcc
  have hSP := hst β hβst' ν hνIcc
  obtain ⟨hy, hZ2⟩ := hZ β hβZ' ν hνIcc
  have hFA := hAsm β hβA' ν hνIcc _ hy hZ2
  obtain ⟨hF0_int, _, _⟩ := hF0 β hβF0' ν hνIcc
  obtain ⟨hh14, _, _, hBlo, _, _, _, _⟩ := hsp y (Icc s₀ s₁) s s hH1 s ⟨le_rfl, le_rfl⟩ hβsp'
  obtain ⟨⟨hN1, hN2, hN3, _, hN5⟩, hTcap, _⟩ := hH2 s ⟨le_rfl, le_rfl⟩
  have hβpos : 0 < β := lt_trans zero_lt_one (lt_of_lt_of_le hβsc1 hβsc')
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hΔpos : 0 < Δ := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβpos _)
  have hBfac : cB * β ^ pExp ρ ≤ B := by
    refine le_trans ?_ hBlo
    rw [div_eq_mul_inv, Real.mul_rpow hβpos.le (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), mul_comm]
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hBfac
  -- Basic inequalities on `N = NB.eval a`
  have hN_ge_Kc : Kconst * (1 + a) ≤ N := by
    show Kconst * (1 + a) ≤ NB.eval a
    simp only [NB, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_linear, one_mul]
    linarith [(PosPoly.oneAddPow 1024 (by norm_num) 3).eval_nonneg ha0.le,
      Nδ.eval_nonneg ha0.le, Nn.eval_nonneg ha0.le]
  have hN_ge_Kc0 : Kconst ≤ N :=
    (le_mul_of_one_le_right hKc_pos.le (by linarith : (1 : ℝ) ≤ 1 + a)).trans hN_ge_Kc
  have hN_ge_pow3 : 1024 * (1 + a) ^ 3 ≤ N := by
    show 1024 * (1 + a) ^ 3 ≤ NB.eval a
    simp only [NB, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_linear,
      PosPoly.eval_oneAddPow, one_mul]
    linarith [mul_pos hKc_pos (by linarith : (0 : ℝ) < 1 + a), Nδ.eval_nonneg ha0.le, Nn.eval_nonneg ha0.le]
  have hN_ge_Nδ : Nδ.eval a ≤ N := by
    show Nδ.eval a ≤ NB.eval a
    simp only [NB, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_linear]
    linarith [mul_pos hKc_pos (by linarith : (0 : ℝ) < 1 + 1 * a),
      (PosPoly.oneAddPow 1024 (by norm_num) 3).eval_nonneg ha0.le, Nn.eval_nonneg ha0.le]
  have hN_ge_Nn : Nn.eval a ≤ N := by
    show Nn.eval a ≤ NB.eval a
    simp only [NB, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_linear]
    linarith [mul_pos hKc_pos (by linarith : (0 : ℝ) < 1 + 1 * a),
      (PosPoly.oneAddPow 1024 (by norm_num) 3).eval_nonneg ha0.le, Nδ.eval_nonneg ha0.le]
  have hN1_le : 1 ≤ N := by
    have : (1 : ℝ) ≤ (1 + a) ^ 3 := one_le_pow₀ (by linarith)
    linarith [hN_ge_pow3]
  have ha_le_N : a ≤ N := by
    have h1 : 1 + a ≤ (1 + a) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith [hN_ge_pow3]
  have hδB_le : δB ≤ N * Δ := by
    have h1 : NδB.eval a ≤ N := by
      simp only [NδB, NB, N, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_linear,
        PosPoly.eval_oneAddPow, one_mul]
      have : (1 : ℝ) ≤ (1 + a) ^ 3 := one_le_pow₀ (by linarith)
      linarith [mul_pos hKc_pos (by linarith : (0 : ℝ) < 1 + a)]
    exact mul_le_mul_of_nonneg_right h1 hΔpos.le
  have hΔ_le_δB : Δ ≤ δB := by
    have h1 : 1 ≤ NδB.eval a := by
      simp only [NδB, PosPoly.eval_add, PosPoly.eval_const]
      linarith [Nδ.eval_nonneg ha0.le, Nn.eval_nonneg ha0.le]
    exact le_mul_of_one_le_left hΔpos.le h1
  have hNδs : N * δB ≤ 1 / 16 := by
    have h1 := hβδ β hβδ'
    have heq : N * δB = Nprod.eval a * β ^ (-(pExp ρ - 1)) := by
      simp only [N, δB, Nprod, PosPoly.eval_mul, Δ, deltaScale]
      have : 1 - pExp ρ = -(pExp ρ - 1) := by ring
      rw [this]; ring
    rw [heq]; exact h1
  -- `wf = sSup (profW '' Ici 0) = refWmax`
  set wf := sSup (profW ν β '' Ici 0) with hwf_def
  have hwf_eq : wf = refWmax canonK canonK' ν β := by
    rw [hwf_def]; unfold refWmax
    congr 1; ext r; constructor
    · rintro ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩; refine ⟨|x|, abs_nonneg x, ?_⟩
      unfold profW refW evenExt; rw [abs_abs]
  have hwf_ge : ∀ x ≥ 0, profW ν β x ≤ wf := fun x _ => by
    rw [hwf_eq]; have h := CF.hd0 x; rw [hW_eq x] at h; linarith
  -- `A0 = wf - calW β - 2 * y.h s`
  set A0 := wf - calW β - 2 * y.h s with hA0_def
  have hA0_eq : ∀ x, A0 - (wf - profW ν β x) = ys.yh ν x := fun x => by
    unfold ChartState.yh ChartState.Wh; simp only [hA0_def, ys, β, ChartTraj.state]; ring
  have hA0_bd : |A0| ≤ N := by
    have h1 : |A0| ≤ 6 := by
      rw [hA0_def, hwf_eq]
      have hw := abs_le.mp CF.hW
      have hh := abs_le.mp hh14
      rw [abs_le]; constructor <;> linarith
    have : (6 : ℝ) ≤ Kconst :=
      le_trans (by linarith [Real.exp_pos 2] : (6 : ℝ) ≤ 1024 + Real.exp 2 * 400 + 20)
        (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith [hN_ge_Kc0]
  -- `ζ = cutPoint (-C.Kc) P`, `bh = cutPoint C.Kh P`
  set ζ := cutPoint (-C.Kc) P with hζ_def
  set bh := cutPoint C.Kh P with hbh_def
  have hcut_small : (max C.Kc C.Kh + |innerC0| + 1) * a / P ≤ 1 / 4 := by
    have h1 := hβcut β hβcut'
    have ha_le : (max C.Kc C.Kh + |innerC0| + 1) * a ≤
        ((NK.mul (PosPoly.linear 1 1 one_pos zero_le_one)).add (PosPoly.const 1 one_pos)).eval a := by
      simp only [NK, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_linear, one_mul]
      have h0 : 0 ≤ max C.Kc C.Kh + |innerC0| + 1 := by positivity [C.hKc, hKh_pos]
      have h1 : (max C.Kc C.Kh + |innerC0| + 1) * a ≤ (max C.Kc C.Kh + |innerC0| + 1) * (1 + a) :=
        mul_le_mul_of_nonneg_left (by linarith) h0
      linarith
    have hβinv : P⁻¹ ≤ β ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one]; exact inv_anti₀ hβpos hPβ
    calc (max C.Kc C.Kh + |innerC0| + 1) * a / P
        = (max C.Kc C.Kh + |innerC0| + 1) * a * P⁻¹ := div_eq_mul_inv _ _
      _ ≤ ((NK.mul (PosPoly.linear 1 1 one_pos zero_le_one)).add (PosPoly.const 1 one_pos)).eval a *
            β ^ (-(1 : ℝ)) := mul_le_mul ha_le hβinv (by positivity)
              (((NK.mul (PosPoly.linear 1 1 one_pos zero_le_one)).add (PosPoly.const 1 one_pos)).eval_nonneg ha0.le)
      _ ≤ 1 / 4 := h1
  have hζ_ge : 1 / 2 ≤ ζ := by
    unfold ζ cutPoint
    have hnum : -(C.Kc * Real.log P + |innerC0|) ≤ -C.Kc * Real.log P - innerC0 := by
      linarith [le_abs_self innerC0]
    have h1 : (C.Kc * Real.log P + |innerC0|) / P ≤ 1 / 4 := by
      have hnum2 : C.Kc * Real.log P + |innerC0| ≤ (max C.Kc C.Kh + |innerC0| + 1) * a := by
        have hK : C.Kc ≤ max C.Kc C.Kh := le_max_left _ _
        have h1 : C.Kc * Real.log P ≤ max C.Kc C.Kh * a :=
          mul_le_mul hK hlogP (Real.log_nonneg hP1) (le_trans C.hKc.le hK)
        have h2 : |innerC0| ≤ |innerC0| * a := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
        linarith
      exact (div_le_div_of_nonneg_right hnum2 hP0.le).trans hcut_small
    have h2 : -(C.Kc * Real.log P + |innerC0|) / P ≤ (-C.Kc * Real.log P - innerC0) / P :=
      div_le_div_of_nonneg_right hnum hP0.le
    rw [neg_div] at h2; linarith
  have hminK_pos : 0 < min C.Kc C.Kh := lt_min C.hKc hKh_pos
  have hlogP_minK : 3 ≤ min C.Kc C.Kh * Real.log P := by
    have h1 : Real.exp (3 / min C.Kc C.Kh + 10) ≤ β :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβR'
    have h2 : 3 / min C.Kc C.Kh + 10 ≤ Real.log β := by
      have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
    have h3 : Real.log β ≤ Real.log P := Real.log_le_log hβpos hPβ
    have h4 : 3 / min C.Kc C.Kh ≤ Real.log P := by linarith
    rwa [div_le_iff₀ hminK_pos, mul_comm] at h4
  have hζ_le1 : ζ ≤ 1 := by
    unfold ζ cutPoint
    have hc0 : -2 ≤ innerC0 := by linarith [innerC0_bounds.1]
    have hKc_big : 3 ≤ C.Kc * Real.log P :=
      hlogP_minK.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.log_nonneg hP1))
    linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : -C.Kc * Real.log P - innerC0 ≤ 0) hP0.le]
  have hbh_ge1 : 1 ≤ bh := by
    unfold bh cutPoint
    have hKh_big : 3 ≤ C.Kh * Real.log P :=
      hlogP_minK.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.log_nonneg hP1))
    have hc0 : innerC0 ≤ 2 := by linarith [innerC0_bounds.2]
    linarith [div_nonneg (by linarith : 0 ≤ C.Kh * Real.log P - innerC0) hP0.le]
  have hbh_le2 : bh ≤ 2 := by
    unfold bh cutPoint
    have hnum : C.Kh * Real.log P - innerC0 ≤ (max C.Kc C.Kh + |innerC0| + 1) * a := by
      have hK : C.Kh ≤ max C.Kc C.Kh := le_max_right _ _
      have h1 : C.Kh * Real.log P ≤ max C.Kc C.Kh * a :=
        mul_le_mul hK hlogP (Real.log_nonneg hP1) (le_trans hKh_pos.le hK)
      have h2 : -innerC0 ≤ |innerC0| := neg_le.mp (neg_abs_le innerC0)
      have h3 : |innerC0| ≤ |innerC0| * a := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      linarith
    linarith [(div_le_div_of_nonneg_right hnum hP0.le).trans hcut_small]
  have hstrip : bh - ζ ≤ N / P := by
    have heq : bh - ζ = (C.Kh + C.Kc) * Real.log P / P := by
      unfold bh ζ cutPoint; field_simp; ring
    rw [heq]
    refine div_le_div_of_nonneg_right ?_ hP0.le
    have h1 : C.Kh + C.Kc ≤ Kconst := le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_left _ _))
    have h2 : (C.Kh + C.Kc) * a ≤ N := by
      calc (C.Kh + C.Kc) * a ≤ Kconst * (1 + a) :=
            mul_le_mul h1 (by linarith) ha0.le hKc_pos.le
        _ ≤ N := hN_ge_Kc
    have h3 : (C.Kh + C.Kc) * Real.log P ≤ (C.Kh + C.Kc) * a :=
      mul_le_mul_of_nonneg_left hlogP (by linarith [hKh_pos, C.hKc])
    linarith
  -- `burnΛ ρ N * (1 + P + 15) ≤ B`
  have hΛP_le_B : burnΛ (ρ : ℝ) N * (P + 16) ≤ B := by
    have hΛ_le : burnΛ (ρ : ℝ) N ≤ NΛ.eval a := by
      unfold burnΛ
      simp only [NΛ, PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_pow, PosPoly.eval_const, N]
      linarith
    have hP16 : P + 16 ≤ (1 + 4 * a) * β := by
      have h16 : (16 : ℝ) ≤ 2 * β * a := by
        have hba : 1 ≤ β * a := by
          have : (1 : ℝ) ≤ β := by linarith [hβsc1, hβsc']
          exact one_le_mul_of_one_le_of_one_le this (by linarith)
        linarith
      have h1 : P + 16 ≤ 4 * β * a := by linarith [hP2]
      have h2 : 4 * β * a ≤ (1 + 4 * a) * β := by linarith [hβpos]
      linarith
    have hprod : NΛ.eval a * (1 + 4 * a) * β ^ (-(pExp ρ - 1)) ≤ cB / 8 := by
      have h1 := hβΛ β hβΛ'
      have e : NΛa.eval a = NΛ.eval a * (1 + 4 * a) := by
        simp only [NΛa, PosPoly.eval_mul, PosPoly.eval_linear]
      rwa [e] at h1
    have hBmul : (cB / 8) * β ^ pExp ρ ≤ B := by
      have : (cB / 8) * β ^ pExp ρ ≤ cB * β ^ pExp ρ :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hβpos.le _)
      linarith [hBfac]
    have hcancel : β ^ (-(pExp ρ - 1)) * β ^ pExp ρ = β := by
      rw [← Real.rpow_add hβpos, show -(pExp ρ - 1) + pExp ρ = 1 by ring, Real.rpow_one]
    have hstep := mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hβpos.le (pExp ρ))
    rw [mul_assoc, hcancel] at hstep
    calc burnΛ (ρ : ℝ) N * (P + 16)
        ≤ NΛ.eval a * ((1 + 4 * a) * β) := mul_le_mul hΛ_le hP16 (by positivity) (NΛ.eval_nonneg ha0.le)
      _ = NΛ.eval a * (1 + 4 * a) * β := by ring
      _ ≤ cB / 8 * β ^ pExp ρ := hstep
      _ ≤ B := hBmul
  -- `2 * ys.Xi ρ C.R ≥ bh` and `-B ≤ ys.yh ν x` on `[0, 2 * Xi]`
  have hlam_le : ys.lam ρ ≤ Real.exp (-(B / 2) + calW β / 2 + 1 / 4) := by
    unfold ChartState.lam
    apply Real.exp_le_exp.mpr
    have hBeq : chartB ρ β (y.K s) = B := rfl
    change (calW β - chartB ρ β (y.K s)) / 2 + y.h s ≤ -(B / 2) + calW β / 2 + 1 / 4
    rw [hBeq]
    linarith [(abs_le.mp hh14).2]
  have h2Xi_ge : 2 * C.R * Real.exp (B / 2 - calW β / 2 - 1 / 4) ≤ 2 * ys.Xi ρ C.R := by
    unfold ChartState.Xi
    have hlam0 : 0 < ys.lam ρ := Real.exp_pos _
    rw [mul_div_assoc', le_div_iff₀ hlam0]
    calc 2 * C.R * Real.exp (B / 2 - calW β / 2 - 1 / 4) * ys.lam ρ
        ≤ 2 * C.R * Real.exp (B / 2 - calW β / 2 - 1 / 4) *
            Real.exp (-(B / 2) + calW β / 2 + 1 / 4) :=
          mul_le_mul_of_nonneg_left hlam_le (by positivity [C.hR_pos])
      _ = 2 * C.R * Real.exp 0 := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ = 2 * C.R := by rw [Real.exp_zero, mul_one]
  -- `2 * Xi ≥ bh`
  have hbh_le_2Xi : bh ≤ 2 * ys.Xi ρ C.R := by
    have hB_big : calW β + 2 * Real.log (1 / C.R + 2) + 10 ≤ B := by
      -- Since `calW β ≤ 4 * log β ≤ 4 * a ≤ P` and `B ≥ 2 * P` from `hΛP_le_B`
      have hW4 : calW β ≤ 4 * Real.log β := by
        unfold calW
        have : Real.log (Real.log β) ≤ Real.log β := by
          linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Real.log β)]
        linarith
      have hP_ge : 4 * Real.log β ≤ P := by
        have hsq : (a / 4) ^ 2 ≤ Real.exp (a / 2) := by
          have h1 := Real.add_one_le_exp (a / 4)
          have h2 := pow_le_pow_left₀ (by linarith) h1 2
          rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (a / 4) = a / 2 by ring] at h2
          have h3 : (a / 4) ^ 2 ≤ (a / 4 + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          exact h3.trans h2
        have h4a : 4 * a ≤ (a / 4) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_right (by linarith [ha50] : (64 : ℝ) ≤ a) ha0.le
          have e : (a / 4) ^ 2 = a * a / 16 := by ring
          rw [e]; linarith
        linarith [hloga, hexpP]
      have h2P : 2 * P ≤ B := by
        have hΛ2 : 2 ≤ burnΛ (ρ : ℝ) N := by
          unfold burnΛ
          have hK0 : 0 ≤ Kρ (ρ : ℝ) := Kρ_nonneg (by linarith : (1 : ℝ) ≤ ρ)
          have hsq0 : 0 ≤ (32 * Kρ (ρ : ℝ) + 4) * N ^ 2 := mul_nonneg (by linarith) (sq_nonneg N)
          linarith
        have h1 : 2 * P ≤ burnΛ (ρ : ℝ) N * (P + 16) := mul_le_mul hΛ2 (by linarith) hP0.le (by linarith)
        linarith [hΛP_le_B]
      have hR_le_P : 2 * Real.log (1 / C.R + 2) + 20 ≤ P := by
        have h1 : 2 * Real.log (1 / C.R + 2) + 20 ≤ β :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβR'
        linarith [hPβ]
      linarith
    have hexp_ge : 1 / C.R + 2 ≤ Real.exp (B / 2 - calW β / 2 - 1 / 4) := by
      have hpos : 0 < 1 / C.R + 2 := by positivity [C.hR_pos]
      rw [← Real.exp_log hpos]
      apply Real.exp_le_exp.mpr
      linarith
    have h1 : 2 ≤ 2 * C.R * (1 / C.R + 2) := by
      have hR0 := C.hR_pos
      have : 2 * C.R * (1 / C.R + 2) = 2 + 4 * C.R := by field_simp [hR0.ne']; ring
      linarith
    have h2 : 2 * C.R * (1 / C.R + 2) ≤ 2 * C.R * Real.exp (B / 2 - calW β / 2 - 1 / 4) :=
      mul_le_mul_of_nonneg_left hexp_ge (by positivity [C.hR_pos])
    linarith [hbh_le2, h2Xi_ge]
  -- Construct `BurnInputs` and apply `hbd_poly`
  -- Construct `BurnInputs` and apply `hbd_poly`
  have hN4_unif : ∀ x ∈ Icc 0 bh, χ (ys.lam ρ * x) ≠ 0 →
      √(Real.exp (profW ν β x)) * Real.exp (QBf (ρ : ℝ) B (A0 - (wf - profW ν β x))) *
        (1 + (wf - profW ν β x)) ^ 2 * Real.exp (2 * δB * (wf - profW ν β x)) ≤
      N * √(Real.exp (profW ν β x)) + 1 / P := fun x hx _ =>
    burnDensity_N4_unif (M₀ := M₀) (NδB := NδB) (N4q := N4q) hρ2 hcB hβpos ha50 hP8 hlogP
      hBpos hBfac hΔpos rfl rfl hN_ge_pow3 hN1_le hNδs hbh_le2 hΛP_le_B hwf_eq hwf_ge
      hA0_def hh14 rfl (hβN4 β hβN4') (hβN4d β hβN4d') CF hhot x hx
  have hN4y : ∀ x, 0 ≤ x → χ (ys.lam ρ * x) ≠ 0 → -B ≤ A0 - (wf - profW ν β x) :=
    burnDensity_N4y hχ hρ2 hβpos hP0 hP8 hPβ (by linarith) hΛP_le_B hh14
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβR') hA0_eq CF hhot
  -- Measurability & differentiability of `u, v, f, w0, χ`
  have hF_diff : Differentiable ℝ (F (y.τ s)) := by
    have hτ := hCtx.τ_mem s hs
    rcases eq_or_lt_of_le hτ.1 with h0 | hpos
    · have : F (y.τ s) = F₀ := funext fun X => by rw [← h0]; exact hCtx.sol.initial_F X
      rw [this]; exact hF₀.differentiable one_ne_zero
    · exact (hCtx.sol.contDiffSpace_F (y.τ s) ⟨hpos, hτ.2⟩).differentiable two_ne_zero
  have hT_diff : Differentiable ℝ (T (y.τ s)) := by
    have hτ := hCtx.τ_mem s hs
    rcases eq_or_lt_of_le hτ.1 with h0 | hpos
    · have : T (y.τ s) = T₀ := funext fun X => by rw [← h0]; exact hCtx.sol.initial_T X
      rw [this]; exact hT₀.differentiable one_ne_zero
    · exact (hCtx.sol.contDiffSpace_T (y.τ s) ⟨hpos, hτ.2⟩).differentiable two_ne_zero
  have hf_diff : Differentiable ℝ (profF ν β) := fun x => (steady_even hSP hν0 x).1.differentiableAt
  have hw_diff : Differentiable ℝ (profW ν β) := fun x => (steady_even hSP hν0 x).2.2.1.differentiableAt
  have hu_diff : Differentiable ℝ (ys.rawZu ν ρ F) := by
    unfold ChartState.rawZu
    exact ((hF_diff.comp (differentiable_id.const_mul _)).const_mul _).sub hf_diff
  have hv_diff : Differentiable ℝ (ys.rawZv ν ρ T) := by
    unfold ChartState.rawZv
    exact ((((hT_diff.comp (differentiable_id.const_mul _)).sub_const _).const_mul _).sub hw_diff).add_const _
  have hN5E_int : IntegrableOn (fun x => Real.exp (profW ν β x) * profF ν β x ^ 2 * gw a x) (Ioi 0) := by
    have hE_bd : ∀ x ≥ 0, Real.exp (profW ν β x) ≤ 2 * P ^ 2 := fun x _ => by
      have hd := CF.hd0 x; rw [hW_eq x] at hd
      have hEm := CF.hEmax; rw [hPa_eq] at hEm
      have : profW ν β x ≤ refWmax canonK canonK' ν β := by linarith
      exact (Real.exp_le_exp.mpr this).trans hEm
    have hF0_int' : IntegrableOn (fun x => profF ν β x ^ 2 * gw a x) (Ioi 0) := by
      have ha_mZero : (mZero canonK canonK' β ν).2.2.2.1 = a := rfl
      rw [ha_mZero] at hF0_int
      refine hF0_int.congr_fun (fun x hx => ?_) measurableSet_Ioi
      unfold profF; rw [abs_of_nonneg (le_of_lt hx)]
    refine (hF0_int'.const_mul (2 * P ^ 2)).mono'
      (((hw_diff.continuous.measurable.exp.mul (hf_diff.continuous.measurable.pow_const 2)).mul
        (measurable_gw' a)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (gw_pos a x).le)]
    have h1 := mul_le_mul_of_nonneg_right (hE_bd x hx.le) (mul_nonneg (sq_nonneg (profF ν β x)) (gw_pos a x).le)
    linarith [show Real.exp (profW ν β x) * profF ν β x ^ 2 * gw a x =
      Real.exp (profW ν β x) * (profF ν β x ^ 2 * gw a x) by ring]
  have hN5f_int : IntegrableOn (fun x => profF ν β x ^ 2 * gw a x) (Ioi 0) := by
    have ha_mZero : (mZero canonK canonK' β ν).2.2.2.1 = a := rfl
    rw [ha_mZero] at hF0_int
    refine hF0_int.congr_fun (fun x hx => ?_) measurableSet_Ioi
    unfold profF; rw [abs_of_nonneg (le_of_lt hx)]
  have hBI : BurnInputs (ρ : ℝ) N (burnΛ (ρ : ℝ) N) a P Δ δB B μ ν⁻¹ ζ bh (2 * ys.Xi ρ C.R) C.Jf S0
      wf A0 (ys.rawZu ν ρ F) (deriv (ys.rawZu ν ρ F)) (ys.rawZv ν ρ T) (profF ν β) (profW ν β)
      (fun x => χ (ys.lam ρ * x)) :=
    { ha1 := by linarith
      haN := ha_le_N
      hP := hP1
      hΔ := hΔpos
      hΔδ := hΔ_le_δB
      hδN := hδB_le
      hδs := hNδs
      hΛB := by
        have hΛ0 : 0 ≤ burnΛ (ρ : ℝ) N := by
          unfold burnΛ; have := Kρ_nonneg (by linarith : (1 : ℝ) ≤ ρ); positivity
        exact (le_mul_of_one_le_right hΛ0 (by linarith : (1 : ℝ) ≤ P + 16)).trans hΛP_le_B
      hμ := hμ0.le
      hL1 := by rw [one_le_inv₀ hν0]; exact hν2.le
      hL2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
      hJ := le_trans (by linarith [C.hH]) C.hJf
      hS0 := by linarith
      hea := hexpP.trans (le_mul_of_one_le_left hP0.le hN1_le)
      hμP := by
        rw [← one_div]
        have h1024 : 1024 * a ^ 3 ≤ N := by
          have h1 : a ^ 3 ≤ (1 + a) ^ 3 := pow_le_pow_left₀ ha0.le (by linarith) 3
          linarith [hN_ge_pow3]
        exact hμPL.trans h1024
      hwf := by
        rw [hwf_eq]
        have h1 : Real.exp (refWmax canonK canonK' ν β / 2) ≤ 2 * P := by
          have hsq : Real.exp (refWmax canonK canonK' ν β / 2) ^ 2 = Real.exp (refWmax canonK canonK' ν β) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          have h4 : Real.exp (refWmax canonK canonK' ν β) ≤ (2 * P) ^ 2 := by
            have hEm := CF.hEmax; rw [hPa_eq] at hEm
            have e : (2 * P) ^ 2 = 4 * P ^ 2 := by ring
            linarith [sq_nonneg P]
          exact le_of_sq_le_sq (by linarith) (by positivity)
        have h2K : (2 : ℝ) ≤ Kconst :=
          le_trans (by linarith [Real.exp_pos 2] : (2 : ℝ) ≤ 1024 + Real.exp 2 * 400 + 20)
            (le_trans (le_max_right _ _) (le_max_right _ _))
        have h2 : (2 : ℝ) ≤ N := by linarith [hN_ge_Kc0]
        exact h1.trans (mul_le_mul_of_nonneg_right h2 hP0.le)
      hA0 := hA0_bd
      hζ0 := by linarith [hζ_ge]
      hζ1 := hζ_le1
      hbh1 := hbh_ge1
      hbh2 := hbh_le2
      hstrip := hstrip
      hXe := hbh_le_2Xi
      mu := hu_diff.continuous.measurable
      mv := hv_diff.continuous.measurable
      mf := hf_diff.continuous.measurable
      mw := hw_diff.continuous.measurable
      mχ := (hχ.1.continuous.comp (continuous_const.mul continuous_id)).measurable
      hχ := fun x => hχ.2.2.1 _
      hχsupp := fun x hx => by
        apply hχ.2.2.2.2
        have hlam0 : 0 < ys.lam ρ := Real.exp_pos _
        have hx0 : 0 ≤ x := by linarith [hbh_ge1, hbh_le_2Xi]
        rw [abs_of_nonneg (mul_nonneg hlam0.le hx0)]
        unfold ChartState.Xi at hx
        rw [mul_div_assoc', div_lt_iff₀ hlam0] at hx
        linarith
      hu' := fun x _ => (hu_diff x).hasDerivAt
      hd := hwf_ge
      hf0 := fun x hx => by
        unfold profF; rw [abs_of_nonneg hx]; exact (hFA.fpos x hx).le
      N1 := fun x hx => by
        obtain ⟨hv, _, hdu, hE⟩ := hN1.2 x hx
        refine ⟨?_, ?_, hE, ?_⟩
        · have : Nn.eval a * Δ ≤ δB := mul_le_mul_of_nonneg_right
            (by simp only [NδB, PosPoly.eval_add, PosPoly.eval_const]; linarith [Nδ.eval_nonneg ha0.le]) hΔpos.le
          have hd0 : 0 ≤ 1 + (wf - profW ν β x) := by linarith [hwf_ge x hx.1]
          exact hv.trans (mul_le_mul_of_nonneg_right this hd0)
        · have hgw : gw (a * ν⁻¹) x = gwNu a ν x := by unfold gw gwNu; congr 1
          rw [hgw]
          exact hdu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hN_ge_Nn hμ0.le) hP0.le) hΔpos.le)
        · have hf_le : profF ν β x ≤ P := by
            unfold profF; rw [abs_of_nonneg hx.1]
            exact (hFA.f_envelope hx.1).1 (hx.2.trans hζ_le1)
          exact hf_le.trans (le_mul_of_one_le_left hP0.le hN1_le)
      N2 := fun x hx => by
        obtain ⟨huv, hgw, hE, hf⟩ := hN2 x hx
        exact ⟨huv.trans (mul_le_mul_of_nonneg_right hN_ge_Nn hΔpos.le),
          hgw.trans (div_le_div_of_nonneg_right hN_ge_Nn hP0.le),
          hE.trans (mul_le_mul_of_nonneg_right hN_ge_Nn (sq_nonneg P)),
          hf.trans hN_ge_Nn⟩
      N3 := fun x hx => by
        obtain ⟨hFF0, hFFb, hfb, hvl, hvu, hT0⟩ := hN3 x hx
        have hFFeq : profF ν β x + ys.rawZu ν ρ F x = ys.fullFuel ν ρ F x := by
          unfold ChartState.rawZu ChartState.fullFuel; rw [hβ_ys]; ring
        have hCsN : Cstar ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_ge_Kc0
        have hδ_le_δB : Nδ.eval a * Δ ≤ δB := mul_le_mul_of_nonneg_right
          (by simp only [NδB, PosPoly.eval_add, PosPoly.eval_const]; linarith [Nn.eval_nonneg ha0.le]) hΔpos.le
        have hQB_eq : QBf (ρ : ℝ) B (A0 - (wf - profW ν β x)) = lawQB ρ B (ys.yh ν x) := by
          rw [hA0_eq]; unfold QBf lawQB; rw [Real.rpow_natCast]
        have hFbar_mono : Cstar * a * (Nδ.eval a * Δ) ^ 2 * P ^ (-C.Jf) *
              (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(bh / x) ≤
            N * a * δB ^ 2 * P ^ (-C.Jf) * √(bh / x) /
              (Real.exp (profW ν β x) * Real.exp (QBf (ρ : ℝ) B (A0 - (wf - profW ν β x)))) := by
          rw [hQB_eq]
          have h1 : Cstar * a * (Nδ.eval a * Δ) ^ 2 ≤ N * a * δB ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hCsN ha0.le)
              (pow_le_pow_left₀ (by positivity [Nδ.eval_nonneg ha0.le]) hδ_le_δB 2)
              (sq_nonneg _) (by positivity)
          have h2 : Cstar * a * (Nδ.eval a * Δ) ^ 2 * P ^ (-C.Jf) * √(bh / x) ≤
              N * a * δB ^ 2 * P ^ (-C.Jf) * √(bh / x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hP0.le _))
              (Real.sqrt_nonneg _)
          have h3 := div_le_div_of_nonneg_right h2
            (mul_pos (Real.exp_pos (profW ν β x))
              (Real.exp_pos (lawQB ρ B (ys.yh ν x)))).le
          convert h3 using 1; unfold profEvalE; ring
        have hE_hot : P ^ 2 / (N * x ^ 2) ≤ Real.exp (profW ν β x) := by
          have hx1 : 1 ≤ x := le_trans hbh_ge1 hx.1
          obtain ⟨hlo, _⟩ := hhot x hx1
          rw [hPm_eq] at hlo
          have hEeq : profW ν β x = asmW canonK canonK' β ν (mZero canonK canonK' β ν) x := by
            unfold profW; rw [abs_of_nonneg (by linarith)]
          rw [hEeq]
          refine le_trans ?_ hlo
          refine div_le_div_of_nonneg_left (sq_nonneg P) (by positivity) ?_
          have h1x : (1 + x) ^ 2 ≤ 4 * x ^ 2 := by
            have h1 : (1 + x) ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
            calc (1 + x) ^ 2 ≤ (2 * x) ^ 2 := h1
              _ = 4 * x ^ 2 := by ring
          have h410 : 4 * 10 ^ 4 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_ge_Kc0
          calc 10 ^ 4 * (1 + x) ^ 2 ≤ 10 ^ 4 * (4 * x ^ 2) := mul_le_mul_of_nonneg_left h1x (by positivity)
            _ = (4 * 10 ^ 4) * x ^ 2 := by ring
            _ ≤ N * x ^ 2 := mul_le_mul_of_nonneg_right h410 (sq_nonneg x)
        have hcap : -((ρ : ℝ) * B) ≤ A0 - (wf - profW ν β x) + ys.rawZv ν ρ T x := by
          rw [hA0_eq]
          have hqΘ : ys.q * ys.Theta ρ = (ρ : ℝ) * B := by
            have h1 : ys.q = (ρ : ℝ) * ys.Theta ρ ^ ((ρ : ℝ) - 1) := hCtx.q_eq_rho_Theta_rpow hρ hs
            have h2 : B = ys.Theta ρ ^ (ρ : ℝ) := hCtx.B_eq_Theta_rpow hρ hs
            have hΘ0 : 0 < ys.Theta ρ := hCtx.Theta_pos hρ hs
            rw [h1, h2, mul_assoc, ← Real.rpow_add_one hΘ0.ne', sub_add_cancel]
          have heq : ys.yh ν x + ys.rawZv ν ρ T x = ys.q * (T ys.τ (ys.lam ρ * x) - ys.Theta ρ) := by
            unfold ChartState.yh ChartState.rawZv; ring
          rw [heq, mul_sub, hqΘ]
          have hqT : 0 ≤ ys.q * T ys.τ (ys.lam ρ * x) :=
            mul_nonneg (hCtx.q_pos hs).le hT0
          linarith
        have hvl' : -(Nn.eval a * (Nδ.eval a * Δ) * √(x / bh)) ≤ ys.rawZv ν ρ T x := hvl
        have hvu' : ys.rawZv ν ρ T x ≤ 2 * (Nδ.eval a * Δ) := hvu
        refine ⟨hFFeq.symm ▸ hFF0, hFFeq.symm ▸ (hFFb.trans hFbar_mono), hfb.trans hFbar_mono,
          hE_hot, ?_, hvu'.trans (by linarith), hcap⟩
        have h1 : Nn.eval a * (Nδ.eval a * Δ) * √(x / bh) ≤ N * δB * √(x / bh) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hN_ge_Nn hδ_le_δB (by positivity [Nδ.eval_nonneg ha0.le])
            (by linarith)) (Real.sqrt_nonneg _)
        linarith [hvl']
      N4 := hN4_unif
      N4y := hN4y
      N5f := hN5f_int
      N5fb := by
        have h1 : xNorm a (profF ν β) ≤ Nn.eval a * P := hN5.1
        unfold xNorm at h1
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rw [Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ =>
          mul_nonneg (sq_nonneg _) (gw_pos a x).le)] at hsq
        exact hsq.trans (pow_le_pow_left₀ (by positivity [Nn.eval_nonneg ha0.le])
          (mul_le_mul_of_nonneg_right hN_ge_Nn hP0.le) 2)
      N5E := hN5E_int
      N5Eb := by
        have h1 : xNorm a (fun x => √(profEvalE ν β x) * profF ν β x) ≤ Nn.eval a := hN5.2.1
        unfold xNorm at h1
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rw [Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ =>
          mul_nonneg (sq_nonneg _) (gw_pos a x).le)] at hsq
        have heq : ∫ x in Ioi 0, Real.exp (profW ν β x) * profF ν β x ^ 2 * gw a x =
            ∫ x in Ioi 0, (√(profEvalE ν β x) * profF ν β x) ^ 2 * gw a x := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
          rw [mul_pow, Real.sq_sqrt (show 0 ≤ profEvalE ν β x from (Real.exp_pos _).le)]; rfl
        rw [heq]
        exact hsq.trans (pow_le_pow_left₀ (Nn.eval_nonneg ha0.le) hN_ge_Nn 2)
      N5y := fun x hx hχne => by
        have h1 : |ys.yh ν x + ys.rawZv ν ρ T x| / B ≤ Nn.eval a * (1 + (wf - profW ν β x)) / B := hN5.2.2 x hx hχne
        rw [div_le_div_iff_of_pos_right hBpos] at h1
        rw [hA0_eq]
        refine ⟨h1.trans (mul_le_mul_of_nonneg_right hN_ge_Nn (by linarith [hwf_ge x hx.1])), ?_⟩
        have hd_le : wf - profW ν β x ≤ P + 15 := burnDensity_depth_le_P15 hP0 hbh_le2 hwf_eq CF hhot hx
        have hΛ0 : 0 ≤ burnΛ (ρ : ℝ) N := by
          unfold burnΛ; have := Kρ_nonneg (by linarith : (1 : ℝ) ≤ ρ); positivity
        calc burnΛ (ρ : ℝ) N * (1 + (wf - profW ν β x))
            ≤ burnΛ (ρ : ℝ) N * (P + 16) := mul_le_mul_of_nonneg_left (by linarith) hΛ0
          _ ≤ B := hΛP_le_B }
  obtain ⟨hInt, hXbd, hptbd⟩ := hbd_poly hN1_le hBI
  -- Identify `hChi` with `burnDensity`
  have hEq : ∀ x, hChi (ρ : ℝ) B A0 wf (fun x => χ (ys.lam ρ * x)) (profF ν β)
      (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) (profW ν β) x = burnDensity ν ρ χ F T ys x := fun x => by
    unfold hChi burnDensity QBf lawQB profEvalE
    dsimp only
    rw [hA0_eq x, Real.rpow_natCast, hβ_ys, hB_ys]
  simp_rw [hEq] at hInt hXbd hptbd
  have hmeas : Measurable (burnDensity ν ρ χ F T ys) := by
    have h1 : Measurable (fun x => χ (ys.lam ρ * x)) := hBI.mχ
    have h2 : Measurable (profW ν β) := hBI.mw
    have h3 : Measurable (profF ν β) := hBI.mf
    have h4 : Measurable (ys.rawZu ν ρ F) := hBI.mu
    have h5 : Measurable (ys.rawZv ν ρ T) := hBI.mv
    unfold burnDensity profEvalE lawQB ChartState.yh
    rw [hβ_ys]
    have hE : Measurable (fun x => Real.exp (profW ν β x)) := Real.continuous_exp.measurable.comp h2
    have hQB : Measurable (fun x => ys.B ρ * ((1 + (profW ν β x - ys.Wh + ys.rawZv ν ρ T x) / ((ρ : ℝ) * ys.B ρ)) ^ ρ - 1) -
        (profW ν β x - ys.Wh + ys.rawZv ν ρ T x)) :=
      (((((h2.sub_const _).add h5).div_const _).const_add 1).pow_const ρ |>.sub_const 1 |>.const_mul _).sub
        ((h2.sub_const _).add h5)
    exact (h1.mul (Real.continuous_sqrt.measurable.comp hE)).mul
      (((((h3.add h4).mul (Real.continuous_exp.measurable.comp (h5.add hQB))).sub h3).sub h4).sub (h3.mul h5))
  have hNburn_eq : Cbd * N ^ 8 = Nburn.eval a := by
    simp only [Nburn, N, PosPoly.eval_smulPos, PosPoly.eval_pow]
  rw [hNburn_eq, one_div] at hXbd hptbd
  exact ⟨hmeas, memLp_of_integrableOn_sq hmeas hInt, hXbd, hptbd⟩

/-- The nonlinear cutoff commutator `nonlinCommU / nonlinCommV` supported on `[Ξ, 2 Ξ]`. -/
noncomputable def nonlinCommU (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartState) (x : ℝ) : ℝ :=
  let Zu := y.rawZu ν ρ F
  let Zv := y.rawZv ν ρ T
  let Vu := y.cutVu ν ρ χ F
  let Vv := y.cutVv ν ρ χ T
  let chi := χ (y.lam ρ * x)
  (chi * nonlinExpOnlyU ν y.β Zu Zv x - nonlinExpOnlyU ν y.β Vu Vv x) +
    chi * (lawRemLhU ν ρ y Zu Zv x - lawRemLhU ν ρ y Vu Vv x)

noncomputable def nonlinCommV (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartState) (x : ℝ) : ℝ :=
  let Zu := y.rawZu ν ρ F
  let Zv := y.rawZv ν ρ T
  let Vu := y.cutVu ν ρ χ F
  let Vv := y.cutVv ν ρ χ T
  let chi := χ (y.lam ρ * x)
  (chi * nonlinExpOnlyV ν y.β Zu Zv x - nonlinExpOnlyV ν y.β Vu Vv x) +
    chi * (lawRemLhV ν ρ y Zu Zv x - lawRemLhV ν ρ y Vu Vv x)

/-- Exact identity decomposing `𝒩_exp(V) + χ ℒ_h(V) = 𝒩_exp(Z) - nonlinComm`. -/
lemma nonlin_V_eq_burn_sub_comm_U (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartState) (x : ℝ) :
    nonlinExpOnlyU ν y.β (y.cutVu ν ρ χ F) (y.cutVv ν ρ χ T) x +
      χ (y.lam ρ * x) * lawRemLhU ν ρ y (y.cutVu ν ρ χ F) (y.cutVv ν ρ χ T) x =
    nonlinExpU ν ρ χ F T y x - nonlinCommU ν ρ χ F T y x := by
  rw [← chi_mul_nonlin_eq_nonlinExpU]
  unfold nonlinCommU; ring

lemma nonlin_V_eq_burn_sub_comm_V (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartState) (x : ℝ) :
    nonlinExpOnlyV ν y.β (y.cutVu ν ρ χ F) (y.cutVv ν ρ χ T) x +
      χ (y.lam ρ * x) * lawRemLhV ν ρ y (y.cutVu ν ρ χ F) (y.cutVv ν ρ χ T) x =
    nonlinExpV ν ρ χ F T y x - nonlinCommV ν ρ χ F T y x := by
  rw [← chi_mul_nonlin_eq_nonlinExpV]
  unfold nonlinCommV; ring


set_option maxHeartbeats 800000 in
private lemma nonlinComm_pt_bound {ν : ℝ} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    {M₀ Nδ Nn : PosPoly} {Cstar Ccap Kexp Bmin Ξ : ℝ}
    {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ} {y : ChartTraj} {s₀ s s₁ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hρ : 2 ≤ ρ) (hχ : IsPhysCutoff C.R χ)
    (hCs : 0 < Cstar) (hCc : 0 < Ccap)
    (hCtx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) (hs : s ∈ Icc s₀ s₁)
    (hβpos : 0 < y.β s) (hKh_pos : 0 < C.Kh)
    (hKexp_eq : Kexp = 4 * (Ccap + 5) ^ ρ + 4 * (ρ : ℝ) * (Ccap + 5) + 4)
    (hBmin_1000 : (1000 : ℝ) ≤ Bmin)
    (hBmin_Cs : 100 * (Cstar + 1) + 4 * Real.log (4 * C.R + 1) + 100 ≤ Bmin)
    (ha50 : 50000 ≤ refA ν (y.β s)) (hloga : 1 ≤ Real.log (y.β s))
    (hP8 : 10 ^ 8 ≤ refP ν (y.β s)) (hPβ : y.β s ≤ refP ν (y.β s))
    (hlogP : Real.log (refP ν (y.β s)) ≤ refA ν (y.β s))
    (hBpos : 0 < (y.state s).B ρ) (hB_ge : (1 + 4 * refA ν (y.β s)) * Bmin ≤ (y.state s).B ρ)
    (hB_ge_Bmin : Bmin ≤ (y.state s).B ρ) (hcalW_le : calW (y.β s) ≤ (y.state s).B ρ / 4)
    (hh14 : |y.h s| ≤ 1 / 4)
    (hβe' : Real.exp (2 * C.Kh + 2 / C.Kh + 20) ≤ y.β s)
    (hδM_bd : ((Nδ.add Nn).mul M₀).eval (refA ν (y.β s)) * (y.β s) ^ (-(pExp ρ - 1)) ≤ 1)
    (hΞ_def : Ξ = (y.state s).Xi ρ C.R) (hΞ_pos : 0 < Ξ)
    (hΞ_le : Ξ ≤ C.R * Real.exp ((y.state s).B ρ / 2 + 1))
    (hbh_le_Ξ : cutPoint C.Kh (refP ν (y.β s)) ≤ Ξ)
    (hhot : ∀ x ≥ 1,
      Pstar (mZero canonK canonK' (y.β s) ν).2.2.2.1 ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤
        Real.exp (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x) ∧
      Real.exp (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x) ≤
        24 * Pstar (mZero canonK canonK' (y.β s) ν).2.2.2.1 ^ 2 / (1 + x) ^ 2)
    (hFA : AsmFacts canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
    (hN3 : ∀ x ∈ Icc (cutPoint C.Kh (refP ν (y.β s))) (2 * (y.state s).Xi ρ C.R),
      0 ≤ (y.state s).fullFuel ν ρ F x ∧
      (y.state s).fullFuel ν ρ F x ≤
        Cstar * refA ν (y.β s) * (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) ^ 2 *
          refP ν (y.β s) ^ (-C.Jf) *
          (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x)))⁻¹ *
          √(cutPoint C.Kh (refP ν (y.β s)) / x) ∧
      profF ν (y.β s) x ≤
        Cstar * refA ν (y.β s) * (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) ^ 2 *
          refP ν (y.β s) ^ (-C.Jf) *
          (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x)))⁻¹ *
          √(cutPoint C.Kh (refP ν (y.β s)) / x) ∧
      -(Nn.eval (refA ν (y.β s)) * (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) *
          √(x / cutPoint C.Kh (refP ν (y.β s)))) ≤ (y.state s).rawZv ν ρ T x ∧
      (y.state s).rawZv ν ρ T x ≤ 2 * (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) ∧
      0 ≤ T (y.τ s) ((y.state s).lam ρ * x))
    (hTcap : ∀ X : ℝ, 0 ≤ T (y.τ s) X ∧ T (y.τ s) X ≤ Ccap * (y.state s).Theta ρ) :
    ∀ x ∈ Icc Ξ (2 * Ξ),
      |nonlinCommU ν ρ χ F T (y.state s) x| + |nonlinCommV ν ρ χ F T (y.state s) x| ≤
        Real.exp (2 * Kexp * (y.state s).B ρ) := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hν0 : 0 < ν := by linarith
  set ys := y.state s
  set β := y.β s
  set a := refA ν β
  set P := refP ν β
  set B := ys.B ρ
  have hβ_ys : ys.β = β := rfl
  have hB_ys : ys.B ρ = B := rfl
  have hτ_ys : ys.τ = y.τ s := rfl
  have hPm_eq : Pstar (mZero canonK canonK' β ν).2.2.2.1 = P := rfl
  set Δ := deltaScale M₀ ρ a β
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hΔpos : 0 < Δ := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβpos _)
  have hKexp : 0 < Kexp := by rw [hKexp_eq]; positivity
  intro x hx
  have hx0 : 0 ≤ x := le_trans hΞ_pos.le hx.1
  have hx_hot : x ∈ Icc (cutPoint C.Kh P) (2 * Ξ) := ⟨hbh_le_Ξ.trans hx.1, hx.2⟩
  obtain ⟨hFF0, hFFb, hfb, hvl, hvu, hT0⟩ := hN3 x (by rwa [← hΞ_def])
  have hTbd := hTcap (ys.lam ρ * x)
  have hf0 : 0 ≤ profF ν β x := by unfold profF; rw [abs_of_nonneg hx0]; exact (hFA.fpos x hx0).le
  -- `1 + (yh + v) / (ρ B) = T / Θ ∈ [0, Ccap]` and `|1 + (yh + χ v) / (ρ B)| ≤ Ccap + 5`
  have hqΘ : ys.q * ys.Theta ρ = (ρ : ℝ) * B := by
    have h1 : ys.q = (ρ : ℝ) * ys.Theta ρ ^ ((ρ : ℝ) - 1) := hCtx.q_eq_rho_Theta_rpow hρ hs
    have h2 : B = ys.Theta ρ ^ (ρ : ℝ) := hCtx.B_eq_Theta_rpow hρ hs
    have hΘ0 : 0 < ys.Theta ρ := hCtx.Theta_pos hρ hs
    rw [h1, h2, mul_assoc, ← Real.rpow_add_one hΘ0.ne', sub_add_cancel]
  have hΘ0 : 0 < ys.Theta ρ := hCtx.Theta_pos hρ hs
  have hyhv_eq : 1 + (ys.yh ν x + ys.rawZv ν ρ T x) / ((ρ : ℝ) * B) =
      T (y.τ s) (ys.lam ρ * x) / ys.Theta ρ := by
    have h1 : ys.yh ν x + ys.rawZv ν ρ T x = ys.q * (T (y.τ s) (ys.lam ρ * x) - ys.Theta ρ) := by
      unfold ChartState.yh ChartState.rawZv; rw [hτ_ys]; ring
    rw [h1, mul_sub, hqΘ]
    field_simp [(mul_pos hρ0 hBpos).ne', hΘ0.ne']
    linear_combination T (y.τ s) (ys.lam ρ * x) * hqΘ
  have hyhv_abs : |ys.yh ν x + ys.rawZv ν ρ T x| ≤ (Ccap + 1) * ((ρ : ℝ) * B) := by
    have h1 : |1 + (ys.yh ν x + ys.rawZv ν ρ T x) / ((ρ : ℝ) * B)| ≤ Ccap := by
      rw [hyhv_eq, abs_of_nonneg (div_nonneg hTbd.1 hΘ0.le), div_le_iff₀ hΘ0]; exact hTbd.2
    have h2 : |(ys.yh ν x + ys.rawZv ν ρ T x) / ((ρ : ℝ) * B)| ≤ Ccap + 1 := by
      have := abs_sub (1 + (ys.yh ν x + ys.rawZv ν ρ T x) / ((ρ : ℝ) * B)) 1
      simp only [add_sub_cancel_left, abs_one] at this; linarith
    rwa [abs_div, abs_of_pos (mul_pos hρ0 hBpos), div_le_iff₀ (mul_pos hρ0 hBpos)] at h2
  -- `|ys.yh ν x| ≤ 2 * B`
  have hyh_abs : |ys.yh ν x| ≤ 2 * B := by
    have hx1 : 1 ≤ x := by
      have : 1 ≤ cutPoint C.Kh P := by
        unfold cutPoint
        have h1 : 0 ≤ C.Kh * Real.log P - innerC0 := by
          have h2 : 2 * C.Kh + 2 / C.Kh + 20 ≤ Real.log β := by
            have := Real.log_le_log (Real.exp_pos _) hβe'; rwa [Real.log_exp] at this
          have h3 : Real.log β ≤ Real.log P := Real.log_le_log hβpos hPβ
          have h4 : 2 / C.Kh ≤ Real.log P := by linarith [hKh_pos]
          have h5 : 2 ≤ C.Kh * Real.log P := by
            have := (div_le_iff₀ hKh_pos).mp h4; linarith
          linarith [innerC0_bounds.2]
        linarith [div_nonneg h1 hP0.le]
      exact this.trans hx_hot.1
    obtain ⟨hlo, hhi⟩ := hhot x hx1
    rw [hPm_eq] at hlo hhi
    have hEeq : profW ν β x = asmW canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      unfold profW; rw [abs_of_nonneg hx0]
    have hw_hi : profW ν β x ≤ Real.log 24 + 2 * Real.log P := by
      rw [hEeq]
      have := Real.log_le_log (Real.exp_pos _) hhi
      rw [Real.log_exp, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
      push_cast at this; have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + x); linarith
    have hw_lo : 2 * Real.log P - Real.log (10 ^ 4) - 2 * Real.log (1 + x) ≤ profW ν β x := by
      rw [hEeq]
      have := Real.log_le_log (by positivity) hlo
      rw [Real.log_exp, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at this
      have h104 : Real.log (10 ^ 4 : ℝ) = 4 * Real.log 10 := by rw [Real.log_pow]; norm_num
      push_cast at this; linarith
    have h1x : 1 + x ≤ (2 * C.R + 1) * Real.exp (B / 2 + 1) := by
      have h1 : 2 * Ξ ≤ 2 * C.R * Real.exp (B / 2 + 1) := by linarith [hΞ_le]
      have h2 : 1 ≤ Real.exp (B / 2 + 1) := Real.one_le_exp (by positivity)
      linarith [hx.2]
    have hlog1x : Real.log (1 + x) ≤ Real.log (2 * C.R + 1) + B / 2 + 1 := by
      have := Real.log_le_log (by linarith) h1x
      rw [Real.log_mul (by positivity [C.hR_pos]) (Real.exp_pos _).ne', Real.log_exp] at this; linarith
    have hlogR : Real.log (2 * C.R + 1) ≤ B / 4 := by
      have h1 : Real.log (2 * C.R + 1) ≤ Real.log (4 * C.R + 1) :=
        Real.log_le_log (by positivity [C.hR_pos]) (by linarith [C.hR_pos])
      have h2 : 4 * Real.log (4 * C.R + 1) ≤ B := by
        have : 100 * (Cstar + 1) + 4 * Real.log (4 * C.R + 1) + 100 ≤ Bmin := hBmin_Cs
        linarith
      linarith
    have hlog24 : Real.log (24 : ℝ) ≤ 4 := by
      have h1 : (24 : ℝ) ≤ Real.exp 4 := by have := exp_nat_ge 4; norm_num at this ⊢; linarith
      have := Real.log_le_log (by norm_num) h1; rwa [Real.log_exp] at this
    have hlog104 : Real.log (10 ^ 4 : ℝ) ≤ 10 := by
      have h1 : (10 ^ 4 : ℝ) ≤ Real.exp 10 := by have := exp_nat_ge 10; norm_num at this ⊢; linarith
      have := Real.log_le_log (by positivity) h1; rwa [Real.log_exp] at this
    have h2logP : 2 * Real.log P ≤ B / 2 := by
      have hBmin10 : (1000 : ℝ) ≤ Bmin := hBmin_1000
      have h1 : 4 * a ≤ (1 + 4 * a) * Bmin := by
        have h1a : 4 * a ≤ (1 + 4 * a) * 1 := by linarith
        exact h1a.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith : (0 : ℝ) ≤ 1 + 4 * a))
      linarith [hlogP, hB_ge]
    have hW0 : 0 ≤ calW β := by
      unfold calW
      have h1 : 1 ≤ Real.log β := by linarith
      have h2 : 0 ≤ Real.log (Real.log β) := Real.log_nonneg h1
      linarith
    have hB100 : (100 : ℝ) ≤ B := by
      have : (1000 : ℝ) ≤ Bmin := hBmin_1000
      linarith
    have hlogP0 : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
    change |profW ν β x - (calW β + 2 * y.h s)| ≤ 2 * B
    rw [abs_le]; constructor <;> linarith [hcalW_le, (abs_le.mp hh14).1, (abs_le.mp hh14).2]
  -- Bound `|v|`, `|lawQB (yh + v)|`, `|lawQB (yh + χ v)|`
  have hv_abs : |ys.rawZv ν ρ T x| ≤ ((Ccap + 1) * (ρ : ℝ) + 2) * B := by
    have := abs_sub (ys.yh ν x + ys.rawZv ν ρ T x) (ys.yh ν x)
    rw [add_sub_cancel_left] at this; linarith
  have hχ01 := hχ.2.2.1 (ys.lam ρ * x)
  have hlaw_bd : ∀ z : ℝ, |z| ≤ (Ccap + 3) * ((ρ : ℝ) * B) →
      |lawQB ρ B z| ≤ ((Ccap + 4) ^ ρ + 1 + (Ccap + 3) * (ρ : ℝ)) * B := by
    intro z hz
    unfold lawQB
    have h1 : |1 + z / ((ρ : ℝ) * B)| ≤ Ccap + 4 := by
      have hdiv : |z / ((ρ : ℝ) * B)| ≤ Ccap + 3 := by
        rw [abs_div, abs_of_pos (mul_pos hρ0 hBpos), div_le_iff₀ (mul_pos hρ0 hBpos)]; exact hz
      calc |1 + z / ((ρ : ℝ) * B)| ≤ |1| + |z / ((ρ : ℝ) * B)| := abs_add_le _ _
        _ ≤ Ccap + 4 := by rw [abs_one]; linarith
    have hpow : |(1 + z / ((ρ : ℝ) * B)) ^ ρ| ≤ (Ccap + 4) ^ ρ := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 ρ
    have hsub : |(1 + z / ((ρ : ℝ) * B)) ^ ρ - 1| ≤ (Ccap + 4) ^ ρ + 1 := by
      calc |(1 + z / ((ρ : ℝ) * B)) ^ ρ - 1| ≤ |(1 + z / ((ρ : ℝ) * B)) ^ ρ| + |1| := abs_sub _ _
        _ ≤ (Ccap + 4) ^ ρ + 1 := by rw [abs_one]; linarith
    calc |B * ((1 + z / ((ρ : ℝ) * B)) ^ ρ - 1) - z|
        ≤ |B * ((1 + z / ((ρ : ℝ) * B)) ^ ρ - 1)| + |z| := abs_sub _ _
      _ = B * |(1 + z / ((ρ : ℝ) * B)) ^ ρ - 1| + |z| := by rw [abs_mul, abs_of_pos hBpos]
      _ ≤ B * ((Ccap + 4) ^ ρ + 1) + (Ccap + 3) * ((ρ : ℝ) * B) :=
          add_le_add (mul_le_mul_of_nonneg_left hsub hBpos.le) hz
      _ = ((Ccap + 4) ^ ρ + 1 + (Ccap + 3) * (ρ : ℝ)) * B := by ring
  have hlawZ := hlaw_bd (ys.yh ν x + ys.rawZv ν ρ T x) (by
    have h1 : (Ccap + 1) * ((ρ : ℝ) * B) ≤ (Ccap + 3) * ((ρ : ℝ) * B) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hρ0.le hBpos.le)
    exact hyhv_abs.trans h1)
  have hlawV : |lawQB ρ B (ys.yh ν x + ys.cutVv ν ρ χ T x)| ≤
      ((Ccap + 4) ^ ρ + 1 + (Ccap + 3) * (ρ : ℝ)) * B := by
    apply hlaw_bd
    unfold ChartState.cutVv
    have heq : ys.yh ν x + χ (ys.lam ρ * x) * ys.rawZv ν ρ T x =
        (1 - χ (ys.lam ρ * x)) * ys.yh ν x + χ (ys.lam ρ * x) * (ys.yh ν x + ys.rawZv ν ρ T x) := by ring
    rw [heq]
    calc |(1 - χ (ys.lam ρ * x)) * ys.yh ν x + χ (ys.lam ρ * x) * (ys.yh ν x + ys.rawZv ν ρ T x)|
        ≤ |(1 - χ (ys.lam ρ * x)) * ys.yh ν x| + |χ (ys.lam ρ * x) * (ys.yh ν x + ys.rawZv ν ρ T x)| :=
          abs_add_le _ _
      _ = (1 - χ (ys.lam ρ * x)) * |ys.yh ν x| + χ (ys.lam ρ * x) * |ys.yh ν x + ys.rawZv ν ρ T x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hχ01.1]
      _ ≤ 1 * (2 * B) + 1 * ((Ccap + 1) * ((ρ : ℝ) * B)) := by
          have h1 : (1 - χ (ys.lam ρ * x)) * |ys.yh ν x| ≤ 1 * (2 * B) :=
            mul_le_mul (by linarith) hyh_abs (abs_nonneg _) zero_le_one
          have h2 : χ (ys.lam ρ * x) * |ys.yh ν x + ys.rawZv ν ρ T x| ≤ 1 * ((Ccap + 1) * ((ρ : ℝ) * B)) :=
            mul_le_mul hχ01.2 hyhv_abs (abs_nonneg _) zero_le_one
          linarith
      _ ≤ (Ccap + 3) * ((ρ : ℝ) * B) := by
          have h1 : 2 * B ≤ 2 * ((ρ : ℝ) * B) := by
            have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ ρ) hBpos.le; linarith
          linarith
  -- Bound `E x * (f x + |u x|)` using `(N3)`!
  have hE0_ge : profEvalE ν β x ≤ profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)) := by
    have hQ0 : 0 ≤ lawQB ρ B (ys.yh ν x) := by
      unfold lawQB
      rw [← Real.rpow_natCast]
      have hρB : -( (ρ : ℝ) * B ) ≤ -(2 * B) := by
        have := mul_le_mul_of_nonneg_right hρ2 hBpos.le; linarith
      exact QB_nonneg hBpos (by linarith) (by linarith [(abs_le.mp hyh_abs).1])
    have h1 : 1 ≤ Real.exp (lawQB ρ B (ys.yh ν x)) := Real.one_le_exp hQ0
    exact le_mul_of_one_le_right (Real.exp_pos (profW ν β x)).le h1
  have hE_FF : profEvalE ν β x * (profF ν β x + |ys.rawZu ν ρ F x|) ≤ 2 * Cstar * a := by
    have hδ1 : Nδ.eval a * Δ ≤ 1 := by
      have h1 := hδM_bd
      have h2 : Nδ.eval a * Δ ≤ ((Nδ.add Nn).mul M₀).eval a * β ^ (-(pExp ρ - 1)) := by
        simp only [PosPoly.eval_mul, PosPoly.eval_add, Δ, deltaScale]
        rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]
        have hadd : Nδ.eval a ≤ Nδ.eval a + Nn.eval a := by linarith [Nn.eval_nonneg ha0.le]
        have hpos : 0 ≤ M₀.eval a * β ^ (1 - pExp ρ) :=
          mul_nonneg (M₀.eval_pos ha0.le).le (Real.rpow_nonneg hβpos.le _)
        calc Nδ.eval a * (M₀.eval a * β ^ (1 - pExp ρ))
            ≤ (Nδ.eval a + Nn.eval a) * (M₀.eval a * β ^ (1 - pExp ρ)) :=
              mul_le_mul_of_nonneg_right hadd hpos
          _ = (Nδ.eval a + Nn.eval a) * M₀.eval a * β ^ (1 - pExp ρ) := by ring
      exact h2.trans h1
    have hPF : P ^ (-C.Jf) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [C.hH, C.hJf])
    have hrt : √(cutPoint C.Kh P / x) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one (lt_of_lt_of_le hΞ_pos hx.1)]; exact hx_hot.1
    have hEFbar : profEvalE ν β x * (Cstar * a * (Nδ.eval a * Δ) ^ 2 * P ^ (-C.Jf) *
        (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(cutPoint C.Kh P / x)) ≤ Cstar * a := by
      have hE0pos : 0 < profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)) :=
        mul_pos (Real.exp_pos _) (Real.exp_pos _)
      have hrat : profEvalE ν β x * (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hE0pos]; exact hE0_ge
      have hδ2 : (Nδ.eval a * Δ) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ Nδ.eval a * Δ := mul_nonneg (Nδ.eval_nonneg ha0.le) hΔpos.le
        exact (pow_le_pow_left₀ h0 hδ1 2).trans_eq (one_pow 2)
      have h1 : (Nδ.eval a * Δ) ^ 2 * P ^ (-C.Jf) * √(cutPoint C.Kh P / x) ≤ 1 := by
        have h1a : (Nδ.eval a * Δ) ^ 2 * P ^ (-C.Jf) ≤ 1 := by
          have := mul_le_mul hδ2 hPF (Real.rpow_nonneg hP0.le _) zero_le_one; linarith
        have := mul_le_mul h1a hrt (Real.sqrt_nonneg _) zero_le_one; linarith
      calc profEvalE ν β x * (Cstar * a * (Nδ.eval a * Δ) ^ 2 * P ^ (-C.Jf) *
            (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(cutPoint C.Kh P / x))
          = (Cstar * a) * ((Nδ.eval a * Δ) ^ 2 * P ^ (-C.Jf) * √(cutPoint C.Kh P / x)) *
              (profEvalE ν β x * (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹) := by ring
        _ ≤ (Cstar * a) * 1 * 1 := by
            have hA := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ Cstar * a)
            have hrat0 : 0 ≤ profEvalE ν β x * (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ :=
              mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr hE0pos.le)
            exact mul_le_mul hA hrat hrat0 (by positivity)
        _ = Cstar * a := by ring
    have hfu : profF ν β x + |ys.rawZu ν ρ F x| ≤ 2 * (Cstar * a * (Nδ.eval a * Δ) ^ 2 * P ^ (-C.Jf) *
        (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(cutPoint C.Kh P / x)) := by
      have hFFeq : profF ν β x + ys.rawZu ν ρ F x = ys.fullFuel ν ρ F x := by
        unfold ChartState.rawZu ChartState.fullFuel; rw [hβ_ys]; ring
      have hFFb' : ys.fullFuel ν ρ F x ≤ Cstar * a * (Nδ.eval a * Δ) ^ 2 * P ^ (-C.Jf) *
          (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(cutPoint C.Kh P / x) := hFFb
      have hfb' : profF ν β x ≤ Cstar * a * (Nδ.eval a * Δ) ^ 2 * P ^ (-C.Jf) *
          (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(cutPoint C.Kh P / x) := hfb
      have hu : |ys.rawZu ν ρ F x| ≤ Cstar * a * (Nδ.eval a * Δ) ^ 2 * P ^ (-C.Jf) *
          (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(cutPoint C.Kh P / x) := by
        rw [abs_le]; constructor <;> linarith [hFF0, hFFb', hfb', hf0]
      linarith [hfb', hu]
    calc profEvalE ν β x * (profF ν β x + |ys.rawZu ν ρ F x|)
        ≤ 2 * (profEvalE ν β x * (Cstar * a * (Nδ.eval a * Δ) ^ 2 * P ^ (-C.Jf) *
            (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(cutPoint C.Kh P / x))) := by
          have hE0' : 0 ≤ profEvalE ν β x := (Real.exp_pos (profW ν β x)).le
          have := mul_le_mul_of_nonneg_left hfu hE0'; linarith
      _ ≤ 2 * (Cstar * a) := by linarith
      _ = 2 * Cstar * a := by ring
  -- Combine all four pieces of `nonlinCommU` & `nonlinCommV`
  have hpiece : ∀ (u' v' : ℝ → ℝ) (z' : ℝ),
      |u' x| ≤ |ys.rawZu ν ρ F x| → |v' x| ≤ |ys.rawZv ν ρ T x| →
      |lawQB ρ B z'| ≤ ((Ccap + 4) ^ ρ + 1 + (Ccap + 3) * (ρ : ℝ)) * B →
      |profEvalE ν β x * ((profF ν β x + u' x) * Real.exp (v' x + lawQB ρ B z') -
        profF ν β x - u' x - profF ν β x * v' x)| ≤
      (2 * Cstar * a) * (Real.exp (Kexp * B) + 1 + Kexp * B) := by
    intro u' v' z' hu' hv' hlz
    have hExp_arg : v' x + lawQB ρ B z' ≤ Kexp * B := by
      have h1 : v' x ≤ ((Ccap + 1) * (ρ : ℝ) + 2) * B := le_trans (le_abs_self _) (hv'.trans hv_abs)
      have h2 : lawQB ρ B z' ≤ ((Ccap + 4) ^ ρ + 1 + (Ccap + 3) * (ρ : ℝ)) * B :=
        le_trans (le_abs_self _) hlz
      have hpow_le : (Ccap + 4) ^ ρ ≤ (Ccap + 5) ^ ρ := pow_le_pow_left₀ (by positivity) (by linarith) ρ
      have h3 : (Ccap + 1) * (ρ : ℝ) + 2 + ((Ccap + 4) ^ ρ + 1 + (Ccap + 3) * (ρ : ℝ)) ≤ Kexp := by
        rw [hKexp_eq]
        have hp0 : 0 ≤ (Ccap + 5) ^ ρ := pow_nonneg (by positivity) ρ
        have hlin1 : (Ccap + 1) * (ρ : ℝ) + (Ccap + 3) * (ρ : ℝ) ≤ 4 * (ρ : ℝ) * (Ccap + 5) := by
          have : (Ccap + 1) + (Ccap + 3) ≤ 4 * (Ccap + 5) := by linarith
          have := mul_le_mul_of_nonneg_right this hρ0.le
          linarith
        linarith
      have hsum : v' x + lawQB ρ B z' ≤ ((Ccap + 1) * (ρ : ℝ) + 2 + ((Ccap + 4) ^ ρ + 1 + (Ccap + 3) * (ρ : ℝ))) * B := by
        linarith
      exact hsum.trans (mul_le_mul_of_nonneg_right h3 hBpos.le)
    have hv_leK : |v' x| ≤ Kexp * B := by
      have h1 : (Ccap + 1) * (ρ : ℝ) + 2 ≤ Kexp := by
        rw [hKexp_eq]
        have hp0 : 0 ≤ (Ccap + 5) ^ ρ := pow_nonneg (by positivity) ρ
        have hlin1 : (Ccap + 1) * (ρ : ℝ) ≤ 4 * (ρ : ℝ) * (Ccap + 5) := by
          have := mul_le_mul_of_nonneg_right (by linarith : Ccap + 1 ≤ 4 * (Ccap + 5)) hρ0.le
          linarith
        linarith
      exact hv'.trans (hv_abs.trans (mul_le_mul_of_nonneg_right h1 hBpos.le))
    have hfu' : |profF ν β x + u' x| ≤ profF ν β x + |ys.rawZu ν ρ F x| :=
      (abs_add_le _ _).trans (by rw [abs_of_nonneg hf0]; linarith)
    have hbr : |(profF ν β x + u' x) * Real.exp (v' x + lawQB ρ B z') - profF ν β x - u' x - profF ν β x * v' x| ≤
        (profF ν β x + |ys.rawZu ν ρ F x|) * (Real.exp (Kexp * B) + 1 + Kexp * B) := by
      have e : (profF ν β x + u' x) * Real.exp (v' x + lawQB ρ B z') - profF ν β x - u' x - profF ν β x * v' x =
          (profF ν β x + u' x) * Real.exp (v' x + lawQB ρ B z') - (profF ν β x + u' x) - profF ν β x * v' x := by ring
      rw [e]
      have h1 : |(profF ν β x + u' x) * Real.exp (v' x + lawQB ρ B z')| ≤
          (profF ν β x + |ys.rawZu ν ρ F x|) * Real.exp (Kexp * B) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul hfu' (Real.exp_le_exp.mpr hExp_arg) (Real.exp_pos _).le (by linarith [abs_nonneg (ys.rawZu ν ρ F x)])
      have h2 : |profF ν β x * v' x| ≤ (profF ν β x + |ys.rawZu ν ρ F x|) * (Kexp * B) := by
        rw [abs_mul, abs_of_nonneg hf0]
        exact mul_le_mul (by linarith [abs_nonneg (ys.rawZu ν ρ F x)]) hv_leK (abs_nonneg _) (by positivity)
      calc |(profF ν β x + u' x) * Real.exp (v' x + lawQB ρ B z') - (profF ν β x + u' x) - profF ν β x * v' x|
          ≤ |(profF ν β x + u' x) * Real.exp (v' x + lawQB ρ B z') - (profF ν β x + u' x)| + |profF ν β x * v' x| := abs_sub _ _
        _ ≤ |(profF ν β x + u' x) * Real.exp (v' x + lawQB ρ B z')| + |profF ν β x + u' x| + |profF ν β x * v' x| := by
            linarith [abs_sub ((profF ν β x + u' x) * Real.exp (v' x + lawQB ρ B z')) (profF ν β x + u' x)]
        _ ≤ _ := by linarith
    rw [abs_mul, abs_of_pos (show 0 < profEvalE ν β x from Real.exp_pos _)]
    calc profEvalE ν β x * |(profF ν β x + u' x) * Real.exp (v' x + lawQB ρ B z') - profF ν β x - u' x - profF ν β x * v' x|
        ≤ profEvalE ν β x * ((profF ν β x + |ys.rawZu ν ρ F x|) * (Real.exp (Kexp * B) + 1 + Kexp * B)) :=
          mul_le_mul_of_nonneg_left hbr (Real.exp_pos _).le
      _ = (profEvalE ν β x * (profF ν β x + |ys.rawZu ν ρ F x|)) * (Real.exp (Kexp * B) + 1 + Kexp * B) := by ring
      _ ≤ (2 * Cstar * a) * (Real.exp (Kexp * B) + 1 + Kexp * B) :=
          mul_le_mul_of_nonneg_right hE_FF (by positivity)
  -- Rewrite `nonlinCommU` as `χ * (Nexp+Lh)(Z) - (Nexp+χ Lh)(V)` and bound each of the 3 terms!
  have hV_only : |nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x| ≤
      (2 * Cstar * a) * (Real.exp (Kexp * B) + 1 + Kexp * B) := by
    have h1 : nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x =
        -(profEvalE ν β x * ((profF ν β x + ys.cutVu ν ρ χ F x) * Real.exp (ys.cutVv ν ρ χ T x + lawQB ρ B 0) -
          profF ν β x - ys.cutVu ν ρ χ F x - profF ν β x * ys.cutVv ν ρ χ T x)) := by
      unfold nonlinExpOnlyU lawQB
      simp only [zero_div, add_zero, one_pow, sub_self, mul_zero]
      ring
    rw [h1, abs_neg]
    refine hpiece (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) 0 ?_ ?_ ?_
    · unfold ChartState.cutVu; rw [abs_mul, abs_of_nonneg hχ01.1]
      exact (mul_le_mul_of_nonneg_right hχ01.2 (abs_nonneg _)).trans_eq (one_mul _)
    · unfold ChartState.cutVv; rw [abs_mul, abs_of_nonneg hχ01.1]
      exact (mul_le_mul_of_nonneg_right hχ01.2 (abs_nonneg _)).trans_eq (one_mul _)
    · unfold lawQB; simp; positivity
  have hZ_full : |nonlinExpOnlyU ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x +
      lawRemLhU ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x| ≤
      (2 * Cstar * a) * (Real.exp (Kexp * B) + 1 + Kexp * B) := by
    rw [← hβ_ys, nonlinExpOnlyU_add_lawRemLhU, hβ_ys, hB_ys, abs_neg]
    exact hpiece (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) (ys.yh ν x + ys.rawZv ν ρ T x) le_rfl le_rfl hlawZ
  have hV_full : |nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x +
      lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x| ≤
      (2 * Cstar * a) * (Real.exp (Kexp * B) + 1 + Kexp * B) := by
    rw [← hβ_ys, nonlinExpOnlyU_add_lawRemLhU, hβ_ys, hB_ys, abs_neg]
    refine hpiece (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) (ys.yh ν x + ys.cutVv ν ρ χ T x) ?_ ?_ hlawV
    · unfold ChartState.cutVu; rw [abs_mul, abs_of_nonneg hχ01.1]
      exact (mul_le_mul_of_nonneg_right hχ01.2 (abs_nonneg _)).trans_eq (one_mul _)
    · unfold ChartState.cutVv; rw [abs_mul, abs_of_nonneg hχ01.1]
      exact (mul_le_mul_of_nonneg_right hχ01.2 (abs_nonneg _)).trans_eq (one_mul _)
  have hU_eq : nonlinCommU ν ρ χ F T ys x =
      χ (ys.lam ρ * x) * (nonlinExpOnlyU ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x +
        lawRemLhU ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x) -
      χ (ys.lam ρ * x) * (nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x +
        lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) -
      (1 - χ (ys.lam ρ * x)) * nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x := by
    unfold nonlinCommU; dsimp only; rw [hβ_ys]; ring
  have hV_eq : nonlinCommV ν ρ χ F T ys x = -(ν⁻¹) * nonlinCommU ν ρ χ F T ys x := by
    unfold nonlinCommU nonlinCommV nonlinExpOnlyU nonlinExpOnlyV lawRemLhU lawRemLhV; ring
  have hU_bd : |nonlinCommU ν ρ χ F T ys x| ≤ 3 * (2 * Cstar * a) * (Real.exp (Kexp * B) + 1 + Kexp * B) := by
    rw [hU_eq]
    have h1 : |χ (ys.lam ρ * x) * (nonlinExpOnlyU ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x +
        lawRemLhU ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x)| ≤
        (2 * Cstar * a) * (Real.exp (Kexp * B) + 1 + Kexp * B) := by
      rw [abs_mul, abs_of_nonneg hχ01.1]
      exact (mul_le_mul_of_nonneg_right hχ01.2 (abs_nonneg _)).trans (by rw [one_mul]; exact hZ_full)
    have h2 : |χ (ys.lam ρ * x) * (nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x +
        lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x)| ≤
        (2 * Cstar * a) * (Real.exp (Kexp * B) + 1 + Kexp * B) := by
      rw [abs_mul, abs_of_nonneg hχ01.1]
      exact (mul_le_mul_of_nonneg_right hχ01.2 (abs_nonneg _)).trans (by rw [one_mul]; exact hV_full)
    have h3 : |(1 - χ (ys.lam ρ * x)) * nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x| ≤
        (2 * Cstar * a) * (Real.exp (Kexp * B) + 1 + Kexp * B) := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact (mul_le_mul_of_nonneg_right (by linarith : 1 - χ (ys.lam ρ * x) ≤ 1) (abs_nonneg _)).trans
        (by rw [one_mul]; exact hV_only)
    have htri1 := abs_sub (χ (ys.lam ρ * x) * (nonlinExpOnlyU ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x +
        lawRemLhU ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x) -
      χ (ys.lam ρ * x) * (nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x +
        lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x))
      ((1 - χ (ys.lam ρ * x)) * nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x)
    have htri2 := abs_sub (χ (ys.lam ρ * x) * (nonlinExpOnlyU ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x +
        lawRemLhU ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x))
      (χ (ys.lam ρ * x) * (nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x +
        lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x))
    linarith
  have hV_bd : |nonlinCommV ν ρ χ F T ys x| ≤ 2 * |nonlinCommU ν ρ χ F T ys x| := by
    rw [hV_eq, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hν0)]
    have : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have hsum : |nonlinCommU ν ρ χ F T ys x| + |nonlinCommV ν ρ χ F T ys x| ≤
      18 * Cstar * a * (3 * Real.exp (Kexp * B)) := by
    have hlin : Real.exp (Kexp * B) + 1 + Kexp * B ≤ 3 * Real.exp (Kexp * B) := by
      have := Real.add_one_le_exp (Kexp * B); linarith [Real.exp_pos (Kexp * B)]
    have h1 : 3 * (3 * (2 * Cstar * a) * (Real.exp (Kexp * B) + 1 + Kexp * B)) ≤
        18 * Cstar * a * (3 * Real.exp (Kexp * B)) := by
      have := mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ 18 * Cstar * a)
      linarith
    linarith [hU_bd, hV_bd]
  refine hsum.trans ?_
  have hpref : 54 * Cstar * a ≤ Real.exp (Kexp * B) := by
    have h1 : 54 * Cstar * a ≤ B := by
      have hBm : 100 * (Cstar + 1) ≤ Bmin :=
        le_trans (by linarith [Real.log_nonneg (by linarith [C.hR_pos] : (1 : ℝ) ≤ 4 * C.R + 1)]) hBmin_Cs
      have h1a : 54 * Cstar * a ≤ (1 + 4 * a) * (100 * (Cstar + 1)) := by
        have hcs : 54 * Cstar ≤ 400 * (Cstar + 1) := by linarith
        have ha1 : 54 * Cstar * a ≤ 400 * (Cstar + 1) * a := mul_le_mul_of_nonneg_right hcs ha0.le
        have h0 : 0 ≤ 100 * (Cstar + 1) := by linarith
        linarith
      have h1b : (1 + 4 * a) * (100 * (Cstar + 1)) ≤ (1 + 4 * a) * Bmin :=
        mul_le_mul_of_nonneg_left hBm (by linarith)
      linarith [hB_ge]
    have h2 : B ≤ Kexp * B := by
      have hK1 : 1 ≤ Kexp := by
        rw [hKexp_eq]
        have h1 : 0 ≤ (Ccap + 5) ^ ρ := by positivity
        have h2 : 0 ≤ (ρ : ℝ) * (Ccap + 5) := by positivity
        linarith
      exact le_mul_of_one_le_left hBpos.le hK1
    linarith [Real.add_one_le_exp (Kexp * B)]
  calc 18 * Cstar * a * (3 * Real.exp (Kexp * B))
      = (54 * Cstar * a) * Real.exp (Kexp * B) := by ring
    _ ≤ Real.exp (Kexp * B) * Real.exp (Kexp * B) :=
        mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
    _ = Real.exp (2 * Kexp * B) := by rw [← Real.exp_add]; congr 1; ring

set_option maxHeartbeats 600000 in
private lemma nonlinComm_x2_of_pt {ν : ℝ} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    {F T : ℝ → ℝ → ℝ} {ys : ChartState} {a P B H' Cstar Kexp Bmin Ξ : ℝ}
    (ha50 : 50000 ≤ a) (hP0 : 0 < P) (hlogP : Real.log P ≤ a)
    (hBpos : 0 < B) (hH' : 0 ≤ H') (hCs : 0 < Cstar) (hKexp : 0 < Kexp)
    (hB_ge : (1 + 4 * a) * Bmin ≤ B) (hB_ge_Bmin : Bmin ≤ B)
    (hBmin_CR : 16 * (20 * Kexp + 2 * H' + 40) / C.R ^ 2 + 100 ≤ Bmin)
    (hBmin_Cs : 100 * (Cstar + 1) + 4 * Real.log (4 * C.R + 1) + 100 ≤ Bmin)
    (hBmin_1000 : (1000 : ℝ) ≤ Bmin)
    (hΞ_pos : 0 < Ξ) (hΞ_ge : C.R * Real.exp (B / 4) ≤ Ξ) (hΞ_le : Ξ ≤ C.R * Real.exp (B / 2 + 1))
    (hsupp : ∀ x ≥ 0, (x < Ξ ∨ 2 * Ξ < x) →
      nonlinCommU ν ρ χ F T ys x = 0 ∧ nonlinCommV ν ρ χ F T ys x = 0)
    (hpt : ∀ x ∈ Icc Ξ (2 * Ξ),
      |nonlinCommU ν ρ χ F T ys x| + |nonlinCommV ν ρ χ F T ys x| ≤ Real.exp (2 * Kexp * B))
    (hU_mem : MemLp (fun x => (nonlinCommU ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a))
    (hV_mem : MemLp (fun x => (nonlinCommV ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a)) :
    x2Norm a (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys) ≤ P ^ (-H' - 4) := by
  have ha0 : 0 < a := by linarith
  have hIntUV : IntegrableOn (fun x =>
      (nonlinCommU ν ρ χ F T ys x ^ 2 + nonlinCommV ν ρ χ F T ys x ^ 2) * gw a x) (Ioi 0) :=
    ((integrableOn_sq_of_memLp hU_mem).add (integrableOn_sq_of_memLp hV_mem)).congr_fun
      (fun x _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hgw_bd : ∀ x ∈ Icc Ξ (2 * Ξ), gw a x ≤ Real.exp (-(a * C.R ^ 2 * Real.exp (B / 2) / 2)) := by
    intro x hx
    unfold gw; apply Real.exp_le_exp.mpr
    have hxsq : C.R ^ 2 * Real.exp (B / 2) ≤ x ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity [C.hR_pos]) (hΞ_ge.trans hx.1) 2
      rw [mul_pow, ← Real.exp_nat_mul] at h1
      have e : ((2 : ℕ) : ℝ) * (B / 4) = B / 2 := by ring
      rwa [e] at h1
    have hmul := mul_le_mul_of_nonneg_left hxsq ha0.le
    linarith
  have hind : IntegrableOn
      ((Icc Ξ (2 * Ξ)).indicator (fun _ =>
        Real.exp (4 * Kexp * B) * Real.exp (-(a * C.R ^ 2 * Real.exp (B / 2) / 2)))) (Ioi 0) :=
    (int_indicator_Icc (by positivity) (by linarith)).1
  have hpt_sq : ∀ x ∈ Ioi (0 : ℝ),
      (nonlinCommU ν ρ χ F T ys x ^ 2 + nonlinCommV ν ρ χ F T ys x ^ 2) * gw a x ≤
      (Icc Ξ (2 * Ξ)).indicator (fun _ =>
        Real.exp (4 * Kexp * B) * Real.exp (-(a * C.R ^ 2 * Real.exp (B / 2) / 2))) x := by
    intro x hx
    by_cases hmem : x ∈ Icc Ξ (2 * Ξ)
    · rw [Set.indicator_of_mem hmem]
      have hsum := hpt x hmem
      have hsq : nonlinCommU ν ρ χ F T ys x ^ 2 + nonlinCommV ν ρ χ F T ys x ^ 2 ≤
          Real.exp (4 * Kexp * B) := by
        have h1 : nonlinCommU ν ρ χ F T ys x ^ 2 + nonlinCommV ν ρ χ F T ys x ^ 2 ≤
            (|nonlinCommU ν ρ χ F T ys x| + |nonlinCommV ν ρ χ F T ys x|) ^ 2 := by
          rw [add_sq, sq_abs, sq_abs]
          have h0 : 0 ≤ 2 * |nonlinCommU ν ρ χ F T ys x| * |nonlinCommV ν ρ χ F T ys x| := by positivity
          linarith
        have h2 := pow_le_pow_left₀ (by positivity) hsum 2
        rw [← Real.exp_nat_mul] at h2
        exact h1.trans (h2.trans_eq (by congr 1; ring))
      exact mul_le_mul hsq (hgw_bd x hmem) (gw_pos a x).le (Real.exp_pos _).le
    · rw [Set.indicator_of_notMem hmem]
      have hnot : x < Ξ ∨ 2 * Ξ < x := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hmem; exact hmem
      obtain ⟨h1, h2⟩ := hsupp x (le_of_lt hx) hnot
      rw [h1, h2]; simp
  have hI_le : ∫ x in Ioi 0,
        (nonlinCommU ν ρ χ F T ys x ^ 2 + nonlinCommV ν ρ χ F T ys x ^ 2) * gw a x ≤
      Real.exp (4 * Kexp * B) * Real.exp (-(a * C.R ^ 2 * Real.exp (B / 2) / 2)) * Ξ := by
    have h1 := setIntegral_mono_on hIntUV hind measurableSet_Ioi hpt_sq
    have h2 := (int_indicator_Icc (c := Real.exp (4 * Kexp * B) *
      Real.exp (-(a * C.R ^ 2 * Real.exp (B / 2) / 2))) (p := Ξ) (q := 2 * Ξ)
      (by positivity) (by linarith)).2
    rw [show 2 * Ξ - Ξ = Ξ by ring] at h2
    exact h1.trans h2
  -- Combine exponents: `Ξ ≤ C.R * exp(B / 2 + 1) ≤ exp(B)` and `a * C.R^2 * exp(B / 2) / 2` dominates all!
  have hΞ_exp : Ξ ≤ Real.exp B := by
    have hR : C.R ≤ Real.exp (B / 4) := by
      have h1 : Real.log (4 * C.R + 1) ≤ B / 4 := by
        have : 100 * (Cstar + 1) + 4 * Real.log (4 * C.R + 1) + 100 ≤ Bmin := hBmin_Cs
        linarith
      have := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (by positivity [C.hR_pos])] at this; linarith [C.hR_pos]
    have hB4 : (4 : ℝ) ≤ B := by
      have : (1000 : ℝ) ≤ Bmin := hBmin_1000; linarith
    calc Ξ ≤ C.R * Real.exp (B / 2 + 1) := hΞ_le
      _ ≤ Real.exp (B / 4) * Real.exp (B / 2 + 1) := mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le
      _ = Real.exp (3 * B / 4 + 1) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp B := Real.exp_le_exp.mpr (by linarith)
  have hdom : 4 * Kexp * B + B + 2 * (H' + 4) * Real.log P ≤ a * C.R ^ 2 * Real.exp (B / 2) / 2 := by
    have he : B ^ 2 / 8 ≤ Real.exp (B / 2) := by
      have h := Real.add_one_le_exp (B / 4)
      have hsq := pow_le_pow_left₀ (by positivity) h 2
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (B / 4) = B / 2 by ring] at hsq
      have hsq2 : (B / 4 + 1) ^ 2 = B ^ 2 / 16 + B / 2 + 1 := by ring
      have hB4 : 4 ≤ B := by
        have : (1000 : ℝ) ≤ Bmin := hBmin_1000; linarith
      --Wait: B^2 / 16 is `B^2 / 16`, NOT `B^2 / 8`! Use `(B / 4 + 1)^2 ≥ B^2 / 16`, or `B^2 / 16 ≤ Real.exp (B / 2)`! Wait: `(B / 4)^2 = B^2 / 16`, let's use `(B / 6)^3` or just use `B^2 / 16` since `16 * ...` has factor 16!
      have hcube : B ^ 2 / 8 ≤ Real.exp (B / 2) := by
        have h3 := Real.add_one_le_exp (B / 6)
        have h3p := pow_le_pow_left₀ (by positivity) h3 3
        rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (B / 6) = B / 2 by ring] at h3p
        have h3a : (B / 6) ^ 3 ≤ (B / 6 + 1) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        have hB30 : 27 ≤ B := by
          have : (1000 : ℝ) ≤ Bmin := hBmin_1000; linarith
        have h3b : B ^ 2 / 8 ≤ (B / 6) ^ 3 := by
          have h1 := mul_le_mul_of_nonneg_right hB30 (sq_nonneg B)
          have e1 : (B / 6) ^ 3 = B * B ^ 2 / 216 := by ring
          rw [e1]; linarith
        exact h3b.trans (h3a.trans h3p)
      exact hcube
    have hB_CR : 16 * (20 * Kexp + 2 * H' + 40) ≤ C.R ^ 2 * B := by
      have hle : 16 * (20 * Kexp + 2 * H' + 40) / C.R ^ 2 + 100 ≤ Bmin := hBmin_CR
      have := mul_le_mul_of_nonneg_left (le_trans (by linarith : 16 * (20 * Kexp + 2 * H' + 40) / C.R ^ 2 ≤ Bmin) hB_ge_Bmin) (sq_nonneg C.R)
      rw [mul_div_cancel₀ _ (sq_pos_of_pos C.hR_pos).ne'] at this; linarith
    have h1 : (20 * Kexp + 2 * H' + 40) * B ≤ C.R ^ 2 * (B ^ 2 / 8) / 2 := by
      have h1a := mul_le_mul_of_nonneg_right hB_CR hBpos.le
      have e : C.R ^ 2 * B * B = 16 * (C.R ^ 2 * (B ^ 2 / 8) / 2) := by ring
      linarith
    have h2 : C.R ^ 2 * (B ^ 2 / 8) / 2 ≤ a * C.R ^ 2 * Real.exp (B / 2) / 2 := by
      have h2a : C.R ^ 2 * (B ^ 2 / 8) ≤ C.R ^ 2 * Real.exp (B / 2) :=
        mul_le_mul_of_nonneg_left he (sq_nonneg C.R)
      have h2b : C.R ^ 2 * Real.exp (B / 2) ≤ a * (C.R ^ 2 * Real.exp (B / 2)) :=
        le_mul_of_one_le_left (mul_nonneg (sq_nonneg C.R) (Real.exp_pos _).le) (by linarith : (1 : ℝ) ≤ a)
      linarith
    have hlogP_le : Real.log P ≤ B := by
      have hBm : (1000 : ℝ) ≤ Bmin := hBmin_1000
      have ha_le_B : a ≤ B := by
        have h1a : a ≤ (1 + 4 * a) * Bmin := by
          have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ Bmin) (by linarith [ha50] : 0 ≤ 1 + 4 * a)
          linarith [ha50]
        exact h1a.trans hB_ge
      linarith [hlogP]
    have hH_mul : 2 * (H' + 4) * Real.log P ≤ (2 * H' + 8) * B :=
      (mul_le_mul_of_nonneg_left hlogP_le (by linarith)).trans_eq (by ring)
    have hcoef : (4 * Kexp + 1 + (2 * H' + 8)) * B ≤ (20 * Kexp + 2 * H' + 40) * B :=
      mul_le_mul_of_nonneg_right (by linarith) hBpos.le
    linarith
  have hI_exp : ∫ x in Ioi 0,
        (nonlinCommU ν ρ χ F T ys x ^ 2 + nonlinCommV ν ρ χ F T ys x ^ 2) * gw a x ≤
      (P ^ (-H' - 4)) ^ 2 := by
    calc _ ≤ Real.exp (4 * Kexp * B) * Real.exp (-(a * C.R ^ 2 * Real.exp (B / 2) / 2)) * Real.exp B :=
          hI_le.trans (mul_le_mul_of_nonneg_left hΞ_exp (by positivity))
      _ = Real.exp (4 * Kexp * B + B - a * C.R ^ 2 * Real.exp (B / 2) / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(2 * (H' + 4) * Real.log P)) := Real.exp_le_exp.mpr (by linarith)
      _ = (P ^ (-H' - 4)) ^ 2 := by
          rw [Real.rpow_def_of_pos hP0, ← Real.exp_nat_mul]; congr 1; ring
  unfold x2Norm
  calc √(∫ x in Ioi 0, (nonlinCommU ν ρ χ F T ys x ^ 2 + nonlinCommV ν ρ χ F T ys x ^ 2) * gw a x)
      ≤ √((P ^ (-H' - 4)) ^ 2) := Real.sqrt_le_sqrt hI_exp
    _ = P ^ (-H' - 4) := Real.sqrt_sq (Real.rpow_nonneg hP0.le _)

set_option maxHeartbeats 800000 in
/-- **Single-time super-exponential smallness of the nonlinear cutoff commutator `nonlinComm`**
on the annulus `[Ξ, 2 Ξ]`: `x2Norm a nonlinCommU nonlinCommV ≤ P ^ (-H' - 4)`. -/
lemma nonlinComm_x2_small {ν : ℝ} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ)
    (hCs : 0 < Cstar) (_hS0 : 4 ≤ S0) (hCc : 0 < Ccap) (hH' : 0 ≤ H') :
    ∃ β₁ : ℝ, 1 < β₁ ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        s ∈ Icc s₀ s₁ → β₁ ≤ y.β s →
        ChartGaugeH1On ν ρ C.Kminus C.Kplus M₀ Ng y (Icc s₀ s₁) s s →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s s →
        let ys := y.state s
        let a := ys.a ν
        let P := ys.P ν
        Measurable (nonlinCommU ν ρ χ F T ys) ∧
        Measurable (nonlinCommV ν ρ χ F T ys) ∧
        MemLp (fun x => (nonlinCommU ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) ∧
        MemLp (fun x => (nonlinCommV ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) ∧
        x2Norm a (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys) ≤ P ^ (-H' - 4) := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hν0 : 0 < ν := by linarith
  have hνIcc : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hp1 : 1 < pExp ρ := pExp_gt_one hρ
  obtain ⟨βsc, hβsc1, hsc⟩ := ref_profile_scales hν1 hν2
  obtain ⟨βc, hcold⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βt, htherm⟩ := thermal_shapes canonColdFamily
  obtain ⟨βst, hst⟩ := steady_profile_family canonColdFamily
  obtain ⟨βA, hAsm⟩ := asm_facts canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨_, _, _, βsp, _, hsp⟩ := chart_speed_bounds_explicit hν1 hν2 hρ hpν
    C.hKminus_pos C.hKmp M₀ Ng
  have hKp_pos : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  let cB : ℝ := ((ρ : ℝ) * C.Kplus) ^ (-pExp ρ)
  have hcB : 0 < cB := Real.rpow_pos_of_pos (mul_pos hρ0 hKp_pos) _
  let Kexp : ℝ := 4 * (Ccap + 5) ^ ρ + 4 * (ρ : ℝ) * (Ccap + 5) + 4
  have hKexp : 0 < Kexp := by positivity
  -- Need `B` large enough that `C.R^2 * exp(B / 2) ≥ 20 * Kexp * B + (2 * H' + 20) * B`
  -- Wait: for large `B`, `exp(B / 2) ≥ (B / 2)^2 / 2 = B^2 / 8` beats ANY linear function `C_L * B`!
  let Bmin : ℝ := max (16 * (20 * Kexp + 2 * H' + 40) / C.R ^ 2 + 100)
    (max (100 * (Cstar + 1) + 4 * Real.log (4 * C.R + 1) + 100) 1000)
  let NδM : PosPoly := (Nδ.add Nn).mul M₀
  obtain ⟨βδ, hβδ⟩ := eventually_poly_rpow_neg_le hν1 hν2 (sub_pos.mpr hp1) one_pos NδM
  obtain ⟨βB, hβB⟩ := eventually_poly_rpow_neg_le hν1 hν2 (by linarith : (0 : ℝ) < pExp ρ)
    (show 0 < cB / Bmin by positivity) (PosPoly.linear 1 4 one_pos (by norm_num))
  let β₁ : ℝ := max (max (max βsc βc) (max βt βst))
    (max (max βA βZ) (max (max βsp βδ) (max βB (Real.exp (2 * C.Kh + 2 / C.Kh + 20)))))
  refine ⟨β₁, lt_of_lt_of_le hβsc1
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)), ?_⟩
  intro F₀ T₀ F T τmax y s₀ s s₁ hCtx hs hβs hH1 hH2
  have hL1 := le_trans (le_max_left _ _) hβs
  have hR1 := le_trans (le_max_right _ _) hβs
  have hβsc' : βsc ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL1
  have hβc' : βc ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL1
  have hβt' : βt ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL1
  have hβst' : βst ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL1
  have hβA' : βA ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR1
  have hβZ' : βZ ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR1
  have hRR := le_trans (le_max_right _ _) hR1
  have hβsp' : βsp ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRR
  have hβδ' : βδ ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRR
  have hβB' : βB ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hRR
  have hβe' : Real.exp (2 * C.Kh + 2 / C.Kh + 20) ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hRR
  have hKh_pos : 0 < C.Kh := by linarith [C.hKf, C.hKh]
  set ys := y.state s
  set β := y.β s
  set a := refA ν β
  set P := refP ν β
  set B := ys.B ρ
  have hβ_ys : ys.β = β := rfl
  have hB_ys : ys.B ρ = B := rfl
  have hτ_ys : ys.τ = y.τ s := rfl
  have hPm_eq : Pstar (mZero canonK canonK' β ν).2.2.2.1 = P := rfl
  set Δ := deltaScale M₀ ρ a β
  obtain ⟨ha50, hloga, ha3, hlog6, hP8, hPβ, hP2, _, _, hlogP, _, _, _, _, _⟩ := hsc β hβsc'
  have CF := hcold β hβc' ν hνIcc
  obtain ⟨_, _, hhot⟩ := htherm β hβt' ν hνIcc
  have hSP := hst β hβst' ν hνIcc
  obtain ⟨hy, hZ2⟩ := hZ β hβZ' ν hνIcc
  have hFA := hAsm β hβA' ν hνIcc _ hy hZ2
  obtain ⟨hh14, _, _, hBlo, _, _, _, _⟩ := hsp y (Icc s₀ s₁) s s hH1 s ⟨le_rfl, le_rfl⟩ hβsp'
  obtain ⟨⟨_, _, hN3, _, _⟩, hTcap, _⟩ := hH2 s ⟨le_rfl, le_rfl⟩
  have hβpos : 0 < β := lt_trans zero_lt_one (lt_of_lt_of_le hβsc1 hβsc')
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hΔpos : 0 < Δ := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβpos _)
  have hKp_pos : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  have hBfac : cB * β ^ pExp ρ ≤ B := by
    refine le_trans ?_ hBlo
    rw [div_eq_mul_inv, Real.mul_rpow hβpos.le (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), mul_comm]
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hBfac
  -- `(1 + 4 * a) * Bmin ≤ B`
  have hB_ge : (1 + 4 * a) * Bmin ≤ B := by
    have h1 := hβB β hβB'
    simp only [PosPoly.eval_linear] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hβpos.le (pExp ρ))
    rw [mul_assoc, ← Real.rpow_add hβpos, neg_add_cancel, Real.rpow_zero, mul_one] at h2
    have h3 : (1 + 4 * a) * Bmin ≤ cB * β ^ pExp ρ := by
      have hBm0 : 0 < Bmin := by positivity
      have hmul := mul_le_mul_of_nonneg_right h2 hBm0.le
      have e : cB / Bmin * β ^ pExp ρ * Bmin = cB * β ^ pExp ρ := by field_simp [hBm0.ne']
      rw [e] at hmul; exact hmul
    exact h3.trans hBfac
  have hB_ge_Bmin : Bmin ≤ B :=
    (le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ Bmin) (by linarith : (1 : ℝ) ≤ 1 + 4 * a)).trans hB_ge
  have hcalW_le : calW β ≤ B / 4 := by
    have hW4 : calW β ≤ 4 * Real.log β := by
      unfold calW
      have : Real.log (Real.log β) ≤ Real.log β := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Real.log β)]
      linarith
    have hBmin4 : (16 : ℝ) ≤ Bmin := by
      have : (1000 : ℝ) ≤ Bmin := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have h1 : 16 * a ≤ (1 + 4 * a) * Bmin := by
      have h1a : 16 * a ≤ (1 + 4 * a) * 16 := by linarith [ha50]
      exact h1a.trans (mul_le_mul_of_nonneg_left hBmin4 (by linarith [ha50]))
    linarith [hB_ge, hloga]
  -- Support of `nonlinCommU/V` is contained in `[Ξ, 2 Ξ]`
  set Ξ := ys.Xi ρ C.R with hΞ_def
  have hlam0 : 0 < ys.lam ρ := Real.exp_pos _
  have hΞ_pos : 0 < Ξ := div_pos C.hR_pos hlam0
  have hΞ_ge : C.R * Real.exp (B / 4) ≤ Ξ := by
    unfold Ξ ChartState.Xi
    rw [le_div_iff₀ hlam0]
    have hlam_hi : ys.lam ρ ≤ Real.exp (-(B / 4)) := by
      unfold ChartState.lam
      apply Real.exp_le_exp.mpr
      have hBeq : chartB ρ β (y.K s) = B := rfl
      have hB100 : (100 : ℝ) ≤ B := by
        have : (1000 : ℝ) ≤ Bmin := le_trans (le_max_right _ _) (le_max_right _ _)
        linarith
      have h1 : |y.h s| ≤ 1 / 4 := hh14
      change (calW β - chartB ρ β (y.K s)) / 2 + y.h s ≤ -(B / 4)
      rw [hBeq]; linarith [hcalW_le, (abs_le.mp h1).2]
    calc C.R * Real.exp (B / 4) * ys.lam ρ
        ≤ C.R * Real.exp (B / 4) * Real.exp (-(B / 4)) :=
          mul_le_mul_of_nonneg_left hlam_hi (by positivity [C.hR_pos])
      _ = C.R := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hΞ_le : Ξ ≤ C.R * Real.exp (B / 2 + 1) := by
    unfold Ξ ChartState.Xi
    rw [div_le_iff₀ hlam0]
    have hlam_lo : Real.exp (-(B / 2) - 1) ≤ ys.lam ρ := by
      unfold ChartState.lam
      apply Real.exp_le_exp.mpr
      have hW0 : 0 ≤ calW β := by
        unfold calW
        have h1 : 1 ≤ Real.log β := by linarith
        have h2 : 0 ≤ Real.log (Real.log β) := Real.log_nonneg h1
        linarith
      have hBeq : chartB ρ β (y.K s) = B := rfl
      have h1 : |y.h s| ≤ 1 / 4 := hh14
      change -(B / 2) - 1 ≤ (calW β - chartB ρ β (y.K s)) / 2 + y.h s
      rw [hBeq]; linarith [(abs_le.mp h1).1]
    calc C.R = C.R * (Real.exp (B / 2 + 1) * Real.exp (-(B / 2) - 1)) := by
          rw [← Real.exp_add]; ring_nf; simp
      _ ≤ C.R * (Real.exp (B / 2 + 1) * ys.lam ρ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlam_lo (Real.exp_pos _).le) C.hR_pos.le
      _ = C.R * Real.exp (B / 2 + 1) * ys.lam ρ := by ring
  have hsupp : ∀ x ≥ 0, (x < Ξ ∨ 2 * Ξ < x) →
      nonlinCommU ν ρ χ F T ys x = 0 ∧ nonlinCommV ν ρ χ F T ys x = 0 := by
    intro x hx hnot
    rcases hnot with hlt | hgt
    · have hχ1 : χ (ys.lam ρ * x) = 1 := by
        apply hχ.2.2.2.1
        rw [abs_of_nonneg (mul_nonneg hlam0.le hx)]
        unfold Ξ ChartState.Xi at hlt
        rw [lt_div_iff₀ hlam0] at hlt; linarith
      have hVu : ys.cutVu ν ρ χ F x = ys.rawZu ν ρ F x := by unfold ChartState.cutVu; rw [hχ1, one_mul]
      have hVv : ys.cutVv ν ρ χ T x = ys.rawZv ν ρ T x := by unfold ChartState.cutVv; rw [hχ1, one_mul]
      unfold nonlinCommU nonlinCommV
      dsimp only
      rw [hχ1]
      unfold nonlinExpOnlyU nonlinExpOnlyV lawRemLhU lawRemLhV
      rw [hVu, hVv]; constructor <;> ring
    · have hχ0 : χ (ys.lam ρ * x) = 0 := by
        apply hχ.2.2.2.2
        rw [abs_of_nonneg (mul_nonneg hlam0.le hx)]
        unfold Ξ ChartState.Xi at hgt
        rw [mul_div_assoc', div_lt_iff₀ hlam0] at hgt; linarith
      have hVu : ys.cutVu ν ρ χ F x = 0 := by unfold ChartState.cutVu; rw [hχ0, zero_mul]
      have hVv : ys.cutVv ν ρ χ T x = 0 := by unfold ChartState.cutVv; rw [hχ0, zero_mul]
      unfold nonlinCommU nonlinCommV
      dsimp only
      rw [hχ0]
      unfold nonlinExpOnlyU nonlinExpOnlyV
      rw [hVu, hVv]; simp [Real.exp_zero]
  -- Pointwise bound on `[Ξ, 2 Ξ]`
  have hbh_le_Ξ : cutPoint C.Kh P ≤ Ξ := by
    have hbh3 : cutPoint C.Kh P ≤ 3 := by
      unfold cutPoint
      have h1 : C.Kh * Real.log P - innerC0 ≤ 2 * P := by
        have hKh : C.Kh * Real.log P ≤ C.Kh * (3 * Real.log β) :=
          mul_le_mul_of_nonneg_left (hlogP.trans ha3) hKh_pos.le
        have hβl : 2 * C.Kh + 20 ≤ Real.log β := by
          have := Real.log_le_log (Real.exp_pos _) hβe'; rw [Real.log_exp] at this
          have : 0 ≤ 2 / C.Kh := div_nonneg (by norm_num) hKh_pos.le
          linarith
        have hlog_sq : 3 * Real.log β * Real.log β ≤ β := by
          have h3 : (Real.log β / 3) ^ 2 ≤ Real.exp (2 * (Real.log β / 3)) := by
            have ha := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp (Real.log β / 3)) 2
            rw [← Real.exp_nat_mul] at ha
            have hb : (Real.log β / 3) ^ 2 ≤ (Real.log β / 3 + 1) ^ 2 := by
              have hnn : 0 ≤ Real.log β / 3 := by linarith
              have he : (Real.log β / 3 + 1) ^ 2 = (Real.log β / 3) ^ 2 + 2 * (Real.log β / 3) + 1 := by ring
              linarith
            exact hb.trans ha
          have h4 : (100 : ℝ) ≤ Real.exp (Real.log β / 3) := by
            have h100 : (100 : ℝ) ≤ Real.exp 5 := by
              have := exp_nat_ge 5; norm_num at this ⊢; linarith
            exact h100.trans (Real.exp_le_exp.mpr (by linarith))
          have h5 : Real.exp (2 * (Real.log β / 3)) * Real.exp (Real.log β / 3) = β := by
            rw [← Real.exp_add]; have : 2 * (Real.log β / 3) + Real.log β / 3 = Real.log β := by ring
            rw [this, Real.exp_log hβpos]
          have hmul : (Real.log β / 3) ^ 2 * 100 ≤ β := by
            calc (Real.log β / 3) ^ 2 * 100
                ≤ Real.exp (2 * (Real.log β / 3)) * Real.exp (Real.log β / 3) :=
                  mul_le_mul h3 h4 (by norm_num) (Real.exp_pos _).le
              _ = β := h5
          have he : (Real.log β / 3) ^ 2 * 100 = (100 / 9) * (Real.log β * Real.log β) := by ring
          have hnn : 0 ≤ Real.log β * Real.log β := mul_self_nonneg _
          linarith
        have hc0 : -2 ≤ innerC0 := by linarith [innerC0_bounds.1]
        have hC_le : C.Kh ≤ Real.log β := by linarith
        have hKh_prod : C.Kh * (3 * Real.log β) ≤ 3 * Real.log β * Real.log β := by
          have := mul_le_mul_of_nonneg_right hC_le (by linarith : 0 ≤ 3 * Real.log β)
          linarith
        have hPβ' : β ≤ P := hPβ
        linarith [hP8]
      have hdiv : (C.Kh * Real.log P - innerC0) / P ≤ 2 := by
        rw [div_le_iff₀ hP0]; linarith
      linarith
    have h2 : 3 ≤ C.R * Real.exp (B / 4) := by
      have hsq : 9 ≤ C.R ^ 2 * Real.exp (B / 2) := by
        have he : (B / 2) ≤ Real.exp (B / 2) := by linarith [Real.add_one_le_exp (B / 2)]
        have hB1 : 36 / C.R ^ 2 ≤ B := by
          have hle : 16 * (20 * Kexp + 2 * H' + 40) / C.R ^ 2 + 100 ≤ Bmin := le_max_left _ _
          have h36 : (36 : ℝ) ≤ 16 * (20 * Kexp + 2 * H' + 40) := by linarith [hKexp, hH']
          have := div_le_div_of_nonneg_right h36 (sq_nonneg C.R)
          linarith
        have h2 : 18 ≤ C.R ^ 2 * (B / 2) := by
          have := mul_le_mul_of_nonneg_left hB1 (sq_nonneg C.R)
          rw [mul_div_cancel₀ _ (sq_pos_of_pos C.hR_pos).ne'] at this; linarith
        calc (9 : ℝ) ≤ C.R ^ 2 * (B / 2) := by linarith
          _ ≤ C.R ^ 2 * Real.exp (B / 2) := mul_le_mul_of_nonneg_left he (sq_nonneg C.R)
      have he2 : (C.R * Real.exp (B / 4)) ^ 2 = C.R ^ 2 * Real.exp (B / 2) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      have hpos := mul_pos C.hR_pos (Real.exp_pos (B / 4))
      exact le_of_sq_le_sq (by linarith) hpos.le
    linarith [hΞ_ge]
  have hpt : ∀ x ∈ Icc Ξ (2 * Ξ),
      |nonlinCommU ν ρ χ F T ys x| + |nonlinCommV ν ρ χ F T ys x| ≤
        Real.exp (2 * Kexp * B) :=
    nonlinComm_pt_bound (M₀ := M₀) (Nδ := Nδ) (Nn := Nn) hν1 hρ hχ hCs hCc hCtx hs hβpos hKh_pos
      rfl (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) (le_max_right _ _))
      ha50 (by have h := Real.log_le_log (Real.exp_pos _) hβe'; rw [Real.log_exp] at h; have := div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hKh_pos.le; linarith)
      hP8 hPβ hlogP hBpos hB_ge hB_ge_Bmin hcalW_le hh14 hβe' (hβδ β hβδ') hΞ_def hΞ_pos hΞ_le
      hbh_le_Ξ hhot hFA hN3 hTcap
  -- Measurability & `MemLp`
  have hF_meas : Measurable (F (y.τ s)) := by
    have hτ := hCtx.τ_mem s hs
    exact (hCtx.sol.cont_F.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨hτ, mem_univ _⟩)).measurable
  have hT_meas : Measurable (T (y.τ s)) := by
    have hτ := hCtx.τ_mem s hs
    exact (hCtx.sol.cont_T.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨hτ, mem_univ _⟩)).measurable
  have hf_meas : Measurable (profF ν β) :=
    (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).1.continuousAt).measurable
  have hw_meas : Measurable (profW ν β) :=
    (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.1.continuousAt).measurable
  have hχ_meas : Measurable (fun x => χ (ys.lam ρ * x)) :=
    (hχ.1.continuous.comp (continuous_const.mul continuous_id)).measurable
  have hu_meas : Measurable (ys.rawZu ν ρ F) := by
    unfold ChartState.rawZu
    exact ((hF_meas.comp (measurable_const.mul measurable_id)).const_mul _).sub hf_meas
  have hv_meas : Measurable (ys.rawZv ν ρ T) := by
    unfold ChartState.rawZv
    exact ((((hT_meas.comp (measurable_const.mul measurable_id)).sub_const _).const_mul _).sub hw_meas).add_const _
  have hVu_meas : Measurable (ys.cutVu ν ρ χ F) := hχ_meas.mul hu_meas
  have hVv_meas : Measurable (ys.cutVv ν ρ χ T) := hχ_meas.mul hv_meas
  have hE_meas : Measurable (profEvalE ν β) := hw_meas.exp
  have hyh_meas : Measurable (ys.yh ν) := hw_meas.sub_const _
  have hlaw_meas : ∀ g : ℝ → ℝ, Measurable g → Measurable (fun x => lawQB ρ (ys.B ρ) (g x)) := fun g hg =>
    (((((hg.div_const _).const_add 1).pow_const ρ).sub_const 1).const_mul _).sub hg
  have hNexp_meas : ∀ u v : ℝ → ℝ, Measurable u → Measurable v → Measurable (nonlinExpOnlyU ν β u v) :=
    fun u v hu hv =>
      (hE_meas.mul ((hf_meas.mul ((hv.exp.sub_const 1).sub hv)).add (hu.mul (hv.exp.sub_const 1)))).neg
  have hLh_meas : ∀ u v : ℝ → ℝ, Measurable u → Measurable v → Measurable (lawRemLhU ν ρ ys u v) :=
    fun u v hu hv => by
      unfold lawRemLhU; rw [hβ_ys]
      exact (((hE_meas.mul (hf_meas.add hu)).mul hv.exp).mul ((hlaw_meas _ (hyh_meas.add hv)).exp.sub_const 1)).neg
  have hU_meas : Measurable (nonlinCommU ν ρ χ F T ys) := by
    unfold nonlinCommU; dsimp only; rw [hβ_ys]
    exact ((hχ_meas.mul (hNexp_meas _ _ hu_meas hv_meas)).sub (hNexp_meas _ _ hVu_meas hVv_meas)).add
      (hχ_meas.mul ((hLh_meas _ _ hu_meas hv_meas).sub (hLh_meas _ _ hVu_meas hVv_meas)))
  have hV_meas : Measurable (nonlinCommV ν ρ χ F T ys) := by
    have heq : nonlinCommV ν ρ χ F T ys = fun x => -(ν⁻¹) * nonlinCommU ν ρ χ F T ys x := by
      funext x; unfold nonlinCommU nonlinCommV nonlinExpOnlyU nonlinExpOnlyV lawRemLhU lawRemLhV; ring
    rw [heq]; exact hU_meas.const_mul _
  have hU_bd_all : ∀ x ≥ 0, |nonlinCommU ν ρ χ F T ys x| ≤ Real.exp (2 * Kexp * B) * (1 + x) ^ 0 := by
    intro x hx
    simp only [pow_zero, mul_one]
    by_cases hmem : x ∈ Icc Ξ (2 * Ξ)
    · linarith [hpt x hmem, abs_nonneg (nonlinCommV ν ρ χ F T ys x)]
    · have hnot : x < Ξ ∨ 2 * Ξ < x := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hmem; exact hmem
      rw [(hsupp x hx hnot).1, abs_zero]; exact (Real.exp_pos _).le
  have hV_bd_all : ∀ x ≥ 0, |nonlinCommV ν ρ χ F T ys x| ≤ Real.exp (2 * Kexp * B) * (1 + x) ^ 0 := by
    intro x hx
    simp only [pow_zero, mul_one]
    by_cases hmem : x ∈ Icc Ξ (2 * Ξ)
    · linarith [hpt x hmem, abs_nonneg (nonlinCommU ν ρ χ F T ys x)]
    · have hnot : x < Ξ ∨ 2 * Ξ < x := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hmem; exact hmem
      rw [(hsupp x hx hnot).2, abs_zero]; exact (Real.exp_pos _).le
  have hU_mem : MemLp (fun x => (nonlinCommU ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) :=
    memLp_of_poly_bound ha0 (Real.exp_pos _).le hU_meas hU_bd_all
  have hV_mem : MemLp (fun x => (nonlinCommV ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) :=
    memLp_of_poly_bound ha0 (Real.exp_pos _).le hV_meas hV_bd_all
  -- Bound `x2Norm` using the doubly-exponential decay of `gw a x` on `[Ξ, 2 Ξ]`!
  -- Bound `x2Norm` using the doubly-exponential decay of `gw a x` on `[Ξ, 2 Ξ]`!
  have hx2 : x2Norm a (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys) ≤ P ^ (-H' - 4) :=
    nonlinComm_x2_of_pt (C := C) ha50 hP0 hlogP hBpos hH' hCs hKexp hB_ge hB_ge_Bmin
      (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _)) hΞ_pos hΞ_ge hΞ_le hsupp hpt hU_mem hV_mem
  exact ⟨hU_meas, hV_meas, hU_mem, hV_mem, hx2⟩
end ProfileAndChartScales

/-! ### 4. `toLpOU` Linearity, `psiFn` Algebra, and `burnSource` Alignment -/

section LpAndPsiHelpers

lemma toLpOU_add {a : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a))
    (hg : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a)) :
    R10.toLpOU a (fun x => ((f x + g x : ℝ) : ℂ)) =
      R10.toLpOU a (fun x => (f x : ℂ)) + R10.toLpOU a (fun x => (g x : ℂ)) := by
  have hfg : MemLp (fun x => ((f x + g x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    convert hf.add hg using 1; ext x; simp [Pi.add_apply]
  rw [R10.toLpOU_eq_of_memLp hfg, R10.toLpOU_eq_of_memLp hf, R10.toLpOU_eq_of_memLp hg]
  apply Lp.ext
  filter_upwards [hfg.coeFn_toLp, Lp.coeFn_add (hf.toLp _) (hg.toLp _), hf.coeFn_toLp, hg.coeFn_toLp]
    with x h1 h2 h3 h4
  simp only [Pi.add_apply] at h2
  rw [h1, h2, h3, h4, Complex.ofReal_add]

lemma toLpOU_sub {a : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a))
    (hg : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a)) :
    R10.toLpOU a (fun x => ((f x - g x : ℝ) : ℂ)) =
      R10.toLpOU a (fun x => (f x : ℂ)) - R10.toLpOU a (fun x => (g x : ℂ)) := by
  have hfg : MemLp (fun x => ((f x - g x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    convert hf.sub hg using 1; ext x; simp [Pi.sub_apply]
  rw [R10.toLpOU_eq_of_memLp hfg, R10.toLpOU_eq_of_memLp hf, R10.toLpOU_eq_of_memLp hg]
  apply Lp.ext
  filter_upwards [hfg.coeFn_toLp, Lp.coeFn_sub (hf.toLp _) (hg.toLp _), hf.coeFn_toLp, hg.coeFn_toLp]
    with x h1 h2 h3 h4
  simp only [Pi.sub_apply] at h2
  rw [h1, h2, h3, h4, Complex.ofReal_sub]

lemma toLpOU_smul {a : ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a)) :
    R10.toLpOU a (fun x => ((c * f x : ℝ) : ℂ)) =
      (c : ℂ) • R10.toLpOU a (fun x => (f x : ℂ)) := by
  have hcf : MemLp (fun x => ((c * f x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    convert hf.const_mul (c : ℂ) using 1; ext x; simp
  rw [R10.toLpOU_eq_of_memLp hcf, R10.toLpOU_eq_of_memLp hf]
  apply Lp.ext
  filter_upwards [hcf.coeFn_toLp, Lp.coeFn_smul (c : ℂ) (hf.toLp _), hf.coeFn_toLp]
    with x h1 h2 h3
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  rw [h1, h2, h3, Complex.ofReal_mul]

lemma toLpOU_zero (a : ℝ) : R10.toLpOU a (fun _ => ((0 : ℝ) : ℂ)) = 0 := by
  have h0 : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a) :=
    (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure a)).ae_eq (Eventually.of_forall fun _ => by simp)
  rw [R10.toLpOU_eq_of_memLp h0]
  apply Lp.ext
  filter_upwards [h0.coeFn_toLp, Lp.coeFn_zero ℂ 2 (ouMeasure a)] with x h1 h2
  simp only [Pi.zero_apply] at h2
  rw [h1, h2, Complex.ofReal_zero]

lemma psiFn_add {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hu₁ : MemLp (fun x => (u₁ x : ℂ)) 2 (ouMeasure a))
    (hv₁ : MemLp (fun x => (v₁ x : ℂ)) 2 (ouMeasure a))
    (hu₂ : MemLp (fun x => (u₂ x : ℂ)) 2 (ouMeasure a))
    (hv₂ : MemLp (fun x => (v₂ x : ℂ)) 2 (ouMeasure a)) :
    S.psiFn i (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) =
      S.psiFn i u₁ v₁ + S.psiFn i u₂ v₂ := by
  unfold FiveModeData.psiFn
  rw [toLpOU_add hu₁ hu₂, toLpOU_add hv₁ hv₂, ← Prod.mk_add_mk, map_add, Complex.add_re]

lemma psiFn_sub {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hu₁ : MemLp (fun x => (u₁ x : ℂ)) 2 (ouMeasure a))
    (hv₁ : MemLp (fun x => (v₁ x : ℂ)) 2 (ouMeasure a))
    (hu₂ : MemLp (fun x => (u₂ x : ℂ)) 2 (ouMeasure a))
    (hv₂ : MemLp (fun x => (v₂ x : ℂ)) 2 (ouMeasure a)) :
    S.psiFn i (fun x => u₁ x - u₂ x) (fun x => v₁ x - v₂ x) =
      S.psiFn i u₁ v₁ - S.psiFn i u₂ v₂ := by
  unfold FiveModeData.psiFn
  rw [toLpOU_sub hu₁ hu₂, toLpOU_sub hv₁ hv₂, ← Prod.mk_sub_mk, map_sub, Complex.sub_re]

lemma psiFn_smul {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) (c : ℝ) {u v : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    S.psiFn i (fun x => c * u x) (fun x => c * v x) = c * S.psiFn i u v := by
  unfold FiveModeData.psiFn
  rw [toLpOU_smul c hu, toLpOU_smul c hv, ← Prod.smul_mk, map_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma psiFn_abs_le {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) {u v : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    |S.psiFn i u v| ≤ ‖S.psi i‖ * x2Norm a u v := by
  unfold FiveModeData.psiFn
  calc |(S.psi i (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))).re|
      ≤ ‖S.psi i (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ‖S.psi i‖ * ‖(R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))‖ :=
        (S.psi i).le_opNorm _
    _ ≤ ‖S.psi i‖ * x2Norm a u v :=
        mul_le_mul_of_nonneg_left (norm_pair_toLpOU_le_x2Norm hu hv) (norm_nonneg _)

/-- `(toLpOU nonlinExpU, toLpOU nonlinExpV) = R10.burnSource ν D.prof (toLpOU burnDensity)`. -/
lemma toLpOU_nonlinExp_eq_burnSource {ν β a : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {D : ProfileCoupledData ν β a} {y : ChartState} (hyβ : y.β = β)
    (hh : MemLp (fun x => (burnDensity ν ρ χ F T y x : ℂ)) 2 (ouMeasure a)) :
    let hLp : HSpace a := R10.toLpOU a (fun x => (burnDensity ν ρ χ F T y x : ℂ))
    MemLp (fun x => (nonlinExpU ν ρ χ F T y x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (nonlinExpV ν ρ χ F T y x : ℂ)) 2 (ouMeasure a) ∧
    (R10.toLpOU a (fun x => (nonlinExpU ν ρ χ F T y x : ℂ)),
     R10.toLpOU a (fun x => (nonlinExpV ν ρ χ F T y x : ℂ))) = R10.burnSource ν D.prof hLp := by
  intro hLp
  have hae_pos : ∀ᵐ x ∂(ouMeasure a), 0 < x := by
    rw [ouMeasure, ae_withDensity_iff (measurable_ouDensity a)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx _
    exact hx
  have h1_ae : ((-(D.prof.SE.op hLp) : HSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => (nonlinExpU ν ρ χ F T y x : ℂ) := by
    filter_upwards [Lp.coeFn_neg (D.prof.SE.op hLp), D.prof.SE.op_ae hLp,
      R10.toLpOU_coeFn_of_memLp hh, hae_pos] with x hneg hop hto hx
    simp only [Pi.neg_apply] at hneg
    rw [hneg, hop, hto]
    unfold nonlinExpU
    rw [hyβ, profEvalE_eq_profE hx.le, ← D.hE_eq]
    change -((√(D.prof.E x) : ℝ) * (burnDensity ν ρ χ F T y x : ℂ)) = _
    push_cast; ring
  have h2_ae : ((((ν : ℂ)⁻¹ • D.prof.SE.op hLp) : HSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => (nonlinExpV ν ρ χ F T y x : ℂ) := by
    filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹) (D.prof.SE.op hLp), D.prof.SE.op_ae hLp,
      R10.toLpOU_coeFn_of_memLp hh, hae_pos] with x hsm hop hto hx
    simp only [Pi.smul_apply, smul_eq_mul] at hsm
    rw [hsm, hop, hto]
    unfold nonlinExpV
    rw [hyβ, profEvalE_eq_profE hx.le, ← D.hE_eq]
    change (ν : ℂ)⁻¹ * ((√(D.prof.E x) : ℝ) * (burnDensity ν ρ χ F T y x : ℂ)) = _
    push_cast; ring
  have hmU : MemLp (fun x => (nonlinExpU ν ρ χ F T y x : ℂ)) 2 (ouMeasure a) :=
    (Lp.memLp (-(D.prof.SE.op hLp))).ae_eq h1_ae
  have hmV : MemLp (fun x => (nonlinExpV ν ρ χ F T y x : ℂ)) 2 (ouMeasure a) :=
    (Lp.memLp (((ν : ℂ)⁻¹ • D.prof.SE.op hLp))).ae_eq h2_ae
  refine ⟨hmU, hmV, Prod.ext ?_ ?_⟩
  · rw [R10.toLpOU_eq_of_memLp hmU, R10.burnSource_fst]
    apply Lp.ext
    filter_upwards [hmU.coeFn_toLp, h1_ae] with x ha hb; rw [ha, hb]
  · rw [R10.toLpOU_eq_of_memLp hmV, R10.burnSource_snd]
    apply Lp.ext
    filter_upwards [hmV.coeFn_toLp, h2_ae] with x ha hb; rw [ha, hb]

end LpAndPsiHelpers

/-! ### 5. `#51` Lemma `uc8:centralODE` (`uc8_centralODE_of`) -/


end ThermoBlowup.Dyn.VIIB
