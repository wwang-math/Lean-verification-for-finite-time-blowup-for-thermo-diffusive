/-
Copyright (c) 2026. All rights reserved.

# Theorem `pocketv4:reduction`: exact `N(a)/P` error and contour neighborhoods

Completes Theorem `pocketv4:reduction` (paper lines 6993–7005):
1. Upgrades the reduction error on the pocket annulus from `1/a³` (`RedPocketFinal.lean`) to the
   exact polynomial-over-`P` form `CN · a¹⁸ / P` (and `≤ 1/a³`), using the `L¹` block estimate
   `red_opnorm_pocket_P` and `pocket_error_eventually_P` (`Left2a.lean`).
2. Extends the endpoint, Lipschitz, outer, and scalar estimates to the strictly enlarged open
   annulus `pocketAnnulusEnlarged a ν N₀ = {(7/8)N₀ < |z/(2a)|ℰ_a < (3/2)a²/(1-ν)}`, which
   contains `𝒜₀` together with open neighborhoods of both the central circle
   `|z| = 2aN₀/ℰ_a` (`pocketv4:centralcircle`) and every weak circle
   `|z - z₀| = r|z₀|` for `0 < r ≤ 1/4` (`pocketv4:weakcircle`).
3. States the headline theorem `pocketv4_reduction_N_over_P` with only constant existential
   binders (`β₀, CN : ℝ`), universally quantified over every profile, resolvent family, and
   maximum scale matching the project's identifications, together with uniqueness and existence
   lemmas (`pocketPs_eq_of_isMax`, `isResolventOn_unique`, `pocketv4_objects_exist`).
-/
import ThermoBlowup.Left2a
import ThermoBlowup.RedPocketFinal

open MeasureTheory Set Filter Topology Complex Metric Real
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.Left

/-! ### Enlarged pocket endpoint, Lipschitz, outer, and scalar estimates (`7/2 ≤ N₀`, upper `2a²/(1-ν)`) -/

section EnlargedEndpoints

set_option maxHeartbeats 2000000 in
/-- **Enlarged endpoint estimates at fixed large `a`**: extends `pocket_endpoints_at`
(`PocketEndpoints.lean`) to `7/2 ≤ N₀`, `μℰ_a ≤ 3`, and `‖b‖ℰ_a ≤ 2a²/(1 - ν)`. -/
lemma pocket_endpoints_at_enlarged {ν a N₀ μ x : ℝ} {b : ℂ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : 7 / 2 ≤ N₀) (ha3200 : 3200 ≤ a) (haS : 2 * kumS + 2 ≤ a)
    (h6 : 8064 * a ^ 6 ≤ (1 - ν) ^ 2 * (kumG kumS * Real.exp (-(kumS / 2))) * Real.exp (a / 4))
    (hκ : 80 * a ≤ Real.exp ((1 / ν - 1) / 4 * a))
    (hμ0 : 0 ≤ μ) (hμE : μ * kumG (a / 2) ≤ 3)
    (hb1 : N₀ ≤ ‖b‖ * kumG (a / 2)) (hb2 : ‖b‖ * kumG (a / 2) ≤ 2 * a ^ 2 / (1 - ν))
    (hx : |x - 1| ≤ 1 / a ^ 2) :
    ‖b‖ ≤ 1 / 8064 ∧ serSol 1 a 0 (2 * a * b - a) x ≠ 0 ∧ serSol ν a 0 (2 * a * b - a - μ) x ≠ 0 ∧
      2 * a * b - a ∈ lowDisc 1 a x ∧
      ‖serSol1 1 a 0 (2 * a * b - a) x / serSol 1 a 0 (2 * a * b - a) x‖ ≤ 4 + 2 * a ∧
      ‖serSol1 ν a 0 (2 * a * b - a - μ) x / serSol ν a 0 (2 * a * b - a - μ) x‖ ≤ 6 ∧
      ‖recUlow 1 a x (2 * a * b - a) + ((a * x : ℝ) : ℂ)‖ ≤ 6 * ‖b‖ / x ∧
      a / 24 ≤ ‖serSol1 1 a 0 (2 * a * b - a) x / serSol 1 a 0 (2 * a * b - a) x -
        recUlow 1 a x (2 * a * b - a)‖ ∧
      a / 24 ≤ (serSol1 ν a 0 (2 * a * b - a - μ) x / serSol ν a 0 (2 * a * b - a - μ) x +
        ((a * x / (2 * ν) : ℝ) : ℂ)).re := by
  have hν0 : 0 < ν := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hS := kumS_ge
  have ha0 : 0 < a := by linarith
  have hElow := kumG_half_lower (show 2 * kumS ≤ a by linarith)
  have hEν := kumG_growth (show kumS ≤ a / 2 by linarith)
    (show a / 2 ≤ a / (2 * ν) by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith)
  have hx1 : 1 / a ^ 2 ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hxlo : 99 / 100 ≤ x := by have := neg_abs_le (x - 1); linarith
  have hxhi : x ≤ 101 / 100 := by have := le_abs_self (x - 1); linarith
  have hx0 : 0 < x := by linarith
  have hx2 : |x ^ 2 - 1| ≤ 3 / a ^ 2 := by
    rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring, abs_mul]
    have : |x + 1| ≤ 3 := by rw [abs_le]; constructor <;> linarith
    calc |x - 1| * |x + 1| ≤ 1 / a ^ 2 * 3 := mul_le_mul hx this (abs_nonneg _) (by positivity)
      _ = 3 / a ^ 2 := by ring
  have hs₁d : |a * x ^ 2 / (2 * 1) - a / 2| ≤ 3 / (2 * a) := by
    rw [show a * x ^ 2 / (2 * 1) - a / 2 = a / 2 * (x ^ 2 - 1) by ring, abs_mul,
      abs_of_pos (by positivity)]
    calc a / 2 * |x ^ 2 - 1| ≤ a / 2 * (3 / a ^ 2) := mul_le_mul_of_nonneg_left hx2 (by positivity)
      _ = 3 / (2 * a) := by field_simp
  have hsνd : |a * x ^ 2 / (2 * ν) - a / (2 * ν)| ≤ 3 / a := by
    rw [show a * x ^ 2 / (2 * ν) - a / (2 * ν) = a / (2 * ν) * (x ^ 2 - 1) by ring, abs_mul,
      abs_of_pos (by positivity)]
    calc a / (2 * ν) * |x ^ 2 - 1| ≤ a / (2 * ν) * (3 / a ^ 2) :=
          mul_le_mul_of_nonneg_left hx2 (by positivity)
      _ = 3 / (2 * ν * a) := by field_simp
      _ ≤ 3 / a := by rw [div_le_div_iff₀ (by positivity) ha0]; nlinarith
  have haνlo : a / 2 ≤ a / (2 * ν) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have haνhi : a / (2 * ν) ≤ a := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have h3a : 3 / (2 * a) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h3a' : 3 / a ≤ 1 := by rw [div_le_one ha0]; linarith
  set s₁ := a * x ^ 2 / (2 * 1) with hs₁
  set sν := a * x ^ 2 / (2 * ν) with hsν
  have hs₁S : kumS ≤ s₁ := by have := neg_abs_le (s₁ - a / 2); linarith
  have hsνS : kumS ≤ sν := by have := neg_abs_le (sν - a / (2 * ν)); linarith
  have hs₁hi : s₁ ≤ a := by have := le_abs_self (s₁ - a / 2); linarith
  have hsνhi : sν ≤ 2 * a := by have := le_abs_self (sν - a / (2 * ν)); linarith
  have hsνlo : a / 4 ≤ sν := by have := neg_abs_le (sν - a / (2 * ν)); linarith
  have hs₁0 : 0 < s₁ := by linarith
  have hsν0 : 0 < sν := by linarith
  set E := kumG (a / 2) with hE
  have hEp : 0 < E := kumG_pos (by positivity)
  have hexp3 : 3 / 4 ≤ Real.exp (-(2 * (3 / (2 * a)))) := by
    have := Real.add_one_le_exp (-(2 * (3 / (2 * a))))
    have : 2 * (3 / (2 * a)) ≤ 1 / 4 := by
      rw [show 2 * (3 / (2 * a)) = 3 / a by field_simp, div_le_iff₀ ha0]; linarith
    linarith
  have hexp6 : 1 / 2 ≤ Real.exp (-(2 * (3 / a))) := by
    have := Real.add_one_le_exp (-(2 * (3 / a)))
    have : 2 * (3 / a) ≤ 1 / 2 := by
      rw [show 2 * (3 / a) = 6 / a by ring, div_le_iff₀ ha0]; linarith
    linarith
  have hG₁ : 3 / 4 * E ≤ kumG s₁ := by
    have k := kumG_near hs₁S (show kumS ≤ a / 2 by linarith) hs₁d
    have := mul_le_mul_of_nonneg_left hexp3 hEp.le
    linarith
  set Eν := kumG (a / (2 * ν)) with hEνdef
  have hEνp : 0 < Eν := kumG_pos (by positivity)
  have hGν : Eν / 2 ≤ kumG sν := by
    have k := kumG_near hsνS (show kumS ≤ a / (2 * ν) by linarith) hsνd
    have := mul_le_mul_of_nonneg_left hexp6 hEνp.le
    linarith
  have hκe : (a / (2 * ν) - a / 2) / 2 = (1 / ν - 1) / 4 * a := by field_simp; ring
  rw [hκe] at hEν
  set z := Real.exp ((1 / ν - 1) / 4 * a) with hz
  have hz0 : 0 < z := Real.exp_pos _
  have hnb0 : 0 ≤ ‖b‖ := norm_nonneg b
  have htiny : ‖b‖ * (4032 * a ^ 4) ≤ 1 - ν := by
    have hbE' : ‖b‖ * E * (1 - ν) ≤ 2 * a ^ 2 := by
      have := hb2; rwa [le_div_iff₀ h1ν] at this
    exact pocket_b_tiny h1ν (mul_pos (kumG_pos (by linarith)) (Real.exp_pos _)) (Real.exp_pos _)
      hElow h6 hnb0 hbE'
  have ha1 : 1 ≤ a := by linarith
  have ha24 : a ^ 2 ≤ a ^ 4 := pow_le_pow_right₀ ha1 (by norm_num)
  have ha12 : a ≤ a ^ 2 := by nlinarith
  have hba2 : ‖b‖ * a ^ 2 ≤ 1 / 8064 := by
    have := mul_le_mul_of_nonneg_left ha24 hnb0; linarith
  have hba : ‖b‖ * a ≤ 1 / 8064 := by
    have := mul_le_mul_of_nonneg_left ha12 hnb0; linarith
  have hb1' : ‖b‖ ≤ 1 / 8064 := by
    have := mul_le_mul_of_nonneg_left ha1 hnb0; linarith
  obtain ⟨bμ, hbμ⟩ : ∃ c : ℂ, c = b - μ / (2 * a) := ⟨_, rfl⟩
  have hμb : μ ≤ ‖b‖ := by
    have k : μ * E ≤ ‖b‖ * E := by linarith
    exact le_of_mul_le_mul_right k hEp
  have hshift : ‖(μ : ℂ) / (2 * a)‖ ≤ ‖b‖ / a := by
    rw [show ((μ : ℂ) / (2 * a)) = ((μ / (2 * a) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) ha0]
    have := mul_le_mul_of_nonneg_right hμb ha0.le
    have : 0 ≤ ‖b‖ * a := by positivity
    linarith
  have hba' : ‖b‖ / a ≤ ‖b‖ / 2 := div_le_div_of_nonneg_left hnb0 (by norm_num) (by linarith)
  have hbμhi : ‖bμ‖ ≤ 3 / 2 * ‖b‖ := by
    have k : ‖bμ‖ ≤ ‖b‖ + ‖(μ : ℂ) / (2 * a)‖ := by rw [hbμ]; exact norm_sub_le _ _
    linarith
  have hbμlo : ‖b‖ / 2 ≤ ‖bμ‖ := by
    have h := norm_sub_norm_le b ((μ : ℂ) / (2 * a))
    rw [← hbμ] at h; linarith
  have hzμ : 2 * a * bμ - a = 2 * a * b - a - μ := by
    have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    have k : 2 * (a : ℂ) * (μ / (2 * a)) = μ := by field_simp
    rw [hbμ, mul_sub, k]; ring
  have hL₁ : 1 + Real.log (4 * s₁ + 2) ≤ 7 * a := by
    have := log_le_lin (show 0 < 4 * s₁ + 2 by positivity); linarith
  have hLν : 1 + Real.log (4 * sν + 2) ≤ 9 * a := by
    have := log_le_lin (show 0 < 4 * sν + 2 by positivity); linarith
  have hLν0 : 0 ≤ 1 + Real.log (4 * sν + 2) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 * sν + 2 by linarith); linarith
  have hbL₁ := mul_le_mul_of_nonneg_left hL₁ hnb0
  have hW₁ := kumW_le hs₁0.le (show ‖b‖ * (1 + Real.log (4 * s₁ + 2)) ≤ 1 by linarith)
  have hWν := kumW_le hsν0.le (show ‖bμ‖ * (1 + Real.log (4 * sν + 2)) ≤ 1 by
    have := mul_le_mul hbμhi hLν hLν0 (by positivity); linarith)
  have hη₁ : 4 * ‖b‖ * kumW b s₁ ≤ 84 * (‖b‖ * a) := by
    have := mul_le_mul_of_nonneg_left hW₁ (by positivity : (0 : ℝ) ≤ 4 * ‖b‖); linarith
  have hην : 4 * ‖bμ‖ * kumW bμ sν ≤ 162 * (‖b‖ * a) := by
    have hW0 : 0 ≤ kumW bμ sν := by
      unfold kumW; have := harmR_nonneg (⌈4 * sν⌉₊ + 1); positivity
    have := mul_le_mul (mul_le_mul_of_nonneg_left hbμhi (by norm_num : (0 : ℝ) ≤ 4)) (hWν.trans
      (by linarith : 3 * (1 + Real.log (4 * sν + 2)) ≤ 27 * a)) hW0 (by positivity)
    linarith
  have hW₁0 : 0 ≤ kumW b s₁ := by
    unfold kumW; have := harmR_nonneg (⌈4 * s₁⌉₊ + 1); positivity
  have hWν0 : 0 ≤ kumW bμ sν := by
    unfold kumW; have := harmR_nonneg (⌈4 * sν⌉₊ + 1); positivity
  have hba_s : ‖b‖ * a * 3200 ≤ 1 / 8064 := by
    have k := mul_le_mul_of_nonneg_left ha3200 (by positivity : (0 : ℝ) ≤ ‖b‖ * a)
    have e : ‖b‖ * a * a = ‖b‖ * a ^ 2 := by ring
    linarith
  have hβ₁ : 3 / 4 * N₀ ≤ ‖b‖ * kumG s₁ := by
    have := mul_le_mul_of_nonneg_left hG₁ hnb0; linarith
  have hβν : 64 * a ≤ ‖bμ‖ * kumG sν := by
    have k1 : ‖b‖ / 2 * (Eν / 2) ≤ ‖bμ‖ * kumG sν :=
      mul_le_mul hbμlo hGν (by positivity) (norm_nonneg _)
    have k2 : ‖b‖ * (E * z) ≤ ‖b‖ * Eν := mul_le_mul_of_nonneg_left hEν hnb0
    have k3 : N₀ * z ≤ ‖b‖ * E * z := mul_le_mul_of_nonneg_right hb1 hz0.le
    have k4 : 4 * (64 * a) ≤ N₀ * z := by
      have := mul_le_mul hN₀ hκ (by positivity) (by linarith); linarith
    linarith
  obtain ⟨hg1, q₁, hV1, hq₁, hq₁low⟩ := kum_endpoint (d := 1) (b := b) one_pos hs₁S
    (by linarith) (hη₁.trans (by linarith)) (le_trans (by linarith : (2 : ℝ) ≤ 3 / 4 * N₀) hβ₁)
  obtain ⟨hgν, qν, hVν, hqν, -⟩ := kum_endpoint (d := ν) (b := bμ) hν0 hsνS
    (by linarith) (hην.trans (by linarith)) (le_trans (by linarith : (2 : ℝ) ≤ 64 * a) hβν)
  rw [hzμ] at hgν hVν
  rw [← hs₁] at hq₁
  rw [← hsν] at hqν
  have hth := pocket_thermal_branch_at (x := x) ha3200 (by linarith) (show ‖b‖ < 1 / 2 by linarith)
  have hU : ‖recUlow 1 a x (2 * a * b - a) + ((a * x : ℝ) : ℂ)‖ ≤ 6 * ‖b‖ / x := by
    have k1 : ‖(2 : ℂ) * b / x‖ = 2 * ‖b‖ / x := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; norm_num
    have k2 : 1248 * ‖b‖ / (a * x ^ 3) ≤ 4 * ‖b‖ / x := by
      rw [div_le_div_iff₀ (by positivity) hx0]
      have : 1248 ≤ 4 * (a * x ^ 2) := by nlinarith
      have k := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ ‖b‖ * x)
      have e : ‖b‖ * x * (4 * (a * x ^ 2)) = 4 * ‖b‖ * (a * x ^ 3) := by ring
      linarith
    calc ‖recUlow 1 a x (2 * a * b - a) + ((a * x : ℝ) : ℂ)‖ =
        ‖(recUlow 1 a x (2 * a * b - a) + ((a * x : ℝ) : ℂ) + 2 * b / x) - 2 * b / x‖ := by
          congr 1; ring
      _ ≤ ‖recUlow 1 a x (2 * a * b - a) + ((a * x : ℝ) : ℂ) + 2 * b / x‖ + ‖(2 : ℂ) * b / x‖ :=
          norm_sub_le _ _
      _ ≤ 4 * ‖b‖ / x + 2 * ‖b‖ / x := by rw [k1]; linarith
      _ = 6 * ‖b‖ / x := by ring
  have hdisc : 2 * (a : ℂ) * b - a ∈ lowDisc 1 a x := by
    show 32 * 1 * ‖2 * (a : ℂ) * b - a‖ < (a * x) ^ 2
    have k : ‖2 * (a : ℂ) * b - a‖ ≤ a * (2 * ‖b‖ + 1) := by
      calc ‖2 * (a : ℂ) * b - a‖ ≤ ‖2 * (a : ℂ) * b‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
        _ = 2 * a * ‖b‖ + a := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; norm_num
        _ = a * (2 * ‖b‖ + 1) := by ring
    have k2 : a * (2 * ‖b‖ + 1) ≤ a * 2 := mul_le_mul_of_nonneg_left (by linarith) ha0.le
    have k3 : (a * (99 / 100)) ^ 2 ≤ (a * x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hxlo ha0.le) 2
    have k4 : a * 70 ≤ a * a := mul_le_mul_of_nonneg_left (by linarith) ha0.le
    have k5 : (a * (99 / 100)) ^ 2 = 9801 / 10000 * (a * a) := by ring
    linarith
  refine ⟨hb1', hg1, hgν, hdisc, ?_, ?_, hU, ?_, ?_⟩
  · -- `|V₁| ≤ 4 + 2a`
    rw [hV1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have e1 : a * x / 1 * (1 / s₁) = 2 / x := by rw [hs₁]; field_simp
    have k1 : a * x / 1 * (4 / (‖b‖ * kumG s₁)) ≤ 2 * a := by
      have q1 : 4 / (‖b‖ * kumG s₁) ≤ 32 / 21 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have q2 : a * x / 1 ≤ a * (101 / 100) := by
        rw [div_one]; exact mul_le_mul_of_nonneg_left hxhi ha0.le
      calc a * x / 1 * (4 / (‖b‖ * kumG s₁)) ≤ a * (101 / 100) * (32 / 21) :=
            mul_le_mul q2 q1 (div_nonneg (by norm_num) (by linarith)) (by positivity)
        _ ≤ 2 * a := by linarith
    have k2 : a * x / 1 * (16 * (4 * ‖b‖ * kumW b s₁)) ≤ 1 := by
      rw [div_one]
      have : a * x * (16 * (4 * ‖b‖ * kumW b s₁)) ≤ a * 2 * (16 * (84 * (‖b‖ * a))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) ha0.le)
          (by linarith) (by positivity) (by positivity)
      have e : a * 2 * (16 * (84 * (‖b‖ * a))) = 2688 * (‖b‖ * a ^ 2) := by ring
      linarith
    have k3 : 2 / x ≤ 3 := by rw [div_le_iff₀ hx0]; linarith
    calc a * x / 1 * ‖q₁ - 1‖ ≤ a * x / 1 * (1 / s₁ + 4 / (‖b‖ * kumG s₁) +
          16 * (4 * ‖b‖ * kumW b s₁)) := mul_le_mul_of_nonneg_left hq₁ (by positivity)
      _ = a * x / 1 * (1 / s₁) + a * x / 1 * (4 / (‖b‖ * kumG s₁)) +
          a * x / 1 * (16 * (4 * ‖b‖ * kumW b s₁)) := by ring
      _ ≤ 3 + 2 * a + 1 := by rw [e1]; linarith
      _ = 4 + 2 * a := by ring
  · -- `|V_ν| ≤ 6`
    rw [hVν, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have e1 : a * x / ν * (1 / sν) = 2 / x := by rw [hsν]; field_simp
    have hax : a * x ≤ a * (101 / 100) := mul_le_mul_of_nonneg_left hxhi ha0.le
    have haν : a * (1 / 2) ≤ a * ν := mul_le_mul_of_nonneg_left hν1 ha0.le
    have hxν : a * x / ν ≤ 3 * a := by rw [div_le_iff₀ hν0]; linarith
    have k1 : a * x / ν * (4 / (‖bμ‖ * kumG sν)) ≤ 1 := by
      rw [mul_div_assoc', div_le_one (by linarith)]; linarith
    have k2 : a * x / ν * (16 * (4 * ‖bμ‖ * kumW bμ sν)) ≤ 1 := by
      have : a * x / ν * (16 * (4 * ‖bμ‖ * kumW bμ sν)) ≤ 3 * a * (16 * (162 * (‖b‖ * a))) :=
        mul_le_mul hxν (by linarith) (by positivity) (by positivity)
      have e : 3 * a * (16 * (162 * (‖b‖ * a))) = 7776 * (‖b‖ * a ^ 2) := by ring
      linarith
    have k3 : 2 / x ≤ 3 := by rw [div_le_iff₀ hx0]; linarith
    calc a * x / ν * ‖qν - 1‖ ≤ a * x / ν * (1 / sν + 4 / (‖bμ‖ * kumG sν) +
          16 * (4 * ‖bμ‖ * kumW bμ sν)) := mul_le_mul_of_nonneg_left hqν (by positivity)
      _ = a * x / ν * (1 / sν) + a * x / ν * (4 / (‖bμ‖ * kumG sν)) +
          a * x / ν * (16 * (4 * ‖bμ‖ * kumW bμ sν)) := by ring
      _ ≤ 3 + 1 + 1 := by rw [e1]; linarith
      _ ≤ 6 := by norm_num
  · -- `|V₁ - U| ≥ a/24`
    have e : serSol1 1 a 0 (2 * a * b - a) x / serSol 1 a 0 (2 * a * b - a) x -
        recUlow 1 a x (2 * a * b - a) = ((a * x : ℝ) : ℂ) * q₁ -
          (recUlow 1 a x (2 * a * b - a) + ((a * x : ℝ) : ℂ)) := by
      rw [hV1]; push_cast; ring
    rw [e]
    have k1 : ‖((a * x : ℝ) : ℂ) * q₁‖ = a * x * ‖q₁‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have k2 := norm_sub_norm_le (((a * x : ℝ) : ℂ) * q₁)
      (recUlow 1 a x (2 * a * b - a) + ((a * x : ℝ) : ℂ))
    have k3 : a * x * (1 / 6) ≤ a * x * ‖q₁‖ := mul_le_mul_of_nonneg_left hq₁low (by positivity)
    have k4 : 6 * ‖b‖ / x ≤ 1 := by rw [div_le_one hx0]; linarith
    have k5 : a * (99 / 100) ≤ a * x := mul_le_mul_of_nonneg_left hxlo ha0.le
    linarith
  · -- `Re(V_ν + ax/(2ν)) ≥ a/24`
    have e : serSol1 ν a 0 (2 * a * b - a - μ) x / serSol ν a 0 (2 * a * b - a - μ) x +
        ((a * x / (2 * ν) : ℝ) : ℂ) = ((a * x / ν : ℝ) : ℂ) * ((qν - 1) + 1 / 2) := by
      rw [hVν]; push_cast; ring
    rw [e, show ((qν - 1) + 1 / 2 : ℂ) = (qν - 1) + ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
    have hre : -(1 / 4) ≤ (qν - 1).re := by
      have k := Complex.abs_re_le_norm (qν - 1)
      have hsmall : ‖qν - 1‖ ≤ 1 / 4 := by
        have k1 : 1 / sν ≤ 4 / a := by rw [div_le_div_iff₀ hsν0 ha0]; linarith
        have k2 : 4 / (‖bμ‖ * kumG sν) ≤ 1 / (16 * a) := by
          rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
        have k3 : 16 * (4 * ‖bμ‖ * kumW bμ sν) ≤ 16 * (162 * (‖b‖ * a)) := by linarith
        have k4 : 4 / a ≤ 1 / 100 := by rw [div_le_iff₀ ha0]; linarith
        have k5 : 1 / (16 * a) ≤ 1 / 100 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have := neg_abs_le (qν - 1).re
      linarith
    have hxν : a * (99 / 100) ≤ a * x / ν := by
      rw [le_div_iff₀ hν0]
      have k1 := mul_le_mul_of_nonneg_left hxlo ha0.le
      have k2 : a * ν ≤ a * 1 := mul_le_mul_of_nonneg_left hν2.le ha0.le
      have e : a * (99 / 100) * ν = 99 / 100 * (a * ν) := by ring
      linarith
    have hpos : 0 ≤ a * x / ν := by positivity
    have k := mul_nonneg hpos (show 0 ≤ (qν - 1).re + 1 / 4 by linarith)
    have e : a * x / ν * ((qν - 1).re + 1 / 2) = a * x / ν * ((qν - 1).re + 1 / 4) +
        a * x / ν * (1 / 4) := by ring
    rw [e]
    linarith

/-- Enlarged endpoint estimates on `N₀ ≤ |b|ℰ_a ≤ 2a²/(1-ν)` for `7/2 ≤ N₀` and `μℰ_a ≤ 3`. -/
theorem pocket_endpoints_enlarged {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {N₀ : ℝ}
    (hN₀ : 7 / 2 ≤ N₀) :
    ∃ A : ℝ, ∀ a, A ≤ a → ∀ μ : ℝ, 0 ≤ μ → μ * kumG (a / 2) ≤ 3 → ∀ b : ℂ,
      N₀ ≤ ‖b‖ * kumG (a / 2) → ‖b‖ * kumG (a / 2) ≤ 2 * a ^ 2 / (1 - ν) →
      ∀ x : ℝ, |x - 1| ≤ 1 / a ^ 2 →
      ‖b‖ ≤ 1 / 8064 ∧ serSol 1 a 0 (2 * a * b - a) x ≠ 0 ∧ serSol ν a 0 (2 * a * b - a - μ) x ≠ 0 ∧
      2 * a * b - a ∈ lowDisc 1 a x ∧
      ‖serSol1 1 a 0 (2 * a * b - a) x / serSol 1 a 0 (2 * a * b - a) x‖ ≤ 4 + 2 * a ∧
      ‖serSol1 ν a 0 (2 * a * b - a - μ) x / serSol ν a 0 (2 * a * b - a - μ) x‖ ≤ 6 ∧
      ‖recUlow 1 a x (2 * a * b - a) + ((a * x : ℝ) : ℂ)‖ ≤ 6 * ‖b‖ / x ∧
      a / 24 ≤ ‖serSol1 1 a 0 (2 * a * b - a) x / serSol 1 a 0 (2 * a * b - a) x -
        recUlow 1 a x (2 * a * b - a)‖ ∧
      a / 24 ≤ (serSol1 ν a 0 (2 * a * b - a - μ) x / serSol ν a 0 (2 * a * b - a - μ) x +
        ((a * x / (2 * ν) : ℝ) : ℂ)).re := by
  have hν0 : 0 < ν := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hS := kumS_ge
  have hK₀ : 0 < kumG kumS * Real.exp (-(kumS / 2)) :=
    mul_pos (kumG_pos (by linarith)) (Real.exp_pos _)
  have hκ0 : 0 < (1 / ν - 1) / 4 := by
    have : 1 < 1 / ν := by rw [lt_div_iff₀ hν0]; linarith
    linarith
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp (eventually_pow_mul_exp_le 6
    (by norm_num : (0 : ℝ) < 1 / 4)
    (by positivity : (0 : ℝ) < (1 - ν) ^ 2 * (kumG kumS * Real.exp (-(kumS / 2))) / 8064))
  obtain ⟨A₂, hA₂⟩ := eventually_atTop.mp
    (eventually_pow_mul_exp_le 1 hκ0 (by norm_num : (0 : ℝ) < 1 / 80))
  refine ⟨max (max A₁ A₂) (max 3200 (2 * kumS + 2)), ?_⟩
  intro a ha μ hμ0 hμE b hb1 hb2 x hx
  have haA₁ : A₁ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have haA₂ : A₂ ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have ha3200 : 3200 ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha
  have haS : 2 * kumS + 2 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha
  have h6 := pow_le_mul_exp_of (hA₁ a haA₁)
  rw [show (1 : ℝ) / 4 * a = a / 4 by ring] at h6
  have h6' : 8064 * a ^ 6 ≤
      (1 - ν) ^ 2 * (kumG kumS * Real.exp (-(kumS / 2))) * Real.exp (a / 4) := by linarith
  have h1 := pow_le_mul_exp_of (hA₂ a haA₂)
  rw [pow_one] at h1
  have hκ : 80 * a ≤ Real.exp ((1 / ν - 1) / 4 * a) := by linarith
  exact pocket_endpoints_at_enlarged hν1 hν2 hN₀ ha3200 haS h6' hκ hμ0 hμE hb1 hb2 hx

set_option maxHeartbeats 1600000 in
/-- Enlarged Lipschitz cut replacement on `7/2 ≤ N₀ ≤ |b|ℰ_a ≤ 2a²/(1-ν)`, `μℰ_a ≤ 3`. -/
theorem pocket_reduction_lipschitz_enlarged {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {N₀ : ℝ}
    (hN₀ : 7 / 2 ≤ N₀) :
    ∃ A : ℝ, ∀ a, A ≤ a → ∀ μ : ℝ, 0 ≤ μ → μ * kumG (a / 2) ≤ 3 → ∀ b : ℂ,
      N₀ ≤ ‖b‖ * kumG (a / 2) → ‖b‖ * kumG (a / 2) ≤ 2 * a ^ 2 / (1 - ν) →
      ∀ x : ℝ, |x - 1| ≤ 1 / a ^ 2 →
      ‖pocketQ a ν μ b x - cOut a ν μ (2 * a * b)‖ ≤ 2400000 * a * |x - 1| := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨A, hA⟩ := pocket_endpoints_enlarged hν1 hν2 hN₀
  refine ⟨max A 3200, ?_⟩
  intro a ha μ hμ0 hμE b hb1 hb2 x hx
  have haA : A ≤ a := le_trans (le_max_left _ _) ha
  have ha3200 : 3200 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hEp : 0 < kumG (a / 2) := kumG_pos (by positivity)
  set S : Set ℝ := Icc (1 - 1 / a ^ 2) (1 + 1 / a ^ 2) with hS
  have hmem : ∀ y ∈ S, |y - 1| ≤ 1 / a ^ 2 := by
    intro y hy; rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  have hx1 : 1 / a ^ 2 ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hSlo : ∀ y ∈ S, 99 / 100 ≤ y := fun y hy => by linarith [hy.1]
  have hShi : ∀ y ∈ S, y ≤ 101 / 100 := fun y hy => by linarith [hy.2]
  obtain ⟨hbs, -⟩ := hA a haA μ hμ0 hμE b hb1 hb2 1 (by rw [sub_self, abs_zero]; positivity)
  set lam : ℂ := 2 * a * b - a with hlam
  have hlamn : ‖lam‖ ≤ 2 * a := by
    calc ‖lam‖ ≤ ‖2 * (a : ℂ) * b‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
      _ = 2 * a * ‖b‖ + a := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; norm_num
      _ ≤ 2 * a := by nlinarith [norm_nonneg b]
  have hμb : μ ≤ 1 := by
    have k : μ * kumG (a / 2) ≤ ‖b‖ * kumG (a / 2) := by linarith
    have := le_of_mul_le_mul_right k hEp
    linarith
  have hlamμ : ‖lam - μ‖ ≤ 3 * a := by
    have : ‖(μ : ℂ)‖ = μ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
    calc ‖lam - μ‖ ≤ ‖lam‖ + ‖(μ : ℂ)‖ := norm_sub_le _ _
      _ ≤ 3 * a := by rw [this]; linarith
  obtain ⟨gm, gm1, gm2, hm, hm1, hode, hmnz, hUeq⟩ :=
    recUlow_eq_fixed (a := a) (lam := lam) (by linarith) (by nlinarith)
  set V₁ : ℝ → ℂ := fun y => serSol1 1 a 0 lam y / serSol 1 a 0 lam y with hV₁
  set Vν : ℝ → ℂ := fun y => serSol1 ν a 0 (lam - μ) y / serSol ν a 0 (lam - μ) y with hVν
  set U : ℝ → ℂ := fun y => recUlow 1 a y lam with hU
  have hderiv : ∀ y ∈ S, HasDerivAt (pocketQ a ν μ b)
      ((((((lam - μ) - ((a * y : ℝ) : ℂ) * Vν y) / ν - Vν y ^ 2) -
          ((lam - ((a * y : ℝ) : ℂ) * V₁ y) / (1 : ℝ) - V₁ y ^ 2)) * (V₁ y - U y) -
        (Vν y - V₁ y) * (((lam - ((a * y : ℝ) : ℂ) * V₁ y) / (1 : ℝ) - V₁ y ^ 2) -
          ((lam - ((a * y : ℝ) : ℂ) * U y) / (1 : ℝ) - U y ^ 2))) / (V₁ y - U y) ^ 2) y ∧
      ‖Vν y - V₁ y‖ ≤ 6 * a ∧ a / 24 ≤ ‖V₁ y - U y‖ ∧
      ‖((lam - μ) - ((a * y : ℝ) : ℂ) * Vν y) / ν - Vν y ^ 2 -
        ((lam - ((a * y : ℝ) : ℂ) * V₁ y) / (1 : ℝ) - V₁ y ^ 2)‖ ≤ 80 * a ^ 2 ∧
      ‖(lam - ((a * y : ℝ) : ℂ) * V₁ y) / (1 : ℝ) - V₁ y ^ 2 -
        ((lam - ((a * y : ℝ) : ℂ) * U y) / (1 : ℝ) - U y ^ 2)‖ ≤ 80 * a ^ 2 := by
    intro y hy
    have hy0 : 0 < y := by linarith [hSlo y hy]
    obtain ⟨-, hg1, hgν, -, hV1b, hVνb, hUb, hDb, -⟩ :=
      hA a haA μ hμ0 hμE b hb1 hb2 y (hmem y hy)
    have dV₁ : HasDerivAt V₁ ((lam - ((a * y : ℝ) : ℂ) * V₁ y) / (1 : ℝ) - V₁ y ^ 2) y :=
      logDeriv_riccati one_ne_zero (serSol_hasDerivAt one_pos a (p := 0) (by norm_num) lam y)
        (serSol1_hasDerivAt one_pos a (p := 0) (by norm_num) lam y)
        (serSol_ode one_pos a (p := 0) (by norm_num) lam y) hg1
    have dVν : HasDerivAt Vν (((lam - μ) - ((a * y : ℝ) : ℂ) * Vν y) / ν - Vν y ^ 2) y :=
      logDeriv_riccati hν0.ne' (serSol_hasDerivAt hν0 a (p := 0) (by norm_num) (lam - μ) y)
        (serSol1_hasDerivAt hν0 a (p := 0) (by norm_num) (lam - μ) y)
        (serSol_ode hν0 a (p := 0) (by norm_num) (lam - μ) y) hgν
    have dU : HasDerivAt U ((lam - ((a * y : ℝ) : ℂ) * U y) / (1 : ℝ) - U y ^ 2) y := by
      have hloc : (fun t => gm1 t / gm t) =ᶠ[𝓝 y] U := by
        filter_upwards [Ioi_mem_nhds (show (1 : ℝ) / 2 < y by linarith [hSlo y hy])] with t ht
        exact (hUeq t (le_of_lt ht)).symm
      have hUy : U y = gm1 y / gm y := hUeq y (by linarith [hSlo y hy])
      have h := logDeriv_riccati one_ne_zero (hm y) (hm1 y) (hode y (by linarith [hSlo y hy]))
        (hmnz y)
      rw [← hUy] at h
      exact h.congr_of_eventuallyEq hloc.symm
    have hD0 : V₁ y - U y ≠ 0 := by intro h; rw [h, norm_zero] at hDb; linarith
    refine ⟨((dVν.sub dV₁).div (dV₁.sub dU) hD0), ?_, hDb, ?_, ?_⟩
    · calc ‖Vν y - V₁ y‖ ≤ ‖Vν y‖ + ‖V₁ y‖ := norm_sub_le _ _
        _ ≤ 6 + (4 + 2 * a) := add_le_add hVνb hV1b
        _ ≤ 6 * a := by linarith
    · have hV1n : ‖V₁ y‖ ≤ 5 * a := by linarith
      have hay : ‖((a * y : ℝ) : ℂ)‖ ≤ 2 * a := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        nlinarith [hShi y hy]
      have k1 : ‖(lam - ((a * y : ℝ) : ℂ) * V₁ y) / (1 : ℝ) - V₁ y ^ 2‖ ≤ 40 * a ^ 2 := by
        have e : ((1 : ℝ) : ℂ) = 1 := by simp
        rw [e, div_one]
        calc ‖lam - ((a * y : ℝ) : ℂ) * V₁ y - V₁ y ^ 2‖ ≤
            ‖lam‖ + ‖((a * y : ℝ) : ℂ)‖ * ‖V₁ y‖ + ‖V₁ y‖ ^ 2 := by
              refine (norm_sub_le _ _).trans ?_
              rw [norm_pow]
              refine add_le_add ((norm_sub_le _ _).trans ?_) le_rfl
              rw [norm_mul]
          _ ≤ 2 * a + 2 * a * (5 * a) + (5 * a) ^ 2 := by gcongr
          _ ≤ 40 * a ^ 2 := by nlinarith
      have k2 : ‖((lam - μ) - ((a * y : ℝ) : ℂ) * Vν y) / ν - Vν y ^ 2‖ ≤ 40 * a ^ 2 := by
        have hνc : ‖(ν : ℂ)‖ = ν := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
        calc ‖((lam - μ) - ((a * y : ℝ) : ℂ) * Vν y) / ν - Vν y ^ 2‖ ≤
            (‖lam - μ‖ + ‖((a * y : ℝ) : ℂ)‖ * ‖Vν y‖) / ν + ‖Vν y‖ ^ 2 := by
              refine (norm_sub_le _ _).trans ?_
              rw [norm_pow, norm_div, hνc]
              refine add_le_add (div_le_div_of_nonneg_right ?_ hν0.le) le_rfl
              refine (norm_sub_le _ _).trans ?_
              rw [norm_mul]
          _ ≤ (3 * a + 2 * a * 6) / ν + 6 ^ 2 := by gcongr
          _ ≤ 2 * (15 * a) + 36 := by
              have : (3 * a + 2 * a * 6) / ν ≤ 2 * (15 * a) := by rw [div_le_iff₀ hν0]; nlinarith
              linarith
          _ ≤ 40 * a ^ 2 := by nlinarith
      calc _ ≤ ‖((lam - μ) - ((a * y : ℝ) : ℂ) * Vν y) / ν - Vν y ^ 2‖ +
          ‖(lam - ((a * y : ℝ) : ℂ) * V₁ y) / (1 : ℝ) - V₁ y ^ 2‖ := norm_sub_le _ _
        _ ≤ 40 * a ^ 2 + 40 * a ^ 2 := add_le_add k2 k1
        _ = 80 * a ^ 2 := by ring
    · have hV1n : ‖V₁ y‖ ≤ 5 * a := by linarith
      have hay : ‖((a * y : ℝ) : ℂ)‖ ≤ 2 * a := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        nlinarith [hShi y hy]
      have hUn : ‖U y‖ ≤ 3 * a := by
        have k : ‖U y‖ ≤ ‖U y + ((a * y : ℝ) : ℂ)‖ + ‖((a * y : ℝ) : ℂ)‖ := by
          have := norm_sub_le (U y + ((a * y : ℝ) : ℂ)) ((a * y : ℝ) : ℂ)
          simpa using this
        have k2 : 6 * ‖b‖ / y ≤ 1 := by rw [div_le_one hy0]; linarith [hSlo y hy]
        linarith
      have e : ((1 : ℝ) : ℂ) = 1 := by simp
      have k1 : ‖(lam - ((a * y : ℝ) : ℂ) * V₁ y) / (1 : ℝ) - V₁ y ^ 2‖ ≤ 40 * a ^ 2 := by
        rw [e, div_one]
        calc ‖lam - ((a * y : ℝ) : ℂ) * V₁ y - V₁ y ^ 2‖ ≤
            ‖lam‖ + ‖((a * y : ℝ) : ℂ)‖ * ‖V₁ y‖ + ‖V₁ y‖ ^ 2 := by
              refine (norm_sub_le _ _).trans ?_
              rw [norm_pow]
              refine add_le_add ((norm_sub_le _ _).trans ?_) le_rfl
              rw [norm_mul]
          _ ≤ 2 * a + 2 * a * (5 * a) + (5 * a) ^ 2 := by gcongr
          _ ≤ 40 * a ^ 2 := by nlinarith
      have k2 : ‖(lam - ((a * y : ℝ) : ℂ) * U y) / (1 : ℝ) - U y ^ 2‖ ≤ 40 * a ^ 2 := by
        rw [e, div_one]
        calc ‖lam - ((a * y : ℝ) : ℂ) * U y - U y ^ 2‖ ≤
            ‖lam‖ + ‖((a * y : ℝ) : ℂ)‖ * ‖U y‖ + ‖U y‖ ^ 2 := by
              refine (norm_sub_le _ _).trans ?_
              rw [norm_pow]
              refine add_le_add ((norm_sub_le _ _).trans ?_) le_rfl
              rw [norm_mul]
          _ ≤ 2 * a + 2 * a * (3 * a) + (3 * a) ^ 2 := by gcongr
          _ ≤ 40 * a ^ 2 := by nlinarith
      calc _ ≤ ‖(lam - ((a * y : ℝ) : ℂ) * V₁ y) / (1 : ℝ) - V₁ y ^ 2‖ +
          ‖(lam - ((a * y : ℝ) : ℂ) * U y) / (1 : ℝ) - U y ^ 2‖ := norm_sub_le _ _
        _ ≤ 40 * a ^ 2 + 40 * a ^ 2 := add_le_add k1 k2
        _ = 80 * a ^ 2 := by ring
  have hxS : x ∈ S := by
    have := abs_le.mp hx
    exact ⟨by linarith, by linarith⟩
  have h1S : (1 : ℝ) ∈ S := ⟨by linarith [show (0 : ℝ) ≤ 1 / a ^ 2 by positivity],
    by linarith [show (0 : ℝ) ≤ 1 / a ^ 2 by positivity]⟩
  have hconv : Convex ℝ S := convex_Icc _ _
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := pocketQ a ν μ b) (C := 2400000 * a)
    (fun y hy => (hderiv y hy).1.hasDerivWithinAt)
    (fun y hy => by
      obtain ⟨-, hN, hD, hN', hD'⟩ := hderiv y hy
      exact quot_deriv_norm ha1 hN hN' hD hD') hconv h1S hxS
  rw [pocketQ_one] at hmvt
  rwa [Real.norm_eq_abs] at hmvt

/-- Enlarged pocket outer data on `7/2 ≤ N₀ ≤ |b|ℰ_a ≤ 2a²/(1-ν)`, `μℰ_a ≤ 3`. -/
theorem pocket_outer_enlarged {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {N₀ : ℝ}
    (hN₀ : 7 / 2 ≤ N₀) :
    ∃ A : ℝ, 10000 ≤ A ∧ ∀ a, A ≤ a → ∀ μ : ℝ, 0 ≤ μ → μ * kumG (a / 2) ≤ 3 → ∀ b : ℂ,
      N₀ ≤ ‖b‖ * kumG (a / 2) → ‖b‖ * kumG (a / 2) ≤ 2 * a ^ 2 / (1 - ν) →
      ‖b‖ ≤ 1 / 8064 ∧
      (∀ x, |x - 1| ≤ 1 / a ^ 2 → serSol ν a 0 (2 * a * b - a - μ) x ≠ 0 ∧
        serSol 1 a 0 (2 * a * b - a) x ≠ 0 ∧ ‖evenV ν a (2 * a * b - a - μ) x‖ ≤ 8) ∧
      ∃ gm gm1 gm2 : ℝ → ℂ, (∀ x, HasDerivAt gm (gm1 x) x) ∧ (∀ x, HasDerivAt gm1 (gm2 x) x) ∧
        (∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x = (2 * a * b - a) * gm x) ∧
        (∀ x, gm x ≠ 0) ∧ recU1 a (2 * a * b - a) = gm1 1 / gm 1 ∧
        (∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ 8) ∧
        (∀ x, |x - 1| ≤ 1 / a ^ 2 →
          evenV 1 a (2 * a * b - a) x - gm1 x / gm x ≠ 0 ∧
          ‖chatC a ν μ (2 * a * b) gm gm1 x - cOut a ν μ (2 * a * b)‖ ≤ 2400000 * a * |x - 1|) ∧
        ‖cOut a ν μ (2 * a * b)‖ ≤ 100 := by
  obtain ⟨A₁, hA₁⟩ := pocket_endpoints_enlarged hν1 hν2 hN₀
  obtain ⟨A₂, hA₂⟩ := pocket_reduction_lipschitz_enlarged hν1 hν2 hN₀
  refine ⟨max (max A₁ A₂) 10000, le_max_right _ _, fun a ha μ hμ0 hμE b hb1 hb2 => ?_⟩
  have haA₁ : A₁ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have haA₂ : A₂ ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have ha1 : 10000 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have hE := hA₁ a haA₁ μ hμ0 hμE b hb1 hb2
  have hL := hA₂ a haA₂ μ hμ0 hμE b hb1 hb2
  have hb : ‖b‖ ≤ 1 / 8064 := (hE 1 (by rw [sub_self, abs_zero]; positivity)).1
  have hlam : 32 * ‖2 * (a : ℂ) * b - a‖ ≤ (a / 2) ^ 2 := by
    have h1 : ‖2 * (a : ℂ) * b - a‖ ≤ 2 * a := by
      calc ‖2 * (a : ℂ) * b - a‖ ≤ ‖2 * (a : ℂ) * b‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
        _ = 2 * a * ‖b‖ + a := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; norm_num
        _ ≤ 2 * a := by nlinarith
    nlinarith
  obtain ⟨gm, gm1, gm2, hm, hm1, hode, hgnz, hrecl⟩ := recUlow_eq_fixed (by linarith) hlam
  have hrec : recU1 a (2 * a * b - a) = gm1 1 / gm 1 := by
    rw [recU1_eq_recUlow]; exact hrecl 1 (by norm_num)
  refine ⟨hb, fun x hx => ?_, gm, gm1, gm2, hm, hm1, fun x hx => ?_, hgnz, hrec, fun x hx => ?_,
    fun x hx => ?_, ?_⟩
  · obtain ⟨-, h2, h3, -, -, h6, -⟩ := hE x hx
    exact ⟨h3, h2, h6.trans (by norm_num)⟩
  · have := hode x hx; rw [Complex.ofReal_one, one_mul] at this; exact this
  · have hbr := pocket_thermal_branch_at (a := a) (by linarith) hx (b := b) (by linarith)
    rw [hrecl x hx] at hbr
    have hx0 : 0 < x := by linarith
    have h2b : ‖2 * b / (x : ℂ)‖ ≤ 4 * ‖b‖ := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
      norm_num; rw [div_le_iff₀ hx0]; nlinarith [norm_nonneg b]
    have h3 : 1248 * ‖b‖ / (a * x ^ 3) ≤ 1248 * ‖b‖ * 8 / a := by
      rw [div_le_div_iff₀ (by positivity) ha0]
      have hx3 : 1 / 8 ≤ x ^ 3 := by
        have : (1 / 2 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
        linarith
      have := norm_nonneg b
      nlinarith [mul_nonneg (mul_nonneg this ha0.le) (show (0 : ℝ) ≤ 8 * x ^ 3 - 1 by linarith)]
    have e : gm1 x / gm x + ((a * x : ℝ) : ℂ) =
        (gm1 x / gm x + ((a * x : ℝ) : ℂ) + 2 * b / x) - 2 * b / x := by ring
    rw [e]
    calc ‖(gm1 x / gm x + ((a * x : ℝ) : ℂ) + 2 * b / x) - 2 * b / x‖
        ≤ ‖gm1 x / gm x + ((a * x : ℝ) : ℂ) + 2 * b / x‖ + ‖2 * b / (x : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1248 * ‖b‖ * 8 / a + 4 * ‖b‖ := add_le_add (hbr.trans h3) h2b
      _ ≤ 8 := by
          have : 1248 * ‖b‖ * 8 / a ≤ 1248 * ‖b‖ * 8 / 1 :=
            div_le_div_of_nonneg_left (by positivity) one_pos (by linarith)
          nlinarith [norm_nonneg b]
  · have hx12 : 1 / 2 ≤ x := by
      have := abs_le.mp hx
      have h1 : 1 / a ^ 2 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith [this.1]
    obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := hE x hx
    rw [hrecl x hx12] at h8
    have hU : evenV 1 a (2 * a * b - a) x - gm1 x / gm x ≠ 0 := by
      intro h0
      have : ‖evenV 1 a (2 * a * b - a) x - gm1 x / gm x‖ = 0 := by rw [h0, norm_zero]
      unfold evenV at this; linarith
    refine ⟨hU, ?_⟩
    have hq : chatC a ν μ (2 * a * b) gm gm1 x = pocketQ a ν μ b x := by
      unfold chatC pocketQ evenV; rw [hrecl x hx12]
    rw [hq]; exact hL x hx
  · obtain ⟨-, -, -, -, h5, h6, -, h8, -⟩ := hE 1 (by rw [sub_self, abs_zero]; positivity)
    rw [← pocketQ_one]
    unfold pocketQ
    rw [norm_div]
    have hD : 0 < ‖serSol1 1 a 0 (2 * a * b - a) 1 / serSol 1 a 0 (2 * a * b - a) 1 -
        recUlow 1 a 1 (2 * a * b - a)‖ := lt_of_lt_of_le (by positivity) h8
    rw [div_le_iff₀ hD]
    have hN : ‖serSol1 ν a 0 (2 * a * b - a - μ) 1 / serSol ν a 0 (2 * a * b - a - μ) 1 -
        serSol1 1 a 0 (2 * a * b - a) 1 / serSol 1 a 0 (2 * a * b - a) 1‖ ≤
        6 + (4 + 2 * a) := (norm_sub_le _ _).trans (add_le_add h6 h5)
    linarith

set_option maxHeartbeats 1000000 in
/-- Enlarged pocket scalar facts for `7/2 ≤ N₀ ≤ |b|ℰ_a`. -/
theorem pocket_scalars_enlarged : ∃ A : ℝ, 64 ≤ A ∧ ∀ a, A ≤ a → ∀ P Z c₀ N₀ : ℝ, ∀ b : ℂ,
    Pstar a ≤ 2 * P → P ≤ 2 * Pstar a → 7 / 2 ≤ N₀ → N₀ ≤ ‖b‖ * kumG (a / 2) → 0 ≤ Z →
    18 * a * (Z + |c₀|) ≤ P → 2 * Z ≤ P →
    a ^ 2 / P ≤ ‖2 * (a : ℂ) * b‖ ∧
    (hermC a 0)⁻¹ ^ 2 * Real.sqrt (2 * Z / P) * Real.exp (-(a * xof P c₀ (-Z) ^ 2) / 2) ≤
      (3 * 8 - 6) * ‖2 * (a : ℂ) * b‖ ∧
    Real.exp (-((4 * 8 + 5) * a + 13)) / (2 * (1 + 8 + 2 * a) ^ 2) ≤ ‖2 * (a : ℂ) * b‖ * (8 / a) := by
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 2 + (7 * (672 * Real.exp 6 + 12) + 12) / 64 := ⟨_, rfl⟩
  have hK₀0 : 0 < K₀ := by rw [hK₀]; positivity
  refine ⟨max 64 (max (2 * K₀) 100), le_max_left _ _, fun a ha P Z c₀ N₀ b hP1 hP2 hN₀ hb hZ hw hZP => ?_⟩
  have ha64 : 64 ≤ a := le_trans (le_max_left _ _) ha
  have haK : 2 * K₀ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha
  have ha0 : 0 < a := by linarith
  obtain ⟨E, hEd⟩ : ∃ E : ℝ, E = Real.sqrt (2 * π * a) * Real.exp (a / 2) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hEd]; positivity
  have hPs' := abs_le.mp (Pstar_asymp ha0)
  rw [← hEd] at hPs'
  have hE8 : 8 ≤ E := by
    have h1 : 1 ≤ Real.sqrt (2 * π * a) := by
      have : (1 : ℝ) ≤ 2 * π * a := by nlinarith [Real.pi_gt_three]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ _ := Real.sqrt_le_sqrt this
    have h2 : 8 ≤ Real.exp (a / 2) := by have := Real.add_one_le_exp (a / 2); linarith
    rw [hEd]; nlinarith
  have hP3 : 3 ≤ P := by linarith [hPs'.1]
  have hP0 : 0 < P := by linarith
  have hG := kumG_half_asymp (by linarith : (24 : ℝ) ≤ a)
  rw [← hEd, ← hK₀] at hG
  have hG2 : kumG (a / 2) * a / E ≤ 3 / 2 := by
    have := (abs_le.mp hG).2
    have h : K₀ / a ≤ 1 / 2 := by rw [div_le_iff₀ ha0]; linarith
    linarith
  have hGle : kumG (a / 2) * a ≤ 3 / 2 * E := by
    rw [div_le_iff₀ hE0] at hG2; linarith
  have hGP : kumG (a / 2) * a ≤ 6 * P := by linarith [hPs'.1]
  have hz : ‖2 * (a : ℂ) * b‖ = 2 * a * ‖b‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; norm_num
  have hzlow : a ^ 2 / P ≤ ‖2 * (a : ℂ) * b‖ := by
    rw [hz, div_le_iff₀ hP0]
    have h1 : 7 / 2 * a ≤ ‖b‖ * (kumG (a / 2) * a) := by
      have := mul_le_mul_of_nonneg_right (hN₀.trans hb) ha0.le
      linarith
    have h2 : ‖b‖ * (kumG (a / 2) * a) ≤ ‖b‖ * (6 * P) :=
      mul_le_mul_of_nonneg_left hGP (norm_nonneg _)
    nlinarith
  refine ⟨hzlow, ?_, ?_⟩
  · have hh := hermC_zero_inv_sq_le (by linarith : (1 : ℝ) ≤ a)
    have hs2 : Real.sqrt (2 * Z / P) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one hP0]; exact hZP
    obtain ⟨xc, hxcd⟩ : ∃ xc, xc = xof P c₀ (-Z) := ⟨_, rfl⟩
    rw [← hxcd]
    obtain ⟨ε, hεd⟩ : ∃ ε, ε = (Z + |c₀|) / P := ⟨_, rfl⟩
    have hε0 : 0 ≤ ε := by rw [hεd]; positivity
    have haε : a * ε ≤ 1 / 18 := by rw [hεd, mul_div_assoc', div_le_iff₀ hP0]; linarith
    have hε1 : ε ≤ 1 / 2 := by nlinarith
    have hxc1 : 1 - ε ≤ xc := by
      rw [hxcd, hεd]; unfold xof
      have h1 : -(Z + |c₀|) ≤ -Z - c₀ := by linarith [le_abs_self c₀]
      have h2 := div_le_div_of_nonneg_right h1 hP0.le
      rw [neg_div] at h2; linarith
    have hxc0 : 0 ≤ xc := by linarith
    have hsq : 1 - 2 * ε ≤ xc ^ 2 := by nlinarith
    have hexp : Real.exp (-(a * xc ^ 2) / 2) ≤ 2 * Real.exp (-(a / 2)) := by
      have h1 : -(a * xc ^ 2) / 2 ≤ -(a / 2) + a * ε := by
        have := mul_le_mul_of_nonneg_left hsq ha0.le; nlinarith
      have h2 : Real.exp (a * ε) ≤ 2 :=
        calc Real.exp (a * ε) ≤ Real.exp (Real.log 2) :=
              Real.exp_le_exp.mpr (by have := Real.log_two_gt_d9; linarith)
          _ = 2 := Real.exp_log (by norm_num)
      calc Real.exp (-(a * xc ^ 2) / 2) ≤ Real.exp (-(a / 2) + a * ε) := Real.exp_le_exp.mpr h1
        _ = Real.exp (-(a / 2)) * Real.exp (a * ε) := Real.exp_add _ _
        _ ≤ Real.exp (-(a / 2)) * 2 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = 2 * Real.exp (-(a / 2)) := by ring
    have hea : Real.exp (-(a / 2)) * P ≤ 4 * Real.sqrt (2 * π * a) := by
      have h1 : P ≤ 4 * E := by linarith [hPs'.2]
      have h2 : Real.exp (-(a / 2)) * E = Real.sqrt (2 * π * a) := by
        rw [hEd, ← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; simp
      calc Real.exp (-(a / 2)) * P ≤ Real.exp (-(a / 2)) * (4 * E) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = 4 * Real.sqrt (2 * π * a) := by rw [← h2]; ring
    have hs3 := sqrt_two_pi_mul_le ha0.le
    have hsa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0.le
    have hkey : (hermC a 0)⁻¹ ^ 2 * Real.sqrt (2 * Z / P) * Real.exp (-(a * xc ^ 2) / 2) * P ≤
        24 * a := by
      calc (hermC a 0)⁻¹ ^ 2 * Real.sqrt (2 * Z / P) * Real.exp (-(a * xc ^ 2) / 2) * P
          ≤ Real.sqrt a * 1 * (2 * Real.exp (-(a / 2))) * P := by gcongr
        _ = 2 * Real.sqrt a * (Real.exp (-(a / 2)) * P) := by ring
        _ ≤ 2 * Real.sqrt a * (4 * (3 * Real.sqrt a)) :=
            mul_le_mul_of_nonneg_left (hea.trans (by linarith [hs3])) (by positivity)
        _ = 24 * a := by
            rw [show 2 * Real.sqrt a * (4 * (3 * Real.sqrt a)) = 24 * (Real.sqrt a * Real.sqrt a) by
              ring, hsa]
    have h18 : 24 * a ≤ (3 * 8 - 6) * (a ^ 2 / P) * P := by
      rw [mul_assoc, div_mul_cancel₀ _ hP0.ne']; nlinarith
    exact (le_of_mul_le_mul_right (hkey.trans h18) hP0).trans
      (mul_le_mul_of_nonneg_left hzlow (by norm_num))
  · have hPe : P ≤ Real.exp (36 * a) := by
      have h1 : P ≤ 4 * E := by linarith [hPs'.2]
      have h2 : Real.sqrt (2 * π * a) ≤ Real.exp (a / 2) := by
        have h3 := sqrt_two_pi_mul_le ha0.le
        have h4 : 3 * Real.sqrt a ≤ a := by
          have hsa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0.le
          have h8 : 8 ≤ Real.sqrt a := by
            calc (8 : ℝ) = Real.sqrt (8 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
              _ ≤ Real.sqrt a := Real.sqrt_le_sqrt (by linarith)
          nlinarith
        linarith [le_exp_half_of_ge ha64]
      have h5 : 4 ≤ Real.exp (35 * a) := by have := Real.add_one_le_exp (35 * a); linarith
      have h6 : 4 * E ≤ Real.exp (36 * a) := by
        rw [hEd]
        calc 4 * (Real.sqrt (2 * π * a) * Real.exp (a / 2)) ≤
              Real.exp (35 * a) * (Real.exp (a / 2) * Real.exp (a / 2)) := by gcongr
          _ = Real.exp (36 * a) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      linarith
    have hz8 : 8 * a * Real.exp (-(36 * a)) ≤ ‖2 * (a : ℂ) * b‖ * (8 / a) := by
      have h1 : a ^ 2 / Real.exp (36 * a) ≤ a ^ 2 / P :=
        div_le_div_of_nonneg_left (by positivity) hP0 hPe
      have h2 : a ^ 2 / Real.exp (36 * a) * (8 / a) = 8 * a * Real.exp (-(36 * a)) := by
        rw [Real.exp_neg]; field_simp
      rw [← h2]
      exact mul_le_mul_of_nonneg_right (h1.trans hzlow) (by positivity)
    refine le_trans ?_ hz8
    have h1 : Real.exp (-((4 * 8 + 5) * a + 13)) ≤ Real.exp (-(36 * a)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : 1 ≤ 2 * (1 + 8 + 2 * a) ^ 2 := by nlinarith
    have h3 : Real.exp (-((4 * 8 + 5) * a + 13)) / (2 * (1 + 8 + 2 * a) ^ 2) ≤
        Real.exp (-((4 * 8 + 5) * a + 13)) := div_le_self (Real.exp_pos _).le h2
    have h4 : Real.exp (-(36 * a)) ≤ 8 * a * Real.exp (-(36 * a)) := by
      have := Real.exp_pos (-(36 * a)); nlinarith
    exact h3.trans (h1.trans h4)

/-- The shift satisfies `μℰ_a ≤ 3` (in fact `≤ 1`) for large `a`. -/
theorem shift_kumG_eventually_three {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ A : ℝ, 64 ≤ A ∧ ∀ a, A ≤ a → ∀ μ : ℝ, 0 ≤ μ →
      μ ≤ 12 * a * Real.sqrt a * Real.exp (-(a / (2 * ν))) → μ * kumG (a / 2) ≤ 3 := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = 1 / (2 * ν) - 1 / 2 := ⟨_, rfl⟩
  have hκ : 0 < κ := by
    rw [hκd, sub_pos, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 2 + (7 * (672 * Real.exp 6 + 12) + 12) / 64 := ⟨_, rfl⟩
  have hK₀0 : 0 < K₀ := by rw [hK₀]; positivity
  refine ⟨max 64 (max K₀ (144 / κ ^ 2)), le_max_left _ _, fun a ha μ hμ0 hμ => ?_⟩
  have ha64 : 64 ≤ a := le_trans (le_max_left _ _) ha
  have haK : K₀ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha
  have haκ : 144 / κ ^ 2 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha
  have ha0 : 0 < a := by linarith
  have hG := kumG_half_asymp (by linarith : (24 : ℝ) ≤ a)
  rw [← hK₀] at hG
  have hE0 : 0 < Real.sqrt (2 * π * a) * Real.exp (a / 2) := by positivity
  have hG2 : kumG (a / 2) * a ≤ 2 * (Real.sqrt (2 * π * a) * Real.exp (a / 2)) := by
    have := (abs_le.mp hG).2
    have h : K₀ / a ≤ 1 := by rw [div_le_one ha0]; exact haK
    have h2 : kumG (a / 2) * a / (Real.sqrt (2 * π * a) * Real.exp (a / 2)) ≤ 2 := by linarith
    rwa [div_le_iff₀ hE0] at h2
  have hs3 := sqrt_two_pi_mul_le ha0.le
  have hG3 : kumG (a / 2) * a ≤ 6 * Real.sqrt a * Real.exp (a / 2) := by
    have := mul_le_mul_of_nonneg_right hs3 (Real.exp_pos (a / 2)).le; linarith
  have hGpos : 0 < kumG (a / 2) := kumG_pos (by linarith)
  have hexp : 72 * a ≤ Real.exp (κ * a) := by
    have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ κ * a by positivity)
    have h2 : 144 ≤ κ ^ 2 * a := by rw [div_le_iff₀ (by positivity)] at haκ; linarith
    nlinarith
  have hsa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0.le
  have hsplit : Real.exp (-(a / (2 * ν))) * Real.exp (a / 2) = Real.exp (-(κ * a)) := by
    rw [← Real.exp_add, hκd]; congr 1; field_simp; ring
  have key : μ * kumG (a / 2) * a ≤ 72 * a * a * Real.exp (-(κ * a)) := by
    calc μ * kumG (a / 2) * a = μ * (kumG (a / 2) * a) := by ring
      _ ≤ (12 * a * Real.sqrt a * Real.exp (-(a / (2 * ν)))) *
            (6 * Real.sqrt a * Real.exp (a / 2)) :=
          mul_le_mul hμ hG3 (by positivity) (by positivity)
      _ = 72 * a * (Real.sqrt a * Real.sqrt a) *
            (Real.exp (-(a / (2 * ν))) * Real.exp (a / 2)) := by ring
      _ = 72 * a * a * Real.exp (-(κ * a)) := by rw [hsa, hsplit]
  have h3 : 72 * a * a * Real.exp (-(κ * a)) ≤ 3 * a := by
    rw [Real.exp_neg]
    have he := Real.exp_pos (κ * a)
    rw [mul_inv_le_iff₀ he]
    nlinarith
  exact le_of_mul_le_mul_right (by linarith) ha0

end EnlargedEndpoints

/-! ### Pocket reduction at one parameter with the `N(a)/P` block error -/

section PocketReductionAtP

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **The pocket reduction estimate at one parameter with `blockErrP`**: upgrades
`pocket_reduction_at` (`RedPocketAssembly.lean`) to use `red_opnorm_pocket_P` (`blockErrP`) on an
arbitrary annulus `N₀ ≤ ‖b‖ℰ_a ≤ U`, and additionally records resolvent membership `z ∈ nonEig`. -/
theorem pocket_reduction_at_P {β ν N₀ U a : ℝ} {y : V5} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (ha : 0 < a) (Pr : CoupledProfile)
    (hPE : Pr.E = profE K K' β ν y) (hPμ0 : 0 ≤ Pr.μ) (hPμ1 : Pr.μ ≤ 1)
    (hPF : ∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0))
    (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hPFb : ∀ x, Pr.F x ≤ 100 * ν * Pstar a ^ 2) (hPstar0 : 0 ≤ Pstar a)
    {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {Cf0 : ℝ} (hCf00 : 0 ≤ Cf0) {ξm KN C : ℝ}
    (hzΦ : ∀ z : ℂ, -(a / 16) ≤ z.re → z ≠ 0 →
      z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (hΦadj : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -(a / 16) ≤ z.re → a ^ 2 / asmP K K' β ν y ξm ≤ ‖z‖ →
      ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
        ∀ t, 0 ≤ t → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) t‖ ≤
          Cf0 * asmP K K' β ν y ξm ^ 4 * ‖g‖)
    (hΦP : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -(a / 16) ≤ z.re → a ^ 2 / asmP K K' β ν y ξm ≤ ‖z‖ →
      ‖Φ z‖ ≤ asmP K K' β ν y ξm)
    (hout : ∀ b : ℂ, N₀ ≤ ‖b‖ * kumG (a / 2) → ‖b‖ * kumG (a / 2) ≤ U →
      ‖b‖ ≤ 1 / 8064 ∧
      (∀ x, |x - 1| ≤ 1 / a ^ 2 →
        serSol ν a 0 (2 * a * b - a - Pr.μ) x ≠ 0 ∧
        serSol 1 a 0 (2 * a * b - a) x ≠ 0 ∧
        ‖evenV ν a (2 * a * b - a - Pr.μ) x‖ ≤ 8) ∧
      ∃ gm gm1 gm2 : ℝ → ℂ, (∀ x, HasDerivAt gm (gm1 x) x) ∧ (∀ x, HasDerivAt gm1 (gm2 x) x) ∧
        (∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x = (2 * a * b - a) * gm x) ∧
        (∀ x, gm x ≠ 0) ∧ recU1 a (2 * a * b - a) = gm1 1 / gm 1 ∧
        (∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ 8) ∧
        (∀ x, |x - 1| ≤ 1 / a ^ 2 →
          evenV 1 a (2 * a * b - a) x - gm1 x / gm x ≠ 0 ∧
          ‖chatC a ν Pr.μ (2 * a * b) gm gm1 x -
            cOut a ν Pr.μ (2 * a * b)‖ ≤ 2400000 * a * |x - 1|) ∧
        ‖cOut a ν Pr.μ (2 * a * b)‖ ≤ 100)
    (hsc : ∀ b : ℂ, N₀ ≤ ‖b‖ * kumG (a / 2) →
      a ^ 2 / asmP K K' β ν y ξm ≤ ‖2 * (a : ℂ) * b‖ ∧
      (hermC a 0)⁻¹ ^ 2 *
          Real.sqrt (2 * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) / asmP K K' β ν y ξm) *
          Real.exp (-(a * xof (asmP K K' β ν y ξm) innerC0
            (-((KN + 96) * Real.log (asmP K K' β ν y ξm))) ^ 2) / 2) ≤
        (3 * 8 - 6) * ‖2 * (a : ℂ) * b‖ ∧
      Real.exp (-((4 * 8 + 5) * a + 13)) / (2 * (1 + 8 + 2 * a) ^ 2) ≤
        ‖2 * (a : ℂ) * b‖ * (8 / a))
    (hmax : ∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm)
    (Fa : AsmFacts K K' β ν y) (hPs0 : 0 < asmP K K' β ν y ξm) (ha64 : 64 ≤ a)
    (hPup8 : asmP K K' β ν y ξm ≤ 8 * Real.sqrt a * Real.exp (a / 2))
    (hrel : ∀ η, |η| ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) →
      |momQ K K' β ν y (asmP K K' β ν y ξm) η / innerQ η - 1| ≤
        C * a ^ 6 / asmP K K' β ν y ξm ∧
      |momF K K' β ν y (asmP K K' β ν y ξm) η / innerTheta η - 1| ≤
        C * a ^ 6 / asmP K K' β ν y ξm)
    (hhot : ∀ η ∈ Icc 0 (asmP K K' β ν y ξm),
      1 / 9 ≤ momQ K K' β ν y (asmP K K' β ν y ξm) η)
    (hc0 : innerC0 - asmP K K' β ν y ξm < -(KN * Real.log (asmP K K' β ν y ξm)))
    (htail : (∫ η in (innerC0 - asmP K K' β ν y ξm)..(-(KN *
        Real.log (asmP K K' β ν y ξm))),
        momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) +
      (∫ η in Ioi (KN * Real.log (asmP K K' β ν y ξm)),
        momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) ≤
      asmP K K' β ν y ξm ^ (-(((20 : ℕ) : ℝ) + 1)))
    (hcold : ∀ ξ ∈ Icc 0 (1 + (-(KN * Real.log (asmP K K' β ν y ξm)) - innerC0) /
        asmP K K' β ν y ξm),
      Real.exp (asmW K K' β ν y ξ) ≤ asmP K K' β ν y ξm ^ (-(12 * 8 + 30 : ℝ)))
    (hKN0 : 0 < KN) (hlog1 : 1 ≤ Real.log (asmP K K' β ν y ξm))
    (hwin : 21 ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) ∧
      |innerC0| + 1 ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) ∧
      4 * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      8 * (8 + a) * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      18 * a * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      3 * C * a ^ 6 / asmP K K' β ν y ξm ≤ 1 / 4 ∧
      2 * Real.exp a * (1 / asmP K K' β ν y ξm ^ 13) ≤ 1 ∧
      (KN + 96) * Real.log (asmP K K' β ν y ξm) + 1 ≤ asmP K K' β ν y ξm ∧
      1 ≤ asmP K K' β ν y ξm ∧
      Real.exp (-((12 * 8 + 30) * Real.log (asmP K K' β ν y ξm))) ≤
        1 / asmP K K' β ν y ξm ^ 13 * Real.exp (-((4 * 8 + 5) * a + 13)) /
          (2 * (1 + 8 + 2 * a) ^ 2))
    (hwide : a ^ 2 * ((KN + 96) * Real.log (asmP K K' β ν y ξm) + |innerC0|) ≤
      asmP K K' β ν y ξm)
    {εr : ℝ}
    (hfin : ∀ Ks Kn Cf : ℝ, 0 ≤ Ks → Ks ≤ 7 * a * asmP K K' β ν y ξm → 0 ≤ Kn →
      Kn ≤ 2 * asmP K K' β ν y ξm → 0 ≤ Cf → Cf ≤ Cf0 * asmP K K' β ν y ξm ^ 4 →
      blockErrP a (asmP K K' β ν y ξm) innerC0
          ((KN + 96) * Real.log (asmP K K' β ν y ξm)) (3 * C * a ^ 6 / asmP K K' β ν y ξm)
          8 (1 / 2) (1 / 9) (1 / asmP K K' β ν y ξm ^ 13)
          (2400000 * a * (((KN + 96) * Real.log (asmP K K' β ν y ξm) + |innerC0|) /
            asmP K K' β ν y ξm)) 100 +
        2 * tailErrG a Ks Kn (10 * Pstar a)
          (ν * asmP K K' β ν y ξm ^ 2 * (1 / 2)) (asmP K K' β ν y ξm) Cf
          (1 / asmP K K' β ν y ξm ^ 20) ((KN + 96) * Real.log (asmP K K' β ν y ξm) - 1) 100 ≤
        εr) :
    ∀ b : ℂ, N₀ ≤ ‖b‖ * kumG (a / 2) → ‖b‖ * kumG (a / 2) ≤ U →
      (2 * (a : ℂ) * b) ∈ nonEig (ouGenLin ha) ∧
      (2 * (a : ℂ) * b) ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) ∧
      ‖conjU (gaugeU (a := a) (c₀ := innerC0) hPs0).symm
          (schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME (Γ (2 * a * b))
            (Φ (2 * a * b))) -
        thresholdOp - cOut a ν Pr.μ (2 * a * b) • (innerSL ℂ vL).smulRight uL‖ ≤ εr := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨hZ21, hc0Z, h4Z, hLPw, hτP, hδ14, hεEa, hZ1P, hP1, hcoldε⟩ := hwin
  set Ps := asmP K K' β ν y ξm with hPsdef
  set Z := (KN + 96) * Real.log Ps with hZdef
  have hxc : 1 / 2 ≤ xof Ps innerC0 (-Z) := by
    unfold xof
    have : -(1 / 2 : ℝ) ≤ (-Z - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; linarith [le_abs_self innerC0]
    linarith
  have hx : ∀ η ∈ Icc (-Z) Z, 0 ≤ xof Ps innerC0 η := by
    intro η hη
    have : xof Ps innerC0 (-Z) ≤ xof Ps innerC0 η := by
      unfold xof
      have := div_le_div_of_nonneg_right (show -Z - innerC0 ≤ η - innerC0 by linarith [hη.1])
        hPs0.le
      linarith
    linarith
  have hε0 : 0 ≤ C * a ^ 6 / Ps := by
    by_contra hneg; push Not at hneg
    have h0 := (hrel 0 (by rw [abs_zero]; positivity)).1
    linarith [abs_nonneg (momQ K K' β ν y Ps 0 / innerQ 0 - 1)]
  have hrel' : ∀ η ∈ Icc (-Z) Z,
      |momQ K K' β ν y Ps η / innerQ η - 1| ≤ C * a ^ 6 / Ps ∧
      |momF K K' β ν y Ps η / innerTheta η - 1| ≤ C * a ^ 6 / Ps :=
    fun η hη => hrel η (abs_le.mpr ⟨hη.1, hη.2⟩)
  have h3e : 3 * C * a ^ 6 / Ps = 3 * (C * a ^ 6 / Ps) := by ring
  have hε1 : C * a ^ 6 / Ps ≤ 1 := by linarith
  have hεδ : 3 * (C * a ^ 6 / Ps) ≤ 3 * C * a ^ 6 / Ps := le_of_eq h3e.symm
  have hKNZ : KN * Real.log Ps ≤ Z - 1 := by rw [hZdef]; nlinarith
  have hFR : ∀ x, 0 < x → Pr.F x = asmR K K' β ν y x := by
    intro x hx0; rw [hPF]; unfold profE asmR; rw [max_eq_left hx0.le]
  obtain ⟨hTi, hT⟩ := family_tail_mass_pow (k := 20) Fa hPs0 hKNZ (by positivity) hc0 htail hFR
  have hcut1 : |xof Ps innerC0 (-Z) - 1| ≤ (Z + |innerC0|) / Ps := by
    refine (one_sub_xof_le hPs0).trans ?_
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (by rw [abs_of_nonneg
      (by linarith : (0 : ℝ) ≤ Z)])) hPs0.le
  have hcuta : (Z + |innerC0|) / Ps ≤ 1 / a ^ 2 := by
    rw [div_le_div_iff₀ hPs0 (by positivity)]; linarith
  have hwinZ : a * (Z + |innerC0|) ≤ Ps := by
    have ha12 : a ≤ a ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right ha12 (show 0 ≤ Z + |innerC0| by positivity)
    linarith
  intro b hb1 hb2
  obtain ⟨hbsmall, hVx, gm, gm1, gm2, hm, hm1, hgode, hgnz, hrec, hgU, hcut, hcb⟩ :=
    hout b hb1 hb2
  obtain ⟨hzlow, hKp, hcoldz⟩ := hsc b hb1
  have hz : ‖2 * (a : ℂ) * b‖ = 2 * a * ‖b‖ := scaled_norm ha.le b
  have hzs : ‖2 * (a : ℂ) * b‖ ≤ a / 2 := by rw [hz]; nlinarith [norm_nonneg b]
  have hzn : ‖2 * (a : ℂ) * b‖ ≤ 8 * a := by linarith
  have hzs16 : ‖2 * (a : ℂ) * b‖ ≤ a / 16 := by rw [hz]; nlinarith [norm_nonneg b]
  have hzre : -(a / 16) ≤ (2 * (a : ℂ) * b).re := by
    have h := Complex.abs_re_le_norm (2 * (a : ℂ) * b)
    linarith [(abs_le.mp h).1]
  have hzpos : 0 < ‖2 * (a : ℂ) * b‖ := lt_of_lt_of_le (by positivity) hzlow
  have hz0 : 2 * (a : ℂ) * b ≠ 0 := norm_pos_iff.mp hzpos
  have hzΓ : 2 * (a : ℂ) * b ∈ nonEig (ouGenLin ha) := mem_nonEig_ouGenLin ha (by linarith) hz0
  have hzΓ' : (starRingEnd ℂ) (2 * (a : ℂ) * b) ∈ nonEig (ouGenLin ha) := by
    refine mem_nonEig_ouGenLin ha (by rw [Complex.conj_re]; linarith) fun h => ?_
    have := congrArg norm h
    rw [Complex.norm_conj, norm_zero] at this
    linarith
  have hzΦ' := hzΦ _ hzre hz0
  refine ⟨hzΓ, hzΦ', ?_⟩
  have B : BlockHyp a ν Pr.μ Ps innerC0 Z (3 * C * a ^ 6 / Ps) 8 (1 / 2) (1 / 9)
      (1 / Ps ^ 13) (2 * (a : ℂ) * b) Pr.E Pr.F := by
    refine ⟨ha64, by norm_num, by linarith, hν1, hν2, hPμ0, hPμ1, hzre, hzn, hP1, hZ21, hc0Z,
      h4Z, hLPw, hτP, by rw [h3e]; linarith, hδ14, hPEc, Pr.hE0, by norm_num, ?_, hPFc, Pr.hF0,
      ?_, ?_, by norm_num, ?_, by positivity, hεEa, ?_, ?_⟩
    · intro x; rw [hPE]; exact family_hEb hν0 hmax x
    · rw [hPE]; exact family_hq hx (fun η hη => (hrel' η hη).1) (by linarith)
    · exact family_hw Fa hν0 hPs0 hx hrel' hε1 hεδ hPF
    · rw [hPE]; exact family_hmass hPs0 (by linarith) (by positivity) hZ1P hhot
    · rw [hPE]; exact family_hcold hPs0 (by linarith) hcold hcoldε
    · intro x hx'
      have hx1 : |x - 1| ≤ 1 / a ^ 2 := by
        rw [abs_of_nonpos (by linarith [hx'.2])]
        linarith [(abs_le.mp hcut1).1, hcuta, hx'.1]
      exact hVx x hx1
  have hρ : ∀ x, 0 < x → Real.sqrt (ν⁻¹ * Pr.F x) ≤ 10 * Pstar a := fun x _ =>
    family_hρ hν0 hPstar0 hPFb x
  have hEz : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤
      ‖2 * (a : ℂ) * b‖ * (8 / a) * (1 / Ps ^ 13) := by
    intro x hx'
    rw [hPE]
    refine (family_hcold hPs0 (by linarith) hcold hcoldε x hx').trans ?_
    rw [mul_div_assoc]
    calc 1 / Ps ^ 13 * (Real.exp (-((4 * 8 + 5) * a + 13)) / (2 * (1 + 8 + 2 * a) ^ 2))
        ≤ 1 / Ps ^ 13 * (‖2 * (a : ℂ) * b‖ * (8 / a)) :=
          mul_le_mul_of_nonneg_left hcoldz (by positivity)
      _ = ‖2 * (a : ℂ) * b‖ * (8 / a) * (1 / Ps ^ 13) := by ring
  obtain ⟨hVU, hĉ⟩ := hcut _ (hcut1.trans hcuta)
  have hĉ' : ‖chatC a ν Pr.μ (2 * a * b) gm gm1 (xof Ps innerC0 (-Z)) -
      cOut a ν Pr.μ (2 * a * b)‖ ≤ 2400000 * a * ((Z + |innerC0|) / Ps) :=
    hĉ.trans (mul_le_mul_of_nonneg_left hcut1 (by positivity))
  have hmain := red_opnorm_pocket_P Pr ha hν1 hν2 HΓ HΦ hzΓ hzΓ' hzΦ' B
    (hΦP _ hzΦ' hz0 hzre hzlow) (by norm_num) hPup8 hwinZ hz0 hzs hzlow hKp hEz hm hm1 hgode
    hgnz hgU hrec hVU hĉ' hcb (Z₁ := Z - 1) (by linarith) (by linarith) hρ hTi hT (by positivity)
    (hΦadj _ hzΦ' hz0 hzre hzlow)
  have hhC := hermC_pos ha 0
  refine hmain.trans (hfin _ _ _ (by positivity) ?_ (by positivity) ?_ (by positivity) le_rfl)
  · have hh := hermC_zero_inv_sq_le (by linarith : (1 : ℝ) ≤ a)
    have hh1 : (hermC a 0)⁻¹ ≤ a := by
      have h0 : 0 ≤ (hermC a 0)⁻¹ := inv_nonneg.mpr (hermC_pos ha 0).le
      have hsa : Real.sqrt a ≤ a := by
        have := Real.sqrt_le_sqrt (show a ≤ a ^ 2 by nlinarith)
        rwa [Real.sqrt_sq ha.le] at this
      nlinarith
    have hzinv : 1 / ‖2 * (a : ℂ) * b‖ ≤ Ps := by
      rw [div_le_iff₀ hzpos]
      have : a ^ 2 / Ps * Ps = a ^ 2 := div_mul_cancel₀ _ hPs0.ne'
      nlinarith
    have e : 1 / (hermC a 0 * ‖2 * (a : ℂ) * b‖) = (hermC a 0)⁻¹ * (1 / ‖2 * (a : ℂ) * b‖) := by
      field_simp
    rw [e]
    have : (hermC a 0)⁻¹ * (1 / ‖2 * (a : ℂ) * b‖) ≤ a * Ps :=
      mul_le_mul hh1 hzinv (by positivity) ha.le
    nlinarith
  · rw [div_le_iff₀ hzpos]
    have : a ^ 2 / Ps * Ps = a ^ 2 := div_mul_cancel₀ _ hPs0.ne'
    nlinarith

end PocketReductionAtP

/-! ### Canonical definitions, contour neighborhoods, uniqueness, and headline theorem -/

section PocketHeadline

/-- The parameter `a = a(β, ν)` of the matching zero `mZero K K' β ν`. -/
noncomputable abbrev pocketA (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) : ℝ :=
  (mZero K K' β ν).2.2.2.1

/-- The canonical maximum scale `P_s` at the matching zero `mZero K K' β ν`. -/
noncomputable def pocketPs (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) : ℝ :=
  Classical.epsilon fun Ps : ℝ =>
    ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
      asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm

/-- **Uniqueness of the maximum scale**: any `ξm ≥ 0` maximizing `asmW` produces the same scale
`asmP ... ξm = pocketPs K K' β ν`. -/
lemma pocketPs_eq_of_isMax {K K' : ℝ → ℝ → ℝ} {β ν ξm : ℝ} (hξm : 0 ≤ ξm)
    (hmax : ∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤ asmW K K' β ν (mZero K K' β ν) ξm) :
    asmP K K' β ν (mZero K K' β ν) ξm = pocketPs K K' β ν := by
  have hex : ∃ Ps : ℝ, ∃ ξ₀ ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
      asmW K K' β ν (mZero K K' β ν) ξ₀) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξ₀ :=
    ⟨asmP K K' β ν (mZero K K' β ν) ξm, ξm, hξm, hmax, rfl⟩
  obtain ⟨ξ₀, hξ₀, hmax₀, hPeq⟩ := Classical.epsilon_spec hex
  unfold pocketPs
  rw [hPeq]
  have hw : asmW K K' β ν (mZero K K' β ν) ξm = asmW K K' β ν (mZero K K' β ν) ξ₀ :=
    le_antisymm (hmax₀ ξm hξm) (hmax ξ₀ hξ₀)
  simp only [asmP, hw]

/-- **Uniqueness of resolvents on `U`**: any two resolvents of the same linear operator `T` on
the same domain `U` coincide pointwise on `U`. -/
lemma isResolventOn_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R₁ R₂ : ℂ → E →L[ℂ] E}
    (H₁ : IsResolventOn T U R₁) (H₂ : IsResolventOn T U R₂) {z : ℂ} (hz : z ∈ U) :
    R₁ z = R₂ z := by
  ext g
  have h2 := H₂.right z hz g
  have h1 := H₁.left z hz ⟨R₂ z g, H₂.mem z hz g⟩
  rw [h2] at h1
  exact h1

/-- The pocket annulus `𝒜₀ = {z : N₀ ≤ |z/(2a)|ℰ_a ≤ a²/(1 - ν)}` (`ℰ_a = G(a/2)`). -/
def pocketAnnulus (a ν N₀ : ℝ) : Set ℂ :=
  {z : ℂ | N₀ ≤ ‖z / (2 * (a : ℂ))‖ * kumG (a / 2) ∧
    ‖z / (2 * (a : ℂ))‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν)}

/-- The strictly enlarged open pocket annulus
`{(7/8)N₀ < |z/(2a)|ℰ_a < (3/2)a²/(1 - ν)}`, which is an open neighborhood of `𝒜₀` and of every
contour used in `(pocketv4:weakcircle)`–`(pocketv4:centralcircle)`. -/
def pocketAnnulusEnlarged (a ν N₀ : ℝ) : Set ℂ :=
  {z : ℂ | (7 / 8) * N₀ < ‖z / (2 * (a : ℂ))‖ * kumG (a / 2) ∧
    ‖z / (2 * (a : ℂ))‖ * kumG (a / 2) < (3 / 2) * a ^ 2 / (1 - ν)}

lemma isOpen_pocketAnnulusEnlarged (a ν N₀ : ℝ) : IsOpen (pocketAnnulusEnlarged a ν N₀) := by
  have hcont : Continuous fun z : ℂ => ‖z / (2 * (a : ℂ))‖ * kumG (a / 2) := by fun_prop
  exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)

lemma pocketAnnulus_subset_enlarged {a ν N₀ : ℝ} (ha : 0 < a) (hν2 : ν < 1) (hN₀ : 0 < N₀) :
    pocketAnnulus a ν N₀ ⊆ pocketAnnulusEnlarged a ν N₀ := by
  intro z hz
  have h1ν : 0 < 1 - ν := by linarith
  have ha2 : 0 < a ^ 2 / (1 - ν) := by positivity
  refine ⟨by linarith [hz.1], ?_⟩
  have : a ^ 2 / (1 - ν) < (3 / 2) * a ^ 2 / (1 - ν) := by
    rw [div_lt_div_iff_of_pos_right h1ν]; nlinarith
  exact lt_of_le_of_lt hz.2 this

/-- The central circle `|z| = 2aN₀/ℰ_a` (`pocketv4:centralcircle`) lies inside the open enlarged
annulus `pocketAnnulusEnlarged a ν N₀`. -/
lemma centralCircle_subset_enlarged {a ν N₀ : ℝ} (ha : 0 < a) (hN₀ : 0 < N₀)
    (hN₀a : N₀ < (3 / 2) * a ^ 2 / (1 - ν)) :
    sphere (0 : ℂ) (2 * a * N₀ / kumG (a / 2)) ⊆ pocketAnnulusEnlarged a ν N₀ := by
  intro z hz
  have hE : 0 < kumG (a / 2) := kumG_pos (by positivity)
  have hzn : ‖z‖ = 2 * a * N₀ / kumG (a / 2) := by
    simpa only [mem_sphere_zero_iff_norm] using hz
  have h2a : ‖2 * (a : ℂ)‖ = 2 * a := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]; norm_num
  have hval : ‖z / (2 * (a : ℂ))‖ * kumG (a / 2) = N₀ := by
    rw [norm_div, h2a, hzn]; field_simp
  exact ⟨by rw [hval]; linarith, by rw [hval]; exact hN₀a⟩

/-- Every weak circle `|z - z₀| = r|z₀|` (`0 < r ≤ 1/4`, `pocketv4:weakcircle`) — in fact its
entire closed disc — lies inside the open enlarged annulus `pocketAnnulusEnlarged a ν N₀`. -/
lemma weakCircle_subset_enlarged {a ν N₀ r : ℝ} (ha : 4 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : 0 < N₀) (hN₀a : 4 * N₀ ≤ a ^ 2) (hr0 : 0 < r) (hr : r ≤ 1 / 4) :
    closedBall (pocketZ0 a ν) (r * ‖pocketZ0 a ν‖) ⊆ pocketAnnulusEnlarged a ν N₀ := by
  intro z hz
  have ha0 : 0 < a := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hE : 0 < kumG (a / 2) := kumG_pos (by positivity)
  set q := 2 * a / kumG (a / 2) with hq
  set t := a ^ 2 / (2 * (1 - ν)) with ht
  have hq0 : 0 < q := by positivity
  have ht0 : 0 < t := by positivity
  have hz0n : ‖pocketZ0 a ν‖ = q * (1 + t) := by
    have hpos : 0 < q * (1 + t) := by positivity
    unfold pocketZ0
    rw [← hq, ← ht, Complex.norm_real, Real.norm_eq_abs,
      show -(q) * (1 + t) = -(q * (1 + t)) by ring, abs_neg, abs_of_pos hpos]
  have hd : ‖z - pocketZ0 a ν‖ ≤ r * (q * (1 + t)) := by
    have h := mem_closedBall.mp hz
    rwa [dist_eq_norm, hz0n] at h
  have h2a : ‖2 * (a : ℂ)‖ = 2 * a := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; norm_num
  have hval : ‖z / (2 * (a : ℂ))‖ * kumG (a / 2) = ‖z‖ / q := by
    rw [norm_div, h2a, hq]; field_simp
  have hrm : r * (q * (1 + t)) ≤ (1 / 4) * (q * (1 + t)) :=
    mul_le_mul_of_nonneg_right hr (by positivity)
  have hlo : (3 / 4) * (q * (1 + t)) ≤ ‖z‖ := by
    have k := norm_sub_norm_le (pocketZ0 a ν) z
    rw [norm_sub_rev, hz0n] at k
    linarith
  have hhi : ‖z‖ ≤ (5 / 4) * (q * (1 + t)) := by
    have k := norm_sub_norm_le z (pocketZ0 a ν)
    rw [hz0n] at k
    linarith
  have hta : a ^ 2 ≤ t := by
    rw [ht, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (show 2 * (1 - ν) ≤ 1 by linarith) (sq_nonneg a)
    linarith
  simp only [pocketAnnulusEnlarged, mem_ofPred_eq, hval]
  constructor
  · have h1 : (3 / 4) * (1 + t) ≤ ‖z‖ / q := by
      rw [le_div_iff₀ hq0]; linarith
    have h2 : (7 / 8) * N₀ < (3 / 4) * (1 + t) := by nlinarith
    exact lt_of_lt_of_le h2 h1
  · have h1 : ‖z‖ / q ≤ (5 / 4) * (1 + t) := by
      rw [div_le_iff₀ hq0]; linarith
    have h2 : (5 / 4) * (1 + t) < (3 / 2) * a ^ 2 / (1 - ν) := by
      have : (3 / 2) * a ^ 2 / (1 - ν) = 3 * t := by rw [ht]; field_simp
      rw [this]; nlinarith
    exact lt_of_le_of_lt h1 h2

/-- Helper bounding `Ps ≤ 8√a e^{a/2}` from `Ps ≤ 2 P_*(a)` for `a ≥ 64`. -/
lemma pocket_Ps_le_sqrt_exp {a Ps : ℝ} (ha : 64 ≤ a) (hPup : Ps ≤ 2 * Pstar a) :
    Ps ≤ 8 * Real.sqrt a * Real.exp (a / 2) := by
  have ha0 : 0 < a := by linarith
  have hPs' := (abs_le.mp (Pstar_asymp ha0)).2
  have hs3 := sqrt_two_pi_mul_le ha0.le
  have hE1 : Real.sqrt (2 * π * a) * Real.exp (a / 2) ≤ 3 * Real.sqrt a * Real.exp (a / 2) :=
    mul_le_mul_of_nonneg_right hs3 (Real.exp_pos _).le
  have h2 : 2 ≤ Real.sqrt a * Real.exp (a / 2) := by
    have h8 : 8 ≤ Real.sqrt a := by
      calc (8 : ℝ) = Real.sqrt (8 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt a := Real.sqrt_le_sqrt (by norm_num; exact ha)
    have he : 1 ≤ Real.exp (a / 2) := Real.one_le_exp (by linarith)
    nlinarith
  linarith

/-- Helper deriving the fuel resolvent bounds `hΦadj` and `hΦP` from `CommonHyp`. -/
lemma pocket_fuel_bounds {ν a Ps C₁ Cf0 : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha : 0 < a) (hPs0 : 0 < Ps) (hP1 : 1 ≤ Ps)
    (ha1 : 1 ≤ a) (hC₁a : 13 * (1 + C₁) ≤ a) (hCf0 : Cf0 = 2 + 5 * C₁ ^ 4 + 116352 * (1 + C₁) ^ 4)
    (Pr : CoupledProfile) {V : ℝ → ℝ} {hV : Measurable V} {KEf : ℝ} {hK0 : 0 ≤ KEf}
    {hK : ∀ x, |V x| ≤ KEf} {μ : ℝ} {F : ouDomain ha} {hvec : Lp ℂ 2 (ouMeasure a)}
    (hVm : Pr.Vm.f = V)
    {Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    (H : CommonHyp ha hν1 hν2.le V hV hK0 hK μ F hvec)
    (hPf : ‖commonProj hvec (F : Lp ℂ 2 (ouMeasure a))‖ ≤ C₁) :
    (∀ z : ℂ, -(a / 16) ≤ z.re → z ≠ 0 → z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm)) ∧
    (∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -(a / 16) ≤ z.re → a ^ 2 / Ps ≤ ‖z‖ →
      ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
        ∀ t, 0 ≤ t → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) t‖ ≤
          Cf0 * Ps ^ 4 * ‖g‖) ∧
    (∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -(a / 16) ≤ z.re → a ^ 2 / Ps ≤ ‖z‖ → ‖Φ z‖ ≤ Ps) := by
  have hr : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure a)) -
      commonProj hvec (F : Lp ℂ 2 (ouMeasure a))‖ ≤ 1 + C₁ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hPf)
  refine ⟨fun z hz hz0 => mem_nonEig_commonLin ha hν1 hν2.le H Pr.Vm hVm hz hz0, ?_, ?_⟩
  · intro z hzΦ' hz0 hzre hzP g
    obtain ⟨hmem, hpt⟩ := fuel_adjoint_point H Pr.Vm hVm HΦ hzΦ' hz0 hzre g
    refine ⟨hmem, fun t ht => (hpt t ht).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    set p := ‖commonProj hvec (F : Lp ℂ 2 (ouMeasure a))‖ with hpd
    set r := ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure a)) -
      commonProj hvec (F : Lp ℂ 2 (ouMeasure a))‖ with hrd
    have hp0 : 0 ≤ p := norm_nonneg _
    have hr0 : 0 ≤ r := norm_nonneg _
    have hzinv : 1 / ‖z‖ ≤ Ps / a ^ 2 := by
      rw [div_le_div_iff₀ hzn (by positivity)]
      have := mul_le_mul_of_nonneg_left hzP hPs0.le
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hPs0.ne'] at this
      linarith
    have t1 : 5 * a * p ^ 4 / ‖z‖ ^ 4 ≤ 5 * C₁ ^ 4 * Ps ^ 4 := by
      have hz4 : 1 / ‖z‖ ^ 4 ≤ (Ps / a ^ 2) ^ 4 := by
        rw [show 1 / ‖z‖ ^ 4 = (1 / ‖z‖) ^ 4 by ring]
        exact pow_le_pow_left₀ (by positivity) hzinv 4
      have hp4 : p ^ 4 ≤ C₁ ^ 4 := pow_le_pow_left₀ hp0 hPf 4
      have ha8 : a ≤ (a ^ 2) ^ 4 := by
        have : a ≤ a ^ 8 := le_self_pow₀ ha1 (by norm_num)
        calc a ≤ a ^ 8 := this
          _ = (a ^ 2) ^ 4 := by ring
      calc 5 * a * p ^ 4 / ‖z‖ ^ 4 = 5 * a * p ^ 4 * (1 / ‖z‖ ^ 4) := by ring
        _ ≤ 5 * (a ^ 2) ^ 4 * C₁ ^ 4 * (Ps / a ^ 2) ^ 4 := by gcongr
        _ = 5 * C₁ ^ 4 * Ps ^ 4 := by field_simp
    have t2 : 116352 * r ^ 4 / (a + ‖z‖) ^ 3 ≤ 116352 * (1 + C₁) ^ 4 := by
      have h1 : 1 ≤ (a + ‖z‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg z])
      have hr4 : r ^ 4 ≤ (1 + C₁) ^ 4 := pow_le_pow_left₀ hr0 hr 4
      calc 116352 * r ^ 4 / (a + ‖z‖) ^ 3 ≤ 116352 * r ^ 4 := div_le_self (by positivity) h1
        _ ≤ 116352 * (1 + C₁) ^ 4 := by gcongr
    have hP4 : 1 ≤ Ps ^ 4 := one_le_pow₀ hP1
    rw [hCf0]
    have hX : 0 ≤ 116352 * (1 + C₁) ^ 4 := by positivity
    nlinarith
  · intro z hzΦ' hz0 hzre hzP
    have h1 := fuel_opNorm_le H Pr.Vm hVm HΦ hzΦ' hz0 hzre
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hnum : ‖commonProj hvec (F : Lp ℂ 2 (ouMeasure a))‖ +
        12 * ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure a)) -
          commonProj hvec (F : Lp ℂ 2 (ouMeasure a))‖ ≤
          13 * (1 + C₁) := by linarith
    refine h1.trans ?_
    rw [div_le_iff₀ hzn]
    have h2 : 13 * (1 + C₁) ≤ a ^ 2 := by nlinarith
    have h3 : a ^ 2 ≤ Ps * ‖z‖ := by
      have := mul_le_mul_of_nonneg_left hzP hPs0.le
      rwa [mul_div_assoc', mul_div_cancel_left₀ _ hPs0.ne'] at this
    linarith

/-- **Non-vacuity / existence of the constructed family objects**: for fixed `ν ∈ [1/2, 1)` and
all large `β`, there exist a coupled profile `Pr`, scalar and coupled resolvents `Γ, Φ, R`, and
positive maximum scale `Ps = pocketPs K K' β ν` satisfying all project identifications. -/
theorem pocketv4_objects_exist {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < pocketA K K' β ν) (Pr : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (pocketA K K' β ν)) →L[ℂ]
          Lp ℂ 2 (ouMeasure (pocketA K K' β ν)))
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (pocketA K K' β ν)) ×
          Lp ℂ 2 (ouMeasure (pocketA K K' β ν))) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (pocketA K K' β ν)) ×
            Lp ℂ 2 (ouMeasure (pocketA K K' β ν)))))
        (Ps : ℝ) (hPs : 0 < Ps),
        Pr.E = profE K K' β ν (mZero K K' β ν) ∧
        Pr.μ = mMu K ν (pocketA K K' β ν) (mZero K K' β ν).2.2.1 ∧
        (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm)
          (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ ∧
        IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
          (Pr.Rm (ν := ν) (by linarith)))
          (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith)))) R ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧
          Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        Ps = pocketPs K K' β ν := by
  obtain ⟨β₀, h⟩ := pocketv4_reduction_family hF hν1 hν2 (N₀ := 4) le_rfl
  refine ⟨β₀, fun β hβ => ?_⟩
  obtain ⟨ha, Pr, Γ, Φ, R, Ps, hPs, hPE, hPμ, hPF, -, -, -, -, HΓ, HΦ, HR, hmax, -⟩ := h β hβ
  obtain ⟨ξm, hξm, hmax', hPseq⟩ := hmax
  exact ⟨ha, Pr, Γ, Φ, R, Ps, hPs, hPE, hPμ, hPF, HΓ, HΦ, HR, ⟨ξm, hξm, hmax', hPseq⟩,
    hPseq.trans (pocketPs_eq_of_isMax hξm hmax')⟩

set_option maxHeartbeats 4000000 in
/-- **Theorem `pocketv4:reduction` (full statement: exact `N(a)/P` error and contour neighborhoods)**:
For fixed `ν ∈ [1/2, 1)` and `N₀ ≥ 4`, there exist constants `β₀, CN` (`CN > 0`, giving the fixed
polynomial `N(a) = CN · a¹⁸`) such that for all `β ≥ β₀` and every profile `Pr`, scalar
resolvents `Γ, Φ`, and maximum scale `Ps` matching the constructed family's identifications:
* `Ps = pocketPs K K' β ν`, `0 ≤ Pr.μ`, `Pr.μ · ℰ_a ≤ 3`, `|Ps/P_*(a) - 1| ≤ 10²⁸(2Z²/β)`,
  `log β ≤ a`;
* the enlarged open annulus `pocketAnnulusEnlarged a ν N₀` is open and contains `𝒜₀`, the central
  circle `|z| = 2aN₀/ℰ_a` (`pocketv4:centralcircle`), and the closed disc of every weak circle
  `|z - z₀| = r|z₀|` for `0 < r ≤ 1/4` (`pocketv4:weakcircle`);
* at every `z ∈ pocketAnnulusEnlarged a ν N₀` (hence on `𝒜₀` and on open neighborhoods of all
  contours in `(pocketv4:weakcircle)`–`(pocketv4:centralcircle)`), `z` lies in the resolvent sets
  of both scalar operators and
  `‖U S_z U⁻¹ - S₀ - c_out(z) u⟨v, ·⟩‖ ≤ CN · a¹⁸ / Ps ≤ 1 / a³`.

Only the two real constants `β₀` and `CN` are existentially quantified (non-vacuity is supplied by
`pocketv4_objects_exist`, and uniqueness of `Ps, Γ, Φ` by `pocketPs_eq_of_isMax` and
`isResolventOn_unique`). -/
theorem pocketv4_reduction_N_over_P {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : 4 ≤ N₀) :
    ∃ β₀ CN : ℝ, 0 < CN ∧ ∀ β ≥ β₀,
      ∀ (ha : 0 < pocketA K K' β ν)
        (Pr : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (pocketA K K' β ν)) →L[ℂ]
          Lp ℂ 2 (ouMeasure (pocketA K K' β ν)))
        (Ps : ℝ) (hPs : 0 < Ps),
        Pr.E = profE K K' β ν (mZero K K' β ν) →
        Pr.μ = mMu K ν (pocketA K K' β ν) (mZero K K' β ν).2.2.1 →
        (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) →
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ →
        IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm)
          (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ →
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧
          Ps = asmP K K' β ν (mZero K K' β ν) ξm) →
        Ps = pocketPs K K' β ν ∧
        (0 ≤ Pr.μ ∧ Pr.μ * kumG (pocketA K K' β ν / 2) ≤ 3) ∧
        |Ps / Pstar (pocketA K K' β ν) - 1| ≤ 10 ^ 28 * (2 * cutZ β ^ 2 / β) ∧
        Real.log β ≤ pocketA K K' β ν ∧
        IsOpen (pocketAnnulusEnlarged (pocketA K K' β ν) ν N₀) ∧
        pocketAnnulus (pocketA K K' β ν) ν N₀ ⊆
          pocketAnnulusEnlarged (pocketA K K' β ν) ν N₀ ∧
        sphere (0 : ℂ) (2 * pocketA K K' β ν * N₀ / kumG (pocketA K K' β ν / 2)) ⊆
          pocketAnnulusEnlarged (pocketA K K' β ν) ν N₀ ∧
        (∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
          closedBall (pocketZ0 (pocketA K K' β ν) ν) (r * ‖pocketZ0 (pocketA K K' β ν) ν‖) ⊆
            pocketAnnulusEnlarged (pocketA K K' β ν) ν N₀) ∧
        ∀ z ∈ pocketAnnulusEnlarged (pocketA K K' β ν) ν N₀,
          z ∈ nonEig (ouGenLin ha) ∧
          z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) ∧
          ‖conjU (gaugeU (a := pocketA K K' β ν) (c₀ := innerC0) hPs).symm
              (schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME (Γ z) (Φ z)) -
            thresholdOp - cOut (pocketA K K' β ν) ν Pr.μ z •
              (innerSL ℂ vL).smulRight uL‖ ≤ CN * pocketA K K' β ν ^ 18 / Ps ∧
          CN * pocketA K K' β ν ^ 18 / Ps ≤ 1 / pocketA K K' β ν ^ 3 := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have h1ν : 0 < 1 - ν := by linarith
  have hN₀' : (7 : ℝ) / 2 ≤ (7 / 8) * N₀ := by linarith
  obtain ⟨hΩo, hΩK, hΩ0, hΩs, hΩ1, hΩ2⟩ := frameBall_facts
  obtain ⟨β₁, Kc, hKc, hmain⟩ := lowv4_threshold_family hF hν1 hν2 (μ₀ := (1 - ν) / 400)
    (by positivity) le_rfl hΩo hΩK hΩ0 hΩs hΩ1 hΩ2
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF (12 * 8 + 30) (by norm_num)
  obtain ⟨C, hC, β₂, hdat⟩ := hdata (KN + 96) (by linarith)
  obtain ⟨β₃, hfuel⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = Real.sqrt (12 * resN) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; exact Real.sqrt_nonneg _
  obtain ⟨Cf0, hCf0⟩ : ∃ Cf0 : ℝ, Cf0 = 2 + 5 * C₁ ^ 4 + 116352 * (1 + C₁) ^ 4 := ⟨_, rfl⟩
  have hCf00 : 0 ≤ Cf0 := by rw [hCf0]; positivity
  obtain ⟨L₀, CN, hL₀1, hCN0, herr⟩ := pocket_error_eventually_P innerC0 C Cf0 (KN + 96)
    (by linarith) hC.le hCf00
  obtain ⟨A₁, hA₁, hout⟩ := pocket_outer_enlarged hν1 hν2 hN₀'
  obtain ⟨A₂, hA₂, hsc⟩ := pocket_scalars_enlarged
  obtain ⟨A₃, hA₃, hshift⟩ := muK_le_nu hF
  obtain ⟨A₄, hA₄, hsk⟩ := shift_kumG_eventually_three hν1 hν2
  obtain ⟨L₅, hL₅⟩ := eventually_pow_le_exp_half 3 (c := 9 * (KN + 96 + |innerC0| + 1))
    (by positivity)
  set A := max (max (max A₁ A₂) (max A₃ A₄))
    (max (max (13 * (1 + C₁)) (4 * N₀)) (max L₀ (max L₅ 400))) with hAdef
  refine ⟨max (max (max β₁ β₂) (max β₃ β₄)) (Real.exp A), CN, hCN0, ?_⟩
  intro β hβ ha Pr Γ Φ Ps hPs hPE hPμ hPF HΓ HΦ hPs_max
  have hβ₁ : β₁ ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hβ
  have hβ₂ : β₂ ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hβ
  have hβ₃ : β₃ ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) hβ
  have hβ₄ : β₄ ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) hβ
  have hβe : Real.exp A ≤ β := le_trans (le_max_right _ _) hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  have hlogβ : A ≤ Real.log β := (Real.le_log_iff_exp_le hβ0).mpr hβe
  -- extract constructed family data
  obtain ⟨-, Pr₀, -, -, -, hPE₀, hPμ₀, hPμ0₀, hPF₀, hPEc₀, hPFc₀, hPFb₀, -, -, -, -⟩ :=
    hmain β hβ₁
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, -, hla, ha3, hPstar, hrel, hhot, hc0, htail,
    hcold⟩ := hdat β hβ₂ ν hνI
  obtain ⟨ha', hEm, KEf, hEK, hcn, H, -, hPf, -⟩ := hfuel β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', -, hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  -- identify the universally quantified objects with the family data
  have hEeq : Pr.E = Pr₀.E := hPE.trans hPE₀.symm
  have hμeq : Pr.μ = Pr₀.μ := hPμ.trans hPμ₀.symm
  have hFeq : Pr.F = Pr₀.F := funext fun x => (hPF x).trans (hPF₀ x).symm
  have hPEc : Continuous Pr.E := hEeq ▸ hPEc₀
  have hPFc : Continuous Pr.F := hFeq ▸ hPFc₀
  have hPFb : ∀ x, Pr.F x ≤ 100 * ν * Pstar (pocketA K K' β ν) ^ 2 := hFeq ▸ hPFb₀
  have hPμ0 : Pr.μ ∈ Icc 0 ((1 - ν) / 400) := hμeq ▸ hPμ0₀
  obtain ⟨ξu, hξu, hmax_u, hPs_u⟩ := hPs_max
  have hPs_eq : Ps = asmP K K' β ν (mZero K K' β ν) ξm := by
    rw [hPs_u]
    have hw : asmW K K' β ν (mZero K K' β ν) ξu = asmW K K' β ν (mZero K K' β ν) ξm :=
      le_antisymm (hmax ξu hξu) (hmax_u ξm hξm)
    simp only [asmP, hw]
  have hPs_canon : Ps = pocketPs K K' β ν := hPs_u.trans (pocketPs_eq_of_isMax hξu hmax_u)
  have hPs' : asmP K K' β ν (mZero K K' β ν) ξm' = asmP K K' β ν (mZero K K' β ν) ξm := by
    have hw : asmW K K' β ν (mZero K K' β ν) ξm' = asmW K K' β ν (mZero K K' β ν) ξm :=
      le_antisymm (hmax ξm' hξm') (hmax' ξm hξm)
    simp only [asmP, hw]
  -- parameter thresholds
  have hlogP : Real.log β ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) :=
    Real.log_le_log hβ0 hβP
  have hAa : A ≤ pocketA K K' β ν := hlogβ.trans hla
  have hAL : A ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := hlogβ.trans hlogP
  have hA₁a : A₁ ≤ pocketA K K' β ν :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hAa
  have hA₂a : A₂ ≤ pocketA K K' β ν :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hAa
  have hA₃a : A₃ ≤ pocketA K K' β ν :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hAa
  have hA₄a : A₄ ≤ pocketA K K' β ν :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hAa
  have hR_a : max (max (13 * (1 + C₁)) (4 * N₀)) (max L₀ (max L₅ 400)) ≤ pocketA K K' β ν :=
    le_trans (le_max_right _ _) hAa
  have hR_L : max (max (13 * (1 + C₁)) (4 * N₀)) (max L₀ (max L₅ 400)) ≤
      Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := le_trans (le_max_right _ _) hAL
  have hC₁a : 13 * (1 + C₁) ≤ pocketA K K' β ν :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR_a
  have h4N₀a : 4 * N₀ ≤ pocketA K K' β ν :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR_a
  have hL₀L : L₀ ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR_L
  have hL₅L : L₅ ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hR_L
  have h400a : 400 ≤ pocketA K K' β ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hR_a
  have hL1 : 1 ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) :=
    le_trans (by norm_num) (le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))) hR_L)
  have ha64 : 64 ≤ pocketA K K' β ν := by linarith
  have hPstar0 : 0 ≤ Pstar (pocketA K K' β ν) := Fa.Pb_pos.le
  -- `Ps ≤ 2 P_*(a) ≤ 8 √a e^{a/2}` and `log Ps ≤ a`
  have hcz : 1 ≤ cutZ β := by unfold cutZ; linarith [Fa.hlog]
  have hcz5 : 1 ≤ cutZ β ^ 5 := one_le_pow₀ hcz
  have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 := by
    have h1 : 10 ^ 25 * asmEps K K' β ν * 1 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
      mul_le_mul_of_nonneg_left hcz5 (by have := Fa.hε0; positivity)
    linarith [Fa.hsmall]
  have hPup : asmP K K' β ν (mZero K K' β ν) ξm ≤ 2 * Pstar (pocketA K K' β ν) := by
    rw [hPs'] at hratio
    have hPb := Fa.Pb_pos
    have := (abs_le.mp (hratio.trans hεs)).2
    rw [div_sub_one hPb.ne', div_le_iff₀ hPb] at this
    linarith
  have hPup8 : asmP K K' β ν (mZero K K' β ν) ξm ≤
      8 * Real.sqrt (pocketA K K' β ν) * Real.exp (pocketA K K' β ν / 2) :=
    pocket_Ps_le_sqrt_exp ha64 hPup
  have hLa : Real.log (asmP K K' β ν (mZero K K' β ν) ξm) ≤ pocketA K K' β ν :=
    log_le_of_le_sqrt_exp h400a hPs0 hPup8
  -- shift bound `μ ℰ_a ≤ 3`
  have hμ1 : Pr.μ ≤ 1 := hPμ0.2.trans (by linarith)
  have hzbox : |(mZero K K' β ν).2.2.1 - innerC0| ≤ 1 := by
    have h3 : 10 ^ 25 * asmEps K K' β ν * cutZ β ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 := by
      apply mul_le_mul_of_nonneg_left _ (by have := Fa.hε0; positivity)
      calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
        _ ≤ cutZ β ^ 5 := pow_le_pow_right₀ hcz (by norm_num)
    linarith [Fa.hz, Fa.hsmall]
  have hμE : Pr.μ * kumG (pocketA K K' β ν / 2) ≤ 3 := by
    refine hsk (pocketA K K' β ν) hA₄a Pr.μ hPμ0.1 ?_
    rw [hPμ]; exact hshift ν hνI innerC0 (pocketA K K' β ν) hA₃a _ hzbox
  -- error bounds
  have hρ0 : 0 ≤ 10 * Pstar (pocketA K K' β ν) := by positivity
  have hρP : 10 * Pstar (pocketA K K' β ν) ≤ 20 * asmP K K' β ν (mZero K K' β ν) ξm := by linarith
  obtain ⟨hwin, -, hCN_le3⟩ := herr (pocketA K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) ν
    (10 * Pstar (pocketA K K' β ν)) 0 0 0 hPs0 hL₀L ha64 ha3 hLa hνI hρ0 hρP le_rfl
    (by positivity) le_rfl (by positivity) le_rfl (by positivity)
  have hfin := fun Ks Kn Cf hKs0 hKs hKn0 hKn hCfp hCf =>
    (herr (pocketA K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) ν
      (10 * Pstar (pocketA K K' β ν)) Ks Kn Cf hPs0 hL₀L ha64 ha3 hLa hνI hρ0 hρP hKs0 hKs
      hKn0 hKn hCfp hCf).2.1
  -- wide window
  have hwide : pocketA K K' β ν ^ 2 *
      ((KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) + |innerC0|) ≤
      asmP K K' β ν (mZero K K' β ν) ξm := by
    set L := Real.log (asmP K K' β ν (mZero K K' β ν) ξm) with hLdef
    have hPexp : asmP K K' β ν (mZero K K' β ν) ξm = Real.exp L := (Real.exp_log hPs0).symm
    have h1 := hL₅ L hL₅L
    have h2 : Real.exp (L / 2) ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
    have h3 : pocketA K K' β ν ^ 2 ≤ 9 * L ^ 2 := by
      have hsq : pocketA K K' β ν ^ 2 ≤ (3 * L) ^ 2 := pow_le_pow_left₀ ha.le ha3 2
      linarith [show (3 * L) ^ 2 = 9 * L ^ 2 by ring]
    have h4 : (KN + 96) * L + |innerC0| ≤ (KN + 96 + |innerC0| + 1) * L := by
      have h1 : |innerC0| * 1 ≤ |innerC0| * L :=
        mul_le_mul_of_nonneg_left hL1 (abs_nonneg innerC0)
      have h2 : 0 ≤ L := by linarith
      linarith
    calc pocketA K K' β ν ^ 2 * ((KN + 96) * L + |innerC0|)
        ≤ (9 * L ^ 2) * ((KN + 96 + |innerC0| + 1) * L) :=
          mul_le_mul h3 h4 (by positivity) (by positivity)
      _ = 9 * (KN + 96 + |innerC0| + 1) * L ^ 3 := by ring
      _ ≤ Real.exp L := h1.trans h2
      _ = asmP K K' β ν (mZero K K' β ν) ξm := hPexp.symm
  -- fuel resolvent bounds
  have hVm : Pr.Vm.f = fun x => mMu K ν (pocketA K K' β ν) (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x; show Pr.μ - Pr.E x = _; rw [hPE, hPμ]
  have hP1 : 1 ≤ asmP K K' β ν (mZero K K' β ν) ξm := hwin.2.2.2.2.2.2.2.2.1
  have hPf' : ‖commonProj (nullH ha' hν1 hν2.le hcn) (hcn.toH ha')‖ ≤ C₁ := by
    rw [hC₁]; exact hPf
  obtain ⟨hzΦ, hΦadj, hΦP⟩ := pocket_fuel_bounds hν1 hν2 ha' hPs0 hP1 (by linarith) hC₁a hCf0
    Pr hVm HΦ H hPf'
  -- outer data, scalars, tail, ratio
  have hout' := hout (pocketA K K' β ν) hA₁a Pr.μ hPμ0.1 hμE
  have hZnn : 0 ≤ (KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := by positivity
  have h18a : 18 * pocketA K K' β ν ≤ pocketA K K' β ν ^ 2 := by nlinarith
  have h18 : 18 * pocketA K K' β ν * ((KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) +
      |innerC0|) ≤ asmP K K' β ν (mZero K K' β ν) ξm :=
    (mul_le_mul_of_nonneg_right h18a (by positivity)).trans hwide
  have h2Z : 2 * ((KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)) ≤
      asmP K K' β ν (mZero K K' β ν) ξm := by
    have h1 : 2 * ((KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)) ≤
        18 * pocketA K K' β ν * ((KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) +
          |innerC0|) := by nlinarith [abs_nonneg innerC0]
    exact h1.trans h18
  have hsc' := fun (b : ℂ) (hb : (7 / 8) * N₀ ≤ ‖b‖ * kumG (pocketA K K' β ν / 2)) =>
    hsc (pocketA K K' β ν) hA₂a (asmP K K' β ν (mZero K K' β ν) ξm)
      ((KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)) innerC0 ((7 / 8) * N₀) b
      hPstar hPup hN₀' hb hZnn h18 h2Z
  have htail21 : (∫ η in (innerC0 - asmP K K' β ν (mZero K K' β ν) ξm)..(-(KN *
        Real.log (asmP K K' β ν (mZero K K' β ν) ξm))),
        momQ K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η *
          momF K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η) +
      (∫ η in Ioi (KN * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)),
        momQ K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η *
          momF K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η) ≤
      asmP K K' β ν (mZero K K' β ν) ξm ^ (-(((20 : ℕ) : ℝ) + 1)) :=
    htail.trans (Real.rpow_le_rpow_of_exponent_le hP1 (by push_cast; norm_num))
  have hratio' : |Ps / Pstar (pocketA K K' β ν) - 1| ≤ 10 ^ 28 * (2 * cutZ β ^ 2 / β) := by
    rw [hPs_eq, ← hPs']
    exact hratio.trans (mul_le_mul_of_nonneg_left Fa.hεβ (by norm_num))
  -- geometry of the enlarged annulus
  have hN₀pos : 0 < N₀ := by linarith
  have h4N₀a2 : 4 * N₀ ≤ pocketA K K' β ν ^ 2 := by
    have ha12 : pocketA K K' β ν ≤ pocketA K K' β ν ^ 2 :=
      le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hN₀_lt : N₀ < (3 / 2) * pocketA K K' β ν ^ 2 / (1 - ν) := by
    rw [lt_div_iff₀ h1ν]
    have h1 : N₀ * (1 - ν) ≤ N₀ * 1 := mul_le_mul_of_nonneg_left (by linarith) hN₀pos.le
    linarith
  -- apply pocket_reduction_at_P on the enlarged annulus
  have hred := pocket_reduction_at_P (a := pocketA K K' β ν) (y := mZero K K' β ν)
    (N₀ := (7 / 8) * N₀) (U := 2 * pocketA K K' β ν ^ 2 / (1 - ν)) hν1 hν2 ha Pr hPE hPμ0.1 hμ1
    hPF hPEc hPFc hPFb hPstar0 HΓ HΦ hCf00 hzΦ hΦadj hΦP hout' hsc' hmax Fa hPs0 ha64 hPup8 hrel
    hhot hc0 htail21 hcold hKN0 hL1 hwin hwide hfin
  refine ⟨hPs_canon, ⟨hPμ0.1, hμE⟩, hratio', hla,
    isOpen_pocketAnnulusEnlarged _ _ _,
    pocketAnnulus_subset_enlarged ha hν2 hN₀pos,
    centralCircle_subset_enlarged ha hN₀pos hN₀_lt,
    fun r hr0 hr => weakCircle_subset_enlarged (by linarith) hν1 hν2 hN₀pos h4N₀a2 hr0 hr, ?_⟩
  intro z hz
  set b : ℂ := z / (2 * (pocketA K K' β ν : ℂ)) with hbdef
  have hzb : 2 * (pocketA K K' β ν : ℂ) * b = z := by
    have hac : (pocketA K K' β ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    rw [hbdef]; field_simp
  have hb1 : (7 / 8) * N₀ ≤ ‖b‖ * kumG (pocketA K K' β ν / 2) := hz.1.le
  have hb2 : ‖b‖ * kumG (pocketA K K' β ν / 2) ≤ 2 * pocketA K K' β ν ^ 2 / (1 - ν) := by
    refine hz.2.le.trans ?_
    rw [div_le_div_iff_of_pos_right h1ν]
    linarith [sq_nonneg (pocketA K K' β ν)]
  obtain ⟨hzΓ, hzΦz, hnorm⟩ := hred b hb1 hb2
  rw [hzb] at hzΓ hzΦz hnorm
  refine ⟨hzΓ, hzΦz, ?_, ?_⟩
  · have hgU : gaugeU (c₀ := innerC0) (a := pocketA K K' β ν) hPs =
        gaugeU (c₀ := innerC0) (a := pocketA K K' β ν) hPs0 := by
      cases hPs_eq; rfl
    rw [hgU, hPs_eq]; exact hnorm
  · rw [hPs_eq]; exact hCN_le3

end PocketHeadline

end ThermoBlowup.Left
