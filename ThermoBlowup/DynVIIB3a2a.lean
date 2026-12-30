/-
Copyright (c) 2026. All rights reserved.

# Track EVIIB (Part 3a2a): `#41 uc8:pinned` Helpers — Steps 0–2

Profile/inner-solution bounds (`innerTheta_h_bounds`, `pinned_E_bounds`), cold comparison
(`pinned_cold_step`), and hot-side two-by-two maximum principle + strip decay (`pinned_hot_step`).
-/
import ThermoBlowup.DynVIIB3a
import ThermoBlowup.StripGrowth
import ThermoBlowup.WeightedEnergy
import ThermoBlowup.UC8Pinned
import ThermoBlowup.FastLocHot
import ThermoBlowup.ElementaryTools

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Dyn.VIIB.PinnedInternal

lemma polyGrowth_of_eqOn {f g : ℝ → ℝ} (hf : PolyGrowth f)
    (h : ∀ x ≥ 0, f x = g x) : PolyGrowth g :=
  let ⟨C, k, hC⟩ := hf
  ⟨C, k, fun x hx => by rw [← h x hx]; exact hC x hx⟩

/-- Elementary bounds on `h(η) = √(innerF (innerTheta η)) = -deriv innerTheta η` and on the
Green's-identity pairing `∫_{-Z}^Z (-h) * (q * ϑ)` needed in Step 3 of `uc8:pinned`. -/
lemma innerTheta_h_bounds :
    (∀ η : ℝ, -deriv innerTheta η = √(innerF (innerTheta η))) ∧
    (∀ η : ℝ, 0 < √(innerF (innerTheta η)) ∧ √(innerF (innerTheta η)) ≤ 1) ∧
    (1 / 2 ≤ √(innerF (innerTheta 0))) ∧
    (∀ η ≤ 0, √(innerF (innerTheta 0)) ≤ √(innerF (innerTheta η))) ∧
    (∀ η ≥ 0, innerTheta η ≤ Real.exp (-η / 4) ∧
      (1 / 4) * √(innerF (innerTheta η)) ≤ innerQ η * innerTheta η ∧
      innerQ η * innerTheta η ≤ 2 * √(innerF (innerTheta η))) ∧
    (∀ η : ℝ, HasDerivAt (fun t => √(innerF (innerTheta t))) (-(innerQ η * innerTheta η)) η) ∧
    (∀ η : ℝ, HasDerivAt (fun t => innerQ t * innerTheta t)
      (-(innerQ η * (1 - innerTheta η) * √(innerF (innerTheta η)))) η) ∧
    (∀ Z : ℝ, 1 ≤ Z → (6 + |innerC0| + Z) * Real.exp (-innerC0 - Z) ≤ 1 / 4 →
      Real.exp (-Z / 2) ≤ 1 / 4 →
      ∫ η in (-Z)..Z, (-√(innerF (innerTheta η))) * (innerQ η * innerTheta η) ≤ -(1 / 4)) := by
  have hdh : ∀ η : ℝ, -deriv innerTheta η = √(innerF (innerTheta η)) := fun η => by
    rw [(hasDerivAt_innerTheta η).deriv, neg_neg]
  have hpos_le : ∀ η : ℝ, 0 < √(innerF (innerTheta η)) ∧ √(innerF (innerTheta η)) ≤ 1 := fun η => by
    have hF0 := innerF_pos (innerTheta_pos η)
    have hF1 := innerF_lt_one (by linarith only [innerTheta_pos η] : -1 < innerTheta η)
    refine ⟨Real.sqrt_pos.mpr hF0, ?_⟩
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hF1.le
  have hh0 : 1 / 2 ≤ √(innerF (innerTheta 0)) := by
    rw [innerTheta_zero]
    have h1 : innerF 1 = 1 - 2 * Real.exp (-1) := by
      have := one_sub_innerF 1; linarith only [this]
    have he : 2.718 ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
    have h2 : 2 * Real.exp (-1) ≤ 3 / 4 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos 1)]; linarith only [he]
    have h3 : (1 / 2 : ℝ) ^ 2 ≤ innerF 1 := by linarith only [h1, h2]
    calc (1 / 2 : ℝ) = √((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √(innerF 1) := Real.sqrt_le_sqrt h3
  have hanti : ∀ η ≤ 0, √(innerF (innerTheta 0)) ≤ √(innerF (innerTheta η)) := fun η hη => by
    apply Real.sqrt_le_sqrt
    exact innerF_monotoneOn (innerTheta_pos 0).le (innerTheta_pos η).le
      (innerTheta_strictAnti.antitone hη)
  have he_lt : Real.exp 1 ≤ 2.72 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  have hsq_all : ∀ t ≥ 0, innerTheta t / 4 ≤ √(innerF (innerTheta t)) := fun t ht => by
    have hϑ0 := innerTheta_pos t
    have hϑ1 : innerTheta t ≤ 1 := innerTheta_le_one ht
    have hF_lo : innerTheta t ^ 2 / 6 ≤ innerF (innerTheta t) := by
      have hdF : ∀ s ∈ Icc (0 : ℝ) (innerTheta t),
          HasDerivAt (fun v => innerF v - Real.exp (-1) / 2 * v ^ 2)
            (s * (Real.exp (-s) - Real.exp (-1))) s := fun s _ => by
        have h1 : HasDerivAt innerF (s * Real.exp (-s)) s := by
          unfold innerF
          have := ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id' s)).mul (hasDerivAt_neg s).exp
          have h2 := (hasDerivAt_const s (1 : ℝ)).sub this
          convert h2 using 1; dsimp only [Pi.add_apply]; ring
        have h2 : HasDerivAt (fun v => Real.exp (-1) / 2 * v ^ 2) (Real.exp (-1) * s) s := by
          convert ((hasDerivAt_pow 2 s).const_mul (Real.exp (-1) / 2)) using 1; ring
        convert h1.sub h2 using 1; ring
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 (innerTheta t))
        (fun s hs => (hdF s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hdF s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hsI : s ∈ Icc 0 (innerTheta t) := interior_subset hs
          rw [(hdF s hsI).deriv]
          have : Real.exp (-1) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith only [hsI.2, hϑ1])
          exact mul_nonneg hsI.1 (by linarith only [this]))
      have hval := hmono ⟨le_rfl, hϑ0.le⟩ ⟨hϑ0.le, le_rfl⟩ hϑ0.le
      have h0 : innerF 0 - Real.exp (-1) / 2 * 0 ^ 2 = 0 := by unfold innerF; norm_num
      dsimp only at hval; rw [h0] at hval
      have he3 : (1 / 6 : ℝ) ≤ Real.exp (-1) / 2 := by
        rw [Real.exp_neg]; rw [show (1 / 6 : ℝ) ≤ (Real.exp 1)⁻¹ / 2 ↔ (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ by constructor <;> intro h <;> linarith]
        rw [le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]; linarith only [he_lt]
      have := mul_le_mul_of_nonneg_right he3 (sq_nonneg (innerTheta t))
      linarith only [hval, this]
    have h1 : (innerTheta t / 4) ^ 2 ≤ innerTheta t ^ 2 / 6 := by nlinarith only [sq_nonneg (innerTheta t)]
    calc innerTheta t / 4 = √((innerTheta t / 4) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ √(innerF (innerTheta t)) := Real.sqrt_le_sqrt (h1.trans hF_lo)
  have hpos_side : ∀ η ≥ 0, innerTheta η ≤ Real.exp (-η / 4) ∧
      (1 / 4) * √(innerF (innerTheta η)) ≤ innerQ η * innerTheta η ∧
      innerQ η * innerTheta η ≤ 2 * √(innerF (innerTheta η)) := by
    intro η hη
    have hϑ0 := innerTheta_pos η
    have hϑ1 : innerTheta η ≤ 1 := innerTheta_le_one hη
    have hϑ_exp : innerTheta η ≤ Real.exp (-η / 4) := by
      have hdg : ∀ t : ℝ, HasDerivAt (fun s => Real.exp (s / 4) * innerTheta s)
          (Real.exp (t / 4) * (innerTheta t / 4 - √(innerF (innerTheta t)))) t := fun t => by
        have h1 : HasDerivAt (fun s => Real.exp (s / 4)) (Real.exp (t / 4) * (1 / 4)) t := by
          simpa only [one_div] using ((hasDerivAt_id' t).div_const 4).exp
        exact (h1.mul (hasDerivAt_innerTheta t)).congr_deriv (by ring)
      have hanti_g := antitoneOn_of_deriv_nonpos (convex_Icc 0 η)
        (fun t _ => (hdg t).continuousAt.continuousWithinAt)
        (fun t _ => (hdg t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hdg t).deriv]
          have ht0 : 0 ≤ t := (interior_subset ht).1
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith only [hsq_all t ht0]))
      have hval := hanti_g ⟨le_rfl, hη⟩ ⟨hη, le_rfl⟩ hη
      dsimp only at hval
      rw [zero_div, Real.exp_zero, innerTheta_zero, one_mul] at hval
      have h1 : innerTheta η ≤ (Real.exp (η / 4))⁻¹ := by
        rw [← one_div, le_div_iff₀ (Real.exp_pos _), mul_comm]; exact hval
      rw [← Real.exp_neg, show -(η / 4) = -η / 4 by ring] at h1
      exact h1
    have he1_lo : Real.exp (-1) ≤ Real.exp (-innerTheta η) := Real.exp_le_exp.mpr (by linarith only [hϑ1])
    have hq_lo : innerTheta η * Real.exp (-1) / 2 ≤ innerQ η * innerTheta η := by
      unfold innerQ
      have := mul_le_mul_of_nonneg_left he1_lo (show 0 ≤ innerTheta η / 2 by positivity)
      linarith only [this]
    have h2s2 : Real.exp 1 ≤ 2 * √2 := by
      have hsq : (2.72 : ℝ) ^ 2 ≤ (2 * √2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have h1 : (2.72 : ℝ) ≤ 2 * √2 := by nlinarith only [hsq, Real.sqrt_nonneg 2]
      linarith only [he_lt, h1]
    have hlo : (1 / 4) * √(innerF (innerTheta η)) ≤ innerQ η * innerTheta η := by
      have hsf := sqrt_innerF_le hϑ0.le
      have hcoef : (1 / 4) / √2 ≤ Real.exp (-1) / 2 := by
        rw [Real.exp_neg, div_le_div_iff₀ (by positivity) (by positivity)]
        have hs2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
        rw [show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num]
        have h3 : (1 / 2 : ℝ) ≤ √2 * (Real.exp 1)⁻¹ := by
          rw [le_mul_inv_iff₀ (Real.exp_pos 1)]; linarith only [h2s2]
        linarith only [h3]
      have h1 : (1 / 4) * √(innerF (innerTheta η)) ≤ ((1 / 4) / √2) * innerTheta η := by
        have h1a := mul_le_mul_of_nonneg_left hsf (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        have e : (1 / 4 : ℝ) * (innerTheta η / √2) = 1 / 4 / √2 * innerTheta η := by ring
        linarith only [h1a, e]
      have h2 := mul_le_mul_of_nonneg_right hcoef hϑ0.le
      linarith only [h1, h2, hq_lo]
    have hhi : innerQ η * innerTheta η ≤ 2 * √(innerF (innerTheta η)) := by
      have hsq := hsq_all η hη
      have hq_hi : innerQ η * innerTheta η ≤ innerTheta η / 2 := by
        unfold innerQ
        have he1 : Real.exp (-innerTheta η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hϑ0])
        have := mul_le_mul_of_nonneg_right he1 hϑ0.le
        linarith only [this]
      linarith only [hsq, hq_hi]
    exact ⟨hϑ_exp, hlo, hhi⟩
  have hd_h : ∀ η : ℝ, HasDerivAt (fun t => √(innerF (innerTheta t))) (-(innerQ η * innerTheta η)) η := fun η => by
    have h := (hasDerivAt_innerTheta_deriv η).neg
    convert h using 1
    · funext t; dsimp only [Pi.neg_apply]; rw [neg_neg]
    · unfold innerQ; ring
  have hd_qϑ : ∀ η : ℝ, HasDerivAt (fun t => innerQ t * innerTheta t)
      (-(innerQ η * (1 - innerTheta η) * √(innerF (innerTheta η)))) η := fun η => by
    have h1 := ((hasDerivAt_innerTheta η).neg.exp.div_const 2).mul (hasDerivAt_innerTheta η)
    convert h1 using 1
    · funext t; unfold innerQ; rfl
    · unfold innerQ; dsimp only [Pi.neg_apply]; ring
  refine ⟨hdh, hpos_le, hh0, hanti, hpos_side, hd_h, hd_qϑ, fun Z hZ1 hneg hpos => ?_⟩
  have hanti_d : ∀ η : ℝ, HasDerivAt (fun t => innerF (innerTheta t) / 2)
      ((-√(innerF (innerTheta η))) * (innerQ η * innerTheta η)) η := fun η => by
    have h1 := ((hd_h η).pow 2).div_const 2
    convert h1 using 1
    · funext t; show innerF (innerTheta t) / 2 = (√(innerF (innerTheta t))) ^ 2 / 2
      rw [Real.sq_sqrt (innerF_pos (innerTheta_pos t)).le]
    · ring
  have hcont : Continuous (fun η => (-√(innerF (innerTheta η))) * (innerQ η * innerTheta η)) :=
    ((continuous_innerF.comp continuous_innerTheta).sqrt.neg).mul
      (((Real.continuous_exp.comp continuous_innerTheta.neg).div_const 2).mul continuous_innerTheta)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hanti_d x) (hcont.intervalIntegrable _ _)]
  have hFZ : innerF (innerTheta Z) ≤ 1 / 4 := by
    have h1 := innerF_le_sq (innerTheta_pos Z).le
    have h2 := (hpos_side Z (by linarith only [hZ1])).1
    have h3 : innerTheta Z ^ 2 ≤ Real.exp (-Z / 2) := by
      calc innerTheta Z ^ 2 ≤ Real.exp (-Z / 4) ^ 2 := pow_le_pow_left₀ (innerTheta_pos Z).le h2 2
        _ = Real.exp (-Z / 2) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    linarith only [h1, h3, hpos]
  have hFmZ : 1 - innerF (innerTheta (-Z)) ≤ 1 / 4 := by
    rw [one_sub_innerF]
    have hle0 : -Z ≤ 0 := by linarith only [hZ1]
    have h1 := two_add_innerTheta_le hle0
    rw [show |-Z| = Z by rw [abs_neg, abs_of_nonneg (by linarith only [hZ1])]] at h1
    have h2 := exp_neg_innerTheta_le hle0
    have h3 : (1 + innerTheta (-Z)) * Real.exp (-innerTheta (-Z)) ≤
        (6 + |innerC0| + Z) * (Real.exp (-innerC0) * Real.exp (-Z)) :=
      mul_le_mul (by linarith only [h1]) h2 (Real.exp_pos _).le (by linarith only [hZ1, abs_nonneg innerC0])
    rw [← Real.exp_add, show -innerC0 + -Z = -innerC0 - Z by ring] at h3
    linarith only [h3, hneg]
  linarith only [hFZ, hFmZ]

set_option maxHeartbeats 800000 in
/-- Step 0 of `uc8:pinned`: global profile bounds `E ≤ 6 P²`, `E f ≤ 10 P²` on `[0, ∞)` and hot tail
`E f ≤ P ^ (-(Htarget + 6))` on `[cutPoint Kcut P, ∞)` for any `Kcut` with
`(Htarget + 10) / cf + 1 ≤ Kcut ≤ K`. -/
lemma pinned_E_bounds {ν a P K Kcut Cf cf ηh Htarget : ℝ} {Np : PosPoly}
    {E f : ℝ → ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (ha0 : 0 < a) (hP0 : 0 < P) (hP1 : 1 ≤ P)
    (hCf : 0 < Cf) (hcf : 0 < cf) (hHt : 0 ≤ Htarget)
    (hK10 : 10 ≤ K) (hKcut10 : 10 ≤ Kcut) (hKcut_cf : (Htarget + 10) / cf + 1 ≤ Kcut)
    (hKcut_le_K : Kcut ≤ K)
    (hPa3 : Real.exp (a / 3) ≤ P) (hlogPa : Real.log P ≤ a) (hlogP10 : 10 ≤ Real.log P)
    (hηh_logP : |ηh| ≤ Real.log P)
    (hCf_P : Cf ≤ P) (hCη_P14 : 6 * Cf * Real.exp (cf * |ηh|) ≤ P ^ (1 / 4 : ℝ))
    (hNpK_P14 : Np.eval a * (1 + K * Real.log P) ^ Np.deg ≤ P ^ (1 / 4 : ℝ))
    (h10K_P14 : 10 + K * a + |innerC0| ≤ P ^ (1 / 4 : ℝ))
    (hP14_sq : P ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ) ≤ P ^ (1 / 2 : ℝ))
    (hP12_le : P ^ (1 / 2 : ℝ) ≤ P) (hP14_le : P ^ (1 / 4 : ℝ) ≤ P)
    (hexp_dom : Real.exp (-(cf * Real.exp (a / 3))) ≤ Real.exp (-(a * (Htarget + 12))))
    (hEf_pos : ∀ x ≥ 0, 0 < f x ∧ 0 < E x)
    (hhot_base : ∀ x ≥ cutPoint 7 P, E x ≤ 6 * P ^ 2 / x ^ 2)
    (hH1_f : ∀ x ∈ Icc 0 (cutPoint (-K) P), f x ≤ P)
    (hH2 : ∀ x ≥ 0, |etaCoord P x| ≤ K * Real.log P →
      |E x / (ν * P ^ 2) - Real.exp (-(innerTheta (etaCoord P x))) / 2| +
        |f x - innerTheta (etaCoord P x)| ≤ Np.eval a * P⁻¹ * (1 + |etaCoord P x|) ^ Np.deg)
    (hH3a : ∀ x ≥ 0, ηh ≤ etaCoord P x → x ≤ 2 → f x ≤ Cf * Real.exp (-(cf * (etaCoord P x - ηh))))
    (hH3b : ∀ x ≥ 2, E x * f x ≤ Real.exp (-(cf * P)) * (1 + x)⁻¹)
    (hH4 : ∀ x ∈ Icc 0 (cutPoint (-K) P), E x ≤ Cf * P ^ 2 * Real.exp (-(K * Real.log P))) :
    (∀ x ≥ 0, E x ≤ 6 * P ^ 2) ∧
    (∀ x ≥ cutPoint Kcut P, E x * f x ≤ P ^ (-(Htarget + 6))) ∧
    (∀ x ≥ 0, E x * f x ≤ 10 * P ^ 2) := by
  have hlogP0 : 0 < Real.log P := by linarith only [hlogP10]
  have hx7_1 : 1 ≤ cutPoint 7 P := by
    unfold cutPoint
    have hc := innerC0_bounds
    have h1 : 0 ≤ 7 * Real.log P - innerC0 := by linarith only [hlogP10, hc.2]
    linarith only [div_nonneg h1 hP0.le]
  have hx0_1 : 1 ≤ cutPoint Kcut P :=
    hx7_1.trans (cutPoint_mono hP1 (by linarith only [hKcut10]))
  have hE_global : ∀ x ≥ 0, E x ≤ 6 * P ^ 2 := by
    intro x hx
    by_cases h1 : x ≤ cutPoint (-K) P
    · have hE4 := hH4 x ⟨hx, h1⟩
      have hZ : Cf * Real.exp (-(K * Real.log P)) ≤ 6 := by
        rw [show Real.exp (-(K * Real.log P)) = P ^ (-K) by rw [Real.rpow_def_of_pos hP0]; congr 1; ring]
        have hP2 : P ^ (-K) ≤ P⁻¹ := by
          rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hK10])
        calc Cf * P ^ (-K) ≤ Cf * P⁻¹ := mul_le_mul_of_nonneg_left hP2 hCf.le
          _ ≤ P * P⁻¹ := mul_le_mul_of_nonneg_right hCf_P (inv_nonneg.mpr hP0.le)
          _ = 1 := mul_inv_cancel₀ hP0.ne'
          _ ≤ 6 := by norm_num
      calc E x ≤ Cf * P ^ 2 * Real.exp (-(K * Real.log P)) := hE4
        _ = (Cf * Real.exp (-(K * Real.log P))) * P ^ 2 := by ring
        _ ≤ 6 * P ^ 2 := mul_le_mul_of_nonneg_right hZ (sq_nonneg P)
    · push Not at h1
      by_cases h2 : cutPoint 7 P ≤ x
      · exact (hhot_base x h2).trans (div_le_self (by positivity) (by nlinarith only [hx7_1, h2]))
      · push Not at h2
        have hη : |etaCoord P x| ≤ K * Real.log P := by
          unfold etaCoord; unfold cutPoint at h1 h2; rw [neg_mul] at h1
          rw [abs_le]; constructor
          · have h1' := (div_le_iff₀ hP0).mp (show (-(K * Real.log P) - innerC0) / P ≤ x - 1 by linarith only [h1])
            linarith only [h1']
          · have h2' := (le_div_iff₀ hP0).mp (show x - 1 ≤ (7 * Real.log P - innerC0) / P by linarith only [h2])
            have hK7 := mul_le_mul_of_nonneg_right (show (7 : ℝ) ≤ K by linarith only [hK10]) hlogP0.le
            linarith only [h2', hK7]
        have hH2x := hH2 x hx hη
        have hq : |E x / (ν * P ^ 2) - Real.exp (-(innerTheta (etaCoord P x))) / 2| ≤
            Np.eval a * P⁻¹ * (1 + |etaCoord P x|) ^ Np.deg :=
          le_trans (le_add_of_nonneg_right (abs_nonneg _)) hH2x
        have hpow : (1 + |etaCoord P x|) ^ Np.deg ≤ (1 + K * Real.log P) ^ Np.deg :=
          pow_le_pow_left₀ (by positivity) (by linarith only [hη]) _
        have herr : Np.eval a * P⁻¹ * (1 + |etaCoord P x|) ^ Np.deg ≤ 1 := by
          have h2b : Np.eval a * (1 + |etaCoord P x|) ^ Np.deg ≤ P :=
            ((mul_le_mul_of_nonneg_left hpow (Np.eval_nonneg ha0.le)).trans hNpK_P14).trans hP14_le
          calc Np.eval a * P⁻¹ * (1 + |etaCoord P x|) ^ Np.deg
              = (Np.eval a * (1 + |etaCoord P x|) ^ Np.deg) / P := by ring
            _ ≤ P / P := div_le_div_of_nonneg_right h2b hP0.le
            _ = 1 := div_self hP0.ne'
        have hexp1 : Real.exp (-(innerTheta (etaCoord P x))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith only [innerTheta_pos (etaCoord P x)])
        have hq_le : E x / (ν * P ^ 2) ≤ 2 := by linarith only [(abs_le.mp hq).2, herr, hexp1]
        have hmul := mul_le_mul_of_nonneg_right hq_le (show 0 ≤ ν * P ^ 2 by positivity)
        have heq : E x / (ν * P ^ 2) * (ν * P ^ 2) = E x := by field_simp [hν0.ne', hP0.ne']
        rw [heq] at hmul; nlinarith only [hmul, hν1, sq_nonneg P]
  have hEf_hot : ∀ x ≥ cutPoint Kcut P, E x * f x ≤ P ^ (-(Htarget + 6)) := by
    intro x hx
    by_cases hx2 : x ≤ 2
    · have hη_ge : Kcut * Real.log P ≤ etaCoord P x := by
        unfold etaCoord; unfold cutPoint at hx
        have := (div_le_iff₀ hP0).mp (show (Kcut * Real.log P - innerC0) / P ≤ x - 1 by linarith only [hx])
        linarith only [this]
      have hηh_le : ηh ≤ etaCoord P x := by
        have h1 : Real.log P ≤ Kcut * Real.log P := by nlinarith only [hKcut10, hlogP0]
        linarith only [(abs_le.mp hηh_logP).2, h1, hη_ge]
      have hf3 := hH3a x (by linarith only [hx0_1, hx]) hηh_le hx2
      have hE6 := hE_global x (by linarith only [hx0_1, hx])
      have hexp_split : Real.exp (-(cf * (etaCoord P x - ηh))) ≤
          Real.exp (cf * |ηh|) * Real.exp (-(cf * Kcut * Real.log P)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have h1 : cf * (Kcut * Real.log P) ≤ cf * etaCoord P x := mul_le_mul_of_nonneg_left hη_ge hcf.le
        have h2 : cf * ηh ≤ cf * |ηh| := mul_le_mul_of_nonneg_left (le_abs_self ηh) hcf.le
        linarith only [h1, h2]
      have hpow_le : Real.exp (-(cf * Kcut * Real.log P)) ≤ P ^ (-(Htarget + 10)) := by
        rw [Real.rpow_def_of_pos hP0, Real.exp_le_exp]
        have h1 : Htarget + 10 ≤ cf * Kcut := by
          have := mul_le_mul_of_nonneg_left hKcut_cf hcf.le
          have e : cf * ((Htarget + 10) / cf + 1) = Htarget + 10 + cf := by field_simp [hcf.ne']
          linarith only [this, e, hcf]
        have := mul_le_mul_of_nonneg_right h1 hlogP0.le; linarith only [this]
      have h6C : 6 * Cf * Real.exp (cf * |ηh|) * P ^ 2 ≤ P ^ (4 : ℝ) := by
        rw [show P ^ (4 : ℝ) = P ^ 4 by norm_cast]
        have h1 := hCη_P14.trans hP14_le
        have h2 : P * P ^ 2 ≤ P ^ 4 := by
          have h2a : P ^ 3 ≤ P ^ 4 := pow_le_pow_right₀ hP1 (by omega)
          linarith only [h2a, (show P * P ^ 2 = P ^ 3 by ring)]
        have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg P)
        linarith only [h2, h3]
      calc E x * f x ≤ (6 * P ^ 2) * (Cf * (Real.exp (cf * |ηh|) * Real.exp (-(cf * Kcut * Real.log P)))) :=
            mul_le_mul hE6 (hf3.trans (mul_le_mul_of_nonneg_left hexp_split hCf.le))
              (hEf_pos x (by linarith only [hx0_1, hx])).1.le (by positivity)
        _ = (6 * Cf * Real.exp (cf * |ηh|) * P ^ 2) * Real.exp (-(cf * Kcut * Real.log P)) := by ring
        _ ≤ P ^ (4 : ℝ) * P ^ (-(Htarget + 10)) :=
            mul_le_mul h6C hpow_le (Real.exp_pos _).le (Real.rpow_nonneg hP0.le _)
        _ = P ^ (-(Htarget + 6)) := by rw [← Real.rpow_add hP0]; congr 1; ring
    · push Not at hx2
      have h3b := hH3b x hx2.le
      have hinv1 : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hx2])
      have hexp1 : Real.exp (-(cf * P)) ≤ Real.exp (-(cf * Real.exp (a / 3))) :=
        Real.exp_le_exp.mpr (by nlinarith only [hcf, hPa3])
      have hexp2 : Real.exp (-(a * (Htarget + 12))) ≤ P ^ (-(Htarget + 6)) := by
        rw [Real.rpow_def_of_pos hP0, Real.exp_le_exp]
        have h1 : (Htarget + 6) * Real.log P ≤ (Htarget + 6) * a :=
          mul_le_mul_of_nonneg_left hlogPa (by linarith only [hHt])
        linarith only [h1, ha0]
      calc E x * f x ≤ Real.exp (-(cf * P)) * (1 + x)⁻¹ := h3b
        _ ≤ Real.exp (-(cf * P)) * 1 := mul_le_mul_of_nonneg_left hinv1 (Real.exp_pos _).le
        _ = Real.exp (-(cf * P)) := mul_one _
        _ ≤ Real.exp (-(a * (Htarget + 12))) := hexp1.trans hexp_dom
        _ ≤ P ^ (-(Htarget + 6)) := hexp2
  have hEf_global : ∀ x ≥ 0, E x * f x ≤ 10 * P ^ 2 := by
    intro x hx
    by_cases hx0_le : cutPoint Kcut P ≤ x
    · have h1 := hEf_hot x hx0_le
      have h2 : P ^ (-(Htarget + 6)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hHt])
      nlinarith only [h1, h2, hP1]
    · push Not at hx0_le
      by_cases hxc : x ≤ cutPoint (-K) P
      · have hE4 := hH4 x ⟨hx, hxc⟩
        have hf1 := hH1_f x ⟨hx, hxc⟩
        have hZ1 : Cf * P * Real.exp (-(K * Real.log P)) ≤ 10 := by
          rw [show Real.exp (-(K * Real.log P)) = P ^ (-K) by rw [Real.rpow_def_of_pos hP0]; congr 1; ring]
          have h2 : P ^ (-K) ≤ P ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hK10])
          have hP2 : P * P ^ (-2 : ℝ) = P⁻¹ := by
            rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hP0.le, Real.rpow_natCast]
            field_simp [hP0.ne']
          calc Cf * P * P ^ (-K) ≤ Cf * (P * P ^ (-2 : ℝ)) := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hP0.le) hCf.le
            _ = Cf * P⁻¹ := by rw [hP2]
            _ ≤ P * P⁻¹ := mul_le_mul_of_nonneg_right hCf_P (inv_nonneg.mpr hP0.le)
            _ = 1 := mul_inv_cancel₀ hP0.ne'
            _ ≤ 10 := by norm_num
        calc E x * f x ≤ (Cf * P ^ 2 * Real.exp (-(K * Real.log P))) * P :=
              mul_le_mul hE4 hf1 (hEf_pos x hx).1.le (by positivity)
          _ = (Cf * P * Real.exp (-(K * Real.log P))) * P ^ 2 := by ring
          _ ≤ 10 * P ^ 2 := mul_le_mul_of_nonneg_right hZ1 (sq_nonneg P)
      · push Not at hxc
        have hη : |etaCoord P x| ≤ K * Real.log P := by
          unfold etaCoord; unfold cutPoint at hxc hx0_le; rw [neg_mul] at hxc
          rw [abs_le]; constructor
          · have h1 := (div_le_iff₀ hP0).mp (show (-(K * Real.log P) - innerC0) / P ≤ x - 1 by linarith only [hxc])
            linarith only [h1]
          · have h2 := (le_div_iff₀ hP0).mp (show x - 1 ≤ (Kcut * Real.log P - innerC0) / P by linarith only [hx0_le])
            have hKmul := mul_le_mul_of_nonneg_right hKcut_le_K hlogP0.le
            linarith only [h2, hKmul]
        have h2 := hH2 x hx hη
        have hK0 : 0 ≤ K := by linarith only [hK10]
        have hpos_d : 0 < 10 + K * a + |innerC0| := by positivity
        have herr : Np.eval a * P⁻¹ * (1 + |etaCoord P x|) ^ Np.deg ≤ (10 + K * a + |innerC0|)⁻¹ := by
          have hpow : (1 + |etaCoord P x|) ^ Np.deg ≤ (1 + K * Real.log P) ^ Np.deg :=
            pow_le_pow_left₀ (by positivity) (by linarith only [hη]) _
          have h2b : Np.eval a * (1 + |etaCoord P x|) ^ Np.deg ≤ P ^ (1 / 4 : ℝ) :=
            (mul_le_mul_of_nonneg_left hpow (Np.eval_nonneg ha0.le)).trans hNpK_P14
          have hbound : (10 + K * a + |innerC0|) * (Np.eval a * (1 + |etaCoord P x|) ^ Np.deg) ≤ P :=
            (mul_le_mul h10K_P14 h2b (mul_nonneg (Np.eval_nonneg ha0.le) (by positivity))
              (Real.rpow_nonneg hP0.le _)).trans (hP14_sq.trans hP12_le)
          have hbound' : Np.eval a * (1 + |etaCoord P x|) ^ Np.deg ≤ (10 + K * a + |innerC0|)⁻¹ * P :=
            (le_inv_mul_iff₀ hpos_d).mpr hbound
          rw [show Np.eval a * P⁻¹ * (1 + |etaCoord P x|) ^ Np.deg =
            (Np.eval a * (1 + |etaCoord P x|) ^ Np.deg) / P by ring, div_le_iff₀ hP0]
          exact hbound'
        have hϑ_pos := innerTheta_pos (etaCoord P x)
        have hϑ_le : innerTheta (etaCoord P x) ≤ 6 + |innerC0| + K * a := by
          rcases le_or_gt (etaCoord P x) 0 with hη0 | hη0
          · have h2t := two_add_innerTheta_le hη0
            have hKa : |etaCoord P x| ≤ K * a := hη.trans (mul_le_mul_of_nonneg_left hlogPa hK0)
            linarith only [h2t, hKa]
          · have h0t : innerTheta (etaCoord P x) ≤ innerTheta 0 := innerTheta_strictAnti.antitone hη0.le
            rw [innerTheta_zero] at h0t
            have hKa0 : 0 ≤ K * a := mul_nonneg hK0 ha0.le
            linarith only [h0t, abs_nonneg innerC0, hKa0]
        have hq_le : E x / (ν * P ^ 2) ≤ Real.exp (-(innerTheta (etaCoord P x))) / 2 + (10 + K * a + |innerC0|)⁻¹ := by
          have h2a := (abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) h2)).2
          linarith only [h2a, herr]
        have hf_le : f x ≤ innerTheta (etaCoord P x) + (10 + K * a + |innerC0|)⁻¹ := by
          have h2b := (abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) h2)).2
          linarith only [h2b, herr]
        have hδ1 : (10 + K * a + |innerC0|)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith only [abs_nonneg innerC0, mul_nonneg hK0 ha0.le])
        have hte : Real.exp (-(innerTheta (etaCoord P x))) * innerTheta (etaCoord P x) ≤ 1 := by
          have h1 := Real.add_one_le_exp (innerTheta (etaCoord P x))
          have h2' : Real.exp (-(innerTheta (etaCoord P x))) * Real.exp (innerTheta (etaCoord P x)) = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          nlinarith only [h1, h2', Real.exp_pos (-(innerTheta (etaCoord P x)))]
        have hprod_le : (Real.exp (-(innerTheta (etaCoord P x))) / 2 + (10 + K * a + |innerC0|)⁻¹) *
            (innerTheta (etaCoord P x) + (10 + K * a + |innerC0|)⁻¹) ≤ 10 := by
          have h1 : (10 + K * a + |innerC0|)⁻¹ * innerTheta (etaCoord P x) ≤ 1 := by
            rw [inv_mul_eq_div, div_le_one hpos_d]; linarith only [hϑ_le]
          have h2' : Real.exp (-(innerTheta (etaCoord P x))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith only [hϑ_pos])
          have h3' : 0 ≤ (10 + K * a + |innerC0|)⁻¹ := inv_nonneg.mpr hpos_d.le
          have h4' : 0 ≤ Real.exp (-(innerTheta (etaCoord P x))) := (Real.exp_pos _).le
          nlinarith only [h1, h2', h3', h4', hδ1, hte]
        have hqf : E x / (ν * P ^ 2) * f x ≤ 10 :=
          (mul_le_mul hq_le hf_le (hEf_pos x hx).1.le (by positivity)).trans hprod_le
        have hmul := mul_le_mul_of_nonneg_right hqf (show 0 ≤ ν * P ^ 2 by positivity)
        have e : E x / (ν * P ^ 2) * f x * (ν * P ^ 2) = E x * f x := by field_simp [hν0.ne', hP0.ne']
        rw [e] at hmul; nlinarith only [hmul, hν1, sq_nonneg P]
  exact ⟨hE_global, hEf_hot, hEf_global⟩

set_option maxHeartbeats 800000 in
/-- Step 1 of `uc8:pinned`: cold comparison on `[0, x_c]` via `coldcomp_a` and `coldcomp_a_deriv`.
Yields the pointwise decay estimates for `u, v`, the bound `|u| + |v| ≤ 2 𝔄₀`, and the derivative
bound `|u1| + |v1| ≤ 20 a ϖ_j 𝔄₀` at EVERY point of `[0, x_c]`. -/
lemma pinned_cold_step {ν a P μ lam K Cf Np_val δj ϖj A0 : ℝ}
    {E f u u1 u2 v v1 v2 : ℝ → ℝ}
    (hν23 : 2 / 3 ≤ ν) (hν1 : ν < 1) (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hCf : 0 < Cf) (hNp_pos : 0 < Np_val)
    (hK20 : 20 ≤ K) (hlam_lo : (9 / 10) * a ≤ lam) (hlam_hi : lam ≤ (22 / 10) * a)
    (hlogPa : Real.log P ≤ a) (hlogP10 : 10 ≤ Real.log P)
    (hδj_eq : δj = max 0 (1 - (lam - μ) / a) + 2 / Real.log P)
    (hϖj_eq : ϖj = (Np_val * P) ^ (ν⁻¹ * δj))
    (hH1_lo : Np_val⁻¹ ≤ P * gw a 1)
    (hxc_pos : 0 < cutPoint (-K) P) (hxc_le1 : cutPoint (-K) P ≤ 1)
    (hcold_small : 20 * a * ν⁻¹ * Cf * (Np_val + 1) ^ 2 ≤ P ^ 10)
    (hEf_pos : ∀ x ≥ 0, 0 < f x ∧ 0 < E x)
    (hH1_f : ∀ x ∈ Icc 0 (cutPoint (-K) P), f x ≤ P)
    (hH4 : ∀ x ∈ Icc 0 (cutPoint (-K) P), E x ≤ Cf * P ^ 2 * Real.exp (-(K * Real.log P)))
    (hu_d : ∀ x, HasDerivAt u (u1 x) x) (hu1_d : ∀ x, HasDerivAt u1 (u2 x) x)
    (hv_d : ∀ x, HasDerivAt v (v1 x) x) (hv1_d : ∀ x, HasDerivAt v1 (v2 x) x)
    (hu1_0 : u1 0 = 0) (hv1_0 : v1 0 = 0)
    (hode_u : ∀ x ≥ 0, odeOp ν (fun t => a * t) (fun _ => lam - μ) u x = -(E x * (u x + f x * v x)))
    (hode_v : ∀ x ≥ 0, odeOp 1 (fun t => a * t) (fun _ => lam) v x = ν⁻¹ * (E x * (u x + f x * v x)))
    (hA0_nn : 0 ≤ A0) (hA0_xc : |u (cutPoint (-K) P)| + |v (cutPoint (-K) P)| ≤ A0) :
    let θ := 1 - δj
    (∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P),
      |u x| ≤ (gaussW a ν (cutPoint (-K) P) / gaussW a ν x) ^ θ * |u (cutPoint (-K) P)| + P ^ (-4 : ℝ) * A0 ∧
      |v x| ≤ (gaussW a 1 (cutPoint (-K) P) / gaussW a 1 x) ^ θ * |v (cutPoint (-K) P)| + P ^ (-4 : ℝ) * A0 ∧
      |u x| + |v x| ≤ 2 * A0 ∧
      |u1 x| + |v1 x| ≤ 20 * a * ϖj * A0) ∧
    (0 < δj ∧ δj ≤ 1 / 4 ∧ 1 ≤ ϖj ∧ ϖj ≤ (Np_val * P) ^ (1 / 2 : ℝ)) := by
  have hν0 : 0 < ν := by linarith only [hν23]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hP0 : 0 < P := by linarith only [hP1]
  have hlogP0 : 0 < Real.log P := by linarith only [hlogP10]
  have hdu : deriv u = u1 := funext fun x => (hu_d x).deriv
  have hdv : deriv v = v1 := funext fun x => (hv_d x).deriv
  set xc := cutPoint (-K) P
  set θ := 1 - δj
  have hδj_pos : 0 < δj := by
    rw [hδj_eq]; have : 0 ≤ max 0 (1 - (lam - μ) / a) := le_max_left _ _
    have : 0 < 2 / Real.log P := by positivity
    linarith only [‹0 ≤ max 0 (1 - (lam - μ) / a)›, ‹0 < 2 / Real.log P›]
  have hδj_le : δj ≤ 1 / 4 := by
    rw [hδj_eq]
    have h1 : 1 - (lam - μ) / a ≤ 11 / 100 := by
      have : (lam - μ) / a ≥ 89 / 100 := by rw [ge_iff_le, le_div_iff₀ ha0]; linarith only [hlam_lo, hμ1, ha5]
      linarith only [this]
    have h2 : max 0 (1 - (lam - μ) / a) ≤ 11 / 100 := max_le (by norm_num) h1
    have h3 : 2 / Real.log P ≤ 2 / 10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogP10
    have h3' : 2 / Real.log P ≤ 1 / 5 := by linarith only [h3]
    -- Even sharper: `log P ≥ 10` gives `2 / log P ≤ 0.2`, wait: `0.11 + 0.2 = 0.31`!
    -- Wait: we have `P ≥ 10^8`, so `log P ≥ 18`! Let's prove `15 ≤ log P` from `10^8 ≤ P`!
    have h15 : 15 ≤ Real.log P := by
      have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have h15e : Real.exp 15 ≤ 10 ^ 8 := by
        rw [show (15 : ℝ) = (15 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact (pow_le_pow_left₀ (Real.exp_pos 1).le he3 15).trans (by norm_num)
      exact (Real.le_log_iff_exp_le hP0).mpr (h15e.trans hP1e8)
    have h4 : 2 / Real.log P ≤ 2 / 15 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h15
    linarith only [h2, h4]
  have hθ_lo : 3 / 4 ≤ θ := by show 3 / 4 ≤ 1 - δj; linarith only [hδj_le]
  have hθ_pos : 0 < θ := by linarith only [hθ_lo]
  have hθ_le1 : θ ≤ 1 := by show 1 - δj ≤ 1; linarith only [hδj_pos]
  have hNpP_ge1 : 1 ≤ Np_val * P := by
    have hgw1 : gw a 1 ≤ 1 := by unfold gw; exact Real.exp_le_one_iff.mpr (by nlinarith only [ha0])
    have h1 : Np_val⁻¹ ≤ P := hH1_lo.trans (mul_le_of_le_one_right hP0.le hgw1)
    exact (inv_le_iff_one_le_mul₀' hNp_pos).mp h1
  have hνi_le : ν⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν23]
  have hϖj_ge1 : 1 ≤ ϖj := by
    rw [hϖj_eq]; exact Real.one_le_rpow hNpP_ge1 (by positivity)
  have hϖj_le : ϖj ≤ (Np_val * P) ^ (1 / 2 : ℝ) := by
    rw [hϖj_eq]; exact Real.rpow_le_rpow_of_exponent_le hNpP_ge1 (by nlinarith only [hνi_le, hδj_pos, hδj_le])
  have hκu_ge2 : 2 ≤ (lam - μ) - θ * a := by
    have h1 : 1 - (lam - μ) / a + 2 / Real.log P ≤ δj := by
      rw [hδj_eq]; linarith only [le_max_right (0 : ℝ) (1 - (lam - μ) / a)]
    have h2 : 2 * a / Real.log P ≤ (lam - μ) - (1 - δj) * a := by
      have hm := mul_le_mul_of_nonneg_right h1 ha0.le
      have e : (1 - (lam - μ) / a + 2 / Real.log P) * a = a - (lam - μ) + 2 * a / Real.log P := by
        field_simp [ha0.ne']
      linarith only [hm, e]
    have h3 : 2 ≤ 2 * a / Real.log P := by rw [le_div_iff₀ hlogP0]; linarith only [hlogPa]
    linarith only [h2, h3]
  have hκv_ge2 : 2 ≤ lam - θ * a := by linarith only [hκu_ge2, hμ0]
  -- Lower bounds on `gaussW a ν x` and `gaussW a 1 x` on `[0, xc]`
  have hm_ge : ∀ d ∈ ({ν, (1 : ℝ)} : Set ℝ), ∀ x ∈ Icc (0 : ℝ) xc,
      (Np_val * P) ^ (-ν⁻¹) ≤ gaussW a d x := by
    intro d hd x hx
    have hd_ge : ν ≤ d := by rcases hd with rfl | rfl; exact le_rfl; exact hν1.le
    have hd_pos : 0 < d := lt_of_lt_of_le hν0 hd_ge
    have h1 : gaussW a ν 1 ≤ gaussW a d x := by
      unfold gaussW; apply Real.exp_le_exp.mpr
      have hx2 : x ^ 2 ≤ 1 := by nlinarith only [hx.1, hx.2, hxc_le1]
      have hdiv : a * x ^ 2 / (2 * d) ≤ a * 1 ^ 2 / (2 * ν) := by
        calc a * x ^ 2 / (2 * d) ≤ a * 1 ^ 2 / (2 * d) :=
              div_le_div_of_nonneg_right (by nlinarith only [ha0, hx2]) (by positivity)
          _ ≤ a * 1 ^ 2 / (2 * ν) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hd_ge])
      rw [neg_div, neg_div]; linarith only [hdiv]
    have h2 : gaussW a ν 1 = gw a 1 ^ ν⁻¹ := by
      unfold gaussW gw; rw [← Real.exp_mul]; congr 1; field_simp [hν0.ne']
    have h3 : (Np_val * P)⁻¹ ≤ gw a 1 := by
      rw [inv_le_iff_one_le_mul₀' (by positivity)]
      have := (inv_le_iff_one_le_mul₀' hNp_pos).mp hH1_lo
      linarith only [this]
    have h4 : (Np_val * P) ^ (-ν⁻¹) ≤ gw a 1 ^ ν⁻¹ := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
      exact Real.rpow_le_rpow (by positivity) h3 (inv_nonneg.mpr hν0.le)
    rw [← h2] at h4; exact h4.trans h1
  have hm_pow_varpi : ∀ d ∈ ({ν, (1 : ℝ)} : Set ℝ), ∀ x ∈ Icc (0 : ℝ) xc,
      gaussW a d x ^ (θ - 1) ≤ ϖj := by
    intro d hd x hx
    have hm := hm_ge d hd x hx
    have hθ1 : θ - 1 = -δj := by show 1 - δj - 1 = -δj; ring
    rw [hθ1, Real.rpow_neg (gaussW_pos a d x).le]
    have h1 : (gaussW a d x)⁻¹ ≤ (Np_val * P) ^ ν⁻¹ := by
      have hm' : ((Np_val * P) ^ ν⁻¹)⁻¹ ≤ gaussW a d x := by
        rwa [← Real.rpow_neg (by positivity)]
      exact (inv_le_comm₀ (by positivity) (gaussW_pos a d x)).mp hm'
    calc ((gaussW a d x) ^ δj)⁻¹ = (gaussW a d x)⁻¹ ^ δj := (Real.inv_rpow (gaussW_pos a d x).le δj).symm
      _ ≤ ((Np_val * P) ^ ν⁻¹) ^ δj := Real.rpow_le_rpow (inv_nonneg.mpr (gaussW_pos a d x).le) h1 hδj_pos.le
      _ = ϖj := by rw [← Real.rpow_mul (by positivity), hϖj_eq]
  have hm_inv_le : ∀ d ∈ ({ν, (1 : ℝ)} : Set ℝ), ∀ x ∈ Icc (0 : ℝ) xc,
      (gaussW a d x)⁻¹ ≤ (Np_val + 1) ^ 2 * P ^ 2 := by
    intro d hd x hx
    have hm := hm_ge d hd x hx
    have h1 : (gaussW a d x)⁻¹ ≤ (Np_val * P) ^ ν⁻¹ := by
      have hm' : ((Np_val * P) ^ ν⁻¹)⁻¹ ≤ gaussW a d x := by rwa [← Real.rpow_neg (by positivity)]
      exact (inv_le_comm₀ (by positivity) (gaussW_pos a d x)).mp hm'
    have h2 : (Np_val * P) ^ ν⁻¹ ≤ (Np_val * P) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hNpP_ge1 (by linarith only [hνi_le])
    rw [show (Np_val * P) ^ (2 : ℝ) = Np_val ^ 2 * P ^ 2 by norm_cast; ring] at h2
    have h3 : Np_val ^ 2 ≤ (Np_val + 1) ^ 2 := by nlinarith only [hNp_pos]
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg P)))
  -- Supremum `𝔐` on `[0, xc]` and absorption `𝔐 ≤ 2 A0`
  have hu_c : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu_d x).continuousAt
  have hv_c : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv_d x).continuousAt
  set M := sSup ((fun x => |u x| + |v x|) '' Icc 0 xc)
  have hM_bdd : BddAbove ((fun x => |u x| + |v x|) '' Icc 0 xc) :=
    (isCompact_Icc.image_of_continuousOn (hu_c.abs.add hv_c.abs).continuousOn).bddAbove
  have hM_nn : 0 ≤ M := Real.sSup_nonneg fun _ ⟨_, _, h⟩ => h ▸ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have huv_le_M : ∀ x ∈ Icc (0 : ℝ) xc, |u x| + |v x| ≤ M := fun x hx => le_csSup hM_bdd ⟨x, hx, rfl⟩
  have hG_coeff : ∀ x ∈ Icc (0 : ℝ) xc, |E x * (u x + f x * v x)| ≤ Cf * P ^ (3 - K) * M := by
    intro x hx
    have hE4 := hH4 x hx
    have hf1 := hH1_f x hx
    have h1 : |u x + f x * v x| ≤ P * M := by
      have htri : |u x + f x * v x| ≤ |u x| + f x * |v x| := by
        calc |u x + f x * v x| ≤ |u x| + |f x * v x| := abs_add_le _ _
          _ = |u x| + f x * |v x| := by rw [abs_mul, abs_of_pos (hEf_pos x hx.1).1]
      have h2 : |u x| + f x * |v x| ≤ P * (|u x| + |v x|) := by
        have h3 : f x * |v x| ≤ P * |v x| := mul_le_mul_of_nonneg_right hf1 (abs_nonneg _)
        have h4 : |u x| ≤ P * |u x| := le_mul_of_one_le_left (abs_nonneg _) hP1
        linarith only [h3, h4]
      exact htri.trans (h2.trans (mul_le_mul_of_nonneg_left (huv_le_M x hx) hP0.le))
    have hExp : Real.exp (-(K * Real.log P)) = P ^ (-K) := by
      rw [Real.rpow_def_of_pos hP0]; congr 1; ring
    rw [abs_mul, abs_of_pos (hEf_pos x hx.1).2]
    calc E x * |u x + f x * v x|
        ≤ (Cf * P ^ 2 * P ^ (-K)) * (P * M) := by
          rw [← hExp]; exact mul_le_mul hE4 h1 (abs_nonneg _) (by positivity)
      _ = Cf * (P ^ (2 : ℝ) * P ^ (1 : ℝ) * P ^ (-K)) * M := by norm_cast; ring
      _ = Cf * P ^ (3 - K) * M := by
          rw [← Real.rpow_add hP0, ← Real.rpow_add hP0, show (2 : ℝ) + 1 + -K = 3 - K by ring]
  have hsmall_G : (1 + 22 / 10 * a / 2) * (ν⁻¹ * Cf * P ^ (3 - K)) * ((Np_val + 1) ^ 2 * P ^ 2) / ν ≤
      (1 / 4) * P ^ (-4 : ℝ) := by
    have hK20' : P ^ (3 - K) ≤ P ^ (-17 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hK20])
    have h1 : (1 + 22 / 10 * a / 2) * (ν⁻¹ * Cf) * (Np_val + 1) ^ 2 / ν ≤ P ^ 10 := by
      have h1a : 1 + 22 / 10 * a / 2 ≤ 2 * a := by linarith only [ha5]
      have h1b : (1 + 22 / 10 * a / 2) * (ν⁻¹ * Cf) * (Np_val + 1) ^ 2 / ν ≤
          2 * a * (3 / 2) * ν⁻¹ * Cf * (Np_val + 1) ^ 2 := by
        rw [div_eq_mul_inv]
        have hpos1 : 0 ≤ ν⁻¹ * Cf * (Np_val + 1) ^ 2 := by positivity
        calc (1 + 22 / 10 * a / 2) * (ν⁻¹ * Cf) * (Np_val + 1) ^ 2 * ν⁻¹
            = (1 + 22 / 10 * a / 2) * ν⁻¹ * (ν⁻¹ * Cf * (Np_val + 1) ^ 2) := by ring
          _ ≤ (2 * a) * (3 / 2) * (ν⁻¹ * Cf * (Np_val + 1) ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul h1a hνi_le (inv_nonneg.mpr hν0.le) (by positivity)) hpos1
          _ = 2 * a * (3 / 2) * ν⁻¹ * Cf * (Np_val + 1) ^ 2 := by ring
      have hpos2 : 0 ≤ a * ν⁻¹ * Cf * (Np_val + 1) ^ 2 := by positivity
      linarith only [h1b, hcold_small, hpos2]
    have h2 : P ^ 10 * P ^ (-17 : ℝ) * P ^ 2 = P ^ (-5 : ℝ) := by
      rw [show P ^ 10 = P ^ (10 : ℝ) by norm_cast, show P ^ 2 = P ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_add hP0, ← Real.rpow_add hP0]; congr 1; norm_num
    have h3 : P ^ (-5 : ℝ) ≤ (1 / 4) * P ^ (-4 : ℝ) := by
      rw [show (-5 : ℝ) = (-4 : ℝ) + (-1 : ℝ) by norm_num, Real.rpow_add hP0, Real.rpow_neg_one]
      have hP4 : P⁻¹ ≤ 1 / 4 := by rw [inv_le_comm₀ hP0 (by norm_num)]; linarith only [hP1e8]
      have hpos := Real.rpow_pos_of_pos hP0 (-4 : ℝ)
      nlinarith only [hP4, hpos]
    calc (1 + 22 / 10 * a / 2) * (ν⁻¹ * Cf * P ^ (3 - K)) * ((Np_val + 1) ^ 2 * P ^ 2) / ν
        = ((1 + 22 / 10 * a / 2) * (ν⁻¹ * Cf) * (Np_val + 1) ^ 2 / ν) * P ^ (3 - K) * P ^ 2 := by ring
      _ ≤ P ^ 10 * P ^ (-17 : ℝ) * P ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 hK20' (Real.rpow_nonneg hP0.le _) (by positivity)) (sq_nonneg P)
      _ = P ^ (-5 : ℝ) := h2
      _ ≤ (1 / 4) * P ^ (-4 : ℝ) := h3
  have hcold_u := coldcomp_a (d := ν) (a := a) (xc := xc) (lam := lam - μ) (θ := θ)
    (G := Cf * P ^ (3 - K) * M) (y := u) (g := fun x => -(E x * (u x + f x * v x))) (U := Set.univ)
    hν0 ha0 hxc_pos hθ_pos hθ_le1 (by linarith only [hκu_ge2]) isOpen_univ (subset_univ _)
    (fun x _ => (hu_d x).differentiableAt) (fun x _ => by rw [hdu]; exact (hu1_d x).differentiableAt)
    (by rw [hdu]; exact hu1_0) (fun x hx => hode_u x hx.1)
    (fun x hx => by rw [abs_neg]; exact hG_coeff x hx)
  have hcold_v := coldcomp_a (d := 1) (a := a) (xc := xc) (lam := lam) (θ := θ)
    (G := ν⁻¹ * Cf * P ^ (3 - K) * M) (y := v) (g := fun x => ν⁻¹ * (E x * (u x + f x * v x))) (U := Set.univ)
    one_pos ha0 hxc_pos hθ_pos hθ_le1 (by linarith only [hκv_ge2]) isOpen_univ (subset_univ _)
    (fun x _ => (hv_d x).differentiableAt) (fun x _ => by rw [hdv]; exact (hv1_d x).differentiableAt)
    (by rw [hdv]; exact hv1_0) (fun x hx => hode_v x hx.1)
    (fun x hx => by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
      calc ν⁻¹ * |E x * (u x + f x * v x)| ≤ ν⁻¹ * (Cf * P ^ (3 - K) * M) :=
            mul_le_mul_of_nonneg_left (hG_coeff x hx) (inv_nonneg.mpr hν0.le)
        _ = ν⁻¹ * Cf * P ^ (3 - K) * M := by ring)
  have herr_term : ∀ d ∈ ({ν, (1 : ℝ)} : Set ℝ), ∀ x ∈ Icc (0 : ℝ) xc,
      ν⁻¹ * Cf * P ^ (3 - K) * M / (2 * gaussW a d x ^ θ) ≤ (1 / 4) * P ^ (-4 : ℝ) * M := by
    intro d hd x hx
    have h1 : (gaussW a d x ^ θ)⁻¹ ≤ (gaussW a d x)⁻¹ := by
      have hm1 : gaussW a d x ≤ 1 := gaussW_le_one ha0.le (by rcases hd with rfl | rfl; exact hν0; exact one_pos)
      have hpow : gaussW a d x ≤ gaussW a d x ^ θ := by
        conv_lhs => rw [← Real.rpow_one (gaussW a d x)]
        exact Real.rpow_le_rpow_of_exponent_ge (gaussW_pos a d x) hm1 hθ_le1
      exact inv_anti₀ (gaussW_pos a d x) hpow
    have h2 : (gaussW a d x ^ θ)⁻¹ ≤ (Np_val + 1) ^ 2 * P ^ 2 := h1.trans (hm_inv_le d hd x hx)
    have h3 : ν⁻¹ * Cf * P ^ (3 - K) * ((Np_val + 1) ^ 2 * P ^ 2) ≤ (1 / 4) * P ^ (-4 : ℝ) := by
      have hcoef : 1 ≤ (1 + 22 / 10 * a / 2) / ν := by
        rw [one_le_div hν0]; linarith only [ha5, hν1]
      have hnn : 0 ≤ ν⁻¹ * Cf * P ^ (3 - K) * ((Np_val + 1) ^ 2 * P ^ 2) := by positivity
      calc ν⁻¹ * Cf * P ^ (3 - K) * ((Np_val + 1) ^ 2 * P ^ 2)
          ≤ ((1 + 22 / 10 * a / 2) / ν) * (ν⁻¹ * Cf * P ^ (3 - K) * ((Np_val + 1) ^ 2 * P ^ 2)) :=
            le_mul_of_one_le_left hnn hcoef
        _ = (1 + 22 / 10 * a / 2) * (ν⁻¹ * Cf * P ^ (3 - K)) * ((Np_val + 1) ^ 2 * P ^ 2) / ν := by ring
        _ ≤ (1 / 4) * P ^ (-4 : ℝ) := hsmall_G
    calc ν⁻¹ * Cf * P ^ (3 - K) * M / (2 * gaussW a d x ^ θ)
        ≤ (ν⁻¹ * Cf * P ^ (3 - K) * M) * (gaussW a d x ^ θ)⁻¹ := by
          rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
          have hnn : 0 ≤ ν⁻¹ * Cf * P ^ (3 - K) * M := by positivity
          have hinv : 0 ≤ (gaussW a d x ^ θ)⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg (gaussW_pos a d x).le θ)
          have : ν⁻¹ * Cf * P ^ (3 - K) * M * 2⁻¹ ≤ ν⁻¹ * Cf * P ^ (3 - K) * M := by linarith only [hnn]
          exact mul_le_mul_of_nonneg_right this hinv
      _ ≤ (ν⁻¹ * Cf * P ^ (3 - K) * M) * ((Np_val + 1) ^ 2 * P ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (ν⁻¹ * Cf * P ^ (3 - K) * ((Np_val + 1) ^ 2 * P ^ 2)) * M := by ring
      _ ≤ (1 / 4) * P ^ (-4 : ℝ) * M := mul_le_mul_of_nonneg_right h3 hM_nn
  have hM_le : M ≤ 2 * A0 := by
    have hM1 : M ≤ A0 + (1 / 2) * M := by
      refine csSup_le ((nonempty_Icc.mpr hxc_pos.le).image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hu := hcold_u x hx
      have hv := hcold_v x hx
      have hru : (gaussW a ν xc / gaussW a ν x) ^ θ ≤ 1 := by
        apply Real.rpow_le_one (div_nonneg (gaussW_pos a ν xc).le (gaussW_pos a ν x).le)
        · rw [div_le_one (gaussW_pos a ν x)]; unfold gaussW; apply Real.exp_le_exp.mpr
          have hx2 : x ^ 2 ≤ xc ^ 2 := by nlinarith only [hx.1, hx.2]
          have h1 := div_le_div_of_nonneg_right (show a * x ^ 2 ≤ a * xc ^ 2 by nlinarith only [ha0, hx2]) (show 0 ≤ 2 * ν by positivity)
          rw [neg_div, neg_div]; linarith only [h1]
        · exact hθ_pos.le
      have hrv : (gaussW a 1 xc / gaussW a 1 x) ^ θ ≤ 1 := by
        apply Real.rpow_le_one (div_nonneg (gaussW_pos a 1 xc).le (gaussW_pos a 1 x).le)
        · rw [div_le_one (gaussW_pos a 1 x)]; unfold gaussW; apply Real.exp_le_exp.mpr
          have hx2 : x ^ 2 ≤ xc ^ 2 := by nlinarith only [hx.1, hx.2]
          have h1 := div_le_div_of_nonneg_right (show a * x ^ 2 ≤ a * xc ^ 2 by nlinarith only [ha0, hx2]) (show (0 : ℝ) ≤ 2 * 1 by norm_num)
          rw [neg_div, neg_div]; linarith only [h1]
        · exact hθ_pos.le
      have hν1_ge : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν1.le
      have hgu : Cf * P ^ (3 - K) * M / ((lam - μ - θ * a) * gaussW a ν x ^ θ) ≤ (1 / 4) * M := by
        have h1 : Cf * P ^ (3 - K) * M ≤ ν⁻¹ * Cf * P ^ (3 - K) * M :=
          by have := le_mul_of_one_le_left (show 0 ≤ Cf * P ^ (3 - K) * M by positivity) hν1_ge; linarith only [this]
        have h2 := div_le_div_of_nonneg_left (show 0 ≤ ν⁻¹ * Cf * P ^ (3 - K) * M by positivity)
          (mul_pos two_pos (Real.rpow_pos_of_pos (gaussW_pos a ν x) θ))
          (mul_le_mul_of_nonneg_right hκu_ge2 (Real.rpow_nonneg (gaussW_pos a ν x).le θ))
        have h3 := (div_le_div_of_nonneg_right h1 (mul_nonneg (by linarith only [hκu_ge2]) (Real.rpow_nonneg (gaussW_pos a ν x).le θ))).trans h2
        have h4 := h3.trans (herr_term ν (Or.inl rfl) x hx)
        have hP4 : P ^ (-4 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by norm_num)
        nlinarith only [h4, hP4, hM_nn]
      have hgv : ν⁻¹ * Cf * P ^ (3 - K) * M / ((lam - θ * a) * gaussW a 1 x ^ θ) ≤ (1 / 4) * M := by
        have h2 := div_le_div_of_nonneg_left (show 0 ≤ ν⁻¹ * Cf * P ^ (3 - K) * M by positivity)
          (mul_pos two_pos (Real.rpow_pos_of_pos (gaussW_pos a 1 x) θ))
          (mul_le_mul_of_nonneg_right hκv_ge2 (Real.rpow_nonneg (gaussW_pos a 1 x).le θ))
        have h4 := h2.trans (herr_term 1 (Or.inr rfl) x hx)
        have hP4 : P ^ (-4 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by norm_num)
        nlinarith only [h4, hP4, hM_nn]
      have hu' : |u x| ≤ |u xc| + (1 / 4) * M := by
        have := mul_le_of_le_one_left (abs_nonneg (u xc)) hru; linarith only [hu, this, hgu]
      have hv' : |v x| ≤ |v xc| + (1 / 4) * M := by
        have := mul_le_of_le_one_left (abs_nonneg (v xc)) hrv; linarith only [hv, this, hgv]
      linarith only [hu', hv', hA0_xc]
    exact half_absorb hM_nn le_rfl hM1
  refine ⟨fun x hx => ?_, hδj_pos, hδj_le, hϖj_ge1, hϖj_le⟩
  have hν1_ge : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν1.le
  have hP4_A0 : (1 / 4) * P ^ (-4 : ℝ) * M ≤ P ^ (-4 : ℝ) * A0 := by
    have hnn : 0 ≤ P ^ (-4 : ℝ) := Real.rpow_nonneg hP0.le _
    nlinarith only [hM_le, hnn, hA0_nn]
  have hu_pt : |u x| ≤ (gaussW a ν xc / gaussW a ν x) ^ θ * |u xc| + P ^ (-4 : ℝ) * A0 := by
    have h1 := hcold_u x hx
    have h2 : Cf * P ^ (3 - K) * M ≤ ν⁻¹ * Cf * P ^ (3 - K) * M := by
      have := le_mul_of_one_le_left (show 0 ≤ Cf * P ^ (3 - K) * M by positivity) hν1_ge; linarith only [this]
    have h3 : Cf * P ^ (3 - K) * M / ((lam - μ - θ * a) * gaussW a ν x ^ θ) ≤ (1 / 4) * P ^ (-4 : ℝ) * M :=
      ((div_le_div_of_nonneg_right h2 (mul_nonneg (by linarith only [hκu_ge2]) (Real.rpow_nonneg (gaussW_pos a ν x).le θ))).trans
        (div_le_div_of_nonneg_left (by positivity) (mul_pos two_pos (Real.rpow_pos_of_pos (gaussW_pos a ν x) θ))
          (mul_le_mul_of_nonneg_right hκu_ge2 (Real.rpow_nonneg (gaussW_pos a ν x).le θ)))).trans
        (herr_term ν (Or.inl rfl) x hx)
    linarith only [h1, h3, hP4_A0]
  have hv_pt : |v x| ≤ (gaussW a 1 xc / gaussW a 1 x) ^ θ * |v xc| + P ^ (-4 : ℝ) * A0 := by
    have h1 := hcold_v x hx
    have h3 : ν⁻¹ * Cf * P ^ (3 - K) * M / ((lam - θ * a) * gaussW a 1 x ^ θ) ≤ (1 / 4) * P ^ (-4 : ℝ) * M :=
      (div_le_div_of_nonneg_left (by positivity) (mul_pos two_pos (Real.rpow_pos_of_pos (gaussW_pos a 1 x) θ))
        (mul_le_mul_of_nonneg_right hκv_ge2 (Real.rpow_nonneg (gaussW_pos a 1 x).le θ))).trans
        (herr_term 1 (Or.inr rfl) x hx)
    linarith only [h1, h3, hP4_A0]
  have huv_2A0 : |u x| + |v x| ≤ 2 * A0 := (huv_le_M x hx).trans hM_le
  have hderiv_pt : |u1 x| + |v1 x| ≤ 20 * a * ϖj * A0 := by
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [hu1_0, hv1_0, abs_zero, add_zero]; positivity
    · have hdu_x := coldcomp_a_deriv (d := ν) (a := a) (xc := x) (lam := lam - μ) (θ := θ)
        (G := Cf * P ^ (3 - K) * M) (y := u) (g := fun t => -(E t * (u t + f t * v t))) (U := Set.univ)
        hν0 ha0 hx_pos (hx.2.trans hxc_le1) hθ_pos hθ_le1 (by linarith only [hκu_ge2])
        isOpen_univ (subset_univ _) (fun t _ => (hu_d t).differentiableAt)
        (fun t _ => by rw [hdu]; exact (hu1_d t).differentiableAt) (by rw [hdu]; exact hu1_0)
        (fun t ht => hode_u t ht.1)
        (fun t ht => by rw [abs_neg]; exact hG_coeff t ⟨ht.1, ht.2.trans hx.2⟩)
      have hdv_x := coldcomp_a_deriv (d := 1) (a := a) (xc := x) (lam := lam) (θ := θ)
        (G := ν⁻¹ * Cf * P ^ (3 - K) * M) (y := v) (g := fun t => ν⁻¹ * (E t * (u t + f t * v t))) (U := Set.univ)
        one_pos ha0 hx_pos (hx.2.trans hxc_le1) hθ_pos hθ_le1 (by linarith only [hκv_ge2])
        isOpen_univ (subset_univ _) (fun t _ => (hv_d t).differentiableAt)
        (fun t _ => by rw [hdv]; exact (hv1_d t).differentiableAt) (by rw [hdv]; exact hv1_0)
        (fun t ht => hode_v t ht.1)
        (fun t ht => by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
          calc ν⁻¹ * |E t * (u t + f t * v t)| ≤ ν⁻¹ * (Cf * P ^ (3 - K) * M) :=
                mul_le_mul_of_nonneg_left (hG_coeff t ⟨ht.1, ht.2.trans hx.2⟩) (inv_nonneg.mpr hν0.le)
            _ = ν⁻¹ * Cf * P ^ (3 - K) * M := by ring)
      rw [hdu] at hdu_x; rw [hdv] at hdv_x
      have h1u : (lam - μ) / ν * gaussW a ν x ^ (θ - 1) * |u x| ≤ 7 * a * ϖj * A0 := by
        have h1 : (lam - μ) / ν ≤ 3.3 * a := by
          have : (lam - μ) / ν ≤ (22 / 10 * a) / (2 / 3) :=
            div_le_div₀ (by positivity) (by linarith only [hlam_hi, hμ0]) (by norm_num) hν23
          linarith only [this]
        have h2 := hm_pow_varpi ν (Or.inl rfl) x hx
        have h3 : |u x| ≤ 2 * A0 := le_trans (le_add_of_nonneg_right (abs_nonneg _)) huv_2A0
        have h4 : (lam - μ) / ν * gaussW a ν x ^ (θ - 1) * |u x| ≤ 3.3 * a * ϖj * (2 * A0) :=
          mul_le_mul (mul_le_mul h1 h2 (Real.rpow_nonneg (gaussW_pos a ν x).le _) (by positivity))
            h3 (abs_nonneg _) (by positivity)
        have hnn : 0 ≤ a * ϖj * A0 := by positivity
        linarith only [h4, hnn]
      have h1v : lam / 1 * gaussW a 1 x ^ (θ - 1) * |v x| ≤ 5 * a * ϖj * A0 := by
        have h2 := hm_pow_varpi 1 (Or.inr rfl) x hx
        have h3 : |v x| ≤ 2 * A0 := le_trans (le_add_of_nonneg_left (abs_nonneg _)) huv_2A0
        have h4 : lam / 1 * gaussW a 1 x ^ (θ - 1) * |v x| ≤ (22 / 10 * a) * ϖj * (2 * A0) := by
          rw [div_one]
          exact mul_le_mul (mul_le_mul hlam_hi h2 (Real.rpow_nonneg (gaussW_pos a 1 x).le _) (by positivity))
            h3 (abs_nonneg _) (by positivity)
        have hnn : 0 ≤ a * ϖj * A0 := by positivity
        linarith only [h4, hnn]
      have h2u : (1 + (lam - μ) / (lam - μ - θ * a)) * (Cf * P ^ (3 - K) * M) / (ν * gaussW a ν x) ≤ A0 := by
        have h1 : 1 + (lam - μ) / (lam - μ - θ * a) ≤ 1 + 22 / 10 * a / 2 := by
          have hdiv : (lam - μ) / (lam - μ - θ * a) ≤ (22 / 10 * a) / 2 :=
            div_le_div₀ (show 0 ≤ 22 / 10 * a by positivity) (by linarith only [hlam_hi, hμ0]) (by norm_num) hκu_ge2
          linarith only [hdiv]
        have h2 : Cf * P ^ (3 - K) * M ≤ ν⁻¹ * Cf * P ^ (3 - K) * M := by
          have := le_mul_of_one_le_left (show 0 ≤ Cf * P ^ (3 - K) * M by positivity) hν1_ge; linarith only [this]
        have h3 := hm_inv_le ν (Or.inl rfl) x hx
        have h4 : (1 + (lam - μ) / (lam - μ - θ * a)) * (Cf * P ^ (3 - K) * M) / (ν * gaussW a ν x) ≤
            ((1 + 22 / 10 * a / 2) * (ν⁻¹ * Cf * P ^ (3 - K)) * ((Np_val + 1) ^ 2 * P ^ 2) / ν) * M := by
          rw [show (1 + (lam - μ) / (lam - μ - θ * a)) * (Cf * P ^ (3 - K) * M) / (ν * gaussW a ν x) =
              ((1 + (lam - μ) / (lam - μ - θ * a)) * (Cf * P ^ (3 - K) * M) * (gaussW a ν x)⁻¹) / ν by
                rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring]
          rw [show ((1 + 22 / 10 * a / 2) * (ν⁻¹ * Cf * P ^ (3 - K)) * ((Np_val + 1) ^ 2 * P ^ 2) / ν) * M =
              ((1 + 22 / 10 * a / 2) * (ν⁻¹ * Cf * P ^ (3 - K) * M) * ((Np_val + 1) ^ 2 * P ^ 2)) / ν by ring]
          apply div_le_div_of_nonneg_right _ hν0.le
          exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (inv_nonneg.mpr (gaussW_pos a ν x).le) (by positivity)
        have h5 := h4.trans (mul_le_mul_of_nonneg_right hsmall_G hM_nn)
        have hP4 : P ^ (-4 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by norm_num)
        have h6 : (1 / 4) * P ^ (-4 : ℝ) * M ≤ (1 / 4) * M := by nlinarith only [hP4, hM_nn]
        linarith only [h5, h6, hM_le, hA0_nn]
      have h2v : (1 + lam / (lam - θ * a)) * (ν⁻¹ * Cf * P ^ (3 - K) * M) / (1 * gaussW a 1 x) ≤ A0 := by
        have h1 : 1 + lam / (lam - θ * a) ≤ 1 + 22 / 10 * a / 2 := by
          have := div_le_div₀ (show 0 ≤ 22 / 10 * a by positivity) hlam_hi (by norm_num) hκv_ge2
          linarith only [this]
        have h3 := hm_inv_le 1 (Or.inr rfl) x hx
        have h4 : (1 + lam / (lam - θ * a)) * (ν⁻¹ * Cf * P ^ (3 - K) * M) / (1 * gaussW a 1 x) ≤
            ((1 + 22 / 10 * a / 2) * (ν⁻¹ * Cf * P ^ (3 - K)) * ((Np_val + 1) ^ 2 * P ^ 2) / ν) * M := by
          rw [one_mul, div_eq_mul_inv]
          have h4a : (1 + lam / (lam - θ * a)) * (ν⁻¹ * Cf * P ^ (3 - K) * M) * (gaussW a 1 x)⁻¹ ≤
              (1 + 22 / 10 * a / 2) * (ν⁻¹ * Cf * P ^ (3 - K) * M) * ((Np_val + 1) ^ 2 * P ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h3 (inv_nonneg.mpr (gaussW_pos a 1 x).le) (by positivity)
          have h4b : (1 + 22 / 10 * a / 2) * (ν⁻¹ * Cf * P ^ (3 - K) * M) * ((Np_val + 1) ^ 2 * P ^ 2) ≤
              ((1 + 22 / 10 * a / 2) * (ν⁻¹ * Cf * P ^ (3 - K)) * ((Np_val + 1) ^ 2 * P ^ 2) / ν) * M := by
            rw [show ((1 + 22 / 10 * a / 2) * (ν⁻¹ * Cf * P ^ (3 - K)) * ((Np_val + 1) ^ 2 * P ^ 2) / ν) * M =
                ν⁻¹ * ((1 + 22 / 10 * a / 2) * (ν⁻¹ * Cf * P ^ (3 - K) * M) * ((Np_val + 1) ^ 2 * P ^ 2)) by
                  rw [div_eq_mul_inv]; ring]
            exact le_mul_of_one_le_left (by positivity) hν1_ge
          exact h4a.trans h4b
        have h5 := h4.trans (mul_le_mul_of_nonneg_right hsmall_G hM_nn)
        have hP4 : P ^ (-4 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by norm_num)
        have h6 : (1 / 4) * P ^ (-4 : ℝ) * M ≤ (1 / 4) * M := by nlinarith only [hP4, hM_nn]
        linarith only [h5, h6, hM_le, hA0_nn]
      have hA0_le : 2 * A0 ≤ 8 * a * ϖj * A0 := by
        have h1 : 1 ≤ a * ϖj := by nlinarith only [ha5, hϖj_ge1]
        nlinarith only [h1, hA0_nn]
      linarith only [hdu_x, hdv_x, h1u, h1v, h2u, h2v, hA0_le]
  exact ⟨hu_pt, hv_pt, huv_2A0, hderiv_pt⟩


set_option maxHeartbeats 600000 in
/-- Steps 1–4 of `pinned_hot_step`: two-by-two `hotmax` system and flux derivative bound for `u`. -/
private lemma pinned_hot_two_by_two {ν a P μ lam Htarget Kcut Cφ Mu MD : ℝ}
    {E f u u1 u2 v v1 v2 : ℝ → ℝ}
    (hν23 : 2 / 3 ≤ ν) (hν1 : ν < 1) (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hHt : 0 ≤ Htarget)
    (hlam_lo : (9 / 10) * a ≤ lam) (hlam_hi : lam ≤ (22 / 10) * a)
    (hxcut_1 : 1 ≤ cutPoint Kcut P) (ha_P14 : a ≤ P ^ (1 / 4 : ℝ))
    (hEf_pos : ∀ x ≥ 0, 0 < f x ∧ 0 < E x)
    (hEc : ContinuousOn E (Ici 0)) (hfc : ContinuousOn f (Ici 0))
    (hE_global : ∀ x ≥ 0, E x ≤ 6 * P ^ 2)
    (hEf_hot : ∀ x ≥ cutPoint Kcut P, E x * f x ≤ P ^ (-(Htarget + 6)))
    (hu_d : ∀ x, HasDerivAt u (u1 x) x) (hu1_d : ∀ x, HasDerivAt u1 (u2 x) x)
    (hv_d : ∀ x, HasDerivAt v (v1 x) x) (hv1_d : ∀ x, HasDerivAt v1 (v2 x) x)
    (hCφ : ∀ x ≥ 0, |u x| + |v x| + |deriv u x| + |deriv v x| ≤ Cφ * (1 + x))
    (pu : PolyGrowth u) (pv : PolyGrowth v) (pu1 : PolyGrowth u1)
    (pE : PolyGrowth E) (pEf : PolyGrowth (fun x => E x * f x))
    (hode_u_hot : ∀ x ≥ 0, odeOp ν (fun t => a * t) (fun t => lam - μ + E t) u x = -(E x * f x * v x))
    (hode1 : ∀ x ≥ 0, lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + E x * (u x + f x * v x) = 0)
    (hode2 : ∀ x ≥ 0, lam * v x - (v2 x - a * x * v1 x) - ν⁻¹ * E x * (u x + f x * v x) = 0)
    (hMu_eq : Mu = sSup ((fun x => |u x| / (1 + x)) '' Ici (cutPoint Kcut P)))
    (hMD_eq : MD = sSup ((fun x => |u x + v x| / (1 + x)) '' Ici (cutPoint Kcut P)))
    (hMu_nn : 0 ≤ Mu) (hMD_nn : 0 ≤ MD)
    (hu_le_Mu : ∀ x ≥ cutPoint Kcut P, |u x| ≤ Mu * (1 + x))
    (hD_le_MD : ∀ x ≥ cutPoint Kcut P, |u x + v x| ≤ MD * (1 + x)) :
    let xcut := cutPoint Kcut P
    (∀ x ≥ xcut, a * x * |u1 x| ≤ (16 * P ^ 2 * Mu + 2 * P ^ (-(Htarget + 6)) * (MD + Mu)) * (1 + x)) ∧
    (∀ x ≥ 0, odeOp 1 (fun t => a * t) (fun _ => lam) (fun t => u t + v t) x =
      -((ν⁻¹ - 1) * (lam * u x + a * x * u1 x)) + ν⁻¹ * μ * u x) ∧
    (Mu ≤ 2 * |u xcut| + 4 * (4 / a * P ^ (-(Htarget + 6))) * |u xcut + v xcut|) ∧
    (MD ≤ 4 * |u xcut + v xcut| + 4 * (30 * P ^ 2) * |u xcut|) ∧
    (P ^ (-4 : ℝ) ≤ (1 / 10 ^ 8 : ℝ)) := by
  have hν0 : 0 < ν := by linarith only [hν23]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hP0 : 0 < P := by linarith only [hP1]
  have hνi_le : ν⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν23]
  have hdu : deriv u = u1 := funext fun x => (hu_d x).deriv
  have huc : ContinuousOn u (Ici 0) := fun t _ => (hu_d t).continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (Ici 0) := fun t _ => (hv_d t).continuousAt.continuousWithinAt
  set xcut := cutPoint Kcut P
  set Dtilde : ℝ → ℝ := fun x => u x + v x
  set D1 : ℝ → ℝ := fun x => u1 x + v1 x
  set D2 : ℝ → ℝ := fun x => u2 x + v2 x
  have hD_d : ∀ x, HasDerivAt Dtilde (D1 x) x := fun x => (hu_d x).add (hv_d x)
  have hD1_d : ∀ x, HasDerivAt D1 (D2 x) x := fun x => (hu1_d x).add (hv1_d x)
  have hdD : deriv Dtilde = D1 := funext fun x => (hD_d x).deriv
  -- 1. `hotmax` on `u`
  have hMu_sys : Mu ≤ |u xcut| + (4 / a * P ^ (-(Htarget + 6))) * (MD + Mu) := by
    have hhm := hotmax (x₁ := xcut) (d := ν) (k := 1) (a := a) (lam := lam - μ) (Cy := Cφ) (k₀ := 1)
      (G := P ^ (-(Htarget + 6)) * (MD + Mu)) (c := E) (y := u) (g := fun x => -(E x * f x * v x))
      (U := Set.univ) (by linarith only [hxcut_1]) hν0 hν1.le zero_le_one (by linarith only [ha5])
      (by linarith only [hlam_lo, hμ1, ha5]) (fun x hx => (hEf_pos x (by linarith only [hxcut_1, hx])).2.le)
      isOpen_univ (subset_univ _) (fun x _ => (hu_d x).differentiableAt)
      (fun x _ => by rw [hdu]; exact (hu1_d x).differentiableAt)
      (fun x hx => by rw [Real.rpow_one]; have := hCφ x (by linarith only [hxcut_1, hx]); linarith only [this, abs_nonneg (v x), abs_nonneg (deriv u x), abs_nonneg (deriv v x)])
      (fun x hx => hode_u_hot x (by linarith only [hxcut_1, hx]))
      (fun x hx => by
        rw [Real.rpow_one, abs_neg, abs_mul, abs_of_pos (mul_pos (hEf_pos x (by linarith only [hxcut_1, hx])).2 (hEf_pos x (by linarith only [hxcut_1, hx])).1)]
        have hvx : |v x| ≤ (MD + Mu) * (1 + x) := by
          have heq : v x = Dtilde x - u x := by simp [Dtilde]
          rw [heq]; exact (abs_sub _ _).trans (by linarith only [hD_le_MD x hx, hu_le_Mu x hx])
        calc E x * f x * |v x| ≤ P ^ (-(Htarget + 6)) * ((MD + Mu) * (1 + x)) :=
              mul_le_mul (hEf_hot x hx) hvx (abs_nonneg _) (Real.rpow_nonneg hP0.le _)
          _ = P ^ (-(Htarget + 6)) * (MD + Mu) * (1 + x) := by ring)
    rw [hMu_eq]; refine csSup_le (nonempty_Ici.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' : xcut ≤ x := mem_Ici.mp hx
    have h1 := hhm x hx'; rw [Real.rpow_one, Real.rpow_one, mul_comm] at h1
    rw [div_le_iff₀ (by linarith only [hxcut_1, hx'])]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by linarith only [hxcut_1, hx']))
    have h1a : |u xcut| / (1 + xcut) ≤ |u xcut| := div_le_self (abs_nonneg _) (by linarith only [hxcut_1])
    have h1b : 2 * (P ^ (-(Htarget + 6)) * (MD + Mu)) / (lam - μ) ≤
        (4 / a * P ^ (-(Htarget + 6))) * (MD + Mu) := by
      have hlm : a / 2 ≤ lam - μ := by linarith only [hlam_lo, hμ1, ha5]
      calc 2 * (P ^ (-(Htarget + 6)) * (MD + Mu)) / (lam - μ)
          ≤ 2 * (P ^ (-(Htarget + 6)) * (MD + Mu)) / (a / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlm
        _ = (4 / a * P ^ (-(Htarget + 6))) * (MD + Mu) := by field_simp [ha0.ne']; ring
    rw [← hMu_eq]
    exact max_le (h1a.trans (le_add_of_nonneg_right (by positivity)))
      (h1b.trans (le_add_of_nonneg_left (abs_nonneg _)))
  -- 2. Flux derivative bound for `u1` on `x ≥ xcut`
  have hu1_flux : ∀ x ≥ xcut, a * x * |u1 x| ≤
      (16 * P ^ 2 * Mu + 2 * P ^ (-(Htarget + 6)) * (MD + Mu)) * (1 + x) := by
    intro x hx
    have hx1 : 1 ≤ x := hxcut_1.trans hx
    have hflux := flux_tail_of_poly (d := ν) (a := a) (lam := lam - μ) (x := x)
      (y := u) (y1 := u1) (y2 := u2) (g := fun t => -(E t * u t + E t * f t * v t))
      hν0 ha0 (by linarith only [hx1]) (fun t _ => hu_d t) (fun t _ => hu1_d t)
      (fun t ht => by have := hode1 t ht; linarith only [this])
      (((hEc.mul huc).add ((hEc.mul hfc).mul hvc)).neg)
      pu pu1 ((pE.mul pu).add (pEf.mul pv) |>.neg)
    set K2 := (8 * P ^ 2 * Mu + P ^ (-(Htarget + 6)) * (MD + Mu))
    have hbd := flux_deriv_bound (d := ν) (a := a) (κ' := 1) (α := 0) (x := x)
      (K₁ := 0) (K₂ := K2) (y'x := u1 x)
      (g := fun t => (lam - μ) * u t - -(E t * u t + E t * f t * v t))
      hν0 ha0 one_pos (by linarith only [hx1]) (by nlinarith only [ha5, hx1, hν1])
      (((continuousOn_const.mul huc).sub (((hEc.mul huc).add ((hEc.mul hfc).mul hvc)).neg)).mono
        fun t ht => mem_Ici.mpr (by linarith only [hx1, mem_Ici.mp ht]))
      le_rfl (by positivity)
      (fun t ht => by
        rw [zero_mul, zero_add]
        have ht0 : 0 ≤ t := by linarith only [hx1, ht]
        have htcut : xcut ≤ t := hx.trans ht
        have heq : (lam - μ) * u t - -(E t * u t + E t * f t * v t) = (lam - μ + E t) * u t + E t * f t * v t := by ring
        rw [heq]
        have hlam_P2 : lam - μ + E t ≤ 8 * P ^ 2 := by
          have haP2 : (22 / 10) * a ≤ 2 * P ^ 2 := by
            have hP14 : P ^ (1 / 4 : ℝ) ≤ P := by
              calc P ^ (1 / 4 : ℝ) ≤ P ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
                _ = P := Real.rpow_one P
            have haP : a ≤ P := ha_P14.trans hP14
            nlinarith only [haP, hP1e8]
          linarith only [hlam_hi, hμ0, hE_global t ht0, haP2]
        have h1 : |(lam - μ + E t) * u t| ≤ 8 * P ^ 2 * Mu * (1 + t) := by
          rw [abs_mul, abs_of_nonneg (by linarith only [hlam_lo, hμ1, ha5, (hEf_pos t ht0).2])]
          calc (lam - μ + E t) * |u t| ≤ (8 * P ^ 2) * (Mu * (1 + t)) :=
                mul_le_mul hlam_P2 (hu_le_Mu t htcut) (abs_nonneg _) (by positivity)
            _ = 8 * P ^ 2 * Mu * (1 + t) := by ring
        have h2 : |E t * f t * v t| ≤ P ^ (-(Htarget + 6)) * (MD + Mu) * (1 + t) := by
          rw [abs_mul, abs_of_pos (mul_pos (hEf_pos t ht0).2 (hEf_pos t ht0).1)]
          have hvx : |v t| ≤ (MD + Mu) * (1 + t) := by
            have heq' : v t = Dtilde t - u t := by simp [Dtilde]
            rw [heq']; exact (abs_sub _ _).trans (by linarith only [hD_le_MD t htcut, hu_le_Mu t htcut])
          calc E t * f t * |v t| ≤ P ^ (-(Htarget + 6)) * ((MD + Mu) * (1 + t)) :=
                mul_le_mul (hEf_hot t htcut) hvx (abs_nonneg _) (Real.rpow_nonneg hP0.le _)
            _ = P ^ (-(Htarget + 6)) * (MD + Mu) * (1 + t) := by ring
        exact (abs_add_le _ _).trans (by unfold K2; linarith only [h1, h2]))
      hflux
    simp only [zero_mul, zero_div, zero_add] at hbd
    have e : K2 * (2 * (1 + x) * ν / (a * x)) / ν = 2 * K2 * (1 + x) / (a * x) := by
      field_simp [hν0.ne', ha0.ne', (show x ≠ 0 by linarith only [hx1])]
    rw [e] at hbd
    have hmul := mul_le_mul_of_nonneg_left hbd (show 0 ≤ a * x by positivity)
    rw [mul_div_cancel₀ _ (show a * x ≠ 0 by positivity)] at hmul
    unfold K2 at hmul; linarith only [hmul]
  -- 3. `hotmax` on `Dtilde`
  have hode_D : ∀ x ≥ 0, odeOp 1 (fun t => a * t) (fun _ => lam) Dtilde x =
      -((ν⁻¹ - 1) * (lam * u x + a * x * u1 x)) + ν⁻¹ * μ * u x := by
    intro x hx
    have h1 := hode1 x hx; have h2 := hode2 x hx
    have hDt := Dtilde_equation (lam := lam) (μ := μ) (ν := ν) (L := ν⁻¹) (a := a) (x := x)
      (u := u x) (u' := u1 x) (u'' := u2 x) (v := v x) (v' := v1 x) (v'' := v2 x)
      (R := E x * (u x + f x * v x)) (inv_mul_cancel₀ hν0.ne') (by linarith only [h1]) (by linarith only [h2])
    unfold odeOp; rw [hdD]
    have hD2 : deriv D1 x = D2 x := (hD1_d x).deriv
    rw [hD2]; simp only [Dtilde, D1, D2]; linarith only [hDt]
  have hMD_sys : MD ≤ |Dtilde xcut| + (30 * P ^ 2) * Mu + P ^ (-(Htarget + 6)) * MD := by
    set GD := (12 * P ^ 2 * Mu + 2 * P ^ (-(Htarget + 6)) * (MD + Mu))
    have hhm := hotmax (x₁ := xcut) (d := 1) (k := 1) (a := a) (lam := lam) (Cy := Cφ) (k₀ := 1)
      (G := GD) (c := fun _ => 0) (y := Dtilde)
      (g := fun x => -((ν⁻¹ - 1) * (lam * u x + a * x * u1 x)) + ν⁻¹ * μ * u x)
      (U := Set.univ) (by linarith only [hxcut_1]) zero_lt_one le_rfl zero_le_one (by linarith only [ha5])
      (by linarith only [hlam_lo, ha5]) (fun _ _ => le_rfl) isOpen_univ (subset_univ _)
      (fun x _ => (hD_d x).differentiableAt) (fun x _ => by rw [hdD]; exact (hD1_d x).differentiableAt)
      (fun x hx => by
        rw [Real.rpow_one]; have hc := hCφ x (by linarith only [hxcut_1, hx])
        have htri := abs_add_le (u x) (v x)
        linarith only [hc, htri, abs_nonneg (deriv u x), abs_nonneg (deriv v x)])
      (fun x hx => by
        have h := hode_D x (by linarith only [hxcut_1, hx])
        unfold odeOp at h ⊢; simpa only [add_zero] using h)
      (fun x hx => by
        rw [Real.rpow_one]
        have hνm1 : 0 ≤ ν⁻¹ - 1 := by have : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν1.le; linarith only [this]
        have hνm2 : ν⁻¹ - 1 ≤ 1 / 2 := by linarith only [hνi_le]
        have h1 : |(ν⁻¹ - 1) * (lam * u x + a * x * u1 x)| ≤
            (1 / 2) * (lam * Mu + (16 * P ^ 2 * Mu + 2 * P ^ (-(Htarget + 6)) * (MD + Mu))) * (1 + x) := by
          rw [abs_mul, abs_of_nonneg hνm1]
          have htri : |lam * u x + a * x * u1 x| ≤ lam * |u x| + a * x * |u1 x| := by
            calc |lam * u x + a * x * u1 x| ≤ |lam * u x| + |a * x * u1 x| := abs_add_le _ _
              _ = lam * |u x| + a * x * |u1 x| := by
                  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show 0 < lam by linarith only [hlam_lo, ha0]),
                    abs_of_pos ha0, abs_of_nonneg (show 0 ≤ x by linarith only [hxcut_1, hx])]
          have hlam_u := mul_le_mul_of_nonneg_left (hu_le_Mu x hx) (show 0 ≤ lam by linarith only [hlam_lo, ha0])
          have hsum : |lam * u x + a * x * u1 x| ≤
              (lam * Mu + (16 * P ^ 2 * Mu + 2 * P ^ (-(Htarget + 6)) * (MD + Mu))) * (1 + x) := by
            linarith only [htri, hlam_u, hu1_flux x hx]
          have := mul_le_mul hνm2 hsum (abs_nonneg _) (by norm_num)
          linarith only [this]
        have h2 : |ν⁻¹ * μ * u x| ≤ (3 / 2) * Mu * (1 + x) := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_pos hμ0]
          have h3 : ν⁻¹ * μ ≤ 3 / 2 := by nlinarith only [hνi_le, hμ0, hμ1]
          have := mul_le_mul h3 (hu_le_Mu x hx) (abs_nonneg _) (by norm_num)
          linarith only [this]
        have htri : |-((ν⁻¹ - 1) * (lam * u x + a * x * u1 x)) + ν⁻¹ * μ * u x| ≤
            |(ν⁻¹ - 1) * (lam * u x + a * x * u1 x)| + |ν⁻¹ * μ * u x| := by
          simpa only [abs_neg] using abs_add_le (-((ν⁻¹ - 1) * (lam * u x + a * x * u1 x))) (ν⁻¹ * μ * u x)
        have hlam_P2 : (1 / 2) * lam + 3 / 2 ≤ 4 * P ^ 2 := by
          have hP14 : P ^ (1 / 4 : ℝ) ≤ P := by
            calc P ^ (1 / 4 : ℝ) ≤ P ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
              _ = P := Real.rpow_one P
          have haP : a ≤ P := ha_P14.trans hP14
          nlinarith only [hlam_hi, haP, hP1e8]
        have hMu1x : 0 ≤ Mu * (1 + x) := mul_nonneg hMu_nn (by linarith only [hxcut_1, hx])
        have h3 := mul_le_mul_of_nonneg_right hlam_P2 hMu1x
        have hMDu : 0 ≤ P ^ (-(Htarget + 6)) * (MD + Mu) * (1 + x) := by
          have : 0 ≤ 1 + x := by linarith only [hxcut_1, hx]
          positivity
        unfold GD; linarith only [htri, h1, h2, h3, hMDu])
    rw [hMD_eq]; refine csSup_le (nonempty_Ici.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' : xcut ≤ x := mem_Ici.mp hx
    have h1 := hhm x hx'; rw [Real.rpow_one, Real.rpow_one, mul_comm] at h1
    rw [div_le_iff₀ (by linarith only [hxcut_1, hx'])]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by linarith only [hxcut_1, hx']))
    have h1a : |Dtilde xcut| / (1 + xcut) ≤ |Dtilde xcut| := div_le_self (abs_nonneg _) (by linarith only [hxcut_1])
    have h1b : 2 * GD / lam ≤ (30 * P ^ 2) * Mu + P ^ (-(Htarget + 6)) * MD := by
      have hlam4 : 4 ≤ lam := by linarith only [hlam_lo, ha5]
      have h2GD : 2 * GD / lam ≤ (1 / 2) * GD := by
        calc 2 * GD / lam ≤ 2 * GD / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hlam4
          _ = (1 / 2) * GD := by ring
      have hP6 : P ^ (-(Htarget + 6)) ≤ P ^ 2 :=
        (Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hHt])).trans (by nlinarith only [hP1])
      have hnn1 : 0 ≤ P ^ 2 * Mu := by positivity
      have hnn2 := mul_le_mul_of_nonneg_right hP6 hMu_nn
      unfold GD at h2GD; linarith only [h2GD, hnn1, hnn2]
    rw [← hMD_eq]
    exact max_le
      (by have hnn : 0 ≤ (30 * P ^ 2) * Mu + P ^ (-(Htarget + 6)) * MD := by positivity
          linarith only [h1a, hnn])
      (by linarith only [h1b, abs_nonneg (Dtilde xcut)])
  -- 4. Solve two-by-two system
  set ε := 4 / a * P ^ (-(Htarget + 6))
  have hP6_le : P ^ (-(Htarget + 6)) ≤ P ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hHt])
  have hP6_P2 : P ^ (-(Htarget + 6)) * P ^ 2 ≤ P ^ (-4 : ℝ) := by
    rw [show P ^ 2 = P ^ (2 : ℝ) by norm_cast]
    calc P ^ (-(Htarget + 6)) * P ^ (2 : ℝ) ≤ P ^ (-6 : ℝ) * P ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_right hP6_le (Real.rpow_nonneg hP0.le _)
      _ = P ^ (-4 : ℝ) := by rw [← Real.rpow_add hP0]; norm_num
  have hP4_small : P ^ (-4 : ℝ) ≤ (1 / 10 ^ 8 : ℝ) := by
    rw [show (-4 : ℝ) = -(4 : ℕ) by norm_num, Real.rpow_neg hP0.le, Real.rpow_natCast,
      inv_le_comm₀ (pow_pos hP0 4) (by norm_num)]
    have hP14 : P ≤ P ^ 4 := by simpa only [pow_one] using pow_le_pow_right₀ hP1 (show 1 ≤ 4 by omega)
    linarith only [hP1e8, hP14]
  have hδ_half : P ^ (-(Htarget + 6)) ≤ 1 / 2 := by
    have := hP6_le.trans (Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num : (-6 : ℝ) ≤ -4))
    linarith only [this, hP4_small]
  have hεK_half : ε * (2 * (30 * P ^ 2) + 1) ≤ 1 / 2 := by
    have h4a : 4 / a ≤ 1 := by rw [div_le_one ha0]; linarith only [ha5]
    have h1 : ε ≤ P ^ (-(Htarget + 6)) := by
      unfold ε; exact mul_le_of_le_one_left (Real.rpow_nonneg hP0.le _) h4a
    have h2 : 2 * (30 * P ^ 2) + 1 ≤ 61 * P ^ 2 := by nlinarith only [hP1]
    calc ε * (2 * (30 * P ^ 2) + 1) ≤ P ^ (-(Htarget + 6)) * (61 * P ^ 2) :=
          mul_le_mul h1 h2 (by positivity) (Real.rpow_nonneg hP0.le _)
      _ = 61 * (P ^ (-(Htarget + 6)) * P ^ 2) := by ring
      _ ≤ 61 * P ^ (-4 : ℝ) := mul_le_mul_of_nonneg_left hP6_P2 (by norm_num)
      _ ≤ 1 / 2 := by linarith only [hP4_small]
  have h8εK : 8 * ε * (30 * P ^ 2) ≤ 2 := by
    have h1 : 8 * ε * (30 * P ^ 2) ≤ 4 * (ε * (2 * (30 * P ^ 2) + 1)) := by
      have : 0 ≤ ε := by positivity
      nlinarith only [this, sq_nonneg P]
    linarith only [h1, hεK_half]
  obtain ⟨hMu_sol, hMD_sol⟩ := pinned_hot_system hMu_nn hMD_nn (by positivity) (by positivity)
    (abs_nonneg _) hδ_half hεK_half h8εK hMu_sys hMD_sys
  exact ⟨hu1_flux, hode_D, hMu_sol, hMD_sol, hP4_small⟩

set_option maxHeartbeats 600000 in
/-- Step 5 of `pinned_hot_step`: `strip_decay` on `η ∈ [Zcut/2, 3 Zcut/2]` yielding
`|u xcut| ≤ P ^ (-(Htarget + 6)) * A0`. -/
private lemma pinned_hot_strip_decay {ν a P μ lam ch Cf cf ηh Htarget Kcut A0 Mu MD : ℝ}
    {E f u u1 u2 v : ℝ → ℝ}
    (hν23 : 2 / 3 ≤ ν) (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P)
    (hμ1 : μ ≤ 1) (hch : 0 < ch) (hCf : 0 < Cf) (hcf : 0 < cf) (hHt : 0 ≤ Htarget)
    (hKcut_cf : 2 * (Htarget + 12) / cf + 2 ≤ Kcut)
    (hKcut_ch : 4 * (Htarget + 12) / √ch + 2 ≤ Kcut)
    (hKcut10 : 10 ≤ Kcut)
    (hlam_lo : (9 / 10) * a ≤ lam)
    (hlogP10 : 10 ≤ Real.log P) (hηh_logP : |ηh| ≤ Real.log P)
    (hxcut32_2 : cutPoint (3 / 2 * Kcut) P ≤ 2)
    (h3a_ch : 3 * a / P ≤ √ch)
    (h6Cf_P14 : 12 * ν⁻¹ * Cf * Real.exp (cf * |ηh|) * (ch⁻¹ + 1) ≤ P ^ (1 / 4 : ℝ))
    (hEf_pos : ∀ x ≥ 0, 0 < f x ∧ 0 < E x)
    (hE_global : ∀ x ≥ 0, E x ≤ 6 * P ^ 2)
    (hH3a : ∀ x ≥ 0, ηh ≤ etaCoord P x → x ≤ 2 →
      ch ≤ E x / (ν * P ^ 2) * (1 - f x) ∧ f x ≤ Cf * Real.exp (-(cf * (etaCoord P x - ηh))))
    (hu_d : ∀ x, HasDerivAt u (u1 x) x) (hu1_d : ∀ x, HasDerivAt u1 (u2 x) x)
    (hode1 : ∀ x ≥ 0, lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + E x * (u x + f x * v x) = 0)
    (hA0_nn : 0 ≤ A0)
    (hA0_strip : ∀ x ∈ Icc (cutPoint (Kcut / 2) P) (cutPoint Kcut P), |u x| + |v x| ≤ A0)
    (hMu_nn : 0 ≤ Mu) (hMD_nn : 0 ≤ MD)
    (hu_le_Mu : ∀ x ≥ cutPoint Kcut P, |u x| ≤ Mu * (1 + x))
    (hD_le_MD : ∀ x ≥ cutPoint Kcut P, |u x + v x| ≤ MD * (1 + x))
    (hMu_sol : Mu ≤ 2 * |u (cutPoint Kcut P)| + 4 * (4 / a * P ^ (-(Htarget + 6))) * |u (cutPoint Kcut P) + v (cutPoint Kcut P)|)
    (hMD_sol : MD ≤ 4 * |u (cutPoint Kcut P) + v (cutPoint Kcut P)| + 4 * (30 * P ^ 2) * |u (cutPoint Kcut P)|)
    (hP4_small : P ^ (-4 : ℝ) ≤ (1 / 10 ^ 8 : ℝ)) :
    |u (cutPoint Kcut P)| ≤ P ^ (-(Htarget + 6)) * A0 := by
  have hν0 : 0 < ν := by linarith only [hν23]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hP0 : 0 < P := by linarith only [hP1]
  have hlogP0 : 0 < Real.log P := by linarith only [hlogP10]
  set xcut := cutPoint Kcut P
  set Dtilde : ℝ → ℝ := fun x => u x + v x
  set ε := 4 / a * P ^ (-(Htarget + 6))
  -- 5. `strip_decay` on `η ∈ [Zcut / 2, 3 Zcut / 2]`
  set Zcut := Kcut * Real.log P
  set X : ℝ → ℝ := fun η => 1 + (η - innerC0) / P
  set U : ℝ → ℝ := fun η => u (X η)
  have hX_d : ∀ η, HasDerivAt X P⁻¹ η := fun η => by
    unfold X; convert ((hasDerivAt_id' η).sub_const innerC0 |>.div_const P).const_add 1 using 1; ring
  have hU_d : ∀ η, HasDerivAt U (u1 (X η) / P) η := fun η =>
    ((hu_d (X η)).comp η (hX_d η)).congr_deriv (by rw [div_eq_mul_inv])
  have hU1_d : ∀ η, HasDerivAt (fun t => u1 (X t) / P) (u2 (X η) / P ^ 2) η := fun η =>
    (((hu1_d (X η)).comp η (hX_d η)).div_const P).congr_deriv (by rw [div_eq_mul_inv, div_eq_mul_inv, sq, mul_inv]; ring)
  have hdU : deriv U = fun η => u1 (X η) / P := funext fun η => (hU_d η).deriv
  have hX_eta : ∀ η, etaCoord P (X η) = η := fun η => by unfold etaCoord X; field_simp [hP0.ne']; ring
  have hX_Zcut : X Zcut = xcut := by unfold X xcut Zcut cutPoint; rfl
  have hX_mem : ∀ η ∈ Icc (Zcut / 2) (3 / 2 * Zcut),
      cutPoint (Kcut / 2) P ≤ X η ∧ X η ≤ 2 ∧ 0 ≤ X η ∧ ηh ≤ etaCoord P (X η) := by
    intro η hη
    have h1 : cutPoint (Kcut / 2) P ≤ X η := by
      unfold X cutPoint; have hZ : Kcut / 2 * Real.log P = Zcut / 2 := by unfold Zcut; ring
      rw [hZ]; linarith only [div_le_div_of_nonneg_right (show Zcut / 2 - innerC0 ≤ η - innerC0 by linarith only [hη.1]) hP0.le]
    have h2 : X η ≤ 2 := by
      have h2a : X η ≤ cutPoint (3 / 2 * Kcut) P := by
        unfold X cutPoint; have hZ : 3 / 2 * Kcut * Real.log P = 3 / 2 * Zcut := by unfold Zcut; ring
        rw [hZ]; linarith only [div_le_div_of_nonneg_right (show η - innerC0 ≤ 3 / 2 * Zcut - innerC0 by linarith only [hη.2]) hP0.le]
      exact h2a.trans hxcut32_2
    have h3 : 0 ≤ X η := by
      have h0 : 0 ≤ cutPoint (Kcut / 2) P := by
        unfold cutPoint; have hc := innerC0_bounds
        have hpos : 0 ≤ Kcut / 2 * Real.log P - innerC0 := by nlinarith only [hKcut10, hlogP10, hc.2]
        linarith only [div_nonneg hpos hP0.le]
      linarith only [h0, h1]
    have h4 : ηh ≤ etaCoord P (X η) := by
      rw [hX_eta]
      have : Real.log P ≤ Zcut / 2 := by unfold Zcut; nlinarith only [hKcut10, hlogP0]
      linarith only [(abs_le.mp hηh_logP).2, this, hη.1]
    exact ⟨h1, h2, h3, h4⟩
  have hD_xcut_le : |Dtilde xcut| ≤ A0 := by
    have h1 := hA0_strip xcut ⟨cutPoint_mono hP1 (by linarith only [hKcut10]), le_rfl⟩
    exact (abs_add_le _ _).trans h1
  have hdecay := strip_decay (η₀ := Zcut) (ℓ := Zcut / 2) (c₁ := ch)
    (M := A0 + 3 * Mu) (G := (6 * ν⁻¹ * Cf * Real.exp (cf * |ηh|) * Real.exp (-(cf * (Zcut / 2)))) * (A0 + 3 * MD))
    (b := fun η => a * X η / (ν * P))
    (c := fun η => E (X η) / (ν * P ^ 2) * (1 - f (X η)) + (lam - μ) / (ν * P ^ 2))
    (y := U) (Gf := fun η => E (X η) / (ν * P ^ 2) * f (X η) * Dtilde (X η)) (U := Set.univ)
    (by unfold Zcut; positivity) hch isOpen_univ (subset_univ _)
    (fun η _ => (hU_d η).differentiableAt) (fun η _ => by rw [hdU]; exact (hU1_d η).differentiableAt)
    (fun η hη => by
      have hmem := hX_mem η ⟨by linarith only [hη.1], by linarith only [hη.2]⟩
      rw [hdU, (hU1_d η).deriv]
      have h1 := hode1 (X η) hmem.2.2.1
      have h2 : u2 (X η) = ν⁻¹ * (a * X η * u1 (X η) + (lam - μ) * u (X η) +
          E (X η) * (1 - f (X η)) * u (X η) + E (X η) * f (X η) * Dtilde (X η)) := by
        have : ν * u2 (X η) = a * X η * u1 (X η) + (lam - μ) * u (X η) +
            E (X η) * (1 - f (X η)) * u (X η) + E (X η) * f (X η) * Dtilde (X η) := by
          simp only [Dtilde]; linarith only [h1]
        rw [← this]; field_simp [hν0.ne']
      rw [h2]; simp only [U]; field_simp [hν0.ne', hP0.ne']; ring)
    (fun η hη => by
      have hmem := hX_mem η ⟨by linarith only [hη.1], by linarith only [hη.2]⟩
      have h3a := (hH3a (X η) hmem.2.2.1 hmem.2.2.2 hmem.2.1).1
      have hlm : 0 ≤ (lam - μ) / (ν * P ^ 2) := div_nonneg (by linarith only [hlam_lo, hμ1, ha5]) (by positivity)
      linarith only [h3a, hlm])
    (fun η hη => by
      have hmem := hX_mem η ⟨by linarith only [hη.1], by linarith only [hη.2]⟩
      have hX0 : 0 ≤ X η := hmem.2.2.1
      rw [abs_of_nonneg (by positivity)]
      calc a * X η / (ν * P) ≤ a * 2 / (2 / 3 * P) :=
            div_le_div₀ (by positivity) (by nlinarith only [ha0, hmem.2.1]) (by positivity) (by nlinarith only [hν23, hP0])
        _ = 3 * a / P := by field_simp [hP0.ne']
        _ ≤ √ch := h3a_ch)
    (fun η hη => by
      have hmem := hX_mem η ⟨by linarith only [hη.1], by linarith only [hη.2]⟩
      simp only [U]
      by_cases hx : X η ≤ xcut
      · have h1 := le_trans (le_add_of_nonneg_right (abs_nonneg (v (X η)))) (hA0_strip (X η) ⟨hmem.1, hx⟩)
        linarith only [h1, hMu_nn]
      · push Not at hx
        have h1 := hu_le_Mu (X η) hx.le
        have h2 : Mu * (1 + X η) ≤ 3 * Mu := by nlinarith only [hMu_nn, hmem.2.1]
        linarith only [h1, h2, hA0_nn])
    (fun η hη => by
      have hmem := hX_mem η ⟨by linarith only [hη.1], by linarith only [hη.2]⟩
      have h3a := (hH3a (X η) hmem.2.2.1 hmem.2.2.2 hmem.2.1).2
      rw [hX_eta] at h3a
      have hE6 := hE_global (X η) hmem.2.2.1
      have hq_le : E (X η) / (ν * P ^ 2) ≤ 6 * ν⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have e : 6 * ν⁻¹ * (ν * P ^ 2) = 6 * P ^ 2 := by field_simp [hν0.ne']
        linarith only [hE6, e]
      have hf_le : f (X η) ≤ Cf * Real.exp (cf * |ηh|) * Real.exp (-(cf * (Zcut / 2))) := by
        calc f (X η) ≤ Cf * Real.exp (-(cf * (η - ηh))) := h3a
          _ ≤ Cf * Real.exp (cf * |ηh| + -(cf * (Zcut / 2))) := by
              apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hCf.le
              have h1 := mul_le_mul_of_nonneg_left (show Zcut / 2 ≤ η by linarith only [hη.1]) hcf.le
              have h2 := mul_le_mul_of_nonneg_left (le_abs_self ηh) hcf.le
              linarith only [h1, h2]
          _ = Cf * Real.exp (cf * |ηh|) * Real.exp (-(cf * (Zcut / 2))) := by rw [Real.exp_add]; ring
      have hD_le : |Dtilde (X η)| ≤ A0 + 3 * MD := by
        by_cases hx : X η ≤ xcut
        · have h1 := (abs_add_le _ _).trans (hA0_strip (X η) ⟨hmem.1, hx⟩)
          linarith only [h1, hMD_nn]
        · push Not at hx
          have h1 := hD_le_MD (X η) hx.le
          have h2 : MD * (1 + X η) ≤ 3 * MD := by nlinarith only [hMD_nn, hmem.2.1]
          linarith only [h1, h2, hA0_nn]
      rw [abs_mul, abs_mul, abs_of_pos (div_pos (hEf_pos (X η) hmem.2.2.1).2 (by positivity)),
        abs_of_pos (hEf_pos (X η) hmem.2.2.1).1]
      calc E (X η) / (ν * P ^ 2) * f (X η) * |Dtilde (X η)|
          ≤ (6 * ν⁻¹ * (Cf * Real.exp (cf * |ηh|) * Real.exp (-(cf * (Zcut / 2))))) * (A0 + 3 * MD) :=
            mul_le_mul (mul_le_mul hq_le hf_le (hEf_pos (X η) hmem.2.2.1).1.le (by positivity))
              hD_le (abs_nonneg _) (by positivity)
        _ = 6 * ν⁻¹ * Cf * Real.exp (cf * |ηh|) * Real.exp (-(cf * (Zcut / 2))) * (A0 + 3 * MD) := by ring)
  simp only [U, hX_Zcut] at hdecay
  have hdec_exp1 : 2 * Real.exp (-(√ch * (Zcut / 2) / 2)) ≤ (1 / 2) * P ^ (-(Htarget + 10)) := by
    have h1 : (Htarget + 12) * Real.log P ≤ √ch * (Zcut / 2) / 2 := by
      unfold Zcut
      have h1a : Htarget + 12 ≤ √ch * Kcut / 4 := by
        have hs : 0 < √ch := Real.sqrt_pos.mpr hch
        have hm := mul_le_mul_of_nonneg_left hKcut_ch hs.le
        have e : √ch * (4 * (Htarget + 12) / √ch + 2) = 4 * (Htarget + 12) + 2 * √ch := by field_simp [hs.ne']
        linarith only [hm, e, hs]
      have hm := mul_le_mul_of_nonneg_right h1a hlogP0.le; linarith only [hm]
    have h2 : Real.exp (-(√ch * (Zcut / 2) / 2)) ≤ P ^ (-(Htarget + 12)) := by
      rw [Real.rpow_def_of_pos hP0, Real.exp_le_exp]; linarith only [h1]
    have h3 : 2 * P ^ (-(Htarget + 12)) ≤ (1 / 2) * P ^ (-(Htarget + 10)) := by
      rw [show -(Htarget + 12) = -(Htarget + 10) + (-2) by ring, Real.rpow_add hP0]
      have hP2 : P ^ (-2 : ℝ) ≤ 1 / 4 := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hP0.le, Real.rpow_natCast,
          inv_le_comm₀ (pow_pos hP0 2) (by norm_num)]
        nlinarith only [hP1e8]
      have hpos := Real.rpow_pos_of_pos hP0 (-(Htarget + 10))
      nlinarith only [hP2, hpos]
    linarith only [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 by norm_num), h3]
  have hdec_exp2 : 6 * ν⁻¹ * Cf * Real.exp (cf * |ηh|) * Real.exp (-(cf * (Zcut / 2))) / ch ≤
      (1 / 2) * P ^ (-(Htarget + 10)) := by
    have h1 : (Htarget + 12) * Real.log P ≤ cf * (Zcut / 2) := by
      unfold Zcut
      have h1a : Htarget + 12 ≤ cf * Kcut / 2 := by
        have hm := mul_le_mul_of_nonneg_left hKcut_cf hcf.le
        have e : cf * (2 * (Htarget + 12) / cf + 2) = 2 * (Htarget + 12) + 2 * cf := by field_simp [hcf.ne']
        linarith only [hm, e, hcf]
      have hm := mul_le_mul_of_nonneg_right h1a hlogP0.le; linarith only [hm]
    have h2 : Real.exp (-(cf * (Zcut / 2))) ≤ P ^ (-(Htarget + 12)) := by
      rw [Real.rpow_def_of_pos hP0, Real.exp_le_exp]; linarith only [h1]
    have h3 : 6 * ν⁻¹ * Cf * Real.exp (cf * |ηh|) / ch ≤ (1 / 2) * P ^ (2 : ℝ) := by
      have h3a : 6 * ν⁻¹ * Cf * Real.exp (cf * |ηh|) / ch ≤
          (1 / 2) * (12 * ν⁻¹ * Cf * Real.exp (cf * |ηh|) * (ch⁻¹ + 1)) := by
        rw [div_eq_mul_inv]
        have hnn : 0 ≤ 6 * ν⁻¹ * Cf * Real.exp (cf * |ηh|) := by positivity
        nlinarith only [hnn, inv_pos.mpr hch]
      have h3b : P ^ (1 / 4 : ℝ) ≤ P ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
      linarith only [h3a, h6Cf_P14, h3b]
    calc 6 * ν⁻¹ * Cf * Real.exp (cf * |ηh|) * Real.exp (-(cf * (Zcut / 2))) / ch
        = (6 * ν⁻¹ * Cf * Real.exp (cf * |ηh|) / ch) * Real.exp (-(cf * (Zcut / 2))) := by ring
      _ ≤ ((1 / 2) * P ^ (2 : ℝ)) * P ^ (-(Htarget + 12)) :=
          mul_le_mul h3 h2 (Real.exp_pos _).le (by positivity)
      _ = (1 / 2) * (P ^ (2 : ℝ) * P ^ (-(Htarget + 12))) := by ring
      _ = (1 / 2) * P ^ (-(Htarget + 10)) := by rw [← Real.rpow_add hP0]; congr 2; ring
  have huxcut : |u xcut| ≤ P ^ (-(Htarget + 6)) * A0 := by
    have h1 : |u xcut| ≤ P ^ (-(Htarget + 10)) * (A0 + 3 * Mu + 3 * MD) := by
      have h1a := mul_le_mul_of_nonneg_right hdec_exp1 (show 0 ≤ A0 + 3 * Mu by positivity)
      have h1b := mul_le_mul_of_nonneg_right hdec_exp2 (show 0 ≤ A0 + 3 * MD by positivity)
      have heq : 6 * ν⁻¹ * Cf * Real.exp (cf * |ηh|) * Real.exp (-(cf * (Zcut / 2))) * (A0 + 3 * MD) / ch =
          (6 * ν⁻¹ * Cf * Real.exp (cf * |ηh|) * Real.exp (-(cf * (Zcut / 2))) / ch) * (A0 + 3 * MD) := by ring
      rw [heq] at hdecay
      have hnn : 0 ≤ P ^ (-(Htarget + 10)) := Real.rpow_nonneg hP0.le _
      nlinarith only [hdecay, h1a, h1b, hnn, hMu_nn, hMD_nn]
    have hε1 : 4 * ε ≤ 1 := by
      have : 4 * ε ≤ 4 * P ^ (-4 : ℝ) := by
        unfold ε
        have h4a : 4 / a ≤ 1 := by rw [div_le_one ha0]; linarith only [ha5]
        have h1' : P ^ (-(Htarget + 6)) ≤ P ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hHt])
        have h2' := mul_le_mul h4a h1' (Real.rpow_nonneg hP0.le _) zero_le_one
        linarith only [h2']
      linarith only [this, hP4_small]
    have hMu_A : Mu ≤ 2 * |u xcut| + A0 := by
      have h1' : 4 * ε * |Dtilde xcut| ≤ A0 :=
        (mul_le_of_le_one_left (abs_nonneg _) hε1).trans hD_xcut_le
      linarith only [hMu_sol, h1']
    have hMD_A : MD ≤ 4 * A0 + 120 * P ^ 2 * |u xcut| := by linarith only [hMD_sol, hD_xcut_le]
    have h2 : |u xcut| ≤ 16 * P ^ (-(Htarget + 10)) * A0 + (1 / 2) * |u xcut| := by
      have hcomb : A0 + 3 * Mu + 3 * MD ≤ 16 * A0 + 366 * P ^ 2 * |u xcut| := by
        have : 6 * |u xcut| ≤ 6 * P ^ 2 * |u xcut| := by
          have : 1 ≤ P ^ 2 := by nlinarith only [hP1]
          nlinarith only [this, abs_nonneg (u xcut)]
        linarith only [hMu_A, hMD_A, this]
      have h3 := h1.trans (mul_le_mul_of_nonneg_left hcomb (Real.rpow_nonneg hP0.le _))
      have h4 : P ^ (-(Htarget + 10)) * (366 * P ^ 2) ≤ 1 / 2 := by
        calc P ^ (-(Htarget + 10)) * (366 * P ^ 2)
            = 366 * (P ^ (-(Htarget + 10)) * P ^ (2 : ℝ)) := by norm_cast; ring
          _ = 366 * P ^ (-(Htarget + 8)) := by rw [← Real.rpow_add hP0]; congr 2; ring
          _ ≤ 366 * P ^ (-4 : ℝ) := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hHt])) (by norm_num)
          _ ≤ 1 / 2 := by linarith only [hP4_small]
      have h5 := mul_le_mul_of_nonneg_right h4 (abs_nonneg (u xcut))
      linarith only [h3, h5]
    have h3 := half_absorb (abs_nonneg (u xcut)) le_rfl h2
    have h4 : 32 * P ^ (-(Htarget + 10)) ≤ P ^ (-(Htarget + 6)) := by
      rw [show -(Htarget + 10) = -(Htarget + 6) + (-4) by ring, Real.rpow_add hP0]
      have hpos := Real.rpow_pos_of_pos hP0 (-(Htarget + 6))
      nlinarith only [hP4_small, hpos]
    exact h3.trans (by have := mul_le_mul_of_nonneg_right h4 hA0_nn; linarith only [this])
  exact huxcut

set_option maxHeartbeats 600000 in
/-- Step 2 of `uc8:pinned`: hot-side two-by-two maximum principle + `strip_decay` on `[Zcut/2, 3 Zcut/2]`
at ANY cut `Kcut` with `Kstar ≤ Kcut ≤ K`. -/
lemma pinned_hot_step {ν a P μ lam ch Cf cf ηh Htarget Kcut A0 Cφ : ℝ}
    {E f u u1 u2 v v1 v2 : ℝ → ℝ}
    (hν23 : 2 / 3 ≤ ν) (hν1 : ν < 1) (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hch : 0 < ch) (hCf : 0 < Cf) (hcf : 0 < cf) (hHt : 0 ≤ Htarget)
    (hKcut_cf : 2 * (Htarget + 12) / cf + 2 ≤ Kcut)
    (hKcut_ch : 4 * (Htarget + 12) / √ch + 2 ≤ Kcut)
    (hKcut10 : 10 ≤ Kcut)
    (hlam_lo : (9 / 10) * a ≤ lam) (hlam_hi : lam ≤ (22 / 10) * a)
    (hlogP10 : 10 ≤ Real.log P) (hηh_logP : |ηh| ≤ Real.log P)
    (hxcut_1 : 1 ≤ cutPoint Kcut P) (hxcut32_2 : cutPoint (3 / 2 * Kcut) P ≤ 2)
    (h3a_ch : 3 * a / P ≤ √ch)
    (h6Cf_P14 : 12 * ν⁻¹ * Cf * Real.exp (cf * |ηh|) * (ch⁻¹ + 1) ≤ P ^ (1 / 4 : ℝ))
    (ha_P14 : a ≤ P ^ (1 / 4 : ℝ))
    (hEf_pos : ∀ x ≥ 0, 0 < f x ∧ 0 < E x)
    (hEc : ContinuousOn E (Ici 0)) (hfc : ContinuousOn f (Ici 0))
    (hE_global : ∀ x ≥ 0, E x ≤ 6 * P ^ 2)
    (hEf_hot : ∀ x ≥ cutPoint Kcut P, E x * f x ≤ P ^ (-(Htarget + 6)))
    (hH3a : ∀ x ≥ 0, ηh ≤ etaCoord P x → x ≤ 2 →
      ch ≤ E x / (ν * P ^ 2) * (1 - f x) ∧ f x ≤ Cf * Real.exp (-(cf * (etaCoord P x - ηh))))
    (hu_d : ∀ x, HasDerivAt u (u1 x) x) (hu1_d : ∀ x, HasDerivAt u1 (u2 x) x)
    (hv_d : ∀ x, HasDerivAt v (v1 x) x) (hv1_d : ∀ x, HasDerivAt v1 (v2 x) x)
    (hCφ : ∀ x ≥ 0, |u x| + |v x| + |deriv u x| + |deriv v x| ≤ Cφ * (1 + x))
    (pu : PolyGrowth u) (pv : PolyGrowth v) (pu1 : PolyGrowth u1) (pv1 : PolyGrowth v1)
    (pE : PolyGrowth E) (pEf : PolyGrowth (fun x => E x * f x))
    (hode_u_hot : ∀ x ≥ 0, odeOp ν (fun t => a * t) (fun t => lam - μ + E t) u x = -(E x * f x * v x))
    (hode1 : ∀ x ≥ 0, lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + E x * (u x + f x * v x) = 0)
    (hode2 : ∀ x ≥ 0, lam * v x - (v2 x - a * x * v1 x) - ν⁻¹ * E x * (u x + f x * v x) = 0)
    (hA0_nn : 0 ≤ A0)
    (hA0_strip : ∀ x ∈ Icc (cutPoint (Kcut / 2) P) (cutPoint Kcut P), |u x| + |v x| ≤ A0) :
    let xcut := cutPoint Kcut P
    (|u xcut| ≤ P ^ (-(Htarget + 6)) * A0) ∧
    (∀ x ≥ xcut, |u x| ≤ P ^ (-(Htarget + 5)) * A0 * (1 + x)) ∧
    (∀ x ≥ xcut, |x * u1 x| ≤ P ^ (-(Htarget + 2)) * A0 * (1 + x)) ∧
    (∀ x ≥ xcut, |u x + v x| ≤ (4 * |u xcut + v xcut| + P ^ (-(Htarget + 3)) * A0) * (1 + x)) ∧
    (∀ x ≥ xcut, |v1 x| ≤ 50 * A0 * (1 + x)) := by
  have hν0 : 0 < ν := by linarith only [hν23]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hP0 : 0 < P := by linarith only [hP1]
  have hlogP0 : 0 < Real.log P := by linarith only [hlogP10]
  have hνi_le : ν⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν23]
  have hdu : deriv u = u1 := funext fun x => (hu_d x).deriv
  have hdv : deriv v = v1 := funext fun x => (hv_d x).deriv
  have huc : ContinuousOn u (Ici 0) := fun t _ => (hu_d t).continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (Ici 0) := fun t _ => (hv_d t).continuousAt.continuousWithinAt
  set xcut := cutPoint Kcut P
  set Dtilde : ℝ → ℝ := fun x => u x + v x
  set D1 : ℝ → ℝ := fun x => u1 x + v1 x
  set D2 : ℝ → ℝ := fun x => u2 x + v2 x
  have hD_d : ∀ x, HasDerivAt Dtilde (D1 x) x := fun x => (hu_d x).add (hv_d x)
  have hD1_d : ∀ x, HasDerivAt D1 (D2 x) x := fun x => (hu1_d x).add (hv1_d x)
  have hdD : deriv Dtilde = D1 := funext fun x => (hD_d x).deriv
  set Mu : ℝ := sSup ((fun x => |u x| / (1 + x)) '' Ici xcut)
  set MD : ℝ := sSup ((fun x => |Dtilde x| / (1 + x)) '' Ici xcut)
  have hMu_bdd : BddAbove ((fun x => |u x| / (1 + x)) '' Ici xcut) := by
    refine ⟨Cφ, ?_⟩; rintro _ ⟨x, hx, rfl⟩
    have hx0 : 0 ≤ x := by linarith only [hxcut_1, mem_Ici.mp hx]
    rw [div_le_iff₀ (by linarith only [hx0])]
    have := hCφ x hx0; linarith only [this, abs_nonneg (v x), abs_nonneg (deriv u x), abs_nonneg (deriv v x)]
  have hMD_bdd : BddAbove ((fun x => |Dtilde x| / (1 + x)) '' Ici xcut) := by
    refine ⟨Cφ, ?_⟩; rintro _ ⟨x, hx, rfl⟩
    have hx0 : 0 ≤ x := by linarith only [hxcut_1, mem_Ici.mp hx]
    rw [div_le_iff₀ (by linarith only [hx0])]
    have := hCφ x hx0; have htri := abs_add_le (u x) (v x)
    linarith only [this, htri, abs_nonneg (deriv u x), abs_nonneg (deriv v x)]
  have hMu_nn : 0 ≤ Mu := Real.sSup_nonneg fun _ ⟨x, hx, h⟩ =>
    h ▸ div_nonneg (abs_nonneg _) (by linarith only [hxcut_1, mem_Ici.mp hx])
  have hMD_nn : 0 ≤ MD := Real.sSup_nonneg fun _ ⟨x, hx, h⟩ =>
    h ▸ div_nonneg (abs_nonneg _) (by linarith only [hxcut_1, mem_Ici.mp hx])
  have hu_le_Mu : ∀ x ≥ xcut, |u x| ≤ Mu * (1 + x) := fun x hx =>
    (div_le_iff₀ (by linarith only [hxcut_1, hx])).mp (le_csSup hMu_bdd ⟨x, hx, rfl⟩)
  have hD_le_MD : ∀ x ≥ xcut, |Dtilde x| ≤ MD * (1 + x) := fun x hx =>
    (div_le_iff₀ (by linarith only [hxcut_1, hx])).mp (le_csSup hMD_bdd ⟨x, hx, rfl⟩)
  set ε := 4 / a * P ^ (-(Htarget + 6))
  obtain ⟨hu1_flux, hode_D, hMu_sol, hMD_sol, hP4_small⟩ := pinned_hot_two_by_two
    hν23 hν1 ha5 hP1e8 hμ0 hμ1 hHt hlam_lo hlam_hi hxcut_1 ha_P14 hEf_pos hEc hfc hE_global hEf_hot
    hu_d hu1_d hv_d hv1_d hCφ pu pv pu1 pE pEf hode_u_hot hode1 hode2 rfl rfl hMu_nn hMD_nn hu_le_Mu hD_le_MD
  have hD_xcut_le : |Dtilde xcut| ≤ A0 := by
    have h1 := hA0_strip xcut ⟨cutPoint_mono hP1 (by linarith only [hKcut10]), le_rfl⟩
    exact (abs_add_le _ _).trans h1
  have huxcut : |u xcut| ≤ P ^ (-(Htarget + 6)) * A0 := pinned_hot_strip_decay
    hν23 ha5 hP1e8 hμ1 hch hCf hcf hHt hKcut_cf hKcut_ch hKcut10 hlam_lo hlogP10 hηh_logP hxcut32_2
    h3a_ch h6Cf_P14 hEf_pos hE_global hH3a hu_d hu1_d hode1 hA0_nn hA0_strip hMu_nn hMD_nn
    hu_le_Mu hD_le_MD hMu_sol hMD_sol hP4_small
  -- 6. Final bounds on `Mu`, `MD`, `u`, `x u1`, `Dtilde`, `v1`
  have hMu_fin : Mu ≤ P ^ (-(Htarget + 5)) * A0 := by
    have h4ε : 4 * ε ≤ P ^ (-(Htarget + 6)) := by
      unfold ε
      have h16 : 16 / a ≤ 1 := by rw [div_le_one ha0]; linarith only [ha5]
      have h1 := mul_le_of_le_one_left (Real.rpow_nonneg hP0.le (-(Htarget + 6))) h16
      have e : 4 * (4 / a * P ^ (-(Htarget + 6))) = 16 / a * P ^ (-(Htarget + 6)) := by ring
      linarith only [h1, e]
    have h1 : Mu ≤ 3 * P ^ (-(Htarget + 6)) * A0 := by
      have h2 := mul_le_mul h4ε hD_xcut_le (abs_nonneg _) (Real.rpow_nonneg hP0.le _)
      linarith only [hMu_sol, huxcut, h2]
    have h3 : 3 * P ^ (-(Htarget + 6)) ≤ P ^ (-(Htarget + 5)) := by
      rw [show -(Htarget + 6) = -(Htarget + 5) + (-1) by ring, Real.rpow_add hP0, Real.rpow_neg_one]
      have hP3 : 3 * P⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hP0]; linarith only [hP1e8]
      have hpos := Real.rpow_pos_of_pos hP0 (-(Htarget + 5))
      nlinarith only [hP3, hpos]
    exact h1.trans (mul_le_mul_of_nonneg_right h3 hA0_nn)
  have hMD_fin : MD ≤ 4 * |Dtilde xcut| + P ^ (-(Htarget + 3)) * A0 := by
    have h1 : 4 * (30 * P ^ 2) * |u xcut| ≤ P ^ (-(Htarget + 3)) * A0 := by
      have h2 : 120 * P ^ 2 * P ^ (-(Htarget + 6)) ≤ P ^ (-(Htarget + 3)) := by
        rw [show P ^ 2 = P ^ (2 : ℝ) by norm_cast, mul_assoc, ← Real.rpow_add hP0,
          show (2 : ℝ) + -(Htarget + 6) = -(Htarget + 3) + (-1) by ring,
          Real.rpow_add hP0, Real.rpow_neg_one]
        have hP120 : 120 * P⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hP0]; linarith only [hP1e8]
        have hpos := Real.rpow_pos_of_pos hP0 (-(Htarget + 3))
        nlinarith only [hP120, hpos]
      calc 4 * (30 * P ^ 2) * |u xcut| ≤ 120 * P ^ 2 * (P ^ (-(Htarget + 6)) * A0) := by
            have := mul_le_mul_of_nonneg_left huxcut (show 0 ≤ 120 * P ^ 2 by positivity); linarith only [this]
        _ = (120 * P ^ 2 * P ^ (-(Htarget + 6))) * A0 := by ring
        _ ≤ P ^ (-(Htarget + 3)) * A0 := mul_le_mul_of_nonneg_right h2 hA0_nn
    linarith only [hMD_sol, h1]
  have hMD_5 : MD ≤ 5 * A0 := by
    have hP3 : P ^ (-(Htarget + 3)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hHt])
    have := mul_le_of_le_one_left hA0_nn hP3
    linarith only [hMD_fin, hD_xcut_le, this]
  have hxu1_fin : ∀ x ≥ xcut, |x * u1 x| ≤ P ^ (-(Htarget + 2)) * A0 * (1 + x) := by
    intro x hx
    have hx1 : 1 ≤ x := hxcut_1.trans hx
    rw [abs_mul, abs_of_nonneg (by linarith only [hx1])]
    have h1 := hu1_flux x hx
    have h2 : 16 * P ^ 2 * Mu + 2 * P ^ (-(Htarget + 6)) * (MD + Mu) ≤ a * P ^ (-(Htarget + 2)) * A0 := by
      have h2a : 16 * P ^ 2 * Mu ≤ 16 * P ^ (-(Htarget + 3)) * A0 := by
        calc 16 * P ^ 2 * Mu ≤ 16 * P ^ (2 : ℝ) * (P ^ (-(Htarget + 5)) * A0) := by
              norm_cast; exact mul_le_mul_of_nonneg_left hMu_fin (by positivity)
          _ = 16 * (P ^ (2 : ℝ) * P ^ (-(Htarget + 5))) * A0 := by ring
          _ = 16 * P ^ (-(Htarget + 3)) * A0 := by
              rw [← Real.rpow_add hP0, show (2 : ℝ) + -(Htarget + 5) = -(Htarget + 3) by ring]
      have h2b : 2 * P ^ (-(Htarget + 6)) * (MD + Mu) ≤ 12 * P ^ (-(Htarget + 6)) * A0 := by
        have hMu1 : Mu ≤ A0 := hMu_fin.trans (mul_le_of_le_one_left hA0_nn
          (Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hHt])))
        have := mul_le_mul_of_nonneg_left (show MD + Mu ≤ 6 * A0 by linarith only [hMD_5, hMu1])
          (show 0 ≤ 2 * P ^ (-(Htarget + 6)) by positivity)
        linarith only [this]
      have h2c : 16 * P ^ (-(Htarget + 3)) + 12 * P ^ (-(Htarget + 6)) ≤ a * P ^ (-(Htarget + 2)) := by
        have h32 : P ^ (-(Htarget + 3)) ≤ P ^ (-(Htarget + 2)) :=
          Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hHt])
        have h62 : P ^ (-(Htarget + 6)) ≤ P ^ (-(Htarget + 2)) :=
          Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hHt])
        have hpos := Real.rpow_nonneg hP0.le (-(Htarget + 2))
        nlinarith only [h32, h62, ha5, hpos]
      have h2d := mul_le_mul_of_nonneg_right h2c hA0_nn
      linarith only [h2a, h2b, h2d]
    have h3 : a * (x * |u1 x|) ≤ a * (P ^ (-(Htarget + 2)) * A0 * (1 + x)) := by
      have h3a := h1.trans (mul_le_mul_of_nonneg_right h2 (by linarith only [hx1]))
      linarith only [h3a]
    exact (mul_le_mul_iff_right₀ ha0).mp h3
  -- 7. Flux bound on `D1` to get `|v1 x| ≤ 50 A0 (1 + x)`
  have hv1_fin : ∀ x ≥ xcut, |v1 x| ≤ 50 * A0 * (1 + x) := by
    intro x hx
    have hx1 : 1 ≤ x := hxcut_1.trans hx
    have hDc : ContinuousOn Dtilde (Ici 0) := huc.add hvc
    have hflux_D := flux_tail_of_poly (d := 1) (a := a) (lam := lam) (x := x)
      (y := Dtilde) (y1 := D1) (y2 := D2)
      (g := fun t => -((ν⁻¹ - 1) * (lam * u t + a * t * u1 t)) + ν⁻¹ * μ * u t)
      one_pos ha0 (by linarith only [hx1]) (fun t _ => hD_d t) (fun t _ => hD1_d t)
      (fun t ht => by
        have h := hode_D t ht; unfold odeOp at h; rw [hdD, (hD1_d t).deriv] at h; linarith only [h])
      ((((continuousOn_const.mul ((continuousOn_const.mul huc).add
        ((continuousOn_const.mul continuousOn_id).mul (fun t _ => (hu1_d t).continuousAt.continuousWithinAt)))).neg)).add
        ((continuousOn_const.mul huc)))
      (pu.add pv) (pu1.add pv1)
      (((((PolyGrowth.const (ν⁻¹ - 1)).mul (((PolyGrowth.const lam).mul pu).add
        (((PolyGrowth.const a).mul PolyGrowth.id').mul pu1))).neg)).add
        ((PolyGrowth.const (ν⁻¹ * μ)).mul pu))
    have hD1_bd := flux_deriv_bound (d := 1) (a := a) (κ' := 1) (α := 0) (x := x)
      (K₁ := 0) (K₂ := 20 * a * A0) (y'x := D1 x)
      (g := fun t => lam * Dtilde t - (-((ν⁻¹ - 1) * (lam * u t + a * t * u1 t)) + ν⁻¹ * μ * u t))
      one_pos ha0 one_pos (by linarith only [hx1]) (by nlinarith only [ha5, hx1])
      (((continuousOn_const.mul hDc).sub
        ((((continuousOn_const.mul ((continuousOn_const.mul huc).add
          ((continuousOn_const.mul continuousOn_id).mul (fun t _ => (hu1_d t).continuousAt.continuousWithinAt)))).neg)).add
          ((continuousOn_const.mul huc)))).mono
        fun t ht => mem_Ici.mpr (by linarith only [hx1, mem_Ici.mp ht]))
      le_rfl (by positivity)
      (fun t ht => by
        rw [zero_mul, zero_add]
        have htcut : xcut ≤ t := hx.trans ht
        have ht1 : 1 ≤ t := hxcut_1.trans htcut
        have hMu1 : Mu ≤ A0 := hMu_fin.trans (mul_le_of_le_one_left hA0_nn
          (Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hHt])))
        have h1 : |lam * Dtilde t| ≤ 11 * a * A0 * (1 + t) := by
          rw [abs_mul, abs_of_pos (by linarith only [hlam_lo, ha0])]
          calc lam * |Dtilde t| ≤ (22 / 10 * a) * (5 * A0 * (1 + t)) :=
                mul_le_mul hlam_hi ((hD_le_MD t htcut).trans (mul_le_mul_of_nonneg_right hMD_5 (by linarith only [ht1])))
                  (abs_nonneg _) (by positivity)
            _ = 11 * a * A0 * (1 + t) := by ring
        have h2 : |a * t * u1 t| ≤ a * A0 * (1 + t) := by
          have hxu := hxu1_fin t htcut
          have hP2 : P ^ (-(Htarget + 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hHt])
          rw [mul_assoc, abs_mul, abs_of_pos ha0]
          calc a * |t * u1 t| ≤ a * (1 * A0 * (1 + t)) :=
                mul_le_mul_of_nonneg_left (hxu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP2 hA0_nn) (by linarith only [ht1]))) ha0.le
            _ = a * A0 * (1 + t) := by ring
        have h3 : |lam * u t| ≤ (22 / 10) * a * A0 * (1 + t) := by
          rw [abs_mul, abs_of_pos (by linarith only [hlam_lo, ha0])]
          have h3a := mul_le_mul hlam_hi ((hu_le_Mu t htcut).trans (mul_le_mul_of_nonneg_right hMu1 (by linarith only [ht1])))
            (abs_nonneg _) (by positivity)
          linarith only [h3a]
        have h4 : |ν⁻¹ * μ * u t| ≤ 2 * A0 * (1 + t) := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_pos hμ0]
          have hνμ : ν⁻¹ * μ ≤ 2 := by nlinarith only [hνi_le, hμ0, hμ1]
          have h4a := mul_le_mul hνμ ((hu_le_Mu t htcut).trans (mul_le_mul_of_nonneg_right hMu1 (by linarith only [ht1])))
            (abs_nonneg _) (by norm_num)
          linarith only [h4a]
        have hνm1 : 0 ≤ ν⁻¹ - 1 := by have : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν1.le; linarith only [this]
        have hνm2 : ν⁻¹ - 1 ≤ 1 / 2 := by linarith only [hνi_le]
        have htri : |lam * Dtilde t - (-((ν⁻¹ - 1) * (lam * u t + a * t * u1 t)) + ν⁻¹ * μ * u t)| ≤
            |lam * Dtilde t| + (ν⁻¹ - 1) * (|lam * u t| + |a * t * u1 t|) + |ν⁻¹ * μ * u t| := by
          have heq : lam * Dtilde t - (-((ν⁻¹ - 1) * (lam * u t + a * t * u1 t)) + ν⁻¹ * μ * u t) =
              lam * Dtilde t + (ν⁻¹ - 1) * (lam * u t + a * t * u1 t) - ν⁻¹ * μ * u t := by ring
          rw [heq]
          have hmid : |(ν⁻¹ - 1) * (lam * u t + a * t * u1 t)| ≤ (ν⁻¹ - 1) * (|lam * u t| + |a * t * u1 t|) := by
            rw [abs_mul, abs_of_nonneg hνm1]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hνm1
          have h1' : |lam * Dtilde t + (ν⁻¹ - 1) * (lam * u t + a * t * u1 t) - ν⁻¹ * μ * u t| ≤
              |lam * Dtilde t| + |(ν⁻¹ - 1) * (lam * u t + a * t * u1 t)| + |ν⁻¹ * μ * u t| :=
            (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          linarith only [h1', hmid]
        have ht10 : 0 ≤ 1 + t := by linarith only [ht1]
        have h5 : (ν⁻¹ - 1) * (|lam * u t| + |a * t * u1 t|) ≤ 2 * a * A0 * (1 + t) := by
          have := mul_le_mul hνm2 (show |lam * u t| + |a * t * u1 t| ≤ 4 * a * A0 * (1 + t) by
            have hnn : 0 ≤ a * A0 * (1 + t) := by positivity
            linarith only [h2, h3, hnn]) (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
          linarith only [this]
        have hA0_a : 2 * A0 * (1 + t) ≤ a * A0 * (1 + t) := by
          have hnn : 0 ≤ A0 * (1 + t) := by positivity
          nlinarith only [ha5, hnn]
        have hnn : 0 ≤ a * A0 * (1 + t) := by positivity
        linarith only [htri, h1, h4, h5, hA0_a, hnn])
      hflux_D
    have hD1_bd' : |D1 x| ≤ 20 * a * A0 * (2 * (1 + x) / (a * x)) := by
      simpa only [zero_mul, zero_div, zero_add, div_one, mul_one] using hD1_bd
    have hx10 : 0 ≤ 1 + x := by linarith only [hx1]
    have hD1_40 : |D1 x| ≤ 40 * A0 * (1 + x) := by
      have e : 20 * a * A0 * (2 * (1 + x) / (a * x)) = 40 * A0 * (1 + x) / x := by
        field_simp [ha0.ne', (show x ≠ 0 by linarith only [hx1])]; ring
      rw [e] at hD1_bd'
      exact hD1_bd'.trans (div_le_self (by positivity) hx1)
    have hu1_1 : |u1 x| ≤ A0 * (1 + x) := by
      have hxu := hxu1_fin x hx
      rw [abs_mul, abs_of_nonneg (by linarith only [hx1])] at hxu
      have h1 : |u1 x| ≤ x * |u1 x| := le_mul_of_one_le_left (abs_nonneg _) hx1
      have hP2 : P ^ (-(Htarget + 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hHt])
      exact (h1.trans hxu).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hA0_nn hP2) hx10)
    have hv1_eq : v1 x = D1 x - u1 x := by simp [D1]
    rw [hv1_eq]
    have hnn : 0 ≤ A0 * (1 + x) := by positivity
    exact (abs_sub _ _).trans (by linarith only [hD1_40, hu1_1, hnn])
  exact ⟨huxcut,
    fun x hx => (hu_le_Mu x hx).trans (mul_le_mul_of_nonneg_right hMu_fin (by linarith only [hxcut_1, hx])),
    hxu1_fin,
    fun x hx => (hD_le_MD x hx).trans (mul_le_mul_of_nonneg_right hMD_fin (by linarith only [hxcut_1, hx])),
    hv1_fin⟩


end ThermoBlowup.Dyn.VIIB.PinnedInternal
