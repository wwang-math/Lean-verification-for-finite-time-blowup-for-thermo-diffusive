/-
Copyright (c) 2026. All rights reserved.

# Track EVIIB (Part 3a1): Proof of `#55 uc8:fastcol`

Delivers `#55` `uc8_fastcol_of` (`DynStmtR5.uc8_fastcol_statement'`, paper line 28296)
from `Need.frozenallv4_five PF` alone (zero additional `Need.*` hypotheses), using the
classical eigenfunction ODE and baseline scale bridge from `DynVIIB3a.lean`.
-/
import ThermoBlowup.DynVIIB3a

open Real Set Filter Topology MeasureTheory Complex Metric
open ThermoBlowup.Dyn

namespace ThermoBlowup.Dyn.VIIB

section FastColHelpers

set_option maxHeartbeats 800000 in
/-- Step 0 of `uc8:fastcol`: global bounds `E ≤ 6 P²`, `E f ≤ 10 P²` on `[0, ∞)` and hot tail
`E f ≤ P ^ (-(Htarget + 8))` on `[cutPoint K0bar P, ∞)`. -/
private lemma fastcol_E_bounds {ν β a P K K0bar Cf cf ηh Htarget : ℝ} {Np : PosPoly}
    (hν0 : 0 < ν) (hν1 : ν < 1) (ha0 : 0 < a) (hP0 : 0 < P) (hP1 : 1 ≤ P)
    (hCf : 0 < Cf) (hcf : 0 < cf) (hHt : 0 ≤ Htarget)
    (hK10 : 10 ≤ K) (hK0bar10 : 10 ≤ K0bar) (hK0bar_cf : (Htarget + 12) / cf + 1 ≤ K0bar)
    (hK0_le_K : K0bar ≤ K)
    (hPa3 : Real.exp (a / 3) ≤ P) (hlogPa : Real.log P ≤ a) (hlogP10 : 10 ≤ Real.log P)
    (hηh_logP : |ηh| ≤ Real.log P) (hCf_P : Cf ≤ P)
    (hCη_P14 : 6 * Cf * Real.exp (cf * |ηh|) ≤ P ^ (1 / 4 : ℝ))
    (hNpK_P14 : Np.eval a * (1 + K * Real.log P) ^ Np.deg ≤ P ^ (1 / 4 : ℝ))
    (h10K_P14 : 10 + K * a + |innerC0| ≤ P ^ (1 / 4 : ℝ))
    (hP14_sq : P ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ) ≤ P ^ (1 / 2 : ℝ))
    (hP12_le : P ^ (1 / 2 : ℝ) ≤ P) (hP14_le : P ^ (1 / 4 : ℝ) ≤ P)
    (hexp_dom : Real.exp (-(cf * Real.exp (a / 3))) ≤ Real.exp (-(a * (Htarget + 12))))
    (hEf_pos : ∀ x ≥ 0, 0 < profF ν β x ∧ 0 < profEvalE ν β x)
    (hhot_base : ∀ x ≥ cutPoint 7 P, profEvalE ν β x ≤ 6 * P ^ 2 / x ^ 2)
    (hH1_f : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P), profF ν β x ≤ P)
    (hH2 : ∀ x ≥ 0, |etaCoord P x| ≤ K * Real.log P →
      |profEvalE ν β x / (ν * P ^ 2) - Real.exp (-(innerTheta (etaCoord P x))) / 2| +
        |profF ν β x - innerTheta (etaCoord P x)| ≤
        Np.eval a * P⁻¹ * (1 + |etaCoord P x|) ^ Np.deg)
    (hH3a : ∀ x ≥ 0, ηh ≤ etaCoord P x → x ≤ 2 →
      profF ν β x ≤ Cf * Real.exp (-(cf * (etaCoord P x - ηh))))
    (hH3b : ∀ x ≥ 2, profEvalE ν β x * profF ν β x ≤ Real.exp (-(cf * P)) * (1 + x)⁻¹)
    (hH4 : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P),
      profEvalE ν β x ≤ Cf * P ^ 2 * Real.exp (-(K * Real.log P))) :
    (∀ x ≥ 0, profEvalE ν β x ≤ 6 * P ^ 2) ∧
    (∀ x ≥ cutPoint K0bar P, profEvalE ν β x * profF ν β x ≤ P ^ (-(Htarget + 8))) ∧
    (∀ x ≥ 0, profEvalE ν β x * profF ν β x ≤ 10 * P ^ 2) := by
  set E := profEvalE ν β
  set f := profF ν β
  set x0 := cutPoint K0bar P
  have hlogP0 : 0 < Real.log P := by linarith
  have hx0_1 : 1 ≤ x0 := by
    unfold x0 cutPoint
    have hc := innerC0_bounds
    have hnum : 0 ≤ K0bar * Real.log P - innerC0 := by
      have : 10 * Real.log P ≤ K0bar * Real.log P :=
        mul_le_mul_of_nonneg_right hK0bar10 hlogP0.le
      linarith [hc.2]
    linarith [div_nonneg hnum hP0.le]
  have hE_global : ∀ x ≥ 0, E x ≤ 6 * P ^ 2 := by
    intro x hx
    by_cases hx7 : cutPoint 7 P ≤ x
    · have h7 := hhot_base x hx7
      have hx1 : 1 ≤ x := by
        have hc := innerC0_bounds
        unfold cutPoint at hx7
        have hnum : 0 ≤ 7 * Real.log P - innerC0 := by linarith [hc.2]
        linarith [div_nonneg hnum hP0.le]
      have hxsq : 1 ≤ x ^ 2 := by nlinarith
      exact h7.trans (div_le_self (by positivity) hxsq)
    · push Not at hx7
      by_cases hxc : x ≤ cutPoint (-K) P
      · have h4 := hH4 x ⟨hx, hxc⟩
        have hZ_big : Cf * Real.exp (-(K * Real.log P)) ≤ 6 := by
          rw [show Real.exp (-(K * Real.log P)) = P ^ (-K) by rw [Real.rpow_def_of_pos hP0]; ring_nf]
          have h2 : P ^ (-K) ≤ P ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
          rw [Real.rpow_neg_one] at h2
          calc Cf * P ^ (-K) ≤ Cf * P⁻¹ := mul_le_mul_of_nonneg_left h2 hCf.le
            _ ≤ P * P⁻¹ := mul_le_mul_of_nonneg_right hCf_P (inv_nonneg.mpr hP0.le)
            _ = 1 := mul_inv_cancel₀ hP0.ne'
            _ ≤ 6 := by norm_num
        calc E x ≤ Cf * P ^ 2 * Real.exp (-(K * Real.log P)) := h4
          _ = (Cf * Real.exp (-(K * Real.log P))) * P ^ 2 := by ring
          _ ≤ 6 * P ^ 2 := mul_le_mul_of_nonneg_right hZ_big (by positivity)
      · push Not at hxc
        have hη : |etaCoord P x| ≤ K * Real.log P := by
          unfold etaCoord; unfold cutPoint at hxc hx7
          rw [abs_le]; constructor
          · rw [neg_mul] at hxc
            have := (div_le_iff₀ hP0).mp (show (-(K * Real.log P) - innerC0) / P ≤ x - 1 by linarith)
            linarith
          · have := (le_div_iff₀ hP0).mp (show x - 1 ≤ (7 * Real.log P - innerC0) / P by linarith)
            have : 7 * Real.log P ≤ K * Real.log P := mul_le_mul_of_nonneg_right (by linarith) hlogP0.le
            linarith
        have h2e : |E x / (ν * P ^ 2) - Real.exp (-(innerTheta (etaCoord P x))) / 2| ≤
            Np.eval a * P⁻¹ * (1 + |etaCoord P x|) ^ Np.deg :=
          le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hH2 x hx hη)
        have herr : Np.eval a * P⁻¹ * (1 + |etaCoord P x|) ^ Np.deg ≤ 1 := by
          have hpow : (1 + |etaCoord P x|) ^ Np.deg ≤ (1 + K * Real.log P) ^ Np.deg :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
          have hP' : Np.eval a * (1 + |etaCoord P x|) ^ Np.deg ≤ P :=
            ((mul_le_mul_of_nonneg_left hpow (Np.eval_nonneg ha0.le)).trans hNpK_P14).trans hP14_le
          calc Np.eval a * P⁻¹ * (1 + |etaCoord P x|) ^ Np.deg
              = (Np.eval a * (1 + |etaCoord P x|) ^ Np.deg) / P := by ring
            _ ≤ 1 := (div_le_one hP0).mpr hP'
        have hexp1 : Real.exp (-(innerTheta (etaCoord P x))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [innerTheta_pos (etaCoord P x)])
        have hq_le : E x / (ν * P ^ 2) ≤ 2 := by linarith [(abs_le.mp h2e).2]
        have hE_le : E x ≤ 2 * (ν * P ^ 2) := (div_le_iff₀ (by positivity)).mp hq_le
        nlinarith [sq_nonneg P]
  have hEf_hot : ∀ x ≥ x0, E x * f x ≤ P ^ (-(Htarget + 8)) := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans (by linarith) hx
    by_cases hx2 : x ≤ 2
    · have hη_ge : K0bar * Real.log P ≤ etaCoord P x := by
        unfold etaCoord; unfold x0 cutPoint at hx
        have := (div_le_iff₀ hP0).mp (show (K0bar * Real.log P - innerC0) / P ≤ x - 1 by linarith)
        linarith
      have hηh_le : ηh ≤ etaCoord P x := by
        have := mul_le_mul_of_nonneg_right hK0bar10 hlogP0.le
        linarith [le_abs_self ηh]
      have hf_le := hH3a x hx0 hηh_le hx2
      have hE_le := hE_global x hx0
      have hexp_dec : 6 * Cf * Real.exp (cf * |ηh|) * Real.exp (-(cf * (K0bar * Real.log P))) ≤
          P ^ (-(Htarget + 10)) := by
        rw [show Real.exp (-(cf * (K0bar * Real.log P))) = P ^ (-(cf * K0bar)) by
          rw [Real.rpow_def_of_pos hP0]; ring_nf]
        have hexp_gap : -(cf * K0bar) ≤ -(Htarget + 12) := by
          have := mul_le_mul_of_nonneg_left hK0bar_cf hcf.le
          have e : cf * ((Htarget + 12) / cf + 1) = Htarget + 12 + cf := by field_simp [hcf.ne']
          linarith
        calc 6 * Cf * Real.exp (cf * |ηh|) * P ^ (-(cf * K0bar))
            ≤ P ^ (1 / 4 : ℝ) * P ^ (-(Htarget + 12)) :=
              mul_le_mul hCη_P14 (Real.rpow_le_rpow_of_exponent_le hP1 hexp_gap)
                (Real.rpow_nonneg hP0.le _) (by positivity)
          _ = P ^ (1 / 4 - (Htarget + 12)) := by rw [← Real.rpow_add hP0]; ring_nf
          _ ≤ P ^ (-(Htarget + 10)) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
      have h1 : Real.exp (-(cf * (etaCoord P x - ηh))) ≤
          Real.exp (cf * |ηh|) * Real.exp (-(cf * (K0bar * Real.log P))) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith [le_abs_self ηh]
      have h2 : E x * f x ≤ 6 * P ^ 2 * (Cf * (Real.exp (cf * |ηh|) *
          Real.exp (-(cf * (K0bar * Real.log P))))) :=
        mul_le_mul hE_le (hf_le.trans (mul_le_mul_of_nonneg_left h1 hCf.le)) (hEf_pos x hx0).1.le (by positivity)
      have h3 : P ^ 2 * P ^ (-(Htarget + 10)) = P ^ (-(Htarget + 8)) := by
        rw [show P ^ 2 = P ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hP0]; congr 1; ring
      calc E x * f x ≤ P ^ 2 * (6 * Cf * Real.exp (cf * |ηh|) *
              Real.exp (-(cf * (K0bar * Real.log P)))) := by linarith
        _ ≤ P ^ 2 * P ^ (-(Htarget + 10)) := mul_le_mul_of_nonneg_left hexp_dec (by positivity)
        _ = P ^ (-(Htarget + 8)) := h3
    · push Not at hx2
      have h3b := hH3b x hx2.le
      have h1x : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hexp : Real.exp (-(cf * P)) ≤ P ^ (-(Htarget + 8)) := by
        have h1 : Real.exp (-(cf * P)) ≤ Real.exp (-(cf * Real.exp (a / 3))) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have h3 : Real.exp (-(a * (Htarget + 12))) ≤ P ^ (-(Htarget + 8)) := by
          rw [Real.rpow_def_of_pos hP0, Real.exp_le_exp]; nlinarith
        exact h1.trans (hexp_dom.trans h3)
      calc E x * f x ≤ Real.exp (-(cf * P)) * (1 + x)⁻¹ := h3b
        _ ≤ Real.exp (-(cf * P)) * 1 := mul_le_mul_of_nonneg_left h1x (Real.exp_pos _).le
        _ = Real.exp (-(cf * P)) := mul_one _
        _ ≤ P ^ (-(Htarget + 8)) := hexp
  have hEf_global : ∀ x ≥ 0, E x * f x ≤ 10 * P ^ 2 := by
    intro x hx
    by_cases hx0_le : x0 ≤ x
    · have h1 := hEf_hot x hx0_le
      have h2 : P ^ (-(Htarget + 8)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
      nlinarith only [h1, h2, hP1]
    · push Not at hx0_le
      by_cases hxc : x ≤ cutPoint (-K) P
      · have hE4 := hH4 x ⟨hx, hxc⟩
        have hf1 := hH1_f x ⟨hx, hxc⟩
        have hZ1 : Cf * P * Real.exp (-(K * Real.log P)) ≤ 10 := by
          rw [show Real.exp (-(K * Real.log P)) = P ^ (-K) by rw [Real.rpow_def_of_pos hP0]; ring_nf]
          have h2 : P ^ (-K) ≤ P ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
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
          _ ≤ 10 * P ^ 2 := mul_le_mul_of_nonneg_right hZ1 (by positivity)
      · push Not at hxc
        have hη : |etaCoord P x| ≤ K * Real.log P := by
          unfold etaCoord; unfold cutPoint at hxc; unfold x0 cutPoint at hx0_le
          rw [neg_mul] at hxc
          rw [abs_le]; constructor
          · have := (div_le_iff₀ hP0).mp (show (-(K * Real.log P) - innerC0) / P ≤ x - 1 by linarith only [hxc])
            linarith only [this]
          · have := (le_div_iff₀ hP0).mp (show x - 1 ≤ (K0bar * Real.log P - innerC0) / P by linarith only [hx0_le])
            have hKmul := mul_le_mul_of_nonneg_right hK0_le_K hlogP0.le
            linarith only [this, hKmul]
        have h2 := hH2 x hx hη
        have herr : Np.eval a * P⁻¹ * (1 + |etaCoord P x|) ^ Np.deg ≤ (10 + K * a + |innerC0|)⁻¹ := by
          have hK0 : 0 ≤ K := by linarith only [hK10]
          have hpos_d : 0 < 10 + K * a + |innerC0| := by positivity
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
        have hK0 : 0 ≤ K := by linarith only [hK10]
        have hpos_d : 0 < 10 + K * a + |innerC0| := by positivity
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
        have hq_le : E x / (ν * P ^ 2) ≤ Real.exp (-(innerTheta (etaCoord P x))) / 2 +
            (10 + K * a + |innerC0|)⁻¹ := by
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

/-- Steps 1–2 of `uc8:fastcol`: Gaussian energy estimate `∫ (u'² + v'²) m ≤ E1_val * P²` and
1D Sobolev strip value bound `|u|, |v| ≤ V_val * P` on `[0, x0 + a⁻¹]`. -/
private lemma fastcol_energy_sobolev {ν a P μ lam x0 E1_val V_val Np_val : ℝ}
    {E f u u1 u2 v v1 v2 : ℝ → ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (ha5 : 50000 ≤ a) (hP1 : 1 ≤ P)
    (hNp_pos : 0 < Np_val) (hlam_pos : 0 < lam) (hlam_mu : 0 ≤ lam - μ)
    (hx0_1 : 1 ≤ x0) (hx0_a : x0 + a⁻¹ ≤ 1 + 2 / a)
    (hH1_lo : Np_val⁻¹ ≤ P * gw a 1)
    (hE1_eq : E1_val = 200 * ν⁻¹ * a + 2)
    (hV_eq : V_val = 100 * (Np_val + 1) * E1_val)
    (hEc : ContinuousOn E (Ici 0)) (hfc : ContinuousOn f (Ici 0))
    (hEf_pos : ∀ x ≥ 0, 0 < f x ∧ 0 < E x)
    (hE_global : ∀ x ≥ 0, E x ≤ 6 * P ^ 2)
    (hEf_global : ∀ x ≥ 0, E x * f x ≤ 10 * P ^ 2)
    (hu_d : ∀ x, HasDerivAt u (u1 x) x) (hu1_d : ∀ x, HasDerivAt u1 (u2 x) x)
    (hv_d : ∀ x, HasDerivAt v (v1 x) x) (hv1_d : ∀ x, HasDerivAt v1 (v2 x) x)
    (hu1_c : Continuous u1) (hu2_c : Continuous u2)
    (hv1_c : Continuous v1) (hv2_c : Continuous v2)
    (hu1_0 : u1 0 = 0) (hv1_0 : v1 0 = 0)
    (pu : PolyGrowth u) (pv : PolyGrowth v) (pu1 : PolyGrowth u1) (pv1 : PolyGrowth v1)
    (pu2 : PolyGrowth u2) (pv2 : PolyGrowth v2)
    (pE : PolyGrowth E) (pEf : PolyGrowth (fun x => E x * f x))
    (hode1 : ∀ x ≥ 0, lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + E x * (u x + f x * v x) = 0)
    (hode2 : ∀ x ≥ 0, lam * v x - (v2 x - a * x * v1 x) - ν⁻¹ * E x * (u x + f x * v x) = 0)
    (hnorm_uv : ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x ≤ 2) :
    IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) ∧
    IntegrableOn (fun x => v x ^ 2 * gw a x) (Ioi 0) ∧
    IntegrableOn (fun x => u1 x ^ 2 * gw a x) (Ioi 0) ∧
    IntegrableOn (fun x => v1 x ^ 2 * gw a x) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x) ≤ 2 ∧
    (∫ x in Ioi (0 : ℝ), u1 x ^ 2 * gw a x) + (∫ x in Ioi (0 : ℝ), v1 x ^ 2 * gw a x) ≤ E1_val * P ^ 2 ∧
    ∀ x ∈ Icc (0 : ℝ) (x0 + a⁻¹), |u x| ≤ V_val * P ∧ |v x| ≤ V_val * P := by
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hiu : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) :=
    (pu.pow 2).integrableOn ha0 (fun x _ => ((hu_d x).continuousAt.pow 2).continuousWithinAt)
  have hiv : IntegrableOn (fun x => v x ^ 2 * gw a x) (Ioi 0) :=
    (pv.pow 2).integrableOn ha0 (fun x _ => ((hv_d x).continuousAt.pow 2).continuousWithinAt)
  have hiu1 : IntegrableOn (fun x => u1 x ^ 2 * gw a x) (Ioi 0) :=
    (pu1.pow 2).integrableOn ha0 (hu1_c.continuousOn.pow 2)
  have hiv1 : IntegrableOn (fun x => v1 x ^ 2 * gw a x) (Ioi 0) :=
    (pv1.pow 2).integrableOn ha0 (hv1_c.continuousOn.pow 2)
  have hiu_le : ∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x ≤ 2 := by
    refine le_trans (setIntegral_mono_on hiu (hiu.add hiv |>.congr_fun (fun x _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi)
      measurableSet_Ioi fun x _ => ?_) hnorm_uv
    nlinarith only [sq_nonneg (v x), gw_pos a x]
  have hiv_le : ∫ x in Ioi (0 : ℝ), v x ^ 2 * gw a x ≤ 2 := by
    refine le_trans (setIntegral_mono_on hiv (hiu.add hiv |>.congr_fun (fun x _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi)
      measurableSet_Ioi fun x _ => ?_) hnorm_uv
    nlinarith only [sq_nonneg (u x), gw_pos a x]
  have hE1_u : ν * ∫ x in Ioi (0 : ℝ), u1 x ^ 2 * gw a x ≤ a + 10 * P ^ 2 := by
    have hid := energy_identity_one (d := ν) ha0 (fun x _ => hu_d x) (fun x _ => hu1_d x)
      hu2_c.continuousOn pu pu1 pu2 hu1_0
    have hlhs : ∫ x in Ioi (0 : ℝ), (-ν * u2 x + a * x * u1 x) * u x * gw a x =
        ∫ x in Ioi (0 : ℝ), (-(lam - μ + E x) * u x ^ 2 - E x * f x * u x * v x) * gw a x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have := hode1 x hx.le; linear_combination (u x * gw a x) * this
    have hterm_le : ∫ x in Ioi (0 : ℝ), (-(lam - μ + E x) * u x ^ 2 - E x * f x * u x * v x) * gw a x ≤
        10 * P ^ 2 := by
      have hi_l : IntegrableOn (fun x => (-(lam - μ + E x) * u x ^ 2 - E x * f x * u x * v x) * gw a x) (Ioi 0) :=
        ((((PolyGrowth.const (lam - μ)).add pE).neg.mul (pu.pow 2)).sub ((pEf.mul pu).mul pv)).integrableOn ha0
          (((((continuousOn_const.add hEc).neg).mul (fun x _ => ((hu_d x).continuousAt.pow 2).continuousWithinAt)).sub
            (((hEc.mul hfc).mul (fun x _ => (hu_d x).continuousAt.continuousWithinAt)).mul
              (fun x _ => (hv_d x).continuousAt.continuousWithinAt))))
      have hi_r : IntegrableOn (fun x => 5 * P ^ 2 * ((u x ^ 2 + v x ^ 2) * gw a x)) (Ioi 0) :=
        ((hiu.add hiv).congr_fun (fun x _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi).const_mul _
      have hmono := setIntegral_mono_on hi_l hi_r measurableSet_Ioi fun x hx => ?_
      · rw [integral_const_mul] at hmono; nlinarith only [hmono, hnorm_uv, sq_nonneg P]
      · have hE0 := (hEf_pos x hx.le).2.le
        have hEf0 := mul_nonneg hE0 (hEf_pos x hx.le).1.le
        have hcs : -(E x * f x * u x * v x) ≤ 5 * P ^ 2 * (u x ^ 2 + v x ^ 2) := by
          have hab : -(u x * v x) ≤ (u x ^ 2 + v x ^ 2) / 2 := by nlinarith only [sq_nonneg (u x + v x)]
          have h1 : -(E x * f x * u x * v x) = E x * f x * (-(u x * v x)) := by ring
          rw [h1]
          calc E x * f x * (-(u x * v x)) ≤ E x * f x * ((u x ^ 2 + v x ^ 2) / 2) :=
                mul_le_mul_of_nonneg_left hab hEf0
            _ ≤ (10 * P ^ 2) * ((u x ^ 2 + v x ^ 2) / 2) :=
                mul_le_mul_of_nonneg_right (hEf_global x hx.le) (by positivity)
            _ = 5 * P ^ 2 * (u x ^ 2 + v x ^ 2) := by ring
        have hneg : -(lam - μ + E x) * u x ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith only [hlam_mu, hE0]) (sq_nonneg _)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith only [hcs, hneg]) (gw_pos a x).le
    have hax2 : 0 ≤ (1 - ν) * (a / 2) * ∫ x in Ioi (0 : ℝ), a * x ^ 2 * u x ^ 2 * gw a x := by
      have : 0 ≤ ∫ x in Ioi (0 : ℝ), a * x ^ 2 * u x ^ 2 * gw a x :=
        setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (by positivity) (gw_pos a x).le
      have : 0 ≤ 1 - ν := by linarith
      positivity
    have hsplit : ∫ x in Ioi (0 : ℝ), u x ^ 2 * (a * x ^ 2 - 1) * gw a x =
        (∫ x in Ioi (0 : ℝ), a * x ^ 2 * u x ^ 2 * gw a x) - ∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x := by
      have hi1 : IntegrableOn (fun x => a * x ^ 2 * u x ^ 2 * gw a x) (Ioi 0) :=
        (((PolyGrowth.const a).mul (PolyGrowth.id'.pow 2)).mul (pu.pow 2)).integrableOn ha0
          (((continuousOn_const.mul (continuousOn_id.pow 2)).mul
            (fun x _ => ((hu_d x).continuousAt.pow 2).continuousWithinAt)))
      rw [← integral_sub hi1 hiu]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    rw [hlhs, hsplit] at hid
    have h1ν : (1 - ν) * (a / 2) * ∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x ≤ a := by
      have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x :=
        setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
      have h1 : (1 - ν) * (a / 2) ≤ a / 2 := mul_le_of_le_one_left (by linarith) (by linarith)
      nlinarith only [h1, hiu_le, hnn, ha0]
    linarith
  have hE1_v : ∫ x in Ioi (0 : ℝ), v1 x ^ 2 * gw a x ≤ 30 * ν⁻¹ * P ^ 2 := by
    have hid := energy_identity_one (d := 1) ha0 (fun x _ => hv_d x) (fun x _ => hv1_d x)
      hv2_c.continuousOn pv pv1 pv2 hv1_0
    simp only [one_mul, sub_self, zero_mul, add_zero] at hid
    have hlhs : ∫ x in Ioi (0 : ℝ), (-(1 : ℝ) * v2 x + a * x * v1 x) * v x * gw a x =
        ∫ x in Ioi (0 : ℝ), (-lam * v x ^ 2 + ν⁻¹ * E x * u x * v x + ν⁻¹ * E x * f x * v x ^ 2) * gw a x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have := hode2 x hx.le; linear_combination (v x * gw a x) * this
    rw [hlhs] at hid
    have hi_l : IntegrableOn (fun x => (-lam * v x ^ 2 + ν⁻¹ * E x * u x * v x +
        ν⁻¹ * E x * f x * v x ^ 2) * gw a x) (Ioi 0) :=
      (((((PolyGrowth.const (-lam)).mul (pv.pow 2)).add
        ((((PolyGrowth.const ν⁻¹).mul pE).mul pu).mul pv)).add
        (((PolyGrowth.const ν⁻¹).mul pEf).mul (pv.pow 2))).integrableOn ha0
        ((((continuousOn_const.mul (fun x _ => ((hv_d x).continuousAt.pow 2).continuousWithinAt)).add
          (((continuousOn_const.mul hEc).mul (fun x _ => (hu_d x).continuousAt.continuousWithinAt)).mul
            (fun x _ => (hv_d x).continuousAt.continuousWithinAt))).add
          ((continuousOn_const.mul (hEc.mul hfc)).mul
            (fun x _ => ((hv_d x).continuousAt.pow 2).continuousWithinAt))))).congr_fun
        (fun x _ => by ring) measurableSet_Ioi
    have hi_r : IntegrableOn (fun x => 15 * ν⁻¹ * P ^ 2 * ((u x ^ 2 + v x ^ 2) * gw a x)) (Ioi 0) :=
      ((hiu.add hiv).congr_fun (fun x _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi).const_mul _
    have hmono := setIntegral_mono_on hi_l hi_r measurableSet_Ioi fun x hx => ?_
    · rw [integral_const_mul] at hmono
      linarith [mul_le_mul_of_nonneg_left hnorm_uv (show 0 ≤ 15 * ν⁻¹ * P ^ 2 by positivity)]
    · have hE0 := (hEf_pos x hx.le).2.le
      have hcs : u x * v x ≤ (u x ^ 2 + v x ^ 2) / 2 := by nlinarith only [sq_nonneg (u x - v x)]
      have h1 : ν⁻¹ * E x * u x * v x ≤ 3 * ν⁻¹ * P ^ 2 * (u x ^ 2 + v x ^ 2) := by
        have h1a : ν⁻¹ * E x * (u x * v x) ≤ ν⁻¹ * E x * ((u x ^ 2 + v x ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
        have h1b : ν⁻¹ * E x ≤ 6 * ν⁻¹ * P ^ 2 := by
          have := mul_le_mul_of_nonneg_left (hE_global x hx.le) (inv_nonneg.mpr hν0.le); linarith
        have h1c := mul_le_mul_of_nonneg_right h1b (show 0 ≤ (u x ^ 2 + v x ^ 2) / 2 by positivity)
        linarith
      have h2 : ν⁻¹ * E x * f x * v x ^ 2 ≤ 10 * ν⁻¹ * P ^ 2 * (u x ^ 2 + v x ^ 2) := by
        have h2a : ν⁻¹ * (E x * f x) ≤ 10 * ν⁻¹ * P ^ 2 := by
          have := mul_le_mul_of_nonneg_left (hEf_global x hx.le) (inv_nonneg.mpr hν0.le); linarith
        have h2b : v x ^ 2 ≤ u x ^ 2 + v x ^ 2 := by linarith [sq_nonneg (u x)]
        calc ν⁻¹ * E x * f x * v x ^ 2 = (ν⁻¹ * (E x * f x)) * v x ^ 2 := by ring
          _ ≤ (10 * ν⁻¹ * P ^ 2) * (u x ^ 2 + v x ^ 2) :=
              mul_le_mul h2a h2b (sq_nonneg _) (by positivity)
      have h3 : -lam * v x ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [hlam_pos]) (sq_nonneg _)
      have hnn : 0 ≤ ν⁻¹ * P ^ 2 * (u x ^ 2 + v x ^ 2) := by positivity
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [h1, h2, h3, hnn]) (gw_pos a x).le
  have hE1_tot : (∫ x in Ioi (0 : ℝ), u1 x ^ 2 * gw a x) +
      (∫ x in Ioi (0 : ℝ), v1 x ^ 2 * gw a x) ≤ E1_val * P ^ 2 := by
    have hu1_div : ∫ x in Ioi (0 : ℝ), u1 x ^ 2 * gw a x ≤ ν⁻¹ * (a + 10 * P ^ 2) := by
      have := mul_le_mul_of_nonneg_left hE1_u (inv_nonneg.mpr hν0.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hν0.ne', one_mul] at this
    rw [hE1_eq]
    have hP2 : 1 ≤ P ^ 2 := by nlinarith only [hP1]
    have hνi : 0 < ν⁻¹ := inv_pos.mpr hν0
    have hνa : 0 ≤ ν⁻¹ * a := mul_nonneg hνi.le ha0.le
    have haP2 : ν⁻¹ * a ≤ 2 * ν⁻¹ * a * P ^ 2 := by nlinarith only [hP2, hνa]
    have h40 : 40 * ν⁻¹ * P ^ 2 ≤ 198 * ν⁻¹ * a * P ^ 2 := by
      have : 40 * ν⁻¹ ≤ 198 * ν⁻¹ * a := by nlinarith only [hνi, ha5]
      exact mul_le_mul_of_nonneg_right this (sq_nonneg P)
    nlinarith only [hu1_div, hE1_v, haP2, h40, sq_nonneg P]
  have hgw_strip : ∀ t ∈ Icc (0 : ℝ) (x0 + a⁻¹), (25 * Np_val * P)⁻¹ ≤ gw a t := by
    intro t ht
    have h1 : gw a (1 + 2 / a) ≤ gw a t := by
      have ht2 : t ^ 2 ≤ (1 + 2 / a) ^ 2 := by nlinarith only [ht.1, ht.2, hx0_a]
      unfold gw; exact Real.exp_le_exp.mpr (by nlinarith only [ha0, ht2])
    have h2 : gw a 1 * Real.exp (-2.5) ≤ gw a (1 + 2 / a) := by
      unfold gw; rw [← Real.exp_add, Real.exp_le_exp]
      have hsq : (1 + 2 / a) ^ 2 = 1 + 4 / a + 4 / a ^ 2 := by ring
      rw [hsq]
      have hmul : a * (1 + 4 / a + 4 / a ^ 2) = a + 4 + 4 / a := by field_simp [ha0.ne']
      have h4a : 4 / a ≤ 1 := by rw [div_le_one ha0]; linarith
      linarith
    have h3 : (25 : ℝ)⁻¹ ≤ Real.exp (-2.5) := by
      rw [Real.exp_neg, inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
      have h1' : Real.exp 1 ≤ 2.72 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have h2' : Real.exp 2.5 ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
      have h3' : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h4' : Real.exp 1 ^ 3 ≤ (2.72 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le h1' 3
      norm_num at h4'; linarith
    have h4 : (Np_val * P)⁻¹ ≤ gw a 1 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have h5 := (inv_le_iff_one_le_mul₀ hNp_pos).mp hH1_lo
      linarith
    calc (25 * Np_val * P)⁻¹ = (Np_val * P)⁻¹ * (25 : ℝ)⁻¹ := by ring
      _ ≤ gw a 1 * Real.exp (-2.5) := mul_le_mul h4 h3 (by norm_num) (gw_pos a 1).le
      _ ≤ gw a (1 + 2 / a) := h2
      _ ≤ gw a t := h1
  have hsobolev : ∀ (y y1 : ℝ → ℝ), (∀ t, HasDerivAt y (y1 t) t) → Continuous y1 →
      IntegrableOn (fun t => y t ^ 2 * gw a t) (Ioi 0) →
      IntegrableOn (fun t => y1 t ^ 2 * gw a t) (Ioi 0) →
      (∫ t in Ioi (0 : ℝ), y t ^ 2 * gw a t) ≤ 2 →
      (∫ t in Ioi (0 : ℝ), y1 t ^ 2 * gw a t) ≤ E1_val * P ^ 2 →
      ∀ x ∈ Icc (0 : ℝ) (x0 + a⁻¹), |y x| ≤ V_val * P := by
    intro y y1 hy_d hy1_c hiy hiy1 hy_bd hy1_bd x hx
    have hy_c : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy_d t).continuousAt
    have hlen : 1 ≤ x0 + a⁻¹ := by linarith [inv_pos.mpr ha0]
    have hs := interval_sobolev (show (0 : ℝ) ≤ x0 + a⁻¹ by linarith) hx hy_d hy1_c
    rw [sub_zero] at hs
    have hint_y : ∫ t in (0 : ℝ)..(x0 + a⁻¹), y t ^ 2 ≤ 25 * Np_val * P * 2 := by
      have hmono : ∫ t in (0 : ℝ)..(x0 + a⁻¹), y t ^ 2 ≤
          ∫ t in (0 : ℝ)..(x0 + a⁻¹), (25 * Np_val * P) * (y t ^ 2 * gw a t) := by
        refine intervalIntegral.integral_mono_on (by linarith only [hlen]) ((hy_c.pow 2).intervalIntegrable _ _)
          ((((hy_c.pow 2).mul (continuous_gw a)).intervalIntegrable _ _).const_mul _) fun t ht => ?_
        have hpos_c : 0 < 25 * Np_val * P := by positivity
        have h1 : 1 ≤ 25 * Np_val * P * gw a t := by
          have h := mul_le_mul_of_nonneg_left (hgw_strip t ht) hpos_c.le
          rwa [mul_inv_cancel₀ hpos_c.ne'] at h
        nlinarith only [h1, sq_nonneg (y t)]
      rw [intervalIntegral.integral_const_mul] at hmono
      have hsub : ∫ t in Ioc (0 : ℝ) (x0 + a⁻¹), y t ^ 2 * gw a t ≤ ∫ t in Ioi (0 : ℝ), y t ^ 2 * gw a t :=
        setIntegral_mono_set hiy (Eventually.of_forall fun t => mul_nonneg (sq_nonneg _) (gw_pos a t).le)
          (Eventually.of_forall Ioc_subset_Ioi_self)
      have hrhs : ∫ t in (0 : ℝ)..(x0 + a⁻¹), y t ^ 2 * gw a t ≤ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith only [hlen])]; exact hsub.trans hy_bd
      exact hmono.trans (mul_le_mul_of_nonneg_left hrhs (by positivity))
    have hint_y1 : ∫ t in (0 : ℝ)..(x0 + a⁻¹), y1 t ^ 2 ≤ 25 * Np_val * P * (E1_val * P ^ 2) := by
      have hmono : ∫ t in (0 : ℝ)..(x0 + a⁻¹), y1 t ^ 2 ≤
          ∫ t in (0 : ℝ)..(x0 + a⁻¹), (25 * Np_val * P) * (y1 t ^ 2 * gw a t) := by
        refine intervalIntegral.integral_mono_on (by linarith only [hlen]) ((hy1_c.pow 2).intervalIntegrable _ _)
          ((((hy1_c.pow 2).mul (continuous_gw a)).intervalIntegrable _ _).const_mul _) fun t ht => ?_
        have hpos_c : 0 < 25 * Np_val * P := by positivity
        have h1 : 1 ≤ 25 * Np_val * P * gw a t := by
          have h := mul_le_mul_of_nonneg_left (hgw_strip t ht) hpos_c.le
          rwa [mul_inv_cancel₀ hpos_c.ne'] at h
        nlinarith only [h1, sq_nonneg (y1 t)]
      rw [intervalIntegral.integral_const_mul] at hmono
      have hsub : ∫ t in Ioc (0 : ℝ) (x0 + a⁻¹), y1 t ^ 2 * gw a t ≤ ∫ t in Ioi (0 : ℝ), y1 t ^ 2 * gw a t :=
        setIntegral_mono_set hiy1 (Eventually.of_forall fun t => mul_nonneg (sq_nonneg _) (gw_pos a t).le)
          (Eventually.of_forall Ioc_subset_Ioi_self)
      have hrhs : ∫ t in (0 : ℝ)..(x0 + a⁻¹), y1 t ^ 2 * gw a t ≤ E1_val * P ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith only [hlen])]; exact hsub.trans hy1_bd
      exact hmono.trans (mul_le_mul_of_nonneg_left hrhs (by positivity))
    have hint_2 : ∫ t in (0 : ℝ)..(x0 + a⁻¹), |2 * (y t * y1 t)| ≤
        P * (∫ t in (0 : ℝ)..(x0 + a⁻¹), y t ^ 2) + P⁻¹ * (∫ t in (0 : ℝ)..(x0 + a⁻¹), y1 t ^ 2) := by
      have hpt : ∀ t ∈ Icc (0 : ℝ) (x0 + a⁻¹), |2 * (y t * y1 t)| ≤ P * y t ^ 2 + P⁻¹ * y1 t ^ 2 := by
        intro t _
        rw [abs_mul, abs_two, abs_mul]
        have hsq : 0 ≤ (√P * |y t| - (√P)⁻¹ * |y1 t|) ^ 2 := sq_nonneg _
        have hsP : √P * √P = P := Real.mul_self_sqrt hP0.le
        have hsPi : (√P)⁻¹ * (√P)⁻¹ = P⁻¹ := by rw [← mul_inv, hsP]
        have hcan : √P * (√P)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hP0).ne'
        have hexp : (√P * |y t| - (√P)⁻¹ * |y1 t|) ^ 2 =
            (√P * √P) * |y t| ^ 2 - 2 * (√P * (√P)⁻¹) * (|y t| * |y1 t|) +
            ((√P)⁻¹ * (√P)⁻¹) * |y1 t| ^ 2 := by ring
        rw [hexp, hsP, hsPi, hcan, sq_abs, sq_abs] at hsq
        linarith only [hsq]
      have hi_a : IntervalIntegrable (fun t => P * y t ^ 2) volume 0 (x0 + a⁻¹) :=
        ((hy_c.pow 2).intervalIntegrable (0 : ℝ) (x0 + a⁻¹)).const_mul P
      have hi_b : IntervalIntegrable (fun t => P⁻¹ * y1 t ^ 2) volume 0 (x0 + a⁻¹) :=
        ((hy1_c.pow 2).intervalIntegrable (0 : ℝ) (x0 + a⁻¹)).const_mul P⁻¹
      have h1 := intervalIntegral.integral_mono_on (by linarith only [hlen])
        ((continuous_abs.comp (continuous_const.mul (hy_c.mul hy1_c))).intervalIntegrable _ _)
        (hi_a.add hi_b) hpt
      rw [intervalIntegral.integral_add hi_a hi_b, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at h1
      exact h1
    have hE1_ge1 : 1 ≤ E1_val := by
      have hνa : 0 ≤ 200 * ν⁻¹ * a := by positivity
      linarith only [hE1_eq, hνa]
    have hsq_le : y x ^ 2 ≤ (V_val * P) ^ 2 := by
      have hdiv : y x ^ 2 ≤ (∫ t in (0 : ℝ)..(x0 + a⁻¹), y t ^ 2) +
          ∫ t in (0 : ℝ)..(x0 + a⁻¹), |2 * (y t * y1 t)| := by
        have hpos_i : 0 ≤ ∫ t in (0 : ℝ)..(x0 + a⁻¹), y t ^ 2 :=
          intervalIntegral.integral_nonneg (by linarith only [hlen]) fun t _ => sq_nonneg _
        have hpos_L : 0 < x0 + a⁻¹ := by linarith only [hlen]
        have hs' : y x ^ 2 ≤ (∫ t in (0 : ℝ)..(x0 + a⁻¹), y t ^ 2) / (x0 + a⁻¹) +
            ∫ t in (0 : ℝ)..(x0 + a⁻¹), |2 * (y t * y1 t)| := by
          have hd := div_le_div_of_nonneg_right hs hpos_L.le
          rw [mul_div_cancel_left₀ _ hpos_L.ne', add_div, mul_div_cancel_left₀ _ hpos_L.ne'] at hd
          exact hd
        have h1 := div_le_self hpos_i hlen
        linarith only [hs', h1]
      have hcomb : (∫ t in (0 : ℝ)..(x0 + a⁻¹), y t ^ 2) +
          ∫ t in (0 : ℝ)..(x0 + a⁻¹), |2 * (y t * y1 t)| ≤
          50 * Np_val * P + 50 * Np_val * P ^ 2 + 25 * Np_val * E1_val * P ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hint_y hP0.le
        have h2 := mul_le_mul_of_nonneg_left hint_y1 (inv_nonneg.mpr hP0.le)
        have hsimp : P⁻¹ * (25 * Np_val * P * (E1_val * P ^ 2)) = 25 * Np_val * E1_val * P ^ 2 := by
          field_simp [hP0.ne']
        linarith only [hint_y, hint_2, h1, h2, hsimp]
      set Sval : ℝ := (Np_val + 1) * E1_val
      have hS1 : 1 ≤ Sval := by
        have hN1 : 1 ≤ Np_val + 1 := by linarith only [hNp_pos]
        nlinarith only [hN1, hE1_ge1]
      have hNp_S : Np_val ≤ Sval := by
        show Np_val ≤ (Np_val + 1) * E1_val; nlinarith only [hNp_pos, hE1_ge1]
      have hNpE_S : Np_val * E1_val ≤ Sval := by
        show Np_val * E1_val ≤ (Np_val + 1) * E1_val; linarith only [hE1_ge1]
      have h50P : 50 * Np_val * P ≤ 50 * Sval * P ^ 2 := by
        have h2 : P ≤ P ^ 2 := by nlinarith only [hP1]
        have h3 := mul_le_mul hNp_S h2 hP0.le (by linarith only [hS1])
        linarith only [h3]
      have h50P2 : 50 * Np_val * P ^ 2 ≤ 50 * Sval * P ^ 2 := by
        have := mul_le_mul_of_nonneg_right hNp_S (sq_nonneg P); linarith only [this]
      have h25P2 : 25 * Np_val * E1_val * P ^ 2 ≤ 25 * Sval * P ^ 2 := by
        have := mul_le_mul_of_nonneg_right hNpE_S (sq_nonneg P); linarith only [this]
      have hSsq : Sval ≤ Sval ^ 2 := by nlinarith only [hS1]
      have hSsqP2 : Sval * P ^ 2 ≤ Sval ^ 2 * P ^ 2 := mul_le_mul_of_nonneg_right hSsq (sq_nonneg P)
      have hVsq : (V_val * P) ^ 2 = 10000 * (Sval ^ 2 * P ^ 2) := by
        rw [hV_eq]; change (100 * (Np_val + 1) * E1_val * P) ^ 2 = 10000 * (((Np_val + 1) * E1_val) ^ 2 * P ^ 2); ring
      rw [hVsq]
      have hnn : 0 ≤ Sval ^ 2 * P ^ 2 := by positivity
      linarith only [hdiv, hcomb, h50P, h50P2, h25P2, hSsqP2, hnn]
    have hV0 : 0 ≤ V_val := by rw [hV_eq]; positivity
    have := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at this
  have hu1_bd : ∫ t in Ioi (0 : ℝ), u1 t ^ 2 * gw a t ≤ E1_val * P ^ 2 := by
    have : 0 ≤ ∫ t in Ioi (0 : ℝ), v1 t ^ 2 * gw a t :=
      setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (sq_nonneg _) (gw_pos a t).le
    linarith
  have hv1_bd : ∫ t in Ioi (0 : ℝ), v1 t ^ 2 * gw a t ≤ E1_val * P ^ 2 := by
    have : 0 ≤ ∫ t in Ioi (0 : ℝ), u1 t ^ 2 * gw a t :=
      setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (sq_nonneg _) (gw_pos a t).le
    linarith
  exact ⟨hiu, hiv, hiu1, hiv1, hiu_le, hE1_tot,
    fun x hx => ⟨hsobolev u u1 hu_d hu1_c hiu hiu1 hiu_le hu1_bd x hx,
      hsobolev v v1 hv_d hv1_c hiv hiv1 hiv_le hv1_bd x hx⟩⟩

set_option maxHeartbeats 800000 in
/-- Step 3 of `uc8:fastcol`: hot two-by-two maximum principle giving global value bound
`|u x| + |v x| ≤ H_val * P * (1 + x)` for all `x ≥ 0`. -/
private lemma fastcol_val_global {ν a P μ lam Ω₁ x0 Htarget V_val H_val Cφ : ℝ}
    {E f u u1 u2 v v1 v2 : ℝ → ℝ}
    (hν12 : 1 / 2 ≤ ν) (hν1 : ν < 1) (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P)
    (hΩ₁ : 0 < Ω₁) (hHt : 0 ≤ Htarget) (hx0_1 : 1 ≤ x0)
    (hV0 : 0 ≤ V_val) (hH_eq : H_val = 6 * (1 + 96 * ν⁻¹ / Ω₁) * V_val)
    (hlam_lo : (3 / 4) * Ω₁ * P ^ 2 ≤ lam) (hlam_mu_ge : (1 / 2) * Ω₁ * P ^ 2 ≤ lam - μ)
    (hlam_a8 : a / 8 ≤ lam - μ) (hlam_a4 : a / 4 ≤ lam)
    (hΩ1_inv_P14 : 4 * Ω₁⁻¹ ≤ P ^ (1 / 4 : ℝ))
    (hP14_sq : P ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ) ≤ P ^ (1 / 2 : ℝ))
    (hP12_le : P ^ (1 / 2 : ℝ) ≤ P) (hP14_le : P ^ (1 / 4 : ℝ) ≤ P)
    (hEf_pos : ∀ x ≥ 0, 0 < f x ∧ 0 < E x)
    (hE_global : ∀ x ≥ 0, E x ≤ 6 * P ^ 2)
    (hEf_hot : ∀ x ≥ x0, E x * f x ≤ P ^ (-(Htarget + 8)))
    (hu_d : ∀ x, HasDerivAt u (u1 x) x) (hu1_d : ∀ x, HasDerivAt u1 (u2 x) x)
    (hv_d : ∀ x, HasDerivAt v (v1 x) x) (hv1_d : ∀ x, HasDerivAt v1 (v2 x) x)
    (hCφ : ∀ x ≥ 0, |u x| + |v x| + |deriv u x| + |deriv v x| ≤ Cφ * (1 + x))
    (hode_u : ∀ x ≥ 0, odeOp ν (fun t => a * t) (fun t => lam - μ + E t) u x = -(E x * f x * v x))
    (hode_v : ∀ x ≥ 0, odeOp 1 (fun t => a * t) (fun t => lam - ν⁻¹ * E t * f t) v x = ν⁻¹ * E x * u x)
    (hval_strip : ∀ x ∈ Icc (0 : ℝ) (x0 + a⁻¹), |u x| ≤ V_val * P ∧ |v x| ≤ V_val * P) :
    ∀ x ≥ 0, |u x| + |v x| ≤ H_val * P * (1 + x) := by
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hdu : deriv u = u1 := funext fun x => (hu_d x).deriv
  have hdv : deriv v = v1 := funext fun x => (hv_d x).deriv
  set Mu : ℝ := sSup ((fun x => |u x| / (1 + x)) '' Ici x0)
  set Mv : ℝ := sSup ((fun x => |v x| / (1 + x)) '' Ici x0)
  have hMu_bdd : BddAbove ((fun x => |u x| / (1 + x)) '' Ici x0) :=
    ⟨Cφ, by rintro _ ⟨x, hx, rfl⟩; rw [div_le_iff₀ (by linarith [mem_Ici.mp hx])]
            have := hCφ x (by linarith [mem_Ici.mp hx]); linarith [abs_nonneg (v x), abs_nonneg (deriv u x), abs_nonneg (deriv v x)]⟩
  have hMv_bdd : BddAbove ((fun x => |v x| / (1 + x)) '' Ici x0) :=
    ⟨Cφ, by rintro _ ⟨x, hx, rfl⟩; rw [div_le_iff₀ (by linarith [mem_Ici.mp hx])]
            have := hCφ x (by linarith [mem_Ici.mp hx]); linarith [abs_nonneg (u x), abs_nonneg (deriv u x), abs_nonneg (deriv v x)]⟩
  have hMu_nn : 0 ≤ Mu := Real.sSup_nonneg fun _ ⟨x, hx, h⟩ => h ▸ div_nonneg (abs_nonneg _) (by linarith [mem_Ici.mp hx])
  have hMv_nn : 0 ≤ Mv := Real.sSup_nonneg fun _ ⟨x, hx, h⟩ => h ▸ div_nonneg (abs_nonneg _) (by linarith [mem_Ici.mp hx])
  have hu_le_Mu : ∀ x ≥ x0, |u x| ≤ Mu * (1 + x) := fun x hx => by
    have := le_csSup hMu_bdd ⟨x, hx, rfl⟩
    rwa [div_le_iff₀ (by linarith)] at this
  have hv_le_Mv : ∀ x ≥ x0, |v x| ≤ Mv * (1 + x) := fun x hx => by
    have := le_csSup hMv_bdd ⟨x, hx, rfl⟩
    rwa [div_le_iff₀ (by linarith)] at this
  have hMu_sys : Mu ≤ V_val * P + (4 / (Ω₁ * P ^ 2) * P ^ (-(Htarget + 8))) * Mv := by
    have hhm := hotmax (x₁ := x0) (d := ν) (k := 1) (a := a) (lam := lam - μ) (Cy := Cφ) (k₀ := 1)
      (G := P ^ (-(Htarget + 8)) * Mv) (c := E) (y := u) (g := fun x => -(E x * f x * v x))
      (U := Set.univ) (by linarith) hν0 hν1.le zero_le_one (by linarith) hlam_a8
      (fun x hx => (hEf_pos x (by linarith)).2.le) isOpen_univ (subset_univ _)
      (fun x _ => (hu_d x).differentiableAt) (fun x _ => by rw [hdu]; exact (hu1_d x).differentiableAt)
      (fun x hx => by rw [Real.rpow_one]; have := hCφ x (by linarith); linarith [abs_nonneg (v x), abs_nonneg (deriv u x), abs_nonneg (deriv v x)])
      (fun x hx => hode_u x (by linarith))
      (fun x hx => by
        rw [Real.rpow_one, abs_neg, abs_mul]
        calc |E x * f x| * |v x| = (E x * f x) * |v x| := by
              rw [abs_of_pos (mul_pos (hEf_pos x (by linarith)).2 (hEf_pos x (by linarith)).1)]
          _ ≤ P ^ (-(Htarget + 8)) * (Mv * (1 + x)) :=
              mul_le_mul (hEf_hot x hx) (hv_le_Mv x hx) (abs_nonneg _) (Real.rpow_nonneg hP0.le _)
          _ = P ^ (-(Htarget + 8)) * Mv * (1 + x) := by ring)
    refine csSup_le (nonempty_Ici.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x0 ≤ x := mem_Ici.mp hx
    have h1 := hhm x hx'
    rw [Real.rpow_one, Real.rpow_one, mul_comm] at h1
    rw [div_le_iff₀ (by linarith only [hx0_1, hx'])]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by linarith only [hx0_1, hx']))
    have hu_x0 : |u x0| / (1 + x0) ≤ V_val * P :=
      (div_le_self (abs_nonneg _) (by linarith)).trans (hval_strip x0 ⟨by linarith, by linarith [inv_pos.mpr ha0]⟩).1
    have h2nd : 2 * (P ^ (-(Htarget + 8)) * Mv) / (lam - μ) ≤ 4 / (Ω₁ * P ^ 2) * P ^ (-(Htarget + 8)) * Mv := by
      have hpos_l : 0 < (1 / 2) * Ω₁ * P ^ 2 := by positivity
      calc 2 * (P ^ (-(Htarget + 8)) * Mv) / (lam - μ)
          ≤ 2 * (P ^ (-(Htarget + 8)) * Mv) / ((1 / 2) * Ω₁ * P ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) hpos_l hlam_mu_ge
        _ = 4 / (Ω₁ * P ^ 2) * P ^ (-(Htarget + 8)) * Mv := by ring
    exact max_le (le_trans hu_x0 (le_add_of_nonneg_right (by positivity)))
      (le_trans h2nd (le_add_of_nonneg_left (by positivity)))
  have hMv_sys : Mv ≤ V_val * P + (48 * ν⁻¹ / Ω₁) * Mu := by
    have hLEf_le : ∀ x ≥ x0, ν⁻¹ * E x * f x ≤ lam / 2 := fun x hx => by
      have h2 : P ^ (-(Htarget + 8)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
      have h3 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
      have h4 : (2 : ℝ) ≤ (3 / 8) * Ω₁ * P ^ 2 := by
        have : 16 * Ω₁⁻¹ ≤ P ^ 2 := by have := hΩ1_inv_P14.trans hP14_le; nlinarith only [this, hP1e8, inv_pos.mpr hΩ₁]
        have := mul_le_mul_of_nonneg_left this (show 0 ≤ Ω₁ / 4 by positivity)
        have e : Ω₁ / 4 * (16 * Ω₁⁻¹) = 4 := by field_simp [hΩ₁.ne']; ring
        linarith
      calc ν⁻¹ * E x * f x = ν⁻¹ * (E x * f x) := by ring
        _ ≤ 2 * 1 := mul_le_mul h3 ((hEf_hot x hx).trans h2)
            (mul_nonneg (hEf_pos x (by linarith)).2.le (hEf_pos x (by linarith)).1.le) (by norm_num)
        _ ≤ lam / 2 := by linarith
    have hhm := hotmax (x₁ := x0) (d := 1) (k := 1) (a := a) (lam := lam / 2) (Cy := Cφ) (k₀ := 1)
      (G := 6 * ν⁻¹ * P ^ 2 * Mu) (c := fun x => lam / 2 - ν⁻¹ * E x * f x) (y := v)
      (g := fun x => ν⁻¹ * E x * u x) (U := Set.univ) (by linarith) zero_lt_one le_rfl
      zero_le_one (by linarith) (by linarith [hlam_a4])
      (fun x hx => by linarith [hLEf_le x hx]) isOpen_univ (subset_univ _)
      (fun x _ => (hv_d x).differentiableAt) (fun x _ => by rw [hdv]; exact (hv1_d x).differentiableAt)
      (fun x hx => by rw [Real.rpow_one]; have := hCφ x (by linarith); linarith [abs_nonneg (u x), abs_nonneg (deriv u x), abs_nonneg (deriv v x)])
      (fun x hx => by have h := hode_v x (by linarith); unfold odeOp at h ⊢; ring_nf at h ⊢; exact h)
      (fun x hx => by
        rw [Real.rpow_one, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0),
          abs_of_pos (hEf_pos x (by linarith)).2]
        calc ν⁻¹ * E x * |u x| ≤ ν⁻¹ * (6 * P ^ 2) * (Mu * (1 + x)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hE_global x (by linarith)) (inv_nonneg.mpr hν0.le))
                (hu_le_Mu x hx) (abs_nonneg _) (by positivity)
          _ = 6 * ν⁻¹ * P ^ 2 * Mu * (1 + x) := by ring)
    refine csSup_le (nonempty_Ici.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x0 ≤ x := mem_Ici.mp hx
    have h1 := hhm x hx'
    rw [Real.rpow_one, Real.rpow_one, mul_comm] at h1
    rw [div_le_iff₀ (by linarith only [hx0_1, hx'])]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by linarith only [hx0_1, hx']))
    have hv_x0 : |v x0| / (1 + x0) ≤ V_val * P :=
      (div_le_self (abs_nonneg _) (by linarith)).trans (hval_strip x0 ⟨by linarith, by linarith [inv_pos.mpr ha0]⟩).2
    have h2nd : 2 * (6 * ν⁻¹ * P ^ 2 * Mu) / (lam / 2) ≤ (48 * ν⁻¹ / Ω₁) * Mu := by
      have hpos_l : 0 < (3 / 8) * Ω₁ * P ^ 2 := by positivity
      calc 2 * (6 * ν⁻¹ * P ^ 2 * Mu) / (lam / 2)
          ≤ 2 * (6 * ν⁻¹ * P ^ 2 * Mu) / ((3 / 8) * Ω₁ * P ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) hpos_l (by linarith)
        _ = (32 * ν⁻¹ / Ω₁) * Mu := by field_simp [hP0.ne', hΩ₁.ne']; ring
        _ ≤ (48 * ν⁻¹ / Ω₁) * Mu :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith [inv_pos.mpr hν0]) hΩ₁.le) hMu_nn
    exact max_le (le_trans hv_x0 (le_add_of_nonneg_right (by positivity)))
      (le_trans h2nd (le_add_of_nonneg_left (by positivity)))
  have hεC_half : (4 / (Ω₁ * P ^ 2) * P ^ (-(Htarget + 8))) * (48 * ν⁻¹ / Ω₁) ≤ 1 / 2 := by
    have hPpow : P ^ (-(Htarget + 8)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
    have h1 : 4 * (48 * ν⁻¹) * Ω₁⁻¹ * Ω₁⁻¹ ≤ P ^ 2 / 2 := by
      have hν2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
      have hΩ2 : 4 * Ω₁⁻¹ * (4 * Ω₁⁻¹) ≤ P ^ (1 / 2 : ℝ) :=
        (mul_le_mul hΩ1_inv_P14 hΩ1_inv_P14 (by positivity) (by positivity)).trans hP14_sq
      have h24 : 24 * P ^ (1 / 2 : ℝ) ≤ P ^ 2 / 2 := by nlinarith
      nlinarith [sq_nonneg Ω₁⁻¹]
    calc (4 / (Ω₁ * P ^ 2) * P ^ (-(Htarget + 8))) * (48 * ν⁻¹ / Ω₁)
        ≤ (4 / (Ω₁ * P ^ 2) * 1) * (48 * ν⁻¹ / Ω₁) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPpow (by positivity)) (by positivity)
      _ = (4 * (48 * ν⁻¹) * Ω₁⁻¹ * Ω₁⁻¹) / P ^ 2 := by field_simp [hΩ₁.ne', hP0.ne']
      _ ≤ (P ^ 2 / 2) / P ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
      _ = 1 / 2 := by field_simp [hP0.ne']
  obtain ⟨hMu_bd, hMv_bd⟩ := fast_hot_system (by positivity) (by positivity) hεC_half hMu_nn hMu_sys hMv_sys
  have hε1 : 4 / (Ω₁ * P ^ 2) * P ^ (-(Htarget + 8)) ≤ 1 := by
    have hPpow : P ^ (-(Htarget + 8)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
    have h1 : 4 * Ω₁⁻¹ ≤ P ^ 2 / 2 := by nlinarith [hΩ1_inv_P14, hP14_le]
    calc 4 / (Ω₁ * P ^ 2) * P ^ (-(Htarget + 8))
        ≤ 4 / (Ω₁ * P ^ 2) * 1 := mul_le_mul_of_nonneg_left hPpow (by positivity)
      _ = (4 * Ω₁⁻¹) / P ^ 2 := by field_simp [hΩ₁.ne', hP0.ne']
      _ ≤ (P ^ 2 / 2) / P ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
      _ = 1 / 2 := by field_simp [hP0.ne']
      _ ≤ 1 := by norm_num
  intro x hx
  by_cases hx0_le : x ≤ x0
  · obtain ⟨hu_s, hv_s⟩ := hval_strip x ⟨hx, by linarith only [hx0_le, inv_pos.mpr ha0]⟩
    rw [hH_eq]
    have hpos_f : 0 ≤ 96 * ν⁻¹ / Ω₁ := by positivity
    have hVP : 0 ≤ V_val * P := mul_nonneg hV0 hP0.le
    have h1 : 2 * (V_val * P) ≤ 6 * (1 + 96 * ν⁻¹ / Ω₁) * (V_val * P) := by nlinarith only [hpos_f, hVP]
    have h2 : 6 * (1 + 96 * ν⁻¹ / Ω₁) * (V_val * P) ≤ 6 * (1 + 96 * ν⁻¹ / Ω₁) * (V_val * P) * (1 + x) :=
      le_mul_of_one_le_right (by positivity) (by linarith only [hx])
    have heq : 6 * (1 + 96 * ν⁻¹ / Ω₁) * V_val * P * (1 + x) = 6 * (1 + 96 * ν⁻¹ / Ω₁) * (V_val * P) * (1 + x) := by ring
    rw [heq]; linarith only [hu_s, hv_s, h1, h2]
  · push Not at hx0_le
    have hu_x := hu_le_Mu x hx0_le.le
    have hv_x := hv_le_Mv x hx0_le.le
    have hsum_M : Mu + Mv ≤ H_val * P := by
      rw [hH_eq]
      have hVP : 0 ≤ V_val * P := mul_nonneg hV0 hP0.le
      have hεV : 4 / (Ω₁ * P ^ 2) * P ^ (-(Htarget + 8)) * (V_val * P) ≤ V_val * P := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hε1 hVP
      have hMu4 : Mu ≤ 4 * (V_val * P) := by linarith only [hMu_bd, hεV]
      have hMv_s : Mv ≤ V_val * P + 2 * (48 * ν⁻¹ / Ω₁) * (2 * (V_val * P)) := by
        nlinarith only [hMv_bd, hεV, show (0 : ℝ) ≤ 48 * ν⁻¹ / Ω₁ by positivity]
      have heq1 : 6 * (1 + 96 * ν⁻¹ / Ω₁) * V_val * P = 6 * (V_val * P) + 6 * (96 * ν⁻¹ / Ω₁ * (V_val * P)) := by ring
      have heq2 : 2 * (48 * ν⁻¹ / Ω₁) * (2 * (V_val * P)) = 2 * (96 * ν⁻¹ / Ω₁ * (V_val * P)) := by ring
      rw [heq1]; rw [heq2] at hMv_s
      have hnn : 0 ≤ 96 * ν⁻¹ / Ω₁ * (V_val * P) := by positivity
      linarith only [hMu4, hMv_s, hVP, hnn]
    calc |u x| + |v x| ≤ (Mu + Mv) * (1 + x) := by linarith
      _ ≤ (H_val * P) * (1 + x) := mul_le_mul_of_nonneg_right hsum_M (by linarith)

set_option maxHeartbeats 800000 in
/-- Steps 4–5 of `uc8:fastcol`: Landau interpolation on `[0, 3]` and flux tail bound on `[1, ∞)`
for `u1 = deriv u` and `v1 = deriv v`. -/
private lemma fastcol_deriv_bounds {ν a P μ lam Ω₁ H_val D3_val Dg_val : ℝ}
    {E f u u1 u2 v v1 v2 : ℝ → ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P)
    (hμ0 : 0 < μ) (hΩ₁ : 0 < Ω₁) (hH0 : 0 < H_val)
    (hD3_eq : D3_val = 80 * ν⁻¹ * (3 * Ω₁ + 30) * H_val)
    (hDg_eq : Dg_val = 16 * ν⁻¹ * (3 * Ω₁ + 30) * H_val)
    (hlam_mu_ge : (1 / 2) * Ω₁ * P ^ 2 ≤ lam - μ) (hlam_hi : lam ≤ 2 * Ω₁ * P ^ 2)
    (h6νa_P : 6 * ν⁻¹ * a ≤ P)
    (hEc : ContinuousOn E (Ici 0)) (hfc : ContinuousOn f (Ici 0))
    (hEf_pos : ∀ x ≥ 0, 0 < f x ∧ 0 < E x)
    (hE_global : ∀ x ≥ 0, E x ≤ 6 * P ^ 2)
    (hEf_global : ∀ x ≥ 0, E x * f x ≤ 10 * P ^ 2)
    (hu_d : ∀ x, HasDerivAt u (u1 x) x) (hu1_d : ∀ x, HasDerivAt u1 (u2 x) x)
    (hv_d : ∀ x, HasDerivAt v (v1 x) x) (hv1_d : ∀ x, HasDerivAt v1 (v2 x) x)
    (hu1_c : Continuous u1) (hv1_c : Continuous v1)
    (pu : PolyGrowth u) (pv : PolyGrowth v) (pu1 : PolyGrowth u1) (pv1 : PolyGrowth v1)
    (pE : PolyGrowth E) (pEf : PolyGrowth (fun x => E x * f x))
    (hode1 : ∀ x ≥ 0, lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + E x * (u x + f x * v x) = 0)
    (hode2 : ∀ x ≥ 0, lam * v x - (v2 x - a * x * v1 x) - ν⁻¹ * E x * (u x + f x * v x) = 0)
    (hval_global : ∀ x ≥ 0, |u x| + |v x| ≤ H_val * P * (1 + x)) :
    (∀ x ∈ Icc (0 : ℝ) 3, |u1 x| + |v1 x| ≤ D3_val * P ^ 2) ∧
    (∀ x ≥ 0, |u1 x| + |v1 x| ≤ Dg_val * P ^ 3 * (1 + x)) := by
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have ha0 : 0 < a := by linarith only [ha1]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hP0 : 0 < P := by linarith only [hP1]
  have hlam_pos : 0 < lam := by
    have hpos : 0 < (1 / 2) * Ω₁ * P ^ 2 := by positivity
    linarith only [hlam_mu_ge, hμ0, hpos]
  have hν1_le : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν1.le
  have huc : ContinuousOn u (Ici 0) := fun t _ => (hu_d t).continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (Ici 0) := fun t _ => (hv_d t).continuousAt.continuousWithinAt
  have hderiv_3 : ∀ x ∈ Icc (0 : ℝ) 3, |u1 x| + |v1 x| ≤ D3_val * P ^ 2 := by
    set Su' : ℝ := sSup ((fun t => |u1 t|) '' Icc 0 3)
    set Sv' : ℝ := sSup ((fun t => |v1 t|) '' Icc 0 3)
    have hSu_bdd : BddAbove ((fun t => |u1 t|) '' Icc 0 3) :=
      (isCompact_Icc.image_of_continuousOn hu1_c.abs.continuousOn).bddAbove
    have hSv_bdd : BddAbove ((fun t => |v1 t|) '' Icc 0 3) :=
      (isCompact_Icc.image_of_continuousOn hv1_c.abs.continuousOn).bddAbove
    have hSu_nn : 0 ≤ Su' := Real.sSup_nonneg fun _ ⟨_, _, h⟩ => h ▸ abs_nonneg _
    have hSv_nn : 0 ≤ Sv' := Real.sSup_nonneg fun _ ⟨_, _, h⟩ => h ▸ abs_nonneg _
    have hu1_le_S : ∀ t ∈ Icc (0 : ℝ) 3, |u1 t| ≤ Su' := fun t ht => le_csSup hSu_bdd ⟨t, ht, rfl⟩
    have hv1_le_S : ∀ t ∈ Icc (0 : ℝ) 3, |v1 t| ≤ Sv' := fun t ht => le_csSup hSv_bdd ⟨t, ht, rfl⟩
    have hu2_3 : ∀ t ∈ Icc (0 : ℝ) 3, |u2 t| ≤ ν⁻¹ * (3 * a * Su' + (2 * Ω₁ + 17) * 4 * H_val * P ^ 3) := by
      intro t ht
      have hode_t := hode1 t ht.1
      have heq : u2 t = ν⁻¹ * (a * t * u1 t + (lam - μ + E t) * u t + E t * f t * v t) := by
        have : ν * u2 t = a * t * u1 t + (lam - μ + E t) * u t + E t * f t * v t := by linarith only [hode_t]
        rw [← this]; field_simp [hν0.ne']
      rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hν0)]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hν0.le)
      have hval := hval_global t ht.1
      have hu_t : |u t| ≤ 4 * H_val * P := by
        have h1 := le_trans (le_add_of_nonneg_right (abs_nonneg (v t))) hval
        nlinarith only [h1, ht.2, mul_pos hH0 hP0]
      have hv_t : |v t| ≤ 4 * H_val * P := by
        have h1 := le_trans (le_add_of_nonneg_left (abs_nonneg (u t))) hval
        nlinarith only [h1, ht.2, mul_pos hH0 hP0]
      have h1 : |a * t * u1 t| ≤ 3 * a * Su' := by
        rw [abs_mul, abs_mul, abs_of_pos ha0, abs_of_nonneg ht.1]
        calc a * t * |u1 t| ≤ a * 3 * Su' := mul_le_mul (mul_le_mul_of_nonneg_left ht.2 ha0.le)
              (hu1_le_S t ht) (abs_nonneg _) (by positivity)
          _ = 3 * a * Su' := by ring
      have h2 : |(lam - μ + E t) * u t| ≤ (2 * Ω₁ + 6) * P ^ 2 * (4 * H_val * P) := by
        have hpos_c : 0 ≤ lam - μ + E t := by
          have : 0 ≤ (1 / 2) * Ω₁ * P ^ 2 := by positivity
          linarith only [hlam_mu_ge, (hEf_pos t ht.1).2, this]
        rw [abs_mul, abs_of_nonneg hpos_c]
        exact mul_le_mul (by linarith only [hlam_hi, hE_global t ht.1, hμ0]) hu_t (abs_nonneg _) (by positivity)
      have h3 : |E t * f t * v t| ≤ (10 * P ^ 2) * (4 * H_val * P) := by
        rw [abs_mul, abs_of_pos (mul_pos (hEf_pos t ht.1).2 (hEf_pos t ht.1).1)]
        exact mul_le_mul (hEf_global t ht.1) hv_t (abs_nonneg _) (by positivity)
      have htri : |a * t * u1 t + (lam - μ + E t) * u t + E t * f t * v t| ≤
          |a * t * u1 t| + |(lam - μ + E t) * u t| + |E t * f t * v t| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hHP3 : 0 ≤ H_val * P ^ 3 := by positivity
      linarith only [htri, h1, h2, h3, hHP3]
    have hv2_3 : ∀ t ∈ Icc (0 : ℝ) 3, |v2 t| ≤ 3 * a * Sv' + ν⁻¹ * (2 * Ω₁ + 17) * 4 * H_val * P ^ 3 := by
      intro t ht
      have hode_t := hode2 t ht.1
      have heq : v2 t = a * t * v1 t + lam * v t - ν⁻¹ * E t * u t - ν⁻¹ * (E t * f t) * v t := by linarith only [hode_t]
      rw [heq]
      have hval := hval_global t ht.1
      have hu_t : |u t| ≤ 4 * H_val * P := by
        have h1 := le_trans (le_add_of_nonneg_right (abs_nonneg (v t))) hval
        nlinarith only [h1, ht.2, mul_pos hH0 hP0]
      have hv_t : |v t| ≤ 4 * H_val * P := by
        have h1 := le_trans (le_add_of_nonneg_left (abs_nonneg (u t))) hval
        nlinarith only [h1, ht.2, mul_pos hH0 hP0]
      have h1 : |a * t * v1 t| ≤ 3 * a * Sv' := by
        rw [abs_mul, abs_mul, abs_of_pos ha0, abs_of_nonneg ht.1]
        calc a * t * |v1 t| ≤ a * 3 * Sv' := mul_le_mul (mul_le_mul_of_nonneg_left ht.2 ha0.le)
              (hv1_le_S t ht) (abs_nonneg _) (by positivity)
          _ = 3 * a * Sv' := by ring
      have h2 : |lam * v t| ≤ (2 * Ω₁ * P ^ 2) * (4 * H_val * P) := by
        rw [abs_mul, abs_of_pos hlam_pos]; exact mul_le_mul hlam_hi hv_t (abs_nonneg _) (by positivity)
      have h3 : |ν⁻¹ * E t * u t| ≤ (ν⁻¹ * (6 * P ^ 2)) * (4 * H_val * P) := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_pos (hEf_pos t ht.1).2]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hE_global t ht.1) (inv_nonneg.mpr hν0.le))
          hu_t (abs_nonneg _) (by positivity)
      have h4 : |ν⁻¹ * (E t * f t) * v t| ≤ (ν⁻¹ * (10 * P ^ 2)) * (4 * H_val * P) := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0),
          abs_of_pos (mul_pos (hEf_pos t ht.1).2 (hEf_pos t ht.1).1)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hEf_global t ht.1) (inv_nonneg.mpr hν0.le))
          hv_t (abs_nonneg _) (by positivity)
      have htri : ∀ a1 a2 a3 a4 : ℝ, |a1 + a2 - a3 - a4| ≤ |a1| + |a2| + |a3| + |a4| := fun a1 a2 a3 a4 => by
        have h_1 := abs_sub (a1 + a2 - a3) a4; have h_2 := abs_sub (a1 + a2) a3; have h_3 := abs_add_le a1 a2
        linarith only [h_1, h_2, h_3]
      have hlam_ν : 2 * Ω₁ * P ^ 2 * (4 * H_val * P) ≤ ν⁻¹ * (2 * Ω₁ * P ^ 2 * (4 * H_val * P)) :=
        le_mul_of_one_le_left (by positivity) hν1_le
      have htr := htri (a * t * v1 t) (lam * v t) (ν⁻¹ * E t * u t) (ν⁻¹ * (E t * f t) * v t)
      have hnn : 0 ≤ ν⁻¹ * H_val * P ^ 3 := by positivity
      linarith only [htr, h1, h2, h3, h4, hlam_ν, hnn]
    have hlandau_3 : ∀ (y y1 y2 : ℝ → ℝ) (M0 M2 : ℝ),
        (∀ t, HasDerivAt y (y1 t) t) → (∀ t, HasDerivAt y1 (y2 t) t) →
        (∀ t ∈ Icc (0 : ℝ) 3, |y t| ≤ M0) → (∀ t ∈ Icc (0 : ℝ) 3, |y2 t| ≤ M2) →
        ∀ x ∈ Icc (0 : ℝ) 3, |y1 x| ≤ 2 * M0 * P + P⁻¹ * M2 := by
      intro y y1 y2 M0 M2 hy hy1 hM0 hM2 x hx
      by_cases hx2 : x ≤ 2
      · have h := landau_interpolation (x := x) (h := P⁻¹) (M0 := M0) (M2 := M2) (inv_pos.mpr hP0)
          hy hy1 (fun t ht => hM0 t ⟨by linarith only [hx.1, ht.1], by linarith only [hx2, ht.2, inv_le_one_of_one_le₀ hP1]⟩)
          (fun t ht => hM2 t ⟨by linarith only [hx.1, ht.1], by linarith only [hx2, ht.2, inv_le_one_of_one_le₀ hP1]⟩)
        rwa [div_inv_eq_mul] at h
      · push Not at hx2
        have hny : ∀ t, HasDerivAt (fun s => y (-s)) (-y1 (-t)) t := fun t =>
          ((hy (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
        have hny1 : ∀ t, HasDerivAt (fun s => -y1 (-s)) (y2 (-t)) t := fun t =>
          (((hy1 (-t)).comp t (hasDerivAt_neg t)).neg).congr_deriv (by ring)
        have h := landau_interpolation (x := -x) (h := P⁻¹) (M0 := M0) (M2 := M2) (inv_pos.mpr hP0)
          hny hny1
          (fun t ht => hM0 (-t) ⟨by linarith only [hx2, ht.2, inv_le_one_of_one_le₀ hP1], by linarith only [hx.2, ht.1]⟩)
          (fun t ht => hM2 (-t) ⟨by linarith only [hx2, ht.2, inv_le_one_of_one_le₀ hP1], by linarith only [hx.2, ht.1]⟩)
        rw [neg_neg, abs_neg, div_inv_eq_mul] at h; exact h
    have ha3_half : 3 * ν⁻¹ * a / P ≤ 1 / 2 := by rw [div_le_iff₀ hP0]; linarith only [h6νa_P]
    have hSu_le : Su' ≤ 2 * (8 * H_val * P ^ 2 + ν⁻¹ * (2 * Ω₁ + 17) * 4 * H_val * P ^ 2) := by
      have h1 : Su' ≤ 8 * H_val * P ^ 2 + P⁻¹ * (ν⁻¹ * (3 * a * Su' + (2 * Ω₁ + 17) * 4 * H_val * P ^ 3)) := by
        refine csSup_le ((nonempty_Icc.mpr (by norm_num)).image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have h2 := hlandau_3 u u1 u2 (4 * H_val * P)
          (ν⁻¹ * (3 * a * Su' + (2 * Ω₁ + 17) * 4 * H_val * P ^ 3)) hu_d hu1_d
          (fun t ht => by
            have hvt := le_trans (le_add_of_nonneg_right (abs_nonneg (v t))) (hval_global t ht.1)
            nlinarith only [hvt, ht.2, mul_pos hH0 hP0])
          hu2_3 x hx
        linarith only [h2]
      have h2 : P⁻¹ * (ν⁻¹ * (3 * a * Su' + (2 * Ω₁ + 17) * 4 * H_val * P ^ 3)) =
          (3 * ν⁻¹ * a / P) * Su' + ν⁻¹ * (2 * Ω₁ + 17) * 4 * H_val * P ^ 2 := by
        field_simp [hP0.ne']
      rw [h2] at h1
      have h3 : (3 * ν⁻¹ * a / P) * Su' ≤ (1 / 2) * Su' := mul_le_mul_of_nonneg_right ha3_half hSu_nn
      linarith only [h1, h3]
    have hSv_le : Sv' ≤ 2 * (8 * H_val * P ^ 2 + ν⁻¹ * (2 * Ω₁ + 17) * 4 * H_val * P ^ 2) := by
      have h1 : Sv' ≤ 8 * H_val * P ^ 2 + P⁻¹ * (3 * a * Sv' + ν⁻¹ * (2 * Ω₁ + 17) * 4 * H_val * P ^ 3) := by
        refine csSup_le ((nonempty_Icc.mpr (by norm_num)).image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have h2 := hlandau_3 v v1 v2 (4 * H_val * P)
          (3 * a * Sv' + ν⁻¹ * (2 * Ω₁ + 17) * 4 * H_val * P ^ 3) hv_d hv1_d
          (fun t ht => by
            have hut := le_trans (le_add_of_nonneg_left (abs_nonneg (u t))) (hval_global t ht.1)
            nlinarith only [hut, ht.2, mul_pos hH0 hP0])
          hv2_3 x hx
        linarith only [h2]
      have h2 : P⁻¹ * (3 * a * Sv' + ν⁻¹ * (2 * Ω₁ + 17) * 4 * H_val * P ^ 3) =
          (3 * a / P) * Sv' + ν⁻¹ * (2 * Ω₁ + 17) * 4 * H_val * P ^ 2 := by
        field_simp [hP0.ne']
      rw [h2] at h1
      have h3a : 3 * a / P ≤ 1 / 2 :=
        (div_le_div_of_nonneg_right (by nlinarith only [ha0, hν1_le]) hP0.le).trans ha3_half
      have h3 : (3 * a / P) * Sv' ≤ (1 / 2) * Sv' := mul_le_mul_of_nonneg_right h3a hSv_nn
      linarith only [h1, h3]
    intro x hx
    rw [hD3_eq]
    have hux := hu1_le_S x hx; have hvx := hv1_le_S x hx
    have hHP2 : 0 ≤ H_val * P ^ 2 := by positivity
    have hΩHP2 : 0 ≤ ν⁻¹ * Ω₁ * (H_val * P ^ 2) := by positivity
    have hνHP2 : H_val * P ^ 2 ≤ ν⁻¹ * (H_val * P ^ 2) := le_mul_of_one_le_left hHP2 hν1_le
    linarith only [hux, hvx, hSu_le, hSv_le, hHP2, hΩHP2, hνHP2]
  refine ⟨hderiv_3, fun x hx => ?_⟩
  by_cases hx1 : x ≤ 1
  · have h3 := hderiv_3 x ⟨hx, by linarith only [hx1]⟩
    rw [hD3_eq] at h3; rw [hDg_eq]
    have h5P : 5 * P ^ 2 ≤ P ^ 3 := by
      have : 5 ≤ P := by linarith only [hP1e8]
      nlinarith only [this, sq_nonneg P]
    have hpos_c : 0 ≤ 16 * ν⁻¹ * (3 * Ω₁ + 30) * H_val := by positivity
    have h1 := mul_le_mul_of_nonneg_left h5P hpos_c
    have h2 : 16 * ν⁻¹ * (3 * Ω₁ + 30) * H_val * P ^ 3 ≤ 16 * ν⁻¹ * (3 * Ω₁ + 30) * H_val * P ^ 3 * (1 + x) :=
      le_mul_of_one_le_right (by positivity) (by linarith only [hx])
    linarith only [h3, h1, h2]
  · push Not at hx1
    have hflux_u := flux_tail_of_poly (d := ν) (a := a) (lam := lam - μ) (x := x)
      (y := u) (y1 := u1) (y2 := u2) (g := fun t => -(E t * u t + E t * f t * v t))
      hν0 ha0 (by linarith only [hx1]) (fun t _ => hu_d t) (fun t _ => hu1_d t)
      (fun t ht => by have := hode1 t ht; linarith only [this])
      (((hEc.mul huc).add ((hEc.mul hfc).mul hvc)).neg)
      pu pu1 ((pE.mul pu).add (pEf.mul pv) |>.neg)
    have hflux_v := flux_tail_of_poly (d := 1) (a := a) (lam := lam) (x := x)
      (y := v) (y1 := v1) (y2 := v2) (g := fun t => ν⁻¹ * (E t * u t + E t * f t * v t))
      one_pos ha0 (by linarith only [hx1]) (fun t _ => hv_d t) (fun t _ => hv1_d t)
      (fun t ht => by have := hode2 t ht; linarith only [this])
      (continuousOn_const.mul ((hEc.mul huc).add ((hEc.mul hfc).mul hvc)))
      pv pv1 (((pE.mul pu).add (pEf.mul pv)).const_mul ν⁻¹)
    have hu1_x := flux_deriv_bound (d := ν) (a := a) (κ' := 1) (α := 0) (x := x)
      (K₁ := 0) (K₂ := (2 * Ω₁ + 17) * H_val * P ^ 3) (y'x := u1 x)
      (g := fun t => (lam - μ) * u t - -(E t * u t + E t * f t * v t))
      hν0 ha0 one_pos (by linarith only [hx1]) (by nlinarith only [ha5, hx1, hν1])
      (((continuousOn_const.mul huc).sub (((hEc.mul huc).add ((hEc.mul hfc).mul hvc)).neg)).mono
        fun t ht => mem_Ici.mpr (by linarith only [hx1, mem_Ici.mp ht]))
      le_rfl (by positivity)
      (fun t ht => by
        rw [zero_mul, zero_add]
        have ht0 : 0 ≤ t := by linarith only [hx1, ht]
        have hval := hval_global t ht0
        have hu_t : |u t| ≤ H_val * P * (1 + t) := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hval
        have hv_t : |v t| ≤ H_val * P * (1 + t) := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hval
        have heq : (lam - μ) * u t - -(E t * u t + E t * f t * v t) = (lam - μ + E t) * u t + E t * f t * v t := by ring
        rw [heq]
        have h1 : |(lam - μ + E t) * u t| ≤ (2 * Ω₁ + 6) * P ^ 2 * (H_val * P * (1 + t)) := by
          have hpos_c : 0 ≤ lam - μ + E t := by
            have : 0 ≤ (1 / 2) * Ω₁ * P ^ 2 := by positivity
            linarith only [hlam_mu_ge, (hEf_pos t ht0).2, this]
          rw [abs_mul, abs_of_nonneg hpos_c]
          exact mul_le_mul (by linarith only [hlam_hi, hE_global t ht0, hμ0]) hu_t (abs_nonneg _) (by positivity)
        have h2 : |E t * f t * v t| ≤ 10 * P ^ 2 * (H_val * P * (1 + t)) := by
          rw [abs_mul, abs_of_pos (mul_pos (hEf_pos t ht0).2 (hEf_pos t ht0).1)]
          exact mul_le_mul (hEf_global t ht0) hv_t (abs_nonneg _) (by positivity)
        have hnn : 0 ≤ H_val * P ^ 3 * (1 + t) := by positivity
        exact (abs_add_le _ _).trans (by linarith only [h1, h2, hnn]))
      hflux_u
    have hv1_x := flux_deriv_bound (d := 1) (a := a) (κ' := 1) (α := 0) (x := x)
      (K₁ := 0) (K₂ := ν⁻¹ * (2 * Ω₁ + 17) * H_val * P ^ 3) (y'x := v1 x)
      (g := fun t => lam * v t - ν⁻¹ * (E t * u t + E t * f t * v t))
      one_pos ha0 one_pos (by linarith only [hx1]) (by nlinarith only [ha5, hx1])
      (((continuousOn_const.mul hvc).sub (continuousOn_const.mul ((hEc.mul huc).add ((hEc.mul hfc).mul hvc)))).mono
        fun t ht => mem_Ici.mpr (by linarith only [hx1, mem_Ici.mp ht]))
      le_rfl (by positivity)
      (fun t ht => by
        rw [zero_mul, zero_add]
        have ht0 : 0 ≤ t := by linarith only [hx1, ht]
        have hval := hval_global t ht0
        have hu_t : |u t| ≤ H_val * P * (1 + t) := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hval
        have hv_t : |v t| ≤ H_val * P * (1 + t) := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hval
        have heq : lam * v t - ν⁻¹ * (E t * u t + E t * f t * v t) = lam * v t - ν⁻¹ * E t * u t - ν⁻¹ * (E t * f t) * v t := by ring
        rw [heq]
        have h1 : |lam * v t| ≤ 2 * Ω₁ * P ^ 2 * (H_val * P * (1 + t)) := by
          rw [abs_mul, abs_of_pos hlam_pos]; exact mul_le_mul hlam_hi hv_t (abs_nonneg _) (by positivity)
        have h2 : |ν⁻¹ * E t * u t| ≤ ν⁻¹ * (6 * P ^ 2) * (H_val * P * (1 + t)) := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_pos (hEf_pos t ht0).2]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hE_global t ht0) (inv_nonneg.mpr hν0.le)) hu_t (abs_nonneg _) (by positivity)
        have h3 : |ν⁻¹ * (E t * f t) * v t| ≤ ν⁻¹ * (10 * P ^ 2) * (H_val * P * (1 + t)) := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0),
            abs_of_pos (mul_pos (hEf_pos t ht0).2 (hEf_pos t ht0).1)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hEf_global t ht0) (inv_nonneg.mpr hν0.le)) hv_t (abs_nonneg _) (by positivity)
        have htri : ∀ a1 a2 a3 : ℝ, |a1 - a2 - a3| ≤ |a1| + |a2| + |a3| := fun a1 a2 a3 => by
          have h_1 := abs_sub (a1 - a2) a3; have h_2 := abs_sub a1 a2; linarith only [h_1, h_2]
        have htr := htri (lam * v t) (ν⁻¹ * E t * u t) (ν⁻¹ * (E t * f t) * v t)
        have hlam_ν : 2 * Ω₁ * P ^ 2 * (H_val * P * (1 + t)) ≤ ν⁻¹ * (2 * Ω₁ * P ^ 2 * (H_val * P * (1 + t))) :=
          le_mul_of_one_le_left (by positivity) hν1_le
        have hnn : 0 ≤ ν⁻¹ * H_val * P ^ 3 * (1 + t) := by positivity
        linarith only [htr, h1, h2, h3, hlam_ν, hnn])
      hflux_v
    simp only [zero_mul, zero_div, zero_add] at hu1_x hv1_x
    have hax : 1 ≤ a * x := by nlinarith only [ha1, hx1]
    have hdiv_u : (2 * Ω₁ + 17) * H_val * P ^ 3 * (2 * (1 + x) * ν / (a * x)) / ν ≤
        2 * (2 * Ω₁ + 17) * H_val * P ^ 3 * (1 + x) := by
      have e : (2 * Ω₁ + 17) * H_val * P ^ 3 * (2 * (1 + x) * ν / (a * x)) / ν =
          2 * (2 * Ω₁ + 17) * H_val * P ^ 3 * (1 + x) / (a * x) := by field_simp [hν0.ne']
      rw [e]; exact div_le_self (by positivity) hax
    have hdiv_v : ν⁻¹ * (2 * Ω₁ + 17) * H_val * P ^ 3 * (2 * (1 + x) * 1 / (a * x)) / 1 ≤
        2 * ν⁻¹ * (2 * Ω₁ + 17) * H_val * P ^ 3 * (1 + x) := by
      have e : ν⁻¹ * (2 * Ω₁ + 17) * H_val * P ^ 3 * (2 * (1 + x) * 1 / (a * x)) / 1 =
          2 * ν⁻¹ * (2 * Ω₁ + 17) * H_val * P ^ 3 * (1 + x) / (a * x) := by ring
      rw [e]; exact div_le_self (by positivity) hax
    rw [hDg_eq]
    have hu_b := hu1_x.trans hdiv_u
    have hv_b := hv1_x.trans hdiv_v
    have hbase : 0 ≤ (2 * Ω₁ + 17) * H_val * P ^ 3 * (1 + x) := by positivity
    have hbase_ν : (2 * Ω₁ + 17) * H_val * P ^ 3 * (1 + x) ≤ ν⁻¹ * ((2 * Ω₁ + 17) * H_val * P ^ 3 * (1 + x)) :=
      le_mul_of_one_le_left hbase hν1_le
    have hΩ_nn : 0 ≤ ν⁻¹ * Ω₁ * H_val * P ^ 3 * (1 + x) := by positivity
    have hH_nn : 0 ≤ ν⁻¹ * H_val * P ^ 3 * (1 + x) := by positivity
    linarith only [hu_b, hv_b, hbase_ν, hΩ_nn, hH_nn]

/-- Step 6 of `uc8:fastcol`: fuel tail `|u x| + |u1 x| ≤ P ^ (-Htarget) * (1 + x)` for
`x ≥ cutPoint Kf P` via `FastLocHot.hot_comparison`, `ElementaryTools.hotmax`, and
`FastLocHot.flux_deriv_bound`. -/
private lemma fastcol_fuel_tail {ν a P μ lam Ω₁ c₂ K0bar Kf Htarget H_val Cφ : ℝ}
    {E f u u1 u2 v v1 : ℝ → ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P)
    (hμ0 : 0 < μ) (hΩ₁ : 0 < Ω₁) (hc₂_pos : 0 < c₂) (hνc₂_sq : ν * c₂ ^ 2 = Ω₁ / 32)
    (hHt : 0 ≤ Htarget) (hKf_eq : Kf = K0bar + (Htarget + 8) / c₂ + 2)
    (hH0 : 0 ≤ H_val) (hlogP0 : 0 < Real.log P) (hlogPa : Real.log P ≤ a)
    (hlam_mu_ge : (1 / 2) * Ω₁ * P ^ 2 ≤ lam - μ) (hlam_a8 : a / 8 ≤ lam - μ)
    (hlam_hi : lam ≤ 2 * Ω₁ * P ^ 2)
    (hx0_1 : 1 ≤ cutPoint K0bar P) (hx0_2 : cutPoint K0bar P ≤ 2)
    (hX1_10 : 10 ≤ Ω₁ * P / (32 * a * c₂)) (hKf_2 : cutPoint Kf P ≤ 2)
    (h32νc2 : 32 * ν * c₂ * Ω₁⁻¹ ≤ P)
    (hH_P14 : H_val ≤ P ^ (1 / 4 : ℝ)) (hΩ1_inv_P14 : 4 * Ω₁⁻¹ ≤ P ^ (1 / 4 : ℝ))
    (h64Ht : 64 * (Htarget + 8) * Ω₁⁻¹ * a ^ 2 ≤ P ^ 2)
    (h4Ω7 : 4 * (2 * Ω₁ + 7) ≤ P ^ 2) (h9_P14 : (9 : ℝ) ≤ P ^ (1 / 4 : ℝ))
    (hP14_sq : P ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ) ≤ P ^ (1 / 2 : ℝ))
    (hP12_le : P ^ (1 / 2 : ℝ) ≤ P) (hP14_le : P ^ (1 / 4 : ℝ) ≤ P)
    (hEc : ContinuousOn E (Ici 0)) (hfc : ContinuousOn f (Ici 0))
    (hEf_pos : ∀ x ≥ 0, 0 < f x ∧ 0 < E x)
    (hE_global : ∀ x ≥ 0, E x ≤ 6 * P ^ 2)
    (hEf_hot : ∀ x ≥ cutPoint K0bar P, E x * f x ≤ P ^ (-(Htarget + 8)))
    (hu_d : ∀ x, HasDerivAt u (u1 x) x) (hu1_d : ∀ x, HasDerivAt u1 (u2 x) x)
    (hv_d : ∀ x, HasDerivAt v (v1 x) x)
    (hCφ : ∀ x ≥ 0, |u x| + |v x| + |deriv u x| + |deriv v x| ≤ Cφ * (1 + x))
    (pu : PolyGrowth u) (pv : PolyGrowth v) (pu1 : PolyGrowth u1)
    (pE : PolyGrowth E) (pEf : PolyGrowth (fun x => E x * f x))
    (hode_u : ∀ x ≥ 0, odeOp ν (fun t => a * t) (fun t => lam - μ + E t) u x = -(E x * f x * v x))
    (hode1 : ∀ x ≥ 0, lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + E x * (u x + f x * v x) = 0)
    (hval_global : ∀ x ≥ 0, |u x| + |v x| ≤ H_val * P * (1 + x)) :
    ∀ x ≥ cutPoint Kf P, |u x| + |u1 x| ≤ P ^ (-Htarget) * (1 + x) := by
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hdu : deriv u = u1 := funext fun x => (hu_d x).deriv
  set x0 := cutPoint K0bar P
  set κ : ℝ := c₂ * P
  set X1 : ℝ := Ω₁ * P / (32 * a * c₂)
  set lam_u : ℝ := (1 / 2) * Ω₁ * P ^ 2
  have hκ_pos : 0 < κ := by positivity
  have hKf_le_X1h : cutPoint Kf P ≤ X1 / 2 := by linarith
  have hx0_le_Kf : x0 ≤ cutPoint Kf P :=
    cutPoint_mono hP1 (by rw [hKf_eq]; linarith [show 0 ≤ (Htarget + 8) / c₂ + 2 by positivity])
  set δu : ℝ := 2 * (P ^ (-(Htarget + 8)) * (H_val * P)) / lam_u
  have hcomp : ∀ x ∈ Icc x0 X1, |u x| ≤ hotBarrier (3 * H_val * P) (H_val * P) δu κ x0 X1 x := by
    refine hot_comparison (d := ν) (a := a) (lam := lam_u) (κ := κ) (α := x0) (β := X1)
      (A := 3 * H_val * P) (B := H_val * P) (δ := δu)
      (c := fun x => lam - μ + E x) (y := u) (g := fun x => -(E x * f x * v x)) (U := Set.univ)
      hν0.le ha0.le hκ_pos.le (by positivity) (by linarith) (by linarith)
      (fun x hx => by linarith [(hEf_pos x (by linarith [hx.1])).2])
      (by show 8 * (ν * (c₂ * P) ^ 2) ≤ (1 / 2) * Ω₁ * P ^ 2
          have e : 8 * (ν * (c₂ * P) ^ 2) = 8 * (ν * c₂ ^ 2) * P ^ 2 := by ring
          rw [e, hνc₂_sq]; nlinarith only [hΩ₁, sq_nonneg P])
      (by show 16 * (ν * (c₂ * P)) ≤ (1 / 2) * Ω₁ * P ^ 2
          have := mul_le_mul_of_nonneg_left h32νc2 (show 0 ≤ Ω₁ / 2 * P by positivity)
          have e : Ω₁ / 2 * P * (32 * ν * c₂ * Ω₁⁻¹) = 16 * (ν * (c₂ * P)) := by field_simp [hΩ₁.ne']; ring
          linarith)
      (by show 8 * (a * (Ω₁ * P / (32 * a * c₂)) * (c₂ * P)) ≤ (1 / 2) * Ω₁ * P ^ 2
          have e : 8 * (a * (Ω₁ * P / (32 * a * c₂)) * (c₂ * P)) = (1 / 4) * Ω₁ * P ^ 2 := by
            field_simp [ha0.ne', hc₂_pos.ne']; ring
          rw [e]; nlinarith only [hΩ₁, sq_nonneg P])
      isOpen_univ (subset_univ _) (fun x _ => (hu_d x).differentiableAt)
      (fun x _ => by rw [hdu]; exact (hu1_d x).differentiableAt)
      (fun x hx => hode_u x (by linarith [hx.1]))
      (fun x hx => by
        rw [abs_neg, abs_mul]
        have hx0' : 0 ≤ x := by linarith [hx.1]
        rw [abs_of_pos (mul_pos (hEf_pos x hx0').2 (hEf_pos x hx0').1)]
        have hv_x : |v x| ≤ H_val * P * (1 + x) :=
          le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hval_global x hx0')
        have hg : E x * f x * |v x| ≤ P ^ (-(Htarget + 8)) * (H_val * P) * (1 + x) := by
          calc E x * f x * |v x| ≤ P ^ (-(Htarget + 8)) * (H_val * P * (1 + x)) :=
                mul_le_mul (hEf_hot x hx.1.le) hv_x (abs_nonneg _) (Real.rpow_nonneg hP0.le _)
            _ = P ^ (-(Htarget + 8)) * (H_val * P) * (1 + x) := by ring
        have hlam_u_pos : 0 < lam_u := by positivity
        have heq : lam_u / 4 * (2 * δu * (1 + x)) = P ^ (-(Htarget + 8)) * (H_val * P) * (1 + x) := by
          unfold δu; field_simp [hlam_u_pos.ne']; ring
        have hp1 : 0 ≤ 3 * H_val * P * Real.exp (-κ * (x - x0)) := by positivity
        have hp2 : 0 ≤ H_val * P * ((1 + x) * Real.exp (κ * (x - X1))) := by positivity
        nlinarith only [hg, heq, hp1, hp2, hlam_u_pos])
      (by positivity) (by positivity) (by positivity)
      (by have h := le_trans (le_add_of_nonneg_right (abs_nonneg (v x0))) (hval_global x0 (by linarith only [hx0_1]))
          have hHP : 0 ≤ H_val * P := mul_nonneg hH0 hP0.le
          nlinarith only [h, hx0_2, hHP])
      (by exact le_trans (le_add_of_nonneg_right (abs_nonneg (v X1))) (hval_global X1 (by linarith)))
  have hδu_le : δu ≤ (1 / 3) * P ^ (-(Htarget + 4)) := by
    have h1 : δu = (4 * Ω₁⁻¹ * H_val) / P * P ^ (-(Htarget + 8)) := by
      unfold δu lam_u; field_simp [hΩ₁.ne', hP0.ne']; ring
    rw [h1]
    have h2 : 4 * Ω₁⁻¹ * H_val ≤ P / 3 := by
      have h2a := (mul_le_mul hΩ1_inv_P14 hH_P14 hH0 (by positivity)).trans hP14_sq
      have h3 : (3 : ℝ) ≤ P ^ (1 / 4 : ℝ) := by linarith
      have h2b : 3 * P ^ (1 / 2 : ℝ) ≤ P := by
        calc 3 * P ^ (1 / 2 : ℝ) ≤ P ^ (1 / 4 : ℝ) * P ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hP0.le _)
          _ = P ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hP0]; norm_num
          _ ≤ P ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
          _ = P := Real.rpow_one P
      linarith
    exact mul_le_mul ((div_le_iff₀ hP0).mpr (by linarith))
      (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)) (Real.rpow_nonneg hP0.le _) (by norm_num)
  have hu_mid : ∀ x ∈ Icc (cutPoint Kf P) (X1 / 2), |u x| ≤ P ^ (-(Htarget + 4)) * (1 + x) := by
    intro x hx
    have hb := hcomp x ⟨hx0_le_Kf.trans hx.1, hx.2.trans (by linarith)⟩
    unfold hotBarrier at hb
    have h9HP : 9 * H_val * P ≤ P ^ (4 : ℝ) := by
      have h1 : 9 * H_val ≤ P ^ (1 / 2 : ℝ) := (mul_le_mul h9_P14 hH_P14 hH0 (by positivity)).trans hP14_sq
      calc 9 * H_val * P ≤ P ^ (1 / 2 : ℝ) * P := mul_le_mul_of_nonneg_right h1 hP0.le
        _ ≤ P * P := mul_le_mul_of_nonneg_right hP12_le hP0.le
        _ ≤ P ^ (4 : ℝ) := by rw [show P ^ (4 : ℝ) = P ^ 4 by norm_cast]; nlinarith
    have ht1 : 3 * H_val * P * Real.exp (-κ * (x - x0)) ≤ (1 / 3) * P ^ (-(Htarget + 4)) * (1 + x) := by
      have hgap : (Htarget + 8) * Real.log P ≤ κ * (x - x0) := by
        have hdx : (Kf - K0bar) * Real.log P / P ≤ x - x0 := by
          unfold x0 cutPoint at hx ⊢
          have e : (1 + (Kf * Real.log P - innerC0) / P) - (1 + (K0bar * Real.log P - innerC0) / P) =
              (Kf - K0bar) * Real.log P / P := by ring
          linarith only [hx.1, e]
        have h1 : c₂ * (Kf - K0bar) * Real.log P ≤ κ * (x - x0) := by
          have hm := mul_le_mul_of_nonneg_left hdx hκ_pos.le
          have e : κ * ((Kf - K0bar) * Real.log P / P) = c₂ * (Kf - K0bar) * Real.log P := by
            unfold κ; field_simp [hP0.ne']
          linarith only [hm, e]
        have h2 : Htarget + 8 ≤ c₂ * (Kf - K0bar) := by
          rw [hKf_eq]
          have e : c₂ * (K0bar + (Htarget + 8) / c₂ + 2 - K0bar) = Htarget + 8 + 2 * c₂ := by
            field_simp [hc₂_pos.ne']; ring
          linarith only [e, hc₂_pos]
        exact (mul_le_mul_of_nonneg_right h2 hlogP0.le).trans h1
      have hexp : Real.exp (-κ * (x - x0)) ≤ P ^ (-(Htarget + 8)) := by
        rw [Real.rpow_def_of_pos hP0, Real.exp_le_exp]; linarith only [hgap]
      calc 3 * H_val * P * Real.exp (-κ * (x - x0))
          ≤ (1 / 3) * P ^ (4 : ℝ) * P ^ (-(Htarget + 8)) :=
            mul_le_mul (by linarith only [h9HP]) hexp (Real.exp_pos _).le (by positivity)
        _ = (1 / 3) * P ^ (-(Htarget + 4)) := by
            rw [mul_assoc, ← Real.rpow_add hP0]; congr 2; ring
        _ ≤ (1 / 3) * P ^ (-(Htarget + 4)) * (1 + x) :=
            le_mul_of_one_le_right (by positivity) (by linarith only [hx0_1, hx0_le_Kf, hx.1])
    have ht2 : H_val * P * ((1 + x) * Real.exp (κ * (x - X1))) ≤ (1 / 3) * P ^ (-(Htarget + 4)) * (1 + x) := by
      have hgap : (Htarget + 8) * Real.log P ≤ κ * (X1 - x) := by
        have h1 : κ * (X1 / 2) ≤ κ * (X1 - x) := mul_le_mul_of_nonneg_left (by linarith only [hx.2]) hκ_pos.le
        have e : κ * (X1 / 2) = Ω₁ * P ^ 2 / (64 * a) := by
          unfold κ X1; field_simp [ha0.ne', hc₂_pos.ne']; ring
        have h2 : (Htarget + 8) * a ≤ Ω₁ * P ^ 2 / (64 * a) := by
          rw [le_div_iff₀ (by positivity)]
          have hm := mul_le_mul_of_nonneg_left h64Ht hΩ₁.le
          have e2 : Ω₁ * (64 * (Htarget + 8) * Ω₁⁻¹ * a ^ 2) = (Htarget + 8) * a * (64 * a) := by
            field_simp [hΩ₁.ne']
          linarith only [hm, e2]
        exact ((mul_le_mul_of_nonneg_left hlogPa (by linarith only [hHt])).trans h2).trans (by linarith only [h1, e])
      have hexp : Real.exp (κ * (x - X1)) ≤ P ^ (-(Htarget + 8)) := by
        rw [Real.rpow_def_of_pos hP0, Real.exp_le_exp]; linarith only [hgap]
      calc H_val * P * ((1 + x) * Real.exp (κ * (x - X1)))
          = (H_val * P * Real.exp (κ * (x - X1))) * (1 + x) := by ring
        _ ≤ ((1 / 3) * P ^ (4 : ℝ) * P ^ (-(Htarget + 8))) * (1 + x) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (by linarith only [h9HP, Real.rpow_nonneg hP0.le (4 : ℝ)]) hexp (Real.exp_pos _).le (by positivity))
              (by linarith only [hx0_1, hx0_le_Kf, hx.1])
        _ = (1 / 3) * P ^ (-(Htarget + 4)) * (1 + x) := by
            rw [mul_assoc (1 / 3), ← Real.rpow_add hP0]; congr 3; ring
    have ht3 : δu * (1 + x) ≤ (1 / 3) * P ^ (-(Htarget + 4)) * (1 + x) :=
      mul_le_mul_of_nonneg_right hδu_le (by linarith only [hx0_1, hx0_le_Kf, hx.1])
    linarith only [hb, ht1, ht2, ht3]
  have hu_tail : ∀ x ≥ cutPoint Kf P, |u x| ≤ P ^ (-(Htarget + 4)) * (1 + x) := by
    intro x hx
    by_cases hxm : x ≤ X1 / 2
    · exact hu_mid x ⟨hx, hxm⟩
    · push Not at hxm
      have hhm := hotmax (x₁ := X1 / 2) (d := ν) (k := 1) (a := a) (lam := lam - μ) (Cy := Cφ) (k₀ := 1)
        (G := P ^ (-(Htarget + 8)) * (H_val * P)) (c := E) (y := u)
        (g := fun t => -(E t * f t * v t)) (U := Set.univ) (by linarith only [hX1_10]) hν0 hν1.le zero_le_one
        (by linarith only [ha5]) hlam_a8 (fun t ht => (hEf_pos t (by linarith only [hX1_10, ht])).2.le) isOpen_univ (subset_univ _)
        (fun t _ => (hu_d t).differentiableAt) (fun t _ => by rw [hdu]; exact (hu1_d t).differentiableAt)
        (fun t ht => by rw [Real.rpow_one]; have hc := hCφ t (by linarith only [hX1_10, ht]); linarith only [hc, abs_nonneg (v t), abs_nonneg (deriv u t), abs_nonneg (deriv v t)])
        (fun t ht => hode_u t (by linarith only [hX1_10, ht]))
        (fun t ht => by
          rw [Real.rpow_one, abs_neg, abs_mul]
          have ht0 : 0 ≤ t := by linarith only [hX1_10, ht]
          rw [abs_of_pos (mul_pos (hEf_pos t ht0).2 (hEf_pos t ht0).1)]
          have hv_t : |v t| ≤ H_val * P * (1 + t) :=
            le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hval_global t ht0)
          calc E t * f t * |v t| ≤ P ^ (-(Htarget + 8)) * (H_val * P * (1 + t)) :=
                mul_le_mul (hEf_hot t (by linarith only [hx0_le_Kf, hKf_le_X1h, ht])) hv_t (abs_nonneg _) (Real.rpow_nonneg hP0.le _)
            _ = P ^ (-(Htarget + 8)) * (H_val * P) * (1 + t) := by ring)
        x hxm.le
      rw [Real.rpow_one, Real.rpow_one] at hhm
      have h1 : |u (X1 / 2)| / (1 + X1 / 2) ≤ P ^ (-(Htarget + 4)) := by
        rw [div_le_iff₀ (by linarith only [hX1_10])]; exact hu_mid (X1 / 2) ⟨hKf_le_X1h, le_rfl⟩
      have h2 : 2 * (P ^ (-(Htarget + 8)) * (H_val * P)) / (lam - μ) ≤ P ^ (-(Htarget + 4)) := by
        have h2a := div_le_div_of_nonneg_left (show 0 ≤ 2 * (P ^ (-(Htarget + 8)) * (H_val * P)) by positivity)
          (show 0 < lam_u by positivity) hlam_mu_ge
        exact h2a.trans (hδu_le.trans (by linarith only [Real.rpow_nonneg hP0.le (-(Htarget + 4))]))
      calc |u x| ≤ (1 + x) * max (|u (X1 / 2)| / (1 + X1 / 2))
            (2 * (P ^ (-(Htarget + 8)) * (H_val * P)) / (lam - μ)) := hhm
        _ ≤ (1 + x) * P ^ (-(Htarget + 4)) := mul_le_mul_of_nonneg_left (max_le h1 h2) (by linarith only [hX1_10, hxm])
        _ = P ^ (-(Htarget + 4)) * (1 + x) := by ring
  have huc : ContinuousOn u (Ici 0) := fun t _ => (hu_d t).continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (Ici 0) := fun t _ => (hv_d t).continuousAt.continuousWithinAt
  intro x hx
  have hx1 : 1 ≤ x := le_trans (hx0_1.trans hx0_le_Kf) hx
  have hflux_u := flux_tail_of_poly (d := ν) (a := a) (lam := lam - μ) (x := x)
    (y := u) (y1 := u1) (y2 := u2) (g := fun t => -(E t * u t + E t * f t * v t))
    hν0 ha0 (by linarith only [hx1]) (fun t _ => hu_d t) (fun t _ => hu1_d t)
    (fun t ht => by have := hode1 t ht; linarith only [this])
    (((hEc.mul huc).add ((hEc.mul hfc).mul hvc)).neg)
    pu pu1 ((pE.mul pu).add (pEf.mul pv) |>.neg)
  have hu1_tail := flux_deriv_bound (d := ν) (a := a) (κ' := 1) (α := 0) (x := x)
    (K₁ := 0) (K₂ := (2 * Ω₁ + 7) * P ^ (-(Htarget + 2))) (y'x := u1 x)
    (g := fun t => (lam - μ) * u t - -(E t * u t + E t * f t * v t))
    hν0 ha0 one_pos (by linarith only [hx1]) (by nlinarith only [ha5, hx1, hν1])
    (((continuousOn_const.mul huc).sub (((hEc.mul huc).add ((hEc.mul hfc).mul hvc)).neg)).mono
      fun t ht => mem_Ici.mpr (by linarith only [hx1, mem_Ici.mp ht]))
    le_rfl (by positivity)
    (fun t ht => by
      rw [zero_mul, zero_add]
      have ht0 : 0 ≤ t := by linarith only [hx1, ht]
      have htKf : cutPoint Kf P ≤ t := hx.trans ht
      have hu_t := hu_tail t htKf
      have hv_t : |v t| ≤ H_val * P * (1 + t) :=
        le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hval_global t ht0)
      have heq : (lam - μ) * u t - -(E t * u t + E t * f t * v t) = (lam - μ + E t) * u t + E t * f t * v t := by ring
      rw [heq]
      have hP2 : P ^ 2 * P ^ (-(Htarget + 4)) = P ^ (-(Htarget + 2)) := by
        rw [show P ^ 2 = P ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hP0]; congr 1; ring
      have h1 : |(lam - μ + E t) * u t| ≤ (2 * Ω₁ + 6) * P ^ (-(Htarget + 2)) * (1 + t) := by
        have hpos_c : 0 ≤ lam - μ + E t := by
          have : 0 ≤ lam_u := by positivity
          linarith only [hlam_mu_ge, (hEf_pos t ht0).2, this]
        rw [abs_mul, abs_of_nonneg hpos_c]
        calc (lam - μ + E t) * |u t|
            ≤ ((2 * Ω₁ + 6) * P ^ 2) * (P ^ (-(Htarget + 4)) * (1 + t)) :=
              mul_le_mul (by linarith only [hlam_hi, hE_global t ht0, hμ0]) hu_t (abs_nonneg _) (by positivity)
          _ = (2 * Ω₁ + 6) * (P ^ 2 * P ^ (-(Htarget + 4))) * (1 + t) := by ring
          _ = (2 * Ω₁ + 6) * P ^ (-(Htarget + 2)) * (1 + t) := by rw [hP2]
      have h2 : |E t * f t * v t| ≤ P ^ (-(Htarget + 2)) * (1 + t) := by
        rw [abs_mul, abs_of_pos (mul_pos (hEf_pos t ht0).2 (hEf_pos t ht0).1)]
        have hHP : H_val * P ≤ P ^ (2 : ℝ) := by
          rw [show P ^ (2 : ℝ) = P * P by norm_cast; ring]
          exact mul_le_mul_of_nonneg_right (hH_P14.trans hP14_le) hP0.le
        have hP6 : P ^ (-(Htarget + 8)) * P ^ (2 : ℝ) ≤ P ^ (-(Htarget + 2)) := by
          rw [← Real.rpow_add hP0]
          exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hHt])
        calc E t * f t * |v t| ≤ P ^ (-(Htarget + 8)) * (H_val * P * (1 + t)) :=
              mul_le_mul (hEf_hot t (hx0_le_Kf.trans htKf)) hv_t (abs_nonneg _) (Real.rpow_nonneg hP0.le _)
          _ = (P ^ (-(Htarget + 8)) * (H_val * P)) * (1 + t) := by ring
          _ ≤ (P ^ (-(Htarget + 8)) * P ^ (2 : ℝ)) * (1 + t) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHP (Real.rpow_nonneg hP0.le _)) (by linarith only [ht0])
          _ ≤ P ^ (-(Htarget + 2)) * (1 + t) := mul_le_mul_of_nonneg_right hP6 (by linarith only [ht0])
      exact (abs_add_le _ _).trans (by linarith only [h1, h2]))
    hflux_u
  simp only [zero_mul, zero_div, zero_add] at hu1_tail
  have hu1_le : |u1 x| ≤ (1 / 2) * P ^ (-Htarget) * (1 + x) := by
    have e : (2 * Ω₁ + 7) * P ^ (-(Htarget + 2)) * (2 * (1 + x) * ν / (a * x)) / ν =
        (2 * (2 * Ω₁ + 7) / (a * x)) * P ^ (-(Htarget + 2)) * (1 + x) := by field_simp [hν0.ne']
    rw [e] at hu1_tail
    have h1 : 2 * (2 * Ω₁ + 7) / (a * x) ≤ P ^ 2 / 2 :=
      (div_le_self (by positivity) (by nlinarith only [ha5, hx1])).trans (by linarith only [h4Ω7])
    have hP2 : P ^ 2 * P ^ (-(Htarget + 2)) = P ^ (-Htarget) := by
      rw [show P ^ 2 = P ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hP0]; congr 1; ring
    calc |u1 x| ≤ (P ^ 2 / 2) * P ^ (-(Htarget + 2)) * (1 + x) :=
          hu1_tail.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hP0.le _)) (by linarith only [hx1]))
      _ = (1 / 2) * (P ^ 2 * P ^ (-(Htarget + 2))) * (1 + x) := by ring
      _ = (1 / 2) * P ^ (-Htarget) * (1 + x) := by rw [hP2]
  have hu_le : |u x| ≤ (1 / 2) * P ^ (-Htarget) * (1 + x) := by
    have h1 : P ^ (-(Htarget + 4)) ≤ (1 / 2) * P ^ (-Htarget) := by
      rw [show -(Htarget + 4) = (-Htarget) + (-4) by ring, Real.rpow_add hP0]
      have hP4 : P ^ (-4 : ℝ) ≤ 1 / 2 := by
        rw [Real.rpow_neg hP0.le, inv_le_comm₀ (by positivity) (by norm_num)]
        rw [show P ^ (4 : ℝ) = P ^ 4 by norm_cast]
        have hP4' : P ≤ P ^ 4 := by simpa only [pow_one] using pow_le_pow_right₀ hP1 (show 1 ≤ 4 by omega)
        linarith only [hP1e8, hP4']
      have hpos := Real.rpow_pos_of_pos hP0 (-Htarget)
      nlinarith only [hP4, hpos]
    exact (hu_tail x hx).trans (mul_le_mul_of_nonneg_right h1 (by linarith only [hx1]))
  linarith only [hu_le, hu1_le]

/-- Step 7a of `uc8:fastcol`: `prepFnNorm a P H Jsp Kin (dilOp u) (dilOp v) ≤ Ntot_val * P ^ 2`. -/
private lemma fastcol_prep_dil {a P H Jsp Kin Kf Htarget E1_val D3_val Dg_val Np1_val Ntot_val : ℝ}
    {u u1 v v1 : ℝ → ℝ}
    (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P) (hCH : H ≤ Htarget) (hJsp : 2 ≤ Jsp)
    (hKf_Kin : Kf ≤ Kin) (hKf_1 : 1 ≤ cutPoint Kf P)
    (hE1_1 : 1 ≤ E1_val) (hD3_0 : 0 ≤ D3_val) (hDg_0 : 0 ≤ Dg_val) (hNp1_1 : 1 ≤ Np1_val)
    (hH1_hi : P * gw a 1 ≤ Np1_val)
    (hNtot_ge : 10 * (D3_val * Np1_val + E1_val) + Np1_val ^ 5 * Dg_val + 3 * D3_val + 1 ≤ Ntot_val)
    (hu_d : ∀ x, HasDerivAt u (u1 x) x) (hv_d : ∀ x, HasDerivAt v (v1 x) x)
    (hu1_c : Continuous u1) (hv1_c : Continuous v1)
    (pu1 : PolyGrowth u1) (pv1 : PolyGrowth v1)
    (hiu1 : IntegrableOn (fun x => u1 x ^ 2 * gw a x) (Ioi 0))
    (hiv1 : IntegrableOn (fun x => v1 x ^ 2 * gw a x) (Ioi 0))
    (hE1_tot : (∫ x in Ioi (0 : ℝ), u1 x ^ 2 * gw a x) + (∫ x in Ioi (0 : ℝ), v1 x ^ 2 * gw a x) ≤ E1_val * P ^ 2)
    (hderiv_3 : ∀ x ∈ Icc (0 : ℝ) 3, |u1 x| + |v1 x| ≤ D3_val * P ^ 2)
    (hderiv_global : ∀ x ≥ 0, |u1 x| + |v1 x| ≤ Dg_val * P ^ 3 * (1 + x))
    (hfuel_tail : ∀ x ≥ cutPoint Kf P, |u x| + |u1 x| ≤ P ^ (-Htarget) * (1 + x)) :
    prepFnNorm a P H Jsp Kin (dilOp u) (dilOp v) ≤ Ntot_val * P ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hdu : deriv u = u1 := funext fun x => (hu_d x).deriv
  have hdv : deriv v = v1 := funext fun x => (hv_d x).deriv
  have hX2_D : x2Norm a (dilOp u) (dilOp v) ≤
      (10 * (D3_val * Np1_val + E1_val) + Np1_val ^ 5 * Dg_val) * P ^ (3 / 2 : ℝ) := by
    unfold x2Norm
    have hfn_eq : ∀ x, (dilOp u x ^ 2 + dilOp v x ^ 2) * gw a x = x ^ 2 * (u1 x ^ 2 + v1 x ^ 2) * gw a x :=
      fun x => by unfold dilOp; rw [hdu, hdv]; ring
    simp_rw [hfn_eq]
    have hint_all : IntegrableOn (fun x => x ^ 2 * (u1 x ^ 2 + v1 x ^ 2) * gw a x) (Ioi 0) :=
      ((PolyGrowth.id'.pow 2).mul ((pu1.pow 2).add (pv1.pow 2))).integrableOn ha0
        ((continuousOn_id.pow 2).mul ((hu1_c.continuousOn.pow 2).add (hv1_c.continuousOn.pow 2)))
    have hi1 := hint_all.mono_set (Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 by norm_num))
    have hi3 := hint_all.mono_set (Ioi_subset_Ioi (show (0 : ℝ) ≤ 3 by norm_num))
    have hsp1 := intervalIntegral.integral_interval_add_Ioi hint_all hi1
    have hsp2 := intervalIntegral.integral_interval_add_Ioi hi1 hi3
    have hpart1 : ∫ x in (0 : ℝ)..1, x ^ 2 * (u1 x ^ 2 + v1 x ^ 2) * gw a x ≤ E1_val * P ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      have hi_sum : IntegrableOn (fun x => (u1 x ^ 2 + v1 x ^ 2) * gw a x) (Ioi 0) :=
        (hiu1.add hiv1).congr_fun (fun x _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
      have hmono : ∫ x in Ioc (0 : ℝ) 1, x ^ 2 * (u1 x ^ 2 + v1 x ^ 2) * gw a x ≤
          ∫ x in Ioi (0 : ℝ), (u1 x ^ 2 + v1 x ^ 2) * gw a x :=
        (setIntegral_mono_on (hint_all.mono_set Ioc_subset_Ioi_self)
          (hi_sum.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun x hx =>
            mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) (by nlinarith [hx.1, hx.2])) (gw_pos a x).le).trans
          (setIntegral_mono_set hi_sum (Eventually.of_forall fun x => mul_nonneg (by positivity) (gw_pos a x).le)
            (Eventually.of_forall Ioc_subset_Ioi_self))
      have heq_sum : ∫ x in Ioi (0 : ℝ), (u1 x ^ 2 + v1 x ^ 2) * gw a x =
          (∫ x in Ioi (0 : ℝ), u1 x ^ 2 * gw a x) + ∫ x in Ioi (0 : ℝ), v1 x ^ 2 * gw a x := by
        rw [← integral_add hiu1 hiv1]
        exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
      linarith
    have hpart2 : ∫ x in (1 : ℝ)..3, x ^ 2 * (u1 x ^ 2 + v1 x ^ 2) * gw a x ≤
        18 * D3_val ^ 2 * Np1_val * P ^ 3 := by
      have hpt : ∀ x ∈ Icc (1 : ℝ) 3, x ^ 2 * (u1 x ^ 2 + v1 x ^ 2) * gw a x ≤
          9 * (D3_val * P ^ 2) ^ 2 * (Np1_val / P) := by
        intro x hx
        have hsq : u1 x ^ 2 + v1 x ^ 2 ≤ (D3_val * P ^ 2) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) (hderiv_3 x ⟨by linarith [hx.1], hx.2⟩) 2
          nlinarith [sq_abs (u1 x), sq_abs (v1 x), mul_nonneg (abs_nonneg (u1 x)) (abs_nonneg (v1 x))]
        have hgw1 : gw a x ≤ Np1_val / P := by
          have hx2 : 1 ≤ x ^ 2 := by nlinarith only [hx.1]
          have hg : gw a x ≤ gw a 1 := by unfold gw; exact Real.exp_le_exp.mpr (by nlinarith only [ha0, hx2])
          exact hg.trans ((le_div_iff₀ hP0).mpr (by linarith only [hH1_hi]))
        exact mul_le_mul (mul_le_mul (by nlinarith [hx.1, hx.2]) hsq (by positivity) (by norm_num))
          hgw1 (gw_pos a x).le (by positivity)
      have hmono : ∫ x in (1 : ℝ)..3, x ^ 2 * (u1 x ^ 2 + v1 x ^ 2) * gw a x ≤
          ∫ x in (1 : ℝ)..3, (9 * (D3_val * P ^ 2) ^ 2 * (Np1_val / P) : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num)
          (((continuous_pow 2).mul ((hu1_c.pow 2).add (hv1_c.pow 2))).mul (continuous_gw a) |>.intervalIntegrable _ _)
          intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have e : (3 - 1) * (9 * (D3_val * P ^ 2) ^ 2 * (Np1_val / P)) = 18 * D3_val ^ 2 * Np1_val * P ^ 3 := by
        field_simp [hP0.ne']; ring
      linarith
    have hpart3 : ∫ x in Ioi (3 : ℝ), x ^ 2 * (u1 x ^ 2 + v1 x ^ 2) * gw a x ≤
        (Np1_val ^ 5 * Dg_val) ^ 2 * P ^ 3 := by
      have hpt : ∀ x ∈ Ioi (3 : ℝ), x ^ 2 * (u1 x ^ 2 + v1 x ^ 2) * gw a x ≤
          (Dg_val * P ^ 3) ^ 2 * ((1 + x) ^ 4 * gw a x) := by
        intro x hx
        have hx0 : 0 ≤ x := by linarith [mem_Ioi.mp hx]
        have hsq : u1 x ^ 2 + v1 x ^ 2 ≤ (Dg_val * P ^ 3 * (1 + x)) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) (hderiv_global x hx0) 2
          nlinarith [sq_abs (u1 x), sq_abs (v1 x), mul_nonneg (abs_nonneg (u1 x)) (abs_nonneg (v1 x))]
        calc x ^ 2 * (u1 x ^ 2 + v1 x ^ 2) * gw a x
            ≤ (1 + x) ^ 2 * (Dg_val * P ^ 3 * (1 + x)) ^ 2 * gw a x :=
              mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hx0 (by linarith) 2) hsq (by positivity) (by positivity)) (gw_pos a x).le
          _ = (Dg_val * P ^ 3) ^ 2 * ((1 + x) ^ 4 * gw a x) := by ring
      have hi4 : IntegrableOn (fun x => (Dg_val * P ^ 3) ^ 2 * ((1 + x) ^ 4 * gw a x)) (Ioi 3) :=
        (((PolyGrowth.const 1 |>.add PolyGrowth.id').pow 4).integrableOn ha0
          ((continuousOn_const.add continuousOn_id).pow 4)).mono_set (Ioi_subset_Ioi (by norm_num)) |>.const_mul _
      have hmono := setIntegral_mono_on hi3 hi4 measurableSet_Ioi hpt
      rw [integral_const_mul] at hmono
      have htail := gaussian_poly_tail_bound (a := a) (R := 3) (k := 4) (by norm_num; linarith) (by norm_num)
      have hgw3 : gw a 3 ≤ (Np1_val / P) ^ 9 := by
        rw [show gw a 3 = (gw a 1) ^ 9 by unfold gw; rw [← Real.exp_nat_mul]; congr 1; ring]
        exact pow_le_pow_left₀ (gw_pos a 1).le ((le_div_iff₀ hP0).mpr (by linarith)) 9
      have h2592 : (2 : ℝ) ^ (4 + 1) * (3 : ℝ) ^ 4 * (Np1_val / P) ^ 9 * P ^ 6 ≤ Np1_val ^ 10 * P ^ 3 := by
        have h1 : (2 : ℝ) ^ (4 + 1) * 3 ^ 4 ≤ P ^ 6 := by
          have hP6 : P ≤ P ^ 6 := by simpa only [pow_one] using pow_le_pow_right₀ hP1 (show 1 ≤ 6 by omega)
          norm_num; linarith
        have hNp10 : Np1_val ^ 9 ≤ Np1_val ^ 10 := pow_le_pow_right₀ hNp1_1 (by omega)
        have h2 : (2 : ℝ) ^ (4 + 1) * 3 ^ 4 / P ^ 3 ≤ P ^ 3 := by
          rw [div_le_iff₀ (by positivity)]
          calc (2 : ℝ) ^ (4 + 1) * 3 ^ 4 ≤ P ^ 6 := h1
            _ = P ^ 3 * P ^ 3 := by ring
        rw [div_pow, show (2 : ℝ) ^ (4 + 1) * 3 ^ 4 * (Np1_val ^ 9 / P ^ 9) * P ^ 6 =
            ((2 : ℝ) ^ (4 + 1) * 3 ^ 4 / P ^ 3) * Np1_val ^ 9 by field_simp [hP0.ne']]
        calc ((2 : ℝ) ^ (4 + 1) * 3 ^ 4 / P ^ 3) * Np1_val ^ 9
            ≤ P ^ 3 * Np1_val ^ 10 := mul_le_mul h2 hNp10 (by positivity) (by positivity)
          _ = Np1_val ^ 10 * P ^ 3 := by ring
      calc ∫ x in Ioi (3 : ℝ), x ^ 2 * (u1 x ^ 2 + v1 x ^ 2) * gw a x
          ≤ (Dg_val * P ^ 3) ^ 2 * ((2 : ℝ) ^ (4 + 1) * 3 ^ 4 * gw a 3) :=
            hmono.trans (mul_le_mul_of_nonneg_left htail (by positivity))
        _ ≤ (Dg_val * P ^ 3) ^ 2 * ((2 : ℝ) ^ (4 + 1) * 3 ^ 4 * (Np1_val / P) ^ 9) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgw3 (by positivity)) (by positivity)
        _ = Dg_val ^ 2 * ((2 : ℝ) ^ (4 + 1) * 3 ^ 4 * (Np1_val / P) ^ 9 * P ^ 6) := by ring
        _ ≤ Dg_val ^ 2 * (Np1_val ^ 10 * P ^ 3) := mul_le_mul_of_nonneg_left h2592 (sq_nonneg _)
        _ = (Np1_val ^ 5 * Dg_val) ^ 2 * P ^ 3 := by ring
    have htot : ∫ x in Ioi (0 : ℝ), x ^ 2 * (u1 x ^ 2 + v1 x ^ 2) * gw a x ≤
        ((10 * (D3_val * Np1_val + E1_val) + Np1_val ^ 5 * Dg_val) * P ^ (3 / 2 : ℝ)) ^ 2 := by
      have hP3 : (P ^ (3 / 2 : ℝ)) ^ 2 = P ^ 3 := by
        rw [← Real.rpow_natCast (P ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hP0.le]; norm_num
      rw [mul_pow, hP3]
      have h1 : E1_val * P ^ 2 ≤ E1_val ^ 2 * P ^ 3 :=
        mul_le_mul (by nlinarith only [hE1_1]) (by nlinarith only [hP1]) (by positivity) (by positivity)
      have h2 : 18 * D3_val ^ 2 * Np1_val ≤ 100 * (D3_val * Np1_val) ^ 2 := by
        have := mul_le_mul_of_nonneg_left (show Np1_val ≤ Np1_val ^ 2 by nlinarith only [hNp1_1]) (sq_nonneg D3_val)
        nlinarith only [this, sq_nonneg (D3_val * Np1_val)]
      have h3 : (10 * (D3_val * Np1_val + E1_val) + Np1_val ^ 5 * Dg_val) ^ 2 ≥
          100 * (D3_val * Np1_val) ^ 2 + E1_val ^ 2 + (Np1_val ^ 5 * Dg_val) ^ 2 := by
        have a1 : 0 ≤ D3_val * Np1_val := by positivity
        have a3 : 0 ≤ Np1_val ^ 5 * Dg_val := by positivity
        nlinarith only [a1, a3, hE1_1]
      have hsum_all : ∫ x in Ioi (0 : ℝ), x ^ 2 * (u1 x ^ 2 + v1 x ^ 2) * gw a x ≤
          E1_val * P ^ 2 + 18 * D3_val ^ 2 * Np1_val * P ^ 3 + (Np1_val ^ 5 * Dg_val) ^ 2 * P ^ 3 := by
        linarith
      nlinarith only [hsum_all, h1, h2, h3, pow_nonneg hP0.le 3]
    exact (Real.sqrt_le_sqrt htot).trans (by rw [Real.sqrt_sq (by positivity)])
  refine (prepNorm_le hP0.le hX2_D (S := 3 * D3_val * P ^ 2) (T := P ^ (-H))
    (fun x hx => by
      unfold dilOp; rw [hdu, hdv, abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg hx.1]
      have h3 := hderiv_3 x hx
      nlinarith [hx.2, abs_nonneg (u1 x), abs_nonneg (v1 x)])
    (fun x hx => by
      unfold dilOp; rw [hdu, abs_neg, abs_mul]
      have hxKf : cutPoint Kf P ≤ x := (cutPoint_mono hP1 hKf_Kin).trans hx
      have hx0 : 0 ≤ x := by linarith
      rw [abs_of_nonneg hx0]
      have hu1_t : |u1 x| ≤ P ^ (-Htarget) * (1 + x) :=
        le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hfuel_tail x hxKf)
      have hPH : P ^ (-Htarget) ≤ P ^ (-H) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
      have h1x_pow : (1 + x) ^ (-Jsp) * (x * (1 + x)) ≤ 1 := by
        have h1 : x * (1 + x) ≤ (1 + x) ^ (2 : ℝ) := by
          rw [show (1 + x) ^ (2 : ℝ) = (1 + x) ^ 2 by norm_cast]; nlinarith
        have h2 : (1 + x) ^ (2 : ℝ) ≤ (1 + x) ^ Jsp :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hJsp
        have h3 : (1 + x) ^ (-Jsp) * (1 + x) ^ Jsp = 1 := by
          rw [← Real.rpow_add (by linarith), neg_add_cancel, Real.rpow_zero]
        have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_nonneg (show 0 ≤ 1 + x by linarith only [hx0]) (-Jsp))
        linarith only [h3, h4]
      calc (1 + x) ^ (-Jsp) * (x * |u1 x|)
          ≤ (1 + x) ^ (-Jsp) * (x * (P ^ (-H) * (1 + x))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu1_t.trans (mul_le_mul_of_nonneg_right hPH (by linarith only [hx0]))) hx0)
              (Real.rpow_nonneg (show 0 ≤ 1 + x by linarith only [hx0]) _)
        _ = P ^ (-H) * ((1 + x) ^ (-Jsp) * (x * (1 + x))) := by ring
        _ ≤ P ^ (-H) * 1 := mul_le_mul_of_nonneg_left h1x_pow (Real.rpow_nonneg hP0.le _)
        _ = P ^ (-H) := mul_one _)).trans ?_
  have hsqrtP : √P * P ^ (3 / 2 : ℝ) = P ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hP0]; norm_num
  have hPH_cancel : P ^ H * P ^ (-H) = 1 := by
    rw [← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero]
  rw [← mul_assoc, mul_comm √P, mul_assoc, hsqrtP, hPH_cancel]
  have h1P2 : 1 ≤ P ^ 2 := by nlinarith
  nlinarith

/-- Pure scalar threshold inequalities for `uc8_fastcol_of`, isolated from `ProfileFamily` / `PosPoly`
let-bindings so `linarith` stays instant. -/
private lemma fastcol_scale_bounds
    {ν a P CK K0bar Kf CM Cf cf ηh Ω₁ c₂ Htarget Cpin W1 d0inv F1 F2 Mconst : ℝ}
    {Np Nfive H_poly : PosPoly} {Ddeg : ℕ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (ha1 : 1 ≤ a) (hP1 : 1 ≤ P) (hlogPa : Real.log P ≤ a)
    (hCK0 : 0 ≤ CK) (hK0bar0 : 0 ≤ K0bar) (hKf0 : 0 ≤ Kf) (hCM0 : 0 ≤ CM)
    (hCf : 0 < Cf) (hcf : 0 < cf) (hΩ₁ : 0 < Ω₁) (hc₂ : 0 < c₂) (hHt : 0 ≤ Htarget)
    (hCpin : 0 < Cpin) (hW1 : 0 ≤ W1) (hd0 : 0 ≤ d0inv)
    (hF1_eq : F1 = 1 + CK + K0bar + Kf + CM + |innerC0| + |ηh| + Cf + cf⁻¹ + Ω₁ + Ω₁⁻¹ +
      c₂ + Htarget + Cpin + ν⁻¹ + W1 + d0inv + Real.exp (cf * |ηh|) + (1 + CK) ^ Np.deg)
    (hF2_eq : F2 = 1 + Nfive.eval 1 + Np.eval 1 + H_poly.eval 1)
    (hM_eq : Mconst = 10 ^ 6 * F1 ^ 2 * F2 ^ 2)
    (hDdeg : Ddeg = 20 + Nfive.deg + 10 * Np.deg + H_poly.deg)
    (hP_qtr : Mconst * a ^ Ddeg ≤ P ^ (1 / 4 : ℝ))
    (hM_exp_dom : Mconst * Real.exp (-(cf * Real.exp (a / 3))) ≤ Real.exp (-(a * (Htarget + 12))))
    (hP14_sq : P ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ) ≤ P ^ (1 / 2 : ℝ))
    (hP12_le : P ^ (1 / 2 : ℝ) ≤ P) (hP14_le : P ^ (1 / 4 : ℝ) ≤ P) :
    Cf ≤ P ∧
    6 * Cf * Real.exp (cf * |ηh|) ≤ P ^ (1 / 4 : ℝ) ∧
    Np.eval a * (1 + CK * Real.log P) ^ Np.deg ≤ P ^ (1 / 4 : ℝ) ∧
    10 + CK * a + |innerC0| ≤ P ^ (1 / 4 : ℝ) ∧
    Real.exp (-(cf * Real.exp (a / 3))) ≤ Real.exp (-(a * (Htarget + 12))) ∧
    4 * Ω₁⁻¹ ≤ P ^ (1 / 4 : ℝ) ∧
    Nfive.eval a ≤ P ^ (1 / 4 : ℝ) ∧
    H_poly.eval a ≤ P ^ (1 / 4 : ℝ) ∧
    a ≤ P ^ (1 / 4 : ℝ) ∧
    6 * ν⁻¹ * a ≤ P ∧
    10 ≤ Ω₁ * P / (32 * a * c₂) ∧
    cutPoint Kf P ≤ 2 ∧
    cutPoint K0bar P ≤ 2 ∧
    cutPoint K0bar P + a⁻¹ ≤ 1 + 2 / a ∧
    32 * ν * c₂ * Ω₁⁻¹ ≤ P ∧
    64 * (Htarget + 8) * Ω₁⁻¹ * a ^ 2 ≤ P ^ 2 ∧
    4 * (2 * Ω₁ + 7) ≤ P ^ 2 ∧
    (9 : ℝ) ≤ P ^ (1 / 4 : ℝ) ∧
    4 * (|innerC0| + 1) ≤ P ∧
    4 * d0inv * Np.eval a * W1 ≤ P ∧
    (CK * Real.log P + |innerC0| + 1) ≤ P / 4 := by
  have ha0 : 0 < a := by linarith only [ha1]
  have hP0 : 0 < P := by linarith only [hP1]
  have hF1_each : 1 ≤ F1 ∧ CK ≤ F1 ∧ K0bar ≤ F1 ∧ Kf ≤ F1 ∧ |innerC0| ≤ F1 ∧ Cf ≤ F1 ∧ Ω₁ ≤ F1 ∧
      Ω₁⁻¹ ≤ F1 ∧ c₂ ≤ F1 ∧ Htarget ≤ F1 ∧ ν⁻¹ ≤ F1 ∧ W1 ≤ F1 ∧ d0inv ≤ F1 ∧
      Real.exp (cf * |ηh|) ≤ F1 ∧ (1 + CK) ^ Np.deg ≤ F1 := by
    have h1 : 0 ≤ |innerC0| := abs_nonneg _
    have h2 : 0 ≤ |ηh| := abs_nonneg _
    have h3 : 0 ≤ cf⁻¹ := inv_nonneg.mpr hcf.le
    have h4 : 0 ≤ Ω₁⁻¹ := inv_nonneg.mpr hΩ₁.le
    have h5 : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν0.le
    have h6 : 0 ≤ Real.exp (cf * |ηh|) := (Real.exp_pos _).le
    have h7 : 0 ≤ (1 + CK) ^ Np.deg := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [hF1_eq, hCK0, hK0bar0, hKf0, hCM0, hCf, hΩ₁, hc₂, hHt, hCpin, hW1, hd0, h1, h2, h3, h4, h5, h6, h7]
  obtain ⟨hF1_ge1, hCK_F1, hK0_F1, hKf_F1, hc0_F1, hCf_F1, hΩ_F1, hΩi_F1, hc2_F1, hHt_F1, hνi_F1,
    hW1_F1, hd0_F1, hexp_F1, hpow_F1⟩ := hF1_each
  have hF2_each : 1 ≤ F2 ∧ Nfive.eval 1 ≤ F2 ∧ Np.eval 1 ≤ F2 ∧ H_poly.eval 1 ≤ F2 := by
    have h1 := Nfive.eval_pos zero_le_one; have h2 := Np.eval_pos zero_le_one
    have h3 := H_poly.eval_pos zero_le_one
    exact ⟨by linarith only [hF2_eq, h1, h2, h3], by linarith only [hF2_eq, h1, h2, h3],
      by linarith only [hF2_eq, h1, h2, h3], by linarith only [hF2_eq, h1, h2, h3]⟩
  obtain ⟨hF2_ge1, hN5_F2, hNp_F2, hHp_F2⟩ := hF2_each
  have hF1sq : 1 ≤ F1 ^ 2 := by nlinarith only [hF1_ge1]
  have hF2sq : 1 ≤ F2 ^ 2 := by nlinarith only [hF2_ge1]
  have hMconst_pos : 0 < Mconst := by rw [hM_eq]; positivity
  have hM_le_P14 : Mconst ≤ P ^ (1 / 4 : ℝ) :=
    (le_mul_of_one_le_right hMconst_pos.le (one_le_pow₀ ha1)).trans hP_qtr
  have hM_F1sq : 10 ^ 6 * F1 ^ 2 ≤ Mconst := by
    rw [hM_eq]; exact le_mul_of_one_le_right (by positivity) hF2sq
  have hM_F1 : 10 ^ 6 * F1 ≤ Mconst := by
    have : F1 ≤ F1 ^ 2 := by nlinarith only [hF1_ge1]
    linarith only [hM_F1sq, this]
  have hM_F2 : 10 ^ 6 * F2 ≤ Mconst := by
    have h1 : F2 ≤ F2 ^ 2 := by nlinarith only [hF2_ge1]
    have h2 : 10 ^ 6 * F2 ^ 2 ≤ 10 ^ 6 * F1 ^ 2 * F2 ^ 2 := by
      have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 10 ^ 6) hF1sq) (sq_nonneg F2)
      linarith only [this]
    linarith only [hM_eq, h1, h2]
  have hM_F1F2 : F1 * F2 ≤ Mconst := by
    have h1 : F1 ≤ F1 ^ 2 := by nlinarith only [hF1_ge1]
    have h2 : F2 ≤ F2 ^ 2 := by nlinarith only [hF2_ge1]
    have h3 : F1 * F2 ≤ F1 ^ 2 * F2 ^ 2 := mul_le_mul h1 h2 (by linarith only [hF2_ge1]) (sq_nonneg F1)
    have h4 : 0 ≤ F1 ^ 2 * F2 ^ 2 := by positivity
    linarith only [hM_eq, h3, h4]
  have hM_1 : 1 ≤ Mconst := by linarith only [hM_F1, hF1_ge1]
  have haD : a ≤ a ^ Ddeg := by simpa only [pow_one] using pow_le_pow_right₀ ha1 (show 1 ≤ Ddeg by omega)
  have haD2 : a ^ 2 ≤ a ^ Ddeg := pow_le_pow_right₀ ha1 (by omega)
  have hΩ1i : 4 * Ω₁⁻¹ ≤ P ^ (1 / 4 : ℝ) :=
    (by linarith only [hM_F1, hΩi_F1, hF1_ge1] : 4 * Ω₁⁻¹ ≤ Mconst).trans hM_le_P14
  have hNp_P14 : Np.eval a ≤ P ^ (1 / 4 : ℝ) := by
    calc Np.eval a ≤ Np.eval 1 * a ^ Np.deg := PosPoly.eval_le_eval_one_mul_pow Np ha1
      _ ≤ Mconst * a ^ Ddeg := mul_le_mul (by linarith only [hM_F2, hNp_F2, hF2_ge1]) (pow_le_pow_right₀ ha1 (by omega)) (by positivity) hMconst_pos.le
      _ ≤ P ^ (1 / 4 : ℝ) := hP_qtr
  have hcut_K : CK * Real.log P + |innerC0| + 1 ≤ P / 4 := by
    have h1 : 4 * (CK + |innerC0| + 1) ≤ Mconst := by linarith only [hM_F1, hCK_F1, hc0_F1, hF1_ge1]
    have h2 : 4 * (CK * Real.log P + |innerC0| + 1) ≤ (4 * (CK + |innerC0| + 1)) * a := by
      have hm := mul_le_mul_of_nonneg_left hlogPa hCK0
      nlinarith only [hm, ha1, abs_nonneg innerC0]
    have h3 : (4 * (CK + |innerC0| + 1)) * a ≤ P ^ (1 / 4 : ℝ) :=
      (mul_le_mul h1 haD ha0.le hMconst_pos.le).trans hP_qtr
    linarith only [h2, h3, hP14_le]
  refine ⟨(by linarith only [hM_F1, hCf_F1, hF1_ge1] : Cf ≤ Mconst).trans (hM_le_P14.trans hP14_le),
    ?_, ?_, ?_, ?_, hΩ1i, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcut_K⟩
  · have hprod : Cf * Real.exp (cf * |ηh|) ≤ F1 ^ 2 := by
      rw [sq]; exact mul_le_mul hCf_F1 hexp_F1 (Real.exp_pos _).le (by linarith only [hF1_ge1])
    exact (by linarith only [hM_F1sq, hprod, hF1sq] : 6 * Cf * Real.exp (cf * |ηh|) ≤ Mconst).trans hM_le_P14
  · have h1η : 1 + CK * Real.log P ≤ (1 + CK) * a := by
      have hm := mul_le_mul_of_nonneg_left hlogPa hCK0; linarith only [hm, ha1]
    have hpow : (1 + CK * Real.log P) ^ Np.deg ≤ (1 + CK) ^ Np.deg * a ^ Np.deg := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by have := Real.log_nonneg hP1; positivity) h1η _
    have hcoeff : Np.eval 1 * (1 + CK) ^ Np.deg ≤ Mconst :=
      (mul_le_mul hNp_F2 hpow_F1 (by positivity) (by linarith only [hF2_ge1])).trans
        (by rw [mul_comm]; exact hM_F1F2)
    calc Np.eval a * (1 + CK * Real.log P) ^ Np.deg
        ≤ (Np.eval 1 * a ^ Np.deg) * ((1 + CK) ^ Np.deg * a ^ Np.deg) :=
          mul_le_mul (PosPoly.eval_le_eval_one_mul_pow Np ha1) hpow
            (pow_nonneg (by have := Real.log_nonneg hP1; positivity) _)
            (mul_nonneg (Np.eval_nonneg zero_le_one) (by positivity))
      _ = (Np.eval 1 * (1 + CK) ^ Np.deg) * a ^ (2 * Np.deg) := by ring
      _ ≤ Mconst * a ^ Ddeg := mul_le_mul hcoeff (pow_le_pow_right₀ ha1 (by omega)) (by positivity) hMconst_pos.le
      _ ≤ P ^ (1 / 4 : ℝ) := hP_qtr
  · have h1 : 10 + CK * a + |innerC0| ≤ (10 + CK + |innerC0|) * a := by
      nlinarith only [ha1, abs_nonneg innerC0]
    exact (h1.trans (mul_le_mul (by linarith only [hM_F1, hCK_F1, hc0_F1, hF1_ge1]) haD ha0.le hMconst_pos.le)).trans hP_qtr
  · nlinarith only [hM_1, hM_exp_dom, Real.exp_pos (-(cf * Real.exp (a / 3)))]
  · calc Nfive.eval a ≤ Nfive.eval 1 * a ^ Nfive.deg := PosPoly.eval_le_eval_one_mul_pow Nfive ha1
      _ ≤ Mconst * a ^ Ddeg := mul_le_mul (by linarith only [hM_F2, hN5_F2, hF2_ge1]) (pow_le_pow_right₀ ha1 (by omega)) (by positivity) hMconst_pos.le
      _ ≤ P ^ (1 / 4 : ℝ) := hP_qtr
  · calc H_poly.eval a ≤ H_poly.eval 1 * a ^ H_poly.deg := PosPoly.eval_le_eval_one_mul_pow H_poly ha1
      _ ≤ Mconst * a ^ Ddeg := mul_le_mul (by linarith only [hM_F2, hHp_F2, hF2_ge1]) (pow_le_pow_right₀ ha1 (by omega)) (by positivity) hMconst_pos.le
      _ ≤ P ^ (1 / 4 : ℝ) := hP_qtr
  · exact (by nlinarith only [hM_1, haD, ha0] : a ≤ Mconst * a ^ Ddeg).trans hP_qtr
  · exact ((mul_le_mul (by linarith only [hM_F1, hνi_F1, hF1_ge1]) haD ha0.le hMconst_pos.le).trans hP_qtr).trans hP14_le
  · rw [le_div_iff₀ (by positivity)]
    have hprod : c₂ * Ω₁⁻¹ ≤ F1 ^ 2 := by
      rw [sq]; exact mul_le_mul hc2_F1 hΩi_F1 (inv_nonneg.mpr hΩ₁.le) (by linarith only [hF1_ge1])
    have h1 : 320 * c₂ * Ω₁⁻¹ * a ≤ P :=
      ((mul_le_mul (by linarith only [hM_F1sq, hprod, hF1sq] : 320 * c₂ * Ω₁⁻¹ ≤ Mconst) haD ha0.le hMconst_pos.le).trans hP_qtr).trans hP14_le
    have hm := mul_le_mul_of_nonneg_left h1 hΩ₁.le
    have e : Ω₁ * (320 * c₂ * Ω₁⁻¹ * a) = 10 * (32 * a * c₂) := by field_simp [hΩ₁.ne']; ring
    linarith only [hm, e]
  · unfold cutPoint
    have h1 : (Kf + |innerC0|) * a ≤ P :=
      ((mul_le_mul (by linarith only [hM_F1, hKf_F1, hc0_F1, hF1_ge1]) haD ha0.le hMconst_pos.le).trans hP_qtr).trans hP14_le
    have h2 : Kf * Real.log P - innerC0 ≤ P := by
      have hm := mul_le_mul_of_nonneg_left hlogPa hKf0
      nlinarith only [h1, hm, neg_abs_le innerC0, ha1, abs_nonneg innerC0]
    linarith only [(div_le_one hP0).mpr h2]
  · unfold cutPoint
    have h1 : (K0bar + |innerC0|) * a ≤ P :=
      ((mul_le_mul (by linarith only [hM_F1, hK0_F1, hc0_F1, hF1_ge1]) haD ha0.le hMconst_pos.le).trans hP_qtr).trans hP14_le
    have h2 : K0bar * Real.log P - innerC0 ≤ P := by
      have hm := mul_le_mul_of_nonneg_left hlogPa hK0bar0
      nlinarith only [h1, hm, neg_abs_le innerC0, ha1, abs_nonneg innerC0]
    linarith only [(div_le_one hP0).mpr h2]
  · unfold cutPoint
    have h1 : (K0bar + |innerC0|) * a ^ 2 ≤ P :=
      ((mul_le_mul (by linarith only [hM_F1, hK0_F1, hc0_F1, hF1_ge1]) haD2 (by positivity) hMconst_pos.le).trans hP_qtr).trans hP14_le
    have h2 : a * (K0bar * Real.log P - innerC0) ≤ P := by
      have hm := mul_le_mul_of_nonneg_left hlogPa hK0bar0
      have h2a : K0bar * Real.log P - innerC0 ≤ K0bar * a + |innerC0| := by linarith only [hm, neg_abs_le innerC0]
      have h2b := mul_le_mul_of_nonneg_left h2a ha0.le
      have ha2 : a ≤ a ^ 2 := by nlinarith only [ha1]
      have h3c := mul_le_mul_of_nonneg_left ha2 (abs_nonneg innerC0)
      have h3 : a * (K0bar * a + |innerC0|) ≤ (K0bar + |innerC0|) * a ^ 2 := by linarith only [h3c]
      linarith only [h1, h2b, h3]
    have h3 : (K0bar * Real.log P - innerC0) / P ≤ a⁻¹ := by
      rw [div_le_iff₀ hP0]
      have hm := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr ha0.le)
      rwa [← mul_assoc, inv_mul_cancel₀ ha0.ne', one_mul] at hm
    rw [show (2 : ℝ) / a = a⁻¹ + a⁻¹ by ring]; linarith only [h3]
  · have hprod : c₂ * Ω₁⁻¹ ≤ F1 ^ 2 := by
      rw [sq]; exact mul_le_mul hc2_F1 hΩi_F1 (inv_nonneg.mpr hΩ₁.le) (by linarith only [hF1_ge1])
    have hν_le : ν * (c₂ * Ω₁⁻¹) ≤ c₂ * Ω₁⁻¹ := mul_le_of_le_one_left (by positivity) hν1.le
    exact ((by linarith only [hM_F1sq, hprod, hν_le, hF1sq] : 32 * ν * c₂ * Ω₁⁻¹ ≤ Mconst).trans hM_le_P14).trans hP14_le
  · have h3a : 64 * (Htarget + 8) * a ^ 2 ≤ P ^ (1 / 4 : ℝ) :=
      (mul_le_mul (by linarith only [hM_F1, hHt_F1, hF1_ge1]) haD2 (by positivity) hMconst_pos.le).trans hP_qtr
    have h3b : Ω₁⁻¹ ≤ P ^ (1 / 4 : ℝ) := (by linarith only [hM_F1, hΩi_F1, hF1_ge1] : Ω₁⁻¹ ≤ Mconst).trans hM_le_P14
    have h3 : 64 * (Htarget + 8) * Ω₁⁻¹ * a ^ 2 ≤ P ^ (1 / 2 : ℝ) := by
      calc 64 * (Htarget + 8) * Ω₁⁻¹ * a ^ 2 = (64 * (Htarget + 8) * a ^ 2) * Ω₁⁻¹ := by ring
        _ ≤ P ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ) := mul_le_mul h3a h3b (by positivity) (by positivity)
        _ ≤ P ^ (1 / 2 : ℝ) := hP14_sq
    exact h3.trans (hP12_le.trans (by nlinarith only [hP1]))
  · have h1 := (by linarith only [hM_F1, hΩ_F1, hF1_ge1] : 4 * (2 * Ω₁ + 7) ≤ Mconst).trans (hM_le_P14.trans hP14_le)
    nlinarith only [h1, hP1]
  · exact (by linarith only [hM_1, hM_F1, hF1_ge1] : (9 : ℝ) ≤ Mconst).trans hM_le_P14
  · have h1 := (by linarith only [hM_F1, hc0_F1, hF1_ge1] : 4 * (|innerC0| + 1) ≤ Mconst).trans (hM_le_P14.trans hP14_le)
    exact h1
  · have hprod : d0inv * W1 ≤ F1 ^ 2 := by
      rw [sq]; exact mul_le_mul hd0_F1 hW1_F1 hW1 (by linarith only [hF1_ge1])
    have h1 : 4 * d0inv * W1 ≤ P ^ (1 / 4 : ℝ) :=
      (by linarith only [hM_F1sq, hprod, hF1sq] : 4 * d0inv * W1 ≤ Mconst).trans hM_le_P14
    calc 4 * d0inv * Np.eval a * W1 = (4 * d0inv * W1) * Np.eval a := by ring
      _ ≤ P ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ) := mul_le_mul h1 hNp_P14 (Np.eval_nonneg ha0.le) (by positivity)
      _ ≤ P := hP14_sq.trans hP12_le

end FastColHelpers

/-! ### Main Theorem: `#55 uc8:fastcol` (`uc8_fastcol_statement'`) -/

set_option maxHeartbeats 800000 in
/-- **#55 Lemma `uc8:fastcol` (`DynStmtR5.uc8_fastcol_statement'`, paper line 28296)**:
proved from `Need.frozenallv4_five PF` alone (zero additional `Need.*` hypotheses). -/
theorem uc8_fastcol_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (hfive : Need.frozenallv4_five PF) :
    uc8_fastcol_statement' PF := by
  intro hν23 hν1 Np ch Cf cf ηh Htarget hch hCf hcf hHt
  have hν12 : 1 / 2 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  obtain ⟨Ω₁, Cfive, Nfive, βfive, hΩ₁, hCfive, hβfive_min, hfive_all⟩ := hfive
  obtain ⟨βreg, hβreg2, hreg_all⟩ := profile_baseline_large hν12 hν1
  obtain ⟨βcls, hβcls_min, hcls_all⟩ := phi_classical_ode PF hν12 hν1
  obtain ⟨Cpin, hCpin, hpin_all⟩ := pin_bounds_of_H5 PF.hwPin Np
  set c₂ : ℝ := √(Ω₁ / (32 * ν))
  have hc₂_pos : 0 < c₂ := Real.sqrt_pos.mpr (by positivity)
  have hνc₂_sq : ν * c₂ ^ 2 = Ω₁ / 32 := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [hν0.ne']
  set K0bar : ℝ := max 10 ((Htarget + 12) / cf + 1)
  have hK0bar_10 : 10 ≤ K0bar := le_max_left _ _
  have hK0bar_cf : (Htarget + 12) / cf + 1 ≤ K0bar := le_max_right _ _
  set Kf : ℝ := K0bar + (Htarget + 8) / c₂ + 2
  have hKf_pos : 0 < Kf := by positivity
  refine ⟨Kf, 10, hKf_pos, by norm_num, fun C hCH hKf_Kin hK_10 => ?_⟩
  set Np1 : PosPoly := Np.add (PosPoly.const 1 one_pos)
  set E1_poly : PosPoly := PosPoly.linear 2 (200 * ν⁻¹) (by norm_num) (by positivity)
  set V_poly : PosPoly := (PosPoly.const 100 (by norm_num)).mul (Np1.mul E1_poly)
  set H_poly : PosPoly := (PosPoly.const (6 * (1 + 96 * ν⁻¹ / Ω₁)) (by positivity)).mul V_poly
  set D3_poly : PosPoly := (PosPoly.const (80 * ν⁻¹ * (3 * Ω₁ + 30)) (by positivity)).mul H_poly
  set Dg_poly : PosPoly := (PosPoly.const (16 * ν⁻¹ * (3 * Ω₁ + 30)) (by positivity)).mul H_poly
  set Ntot : PosPoly :=
    ((PosPoly.const (200 * (Cpin + 1) * (Ω₁⁻¹ + 1) * (ν⁻¹ + 1)) (by positivity)).mul
      (H_poly.add (D3_poly.add (Dg_poly.add (Np1.mul (D3_poly.add E1_poly)))))).add
    ((Np1.pow 6).mul (Dg_poly.add (PosPoly.const 10 (by norm_num))))
  set F1 : ℝ :=
    1 + C.K + K0bar + Kf + C.M + |innerC0| + |ηh| + Cf + cf⁻¹ + Ω₁ + Ω₁⁻¹ + c₂ + Htarget +
    Cpin + ν⁻¹ + (∫ η, |wPin η|) + |∫ η, wPin η * deriv innerTheta η|⁻¹ +
    Real.exp (cf * |ηh|) + (1 + C.K) ^ Np.deg
  set F2 : ℝ := 1 + Nfive.eval 1 + Np.eval 1 + H_poly.eval 1
  set Mconst : ℝ := 10 ^ 6 * F1 ^ 2 * F2 ^ 2
  set Ddeg : ℕ := 20 + Nfive.deg + 10 * Np.deg + H_poly.deg
  have hW1_nn : 0 ≤ ∫ η, |wPin η| := integral_nonneg fun _ => abs_nonneg _
  have hd0_inv_nn : 0 ≤ |∫ η, wPin η * deriv innerTheta η|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
  have hCK0 : 0 ≤ C.K := by linarith
  have hF1_ge1 : 1 ≤ F1 := by
    have := C.hM_pos; unfold F1
    have hrest : 0 ≤ C.K + K0bar + Kf + C.M + |innerC0| + |ηh| + Cf + cf⁻¹ + Ω₁ + Ω₁⁻¹ + c₂ +
        Htarget + Cpin + ν⁻¹ + (∫ η, |wPin η|) + |∫ η, wPin η * deriv innerTheta η|⁻¹ +
        Real.exp (cf * |ηh|) + (1 + C.K) ^ Np.deg := by positivity
    linarith
  have hF2_ge1 : 1 ≤ F2 := by
    have := Nfive.eval_pos zero_le_one; have := Np.eval_pos zero_le_one
    have := H_poly.eval_pos zero_le_one; unfold F2; linarith
  have hMconst_pos : 0 < Mconst := by unfold Mconst; positivity
  obtain ⟨A0, hA0_50, hA0_dom⟩ := exists_A0_dom hMconst_pos Ddeg hcf hHt
  set βstar : ℝ := max (max βmin (max βfive (max βreg βcls)))
    (Real.exp (A0 + 10 + 10 * |ηh| + 10 * |innerC0|))
  refine ⟨Ntot, βstar, le_trans (le_max_left _ _) (le_max_left _ _), fun β hβ hβs hH hQ => ?_⟩
  have hβfive : βfive ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hβs)
  have hβreg : βreg ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβs))
  have hβcls : βcls ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβs)))
  have hβexp : Real.exp (A0 + 10 + 10 * |ηh| + 10 * |innerC0|) ≤ β := le_trans (le_max_right _ _) hβs
  obtain ⟨ha50, hP1e8, hβP, hPea, hlogβP, hlogPa, hμ0, hμa4, hEf_pos, hfc, _, _, hw'c, hEc, _, _, hhot_base⟩ :=
    hreg_all β hβreg
  set a : ℝ := refA ν β
  set P : ℝ := refP ν β
  set μ : ℝ := refMu ν β
  set D := PF.coupled β hβ
  set S := PF.five β hβ
  set E : ℝ → ℝ := profEvalE ν β
  set f : ℝ → ℝ := profF ν β
  set u : ℝ → ℝ := S.phiU .fast
  set v : ℝ → ℝ := S.phiV .fast
  set lam : ℝ := S.eig .fast
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hPa3 : Real.exp (a / 3) ≤ P := Pstar_ge_exp_div_three ha50
  have hlogP10 : 10 ≤ Real.log P := by
    have := Real.log_le_log (Real.exp_pos _) hPa3; rw [Real.log_exp] at this; linarith
  have hlogP0 : 0 < Real.log P := by linarith
  have hlogβ : A0 + 10 + 10 * |ηh| + 10 * |innerC0| ≤ Real.log β := by
    have := Real.log_le_log (Real.exp_pos _) hβexp; rwa [Real.log_exp] at this
  have haA0 : A0 ≤ a := by linarith [abs_nonneg ηh, abs_nonneg innerC0]
  have hηh_logP : |ηh| ≤ Real.log P := by linarith [abs_nonneg innerC0, abs_nonneg ηh]
  obtain ⟨hM_dom, hM_exp_dom⟩ := hA0_dom a haA0
  have hP_qtr : Mconst * a ^ Ddeg ≤ P ^ (1 / 4 : ℝ) := by
    have h1 : Real.exp (a / 12) = Real.exp (a / 3) ^ (1 / 4 : ℝ) := by
      rw [← Real.exp_mul]; congr 1; ring
    calc Mconst * a ^ Ddeg ≤ Real.exp (a / 12) := hM_dom
      _ = Real.exp (a / 3) ^ (1 / 4 : ℝ) := h1
      _ ≤ P ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hPa3 (by norm_num)
  have hP14_sq : P ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ) ≤ P ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hP0]; norm_num
  have hP12_le : P ^ (1 / 2 : ℝ) ≤ P := by
    calc P ^ (1 / 2 : ℝ) ≤ P ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
      _ = P := Real.rpow_one P
  have hP14_le : P ^ (1 / 4 : ℝ) ≤ P := by
    calc P ^ (1 / 4 : ℝ) ≤ P ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
      _ = P := Real.rpow_one P
  have hscale := fastcol_scale_bounds hν0 hν1 ha1 hP1 hlogPa hCK0 (by linarith only [hK0bar_10]) hKf_pos.le
    C.hM_pos.le hCf hcf hΩ₁ hc₂_pos hHt hCpin hW1_nn hd0_inv_nn rfl rfl rfl rfl hP_qtr hM_exp_dom
    hP14_sq hP12_le hP14_le
  obtain ⟨hCf_P, hCη_P14, hNpK_P14, h10K_P14, hexp_dom, hΩ1_inv_P14, hNfive_P14, hH_P14,
    ha_P14, h6νa_P, hX1_10, hKf_2, hx0_2, hx0_a, h32νc2, h64Ht, h4Ω7, h9_P14, hPc, hPpin, hcut_short_K⟩ := hscale
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hlam_fast, -, -⟩ := hfive_all β hβ hβfive
  obtain ⟨⟨hH1_lo, hH1_hi, -, -, hH1_f⟩, hH2, ⟨hH3a, hH3b⟩, hH4, hH5, -, -, -, -⟩ := hH
  -- Eigenvalue window `(3/4) Ω₁ P² ≤ lam ≤ 2 Ω₁ P²`
  have hlam_lo : (3 / 4) * Ω₁ * P ^ 2 ≤ lam := by
    have h2 : Nfive.eval a / P ≤ Ω₁ / 4 := by
      rw [div_le_iff₀ hP0]
      have h3 : 4 * Ω₁⁻¹ * Nfive.eval a ≤ P :=
        (mul_le_mul hΩ1_inv_P14 hNfive_P14 (Nfive.eval_nonneg ha0.le) (by positivity)).trans (hP14_sq.trans hP12_le)
      have hm := mul_le_mul_of_nonneg_left h3 (show 0 ≤ Ω₁ / 4 by positivity)
      have e : Ω₁ / 4 * (4 * Ω₁⁻¹ * Nfive.eval a) = Nfive.eval a := by field_simp [hΩ₁.ne']
      linarith only [hm, e]
    have hlo := (abs_le.mp hlam_fast).1
    have h3 : (3 / 4) * Ω₁ ≤ lam / P ^ 2 := by linarith only [hlo, h2]
    have h4 := (le_div_iff₀ (show 0 < P ^ 2 by positivity)).mp h3
    linarith only [h4]
  have hlam_hi : lam ≤ 2 * Ω₁ * P ^ 2 := by
    have h2 : Nfive.eval a / P ≤ Ω₁ := by
      rw [div_le_iff₀ hP0]
      have h3 : 4 * Ω₁⁻¹ * Nfive.eval a ≤ P :=
        (mul_le_mul hΩ1_inv_P14 hNfive_P14 (Nfive.eval_nonneg ha0.le) (by positivity)).trans (hP14_sq.trans hP12_le)
      have hm := mul_le_mul_of_nonneg_left h3 hΩ₁.le
      have e : Ω₁ * (4 * Ω₁⁻¹ * Nfive.eval a) = 4 * Nfive.eval a := by field_simp [hΩ₁.ne']
      linarith only [hm, e, Nfive.eval_nonneg ha0.le]
    have hhi := (abs_le.mp hlam_fast).2
    have h3 : lam / P ^ 2 ≤ 2 * Ω₁ := by linarith only [hhi, h2]
    have h4 := (div_le_iff₀ (show 0 < P ^ 2 by positivity)).mp h3
    linarith only [h4]
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_lo
  have hlam_mu_ge : (1 / 2) * Ω₁ * P ^ 2 ≤ lam - μ := by
    have h1 : 4 * Ω₁⁻¹ * a ≤ P ^ 2 :=
      (mul_le_mul hΩ1_inv_P14 ha_P14 ha0.le (by positivity)).trans (hP14_sq.trans (hP12_le.trans (by nlinarith only [hP1])))
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Ω₁ / 16 by positivity)
    have e : Ω₁ / 16 * (4 * Ω₁⁻¹ * a) = a / 4 := by field_simp [hΩ₁.ne']; ring
    have e2 : Ω₁ / 16 * P ^ 2 = (1 / 16) * (Ω₁ * P ^ 2) := by ring
    have hnn : 0 ≤ Ω₁ * P ^ 2 := by positivity
    rw [e, e2] at hm
    have hlo' : (3 / 4) * (Ω₁ * P ^ 2) ≤ lam := by linarith only [hlam_lo]
    have hgoal : (1 / 2) * (Ω₁ * P ^ 2) ≤ lam - μ := by linarith only [hm, hlo', hμa4, hnn]
    linarith only [hgoal]
  have hlam_a8 : a / 8 ≤ lam - μ := by
    have h1 : 4 * Ω₁⁻¹ * a ≤ P ^ 2 :=
      (mul_le_mul hΩ1_inv_P14 ha_P14 ha0.le (by positivity)).trans (hP14_sq.trans (hP12_le.trans (by nlinarith only [hP1])))
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Ω₁ / 8 by positivity)
    have e : Ω₁ / 8 * (4 * Ω₁⁻¹ * a) = a / 2 := by field_simp [hΩ₁.ne']; ring
    have e2 : Ω₁ / 8 * P ^ 2 = (1 / 8) * (Ω₁ * P ^ 2) := by ring
    have hnn : 0 ≤ Ω₁ * P ^ 2 := by positivity
    rw [e, e2] at hm
    have hmu' : (1 / 2) * (Ω₁ * P ^ 2) ≤ lam - μ := by linarith only [hlam_mu_ge]
    linarith only [hm, hmu', hnn, ha0]
  have hlam_a4 : a / 4 ≤ lam := by
    have h1 : 4 * Ω₁⁻¹ * a ≤ P ^ 2 :=
      (mul_le_mul hΩ1_inv_P14 ha_P14 ha0.le (by positivity)).trans (hP14_sq.trans (hP12_le.trans (by nlinarith only [hP1])))
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Ω₁ / 8 by positivity)
    have e : Ω₁ / 8 * (4 * Ω₁⁻¹ * a) = a / 2 := by field_simp [hΩ₁.ne']; ring
    have e2 : Ω₁ / 8 * P ^ 2 = (1 / 8) * (Ω₁ * P ^ 2) := by ring
    have hnn : 0 ≤ Ω₁ * P ^ 2 := by positivity
    rw [e, e2] at hm
    have hlo' : (3 / 4) * (Ω₁ * P ^ 2) ≤ lam := by linarith only [hlam_lo]
    linarith only [hm, hlo', hnn, ha0]
  -- Step 0: Profile `E` and `E * f` bounds
  have hK0_le_K : K0bar ≤ C.K := by
    have : K0bar ≤ Kf := by unfold Kf; linarith [show 0 ≤ (Htarget + 8) / c₂ + 2 by positivity]
    have : C.Kin < C.M := by linarith [C.hM_gt_Kin]
    have : C.M ≤ C.K := by linarith [C.hK_ge_M, abs_nonneg innerC0]
    linarith
  obtain ⟨hE_global, hEf_hot, hEf_global⟩ := fastcol_E_bounds hν0 hν1 ha0 hP0 hP1 hCf hcf hHt
    hK_10 hK0bar_10 hK0bar_cf hK0_le_K hPa3 hlogPa hlogP10 hηh_logP hCf_P hCη_P14 hNpK_P14
    h10K_P14 hP14_sq hP12_le hP14_le hexp_dom hEf_pos (fun x hx => (hhot_base x hx).2.2)
    (fun x hx => (hH1_f x hx).2.1.trans (hH1_f x hx).2.2) hH2
    (fun x hx hη hx2 => (hH3a x hx hη hx2).2) (fun x hx => (hH3b x hx).2.2) hH4
  -- Classical ODE and `PolyGrowth`
  obtain ⟨u1, u2, v1, v2, hu_d, hu1_d, hv_d, hv1_d, hu1_c, hu2_c, hv1_c, hv2_c,
    hu1_0, hv1_0, -, hode⟩ := hcls_all β hβ hβcls .fast
  have hdu : deriv u = u1 := funext fun x => (hu_d x).deriv
  have hdv : deriv v = v1 := funext fun x => (hv_d x).deriv
  obtain ⟨Cφ, hCφ⟩ := hQ
  have pu : PolyGrowth u := ⟨Cφ, 1, fun x hx => by
    rw [pow_one]; have := hCφ x hx; linarith [abs_nonneg (v x), abs_nonneg (deriv u x), abs_nonneg (deriv v x)]⟩
  have pv : PolyGrowth v := ⟨Cφ, 1, fun x hx => by
    rw [pow_one]; have := hCφ x hx; linarith [abs_nonneg (u x), abs_nonneg (deriv u x), abs_nonneg (deriv v x)]⟩
  have pu1 : PolyGrowth u1 := ⟨Cφ, 1, fun x hx => by
    rw [pow_one, ← hdu]; have := hCφ x hx; linarith [abs_nonneg (u x), abs_nonneg (v x), abs_nonneg (deriv v x)]⟩
  have pv1 : PolyGrowth v1 := ⟨Cφ, 1, fun x hx => by
    rw [pow_one, ← hdv]; have := hCφ x hx; linarith [abs_nonneg (u x), abs_nonneg (v x), abs_nonneg (deriv u x)]⟩
  have pE : PolyGrowth E := ⟨6 * P ^ 2, 0, fun x hx => by
    rw [pow_zero, mul_one, abs_of_pos (hEf_pos x hx).2]; exact hE_global x hx⟩
  have pEf : PolyGrowth (fun x => E x * f x) := ⟨10 * P ^ 2, 0, fun x hx => by
    rw [pow_zero, mul_one, abs_of_pos (mul_pos (hEf_pos x hx).2 (hEf_pos x hx).1)]; exact hEf_global x hx⟩
  have pu2 : PolyGrowth u2 := by
    obtain ⟨Cu2, Ju2, hCu2⟩ := ((((PolyGrowth.const a).mul PolyGrowth.id').mul pu1).add
      (((((PolyGrowth.const (lam - μ)).add pE).mul pu).add (pEf.mul pv)))).const_mul ν⁻¹
    refine ⟨Cu2, Ju2, fun x hx => ?_⟩
    have h1 := (hode x hx).2.2.2.2.1
    have hu2_eq : u2 x = ν⁻¹ * (a * x * u1 x + ((lam - μ + E x) * u x + E x * f x * v x)) := by
      have : ν * u2 x = a * x * u1 x + ((lam - μ + E x) * u x + E x * f x * v x) := by linarith
      rw [← this]; field_simp [hν0.ne']
    rw [hu2_eq]; exact hCu2 x hx
  have pv2 : PolyGrowth v2 := by
    obtain ⟨Cv2, Jv2, hCv2⟩ := ((((PolyGrowth.const a).mul PolyGrowth.id').mul pv1).add
      ((PolyGrowth.const lam).mul pv)).sub (((PolyGrowth.const ν⁻¹).mul ((pE.mul pu).add (pEf.mul pv))))
    refine ⟨Cv2, Jv2, fun x hx => ?_⟩
    have h2 := (hode x hx).2.2.2.2.2
    rw [show v2 x = a * x * v1 x + lam * v x - ν⁻¹ * (E x * u x + E x * f x * v x) by linarith]
    exact hCv2 x hx
  have hnorm_uv : ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x ≤ 2 := by
    have hx2 := (x2Norm_phi_equiv S .fast).2.1
    rw [S.hnorm_fast, mul_one] at hx2; unfold x2Norm at hx2
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx2 2
    rwa [Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (by positivity) (gw_pos a x).le),
      Real.sq_sqrt (by norm_num)] at hsq
  have hx0_1 : 1 ≤ cutPoint K0bar P := by
    unfold cutPoint; have hc := innerC0_bounds
    have hnum : 0 ≤ K0bar * Real.log P - innerC0 := by
      have := mul_le_mul_of_nonneg_right hK0bar_10 hlogP0.le; linarith [hc.2]
    linarith [div_nonneg hnum hP0.le]
  -- Steps 1–2: Energy & Sobolev strip bound
  have hE1_eq : E1_poly.eval a = 200 * ν⁻¹ * a + 2 := by
    unfold E1_poly; rw [PosPoly.eval_linear]; ring
  have hV_eq : V_poly.eval a = 100 * (Np.eval a + 1) * E1_poly.eval a := by
    unfold V_poly Np1; rw [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]; ring
  obtain ⟨hiu, _, hiu1, hiv1, hiu_le, hE1_tot, hval_strip⟩ := fastcol_energy_sobolev
    hν0 hν1 ha50 hP1 (Np.eval_pos ha0.le) hlam_pos (by linarith) hx0_1 hx0_a hH1_lo
    hE1_eq hV_eq hEc hfc hEf_pos hE_global hEf_global hu_d hu1_d hv_d hv1_d
    hu1_c hu2_c hv1_c hv2_c hu1_0 hv1_0 pu pv pu1 pv1 pu2 pv2 pE pEf
    (fun x hx => (hode x hx).2.2.2.2.1) (fun x hx => (hode x hx).2.2.2.2.2) hnorm_uv
  -- Step 3: Global value bound
  have hH_eq : H_poly.eval a = 6 * (1 + 96 * ν⁻¹ / Ω₁) * V_poly.eval a := by
    unfold H_poly; rw [PosPoly.eval_mul, PosPoly.eval_const]
  have hval_global := fastcol_val_global hν12 hν1 ha50 hP1e8 hΩ₁ hHt hx0_1
    (V_poly.eval_nonneg ha0.le) hH_eq hlam_lo hlam_mu_ge hlam_a8 hlam_a4 hΩ1_inv_P14 hP14_sq hP12_le hP14_le
    hEf_pos hE_global hEf_hot hu_d hu1_d hv_d hv1_d hCφ
    (fun x hx => (hode x hx).2.2.1) (fun x hx => (hode x hx).2.2.2.1) hval_strip
  -- Steps 4–5: Derivative bounds on `[0, 3]` and `[0, ∞)`
  have hD3_eq : D3_poly.eval a = 80 * ν⁻¹ * (3 * Ω₁ + 30) * H_poly.eval a := by
    unfold D3_poly; rw [PosPoly.eval_mul, PosPoly.eval_const]
  have hDg_eq : Dg_poly.eval a = 16 * ν⁻¹ * (3 * Ω₁ + 30) * H_poly.eval a := by
    unfold Dg_poly; rw [PosPoly.eval_mul, PosPoly.eval_const]
  obtain ⟨hderiv_3, hderiv_global⟩ := fastcol_deriv_bounds hν0 hν1 ha50 hP1e8 hμ0 hΩ₁
    (H_poly.eval_pos ha0.le) hD3_eq hDg_eq hlam_mu_ge hlam_hi h6νa_P hEc hfc hEf_pos
    hE_global hEf_global hu_d hu1_d hv_d hv1_d hu1_c hv1_c pu pv pu1 pv1 pE pEf
    (fun x hx => (hode x hx).2.2.2.2.1) (fun x hx => (hode x hx).2.2.2.2.2) hval_global
  -- Step 6: Fuel tail on `x ≥ cutPoint Kf P`
  have hfuel_tail := fastcol_fuel_tail hν0 hν1 ha50 hP1e8 hμ0 hΩ₁ hc₂_pos hνc₂_sq hHt rfl
    (H_poly.eval_nonneg ha0.le) hlogP0 hlogPa hlam_mu_ge hlam_a8 hlam_hi hx0_1 hx0_2
    hX1_10 hKf_2 h32νc2 hH_P14 hΩ1_inv_P14 h64Ht h4Ω7 h9_P14 hP14_sq hP12_le hP14_le
    hEc hfc hEf_pos hE_global hEf_hot hu_d hu1_d hv_d hCφ pu pv pu1 pE pEf
    (fun x hx => (hode x hx).2.2.1) (fun x hx => (hode x hx).2.2.2.2.1) hval_global
  -- Step 7: Assemble all 7 conclusions
  have hNp1_ge1 : 1 ≤ Np1.eval a := by
    unfold Np1; rw [PosPoly.eval_add, PosPoly.eval_const]; linarith only [Np.eval_nonneg ha0.le]
  have hNp_le_Np1 : Np.eval a ≤ Np1.eval a := by
    unfold Np1; rw [PosPoly.eval_add, PosPoly.eval_const]; linarith only []
  have hE1_ge1 : 1 ≤ E1_poly.eval a := by
    have hνa : 0 ≤ 200 * ν⁻¹ * a := by positivity
    linarith only [hE1_eq, hνa]
  have hNtot_expand :
      Ntot.eval a = 200 * (Cpin + 1) * (Ω₁⁻¹ + 1) * (ν⁻¹ + 1) *
        (H_poly.eval a + D3_poly.eval a + Dg_poly.eval a + Np1.eval a * (D3_poly.eval a + E1_poly.eval a)) +
        Np1.eval a ^ 6 * (Dg_poly.eval a + 10) := by
    simp only [Ntot, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow]; ring
  have hcoef_ge : 200 * (Cpin + 1) * (Ω₁⁻¹ + 1) * (ν⁻¹ + 1) ≥ 200 := by
    have h1 : 1 ≤ Cpin + 1 := by linarith only [hCpin]
    have h2 : 1 ≤ Ω₁⁻¹ + 1 := by linarith only [inv_pos.mpr hΩ₁]
    have h3 : 1 ≤ ν⁻¹ + 1 := by linarith only [inv_pos.mpr hν0]
    have h12 : 1 ≤ (Cpin + 1) * (Ω₁⁻¹ + 1) := by nlinarith only [h1, h2]
    nlinarith only [h12, h3]
  have hH0_nn := H_poly.eval_nonneg ha0.le
  have hD3_nn := D3_poly.eval_nonneg ha0.le
  have hDg_nn := Dg_poly.eval_nonneg ha0.le
  have hH_le_N : H_poly.eval a ≤ Ntot.eval a := by
    rw [hNtot_expand]
    have hp1 : 0 ≤ Np1.eval a ^ 6 * (Dg_poly.eval a + 10) := by positivity
    have hp2 : 0 ≤ Np1.eval a * (D3_poly.eval a + E1_poly.eval a) := by positivity
    nlinarith only [hcoef_ge, hH0_nn, hD3_nn, hDg_nn, hp1, hp2]
  have hD3_le_N : D3_poly.eval a ≤ Ntot.eval a := by
    rw [hNtot_expand]
    have hp1 : 0 ≤ Np1.eval a ^ 6 * (Dg_poly.eval a + 10) := by positivity
    have hp2 : 0 ≤ Np1.eval a * (D3_poly.eval a + E1_poly.eval a) := by positivity
    nlinarith only [hcoef_ge, hH0_nn, hD3_nn, hDg_nn, hp1, hp2]
  have hDg_le_N : Dg_poly.eval a ≤ Ntot.eval a := by
    rw [hNtot_expand]
    have hp1 : 0 ≤ Np1.eval a ^ 6 * (Dg_poly.eval a + 10) := by positivity
    have hp2 : 0 ≤ Np1.eval a * (D3_poly.eval a + E1_poly.eval a) := by positivity
    nlinarith only [hcoef_ge, hH0_nn, hD3_nn, hDg_nn, hp1, hp2]
  have hcf_bd : |S.pinCoeff .fast| ≤ 3 * Cpin * H_poly.eval a := by
    rw [pinCoeff_eq_pinFnAt]; unfold pinFnAt
    have hZ1 : 1 ≤ C.K * Real.log P := by nlinarith only [hK_10, hlogP10]
    obtain ⟨-, hpin⟩ := hpin_all ha0 hP0 hZ1 hw'c hPc hPpin hH5
    have hbd := hpin u v (3 * H_poly.eval a * P) fun x hx hη => by
      have hx2 : x ≤ 2 := by
        unfold etaCoord at hη
        have h1 : P * (x - 1) ≤ P / 4 := by
          have hη2 := (abs_le.mp hη).2
          have h10 : 0 ≤ C.K * Real.log P := by positivity
          linarith only [hη2, neg_abs_le innerC0, hcut_short_K, h10]
        nlinarith only [h1, hP0]
      have hvx := le_trans (le_add_of_nonneg_left (abs_nonneg (u x))) (hval_global x hx)
      have hHP : 0 ≤ H_poly.eval a * P := mul_nonneg hH0_nn hP0.le
      nlinarith only [hvx, hx2, hHP]
    have e : Cpin / P * (3 * H_poly.eval a * P) = 3 * Cpin * H_poly.eval a := by field_simp [hP0.ne']
    rwa [e] at hbd
  refine ⟨fun x hx => ⟨(hval_global x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH_le_N hP0.le) (by linarith only [hx])),
      by rw [hdu, hdv]; exact (hderiv_global x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDg_le_N (by positivity)) (by linarith only [hx]))⟩,
    fun x hx => by rw [hdu, hdv]; exact (hderiv_3 x hx).trans (mul_le_mul_of_nonneg_right hD3_le_N (by positivity)),
    fun x hx => by rw [hdu]; exact hfuel_tail x hx,
    ?_, ?_, ?_, ?_⟩
  · -- Conclusion 4: `prepFnNorm` of `dilOp`
    refine fastcol_prep_dil ha50 hP1e8 hCH (by linarith only [C.hJsp]) hKf_Kin
      (hx0_1.trans (cutPoint_mono hP1 (by unfold Kf; linarith only [show 0 ≤ (Htarget + 8) / c₂ + 2 by positivity])))
      hE1_ge1 hD3_nn hDg_nn hNp1_ge1 (hH1_hi.trans hNp_le_Np1) ?_
      hu_d hv_d hu1_c hv1_c pu1 pv1 hiu1 hiv1 hE1_tot hderiv_3 hderiv_global hfuel_tail
    rw [hNtot_expand]
    have hNp56 : Np1.eval a ^ 5 ≤ Np1.eval a ^ 6 := pow_le_pow_right₀ hNp1_ge1 (by omega)
    have hNp6_ge1 : 1 ≤ Np1.eval a ^ 6 := one_le_pow₀ hNp1_ge1
    have h6 : E1_poly.eval a ≤ Np1.eval a * E1_poly.eval a := le_mul_of_one_le_left (by linarith only [hE1_ge1]) hNp1_ge1
    have h7 : Np1.eval a ^ 5 * Dg_poly.eval a ≤ Np1.eval a ^ 6 * Dg_poly.eval a := mul_le_mul_of_nonneg_right hNp56 hDg_nn
    have h8 : 0 ≤ Np1.eval a * (D3_poly.eval a + E1_poly.eval a) := by positivity
    nlinarith only [hcoef_ge, hH0_nn, hD3_nn, hDg_nn, hNp6_ge1, h6, h7, h8]
  · -- Conclusion 5: `y0FnNorm`
    unfold y0FnNorm
    have hstrip_M : stripSupFn P C.M u v ≤ 3 * H_poly.eval a * P := by
      unfold stripSupFn
      refine Real.sSup_le ?_ (by positivity)
      rintro _ ⟨x, hx, rfl⟩
      have hx2 : x ≤ 2 := by
        have hM_lt_K : C.M ≤ C.K := by linarith only [C.hK_ge_M, C.hM_pos, abs_nonneg innerC0]
        have hη : etaCoord P x ≤ C.K * Real.log P :=
          (le_abs_self _).trans (hx.2.trans (mul_le_mul_of_nonneg_right hM_lt_K hlogP0.le))
        unfold etaCoord at hη
        have h1 : P * (x - 1) ≤ P / 4 := by linarith only [hη, neg_abs_le innerC0, hcut_short_K]
        nlinarith only [h1, hP0]
      have hmax : max |u x| |v x| ≤ |u x| + |v x| :=
        max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
      have hHP : 0 ≤ H_poly.eval a * P := mul_nonneg hH0_nn hP0.le
      nlinarith only [hmax, hval_global x hx.1, hx2, hHP]
    have hE_u : a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * u x) ≤ 4 * P := by
      have ha4 : a ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
      have hxE : xNorm a (fun x => √(E x) * u x) ≤ 4 * P := by
        unfold xNorm
        have hint_Eu : IntegrableOn (fun x => (√(E x) * u x) ^ 2 * gw a x) (Ioi 0) :=
          ((pE.mul (pu.pow 2)).integrableOn ha0 (hEc.mul fun x _ => ((hu_d x).continuousAt.pow 2).continuousWithinAt)).congr_fun
            (fun x hx => by rw [mul_pow, Real.sq_sqrt (hEf_pos x hx.le).2.le]) measurableSet_Ioi
        have hmono : ∫ x in Ioi (0 : ℝ), (√(E x) * u x) ^ 2 * gw a x ≤
            ∫ x in Ioi (0 : ℝ), (6 * P ^ 2) * (u x ^ 2 * gw a x) := by
          refine setIntegral_mono_on hint_Eu (hiu.const_mul _) measurableSet_Ioi fun x hx => ?_
          rw [mul_pow, Real.sq_sqrt (hEf_pos x hx.le).2.le]
          have hm := mul_le_mul_of_nonneg_right (hE_global x hx.le) (mul_nonneg (sq_nonneg (u x)) (gw_pos a x).le)
          linarith only [hm]
        rw [integral_const_mul] at hmono
        have hsq16 : ∫ x in Ioi (0 : ℝ), (√(E x) * u x) ^ 2 * gw a x ≤ (4 * P) ^ 2 := by
          nlinarith only [hmono, hiu_le, sq_nonneg P]
        exact (Real.sqrt_le_sqrt hsq16).trans (by rw [Real.sqrt_sq (by positivity)])
      calc a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * u x)
          ≤ 1 * (4 * P) := mul_le_mul ha4 hxE (xNorm_nonneg _ _) zero_le_one
        _ = 4 * P := one_mul _
    have h4 : 3 * H_poly.eval a + 4 ≤ Ntot.eval a := by
      rw [hNtot_expand]
      have hNp6_ge1 : 1 ≤ Np1.eval a ^ 6 := one_le_pow₀ hNp1_ge1
      have h8 : 0 ≤ Np1.eval a * (D3_poly.eval a + E1_poly.eval a) := by positivity
      nlinarith only [hcoef_ge, hH0_nn, hD3_nn, hDg_nn, hNp6_ge1, h8]
    nlinarith only [hstrip_M, hE_u, h4, hP0]
  · -- Conclusion 6: `|S.pinCoeff .fast| ≤ Ntot.eval a`
    refine hcf_bd.trans ?_
    rw [hNtot_expand]
    have h3C : 3 * Cpin ≤ 200 * (Cpin + 1) * (Ω₁⁻¹ + 1) * (ν⁻¹ + 1) := by
      have h1 : 1 ≤ Ω₁⁻¹ + 1 := by linarith only [inv_pos.mpr hΩ₁]
      have h2 : 1 ≤ ν⁻¹ + 1 := by linarith only [inv_pos.mpr hν0]
      have h12 : 1 ≤ (Ω₁⁻¹ + 1) * (ν⁻¹ + 1) := by nlinarith only [h1, h2]
      have hmul : (Cpin + 1) * ((Ω₁⁻¹ + 1) * (ν⁻¹ + 1)) ≥ Cpin + 1 := by nlinarith only [h12, hCpin]
      have heq : 200 * (Cpin + 1) * (Ω₁⁻¹ + 1) * (ν⁻¹ + 1) = 200 * ((Cpin + 1) * ((Ω₁⁻¹ + 1) * (ν⁻¹ + 1))) := by ring
      linarith only [hmul, heq, hCpin]
    have hp1 : 0 ≤ Np1.eval a ^ 6 * (Dg_poly.eval a + 10) := by positivity
    have hp2 : 0 ≤ Np1.eval a * (D3_poly.eval a + E1_poly.eval a) := by positivity
    nlinarith only [h3C, hcoef_ge, hH0_nn, hD3_nn, hDg_nn, hp1, hp2]
  · -- Conclusion 7: `|S.kMode .fast| ≤ Ntot.eval a / P`
    unfold FiveModeData.kMode
    refine (fast_k_bounds (c := (3 / 4) * Ω₁) hP0 (by positivity) hlam_lo hcf_bd).1.trans ?_
    rw [show 3 * Cpin * H_poly.eval a / ((3 / 4) * Ω₁ * P) = (4 * Cpin * Ω₁⁻¹ * H_poly.eval a) / P by
      field_simp [hΩ₁.ne', hP0.ne']]
    apply div_le_div_of_nonneg_right _ hP0.le
    rw [hNtot_expand]
    have h4C : 4 * Cpin * Ω₁⁻¹ ≤ 200 * (Cpin + 1) * (Ω₁⁻¹ + 1) * (ν⁻¹ + 1) := by
      have h1 : 1 ≤ ν⁻¹ + 1 := by linarith only [inv_pos.mpr hν0]
      have h12 : Cpin * Ω₁⁻¹ ≤ (Cpin + 1) * (Ω₁⁻¹ + 1) := by nlinarith only [hCpin, inv_pos.mpr hΩ₁]
      have hnn : 0 ≤ Cpin * Ω₁⁻¹ := mul_nonneg hCpin.le (inv_nonneg.mpr hΩ₁.le)
      nlinarith only [h12, h1, hnn]
    have hp1 : 0 ≤ Np1.eval a ^ 6 * (Dg_poly.eval a + 10) := by positivity
    have hp2 : 0 ≤ Np1.eval a * (D3_poly.eval a + E1_poly.eval a) := by positivity
    nlinarith only [h4C, hcoef_ge, hH0_nn, hD3_nn, hDg_nn, hp1, hp2]

end ThermoBlowup.Dyn.VIIB
