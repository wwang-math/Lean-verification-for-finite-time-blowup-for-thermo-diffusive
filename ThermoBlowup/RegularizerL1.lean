/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Lemma `v3:regularizer`: the integrated estimate

`regularizer_L1`: for `λ + ca > 0`,
`∫_0^∞e^{cat}‖∫_0^∞e^{−λu}K(t + u)du‖dt ≤ (λ + ca)⁻¹∫_0^∞e^{cav}‖K(v)‖dv`
(equation `v3:regularizer-L1`), by Tonelli's theorem and the translation invariance of Lebesgue
measure. It is stated for lower Lebesgue integrals, so that no integrability hypothesis is needed.
-/
import ThermoBlowup.OrdinaryKernel

open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace ThermoBlowup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `∫_0^∞ e^{-ku} du = 1/k` as a lower integral. -/
lemma lintegral_exp_neg_Ioi {k : ℝ} (hk : 0 < k) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-k * u)) = ENNReal.ofReal (1 / k) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (exp_neg_integrableOn_Ioi 0 hk)
    (ae_of_all _ fun u => (Real.exp_pos _).le)]
  rw [integral_exp_mul_Ioi (by linarith : -k < 0) 0]
  congr 1
  simp only [mul_zero, Real.exp_zero]
  field_simp

/-- **Lemma `v3:regularizer`, equation `v3:regularizer-L1`.** For a strongly measurable `K` and
`λ + ca > 0`,
`∫_0^∞e^{cat}‖∫_0^∞e^{−λu}K(t + u)du‖dt ≤ (λ + ca)⁻¹∫_0^∞e^{cav}‖K(v)‖dv`. -/
theorem regularizer_L1 {K : ℝ → X} (hK : StronglyMeasurable K) {lam c a : ℝ}
    (hlc : 0 < lam + c * a) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (c * a * t) *
        ‖∫ u in Ioi (0 : ℝ), Real.exp (-(lam * u)) • K (t + u)‖) ≤
      ENNReal.ofReal (1 / (lam + c * a)) *
        ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (c * a * v) * ‖K v‖) := by
  set k := lam + c * a with hk
  set φ : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal (Real.exp (c * a * v) * ‖K v‖) with hφ
  set E : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (Real.exp (-k * u)) with hE
  have hφm : Measurable φ :=
    ENNReal.measurable_ofReal.comp
      ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
        hK.norm.measurable)
  have hEm : Measurable E :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  -- the pointwise bound
  have hpt : ∀ t, ENNReal.ofReal (Real.exp (c * a * t) *
      ‖∫ u in Ioi (0 : ℝ), Real.exp (-(lam * u)) • K (t + u)‖) ≤
      ∫⁻ u in Ioi (0 : ℝ), E u * φ (t + u) := by
    intro t
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_norm]
    calc ENNReal.ofReal (Real.exp (c * a * t)) *
          ‖∫ u in Ioi (0 : ℝ), Real.exp (-(lam * u)) • K (t + u)‖ₑ
        ≤ ENNReal.ofReal (Real.exp (c * a * t)) *
            ∫⁻ u in Ioi (0 : ℝ), ‖Real.exp (-(lam * u)) • K (t + u)‖ₑ :=
          by gcongr; exact eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (c * a * t)) *
            ‖Real.exp (-(lam * u)) • K (t + u)‖ₑ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ∫⁻ u in Ioi (0 : ℝ), E u * φ (t + u) := by
          refine lintegral_congr fun u => ?_
          rw [← ofReal_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          simp only [hE, hφ]
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          have e : Real.exp (c * a * t) * Real.exp (-(lam * u)) =
              Real.exp (-k * u) * Real.exp (c * a * (t + u)) := by
            rw [← Real.exp_add, ← Real.exp_add, hk]; ring_nf
          rw [← mul_assoc, e, mul_assoc]
  -- the translation
  have htr : ∀ u, 0 < u → ∫⁻ t in Ioi (0 : ℝ), φ (t + u) ≤ ∫⁻ v in Ioi (0 : ℝ), φ v := by
    intro u hu
    have e1 : ∫⁻ t in Ioi (0 : ℝ), φ (t + u) = ∫⁻ t, (Ioi u).indicator φ (t + u) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t => ?_
      by_cases ht : 0 < t
      · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht),
          indicator_of_mem (show t + u ∈ Ioi u by simp [ht])]
      · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
          indicator_of_notMem (show t + u ∉ Ioi u by simp; linarith)]
    rw [e1, lintegral_add_right_eq_self (fun v => (Ioi u).indicator φ v) u,
      lintegral_indicator measurableSet_Ioi]
    exact lintegral_mono_set (Ioi_subset_Ioi hu.le)
  -- Tonelli
  calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (c * a * t) *
        ‖∫ u in Ioi (0 : ℝ), Real.exp (-(lam * u)) • K (t + u)‖)
      ≤ ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), E u * φ (t + u) := lintegral_mono hpt
    _ = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), E u * φ (t + u) := by
        refine lintegral_lintegral_swap ?_
        exact ((hEm.comp measurable_snd).mul
          (hφm.comp (measurable_fst.add measurable_snd))).aemeasurable
    _ = ∫⁻ u in Ioi (0 : ℝ), E u * ∫⁻ t in Ioi (0 : ℝ), φ (t + u) := by
        refine lintegral_congr fun u => ?_
        exact lintegral_const_mul _ (hφm.comp (measurable_id.add measurable_const))
    _ ≤ ∫⁻ u in Ioi (0 : ℝ), E u * ∫⁻ v in Ioi (0 : ℝ), φ v := by
        refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
        exact mul_le_mul' le_rfl (htr u hu)
    _ = (∫⁻ u in Ioi (0 : ℝ), E u) * ∫⁻ v in Ioi (0 : ℝ), φ v := lintegral_mul_const _ hEm
    _ = ENNReal.ofReal (1 / k) * ∫⁻ v in Ioi (0 : ℝ), φ v := by
        rw [lintegral_exp_neg_Ioi hlc]

end ThermoBlowup
