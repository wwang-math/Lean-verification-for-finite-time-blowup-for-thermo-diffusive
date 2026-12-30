/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# The Duhamel operator

For a bounded continuous source `h` on `[0, t₁] × ℝ` and a diffusivity `d > 0`,
`V(t, x) = ∫_0^t S(d(t - s)) h(s)(x) ds` (`duhOp`). This file proves:

* `hasDerivAt_duhOp_x`: `∂ₓV = ∫_0^t ∂ₓS(d(t - s)) h(s) ds` (`duhOpX`), with the integrable
  singularity `(t - s)^{-1/2}`;
* `abs_duhOp_le`, `abs_duhOpX_le`: `|V| ≤ t sup|h|`, `|∂ₓV| ≤ 2 sup|h| √(t/(πd))`;
* `duhOpX_eq_duhOp_deriv`, `hasDerivAt_duhOpX_x`: for `h` that is `C¹` in space with bounded
  derivative `h'`, `∂ₓV = V[h']` and `∂ₓ²V = ∂ₓV[h']`.
-/
import ThermoBlowup.HeatSemigroup
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

open Real Set MeasureTheory Filter Topology
open scoped Interval

namespace ThermoBlowup

/-- The Duhamel operator `V(t, x) = ∫_0^t S(d(t - s)) h(s)(x) ds`. -/
noncomputable def duhOp (d : ℝ) (h : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, heatSG (d * (t - s)) (h s) x

/-- Its space derivative `∫_0^t ∂ₓS(d(t - s)) h(s)(x) ds`. -/
noncomputable def duhOpX (d : ℝ) (h : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, heatSGx (d * (t - s)) (h s) x

/-- Hypotheses on a source: continuous and bounded on `[0, t₁] × ℝ`. -/
structure SourceHyp (t₁ M : ℝ) (h : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry h) (Icc 0 t₁ ×ˢ univ)
  bdd : ∀ s ∈ Icc 0 t₁, ∀ y, |h s y| ≤ M

namespace SourceHyp

variable {t₁ M : ℝ} {h : ℝ → ℝ → ℝ}

lemma M_nonneg (H : SourceHyp t₁ M h) (ht₁ : 0 ≤ t₁) : 0 ≤ M :=
  le_trans (abs_nonneg _) (H.bdd 0 ⟨le_rfl, ht₁⟩ 0)

lemma slice_cont (H : SourceHyp t₁ M h) {s : ℝ} (hs : s ∈ Icc 0 t₁) : Continuous (h s) :=
  H.cont.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨hs, mem_univ y⟩

lemma continuousAt_time (H : SourceHyp t₁ M h) {s : ℝ} (hs : s ∈ Ioo 0 t₁) (y : ℝ) :
    ContinuousAt (fun r => h r y) s := by
  have h1 : ContinuousOn (fun r => h r y) (Icc 0 t₁) :=
    H.cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hr => ⟨hr, mem_univ y⟩
  exact h1.continuousAt (Icc_mem_nhds hs.1 hs.2)

end SourceHyp

lemma heatSG_zero (φ : ℝ → ℝ) (x : ℝ) : heatSG 0 φ x = 0 := by
  unfold heatSG
  simp [heatKernel_zero_time]

lemma heatSGx_zero (φ : ℝ → ℝ) (x : ℝ) : heatSGx 0 φ x = 0 := by
  unfold heatSGx heatKernelX
  simp [heatKernel_zero_time]

lemma abs_heatSG_le {T M : ℝ} {φ : ℝ → ℝ} (hφm : AEStronglyMeasurable φ volume)
    (hM : ∀ y, |φ y| ≤ M) (hT : 0 ≤ T) (x : ℝ) : |heatSG T φ x| ≤ M := by
  rcases hT.lt_or_eq with h | h
  · exact abs_heatConv_le h hφm hM x
  · rw [← h, heatSG_zero, abs_zero]
    exact le_trans (abs_nonneg _) (hM 0)

/-- `s ↦ (c (t - s))^{-1/2}` is integrable on `[0, t]`. -/
lemma intervalIntegrable_inv_sqrt {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => 1 / √(c * (t - s))) volume 0 t := by
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 : ℝ) / 2)) volume t 0 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 := (h1.comp_sub_left t).const_mul (1 / √c)
  simp only [sub_self, sub_zero] at h2
  refine h2.congr fun s hs => ?_
  rw [uIoc_of_le ht] at hs
  have hts : 0 ≤ t - s := by linarith [hs.2]
  rw [Real.sqrt_mul hc.le, Real.sqrt_eq_rpow (t - s), show (-1 : ℝ) / 2 = -(1 / 2) by ring,
    Real.rpow_neg hts, ← one_div, one_div_mul_one_div]

section Op

variable {d t₁ M : ℝ} {h : ℝ → ℝ → ℝ}

lemma ae_ne_point (t : ℝ) : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
  have : volume ({t} : Set ℝ) = 0 := measure_singleton t
  simpa using (measure_eq_zero_iff_ae_notMem.mp this)

/-- The integrand `s ↦ S(d(t - s)) h(s)(x)` is continuous on `(0, t)`. -/
lemma duh_integrand_continuousOn (hd : 0 < d) (H : SourceHyp t₁ M h) {t : ℝ} (ht : t ≤ t₁)
    (x : ℝ) : ContinuousOn (fun s => heatSG (d * (t - s)) (h s) x) (Ioo 0 t) := by
  intro s hs
  have hs1 : s ∈ Ioo 0 t₁ := ⟨hs.1, lt_of_lt_of_le hs.2 ht⟩
  have hnear : ∀ᶠ r in 𝓝 s, r ∈ Icc 0 t₁ := Icc_mem_nhds hs1.1 hs1.2
  apply ContinuousAt.continuousWithinAt
  exact continuousAt_heatConv_param (X := ℝ) (T := fun r => d * (t - r)) (xx := fun _ => x)
    (g := fun r => h r) (M := M) (p := s) (by fun_prop) continuousAt_const
    (mul_pos hd (by linarith [hs.2]))
    (hnear.mono fun r hr => (H.slice_cont hr).aestronglyMeasurable)
    (hnear.mono fun r hr y => H.bdd r hr y) (fun y => H.continuousAt_time hs1 y)

lemma duh_integrandX_continuousOn (hd : 0 < d) (H : SourceHyp t₁ M h) {t : ℝ} (ht : t ≤ t₁)
    (x : ℝ) : ContinuousOn (fun s => heatSGx (d * (t - s)) (h s) x) (Ioo 0 t) := by
  intro s hs
  have hs1 : s ∈ Ioo 0 t₁ := ⟨hs.1, lt_of_lt_of_le hs.2 ht⟩
  have hnear : ∀ᶠ r in 𝓝 s, r ∈ Icc 0 t₁ := Icc_mem_nhds hs1.1 hs1.2
  apply ContinuousAt.continuousWithinAt
  exact continuousAt_heatConvX_param (X := ℝ) (T := fun r => d * (t - r)) (xx := fun _ => x)
    (g := fun r => h r) (M := M) (p := s) (by fun_prop) continuousAt_const
    (mul_pos hd (by linarith [hs.2]))
    (hnear.mono fun r hr => (H.slice_cont hr).aestronglyMeasurable)
    (hnear.mono fun r hr y => H.bdd r hr y) (fun y => H.continuousAt_time hs1 y)

lemma aestronglyMeasurable_of_continuousOn_Ioo {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Ioo 0 t)) : AEStronglyMeasurable f (volume.restrict (Ι 0 t)) := by
  rw [uIoc_of_le ht, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact hf.aestronglyMeasurable measurableSet_Ioo

/-- **The space derivative of the Duhamel operator**, with integrable singularity. -/
theorem hasDerivAt_duhOp_x (hd : 0 < d) (H : SourceHyp t₁ M h) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ t₁) (x : ℝ) : HasDerivAt (duhOp d h t) (duhOpX d h t x) x := by
  have hM0 : 0 ≤ M := H.M_nonneg (le_trans ht0 ht)
  unfold duhOp duhOpX
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x' s => heatSG (d * (t - s)) (h s) x')
    (F' := fun x' s => heatSGx (d * (t - s)) (h s) x') (x₀ := x)
    (bound := fun s => M * (1 / √((π * d) * (t - s)))) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun x' =>
      aestronglyMeasurable_of_continuousOn_Ioo ht0 (duh_integrand_continuousOn hd H ht x'))
    (intervalIntegrable_of_continuousOn_Ioo ht0 (duh_integrand_continuousOn hd H ht x)
      fun s hs => abs_heatSG_le (H.slice_cont ⟨hs.1.le, by linarith [hs.2]⟩).aestronglyMeasurable
        (H.bdd s ⟨hs.1.le, by linarith [hs.2]⟩) (by nlinarith [hs.2]) x)
    (aestronglyMeasurable_of_continuousOn_Ioo ht0 (duh_integrandX_continuousOn hd H ht x))
    ?_ ((intervalIntegrable_inv_sqrt (by positivity) ht0).const_mul M) ?_).2
  · filter_upwards [ae_ne_point t] with s hst hs x' _
    rw [uIoc_of_le ht0] at hs
    have hlt : s < t := lt_of_le_of_ne hs.2 hst
    have hs1 : s ∈ Icc 0 t₁ := ⟨hs.1.le, by linarith⟩
    rw [Real.norm_eq_abs, show (π * d) * (t - s) = π * (d * (t - s)) by ring]
    exact abs_heatSGx_le (mul_pos hd (by linarith)) (H.bdd s hs1) x'
  · filter_upwards [ae_ne_point t] with s hst hs x' _
    rw [uIoc_of_le ht0] at hs
    have hlt : s < t := lt_of_le_of_ne hs.2 hst
    have hs1 : s ∈ Icc 0 t₁ := ⟨hs.1.le, by linarith⟩
    exact hasDerivAt_heatSG_x (mul_pos hd (by linarith)) (H.slice_cont hs1).aestronglyMeasurable
      (H.bdd s hs1) x'

/-- `|V(t, x)| ≤ t sup|h|`. -/
theorem abs_duhOp_le (H : SourceHyp t₁ M h) {t : ℝ} (hd : 0 ≤ d) (ht0 : 0 ≤ t) (ht : t ≤ t₁)
    (x : ℝ) : |duhOp d h t x| ≤ M * t := by
  unfold duhOp
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := M)
    (f := fun s => heatSG (d * (t - s)) (h s) x) (fun s hs => by
      rw [uIoc_of_le ht0] at hs
      rw [Real.norm_eq_abs]
      have hs1 : s ∈ Icc 0 t₁ := ⟨hs.1.le, by linarith [hs.2]⟩
      exact abs_heatSG_le (H.slice_cont hs1).aestronglyMeasurable (H.bdd s hs1)
        (mul_nonneg hd (by linarith [hs.2])) x)
  rw [sub_zero, abs_of_nonneg ht0, Real.norm_eq_abs] at hb
  exact hb

/-- `∫_0^t (c(t - s))^{-1/2} ds = 2√t/√c`. -/
lemma integral_inv_sqrt {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, 1 / √(c * (t - s)) = 2 * √t / √c := by
  have h1 : ∫ s in (0 : ℝ)..t, 1 / √(c * (t - s)) =
      ∫ s in (0 : ℝ)..t, (1 / √c) * (t - s) ^ (-(1 : ℝ) / 2) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    have hts : 0 ≤ t - s := by linarith [hs.2]
    rw [Real.sqrt_mul hc.le, Real.sqrt_eq_rpow (t - s), show (-1 : ℝ) / 2 = -(1 / 2) by ring,
      Real.rpow_neg hts, ← one_div, one_div_mul_one_div]
  rw [h1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun u => u ^ (-(1 : ℝ) / 2)) t]
  simp only [sub_self, sub_zero]
  rw [integral_rpow (Or.inl (by norm_num))]
  rw [show -(1 : ℝ) / 2 + 1 = 1 / 2 by ring, Real.zero_rpow (by norm_num), sub_zero,
    ← Real.sqrt_eq_rpow]
  field_simp

/-- `|∂ₓV(t, x)| ≤ 2 sup|h| √t/√(πd)`. -/
theorem abs_duhOpX_le (hd : 0 < d) (H : SourceHyp t₁ M h) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ t₁)
    (x : ℝ) : |duhOpX d h t x| ≤ M * (2 * √t / √(π * d)) := by
  have hM0 : 0 ≤ M := H.M_nonneg (le_trans ht0 ht)
  unfold duhOpX
  have hg : IntervalIntegrable (fun s => M * (1 / √((π * d) * (t - s)))) volume 0 t :=
    (intervalIntegrable_inv_sqrt (by positivity) ht0).const_mul M
  have hb := intervalIntegral.norm_integral_le_of_norm_le ht0
    (f := fun s => heatSGx (d * (t - s)) (h s) x)
    (g := fun s => M * (1 / √((π * d) * (t - s)))) ?_ hg
  · rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_inv_sqrt (by positivity) ht0] at hb
    exact hb
  · filter_upwards [ae_ne_point t] with s hst hs
    have hlt : s < t := lt_of_le_of_ne hs.2 hst
    have hs1 : s ∈ Icc 0 t₁ := ⟨hs.1.le, by linarith⟩
    rw [Real.norm_eq_abs, show (π * d) * (t - s) = π * (d * (t - s)) by ring]
    exact abs_heatSGx_le (mul_pos hd (by linarith)) (H.bdd s hs1) x

/-- Space-differentiable sources: `h(s, ·)` has derivative `h'(s, ·)`. -/
structure SourceC1 (t₁ : ℝ) (h h' : ℝ → ℝ → ℝ) : Prop where
  deriv : ∀ s ∈ Icc 0 t₁, ∀ y, HasDerivAt (h s) (h' s y) y

/-- **For `C¹` sources, `∂ₓV[h] = V[h']`.** -/
theorem duhOpX_eq_duhOp_deriv {M' : ℝ} {h' : ℝ → ℝ → ℝ} (hd : 0 < d) (H : SourceHyp t₁ M h)
    (H' : SourceHyp t₁ M' h') (hC : SourceC1 t₁ h h') {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ t₁)
    (x : ℝ) : duhOpX d h t x = duhOp d h' t x := by
  unfold duhOpX duhOp
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht0] at hs
  have hs1 : s ∈ Icc 0 t₁ := ⟨hs.1, le_trans hs.2 ht⟩
  rcases hs.2.lt_or_eq with hlt | heq
  · exact heatSGx_eq_heatSG_deriv (mul_pos hd (by linarith)) (H.slice_cont hs1)
      (hC.deriv s hs1) (H'.slice_cont hs1).measurable (H.bdd s hs1) (H'.bdd s hs1) x
  · simp only [heq, sub_self, mul_zero, heatSGx_zero, heatSG_zero]

/-- **The second space derivative of the Duhamel operator** for `C¹` sources. -/
theorem hasDerivAt_duhOpX_x {M' : ℝ} {h' : ℝ → ℝ → ℝ} (hd : 0 < d) (H : SourceHyp t₁ M h)
    (H' : SourceHyp t₁ M' h') (hC : SourceC1 t₁ h h') {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ t₁)
    (x : ℝ) : HasDerivAt (duhOpX d h t) (duhOpX d h' t x) x := by
  have e : duhOpX d h t = duhOp d h' t := by
    funext z; exact duhOpX_eq_duhOp_deriv hd H H' hC ht0 ht z
  rw [e]
  exact hasDerivAt_duhOp_x hd H' ht0 ht x

end Op

/-! ### Global sources and continuity of the Duhamel operator -/

/-- A source continuous and bounded on the whole plane. -/
structure GSource (M : ℝ) (h : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous (Function.uncurry h)
  bdd : ∀ s y, |h s y| ≤ M

namespace GSource

variable {M : ℝ} {h : ℝ → ℝ → ℝ}

lemma toSource (H : GSource M h) (t₁ : ℝ) : SourceHyp t₁ M h :=
  ⟨H.cont.continuousOn, fun s _ y => H.bdd s y⟩

lemma M_nonneg (H : GSource M h) : 0 ≤ M := le_trans (abs_nonneg _) (H.bdd 0 0)

lemma slice (H : GSource M h) (s : ℝ) : Continuous (h s) :=
  H.cont.comp (continuous_const.prodMk continuous_id)

end GSource

lemma heatKernel_nonpos_time {T : ℝ} (hT : T ≤ 0) (z : ℝ) : heatKernel T z = 0 := by
  unfold heatKernel
  rw [Real.sqrt_eq_zero'.mpr (by nlinarith [Real.pi_pos]), inv_zero, zero_mul]

lemma heatSG_nonpos_time {T : ℝ} (hT : T ≤ 0) (φ : ℝ → ℝ) (x : ℝ) : heatSG T φ x = 0 := by
  unfold heatSG
  simp [heatKernel_nonpos_time hT]

lemma heatSGx_nonpos_time {T : ℝ} (hT : T ≤ 0) (φ : ℝ → ℝ) (x : ℝ) : heatSGx T φ x = 0 := by
  unfold heatSGx heatKernelX
  simp [heatKernel_nonpos_time hT]

lemma duhOp_nonpos {d t : ℝ} (hd : 0 ≤ d) (ht : t ≤ 0) (h : ℝ → ℝ → ℝ) (x : ℝ) :
    duhOp d h t x = 0 := by
  unfold duhOp
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_]
  · simp
  · rw [uIcc_of_ge ht] at hs
    exact heatSG_nonpos_time (mul_nonpos_of_nonneg_of_nonpos hd (by linarith [hs.1])) _ _

lemma duhOpX_nonpos {d t : ℝ} (hd : 0 ≤ d) (ht : t ≤ 0) (h : ℝ → ℝ → ℝ) (x : ℝ) :
    duhOpX d h t x = 0 := by
  unfold duhOpX
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_]
  · simp
  · rw [uIcc_of_ge ht] at hs
    exact heatSGx_nonpos_time (mul_nonpos_of_nonneg_of_nonpos hd (by linarith [hs.1])) _ _

/-- The substituted form `∂ₓV(t, x) = ∫_0^T 1_{σ ≤ t} ∂ₓS(dσ) h(t - σ)(x) dσ` for `0 ≤ t ≤ T`. -/
lemma duhOpX_indicator {d t T : ℝ} (h : ℝ → ℝ → ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) :
    duhOpX d h t x = ∫ σ in (0 : ℝ)..T,
      indicator {σ | σ ≤ t} (fun σ => heatSGx (d * σ) (h (t - σ)) x) σ := by
  rw [intervalIntegral.integral_indicator ht]
  unfold duhOpX
  have := intervalIntegral.integral_comp_sub_left
    (fun σ => heatSGx (d * σ) (h (t - σ)) x) (a := 0) (b := t) t
  simp only [sub_sub_cancel, sub_self, sub_zero] at this
  exact this

lemma duhOp_indicator {d t T : ℝ} (h : ℝ → ℝ → ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) :
    duhOp d h t x = ∫ σ in (0 : ℝ)..T,
      indicator {σ | σ ≤ t} (fun σ => heatSG (d * σ) (h (t - σ)) x) σ := by
  rw [intervalIntegral.integral_indicator ht]
  unfold duhOp
  have := intervalIntegral.integral_comp_sub_left
    (fun σ => heatSG (d * σ) (h (t - σ)) x) (a := 0) (b := t) t
  simp only [sub_sub_cancel, sub_self, sub_zero] at this
  exact this

/-- `σ ↦ (cσ)^{-1/2}` is integrable on `[0, T]`. -/
lemma intervalIntegrable_inv_sqrt' {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) :
    IntervalIntegrable (fun σ => 1 / √(c * σ)) volume 0 T := by
  have h := intervalIntegrable_inv_sqrt (c := c) (t := T) hc hT
  have h2 := h.comp_sub_left T
  simp only [sub_sub_cancel, sub_self, sub_zero] at h2
  exact h2.symm

section Cont

variable {d M : ℝ} {h : ℝ → ℝ → ℝ}

/-- **Joint continuity of `∂ₓV`** for a global source. -/
theorem duhOpX_continuous (hd : 0 < d) (H : GSource M h) :
    Continuous (fun p : ℝ × ℝ => duhOpX d h p.1 p.2) := by
  have hM0 := H.M_nonneg
  refine continuous_iff_continuousAt.mpr fun p₀ => ?_
  rcases lt_trichotomy p₀.1 0 with hneg | hzero | hpos
  · -- identically zero near `p₀`
    have hev : (fun p : ℝ × ℝ => duhOpX d h p.1 p.2) =ᶠ[𝓝 p₀] fun _ => 0 := by
      filter_upwards [(continuous_fst.tendsto p₀).eventually (gt_mem_nhds hneg)] with p hp
      exact duhOpX_nonpos hd.le hp.le h p.2
    exact (continuousAt_const.congr hev.symm)
  · -- small near `t = 0`
    have h0 : duhOpX d h p₀.1 p₀.2 = 0 := duhOpX_nonpos hd.le hzero.le h p₀.2
    rw [ContinuousAt, h0]
    have hb : Tendsto (fun p : ℝ × ℝ => M * (2 * √(max p.1 0) / √(π * d))) (𝓝 p₀) (𝓝 0) := by
      have hc : Continuous (fun p : ℝ × ℝ => M * (2 * √(max p.1 0) / √(π * d))) := by fun_prop
      have := hc.tendsto p₀
      simpa [hzero] using this
    refine squeeze_zero_norm (fun p => ?_) hb
    rw [Real.norm_eq_abs]
    rcases le_or_gt p.1 0 with hp | hp
    · rw [duhOpX_nonpos hd.le hp h p.2, abs_zero]
      positivity
    · rw [max_eq_left hp.le]
      exact abs_duhOpX_le hd (H.toSource p.1) hp.le le_rfl p.2
  · -- the substituted integral on `[0, 2 t₀]`
    set T := 2 * p₀.1 with hT
    have hT0 : 0 ≤ T := by positivity
    have hev : (fun p : ℝ × ℝ => duhOpX d h p.1 p.2) =ᶠ[𝓝 p₀] fun p => ∫ σ in (0 : ℝ)..T,
        indicator {σ | σ ≤ p.1} (fun σ => heatSGx (d * σ) (h (p.1 - σ)) p.2) σ := by
      have h1 := (continuous_fst.tendsto p₀).eventually (Ioo_mem_nhds (by linarith : (0 : ℝ) < p₀.1)
        (by linarith : p₀.1 < T))
      filter_upwards [h1] with p hp
      exact duhOpX_indicator h ⟨hp.1.le, hp.2.le⟩ p.2
    refine ContinuousAt.congr ?_ hev.symm
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun σ => M * (1 / √((π * d) * σ))) ?_ ?_
      ((intervalIntegrable_inv_sqrt' (by positivity) hT0).const_mul M) ?_
    · refine Eventually.of_forall fun p => ?_
      refine AEStronglyMeasurable.indicator ?_ (measurableSet_le measurable_id measurable_const)
      rw [uIoc_of_le hT0]
      refine ContinuousOn.aestronglyMeasurable (fun σ hσ => ?_) measurableSet_Ioc
      refine (continuousAt_heatConvX_param (X := ℝ) (T := fun σ => d * σ) (xx := fun _ => p.2)
        (g := fun σ => h (p.1 - σ)) (M := M) (p := σ) (by fun_prop) continuousAt_const
        (mul_pos hd hσ.1) (Eventually.of_forall fun r => (H.slice _).aestronglyMeasurable)
        (Eventually.of_forall fun r y => H.bdd _ y) (fun y => ?_)).continuousWithinAt
      exact (H.cont.comp (by fun_prop : Continuous fun r : ℝ => (p.1 - r, y))).continuousAt
    · refine Eventually.of_forall fun p => Eventually.of_forall fun σ hσ => ?_
      rw [uIoc_of_le hT0] at hσ
      refine le_trans (norm_indicator_le_norm_self _ _) ?_
      rw [Real.norm_eq_abs, show (π * d) * σ = π * (d * σ) by ring]
      exact abs_heatSGx_le (mul_pos hd hσ.1) (fun y => H.bdd _ y) p.2
    · filter_upwards [ae_ne_point p₀.1] with σ hσne hσ
      rw [uIoc_of_le hT0] at hσ
      rcases lt_or_gt_of_ne hσne with hlt | hgt
      · have hev2 : (fun p : ℝ × ℝ => heatSGx (d * σ) (h (p.1 - σ)) p.2) =ᶠ[𝓝 p₀]
            fun p => indicator {σ | σ ≤ p.1} (fun σ => heatSGx (d * σ) (h (p.1 - σ)) p.2) σ := by
          filter_upwards [(continuous_fst.tendsto p₀).eventually (lt_mem_nhds hlt)] with p hp
          rw [indicator_of_mem (show σ ∈ {σ | σ ≤ p.1} from hp.le)]
        refine ContinuousAt.congr ?_ hev2
        exact continuousAt_heatConvX_param (X := ℝ × ℝ) (T := fun _ => d * σ)
          (xx := fun p => p.2) (g := fun p => h (p.1 - σ)) (M := M) (p := p₀) continuousAt_const
          continuousAt_snd (mul_pos hd hσ.1)
          (Eventually.of_forall fun r => (H.slice _).aestronglyMeasurable)
          (Eventually.of_forall fun r y => H.bdd _ y)
          (fun y => (H.cont.comp (by fun_prop : Continuous fun r : ℝ × ℝ => (r.1 - σ, y))).continuousAt)
      · have hev2 : (fun _ : ℝ × ℝ => (0 : ℝ)) =ᶠ[𝓝 p₀]
            fun p => indicator {σ | σ ≤ p.1} (fun σ => heatSGx (d * σ) (h (p.1 - σ)) p.2) σ := by
          filter_upwards [(continuous_fst.tendsto p₀).eventually (gt_mem_nhds hgt)] with p hp
          rw [indicator_of_notMem (show σ ∉ {σ | σ ≤ p.1} from not_le.mpr hp)]
        exact continuousAt_const.congr hev2

/-- **Joint continuity of `V`** for a global source. -/
theorem duhOp_continuous (hd : 0 < d) (H : GSource M h) :
    Continuous (fun p : ℝ × ℝ => duhOp d h p.1 p.2) := by
  have hM0 := H.M_nonneg
  refine continuous_iff_continuousAt.mpr fun p₀ => ?_
  rcases lt_trichotomy p₀.1 0 with hneg | hzero | hpos
  · have hev : (fun p : ℝ × ℝ => duhOp d h p.1 p.2) =ᶠ[𝓝 p₀] fun _ => 0 := by
      filter_upwards [(continuous_fst.tendsto p₀).eventually (gt_mem_nhds hneg)] with p hp
      exact duhOp_nonpos hd.le hp.le h p.2
    exact (continuousAt_const.congr hev.symm)
  · have h0 : duhOp d h p₀.1 p₀.2 = 0 := duhOp_nonpos hd.le hzero.le h p₀.2
    rw [ContinuousAt, h0]
    have hb : Tendsto (fun p : ℝ × ℝ => M * max p.1 0) (𝓝 p₀) (𝓝 0) := by
      have hc : Continuous (fun p : ℝ × ℝ => M * max p.1 0) := by fun_prop
      have := hc.tendsto p₀
      simpa [hzero] using this
    refine squeeze_zero_norm (fun p => ?_) hb
    rw [Real.norm_eq_abs]
    rcases le_or_gt p.1 0 with hp | hp
    · rw [duhOp_nonpos hd.le hp h p.2, abs_zero]
      positivity
    · rw [max_eq_left hp.le]
      exact abs_duhOp_le (H.toSource p.1) hd.le hp.le le_rfl p.2
  · set T := 2 * p₀.1 with hT
    have hT0 : 0 ≤ T := by positivity
    have hev : (fun p : ℝ × ℝ => duhOp d h p.1 p.2) =ᶠ[𝓝 p₀] fun p => ∫ σ in (0 : ℝ)..T,
        indicator {σ | σ ≤ p.1} (fun σ => heatSG (d * σ) (h (p.1 - σ)) p.2) σ := by
      have h1 := (continuous_fst.tendsto p₀).eventually (Ioo_mem_nhds (by linarith : (0 : ℝ) < p₀.1)
        (by linarith : p₀.1 < T))
      filter_upwards [h1] with p hp
      exact duhOp_indicator h ⟨hp.1.le, hp.2.le⟩ p.2
    refine ContinuousAt.congr ?_ hev.symm
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M) ?_ ?_
      intervalIntegrable_const ?_
    · refine Eventually.of_forall fun p => ?_
      refine AEStronglyMeasurable.indicator ?_ (measurableSet_le measurable_id measurable_const)
      rw [uIoc_of_le hT0]
      refine ContinuousOn.aestronglyMeasurable (fun σ hσ => ?_) measurableSet_Ioc
      refine (continuousAt_heatConv_param (X := ℝ) (T := fun σ => d * σ) (xx := fun _ => p.2)
        (g := fun σ => h (p.1 - σ)) (M := M) (p := σ) (by fun_prop) continuousAt_const
        (mul_pos hd hσ.1) (Eventually.of_forall fun r => (H.slice _).aestronglyMeasurable)
        (Eventually.of_forall fun r y => H.bdd _ y) (fun y => ?_)).continuousWithinAt
      exact (H.cont.comp (by fun_prop : Continuous fun r : ℝ => (p.1 - r, y))).continuousAt
    · refine Eventually.of_forall fun p => Eventually.of_forall fun σ hσ => ?_
      rw [uIoc_of_le hT0] at hσ
      refine le_trans (norm_indicator_le_norm_self _ _) ?_
      rw [Real.norm_eq_abs]
      exact abs_heatSG_le (H.slice _).aestronglyMeasurable (fun y => H.bdd _ y)
        (mul_nonneg hd.le hσ.1.le) p.2
    · filter_upwards [ae_ne_point p₀.1] with σ hσne hσ
      rw [uIoc_of_le hT0] at hσ
      rcases lt_or_gt_of_ne hσne with hlt | hgt
      · have hev2 : (fun p : ℝ × ℝ => heatSG (d * σ) (h (p.1 - σ)) p.2) =ᶠ[𝓝 p₀]
            fun p => indicator {σ | σ ≤ p.1} (fun σ => heatSG (d * σ) (h (p.1 - σ)) p.2) σ := by
          filter_upwards [(continuous_fst.tendsto p₀).eventually (lt_mem_nhds hlt)] with p hp
          rw [indicator_of_mem (show σ ∈ {σ | σ ≤ p.1} from hp.le)]
        refine ContinuousAt.congr ?_ hev2
        exact continuousAt_heatConv_param (X := ℝ × ℝ) (T := fun _ => d * σ)
          (xx := fun p => p.2) (g := fun p => h (p.1 - σ)) (M := M) (p := p₀) continuousAt_const
          continuousAt_snd (mul_pos hd hσ.1)
          (Eventually.of_forall fun r => (H.slice _).aestronglyMeasurable)
          (Eventually.of_forall fun r y => H.bdd _ y)
          (fun y => (H.cont.comp (by fun_prop : Continuous fun r : ℝ × ℝ => (r.1 - σ, y))).continuousAt)
      · have hev2 : (fun _ : ℝ × ℝ => (0 : ℝ)) =ᶠ[𝓝 p₀]
            fun p => indicator {σ | σ ≤ p.1} (fun σ => heatSG (d * σ) (h (p.1 - σ)) p.2) σ := by
          filter_upwards [(continuous_fst.tendsto p₀).eventually (gt_mem_nhds hgt)] with p hp
          rw [indicator_of_notMem (show σ ∉ {σ | σ ≤ p.1} from not_le.mpr hp)]
        exact continuousAt_const.congr hev2

end Cont

/-! ### The time derivative of the Duhamel operator -/

section TimeDeriv

variable {d M M' : ℝ} {h h' : ℝ → ℝ → ℝ}

/-- **The joint approximate identity**: `S(dσ) h(s)(x) → h(r, x)` as `(σ, s) → (0⁺, r)`. -/
theorem tendsto_heatSG_source (hd : 0 < d) (H : GSource M h) (r x : ℝ) :
    Tendsto (fun p : ℝ × ℝ => heatSG (d * p.1) (h p.2) x)
      (𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)] ((0 : ℝ), r)) (𝓝 (h r x)) := by
  have hδ : Tendsto (fun p : ℝ × ℝ => d * p.1) (𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)] ((0 : ℝ), r))
      (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun p : ℝ × ℝ => d * p.1) := continuous_const.mul continuous_fst
      have := hc.tendsto ((0 : ℝ), r)
      simp only [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact mul_pos hd hp.1
  have hs : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)] ((0 : ℝ), r))
      (𝓝 r) := (continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds
  show Tendsto (fun p : ℝ × ℝ => ∫ y, heatKernel (d * p.1) (x - y) * h p.2 y) _ _
  refine tendsto_heatConv_gen (δ := fun p : ℝ × ℝ => d * p.1) (v := fun p y => h p.2 y)
    (M := M) (c := h r x) (x₀ := x) hδ
    (Eventually.of_forall fun p => (H.slice _).aestronglyMeasurable)
    (Eventually.of_forall fun p y => H.bdd _ y) ?_
  intro ε hε
  obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.mp (H.cont.continuousAt (x := (r, x))) ε hε
  refine ⟨η, hη, ?_⟩
  filter_upwards [hs.eventually (Metric.ball_mem_nhds r hη)] with p hp y hy
  have hd' : dist ((p.2, y) : ℝ × ℝ) (r, x) < η := by
    rw [Prod.dist_eq]
    exact max_lt hp (by rwa [Real.dist_eq])
  have := hηc hd'
  rw [Real.dist_eq] at this
  exact this.le

/-- The Duhamel integrand is interval integrable on `[0, t]`. -/
lemma duh_integrand_intervalIntegrable (hd : 0 < d) (H : GSource M h) {t : ℝ} (ht : 0 ≤ t)
    (x : ℝ) : IntervalIntegrable (fun s => heatSG (d * (t - s)) (h s) x) volume 0 t :=
  intervalIntegrable_of_continuousOn_Ioo ht (duh_integrand_continuousOn hd (H.toSource t) le_rfl x)
    fun s hs => abs_heatSG_le (H.slice s).aestronglyMeasurable (fun y => H.bdd s y)
      (mul_nonneg hd.le (by linarith [hs.2])) x

/-- **The right time derivative of the Duhamel operator**: `∂ₜ⁺V = h + d ∂ₓV[h']`. -/
theorem duhOp_hasDerivWithinAt (hd : 0 < d) (H : GSource M h) (H' : GSource M' h')
    (hC : ∀ s y, HasDerivAt (h s) (h' s y) y) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivWithinAt (fun t => duhOp d h t x) (h r x + d * duhOpX d h' r x) (Ioi r) r := by
  have hM'0 := H'.M_nonneg
  rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl r)]
  -- the decomposition of the slope
  have hdecomp : ∀ t ∈ Ioi r, slope (fun t => duhOp d h t x) r t =
      (t - r)⁻¹ * (∫ s in r..t, heatSG (d * (t - s)) (h s) x) +
      ∫ s in (0 : ℝ)..r, (t - r)⁻¹ *
        (heatSG (d * (t - s)) (h s) x - heatSG (d * (r - s)) (h s) x) := by
    intro t ht
    have ht' : r < t := ht
    have hint_t := duh_integrand_intervalIntegrable hd H (t := t) (by linarith) x
    have hint_r := duh_integrand_intervalIntegrable hd H (t := r) hr.le x
    have h1 : IntervalIntegrable (fun s => heatSG (d * (t - s)) (h s) x) volume 0 r := by
      refine hint_t.mono_set ?_
      rw [uIcc_of_le hr.le, uIcc_of_le (by linarith : (0 : ℝ) ≤ t)]
      exact Icc_subset_Icc le_rfl ht'.le
    have h2 : IntervalIntegrable (fun s => heatSG (d * (t - s)) (h s) x) volume r t := by
      refine hint_t.mono_set ?_
      rw [uIcc_of_le ht'.le, uIcc_of_le (by linarith : (0 : ℝ) ≤ t)]
      exact Icc_subset_Icc hr.le le_rfl
    rw [slope_def_field]
    unfold duhOp
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h1 hint_r]
    have : t - r ≠ 0 := by linarith
    field_simp
    ring
  refine Tendsto.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun t ht => (hdecomp t ht).symm) ?_
  refine Tendsto.add ?_ ?_
  · -- the new slab `[r, t]` contributes `h(r, x)`
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev := Metric.tendsto_nhds.mp (tendsto_heatSG_source hd H r x) (ε / 2) (half_pos hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨η, hη, hηP⟩ := hev
    filter_upwards [Ioo_mem_nhdsGT (show r < r + η by linarith)] with t ht
    have htr : 0 < t - r := by linarith [ht.1]
    have hpt : ∀ s ∈ Ioo r t, dist (heatSG (d * (t - s)) (h s) x) (h r x) < ε / 2 := by
      intro s hs
      have hp : dist ((t - s, s) : ℝ × ℝ) ((0 : ℝ), r) < η := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
        refine max_lt ?_ ?_
        · rw [abs_of_pos (by linarith [hs.2])]; linarith [hs.1, ht.2]
        · rw [abs_of_pos (by linarith [hs.1])]; linarith [hs.2, ht.2]
      have hmem : ((t - s, s) : ℝ × ℝ) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
        ⟨show (0 : ℝ) < t - s by linarith [hs.2], mem_univ _⟩
      have key := @hηP ((t - s, s) : ℝ × ℝ) hp hmem
      exact key
    have hint := (duh_integrand_intervalIntegrable hd H (t := t) (by linarith [ht.1]) x).mono_set
      (by
        rw [uIcc_of_le (by linarith [ht.1] : r ≤ t), uIcc_of_le (by linarith [ht.1] : (0 : ℝ) ≤ t)]
        exact Icc_subset_Icc hr.le le_rfl)
    have hsub : (∫ s in r..t, heatSG (d * (t - s)) (h s) x) - (t - r) * h r x =
        ∫ s in r..t, (heatSG (d * (t - s)) (h s) x - h r x) := by
      rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := r) (b := t)
      (C := ε / 2) (f := fun s => heatSG (d * (t - s)) (h s) x - h r x) (by
        filter_upwards [ae_ne_point t] with s hst hs
        rw [uIoc_of_le (by linarith [ht.1])] at hs
        have := hpt s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
        rw [Real.dist_eq] at this
        rw [Real.norm_eq_abs]
        exact this.le)
    rw [← hsub, Real.norm_eq_abs, abs_of_pos htr] at hb
    rw [Real.dist_eq]
    have e : (t - r)⁻¹ * (∫ s in r..t, heatSG (d * (t - s)) (h s) x) - h r x =
        (t - r)⁻¹ * ((∫ s in r..t, heatSG (d * (t - s)) (h s) x) - (t - r) * h r x) := by
      field_simp
    rw [e, abs_mul, abs_inv, abs_of_pos htr]
    calc (t - r)⁻¹ * |(∫ s in r..t, heatSG (d * (t - s)) (h s) x) - (t - r) * h r x|
        ≤ (t - r)⁻¹ * (ε / 2 * (t - r)) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  · -- the old slab `[0, r]`: dominated convergence of difference quotients
    have hrr : (0 : ℝ) ≤ r := hr.le
    unfold duhOpX
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun s => d * (M' * (1 / √((π * d) * (r - s))))) ?_ ?_
      (((intervalIntegrable_inv_sqrt (by positivity) hrr).const_mul M').const_mul d) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : r < t := ht
      have h1 := aestronglyMeasurable_of_continuousOn_Ioo hrr
        ((duh_integrand_continuousOn hd (H.toSource t) le_rfl x).mono
          (Ioo_subset_Ioo le_rfl ht'.le))
      have h2 := aestronglyMeasurable_of_continuousOn_Ioo hrr
        (duh_integrand_continuousOn hd (H.toSource r) le_rfl x)
      exact (h1.sub h2).const_mul _
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : r < t := ht
      filter_upwards [ae_ne_point r] with s hsr hs
      rw [uIoc_of_le hrr] at hs
      have hsr' : s < r := lt_of_le_of_ne hs.2 hsr
      have hσ0 : 0 < d * (r - s) := mul_pos hd (by linarith)
      -- mean value theorem in the kernel time
      have hmvt : |heatSG (d * (t - s)) (h s) x - heatSG (d * (r - s)) (h s) x| ≤
          M' * (1 / √(π * (d * (r - s)))) * (d * (t - s) - d * (r - s)) := by
        have hderiv : ∀ σ ∈ Icc (d * (r - s)) (d * (t - s)),
            HasDerivWithinAt (fun σ => heatSG σ (h s) x) (heatSGx σ (h' s) x)
              (Icc (d * (r - s)) (d * (t - s))) σ := fun σ hσ =>
          (hasDerivAt_heatSG_time_C1 (lt_of_lt_of_le hσ0 hσ.1) (H.slice s) (hC s)
            (H'.slice s).measurable (H.bdd s) (H'.bdd s) x).hasDerivWithinAt
        have hbound : ∀ σ ∈ Icc (d * (r - s)) (d * (t - s)),
            ‖heatSGx σ (h' s) x‖ ≤ M' * (1 / √(π * (d * (r - s)))) := by
          intro σ hσ
          rw [Real.norm_eq_abs]
          refine le_trans (abs_heatSGx_le (lt_of_lt_of_le hσ0 hσ.1) (H'.bdd s) x) ?_
          apply mul_le_mul_of_nonneg_left _ hM'0
          apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
          apply Real.sqrt_le_sqrt
          nlinarith [Real.pi_pos, hσ.1]
        have hle : d * (r - s) ≤ d * (t - s) := mul_le_mul_of_nonneg_left (by linarith) hd.le
        have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
          (convex_Icc _ _) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (show 0 ≤ d * (t - s) - d * (r - s) by linarith)] at this
        exact this
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (by linarith : 0 < t - r)]
      have e : d * (t - s) - d * (r - s) = d * (t - r) := by ring
      rw [e] at hmvt
      have htr : 0 < t - r := by linarith
      have htr' : 0 ≤ (t - r)⁻¹ := inv_nonneg.mpr htr.le
      calc (t - r)⁻¹ * |heatSG (d * (t - s)) (h s) x - heatSG (d * (r - s)) (h s) x|
          ≤ (t - r)⁻¹ * (M' * (1 / √(π * (d * (r - s)))) * (d * (t - r))) :=
            mul_le_mul_of_nonneg_left hmvt htr'
        _ = d * (M' * (1 / √((π * d) * (r - s)))) := by
            rw [show (π * d) * (r - s) = π * (d * (r - s)) by ring]
            have : t - r ≠ 0 := by linarith
            field_simp
    · filter_upwards [ae_ne_point r] with s hsr hs
      rw [uIoc_of_le hrr] at hs
      have hsr' : s < r := lt_of_le_of_ne hs.2 hsr
      have hσ0 : 0 < d * (r - s) := mul_pos hd (by linarith)
      -- the derivative of `t ↦ S(d(t - s)) h(s)(x)` at `t = r`
      have hder : HasDerivAt (fun t => heatSG (d * (t - s)) (h s) x)
          (heatSGx (d * (r - s)) (h' s) x * d) r := by
        have h0 := hasDerivAt_heatSG_time_C1 hσ0 (H.slice s) (hC s) (H'.slice s).measurable
          (H.bdd s) (H'.bdd s) x
        have h1 : HasDerivAt (fun t => d * (t - s)) d r := by
          simpa using ((hasDerivAt_id' r).sub_const s).const_mul d
        exact h0.comp r h1
      have hslope := hder.tendsto_slope.mono_left
        (nhdsWithin_mono (s := Ioi r) (t := {r}ᶜ) r fun t ht => ne_of_gt ht)
      refine hslope.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun t ht => ?_) |>.trans ?_
      · show slope (fun t => heatSG (d * (t - s)) (h s) x) r t =
          (t - r)⁻¹ * (heatSG (d * (t - s)) (h s) x - heatSG (d * (r - s)) (h s) x)
        rw [slope_def_field, div_eq_inv_mul]
      · rw [mul_comm]

/-- **The Duhamel operator as a time integral**: `V(t, x) = ∫_0^t (h + d ∂ₓV[h'])(r, x) dr`. -/
theorem duhOp_eq_integral (hd : 0 < d) (H : GSource M h) (H' : GSource M' h')
    (hC : ∀ s y, HasDerivAt (h s) (h' s y) y) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    duhOp d h t x = ∫ r in (0 : ℝ)..t, (h r x + d * duhOpX d h' r x) := by
  have hc1 : Continuous fun r => h r x :=
    H.cont.comp (f := fun r : ℝ => ((r, x) : ℝ × ℝ)) (continuous_id.prodMk continuous_const)
  have hc2 : Continuous fun r => duhOpX d h' r x :=
    (duhOpX_continuous hd H').comp (f := fun r : ℝ => ((r, x) : ℝ × ℝ))
      (continuous_id.prodMk continuous_const)
  have hφc : Continuous fun r => h r x + d * duhOpX d h' r x := hc1.add (continuous_const.mul hc2)
  have hcont : ContinuousOn (fun t => duhOp d h t x) (Icc 0 t) :=
    ((duhOp_continuous hd H).comp (f := fun r : ℝ => ((r, x) : ℝ × ℝ))
      (continuous_id.prodMk continuous_const)).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcont
    (fun r hr => duhOp_hasDerivWithinAt hd H H' hC hr.1 x) (hφc.intervalIntegrable 0 t)
  rw [hftc, duhOp_nonpos hd.le le_rfl h x, sub_zero]

/-- **The time derivative of the Duhamel operator**: `∂ₜV = h + d ∂ₓV[h']` for `t > 0`. -/
theorem duhOp_hasDerivAt_time (hd : 0 < d) (H : GSource M h) (H' : GSource M' h')
    (hC : ∀ s y, HasDerivAt (h s) (h' s y) y) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun t => duhOp d h t x) (h t x + d * duhOpX d h' t x) t := by
  have hc1 : Continuous fun r => h r x :=
    H.cont.comp (f := fun r : ℝ => ((r, x) : ℝ × ℝ)) (continuous_id.prodMk continuous_const)
  have hc2 : Continuous fun r => duhOpX d h' r x :=
    (duhOpX_continuous hd H').comp (f := fun r : ℝ => ((r, x) : ℝ × ℝ))
      (continuous_id.prodMk continuous_const)
  have hφc : Continuous fun r => h r x + d * duhOpX d h' r x := hc1.add (continuous_const.mul hc2)
  have hI := intervalIntegral.integral_hasDerivAt_right (hφc.intervalIntegrable 0 t)
    (hφc.stronglyMeasurableAtFilter volume _) hφc.continuousAt
  refine hI.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  exact duhOp_eq_integral hd H H' hC hu.le x

end TimeDeriv

/-! ### The free evolution -/

/-- The free evolution `S(dt)φ`, with value `φ` at `t ≤ 0`. -/
noncomputable def freeEvol (d : ℝ) (φ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if t ≤ 0 then φ x else heatSG (d * t) φ x

/-- Data: continuous, bounded, with a bounded continuous derivative. -/
structure C1Data (M₀ M₁ : ℝ) (φ φ' : ℝ → ℝ) : Prop where
  cont : Continuous φ
  deriv : ∀ y, HasDerivAt φ (φ' y) y
  cont' : Continuous φ'
  bdd : ∀ y, |φ y| ≤ M₀
  bdd' : ∀ y, |φ' y| ≤ M₁

section Free

variable {d M₀ M₁ : ℝ} {φ φ' : ℝ → ℝ}

lemma freeEvol_of_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : freeEvol d φ t x = heatSG (d * t) φ x := by
  simp [freeEvol, not_le.mpr ht]

lemma freeEvol_of_nonpos {t : ℝ} (ht : t ≤ 0) (x : ℝ) : freeEvol d φ t x = φ x := by
  simp [freeEvol, ht]

theorem abs_freeEvol_le (hd : 0 ≤ d) (hD : C1Data M₀ M₁ φ φ') (t x : ℝ) :
    |freeEvol d φ t x| ≤ M₀ := by
  unfold freeEvol
  split_ifs with h
  · exact hD.bdd x
  · exact abs_heatSG_le hD.cont.aestronglyMeasurable hD.bdd
      (mul_nonneg hd (le_of_lt (not_le.mp h))) x

/-- Continuous bounded data. -/
structure CBData (M₀ : ℝ) (φ : ℝ → ℝ) : Prop where
  cont : Continuous φ
  bdd : ∀ y, |φ y| ≤ M₀

lemma C1Data.toCB (hD : C1Data M₀ M₁ φ φ') : CBData M₀ φ := ⟨hD.cont, hD.bdd⟩

lemma C1Data.derivCB (hD : C1Data M₀ M₁ φ φ') : CBData M₁ φ' := ⟨hD.cont', hD.bdd'⟩

/-- **Continuity of the free evolution** on the plane (for `d > 0`). -/
theorem freeEvol_continuous (hd : 0 < d) (hD : CBData M₀ φ) :
    Continuous (fun p : ℝ × ℝ => freeEvol d φ p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p₀ => ?_
  rcases lt_trichotomy p₀.1 0 with hneg | hzero | hpos
  · have hev : (fun p : ℝ × ℝ => freeEvol d φ p.1 p.2) =ᶠ[𝓝 p₀] fun p => φ p.2 := by
      filter_upwards [(continuous_fst.tendsto p₀).eventually (gt_mem_nhds hneg)] with p hp
      exact freeEvol_of_nonpos hp.le p.2
    exact (hD.cont.comp continuous_snd).continuousAt.congr hev.symm
  · -- at `t = 0`: both one-sided limits are `φ(x₀)`
    have hval : freeEvol d φ p₀.1 p₀.2 = φ p₀.2 := freeEvol_of_nonpos hzero.le p₀.2
    rw [ContinuousAt, hval]
    have hp0 : p₀ = ((0 : ℝ), p₀.2) := by ext <;> simp [hzero]
    -- the positive side
    have hpos_side : Tendsto (fun p : ℝ × ℝ => freeEvol d φ p.1 p.2)
        (𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)] ((0 : ℝ), p₀.2)) (𝓝 (φ p₀.2)) := by
      have hmap : Tendsto (fun p : ℝ × ℝ => ((d * p.1, p.2) : ℝ × ℝ))
          (𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)] ((0 : ℝ), p₀.2))
          (𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)] ((0 : ℝ), p₀.2)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous fun p : ℝ × ℝ => ((d * p.1, p.2) : ℝ × ℝ) := by fun_prop
          have := hc.tendsto ((0 : ℝ), p₀.2)
          simp only [mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with p hp
          exact ⟨mul_pos hd hp.1, mem_univ _⟩
      have h1 := (tendsto_heatSG_zero (φ := φ) (M := M₀) (x₀ := p₀.2)
        hD.cont.aestronglyMeasurable hD.bdd hD.cont.continuousAt).comp hmap
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      simp only [Function.comp_apply]
      exact (freeEvol_of_pos hp.1 p.2).symm
    -- the nonpositive side
    have hneg_side : Tendsto (fun p : ℝ × ℝ => freeEvol d φ p.1 p.2)
        (𝓝[(Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))ᶜ] ((0 : ℝ), p₀.2)) (𝓝 (φ p₀.2)) := by
      have h1 : Tendsto (fun p : ℝ × ℝ => φ p.2)
          (𝓝[(Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))ᶜ] ((0 : ℝ), p₀.2)) (𝓝 (φ p₀.2)) :=
        ((hD.cont.comp continuous_snd).tendsto ((0 : ℝ), p₀.2)).mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      have : p.1 ≤ 0 := by
        by_contra hc
        exact hp ⟨lt_of_not_ge hc, mem_univ _⟩
      exact (freeEvol_of_nonpos this p.2).symm
    rw [hp0]
    have := hpos_side.sup hneg_side
    rwa [← nhdsWithin_union, union_compl_self, nhdsWithin_univ] at this
  · have hev : (fun p : ℝ × ℝ => freeEvol d φ p.1 p.2) =ᶠ[𝓝 p₀]
        fun p => ∫ y, heatKernel (d * p.1) (p.2 - y) * φ y := by
      filter_upwards [(continuous_fst.tendsto p₀).eventually (lt_mem_nhds hpos)] with p hp
      exact freeEvol_of_pos hp p.2
    refine ContinuousAt.congr ?_ hev.symm
    exact continuousAt_heatConv_param (X := ℝ × ℝ) (T := fun p => d * p.1) (xx := fun p => p.2)
      (g := fun _ => φ) (M := M₀) (p := p₀) (by fun_prop) continuousAt_snd (mul_pos hd hpos)
      (Eventually.of_forall fun _ => hD.cont.aestronglyMeasurable)
      (Eventually.of_forall fun _ y => hD.bdd y) (fun _ => continuousAt_const)

/-- The space derivative of the free evolution for `t > 0`: `∂ₓS(dt)φ = S(dt)φ'`. -/
theorem freeEvol_hasDerivAt_x (hd : 0 < d) (hD : C1Data M₀ M₁ φ φ') {t : ℝ} (ht : 0 < t)
    (x : ℝ) : HasDerivAt (freeEvol d φ t) (freeEvol d φ' t x) x := by
  have e : freeEvol d φ t = heatSG (d * t) φ := by
    funext z; exact freeEvol_of_pos ht z
  rw [e, freeEvol_of_pos ht]
  exact hasDerivAt_heatSG_of_deriv (mul_pos hd ht) hD.cont hD.deriv hD.cont'.measurable hD.bdd
    hD.bdd' x

/-- The space derivative of the free evolution at every `t ≤ 0` is `φ'`. -/
theorem freeEvol_hasDerivAt_x_nonpos (hD : C1Data M₀ M₁ φ φ') {t : ℝ} (ht : t ≤ 0) (x : ℝ) :
    HasDerivAt (freeEvol d φ t) (freeEvol d φ' t x) x := by
  have e : freeEvol d φ t = φ := by
    funext z; exact freeEvol_of_nonpos ht z
  rw [e, freeEvol_of_nonpos ht]
  exact hD.deriv x

/-- The second space derivative of the free evolution for `t > 0`. -/
theorem freeEvol_hasDerivAt_xx (hd : 0 < d) (hD : C1Data M₀ M₁ φ φ') {t : ℝ} (ht : 0 < t)
    (x : ℝ) : HasDerivAt (freeEvol d φ' t) (heatSGx (d * t) φ' x) x := by
  have e : freeEvol d φ' t = heatSG (d * t) φ' := by
    funext z; exact freeEvol_of_pos ht z
  rw [e]
  exact hasDerivAt_heatSG_x (mul_pos hd ht) hD.cont'.aestronglyMeasurable hD.bdd' x

/-- The time derivative of the free evolution for `t > 0`: `∂ₜS(dt)φ = d ∂ₓS(dt)φ'`. -/
theorem freeEvol_hasDerivAt_t (hd : 0 < d) (hD : C1Data M₀ M₁ φ φ') {t : ℝ} (ht : 0 < t)
    (x : ℝ) : HasDerivAt (fun t => freeEvol d φ t x) (d * heatSGx (d * t) φ' x) t := by
  have h0 := hasDerivAt_heatSG_time_C1 (mul_pos hd ht) hD.cont hD.deriv hD.cont'.measurable
    hD.bdd hD.bdd' x
  have h1 : HasDerivAt (fun t => d * t) d t := by simpa using (hasDerivAt_id' t).const_mul d
  have h2 := h0.comp t h1
  have e : (fun t => freeEvol d φ t x) =ᶠ[𝓝 t] (fun σ => heatSG σ φ x) ∘ fun t => d * t := by
    filter_upwards [lt_mem_nhds ht] with u hu
    exact freeEvol_of_pos hu x
  refine (h2.congr_of_eventuallyEq e).congr_deriv ?_
  ring

/-- Joint continuity of `∂ₓS(dt)φ` on `t > 0`. -/
theorem heatSGx_continuousAt (hd : 0 < d) (hD : CBData M₀ φ) {p₀ : ℝ × ℝ} (hp : 0 < p₀.1) :
    ContinuousAt (fun p : ℝ × ℝ => heatSGx (d * p.1) φ p.2) p₀ :=
  continuousAt_heatConvX_param (X := ℝ × ℝ) (T := fun p => d * p.1) (xx := fun p => p.2)
    (g := fun _ => φ) (M := M₀) (p := p₀) (by fun_prop) continuousAt_snd (mul_pos hd hp)
    (Eventually.of_forall fun _ => hD.cont.aestronglyMeasurable)
    (Eventually.of_forall fun _ y => hD.bdd y) (fun _ => continuousAt_const)

end Free

/-- Linearity of the Duhamel operator in the source. -/
theorem duhOp_sub {d M₁ M₂ : ℝ} {h₁ h₂ : ℝ → ℝ → ℝ} (hd : 0 < d) (H₁ : GSource M₁ h₁)
    (H₂ : GSource M₂ h₂) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    duhOp d h₁ t x - duhOp d h₂ t x = duhOp d (fun s y => h₁ s y - h₂ s y) t x := by
  unfold duhOp
  rw [← intervalIntegral.integral_sub (duh_integrand_intervalIntegrable hd H₁ ht x)
    (duh_integrand_intervalIntegrable hd H₂ ht x)]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  simp only
  rcases hs.2.lt_or_eq with hlt | heq
  · have hT : 0 < d * (t - s) := mul_pos hd (by linarith)
    unfold heatSG
    rw [← integral_sub (integrable_heatConv hT (H₁.slice s).aestronglyMeasurable (H₁.bdd s) x)
      (integrable_heatConv hT (H₂.slice s).aestronglyMeasurable (H₂.bdd s) x)]
    congr 1
    funext y
    ring
  · rw [heq, sub_self, mul_zero, heatSG_zero, heatSG_zero, heatSG_zero, sub_zero]

end ThermoBlowup
