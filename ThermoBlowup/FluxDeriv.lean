/-
# Parameter derivatives of Gaussian-weighted integrals

The parameter derivatives of the fluxes `m w'` and `m_ν f'` of the profile are obtained by
differentiating their integral representations `m(x)w'(x) = ∫_0^x m(2a - r)` and
`m_ν(x)f'(x) = ∫_0^x m_ν(r - μf/ν)` under the integral sign. This file contains the abstract
differentiation lemma: for `B(β) ≥ 0` differentiable and `H(β, t)` differentiable in `β` with
derivative bounds uniform on a ball,
`d/dβ ∫_0^x e^{-B(β)t²/2}H(β, t)dt = ∫_0^x e^{-Bt²/2}(-(B't²/2)H + H')dt`.
The measurability of `t ↦ H'(β₀, t)` comes from its representation as a limit of difference
quotients.
-/
import ThermoBlowup.DFaFamily

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

/-- `∂_β e^{-B(β)t²/2} = -(B't²/2)e^{-Bt²/2}`. -/
lemma hasDerivAt_gw_param {B : ℝ → ℝ} {B' β t : ℝ} (h : HasDerivAt B B' β) :
    HasDerivAt (fun β => gw (B β) t) (gw (B β) t * (-(B' * t ^ 2 / 2))) β := by
  unfold gw
  have h1 : HasDerivAt (fun β => -(B β * t ^ 2) / 2) (-(B' * t ^ 2) / 2) β :=
    ((h.mul_const (t ^ 2)).fun_neg).div_const 2
  have h2 := h1.exp
  convert h2 using 1
  ring

/-- A difference-quotient sequence `δ/(2(n + 1)) → 0` in `𝓝[≠] 0`. -/
lemma tendsto_half_step {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => δ / 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (δ / 2)
    rwa [mul_zero] at h
  · simp only [mem_compl_iff, mem_singleton_iff]; positivity

/-- The parameter derivative at a point is a.e. strongly measurable in `t` (a limit of
difference quotients of continuous functions). -/
lemma aesm_param_deriv {H H' : ℝ → ℝ → ℝ} {β₀ δ : ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hδ : 0 < δ) (hH : ∀ t ∈ S, HasDerivAt (fun β => H β t) (H' β₀ t) β₀)
    (hHc : ∀ β ∈ ball β₀ δ, ContinuousOn (H β) S) :
    AEStronglyMeasurable (H' β₀) (volume.restrict S) := by
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun (n : ℕ) t => (δ / 2 * (1 / ((n : ℝ) + 1)))⁻¹ *
      (H (β₀ + δ / 2 * (1 / ((n : ℝ) + 1))) t - H β₀ t)) (fun n => ?_) ?_
  · have hpos : 0 < δ / 2 * (1 / ((n : ℝ) + 1)) := by positivity
    have hle : δ / 2 * (1 / ((n : ℝ) + 1)) ≤ δ / 2 := by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      nlinarith
    have hmem : β₀ + δ / 2 * (1 / ((n : ℝ) + 1)) ∈ ball β₀ δ := by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hpos]; linarith
    exact (continuousOn_const.mul ((hHc _ hmem).sub (hHc β₀ (mem_ball_self hδ)))).aestronglyMeasurable
      hS
  · filter_upwards [ae_restrict_mem hS] with t ht
    have h := (hH t ht).tendsto_slope_zero.comp (tendsto_half_step hδ)
    refine h.congr fun n => ?_
    simp only [Function.comp, smul_eq_mul]

set_option maxHeartbeats 4000000 in
/-- **Differentiation of a Gaussian-weighted integral in the parameter.** -/
theorem gw_param_integral_deriv {B B' : ℝ → ℝ} {H H' : ℝ → ℝ → ℝ} {β₀ δ x KB' KH KH' : ℝ}
    (hδ : 0 < δ) (hx : 0 ≤ x)
    (hB : ∀ β ∈ ball β₀ δ, HasDerivAt B (B' β) β)
    (hB0 : ∀ β ∈ ball β₀ δ, 0 ≤ B β)
    (hB'b : ∀ β ∈ ball β₀ δ, |B' β| ≤ KB')
    (hH : ∀ β ∈ ball β₀ δ, ∀ t ∈ Icc 0 x, HasDerivAt (fun β => H β t) (H' β t) β)
    (hHc : ∀ β ∈ ball β₀ δ, ContinuousOn (H β) (Icc 0 x))
    (hHb : ∀ β ∈ ball β₀ δ, ∀ t ∈ Icc 0 x, |H β t| ≤ KH)
    (hH'b : ∀ β ∈ ball β₀ δ, ∀ t ∈ Icc 0 x, |H' β t| ≤ KH') :
    HasDerivAt (fun β => ∫ t in (0 : ℝ)..x, gw (B β) t * H β t)
      (∫ t in (0 : ℝ)..x, gw (B β₀) t * (-(B' β₀ * t ^ 2 / 2) * H β₀ t + H' β₀ t)) β₀ := by
  have hβ₀ : β₀ ∈ ball β₀ δ := mem_ball_self hδ
  have hIoc : uIoc (0 : ℝ) x = Ioc 0 x := uIoc_of_le hx
  have hIcc : uIcc (0 : ℝ) x = Icc 0 x := uIcc_of_le hx
  have hKB' : 0 ≤ KB' := le_trans (abs_nonneg _) (hB'b β₀ hβ₀)
  have hKH : 0 ≤ KH := le_trans (abs_nonneg _) (hHb β₀ hβ₀ 0 ⟨le_rfl, hx⟩)
  have hKH' : 0 ≤ KH' := le_trans (abs_nonneg _) (hH'b β₀ hβ₀ 0 ⟨le_rfl, hx⟩)
  have hFc : ∀ β ∈ ball β₀ δ, ContinuousOn (fun t => gw (B β) t * H β t) (Icc 0 x) :=
    fun β hβ => (continuous_gw _).continuousOn.mul (hHc β hβ)
  have hmeas : ∀ᶠ β in 𝓝 β₀, AEStronglyMeasurable (fun t => gw (B β) t * H β t)
      (volume.restrict (uIoc 0 x)) := by
    filter_upwards [ball_mem_nhds β₀ hδ] with β hβ
    rw [hIoc]
    exact ((hFc β hβ).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hint : IntervalIntegrable (fun t => gw (B β₀) t * H β₀ t) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [hIcc]; exact hFc β₀ hβ₀
  have hmeas' : AEStronglyMeasurable
      (fun t => gw (B β₀) t * (-(B' β₀ * t ^ 2 / 2) * H β₀ t + H' β₀ t))
      (volume.restrict (uIoc 0 x)) := by
    rw [hIoc]
    have hH' : AEStronglyMeasurable (H' β₀) (volume.restrict (Ioc 0 x)) :=
      aesm_param_deriv measurableSet_Ioc hδ (fun t ht => hH β₀ hβ₀ t (Ioc_subset_Icc_self ht))
        (fun β hβ => (hHc β hβ).mono Ioc_subset_Icc_self)
    have hc1 : ContinuousOn (fun t => -(B' β₀ * t ^ 2 / 2) * H β₀ t) (Ioc 0 x) :=
      ((by fun_prop : Continuous fun t : ℝ => -(B' β₀ * t ^ 2 / 2)).continuousOn).mul
        ((hHc β₀ hβ₀).mono Ioc_subset_Icc_self)
    exact (continuous_gw _).aestronglyMeasurable.mul
      ((hc1.aestronglyMeasurable measurableSet_Ioc).add hH')
  have hbound : ∀ᵐ t ∂volume, t ∈ uIoc 0 x → ∀ β ∈ ball β₀ δ,
      ‖gw (B β) t * (-(B' β * t ^ 2 / 2) * H β t + H' β t)‖ ≤ KB' * x ^ 2 / 2 * KH + KH' := by
    refine Eventually.of_forall fun t ht β hβ => ?_
    rw [hIoc] at ht
    have htI : t ∈ Icc 0 x := Ioc_subset_Icc_self ht
    have hg0 := gw_pos (B β) t
    have hg1 : gw (B β) t ≤ 1 := by
      unfold gw; rw [Real.exp_le_one_iff]
      have : 0 ≤ B β * t ^ 2 := mul_nonneg (hB0 β hβ) (sq_nonneg t)
      linarith
    have ht2 : t ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ htI.1 htI.2 2
    have h1 : |B' β * t ^ 2 / 2| ≤ KB' * x ^ 2 / 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg t), abs_two]
      have := mul_le_mul (hB'b β hβ) ht2 (sq_nonneg t) hKB'
      linarith
    have h2 : |-(B' β * t ^ 2 / 2) * H β t + H' β t| ≤ KB' * x ^ 2 / 2 * KH + KH' := by
      calc |-(B' β * t ^ 2 / 2) * H β t + H' β t|
          ≤ |-(B' β * t ^ 2 / 2) * H β t| + |H' β t| := abs_add_le _ _
        _ = |B' β * t ^ 2 / 2| * |H β t| + |H' β t| := by rw [abs_mul, abs_neg]
        _ ≤ KB' * x ^ 2 / 2 * KH + KH' :=
            add_le_add (mul_le_mul h1 (hHb β hβ t htI) (abs_nonneg _) (by positivity))
              (hH'b β hβ t htI)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg0]
    calc gw (B β) t * |-(B' β * t ^ 2 / 2) * H β t + H' β t|
        ≤ 1 * (KB' * x ^ 2 / 2 * KH + KH') :=
          mul_le_mul hg1 h2 (abs_nonneg _) zero_le_one
      _ = KB' * x ^ 2 / 2 * KH + KH' := one_mul _
  have hbint : IntervalIntegrable (fun _ : ℝ => KB' * x ^ 2 / 2 * KH + KH') volume 0 x :=
    intervalIntegrable_const
  have hdiff : ∀ᵐ t ∂volume, t ∈ uIoc 0 x → ∀ β ∈ ball β₀ δ,
      HasDerivAt (fun β => gw (B β) t * H β t)
        (gw (B β) t * (-(B' β * t ^ 2 / 2) * H β t + H' β t)) β := by
    refine Eventually.of_forall fun t ht β hβ => ?_
    rw [hIoc] at ht
    have h := (hasDerivAt_gw_param (t := t) (hB β hβ)).fun_mul
      (hH β hβ t (Ioc_subset_Icc_self ht))
    convert h using 1
    ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun β t => gw (B β) t * H β t)
    (F' := fun β t => gw (B β) t * (-(B' β * t ^ 2 / 2) * H β t + H' β t))
    (ball_mem_nhds β₀ hδ) hmeas hint hmeas' hbound hbint hdiff).2

end ThermoBlowup
