/-
Copyright (c) 2026. All rights reserved.

# Differentiating an integral with a moving endpoint

For `f` jointly continuous with a jointly continuous `s`-derivative `fₛ` and a differentiable
endpoint `ζ`, `d/ds ∫_0^{ζ(s)} f(s, x)dx = ∫_0^{ζ(s)} fₛ(s, x)dx + ζ'(s)f(s, ζ(s))`
(`moving_integral_hasDerivAt`). The moving piece `∫_{ζ₀}^{ζ(s)} f(s, ·)` is written as
`(ζ(s) - ζ₀)∫_0^1 f(s, ζ₀ + t(ζ(s) - ζ₀))dt`, whose derivative at `s₀` only needs continuity of the
second factor because the first vanishes (`hasDerivAt_mul_of_eq_zero`).
-/
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Asymptotics.Lemmas

open Real Set Filter Topology MeasureTheory Asymptotics

namespace ThermoBlowup

/-- The product rule when the first factor vanishes: only continuity of the second is needed. -/
lemma hasDerivAt_mul_of_eq_zero {u g : ℝ → ℝ} {s₀ u' : ℝ} (hu : HasDerivAt u u' s₀)
    (hu0 : u s₀ = 0) (hg : ContinuousAt g s₀) :
    HasDerivAt (fun s => u s * g s) (u' * g s₀) s₀ := by
  rw [hasDerivAt_iff_isLittleO] at hu ⊢
  have h1 : (fun s => (u s - u s₀ - (s - s₀) • u') * g s) =o[𝓝 s₀]
      (fun s => (s - s₀) * (1 : ℝ)) :=
    hu.mul_isBigO (hg.tendsto.isBigO_one ℝ)
  have hb : (fun s => u' * (s - s₀)) =O[𝓝 s₀] (fun s => s - s₀) :=
    (isBigO_refl (fun s => s - s₀) (𝓝 s₀)).const_mul_left u'
  have hl : (fun s => g s - g s₀) =o[𝓝 s₀] (fun _ => (1 : ℝ)) := by
    rw [isLittleO_one_iff]
    exact tendsto_sub_nhds_zero_iff.mpr hg.tendsto
  have h2 : (fun s => u' * (s - s₀) * (g s - g s₀)) =o[𝓝 s₀] (fun s => (s - s₀) * (1 : ℝ)) :=
    hb.mul_isLittleO hl
  have h3 := h1.add h2
  simp only [mul_one] at h3
  convert h3 using 1
  funext s
  simp only [smul_eq_mul, hu0]
  ring

/-- A jointly continuous function is bounded on a compact rectangle. -/
lemma exists_bound_rect {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (a b c d : ℝ) :
    ∃ M, ∀ s ∈ Icc a b, ∀ x ∈ Icc c d, |f s x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hf.continuousOn
  exact ⟨M, fun s hs x hx => by
    have := hM (s, x) ⟨hs, hx⟩
    simpa [Function.uncurry, Real.norm_eq_abs] using this⟩

/-- **The moving piece**: `s ↦ ∫_{ζ₀}^{ζ(s)} f(s, x)dx` has derivative `ζ'f(s₀, ζ₀)` at `s₀`. -/
theorem moving_piece_hasDerivAt {f : ℝ → ℝ → ℝ} {ζ : ℝ → ℝ} {s₀ ζ' : ℝ}
    (hf : Continuous (Function.uncurry f)) (hζ : HasDerivAt ζ ζ' s₀) :
    HasDerivAt (fun s => ∫ x in ζ s₀..ζ s, f s x) (ζ' * f s₀ (ζ s₀)) s₀ := by
  set ζ₀ := ζ s₀ with hζ₀
  -- the rescaled integral
  set g : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..1, f s ((ζ s - ζ₀) * t + ζ₀) with hg
  have hK : ∀ s, (∫ x in ζ₀..ζ s, f s x) = (ζ s - ζ₀) * g s := by
    intro s
    have := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (f := fun x => f s x) (ζ s - ζ₀) ζ₀
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at this
    rw [hg]
    exact this.symm
  -- continuity of `g` at `s₀`
  have hgc : ContinuousAt g s₀ := by
    have hζc : ContinuousAt ζ s₀ := hζ.continuousAt
    obtain ⟨M, hM⟩ := exists_bound_rect hf (s₀ - 1) (s₀ + 1) (ζ₀ - 1) (ζ₀ + 1)
    have hnear : ∀ᶠ s in 𝓝 s₀, s ∈ Icc (s₀ - 1) (s₀ + 1) ∧ |ζ s - ζ₀| ≤ 1 := by
      have h1 : Icc (s₀ - 1) (s₀ + 1) ∈ 𝓝 s₀ := Icc_mem_nhds (by linarith) (by linarith)
      have h2 : ∀ᶠ s in 𝓝 s₀, |ζ s - ζ₀| < 1 := by
        have := hζc.tendsto
        rw [Metric.tendsto_nhds] at this
        filter_upwards [this 1 one_pos] with s hs
        rwa [Real.dist_eq] at hs
      filter_upwards [h1, h2] with s hs1 hs2
      exact ⟨hs1, hs2.le⟩
    apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M)
    · filter_upwards with s
      exact ((hf.comp (continuous_const.prodMk
        ((continuous_const.mul continuous_id).add continuous_const))).aestronglyMeasurable)
    · filter_upwards [hnear] with s hs
      refine Eventually.of_forall fun t ht => ?_
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
      rw [Real.norm_eq_abs]
      apply hM s hs.1
      have h3 : |(ζ s - ζ₀) * t| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg ht'.1]
        nlinarith [abs_nonneg (ζ s - ζ₀), ht'.2]
      constructor <;> linarith [abs_le.mp h3]
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun t _ => ?_
      have hp : ContinuousAt (fun s => (s, (ζ s - ζ₀) * t + ζ₀)) s₀ :=
        continuousAt_id.prodMk (((hζc.sub continuousAt_const).mul continuousAt_const).add
          continuousAt_const)
      exact hf.continuousAt.comp hp
  have hu : HasDerivAt (fun s => ζ s - ζ₀) ζ' s₀ := hζ.sub_const ζ₀
  have h := hasDerivAt_mul_of_eq_zero hu (by simp [hζ₀]) hgc
  have hg0 : g s₀ = f s₀ ζ₀ := by
    simp only [hg, hζ₀, sub_self, zero_mul, zero_add, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, one_mul]
  rw [hg0] at h
  convert h using 1
  funext s
  exact hK s

/-- **The moving-endpoint Leibniz rule.** -/
theorem moving_integral_hasDerivAt {f fs : ℝ → ℝ → ℝ} {ζ : ℝ → ℝ} {s₀ ζ' : ℝ}
    (hf : Continuous (Function.uncurry f)) (hfs : Continuous (Function.uncurry fs))
    (hfd : ∀ s x, HasDerivAt (fun s => f s x) (fs s x) s) (hζ : HasDerivAt ζ ζ' s₀) :
    HasDerivAt (fun s => ∫ x in (0 : ℝ)..ζ s, f s x)
      ((∫ x in (0 : ℝ)..ζ s₀, fs s₀ x) + ζ' * f s₀ (ζ s₀)) s₀ := by
  have hfx : ∀ s, Continuous (f s) := fun s => hf.comp (continuous_const.prodMk continuous_id)
  have hfsx : ∀ s, Continuous (fs s) := fun s => hfs.comp (continuous_const.prodMk continuous_id)
  -- the fixed part
  obtain ⟨M, hM⟩ := exists_bound_rect hfs (s₀ - 1) (s₀ + 1) (min 0 (ζ s₀)) (max 0 (ζ s₀))
  have hfixed : HasDerivAt (fun s => ∫ x in (0 : ℝ)..ζ s₀, f s x)
      (∫ x in (0 : ℝ)..ζ s₀, fs s₀ x) s₀ := by
    have hball : Ioo (s₀ - 1) (s₀ + 1) ∈ 𝓝 s₀ := Ioo_mem_nhds (by linarith) (by linarith)
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ => M) hball
      (Eventually.of_forall fun s => (hfx s).aestronglyMeasurable)
      ((hfx s₀).intervalIntegrable _ _) (hfsx s₀).aestronglyMeasurable ?_
      intervalIntegrable_const ?_).2
    · refine Eventually.of_forall fun x hx s hs => ?_
      rw [Real.norm_eq_abs]
      apply hM s ⟨hs.1.le, hs.2.le⟩
      have := uIoc_subset_uIcc hx
      rw [uIcc] at this
      exact this
    · exact Eventually.of_forall fun x _ s _ => hfd s x
  have hmoving := moving_piece_hasDerivAt hf hζ
  have hsum := hfixed.add hmoving
  convert hsum using 1
  funext s
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add_adjacent_intervals ((hfx s).intervalIntegrable _ _)
    ((hfx s).intervalIntegrable _ _)]

end ThermoBlowup
