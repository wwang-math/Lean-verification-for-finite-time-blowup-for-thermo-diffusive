/-
# `L²`-valued parameter families by dominated convergence (`pinmodesv4:F0`, `rc9:reg`(b))

The paper repeatedly passes from pointwise parameter derivatives with a common square-integrable
envelope to `C¹` dependence in a fixed Gaussian space ("dominated convergence in a fixed Gaussian
weight, followed by the pointwise fundamental theorem of calculus"). Here, for any measure `μ`:

* `lp_hasDerivAt_of_dominated`: if `β ↦ F(β, x)` has derivative `F'(β, x)` on a ball around `β₀`
  for every `x`, with `|F'(β, x)| ≤ g(x)` there and `g ∈ L²(μ)`, then `β ↦ F(β, ·) ∈ L²(μ)` is
  differentiable at `β₀` with derivative `F'(β₀, ·)`;
* `lp_continuousAt_of_dominated`: pointwise continuity with an `L²` envelope gives continuity in
  `L²(μ)`;
* `lp_C1_of_dominated`: hence a pointwise `C¹` family with a common envelope is `C¹` in `L²(μ)`.
-/
import ThermoBlowup.FuelNatural

open Real MeasureTheory Set Filter Topology Metric

namespace ThermoBlowup

variable {μ : Measure ℝ}

/-- `‖f‖_{L²} = (∫‖f‖²)^{1/2}` for a representative. -/
lemma norm_toLp_eq_sqrt {f : ℝ → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_integral]
  congr 1
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx => by simp only [hx])

/-- **Differentiation of an `L²`-valued family by dominated convergence.** -/
theorem lp_hasDerivAt_of_dominated {F F' : ℝ → ℝ → ℂ} {g : ℝ → ℝ} {β₀ δ : ℝ} (hδ : 0 < δ)
    (hF : ∀ β, MemLp (F β) 2 μ) (hF' : MemLp (F' β₀) 2 μ)
    (hderiv : ∀ x, ∀ β ∈ ball β₀ δ, HasDerivAt (fun b => F b x) (F' β x) β)
    (hbound : ∀ x, ∀ β ∈ ball β₀ δ, ‖F' β x‖ ≤ g x)
    (hg : Integrable (fun x => g x ^ 2) μ) :
    HasDerivAt (fun β => (hF β).toLp (F β)) (hF'.toLp (F' β₀)) β₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  set q : ℝ → ℝ → ℂ := fun t x => t⁻¹ • (F (β₀ + t) x - F β₀ x) - F' β₀ x with hq
  have hqm : ∀ t, MemLp (q t) 2 μ := fun t =>
    (((hF (β₀ + t)).sub (hF β₀)).const_smul t⁻¹).sub hF'
  have hid : ∀ t, t⁻¹ • ((hF (β₀ + t)).toLp (F (β₀ + t)) - (hF β₀).toLp (F β₀)) -
      hF'.toLp (F' β₀) = (hqm t).toLp (q t) := by
    intro t
    rw [← MemLp.toLp_sub, ← MemLp.toLp_const_smul, ← MemLp.toLp_sub]
    rfl
  simp_rw [hid, norm_toLp_eq_sqrt]
  rw [← Real.sqrt_zero]
  refine (Real.continuous_sqrt.tendsto 0).comp ?_
  have hlim : ∀ x, Tendsto (fun t => ‖q t x‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    intro x
    have h := hasDerivAt_iff_tendsto_slope_zero.mp (hderiv x β₀ (mem_ball_self hδ))
    have h2 : Tendsto (fun t => q t x) (𝓝[≠] 0) (𝓝 0) := by
      have := h.sub_const (F' β₀ x)
      rwa [sub_self] at this
    have h3 := (h2.norm).pow 2
    simpa using h3
  have hball : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| < δ := by
    have h : ball (0 : ℝ) δ ∈ 𝓝[≠] (0 : ℝ) := nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ)
    filter_upwards [h] with t ht
    rwa [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  have hbd : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂μ, ‖‖q t x‖ ^ 2‖ ≤ 4 * g x ^ 2 := by
    filter_upwards [hball, self_mem_nhdsWithin] with t ht ht0
    refine Eventually.of_forall fun x => ?_
    have hmv : ‖F (β₀ + t) x - F β₀ x‖ ≤ g x * ‖(β₀ + t) - β₀‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun b => F b x) (s := ball β₀ δ)
        (fun y hy => (hderiv x y hy).hasDerivWithinAt) (fun y hy => hbound x y hy)
        (convex_ball β₀ δ) (mem_ball_self hδ)
        (by rw [mem_ball, Real.dist_eq, add_sub_cancel_left]; exact ht)
    have hq2 : ‖q t x‖ ≤ 2 * g x := by
      have h1 : ‖t⁻¹ • (F (β₀ + t) x - F β₀ x)‖ ≤ g x := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv]
        have ht' : 0 < |t| := abs_pos.mpr ht0
        have hmv' : ‖F (β₀ + t) x - F β₀ x‖ ≤ g x * |t| := by
          rwa [add_sub_cancel_left, Real.norm_eq_abs] at hmv
        rw [inv_mul_le_iff₀ ht']
        linarith
      calc ‖q t x‖ ≤ ‖t⁻¹ • (F (β₀ + t) x - F β₀ x)‖ + ‖F' β₀ x‖ := norm_sub_le _ _
        _ ≤ g x + g x := add_le_add h1 (hbound x β₀ (mem_ball_self hδ))
        _ = 2 * g x := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖q t x‖ ^ 2 ≤ (2 * g x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq2 2
      _ = 4 * g x ^ 2 := by ring
  have hmeas : ∀ᶠ t in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (fun x => ‖q t x‖ ^ 2) μ :=
    Eventually.of_forall fun t => (hqm t).aestronglyMeasurable.norm.pow 2
  have := tendsto_integral_filter_of_dominated_convergence (fun x => 4 * g x ^ 2) hmeas hbd
    (hg.const_mul 4) (Eventually.of_forall hlim)
  simpa using this

/-- **Continuity of an `L²`-valued family by dominated convergence.** -/
theorem lp_continuousAt_of_dominated {G : ℝ → ℝ → ℂ} {g : ℝ → ℝ} {β₀ δ : ℝ} (hδ : 0 < δ)
    (hG : ∀ β, MemLp (G β) 2 μ) (hcont : ∀ x, ContinuousAt (fun b => G b x) β₀)
    (hbound : ∀ x, ∀ β ∈ ball β₀ δ, ‖G β x‖ ≤ g x)
    (hg : Integrable (fun x => g x ^ 2) μ) :
    ContinuousAt (fun β => (hG β).toLp (G β)) β₀ := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hid : ∀ β, (hG β).toLp (G β) - (hG β₀).toLp (G β₀) =
      ((hG β).sub (hG β₀)).toLp (fun x => G β x - G β₀ x) := fun β => by
    rw [← MemLp.toLp_sub]
    rfl
  simp_rw [hid, norm_toLp_eq_sqrt]
  rw [← Real.sqrt_zero]
  refine (Real.continuous_sqrt.tendsto 0).comp ?_
  have hlim : ∀ x, Tendsto (fun β => ‖G β x - G β₀ x‖ ^ 2) (𝓝 β₀) (𝓝 0) := by
    intro x
    have h := ((hcont x).tendsto.sub_const (G β₀ x)).norm.pow 2
    simpa using h
  have hbd : ∀ᶠ β in 𝓝 β₀, ∀ᵐ x ∂μ, ‖‖G β x - G β₀ x‖ ^ 2‖ ≤ 4 * g x ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds β₀ hδ] with β hβ
    refine Eventually.of_forall fun x => ?_
    have h1 := hbound x β hβ
    have h2 := hbound x β₀ (mem_ball_self hδ)
    have hn : ‖G β x - G β₀ x‖ ≤ 2 * g x := by
      calc ‖G β x - G β₀ x‖ ≤ ‖G β x‖ + ‖G β₀ x‖ := norm_sub_le _ _
        _ ≤ g x + g x := add_le_add h1 h2
        _ = 2 * g x := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖G β x - G β₀ x‖ ^ 2 ≤ (2 * g x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = 4 * g x ^ 2 := by ring
  have hmeas : ∀ᶠ β in 𝓝 β₀, AEStronglyMeasurable (fun x => ‖G β x - G β₀ x‖ ^ 2) μ :=
    Eventually.of_forall fun β => ((hG β).sub (hG β₀)).aestronglyMeasurable.norm.pow 2
  have := tendsto_integral_filter_of_dominated_convergence (fun x => 4 * g x ^ 2) hmeas hbd
    (hg.const_mul 4) (Eventually.of_forall hlim)
  simpa using this

/-- **`C¹` dependence in `L²(μ)` by dominated convergence** (`pinmodesv4:F0`, `rc9:reg`(b)): a
family that is pointwise `C¹` in the parameter on a ball, with a common square-integrable envelope
for its derivative, is differentiable in `L²(μ)` at every point of the ball with derivative the
pointwise derivative, and that derivative is continuous in `L²(μ)`. -/
theorem lp_C1_of_dominated {F F' : ℝ → ℝ → ℂ} {g : ℝ → ℝ} {β₀ δ : ℝ}
    (hF : ∀ β, MemLp (F β) 2 μ) (hF' : ∀ β, MemLp (F' β) 2 μ)
    (hderiv : ∀ x, ∀ β ∈ ball β₀ δ, HasDerivAt (fun b => F b x) (F' β x) β)
    (hcont : ∀ x, ∀ β ∈ ball β₀ δ, ContinuousAt (fun b => F' b x) β)
    (hbound : ∀ x, ∀ β ∈ ball β₀ δ, ‖F' β x‖ ≤ g x)
    (hg : Integrable (fun x => g x ^ 2) μ) :
    ∀ β ∈ ball β₀ δ, HasDerivAt (fun b => (hF b).toLp (F b)) ((hF' β).toLp (F' β)) β ∧
      ContinuousAt (fun b => (hF' b).toLp (F' b)) β := by
  intro β hβ
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_ball.mem_nhds hβ |> Metric.mem_nhds_iff.mp
  refine ⟨lp_hasDerivAt_of_dominated hε hF (hF' β) (fun x b hb => hderiv x b (hεsub hb))
    (fun x b hb => hbound x b (hεsub hb)) hg,
    lp_continuousAt_of_dominated hε hF' (fun x => hcont x β hβ)
    (fun x b hb => hbound x b (hεsub hb)) hg⟩

end ThermoBlowup
