/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# The Duhamel representation of bounded classical solutions

The paper repeatedly writes solutions of heat equations through the heat kernel: the
"Duhamel representation of the localized heat equation" (`hottempgradv5:localheat`), the
"localized heat formula" (`coldgradv5:strip`), "the Duhamel formula" (`coldgradv5:theorem`), the
"cold thermal representation" (`coldtrajv5:scalarcut`). This file proves that representation for
every bounded classical solution:

if `u` is bounded and continuous on `[0, t₁] × ℝ`, `C^{1,2}` in the open strip with jointly
continuous `u_t`, and `u_t = d u_xx + f` there with `f` bounded and continuous, then for
`0 < t ≤ t₁`
`u(t, x) = ∫ G(dt, x - y) u(0, y) dy + ∫_0^t ∫ G(d(t - s), x - y) f(s, y) dy ds`
(`duhamel_representation`).

The proof tests the equation against `G(d(t - s), x - y) χ_R(y)` with a cutoff `χ_R`. The
cutoff makes every integration by parts legitimate for merely bounded `u`; the errors carry a
factor `1/R` and vanish as `R → ∞`. The limit `s ↑ t` is the approximate identity of
`HeatKernel.lean`.
-/
import ThermoBlowup.HeatKernel

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

/-! ### A cutoff -/

/-- A fixed smooth bump on the line, equal to `1` on `[-1, 1]` and to `0` outside `(-2, 2)`. -/
noncomputable def bump12 : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The rescaled cutoff `χ_R(y) = χ(y/R)`. -/
noncomputable def cutoffR (R y : ℝ) : ℝ := bump12 (y / R)

lemma cutoffR_nonneg (R y : ℝ) : 0 ≤ cutoffR R y := bump12.nonneg

lemma cutoffR_le_one (R y : ℝ) : cutoffR R y ≤ 1 := bump12.le_one

lemma cutoffR_eq_one {R y : ℝ} (hR : 0 < R) (hy : |y| ≤ R) : cutoffR R y = 1 := by
  unfold cutoffR
  apply bump12.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hR,
    div_le_iff₀ hR]
  show |y| ≤ 1 * R
  linarith

lemma cutoffR_eq_zero {R y : ℝ} (hR : 0 < R) (hy : 2 * R ≤ |y|) : cutoffR R y = 0 := by
  unfold cutoffR
  by_contra h
  have hmem : y / R ∈ Function.support (bump12 : ℝ → ℝ) := h
  rw [bump12.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div,
    abs_of_pos hR, div_lt_iff₀ hR] at hmem
  have : bump12.rOut = 2 := rfl
  rw [this] at hmem
  linarith

lemma bump12_contDiff (n : ℕ) : ContDiff ℝ n (bump12 : ℝ → ℝ) := bump12.contDiff

lemma cutoffR_contDiff (R : ℝ) (n : ℕ) : ContDiff ℝ n (cutoffR R) := by
  unfold cutoffR
  exact (bump12_contDiff n).comp (contDiff_id.div_const R)

lemma cutoffR_hasCompactSupport {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoffR R) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * R)) (b := 2 * R)) fun y hy => ?_
  apply cutoffR_eq_zero hR
  by_contra h
  push Not at h
  exact hy (abs_le.mp h.le)

/-- `χ_R` vanishes near every point with `|y| > 2R`, hence so do its derivatives. -/
lemma cutoffR_eventually_zero {R y : ℝ} (hR : 0 < R) (hy : 2 * R < |y|) :
    cutoffR R =ᶠ[𝓝 y] fun _ => 0 := by
  have hopen : IsOpen {z : ℝ | 2 * R < |z|} := isOpen_lt continuous_const continuous_abs
  filter_upwards [hopen.mem_nhds hy] with z hz
  exact cutoffR_eq_zero hR hz.le

lemma cutoffR_deriv_eq_zero {R y : ℝ} (hR : 0 < R) (hy : 2 * R < |y|) :
    deriv (cutoffR R) y = 0 ∧ deriv (deriv (cutoffR R)) y = 0 := by
  have h1 := cutoffR_eventually_zero hR hy
  have h2 : deriv (cutoffR R) =ᶠ[𝓝 y] deriv (fun _ : ℝ => (0 : ℝ)) := h1.deriv
  have h3 : deriv (deriv (cutoffR R)) =ᶠ[𝓝 y] deriv (deriv (fun _ : ℝ => (0 : ℝ))) := h2.deriv
  simp only [deriv_const'] at h2 h3
  exact ⟨h2.eq_of_nhds, h3.eq_of_nhds⟩

/-- The derivatives of the rescaled cutoff. -/
lemma cutoffR_hasDerivAt {R : ℝ} (y : ℝ) :
    HasDerivAt (cutoffR R) (deriv (bump12 : ℝ → ℝ) (y / R) / R) y := by
  have hb : HasDerivAt (bump12 : ℝ → ℝ) (deriv (bump12 : ℝ → ℝ) (y / R)) (y / R) :=
    ((bump12_contDiff 1).differentiable one_ne_zero (y / R)).hasDerivAt
  have h := hb.comp y ((hasDerivAt_id' y).div_const R)
  have e : cutoffR R = (bump12 : ℝ → ℝ) ∘ (fun x => x / R) := rfl
  rw [e]
  convert h using 1
  ring

lemma cutoffR_hasDerivAt2 {R : ℝ} (y : ℝ) :
    HasDerivAt (fun z => deriv (bump12 : ℝ → ℝ) (z / R) / R)
      (deriv (deriv (bump12 : ℝ → ℝ)) (y / R) / R ^ 2) y := by
  have hd : Differentiable ℝ (deriv (bump12 : ℝ → ℝ)) :=
    (bump12_contDiff 2).differentiable_deriv_two
  have h := ((hd (y / R)).hasDerivAt.comp y ((hasDerivAt_id' y).div_const R)).div_const R
  have e : (fun z => deriv (bump12 : ℝ → ℝ) (z / R) / R) =
      fun z => (deriv (bump12 : ℝ → ℝ) ∘ fun x => x / R) z / R := rfl
  rw [e]
  convert h using 1
  by_cases hR : R = 0
  · simp [hR]
  · field_simp

lemma cutoffR_deriv {R : ℝ} : deriv (cutoffR R) = fun y => deriv (bump12 : ℝ → ℝ) (y / R) / R := by
  funext y
  exact (cutoffR_hasDerivAt y).deriv

lemma cutoffR_deriv2 {R : ℝ} (y : ℝ) :
    deriv (deriv (cutoffR R)) y = deriv (deriv (bump12 : ℝ → ℝ)) (y / R) / R ^ 2 := by
  rw [cutoffR_deriv]
  exact (cutoffR_hasDerivAt2 y).deriv

/-- **Derivative bounds for the cutoff**: `|χ_R'| ≤ C₁/R`, `|χ_R''| ≤ C₂/R²`. -/
theorem cutoffR_deriv_bounds : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ R > 0, ∀ y,
    |deriv (cutoffR R) y| ≤ C₁ / R ∧ |deriv (deriv (cutoffR R)) y| ≤ C₂ / R ^ 2 := by
  have hc1 : Continuous (deriv (bump12 : ℝ → ℝ)) :=
    (bump12_contDiff 1).continuous_deriv le_rfl
  have hc2 : Continuous (deriv (deriv (bump12 : ℝ → ℝ))) := by
    have h : ContDiff ℝ 1 (deriv (bump12 : ℝ → ℝ)) := (bump12_contDiff 2).deriv'
    exact h.continuous_deriv le_rfl
  have hs1 : HasCompactSupport (deriv (bump12 : ℝ → ℝ)) := bump12.hasCompactSupport.deriv
  have hs2 : HasCompactSupport (deriv (deriv (bump12 : ℝ → ℝ))) := hs1.deriv
  obtain ⟨C₁, hC₁⟩ := hc1.bounded_above_of_compact_support hs1
  obtain ⟨C₂, hC₂⟩ := hc2.bounded_above_of_compact_support hs2
  have hC₁0 : 0 ≤ C₁ := le_trans (norm_nonneg _) (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ := le_trans (norm_nonneg _) (hC₂ 0)
  refine ⟨C₁, C₂, hC₁0, hC₂0, fun R hR y => ⟨?_, ?_⟩⟩
  · rw [cutoffR_deriv, abs_div, abs_of_pos hR]
    exact div_le_div_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC₁ (y / R)) hR.le
  · rw [cutoffR_deriv2, abs_div, abs_of_pos (by positivity : 0 < R ^ 2)]
    exact div_le_div_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC₂ (y / R))
      (by positivity)

/-- `χ_R(y) → 1` as `R → ∞`, along `R = n + 1`. -/
lemma tendsto_cutoffR (y : ℝ) :
    Tendsto (fun n : ℕ => cutoffR ((n : ℝ) + 1) y) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  obtain ⟨N, hN⟩ := exists_nat_ge |y|
  filter_upwards [eventually_ge_atTop N] with n hn
  symm
  apply cutoffR_eq_one (by positivity)
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-! ### Integration by parts against a compactly supported test function -/

/-- **Two integrations by parts.** If `φ` and `w` are twice differentiable with continuous
second derivatives and `φ, φ', φ''` vanish for `|y| ≥ L`, then `∫φ w'' = ∫φ'' w`. -/
theorem integral_mul_deriv2_eq {φ φ' φ'' w w' w'' : ℝ → ℝ} {L : ℝ}
    (hφ : ∀ y, HasDerivAt φ (φ' y) y) (hφ' : ∀ y, HasDerivAt φ' (φ'' y) y)
    (hφ''c : Continuous φ'')
    (hw : ∀ y, HasDerivAt w (w' y) y) (hw' : ∀ y, HasDerivAt w' (w'' y) y)
    (hw''c : Continuous w'')
    (hsupp : ∀ y, L ≤ |y| → φ y = 0 ∧ φ' y = 0 ∧ φ'' y = 0) :
    ∫ y, φ y * w'' y = ∫ y, φ'' y * w y := by
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun y => (hφ y).continuousAt
  have hφ'c : Continuous φ' := continuous_iff_continuousAt.mpr fun y => (hφ' y).continuousAt
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun y => (hw y).continuousAt
  have hw'c : Continuous w' := continuous_iff_continuousAt.mpr fun y => (hw' y).continuousAt
  have hK : ∀ g : ℝ → ℝ, (∀ y, L ≤ |y| → g y = 0) → HasCompactSupport g := by
    intro g hg
    refine HasCompactSupport.intro (isCompact_Icc (a := -|L|) (b := |L|)) fun y hy => ?_
    apply hg
    by_contra h
    push Not at h
    exact hy (abs_le.mp (le_trans h.le (le_abs_self L)))
  have hsφ : HasCompactSupport φ := hK φ fun y hy => (hsupp y hy).1
  have hsφ' : HasCompactSupport φ' := hK φ' fun y hy => (hsupp y hy).2.1
  have hsφ'' : HasCompactSupport φ'' := hK φ'' fun y hy => (hsupp y hy).2.2
  -- first integration by parts: `∫φ w'' = -∫φ' w'`
  have h1 : ∫ y, φ y * w'' y = -∫ y, φ' y * w' y :=
    integral_mul_deriv_eq_deriv_mul_of_integrable (fun y _ => hφ y) (fun y _ => hw' y)
      ((hφc.mul hw''c).integrable_of_hasCompactSupport (hsφ.mul_right))
      ((hφ'c.mul hw'c).integrable_of_hasCompactSupport (hsφ'.mul_right))
      ((hφc.mul hw'c).integrable_of_hasCompactSupport (hsφ.mul_right))
  -- second: `∫φ' w' = -∫φ'' w`
  have h2 : ∫ y, φ' y * w' y = -∫ y, φ'' y * w y :=
    integral_mul_deriv_eq_deriv_mul_of_integrable (fun y _ => hφ' y) (fun y _ => hw y)
      ((hφ'c.mul hw'c).integrable_of_hasCompactSupport (hsφ'.mul_right))
      ((hφ''c.mul hwc).integrable_of_hasCompactSupport (hsφ''.mul_right))
      ((hφ'c.mul hwc).integrable_of_hasCompactSupport (hsφ'.mul_right))
  rw [h1, h2, neg_neg]

/-! ### Space and time derivatives of the shifted kernel -/

/-- `∂_y G(T, x - y) = ((x - y)/(2T)) G(T, x - y)`. -/
noncomputable def heatKernelY (T z : ℝ) : ℝ := z / (2 * T) * heatKernel T z

/-- `G_xx(T, z) = (z²/(4T²) - 1/(2T)) G(T, z)`. -/
noncomputable def heatKernelXX (T z : ℝ) : ℝ := (z ^ 2 / (4 * T ^ 2) - 1 / (2 * T)) * heatKernel T z

theorem heatKernel_sub_hasDerivAt {T : ℝ} (hT : 0 < T) (x y : ℝ) :
    HasDerivAt (fun y => heatKernel T (x - y)) (heatKernelY T (x - y)) y := by
  have h : HasDerivAt (fun y => heatKernel T (x - y))
      (-((x - y) / (2 * T)) * heatKernel T (x - y) * (-1)) y :=
    (heatKernel_hasDerivAt_x hT (x - y)).comp y ((hasDerivAt_id' y).const_sub x)
  unfold heatKernelY
  convert h using 1
  ring

theorem heatKernelY_sub_hasDerivAt {T : ℝ} (hT : 0 < T) (x y : ℝ) :
    HasDerivAt (fun y => heatKernelY T (x - y)) (heatKernelXX T (x - y)) y := by
  have h0 := (heatKernel_hasDerivAt_xx hT (x - y)).neg
  have h1 : HasDerivAt (heatKernelY T)
      (-(((x - y) ^ 2 / (4 * T ^ 2) - 1 / (2 * T)) * heatKernel T (x - y))) (x - y) := by
    convert h0 using 1
    funext z
    unfold heatKernelY
    simp only [Pi.neg_apply]
    ring
  have h := h1.comp y ((hasDerivAt_id' y).const_sub x)
  have e : (fun y => heatKernelY T (x - y)) = heatKernelY T ∘ fun y => x - y := rfl
  rw [e]
  unfold heatKernelXX
  convert h using 1
  ring

/-- `∂_r G(d(t - r), z) = -d G_xx(d(t - r), z)` for `r < t`. -/
theorem heatKernel_time_hasDerivAt {d t r : ℝ} (hd : 0 < d) (hr : r < t) (z : ℝ) :
    HasDerivAt (fun r => heatKernel (d * (t - r)) z) (-(d * heatKernelXX (d * (t - r)) z)) r := by
  have hT : 0 < d * (t - r) := mul_pos hd (by linarith)
  have h := (heatKernel_hasDerivAt_t hT z).comp r (((hasDerivAt_id' r).const_sub t).const_mul d)
  have e : (fun r => heatKernel (d * (t - r)) z) =
      (fun s => heatKernel s z) ∘ fun r => d * (t - r) := rfl
  rw [e]
  unfold heatKernelXX
  convert h using 1
  ring

lemma heatKernel_continuous_time {z : ℝ} : ContinuousOn (fun T => heatKernel T z) (Ioi 0) := by
  intro T hT
  exact (heatKernel_hasDerivAt_t hT z).continuousAt.continuousWithinAt

lemma heatKernel_continuous {T : ℝ} : Continuous (heatKernel T) := by
  unfold heatKernel
  exact continuous_const.mul (Real.continuous_exp.comp
    (((continuous_pow 2).neg).div_const _))

lemma heatKernelY_continuous {T : ℝ} : Continuous (heatKernelY T) := by
  unfold heatKernelY
  exact (continuous_id.div_const _).mul heatKernel_continuous

lemma heatKernelXX_continuous {T : ℝ} : Continuous (heatKernelXX T) := by
  unfold heatKernelXX
  exact (((continuous_pow 2).div_const _).sub continuous_const).mul heatKernel_continuous

/-- Joint continuity of the kernel in positive time. -/
lemma heatKernel_jointly_continuous :
    ContinuousOn (fun p : ℝ × ℝ => heatKernel p.1 p.2) (Ioi 0 ×ˢ univ) := by
  have hpos : ∀ p ∈ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)), 0 < p.1 := fun p hp => hp.1
  have hden : ContinuousOn (fun p : ℝ × ℝ => 4 * p.1) (Ioi 0 ×ˢ univ) :=
    (continuous_const.mul continuous_fst).continuousOn
  have h1 : ContinuousOn (fun p : ℝ × ℝ => (√(4 * π * p.1))⁻¹) (Ioi 0 ×ˢ univ) := by
    refine ContinuousOn.inv₀ ?_ fun p hp => (sqrt_four_pi_pos (hpos p hp)).ne'
    exact (Real.continuous_sqrt.comp (continuous_const.mul continuous_fst)).continuousOn
  have h2 : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-p.2 ^ 2 / (4 * p.1))) (Ioi 0 ×ˢ univ) := by
    refine Real.continuous_exp.comp_continuousOn ?_
    refine ContinuousOn.div ((continuous_snd.pow 2).neg.continuousOn) hden fun p hp => ?_
    exact mul_ne_zero four_ne_zero (hpos p hp).ne'
  exact h1.mul h2

lemma heatKernelXX_jointly_continuous :
    ContinuousOn (fun p : ℝ × ℝ => heatKernelXX p.1 p.2) (Ioi 0 ×ˢ univ) := by
  have hpos : ∀ p ∈ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)), 0 < p.1 := fun p hp => hp.1
  have hd1 : ContinuousOn (fun p : ℝ × ℝ => 4 * p.1 ^ 2) (Ioi 0 ×ˢ univ) :=
    (continuous_const.mul (continuous_fst.pow 2)).continuousOn
  have hd2 : ContinuousOn (fun p : ℝ × ℝ => 2 * p.1) (Ioi 0 ×ˢ univ) :=
    (continuous_const.mul continuous_fst).continuousOn
  have h1 : ContinuousOn (fun p : ℝ × ℝ => p.2 ^ 2 / (4 * p.1 ^ 2)) (Ioi 0 ×ˢ univ) :=
    ContinuousOn.div (continuous_snd.pow 2).continuousOn hd1 fun p hp =>
      mul_ne_zero four_ne_zero (pow_ne_zero 2 (hpos p hp).ne')
  have h2 : ContinuousOn (fun p : ℝ × ℝ => 1 / (2 * p.1)) (Ioi 0 ×ˢ univ) :=
    ContinuousOn.div continuous_const.continuousOn hd2 fun p hp =>
      mul_ne_zero two_ne_zero (hpos p hp).ne'
  exact (h1.sub h2).mul heatKernel_jointly_continuous

/-- `∫|∂_y G(T, x - y)| dy = (πT)^{-1/2}`. -/
theorem integral_abs_heatKernelY {T : ℝ} (hT : 0 < T) (x : ℝ) :
    ∫ y, |heatKernelY T (x - y)| = 1 / √(π * T) := by
  have e : (fun y => |heatKernelY T (x - y)|) = fun y => (fun z => |z| / (2 * T) * heatKernel T z)
      (x - y) := by
    funext y
    unfold heatKernelY
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * T),
      abs_of_nonneg (heatKernel_nonneg _ _)]
  rw [e, integral_sub_left_eq_self (fun z => |z| / (2 * T) * heatKernel T z) volume x]
  exact integral_abs_heatKernel_x hT

theorem integrable_abs_heatKernelY {T : ℝ} (hT : 0 < T) (x : ℝ) :
    Integrable (fun y => |heatKernelY T (x - y)|) := by
  have h := (integrable_abs_heatKernel_x hT).comp_sub_left x
  refine h.congr (Eventually.of_forall fun y => ?_)
  unfold heatKernelY
  simp only
  rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * T),
    abs_of_nonneg (heatKernel_nonneg _ _)]

/-- Uniform Gaussian majorant of the kernel for times in `[σ, Σ]`. -/
theorem heatKernel_le_of_mem {σ S T : ℝ} (hσ : 0 < σ) (h1 : σ ≤ T) (h2 : T ≤ S) (z : ℝ) :
    heatKernel T z ≤ (√(4 * π * σ))⁻¹ * Real.exp (-(1 / (4 * S)) * z ^ 2) := by
  have hT : 0 < T := lt_of_lt_of_le hσ h1
  rw [heatKernel_def']
  apply mul_le_mul
  · apply inv_anti₀ (sqrt_four_pi_pos hσ)
    apply Real.sqrt_le_sqrt
    nlinarith [Real.pi_pos]
  · apply Real.exp_le_exp.mpr
    have : 1 / (4 * S) ≤ 1 / (4 * T) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    nlinarith [sq_nonneg z]
  · positivity
  · positivity

/-! ### Generic helpers -/

/-- A continuous function vanishing for `|y| > L` is integrable. -/
lemma integrable_of_continuous_of_vanish {g : ℝ → ℝ} {L : ℝ} (hg : Continuous g)
    (hz : ∀ y, L < |y| → g y = 0) : Integrable g := by
  refine hg.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := -|L|) (b := |L|)) fun y hy => ?_)
  apply hz
  by_contra h
  push Not at h
  exact hy (abs_le.mp (le_trans h (le_abs_self L)))

/-- A function continuous and bounded on `(a, b)` is interval integrable on `[a, b]`. -/
lemma intervalIntegrable_of_continuousOn_Ioo {g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Ioo a b)) (hC : ∀ s ∈ Ioo a b, |g s| ≤ C) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  have hconst : IntegrableOn (fun _ => C) (Ioo a b) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  refine hconst.mono' (hg.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs]
  exact hC s hs

/-- A function whose values at `s` are the derivatives of `Φ` and are bounded on `(a, b]` is
interval integrable on `[a, b]`. -/
lemma intervalIntegrable_deriv_of_bdd {Φ : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hC : ∀ s ∈ Ioc a b, |deriv Φ s| ≤ C) : IntervalIntegrable (deriv Φ) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := C) ?_ (measurable_deriv Φ).aestronglyMeasurable ?_
  · rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs]
    exact hC s hs

/-! ### The setting -/

/-- The hypotheses of the Duhamel representation: `u` is a bounded classical solution of
`u_t = d u_xx + f` on `[0, t₁] × ℝ` with a bounded continuous source `f`. -/
structure DuhamelHyp (d t₁ M Mf : ℝ) (u f : ℝ → ℝ → ℝ) : Prop where
  pos_d : 0 < d
  cont : ContinuousOn (Function.uncurry u) (Icc 0 t₁ ×ˢ univ)
  bdd : ∀ s ∈ Icc 0 t₁, ∀ y, |u s y| ≤ M
  diffTime : ∀ s ∈ Ioo 0 t₁, ∀ y, DifferentiableAt ℝ (fun r => u r y) s
  contTime : ContinuousOn (Function.uncurry (dTime u)) (Ioo 0 t₁ ×ˢ univ)
  space : ∀ s ∈ Ioo 0 t₁, ContDiff ℝ 2 (u s)
  fcont : ContinuousOn (Function.uncurry f) (Ioo 0 t₁ ×ˢ univ)
  fbdd : ∀ s ∈ Ioo 0 t₁, ∀ y, |f s y| ≤ Mf
  pde : ∀ s ∈ Ioo 0 t₁, ∀ y, dTime u s y = d * dSpace2 u s y + f s y

namespace DuhamelHyp

variable {d t₁ M Mf : ℝ} {u f : ℝ → ℝ → ℝ}

lemma slice {g : ℝ → ℝ → ℝ} {S : Set ℝ} (hg : ContinuousOn (Function.uncurry g) (S ×ˢ univ))
    {s : ℝ} (hs : s ∈ S) : Continuous (g s) :=
  hg.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨hs, mem_univ y⟩

lemma timeSlice {g : ℝ → ℝ → ℝ} {S : Set ℝ} (hg : ContinuousOn (Function.uncurry g) (S ×ˢ univ))
    (y : ℝ) : ContinuousOn (fun r => g r y) S :=
  hg.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hr => ⟨hr, mem_univ y⟩

lemma M_nonneg (H : DuhamelHyp d t₁ M Mf u f) (ht₁ : 0 ≤ t₁) : 0 ≤ M :=
  le_trans (abs_nonneg _) (H.bdd 0 ⟨le_rfl, ht₁⟩ 0)

end DuhamelHyp

/-- The cutoff-localized heat pairing `Φ_R(r) = ∫ G(d(t - r), x - y) χ_R(y) u(r, y) dy`. -/
noncomputable def locPair (d t x R : ℝ) (u : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ y, heatKernel (d * (t - r)) (x - y) * (cutoffR R y * u r y)

/-- Its derivative after the two integrations by parts:
`Ψ_R(s) = ∫G χ_R f + d ∫(2 ∂_yG χ_R' + G χ_R'') u`. -/
noncomputable def locPairDeriv (d t x R : ℝ) (u f : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ y, heatKernel (d * (t - s)) (x - y) * (cutoffR R y * f s y)) +
    d * ∫ y, (2 * heatKernelY (d * (t - s)) (x - y) * deriv (cutoffR R) y +
      heatKernel (d * (t - s)) (x - y) * deriv (deriv (cutoffR R)) y) * u s y

section Main

variable {d t₁ M Mf : ℝ} {u f : ℝ → ℝ → ℝ}

set_option maxHeartbeats 1000000 in
/-- **Step 1: differentiation under the integral sign.** -/
theorem locPair_hasDerivAt_raw (H : DuhamelHyp d t₁ M Mf u f) {t x R s : ℝ} (hR : 0 < R)
    (ht : t ≤ t₁) (hs : s ∈ Ioo 0 t) :
    HasDerivAt (locPair d t x R u)
      (∫ y, (-(d * heatKernelXX (d * (t - s)) (x - y))) * (cutoffR R y * u s y) +
        heatKernel (d * (t - s)) (x - y) * (cutoffR R y * dTime u s y)) s := by
  have hd := H.pos_d
  set a := s / 2 with ha
  set b := (s + t) / 2 with hb
  have has : a < s := by rw [ha]; linarith [hs.1]
  have hsb : s < b := by rw [hb]; linarith [hs.2]
  have ha0 : 0 < a := by rw [ha]; linarith [hs.1]
  have hbt : b < t := by rw [hb]; linarith [hs.2]
  -- the integrand and its derivative, kept opaque
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → ℝ,
      F = fun r y => heatKernel (d * (t - r)) (x - y) * (cutoffR R y * u r y) := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : ℝ → ℝ → ℝ, F' = fun r y =>
      (-(d * heatKernelXX (d * (t - r)) (x - y))) * (cutoffR R y * u r y) +
        heatKernel (d * (t - r)) (x - y) * (cutoffR R y * dTime u r y) := ⟨_, rfl⟩
  have e1 : locPair d t x R u = fun r => ∫ y, F r y := by rw [hF]; rfl
  have e2 : (∫ y, (-(d * heatKernelXX (d * (t - s)) (x - y))) * (cutoffR R y * u s y) +
      heatKernel (d * (t - s)) (x - y) * (cutoffR R y * dTime u s y)) = ∫ y, F' s y := by
    rw [hF']
  rw [e1, e2]
  -- a bound on the compact set `[a, b] × [-2R, 2R]`
  obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × ℝ), K = Icc a b ×ˢ Icc (-(2 * R)) (2 * R) := ⟨_, rfl⟩
  have hKc : IsCompact K := by rw [hK]; exact isCompact_Icc.prod isCompact_Icc
  have hKsub1 : ∀ p ∈ K, p.1 ∈ Ioo 0 t₁ := fun p hp => by
    rw [hK] at hp
    exact ⟨lt_of_lt_of_le ha0 hp.1.1, lt_of_le_of_lt hp.1.2 (lt_of_lt_of_le hbt ht)⟩
  have hKpos : ∀ p ∈ K, 0 < d * (t - p.1) := fun p hp => by
    rw [hK] at hp
    exact mul_pos hd (by linarith [hp.1.2])
  have hmap : ContinuousOn (fun p : ℝ × ℝ => (d * (t - p.1), x - p.2)) K :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => (d * (t - p.1), x - p.2)).continuousOn
  have hmapsto : MapsTo (fun p : ℝ × ℝ => (d * (t - p.1), x - p.2)) K (Ioi 0 ×ˢ univ) :=
    fun p hp => ⟨hKpos p hp, mem_univ _⟩
  have hF'c : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) K := by
    rw [hF']
    have h1 : ContinuousOn (fun p : ℝ × ℝ => heatKernelXX (d * (t - p.1)) (x - p.2)) K :=
      ContinuousOn.comp (g := fun q : ℝ × ℝ => heatKernelXX q.1 q.2)
        (f := fun p : ℝ × ℝ => (d * (t - p.1), x - p.2))
        heatKernelXX_jointly_continuous hmap hmapsto
    have h2 : ContinuousOn (fun p : ℝ × ℝ => heatKernel (d * (t - p.1)) (x - p.2)) K :=
      ContinuousOn.comp (g := fun q : ℝ × ℝ => heatKernel q.1 q.2)
        (f := fun p : ℝ × ℝ => (d * (t - p.1), x - p.2))
        heatKernel_jointly_continuous hmap hmapsto
    have hχ : Continuous (fun p : ℝ × ℝ => cutoffR R p.2) :=
      ((cutoffR_contDiff R 0).continuous).comp continuous_snd
    have hu : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) K :=
      H.cont.mono fun p hp => ⟨Ioo_subset_Icc_self (hKsub1 p hp), mem_univ _⟩
    have hut : ContinuousOn (fun p : ℝ × ℝ => dTime u p.1 p.2) K :=
      H.contTime.mono fun p hp => ⟨hKsub1 p hp, mem_univ _⟩
    exact ((continuousOn_const.mul h1).neg.mul (hχ.continuousOn.mul hu)).add
      (h2.mul (hχ.continuousOn.mul hut))
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hF'c
  set C' := max C 0 with hC'
  set bound : ℝ → ℝ := fun y => C' * cutoffR (2 * R) y with hbound
  have hbound_int : Integrable bound :=
    (((cutoffR_contDiff (2 * R) 0).continuous).integrable_of_hasCompactSupport
      (cutoffR_hasCompactSupport (by positivity))).const_mul C'
  have hR2 : 0 < 2 * R := by positivity
  -- vanishing of the integrand outside `[-2R, 2R]`
  have hvan : ∀ r y, 2 * R < |y| → F' r y = 0 := by
    intro r y hy
    have : cutoffR R y = 0 := cutoffR_eq_zero hR hy.le
    rw [hF']
    simp only [this, zero_mul, mul_zero, add_zero]
  have hbnd : ∀ y, ∀ r ∈ Ioo a b, ‖F' r y‖ ≤ bound y := by
    intro y r hr
    by_cases hy : |y| ≤ 2 * R
    · have h1 := hC (r, y) (by rw [hK]; exact ⟨Ioo_subset_Icc_self hr, abs_le.mp hy⟩)
      have h2 : cutoffR (2 * R) y = 1 := cutoffR_eq_one hR2 hy
      simp only [hbound, h2, mul_one]
      exact le_trans h1 (le_max_left _ _)
    · rw [hvan r y (lt_of_not_ge hy), norm_zero]
      exact mul_nonneg (le_max_right _ _) (cutoffR_nonneg _ _)
  -- differentiability of the integrand in `r`
  have hdiff : ∀ y, ∀ r ∈ Ioo a b, HasDerivAt (fun r => F r y) (F' r y) r := by
    intro y r hr
    have hrt : r < t := lt_trans hr.2 hbt
    have hr1 : r ∈ Ioo 0 t₁ := ⟨lt_trans ha0 hr.1, lt_of_lt_of_le hrt ht⟩
    have h1 := heatKernel_time_hasDerivAt hd hrt (x - y)
    have h2 : HasDerivAt (fun r => u r y) (dTime u r y) r := (H.diffTime r hr1 y).hasDerivAt
    rw [hF, hF']
    exact h1.mul (h2.const_mul (cutoffR R y))
  -- measurability
  have hcontF : ∀ r ∈ Icc 0 t₁, r < t → Continuous (F r) := by
    intro r hr hrt
    rw [hF]
    exact ((heatKernel_continuous).comp (continuous_const.sub continuous_id)).mul
      (((cutoffR_contDiff R 0).continuous).mul (DuhamelHyp.slice H.cont hr))
  have hmeas : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable (F r) volume := by
    filter_upwards [Ioo_mem_nhds has hsb] with r hr
    exact (hcontF r ⟨(lt_trans ha0 hr.1).le, le_trans (lt_trans hr.2 hbt).le ht⟩
      (lt_trans hr.2 hbt)).aestronglyMeasurable
  have hint : Integrable (F s) := by
    refine integrable_of_continuous_of_vanish (L := 2 * R)
      (hcontF s ⟨hs.1.le, le_trans hs.2.le ht⟩ hs.2) fun y hy => ?_
    have : cutoffR R y = 0 := cutoffR_eq_zero hR hy.le
    rw [hF]
    simp only [this, zero_mul, mul_zero]
  have hF'meas : AEStronglyMeasurable (F' s) volume := by
    have hs1 : s ∈ Ioo 0 t₁ := ⟨hs.1, lt_of_lt_of_le hs.2 ht⟩
    have hc : Continuous (F' s) := by
      rw [hF']
      have hχ := (cutoffR_contDiff R 0).continuous
      have hk1 : Continuous fun y => heatKernelXX (d * (t - s)) (x - y) :=
        heatKernelXX_continuous.comp (continuous_const.sub continuous_id)
      have hk2 : Continuous fun y => heatKernel (d * (t - s)) (x - y) :=
        heatKernel_continuous.comp (continuous_const.sub continuous_id)
      exact ((continuous_const.mul hk1).neg.mul (hχ.mul (DuhamelHyp.slice H.cont
        (Ioo_subset_Icc_self hs1)))).add (hk2.mul (hχ.mul (DuhamelHyp.slice H.contTime hs1)))
    exact hc.aestronglyMeasurable
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F) (F' := F')
    (x₀ := s) (bound := bound) (Ioo_mem_nhds has hsb) hmeas hint hF'meas
    (Eventually.of_forall fun y r hr => hbnd y r hr) hbound_int
    (Eventually.of_forall fun y r hr => hdiff y r hr)
  exact key.2

/-- Continuity of the cutoff's derivatives. -/
lemma cutoffR_continuous_deriv (R : ℝ) : Continuous (deriv (cutoffR R)) :=
  (cutoffR_contDiff R 2).continuous_deriv (by norm_num)

lemma cutoffR_continuous_deriv2 (R : ℝ) : Continuous (deriv (deriv (cutoffR R))) := by
  have h : ContDiff ℝ 2 (deriv (cutoffR R)) := (cutoffR_contDiff R 3).deriv'
  exact h.continuous_deriv (by norm_num)

lemma cutoffR_hasDerivAt' (R y : ℝ) : HasDerivAt (cutoffR R) (deriv (cutoffR R) y) y :=
  ((cutoffR_contDiff R 1).differentiable one_ne_zero y).hasDerivAt

lemma cutoffR_hasDerivAt'' (R y : ℝ) :
    HasDerivAt (deriv (cutoffR R)) (deriv (deriv (cutoffR R)) y) y :=
  ((cutoffR_contDiff R 2).differentiable_deriv_two y).hasDerivAt

/-- Vanishing of the cutoff and its derivatives for `|y| > 2R`. -/
lemma cutoffR_all_zero {R y : ℝ} (hR : 0 < R) (hy : 2 * R < |y|) :
    cutoffR R y = 0 ∧ deriv (cutoffR R) y = 0 ∧ deriv (deriv (cutoffR R)) y = 0 :=
  ⟨cutoffR_eq_zero hR hy.le, (cutoffR_deriv_eq_zero hR hy).1, (cutoffR_deriv_eq_zero hR hy).2⟩

/-- **Step 2: the derivative after the equation and two integrations by parts.** -/
theorem locPair_deriv_eq (H : DuhamelHyp d t₁ M Mf u f) {t x R s : ℝ} (hR : 0 < R)
    (ht : t ≤ t₁) (hs : s ∈ Ioo 0 t) :
    (∫ y, (-(d * heatKernelXX (d * (t - s)) (x - y))) * (cutoffR R y * u s y) +
        heatKernel (d * (t - s)) (x - y) * (cutoffR R y * dTime u s y)) =
      locPairDeriv d t x R u f s := by
  have hd := H.pos_d
  have hs1 : s ∈ Ioo 0 t₁ := ⟨hs.1, lt_of_lt_of_le hs.2 ht⟩
  set T := d * (t - s) with hTdef
  have hT : 0 < T := mul_pos hd (by linarith [hs.2])
  -- notation for the pieces
  set χ := cutoffR R with hχ
  have hχc : Continuous χ := (cutoffR_contDiff R 0).continuous
  have hχ'c := cutoffR_continuous_deriv R
  have hχ''c := cutoffR_continuous_deriv2 R
  have hKc : Continuous fun y => heatKernel T (x - y) :=
    heatKernel_continuous.comp (continuous_const.sub continuous_id)
  have hKYc : Continuous fun y => heatKernelY T (x - y) :=
    heatKernelY_continuous.comp (continuous_const.sub continuous_id)
  have hKXXc : Continuous fun y => heatKernelXX T (x - y) :=
    heatKernelXX_continuous.comp (continuous_const.sub continuous_id)
  have huc : Continuous (u s) := DuhamelHyp.slice H.cont (Ioo_subset_Icc_self hs1)
  have hfc : Continuous (f s) := DuhamelHyp.slice H.fcont hs1
  have hu2 := H.space s hs1
  have hw'c : Continuous (deriv (u s)) := hu2.continuous_deriv (by norm_num)
  have hw''c : Continuous (deriv (deriv (u s))) := by
    have h : ContDiff ℝ 1 (deriv (u s)) := hu2.deriv'
    exact h.continuous_deriv le_rfl
  -- the test function and its derivatives
  have hφ : ∀ y, HasDerivAt (fun y => heatKernel T (x - y) * χ y)
      (heatKernelY T (x - y) * χ y + heatKernel T (x - y) * deriv χ y) y := fun y =>
    (heatKernel_sub_hasDerivAt hT x y).mul (cutoffR_hasDerivAt' R y)
  have hφ' : ∀ y, HasDerivAt (fun y => heatKernelY T (x - y) * χ y + heatKernel T (x - y) * deriv χ y)
      (heatKernelXX T (x - y) * χ y + 2 * heatKernelY T (x - y) * deriv χ y +
        heatKernel T (x - y) * deriv (deriv χ) y) y := by
    intro y
    have h := ((heatKernelY_sub_hasDerivAt hT x y).mul (cutoffR_hasDerivAt' R y)).add
      ((heatKernel_sub_hasDerivAt hT x y).mul (cutoffR_hasDerivAt'' R y))
    convert h using 1
    ring
  have hφ''c : Continuous fun y => heatKernelXX T (x - y) * χ y +
      2 * heatKernelY T (x - y) * deriv χ y + heatKernel T (x - y) * deriv (deriv χ) y :=
    ((hKXXc.mul hχc).add ((continuous_const.mul hKYc).mul hχ'c)).add (hKc.mul hχ''c)
  have hw : ∀ y, HasDerivAt (u s) (deriv (u s) y) y := fun y =>
    ((hu2.differentiable two_ne_zero) y).hasDerivAt
  have hw' : ∀ y, HasDerivAt (deriv (u s)) (deriv (deriv (u s)) y) y := fun y =>
    (hu2.differentiable_deriv_two y).hasDerivAt
  have hsupp : ∀ y, 3 * R ≤ |y| → heatKernel T (x - y) * χ y = 0 ∧
      (heatKernelY T (x - y) * χ y + heatKernel T (x - y) * deriv χ y) = 0 ∧
      (heatKernelXX T (x - y) * χ y + 2 * heatKernelY T (x - y) * deriv χ y +
        heatKernel T (x - y) * deriv (deriv χ) y) = 0 := by
    intro y hy
    obtain ⟨h0, h1, h2⟩ := cutoffR_all_zero hR (by linarith : 2 * R < |y|)
    rw [hχ, h0, h1, h2]
    simp
  have hibp := integral_mul_deriv2_eq hφ hφ' hφ''c hw hw' hw''c hsupp
  -- integrability: every integrand is continuous and vanishes for `|y| > 2R`
  have hvan : ∀ (g : ℝ → ℝ), Continuous g → (∀ y, χ y = 0 → deriv χ y = 0 →
      deriv (deriv χ) y = 0 → g y = 0) → Integrable g := by
    intro g hg hz
    refine integrable_of_continuous_of_vanish (L := 2 * R) hg fun y hy => ?_
    obtain ⟨h0, h1, h2⟩ := cutoffR_all_zero hR hy
    exact hz y h0 h1 h2
  have I1 : Integrable fun y => heatKernel T (x - y) * (χ y * f s y) :=
    hvan _ (hKc.mul (hχc.mul hfc)) fun y h0 _ _ => by rw [h0]; ring
  have I2 : Integrable fun y => heatKernel T (x - y) * χ y * deriv (deriv (u s)) y :=
    hvan _ ((hKc.mul hχc).mul hw''c) fun y h0 _ _ => by rw [h0]; ring
  have I3 : Integrable fun y => heatKernelXX T (x - y) * χ y * u s y :=
    hvan _ ((hKXXc.mul hχc).mul huc) fun y h0 _ _ => by rw [h0]; ring
  have I4 : Integrable fun y => (heatKernelXX T (x - y) * χ y +
      2 * heatKernelY T (x - y) * deriv χ y + heatKernel T (x - y) * deriv (deriv χ) y) * u s y :=
    hvan _ (hφ''c.mul huc) fun y h0 h1 h2 => by rw [h0, h1, h2]; ring
  -- pointwise form of the integrand
  have hpt : (fun y => (-(d * heatKernelXX T (x - y))) * (χ y * u s y) +
      heatKernel T (x - y) * (χ y * dTime u s y)) = fun y =>
      heatKernel T (x - y) * (χ y * f s y) +
        (d * (heatKernel T (x - y) * χ y * deriv (deriv (u s)) y) -
          d * (heatKernelXX T (x - y) * χ y * u s y)) := by
    funext y
    rw [H.pde s hs1 y]
    unfold dSpace2
    ring
  have I2' : Integrable fun y => d * (heatKernel T (x - y) * χ y * deriv (deriv (u s)) y) :=
    I2.const_mul d
  have I3' : Integrable fun y => d * (heatKernelXX T (x - y) * χ y * u s y) := I3.const_mul d
  have I23 : Integrable fun y => d * (heatKernel T (x - y) * χ y * deriv (deriv (u s)) y) -
      d * (heatKernelXX T (x - y) * χ y * u s y) := I2'.sub I3'
  rw [hpt, integral_add I1 I23, integral_sub I2' I3', integral_const_mul, integral_const_mul]
  -- the integration by parts
  have hibp' : ∫ y, heatKernel T (x - y) * χ y * deriv (deriv (u s)) y =
      ∫ y, (heatKernelXX T (x - y) * χ y + 2 * heatKernelY T (x - y) * deriv χ y +
        heatKernel T (x - y) * deriv (deriv χ) y) * u s y := hibp
  rw [hibp']
  unfold locPairDeriv
  rw [← hTdef, ← hχ]
  congr 1
  have I4' : Integrable fun y => (heatKernelXX T (x - y) * χ y +
      2 * heatKernelY T (x - y) * deriv χ y + heatKernel T (x - y) * deriv (deriv χ) y) * u s y :=
    I4
  rw [← mul_sub, ← integral_sub I4' I3]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  ring

/-- The kernel is bounded by `(4πσ)^{-1/2}` for times `≥ σ`. -/
lemma heatKernel_le_inv_sqrt {σ T : ℝ} (hσ : 0 < σ) (h : σ ≤ T) (z : ℝ) :
    heatKernel T z ≤ (√(4 * π * σ))⁻¹ := by
  have h1 := heatKernel_le_of_mem hσ h le_rfl z
  have h2 : Real.exp (-(1 / (4 * T)) * z ^ 2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ 1 / (4 * T) := by
      have := lt_of_lt_of_le hσ h
      positivity
    nlinarith [sq_nonneg z]
  calc heatKernel T z ≤ (√(4 * π * σ))⁻¹ * Real.exp (-(1 / (4 * T)) * z ^ 2) := h1
    _ ≤ (√(4 * π * σ))⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (√(4 * π * σ))⁻¹ := mul_one _

/-- **Step 3: the bound on `Ψ_R`.** -/
theorem locPairDeriv_bound (H : DuhamelHyp d t₁ M Mf u f) {t x R s C₁ C₂ : ℝ} (hR : 0 < R)
    (hC : ∀ y, |deriv (cutoffR R) y| ≤ C₁ / R ∧ |deriv (deriv (cutoffR R)) y| ≤ C₂ / R ^ 2)
    (ht : t ≤ t₁) (hs : s ∈ Ioo 0 t) :
    |locPairDeriv d t x R u f s| ≤
      Mf + d * (M * (2 * (C₁ / R) * (1 / √(π * (d * (t - s)))) + C₂ / R ^ 2)) := by
  have hd := H.pos_d
  have hs1 : s ∈ Ioo 0 t₁ := ⟨hs.1, lt_of_lt_of_le hs.2 ht⟩
  set T := d * (t - s) with hTdef
  have hT : 0 < T := mul_pos hd (by linarith [hs.2])
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (H.bdd s (Ioo_subset_Icc_self hs1) 0)
  have hC1 : 0 ≤ C₁ / R := le_trans (abs_nonneg _) (hC 0).1
  have hC2 : 0 ≤ C₂ / R ^ 2 := le_trans (abs_nonneg _) (hC 0).2
  -- first term
  have hA : |∫ y, heatKernel T (x - y) * (cutoffR R y * f s y)| ≤ Mf := by
    refine abs_heatConv_le hT ?_ (fun y => ?_) x
    · exact (((cutoffR_contDiff R 0).continuous).mul
        (DuhamelHyp.slice H.fcont hs1)).aestronglyMeasurable
    · rw [abs_mul, abs_of_nonneg (cutoffR_nonneg _ _)]
      have h1 := H.fbdd s hs1 y
      have h2 := cutoffR_le_one R y
      have h3 := cutoffR_nonneg R y
      nlinarith [abs_nonneg (f s y)]
  -- second term
  set g : ℝ → ℝ := fun y => M * (2 * (C₁ / R) * |heatKernelY T (x - y)| +
    C₂ / R ^ 2 * heatKernel T (x - y)) with hg
  have hgint : Integrable g :=
    (((integrable_abs_heatKernelY hT x).const_mul (2 * (C₁ / R))).add
      ((integrable_heatKernel_sub hT x).const_mul (C₂ / R ^ 2))).const_mul M
  have hgval : ∫ y, g y = M * (2 * (C₁ / R) * (1 / √(π * T)) + C₂ / R ^ 2) := by
    rw [hg, integral_const_mul, integral_add ((integrable_abs_heatKernelY hT x).const_mul _)
      ((integrable_heatKernel_sub hT x).const_mul _), integral_const_mul, integral_const_mul,
      integral_abs_heatKernelY hT x, integral_heatKernel_sub hT x, mul_one]
  have hB : |∫ y, (2 * heatKernelY T (x - y) * deriv (cutoffR R) y +
      heatKernel T (x - y) * deriv (deriv (cutoffR R)) y) * u s y| ≤
      M * (2 * (C₁ / R) * (1 / √(π * T)) + C₂ / R ^ 2) := by
    rw [← hgval, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hgint (Eventually.of_forall fun y => ?_)
    have hu := H.bdd s (Ioo_subset_Icc_self hs1) y
    have hK := heatKernel_nonneg T (x - y)
    obtain ⟨hc1, hc2⟩ := hC y
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |2 * heatKernelY T (x - y) * deriv (cutoffR R) y +
        heatKernel T (x - y) * deriv (deriv (cutoffR R)) y| ≤
        2 * (C₁ / R) * |heatKernelY T (x - y)| + C₂ / R ^ 2 * heatKernel T (x - y) := by
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_two]
        have := abs_nonneg (heatKernelY T (x - y))
        nlinarith
      · rw [abs_mul, abs_of_nonneg hK]
        nlinarith
    simp only [hg]
    have h2 : 0 ≤ 2 * (C₁ / R) * |heatKernelY T (x - y)| + C₂ / R ^ 2 * heatKernel T (x - y) := by
      positivity
    calc |2 * heatKernelY T (x - y) * deriv (cutoffR R) y +
          heatKernel T (x - y) * deriv (deriv (cutoffR R)) y| * |u s y|
        ≤ (2 * (C₁ / R) * |heatKernelY T (x - y)| + C₂ / R ^ 2 * heatKernel T (x - y)) * M :=
          mul_le_mul h1 hu (abs_nonneg _) h2
      _ = M * (2 * (C₁ / R) * |heatKernelY T (x - y)| + C₂ / R ^ 2 * heatKernel T (x - y)) := by
          ring
  unfold locPairDeriv
  rw [← hTdef]
  calc |(∫ y, heatKernel T (x - y) * (cutoffR R y * f s y)) +
        d * ∫ y, (2 * heatKernelY T (x - y) * deriv (cutoffR R) y +
          heatKernel T (x - y) * deriv (deriv (cutoffR R)) y) * u s y|
      ≤ |∫ y, heatKernel T (x - y) * (cutoffR R y * f s y)| +
        |d * ∫ y, (2 * heatKernelY T (x - y) * deriv (cutoffR R) y +
          heatKernel T (x - y) * deriv (deriv (cutoffR R)) y) * u s y| := abs_add_le _ _
    _ ≤ Mf + d * (M * (2 * (C₁ / R) * (1 / √(π * T)) + C₂ / R ^ 2)) := by
        rw [abs_mul, abs_of_pos hd]
        exact add_le_add hA (mul_le_mul_of_nonneg_left hB hd.le)

/-- Steps 1 and 2 combined: `Φ_R' = Ψ_R` on `(0, t)`. -/
theorem locPair_hasDerivAt (H : DuhamelHyp d t₁ M Mf u f) {t x R s : ℝ} (hR : 0 < R)
    (ht : t ≤ t₁) (hs : s ∈ Ioo 0 t) :
    HasDerivAt (locPair d t x R u) (locPairDeriv d t x R u f s) s := by
  rw [← locPair_deriv_eq H hR ht hs]
  exact locPair_hasDerivAt_raw H hR ht hs

/-- The second part of `Ψ_R`, carrying the cutoff derivatives. -/
theorem locPairDeriv_split (d t x R : ℝ) (u f : ℝ → ℝ → ℝ) (s : ℝ) :
    locPairDeriv d t x R u f s = (∫ y, heatKernel (d * (t - s)) (x - y) * (cutoffR R y * f s y)) +
      d * ∫ y, (2 * heatKernelY (d * (t - s)) (x - y) * deriv (cutoffR R) y +
        heatKernel (d * (t - s)) (x - y) * deriv (deriv (cutoffR R)) y) * u s y := rfl

/-- The cutoff-error term is `O(1/R)`. -/
theorem cutoff_error_bound (H : DuhamelHyp d t₁ M Mf u f) {t x R s C₁ C₂ : ℝ} (hR : 0 < R)
    (hC : ∀ y, |deriv (cutoffR R) y| ≤ C₁ / R ∧ |deriv (deriv (cutoffR R)) y| ≤ C₂ / R ^ 2)
    (ht : t ≤ t₁) (hs : s ∈ Ioo 0 t) :
    |∫ y, (2 * heatKernelY (d * (t - s)) (x - y) * deriv (cutoffR R) y +
        heatKernel (d * (t - s)) (x - y) * deriv (deriv (cutoffR R)) y) * u s y| ≤
      M * (2 * (C₁ / R) * (1 / √(π * (d * (t - s)))) + C₂ / R ^ 2) := by
  have hd := H.pos_d
  have hs1 : s ∈ Ioo 0 t₁ := ⟨hs.1, lt_of_lt_of_le hs.2 ht⟩
  set T := d * (t - s) with hTdef
  have hT : 0 < T := mul_pos hd (by linarith [hs.2])
  have hC1 : 0 ≤ C₁ / R := le_trans (abs_nonneg _) (hC 0).1
  have hC2 : 0 ≤ C₂ / R ^ 2 := le_trans (abs_nonneg _) (hC 0).2
  set g : ℝ → ℝ := fun y => M * (2 * (C₁ / R) * |heatKernelY T (x - y)| +
    C₂ / R ^ 2 * heatKernel T (x - y)) with hg
  have hgint : Integrable g :=
    (((integrable_abs_heatKernelY hT x).const_mul (2 * (C₁ / R))).add
      ((integrable_heatKernel_sub hT x).const_mul (C₂ / R ^ 2))).const_mul M
  have hgval : ∫ y, g y = M * (2 * (C₁ / R) * (1 / √(π * T)) + C₂ / R ^ 2) := by
    rw [hg, integral_const_mul, integral_add ((integrable_abs_heatKernelY hT x).const_mul _)
      ((integrable_heatKernel_sub hT x).const_mul _), integral_const_mul, integral_const_mul,
      integral_abs_heatKernelY hT x, integral_heatKernel_sub hT x, mul_one]
  rw [← hgval, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hgint (Eventually.of_forall fun y => ?_)
  have hu := H.bdd s (Ioo_subset_Icc_self hs1) y
  have hK := heatKernel_nonneg T (x - y)
  obtain ⟨hc1, hc2⟩ := hC y
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |2 * heatKernelY T (x - y) * deriv (cutoffR R) y +
      heatKernel T (x - y) * deriv (deriv (cutoffR R)) y| ≤
      2 * (C₁ / R) * |heatKernelY T (x - y)| + C₂ / R ^ 2 * heatKernel T (x - y) := by
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_two]
      have := abs_nonneg (heatKernelY T (x - y))
      nlinarith
    · rw [abs_mul, abs_of_nonneg hK]
      nlinarith
  simp only [hg]
  have h2 : 0 ≤ 2 * (C₁ / R) * |heatKernelY T (x - y)| + C₂ / R ^ 2 * heatKernel T (x - y) := by
    positivity
  calc |2 * heatKernelY T (x - y) * deriv (cutoffR R) y +
        heatKernel T (x - y) * deriv (deriv (cutoffR R)) y| * |u s y|
      ≤ (2 * (C₁ / R) * |heatKernelY T (x - y)| + C₂ / R ^ 2 * heatKernel T (x - y)) * M :=
        mul_le_mul h1 hu (abs_nonneg _) h2
    _ = M * (2 * (C₁ / R) * |heatKernelY T (x - y)| + C₂ / R ^ 2 * heatKernel T (x - y)) := by
        ring

/-- **Step 4: continuity of `Φ_R` on `[0, t - δ]`.** -/
theorem locPair_continuousOn (H : DuhamelHyp d t₁ M Mf u f) {t x R δ : ℝ} (hR : 0 < R)
    (ht : t ≤ t₁) (hδ : 0 < δ) (hδt : δ ≤ t) :
    ContinuousOn (locPair d t x R u) (Icc 0 (t - δ)) := by
  have hd := H.pos_d
  have hsub : ∀ r ∈ Icc 0 (t - δ), r ∈ Icc 0 t₁ := fun r hr => ⟨hr.1, by linarith [hr.2]⟩
  have hpos : ∀ r ∈ Icc 0 (t - δ), d * δ ≤ d * (t - r) := fun r hr =>
    mul_le_mul_of_nonneg_left (by linarith [hr.2]) hd.le
  have hdδ : 0 < d * δ := mul_pos hd hδ
  unfold locPair
  refine continuousOn_of_dominated
    (bound := fun y => (√(4 * π * (d * δ)))⁻¹ * (M * cutoffR R y)) ?_ ?_ ?_ ?_
  · intro r hr
    exact ((heatKernel_continuous.comp (continuous_const.sub continuous_id)).mul
      (((cutoffR_contDiff R 0).continuous).mul
        (DuhamelHyp.slice H.cont (hsub r hr)))).aestronglyMeasurable
  · intro r hr
    refine Eventually.of_forall fun y => ?_
    have hK := heatKernel_le_inv_sqrt hdδ (hpos r hr) (x - y)
    have hK0 := heatKernel_nonneg (d * (t - r)) (x - y)
    have hu := H.bdd r (hsub r hr) y
    have hχ0 := cutoffR_nonneg R y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0, abs_mul, abs_of_nonneg hχ0]
    have h1 : cutoffR R y * |u r y| ≤ M * cutoffR R y := by nlinarith
    exact mul_le_mul hK h1 (by positivity) (by positivity)
  · exact ((((cutoffR_contDiff R 0).continuous).integrable_of_hasCompactSupport
      (cutoffR_hasCompactSupport hR)).const_mul M).const_mul _
  · refine Eventually.of_forall fun y => ?_
    have h1 : ContinuousOn (fun r => heatKernel (d * (t - r)) (x - y)) (Icc 0 (t - δ)) := by
      refine (heatKernel_continuous_time (z := x - y)).comp
        (by fun_prop : Continuous fun r : ℝ => d * (t - r)).continuousOn fun r hr => ?_
      exact lt_of_lt_of_le hdδ (hpos r hr)
    have h2 : ContinuousOn (fun r => u r y) (Icc 0 (t - δ)) :=
      (DuhamelHyp.timeSlice H.cont y).mono hsub
    exact h1.mul (continuousOn_const.mul h2)

/-- **Step 5: the localized identity** `Φ_R(t - δ) - Φ_R(0) = ∫_0^{t-δ} Φ_R'`. -/
theorem locPair_identity (H : DuhamelHyp d t₁ M Mf u f) {t x R δ : ℝ} (hR : 0 < R)
    (ht : t ≤ t₁) (hδ : 0 < δ) (hδt : δ < t) :
    locPair d t x R u (t - δ) - locPair d t x R u 0 =
      ∫ s in (0 : ℝ)..(t - δ), deriv (locPair d t x R u) s := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hC⟩ := cutoffR_deriv_bounds
  have hd := H.pos_d
  have hab : (0 : ℝ) ≤ t - δ := by linarith
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (locPair_continuousOn H hR ht hδ hδt.le) (fun s hs => ?_) ?_).symm
  · have hs' : s ∈ Ioo 0 t := ⟨hs.1, by linarith [hs.2]⟩
    exact (locPair_hasDerivAt H hR ht hs').differentiableAt.hasDerivAt
  · refine intervalIntegrable_deriv_of_bdd hab (C := Mf + d * (M * (2 * (C₁ / R) *
      (1 / √(π * (d * δ))) + C₂ / R ^ 2))) fun s hs => ?_
    have hs' : s ∈ Ioo 0 t := ⟨hs.1, by linarith [hs.2]⟩
    rw [(locPair_hasDerivAt H hR ht hs').deriv]
    refine le_trans (locPairDeriv_bound H hR (hC R hR) ht hs') ?_
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (H.bdd 0 ⟨le_rfl, by linarith⟩ 0)
    have hsq : 1 / √(π * (d * (t - s))) ≤ 1 / √(π * (d * δ)) := by
      apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
      apply Real.sqrt_le_sqrt
      have : δ ≤ t - s := by linarith [hs.2]
      have : d * δ ≤ d * (t - s) := mul_le_mul_of_nonneg_left this hd.le
      nlinarith [Real.pi_pos]
    have hC1 : 0 ≤ C₁ / R := div_nonneg hC₁ hR.le
    have h1 : 2 * (C₁ / R) * (1 / √(π * (d * (t - s)))) ≤
        2 * (C₁ / R) * (1 / √(π * (d * δ))) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have h2 : M * (2 * (C₁ / R) * (1 / √(π * (d * (t - s)))) + C₂ / R ^ 2) ≤
        M * (2 * (C₁ / R) * (1 / √(π * (d * δ))) + C₂ / R ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hM0
    have h3 := mul_le_mul_of_nonneg_left h2 hd.le
    linarith

/-- `C/(n + 1) → 0`. -/
lemma tendsto_const_div_succ (C : ℝ) :
    Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) C).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun n => ?_
  simp [Function.comp_apply]

/-- `C/(n + 1)² → 0`. -/
lemma tendsto_const_div_succ_sq (C : ℝ) :
    Tendsto (fun n : ℕ => C / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
  have h := (tendsto_const_div_succ C).mul (tendsto_const_div_succ 1)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  field_simp

/-- **Removing the cutoff at a fixed time**: `Φ_{n+1}(r) → ∫G(d(t - r), x - y) u(r, y) dy`. -/
theorem locPair_tendsto (H : DuhamelHyp d t₁ M Mf u f) {t x r : ℝ} (hr : r ∈ Icc 0 t₁)
    (hrt : r < t) :
    Tendsto (fun n : ℕ => locPair d t x ((n : ℝ) + 1) u r) atTop
      (𝓝 (∫ y, heatKernel (d * (t - r)) (x - y) * u r y)) := by
  have hd := H.pos_d
  have hT : 0 < d * (t - r) := mul_pos hd (by linarith)
  unfold locPair
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => M * heatKernel (d * (t - r)) (x - y)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    exact ((heatKernel_continuous.comp (continuous_const.sub continuous_id)).mul
      (((cutoffR_contDiff _ 0).continuous).mul
        (DuhamelHyp.slice H.cont hr))).aestronglyMeasurable
  · refine Eventually.of_forall fun n => Eventually.of_forall fun y => ?_
    have hK := heatKernel_nonneg (d * (t - r)) (x - y)
    have hu := H.bdd r hr y
    have h1 := cutoffR_nonneg ((n : ℝ) + 1) y
    have h2 := cutoffR_le_one ((n : ℝ) + 1) y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK, abs_mul, abs_of_nonneg h1]
    have : cutoffR ((n : ℝ) + 1) y * |u r y| ≤ M := by
      nlinarith [abs_nonneg (u r y)]
    nlinarith
  · exact (integrable_heatKernel_sub hT x).const_mul M
  · refine Eventually.of_forall fun y => ?_
    have h := ((tendsto_cutoffR y).mul_const (u r y)).const_mul (heatKernel (d * (t - r)) (x - y))
    simpa using h

/-- The cutoff source term converges: `∫G χ_{n+1} f → ∫G f`. -/
theorem cutoffSource_tendsto (H : DuhamelHyp d t₁ M Mf u f) {t x s : ℝ} (hs : s ∈ Ioo 0 t₁)
    (hst : s < t) :
    Tendsto (fun n : ℕ => ∫ y, heatKernel (d * (t - s)) (x - y) *
      (cutoffR ((n : ℝ) + 1) y * f s y)) atTop
      (𝓝 (∫ y, heatKernel (d * (t - s)) (x - y) * f s y)) := by
  have hd := H.pos_d
  have hT : 0 < d * (t - s) := mul_pos hd (by linarith)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => Mf * heatKernel (d * (t - s)) (x - y)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    exact ((heatKernel_continuous.comp (continuous_const.sub continuous_id)).mul
      (((cutoffR_contDiff _ 0).continuous).mul
        (DuhamelHyp.slice H.fcont hs))).aestronglyMeasurable
  · refine Eventually.of_forall fun n => Eventually.of_forall fun y => ?_
    have hK := heatKernel_nonneg (d * (t - s)) (x - y)
    have hf := H.fbdd s hs y
    have h1 := cutoffR_nonneg ((n : ℝ) + 1) y
    have h2 := cutoffR_le_one ((n : ℝ) + 1) y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK, abs_mul, abs_of_nonneg h1]
    have : cutoffR ((n : ℝ) + 1) y * |f s y| ≤ Mf := by
      nlinarith [abs_nonneg (f s y)]
    nlinarith
  · exact (integrable_heatKernel_sub hT x).const_mul Mf
  · refine Eventually.of_forall fun y => ?_
    have h := ((tendsto_cutoffR y).mul_const (f s y)).const_mul (heatKernel (d * (t - s)) (x - y))
    simpa using h

/-- **Removing the cutoff in the derivative**: `Ψ_{n+1}(s) → ∫G(d(t - s), x - y) f(s, y) dy`. -/
theorem locPairDeriv_tendsto (H : DuhamelHyp d t₁ M Mf u f) {t x s : ℝ} (ht : t ≤ t₁)
    (hs : s ∈ Ioo 0 t) :
    Tendsto (fun n : ℕ => locPairDeriv d t x ((n : ℝ) + 1) u f s) atTop
      (𝓝 (∫ y, heatKernel (d * (t - s)) (x - y) * f s y)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hC⟩ := cutoffR_deriv_bounds
  have hd := H.pos_d
  have hs1 : s ∈ Ioo 0 t₁ := ⟨hs.1, lt_of_lt_of_le hs.2 ht⟩
  have hA := cutoffSource_tendsto (x := x) H hs1 hs.2
  have hB : Tendsto (fun n : ℕ => d * ∫ y, (2 * heatKernelY (d * (t - s)) (x - y) *
      deriv (cutoffR ((n : ℝ) + 1)) y + heatKernel (d * (t - s)) (x - y) *
        deriv (deriv (cutoffR ((n : ℝ) + 1))) y) * u s y) atTop (𝓝 0) := by
    set c := 1 / √(π * (d * (t - s))) with hc
    have hlim : Tendsto (fun n : ℕ => d * (M * (2 * (C₁ / ((n : ℝ) + 1)) * c +
        C₂ / ((n : ℝ) + 1) ^ 2))) atTop (𝓝 0) := by
      have h := ((((tendsto_const_div_succ C₁).const_mul 2).mul_const c).add
        (tendsto_const_div_succ_sq C₂)).const_mul M |>.const_mul d
      simpa using h
    refine squeeze_zero_norm (fun n => ?_) hlim
    have hb := cutoff_error_bound (x := x) H (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      (hC _ (by positivity)) ht hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left hb hd.le
  have h := hA.add hB
  rw [add_zero] at h
  exact h

/-- Continuity and boundedness of the Duhamel integrand `s ↦ ∫G(d(t - s), x - y) f(s, y) dy`. -/
theorem source_continuousOn (H : DuhamelHyp d t₁ M Mf u f) {t x : ℝ} (ht : t ≤ t₁) :
    ContinuousOn (fun s => ∫ y, heatKernel (d * (t - s)) (x - y) * f s y) (Ioo 0 t) := by
  have hd := H.pos_d
  intro s hs
  set a := s / 2 with ha
  set b := (s + t) / 2 with hb
  have has : a < s := by rw [ha]; linarith [hs.1]
  have hsb : s < b := by rw [hb]; linarith [hs.2]
  have ha0 : 0 < a := by rw [ha]; linarith [hs.1]
  have hbt : b < t := by rw [hb]; linarith [hs.2]
  have hσ : 0 < d * (t - b) := mul_pos hd (by linarith)
  have hsub : ∀ r ∈ Ioo a b, r ∈ Ioo 0 t₁ := fun r hr =>
    ⟨lt_trans ha0 hr.1, lt_of_lt_of_le (lt_trans hr.2 hbt) ht⟩
  have hcont : ContinuousOn (fun s => ∫ y, heatKernel (d * (t - s)) (x - y) * f s y) (Ioo a b) := by
    refine continuousOn_of_dominated (bound := fun y => Mf *
      ((√(4 * π * (d * (t - b))))⁻¹ * Real.exp (-(1 / (4 * (d * t))) * (x - y) ^ 2))) ?_ ?_ ?_ ?_
    · intro r hr
      exact ((heatKernel_continuous.comp (continuous_const.sub continuous_id)).mul
        (DuhamelHyp.slice H.fcont (hsub r hr))).aestronglyMeasurable
    · intro r hr
      refine Eventually.of_forall fun y => ?_
      have h1 : d * (t - b) ≤ d * (t - r) :=
        mul_le_mul_of_nonneg_left (by linarith [hr.2]) hd.le
      have h2 : d * (t - r) ≤ d * t :=
        mul_le_mul_of_nonneg_left (by linarith [lt_trans ha0 hr.1]) hd.le
      have hK := heatKernel_le_of_mem hσ h1 h2 (x - y)
      have hK0 := heatKernel_nonneg (d * (t - r)) (x - y)
      have hf := H.fbdd r (hsub r hr) y
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0]
      have hMf : 0 ≤ Mf := le_trans (abs_nonneg _) hf
      calc heatKernel (d * (t - r)) (x - y) * |f r y|
          ≤ ((√(4 * π * (d * (t - b))))⁻¹ * Real.exp (-(1 / (4 * (d * t))) * (x - y) ^ 2)) * Mf :=
            mul_le_mul hK hf (abs_nonneg _) (by positivity)
        _ = Mf * ((√(4 * π * (d * (t - b))))⁻¹ *
            Real.exp (-(1 / (4 * (d * t))) * (x - y) ^ 2)) := by ring
    · have hdt : 0 < d * t := mul_pos hd (by linarith [hs.1, hs.2])
      have h := ((integrable_exp_neg_mul_sq (b := 1 / (4 * (d * t))) (by positivity)).comp_sub_left
        x).const_mul (√(4 * π * (d * (t - b))))⁻¹
      exact h.const_mul Mf
    · refine Eventually.of_forall fun y => ?_
      have h1 : ContinuousOn (fun r => heatKernel (d * (t - r)) (x - y)) (Ioo a b) := by
        refine (heatKernel_continuous_time (z := x - y)).comp
          (by fun_prop : Continuous fun r : ℝ => d * (t - r)).continuousOn fun r hr => ?_
        show 0 < d * (t - r)
        have hrt : r < t := lt_trans hr.2 hbt
        exact mul_pos hd (sub_pos.mpr hrt)
      exact h1.mul ((DuhamelHyp.timeSlice H.fcont y).mono fun r hr => hsub r hr)
  exact (hcont.continuousAt (Ioo_mem_nhds has hsb)).continuousWithinAt

theorem source_bound (H : DuhamelHyp d t₁ M Mf u f) {t x s : ℝ} (ht : t ≤ t₁) (hs : s ∈ Ioo 0 t) :
    |∫ y, heatKernel (d * (t - s)) (x - y) * f s y| ≤ Mf := by
  have hs1 : s ∈ Ioo 0 t₁ := ⟨hs.1, lt_of_lt_of_le hs.2 ht⟩
  exact abs_heatConv_le (mul_pos H.pos_d (by linarith [hs.2]))
    (DuhamelHyp.slice H.fcont hs1).aestronglyMeasurable (H.fbdd s hs1) x

/-- **Step 6: the identity after removing the cutoff.** For `0 < δ < t ≤ t₁`,
`∫G(dδ, x - y) u(t - δ, y) dy - ∫G(dt, x - y) u(0, y) dy = ∫_0^{t-δ} ∫G(d(t - s), x - y) f(s, y) dy ds`. -/
theorem heat_pair_identity (H : DuhamelHyp d t₁ M Mf u f) {t x δ : ℝ} (ht : t ≤ t₁)
    (hδ : 0 < δ) (hδt : δ < t) :
    (∫ y, heatKernel (d * (t - (t - δ))) (x - y) * u (t - δ) y) -
        (∫ y, heatKernel (d * (t - 0)) (x - y) * u 0 y) =
      ∫ s in (0 : ℝ)..(t - δ), ∫ y, heatKernel (d * (t - s)) (x - y) * f s y := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hC⟩ := cutoffR_deriv_bounds
  have hd := H.pos_d
  have hab : (0 : ℝ) ≤ t - δ := by linarith
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (H.bdd 0 ⟨le_rfl, by linarith⟩ 0)
  have hR : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hid : ∀ n : ℕ, locPair d t x ((n : ℝ) + 1) u (t - δ) - locPair d t x ((n : ℝ) + 1) u 0 =
      ∫ s in (0 : ℝ)..(t - δ), deriv (locPair d t x ((n : ℝ) + 1) u) s := fun n =>
    locPair_identity H (hR n) ht hδ hδt
  have L1 := locPair_tendsto (t := t) (x := x) H (r := t - δ) ⟨hab, by linarith⟩ (by linarith)
  have L2 := locPair_tendsto (t := t) (x := x) H (r := 0) ⟨le_rfl, by linarith⟩ (by linarith)
  set B := Mf + d * (M * (2 * C₁ * (1 / √(π * (d * δ))) + C₂)) with hBdef
  have L3 : Tendsto (fun n : ℕ => ∫ s in (0 : ℝ)..(t - δ),
      deriv (locPair d t x ((n : ℝ) + 1) u) s) atTop
      (𝓝 (∫ s in (0 : ℝ)..(t - δ), ∫ y, heatKernel (d * (t - s)) (x - y) * f s y)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall fun n => (measurable_deriv _).aestronglyMeasurable) ?_
      intervalIntegrable_const ?_
    · refine Eventually.of_forall fun n => Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le hab] at hs
      have hs' : s ∈ Ioo 0 t := ⟨hs.1, by linarith [hs.2]⟩
      rw [Real.norm_eq_abs, (locPair_hasDerivAt H (hR n) ht hs').deriv]
      refine le_trans (locPairDeriv_bound H (hR n) (hC _ (hR n)) ht hs') ?_
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
        have := Nat.cast_nonneg (α := ℝ) n
        linarith
      have h1 : C₁ / ((n : ℝ) + 1) ≤ C₁ := div_le_self hC₁ hn1
      have h2 : C₂ / ((n : ℝ) + 1) ^ 2 ≤ C₂ := div_le_self hC₂ (one_le_pow₀ hn1)
      have hsq : 1 / √(π * (d * (t - s))) ≤ 1 / √(π * (d * δ)) := by
        apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
        apply Real.sqrt_le_sqrt
        have : δ ≤ t - s := by linarith [hs.2]
        have : d * δ ≤ d * (t - s) := mul_le_mul_of_nonneg_left this hd.le
        nlinarith [Real.pi_pos]
      have hc0 : 0 ≤ 1 / √(π * (d * (t - s))) := by positivity
      have hC1' : 0 ≤ C₁ / ((n : ℝ) + 1) := div_nonneg hC₁ (hR n).le
      have h3 : 2 * (C₁ / ((n : ℝ) + 1)) * (1 / √(π * (d * (t - s)))) ≤
          2 * C₁ * (1 / √(π * (d * δ))) := by
        have := mul_le_mul h1 hsq hc0 hC₁
        nlinarith
      have h4 : M * (2 * (C₁ / ((n : ℝ) + 1)) * (1 / √(π * (d * (t - s)))) +
          C₂ / ((n : ℝ) + 1) ^ 2) ≤ M * (2 * C₁ * (1 / √(π * (d * δ))) + C₂) :=
        mul_le_mul_of_nonneg_left (by linarith) hM0
      have h5 := mul_le_mul_of_nonneg_left h4 hd.le
      simp only [hBdef]
      linarith
    · refine Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le hab] at hs
      have hs' : s ∈ Ioo 0 t := ⟨hs.1, by linarith [hs.2]⟩
      refine (locPairDeriv_tendsto (x := x) H ht hs').congr fun n => ?_
      exact ((locPair_hasDerivAt H (hR n) ht hs').deriv).symm
  have L12 := L1.sub L2
  have L := tendsto_nhds_unique (L12.congr hid) L3
  exact L

lemma heatKernel_zero_time (z : ℝ) : heatKernel 0 z = 0 := by
  unfold heatKernel
  simp

/-- The backward approximate identity: `∫G(dδ, x - y) u(t - δ, y) dy → u(t, x)` as `δ ↓ 0`. -/
theorem tendsto_backward_heatConv (H : DuhamelHyp d t₁ M Mf u f) {t : ℝ} (ht0 : 0 < t)
    (ht : t ≤ t₁) (x : ℝ) :
    Tendsto (fun δ => ∫ y, heatKernel (d * δ) (x - y) * u (t - δ) y) (𝓝[>] 0) (𝓝 (u t x)) := by
  have hd := H.pos_d
  have hdt : 0 < d * t := mul_pos hd ht0
  set v : ℝ → ℝ → ℝ := fun δ' y => u (t - δ' / d) y with hv
  have hrange : ∀ δ' ∈ Ioo 0 (d * t), t - δ' / d ∈ Icc 0 t₁ := by
    intro δ' hδ'
    have h1 : δ' / d < t := by rw [div_lt_iff₀ hd]; linarith [hδ'.2]
    have h2 : 0 < δ' / d := div_pos hδ'.1 hd
    exact ⟨by linarith, by linarith⟩
  have hev : ∀ᶠ δ' in 𝓝[>] (0 : ℝ), δ' ∈ Ioo 0 (d * t) := Ioo_mem_nhdsGT hdt
  have hconv := tendsto_heatConv (v := v) (M := M) (c := u t x) (x₀ := x) ?_ ?_ ?_
  · have hmul : Tendsto (fun δ : ℝ => d * δ) (𝓝[>] 0) (𝓝[>] 0) := by
      have hc : Tendsto (fun δ : ℝ => d * δ) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_const_mul d).tendsto 0
      refine tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact mul_pos hd hδ
    refine (hconv.comp hmul).congr fun δ => ?_
    simp only [Function.comp_apply, hv]
    rw [mul_div_cancel_left₀ δ hd.ne']
  · filter_upwards [hev] with δ' hδ'
    exact (DuhamelHyp.slice H.cont (hrange δ' hδ')).aestronglyMeasurable
  · filter_upwards [hev] with δ' hδ' y
    exact H.bdd _ (hrange δ' hδ') y
  · intro ε hε
    have hcw : ContinuousWithinAt (Function.uncurry u) (Icc 0 t₁ ×ˢ univ) (t, x) :=
      H.cont (t, x) ⟨⟨ht0.le, ht⟩, mem_univ x⟩
    obtain ⟨η, hη, hηc⟩ := Metric.continuousWithinAt_iff.mp hcw ε hε
    refine ⟨η, hη, ?_⟩
    have hdη : 0 < d * η := mul_pos hd hη
    filter_upwards [hev, Ioo_mem_nhdsGT hdη] with δ' hδ' hδ'' y hy
    have hp : (t - δ' / d, y) ∈ Icc 0 t₁ ×ˢ (univ : Set ℝ) := ⟨hrange δ' hδ', mem_univ y⟩
    have hdist : dist (t - δ' / d, y) (t, x) < η := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : δ' / d < η := by rw [div_lt_iff₀ hd]; linarith [hδ''.2]
      have h2 : 0 < δ' / d := div_pos hδ'.1 hd
      have h3 : |t - δ' / d - t| = δ' / d := by
        rw [show t - δ' / d - t = -(δ' / d) by ring, abs_neg, abs_of_pos h2]
      rw [h3]
      exact max_lt h1 hy
    have := hηc hp hdist
    rw [Real.dist_eq] at this
    exact this.le

/-- **The Duhamel representation of a bounded classical solution.** If `u` is a bounded
classical solution of `u_t = d u_xx + f` on `[0, t₁] × ℝ` (`DuhamelHyp`), then for
`0 < t ≤ t₁`,
`u(t, x) = ∫G(dt, x - y) u(0, y) dy + ∫_0^t ∫G(d(t - s), x - y) f(s, y) dy ds`. -/
theorem duhamel_representation (H : DuhamelHyp d t₁ M Mf u f) {t : ℝ} (ht0 : 0 < t)
    (ht : t ≤ t₁) (x : ℝ) :
    u t x = (∫ y, heatKernel (d * t) (x - y) * u 0 y) +
      ∫ s in (0 : ℝ)..t, ∫ y, heatKernel (d * (t - s)) (x - y) * f s y := by
  set A : ℝ → ℝ := fun s => ∫ y, heatKernel (d * (t - s)) (x - y) * f s y with hA
  set Q : ℝ := ∫ y, heatKernel (d * t) (x - y) * u 0 y with hQ
  have hMf : 0 ≤ Mf := le_trans (abs_nonneg _)
    (H.fbdd (t / 2) ⟨by linarith, by linarith⟩ 0)
  -- the identity for `0 < δ < t`
  have hid : ∀ δ ∈ Ioo 0 t, (∫ y, heatKernel (d * δ) (x - y) * u (t - δ) y) - Q =
      ∫ s in (0 : ℝ)..(t - δ), A s := by
    intro δ hδ
    have h := heat_pair_identity (x := x) H ht hδ.1 hδ.2
    simp only [sub_sub_cancel, sub_zero] at h
    exact h
  -- the left side tends to `u(t, x) - Q`
  have hL := (tendsto_backward_heatConv H ht0 ht x).sub_const Q
  -- the right side tends to `∫_0^t A`
  have hAint : IntervalIntegrable A volume 0 t :=
    intervalIntegrable_of_continuousOn_Ioo ht0.le (source_continuousOn H ht)
      fun s hs => source_bound H ht hs
  have hAbd : ∀ s ∈ Ioc 0 t, |A s| ≤ Mf := by
    intro s hs
    rcases hs.2.lt_or_eq with h | h
    · exact source_bound H ht ⟨hs.1, h⟩
    · simp only [hA, h, sub_self, mul_zero, heatKernel_zero_time, zero_mul, integral_zero,
        abs_zero]
      exact hMf
  have hR : Tendsto (fun δ => ∫ s in (0 : ℝ)..(t - δ), A s) (𝓝[>] 0)
      (𝓝 (∫ s in (0 : ℝ)..t, A s)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun δ : ℝ => Mf * δ) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun δ : ℝ => Mf * δ) (𝓝 0) (𝓝 (Mf * 0)) :=
        (continuous_const_mul Mf).tendsto 0
      rw [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT ht0] with δ hδ
    have hsub : (∫ s in (0 : ℝ)..(t - δ), A s) - ∫ s in (0 : ℝ)..t, A s =
        -∫ s in (t - δ)..t, A s := by
      have hAint' : IntervalIntegrable A volume 0 (t - δ) := by
        refine hAint.mono_set ?_
        rw [uIcc_of_le ht0.le, uIcc_of_le (by linarith [hδ.2] : (0 : ℝ) ≤ t - δ)]
        exact Icc_subset_Icc le_rfl (by linarith [hδ.1])
      have h := intervalIntegral.integral_interval_sub_left hAint hAint'
      linarith
    rw [norm_norm, hsub, norm_neg]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := t - δ) (b := t)
      (f := A) (C := Mf) (fun s hs => by
        rw [uIoc_of_le (by linarith [hδ.1])] at hs
        rw [Real.norm_eq_abs]
        exact hAbd s ⟨by linarith [hs.1, hδ.2], hs.2⟩)
    rw [show t - (t - δ) = δ by ring, abs_of_pos hδ.1] at hb
    exact hb
  have hEq : (fun δ => (∫ y, heatKernel (d * δ) (x - y) * u (t - δ) y) - Q) =ᶠ[𝓝[>] 0]
      fun δ => ∫ s in (0 : ℝ)..(t - δ), A s := by
    filter_upwards [Ioo_mem_nhdsGT ht0] with δ hδ
    exact hid δ hδ
  have h := tendsto_nhds_unique (hL.congr' hEq) hR
  linarith

end Main

end ThermoBlowup
