/-
Copyright (c) 2026. All rights reserved.

# Track G, File 1: Slow-parameter utilities and the boundary barrier `J` (`coldgradv5:theorem`)

This file establishes Milestone G1 (Part 1) for Theorem `coldgradv5:theorem` (paper lines
21285–21470):

1. **Slow-parameter calculus utilities**:
   * `exists_rpow_exp_le`: for `γ > 0`, `M : ℝ`, `K : ℝ`, `δ > 0`, there is `a₀ ≥ 2` such that
     `K * a ^ M * exp (-γ * a) ≤ δ` for all `a ≥ a₀`.
   * `pos_log_deriv_transfer` and `rpow_transfer_le`: absorbing endpoint polynomials and
     logarithmic variation of slow envelopes `H, F` into a fraction of `exp (-c ∫ a)`.
   * `slow_a_diff_le`: local comparability of `a` on short intervals.
   * `integral_a_mul_exp_neg_integral_le`: exact FTC evaluation `∫ a(r) exp(-c ∫_r^s a) ≤ 1 / c`.
2. **The explicit boundary barrier `J(s, x)`** (paper lines 21445–21466):
   With `α(s) = a(s) - a(s)⁻¹`,
   `I_α(x) = exp(α x² / (2d)) ∫_0^x exp(-α y² / (2d)) dy`,
   `J(s, x) = I_{α(s)}(x) / I_{α(s)}(ζ(s))`:
   * boundary values `J(s, 0) = 0`, `J(s, ζ(s)) = 1`, positivity `0 ≤ J`, `0 ≤ J_x`;
   * exact spatial ODE `d J_xx - α x J_x - α J = 0`;
   * time derivative bound `|J_s(s, x)| ≤ ((12 / d) |a'| + (2 a / d + 4) |ζ'|) J(s, x)`;
   * supersolution property `(H J)_s - d (H J)_xx + A x (H J)_x + (A - ε) (H J) ≥ 0`
     (`barrier_supersolution`);
   * weighted pointwise, `L^∞`, and `L¹` bounds:
     `m_k(s, x) J(s, x) ≤ exp(2 / d) m_k(s, ζ(s))` (`barrierJ_weighted_le`, `barrierJ_L1_le`).
-/
import ThermoBlowup.ColdGradDecay
import ThermoBlowup.ColdDepth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.GradTransport

/-! ### 1. Slow-parameter utilities -/

/-- For any `γ > 0`, `M : ℝ`, `K : ℝ`, `δ > 0`, there is `a₀ ≥ 2` such that
`K * a ^ M * exp (-(γ * a)) ≤ δ` for all `a ≥ a₀`. -/
theorem exists_rpow_exp_le {γ M K δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ a₀ : ℝ, 2 ≤ a₀ ∧ ∀ a ≥ a₀, K * a ^ M * Real.exp (-(γ * a)) ≤ δ := by
  have h1 : Tendsto (fun x : ℝ => x ^ M * Real.exp (-x)) atTop (𝓝 0) := by
    have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero M 1 one_pos
    simpa only [neg_mul, one_mul] using this
  have h2 : Tendsto (fun a : ℝ => γ * a) atTop atTop :=
    Tendsto.const_mul_atTop hγ tendsto_id
  have h3 : Tendsto (fun a : ℝ => (γ * a) ^ M * Real.exp (-(γ * a))) atTop (𝓝 0) := h1.comp h2
  have h4 : Tendsto (fun a : ℝ => K * γ ^ (-M) * ((γ * a) ^ M * Real.exp (-(γ * a)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using h3.const_mul (K * γ ^ (-M))
  have hev := (h4.eventually (gt_mem_nhds hδ)).and (eventually_ge_atTop (2 : ℝ))
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.mp hev
  refine ⟨max a₀ 2, le_max_right _ _, fun a ha => ?_⟩
  have ha1 : a₀ ≤ a := le_trans (le_max_left _ _) ha
  have ha2 : (2 : ℝ) ≤ a := le_trans (le_max_right _ _) ha
  have hapos : 0 < a := by linarith
  have hlt := (ha₀ a ha1).1
  have heq : K * a ^ M * Real.exp (-(γ * a)) =
      K * γ ^ (-M) * ((γ * a) ^ M * Real.exp (-(γ * a))) := by
    rw [Real.mul_rpow hγ.le hapos.le]
    have hinv : γ ^ (-M) * γ ^ M = 1 := by
      rw [← Real.rpow_add hγ, neg_add_cancel, Real.rpow_zero]
    calc K * a ^ M * Real.exp (-(γ * a))
        = K * 1 * a ^ M * Real.exp (-(γ * a)) := by ring
      _ = K * (γ ^ (-M) * γ ^ M) * a ^ M * Real.exp (-(γ * a)) := by rw [hinv]
      _ = K * γ ^ (-M) * (γ ^ M * a ^ M * Real.exp (-(γ * a))) := by ring
  rw [heq]
  exact hlt.le

/-- Corollary: for `γ > 0`, `M : ℝ`, and any `p : ℝ`, `K : ℝ`, `δ > 0`, there is `a₀ ≥ 2` such that
`K * a ^ p * (a ^ M * exp (-(γ * a))) ≤ δ` for all `a ≥ a₀`. -/
theorem exists_rpow_shift_exp_le {γ M p K δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ a₀ : ℝ, 2 ≤ a₀ ∧ ∀ a ≥ a₀, K * a ^ p * (a ^ M * Real.exp (-(γ * a))) ≤ δ := by
  obtain ⟨a₀, ha₀, h⟩ := exists_rpow_exp_le (γ := γ) (M := M + p) (K := K) (δ := δ) hγ hδ
  refine ⟨a₀, ha₀, fun a ha => ?_⟩
  have hapos : 0 < a := by linarith
  have h1 := h a ha
  have heq : K * a ^ p * (a ^ M * Real.exp (-(γ * a))) =
      K * a ^ (M + p) * Real.exp (-(γ * a)) := by
    rw [Real.rpow_add hapos]
    ring
  rw [heq]
  exact h1

/-- Continuity of the primitive `u ↦ ∫ r in t..u, a r` on `Icc t s` for `ContinuousOn a (Icc t s)`. -/
lemma continuousOn_primitive_Icc {a : ℝ → ℝ} {t s : ℝ} (_hts : t ≤ s)
    (ha : ContinuousOn a (Icc t s)) :
    ContinuousOn (fun u => ∫ r in t..u, a r) (Icc t s) := by
  have hsub : ∀ v ∈ Icc t s, IntervalIntegrable a volume t v := fun v hv =>
    (ha.mono (Icc_subset_Icc le_rfl hv.2)).intervalIntegrable_of_Icc hv.1
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := t) (b := s)).exists_bound_of_continuousOn ha
  set B' := max B 1
  have hB' : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
  intro u hu
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε / B', div_pos hε hB', fun v hv hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hdiff : (∫ r in t..v, a r) - (∫ r in t..u, a r) = ∫ r in u..v, a r := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hsub u hu)
      ((ha.mono (uIcc_subset_Icc hu hv)).intervalIntegrable)]
    ring
  rw [hdiff]
  have hle : |∫ r in u..v, a r| ≤ B' * |v - u| := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (C := B')
      (f := a) fun r hr => by
        have hr' : r ∈ Icc t s := uIcc_subset_Icc hu hv (uIoc_subset_uIcc hr)
        exact le_trans (hB r hr') (le_max_left _ _)
    rwa [Real.norm_eq_abs] at hb
  calc |∫ r in u..v, a r| ≤ B' * |v - u| := hle
    _ < B' * (ε / B') := mul_lt_mul_of_pos_left hdist hB'
    _ = ε := mul_div_cancel₀ ε hB'.ne'

/-- If `f` is positive and differentiable on `[t, s]` with `|f'/f| ≤ c * a` on `[t, s]`
(where `a` is continuous), then `f(t) ≤ f(s) * exp (c * ∫_t^s a)` and
`f(s) ≤ f(t) * exp (c * ∫_t^s a)`. -/
theorem pos_log_deriv_transfer {f a : ℝ → ℝ} {t s c : ℝ} (hts : t ≤ s)
    (ha : ContinuousOn a (Icc t s))
    (hfpos : ∀ r ∈ Icc t s, 0 < f r)
    (hfd : ∀ r ∈ Icc t s, DifferentiableAt ℝ f r)
    (hbound : ∀ r ∈ Icc t s, |deriv f r / f r| ≤ c * a r) :
    f t ≤ f s * Real.exp (c * ∫ r in t..s, a r) ∧
    f s ≤ f t * Real.exp (c * ∫ r in t..s, a r) := by
  have hlogc : ContinuousOn (fun r => Real.log (f r)) (Icc t s) :=
    fun r hr => ((hfd r hr).log (hfpos r hr).ne').continuousAt.continuousWithinAt
  set G : ℝ → ℝ := fun u => ∫ r in t..u, a r with hG
  have hGd : ∀ u ∈ Ioo t s, HasDerivAt G (a u) u := by
    intro u hu
    have hint : IntervalIntegrable a volume t u :=
      (ha.mono (Icc_subset_Icc le_rfl hu.2.le)).intervalIntegrable_of_Icc hu.1.le
    have hcontAt : ContinuousAt a u := ha.continuousAt (Icc_mem_nhds hu.1 hu.2)
    have hsm : StronglyMeasurableAtFilter a (𝓝 u) volume :=
      (ha.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu
    exact intervalIntegral.integral_hasDerivAt_right hint hsm hcontAt
  have hGc : ContinuousOn G (Icc t s) := continuousOn_primitive_Icc hts ha
  have hG0 : G t = 0 := by simp [hG]
  have h1 : Real.log (f s) - c * G s ≤ Real.log (f t) - c * G t := by
    have hanti : AntitoneOn (fun r => Real.log (f r) - c * G r) (Icc t s) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc t s) (hlogc.sub (continuousOn_const.mul hGc))
      · intro r hr
        rw [interior_Icc] at hr
        have hrI := Ioo_subset_Icc_self hr
        exact (((hfd r hrI).hasDerivAt.log (hfpos r hrI).ne').fun_sub
          ((hGd r hr).const_mul c)).differentiableAt.differentiableWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        have hrI := Ioo_subset_Icc_self hr
        have hd := ((hfd r hrI).hasDerivAt.log (hfpos r hrI).ne').fun_sub ((hGd r hr).const_mul c)
        have hdeq : deriv (fun r => Real.log (f r) - c * G r) r = deriv f r / f r - c * a r := hd.deriv
        change deriv (fun r => Real.log (f r) - c * G r) r ≤ 0
        rw [hdeq]
        have hb := (abs_le.mp (hbound r hrI)).2
        linarith
    exact hanti (left_mem_Icc.mpr hts) (right_mem_Icc.mpr hts) hts
  have h2 : Real.log (f t) + c * G t ≤ Real.log (f s) + c * G s := by
    have hmono : MonotoneOn (fun r => Real.log (f r) + c * G r) (Icc t s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc t s) (hlogc.add (continuousOn_const.mul hGc))
      · intro r hr
        rw [interior_Icc] at hr
        have hrI := Ioo_subset_Icc_self hr
        exact (((hfd r hrI).hasDerivAt.log (hfpos r hrI).ne').fun_add
          ((hGd r hr).const_mul c)).differentiableAt.differentiableWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        have hrI := Ioo_subset_Icc_self hr
        have hd := ((hfd r hrI).hasDerivAt.log (hfpos r hrI).ne').fun_add ((hGd r hr).const_mul c)
        have hdeq : deriv (fun r => Real.log (f r) + c * G r) r = deriv f r / f r + c * a r := hd.deriv
        change 0 ≤ deriv (fun r => Real.log (f r) + c * G r) r
        rw [hdeq]
        have hb := (abs_le.mp (hbound r hrI)).1
        linarith
    exact hmono (left_mem_Icc.mpr hts) (right_mem_Icc.mpr hts) hts
  rw [hG0, mul_zero, sub_zero] at h1
  rw [hG0, mul_zero, add_zero] at h2
  have hft := hfpos t (left_mem_Icc.mpr hts)
  have hfs := hfpos s (right_mem_Icc.mpr hts)
  constructor
  · have hle : Real.log (f t) ≤ Real.log (f s) + c * G s := by linarith
    have hexp := Real.exp_le_exp.mpr hle
    rwa [Real.exp_log hft, Real.exp_add, Real.exp_log hfs] at hexp
  · have hle : Real.log (f s) ≤ Real.log (f t) + c * G s := by linarith
    have hexp := Real.exp_le_exp.mpr hle
    rwa [Real.exp_log hfs, Real.exp_add, Real.exp_log hft] at hexp

/-- Transfer of a power `a(s)^p` to `a(t)^p` (for `p ≥ 0`) by spending `p * c * ∫_t^s a`. -/
theorem rpow_transfer_le {a : ℝ → ℝ} {t s c p : ℝ} (hts : t ≤ s) (hp : 0 ≤ p)
    (hapos : ∀ r ∈ Icc t s, 0 < a r)
    (had : ∀ r ∈ Icc t s, DifferentiableAt ℝ a r)
    (hbound : ∀ r ∈ Icc t s, |deriv a r / a r| ≤ c * a r) :
    a s ^ p ≤ a t ^ p * Real.exp (p * c * ∫ r in t..s, a r) ∧
    a t ^ p ≤ a s ^ p * Real.exp (p * c * ∫ r in t..s, a r) := by
  have hac : ContinuousOn a (Icc t s) := fun r hr => (had r hr).continuousAt.continuousWithinAt
  obtain ⟨h1, h2⟩ := pos_log_deriv_transfer hts hac hapos had hbound
  have hat := hapos t (left_mem_Icc.mpr hts)
  have has := hapos s (right_mem_Icc.mpr hts)
  constructor
  · calc a s ^ p ≤ (a t * Real.exp (c * ∫ r in t..s, a r)) ^ p :=
          Real.rpow_le_rpow has.le h2 hp
      _ = a t ^ p * (Real.exp (c * ∫ r in t..s, a r)) ^ p :=
          Real.mul_rpow hat.le (Real.exp_pos _).le
      _ = a t ^ p * Real.exp (p * c * ∫ r in t..s, a r) := by
          rw [← Real.exp_mul]; congr 2; ring
  · calc a t ^ p ≤ (a s * Real.exp (c * ∫ r in t..s, a r)) ^ p :=
          Real.rpow_le_rpow hat.le h1 hp
      _ = a s ^ p * (Real.exp (c * ∫ r in t..s, a r)) ^ p :=
          Real.mul_rpow has.le (Real.exp_pos _).le
      _ = a s ^ p * Real.exp (p * c * ∫ r in t..s, a r) := by
          rw [← Real.exp_mul]; congr 2; ring

/-- Local comparability: if `|a'| ≤ 1/2` on `[t, s]`, then `|a(s) - a(t)| ≤ (s - t) / 2`. -/
theorem slow_a_diff_le {a : ℝ → ℝ} {t s : ℝ} (hts : t ≤ s)
    (had : ∀ r ∈ Icc t s, DifferentiableAt ℝ a r)
    (hder : ∀ r ∈ Icc t s, |deriv a r| ≤ 1 / 2) :
    |a s - a t| ≤ (1 / 2) * (s - t) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := a) (f' := deriv a) (s := Icc t s)
    (fun r hr => (had r hr).hasDerivAt.hasDerivWithinAt)
    (fun r hr => by rw [Real.norm_eq_abs]; exact hder r hr)
    (convex_Icc t s) (left_mem_Icc.mpr hts) (right_mem_Icc.mpr hts)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hts)] at h
  exact h

/-- Exact FTC evaluation `∫_{t₀}^s a(r) exp (-c ∫_r^s a) dr ≤ 1 / c`. -/
theorem integral_a_mul_exp_neg_integral_le {a : ℝ → ℝ} {t₀ s c : ℝ} (hts : t₀ ≤ s) (hc : 0 < c)
    (ha : ContinuousOn a (Icc t₀ s)) :
    (∫ r in t₀..s, a r * Real.exp (-(c * ∫ σ in r..s, a σ))) ≤ 1 / c := by
  set F : ℝ → ℝ := fun r => (1 / c) * Real.exp (-(c * ∫ σ in r..s, a σ)) with hF
  have hint : ∀ r ∈ Icc t₀ s, IntervalIntegrable a volume r s := fun r hr =>
    (ha.mono (Icc_subset_Icc hr.1 le_rfl)).intervalIntegrable_of_Icc hr.2
  have hIc : ContinuousOn (fun r => ∫ σ in r..s, a σ) (Icc t₀ s) := by
    have h1 := continuousOn_primitive_Icc hts ha
    have heq : EqOn (fun r => ∫ σ in r..s, a σ)
        (fun r => (∫ σ in t₀..s, a σ) - ∫ σ in t₀..r, a σ) (Icc t₀ s) := by
      intro r hr
      have h0 : IntervalIntegrable a volume t₀ r :=
        (ha.mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1
      linarith [intervalIntegral.integral_add_adjacent_intervals h0 (hint r hr)]
    exact (continuousOn_const.sub h1).congr heq
  have hFc : ContinuousOn F (Icc t₀ s) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hIc).neg)
  have hFd : ∀ r ∈ Ioo t₀ s, HasDerivAt F (a r * Real.exp (-(c * ∫ σ in r..s, a σ))) r := by
    intro r hr
    have hcontAt : ContinuousAt a r := ha.continuousAt (Icc_mem_nhds hr.1 hr.2)
    have hsm : StronglyMeasurableAtFilter a (𝓝 r) volume :=
      (ha.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr
    have hI : HasDerivAt (fun u => ∫ σ in u..s, a σ) (-a r) r :=
      intervalIntegral.integral_hasDerivAt_left (hint r (Ioo_subset_Icc_self hr)) hsm hcontAt
    have h2 : HasDerivAt F ((1 / c) * (Real.exp (-(c * ∫ σ in r..s, a σ)) * -(c * (-a r)))) r :=
      (((hI.const_mul c).neg).exp).const_mul (1 / c)
    refine h2.congr_deriv ?_
    field_simp
  have hcont_int : ContinuousOn (fun r => a r * Real.exp (-(c * ∫ σ in r..s, a σ))) (Icc t₀ s) :=
    ha.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hIc).neg)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hts hFc hFd
    (hcont_int.intervalIntegrable_of_Icc hts)
  rw [hftc]
  simp only [hF, intervalIntegral.integral_same, mul_zero, neg_zero, Real.exp_zero, mul_one]
  have hpos : 0 ≤ (1 / c) * Real.exp (-(c * ∫ σ in t₀..s, a σ)) := by positivity
  linarith

/-! ### 2. The boundary barrier `J(s, x)` -/

/-- The inner Gaussian integral `g_α(x) = ∫_0^x exp(-α y² / (2d)) dy`. -/
noncomputable def barrierG (d α x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, Real.exp (-(α * y ^ 2 / (2 * d)))

/-- The unnormalized positive integral `I_α(x) = exp(α x² / (2d)) ∫_0^x exp(-α y² / (2d)) dy`. -/
noncomputable def barrierI (d α x : ℝ) : ℝ :=
  Real.exp (α * x ^ 2 / (2 * d)) * barrierG d α x

/-- The shifted parameter `α(s) = a(s) - a(s)⁻¹`. -/
noncomputable def barrierAlpha (a : ℝ → ℝ) (s : ℝ) : ℝ := a s - (a s)⁻¹

/-- The normalized boundary barrier `J(s, x) = I_{α(s)}(x) / I_{α(s)}(ζ(s))`. -/
noncomputable def barrierJ (d : ℝ) (a ζ : ℝ → ℝ) (s x : ℝ) : ℝ :=
  barrierI d (barrierAlpha a s) x / barrierI d (barrierAlpha a s) (ζ s)

lemma barrierG_zero (d α : ℝ) : barrierG d α 0 = 0 := by simp [barrierG]

lemma barrierI_zero (d α : ℝ) : barrierI d α 0 = 0 := by simp [barrierI, barrierG]

lemma barrierJ_zero (d : ℝ) (a ζ : ℝ → ℝ) (s : ℝ) : barrierJ d a ζ s 0 = 0 := by
  simp [barrierJ, barrierI_zero]

lemma barrierG_nonneg {d α x : ℝ} (hx : 0 ≤ x) : 0 ≤ barrierG d α x :=
  intervalIntegral.integral_nonneg hx fun _ _ => (Real.exp_pos _).le

lemma barrierG_pos {d α x : ℝ} (hx : 0 < x) : 0 < barrierG d α x := by
  unfold barrierG
  apply intervalIntegral.integral_pos hx
  · exact (by fun_prop : Continuous fun y : ℝ => Real.exp (-(α * y ^ 2 / (2 * d)))).continuousOn
  · intro y _; exact (Real.exp_pos _).le
  · exact ⟨x / 2, ⟨by linarith, by linarith⟩, Real.exp_pos _⟩

lemma barrierI_nonneg {d α x : ℝ} (hx : 0 ≤ x) : 0 ≤ barrierI d α x :=
  mul_nonneg (Real.exp_pos _).le (barrierG_nonneg hx)

lemma barrierI_pos {d α x : ℝ} (hx : 0 < x) : 0 < barrierI d α x :=
  mul_pos (Real.exp_pos _) (barrierG_pos hx)

lemma barrierJ_right {d : ℝ} {a ζ : ℝ → ℝ} {s : ℝ} (hζ : 0 < ζ s) :
    barrierJ d a ζ s (ζ s) = 1 :=
  div_self (barrierI_pos hζ).ne'

lemma barrierJ_nonneg {d : ℝ} {a ζ : ℝ → ℝ} {s x : ℝ} (hx : 0 ≤ x) (hζ : 0 < ζ s) :
    0 ≤ barrierJ d a ζ s x :=
  div_nonneg (barrierI_nonneg hx) (barrierI_pos hζ).le

lemma barrierG_mono {d α x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) : barrierG d α x₁ ≤ barrierG d α x₂ := by
  unfold barrierG
  have hc : Continuous fun y : ℝ => Real.exp (-(α * y ^ 2 / (2 * d))) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 x₁) (hc.intervalIntegrable x₁ x₂)]
  have hnn : 0 ≤ ∫ y in x₁..x₂, Real.exp (-(α * y ^ 2 / (2 * d))) :=
    intervalIntegral.integral_nonneg h12 fun _ _ => (Real.exp_pos _).le
  linarith

/-- Lower bound `barrierG d α ζ ≥ ζ * exp (-α ζ² / (2d))` for `α ≥ 0, d > 0, ζ ≥ 0`. -/
lemma barrierG_ge_mul_exp {d α ζ : ℝ} (hd : 0 < d) (hα : 0 ≤ α) (hζ : 0 ≤ ζ) :
    ζ * Real.exp (-(α * ζ ^ 2 / (2 * d))) ≤ barrierG d α ζ := by
  unfold barrierG
  have hc : Continuous fun y : ℝ => Real.exp (-(α * y ^ 2 / (2 * d))) := by fun_prop
  have hmono := intervalIntegral.integral_mono_on hζ
    (intervalIntegrable_const (μ := volume) (c := Real.exp (-(α * ζ ^ 2 / (2 * d)))))
    (hc.intervalIntegrable 0 ζ) fun y hy => by
      apply Real.exp_le_exp.mpr
      have hy2 : y ^ 2 ≤ ζ ^ 2 := by nlinarith [hy.1, hy.2]
      have hdiv : α * y ^ 2 / (2 * d) ≤ α * ζ ^ 2 / (2 * d) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy2 hα) (by positivity)
      linarith
  rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono

/-- Spatial first derivative of `barrierI`: `I_α'(x) = (α / d) x I_α(x) + 1`. -/
lemma barrierI_hasDerivAt_x {d : ℝ} (hd : d ≠ 0) (α x : ℝ) :
    HasDerivAt (barrierI d α) (α * x / d * barrierI d α x + 1) x := by
  have hE : HasDerivAt (fun x : ℝ => Real.exp (α * x ^ 2 / (2 * d)))
      (Real.exp (α * x ^ 2 / (2 * d)) * (α * x / d)) x := by
    have h := (((hasDerivAt_pow 2 x).const_mul α).div_const (2 * d)).exp
    refine h.congr_deriv ?_
    field_simp
    ring
  have hG : HasDerivAt (barrierG d α) (Real.exp (-(α * x ^ 2 / (2 * d)))) x :=
    ((by fun_prop : Continuous fun y : ℝ => Real.exp (-(α * y ^ 2 / (2 * d))))
      |>.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hprod := hE.mul hG
  have he : Real.exp (α * x ^ 2 / (2 * d)) * Real.exp (-(α * x ^ 2 / (2 * d))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine hprod.congr_deriv ?_
  unfold barrierI
  linear_combination he

/-- Spatial second derivative of `barrierI`: `I_α''(x) = (α / d) I_α(x) + (α / d) x I_α'(x)`. -/
lemma barrierI_hasDerivAt_xx {d : ℝ} (hd : d ≠ 0) (α x : ℝ) :
    HasDerivAt (fun x => α * x / d * barrierI d α x + 1)
      (α / d * barrierI d α x + α * x / d * (α * x / d * barrierI d α x + 1)) x := by
  have h1 : HasDerivAt (fun x : ℝ => α * x / d) (α / d) x := by
    simpa using ((hasDerivAt_id' x).const_mul α).div_const d
  have h2 := (h1.mul (barrierI_hasDerivAt_x hd α x)).add_const 1
  refine h2.congr_deriv ?_
  ring

/-- Spatial derivatives and exact ODE of `barrierJ`: `d J_xx - α x J_x - α J = 0`. -/
lemma barrierJ_hasDerivAt_x {d : ℝ} (hd : d ≠ 0) (a ζ : ℝ → ℝ) (s x : ℝ) :
    HasDerivAt (barrierJ d a ζ s)
      ((barrierAlpha a s * x / d * barrierI d (barrierAlpha a s) x + 1) /
        barrierI d (barrierAlpha a s) (ζ s)) x :=
  (barrierI_hasDerivAt_x hd (barrierAlpha a s) x).div_const _

lemma barrierJ_hasDerivAt_xx {d : ℝ} (hd : d ≠ 0) (a ζ : ℝ → ℝ) (s x : ℝ) :
    HasDerivAt (fun y => (barrierAlpha a s * y / d * barrierI d (barrierAlpha a s) y + 1) /
        barrierI d (barrierAlpha a s) (ζ s))
      ((barrierAlpha a s / d * barrierI d (barrierAlpha a s) x +
        barrierAlpha a s * x / d *
          (barrierAlpha a s * x / d * barrierI d (barrierAlpha a s) x + 1)) /
        barrierI d (barrierAlpha a s) (ζ s)) x :=
  (barrierI_hasDerivAt_xx hd (barrierAlpha a s) x).div_const _

lemma barrierJ_deriv_nonneg {d : ℝ} {a ζ : ℝ → ℝ} {s x : ℝ} (hd : 0 < d) (ha : 1 ≤ a s)
    (hx : 0 ≤ x) (hζ : 0 < ζ s) :
    0 ≤ deriv (barrierJ d a ζ s) x := by
  rw [(barrierJ_hasDerivAt_x hd.ne' a ζ s x).deriv]
  have hα : 0 ≤ barrierAlpha a s := by
    unfold barrierAlpha
    have ha0 : 0 < a s := by linarith
    have hinv : (a s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
    linarith
  have hI0 := barrierI_nonneg (d := d) (α := barrierAlpha a s) hx
  have hIζ := barrierI_pos (d := d) (α := barrierAlpha a s) hζ
  positivity

lemma barrierJ_ode {d : ℝ} (hd : d ≠ 0) (a ζ : ℝ → ℝ) (s x : ℝ) :
    d * deriv (deriv (barrierJ d a ζ s)) x -
      barrierAlpha a s * x * deriv (barrierJ d a ζ s) x -
      barrierAlpha a s * barrierJ d a ζ s x = 0 := by
  have hd1 : deriv (barrierJ d a ζ s) = fun y =>
      (barrierAlpha a s * y / d * barrierI d (barrierAlpha a s) y + 1) /
        barrierI d (barrierAlpha a s) (ζ s) :=
    funext fun y => (barrierJ_hasDerivAt_x hd a ζ s y).deriv
  rw [hd1, (barrierJ_hasDerivAt_xx hd a ζ s x).deriv]
  unfold barrierJ
  field_simp
  ring

/-- Derivative of `barrierG d α x` with respect to `α`. -/
lemma barrierG_hasDerivAt_alpha (d α x : ℝ) :
    HasDerivAt (fun α' => barrierG d α' x)
      (-(∫ y in (0 : ℝ)..x, (y ^ 2 / (2 * d)) * Real.exp (-(α * y ^ 2 / (2 * d))))) α := by
  unfold barrierG
  have hball : Ioo (α - 1) (α + 1) ∈ 𝓝 α := Ioo_mem_nhds (by linarith) (by linarith)
  have hcontF' : Continuous (fun p : ℝ × ℝ =>
      -(p.2 ^ 2 / (2 * d)) * Real.exp (-(p.1 * p.2 ^ 2 / (2 * d)))) := by fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := α - 1) (b := α + 1) |>.prod
    (isCompact_uIcc (a := (0 : ℝ)) (b := x))).exists_bound_of_continuousOn hcontF'.continuousOn
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := x)
    (F := fun α' y => Real.exp (-(α' * y ^ 2 / (2 * d))))
    (F' := fun α' y => -(y ^ 2 / (2 * d)) * Real.exp (-(α' * y ^ 2 / (2 * d))))
    (x₀ := α) (bound := fun _ => M) hball
    (Eventually.of_forall fun α' =>
      (by fun_prop : Continuous fun y : ℝ => Real.exp (-(α' * y ^ 2 / (2 * d)))).aestronglyMeasurable)
    ((by fun_prop : Continuous fun y : ℝ => Real.exp (-(α * y ^ 2 / (2 * d)))).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun y : ℝ =>
      -(y ^ 2 / (2 * d)) * Real.exp (-(α * y ^ 2 / (2 * d)))).aestronglyMeasurable)
    (Eventually.of_forall fun y hy α' hα' => hM (α', y) ⟨Ioo_subset_Icc_self hα', uIoc_subset_uIcc hy⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun y _ α' _ => by
      have h1 : HasDerivAt (fun α' : ℝ => -(α' * y ^ 2 / (2 * d))) (-(y ^ 2 / (2 * d))) α' := by
        simpa using (((hasDerivAt_id' α').mul_const (y ^ 2)).div_const (2 * d)).fun_neg
      convert h1.exp using 1
      ring)
  have hneg : (∫ y in (0 : ℝ)..x, -(y ^ 2 / (2 * d)) * Real.exp (-(α * y ^ 2 / (2 * d)))) =
      -(∫ y in (0 : ℝ)..x, (y ^ 2 / (2 * d)) * Real.exp (-(α * y ^ 2 / (2 * d)))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ => ?_
    ring
  rw [hneg] at key
  exact key.2

/-- Joint derivative of `r ↦ barrierG d (α r) (ξ r)` at `s` assuming only `HasDerivAt` at `s`. -/
lemma barrierG_comp_hasDerivAt {d : ℝ} {α ξ : ℝ → ℝ} {s α' ξ' : ℝ}
    (hα : HasDerivAt α α' s) (hξ : HasDerivAt ξ ξ' s) :
    HasDerivAt (fun r => barrierG d (α r) (ξ r))
      (-(α' * ∫ y in (0 : ℝ)..ξ s, (y ^ 2 / (2 * d)) * Real.exp (-(α s * y ^ 2 / (2 * d)))) +
        ξ' * Real.exp (-(α s * (ξ s) ^ 2 / (2 * d)))) s := by
  have hfixed : HasDerivAt (fun r => barrierG d (α r) (ξ s))
      (-(α' * ∫ y in (0 : ℝ)..ξ s, (y ^ 2 / (2 * d)) * Real.exp (-(α s * y ^ 2 / (2 * d))))) s := by
    have h := (barrierG_hasDerivAt_alpha d (α s) (ξ s)).comp s hα
    refine h.congr_deriv ?_
    ring
  -- moving piece `r ↦ ∫ y in ξ s..ξ r, exp(-(α r * y² / (2d)))`
  set ξ₀ := ξ s with hξ₀
  set g : ℝ → ℝ := fun r => ∫ t in (0 : ℝ)..1,
      Real.exp (-(α r * ((ξ r - ξ₀) * t + ξ₀) ^ 2 / (2 * d))) with hg
  have hK : ∀ r, (∫ y in ξ₀..ξ r, Real.exp (-(α r * y ^ 2 / (2 * d)))) = (ξ r - ξ₀) * g r := by
    intro r
    have := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (f := fun y => Real.exp (-(α r * y ^ 2 / (2 * d)))) (ξ r - ξ₀) ξ₀
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at this
    rw [hg]
    exact this.symm
  have hgc : ContinuousAt g s := by
    have hαc : ContinuousAt α s := hα.continuousAt
    have hξc : ContinuousAt ξ s := hξ.continuousAt
    have hnear : ∀ᶠ r in 𝓝 s, |α r - α s| ≤ 1 ∧ |ξ r - ξ₀| ≤ 1 := by
      have h1 : ∀ᶠ r in 𝓝 s, |α r - α s| < 1 := by
        filter_upwards [Metric.tendsto_nhds.mp hαc.tendsto 1 one_pos] with r hr
        rwa [Real.dist_eq] at hr
      have h2 : ∀ᶠ r in 𝓝 s, |ξ r - ξ₀| < 1 := by
        filter_upwards [Metric.tendsto_nhds.mp hξc.tendsto 1 one_pos] with r hr
        rwa [Real.dist_eq] at hr
      filter_upwards [h1, h2] with r hr1 hr2
      exact ⟨hr1.le, hr2.le⟩
    have hcontE : Continuous (fun p : ℝ × ℝ => Real.exp (-(p.1 * p.2 ^ 2 / (2 * d)))) := by fun_prop
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := α s - 1) (b := α s + 1) |>.prod
      (isCompact_Icc (a := ξ₀ - 1) (b := ξ₀ + 1))).exists_bound_of_continuousOn hcontE.continuousOn
    apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M)
    · filter_upwards with r
      have hc : Continuous fun t : ℝ =>
          Real.exp (-(α r * ((ξ r - ξ₀) * t + ξ₀) ^ 2 / (2 * d))) :=
        Real.continuous_exp.comp (((continuous_const.mul
          (((continuous_const.mul continuous_id).add continuous_const).pow 2)).div_const _).neg)
      exact hc.aestronglyMeasurable
    · filter_upwards [hnear] with r hr
      refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have hprod : |(ξ r - ξ₀) * t| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg ht'.1]
        nlinarith [abs_nonneg (ξ r - ξ₀), ht'.2]
      exact hM (α r, (ξ r - ξ₀) * t + ξ₀)
        ⟨⟨by linarith [(abs_le.mp hr.1).1], by linarith [(abs_le.mp hr.1).2]⟩,
         ⟨by linarith [(abs_le.mp hprod).1], by linarith [(abs_le.mp hprod).2]⟩⟩
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun t _ => ?_
      exact ContinuousAt.rexp ((((hαc.mul ((((hξc.sub continuousAt_const).mul continuousAt_const).add
        continuousAt_const).pow 2)).div_const (2 * d)).neg))
  have hmov : HasDerivAt (fun r => ∫ y in ξ₀..ξ r, Real.exp (-(α r * y ^ 2 / (2 * d))))
      (ξ' * Real.exp (-(α s * ξ₀ ^ 2 / (2 * d)))) s := by
    have h0 := hasDerivAt_mul_of_eq_zero (hξ.sub_const ξ₀) (sub_self ξ₀) hgc
    have hg0 : g s = Real.exp (-(α s * ξ₀ ^ 2 / (2 * d))) := by
      simp only [hg, hξ₀, sub_self, zero_mul, zero_add, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, one_mul]
    rw [hg0] at h0
    refine h0.congr_of_eventuallyEq (Eventually.of_forall fun r => hK r)
  have hsum := hfixed.fun_add hmov
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  unfold barrierG
  have hc : Continuous fun y : ℝ => Real.exp (-(α r * y ^ 2 / (2 * d))) :=
    Real.continuous_exp.comp (((continuous_const.mul (continuous_pow 2)).div_const _).neg)
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 ξ₀) (hc.intervalIntegrable ξ₀ (ξ r))).symm

/-- Joint continuity of `(α, x) ↦ barrierG d α x`. -/
lemma barrierG_continuous (d : ℝ) : Continuous (fun p : ℝ × ℝ => barrierG d p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hrew : (fun q : ℝ × ℝ => barrierG d q.1 q.2) =
      fun q => q.2 * ∫ t in (0 : ℝ)..1, Real.exp (-(q.1 * (q.2 * t) ^ 2 / (2 * d))) := by
    funext q
    unfold barrierG
    have := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (f := fun y => Real.exp (-(q.1 * y ^ 2 / (2 * d)))) q.2 0
    simp only [mul_zero, add_zero, mul_one, smul_eq_mul] at this
    exact this.symm
  rw [hrew]
  refine continuousAt_snd.mul ?_
  have hcontE : Continuous (fun r : ℝ × ℝ => Real.exp (-(r.1 * r.2 ^ 2 / (2 * d)))) := by fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := p.1 - 1) (b := p.1 + 1) |>.prod
    (isCompact_Icc (a := -(|p.2| + 1)) (b := |p.2| + 1))).exists_bound_of_continuousOn
      hcontE.continuousOn
  have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.1 - p.1| ≤ 1 ∧ |q.2 - p.2| ≤ 1 := by
    have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.1 - p.1| < 1 := by
      filter_upwards [Metric.tendsto_nhds.mp (continuous_fst.tendsto p) 1 one_pos] with q hq
      rwa [Real.dist_eq] at hq
    have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.2 - p.2| < 1 := by
      filter_upwards [Metric.tendsto_nhds.mp (continuous_snd.tendsto p) 1 one_pos] with q hq
      rwa [Real.dist_eq] at hq
    filter_upwards [h1, h2] with q hq1 hq2
    exact ⟨hq1.le, hq2.le⟩
  apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M)
  · filter_upwards with q
    exact (by fun_prop : Continuous fun t : ℝ =>
      Real.exp (-(q.1 * (q.2 * t) ^ 2 / (2 * d)))).aestronglyMeasurable
  · filter_upwards [hnear] with q hq
    refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hqt : |q.2 * t| ≤ |p.2| + 1 := by
      rw [abs_mul, abs_of_nonneg ht.1.le]
      have hq2 : |q.2| ≤ |p.2| + 1 := by
        have := abs_sub_abs_le_abs_sub q.2 p.2
        linarith [hq.2]
      nlinarith [abs_nonneg q.2, ht.2]
    exact hM (q.1, q.2 * t)
      ⟨⟨by linarith [(abs_le.mp hq.1).1], by linarith [(abs_le.mp hq.1).2]⟩,
       abs_le.mp hqt⟩
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun t _ => ?_
    have : Continuous (fun q : ℝ × ℝ => Real.exp (-(q.1 * (q.2 * t) ^ 2 / (2 * d)))) := by fun_prop
    exact this.continuousAt

lemma barrierI_continuous (d : ℝ) : Continuous (fun p : ℝ × ℝ => barrierI d p.1 p.2) := by
  unfold barrierI
  exact (by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (p.1 * p.2 ^ 2 / (2 * d))).mul
    (barrierG_continuous d)

/-- Time derivative of `barrierAlpha a` at `s`. -/
lemma barrierAlpha_hasDerivAt {a : ℝ → ℝ} {s a' : ℝ} (ha : HasDerivAt a a' s) (ha0 : a s ≠ 0) :
    HasDerivAt (barrierAlpha a) ((1 + (a s)⁻¹ ^ 2) * a') s := by
  unfold barrierAlpha
  have h := ha.sub (ha.inv ha0)
  refine h.congr_deriv ?_
  field_simp
  ring

/-- Time derivative of `barrierI d (α r) (ξ r)`. -/
lemma barrierI_comp_hasDerivAt {d : ℝ} (hd : d ≠ 0) {α ξ : ℝ → ℝ} {s α' ξ' : ℝ}
    (hα : HasDerivAt α α' s) (hξ : HasDerivAt ξ ξ' s) :
    HasDerivAt (fun r => barrierI d (α r) (ξ r))
      ((α' * (ξ s) ^ 2 / (2 * d) + α s * ξ s * ξ' / d) * barrierI d (α s) (ξ s) -
        α' * Real.exp (α s * (ξ s) ^ 2 / (2 * d)) *
          (∫ y in (0 : ℝ)..ξ s, (y ^ 2 / (2 * d)) * Real.exp (-(α s * y ^ 2 / (2 * d)))) +
        ξ') s := by
  have hE : HasDerivAt (fun r => Real.exp (α r * (ξ r) ^ 2 / (2 * d)))
      (Real.exp (α s * (ξ s) ^ 2 / (2 * d)) *
        (α' * (ξ s) ^ 2 / (2 * d) + α s * ξ s * ξ' / d)) s := by
    have hpow : HasDerivAt (fun r => (ξ r) ^ 2) (2 * ξ s * ξ') s := by
      refine (hξ.fun_pow 2).congr_deriv ?_; push_cast; ring
    have hprod := (hα.fun_mul hpow).div_const (2 * d)
    refine hprod.exp.congr_deriv ?_
    field_simp
  have hG := barrierG_comp_hasDerivAt (d := d) hα hξ
  have hmul := hE.mul hG
  have he : Real.exp (α s * (ξ s) ^ 2 / (2 * d)) * Real.exp (-(α s * (ξ s) ^ 2 / (2 * d))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine hmul.congr_deriv ?_
  unfold barrierI
  linear_combination ξ' * he

/-- **Time-derivative bound on `J(s, x)`**:
for `a s ≥ 2`, `1/4 ≤ ζ s ≤ 2`, `0 ≤ x ≤ ζ s`, `d > 0`,
`|J_s(s, x)| ≤ ((12 / d) * |a'| + (2 * a s / d + 4) * |ζ'|) * J(s, x)`. -/
theorem barrierJ_time_deriv_bound {d : ℝ} {a ζ : ℝ → ℝ} {s a' ζ' x : ℝ}
    (hd : 0 < d) (ha2 : 2 ≤ a s) (hζlo : 1 / 4 ≤ ζ s) (hζhi : ζ s ≤ 2)
    (hx0 : 0 ≤ x) (hxζ : x ≤ ζ s)
    (ha : HasDerivAt a a' s) (hζ : HasDerivAt ζ ζ' s) :
    ∃ Js : ℝ, HasDerivAt (fun r => barrierJ d a ζ r x) Js s ∧
      |Js| ≤ ((12 / d) * |a'| + (2 * a s / d + 4) * |ζ'|) * barrierJ d a ζ s x := by
  have ha0 : 0 < a s := by linarith
  have hζ0 : 0 < ζ s := by linarith
  have hαd := barrierAlpha_hasDerivAt ha ha0.ne'
  set α := barrierAlpha a s with hαdef
  set α' := (1 + (a s)⁻¹ ^ 2) * a' with hα'def
  have hαpos : 0 ≤ α := by
    rw [hαdef, barrierAlpha]
    have hinv : (a s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hαle : α ≤ a s := by
    rw [hαdef, barrierAlpha]
    have : 0 ≤ (a s)⁻¹ := by positivity
    linarith
  have hα'le : |α'| ≤ 2 * |a'| := by
    rw [hα'def, abs_mul]
    have h1 : 0 ≤ 1 + (a s)⁻¹ ^ 2 := by positivity
    rw [abs_of_nonneg h1]
    have h2 : (a s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h3 : (a s)⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr ha0.le]
    nlinarith [abs_nonneg a']
  set Kx := ∫ y in (0 : ℝ)..x, (y ^ 2 / (2 * d)) * Real.exp (-(α * y ^ 2 / (2 * d)))
  set Kζ := ∫ y in (0 : ℝ)..ζ s, (y ^ 2 / (2 * d)) * Real.exp (-(α * y ^ 2 / (2 * d)))
  have hnum := barrierI_comp_hasDerivAt (d := d) hd.ne' (α := barrierAlpha a) (ξ := fun _ => x)
    hαd (hasDerivAt_const s x)
  have hden := barrierI_comp_hasDerivAt (d := d) hd.ne' (α := barrierAlpha a) (ξ := ζ) hαd hζ
  have hIζpos : 0 < barrierI d α (ζ s) := barrierI_pos hζ0
  have hdiv := hnum.div hden hIζpos.ne'
  refine ⟨_, hdiv, ?_⟩
  -- simplify the quotient derivative as `F * J(s, x)`
  set Ex := Real.exp (α * x ^ 2 / (2 * d))
  set Eζ := Real.exp (α * (ζ s) ^ 2 / (2 * d))
  set Gx := barrierG d α x
  set Gζ := barrierG d α (ζ s)
  have hGxnn : 0 ≤ Gx := barrierG_nonneg hx0
  have hGζpos : 0 < Gζ := barrierG_pos hζ0
  have hExpos : 0 < Ex := Real.exp_pos _
  have hEζpos : 0 < Eζ := Real.exp_pos _
  -- Bound `Kx ≤ (2 / d) * Gx` and `Kζ ≤ (2 / d) * Gζ`
  have hKbound : ∀ z : ℝ, 0 ≤ z → z ≤ 2 →
      0 ≤ (∫ y in (0 : ℝ)..z, (y ^ 2 / (2 * d)) * Real.exp (-(α * y ^ 2 / (2 * d)))) ∧
      (∫ y in (0 : ℝ)..z, (y ^ 2 / (2 * d)) * Real.exp (-(α * y ^ 2 / (2 * d)))) ≤
        (2 / d) * barrierG d α z := by
    intro z hz0 hz2
    have hc1 : Continuous fun y : ℝ => (y ^ 2 / (2 * d)) * Real.exp (-(α * y ^ 2 / (2 * d))) := by
      fun_prop
    have hc2 : Continuous fun y : ℝ => (2 / d) * Real.exp (-(α * y ^ 2 / (2 * d))) := by fun_prop
    constructor
    · exact intervalIntegral.integral_nonneg hz0 fun y _ => by positivity
    · unfold barrierG
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hz0 (hc1.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _)
      intro y hy
      have hy2 : y ^ 2 ≤ 4 := by nlinarith [hy.1, hy.2]
      have hdiv2 : y ^ 2 / (2 * d) ≤ 2 / d := by
        rw [div_le_div_iff₀ (by positivity) hd]
        nlinarith
      exact mul_le_mul_of_nonneg_right hdiv2 (Real.exp_pos _).le
  have hKx := hKbound x hx0 (hxζ.trans hζhi)
  have hKζ := hKbound (ζ s) hζ0.le hζhi
  -- Bound `1 / barrierI d α (ζ s) ≤ 4`
  have hIζ_ge : (1 / 4 : ℝ) ≤ barrierI d α (ζ s) := by
    unfold barrierI
    have h1 := barrierG_ge_mul_exp hd hαpos hζ0.le
    have h2 : Eζ * (ζ s * Real.exp (-(α * (ζ s) ^ 2 / (2 * d)))) = ζ s := by
      have he : Real.exp (α * (ζ s) ^ 2 / (2 * d)) * Real.exp (-(α * (ζ s) ^ 2 / (2 * d))) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination (ζ s) * he
    have h3 : Eζ * (ζ s * Real.exp (-(α * (ζ s) ^ 2 / (2 * d)))) ≤ Eζ * Gζ :=
      mul_le_mul_of_nonneg_left h1 hEζpos.le
    linarith
  have hinvIζ : 0 ≤ (barrierI d α (ζ s))⁻¹ ∧ (barrierI d α (ζ s))⁻¹ ≤ 4 := by
    refine ⟨inv_nonneg.mpr hIζpos.le, ?_⟩
    rw [inv_le_iff_one_le_mul₀ hIζpos]
    linarith
  -- Express the quotient derivative explicitly
  set numD := (α' * x ^ 2 / (2 * d) + α * x * 0 / d) * barrierI d α x -
      α' * Ex * Kx + 0
  set denD := (α' * (ζ s) ^ 2 / (2 * d) + α * ζ s * ζ' / d) * barrierI d α (ζ s) -
      α' * Eζ * Kζ + ζ'
  have hquot_eq : (numD * barrierI d α (ζ s) - barrierI d α x * denD) /
      (barrierI d α (ζ s)) ^ 2 =
      (α' * (x ^ 2 - (ζ s) ^ 2) / (2 * d) - α * ζ s * ζ' / d +
        α' * (Kζ / Gζ) - ζ' * (barrierI d α (ζ s))⁻¹) * barrierJ d a ζ s x -
      α' * (Ex * Kx / barrierI d α (ζ s)) := by
    unfold barrierJ
    rw [← hαdef]
    unfold barrierI
    simp only [numD, denD, Ex, Eζ, Gζ, barrierI, mul_zero, zero_div, add_zero]
    have hGζne : barrierG d α (ζ s) ≠ 0 := hGζpos.ne'
    have hEζne : Real.exp (α * (ζ s) ^ 2 / (2 * d)) ≠ 0 := hEζpos.ne'
    field_simp
    ring
  rw [show ((α' * x ^ 2 / (2 * d) + α * x * 0 / d) * barrierI d α x -
        α' * Ex * Kx + 0) * barrierI d α (ζ s) -
      barrierI d α x * ((α' * (ζ s) ^ 2 / (2 * d) + α * ζ s * ζ' / d) * barrierI d α (ζ s) -
        α' * Eζ * Kζ + ζ') =
      numD * barrierI d α (ζ s) - barrierI d α x * denD from rfl]
  rw [hquot_eq]
  -- Bound each piece
  have hJnn : 0 ≤ barrierJ d a ζ s x := barrierJ_nonneg hx0 hζ0
  have hT1 : |α' * (x ^ 2 - (ζ s) ^ 2) / (2 * d)| ≤ (4 / d) * |a'| := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * d)]
    have hx2 : |x ^ 2 - (ζ s) ^ 2| ≤ 4 := by
      rw [abs_le]
      constructor <;> nlinarith [hx0, hxζ, hζhi, hζ0]
    have hmul : |α'| * |x ^ 2 - (ζ s) ^ 2| ≤ (2 * |a'|) * 4 :=
      mul_le_mul hα'le hx2 (abs_nonneg _) (by positivity)
    rw [div_le_iff₀ (by positivity : 0 < 2 * d)]
    have e : 4 / d * |a'| * (2 * d) = 8 * |a'| := by field_simp; ring
    linarith
  have hT2 : |α * ζ s * ζ' / d| ≤ (2 * a s / d) * |ζ'| := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hd, abs_of_nonneg hαpos, abs_of_pos hζ0]
    have h1 : α * ζ s ≤ a s * 2 := mul_le_mul hαle hζhi hζ0.le ha0.le
    have h2 : α * ζ s * |ζ'| ≤ 2 * a s * |ζ'| := by
      nlinarith [abs_nonneg ζ']
    rw [div_le_iff₀ hd]
    have e : 2 * a s / d * |ζ'| * d = 2 * a s * |ζ'| := by field_simp
    linarith
  have hT3 : |α' * (Kζ / Gζ)| ≤ (4 / d) * |a'| := by
    rw [abs_mul, abs_div, abs_of_nonneg hKζ.1, abs_of_pos hGζpos]
    have hrat : Kζ / Gζ ≤ 2 / d := (div_le_iff₀ hGζpos).mpr hKζ.2
    calc |α'| * (Kζ / Gζ) ≤ (2 * |a'|) * (2 / d) :=
          mul_le_mul hα'le hrat (div_nonneg hKζ.1 hGζpos.le) (by positivity)
      _ = (4 / d) * |a'| := by ring
  have hT4 : |ζ' * (barrierI d α (ζ s))⁻¹| ≤ 4 * |ζ'| := by
    rw [abs_mul, abs_of_nonneg hinvIζ.1]
    calc |ζ'| * (barrierI d α (ζ s))⁻¹ ≤ |ζ'| * 4 :=
          mul_le_mul_of_nonneg_left hinvIζ.2 (abs_nonneg _)
      _ = 4 * |ζ'| := by ring
  have hT5 : |α' * (Ex * Kx / barrierI d α (ζ s))| ≤ (4 / d) * |a'| * barrierJ d a ζ s x := by
    rw [abs_mul (α') (Ex * Kx / barrierI d α (ζ s)), abs_div, abs_mul Ex Kx,
      abs_of_pos hExpos, abs_of_nonneg hKx.1, abs_of_pos hIζpos]
    have h1 : Ex * Kx / barrierI d α (ζ s) ≤ (2 / d) * barrierJ d a ζ s x := by
      unfold barrierJ
      rw [← hαdef]
      unfold barrierI
      have h2 : Ex * Kx ≤ Ex * ((2 / d) * Gx) := mul_le_mul_of_nonneg_left hKx.2 hExpos.le
      have h3 : Ex * Kx / (Eζ * Gζ) ≤ (Ex * ((2 / d) * Gx)) / (Eζ * Gζ) :=
        div_le_div_of_nonneg_right h2 (mul_pos hEζpos hGζpos).le
      have e : (Ex * ((2 / d) * Gx)) / (Eζ * Gζ) = (2 / d) * (Ex * Gx / (Eζ * Gζ)) := by ring
      simpa only [Ex, Eζ, Gx, Gζ, e] using h3
    calc |α'| * (Ex * Kx / barrierI d α (ζ s))
        ≤ (2 * |a'|) * ((2 / d) * barrierJ d a ζ s x) :=
          mul_le_mul hα'le h1 (div_nonneg (mul_nonneg hExpos.le hKx.1) hIζpos.le) (by positivity)
      _ = (4 / d) * |a'| * barrierJ d a ζ s x := by ring
  have hcomb : |α' * (x ^ 2 - (ζ s) ^ 2) / (2 * d) - α * ζ s * ζ' / d +
      α' * (Kζ / Gζ) - ζ' * (barrierI d α (ζ s))⁻¹| ≤
      (8 / d) * |a'| + (2 * a s / d + 4) * |ζ'| := by
    have h1 := abs_sub (α' * (x ^ 2 - (ζ s) ^ 2) / (2 * d) - α * ζ s * ζ' / d +
      α' * (Kζ / Gζ)) (ζ' * (barrierI d α (ζ s))⁻¹)
    have h2 := abs_add_le (α' * (x ^ 2 - (ζ s) ^ 2) / (2 * d) - α * ζ s * ζ' / d)
      (α' * (Kζ / Gζ))
    have h3 := abs_sub (α' * (x ^ 2 - (ζ s) ^ 2) / (2 * d)) (α * ζ s * ζ' / d)
    have hsum : (4 / d) * |a'| + (2 * a s / d) * |ζ'| + (4 / d) * |a'| + 4 * |ζ'| =
        (8 / d) * |a'| + (2 * a s / d + 4) * |ζ'| := by ring
    linarith
  calc |(α' * (x ^ 2 - (ζ s) ^ 2) / (2 * d) - α * ζ s * ζ' / d +
          α' * (Kζ / Gζ) - ζ' * (barrierI d α (ζ s))⁻¹) * barrierJ d a ζ s x -
        α' * (Ex * Kx / barrierI d α (ζ s))|
      ≤ |(α' * (x ^ 2 - (ζ s) ^ 2) / (2 * d) - α * ζ s * ζ' / d +
          α' * (Kζ / Gζ) - ζ' * (barrierI d α (ζ s))⁻¹) * barrierJ d a ζ s x| +
        |α' * (Ex * Kx / barrierI d α (ζ s))| := abs_sub _ _
    _ = |α' * (x ^ 2 - (ζ s) ^ 2) / (2 * d) - α * ζ s * ζ' / d +
          α' * (Kζ / Gζ) - ζ' * (barrierI d α (ζ s))⁻¹| * barrierJ d a ζ s x +
        |α' * (Ex * Kx / barrierI d α (ζ s))| := by rw [abs_mul, abs_of_nonneg hJnn]
    _ ≤ ((8 / d) * |a'| + (2 * a s / d + 4) * |ζ'|) * barrierJ d a ζ s x +
        (4 / d) * |a'| * barrierJ d a ζ s x :=
          add_le_add (mul_le_mul_of_nonneg_right hcomb hJnn) hT5
    _ = ((12 / d) * |a'| + (2 * a s / d + 4) * |ζ'|) * barrierJ d a ζ s x := by ring

/-- **Supersolution property of `B(s, x) = H(s) J(s, x)`**:
if `a ≥ 2`, `1/4 ≤ ζ ≤ 2`, `H > 0`, `A - α ≥ 1 / (2a)`, and the time/scalar error satisfies
`|H'/H| + |ε| + (12/d)|a'| + (2a/d + 4)|ζ'| ≤ 1 / (2a)`, then
`B_s - d B_xx + A x B_x + (A - ε) B ≥ 0` on `[0, ζ(s)]`. -/
theorem barrier_supersolution {d : ℝ} {a ζ A ε H : ℝ → ℝ} {s a' ζ' H' x : ℝ}
    (hd : 0 < d) (ha2 : 2 ≤ a s) (hζlo : 1 / 4 ≤ ζ s) (hζhi : ζ s ≤ 2)
    (hx0 : 0 ≤ x) (hxζ : x ≤ ζ s) (hHpos : 0 < H s)
    (ha : HasDerivAt a a' s) (hζ : HasDerivAt ζ ζ' s) (hH : HasDerivAt H H' s)
    (hAα : 1 / (2 * a s) ≤ A s - barrierAlpha a s)
    (herr : |H' / H s| + |ε s| + (12 / d) * |a'| + (2 * a s / d + 4) * |ζ'| ≤ 1 / (2 * a s)) :
    ∃ Bs : ℝ, HasDerivAt (fun r => H r * barrierJ d a ζ r x) Bs s ∧
      0 ≤ Bs - d * deriv (deriv (fun y => H s * barrierJ d a ζ s y)) x +
        A s * x * deriv (fun y => H s * barrierJ d a ζ s y) x +
        (A s - ε s) * (H s * barrierJ d a ζ s x) := by
  have hζ0 : 0 < ζ s := by linarith
  obtain ⟨Js, hJs, hJs_bd⟩ := barrierJ_time_deriv_bound hd ha2 hζlo hζhi hx0 hxζ ha hζ
  have hBtime : HasDerivAt (fun r => H r * barrierJ d a ζ r x)
      (H' * barrierJ d a ζ s x + H s * Js) s := hH.mul hJs
  refine ⟨H' * barrierJ d a ζ s x + H s * Js, hBtime, ?_⟩
  have hd1 : deriv (fun y => H s * barrierJ d a ζ s y) =
      fun y => H s * deriv (barrierJ d a ζ s) y := by
    funext y
    exact ((barrierJ_hasDerivAt_x hd.ne' a ζ s y).const_mul (H s)).deriv.trans
      (by rw [(barrierJ_hasDerivAt_x hd.ne' a ζ s y).deriv])
  have hd2 : deriv (deriv (fun y => H s * barrierJ d a ζ s y)) x =
      H s * deriv (deriv (barrierJ d a ζ s)) x := by
    rw [hd1]
    have hJ1 : deriv (barrierJ d a ζ s) = fun y =>
        (barrierAlpha a s * y / d * barrierI d (barrierAlpha a s) y + 1) /
          barrierI d (barrierAlpha a s) (ζ s) :=
      funext fun y => (barrierJ_hasDerivAt_x hd.ne' a ζ s y).deriv
    rw [hJ1]
    exact ((barrierJ_hasDerivAt_xx hd.ne' a ζ s x).const_mul (H s)).deriv.trans
      (by rw [(barrierJ_hasDerivAt_xx hd.ne' a ζ s x).deriv])
  rw [hd2, hd1]
  have hode := barrierJ_ode hd.ne' a ζ s x
  have hJx_nn : 0 ≤ deriv (barrierJ d a ζ s) x :=
    barrierJ_deriv_nonneg hd (by linarith) hx0 hζ0
  have hJ_nn : 0 ≤ barrierJ d a ζ s x := barrierJ_nonneg hx0 hζ0
  have hAα_pos : 0 ≤ A s - barrierAlpha a s := le_trans (by positivity) hAα
  have h1 : 0 ≤ H s * ((A s - barrierAlpha a s) * x * deriv (barrierJ d a ζ s) x) := by positivity
  have hJs_low : -(((12 / d) * |a'| + (2 * a s / d + 4) * |ζ'|) * barrierJ d a ζ s x) ≤ Js := by
    linarith [(abs_le.mp hJs_bd).1]
  have hH'_low : -(|H' / H s| * H s) ≤ H' := by
    have h := (abs_le.mp (le_refl |H' / H s|)).1
    rw [abs_div, abs_of_pos hHpos] at h
    have : -|H'| ≤ H' := neg_abs_le H'
    have e : |H' / H s| * H s = |H'| := by
      rw [abs_div, abs_of_pos hHpos, div_mul_cancel₀ _ hHpos.ne']
    linarith
  have hε_low : -|ε s| ≤ -ε s := by linarith [le_abs_self (ε s)]
  have halg : H' * barrierJ d a ζ s x + H s * Js -
        d * (H s * deriv (deriv (barrierJ d a ζ s)) x) +
        A s * x * (H s * deriv (barrierJ d a ζ s) x) +
        (A s - ε s) * (H s * barrierJ d a ζ s x) =
      -(H s) * (d * deriv (deriv (barrierJ d a ζ s)) x -
        barrierAlpha a s * x * deriv (barrierJ d a ζ s) x -
        barrierAlpha a s * barrierJ d a ζ s x) +
      H s * ((A s - barrierAlpha a s) * x * deriv (barrierJ d a ζ s) x) +
      ((A s - barrierAlpha a s - ε s) * H s + H') * barrierJ d a ζ s x + H s * Js := by ring
  rw [halg, hode, mul_zero, zero_add]
  have hcoef : 0 ≤ (A s - barrierAlpha a s - ε s) * H s + H' -
      H s * ((12 / d) * |a'| + (2 * a s / d + 4) * |ζ'|) := by
    have hterm : (1 / (2 * a s) - |H' / H s| - |ε s| -
        ((12 / d) * |a'| + (2 * a s / d + 4) * |ζ'|)) * H s ≥ 0 := by
      apply mul_nonneg _ hHpos.le
      linarith
    nlinarith
  have hlast : H s * Js ≥ -(H s * (((12 / d) * |a'| + (2 * a s / d + 4) * |ζ'|) *
      barrierJ d a ζ s x)) := by
    have := mul_le_mul_of_nonneg_left hJs_low hHpos.le
    linarith
  nlinarith

/-- **Pointwise weighted bound on `J(s, x)`** (for all `0 < d ≤ k`, `a s ≥ 1`, `0 ≤ x ≤ ζ s ≤ 2`):
`coldWeight a k s x * J(s, x) ≤ exp (2 / d) * coldWeight a k s (ζ s)`. -/
theorem barrierJ_weighted_le {d k : ℝ} {a ζ : ℝ → ℝ} {s x : ℝ}
    (hd : 0 < d) (hdk : d ≤ k) (ha1 : 1 ≤ a s) (hζhi : ζ s ≤ 2)
    (hx0 : 0 ≤ x) (hxζ : x ≤ ζ s) (hζ0 : 0 < ζ s) :
    coldWeight a k s x * barrierJ d a ζ s x ≤
      Real.exp (2 / d) * coldWeight a k s (ζ s) := by
  have hk : 0 < k := lt_of_lt_of_le hd hdk
  have ha0 : 0 < a s := by linarith
  set α := barrierAlpha a s with hα
  unfold barrierJ barrierI coldWeight
  have hGmono : barrierG d α x ≤ barrierG d α (ζ s) := barrierG_mono hxζ
  have hGζpos : 0 < barrierG d α (ζ s) := barrierG_pos hζ0
  have hGrat : barrierG d α x / barrierG d α (ζ s) ≤ 1 := (div_le_one hGζpos).mpr hGmono
  have hExp_eq : Real.exp (-(a s * x ^ 2 / (2 * k))) *
      (Real.exp (α * x ^ 2 / (2 * d)) * barrierG d α x /
        (Real.exp (α * (ζ s) ^ 2 / (2 * d)) * barrierG d α (ζ s))) =
      Real.exp ((α / (2 * d) - a s / (2 * k)) * (x ^ 2 - (ζ s) ^ 2)) *
        Real.exp (-(a s * (ζ s) ^ 2 / (2 * k))) * (barrierG d α x / barrierG d α (ζ s)) := by
    have he : Real.exp (-(a s * x ^ 2 / (2 * k))) * Real.exp (α * x ^ 2 / (2 * d)) /
        Real.exp (α * (ζ s) ^ 2 / (2 * d)) =
        Real.exp ((α / (2 * d) - a s / (2 * k)) * (x ^ 2 - (ζ s) ^ 2)) *
          Real.exp (-(a s * (ζ s) ^ 2 / (2 * k))) := by
      rw [← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
      congr 1
      field_simp
      ring
    calc Real.exp (-(a s * x ^ 2 / (2 * k))) *
          (Real.exp (α * x ^ 2 / (2 * d)) * barrierG d α x /
            (Real.exp (α * (ζ s) ^ 2 / (2 * d)) * barrierG d α (ζ s)))
        = (Real.exp (-(a s * x ^ 2 / (2 * k))) * Real.exp (α * x ^ 2 / (2 * d)) /
            Real.exp (α * (ζ s) ^ 2 / (2 * d))) * (barrierG d α x / barrierG d α (ζ s)) := by ring
      _ = _ := by rw [he]
  rw [hExp_eq]
  have hdiff_le : (α / (2 * d) - a s / (2 * k)) * (x ^ 2 - (ζ s) ^ 2) ≤ 2 / d := by
    have hx2_le : x ^ 2 - (ζ s) ^ 2 ≤ 0 := by nlinarith
    have hx2_ge : -4 ≤ x ^ 2 - (ζ s) ^ 2 := by nlinarith
    have hsplit : α / (2 * d) - a s / (2 * k) =
        a s * (1 / (2 * d) - 1 / (2 * k)) - 1 / (2 * d * a s) := by
      rw [hα, barrierAlpha]
      field_simp
      ring
    rw [hsplit]
    have hdk_nn : 0 ≤ a s * (1 / (2 * d) - 1 / (2 * k)) := by
      apply mul_nonneg ha0.le
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have h1 : a s * (1 / (2 * d) - 1 / (2 * k)) * (x ^ 2 - (ζ s) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hdk_nn hx2_le
    have h2 : -(1 / (2 * d * a s) * (x ^ 2 - (ζ s) ^ 2)) ≤ 2 / d := by
      have h3 : -(x ^ 2 - (ζ s) ^ 2) ≤ 4 := by linarith
      have h4 : 1 / (2 * d * a s) ≤ 1 / (2 * d) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h5 : 0 ≤ -(x ^ 2 - (ζ s) ^ 2) := by linarith
      calc -(1 / (2 * d * a s) * (x ^ 2 - (ζ s) ^ 2))
          = 1 / (2 * d * a s) * (-(x ^ 2 - (ζ s) ^ 2)) := by ring
        _ ≤ 1 / (2 * d) * 4 := mul_le_mul h4 h3 h5 (by positivity)
        _ = 2 / d := by field_simp; ring
    linarith
  have hexp_le := Real.exp_le_exp.mpr hdiff_le
  have hprod_nn : 0 ≤ Real.exp ((α / (2 * d) - a s / (2 * k)) * (x ^ 2 - (ζ s) ^ 2)) *
      Real.exp (-(a s * (ζ s) ^ 2 / (2 * k))) := by positivity
  calc Real.exp ((α / (2 * d) - a s / (2 * k)) * (x ^ 2 - (ζ s) ^ 2)) *
        Real.exp (-(a s * (ζ s) ^ 2 / (2 * k))) * (barrierG d α x / barrierG d α (ζ s))
      ≤ Real.exp ((α / (2 * d) - a s / (2 * k)) * (x ^ 2 - (ζ s) ^ 2)) *
          Real.exp (-(a s * (ζ s) ^ 2 / (2 * k))) * 1 :=
        mul_le_mul_of_nonneg_left hGrat hprod_nn
    _ = Real.exp ((α / (2 * d) - a s / (2 * k)) * (x ^ 2 - (ζ s) ^ 2)) *
          Real.exp (-(a s * (ζ s) ^ 2 / (2 * k))) := mul_one _
    _ ≤ Real.exp (2 / d) * Real.exp (-(a s * (ζ s) ^ 2 / (2 * k))) :=
        mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le

/-- **Weighted `L¹` bound on `J(s, ·)`**:
`∫_0^{ζ(s)} m_k(s, x) J(s, x) dx ≤ 2 exp (2 / d) m_k(s, ζ(s))`. -/
theorem barrierJ_L1_le {d k : ℝ} {a ζ : ℝ → ℝ} {s : ℝ}
    (hd : 0 < d) (hdk : d ≤ k) (ha1 : 1 ≤ a s) (hζ0 : 0 < ζ s) (hζhi : ζ s ≤ 2) :
    (∫ x in (0 : ℝ)..ζ s, coldWeight a k s x * barrierJ d a ζ s x) ≤
      2 * Real.exp (2 / d) * coldWeight a k s (ζ s) := by
  have hcont : Continuous (fun x => coldWeight a k s x * barrierJ d a ζ s x) := by
    have h1 := coldWeight_continuous_x a k s
    have h2 : Continuous (barrierJ d a ζ s) := by
      unfold barrierJ
      exact ((barrierI_continuous d).comp (continuous_const.prodMk continuous_id)).div_const _
    exact h1.mul h2
  have hmono := intervalIntegral.integral_mono_on hζ0.le (hcont.intervalIntegrable 0 (ζ s))
    (intervalIntegrable_const (μ := volume) (c := Real.exp (2 / d) * coldWeight a k s (ζ s)))
    fun x hx => barrierJ_weighted_le hd hdk ha1 hζhi hx.1 hx.2 hζ0
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  calc ∫ x in (0 : ℝ)..ζ s, coldWeight a k s x * barrierJ d a ζ s x
      ≤ ζ s * (Real.exp (2 / d) * coldWeight a k s (ζ s)) := hmono
    _ ≤ 2 * (Real.exp (2 / d) * coldWeight a k s (ζ s)) :=
        mul_le_mul_of_nonneg_right hζhi (mul_nonneg (Real.exp_pos _).le (coldWeight_pos a k s _).le)
    _ = 2 * Real.exp (2 / d) * coldWeight a k s (ζ s) := by ring

end ThermoBlowup.GradTransport
