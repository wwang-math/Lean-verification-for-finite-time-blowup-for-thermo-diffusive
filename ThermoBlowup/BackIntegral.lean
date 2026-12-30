/-
# Backward integrals on a half-line

For an exponent `K` with `K' = k`, `k ≥ 0` on `[R, ∞)` and `K → ∞`, the backward integral

  `back K g x = e^{K(x)} ∫_x^∞ e^{-K(t)} g(t) dt`

is the bounded solution of `y' = ky - g` on `[R, ∞)`. This file proves:

* the kernel inequality `hotv3:kernelinequality`: if `|g| ≤ Gk` on `[x, ∞)` then
  `|back K g x| ≤ G` (`BackKernel.abs_back_le`);
* the derivative formula `(back K g)' = k · back K g - g` (`BackKernel.hasDerivAt_back`);
* uniqueness: every bounded solution of `y' = ky - g` on `[x, ∞)` equals `back K g`
  (`BackKernel.back_unique`);
* the Gaussian kernel `K = ax²/2` (`backKernel_gauss`), for which the kernel inequality is the
  Gaussian bound `hotv3:Gaussianbound`, and kernels `K = ∫_R^x k` with `k ≥ c > 0`.

These are the tools of Steps 2 and 3 of Lemma `hotv3:construction` (the fuel Riccati map and the
temperature map are both backward integrals).
-/
import ThermoBlowup.RealCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-- `back K g x = e^{K(x)} ∫_x^∞ e^{-K(t)} g(t) dt`. -/
noncomputable def back (K g : ℝ → ℝ) (x : ℝ) : ℝ := exp (K x) * ∫ t in Ioi x, exp (-K t) * g t

/-- Hypotheses on the exponent: `K' = k` everywhere, `k ≥ 0` on `[R, ∞)`, `K → ∞`. -/
structure BackKernel (R : ℝ) (K k : ℝ → ℝ) : Prop where
  hK : ∀ x, HasDerivAt K (k x) x
  nonneg : ∀ x ≥ R, 0 ≤ k x
  tendsto : Tendsto K atTop atTop

/-- A continuous function integrable on `(R, ∞)` is integrable on every `(x, ∞)`. -/
lemma integrableOn_Ioi_of_continuous {h : ℝ → ℝ} (hc : Continuous h) {R : ℝ}
    (hR : IntegrableOn h (Ioi R)) (x : ℝ) : IntegrableOn h (Ioi x) := by
  rcases le_total R x with hx | hx
  · exact hR.mono_set (Ioi_subset_Ioi hx)
  · rw [← Ioc_union_Ioi_eq_Ioi hx]
    exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union hR

/-- The derivative of a tail integral: `d/dx ∫_x^∞ h = -h(x)`. -/
lemma hasDerivAt_tail {h : ℝ → ℝ} (hc : Continuous h) (hint : ∀ x, IntegrableOn h (Ioi x))
    (x : ℝ) : HasDerivAt (fun y => ∫ t in Ioi y, h t) (-h x) x := by
  have e : (fun y => ∫ t in Ioi y, h t) = fun y => (∫ t in Ioi x, h t) - ∫ t in x..y, h t := by
    funext y
    have := intervalIntegral.integral_interval_add_Ioi' (hc.intervalIntegrable x y) (hint y)
    linarith
  rw [e]
  exact (hc.integral_hasStrictDerivAt x x).hasDerivAt.const_sub _

namespace BackKernel

variable {R : ℝ} {K k : ℝ → ℝ}

lemma continuous_K (hB : BackKernel R K k) : Continuous K :=
  continuous_iff_continuousAt.mpr fun t => (hB.hK t).continuousAt

lemma tendsto_exp_neg (hB : BackKernel R K k) : Tendsto (fun t => exp (-K t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hB.tendsto)

lemma hasDerivAt_negexp (hB : BackKernel R K k) (t : ℝ) :
    HasDerivAt (fun t => -exp (-K t)) (k t * exp (-K t)) t := by
  have := ((hB.hK t).fun_neg.exp).fun_neg
  refine this.congr_deriv ?_
  ring

lemma tendsto_negexp (hB : BackKernel R K k) :
    Tendsto (fun t => -exp (-K t)) atTop (𝓝 0) := by
  simpa using hB.tendsto_exp_neg.neg

lemma integrableOn_kexp (hB : BackKernel R K k) {x : ℝ} (hx : R ≤ x) :
    IntegrableOn (fun t => k t * exp (-K t)) (Ioi x) :=
  integrableOn_Ioi_deriv_of_nonneg' (g := fun t => -exp (-K t)) (l := 0)
    (fun t _ => hB.hasDerivAt_negexp t)
    (fun t ht => mul_nonneg (hB.nonneg t (hx.trans ht.out.le)) (exp_pos _).le)
    hB.tendsto_negexp

/-- `∫_x^∞ k e^{-K} = e^{-K(x)}`. -/
lemma integral_kexp (hB : BackKernel R K k) {x : ℝ} (hx : R ≤ x) :
    ∫ t in Ioi x, k t * exp (-K t) = exp (-K x) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun t => -exp (-K t)) (m := 0)
    (fun t _ => hB.hasDerivAt_negexp t) (hB.integrableOn_kexp hx) hB.tendsto_negexp]
  ring

/-- Integrability of `e^{-K}g` on `(x, ∞)` when `|g| ≤ Gk` on `[R, ∞)`. -/
lemma integrableOn_back (hB : BackKernel R K k) {g : ℝ → ℝ} (hg : ContinuousOn g (Ici R))
    {G : ℝ} (hG : ∀ t ≥ R, |g t| ≤ G * k t) {x : ℝ} (hx : R ≤ x) :
    IntegrableOn (fun t => exp (-K t) * g t) (Ioi x) := by
  refine Integrable.mono' ((hB.integrableOn_kexp hx).const_mul G) ?_ ?_
  · have : ContinuousOn (fun t => exp (-K t) * g t) (Ioi x) :=
      (hB.continuous_K.neg.rexp.continuousOn).mul (hg.mono (Ioi_subset_Ici hx))
    exact this.aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have htR : R ≤ t := hx.trans ht.out.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    calc exp (-K t) * |g t| ≤ exp (-K t) * (G * k t) :=
          mul_le_mul_of_nonneg_left (hG t htR) (exp_pos _).le
      _ = G * (k t * exp (-K t)) := by ring

/-- **The kernel inequality** `hotv3:kernelinequality`: if `|g| ≤ Gk` on `[x, ∞)`, then
`|back K g x| ≤ G`. -/
lemma abs_back_le (hB : BackKernel R K k) {g : ℝ → ℝ} {x G : ℝ} (hx : R ≤ x)
    (hb : ∀ t ≥ x, |g t| ≤ G * k t) : |back K g x| ≤ G := by
  unfold back
  have h1 : ‖∫ t in Ioi x, exp (-K t) * g t‖ ≤ ∫ t in Ioi x, G * (k t * exp (-K t)) := by
    refine norm_integral_le_of_norm_le ((hB.integrableOn_kexp hx).const_mul G) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    calc exp (-K t) * |g t| ≤ exp (-K t) * (G * k t) :=
          mul_le_mul_of_nonneg_left (hb t ht.out.le) (exp_pos _).le
      _ = G * (k t * exp (-K t)) := by ring
  rw [MeasureTheory.integral_const_mul, hB.integral_kexp hx, Real.norm_eq_abs] at h1
  rw [abs_mul, abs_of_pos (exp_pos _)]
  calc exp (K x) * |∫ t in Ioi x, exp (-K t) * g t| ≤ exp (K x) * (G * exp (-K x)) :=
        mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    _ = G := by rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- `back K g ≥ 0` when `g ≥ 0` on `(x, ∞)`. -/
lemma back_nonneg {g : ℝ → ℝ} {x : ℝ} (hg : ∀ t > x, 0 ≤ g t) : 0 ≤ back K g x := by
  unfold back
  apply mul_nonneg (exp_pos _).le
  exact setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (exp_pos _).le (hg t ht)

/-- **The derivative formula**: `(back K g)' = k · back K g - g`. -/
lemma hasDerivAt_back (hB : BackKernel R K k) {g : ℝ → ℝ} (hg : Continuous g)
    (hint : IntegrableOn (fun t => exp (-K t) * g t) (Ioi R)) (x : ℝ) :
    HasDerivAt (back K g) (k x * back K g x - g x) x := by
  have hc : Continuous fun t => exp (-K t) * g t := (hB.continuous_K.neg.rexp).mul hg
  have ht := hasDerivAt_tail hc (integrableOn_Ioi_of_continuous hc hint) x
  have h := ((hB.hK x).exp).fun_mul ht
  unfold back
  refine h.congr_deriv ?_
  have e : exp (K x) * exp (-K x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  linear_combination (-(g x)) * e

lemma continuous_back (hB : BackKernel R K k) {g : ℝ → ℝ} (hg : Continuous g)
    (hint : IntegrableOn (fun t => exp (-K t) * g t) (Ioi R)) : Continuous (back K g) :=
  continuous_iff_continuousAt.mpr fun x => (hB.hasDerivAt_back hg hint x).continuousAt

/-- **Uniqueness of bounded solutions**: a bounded solution of `y' = ky - g` on `[x, ∞)` is
`back K g` at `x`. -/
lemma back_unique (hB : BackKernel R K k) {g σ : ℝ → ℝ} {x : ℝ}
    (hint : IntegrableOn (fun t => exp (-K t) * g t) (Ioi x))
    (hσ : ∀ t ≥ x, HasDerivAt σ (k t * σ t - g t) t) {B : ℝ} (hbdd : ∀ t ≥ x, |σ t| ≤ B) :
    σ x = back K g x := by
  have hΦ : ∀ t ∈ Ici x, HasDerivAt (fun t => exp (-K t) * σ t) (-(exp (-K t) * g t)) t := by
    intro t ht
    have h := ((hB.hK t).fun_neg.exp).fun_mul (hσ t ht)
    refine h.congr_deriv ?_
    ring
  have hlim : Tendsto (fun t => exp (-K t) * σ t) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t => B * exp (-K t)) atTop (𝓝 0) := by
      simpa using hB.tendsto_exp_neg.const_mul B
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop x] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    calc exp (-K t) * |σ t| ≤ exp (-K t) * B :=
          mul_le_mul_of_nonneg_left (hbdd t ht) (exp_pos _).le
      _ = B * exp (-K t) := by ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hΦ hint.neg hlim
  rw [MeasureTheory.integral_neg] at h
  unfold back
  have e : exp (-K x) * σ x = ∫ t in Ioi x, exp (-K t) * g t := by linarith
  rw [← e, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

/-- Linearity: `back K g₁ - back K g₂ = back K (g₁ - g₂)`. -/
lemma back_sub {g₁ g₂ : ℝ → ℝ} {x : ℝ}
    (h1 : IntegrableOn (fun t => exp (-K t) * g₁ t) (Ioi x))
    (h2 : IntegrableOn (fun t => exp (-K t) * g₂ t) (Ioi x)) :
    back K g₁ x - back K g₂ x = back K (fun t => g₁ t - g₂ t) x := by
  unfold back
  rw [← mul_sub, ← integral_sub h1 h2]
  have : (fun t => exp (-K t) * g₁ t - exp (-K t) * g₂ t) =
      fun t => exp (-K t) * (g₁ t - g₂ t) := by
    funext t; ring
  rw [this]

end BackKernel

/-- The Gaussian kernel `K = ax²/2`, `k = ax`. -/
lemma backKernel_gauss {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    BackKernel R (fun x => a * x ^ 2 / 2) (fun x => a * x) where
  hK x := by
    have := ((hasDerivAt_pow 2 x).const_mul a).div_const 2
    refine this.congr_deriv ?_
    push_cast; ring
  nonneg x hx := mul_nonneg ha.le (hR.trans hx)
  tendsto := by
    have : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    exact (this.const_mul_atTop ha).atTop_div_const (by norm_num)

/-- A kernel `K = ∫_R^x k` with `k` continuous and `k ≥ c > 0` on `[R, ∞)`. -/
lemma backKernel_of_integral {R c : ℝ} {k : ℝ → ℝ} (hk : Continuous k) (hc : 0 < c)
    (hkc : ∀ x ≥ R, c ≤ k x) : BackKernel R (fun x => ∫ t in R..x, k t) k where
  hK x := (hk.integral_hasStrictDerivAt R x).hasDerivAt
  nonneg x hx := hc.le.trans (hkc x hx)
  tendsto := by
    have hlin : Tendsto (fun x : ℝ => c * (x - R)) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-R) tendsto_id).const_mul_atTop hc
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop R] with x hx
    have h := intervalIntegral.integral_mono_on hx
      (intervalIntegrable_const : IntervalIntegrable (fun _ => c) volume R x)
      (hk.intervalIntegrable R x) (fun t ht => hkc t ht.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith

end ThermoBlowup
