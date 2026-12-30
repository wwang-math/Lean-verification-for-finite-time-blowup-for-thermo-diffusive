/-
Copyright (c) 2026. All rights reserved.

# The backward Riccati fixed point, abstract form

For a rate `q` and a forcing `f`, continuous on `[X₀, ∞)` with `Re q(x) ≥ 2κx` and
`|f| ≤ F`, `2F ≤ κ²X₀²`, the backward operator

`(Te)(x) = ∫_x^∞ exp(-∫_x^t (q - e)) f(t) dt`

maps the ball `‖e‖ ≤ F/(κX₀)` of `C_b([X₀, ∞))` into itself (`|Te(x)| ≤ F/(κx)`) with Lipschitz
constant `F/(κX₀)² ≤ 1/2`, and its fixed point solves `e' = (q - e)e - f` on `(X₀, ∞)`
(`riccati_fixed_point`). Outside `[X₀, ∞)` the data are frozen at `X₀`, so nothing is assumed
there. This is the construction of `RecessiveConstruct.lean` without the sector hypothesis; it
gives the recessive solutions of `dg'' + axg' = λg` for every `λ` with `16d|λ| ≤ a²X₀²`
(`recessive_exists_low`), in particular in the low annulus and the central pocket, where `λ`
is close to `-a`.
-/
import ThermoBlowup.OuterHolomorphy

open Real Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace ThermoBlowup

section Abstract

variable {q f : ℝ → ℂ} {X₀ κ F : ℝ}

/-- The phase `Φ_e(y) = ∫_{X₀}^y (q̃ - ê)`, `q̃(s) = q(max X₀ s)`. -/
noncomputable def fpPhi (q : ℝ → ℂ) {X₀ : ℝ} (e : Ici X₀ →ᵇ ℂ) (y : ℝ) : ℂ :=
  ∫ s in X₀..y, (q (max X₀ s) - recExt e s)

/-- The operator `(Te)(x) = ∫_{(x,∞)} e^{Φ(x) - Φ(t)} f̃(t) dt`. -/
noncomputable def fpT (q f : ℝ → ℂ) {X₀ : ℝ} (e : Ici X₀ →ᵇ ℂ) (x : ℝ) : ℂ :=
  ∫ t in Ioi x, Complex.exp (fpPhi q e x - fpPhi q e t) * f (max X₀ t)

lemma clamp_continuous {g : ℝ → ℂ} (hg : ContinuousOn g (Ici X₀)) :
    Continuous fun s => g (max X₀ s) :=
  hg.comp_continuous (continuous_const.max continuous_id) fun s => le_max_left X₀ s

lemma fpPhi_hasDerivAt (hqc : ContinuousOn q (Ici X₀)) (e : Ici X₀ →ᵇ ℂ) (y : ℝ) :
    HasDerivAt (fpPhi q e) (q (max X₀ y) - recExt e y) y := by
  have hc : Continuous fun s => q (max X₀ s) - recExt e s :=
    (clamp_continuous hqc).sub (recExt_continuous e)
  exact (hc.integral_hasStrictDerivAt X₀ y).hasDerivAt

lemma fpPhi_continuous (hqc : ContinuousOn q (Ici X₀)) (e : Ici X₀ →ᵇ ℂ) :
    Continuous (fpPhi q e) :=
  continuous_iff_continuousAt.mpr fun y => (fpPhi_hasDerivAt hqc e y).continuousAt

/-- **The rate**: `Re(Φ(t) - Φ(x)) ≥ κx(t - x)` for `X₀ ≤ x ≤ t`. -/
lemma fpPhi_re_lower (hX₀ : 0 < X₀) (hκ : 0 < κ) (hsmall : 2 * F ≤ κ ^ 2 * X₀ ^ 2)
    (hqc : ContinuousOn q (Ici X₀)) (hq : ∀ x, X₀ ≤ x → 2 * κ * x ≤ (q x).re)
    (e : Ici X₀ →ᵇ ℂ) (he : ‖e‖ ≤ F / (κ * X₀)) {x t : ℝ} (hx : X₀ ≤ x) (hxt : x ≤ t) :
    κ * x * (t - x) ≤ (fpPhi q e t - fpPhi q e x).re := by
  have hc : Continuous fun s => q (max X₀ s) - recExt e s :=
    (clamp_continuous hqc).sub (recExt_continuous e)
  have hsplit : fpPhi q e t - fpPhi q e x = ∫ s in x..t, (q (max X₀ s) - recExt e s) := by
    unfold fpPhi
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  rw [hsplit]
  have hre : (∫ s in x..t, (q (max X₀ s) - recExt e s)).re =
      ∫ s in x..t, (q (max X₀ s) - recExt e s).re := by
    have := Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) x t)
    simpa using this.symm
  rw [hre]
  have hFX : F / (κ * X₀) ≤ κ * X₀ := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hlow : ∀ s ∈ Icc x t, κ * x ≤ (q (max X₀ s) - recExt e s).re := by
    intro s hs
    have hXs : X₀ ≤ s := hx.trans hs.1
    rw [max_eq_right hXs]
    have hqs := hq s hXs
    have he' := (recExt_norm_le e s).trans he
    have hre' := Complex.re_le_norm (recExt e s)
    rw [Complex.sub_re]
    have h1 : κ * X₀ ≤ κ * x := mul_le_mul_of_nonneg_left hx hκ.le
    have h2 : κ * x ≤ κ * s := mul_le_mul_of_nonneg_left hs.1 hκ.le
    linarith
  have := intervalIntegral.integral_mono_on hxt (by simp)
    ((Complex.reCLM.continuous.comp hc).intervalIntegrable (μ := volume) x t) hlow
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  simp only [Function.comp, Complex.reCLM_apply] at this
  linarith

lemma fpT_integrand_bound (hX₀ : 0 < X₀) (hκ : 0 < κ) (hsmall : 2 * F ≤ κ ^ 2 * X₀ ^ 2)
    (hqc : ContinuousOn q (Ici X₀)) (hq : ∀ x, X₀ ≤ x → 2 * κ * x ≤ (q x).re)
    (hf : ∀ x, X₀ ≤ x → ‖f x‖ ≤ F)
    (e : Ici X₀ →ᵇ ℂ) (he : ‖e‖ ≤ F / (κ * X₀)) {x t : ℝ} (hx : X₀ ≤ x) (hxt : x ≤ t) :
    ‖Complex.exp (fpPhi q e x - fpPhi q e t) * f (max X₀ t)‖ ≤
      F * Real.exp (-(κ * x * (t - x))) := by
  rw [norm_mul, Complex.norm_exp]
  have h1 := fpPhi_re_lower hX₀ hκ hsmall hqc hq e he hx hxt
  have h2 : (fpPhi q e x - fpPhi q e t).re ≤ -(κ * x * (t - x)) := by
    have : (fpPhi q e x - fpPhi q e t).re = -(fpPhi q e t - fpPhi q e x).re := by
      simp only [Complex.sub_re]; ring
    linarith
  have h3 := hf (max X₀ t) (le_max_left _ _)
  calc Real.exp ((fpPhi q e x - fpPhi q e t).re) * ‖f (max X₀ t)‖
      ≤ Real.exp (-(κ * x * (t - x))) * F :=
        mul_le_mul (Real.exp_le_exp.mpr h2) h3 (norm_nonneg _) (Real.exp_pos _).le
    _ = F * Real.exp (-(κ * x * (t - x))) := by ring

lemma fpT_integrand_continuous (hqc : ContinuousOn q (Ici X₀)) (hfc : ContinuousOn f (Ici X₀))
    (e : Ici X₀ →ᵇ ℂ) (x : ℝ) :
    Continuous fun t => Complex.exp (fpPhi q e x - fpPhi q e t) * f (max X₀ t) :=
  ((continuous_const.sub (fpPhi_continuous hqc e)).cexp).mul (clamp_continuous hfc)

lemma fpT_integrable (hX₀ : 0 < X₀) (hκ : 0 < κ) (hsmall : 2 * F ≤ κ ^ 2 * X₀ ^ 2)
    (hqc : ContinuousOn q (Ici X₀)) (hfc : ContinuousOn f (Ici X₀))
    (hq : ∀ x, X₀ ≤ x → 2 * κ * x ≤ (q x).re) (hf : ∀ x, X₀ ≤ x → ‖f x‖ ≤ F)
    (e : Ici X₀ →ᵇ ℂ) (he : ‖e‖ ≤ F / (κ * X₀)) {x : ℝ} (hx : X₀ ≤ x) :
    IntegrableOn (fun t => Complex.exp (fpPhi q e x - fpPhi q e t) * f (max X₀ t)) (Ioi x) := by
  have hk : 0 < κ * x := mul_pos hκ (by linarith)
  obtain ⟨hint, -⟩ := integral_exp_shift (x := x) hk
  refine Integrable.mono' (hint.const_mul F)
    (fpT_integrand_continuous hqc hfc e x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact fpT_integrand_bound hX₀ hκ hsmall hqc hq hf e he hx (le_of_lt ht)

/-- `|Te(x)| ≤ F/(κx)`. -/
lemma fpT_norm_le (hX₀ : 0 < X₀) (hκ : 0 < κ) (hsmall : 2 * F ≤ κ ^ 2 * X₀ ^ 2)
    (hqc : ContinuousOn q (Ici X₀)) (hq : ∀ x, X₀ ≤ x → 2 * κ * x ≤ (q x).re)
    (hf : ∀ x, X₀ ≤ x → ‖f x‖ ≤ F)
    (e : Ici X₀ →ᵇ ℂ) (he : ‖e‖ ≤ F / (κ * X₀)) {x : ℝ} (hx : X₀ ≤ x) :
    ‖fpT q f e x‖ ≤ F / (κ * x) := by
  have hk : 0 < κ * x := mul_pos hκ (by linarith)
  obtain ⟨hint, hval⟩ := integral_exp_shift (x := x) hk
  unfold fpT
  calc ‖∫ t in Ioi x, Complex.exp (fpPhi q e x - fpPhi q e t) * f (max X₀ t)‖
      ≤ ∫ t in Ioi x, F * Real.exp (-(κ * x * (t - x))) := by
        apply norm_integral_le_of_norm_le (hint.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact fpT_integrand_bound hX₀ hκ hsmall hqc hq hf e he hx (le_of_lt ht)
    _ = F * (1 / (κ * x)) := by rw [integral_const_mul, hval]
    _ = F / (κ * x) := by ring

/-- **The Lipschitz bound**: `|Te₁(x) - Te₂(x)| ≤ dist(e₁, e₂)F/(κx)²`. -/
lemma fpT_lipschitz (hX₀ : 0 < X₀) (hκ : 0 < κ) (hsmall : 2 * F ≤ κ ^ 2 * X₀ ^ 2)
    (hqc : ContinuousOn q (Ici X₀)) (hfc : ContinuousOn f (Ici X₀))
    (hq : ∀ x, X₀ ≤ x → 2 * κ * x ≤ (q x).re) (hf : ∀ x, X₀ ≤ x → ‖f x‖ ≤ F)
    (e₁ e₂ : Ici X₀ →ᵇ ℂ) (he₁ : ‖e₁‖ ≤ F / (κ * X₀)) (he₂ : ‖e₂‖ ≤ F / (κ * X₀)) {x : ℝ}
    (hx : X₀ ≤ x) :
    ‖fpT q f e₁ x - fpT q f e₂ x‖ ≤ dist e₁ e₂ * F / (κ * x) ^ 2 := by
  have hk : 0 < κ * x := mul_pos hκ (by linarith)
  obtain ⟨hint, hval⟩ := integral_lin_exp_shift (x := x) hk
  have hc : ∀ (e : Ici X₀ →ᵇ ℂ), Continuous fun s => q (max X₀ s) - recExt e s := fun e =>
    (clamp_continuous hqc).sub (recExt_continuous e)
  unfold fpT
  rw [← integral_sub (fpT_integrable hX₀ hκ hsmall hqc hfc hq hf e₁ he₁ hx)
    (fpT_integrable hX₀ hκ hsmall hqc hfc hq hf e₂ he₂ hx)]
  calc ‖∫ t in Ioi x, (Complex.exp (fpPhi q e₁ x - fpPhi q e₁ t) * f (max X₀ t) -
        Complex.exp (fpPhi q e₂ x - fpPhi q e₂ t) * f (max X₀ t))‖
      ≤ ∫ t in Ioi x, dist e₁ e₂ * F * ((t - x) * Real.exp (-(κ * x * (t - x)))) := by
        apply norm_integral_le_of_norm_le (hint.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hxt : x ≤ t := le_of_lt ht
        rw [← sub_mul, norm_mul]
        have hα : ∀ (e : Ici X₀ →ᵇ ℂ), ‖e‖ ≤ F / (κ * X₀) →
            (fpPhi q e x - fpPhi q e t).re ≤ -(κ * x * (t - x)) := by
          intro e he
          have h1 := fpPhi_re_lower hX₀ hκ hsmall hqc hq e he hx hxt
          have : (fpPhi q e x - fpPhi q e t).re = -(fpPhi q e t - fpPhi q e x).re := by
            simp only [Complex.sub_re]; ring
          linarith
        have hdiff : (fpPhi q e₁ x - fpPhi q e₁ t) - (fpPhi q e₂ x - fpPhi q e₂ t) =
            ∫ s in x..t, (recExt e₁ s - recExt e₂ s) := by
          unfold fpPhi
          rw [intervalIntegral.integral_interval_sub_left ((hc e₁).intervalIntegrable _ _)
            ((hc e₁).intervalIntegrable _ _),
            intervalIntegral.integral_interval_sub_left ((hc e₂).intervalIntegrable _ _)
            ((hc e₂).intervalIntegrable _ _)]
          rw [← intervalIntegral.integral_sub ((hc e₁).intervalIntegrable _ _)
            ((hc e₂).intervalIntegrable _ _), intervalIntegral.integral_symm x t,
            ← intervalIntegral.integral_neg]
          congr 1; funext s; ring
        have hdn : ‖(fpPhi q e₁ x - fpPhi q e₁ t) - (fpPhi q e₂ x - fpPhi q e₂ t)‖
            ≤ dist e₁ e₂ * (t - x) := by
          rw [hdiff]
          have := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := x) (b := t) (C := dist e₁ e₂) (f := fun s => recExt e₁ s - recExt e₂ s)
            (fun s _ => recExt_dist e₁ e₂ s)
          rwa [abs_of_nonneg (by linarith)] at this
        have hexp := norm_cexp_sub_cexp_le (hα e₁ he₁) (hα e₂ he₂)
        have hfb := hf (max X₀ t) (le_max_left _ _)
        calc ‖Complex.exp (fpPhi q e₁ x - fpPhi q e₁ t) -
              Complex.exp (fpPhi q e₂ x - fpPhi q e₂ t)‖ * ‖f (max X₀ t)‖
            ≤ (dist e₁ e₂ * (t - x) * Real.exp (-(κ * x * (t - x)))) * F :=
              mul_le_mul (hexp.trans (mul_le_mul_of_nonneg_right hdn (Real.exp_pos _).le)) hfb
                (norm_nonneg _) (by have := dist_nonneg (x := e₁) (y := e₂)
                                    have : 0 ≤ t - x := by linarith
                                    positivity)
          _ = dist e₁ e₂ * F * ((t - x) * Real.exp (-(κ * x * (t - x)))) := by ring
    _ = dist e₁ e₂ * F * (1 / (κ * x) ^ 2) := by rw [integral_const_mul, hval]
    _ = dist e₁ e₂ * F / (κ * x) ^ 2 := by ring

lemma fpPhi_self (e : Ici X₀ →ᵇ ℂ) : fpPhi q e X₀ = 0 := intervalIntegral.integral_same

lemma fpG_continuous (hqc : ContinuousOn q (Ici X₀)) (hfc : ContinuousOn f (Ici X₀))
    (e : Ici X₀ →ᵇ ℂ) :
    Continuous fun t => Complex.exp (-fpPhi q e t) * f (max X₀ t) :=
  ((fpPhi_continuous hqc e).neg.cexp).mul (clamp_continuous hfc)

/-- The FTC form of the operator. -/
lemma fpT_eq_ftc (hX₀ : 0 < X₀) (hκ : 0 < κ) (hsmall : 2 * F ≤ κ ^ 2 * X₀ ^ 2)
    (hqc : ContinuousOn q (Ici X₀)) (hfc : ContinuousOn f (Ici X₀))
    (hq : ∀ x, X₀ ≤ x → 2 * κ * x ≤ (q x).re) (hf : ∀ x, X₀ ≤ x → ‖f x‖ ≤ F)
    (e : Ici X₀ →ᵇ ℂ) (he : ‖e‖ ≤ F / (κ * X₀)) {x : ℝ} (hx : X₀ ≤ x) :
    fpT q f e x = Complex.exp (fpPhi q e x) *
      ((∫ t in Ioi X₀, Complex.exp (-fpPhi q e t) * f (max X₀ t)) -
        ∫ t in X₀..x, Complex.exp (-fpPhi q e t) * f (max X₀ t)) := by
  have hg : IntegrableOn (fun t => Complex.exp (-fpPhi q e t) * f (max X₀ t)) (Ioi X₀) := by
    have := fpT_integrable hX₀ hκ hsmall hqc hfc hq hf e he (le_refl X₀)
    simpa [fpPhi_self] using this
  have hsplit : (∫ t in Ioi X₀, Complex.exp (-fpPhi q e t) * f (max X₀ t)) -
      (∫ t in X₀..x, Complex.exp (-fpPhi q e t) * f (max X₀ t)) =
      ∫ t in Ioi x, Complex.exp (-fpPhi q e t) * f (max X₀ t) := by
    rw [← intervalIntegral.integral_Ioi_sub_Ioi hg hx]; ring
  rw [hsplit]
  unfold fpT
  rw [← integral_const_mul]
  congr 1; funext t
  rw [sub_eq_add_neg, Complex.exp_add]; ring

lemma fpFtc_hasDerivAt (hqc : ContinuousOn q (Ici X₀)) (hfc : ContinuousOn f (Ici X₀))
    (e : Ici X₀ →ᵇ ℂ) (K : ℂ) (x : ℝ) :
    HasDerivAt (fun x => Complex.exp (fpPhi q e x) *
        (K - ∫ t in X₀..x, Complex.exp (-fpPhi q e t) * f (max X₀ t)))
      ((q (max X₀ x) - recExt e x) * (Complex.exp (fpPhi q e x) *
        (K - ∫ t in X₀..x, Complex.exp (-fpPhi q e t) * f (max X₀ t))) - f (max X₀ x)) x := by
  have h1 := (fpPhi_hasDerivAt hqc e x).cexp
  have h2 := ((fpG_continuous hqc hfc e).integral_hasStrictDerivAt X₀ x).hasDerivAt
  have h3 := h1.mul (h2.const_sub K)
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have : Complex.exp (fpPhi q e x) * (-(Complex.exp (-fpPhi q e x) * f (max X₀ x))) =
      -f (max X₀ x) := by
    rw [mul_neg, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [this]; ring

lemma fpFtc_continuous (hqc : ContinuousOn q (Ici X₀)) (hfc : ContinuousOn f (Ici X₀))
    (e : Ici X₀ →ᵇ ℂ) (K : ℂ) :
    Continuous (fun x => Complex.exp (fpPhi q e x) *
        (K - ∫ t in X₀..x, Complex.exp (-fpPhi q e t) * f (max X₀ t))) :=
  continuous_iff_continuousAt.mpr fun x => (fpFtc_hasDerivAt hqc hfc e K x).continuousAt

/-- The operator as a bounded continuous function on `[X₀, ∞)`. -/
noncomputable def fpTb (hX₀ : 0 < X₀) (hκ : 0 < κ) (hsmall : 2 * F ≤ κ ^ 2 * X₀ ^ 2)
    (hqc : ContinuousOn q (Ici X₀)) (hfc : ContinuousOn f (Ici X₀))
    (hq : ∀ x, X₀ ≤ x → 2 * κ * x ≤ (q x).re) (hf : ∀ x, X₀ ≤ x → ‖f x‖ ≤ F)
    (e : Ici X₀ →ᵇ ℂ) (he : ‖e‖ ≤ F / (κ * X₀)) : Ici X₀ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : Ici X₀ => fpT q f e x)
    (((fpFtc_continuous hqc hfc e _).comp continuous_subtype_val).congr
      fun x => (fpT_eq_ftc hX₀ hκ hsmall hqc hfc hq hf e he x.2).symm)
    (F / (κ * X₀)) (fun x => (fpT_norm_le hX₀ hκ hsmall hqc hq hf e he x.2).trans
      (div_le_div_of_nonneg_left
        ((norm_nonneg _).trans (hf X₀ le_rfl)) (mul_pos hκ hX₀)
        (mul_le_mul_of_nonneg_left x.2 hκ.le)))

lemma fpTb_norm_le (hX₀ : 0 < X₀) (hκ : 0 < κ) (hsmall : 2 * F ≤ κ ^ 2 * X₀ ^ 2)
    (hqc : ContinuousOn q (Ici X₀)) (hfc : ContinuousOn f (Ici X₀))
    (hq : ∀ x, X₀ ≤ x → 2 * κ * x ≤ (q x).re) (hf : ∀ x, X₀ ≤ x → ‖f x‖ ≤ F)
    (e : Ici X₀ →ᵇ ℂ) (he : ‖e‖ ≤ F / (κ * X₀)) :
    ‖fpTb hX₀ hκ hsmall hqc hfc hq hf e he‖ ≤ F / (κ * X₀) := by
  have hF : 0 ≤ F := (norm_nonneg _).trans (hf X₀ le_rfl)
  exact (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x =>
    (fpT_norm_le hX₀ hκ hsmall hqc hq hf e he x.2).trans
      (div_le_div_of_nonneg_left hF (mul_pos hκ hX₀) (mul_le_mul_of_nonneg_left x.2 hκ.le))

/-- **The backward Riccati fixed point**: there is a continuous `E` with
`E' = (q - E)E - f` on `(X₀, ∞)`, `|E(x)| ≤ F/(κx)` on `[X₀, ∞)`, and the integral equation
`E(x) = ∫_x^∞ exp(-∫_x^t (q - E)) f(t) dt`. -/
theorem riccati_fixed_point (hX₀ : 0 < X₀) (hκ : 0 < κ) (hsmall : 2 * F ≤ κ ^ 2 * X₀ ^ 2)
    (hqc : ContinuousOn q (Ici X₀)) (hfc : ContinuousOn f (Ici X₀))
    (hq : ∀ x, X₀ ≤ x → 2 * κ * x ≤ (q x).re) (hf : ∀ x, X₀ ≤ x → ‖f x‖ ≤ F) :
    ∃ E : ℝ → ℂ, Continuous E ∧
      (∀ x, X₀ < x → HasDerivAt E ((q x - E x) * E x - f x) x) ∧
      (∀ x, X₀ ≤ x → ‖E x‖ ≤ F / (κ * x)) := by
  have hF : 0 ≤ F := (norm_nonneg _).trans (hf X₀ le_rfl)
  set B := Metric.closedBall (0 : Ici X₀ →ᵇ ℂ) (F / (κ * X₀)) with hB
  have hmem : ∀ e : B, ‖(e : Ici X₀ →ᵇ ℂ)‖ ≤ F / (κ * X₀) := fun e =>
    mem_closedBall_zero_iff.mp e.2
  let T : B → B := fun e => ⟨fpTb hX₀ hκ hsmall hqc hfc hq hf e.1 (hmem e),
    mem_closedBall_zero_iff.mpr (fpTb_norm_le hX₀ hκ hsmall hqc hfc hq hf e.1 (hmem e))⟩
  have hT : ContractingWith (1 / 2 : NNReal) T := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun e₁ e₂ => ?_
    rw [Subtype.dist_eq, Subtype.dist_eq]
    have hd0 := dist_nonneg (x := e₁.1) (y := e₂.1)
    have hK : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [hK]
    apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
    intro x
    rw [dist_eq_norm]
    show ‖fpT q f e₁.1 x - fpT q f e₂.1 x‖ ≤ 1 / 2 * dist e₁.1 e₂.1
    have hx0 : 0 < (x : ℝ) := lt_of_lt_of_le hX₀ x.2
    refine (fpT_lipschitz hX₀ hκ hsmall hqc hfc hq hf e₁.1 e₂.1 (hmem e₁) (hmem e₂) x.2).trans ?_
    have hkx : κ * X₀ ≤ κ * (x : ℝ) := mul_le_mul_of_nonneg_left x.2 hκ.le
    have hsq : (κ * X₀) ^ 2 ≤ (κ * (x : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hkx 2
    rw [div_le_iff₀ (by positivity)]
    have h2 : 2 * F ≤ (κ * (x : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty B := ⟨⟨0, Metric.mem_closedBall_self (by positivity)⟩⟩
  set e := ContractingWith.fixedPoint T hT with he_def
  have hfix : T e = e := ContractingWith.fixedPoint_isFixedPt hT
  have hfix' : ∀ x : Ici X₀, fpT q f e.1 x = e.1 x := by
    intro x
    have := congrArg (fun g : B => (g : Ici X₀ →ᵇ ℂ) x) hfix
    simpa [T, fpTb] using this
  refine ⟨recExt e.1, recExt_continuous e.1, ?_, ?_⟩
  · intro x hx
    set K := ∫ t in Ioi X₀, Complex.exp (-fpPhi q e.1 t) * f (max X₀ t)
    have hftc := fpFtc_hasDerivAt hqc hfc e.1 K x
    have heq : ∀ y, X₀ ≤ y → recExt e.1 y = Complex.exp (fpPhi q e.1 y) *
        (K - ∫ t in X₀..y, Complex.exp (-fpPhi q e.1 t) * f (max X₀ t)) := by
      intro y hy
      rw [recExt_of_ge e.1 hy, ← hfix' ⟨y, hy⟩]
      exact fpT_eq_ftc hX₀ hκ hsmall hqc hfc hq hf e.1 (hmem e) hy
    have hev : recExt e.1 =ᶠ[𝓝 x] fun y => Complex.exp (fpPhi q e.1 y) *
        (K - ∫ t in X₀..y, Complex.exp (-fpPhi q e.1 t) * f (max X₀ t)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using heq y (le_of_lt hy)
    refine (hftc.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [← heq x hx.le, max_eq_right hx.le]
  · intro x hx
    rw [recExt_of_ge e.1 hx, ← hfix' ⟨x, hx⟩]
    exact fpT_norm_le hX₀ hκ hsmall hqc hq hf e.1 (hmem e) hx

end Abstract

/-! ### The recessive solution for small `|λ|/a²` -/

/-- The recessive root `v₋ = (-ax - Q_d)/(2d)` of `dv² + axv = λ`. -/
noncomputable def rootVmd (a d : ℝ) (lam : ℂ) (x : ℝ) : ℂ :=
  (-((a * x : ℝ) : ℂ) - rootQ a d lam x) / (2 * d)

section Low

variable {a d X₀ : ℝ} {lam : ℂ}

/-- For `16d|λ| ≤ (aX₀)²` and `x ≥ X₀`: `Re W ≥ 3(ax)²/4`. -/
lemma rootW_re_low (hd : 0 < d) (hlam : 16 * d * ‖lam‖ ≤ (a * X₀) ^ 2) (hX₀ : 0 ≤ X₀) {x : ℝ}
    (hx : X₀ ≤ x) : 3 / 4 * (a * x) ^ 2 ≤ (rootW a d lam x).re := by
  have hre : (rootW a d lam x).re = (a * x) ^ 2 + 4 * d * lam.re := by
    unfold rootW
    rw [Complex.add_re, Complex.ofReal_re]
    congr 1
    simp [Complex.mul_re]
  rw [hre]
  have h1 := (abs_le.mp (Complex.abs_re_le_norm lam)).1
  have h2 : (a * X₀) ^ 2 ≤ (a * x) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX₀ hx 2) (sq_nonneg a)
  nlinarith

lemma rootQ_facts_low (hd : 0 < d) (hlam : 16 * d * ‖lam‖ ≤ (a * X₀) ^ 2) (hX₀ : 0 ≤ X₀)
    {x : ℝ} (hx : X₀ ≤ x) :
    rootQ a d lam x ^ 2 = rootW a d lam x ∧ ‖rootQ a d lam x‖ ^ 2 = ‖rootW a d lam x‖ ∧
      ‖rootQ a d lam x‖ / 2 ≤ (rootQ a d lam x).re ∧ |a * x| ≤ 2 * ‖rootQ a d lam x‖ := by
  have hre := rootW_re_low hd hlam hX₀ hx
  obtain ⟨h1, h2, h3⟩ := sqrt_sector (w := rootW a d lam x) (s := 0) (by norm_num)
    (by simp only [zero_mul, neg_zero]; nlinarith [sq_nonneg (a * x)])
  refine ⟨h1, h2, h3, ?_⟩
  have h2' : ‖rootQ a d lam x‖ ^ 2 = ‖rootW a d lam x‖ := h2
  have h4 : 3 / 4 * (a * x) ^ 2 ≤ ‖rootQ a d lam x‖ ^ 2 := by
    rw [h2']; exact hre.trans (Complex.re_le_norm _)
  have h5 : |a * x| ^ 2 ≤ (2 * ‖rootQ a d lam x‖) ^ 2 := by
    rw [sq_abs]; nlinarith [sq_nonneg (a * x)]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp h5

lemma rootW_slit_low (hd : 0 < d) (ha : 0 < a) (hlam : 16 * d * ‖lam‖ ≤ (a * X₀) ^ 2)
    (hX₀ : 0 < X₀) {x : ℝ} (hx : X₀ ≤ x) : rootW a d lam x ∈ Complex.slitPlane := by
  have hre := rootW_re_low hd hlam hX₀.le hx
  have : 0 < (a * x) ^ 2 := by have : 0 < x := by linarith
                               positivity
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))

lemma rootQ_hasDerivAt_low (hd : 0 < d) (ha : 0 < a) (hlam : 16 * d * ‖lam‖ ≤ (a * X₀) ^ 2)
    (hX₀ : 0 < X₀) {x : ℝ} (hx : X₀ ≤ x) :
    HasDerivAt (rootQ a d lam) (((a ^ 2 * x : ℝ) : ℂ) / rootQ a d lam x) x := by
  have hslit := rootW_slit_low (lam := lam) hd ha hlam hX₀ hx
  have hw0 : rootW a d lam x ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hwd : HasDerivAt (rootW a d lam) (((2 * a ^ 2 * x : ℝ) : ℂ)) x := by
    have h1 : HasDerivAt (fun x : ℝ => (a * x) ^ 2) (2 * a ^ 2 * x) x := by
      have := ((hasDerivAt_id' x).const_mul a).pow 2
      refine this.congr_deriv ?_
      simp; ring
    exact (h1.ofReal_comp).add_const (4 * d * lam)
  have hc : HasDerivAt (fun z : ℂ => z ^ (2⁻¹ : ℂ))
      ((2⁻¹ : ℂ) * rootW a d lam x ^ ((2⁻¹ : ℂ) - 1)) (rootW a d lam x) :=
    (Complex.hasStrictDerivAt_cpow_const hslit).hasDerivAt
  have h := hc.comp x hwd
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = rootW a d lam x ^ (2⁻¹ : ℂ) := ⟨_, rfl⟩
  obtain ⟨hsq, -, -, -⟩ := rootQ_facts_low (x := x) hd hlam hX₀.le hx
  have hsq' : Q ^ 2 = rootW a d lam x := by rw [hQdef]; exact hsq
  have hQ0 : Q ≠ 0 := by intro h0; apply hw0; rw [← hsq', h0]; ring
  have hrQ : rootQ a d lam x = Q := hQdef.symm
  rw [Complex.cpow_sub _ _ hw0, Complex.cpow_one, ← hQdef] at h
  rw [hrQ]
  refine h.congr_deriv ?_
  rw [← hsq']
  field_simp
  push_cast
  ring

lemma rootQ_ne_zero_low (hd : 0 < d) (ha : 0 < a) (hlam : 16 * d * ‖lam‖ ≤ (a * X₀) ^ 2)
    (hX₀ : 0 < X₀) {x : ℝ} (hx : X₀ ≤ x) : rootQ a d lam x ≠ 0 := by
  have hw0 : rootW a d lam x ≠ 0 :=
    Complex.slitPlane_ne_zero (rootW_slit_low (lam := lam) hd ha hlam hX₀ hx)
  obtain ⟨hsq, -, -, -⟩ := rootQ_facts_low (x := x) hd hlam hX₀.le hx
  intro h0; apply hw0; rw [← hsq, h0]; ring

lemma rootQ_continuousOn_low (hd : 0 < d) (ha : 0 < a) (hlam : 16 * d * ‖lam‖ ≤ (a * X₀) ^ 2)
    (hX₀ : 0 < X₀) : ContinuousOn (rootQ a d lam) (Ici X₀) := fun _x hx =>
  (rootQ_hasDerivAt_low hd ha hlam hX₀ hx).continuousAt.continuousWithinAt

lemma rootVmd_quadratic (hd : 0 < d) (hlam : 16 * d * ‖lam‖ ≤ (a * X₀) ^ 2) (hX₀ : 0 ≤ X₀)
    {x : ℝ} (hx : X₀ ≤ x) :
    (d : ℂ) * rootVmd a d lam x ^ 2 + ((a * x : ℝ) : ℂ) * rootVmd a d lam x = lam := by
  obtain ⟨hsq, -, -, -⟩ := rootQ_facts_low (x := x) hd hlam hX₀ hx
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold rootVmd
  unfold rootW at hsq
  field_simp
  push_cast at hsq ⊢
  linear_combination hsq

lemma rootVmd_hasDerivAt (hd : 0 < d) (ha : 0 < a) (hlam : 16 * d * ‖lam‖ ≤ (a * X₀) ^ 2)
    (hX₀ : 0 < X₀) {x : ℝ} (hx : X₀ ≤ x) :
    HasDerivAt (rootVmd a d lam) ((a : ℂ) * rootVmd a d lam x / rootQ a d lam x) x := by
  have hQd := rootQ_hasDerivAt_low hd ha hlam hX₀ hx
  have hQ0 := rootQ_ne_zero_low hd ha hlam hX₀ hx
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hlin : HasDerivAt (fun x : ℝ => -(((a * x : ℝ)) : ℂ)) (-(a : ℂ)) x := by
    have := ((hasDerivAt_id' x).const_mul a).ofReal_comp.neg
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    simp
  have h := (hlin.sub hQd).div_const (2 * (d : ℂ))
  unfold rootVmd
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  field_simp
  push_cast
  ring

lemma rootVmd_norm_le (hd : 0 < d) (hlam : 16 * d * ‖lam‖ ≤ (a * X₀) ^ 2) (hX₀ : 0 ≤ X₀)
    {x : ℝ} (hx : X₀ ≤ x) : ‖rootVmd a d lam x‖ ≤ 3 * ‖rootQ a d lam x‖ / (2 * d) := by
  obtain ⟨-, -, -, hax⟩ := rootQ_facts_low (x := x) hd hlam hX₀ hx
  unfold rootVmd
  rw [norm_div, show ‖(2 * (d : ℂ))‖ = 2 * d by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]; norm_num]
  rw [div_le_div_iff_of_pos_right (by positivity)]
  calc ‖-(((a * x : ℝ)) : ℂ) - rootQ a d lam x‖
      ≤ ‖-(((a * x : ℝ)) : ℂ)‖ + ‖rootQ a d lam x‖ := norm_sub_le _ _
    _ = |a * x| + ‖rootQ a d lam x‖ := by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 3 * ‖rootQ a d lam x‖ := by linarith

/-- **The recessive solution for small `|λ|/a²`** (no sector condition): for `a, d > 0`,
`aX₁² ≥ 200d` and `32d|λ| ≤ (aX₁)²`, there is a zero-free `C²` solution `g₋` of
`dg₋'' + axg₋' = λg₋` on `[X₁, ∞)` with `|g₋'/g₋ - v₋| ≤ 12/x` there and
`g₋'/g₋ - v₋ → 0`, `v₋ = (-ax - Q_d)/(2d)`. -/
theorem recessive_exists_low {X₁ : ℝ} (ha : 0 < a) (hd : 0 < d) (hX₁ : 0 < X₁)
    (haX : 200 * d ≤ a * X₁ ^ 2) (hlam : 32 * d * ‖lam‖ ≤ (a * X₁) ^ 2) :
    ∃ gm gm1 gm2 : ℝ → ℂ, (∀ x, HasDerivAt gm (gm1 x) x) ∧ (∀ x, HasDerivAt gm1 (gm2 x) x) ∧
      Continuous gm ∧ Continuous gm1 ∧
      (∀ x, X₁ ≤ x → (d : ℂ) * gm2 x + (a * x : ℝ) * gm1 x = lam * gm x) ∧
      (∀ x, gm x ≠ 0) ∧
      Tendsto (fun x => gm1 x / gm x - rootVmd a d lam x) atTop (𝓝 0) ∧
      (∀ x, X₁ ≤ x → ‖gm1 x / gm x - rootVmd a d lam x‖ ≤ 12 / x) := by
  set X₀ := 49 / 50 * X₁ with hX₀def
  have hX₀ : 0 < X₀ := by positivity
  have hX01 : X₀ < X₁ := by rw [hX₀def]; linarith
  have hlam0 : 16 * d * ‖lam‖ ≤ (a * X₀) ^ 2 := by
    have : (a * X₀) ^ 2 = 2401 / 2500 * (a * X₁) ^ 2 := by rw [hX₀def]; ring
    rw [this]; nlinarith [sq_nonneg (a * X₁)]
  have haX₀ : 192 * d ≤ a * X₀ ^ 2 := by
    have : a * X₀ ^ 2 = 2401 / 2500 * (a * X₁ ^ 2) := by rw [hX₀def]; ring
    rw [this]; linarith
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  set q : ℝ → ℂ := fun x => rootQ a d lam x / d with hqdef
  set f : ℝ → ℂ := fun x => (a : ℂ) * rootVmd a d lam x / rootQ a d lam x with hfdef
  have hκ : 0 < a / (8 * d) := by positivity
  have hsmall : 2 * (3 * a / (2 * d)) ≤ (a / (8 * d)) ^ 2 * X₀ ^ 2 := by
    have e1 : 2 * (3 * a / (2 * d)) = 3 * a / d := by field_simp
    have e2 : (a / (8 * d)) ^ 2 * X₀ ^ 2 = a * (a * X₀ ^ 2) / (64 * d ^ 2) := by
      field_simp; ring
    rw [e1, e2, div_le_div_iff₀ hd (by positivity)]
    have := mul_le_mul_of_nonneg_left haX₀ (by positivity : (0 : ℝ) ≤ a * d)
    nlinarith
  have hQc := rootQ_continuousOn_low hd ha hlam0 hX₀
  have hvc : ContinuousOn (rootVmd a d lam) (Ici X₀) := fun _x hx =>
    (rootVmd_hasDerivAt hd ha hlam0 hX₀ hx).continuousAt.continuousWithinAt
  have hqc : ContinuousOn q (Ici X₀) := hQc.div_const _
  have hfc : ContinuousOn f (Ici X₀) :=
    (continuousOn_const.mul hvc).div hQc fun x hx => rootQ_ne_zero_low hd ha hlam0 hX₀ hx
  have hq : ∀ x, X₀ ≤ x → 2 * (a / (8 * d)) * x ≤ (q x).re := by
    intro x hx
    obtain ⟨-, -, hre, hax⟩ := rootQ_facts_low (x := x) hd hlam0 hX₀.le hx
    have hx0 : 0 ≤ x := by linarith
    rw [abs_of_nonneg (mul_nonneg ha.le hx0)] at hax
    simp only [hqdef, Complex.div_ofReal_re]
    rw [le_div_iff₀ hd]
    have : 2 * (a / (8 * d)) * x * d = a * x / 4 := by field_simp; ring
    rw [this]
    linarith
  have hf : ∀ x, X₀ ≤ x → ‖f x‖ ≤ 3 * a / (2 * d) := by
    intro x hx
    have hvn := rootVmd_norm_le hd hlam0 hX₀.le hx
    have hQpos : 0 < ‖rootQ a d lam x‖ := norm_pos_iff.mpr (rootQ_ne_zero_low hd ha hlam0 hX₀ hx)
    simp only [hfdef]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      div_le_iff₀ hQpos]
    have := mul_le_mul_of_nonneg_left hvn ha.le
    calc a * ‖rootVmd a d lam x‖ ≤ a * (3 * ‖rootQ a d lam x‖ / (2 * d)) := this
      _ = 3 * a / (2 * d) * ‖rootQ a d lam x‖ := by ring
  obtain ⟨E, hEc, hEd, hEb⟩ := riccati_fixed_point hX₀ hκ hsmall hqc hfc hq hf
  -- the logarithmic derivative `U = v₋ + E` on `(X₀, ∞)`
  set U₀ : ℝ → ℂ := fun x => rootVmd a d lam x + E x with hU₀def
  set U₀' : ℝ → ℂ := fun x => (q x - E x) * E x with hU₀'def
  have hU₀ : ∀ x, X₀ < x → HasDerivAt U₀ (U₀' x) x := by
    intro x hx
    have h := (rootVmd_hasDerivAt hd ha hlam0 hX₀ hx.le).add (hEd x hx)
    refine h.congr_deriv ?_
    simp only [hU₀'def, hfdef]
    ring
  set U := taylorExt U₀ X₁ (U₀' X₁) with hUdef
  set U' : ℝ → ℂ := fun x => if X₁ ≤ x then U₀' x else U₀' X₁ with hU'def
  have hU : ∀ x, HasDerivAt U (U' x) x := fun x => taylorExt_hasDerivAt hX01 hU₀ x
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun x => (hU x).continuousAt
  set gm : ℝ → ℂ := fun x => Complex.exp (∫ t in X₁..x, U t) with hgmdef
  have hgm : ∀ x, HasDerivAt gm (U x * gm x) x := by
    intro x
    have := ((hUc.integral_hasStrictDerivAt X₁ x).hasDerivAt).cexp
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    ring
  have hgm0 : ∀ x, gm x ≠ 0 := fun x => Complex.exp_ne_zero _
  have hratio : ∀ x, X₁ ≤ x → U x * gm x / gm x - rootVmd a d lam x = E x := by
    intro x hx
    rw [mul_div_assoc, div_self (hgm0 x), mul_one]
    have : U x = U₀ x := taylorExt_of_ge hx
    rw [this]; simp only [hU₀def]; ring
  have h12 : ∀ x, X₁ ≤ x → ‖E x‖ ≤ 12 / x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have := hEb x (by linarith)
    have e : 3 * a / (2 * d) / (a / (8 * d) * x) = 12 / x := by field_simp; ring
    rwa [e] at this
  refine ⟨gm, fun x => U x * gm x, fun x => (U' x + U x ^ 2) * gm x, hgm, ?_, ?_, ?_, ?_,
    hgm0, ?_, ?_⟩
  · intro x
    have := (hU x).mul (hgm x)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    ring
  · exact continuous_iff_continuousAt.mpr fun x => (hgm x).continuousAt
  · exact hUc.mul (continuous_iff_continuousAt.mpr fun x => (hgm x).continuousAt)
  · intro x hx
    have hUx : U x = U₀ x := taylorExt_of_ge hx
    have hU'x : U' x = U₀' x := by simp only [hU'def, hx, ↓reduceIte]
    have hquad := rootVmd_quadratic hd hlam0 hX₀.le (hX01.le.trans hx)
    have hQv : rootQ a d lam x = -2 * d * rootVmd a d lam x - ((a * x : ℝ) : ℂ) := by
      unfold rootVmd; field_simp; ring
    simp only [hUx, hU'x, hU₀def, hU₀'def, hqdef]
    rw [hQv]
    field_simp
    linear_combination gm x * hquad
  · have h12' : Tendsto (fun x : ℝ => 12 / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ h12'
    filter_upwards [eventually_ge_atTop X₁] with x hx
    rw [hratio x hx]
    exact h12 x hx
  · intro x hx
    rw [hratio x hx]
    exact h12 x hx

end Low

end ThermoBlowup
