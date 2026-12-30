/-
Copyright (c) 2026. All rights reserved.

# Track I, Part 4: Right Volterra Engines & Left Backward IVP

This file builds Pieces 3 and 4 of the holomorphic ODE continuation for `u'' = (q + ℓ²) u`:

* **Piece 3 (`RightVolterra`)** on `[xRight, ∞)` (`xRight = 6`, `p(t) = q(t) - 1/2`, `|p(t)| ≤ e^{-t/√2}`):
  - Recessive solution `rightRecU ℓ x = C₊ e^{-γ(ℓ) x} rightRecF ℓ x` (holomorphic on `ball 0 (1 / 8)`,
    even in `ℓ`, conjugation symmetric, `‖rightRecF ℓ x - 1‖ ≤ 2√2 e^{-x/√2}`).
  - Forward IVP `rightFwdU u₁ v₁ ℓ x = e^{γ(ℓ)(x - xRight)} rightFwdG u₁ v₁ ℓ x` matching
    arbitrary holomorphic initial data `(u₁ ℓ, v₁ ℓ)` at `xRight`, with growth controlled by
    `e^{Re(γ(ℓ))(x - xRight)}`.
* **Piece 4 (`LeftBackwardIVP`)** on `(-∞, xLeft]` (weight `α = 1/32`, `‖ℓ‖ ≤ 1/64`):
  - Backward IVP `backU A B ℓ x = e^{(1/32)(xLeft - x)} backY A B ℓ x` matching arbitrary
    holomorphic initial data `(A ℓ, B ℓ)` at `xLeft`, holomorphic, even/conjugation-preserving,
    with mild exponential growth `‖backU A B ℓ x‖ ≤ 2 (‖A ℓ‖ + 32 ‖B ℓ‖) e^{(1/32)(xLeft - x)}`.
-/
import ThermoBlowup.InnerCountA3

open Complex MeasureTheory Filter Topology Set Metric
open scoped Real ENNReal ComplexConjugate BoundedContinuousFunction

namespace ThermoBlowup.InnerCount

/-- The right-hand perturbation `p(t) = q(t) - 1/2`, decaying like `e^{-t/√2}` on `[0, ∞)`. -/
noncomputable def innerP (t : ℝ) : ℝ := innerQ t - 1 / 2

lemma continuous_innerP : Continuous innerP := continuous_innerQ.sub continuous_const

lemma abs_innerP_le {t : ℝ} (ht : 0 ≤ t) : |innerP t| ≤ Real.exp (-(t / √2)) :=
  abs_innerQ_sub_half_le ht

/-! ### Piece 3: Right Volterra engines on `[xRight, ∞)` -/

section RightVolterra

private lemma rightRec_integrableOn {K : ℝ → ℂ} (hKc : Continuous K) {M : ℝ} (hM : 0 ≤ M)
    (hKb : ∀ r : ℝ, 0 ≤ r → ‖K r‖ ≤ M) (f : Ici xRight →ᵇ ℂ) {x : ℝ} (hx : xRight ≤ x) :
    IntegrableOn (fun t : ℝ => K (t - x) * (innerP t : ℂ) * extIci f t) (Ici x) volume := by
  have hcont : Continuous fun t : ℝ => K (t - x) * (innerP t : ℂ) * extIci f t :=
    ((hKc.comp (continuous_id.sub continuous_const)).mul
      (Complex.continuous_ofReal.comp continuous_innerP)).mul (continuous_extIci f)
  have hdom : IntegrableOn (fun t : ℝ => (M * ‖f‖) * Real.exp (-(t / √2))) (Ici x) volume :=
    (integrableOn_exp_neg_div_sqrt_two x).1.const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ici]
  refine Eventually.of_forall fun t ht => ?_
  have ht0 : 0 ≤ t := le_trans (by norm_num [xRight] : (0 : ℝ) ≤ xRight) (le_trans hx ht)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := hKb (t - x) (sub_nonneg.mpr ht)
  have h2 := abs_innerP_le ht0
  have h3 := norm_extIci_le f t
  calc ‖K (t - x)‖ * |innerP t| * ‖extIci f t‖ ≤ M * Real.exp (-(t / √2)) * ‖f‖ := by gcongr
    _ = (M * ‖f‖) * Real.exp (-(t / √2)) := by ring

private lemma rightRec_norm_le {K : ℝ → ℂ} (hKc : Continuous K) {M : ℝ} (hM : 0 ≤ M)
    (hKb : ∀ r : ℝ, 0 ≤ r → ‖K r‖ ≤ M) (f : Ici xRight →ᵇ ℂ) {x : ℝ} (hx : xRight ≤ x) :
    ‖∫ t in Ici x, K (t - x) * (innerP t : ℂ) * extIci f t‖ ≤
      M * √2 * Real.exp (-(x / √2)) * ‖f‖ := by
  have hdom : IntegrableOn (fun t : ℝ => (M * ‖f‖) * Real.exp (-(t / √2))) (Ici x) volume :=
    (integrableOn_exp_neg_div_sqrt_two x).1.const_mul _
  calc ‖∫ t in Ici x, K (t - x) * (innerP t : ℂ) * extIci f t‖ ≤
        ∫ t in Ici x, ‖K (t - x) * (innerP t : ℂ) * extIci f t‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ici x, (M * ‖f‖) * Real.exp (-(t / √2)) := by
          refine setIntegral_mono_on (rightRec_integrableOn hKc hM hKb f hx).norm hdom
            measurableSet_Ici fun t ht => ?_
          have ht0 : 0 ≤ t := le_trans (by norm_num [xRight] : (0 : ℝ) ≤ xRight) (le_trans hx ht)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 := hKb (t - x) (sub_nonneg.mpr ht)
          have h2 := abs_innerP_le ht0
          have h3 := norm_extIci_le f t
          calc ‖K (t - x)‖ * |innerP t| * ‖extIci f t‖ ≤ M * Real.exp (-(t / √2)) * ‖f‖ := by gcongr
            _ = (M * ‖f‖) * Real.exp (-(t / √2)) := by ring
    _ = (M * ‖f‖) * (√2 * Real.exp (-(x / √2))) := by
          rw [MeasureTheory.integral_const_mul, (integrableOn_exp_neg_div_sqrt_two x).2]
    _ = M * √2 * Real.exp (-(x / √2)) * ‖f‖ := by ring

private lemma continuous_rightRec_integral {K : ℝ → ℂ} (hKc : Continuous K) {M : ℝ} (hM : 0 ≤ M)
    (hKb : ∀ r : ℝ, 0 ≤ r → ‖K r‖ ≤ M) (f : Ici xRight →ᵇ ℂ) :
    Continuous fun x : Ici xRight => ∫ t in Ici (x : ℝ), K (t - (x : ℝ)) * (innerP t : ℂ) * extIci f t := by
  let F : Ici xRight → ℝ → ℂ := fun x t =>
    (Ici (x : ℝ)).indicator (fun t => K (t - (x : ℝ)) * (innerP t : ℂ) * extIci f t) t
  have heq : (fun x : Ici xRight => ∫ t in Ici (x : ℝ), K (t - (x : ℝ)) * (innerP t : ℂ) * extIci f t) =
      fun x => ∫ t, F x t := by
    funext x; rw [MeasureTheory.integral_indicator measurableSet_Ici]
  rw [heq]
  let bound : ℝ → ℝ :=
    (Ici xRight).indicator (fun t => (M * ‖f‖) * Real.exp (-(t / √2)))
  have hbound : Integrable bound volume := by
    rw [integrable_indicator_iff measurableSet_Ici]
    exact (integrableOn_exp_neg_div_sqrt_two xRight).1.const_mul _
  refine continuous_iff_continuousAt.mpr fun x₀ =>
    MeasureTheory.continuousAt_of_dominated (bound := bound) ?_ ?_ hbound ?_
  · refine Eventually.of_forall fun x => ?_
    have hc : Continuous fun t : ℝ => K (t - (x : ℝ)) * (innerP t : ℂ) * extIci f t :=
      ((hKc.comp (continuous_id.sub continuous_const)).mul
        (Complex.continuous_ofReal.comp continuous_innerP)).mul (continuous_extIci f)
    exact hc.aestronglyMeasurable.indicator measurableSet_Ici
  · refine Eventually.of_forall fun x => Eventually.of_forall fun t => ?_
    simp only [F, bound]
    have hxR : xRight ≤ (x : ℝ) := x.2
    by_cases ht : (x : ℝ) ≤ t
    · have htR : xRight ≤ t := le_trans hxR ht
      have ht0 : 0 ≤ t := le_trans (by norm_num [xRight] : (0 : ℝ) ≤ xRight) htR
      rw [indicator_of_mem ht, indicator_of_mem htR, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have h1 := hKb (t - (x : ℝ)) (sub_nonneg.mpr ht)
      have h2 := abs_innerP_le ht0
      have h3 := norm_extIci_le f t
      calc ‖K (t - (x : ℝ))‖ * |innerP t| * ‖extIci f t‖ ≤ M * Real.exp (-(t / √2)) * ‖f‖ := by gcongr
        _ = (M * ‖f‖) * Real.exp (-(t / √2)) := by ring
    · rw [indicator_of_notMem ht, norm_zero]
      by_cases htR : xRight ≤ t
      · rw [indicator_of_mem htR]; positivity
      · rw [indicator_of_notMem htR]
  · have hae : ∀ᵐ t ∂volume, t ≠ (x₀ : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hae] with t ht
    have hcont_t : ContinuousAt (fun x : Ici xRight => K (t - (x : ℝ)) * (innerP t : ℂ) * extIci f t) x₀ :=
      (((hKc.comp (continuous_const.sub continuous_subtype_val)).mul continuous_const).mul
        continuous_const).continuousAt
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hev : ∀ᶠ x in 𝓝 x₀, F x t = 0 := by
        have hopen : {x : Ici xRight | t < (x : ℝ)} ∈ 𝓝 x₀ :=
          (isOpen_lt continuous_const continuous_subtype_val).mem_nhds hlt
        filter_upwards [hopen] with x hx
        exact indicator_of_notMem (not_le.mpr hx) _
      exact continuousAt_const.congr_of_eventuallyEq hev
    · have hev : ∀ᶠ x in 𝓝 x₀, F x t = K (t - (x : ℝ)) * (innerP t : ℂ) * extIci f t := by
        have hopen : {x : Ici xRight | (x : ℝ) < t} ∈ 𝓝 x₀ :=
          (isOpen_lt continuous_subtype_val continuous_const).mem_nhds hgt
        filter_upwards [hopen] with x hx
        exact indicator_of_mem (le_of_lt hx) _
      exact hcont_t.congr_of_eventuallyEq hev

/-- Constructor for recessive right Volterra operators on `Ici xRight →ᵇ ℂ`. -/
noncomputable def mkRightRecCLM (K : ℝ → ℂ) (hKc : Continuous K) (M : ℝ) (hM : 0 ≤ M)
    (hKb : ∀ r : ℝ, 0 ≤ r → ‖K r‖ ≤ M) :
    (Ici xRight →ᵇ ℂ) →L[ℂ] (Ici xRight →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun x : Ici xRight => ∫ t in Ici (x : ℝ), K (t - (x : ℝ)) * (innerP t : ℂ) * extIci f t)
          (continuous_rightRec_integral hKc hM hKb f)
          ((M * √2 * Real.exp (-(xRight / √2))) * ‖f‖)
          (fun x => (rightRec_norm_le hKc hM hKb f x.2).trans (by
            have hle : Real.exp (-((x : ℝ) / √2)) ≤ Real.exp (-(xRight / √2)) :=
              Real.exp_le_exp.mpr (by
                have h := x.2
                have hs : (0 : ℝ) < √2 := by positivity
                have hdiv : xRight / √2 ≤ (x : ℝ) / √2 := div_le_div_of_nonneg_right h hs.le
                linarith)
            gcongr))
      map_add' := fun f₁ f₂ => by
        ext x
        change (∫ t in Ici (x : ℝ), K (t - (x : ℝ)) * (innerP t : ℂ) * extIci (f₁ + f₂) t) =
          (∫ t in Ici (x : ℝ), K (t - (x : ℝ)) * (innerP t : ℂ) * extIci f₁ t) +
          (∫ t in Ici (x : ℝ), K (t - (x : ℝ)) * (innerP t : ℂ) * extIci f₂ t)
        rw [← integral_add (rightRec_integrableOn hKc hM hKb f₁ x.2)
          (rightRec_integrableOn hKc hM hKb f₂ x.2)]
        refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
        show K (t - (x : ℝ)) * (innerP t : ℂ) * (extIci f₁ t + extIci f₂ t) = _
        ring
      map_smul' := fun c f => by
        ext x
        change (∫ t in Ici (x : ℝ), K (t - (x : ℝ)) * (innerP t : ℂ) * extIci (c • f) t) =
          c * (∫ t in Ici (x : ℝ), K (t - (x : ℝ)) * (innerP t : ℂ) * extIci f t)
        rw [← MeasureTheory.integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
        show K (t - (x : ℝ)) * (innerP t : ℂ) * (c * extIci f t) = _
        ring }
    (M * √2 * Real.exp (-(xRight / √2)))
    (fun f => (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x =>
      (rightRec_norm_le hKc hM hKb f x.2).trans (by
        have hle : Real.exp (-((x : ℝ) / √2)) ≤ Real.exp (-(xRight / √2)) :=
          Real.exp_le_exp.mpr (by
            have h := x.2
            have hs : (0 : ℝ) < √2 := by positivity
            have hdiv : xRight / √2 ≤ (x : ℝ) / √2 := div_le_div_of_nonneg_right h hs.le
            linarith)
        gcongr))

lemma norm_mkRightRecCLM_le {K : ℝ → ℂ} (hKc : Continuous K) {M : ℝ} (hM : 0 ≤ M)
    (hKb : ∀ r : ℝ, 0 ≤ r → ‖K r‖ ≤ M) :
    ‖mkRightRecCLM K hKc M hM hKb‖ ≤ M * √2 * Real.exp (-(xRight / √2)) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The right recessive Volterra operator `(L_+(γ) f)(x) = ∫_x^∞ volK γ (t - x) p(t) f(t) dt`. -/
noncomputable def rightRecOp (γ : ℂ) : (Ici xRight →ᵇ ℂ) →L[ℂ] (Ici xRight →ᵇ ℂ) :=
  open Classical in
  if h : (1 / 2 : ℝ) ≤ γ.re then
    mkRightRecCLM (volK γ) (continuous_volK γ) 1 zero_le_one fun _ hr =>
      (norm_volK_le_of_re_pos (by norm_num : (0 : ℝ) < 1 / 2) h hr).trans (by norm_num)
  else 0

lemma rightRecOp_apply {γ : ℂ} (hγ : (1 / 2 : ℝ) ≤ γ.re) (f : Ici xRight →ᵇ ℂ) (x : Ici xRight) :
    rightRecOp γ f x = ∫ t in Ici (x : ℝ), volK γ (t - (x : ℝ)) * (innerP t : ℂ) * extIci f t := by
  unfold rightRecOp
  split_ifs with h'
  · rfl
  · exact (h' hγ).elim

lemma norm_rightRecOp_le {γ : ℂ} (hγ : (1 / 2 : ℝ) ≤ γ.re) : ‖rightRecOp γ‖ ≤ 1 / 2 := by
  unfold rightRecOp
  split_ifs with h'
  · have h1 := norm_mkRightRecCLM_le (continuous_volK γ) zero_le_one
      (fun _ hr => (norm_volK_le_of_re_pos (by norm_num) h' hr).trans (by norm_num))
    have h2 := exp_neg_xRight_div_sqrt_two_lt
    linarith
  · exact (h' hγ).elim

lemma rightRecOp_conj {γ : ℂ} (hγ : (1 / 2 : ℝ) ≤ γ.re) (f : Ici xRight →ᵇ ℂ) :
    rightRecOp (conj γ) (bcfConj f) = bcfConj (rightRecOp γ f) := by
  have hγc : (1 / 2 : ℝ) ≤ (conj γ).re := by simpa using hγ
  ext x
  rw [rightRecOp_apply hγc, bcfConj_apply, rightRecOp_apply hγ]
  have hint := rightRec_integrableOn (continuous_volK γ) zero_le_one
    (fun _ hr => (norm_volK_le_of_re_pos (by norm_num) hγ hr).trans (by norm_num)) f x.2
  rw [conj_integral hint]
  refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
  rw [volK_conj, extIci_conj, map_mul, map_mul, Complex.conj_ofReal]

lemma rightRecOp_differentiableAt {γ : ℂ} (hγ : (1 / 2 : ℝ) < γ.re) :
    DifferentiableAt ℂ rightRecOp γ := by
  let L' : (Ici xRight →ᵇ ℂ) →L[ℂ] (Ici xRight →ᵇ ℂ) :=
    mkRightRecCLM (volK' γ) (continuous_volK' γ) 2 (by norm_num) fun _ hr =>
      norm_volK'_le_of_re_pos hγ.le hr
  set rad : ℝ := min (1 / 8) (γ.re - 1 / 2) with hrad_def
  have hrad : 0 < rad := lt_min (by norm_num) (by linarith)
  refine (hasDerivAt_of_quadratic_remainder (f := rightRecOp) (f' := L') (r := rad)
    (C := 512 * √2 * Real.exp (-(xRight / √2))) hrad (by positivity) fun d hd => ?_).differentiableAt
  have hd8 : ‖d‖ ≤ 1 / 8 := (lt_of_lt_of_le hd (min_le_left _ _)).le
  have hγd : (1 / 2 : ℝ) ≤ (γ + d).re := by
    have h1 := Complex.abs_re_le_norm d
    have h2 : ‖d‖ < γ.re - 1 / 2 := lt_of_lt_of_le hd (min_le_right _ _)
    simp only [Complex.add_re]
    linarith [(abs_le.mp h1).1]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  change ‖rightRecOp (γ + d) f x - rightRecOp γ f x - d * L' f x‖ ≤ _
  rw [rightRecOp_apply hγd, rightRecOp_apply hγ.le]
  change ‖(∫ t in Ici (x : ℝ), volK (γ + d) (t - (x : ℝ)) * (innerP t : ℂ) * extIci f t) -
      (∫ t in Ici (x : ℝ), volK γ (t - (x : ℝ)) * (innerP t : ℂ) * extIci f t) -
      d * ∫ t in Ici (x : ℝ), volK' γ (t - (x : ℝ)) * (innerP t : ℂ) * extIci f t‖ ≤ _
  have i1 := rightRec_integrableOn (continuous_volK (γ + d)) zero_le_one
    (fun _ hr => (norm_volK_le_of_re_pos (by norm_num) hγd hr).trans (by norm_num)) f x.2
  have i2 := rightRec_integrableOn (continuous_volK γ) zero_le_one
    (fun _ hr => (norm_volK_le_of_re_pos (by norm_num) hγ.le hr).trans (by norm_num)) f x.2
  have i3 := (rightRec_integrableOn (continuous_volK' γ) (by norm_num)
    (fun _ hr => norm_volK'_le_of_re_pos hγ.le hr) f x.2).const_mul d
  have i12 : IntegrableOn (fun t : ℝ =>
      volK (γ + d) (t - (x : ℝ)) * (innerP t : ℂ) * extIci f t -
        volK γ (t - (x : ℝ)) * (innerP t : ℂ) * extIci f t) (Ici (x : ℝ)) volume := i1.sub i2
  rw [← MeasureTheory.integral_const_mul, ← integral_sub i1 i2, ← integral_sub i12 i3]
  let Krem : ℝ → ℂ := fun r => volK (γ + d) r - volK γ r - d * volK' γ r
  have hKrem_c : Continuous Krem :=
    ((continuous_volK (γ + d)).sub (continuous_volK γ)).sub (continuous_const.mul (continuous_volK' γ))
  have hKrem_b : ∀ r : ℝ, 0 ≤ r → ‖Krem r‖ ≤ 512 * ‖d‖ ^ 2 := fun r hr =>
    norm_volK_sub_taylor_pos hγ.le hd8 hr
  have hcongr : (∫ t in Ici (x : ℝ),
        (volK (γ + d) (t - (x : ℝ)) * (innerP t : ℂ) * extIci f t -
          volK γ (t - (x : ℝ)) * (innerP t : ℂ) * extIci f t -
          d * (volK' γ (t - (x : ℝ)) * (innerP t : ℂ) * extIci f t))) =
      ∫ t in Ici (x : ℝ), Krem (t - (x : ℝ)) * (innerP t : ℂ) * extIci f t := by
    refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
    simp only [Krem]; ring
  rw [hcongr]
  have hbd := rightRec_norm_le hKrem_c (by positivity) hKrem_b f x.2
  have hle : Real.exp (-((x : ℝ) / √2)) ≤ Real.exp (-(xRight / √2)) :=
    Real.exp_le_exp.mpr (by
      have h := x.2
      have hs : (0 : ℝ) < √2 := by positivity
      have hdiv : xRight / √2 ≤ (x : ℝ) / √2 := div_le_div_of_nonneg_right h hs.le
      linarith)
  calc ‖∫ t in Ici (x : ℝ), Krem (t - (x : ℝ)) * (innerP t : ℂ) * extIci f t‖ ≤
        (512 * ‖d‖ ^ 2) * √2 * Real.exp (-((x : ℝ) / √2)) * ‖f‖ := hbd
    _ ≤ (512 * ‖d‖ ^ 2) * √2 * Real.exp (-(xRight / √2)) * ‖f‖ := by gcongr
    _ = 512 * √2 * Real.exp (-(xRight / √2)) * ‖d‖ ^ 2 * ‖f‖ := by ring

/-- The recessive profile `f_+^ℓ ∈ Ici xRight →ᵇ ℂ` solving `f_+^ℓ = 1 + L_+(γ(ℓ)) f_+^ℓ`. -/
noncomputable def rightRecF (ℓ : ℂ) : Ici xRight →ᵇ ℂ :=
  holoFixedPt (rightRecOp ∘ gammaL) (fun _ => BoundedContinuousFunction.const _ 1) ℓ

lemma rightRecF_even (ℓ : ℂ) : rightRecF (-ℓ) = rightRecF ℓ := by
  unfold rightRecF holoFixedPt
  simp only [Function.comp_apply, gammaL_even]

lemma rightRecF_eq {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) (x : Ici xRight) :
    rightRecF ℓ x = 1 + ∫ t in Ici (x : ℝ),
      volK (gammaL ℓ) (t - (x : ℝ)) * (innerP t : ℂ) * extIci (rightRecF ℓ) t := by
  have hγ : (1 / 2 : ℝ) ≤ (gammaL ℓ).re := by linarith [gammaL_re_ge hℓ]
  have hlt : ‖(rightRecOp ∘ gammaL) ℓ‖ < 1 := lt_of_le_of_lt (norm_rightRecOp_le hγ) (by norm_num)
  have heq := holoFixedPt_eq (L := rightRecOp ∘ gammaL)
    (b := fun _ => BoundedContinuousFunction.const (Ici xRight) (1 : ℂ)) hlt
  have hx := congrFun (congrArg DFunLike.coe heq) x
  simpa [rightRecF, Function.comp_apply, rightRecOp_apply hγ] using hx

lemma rightRecF_norm_le {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) : ‖rightRecF ℓ‖ ≤ 2 := by
  have hγ : (1 / 2 : ℝ) ≤ (gammaL ℓ).re := by linarith [gammaL_re_ge hℓ]
  unfold rightRecF
  have h := holoFixedPt_norm_le (L := rightRecOp ∘ gammaL)
    (b := fun _ => BoundedContinuousFunction.const (Ici xRight) (1 : ℂ))
    (norm_rightRecOp_le hγ)
  have hb : ‖BoundedContinuousFunction.const (Ici xRight) (1 : ℂ)‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le zero_le_one).mpr fun _ => by simp
  linarith

lemma rightRecF_sub_one_le {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) {x : ℝ} (hx : xRight ≤ x) :
    ‖extIci (rightRecF ℓ) x - 1‖ ≤ 2 * √2 * Real.exp (-(x / √2)) := by
  have hγ : (1 / 2 : ℝ) ≤ (gammaL ℓ).re := by linarith [gammaL_re_ge hℓ]
  rw [extIci_eq _ hx, rightRecF_eq hℓ ⟨x, hx⟩, add_sub_cancel_left]
  dsimp only
  have hbd := rightRec_norm_le (continuous_volK (gammaL ℓ)) zero_le_one
    (fun _ hr => (norm_volK_le_of_re_pos (by norm_num) hγ hr).trans (by norm_num))
    (rightRecF ℓ) hx
  have hn := rightRecF_norm_le hℓ
  have hpos : 0 < √2 * Real.exp (-(x / √2)) := by positivity
  nlinarith

lemma rightRecF_differentiableAt {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) : DifferentiableAt ℂ rightRecF ℓ := by
  have hγ : (1 / 2 : ℝ) < (gammaL ℓ).re := by linarith [gammaL_re_ge hℓ]
  have hL : DifferentiableAt ℂ (rightRecOp ∘ gammaL) ℓ :=
    (rightRecOp_differentiableAt hγ).comp ℓ (gammaL_differentiableAt (by linarith))
  exact holoFixedPt_differentiableAt (lt_of_le_of_lt (norm_rightRecOp_le hγ.le) (by norm_num))
    hL (differentiableAt_const _)

lemma rightRecF_conj {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) :
    rightRecF (conj ℓ) = bcfConj (rightRecF ℓ) := by
  have hℓc : ‖conj ℓ‖ ≤ 1 / 8 := by simpa using hℓ
  have hγ : (1 / 2 : ℝ) ≤ (gammaL ℓ).re := by linarith [gammaL_re_ge hℓ]
  have hγc : (1 / 2 : ℝ) ≤ (gammaL (conj ℓ)).re := by linarith [gammaL_re_ge hℓc]
  refine holoFixedPt_conj (L := rightRecOp ∘ gammaL)
    (b := fun _ => BoundedContinuousFunction.const (Ici xRight) (1 : ℂ))
    (lt_of_le_of_lt (norm_rightRecOp_le hγc) (by norm_num))
    (lt_of_le_of_lt (norm_rightRecOp_le hγ) (by norm_num))
    (fun v => by
      simp only [Function.comp_apply, gammaL_conj (by linarith : ‖ℓ‖ < 1 / 2)]
      exact rightRecOp_conj hγ v) ?_
  ext x; simp

/-- Auxiliary derivative `J_+(γ, f)(u) = e^{2γu} ∫_u^∞ e^{-2γt} p(t) f(t) dt` on `[xRight, ∞)`. -/
noncomputable def rightRecJ (γ : ℂ) (f : Ici xRight →ᵇ ℂ) (u : ℝ) : ℂ :=
  Complex.exp (2 * γ * (u : ℂ)) *
    ∫ t in Ici u, Complex.exp (-2 * γ * (t : ℂ)) * (innerP t : ℂ) * extIci f t

private lemma rightRecF_int_integrableOn {γ : ℂ} (hγ : 0 ≤ γ.re) (f : Ici xRight →ᵇ ℂ)
    {u : ℝ} (hu : xRight ≤ u) :
    IntegrableOn (fun t : ℝ => Complex.exp (-2 * γ * (t : ℂ)) * (innerP t : ℂ) * extIci f t)
      (Ici u) volume := by
  have hcont : Continuous fun t : ℝ =>
      Complex.exp (-2 * γ * (t : ℂ)) * (innerP t : ℂ) * extIci f t := by
    have := continuous_extIci f; have := continuous_innerP; fun_prop
  have hdom : IntegrableOn (fun t : ℝ => ‖f‖ * Real.exp (-(t / √2))) (Ici u) volume :=
    (integrableOn_exp_neg_div_sqrt_two u).1.const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ici]
  refine Eventually.of_forall fun t ht => ?_
  have ht0 : 0 ≤ t := le_trans (by norm_num [xRight] : (0 : ℝ) ≤ xRight) (le_trans hu ht)
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  have hre : (-2 * γ * (t : ℂ)).re ≤ 0 := by
    have : (-2 * γ * (t : ℂ)).re = -2 * γ.re * t := by simp [Complex.mul_re]
    rw [this]; nlinarith
  have h1 : Real.exp (-2 * γ * (t : ℂ)).re ≤ 1 := Real.exp_le_one_iff.mpr hre
  have h2 := abs_innerP_le ht0
  have h3 := norm_extIci_le f t
  calc Real.exp (-2 * γ * (t : ℂ)).re * |innerP t| * ‖extIci f t‖ ≤
        1 * Real.exp (-(t / √2)) * ‖f‖ := by gcongr
    _ = ‖f‖ * Real.exp (-(t / √2)) := by ring

lemma rightRecJ_eq_exp_sub (γ : ℂ) (f : Ici xRight →ᵇ ℂ) (u : ℝ) :
    rightRecJ γ f u =
      ∫ t in Ici u, Complex.exp (-2 * γ * ((t - u : ℝ) : ℂ)) * (innerP t : ℂ) * extIci f t := by
  unfold rightRecJ
  rw [← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]
  congr 3; push_cast; ring

lemma norm_rightRecJ_le {γ : ℂ} (hγ : 0 ≤ γ.re) (f : Ici xRight →ᵇ ℂ) {u : ℝ} (hu : xRight ≤ u) :
    ‖rightRecJ γ f u‖ ≤ √2 * Real.exp (-(u / √2)) * ‖f‖ := by
  rw [rightRecJ_eq_exp_sub]
  have hKc : Continuous (fun r : ℝ => Complex.exp (-2 * γ * (r : ℂ))) := by fun_prop
  have hKb : ∀ r : ℝ, 0 ≤ r → ‖Complex.exp (-2 * γ * (r : ℂ))‖ ≤ 1 := fun r hr => by
    rw [Complex.norm_exp]; apply Real.exp_le_one_iff.mpr
    have : (-2 * γ * (r : ℂ)).re = -2 * γ.re * r := by simp [Complex.mul_re]
    rw [this]; nlinarith
  simpa using rightRec_norm_le hKc zero_le_one hKb f hu

lemma rightRecJ_conj {γ : ℂ} (hγ : 0 ≤ γ.re) (f : Ici xRight →ᵇ ℂ) {u : ℝ} (hu : xRight ≤ u) :
    rightRecJ (conj γ) (bcfConj f) u = conj (rightRecJ γ f u) := by
  rw [rightRecJ_eq_exp_sub, rightRecJ_eq_exp_sub]
  have hKc : Continuous (fun r : ℝ => Complex.exp (-2 * γ * (r : ℂ))) := by fun_prop
  have hKb : ∀ r : ℝ, 0 ≤ r → ‖Complex.exp (-2 * γ * (r : ℂ))‖ ≤ 1 := fun r hr => by
    rw [Complex.norm_exp]; apply Real.exp_le_one_iff.mpr
    have : (-2 * γ * (r : ℂ)).re = -2 * γ.re * r := by simp [Complex.mul_re]
    rw [this]; nlinarith
  have hint := rightRec_integrableOn hKc zero_le_one hKb f hu
  rw [conj_integral hint]
  refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
  rw [extIci_conj, map_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
  congr 2; simp [map_mul, map_neg, map_ofNat]

lemma hasDerivWithinAt_rightRecJ {γ : ℂ} (hγ : 0 ≤ γ.re) (f : Ici xRight →ᵇ ℂ)
    {x : ℝ} (hx : xRight ≤ x) :
    HasDerivWithinAt (rightRecJ γ f)
      (2 * γ * rightRecJ γ f x - (innerP x : ℂ) * extIci f x) (Ici xRight) x := by
  let F : ℝ → ℂ := fun t => Complex.exp (-2 * γ * (t : ℂ)) * (innerP t : ℂ) * extIci f t
  have hFc : Continuous F := by
    have := continuous_extIci f; have := continuous_innerP; fun_prop
  have hI_eq : ∀ u ≥ xRight, (∫ t in Ici u, F t) =
      (∫ t in Ici xRight, F t) - ∫ t in xRight..u, F t := by
    intro u hu
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi, MeasureTheory.integral_Ici_eq_integral_Ioi]
    have h1 : IntegrableOn F (Ioc xRight u) volume :=
      (rightRecF_int_integrableOn hγ f le_rfl).mono_set (fun t ht => le_of_lt ht.1)
    have h2 : IntegrableOn F (Ioi u) volume :=
      (rightRecF_int_integrableOn hγ f hu).mono_set Ioi_subset_Ici_self
    have hunion : Ioi xRight = Ioc xRight u ∪ Ioi u := by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
      constructor
      · intro ht; by_cases htu : t ≤ u; exact Or.inl ⟨ht, htu⟩; exact Or.inr (lt_of_not_ge htu)
      · rintro (⟨ht, _⟩ | ht); exact ht; exact lt_of_le_of_lt hu ht
    have hdisj : Disjoint (Ioc xRight u) (Ioi u) :=
      disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1.2 h2
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi h1 h2,
      intervalIntegral.integral_of_le hu]
    ring
  have hId : HasDerivWithinAt (fun u => ∫ t in Ici u, F t) (-F x) (Ici xRight) x := by
    have hprim : HasDerivAt (fun u => (∫ t in Ici xRight, F t) - ∫ t in xRight..u, F t) (-F x) x := by
      have h1 : HasDerivAt (fun u => ∫ t in xRight..u, F t) (F x) x :=
        intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable xRight x)
          (hFc.stronglyMeasurableAtFilter volume (𝓝 x)) hFc.continuousAt
      simpa using (hasDerivAt_const x (∫ t in Ici xRight, F t)).fun_sub h1
    exact hprim.hasDerivWithinAt.congr (fun u hu => hI_eq u hu) (hI_eq x hx)
  have he : HasDerivAt (fun u : ℝ => Complex.exp (2 * γ * (u : ℂ)))
      ((2 * γ) * Complex.exp (2 * γ * (x : ℂ))) x := by
    have ht : HasDerivAt (fun u : ℝ => 2 * γ * (u : ℂ)) (2 * γ) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * γ)
    simpa [mul_comm] using ht.cexp
  refine (he.hasDerivWithinAt.mul hId).congr_deriv ?_
  have hcancel : Complex.exp (2 * γ * (x : ℂ)) * Complex.exp (-2 * γ * (x : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  unfold rightRecJ F
  linear_combination -((innerP x : ℂ) * extIci f x) * hcancel

lemma rightRecJ_integrableOn {γ : ℂ} (hγ : 0 ≤ γ.re) (f : Ici xRight →ᵇ ℂ)
    {x : ℝ} (hx : xRight ≤ x) :
    IntegrableOn (rightRecJ γ f) (Ici x) volume := by
  have hcont : ContinuousOn (rightRecJ γ f) (Ici xRight) := fun u hu =>
    (hasDerivWithinAt_rightRecJ hγ f hu).continuousWithinAt
  have hdom : IntegrableOn (fun u : ℝ => (√2 * ‖f‖) * Real.exp (-(u / √2))) (Ici x) volume :=
    (integrableOn_exp_neg_div_sqrt_two x).1.const_mul _
  refine hdom.mono' ((hcont.mono (Ici_subset_Ici.mpr hx)).aestronglyMeasurable measurableSet_Ici) ?_
  rw [ae_restrict_iff' measurableSet_Ici]
  refine Eventually.of_forall fun u hu => ?_
  have h1 := norm_rightRecJ_le hγ f (le_trans hx hu)
  linarith

/-- Fubini identity: `∫_x^∞ J_+(u) du = ∫_x^∞ volK γ (t - x) p(t) f(t) dt`. -/
lemma integral_rightRecJ_eq {γ : ℂ} (hγ : 0 ≤ γ.re) (f : Ici xRight →ᵇ ℂ)
    {x : ℝ} (hx : xRight ≤ x) :
    ∫ u in Ici x, rightRecJ γ f u =
      ∫ t in Ici x, volK γ (t - x) * (innerP t : ℂ) * extIci f t := by
  let g : ℝ → ℝ → ℂ := fun u t =>
    if u ≤ t then Complex.exp (-2 * γ * ((t - u : ℝ) : ℂ)) * (innerP t : ℂ) * extIci f t
    else 0
  have hKc : Continuous (fun r : ℝ => Complex.exp (-2 * γ * (r : ℂ))) := by fun_prop
  have hKb : ∀ r : ℝ, 0 ≤ r → ‖Complex.exp (-2 * γ * (r : ℂ))‖ ≤ 1 := fun r hr => by
    rw [Complex.norm_exp]; apply Real.exp_le_one_iff.mpr
    have : (-2 * γ * (r : ℂ)).re = -2 * γ.re * r := by simp [Complex.mul_re]
    rw [this]; nlinarith
  have hgm : AEStronglyMeasurable (Function.uncurry g)
      ((volume.restrict (Ici x)).prod (volume.restrict (Ici x))) := by
    have hc : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (-2 * γ * ((p.2 - p.1 : ℝ) : ℂ)) * (innerP p.2 : ℂ) * extIci f p.2) := by
      have := continuous_extIci f; have := continuous_innerP; fun_prop
    exact (hc.measurable.ite (measurableSet_le measurable_fst measurable_snd)
      measurable_const).aestronglyMeasurable
  have hg_slice : ∀ u ≥ x, Integrable (fun t => g u t) (volume.restrict (Ici x)) ∧
      ∫ t in Ici x, g u t = rightRecJ γ f u ∧
      ∫ t in Ici x, ‖g u t‖ ≤ (√2 * ‖f‖) * Real.exp (-(u / √2)) := by
    intro u hu
    have huR : xRight ≤ u := le_trans hx hu
    have hEq : (fun t => g u t) = (Ici u).indicator
        (fun t => Complex.exp (-2 * γ * ((t - u : ℝ) : ℂ)) * (innerP t : ℂ) * extIci f t) := by
      funext t
      by_cases hut : u ≤ t
      · simp [g, hut, indicator_of_mem]
      · simp [g, hut, indicator_of_notMem]
    have hint_u := rightRec_integrableOn hKc zero_le_one hKb f huR
    have hint_x : Integrable (fun t => g u t) (volume.restrict (Ici x)) := by
      rw [hEq, integrable_indicator_iff measurableSet_Ici]
      unfold IntegrableOn
      rw [Measure.restrict_restrict measurableSet_Ici, inter_eq_left.mpr (Ici_subset_Ici.mpr hu)]
      exact hint_u
    have hval : ∫ t in Ici x, g u t = rightRecJ γ f u := by
      rw [hEq, MeasureTheory.integral_indicator measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici, inter_eq_left.mpr (Ici_subset_Ici.mpr hu),
        rightRecJ_eq_exp_sub]
    have hnorm : ∫ t in Ici x, ‖g u t‖ ≤ (√2 * ‖f‖) * Real.exp (-(u / √2)) := by
      have hEqn : (fun t => ‖g u t‖) = (Ici u).indicator
          (fun t => ‖Complex.exp (-2 * γ * ((t - u : ℝ) : ℂ)) * (innerP t : ℂ) * extIci f t‖) := by
        funext t
        have hEq_t := congrFun hEq t
        rw [hEq_t]
        by_cases hut : u ≤ t <;> simp [hut]
      rw [hEqn, MeasureTheory.integral_indicator measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici, inter_eq_left.mpr (Ici_subset_Ici.mpr hu)]
      have hdom : IntegrableOn (fun t : ℝ => ‖f‖ * Real.exp (-(t / √2))) (Ici u) volume :=
        (integrableOn_exp_neg_div_sqrt_two u).1.const_mul _
      calc ∫ t in Ici u, ‖Complex.exp (-2 * γ * ((t - u : ℝ) : ℂ)) * (innerP t : ℂ) * extIci f t‖ ≤
            ∫ t in Ici u, ‖f‖ * Real.exp (-(t / √2)) := by
              refine setIntegral_mono_on hint_u.norm hdom measurableSet_Ici fun t ht => ?_
              have ht0 : 0 ≤ t := le_trans (by norm_num [xRight] : (0 : ℝ) ≤ xRight) (le_trans huR ht)
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have h1 := hKb (t - u) (sub_nonneg.mpr ht)
              have h2 := abs_innerP_le ht0
              have h3 := norm_extIci_le f t
              calc ‖Complex.exp (-2 * γ * ((t - u : ℝ) : ℂ))‖ * |innerP t| * ‖extIci f t‖ ≤
                    1 * Real.exp (-(t / √2)) * ‖f‖ := by gcongr
                _ = ‖f‖ * Real.exp (-(t / √2)) := by ring
        _ = ‖f‖ * (√2 * Real.exp (-(u / √2))) := by
              rw [MeasureTheory.integral_const_mul, (integrableOn_exp_neg_div_sqrt_two u).2]
        _ = (√2 * ‖f‖) * Real.exp (-(u / √2)) := by ring
    exact ⟨hint_x, hval, hnorm⟩
  have hgint : Integrable (Function.uncurry g)
      ((volume.restrict (Ici x)).prod (volume.restrict (Ici x))) := by
    rw [MeasureTheory.integrable_prod_iff hgm]
    refine ⟨?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Ici]
      exact Eventually.of_forall fun u hu => (hg_slice u hu).1
    · have hdom : Integrable (fun u : ℝ => (√2 * ‖f‖) * Real.exp (-(u / √2)))
          (volume.restrict (Ici x)) :=
        (integrableOn_exp_neg_div_sqrt_two x).1.const_mul _
      refine hdom.mono' (hgm.norm.integral_prod_right') ?_
      rw [ae_restrict_iff' measurableSet_Ici]
      refine Eventually.of_forall fun u hu => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (hg_slice u hu).2.2
  have hswap := MeasureTheory.integral_integral_swap hgint
  have hLHS : ∫ u in Ici x, ∫ t in Ici x, g u t = ∫ u in Ici x, rightRecJ γ f u :=
    setIntegral_congr_fun measurableSet_Ici fun u hu => (hg_slice u hu).2.1
  have hRHS : ∫ t in Ici x, ∫ u in Ici x, g u t =
      ∫ t in Ici x, volK γ (t - x) * (innerP t : ℂ) * extIci f t := by
    refine setIntegral_congr_fun measurableSet_Ici fun t ht => ?_
    have hEq : (fun u => g u t) = (Iic t).indicator
        (fun u => Complex.exp (-2 * γ * ((t - u : ℝ) : ℂ)) * (innerP t : ℂ) * extIci f t) := by
      funext u
      by_cases hut : u ≤ t
      · simp [g, hut, indicator_of_mem]
      · simp [g, hut, indicator_of_notMem]
    rw [hEq, MeasureTheory.integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
    have hinter : Iic t ∩ Ici x = Icc x t := by ext s; simp [and_comm]
    rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ht]
    have hmul : (∫ u in x..t, Complex.exp (-2 * γ * ((t - u : ℝ) : ℂ)) * (innerP t : ℂ) * extIci f t) =
        (∫ u in x..t, Complex.exp (-2 * γ * ((t - u : ℝ) : ℂ))) * ((innerP t : ℂ) * extIci f t) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun u _ => by ring
    have hch : (∫ u in x..t, Complex.exp (-2 * γ * ((t - u : ℝ) : ℂ))) = volK γ (t - x) := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun s : ℝ => Complex.exp (-2 * γ * (s : ℂ))) t (a := x) (b := t)
      simpa [volK, sub_self] using h
    rw [hmul, hch, mul_assoc]
  rw [← hLHS, hswap, hRHS]

lemma hasDerivWithinAt_rightRecF {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) {x : ℝ} (hx : xRight ≤ x) :
    HasDerivWithinAt (extIci (rightRecF ℓ)) (-rightRecJ (gammaL ℓ) (rightRecF ℓ) x)
      (Ici xRight) x := by
  have hγ : 0 ≤ (gammaL ℓ).re := by linarith [gammaL_re_ge hℓ]
  let Jext : ℝ → ℂ := fun s => rightRecJ (gammaL ℓ) (rightRecF ℓ) (max s xRight)
  have hJc : ContinuousOn (rightRecJ (gammaL ℓ) (rightRecF ℓ)) (Ici xRight) := fun u hu =>
    (hasDerivWithinAt_rightRecJ hγ (rightRecF ℓ) hu).continuousWithinAt
  have hJext_c : Continuous Jext :=
    hJc.comp_continuous (continuous_id.max continuous_const) fun s => le_max_right s xRight
  have hval : ∀ u ≥ xRight, extIci (rightRecF ℓ) u =
      1 + (∫ s in Ici xRight, rightRecJ (gammaL ℓ) (rightRecF ℓ) s) -
        ∫ s in xRight..u, Jext s := by
    intro u hu
    rw [extIci_eq _ hu, rightRecF_eq hℓ ⟨u, hu⟩, ← integral_rightRecJ_eq hγ (rightRecF ℓ) hu,
      MeasureTheory.integral_Ici_eq_integral_Ioi, MeasureTheory.integral_Ici_eq_integral_Ioi]
    have h1 : IntegrableOn (rightRecJ (gammaL ℓ) (rightRecF ℓ)) (Ioc xRight u) volume :=
      (rightRecJ_integrableOn hγ (rightRecF ℓ) le_rfl).mono_set (fun t ht => le_of_lt ht.1)
    have h2 : IntegrableOn (rightRecJ (gammaL ℓ) (rightRecF ℓ)) (Ioi u) volume :=
      (rightRecJ_integrableOn hγ (rightRecF ℓ) hu).mono_set Ioi_subset_Ici_self
    have hunion : Ioi xRight = Ioc xRight u ∪ Ioi u := by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
      constructor
      · intro ht; by_cases htu : t ≤ u; exact Or.inl ⟨ht, htu⟩; exact Or.inr (lt_of_not_ge htu)
      · rintro (⟨ht, _⟩ | ht); exact ht; exact lt_of_le_of_lt hu ht
    have hdisj : Disjoint (Ioc xRight u) (Ioi u) :=
      disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1.2 h2
    have hcongr : ∫ s in xRight..u, Jext s =
        ∫ s in xRight..u, rightRecJ (gammaL ℓ) (rightRecF ℓ) s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hu] at hs
      simp [Jext, max_eq_left hs.1]
    rw [hcongr, hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi h1 h2,
      intervalIntegral.integral_of_le hu]
    ring
  have hd : HasDerivAt
      (fun u => 1 + (∫ s in Ici xRight, rightRecJ (gammaL ℓ) (rightRecF ℓ) s) -
        ∫ s in xRight..u, Jext s)
      (-Jext x) x := by
    have h1 : HasDerivAt (fun u => ∫ s in xRight..u, Jext s) (Jext x) x :=
      intervalIntegral.integral_hasDerivAt_right (hJext_c.intervalIntegrable xRight x)
        (hJext_c.stronglyMeasurableAtFilter volume (𝓝 x)) hJext_c.continuousAt
    simpa using (hasDerivAt_const x (1 + ∫ s in Ici xRight,
      rightRecJ (gammaL ℓ) (rightRecF ℓ) s)).fun_sub h1
  have hJeq : Jext x = rightRecJ (gammaL ℓ) (rightRecF ℓ) x := by simp [Jext, max_eq_left hx]
  rw [hJeq] at hd
  exact hd.hasDerivWithinAt.congr (fun u hu => hval u hu) (hval x hx)

/-- `f ↦ rightRecJ γ f xRight` as a bounded linear functional, holomorphic for `1/2 < Re γ`. -/
noncomputable def rightRecJEndCLM (γ : ℂ) : (Ici xRight →ᵇ ℂ) →L[ℂ] ℂ :=
  open Classical in
  if h : (1 / 2 : ℝ) ≤ γ.re then
    LinearMap.mkContinuous
      { toFun := fun f => rightRecJ γ f xRight
        map_add' := fun f₁ f₂ => by
          rw [rightRecJ_eq_exp_sub, rightRecJ_eq_exp_sub, rightRecJ_eq_exp_sub]
          have hKc : Continuous (fun r : ℝ => Complex.exp (-2 * γ * (r : ℂ))) := by fun_prop
          have hKb : ∀ r : ℝ, 0 ≤ r → ‖Complex.exp (-2 * γ * (r : ℂ))‖ ≤ 1 := fun r hr => by
            rw [Complex.norm_exp]; apply Real.exp_le_one_iff.mpr
            have : (-2 * γ * (r : ℂ)).re = -2 * γ.re * r := by simp [Complex.mul_re]
            rw [this]; nlinarith
          rw [← integral_add (rightRec_integrableOn hKc zero_le_one hKb f₁ le_rfl)
            (rightRec_integrableOn hKc zero_le_one hKb f₂ le_rfl)]
          refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
          show Complex.exp (-2 * γ * ((t - xRight : ℝ) : ℂ)) * (innerP t : ℂ) *
              (extIci f₁ t + extIci f₂ t) = _
          ring
        map_smul' := fun c f => by
          rw [RingHom.id_apply, smul_eq_mul, rightRecJ_eq_exp_sub, rightRecJ_eq_exp_sub,
            ← MeasureTheory.integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
          show Complex.exp (-2 * γ * ((t - xRight : ℝ) : ℂ)) * (innerP t : ℂ) * (c * extIci f t) = _
          ring }
      (√2 * Real.exp (-(xRight / √2)))
      (fun f => norm_rightRecJ_le (by linarith) f le_rfl)
  else 0

lemma rightRecJEndCLM_apply {γ : ℂ} (hγ : (1 / 2 : ℝ) ≤ γ.re) (f : Ici xRight →ᵇ ℂ) :
    rightRecJEndCLM γ f = rightRecJ γ f xRight := by
  unfold rightRecJEndCLM
  split_ifs with h'
  · rfl
  · exact (h' hγ).elim

lemma rightRecJEndCLM_differentiableAt {γ : ℂ} (hγ : (1 / 2 : ℝ) < γ.re) :
    DifferentiableAt ℂ rightRecJEndCLM γ := by
  let K' : ℝ → ℂ := fun r => (-2 * (r : ℂ)) * Complex.exp (-2 * γ * (r : ℂ))
  have hK'c : Continuous K' := by fun_prop
  have hK'b : ∀ r : ℝ, 0 ≤ r → ‖K' r‖ ≤ 2 := fun r hr => by
    simp only [K', norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr, Complex.norm_exp]
    have : (-2 * γ * (r : ℂ)).re = -2 * γ.re * r := by simp [Complex.mul_re]
    rw [this]
    have h1 : Real.exp (-2 * γ.re * r) ≤ Real.exp (-r) := Real.exp_le_exp.mpr (by nlinarith)
    have h2 : r * Real.exp (-r) ≤ 1 := by
      have h3 : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
      have he : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add]; simp
      have hep := Real.exp_pos (-r)
      nlinarith
    calc 2 * r * Real.exp (-2 * γ.re * r) ≤ 2 * r * Real.exp (-r) := by gcongr
      _ = 2 * (r * Real.exp (-r)) := by ring
      _ ≤ 2 * 1 := by linarith
      _ = 2 := by ring
  let J' : (Ici xRight →ᵇ ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f => ∫ t in Ici xRight, K' (t - xRight) * (innerP t : ℂ) * extIci f t
        map_add' := fun f₁ f₂ => by
          rw [← integral_add (rightRec_integrableOn hK'c (by norm_num) hK'b f₁ le_rfl)
            (rightRec_integrableOn hK'c (by norm_num) hK'b f₂ le_rfl)]
          refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
          show K' (t - xRight) * (innerP t : ℂ) * (extIci f₁ t + extIci f₂ t) = _
          ring
        map_smul' := fun c f => by
          rw [RingHom.id_apply, smul_eq_mul, ← MeasureTheory.integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
          show K' (t - xRight) * (innerP t : ℂ) * (c * extIci f t) = _
          ring }
      (2 * √2 * Real.exp (-(xRight / √2)))
      (fun f => rightRec_norm_le hK'c (by norm_num) hK'b f le_rfl)
  set rad : ℝ := min (1 / 8) (γ.re - 1 / 2)
  have hrad : 0 < rad := lt_min (by norm_num) (by linarith)
  refine (hasDerivAt_of_quadratic_remainder (f := rightRecJEndCLM) (f' := J') (r := rad)
    (C := 64 * √2 * Real.exp (-(xRight / √2))) hrad (by positivity) fun d hd => ?_).differentiableAt
  have hd8 : ‖d‖ ≤ 1 / 8 := (lt_of_lt_of_le hd (min_le_left _ _)).le
  have hγd : (1 / 2 : ℝ) ≤ (γ + d).re := by
    have h1 := Complex.abs_re_le_norm d
    have h2 : ‖d‖ < γ.re - 1 / 2 := lt_of_lt_of_le hd (min_le_right _ _)
    simp only [Complex.add_re]
    linarith [(abs_le.mp h1).1]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  change ‖rightRecJEndCLM (γ + d) f - rightRecJEndCLM γ f - d * J' f‖ ≤ _
  rw [rightRecJEndCLM_apply hγd, rightRecJEndCLM_apply hγ.le, rightRecJ_eq_exp_sub, rightRecJ_eq_exp_sub]
  change ‖(∫ t in Ici xRight, Complex.exp (-2 * (γ + d) * ((t - xRight : ℝ) : ℂ)) * (innerP t : ℂ) * extIci f t) -
      (∫ t in Ici xRight, Complex.exp (-2 * γ * ((t - xRight : ℝ) : ℂ)) * (innerP t : ℂ) * extIci f t) -
      d * ∫ t in Ici xRight, K' (t - xRight) * (innerP t : ℂ) * extIci f t‖ ≤ _
  have hKb1 : ∀ (z : ℂ), (1 / 2 : ℝ) ≤ z.re → ∀ r : ℝ, 0 ≤ r →
      ‖Complex.exp (-2 * z * (r : ℂ))‖ ≤ 1 := fun z hz r hr => by
    rw [Complex.norm_exp]; apply Real.exp_le_one_iff.mpr
    have : (-2 * z * (r : ℂ)).re = -2 * z.re * r := by simp [Complex.mul_re]
    rw [this]; nlinarith
  have i1 := rightRec_integrableOn (by fun_prop) zero_le_one (hKb1 (γ + d) hγd) f le_rfl
  have i2 := rightRec_integrableOn (by fun_prop) zero_le_one (hKb1 γ hγ.le) f le_rfl
  have i3 := (rightRec_integrableOn hK'c (by norm_num) hK'b f le_rfl).const_mul d
  have i12 : IntegrableOn (fun t : ℝ =>
      Complex.exp (-2 * (γ + d) * ((t - xRight : ℝ) : ℂ)) * (innerP t : ℂ) * extIci f t -
        Complex.exp (-2 * γ * ((t - xRight : ℝ) : ℂ)) * (innerP t : ℂ) * extIci f t)
      (Ici xRight) volume := i1.sub i2
  rw [← MeasureTheory.integral_const_mul, ← integral_sub i1 i2, ← integral_sub i12 i3]
  let Krem : ℝ → ℂ := fun r =>
    Complex.exp (-2 * (γ + d) * (r : ℂ)) - Complex.exp (-2 * γ * (r : ℂ)) - d * K' r
  have hKrem_c : Continuous Krem := by unfold Krem K'; fun_prop
  have hKrem_b : ∀ r : ℝ, 0 ≤ r → ‖Krem r‖ ≤ 64 * ‖d‖ ^ 2 := fun r hr => by
    have heq : Krem r = Complex.exp (-2 * γ * (r : ℂ)) *
        (Complex.exp (-2 * d * (r : ℂ)) - 1 - (-2 * d * (r : ℂ))) := by
      unfold Krem K'
      have hexp : Complex.exp (-2 * (γ + d) * (r : ℂ)) =
          Complex.exp (-2 * γ * (r : ℂ)) * Complex.exp (-2 * d * (r : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [heq, norm_mul, Complex.norm_exp]
    have hrem := norm_exp_sub_one_sub_le (-2 * d * (r : ℂ))
    have hwn : ‖-2 * d * (r : ℂ)‖ = 2 * ‖d‖ * r := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hr]
    rw [hwn] at hrem
    have hre1 : (-2 * γ * (r : ℂ)).re ≤ -r := by
      have : (-2 * γ * (r : ℂ)).re = -2 * γ.re * r := by simp [Complex.mul_re]
      rw [this]; nlinarith
    have hre2 : 2 * ‖d‖ * r ≤ r / 4 := by nlinarith
    have hr_exp : r ≤ 4 * Real.exp (r / 4) := by linarith [Real.add_one_le_exp (r / 4)]
    have hr2 : r ^ 2 ≤ 16 * Real.exp (r / 2) := by
      calc r ^ 2 ≤ (4 * Real.exp (r / 4)) ^ 2 := pow_le_pow_left₀ hr hr_exp 2
        _ = 16 * (Real.exp (r / 4) * Real.exp (r / 4)) := by ring
        _ = 16 * Real.exp (r / 2) := by rw [← Real.exp_add]; congr 2; ring
    calc Real.exp (-2 * γ * (r : ℂ)).re *
            ‖Complex.exp (-2 * d * (r : ℂ)) - 1 - (-2 * d * (r : ℂ))‖ ≤
          Real.exp (-r) * ((2 * ‖d‖ * r) ^ 2 * Real.exp (r / 4)) := by
            gcongr
            exact hrem.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre2) (sq_nonneg _))
      _ = 4 * ‖d‖ ^ 2 * r ^ 2 * Real.exp (-(3 / 4 : ℝ) * r) := by
            have : Real.exp (-r) * Real.exp (r / 4) = Real.exp (-(3 / 4 : ℝ) * r) := by
              rw [← Real.exp_add]; congr 1; ring
            linear_combination (4 * ‖d‖ ^ 2 * r ^ 2) * this
      _ ≤ 4 * ‖d‖ ^ 2 * (16 * Real.exp (r / 2)) * Real.exp (-(3 / 4 : ℝ) * r) := by gcongr
      _ = 64 * ‖d‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * r) := by
            have : Real.exp (r / 2) * Real.exp (-(3 / 4 : ℝ) * r) = Real.exp (-(1 / 4 : ℝ) * r) := by
              rw [← Real.exp_add]; congr 1; ring
            linear_combination (64 * ‖d‖ ^ 2) * this
      _ ≤ 64 * ‖d‖ ^ 2 * 1 := by
            have : Real.exp (-(1 / 4 : ℝ) * r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            gcongr
      _ = 64 * ‖d‖ ^ 2 := mul_one _
  have hcongr : (∫ t in Ici xRight,
        (Complex.exp (-2 * (γ + d) * ((t - xRight : ℝ) : ℂ)) * (innerP t : ℂ) * extIci f t -
          Complex.exp (-2 * γ * ((t - xRight : ℝ) : ℂ)) * (innerP t : ℂ) * extIci f t -
          d * (K' (t - xRight) * (innerP t : ℂ) * extIci f t))) =
      ∫ t in Ici xRight, Krem (t - xRight) * (innerP t : ℂ) * extIci f t := by
    refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
    simp only [Krem]; ring
  rw [hcongr]
  have hbd := rightRec_norm_le hKrem_c (by positivity) hKrem_b f le_rfl
  linarith

/-- The normalized recessive solution `ũ_+^ℓ(x) = C₊ e^{-γ(ℓ) x} f_+^ℓ(x)` on `[xRight, ∞)`. -/
noncomputable def rightRecU (ℓ : ℂ) (x : ℝ) : ℂ :=
  (Cplus : ℂ) * Complex.exp (-gammaL ℓ * (x : ℂ)) * extIci (rightRecF ℓ) x

/-- Its derivative `(ũ_+^ℓ)'(x)` on `[xRight, ∞)`. -/
noncomputable def rightRecU' (ℓ : ℂ) (x : ℝ) : ℂ :=
  (Cplus : ℂ) * Complex.exp (-gammaL ℓ * (x : ℂ)) *
    (-gammaL ℓ * extIci (rightRecF ℓ) x - rightRecJ (gammaL ℓ) (rightRecF ℓ) x)

lemma rightRecU_even (ℓ : ℂ) (x : ℝ) :
    rightRecU (-ℓ) x = rightRecU ℓ x ∧ rightRecU' (-ℓ) x = rightRecU' ℓ x := by
  unfold rightRecU rightRecU'
  rw [gammaL_even, rightRecF_even]
  exact ⟨rfl, rfl⟩

lemma rightRecU_norm_le {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) (x : ℝ) :
    ‖rightRecU ℓ x‖ ≤ 4 * Real.exp (-(gammaL ℓ).re * x) := by
  unfold rightRecU
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Cplus_pos,
    Complex.norm_exp]
  have hre : (-gammaL ℓ * (x : ℂ)).re = -(gammaL ℓ).re * x := by simp [Complex.mul_re]
  rw [hre]
  have h1 : Cplus < 2 := Cplus_lt_two
  have h2 : ‖extIci (rightRecF ℓ) x‖ ≤ 2 := (norm_extIci_le _ x).trans (rightRecF_norm_le hℓ)
  have he := Real.exp_pos (-(gammaL ℓ).re * x)
  have hCp := Cplus_pos
  have h12 : Cplus * ‖extIci (rightRecF ℓ) x‖ ≤ 4 := by nlinarith [norm_nonneg (extIci (rightRecF ℓ) x)]
  nlinarith

lemma rightRecU_hasDerivWithinAt {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) {x : ℝ} (hx : xRight ≤ x) :
    HasDerivWithinAt (rightRecU ℓ) (rightRecU' ℓ x) (Ici xRight) x ∧
      HasDerivWithinAt (rightRecU' ℓ) (((innerQ x : ℂ) + ℓ ^ 2) * rightRecU ℓ x) (Ici xRight) x := by
  have hγ : 0 ≤ (gammaL ℓ).re := by linarith [gammaL_re_ge hℓ]
  have hexp : HasDerivAt (fun t : ℝ => (Cplus : ℂ) * Complex.exp (-gammaL ℓ * (t : ℂ)))
      ((Cplus : ℂ) * (-gammaL ℓ * Complex.exp (-gammaL ℓ * (x : ℂ)))) x := by
    have ht : HasDerivAt (fun t : ℝ => -gammaL ℓ * (t : ℂ)) (-gammaL ℓ) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-gammaL ℓ)
    exact (ht.cexp.congr_deriv (by ring)).const_mul (Cplus : ℂ)
  have hf := hasDerivWithinAt_rightRecF hℓ hx
  have hJ := hasDerivWithinAt_rightRecJ hγ (rightRecF ℓ) hx
  constructor
  · refine (hexp.hasDerivWithinAt.mul hf).congr_deriv ?_
    unfold rightRecU'; ring
  · have hinner : HasDerivWithinAt
        (fun t => -gammaL ℓ * extIci (rightRecF ℓ) t - rightRecJ (gammaL ℓ) (rightRecF ℓ) t)
        (-gammaL ℓ * (-rightRecJ (gammaL ℓ) (rightRecF ℓ) x) -
          (2 * gammaL ℓ * rightRecJ (gammaL ℓ) (rightRecF ℓ) x -
            (innerP x : ℂ) * extIci (rightRecF ℓ) x)) (Ici xRight) x :=
      (hf.const_mul (-gammaL ℓ)).sub hJ
    refine (hexp.hasDerivWithinAt.mul hinner).congr_deriv ?_
    have hsq : gammaL ℓ ^ 2 = (1 / 2 : ℂ) + ℓ ^ 2 := gammaL_sq (by linarith)
    have hp : (innerP x : ℂ) = (innerQ x : ℂ) - 1 / 2 := by unfold innerP; push_cast; ring
    unfold rightRecU
    linear_combination ((Cplus : ℂ) * Complex.exp (-gammaL ℓ * (x : ℂ)) * extIci (rightRecF ℓ) x) *
      (hsq + hp)

lemma rightRecU_differentiableAt {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) (x : ℝ) :
    DifferentiableAt ℂ (fun z => rightRecU z x) ℓ := by
  have he : DifferentiableAt ℂ (fun z : ℂ => (Cplus : ℂ) * Complex.exp (-gammaL z * (x : ℂ))) ℓ :=
    ((((gammaL_differentiableAt (by linarith)).neg).mul_const (x : ℂ)).cexp).const_mul (Cplus : ℂ)
  have hf : DifferentiableAt ℂ (fun z => extIci (rightRecF z) x) ℓ := by
    let p : Ici xRight := ⟨max x xRight, le_max_right x xRight⟩
    have hcomp : DifferentiableAt ℂ (bcfEvalCLM p ∘ rightRecF) ℓ :=
      (bcfEvalCLM p).differentiableAt.comp ℓ (rightRecF_differentiableAt hℓ)
    exact hcomp
  exact he.fun_mul hf

lemma rightRecU'_xRight_differentiableAt {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) :
    DifferentiableAt ℂ (fun z => rightRecU' z xRight) ℓ := by
  have hγ : (1 / 2 : ℝ) < (gammaL ℓ).re := by linarith [gammaL_re_ge hℓ]
  have he : DifferentiableAt ℂ (fun z : ℂ => (Cplus : ℂ) * Complex.exp (-gammaL z * (xRight : ℂ))) ℓ :=
    ((((gammaL_differentiableAt (by linarith)).neg).mul_const (xRight : ℂ)).cexp).const_mul (Cplus : ℂ)
  have hf : DifferentiableAt ℂ (fun z => extIci (rightRecF z) xRight) ℓ := by
    let p : Ici xRight := ⟨max xRight xRight, le_max_right xRight xRight⟩
    have hcomp : DifferentiableAt ℂ (bcfEvalCLM p ∘ rightRecF) ℓ :=
      (bcfEvalCLM p).differentiableAt.comp ℓ (rightRecF_differentiableAt hℓ)
    exact hcomp
  have hJ : DifferentiableAt ℂ (fun z => rightRecJ (gammaL z) (rightRecF z) xRight) ℓ := by
    have hloc : ∀ᶠ z in 𝓝 ℓ, rightRecJ (gammaL z) (rightRecF z) xRight =
        rightRecJEndCLM (gammaL z) (rightRecF z) := by
      have hcont : ContinuousAt (fun z => (gammaL z).re) ℓ :=
        Complex.continuous_re.continuousAt.comp (gammaL_differentiableAt (by linarith)).continuousAt
      filter_upwards [hcont.eventually (lt_mem_nhds hγ)] with z hz
      rw [rightRecJEndCLM_apply hz.le]
    have hclm : DifferentiableAt ℂ (fun z => rightRecJEndCLM (gammaL z)) ℓ :=
      (rightRecJEndCLM_differentiableAt hγ).comp ℓ (gammaL_differentiableAt (by linarith))
    exact (hclm.clm_apply (rightRecF_differentiableAt hℓ)).congr_of_eventuallyEq hloc
  exact he.fun_mul ((((gammaL_differentiableAt (by linarith)).neg).fun_mul hf).fun_sub hJ)

lemma rightRecU_conj {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) (x : ℝ) :
    rightRecU (conj ℓ) x = conj (rightRecU ℓ x) := by
  unfold rightRecU
  rw [gammaL_conj (by linarith), rightRecF_conj hℓ, extIci_conj, map_mul, map_mul,
    Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2; simp [map_mul, map_neg]

lemma rightRecU'_conj {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) {x : ℝ} (hx : xRight ≤ x) :
    rightRecU' (conj ℓ) x = conj (rightRecU' ℓ x) := by
  have hγ : 0 ≤ (gammaL ℓ).re := by linarith [gammaL_re_ge hℓ]
  unfold rightRecU'
  rw [gammaL_conj (by linarith), rightRecF_conj hℓ, extIci_conj, rightRecJ_conj hγ (rightRecF ℓ) hx,
    map_mul, map_mul, map_sub, map_mul, map_neg, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2; simp [map_mul, map_neg]

/-! #### Forward Volterra propagation on `[xRight, ∞)` -/

private lemma rightFwd_norm_le {K : ℝ → ℂ} (hKc : Continuous K) {M : ℝ} (hM : 0 ≤ M)
    (hKb : ∀ r : ℝ, 0 ≤ r → ‖K r‖ ≤ M) (g : Ici xRight →ᵇ ℂ) {x : ℝ} (hx : xRight ≤ x) :
    ‖∫ t in xRight..x, K (x - t) * (innerP t : ℂ) * extIci g t‖ ≤
      M * √2 * Real.exp (-(xRight / √2)) * ‖g‖ := by
  have h1 : ‖∫ t in xRight..x, K (x - t) * (innerP t : ℂ) * extIci g t‖ ≤
      ∫ t in xRight..x, (M * ‖g‖) * Real.exp (-(t / √2)) := by
    calc ‖∫ t in xRight..x, K (x - t) * (innerP t : ℂ) * extIci g t‖ ≤
          ∫ t in xRight..x, ‖K (x - t) * (innerP t : ℂ) * extIci g t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx
      _ ≤ ∫ t in xRight..x, (M * ‖g‖) * Real.exp (-(t / √2)) := by
            refine intervalIntegral.integral_mono_on hx ?_ ?_ fun t ht => ?_
            · have := continuous_extIci g; have := continuous_innerP
              exact (by fun_prop : Continuous fun t : ℝ =>
                ‖K (x - t) * (innerP t : ℂ) * extIci g t‖).intervalIntegrable _ _
            · exact (by fun_prop : Continuous fun t : ℝ =>
                (M * ‖g‖) * Real.exp (-(t / √2))).intervalIntegrable _ _
            · have ht0 : 0 ≤ t := le_trans (by norm_num [xRight] : (0 : ℝ) ≤ xRight) ht.1
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have hk := hKb (x - t) (sub_nonneg.mpr ht.2)
              have hp := abs_innerP_le ht0
              have hg := norm_extIci_le g t
              calc ‖K (x - t)‖ * |innerP t| * ‖extIci g t‖ ≤ M * Real.exp (-(t / √2)) * ‖g‖ := by gcongr
                _ = (M * ‖g‖) * Real.exp (-(t / √2)) := by ring
  have h2 : ∫ t in xRight..x, (M * ‖g‖) * Real.exp (-(t / √2)) ≤
      ∫ t in Ici xRight, (M * ‖g‖) * Real.exp (-(t / √2)) := by
    rw [intervalIntegral.integral_of_le hx]
    refine setIntegral_mono_set ((integrableOn_exp_neg_div_sqrt_two xRight).1.const_mul _)
      (Eventually.of_forall fun t => by positivity)
      (Eventually.of_forall fun t ht => le_of_lt ht.1)
  calc ‖∫ t in xRight..x, K (x - t) * (innerP t : ℂ) * extIci g t‖ ≤
        ∫ t in Ici xRight, (M * ‖g‖) * Real.exp (-(t / √2)) := h1.trans h2
    _ = (M * ‖g‖) * (√2 * Real.exp (-(xRight / √2))) := by
          rw [MeasureTheory.integral_const_mul, (integrableOn_exp_neg_div_sqrt_two xRight).2]
    _ = M * √2 * Real.exp (-(xRight / √2)) * ‖g‖ := by ring

private lemma continuous_rightFwd_integral {K : ℝ → ℂ} (hKc : Continuous K) {M : ℝ} (hM : 0 ≤ M)
    (hKb : ∀ r : ℝ, 0 ≤ r → ‖K r‖ ≤ M) (g : Ici xRight →ᵇ ℂ) :
    Continuous fun x : Ici xRight =>
      ∫ t in xRight..(x : ℝ), K ((x : ℝ) - t) * (innerP t : ℂ) * extIci g t := by
  let F : Ici xRight → ℝ → ℂ := fun x t =>
    (Ioc xRight (x : ℝ)).indicator (fun t => K ((x : ℝ) - t) * (innerP t : ℂ) * extIci g t) t
  have heq : (fun x : Ici xRight =>
        ∫ t in xRight..(x : ℝ), K ((x : ℝ) - t) * (innerP t : ℂ) * extIci g t) =
      fun x => ∫ t, F x t := by
    funext x
    rw [intervalIntegral.integral_of_le x.2, MeasureTheory.integral_indicator measurableSet_Ioc]
  rw [heq]
  let bound : ℝ → ℝ := (Ici xRight).indicator (fun t => (M * ‖g‖) * Real.exp (-(t / √2)))
  have hbound : Integrable bound volume := by
    rw [integrable_indicator_iff measurableSet_Ici]
    exact (integrableOn_exp_neg_div_sqrt_two xRight).1.const_mul _
  refine continuous_iff_continuousAt.mpr fun x₀ =>
    MeasureTheory.continuousAt_of_dominated (bound := bound) ?_ ?_ hbound ?_
  · refine Eventually.of_forall fun x => ?_
    have hc : Continuous fun t : ℝ => K ((x : ℝ) - t) * (innerP t : ℂ) * extIci g t :=
      ((hKc.comp (continuous_const.sub continuous_id)).mul
        (Complex.continuous_ofReal.comp continuous_innerP)).mul (continuous_extIci g)
    exact hc.aestronglyMeasurable.indicator measurableSet_Ioc
  · refine Eventually.of_forall fun x => Eventually.of_forall fun t => ?_
    simp only [F, bound]
    by_cases ht : t ∈ Ioc xRight (x : ℝ)
    · have htR : xRight ≤ t := le_of_lt ht.1
      have ht0 : 0 ≤ t := le_trans (by norm_num [xRight] : (0 : ℝ) ≤ xRight) htR
      rw [indicator_of_mem ht, indicator_of_mem htR, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have h1 := hKb ((x : ℝ) - t) (sub_nonneg.mpr ht.2)
      have h2 := abs_innerP_le ht0
      have h3 := norm_extIci_le g t
      calc ‖K ((x : ℝ) - t)‖ * |innerP t| * ‖extIci g t‖ ≤ M * Real.exp (-(t / √2)) * ‖g‖ := by gcongr
        _ = (M * ‖g‖) * Real.exp (-(t / √2)) := by ring
    · rw [indicator_of_notMem ht, norm_zero]
      by_cases htR : xRight ≤ t
      · rw [indicator_of_mem htR]; positivity
      · rw [indicator_of_notMem htR]
  · have hae : ∀ᵐ t ∂volume, t ≠ (x₀ : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hae] with t ht
    by_cases htR : xRight < t
    · have hcont_t : ContinuousAt (fun x : Ici xRight => K ((x : ℝ) - t) * (innerP t : ℂ) * extIci g t) x₀ :=
        (((hKc.comp (continuous_subtype_val.sub continuous_const)).mul continuous_const).mul
          continuous_const).continuousAt
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · have hev : ∀ᶠ x in 𝓝 x₀, F x t = K ((x : ℝ) - t) * (innerP t : ℂ) * extIci g t := by
          have hopen : {x : Ici xRight | t < (x : ℝ)} ∈ 𝓝 x₀ :=
            (isOpen_lt continuous_const continuous_subtype_val).mem_nhds hlt
          filter_upwards [hopen] with x hx
          simp only [F]
          exact indicator_of_mem (show t ∈ Ioc xRight (x : ℝ) from ⟨htR, le_of_lt hx⟩) _
        exact hcont_t.congr_of_eventuallyEq hev
      · have hev : ∀ᶠ x in 𝓝 x₀, F x t = 0 := by
          have hopen : {x : Ici xRight | (x : ℝ) < t} ∈ 𝓝 x₀ :=
            (isOpen_lt continuous_subtype_val continuous_const).mem_nhds hgt
          filter_upwards [hopen] with x hx
          simp only [F]
          exact indicator_of_notMem (show t ∉ Ioc xRight (x : ℝ) from fun h => not_le.mpr hx h.2) _
        exact continuousAt_const.congr_of_eventuallyEq hev
    · have h0 : ∀ x : Ici xRight, F x t = 0 := fun x => by
        simp only [F]
        exact indicator_of_notMem (show t ∉ Ioc xRight (x : ℝ) from fun h => htR h.1) _
      exact continuousAt_const.congr_of_eventuallyEq (Eventually.of_forall h0)

/-- Constructor for forward right Volterra operators on `Ici xRight →ᵇ ℂ`. -/
noncomputable def mkRightFwdCLM (K : ℝ → ℂ) (hKc : Continuous K) (M : ℝ) (hM : 0 ≤ M)
    (hKb : ∀ r : ℝ, 0 ≤ r → ‖K r‖ ≤ M) :
    (Ici xRight →ᵇ ℂ) →L[ℂ] (Ici xRight →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g =>
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun x : Ici xRight => ∫ t in xRight..(x : ℝ), K ((x : ℝ) - t) * (innerP t : ℂ) * extIci g t)
          (continuous_rightFwd_integral hKc hM hKb g)
          ((M * √2 * Real.exp (-(xRight / √2))) * ‖g‖)
          (fun x => rightFwd_norm_le hKc hM hKb g x.2)
      map_add' := fun g₁ g₂ => by
        ext x
        change (∫ t in xRight..(x : ℝ), K ((x : ℝ) - t) * (innerP t : ℂ) * extIci (g₁ + g₂) t) =
          (∫ t in xRight..(x : ℝ), K ((x : ℝ) - t) * (innerP t : ℂ) * extIci g₁ t) +
          (∫ t in xRight..(x : ℝ), K ((x : ℝ) - t) * (innerP t : ℂ) * extIci g₂ t)
        have hi : ∀ g : Ici xRight →ᵇ ℂ, IntervalIntegrable
            (fun t : ℝ => K ((x : ℝ) - t) * (innerP t : ℂ) * extIci g t) volume xRight (x : ℝ) := fun g =>
          (((hKc.comp (continuous_const.sub continuous_id)).mul
            (Complex.continuous_ofReal.comp continuous_innerP)).mul (continuous_extIci g)).intervalIntegrable _ _
        rw [← intervalIntegral.integral_add (hi g₁) (hi g₂)]
        refine intervalIntegral.integral_congr fun t _ => ?_
        show K ((x : ℝ) - t) * (innerP t : ℂ) * (extIci g₁ t + extIci g₂ t) = _
        ring
      map_smul' := fun c g => by
        ext x
        change (∫ t in xRight..(x : ℝ), K ((x : ℝ) - t) * (innerP t : ℂ) * extIci (c • g) t) =
          c * (∫ t in xRight..(x : ℝ), K ((x : ℝ) - t) * (innerP t : ℂ) * extIci g t)
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        show K ((x : ℝ) - t) * (innerP t : ℂ) * (c * extIci g t) = _
        ring }
    (M * √2 * Real.exp (-(xRight / √2)))
    (fun g => (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x =>
      rightFwd_norm_le hKc hM hKb g x.2)

lemma norm_mkRightFwdCLM_le {K : ℝ → ℂ} (hKc : Continuous K) {M : ℝ} (hM : 0 ≤ M)
    (hKb : ∀ r : ℝ, 0 ≤ r → ‖K r‖ ≤ M) :
    ‖mkRightFwdCLM K hKc M hM hKb‖ ≤ M * √2 * Real.exp (-(xRight / √2)) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The forward right Volterra operator `(L_fwd(γ) g)(x) = ∫_{xRight}^x volK γ (x - t) p(t) g(t) dt`. -/
noncomputable def rightFwdOp (γ : ℂ) : (Ici xRight →ᵇ ℂ) →L[ℂ] (Ici xRight →ᵇ ℂ) :=
  open Classical in
  if h : (1 / 2 : ℝ) ≤ γ.re then
    mkRightFwdCLM (volK γ) (continuous_volK γ) 1 zero_le_one fun _ hr =>
      (norm_volK_le_of_re_pos (by norm_num : (0 : ℝ) < 1 / 2) h hr).trans (by norm_num)
  else 0

lemma rightFwdOp_apply {γ : ℂ} (hγ : (1 / 2 : ℝ) ≤ γ.re) (g : Ici xRight →ᵇ ℂ) (x : Ici xRight) :
    rightFwdOp γ g x = ∫ t in xRight..(x : ℝ), volK γ ((x : ℝ) - t) * (innerP t : ℂ) * extIci g t := by
  unfold rightFwdOp
  split_ifs with h'
  · rfl
  · exact (h' hγ).elim

lemma norm_rightFwdOp_le {γ : ℂ} (hγ : (1 / 2 : ℝ) ≤ γ.re) : ‖rightFwdOp γ‖ ≤ 1 / 2 := by
  unfold rightFwdOp
  split_ifs with h'
  · have h1 := norm_mkRightFwdCLM_le (continuous_volK γ) zero_le_one
      (fun _ hr => (norm_volK_le_of_re_pos (by norm_num) h' hr).trans (by norm_num))
    have h2 := exp_neg_xRight_div_sqrt_two_lt
    linarith
  · exact (h' hγ).elim

lemma rightFwdOp_conj {γ : ℂ} (hγ : (1 / 2 : ℝ) ≤ γ.re) (g : Ici xRight →ᵇ ℂ) :
    rightFwdOp (conj γ) (bcfConj g) = bcfConj (rightFwdOp γ g) := by
  have hγc : (1 / 2 : ℝ) ≤ (conj γ).re := by simpa using hγ
  ext x
  rw [rightFwdOp_apply hγc, bcfConj_apply, rightFwdOp_apply hγ]
  have hint : IntervalIntegrable
      (fun t : ℝ => volK γ ((x : ℝ) - t) * (innerP t : ℂ) * extIci g t) volume xRight (x : ℝ) :=
    (((continuous_volK γ).comp (continuous_const.sub continuous_id)).mul
      (Complex.continuous_ofReal.comp continuous_innerP)).mul (continuous_extIci g)
      |>.intervalIntegrable _ _
  rw [conj_intervalIntegral hint]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [volK_conj, extIci_conj, map_mul, map_mul, Complex.conj_ofReal]

lemma rightFwdOp_differentiableAt {γ : ℂ} (hγ : (1 / 2 : ℝ) < γ.re) :
    DifferentiableAt ℂ rightFwdOp γ := by
  let L' : (Ici xRight →ᵇ ℂ) →L[ℂ] (Ici xRight →ᵇ ℂ) :=
    mkRightFwdCLM (volK' γ) (continuous_volK' γ) 2 (by norm_num) fun _ hr =>
      norm_volK'_le_of_re_pos hγ.le hr
  set rad : ℝ := min (1 / 8) (γ.re - 1 / 2)
  have hrad : 0 < rad := lt_min (by norm_num) (by linarith)
  refine (hasDerivAt_of_quadratic_remainder (f := rightFwdOp) (f' := L') (r := rad)
    (C := 512 * √2 * Real.exp (-(xRight / √2))) hrad (by positivity) fun d hd => ?_).differentiableAt
  have hd8 : ‖d‖ ≤ 1 / 8 := (lt_of_lt_of_le hd (min_le_left _ _)).le
  have hγd : (1 / 2 : ℝ) ≤ (γ + d).re := by
    have h1 := Complex.abs_re_le_norm d
    have h2 : ‖d‖ < γ.re - 1 / 2 := lt_of_lt_of_le hd (min_le_right _ _)
    simp only [Complex.add_re]
    linarith [(abs_le.mp h1).1]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  change ‖rightFwdOp (γ + d) g x - rightFwdOp γ g x - d * L' g x‖ ≤ _
  rw [rightFwdOp_apply hγd, rightFwdOp_apply hγ.le]
  change ‖(∫ t in xRight..(x : ℝ), volK (γ + d) ((x : ℝ) - t) * (innerP t : ℂ) * extIci g t) -
      (∫ t in xRight..(x : ℝ), volK γ ((x : ℝ) - t) * (innerP t : ℂ) * extIci g t) -
      d * ∫ t in xRight..(x : ℝ), volK' γ ((x : ℝ) - t) * (innerP t : ℂ) * extIci g t‖ ≤ _
  have hi : ∀ (K : ℝ → ℂ), Continuous K → IntervalIntegrable
      (fun t : ℝ => K ((x : ℝ) - t) * (innerP t : ℂ) * extIci g t) volume xRight (x : ℝ) := fun K hKc =>
    (((hKc.comp (continuous_const.sub continuous_id)).mul
      (Complex.continuous_ofReal.comp continuous_innerP)).mul (continuous_extIci g)).intervalIntegrable _ _
  have i1 := hi (volK (γ + d)) (continuous_volK (γ + d))
  have i2 := hi (volK γ) (continuous_volK γ)
  have i3 := (hi (volK' γ) (continuous_volK' γ)).const_mul d
  have i12 : IntervalIntegrable (fun t : ℝ =>
      volK (γ + d) ((x : ℝ) - t) * (innerP t : ℂ) * extIci g t -
        volK γ ((x : ℝ) - t) * (innerP t : ℂ) * extIci g t) volume xRight (x : ℝ) := i1.sub i2
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 i2,
    ← intervalIntegral.integral_sub i12 i3]
  let Krem : ℝ → ℂ := fun r => volK (γ + d) r - volK γ r - d * volK' γ r
  have hKrem_c : Continuous Krem :=
    ((continuous_volK (γ + d)).sub (continuous_volK γ)).sub (continuous_const.mul (continuous_volK' γ))
  have hKrem_b : ∀ r : ℝ, 0 ≤ r → ‖Krem r‖ ≤ 512 * ‖d‖ ^ 2 := fun r hr =>
    norm_volK_sub_taylor_pos hγ.le hd8 hr
  have hcongr : (∫ t in xRight..(x : ℝ),
        (volK (γ + d) ((x : ℝ) - t) * (innerP t : ℂ) * extIci g t -
          volK γ ((x : ℝ) - t) * (innerP t : ℂ) * extIci g t -
          d * (volK' γ ((x : ℝ) - t) * (innerP t : ℂ) * extIci g t))) =
      ∫ t in xRight..(x : ℝ), Krem ((x : ℝ) - t) * (innerP t : ℂ) * extIci g t := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Krem]; ring
  rw [hcongr]
  have hbd := rightFwd_norm_le hKrem_c (by positivity) hKrem_b g x.2
  linarith

/-- The exponentially decaying basis function `x ↦ e^{-2γ(x - xRight)}` in `Ici xRight →ᵇ ℂ`. -/
noncomputable def rightFwdExp (γ : ℂ) : Ici xRight →ᵇ ℂ :=
  open Classical in
  if h : (1 / 2 : ℝ) ≤ γ.re then
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : Ici xRight => Complex.exp (-2 * γ * (((x : ℝ) - xRight : ℝ) : ℂ)))
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_subtype_val.sub continuous_const))))
      1
      (fun x => by
        rw [Complex.norm_exp]; apply Real.exp_le_one_iff.mpr
        have : (-2 * γ * (((x : ℝ) - xRight : ℝ) : ℂ)).re = -2 * γ.re * ((x : ℝ) - xRight) := by
          simp [Complex.mul_re]
        rw [this]; nlinarith [sub_nonneg.mpr (mem_Ici.mp x.2)])
  else 0

lemma rightFwdExp_apply {γ : ℂ} (hγ : (1 / 2 : ℝ) ≤ γ.re) (x : Ici xRight) :
    rightFwdExp γ x = Complex.exp (-2 * γ * (((x : ℝ) - xRight : ℝ) : ℂ)) := by
  unfold rightFwdExp
  split_ifs with h'
  · rfl
  · exact (h' hγ).elim

lemma norm_rightFwdExp_le {γ : ℂ} (hγ : (1 / 2 : ℝ) ≤ γ.re) : ‖rightFwdExp γ‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x => by
    rw [rightFwdExp_apply hγ, Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have : (-2 * γ * (((x : ℝ) - xRight : ℝ) : ℂ)).re = -2 * γ.re * ((x : ℝ) - xRight) := by
      simp [Complex.mul_re]
    rw [this]; nlinarith [sub_nonneg.mpr (mem_Ici.mp x.2)]

lemma rightFwdExp_conj {γ : ℂ} (hγ : (1 / 2 : ℝ) ≤ γ.re) :
    rightFwdExp (conj γ) = bcfConj (rightFwdExp γ) := by
  have hγc : (1 / 2 : ℝ) ≤ (conj γ).re := by simpa using hγ
  ext x
  rw [rightFwdExp_apply hγc, bcfConj_apply, rightFwdExp_apply hγ, ← Complex.exp_conj]
  congr 1; simp [map_mul, map_neg, map_ofNat]

lemma rightFwdExp_differentiableAt {γ : ℂ} (hγ : (1 / 2 : ℝ) < γ.re) :
    DifferentiableAt ℂ rightFwdExp γ := by
  let E' : Ici xRight →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : Ici xRight => (-2 * (((x : ℝ) - xRight : ℝ) : ℂ)) *
        Complex.exp (-2 * γ * (((x : ℝ) - xRight : ℝ) : ℂ)))
      ((continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_subtype_val.sub continuous_const))).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_subtype_val.sub continuous_const)))))
      2
      (fun x => by
        set r : ℝ := (x : ℝ) - xRight
        have hr : 0 ≤ r := sub_nonneg.mpr x.2
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hr, Complex.norm_exp]
        have : (-2 * γ * (r : ℂ)).re = -2 * γ.re * r := by simp [Complex.mul_re]
        rw [this]
        have h1 : Real.exp (-2 * γ.re * r) ≤ Real.exp (-r) := Real.exp_le_exp.mpr (by nlinarith)
        have h2 : r * Real.exp (-r) ≤ 1 := by
          have h3 : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
          have he : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add]; simp
          have hep := Real.exp_pos (-r)
          nlinarith
        calc 2 * r * Real.exp (-2 * γ.re * r) ≤ 2 * r * Real.exp (-r) := by gcongr
          _ = 2 * (r * Real.exp (-r)) := by ring
          _ ≤ 2 := by linarith)
  set rad : ℝ := min (1 / 8) (γ.re - 1 / 2)
  have hrad : 0 < rad := lt_min (by norm_num) (by linarith)
  refine (hasDerivAt_of_quadratic_remainder (f := rightFwdExp) (f' := E') (r := rad)
    (C := 64) hrad (by norm_num) fun d hd => ?_).differentiableAt
  have hd8 : ‖d‖ ≤ 1 / 8 := (lt_of_lt_of_le hd (min_le_left _ _)).le
  have hγd : (1 / 2 : ℝ) ≤ (γ + d).re := by
    have h1 := Complex.abs_re_le_norm d
    have h2 : ‖d‖ < γ.re - 1 / 2 := lt_of_lt_of_le hd (min_le_right _ _)
    simp only [Complex.add_re]
    linarith [(abs_le.mp h1).1]
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  set r : ℝ := (x : ℝ) - xRight
  have hr : 0 ≤ r := sub_nonneg.mpr x.2
  change ‖rightFwdExp (γ + d) x - rightFwdExp γ x - d * E' x‖ ≤ _
  rw [rightFwdExp_apply hγd, rightFwdExp_apply hγ.le]
  change ‖Complex.exp (-2 * (γ + d) * (r : ℂ)) - Complex.exp (-2 * γ * (r : ℂ)) -
      d * ((-2 * (r : ℂ)) * Complex.exp (-2 * γ * (r : ℂ)))‖ ≤ 64 * ‖d‖ ^ 2
  have heq : Complex.exp (-2 * (γ + d) * (r : ℂ)) - Complex.exp (-2 * γ * (r : ℂ)) -
        d * ((-2 * (r : ℂ)) * Complex.exp (-2 * γ * (r : ℂ))) =
      Complex.exp (-2 * γ * (r : ℂ)) * (Complex.exp (-2 * d * (r : ℂ)) - 1 - (-2 * d * (r : ℂ))) := by
    have hexp : Complex.exp (-2 * (γ + d) * (r : ℂ)) =
        Complex.exp (-2 * γ * (r : ℂ)) * Complex.exp (-2 * d * (r : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [heq, norm_mul, Complex.norm_exp]
  have hrem := norm_exp_sub_one_sub_le (-2 * d * (r : ℂ))
  have hwn : ‖-2 * d * (r : ℂ)‖ = 2 * ‖d‖ * r := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr]
  rw [hwn] at hrem
  have hre1 : (-2 * γ * (r : ℂ)).re ≤ -r := by
    have : (-2 * γ * (r : ℂ)).re = -2 * γ.re * r := by simp [Complex.mul_re]
    rw [this]; nlinarith
  have hre2 : 2 * ‖d‖ * r ≤ r / 4 := by nlinarith
  have hr_exp : r ≤ 4 * Real.exp (r / 4) := by linarith [Real.add_one_le_exp (r / 4)]
  have hr2 : r ^ 2 ≤ 16 * Real.exp (r / 2) := by
    calc r ^ 2 ≤ (4 * Real.exp (r / 4)) ^ 2 := pow_le_pow_left₀ hr hr_exp 2
      _ = 16 * (Real.exp (r / 4) * Real.exp (r / 4)) := by ring
      _ = 16 * Real.exp (r / 2) := by rw [← Real.exp_add]; congr 2; ring
  calc Real.exp (-2 * γ * (r : ℂ)).re *
          ‖Complex.exp (-2 * d * (r : ℂ)) - 1 - (-2 * d * (r : ℂ))‖ ≤
        Real.exp (-r) * ((2 * ‖d‖ * r) ^ 2 * Real.exp (r / 4)) := by
          gcongr
          exact hrem.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre2) (sq_nonneg _))
    _ = 4 * ‖d‖ ^ 2 * r ^ 2 * Real.exp (-(3 / 4 : ℝ) * r) := by
          have : Real.exp (-r) * Real.exp (r / 4) = Real.exp (-(3 / 4 : ℝ) * r) := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination (4 * ‖d‖ ^ 2 * r ^ 2) * this
    _ ≤ 4 * ‖d‖ ^ 2 * (16 * Real.exp (r / 2)) * Real.exp (-(3 / 4 : ℝ) * r) := by gcongr
    _ = 64 * ‖d‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * r) := by
          have : Real.exp (r / 2) * Real.exp (-(3 / 4 : ℝ) * r) = Real.exp (-(1 / 4 : ℝ) * r) := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination (64 * ‖d‖ ^ 2) * this
    _ ≤ 64 * ‖d‖ ^ 2 * 1 := by
          have : Real.exp (-(1 / 4 : ℝ) * r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          gcongr
    _ = 64 * ‖d‖ ^ 2 := mul_one _

noncomputable def rightFwdA (u₁ v₁ : ℂ → ℂ) (ℓ : ℂ) : ℂ :=
  (u₁ ℓ + v₁ ℓ / gammaL ℓ) / 2

noncomputable def rightFwdB (u₁ v₁ : ℂ → ℂ) (ℓ : ℂ) : ℂ :=
  (u₁ ℓ - v₁ ℓ / gammaL ℓ) / 2

noncomputable def rightFwdRHS (u₁ v₁ : ℂ → ℂ) (ℓ : ℂ) : Ici xRight →ᵇ ℂ :=
  rightFwdA u₁ v₁ ℓ • BoundedContinuousFunction.const (Ici xRight) (1 : ℂ) +
    rightFwdB u₁ v₁ ℓ • rightFwdExp (gammaL ℓ)

/-- Forward Volterra profile `g_ℓ ∈ Ici xRight →ᵇ ℂ` with `u(x) = e^{γ(ℓ)(x - xRight)} g_ℓ(x)`. -/
noncomputable def rightFwdG (u₁ v₁ : ℂ → ℂ) (ℓ : ℂ) : Ici xRight →ᵇ ℂ :=
  holoFixedPt (rightFwdOp ∘ gammaL) (rightFwdRHS u₁ v₁) ℓ

/-- Auxiliary derivative `J_fwd(γ, g)(u) = e^{-2γu} ∫_{xRight}^u e^{2γt} p(t) g(t) dt`. -/
noncomputable def rightFwdJ (γ : ℂ) (g : Ici xRight →ᵇ ℂ) (u : ℝ) : ℂ :=
  Complex.exp (-2 * γ * (u : ℂ)) *
    ∫ t in xRight..u, Complex.exp (2 * γ * (t : ℂ)) * (innerP t : ℂ) * extIci g t

/-- The forward IVP solution `u(x) = e^{γ(ℓ)(x - xRight)} g_ℓ(x)` on `[xRight, ∞)`. -/
noncomputable def rightFwdU (u₁ v₁ : ℂ → ℂ) (ℓ : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (gammaL ℓ * ((x - xRight : ℝ) : ℂ)) * extIci (rightFwdG u₁ v₁ ℓ) x

/-- Its derivative `u'(x)` on `[xRight, ∞)`. -/
noncomputable def rightFwdU' (u₁ v₁ : ℂ → ℂ) (ℓ : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (gammaL ℓ * ((x - xRight : ℝ) : ℂ)) *
    (gammaL ℓ * extIci (rightFwdG u₁ v₁ ℓ) x -
      2 * gammaL ℓ * rightFwdB u₁ v₁ ℓ * Complex.exp (-2 * gammaL ℓ * ((x - xRight : ℝ) : ℂ)) +
      rightFwdJ (gammaL ℓ) (rightFwdG u₁ v₁ ℓ) x)

lemma rightFwdG_norm_le {u₁ v₁ : ℂ → ℂ} {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) :
    ‖rightFwdG u₁ v₁ ℓ‖ ≤ 2 * (‖u₁ ℓ‖ + 2 * ‖v₁ ℓ‖) := by
  have hγ : (1 / 2 : ℝ) ≤ (gammaL ℓ).re := by linarith [gammaL_re_ge hℓ]
  have hγn : (1 / 2 : ℝ) ≤ ‖gammaL ℓ‖ := le_trans hγ (Complex.re_le_norm _)
  have hdiv : ‖v₁ ℓ / gammaL ℓ‖ ≤ 2 * ‖v₁ ℓ‖ := by
    rw [norm_div, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (v₁ ℓ)]
  have hA : ‖rightFwdA u₁ v₁ ℓ‖ ≤ (‖u₁ ℓ‖ + 2 * ‖v₁ ℓ‖) / 2 := by
    unfold rightFwdA
    rw [norm_div, Complex.norm_ofNat]
    have := norm_add_le (u₁ ℓ) (v₁ ℓ / gammaL ℓ)
    linarith
  have hB : ‖rightFwdB u₁ v₁ ℓ‖ ≤ (‖u₁ ℓ‖ + 2 * ‖v₁ ℓ‖) / 2 := by
    unfold rightFwdB
    rw [norm_div, Complex.norm_ofNat]
    have := norm_sub_le (u₁ ℓ) (v₁ ℓ / gammaL ℓ)
    linarith
  have h1 := holoFixedPt_norm_le (L := rightFwdOp ∘ gammaL) (b := rightFwdRHS u₁ v₁)
    (norm_rightFwdOp_le hγ)
  have hb1 : ‖BoundedContinuousFunction.const (Ici xRight) (1 : ℂ)‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le zero_le_one).mpr fun _ => by simp
  have hb2 : ‖rightFwdExp (gammaL ℓ)‖ ≤ 1 := norm_rightFwdExp_le hγ
  have hRHS : ‖rightFwdRHS u₁ v₁ ℓ‖ ≤ ‖u₁ ℓ‖ + 2 * ‖v₁ ℓ‖ := by
    unfold rightFwdRHS
    calc ‖rightFwdA u₁ v₁ ℓ • BoundedContinuousFunction.const (Ici xRight) (1 : ℂ) +
            rightFwdB u₁ v₁ ℓ • rightFwdExp (gammaL ℓ)‖ ≤
          ‖rightFwdA u₁ v₁ ℓ • BoundedContinuousFunction.const (Ici xRight) (1 : ℂ)‖ +
            ‖rightFwdB u₁ v₁ ℓ • rightFwdExp (gammaL ℓ)‖ := norm_add_le _ _
      _ = ‖rightFwdA u₁ v₁ ℓ‖ * ‖BoundedContinuousFunction.const (Ici xRight) (1 : ℂ)‖ +
            ‖rightFwdB u₁ v₁ ℓ‖ * ‖rightFwdExp (gammaL ℓ)‖ := by rw [norm_smul, norm_smul]
      _ ≤ ‖rightFwdA u₁ v₁ ℓ‖ * 1 + ‖rightFwdB u₁ v₁ ℓ‖ * 1 := by gcongr
      _ ≤ ‖u₁ ℓ‖ + 2 * ‖v₁ ℓ‖ := by linarith
  unfold rightFwdG; linarith

lemma rightFwdU_norm_le {u₁ v₁ : ℂ → ℂ} {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) (x : ℝ) :
    ‖rightFwdU u₁ v₁ ℓ x‖ ≤ 2 * (‖u₁ ℓ‖ + 2 * ‖v₁ ℓ‖) * Real.exp ((gammaL ℓ).re * (x - xRight)) := by
  unfold rightFwdU
  rw [norm_mul, Complex.norm_exp]
  have hre : (gammaL ℓ * ((x - xRight : ℝ) : ℂ)).re = (gammaL ℓ).re * (x - xRight) := by
    simp [Complex.mul_re]
  rw [hre]
  have h1 := (norm_extIci_le (rightFwdG u₁ v₁ ℓ) x).trans (rightFwdG_norm_le (u₁ := u₁) (v₁ := v₁) hℓ)
  have he := Real.exp_pos ((gammaL ℓ).re * (x - xRight))
  nlinarith

lemma rightFwdG_differentiableAt {u₁ v₁ : ℂ → ℂ} {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8)
    (hu₁ : DifferentiableAt ℂ u₁ ℓ) (hv₁ : DifferentiableAt ℂ v₁ ℓ) :
    DifferentiableAt ℂ (rightFwdG u₁ v₁) ℓ := by
  have hγ : (1 / 2 : ℝ) < (gammaL ℓ).re := by linarith [gammaL_re_ge hℓ]
  have hγ0 : gammaL ℓ ≠ 0 := fun h => by rw [h, Complex.zero_re] at hγ; linarith
  have hγd : DifferentiableAt ℂ gammaL ℓ := gammaL_differentiableAt (by linarith)
  have hL : DifferentiableAt ℂ (rightFwdOp ∘ gammaL) ℓ :=
    (rightFwdOp_differentiableAt hγ).comp ℓ hγd
  have hA : DifferentiableAt ℂ (rightFwdA u₁ v₁) ℓ :=
    (hu₁.fun_add (hv₁.fun_div hγd hγ0)).div_const 2
  have hB : DifferentiableAt ℂ (rightFwdB u₁ v₁) ℓ :=
    (hu₁.fun_sub (hv₁.fun_div hγd hγ0)).div_const 2
  have hExp : DifferentiableAt ℂ (fun z => rightFwdExp (gammaL z)) ℓ :=
    (rightFwdExp_differentiableAt hγ).comp ℓ hγd
  have hRHS : DifferentiableAt ℂ (rightFwdRHS u₁ v₁) ℓ :=
    (hA.smul_const _).fun_add (hB.smul hExp)
  exact holoFixedPt_differentiableAt (lt_of_le_of_lt (norm_rightFwdOp_le hγ.le) (by norm_num))
    hL hRHS

lemma rightFwdU_differentiableAt {u₁ v₁ : ℂ → ℂ} {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8)
    (hu₁ : DifferentiableAt ℂ u₁ ℓ) (hv₁ : DifferentiableAt ℂ v₁ ℓ) (x : ℝ) :
    DifferentiableAt ℂ (fun z => rightFwdU u₁ v₁ z x) ℓ := by
  have he : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (gammaL z * ((x - xRight : ℝ) : ℂ))) ℓ :=
    ((gammaL_differentiableAt (by linarith)).mul_const _).cexp
  have hg : DifferentiableAt ℂ (fun z => extIci (rightFwdG u₁ v₁ z) x) ℓ := by
    let p : Ici xRight := ⟨max x xRight, le_max_right x xRight⟩
    have hcomp : DifferentiableAt ℂ (bcfEvalCLM p ∘ rightFwdG u₁ v₁) ℓ :=
      (bcfEvalCLM p).differentiableAt.comp ℓ (rightFwdG_differentiableAt hℓ hu₁ hv₁)
    exact hcomp
  exact he.fun_mul hg

lemma rightFwdG_conj {u₁ v₁ : ℂ → ℂ} {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8)
    (hu₁ : u₁ (conj ℓ) = conj (u₁ ℓ)) (hv₁ : v₁ (conj ℓ) = conj (v₁ ℓ)) :
    rightFwdG u₁ v₁ (conj ℓ) = bcfConj (rightFwdG u₁ v₁ ℓ) := by
  have hℓc : ‖conj ℓ‖ ≤ 1 / 8 := by simpa using hℓ
  have hγ : (1 / 2 : ℝ) ≤ (gammaL ℓ).re := by linarith [gammaL_re_ge hℓ]
  have hγc : (1 / 2 : ℝ) ≤ (gammaL (conj ℓ)).re := by linarith [gammaL_re_ge hℓc]
  have hγ_conj : gammaL (conj ℓ) = conj (gammaL ℓ) := gammaL_conj (by linarith)
  have hA : rightFwdA u₁ v₁ (conj ℓ) = conj (rightFwdA u₁ v₁ ℓ) := by
    unfold rightFwdA
    rw [hu₁, hv₁, hγ_conj, map_div₀, map_add, map_div₀, map_ofNat]
  have hB : rightFwdB u₁ v₁ (conj ℓ) = conj (rightFwdB u₁ v₁ ℓ) := by
    unfold rightFwdB
    rw [hu₁, hv₁, hγ_conj, map_div₀, map_sub, map_div₀, map_ofNat]
  unfold rightFwdG
  refine holoFixedPt_conj (L := rightFwdOp ∘ gammaL) (b := rightFwdRHS u₁ v₁)
    (lt_of_le_of_lt (norm_rightFwdOp_le hγc) (by norm_num))
    (lt_of_le_of_lt (norm_rightFwdOp_le hγ) (by norm_num))
    (fun v => by
      simp only [Function.comp_apply, hγ_conj]
      exact rightFwdOp_conj hγ v) ?_
  ext x
  have hL : rightFwdRHS u₁ v₁ (conj ℓ) x =
      rightFwdA u₁ v₁ (conj ℓ) * 1 + rightFwdB u₁ v₁ (conj ℓ) * rightFwdExp (gammaL (conj ℓ)) x := rfl
  have hR : bcfConj (rightFwdRHS u₁ v₁ ℓ) x =
      conj (rightFwdA u₁ v₁ ℓ * 1 + rightFwdB u₁ v₁ ℓ * rightFwdExp (gammaL ℓ) x) := rfl
  rw [hL, hR, hA, hB, hγ_conj, rightFwdExp_conj hγ, bcfConj_apply, map_add, map_mul, map_mul, map_one]

lemma rightFwdU_conj {u₁ v₁ : ℂ → ℂ} {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8)
    (hu₁ : u₁ (conj ℓ) = conj (u₁ ℓ)) (hv₁ : v₁ (conj ℓ) = conj (v₁ ℓ)) (x : ℝ) :
    rightFwdU u₁ v₁ (conj ℓ) x = conj (rightFwdU u₁ v₁ ℓ x) := by
  unfold rightFwdU
  rw [gammaL_conj (by linarith), rightFwdG_conj hℓ hu₁ hv₁, extIci_conj, map_mul, ← Complex.exp_conj]
  congr 2; simp [map_mul]

/-- Fubini identity on `[xRight, x]`: `∫_{xRight}^x J_fwd(u) du = ∫_{xRight}^x volK γ (x - t) p(t) g(t) dt`. -/
private lemma integral_rightFwdJ_eq (γ : ℂ) (g : Ici xRight →ᵇ ℂ) {x : ℝ} (hx : xRight ≤ x) :
    ∫ u in xRight..x, rightFwdJ γ g u =
      ∫ t in xRight..x, volK γ (x - t) * (innerP t : ℂ) * extIci g t := by
  let hfun : ℝ → ℝ → ℂ := fun u t =>
    if t ≤ u then Complex.exp (-2 * γ * ((u - t : ℝ) : ℂ)) * (innerP t : ℂ) * extIci g t else 0
  have hcont : Continuous fun p : ℝ × ℝ =>
      Complex.exp (-2 * γ * ((p.1 - p.2 : ℝ) : ℂ)) * (innerP p.2 : ℂ) * extIci g p.2 := by
    have := continuous_extIci g; have := continuous_innerP; fun_prop
  have hgm : AEStronglyMeasurable (Function.uncurry hfun)
      ((volume.restrict (Ioc xRight x)).prod (volume.restrict (Ioc xRight x))) :=
    (hcont.measurable.ite (measurableSet_le measurable_snd measurable_fst)
      measurable_const).aestronglyMeasurable
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc xRight x ×ˢ Icc xRight x)).exists_bound_of_continuousOn hcont.continuousOn
  have hgint : Integrable (Function.uncurry hfun)
      ((volume.restrict (Ioc xRight x)).prod (volume.restrict (Ioc xRight x))) := by
    have : IsFiniteMeasure (volume.restrict (Ioc xRight x)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound hgm (max C 0) ?_
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine Eventually.of_forall fun p hp => ?_
    simp only [Function.uncurry, hfun]
    split_ifs
    · exact (hC p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩).trans (le_max_left _ _)
    · rw [norm_zero]; exact le_max_right _ _
  have hswap := MeasureTheory.integral_integral_swap hgint
  have hLHS : ∫ u in Ioc xRight x, ∫ t in Ioc xRight x, hfun u t =
      ∫ u in xRight..x, rightFwdJ γ g u := by
    rw [intervalIntegral.integral_of_le hx]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hEq : (fun t => hfun u t) = (Iic u).indicator
        (fun t => Complex.exp (-2 * γ * ((u - t : ℝ) : ℂ)) * (innerP t : ℂ) * extIci g t) := by
      funext t; by_cases htu : t ≤ u <;> simp [hfun, htu]
    rw [hEq, MeasureTheory.integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
    have hinter : Iic u ∩ Ioc xRight x = Ioc xRight u := by
      ext t; constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, le_trans h2 hu.2⟩
    rw [hinter, ← intervalIntegral.integral_of_le (le_of_lt hu.1)]
    unfold rightFwdJ
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]; congr 3; push_cast; ring
  have hRHS : ∫ t in Ioc xRight x, ∫ u in Ioc xRight x, hfun u t =
      ∫ t in xRight..x, volK γ (x - t) * (innerP t : ℂ) * extIci g t := by
    rw [intervalIntegral.integral_of_le hx]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have hEq : (fun u => hfun u t) = (Ici t).indicator
        (fun u => Complex.exp (-2 * γ * ((u - t : ℝ) : ℂ)) * (innerP t : ℂ) * extIci g t) := by
      funext u; by_cases htu : t ≤ u <;> simp [hfun, htu]
    rw [hEq, MeasureTheory.integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici]
    have hinter : Ici t ∩ Ioc xRight x = Icc t x := by
      ext u; constructor
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, lt_of_lt_of_le ht.1 h1, h2⟩
    rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2]
    have hmul : (∫ u in t..x, Complex.exp (-2 * γ * ((u - t : ℝ) : ℂ)) * (innerP t : ℂ) * extIci g t) =
        (∫ u in t..x, Complex.exp (-2 * γ * ((u - t : ℝ) : ℂ))) * ((innerP t : ℂ) * extIci g t) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun u _ => by ring
    have hch : (∫ u in t..x, Complex.exp (-2 * γ * ((u - t : ℝ) : ℂ))) = volK γ (x - t) := by
      have h := intervalIntegral.integral_comp_sub_right
        (fun s : ℝ => Complex.exp (-2 * γ * (s : ℂ))) t (a := t) (b := x)
      rw [volK, h, sub_self]
    rw [hmul, hch, mul_assoc]
  rw [← hLHS, hswap, hRHS]

/-- `rightFwdU` solves `u'' = (q + ℓ²) u` on `Ici xRight` with `u(xRight) = u₁ ℓ`, `u'(xRight) = v₁ ℓ`. -/
theorem rightFwdU_spec (u₁ v₁ : ℂ → ℂ) {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) :
    rightFwdU u₁ v₁ ℓ xRight = u₁ ℓ ∧
      rightFwdU' u₁ v₁ ℓ xRight = v₁ ℓ ∧
      ∀ x ≥ xRight,
        HasDerivWithinAt (rightFwdU u₁ v₁ ℓ) (rightFwdU' u₁ v₁ ℓ x) (Ici xRight) x ∧
        HasDerivWithinAt (rightFwdU' u₁ v₁ ℓ)
          (((innerQ x : ℂ) + ℓ ^ 2) * rightFwdU u₁ v₁ ℓ x) (Ici xRight) x := by
  have hγ : (1 / 2 : ℝ) ≤ (gammaL ℓ).re := by linarith [gammaL_re_ge hℓ]
  have hγ0 : gammaL ℓ ≠ 0 := fun h => by rw [h, Complex.zero_re] at hγ; linarith
  set γ := gammaL ℓ with hγdef
  set g := rightFwdG u₁ v₁ ℓ with hgdef
  set A := rightFwdA u₁ v₁ ℓ with hAdef
  set B := rightFwdB u₁ v₁ ℓ with hBdef
  have hfp : ∀ x ≥ xRight, extIci g x =
      A + B * Complex.exp (-2 * γ * ((x - xRight : ℝ) : ℂ)) + ∫ u in xRight..x, rightFwdJ γ g u := by
    intro x hx
    have hlt : ‖(rightFwdOp ∘ gammaL) ℓ‖ < 1 := lt_of_le_of_lt (norm_rightFwdOp_le hγ) (by norm_num)
    have heq := congrFun (congrArg DFunLike.coe
      (holoFixedPt_eq (L := rightFwdOp ∘ gammaL) (b := rightFwdRHS u₁ v₁) hlt)) ⟨x, hx⟩
    change g ⟨x, hx⟩ = (A * 1 + B * rightFwdExp γ ⟨x, hx⟩) + rightFwdOp γ g ⟨x, hx⟩ at heq
    rw [extIci_eq g hx, heq, mul_one, rightFwdExp_apply hγ, rightFwdOp_apply hγ,
      integral_rightFwdJ_eq γ g hx]
  have hJc : Continuous (rightFwdJ γ g) := by
    unfold rightFwdJ
    have hFc : Continuous (fun t : ℝ => Complex.exp (2 * γ * (t : ℂ)) * (innerP t : ℂ) * extIci g t) := by
      have := continuous_extIci g; have := continuous_innerP; fun_prop
    have h1 : Continuous fun u : ℝ => ∫ t in xRight..u,
        Complex.exp (2 * γ * (t : ℂ)) * (innerP t : ℂ) * extIci g t :=
      intervalIntegral.continuous_primitive (fun u v => hFc.intervalIntegrable u v) xRight
    exact (by fun_prop : Continuous fun u : ℝ => Complex.exp (-2 * γ * (u : ℂ))).mul h1
  have hJd : ∀ x : ℝ, HasDerivAt (rightFwdJ γ g)
      (-2 * γ * rightFwdJ γ g x + (innerP x : ℂ) * extIci g x) x := by
    intro x
    let F : ℝ → ℂ := fun t => Complex.exp (2 * γ * (t : ℂ)) * (innerP t : ℂ) * extIci g t
    have hFc : Continuous F := by
      have := continuous_extIci g; have := continuous_innerP; fun_prop
    have h1 : HasDerivAt (fun u => ∫ t in xRight..u, F t) (F x) x :=
      intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable xRight x)
        (hFc.stronglyMeasurableAtFilter volume (𝓝 x)) hFc.continuousAt
    have he : HasDerivAt (fun u : ℝ => Complex.exp (-2 * γ * (u : ℂ)))
        ((-2 * γ) * Complex.exp (-2 * γ * (x : ℂ))) x := by
      have ht : HasDerivAt (fun u : ℝ => -2 * γ * (u : ℂ)) (-2 * γ) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-2 * γ)
      simpa [mul_comm] using ht.cexp
    refine (he.fun_mul h1).congr_deriv ?_
    have hcancel : Complex.exp (-2 * γ * (x : ℂ)) * Complex.exp (2 * γ * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    unfold rightFwdJ F
    linear_combination ((innerP x : ℂ) * extIci g x) * hcancel
  have hexp_neg : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (-2 * γ * ((t - xRight : ℝ) : ℂ)))
      ((-2 * γ) * Complex.exp (-2 * γ * ((x - xRight : ℝ) : ℂ))) x := fun x => by
    have hr : HasDerivAt (fun t : ℝ => ((t - xRight : ℝ) : ℂ)) 1 x := by
      have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id' x).sub_const xRight)
      exact hcomp.congr_deriv (by simp)
    have ht : HasDerivAt (fun t : ℝ => -2 * γ * ((t - xRight : ℝ) : ℂ)) (-2 * γ) x := by
      simpa using hr.const_mul (-2 * γ)
    simpa [mul_comm] using ht.cexp
  have hgd : ∀ x ≥ xRight, HasDerivWithinAt (extIci g)
      (-2 * γ * B * Complex.exp (-2 * γ * ((x - xRight : ℝ) : ℂ)) + rightFwdJ γ g x)
      (Ici xRight) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => A + B * Complex.exp (-2 * γ * ((t - xRight : ℝ) : ℂ)) +
          ∫ u in xRight..t, rightFwdJ γ g u)
        (-2 * γ * B * Complex.exp (-2 * γ * ((x - xRight : ℝ) : ℂ)) + rightFwdJ γ g x) x := by
      have ha : HasDerivAt (fun t : ℝ => A + B * Complex.exp (-2 * γ * ((t - xRight : ℝ) : ℂ)))
          (-2 * γ * B * Complex.exp (-2 * γ * ((x - xRight : ℝ) : ℂ))) x :=
        (((hexp_neg x).const_mul B).const_add A).congr_deriv (by ring)
      have hb : HasDerivAt (fun t : ℝ => ∫ u in xRight..t, rightFwdJ γ g u) (rightFwdJ γ g x) x :=
        intervalIntegral.integral_hasDerivAt_right (hJc.intervalIntegrable xRight x)
          (hJc.stronglyMeasurableAtFilter volume (𝓝 x)) hJc.continuousAt
      exact ha.fun_add hb
    exact h1.hasDerivWithinAt.congr (fun t ht => hfp t ht) (hfp x hx)
  have hval0 : extIci g xRight = u₁ ℓ := by
    have h0 := hfp xRight le_rfl
    simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      intervalIntegral.integral_same, add_zero] at h0
    rw [h0]; unfold A B rightFwdA rightFwdB; ring
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · unfold rightFwdU
    simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, ← hgdef, hval0]
  · unfold rightFwdU'
    have hJ0 : rightFwdJ γ g xRight = 0 := by simp [rightFwdJ]
    simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mul_one,
      ← hγdef, ← hgdef, ← hBdef, hval0, hJ0, add_zero]
    unfold B rightFwdB
    rw [← hγdef]
    field_simp [hγ0]; ring
  · have hexp_pos : HasDerivAt (fun t : ℝ => Complex.exp (γ * ((t - xRight : ℝ) : ℂ)))
        (γ * Complex.exp (γ * ((x - xRight : ℝ) : ℂ))) x := by
      have hr : HasDerivAt (fun t : ℝ => ((t - xRight : ℝ) : ℂ)) 1 x := by
        have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_id' x).sub_const xRight)
        exact hcomp.congr_deriv (by simp)
      have ht : HasDerivAt (fun t : ℝ => γ * ((t - xRight : ℝ) : ℂ)) γ x := by
        simpa using hr.const_mul γ
      simpa [mul_comm] using ht.cexp
    constructor
    · refine (hexp_pos.hasDerivWithinAt.mul (hgd x hx)).congr_deriv ?_
      unfold rightFwdU'; ring
    · have hinner : HasDerivWithinAt
          (fun t => γ * extIci g t - 2 * γ * B * Complex.exp (-2 * γ * ((t - xRight : ℝ) : ℂ)) +
            rightFwdJ γ g t)
          (γ * (-2 * γ * B * Complex.exp (-2 * γ * ((x - xRight : ℝ) : ℂ)) + rightFwdJ γ g x) -
            2 * γ * B * ((-2 * γ) * Complex.exp (-2 * γ * ((x - xRight : ℝ) : ℂ))) +
            (-2 * γ * rightFwdJ γ g x + (innerP x : ℂ) * extIci g x)) (Ici xRight) x :=
        (((hgd x hx).const_mul γ).sub ((hexp_neg x).hasDerivWithinAt.const_mul (2 * γ * B))).add
          (hJd x).hasDerivWithinAt
      refine (hexp_pos.hasDerivWithinAt.mul hinner).congr_deriv ?_
      have hsq : γ ^ 2 = (1 / 2 : ℂ) + ℓ ^ 2 := gammaL_sq (by linarith)
      have hp : (innerP x : ℂ) = (innerQ x : ℂ) - 1 / 2 := by unfold innerP; push_cast; ring
      unfold rightFwdU
      linear_combination (Complex.exp (γ * ((x - xRight : ℝ) : ℂ)) * extIci g x) * (hsq + hp)

end RightVolterra

/-! ### Piece 4: Backward IVP on `(-∞, xLeft]` with weight `α = 1/32` -/

section LeftBackwardIVP

/-- Elementary inequality `u * e^{-u/32} ≤ 32` for `u ≥ 0`. -/
lemma mul_exp_neg_div_32_le {u : ℝ} (_hu : 0 ≤ u) :
    u * Real.exp (-(1 / 32 : ℝ) * u) ≤ 32 := by
  have h1 : u / 32 ≤ Real.exp (u / 32) := by linarith [Real.add_one_le_exp (u / 32)]
  have he : Real.exp (-(1 / 32 : ℝ) * u) * Real.exp (u / 32) = 1 := by
    rw [← Real.exp_add, show -(1 / 32 : ℝ) * u + u / 32 = 0 by ring, Real.exp_zero]
  have hep := Real.exp_pos (-(1 / 32 : ℝ) * u)
  nlinarith

/-- Elementary integral `∫_x^{xLeft} (t - x) e^{-(t - x)/32} dt ≤ 1024` for `x ≤ xLeft`. -/
lemma integral_sub_mul_exp_div_32_le {x : ℝ} (hx : x ≤ xLeft) :
    ∫ t in x..xLeft, (t - x) * Real.exp (-(1 / 32 : ℝ) * (t - x)) ≤ 1024 := by
  have hd : ∀ t ∈ uIcc x xLeft,
      HasDerivAt (fun t : ℝ => (-32 * (t - x) - 1024) * Real.exp (-(1 / 32 : ℝ) * (t - x)))
        ((t - x) * Real.exp (-(1 / 32 : ℝ) * (t - x))) t := fun t _ => by
    have h1 : HasDerivAt (fun t : ℝ => -32 * (t - x) - 1024) (-32) t := by
      have := (((hasDerivAt_id' t).sub_const x).const_mul (-32)).sub_const 1024
      refine this.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(1 / 32 : ℝ) * (t - x)))
        (-(1 / 32 : ℝ) * Real.exp (-(1 / 32 : ℝ) * (t - x))) t := by
      have := (((hasDerivAt_id' t).sub_const x).const_mul (-(1 / 32 : ℝ))).exp
      refine this.congr_deriv ?_; ring
    refine (h1.fun_mul h2).congr_deriv ?_; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ =>
      (t - x) * Real.exp (-(1 / 32 : ℝ) * (t - x))).intervalIntegrable x xLeft)]
  simp only [sub_self, mul_zero, zero_sub, Real.exp_zero, mul_one]
  have hnn : 0 ≤ (32 * (xLeft - x) + 1024) * Real.exp (-(1 / 32 : ℝ) * (xLeft - x)) := by
    have : 0 ≤ xLeft - x := sub_nonneg.mpr hx
    positivity
  linarith

private lemma continuous_backKernel {W : ℝ → ℝ} (hWc : Continuous W) (y : Iic xLeft →ᵇ ℂ) :
    Continuous fun x : Iic xLeft =>
      ∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) *
        (W t : ℂ) * extIic y t := by
  let F : ℝ → ℂ := fun t => Real.exp (-(1 / 32 : ℝ) * t) * (W t : ℂ) * extIic y t
  have hFc : Continuous F := by
    have := continuous_extIic y; fun_prop
  have hFc2 : Continuous fun t : ℝ => (t : ℂ) * F t := Complex.continuous_ofReal.mul hFc
  have h1 : Continuous fun x : ℝ => ∫ t in x..xLeft, F t := by
    have heq : (fun x : ℝ => ∫ t in x..xLeft, F t) = fun x => -(∫ t in xLeft..x, F t) := by
      funext x; rw [intervalIntegral.integral_symm]
    rw [heq]
    exact (intervalIntegral.continuous_primitive (fun u v => hFc.intervalIntegrable u v) xLeft).neg
  have h2 : Continuous fun x : ℝ => ∫ t in x..xLeft, (t : ℂ) * F t := by
    have heq : (fun x : ℝ => ∫ t in x..xLeft, (t : ℂ) * F t) =
        fun x => -(∫ t in xLeft..x, (t : ℂ) * F t) := by
      funext x; rw [intervalIntegral.integral_symm]
    rw [heq]
    exact (intervalIntegral.continuous_primitive (fun u v => hFc2.intervalIntegrable u v) xLeft).neg
  have heq : (fun x : Iic xLeft =>
        ∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) *
          (W t : ℂ) * extIic y t) =
      fun x : Iic xLeft => (Real.exp ((1 / 32 : ℝ) * (x : ℝ)) : ℂ) *
        ((∫ t in (x : ℝ)..xLeft, (t : ℂ) * F t) - ((x : ℝ) : ℂ) * ∫ t in (x : ℝ)..xLeft, F t) := by
    funext x
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hFc2.intervalIntegrable (x : ℝ) xLeft) ((hFc.intervalIntegrable (x : ℝ) xLeft).const_mul _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [F]
    have hexp : ((Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) : ℝ) : ℂ) =
        ((Real.exp ((1 / 32 : ℝ) * (x : ℝ)) : ℝ) : ℂ) *
          ((Real.exp (-(1 / 32 : ℝ) * t) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    rw [hexp]; push_cast; ring
  rw [heq]
  have hct1 : Continuous fun x : Iic xLeft => (Real.exp ((1 / 32 : ℝ) * (x : ℝ)) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_subtype_val))
  exact hct1.mul ((h2.comp continuous_subtype_val).sub
    ((Complex.continuous_ofReal.comp continuous_subtype_val).mul (h1.comp continuous_subtype_val)))

private lemma backOp0_norm_le (y : Iic xLeft →ᵇ ℂ) (x : Iic xLeft) :
    ‖∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) *
      (innerQ t : ℂ) * extIic y t‖ ≤ (32 * CqLeft * Real.exp xLeft) * ‖y‖ := by
  have hx : (x : ℝ) ≤ xLeft := x.2
  have h1 : ‖∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) *
        Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * (innerQ t : ℂ) * extIic y t‖ ≤
      ∫ t in (x : ℝ)..xLeft, (32 * CqLeft * ‖y‖) * Real.exp t := by
    calc ‖∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) *
            Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * (innerQ t : ℂ) * extIic y t‖ ≤
          ∫ t in (x : ℝ)..xLeft, ‖((t - (x : ℝ) : ℝ) : ℂ) *
            Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * (innerQ t : ℂ) * extIic y t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx
      _ ≤ ∫ t in (x : ℝ)..xLeft, (32 * CqLeft * ‖y‖) * Real.exp t := by
            refine intervalIntegral.integral_mono_on hx ?_ ?_ fun t ht => ?_
            · have := continuous_extIic y; have := continuous_innerQ
              exact (by fun_prop : Continuous fun t : ℝ =>
                ‖((t - (x : ℝ) : ℝ) : ℂ) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) *
                  (innerQ t : ℂ) * extIic y t‖).intervalIntegrable _ _
            · exact (by fun_prop : Continuous fun t : ℝ =>
                (32 * CqLeft * ‖y‖) * Real.exp t).intervalIntegrable _ _
            · have ht0 : t ≤ 0 := le_trans ht.2 xLeft_le_zero
              have hqt := innerQ_pos' t
              have hCq := CqLeft_pos
              rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_pos (Real.exp_pos _), abs_of_pos hqt]
              have hmul := mul_exp_neg_div_32_le (sub_nonneg.mpr ht.1)
              have hq := innerQ_le_exp_neg ht0
              have hy := norm_extIic_le y t
              have hnn : 0 ≤ (t - (x : ℝ)) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) :=
                mul_nonneg (sub_nonneg.mpr ht.1) (Real.exp_pos _).le
              calc (t - (x : ℝ)) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * innerQ t * ‖extIic y t‖ ≤
                    32 * (CqLeft * Real.exp t) * ‖y‖ := by gcongr
                _ = (32 * CqLeft * ‖y‖) * Real.exp t := by ring
  have h2 : ∫ t in (x : ℝ)..xLeft, Real.exp t ≤ Real.exp xLeft := by
    rw [integral_exp]; linarith [Real.exp_pos (x : ℝ)]
  have hCq := CqLeft_pos
  calc ‖∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) *
          Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * (innerQ t : ℂ) * extIic y t‖ ≤
        (32 * CqLeft * ‖y‖) * ∫ t in (x : ℝ)..xLeft, Real.exp t := by
          rw [← intervalIntegral.integral_const_mul]; exact h1
    _ ≤ (32 * CqLeft * ‖y‖) * Real.exp xLeft :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (32 * CqLeft * Real.exp xLeft) * ‖y‖ := by ring

private lemma backOp1_norm_le (y : Iic xLeft →ᵇ ℂ) (x : Iic xLeft) :
    ‖∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) *
      ((1 : ℝ) : ℂ) * extIic y t‖ ≤ 1024 * ‖y‖ := by
  have hx : (x : ℝ) ≤ xLeft := x.2
  calc ‖∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) *
          ((1 : ℝ) : ℂ) * extIic y t‖ ≤
        ∫ t in (x : ℝ)..xLeft, ‖((t - (x : ℝ) : ℝ) : ℂ) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) *
          ((1 : ℝ) : ℂ) * extIic y t‖ := intervalIntegral.norm_integral_le_integral_norm hx
    _ ≤ ∫ t in (x : ℝ)..xLeft, ‖y‖ * ((t - (x : ℝ)) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ)))) := by
          refine intervalIntegral.integral_mono_on hx ?_ ?_ fun t ht => ?_
          · have := continuous_extIic y
            exact (by fun_prop : Continuous fun t : ℝ =>
              ‖((t - (x : ℝ) : ℝ) : ℂ) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) *
                ((1 : ℝ) : ℂ) * extIic y t‖).intervalIntegrable _ _
          · exact (by fun_prop : Continuous fun t : ℝ =>
              ‖y‖ * ((t - (x : ℝ)) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))))).intervalIntegrable _ _
          · simp only [Complex.ofReal_one, mul_one]
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_pos (Real.exp_pos _)]
            have hy := norm_extIic_le y t
            have hnn : 0 ≤ (t - (x : ℝ)) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) :=
              mul_nonneg (sub_nonneg.mpr ht.1) (Real.exp_pos _).le
            calc (t - (x : ℝ)) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * ‖extIic y t‖ ≤
                  (t - (x : ℝ)) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * ‖y‖ := by gcongr
              _ = ‖y‖ * ((t - (x : ℝ)) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ)))) := by ring
    _ = ‖y‖ * ∫ t in (x : ℝ)..xLeft, (t - (x : ℝ)) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) :=
          intervalIntegral.integral_const_mul _ _
    _ ≤ ‖y‖ * 1024 := mul_le_mul_of_nonneg_left (integral_sub_mul_exp_div_32_le hx) (norm_nonneg _)
    _ = 1024 * ‖y‖ := mul_comm _ _

noncomputable def backOp0 : (Iic xLeft →ᵇ ℂ) →L[ℂ] (Iic xLeft →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun y =>
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun x : Iic xLeft => ∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) *
            Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * (innerQ t : ℂ) * extIic y t)
          (continuous_backKernel continuous_innerQ y)
          ((32 * CqLeft * Real.exp xLeft) * ‖y‖)
          (backOp0_norm_le y)
      map_add' := fun y₁ y₂ => by
        ext x
        change (∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) *
            Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * (innerQ t : ℂ) * extIic (y₁ + y₂) t) =
          (∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) *
            Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * (innerQ t : ℂ) * extIic y₁ t) +
          (∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) *
            Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * (innerQ t : ℂ) * extIic y₂ t)
        have hi : ∀ y : Iic xLeft →ᵇ ℂ, IntervalIntegrable (fun t : ℝ =>
            ((t - (x : ℝ) : ℝ) : ℂ) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) *
              (innerQ t : ℂ) * extIic y t) volume (x : ℝ) xLeft := fun y => by
          have := continuous_extIic y; have := continuous_innerQ
          exact (by fun_prop : Continuous fun t : ℝ => ((t - (x : ℝ) : ℝ) : ℂ) *
            Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * (innerQ t : ℂ) *
              extIic y t).intervalIntegrable _ _
        rw [← intervalIntegral.integral_add (hi y₁) (hi y₂)]
        refine intervalIntegral.integral_congr fun t _ => ?_
        show ((t - (x : ℝ) : ℝ) : ℂ) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * (innerQ t : ℂ) *
            (extIic y₁ t + extIic y₂ t) = _
        ring
      map_smul' := fun c y => by
        ext x
        change (∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) *
            Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * (innerQ t : ℂ) * extIic (c • y) t) =
          c * (∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) *
            Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * (innerQ t : ℂ) * extIic y t)
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        show ((t - (x : ℝ) : ℝ) : ℂ) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * (innerQ t : ℂ) *
            (c * extIic y t) = _
        ring }
    (32 * CqLeft * Real.exp xLeft)
    (fun y => (BoundedContinuousFunction.norm_le (by have := CqLeft_pos; positivity)).mpr
      (backOp0_norm_le y))

noncomputable def backOp1 : (Iic xLeft →ᵇ ℂ) →L[ℂ] (Iic xLeft →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun y =>
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun x : Iic xLeft => ∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) *
            Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * ((1 : ℝ) : ℂ) * extIic y t)
          (continuous_backKernel continuous_const y)
          (1024 * ‖y‖)
          (backOp1_norm_le y)
      map_add' := fun y₁ y₂ => by
        ext x
        change (∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) *
            Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * ((1 : ℝ) : ℂ) * extIic (y₁ + y₂) t) =
          (∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) *
            Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * ((1 : ℝ) : ℂ) * extIic y₁ t) +
          (∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) *
            Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * ((1 : ℝ) : ℂ) * extIic y₂ t)
        have hi : ∀ y : Iic xLeft →ᵇ ℂ, IntervalIntegrable (fun t : ℝ =>
            ((t - (x : ℝ) : ℝ) : ℂ) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) *
              ((1 : ℝ) : ℂ) * extIic y t) volume (x : ℝ) xLeft := fun y => by
          have := continuous_extIic y
          exact (by fun_prop : Continuous fun t : ℝ => ((t - (x : ℝ) : ℝ) : ℂ) *
            Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * ((1 : ℝ) : ℂ) *
              extIic y t).intervalIntegrable _ _
        rw [← intervalIntegral.integral_add (hi y₁) (hi y₂)]
        refine intervalIntegral.integral_congr fun t _ => ?_
        show ((t - (x : ℝ) : ℝ) : ℂ) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * ((1 : ℝ) : ℂ) *
            (extIic y₁ t + extIic y₂ t) = _
        ring
      map_smul' := fun c y => by
        ext x
        change (∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) *
            Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * ((1 : ℝ) : ℂ) * extIic (c • y) t) =
          c * (∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) *
            Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * ((1 : ℝ) : ℂ) * extIic y t)
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        show ((t - (x : ℝ) : ℝ) : ℂ) * Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * ((1 : ℝ) : ℂ) *
            (c * extIic y t) = _
        ring }
    1024
    (fun y => (BoundedContinuousFunction.norm_le (by positivity)).mpr (backOp1_norm_le y))

/-- Quadratic backward operator `L_back(ℓ) = backOp0 + ℓ² backOp1` on `Iic xLeft →ᵇ ℂ`. -/
noncomputable def backOp (ℓ : ℂ) : (Iic xLeft →ᵇ ℂ) →L[ℂ] (Iic xLeft →ᵇ ℂ) :=
  backOp0 + ℓ ^ 2 • backOp1

lemma norm_backOp_le {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 64) : ‖backOp ℓ‖ ≤ 1 / 2 := by
  unfold backOp
  have h0 : ‖backOp0‖ ≤ 32 * CqLeft * Real.exp xLeft :=
    LinearMap.mkContinuous_norm_le _ (by have := CqLeft_pos; positivity) _
  have h1 : ‖backOp1‖ ≤ 1024 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  have hq := CqLeft_mul_exp_xLeft_lt
  calc ‖backOp0 + ℓ ^ 2 • backOp1‖ ≤ ‖backOp0‖ + ‖ℓ ^ 2 • backOp1‖ := norm_add_le _ _
    _ = ‖backOp0‖ + ‖ℓ‖ ^ 2 * ‖backOp1‖ := by rw [norm_smul, norm_pow]
    _ ≤ 32 * CqLeft * Real.exp xLeft + (1 / 64) ^ 2 * 1024 := by
          have hsq : ‖ℓ‖ ^ 2 ≤ (1 / 64) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hℓ 2
          gcongr
    _ ≤ 1 / 2 := by linarith

lemma backOp_differentiableAt (ℓ : ℂ) : DifferentiableAt ℂ backOp ℓ := by
  unfold backOp
  have hsq : DifferentiableAt ℂ (fun z : ℂ => z ^ 2) ℓ := differentiableAt_id.pow 2
  exact (differentiableAt_const _).fun_add (hsq.smul_const backOp1)

lemma backOp_even (ℓ : ℂ) : backOp (-ℓ) = backOp ℓ := by
  unfold backOp; rw [neg_sq]

lemma backOp_conj (ℓ : ℂ) (y : Iic xLeft →ᵇ ℂ) :
    backOp (conj ℓ) (bcfConj y) = bcfConj (backOp ℓ y) := by
  ext x
  change (∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) *
      Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * (innerQ t : ℂ) * extIic (bcfConj y) t) +
      conj ℓ ^ 2 * ∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) *
        Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * ((1 : ℝ) : ℂ) * extIic (bcfConj y) t =
    conj ((∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) *
        Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * (innerQ t : ℂ) * extIic y t) +
      ℓ ^ 2 * ∫ t in (x : ℝ)..xLeft, ((t - (x : ℝ) : ℝ) : ℂ) *
        Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * ((1 : ℝ) : ℂ) * extIic y t)
  have hc1 : IntervalIntegrable (fun t : ℝ => ((t - (x : ℝ) : ℝ) : ℂ) *
      Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * (innerQ t : ℂ) * extIic y t) volume (x : ℝ) xLeft := by
    have := continuous_extIic y; have := continuous_innerQ
    exact (by fun_prop : Continuous fun t : ℝ => ((t - (x : ℝ) : ℝ) : ℂ) *
      Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * (innerQ t : ℂ) * extIic y t).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun t : ℝ => ((t - (x : ℝ) : ℝ) : ℂ) *
      Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * ((1 : ℝ) : ℂ) * extIic y t) volume (x : ℝ) xLeft := by
    have := continuous_extIic y
    exact (by fun_prop : Continuous fun t : ℝ => ((t - (x : ℝ) : ℝ) : ℂ) *
      Real.exp (-(1 / 32 : ℝ) * (t - (x : ℝ))) * ((1 : ℝ) : ℂ) * extIic y t).intervalIntegrable _ _
  rw [map_add, map_mul, map_pow, conj_intervalIntegral hc1, conj_intervalIntegral hc2]
  congr 1
  · refine intervalIntegral.integral_congr fun t _ => ?_
    rw [extIic_conj, map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_ofReal]
  · congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [extIic_conj, map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_ofReal]

noncomputable def backBasis0 : Iic xLeft →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Iic xLeft => (Real.exp (-(1 / 32 : ℝ) * (xLeft - (x : ℝ))) : ℂ))
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_subtype_val))))
    1
    (fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith [mem_Iic.mp x.2]))

noncomputable def backBasis1 : Iic xLeft →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Iic xLeft => ((((x : ℝ) - xLeft) * Real.exp (-(1 / 32 : ℝ) * (xLeft - (x : ℝ))) : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp ((continuous_subtype_val.sub continuous_const).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_subtype_val)))))
    32
    (fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h0 : 0 ≤ xLeft - (x : ℝ) := sub_nonneg.mpr x.2
      rw [show |(x : ℝ) - xLeft| = xLeft - (x : ℝ) by rw [abs_sub_comm, abs_of_nonneg h0]]
      exact mul_exp_neg_div_32_le h0)

noncomputable def backRHS (A B : ℂ → ℂ) (ℓ : ℂ) : Iic xLeft →ᵇ ℂ :=
  A ℓ • backBasis0 + B ℓ • backBasis1

/-- Weighted backward solution `y_ℓ ∈ Iic xLeft →ᵇ ℂ` with `u(x) = e^{(xLeft - x)/32} y_ℓ(x)`. -/
noncomputable def backY (A B : ℂ → ℂ) (ℓ : ℂ) : Iic xLeft →ᵇ ℂ :=
  holoFixedPt backOp (backRHS A B) ℓ

/-- The backward IVP solution `u(x) = e^{(xLeft - x)/32} y_ℓ(x)` on `(-∞, xLeft]`. -/
noncomputable def backU (A B : ℂ → ℂ) (ℓ : ℂ) (x : ℝ) : ℂ :=
  (Real.exp ((1 / 32 : ℝ) * (xLeft - x)) : ℂ) * extIic (backY A B ℓ) x

/-- Its derivative `u'(x) = B(ℓ) - ∫_x^{xLeft} (q(t) + ℓ²) u(t) dt` on `(-∞, xLeft]`. -/
noncomputable def backU' (A B : ℂ → ℂ) (ℓ : ℂ) (x : ℝ) : ℂ :=
  B ℓ - ∫ t in x..xLeft, ((innerQ t : ℂ) + ℓ ^ 2) * backU A B ℓ t

lemma backY_norm_le {A B : ℂ → ℂ} {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 64) :
    ‖backY A B ℓ‖ ≤ 2 * (‖A ℓ‖ + 32 * ‖B ℓ‖) := by
  unfold backY
  have h1 := holoFixedPt_norm_le (L := backOp) (b := backRHS A B) (norm_backOp_le hℓ)
  have hb0 : ‖backBasis0‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x => by
      change ‖(Real.exp (-(1 / 32 : ℝ) * (xLeft - (x : ℝ))) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith [mem_Iic.mp x.2])
  have hb1 : ‖backBasis1‖ ≤ 32 :=
    (BoundedContinuousFunction.norm_le (by norm_num)).mpr fun x => by
      change ‖((((x : ℝ) - xLeft) * Real.exp (-(1 / 32 : ℝ) * (xLeft - (x : ℝ))) : ℝ) : ℂ)‖ ≤ 32
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h0 : 0 ≤ xLeft - (x : ℝ) := sub_nonneg.mpr x.2
      rw [show |(x : ℝ) - xLeft| = xLeft - (x : ℝ) by rw [abs_sub_comm, abs_of_nonneg h0]]
      exact mul_exp_neg_div_32_le h0
  have hRHS : ‖backRHS A B ℓ‖ ≤ ‖A ℓ‖ + 32 * ‖B ℓ‖ := by
    unfold backRHS
    calc ‖A ℓ • backBasis0 + B ℓ • backBasis1‖ ≤ ‖A ℓ • backBasis0‖ + ‖B ℓ • backBasis1‖ :=
          norm_add_le _ _
      _ = ‖A ℓ‖ * ‖backBasis0‖ + ‖B ℓ‖ * ‖backBasis1‖ := by rw [norm_smul, norm_smul]
      _ ≤ ‖A ℓ‖ * 1 + ‖B ℓ‖ * 32 := by gcongr
      _ = ‖A ℓ‖ + 32 * ‖B ℓ‖ := by ring
  linarith

lemma backU_norm_le {A B : ℂ → ℂ} {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 64) (x : ℝ) :
    ‖backU A B ℓ x‖ ≤ 2 * (‖A ℓ‖ + 32 * ‖B ℓ‖) * Real.exp ((1 / 32 : ℝ) * (xLeft - x)) := by
  unfold backU
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 := (norm_extIic_le (backY A B ℓ) x).trans (backY_norm_le (A := A) (B := B) hℓ)
  have he := Real.exp_pos ((1 / 32 : ℝ) * (xLeft - x))
  nlinarith

lemma backY_differentiableAt {A B : ℂ → ℂ} {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 64)
    (hA : DifferentiableAt ℂ A ℓ) (hB : DifferentiableAt ℂ B ℓ) :
    DifferentiableAt ℂ (backY A B) ℓ :=
  holoFixedPt_differentiableAt (lt_of_le_of_lt (norm_backOp_le hℓ) (by norm_num))
    (backOp_differentiableAt ℓ) ((hA.smul_const backBasis0).fun_add (hB.smul_const backBasis1))

lemma backU_differentiableAt {A B : ℂ → ℂ} {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 64)
    (hA : DifferentiableAt ℂ A ℓ) (hB : DifferentiableAt ℂ B ℓ) (x : ℝ) :
    DifferentiableAt ℂ (fun z => backU A B z x) ℓ := by
  let p : Iic xLeft := ⟨min x xLeft, min_le_right x xLeft⟩
  have hcomp : DifferentiableAt ℂ (bcfEvalCLM p ∘ backY A B) ℓ :=
    (bcfEvalCLM p).differentiableAt.comp ℓ (backY_differentiableAt hℓ hA hB)
  exact hcomp.const_mul (Real.exp ((1 / 32 : ℝ) * (xLeft - x)) : ℂ)

lemma backU_even {A B : ℂ → ℂ} {ℓ : ℂ} (hA : A (-ℓ) = A ℓ) (hB : B (-ℓ) = B ℓ) (x : ℝ) :
    backU A B (-ℓ) x = backU A B ℓ x ∧ backU' A B (-ℓ) x = backU' A B ℓ x := by
  have hY : backY A B (-ℓ) = backY A B ℓ := by
    unfold backY holoFixedPt backRHS; rw [backOp_even, hA, hB]
  constructor
  · unfold backU; rw [hY]
  · unfold backU' backU; rw [hB, neg_sq, hY]

lemma backY_conj {A B : ℂ → ℂ} {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 64)
    (hA : A (conj ℓ) = conj (A ℓ)) (hB : B (conj ℓ) = conj (B ℓ)) :
    backY A B (conj ℓ) = bcfConj (backY A B ℓ) := by
  have hℓc : ‖conj ℓ‖ ≤ 1 / 64 := by simpa using hℓ
  unfold backY
  refine holoFixedPt_conj (lt_of_le_of_lt (norm_backOp_le hℓc) (by norm_num))
    (lt_of_le_of_lt (norm_backOp_le hℓ) (by norm_num)) (backOp_conj ℓ) ?_
  ext x
  have hb0 : backBasis0 x = (Real.exp (-(1 / 32 : ℝ) * (xLeft - (x : ℝ))) : ℂ) := rfl
  have hb1 : backBasis1 x =
      ((((x : ℝ) - xLeft) * Real.exp (-(1 / 32 : ℝ) * (xLeft - (x : ℝ))) : ℝ) : ℂ) := rfl
  have hL : backRHS A B (conj ℓ) x = A (conj ℓ) * backBasis0 x + B (conj ℓ) * backBasis1 x := rfl
  have hR : bcfConj (backRHS A B ℓ) x = conj (A ℓ * backBasis0 x + B ℓ * backBasis1 x) := rfl
  rw [hL, hR, hb0, hb1, hA, hB, map_add, map_mul, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal]

lemma backU_conj {A B : ℂ → ℂ} {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 64)
    (hA : A (conj ℓ) = conj (A ℓ)) (hB : B (conj ℓ) = conj (B ℓ)) (x : ℝ) :
    backU A B (conj ℓ) x = conj (backU A B ℓ x) ∧
      backU' A B (conj ℓ) x = conj (backU' A B ℓ x) := by
  have hY := backY_conj hℓ hA hB
  have hU : ∀ s : ℝ, backU A B (conj ℓ) s = conj (backU A B ℓ s) := fun s => by
    unfold backU; rw [hY, extIic_conj, map_mul, Complex.conj_ofReal]
  refine ⟨hU x, ?_⟩
  unfold backU'
  have hi : IntervalIntegrable (fun t : ℝ => ((innerQ t : ℂ) + ℓ ^ 2) * backU A B ℓ t) volume x xLeft := by
    have hcont : Continuous (fun t : ℝ => ((innerQ t : ℂ) + ℓ ^ 2) *
        ((Real.exp ((1 / 32 : ℝ) * (xLeft - t)) : ℂ) * extIic (backY A B ℓ) t)) :=
      ((Complex.continuous_ofReal.comp continuous_innerQ).add continuous_const).mul
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).mul
          (continuous_extIic (backY A B ℓ)))
    exact hcont.intervalIntegrable x xLeft
  rw [map_sub, ← hB, conj_intervalIntegral hi]
  refine congrArg (B (conj ℓ) - ·) (intervalIntegral.integral_congr fun t _ => ?_)
  rw [hU t, map_mul, map_add, Complex.conj_ofReal, map_pow]

/-- `backU` solves `u'' = (q + ℓ²) u` on `Iic xLeft` with `u(xLeft) = A ℓ`, `u'(xLeft) = B ℓ`. -/
theorem backU_spec (A B : ℂ → ℂ) {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 64) :
    backU A B ℓ xLeft = A ℓ ∧
      backU' A B ℓ xLeft = B ℓ ∧
      ∀ x ≤ xLeft,
        HasDerivWithinAt (backU A B ℓ) (backU' A B ℓ x) (Iic xLeft) x ∧
        HasDerivWithinAt (backU' A B ℓ)
          (((innerQ x : ℂ) + ℓ ^ 2) * backU A B ℓ x) (Iic xLeft) x := by
  set u := backU A B ℓ with hudef
  set u' := backU' A B ℓ with hu'def
  let F : ℝ → ℂ := fun t => ((innerQ t : ℂ) + ℓ ^ 2) * u t
  have huc : Continuous u := by
    unfold u backU
    have := continuous_extIic (backY A B ℓ); fun_prop
  have hFc : Continuous F :=
    ((Complex.continuous_ofReal.comp continuous_innerQ).add continuous_const).mul huc
  have hFc2 : Continuous fun t : ℝ => (t : ℂ) * F t := Complex.continuous_ofReal.mul hFc
  have hvol : ∀ x ≤ xLeft,
      u x = A ℓ + B ℓ * ((x - xLeft : ℝ) : ℂ) + ∫ t in x..xLeft, ((t - x : ℝ) : ℂ) * F t := by
    intro x hx
    have hlt : ‖backOp ℓ‖ < 1 := lt_of_le_of_lt (norm_backOp_le hℓ) (by norm_num)
    have hfp := congrFun (congrArg DFunLike.coe
      (holoFixedPt_eq (L := backOp) (b := backRHS A B) hlt)) ⟨x, hx⟩
    change backY A B ℓ ⟨x, hx⟩ =
      (A ℓ * (Real.exp (-(1 / 32 : ℝ) * (xLeft - x)) : ℂ) +
        B ℓ * ((((x - xLeft) * Real.exp (-(1 / 32 : ℝ) * (xLeft - x)) : ℝ) : ℂ))) +
      ((∫ t in x..xLeft, ((t - x : ℝ) : ℂ) * Real.exp (-(1 / 32 : ℝ) * (t - x)) *
          (innerQ t : ℂ) * extIic (backY A B ℓ) t) +
        ℓ ^ 2 * ∫ t in x..xLeft, ((t - x : ℝ) : ℂ) * Real.exp (-(1 / 32 : ℝ) * (t - x)) *
          ((1 : ℝ) : ℂ) * extIic (backY A B ℓ) t) at hfp
    have hmul := congrArg ((Real.exp ((1 / 32 : ℝ) * (xLeft - x)) : ℂ) * ·) hfp
    have hcancel : (Real.exp ((1 / 32 : ℝ) * (xLeft - x)) : ℂ) *
        (Real.exp (-(1 / 32 : ℝ) * (xLeft - x)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add,
        show (1 / 32 : ℝ) * (xLeft - x) + -(1 / 32 : ℝ) * (xLeft - x) = 0 by ring,
        Real.exp_zero, Complex.ofReal_one]
    have hi1 : IntervalIntegrable (fun t : ℝ => ((t - x : ℝ) : ℂ) *
        Real.exp (-(1 / 32 : ℝ) * (t - x)) * (innerQ t : ℂ) * extIic (backY A B ℓ) t)
        volume x xLeft := by
      have := continuous_extIic (backY A B ℓ); have := continuous_innerQ
      exact (by fun_prop : Continuous fun t : ℝ => ((t - x : ℝ) : ℂ) *
        Real.exp (-(1 / 32 : ℝ) * (t - x)) * (innerQ t : ℂ) *
          extIic (backY A B ℓ) t).intervalIntegrable x xLeft
    have hi2 : IntervalIntegrable (fun t : ℝ => ℓ ^ 2 * (((t - x : ℝ) : ℂ) *
        Real.exp (-(1 / 32 : ℝ) * (t - x)) * ((1 : ℝ) : ℂ) * extIic (backY A B ℓ) t))
        volume x xLeft := by
      have := continuous_extIic (backY A B ℓ)
      exact (by fun_prop : Continuous fun t : ℝ => ℓ ^ 2 * (((t - x : ℝ) : ℂ) *
        Real.exp (-(1 / 32 : ℝ) * (t - x)) * ((1 : ℝ) : ℂ) *
          extIic (backY A B ℓ) t)).intervalIntegrable x xLeft
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2,
      mul_add, mul_add, ← intervalIntegral.integral_const_mul] at hmul
    have hLHS : (Real.exp ((1 / 32 : ℝ) * (xLeft - x)) : ℂ) * backY A B ℓ ⟨x, hx⟩ = u x := by
      unfold u backU; rw [extIic_eq _ hx]
    rw [hLHS] at hmul
    have hA : (Real.exp ((1 / 32 : ℝ) * (xLeft - x)) : ℂ) *
        (A ℓ * (Real.exp (-(1 / 32 : ℝ) * (xLeft - x)) : ℂ)) = A ℓ := by
      linear_combination A ℓ * hcancel
    have hB : (Real.exp ((1 / 32 : ℝ) * (xLeft - x)) : ℂ) *
        (B ℓ * ((((x - xLeft) * Real.exp (-(1 / 32 : ℝ) * (xLeft - x)) : ℝ) : ℂ))) =
        B ℓ * ((x - xLeft : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul]; linear_combination (B ℓ * ((x - xLeft : ℝ) : ℂ)) * hcancel
    have hInt : (∫ t in x..xLeft, (Real.exp ((1 / 32 : ℝ) * (xLeft - x)) : ℂ) *
          (((t - x : ℝ) : ℂ) * Real.exp (-(1 / 32 : ℝ) * (t - x)) * (innerQ t : ℂ) *
              extIic (backY A B ℓ) t +
            ℓ ^ 2 * (((t - x : ℝ) : ℂ) * Real.exp (-(1 / 32 : ℝ) * (t - x)) * ((1 : ℝ) : ℂ) *
              extIic (backY A B ℓ) t))) =
        ∫ t in x..xLeft, ((t - x : ℝ) : ℂ) * F t := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [F, u, backU, Complex.ofReal_one, mul_one]
      have hexp : (Real.exp ((1 / 32 : ℝ) * (xLeft - x)) : ℂ) *
          (Real.exp (-(1 / 32 : ℝ) * (t - x)) : ℂ) =
          (Real.exp ((1 / 32 : ℝ) * (xLeft - t)) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
      linear_combination (((t - x : ℝ) : ℂ) * ((innerQ t : ℂ) + ℓ ^ 2) *
        extIic (backY A B ℓ) t) * hexp
    rw [hA, hB, hInt] at hmul
    exact hmul
  have hdu : ∀ x : ℝ, HasDerivAt
      (fun r : ℝ => A ℓ + B ℓ * ((r - xLeft : ℝ) : ℂ) + ∫ t in r..xLeft, ((t - r : ℝ) : ℂ) * F t)
      (u' x) x := by
    intro x
    have hsplit : (fun r : ℝ => ∫ t in r..xLeft, ((t - r : ℝ) : ℂ) * F t) =
        fun r : ℝ => (∫ t in r..xLeft, (t : ℂ) * F t) - (r : ℂ) * ∫ t in r..xLeft, F t := by
      funext r
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (hFc2.intervalIntegrable r xLeft) ((hFc.intervalIntegrable r xLeft).const_mul _)]
      refine intervalIntegral.integral_congr fun t _ => by push_cast; ring
    have hd1 : HasDerivAt (fun r : ℝ => ∫ t in r..xLeft, F t) (-F x) x :=
      intervalIntegral.integral_hasDerivAt_left (hFc.intervalIntegrable x xLeft)
        (hFc.stronglyMeasurableAtFilter volume (𝓝 x)) hFc.continuousAt
    have hd2 : HasDerivAt (fun r : ℝ => ∫ t in r..xLeft, (t : ℂ) * F t) (-((x : ℂ) * F x)) x :=
      intervalIntegral.integral_hasDerivAt_left (hFc2.intervalIntegrable x xLeft)
        (hFc2.stronglyMeasurableAtFilter volume (𝓝 x)) hFc2.continuousAt
    have hd_int : HasDerivAt (fun r : ℝ => ∫ t in r..xLeft, ((t - r : ℝ) : ℂ) * F t)
        (-(∫ t in x..xLeft, F t)) x := by
      rw [hsplit]
      have := hd2.fun_sub ((Complex.ofRealCLM.hasDerivAt (x := x)).fun_mul hd1)
      refine this.congr_deriv ?_; simp
    have hd_lin : HasDerivAt (fun r : ℝ => A ℓ + B ℓ * ((r - xLeft : ℝ) : ℂ)) (B ℓ) x := by
      have hr : HasDerivAt (fun r : ℝ => ((r - xLeft : ℝ) : ℂ)) 1 x := by
        have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_id' x).sub_const xLeft)
        exact hcomp.congr_deriv (by simp)
      simpa using (hr.const_mul (B ℓ)).const_add (A ℓ)
    exact (hd_lin.fun_add hd_int).congr_deriv (by unfold u' backU' F; ring)
  refine ⟨?_, ?_, fun x hx => ⟨?_, ?_⟩⟩
  · have h := hvol xLeft le_rfl; simpa using h
  · simp [u', backU']
  · exact (hdu x).hasDerivWithinAt.congr (fun t ht => hvol t ht) (hvol x hx)
  · have hd' : HasDerivAt u' (F x) x := by
      have h1 : HasDerivAt (fun r : ℝ => ∫ t in r..xLeft, F t) (-F x) x :=
        intervalIntegral.integral_hasDerivAt_left (hFc.intervalIntegrable x xLeft)
          (hFc.stronglyMeasurableAtFilter volume (𝓝 x)) hFc.continuousAt
      exact ((hasDerivAt_const x (B ℓ)).fun_sub h1).congr_deriv (by ring)
    exact hd'.hasDerivWithinAt

end LeftBackwardIVP

end ThermoBlowup.InnerCount
