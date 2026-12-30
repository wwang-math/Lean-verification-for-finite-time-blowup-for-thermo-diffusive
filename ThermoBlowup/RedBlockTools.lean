/-
Copyright (c) 2026. All rights reserved.

# Tools for the block estimate of the low-annulus reduction (`lowv4:reduction`)

* Cauchy–Schwarz for interval integrals (`integral_mul_le_sqrt`, `norm_integral_mul_le`),
  from the nonnegativity of `∫(tk - F)²` and the discriminant;
* continuous functions supported in `[p, q]` as elements of `L²(ℝ)`: the norm, the inner
  product, the pairings with `u = √V`, `v = ϑ√V` and the threshold operator `S₀` as iterated
  integrals (`norm_toLp_supp`, `inner_toLp_supp`, `inner_toLp_uL`, `inner_vL_toLp`,
  `inner_toLp_threshold`);
* separable kernel bounds: `|∫∫ f̄ K h| ≤ (∫|f|g)(∫|h|g)·κ` when `|K(η,t)| ≤ κ g(η)g(t)`.
-/
import ThermoBlowup.ThresholdOp
import Mathlib.Algebra.QuadraticDiscriminant

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup

local notation "L2R" => Lp ℂ 2 (volume : Measure ℝ)

section CS

variable {p q : ℝ}

/-- **Cauchy–Schwarz** for interval integrals of nonnegative continuous functions. -/
theorem integral_mul_le_sqrt {k F : ℝ → ℝ} (hpq : p ≤ q) (hk : ContinuousOn k (Icc p q))
    (hF : ContinuousOn F (Icc p q)) (hk0 : ∀ t ∈ Icc p q, 0 ≤ k t) (hF0 : ∀ t ∈ Icc p q, 0 ≤ F t) :
    ∫ t in p..q, k t * F t ≤
      Real.sqrt (∫ t in p..q, k t ^ 2) * Real.sqrt (∫ t in p..q, F t ^ 2) := by
  set A := ∫ t in p..q, k t ^ 2 with hA
  set B := ∫ t in p..q, F t ^ 2 with hB
  set I := ∫ t in p..q, k t * F t with hI
  have hki : IntervalIntegrable (fun t => k t ^ 2) volume p q :=
    (hk.pow 2).intervalIntegrable_of_Icc hpq
  have hFi : IntervalIntegrable (fun t => F t ^ 2) volume p q :=
    (hF.pow 2).intervalIntegrable_of_Icc hpq
  have hkFi : IntervalIntegrable (fun t => k t * F t) volume p q :=
    (hk.mul hF).intervalIntegrable_of_Icc hpq
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hpq fun t ht => mul_nonneg (hk0 t ht) (hF0 t ht)
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hpq fun t _ => sq_nonneg _
  have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg hpq fun t _ => sq_nonneg _
  have hquad : ∀ x : ℝ, 0 ≤ A * (x * x) + (-2 * I) * x + B := by
    intro x
    have h0 : 0 ≤ ∫ t in p..q, (x * k t - F t) ^ 2 :=
      intervalIntegral.integral_nonneg hpq fun t _ => sq_nonneg _
    have e : ∫ t in p..q, (x * k t - F t) ^ 2 =
        x ^ 2 * A - 2 * x * I + B := by
      have e1 : (fun t => (x * k t - F t) ^ 2) =
          fun t => x ^ 2 * k t ^ 2 - 2 * x * (k t * F t) + F t ^ 2 := by funext t; ring
      rw [e1, intervalIntegral.integral_add ((hki.const_mul _).sub (hkFi.const_mul _)) hFi,
        intervalIntegral.integral_sub (hki.const_mul _) (hkFi.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [e] at h0
    nlinarith
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  have hI2 : I ^ 2 ≤ A * B := by nlinarith
  rw [← Real.sqrt_mul hA0]
  calc I = Real.sqrt (I ^ 2) := (Real.sqrt_sq hI0).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hI2

/-- **Cauchy–Schwarz, complex form**: `|∫ k f| ≤ (∫ k²)^{1/2}(∫ |f|²)^{1/2}`. -/
theorem norm_integral_mul_le {k : ℝ → ℝ} {f : ℝ → ℂ} (hpq : p ≤ q) (hk : ContinuousOn k (Icc p q))
    (hf : ContinuousOn f (Icc p q)) (hk0 : ∀ t ∈ Icc p q, 0 ≤ k t) :
    ‖∫ t in p..q, (k t : ℂ) * f t‖ ≤
      Real.sqrt (∫ t in p..q, k t ^ 2) * Real.sqrt (∫ t in p..q, ‖f t‖ ^ 2) := by
  calc ‖∫ t in p..q, (k t : ℂ) * f t‖ ≤ ∫ t in p..q, ‖(k t : ℂ) * f t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hpq
    _ = ∫ t in p..q, k t * ‖f t‖ := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hpq] at ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hk0 t ht)]
    _ ≤ _ := integral_mul_le_sqrt hpq hk (continuous_norm.comp_continuousOn hf) hk0
        (fun t _ => norm_nonneg _)

/-- The bound by a pointwise majorant: `|∫ k f| ≤ ∫ g|f|` when `|k| ≤ g`. -/
theorem norm_integral_le_of_le {k f : ℝ → ℂ} {g : ℝ → ℝ} (hpq : p ≤ q)
    (hk : ∀ t ∈ Icc p q, ‖k t‖ ≤ g t) (hkf : ContinuousOn (fun t => k t * f t) (Icc p q))
    (hg : ContinuousOn (fun t => g t * ‖f t‖) (Icc p q)) :
    ‖∫ t in p..q, k t * f t‖ ≤ ∫ t in p..q, g t * ‖f t‖ := by
  refine (intervalIntegral.norm_integral_le_integral_norm hpq).trans ?_
  refine intervalIntegral.integral_mono_on hpq
    ((continuous_norm.comp_continuousOn hkf).intervalIntegrable_of_Icc hpq)
    (hg.intervalIntegrable_of_Icc hpq) fun t ht => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hk t ht) (norm_nonneg _)

end CS

section Supported

variable {p q : ℝ} {f g h : ℝ → ℂ}

/-- An integral over `ℝ` of a function vanishing off `[p, q]`. -/
lemma integral_eq_interval_of_supp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} (hpq : p ≤ q) (hs : ∀ t, t ∉ Icc p q → F t = 0) :
    ∫ t, F t = ∫ t in p..q, F t := by
  calc ∫ t, F t = ∫ t in Icc p q, F t := (setIntegral_eq_integral_of_forall_compl_eq_zero hs).symm
    _ = ∫ t in Ioc p q, F t := integral_Icc_eq_integral_Ioc
    _ = ∫ t in p..q, F t := (intervalIntegral.integral_of_le hpq).symm

/-- A continuous function supported in `[p, q]` is square integrable. -/
lemma memLp_two_of_supp (hf : Continuous f) (hs : ∀ t, t ∉ Icc p q → f t = 0) :
    MemLp f 2 (volume : Measure ℝ) := by
  have hc : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_Icc (a := p) (b := q)) fun t ht => hs t ht
  exact hf.memLp_of_hasCompactSupport hc

/-- The `L²` element of a continuous function supported in `[p, q]`. -/
noncomputable def toL2 (hf : Continuous f) (hs : ∀ t, t ∉ Icc p q → f t = 0) : L2R :=
  (memLp_two_of_supp hf hs).toLp f

lemma toL2_ae (hf : Continuous f) (hs : ∀ t, t ∉ Icc p q → f t = 0) :
    (toL2 hf hs : ℝ → ℂ) =ᵐ[volume] f := MemLp.coeFn_toLp _

/-- **The inner product** `⟨f, g⟩ = ∫_p^q f̄g`. -/
lemma inner_toL2 (hpq : p ≤ q) (hf : Continuous f) (hfs : ∀ t, t ∉ Icc p q → f t = 0)
    (hg : Continuous g) (hgs : ∀ t, t ∉ Icc p q → g t = 0) :
    ⟪toL2 hf hfs, toL2 hg hgs⟫_ℂ = ∫ t in p..q, conj (f t) * g t := by
  rw [MeasureTheory.L2.inner_def]
  rw [← integral_eq_interval_of_supp hpq (fun t ht => by rw [hfs t ht, map_zero, zero_mul])]
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae hf hfs, toL2_ae hg hgs] with t h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

/-- **The norm** `‖f‖² = ∫_p^q |f|²`. -/
lemma norm_toL2_sq (hpq : p ≤ q) (hf : Continuous f) (hfs : ∀ t, t ∉ Icc p q → f t = 0) :
    ‖toL2 hf hfs‖ ^ 2 = ∫ t in p..q, ‖f t‖ ^ 2 := by
  have h := inner_toL2 hpq hf hfs hf hfs
  have h2 : ‖toL2 hf hfs‖ ^ 2 = (⟪toL2 hf hfs, toL2 hf hfs⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h2, h]
  have e : (fun t => conj (f t) * f t) = fun t => ((‖f t‖ ^ 2 : ℝ) : ℂ) := by
    funext t
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [e, intervalIntegral.integral_ofReal, Complex.ofReal_re]

lemma norm_toL2 (hpq : p ≤ q) (hf : Continuous f) (hfs : ∀ t, t ∉ Icc p q → f t = 0) :
    ‖toL2 hf hfs‖ = Real.sqrt (∫ t in p..q, ‖f t‖ ^ 2) := by
  rw [← norm_toL2_sq hpq hf hfs, Real.sqrt_sq (norm_nonneg _)]

/-- **The pairing with `u = √V`**. -/
lemma inner_toL2_uL (hpq : p ≤ q) (hf : Continuous f) (hfs : ∀ t, t ∉ Icc p q → f t = 0) :
    ⟪toL2 hf hfs, uL⟫_ℂ = ∫ t in p..q, conj (f t) * (uVec t : ℂ) := by
  rw [MeasureTheory.L2.inner_def]
  rw [← integral_eq_interval_of_supp hpq (fun t ht => by rw [hfs t ht, map_zero, zero_mul])]
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae hf hfs, uL_ae] with t h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

/-- **The pairing with `v = ϑ√V`**. -/
lemma inner_vL_toL2 (hpq : p ≤ q) (hh : Continuous h) (hhs : ∀ t, t ∉ Icc p q → h t = 0) :
    ⟪vL, toL2 hh hhs⟫_ℂ = ∫ t in p..q, (vVec t : ℂ) * h t := by
  rw [MeasureTheory.L2.inner_def]
  rw [← integral_eq_interval_of_supp hpq (fun t ht => by rw [hhs t ht, mul_zero])]
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae hh hhs, vL_ae] with t h1 h2
  rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]

/-- **The threshold operator as an iterated integral** on functions supported in `[p, q]`. -/
lemma inner_toL2_threshold (hpq : p ≤ q) (hf : Continuous f) (hfs : ∀ t, t ∉ Icc p q → f t = 0)
    (hh : Continuous h) (hhs : ∀ t, t ∉ Icc p q → h t = 0) :
    ⟪toL2 hf hfs, thresholdOp (toL2 hh hhs)⟫_ℂ =
      ∫ η in p..q, conj (f η) * ∫ t in p..q, S0C (η, t) * h t := by
  rw [MeasureTheory.L2.inner_def]
  rw [← integral_eq_interval_of_supp hpq (fun t ht => by rw [hfs t ht, map_zero, zero_mul])]
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae hf hfs, thresholdOp_apply_ae (toL2 hh hhs)] with η h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]
  congr 1
  rw [← integral_eq_interval_of_supp hpq (fun t ht => by rw [hhs t ht, mul_zero])]
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae hh hhs] with t ht
  rw [ht]

end Supported

end ThermoBlowup
