/-
Copyright (c) 2026. All rights reserved.

# The ideal zero-energy Green operator on sources (tools for `lowv4:reduction`)

For a continuous source `s` supported in `[A, B]`, the function
`v₀ = R₀s = ϑ(η)∫_A^η u₋s + u₋(η)∫_η^B ϑs` (with `R₀(x,y) = u₋(min)ϑ(max)` the kernel of the
threshold operator `S₀ = √V R₀ √V` of Lemma `thresholdv4:lemma`) is `C²` and solves
`-v₀'' + qv₀ = s` (by the Wronskian `u₋'ϑ - u₋ϑ' = 1`); to the left of the support it is the
multiple `(∫ϑs)u₋` of the bounded solution, to the right the multiple `(∫u₋s)ϑ` of the decaying
one; and `v₀(η) = ∫R₀(η,t)s(t)dt`, `|v₀(η)| ≤ 3(1 + |η|)∫(1 + |t|)|s|`.
-/
import ThermoBlowup.ThresholdOp

open Real Set Filter Topology MeasureTheory intervalIntegral
open scoped ComplexConjugate

namespace ThermoBlowup

section IdealSol

variable {s : ℝ → ℂ} {A B : ℝ}

/-- `∫_A^η u₋s`. -/
noncomputable def zeroGreenL (s : ℝ → ℂ) (A η : ℝ) : ℂ := ∫ t in A..η, (uMinus t : ℂ) * s t

/-- `∫_η^B ϑs`. -/
noncomputable def zeroGreenR (s : ℝ → ℂ) (B η : ℝ) : ℂ := ∫ t in η..B, (innerTheta t : ℂ) * s t

/-- `v₀ = R₀s`. -/
noncomputable def idealSol (s : ℝ → ℂ) (A B η : ℝ) : ℂ :=
  (innerTheta η : ℂ) * zeroGreenL s A η + (uMinus η : ℂ) * zeroGreenR s B η

/-- `v₀'`. -/
noncomputable def idealSolD (s : ℝ → ℂ) (A B η : ℝ) : ℂ :=
  ((-absD η : ℝ) : ℂ) * zeroGreenL s A η + (uMinus' η : ℂ) * zeroGreenR s B η

lemma continuous_R0_right (η : ℝ) : Continuous fun t => R0 η t := by
  unfold R0
  exact (continuous_uMinus.comp (continuous_const.min continuous_id)).mul
    (continuous_innerTheta.comp (continuous_const.max continuous_id))

lemma hasDerivAt_zeroGreenL (hs : Continuous s) (η : ℝ) :
    HasDerivAt (zeroGreenL s A) ((uMinus η : ℂ) * s η) η := by
  have hc : Continuous fun t => (uMinus t : ℂ) * s t :=
    (Complex.continuous_ofReal.comp continuous_uMinus).mul hs
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma hasDerivAt_zeroGreenR (hs : Continuous s) (η : ℝ) :
    HasDerivAt (zeroGreenR s B) (-((innerTheta η : ℂ) * s η)) η := by
  have hc : Continuous fun t => (innerTheta t : ℂ) * s t :=
    (Complex.continuous_ofReal.comp continuous_innerTheta).mul hs
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- `v₀' = ϑ'∫_A^η u₋s + u₋'∫_η^B ϑs` (the boundary terms cancel). -/
theorem hasDerivAt_idealSol (hs : Continuous s) (η : ℝ) :
    HasDerivAt (idealSol s A B) (idealSolD s A B η) η := by
  have h1 : HasDerivAt (fun y => (innerTheta y : ℂ)) ((-absD η : ℝ) : ℂ) η :=
    (hasDerivAt_theta_absD η).ofReal_comp
  have h2 : HasDerivAt (fun y => (uMinus y : ℂ)) (uMinus' η : ℂ) η :=
    (hasDerivAt_uMinus η).ofReal_comp
  have key := (h1.mul (hasDerivAt_zeroGreenL (A := A) hs η)).add (h2.mul (hasDerivAt_zeroGreenR (B := B) hs η))
  show HasDerivAt (fun y => (innerTheta y : ℂ) * zeroGreenL s A y + (uMinus y : ℂ) * zeroGreenR s B y) _ η
  refine key.congr_deriv ?_
  unfold idealSolD
  ring

/-- **`-v₀'' + qv₀ = s`**: `v₀'' = qv₀ - s`. -/
theorem hasDerivAt_idealSolD (hs : Continuous s) (η : ℝ) :
    HasDerivAt (idealSolD s A B) ((innerQ η : ℂ) * idealSol s A B η - s η) η := by
  have h1 : HasDerivAt (fun y => ((-absD y : ℝ) : ℂ)) (thV η : ℂ) η := by
    have := (hasDerivAt_absD η).neg.ofReal_comp
    simpa using this
  have h2 : HasDerivAt (fun y => (uMinus' y : ℂ)) ((innerQ η * uMinus η : ℝ) : ℂ) η :=
    (hasDerivAt_uMinus' η).ofReal_comp
  have key := (h1.mul (hasDerivAt_zeroGreenL (A := A) hs η)).add (h2.mul (hasDerivAt_zeroGreenR (B := B) hs η))
  show HasDerivAt (fun y => ((-absD y : ℝ) : ℂ) * zeroGreenL s A y + (uMinus' y : ℂ) * zeroGreenR s B y) _ η
  refine key.congr_deriv ?_
  have hw := uMinus_wronskian η
  have hw' : ((uMinus' η : ℝ) : ℂ) * (innerTheta η : ℂ) + (uMinus η : ℂ) * (absD η : ℂ) = 1 := by
    have : ((uMinus' η * innerTheta η + uMinus η * absD η : ℝ) : ℂ) = 1 := by
      rw [show uMinus' η * innerTheta η + uMinus η * absD η = 1 by linarith]; simp
    push_cast at this; exact this
  unfold idealSol thV
  push_cast
  linear_combination (-(s η)) * hw'

lemma continuous_idealSol (hs : Continuous s) : Continuous (idealSol s A B) :=
  continuous_iff_continuousAt.mpr fun η => (hasDerivAt_idealSol hs η).continuousAt

lemma continuous_idealSolD (hs : Continuous s) : Continuous (idealSolD s A B) :=
  continuous_iff_continuousAt.mpr fun η => (hasDerivAt_idealSolD hs η).continuousAt

variable (hsupp : ∀ t, t ∉ Icc A B → s t = 0)
include hsupp

lemma zeroGreenL_of_le {η : ℝ} (hη : η ≤ A) : zeroGreenL s A η = 0 := by
  unfold zeroGreenL
  rw [intervalIntegral.integral_symm, neg_eq_zero]
  rw [intervalIntegral.integral_of_le hη]
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  have hnull : (volume : Measure ℝ) {A} = 0 := Real.volume_singleton
  refine (measure_eq_zero_iff_ae_notMem.mp hnull).mono fun t ht htI => ?_
  have : t < A := lt_of_le_of_ne htI.2 ht
  rw [hsupp t (fun h => absurd h.1 (not_le.mpr this)), mul_zero]

lemma zeroGreenR_of_ge {η : ℝ} (hη : B ≤ η) : zeroGreenR s B η = 0 := by
  unfold zeroGreenR
  rw [intervalIntegral.integral_symm, neg_eq_zero, intervalIntegral.integral_of_le hη]
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  refine Eventually.of_forall fun t htI => ?_
  rw [hsupp t (fun h => absurd h.2 (not_le.mpr htI.1)), mul_zero]

lemma zeroGreenR_of_le {η : ℝ} (hη : η ≤ A) (hAB : A ≤ B) (hs : Continuous s) :
    zeroGreenR s B η = zeroGreenR s B A := by
  unfold zeroGreenR
  have hc : Continuous fun t => (innerTheta t : ℂ) * s t :=
    (Complex.continuous_ofReal.comp continuous_innerTheta).mul hs
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := A) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have : ∫ t in η..A, (innerTheta t : ℂ) * s t = 0 := by
    rw [intervalIntegral.integral_of_le hη]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    have hnull : (volume : Measure ℝ) {A} = 0 := Real.volume_singleton
    refine (measure_eq_zero_iff_ae_notMem.mp hnull).mono fun t ht htI => ?_
    have : t < A := lt_of_le_of_ne htI.2 ht
    rw [hsupp t (fun h => absurd h.1 (not_le.mpr this)), mul_zero]
  rw [this, zero_add]

lemma zeroGreenL_of_ge {η : ℝ} (hη : B ≤ η) (hs : Continuous s) : zeroGreenL s A η = zeroGreenL s A B := by
  unfold zeroGreenL
  have hc : Continuous fun t => (uMinus t : ℂ) * s t :=
    (Complex.continuous_ofReal.comp continuous_uMinus).mul hs
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := B) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have : ∫ t in B..η, (uMinus t : ℂ) * s t = 0 := by
    rw [intervalIntegral.integral_of_le hη]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    refine Eventually.of_forall fun t htI => ?_
    rw [hsupp t (fun h => absurd h.2 (not_le.mpr htI.1)), mul_zero]
  rw [this, add_zero]

/-- **To the left of the support** `v₀ = (∫ϑs)u₋`, `v₀' = (∫ϑs)u₋'`. -/
theorem idealSol_left {η : ℝ} (hη : η ≤ A) (hAB : A ≤ B) (hs : Continuous s) :
    idealSol s A B η = (uMinus η : ℂ) * zeroGreenR s B A ∧
      idealSolD s A B η = (uMinus' η : ℂ) * zeroGreenR s B A := by
  unfold idealSol idealSolD
  rw [zeroGreenL_of_le hsupp hη, zeroGreenR_of_le hsupp hη hAB hs]
  constructor <;> ring

/-- **To the right of the support** `v₀ = (∫u₋s)ϑ`, `v₀' = -(∫u₋s)|ϑ'|`. -/
theorem idealSol_right {η : ℝ} (hη : B ≤ η) (hs : Continuous s) :
    idealSol s A B η = (innerTheta η : ℂ) * zeroGreenL s A B ∧
      idealSolD s A B η = ((-absD η : ℝ) : ℂ) * zeroGreenL s A B := by
  unfold idealSol idealSolD
  rw [zeroGreenR_of_ge hsupp hη, zeroGreenL_of_ge hsupp hη hs]
  constructor <;> ring

/-- **`v₀ = ∫R₀(η,t)s(t)dt`.** -/
theorem idealSol_eq_integral (hAB : A ≤ B) (hs : Continuous s) (η : ℝ) :
    idealSol s A B η = ∫ t, (R0 η t : ℂ) * s t := by
  have hc : Continuous fun t => (R0 η t : ℂ) * s t := by
    exact (Complex.continuous_ofReal.comp (continuous_R0_right η)).mul hs
  -- the integrand vanishes off `[A, B]`
  have hsuppI : ∫ t, (R0 η t : ℂ) * s t = ∫ t in A..B, (R0 η t : ℂ) * s t := by
    have h0 : ∀ t ∉ Icc A B, (R0 η t : ℂ) * s t = 0 := fun t ht => by rw [hsupp t ht, mul_zero]
    calc ∫ t, (R0 η t : ℂ) * s t = ∫ t in Icc A B, (R0 η t : ℂ) * s t :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero h0).symm
      _ = ∫ t in Ioc A B, (R0 η t : ℂ) * s t := integral_Icc_eq_integral_Ioc
      _ = ∫ t in A..B, (R0 η t : ℂ) * s t := (intervalIntegral.integral_of_le hAB).symm
  rw [hsuppI]
  -- split at `c = clamp η`
  set c := max A (min η B) with hcdef
  have hAc : A ≤ c := le_max_left _ _
  have hcB : c ≤ B := max_le hAB (min_le_right _ _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := c) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  -- on `[A, c]`, `t ≤ η` (a.e.), so `R₀(η,t) = u₋(t)ϑ(η)`
  have hleft : ∫ t in A..c, (R0 η t : ℂ) * s t = (innerTheta η : ℂ) * zeroGreenL s A c := by
    unfold zeroGreenL
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hnull : (volume : Measure ℝ) {c} = 0 := Real.volume_singleton
    refine (measure_eq_zero_iff_ae_notMem.mp hnull).mono fun t ht htI => ?_
    rw [uIoc_of_le hAc] at htI
    rcases le_or_gt t η with htη | htη
    · rw [R0_of_ge htη]; push_cast; ring
    · -- then `η < t ≤ c`, so `c = A` or `c = B`... in both cases `s t = 0` or `t = c`
      have hcη : c ≤ max A η := max_le_max le_rfl (min_le_left _ _)
      have : t ≤ max A η := htI.2.trans hcη
      have htA : t ≤ A := by
        rcases le_total A η with h | h
        · rw [max_eq_right h] at this; linarith
        · rwa [max_eq_left h] at this
      exact absurd (le_antisymm htA htI.1.le) (by linarith [htI.1])
  -- on `[c, B]`, `η ≤ t` (a.e.), so `R₀(η,t) = u₋(η)ϑ(t)`
  have hright : ∫ t in c..B, (R0 η t : ℂ) * s t = (uMinus η : ℂ) * zeroGreenR s B c := by
    unfold zeroGreenR
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    refine Eventually.of_forall fun t htI => ?_
    rw [uIoc_of_le hcB] at htI
    rcases le_or_gt η t with hηt | hηt
    · rw [R0_of_le hηt]; push_cast; ring
    · -- `t < η` and `c < t`: then `c = B ≤ ... ` impossible unless `s t = 0`
      have h1 : c < t := htI.1
      have h2 : min η B ≤ c := le_max_right _ _
      have : B < t ∨ η < t := by
        rcases le_total η B with h | h
        · rw [min_eq_left h] at h2; right; linarith
        · rw [min_eq_right h] at h2; left; linarith
      rcases this with h | h
      · rw [hsupp t (fun hh => absurd hh.2 (not_le.mpr h)), mul_zero, mul_zero, mul_zero]
      · exact absurd h (not_lt.mpr hηt.le)
  rw [hleft, hright]
  -- compare with the clamped integrals
  unfold idealSol
  rcases le_total η A with h | h
  · have hc' : c = A := by rw [hcdef]; exact max_eq_left ((min_le_left _ _).trans h)
    rw [hc', zeroGreenL_of_le hsupp le_rfl, zeroGreenL_of_le hsupp h, zeroGreenR_of_le hsupp h hAB hs]
  · rcases le_total η B with h' | h'
    · have hc' : c = η := by rw [hcdef, min_eq_left h', max_eq_right h]
      rw [hc']
    · have hc' : c = B := by rw [hcdef, min_eq_right h', max_eq_right hAB]
      rw [hc', zeroGreenR_of_ge hsupp le_rfl, zeroGreenR_of_ge hsupp h', zeroGreenL_of_ge hsupp h' hs]

/-- **`|v₀(η)| ≤ 3(1 + |η|)∫_A^B(1 + |t|)|s|`.** -/
theorem norm_idealSol_le (hAB : A ≤ B) (hs : Continuous s) (η : ℝ) :
    ‖idealSol s A B η‖ ≤ 3 * (1 + |η|) * ∫ t in A..B, (1 + |t|) * ‖s t‖ := by
  rw [idealSol_eq_integral hsupp hAB hs]
  have hc : Continuous fun t => (R0 η t : ℂ) * s t := by
    exact (Complex.continuous_ofReal.comp (continuous_R0_right η)).mul hs
  have hsuppI : ∫ t, (R0 η t : ℂ) * s t = ∫ t in A..B, (R0 η t : ℂ) * s t := by
    have h0 : ∀ t ∉ Icc A B, (R0 η t : ℂ) * s t = 0 := fun t ht => by rw [hsupp t ht, mul_zero]
    calc ∫ t, (R0 η t : ℂ) * s t = ∫ t in Icc A B, (R0 η t : ℂ) * s t :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero h0).symm
      _ = ∫ t in Ioc A B, (R0 η t : ℂ) * s t := integral_Icc_eq_integral_Ioc
      _ = ∫ t in A..B, (R0 η t : ℂ) * s t := (intervalIntegral.integral_of_le hAB).symm
  rw [hsuppI]
  refine (intervalIntegral.norm_integral_le_integral_norm hAB).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hAB (hc.norm.intervalIntegrable _ _)
    ((continuous_const.mul ((continuous_const.add continuous_abs).mul hs.norm)).intervalIntegrable _ _)
    fun t _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (R0_pos η t)]
  have := (R0_le η t).2
  have h0 := norm_nonneg (s t)
  calc R0 η t * ‖s t‖ ≤ 3 * (1 + |η|) * (1 + |t|) * ‖s t‖ := mul_le_mul_of_nonneg_right this h0
    _ = _ := by ring

end IdealSol

end ThermoBlowup
