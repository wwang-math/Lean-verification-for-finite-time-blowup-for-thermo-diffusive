/-
Copyright (c) 2026. All rights reserved.

# The unitary inner scaling of the low-annulus reduction (`lowv4:reduction`)

The paper's inner rescaling `u ↦ P^{-1/2}m(x(η))^{1/2}u(x(η))`, `x(η) = 1 + (η - c₀)/P`,
"followed by extension by zero", is an isometry of `X = L²((0, ∞), m)` onto `L²((c₀ - P, ∞))`.
To obtain a unitary of `X` onto `L²(ℝ)` we glue the affine map on `x ≥ 1/2` with an exponential
on `x < 1/2`: `ξ(η) = 1 + (η - c₀)/P` for `η ≥ c₀ - P/2`, `ξ(η) = ½e^{2(η - c₀ + P/2)/P}` below.
Then `ξ` is a `C¹` increasing bijection of `ℝ` onto `(0, ∞)` with `ξ' > 0`, and
`(Uf)(η) = (ξ'(η)m(ξ(η)))^{1/2}f(ξ(η))` is a unitary (`gaugeU`) by the one-dimensional change of
variables; on functions supported where `x ≥ 1/2` it is exactly the paper's rescaling.
-/
import ThermoBlowup.RedZone
import Mathlib.MeasureTheory.Function.JacobianOneDim

open Real Set Filter Topology MeasureTheory
open scoped ENNReal

namespace ThermoBlowup

section Glue

variable {P c₀ : ℝ}

/-- The glued map `ξ : ℝ → (0, ∞)`. -/
noncomputable def gXi (P c₀ η : ℝ) : ℝ :=
  if c₀ - P / 2 ≤ η then 1 + (η - c₀) / P else 1 / 2 * Real.exp (2 * (η - (c₀ - P / 2)) / P)

/-- Its derivative. -/
noncomputable def gXi' (P c₀ η : ℝ) : ℝ :=
  if c₀ - P / 2 ≤ η then 1 / P else 1 / P * Real.exp (2 * (η - (c₀ - P / 2)) / P)

/-- Its inverse on `(0, ∞)`. -/
noncomputable def gEta (P c₀ x : ℝ) : ℝ :=
  if 1 / 2 ≤ x then c₀ + P * (x - 1) else c₀ - P / 2 + P / 2 * Real.log (2 * x)

lemma gXi_of_ge {η : ℝ} (h : c₀ - P / 2 ≤ η) : gXi P c₀ η = 1 + (η - c₀) / P := if_pos h

lemma gXi_of_lt {η : ℝ} (h : η < c₀ - P / 2) :
    gXi P c₀ η = 1 / 2 * Real.exp (2 * (η - (c₀ - P / 2)) / P) := if_neg (not_le.mpr h)

lemma gXi'_of_ge {η : ℝ} (h : c₀ - P / 2 ≤ η) : gXi' P c₀ η = 1 / P := if_pos h

lemma gXi'_of_lt {η : ℝ} (h : η < c₀ - P / 2) :
    gXi' P c₀ η = 1 / P * Real.exp (2 * (η - (c₀ - P / 2)) / P) := if_neg (not_le.mpr h)

lemma gEta_of_ge {x : ℝ} (h : 1 / 2 ≤ x) : gEta P c₀ x = c₀ + P * (x - 1) := if_pos h

lemma gEta_of_lt {x : ℝ} (h : x < 1 / 2) :
    gEta P c₀ x = c₀ - P / 2 + P / 2 * Real.log (2 * x) := if_neg (not_le.mpr h)

lemma gXi'_pos (hP : 0 < P) (η : ℝ) : 0 < gXi' P c₀ η := by
  unfold gXi'; split_ifs <;> positivity

lemma gXi_pos (hP : 0 < P) (η : ℝ) : 0 < gXi P c₀ η := by
  by_cases h : c₀ - P / 2 ≤ η
  · rw [gXi_of_ge h]
    have : -(1 / 2 : ℝ) ≤ (η - c₀) / P := by rw [le_div_iff₀ hP]; linarith
    linarith
  · rw [gXi_of_lt (not_le.mp h)]; positivity

lemma hasDerivAt_gXi (hP : 0 < P) (η : ℝ) : HasDerivAt (gXi P c₀) (gXi' P c₀ η) η := by
  have hA : ∀ t, HasDerivAt (fun s : ℝ => 1 + (s - c₀) / P) (1 / P) t := fun t => by
    simpa using (((hasDerivAt_id t).sub_const c₀).div_const P).const_add 1
  have hB : ∀ t, HasDerivAt (fun s : ℝ => 1 / 2 * Real.exp (2 * (s - (c₀ - P / 2)) / P))
      (1 / P * Real.exp (2 * (t - (c₀ - P / 2)) / P)) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => 2 * (s - (c₀ - P / 2)) / P) (2 / P) t := by
      simpa using (((hasDerivAt_id t).sub_const (c₀ - P / 2)).const_mul 2).div_const P
    have := (h1.exp).const_mul (1 / 2)
    convert this using 1
    field_simp
  rcases lt_trichotomy η (c₀ - P / 2) with h | h | h
  · have hev : (fun s : ℝ => 1 / 2 * Real.exp (2 * (s - (c₀ - P / 2)) / P)) =ᶠ[𝓝 η] gXi P c₀ :=
      eventually_of_mem (Iio_mem_nhds h) fun s hs => (gXi_of_lt hs).symm
    rw [gXi'_of_lt h]
    exact (hB η).congr_of_eventuallyEq hev.symm
  · rw [gXi'_of_ge h.symm.le, h]
    have h1 : HasDerivWithinAt (gXi P c₀) (1 / P) (Ici (c₀ - P / 2)) (c₀ - P / 2) :=
      ((hA _).hasDerivWithinAt).congr (fun s hs => gXi_of_ge (mem_Ici.mp hs)) (gXi_of_ge le_rfl)
    have h2 : HasDerivWithinAt (gXi P c₀) (1 / P) (Iic (c₀ - P / 2)) (c₀ - P / 2) := by
      have hB' := (hB (c₀ - P / 2)).hasDerivWithinAt (s := Iic (c₀ - P / 2))
      rw [sub_self, mul_zero, zero_div, Real.exp_zero, mul_one] at hB'
      have hjunc : gXi P c₀ (c₀ - P / 2) = 1 / 2 * Real.exp (2 * (c₀ - P / 2 - (c₀ - P / 2)) / P) := by
        rw [gXi_of_ge le_rfl, sub_self, mul_zero, zero_div, Real.exp_zero]
        field_simp
        ring
      refine hB'.congr (fun s hs => ?_) hjunc
      rcases eq_or_lt_of_le (mem_Iic.mp hs) with h' | h'
      · rw [h']; exact hjunc
      · exact gXi_of_lt h'
    have := h2.union h1
    rw [Iic_union_Ici] at this
    exact this.hasDerivAt Filter.univ_mem
  · have hev : (fun s : ℝ => 1 + (s - c₀) / P) =ᶠ[𝓝 η] gXi P c₀ :=
      eventually_of_mem (Ioi_mem_nhds h) fun s hs => (gXi_of_ge (le_of_lt hs)).symm
    rw [gXi'_of_ge h.le]
    exact (hA η).congr_of_eventuallyEq hev.symm

lemma gEta_gXi (hP : 0 < P) (η : ℝ) : gEta P c₀ (gXi P c₀ η) = η := by
  by_cases h : c₀ - P / 2 ≤ η
  · have hx := gXi_of_ge h
    have hge : 1 / 2 ≤ gXi P c₀ η := by
      rw [hx]
      have : -(1 / 2 : ℝ) ≤ (η - c₀) / P := by rw [le_div_iff₀ hP]; linarith
      linarith
    rw [gEta_of_ge hge, hx]
    field_simp
    ring
  · push Not at h
    have hx := gXi_of_lt h
    have hlt : gXi P c₀ η < 1 / 2 := by
      rw [hx]
      have : Real.exp (2 * (η - (c₀ - P / 2)) / P) < 1 := by
        rw [Real.exp_lt_one_iff]
        apply div_neg_of_neg_of_pos _ hP
        linarith
      linarith
    rw [gEta_of_lt hlt, hx]
    rw [show 2 * (1 / 2 * Real.exp (2 * (η - (c₀ - P / 2)) / P)) =
      Real.exp (2 * (η - (c₀ - P / 2)) / P) by ring, Real.log_exp]
    field_simp
    ring

lemma gXi_gEta (hP : 0 < P) {x : ℝ} (hx : 0 < x) : gXi P c₀ (gEta P c₀ x) = x := by
  by_cases h : 1 / 2 ≤ x
  · have he := gEta_of_ge (P := P) (c₀ := c₀) h
    have hge : c₀ - P / 2 ≤ gEta P c₀ x := by rw [he]; nlinarith
    rw [gXi_of_ge hge, he]
    field_simp
    ring
  · push Not at h
    have he := gEta_of_lt (P := P) (c₀ := c₀) h
    have hlog : Real.log (2 * x) < 0 := Real.log_neg (by positivity) (by linarith)
    have hlt : gEta P c₀ x < c₀ - P / 2 := by rw [he]; nlinarith
    rw [gXi_of_lt hlt, he]
    rw [show 2 * (c₀ - P / 2 + P / 2 * Real.log (2 * x) - (c₀ - P / 2)) / P =
      Real.log (2 * x) by field_simp; ring, Real.exp_log (by positivity)]
    ring

lemma gXi_injective (hP : 0 < P) : Function.Injective (gXi P c₀) :=
  Function.LeftInverse.injective (gEta_gXi (c₀ := c₀) hP)

lemma gXi_image (hP : 0 < P) : gXi P c₀ '' univ = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨η, -, rfl⟩; exact gXi_pos hP η
  · intro hx; exact ⟨gEta P c₀ x, mem_univ _, gXi_gEta hP hx⟩

lemma gXi'_gEta_of_ge (hP : 0 < P) {x : ℝ} (hx : 1 / 2 ≤ x) : gXi' P c₀ (gEta P c₀ x) = 1 / P := by
  have he := gEta_of_ge (P := P) (c₀ := c₀) hx
  have hge : c₀ - P / 2 ≤ gEta P c₀ x := by rw [he]; nlinarith
  exact gXi'_of_ge hge

lemma measurable_gXi (hP : 0 < P) : Measurable (gXi P c₀) :=
  (continuous_iff_continuousAt.mpr fun η => (hasDerivAt_gXi (c₀ := c₀) hP η).continuousAt).measurable

lemma measurable_gXi' : Measurable (gXi' P c₀) := by
  unfold gXi'
  exact Measurable.ite measurableSet_Ici measurable_const (by fun_prop)

lemma measurable_gEta : Measurable (gEta P c₀) := by
  unfold gEta
  exact Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop)

/-- **The change of variables** `∫_0^∞ g = ∫_ℝ ξ'·(g ∘ ξ)`. -/
theorem lintegral_gXi (hP : 0 < P) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi 0, g x = ∫⁻ η, ENNReal.ofReal (gXi' P c₀ η) * g (gXi P c₀ η) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) (f := gXi P c₀)
    (f' := gXi' P c₀) MeasurableSet.univ (fun η _ => (hasDerivAt_gXi hP η).hasDerivWithinAt)
    (gXi_injective hP).injOn g
  rw [gXi_image hP, Measure.restrict_univ] at h
  rw [h]
  congr 1; funext η
  rw [abs_of_pos (gXi'_pos hP η)]

/-- **Null sets pull back to null sets**. -/
theorem gXi_preimage_null (hP : 0 < P) {a : ℝ} {N : Set ℝ} (hN : (ouMeasure a) N = 0) :
    volume (gXi P c₀ ⁻¹' N) = 0 := by
  set N' := toMeasurable (ouMeasure a) N with hN'
  have hN'm : MeasurableSet N' := measurableSet_toMeasurable _ _
  have hN'0 : (ouMeasure a) N' = 0 := by rw [hN', measure_toMeasurable]; exact hN
  have hN0 : (volume.restrict (Ioi 0)) N' = 0 := ouMeasure_ac a hN'0
  refine measure_mono_null (preimage_mono (subset_toMeasurable (ouMeasure a) N)) ?_
  rw [← hN']
  set g : ℝ → ℝ≥0∞ := fun x => (ENNReal.ofReal (gXi' P c₀ (gEta P c₀ x)))⁻¹ * N'.indicator 1 x
    with hg
  have h := lintegral_gXi (c₀ := c₀) hP g
  have hae : g =ᵐ[volume.restrict (Ioi 0)] 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN0] with x hx
    simp [hg, Set.indicator_of_notMem hx]
  rw [lintegral_congr_ae hae] at h
  simp only [Pi.zero_apply, lintegral_zero] at h
  rw [← lintegral_indicator_one ((measurable_gXi hP) hN'm)]
  refine Eq.trans ?_ h.symm
  congr 1; funext η
  by_cases hη : gXi P c₀ η ∈ N'
  · have h1 : (gXi P c₀ ⁻¹' N').indicator (1 : ℝ → ℝ≥0∞) η = 1 :=
      Set.indicator_of_mem (show η ∈ gXi P c₀ ⁻¹' N' from hη) _
    simp only [h1, hg, Set.indicator_of_mem hη, Pi.one_apply, mul_one, gEta_gXi hP]
    rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (gXi'_pos hP η)).ne' ENNReal.ofReal_ne_top]
  · have h1 : (gXi P c₀ ⁻¹' N').indicator (1 : ℝ → ℝ≥0∞) η = 0 :=
      Set.indicator_of_notMem (show η ∉ gXi P c₀ ⁻¹' N' from hη) _
    simp [h1, hg, Set.indicator_of_notMem hη]

/-- A.e. equalities pull back along `ξ`. -/
lemma ae_comp_gXi (hP : 0 < P) {a : ℝ} {p : ℝ → Prop} (h : ∀ᵐ x ∂(ouMeasure a), p x) :
    ∀ᵐ η ∂(volume : Measure ℝ), p (gXi P c₀ η) := by
  rw [ae_iff] at h ⊢
  exact gXi_preimage_null hP h

end Glue

section Gauge

variable {P c₀ a : ℝ}

/-- The pointwise form of the unitary: `(Uf)(η) = (ξ'(η)m(ξ(η)))^{1/2}f(ξ(η))`. -/
noncomputable def uFun (P c₀ a : ℝ) (f : ℝ → ℂ) (η : ℝ) : ℂ :=
  (Real.sqrt (gXi' P c₀ η * ouW a (gXi P c₀ η)) : ℂ) * f (gXi P c₀ η)

/-- The pointwise form of its inverse: `x ↦ (ξ'(η(x))m(x))^{-1/2}h(η(x))`. -/
noncomputable def vFun (P c₀ a : ℝ) (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((Real.sqrt (gXi' P c₀ (gEta P c₀ x) * ouW a x))⁻¹ : ℂ) * h (gEta P c₀ x)

lemma lintegral_ouMeasure_eq (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂(ouMeasure a) = ∫⁻ x in Ioi 0, ENNReal.ofReal (ouW a x) * f x := by
  unfold ouMeasure
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_ouDensity a)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  rfl

/-- Null sets of Lebesgue measure pull back along `η(x)` to null sets of `m dx`. -/
theorem gEta_preimage_null (hP : 0 < P) {N : Set ℝ} (hN : (volume : Measure ℝ) N = 0) :
    (ouMeasure a) (gEta P c₀ ⁻¹' N) = 0 := by
  set N' := toMeasurable volume N with hN'
  have hN'm : MeasurableSet N' := measurableSet_toMeasurable _ _
  have hN'0 : (volume : Measure ℝ) N' = 0 := by rw [hN', measure_toMeasurable]; exact hN
  refine measure_mono_null (preimage_mono (subset_toMeasurable volume N)) ?_
  rw [← hN']
  refine ouMeasure_ac' a ?_
  rw [Measure.restrict_apply ((measurable_gEta) hN'm), ← lintegral_indicator_one
    (((measurable_gEta) hN'm).inter measurableSet_Ioi)]
  have h1 : ∫⁻ x, (gEta P c₀ ⁻¹' N' ∩ Ioi 0).indicator 1 x =
      ∫⁻ x in Ioi 0, N'.indicator 1 (gEta P c₀ x) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    congr 1; funext x
    by_cases hx : x ∈ Ioi (0 : ℝ) <;> by_cases hy : gEta P c₀ x ∈ N' <;>
      simp [hx, hy]
  rw [h1, lintegral_gXi (c₀ := c₀) hP]
  have hae : (fun η => ENNReal.ofReal (gXi' P c₀ η) * N'.indicator 1 (gEta P c₀ (gXi P c₀ η))) =ᵐ[volume]
      0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN'0] with η hη
    simp [gEta_gXi hP, Set.indicator_of_notMem hη]
  rw [lintegral_congr_ae hae]
  simp

lemma ae_comp_gEta (hP : 0 < P) {p : ℝ → Prop} (h : ∀ᵐ η ∂(volume : Measure ℝ), p η) :
    ∀ᵐ x ∂(ouMeasure a), p (gEta P c₀ x) := by
  rw [ae_iff] at h ⊢
  exact gEta_preimage_null hP h

lemma enorm_sqrt_mul_sq {A : ℝ} (hA : 0 ≤ A) (w : ℂ) :
    ‖(Real.sqrt A : ℂ) * w‖ₑ ^ 2 = ENNReal.ofReal A * ‖w‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hA, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hA]

/-- **The norm identity** `∫|Uf|² = ∫|f|²m`. -/
theorem lintegral_uFun (hP : 0 < P) (f : ℝ → ℂ) :
    ∫⁻ η, ‖uFun P c₀ a f η‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂(ouMeasure a) := by
  rw [lintegral_ouMeasure_eq, lintegral_gXi (c₀ := c₀) hP]
  congr 1; funext η
  unfold uFun
  rw [enorm_sqrt_mul_sq (mul_nonneg (gXi'_pos hP η).le (ouW_pos a _).le),
    ENNReal.ofReal_mul (gXi'_pos hP η).le, mul_assoc]

/-- **The norm identity for the inverse** `∫|V h|²m = ∫|h|²`. -/
theorem lintegral_vFun (hP : 0 < P) (h : ℝ → ℂ) :
    ∫⁻ x, ‖vFun P c₀ a h x‖ₑ ^ 2 ∂(ouMeasure a) = ∫⁻ η, ‖h η‖ₑ ^ 2 := by
  rw [lintegral_ouMeasure_eq]
  have hcongr : ∀ x ∈ Ioi (0 : ℝ), ENNReal.ofReal (ouW a x) * ‖vFun P c₀ a h x‖ₑ ^ 2 =
      (ENNReal.ofReal (gXi' P c₀ (gEta P c₀ x)))⁻¹ * ‖h (gEta P c₀ x)‖ₑ ^ 2 := by
    intro x hx
    unfold vFun
    have hA : 0 < gXi' P c₀ (gEta P c₀ x) * ouW a x := mul_pos (gXi'_pos hP _) (ouW_pos a x)
    rw [← Complex.ofReal_inv, ← Real.sqrt_inv, enorm_sqrt_mul_sq (inv_nonneg.mpr hA.le),
      ← mul_assoc, ← ENNReal.ofReal_mul (ouW_pos a x).le, mul_inv,
      ← mul_assoc, mul_comm (ouW a x), mul_assoc, mul_inv_cancel₀ (ouW_pos a x).ne', mul_one,
      ENNReal.ofReal_inv_of_pos (gXi'_pos hP _)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_gXi (c₀ := c₀) hP]
  congr 1; funext η
  rw [gEta_gXi hP, ← mul_assoc, ENNReal.mul_inv_cancel
    (ENNReal.ofReal_pos.mpr (gXi'_pos hP η)).ne' ENNReal.ofReal_ne_top, one_mul]

lemma eLpNorm_two_eq_lintegral {μ : Measure ℝ} {f : ℝ → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat]
  congr 2; funext x
  exact ENNReal.rpow_two _

/-- `U` maps `L²(m)` into `L²(ℝ)`. -/
theorem memLp_uFun (hP : 0 < P) {f : ℝ → ℂ} (hf : MemLp f 2 (ouMeasure a)) :
    MemLp (uFun P c₀ a f) 2 volume := by
  obtain ⟨g, hgm, hfg⟩ := hf.aestronglyMeasurable
  have hae : uFun P c₀ a f =ᵐ[volume] uFun P c₀ a g := by
    filter_upwards [ae_comp_gXi (c₀ := c₀) hP hfg] with η hη
    simp only [uFun, hη]
  have hUm : AEStronglyMeasurable (uFun P c₀ a f) volume := by
    refine AEStronglyMeasurable.congr ?_ hae.symm
    refine (Measurable.aestronglyMeasurable ?_)
    have h1 : Measurable (fun η => Real.sqrt (gXi' P c₀ η * ouW a (gXi P c₀ η))) :=
      (measurable_gXi'.mul ((continuous_ouW a).measurable.comp (measurable_gXi hP))).sqrt
    have h2 : Measurable (fun η => ((Real.sqrt (gXi' P c₀ η * ouW a (gXi P c₀ η)) : ℂ))) :=
      Complex.measurable_ofReal.comp h1
    have h3 : Measurable (fun η => g (gXi P c₀ η)) := hgm.measurable.comp (measurable_gXi hP)
    exact h2.mul h3
  rw [memLp_iff, eLpNorm_two_eq_lintegral hUm, lintegral_uFun hP,
    ← eLpNorm_two_eq_lintegral hf.aestronglyMeasurable]
  exact hf

/-- `V` maps `L²(ℝ)` into `L²(m)`. -/
theorem memLp_vFun (hP : 0 < P) {h : ℝ → ℂ} (hh : MemLp h 2 volume) :
    MemLp (vFun P c₀ a h) 2 (ouMeasure a) := by
  obtain ⟨g, hgm, hhg⟩ := hh.aestronglyMeasurable
  have hae : vFun P c₀ a h =ᵐ[ouMeasure a] vFun P c₀ a g := by
    filter_upwards [ae_comp_gEta (a := a) (c₀ := c₀) hP hhg] with x hx
    simp only [vFun, hx]
  have hVm : AEStronglyMeasurable (vFun P c₀ a h) (ouMeasure a) := by
    refine AEStronglyMeasurable.congr ?_ hae.symm
    refine (Measurable.aestronglyMeasurable ?_)
    have h1 : Measurable (fun x => Real.sqrt (gXi' P c₀ (gEta P c₀ x) * ouW a x)) :=
      ((measurable_gXi'.comp measurable_gEta).mul (continuous_ouW a).measurable).sqrt
    have h2 : Measurable (fun x => ((Real.sqrt (gXi' P c₀ (gEta P c₀ x) * ouW a x) : ℂ))⁻¹) :=
      (Complex.measurable_ofReal.comp h1).inv
    have h3 : Measurable (fun x => g (gEta P c₀ x)) := hgm.measurable.comp measurable_gEta
    exact h2.mul h3
  rw [memLp_iff, eLpNorm_two_eq_lintegral hVm, lintegral_vFun hP,
    ← eLpNorm_two_eq_lintegral hh.aestronglyMeasurable]
  exact hh

/-- `UV = id`. -/
lemma uFun_vFun (hP : 0 < P) (h : ℝ → ℂ) (η : ℝ) : uFun P c₀ a (vFun P c₀ a h) η = h η := by
  unfold uFun vFun
  rw [gEta_gXi hP, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (mul_pos (gXi'_pos hP η) (ouW_pos a _))).ne']
  simp

/-- The linear isometry `U : L²(m) → L²(ℝ)`. -/
noncomputable def gaugeL (hP : 0 < P) : Lp ℂ 2 (ouMeasure a) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := (memLp_uFun (c₀ := c₀) hP (Lp.memLp f)).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards [ae_comp_gXi (c₀ := c₀) hP (Lp.coeFn_add f g)] with η hη
    simp only [uFun, hη, Pi.add_apply]
    ring
  map_smul' c f := by
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards [ae_comp_gXi (c₀ := c₀) hP (Lp.coeFn_smul c f)] with η hη
    simp only [uFun, hη, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  norm_map' f := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_toLp, Lp.norm_def,
      eLpNorm_two_eq_lintegral (memLp_uFun (c₀ := c₀) hP (Lp.memLp f)).aestronglyMeasurable,
      eLpNorm_two_eq_lintegral (Lp.memLp f).aestronglyMeasurable, lintegral_uFun hP]

lemma gaugeL_ae (hP : 0 < P) (f : Lp ℂ 2 (ouMeasure a)) :
    ((gaugeL (c₀ := c₀) hP f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] uFun P c₀ a f :=
  MemLp.coeFn_toLp (memLp_uFun (c₀ := c₀) hP (Lp.memLp f))

lemma gaugeL_surjective (hP : 0 < P) : Function.Surjective (gaugeL (a := a) (c₀ := c₀) hP) := by
  intro h
  refine ⟨(memLp_vFun (a := a) (c₀ := c₀) hP (Lp.memLp h)).toLp _, ?_⟩
  apply Lp.ext
  filter_upwards [gaugeL_ae (c₀ := c₀) hP ((memLp_vFun (a := a) (c₀ := c₀) hP (Lp.memLp h)).toLp _),
    ae_comp_gXi (c₀ := c₀) hP (MemLp.coeFn_toLp (memLp_vFun (a := a) (c₀ := c₀) hP (Lp.memLp h)))]
    with η h1 h2
  rw [h1]
  unfold uFun at *
  rw [h2]
  exact uFun_vFun hP _ η

/-- **The unitary inner scaling** `U : L²((0, ∞), m) ≃ L²(ℝ)`. -/
noncomputable def gaugeU (hP : 0 < P) : Lp ℂ 2 (ouMeasure a) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearIsometryEquiv.ofSurjective (gaugeL (c₀ := c₀) hP) (gaugeL_surjective hP)

lemma gaugeU_ae (hP : 0 < P) (f : Lp ℂ 2 (ouMeasure a)) :
    ((gaugeU (c₀ := c₀) hP f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] uFun P c₀ a f :=
  gaugeL_ae hP f

/-- **The inverse in coordinates**: `U⁻¹h = (ξ'(η(x))m(x))^{-1/2}h(η(x))`. -/
lemma gaugeU_symm_ae (hP : 0 < P) (h : Lp ℂ 2 (volume : Measure ℝ)) :
    (((gaugeU (a := a) (c₀ := c₀) hP).symm h : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a]
      vFun P c₀ a h := by
  set f := (gaugeU (a := a) (c₀ := c₀) hP).symm h with hf
  have hUf : gaugeU (c₀ := c₀) hP f = h := LinearIsometryEquiv.apply_symm_apply _ h
  -- `uFun f = h` a.e., hence `f = vFun h` a.e. after composing with `η(x)`
  have h1 : uFun P c₀ a f =ᵐ[volume] (h : ℝ → ℂ) := by
    have := gaugeU_ae (c₀ := c₀) hP f
    rw [hUf] at this
    exact this.symm
  filter_upwards [ae_comp_gEta (a := a) (c₀ := c₀) hP h1, ae_restrict_mem measurableSet_Ioi |>
    (ouMeasure_ac' a).ae_le] with x hx hx0
  unfold uFun at hx
  rw [gXi_gEta hP hx0] at hx
  unfold vFun
  rw [← hx, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (mul_pos (gXi'_pos hP _) (ouW_pos a _))).ne']
  simp

/-- **The affine region**: for `x ≥ 1/2`, `U⁻¹h(x) = √P e^{ax²/4} h(c₀ + P(x - 1))`. -/
lemma vFun_of_ge (hP : 0 < P) (h : ℝ → ℂ) {x : ℝ} (hx : 1 / 2 ≤ x) :
    vFun P c₀ a h x = ((Real.sqrt P * Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) * h (c₀ + P * (x - 1)) := by
  unfold vFun
  rw [gXi'_gEta_of_ge hP hx, gEta_of_ge hx]
  congr 1
  rw [← Complex.ofReal_inv]
  congr 1
  have hm : ouW a x = Real.exp (-(a * x ^ 2 / 4)) ^ 2 := by
    unfold ouW; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hm, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le, one_div,
    Real.sqrt_inv, mul_inv, inv_inv, ← Real.exp_neg, neg_neg]

/-- Below the junction the inverse vanishes on functions vanishing below `c₀ - P/2`. -/
lemma vFun_of_lt (hP : 0 < P) {h : ℝ → ℂ} (hvan : ∀ η, η ≤ c₀ - P / 2 → h η = 0) {x : ℝ}
    (hx0 : 0 < x) (hx : x < 1 / 2) : vFun P c₀ a h x = 0 := by
  unfold vFun
  have hlog : Real.log (2 * x) < 0 := Real.log_neg (by positivity) (by linarith)
  rw [hvan _ (by rw [gEta_of_lt hx]; nlinarith), mul_zero]

/-- **The inverse on sources vanishing below the junction**: a continuous representative. -/
theorem gaugeU_symm_ae_aff (hP : 0 < P) (h : Lp ℂ 2 (volume : Measure ℝ)) {hc : ℝ → ℂ}
    (hhc : (h : ℝ → ℂ) =ᵐ[volume] hc) (hvan : ∀ η, η ≤ c₀ - P / 2 → hc η = 0) :
    (((gaugeU (a := a) (c₀ := c₀) hP).symm h : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((Real.sqrt P * Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) * hc (c₀ + P * (x - 1)) := by
  have hpos : ∀ᵐ x ∂(ouMeasure a), 0 < x :=
    (ouMeasure_ac' a).ae_le (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [gaugeU_symm_ae hP h, ae_comp_gEta (a := a) (c₀ := c₀) hP hhc, hpos]
    with x h1 h2 hx0
  rw [h1]
  have hv : vFun P c₀ a h x = vFun P c₀ a hc x := by
    unfold vFun; rw [h2]
  rw [hv]
  rcases le_or_gt (1 / 2) x with hx | hx
  · exact vFun_of_ge hP hc hx
  · rw [vFun_of_lt hP hvan hx0 hx, hvan _ (by nlinarith), mul_zero]

end Gauge

end ThermoBlowup
