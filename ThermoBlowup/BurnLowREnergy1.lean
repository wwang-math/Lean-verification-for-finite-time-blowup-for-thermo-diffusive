/-
Copyright (c) 2026. All rights reserved.

# Task Q2 (round 9), part 1: Point-source column energy (E1) and Hilbert–Schmidt / Dirichlet
column-integral identities (E2) for Lemma `burnlowv4:scalar`, equation `burnlowv4:renergy`

* **Delta approximation (`deltaFn`, `deltaLp`)**: supported on `Ioc y (y + 1/(k + 1))` with
  `d_k(x) = (k + 1) e^{ax²/4}` so `⟨v, d_k⟩ = (k + 1) ∫_y^{y + 1/(k+1)} conj(conjRep v x) dx`.
* **E1 (`column_delta_tendsto`, `point_source_energy`)**: for any resolvent `Φ` of `commonLin` at
  `z ∈ nonEig` and column representer `j_y ∈ formDomain ha` with `conjRep (Φ_z* g) y = ⟨j_y, g⟩`:
  - `u_k = Φ_z d_k → j_y` strongly in `𝓗 = Lp ℂ 2 (ouMeasure a)` (via Hölder-1/2 regularity of
    `conjRep (Φ_z* g)` from the adjoint energy bound);
  - `formNormSq ha u_k` is uniformly bounded in `k` (from `fuel_energy_le` and
    `conjRep_pow_four_le_form`);
  - `conjRep ha u_k y → conjRep ha j_y y` and `⟨u_k, d_k⟩ → conj (conjRep ha j_y y)`;
  - passing to the limit in `fuel_energy_le` gives the point-source energy inequality:
    `ν * formNormSq ha j_y + ‖SE j_y‖² ≤ (conjRep ha j_y y).re + (|z.re| + (1 - ν)a/2 + μ) ‖j_y‖²`.
* **E2 (`tsum_formNormSq_eq_lintegral_columns`, `hs_SE_eq_lintegral_columns`,
  `hs_base_eq_lintegral_columns`)**: exact `ℝ≥0∞` identities expressing `∑' n, formNormSq (Φ_z Sr e_n)`,
  `∑' n, ‖SE Φ_z Sr e_n‖²`, and `∑' n, ‖Φ_z Sr e_n‖²` as integrals of column energies against `r(y)`.
-/
import ThermoBlowup.BurnLowEnergy
import ThermoBlowup.HSPieces

open MeasureTheory Set Filter Topology Complex Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.BurnLowREnergy

section DeltaApprox

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The `k`-th delta approximant at `y ≥ 0`: `(k + 1) e^{ax²/4}` on `Ioc y (y + 1/(k + 1))`. -/
noncomputable def deltaFn (a y : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  (Ioc y (y + 1 / ((k : ℝ) + 1))).indicator
    (fun t => ((((k : ℝ) + 1) * Real.exp (a * t ^ 2 / 4) : ℝ) : ℂ)) x

lemma measurable_deltaFn (a y : ℝ) (k : ℕ) : Measurable (deltaFn a y k) := by
  unfold deltaFn
  refine Measurable.indicator ?_ measurableSet_Ioc
  exact Complex.measurable_ofReal.comp
    (measurable_const.mul (Real.continuous_exp.measurable.comp (by fun_prop)))

lemma deltaFn_memLp (_ha : 0 < a) {y : ℝ} (_hy : 0 ≤ y) (k : ℕ) :
    MemLp (deltaFn a y k) 2 (ouMeasure a) := by
  have hm : AEStronglyMeasurable (deltaFn a y k) (ouMeasure a) :=
    (measurable_deltaFn a y k).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  unfold ouMeasure
  rw [integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hS : IntegrableOn (fun _ : ℝ => ((k : ℝ) + 1) ^ 2) (Ioc y (y + 1 / ((k : ℝ) + 1))) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have hind : IntegrableOn
      ((Ioc y (y + 1 / ((k : ℝ) + 1))).indicator (fun _ : ℝ => ((k : ℝ) + 1) ^ 2)) (Ioi 0) :=
    (hS.integrable_indicator measurableSet_Ioc).integrableOn
  refine hind.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [ENNReal.toReal_ofReal (ouW_pos a x).le]
  by_cases hx : x ∈ Ioc y (y + 1 / ((k : ℝ) + 1))
  · simp only [deltaFn, indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) * Real.exp (a * x ^ 2 / 4)),
      mul_pow, ← Real.exp_nat_mul, ouW]
    push_cast
    have h1 : Real.exp (-(a * x ^ 2 / 2)) * Real.exp (2 * (a * x ^ 2 / 4)) = 1 := by
      rw [← Real.exp_add, show -(a * x ^ 2 / 2) + 2 * (a * x ^ 2 / 4) = 0 by ring, Real.exp_zero]
    linear_combination -(((k : ℝ) + 1) ^ 2) * h1
  · simp only [deltaFn, indicator_of_notMem hx, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul]

/-- The `L²(ouMeasure a)` element of the `k`-th delta approximant at `y ≥ 0`. -/
noncomputable def deltaLp (ha : 0 < a) {y : ℝ} (hy : 0 ≤ y) (k : ℕ) : 𝓗 :=
  (deltaFn_memLp ha hy k).toLp (deltaFn a y k)

lemma deltaLp_ae (ha : 0 < a) {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    (deltaLp ha hy k : ℝ → ℂ) =ᵐ[ouMeasure a] deltaFn a y k :=
  (deltaFn_memLp ha hy k).coeFn_toLp

/-- For every `v ∈ formDomain ha`,
`⟨v, deltaLp y k⟩ = (k + 1) ∫_{y}^{y + 1/(k+1)} conj(conjRep ha v x) dx`. -/
lemma inner_deltaLp_eq (ha : 0 < a) {y : ℝ} (hy : 0 ≤ y) (k : ℕ) {v : 𝓗}
    (hv : v ∈ formDomain ha) :
    inner ℂ v (deltaLp ha hy k) =
      (((k : ℝ) + 1 : ℝ) : ℂ) *
        ∫ x in Ioc y (y + 1 / ((k : ℝ) + 1)), conj (conjRep ha v x) := by
  rw [inner_eq_integral_conjRep ha hv]
  have hae : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      conj (conjRep ha v x) * ((Real.exp (-(a * x ^ 2) / 4) : ℂ) * (deltaLp ha hy k : ℝ → ℂ) x) =
        (Ioc y (y + 1 / ((k : ℝ) + 1))).indicator
          (fun x => (((k : ℝ) + 1 : ℝ) : ℂ) * conj (conjRep ha v x)) x := by
    filter_upwards [ae_restrict_of_ae_ouMeasure (a := a) (deltaLp_ae ha hy k)] with x hx
    rw [hx]
    by_cases hxm : x ∈ Ioc y (y + 1 / ((k : ℝ) + 1))
    · simp only [deltaFn, indicator_of_mem hxm]
      have he : Real.exp (-(a * x ^ 2) / 4) * Real.exp (a * x ^ 2 / 4) = 1 := by
        rw [← Real.exp_add, show -(a * x ^ 2) / 4 + a * x ^ 2 / 4 = 0 by ring, Real.exp_zero]
      have hre : conj (conjRep ha v x) *
          ((Real.exp (-(a * x ^ 2) / 4) : ℂ) *
            (((((k : ℝ) + 1) * Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ))) =
          (((k : ℝ) + 1 : ℝ) : ℂ) * conj (conjRep ha v x) *
            ((Real.exp (-(a * x ^ 2) / 4) * Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hre, he, Complex.ofReal_one, mul_one]
    · simp only [deltaFn, indicator_of_notMem hxm, mul_zero]
  rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioc]
  have hsub : Ioi (0 : ℝ) ∩ Ioc y (y + 1 / ((k : ℝ) + 1)) = Ioc y (y + 1 / ((k : ℝ) + 1)) := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_le_of_lt hy h.1, h⟩⟩
  rw [hsub, integral_const_mul]

/-- The conjugate form:
`⟨deltaLp y k, v⟩ = (k + 1) ∫_{y}^{y + 1/(k+1)} conjRep ha v x dx`. -/
lemma inner_deltaLp_left_eq (ha : 0 < a) {y : ℝ} (hy : 0 ≤ y) (k : ℕ) {v : 𝓗}
    (hv : v ∈ formDomain ha) :
    inner ℂ (deltaLp ha hy k) v =
      (((k : ℝ) + 1 : ℝ) : ℂ) *
        ∫ x in Ioc y (y + 1 / ((k : ℝ) + 1)), conjRep ha v x := by
  rw [← inner_conj_symm, inner_deltaLp_eq ha hy k hv, map_mul, Complex.conj_ofReal,
    ← integral_conj]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact Complex.conj_conj _

end DeltaApprox

/-! ### Hölder-1/2 regularity of `conjRep` on `ouDomain ha` -/

section HolderRegularity

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- For `u ∈ ouDomain ha` and `0 ≤ y ≤ x`,
`‖ouRep ha u x - ouRep ha u y‖ ≤ √(x - y) * e^{ax²/4} * √(formNormSq ha u)`. -/
lemma norm_ouRep_sub_le (ha : 0 < a) (u : ouDomain ha) {y x : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    ‖ouRep ha (u : 𝓗) x - ouRep ha (u : 𝓗) y‖ ≤
      Real.sqrt (x - y) * Real.exp (a * x ^ 2 / 4) * Real.sqrt (formNormSq ha (u : 𝓗)) := by
  obtain ⟨hDc, -, hderiv, -⟩ := ouRep_domain ha u
  have hrep := (ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).1
  have hftc : ∫ t in y..x, ouRepD ha u t = ouRep ha (u : 𝓗) x - ouRep ha (u : 𝓗) y := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hyx
      (hrep.mono fun t (ht : t ∈ Icc y x) => hy.trans ht.1)
      (fun t ht => hderiv t (lt_of_le_of_lt hy ht.1))
      ((hDc.mono fun t (ht : t ∈ Icc y x) => hy.trans ht.1).intervalIntegrable_of_Icc hyx)
  rw [← hftc, intervalIntegral.integral_of_le hyx]
  have hDint : IntegrableOn (fun t => ‖ouRepD ha u t‖ ^ 2) (Ioc y x) :=
    ((hDc.norm.pow 2).mono fun t (ht : t ∈ Icc y x) => hy.trans ht.1).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have h1int : IntegrableOn (fun _ : ℝ => (1 : ℝ) ^ 2) (Ioc y x) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have hcs := AgmonScalar.integral_mul_le_sqrt
    (μ := volume.restrict (Ioc y x))
    (u := fun _ => (1 : ℝ)) (v := fun t => ‖ouRepD ha u t‖)
    (fun _ => zero_le_one) (fun _ => norm_nonneg _)
    aestronglyMeasurable_const
    (((hDc.norm).mono fun t (ht : t ∈ Ioc y x) => hy.trans ht.1.le).aestronglyMeasurable
      measurableSet_Ioc)
    h1int hDint
  have h1val : ∫ _ in Ioc y x, (1 : ℝ) ^ 2 = x - y := by
    simp [Real.volume_real_Ioc_of_le hyx]
  have hL2 := ouRepD_L2 ha u
  have hDsq : IntegrableOn (fun t => ouW a t * ‖ouRepD ha u t‖ ^ 2) (Ioi 0) := by
    have hsq := (memLp_two_iff_integrable_sq_norm hL2.1.aestronglyMeasurable).mp hL2.1
    unfold ouMeasure at hsq
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hsq
    refine IntegrableOn.congr_fun hsq (fun t _ => ?_) measurableSet_Ioi
    simp only [ENNReal.toReal_ofReal (ouW_pos a t).le]
    ring
  have hDval : ∫ t in Ioi 0, ouW a t * ‖ouRepD ha u t‖ ^ 2 = formNormSq ha (u : 𝓗) := by
    rw [← hL2.2, integral_ouMeasure]
    simp only [smul_eq_mul]
  have hDbd : ∫ t in Ioc y x, ‖ouRepD ha u t‖ ^ 2 ≤
      Real.exp (a * x ^ 2 / 2) * formNormSq ha (u : 𝓗) := by
    have hsub : Ioc y x ⊆ Ioi 0 := fun t ht => lt_of_le_of_lt hy ht.1
    have hpt : ∀ t ∈ Ioc y x, ‖ouRepD ha u t‖ ^ 2 ≤
        Real.exp (a * x ^ 2 / 2) * (ouW a t * ‖ouRepD ha u t‖ ^ 2) := by
      intro t ht
      have ht0 : 0 ≤ t := hy.trans ht.1.le
      have htsq : t ^ 2 ≤ x ^ 2 := by nlinarith [ht.2]
      have h1 : 1 ≤ Real.exp (a * x ^ 2 / 2) * ouW a t := by
        unfold ouW
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      calc ‖ouRepD ha u t‖ ^ 2 = 1 * ‖ouRepD ha u t‖ ^ 2 := (one_mul _).symm
        _ ≤ (Real.exp (a * x ^ 2 / 2) * ouW a t) * ‖ouRepD ha u t‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = Real.exp (a * x ^ 2 / 2) * (ouW a t * ‖ouRepD ha u t‖ ^ 2) := by ring
    calc ∫ t in Ioc y x, ‖ouRepD ha u t‖ ^ 2
        ≤ ∫ t in Ioc y x, Real.exp (a * x ^ 2 / 2) * (ouW a t * ‖ouRepD ha u t‖ ^ 2) :=
          setIntegral_mono_on hDint ((hDsq.mono_set hsub).const_mul _) measurableSet_Ioc hpt
      _ = Real.exp (a * x ^ 2 / 2) * ∫ t in Ioc y x, ouW a t * ‖ouRepD ha u t‖ ^ 2 :=
          integral_const_mul _ _
      _ ≤ Real.exp (a * x ^ 2 / 2) * ∫ t in Ioi 0, ouW a t * ‖ouRepD ha u t‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hDsq
              (ae_of_all _ fun t => mul_nonneg (ouW_pos a t).le (sq_nonneg _))
              (Eventually.of_forall hsub))
            (Real.exp_pos _).le
      _ = Real.exp (a * x ^ 2 / 2) * formNormSq ha (u : 𝓗) := by rw [hDval]
  have hsqrt : Real.sqrt (Real.exp (a * x ^ 2 / 2) * formNormSq ha (u : 𝓗)) =
      Real.exp (a * x ^ 2 / 4) * Real.sqrt (formNormSq ha (u : 𝓗)) := by
    rw [Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half]
    congr 2; ring
  calc ‖∫ t in Ioc y x, ouRepD ha u t‖
      ≤ ∫ t in Ioc y x, ‖ouRepD ha u t‖ := norm_integral_le_integral_norm _
    _ = ∫ t in Ioc y x, (1 : ℝ) * ‖ouRepD ha u t‖ := by simp only [one_mul]
    _ ≤ Real.sqrt (∫ _ in Ioc y x, (1 : ℝ) ^ 2) * Real.sqrt (∫ t in Ioc y x, ‖ouRepD ha u t‖ ^ 2) :=
        hcs
    _ ≤ Real.sqrt (x - y) * Real.sqrt (Real.exp (a * x ^ 2 / 2) * formNormSq ha (u : 𝓗)) := by
        rw [h1val]; gcongr
    _ = Real.sqrt (x - y) * Real.exp (a * x ^ 2 / 4) * Real.sqrt (formNormSq ha (u : 𝓗)) := by
        rw [hsqrt]; ring

/-- On `[y, y + 1]` (`y ≥ 0`), `|e^{-ax²/4} - e^{-ay²/4}| ≤ (a (y + 1) / 2) (x - y)`. -/
lemma abs_exp_sub_le (ha : 0 < a) {y x : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ y + 1) :
    |Real.exp (-(a * x ^ 2) / 4) - Real.exp (-(a * y ^ 2) / 4)| ≤
      a * (y + 1) / 2 * (x - y) := by
  have hdiff : ∀ t ∈ Icc y x, HasDerivAt (fun s => Real.exp (-(a * s ^ 2) / 4))
      (-(a * t / 2) * Real.exp (-(a * t ^ 2) / 4)) t := by
    intro t _
    have h1 : HasDerivAt (fun s => -(a * s ^ 2) / 4) (-(a * t / 2)) t := by
      have := ((hasDerivAt_pow 2 t).const_mul a).neg.div_const 4
      refine this.congr_deriv ?_; ring
    exact h1.exp.congr_deriv (by ring)
  have hcont : ContinuousOn (fun t => -(a * t / 2) * Real.exp (-(a * t ^ 2) / 4)) (Icc y x) := by
    fun_prop
  have hftc : ∫ t in y..x, -(a * t / 2) * Real.exp (-(a * t ^ 2) / 4) =
      Real.exp (-(a * x ^ 2) / 4) - Real.exp (-(a * y ^ 2) / 4) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hyx
      (by fun_prop) (fun t ht => hdiff t ⟨ht.1.le, ht.2.le⟩)
      (hcont.intervalIntegrable_of_Icc hyx)
  rw [← hftc, intervalIntegral.integral_of_le hyx, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ t ∈ Ioc y x, ‖-(a * t / 2) * Real.exp (-(a * t ^ 2) / 4)‖ ≤ a * (y + 1) / 2 := by
    intro t ht
    have ht0 : 0 ≤ t := hy.trans ht.1.le
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity),
      abs_of_pos (Real.exp_pos _)]
    have he1 : Real.exp (-(a * t ^ 2) / 4) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
    have ht1 : a * t / 2 ≤ a * (y + 1) / 2 := by nlinarith [ht.2]
    have hnn : 0 ≤ a * t / 2 := by positivity
    nlinarith [Real.exp_pos (-(a * t ^ 2) / 4)]
  have hi : IntegrableOn (fun t => ‖-(a * t / 2) * Real.exp (-(a * t ^ 2) / 4)‖) (Ioc y x) :=
    (hcont.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hle := setIntegral_mono_on hi (integrableOn_const (by simp [Real.volume_Ioc]))
    measurableSet_Ioc hpt
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hyx, smul_eq_mul] at hle
  linarith

/-- Hölder-1/2 bound for `conjRep ha u` on `[y, y + 1]` (`y ≥ 0`, `u ∈ ouDomain ha`):
`‖conjRep ha u x - conjRep ha u y‖ ≤ M(a, y) * √(x - y) * (‖u‖ + √(formNormSq ha u))`. -/
lemma norm_conjRep_sub_le (ha : 0 < a) (u : ouDomain ha) {y x : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x)
    (hx1 : x ≤ y + 1) :
    ‖conjRep ha (u : 𝓗) x - conjRep ha (u : 𝓗) y‖ ≤
      (Real.exp (a * (y + 1) ^ 2 / 4) * (1 + a * (y + 1) * (1 + Real.sqrt (a / 2)))) *
        Real.sqrt (x - y) * (‖(u : 𝓗)‖ + Real.sqrt (formNormSq ha (u : 𝓗))) := by
  have hform := mem_formDomain_of_ouDomain ha u
  have hsplit : conjRep ha (u : 𝓗) x - conjRep ha (u : 𝓗) y =
      (Real.exp (-(a * x ^ 2) / 4) : ℂ) * (ouRep ha (u : 𝓗) x - ouRep ha (u : 𝓗) y) +
      ((Real.exp (-(a * x ^ 2) / 4) - Real.exp (-(a * y ^ 2) / 4) : ℝ) : ℂ) *
        ouRep ha (u : 𝓗) y := by
    unfold conjRep; push_cast; ring
  rw [hsplit]
  have hT1 : ‖(Real.exp (-(a * x ^ 2) / 4) : ℂ) * (ouRep ha (u : 𝓗) x - ouRep ha (u : 𝓗) y)‖ ≤
      Real.exp (a * (y + 1) ^ 2 / 4) * Real.sqrt (x - y) *
        Real.sqrt (formNormSq ha (u : 𝓗)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have he1 : Real.exp (-(a * x ^ 2) / 4) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
    have hsub := norm_ouRep_sub_le ha u hy hyx
    have hex : Real.exp (a * x ^ 2 / 4) ≤ Real.exp (a * (y + 1) ^ 2 / 4) := by
      apply Real.exp_le_exp.mpr
      have : x ^ 2 ≤ (y + 1) ^ 2 := by nlinarith
      nlinarith
    calc Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (u : 𝓗) x - ouRep ha (u : 𝓗) y‖
        ≤ 1 * (Real.sqrt (x - y) * Real.exp (a * x ^ 2 / 4) *
            Real.sqrt (formNormSq ha (u : 𝓗))) :=
          mul_le_mul he1 hsub (norm_nonneg _) zero_le_one
      _ = Real.exp (a * x ^ 2 / 4) * Real.sqrt (x - y) *
            Real.sqrt (formNormSq ha (u : 𝓗)) := by ring
      _ ≤ Real.exp (a * (y + 1) ^ 2 / 4) * Real.sqrt (x - y) *
            Real.sqrt (formNormSq ha (u : 𝓗)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hex (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hcy : ‖conjRep ha (u : 𝓗) y‖ ≤
      2 * (‖(u : 𝓗)‖ + Real.sqrt (formNormSq ha (u : 𝓗)) + Real.sqrt (a / 2) * ‖(u : 𝓗)‖) := by
    have h4 := conjRep_pow_four_le_form ha hform hy
    set N := ‖(u : 𝓗)‖
    set D := Real.sqrt (formNormSq ha (u : 𝓗))
    set S := N + D + Real.sqrt (a / 2) * N
    have hN0 : 0 ≤ N := norm_nonneg _
    have hD0 : 0 ≤ D := Real.sqrt_nonneg _
    have hDsq : D ^ 2 = formNormSq ha (u : 𝓗) :=
      Real.sq_sqrt (formNormSq_nonneg' ha (u : 𝓗))
    have hS0 : 0 ≤ S := by positivity
    have h1 : N ≤ S := by simp only [S]; linarith [mul_nonneg (Real.sqrt_nonneg (a / 2)) hN0]
    have h2 : formNormSq ha (u : 𝓗) + a / 2 * N ^ 2 ≤ S ^ 2 := by
      rw [← hDsq]
      have ha2 : (Real.sqrt (a / 2) * N) ^ 2 = a / 2 * N ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [← ha2]
      simp only [S]
      nlinarith [mul_nonneg (Real.sqrt_nonneg (a / 2)) hN0]
    have h4' : ‖conjRep ha (u : 𝓗) y‖ ^ 4 ≤ (2 * S) ^ 4 := by
      have hnn : 0 ≤ formNormSq ha (u : 𝓗) + a / 2 * N ^ 2 :=
        add_nonneg (formNormSq_nonneg' ha _) (by positivity)
      have : 4 * N ^ 2 * (formNormSq ha (u : 𝓗) + a / 2 * N ^ 2) ≤ 4 * S ^ 2 * S ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN0 h1 2) (by norm_num))
          h2 hnn (by positivity)
      calc ‖conjRep ha (u : 𝓗) y‖ ^ 4 ≤ 4 * N ^ 2 * (formNormSq ha (u : 𝓗) + a / 2 * N ^ 2) := h4
        _ ≤ 4 * S ^ 2 * S ^ 2 := this
        _ ≤ 16 * S ^ 4 := by nlinarith [sq_nonneg (S ^ 2)]
        _ = (2 * S) ^ 4 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4'
  have houy : ‖ouRep ha (u : 𝓗) y‖ = Real.exp (a * y ^ 2 / 4) * ‖conjRep ha (u : 𝓗) y‖ := by
    unfold conjRep
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← mul_assoc,
      ← Real.exp_add, show a * y ^ 2 / 4 + -(a * y ^ 2) / 4 = 0 by ring, Real.exp_zero, one_mul]
  have hxy : x - y ≤ Real.sqrt (x - y) := by
    have h0 : 0 ≤ x - y := by linarith
    have h1 : x - y ≤ 1 := by linarith
    calc x - y = Real.sqrt ((x - y) ^ 2) := (Real.sqrt_sq h0).symm
      _ ≤ Real.sqrt (x - y) := Real.sqrt_le_sqrt (by nlinarith)
  have hT2 : ‖((Real.exp (-(a * x ^ 2) / 4) - Real.exp (-(a * y ^ 2) / 4) : ℝ) : ℂ) *
        ouRep ha (u : 𝓗) y‖ ≤
      Real.exp (a * (y + 1) ^ 2 / 4) * (a * (y + 1) * (1 + Real.sqrt (a / 2))) *
        Real.sqrt (x - y) * (‖(u : 𝓗)‖ + Real.sqrt (formNormSq ha (u : 𝓗))) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, houy]
    have hdif := abs_exp_sub_le ha hy hyx hx1
    have hey : Real.exp (a * y ^ 2 / 4) ≤ Real.exp (a * (y + 1) ^ 2 / 4) := by
      apply Real.exp_le_exp.mpr
      have : y ^ 2 ≤ (y + 1) ^ 2 := by nlinarith
      nlinarith
    have hcy' : ‖conjRep ha (u : 𝓗) y‖ ≤
        2 * (1 + Real.sqrt (a / 2)) * (‖(u : 𝓗)‖ + Real.sqrt (formNormSq ha (u : 𝓗))) := by
      have : 0 ≤ Real.sqrt (a / 2) := Real.sqrt_nonneg _
      have : 0 ≤ Real.sqrt (formNormSq ha (u : 𝓗)) := Real.sqrt_nonneg _
      nlinarith
    calc |Real.exp (-(a * x ^ 2) / 4) - Real.exp (-(a * y ^ 2) / 4)| *
          (Real.exp (a * y ^ 2 / 4) * ‖conjRep ha (u : 𝓗) y‖)
        ≤ (a * (y + 1) / 2 * Real.sqrt (x - y)) *
            (Real.exp (a * (y + 1) ^ 2 / 4) *
              (2 * (1 + Real.sqrt (a / 2)) * (‖(u : 𝓗)‖ + Real.sqrt (formNormSq ha (u : 𝓗))))) := by
          apply mul_le_mul (hdif.trans (mul_le_mul_of_nonneg_left hxy (by positivity)))
            (mul_le_mul hey hcy' (norm_nonneg _) (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ = Real.exp (a * (y + 1) ^ 2 / 4) * (a * (y + 1) * (1 + Real.sqrt (a / 2))) *
            Real.sqrt (x - y) * (‖(u : 𝓗)‖ + Real.sqrt (formNormSq ha (u : 𝓗))) := by ring
  refine (norm_add_le _ _).trans ?_
  have h1 : Real.exp (a * (y + 1) ^ 2 / 4) * Real.sqrt (x - y) *
      Real.sqrt (formNormSq ha (u : 𝓗)) ≤
      Real.exp (a * (y + 1) ^ 2 / 4) * Real.sqrt (x - y) *
        (‖(u : 𝓗)‖ + Real.sqrt (formNormSq ha (u : 𝓗))) := by
    have : 0 ≤ Real.exp (a * (y + 1) ^ 2 / 4) * Real.sqrt (x - y) := by positivity
    nlinarith [norm_nonneg (u : 𝓗)]
  linarith

end HolderRegularity

/-! ### Step E1: Point-source column energy via delta approximation -/

section PointSourceEnergy

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Adjoint of a resolvent maps into `ouDomain ha` with controlled form energy. -/
lemma adjoint_resolvent_form_bound (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Pr : CoupledProfile) {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm) (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm)) :
    ∀ g : 𝓗, ContinuousLinearMap.adjoint (Φ z) g ∈ ouDomain ha ∧
      formNormSq ha (ContinuousLinearMap.adjoint (Φ z) g) ≤
        2 * (‖Φ z‖ + (|z.re| + (1 - ν) * a / 2 + |Pr.μ|) * ‖Φ z‖ ^ 2) * ‖g‖ ^ 2 := by
  intro g
  set w := ContinuousLinearMap.adjoint (Φ z) g with hwd
  have hrel : ∀ u : ouDomain ha,
      inner ℂ (commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u) w =
        inner ℂ (u : 𝓗) (conj z • w - g) := by
    intro u
    have hl := HΦ.left z hzΦ u
    have h1 : inner ℂ (u : 𝓗) g =
        inner ℂ (z • (u : 𝓗) -
          commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u) w := by
      rw [hwd, ContinuousLinearMap.adjoint_inner_right]
      exact congrArg (fun v => inner ℂ v g) hl.symm
    rw [inner_sub_left, inner_smul_left] at h1
    rw [inner_sub_right, inner_smul_right]
    linear_combination h1
  have hw := adjoint_mem_ouDomain (ha := ha) (hν1 := hν1) (hν2 := hν2) (V := Pr.Vm.f)
    (hV := Pr.Vm.meas) (hK0 := Pr.Vm.K0) (hK := Pr.Vm.bound) w (conj z • w - g) hrel
  have hform := adjoint_form (ha := ha) (hν1 := hν1) (hν2 := hν2) (V := Pr.Vm.f)
    (hV := Pr.Vm.meas) (hK0 := Pr.Vm.K0) (hK := Pr.Vm.bound) w (conj z • w - g) hrel hw
  have hB := re_inner_neg_le_of_adjoint hform
  have hE := fuel_energy_le ha hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Pr.μ ⟨w, hw⟩ hB
  have hE0 : 0 ≤ ∫ x, (Pr.μ - Pr.Vm.f x) * ‖ouRep ha w x‖ ^ 2 ∂(ouMeasure a) := by
    refine integral_nonneg fun x => ?_
    have : Pr.μ - Pr.Vm.f x = Pr.E x := by show Pr.μ - (Pr.μ - Pr.E x) = Pr.E x; ring
    rw [this]; exact mul_nonneg (Pr.hE0 x) (sq_nonneg _)
  have hwn : ‖w‖ ≤ ‖Φ z‖ * ‖g‖ := by
    refine ((ContinuousLinearMap.adjoint (Φ z)).le_opNorm g).trans ?_
    rw [LinearIsometryEquiv.norm_map]
  have hwn2 : ‖w‖ ^ 2 ≤ ‖Φ z‖ ^ 2 * ‖g‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hwn 2
    rwa [mul_pow] at this
  have hwg : ‖w‖ * ‖g‖ ≤ ‖Φ z‖ * ‖g‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hwn (norm_nonneg g)
    linarith [sq ‖g‖]
  have hcoef : 0 ≤ |z.re| + (1 - ν) * a / 2 + |Pr.μ| := by
    have : 0 ≤ 1 - ν := by linarith
    positivity
  have hμle : Pr.μ ≤ |Pr.μ| := le_abs_self Pr.μ
  have hD0 := formNormSq_nonneg' ha w
  have h1 : (|z.re| + ((1 - ν) * a / 2 + Pr.μ)) * ‖w‖ ^ 2 ≤
      (|z.re| + (1 - ν) * a / 2 + |Pr.μ|) * (‖Φ z‖ ^ 2 * ‖g‖ ^ 2) := by
    calc (|z.re| + ((1 - ν) * a / 2 + Pr.μ)) * ‖w‖ ^ 2
        ≤ (|z.re| + (1 - ν) * a / 2 + |Pr.μ|) * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ (|z.re| + (1 - ν) * a / 2 + |Pr.μ|) * (‖Φ z‖ ^ 2 * ‖g‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hwn2 hcoef
  refine ⟨hw, ?_⟩
  nlinarith

/-- Clean quartic absorption: if `ν D ≤ R + C` and `R⁴ ≤ 4 N² (D + (a/2) N²)`, then
`D ≤ 4 C + 32 N² + 2 a N² + 8`. -/
lemma form_bound_of_quartic {ν a N C D : ℝ} (hν : 1 / 2 ≤ ν) (ha : 0 < a) (_hN : 0 ≤ N)
    (hC : 0 ≤ C) (hD : 0 ≤ D) {R : ℝ} (_hR0 : 0 ≤ R) (hR4 : R ^ 4 ≤ 4 * N ^ 2 * (D + a / 2 * N ^ 2))
    (hmain : ν * D ≤ R + C) :
    D ≤ 4 * C + 32 * N ^ 2 + 2 * a * N ^ 2 + 8 := by
  have h2aN : 0 ≤ 2 * a * N ^ 2 := by positivity
  by_cases hDsmall : D ≤ 32 * N ^ 2 + 8
  · linarith
  · push Not at hDsmall
    by_cases hRsmall : R ≤ D / 4
    · nlinarith
    · push Not at hRsmall
      by_cases haN : a / 2 * N ^ 2 ≤ D
      · have h8 : 4 * N ^ 2 * (D + a / 2 * N ^ 2) ≤ 8 * N ^ 2 * D := by nlinarith
        have hND : 8 * N ^ 2 * D ≤ D ^ 2 / 4 := by nlinarith
        have hR4' : R ^ 4 ≤ D ^ 2 / 4 := hR4.trans (h8.trans hND)
        have h1' : (D / 4) ^ 4 < R ^ 4 := pow_lt_pow_left₀ hRsmall (by positivity) (by norm_num)
        have hD8 : 8 ≤ D := by nlinarith [sq_nonneg N]
        have h2' : D ^ 2 / 4 ≤ (D / 4) ^ 4 := by
          have : 64 ≤ D ^ 2 := by nlinarith
          nlinarith [sq_nonneg D]
        linarith
      · push Not at haN
        have hN2 : 0 ≤ N ^ 2 := sq_nonneg N
        linarith

set_option maxHeartbeats 1000000 in
/-- **Strong convergence and uniform form bound of the delta approximants** `u_k = Φ_z d_k`
towards the column representer `j_y` (Step E1, part 1):
1. `u_k → j_y` strongly in `𝓗`;
2. `conjRep ha u_k y → conjRep ha j_y y`;
3. `⟨u_k, d_k⟩ → conj (conjRep ha j_y y)`. -/
theorem column_delta_tendsto (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Pr : CoupledProfile) {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm) (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm)) {y : ℝ} (hy : 0 ≤ y) {j : 𝓗}
    (hjf : j ∈ formDomain ha)
    (hj : ∀ g : 𝓗, conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y = inner ℂ j g) :
    Tendsto (fun k => Φ z (deltaLp ha hy k)) atTop (𝓝 j) ∧
      Tendsto (fun k => conjRep ha (Φ z (deltaLp ha hy k)) y) atTop (𝓝 (conjRep ha j y)) ∧
      Tendsto (fun k => inner ℂ (Φ z (deltaLp ha hy k)) (deltaLp ha hy k)) atTop
        (𝓝 (conj (conjRep ha j y))) := by
  set u : ℕ → 𝓗 := fun k => Φ z (deltaLp ha hy k) with hud
  have hum : ∀ k, u k ∈ ouDomain ha := fun k => HΦ.mem z hzΦ (deltaLp ha hy k)
  have huf : ∀ k, u k ∈ formDomain ha := fun k => mem_formDomain_of_ouDomain ha ⟨u k, hum k⟩
  -- Step 1: Strong convergence `u k → j` in `𝓗`
  set M_y := Real.exp (a * (y + 1) ^ 2 / 4) * (1 + a * (y + 1) * (1 + Real.sqrt (a / 2))) with hMyd
  set C_D := 2 * (‖Φ z‖ + (|z.re| + (1 - ν) * a / 2 + |Pr.μ|) * ‖Φ z‖ ^ 2) with hCDd
  have hCD0 : 0 ≤ C_D := by
    have : 0 ≤ 1 - ν := by linarith
    positivity
  set M_tot := M_y * (‖Φ z‖ + Real.sqrt C_D) with hMtotd
  have hMtot0 : 0 ≤ M_tot := by positivity
  have hnorm_diff : ∀ k : ℕ, ‖u k - j‖ ≤ M_tot * Real.sqrt (1 / ((k : ℝ) + 1)) := by
    intro k
    have hinner_bd : ∀ g : 𝓗, ‖inner ℂ (u k - j) g‖ ≤
        M_tot * Real.sqrt (1 / ((k : ℝ) + 1)) * ‖g‖ := by
      intro g
      obtain ⟨hw, hwD⟩ := adjoint_resolvent_form_bound ha hν1 hν2 Pr HΦ hzΦ g
      set w : ouDomain ha := ⟨ContinuousLinearMap.adjoint (Φ z) g, hw⟩ with hwd
      have hwf : (w : 𝓗) ∈ formDomain ha := mem_formDomain_of_ouDomain ha w
      have h1 : inner ℂ (u k) g =
          (((k : ℝ) + 1 : ℝ) : ℂ) *
            ∫ x in Ioc y (y + 1 / ((k : ℝ) + 1)), conjRep ha (w : 𝓗) x := by
        rw [hud, ← ContinuousLinearMap.adjoint_inner_right (Φ z) (deltaLp ha hy k) g]
        exact inner_deltaLp_left_eq ha hy k hwf
      have hy_le : y ≤ y + 1 / ((k : ℝ) + 1) := by
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      have h2 : inner ℂ j g =
          (((k : ℝ) + 1 : ℝ) : ℂ) *
            ∫ _ in Ioc y (y + 1 / ((k : ℝ) + 1)), conjRep ha (w : 𝓗) y := by
        rw [← hj g, setIntegral_const, Real.volume_real_Ioc_of_le hy_le,
          add_sub_cancel_left, Complex.real_smul, ← mul_assoc]
        have hk0 : ((k : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (k : ℝ) + 1).ne'
        push_cast
        field_simp
        rfl
      have hcont : ContinuousOn (fun x => conjRep ha (w : 𝓗) x) (Icc y (y + 1 / ((k : ℝ) + 1))) :=
        (conjRep_continuousOn ha hwf).mono fun x hx => hy.trans hx.1
      have hi1 : IntegrableOn (fun x => conjRep ha (w : 𝓗) x) (Ioc y (y + 1 / ((k : ℝ) + 1))) :=
        hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hi2 : IntegrableOn (fun _ => conjRep ha (w : 𝓗) y) (Ioc y (y + 1 / ((k : ℝ) + 1))) :=
        integrableOn_const (by simp [Real.volume_Ioc])
      have hsub : inner ℂ (u k - j) g =
          (((k : ℝ) + 1 : ℝ) : ℂ) *
            ∫ x in Ioc y (y + 1 / ((k : ℝ) + 1)),
              (conjRep ha (w : 𝓗) x - conjRep ha (w : 𝓗) y) := by
        rw [inner_sub_left, h1, h2, ← mul_sub, ← integral_sub hi1 hi2]
      have hwn : ‖(w : 𝓗)‖ ≤ ‖Φ z‖ * ‖g‖ := by
        refine ((ContinuousLinearMap.adjoint (Φ z)).le_opNorm g).trans ?_
        rw [LinearIsometryEquiv.norm_map]
      have hwDs : Real.sqrt (formNormSq ha (w : 𝓗)) ≤ Real.sqrt C_D * ‖g‖ := by
        calc Real.sqrt (formNormSq ha (w : 𝓗))
            ≤ Real.sqrt (C_D * ‖g‖ ^ 2) := Real.sqrt_le_sqrt hwD
          _ = Real.sqrt C_D * ‖g‖ := by
              rw [Real.sqrt_mul hCD0, Real.sqrt_sq (norm_nonneg g)]
      have hpt : ∀ x ∈ Ioc y (y + 1 / ((k : ℝ) + 1)),
          ‖conjRep ha (w : 𝓗) x - conjRep ha (w : 𝓗) y‖ ≤
            M_tot * Real.sqrt (1 / ((k : ℝ) + 1)) * ‖g‖ := by
        intro x hx
        have hx1 : x ≤ y + 1 := by
          have : 1 / ((k : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          linarith [hx.2]
        have hhd := norm_conjRep_sub_le ha w hy hx.1.le hx1
        have hsq : Real.sqrt (x - y) ≤ Real.sqrt (1 / ((k : ℝ) + 1)) :=
          Real.sqrt_le_sqrt (by linarith [hx.2])
        have hsum : ‖(w : 𝓗)‖ + Real.sqrt (formNormSq ha (w : 𝓗)) ≤
            (‖Φ z‖ + Real.sqrt C_D) * ‖g‖ := by linarith
        refine hhd.trans ?_
        rw [hMtotd, ← hMyd]
        calc M_y * Real.sqrt (x - y) * (‖(w : 𝓗)‖ + Real.sqrt (formNormSq ha (w : 𝓗)))
            ≤ M_y * Real.sqrt (1 / ((k : ℝ) + 1)) * ((‖Φ z‖ + Real.sqrt C_D) * ‖g‖) := by gcongr
          _ = M_y * (‖Φ z‖ + Real.sqrt C_D) * Real.sqrt (1 / ((k : ℝ) + 1)) * ‖g‖ := by ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hint_le : ‖∫ x in Ioc y (y + 1 / ((k : ℝ) + 1)),
          (conjRep ha (w : 𝓗) x - conjRep ha (w : 𝓗) y)‖ ≤
          M_tot * Real.sqrt (1 / ((k : ℝ) + 1)) * ‖g‖ * (1 / ((k : ℝ) + 1)) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hle := setIntegral_mono_on (hi1.sub hi2).norm
          (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc hpt
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hy_le, add_sub_cancel_left,
          smul_eq_mul, mul_comm] at hle
        exact hle
      calc ((k : ℝ) + 1) * ‖∫ x in Ioc y (y + 1 / ((k : ℝ) + 1)),
            (conjRep ha (w : 𝓗) x - conjRep ha (w : 𝓗) y)‖
          ≤ ((k : ℝ) + 1) * (M_tot * Real.sqrt (1 / ((k : ℝ) + 1)) * ‖g‖ *
              (1 / ((k : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = M_tot * Real.sqrt (1 / ((k : ℝ) + 1)) * ‖g‖ := by
            have hk0 : ((k : ℝ) + 1) ≠ 0 := (by positivity : (0 : ℝ) < (k : ℝ) + 1).ne'
            field_simp
    by_cases h0 : u k - j = 0
    · rw [h0, norm_zero]; positivity
    · have hpos : 0 < ‖u k - j‖ := norm_pos_iff.mpr h0
      have hself := hinner_bd (u k - j)
      rw [inner_self_eq_norm_sq_to_K] at hself
      have hself' : ‖u k - j‖ * ‖u k - j‖ ≤ (M_tot * Real.sqrt (1 / ((k : ℝ) + 1))) * ‖u k - j‖ := by
        simpa only [sq, norm_mul, RCLike.norm_ofReal, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _)] using hself
      exact le_of_mul_le_mul_right hself' hpos
  have htend_inv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have htend_sqrt : Tendsto (fun k : ℕ => M_tot * Real.sqrt (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp htend_inv
    rw [Real.sqrt_zero] at h1
    simpa [mul_zero] using h1.const_mul M_tot
  have hu_tend : Tendsto u atTop (𝓝 j) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun k => norm_nonneg _) hnorm_diff htend_sqrt
  -- Step 2: Uniform bound on `‖u k‖` and `formNormSq ha (u k)`
  set N_bd := ‖j‖ + M_tot with hNbdd
  have hNbd0 : 0 ≤ N_bd := by positivity
  have hu_norm_bd : ∀ k, ‖u k‖ ≤ N_bd := fun k => by
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h2 : Real.sqrt (1 / ((k : ℝ) + 1)) ≤ 1 := by
      calc Real.sqrt (1 / ((k : ℝ) + 1)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
        _ = 1 := Real.sqrt_one
    have h3 : ‖u k - j‖ ≤ M_tot := (hnorm_diff k).trans (by nlinarith)
    have h4 := norm_sub_norm_le (u k) j
    linarith
  set C0 := |z.re| + (1 - ν) * a / 2 + |Pr.μ| with hC0d
  have hC0 : 0 ≤ C0 := by
    have : 0 ≤ 1 - ν := by linarith
    positivity
  set D_bd := 4 * (C0 * N_bd ^ 2) + 32 * N_bd ^ 2 + 2 * a * N_bd ^ 2 + 8 with hDbdd
  have hu_form_bd : ∀ k, formNormSq ha (u k) ≤ D_bd := by
    intro k
    have hres : z • (u k) - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound
        ⟨u k, hum k⟩ = deltaLp ha hy k := HΦ.right z hzΦ (deltaLp ha hy k)
    have hB := re_inner_neg_le_of_resolvent' hres
    have hE := fuel_energy_le ha hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Pr.μ ⟨u k, hum k⟩ hB
    have hE0 : 0 ≤ ∫ x, (Pr.μ - Pr.Vm.f x) * ‖ouRep ha (u k) x‖ ^ 2 ∂(ouMeasure a) := by
      refine integral_nonneg fun x => ?_
      have : Pr.μ - Pr.Vm.f x = Pr.E x := by show Pr.μ - (Pr.μ - Pr.E x) = Pr.E x; ring
      rw [this]; exact mul_nonneg (Pr.hE0 x) (sq_nonneg _)
    set R := ‖inner ℂ (u k) (deltaLp ha hy k)‖ with hRd
    have hRre : (inner ℂ (u k) (deltaLp ha hy k)).re ≤ R := Complex.re_le_norm _
    have hmain : ν * formNormSq ha (u k) ≤ R + C0 * N_bd ^ 2 := by
      have h1 : (|z.re| + ((1 - ν) * a / 2 + Pr.μ)) * ‖u k‖ ^ 2 ≤ C0 * N_bd ^ 2 := by
        have hμle := le_abs_self Pr.μ
        have hn2 : ‖u k‖ ^ 2 ≤ N_bd ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hu_norm_bd k) 2
        calc (|z.re| + ((1 - ν) * a / 2 + Pr.μ)) * ‖u k‖ ^ 2
            ≤ C0 * ‖u k‖ ^ 2 := mul_le_mul_of_nonneg_right (by rw [hC0d]; linarith) (sq_nonneg _)
          _ ≤ C0 * N_bd ^ 2 := mul_le_mul_of_nonneg_left hn2 hC0
      linarith
    -- Bound `R^4 ≤ 4 N_bd² (formNormSq ha (u k) + (a/2) N_bd²)` via `conjRep_pow_four_le_form`
    have hR4 : R ^ 4 ≤ 4 * N_bd ^ 2 * (formNormSq ha (u k) + a / 2 * N_bd ^ 2) := by
      set M4 := 4 * N_bd ^ 2 * (formNormSq ha (u k) + a / 2 * N_bd ^ 2) with hM4d
      have hM40 : 0 ≤ M4 := by
        have := formNormSq_nonneg' ha (u k); positivity
      have hpt : ∀ x ∈ Ioc y (y + 1 / ((k : ℝ) + 1)),
          ‖conj (conjRep ha (u k) x)‖ ≤ M4 ^ ((1 : ℝ) / 4) := by
        intro x hx
        rw [Complex.norm_conj]
        have hx0 : 0 ≤ x := hy.trans hx.1.le
        have h4 := conjRep_pow_four_le_form ha (huf k) hx0
        have hn2 : ‖u k‖ ^ 2 ≤ N_bd ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hu_norm_bd k) 2
        have h4' : ‖conjRep ha (u k) x‖ ^ 4 ≤ M4 := by
          refine h4.trans ?_
          rw [hM4d]
          have := formNormSq_nonneg' ha (u k)
          gcongr
        have h4r : (‖conjRep ha (u k) x‖) ^ (4 : ℝ) ≤ M4 := by
          simpa using h4'
        calc ‖conjRep ha (u k) x‖ = (‖conjRep ha (u k) x‖ ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
          _ ≤ M4 ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h4r (by norm_num)
      have hcont : ContinuousOn (fun x => conj (conjRep ha (u k) x))
          (Icc y (y + 1 / ((k : ℝ) + 1))) :=
        (Complex.continuous_conj.comp_continuousOn (conjRep_continuousOn ha (huf k))).mono
          fun x hx => hy.trans hx.1
      have hRle : R ≤ M4 ^ ((1 : ℝ) / 4) := by
        have hy_le : y ≤ y + 1 / ((k : ℝ) + 1) := le_add_of_nonneg_right (by positivity)
        rw [hRd, inner_deltaLp_eq ha hy k (huf k), norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        have hi : IntegrableOn (fun x => ‖conj (conjRep ha (u k) x)‖)
            (Ioc y (y + 1 / ((k : ℝ) + 1))) :=
          (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).norm
        have hle := setIntegral_mono_on hi (integrableOn_const (by simp [Real.volume_Ioc]))
          measurableSet_Ioc hpt
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hy_le, add_sub_cancel_left,
          smul_eq_mul, mul_comm] at hle
        have hle' := (norm_integral_le_integral_norm _).trans hle
        have hk0 : ((k : ℝ) + 1) ≠ 0 := (by positivity : (0 : ℝ) < (k : ℝ) + 1).ne'
        calc ((k : ℝ) + 1) * ‖∫ x in Ioc y (y + 1 / ((k : ℝ) + 1)), conj (conjRep ha (u k) x)‖
            ≤ ((k : ℝ) + 1) * (M4 ^ ((1 : ℝ) / 4) * (1 / ((k : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hle' (by positivity)
          _ = M4 ^ ((1 : ℝ) / 4) := by field_simp
      have hRpow : R ^ (4 : ℝ) ≤ (M4 ^ ((1 : ℝ) / 4)) ^ (4 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) hRle (by norm_num)
      rw [← Real.rpow_mul hM40] at hRpow
      norm_num at hRpow
      exact hRpow
    exact form_bound_of_quartic hν1 ha hNbd0 (by positivity) (formNormSq_nonneg' ha (u k))
      (norm_nonneg _) hR4 hmain
  -- Step 3: Uniform convergence `sup_{x ≥ 0} ‖conjRep ha (u k) x - conjRep ha j x‖ → 0`
  have hsub_mem : ∀ k, u k - j ∈ formDomain ha := fun k => by
    have hneg : -j ∈ formDomain ha := by
      unfold formDomain
      refine hjf.congr fun n => ?_
      rw [map_neg, lp.coeFn_neg, Pi.neg_apply, norm_neg]
    rw [sub_eq_add_neg]
    exact add_mem_formDomain ha (huf k) hneg
  have hsub_form_bd : ∀ k, formNormSq ha (u k - j) ≤ 2 * D_bd + 2 * formNormSq ha j := by
    intro k
    have hneg : -j ∈ formDomain ha := by
      unfold formDomain
      refine hjf.congr fun n => ?_
      rw [map_neg, lp.coeFn_neg, Pi.neg_apply, norm_neg]
    have hDneg : formNormSq ha (-j) = formNormSq ha j := by
      unfold formNormSq
      refine tsum_congr fun n => ?_
      rw [map_neg, lp.coeFn_neg, Pi.neg_apply, norm_neg]
    have hadd : formNormSq ha (u k - j) ≤ 2 * formNormSq ha (u k) + 2 * formNormSq ha (-j) := by
      rw [sub_eq_add_neg]
      exact formNormSq_add_le2 ha (huf k) hneg
    rw [hDneg] at hadd
    linarith [hu_form_bd k]
  set M_D := 2 * D_bd + 2 * formNormSq ha j + a / 2 * (N_bd + ‖j‖) ^ 2 with hMDd
  have hMD0 : 0 ≤ M_D := by
    have := formNormSq_nonneg' ha j
    have : 0 ≤ D_bd := by rw [hDbdd]; positivity
    positivity
  have hconj_unif : ∀ k, ∀ x, 0 ≤ x →
      ‖conjRep ha (u k) x - conjRep ha j x‖ ^ 4 ≤ 4 * M_D * ‖u k - j‖ ^ 2 := by
    intro k x hx
    have hlin : conjRep ha (u k - j) x = conjRep ha (u k) x - conjRep ha j x := by
      have h1 : u k = (u k - j) + j := by abel
      have h2 := conjRep_add_of_mem ha (hsub_mem k) hjf (by rw [← h1]; exact huf k) hx
      rw [← h1] at h2
      linear_combination -h2
    rw [← hlin]
    have h4 := conjRep_pow_four_le_form ha (hsub_mem k) hx
    have hdiff_le : ‖u k - j‖ ≤ N_bd + ‖j‖ :=
      (norm_sub_le (u k) j).trans (add_le_add (hu_norm_bd k) le_rfl)
    have hdiff2 : ‖u k - j‖ ^ 2 ≤ (N_bd + ‖j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdiff_le 2
    have hpar : formNormSq ha (u k - j) + a / 2 * ‖u k - j‖ ^ 2 ≤ M_D := by
      have h1 := hsub_form_bd k
      have h2 := mul_le_mul_of_nonneg_left hdiff2 (by positivity : (0 : ℝ) ≤ a / 2)
      rw [hMDd]; linarith
    calc ‖conjRep ha (u k - j) x‖ ^ 4
        ≤ 4 * ‖u k - j‖ ^ 2 * (formNormSq ha (u k - j) + a / 2 * ‖u k - j‖ ^ 2) := h4
      _ ≤ 4 * ‖u k - j‖ ^ 2 * M_D := mul_le_mul_of_nonneg_left hpar (by positivity)
      _ = 4 * M_D * ‖u k - j‖ ^ 2 := by ring
  have hconj_tend_unif : Tendsto (fun k => (4 * M_D * ‖u k - j‖ ^ 2) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k => 4 * M_D * ‖u k - j‖ ^ 2) atTop (𝓝 0) := by
      have h1 := ((tendsto_iff_norm_sub_tendsto_zero.mp hu_tend).pow 2).const_mul (4 * M_D)
      simpa using h1
    have h2 := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).tendsto 0
    rw [Real.zero_rpow (by norm_num)] at h2
    exact h2.comp h0
  have hconj_le_err : ∀ k, ∀ x, 0 ≤ x →
      ‖conjRep ha (u k) x - conjRep ha j x‖ ≤ (4 * M_D * ‖u k - j‖ ^ 2) ^ ((1 : ℝ) / 4) := by
    intro k x hx
    have h4 := hconj_unif k x hx
    have h4r : ‖conjRep ha (u k) x - conjRep ha j x‖ ^ (4 : ℝ) ≤ 4 * M_D * ‖u k - j‖ ^ 2 := by
      simpa using h4
    calc ‖conjRep ha (u k) x - conjRep ha j x‖
        = (‖conjRep ha (u k) x - conjRep ha j x‖ ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
      _ ≤ (4 * M_D * ‖u k - j‖ ^ 2) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) h4r (by norm_num)
  have hconj_y : Tendsto (fun k => conjRep ha (u k) y) atTop (𝓝 (conjRep ha j y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun k => norm_nonneg _) (fun k => hconj_le_err k y hy) hconj_tend_unif
  -- Step 4: `inner ℂ (u k) (deltaLp ha hy k) → conj (conjRep ha j y)`
  have hinner_tend : Tendsto (fun k => inner ℂ (u k) (deltaLp ha hy k)) atTop
      (𝓝 (conj (conjRep ha j y))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Continuity of `conj (conjRep ha j ·)` at `y` inside `Ici 0`
    have hcont_j : ContinuousWithinAt (fun x => conj (conjRep ha j x)) (Ici 0) y :=
      (Complex.continuous_conj.continuousAt.comp_continuousWithinAt
        ((conjRep_continuousOn ha hjf) y hy))
    rw [Metric.continuousWithinAt_iff] at hcont_j
    obtain ⟨δ, hδpos, hδ⟩ := hcont_j (ε / 2) (by linarith)
    obtain ⟨K1, hK1⟩ := (Metric.tendsto_atTop.mp hconj_tend_unif) (ε / 2) (by linarith)
    obtain ⟨K2, hK2⟩ := (Metric.tendsto_atTop.mp htend_inv) δ hδpos
    refine ⟨max K1 K2, fun k hk => ?_⟩
    have hk1 : K1 ≤ k := le_of_max_le_left hk
    have hk2 : K2 ≤ k := le_of_max_le_right hk
    have hinv_lt : 1 / ((k : ℝ) + 1) < δ := by
      have := hK2 k hk2
      rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
    have herr_lt : (4 * M_D * ‖u k - j‖ ^ 2) ^ ((1 : ℝ) / 4) < ε / 2 := by
      have := hK1 k hk1
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)] at this
    rw [dist_eq_norm, inner_deltaLp_eq ha hy k (huf k)]
    have hy_le : y ≤ y + 1 / ((k : ℝ) + 1) := by
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    have hconst : conj (conjRep ha j y) =
        (((k : ℝ) + 1 : ℝ) : ℂ) *
          ∫ _ in Ioc y (y + 1 / ((k : ℝ) + 1)), conj (conjRep ha j y) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hy_le, add_sub_cancel_left,
        Complex.real_smul, ← mul_assoc]
      have hk0 : ((k : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (k : ℝ) + 1).ne'
      push_cast; field_simp
    have hi_u : IntegrableOn (fun x => conj (conjRep ha (u k) x))
        (Ioc y (y + 1 / ((k : ℝ) + 1))) :=
      ((Complex.continuous_conj.comp_continuousOn (conjRep_continuousOn ha (huf k))).mono
        fun x (hx : x ∈ Icc y (y + 1 / ((k : ℝ) + 1))) => hy.trans hx.1).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hi_c : IntegrableOn (fun _ => conj (conjRep ha j y))
        (Ioc y (y + 1 / ((k : ℝ) + 1))) :=
      integrableOn_const (by simp [Real.volume_Ioc])
    rw [hconst, ← mul_sub, ← integral_sub hi_u hi_c, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hpt : ∀ x ∈ Ioc y (y + 1 / ((k : ℝ) + 1)),
        ‖conj (conjRep ha (u k) x) - conj (conjRep ha j y)‖ ≤
          (4 * M_D * ‖u k - j‖ ^ 2) ^ ((1 : ℝ) / 4) + ε / 2 := by
      intro x hx
      have hx0 : 0 ≤ x := hy.trans hx.1.le
      have hdist : dist x y < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith [hx.1])]
        linarith [hx.2]
      have hj_close : ‖conj (conjRep ha j x) - conj (conjRep ha j y)‖ ≤ ε / 2 := by
        simpa only [dist_eq_norm] using (hδ hx0 hdist).le
      have hu_close : ‖conj (conjRep ha (u k) x) - conj (conjRep ha j x)‖ ≤
          (4 * M_D * ‖u k - j‖ ^ 2) ^ ((1 : ℝ) / 4) := by
        rw [← map_sub, Complex.norm_conj]
        exact hconj_le_err k x hx0
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (conj (conjRep ha (u k) x)) (conj (conjRep ha j x)) (conj (conjRep ha j y))
      linarith
    have hle := setIntegral_mono_on (hi_u.sub hi_c).norm
      (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc hpt
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hy_le, add_sub_cancel_left,
      smul_eq_mul, mul_comm] at hle
    have hle' := (norm_integral_le_integral_norm _).trans hle
    have hk0 : ((k : ℝ) + 1) ≠ 0 := (by positivity : (0 : ℝ) < (k : ℝ) + 1).ne'
    calc ((k : ℝ) + 1) * ‖∫ x in Ioc y (y + 1 / ((k : ℝ) + 1)),
          (conj (conjRep ha (u k) x) - conj (conjRep ha j y))‖
        ≤ ((k : ℝ) + 1) * (((4 * M_D * ‖u k - j‖ ^ 2) ^ ((1 : ℝ) / 4) + ε / 2) *
            (1 / ((k : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hle' (by positivity)
      _ = (4 * M_D * ‖u k - j‖ ^ 2) ^ ((1 : ℝ) / 4) + ε / 2 := by field_simp
      _ < ε := by linarith
  exact ⟨hu_tend, hconj_y, hinner_tend⟩

/-- **Step E1: Point-source column energy**:
for every `y ≥ 0` and column representer `j ∈ formDomain ha` of `Φ z`,
`ν * formNormSq ha j + ‖Pr.SE.op j‖² ≤ (conjRep ha j y).re + (|z.re| + (1 - ν)a/2 + Pr.μ) ‖j‖²`. -/
theorem point_source_energy (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Pr : CoupledProfile) {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm) (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm)) {y : ℝ} (hy : 0 ≤ y) {j : 𝓗}
    (hjf : j ∈ formDomain ha)
    (hj : ∀ g : 𝓗, conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y = inner ℂ j g) :
    ν * formNormSq ha j + ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) j‖ ^ 2 ≤
      (conjRep ha j y).re + (|z.re| + (1 - ν) * a / 2 + Pr.μ) * ‖j‖ ^ 2 := by
  obtain ⟨hu_tend, -, hinner_tend⟩ := column_delta_tendsto ha hν1 hν2 Pr HΦ hzΦ hy hjf hj
  set u : ℕ → 𝓗 := fun k => Φ z (deltaLp ha hy k) with hud
  have hum : ∀ k, u k ∈ ouDomain ha := fun k => HΦ.mem z hzΦ (deltaLp ha hy k)
  have hSE : ∀ v : 𝓗, v ∈ formDomain ha →
      ∫ x, (Pr.μ - Pr.Vm.f x) * ‖ouRep ha v x‖ ^ 2 ∂(ouMeasure a) =
        ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) v‖ ^ 2 := by
    intro v hv
    rw [show (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) v = mulOp Pr.SE.f Pr.SE.meas Pr.SE.K0 Pr.SE.bound v from rfl,
      norm_sq_mulOp_ouRep ha Pr.SE.meas Pr.SE.K0 Pr.SE.bound hv]
    congr 1; funext x
    show (Pr.μ - (Pr.μ - Pr.E x)) * _ = Real.sqrt (Pr.E x) ^ 2 * _
    rw [Real.sq_sqrt (Pr.hE0 x)]; ring
  have hsumN : ∀ M : ℕ, Tendsto
      (fun k => ∑ n ∈ Finset.range M, 2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr (u k) : ℕ → ℂ) n‖ ^ 2)
      atTop
      (𝓝 (∑ n ∈ Finset.range M, 2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr j : ℕ → ℂ) n‖ ^ 2)) := by
    have hterm : ∀ n : ℕ, Tendsto
        (fun k => 2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr (u k) : ℕ → ℂ) n‖ ^ 2) atTop
        (𝓝 (2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr j : ℕ → ℂ) n‖ ^ 2)) := fun n => by
      have hcoord : Tendsto (fun k => ((hermiteBasis ha).repr (u k) : ℕ → ℂ) n) atTop
          (𝓝 (((hermiteBasis ha).repr j : ℕ → ℂ) n)) := by
        simp_rw [HilbertBasis.repr_apply_apply]
        exact ((continuous_const.inner continuous_id).tendsto j).comp hu_tend
      exact ((hcoord.norm).pow 2).const_mul (2 * a * n)
    intro M
    induction M with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact tendsto_const_nhds
    | succ m ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add (hterm m)
  -- For every finite partial sum `N`, pass to the limit `k → ∞`
  have hpart : ∀ N : ℕ,
      ν * (∑ n ∈ Finset.range N, 2 * a * n * ‖((hermiteBasis ha).repr j : ℕ → ℂ) n‖ ^ 2) +
        ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) j‖ ^ 2 ≤
      (conjRep ha j y).re + (|z.re| + (1 - ν) * a / 2 + Pr.μ) * ‖j‖ ^ 2 := by
    intro N
    have hk_le : ∀ k : ℕ,
        ν * (∑ n ∈ Finset.range N, 2 * a * n * ‖((hermiteBasis ha).repr (u k) : ℕ → ℂ) n‖ ^ 2) +
          ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u k)‖ ^ 2 ≤
        (inner ℂ (u k) (deltaLp ha hy k)).re + (|z.re| + (1 - ν) * a / 2 + Pr.μ) * ‖u k‖ ^ 2 := by
      intro k
      have hres : z • (u k) - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound
          ⟨u k, hum k⟩ = deltaLp ha hy k := HΦ.right z hzΦ (deltaLp ha hy k)
      have hB := re_inner_neg_le_of_resolvent' hres
      have hE := fuel_energy_le ha hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Pr.μ ⟨u k, hum k⟩ hB
      rw [hSE _ (mem_formDomain_of_ouDomain ha ⟨u k, hum k⟩)] at hE
      have hsum : ∑ n ∈ Finset.range N, 2 * a * n * ‖((hermiteBasis ha).repr (u k) : ℕ → ℂ) n‖ ^ 2 ≤
          formNormSq ha (u k) :=
        Summable.sum_le_tsum (Finset.range N) (fun n _ => by positivity)
          (mem_formDomain_of_ouDomain ha ⟨u k, hum k⟩)
      have hν0 : 0 ≤ ν := by linarith
      nlinarith
    have hlim_L : Tendsto (fun k =>
        ν * (∑ n ∈ Finset.range N, 2 * a * n * ‖((hermiteBasis ha).repr (u k) : ℕ → ℂ) n‖ ^ 2) +
          ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u k)‖ ^ 2) atTop
        (𝓝 (ν * (∑ n ∈ Finset.range N, 2 * a * n * ‖((hermiteBasis ha).repr j : ℕ → ℂ) n‖ ^ 2) +
          ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) j‖ ^ 2)) :=
      ((hsumN N).const_mul ν).add
        (((((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).continuous).tendsto j).comp hu_tend).norm.pow 2)
    have hlim_R : Tendsto (fun k =>
        (inner ℂ (u k) (deltaLp ha hy k)).re + (|z.re| + (1 - ν) * a / 2 + Pr.μ) * ‖u k‖ ^ 2) atTop
        (𝓝 ((conjRep ha j y).re + (|z.re| + (1 - ν) * a / 2 + Pr.μ) * ‖j‖ ^ 2)) := by
      refine Tendsto.add ?_ ?_
      · have hre := (Complex.continuous_re.tendsto _).comp hinner_tend
        rw [Complex.conj_re] at hre
        exact hre
      · exact ((hu_tend.norm).pow 2).const_mul _
    exact le_of_tendsto_of_tendsto hlim_L hlim_R (Eventually.of_forall hk_le)
  -- Let `N → ∞`
  have hsum_tend : Tendsto (fun N =>
      ν * (∑ n ∈ Finset.range N, 2 * a * n * ‖((hermiteBasis ha).repr j : ℕ → ℂ) n‖ ^ 2) +
        ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) j‖ ^ 2) atTop
      (𝓝 (ν * formNormSq ha j + ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) j‖ ^ 2)) :=
    ((hjf.hasSum.tendsto_sum_nat).const_mul ν).add tendsto_const_nhds
  exact le_of_tendsto' hsum_tend hpart

end PointSourceEnergy

/-! ### Step E2: Hilbert–Schmidt and Dirichlet column-integral identities -/

section HSColumnIdentities

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Helper: a.e. column representation of `adjoint (M ∘L Φz ∘L Sr)` for a real multiplier `M`. -/
lemma adjoint_comp_Sr_col (ha : 0 < a) (Φz : 𝓗 →L[ℂ] 𝓗) (M Sr : Mult)
    (hΦadj : ∀ g, ContinuousLinearMap.adjoint Φz g ∈ formDomain ha)
    (j : ℝ → 𝓗) (hj : ∀ y, 0 ≤ y → ∀ g, conjRep ha (ContinuousLinearMap.adjoint Φz g) y = inner ℂ (j y) g)
    (g : 𝓗) :
    ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      (Real.exp (-(a * y ^ 2) / 4) : ℂ) *
          ((ContinuousLinearMap.adjoint (((M.op : 𝓗 →L[ℂ] 𝓗).comp Φz).comp (Sr.op : 𝓗 →L[ℂ] 𝓗)) g :
            𝓗) : ℝ → ℂ) y =
        inner ℂ (((Sr.f y : ℝ) : ℂ) • (M.op : 𝓗 →L[ℂ] 𝓗) (j y)) g := by
  have hSr_adj : ContinuousLinearMap.adjoint (Sr.op : 𝓗 →L[ℂ] 𝓗) = (Sr.op : 𝓗 →L[ℂ] 𝓗) :=
    adjoint_mulOp' Sr.f Sr.meas Sr.K0 Sr.bound
  have hM_adj : ContinuousLinearMap.adjoint (M.op : 𝓗 →L[ℂ] 𝓗) = (M.op : 𝓗 →L[ℂ] 𝓗) :=
    adjoint_mulOp' M.f M.meas M.K0 M.bound
  have hadj_eq : ContinuousLinearMap.adjoint (((M.op : 𝓗 →L[ℂ] 𝓗).comp Φz).comp (Sr.op : 𝓗 →L[ℂ] 𝓗)) g =
      (Sr.op : 𝓗 →L[ℂ] 𝓗) (ContinuousLinearMap.adjoint Φz ((M.op : 𝓗 →L[ℂ] 𝓗) g)) := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hSr_adj, hM_adj]
    rfl
  rw [hadj_eq]
  set w := ContinuousLinearMap.adjoint Φz ((M.op : 𝓗 →L[ℂ] 𝓗) g) with hwd
  obtain ⟨-, hrep, -⟩ := ouRep_spec ha (hΦadj ((M.op : 𝓗 →L[ℂ] 𝓗) g))
  have hSr_ae := Sr.op_ae (μ := ouMeasure a) w
  filter_upwards [ae_restrict_of_ae_ouMeasure (a := a) hSr_ae,
    ae_restrict_of_ae_ouMeasure (a := a) hrep, ae_restrict_mem measurableSet_Ioi] with y h1 h2 hy
  rw [h1, h2, inner_smul_left, Complex.conj_ofReal]
  have hinner : inner ℂ ((M.op : 𝓗 →L[ℂ] 𝓗) (j y)) g = inner ℂ (j y) ((M.op : 𝓗 →L[ℂ] 𝓗) g) := by
    rw [← ContinuousLinearMap.adjoint_inner_right (M.op : 𝓗 →L[ℂ] 𝓗), hM_adj]
  rw [hinner, ← hj y (le_of_lt hy) ((M.op : 𝓗 →L[ℂ] 𝓗) g)]
  unfold conjRep
  ring

/-- Helper: a.e. column representation of `adjoint (Φz ∘L Sr)`. -/
lemma adjoint_Sr_col (ha : 0 < a) (Φz : 𝓗 →L[ℂ] 𝓗) (Sr : Mult)
    (hΦadj : ∀ g, ContinuousLinearMap.adjoint Φz g ∈ formDomain ha)
    (j : ℝ → 𝓗) (hj : ∀ y, 0 ≤ y → ∀ g, conjRep ha (ContinuousLinearMap.adjoint Φz g) y = inner ℂ (j y) g)
    (g : 𝓗) :
    ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      (Real.exp (-(a * y ^ 2) / 4) : ℂ) *
          ((ContinuousLinearMap.adjoint (Φz.comp (Sr.op : 𝓗 →L[ℂ] 𝓗)) g : 𝓗) : ℝ → ℂ) y =
        inner ℂ (((Sr.f y : ℝ) : ℂ) • j y) g := by
  have hSr_adj : ContinuousLinearMap.adjoint (Sr.op : 𝓗 →L[ℂ] 𝓗) = (Sr.op : 𝓗 →L[ℂ] 𝓗) :=
    adjoint_mulOp' Sr.f Sr.meas Sr.K0 Sr.bound
  have hadj_eq : ContinuousLinearMap.adjoint (Φz.comp (Sr.op : 𝓗 →L[ℂ] 𝓗)) g =
      (Sr.op : 𝓗 →L[ℂ] 𝓗) (ContinuousLinearMap.adjoint Φz g) := by
    rw [ContinuousLinearMap.adjoint_comp, hSr_adj]; rfl
  rw [hadj_eq]
  obtain ⟨-, hrep, -⟩ := ouRep_spec ha (hΦadj g)
  have hSr_ae := Sr.op_ae (μ := ouMeasure a) (ContinuousLinearMap.adjoint Φz g)
  filter_upwards [ae_restrict_of_ae_ouMeasure (a := a) hSr_ae,
    ae_restrict_of_ae_ouMeasure (a := a) hrep, ae_restrict_mem measurableSet_Ioi] with y h1 h2 hy
  rw [h1, h2, inner_smul_left, Complex.conj_ofReal, ← hj y (le_of_lt hy) g]
  unfold conjRep
  ring

/-- **E2 (base HS identity)**:
`∑' n, ofReal ‖(Φz ∘L Sr) e_n‖² = ∫⁻ y in Ioi 0, ofReal (Sr.f y ^ 2 * ‖j y‖²)`. -/
theorem hs_base_eq_lintegral_columns (ha : 0 < a) (Φz : 𝓗 →L[ℂ] 𝓗) (Sr : Mult)
    (hΦadj : ∀ g, ContinuousLinearMap.adjoint Φz g ∈ formDomain ha)
    (j : ℝ → 𝓗)
    (hj : ∀ y, 0 ≤ y → ∀ g, conjRep ha (ContinuousLinearMap.adjoint Φz g) y = inner ℂ (j y) g) :
    ∑' n, ENNReal.ofReal (‖(Φz.comp (Sr.op : 𝓗 →L[ℂ] 𝓗)) (hermiteBasis ha n)‖ ^ 2) =
      ∫⁻ y in Ioi 0, ENNReal.ofReal (Sr.f y ^ 2 * ‖j y‖ ^ 2) := by
  set A := Φz.comp (Sr.op : 𝓗 →L[ℂ] 𝓗) with hAd
  have hsum := hs_sum_columns ha (ContinuousLinearMap.adjoint A)
    (fun y => ((Sr.f y : ℝ) : ℂ) • j y) (adjoint_Sr_col ha Φz Sr hΦadj j hj)
  have hadj : ∑' n, ENNReal.ofReal (‖A (hermiteBasis ha n)‖ ^ 2) =
      ∑' n, ENNReal.ofReal (‖ContinuousLinearMap.adjoint A (hermiteBasis ha n)‖ ^ 2) := by
    have h := tsum_enorm_adjoint (hermiteBasis ha) (hermiteBasis ha) A
    -- Convert `‖·‖ₑ ^ 2` to `ENNReal.ofReal (‖·‖ ^ 2)`
    have hconv : ∀ (T : 𝓗 →L[ℂ] 𝓗) (n : ℕ),
        ‖T (hermiteBasis ha n)‖ₑ ^ 2 = ENNReal.ofReal (‖T (hermiteBasis ha n)‖ ^ 2) := fun T n => by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp_rw [← hconv]
    exact h
  rw [hadj, hsum]
  refine lintegral_congr fun y => ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- **E2 (weighted HS identity)** for `M ∘L Φz ∘L Sr` (e.g. `M = Pr.SE`):
`∑' n, ofReal ‖(M ∘L Φz ∘L Sr) e_n‖² = ∫⁻ y in Ioi 0, ofReal (Sr.f y ^ 2 * ‖M (j y)‖²)`,
and the integrand is `AEMeasurable` on `Ioi 0`. -/
theorem hs_mult_eq_lintegral_columns (ha : 0 < a) (Φz : 𝓗 →L[ℂ] 𝓗) (M Sr : Mult)
    (hΦadj : ∀ g, ContinuousLinearMap.adjoint Φz g ∈ formDomain ha)
    (j : ℝ → 𝓗)
    (hj : ∀ y, 0 ≤ y → ∀ g, conjRep ha (ContinuousLinearMap.adjoint Φz g) y = inner ℂ (j y) g) :
    AEMeasurable (fun y => ENNReal.ofReal (Sr.f y ^ 2 * ‖(M.op : 𝓗 →L[ℂ] 𝓗) (j y)‖ ^ 2))
        (volume.restrict (Ioi 0)) ∧
      ∑' n, ENNReal.ofReal
          (‖(((M.op : 𝓗 →L[ℂ] 𝓗).comp Φz).comp (Sr.op : 𝓗 →L[ℂ] 𝓗)) (hermiteBasis ha n)‖ ^ 2) =
        ∫⁻ y in Ioi 0, ENNReal.ofReal (Sr.f y ^ 2 * ‖(M.op : 𝓗 →L[ℂ] 𝓗) (j y)‖ ^ 2) := by
  set B := ((M.op : 𝓗 →L[ℂ] 𝓗).comp Φz).comp (Sr.op : 𝓗 →L[ℂ] 𝓗) with hBd
  set J : ℝ → 𝓗 := fun y => ((Sr.f y : ℝ) : ℂ) • (M.op : 𝓗 →L[ℂ] 𝓗) (j y) with hJd
  have hJ := adjoint_comp_Sr_col ha Φz M Sr hΦadj j hj
  have hsum := hs_sum_columns ha (ContinuousLinearMap.adjoint B) J hJ
  have hadj : ∑' n, ENNReal.ofReal (‖B (hermiteBasis ha n)‖ ^ 2) =
      ∑' n, ENNReal.ofReal (‖ContinuousLinearMap.adjoint B (hermiteBasis ha n)‖ ^ 2) := by
    have h := tsum_enorm_adjoint (hermiteBasis ha) (hermiteBasis ha) B
    have hconv : ∀ (T : 𝓗 →L[ℂ] 𝓗) (n : ℕ),
        ‖T (hermiteBasis ha n)‖ₑ ^ 2 = ENNReal.ofReal (‖T (hermiteBasis ha n)‖ ^ 2) := fun T n => by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp_rw [← hconv]
    exact h
  -- AEMeasurability via Parseval `‖J y‖² = ∑' n, ‖⟨J y, e_n⟩‖²`
  have hmeas : AEMeasurable (fun y => ENNReal.ofReal (Sr.f y ^ 2 * ‖(M.op : 𝓗 →L[ℂ] 𝓗) (j y)‖ ^ 2))
      (volume.restrict (Ioi 0)) := by
    have hm_n : ∀ n : ℕ, AEMeasurable
        (fun y => ENNReal.ofReal (‖inner ℂ (J y) (hermiteBasis ha n)‖ ^ 2))
        (volume.restrict (Ioi 0)) := by
      intro n
      have h1 : AEStronglyMeasurable
          (fun y => (Real.exp (-(a * y ^ 2) / 4) : ℂ) *
            ((ContinuousLinearMap.adjoint B (hermiteBasis ha n) : 𝓗) : ℝ → ℂ) y)
          (volume.restrict (Ioi 0)) :=
        (Continuous.aestronglyMeasurable (by fun_prop)).mul
          (Lp_aestronglyMeasurable_restrict (a := a) _)
      refine (h1.norm.aemeasurable.pow_const 2).ennreal_ofReal.congr ?_
      filter_upwards [hJ (hermiteBasis ha n)] with y hy
      rw [hy]
    have htsum_m : AEMeasurable
        (fun y => ∑' n, ENNReal.ofReal (‖inner ℂ (J y) (hermiteBasis ha n)‖ ^ 2))
        (volume.restrict (Ioi 0)) := AEMeasurable.tsum hm_n
    refine htsum_m.congr (ae_of_all _ fun y => ?_)
    dsimp only
    have hs := parseval_hasSum' (hermiteBasis ha) (J y)
    have hs' : HasSum (fun n => ‖inner ℂ (J y) (hermiteBasis ha n)‖ ^ 2) (‖J y‖ ^ 2) :=
      hs.congr_fun fun n => by rw [norm_inner_symm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs'.summable, hs'.tsum_eq,
      hJd, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  refine ⟨hmeas, ?_⟩
  rw [hadj, hsum]
  refine lintegral_congr fun y => ?_
  rw [hJd, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- **E2 (Dirichlet form column identity)**:
`∑' n, ofReal (formNormSq ha (Φz (Sr e_n))) = ∫⁻ y in Ioi 0, ofReal (Sr.f y ^ 2 * formNormSq ha (j y))`. -/
theorem tsum_formNormSq_eq_lintegral_columns (ha : 0 < a) (Φz : 𝓗 →L[ℂ] 𝓗) (Sr : Mult)
    (hΦm : ∀ g, Φz g ∈ ouDomain ha)
    (hΦadj : ∀ g, ContinuousLinearMap.adjoint Φz g ∈ formDomain ha)
    (j : ℝ → 𝓗) (hjf : ∀ y, 0 ≤ y → j y ∈ formDomain ha)
    (hj : ∀ y, 0 ≤ y → ∀ g, conjRep ha (ContinuousLinearMap.adjoint Φz g) y = inner ℂ (j y) g) :
    ∑' n, ENNReal.ofReal (formNormSq ha (Φz ((Sr.op : 𝓗 →L[ℂ] 𝓗) (hermiteBasis ha n)))) =
      ∫⁻ y in Ioi 0, ENNReal.ofReal (Sr.f y ^ 2 * formNormSq ha (j y)) := by
  set b := hermiteBasis ha with hbd
  set A := Φz.comp (Sr.op : 𝓗 →L[ℂ] 𝓗) with hAd
  set J : ℝ → 𝓗 := fun y => ((Sr.f y : ℝ) : ℂ) • j y with hJd
  have hJ := adjoint_Sr_col ha Φz Sr hΦadj j hj
  -- Expand each `formNormSq ha (A (b n))` as a `tsum` in `ℝ≥0∞`
  have hexp : ∀ n : ℕ, ENNReal.ofReal (formNormSq ha (A (b n))) =
      ∑' m : ℕ, ENNReal.ofReal (2 * a * (m : ℝ)) *
        ENNReal.ofReal (‖inner ℂ (ContinuousLinearMap.adjoint A (b m)) (b n)‖ ^ 2) := by
    intro n
    have hmem : A (b n) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨A (b n), hΦm _⟩
    unfold formNormSq
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hmem]
    refine tsum_congr fun m => ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  simp_rw [show ∀ n, Φz ((Sr.op : 𝓗 →L[ℂ] 𝓗) (b n)) = A (b n) from fun _ => rfl, hexp]
  rw [tsum_comm]
  -- Evaluate the inner sum over `n` by Parseval, then rewrite via `conj_sq_integral`
  have hinner_m : ∀ m : ℕ,
      (∑' n, ENNReal.ofReal (2 * a * m) *
          ENNReal.ofReal (‖inner ℂ (ContinuousLinearMap.adjoint A (b m)) (b n)‖ ^ 2)) =
        ∫⁻ y in Ioi 0, ENNReal.ofReal (2 * a * m) * ENNReal.ofReal (‖inner ℂ (J y) (b m)‖ ^ 2) := by
    intro m
    rw [ENNReal.tsum_mul_left]
    have hs := parseval_hasSum' b (ContinuousLinearMap.adjoint A (b m))
    have hs' : HasSum (fun n => ‖inner ℂ (ContinuousLinearMap.adjoint A (b m)) (b n)‖ ^ 2)
        (‖ContinuousLinearMap.adjoint A (b m)‖ ^ 2) :=
      hs.congr_fun fun n => by rw [norm_inner_symm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs'.summable, hs'.tsum_eq]
    obtain ⟨hI, hE⟩ := conj_sq_integral (a := a) (ContinuousLinearMap.adjoint A (b m))
    have hae : (fun y => (Real.exp (-(a * y ^ 2) / 4) *
          ‖(ContinuousLinearMap.adjoint A (b m) : ℝ → ℂ) y‖) ^ 2)
        =ᵐ[volume.restrict (Ioi 0)] fun y => ‖inner ℂ (J y) (b m)‖ ^ 2 := by
      filter_upwards [hJ (b m)] with y hy
      rw [← hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [← hE, integral_congr_ae hae,
      ofReal_integral_eq_lintegral_ofReal (hI.congr hae) (ae_of_all _ fun _ => by positivity),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [hinner_m]
  -- Swap `∑' m` and `∫⁻ y` via `lintegral_tsum`
  have hm_m : ∀ m : ℕ, AEMeasurable
      (fun y => ENNReal.ofReal (2 * a * m) * ENNReal.ofReal (‖inner ℂ (J y) (b m)‖ ^ 2))
      (volume.restrict (Ioi 0)) := by
    intro m
    have h1 : AEStronglyMeasurable
        (fun y => (Real.exp (-(a * y ^ 2) / 4) : ℂ) *
          ((ContinuousLinearMap.adjoint A (b m) : 𝓗) : ℝ → ℂ) y)
        (volume.restrict (Ioi 0)) :=
      (Continuous.aestronglyMeasurable (by fun_prop)).mul
        (Lp_aestronglyMeasurable_restrict (a := a) _)
    refine ((h1.norm.aemeasurable.pow_const 2).ennreal_ofReal.const_mul
      (ENNReal.ofReal (2 * a * (m : ℝ)))).congr ?_
    filter_upwards [hJ (b m)] with y hy
    rw [hy]
  rw [← lintegral_tsum hm_m]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy0 : 0 ≤ y := le_of_lt hy
  have hterm : ∀ m : ℕ,
      ENNReal.ofReal (2 * a * m) * ENNReal.ofReal (‖inner ℂ (J y) (b m)‖ ^ 2) =
        ENNReal.ofReal (Sr.f y ^ 2) *
          ENNReal.ofReal (2 * a * m * ‖((hermiteBasis ha).repr (j y) : ℕ → ℂ) m‖ ^ 2) := by
    intro m
    rw [hJd, inner_smul_left, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, norm_inner_symm, ← HilbertBasis.repr_apply_apply,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1; ring
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left,
    ← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) (hjf y hy0),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  rfl

end HSColumnIdentities

end ThermoBlowup.BurnLowREnergy
