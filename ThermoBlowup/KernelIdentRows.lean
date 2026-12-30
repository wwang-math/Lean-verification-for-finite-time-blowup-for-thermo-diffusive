import ThermoBlowup.AgmonCor

/-!
# The kernels of the scalar resolvents and their rows and columns

Lemmas `greenV4:scalar`, `lowv4:kernels` and `pocketv4:kernels` bound the values, the rows and the columns of the kernel of
`√m Φ (√m)⁻¹`. The modules on these lemmas construct, for each operator `Φ`, the *row representer* `k_x` with
`√m(x)(Φg)^(x) = ⟨k_x, g⟩`, the *column representer* `j_y` with `√m(y)(Φ*g)^(y) = ⟨j_y, g⟩`, and the kernel
`K(x, y) = √m(x)ĵ_y(x)`. Here we prove in general that the three objects belong together (`RowCol.main`): `K` represents `Φ`
by an absolutely convergent integral, `K(x, ·)` is the conjugate of `√m k_x` almost everywhere, and the `L²` norms of the rows
and columns of `K` are `‖k_x‖` and `‖j_y‖`. With it the three lemmas are stated for the kernel functions themselves in
`KernelStated.lean`.
-/

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup.KernelId

open AgmonScalar

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- `K` is the kernel of `√m Φ (√m)⁻¹` on `[0, ∞)`: `√m(x)(Φg)^(x) = ∫_0^∞ K(x, y)√m(y)g(y)dy` for every `g ∈ L²(m)` and
every `x ≥ 0`, with an absolutely convergent integral. -/
def IsConjKernel (ha : 0 < a) (Φ : 𝓗 →L[ℂ] 𝓗) (K : ℝ → ℝ → ℂ) : Prop :=
  ∀ x, 0 ≤ x → ∀ g : 𝓗,
    IntegrableOn (fun y => K x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y)) (Ioi 0) ∧
    conjRep ha (Φ g) x = ∫ y in Ioi 0, K x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y)

/-- The row and column representers of an operator whose range and whose adjoint's range lie in the form domain, with a
uniform bound of the kernel values. -/
structure RowCol (ha : 0 < a) (Φ : 𝓗 →L[ℂ] 𝓗) (row col : ℝ → 𝓗) (B : ℝ) : Prop where
  mem : ∀ g, Φ g ∈ formDomain ha
  adj : ∀ g, ContinuousLinearMap.adjoint Φ g ∈ formDomain ha
  row_spec : ∀ x, 0 ≤ x → ∀ g, conjRep ha (Φ g) x = inner ℂ (row x) g
  col_mem : ∀ y, 0 ≤ y → col y ∈ formDomain ha
  col_spec : ∀ y, 0 ≤ y → ∀ g, conjRep ha (ContinuousLinearMap.adjoint Φ g) y = inner ℂ (col y) g
  bound : ∀ y, 0 ≤ y → ∀ x, 0 ≤ x → ‖conjRep ha (col y) x‖ ≤ B

namespace RowCol

lemma avg_le {ha : 0 < a} {Φ : 𝓗 →L[ℂ] 𝓗} {row col : ℝ → 𝓗} {B : ℝ}
    (h : RowCol ha Φ row col B) {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hε : 0 < ε) :
    ‖inner ℂ (avgLp ha hx hε) (col y)‖ ≤ B := by
  rw [inner_avgLp ha hx hε (h.col_mem y hy), norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  have hb : ‖∫ t in x..x + ε, conjRep ha (col y) t‖ ≤ B * |x + ε - x| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le (by linarith)] at ht
    exact h.bound y hy t (hx.trans ht.1.le)
  rw [show x + ε - x = ε by ring, abs_of_pos hε] at hb
  calc ε⁻¹ * ‖∫ t in x..x + ε, conjRep ha (col y) t‖ ≤ ε⁻¹ * (B * ε) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = B := by field_simp

lemma aesm_avg {ha : 0 < a} {Φ : 𝓗 →L[ℂ] 𝓗} {row col : ℝ → 𝓗} {B : ℝ}
    (h : RowCol ha Φ row col B) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    AEStronglyMeasurable (fun y => inner ℂ (avgLp ha hx (epsN_pos n)) (col y)) (volume.restrict (Ioi 0)) := by
  have hcont : ContinuousOn (conjRep ha (ContinuousLinearMap.adjoint Φ (avgLp ha hx (epsN_pos n)))) (Ioi 0) :=
    (conjRep_continuousOn ha (h.adj _)).mono Ioi_subset_Ici_self
  refine (Complex.continuous_conj.comp_aestronglyMeasurable (hcont.aestronglyMeasurable measurableSet_Ioi)).congr
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_))
  show conj (conjRep ha (ContinuousLinearMap.adjoint Φ (avgLp ha hx (epsN_pos n))) y) =
    inner ℂ (avgLp ha hx (epsN_pos n)) (col y)
  rw [h.col_spec y (le_of_lt hy), inner_conj_symm]

lemma tendsto_avg {ha : 0 < a} {Φ : 𝓗 →L[ℂ] 𝓗} {row col : ℝ → 𝓗} {B : ℝ}
    (h : RowCol ha Φ row col B) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun n => inner ℂ (avgLp ha hx (epsN_pos n)) (col y)) atTop (𝓝 (conjRep ha (col y) x)) :=
  tendsto_inner_avg ha hx (h.col_mem y hy)

/-- The kernel rows are measurable. -/
lemma aesm_row {ha : 0 < a} {Φ : 𝓗 →L[ℂ] 𝓗} {row col : ℝ → 𝓗} {B : ℝ}
    (h : RowCol ha Φ row col B) {x : ℝ} (hx : 0 ≤ x) :
    AEStronglyMeasurable (fun y => conjRep ha (col y) x) (volume.restrict (Ioi 0)) :=
  aestronglyMeasurable_of_tendsto_ae atTop (fun n => h.aesm_avg hx n)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun _ hy => h.tendsto_avg hx (le_of_lt hy)))

lemma aesm_sqrtm (g : 𝓗) :
    AEStronglyMeasurable (fun y => (Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y) (volume.restrict (Ioi 0)) :=
  (by fun_prop : Continuous fun y : ℝ => ((Real.exp (-(a * y ^ 2) / 4) : ℝ) : ℂ)).aestronglyMeasurable.mul
    ((Lp.aestronglyMeasurable g).mono_ac (ouMeasure_ac a))

/-- The representation of the row for inputs `g` with `√m g ∈ L¹(0, ∞)`. -/
lemma repr_of_integrable {ha : 0 < a} {Φ : 𝓗 →L[ℂ] 𝓗} {row col : ℝ → 𝓗} {B : ℝ}
    (h : RowCol ha Φ row col B) {x : ℝ} (hx : 0 ≤ x) (g : 𝓗)
    (hg : IntegrableOn (fun y => (Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y) (Ioi 0)) :
    inner ℂ (row x) g = ∫ y in Ioi 0, conjRep ha (col y) x * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y) := by
  have h1 : Tendsto (fun n => inner ℂ (avgLp ha hx (epsN_pos n)) (Φ g)) atTop (𝓝 (inner ℂ (row x) g)) := by
    rw [← h.row_spec x hx g]
    exact tendsto_inner_avg ha hx (h.mem g)
  have h2 : ∀ n, inner ℂ (avgLp ha hx (epsN_pos n)) (Φ g) =
      ∫ y in Ioi 0, inner ℂ (avgLp ha hx (epsN_pos n)) (col y) * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y) := by
    intro n
    rw [← ContinuousLinearMap.adjoint_inner_left, inner_eq_integral_conjRep ha (h.adj _) g]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    show conj (conjRep ha (ContinuousLinearMap.adjoint Φ (avgLp ha hx (epsN_pos n))) y) *
        ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y) =
      inner ℂ (avgLp ha hx (epsN_pos n)) (col y) * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y)
    rw [h.col_spec y (le_of_lt hy), inner_conj_symm]
  have h3 : Tendsto (fun n => ∫ y in Ioi 0, inner ℂ (avgLp ha hx (epsN_pos n)) (col y) *
      ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y)) atTop
      (𝓝 (∫ y in Ioi 0, conjRep ha (col y) x * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y))) := by
    refine tendsto_integral_of_dominated_convergence (fun y => B * ‖(Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y‖)
      (fun n => (h.aesm_avg hx n).mul (aesm_sqrtm g)) (hg.norm.const_mul B) (fun n => ?_) ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h.avg_le hx (le_of_lt hy) (epsN_pos n)) (norm_nonneg _)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_)
      exact (h.tendsto_avg hx (le_of_lt hy)).mul_const _
  exact tendsto_nhds_unique (h1.congr h2) h3

/-- The truncation `1_{(0, N]}g`. -/
noncomputable def trunc (N : ℕ) (g : 𝓗) : 𝓗 :=
  ((Lp.memLp g).indicator (measurableSet_Ioc (a := (0 : ℝ)) (b := N)).nullMeasurableSet).toLp _

lemma trunc_ae (N : ℕ) (g : 𝓗) :
    ∀ᵐ y ∂(ouMeasure a), (trunc N g : ℝ → ℂ) y = (Ioc (0 : ℝ) N).indicator (g : ℝ → ℂ) y :=
  ((Lp.memLp g).indicator (measurableSet_Ioc (a := (0 : ℝ)) (b := N)).nullMeasurableSet).coeFn_toLp

lemma trunc_integrable (ha : 0 < a) (N : ℕ) (g : 𝓗) :
    IntegrableOn (fun y => (Real.exp (-(a * y ^ 2) / 4) : ℂ) * (trunc N g : ℝ → ℂ) y) (Ioi 0) := by
  have h1 : IntegrableOn (fun y => (Ioc (0 : ℝ) N).indicator (fun _ => (1 : ℝ)) y + ouW a y * ‖g y‖ ^ 2) (Ioi 0) := by
    have h0 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc (0 : ℝ) N) (volume.restrict (Ioi 0)) := by
      refine integrableOn_const (ne_of_lt ?_)
      rw [Measure.restrict_apply measurableSet_Ioc]
      exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Ioc_lt_top
    exact Integrable.add ((integrable_indicator_iff measurableSet_Ioc).mpr h0) (integrableOn_sq_of_memLp ha (Lp.memLp g))
  refine h1.mono' (aesm_sqrtm _) ?_
  filter_upwards [(ouMeasure_ac a).ae_le (trunc_ae N g)] with y hy
  rw [show (trunc N g : ℝ → ℂ) y = _ from hy]
  have hsq := norm_sqrtm_mul_sq a y (g y)
  have h0 : 0 ≤ ouW a y * ‖g y‖ ^ 2 := mul_nonneg (ouW_pos a y).le (sq_nonneg _)
  by_cases hm : y ∈ Ioc (0 : ℝ) N
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, ← hsq]
    nlinarith [sq_nonneg (‖(Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y‖ - 1), norm_nonneg ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y)]
  · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero, norm_zero, zero_add]
    exact h0

/-- **The rows of the kernel**: `k_x(y) = e^{ay²/4}conj K(x, y)` for almost every `y`. -/
lemma row_ae_eq {ha : 0 < a} {Φ : 𝓗 →L[ℂ] 𝓗} {row col : ℝ → 𝓗} {B : ℝ}
    (h : RowCol ha Φ row col B) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ y ∂(ouMeasure a), (row x : ℝ → ℂ) y = (Real.exp (a * y ^ 2 / 4) : ℂ) * conj (conjRep ha (col y) x) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h.bound 0 le_rfl 0 le_rfl)
  have hfin := isFiniteMeasure_ouMeasure ha
  have hKm : AEStronglyMeasurable (fun y => conjRep ha (col y) x) (ouMeasure a) := (h.aesm_row hx).mono_ac (ouMeasure_ac' a)
  have hm : AEStronglyMeasurable (fun y => (Real.exp (a * y ^ 2 / 4) : ℂ) * conj (conjRep ha (col y) x)) (ouMeasure a) :=
    (by fun_prop : Continuous fun y : ℝ => ((Real.exp (a * y ^ 2 / 4) : ℝ) : ℂ)).aestronglyMeasurable.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable hKm)
  have key : ∀ N : ℕ, ∀ᵐ y ∂(ouMeasure a), y ∈ Ioc (0 : ℝ) N →
      (row x : ℝ → ℂ) y = (Real.exp (a * y ^ 2 / 4) : ℂ) * conj (conjRep ha (col y) x) := by
    intro N
    have hL : MemLp ((Ioc (0 : ℝ) N).indicator
        (fun y => (Real.exp (a * y ^ 2 / 4) : ℂ) * conj (conjRep ha (col y) x))) 2 (ouMeasure a) := by
      refine MemLp.of_bound (hm.indicator measurableSet_Ioc) (Real.exp (a * N ^ 2 / 4) * B) (ae_of_all _ fun y => ?_)
      by_cases hy : y ∈ Ioc (0 : ℝ) N
      · rw [Set.indicator_of_mem hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          Complex.norm_conj]
        refine mul_le_mul (Real.exp_le_exp.mpr ?_) (h.bound y hy.1.le x hx) (norm_nonneg _) (Real.exp_pos _).le
        have h1 : y ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hy.1.le hy.2 2
        have h2 := mul_le_mul_of_nonneg_left h1 ha.le
        linarith
      · rw [Set.indicator_of_notMem hy, norm_zero]; positivity
    have e : trunc N (row x) = hL.toLp _ := by
      refine ext_inner_right ℂ fun g => ?_
      have e1 : inner ℂ (trunc N (row x)) g = inner ℂ (row x) (trunc N g) := by
        rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [trunc_ae N (row x), trunc_ae N g] with y h1 h2
        rw [h1, h2]
        by_cases hy : y ∈ Ioc (0 : ℝ) N
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, inner_zero_left, inner_zero_right]
      rw [e1, h.repr_of_integrable hx _ (trunc_integrable ha N g), MeasureTheory.L2.inner_def, integral_ouMeasure]
      refine integral_congr_ae ?_
      filter_upwards [(ouMeasure_ac a).ae_le hL.coeFn_toLp, (ouMeasure_ac a).ae_le (trunc_ae N g)] with y hy h2
      rw [hy, show (trunc N g : ℝ → ℂ) y = _ from h2]
      by_cases hy' : y ∈ Ioc (0 : ℝ) N
      · rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy', RCLike.inner_apply', map_mul, Complex.conj_ofReal,
          Complex.conj_conj, Complex.real_smul]
        have e2 : ouW a y * Real.exp (a * y ^ 2 / 4) = Real.exp (-(a * y ^ 2) / 4) := by
          unfold ouW; rw [← Real.exp_add]; ring_nf
        rw [← e2]
        push_cast
        ring
      · rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy', inner_zero_left, mul_zero, mul_zero, smul_zero]
    have h1 := trunc_ae N (row x)
    rw [e] at h1
    filter_upwards [h1, hL.coeFn_toLp] with y h2 h3 hy
    rw [h3, Set.indicator_of_mem hy, Set.indicator_of_mem hy] at h2
    exact h2.symm
  have hpos : ∀ᵐ y ∂(ouMeasure a), y ∈ Ioi (0 : ℝ) :=
    (ouMeasure_ac' a).ae_le (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [ae_all_iff.mpr key, hpos] with y h1 h2
  obtain ⟨N, hN⟩ := exists_nat_ge y
  exact h1 N ⟨h2, hN⟩

/-- `‖k_x(y)‖² = e^{ay²/2}‖K(x, y)‖²` for almost every `y`. -/
lemma row_norm_sq_ae {ha : 0 < a} {Φ : 𝓗 →L[ℂ] 𝓗} {row col : ℝ → 𝓗} {B : ℝ}
    (h : RowCol ha Φ row col B) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ t ∂(ouMeasure a), ‖(row x : ℝ → ℂ) t‖ ^ 2 = Real.exp (a * t ^ 2 / 2) * ‖conjRep ha (col t) x‖ ^ 2 := by
  filter_upwards [h.row_ae_eq hx] with t ht
  rw [ht, norm_ofReal_mul_sq, Complex.norm_conj, exp_sq, show 2 * (a * t ^ 2 / 4) = a * t ^ 2 / 2 by ring]

/-- `‖j_y(t)‖² = e^{at²/2}‖K(t, y)‖²` for almost every `t`. -/
lemma col_norm_sq_ae {ha : 0 < a} {Φ : 𝓗 →L[ℂ] 𝓗} {row col : ℝ → 𝓗} {B : ℝ}
    (h : RowCol ha Φ row col B) {y : ℝ} (hy : 0 ≤ y) :
    ∀ᵐ t ∂(ouMeasure a), ‖(col y : ℝ → ℂ) t‖ ^ 2 = Real.exp (a * t ^ 2 / 2) * ‖conjRep ha (col y) t‖ ^ 2 := by
  obtain ⟨-, hae, -⟩ := ouRep_spec ha (h.col_mem y hy)
  filter_upwards [hae] with t ht
  rw [ht]
  show ‖ouRep ha (col y) t‖ ^ 2 = Real.exp (a * t ^ 2 / 2) * ‖(Real.exp (-(a * t ^ 2) / 4) : ℂ) * ouRep ha (col y) t‖ ^ 2
  rw [norm_ofReal_mul_sq, ← mul_assoc, exp_sq, ← Real.exp_add,
    show a * t ^ 2 / 2 + 2 * (-(a * t ^ 2) / 4) = 0 by ring, Real.exp_zero, one_mul]

lemma norm_sq_transfer (ha : 0 < a) (u : 𝓗) {f : ℝ → ℂ}
    (hu : ∀ᵐ t ∂(ouMeasure a), ‖(u : ℝ → ℂ) t‖ ^ 2 = Real.exp (a * t ^ 2 / 2) * ‖f t‖ ^ 2) :
    IntegrableOn (fun t => ‖f t‖ ^ 2) (Ioi 0) ∧ ∫ t in Ioi 0, ‖f t‖ ^ 2 = ‖u‖ ^ 2 := by
  have hi : Integrable (fun t => (1 : ℝ) * ‖(u : ℝ → ℂ) t‖ ^ 2) (ouMeasure a) := by
    simpa using integrable_sq_of_memLp (Lp.memLp u)
  obtain ⟨h1, h2⟩ := transfer_sq (W := fun _ => (1 : ℝ)) ha hu hi
  simp only [one_mul] at h1 h2
  exact ⟨h1, by rw [← h2, norm_sq_eq_integral]⟩

/-- **The kernel, its rows and its columns**: `K(x, y) = √m(x)ĵ_y(x)` is the kernel of `√m Φ (√m)⁻¹`, and
`∫_0^∞|K(x, y)|²dy = ‖k_x‖²`, `∫_0^∞|K(x, y)|²dx = ‖j_y‖²`. -/
theorem main {ha : 0 < a} {Φ : 𝓗 →L[ℂ] 𝓗} {row col : ℝ → 𝓗} {B : ℝ}
    (h : RowCol ha Φ row col B) :
    IsConjKernel ha Φ (fun x y => conjRep ha (col y) x) ∧
    (∀ x, 0 ≤ x → IntegrableOn (fun y => ‖conjRep ha (col y) x‖ ^ 2) (Ioi 0) ∧
      ∫ y in Ioi 0, ‖conjRep ha (col y) x‖ ^ 2 = ‖row x‖ ^ 2) ∧
    ∀ y, 0 ≤ y → IntegrableOn (fun x => ‖conjRep ha (col y) x‖ ^ 2) (Ioi 0) ∧
      ∫ x in Ioi 0, ‖conjRep ha (col y) x‖ ^ 2 = ‖col y‖ ^ 2 := by
  have hr := fun x (hx : 0 ≤ x) => norm_sq_transfer ha (row x) (h.row_norm_sq_ae hx)
  refine ⟨fun x hx g => ⟨?_, ?_⟩, hr, fun y hy => norm_sq_transfer ha (col y) (h.col_norm_sq_ae hy)⟩
  · refine ((hr x hx).1.add (integrableOn_sq_of_memLp ha (Lp.memLp g))).mono' ((h.aesm_row hx).mul (aesm_sqrtm g))
      (ae_of_all _ fun y => ?_)
    rw [norm_mul]
    have h1 := mul_le_sq_add_sq ‖conjRep ha (col y) x‖ ‖(Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y‖
    rw [norm_sqrtm_mul_sq] at h1
    exact h1
  · rw [h.row_spec x hx g, MeasureTheory.L2.inner_def, integral_ouMeasure]
    refine integral_congr_ae ?_
    filter_upwards [(ouMeasure_ac a).ae_le (h.row_ae_eq hx)] with y hy
    rw [show (row x : ℝ → ℂ) y = _ from hy, RCLike.inner_apply', map_mul, Complex.conj_ofReal, Complex.conj_conj,
      Complex.real_smul]
    have e2 : ouW a y * Real.exp (a * y ^ 2 / 4) = Real.exp (-(a * y ^ 2) / 4) := by
      unfold ouW; rw [← Real.exp_add]; ring_nf
    rw [← e2]
    push_cast
    ring

end RowCol

end ThermoBlowup.KernelId
