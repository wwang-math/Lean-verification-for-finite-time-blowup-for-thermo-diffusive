/-
# The Hermite Hilbert basis of the Neumann Gaussian space

`𝓗 = L²((0, ∞), m dx)`, `m = e^{-ax²/2}` (the space of Sections `framev4`, `fuelv4`, `highv4`),
is realized as `Lp ℂ 2 (ouMeasure a)`. The normalized even Hermite functions
`hₙ(x) = He₂ₙ(√ax)/cₙ`, `cₙ² = (2n)!√(2π)/(2√a)`, belong to it, are orthonormal, and their span
has trivial orthogonal complement (by `hermite_even_complete` applied to the real and imaginary
parts), so they form a Hilbert basis (`hermiteBasis`).
-/
import ThermoBlowup.OUHermite
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space

open Polynomial Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace ThermoBlowup

/-- The Gaussian weight `m(x) = e^{-ax²/2}`. -/
noncomputable def ouW (a x : ℝ) : ℝ := Real.exp (-(a * x ^ 2 / 2))

lemma ouW_pos (a x : ℝ) : 0 < ouW a x := Real.exp_pos _

lemma continuous_ouW (a : ℝ) : Continuous (ouW a) := by unfold ouW; fun_prop

/-- The Neumann Gaussian measure `m dx` on `(0, ∞)`. -/
noncomputable def ouMeasure (a : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (ouW a x))

lemma measurable_ouDensity (a : ℝ) : Measurable (fun x => ENNReal.ofReal (ouW a x)) :=
  (continuous_ouW a).measurable.ennreal_ofReal

/-- Integrals against `m dx` on `(0, ∞)`. -/
lemma integral_ouMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ)
    (g : ℝ → E) : ∫ x, g x ∂(ouMeasure a) = ∫ x in Ioi 0, ouW a x • g x := by
  unfold ouMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_ouDensity a)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [ENNReal.toReal_ofReal (ouW_pos a x).le]

/-- `m dx` and Lebesgue measure on `(0, ∞)` have the same null sets. -/
lemma ouMeasure_ac (a : ℝ) : volume.restrict (Ioi 0) ≪ ouMeasure a :=
  withDensity_absolutelyContinuous' (measurable_ouDensity a).aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (ouW_pos a x)).ne')

lemma ouMeasure_ac' (a : ℝ) : ouMeasure a ≪ volume.restrict (Ioi 0) :=
  withDensity_absolutelyContinuous _ _

/-- The normalization `cₙ = √((2n)!√(2π)/(2√a))`. -/
noncomputable def hermC (a : ℝ) (n : ℕ) : ℝ := √((2 * n).factorial * √(2 * π) / (2 * √a))

lemma hermC_sq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    hermC a n ^ 2 = (2 * n).factorial * √(2 * π) / (2 * √a) := by
  unfold hermC
  have : (0 : ℝ) < (2 * n).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [Real.sq_sqrt (by positivity)]

lemma hermC_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < hermC a n := by
  unfold hermC
  have : (0 : ℝ) < (2 * n).factorial := by exact_mod_cast Nat.factorial_pos _
  have : 0 < √a := Real.sqrt_pos.mpr ha
  apply Real.sqrt_pos.mpr; positivity

/-- The normalized even Hermite functions `hₙ(x) = He₂ₙ(√ax)/cₙ`. -/
noncomputable def hermFun (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  aeval (√a * x) (hermite (2 * n)) / hermC a n

lemma continuous_hermFun (a : ℝ) (n : ℕ) : Continuous (hermFun a n) := by
  unfold hermFun
  exact ((Polynomial.continuous_aeval (hermite (2 * n))).comp (by fun_prop)).div_const _

/-- **Orthonormality of `hₙ` in `L²((0,∞), m)`**. -/
theorem integral_hermFun_mul {a : ℝ} (ha : 0 < a) (m n : ℕ) :
    ∫ x in Ioi 0, ouW a x * (hermFun a m x * hermFun a n x) = if m = n then 1 else 0 := by
  have hcm := hermC_pos ha m
  have hcn := hermC_pos ha n
  have e : ∀ x, ouW a x * (hermFun a m x * hermFun a n x) =
      (hermC a m * hermC a n)⁻¹ * (aeval (√a * x) (hermite (2 * m)) *
        aeval (√a * x) (hermite (2 * n)) * Real.exp (-(a * x ^ 2 / 2))) := by
    intro x; unfold hermFun ouW; field_simp
  simp_rw [e]
  rw [integral_const_mul]
  split_ifs with hmn
  · subst hmn
    have h := hermite_even_norm_Ioi ha m
    have e2 : ∀ x, aeval (√a * x) (hermite (2 * m)) * aeval (√a * x) (hermite (2 * m)) *
        Real.exp (-(a * x ^ 2 / 2)) =
        aeval (√a * x) (hermite (2 * m)) ^ 2 * Real.exp (-(a * x ^ 2 / 2)) := by
      intro x; ring
    simp_rw [e2]
    rw [h, ← hermC_sq ha m]
    field_simp
  · rw [hermite_even_orthogonal_Ioi ha hmn, mul_zero]

/-- `hₙ ∈ L²((0,∞), m)`. -/
lemma memLp_hermFun {a : ℝ} (ha : 0 < a) (n : ℕ) :
    MemLp (fun x => (hermFun a n x : ℂ)) 2 (ouMeasure a) := by
  have hm : AEStronglyMeasurable (fun x => (hermFun a n x : ℂ)) (ouMeasure a) :=
    (Complex.continuous_ofReal.comp (continuous_hermFun a n)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  have e : (fun x => ‖(hermFun a n x : ℂ)‖ ^ 2) = fun x => hermFun a n x ^ 2 := by
    funext x; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [e]
  unfold ouMeasure
  rw [integrable_withDensity_iff (measurable_ouDensity a)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  have hF : Integrable (fun t : ℝ => aeval t (hermite (2 * n)) ^ 2 * Real.exp (-(t ^ 2 / 2))) := by
    have := integrable_aeval_gamma (hermite (2 * n) ^ 2)
    refine this.congr (ae_of_all _ fun t => ?_)
    simp [map_pow]
  have hF' := hF.comp_mul_left' (R := √a) (Real.sqrt_pos.mpr ha).ne'
  refine (hF'.div_const (hermC a n ^ 2)).integrableOn.congr_fun (fun x _ => ?_) measurableSet_Ioi
  have hc := hermC_pos ha n
  simp only [ENNReal.toReal_ofReal (ouW_pos a x).le]
  unfold hermFun ouW
  rw [gauss_scale ha.le]
  field_simp

/-- The Hermite functions as elements of `𝓗 = L²((0,∞), m)`. -/
noncomputable def hermLp {a : ℝ} (ha : 0 < a) (n : ℕ) : Lp ℂ 2 (ouMeasure a) :=
  (memLp_hermFun ha n).toLp _

/-- **Orthonormality** of the Hermite functions in `𝓗`. -/
theorem orthonormal_hermLp {a : ℝ} (ha : 0 < a) : Orthonormal ℂ (hermLp ha) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def]
  have h1 := (memLp_hermFun ha m).coeFn_toLp
  have h2 := (memLp_hermFun ha n).coeFn_toLp
  have e : ∫ x, inner ℂ ((hermLp ha m : ℝ → ℂ) x) ((hermLp ha n : ℝ → ℂ) x) ∂(ouMeasure a) =
      ∫ x, ((ouW a x * (hermFun a m x * hermFun a n x) / ouW a x : ℝ) : ℂ) ∂(ouMeasure a) := by
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [hermLp] at hx1 hx2 ⊢
    rw [hx1, hx2, RCLike.inner_apply, Complex.conj_ofReal]
    have h0 : (ouW a x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a x).ne'
    push_cast
    field_simp
  rw [e, integral_complex_ofReal, integral_ouMeasure]
  have e2 : ∫ x in Ioi 0, ouW a x • (ouW a x * (hermFun a m x * hermFun a n x) / ouW a x) =
      ∫ x in Ioi 0, ouW a x * (hermFun a m x * hermFun a n x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    have := ouW_pos a x
    simp only [smul_eq_mul]; field_simp
  rw [e2, integral_hermFun_mul ha]
  split_ifs <;> simp

set_option maxHeartbeats 4000000 in
/-- A real measurable `G` with `∫ G² dμ < ∞` (`μ = m dx` on `(0,∞)`) and `∫ G hₙ dμ = 0` for every
`n` vanishes `μ`-almost everywhere. -/
lemma real_eq_zero_of_orth {a : ℝ} (ha : 0 < a) {G : ℝ → ℝ} (hGm : Measurable G)
    (hG2 : Integrable (fun x => G x ^ 2) (ouMeasure a))
    (horth : ∀ n, ∫ x, G x * hermFun a n x ∂(ouMeasure a) = 0) :
    G =ᵐ[ouMeasure a] 0 := by
  have hG2' : IntegrableOn (fun x => G x ^ 2 * Real.exp (-(a * x ^ 2 / 2))) (Ioi 0) := by
    unfold ouMeasure at hG2
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)] at hG2
    have h3 : IntegrableOn (fun x => G x ^ 2 * (ENNReal.ofReal (ouW a x)).toReal) (Ioi 0) := hG2
    refine h3.congr_fun (fun x _ => ?_) measurableSet_Ioi
    show G x ^ 2 * (ENNReal.ofReal (ouW a x)).toReal = G x ^ 2 * Real.exp (-(a * x ^ 2 / 2))
    rw [ENNReal.toReal_ofReal (ouW_pos a x).le]; rfl
  have horth' : ∀ n, ∫ x in Ioi 0, G x * aeval (√a * x) (hermite (2 * n)) *
      Real.exp (-(a * x ^ 2 / 2)) = 0 := by
    intro n
    have h := horth n
    rw [integral_ouMeasure] at h
    have hc := hermC_pos ha n
    have e : ∀ x, G x * aeval (√a * x) (hermite (2 * n)) * Real.exp (-(a * x ^ 2 / 2)) =
        hermC a n * (ouW a x • (G x * hermFun a n x)) := by
      intro x; unfold hermFun ouW; simp only [smul_eq_mul]; field_simp
    simp_rw [e]
    rw [integral_const_mul, h, mul_zero]
  have h := hermite_even_complete ha hGm hG2' horth'
  exact (ouMeasure_ac' a).ae_le h

set_option maxHeartbeats 8000000 in
/-- **Completeness of the Hermite functions in `𝓗`**: the span of `hₙ` has trivial orthogonal
complement. -/
theorem hermLp_orthogonal_eq_bot {a : ℝ} (ha : 0 < a) :
    (Submodule.span ℂ (Set.range (hermLp ha)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have horth : ∀ n, inner ℂ (hermLp ha n) f = 0 := fun n =>
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self n)) hf
  -- a strongly measurable representative of `f`
  set F : ℝ → ℂ := (Lp.aestronglyMeasurable f).mk (f : ℝ → ℂ) with hFdef
  have hFm : StronglyMeasurable F := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hfF : (f : ℝ → ℂ) =ᵐ[ouMeasure a] F := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hFL : MemLp F 2 (ouMeasure a) := (Lp.memLp f).ae_eq hfF
  have hF2 : Integrable (fun x => ‖F x‖ ^ 2) (ouMeasure a) :=
    (memLp_two_iff_integrable_sq_norm hFm.aestronglyMeasurable).mp hFL
  -- `∫ F hₙ dμ = 0`
  have hint : ∀ n, ∫ x, F x * (hermFun a n x : ℂ) ∂(ouMeasure a) = 0 := by
    intro n
    have h := horth n
    rw [L2.inner_def] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_hermFun ha n).coeFn_toLp, hfF] with x hx1 hx2
    simp only [hermLp] at hx1 ⊢
    rw [hx1, ← hx2, RCLike.inner_apply, Complex.conj_ofReal]
  -- integrability of `F hₙ`
  have hFh : ∀ n, Integrable (fun x => F x * (hermFun a n x : ℂ)) (ouMeasure a) := by
    intro n
    have h := hFL.integrable_mul (memLp_hermFun ha n)
    exact h
  -- real and imaginary parts
  have hre : (fun x => (F x).re) =ᵐ[ouMeasure a] 0 := by
    refine real_eq_zero_of_orth ha (Complex.measurable_re.comp hFm.measurable) ?_ ?_
    · refine hF2.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := Complex.abs_re_le_norm (F x)
      have h2 : |(F x).re| ^ 2 ≤ ‖F x‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs] at h2
    · intro n
      have h2 : ∫ x, (F x * (hermFun a n x : ℂ)).re ∂(ouMeasure a) =
          (∫ x, F x * (hermFun a n x : ℂ) ∂(ouMeasure a)).re := integral_re (hFh n)
      rw [hint n] at h2
      simpa using h2
  have him : (fun x => (F x).im) =ᵐ[ouMeasure a] 0 := by
    refine real_eq_zero_of_orth ha (Complex.measurable_im.comp hFm.measurable) ?_ ?_
    · refine hF2.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := Complex.abs_im_le_norm (F x)
      have h2 : |(F x).im| ^ 2 ≤ ‖F x‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs] at h2
    · intro n
      have h2 : ∫ x, (F x * (hermFun a n x : ℂ)).im ∂(ouMeasure a) =
          (∫ x, F x * (hermFun a n x : ℂ) ∂(ouMeasure a)).im := integral_im (hFh n)
      rw [hint n] at h2
      simpa using h2
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hfF, hre, him] with x hx hx1 hx2
  rw [hx]
  exact Complex.ext hx1 hx2

/-- **The Hermite Hilbert basis** `(hₙ)` of `𝓗 = L²((0, ∞), e^{-ax²/2}dx)`. -/
noncomputable def hermiteBasis {a : ℝ} (ha : 0 < a) : HilbertBasis ℕ ℂ (Lp ℂ 2 (ouMeasure a)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_hermLp ha) (hermLp_orthogonal_eq_bot ha)

/-- The basis vectors are the normalized even Hermite functions. -/
theorem hermiteBasis_apply {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (hermiteBasis ha n : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (hermFun a n x : ℂ) := by
  rw [hermiteBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (memLp_hermFun ha n).coeFn_toLp

end ThermoBlowup
