/-
# Task B, part 2: classical functions on the half-line and the weak form of the scalar operator

The Agmon method tests the equation `(z - T)u = f` with `e^{2φ}u`, which is not in the operator
domain. This file provides the function-level calculus for it, in the Gaussian space
`𝓗 = L²((0, ∞), m dx)`, `m = e^{-ax²/2}`.

* `Nice a f f'`: `f` is continuous on `[0, ∞)`, differentiable on `(0, ∞)` with a derivative `f'`
  continuous on `[0, ∞)`, and `f, f', xf ∈ L²(m)`. Representatives of the Hermite domain are nice
  (`nice_ouRep`), and nice functions are stable under multiplication by bounded `C¹` weights with
  bounded derivative (`Nice.mul_weight`).
* `Nice.moment_identity`: `∫m x·2Re(f̄f') = a∫m x²|f|² - ∫m|f|²` (integration by parts of
  `(m x|f|²)'`, no boundary terms).
* `Nice.conj_energy`: for the conjugated function `F = √m f`,
  `∫_0^∞|F'|² = ∫m|f'|² + (a/2)∫m|f|² - (a²/4)∫m x²|f|²`.
* `Nice.sobolev`: `|√m(x)f(x)|⁴ ≤ 4‖f‖²(‖f'‖² + (a/2)‖f‖²)` for `x ≥ 0` (the half-line Sobolev
  inequality behind `agmonv4:point`).
* `Nice.hermite_ibp`: `∫m f'hₙ' = 2an∫m f hₙ`.
* `inner_ouGen_weak`: for `u` in the Hermite domain and `w` nice, `⟨w, 𝒜₁u⟩ = -⟨w', û'⟩`
  (through the Hermite expansion and the `L²` convergence of `∑cₖhₖ'` to `û'`).
* `inner_commonOp_weak`: the weak form of `T = ν𝒜₁ - (1 - ν)a x∂ + M_V` against a nice `w`.
-/
import ThermoBlowup.AgmonScalar

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup.AgmonScalar

section NiceFun

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- A classical function on the half-line: `f` continuous on `[0, ∞)`, differentiable on
`(0, ∞)` with derivative `f'` continuous on `[0, ∞)`, and `f, f', xf ∈ L²(m)`. -/
structure Nice (a : ℝ) (f f' : ℝ → ℂ) : Prop where
  cont : ContinuousOn f (Ici 0)
  contD : ContinuousOn f' (Ici 0)
  deriv : ∀ x, 0 < x → HasDerivAt f (f' x) x
  memL : MemLp f 2 (ouMeasure a)
  memD : MemLp f' 2 (ouMeasure a)
  memX : MemLp (fun x : ℝ => (x : ℂ) * f x) 2 (ouMeasure a)

lemma integrable_sq_of_memLp {g : ℝ → ℂ} (hg : MemLp g 2 (ouMeasure a)) :
    Integrable (fun x => ‖g x‖ ^ 2) (ouMeasure a) :=
  (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg

lemma integrableOn_sq_of_memLp (ha : 0 < a) {g : ℝ → ℂ} (hg : MemLp g 2 (ouMeasure a)) :
    IntegrableOn (fun x => ouW a x * ‖g x‖ ^ 2) (Ioi 0) :=
  integrableOn_ouW_mul ha (integrable_sq_of_memLp hg)

lemma norm_ofReal_mul_sq (t : ℝ) (z : ℂ) : ‖(t : ℂ) * z‖ ^ 2 = t ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- `∫ g dm < ∞` gives the integrability of `m g` on `(0, ∞)` (complex version). -/
lemma integrableOn_ouW_mul_complex (ha : 0 < a) {g : ℝ → ℂ} (hg : Integrable g (ouMeasure a)) :
    IntegrableOn (fun x => (ouW a x : ℂ) * g x) (Ioi 0) := by
  have h1 := integrableOn_ouW_mul ha hg.norm
  refine Integrable.mono' h1 ?_ (Eventually.of_forall fun x => ?_)
  · exact ((Complex.continuous_ofReal.comp (continuous_ouW a)).aestronglyMeasurable).mul
      (hg.aestronglyMeasurable.mono_ac (ouMeasure_ac a))
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ouW_pos a x)]

/-- The real inner product on `ℂ` as a real part. -/
lemma real_inner_eq (w z : ℂ) : inner ℝ w z = (conj w * z).re := by
  rw [Complex.inner, mul_comm]

/-- `|⟨w, z⟩_ℝ| ≤ ‖w‖‖z‖`. -/
lemma abs_real_inner_le (w z : ℂ) : |inner ℝ w z| ≤ ‖w‖ * ‖z‖ := abs_real_inner_le_norm w z

namespace Nice

variable {f f' : ℝ → ℂ}

lemma intOn_L (ha : 0 < a) (hf : Nice a f f') :
    IntegrableOn (fun x => ouW a x * ‖f x‖ ^ 2) (Ioi 0) := integrableOn_sq_of_memLp ha hf.memL

lemma intOn_D (ha : 0 < a) (hf : Nice a f f') :
    IntegrableOn (fun x => ouW a x * ‖f' x‖ ^ 2) (Ioi 0) := integrableOn_sq_of_memLp ha hf.memD

lemma intOn_X (ha : 0 < a) (hf : Nice a f f') :
    IntegrableOn (fun x => ouW a x * (x ^ 2 * ‖f x‖ ^ 2)) (Ioi 0) := by
  refine (integrableOn_sq_of_memLp ha hf.memX).congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [norm_ofReal_mul_sq]

/-- **The moment identity**: `∫m x·2Re(f̄f') = a∫m x²|f|² - ∫m|f|²` (integration by parts of
`(m x|f|²)' = m(|f|² + 2xRe(f̄f') - ax²|f|²)`; the boundary terms vanish). -/
theorem moment_identity (ha : 0 < a) (hf : Nice a f f') :
    ∫ x, x * (2 * inner ℝ (f x) (f' x)) ∂(ouMeasure a) =
      a * ∫ x, ‖(x : ℂ) * f x‖ ^ 2 ∂(ouMeasure a) - ∫ x, ‖f x‖ ^ 2 ∂(ouMeasure a) := by
  set g : ℝ → ℝ := fun t => ‖f t‖ ^ 2 + t * (2 * inner ℝ (f t) (f' t)) - a * (t ^ 2 * ‖f t‖ ^ 2)
    with hg
  have hG : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t => ouW a t * (t * ‖f t‖ ^ 2))
      (ouW a t * g t) t := by
    intro t ht
    have h1 := (hasDerivAt_id' t).fun_mul ((hf.deriv t ht).norm_sq)
    have h2 := (hasDerivAt_ouW a t).fun_mul h1
    convert h2 using 1
    rw [hg]; ring
  have i1 := hf.intOn_L ha
  have i2 := hf.intOn_X ha
  have i3 := hf.intOn_D ha
  have hcf : ContinuousOn f (Ioi 0) := hf.cont.mono Ioi_subset_Ici_self
  have hcf' : ContinuousOn f' (Ioi 0) := hf.contD.mono Ioi_subset_Ici_self
  have hgc : ContinuousOn (fun t => ouW a t * g t) (Ioi 0) := by
    simp only [hg]
    exact (continuous_ouW a).continuousOn.mul (((hcf.norm.pow 2).add (continuousOn_id.mul
      (continuousOn_const.mul (hcf.inner hcf')))).sub (continuousOn_const.mul
        ((continuousOn_id.pow 2).mul (hcf.norm.pow 2))))
  have hbd : ∀ t, |t * (2 * inner ℝ (f t) (f' t))| ≤ t ^ 2 * ‖f t‖ ^ 2 + ‖f' t‖ ^ 2 := by
    intro t
    have h1 := abs_real_inner_le (f t) (f' t)
    rw [abs_mul, abs_mul, abs_two]
    have h2 : |t| * (2 * (‖f t‖ * ‖f' t‖)) ≤ t ^ 2 * ‖f t‖ ^ 2 + ‖f' t‖ ^ 2 := by
      nlinarith [sq_nonneg (|t| * ‖f t‖ - ‖f' t‖), sq_abs t, abs_nonneg t]
    calc |t| * (2 * |inner ℝ (f t) (f' t)|) ≤ |t| * (2 * (‖f t‖ * ‖f' t‖)) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ ≤ _ := h2
  have iG' : IntegrableOn (fun t => ouW a t * g t) (Ioi 0) := by
    refine Integrable.mono' (((i1.add (i2.add i3)).add (i2.const_mul a)))
      (hgc.aestronglyMeasurable measurableSet_Ioi) (Eventually.of_forall fun t => ?_)
    have hw := ouW_pos a t
    have hb := hbd t
    have h0 : 0 ≤ ‖f t‖ ^ 2 := sq_nonneg _
    have h0' : 0 ≤ t ^ 2 * ‖f t‖ ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw]
    simp only [Pi.add_apply, hg]
    have : |‖f t‖ ^ 2 + t * (2 * inner ℝ (f t) (f' t)) - a * (t ^ 2 * ‖f t‖ ^ 2)| ≤
        ‖f t‖ ^ 2 + (t ^ 2 * ‖f t‖ ^ 2 + ‖f' t‖ ^ 2) + a * (t ^ 2 * ‖f t‖ ^ 2) := by
      have hab := abs_sub (‖f t‖ ^ 2 + t * (2 * inner ℝ (f t) (f' t))) (a * (t ^ 2 * ‖f t‖ ^ 2))
      have hab2 := abs_add_le (‖f t‖ ^ 2) (t * (2 * inner ℝ (f t) (f' t)))
      rw [abs_of_nonneg h0] at hab2
      rw [abs_mul, abs_of_pos ha, abs_of_nonneg h0'] at hab
      linarith
    calc ouW a t * |‖f t‖ ^ 2 + t * (2 * inner ℝ (f t) (f' t)) - a * (t ^ 2 * ‖f t‖ ^ 2)| ≤
        ouW a t * (‖f t‖ ^ 2 + (t ^ 2 * ‖f t‖ ^ 2 + ‖f' t‖ ^ 2) + a * (t ^ 2 * ‖f t‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left this hw.le
      _ = _ := by ring
  have iG : IntegrableOn (fun t => ouW a t * (t * ‖f t‖ ^ 2)) (Ioi 0) := by
    refine Integrable.mono' (i1.add i2)
      (((continuous_ouW a).continuousOn.mul (continuousOn_id.mul (hcf.norm.pow 2))).aestronglyMeasurable
        measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
    have ht0 : 0 < t := ht
    have hw := ouW_pos a t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
    have h0 : 0 ≤ ‖f t‖ ^ 2 := sq_nonneg _
    have : t * ‖f t‖ ^ 2 ≤ ‖f t‖ ^ 2 + t ^ 2 * ‖f t‖ ^ 2 := by nlinarith [sq_nonneg (t - 1)]
    nlinarith
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hG iG' iG
  have hcont : ContinuousWithinAt (fun t => ouW a t * (t * ‖f t‖ ^ 2)) (Ici 0) 0 :=
    ((continuous_ouW a).continuousOn.mul (continuousOn_id.mul (hf.cont.norm.pow 2))) 0 self_mem_Ici
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hG iG' hlim
  simp only [zero_mul, mul_zero, sub_zero] at hftc
  -- split the integral
  have i4 : IntegrableOn (fun t => ouW a t * (t * (2 * inner ℝ (f t) (f' t)))) (Ioi 0) := by
    have := (iG'.sub i1).add (i2.const_mul a)
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, Pi.sub_apply, hg]; ring
  have hsplit : ∫ t in Ioi 0, ouW a t * g t = (∫ t in Ioi 0, ouW a t * ‖f t‖ ^ 2) +
      (∫ t in Ioi 0, ouW a t * (t * (2 * inner ℝ (f t) (f' t)))) -
        a * ∫ t in Ioi 0, ouW a t * (t ^ 2 * ‖f t‖ ^ 2) := by
    have i14 : IntegrableOn (fun t => ouW a t * ‖f t‖ ^ 2 +
        ouW a t * (t * (2 * inner ℝ (f t) (f' t)))) (Ioi 0) := i1.add i4
    rw [← integral_const_mul, ← integral_add i1 i4, ← integral_sub i14 (i2.const_mul a)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [hg]; ring
  rw [hsplit] at hftc
  rw [integral_ouMeasure_real, integral_ouMeasure_real, integral_ouMeasure_real]
  have e : ∫ t in Ioi 0, ouW a t * ‖(t : ℂ) * f t‖ ^ 2 =
      ∫ t in Ioi 0, ouW a t * (t ^ 2 * ‖f t‖ ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [norm_ofReal_mul_sq]
  rw [e]
  linarith

/-- The conjugated function `F = √m f` and its derivative `F' = √m(f' - (ax/2)f)`. -/
noncomputable def cw (a : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ := (Real.exp (-(a * t ^ 2) / 4) : ℂ) * f t

/-- The derivative of the conjugated function. -/
noncomputable def cwD (a : ℝ) (f f' : ℝ → ℂ) (t : ℝ) : ℂ :=
  (Real.exp (-(a * t ^ 2) / 4) : ℂ) * (f' t - ((a * t / 2 : ℝ) : ℂ) * f t)

lemma hasDerivAt_cw (hf : Nice a f f') {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cw a f) (cwD a f f' t) t := by
  have hq : HasDerivAt (fun x : ℝ => -(a * x ^ 2) / 4) (-(a * t / 2)) t := by
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert ((h2.const_mul a).neg).div_const 4 using 1
    ring
  have h1 : HasDerivAt (fun x : ℝ => ((Real.exp (-(a * x ^ 2) / 4) : ℝ) : ℂ))
      ((Real.exp (-(a * t ^ 2) / 4) * (-(a * t / 2)) : ℝ) : ℂ) t := hq.exp.ofReal_comp
  have h3 := h1.fun_mul (hf.deriv t ht)
  have e : ((Real.exp (-(a * t ^ 2) / 4) * (-(a * t / 2)) : ℝ) : ℂ) * f t +
      ((Real.exp (-(a * t ^ 2) / 4) : ℝ) : ℂ) * f' t = cwD a f f' t := by
    simp only [cwD]; push_cast; ring
  rw [e] at h3
  exact h3

lemma norm_cw_sq (t : ℝ) : ‖cw a f t‖ ^ 2 = ouW a t * ‖f t‖ ^ 2 := by
  simp only [cw]; rw [norm_sqrtm_mul_sq]

lemma norm_cwD_sq (t : ℝ) :
    ‖cwD a f f' t‖ ^ 2 = ouW a t * (‖f' t‖ ^ 2 - a / 2 * (t * (2 * inner ℝ (f t) (f' t))) +
      a ^ 2 / 4 * (t ^ 2 * ‖f t‖ ^ 2)) := by
  simp only [cwD]
  rw [norm_sqrtm_mul_sq]
  congr 1
  rw [real_inner_eq]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- **The conjugated energy identity**: `∫_0^∞|(√m f)'|² = ∫m|f'|² + (a/2)∫m|f|² - (a²/4)∫m x²|f|²`.
-/
theorem conj_energy (ha : 0 < a) (hf : Nice a f f') :
    ∫ t in Ioi 0, ‖cwD a f f' t‖ ^ 2 = ∫ x, ‖f' x‖ ^ 2 ∂(ouMeasure a) +
      a / 2 * ∫ x, ‖f x‖ ^ 2 ∂(ouMeasure a) -
        a ^ 2 / 4 * ∫ x, ‖(x : ℂ) * f x‖ ^ 2 ∂(ouMeasure a) := by
  have hm := moment_identity ha hf
  have i1 := hf.intOn_L ha
  have i2 := hf.intOn_X ha
  have i3 := hf.intOn_D ha
  -- the middle term is integrable
  have i4 : Integrable (fun x => x * (2 * inner ℝ (f x) (f' x))) (ouMeasure a) := by
    refine Integrable.mono' ((integrable_sq_of_memLp hf.memX).add (integrable_sq_of_memLp hf.memD))
      ?_ (Eventually.of_forall fun t => ?_)
    · have h1 := hf.memX.aestronglyMeasurable
      have h2 := hf.memD.aestronglyMeasurable
      have : AEStronglyMeasurable (fun t : ℝ => 2 * inner ℝ ((t : ℂ) * f t) (f' t)) (ouMeasure a) :=
        aestronglyMeasurable_const.mul (h1.inner h2)
      refine this.congr (Eventually.of_forall fun t => ?_)
      simp only [real_inner_eq, map_mul, Complex.conj_ofReal]
      rw [show (t : ℂ) * conj (f t) * f' t = (t : ℂ) * (conj (f t) * f' t) by ring,
        Complex.re_ofReal_mul]
      ring
    · simp only [Pi.add_apply, norm_ofReal_mul_sq]
      rw [Real.norm_eq_abs]
      have h1 := abs_real_inner_le (f t) (f' t)
      rw [abs_mul, abs_mul, abs_two]
      nlinarith [sq_nonneg (|t| * ‖f t‖ - ‖f' t‖), sq_abs t, abs_nonneg t,
        mul_le_mul_of_nonneg_left h1 (abs_nonneg t)]
  have i4' := integrableOn_ouW_mul ha i4
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => norm_cwD_sq (f := f) (f' := f') t)]
  have e : ∀ t, ouW a t * (‖f' t‖ ^ 2 - a / 2 * (t * (2 * inner ℝ (f t) (f' t))) +
      a ^ 2 / 4 * (t ^ 2 * ‖f t‖ ^ 2)) = ouW a t * ‖f' t‖ ^ 2 -
        a / 2 * (ouW a t * (t * (2 * inner ℝ (f t) (f' t)))) +
          a ^ 2 / 4 * (ouW a t * (t ^ 2 * ‖f t‖ ^ 2)) := fun t => by ring
  simp_rw [e]
  have i5 : IntegrableOn (fun t => ouW a t * ‖f' t‖ ^ 2 -
      a / 2 * (ouW a t * (t * (2 * inner ℝ (f t) (f' t))))) (Ioi 0) := i3.sub (i4'.const_mul _)
  rw [integral_add i5 (i2.const_mul _), integral_sub i3 (i4'.const_mul _),
    integral_const_mul, integral_const_mul]
  rw [integral_ouMeasure_real, integral_ouMeasure_real, integral_ouMeasure_real] at hm ⊢
  have e2 : ∫ t in Ioi 0, ouW a t * ‖(t : ℂ) * f t‖ ^ 2 =
      ∫ t in Ioi 0, ouW a t * (t ^ 2 * ‖f t‖ ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [norm_ofReal_mul_sq]
  rw [e2] at hm ⊢
  rw [hm]
  ring

/-- `∫_0^∞|(√m f)'|² ≤ ∫m|f'|² + (a/2)∫m|f|²`. -/
theorem conj_energy_le (ha : 0 < a) (hf : Nice a f f') :
    ∫ t in Ioi 0, ‖cwD a f f' t‖ ^ 2 ≤ ∫ x, ‖f' x‖ ^ 2 ∂(ouMeasure a) +
      a / 2 * ∫ x, ‖f x‖ ^ 2 ∂(ouMeasure a) := by
  rw [conj_energy ha hf]
  have : 0 ≤ ∫ x, ‖(x : ℂ) * f x‖ ^ 2 ∂(ouMeasure a) := integral_nonneg fun x => sq_nonneg _
  nlinarith

/-- **The half-line Sobolev inequality for nice functions**: for `x ≥ 0`,
`|√m(x)f(x)|⁴ ≤ 4‖f‖²(‖f'‖² + (a/2)‖f‖²)` (norms in `L²(m)`). -/
theorem sobolev (ha : 0 < a) (hf : Nice a f f') {x : ℝ} (hx : 0 ≤ x) :
    ‖cw a f x‖ ^ 4 ≤ 4 * (∫ t, ‖f t‖ ^ 2 ∂(ouMeasure a)) *
      (∫ t, ‖f' t‖ ^ 2 ∂(ouMeasure a) + a / 2 * ∫ t, ‖f t‖ ^ 2 ∂(ouMeasure a)) := by
  have hec : Continuous (fun t : ℝ => ((Real.exp (-(a * t ^ 2) / 4) : ℝ) : ℂ)) := by fun_prop
  have hlin : Continuous (fun t : ℝ => ((a * t / 2 : ℝ) : ℂ)) := by fun_prop
  have hsub' : Ici x ⊆ Ici 0 := Ici_subset_Ici.mpr hx
  have hwc : ContinuousOn (cw a f) (Ici x) := (hec.continuousOn.mul hf.cont).mono hsub'
  have hw'c : ContinuousOn (cwD a f f') (Ici x) :=
    (hec.continuousOn.mul (hf.contD.sub (hlin.continuousOn.mul hf.cont))).mono hsub'
  have hd : ∀ t, x < t → HasDerivAt (cw a f) (cwD a f f' t) t :=
    fun t ht => hasDerivAt_cw hf (lt_of_le_of_lt hx ht)
  have hsub : Ioi x ⊆ Ioi 0 := Ioi_subset_Ioi hx
  have iw : IntegrableOn (fun t => ‖cw a f t‖ ^ 2) (Ioi 0) :=
    (hf.intOn_L ha).congr_fun (fun t _ => (norm_cw_sq t).symm) measurableSet_Ioi
  have iw' : IntegrableOn (fun t => ‖cwD a f f' t‖ ^ 2) (Ioi 0) := by
    have i4 : IntegrableOn (fun t => ouW a t * (‖f' t‖ ^ 2 - a / 2 * (t * (2 * inner ℝ (f t) (f' t)))
        + a ^ 2 / 4 * (t ^ 2 * ‖f t‖ ^ 2))) (Ioi 0) := by
      have j1 := hf.intOn_D ha
      have j2 := hf.intOn_X ha
      have j3 := hf.intOn_L ha
      -- the cross term is dominated
      have hc : ContinuousOn (fun t => ouW a t * (‖f' t‖ ^ 2 -
          a / 2 * (t * (2 * inner ℝ (f t) (f' t))) + a ^ 2 / 4 * (t ^ 2 * ‖f t‖ ^ 2))) (Ioi 0) := by
        have hcf : ContinuousOn f (Ioi 0) := hf.cont.mono Ioi_subset_Ici_self
        have hcf' : ContinuousOn f' (Ioi 0) := hf.contD.mono Ioi_subset_Ici_self
        exact (continuous_ouW a).continuousOn.mul (((hcf'.norm.pow 2).sub (continuousOn_const.mul
          (continuousOn_id.mul (continuousOn_const.mul (hcf.inner hcf'))))).add
            (continuousOn_const.mul ((continuousOn_id.pow 2).mul (hcf.norm.pow 2))))
      refine Integrable.mono' ((j1.add (j2.const_mul (a / 2 + a ^ 2 / 4))).add (j1.const_mul (a / 2)))
        (hc.aestronglyMeasurable measurableSet_Ioi) (Eventually.of_forall fun t => ?_)
      have hw := ouW_pos a t
      have h1 := abs_real_inner_le (f t) (f' t)
      have hcross : |t * (2 * inner ℝ (f t) (f' t))| ≤ t ^ 2 * ‖f t‖ ^ 2 + ‖f' t‖ ^ 2 := by
        rw [abs_mul, abs_mul, abs_two]
        nlinarith [sq_nonneg (|t| * ‖f t‖ - ‖f' t‖), sq_abs t, abs_nonneg t,
          mul_le_mul_of_nonneg_left h1 (abs_nonneg t)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw]
      simp only [Pi.add_apply]
      have h0 : 0 ≤ ‖f' t‖ ^ 2 := sq_nonneg _
      have h0' : 0 ≤ t ^ 2 * ‖f t‖ ^ 2 := by positivity
      have hab : |‖f' t‖ ^ 2 - a / 2 * (t * (2 * inner ℝ (f t) (f' t))) +
          a ^ 2 / 4 * (t ^ 2 * ‖f t‖ ^ 2)| ≤ ‖f' t‖ ^ 2 + (a / 2 + a ^ 2 / 4) * (t ^ 2 * ‖f t‖ ^ 2) +
            a / 2 * ‖f' t‖ ^ 2 := by
        have k1 := abs_add_le (‖f' t‖ ^ 2 - a / 2 * (t * (2 * inner ℝ (f t) (f' t))))
          (a ^ 2 / 4 * (t ^ 2 * ‖f t‖ ^ 2))
        have k2 := abs_sub (‖f' t‖ ^ 2) (a / 2 * (t * (2 * inner ℝ (f t) (f' t))))
        rw [abs_of_nonneg h0] at k2
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a / 2)] at k2
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a ^ 2 / 4), abs_of_nonneg h0'] at k1
        nlinarith
      calc ouW a t * |‖f' t‖ ^ 2 - a / 2 * (t * (2 * inner ℝ (f t) (f' t))) +
          a ^ 2 / 4 * (t ^ 2 * ‖f t‖ ^ 2)| ≤ ouW a t * (‖f' t‖ ^ 2 +
            (a / 2 + a ^ 2 / 4) * (t ^ 2 * ‖f t‖ ^ 2) + a / 2 * ‖f' t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hab hw.le
        _ = _ := by ring
    exact i4.congr_fun (fun t _ => (norm_cwD_sq t).symm) measurableSet_Ioi
  have hS := sobolev_halfline hwc hw'c hd (iw.mono_set hsub) (iw'.mono_set hsub)
  have hA : ∫ t in Ioi x, ‖cw a f t‖ ^ 2 ≤ ∫ t, ‖f t‖ ^ 2 ∂(ouMeasure a) := by
    calc ∫ t in Ioi x, ‖cw a f t‖ ^ 2 ≤ ∫ t in Ioi 0, ‖cw a f t‖ ^ 2 :=
          setIntegral_mono_set iw (Eventually.of_forall fun t => sq_nonneg _)
            (ae_of_all _ fun y hy => hsub hy)
      _ = ∫ t, ‖f t‖ ^ 2 ∂(ouMeasure a) := by
          rw [integral_ouMeasure_real]
          exact setIntegral_congr_fun measurableSet_Ioi (fun t _ => norm_cw_sq t)
  have hB : ∫ t in Ioi x, ‖cwD a f f' t‖ ^ 2 ≤ ∫ t in Ioi 0, ‖cwD a f f' t‖ ^ 2 :=
    setIntegral_mono_set iw' (Eventually.of_forall fun t => sq_nonneg _)
      (ae_of_all _ fun y hy => hsub hy)
  have hB0 : 0 ≤ ∫ t in Ioi x, ‖cwD a f f' t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => sq_nonneg _
  have hE := conj_energy_le ha hf
  refine hS.trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) (hB.trans hE) hB0
    (mul_nonneg (by norm_num) (integral_nonneg fun t => sq_nonneg _))

/-- **Integration by parts against the Hermite functions**: `∫m f'hₙ' = 2an∫m f hₙ`. -/
theorem hermite_ibp (ha : 0 < a) (hf : Nice a f f') (n : ℕ) :
    ∫ x, f' x * (hermDeriv a n x : ℂ) ∂(ouMeasure a) =
      (2 * a * n : ℂ) * ∫ x, f x * (hermFun a n x : ℂ) ∂(ouMeasure a) := by
  have hψ := (memLp_hermFun_real ha n).ofReal (K := ℂ)
  have hψ1 := (memLp_hermDeriv_real ha n).ofReal (K := ℂ)
  have iA : Integrable (fun x => f' x * (hermDeriv a n x : ℂ)) (ouMeasure a) :=
    hf.memD.integrable_mul hψ1
  have iB : Integrable (fun x => f x * (hermFun a n x : ℂ)) (ouMeasure a) :=
    hf.memL.integrable_mul hψ
  have iC : Integrable (fun x => f x * (hermDeriv a n x : ℂ)) (ouMeasure a) :=
    hf.memL.integrable_mul hψ1
  -- `G = m f hₙ'`, `G' = m(f'hₙ' - 2an f hₙ)`
  have hG : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => (ouW a x : ℂ) * (f x * (hermDeriv a n x : ℂ)))
      ((ouW a x : ℂ) * (f' x * (hermDeriv a n x : ℂ) - (2 * a * n : ℂ) * (f x * (hermFun a n x : ℂ))))
        x := by
    intro x hx
    have h1 := (hasDerivAt_ouW a x).ofReal_comp
    have h2 := (hasDerivAt_hermDeriv ha.le n x).ofReal_comp
    have h3 := h1.fun_mul ((hf.deriv x hx).fun_mul h2)
    convert h3 using 1
    have hou := hermFun_ou ha.le n x
    have hou' : ((hermDeriv2 a n x : ℝ) : ℂ) = (a * x : ℂ) * (hermDeriv a n x : ℂ) -
        (2 * a * n : ℂ) * (hermFun a n x : ℂ) := by
      have : hermDeriv2 a n x = a * x * hermDeriv a n x - 2 * a * n * hermFun a n x := by
        linarith
      rw [this]; push_cast; ring
    rw [hou']
    push_cast; ring
  have iG' : IntegrableOn (fun x => (ouW a x : ℂ) * (f' x * (hermDeriv a n x : ℂ) -
      (2 * a * n : ℂ) * (f x * (hermFun a n x : ℂ)))) (Ioi 0) := by
    have := (iA.sub (iB.const_mul (2 * a * n : ℂ)))
    have h2 := integrableOn_ouW_mul_complex ha this
    refine h2.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
  have iG : IntegrableOn (fun x => (ouW a x : ℂ) * (f x * (hermDeriv a n x : ℂ))) (Ioi 0) :=
    integrableOn_ouW_mul_complex ha iC
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hG iG' iG
  have hcont : ContinuousWithinAt (fun x => (ouW a x : ℂ) * (f x * (hermDeriv a n x : ℂ)))
      (Ici 0) 0 :=
    (((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul (hf.cont.mul
      (Complex.continuous_ofReal.comp (continuous_hermDeriv a n)).continuousOn)) 0 self_mem_Ici
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hG iG' hlim
  simp only [hermDeriv_at_zero, Complex.ofReal_zero, mul_zero, sub_zero] at hftc
  rw [integral_ouMeasure, integral_ouMeasure, ← integral_const_mul]
  have e1 : ∫ x in Ioi 0, ouW a x • (f' x * (hermDeriv a n x : ℂ)) =
      ∫ x in Ioi 0, (ouW a x : ℂ) * (f' x * (hermDeriv a n x : ℂ)) := by
    simp_rw [Complex.real_smul]
  have e2 : ∫ x in Ioi 0, (2 * a * n : ℂ) * (ouW a x • (f x * (hermFun a n x : ℂ))) =
      ∫ x in Ioi 0, (2 * a * n : ℂ) * ((ouW a x : ℂ) * (f x * (hermFun a n x : ℂ))) := by
    simp_rw [Complex.real_smul]
  rw [e1, e2]
  have i1 : IntegrableOn (fun x => (ouW a x : ℂ) * (f' x * (hermDeriv a n x : ℂ))) (Ioi 0) :=
    integrableOn_ouW_mul_complex ha iA
  have i2 : IntegrableOn (fun x => (2 * a * n : ℂ) * ((ouW a x : ℂ) * (f x * (hermFun a n x : ℂ))))
      (Ioi 0) := (integrableOn_ouW_mul_complex ha iB).const_mul _
  have e3 : ∫ x in Ioi 0, (ouW a x : ℂ) * (f' x * (hermDeriv a n x : ℂ) -
      (2 * a * n : ℂ) * (f x * (hermFun a n x : ℂ))) =
      (∫ x in Ioi 0, (ouW a x : ℂ) * (f' x * (hermDeriv a n x : ℂ))) -
        ∫ x in Ioi 0, (2 * a * n : ℂ) * ((ouW a x : ℂ) * (f x * (hermFun a n x : ℂ))) := by
    rw [← integral_sub i1 i2]
    congr 1; funext x; ring
  rw [e3] at hftc
  linear_combination hftc

end Nice

/-! ### Closure properties -/

/-- `Integrable (conj ∘ g)`. -/
lemma integrable_conj {μ : Measure ℝ} {g : ℝ → ℂ} (hg : Integrable g μ) :
    Integrable (fun x => conj (g x)) μ := by
  refine hg.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Complex.norm_conj]

/-- Multiplication by a bounded real function keeps `L²`. -/
lemma memLp_real_mul {μ : Measure ℝ} {ρ : ℝ → ℝ} (hρ : Measurable ρ) {C : ℝ}
    (hC : ∀ x, |ρ x| ≤ C) {g : ℝ → ℂ} (hg : MemLp g 2 μ) :
    MemLp (fun x => (ρ x : ℂ) * g x) 2 μ :=
  MemLp.of_le_mul hg ((Complex.measurable_ofReal.comp hρ).aestronglyMeasurable.mul
    hg.aestronglyMeasurable) (Eventually.of_forall fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

/-- **The representative of an element of the Hermite domain is nice.** -/
theorem nice_ouRep (ha : 0 < a) (u : ouDomain ha) :
    Nice a (ouRep ha (u : 𝓗)) (ouRepD ha u) where
  cont := (ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).1
  contD := (ouRep_domain ha u).1
  deriv := (ouRep_domain ha u).2.2.1
  memL := memLp_ouRep ha u
  memD := (ouRepD_L2 ha u).1
  memX := (ouRep_moment_L2 ha u).1

namespace Nice

variable {f f' : ℝ → ℂ}

/-- **Multiplication by a bounded `C¹` weight with bounded derivative** keeps nice functions:
`(ρf)' = ρ'f + ρf'`. -/
theorem mul_weight (hf : Nice a f f') {ρ ρ' : ℝ → ℝ} (hρ : ∀ x, HasDerivAt ρ (ρ' x) x)
    (hρ'c : Continuous ρ') {C₀ C₁ : ℝ} (hC₀ : ∀ x, |ρ x| ≤ C₀) (hC₁ : ∀ x, |ρ' x| ≤ C₁) :
    Nice a (fun x => (ρ x : ℂ) * f x) (fun x => (ρ' x : ℂ) * f x + (ρ x : ℂ) * f' x) := by
  have hρc : Continuous ρ := continuous_iff_continuousAt.mpr fun x => (hρ x).continuousAt
  have hρm : Measurable ρ := hρc.measurable
  have hρ'm : Measurable ρ' := hρ'c.measurable
  have cρ : Continuous (fun x => (ρ x : ℂ)) := Complex.continuous_ofReal.comp hρc
  have cρ' : Continuous (fun x => (ρ' x : ℂ)) := Complex.continuous_ofReal.comp hρ'c
  refine ⟨cρ.continuousOn.mul hf.cont, (cρ'.continuousOn.mul hf.cont).add
    (cρ.continuousOn.mul hf.contD), fun x hx => ?_, memLp_real_mul hρm hC₀ hf.memL,
    (memLp_real_mul hρ'm hC₁ hf.memL).add (memLp_real_mul hρm hC₀ hf.memD), ?_⟩
  · exact ((hρ x).ofReal_comp).fun_mul (hf.deriv x hx)
  · exact (memLp_real_mul hρm hC₀ hf.memX).ae_eq (Eventually.of_forall fun x => by
      simp only []; ring)

end Nice

/-! ### The weak form of the scalar operator -/

/-- The `L²` class of the derivative representative `û'` of `u ∈ D(𝒜₁)`. -/
noncomputable def dLp (ha : 0 < a) (u : ouDomain ha) : 𝓗 := (ouRepD_L2 ha u).1.toLp (ouRepD ha u)

lemma dLp_ae (ha : 0 < a) (u : ouDomain ha) :
    (dLp ha u : ℝ → ℂ) =ᵐ[ouMeasure a] ouRepD ha u := (ouRepD_L2 ha u).1.coeFn_toLp

/-- **The derivative partial sums converge in `L²(m)`**: `∑_{k<N}cₖhₖ' → û'`. -/
theorem tendsto_dSum (ha : 0 < a) (u : ouDomain ha) :
    Tendsto (fun N => (memLp_dSum ha ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ)
      (Finset.range N)).toLp (dSum a ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) (Finset.range N)))
      atTop (𝓝 (dLp ha u)) := by
  set c := ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) with hc
  set w : ℕ → ℝ := fun k => 2 * a * k * ‖c k‖ ^ 2 with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k => by have := ha.le; positivity
  have hws : Summable w := mem_formDomain_of_ouDomain ha u
  have hdiff : ∀ M N, M ≤ N → ∫ x, ‖dSum a c (Finset.range N) x - dSum a c (Finset.range M) x‖ ^ 2
      ∂(ouMeasure a) ≤ ∑' k, w (k + M) := by
    intro M N h
    have e : ∀ x, dSum a c (Finset.range N) x - dSum a c (Finset.range M) x =
        dSum a c (Finset.Ico M N) x := by
      intro x; simp only [dSum]; rw [← Finset.sum_range_add_sum_Ico _ h]; ring
    simp_rw [e]
    rw [integral_dSum_sq ha]
    exact sum_Ico_le_tail hw0 hws M N
  have hpt : ∀ᵐ x ∂(ouMeasure a), Tendsto (fun N => dSum a c (Finset.range N) x) atTop
      (𝓝 (ouRepD ha u x)) :=
    ae_ouMeasure_of_pos fun x hx => tendsto_partial_sumD ha u hx.le
  obtain ⟨hG, hlim⟩ := L2_limit (fun N => memLp_dSum ha c (Finset.range N))
    (tendsto_sum_nat_add w) hdiff hpt
  exact hlim

/-- **The weak form of the Ornstein–Uhlenbeck generator**: for `u ∈ D(𝒜₁)` and a nice `w`,
`⟨w, 𝒜₁u⟩ = -⟨w', û'⟩` (the Neumann condition and the Gaussian decay leave no boundary terms). -/
theorem inner_ouGen_weak (ha : 0 < a) (u : ouDomain ha) {w w' : ℝ → ℂ} (hw : Nice a w w') :
    inner ℂ (hw.memL.toLp w) (ouGen ha u) = -inner ℂ (hw.memD.toLp w') (dLp ha u) := by
  set W := hw.memL.toLp w with hW
  set W' := hw.memD.toLp w' with hW'
  set c := ((hermiteBasis ha).repr (u : 𝓗) : ℕ → ℂ) with hc
  set d := ((hermiteBasis ha).repr W : ℕ → ℂ) with hd
  have hdn : ∀ n, d n = ∫ x, w x * (hermFun a n x : ℂ) ∂(ouMeasure a) := by
    intro n
    rw [hd, HilbertBasis.repr_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hermiteBasis_apply ha n, hw.memL.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal]
  have hpart : ∀ N, inner ℂ W' ((memLp_dSum ha c (Finset.range N)).toLp
      (dSum a c (Finset.range N))) = ∑ n ∈ Finset.range N, conj (d n) * ((2 * a * n : ℂ) * c n) := by
    intro N
    rw [L2.inner_def]
    have e1 : (fun x => inner ℂ (W' x) (((memLp_dSum ha c (Finset.range N)).toLp
        (dSum a c (Finset.range N)) : 𝓗) x)) =ᵐ[ouMeasure a]
        fun x => ∑ n ∈ Finset.range N, c n * conj (w' x * (hermDeriv a n x : ℂ)) := by
      filter_upwards [hw.memD.coeFn_toLp, (memLp_dSum ha c (Finset.range N)).coeFn_toLp]
        with x h1 h2
      rw [h1, h2, RCLike.inner_apply, dSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, Complex.conj_ofReal]; ring
    rw [integral_congr_ae e1, integral_finsetSum]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_const_mul, integral_conj, Nice.hermite_ibp ha hw n, ← hdn]
      simp only [map_mul, map_natCast, map_ofNat, Complex.conj_ofReal]
      ring
    · intro n _
      exact (integrable_conj (hw.memD.integrable_mul
        ((memLp_hermDeriv_real ha n).ofReal (K := ℂ)))).const_mul _
  have hconv : Tendsto (fun N => inner ℂ W' ((memLp_dSum ha c (Finset.range N)).toLp
      (dSum a c (Finset.range N)))) atTop (𝓝 (inner ℂ W' (dLp ha u))) :=
    ((innerSL ℂ W').continuous.tendsto _).comp (tendsto_dSum ha u)
  have hsum : HasSum (fun n => conj (d n) * ((hermiteBasis ha).repr (ouGen ha u) : ℕ → ℂ) n)
      (inner ℂ W (ouGen ha u)) := by
    have h0 := hasSum_inner_repr (ha := ha) W (ouGen ha u)
    have e : (fun n => inner ℂ (((hermiteBasis ha).repr W : ℕ → ℂ) n)
        (((hermiteBasis ha).repr (ouGen ha u) : ℕ → ℂ) n)) =
        fun n => conj (d n) * ((hermiteBasis ha).repr (ouGen ha u) : ℕ → ℂ) n := by
      funext n; rw [RCLike.inner_apply, hd, mul_comm]
    rw [e] at h0
    exact h0
  have h1 := hsum.tendsto_sum_nat
  have h2 : (fun N => ∑ n ∈ Finset.range N,
      conj (d n) * ((hermiteBasis ha).repr (ouGen ha u) : ℕ → ℂ) n) =
      fun N => -inner ℂ W' ((memLp_dSum ha c (Finset.range N)).toLp
        (dSum a c (Finset.range N))) := by
    funext N
    rw [hpart N, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [repr_ouGen]; ring
  rw [h2] at h1
  exact tendsto_nhds_unique h1 hconv.neg

/-- **The weak form of the scalar operator**: for `u` in the domain and a nice `w`,
`⟨w, Tu⟩ = -ν⟨w', û'⟩ - (1 - ν)a⟨w, xû'⟩ + ⟨w, Vu⟩`. -/
theorem inner_commonOp_weak (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (V : ℝ → ℝ)
    (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K) (u : ouDomain ha)
    {w w' : ℝ → ℂ} (hw : Nice a w w') :
    inner ℂ (hw.memL.toLp w) (commonOp ha hν1 hν2 V hV hK0 hK u) =
      -(ν : ℂ) * inner ℂ (hw.memD.toLp w') (dLp ha u) -
        (((1 - ν) * a : ℝ) : ℂ) * inner ℂ (hw.memL.toLp w) (dilOp ha u) +
          inner ℂ (hw.memL.toLp w) (mulOp V hV hK0 hK (u : 𝓗)) := by
  rw [commonOp_eq_dil, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_ouGen_weak ha u hw]
  ring

end NiceFun

end ThermoBlowup.AgmonScalar
