import ThermoBlowup.Canon4b
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The common domain `𝒟₀` in physical terms

The space `𝒟₀` of Lemma `ampparamv4:domain` is

`𝒟₀ = {U : v = e^{-a₀x²/4}U ∈ H²(0, ∞)², x²v ∈ L², v'(0) = 0}`.

In the formalization `𝒟₀` is the square of the Hermite domain `ouDomain`. Here the two descriptions are identified.

* `IsH2 v v₁ v₂`: `v ∈ H²(0, ∞)` with `v' = v₁`, `v'' = v₂` (absolutely continuous representatives);
* `IsH2.ibp`: `∫₀^∞ v''y = ∫₀^∞ vy''` for `v, y ∈ H²(0, ∞)` with `v'(0) = y'(0) = 0`;
* **`mem_ouDomain_iff`**: `f ∈ ouDomain` iff `v = e^{-ax²/4}f ∈ H²(0, ∞)`, `x²v ∈ L²(0, ∞)`, `v'(0) = 0`;
* `domain_of_isH2`: in this case `𝒜₁f = e^{ax²/4}(v'' − (a²x²/4 − a/2)v)`, i.e. `𝒜₁f = f'' − axf'`;
* `fixedCoupledOp_ae`: on `𝒟₀` the operator `𝓛_β` is the physical differential expression
  `(νu'' − a_βxu' + (μ_β − E_β)u − E_βf_βv, v'' − a_βxv' + LE_β(u + f_βv))`;
* `isClosed_graph`: closedness from the two-sided resolvent;
* **`ampparamv4_domain_final`**: the description of `𝒟₀`, the differential expression and the closedness of the
  realization, for all parameters near the base parameter.
-/

open Set Filter Topology MeasureTheory Complex
open scoped Real ComplexConjugate

namespace ThermoBlowup.DomainDesc

/-! ### Products of primitives -/

lemma ac_prim {f : ℝ → ℝ} {R : ℝ} (hf : IntervalIntegrable f volume 0 R) (c : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => c + ∫ t in (0 : ℝ)..x, f t) 0 R := by
  have h1 := hf.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 R :=
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  exact h2.fun_add h1

lemma prim_mul_real {f g : ℝ → ℝ} {R : ℝ} (hf : IntervalIntegrable f volume 0 R)
    (hg : IntervalIntegrable g volume 0 R) (c d : ℝ) :
    ∫ x in (0 : ℝ)..R, (f x * (d + ∫ t in (0 : ℝ)..x, g t) + (c + ∫ t in (0 : ℝ)..x, f t) * g x) =
      (c + ∫ t in (0 : ℝ)..R, f t) * (d + ∫ t in (0 : ℝ)..R, g t) - c * d := by
  have h := (ac_prim hf c).integral_deriv_mul_eq_sub (ac_prim hg d)
  simp only [intervalIntegral.integral_same, add_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hf.ae_hasDerivAt_integral, hg.ae_hasDerivAt_integral] with x h1 h2 hx
  have hx' := uIoc_subset_uIcc hx
  rw [((h1 hx' 0 (by simp)).const_add c).deriv, ((h2 hx' 0 (by simp)).const_add d).deriv]

lemma re_prim {f : ℝ → ℂ} {x : ℝ} (hf : IntervalIntegrable f volume 0 x) (c : ℂ) :
    (c + ∫ t in (0 : ℝ)..x, f t).re = c.re + ∫ t in (0 : ℝ)..x, (f t).re := by
  rw [Complex.add_re]; congr 1
  exact (Complex.reCLM.intervalIntegral_comp_comm hf).symm

lemma im_prim {f : ℝ → ℂ} {x : ℝ} (hf : IntervalIntegrable f volume 0 x) (c : ℂ) :
    (c + ∫ t in (0 : ℝ)..x, f t).im = c.im + ∫ t in (0 : ℝ)..x, (f t).im := by
  rw [Complex.add_im]; congr 1
  exact (Complex.imCLM.intervalIntegral_comp_comm hf).symm

lemma cont_prim {f : ℝ → ℂ} {R : ℝ} (hf : IntervalIntegrable f volume 0 R) (c : ℂ) :
    ContinuousOn (fun x => c + ∫ t in (0 : ℝ)..x, f t) (uIcc 0 R) :=
  continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hf (by simp))

/-- **The product rule for primitives of integrable functions.** -/
theorem prim_mul {f g : ℝ → ℂ} {R : ℝ} (hf : IntervalIntegrable f volume 0 R)
    (hg : IntervalIntegrable g volume 0 R) (c d : ℂ) :
    ∫ x in (0 : ℝ)..R, (f x * (d + ∫ t in (0 : ℝ)..x, g t) + (c + ∫ t in (0 : ℝ)..x, f t) * g x) =
      (c + ∫ t in (0 : ℝ)..R, f t) * (d + ∫ t in (0 : ℝ)..R, g t) - c * d := by
  have hfr : IntervalIntegrable (fun t => (f t).re) volume 0 R := ⟨hf.1.re, hf.2.re⟩
  have hfi : IntervalIntegrable (fun t => (f t).im) volume 0 R := ⟨hf.1.im, hf.2.im⟩
  have hgr : IntervalIntegrable (fun t => (g t).re) volume 0 R := ⟨hg.1.re, hg.2.re⟩
  have hgi : IntervalIntegrable (fun t => (g t).im) volume 0 R := ⟨hg.1.im, hg.2.im⟩
  have hi : ∀ {p q : ℝ → ℝ} (_ : IntervalIntegrable p volume 0 R) (_ : IntervalIntegrable q volume 0 R) (a b : ℝ),
      IntervalIntegrable (fun x => p x * (b + ∫ t in (0 : ℝ)..x, q t) + (a + ∫ t in (0 : ℝ)..x, p t) * q x)
        volume 0 R := fun {p q} hp hq a b =>
    (hp.mul_continuousOn (ac_prim hq b).continuousOn).add (hq.continuousOn_mul (ac_prim hp a).continuousOn)
  have hI : IntervalIntegrable (fun x => f x * (d + ∫ t in (0 : ℝ)..x, g t) +
      (c + ∫ t in (0 : ℝ)..x, f t) * g x) volume 0 R :=
    (hf.mul_continuousOn (cont_prim hg d)).add (hg.continuousOn_mul (cont_prim hf c))
  have hsub : ∀ {x : ℝ}, x ∈ uIcc 0 R → uIcc 0 x ⊆ uIcc 0 R := fun hx =>
    uIcc_subset_uIcc (by simp) hx
  apply Complex.ext
  · have h1 := (Complex.reCLM.intervalIntegral_comp_comm hI).symm
    simp only [Complex.reCLM_apply] at h1
    rw [h1, Complex.sub_re, Complex.mul_re, Complex.mul_re, re_prim hf, re_prim hg, im_prim hf, im_prim hg]
    have h2 := prim_mul_real hfr hgr c.re d.re
    have h3 := prim_mul_real hfi hgi c.im d.im
    have h4 : ∫ x in (0 : ℝ)..R, (f x * (d + ∫ t in (0 : ℝ)..x, g t) + (c + ∫ t in (0 : ℝ)..x, f t) * g x).re =
        (∫ x in (0 : ℝ)..R, ((f x).re * (d.re + ∫ t in (0 : ℝ)..x, (g t).re) +
          (c.re + ∫ t in (0 : ℝ)..x, (f t).re) * (g x).re)) -
        ∫ x in (0 : ℝ)..R, ((f x).im * (d.im + ∫ t in (0 : ℝ)..x, (g t).im) +
          (c.im + ∫ t in (0 : ℝ)..x, (f t).im) * (g x).im) := by
      rw [← intervalIntegral.integral_sub (hi hfr hgr _ _) (hi hfi hgi _ _)]
      refine intervalIntegral.integral_congr fun x hx => ?_
      have hfx := hf.mono_set (hsub hx)
      have hgx := hg.mono_set (hsub hx)
      rw [Complex.add_re, Complex.mul_re, Complex.mul_re, re_prim hfx, re_prim hgx, im_prim hfx, im_prim hgx]
      ring
    rw [h4, h2, h3]; ring
  · have h1 := (Complex.imCLM.intervalIntegral_comp_comm hI).symm
    simp only [Complex.imCLM_apply] at h1
    rw [h1, Complex.sub_im, Complex.mul_im, Complex.mul_im, re_prim hf, re_prim hg, im_prim hf, im_prim hg]
    have h2 := prim_mul_real hfr hgi c.re d.im
    have h3 := prim_mul_real hfi hgr c.im d.re
    have h4 : ∫ x in (0 : ℝ)..R, (f x * (d + ∫ t in (0 : ℝ)..x, g t) + (c + ∫ t in (0 : ℝ)..x, f t) * g x).im =
        (∫ x in (0 : ℝ)..R, ((f x).re * (d.im + ∫ t in (0 : ℝ)..x, (g t).im) +
          (c.re + ∫ t in (0 : ℝ)..x, (f t).re) * (g x).im)) +
        ∫ x in (0 : ℝ)..R, ((f x).im * (d.re + ∫ t in (0 : ℝ)..x, (g t).re) +
          (c.im + ∫ t in (0 : ℝ)..x, (f t).im) * (g x).re) := by
      rw [← intervalIntegral.integral_add (hi hfr hgi _ _) (hi hfi hgr _ _)]
      refine intervalIntegral.integral_congr fun x hx => ?_
      have hfx := hf.mono_set (hsub hx)
      have hgx := hg.mono_set (hsub hx)
      rw [Complex.add_im, Complex.mul_im, Complex.mul_im, re_prim hfx, re_prim hgx, im_prim hfx, im_prim hgx]
      ring
    rw [h4, h2, h3]; ring

/-! ### The space `H²(0, ∞)` -/

/-- `v ∈ H²(0, ∞)` with `v' = v₁` and `v'' = v₂`: `v, v₁, v₂ ∈ L²(0, ∞)`, `v` is a primitive of `v₁` and `v₁` is a
primitive of `v₂` on `[0, ∞)`. -/
structure IsH2 (v v₁ v₂ : ℝ → ℂ) : Prop where
  mem0 : MemLp v 2 (volume.restrict (Ioi 0))
  mem1 : MemLp v₁ 2 (volume.restrict (Ioi 0))
  mem2 : MemLp v₂ 2 (volume.restrict (Ioi 0))
  prim0 : ∀ x, 0 ≤ x → v x = v 0 + ∫ t in (0 : ℝ)..x, v₁ t
  prim1 : ∀ x, 0 ≤ x → v₁ x = v₁ 0 + ∫ t in (0 : ℝ)..x, v₂ t

lemma ii_of_memLp {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Ioi 0))) {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable g volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  have h1 : MemLp g 2 (volume.restrict (Ioc 0 R)) :=
    hg.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) R)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  exact h1.integrable (by norm_num)

variable {v v₁ v₂ y y₁ y₂ : ℝ → ℂ}

/-- The product rule on `[0, R]` for two functions of `H²(0, ∞)`. -/
lemma IsH2.prod (hv : IsH2 v v₁ v₂) (hy : IsH2 y y₁ y₂) {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in (0 : ℝ)..R, (v₂ x * y x + v₁ x * y₁ x) = v₁ R * y R - v₁ 0 * y 0 := by
  have h := prim_mul (ii_of_memLp hv.mem2 hR) (ii_of_memLp hy.mem1 hR) (v₁ 0) (y 0)
  rw [← hv.prim1 R hR, ← hy.prim0 R hR] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hR] at hx
  rw [← hv.prim1 x hx.1, ← hy.prim0 x hx.1]

/-- **Integration by parts in `H²(0, ∞)`** with vanishing first derivatives at the origin. -/
theorem IsH2.ibp (hv : IsH2 v v₁ v₂) (hy : IsH2 y y₁ y₂) (hv0 : v₁ 0 = 0) (hy0 : y₁ 0 = 0) :
    ∫ x in Ioi 0, v₂ x * y x = ∫ x in Ioi 0, v x * y₂ x := by
  have i1 : IntegrableOn (fun x => v₂ x * y x) (Ioi 0) := hv.mem2.integrable_mul hy.mem0
  have i2 : IntegrableOn (fun x => v x * y₂ x) (Ioi 0) := hv.mem0.integrable_mul hy.mem2
  have i3 : IntegrableOn (fun x => v₁ x * y x) (Ioi 0) := hv.mem1.integrable_mul hy.mem0
  have i4 : IntegrableOn (fun x => v x * y₁ x) (Ioi 0) := hv.mem0.integrable_mul hy.mem1
  have i5 : IntegrableOn (fun x => v₁ x * y₁ x) (Ioi 0) := hv.mem1.integrable_mul hy.mem1
  have hd : IntegrableOn (fun x => v₂ x * y x - v x * y₂ x) (Ioi 0) := i1.sub i2
  have hF : ∀ R, 0 ≤ R → ∫ x in (0 : ℝ)..R, (v₂ x * y x - v x * y₂ x) = v₁ R * y R - v R * y₁ R := fun R hR => by
    have h1 := hv.prod hy hR
    have h2 := hy.prod hv hR
    rw [hv0, zero_mul, sub_zero] at h1
    rw [hy0, zero_mul, sub_zero] at h2
    have hii : ∀ {g : ℝ → ℂ}, IntegrableOn g (Ioi 0) → IntervalIntegrable g volume 0 R := fun hg => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]; exact hg.mono_set Ioc_subset_Ioi_self
    have i1' : IntegrableOn (fun x => v₂ x * y x + v₁ x * y₁ x) (Ioi 0) := i1.add i5
    have i2' : IntegrableOn (fun x => y₂ x * v x + y₁ x * v₁ x) (Ioi 0) :=
      (hy.mem2.integrable_mul hv.mem0).add (hy.mem1.integrable_mul hv.mem1)
    rw [mul_comm (v R), ← h1, ← h2, ← intervalIntegral.integral_sub (hii i1') (hii i2')]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  have hlim : Tendsto (fun R => v₁ R * y R - v R * y₁ R) atTop
      (𝓝 (∫ x in Ioi 0, (v₂ x * y x - v x * y₂ x))) := by
    refine (intervalIntegral_tendsto_integral_Ioi 0 hd tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with R hR
    exact hF R hR
  have hz : ∫ x in Ioi 0, (v₂ x * y x - v x * y₂ x) = 0 := by
    refine IntegrableAtFilter.eq_zero_of_tendsto (μ := volume) (l := atTop) ?_ ?_ hlim
    · exact ⟨Ioi 0, Ioi_mem_atTop 0, i3.sub i4⟩
    · intro s hs
      obtain ⟨b, hb⟩ := mem_atTop_sets.mp hs
      exact measure_mono_top (fun x hx => hb x hx) (Real.volume_Ici (a := b))
  rw [integral_sub i1 i2] at hz
  exact sub_eq_zero.mp hz


/-! ### The Gaussian weight -/

/-- `e^{-ax²/4}`. -/
noncomputable def hw (a x : ℝ) : ℝ := Real.exp (-(a * x ^ 2 / 4))

lemma hw_pos (a x : ℝ) : 0 < hw a x := Real.exp_pos _

lemma hw_sq (a x : ℝ) : hw a x * hw a x = ouW a x := by
  unfold hw ouW; rw [← Real.exp_add]; congr 1; ring

lemma continuous_hw (a : ℝ) : Continuous (hw a) := by unfold hw; fun_prop

lemma hasDerivAt_hw (a x : ℝ) : HasDerivAt (hw a) (-(a * x / 2) * hw a x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(a * y ^ 2 / 4)) (-(a * x / 2)) x := by
    have h2 := (((hasDerivAt_pow 2 x).const_mul a).div_const 4).neg
    refine h2.congr_deriv ?_
    norm_num; ring
  exact h1.exp.congr_deriv (by unfold hw; ring)

lemma hasDerivAt_hw_inv (a x : ℝ) : HasDerivAt (fun y => (hw a y)⁻¹) (a * x / 2 * (hw a x)⁻¹) x := by
  refine ((hasDerivAt_hw a x).inv (hw_pos a x).ne').congr_deriv ?_
  have := (hw_pos a x).ne'
  field_simp

lemma ae_pos_vol : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), 0 < x := ae_restrict_mem measurableSet_Ioi

lemma ouMeasure_ac (a : ℝ) : ouMeasure a ≪ volume.restrict (Ioi 0) := withDensity_absolutelyContinuous _ _

lemma ac_ouMeasure (a : ℝ) : volume.restrict (Ioi 0) ≪ ouMeasure a :=
  withDensity_absolutelyContinuous' (measurable_ouDensity a).aemeasurable
    (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (ouW_pos a x)).ne')

/-- **The weight identifies `L²(m dx)` with `L²(0, ∞)`.** -/
lemma memLp_hw (a : ℝ) {g : ℝ → ℂ} :
    MemLp (fun x => (hw a x : ℂ) * g x) 2 (volume.restrict (Ioi 0)) ↔ MemLp g 2 (ouMeasure a) := by
  have hc : Continuous (fun x => (hw a x : ℂ)) := Complex.continuous_ofReal.comp (continuous_hw a)
  have hci : Continuous (fun x => ((hw a x)⁻¹ : ℂ)) :=
    hc.inv₀ fun x => Complex.ofReal_ne_zero.mpr (hw_pos a x).ne'
  have hm : AEStronglyMeasurable (fun x => (hw a x : ℂ) * g x) (volume.restrict (Ioi 0)) ↔
      AEStronglyMeasurable g (ouMeasure a) := by
    constructor
    · intro h
      have h1 : AEStronglyMeasurable g (volume.restrict (Ioi 0)) := by
        refine (hci.aestronglyMeasurable.mul h).congr (Eventually.of_forall fun x => ?_)
        have := Complex.ofReal_ne_zero.mpr (hw_pos a x).ne'
        simp only [Pi.mul_apply]
        field_simp
      exact h1.mono_ac (ouMeasure_ac a)
    · intro h
      exact hc.aestronglyMeasurable.mul (h.mono_ac (ac_ouMeasure a))
  have hn : ∀ x, ‖(hw a x : ℂ) * g x‖ ^ 2 = ouW a x * ‖g x‖ ^ 2 := fun x => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw_pos a x), mul_pow, sq, hw_sq]
  have key : IntegrableOn (fun x => ouW a x * ‖g x‖ ^ 2) (Ioi 0) ↔ Integrable (fun x => ‖g x‖ ^ 2) (ouMeasure a) := by
    rw [ouMeasure, integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integrable_congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (ouW_pos a x).le, mul_comm]
  constructor
  · intro h
    have h1 := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
    simp only [hn] at h1
    exact (memLp_two_iff_integrable_sq_norm (hm.mp h.aestronglyMeasurable)).mpr (key.mp h1)
  · intro h
    have h1 := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
    refine (memLp_two_iff_integrable_sq_norm (hm.mpr h.aestronglyMeasurable)).mpr ?_
    simp only [hn]
    exact key.mpr h1

/-! ### Elements of the Hermite domain are in `H²` -/

variable {a : ℝ}

/-- `u'' = 𝒜₁u + axu'` in the sense of absolutely continuous functions. -/
theorem ouRepD_prim (ha : 0 < a) (u : ouDomain ha) {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (fun t => (ouGen ha u : ℝ → ℂ) t + ((a * t : ℝ) : ℂ) * ouRepD ha u t) volume 0 R ∧
    ouRepD ha u R = ∫ t in (0 : ℝ)..R, ((ouGen ha u : ℝ → ℂ) t + ((a * t : ℝ) : ℂ) * ouRepD ha u t) := by
  obtain ⟨hD1, -, -, hflux⟩ := ouRep_domain ha u
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℂ, G = (ouGen ha u : ℝ → ℂ) := ⟨_, rfl⟩
  have hGm : MemLp G 2 (ouMeasure a) := by rw [hG]; exact Lp.memLp _
  have := isFiniteMeasure_ouMeasure ha
  have hfi : IntegrableOn (fun t => (ouW a t : ℂ) * G t) (Ioi 0) :=
    AgmonScalar.integrableOn_ouW_mul_complex ha (hGm.integrable (by norm_num))
  have hii : IntervalIntegrable (fun t => (ouW a t : ℂ) * G t) volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]; exact hfi.mono_set Ioc_subset_Ioi_self
  have hfl : ∀ x, 0 ≤ x → ∫ t in (0 : ℝ)..x, (ouW a t : ℂ) * G t = (ouW a x : ℂ) * ouRepD ha u x := fun x hx => by
    rw [hflux x hx, setIntegral_ouMeasure_Ioc hx, hG]
  have hw0 : ∀ x, (ouW a x : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.mpr (ouW_pos a x).ne'
  have hcw : Continuous (fun x => ((ouW a x)⁻¹ : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_ouW a)).inv₀ hw0
  have hcat : Continuous (fun x : ℝ => ((a * x : ℝ) : ℂ)) := by fun_prop
  have hψ : ∀ x, HasDerivAt (fun y => ((ouW a y)⁻¹ : ℂ)) (((a * x : ℝ) : ℂ) * (ouW a x : ℂ)⁻¹) x := fun x => by
    have h1 := ((hasDerivAt_ouW a x).inv (ouW_pos a x).ne').ofReal_comp
    have h2 : (fun y => (((ouW a)⁻¹ y : ℝ) : ℂ)) = fun y => ((ouW a y)⁻¹ : ℂ) := by
      funext y; simp only [Pi.inv_apply, Complex.ofReal_inv]
    rw [h2] at h1
    refine h1.congr_deriv ?_
    have := hw0 x
    push_cast; field_simp
  have hg : IntervalIntegrable (fun x => ((a * x : ℝ) : ℂ) * (ouW a x : ℂ)⁻¹) volume 0 R :=
    (hcat.mul hcw).intervalIntegrable _ _
  have hp : ∀ x, (1 : ℂ) + ∫ t in (0 : ℝ)..x, ((a * t : ℝ) : ℂ) * (ouW a t : ℂ)⁻¹ = (ouW a x : ℂ)⁻¹ := fun x => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hψ t) ((hcat.mul hcw).intervalIntegrable _ _)]
    have h0 : (ouW a 0 : ℂ) = 1 := by unfold ouW; simp
    rw [h0]; simp
  have h := prim_mul hii hg 0 1
  rw [hp, zero_add, hfl R hR, zero_mul, sub_zero] at h
  have h2 : (ouW a R : ℂ) * ouRepD ha u R * (ouW a R : ℂ)⁻¹ = ouRepD ha u R := by have := hw0 R; field_simp
  rw [h2] at h
  have hIcc : uIcc 0 R ⊆ Ici 0 := by rw [uIcc_of_le hR]; exact Icc_subset_Ici_self
  rw [← hG]
  refine ⟨?_, ?_⟩
  · refine IntervalIntegrable.add ?_ ((hcat.continuousOn.mul (hD1.mono hIcc)).intervalIntegrable)
    refine (hii.continuousOn_mul hcw.continuousOn).congr (fun x _ => ?_)
    have := hw0 x
    field_simp
  · rw [← h]
    refine intervalIntegral.integral_congr fun x hx => ?_
    have hx0 : 0 ≤ x := hIcc hx
    have := hw0 x
    rw [hp, zero_add, hfl x hx0]
    field_simp

/-- The three functions of the `H²` description. -/
noncomputable def dv0 (ha : 0 < a) (u : ouDomain ha) (x : ℝ) : ℂ := (hw a x : ℂ) * ouRep ha u x

noncomputable def dv1 (ha : 0 < a) (u : ouDomain ha) (x : ℝ) : ℂ :=
  (hw a x : ℂ) * (ouRepD ha u x - ((a / 2 : ℝ) : ℂ) * ((x : ℂ) * ouRep ha u x))

noncomputable def dv2 (ha : 0 < a) (u : ouDomain ha) (x : ℝ) : ℂ :=
  (hw a x : ℂ) * ((ouGen ha u : ℝ → ℂ) x + ((a ^ 2 * x ^ 2 / 4 - a / 2 : ℝ) : ℂ) * ouRep ha u x)

lemma memLp_x2 (ha : 0 < a) (u : ouDomain ha) :
    MemLp (fun x => ((x ^ 2 : ℝ) : ℂ) * ouRep ha u x) 2 (ouMeasure a) := by
  have h1 : MemLp (fun x => ((a * x ^ 2 : ℝ) : ℂ) * ouRep ha u x) 2 (ouMeasure a) :=
    (memLp_congr_ae (ax2Op_ae ha u)).mp (Lp.memLp _)
  refine (h1.const_mul ((a⁻¹ : ℝ) : ℂ)).ae_eq (Eventually.of_forall fun x => ?_)
  have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  dsimp only
  push_cast; field_simp

/-- **`v = e^{-ax²/4}u ∈ H²(0, ∞)`, `v'(0) = 0`, `x²v ∈ L²(0, ∞)`** for `u` in the Hermite domain. -/
theorem isH2_of_domain (ha : 0 < a) (u : ouDomain ha) :
    IsH2 (dv0 ha u) (dv1 ha u) (dv2 ha u) ∧ dv1 ha u 0 = 0 ∧
      MemLp (fun x => ((x ^ 2 : ℝ) : ℂ) * dv0 ha u x) 2 (volume.restrict (Ioi 0)) := by
  obtain ⟨hD1, hD0, hD, -⟩ := ouRep_domain ha u
  have hc := (ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).1
  have hL : MemLp (ouRep ha (u : Lp ℂ 2 (ouMeasure a))) 2 (ouMeasure a) := memLp_ouRep ha u
  have hcw : Continuous (fun x => (hw a x : ℂ)) := Complex.continuous_ofReal.comp (continuous_hw a)
  have hdw : ∀ x, HasDerivAt (fun y => (hw a y : ℂ)) (((-(a * x / 2) * hw a x : ℝ)) : ℂ) x := fun x =>
    (hasDerivAt_hw a x).ofReal_comp
  have hw0 : hw a 0 = 1 := by unfold hw; simp
  have hcc : ∀ {R : ℝ}, 0 ≤ R → uIcc 0 R ⊆ Ici 0 := fun hR => by rw [uIcc_of_le hR]; exact Icc_subset_Ici_self
  have c1 : ContinuousOn (dv1 ha u) (Ici 0) := by
    unfold dv1
    exact hcw.continuousOn.mul (hD1.sub (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul hc)))
  have m2 : MemLp (dv2 ha u) 2 (volume.restrict (Ioi 0)) := by
    unfold dv2
    refine (memLp_hw a).mpr ?_
    refine (Lp.memLp (ouGen ha u)).add ?_
    refine (((memLp_x2 ha u).const_mul ((a ^ 2 / 4 : ℝ) : ℂ)).sub (hL.const_mul ((a / 2 : ℝ) : ℂ))).ae_eq
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; push_cast; ring
  refine ⟨⟨(memLp_hw a).mpr hL, ?_, m2, fun R hR => ?_, fun R hR => ?_⟩, ?_, ?_⟩
  · unfold dv1
    exact (memLp_hw a).mpr ((ouRepD_L2 ha u).1.sub ((ouRep_moment_L2 ha u).1.const_mul _))
  · have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := dv0 ha u) (f' := dv1 ha u) hR
      (by unfold dv0; exact hcw.continuousOn.mul (hc.mono Icc_subset_Ici_self))
      (fun x hx => by
        refine ((hdw x).fun_mul (hD x hx.1)).congr_deriv ?_
        unfold dv1; push_cast; ring)
      ((c1.mono (hcc hR)).intervalIntegrable)
    rw [h1]; ring
  · obtain ⟨hi, hp⟩ := ouRepD_prim ha u hR
    have hgc : Continuous (fun x : ℝ => ((-(a * x / 2) * hw a x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((by fun_prop : Continuous fun x : ℝ => -(a * x / 2)).mul (continuous_hw a))
    have hpw : ∀ x, (1 : ℂ) + ∫ t in (0 : ℝ)..x, ((-(a * t / 2) * hw a t : ℝ) : ℂ) = (hw a x : ℂ) := fun x => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdw t) (hgc.intervalIntegrable _ _), hw0]
      simp
    have h1 := prim_mul hi (hgc.intervalIntegrable 0 R) 0 1
    rw [hpw, zero_add, ← hp, zero_mul, sub_zero] at h1
    -- the classical part
    have hq : ContinuousOn (fun x : ℝ => (hw a x : ℂ) * (((a / 2 : ℝ) : ℂ) * ((x : ℂ) * ouRep ha u x))) (Icc 0 R) :=
      hcw.continuousOn.mul (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul (hc.mono Icc_subset_Ici_self)))
    have hq' : ContinuousOn (fun x : ℝ => (hw a x : ℂ) * (((a / 2 - a ^ 2 * x ^ 2 / 4 : ℝ) : ℂ) * ouRep ha u x +
        ((a * x / 2 : ℝ) : ℂ) * ouRepD ha u x)) (Ici 0) :=
      hcw.continuousOn.mul (((by fun_prop : Continuous fun x : ℝ => ((a / 2 - a ^ 2 * x ^ 2 / 4 : ℝ) : ℂ)).continuousOn.mul hc).add
        ((by fun_prop : Continuous fun x : ℝ => ((a * x / 2 : ℝ) : ℂ)).continuousOn.mul hD1))
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun x : ℝ => (hw a x : ℂ) * (((a / 2 : ℝ) : ℂ) * ((x : ℂ) * ouRep ha u x)))
      (f' := fun x : ℝ => (hw a x : ℂ) * (((a / 2 - a ^ 2 * x ^ 2 / 4 : ℝ) : ℂ) * ouRep ha u x +
        ((a * x / 2 : ℝ) : ℂ) * ouRepD ha u x)) hR hq
      (fun x hx => by
        have h3 := (hdw x).fun_mul (((hasDerivAt_id x).ofReal_comp.fun_mul (hD x hx.1)).const_mul ((a / 2 : ℝ) : ℂ))
        refine h3.congr_deriv ?_
        simp only [id_eq]
        push_cast; ring)
      ((hq'.mono (hcc hR)).intervalIntegrable)
    have hiB : IntervalIntegrable (fun x : ℝ => (hw a x : ℂ) * (((a / 2 - a ^ 2 * x ^ 2 / 4 : ℝ) : ℂ) * ouRep ha u x +
        ((a * x / 2 : ℝ) : ℂ) * ouRepD ha u x)) volume 0 R := (hq'.mono (hcc hR)).intervalIntegrable
    have hiA : IntervalIntegrable (fun x => ((ouGen ha u : ℝ → ℂ) x + ((a * x : ℝ) : ℂ) * ouRepD ha u x) * (hw a x : ℂ) +
        ouRepD ha u x * ((-(a * x / 2) * hw a x : ℝ) : ℂ)) volume 0 R :=
      (hi.mul_continuousOn hcw.continuousOn).add
        ((hD1.mono (hcc hR)).mul hgc.continuousOn).intervalIntegrable
    have h4 : ∫ x in (0 : ℝ)..R, (((ouGen ha u : ℝ → ℂ) x + ((a * x : ℝ) : ℂ) * ouRepD ha u x) * (hw a x : ℂ) +
        ouRepD ha u x * ((-(a * x / 2) * hw a x : ℝ) : ℂ)) = ouRepD ha u R * (hw a R : ℂ) := by
      rw [← h1]
      refine intervalIntegral.integral_congr fun x hx => ?_
      have hx0 : 0 ≤ x := hcc hR hx
      rw [hpw, zero_add, ← (ouRepD_prim ha u hx0).2]
    have h5 : dv1 ha u 0 = 0 := by unfold dv1; rw [hD0]; simp
    rw [h5, zero_add]
    have h6 : ∫ x in (0 : ℝ)..R, dv2 ha u x = (ouRepD ha u R * (hw a R : ℂ)) -
        ((hw a R : ℂ) * (((a / 2 : ℝ) : ℂ) * ((R : ℂ) * ouRep ha u R)) -
          (hw a 0 : ℂ) * (((a / 2 : ℝ) : ℂ) * (((0 : ℝ) : ℂ) * ouRep ha u 0))) := by
      rw [← h4, ← h2, ← intervalIntegral.integral_sub hiA hiB]
      refine intervalIntegral.integral_congr fun x _ => ?_
      unfold dv2; push_cast; ring
    rw [h6]; unfold dv1; push_cast; ring
  · unfold dv1; rw [hD0]; simp
  · refine ((memLp_hw a).mpr (memLp_x2 ha u)).ae_eq (Eventually.of_forall fun x => ?_)
    unfold dv0; ring

/-! ### `H²` functions with the Neumann condition are in the Hermite domain -/

/-- The Hermite coefficients in terms of `v = e^{-ax²/4}F`. -/
lemma coeff_eq (ha : 0 < a) (n : ℕ) (F : Lp ℂ 2 (ouMeasure a)) {V : ℝ → ℂ}
    (hV : ∀ᵐ x ∂(volume.restrict (Ioi 0)), V x = (hw a x : ℂ) * F x) :
    ((hermiteBasis ha).repr F : ℕ → ℂ) n =
      ∫ x in Ioi 0, V x * dv0 ha ⟨hermiteBasis ha n, hermiteBasis_mem_ouDomain ha n⟩ x := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def, integral_ouMeasure]
  refine integral_congr_ae ?_
  filter_upwards [hV, ac_ouMeasure a (hermiteBasis_apply ha n), ae_pos_vol] with x h1 h2 h3
  rw [h1, RCLike.inner_apply, h2]
  unfold dv0
  rw [BurnRows.ouRep_hermiteBasis ha n (le_of_lt h3), Complex.conj_ofReal, Complex.real_smul, ← hw_sq]
  push_cast; ring

/-- **A function with `v = e^{-ax²/4}f ∈ H²(0, ∞)`, `x²v ∈ L²(0, ∞)`, `v'(0) = 0` lies in the Hermite domain, and
`𝒜₁f = e^{ax²/4}(v'' − (a²x²/4 − a/2)v)`.** -/
theorem domain_of_isH2 (ha : 0 < a) (f : Lp ℂ 2 (ouMeasure a)) {v v₁ v₂ : ℝ → ℂ}
    (hf : ∀ᵐ x ∂(volume.restrict (Ioi 0)), v x = (hw a x : ℂ) * f x) (hv : IsH2 v v₁ v₂) (hv0 : v₁ 0 = 0)
    (hx : MemLp (fun x => ((x ^ 2 : ℝ) : ℂ) * v x) 2 (volume.restrict (Ioi 0))) :
    ∃ h : f ∈ ouDomain ha, ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      (hw a x : ℂ) * (ouGen ha ⟨f, h⟩ : ℝ → ℂ) x = v₂ x - ((a ^ 2 * x ^ 2 / 4 - a / 2 : ℝ) : ℂ) * v x := by
  have hqv : MemLp (fun x => ((a ^ 2 * x ^ 2 / 4 - a / 2 : ℝ) : ℂ) * v x) 2 (volume.restrict (Ioi 0)) := by
    refine ((hx.const_mul ((a ^ 2 / 4 : ℝ) : ℂ)).sub (hv.mem0.const_mul ((a / 2 : ℝ) : ℂ))).ae_eq
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; push_cast; ring
  have hw0 : ∀ x, (hw a x : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.mpr (hw_pos a x).ne'
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun x => (hw a x : ℂ)⁻¹ *
      (v₂ x - ((a ^ 2 * x ^ 2 / 4 - a / 2 : ℝ) : ℂ) * v x) := ⟨_, rfl⟩
  have hgm : MemLp g 2 (ouMeasure a) := by
    refine (memLp_hw a).mp ((hv.mem2.sub hqv).ae_eq (Eventually.of_forall fun x => ?_))
    rw [hg]; simp only [Pi.sub_apply]
    rw [← mul_assoc, mul_inv_cancel₀ (hw0 x), one_mul]
  have hgG : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      v₂ x - ((a ^ 2 * x ^ 2 / 4 - a / 2 : ℝ) : ℂ) * v x = (hw a x : ℂ) * (hgm.toLp g : ℝ → ℂ) x := by
    filter_upwards [ac_ouMeasure a hgm.coeFn_toLp] with x h1
    rw [h1, hg]; dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ (hw0 x), one_mul]
  have hcoef : ∀ n : ℕ, -((2 * a * n : ℂ) * ((hermiteBasis ha).repr f : ℕ → ℂ) n) =
      ((hermiteBasis ha).repr (hgm.toLp g) : ℕ → ℂ) n := fun n => by
    obtain ⟨hy, hy0, -⟩ := isH2_of_domain ha ⟨hermiteBasis ha n, hermiteBasis_mem_ouDomain ha n⟩
    rw [coeff_eq ha n f hf, coeff_eq ha n _ hgG]
    have hibp := hv.ibp hy hv0 hy0
    have e2 : ∫ x in Ioi 0, v x * dv2 ha ⟨hermiteBasis ha n, hermiteBasis_mem_ouDomain ha n⟩ x =
        ∫ x in Ioi 0, (-(2 * a * n : ℂ) * (v x * dv0 ha ⟨hermiteBasis ha n, hermiteBasis_mem_ouDomain ha n⟩ x) +
          ((a ^ 2 * x ^ 2 / 4 - a / 2 : ℝ) : ℂ) * v x *
            dv0 ha ⟨hermiteBasis ha n, hermiteBasis_mem_ouDomain ha n⟩ x) := by
      refine integral_congr_ae ?_
      have h3 : (ouGen ha ⟨hermiteBasis ha n, hermiteBasis_mem_ouDomain ha n⟩ : ℝ → ℂ) =ᵐ[ouMeasure a]
          fun x => -(2 * a * n : ℂ) * (hermFun a n x : ℂ) := by
        rw [ouGen_hermite]
        filter_upwards [Lp.coeFn_smul (-(2 * a * n : ℂ)) (hermiteBasis ha n : Lp ℂ 2 (ouMeasure a)),
          hermiteBasis_apply ha n] with x h4 h5
        rw [h4, Pi.smul_apply, h5, smul_eq_mul]
      filter_upwards [ac_ouMeasure a h3, ae_pos_vol] with x h4 h5
      unfold dv2 dv0
      rw [h4, BurnRows.ouRep_hermiteBasis ha n (le_of_lt h5)]
      ring
    have i1 : IntegrableOn (fun x => v x * dv0 ha ⟨hermiteBasis ha n, hermiteBasis_mem_ouDomain ha n⟩ x) (Ioi 0) :=
      hv.mem0.integrable_mul hy.mem0
    have i2 : IntegrableOn (fun x => ((a ^ 2 * x ^ 2 / 4 - a / 2 : ℝ) : ℂ) * v x *
        dv0 ha ⟨hermiteBasis ha n, hermiteBasis_mem_ouDomain ha n⟩ x) (Ioi 0) := hqv.integrable_mul hy.mem0
    have i3 : IntegrableOn (fun x => v₂ x * dv0 ha ⟨hermiteBasis ha n, hermiteBasis_mem_ouDomain ha n⟩ x) (Ioi 0) :=
      hv.mem2.integrable_mul hy.mem0
    rw [e2, integral_add (i1.const_mul _) i2, integral_const_mul] at hibp
    have e3 : ∫ x in Ioi 0, (v₂ x - ((a ^ 2 * x ^ 2 / 4 - a / 2 : ℝ) : ℂ) * v x) *
        dv0 ha ⟨hermiteBasis ha n, hermiteBasis_mem_ouDomain ha n⟩ x =
        (∫ x in Ioi 0, v₂ x * dv0 ha ⟨hermiteBasis ha n, hermiteBasis_mem_ouDomain ha n⟩ x) -
        ∫ x in Ioi 0, ((a ^ 2 * x ^ 2 / 4 - a / 2 : ℝ) : ℂ) * v x *
          dv0 ha ⟨hermiteBasis ha n, hermiteBasis_mem_ouDomain ha n⟩ x := by
      rw [← integral_sub i3 i2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      ring
    rw [e3, hibp]; ring
  have hw' : f ∈ ouDomain ha := by
    show Memℓp _ 2
    have := ((hermiteBasis ha).repr (hgm.toLp g)).2.neg
    convert this using 1
    funext n
    show _ = -(((hermiteBasis ha).repr (hgm.toLp g) : ℕ → ℂ) n)
    rw [← hcoef n]; ring
  have hgen : ouGen ha ⟨f, hw'⟩ = hgm.toLp g := by
    apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
    rw [repr_ouGen]
    exact hcoef n
  refine ⟨hw', ?_⟩
  filter_upwards [hgG] with x h1
  rw [hgen, h1]

/-- The membership `v = e^{-ax²/4}f ∈ H²(0, ∞)`, `x²v ∈ L²(0, ∞)`, `v'(0) = 0` in the description of `𝒟₀`. -/
def InD0 (a : ℝ) (f : Lp ℂ 2 (ouMeasure a)) : Prop :=
  ∃ v v₁ v₂ : ℝ → ℂ, (∀ᵐ x ∂(volume.restrict (Ioi 0)), v x = ((Real.exp (-(a * x ^ 2 / 4)) : ℝ) : ℂ) * f x) ∧
    IsH2 v v₁ v₂ ∧ MemLp (fun x => ((x ^ 2 : ℝ) : ℂ) * v x) 2 (volume.restrict (Ioi 0)) ∧ v₁ 0 = 0

/-- **The Hermite domain is the domain of the lemma**: `f ∈ ouDomain` iff `v = e^{-ax²/4}f ∈ H²(0, ∞)`,
`x²v ∈ L²(0, ∞)` and `v'(0) = 0`. -/
theorem mem_ouDomain_iff (ha : 0 < a) (f : Lp ℂ 2 (ouMeasure a)) : f ∈ ouDomain ha ↔ InD0 a f := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := isH2_of_domain ha ⟨f, h⟩
    refine ⟨_, _, _, ?_, h1, h3, h2⟩
    filter_upwards [ac_ouMeasure a (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨f, h⟩)).2.1] with x h4
    rw [h4]; rfl
  · rintro ⟨v, v₁, v₂, h1, h2, h3, h4⟩
    exact (domain_of_isH2 ha f h1 h2 h4 h3).1

/-- **The common domain `𝒟₀`**: the range of the inclusion `𝒟₀ ↪ 𝓗₀` consists of the pairs of functions with the
properties of the lemma. -/
theorem mem_range_dom0Incl_iff (ha : 0 < a) (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) :
    (∃ w : Wave2.dom0Submodule ha, Wave2.dom0Incl ha w = U) ↔ InD0 a U.1 ∧ InD0 a U.2 := by
  rw [← mem_ouDomain_iff ha, ← mem_ouDomain_iff ha]
  constructor
  · rintro ⟨w, rfl⟩
    exact Submodule.mem_prod.mp (Wave2.dom0ToDom ha w).2
  · intro h
    exact ⟨Wave2.dom0OfDom ha ⟨U, Submodule.mem_prod.mpr h⟩, rfl⟩

/-! ### The physical differential expression and its closedness -/

open Wave2 CentralSp

/-- `u, u₁, u₂` are the function, its first and its second derivative of the class `f`: `u ∈ C¹`, `u₁` is absolutely
continuous with derivative `u₂`, and `u₁(0) = 0`. -/
structure IsRep2 (a : ℝ) (f : Lp ℂ 2 (ouMeasure a)) (u u₁ u₂ : ℝ → ℂ) : Prop where
  ae : (f : ℝ → ℂ) =ᵐ[ouMeasure a] u
  cont : ContinuousOn u (Ici 0)
  deriv : ∀ x, 0 < x → HasDerivAt u (u₁ x) x
  neumann : u₁ 0 = 0
  int : ∀ x, 0 ≤ x → IntervalIntegrable u₂ volume 0 x
  prim : ∀ x, 0 ≤ x → u₁ x = ∫ t in (0 : ℝ)..x, u₂ t

variable {K K' : ℝ → ℝ → ℝ}

/-- The components of an element of `𝒟₀` in the Hermite domain. -/
noncomputable def domU (ha : 0 < a) (w : dom0Submodule ha) : ouDomain ha :=
  ⟨(dom0Incl ha w).1, (Submodule.mem_prod.mp (dom0ToDom ha w).2).1⟩

noncomputable def domV (ha : 0 < a) (w : dom0Submodule ha) : ouDomain ha :=
  ⟨(dom0Incl ha w).2, (Submodule.mem_prod.mp (dom0ToDom ha w).2).2⟩

/-- The second derivative of an element of the Hermite domain. -/
noncomputable def repDD (ha : 0 < a) (u : ouDomain ha) (x : ℝ) : ℂ :=
  (ouGen ha u : ℝ → ℂ) x + ((a * x : ℝ) : ℂ) * ouRepD ha u x

lemma isRep2_domain (ha : 0 < a) (u : ouDomain ha) :
    IsRep2 a (u : Lp ℂ 2 (ouMeasure a)) (ouRep ha u) (ouRepD ha u) (repDD ha u) where
  ae := (ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).2.1
  cont := (ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).1
  deriv := (ouRep_domain ha u).2.2.1
  neumann := (ouRep_domain ha u).2.1
  int := fun _ hx => (ouRepD_prim ha u hx).1
  prim := fun _ hx => (ouRepD_prim ha u hx).2

/-- The fixed-space operator is the physical differential expression. -/
lemma fixedCoupledOp_ae {ν b : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Pr : CoupledProfile)
    (w : dom0Submodule ha) :
    ((fixedCoupledOp ha hν1 hν2 b Pr (dom0ToDom ha w)).1 : ℝ → ℂ) =ᵐ[ouMeasure a]
        (fun x => (ν : ℂ) * repDD ha (domU ha w) x - ((b * x : ℝ) : ℂ) * ouRepD ha (domU ha w) x +
          ((Pr.μ - Pr.E x : ℝ) : ℂ) * ouRep ha (domU ha w) x - ((Pr.F x : ℝ) : ℂ) * ouRep ha (domV ha w) x) ∧
      ((fixedCoupledOp ha hν1 hν2 b Pr (dom0ToDom ha w)).2 : ℝ → ℂ) =ᵐ[ouMeasure a]
        (fun x => repDD ha (domV ha w) x - ((b * x : ℝ) : ℂ) * ouRepD ha (domV ha w) x +
          ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * ouRep ha (domU ha w) x +
          ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * ouRep ha (domV ha w) x) := by
  obtain ⟨U, hU⟩ : ∃ U : ouDomain ha, U = domU ha w := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ouDomain ha, V = domV ha w := ⟨_, rfl⟩
  have hν0 : 0 < ν := by linarith
  have eU := (ouRep_spec ha (mem_formDomain_of_ouDomain ha U)).2.1
  have eV := (ouRep_spec ha (mem_formDomain_of_ouDomain ha V)).2.1
  have e1 : (fixedCoupledOp ha hν1 hν2 b Pr (dom0ToDom ha w)).1 =
      (ν : ℂ) • ouGen ha U - (((b - ν * a) : ℝ) : ℂ) • dilOp ha U + Pr.Vm.op U.1 + Pr.Bm.op V.1 := by
    rw [hU, hV]; rfl
  have e2 : (fixedCoupledOp ha hν1 hν2 b Pr (dom0ToDom ha w)).2 =
      ouGen ha V - (((b - a) : ℝ) : ℂ) • dilOp ha V + (Pr.Cm hν0).op U.1 + (Pr.Rm hν0).op V.1 := by
    rw [hU, hV]; rfl
  rw [← hU, ← hV]
  constructor
  · rw [e1]
    filter_upwards [Lp.coeFn_add ((ν : ℂ) • ouGen ha U - (((b - ν * a) : ℝ) : ℂ) • dilOp ha U + Pr.Vm.op U.1)
        (Pr.Bm.op V.1),
      Lp.coeFn_add ((ν : ℂ) • ouGen ha U - (((b - ν * a) : ℝ) : ℂ) • dilOp ha U) (Pr.Vm.op U.1),
      Lp.coeFn_sub ((ν : ℂ) • ouGen ha U) ((((b - ν * a) : ℝ) : ℂ) • dilOp ha U),
      Lp.coeFn_smul (ν : ℂ) (ouGen ha U), Lp.coeFn_smul (((b - ν * a) : ℝ) : ℂ) (dilOp ha U),
      dilOp_ae ha U, Pr.Vm.op_ae U.1, Pr.Bm.op_ae V.1, eU, eV] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.sub_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h6, h7, h8, h9, h10]
    unfold repDD
    simp only [CoupledProfile.Vm, CoupledProfile.Bm, smul_eq_mul]
    push_cast; ring
  · rw [e2]
    filter_upwards [Lp.coeFn_add (ouGen ha V - (((b - a) : ℝ) : ℂ) • dilOp ha V + (Pr.Cm hν0).op U.1)
        ((Pr.Rm hν0).op V.1),
      Lp.coeFn_add (ouGen ha V - (((b - a) : ℝ) : ℂ) • dilOp ha V) ((Pr.Cm hν0).op U.1),
      Lp.coeFn_sub (ouGen ha V) ((((b - a) : ℝ) : ℂ) • dilOp ha V),
      Lp.coeFn_smul (((b - a) : ℝ) : ℂ) (dilOp ha V),
      dilOp_ae ha V, (Pr.Cm hν0).op_ae U.1, (Pr.Rm hν0).op_ae V.1, eU, eV] with x h1 h2 h3 h5 h6 h7 h8 h9 h10
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.sub_apply, h5, Pi.smul_apply, h6, h7, h8, h9, h10]
    unfold repDD
    simp only [CoupledProfile.Cm, CoupledProfile.Rm, smul_eq_mul]
    push_cast; ring

/-- **An operator with a two-sided resolvent at one point is closed.** -/
lemma isClosed_graph {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup D]
    [NormedSpace ℂ D] (ι L : D →L[ℂ] E) (R : E →L[ℂ] D) (z : ℂ) (hr : ∀ g, z • ι (R g) - L (R g) = g)
    (hl : ∀ w, R (z • ι w - L w) = w) : IsClosed {p : E × E | ∃ w : D, ι w = p.1 ∧ L w = p.2} := by
  have e : {p : E × E | ∃ w : D, ι w = p.1 ∧ L w = p.2} = {p : E × E | ι (R (z • p.1 - p.2)) = p.1} := by
    ext p
    constructor
    · rintro ⟨w, h1, h2⟩
      show ι (R (z • p.1 - p.2)) = p.1
      rw [← h1, ← h2, hl]
    · intro h
      have h' : ι (R (z • p.1 - p.2)) = p.1 := h
      refine ⟨R (z • p.1 - p.2), h', ?_⟩
      have h1 := hr (z • p.1 - p.2)
      rw [h'] at h1
      exact sub_right_injective h1
  rw [e]
  exact isClosed_eq (ι.continuous.comp (R.continuous.comp ((continuous_fst.const_smul z).sub continuous_snd)))
    continuous_fst

set_option maxHeartbeats 1200000 in
/-- **Lemma `ampparamv4:domain`, the first assertion** (paper lines 15002–15014): at every large base parameter `β₀` and
for all parameters `t` near `β₀` the physical differential expression

`𝓛_t(u, v) = (νu'' − a_txu' + (μ_t − E_t)u − E_tf_tv, v'' − a_txv' + ν⁻¹E_t(u + f_tv))`

is realized on `𝓗₀ = L²((0, ∞), e^{-a₀x²/2}dx)²` by `Canon.Ldom … t` with the common domain
`𝒟₀ = {U : v = e^{-a₀x²/4}U ∈ H²(0, ∞)², x²v ∈ L², v'(0) = 0}`, and this realization is closed. -/
theorem ampparamv4_domain_final (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β_min : ℝ, ∀ β₀ ≥ β_min, ∃ (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ), 0 < δ ∧
      (∀ U : Canon.H2 (Canon.a K K' ν β₀), (∃ w : dom0Submodule ha₀, dom0Incl ha₀ w = U) ↔
        InD0 (Canon.a K K' ν β₀) U.1 ∧ InD0 (Canon.a K K' ν β₀) U.2) ∧
      ∀ t ∈ Metric.ball β₀ δ,
        IsClosed {p : Canon.H2 (Canon.a K K' ν β₀) × Canon.H2 (Canon.a K K' ν β₀) | ∃ w : dom0Submodule ha₀,
          dom0Incl ha₀ w = p.1 ∧ Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w = p.2} ∧
        ∀ w : dom0Submodule ha₀, ∃ u u₁ u₂ v v₁ v₂ : ℝ → ℂ,
          IsRep2 (Canon.a K K' ν β₀) (dom0Incl ha₀ w).1 u u₁ u₂ ∧
          IsRep2 (Canon.a K K' ν β₀) (dom0Incl ha₀ w).2 v v₁ v₂ ∧
          ((Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w).1 : ℝ → ℂ) =ᵐ[ouMeasure (Canon.a K K' ν β₀)]
            (fun x => (ν : ℂ) * u₂ x - ((Canon.a K K' ν t * x : ℝ) : ℂ) * u₁ x +
              ((Canon.mu K K' ν t - ProfileC1.refE K K' ν t x : ℝ) : ℂ) * u x -
              ((ProfileC1.refE K K' ν t x * ProfileC1.refF K K' ν t x : ℝ) : ℂ) * v x) ∧
          ((Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w).2 : ℝ → ℂ) =ᵐ[ouMeasure (Canon.a K K' ν β₀)]
            (fun x => v₂ x - ((Canon.a K K' ν t * x : ℝ) : ℂ) * v₁ x +
              ((ν⁻¹ * ProfileC1.refE K K' ν t x : ℝ) : ℂ) * (u x + ((ProfileC1.refF K K' ν t x : ℝ) : ℂ) * v x)) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_c, hcanon⟩ := Canon.ampparamv4_domain_canon hF hν1 hν2 (le_refl pocketN0)
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := Canon.canon_central_static_family hF hν1 hν2
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, _, _, _, _, hasm⟩ := hasm_all ν hνI
  refine ⟨max β_c (max (β_st + 1) (β_asm + 1)), fun β₀ hβ₀ => ?_⟩
  have h1 : β_c ≤ β₀ := (le_max_left _ _).trans hβ₀
  have h2 : β_st + 1 ≤ β₀ := (le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)
  have h3 : β_asm + 1 ≤ β₀ := (le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)
  obtain ⟨ha₀, δ, hδ, -, -, hres, -⟩ := hcanon β₀ h1
  refine ⟨ha₀, min δ 1, lt_min hδ one_pos, fun U => mem_range_dom0Incl_iff ha₀ U, fun t ht => ?_⟩
  have ht1 : t ∈ Metric.ball β₀ δ := Metric.ball_subset_ball (min_le_left _ _) ht
  have ht2 : |t - β₀| < 1 := by
    have := Metric.mem_ball.mp ht
    rw [Real.dist_eq] at this
    exact lt_of_lt_of_le this (min_le_right _ _)
  have ht3 : β₀ - 1 ≤ t := by have := (abs_lt.mp ht2).1; linarith
  have hprof : ∀ s, β_st ≤ s → Canon.IsCanonProf K K' ν s (Canon.prof K K' ν s) := fun s hs => by
    obtain ⟨ha_s, hs2⟩ := hst s hs
    exact (hs2 ha_s).2.1
  refine ⟨?_, fun w => ?_⟩
  · have hz : (((1 / 32 : ℝ) * Canon.a K K' ν β₀ : ℝ) : ℂ) ∈ Metric.sphere (0 : ℂ) ((1 / 32 : ℝ) * Canon.a K K' ν β₀) := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    obtain ⟨hr, hl, -⟩ := (hres _ (Or.inl (Or.inl hz))).2 t ht1
    exact isClosed_graph _ _ _ _ hr hl
  · have hct := hprof t (by linarith)
    have hL : Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w =
        fixedCoupledOp ha₀ hν1 hν2.le (Canon.a K K' ν t) (Canon.prof K K' ν t) (dom0ToDom ha₀ w) :=
      Canon.Ldom_eq_fixedCoupledOp hν1 hν2 ha₀
        (fun ξ => ((hasm β₀ (by linarith)).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).1)
        (fun ξ => ((hasm β₀ (by linarith)).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).2)
        (fun ξ => ((hasm t (by linarith)).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).1)
        (fun ξ => ((hasm t (by linarith)).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).2) (hprof β₀ (by linarith)) hct w
    obtain ⟨e1, e2⟩ := fixedCoupledOp_ae (b := Canon.a K K' ν t) ha₀ hν1 hν2.le (Canon.prof K K' ν t) w
    have hE : ∀ x, 0 < x → (Canon.prof K K' ν t).E x = ProfileC1.refE K K' ν t x := fun x hx => by
      rw [hct.1]; unfold profE ProfileC1.refE ProfileC1.refW; rw [max_eq_left hx.le]
    have hFx : ∀ x, 0 < x → (Canon.prof K K' ν t).F x = ProfileC1.refE K K' ν t x * ProfileC1.refF K K' ν t x :=
      fun x hx => by
        rw [hct.2.2]; dsimp only
        unfold profE ProfileC1.refE ProfileC1.refW ProfileC1.refF; rw [max_eq_left hx.le]
    refine ⟨_, _, _, _, _, _, isRep2_domain ha₀ (domU ha₀ w), isRep2_domain ha₀ (domV ha₀ w), ?_, ?_⟩
    · rw [hL]
      filter_upwards [e1, ae_ouMeasure_of_pos (P := fun x => 0 < x) fun x hx => hx] with x h4 h5
      rw [h4, hE x h5, hFx x h5, hct.2.1]
    · rw [hL]
      filter_upwards [e2, ae_ouMeasure_of_pos (P := fun x => 0 < x) fun x hx => hx] with x h4 h5
      rw [h4, hE x h5, hFx x h5]; push_cast; ring

end ThermoBlowup.DomainDesc
