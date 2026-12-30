/-
# Task P (round 5), M2 part 2: the hot thermal term of the sector reduction

In the zone identity of the reduction (`zone_identity`), the hot thermal term is
`H_t = ∫_{x_c}^∞ m u·(((1 − ν)(z − a) − μ)φ̄ − (1 − ν)ax(φ̄' − axφ̄))`, `u = Φ_zG` (fuel),
`φ = Γ_{z̄}F` (thermal), with `F, G` supported in the cut window `[x_c, B]`. The paper bounds it
through the "remaining thermal derivative kernel" `|k̂_z| ≤ C√R(1 + t²)` integrated against the
restored native column (`∫(1 + x²)|𝔑| ≤ CZ²`), with the prefactor `1/(νP)`. Here:

* `point_L1`: the Agmon point bound with an `L¹` source,
  `|√m(x)(Φ_wg)(x)| ≤ 128|w|^{−1/2}∫_p^q √m|g|` for `g` supported in `[p, q]`;
* `therm_deriv_sup`: the thermal derivative bound from the flux identity,
  `√m(x)|φ'(x)| ≤ √(2K² + 2)‖F‖/√(ax)` when `|w|‖φ‖ ≤ K‖F‖`;
* `rows_col_L1`: the weighted `L¹` norm of the fuel column on the cut,
  `∫_{x_c}^∞ (1 + x²)|√m u| ≤ C_{L1}Z²/(νP²)·∫_{x_c}^B √m|G|` (cut identification and
  `native_L1`);
* `rows_hot_term_le`: `|H_t| ≤ K_φ·C_{L1}Z²/(νP²)·∫√m|G|`, with
  `K_φ = 128(|z| + a² + a + 1)|z|^{−1/2}∫√m|F| + √(2·16² + 2)·√a‖F‖`.

With `∫_{window}√m|F| ≤ √(2Z/P)‖F‖` and `‖F‖, ‖G‖ ≤ (5/4)P‖f‖, (5/4)P‖h‖` this is
`O(κZ³ + √aZ^{5/2}P^{−1/2})‖f‖‖h‖` (`κ = √|z|/P`).
-/
import ThermoBlowup.SectorRed3
import ThermoBlowup.SectorFrame3
import ThermoBlowup.CutDecomp4
import ThermoBlowup.RedThermAnnulus
import ThermoBlowup.GeomCentral

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.SectorRed

open SectorGreen SectorGreen.Robin SectorGreen.Native CutIdent AgmonScalar CutDecomp GreenIdent
  SectorFrame

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### The point bound with an `L¹` source -/

/-- **The Agmon point bound with an `L¹` source**: for `g = g_r` a.e., `g_r` continuous on `[p, q]`
and zero off it (`0 ≤ p`), `|√m(x)(Φ_wg)(x)| ≤ 128|w|^{−1/2}∫_p^q e^{−ay²/4}|g_r|`. -/
theorem point_L1 (D : ScalarData a) {w : ℂ} (hw : D.Good w) {g : 𝓗} {gr : ℝ → ℂ}
    (hgg : (g : ℝ → ℂ) =ᵐ[ouMeasure a] gr) {p q : ℝ}
    (hgs : ∀ y, y ∉ Icc p q → gr y = 0) (hgc : ContinuousOn gr (Icc p q)) {x : ℝ} (hx : 0 ≤ x) :
    ‖conjRep D.ha (D.inv w g) x‖ ≤
      128 / √‖w‖ * ∫ y in Icc p q, Real.exp (-(a * y ^ 2) / 4) * ‖gr y‖ := by
  have ha := D.ha
  have hR := hw.pos
  rw [ScalarData.kernel_integral_repr hw hx g]
  have hae : ∀ᵐ y ∂(volume.restrict (Ioi 0)), (g : ℝ → ℂ) y = gr y :=
    (ouMeasure_ac a).ae_le hgg
  set wgt : ℝ → ℝ := fun y => Real.exp (-(a * y ^ 2) / 4) * ‖gr y‖ with hwd
  have hwc : ContinuousOn wgt (Icc p q) :=
    (Real.continuous_exp.comp (by fun_prop : Continuous fun y : ℝ => -(a * y ^ 2) / 4)
      ).continuousOn.mul (continuous_norm.comp_continuousOn hgc)
  have hwI : IntegrableOn wgt (Icc p q) := hwc.integrableOn_compact isCompact_Icc
  have hw0 : ∀ y, 0 ≤ wgt y := fun y => by simp only [hwd]; positivity
  -- the pointwise bound of the integrand
  have hpt : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      ‖D.kernel w x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * (g : ℝ → ℂ) y)‖ ≤
        (Icc p q).indicator (fun y => 128 / √‖w‖ * wgt y) y := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with y hy hy0
    rw [hy]
    by_cases hyS : y ∈ Icc p q
    · rw [indicator_of_mem hyS, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have hk := ScalarData.kernel_bound' hw hx (le_of_lt hy0)
      have hk' : ‖D.kernel w x y‖ ≤ 128 / √‖w‖ := hk.trans (by
        have : Real.exp (-(√‖w‖ / 65 * |x - y|)) ≤ 1 := Real.exp_le_one_iff.mpr (by
          have := Real.sqrt_nonneg ‖w‖; have := abs_nonneg (x - y); nlinarith)
        have h0 : 0 ≤ 128 / √‖w‖ := by positivity
        nlinarith)
      simp only [hwd]
      calc ‖D.kernel w x y‖ * (Real.exp (-(a * y ^ 2) / 4) * ‖gr y‖)
          ≤ 128 / √‖w‖ * (Real.exp (-(a * y ^ 2) / 4) * ‖gr y‖) :=
            mul_le_mul_of_nonneg_right hk' (by positivity)
        _ = _ := rfl
    · rw [hgs y hyS, indicator_of_notMem hyS]; simp
  have hwI' : IntegrableOn (fun y => 128 / √‖w‖ * wgt y) (Icc p q) := hwI.const_mul _
  have hIndI : Integrable ((Icc p q).indicator fun y => 128 / √‖w‖ * wgt y) :=
    hwI'.integrable_indicator measurableSet_Icc
  have hInd : IntegrableOn ((Icc p q).indicator fun y => 128 / √‖w‖ * wgt y) (Ioi 0) :=
    hIndI.integrableOn
  calc ‖∫ y in Ioi 0, D.kernel w x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * (g : ℝ → ℂ) y)‖
      ≤ ∫ y in Ioi 0, (Icc p q).indicator (fun y => 128 / √‖w‖ * wgt y) y :=
        norm_integral_le_of_norm_le hInd hpt
    _ ≤ ∫ y, (Icc p q).indicator (fun y => 128 / √‖w‖ * wgt y) y :=
        setIntegral_le_integral hIndI
          (Eventually.of_forall fun y => indicator_nonneg (fun y _ => by
            have := hw0 y; positivity) y)
    _ = ∫ y in Icc p q, 128 / √‖w‖ * wgt y := integral_indicator measurableSet_Icc
    _ = 128 / √‖w‖ * ∫ y in Icc p q, wgt y := integral_const_mul _ _

/-! ### The thermal derivative bound from the flux identity -/

/-- **The derivative bound**: for `wφ − 𝒜₁φ = F` with `|w|‖φ‖ ≤ K‖F‖`,
`√m(x)|φ'(x)| ≤ √(2K² + 2)‖F‖/√(ax)` for `x > 0`. -/
theorem therm_deriv_sup (ha : 0 < a) (φ : ouDomain ha) {w : ℂ} {F : 𝓗}
    {f : ℝ → ℂ} (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hFf : (F : ℝ → ℂ) =ᵐ[ouMeasure a] f)
    (hfc : ContinuousOn f (Ioi 0)) {K : ℝ} (hwφ : ‖w‖ * ‖(φ : 𝓗)‖ ≤ K * ‖F‖)
    {x : ℝ} (hx0 : 0 < x) :
    Real.exp (-(a * x ^ 2) / 4) * ‖ouRepD ha φ x‖ ≤
      √(2 * K ^ 2 + 2) * ‖F‖ / √(a * x) := by
  have hflux := therm_flux ha φ hφ hFf hx0.le
  have hform := mem_formDomain_of_ouDomain ha φ
  have hrep := ouRep_spec ha hform
  set ph := ouRep ha (φ : 𝓗) with hph
  -- integrability on `(x, ∞)`
  have hsub : Ioi x ⊆ Ioi 0 := Ioi_subset_Ioi hx0.le
  have hφ2 : IntegrableOn (fun t => ouW a t * ‖ph t‖ ^ 2) (Ioi 0) :=
    memLp_ouW_sq ((Lp.memLp (φ : 𝓗)).ae_eq hrep.2.1)
  have hf2 : IntegrableOn (fun t => ouW a t * ‖f t‖ ^ 2) (Ioi 0) :=
    memLp_ouW_sq ((Lp.memLp F).ae_eq hFf)
  have hφc : ContinuousOn ph (Ioi 0) := hrep.1.mono Ioi_subset_Ici_self
  set g : ℝ → ℂ := fun t => w * ph t - f t with hg
  have hgc : ContinuousOn g (Ioi 0) := (continuousOn_const.mul hφc).sub hfc
  have hgle : ∀ t, ‖g t‖ ^ 2 ≤ 2 * (‖w‖ ^ 2 * ‖ph t‖ ^ 2) + 2 * ‖f t‖ ^ 2 := by
    intro t
    have k := norm_sub_le (w * ph t) (f t)
    rw [norm_mul] at k
    nlinarith [norm_nonneg (g t), norm_nonneg (f t), mul_nonneg (norm_nonneg w)
      (norm_nonneg (ph t)), sq_nonneg (‖w‖ * ‖ph t‖ - ‖f t‖)]
  have hg2 : IntegrableOn (fun t => ouW a t * ‖g t‖ ^ 2) (Ioi 0) := by
    refine Integrable.mono' ((hφ2.const_mul (2 * ‖w‖ ^ 2)).add (hf2.const_mul 2)) ?_ ?_
    · exact ((continuous_ouW a).continuousOn.mul
        ((continuous_norm.comp_continuousOn hgc).pow 2)).aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t _ => ?_)
      have hm := ouW_pos a t
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp only [Pi.add_apply]
      nlinarith [hgle t]
  -- `∫_x^∞ m|g|² ≤ (2K² + 2)‖F‖²`
  have hnF := norm_sq_eq_setIntegral F hFf
  have hnφ := norm_sq_eq_setIntegral (φ : 𝓗) hrep.2.1
  have hgint : ∫ t in Ioi x, ouW a t * ‖g t‖ ^ 2 ≤ (2 * K ^ 2 + 2) * ‖F‖ ^ 2 := by
    calc ∫ t in Ioi x, ouW a t * ‖g t‖ ^ 2 ≤ ∫ t in Ioi 0, ouW a t * ‖g t‖ ^ 2 :=
          setIntegral_mono_set hg2 (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ =>
            mul_nonneg (ouW_pos a t).le (sq_nonneg _)) (Eventually.of_forall hsub)
      _ ≤ ∫ t in Ioi 0, (2 * ‖w‖ ^ 2 * (ouW a t * ‖ph t‖ ^ 2) + 2 * (ouW a t * ‖f t‖ ^ 2)) := by
          refine setIntegral_mono_on hg2 ((hφ2.const_mul _).add (hf2.const_mul _))
            measurableSet_Ioi fun t _ => ?_
          have hm := ouW_pos a t
          nlinarith [hgle t]
      _ = 2 * ‖w‖ ^ 2 * ‖(φ : 𝓗)‖ ^ 2 + 2 * ‖F‖ ^ 2 := by
          rw [integral_add (hφ2.const_mul _) (hf2.const_mul _), integral_const_mul,
            integral_const_mul, ← hnφ, ← hnF]
      _ ≤ (2 * K ^ 2 + 2) * ‖F‖ ^ 2 := by
          have h2 : (‖w‖ * ‖(φ : 𝓗)‖) ^ 2 ≤ (K * ‖F‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hwφ 2
          nlinarith [sq_nonneg ‖F‖]
  -- `∫_x^∞ m ≤ m(x)/(ax)`
  have hmills : ∫ t in Ioi x, ouW a t ≤ ouW a x / (a * x) := by
    have h := mills_ratio (c := a / 2) (by positivity) hx0
    have e1 : ∫ t in Ioi x, ouW a t = ∫ t in Ioi x, Real.exp (-(a / 2) * t ^ 2) := by
      congr 1; funext t; unfold ouW; ring_nf
    have e2 : Real.exp (-(a / 2) * x ^ 2) / (2 * (a / 2) * x) = ouW a x / (a * x) := by
      unfold ouW; ring_nf
    rw [e1, ← e2]; exact h
  -- the flux and Cauchy–Schwarz
  have hmint : IntegrableOn (fun t => ouW a t) (Ioi x) := by
    have := (integrable_exp_neg_mul_sq (b := a / 2) (by positivity)).integrableOn (s := Ioi x)
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    unfold ouW; ring_nf
  have hsq : ∀ t, Real.sqrt (ouW a t) ^ 2 = ouW a t := fun t => Real.sq_sqrt (ouW_pos a t).le
  have hCS : ∫ t in Ioi x, Real.sqrt (ouW a t) * (Real.sqrt (ouW a t) * ‖g t‖) ≤
      Real.sqrt (∫ t in Ioi x, Real.sqrt (ouW a t) ^ 2) *
        Real.sqrt (∫ t in Ioi x, (Real.sqrt (ouW a t) * ‖g t‖) ^ 2) := by
    refine integral_mul_le_sqrt_measure (ae_of_all _ fun t => Real.sqrt_nonneg _)
      (ae_of_all _ fun t => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_ ?_ ?_
    · simp only [hsq]; exact hmint
    · simp only [mul_pow, hsq]; exact hg2.mono_set hsub
    · simp only [← mul_assoc, ← sq, hsq]
      refine Integrable.mono' ((hmint.add (hg2.mono_set hsub)).div_const 1) ?_ ?_
      · exact ((continuous_ouW a).continuousOn.mul (continuous_norm.comp_continuousOn
          (hgc.mono hsub))).aestronglyMeasurable measurableSet_Ioi
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t _ => ?_)
        have hm := ouW_pos a t
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        simp only [Pi.add_apply, div_one]
        nlinarith [sq_nonneg (‖g t‖ - 1), norm_nonneg (g t)]
  simp only [hsq, mul_pow, ← mul_assoc, ← sq] at hCS
  have hnorm : ‖(ouW a x : ℂ) * ouRepD ha φ x‖ ≤ ∫ t in Ioi x, ouW a t * ‖g t‖ := by
    rw [hflux, norm_neg]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ouW_pos a t)]
  have hmx := ouW_pos a x
  have hlhs : ‖(ouW a x : ℂ) * ouRepD ha φ x‖ = ouW a x * ‖ouRepD ha φ x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmx]
  rw [hlhs] at hnorm
  have hkey : ouW a x * ‖ouRepD ha φ x‖ ≤
      Real.sqrt (ouW a x / (a * x)) * Real.sqrt ((2 * K ^ 2 + 2) * ‖F‖ ^ 2) := by
    refine hnorm.trans (hCS.trans ?_)
    exact mul_le_mul (Real.sqrt_le_sqrt hmills) (Real.sqrt_le_sqrt hgint) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  -- conclude
  have hsqm : Real.exp (-(a * x ^ 2) / 4) = Real.sqrt (ouW a x) := by
    rw [show ouW a x = Real.exp (-(a * x ^ 2) / 4) ^ 2 by
      unfold ouW; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring,
      Real.sqrt_sq (Real.exp_pos _).le]
  rw [hsqm]
  set s := Real.sqrt (ouW a x) with hs
  have hsm : 0 < s := Real.sqrt_pos.mpr hmx
  have hss : s * s = ouW a x := Real.mul_self_sqrt hmx.le
  have hax : 0 < a * x := mul_pos ha hx0
  have hr1 : Real.sqrt (ouW a x / (a * x)) = s / Real.sqrt (a * x) :=
    Real.sqrt_div' _ hax.le
  have hr2 : Real.sqrt ((2 * K ^ 2 + 2) * ‖F‖ ^ 2) = √(2 * K ^ 2 + 2) * ‖F‖ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  rw [hr1, hr2, ← hss] at hkey
  have h3 : s * (s * ‖ouRepD ha φ x‖) ≤ s * (√(2 * K ^ 2 + 2) * ‖F‖ / Real.sqrt (a * x)) := by
    calc s * (s * ‖ouRepD ha φ x‖) = s * s * ‖ouRepD ha φ x‖ := by ring
      _ ≤ s / Real.sqrt (a * x) * (√(2 * K ^ 2 + 2) * ‖F‖) := hkey
      _ = s * (√(2 * K ^ 2 + 2) * ‖F‖ / Real.sqrt (a * x)) := by ring
  exact le_of_mul_le_mul_left h3 hsm


/-! ### The weighted `L¹` norm of the fuel column on the cut -/

/-- **The point bound with the kernel kept**: `|√m(x)(Φ_wg)(x)| ≤ ∫_p^q |Φ̂_w(x, y)|e^{−ay²/4}|g_r|`. -/
lemma point_kernel_le (D : ScalarData a) {w : ℂ} (hw : D.Good w) {g : 𝓗} {gr : ℝ → ℂ}
    (hgg : (g : ℝ → ℂ) =ᵐ[ouMeasure a] gr) {p q : ℝ}
    (hgs : ∀ y, y ∉ Icc p q → gr y = 0) (hgc : ContinuousOn gr (Icc p q)) {x : ℝ} (hx : 0 ≤ x)
    (hKc : ContinuousOn (fun y => D.kernel w x y) (Icc p q)) :
    ‖conjRep D.ha (D.inv w g) x‖ ≤
      ∫ y in Icc p q, ‖D.kernel w x y‖ * (Real.exp (-(a * y ^ 2) / 4) * ‖gr y‖) := by
  have ha := D.ha
  rw [ScalarData.kernel_integral_repr hw hx g]
  have hae : ∀ᵐ y ∂(volume.restrict (Ioi 0)), (g : ℝ → ℂ) y = gr y :=
    (ouMeasure_ac a).ae_le hgg
  set wgt : ℝ → ℝ := fun y => ‖D.kernel w x y‖ * (Real.exp (-(a * y ^ 2) / 4) * ‖gr y‖) with hwd
  have hwc : ContinuousOn wgt (Icc p q) :=
    (continuous_norm.comp_continuousOn hKc).mul
      ((Real.continuous_exp.comp (by fun_prop : Continuous fun y : ℝ => -(a * y ^ 2) / 4)
        ).continuousOn.mul (continuous_norm.comp_continuousOn hgc))
  have hwI : IntegrableOn wgt (Icc p q) := hwc.integrableOn_compact isCompact_Icc
  have hw0 : ∀ y, 0 ≤ wgt y := fun y => by simp only [hwd]; positivity
  have hpt : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      ‖D.kernel w x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * (g : ℝ → ℂ) y)‖ ≤
        (Icc p q).indicator wgt y := by
    filter_upwards [hae] with y hy
    rw [hy]
    by_cases hyS : y ∈ Icc p q
    · rw [indicator_of_mem hyS, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
    · rw [hgs y hyS, indicator_of_notMem hyS]; simp
  have hIndI : Integrable ((Icc p q).indicator wgt) := hwI.integrable_indicator measurableSet_Icc
  calc ‖∫ y in Ioi 0, D.kernel w x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * (g : ℝ → ℂ) y)‖
      ≤ ∫ y in Ioi 0, (Icc p q).indicator wgt y :=
        norm_integral_le_of_norm_le hIndI.integrableOn hpt
    _ ≤ ∫ y, (Icc p q).indicator wgt y :=
        setIntegral_le_integral hIndI
          (Eventually.of_forall fun y => indicator_nonneg (fun y _ => hw0 y) y)
    _ = ∫ y in Icc p q, wgt y := integral_indicator measurableSet_Icc

section Rows

variable (C : CutRows a)

/-- The source point `η' = η(y)` of a window point `y ∈ [x_c, B]` lies in `[−Z, Z]`. -/
lemma rows_eta_mem {y : ℝ} (hy : y ∈ Icc C.xc C.B) :
    ηOf C.N.P C.N.c₀ y ∈ Icc (-C.Z) C.Z ∧ C.N.xx (ηOf C.N.P C.N.c₀ y) = y := by
  have hP := C.N.hP
  have hxη : C.N.xx (ηOf C.N.P C.N.c₀ y) = y := xOf_ηOf hP.ne' C.N.c₀ y
  refine ⟨⟨le_of_not_gt fun hlt => ?_, le_of_not_gt fun hlt => ?_⟩, hxη⟩
  · have := xx_lt_xx C.N hlt; rw [hxη] at this; have := hy.1; simp only [CutRows.xc] at this; linarith
  · have := xx_lt_xx C.N hlt; rw [hxη] at this; have := hy.2; simp only [CutRows.B] at this; linarith

/-- **The kernel columns on the cut**: for a window point `y`,
`∫_{x_c}^∞ (1 + x²)|Φ̂_z(x, y)| ≤ C_{L1}Z²/(νP²)` (cut identification and `native_L1`). -/
theorem rows_kernel_col_L1 (haP : 4 * C.N.a ≤ C.N.γ * C.N.P) {y : ℝ} (hy : y ∈ Icc C.xc C.B) :
    IntegrableOn (fun x => (1 + x ^ 2) * ‖C.D.kernel C.N.z x y‖) (Ioi C.xc) ∧
      ∫ x in Ioi C.xc, (1 + x ^ 2) * ‖C.D.kernel C.N.z x y‖ ≤
        CL1 C.N * C.Z ^ 2 / (C.D.ν * C.N.P ^ 2) := by
  have hP := C.N.hP
  have hν0 : 0 < C.D.ν := by linarith [C.D.hν1]
  have hνP : 0 < C.D.ν * C.N.P := mul_pos hν0 hP
  obtain ⟨hη', hxη⟩ := rows_eta_mem C hy
  set η' := ηOf C.N.P C.N.c₀ y
  obtain ⟨hI, hb⟩ := native_L1 C.hc haP C.haZ hη'.1 hη'.2
  have hid : ∀ t, -C.Z ≤ t →
      (1 + C.N.xx t ^ 2) * ‖C.D.kernel C.N.z (C.N.xx t) y‖ =
        (1 + C.N.xx t ^ 2) * ‖C.N.frak C.Z t η'‖ / (C.D.ν * C.N.P) := by
    intro t ht
    have hcut := cut_identification C.N C.D C.hNa C.hNν C.hc C.hq C.hRa C.hgc C.hgc1 C.hode
      C.hneu C.hgb C.hθ ht hη'.1
    rw [hxη] at hcut
    have hn : ‖C.N.frak C.Z t η'‖ = C.D.ν * C.N.P * ‖C.D.kernel C.N.z (C.N.xx t) y‖ := by
      rw [hcut, norm_mul, Complex.norm_real, Real.norm_eq_abs, C.hNν, abs_of_pos hνP]
    rw [hn]; field_simp
  set f : ℝ → ℝ := fun x => (1 + x ^ 2) * ‖C.D.kernel C.N.z x y‖ with hfd
  have hxx : C.N.xx = xOf C.N.P C.N.c₀ := rfl
  have hfI : IntegrableOn (fun t => f (C.N.xx t)) (Ioi (-C.Z)) := by
    have : IntegrableOn (fun t => (1 + C.N.xx t ^ 2) * ‖C.N.frak C.Z t η'‖ /
        (C.D.ν * C.N.P)) (Ioi (-C.Z)) := hI.div_const _
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [hfd]; rw [hid t (le_of_lt ht)]
  have hfI' : IntegrableOn f (Ioi C.xc) := by
    have := (integrableOn_xOf_Ioi_iff f hP C.N.c₀ (-C.Z)).mp (by rw [← hxx]; exact hfI)
    simpa [CutRows.xc, hxx] using this
  refine ⟨hfI', ?_⟩
  have e := integral_xOf_Ioi f hP C.N.c₀ (-C.Z)
  rw [smul_eq_mul] at e
  have e' : ∫ t in Ioi (-C.Z), f (C.N.xx t) = C.N.P * ∫ x in Ioi C.xc, f x := by
    rw [hxx]; exact e
  have h1 : ∫ t in Ioi (-C.Z), f (C.N.xx t) =
      (∫ t in Ioi (-C.Z), (1 + C.N.xx t ^ 2) * ‖C.N.frak C.Z t η'‖) / (C.D.ν * C.N.P) := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [hfd]; rw [hid t (le_of_lt ht)]
  rw [e'] at h1
  have hb' : ∫ t in Ioi (-C.Z), (1 + C.N.xx t ^ 2) * ‖C.N.frak C.Z t η'‖ ≤
      CL1 C.N * C.Z ^ 2 := by
    have := hb; unfold CL1; linarith
  have h2 : C.N.P * ∫ x in Ioi C.xc, f x ≤ CL1 C.N * C.Z ^ 2 / (C.D.ν * C.N.P) := by
    rw [h1]; exact div_le_div_of_nonneg_right hb' hνP.le
  rw [show CL1 C.N * C.Z ^ 2 / (C.D.ν * C.N.P ^ 2) =
    CL1 C.N * C.Z ^ 2 / (C.D.ν * C.N.P) / C.N.P by field_simp, le_div_iff₀ hP]
  linarith

/-- The point bound on the cut, with the kernel kept. -/
lemma rows_point_le {g : 𝓗} {gr : ℝ → ℂ} (hgg : (g : ℝ → ℂ) =ᵐ[ouMeasure a] gr)
    (hgs : ∀ y, y ∉ Icc C.xc C.B → gr y = 0) (hgc : ContinuousOn gr (Icc C.xc C.B))
    {x : ℝ} (hx : 0 ≤ x) :
    ‖conjRep C.D.ha (C.D.inv C.N.z g) x‖ ≤
      ∫ y in Icc C.xc C.B, ‖C.D.kernel C.N.z x y‖ * (Real.exp (-(a * y ^ 2) / 4) * ‖gr y‖) := by
  have hjoint := kernel_continuousOn_joint C.D C.good C.N.hσ0 (by linarith [C.hσ96]) C.N.hre
  have hmaps : MapsTo (fun y : ℝ => ((x, y) : ℝ × ℝ)) (Icc C.xc C.B) (Ici 0 ×ˢ Ici 0) :=
    fun y hy => ⟨mem_Ici.mpr hx, mem_Ici.mpr (le_trans C.xc_pos.le hy.1)⟩
  have hKc : ContinuousOn (fun y => C.D.kernel C.N.z x y) (Icc C.xc C.B) := by
    have h := hjoint.comp (continuous_const.prodMk continuous_id).continuousOn hmaps
    exact h.congr (fun y _ => by simp only [Function.comp_apply, id])
  exact point_kernel_le C.D C.good hgg hgs hgc hx hKc

set_option maxHeartbeats 4000000 in
/-- **The weighted `L¹` norm of the fuel column on the cut**: for a source `g = g_r` supported in
`[x_c, B]`, `∫_{x_c}^∞ (1 + x²)|√m(x)(Φ_zg)(x)| ≤ C_{L1}Z²/(νP²)·∫_{x_c}^B e^{−ay²/4}|g_r|`. -/
theorem rows_col_L1 (haP : 4 * C.N.a ≤ C.N.γ * C.N.P) {g : 𝓗} {gr : ℝ → ℂ}
    (hgg : (g : ℝ → ℂ) =ᵐ[ouMeasure a] gr) (hgs : ∀ y, y ∉ Icc C.xc C.B → gr y = 0)
    (hgc : ContinuousOn gr (Icc C.xc C.B)) :
    IntegrableOn (fun x => (1 + x ^ 2) * ‖conjRep C.D.ha (C.D.inv C.N.z g) x‖) (Ioi C.xc) ∧
      ∫ x in Ioi C.xc, (1 + x ^ 2) * ‖conjRep C.D.ha (C.D.inv C.N.z g) x‖ ≤
        CL1 C.N * C.Z ^ 2 / (C.D.ν * C.N.P ^ 2) *
          ∫ y in Icc C.xc C.B, Real.exp (-(a * y ^ 2) / 4) * ‖gr y‖ := by
  have ha := C.D.ha
  have hxc := C.xc_pos
  set c₁ := CL1 C.N * C.Z ^ 2 / (C.D.ν * C.N.P ^ 2) with hc₁
  set w : ℝ → ℝ := fun y => Real.exp (-(a * y ^ 2) / 4) * ‖gr y‖ with hwd
  have hw0 : ∀ y, 0 ≤ w y := fun y => by simp only [hwd]; positivity
  have hwc : ContinuousOn w (Icc C.xc C.B) :=
    (Real.continuous_exp.comp (by fun_prop : Continuous fun y : ℝ => -(a * y ^ 2) / 4)
      ).continuousOn.mul (continuous_norm.comp_continuousOn hgc)
  have hwI : IntegrableOn w (Icc C.xc C.B) := hwc.integrableOn_compact isCompact_Icc
  have hjoint := kernel_continuousOn_joint C.D C.good C.N.hσ0 (by linarith [C.hσ96]) C.N.hre
  -- the product function
  set F : ℝ × ℝ → ℝ := fun p => (1 + p.1 ^ 2) * ‖C.D.kernel C.N.z p.1 p.2‖ * w p.2 with hFd
  have hFc : ContinuousOn F (Ioi C.xc ×ˢ Icc C.xc C.B) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => ‖C.D.kernel C.N.z p.1 p.2‖)
        (Ioi C.xc ×ˢ Icc C.xc C.B) :=
      (continuous_norm.comp_continuousOn hjoint).mono (fun p hp =>
        ⟨mem_Ici.mpr (le_of_lt (lt_trans hxc hp.1)), mem_Ici.mpr (le_trans hxc.le hp.2.1)⟩)
    have h2 : ContinuousOn (fun p : ℝ × ℝ => w p.2) (Ioi C.xc ×ˢ Icc C.xc C.B) :=
      hwc.comp continuous_snd.continuousOn (fun p hp => hp.2)
    exact ((by fun_prop : Continuous fun p : ℝ × ℝ => 1 + p.1 ^ 2).continuousOn.mul h1).mul h2
  have hprod : (volume.restrict (Ioi C.xc)).prod (volume.restrict (Icc C.xc C.B)) =
      (volume : Measure (ℝ × ℝ)).restrict (Ioi C.xc ×ˢ Icc C.xc C.B) := by
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  have hFm : AEStronglyMeasurable F
      ((volume.restrict (Ioi C.xc)).prod (volume.restrict (Icc C.xc C.B))) := by
    rw [hprod]; exact hFc.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Icc)
  have hF0 : ∀ p, 0 ≤ F p := fun p => by simp only [hFd]; have := hw0 p.2; positivity
  have hsec : ∀ y, ∫ x in Ioi C.xc, F (x, y) =
      (∫ x in Ioi C.xc, (1 + x ^ 2) * ‖C.D.kernel C.N.z x y‖) * w y := fun y => by
    rw [← integral_mul_const]
  have hFI : Integrable F ((volume.restrict (Ioi C.xc)).prod (volume.restrict (Icc C.xc C.B))) := by
    rw [integrable_prod_iff' hFm]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact (rows_kernel_col_L1 C haP hy).1.mul_const (w y)
    · have hm : AEStronglyMeasurable (fun y => ∫ x in Ioi C.xc, ‖F (x, y)‖)
          (volume.restrict (Icc C.xc C.B)) := by
        have := (hFm.norm.prod_swap).integral_prod_right'
        simpa using this
      refine Integrable.mono' (hwI.const_mul c₁) hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
      have e : ∫ x in Ioi C.xc, ‖F (x, y)‖ = ∫ x in Ioi C.xc, F (x, y) := by
        congr 1; funext x; rw [Real.norm_eq_abs, abs_of_nonneg (hF0 _)]
      rw [e, hsec y]
      exact mul_le_mul_of_nonneg_right (rows_kernel_col_L1 C haP hy).2 (hw0 y)
  have hFx : Integrable (fun x => ∫ y in Icc C.xc C.B, F (x, y)) (volume.restrict (Ioi C.xc)) :=
    hFI.integral_prod_left
  have hFy : Integrable (fun y => ∫ x in Ioi C.xc, F (x, y)) (volume.restrict (Icc C.xc C.B)) :=
    hFI.integral_prod_right
  -- integrability of the target
  have hdom : (C.D.inv C.N.z g) ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, ScalarData.inv_mem C.good g⟩
  have hconj : ContinuousOn (fun x => (1 + x ^ 2) * ‖conjRep C.D.ha (C.D.inv C.N.z g) x‖)
      (Ioi C.xc) :=
    (by fun_prop : Continuous fun x : ℝ => 1 + x ^ 2).continuousOn.mul
      (continuous_norm.comp_continuousOn ((conjRep_continuousOn ha hdom).mono
        (fun x hx => mem_Ici.mpr (le_of_lt (lt_trans hxc hx)))))
  have hpt' : ∀ x ∈ Ioi C.xc, (1 + x ^ 2) * ‖conjRep C.D.ha (C.D.inv C.N.z g) x‖ ≤
      ∫ y in Icc C.xc C.B, F (x, y) := by
    intro x hx
    have h1 := rows_point_le C hgg hgs hgc (le_of_lt (lt_trans hxc hx))
    calc (1 + x ^ 2) * ‖conjRep C.D.ha (C.D.inv C.N.z g) x‖
        ≤ (1 + x ^ 2) * ∫ y in Icc C.xc C.B, ‖C.D.kernel C.N.z x y‖ * w y :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ∫ y in Icc C.xc C.B, F (x, y) := by
          rw [← integral_const_mul]; congr 1; funext y; simp only [hFd]; ring
  have hI : IntegrableOn (fun x => (1 + x ^ 2) * ‖conjRep C.D.ha (C.D.inv C.N.z g) x‖)
      (Ioi C.xc) :=
    Integrable.mono' hFx (hconj.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt' x hx))
  refine ⟨hI, ?_⟩
  have hswap := integral_integral_swap (μ := volume.restrict (Ioi C.xc))
    (ν := volume.restrict (Icc C.xc C.B)) (f := fun x y => F (x, y)) (by
      have e : Function.uncurry (fun x y => F (x, y)) = F := by funext p; rfl
      rw [e]; exact hFI)
  calc ∫ x in Ioi C.xc, (1 + x ^ 2) * ‖conjRep C.D.ha (C.D.inv C.N.z g) x‖
      ≤ ∫ x in Ioi C.xc, ∫ y in Icc C.xc C.B, F (x, y) :=
        setIntegral_mono_on hI hFx measurableSet_Ioi hpt'
    _ = ∫ y in Icc C.xc C.B, ∫ x in Ioi C.xc, F (x, y) := hswap
    _ ≤ ∫ y in Icc C.xc C.B, c₁ * w y := by
        refine setIntegral_mono_on hFy (hwI.const_mul c₁) measurableSet_Icc fun y hy => ?_
        rw [hsec y]
        nlinarith [(rows_kernel_col_L1 C haP hy).2, hw0 y]
    _ = c₁ * ∫ y in Icc C.xc C.B, w y := integral_const_mul _ _

end Rows

/-! ### The hot thermal term -/

/-- The thermal bracket of the zone identity,
`k(φ)(x) = ((1 − ν)(z − a) − μ)φ̄(x) − (1 − ν)ax(φ̄'(x) − axφ̄(x))`, `φ = Γ_{z̄}F`. -/
noncomputable def thBracket (ha : 0 < a) (z : ℂ) (ν μ : ℝ) (F : 𝓗) (x : ℝ) : ℂ :=
  (((1 - ν : ℝ) : ℂ) * (z - a) - μ) * conj (ouRep ha ((thermalData ha).inv (conj z) F) x) -
    ((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ) *
      (conj (ouRepD ha ((thermalData ha).inv (conj z) F) x) -
        (a : ℂ) * (x : ℂ) * conj (ouRep ha ((thermalData ha).inv (conj z) F) x))

/-- **The pointwise bound of the thermal bracket**: for `F = F_r` supported in `[p, q]`
(`F_r` continuous), `x > 0`,
`√m(x)|k(φ)(x)| ≤ (1 + x²)·K_φ`,
`K_φ = 128(|z| + a² + a + 1)|z|^{−1/2}∫_p^q √m|F_r| + √(2·16² + 2)·√a‖F‖`. -/
theorem bracket_le (ha : 0 < a) {z : ℂ} (hgood : (thermalData ha).Good z) {ν μ : ℝ}
    (hν0 : 0 ≤ 1 - ν) (hν1 : 1 - ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {F : 𝓗} {Fr : ℝ → ℂ}
    (hFF : (F : ℝ → ℂ) =ᵐ[ouMeasure a] Fr) {p q : ℝ} (hFs : ∀ y, y ∉ Icc p q → Fr y = 0)
    (hFc : Continuous Fr) {x : ℝ} (hx : 0 < x) :
    Real.exp (-(a * x ^ 2) / 4) * ‖thBracket ha z ν μ F x‖ ≤
      (1 + x ^ 2) * (128 * (‖z‖ + a ^ 2 + a + 1) / √‖z‖ *
          (∫ y in Icc p q, Real.exp (-(a * y ^ 2) / 4) * ‖Fr y‖) +
        √(2 * 16 ^ 2 + 2) * √a * ‖F‖) := by
  have hg' : (thermalData ha).Good (conj z) := hgood.conj
  have hR := hgood.pos
  set φ : ouDomain ha := ⟨(thermalData ha).inv (conj z) F, ScalarData.inv_mem hg' F⟩ with hφd
  -- the equation of `φ`
  have hφeq : conj z • (φ : 𝓗) - ouGenLin ha φ = F := by
    have h1 := ScalarData.inv_eq hg' F
    have h2 := thermal_op ha φ
    have hA : ouGenLin ha φ = ouGen ha φ := rfl
    rw [hA, ← h2]; exact h1
  have hnorm : ‖conj z‖ * ‖(φ : 𝓗)‖ ≤ 16 * ‖F‖ := by
    have h1 := ScalarData.inv_norm (D := thermalData ha) hg'
    have h2 : ‖(φ : 𝓗)‖ ≤ 16 / ‖conj z‖ * ‖F‖ :=
      ((thermalData ha).inv (conj z) |>.le_opNorm F).trans
        (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    have hc : 0 < ‖conj z‖ := by rw [Complex.norm_conj]; exact hR
    calc ‖conj z‖ * ‖(φ : 𝓗)‖ ≤ ‖conj z‖ * (16 / ‖conj z‖ * ‖F‖) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = 16 * ‖F‖ := by field_simp
  -- the explicit norms
  obtain ⟨r, hr⟩ : ∃ r, r = ‖ouRep ha ((thermalData ha).inv (conj z) F) x‖ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = ‖ouRepD ha ((thermalData ha).inv (conj z) F) x‖ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact norm_nonneg _
  have hd0 : 0 ≤ d := by rw [hd]; exact norm_nonneg _
  -- the two point bounds
  obtain ⟨P1, hP1d⟩ : ∃ P1, P1 = 128 / √‖z‖ *
      ∫ y in Icc p q, Real.exp (-(a * y ^ 2) / 4) * ‖Fr y‖ := ⟨_, rfl⟩
  have hP1 : Real.exp (-(a * x ^ 2) / 4) * r ≤ P1 := by
    have h := point_L1 (thermalData ha) hg' hFF hFs hFc.continuousOn hx.le
    rw [Complex.norm_conj] at h
    have e : ‖conjRep ha ((thermalData ha).inv (conj z) F) x‖ =
        Real.exp (-(a * x ^ 2) / 4) * r := by
      unfold conjRep
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hr]
    rw [hP1d, ← e]; exact h
  obtain ⟨D1, hD1d⟩ : ∃ D1, D1 = √(2 * 16 ^ 2 + 2) * ‖F‖ := ⟨_, rfl⟩
  have hD : Real.exp (-(a * x ^ 2) / 4) * d ≤ D1 / √(a * x) := by
    have := therm_deriv_sup ha φ hφeq hFF hFc.continuousOn hnorm hx
    rw [hd, hD1d]; exact this
  have hP10 : 0 ≤ P1 := by
    have : 0 ≤ ∫ y in Icc p q, Real.exp (-(a * y ^ 2) / 4) * ‖Fr y‖ :=
      setIntegral_nonneg measurableSet_Icc fun y _ => by positivity
    rw [hP1d]; positivity
  have hD10 : 0 ≤ D1 := by rw [hD1d]; positivity
  -- the bracket
  have hcoef : ‖(((1 - ν : ℝ) : ℂ) * (z - a) - μ)‖ ≤ ‖z‖ + a + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν0, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hμ0]
    have h1 : ‖z - (a : ℂ)‖ ≤ ‖z‖ + a := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    have h2 : (1 - ν) * ‖z - (a : ℂ)‖ ≤ ‖z - (a : ℂ)‖ := by
      have := norm_nonneg (z - (a : ℂ)); nlinarith
    linarith
  have hB : ‖thBracket ha z ν μ F x‖ ≤ (‖z‖ + a + 1) * r + a * x * (d + a * x * r) := by
    unfold thBracket
    refine (norm_sub_le _ _).trans ?_
    have t1 : ‖(((1 - ν : ℝ) : ℂ) * (z - a) - μ) *
        conj (ouRep ha ((thermalData ha).inv (conj z) F) x)‖ ≤ (‖z‖ + a + 1) * r := by
      rw [norm_mul, Complex.norm_conj, ← hr]
      exact mul_le_mul_of_nonneg_right hcoef hr0
    have h3 : ‖conj (ouRepD ha ((thermalData ha).inv (conj z) F) x) -
        (a : ℂ) * (x : ℂ) * conj (ouRep ha ((thermalData ha).inv (conj z) F) x)‖ ≤
        d + a * x * r := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_conj, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hx,
        ← hr, ← hd]
    have t2 : ‖((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ) *
        (conj (ouRepD ha ((thermalData ha).inv (conj z) F) x) -
          (a : ℂ) * (x : ℂ) * conj (ouRep ha ((thermalData ha).inv (conj z) F) x))‖ ≤
        a * x * (d + a * x * r) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hν0, abs_of_pos ha,
        abs_of_pos hx]
      have h4 : 0 ≤ d + a * x * r := by positivity
      calc (1 - ν) * a * x * ‖conj (ouRepD ha ((thermalData ha).inv (conj z) F) x) -
            (a : ℂ) * (x : ℂ) * conj (ouRep ha ((thermalData ha).inv (conj z) F) x)‖
          ≤ 1 * a * x * (d + a * x * r) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hν1 ha.le)
              hx.le) h3 (norm_nonneg _) (by positivity)
        _ = a * x * (d + a * x * r) := by ring
    linarith
  -- multiply by `e = √m`
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-(a * x ^ 2) / 4) := ⟨_, rfl⟩
  rw [← he] at hP1 hD ⊢
  have he0 : 0 < e := by rw [he]; exact Real.exp_pos _
  have hsx : √(a * x) ≤ √a * (1 + x ^ 2) := by
    rw [Real.sqrt_mul ha.le]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (x - 1), sq_nonneg x]
  have hax : 0 < √(a * x) := Real.sqrt_pos.mpr (mul_pos ha hx)
  have hdd : e * (a * x * d) ≤ √a * (1 + x ^ 2) * D1 := by
    have h2' : √(a * x) ^ 2 = a * x := Real.sq_sqrt (mul_pos ha hx).le
    have h3 : e * (a * x * d) = √(a * x) * (√(a * x) * (e * d)) := by
      linear_combination (-(e * d)) * h2'
    calc e * (a * x * d) = √(a * x) * (√(a * x) * (e * d)) := h3
      _ ≤ √(a * x) * (√(a * x) * (D1 / √(a * x))) := by gcongr
      _ = √(a * x) * D1 := by field_simp
      _ ≤ √a * (1 + x ^ 2) * D1 := mul_le_mul_of_nonneg_right hsx hD10
  have hP1e : P1 * (‖z‖ + a ^ 2 + a + 1) = 128 * (‖z‖ + a ^ 2 + a + 1) / √‖z‖ *
      (∫ y in Icc p q, Real.exp (-(a * y ^ 2) / 4) * ‖Fr y‖) := by
    rw [hP1d]; ring
  have h1 : ‖z‖ + a + 1 + a ^ 2 * x ^ 2 ≤ (1 + x ^ 2) * (‖z‖ + a ^ 2 + a + 1) := by
    have := norm_nonneg z; have := sq_nonneg x; nlinarith [sq_nonneg a]
  have h2 : (‖z‖ + a + 1 + a ^ 2 * x ^ 2) * P1 ≤ (1 + x ^ 2) * (‖z‖ + a ^ 2 + a + 1) * P1 :=
    mul_le_mul_of_nonneg_right h1 hP10
  have h3 : (‖z‖ + a + 1 + a ^ 2 * x ^ 2) * (e * r) ≤ (‖z‖ + a + 1 + a ^ 2 * x ^ 2) * P1 :=
    mul_le_mul_of_nonneg_left hP1 (by positivity)
  calc e * ‖thBracket ha z ν μ F x‖
      ≤ e * ((‖z‖ + a + 1) * r + a * x * (d + a * x * r)) := mul_le_mul_of_nonneg_left hB he0.le
    _ = (‖z‖ + a + 1 + a ^ 2 * x ^ 2) * (e * r) + e * (a * x * d) := by ring
    _ ≤ (1 + x ^ 2) * (‖z‖ + a ^ 2 + a + 1) * P1 + √a * (1 + x ^ 2) * D1 := by linarith
    _ = (1 + x ^ 2) * (128 * (‖z‖ + a ^ 2 + a + 1) / √‖z‖ *
          (∫ y in Icc p q, Real.exp (-(a * y ^ 2) / 4) * ‖Fr y‖) +
        √(2 * 16 ^ 2 + 2) * √a * ‖F‖) := by rw [← hP1e, hD1d]; ring

section Rows

variable (C : CutRows a)

set_option maxHeartbeats 4000000 in
/-- **The hot thermal term of the sector reduction**: for `G = G_r`, `F = F_r` supported in the
cut window `[x_c, B]` (`F_r` continuous),
`|∫_{x_c}^∞ m(Φ_zG)k(Γ_{z̄}F)| ≤ K_φ·C_{L1}Z²/(νP²)·∫_{x_c}^B √m|G_r|`. -/
theorem rows_hot_term_le (haP : 4 * C.N.a ≤ C.N.γ * C.N.P) {ν μ : ℝ} (hν0 : 0 ≤ 1 - ν)
    (hν1 : 1 - ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {G F : 𝓗} {Gr Fr : ℝ → ℂ}
    (hGG : (G : ℝ → ℂ) =ᵐ[ouMeasure a] Gr) (hGs : ∀ y, y ∉ Icc C.xc C.B → Gr y = 0)
    (hGc : ContinuousOn Gr (Icc C.xc C.B))
    (hFF : (F : ℝ → ℂ) =ᵐ[ouMeasure a] Fr) (hFs : ∀ y, y ∉ Icc C.xc C.B → Fr y = 0)
    (hFc : Continuous Fr) :
    ‖∫ x in Ioi C.xc, (ouW a x : ℂ) * (ouRep C.D.ha (C.D.inv C.N.z G) x *
        thBracket C.D.ha C.N.z ν μ F x)‖ ≤
      (128 * (‖C.N.z‖ + a ^ 2 + a + 1) / √‖C.N.z‖ *
          (∫ y in Icc C.xc C.B, Real.exp (-(a * y ^ 2) / 4) * ‖Fr y‖) +
        √(2 * 16 ^ 2 + 2) * √a * ‖F‖) *
      (CL1 C.N * C.Z ^ 2 / (C.D.ν * C.N.P ^ 2) *
        ∫ y in Icc C.xc C.B, Real.exp (-(a * y ^ 2) / 4) * ‖Gr y‖) := by
  have ha := C.D.ha
  have hxc := C.xc_pos
  have ht : (thermalData C.D.ha).Good C.N.z := C.good
  set Kφ := 128 * (‖C.N.z‖ + a ^ 2 + a + 1) / √‖C.N.z‖ *
      (∫ y in Icc C.xc C.B, Real.exp (-(a * y ^ 2) / 4) * ‖Fr y‖) +
    √(2 * 16 ^ 2 + 2) * √a * ‖F‖ with hKφ
  obtain ⟨hI, hb⟩ := rows_col_L1 C haP hGG hGs hGc
  set u := C.D.inv C.N.z G with hud
  -- the pointwise bound of the integrand
  have hpt : ∀ x ∈ Ioi C.xc, ‖(ouW a x : ℂ) * (ouRep C.D.ha u x * thBracket C.D.ha C.N.z ν μ F x)‖
      ≤ Kφ * ((1 + x ^ 2) * ‖conjRep C.D.ha u x‖) := by
    intro x hx
    have hx0 : 0 < x := lt_trans hxc hx
    have hbr := bracket_le C.D.ha ht hν0 hν1 hμ0 hμ1 hFF hFs hFc hx0
    have hm : ouW a x = Real.exp (-(a * x ^ 2) / 4) * Real.exp (-(a * x ^ 2) / 4) := by
      unfold ouW; rw [← Real.exp_add]; ring_nf
    have hc : ‖conjRep C.D.ha u x‖ = Real.exp (-(a * x ^ 2) / 4) * ‖ouRep C.D.ha u x‖ := by
      unfold conjRep
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ouW_pos a x), hm, hc]
    have h0 : 0 ≤ ‖ouRep C.D.ha u x‖ := norm_nonneg _
    calc Real.exp (-(a * x ^ 2) / 4) * Real.exp (-(a * x ^ 2) / 4) *
          (‖ouRep C.D.ha u x‖ * ‖thBracket C.D.ha C.N.z ν μ F x‖)
        = (Real.exp (-(a * x ^ 2) / 4) * ‖ouRep C.D.ha u x‖) *
          (Real.exp (-(a * x ^ 2) / 4) * ‖thBracket C.D.ha C.N.z ν μ F x‖) := by ring
      _ ≤ (Real.exp (-(a * x ^ 2) / 4) * ‖ouRep C.D.ha u x‖) * ((1 + x ^ 2) * Kφ) :=
          mul_le_mul_of_nonneg_left hbr (by positivity)
      _ = Kφ * ((1 + x ^ 2) * (Real.exp (-(a * x ^ 2) / 4) * ‖ouRep C.D.ha u x‖)) := by ring
  have hbound : IntegrableOn (fun x => Kφ * ((1 + x ^ 2) * ‖conjRep C.D.ha u x‖)) (Ioi C.xc) :=
    hI.const_mul Kφ
  calc ‖∫ x in Ioi C.xc, (ouW a x : ℂ) * (ouRep C.D.ha u x * thBracket C.D.ha C.N.z ν μ F x)‖
      ≤ ∫ x in Ioi C.xc, Kφ * ((1 + x ^ 2) * ‖conjRep C.D.ha u x‖) :=
        norm_integral_le_of_norm_le hbound
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hpt))
    _ = Kφ * ∫ x in Ioi C.xc, (1 + x ^ 2) * ‖conjRep C.D.ha u x‖ := integral_const_mul _ _
    _ ≤ Kφ * (CL1 C.N * C.Z ^ 2 / (C.D.ν * C.N.P ^ 2) *
          ∫ y in Icc C.xc C.B, Real.exp (-(a * y ^ 2) / 4) * ‖Gr y‖) := by
        have hK0 : 0 ≤ Kφ := by
          have : 0 ≤ ∫ y in Icc C.xc C.B, Real.exp (-(a * y ^ 2) / 4) * ‖Fr y‖ :=
            setIntegral_nonneg measurableSet_Icc fun y _ => by positivity
          have := C.good.pos
          rw [hKφ]; positivity
        exact mul_le_mul_of_nonneg_left hb hK0

end Rows

end ThermoBlowup.SectorRed
