/-
Copyright (c) 2026. All rights reserved.

# Integral operators with square-integrable kernels

For a σ-finite measure space `(α, μ)` and a measurable kernel `k : α × α → ℂ` with
`∫∫|k|² < ∞`, the integral operator `(Kg)(x) = ∫ k(x,y)g(y)dμ(y)` is a bounded operator on
`L²(μ)` with `‖K‖ ≤ ‖k‖_{L²(μ⊗μ)}` (Cauchy–Schwarz in `y`, then Tonelli). This is the
Hilbert–Schmidt bound used for the threshold operator `S₀ = √V R₀ √V` (Lemma
`thresholdv4:lemma`) and in the localized row estimates.
-/
import ThermoBlowup.ThresholdOperator
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

open MeasureTheory ENNReal Filter Topology Set
open scoped ENNReal

namespace ThermoBlowup

section KernelOp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

/-- **Cauchy–Schwarz for the kernel action**:
`|∫k(x,y)g(y)dy|² ≤ (∫|k(x,y)|²dy)(∫|g|²)`. -/
lemma kernel_pointwise_le {k : α × α → ℂ} (hk : Measurable k) {g : α → ℂ}
    (hg : AEMeasurable g μ) (x : α) :
    ‖∫ y, k (x, y) * g y ∂μ‖ₑ ^ (2 : ℝ) ≤
      (∫⁻ y, ‖k (x, y)‖ₑ ^ (2 : ℝ) ∂μ) * ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μ := by
  have hkx : Measurable fun y => k (x, y) := hk.comp measurable_prodMk_left
  have h1 : ‖∫ y, k (x, y) * g y ∂μ‖ₑ ≤ ∫⁻ y, ‖k (x, y) * g y‖ₑ ∂μ :=
    enorm_integral_le_lintegral_enorm _
  have h2 : ∫⁻ y, ‖k (x, y) * g y‖ₑ ∂μ =
      ∫⁻ y, ((fun y => ‖k (x, y)‖ₑ) * (fun y => ‖g y‖ₑ)) y ∂μ := by
    congr 1; funext y; simp [enorm_mul]
  have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hkx.eNorm.aemeasurable hg.eNorm
  have h4 : ‖∫ y, k (x, y) * g y ∂μ‖ₑ ≤
      (∫⁻ y, ‖k (x, y)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
        (∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := h1.trans (h2 ▸ h3)
  calc ‖∫ y, k (x, y) * g y ∂μ‖ₑ ^ (2 : ℝ) ≤
      ((∫⁻ y, ‖k (x, y)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
        (∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow h4 (by norm_num)
    _ = (∫⁻ y, ‖k (x, y)‖ₑ ^ (2 : ℝ) ∂μ) * ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num

/-- **The integrated Hilbert–Schmidt bound**:
`∫|Kg|² ≤ (∫∫|k|²)(∫|g|²)`. -/
lemma kernel_lintegral_le {k : α × α → ℂ} (hk : Measurable k) {g : α → ℂ}
    (hg : AEMeasurable g μ) :
    ∫⁻ x, ‖∫ y, k (x, y) * g y ∂μ‖ₑ ^ (2 : ℝ) ∂μ ≤
      (∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ)) * ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μ := by
  calc ∫⁻ x, ‖∫ y, k (x, y) * g y ∂μ‖ₑ ^ (2 : ℝ) ∂μ ≤
      ∫⁻ x, (∫⁻ y, ‖k (x, y)‖ₑ ^ (2 : ℝ) ∂μ) * ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μ ∂μ :=
        lintegral_mono fun x => kernel_pointwise_le hk hg x
    _ = (∫⁻ x, ∫⁻ y, ‖k (x, y)‖ₑ ^ (2 : ℝ) ∂μ ∂μ) * ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μ := by
        rw [lintegral_mul_const]
        exact (hk.eNorm.pow_const _).lintegral_prod_right'
    _ = (∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ)) * ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μ := by
        rw [lintegral_prod _ (hk.eNorm.pow_const _).aemeasurable]


/-- The kernel action is a.e. strongly measurable. -/
lemma kerFun_aestronglyMeasurable {k : α × α → ℂ} (hk : Measurable k) {g : α → ℂ}
    (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x => ∫ y, k (x, y) * g y ∂μ) μ := by
  have : AEStronglyMeasurable (fun p : α × α => k p * g p.2) (μ.prod μ) :=
    hk.aestronglyMeasurable.mul hg.comp_snd
  exact this.integral_prod_right'

/-- `∫|g|² < ∞` for `g ∈ L²`. -/
lemma lintegral_sq_lt_top_of_memLp {g : α → ℂ} (hg : MemLp g 2 μ) :
    ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μ < ∞ := by
  have h : eLpNorm g 2 μ < ∞ := hg
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ofNat_ne_top hg.aestronglyMeasurable] at h
  simp only [ENNReal.toReal_ofNat] at h
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp h

/-- **The kernel action of an `L²` function is in `L²`**. -/
lemma kerFun_memLp {k : α × α → ℂ} (hk : Measurable k)
    (hk2 : ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) < ∞) {g : α → ℂ} (hg : MemLp g 2 μ) :
    MemLp (fun x => ∫ y, k (x, y) * g y ∂μ) 2 μ := by
  show eLpNorm _ 2 μ < ∞
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ofNat_ne_top
    (kerFun_aestronglyMeasurable hk hg.aestronglyMeasurable)]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  exact ne_top_of_le_ne_top (ENNReal.mul_lt_top hk2 (lintegral_sq_lt_top_of_memLp hg)).ne
    (kernel_lintegral_le hk hg.aestronglyMeasurable.aemeasurable)

/-- **The `L²` bound**: `‖Kg‖₂ ≤ ‖k‖₂‖g‖₂`. -/
lemma kerFun_eLpNorm_le {k : α × α → ℂ} (hk : Measurable k) {g : α → ℂ}
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => ∫ y, k (x, y) * g y ∂μ) 2 μ ≤
      (∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ)) ^ (1 / (2 : ℝ)) * eLpNorm g 2 μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ofNat_ne_top
      (kerFun_aestronglyMeasurable hk hg),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ofNat_ne_top hg]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact ENNReal.rpow_le_rpow (kernel_lintegral_le hk hg.aemeasurable) (by norm_num)

/-- For a.e. `x`, `y ↦ k(x,y)g(y)` is integrable. -/
lemma kernel_integrable_ae {k : α × α → ℂ} (hk : Measurable k)
    (hk2 : ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) < ∞) {g : α → ℂ} (hg : MemLp g 2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun y => k (x, y) * g y) μ := by
  have hm : Measurable fun x => ∫⁻ y, ‖k (x, y)‖ₑ ^ (2 : ℝ) ∂μ :=
    (hk.eNorm.pow_const _).lintegral_prod_right'
  have hfin : ∫⁻ x, ∫⁻ y, ‖k (x, y)‖ₑ ^ (2 : ℝ) ∂μ ∂μ ≠ ∞ := by
    rw [← lintegral_prod _ (hk.eNorm.pow_const _).aemeasurable]
    exact hk2.ne
  filter_upwards [ae_lt_top hm hfin] with x hx
  have hkx : Measurable fun y => k (x, y) := hk.comp measurable_prodMk_left
  refine ⟨hkx.aestronglyMeasurable.mul hg.aestronglyMeasurable, ?_⟩
  show ∫⁻ y, ‖k (x, y) * g y‖ₑ ∂μ < ∞
  have h2 : ∫⁻ y, ‖k (x, y) * g y‖ₑ ∂μ =
      ∫⁻ y, ((fun y => ‖k (x, y)‖ₑ) * (fun y => ‖g y‖ₑ)) y ∂μ := by
    congr 1; funext y; simp [enorm_mul]
  rw [h2]
  refine lt_of_le_of_lt (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hkx.eNorm.aemeasurable hg.aestronglyMeasurable.aemeasurable.eNorm) ?_
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hx.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lintegral_sq_lt_top_of_memLp hg).ne)

/-- **The integral operator** `(Kg)(x) = ∫k(x,y)g(y)dμ(y)` on `L²(μ)` of a square-integrable
measurable kernel. -/
noncomputable def kerOp (k : α × α → ℂ) (hk : Measurable k)
    (hk2 : ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) < ∞) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun g => (kerFun_memLp hk hk2 (Lp.memLp g)).toLp _
      map_add' := fun g h => by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [kernel_integrable_ae hk hk2 (Lp.memLp g),
          kernel_integrable_ae hk hk2 (Lp.memLp h)] with x hxg hxh
        rw [Pi.add_apply, ← integral_add hxg hxh]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add g h] with y hy
        rw [hy, Pi.add_apply, mul_add]
      map_smul' := fun c g => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        refine Eventually.of_forall fun x => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c g] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]
        ring }
    ((∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ)) ^ (1 / (2 : ℝ))).toReal
    (fun g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      rw [← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono ?_ (kerFun_eLpNorm_le hk (Lp.aestronglyMeasurable g))
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hk2.ne)
        (Lp.eLpNorm_ne_top g))

/-- `Kg = ∫k(·,y)g(y)dy` a.e. -/
lemma kerOp_apply_ae (k : α × α → ℂ) (hk : Measurable k)
    (hk2 : ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) < ∞) (g : Lp ℂ 2 μ) :
    kerOp k hk hk2 g =ᵐ[μ] fun x => ∫ y, k (x, y) * g y ∂μ :=
  MemLp.coeFn_toLp (kerFun_memLp hk hk2 (Lp.memLp g))

/-- `‖K‖ ≤ ‖k‖_{L²(μ⊗μ)}`. -/
lemma norm_kerOp_le (k : α × α → ℂ) (hk : Measurable k)
    (hk2 : ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) < ∞) :
    ‖kerOp k hk hk2‖ ≤ ((∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ)) ^ (1 / (2 : ℝ))).toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _


/-- **Linearity in the kernel**: `K_{k₁} - K_{k₂} = K_{k₁ - k₂}`. -/
lemma kerOp_sub {k₁ k₂ : α × α → ℂ} (hk₁ : Measurable k₁)
    (hk₁2 : ∫⁻ p, ‖k₁ p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) < ∞) (hk₂ : Measurable k₂)
    (hk₂2 : ∫⁻ p, ‖k₂ p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) < ∞) (hk : Measurable (k₁ - k₂))
    (hk2 : ∫⁻ p, ‖(k₁ - k₂) p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) < ∞) :
    kerOp k₁ hk₁ hk₁2 - kerOp k₂ hk₂ hk₂2 = kerOp (k₁ - k₂) hk hk2 := by
  ext1 g
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (kerOp k₁ hk₁ hk₁2 g) (kerOp k₂ hk₂ hk₂2 g),
    kerOp_apply_ae k₁ hk₁ hk₁2 g, kerOp_apply_ae k₂ hk₂ hk₂2 g, kerOp_apply_ae _ hk hk2 g,
    kernel_integrable_ae hk₁ hk₁2 (Lp.memLp g), kernel_integrable_ae hk₂ hk₂2 (Lp.memLp g)]
    with x h0 h1 h2 h3 hi1 hi2
  rw [ContinuousLinearMap.sub_apply, h0, Pi.sub_apply, h1, h2, h3, ← integral_sub hi1 hi2]
  congr 1
  funext y
  simp only [Pi.sub_apply]
  ring

/-- `‖K_{k₁} - K_{k₂}‖ ≤ ‖k₁ - k₂‖_{L²}`. -/
lemma norm_kerOp_sub_le {k₁ k₂ : α × α → ℂ} (hk₁ : Measurable k₁)
    (hk₁2 : ∫⁻ p, ‖k₁ p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) < ∞) (hk₂ : Measurable k₂)
    (hk₂2 : ∫⁻ p, ‖k₂ p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) < ∞)
    (hk2 : ∫⁻ p, ‖(k₁ - k₂) p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) < ∞) :
    ‖kerOp k₁ hk₁ hk₁2 - kerOp k₂ hk₂ hk₂2‖ ≤
      ((∫⁻ p, ‖(k₁ - k₂) p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ)) ^ (1 / (2 : ℝ))).toReal := by
  rw [kerOp_sub hk₁ hk₁2 hk₂ hk₂2 (hk₁.sub hk₂) hk2]
  exact norm_kerOp_le _ _ _

/-- **Additivity in the kernel**: `K_{k₁ + k₂} = K_{k₁} + K_{k₂}`. -/
lemma kerOp_add {k₁ k₂ : α × α → ℂ} (hk₁ : Measurable k₁)
    (hk₁2 : ∫⁻ p, ‖k₁ p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) < ∞) (hk₂ : Measurable k₂)
    (hk₂2 : ∫⁻ p, ‖k₂ p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) < ∞) (hk : Measurable (k₁ + k₂))
    (hk2 : ∫⁻ p, ‖(k₁ + k₂) p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) < ∞) :
    kerOp (k₁ + k₂) hk hk2 = kerOp k₁ hk₁ hk₁2 + kerOp k₂ hk₂ hk₂2 := by
  ext1 g
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (kerOp k₁ hk₁ hk₁2 g) (kerOp k₂ hk₂ hk₂2 g),
    kerOp_apply_ae k₁ hk₁ hk₁2 g, kerOp_apply_ae k₂ hk₂ hk₂2 g, kerOp_apply_ae _ hk hk2 g,
    kernel_integrable_ae hk₁ hk₁2 (Lp.memLp g), kernel_integrable_ae hk₂ hk₂2 (Lp.memLp g)]
    with x h0 h1 h2 h3 hi1 hi2
  rw [ContinuousLinearMap.add_apply, h0, Pi.add_apply, h1, h2, h3, ← integral_add hi1 hi2]
  congr 1
  funext y
  simp only [Pi.add_apply]
  ring

/-- **A product kernel gives a compact (rank-one) operator**: for `a, b ∈ L²`,
`K_{a ⊗ b} g = (∫bg)·a`. -/
theorem kerOp_prod_compact {a b : α → ℂ} (ha : Measurable a) (hb : Measurable b)
    (ha2 : MemLp a 2 μ) (hb2 : MemLp b 2 μ) (hk : Measurable fun p : α × α => a p.1 * b p.2)
    (hk2 : ∫⁻ p, ‖(fun p : α × α => a p.1 * b p.2) p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) < ∞) :
    IsCompactOperator (kerOp (fun p : α × α => a p.1 * b p.2) hk hk2) := by
  have hbc : MemLp (fun y => (starRingEnd ℂ) (b y)) 2 μ := by
    have : (fun y => (starRingEnd ℂ) (b y)) = (starRingEnd ℂ) ∘ b := rfl
    rw [this]
    exact (memLp_congr_norm (hb2.aestronglyMeasurable.star) hb2.aestronglyMeasurable
      (Eventually.of_forall fun y => by simp)).mpr hb2
  set B : Lp ℂ 2 μ := hbc.toLp _ with hB
  set A : Lp ℂ 2 μ := ha2.toLp _ with hA
  have heq : kerOp (fun p : α × α => a p.1 * b p.2) hk hk2 =
      (innerSL ℂ B).smulRight A := by
    ext1 g
    apply Lp.ext
    have hin : inner ℂ B g = ∫ y, b y * g y ∂μ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hbc.coeFn_toLp] with y hy
      rw [hy, RCLike.inner_apply]
      simp only [RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply,
        Complex.conj_conj]
      ring
    filter_upwards [kerOp_apply_ae _ hk hk2 g, Lp.coeFn_smul (inner ℂ B g) A, ha2.coeFn_toLp]
      with x h1 h2 h3
    rw [h1, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, h2, Pi.smul_apply, h3,
      hin, smul_eq_mul, mul_comm, ← integral_const_mul]
    congr 1
    funext y
    ring
  rw [heq]
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ B)).clm_comp
    ((ContinuousLinearMap.id ℂ ℂ).smulRight A)

end KernelOp

/-! ### Separable approximation (Stone–Weierstrass) -/


/-- Separable functions `f(x,y) = Σᵢ aᵢ(x)bᵢ(y)` with continuous factors. -/
def IsSepFun (f : ℝ × ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (a b : Fin m → ℝ → ℝ), (∀ i, Continuous (a i)) ∧ (∀ i, Continuous (b i)) ∧
    ∀ p, f p = ∑ i, a i p.1 * b i p.2

lemma IsSepFun.add {f g : ℝ × ℝ → ℝ} (hf : IsSepFun f) (hg : IsSepFun g) : IsSepFun (f + g) := by
  obtain ⟨m, a, b, ha, hb, hfe⟩ := hf
  obtain ⟨m', a', b', ha', hb', hge⟩ := hg
  refine ⟨m + m', Fin.append a a', Fin.append b b', fun l => ?_, fun l => ?_, fun p => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) l
    · rw [Fin.append_left]; exact ha i
    · rw [Fin.append_right]; exact ha' j
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) l
    · rw [Fin.append_left]; exact hb i
    · rw [Fin.append_right]; exact hb' j
  · rw [Pi.add_apply, hfe, hge, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

lemma IsSepFun.mul {f g : ℝ × ℝ → ℝ} (hf : IsSepFun f) (hg : IsSepFun g) : IsSepFun (f * g) := by
  obtain ⟨m, a, b, ha, hb, hfe⟩ := hf
  obtain ⟨m', a', b', ha', hb', hge⟩ := hg
  refine ⟨m * m', fun l x => a (finProdFinEquiv.symm l).1 x * a' (finProdFinEquiv.symm l).2 x,
    fun l y => b (finProdFinEquiv.symm l).1 y * b' (finProdFinEquiv.symm l).2 y,
    fun l => (ha _).mul (ha' _), fun l => (hb _).mul (hb' _), fun p => ?_⟩
  rw [Pi.mul_apply, hfe, hge, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv _ _ (fun x => ?_)
  simp only [Equiv.symm_apply_apply]
  ring

lemma IsSepFun.const (c : ℝ) : IsSepFun (fun _ => c) :=
  ⟨1, fun _ _ => c, fun _ _ => 1, fun _ => continuous_const, fun _ => continuous_const,
    fun p => by simp⟩

lemma IsSepFun.fst : IsSepFun (fun p => p.1) :=
  ⟨1, fun _ x => x, fun _ _ => 1, fun _ => continuous_id, fun _ => continuous_const,
    fun p => by simp⟩

lemma IsSepFun.snd : IsSepFun (fun p => p.2) :=
  ⟨1, fun _ _ => 1, fun _ y => y, fun _ => continuous_const, fun _ => continuous_id,
    fun p => by simp⟩


/-- The subalgebra of restrictions of separable functions to a set `S ⊆ ℝ²`. -/
def sepSubalgebra (S : Set (ℝ × ℝ)) : Subalgebra ℝ C(S, ℝ) where
  carrier := {g | ∃ f, IsSepFun f ∧ ∀ x : S, g x = f x}
  mul_mem' := by
    rintro g₁ g₂ ⟨f₁, hf₁, he₁⟩ ⟨f₂, hf₂, he₂⟩
    refine ⟨f₁ * f₂, hf₁.mul hf₂, fun x => ?_⟩
    rw [ContinuousMap.mul_apply, he₁, he₂, Pi.mul_apply]
  add_mem' := by
    rintro g₁ g₂ ⟨f₁, hf₁, he₁⟩ ⟨f₂, hf₂, he₂⟩
    refine ⟨f₁ + f₂, hf₁.add hf₂, fun x => ?_⟩
    rw [ContinuousMap.add_apply, he₁, he₂, Pi.add_apply]
  algebraMap_mem' := by
    intro c
    exact ⟨fun _ => c, IsSepFun.const c, fun x => rfl⟩

lemma sepSubalgebra_separatesPoints (S : Set (ℝ × ℝ)) : (sepSubalgebra S).SeparatesPoints := by
  intro x y hxy
  by_cases h1 : (x : ℝ × ℝ).1 = (y : ℝ × ℝ).1
  · have h2 : (x : ℝ × ℝ).2 ≠ (y : ℝ × ℝ).2 := by
      intro h2; apply hxy; exact Subtype.ext (Prod.ext h1 h2)
    let c : C(S, ℝ) := ⟨fun z : S => (z : ℝ × ℝ).2, continuous_snd.comp continuous_subtype_val⟩
    have hc : c ∈ sepSubalgebra S := ⟨fun p => p.2, IsSepFun.snd, fun z => rfl⟩
    exact ⟨c, ⟨c, hc, rfl⟩, h2⟩
  · let c : C(S, ℝ) := ⟨fun z : S => (z : ℝ × ℝ).1, continuous_fst.comp continuous_subtype_val⟩
    have hc : c ∈ sepSubalgebra S := ⟨fun p => p.1, IsSepFun.fst, fun z => rfl⟩
    exact ⟨c, ⟨c, hc, rfl⟩, h1⟩

/-- **Stone–Weierstrass for kernels**: a continuous function on `ℝ²` is uniformly approximated on
the square `[-n,n]²` by separable functions. -/
theorem exists_sepFun_near {k : ℝ × ℝ → ℝ} (hk : Continuous k) (n : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f, IsSepFun f ∧ ∀ p ∈ Icc (-n) n ×ˢ Icc (-n) n, |k p - f p| < ε := by
  haveI : CompactSpace (Icc (-n) n ×ˢ Icc (-n) n : Set (ℝ × ℝ)) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let kS : C(Icc (-n) n ×ˢ Icc (-n) n, ℝ) := ⟨fun z => k z, hk.comp continuous_subtype_val⟩
  obtain ⟨⟨g, ⟨f, hf, hgf⟩⟩, hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      (sepSubalgebra _) (sepSubalgebra_separatesPoints _) kS ε hε
  refine ⟨f, hf, fun p hp => ?_⟩
  have h := (ContinuousMap.norm_coe_le_norm (g - kS) ⟨p, hp⟩).trans_lt hg
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs, hgf] at h
  rw [abs_sub_comm]
  exact h



/-! ### Compactness of continuous Hilbert–Schmidt kernels on `ℝ` -/

section Compact

/-- A compact operator is approximable by compact operators (closedness of the compact
operators). -/
lemma isCompactOperator_of_forall_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {T : E →L[ℂ] E}
    (h : ∀ ε > 0, ∃ S : E →L[ℂ] E, IsCompactOperator S ∧ ‖T - S‖ ≤ ε) : IsCompactOperator T := by
  choose S hS hTS using fun j : ℕ => h (1 / ((j : ℝ) + 1)) (by positivity)
  refine isCompactOperator_of_tendsto (l := atTop) (F := S) ?_ (Eventually.of_forall hS)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [norm_sub_rev]
  exact hTS j

lemma toReal_rpow_half_le {X : ℝ≥0∞} {ε : ℝ} (hε : 0 ≤ ε) (h : X ≤ ENNReal.ofReal (ε ^ 2)) :
    (X ^ (1 / (2 : ℝ))).toReal ≤ ε := by
  refine ENNReal.toReal_le_of_le_ofReal hε ?_
  calc X ^ (1 / (2 : ℝ)) ≤ (ENNReal.ofReal (ε ^ 2)) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = ENNReal.ofReal ((ε ^ 2) ^ (1 / (2 : ℝ))) :=
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg ε) (by norm_num)
    _ = ENNReal.ofReal ε := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hε]
        norm_num

/-- The `L²` kernel condition from `MemLp`. -/
lemma lintegral_kernel_lt_top {k : ℝ × ℝ → ℂ} (hk : MemLp k 2 (volume.prod volume)) :
    ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) < ∞ :=
  lintegral_sq_lt_top_of_memLp hk

/-- A continuous function cut off to `[-n, n]` is in `L²`. -/
lemma memLp_indicator_Icc {a : ℝ → ℂ} (ha : Continuous a) (n : ℝ) :
    MemLp ((Icc (-n) n).indicator a) 2 volume := by
  rw [memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ha.continuousOn
  refine MemLp.of_bound ha.aestronglyMeasurable C ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Eventually.of_forall hC

/-- A product kernel of `L²` factors is a Hilbert–Schmidt kernel. -/
lemma memLp_prod_kernel {A B : ℝ → ℂ} (hA : Measurable A) (hB : Measurable B)
    (hA2 : MemLp A 2 volume) (hB2 : MemLp B 2 volume) :
    MemLp (fun p : ℝ × ℝ => A p.1 * B p.2) 2 (volume.prod volume) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => A p.1 * B p.2) (volume.prod volume) :=
    ((hA.comp measurable_fst).mul (hB.comp measurable_snd)).aestronglyMeasurable
  show eLpNorm _ 2 _ < ∞
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ofNat_ne_top hm]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have e : ∫⁻ p : ℝ × ℝ, ‖A p.1 * B p.2‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) =
      (∫⁻ x, ‖A x‖ₑ ^ (2 : ℝ)) * ∫⁻ y, ‖B y‖ₑ ^ (2 : ℝ) := by
    rw [← lintegral_prod_mul (hA.eNorm.pow_const _).aemeasurable
      (hB.eNorm.pow_const _).aemeasurable]
    congr 1
    funext p
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  rw [e]
  exact (ENNReal.mul_lt_top (lintegral_sq_lt_top_of_memLp hA2)
    (lintegral_sq_lt_top_of_memLp hB2)).ne

/-- The zero kernel gives the zero operator. -/
lemma kerOp_zero (hk : Measurable fun _ : ℝ × ℝ => (0 : ℂ))
    (hk2 : ∫⁻ p, ‖(fun _ : ℝ × ℝ => (0 : ℂ)) p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) < ∞) :
    kerOp (μ := volume) (fun _ : ℝ × ℝ => (0 : ℂ)) hk hk2 = 0 := by
  ext1 g
  apply Lp.ext
  filter_upwards [kerOp_apply_ae (μ := volume) _ hk hk2 g, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)]
    with x h1 h2
  rw [h1, ContinuousLinearMap.zero_apply, h2]
  simp

/-- The kernel depends only on the function (proof irrelevance). -/
lemma kerOp_congr {k k' : ℝ × ℝ → ℂ} (h : k = k') (hk : Measurable k)
    (hk2 : ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) < ∞) (hk' : Measurable k')
    (hk2' : ∫⁻ p, ‖k' p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) < ∞) :
    kerOp (μ := volume) k hk hk2 = kerOp (μ := volume) k' hk' hk2' := by
  subst h; rfl

/-- Finite sums of product kernels are Hilbert–Schmidt. -/
lemma memLp_sum_prod_kernel {m : ℕ} {A B : Fin m → ℝ → ℂ} (hA : ∀ i, Measurable (A i))
    (hB : ∀ i, Measurable (B i)) (hA2 : ∀ i, MemLp (A i) 2 volume)
    (hB2 : ∀ i, MemLp (B i) 2 volume) (s : Finset (Fin m)) :
    MemLp (fun p : ℝ × ℝ => ∑ i ∈ s, A i p.1 * B i p.2) 2 (volume.prod volume) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : (fun p : ℝ × ℝ => ∑ i ∈ (∅ : Finset (Fin m)), A i p.1 * B i p.2) = 0 := by
      funext p; simp
    rw [e]
    exact MemLp.zero
  | insert j s hj ih =>
    have e : (fun p : ℝ × ℝ => ∑ i ∈ insert j s, A i p.1 * B i p.2) =
        (fun p : ℝ × ℝ => A j p.1 * B j p.2) + fun p : ℝ × ℝ => ∑ i ∈ s, A i p.1 * B i p.2 := by
      funext p; rw [Finset.sum_insert hj, Pi.add_apply]
    rw [e]
    exact (memLp_prod_kernel (hA j) (hB j) (hA2 j) (hB2 j)).add ih

/-- **Finite sums of product kernels give compact operators.** -/
theorem kerOp_sum_prod_compact {m : ℕ} {A B : Fin m → ℝ → ℂ} (hA : ∀ i, Measurable (A i))
    (hB : ∀ i, Measurable (B i)) (hA2 : ∀ i, MemLp (A i) 2 volume)
    (hB2 : ∀ i, MemLp (B i) 2 volume) (s : Finset (Fin m))
    (hk : Measurable fun p : ℝ × ℝ => ∑ i ∈ s, A i p.1 * B i p.2)
    (hk2 : ∫⁻ p, ‖(fun p : ℝ × ℝ => ∑ i ∈ s, A i p.1 * B i p.2) p‖ₑ ^ (2 : ℝ)
      ∂(volume.prod volume) < ∞) :
    IsCompactOperator (kerOp (μ := volume) (fun p : ℝ × ℝ => ∑ i ∈ s, A i p.1 * B i p.2)
      hk hk2) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : (fun p : ℝ × ℝ => ∑ i ∈ (∅ : Finset (Fin m)), A i p.1 * B i p.2) =
        fun _ => (0 : ℂ) := by funext p; simp
    have : kerOp (μ := volume) (fun p : ℝ × ℝ => ∑ i ∈ (∅ : Finset (Fin m)), A i p.1 * B i p.2)
        hk hk2 = 0 := by
      have hk' : Measurable fun _ : ℝ × ℝ => (0 : ℂ) := measurable_const
      have hk2' : ∫⁻ p, ‖(fun _ : ℝ × ℝ => (0 : ℂ)) p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) < ∞ := by
        simp
      rw [← kerOp_zero hk' hk2']
      congr 1
    rw [this]
    exact isCompactOperator_zero
  | insert j s hj ih =>
    have hsm : Measurable fun p : ℝ × ℝ => ∑ i ∈ s, A i p.1 * B i p.2 :=
      Finset.measurable_sum _ fun i _ => ((hA i).comp measurable_fst).mul ((hB i).comp measurable_snd)
    have hsL : MemLp (fun p : ℝ × ℝ => ∑ i ∈ s, A i p.1 * B i p.2) 2 (volume.prod volume) :=
      memLp_sum_prod_kernel hA hB hA2 hB2 s
    have hjm : Measurable fun p : ℝ × ℝ => A j p.1 * B j p.2 :=
      ((hA j).comp measurable_fst).mul ((hB j).comp measurable_snd)
    have hjL := memLp_prod_kernel (hA j) (hB j) (hA2 j) (hB2 j)
    have e : (fun p : ℝ × ℝ => ∑ i ∈ insert j s, A i p.1 * B i p.2) =
        (fun p : ℝ × ℝ => A j p.1 * B j p.2) + fun p : ℝ × ℝ => ∑ i ∈ s, A i p.1 * B i p.2 := by
      funext p; rw [Finset.sum_insert hj, Pi.add_apply]
    have hadd := kerOp_add (μ := volume) hjm (lintegral_sq_lt_top_of_memLp hjL) hsm
      (lintegral_sq_lt_top_of_memLp hsL) (hjm.add hsm)
      (lintegral_sq_lt_top_of_memLp (hjL.add hsL))
    have hc : IsCompactOperator (kerOp (μ := volume)
        ((fun p : ℝ × ℝ => A j p.1 * B j p.2) + fun p : ℝ × ℝ => ∑ i ∈ s, A i p.1 * B i p.2)
        (hjm.add hsm) (lintegral_sq_lt_top_of_memLp (hjL.add hsL))) := by
      rw [hadd]
      exact (kerOp_prod_compact (hA j) (hB j) (hA2 j) (hB2 j) hjm _).add (ih hsm _)
    rwa [kerOp_congr e hk hk2 (hjm.add hsm) (lintegral_sq_lt_top_of_memLp (hjL.add hsL))]


/-- **Continuous Hilbert–Schmidt kernels give compact operators on `L²(ℝ)`**: truncate to the
squares `[-n,n]²` (the tails go to zero by dominated convergence) and approximate on each square
uniformly by separable kernels (Stone–Weierstrass), whose operators have finite rank. -/
theorem kerOp_compact_of_continuous {k : ℝ × ℝ → ℝ} (hk : Continuous k)
    (hk2 : MemLp (fun p => (k p : ℂ)) 2 (volume.prod volume)) :
    IsCompactOperator (kerOp (μ := volume) (fun p => (k p : ℂ))
      (Complex.continuous_ofReal.comp hk).measurable (lintegral_sq_lt_top_of_memLp hk2)) := by
  set kC : ℝ × ℝ → ℂ := fun p => (k p : ℂ) with hkCdef
  have hkCm : Measurable kC := (Complex.continuous_ofReal.comp hk).measurable
  set Sq : ℕ → Set (ℝ × ℝ) := fun n => Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n with hSqdef
  have hSqm : ∀ n, MeasurableSet (Sq n) := fun n => measurableSet_Icc.prod measurableSet_Icc
  have hknm : ∀ n, Measurable ((Sq n).indicator kC) := fun n => hkCm.indicator (hSqm n)
  have hknL : ∀ n, MemLp ((Sq n).indicator kC) 2 (volume.prod volume) :=
    fun n => hk2.indicator (hSqm n).nullMeasurableSet
  -- the truncated kernels give compact operators
  have hcn : ∀ n : ℕ, IsCompactOperator (kerOp (μ := volume) ((Sq n).indicator kC) (hknm n)
      (lintegral_sq_lt_top_of_memLp (hknL n))) := by
    intro n
    apply isCompactOperator_of_forall_approx
    intro ε hε
    set δ : ℝ := ε / (2 * n + 1) with hδdef
    have hδ : 0 < δ := by positivity
    obtain ⟨f, ⟨m, a, b, ha, hb, hfe⟩, hfk⟩ := exists_sepFun_near hk n hδ
    set A : Fin m → ℝ → ℂ := fun i => (Icc (-(n : ℝ)) n).indicator fun x => (a i x : ℂ)
    set B : Fin m → ℝ → ℂ := fun i => (Icc (-(n : ℝ)) n).indicator fun x => (b i x : ℂ)
    have hAm : ∀ i, Measurable (A i) := fun i =>
      (Complex.continuous_ofReal.comp (ha i)).measurable.indicator measurableSet_Icc
    have hBm : ∀ i, Measurable (B i) := fun i =>
      (Complex.continuous_ofReal.comp (hb i)).measurable.indicator measurableSet_Icc
    have hA2 : ∀ i, MemLp (A i) 2 volume := fun i =>
      memLp_indicator_Icc (Complex.continuous_ofReal.comp (ha i)) n
    have hB2 : ∀ i, MemLp (B i) 2 volume := fun i =>
      memLp_indicator_Icc (Complex.continuous_ofReal.comp (hb i)) n
    set sk : ℝ × ℝ → ℂ := fun p => ∑ i ∈ Finset.univ, A i p.1 * B i p.2 with hskdef
    have hskm : Measurable sk := Finset.measurable_sum _ fun i _ =>
      ((hAm i).comp measurable_fst).mul ((hBm i).comp measurable_snd)
    have hskL : MemLp sk 2 (volume.prod volume) := memLp_sum_prod_kernel hAm hBm hA2 hB2 _
    have hsk : sk = (Sq n).indicator fun p => (f p : ℂ) := by
      funext p
      by_cases hp : p ∈ Sq n
      · rw [indicator_of_mem hp, hfe p]
        obtain ⟨h1, h2⟩ := mem_prod.mp hp
        simp only [hskdef, A, B, indicator_of_mem h1, indicator_of_mem h2]
        push_cast
        rfl
      · rw [indicator_of_notMem hp]
        rw [mem_prod, not_and_or] at hp
        simp only [hskdef]
        refine Finset.sum_eq_zero fun i _ => ?_
        rcases hp with h | h
        · simp only [A, indicator_of_notMem h, zero_mul]
        · simp only [B, indicator_of_notMem h, mul_zero]
    refine ⟨kerOp (μ := volume) sk hskm (lintegral_sq_lt_top_of_memLp hskL),
      kerOp_sum_prod_compact hAm hBm hA2 hB2 _ hskm _, ?_⟩
    refine (norm_kerOp_sub_le (hknm n) _ hskm _
      (lintegral_sq_lt_top_of_memLp ((hknL n).sub hskL))).trans
      (toReal_rpow_half_le hε.le ?_)
    -- the kernel difference is at most `δ` on the square and vanishes off it
    have hpt : ∀ p, ‖((Sq n).indicator kC - sk) p‖ₑ ^ (2 : ℝ) ≤
        (Sq n).indicator (fun _ => ENNReal.ofReal (δ ^ 2)) p := by
      intro p
      rw [hsk, Pi.sub_apply]
      by_cases hp : p ∈ Sq n
      · rw [indicator_of_mem hp, indicator_of_mem hp, indicator_of_mem hp]
        have h1 : ‖kC p - (f p : ℂ)‖ₑ = ENNReal.ofReal |k p - f p| := by
          rw [hkCdef, ← Complex.ofReal_sub, ← ofReal_norm_eq_enorm, Complex.norm_real,
            Real.norm_eq_abs]
        rw [h1, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        have := hfk p hp
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [sq_abs]
        nlinarith [abs_nonneg (k p - f p), sq_abs (k p - f p)]
      · rw [indicator_of_notMem hp, indicator_of_notMem hp, indicator_of_notMem hp, sub_zero,
          enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
    calc ∫⁻ p, ‖((Sq n).indicator kC - sk) p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) ≤
        ∫⁻ p, (Sq n).indicator (fun _ => ENNReal.ofReal (δ ^ 2)) p ∂(volume.prod volume) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (δ ^ 2) * (ENNReal.ofReal (2 * n) * ENNReal.ofReal (2 * n)) := by
          rw [lintegral_indicator_const (hSqm n), hSqdef, Measure.prod_prod, Real.volume_Icc]
          congr 2 <;> ring_nf
      _ = ENNReal.ofReal (δ ^ 2 * (2 * n) ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _)]
          ring_nf
      _ ≤ ENNReal.ofReal (ε ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : δ * (2 * n) ≤ ε := by
            rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith
          have h2 : 0 ≤ δ * (2 * n) := by positivity
          nlinarith
  -- the tails
  apply isCompactOperator_of_forall_approx
  intro ε hε
  set F : ℕ → ℝ × ℝ → ℝ≥0∞ := fun n p => ‖(kC - (Sq n).indicator kC) p‖ₑ ^ (2 : ℝ) with hFdef
  have hFm : ∀ n, Measurable (F n) := fun n => ((hkCm.sub (hknm n)).eNorm).pow_const _
  have hFb : ∀ n, F n ≤ᵐ[volume.prod volume] fun p => ‖kC p‖ₑ ^ (2 : ℝ) := by
    intro n
    refine Eventually.of_forall fun p => ?_
    simp only [hFdef, Pi.sub_apply]
    by_cases hp : p ∈ Sq n
    · rw [indicator_of_mem hp, sub_self, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
      exact zero_le
    · rw [indicator_of_notMem hp, sub_zero]
  have hFl : ∀ p, Tendsto (fun n => F n p) atTop (𝓝 0) := by
    intro p
    obtain ⟨N, hN⟩ := exists_nat_ge (max |p.1| |p.2|)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    have hp : p ∈ Sq n := by
      have h1 : |p.1| ≤ n := le_trans (le_trans (le_max_left _ _) hN) (by exact_mod_cast hn)
      have h2 : |p.2| ≤ n := le_trans (le_trans (le_max_right _ _) hN) (by exact_mod_cast hn)
      exact mem_prod.mpr ⟨abs_le.mp h1 |>.imp_left id |> fun h => ⟨h.1, h.2⟩,
        abs_le.mp h2 |> fun h => ⟨h.1, h.2⟩⟩
    simp only [hFdef, Pi.sub_apply, indicator_of_mem hp, sub_self, enorm_zero,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlim := tendsto_lintegral_of_dominated_convergence (fun p => ‖kC p‖ₑ ^ (2 : ℝ)) hFm hFb
    (lintegral_sq_lt_top_of_memLp hk2).ne (Eventually.of_forall hFl)
  rw [lintegral_zero] at hlim
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ 2) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
  refine ⟨_, hcn n, ?_⟩
  refine (norm_kerOp_sub_le hkCm _ (hknm n) _
    (lintegral_sq_lt_top_of_memLp (hk2.sub (hknL n)))).trans (toReal_rpow_half_le hε.le hn.le)

end Compact

end ThermoBlowup
