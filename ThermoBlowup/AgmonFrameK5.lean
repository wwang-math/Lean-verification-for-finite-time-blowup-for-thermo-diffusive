/-
# Task F, part 5: the frame operator on the whole sector and the frame identity
(Lemma `interframev4:kernel`, equation of the frame identity)

* `dilK`: the bounded extension `K_z` of `Γ_z x∂ₓ` on all of `Good`, defined through the resolvent
  identity `K_z = K_w + (w - z)Γ_zK_w` with `w = |z|` and the project's `dilResolvent` at `w`;
  `dilK_ouDomain`: `K_zY = Γ_z(x∂ₓY)` on the Hermite domain.
* `frameOp`: `B_z = νI + ((1-ν)z - μ)Γ_z + (1-ν)aK_z` on `Good`, with `Γ_z` the thermal inverse;
  `frameOp_eq_frameB`: it is the project's `frameB` where both are defined (`Re z ≥ -a/8`).
* `frame_identity`: `(B_zY)^(x) = νŶ(x) + ∫_0^∞ 𝓕_z(x, y)Ŷ(y)dy` for every `Y` in the Hermite
  domain (in particular `Y = Φ_zg` and `Y = Γ_zg`) and `x ≥ 0`, with the kernel
  `𝓕_z = ((1-ν)z - μ)Γ_z^{phys} - (1-ν)a∂_y(yΓ_z^{phys})` of `frameKernel`.
-/
import ThermoBlowup.AgmonFrameK4

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup.AgmonScalar

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### `K_z` on the whole sector -/

lemma normC_re (ha : 0 < a) (z : ℂ) : -(a / 8) ≤ ((‖z‖ : ℝ) : ℂ).re := by
  rw [Complex.ofReal_re]; have := norm_nonneg z; linarith

lemma normC_ne {z : ℂ} (hz0 : z ≠ 0) : ((‖z‖ : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0)

lemma norm_normC (z : ℂ) : ‖((‖z‖ : ℝ) : ℂ)‖ = ‖z‖ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]

/-- `w = |z|` lies in `Good` with `z`. -/
lemma good_normC (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) :
    (thermalData ha).Good ((‖z‖ : ℝ) : ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [norm_normC, Complex.ofReal_re]; have := norm_nonneg z; linarith
  · rw [norm_normC]; exact h.2

/-- `K_wY = Γ_w(x∂ₓY)` on the Hermite domain (`Re w ≥ -a/8`). -/
theorem dilResolvent_ouDomain (ha : 0 < a) {w : ℂ} (hw : -(a / 8) ≤ w.re) (hw0 : w ≠ 0)
    (Y : ouDomain ha) :
    dilResolvent ha hw hw0 (Y : 𝓗) = freeResolvent ha hw hw0 (dilOp ha Y) := by
  apply (hermiteBasis ha).repr.injective
  refine lp.ext (funext fun n => ?_)
  rw [repr_dilResolvent, repr_freeResolvent, repr_dilOp]
  simp only [dilDiag, dilShift, dilCoeff]
  ring

/-- **`K_z`, the bounded extension of `Γ_z x∂ₓ` on the whole sector**:
`K_z = K_w + (w - z)Γ_zK_w` with `w = |z|`. -/
noncomputable def dilK (ha : 0 < a) (z : ℂ) (hz0 : z ≠ 0) : 𝓗 →L[ℂ] 𝓗 :=
  dilResolvent ha (normC_re ha z) (normC_ne hz0) +
    (((‖z‖ : ℝ) : ℂ) - z) • ((thermalData ha).inv z).comp
      (dilResolvent ha (normC_re ha z) (normC_ne hz0))

/-- **`K_zY = Γ_z(x∂ₓY)`** on the Hermite domain. -/
theorem dilK_ouDomain (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) (Y : ouDomain ha) :
    dilK ha z h.ne_zero (Y : 𝓗) = (thermalData ha).inv z (dilOp ha Y) := by
  have hw := good_normC ha h
  have e1 := dilResolvent_ouDomain ha (normC_re ha z) (normC_ne h.ne_zero) Y
  rw [← thermal_inv_eq ha hw] at e1
  have hres := ScalarData.resolvent_identity h hw (dilOp ha Y)
  rw [dilK, add_apply, smul_apply, ContinuousLinearMap.comp_apply, e1]
  linear_combination (norm := module) hres

/-- **The frame multiplier on the whole sector**:
`B_z = νI + ((1-ν)z - μ)Γ_z + (1-ν)aK_z`. -/
noncomputable def frameOp (ha : 0 < a) (z : ℂ) (hz0 : z ≠ 0) (ν μ : ℝ) : 𝓗 →L[ℂ] 𝓗 :=
  (ν : ℂ) • ContinuousLinearMap.id ℂ _ + ((1 - ν) * z - μ) • (thermalData ha).inv z +
    (((1 - ν) * a : ℝ) : ℂ) • dilK ha z hz0

/-- `B_zY = νY + ((1-ν)z - μ)Γ_zY + (1-ν)aΓ_z(x∂ₓY)` on the Hermite domain. -/
theorem frameOp_ouDomain (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) (ν μ : ℝ)
    (Y : ouDomain ha) :
    frameOp ha z h.ne_zero ν μ (Y : 𝓗) = (ν : ℂ) • (Y : 𝓗) +
      ((1 - ν) * z - μ) • (thermalData ha).inv z (Y : 𝓗) +
        (((1 - ν) * a : ℝ) : ℂ) • (thermalData ha).inv z (dilOp ha Y) := by
  rw [frameOp, add_apply, add_apply,
    smul_apply, smul_apply, smul_apply,
    ContinuousLinearMap.id_apply, dilK_ouDomain ha h Y]

/-- **`B_z` agrees with the project's `frameB`** where both are defined. -/
theorem frameOp_eq_frameB (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z)
    (hz : -(a / 8) ≤ z.re) (ν μ : ℝ) :
    frameOp ha z h.ne_zero ν μ = frameB ha hz h.ne_zero ν μ := by
  have hK : dilK ha z h.ne_zero = dilResolvent ha hz h.ne_zero := by
    ext1 u
    have heq : ∀ N, dilK ha z h.ne_zero (hTrunc ha u N) = dilResolvent ha hz h.ne_zero
        (hTrunc ha u N) := by
      intro N
      have e := dilK_ouDomain ha h ⟨hTrunc ha u N, hTrunc_mem ha u N⟩
      rw [thermal_inv_eq ha h hz h.ne_zero] at e
      exact e.trans (dilResolvent_ouDomain ha hz h.ne_zero ⟨hTrunc ha u N, hTrunc_mem ha u N⟩).symm
    have h1 := ((dilK ha z h.ne_zero).continuous.tendsto u).comp (tendsto_hTrunc ha u)
    have h2 := ((dilResolvent ha hz h.ne_zero).continuous.tendsto u).comp (tendsto_hTrunc ha u)
    refine tendsto_nhds_unique h1 ?_
    refine h2.congr fun N => ?_
    simp only [Function.comp_apply]
    exact (heq N).symm
  rw [frameOp, frameB, hK, thermal_inv_eq ha h hz h.ne_zero]

/-! ### The frame identity -/

section Identity

variable (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) {x : ℝ} (hx : 0 ≤ x)
  (Y : ouDomain ha)

include h hx

lemma integrableOn_phys_mul :
    IntegrableOn (fun y => thermalPhys ha z x y * ouRep ha (Y : 𝓗) y) (Ioi 0) := by
  have hr := thermal_row_form ha h hx
  have hYf := (ouRep_spec ha (mem_formDomain_of_ouDomain ha Y)).2.1
  have I : Integrable (fun y => conj (ouRep ha ((thermalData ha).row z x) y) *
      ouRep ha (Y : 𝓗) y) (ouMeasure a) := by
    refine (L2.integrable_inner (𝕜 := ℂ) ((thermalData ha).row z x) (Y : 𝓗)).congr ?_
    filter_upwards [(ouRep_spec ha hr).2.1, hYf] with y h1 h2
    rw [h1, h2, RCLike.inner_apply']
  have := (integrableOn_ouW_mul_complex ha I).const_mul ((Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ)
  refine IntegrableOn.congr_fun this (fun y _ => ?_) measurableSet_Ioi
  rw [thermalPhys_eq]
  ring

lemma integrableOn_dil_mul :
    IntegrableOn (fun y => (thermalPhys ha z x y + (y : ℂ) * thermalPhysD ha z x y) *
      ouRep ha (Y : 𝓗) y) (Ioi 0) := by
  have hr := thermal_row_form ha h hx
  set r := (thermalData ha).row z x with hrdef
  have hYf := (ouRep_spec ha (mem_formDomain_of_ouDomain ha Y)).2.1
  have int_of : ∀ (v w : 𝓗) (f g : ℝ → ℂ), (v : ℝ → ℂ) =ᵐ[ouMeasure a] f →
      (w : ℝ → ℂ) =ᵐ[ouMeasure a] g → Integrable (fun y => conj (f y) * g y) (ouMeasure a) := by
    intro v w f g hv hw
    refine (L2.integrable_inner (𝕜 := ℂ) v w).congr ?_
    filter_upwards [hv, hw] with y h1 h2
    rw [h1, h2, RCLike.inner_apply']
  have I1 := int_of (wDer ha r) (xLp ha Y) _ _ (ae_eq_refl _) (nice_ouRep ha Y).memX.coeFn_toLp
  have I2 := int_of r (Y : 𝓗) _ _ (ouRep_spec ha hr).2.1 hYf
  have I3 := int_of (momLp ha r) (xLp ha Y) _ _ (momLp_ae ha hr) (nice_ouRep ha Y).memX.coeFn_toLp
  have I : Integrable (fun y => (conj ((wDer ha r : ℝ → ℂ) y) * ((y : ℂ) * ouRep ha (Y : 𝓗) y) +
      conj (ouRep ha r y) * ouRep ha (Y : 𝓗) y) -
      (a : ℂ) * (conj ((y : ℂ) * ouRep ha r y) * ((y : ℂ) * ouRep ha (Y : 𝓗) y))) (ouMeasure a) :=
    (I1.add I2).sub (I3.const_mul _)
  have := (integrableOn_ouW_mul_complex ha I).const_mul ((Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ)
  refine IntegrableOn.congr_fun this (fun y _ => ?_) measurableSet_Ioi
  rw [thermalPhys_dil_eq]
  simp only [map_add, map_sub, map_mul, Complex.conj_ofReal]
  ring

/-- **Lemma `interframev4:kernel`, the frame identity**: for `z ∈ Good`, `x ≥ 0` and `Y` in the
Hermite domain, `(B_zY)^(x) = νŶ(x) + ∫_0^∞ 𝓕_z(x, y)Ŷ(y)dy`. -/
theorem frame_identity (ν μ : ℝ) :
    ouRep ha (frameOp ha z h.ne_zero ν μ (Y : 𝓗)) x =
      ν * ouRep ha (Y : 𝓗) x + ∫ y in Ioi 0, frameKernel ha ν μ z x y * ouRep ha (Y : 𝓗) y := by
  have F : ∀ {u : 𝓗}, u ∈ ouDomain ha → u ∈ formDomain ha :=
    fun hu => mem_formDomain_of_ouDomain ha ⟨_, hu⟩
  have hYo : (Y : 𝓗) ∈ ouDomain ha := Y.2
  have hYae := (ouRep_spec ha (F hYo)).2.1
  have g1 : (thermalData ha).inv z (Y : 𝓗) ∈ ouDomain ha := ScalarData.inv_mem h _
  have g2 : (thermalData ha).inv z (dilOp ha Y) ∈ ouDomain ha := ScalarData.inv_mem h _
  have m1 : (ν : ℂ) • (Y : 𝓗) ∈ ouDomain ha := (ouDomain ha).smul_mem _ hYo
  have m2 : ((1 - ν) * z - μ) • (thermalData ha).inv z (Y : 𝓗) ∈ ouDomain ha :=
    (ouDomain ha).smul_mem _ g1
  have m3 : (((1 - ν) * a : ℝ) : ℂ) • (thermalData ha).inv z (dilOp ha Y) ∈ ouDomain ha :=
    (ouDomain ha).smul_mem _ g2
  have m12 := (ouDomain ha).add_mem m1 m2
  have m123 := (ouDomain ha).add_mem m12 m3
  rw [frameOp_ouDomain ha h ν μ Y, ouRep_add_of_mem ha (F m12) (F m3) (F m123) hx,
    ouRep_add_of_mem ha (F m1) (F m2) (F m12) hx, ouRep_smul_of_mem ha _ (F hYo) (F m1) hx,
    ouRep_smul_of_mem ha _ (F g1) (F m2) hx, ouRep_smul_of_mem ha _ (F g2) (F m3) hx,
    thermal_phys_repr ha h hx, thermal_dil_repr ha h hx Y]
  have e1 : ∫ y in Ioi 0, thermalPhys ha z x y * (Y : 𝓗) y =
      ∫ y in Ioi 0, thermalPhys ha z x y * ouRep ha (Y : 𝓗) y := by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    have h1 : ∀ᵐ y ∂(volume.restrict (Ioi 0)), (Y : 𝓗) y = ouRep ha (Y : 𝓗) y :=
      (ouMeasure_ac a).ae_le hYae
    rw [ae_restrict_iff' measurableSet_Ioi] at h1
    filter_upwards [h1] with y hy hy0
    rw [hy hy0]
  rw [e1]
  have I1 := integrableOn_phys_mul ha h hx Y
  have I2 := integrableOn_dil_mul ha h hx Y
  have e2 : ∫ y in Ioi 0, frameKernel ha ν μ z x y * ouRep ha (Y : 𝓗) y =
      ((1 - ν) * z - μ) * (∫ y in Ioi 0, thermalPhys ha z x y * ouRep ha (Y : 𝓗) y) -
        (((1 - ν) * a : ℝ) : ℂ) * ∫ y in Ioi 0, (thermalPhys ha z x y +
          (y : ℂ) * thermalPhysD ha z x y) * ouRep ha (Y : 𝓗) y := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (I1.const_mul _)
      (I2.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
    simp only [frameKernel]
    ring
  rw [e2]
  ring

end Identity

end ThermoBlowup.AgmonScalar
