/-
# Riesz projections and the reduced inverse

For a (possibly unbounded) linear operator `T : D → E` on a complex Banach space with a
holomorphic two-sided resolvent `R(z) = (z - T)⁻¹` on an open set `U`, and a circle `C ⊂ U`:

* the **Riesz projection** `Π = (2πi)⁻¹∮_C R(z)dz` is idempotent, commutes with every `R(w)`,
  maps into `D`, commutes with `T` there (`TΠ = (2πi)⁻¹∮ zR(z)dz` is bounded), fixes the
  eigenvectors whose eigenvalue lies inside `C`, kills those outside, and vanishes if `R` is
  holomorphic on the closed disc; if some `R(z₀)` is compact, its range is finite-dimensional;
* for a circle about `0`, the **reduced inverse** `𝒯 = -(2πi)⁻¹∮_C z⁻¹R(z)dz` satisfies
  `T𝒯 = 𝒯T = I - Π` and `𝒯Π = Π𝒯 = 0` (equation `ampv4:reducedinverse` and the contour
  properties `𝓛𝒯 = 𝒯𝓛 = Q`, `𝒯Π = Π𝒯 = 0` of Theorem `ampv4:theorem`).

The products of contour integrals are computed by Fubini on the torus and the Cauchy integrals
`∮ (w - z)⁻¹`. Through a compact right inverse `R₀` of `s - T`, the resolvent is
`R(z) = R₀(1 + (z - s)R₀)⁻¹` on the (open) set of non-eigenvalues; this applies to the coupled
operator `𝓛` of `CoupledOp.lean`.
-/
import ThermoBlowup.CoupledOp
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Analysis.Complex.Polynomial.Basic

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real

namespace ThermoBlowup

/-! ### Circle integrals: linear maps, Fubini, parameters -/

section CircleTools

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Continuous linear maps commute with circle integrals. -/
lemma clm_circleIntegral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (L : F →L[ℂ] G) {f : ℂ → F} {c : ℂ} {r : ℝ} (hf : CircleIntegrable f c r) :
    (∮ z in C(c, r), L (f z)) = L (∮ z in C(c, r), f z) := by
  unfold circleIntegral
  rw [← L.intervalIntegral_comp_comm hf.out]
  congr 1
  ext θ
  rw [L.map_smul]

omit [NormedSpace ℂ F] [CompleteSpace F] in
/-- A function continuous on the product of two circles, composed with the two
parametrizations, is continuous on `ℝ²`. -/
lemma continuous_torus {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h2 : 0 ≤ r₂) {K : ℂ → ℂ → F}
    (hK : ContinuousOn (Function.uncurry K) (sphere c₁ r₁ ×ˢ sphere c₂ r₂)) :
    Continuous (fun p : ℝ × ℝ => K (circleMap c₁ r₁ p.1) (circleMap c₂ r₂ p.2)) := by
  have hm : Continuous (fun p : ℝ × ℝ => (circleMap c₁ r₁ p.1, circleMap c₂ r₂ p.2)) :=
    ((continuous_circleMap _ _).comp continuous_fst).prodMk
      ((continuous_circleMap _ _).comp continuous_snd)
  exact hK.comp_continuous hm fun p => ⟨circleMap_mem_sphere _ h1 _, circleMap_mem_sphere _ h2 _⟩

omit [CompleteSpace F] in
/-- A circle integral of a function continuous on the product of two circles is circle
integrable in the remaining variable. -/
lemma circleIntegrable_circleIntegral {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h2 : 0 ≤ r₂)
    {K : ℂ → ℂ → F} (hK : ContinuousOn (Function.uncurry K) (sphere c₁ r₁ ×ˢ sphere c₂ r₂)) :
    CircleIntegrable (fun z => ∮ w in C(c₂, r₂), K z w) c₁ r₁ := by
  have hc := continuous_torus h1 h2 hK
  have hj : Continuous (fun p : ℝ × ℝ =>
      deriv (circleMap c₂ r₂) p.2 • K (circleMap c₁ r₁ p.1) (circleMap c₂ r₂ p.2)) := by
    simp only [deriv_circleMap]
    exact (((continuous_circleMap 0 r₂).comp continuous_snd).mul continuous_const).smul hc
  have : Continuous (fun θ : ℝ => ∮ w in C(c₂, r₂), K (circleMap c₁ r₁ θ) w) := by
    simp only [circleIntegral]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ η => deriv (circleMap c₂ r₂) η • K (circleMap c₁ r₁ θ) (circleMap c₂ r₂ η))
      hj _ _
  exact this.intervalIntegrable _ _

omit [CompleteSpace F] in
/-- **Fubini for circle integrals** of a function continuous on the product of the circles. -/
lemma circleIntegral_swap {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h2 : 0 ≤ r₂) {K : ℂ → ℂ → F}
    (hK : ContinuousOn (Function.uncurry K) (sphere c₁ r₁ ×ˢ sphere c₂ r₂)) :
    (∮ z in C(c₁, r₁), ∮ w in C(c₂, r₂), K z w) = ∮ w in C(c₂, r₂), ∮ z in C(c₁, r₁), K z w := by
  set H : ℝ → ℝ → F := fun θ η => deriv (circleMap c₁ r₁) θ • deriv (circleMap c₂ r₂) η •
    K (circleMap c₁ r₁ θ) (circleMap c₂ r₂ η) with hH
  have hc := continuous_torus h1 h2 hK
  have hHc : Continuous (Function.uncurry H) := by
    simp only [hH, deriv_circleMap]
    exact (((continuous_circleMap 0 r₁).comp continuous_fst).mul continuous_const).smul
      ((((continuous_circleMap 0 r₂).comp continuous_snd).mul continuous_const).smul hc)
  have eL : (∮ z in C(c₁, r₁), ∮ w in C(c₂, r₂), K z w) =
      ∫ θ in (0 : ℝ)..2 * π, ∫ η in (0 : ℝ)..2 * π, H θ η := by
    simp only [circleIntegral, hH]
    congr 1; ext θ
    rw [intervalIntegral.integral_smul]
  have eR : (∮ w in C(c₂, r₂), ∮ z in C(c₁, r₁), K z w) =
      ∫ η in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..2 * π, H θ η := by
    simp only [circleIntegral, hH]
    congr 1; ext η
    rw [← intervalIntegral.integral_smul]
    congr 1; ext θ
    rw [smul_comm]
  rw [eL, eR]
  simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine MeasureTheory.integral_integral_swap ?_
  rw [Measure.prod_restrict]
  refine (hHc.continuousOn.integrableOn_compact
    ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)))).mono_set ?_
  exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

/-- `∮ 1 = 0`. -/
lemma circleIntegral_one (c : ℂ) (r : ℝ) : (∮ z in C(c, r), (1 : ℂ)) = 0 := by
  have := circleIntegral.integral_sub_zpow_of_ne (n := 0) (by norm_num) c c r
  simpa using this

/-- `∮ (w - z)⁻¹ dz = 0` for `w` outside the closed disc. -/
lemma circleIntegral_inv_sub_out {c w : ℂ} {r : ℝ} (hr : 0 ≤ r) (hw : r < dist w c) :
    (∮ z in C(c, r), (w - z)⁻¹) = 0 := by
  refine circleIntegral_eq_zero_of_differentiable_on_off_countable hr countable_empty ?_ ?_
  · refine ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) fun z hz => ?_
    rw [sub_ne_zero]; rintro rfl
    rw [mem_closedBall] at hz; linarith
  · intro z hz
    refine ((differentiableAt_const _).sub differentiableAt_id).inv ?_
    rw [sub_ne_zero]; rintro rfl
    rw [mem_diff, mem_ball] at hz; linarith [hz.1]

/-- `∮ (w - z)⁻¹ dw = 2πi` for `z` inside the disc. -/
lemma circleIntegral_sub_inv_in {c z : ℂ} {r : ℝ} (hz : dist z c < r) :
    (∮ w in C(c, r), (w - z)⁻¹) = 2 * π * I :=
  circleIntegral.integral_sub_inv_of_mem_ball hz

/-- `∮ (w - z)⁻¹ dw = 0` for `z` outside the closed disc. -/
lemma circleIntegral_sub_inv_out {c z : ℂ} {r : ℝ} (hr : 0 ≤ r) (hz : r < dist z c) :
    (∮ w in C(c, r), (w - z)⁻¹) = 0 := by
  refine circleIntegral_eq_zero_of_differentiable_on_off_countable hr countable_empty ?_ ?_
  · refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun w hw => ?_
    rw [sub_ne_zero]; rintro rfl
    rw [mem_closedBall] at hw; linarith
  · intro w hw
    refine (differentiableAt_id.sub (differentiableAt_const _)).inv ?_
    rw [sub_ne_zero]; rintro rfl
    rw [mem_diff, mem_ball] at hw; linarith [hw.1]

/-- `∮ (w - z)⁻¹ dz = -2πi` for `w` inside the disc. -/
lemma circleIntegral_inv_sub_in {c w : ℂ} {r : ℝ} (hw : dist w c < r) :
    (∮ z in C(c, r), (w - z)⁻¹) = -(2 * π * I) := by
  have e : ∀ z ∈ sphere c r, (w - z)⁻¹ = (-1 : ℂ) * (z - w)⁻¹ := by
    intro z _
    rw [← neg_sub, inv_neg, neg_one_mul]
  rw [circleIntegral.integral_congr (le_trans dist_nonneg hw.le) e,
    circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball hw]
  ring

end CircleTools

/-! ### Resolvents and their contour integrals -/

section Resolvent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E}

/-- **`R` is the resolvent of `T` on `U`**: for `z ∈ U`, `R z` maps into `D` and is a two-sided
inverse of `z - T`. -/
structure IsResolventOn (T : D →ₗ[ℂ] E) (U : Set ℂ) (R : ℂ → E →L[ℂ] E) : Prop where
  mem : ∀ z ∈ U, ∀ g, R z g ∈ D
  right : ∀ z (hz : z ∈ U) g, z • R z g - T ⟨R z g, mem z hz g⟩ = g
  left : ∀ z ∈ U, ∀ u : D, R z (z • (u : E) - T u) = u

namespace IsResolventOn

variable {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}

/-- `R(z)Tu = zR(z)u - u` on `D`. -/
lemma apply_T (H : IsResolventOn T U R) {z : ℂ} (hz : z ∈ U) (u : D) :
    R z (T u) = z • R z u - u := by
  have := H.left z hz u
  rw [map_sub, map_smul] at this
  linear_combination (norm := module) (-1 : ℂ) • this

/-- **The resolvent identity** `R(z) - R(w) = (w - z)R(z)R(w)`. -/
lemma identity (H : IsResolventOn T U R) {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) :
    R z - R w = (w - z) • (R z * R w) := by
  ext g
  have hyD := H.mem w hw g
  have h1 := H.right w hw g
  have h2 := H.left z hz ⟨R w g, hyD⟩
  have e : z • R w g - T ⟨R w g, hyD⟩ = (z - w) • R w g + g := by
    linear_combination (norm := module) h1
  rw [e, map_add, map_smul] at h2
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply]
  linear_combination (norm := module) h2

/-- Resolvents commute. -/
lemma comm (H : IsResolventOn T U R) {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) :
    R z * R w = R w * R z := by
  by_cases h : z = w
  · rw [h]
  · have h1 := H.identity hz hw
    have h2 := H.identity hw hz
    have hne : w - z ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have key : (w - z) • (R z * R w) = (w - z) • (R w * R z) := by
      rw [← h1]
      have : (w - z) • (R w * R z) = -((z - w) • (R w * R z)) := by
        rw [← neg_smul, neg_sub]
      rw [this, ← h2, neg_sub]
    exact smul_right_injective _ hne key

/-- `R(z) = R(z₀) + (z₀ - z)R(z₀)R(z)`. -/
lemma factor (H : IsResolventOn T U R) {z₀ z : ℂ} (h0 : z₀ ∈ U) (hz : z ∈ U) :
    R z = R z₀ + (z₀ - z) • (R z₀ * R z) := by
  have h := H.identity h0 hz
  linear_combination (norm := module) (-1 : ℂ) • h

/-- An eigenvector `Tu = λu` has `R(z)u = (z - λ)⁻¹u` for `z ∈ U`, and `λ ∉ U` unless `u = 0`. -/
lemma apply_eigen (H : IsResolventOn T U R) {z lam : ℂ} (hz : z ∈ U) (u : D)
    (hu : T u = lam • (u : E)) : (z - lam) • R z u = u := by
  have := H.left z hz u
  rw [hu, ← sub_smul, map_smul] at this
  exact this

end IsResolventOn

/-- `∮_{C(c,r)} φ(z)R(z) dz`. -/
noncomputable def cInt (R : ℂ → E →L[ℂ] E) (φ : ℂ → ℂ) (c : ℂ) (r : ℝ) : E →L[ℂ] E :=
  ∮ z in C(c, r), φ z • R z

variable {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}

omit [CompleteSpace E] in
lemma cInt_integrable {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hRc : ContinuousOn R (sphere c r))
    {φ : ℂ → ℂ} (hφ : ContinuousOn φ (sphere c r)) :
    CircleIntegrable (fun z => φ z • R z) c r :=
  (hφ.smul hRc).circleIntegrable hr

lemma cInt_apply {c : ℂ} {r : ℝ} {φ : ℂ → ℂ} (hi : CircleIntegrable (fun z => φ z • R z) c r)
    (g : E) : cInt R φ c r g = ∮ z in C(c, r), φ z • R z g := by
  unfold cInt
  have := clm_circleIntegral (ContinuousLinearMap.apply ℂ E g) hi
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply] at this
  exact this.symm

lemma cInt_smul (k : ℂ) (φ : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    cInt R (fun z => k * φ z) c r = k • cInt R φ c r := by
  unfold cInt
  rw [← circleIntegral.integral_smul]
  congr 1; ext z
  rw [smul_smul]

lemma cInt_congr {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {φ ψ : ℂ → ℂ} (h : EqOn φ ψ (sphere c r)) :
    cInt R φ c r = cInt R ψ c r := by
  unfold cInt
  exact circleIntegral.integral_congr hr fun z hz => by simp only [h hz]

lemma cInt_zero (c : ℂ) (r : ℝ) : cInt R (fun _ => 0) c r = 0 := by
  simp [cInt, circleIntegral]

/-- **Factorization through a fixed resolvent**:
`∮φR = R(z₀)[(∮φ)I + ∮φ(z)(z₀ - z)R(z)dz]`. -/
theorem cInt_factor (H : IsResolventOn T U R) {z₀ c : ℂ} {r : ℝ} (hr : 0 ≤ r) (h0 : z₀ ∈ U)
    (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r)) {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ (sphere c r)) :
    cInt R φ c r = R z₀ * ((∮ z in C(c, r), φ z) • (1 : E →L[ℂ] E) +
      cInt R (fun z => φ z * (z₀ - z)) c r) := by
  have hi1 : CircleIntegrable (fun z => φ z • (1 : E →L[ℂ] E)) c r :=
    (hφ.smul continuousOn_const).circleIntegrable hr
  have hi2 : CircleIntegrable (fun z => (φ z * (z₀ - z)) • R z) c r :=
    cInt_integrable hr hRc (hφ.mul (continuousOn_const.sub continuousOn_id))
  have e1 : cInt R φ c r = ∮ z in C(c, r),
      R z₀ * (φ z • (1 : E →L[ℂ] E) + (φ z * (z₀ - z)) • R z) := by
    unfold cInt
    refine circleIntegral.integral_congr hr fun z hz => ?_
    have hf := H.factor h0 (hS hz)
    rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one]
    conv_lhs => rw [hf]
    rw [smul_add, smul_smul]
  have hi12 : CircleIntegrable (fun z => φ z • (1 : E →L[ℂ] E) + (φ z * (z₀ - z)) • R z) c r :=
    hi1.add hi2
  have e2 := clm_circleIntegral (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (R z₀)) hi12
  simp only [ContinuousLinearMap.mul_apply'] at e2
  rw [e1, e2, circleIntegral.integral_add hi1 hi2, circleIntegral.integral_smul_const]
  rfl

/-- **`T` on a contour integral**: `∮φR` maps into `D` and
`T∮φR = ∮φ(z)zR(z)dz - (∮φ)I`. -/
theorem cInt_mem_T (H : IsResolventOn T U R) {z₀ c : ℂ} {r : ℝ} (hr : 0 ≤ r) (h0 : z₀ ∈ U)
    (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r)) {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ (sphere c r)) (g : E) :
    ∃ h : cInt R φ c r g ∈ D,
      T ⟨cInt R φ c r g, h⟩ = cInt R (fun z => φ z * z) c r g - (∮ z in C(c, r), φ z) • g := by
  have hf := cInt_factor H hr h0 hS hRc hφ
  set M := (∮ z in C(c, r), φ z) • (1 : E →L[ℂ] E) + cInt R (fun z => φ z * (z₀ - z)) c r
    with hM
  have hmem : cInt R φ c r g = R z₀ (M g) := by rw [hf]; rfl
  have hD : cInt R φ c r g ∈ D := by rw [hmem]; exact H.mem z₀ h0 (M g)
  refine ⟨hD, ?_⟩
  have hT := H.right z₀ h0 (M g)
  have hlin : cInt R (fun z => φ z * z) c r =
      z₀ • cInt R φ c r - cInt R (fun z => φ z * (z₀ - z)) c r := by
    have i1 : CircleIntegrable (fun z => z₀ • (φ z • R z)) c r :=
      (cInt_integrable hr hRc hφ).const_smul (a := z₀)
    have i2 : CircleIntegrable (fun z => (φ z * (z₀ - z)) • R z) c r :=
      cInt_integrable (φ := fun z => φ z * (z₀ - z)) hr hRc
        (hφ.mul (continuousOn_const.sub continuousOn_id))
    unfold cInt
    beta_reduce
    rw [← circleIntegral.integral_smul, ← circleIntegral.integral_sub i1 i2]
    refine circleIntegral.integral_congr hr fun z _ => ?_
    rw [smul_smul, ← sub_smul]
    congr 1; ring
  have e : T ⟨cInt R φ c r g, hD⟩ = T ⟨R z₀ (M g), H.mem z₀ h0 (M g)⟩ := by
    congr 1; exact Subtype.ext hmem
  rw [e, hlin]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
  rw [hmem]
  have hMg : M g = (∮ z in C(c, r), φ z) • g + cInt R (fun z => φ z * (z₀ - z)) c r g := by
    simp [hM]
  linear_combination (norm := module) (-1 : ℂ) • hT + (-1 : ℂ) • hMg

/-- **A contour integral on `T u`**: `(∮φR)Tu = (∮φ(z)zR(z)dz)u - (∮φ)u`. -/
theorem cInt_T_apply (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hS : sphere c r ⊆ U)
    (hRc : ContinuousOn R (sphere c r)) {φ : ℂ → ℂ} (hφ : ContinuousOn φ (sphere c r)) (u : D) :
    cInt R φ c r (T u) = cInt R (fun z => φ z * z) c r u - (∮ z in C(c, r), φ z) • (u : E) := by
  have hφz : ContinuousOn (fun z => φ z * z) (sphere c r) := hφ.mul continuousOn_id
  rw [cInt_apply (cInt_integrable hr hRc hφ), cInt_apply (cInt_integrable hr hRc hφz)]
  have e : ∀ z ∈ sphere c r, φ z • R z (T u) = (φ z * z) • R z u - φ z • (u : E) := by
    intro z hz
    rw [H.apply_T (hS hz) u, smul_sub, smul_smul]
  have hRu : ContinuousOn (fun z => R z (u : E)) (sphere c r) :=
    (ContinuousLinearMap.apply ℂ E (u : E)).continuous.comp_continuousOn hRc
  have i1 : CircleIntegrable (fun z => (φ z * z) • R z (u : E)) c r :=
    (hφz.smul hRu).circleIntegrable hr
  have i2 : CircleIntegrable (fun z => φ z • (u : E)) c r :=
    (hφ.smul continuousOn_const).circleIntegrable hr
  rw [circleIntegral.integral_congr hr e, circleIntegral.integral_sub i1 i2,
    circleIntegral.integral_smul_const]

/-- **Contour integrals commute with the resolvents.** -/
theorem cInt_comm (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hS : sphere c r ⊆ U)
    (hRc : ContinuousOn R (sphere c r)) {φ : ℂ → ℂ} (hφ : ContinuousOn φ (sphere c r)) {w : ℂ}
    (hw : w ∈ U) : cInt R φ c r * R w = R w * cInt R φ c r := by
  have hi := cInt_integrable hr hRc hφ
  unfold cInt
  have e1 := clm_circleIntegral ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (R w)) hi
  have e2 := clm_circleIntegral (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (R w)) hi
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at e1 e2
  rw [← e1, ← e2]
  refine circleIntegral.integral_congr hr fun z hz => ?_
  rw [smul_mul_assoc, mul_smul_comm, H.comm (hS hz) hw]

/-- **The product of two contour integrals** over disjoint circles (Fubini on the torus and the
resolvent identity):
`(∮_{C₁}φR)(∮_{C₂}ψR) = ∮_{C₁}φΨR - ∮_{C₂}ψΦR` with `Ψ(z) = ∮_{C₂}ψ(w)(w - z)⁻¹dw` and
`Φ(w) = ∮_{C₁}φ(z)(w - z)⁻¹dz`. -/
theorem cInt_mul (H : IsResolventOn T U R) {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h2 : 0 ≤ r₂)
    (hS1 : sphere c₁ r₁ ⊆ U) (hS2 : sphere c₂ r₂ ⊆ U)
    (hdisj : ∀ z ∈ sphere c₁ r₁, ∀ w ∈ sphere c₂ r₂, z ≠ w)
    (hR1 : ContinuousOn R (sphere c₁ r₁)) (hR2 : ContinuousOn R (sphere c₂ r₂))
    {φ ψ : ℂ → ℂ} (hφ : ContinuousOn φ (sphere c₁ r₁)) (hψ : ContinuousOn ψ (sphere c₂ r₂))
    {Ψ Φ : ℂ → ℂ} (hΨ : ∀ z ∈ sphere c₁ r₁, (∮ w in C(c₂, r₂), ψ w * (w - z)⁻¹) = Ψ z)
    (hΦ : ∀ w ∈ sphere c₂ r₂, (∮ z in C(c₁, r₁), φ z * (w - z)⁻¹) = Φ w)
    (hΨc : ContinuousOn Ψ (sphere c₁ r₁)) :
    cInt R φ c₁ r₁ * cInt R ψ c₂ r₂ =
      cInt R (fun z => φ z * Ψ z) c₁ r₁ - cInt R (fun w => ψ w * Φ w) c₂ r₂ := by
  set k : ℂ → ℂ → ℂ := fun z w => φ z * ψ w * (w - z)⁻¹ with hk
  have hkc : ContinuousOn (Function.uncurry k) (sphere c₁ r₁ ×ˢ sphere c₂ r₂) := by
    refine ((hφ.comp continuousOn_fst
      fun p (hp : p ∈ sphere c₁ r₁ ×ˢ sphere c₂ r₂) => hp.1).mul
      (hψ.comp continuousOn_snd fun p (hp : p ∈ sphere c₁ r₁ ×ˢ sphere c₂ r₂) => hp.2)).mul ?_
    exact (continuousOn_snd.sub continuousOn_fst).inv₀
      fun p (hp : p ∈ sphere c₁ r₁ ×ˢ sphere c₂ r₂) =>
        sub_ne_zero.mpr (hdisj p.1 hp.1 p.2 hp.2).symm
  have hK2 : ContinuousOn (Function.uncurry fun z w => k z w • R w)
      (sphere c₁ r₁ ×ˢ sphere c₂ r₂) :=
    hkc.smul (hR2.comp continuousOn_snd fun p (hp : p ∈ sphere c₁ r₁ ×ˢ sphere c₂ r₂) => hp.2)
  have hiA := cInt_integrable h1 hR1 hφ
  have hiB := cInt_integrable h2 hR2 hψ
  -- the product as a double integral
  have s1 : cInt R φ c₁ r₁ * cInt R ψ c₂ r₂ =
      ∮ z in C(c₁, r₁), ∮ w in C(c₂, r₂), (φ z • R z) * (ψ w • R w) := by
    have e1 := clm_circleIntegral
      ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (cInt R ψ c₂ r₂)) hiA
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at e1
    unfold cInt at e1 ⊢
    rw [← e1]
    congr 1; funext z
    have e2 := clm_circleIntegral (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (φ z • R z)) hiB
    simp only [ContinuousLinearMap.mul_apply'] at e2
    exact e2.symm
  -- the inner integral, by the resolvent identity
  have s2 : ∀ z ∈ sphere c₁ r₁, (∮ w in C(c₂, r₂), (φ z • R z) * (ψ w • R w)) =
      (φ z * Ψ z) • R z - ∮ w in C(c₂, r₂), k z w • R w := by
    intro z hz
    have hkz : ContinuousOn (fun w => k z w) (sphere c₂ r₂) :=
      (continuousOn_const.mul hψ).mul ((continuousOn_id.sub continuousOn_const).inv₀
        fun w hw => sub_ne_zero.mpr (hdisj z hz w hw).symm)
    have hpt : ∀ w ∈ sphere c₂ r₂, (φ z • R z) * (ψ w • R w) = k z w • R z - k z w • R w := by
      intro w hw
      have hzw : w - z ≠ 0 := sub_ne_zero.mpr (hdisj z hz w hw).symm
      have hkk : k z w * (w - z) = φ z * ψ w := by simp only [hk]; field_simp
      rw [← smul_sub, H.identity (hS1 hz) (hS2 hw), smul_smul, hkk, smul_mul_assoc,
        mul_smul_comm, smul_smul]
    have i1 : CircleIntegrable (fun w => k z w • R z) c₂ r₂ :=
      (hkz.smul continuousOn_const).circleIntegrable h2
    have i2 : CircleIntegrable (fun w => k z w • R w) c₂ r₂ := (hkz.smul hR2).circleIntegrable h2
    have hkint : (∮ w in C(c₂, r₂), k z w) = φ z * Ψ z := by
      rw [← hΨ z hz, ← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr h2 fun w _ => ?_
      simp only [hk]; ring
    rw [circleIntegral.integral_congr h2 hpt, circleIntegral.integral_sub i1 i2,
      circleIntegral.integral_smul_const, hkint]
  -- the outer integral
  have s3 : (∮ z in C(c₁, r₁), ∮ w in C(c₂, r₂), (φ z • R z) * (ψ w • R w)) =
      cInt R (fun z => φ z * Ψ z) c₁ r₁ - ∮ z in C(c₁, r₁), ∮ w in C(c₂, r₂), k z w • R w := by
    have i1 : CircleIntegrable (fun z => (φ z * Ψ z) • R z) c₁ r₁ :=
      cInt_integrable (φ := fun z => φ z * Ψ z) h1 hR1 (hφ.mul hΨc)
    have i2 : CircleIntegrable (fun z => ∮ w in C(c₂, r₂), k z w • R w) c₁ r₁ :=
      circleIntegrable_circleIntegral h1 h2 hK2
    rw [circleIntegral.integral_congr h1 s2, circleIntegral.integral_sub i1 i2]
    unfold cInt
    rfl
  -- Fubini and the Cauchy integrals `Φ`
  have s4 : (∮ z in C(c₁, r₁), ∮ w in C(c₂, r₂), k z w • R w) =
      cInt R (fun w => ψ w * Φ w) c₂ r₂ := by
    rw [circleIntegral_swap h1 h2 hK2]
    unfold cInt
    refine circleIntegral.integral_congr h2 fun w hw => ?_
    beta_reduce
    have hkint : (∮ z in C(c₁, r₁), k z w) = ψ w * Φ w := by
      rw [← hΦ w hw, ← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr h1 fun z _ => ?_
      simp only [hk]; ring
    rw [circleIntegral.integral_smul_const, hkint]
  rw [s1, s3, s4]

lemma cInt_const (k : ℂ) (c : ℂ) (r : ℝ) :
    cInt R (fun _ => k) c r = k • cInt R (fun _ => 1) c r := by
  unfold cInt
  rw [← circleIntegral.integral_smul]
  congr 1; funext z
  rw [smul_smul, mul_one]

/-- **Annulus invariance**: if `R` and `φ` are holomorphic on an open set containing the closed
annulus `r₁ ≤ |z - c| ≤ r₂`, the contour integrals over the two boundary circles agree. -/
theorem cInt_annulus {c : ℂ} {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h12 : r₁ ≤ r₂) {V : Set ℂ}
    (hV : IsOpen V) (hA : closedBall c r₂ \ ball c r₁ ⊆ V) (hR : DifferentiableOn ℂ R V)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ V) : cInt R φ c r₂ = cInt R φ c r₁ := by
  unfold cInt
  have hd : DifferentiableOn ℂ (fun z => φ z • R z) V := hφ.smul hR
  refine circleIntegral_eq_of_differentiable_on_annulus_off_countable h1 h12 countable_empty
    (hd.continuousOn.mono hA) fun z hz => hd.differentiableAt (hV.mem_nhds (hA ?_))
  exact ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩

end Resolvent

/-- A circle in an open set has a closed annulus outside it in the open set. -/
lemma exists_annulus {V : Set ℂ} (hV : IsOpen V) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hS : sphere c r ⊆ V) : ∃ r' > r, closedBall c r' \ ball c r ⊆ V := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_sphere c r).exists_thickening_subset_open hV hS
  refine ⟨r + δ / 2, by linarith, fun z hz => hsub ?_⟩
  rw [mem_diff, mem_closedBall, mem_ball, not_lt] at hz
  have hd0 : 0 < dist z c := lt_of_lt_of_le hr hz.2
  rw [Metric.mem_thickening_iff]
  refine ⟨c + ((r / dist z c : ℝ) : ℂ) * (z - c), ?_, ?_⟩
  · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), ← dist_eq_norm,
      div_mul_cancel₀ _ hd0.ne']
  · rw [dist_eq_norm]
    have e : z - (c + ((r / dist z c : ℝ) : ℂ) * (z - c)) =
        ((1 - r / dist z c : ℝ) : ℂ) * (z - c) := by push_cast; ring
    have hle : r / dist z c ≤ 1 := by rw [div_le_one hd0]; exact hz.2
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      ← dist_eq_norm, sub_mul, one_mul, div_mul_cancel₀ _ hd0.ne']
    linarith [hz.1]

lemma two_pi_I_ne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]

/-! ### Riesz projections -/

section Riesz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}

/-- **The Riesz projection** `Π = (2πi)⁻¹∮_{C(c,r)} R(z)dz`. -/
noncomputable def rieszP (R : ℂ → E →L[ℂ] E) (c : ℂ) (r : ℝ) : E →L[ℂ] E :=
  (2 * π * I : ℂ)⁻¹ • cInt R (fun _ => 1) c r

/-- **The reduced inverse** `𝒯 = -(2πi)⁻¹∮_{C(0,r)} z⁻¹R(z)dz` (equation
`ampv4:reducedinverse`). -/
noncomputable def redInv (R : ℂ → E →L[ℂ] E) (r : ℝ) : E →L[ℂ] E :=
  -((2 * π * I : ℂ)⁻¹ • cInt R (fun z => z⁻¹) 0 r)

/-- `Π₁Π₂ = Π₁` when the first circle lies inside the second. -/
theorem rieszP_mul_of_inside (H : IsResolventOn T U R) {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁)
    (h2 : 0 ≤ r₂) (hS1 : sphere c₁ r₁ ⊆ U) (hS2 : sphere c₂ r₂ ⊆ U)
    (hR1 : ContinuousOn R (sphere c₁ r₁)) (hR2 : ContinuousOn R (sphere c₂ r₂))
    (hin : closedBall c₁ r₁ ⊆ ball c₂ r₂) :
    rieszP R c₁ r₁ * rieszP R c₂ r₂ = rieszP R c₁ r₁ := by
  have hdisj : ∀ z ∈ sphere c₁ r₁, ∀ w ∈ sphere c₂ r₂, z ≠ w := by
    rintro z hz w hw rfl
    have := hin (sphere_subset_closedBall hz)
    rw [mem_ball] at this; rw [mem_sphere] at hw; linarith
  have hout : ∀ w ∈ sphere c₂ r₂, r₁ < dist w c₁ := by
    intro w hw
    refine not_le.mp fun h => ?_
    have := hin (mem_closedBall.mpr h)
    rw [mem_ball] at this; rw [mem_sphere] at hw; linarith
  have key := cInt_mul H h1 h2 hS1 hS2 hdisj hR1 hR2 (φ := fun _ => 1) (ψ := fun _ => 1)
    continuousOn_const continuousOn_const (Ψ := fun _ => 2 * π * I) (Φ := fun _ => 0)
    (fun z hz => by
      simp only [one_mul]
      exact circleIntegral_sub_inv_in (mem_ball.mp (hin (sphere_subset_closedBall hz))))
    (fun w hw => by simp only [one_mul]; exact circleIntegral_inv_sub_out h1 (hout w hw))
    continuousOn_const
  simp only [one_mul] at key
  unfold rieszP
  rw [smul_mul_assoc, mul_smul_comm, key, cInt_const (2 * π * I), cInt_zero, sub_zero,
    smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ two_pi_I_ne, mul_one]

/-- `Π₁Π₂ = Π₂` when the second circle lies inside the first. -/
theorem rieszP_mul_of_outside (H : IsResolventOn T U R) {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁)
    (h2 : 0 ≤ r₂) (hS1 : sphere c₁ r₁ ⊆ U) (hS2 : sphere c₂ r₂ ⊆ U)
    (hR1 : ContinuousOn R (sphere c₁ r₁)) (hR2 : ContinuousOn R (sphere c₂ r₂))
    (hin : closedBall c₂ r₂ ⊆ ball c₁ r₁) :
    rieszP R c₁ r₁ * rieszP R c₂ r₂ = rieszP R c₂ r₂ := by
  have hdisj : ∀ z ∈ sphere c₁ r₁, ∀ w ∈ sphere c₂ r₂, z ≠ w := by
    rintro z hz w hw rfl
    have := hin (sphere_subset_closedBall hw)
    rw [mem_ball] at this; rw [mem_sphere] at hz; linarith
  have hout : ∀ z ∈ sphere c₁ r₁, r₂ < dist z c₂ := by
    intro z hz
    refine not_le.mp fun h => ?_
    have := hin (mem_closedBall.mpr h)
    rw [mem_ball] at this; rw [mem_sphere] at hz; linarith
  have key := cInt_mul H h1 h2 hS1 hS2 hdisj hR1 hR2 (φ := fun _ => 1) (ψ := fun _ => 1)
    continuousOn_const continuousOn_const (Ψ := fun _ => 0) (Φ := fun _ => -(2 * π * I))
    (fun z hz => by simp only [one_mul]; exact circleIntegral_sub_inv_out h2 (hout z hz))
    (fun w hw => by
      simp only [one_mul]
      exact circleIntegral_inv_sub_in (mem_ball.mp (hin (sphere_subset_closedBall hw))))
    continuousOn_const
  simp only [one_mul] at key
  unfold rieszP
  rw [smul_mul_assoc, mul_smul_comm, key, cInt_const (-(2 * π * I)), cInt_zero, zero_sub,
    neg_smul, neg_neg, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ two_pi_I_ne, mul_one]

/-- `Π₁Π₂ = 0` for circles each outside the other's closed disc. -/
theorem rieszP_mul_of_disjoint (H : IsResolventOn T U R) {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁)
    (h2 : 0 ≤ r₂) (hS1 : sphere c₁ r₁ ⊆ U) (hS2 : sphere c₂ r₂ ⊆ U)
    (hR1 : ContinuousOn R (sphere c₁ r₁)) (hR2 : ContinuousOn R (sphere c₂ r₂))
    (hsep : r₁ + r₂ < dist c₁ c₂) :
    rieszP R c₁ r₁ * rieszP R c₂ r₂ = 0 := by
  have hout2 : ∀ z ∈ sphere c₁ r₁, r₂ < dist z c₂ := by
    intro z hz
    rw [mem_sphere] at hz
    have := dist_triangle c₁ z c₂
    rw [dist_comm] at hz; linarith
  have hout1 : ∀ w ∈ sphere c₂ r₂, r₁ < dist w c₁ := by
    intro w hw
    rw [mem_sphere] at hw
    have := dist_triangle c₂ w c₁
    rw [dist_comm] at hw; rw [dist_comm c₂ c₁] at this; linarith
  have hdisj : ∀ z ∈ sphere c₁ r₁, ∀ w ∈ sphere c₂ r₂, z ≠ w := by
    rintro z hz w hw rfl
    have := hout2 z hz; rw [mem_sphere] at hw; linarith
  have key := cInt_mul H h1 h2 hS1 hS2 hdisj hR1 hR2 (φ := fun _ => 1) (ψ := fun _ => 1)
    continuousOn_const continuousOn_const (Ψ := fun _ => 0) (Φ := fun _ => 0)
    (fun z hz => by simp only [one_mul]; exact circleIntegral_sub_inv_out h2 (hout2 z hz))
    (fun w hw => by simp only [one_mul]; exact circleIntegral_inv_sub_out h1 (hout1 w hw))
    continuousOn_const
  simp only [mul_zero] at key
  unfold rieszP
  rw [smul_mul_assoc, mul_smul_comm, key, cInt_zero, cInt_zero, sub_zero, smul_zero, smul_zero]

/-- **The Riesz projection is idempotent.** -/
theorem rieszP_idem (H : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hS : sphere c r ⊆ U) :
    rieszP R c r * rieszP R c r = rieszP R c r := by
  obtain ⟨r', hr', hA⟩ := exists_annulus hU hr hS
  have heq : rieszP R c r' = rieszP R c r := by
    unfold rieszP
    rw [cInt_annulus hr hr'.le hU hA hRd (differentiableOn_const _)]
  have hS' : sphere c r' ⊆ U := fun z hz => hA ⟨sphere_subset_closedBall hz, by
    rw [mem_ball, not_lt]; rw [mem_sphere] at hz; linarith⟩
  calc rieszP R c r * rieszP R c r = rieszP R c r * rieszP R c r' := by rw [heq]
    _ = rieszP R c r := rieszP_mul_of_inside H hr.le (by linarith) hS hS'
        (hRd.continuousOn.mono hS) (hRd.continuousOn.mono hS') (closedBall_subset_ball hr')

/-- The Riesz projection maps into `D`, where `TΠ = (2πi)⁻¹∮zR(z)dz`. -/
theorem rieszP_mem_T (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r)) (g : E) :
    ∃ h : rieszP R c r g ∈ D,
      T ⟨rieszP R c r g, h⟩ = (2 * π * I : ℂ)⁻¹ • cInt R (fun z => z) c r g := by
  obtain ⟨hD, hT⟩ := cInt_mem_T H hr (hS (circleMap_mem_sphere c hr 0)) hS hRc
    (φ := fun _ => 1) continuousOn_const g
  simp only [one_mul, circleIntegral_one, zero_smul, sub_zero] at hT
  have hD' : rieszP R c r g ∈ D := by
    unfold rieszP; rw [ContinuousLinearMap.smul_apply]; exact D.smul_mem _ hD
  refine ⟨hD', ?_⟩
  have e : (⟨rieszP R c r g, hD'⟩ : D) = (2 * π * I : ℂ)⁻¹ • ⟨cInt R (fun _ => 1) c r g, hD⟩ := by
    ext; simp [rieszP]
  rw [e, map_smul, hT]

/-- **The Riesz projection commutes with `T`** on `D`. -/
theorem rieszP_T_comm (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r)) (u : D) :
    ∃ h : rieszP R c r u ∈ D, T ⟨rieszP R c r u, h⟩ = rieszP R c r (T u) := by
  obtain ⟨hD, hT⟩ := rieszP_mem_T H hr hS hRc (u : E)
  refine ⟨hD, ?_⟩
  rw [hT]
  have h2 := cInt_T_apply H hr hS hRc (φ := fun _ => 1) continuousOn_const u
  simp only [one_mul, circleIntegral_one, zero_smul, sub_zero] at h2
  unfold rieszP
  rw [ContinuousLinearMap.smul_apply, h2]

/-- **Contour integrals and Riesz projections commute with the resolvents.** -/
theorem rieszP_comm (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r)) {w : ℂ} (hw : w ∈ U) :
    rieszP R c r * R w = R w * rieszP R c r := by
  unfold rieszP
  rw [smul_mul_assoc, mul_smul_comm, cInt_comm H hr hS hRc continuousOn_const hw]

/-- **An eigenvector with eigenvalue inside the circle is fixed by `Π`.** -/
theorem rieszP_eigen_in (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r)) (u : D) {lam : ℂ}
    (hu : T u = lam • (u : E)) (hlam : dist lam c < r) : rieszP R c r u = u := by
  have hpt : ∀ z ∈ sphere c r, (fun _ => (1 : ℂ)) z • R z u = (z - lam)⁻¹ • (u : E) := by
    intro z hz
    have hne : z - lam ≠ 0 := by
      rw [sub_ne_zero]; rintro rfl; rw [mem_sphere] at hz; linarith
    have := H.apply_eigen (hS hz) u hu
    rw [one_smul, ← this, smul_smul, inv_mul_cancel₀ hne, one_smul, this]
  unfold rieszP
  rw [ContinuousLinearMap.smul_apply, cInt_apply (cInt_integrable hr hRc continuousOn_const),
    circleIntegral.integral_congr hr hpt, circleIntegral.integral_smul_const,
    circleIntegral_sub_inv_in hlam, smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul]

/-- **An eigenvector with eigenvalue outside the closed disc is killed by `Π`.** -/
theorem rieszP_eigen_out (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r)) (u : D) {lam : ℂ}
    (hu : T u = lam • (u : E)) (hlam : r < dist lam c) : rieszP R c r u = 0 := by
  have hpt : ∀ z ∈ sphere c r, (fun _ => (1 : ℂ)) z • R z u = (z - lam)⁻¹ • (u : E) := by
    intro z hz
    have hne : z - lam ≠ 0 := by
      rw [sub_ne_zero]; rintro rfl; rw [mem_sphere] at hz; linarith
    have := H.apply_eigen (hS hz) u hu
    rw [one_smul, ← this, smul_smul, inv_mul_cancel₀ hne, one_smul, this]
  unfold rieszP
  rw [ContinuousLinearMap.smul_apply, cInt_apply (cInt_integrable hr hRc continuousOn_const),
    circleIntegral.integral_congr hr hpt, circleIntegral.integral_smul_const,
    circleIntegral_sub_inv_out hr hlam, zero_smul, smul_zero]

/-- **No spectrum in the closed disc**: `Π = 0`. -/
theorem rieszP_eq_zero {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {V : Set ℂ} (hV : IsOpen V)
    (hB : closedBall c r ⊆ V) (hRd : DifferentiableOn ℂ R V) : rieszP R c r = 0 := by
  unfold rieszP cInt
  simp only [one_smul]
  rw [circleIntegral_eq_zero_of_differentiable_on_off_countable hr countable_empty
    (hRd.continuousOn.mono hB) fun z hz => hRd.differentiableAt (hV.mem_nhds (hB
      (ball_subset_closedBall hz.1))), smul_zero]

/-- **A compact idempotent has finite-dimensional range.** -/
theorem finiteDimensional_range_of_compact_idem {P : E →L[ℂ] E} (hP : IsCompactOperator P)
    (hPP : P * P = P) : FiniteDimensional ℂ (LinearMap.range (P : E →ₗ[ℂ] E)) := by
  set V := LinearMap.range (P : E →ₗ[ℂ] E) with hVdef
  have hfix : ∀ v ∈ V, P v = v := by
    rintro v ⟨y, rfl⟩
    show P (P y) = P y
    rw [← ContinuousLinearMap.mul_apply, hPP]
  have hV : ∀ v ∈ V, (P : E →ₗ[ℂ] E) v ∈ V := fun v _ => ⟨v, rfl⟩
  have hclosed : IsClosed (V : Set E) := by
    have : (V : Set E) = {x | P x = x} := by
      ext x
      exact ⟨fun hx => hfix x hx, fun hx => ⟨x, hx⟩⟩
    rw [this]
    exact isClosed_eq P.continuous continuous_id
  have hc := (hP : IsCompactOperator ((P : E →ₗ[ℂ] E) : E → E)).restrict hV hclosed
  have hid : (((P : E →ₗ[ℂ] E).restrict hV : V →ₗ[ℂ] V) : V → V) = id := by
    funext v; apply Subtype.ext; exact hfix v v.2
  rw [hid] at hc
  exact FiniteDimensional.of_isCompactOperator_id hc

/-- **With a compact resolvent the Riesz projection is compact**, hence of finite rank. -/
theorem rieszP_compact (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r)) {z₀ : ℂ} (h0 : z₀ ∈ U)
    (hc : IsCompactOperator (R z₀)) : IsCompactOperator (rieszP R c r) := by
  have hf := cInt_factor H hr h0 hS hRc (φ := fun _ => 1) continuousOn_const
  set M := (∮ z in C(c, r), (fun _ => (1 : ℂ)) z) • (1 : E →L[ℂ] E) +
    cInt R (fun z => (fun _ => (1 : ℂ)) z * (z₀ - z)) c r with hM
  have h1 : IsCompactOperator (⇑(R z₀) ∘ ⇑M) := hc.comp_clm M
  have h2 : IsCompactOperator ((2 * π * I : ℂ)⁻¹ • (⇑(R z₀) ∘ ⇑M)) := h1.smul _
  have e : ⇑(rieszP R c r) = (2 * π * I : ℂ)⁻¹ • (⇑(R z₀) ∘ ⇑M) := by
    funext x
    simp only [rieszP, hf, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply,
      Pi.smul_apply, Function.comp_apply]
  rw [e]; exact h2

/-! ### The reduced inverse -/

lemma ne_zero_of_mem_sphere_zero {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) r) :
    z ≠ 0 := by
  rintro rfl; rw [mem_sphere, dist_self] at hz; linarith

lemma inv_continuousOn_sphere {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun z : ℂ => z⁻¹) (sphere 0 r) :=
  continuousOn_id.inv₀ fun z hz => ne_zero_of_mem_sphere_zero hr hz

lemma circleIntegral_inv_center {r : ℝ} (hr : 0 < r) : (∮ z in C(0, r), z⁻¹) = 2 * π * I := by
  have := circleIntegral.integral_sub_center_inv (0 : ℂ) hr.ne'
  simpa using this

/-- `∮_{|w|=r} w⁻¹(w - z)⁻¹dw = 0` for `0 < |z| < r` (partial fractions). -/
lemma circleIntegral_inv_mul_inv_sub {r : ℝ} {z : ℂ} (hz0 : z ≠ 0) (hz : dist z 0 < r) :
    (∮ w in C(0, r), w⁻¹ * (w - z)⁻¹) = 0 := by
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hz
  have hne : ∀ w ∈ sphere (0 : ℂ) r, w - z ≠ 0 := by
    intro w hw h
    rw [sub_eq_zero] at h; subst h
    rw [mem_sphere] at hw; linarith
  have e : ∀ w ∈ sphere (0 : ℂ) r, w⁻¹ * (w - z)⁻¹ = z⁻¹ * (w - z)⁻¹ - z⁻¹ * (w - 0)⁻¹ := by
    intro w hw
    have hw0 := ne_zero_of_mem_sphere_zero hr hw
    have hwz := hne w hw
    rw [sub_zero]
    field_simp
    ring
  have i1 : CircleIntegrable (fun w => z⁻¹ * (w - z)⁻¹) 0 r :=
    (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ hne)).circleIntegrable
      hr.le
  have hne0 : ∀ w ∈ sphere (0 : ℂ) r, w - 0 ≠ 0 := fun w hw => by
    rw [sub_zero]; exact ne_zero_of_mem_sphere_zero hr hw
  have i2 : CircleIntegrable (fun w => z⁻¹ * (w - 0)⁻¹) 0 r :=
    (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ hne0)).circleIntegrable
      hr.le
  have h0 : dist (0 : ℂ) 0 < r := by rw [dist_self]; exact hr
  rw [circleIntegral.integral_congr hr.le e, circleIntegral.integral_sub i1 i2,
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
    circleIntegral_sub_inv_in hz, circleIntegral_sub_inv_in h0, sub_self]

lemma cInt_mul_const (k : ℂ) (φ : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    cInt R (fun z => φ z * k) c r = k • cInt R φ c r := by
  unfold cInt
  rw [← circleIntegral.integral_smul]
  congr 1; funext z
  rw [smul_smul, mul_comm]

/-- **`T𝒯 = I - Π`**: the reduced inverse maps into `D` and `T𝒯g = g - Πg`. -/
theorem redInv_T (H : IsResolventOn T U R) {r : ℝ} (hr : 0 < r) (hS : sphere 0 r ⊆ U)
    (hRc : ContinuousOn R (sphere 0 r)) (g : E) :
    ∃ h : redInv R r g ∈ D, T ⟨redInv R r g, h⟩ = g - rieszP R 0 r g := by
  obtain ⟨hD, hT⟩ := cInt_mem_T H hr.le (hS (circleMap_mem_sphere 0 hr.le 0)) hS hRc
    (inv_continuousOn_sphere hr) g
  have e1 : cInt R (fun z => z⁻¹ * z) 0 r = cInt R (fun _ => 1) 0 r :=
    cInt_congr hr.le fun z hz => inv_mul_cancel₀ (ne_zero_of_mem_sphere_zero hr hz)
  rw [e1, circleIntegral_inv_center hr] at hT
  have hD' : redInv R r g ∈ D := by
    unfold redInv
    rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply]
    exact D.neg_mem (D.smul_mem _ hD)
  refine ⟨hD', ?_⟩
  have e : (⟨redInv R r g, hD'⟩ : D) =
      -((2 * π * I : ℂ)⁻¹ • (⟨cInt R (fun z => z⁻¹) 0 r g, hD⟩ : D)) := by
    ext; simp [redInv]
  rw [e, map_neg, map_smul, hT]
  unfold rieszP
  rw [ContinuousLinearMap.smul_apply, smul_sub, smul_smul, inv_mul_cancel₀ two_pi_I_ne,
    one_smul]
  abel

/-- **`𝒯T = I - Π`** on `D`. -/
theorem redInv_T_apply (H : IsResolventOn T U R) {r : ℝ} (hr : 0 < r) (hS : sphere 0 r ⊆ U)
    (hRc : ContinuousOn R (sphere 0 r)) (u : D) :
    redInv R r (T u) = u - rieszP R 0 r u := by
  have h2 := cInt_T_apply H hr.le hS hRc (inv_continuousOn_sphere hr) u
  have e1 : cInt R (fun z => z⁻¹ * z) 0 r = cInt R (fun _ => 1) 0 r :=
    cInt_congr hr.le fun z hz => inv_mul_cancel₀ (ne_zero_of_mem_sphere_zero hr hz)
  rw [e1, circleIntegral_inv_center hr] at h2
  unfold redInv rieszP
  rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, h2,
    ContinuousLinearMap.smul_apply, smul_sub, smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul]
  abel

/-- The data of a circle about `0` with a thickened annulus in `U`. -/
lemma annulus_data (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U) {r : ℝ} (hr : 0 < r)
    (hS : sphere 0 r ⊆ U) :
    ∃ r' > r, sphere (0 : ℂ) r' ⊆ U ∧ rieszP R 0 r' = rieszP R 0 r ∧
      cInt R (fun z => z⁻¹) 0 r' = cInt R (fun z => z⁻¹) 0 r := by
  obtain ⟨r', hr', hA⟩ := exists_annulus hU hr hS
  refine ⟨r', hr', fun z hz => hA ⟨sphere_subset_closedBall hz, by
    rw [mem_ball, not_lt]; rw [mem_sphere] at hz; linarith⟩, ?_, ?_⟩
  · unfold rieszP
    rw [cInt_annulus hr hr'.le hU hA hRd (differentiableOn_const _)]
  · have hV : IsOpen (U ∩ {0}ᶜ) := hU.inter isOpen_compl_singleton
    have hA' : closedBall (0 : ℂ) r' \ ball 0 r ⊆ U ∩ {0}ᶜ := fun z hz => ⟨hA hz, by
      rw [mem_compl_singleton_iff]; rintro rfl; exact hz.2 (mem_ball_self hr)⟩
    exact cInt_annulus hr hr'.le hV hA' (hRd.mono inter_subset_left)
      fun z hz => (differentiableAt_inv (mem_compl_singleton_iff.mp hz.2)).differentiableWithinAt

/-- **`𝒯Π = 0`.** -/
theorem redInv_mul_rieszP (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) {r : ℝ} (hr : 0 < r) (hS : sphere 0 r ⊆ U) :
    redInv R r * rieszP R 0 r = 0 := by
  obtain ⟨r', hr', hS', hP, hT'⟩ := annulus_data hU hRd hr hS
  have hRc := hRd.continuousOn.mono hS
  have hRc' := hRd.continuousOn.mono hS'
  have hdisj : ∀ z ∈ sphere (0 : ℂ) r, ∀ w ∈ sphere (0 : ℂ) r', z ≠ w := by
    rintro z hz w hw rfl
    rw [mem_sphere] at hz hw; linarith
  have hΦ : ∀ w ∈ sphere (0 : ℂ) r', (∮ z in C(0, r), z⁻¹ * (w - z)⁻¹) = 2 * π * I * w⁻¹ := by
    intro w hw
    rw [mem_sphere] at hw
    have hwout : ∀ z ∈ closedBall (0 : ℂ) r, w - z ≠ 0 := by
      intro z hz h
      rw [sub_eq_zero] at h; subst h
      rw [mem_closedBall] at hz; linarith
    have := circleIntegral_sub_inv_smul_of_differentiable_on_off_countable (c := 0) (w := 0)
      (R := r) (f := fun z => (w - z)⁻¹) countable_empty (mem_ball_self hr)
      ((continuousOn_const.sub continuousOn_id).inv₀ hwout)
      fun z hz => ((differentiableAt_const _).sub differentiableAt_id).inv
        (hwout z (ball_subset_closedBall hz.1))
    simp only [sub_zero, smul_eq_mul] at this
    exact this
  have key := cInt_mul H hr.le (by linarith) hS hS' hdisj hRc hRc'
    (φ := fun z => z⁻¹) (ψ := fun _ => 1) (inv_continuousOn_sphere hr) continuousOn_const
    (Ψ := fun _ => 2 * π * I) (Φ := fun w => 2 * π * I * w⁻¹)
    (fun z hz => by
      simp only [one_mul]
      refine circleIntegral_sub_inv_in ?_
      rw [mem_sphere] at hz; linarith)
    hΦ continuousOn_const
  have e2 : cInt R (fun w => (1 : ℂ) * (2 * π * I * w⁻¹)) 0 r' =
      (2 * π * I) • cInt R (fun z => z⁻¹) 0 r' := by
    rw [← cInt_smul]; congr 1; funext w; ring
  rw [cInt_mul_const, e2, hT', sub_self] at key
  rw [← hP]
  unfold redInv rieszP
  rw [neg_mul, smul_mul_assoc, mul_smul_comm, key, smul_zero, smul_zero, neg_zero]

/-- **`Π𝒯 = 0`.** -/
theorem rieszP_mul_redInv (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) {r : ℝ} (hr : 0 < r) (hS : sphere 0 r ⊆ U) :
    rieszP R 0 r * redInv R r = 0 := by
  obtain ⟨r', hr', hS', hP, hT'⟩ := annulus_data hU hRd hr hS
  have hRc := hRd.continuousOn.mono hS
  have hRc' := hRd.continuousOn.mono hS'
  have hdisj : ∀ z ∈ sphere (0 : ℂ) r, ∀ w ∈ sphere (0 : ℂ) r', z ≠ w := by
    rintro z hz w hw rfl
    rw [mem_sphere] at hz hw; linarith
  have key := cInt_mul H hr.le (by linarith) hS hS' hdisj hRc hRc'
    (φ := fun _ => 1) (ψ := fun w => w⁻¹) continuousOn_const
    (inv_continuousOn_sphere (by linarith)) (Ψ := fun _ => 0) (Φ := fun _ => 0)
    (fun z hz => by
      refine circleIntegral_inv_mul_inv_sub (ne_zero_of_mem_sphere_zero hr hz) ?_
      rw [mem_sphere] at hz; linarith)
    (fun w hw => by
      simp only [one_mul]
      refine circleIntegral_inv_sub_out hr.le ?_
      rw [mem_sphere] at hw; linarith)
    continuousOn_const
  simp only [mul_zero] at key
  rw [cInt_zero, cInt_zero, sub_zero] at key
  have hTr : redInv R r = redInv R r' := by unfold redInv; rw [hT']
  rw [hTr]
  unfold redInv rieszP
  rw [mul_neg, smul_mul_assoc, mul_smul_comm, key, smul_zero, smul_zero, neg_zero]

end Riesz

/-! ### The resolvent through a compact right inverse -/

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E}

/-- The non-eigenvalues of `T`. -/
def nonEig (T : D →ₗ[ℂ] E) : Set ℂ := {z | ∀ u : D, T u = z • (u : E) → (u : E) = 0}

/-- The resolvent family `R(z) = R₀(1 + (z - s)R₀)⁻¹`. -/
noncomputable def resFam (R₀ : E →L[ℂ] E) (s : ℂ) (z : ℂ) : E →L[ℂ] E :=
  R₀ * Ring.inverse (1 + (z - s) • R₀)

/-- **Through a compact right inverse `R₀` of `s - T`, `R(z) = R₀(1 + (z - s)R₀)⁻¹` is the
resolvent of `T` on the non-eigenvalues**, which form an open set on which `R` is holomorphic
and compact-valued. -/
theorem resFam_spec (T : D →ₗ[ℂ] E) (R₀ : E →L[ℂ] E) (hc : IsCompactOperator R₀) (s : ℂ)
    (hm : ∀ g, R₀ g ∈ D) (hi : ∀ g, s • R₀ g - T ⟨R₀ g, hm g⟩ = g) :
    IsResolventOn T (nonEig T) (resFam R₀ s) ∧ DifferentiableOn ℂ (resFam R₀ s) (nonEig T) ∧
      IsOpen (nonEig T) ∧ ∀ z, IsCompactOperator (resFam R₀ s z) := by
  have hunit : ∀ z ∈ nonEig T, IsUnit (1 + (z - s) • R₀) := fun z hz =>
    isUnit_of_not_eigen (fun u => T u) R₀ hc s hm hi z hz
  have hmem : ∀ z ∈ nonEig T, ∀ g, resFam R₀ s z g ∈ D := fun z _ g => hm _
  have hright : ∀ z (hz : z ∈ nonEig T) g,
      z • resFam R₀ s z g - T ⟨resFam R₀ s z g, hmem z hz g⟩ = g := fun z hz g =>
    solve_of_unit (fun u => T u) R₀ s hm hi z (hunit z hz) g
  have H : IsResolventOn T (nonEig T) (resFam R₀ s) := by
    refine ⟨hmem, hright, fun z hz u => ?_⟩
    set y := resFam R₀ s z (z • (u : E) - T u) with hy
    have hyD : y ∈ D := hmem z hz _
    have h1 := hright z hz (z • (u : E) - T u)
    have h2 : T (⟨y, hyD⟩ - u) = z • ((⟨y, hyD⟩ - u : D) : E) := by
      rw [map_sub, Submodule.coe_sub, smul_sub]
      linear_combination (norm := module) (-1 : ℂ) • h1
    have h3 := hz _ h2
    rw [Submodule.coe_sub, sub_eq_zero] at h3
    exact h3
  refine ⟨H, fun z hz => (differentiableAt_res R₀ s z (hunit z hz)).differentiableWithinAt, ?_,
    fun z => ?_⟩
  · rw [Metric.isOpen_iff]
    intro z hz
    set Rz := resFam R₀ s z with hRz
    refine ⟨1 / (‖Rz‖ + 1), by positivity, fun z' hz' u hu => ?_⟩
    have hl := H.apply_eigen hz u hu
    have hlt : ‖z - z'‖ * ‖Rz‖ < 1 := by
      have h1 : ‖z - z'‖ < 1 / (‖Rz‖ + 1) := by
        rw [← dist_eq_norm, dist_comm]; exact hz'
      calc ‖z - z'‖ * ‖Rz‖ ≤ 1 / (‖Rz‖ + 1) * ‖Rz‖ :=
            mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)
        _ < 1 := by
            rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
    have hn : ‖(u : E)‖ ≤ ‖z - z'‖ * ‖Rz‖ * ‖(u : E)‖ := by
      calc ‖(u : E)‖ = ‖(z - z') • Rz u‖ := by rw [hl]
        _ ≤ ‖z - z'‖ * (‖Rz‖ * ‖(u : E)‖) := by
            rw [norm_smul]; gcongr; exact Rz.le_opNorm _
        _ = ‖z - z'‖ * ‖Rz‖ * ‖(u : E)‖ := by ring
    by_contra hne
    have hpos : 0 < ‖(u : E)‖ := norm_pos_iff.mpr hne
    nlinarith
  · have : ⇑(resFam R₀ s z) = ⇑R₀ ∘ ⇑(Ring.inverse (1 + (z - s) • R₀)) := rfl
    rw [this]
    exact hc.comp_clm _

end Family

/-! ### Packages -/

section Package

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}

/-- **The Riesz projection of a circle in the resolvent set** (compact resolvent): idempotent, of
finite rank, commuting with the resolvent and with `T`, fixing the eigenvectors inside and killing
those outside. -/
theorem riesz_package (H : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    (hcpt : ∀ z, IsCompactOperator (R z)) {c : ℂ} {r : ℝ} (hr : 0 < r) (hS : sphere c r ⊆ U) :
    rieszP R c r * rieszP R c r = rieszP R c r ∧
      FiniteDimensional ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) ∧
      (∀ w ∈ U, rieszP R c r * R w = R w * rieszP R c r) ∧
      (∀ g, rieszP R c r g ∈ D) ∧
      (∀ u : D, ∃ h : rieszP R c r u ∈ D, T ⟨rieszP R c r u, h⟩ = rieszP R c r (T u)) ∧
      (∀ (u : D) (lam : ℂ), T u = lam • (u : E) → dist lam c < r → rieszP R c r u = u) ∧
      (∀ (u : D) (lam : ℂ), T u = lam • (u : E) → r < dist lam c → rieszP R c r u = 0) := by
  have hRc := hRd.continuousOn.mono hS
  have hidem := rieszP_idem H hU hRd hr hS
  refine ⟨hidem, finiteDimensional_range_of_compact_idem
    (rieszP_compact H hr.le hS hRc (hS (circleMap_mem_sphere c hr.le 0)) (hcpt _)) hidem,
    fun w hw => rieszP_comm H hr.le hS hRc hw, fun g => (rieszP_mem_T H hr.le hS hRc g).1,
    rieszP_T_comm H hr.le hS hRc, fun u lam hu hl => rieszP_eigen_in H hr.le hS hRc u hu hl,
    fun u lam hu hl => rieszP_eigen_out H hr.le hS hRc u hu hl⟩

/-- **The reduced inverse of a circle about `0` in the resolvent set**: `T𝒯 = 𝒯T = I - Π` and
`𝒯Π = Π𝒯 = 0`. -/
theorem redInv_package (H : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    {r : ℝ} (hr : 0 < r) (hS : sphere 0 r ⊆ U) :
    (∀ g, ∃ h : redInv R r g ∈ D, T ⟨redInv R r g, h⟩ = g - rieszP R 0 r g) ∧
      (∀ u : D, redInv R r (T u) = u - rieszP R 0 r u) ∧
      redInv R r * rieszP R 0 r = 0 ∧ rieszP R 0 r * redInv R r = 0 :=
  ⟨redInv_T H hr hS (hRd.continuousOn.mono hS),
    redInv_T_apply H hr hS (hRd.continuousOn.mono hS), redInv_mul_rieszP H hU hRd hr hS,
    rieszP_mul_redInv H hU hRd hr hS⟩

/-- **An invariant finite-rank idempotent contains an eigenvector**: a nonzero idempotent `P`
with finite-dimensional range, mapping into `D` and commuting with `T`, has an eigenvector of `T`
in its range. -/
theorem exists_eigen_of_idem {P : E →L[ℂ] E} (hPP : P * P = P)
    (hfin : FiniteDimensional ℂ (LinearMap.range (P : E →ₗ[ℂ] E))) (hmem : ∀ g, P g ∈ D)
    (hcomm : ∀ u : D, T ⟨P u, hmem u⟩ = P (T u)) (hP0 : P ≠ 0) :
    ∃ (u : D) (lam : ℂ), (u : E) ≠ 0 ∧ P u = u ∧ T u = lam • (u : E) := by
  set V := LinearMap.range (P : E →ₗ[ℂ] E) with hV
  have hfix : ∀ v ∈ V, P v = v := by
    rintro v ⟨y, rfl⟩
    show P (P y) = P y
    rw [← ContinuousLinearMap.mul_apply, hPP]
  have hVD : ∀ v ∈ V, v ∈ D := by rintro v ⟨g, rfl⟩; exact hmem g
  have hTV : ∀ v (hv : v ∈ V), T ⟨v, hVD v hv⟩ ∈ V := by
    intro v hv
    have e : (⟨v, hVD v hv⟩ : D) = ⟨P v, hmem v⟩ := Subtype.ext (hfix v hv).symm
    refine ⟨T ⟨v, hVD v hv⟩, ?_⟩
    show P (T ⟨v, hVD v hv⟩) = T ⟨v, hVD v hv⟩
    rw [← hcomm ⟨v, hVD v hv⟩]
    exact congrArg T e.symm
  let S : Module.End ℂ V :=
    { toFun := fun v => ⟨T ⟨v, hVD v v.2⟩, hTV v v.2⟩
      map_add' := fun v w => by
        apply Subtype.ext
        show T ⟨(v : E) + w, _⟩ = T ⟨v, _⟩ + T ⟨w, _⟩
        rw [← map_add]; rfl
      map_smul' := fun k v => by
        apply Subtype.ext
        show T ⟨k • (v : E), _⟩ = k • T ⟨v, _⟩
        rw [← map_smul]; rfl }
  have hnt : Nontrivial V := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    apply hP0
    ext g
    have : (⟨P g, ⟨g, rfl⟩⟩ : V) = 0 := Subsingleton.elim _ _
    simpa using congrArg Subtype.val this
  have := hfin
  obtain ⟨lam, hlam⟩ : ∃ c : ℂ, S.HasEigenvalue c := by
    simp_rw [Module.End.hasEigenvalue_iff_mem_spectrum]
    exact spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ S
  obtain ⟨w, hw⟩ := hlam.exists_hasEigenvector
  have hSw := hw.apply_eq_smul
  refine ⟨⟨w, hVD w w.2⟩, lam, fun h => hw.2 (Subtype.ext h), hfix w w.2, ?_⟩
  exact congrArg Subtype.val hSw

/-- **Splitting a Riesz projection**: if the closed discs of `C₁`, `C₂` are disjoint and inside
`C`, and every eigenvalue inside `C` lies inside `C₁` or `C₂`, then `Π_C = Π_{C₁} + Π_{C₂}`. -/
theorem rieszP_split (H : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    (hcpt : ∀ z, IsCompactOperator (R z)) {c c₁ c₂ : ℂ} {r r₁ r₂ : ℝ} (hr : 0 < r)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hS : sphere c r ⊆ U) (hS₁ : sphere c₁ r₁ ⊆ U)
    (hS₂ : sphere c₂ r₂ ⊆ U) (hin₁ : closedBall c₁ r₁ ⊆ ball c r)
    (hin₂ : closedBall c₂ r₂ ⊆ ball c r) (hsep : r₁ + r₂ < dist c₁ c₂)
    (hloc : ∀ (u : D) (lam : ℂ), (u : E) ≠ 0 → T u = lam • (u : E) → dist lam c < r →
      dist lam c₁ < r₁ ∨ dist lam c₂ < r₂) :
    rieszP R c r = rieszP R c₁ r₁ + rieszP R c₂ r₂ := by
  have hRc := hRd.continuousOn.mono hS
  have hRc₁ := hRd.continuousOn.mono hS₁
  have hRc₂ := hRd.continuousOn.mono hS₂
  obtain ⟨hid, -, -, hm, hcomm, hin, hout⟩ := riesz_package H hU hRd hcpt hr hS
  obtain ⟨hid₁, -, -, hm₁, hcomm₁, hin₁', hout₁⟩ := riesz_package H hU hRd hcpt hr₁ hS₁
  obtain ⟨hid₂, -, -, hm₂, hcomm₂, hin₂', hout₂⟩ := riesz_package H hU hRd hcpt hr₂ hS₂
  set P := rieszP R c r
  set P₁ := rieszP R c₁ r₁
  set P₂ := rieszP R c₂ r₂
  have a1 : P * P₁ = P₁ := rieszP_mul_of_outside H hr.le hr₁.le hS hS₁ hRc hRc₁ hin₁
  have a2 : P * P₂ = P₂ := rieszP_mul_of_outside H hr.le hr₂.le hS hS₂ hRc hRc₂ hin₂
  have b1 : P₁ * P = P₁ := rieszP_mul_of_inside H hr₁.le hr.le hS₁ hS hRc₁ hRc hin₁
  have b2 : P₂ * P = P₂ := rieszP_mul_of_inside H hr₂.le hr.le hS₂ hS hRc₂ hRc hin₂
  have d12 : P₁ * P₂ = 0 := rieszP_mul_of_disjoint H hr₁.le hr₂.le hS₁ hS₂ hRc₁ hRc₂ hsep
  have d21 : P₂ * P₁ = 0 := rieszP_mul_of_disjoint H hr₂.le hr₁.le hS₂ hS₁ hRc₂ hRc₁
    (by rw [dist_comm]; linarith)
  set Q := P - P₁ - P₂ with hQ
  have hQQ : Q * Q = Q := by
    have : Q * Q = P * P - P * P₁ - P * P₂ - (P₁ * P - P₁ * P₁ - P₁ * P₂) -
        (P₂ * P - P₂ * P₁ - P₂ * P₂) := by rw [hQ]; noncomm_ring
    rw [this, hid, hid₁, hid₂, a1, a2, b1, b2, d12, d21, hQ]
    abel
  have hcQ : IsCompactOperator Q := by
    have h0 := rieszP_compact H hr.le hS hRc (hS (circleMap_mem_sphere c hr.le 0)) (hcpt _)
    have h1 := rieszP_compact H hr₁.le hS₁ hRc₁ (hS₁ (circleMap_mem_sphere c₁ hr₁.le 0)) (hcpt _)
    have h2 := rieszP_compact H hr₂.le hS₂ hRc₂ (hS₂ (circleMap_mem_sphere c₂ hr₂.le 0)) (hcpt _)
    have : ⇑Q = ⇑P - ⇑P₁ - ⇑P₂ := by rw [hQ]; rfl
    rw [this]; exact (h0.sub h1).sub h2
  have hmQ : ∀ g, Q g ∈ D := fun g => by
    rw [hQ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply]
    exact D.sub_mem (D.sub_mem (hm g) (hm₁ g)) (hm₂ g)
  have hcommQ : ∀ u : D, T ⟨Q u, hmQ u⟩ = Q (T u) := by
    intro u
    obtain ⟨h0, e0⟩ := hcomm u
    obtain ⟨h1, e1⟩ := hcomm₁ u
    obtain ⟨h2, e2⟩ := hcomm₂ u
    have e : (⟨Q u, hmQ u⟩ : D) = ⟨P u, h0⟩ - ⟨P₁ u, h1⟩ - ⟨P₂ u, h2⟩ := by
      apply Subtype.ext; simp [hQ]
    rw [e, map_sub, map_sub, e0, e1, e2, hQ]
    simp only [ContinuousLinearMap.sub_apply]
  -- the eigenvalue on a circle in `U` is excluded
  have hnotU : ∀ (u : D) (lam : ℂ), (u : E) ≠ 0 → T u = lam • (u : E) → lam ∉ U := by
    intro u lam hu0 hu hlam
    have := H.apply_eigen hlam u hu
    rw [sub_self, zero_smul] at this
    exact hu0 this.symm
  by_contra hne
  have hQ0 : Q ≠ 0 := fun h => hne (by rw [hQ, sub_sub, sub_eq_zero] at h; exact h)
  obtain ⟨u, lam, hu0, hQu, hTu⟩ := exists_eigen_of_idem hQQ
    (finiteDimensional_range_of_compact_idem hcQ hQQ) hmQ hcommQ hQ0
  have hl := hnotU u lam hu0 hTu
  have hne0 : dist lam c ≠ r := fun h => hl (hS (mem_sphere.mpr h))
  have hne1 : dist lam c₁ ≠ r₁ := fun h => hl (hS₁ (mem_sphere.mpr h))
  have hne2 : dist lam c₂ ≠ r₂ := fun h => hl (hS₂ (mem_sphere.mpr h))
  apply hu0
  rw [← hQu, hQ]
  simp only [ContinuousLinearMap.sub_apply]
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · rcases hloc u lam hu0 hTu hlt with h1 | h2
    · have h2' : r₂ < dist lam c₂ := by
        have := dist_triangle c₁ lam c₂
        rw [dist_comm c₁ lam] at this; linarith
      rw [hin u lam hTu hlt, hin₁' u lam hTu h1, hout₂ u lam hTu h2', sub_self, sub_zero]
    · have h1' : r₁ < dist lam c₁ := by
        have := dist_triangle c₂ lam c₁
        rw [dist_comm c₂ lam, dist_comm c₂ c₁] at this; linarith
      rw [hin u lam hTu hlt, hout₁ u lam hTu h1', hin₂' u lam hTu h2, sub_zero, sub_self]
  · have h1' : r₁ < dist lam c₁ := by
      refine not_le.mp fun h => ?_
      have := hin₁ (mem_closedBall.mpr h)
      rw [mem_ball] at this; linarith
    have h2' : r₂ < dist lam c₂ := by
      refine not_le.mp fun h => ?_
      have := hin₂ (mem_closedBall.mpr h)
      rw [mem_ball] at this; linarith
    rw [hout u lam hTu hgt, hout₁ u lam hTu h1', hout₂ u lam hTu h2', sub_zero, sub_zero]

/-- **A rank-one Riesz projection about a single eigenvalue**: if `Π_C` has rank one and `λ` is the
only eigenvalue inside `C`, then `ΠT = λΠ` on `D`. -/
theorem rieszP_T_rank_one (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z)) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : sphere c r ⊆ U)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) = 1) {lam : ℂ}
    (honly : ∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → T u = μ • (u : E) → dist μ c < r → μ = lam)
    (u : D) : rieszP R c r (T u) = lam • rieszP R c r u := by
  obtain ⟨hid, hfin, -, hm, hcomm, -, hout⟩ := riesz_package H hU hRd hcpt hr hS
  set P := rieszP R c r with hPdef
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot] at hrank
    exact zero_ne_one hrank
  obtain ⟨w, μ, hw0, hPw, hTw⟩ := exists_eigen_of_idem hid hfin hm
    (fun v => by obtain ⟨h, e⟩ := hcomm v; exact e) hP0
  have hμ : dist μ c < r := by
    refine lt_of_le_of_ne (not_lt.mp fun h => hw0 ?_) fun h => ?_
    · rw [← hPw]; exact hout w μ hTw h
    · have := H.apply_eigen (hS (mem_sphere.mpr h)) w hTw
      rw [sub_self, zero_smul] at this
      exact hw0 this.symm
  have hμl := honly w μ hw0 hTw hμ
  subst hμl
  set V := LinearMap.range (P : E →ₗ[ℂ] E)
  have hwV : (w : E) ∈ V := ⟨w, hPw⟩
  have hwne : (⟨(w : E), hwV⟩ : V) ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' _ hwne).mp hrank ⟨P u, ⟨u, rfl⟩⟩
  have hPu : P u = t • (w : E) := (congrArg Subtype.val ht).symm
  obtain ⟨hD, e⟩ := hcomm u
  rw [← e]
  have e2 : (⟨P u, hD⟩ : D) = t • w := Subtype.ext (show P u = t • (w : E) from hPu)
  rw [e2, map_smul, hTw, hPu, smul_comm]

/-- **The point spectrum splits along `Π`** (the Riesz decomposition of the eigenvalues): for an
eigenvector `u` (`Tu = λu`, `u ≠ 0`), `λ` lies inside `C` iff `Πu = u`, and outside iff `Πu = 0`,
i.e. iff `u ∈ ran Q`, `Q = I - Π`. So the eigenvalues of `T` on `ran Q` are exactly those outside
`C`, and those on `ran Π` exactly those inside. -/
theorem rieszP_eigen_iff (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r)) (u : D) {lam : ℂ}
    (hu0 : (u : E) ≠ 0) (hu : T u = lam • (u : E)) :
    (dist lam c < r ↔ rieszP R c r u = u) ∧ (r < dist lam c ↔ rieszP R c r u = 0) := by
  have hne : dist lam c ≠ r := by
    intro h
    have := H.apply_eigen (hS (mem_sphere.mpr h)) u hu
    rw [sub_self, zero_smul] at this
    exact hu0 this.symm
  constructor
  · refine ⟨fun h => rieszP_eigen_in H hr hS hRc u hu h, fun h => ?_⟩
    refine lt_of_le_of_ne (not_lt.mp fun hgt => hu0 ?_) hne
    rw [← h]; exact rieszP_eigen_out H hr hS hRc u hu hgt
  · refine ⟨fun h => rieszP_eigen_out H hr hS hRc u hu h, fun h => ?_⟩
    refine lt_of_le_of_ne (not_lt.mp fun hlt => hu0 ?_) hne.symm
    rw [← rieszP_eigen_in H hr hS hRc u hu hlt, h]

/-- **Theorem `ampv4:theorem`, the reconstruction `(ampv4:reconstruction)` from the contour
calculus**: let `C = C(0, r)` and two disjoint circles `C_s`, `C_amp` inside it be free of
eigenvalues, with every eigenvalue inside `C` inside `C_s` or `C_amp`, and let `Π_s` have rank one
about its only eigenvalue `λ_s ≠ 0`. If `𝓛G = γF₀`, then `Π_ampG = G - γλ_s⁻¹Π_sF₀ - γ𝒯F₀`,
where `𝒯 = -(2πi)⁻¹∮_C z⁻¹R(z)dz` (so `Q = I - Π_s - Π_amp = 𝒯𝓛`). -/
theorem amp_reconstruction_contour (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z)) {r rs ra : ℝ}
    {cs ca : ℂ} (hr : 0 < r) (hrs : 0 < rs) (hra : 0 < ra) (hS : sphere 0 r ⊆ U)
    (hSs : sphere cs rs ⊆ U) (hSa : sphere ca ra ⊆ U) (hins : closedBall cs rs ⊆ ball 0 r)
    (hina : closedBall ca ra ⊆ ball 0 r) (hsep : rs + ra < dist cs ca)
    (hloc : ∀ (u : D) (lam : ℂ), (u : E) ≠ 0 → T u = lam • (u : E) → dist lam 0 < r →
      dist lam cs < rs ∨ dist lam ca < ra)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R cs rs : E →ₗ[ℂ] E)) = 1) {ls : ℂ}
    (hls : ls ≠ 0)
    (honly : ∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → T u = μ • (u : E) → dist μ cs < rs → μ = ls)
    {G : D} {F0 : E} {γ : ℂ} (hLG : T G = γ • F0) :
    rieszP R ca ra G = G - (γ / ls) • rieszP R cs rs F0 - γ • redInv R r F0 := by
  have hsplit := rieszP_split H hU hRd hcpt hr hrs hra hS hSs hSa hins hina hsep hloc
  have hQ := redInv_T_apply H hr hS (hRd.continuousOn.mono hS) G
  have hs := rieszP_T_rank_one H hU hRd hcpt hrs hSs hrank honly G
  rw [hLG, map_smul] at hQ hs
  rw [hsplit, ContinuousLinearMap.add_apply] at hQ
  have hsG : rieszP R cs rs G = (γ / ls) • rieszP R cs rs F0 := by
    rw [div_eq_inv_mul, mul_smul, hs, smul_smul, inv_mul_cancel₀ hls, one_smul]
  rw [← hsG]
  linear_combination (norm := module) hQ

/-- **Theorem `ampv4:theorem`, projecting the family equation**: if `Π_amp` has rank one about its
only eigenvalue `λ_amp`, then `𝓛G = γF₀` gives `λ_ampΠ_ampG = γΠ_ampF₀`. -/
theorem amp_eigen_projected (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z)) {ra : ℝ} {ca : ℂ}
    (hra : 0 < ra) (hSa : sphere ca ra ⊆ U)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R ca ra : E →ₗ[ℂ] E)) = 1) {la : ℂ}
    (honly : ∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → T u = μ • (u : E) → dist μ ca < ra → μ = la)
    {G : D} {F0 : E} {γ : ℂ} (hLG : T G = γ • F0) :
    la • rieszP R ca ra G = γ • rieszP R ca ra F0 := by
  have hs := rieszP_T_rank_one H hU hRd hcpt hra hSa hrank honly G
  rw [hLG, map_smul] at hs
  exact hs.symm

end Package

/-! ### The Riesz calculus of the coupled operator -/

section Coupled

variable {a ν : ℝ}

/-- The coupled operator `𝓛` as a linear map on `D(𝓛) = D(A₁)²`. -/
noncomputable def coupledLin (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult) :
    (ouDomain ha).prod (ouDomain ha) →ₗ[ℂ] Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) where
  toFun := coupledOp ha hν1 hν2 Vm β γ ρ
  map_add' := coupledOp_add ha hν1 hν2 Vm β γ ρ
  map_smul' := coupledOp_smul ha hν1 hν2 Vm β γ ρ

/-- **The resolvent of the coupled operator `𝓛`**: on the open set of non-eigenvalues of `𝓛`
there is a holomorphic, compact-valued two-sided inverse `R(z)` of `z - 𝓛`; hence for every
eigenvalue-free circle the Riesz projection and (about `0`) the reduced inverse have all the
properties of `riesz_package` and `redInv_package`. -/
theorem coupled_resolvent (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult) :
    ∃ R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) →L[ℂ]
        Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)),
      IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ) (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R ∧
        DifferentiableOn ℂ R (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) ∧
        IsOpen (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) ∧ ∀ z, IsCompactOperator (R z) := by
  obtain ⟨s, -, R₀, hm, hc, hi⟩ := coupledOp_compact_rightInv ha hν1 hν2 Vm β γ ρ
  exact ⟨resFam R₀ s, resFam_spec (coupledLin ha hν1 hν2 Vm β γ ρ) R₀ hc s hm hi⟩

/-- **Riesz projections and the reduced inverse of the coupled operator `𝓛`** (the contour
properties used in Theorem `ampv4:theorem` and Lemma `uc8:centralODE`): for every circle `C(c, r)`
free of eigenvalues of `𝓛`, `Π = (2πi)⁻¹∮R` is an idempotent of finite rank commuting with the
resolvent and with `𝓛` on `D(𝓛)`, fixing the eigenvectors inside and killing those outside; for
`c = 0`, `𝒯 = -(2πi)⁻¹∮z⁻¹R` satisfies `𝓛𝒯 = 𝒯𝓛 = I - Π` and `𝒯Π = Π𝒯 = 0`. -/
theorem coupled_riesz (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult) :
    ∃ R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) →L[ℂ]
        Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)),
      IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ) (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R ∧
      (∀ (c : ℂ) (r : ℝ), 0 < r → sphere c r ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ) →
        rieszP R c r * rieszP R c r = rieszP R c r ∧
        FiniteDimensional ℂ (LinearMap.range (rieszP R c r :
          (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) ∧
        (∀ w ∈ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ), rieszP R c r * R w = R w * rieszP R c r) ∧
        (∀ g, rieszP R c r g ∈ (ouDomain ha).prod (ouDomain ha)) ∧
        (∀ u : (ouDomain ha).prod (ouDomain ha), ∃ h : rieszP R c r u ∈ (ouDomain ha).prod (ouDomain ha),
          coupledOp ha hν1 hν2 Vm β γ ρ ⟨rieszP R c r u, h⟩ =
            rieszP R c r (coupledOp ha hν1 hν2 Vm β γ ρ u)) ∧
        (∀ (u : (ouDomain ha).prod (ouDomain ha)) (lam : ℂ),
          coupledOp ha hν1 hν2 Vm β γ ρ u = lam • (u : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →
            dist lam c < r → rieszP R c r u = u) ∧
        (∀ (u : (ouDomain ha).prod (ouDomain ha)) (lam : ℂ),
          coupledOp ha hν1 hν2 Vm β γ ρ u = lam • (u : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →
            r < dist lam c → rieszP R c r u = 0)) ∧
      (∀ r : ℝ, 0 < r → sphere 0 r ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ) →
        (∀ g, ∃ h : redInv R r g ∈ (ouDomain ha).prod (ouDomain ha),
          coupledOp ha hν1 hν2 Vm β γ ρ ⟨redInv R r g, h⟩ = g - rieszP R 0 r g) ∧
        (∀ u : (ouDomain ha).prod (ouDomain ha),
          redInv R r (coupledOp ha hν1 hν2 Vm β γ ρ u) = u - rieszP R 0 r u) ∧
        redInv R r * rieszP R 0 r = 0 ∧ rieszP R 0 r * redInv R r = 0) := by
  obtain ⟨R, H, hRd, hU, hcpt⟩ := coupled_resolvent ha hν1 hν2 Vm β γ ρ
  exact ⟨R, H, fun c r hr hS => riesz_package H hU hRd hcpt hr hS,
    fun r hr hS => redInv_package H hU hRd hr hS⟩

/-- **Theorem `ampv4:theorem` for the realized coupled operator `𝓛`**: with the resolvent `R` of
`𝓛`, for every configuration of eigenvalue-free circles as in `amp_reconstruction_contour` (a
circle `C(0, r)` containing two disjoint circles that catch all the eigenvalues inside it, with
`Π_s` of rank one about `λ_s ≠ 0`), `𝓛G = γF₀` gives `Π_ampG = G - γλ_s⁻¹Π_sF₀ - γ𝒯F₀`; if
`Π_amp` has rank one about `λ_amp`, then `λ_ampΠ_ampG = γΠ_ampF₀`. -/
theorem coupled_amp_reconstruction (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) :
    ∃ R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) →L[ℂ]
        Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)),
      IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ) (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R ∧
      (∀ (r rs ra : ℝ) (cs ca : ℂ), 0 < r → 0 < rs → 0 < ra →
        sphere 0 r ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ) →
        sphere cs rs ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ) →
        sphere ca ra ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ) →
        closedBall cs rs ⊆ ball 0 r → closedBall ca ra ⊆ ball 0 r → rs + ra < dist cs ca →
        (∀ (u : (ouDomain ha).prod (ouDomain ha)) (lam : ℂ),
          (u : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0 →
          coupledOp ha hν1 hν2 Vm β γ ρ u = lam • (u : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →
          dist lam 0 < r → dist lam cs < rs ∨ dist lam ca < ra) →
        Module.finrank ℂ (LinearMap.range (rieszP R cs rs :
          (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 →
        ∀ ls : ℂ, ls ≠ 0 →
        (∀ (u : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
          (u : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0 →
          coupledOp ha hν1 hν2 Vm β γ ρ u = μ • (u : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →
          dist μ cs < rs → μ = ls) →
        ∀ (G : (ouDomain ha).prod (ouDomain ha)) (F0 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))
          (g : ℂ), coupledOp ha hν1 hν2 Vm β γ ρ G = g • F0 →
        rieszP R ca ra G = G - (g / ls) • rieszP R cs rs F0 - g • redInv R r F0) := by
  obtain ⟨R, H, hRd, hU, hcpt⟩ := coupled_resolvent ha hν1 hν2 Vm β γ ρ
  exact ⟨R, H, fun r rs ra cs ca hr hrs hra hS hSs hSa hins hina hsep hloc hrank ls hls honly
    G F0 g hLG => amp_reconstruction_contour H hU hRd hcpt hr hrs hra hS hSs hSa hins hina hsep
      hloc hrank hls honly hLG⟩

end Coupled

end ThermoBlowup
