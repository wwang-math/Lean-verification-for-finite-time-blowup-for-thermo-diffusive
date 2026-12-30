/-
Copyright (c) 2026. All rights reserved.

# Unitary transport of Hilbert–Schmidt norms and the exact inner unitary

* The Hilbert–Schmidt sum `∑ᵢ‖Abᵢ‖²` is the same for every Hilbert basis (`tsum_enorm_indep`,
  `isHS_indep`, `hsNorm_indep`), by Parseval and the interchange of nonnegative double sums.
* A unitary `U : E ≃ F` transports a Hilbert basis (`hbMap`) and conjugates operators
  (`conjOp`), preserving the Hilbert–Schmidt property and norm (`isHS_conjOp`, `hsNorm_conjOp`).
* The paper's exact unitary of Corollary `greenV4:tails`,
  `(Uh)(η) = P^{-1/2}√m(x)h(x)`, `x = 1 + (η - c₀)/P`, from `L²((0, ∞), m dx)` onto
  `L²(D_P)`, `D_P = (c₀ - P, ∞)` (`affU`), and its action on multiplication operators
  `UM_φU⁻¹ = M_{φ∘x}` (`conjOp_mulOp`).
-/
import ThermoBlowup.RedUnitary
import ThermoBlowup.BasisTrace

open Real Set Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace ThermoBlowup

/-! ### Basis independence and unitary transport of the Hilbert–Schmidt norm -/

section HSIndep

variable {ι ι' H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma enorm_sq_eq_ofReal (x : H) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

lemma enorm_sq_eq_ofReal' (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

/-- Parseval in `ℝ≥0∞`. -/
lemma enorm_sq_tsum (b : HilbertBasis ι ℂ H) (x : H) :
    ‖x‖ₑ ^ 2 = ∑' i, ‖⟪b i, x⟫_ℂ‖ₑ ^ 2 := by
  have h : HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    have h := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner x x)
    have htgt : Complex.reCLM ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
      rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
      change (((‖x‖ : ℂ) ^ 2).re) = ‖x‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [htgt] at h
    refine h.congr_fun fun i => ?_
    rw [Complex.reCLM_apply, ← inner_conj_symm x (b i), RCLike.conj_mul]
    change ‖⟪b i, x⟫_ℂ‖ ^ 2 = (((‖⟪b i, x⟫_ℂ‖ : ℂ) ^ 2).re)
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [enorm_sq_eq_ofReal, ← h.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h.summable]
  congr 1; funext i; rw [enorm_sq_eq_ofReal']

/-- `∑ᵢ‖Abᵢ‖² = ∑ⱼ‖A*b'ⱼ‖²` in `ℝ≥0∞`, for any two Hilbert bases. -/
theorem tsum_enorm_adjoint (b : HilbertBasis ι ℂ H) (b' : HilbertBasis ι' ℂ H)
    (A : H →L[ℂ] H) :
    ∑' i, ‖A (b i)‖ₑ ^ 2 = ∑' j, ‖ContinuousLinearMap.adjoint A (b' j)‖ₑ ^ 2 := by
  calc ∑' i, ‖A (b i)‖ₑ ^ 2 = ∑' i, ∑' j, ‖⟪b' j, A (b i)⟫_ℂ‖ₑ ^ 2 := by
        congr 1; funext i; exact enorm_sq_tsum b' _
    _ = ∑' j, ∑' i, ‖⟪b' j, A (b i)⟫_ℂ‖ₑ ^ 2 := ENNReal.tsum_comm
    _ = ∑' j, ∑' i, ‖⟪b i, ContinuousLinearMap.adjoint A (b' j)⟫_ℂ‖ₑ ^ 2 := by
        congr 1; funext j; congr 1; funext i
        rw [← ContinuousLinearMap.adjoint_inner_left, enorm_sq_eq_ofReal', enorm_sq_eq_ofReal',
          norm_inner_symm]
    _ = ∑' j, ‖ContinuousLinearMap.adjoint A (b' j)‖ₑ ^ 2 := by
        congr 1; funext j; exact (enorm_sq_tsum b _).symm

/-- **The Hilbert–Schmidt sum does not depend on the basis.** -/
theorem tsum_enorm_indep (b : HilbertBasis ι ℂ H) (b' : HilbertBasis ι' ℂ H) (A : H →L[ℂ] H) :
    ∑' i, ‖A (b i)‖ₑ ^ 2 = ∑' j, ‖A (b' j)‖ₑ ^ 2 := by
  rw [tsum_enorm_adjoint b b' A, ← tsum_enorm_adjoint b' b' A]

lemma isHS_iff_enorm (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) :
    BasisTrace.IsHS b A ↔ ∑' i, ‖A (b i)‖ₑ ^ 2 ≠ ∞ := by
  unfold BasisTrace.IsHS
  have e : ∀ i, ‖A (b i)‖ₑ ^ 2 = ((‖A (b i)‖₊ ^ 2 : NNReal) : ℝ≥0∞) := by
    intro i; rw [enorm_eq_nnnorm, ENNReal.coe_pow]
  simp_rw [e]
  rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  simp only [NNReal.coe_pow, coe_nnnorm]

lemma hsNorm_eq_enorm (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) :
    BasisTrace.hsNorm b A = Real.sqrt (∑' i, ‖A (b i)‖ₑ ^ 2).toReal := by
  unfold BasisTrace.hsNorm
  congr 1
  rw [ENNReal.tsum_toReal_eq (fun i => ENNReal.pow_ne_top eNorm_ne_top)]
  congr 1

/-- **Basis independence of the Hilbert–Schmidt property.** -/
theorem isHS_indep (b : HilbertBasis ι ℂ H) (b' : HilbertBasis ι' ℂ H) (A : H →L[ℂ] H) :
    BasisTrace.IsHS b A ↔ BasisTrace.IsHS b' A := by
  rw [isHS_iff_enorm, isHS_iff_enorm, tsum_enorm_indep b b' A]

/-- **Basis independence of the Hilbert–Schmidt norm.** -/
theorem hsNorm_indep (b : HilbertBasis ι ℂ H) (b' : HilbertBasis ι' ℂ H) (A : H →L[ℂ] H) :
    BasisTrace.hsNorm b A = BasisTrace.hsNorm b' A := by
  rw [hsNorm_eq_enorm, hsNorm_eq_enorm, tsum_enorm_indep b b' A]

end HSIndep

section Transport

variable {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The transported Hilbert basis `(Ubᵢ)`. -/
noncomputable def hbMap (b : HilbertBasis ι ℂ E) (U : E ≃ₗᵢ[ℂ] F) : HilbertBasis ι ℂ F :=
  HilbertBasis.ofRepr (U.symm.trans b.repr)

lemma hbMap_apply (b : HilbertBasis ι ℂ E) (U : E ≃ₗᵢ[ℂ] F) (i : ι) : hbMap b U i = U (b i) :=
  rfl

/-- The conjugate `UAU⁻¹`. -/
noncomputable def conjOp (U : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) : F →L[ℂ] F :=
  (U.toContinuousLinearEquiv : E →L[ℂ] F).comp
    (A.comp (U.symm.toContinuousLinearEquiv : F →L[ℂ] E))

lemma conjOp_apply (U : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) (g : F) : conjOp U A g = U (A (U.symm g)) :=
  rfl

lemma conjOp_sub (U : E ≃ₗᵢ[ℂ] F) (A B : E →L[ℂ] E) :
    conjOp U (A - B) = conjOp U A - conjOp U B := by
  ext g; simp [conjOp_apply]

lemma conjOp_comp (U : E ≃ₗᵢ[ℂ] F) (A B : E →L[ℂ] E) :
    conjOp U (A.comp B) = (conjOp U A).comp (conjOp U B) := by
  ext g; simp [conjOp_apply]

lemma adjoint_conjOp (U : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) :
    ContinuousLinearMap.adjoint (conjOp U A) = conjOp U (ContinuousLinearMap.adjoint A) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [conjOp_apply, conjOp_apply]
  calc ⟪U (ContinuousLinearMap.adjoint A (U.symm x)), y⟫_ℂ
      = ⟪U (ContinuousLinearMap.adjoint A (U.symm x)), U (U.symm y)⟫_ℂ := by
        rw [LinearIsometryEquiv.apply_symm_apply]
    _ = ⟪ContinuousLinearMap.adjoint A (U.symm x), U.symm y⟫_ℂ := U.inner_map_map _ _
    _ = ⟪U.symm x, A (U.symm y)⟫_ℂ := ContinuousLinearMap.adjoint_inner_left _ _ _
    _ = ⟪U (U.symm x), U (A (U.symm y))⟫_ℂ := (U.inner_map_map _ _).symm
    _ = ⟪x, U (A (U.symm y))⟫_ℂ := by rw [LinearIsometryEquiv.apply_symm_apply]

/-- **Unitary invariance of the Hilbert–Schmidt property.** -/
theorem isHS_conjOp (b : HilbertBasis ι ℂ E) (U : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) :
    BasisTrace.IsHS (hbMap b U) (conjOp U A) ↔ BasisTrace.IsHS b A := by
  unfold BasisTrace.IsHS
  simp only [hbMap_apply, conjOp_apply, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.norm_map]

/-- **Unitary invariance of the Hilbert–Schmidt norm.** -/
theorem hsNorm_conjOp (b : HilbertBasis ι ℂ E) (U : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) :
    BasisTrace.hsNorm (hbMap b U) (conjOp U A) = BasisTrace.hsNorm b A := by
  unfold BasisTrace.hsNorm
  simp only [hbMap_apply, conjOp_apply, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.norm_map]

end Transport

/-! ### The exact affine unitary `L²((0, ∞), m) ≃ L²(D_P)` -/

section AffineGauge

variable {P c₀ a : ℝ}

/-- The inner variable `x(η) = 1 + (η - c₀)/P`. -/
noncomputable def xIn (P c₀ η : ℝ) : ℝ := 1 + (η - c₀) / P

/-- Its inverse `η(x) = c₀ + P(x - 1)`. -/
noncomputable def etaIn (P c₀ x : ℝ) : ℝ := c₀ + P * (x - 1)

lemma xIn_etaIn (hP : 0 < P) (x : ℝ) : xIn P c₀ (etaIn P c₀ x) = x := by
  unfold xIn etaIn
  rw [show c₀ + P * (x - 1) - c₀ = P * (x - 1) by ring, mul_div_cancel_left₀ _ hP.ne']
  ring

lemma etaIn_xIn (hP : 0 < P) (η : ℝ) : etaIn P c₀ (xIn P c₀ η) = η := by
  unfold xIn etaIn
  rw [show 1 + (η - c₀) / P - 1 = (η - c₀) / P by ring, mul_div_cancel₀ _ hP.ne']
  ring

lemma xIn_pos_iff (hP : 0 < P) {η : ℝ} : 0 < xIn P c₀ η ↔ c₀ - P < η := by
  unfold xIn
  constructor
  · intro h
    have h2 : -1 < (η - c₀) / P := by linarith
    rw [lt_div_iff₀ hP] at h2; linarith
  · intro h
    have h2 : -1 < (η - c₀) / P := by rw [lt_div_iff₀ hP]; linarith
    linarith

lemma etaIn_image (hP : 0 < P) : etaIn P c₀ '' Ioi 0 = Ioi (c₀ - P) := by
  ext η
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [mem_Ioi] at hx ⊢
    unfold etaIn; nlinarith
  · intro hη
    exact ⟨xIn P c₀ η, (xIn_pos_iff hP).mpr hη, etaIn_xIn hP η⟩

lemma etaIn_injective (hP : 0 < P) : Function.Injective (etaIn P c₀) := by
  intro x y h
  unfold etaIn at h
  have : P * (x - y) = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 hP.ne'
  · linarith

lemma hasDerivAt_etaIn (x : ℝ) : HasDerivAt (etaIn P c₀) P x := by
  unfold etaIn
  have h := ((hasDerivAt_id x).sub_const 1).const_mul P
  simpa using h.const_add c₀

lemma measurable_xIn : Measurable (xIn P c₀) := by unfold xIn; fun_prop

lemma measurable_etaIn : Measurable (etaIn P c₀) := by unfold etaIn; fun_prop

/-- **The change of variables** `∫_{D_P} g = P∫_0^∞ g(η(x))dx`. -/
theorem lintegral_etaIn (hP : 0 < P) (g : ℝ → ℝ≥0∞) :
    ∫⁻ η in Ioi (c₀ - P), g η = ∫⁻ x in Ioi 0, ENNReal.ofReal P * g (etaIn P c₀ x) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi 0) (f := etaIn P c₀)
    (f' := fun _ => P) measurableSet_Ioi (fun x _ => (hasDerivAt_etaIn x).hasDerivWithinAt)
    (etaIn_injective hP).injOn g
  rw [etaIn_image hP] at h
  rw [h]
  simp only [abs_of_pos hP]

theorem xIn_preimage_null (hP : 0 < P) {N : Set ℝ} (hN : (ouMeasure a) N = 0) :
    (volume.restrict (Ioi (c₀ - P))) (xIn P c₀ ⁻¹' N) = 0 := by
  set N' := toMeasurable (ouMeasure a) N with hN'
  have hN'm : MeasurableSet N' := measurableSet_toMeasurable _ _
  have hN'0 : (ouMeasure a) N' = 0 := by rw [hN', measure_toMeasurable]; exact hN
  have hN0 : (volume.restrict (Ioi 0)) N' = 0 := ouMeasure_ac a hN'0
  refine measure_mono_null (preimage_mono (subset_toMeasurable (ouMeasure a) N)) ?_
  rw [← hN', ← lintegral_indicator_one (measurable_xIn hN'm), lintegral_etaIn hP]
  have e : ∀ x, ENNReal.ofReal P * (xIn P c₀ ⁻¹' N').indicator 1 (etaIn P c₀ x) =
      ENNReal.ofReal P * N'.indicator 1 x := by
    intro x
    by_cases hx : x ∈ N'
    · rw [Set.indicator_of_mem (show etaIn P c₀ x ∈ xIn P c₀ ⁻¹' N' by
        rw [mem_preimage, xIn_etaIn hP]; exact hx), Set.indicator_of_mem hx]
      rfl
    · rw [Set.indicator_of_notMem (show etaIn P c₀ x ∉ xIn P c₀ ⁻¹' N' by
        rw [mem_preimage, xIn_etaIn hP]; exact hx), Set.indicator_of_notMem hx]
  simp_rw [e]
  rw [lintegral_const_mul _ (measurable_one.indicator hN'm), lintegral_indicator_one hN'm, hN0,
    mul_zero]

lemma ae_comp_xIn (hP : 0 < P) {p : ℝ → Prop} (h : ∀ᵐ x ∂(ouMeasure a), p x) :
    ∀ᵐ η ∂(volume.restrict (Ioi (c₀ - P))), p (xIn P c₀ η) := by
  rw [ae_iff] at h ⊢
  exact xIn_preimage_null hP h

theorem etaIn_preimage_null (hP : 0 < P) {N : Set ℝ}
    (hN : (volume.restrict (Ioi (c₀ - P))) N = 0) :
    (ouMeasure a) (etaIn P c₀ ⁻¹' N) = 0 := by
  set N' := toMeasurable (volume.restrict (Ioi (c₀ - P))) N with hN'
  have hN'm : MeasurableSet N' := measurableSet_toMeasurable _ _
  have hN'0 : (volume.restrict (Ioi (c₀ - P))) N' = 0 := by
    rw [hN', measure_toMeasurable]; exact hN
  refine measure_mono_null
    (preimage_mono (subset_toMeasurable (volume.restrict (Ioi (c₀ - P))) N)) ?_
  rw [← hN']
  refine ouMeasure_ac' a ?_
  rw [← lintegral_indicator_one (measurable_etaIn hN'm)]
  have h1 : ∫⁻ η in Ioi (c₀ - P), N'.indicator 1 η = 0 := by
    rw [lintegral_indicator_one hN'm]; exact hN'0
  rw [lintegral_etaIn hP, lintegral_const_mul (ENNReal.ofReal P)
    (f := fun x => N'.indicator 1 (etaIn P c₀ x))
    ((measurable_one.indicator hN'm).comp measurable_etaIn)] at h1
  have hP' : ENNReal.ofReal P ≠ 0 := (ENNReal.ofReal_pos.mpr hP).ne'
  have h2 := (mul_eq_zero.mp h1).resolve_left hP'
  refine le_antisymm (le_of_eq ?_) bot_le
  rw [← h2]
  rfl

lemma ae_comp_etaIn (hP : 0 < P) {p : ℝ → Prop}
    (h : ∀ᵐ η ∂(volume.restrict (Ioi (c₀ - P))), p η) :
    ∀ᵐ x ∂(ouMeasure a), p (etaIn P c₀ x) := by
  rw [ae_iff] at h ⊢
  exact etaIn_preimage_null hP h

/-- `(Uf)(η) = P^{-1/2}√m(x(η))f(x(η))`. -/
noncomputable def uAff (P c₀ a : ℝ) (f : ℝ → ℂ) (η : ℝ) : ℂ :=
  (Real.sqrt (ouW a (xIn P c₀ η) / P) : ℂ) * f (xIn P c₀ η)

/-- `(U⁻¹h)(x) = (m(x)/P)^{-1/2}h(η(x))`. -/
noncomputable def vAff (P c₀ a : ℝ) (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((Real.sqrt (ouW a x / P))⁻¹ : ℂ) * h (etaIn P c₀ x)

theorem lintegral_uAff (hP : 0 < P) (f : ℝ → ℂ) :
    ∫⁻ η in Ioi (c₀ - P), ‖uAff P c₀ a f η‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂(ouMeasure a) := by
  rw [lintegral_ouMeasure_eq, lintegral_etaIn hP]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
  unfold uAff
  rw [xIn_etaIn hP, enorm_sqrt_mul_sq (div_nonneg (ouW_pos a x).le hP.le), ← mul_assoc,
    ← ENNReal.ofReal_mul hP.le, show P * (ouW a x / P) = ouW a x by field_simp]

theorem lintegral_vAff (hP : 0 < P) (h : ℝ → ℂ) :
    ∫⁻ x, ‖vAff P c₀ a h x‖ₑ ^ 2 ∂(ouMeasure a) = ∫⁻ η in Ioi (c₀ - P), ‖h η‖ₑ ^ 2 := by
  rw [lintegral_ouMeasure_eq, lintegral_etaIn hP]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
  unfold vAff
  have hA : 0 < ouW a x / P := div_pos (ouW_pos a x) hP
  rw [← Complex.ofReal_inv, ← Real.sqrt_inv, enorm_sqrt_mul_sq (inv_nonneg.mpr hA.le),
    ← mul_assoc, ← ENNReal.ofReal_mul (ouW_pos a x).le,
    show ouW a x * (ouW a x / P)⁻¹ = P by have := (ouW_pos a x).ne'; field_simp]

theorem memLp_uAff (hP : 0 < P) {f : ℝ → ℂ} (hf : MemLp f 2 (ouMeasure a)) :
    MemLp (uAff P c₀ a f) 2 (volume.restrict (Ioi (c₀ - P))) := by
  obtain ⟨g, hgm, hfg⟩ := hf.aestronglyMeasurable
  have hae : uAff P c₀ a f =ᵐ[volume.restrict (Ioi (c₀ - P))] uAff P c₀ a g := by
    filter_upwards [ae_comp_xIn (c₀ := c₀) hP hfg] with η hη
    simp only [uAff, hη]
  have hUm : AEStronglyMeasurable (uAff P c₀ a f) (volume.restrict (Ioi (c₀ - P))) := by
    refine AEStronglyMeasurable.congr ?_ hae.symm
    refine Measurable.aestronglyMeasurable ?_
    have h1 : Measurable (fun η => Real.sqrt (ouW a (xIn P c₀ η) / P)) :=
      (((continuous_ouW a).measurable.comp measurable_xIn).div_const P).sqrt
    have h2 : Measurable (fun η => ((Real.sqrt (ouW a (xIn P c₀ η) / P) : ℂ))) :=
      Complex.measurable_ofReal.comp h1
    exact h2.mul (hgm.measurable.comp measurable_xIn)
  rw [memLp_iff, eLpNorm_two_eq_lintegral hUm, lintegral_uAff hP,
    ← eLpNorm_two_eq_lintegral hf.aestronglyMeasurable]
  exact hf

theorem memLp_vAff (hP : 0 < P) {h : ℝ → ℂ} (hh : MemLp h 2 (volume.restrict (Ioi (c₀ - P)))) :
    MemLp (vAff P c₀ a h) 2 (ouMeasure a) := by
  obtain ⟨g, hgm, hhg⟩ := hh.aestronglyMeasurable
  have hae : vAff P c₀ a h =ᵐ[ouMeasure a] vAff P c₀ a g := by
    filter_upwards [ae_comp_etaIn (a := a) (c₀ := c₀) hP hhg] with x hx
    simp only [vAff, hx]
  have hVm : AEStronglyMeasurable (vAff P c₀ a h) (ouMeasure a) := by
    refine AEStronglyMeasurable.congr ?_ hae.symm
    refine Measurable.aestronglyMeasurable ?_
    have h1 : Measurable (fun x => Real.sqrt (ouW a x / P)) :=
      ((continuous_ouW a).measurable.div_const P).sqrt
    have h2 : Measurable (fun x => ((Real.sqrt (ouW a x / P) : ℂ))⁻¹) :=
      (Complex.measurable_ofReal.comp h1).inv
    exact h2.mul (hgm.measurable.comp measurable_etaIn)
  rw [memLp_iff, eLpNorm_two_eq_lintegral hVm, lintegral_vAff hP,
    ← eLpNorm_two_eq_lintegral hh.aestronglyMeasurable]
  exact hh

lemma uAff_vAff (hP : 0 < P) (h : ℝ → ℂ) (η : ℝ) : uAff P c₀ a (vAff P c₀ a h) η = h η := by
  unfold uAff vAff
  rw [etaIn_xIn hP, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (div_pos (ouW_pos a _) hP)).ne']
  simp

/-- The linear isometry `U : L²(m) → L²(D_P)`. -/
noncomputable def affL (hP : 0 < P) :
    Lp ℂ 2 (ouMeasure a) →ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (Ioi (c₀ - P))) where
  toFun f := (memLp_uAff (c₀ := c₀) hP (Lp.memLp f)).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards [ae_comp_xIn (c₀ := c₀) hP (Lp.coeFn_add f g)] with η hη
    simp only [uAff, hη, Pi.add_apply]
    ring
  map_smul' c f := by
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards [ae_comp_xIn (c₀ := c₀) hP (Lp.coeFn_smul c f)] with η hη
    simp only [uAff, hη, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  norm_map' f := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_toLp, Lp.norm_def,
      eLpNorm_two_eq_lintegral (memLp_uAff (c₀ := c₀) hP (Lp.memLp f)).aestronglyMeasurable,
      eLpNorm_two_eq_lintegral (Lp.memLp f).aestronglyMeasurable, lintegral_uAff hP]

lemma affL_ae (hP : 0 < P) (f : Lp ℂ 2 (ouMeasure a)) :
    ((affL (c₀ := c₀) hP f : Lp ℂ 2 (volume.restrict (Ioi (c₀ - P)))) : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioi (c₀ - P))] uAff P c₀ a f :=
  MemLp.coeFn_toLp (memLp_uAff (c₀ := c₀) hP (Lp.memLp f))

lemma affL_surjective (hP : 0 < P) : Function.Surjective (affL (a := a) (c₀ := c₀) hP) := by
  intro h
  refine ⟨(memLp_vAff (a := a) (c₀ := c₀) hP (Lp.memLp h)).toLp _, ?_⟩
  apply Lp.ext
  filter_upwards [affL_ae (c₀ := c₀) hP ((memLp_vAff (a := a) (c₀ := c₀) hP (Lp.memLp h)).toLp _),
    ae_comp_xIn (c₀ := c₀) hP (MemLp.coeFn_toLp (memLp_vAff (a := a) (c₀ := c₀) hP (Lp.memLp h)))]
    with η h1 h2
  rw [h1]
  unfold uAff at *
  rw [h2]
  exact uAff_vAff hP _ η

/-- **The exact unitary** `U : L²((0, ∞), m) ≃ L²(D_P)`, `D_P = (c₀ - P, ∞)`,
`(Uh)(η) = P^{-1/2}√m(x)h(x)`, `x = 1 + (η - c₀)/P`. -/
noncomputable def affU (hP : 0 < P) :
    Lp ℂ 2 (ouMeasure a) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (Ioi (c₀ - P))) :=
  LinearIsometryEquiv.ofSurjective (affL (c₀ := c₀) hP) (affL_surjective hP)

lemma affU_ae (hP : 0 < P) (f : Lp ℂ 2 (ouMeasure a)) :
    ((affU (c₀ := c₀) hP f : Lp ℂ 2 (volume.restrict (Ioi (c₀ - P)))) : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioi (c₀ - P))] uAff P c₀ a f :=
  affL_ae hP f

lemma affU_symm_ae (hP : 0 < P) (h : Lp ℂ 2 (volume.restrict (Ioi (c₀ - P)))) :
    (((affU (a := a) (c₀ := c₀) hP).symm h : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a]
      vAff P c₀ a h := by
  set f := (affU (a := a) (c₀ := c₀) hP).symm h with hf
  have hUf : affU (c₀ := c₀) hP f = h := LinearIsometryEquiv.apply_symm_apply _ h
  -- `f = U⁻¹h` and `vAff (Uf) = f` a.e.
  have h1 : (h : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (c₀ - P))] uAff P c₀ a f := by
    rw [← hUf]; exact affU_ae hP f
  filter_upwards [ae_comp_etaIn (a := a) (c₀ := c₀) hP h1] with x hx
  unfold vAff
  rw [hx]
  unfold uAff
  rw [xIn_etaIn hP, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (div_pos (ouW_pos a _) hP)).ne']
  simp

/-- **Multiplication operators are transported to multiplication operators**:
`U M_φ U⁻¹ = M_{φ∘x}`. -/
theorem conjOp_mulOp (hP : 0 < P) (φ : ℝ → ℝ) (hφ : Measurable φ) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x, |φ x| ≤ K) :
    conjOp (affU (a := a) (c₀ := c₀) hP) (mulOp (μ := ouMeasure a) φ hφ hK0 hK) =
      mulOp (μ := volume.restrict (Ioi (c₀ - P))) (fun η => φ (xIn P c₀ η))
        (hφ.comp measurable_xIn) hK0 (fun η => hK _) := by
  ext1 g
  rw [conjOp_apply]
  apply Lp.ext
  set f := (affU (a := a) (c₀ := c₀) hP).symm g with hf
  have h1 := affU_ae (c₀ := c₀) hP (mulOp (μ := ouMeasure a) φ hφ hK0 hK f)
  have h2 := ae_comp_xIn (c₀ := c₀) hP (mulOp_ae (μ := ouMeasure a) φ hφ hK0 hK f)
  have h3 := ae_comp_xIn (c₀ := c₀) hP (affU_symm_ae (a := a) (c₀ := c₀) hP g)
  have h4 := mulOp_ae (μ := volume.restrict (Ioi (c₀ - P))) (fun η => φ (xIn P c₀ η))
    (hφ.comp measurable_xIn) hK0 (fun η => hK _) g
  filter_upwards [h1, h2, h3, h4] with η e1 e2 e3 e4
  rw [e1, e4]
  unfold uAff
  rw [e2]
  rw [← hf] at e3
  rw [e3]
  unfold vAff
  rw [etaIn_xIn hP]
  have hpos : (Real.sqrt (ouW a (xIn P c₀ η) / P) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (div_pos (ouW_pos a _) hP)).ne'
  field_simp

end AffineGauge

end ThermoBlowup
