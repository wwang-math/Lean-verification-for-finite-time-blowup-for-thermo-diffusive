import ThermoBlowup.TransRed3

/-!
# Lemma `thresholdv4:lemma` in the form of the paper

The spectral facts are proved on real `L²(ℝ)` in `ThresholdOperator.lean`, compactness and the invertible block in
`ThresholdOp.lean`, self-adjointness in `TransRed3.lean`. Here all assertions of the lemma are stated for the operator `S₀` on
complex `L²(ℝ)` (`thresholdv4_lemma_stated`).
-/

open Real Set Filter Topology MeasureTheory Complex
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Stated

local notation "L2R" => Lp ℂ 2 (volume : Measure ℝ)

/-- Real and imaginary parts of `h` and `S₀h`. -/
lemma threshold_parts (h : L2R) : ∃ g₁ g₂ : ℝ → ℝ, Measurable g₁ ∧ Measurable g₂ ∧
    Integrable (fun x => g₁ x ^ 2) ∧ Integrable (fun x => g₂ x ^ 2) ∧
    (h : ℝ → ℂ) =ᵐ[volume] (fun x => (g₁ x : ℂ) + g₂ x * I) ∧
    (thresholdOp h : ℝ → ℂ) =ᵐ[volume]
      (fun x => ((∫ y, S0 x y * g₁ y : ℝ) : ℂ) + ((∫ y, S0 x y * g₂ y : ℝ) : ℂ) * I) := by
  set hm := Lp.aestronglyMeasurable h with hmdef
  set ht : ℝ → ℂ := hm.mk with htdef
  have htm : Measurable ht := hm.stronglyMeasurable_mk.measurable
  have hae : (h : ℝ → ℂ) =ᵐ[volume] ht := hm.ae_eq_mk
  have htL : MemLp ht 2 volume := (Lp.memLp h).ae_eq hae
  have hint := kernel_integrable_ae (μ := volume) S0C_continuous.measurable
    (lintegral_sq_lt_top_of_memLp S0C_memLp) htL
  refine ⟨fun x => (ht x).re, fun x => (ht x).im, Complex.measurable_re.comp htm, Complex.measurable_im.comp htm,
    (memLp_two_iff_integrable_sq (Complex.measurable_re.comp htm).aestronglyMeasurable).mp htL.re,
    (memLp_two_iff_integrable_sq (Complex.measurable_im.comp htm).aestronglyMeasurable).mp htL.im, ?_, ?_⟩
  · filter_upwards [hae] with x hx
    rw [hx]; exact (Complex.re_add_im _).symm
  · filter_upwards [thresholdOp_apply_ae h, hint] with x hx hix
    have h1 : (thresholdOp h : ℝ → ℂ) x = ∫ y, S0C (x, y) * ht y := by
      rw [hx]
      apply integral_congr_ae
      filter_upwards [hae] with y hy
      rw [hy]
    have hre := integral_re hix
    have him := integral_im hix
    simp only [RCLike.re_to_complex, RCLike.im_to_complex] at hre him
    have k1 : ∫ y, (S0C (x, y) * ht y).re = ∫ y, S0 x y * (ht y).re :=
      integral_congr_ae (Eventually.of_forall fun y => by simp [S0C])
    have k2 : ∫ y, (S0C (x, y) * ht y).im = ∫ y, S0 x y * (ht y).im :=
      integral_congr_ae (Eventually.of_forall fun y => by simp [S0C])
    rw [h1, ← k1, ← k2, hre, him]
    exact (Complex.re_add_im _).symm

/-- `‖f‖² = ∫(a² + b²)` for `f = a + ib` almost everywhere. -/
lemma norm_sq_of_parts {f : L2R} {a b : ℝ → ℝ} (hf : (f : ℝ → ℂ) =ᵐ[volume] (fun x => (a x : ℂ) + b x * I)) :
    ‖f‖ ^ 2 = ∫ x, (a x ^ 2 + b x ^ 2) := by
  have h1 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h2 : ⟪f, f⟫_ℂ = ((∫ x, (a x ^ 2 + b x ^ 2) : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    rw [hx, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_apply]
    simp; ring
  exact_mod_cast h1.trans h2

/-- **Lemma `thresholdv4:lemma` (a compact operator with a simple threshold eigenvalue), as stated.** On `L²(ℝ)` let `S₀` have the
kernel `√V(x)R₀(x, y)√V(y)`, and let `e = √3√V|ϑ′|`, `u = √V`, `v = ϑ√V`. Then `S₀` is compact and self-adjoint, `‖S₀‖ = 1`,
`S₀e = e` with `‖e‖ = 1`, the eigenvalue one is simple, there is no other eigenvalue of modulus one, `I − S₀` has a bounded
inverse on `e^⊥`, and `⟨e, u⟩ = √3/2`, `⟨v, e⟩ = √3`. -/
theorem thresholdv4_lemma_stated :
    (∀ g : L2R, (thresholdOp g : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ y, ((√(thV x) * R0 x y * √(thV y) : ℝ) : ℂ) * g y) ∧
    IsCompactOperator thresholdOp ∧ (∀ x y : L2R, ⟪thresholdOp x, y⟫_ℂ = ⟪x, thresholdOp y⟫_ℂ) ∧ ‖thresholdOp‖ = 1 ∧
    ((eL : L2R) : ℝ → ℂ) =ᵐ[volume] (fun x => ((√3 * √(thV x) * absD x : ℝ) : ℂ)) ∧
    ((uL : L2R) : ℝ → ℂ) =ᵐ[volume] (fun x => ((√(thV x) : ℝ) : ℂ)) ∧
    ((vL : L2R) : ℝ → ℂ) =ᵐ[volume] (fun x => ((innerTheta x * √(thV x) : ℝ) : ℂ)) ∧
    ‖eL‖ = 1 ∧ thresholdOp eL = eL ∧ (∀ h : L2R, thresholdOp h = h → ∃ c : ℂ, h = c • eL) ∧
    (∀ (ζ : ℂ) (h : L2R), ‖ζ‖ = 1 → h ≠ 0 → thresholdOp h = ζ • h → ζ = 1) ∧
    (∃ R : L2R →L[ℂ] L2R, ∀ g : L2R, ⟪eL, g⟫_ℂ = 0 →
      ⟪eL, R g⟫_ℂ = 0 ∧ R g - thresholdOp (R g) = g ∧ R (g - thresholdOp g) = g) ∧
    ⟪eL, uL⟫_ℂ = ((√3 / 2 : ℝ) : ℂ) ∧ ⟪vL, eL⟫_ℂ = ((√3 : ℝ) : ℂ) := by
  have he1 : ‖(eL : L2R)‖ = 1 := by
    have h1 : ((‖(eL : L2R)‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← eL_inner_self, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have h2 : ‖(eL : L2R)‖ ^ 2 = 1 := by exact_mod_cast h1
    nlinarith [norm_nonneg (eL : L2R)]
  -- `‖S₀h‖ ≤ ‖h‖`
  have hle : ∀ h : L2R, ‖thresholdOp h‖ ≤ ‖h‖ := by
    intro h
    obtain ⟨g₁, g₂, m1, m2, i1, i2, e1, e2⟩ := threshold_parts h
    obtain ⟨j1, k1⟩ := S0_norm_le m1 i1
    obtain ⟨j2, k2⟩ := S0_norm_le m2 i2
    have h3 : ‖thresholdOp h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
      rw [norm_sq_of_parts e2, norm_sq_of_parts e1, integral_add j1 j2, integral_add i1 i2]
      exact add_le_add k1 k2
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h3
  have hnorm : ‖thresholdOp‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => by rw [one_mul]; exact hle h) ?_
    have h1 := thresholdOp.le_opNorm eL
    rwa [thresholdOp_eL, he1, mul_one] at h1
  -- a real eigenvalue `r = ±1` with a nonzero eigenfunction is `1`
  have hreal : ∀ (r : ℝ) (h : L2R), (r = 1 ∨ r = -1) → h ≠ 0 → thresholdOp h = (r : ℂ) • h → r = 1 := by
    intro r h hr h0 hh
    obtain ⟨g₁, g₂, m1, m2, i1, i2, e1, e2⟩ := threshold_parts h
    have e3 : ∀ᵐ x ∂volume, (∫ y, S0 x y * g₁ y = r * g₁ x) ∧ ∫ y, S0 x y * g₂ y = r * g₂ x := by
      have e4 := Lp.coeFn_smul (r : ℂ) h
      rw [← hh] at e4
      filter_upwards [e1, e2, e4] with x x1 x2 x3
      rw [x2, Pi.smul_apply, x1, smul_eq_mul] at x3
      constructor
      · have := congrArg Complex.re x3
        simpa using this
      · have := congrArg Complex.im x3
        simpa using this
    by_contra hne
    have z1 := (S0_eigen_simple m1 i1 hr (e3.mono fun x hx => hx.1)).2
    have z2 := (S0_eigen_simple m2 i2 hr (e3.mono fun x hx => hx.2)).2
    have w1 : g₁ =ᵐ[volume] 0 := by by_contra hc; exact hne (z1 hc)
    have w2 : g₂ =ᵐ[volume] 0 := by by_contra hc; exact hne (z2 hc)
    refine h0 (Lp.ext ?_)
    filter_upwards [e1, w1, w2, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x x1 x2 x3 x4
    rw [x1, x2, x3, x4]; simp
  refine ⟨fun g => thresholdOp_apply_ae g, thresholdOp_compact, TransRed.thresholdOp_selfAdjoint, hnorm, eL_ae, uL_ae, vL_ae, he1,
    thresholdOp_eL, fun h hh => thresholdOp_fixed hh, fun ζ h hζ h0 hh => ?_, ?_, ?_, ?_⟩
  · -- eigenvalues of modulus one
    have h1 := TransRed.thresholdOp_selfAdjoint h h
    rw [hh, inner_smul_left, inner_smul_right] at h1
    have h2 : ⟪h, h⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr h0
    have h3 : conj ζ = ζ := mul_right_cancel₀ h2 h1
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp h3
    have h4 : r = 1 ∨ r = -1 := by
      rw [hr, Complex.norm_real, Real.norm_eq_abs] at hζ
      exact eq_or_eq_neg_of_abs_eq hζ
    rw [hr] at hh ⊢
    rw [hreal r h h4 h0 hh]; simp
  · -- the inverse on `e^⊥`
    obtain ⟨B, hB⟩ := threshold_B0_isUnit
    refine ⟨(↑B⁻¹ : L2R →L[ℂ] L2R), fun g hg => ?_⟩
    have hPz : ∀ w : L2R, ⟪eL, w⟫_ℂ = 0 → projE eL w = 0 := fun w hw => by rw [projE_apply, hw, zero_smul]
    have hPS : ∀ w : L2R, ⟪eL, thresholdOp w⟫_ℂ = ⟪eL, w⟫_ℂ := inner_eL_thresholdOp
    have hBapp : ∀ w : L2R, (B : L2R →L[ℂ] L2R) w =
        (1 - projE eL) ((1 - thresholdOp) ((1 - projE eL) w)) + projE eL w := fun w => by rw [hB]; rfl
    have hQ : ∀ w : L2R, ⟪eL, w⟫_ℂ = 0 → (1 - projE eL) w = w := fun w hw => by
      rw [sub_apply, one_apply_eq_self, hPz w hw, sub_zero]
    have hinv1 : ∀ w : L2R, (B : L2R →L[ℂ] L2R) ((↑B⁻¹ : L2R →L[ℂ] L2R) w) = w := fun w => by
      rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
    have hinv2 : ∀ w : L2R, (↑B⁻¹ : L2R →L[ℂ] L2R) ((B : L2R →L[ℂ] L2R) w) = w := fun w => by
      rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
    -- `B` acts as `I − S₀` on `e^⊥`
    have hBperp : ∀ w : L2R, ⟪eL, w⟫_ℂ = 0 → (B : L2R →L[ℂ] L2R) w = w - thresholdOp w := fun w hw => by
      have h1 : ⟪eL, w - thresholdOp w⟫_ℂ = 0 := by rw [inner_sub_right, hPS, sub_self]
      have h2 : (1 - thresholdOp : L2R →L[ℂ] L2R) w = w - thresholdOp w := rfl
      rw [hBapp, hQ w hw, hPz w hw, add_zero, h2, hQ _ h1]
    have hperp : ⟪eL, (↑B⁻¹ : L2R →L[ℂ] L2R) g⟫_ℂ = 0 := by
      have h1 := hinv1 g
      rw [hBapp] at h1
      have h2 := congrArg (fun w : L2R => ⟪eL, w⟫_ℂ) h1
      simp only [sub_apply, one_apply_eq_self, projE_apply, inner_add_right, inner_sub_right,
        inner_smul_right, eL_inner_self, mul_one, hg] at h2
      simpa using h2
    refine ⟨hperp, ?_, ?_⟩
    · rw [← hBperp _ hperp]; exact hinv1 g
    · rw [← hBperp g hg]; exact hinv2 g
  · rw [inner_ofReal_ae eL_ae uL_ae inner_eVec_uVec.1, inner_eVec_uVec.2]
  · rw [inner_ofReal_ae vL_ae eL_ae inner_vVec_eVec.1, inner_vVec_eVec.2]

end ThermoBlowup.Stated
