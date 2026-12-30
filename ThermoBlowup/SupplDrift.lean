import ThermoBlowup.ActualK1

/-!
# Theorem `driftkernelv4:theorem`: the distribution `K_D = 𝓕⁻¹[F_D(i·)]`

`driftkernelv4_theorem_actual` characterizes the integrable function `H_D` by its Fourier transform
`∫ e^{-iωt}H_D(t)dt = −F_D'(iω)`. Here this is stated for the tempered distribution

`⟨K_D, φ⟩ = (2π)⁻¹∫ (∫ e^{iωt}φ(t)dt) F_D(iω)dω`, `φ ∈ 𝓢(ℝ)`.

* `dist_identity`: for a bounded `C¹` symbol `u` with `∫ e^{-iωt}H(t)dt = iu'(ω)`, `H ∈ L¹`, the distribution
  `𝓕⁻¹u` satisfies `⟨𝓕⁻¹u, tφ⟩ = ∫ φH`;
* **`driftkernelv4_distribution_final`**: `K_D` is a tempered distribution, `tK_D = H_D`, and `K_D` is represented by
  `H_D(t)/t` away from zero.
-/

open Set Filter Topology MeasureTheory Complex SchwartzMap FourierTransform
open scoped Real

namespace ThermoBlowup.Actual

/-- The pairing of `𝓕⁻¹[u]` with a test function, `(2π)⁻¹∫ (∫ e^{iωt}φ(t)dt) u(ω)dω`. -/
noncomputable def invFourierPair {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (u : ℝ → G) (φ : ℝ → ℂ) : G :=
  ((2 * π)⁻¹ : ℝ) • ∫ ω : ℝ, (∫ t : ℝ, Complex.exp ((ω : ℂ) * (t : ℂ) * I) * φ t) • u ω

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- `∫ e^{i2πξt}φ(t)dt = 𝓕⁻φ(ξ)`. -/
lemma inner_eq_fourierInv (φ : ℝ → ℂ) (ξ : ℝ) :
    ∫ t : ℝ, Complex.exp (((2 * π * ξ : ℝ) : ℂ) * (t : ℂ) * I) * φ t = 𝓕⁻ φ ξ := by
  rw [Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast; ring

lemma invFourierPair_eq (u : ℝ → G) (φ : ℝ → ℂ) :
    invFourierPair u φ = ∫ ξ : ℝ, 𝓕⁻ φ ξ • u (2 * π * ξ) := by
  have h := Measure.integral_comp_mul_left (fun ω : ℝ => (∫ t : ℝ, Complex.exp ((ω : ℂ) * (t : ℂ) * I) * φ t) • u ω)
    (2 * π)
  rw [abs_of_pos (by positivity)] at h
  rw [invFourierPair, ← h]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [inner_eq_fourierInv]

/-- **`⟨𝓕⁻¹u, tφ⟩ = ∫ φH`** for a bounded `C¹` symbol `u` with `Ĥ = iu'`. -/
theorem dist_identity [CompleteSpace G] {u u' H : ℝ → G} {C : ℝ} (hu : ∀ ω, HasDerivAt u (u' ω) ω)
    (hub : ∀ ω, ‖u ω‖ ≤ C) (hH : Integrable H)
    (hHu : ∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • H t = I • u' ω) (φ : 𝓢(ℝ, ℂ)) :
    invFourierPair u (fun t => (t : ℂ) * φ t) = ∫ t : ℝ, φ t • H t := by
  rw [invFourierPair_eq]
  obtain ⟨g, hg⟩ : ∃ g : 𝓢(ℝ, ℂ), g = 𝓕⁻ φ := ⟨_, rfl⟩
  have hgφ : 𝓕 (g : ℝ → ℂ) = φ := by
    rw [← SchwartzMap.fourier_coe, hg, FourierTransform.fourier_fourierInv_eq]
  have hgc : ∀ ξ, g ξ = 𝓕⁻ (φ : ℝ → ℂ) ξ := fun ξ => by rw [hg, SchwartzMap.fourierInv_coe]
  have hφ1 : Integrable (fun t : ℝ => t • φ t) := by
    refine (φ.integrable_pow_mul volume 1).mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact (continuous_id.smul φ.continuous).aestronglyMeasurable
    · rw [norm_smul, pow_one]
  have hφ2 : Integrable (fun t : ℝ => (t : ℂ) * φ t) :=
    hφ1.congr (Eventually.of_forall fun t => by dsimp only; rw [Complex.real_smul])
  -- the derivative of `g = 𝓕⁻φ`
  have hgd : ∀ ξ, HasDerivAt g ((2 * π * I) * 𝓕⁻ (fun t : ℝ => (t : ℂ) * φ t) ξ) ξ := fun ξ => by
    have h1 := (Real.hasDerivAt_fourier φ.integrable hφ1 (-ξ)).scomp ξ (hasDerivAt_neg ξ)
    have h2 : 𝓕 (φ : ℝ → ℂ) ∘ (fun x : ℝ => -x) = g := by
      funext x; rw [hgc, Real.fourierInv_eq_fourier_neg]; rfl
    rw [h2] at h1
    refine h1.congr_deriv ?_
    rw [Real.fourierInv_eq_fourier_neg]
    have h3 : 𝓕 (fun x : ℝ => (-2 * π * I * x) • φ x) (-ξ) =
        (-(2 * π * I)) * 𝓕 (fun t : ℝ => (t : ℂ) * φ t) (-ξ) := by
      rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
    rw [h3, neg_smul, one_smul]; ring
  have hgd' : ∀ ξ, deriv g ξ = (2 * π * I) * 𝓕⁻ (fun t : ℝ => (t : ℂ) * φ t) ξ := fun ξ => (hgd ξ).deriv
  have hg'i : Integrable (deriv g) := (SchwartzMap.derivCLM ℝ ℂ g).integrable
  -- the symbol
  have hU : ∀ ξ : ℝ, HasDerivAt (fun ξ : ℝ => u (2 * π * ξ)) ((2 * π) • u' (2 * π * ξ)) ξ := fun ξ => by
    have h1 : HasDerivAt (fun ξ : ℝ => 2 * π * ξ) (2 * π) ξ := by simpa using (hasDerivAt_id ξ).const_mul (2 * π)
    exact (hu (2 * π * ξ)).scomp ξ h1
  have hUc : Continuous (fun ξ : ℝ => u (2 * π * ξ)) := continuous_iff_continuousAt.mpr fun ξ => (hU ξ).continuousAt
  have hF : ∀ ξ : ℝ, 𝓕 H ξ = I • u' (2 * π * ξ) := fun ξ => by
    rw [← hHu, Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; ring
  have hF' : ∀ ξ : ℝ, (2 * π) • u' (2 * π * ξ) = (-(2 * π * I) : ℂ) • 𝓕 H ξ := fun ξ => by
    rw [hF, smul_smul]
    have : (-(2 * π * I) : ℂ) * I = ((2 * π : ℝ) : ℂ) := by
      push_cast; linear_combination (-(2 * π : ℂ)) * Complex.I_mul_I
    rw [this]; exact (Complex.coe_smul _ _).symm
  have hFc : Continuous (𝓕 H) := by
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hH
  have hFb : ∀ ξ, ‖𝓕 H ξ‖ ≤ ∫ t, ‖H t‖ := fun ξ => by
    exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  -- integrability
  have i1 : Integrable (fun ξ => g ξ • ((2 * π) • u' (2 * π * ξ))) := by
    simp only [hF']
    refine (g.integrable.norm.mul_const (‖(-(2 * π * I) : ℂ)‖ * ∫ t, ‖H t‖)).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact (g.continuous.smul (hFc.const_smul _)).aestronglyMeasurable
    · rw [norm_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hFb ξ) (norm_nonneg _)) (norm_nonneg _)
  have i2 : Integrable (fun ξ => deriv g ξ • u (2 * π * ξ)) := by
    refine (hg'i.norm.mul_const C).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact hg'i.aestronglyMeasurable.smul hUc.aestronglyMeasurable
    · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hub _) (norm_nonneg _)
  have i3 : Integrable (fun ξ => g ξ • u (2 * π * ξ)) := by
    refine (g.integrable.norm.mul_const C).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact (g.continuous.smul hUc).aestronglyMeasurable
    · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hub _) (norm_nonneg _)
  have ibp := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] G →L[ℝ] G)) (u := g) (v := fun ξ : ℝ => u (2 * π * ξ))
    (u' := deriv g) (v' := fun ξ => (2 * π) • u' (2 * π * ξ)) (fun ξ _ => by rw [hgd' ξ]; exact hgd ξ)
    (fun ξ _ => hU ξ) i1 i2 i3
  simp only [ContinuousLinearMap.lsmul_apply] at ibp
  have hpi : (2 * π * I : ℂ) ≠ 0 := by
    have := Real.pi_ne_zero
    simp [this]
  have e1 : ∫ ξ : ℝ, 𝓕⁻ (fun t : ℝ => (t : ℂ) * φ t) ξ • u (2 * π * ξ) =
      (2 * π * I : ℂ)⁻¹ • ∫ ξ : ℝ, deriv g ξ • u (2 * π * ξ) := by
    rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [hgd', smul_smul, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  have e2 : ∫ ξ : ℝ, g ξ • ((2 * π) • u' (2 * π * ξ)) = (-(2 * π * I) : ℂ) • ∫ ξ : ℝ, g ξ • 𝓕 H ξ := by
    rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [hF', smul_comm]
  have e3 : ∫ ξ : ℝ, deriv g ξ • u (2 * π * ξ) = (2 * π * I : ℂ) • ∫ ξ : ℝ, g ξ • 𝓕 H ξ := by
    rw [← neg_eq_iff_eq_neg.mpr ibp, e2, neg_smul, neg_neg]
  rw [e1, e3, smul_smul, inv_mul_cancel₀ hpi, one_smul]
  have e4 : ∫ ξ : ℝ, 𝓕 (g : ℝ → ℂ) ξ • H ξ = ∫ x : ℝ, g x • 𝓕 H x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner g.integrable hH
  rw [← e4, hgφ]

lemma fourier_schwartz_integrable (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun ω : ℝ => ∫ t : ℝ, Complex.exp ((ω : ℂ) * (t : ℂ) * I) * φ t) := by
  have h1 : Integrable (fun ξ : ℝ => (𝓕⁻ φ : 𝓢(ℝ, ℂ)) ξ) := (𝓕⁻ φ : 𝓢(ℝ, ℂ)).integrable
  have h2 := h1.comp_mul_left' (show ((2 * π)⁻¹ : ℝ) ≠ 0 by positivity)
  refine h2.congr (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [SchwartzMap.fourierInv_coe, ← inner_eq_fourierInv]
  have : 2 * π * ((2 * π)⁻¹ * ω) = ω := by field_simp
  rw [this]

/-- The pairing with a bounded continuous symbol is a tempered distribution. -/
lemma invFourierPair_bound {u : ℝ → G} {C : ℝ} (hc : Continuous u) (hub : ∀ ω, ‖u ω‖ ≤ C) (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun ω : ℝ => (∫ t : ℝ, Complex.exp ((ω : ℂ) * (t : ℂ) * I) * φ t) • u ω) ∧
      ‖invFourierPair u φ‖ ≤ C * ∫ ω : ℝ, ‖∫ t : ℝ, Complex.exp ((ω : ℂ) * (t : ℂ) * I) * φ t‖ := by
  have h1 := fourier_schwartz_integrable φ
  have hb : ∀ ω : ℝ, ‖(∫ t : ℝ, Complex.exp ((ω : ℂ) * (t : ℂ) * I) * φ t) • u ω‖ ≤
      ‖∫ t : ℝ, Complex.exp ((ω : ℂ) * (t : ℂ) * I) * φ t‖ * C := fun ω => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hub ω) (norm_nonneg _)
  have hi := (h1.norm.mul_const C).mono' (h1.aestronglyMeasurable.smul hc.aestronglyMeasurable)
    (Eventually.of_forall hb)
  refine ⟨hi, ?_⟩
  have h2 : ‖∫ ω : ℝ, (∫ t : ℝ, Complex.exp ((ω : ℂ) * (t : ℂ) * I) * φ t) • u ω‖ ≤
      C * ∫ ω : ℝ, ‖∫ t : ℝ, Complex.exp ((ω : ℂ) * (t : ℂ) * I) * φ t‖ := by
    refine (norm_integral_le_of_norm_le (h1.norm.mul_const C) (Eventually.of_forall hb)).trans (le_of_eq ?_)
    rw [integral_mul_const, mul_comm]
  have h3 : ((2 * π)⁻¹ : ℝ) ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  rw [invFourierPair, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc ((2 * π)⁻¹ : ℝ) * ‖∫ ω : ℝ, (∫ t : ℝ, Complex.exp ((ω : ℂ) * (t : ℂ) * I) * φ t) • u ω‖
      ≤ 1 * ‖∫ ω : ℝ, (∫ t : ℝ, Complex.exp ((ω : ℂ) * (t : ℂ) * I) * φ t) • u ω‖ :=
        mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact h2

/-- Division of a test function by `t` away from the origin. -/
lemma exists_div_t {φ : ℝ → ℂ} (h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (h2 : HasCompactSupport φ) (h3 : (0 : ℝ) ∉ tsupport φ) :
    ∃ χ : 𝓢(ℝ, ℂ), ∀ t, χ t = (t : ℂ)⁻¹ * φ t := by
  have hc : HasCompactSupport (fun t : ℝ => (t : ℂ)⁻¹ * φ t) := h2.mul_left
  have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => (t : ℂ)⁻¹ * φ t) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ tsupport φ
    · have ht0 : (t : ℂ) ≠ 0 := by
        intro h; rw [Complex.ofReal_eq_zero] at h; exact h3 (h ▸ ht)
      exact (Complex.ofRealCLM.contDiff.contDiffAt.inv ht0).mul h1.contDiffAt
    · have h4 : (fun t : ℝ => (t : ℂ)⁻¹ * φ t) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds ht] with s hs
        rw [image_eq_zero_of_notMem_tsupport hs, mul_zero]
      exact contDiffAt_const.congr_of_eventuallyEq h4
  exact ⟨hc.toSchwartzMap hd, fun t => rfl⟩

/-- The distribution `𝓕⁻¹[F(i·)]` of a holomorphic symbol which is bounded on the imaginary axis. -/
theorem drift_core [CompleteSpace G] {F : ℂ → G} {H K : ℝ → G} {b C : ℝ} (hb : 0 < b)
    (hdiff : DifferentiableOn ℂ F {z : ℂ | |z.re| < b}) (hC : ∀ ω : ℝ, ‖F ((ω : ℂ) * I)‖ ≤ C) (hH : Integrable H)
    (hHf : ∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • H t = -(deriv F ((ω : ℂ) * I)))
    (hK : ∀ t : ℝ, t ≠ 0 → K t = (t : ℂ)⁻¹ • H t) :
    (∀ φ : 𝓢(ℝ, ℂ),
      Integrable (fun ω : ℝ => (∫ t : ℝ, Complex.exp ((ω : ℂ) * (t : ℂ) * I) * φ t) • F ((ω : ℂ) * I)) ∧
      ‖invFourierPair (fun ω : ℝ => F ((ω : ℂ) * I)) φ‖ ≤
        C * ∫ ω : ℝ, ‖∫ t : ℝ, Complex.exp ((ω : ℂ) * (t : ℂ) * I) * φ t‖) ∧
    (∀ φ : 𝓢(ℝ, ℂ), invFourierPair (fun ω : ℝ => F ((ω : ℂ) * I)) (fun t => (t : ℂ) * φ t) = ∫ t : ℝ, φ t • H t) ∧
    (∀ φ : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → (0 : ℝ) ∉ tsupport φ →
      invFourierPair (fun ω : ℝ => F ((ω : ℂ) * I)) φ = ∫ t : ℝ, φ t • K t) := by
  have hopen : IsOpen {z : ℂ | |z.re| < b} := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hmem : ∀ ω : ℝ, (ω : ℂ) * I ∈ {z : ℂ | |z.re| < b} := fun ω => by
    have h1 : ((ω : ℂ) * I).re = 0 := by simp
    simpa [h1] using hb
  have hu : ∀ ω : ℝ, HasDerivAt (fun ω : ℝ => F ((ω : ℂ) * I)) (I • deriv F ((ω : ℂ) * I)) ω := fun ω => by
    have h3 := (hdiff.differentiableAt (hopen.mem_nhds (hmem ω))).hasDerivAt
    have h4 : HasDerivAt (fun ω : ℝ => (ω : ℂ) * I) I ω := by
      simpa using ((hasDerivAt_id ω).ofReal_comp).mul_const I
    exact h3.scomp ω h4
  have hc : Continuous (fun ω : ℝ => F ((ω : ℂ) * I)) :=
    continuous_iff_continuousAt.mpr fun ω => (hu ω).continuousAt
  have hid : ∀ φ : 𝓢(ℝ, ℂ), invFourierPair (fun ω : ℝ => F ((ω : ℂ) * I)) (fun t => (t : ℂ) * φ t) =
      ∫ t : ℝ, φ t • H t := fun φ => by
    refine dist_identity hu hC hH (fun ω => ?_) φ
    rw [hHf, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  refine ⟨fun φ => invFourierPair_bound hc hC φ, hid, fun φ hφ1 hφ2 hφ3 => ?_⟩
  obtain ⟨χ, hχ⟩ := exists_div_t hφ1 hφ2 hφ3
  have h7 : φ = fun t : ℝ => (t : ℂ) * χ t := by
    funext t
    rw [hχ]
    by_cases ht : t = 0
    · rw [ht, image_eq_zero_of_notMem_tsupport hφ3]; simp
    · have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
      field_simp
  conv_lhs => rw [h7]
  rw [hid]
  have h8 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  refine integral_congr_ae ?_
  filter_upwards [h8] with t ht
  rw [hχ, hK t ht, smul_smul, mul_comm]

/-- **Theorem `driftkernelv4:theorem`, the distribution `K_D`** (paper lines 18985–19000). For the constructed family the
symbol `ω ↦ F_D(iω)` is bounded and continuous, so `⟨K_D, φ⟩ = (2π)⁻¹∫(∫e^{iωt}φ(t)dt)F_D(iω)dω` is a tempered
distribution; `tK_D` is represented by the Bochner integrable function `H_D`, and away from zero `K_D` is represented by
`H_D(t)/t`. The moment bounds are `driftkernelv4_theorem_actual`. -/
theorem driftkernelv4_distribution_final {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star → ∃ β₀ : ℝ, ∀ β ≥ β₀, ∃ C : ℝ,
      (∀ φ : 𝓢(ℝ, ℂ),
        Integrable (fun ω : ℝ => (∫ t : ℝ, Complex.exp ((ω : ℂ) * (t : ℂ) * I) * φ t) • FD K K' ν β ((ω : ℂ) * I)) ∧
        ‖invFourierPair (fun ω : ℝ => FD K K' ν β ((ω : ℂ) * I)) φ‖ ≤
          C * ∫ ω : ℝ, ‖∫ t : ℝ, Complex.exp ((ω : ℂ) * (t : ℂ) * I) * φ t‖) ∧
      Integrable (HD K K' ν β) ∧
      (∀ φ : 𝓢(ℝ, ℂ), invFourierPair (fun ω : ℝ => FD K K' ν β ((ω : ℂ) * I)) (fun t => (t : ℂ) * φ t) =
        ∫ t : ℝ, φ t • HD K K' ν β t) ∧
      (∀ φ : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → (0 : ℝ) ∉ tsupport φ →
        invFourierPair (fun ω : ℝ => FD K K' ν β ((ω : ℂ) * I)) φ = ∫ t : ℝ, φ t • KD K K' ν β t) := by
  obtain ⟨ε₁, hε₁, h1⟩ := driftkernelv4_multiplier_actual hF
  obtain ⟨ε₂, hε₂, h2⟩ := driftkernelv4_theorem_actual hF
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨_, _, KN, DN, β₁, hKN, h1'⟩ := h1 hL1 (hL2.trans_le (add_le_add le_rfl (min_le_left _ _)))
  obtain ⟨_, _, Kq, _, β₂, -, h2'⟩ := h2 (c := 1 / 2048) hL1 (hL2.trans_le (add_le_add le_rfl (min_le_right _ _)))
    (by norm_num) (by norm_num)
  refine ⟨max β₁ β₂, fun β hβ => ?_⟩
  obtain ⟨ha, hdiff, -, -, hlow, hhigh, -⟩ := h1' β ((le_max_left _ _).trans hβ)
  obtain ⟨_, hHi, -, hHf, -⟩ := h2' β ((le_max_right _ _).trans hβ)
  clear h1 h2 h1' h2'
  have hC : ∀ ω : ℝ, ‖FD K K' ν β ((ω : ℂ) * I)‖ ≤
      max (KN * (famA K K' ν β + 1) ^ DN * famP K K' ν β) (KN * (famA K K' ν β + 1) ^ DN) := fun ω => by
    have h4 : ((ω : ℂ) * I).re = 0 := by simp
    have h5 : |((ω : ℂ) * I).re| ≤ (1 / 1024 : ℝ) * famA K K' ν β := by
      rw [h4, abs_zero]; exact mul_nonneg (by norm_num) ha.le
    rcases le_total (famA K K' ν β + |((ω : ℂ) * I).im|) (7200 * famP K K' ν β ^ 2) with h6 | h6
    · exact (hlow _ h5 h6).trans (le_max_left _ _)
    · exact (hhigh _ h5 h6).trans (le_max_right _ _)
  obtain ⟨r1, r2, r3⟩ := drift_core (b := famA K K' ν β / 64) (K := KD K K' ν β) (div_pos ha (by norm_num)) hdiff hC hHi hHf
    (fun t ht => by rw [KD, ite_eq_right ht])
  exact ⟨_, r1, hHi, r2, r3⟩

end ThermoBlowup.Actual
