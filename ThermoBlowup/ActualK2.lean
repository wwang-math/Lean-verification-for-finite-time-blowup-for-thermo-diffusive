/-
Copyright (c) 2026. All rights reserved.

# Round 11 Track A (`ActualK2.lean`): Global `Uobs`/`PiCenY0` & `artificialv4:fullkernel`

This file provides:
1. Circle-integral helpers (`norm_cauchy_avg_le`) and canonical inverse-Fourier transfer lemmas
   (`isInvFourierCont_pointwise_of_ae`, `invFourierCont_transfer_bounds`,
   `isInvFourierCont_zeroAtZero`, `isInvFourierCont_smul`, `isInvFourierCont_smulRight`,
   `isInvFourierCont_prod`, `isInvFourierCont_causalExpConv`, `integrable_of_cont_and_inv_sq_tail`).
2. **Basis-free full artificial kernel assembly** (`fullArt_basis_free`): transfers rate-`P`
   reduced filtered kernels `(W_P, k_P, v_P)` and raw pin kernel `K_pinQ` to rate-`ϖ` full
   artificial kernels for `R_𝒜(z) = R_Q(z) + (z + a)⁻¹ Π_β` using only basis-free bounds on
   `C_χ = (PiCenY0 - (pinY0 ∘ PiCenY0) • FaY0) ∘ ι` and `C_pin = (pinY0 ∘ PiCenY0) ∘ ι`.
3. **Global `Uobs` & `PiCenY0` strip package** (`Uobs_PiCenY0_strip`), second-derivative
   integrability of `Actual.Mord` / `Actual.pinM` (`Mord_pinM_second_deriv_integrable`), and
   canonical `filteredkernelv4_canonical_actual` for `Actual.Kprep`, `Actual.Kburn`, `Actual.Kpin`.
4. **Headline Theorem `artificialv4_fullkernel_actual`** (Item 2, paper Corollary
   `artificialv4:fullkernel`, lines 17643–17663): unconditional constructed-family theorem for the
   named canonical full artificial kernels `Actual.KprepFull`, `Actual.KburnFull`, `Actual.KpinFull`
   at every admissible rate `ϖ` with `c₁ P ≤ ϖ ≤ c₂ P` and `2 a ≤ ϖ` (including `ϖ = P_b`).
-/
import ThermoBlowup.ActualK0
import ThermoBlowup.ActualK1
import ThermoBlowup.BurnRows6
import ThermoBlowup.Wave2_K4

open MeasureTheory Set Filter Topology Metric Complex ThermoBlowup.SpecChain
  ThermoBlowup.BurnRows ThermoBlowup.Wave2
open scoped Real ComplexConjugate

namespace ThermoBlowup.Actual

/-! ### Section 1: Circle Integral Helpers & `IsInvFourierCont` Transfer Tools -/

section Helpers

/-- Norm bound on the Cauchy average `(2πi)⁻¹ ∮_{|w|=r} f(w) dw` on a circle of radius `r > 0`. -/
lemma norm_cauchy_avg_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {r B : ℝ} (hr : 0 < r) (_hB : 0 ≤ B) {f : ℂ → E}
    (hbd : ∀ w ∈ sphere (0 : ℂ) r, ‖f w‖ ≤ B) :
    ‖((2 * (π : ℂ) * I)⁻¹ • ∮ w in C(0, r), f w)‖ ≤ r * B := by
  have h2pi : 0 < 2 * π := by positivity
  rw [norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hint : ‖∮ w in C(0, r), f w‖ ≤ 2 * π * r * B := by
    unfold circleIntegral
    have hpt : ∀ θ ∈ uIoc (0 : ℝ) (2 * π),
        ‖deriv (circleMap 0 r) θ • f (circleMap 0 r θ)‖ ≤ r * B := fun θ _ => by
      rw [deriv_circleMap, norm_smul, norm_mul, Complex.norm_I, mul_one]
      have hcm : ‖circleMap 0 r θ‖ = r := by
        simp [circleMap, abs_of_pos hr, Complex.norm_exp_ofReal_mul_I]
      rw [hcm]
      exact mul_le_mul_of_nonneg_left (hbd _ (circleMap_mem_sphere 0 hr.le θ)) hr.le
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [sub_zero, abs_of_pos h2pi] at h1
    linarith
  calc (2 * π)⁻¹ * ‖∮ w in C(0, r), f w‖
      ≤ (2 * π)⁻¹ * (2 * π * r * B) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = r * B := by field_simp [Real.pi_pos.ne']

/-- A continuous-off-zero kernel satisfying a pointwise weighted bound a.e. satisfies it for
EVERY `t ≠ 0`. -/
lemma isInvFourierCont_pointwise_of_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {M : ℝ → E} {K : ℝ → E} {b a B : ℝ}
    (hK : IsInvFourierCont M K)
    (hpt : ∀ᵐ t : ℝ ∂volume, t ≠ 0 → |t| * Real.exp (b * a * |t|) * ‖K t‖ ≤ B) :
    ∀ t : ℝ, t ≠ 0 → |t| * Real.exp (b * a * |t|) * ‖K t‖ ≤ B := by
  intro t₀ ht₀
  by_contra hgt
  push Not at hgt
  let g : ℝ → ℝ := fun t => |t| * Real.exp (b * a * |t|) * ‖K t‖
  have hg_cont : ContinuousOn g ({0}ᶜ : Set ℝ) :=
    ((continuous_abs.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).continuousOn).mul
      hK.2.1.norm
  have hopen : IsOpen ({t : ℝ | t ≠ 0} ∩ {t : ℝ | B < g t}) := by
    have h1 : IsOpen ({0}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
    have h2 := hg_cont.isOpen_inter_preimage h1 (isOpen_Ioi (a := B))
    have hset : ({0}ᶜ : Set ℝ) ∩ g ⁻¹' Ioi B = {t : ℝ | t ≠ 0} ∩ {t : ℝ | B < g t} := by
      ext t; simp
    rw [← hset]; exact h2
  have hmem : t₀ ∈ {t : ℝ | t ≠ 0} ∩ {t : ℝ | B < g t} := ⟨ht₀, hgt⟩
  have hpos : 0 < volume ({t : ℝ | t ≠ 0} ∩ {t : ℝ | B < g t}) :=
    hopen.measure_pos volume ⟨t₀, hmem⟩
  have hzero : volume ({t : ℝ | t ≠ 0} ∩ {t : ℝ | B < g t}) = 0 := by
    refine measure_mono_null (fun t ht => ?_) (ae_iff.mp hpt)
    change ¬ (t ≠ 0 → |t| * Real.exp (b * a * |t|) * ‖K t‖ ≤ B)
    push Not
    exact ⟨ht.1, ht.2⟩
  exact hpos.ne' hzero

/-- Transfer pointwise (`t ≠ 0`) and weighted moment (`q : ℕ`) bounds from any integrable inverse
Fourier kernel `K_raw` to the canonical representative `invFourierCont M` once `M` admits an
`IsInvFourierCont` kernel. -/
lemma invFourierCont_transfer_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {M : ℝ → E} {K_raw : ℝ → E} {b c a B_pt : ℝ} {B_mom : ℕ → ℝ}
    (hraw_int : Integrable K_raw volume)
    (hraw_ft : ∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • K_raw t = M ω)
    (hcont_ex : ∃ K0, IsInvFourierCont M K0)
    (hraw_pt : ∀ t : ℝ, t ≠ 0 → |t| * Real.exp (b * a * |t|) * ‖K_raw t‖ ≤ B_pt)
    (hraw_mom : ∀ q : ℕ,
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_raw t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_raw t‖ ≤ B_mom q) :
    IsInvFourierCont M (invFourierCont M) ∧
    (∀ t : ℝ, t ≠ 0 → |t| * Real.exp (b * a * |t|) * ‖invFourierCont M t‖ ≤ B_pt) ∧
    (∀ q : ℕ,
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖invFourierCont M t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖invFourierCont M t‖ ≤ B_mom q) := by
  have hK := invFourierCont_spec hcont_ex
  have hae : invFourierCont M =ᵐ[volume] K_raw := invFourierCont_ae_eq hcont_ex hraw_int hraw_ft
  refine ⟨hK, ?_, ?_⟩
  · refine isInvFourierCont_pointwise_of_ae hK ?_
    filter_upwards [hae] with t ht hne
    rw [ht]; exact hraw_pt t hne
  · intro q
    exact invFourierCont_moment_le hcont_ex hraw_int hraw_ft (hraw_mom q).1 (hraw_mom q).2

/-- Modifying an `IsInvFourierCont` candidate only at `0` (so it vanishes at `0`) preserves
integrability, off-zero continuity, and the Fourier transform. -/
lemma isInvFourierCont_of_cont_off_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {M : ℝ → E} {K : ℝ → E}
    (hK_int : Integrable K volume) (hK_cont : ContinuousOn K ({0}ᶜ : Set ℝ))
    (hK_ft : ∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • K t = M ω) :
    IsInvFourierCont M (fun t => if t = 0 then 0 else K t) := by
  have hae : (fun t : ℝ => if t = 0 then (0 : E) else K t) =ᵐ[volume] K := by
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with t ht; simp [ht]
  refine ⟨hK_int.congr hae.symm, ?_, by simp, fun ω => ?_⟩
  · refine hK_cont.congr fun t ht => ?_
    simp [show t ≠ 0 from ht]
  · rw [← hK_ft ω]
    refine integral_congr_ae ?_
    filter_upwards [hae] with t ht; rw [ht]

/-- Direct CLM post-composition on an explicit `IsInvFourierCont` kernel `K`. -/
lemma isInvFourierCont_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {M K : ℝ → E} (hK : IsInvFourierCont M K) :
    IsInvFourierCont (fun ω => L (M ω)) (fun t => L (K t)) := by
  have h := (invFourierCont_comp_clm L ⟨K, hK⟩).1
  rwa [invFourierCont_eq_of_spec hK] at h

/-- Direct sum of two explicit `IsInvFourierCont` kernels. -/
lemma isInvFourierCont_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {M₁ M₂ K₁ K₂ : ℝ → E} (h₁ : IsInvFourierCont M₁ K₁) (h₂ : IsInvFourierCont M₂ K₂) :
    IsInvFourierCont (fun ω => M₁ ω + M₂ ω) (fun t => K₁ t + K₂ t) := by
  have h := (invFourierCont_add ⟨K₁, h₁⟩ ⟨K₂, h₂⟩).1
  rwa [invFourierCont_eq_of_spec h₁, invFourierCont_eq_of_spec h₂] at h

/-- Direct difference of two explicit `IsInvFourierCont` kernels. -/
lemma isInvFourierCont_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {M₁ M₂ K₁ K₂ : ℝ → E} (h₁ : IsInvFourierCont M₁ K₁) (h₂ : IsInvFourierCont M₂ K₂) :
    IsInvFourierCont (fun ω => M₁ ω - M₂ ω) (fun t => K₁ t - K₂ t) := by
  have h := (invFourierCont_sub ⟨K₁, h₁⟩ ⟨K₂, h₂⟩).1
  rwa [invFourierCont_eq_of_spec h₁, invFourierCont_eq_of_spec h₂] at h

/-- Scalar multiple of an `IsInvFourierCont` kernel. -/
lemma isInvFourierCont_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {M : ℝ → E} {K : ℝ → E} (c : ℂ) (hK : IsInvFourierCont M K) :
    IsInvFourierCont (fun ω => c • M ω) (fun t => c • K t) :=
  isInvFourierCont_comp_clm (c • ContinuousLinearMap.id ℂ E) hK

/-- `smulRight v` applied to an `IsInvFourierCont` functional kernel. -/
lemma isInvFourierCont_smulRight {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {M : ℝ → U →L[ℂ] ℂ} {K : ℝ → U →L[ℂ] ℂ} (v : Y) (hK : IsInvFourierCont M K) :
    IsInvFourierCont (fun ω => (M ω).smulRight v) (fun t => (K t).smulRight v) :=
  isInvFourierCont_comp_clm ((ContinuousLinearMap.smulRightL ℂ U Y).flip v) hK

/-- Product `(K₁ t).prod (K₂ t)` of two `IsInvFourierCont` operator kernels. -/
lemma isInvFourierCont_prod {U E₁ E₂ : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    {M₁ : ℝ → U →L[ℂ] E₁} {K₁ : ℝ → U →L[ℂ] E₁}
    {M₂ : ℝ → U →L[ℂ] E₂} {K₂ : ℝ → U →L[ℂ] E₂}
    (h₁ : IsInvFourierCont M₁ K₁) (h₂ : IsInvFourierCont M₂ K₂) :
    IsInvFourierCont (fun ω => (M₁ ω).prod (M₂ ω)) (fun t => (K₁ t).prod (K₂ t)) := by
  have h1 := isInvFourierCont_comp_clm
    (ContinuousLinearMap.compL ℂ U E₁ (E₁ × E₂) (ContinuousLinearMap.inl ℂ E₁ E₂)) h₁
  have h2 := isInvFourierCont_comp_clm
    (ContinuousLinearMap.compL ℂ U E₂ (E₁ × E₂) (ContinuousLinearMap.inr ℂ E₁ E₂)) h₂
  have hsum := isInvFourierCont_add h1 h2
  have hMeq : (fun ω => ContinuousLinearMap.compL ℂ U E₁ (E₁ × E₂)
        (ContinuousLinearMap.inl ℂ E₁ E₂) (M₁ ω) +
      ContinuousLinearMap.compL ℂ U E₂ (E₁ × E₂)
        (ContinuousLinearMap.inr ℂ E₁ E₂) (M₂ ω)) =
      fun ω => (M₁ ω).prod (M₂ ω) := by
    funext ω; refine ContinuousLinearMap.ext fun u => Prod.ext (by simp) (by simp)
  have hKeq : (fun t => ContinuousLinearMap.compL ℂ U E₁ (E₁ × E₂)
        (ContinuousLinearMap.inl ℂ E₁ E₂) (K₁ t) +
      ContinuousLinearMap.compL ℂ U E₂ (E₁ × E₂)
        (ContinuousLinearMap.inr ℂ E₁ E₂) (K₂ t)) =
      fun t => (K₁ t).prod (K₂ t) := by
    funext t; refine ContinuousLinearMap.ext fun u => Prod.ext (by simp) (by simp)
  rwa [hMeq, hKeq] at hsum

/-- Causal exponential convolution `causalExpConv ϖ K` (zeroed at `0`) is `IsInvFourierCont` for
`ω ↦ (ϖ / (ω * I + ϖ)) • M ω`. -/
lemma isInvFourierCont_causalExpConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {ϖ : ℝ} (hϖ : 0 < ϖ) {M : ℝ → E} {K : ℝ → E}
    (hK : IsInvFourierCont M K) :
    IsInvFourierCont (fun ω : ℝ => ((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))) • M ω)
      (fun t : ℝ => if t = 0 then 0 else Wave2.causalExpConv ϖ K t) := by
  have hH_int : Integrable (Wave2.causalExpConv ϖ K) volume := by
    have h0_int : Integrable (fun s : ℝ => Real.exp ((0 : ℝ) * (0 : ℝ) * |s|) * ‖K s‖) volume := by
      simpa using hK.1.norm
    have hq_int : Integrable (fun s : ℝ => |s| ^ (0 : ℕ) * Real.exp ((0 : ℝ) * (0 : ℝ) * |s|) * ‖K s‖) volume := by
      simpa using hK.1.norm
    obtain ⟨hm, hi, -⟩ := Wave2.causal_exp_conv_moments (a := 0) (c := 0) (q := 0) hϖ
      (by norm_num) (by linarith) hK.1.aestronglyMeasurable h0_int hq_int le_rfl le_rfl
    refine (hi.congr (Eventually.of_forall fun t => by simp)).mono' hm (Eventually.of_forall fun t => le_rfl)
  have hH_cont : Continuous (Wave2.causalExpConv ϖ K) :=
    continuous_causalExpConv_raw hϖ hK.1
  refine isInvFourierCont_of_cont_off_zero hH_int hH_cont.continuousOn fun ω => ?_
  rw [Wave2.fourier_causalExpConv hϖ hK.1 ω, hK.2.2.2 ω]

/-- Any continuous function `f : ℝ → E` with an `O(|ω|⁻²)` tail for `|ω| ≥ R ≥ 1` is Bochner
integrable on `ℝ`. -/
lemma integrable_of_cont_and_inv_sq_tail {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) {R C : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C)
    (htail : ∀ ω : ℝ, R ≤ |ω| → ‖f ω‖ ≤ C / |ω| ^ 2) :
    Integrable f volume := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hf.continuousOn
  set K_tot : ℝ := max (max B₀ 0 * (1 + R ^ 2)) (2 * C)
  have hK_nn : 0 ≤ K_tot := le_trans (by positivity) (le_max_right _ _)
  refine (integrable_inv_one_add_sq.const_mul K_tot).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  have hden0 : 0 < 1 + ω ^ 2 := by positivity
  by_cases hle : |ω| ≤ R
  · have hmem : ω ∈ Icc (-R) R := abs_le.mp hle
    have h1 : ‖f ω‖ ≤ max B₀ 0 := (hB₀ ω hmem).trans (le_max_left _ _)
    have h2 : 1 + ω ^ 2 ≤ 1 + R ^ 2 := by
      have : ω ^ 2 ≤ R ^ 2 := by rw [← sq_abs ω]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      linarith
    have h3 : max B₀ 0 * (1 + ω ^ 2) ≤ K_tot :=
      (mul_le_mul_of_nonneg_left h2 (le_max_right B₀ 0)).trans (le_max_left _ _)
    calc ‖f ω‖ = (‖f ω‖ * (1 + ω ^ 2)) * (1 + ω ^ 2)⁻¹ := by field_simp [hden0.ne']
      _ ≤ (max B₀ 0 * (1 + ω ^ 2)) * (1 + ω ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hden0.le) (by positivity)
      _ ≤ K_tot * (1 + ω ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h3 (by positivity)
  · push Not at hle
    have h1 : 1 ≤ |ω| := hR.trans hle.le
    have h2 : 1 ≤ ω ^ 2 := by rw [← sq_abs ω]; exact one_le_pow₀ h1
    have h3 : 1 + ω ^ 2 ≤ 2 * ω ^ 2 := by linarith
    have h4 : ‖f ω‖ ≤ C / ω ^ 2 := by simpa [sq_abs] using htail ω hle.le
    have h5 : C / ω ^ 2 ≤ (2 * C) * (1 + ω ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hden0]
      nlinarith
    calc ‖f ω‖ ≤ C / ω ^ 2 := h4
      _ ≤ (2 * C) * (1 + ω ^ 2)⁻¹ := h5
      _ ≤ K_tot * (1 + ω ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Congruence of `toY0` in the input vector (avoids dependent `cases` on `pairFormDomain`). -/
lemma toY0_congr_vec {a P M : ℝ} {ha : 0 < a} {Pr : CoupledProfile} {hP0 : 0 < P}
    {u v : X2Space a} (huv : u = v)
    (hu : R10.pairFormDomain ha u) (hv : R10.pairFormDomain ha v) :
    toY0 (M := M) ha Pr hP0 u hu = toY0 (M := M) ha Pr hP0 v hv := by
  subst huv; rfl

end Helpers

/-! ### Section 2: Basis-Free Full Artificial Kernel Assembly (`fullArt_basis_free`) -/

section BasisFreeFullArt

variable {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

set_option maxHeartbeats 1200000 in
/-- **Basis-free full artificial filtered-triple kernel assembly**:
Given rate-`P` canonical reduced filtered kernels `(W_P, k_P, v_P)` obeying moment bounds scaled by
`M_q` (with `M_q 0 = 1` and `1 ≤ M_q q`), plus basis-free bounds `‖C_χ‖ ≤ N D_in` and
`‖C_pin‖ ≤ N D_pin` (with `D_pin ≤ D_in`) for the central projection split
`C_obs = C_χ + C_pin.smulRight Fa`, the canonical rate-`ϖ` full artificial filtered kernel
`invFourierCont M_triple_full` satisfies `IsInvFourierCont`, the `|t| e^{b a |t|}` pointwise
bound, and all `q`-th weighted moments for EVERY `ϖ` with `2 a ≤ ϖ` and `c₁ P ≤ ϖ ≤ c₂ P`. -/
theorem fullArt_triple_basis_free
    {a b c P ϖ c₁ c₂ N D_in D_pin : ℝ} {M_q : ℕ → ℝ}
    (ha : 1 ≤ a) (hP : 1 ≤ P) (hc : 0 < c) (hcb : c < b) (hb : b ≤ 1 / 4)
    (hc₁ : 0 < c₁) (hϖa : 2 * a ≤ ϖ) (hϖ1 : c₁ * P ≤ ϖ) (hϖ2 : ϖ ≤ c₂ * P)
    (hN : 1 ≤ N) (hD_in : 0 ≤ D_in) (hD_pin : 0 ≤ D_pin) (hD_pin_le : D_pin ≤ D_in)
    (hMq0 : M_q 0 = 1) (hMq1 : ∀ q, 1 ≤ M_q q)
    {Fa : Y} (hFa : ‖Fa‖ ≤ N * P)
    (C_χ : U →L[ℂ] Y) (C_pin : U →L[ℂ] ℂ)
    (hCχ : ‖C_χ‖ ≤ N * D_in) (hCpin : ‖C_pin‖ ≤ N * D_pin)
    (M_U : ℝ → U →L[ℂ] Y) (M_pinQ : ℝ → U →L[ℂ] ℂ)
    (W_P : ℝ → U →L[ℂ] Y) (k_P v_P : ℝ → U →L[ℂ] ℂ)
    (hW_cont : IsInvFourierCont (fun ω => M_U ω - (((P : ℂ) / ((ω : ℂ) * I + (P : ℂ))) • M_pinQ ω).smulRight Fa) W_P)
    (hk_cont : IsInvFourierCont (fun ω => ((P : ℂ) / ((ω : ℂ) * I + (P : ℂ))) • M_pinQ ω) k_P)
    (hv_cont : IsInvFourierCont (fun ω => (((ω : ℂ) * I) * (P : ℂ) / ((ω : ℂ) * I + (P : ℂ))) • M_pinQ ω) v_P)
    (hQ_mom : ∀ q : ℕ,
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖W_P t‖) volume ∧
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖k_P t‖) volume ∧
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖v_P t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖W_P t‖ ≤ N * (q.factorial : ℝ) * M_q q * D_in / a ^ q ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖k_P t‖ ≤ N * (q.factorial : ℝ) * M_q q * D_in / a ^ q ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖v_P t‖ ≤ N * (q.factorial : ℝ) * M_q q * D_in / a ^ q)
    (hQ_pt : ∀ t : ℝ, t ≠ 0 →
      |t| * Real.exp (b * a * |t|) * ‖W_P t‖ ≤ N * D_in ∧
      |t| * Real.exp (b * a * |t|) * ‖k_P t‖ ≤ N * D_in ∧
      |t| * Real.exp (b * a * |t|) * ‖v_P t‖ ≤ N * D_in) :
    let C_obs : U →L[ℂ] Y := C_χ + C_pin.smulRight Fa
    let M_pin_full : ℝ → U →L[ℂ] ℂ := fun ω => M_pinQ ω + ((ω : ℂ) * I + (a : ℂ))⁻¹ • C_pin
    let M_k_full : ℝ → U →L[ℂ] ℂ := fun ω => ((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))) • M_pin_full ω
    let M_v_full : ℝ → U →L[ℂ] ℂ := fun ω => (((ω : ℂ) * I) * (ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))) • M_pin_full ω
    let M_W_full : ℝ → U →L[ℂ] Y := fun ω =>
      (M_U ω + ((ω : ℂ) * I + (a : ℂ))⁻¹ • C_obs) - (M_k_full ω).smulRight Fa
    let M_triple_full : ℝ → U →L[ℂ] (Y × (ℂ × ℂ)) :=
      fun ω => (M_W_full ω).prod ((M_k_full ω).prod (M_v_full ω))
    IsInvFourierCont M_triple_full (invFourierCont M_triple_full) ∧
    (let C_p : ℝ := 4 + (c₂ + 1) + 8 * (1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) +
        (4 / 3) * (1 + 2 / c₁ + 16 / 3) + (2 / c₁) * (4 + 2 / c₁ + 4) + 12
      ∀ t : ℝ, t ≠ 0 →
        |t| * Real.exp (b * a * |t|) * ‖invFourierCont M_triple_full t‖ ≤
          C_p * (1 + a) * N ^ 2 * D_in) ∧
    (∀ q : ℕ,
      let C_m : ℝ := (3 + (c₂ + 1) + (2 : ℝ) ^ (q + 2) * (1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) +
          (1 + 2 / c₁ + 4) / (1 - c) ^ (q + 1) + (4 / c₁ + 4 + 4 / c₁)) * (q.factorial : ℝ) * M_q q
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖invFourierCont M_triple_full t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖invFourierCont M_triple_full t‖ ≤
        C_m * (1 + a) * N ^ 2 * D_in / a ^ q) := by
  intro C_obs M_pin_full M_k_full M_v_full M_W_full M_triple_full
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hϖ0 : 0 < ϖ := by linarith
  have hb0 : 0 < b := hc.trans hcb
  have h1c : 0 < 1 - c := by linarith
  have h1b : 3 / 4 ≤ 1 - b := by linarith
  have hϖ_sub_a : ϖ / 2 ≤ ϖ - a := by linarith
  have hϖ_sub_a_pos : 0 < ϖ - a := by linarith
  have hϖ_sub_ba : ϖ / 2 ≤ ϖ - b * a := by nlinarith
  have hϖ_sub_ca : ϖ / 2 ≤ ϖ - c * a := by nlinarith
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ (le_of_mul_le_mul_right (hϖ1.trans hϖ2) hP0)
  have hN2 : N ≤ N ^ 2 := le_self_pow₀ hN (by norm_num)
  have h1a : 1 ≤ 1 + a := by linarith
  let α : ℂ := ((ϖ - P : ℝ) : ℂ) / (P : ℂ)
  have hα_bd : ‖α‖ ≤ c₂ + 1 := by
    simp only [α, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0]
    rw [div_le_iff₀ hP0, abs_le]
    constructor <;> nlinarith
  have hα_div_ϖ : ‖α / (ϖ : ℂ)‖ ≤ (c₂ + 1) / (c₁ * P) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hϖ0]
    exact div_le_div₀ (by positivity) hα_bd (by positivity) hϖ1
  have hα_div_ϖ_le : ‖α / (ϖ : ℂ)‖ ≤ (c₂ + 1) / c₁ :=
    hα_div_ϖ.trans (div_le_div_of_nonneg_left (by positivity) hc₁ (le_mul_of_one_le_right hc₁.le hP))
  have hαF_div_ϖ : ‖α / (ϖ : ℂ)‖ * ‖Fa‖ ≤ ((c₂ + 1) / c₁) * N := by
    calc ‖α / (ϖ : ℂ)‖ * ‖Fa‖ ≤ ((c₂ + 1) / (c₁ * P)) * (N * P) :=
          mul_le_mul hα_div_ϖ hFa (norm_nonneg _) (by positivity)
      _ = ((c₂ + 1) / c₁) * N := by field_simp [hP0.ne']
  let Hv : ℝ → U →L[ℂ] ℂ := fun t => if t = 0 then 0 else Wave2.causalExpConv ϖ v_P t
  have hHv_cont : IsInvFourierCont
      (fun ω => ((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))) •
        ((((ω : ℂ) * I) * (P : ℂ) / ((ω : ℂ) * I + (P : ℂ))) • M_pinQ ω)) Hv :=
    isInvFourierCont_causalExpConv hϖ0 hv_cont
  let Δk : ℝ → U →L[ℂ] ℂ := fun t => (α / (ϖ : ℂ)) • Hv t
  let Δv : ℝ → U →L[ℂ] ℂ := fun t => α • (v_P t - Hv t)
  let ΔW : ℝ → U →L[ℂ] Y := fun t => -((Δk t).smulRight Fa)
  let E_a_C : (U →L[ℂ] ℂ) → ℝ → (U →L[ℂ] ℂ) :=
    fun v t => if 0 < t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • v else 0
  let E_ϖ_C : (U →L[ℂ] ℂ) → ℝ → (U →L[ℂ] ℂ) :=
    fun v t => if 0 < t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) • v else 0
  let E_a_Y : (U →L[ℂ] Y) → ℝ → (U →L[ℂ] Y) :=
    fun v t => if 0 < t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • v else 0
  let E_ϖ_Y : (U →L[ℂ] Y) → ℝ → (U →L[ℂ] Y) :=
    fun v t => if 0 < t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) • v else 0
  let r_wa : ℂ := ((ϖ / (ϖ - a) : ℝ) : ℂ)
  let r_aa : ℂ := ((a / (ϖ - a) : ℝ) : ℂ)
  let k_cen : ℝ → U →L[ℂ] ℂ := fun t => r_wa • (E_a_C C_pin t - E_ϖ_C C_pin t)
  let v_cen : ℝ → U →L[ℂ] ℂ := fun t =>
    ((ϖ : ℂ) * r_wa) • E_ϖ_C C_pin t - ((a : ℂ) * r_wa) • E_a_C C_pin t
  let W_cen : ℝ → U →L[ℂ] Y := fun t =>
    E_a_Y C_χ t + (r_wa • E_ϖ_Y (C_pin.smulRight Fa) t - r_aa • E_a_Y (C_pin.smulRight Fa) t)
  let K_W : ℝ → U →L[ℂ] Y := fun t => W_P t + ΔW t + W_cen t
  let K_k : ℝ → U →L[ℂ] ℂ := fun t => k_P t + Δk t + k_cen t
  let K_v : ℝ → U →L[ℂ] ℂ := fun t => v_P t + Δv t + v_cen t
  let K_tr : ℝ → U →L[ℂ] (Y × (ℂ × ℂ)) := fun t => (K_W t).prod ((K_k t).prod (K_v t))
  have hKk_cont : IsInvFourierCont M_k_full K_k := by
    have hΔk_c := isInvFourierCont_smul (α / (ϖ : ℂ)) hHv_cont
    have hkcen_c := isInvFourierCont_smul r_wa
      (isInvFourierCont_sub (isInvFourierCont_causalExp ha0 C_pin) (isInvFourierCont_causalExp hϖ0 C_pin))
    have hsum := isInvFourierCont_add (isInvFourierCont_add hk_cont hΔk_c) hkcen_c
    have hMeq : (fun ω : ℝ =>
        ((P : ℂ) / ((ω : ℂ) * I + (P : ℂ))) • M_pinQ ω +
          (α / (ϖ : ℂ)) • (((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))) •
            ((((ω : ℂ) * I) * (P : ℂ) / ((ω : ℂ) * I + (P : ℂ))) • M_pinQ ω)) +
          r_wa • ((((ω : ℂ) * I + (a : ℂ))⁻¹ • C_pin) - (((ω : ℂ) * I + (ϖ : ℂ))⁻¹ • C_pin))) =
        M_k_full := by
      funext ω
      have hneP : (ω : ℂ) * I + (P : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith
      have hneϖ : (ω : ℂ) * I + (ϖ : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith
      have hnea : (ω : ℂ) * I + (a : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith
      have hne_sub : (ϖ : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast hϖ_sub_a_pos.ne'
      have hPne : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP0.ne'
      have hϖne : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ0.ne'
      simp only [M_k_full, M_pin_full, smul_add, smul_sub, smul_smul, α, r_wa]
      rw [← add_smul _ _ (M_pinQ ω), ← sub_smul _ _ C_pin]
      congr 1
      · congr 1; push_cast; field_simp [hneP, hneϖ, hPne, hϖne]; ring
      · congr 1; push_cast; field_simp [hneϖ, hnea, hne_sub]; ring
    rwa [hMeq] at hsum
  have hKv_cont : IsInvFourierCont M_v_full K_v := by
    have hΔv_c := isInvFourierCont_smul α (isInvFourierCont_sub hv_cont hHv_cont)
    have hvcen_c := isInvFourierCont_sub
      (isInvFourierCont_smul ((ϖ : ℂ) * r_wa) (isInvFourierCont_causalExp hϖ0 C_pin))
      (isInvFourierCont_smul ((a : ℂ) * r_wa) (isInvFourierCont_causalExp ha0 C_pin))
    have hsum := isInvFourierCont_add (isInvFourierCont_add hv_cont hΔv_c) hvcen_c
    have hMeq : (fun ω : ℝ =>
        ((((ω : ℂ) * I) * (P : ℂ) / ((ω : ℂ) * I + (P : ℂ))) • M_pinQ ω +
          α • (((((ω : ℂ) * I) * (P : ℂ) / ((ω : ℂ) * I + (P : ℂ))) • M_pinQ ω) -
            (((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))) •
              ((((ω : ℂ) * I) * (P : ℂ) / ((ω : ℂ) * I + (P : ℂ))) • M_pinQ ω)))) +
          ((((ϖ : ℂ) * r_wa) • (((ω : ℂ) * I + (ϖ : ℂ))⁻¹ • C_pin)) -
            (((a : ℂ) * r_wa) • (((ω : ℂ) * I + (a : ℂ))⁻¹ • C_pin)))) =
        M_v_full := by
      funext ω
      have hneP : (ω : ℂ) * I + (P : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith
      have hneϖ : (ω : ℂ) * I + (ϖ : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith
      have hnea : (ω : ℂ) * I + (a : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith
      have hne_sub : (ϖ : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast hϖ_sub_a_pos.ne'
      have hPne : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP0.ne'
      simp only [M_v_full, M_pin_full, smul_add, smul_sub, smul_smul, α, r_wa]
      rw [← sub_smul _ _ (M_pinQ ω), ← add_smul _ _ (M_pinQ ω), ← sub_smul _ _ C_pin]
      congr 1
      · congr 1; push_cast; field_simp [hneP, hneϖ, hPne]; ring
      · congr 1; push_cast; field_simp [hneϖ, hnea, hne_sub]; ring
    rwa [hMeq] at hsum
  have hKW_cont : IsInvFourierCont M_W_full K_W := by
    have hΔW_c : IsInvFourierCont
        (fun ω => -(((α / (ϖ : ℂ)) • (((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))) •
          ((((ω : ℂ) * I) * (P : ℂ) / ((ω : ℂ) * I + (P : ℂ))) • M_pinQ ω))).smulRight Fa)) ΔW :=
      isInvFourierCont_smul (-1 : ℂ) (isInvFourierCont_smulRight Fa (isInvFourierCont_smul (α / (ϖ : ℂ)) hHv_cont))
        |> fun h => by simpa only [neg_one_smul] using h
    have hWcen_c := isInvFourierCont_add (isInvFourierCont_causalExp ha0 C_χ)
      (isInvFourierCont_sub
        (isInvFourierCont_smul r_wa (isInvFourierCont_causalExp hϖ0 (C_pin.smulRight Fa)))
        (isInvFourierCont_smul r_aa (isInvFourierCont_causalExp ha0 (C_pin.smulRight Fa))))
    have hsum := isInvFourierCont_add (isInvFourierCont_add hW_cont hΔW_c) hWcen_c
    have hMeq : (fun ω : ℝ =>
        (M_U ω - (((P : ℂ) / ((ω : ℂ) * I + (P : ℂ))) • M_pinQ ω).smulRight Fa +
          -(((α / (ϖ : ℂ)) • (((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))) •
            ((((ω : ℂ) * I) * (P : ℂ) / ((ω : ℂ) * I + (P : ℂ))) • M_pinQ ω))).smulRight Fa)) +
          (((ω : ℂ) * I + (a : ℂ))⁻¹ • C_χ +
            (r_wa • (((ω : ℂ) * I + (ϖ : ℂ))⁻¹ • C_pin.smulRight Fa) -
             r_aa • (((ω : ℂ) * I + (a : ℂ))⁻¹ • C_pin.smulRight Fa)))) =
        M_W_full := by
      funext ω
      have hneP : (ω : ℂ) * I + (P : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith
      have hneϖ : (ω : ℂ) * I + (ϖ : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith
      have hnea : (ω : ℂ) * I + (a : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith
      have hne_sub : (ϖ : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast hϖ_sub_a_pos.ne'
      have hPne : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP0.ne'
      have hϖne : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ0.ne'
      refine ContinuousLinearMap.ext fun u => ?_
      simp only [M_W_full, M_k_full, M_pin_full, C_obs, sub_apply,
        add_apply, neg_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
      have h1 : (P : ℂ) / ((ω : ℂ) * I + (P : ℂ)) +
          α / (ϖ : ℂ) * ((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ)) *
            (((ω : ℂ) * I) * (P : ℂ) / ((ω : ℂ) * I + (P : ℂ)))) =
          (ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ)) := by
        simp only [α]; push_cast; field_simp [hneP, hneϖ, hPne, hϖne]; ring
      have h2 : r_wa * ((ω : ℂ) * I + (ϖ : ℂ))⁻¹ - r_aa * ((ω : ℂ) * I + (a : ℂ))⁻¹ =
          ((ω : ℂ) * I + (a : ℂ))⁻¹ -
            (ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ)) * ((ω : ℂ) * I + (a : ℂ))⁻¹ := by
        simp only [r_wa, r_aa]; push_cast; field_simp [hneϖ, hnea, hne_sub]; ring
      simp only [smul_add, smul_smul]
      have hscalar :
          -((P : ℂ) / ((ω : ℂ) * I + (P : ℂ)) * M_pinQ ω u) +
          -(α / (ϖ : ℂ) * ((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ)) *
            (((ω : ℂ) * I) * (P : ℂ) / ((ω : ℂ) * I + (P : ℂ)) * M_pinQ ω u))) +
          (r_wa * (((ω : ℂ) * I + (ϖ : ℂ))⁻¹ * C_pin u) -
            r_aa * (((ω : ℂ) * I + (a : ℂ))⁻¹ * C_pin u)) =
          ((ω : ℂ) * I + (a : ℂ))⁻¹ * C_pin u -
          (ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ)) *
            (M_pinQ ω u + ((ω : ℂ) * I + (a : ℂ))⁻¹ * C_pin u) := by
        linear_combination -(M_pinQ ω u) * h1 + (C_pin u) * h2
      have hvec :
          -(((P : ℂ) / ((ω : ℂ) * I + (P : ℂ)) * M_pinQ ω u) • Fa) +
          -((α / (ϖ : ℂ) * ((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ)) *
            (((ω : ℂ) * I) * (P : ℂ) / ((ω : ℂ) * I + (P : ℂ)) * M_pinQ ω u))) • Fa) +
          ((r_wa * (((ω : ℂ) * I + (ϖ : ℂ))⁻¹ * C_pin u)) • Fa -
            (r_aa * (((ω : ℂ) * I + (a : ℂ))⁻¹ * C_pin u)) • Fa) =
          (((ω : ℂ) * I + (a : ℂ))⁻¹ * C_pin u) • Fa -
          ((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ)) *
            (M_pinQ ω u + ((ω : ℂ) * I + (a : ℂ))⁻¹ * C_pin u)) • Fa := by
        rw [← neg_smul, ← neg_smul, ← sub_smul, ← add_smul, ← add_smul, ← sub_smul, hscalar]
      calc M_U ω u - ((P : ℂ) / ((ω : ℂ) * I + (P : ℂ)) * M_pinQ ω u) • Fa +
              -((α / (ϖ : ℂ) * ((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ)) *
                (((ω : ℂ) * I) * (P : ℂ) / ((ω : ℂ) * I + (P : ℂ)) * M_pinQ ω u))) • Fa) +
              (((ω : ℂ) * I + (a : ℂ))⁻¹ • C_χ u +
                ((r_wa * (((ω : ℂ) * I + (ϖ : ℂ))⁻¹ * C_pin u)) • Fa -
                  (r_aa * (((ω : ℂ) * I + (a : ℂ))⁻¹ * C_pin u)) • Fa))
          = M_U ω u + ((ω : ℂ) * I + (a : ℂ))⁻¹ • C_χ u +
              (-(((P : ℂ) / ((ω : ℂ) * I + (P : ℂ)) * M_pinQ ω u) • Fa) +
                -((α / (ϖ : ℂ) * ((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ)) *
                  (((ω : ℂ) * I) * (P : ℂ) / ((ω : ℂ) * I + (P : ℂ)) * M_pinQ ω u))) • Fa) +
                ((r_wa * (((ω : ℂ) * I + (ϖ : ℂ))⁻¹ * C_pin u)) • Fa -
                  (r_aa * (((ω : ℂ) * I + (a : ℂ))⁻¹ * C_pin u)) • Fa)) := by abel
        _ = M_U ω u + ((ω : ℂ) * I + (a : ℂ))⁻¹ • C_χ u +
              ((((ω : ℂ) * I + (a : ℂ))⁻¹ * C_pin u) • Fa -
                ((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ)) *
                  (M_pinQ ω u + ((ω : ℂ) * I + (a : ℂ))⁻¹ * C_pin u)) • Fa) := by rw [hvec]
        _ = M_U ω u + (((ω : ℂ) * I + (a : ℂ))⁻¹ • C_χ u +
              (((ω : ℂ) * I + (a : ℂ))⁻¹ * C_pin u) • Fa) -
              ((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ)) *
                (M_pinQ ω u + ((ω : ℂ) * I + (a : ℂ))⁻¹ * C_pin u)) • Fa := by abel
    rwa [hMeq] at hsum
  have hKtr_cont : IsInvFourierCont M_triple_full K_tr :=
    isInvFourierCont_prod hKW_cont (isInvFourierCont_prod hKk_cont hKv_cont)
  have htr_eq : invFourierCont M_triple_full = K_tr :=
    invFourierCont_eq_of_spec hKtr_cont
  have hHv_mom : ∀ q : ℕ,
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖Hv t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Hv t‖ ≤
        (2 : ℝ) ^ (q + 2) * N * (q.factorial : ℝ) * M_q q * D_in / a ^ q := by
    intro q
    have h0 := hQ_mom 0
    have hq := hQ_mom q
    have h0_int : Integrable (fun s : ℝ => Real.exp (c * a * |s|) * ‖v_P s‖) volume := by
      simpa [pow_zero, one_mul] using h0.2.2.1
    have h0_le : ∫ s : ℝ, Real.exp (c * a * |s|) * ‖v_P s‖ ≤ N * D_in := by
      simpa [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, hMq0, mul_one, div_one] using h0.2.2.2.2.2
    obtain ⟨_, hi, hle⟩ := Wave2.causal_exp_conv_moments hϖ0 (by positivity) (by nlinarith)
      hv_cont.1.aestronglyMeasurable h0_int hq.2.2.1 h0_le hq.2.2.2.2.2
    have hae_Hv : (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖Hv t‖) =ᵐ[volume]
        fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖Wave2.causalExpConv ϖ v_P t‖ := by
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne] with t ht; simp [Hv, ht]
    refine ⟨hi.congr hae_Hv.symm, ?_⟩
    rw [integral_congr_ae hae_Hv]
    have hpow : (2 / ϖ) ^ q ≤ 1 / a ^ q := by
      have h1 : 2 / ϖ ≤ 1 / a := by rw [div_le_div_iff₀ hϖ0 ha0]; linarith
      calc (2 / ϖ) ^ q ≤ (1 / a) ^ q := pow_le_pow_left₀ (by positivity) h1 q
        _ = 1 / a ^ q := by rw [div_pow, one_pow]
    have hMq_pos : 0 ≤ M_q q := le_trans zero_le_one (hMq1 q)
    calc ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Wave2.causalExpConv ϖ v_P t‖
        ≤ (2 : ℝ) ^ (q + 1) * (N * (q.factorial : ℝ) * M_q q * D_in / a ^ q +
            (2 / ϖ) ^ q * (q.factorial : ℝ) * (N * D_in)) := hle
      _ ≤ (2 : ℝ) ^ (q + 1) * (N * (q.factorial : ℝ) * M_q q * D_in / a ^ q +
            (1 / a ^ q) * (q.factorial : ℝ) * (N * D_in) * M_q q) := by
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
          have hstep : (2 / ϖ) ^ q * (q.factorial : ℝ) * (N * D_in) ≤
              (1 / a ^ q) * (q.factorial : ℝ) * (N * D_in) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (q.factorial : ℝ)))
              (by positivity : 0 ≤ N * D_in)
          exact hstep.trans (le_mul_of_one_le_right (by positivity) (hMq1 q))
      _ = (2 : ℝ) ^ (q + 2) * N * (q.factorial : ℝ) * M_q q * D_in / a ^ q := by
          rw [pow_succ (2 : ℝ) (q + 1)]; ring
  have hv_L1 : ∫ t : ℝ, ‖v_P t‖ ≤ N * D_in := by
    have h0 := hQ_mom 0
    have h0_int : Integrable (fun s : ℝ => Real.exp (c * a * |s|) * ‖v_P s‖) volume := by
      simpa [pow_zero, one_mul] using h0.2.2.1
    have h0_le : ∫ s : ℝ, Real.exp (c * a * |s|) * ‖v_P s‖ ≤ N * D_in := by
      simpa [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, hMq0, mul_one, div_one] using h0.2.2.2.2.2
    exact (integral_mono hv_cont.1.norm h0_int fun s =>
      le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))).trans h0_le
  have hHv_pt : ∀ t : ℝ, t ≠ 0 →
      |t| * Real.exp (b * a * |t|) * ‖Hv t‖ ≤ 8 * N * D_in := fun t ht => by
    simp only [Hv, ht, ↓reduceIte]
    have h := Wave2.causal_exp_conv_pointwise hϖ0 (by positivity) (by nlinarith)
      (by positivity : 0 ≤ N * D_in) hv_cont.1 hv_L1 (fun s hs => (hQ_pt s hs).2.2) ht
    linarith
  have hrwa_le : ‖r_wa‖ ≤ 2 := by
    simp only [r_wa, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hϖ0 hϖ_sub_a_pos)]
    rw [div_le_iff₀ hϖ_sub_a_pos]; linarith
  have hraa_le : ‖r_aa‖ ≤ 2 * a / (c₁ * P) := by
    simp only [r_aa, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos ha0 hϖ_sub_a_pos)]
    calc a / (ϖ - a) ≤ a / (ϖ / 2) := div_le_div_of_nonneg_left ha0.le (by positivity) hϖ_sub_a
      _ = 2 * a / ϖ := by ring
      _ ≤ 2 * a / (c₁ * P) := div_le_div_of_nonneg_left (by positivity) (by positivity) hϖ1
  have hCFa_le : ‖C_pin.smulRight Fa‖ ≤ N ^ 2 * P * D_in := by
    have h1 : ‖C_pin.smulRight Fa‖ ≤ ‖C_pin‖ * ‖Fa‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      change ‖C_pin u • Fa‖ ≤ ‖C_pin‖ * ‖Fa‖ * ‖u‖
      rw [norm_smul]
      calc ‖C_pin u‖ * ‖Fa‖ ≤ (‖C_pin‖ * ‖u‖) * ‖Fa‖ :=
            mul_le_mul_of_nonneg_right (C_pin.le_opNorm u) (norm_nonneg _)
        _ = ‖C_pin‖ * ‖Fa‖ * ‖u‖ := by ring
    calc ‖C_pin.smulRight Fa‖ ≤ ‖C_pin‖ * ‖Fa‖ := h1
      _ ≤ (N * D_pin) * (N * P) := mul_le_mul hCpin hFa (norm_nonneg _) (by positivity)
      _ ≤ (N * D_in) * (N * P) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD_pin_le (by positivity)) (by positivity)
      _ = N ^ 2 * P * D_in := by ring
  have hCpin_in : ‖C_pin‖ ≤ N * D_in :=
    hCpin.trans (mul_le_mul_of_nonneg_left hD_pin_le (by positivity))
  have hcen_pt_pos : ∀ t : ℝ, 0 < t →
      ‖W_cen t‖ ≤ ((1 + 2 / c₁) * (1 + a) * N ^ 2 * D_in) * Real.exp (-(a * t)) +
        (2 * N ^ 2 * P * D_in) * Real.exp (-(ϖ * t)) ∧
      ‖k_cen t‖ ≤ (2 * N * D_in) * Real.exp (-(a * t)) + (2 * N * D_in) * Real.exp (-(ϖ * t)) ∧
      ‖v_cen t‖ ≤ (2 * a * N * D_in) * Real.exp (-(a * t)) +
        (2 * ϖ * N * D_in) * Real.exp (-(ϖ * t)) := by
    intro t ht
    have hE_Y : ∀ (r : ℝ) (v : U →L[ℂ] Y),
        ‖if 0 < t then ((Real.exp (-(r * t)) : ℝ) : ℂ) • v else 0‖ =
          Real.exp (-(r * t)) * ‖v‖ := fun r v => by
      simp only [ht, ↓reduceIte, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
    have hE_C : ∀ (r : ℝ) (v : U →L[ℂ] ℂ),
        ‖if 0 < t then ((Real.exp (-(r * t)) : ℝ) : ℂ) • v else 0‖ =
          Real.exp (-(r * t)) * ‖v‖ := fun r v => by
      simp only [ht, ↓reduceIte, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [W_cen, E_a_Y, E_ϖ_Y]
      have htri : ‖(if 0 < t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • C_χ else 0) +
          (r_wa • (if 0 < t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) • C_pin.smulRight Fa else 0) -
           r_aa • (if 0 < t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • C_pin.smulRight Fa else 0))‖ ≤
          Real.exp (-(a * t)) * ‖C_χ‖ +
          ‖r_wa‖ * (Real.exp (-(ϖ * t)) * ‖C_pin.smulRight Fa‖) +
          ‖r_aa‖ * (Real.exp (-(a * t)) * ‖C_pin.smulRight Fa‖) := by
        have h1 := (norm_add_le (if 0 < t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • C_χ else 0)
            (r_wa • (if 0 < t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) • C_pin.smulRight Fa else 0) -
             r_aa • (if 0 < t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • C_pin.smulRight Fa else 0))).trans
          (add_le_add le_rfl (norm_sub_le
            (r_wa • (if 0 < t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) • C_pin.smulRight Fa else 0))
            (r_aa • (if 0 < t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • C_pin.smulRight Fa else 0))))
        rw [norm_smul, norm_smul, hE_Y, hE_Y, hE_Y] at h1
        linarith
      have h1 : ‖C_χ‖ ≤ (1 + a) * N ^ 2 * D_in := by
        calc ‖C_χ‖ ≤ N * D_in := hCχ
          _ ≤ N ^ 2 * D_in := mul_le_mul_of_nonneg_right hN2 hD_in
          _ ≤ (1 + a) * (N ^ 2 * D_in) := le_mul_of_one_le_left (by positivity) h1a
          _ = (1 + a) * N ^ 2 * D_in := by ring
      have h2 : ‖r_aa‖ * ‖C_pin.smulRight Fa‖ ≤ (2 / c₁) * (1 + a) * N ^ 2 * D_in := by
        calc ‖r_aa‖ * ‖C_pin.smulRight Fa‖
            ≤ (2 * a / (c₁ * P)) * (N ^ 2 * P * D_in) :=
              mul_le_mul hraa_le hCFa_le (norm_nonneg _) (by positivity)
          _ = a * ((2 / c₁) * N ^ 2 * D_in) := by field_simp [hP0.ne']
          _ ≤ (1 + a) * ((2 / c₁) * N ^ 2 * D_in) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (2 / c₁) * (1 + a) * N ^ 2 * D_in := by ring
      have h3 : ‖r_wa‖ * ‖C_pin.smulRight Fa‖ ≤ 2 * N ^ 2 * P * D_in := by
        calc ‖r_wa‖ * ‖C_pin.smulRight Fa‖ ≤ 2 * (N ^ 2 * P * D_in) :=
              mul_le_mul hrwa_le hCFa_le (norm_nonneg _) (by norm_num)
          _ = 2 * N ^ 2 * P * D_in := by ring
      have h4 : Real.exp (-(a * t)) * ‖C_χ‖ + ‖r_aa‖ * (Real.exp (-(a * t)) * ‖C_pin.smulRight Fa‖) ≤
          ((1 + 2 / c₁) * (1 + a) * N ^ 2 * D_in) * Real.exp (-(a * t)) := by
        calc Real.exp (-(a * t)) * ‖C_χ‖ + ‖r_aa‖ * (Real.exp (-(a * t)) * ‖C_pin.smulRight Fa‖)
            = (‖C_χ‖ + ‖r_aa‖ * ‖C_pin.smulRight Fa‖) * Real.exp (-(a * t)) := by ring
          _ ≤ ((1 + a) * N ^ 2 * D_in + (2 / c₁) * (1 + a) * N ^ 2 * D_in) * Real.exp (-(a * t)) :=
              mul_le_mul_of_nonneg_right (add_le_add h1 h2) (Real.exp_pos _).le
          _ = ((1 + 2 / c₁) * (1 + a) * N ^ 2 * D_in) * Real.exp (-(a * t)) := by ring
      have h5 : ‖r_wa‖ * (Real.exp (-(ϖ * t)) * ‖C_pin.smulRight Fa‖) ≤
          (2 * N ^ 2 * P * D_in) * Real.exp (-(ϖ * t)) := by
        calc ‖r_wa‖ * (Real.exp (-(ϖ * t)) * ‖C_pin.smulRight Fa‖)
            = (‖r_wa‖ * ‖C_pin.smulRight Fa‖) * Real.exp (-(ϖ * t)) := by ring
          _ ≤ (2 * N ^ 2 * P * D_in) * Real.exp (-(ϖ * t)) :=
              mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      linarith
    · dsimp only [k_cen, E_a_C, E_ϖ_C]; rw [norm_smul]
      have h1 : ‖(if 0 < t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • C_pin else 0) -
          (if 0 < t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) • C_pin else 0)‖ ≤
          Real.exp (-(a * t)) * ‖C_pin‖ + Real.exp (-(ϖ * t)) * ‖C_pin‖ :=
        (norm_sub_le _ _).trans_eq (by rw [hE_C a C_pin, hE_C ϖ C_pin])
      calc ‖r_wa‖ * ‖_‖ ≤ 2 * (Real.exp (-(a * t)) * ‖C_pin‖ + Real.exp (-(ϖ * t)) * ‖C_pin‖) :=
            mul_le_mul hrwa_le h1 (norm_nonneg _) (by norm_num)
        _ ≤ 2 * (Real.exp (-(a * t)) * (N * D_in) + Real.exp (-(ϖ * t)) * (N * D_in)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hCpin_in (Real.exp_pos _).le)
                (mul_le_mul_of_nonneg_left hCpin_in (Real.exp_pos _).le)) (by norm_num)
        _ = (2 * N * D_in) * Real.exp (-(a * t)) + (2 * N * D_in) * Real.exp (-(ϖ * t)) := by ring
    · dsimp only [v_cen, E_a_C, E_ϖ_C]
      have h1 := norm_sub_le
        (((ϖ : ℂ) * r_wa) • (if 0 < t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) • C_pin else 0))
        (((a : ℂ) * r_wa) • (if 0 < t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • C_pin else 0))
      have hϖn : ‖(ϖ : ℂ)‖ = ϖ := by simp [abs_of_pos hϖ0]
      have han : ‖(a : ℂ)‖ = a := by simp [abs_of_pos ha0]
      rw [norm_smul, norm_smul, norm_mul, norm_mul, hϖn, han, hE_C ϖ C_pin, hE_C a C_pin] at h1
      have h2 : ϖ * ‖r_wa‖ * (Real.exp (-(ϖ * t)) * ‖C_pin‖) ≤
          (2 * ϖ * N * D_in) * Real.exp (-(ϖ * t)) := by
        calc ϖ * ‖r_wa‖ * (Real.exp (-(ϖ * t)) * ‖C_pin‖)
            ≤ ϖ * 2 * (Real.exp (-(ϖ * t)) * (N * D_in)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrwa_le hϖ0.le)
                (mul_le_mul_of_nonneg_left hCpin_in (Real.exp_pos _).le) (by positivity) (by positivity)
          _ = (2 * ϖ * N * D_in) * Real.exp (-(ϖ * t)) := by ring
      have h3 : a * ‖r_wa‖ * (Real.exp (-(a * t)) * ‖C_pin‖) ≤
          (2 * a * N * D_in) * Real.exp (-(a * t)) := by
        calc a * ‖r_wa‖ * (Real.exp (-(a * t)) * ‖C_pin‖)
            ≤ a * 2 * (Real.exp (-(a * t)) * (N * D_in)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrwa_le ha0.le)
                (mul_le_mul_of_nonneg_left hCpin_in (Real.exp_pos _).le) (by positivity) (by positivity)
          _ = (2 * a * N * D_in) * Real.exp (-(a * t)) := by ring
      linarith
  have hKtr_norm_le : ∀ t : ℝ,
      ‖K_tr t‖ ≤ ‖W_P t‖ + ‖k_P t‖ + (1 + (c₂ + 1)) * ‖v_P t‖ +
        (1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) * N * ‖Hv t‖ +
        (‖W_cen t‖ + ‖k_cen t‖ + ‖v_cen t‖) := fun t => by
    have htr_le : ‖K_tr t‖ ≤ ‖K_W t‖ + ‖K_k t‖ + ‖K_v t‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      change ‖(K_W t u, (K_k t u, K_v t u))‖ ≤ (‖K_W t‖ + ‖K_k t‖ + ‖K_v t‖) * ‖u‖
      rw [Prod.norm_def, Prod.norm_def]
      refine max_le ?_ (max_le ?_ ?_)
      · exact (K_W t |>.le_opNorm u).trans (mul_le_mul_of_nonneg_right
          (by linarith [norm_nonneg (K_k t), norm_nonneg (K_v t)]) (norm_nonneg u))
      · exact (K_k t |>.le_opNorm u).trans (mul_le_mul_of_nonneg_right
          (by linarith [norm_nonneg (K_W t), norm_nonneg (K_v t)]) (norm_nonneg u))
      · exact (K_v t |>.le_opNorm u).trans (mul_le_mul_of_nonneg_right
          (by linarith [norm_nonneg (K_W t), norm_nonneg (K_k t)]) (norm_nonneg u))
    have hW1 : ‖K_W t‖ ≤ ‖W_P t‖ + ((c₂ + 1) / c₁) * N * ‖Hv t‖ + ‖W_cen t‖ := by
      have h1 := (norm_add_le (W_P t + ΔW t) (W_cen t)).trans (add_le_add (norm_add_le _ _) le_rfl)
      have h2 : ‖ΔW t‖ ≤ ((c₂ + 1) / c₁) * N * ‖Hv t‖ := by
        dsimp only [ΔW, Δk]; rw [norm_neg]
        have hsr : ‖((α / (ϖ : ℂ)) • Hv t).smulRight Fa‖ ≤ ‖(α / (ϖ : ℂ)) • Hv t‖ * ‖Fa‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
          change ‖(((α / (ϖ : ℂ)) • Hv t) u) • Fa‖ ≤ _
          rw [norm_smul]
          calc ‖((α / (ϖ : ℂ)) • Hv t) u‖ * ‖Fa‖
              ≤ (‖(α / (ϖ : ℂ)) • Hv t‖ * ‖u‖) * ‖Fa‖ :=
                mul_le_mul_of_nonneg_right (((α / (ϖ : ℂ)) • Hv t).le_opNorm u) (norm_nonneg _)
            _ = ‖(α / (ϖ : ℂ)) • Hv t‖ * ‖Fa‖ * ‖u‖ := by ring
        rw [norm_smul] at hsr
        calc ‖((α / (ϖ : ℂ)) • Hv t).smulRight Fa‖
            ≤ (‖α / (ϖ : ℂ)‖ * ‖Fa‖) * ‖Hv t‖ := by linarith
          _ ≤ (((c₂ + 1) / c₁) * N) * ‖Hv t‖ :=
              mul_le_mul_of_nonneg_right hαF_div_ϖ (norm_nonneg _)
      linarith
    have hk1 : ‖K_k t‖ ≤ ‖k_P t‖ + ((c₂ + 1) / c₁) * ‖Hv t‖ + ‖k_cen t‖ := by
      have h1 := (norm_add_le (k_P t + Δk t) (k_cen t)).trans (add_le_add (norm_add_le _ _) le_rfl)
      have h2 : ‖Δk t‖ ≤ ((c₂ + 1) / c₁) * ‖Hv t‖ := by
        dsimp only [Δk]; rw [norm_smul]
        exact mul_le_mul_of_nonneg_right hα_div_ϖ_le (norm_nonneg _)
      linarith
    have hv1 : ‖K_v t‖ ≤ (1 + (c₂ + 1)) * ‖v_P t‖ + (c₂ + 1) * ‖Hv t‖ + ‖v_cen t‖ := by
      have h1 := (norm_add_le (v_P t + Δv t) (v_cen t)).trans (add_le_add (norm_add_le _ _) le_rfl)
      have h2 : ‖Δv t‖ ≤ (c₂ + 1) * (‖v_P t‖ + ‖Hv t‖) := by
        dsimp only [Δv]; rw [norm_smul]
        exact mul_le_mul hα_bd (norm_sub_le _ _) (norm_nonneg _) (by positivity)
      linarith
    have hHv_coef : ((c₂ + 1) / c₁) * N + ((c₂ + 1) / c₁) + (c₂ + 1) ≤
        (1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) * N := by
      have h1 : (c₂ + 1) / c₁ ≤ ((c₂ + 1) / c₁) * N := le_mul_of_one_le_right (by positivity) hN
      have h2 : c₂ + 1 ≤ (c₂ + 1) * N := le_mul_of_one_le_right (by positivity) hN
      have h3 : 0 ≤ N := by linarith
      have hrhs : (1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) * N =
          N + (c₂ + 1) * N + 2 * (((c₂ + 1) / c₁) * N) := by ring
      linarith
    have hHv_mul := mul_le_mul_of_nonneg_right hHv_coef (norm_nonneg (Hv t))
    linarith
  refine ⟨invFourierCont_spec ⟨K_tr, hKtr_cont⟩, ?_, ?_⟩
  · intro C_p t ht
    rw [htr_eq]
    have hwt0 : 0 ≤ |t| * Real.exp (b * a * |t|) := by positivity
    have h1ba : 3 / 4 ≤ (1 - b) * a := by
      calc (3 / 4 : ℝ) = (3 / 4) * 1 := (mul_one _).symm
        _ ≤ (1 - b) * a := mul_le_mul h1b ha zero_le_one (by linarith)
    have hND_le : N * D_in ≤ (1 + a) * N ^ 2 * D_in := by
      calc N * D_in ≤ N ^ 2 * D_in := mul_le_mul_of_nonneg_right hN2 hD_in
        _ ≤ (1 + a) * (N ^ 2 * D_in) := le_mul_of_one_le_left (by positivity) h1a
        _ = (1 + a) * N ^ 2 * D_in := by ring
    have hcen_wt : |t| * Real.exp (b * a * |t|) * (‖W_cen t‖ + ‖k_cen t‖ + ‖v_cen t‖) ≤
        ((4 / 3) * (1 + 2 / c₁ + 16 / 3) + (2 / c₁) * (4 + 2 / c₁ + 4) + 12) *
          (1 + a) * N ^ 2 * D_in := by
      by_cases htpos : 0 < t
      · rw [abs_of_pos htpos]
        obtain ⟨hWc, hkc, hvc⟩ := hcen_pt_pos t htpos
        have hexp_a : t * Real.exp (b * a * t) * Real.exp (-(a * t)) ≤ 1 / ((1 - b) * a) := by
          have h1 := pow_exp_le_factorial htpos.le (by linarith : 0 < (1 - b) * a) 1
          simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h1
          have he : Real.exp (b * a * t) * Real.exp (-(a * t)) = Real.exp (-((1 - b) * a * t)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [mul_assoc, he]; exact h1
        have hexp_a_43 : t * Real.exp (b * a * t) * Real.exp (-(a * t)) ≤ 4 / 3 :=
          hexp_a.trans ((div_le_div_of_nonneg_left zero_le_one (by norm_num) h1ba).trans (by norm_num))
        have hexp_a_mul : a * (t * Real.exp (b * a * t) * Real.exp (-(a * t))) ≤ 4 / 3 := by
          calc a * (t * Real.exp (b * a * t) * Real.exp (-(a * t)))
              ≤ a * (1 / ((1 - b) * a)) := mul_le_mul_of_nonneg_left hexp_a ha0.le
            _ = 1 / (1 - b) := by field_simp [ha0.ne']
            _ ≤ 1 / (3 / 4 : ℝ) := div_le_div_of_nonneg_left zero_le_one (by norm_num) h1b
            _ = 4 / 3 := by norm_num
        have hexp_ϖ : t * Real.exp (b * a * t) * Real.exp (-(ϖ * t)) ≤ 2 / ϖ := by
          have h1 := pow_exp_le_factorial htpos.le (by linarith : 0 < ϖ - b * a) 1
          simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h1
          have he : Real.exp (b * a * t) * Real.exp (-(ϖ * t)) = Real.exp (-((ϖ - b * a) * t)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [mul_assoc, he]
          calc t * Real.exp (-((ϖ - b * a) * t)) ≤ 1 / (ϖ - b * a) := h1
            _ ≤ 1 / (ϖ / 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hϖ_sub_ba
            _ = 2 / ϖ := by ring
        have hexp_ϖ_P : P * (t * Real.exp (b * a * t) * Real.exp (-(ϖ * t))) ≤ 2 / c₁ := by
          calc P * (t * Real.exp (b * a * t) * Real.exp (-(ϖ * t)))
              ≤ P * (2 / ϖ) := mul_le_mul_of_nonneg_left hexp_ϖ hP0.le
            _ ≤ P * (2 / (c₁ * P)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hϖ1) hP0.le
            _ = 2 / c₁ := by field_simp [hP0.ne']
        have hexp_ϖ_mul : ϖ * (t * Real.exp (b * a * t) * Real.exp (-(ϖ * t))) ≤ 2 := by
          calc ϖ * (t * Real.exp (b * a * t) * Real.exp (-(ϖ * t)))
              ≤ ϖ * (2 / ϖ) := mul_le_mul_of_nonneg_left hexp_ϖ hϖ0.le
            _ = 2 := by field_simp [hϖ0.ne']
        have hexp_ϖ_1 : t * Real.exp (b * a * t) * Real.exp (-(ϖ * t)) ≤ 1 := by
          calc t * Real.exp (b * a * t) * Real.exp (-(ϖ * t)) ≤ 2 / ϖ := hexp_ϖ
            _ ≤ 2 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
            _ = 1 := by norm_num
        have hWt : t * Real.exp (b * a * t) * ‖W_cen t‖ ≤
            ((4 / 3) * (1 + 2 / c₁) + 4 / c₁) * (1 + a) * N ^ 2 * D_in := by
          calc t * Real.exp (b * a * t) * ‖W_cen t‖
              ≤ ((1 + 2 / c₁) * (1 + a) * N ^ 2 * D_in) * (t * Real.exp (b * a * t) * Real.exp (-(a * t))) +
                (2 * N ^ 2 * D_in) * (P * (t * Real.exp (b * a * t) * Real.exp (-(ϖ * t)))) := by
                have := mul_le_mul_of_nonneg_left hWc (by positivity : 0 ≤ t * Real.exp (b * a * t))
                linarith
            _ ≤ ((1 + 2 / c₁) * (1 + a) * N ^ 2 * D_in) * (4 / 3) +
                (2 * N ^ 2 * D_in) * (2 / c₁) :=
                add_le_add (mul_le_mul_of_nonneg_left hexp_a_43 (by positivity))
                  (mul_le_mul_of_nonneg_left hexp_ϖ_P (by positivity))
            _ ≤ ((1 + 2 / c₁) * (1 + a) * N ^ 2 * D_in) * (4 / 3) +
                (2 * ((1 + a) * N ^ 2 * D_in)) * (2 / c₁) := by
                refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
                calc 2 * N ^ 2 * D_in = 2 * (N ^ 2 * D_in) := by ring
                  _ ≤ 2 * ((1 + a) * (N ^ 2 * D_in)) :=
                      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h1a) (by norm_num)
                  _ = 2 * ((1 + a) * N ^ 2 * D_in) := by ring
            _ = ((4 / 3) * (1 + 2 / c₁) + 4 / c₁) * (1 + a) * N ^ 2 * D_in := by ring
        have hkt : t * Real.exp (b * a * t) * ‖k_cen t‖ ≤
            ((8 / 3) + 2) * (1 + a) * N ^ 2 * D_in := by
          calc t * Real.exp (b * a * t) * ‖k_cen t‖
              ≤ (2 * N * D_in) * (t * Real.exp (b * a * t) * Real.exp (-(a * t))) +
                (2 * N * D_in) * (t * Real.exp (b * a * t) * Real.exp (-(ϖ * t))) := by
                have := mul_le_mul_of_nonneg_left hkc (by positivity : 0 ≤ t * Real.exp (b * a * t))
                linarith
            _ ≤ (2 * N * D_in) * (4 / 3) + (2 * N * D_in) * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left hexp_a_43 (by positivity))
                  (mul_le_mul_of_nonneg_left hexp_ϖ_1 (by positivity))
            _ = ((8 / 3) + 2) * (N * D_in) := by ring
            _ ≤ ((8 / 3) + 2) * ((1 + a) * N ^ 2 * D_in) :=
                mul_le_mul_of_nonneg_left hND_le (by norm_num)
            _ = ((8 / 3) + 2) * (1 + a) * N ^ 2 * D_in := by ring
        have hvt : t * Real.exp (b * a * t) * ‖v_cen t‖ ≤
            ((8 / 3) + 4) * (1 + a) * N ^ 2 * D_in := by
          calc t * Real.exp (b * a * t) * ‖v_cen t‖
              ≤ (2 * N * D_in) * (a * (t * Real.exp (b * a * t) * Real.exp (-(a * t)))) +
                (2 * N * D_in) * (ϖ * (t * Real.exp (b * a * t) * Real.exp (-(ϖ * t)))) := by
                have := mul_le_mul_of_nonneg_left hvc (by positivity : 0 ≤ t * Real.exp (b * a * t))
                linarith
            _ ≤ (2 * N * D_in) * (4 / 3) + (2 * N * D_in) * 2 :=
                add_le_add (mul_le_mul_of_nonneg_left hexp_a_mul (by positivity))
                  (mul_le_mul_of_nonneg_left hexp_ϖ_mul (by positivity))
            _ = ((8 / 3) + 4) * (N * D_in) := by ring
            _ ≤ ((8 / 3) + 4) * ((1 + a) * N ^ 2 * D_in) :=
                mul_le_mul_of_nonneg_left hND_le (by norm_num)
            _ = ((8 / 3) + 4) * (1 + a) * N ^ 2 * D_in := by ring
        have hsum_coef : ((4 / 3) * (1 + 2 / c₁) + 4 / c₁) + ((8 / 3) + 2) + ((8 / 3) + 4) ≤
            (4 / 3) * (1 + 2 / c₁ + 16 / 3) + (2 / c₁) * (4 + 2 / c₁ + 4) + 12 := by
          have hc1_inv : 0 ≤ c₁⁻¹ := inv_nonneg.mpr hc₁.le
          have hsq : 0 ≤ c₁⁻¹ * c₁⁻¹ := mul_nonneg hc1_inv hc1_inv
          simp only [div_eq_mul_inv]
          linarith
        have hBnn : 0 ≤ (1 + a) * N ^ 2 * D_in := by positivity
        calc t * Real.exp (b * a * t) * (‖W_cen t‖ + ‖k_cen t‖ + ‖v_cen t‖)
            = t * Real.exp (b * a * t) * ‖W_cen t‖ + t * Real.exp (b * a * t) * ‖k_cen t‖ +
              t * Real.exp (b * a * t) * ‖v_cen t‖ := by ring
          _ ≤ (((4 / 3) * (1 + 2 / c₁) + 4 / c₁) + ((8 / 3) + 2) + ((8 / 3) + 4)) *
                ((1 + a) * N ^ 2 * D_in) := by linarith
          _ ≤ ((4 / 3) * (1 + 2 / c₁ + 16 / 3) + (2 / c₁) * (4 + 2 / c₁ + 4) + 12) *
                ((1 + a) * N ^ 2 * D_in) := mul_le_mul_of_nonneg_right hsum_coef hBnn
          _ = _ := by ring
      · have hzW : W_cen t = 0 := ContinuousLinearMap.ext fun u => by
          simp [W_cen, E_a_Y, E_ϖ_Y, htpos]
        have hzk : k_cen t = 0 := ContinuousLinearMap.ext fun u => by
          simp [k_cen, E_a_C, E_ϖ_C, htpos]
        have hzv : v_cen t = 0 := ContinuousLinearMap.ext fun u => by
          simp [v_cen, E_a_C, E_ϖ_C, htpos]
        rw [hzW, hzk, hzv]
        simp only [norm_zero, add_zero, mul_zero]
        have hBnn : 0 ≤ (1 + a) * N ^ 2 * D_in := by positivity
        have hcoef_nn : 0 ≤ (4 / 3) * (1 + 2 / c₁ + 16 / 3) + (2 / c₁) * (4 + 2 / c₁ + 4) + 12 := by
          positivity
        calc (0 : ℝ) ≤ ((4 / 3) * (1 + 2 / c₁ + 16 / 3) + (2 / c₁) * (4 + 2 / c₁ + 4) + 12) *
              ((1 + a) * N ^ 2 * D_in) := mul_nonneg hcoef_nn hBnn
          _ = _ := by ring
    have hWpt := (hQ_pt t ht).1.trans hND_le
    have hkpt := (hQ_pt t ht).2.1.trans hND_le
    have hvpt := (hQ_pt t ht).2.2.trans hND_le
    have hHvpt : N * (|t| * Real.exp (b * a * |t|) * ‖Hv t‖) ≤ 8 * ((1 + a) * N ^ 2 * D_in) := by
      calc N * (|t| * Real.exp (b * a * |t|) * ‖Hv t‖)
          ≤ N * (8 * N * D_in) := mul_le_mul_of_nonneg_left (hHv_pt t ht) (by positivity)
        _ = 8 * (N ^ 2 * D_in) := by ring
        _ ≤ 8 * ((1 + a) * (N ^ 2 * D_in)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h1a) (by norm_num)
        _ = 8 * ((1 + a) * N ^ 2 * D_in) := by ring
    have h1 := mul_le_mul_of_nonneg_left (hKtr_norm_le t) hwt0
    have h2 : (1 + (c₂ + 1)) * (|t| * Real.exp (b * a * |t|) * ‖v_P t‖) ≤
        (1 + (c₂ + 1)) * ((1 + a) * N ^ 2 * D_in) :=
      mul_le_mul_of_nonneg_left hvpt (by positivity)
    have h3 : (1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) *
        (N * (|t| * Real.exp (b * a * |t|) * ‖Hv t‖)) ≤
        (1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) * (8 * ((1 + a) * N ^ 2 * D_in)) :=
      mul_le_mul_of_nonneg_left hHvpt (by positivity)
    have hBnn : 0 ≤ (1 + a) * N ^ 2 * D_in := by positivity
    dsimp only [C_p]
    linarith
  · intro q C_m
    rw [htr_eq]
    have hκa : 0 < (1 - c) * a := mul_pos h1c ha0
    have hκϖ : 0 < ϖ - c * a := by linarith
    have hMq_pos : 0 ≤ M_q q := le_trans zero_le_one (hMq1 q)
    have hwt_meas : AEStronglyMeasurable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)) volume :=
      ((continuous_abs.pow q).mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable
    let DomCen : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun t =>
      (((1 + 2 / c₁) * (1 + a) * N ^ 2 * D_in + 2 * N * D_in + 2 * a * N * D_in) *
        (t ^ q * Real.exp (-((1 - c) * a * t)))) +
      (((2 * N ^ 2 * P * D_in + 2 * N * D_in + 2 * ϖ * N * D_in) *
        (t ^ q * Real.exp (-((ϖ - c * a) * t)))))
    have hDomCen_int : Integrable DomCen volume := by
      rw [integrable_indicator_iff measurableSet_Ioi]
      exact ((Wave2.integrableOn_pow_mul_exp_neg_Ioi hκa q).const_mul _).add
        ((Wave2.integrableOn_pow_mul_exp_neg_Ioi hκϖ q).const_mul _)
    have hcen_le_Dom : ∀ t : ℝ,
        |t| ^ q * Real.exp (c * a * |t|) * (‖W_cen t‖ + ‖k_cen t‖ + ‖v_cen t‖) ≤ DomCen t := fun t => by
      by_cases ht : 0 < t
      · simp only [DomCen, Set.indicator_of_mem (mem_Ioi.mpr ht), abs_of_pos ht]
        obtain ⟨hWc, hkc, hvc⟩ := hcen_pt_pos t ht
        have he1 : Real.exp (c * a * t) * Real.exp (-(a * t)) = Real.exp (-((1 - c) * a * t)) := by
          rw [← Real.exp_add]; congr 1; ring
        have he2 : Real.exp (c * a * t) * Real.exp (-(ϖ * t)) = Real.exp (-((ϖ - c * a) * t)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc t ^ q * Real.exp (c * a * t) * (‖W_cen t‖ + ‖k_cen t‖ + ‖v_cen t‖)
            ≤ t ^ q * Real.exp (c * a * t) *
                (((1 + 2 / c₁) * (1 + a) * N ^ 2 * D_in + 2 * N * D_in + 2 * a * N * D_in) *
                  Real.exp (-(a * t)) +
                 (2 * N ^ 2 * P * D_in + 2 * N * D_in + 2 * ϖ * N * D_in) *
                  Real.exp (-(ϖ * t))) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (((1 + 2 / c₁) * (1 + a) * N ^ 2 * D_in + 2 * N * D_in + 2 * a * N * D_in) *
                (t ^ q * (Real.exp (c * a * t) * Real.exp (-(a * t))))) +
              (((2 * N ^ 2 * P * D_in + 2 * N * D_in + 2 * ϖ * N * D_in) *
                (t ^ q * (Real.exp (c * a * t) * Real.exp (-(ϖ * t)))))) := by ring
          _ = _ := by rw [he1, he2]
      · have hzW : W_cen t = 0 := ContinuousLinearMap.ext fun u => by
          simp [W_cen, E_a_Y, E_ϖ_Y, ht]
        have hzk : k_cen t = 0 := ContinuousLinearMap.ext fun u => by
          simp [k_cen, E_a_C, E_ϖ_C, ht]
        have hzv : v_cen t = 0 := ContinuousLinearMap.ext fun u => by
          simp [v_cen, E_a_C, E_ϖ_C, ht]
        simp only [DomCen, Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
          hzW, hzk, hzv, norm_zero, add_zero, mul_zero, le_rfl]
    have hDomCen_eval : ∫ t : ℝ, DomCen t ≤
        ((1 + 2 / c₁ + 4) / (1 - c) ^ (q + 1) + (4 / c₁ + 4 + 4 / c₁)) *
          (q.factorial : ℝ) * M_q q * (1 + a) * N ^ 2 * D_in / a ^ q := by
      have hraw : ∫ t : ℝ, DomCen t ≤
          ((1 + 2 / c₁ + 4) / (1 - c) ^ (q + 1) + (4 / c₁ + 4 + 4 / c₁)) *
            (q.factorial : ℝ) * (1 + a) * N ^ 2 * D_in / a ^ q := by
        dsimp only [DomCen]
        rw [integral_indicator measurableSet_Ioi,
          integral_add ((Wave2.integrableOn_pow_mul_exp_neg_Ioi hκa q).const_mul _)
            ((Wave2.integrableOn_pow_mul_exp_neg_Ioi hκϖ q).const_mul _),
          integral_const_mul, integral_const_mul, gamma_moment hκa q, gamma_moment hκϖ q]
        have ha_pow : a ^ q ≤ a ^ (q + 1) := by
          rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) ha
        have hden_a : (1 - c) ^ (q + 1) * a ^ q ≤ ((1 - c) * a) ^ (q + 1) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left ha_pow (by positivity)
        have hden_a1 : ((1 - c) * a) ^ (q + 1) = (1 - c) ^ (q + 1) * a ^ q * a := by
          rw [mul_pow, pow_succ]; ring
        have hden_ϖ : (ϖ / 2) * a ^ q ≤ (ϖ - c * a) ^ (q + 1) := by
          rw [pow_succ']
          exact mul_le_mul hϖ_sub_ca (pow_le_pow_left₀ ha0.le (by linarith) q) (by positivity) (by positivity)
        have hden_ϖP : (c₁ * P / 2) * a ^ q ≤ (ϖ - c * a) ^ (q + 1) :=
          (mul_le_mul_of_nonneg_right (by linarith : c₁ * P / 2 ≤ ϖ / 2) (by positivity)).trans hden_ϖ
        have hND_le : N * D_in ≤ (1 + a) * N ^ 2 * D_in := by
          calc N * D_in ≤ N ^ 2 * D_in := mul_le_mul_of_nonneg_right hN2 hD_in
            _ ≤ (1 + a) * (N ^ 2 * D_in) := le_mul_of_one_le_left (by positivity) h1a
            _ = (1 + a) * N ^ 2 * D_in := by ring
        have ha_term : ((1 + 2 / c₁) * (1 + a) * N ^ 2 * D_in + 2 * N * D_in + 2 * a * N * D_in) *
            ((q.factorial : ℝ) / ((1 - c) * a) ^ (q + 1)) ≤
            ((1 + 2 / c₁ + 4) / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * (1 + a) * N ^ 2 * D_in / a ^ q := by
          have hcoef : (1 + 2 / c₁) * (1 + a) * N ^ 2 * D_in + 2 * N * D_in ≤
              (1 + 2 / c₁ + 2) * (1 + a) * N ^ 2 * D_in := by linarith
          have ht1 : ((1 + 2 / c₁) * (1 + a) * N ^ 2 * D_in + 2 * N * D_in) *
              ((q.factorial : ℝ) / ((1 - c) * a) ^ (q + 1)) ≤
              ((1 + 2 / c₁ + 2) / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * (1 + a) * N ^ 2 * D_in / a ^ q := by
            calc _ ≤ ((1 + 2 / c₁ + 2) * (1 + a) * N ^ 2 * D_in) *
                    ((q.factorial : ℝ) / ((1 - c) ^ (q + 1) * a ^ q)) :=
                  mul_le_mul hcoef (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_a)
                    (by positivity) (by positivity)
              _ = _ := by field_simp [h1c.ne', ha0.ne']
          have ht2 : (2 * a * N * D_in) * ((q.factorial : ℝ) / ((1 - c) * a) ^ (q + 1)) ≤
              (2 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * (1 + a) * N ^ 2 * D_in / a ^ q := by
            rw [hden_a1]
            have h1 : (2 * a * N * D_in) * ((q.factorial : ℝ) / ((1 - c) ^ (q + 1) * a ^ q * a)) =
                (2 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * (N * D_in) / a ^ q := by
              field_simp [ha0.ne']
            rw [h1]
            calc (2 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * (N * D_in) / a ^ q
                ≤ (2 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * ((1 + a) * N ^ 2 * D_in) / a ^ q :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hND_le (by positivity)) (by positivity)
              _ = _ := by ring
          have hsplit : ((1 + 2 / c₁) * (1 + a) * N ^ 2 * D_in + 2 * N * D_in + 2 * a * N * D_in) *
              ((q.factorial : ℝ) / ((1 - c) * a) ^ (q + 1)) =
              ((1 + 2 / c₁) * (1 + a) * N ^ 2 * D_in + 2 * N * D_in) *
                ((q.factorial : ℝ) / ((1 - c) * a) ^ (q + 1)) +
              (2 * a * N * D_in) * ((q.factorial : ℝ) / ((1 - c) * a) ^ (q + 1)) := by ring
          rw [hsplit]
          linarith [show ((1 + 2 / c₁ + 4) / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * (1 + a) * N ^ 2 * D_in / a ^ q =
            ((1 + 2 / c₁ + 2) / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * (1 + a) * N ^ 2 * D_in / a ^ q +
            (2 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * (1 + a) * N ^ 2 * D_in / a ^ q by ring]
        have hϖ_term : (2 * N ^ 2 * P * D_in + 2 * N * D_in + 2 * ϖ * N * D_in) *
            ((q.factorial : ℝ) / (ϖ - c * a) ^ (q + 1)) ≤
            (4 / c₁ + 4 + 4 / c₁) * (q.factorial : ℝ) * (1 + a) * N ^ 2 * D_in / a ^ q := by
          have ht1 : (2 * N ^ 2 * P * D_in) * ((q.factorial : ℝ) / (ϖ - c * a) ^ (q + 1)) ≤
              (4 / c₁) * (q.factorial : ℝ) * (1 + a) * N ^ 2 * D_in / a ^ q := by
            calc _ ≤ (2 * N ^ 2 * P * D_in) * ((q.factorial : ℝ) / ((c₁ * P / 2) * a ^ q)) :=
                  mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ϖP) (by positivity)
              _ = (4 / c₁) * (q.factorial : ℝ) * (N ^ 2 * D_in) / a ^ q := by field_simp [hP0.ne', hc₁.ne']; ring
              _ ≤ (4 / c₁) * (q.factorial : ℝ) * ((1 + a) * (N ^ 2 * D_in)) / a ^ q :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h1a) (by positivity))
                    (by positivity)
              _ = _ := by ring
          have ht2 : (2 * N * D_in) * ((q.factorial : ℝ) / (ϖ - c * a) ^ (q + 1)) ≤
              (4 / c₁) * (q.factorial : ℝ) * (1 + a) * N ^ 2 * D_in / a ^ q := by
            have hPge1 : (c₁ / 2) * a ^ q ≤ (c₁ * P / 2) * a ^ q :=
              mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
            calc _ ≤ (2 * N * D_in) * ((q.factorial : ℝ) / ((c₁ / 2) * a ^ q)) :=
                  mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_left (by positivity) (by positivity) (hPge1.trans hden_ϖP))
                    (by positivity)
              _ = (4 / c₁) * (q.factorial : ℝ) * (N * D_in) / a ^ q := by field_simp [hc₁.ne']; ring
              _ ≤ (4 / c₁) * (q.factorial : ℝ) * ((1 + a) * N ^ 2 * D_in) / a ^ q :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hND_le (by positivity)) (by positivity)
              _ = _ := by ring
          have ht3 : (2 * ϖ * N * D_in) * ((q.factorial : ℝ) / (ϖ - c * a) ^ (q + 1)) ≤
              4 * (q.factorial : ℝ) * (1 + a) * N ^ 2 * D_in / a ^ q := by
            calc _ ≤ (2 * ϖ * N * D_in) * ((q.factorial : ℝ) / ((ϖ / 2) * a ^ q)) :=
                  mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ϖ) (by positivity)
              _ = 4 * (q.factorial : ℝ) * (N * D_in) / a ^ q := by field_simp [hϖ0.ne']; ring
              _ ≤ 4 * (q.factorial : ℝ) * ((1 + a) * N ^ 2 * D_in) / a ^ q :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hND_le (by positivity)) (by positivity)
              _ = _ := by ring
          have hsplit : (2 * N ^ 2 * P * D_in + 2 * N * D_in + 2 * ϖ * N * D_in) *
              ((q.factorial : ℝ) / (ϖ - c * a) ^ (q + 1)) =
              (2 * N ^ 2 * P * D_in) * ((q.factorial : ℝ) / (ϖ - c * a) ^ (q + 1)) +
              (2 * N * D_in) * ((q.factorial : ℝ) / (ϖ - c * a) ^ (q + 1)) +
              (2 * ϖ * N * D_in) * ((q.factorial : ℝ) / (ϖ - c * a) ^ (q + 1)) := by ring
          rw [hsplit]
          linarith [show (4 / c₁ + 4 + 4 / c₁) * (q.factorial : ℝ) * (1 + a) * N ^ 2 * D_in / a ^ q =
            (4 / c₁) * (q.factorial : ℝ) * (1 + a) * N ^ 2 * D_in / a ^ q +
            (4 / c₁) * (q.factorial : ℝ) * (1 + a) * N ^ 2 * D_in / a ^ q +
            4 * (q.factorial : ℝ) * (1 + a) * N ^ 2 * D_in / a ^ q by ring]
        linarith [show ((1 + 2 / c₁ + 4) / (1 - c) ^ (q + 1) + (4 / c₁ + 4 + 4 / c₁)) *
            (q.factorial : ℝ) * (1 + a) * N ^ 2 * D_in / a ^ q =
          ((1 + 2 / c₁ + 4) / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * (1 + a) * N ^ 2 * D_in / a ^ q +
          (4 / c₁ + 4 + 4 / c₁) * (q.factorial : ℝ) * (1 + a) * N ^ 2 * D_in / a ^ q by ring]
      exact (hraw.trans (le_mul_of_one_le_right (by positivity) (hMq1 q))).trans_eq (by ring)
    obtain ⟨hW_q, hk_q, hv_q, hW_le, hk_le, hv_le⟩ := hQ_mom q
    obtain ⟨hHv_q, hHv_le⟩ := hHv_mom q
    let DomTr : ℝ → ℝ := fun t =>
      (|t| ^ q * Real.exp (c * a * |t|) * ‖W_P t‖ +
       |t| ^ q * Real.exp (c * a * |t|) * ‖k_P t‖ +
       (1 + (c₂ + 1)) * (|t| ^ q * Real.exp (c * a * |t|) * ‖v_P t‖) +
       ((1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) * N) *
         (|t| ^ q * Real.exp (c * a * |t|) * ‖Hv t‖)) + DomCen t
    have hDomTr_int : Integrable DomTr volume :=
      (((hW_q.add hk_q).add (hv_q.const_mul _)).add (hHv_q.const_mul _)).add hDomCen_int
    have hTr_le_Dom : ∀ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_tr t‖ ≤ DomTr t := fun t => by
      have hwt0 : 0 ≤ |t| ^ q * Real.exp (c * a * |t|) := by positivity
      have h1 := mul_le_mul_of_nonneg_left (hKtr_norm_le t) hwt0
      have h2 := hcen_le_Dom t
      dsimp only [DomTr]; linarith
    have hTr_int : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_tr t‖) volume :=
      hDomTr_int.mono' (hwt_meas.mul hKtr_cont.1.norm.aestronglyMeasurable)
        (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (by positivity)]; exact hTr_le_Dom t)
    refine ⟨hTr_int, ?_⟩
    have hB_le : N * (q.factorial : ℝ) * M_q q * D_in / a ^ q ≤
        (q.factorial : ℝ) * M_q q * (1 + a) * N ^ 2 * D_in / a ^ q := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h1 : N * D_in ≤ (1 + a) * N ^ 2 * D_in := by
        calc N * D_in ≤ N ^ 2 * D_in := mul_le_mul_of_nonneg_right hN2 hD_in
          _ ≤ (1 + a) * (N ^ 2 * D_in) := le_mul_of_one_le_left (by positivity) h1a
          _ = (1 + a) * N ^ 2 * D_in := by ring
      calc N * (q.factorial : ℝ) * M_q q * D_in = ((q.factorial : ℝ) * M_q q) * (N * D_in) := by ring
        _ ≤ ((q.factorial : ℝ) * M_q q) * ((1 + a) * N ^ 2 * D_in) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (q.factorial : ℝ) * M_q q * (1 + a) * N ^ 2 * D_in := by ring
    have hHv_bd : N * ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Hv t‖ ≤
        (2 : ℝ) ^ (q + 2) * ((q.factorial : ℝ) * M_q q * (1 + a) * N ^ 2 * D_in / a ^ q) := by
      calc N * ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Hv t‖
          ≤ N * ((2 : ℝ) ^ (q + 2) * N * (q.factorial : ℝ) * M_q q * D_in / a ^ q) :=
            mul_le_mul_of_nonneg_left hHv_le (by positivity)
        _ = (2 : ℝ) ^ (q + 2) * (((q.factorial : ℝ) * M_q q) * (N ^ 2 * D_in) / a ^ q) := by ring
        _ ≤ (2 : ℝ) ^ (q + 2) * (((q.factorial : ℝ) * M_q q) * ((1 + a) * (N ^ 2 * D_in)) / a ^ q) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h1a) (by positivity))
              (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ (q + 2) * ((q.factorial : ℝ) * M_q q * (1 + a) * N ^ 2 * D_in / a ^ q) := by ring
    have hDomTr_eq : ∫ t : ℝ, DomTr t =
        (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖W_P t‖) +
        (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖k_P t‖) +
        (1 + (c₂ + 1)) * (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖v_P t‖) +
        ((1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) * N) *
          (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Hv t‖) +
        ∫ t : ℝ, DomCen t := by
      dsimp only [DomTr]
      have hi1 : Integrable (fun t : ℝ => (1 + (c₂ + 1)) * (|t| ^ q * Real.exp (c * a * |t|) * ‖v_P t‖)) volume :=
        hv_q.const_mul (1 + (c₂ + 1))
      have hi2 : Integrable (fun t : ℝ => ((1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) * N) *
          (|t| ^ q * Real.exp (c * a * |t|) * ‖Hv t‖)) volume :=
        hHv_q.const_mul ((1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) * N)
      have hs1 : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖W_P t‖ +
          |t| ^ q * Real.exp (c * a * |t|) * ‖k_P t‖) volume := hW_q.add hk_q
      have hs2 : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖W_P t‖ +
          |t| ^ q * Real.exp (c * a * |t|) * ‖k_P t‖ +
          (1 + (c₂ + 1)) * (|t| ^ q * Real.exp (c * a * |t|) * ‖v_P t‖)) volume := hs1.add hi1
      have hs3 : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖W_P t‖ +
          |t| ^ q * Real.exp (c * a * |t|) * ‖k_P t‖ +
          (1 + (c₂ + 1)) * (|t| ^ q * Real.exp (c * a * |t|) * ‖v_P t‖) +
          ((1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) * N) *
            (|t| ^ q * Real.exp (c * a * |t|) * ‖Hv t‖)) volume := hs2.add hi2
      rw [integral_add hs3 hDomCen_int, integral_add hs2 hi2, integral_add hs1 hi1,
        integral_add hW_q hk_q, integral_const_mul, integral_const_mul]
    have h1 := integral_mono hTr_int hDomTr_int hTr_le_Dom
    rw [hDomTr_eq] at h1
    have h2 := mul_le_mul_of_nonneg_left (hv_le.trans hB_le) (by positivity : 0 ≤ 1 + (c₂ + 1))
    have h3 := mul_le_mul_of_nonneg_left hHv_bd (by positivity : 0 ≤ 1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁)
    have hW' := hW_le.trans hB_le
    have hk' := hk_le.trans hB_le
    calc ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_tr t‖
        ≤ _ := h1
      _ ≤ _ := by
          have heq : (3 + (c₂ + 1) + (2 : ℝ) ^ (q + 2) * (1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) +
                (1 + 2 / c₁ + 4) / (1 - c) ^ (q + 1) + (4 / c₁ + 4 + 4 / c₁)) *
              (q.factorial : ℝ) * M_q q * (1 + a) * N ^ 2 * D_in / a ^ q =
              ((q.factorial : ℝ) * M_q q * (1 + a) * N ^ 2 * D_in / a ^ q) +
              ((q.factorial : ℝ) * M_q q * (1 + a) * N ^ 2 * D_in / a ^ q) +
              (1 + (c₂ + 1)) * ((q.factorial : ℝ) * M_q q * (1 + a) * N ^ 2 * D_in / a ^ q) +
              (1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) *
                ((2 : ℝ) ^ (q + 2) * ((q.factorial : ℝ) * M_q q * (1 + a) * N ^ 2 * D_in / a ^ q)) +
              ((1 + 2 / c₁ + 4) / (1 - c) ^ (q + 1) + (4 / c₁ + 4 + 4 / c₁)) *
                (q.factorial : ℝ) * M_q q * (1 + a) * N ^ 2 * D_in / a ^ q := by ring
          have hassoc : ((1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) * N) *
              (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Hv t‖) =
              (1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) *
                (N * ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Hv t‖) := by ring
          linarith

/-- **Basis-free full artificial raw pin kernel assembly**:
Transfers a reduced raw pin kernel `K_pinQ` (`IsInvFourierCont` for `M_pinQ`) plus central pin
operator `C_pin` (`‖C_pin‖ ≤ N * D_pin`) to `invFourierCont (M_pinQ + (iω + a)⁻¹ • C_pin)`. -/
theorem fullArt_pin_basis_free
    {a b c N D_pin : ℝ} {M_q : ℕ → ℝ}
    (ha : 1 ≤ a) (hc : 0 < c) (hcb : c < b) (hb : b ≤ 1 / 4)
    (hN : 1 ≤ N) (hD_pin : 0 ≤ D_pin) (hMq1 : ∀ q, 1 ≤ M_q q)
    (C_pin : U →L[ℂ] ℂ) (hCpin : ‖C_pin‖ ≤ N * D_pin)
    (M_pinQ : ℝ → U →L[ℂ] ℂ) (K_pinQ : ℝ → U →L[ℂ] ℂ)
    (hpin_cont : IsInvFourierCont M_pinQ K_pinQ)
    (hpin_mom : ∀ q : ℕ,
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pinQ t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_pinQ t‖ ≤
        N * (q.factorial : ℝ) * M_q q * D_pin / a ^ q)
    (hpin_pt : ∀ t : ℝ, t ≠ 0 → |t| * Real.exp (b * a * |t|) * ‖K_pinQ t‖ ≤ N * D_pin) :
    let M_pin_full : ℝ → U →L[ℂ] ℂ := fun ω => M_pinQ ω + ((ω : ℂ) * I + (a : ℂ))⁻¹ • C_pin
    IsInvFourierCont M_pin_full (invFourierCont M_pin_full) ∧
    (∀ t : ℝ, t ≠ 0 →
      |t| * Real.exp (b * a * |t|) * ‖invFourierCont M_pin_full t‖ ≤ (1 + 4 / 3) * N * D_pin) ∧
    (∀ q : ℕ,
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖invFourierCont M_pin_full t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖invFourierCont M_pin_full t‖ ≤
        ((1 + 1 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * M_q q) * N * D_pin / a ^ q) := by
  intro M_pin_full
  have ha0 : 0 < a := by linarith
  have h1c : 0 < 1 - c := by linarith
  have h1b : 3 / 4 ≤ 1 - b := by linarith
  have h1ba : 3 / 4 ≤ (1 - b) * a := by
    calc (3 / 4 : ℝ) = (3 / 4) * 1 := (mul_one _).symm
      _ ≤ (1 - b) * a := mul_le_mul h1b ha zero_le_one (by linarith)
  let pin_cen : ℝ → U →L[ℂ] ℂ := fun t => if 0 < t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • C_pin else 0
  let K_pin : ℝ → U →L[ℂ] ℂ := fun t => K_pinQ t + pin_cen t
  have hKpin_cont : IsInvFourierCont M_pin_full K_pin :=
    isInvFourierCont_add hpin_cont (isInvFourierCont_causalExp ha0 C_pin)
  have hpin_eq : invFourierCont M_pin_full = K_pin :=
    invFourierCont_eq_of_spec hKpin_cont
  refine ⟨invFourierCont_spec ⟨K_pin, hKpin_cont⟩, ?_, ?_⟩
  · intro t ht; rw [hpin_eq]
    have hwt0 : 0 ≤ |t| * Real.exp (b * a * |t|) := by positivity
    have hpc : |t| * Real.exp (b * a * |t|) * ‖pin_cen t‖ ≤ (4 / 3) * N * D_pin := by
      by_cases htpos : 0 < t
      · rw [abs_of_pos htpos]
        have hnorm : ‖pin_cen t‖ ≤ (N * D_pin) * Real.exp (-(a * t)) := by
          simp only [pin_cen, htpos, ↓reduceIte, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)]
          calc Real.exp (-(a * t)) * ‖C_pin‖ ≤ Real.exp (-(a * t)) * (N * D_pin) :=
                mul_le_mul_of_nonneg_left hCpin (Real.exp_pos _).le
            _ = (N * D_pin) * Real.exp (-(a * t)) := by ring
        have hexp_a_43 : t * Real.exp (b * a * t) * Real.exp (-(a * t)) ≤ 4 / 3 := by
          have h2 := pow_exp_le_factorial htpos.le (by linarith : 0 < (1 - b) * a) 1
          simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h2
          have he : Real.exp (b * a * t) * Real.exp (-(a * t)) = Real.exp (-((1 - b) * a * t)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [mul_assoc, he]
          exact h2.trans ((div_le_div_of_nonneg_left zero_le_one (by norm_num) h1ba).trans (by norm_num))
        calc t * Real.exp (b * a * t) * ‖pin_cen t‖
            ≤ (N * D_pin) * (t * Real.exp (b * a * t) * Real.exp (-(a * t))) := by
              have := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ t * Real.exp (b * a * t))
              linarith
          _ ≤ (N * D_pin) * (4 / 3) := mul_le_mul_of_nonneg_left hexp_a_43 (by positivity)
          _ = (4 / 3) * N * D_pin := by ring
      · simp only [pin_cen, htpos, ↓reduceIte, norm_zero, mul_zero]; positivity
    have htri := mul_le_mul_of_nonneg_left (norm_add_le (K_pinQ t) (pin_cen t)) hwt0
    have hQp := hpin_pt t ht
    linarith
  · intro q; rw [hpin_eq]
    have hκa : 0 < (1 - c) * a := mul_pos h1c ha0
    have hwt_meas : AEStronglyMeasurable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)) volume :=
      ((continuous_abs.pow q).mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable
    let DomPin : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun t =>
      (N * D_pin) * (t ^ q * Real.exp (-((1 - c) * a * t)))
    have hDomPin_int : Integrable DomPin volume := by
      rw [integrable_indicator_iff measurableSet_Ioi]
      exact (Wave2.integrableOn_pow_mul_exp_neg_Ioi hκa q).const_mul _
    have hPin_le_Dom : ∀ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_pin t‖ ≤
        |t| ^ q * Real.exp (c * a * |t|) * ‖K_pinQ t‖ + DomPin t := fun t => by
      have hwt0 : 0 ≤ |t| ^ q * Real.exp (c * a * |t|) := by positivity
      have h1 := mul_le_mul_of_nonneg_left (norm_add_le (K_pinQ t) (pin_cen t)) hwt0
      have h2 : |t| ^ q * Real.exp (c * a * |t|) * ‖pin_cen t‖ ≤ DomPin t := by
        by_cases ht : 0 < t
        · simp only [DomPin, Set.indicator_of_mem (mem_Ioi.mpr ht), abs_of_pos ht,
            pin_cen, ht, ↓reduceIte, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)]
          have he : Real.exp (c * a * t) * Real.exp (-(a * t)) = Real.exp (-((1 - c) * a * t)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc t ^ q * Real.exp (c * a * t) * (Real.exp (-(a * t)) * ‖C_pin‖)
              ≤ t ^ q * Real.exp (c * a * t) * (Real.exp (-(a * t)) * (N * D_pin)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCpin (Real.exp_pos _).le) (by positivity)
            _ = (N * D_pin) * (t ^ q * (Real.exp (c * a * t) * Real.exp (-(a * t)))) := by ring
            _ = _ := by rw [he]
        · simp only [DomPin, Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
            pin_cen, ht, ↓reduceIte, norm_zero, mul_zero, le_rfl]
      linarith
    have hPin_int : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pin t‖) volume :=
      ((hpin_mom q).1.add hDomPin_int).mono'
        (hwt_meas.mul hKpin_cont.1.norm.aestronglyMeasurable)
        (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (by positivity)]; exact hPin_le_Dom t)
    refine ⟨hPin_int, ?_⟩
    have hDomPin_eval : ∫ t : ℝ, DomPin t ≤
        (1 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * M_q q * N * D_pin / a ^ q := by
      have hraw : ∫ t : ℝ, DomPin t ≤
          (1 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * N * D_pin / a ^ q := by
        dsimp only [DomPin]
        rw [integral_indicator measurableSet_Ioi, integral_const_mul, gamma_moment hκa q]
        have ha_pow : a ^ q ≤ a ^ (q + 1) := by
          rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) ha
        have hden_a : (1 - c) ^ (q + 1) * a ^ q ≤ ((1 - c) * a) ^ (q + 1) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left ha_pow (by positivity)
        calc (N * D_pin) * ((q.factorial : ℝ) / ((1 - c) * a) ^ (q + 1))
            ≤ (N * D_pin) * ((q.factorial : ℝ) / ((1 - c) ^ (q + 1) * a ^ q)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_a) (by positivity)
          _ = (1 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * N * D_pin / a ^ q := by
              field_simp [h1c.ne', ha0.ne']
      exact (hraw.trans (le_mul_of_one_le_right (by positivity) (hMq1 q))).trans_eq (by ring)
    calc ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_pin t‖
        ≤ ∫ t : ℝ, (|t| ^ q * Real.exp (c * a * |t|) * ‖K_pinQ t‖ + DomPin t) :=
          integral_mono hPin_int ((hpin_mom q).1.add hDomPin_int) hPin_le_Dom
      _ = (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_pinQ t‖) + ∫ t : ℝ, DomPin t :=
          integral_add (hpin_mom q).1 hDomPin_int
      _ ≤ N * (q.factorial : ℝ) * M_q q * D_pin / a ^ q +
          (1 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * M_q q * N * D_pin / a ^ q :=
          add_le_add (hpin_mom q).2 hDomPin_eval
      _ = ((1 + 1 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * M_q q) * N * D_pin / a ^ q := by ring

end BasisFreeFullArt

/-! ### Section 3: Global `Uobs`, `PiCenY0`, and Second-Derivative Integrability -/

section UobsAndPiCenY0

set_option maxHeartbeats 800000 in
/-- Global construction and exact characterization of `Actual.Uobs` and `Actual.PiCenY0` on the
vertical strip `U_strip = {z | |z.re| < a / 64}` via factorization at `z₀ = (3600 P²) * I`. -/
theorem Uobs_PiCenY0_strip {K K' : ℝ → ℝ → ℝ} {ν β M : ℝ}
    (ha : 0 < famA K K' ν β) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hP0 : 0 < famP K K' ν β)
    (hSph32 : sphere (0 : ℂ) (famA K K' ν β / 32) ⊆ nonEig (lin K K' ν β ha hν1 hν2.le))
    (hSph64 : sphere (0 : ℂ) (famA K K' ν β / 64) ⊆ nonEig (lin K K' ν β ha hν1 hν2.le))
    (hP64_eq : rieszP (res K K' ν β) 0 (famA K K' ν β / 64) = PiCen K K' ν β)
    (hU_out : ∀ z : ℂ, |z.re| < famA K K' ν β / 64 → famA K K' ν β / 32 ≤ ‖z‖ →
      z ∈ nonEig (lin K K' ν β ha hν1 hν2.le))
    (hspec_strip : ∃ lamS lamA : ℝ, ∀ z : ℂ, |z.re| < famA K K' ν β / 64 →
      z ∉ nonEig (lin K K' ν β ha hν1 hν2.le) → z = (lamS : ℂ) ∨ z = (lamA : ℂ))
    (hz₀_nonEig : (((3600 * famP K K' ν β ^ 2 : ℝ) : ℂ) * I) ∈ nonEig (lin K K' ν β ha hν1 hν2.le))
    {C_r0 : ℝ} (_hCr0 : 0 ≤ C_r0)
    (hR0_sup : ∀ g : X2Space (famA K K' ν β),
      R10.stripSup ha (famP K K' ν β) M
        (res K K' ν β (((3600 * famP K K' ν β ^ 2 : ℝ) : ℂ) * I) g) ≤ C_r0 * ‖g‖) :
    let a := famA K K' ν β
    let P := famP K K' ν β
    let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
    (∀ z ∈ U_strip, ∀ g : X2Space a,
      ∃ hU : R10.pairFormDomain ha (RQ K K' ν β z g),
        Uobs K K' ν β M z g = toY0 (M := M) ha (prof K K' ν β) hP0 (RQ K K' ν β z g) hU) ∧
    (∀ z ∈ U_strip,
      HasDerivAt (Uobs K K' ν β M) (-((Uobs K K' ν β M z).comp (RQ K K' ν β z))) z) ∧
    DifferentiableOn ℂ (Uobs K K' ν β M) U_strip ∧
    (∀ g : X2Space a,
      ∃ hU : R10.pairFormDomain ha (PiCen K K' ν β g),
        PiCenY0 K K' ν β M g = toY0 (M := M) ha (prof K K' ν β) hP0 (PiCen K K' ν β g) hU) ∧
    (∃ obsRes : ℂ → X2Space a →L[ℂ] Y0Space a P M,
      ContinuousOn obsRes (sphere (0 : ℂ) (a / 64)) ∧
      (∀ w ∈ sphere (0 : ℂ) (a / 64), ∀ g : X2Space a,
        ∃ hU : R10.pairFormDomain ha (res K K' ν β w g),
          obsRes w g = toY0 (M := M) ha (prof K K' ν β) hP0 (res K K' ν β w g) hU) ∧
      PiCenY0 K K' ν β M = ((2 * (π : ℂ) * I)⁻¹ • ∮ w in C(0, a / 64), obsRes w)) := by
  intro a P U_strip
  let Pr := prof K K' ν β
  let 𝓛 := lin K K' ν β ha hν1 hν2.le
  let z₀ : ℂ := ((3600 * P ^ 2 : ℝ) : ℂ) * I
  obtain ⟨HR, hRd, hOpen, hCpt, -⟩ := res_spec K K' ν β ha hν1 hν2.le
  obtain ⟨hRQ_diff, hRQ_deriv, -, -⟩ := RQ_strip_identities ha hν1 hν2.le hSph32 hU_out
  have hRQ_eq : ∀ z ∈ nonEig 𝓛, RQ K K' ν β z = res K K' ν β z * QCen K K' ν β :=
    fun z hz => SpecChain.reducedRes_eq_mul_Q HR (by positivity) hSph32 (hRd.continuousOn.mono hSph32) hz
  obtain ⟨lamS, lamA, hspec⟩ := hspec_strip
  have hRQ_fac : ∀ z : ℂ, |z.re| < a / 64 →
      RQ K K' ν β z = res K K' ν β z₀ * (QCen K K' ν β - (z - z₀) • RQ K K' ν β z) :=
    BurnRows.reducedRes_factor_strip HR hz₀_nonEig hRQ_diff hRQ_eq hspec
  -- `QCen * RQ z = RQ z` on `U_strip`
  have hQ_RQ : ∀ z ∈ U_strip, QCen K K' ν β * RQ K K' ν β z = RQ K K' ν β z := by
    obtain ⟨hP_idem, -, hP_comm, -, -, -, -⟩ :=
      riesz_package HR hOpen hRd hCpt (by positivity) hSph32
    change PiCen K K' ν β * PiCen K K' ν β = PiCen K K' ν β at hP_idem
    change ∀ w ∈ nonEig 𝓛, PiCen K K' ν β * res K K' ν β w = res K K' ν β w * PiCen K K' ν β at hP_comm
    have hQ_idem : QCen K K' ν β * QCen K K' ν β = QCen K K' ν β := by
      change (1 - PiCen K K' ν β) * (1 - PiCen K K' ν β) = 1 - PiCen K K' ν β
      rw [sub_mul, one_mul, mul_sub, mul_one, hP_idem]; abel
    have hQ_comm : ∀ w ∈ nonEig 𝓛, QCen K K' ν β * res K K' ν β w = res K K' ν β w * QCen K K' ν β :=
      fun w hw => by
        change (1 - PiCen K K' ν β) * res K K' ν β w = res K K' ν β w * (1 - PiCen K K' ν β)
        rw [sub_mul, mul_sub, one_mul, mul_one, hP_comm w hw]
    have hUopen : IsOpen U_strip := SpecChain.isOpen_vstrip (a / 64)
    intro z hz
    by_cases hzL : z ∈ nonEig 𝓛
    · rw [hRQ_eq z hzL, ← mul_assoc, hQ_comm z hzL, mul_assoc, hQ_idem]
    · have hzim : z.im = 0 := by rcases hspec z hz hzL with rfl | rfl <;> simp
      let wn : ℕ → ℂ := fun n => z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I
      have hw_lim : Tendsto wn atTop (𝓝 z) := by
        have h0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using
            (Complex.continuous_ofReal.tendsto 0 |>.comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const I
        simpa only [wn, add_zero] using tendsto_const_nhds.add h0
      have hw_eq : ∀ n : ℕ, QCen K K' ν β * RQ K K' ν β (wn n) = RQ K K' ν β (wn n) := fun n => by
        have hre : |(wn n).re| < a / 64 := by
          have hzr : |z.re| < a / 64 := hz
          simpa only [wn, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
            mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] using hzr
        have hwnL : wn n ∈ nonEig 𝓛 := by
          by_contra hnot
          have him : 0 < (wn n).im := by
            simp only [wn, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
              mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, hzim, zero_add]
            positivity
          rcases hspec (wn n) hre hnot with h1 | h1 <;> (rw [h1, Complex.ofReal_im] at him; exact lt_irrefl 0 him)
        rw [hRQ_eq (wn n) hwnL, ← mul_assoc, hQ_comm (wn n) hwnL, mul_assoc, hQ_idem]
      have hc1 : ContinuousAt (fun w => QCen K K' ν β * RQ K K' ν β w) z :=
        continuousAt_const.mul (hRQ_diff.continuousOn.continuousAt (hUopen.mem_nhds hz))
      have hc2 : ContinuousAt (RQ K K' ν β) z :=
        hRQ_diff.continuousOn.continuousAt (hUopen.mem_nhds hz)
      exact tendsto_nhds_unique ((hc1.tendsto.comp hw_lim).congr fun n => hw_eq n) (hc2.tendsto.comp hw_lim)
  -- Build constant bounded observation map `evalY0 : X2Space a →L[ℂ] Y0Space a P M` via `res z₀`
  have hR0_dom : ∀ g : X2Space a, R10.pairFormDomain ha (res K K' ν β z₀ g) := fun g =>
    R10.pairFormDomain.of_ouDomain (HR.mem z₀ hz₀_nonEig g)
  let evalR0_lin : X2Space a →ₗ[ℂ] BurnRows.ObsSpace P M :=
    { toFun := fun g => BurnRows.obsMap (M := M) ha hP0 (res K K' ν β z₀ g) (hR0_dom g)
      map_add' := fun u v => by
        refine BoundedContinuousFunction.ext fun x => Prod.ext ?_ ?_
        · show ouRep ha (res K K' ν β z₀ (u + v)).1 x.1 =
            ouRep ha (res K K' ν β z₀ u).1 x.1 + ouRep ha (res K K' ν β z₀ v).1 x.1
          rw [map_add, Prod.fst_add]
          exact ouRep_add_of_mem ha (hR0_dom u).1 (hR0_dom v).1
            (add_mem_formDomain ha (hR0_dom u).1 (hR0_dom v).1) x.2.1
        · show ouRep ha (res K K' ν β z₀ (u + v)).2 x.1 =
            ouRep ha (res K K' ν β z₀ u).2 x.1 + ouRep ha (res K K' ν β z₀ v).2 x.1
          rw [map_add, Prod.snd_add]
          exact ouRep_add_of_mem ha (hR0_dom u).2 (hR0_dom v).2
            (add_mem_formDomain ha (hR0_dom u).2 (hR0_dom v).2) x.2.1
      map_smul' := fun c u => by
        refine BoundedContinuousFunction.ext fun x => Prod.ext ?_ ?_
        · show ouRep ha (res K K' ν β z₀ (c • u)).1 x.1 = c * ouRep ha (res K K' ν β z₀ u).1 x.1
          rw [map_smul, Prod.smul_fst]
          exact ouRep_smul_of_mem ha c (hR0_dom u).1 (smul_mem_formDomain ha c (hR0_dom u).1) x.2.1
        · show ouRep ha (res K K' ν β z₀ (c • u)).2 x.1 = c * ouRep ha (res K K' ν β z₀ u).2 x.1
          rw [map_smul, Prod.smul_snd]
          exact ouRep_smul_of_mem ha c (hR0_dom u).2 (smul_mem_formDomain ha c (hR0_dom u).2) x.2.1 }
  let evalR0 : X2Space a →L[ℂ] BurnRows.ObsSpace P M :=
    evalR0_lin.mkContinuous C_r0 fun g => by
      show ‖BurnRows.obsMap (M := M) ha hP0 (res K K' ν β z₀ g) (hR0_dom g)‖ ≤ C_r0 * ‖g‖
      rw [BurnRows.norm_obsMap]; exact hR0_sup g
  let evalSE : X2Space a →L[ℂ] XSpace a :=
    (((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (Pr.SE.op : XSpace a →L[ℂ] XSpace a)).comp
      (ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a))
  let evalY0 : X2Space a →L[ℂ] Y0Space a P M := evalR0.prod (evalSE.comp (res K K' ν β z₀))
  have hevalY0_eq : ∀ g : X2Space a,
      evalY0 g = toY0 (M := M) ha Pr hP0 (res K K' ν β z₀ g) (hR0_dom g) := fun g => rfl
  -- Explicit `Uobs` on `U_strip`
  let S : ℂ → X2Space a →L[ℂ] X2Space a := fun z => QCen K K' ν β - (z - z₀) • RQ K K' ν β z
  let Uobs_exp : ℂ → X2Space a →L[ℂ] Y0Space a P M := fun z => evalY0.comp (S z)
  have hUobs_spec : ∀ z ∈ U_strip, ∀ g : X2Space a,
      ∃ hU : R10.pairFormDomain ha (RQ K K' ν β z g),
        Uobs_exp z g = toY0 (M := M) ha Pr hP0 (RQ K K' ν β z g) hU := fun z hz g => by
    have hfac := congrArg (fun T : X2Space a →L[ℂ] X2Space a => T g) (hRQ_fac z hz)
    change RQ K K' ν β z g = res K K' ν β z₀ (S z g) at hfac
    refine ⟨by rw [hfac]; exact hR0_dom (S z g), ?_⟩
    change evalY0 (S z g) = _
    rw [hevalY0_eq (S z g)]
    exact toY0_congr_vec hfac.symm _ _
  have hUobs_eq : ∀ z ∈ U_strip, Uobs K K' ν β M z = Uobs_exp z := fun z hz =>
    Uobs_eq_of_spec ha hP0 (Uobs_exp z) (hUobs_spec z hz)
  have hUobs_deriv : ∀ z ∈ U_strip,
      HasDerivAt (Uobs K K' ν β M) (-((Uobs K K' ν β M z).comp (RQ K K' ν β z))) z := by
    intro z hz
    have hUopen : IsOpen U_strip := SpecChain.isOpen_vstrip (a / 64)
    have hev : Uobs K K' ν β M =ᶠ[𝓝 z] Uobs_exp := by
      filter_upwards [hUopen.mem_nhds hz] with w hw
      exact hUobs_eq w hw
    have hd1 : HasDerivAt (fun w : ℂ => w - z₀) 1 z := (hasDerivAt_id z).sub_const z₀
    have hdS : HasDerivAt S (-(S z * RQ K K' ν β z)) z := by
      have hsm := (hd1.smul (hRQ_deriv z hz)).const_sub (QCen K K' ν β)
      refine hsm.congr_deriv ?_
      have hq := hQ_RQ z hz
      refine ContinuousLinearMap.ext fun u => ?_
      change -((z - z₀) • -((RQ K K' ν β z) ((RQ K K' ν β z) u)) + (1 : ℂ) • (RQ K K' ν β z) u) =
        -((QCen K K' ν β ((RQ K K' ν β z) u) - (z - z₀) • (RQ K K' ν β z ((RQ K K' ν β z) u))))
      have hqu : QCen K K' ν β (RQ K K' ν β z u) = RQ K K' ν β z u :=
        congrArg (fun T : X2Space a →L[ℂ] X2Space a => T u) hq
      rw [hqu, one_smul, smul_neg, neg_add, neg_neg, neg_sub]
      abel
    let compL_eval : (X2Space a →L[ℂ] X2Space a) →L[ℂ] (X2Space a →L[ℂ] Y0Space a P M) :=
      (ContinuousLinearMap.compL ℂ (X2Space a) (X2Space a) (Y0Space a P M)) evalY0
    have hdU : HasDerivAt Uobs_exp (compL_eval (-(S z * RQ K K' ν β z))) z :=
      compL_eval.hasFDerivAt.comp_hasDerivAt z hdS
    refine (hdU.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hUobs_eq z hz]
    refine ContinuousLinearMap.ext fun u => ?_
    change evalY0 (-(S z (RQ K K' ν β z u))) = -(evalY0 (S z (RQ K K' ν β z u)))
    exact map_neg evalY0 _
  -- Explicit `obsRes` on `sphere 0 (a / 64)` and `PiCenY0`
  let S_res : ℂ → X2Space a →L[ℂ] X2Space a := fun w =>
    (1 : X2Space a →L[ℂ] X2Space a) - (w - z₀) • res K K' ν β w
  let obsRes : ℂ → X2Space a →L[ℂ] Y0Space a P M := fun w => evalY0.comp (S_res w)
  have hSres_cont : ContinuousOn S_res (sphere (0 : ℂ) (a / 64)) :=
    continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).smul (hRd.continuousOn.mono hSph64))
  let compL_eval : (X2Space a →L[ℂ] X2Space a) →L[ℂ] (X2Space a →L[ℂ] Y0Space a P M) :=
    (ContinuousLinearMap.compL ℂ (X2Space a) (X2Space a) (Y0Space a P M)) evalY0
  have hobsRes_cont : ContinuousOn obsRes (sphere (0 : ℂ) (a / 64)) :=
    compL_eval.continuous.comp_continuousOn hSres_cont
  have hres_fac : ∀ w ∈ sphere (0 : ℂ) (a / 64), res K K' ν β w = res K K' ν β z₀ * S_res w :=
    fun w hw => BurnRows.resolvent_id_alg HR hz₀_nonEig (hSph64 hw)
  have hobsRes_spec : ∀ w ∈ sphere (0 : ℂ) (a / 64), ∀ g : X2Space a,
      ∃ hU : R10.pairFormDomain ha (res K K' ν β w g),
        obsRes w g = toY0 (M := M) ha Pr hP0 (res K K' ν β w g) hU := fun w hw g => by
    have hfac := congrArg (fun T : X2Space a →L[ℂ] X2Space a => T g) (hres_fac w hw)
    change res K K' ν β w g = res K K' ν β z₀ (S_res w g) at hfac
    refine ⟨by rw [hfac]; exact hR0_dom (S_res w g), ?_⟩
    change evalY0 (S_res w g) = _
    rw [hevalY0_eq (S_res w g)]
    exact toY0_congr_vec hfac.symm _ _
  let S_cen : X2Space a →L[ℂ] X2Space a :=
    (2 * (π : ℂ) * I)⁻¹ • ∮ w in C(0, a / 64), S_res w
  have hSres_ci : CircleIntegrable S_res 0 (a / 64) := hSres_cont.circleIntegrable (by positivity)
  have hPi_fac : PiCen K K' ν β = res K K' ν β z₀ * S_cen := by
    rw [← hP64_eq]
    change (2 * (π : ℂ) * I)⁻¹ • ∮ w in C(0, a / 64), (1 : ℂ) • res K K' ν β w = _
    let compR0 := (ContinuousLinearMap.compL ℂ (X2Space a) (X2Space a) (X2Space a)) (res K K' ν β z₀)
    have hcomp := clm_circleIntegral compR0 hSres_ci
    have heq_int : (∮ w in C(0, a / 64), (1 : ℂ) • res K K' ν β w) =
        ∮ w in C(0, a / 64), compR0 (S_res w) :=
      circleIntegral.integral_congr (by positivity) fun w hw => by
        rw [one_smul, hres_fac w hw]; rfl
    rw [heq_int, hcomp]
    refine ContinuousLinearMap.ext fun g => ?_
    change (2 * (π : ℂ) * I)⁻¹ • res K K' ν β z₀ ((∮ w in C(0, a / 64), S_res w) g) =
      res K K' ν β z₀ ((2 * (π : ℂ) * I)⁻¹ • (∮ w in C(0, a / 64), S_res w) g)
    rw [map_smul]
  have hPiCenY0_eq_comp : PiCenY0 K K' ν β M = evalY0.comp S_cen := by
    refine PiCenY0_eq_of_spec ha hP0 (evalY0.comp S_cen) fun g => ?_
    have hfac := congrArg (fun T : X2Space a →L[ℂ] X2Space a => T g) hPi_fac
    change PiCen K K' ν β g = res K K' ν β z₀ (S_cen g) at hfac
    refine ⟨by rw [hfac]; exact hR0_dom (S_cen g), ?_⟩
    change evalY0 (S_cen g) = _
    rw [hevalY0_eq (S_cen g)]
    exact toY0_congr_vec hfac.symm _ _
  have hPiCenY0_int : PiCenY0 K K' ν β M = (2 * (π : ℂ) * I)⁻¹ • ∮ w in C(0, a / 64), obsRes w := by
    rw [hPiCenY0_eq_comp]
    have hcomp := clm_circleIntegral compL_eval hSres_ci
    change compL_eval ((2 * (π : ℂ) * I)⁻¹ • ∮ w in C(0, a / 64), S_res w) = _
    rw [map_smul, ← hcomp]
    rfl
  refine ⟨fun z hz => by rw [hUobs_eq z hz]; exact hUobs_spec z hz,
    hUobs_deriv,
    fun z hz => (hUobs_deriv z hz).differentiableAt.differentiableWithinAt,
    fun g => ?_,
    ⟨obsRes, hobsRes_cont, hobsRes_spec, hPiCenY0_int⟩⟩
  rw [hPiCenY0_eq_comp]
  have hfac := congrArg (fun T : X2Space a →L[ℂ] X2Space a => T g) hPi_fac
  change PiCen K K' ν β g = res K K' ν β z₀ (S_cen g) at hfac
  refine ⟨by rw [hfac]; exact hR0_dom (S_cen g), ?_⟩
  change evalY0 (S_cen g) = _
  rw [hevalY0_eq (S_cen g)]
  exact toY0_congr_vec hfac.symm _ _

set_option maxHeartbeats 1200000 in
/-- Second-derivative integrability along `i ℝ` for `Actual.pinM` and `Actual.Mord` at every
rate `ϖ > 0`, once `RQ` and `Uobs` satisfy their strip ODEs and high-frequency decay bounds. -/
lemma Mord_pinM_second_deriv_integrable {K K' : ℝ → ℝ → ℝ} {ν β M ϖ : ℝ} {ω_pin : ℝ → ℝ}
    (ha : 0 < famA K K' ν β) (hϖ : 0 < ϖ)
    (hRQ_d : ∀ z : ℂ, |z.re| < famA K K' ν β / 64 →
      HasDerivAt (RQ K K' ν β) (-(RQ K K' ν β z * RQ K K' ν β z)) z)
    (hU_d : ∀ z : ℂ, |z.re| < famA K K' ν β / 64 →
      HasDerivAt (Uobs K K' ν β M) (-((Uobs K K' ν β M z).comp (RQ K K' ν β z))) z)
    {R_hi C_R C_U : ℝ} (hR_hi : 1 ≤ R_hi) (hCR : 0 ≤ C_R) (hCU : 0 ≤ C_U)
    (hRQ_hi : ∀ η : ℝ, R_hi ≤ |η| → ‖RQ K K' ν β ((η : ℂ) * I)‖ ≤ C_R / |η|)
    (hU_hi : ∀ η : ℝ, R_hi ≤ |η| → ‖Uobs K K' ν β M ((η : ℂ) * I)‖ ≤ C_U / |η| ^ (3 / 4 : ℝ)) :
    Integrable (deriv (deriv (fun η : ℝ => pinM K K' ν β M ω_pin ((η : ℂ) * I)))) volume ∧
    Integrable (deriv (deriv (fun η : ℝ => Mord K K' ν β M ω_pin ϖ ((η : ℂ) * I)))) volume := by
  let a := famA K K' ν β
  let P := famP K K' ν β
  let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
  let V : Set ℂ := U_strip ∩ {z : ℂ | -(ϖ / 2) < z.re}
  have hV_open : IsOpen V :=
    (SpecChain.isOpen_vstrip (a / 64)).inter (isOpen_lt continuous_const Complex.continuous_re)
  have hI_in_V : ∀ η : ℝ, (η : ℂ) * I ∈ V := fun η => by
    refine ⟨?_, ?_⟩
    · show |((η : ℂ) * I).re| < a / 64; simp; positivity
    · show -(ϖ / 2) < ((η : ℂ) * I).re; simp; positivity
  -- Helper: real second derivative along `i ℝ` equals `- (iteratedDeriv 2 F (η * I))`
  have hreal_d2 : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (F : ℂ → E), DifferentiableOn ℂ F V →
      ∀ η : ℝ, deriv (deriv (fun t : ℝ => F ((t : ℂ) * I))) η = -(deriv (deriv F) ((η : ℂ) * I)) := by
    intro E _ _ _ F hF η
    have hd_line : ∀ (G : ℂ → E), DifferentiableOn ℂ G V → ∀ t : ℝ,
        HasDerivAt (fun s : ℝ => G ((s : ℂ) * I)) (I • deriv G ((t : ℂ) * I)) t := by
      intro G hG t
      have hg : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I
      have hG_at : HasDerivAt G (deriv G ((t : ℂ) * I)) ((t : ℂ) * I) :=
        (hG.differentiableAt (hV_open.mem_nhds (hI_in_V t))).hasDerivAt
      have h1 : HasFDerivAt G (ContinuousLinearMap.toSpanSingleton ℂ (deriv G ((t : ℂ) * I)))
          ((t : ℂ) * I) := hasDerivAt_iff_hasFDerivAt.mp hG_at
      have h2 : HasFDerivAt (fun s : ℝ => (s : ℂ) * I)
          (ContinuousLinearMap.toSpanSingleton ℝ I) t := hasDerivAt_iff_hasFDerivAt.mp hg
      have hcomp := (h1.restrictScalars ℝ).comp t h2
      rw [hasDerivAt_iff_hasFDerivAt]
      have hclm : ContinuousLinearMap.toSpanSingleton ℝ (I • deriv G ((t : ℂ) * I)) =
          (ContinuousLinearMap.toSpanSingleton ℂ (deriv G ((t : ℂ) * I))).restrictScalars ℝ ∘L
            ContinuousLinearMap.toSpanSingleton ℝ I := by ext; simp
      rw [hclm]; exact hcomp
    have hF1 : DifferentiableOn ℂ (deriv F) V := hF.deriv hV_open
    have hderiv1 : deriv (fun t : ℝ => F ((t : ℂ) * I)) = fun t : ℝ => I • deriv F ((t : ℂ) * I) :=
      funext fun t => (hd_line F hF t).deriv
    rw [hderiv1]
    have hd2 : HasDerivAt (fun t : ℝ => I • deriv F ((t : ℂ) * I))
        (I • (I • deriv (deriv F) ((η : ℂ) * I))) η :=
      (hd_line (deriv F) hF1 η).const_smul I
    rw [hd2.deriv, smul_smul, Complex.I_mul_I, neg_one_smul]
  -- Explicit complex derivatives of `Uobs`, `pinM`, `φ₁`, `kM`, `vM`, `WM` on `V`
  have hU_diff : DifferentiableOn ℂ (Uobs K K' ν β M) V := fun z hz =>
    (hU_d z hz.1).differentiableAt.differentiableWithinAt
  have hRQ_diff : DifferentiableOn ℂ (RQ K K' ν β) V := fun z hz =>
    (hRQ_d z hz.1).differentiableAt.differentiableWithinAt
  have hU_d2 : ∀ z ∈ V,
      deriv (deriv (Uobs K K' ν β M)) z =
        (2 : ℂ) • (((Uobs K K' ν β M z).comp (RQ K K' ν β z)).comp (RQ K K' ν β z)) := by
    intro z hz
    have hev : deriv (Uobs K K' ν β M) =ᶠ[𝓝 z]
        fun w => -((Uobs K K' ν β M w).comp (RQ K K' ν β w)) := by
      filter_upwards [hV_open.mem_nhds hz] with w hw
      exact (hU_d w hw.1).deriv
    have hcomp_d : HasDerivAt (fun w => (Uobs K K' ν β M w).comp (RQ K K' ν β w))
        ((-((Uobs K K' ν β M z).comp (RQ K K' ν β z))).comp (RQ K K' ν β z) +
          (Uobs K K' ν β M z).comp (-(RQ K K' ν β z * RQ K K' ν β z))) z := by
      let compOp := ContinuousLinearMap.compL ℂ (X2Space a) (X2Space a) (Y0Space a P M)
      have hbl : IsBoundedBilinearMap ℂ (fun p : (X2Space a →L[ℂ] Y0Space a P M) × (X2Space a →L[ℂ] X2Space a) =>
          compOp p.1 p.2) := compOp.isBoundedBilinearMap
      have hd := (hbl.hasFDerivAt (Uobs K K' ν β M z, RQ K K' ν β z)).comp_hasDerivAt z
        ((hU_d z hz.1).prodMk (hRQ_d z hz.1))
      refine hd.congr_deriv ?_
      refine ContinuousLinearMap.ext fun u => ?_
      change (Uobs K K' ν β M z) ((-(RQ K K' ν β z * RQ K K' ν β z)) u) +
          (-((Uobs K K' ν β M z).comp (RQ K K' ν β z))) (RQ K K' ν β z u) = _
      simp only [add_comm]
      rfl
    have hneg := (hcomp_d.neg.congr_of_eventuallyEq hev).deriv
    rw [hneg]
    refine ContinuousLinearMap.ext fun u => ?_
    change -(-(Uobs K K' ν β M z (RQ K K' ν β z (RQ K K' ν β z u))) +
        Uobs K K' ν β M z (-(RQ K K' ν β z (RQ K K' ν β z u)))) =
      (2 : ℂ) • Uobs K K' ν β M z (RQ K K' ν β z (RQ K K' ν β z u))
    rw [map_neg, ← neg_add, neg_neg, two_smul]
  -- `Uobs''(iη)` is integrable
  have hU_d2_int : Integrable (fun η : ℝ => -(deriv (deriv (Uobs K K' ν β M)) ((η : ℂ) * I))) volume := by
    have hcont : Continuous (fun η : ℝ => -(deriv (deriv (Uobs K K' ν β M)) ((η : ℂ) * I))) :=
      (((hU_diff.deriv hV_open).deriv hV_open).continuousOn.comp_continuous
        (Complex.continuous_ofReal.mul continuous_const) hI_in_V).neg
    refine integrable_of_cont_and_inv_sq_tail hcont hR_hi (by positivity : 0 ≤ 2 * C_U * C_R ^ 2)
      fun η hη => ?_
    rw [norm_neg, hU_d2 _ (hI_in_V η), norm_smul, Complex.norm_ofNat]
    have h1 : ‖((Uobs K K' ν β M ((η : ℂ) * I)).comp (RQ K K' ν β ((η : ℂ) * I))).comp
        (RQ K K' ν β ((η : ℂ) * I))‖ ≤
        ‖Uobs K K' ν β M ((η : ℂ) * I)‖ * ‖RQ K K' ν β ((η : ℂ) * I)‖ ^ 2 := by
      calc _ ≤ ‖(Uobs K K' ν β M ((η : ℂ) * I)).comp (RQ K K' ν β ((η : ℂ) * I))‖ *
              ‖RQ K K' ν β ((η : ℂ) * I)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖Uobs K K' ν β M ((η : ℂ) * I)‖ * ‖RQ K K' ν β ((η : ℂ) * I)‖) *
              ‖RQ K K' ν β ((η : ℂ) * I)‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ = _ := by ring
    have hη1 : 1 ≤ |η| := hR_hi.trans hη
    have hη0 : 0 < |η| := by linarith
    have hrpow1 : 1 ≤ |η| ^ (3 / 4 : ℝ) := Real.one_le_rpow hη1 (by norm_num)
    have hU_bd : ‖Uobs K K' ν β M ((η : ℂ) * I)‖ ≤ C_U := by
      calc ‖Uobs K K' ν β M ((η : ℂ) * I)‖ ≤ C_U / |η| ^ (3 / 4 : ℝ) := hU_hi η hη
        _ ≤ C_U / 1 := div_le_div_of_nonneg_left hCU zero_lt_one hrpow1
        _ = C_U := div_one C_U
    have hR_bd : ‖RQ K K' ν β ((η : ℂ) * I)‖ ^ 2 ≤ (C_R / |η|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hRQ_hi η hη) 2
    calc 2 * ‖((Uobs K K' ν β M ((η : ℂ) * I)).comp (RQ K K' ν β ((η : ℂ) * I))).comp
            (RQ K K' ν β ((η : ℂ) * I))‖
        ≤ 2 * (‖Uobs K K' ν β M ((η : ℂ) * I)‖ * ‖RQ K K' ν β ((η : ℂ) * I)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 2 * (C_U * (C_R / |η|) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hU_bd hR_bd (sq_nonneg _) hCU) (by norm_num)
      _ = 2 * C_U * C_R ^ 2 / |η| ^ 2 := by rw [div_pow]; ring
  -- `pinM` derivatives via `pinY0 ∘ Uobs`
  let L_pin : (X2Space a →L[ℂ] Y0Space a P M) →L[ℂ] (X2Space a →L[ℂ] ℂ) :=
    (ContinuousLinearMap.compL ℂ (X2Space a) (Y0Space a P M) ℂ) (pinY0 K K' ν β M ω_pin)
  have hpin_eq : pinM K K' ν β M ω_pin = fun z => L_pin (Uobs K K' ν β M z) := rfl
  have hpin_diff : DifferentiableOn ℂ (pinM K K' ν β M ω_pin) V :=
    L_pin.differentiable.comp_differentiableOn hU_diff
  have hpin_d1 : ∀ z ∈ V, deriv (pinM K K' ν β M ω_pin) z = L_pin (deriv (Uobs K K' ν β M) z) :=
    fun z hz => (L_pin.hasFDerivAt.comp_hasDerivAt z
      (hU_diff.differentiableAt (hV_open.mem_nhds hz)).hasDerivAt).deriv
  have hpin_d2 : ∀ z ∈ V,
      deriv (deriv (pinM K K' ν β M ω_pin)) z = L_pin (deriv (deriv (Uobs K K' ν β M)) z) := by
    intro z hz
    have hev : deriv (pinM K K' ν β M ω_pin) =ᶠ[𝓝 z] fun w => L_pin (deriv (Uobs K K' ν β M) w) := by
      filter_upwards [hV_open.mem_nhds hz] with w hw; exact hpin_d1 w hw
    exact ((L_pin.hasFDerivAt.comp_hasDerivAt z
      ((hU_diff.deriv hV_open).differentiableAt (hV_open.mem_nhds hz)).hasDerivAt).congr_of_eventuallyEq hev).deriv
  have hpin_real_d2 : Integrable (deriv (deriv (fun η : ℝ => pinM K K' ν β M ω_pin ((η : ℂ) * I)))) volume := by
    have heq : deriv (deriv (fun η : ℝ => pinM K K' ν β M ω_pin ((η : ℂ) * I))) =
        fun η : ℝ => L_pin (-(deriv (deriv (Uobs K K' ν β M)) ((η : ℂ) * I))) := by
      funext η
      rw [hreal_d2 _ hpin_diff η, hpin_d2 _ (hI_in_V η), map_neg]
    rw [heq]; exact L_pin.integrable_comp hU_d2_int
  -- `kM` derivatives via `φ₁(z) = ϖ / (z + ϖ)` and Leibniz rule on `V`
  let φ₁ : ℂ → ℂ := fun z => (ϖ : ℂ) / (z + (ϖ : ℂ))
  have hneϖ : ∀ z ∈ V, z + (ϖ : ℂ) ≠ 0 := fun z hz h0 => by
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
    have hre : -(ϖ / 2) < z.re := hz.2
    linarith
  have hφ₁_d1 : ∀ z ∈ V, HasDerivAt φ₁ (-((ϖ : ℂ) / (z + (ϖ : ℂ)) ^ 2)) z := fun z hz => by
    have hd := (hasDerivAt_const z (ϖ : ℂ)).div ((hasDerivAt_id z).add_const (ϖ : ℂ)) (hneϖ z hz)
    refine hd.congr_deriv ?_; simp only [id_eq]; ring
  have hφ₁_d2 : ∀ z ∈ V, HasDerivAt (deriv φ₁) (2 * (ϖ : ℂ) / (z + (ϖ : ℂ)) ^ 3) z := fun z hz => by
    have hev : deriv φ₁ =ᶠ[𝓝 z] fun w => -((ϖ : ℂ) / (w + (ϖ : ℂ)) ^ 2) := by
      filter_upwards [hV_open.mem_nhds hz] with w hw; exact (hφ₁_d1 w hw).deriv
    have hpow : HasDerivAt (fun w : ℂ => (w + (ϖ : ℂ)) ^ 2) (2 * (z + (ϖ : ℂ))) z := by
      have h := ((hasDerivAt_id z).add_const (ϖ : ℂ)).pow 2
      change HasDerivAt (fun w : ℂ => (w + (ϖ : ℂ)) ^ 2) _ z at h
      exact h.congr_deriv (by simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one])
    have hd := ((hasDerivAt_const z (ϖ : ℂ)).div hpow (pow_ne_zero 2 (hneϖ z hz))).neg
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    field_simp [hneϖ z hz]; ring
  have hφ₁_diff : DifferentiableOn ℂ φ₁ V := fun z hz => (hφ₁_d1 z hz).differentiableAt.differentiableWithinAt
  have hk_diff : DifferentiableOn ℂ (kM K K' ν β M ω_pin ϖ) V := hφ₁_diff.smul hpin_diff
  have hk_d2 : ∀ z ∈ V,
      deriv (deriv (kM K K' ν β M ω_pin ϖ)) z =
        (2 * (ϖ : ℂ) / (z + (ϖ : ℂ)) ^ 3) • pinM K K' ν β M ω_pin z +
        (2 : ℂ) • ((-((ϖ : ℂ) / (z + (ϖ : ℂ)) ^ 2)) • deriv (pinM K K' ν β M ω_pin) z) +
        φ₁ z • deriv (deriv (pinM K K' ν β M ω_pin)) z := by
    intro z hz
    have hev1 : deriv (kM K K' ν β M ω_pin ϖ) =ᶠ[𝓝 z]
        fun w => deriv φ₁ w • pinM K K' ν β M ω_pin w + φ₁ w • deriv (pinM K K' ν β M ω_pin) w := by
      filter_upwards [hV_open.mem_nhds hz] with w hw
      have hd := (hφ₁_d1 w hw).smul (hpin_diff.differentiableAt (hV_open.mem_nhds hw)).hasDerivAt
      change deriv (φ₁ • pinM K K' ν β M ω_pin) w = _
      rw [hd.deriv, (hφ₁_d1 w hw).deriv]
      abel
    have hda := (hφ₁_d2 z hz).smul (hpin_diff.differentiableAt (hV_open.mem_nhds hz)).hasDerivAt
    have hdb := (hφ₁_d1 z hz).smul ((hpin_diff.deriv hV_open).differentiableAt (hV_open.mem_nhds hz)).hasDerivAt
    have hd2 := ((hda.add hdb).congr_of_eventuallyEq hev1).deriv
    have h2s : ∀ v : X2Space a →L[ℂ] ℂ, (2 : ℂ) • v = v + v := fun v =>
      ContinuousLinearMap.ext fun u => by simp only [add_apply, smul_apply, smul_eq_mul]; ring
    rw [hd2, (hφ₁_d1 z hz).deriv, h2s]
    abel
  have hk_real_d2 : Integrable (deriv (deriv (fun η : ℝ => kM K K' ν β M ω_pin ϖ ((η : ℂ) * I)))) volume := by
    have hcont : Continuous (deriv (deriv (fun η : ℝ => kM K K' ν β M ω_pin ϖ ((η : ℂ) * I)))) := by
      have heq : deriv (deriv (fun η : ℝ => kM K K' ν β M ω_pin ϖ ((η : ℂ) * I))) =
          fun η : ℝ => -(deriv (deriv (kM K K' ν β M ω_pin ϖ)) ((η : ℂ) * I)) :=
        funext fun η => hreal_d2 _ hk_diff η
      rw [heq]
      exact (((hk_diff.deriv hV_open).deriv hV_open).continuousOn.comp_continuous
        (Complex.continuous_ofReal.mul continuous_const) hI_in_V).neg
    set C_k : ℝ := 2 * ϖ * ‖L_pin‖ * C_U + 2 * ϖ * ‖L_pin‖ * C_U * C_R + ‖L_pin‖ * (2 * C_U * C_R ^ 2)
    refine integrable_of_cont_and_inv_sq_tail hcont hR_hi (C := C_k) (by positivity) fun η hη => ?_
    rw [hreal_d2 _ hk_diff η, norm_neg, hk_d2 _ (hI_in_V η)]
    have hη1 : 1 ≤ |η| := hR_hi.trans hη
    have hη0 : 0 < |η| := by linarith
    have hden_ge_η : |η| ≤ ‖(η : ℂ) * I + (ϖ : ℂ)‖ := by
      have h1 := Complex.abs_im_le_norm ((η : ℂ) * I + (ϖ : ℂ))
      simpa using h1
    have hden_ge_ϖ : ϖ ≤ ‖(η : ℂ) * I + (ϖ : ℂ)‖ := by
      have h1 := Complex.abs_re_le_norm ((η : ℂ) * I + (ϖ : ℂ))
      simpa [abs_of_pos hϖ] using h1
    have hU_bd : ‖Uobs K K' ν β M ((η : ℂ) * I)‖ ≤ C_U := by
      calc ‖Uobs K K' ν β M ((η : ℂ) * I)‖ ≤ C_U / |η| ^ (3 / 4 : ℝ) := hU_hi η hη
        _ ≤ C_U / 1 := div_le_div_of_nonneg_left hCU zero_lt_one (Real.one_le_rpow hη1 (by norm_num))
        _ = C_U := div_one C_U
    have hR_bd := hRQ_hi η hη
    have hpin0 : ‖pinM K K' ν β M ω_pin ((η : ℂ) * I)‖ ≤ ‖L_pin‖ * C_U :=
      (L_pin.le_opNorm _).trans (mul_le_mul_of_nonneg_left hU_bd (norm_nonneg _))
    have hpin1 : ‖deriv (pinM K K' ν β M ω_pin) ((η : ℂ) * I)‖ ≤ ‖L_pin‖ * (C_U * (C_R / |η|)) := by
      rw [hpin_d1 _ (hI_in_V η), (hU_d _ (hI_in_V η).1).deriv, map_neg, norm_neg]
      refine (L_pin.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hU_bd hR_bd (norm_nonneg _) hCU)
    have hpin2 : ‖deriv (deriv (pinM K K' ν β M ω_pin)) ((η : ℂ) * I)‖ ≤
        ‖L_pin‖ * (2 * C_U * C_R ^ 2 / |η| ^ 2) := by
      rw [hpin_d2 _ (hI_in_V η), hU_d2 _ (hI_in_V η)]
      refine (L_pin.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [norm_smul, Complex.norm_ofNat]
      have hcomp : ‖((Uobs K K' ν β M ((η : ℂ) * I)).comp (RQ K K' ν β ((η : ℂ) * I))).comp
          (RQ K K' ν β ((η : ℂ) * I))‖ ≤
          ‖Uobs K K' ν β M ((η : ℂ) * I)‖ * ‖RQ K K' ν β ((η : ℂ) * I)‖ ^ 2 := by
        calc _ ≤ ‖(Uobs K K' ν β M ((η : ℂ) * I)).comp (RQ K K' ν β ((η : ℂ) * I))‖ *
                ‖RQ K K' ν β ((η : ℂ) * I)‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (‖Uobs K K' ν β M ((η : ℂ) * I)‖ * ‖RQ K K' ν β ((η : ℂ) * I)‖) *
                ‖RQ K K' ν β ((η : ℂ) * I)‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
          _ = _ := by ring
      calc 2 * ‖_‖ ≤ 2 * (‖Uobs K K' ν β M ((η : ℂ) * I)‖ * ‖RQ K K' ν β ((η : ℂ) * I)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcomp (by norm_num)
        _ ≤ 2 * (C_U * (C_R / |η|) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hU_bd (pow_le_pow_left₀ (norm_nonneg _) hR_bd 2)
              (sq_nonneg _) hCU) (by norm_num)
        _ = 2 * C_U * C_R ^ 2 / |η| ^ 2 := by rw [div_pow]; ring
    have htri := (norm_add_le
        ((2 * (ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ)) ^ 3) • pinM K K' ν β M ω_pin ((η : ℂ) * I) +
          (2 : ℂ) • ((-((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ)) ^ 2)) •
            deriv (pinM K K' ν β M ω_pin) ((η : ℂ) * I)))
        (φ₁ ((η : ℂ) * I) • deriv (deriv (pinM K K' ν β M ω_pin)) ((η : ℂ) * I))).trans
      (add_le_add (norm_add_le
        ((2 * (ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ)) ^ 3) • pinM K K' ν β M ω_pin ((η : ℂ) * I))
        ((2 : ℂ) • ((-((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ)) ^ 2)) •
          deriv (pinM K K' ν β M ω_pin) ((η : ℂ) * I)))) le_rfl)
    have ht1 : ‖(2 * (ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ)) ^ 3) • pinM K K' ν β M ω_pin ((η : ℂ) * I)‖ ≤
        (2 * ϖ * ‖L_pin‖ * C_U) / |η| ^ 2 := by
      rw [norm_smul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hϖ, norm_pow]
      have hden3 : |η| ^ 2 ≤ ‖(η : ℂ) * I + (ϖ : ℂ)‖ ^ 3 :=
        (pow_le_pow_right₀ hη1 (by omega : 2 ≤ 3)).trans (pow_le_pow_left₀ hη0.le hden_ge_η 3)
      calc (2 * ϖ / ‖(η : ℂ) * I + (ϖ : ℂ)‖ ^ 3) * ‖pinM K K' ν β M ω_pin ((η : ℂ) * I)‖
          ≤ (2 * ϖ / |η| ^ 2) * (‖L_pin‖ * C_U) :=
            mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hden3) hpin0
              (norm_nonneg _) (by positivity)
        _ = (2 * ϖ * ‖L_pin‖ * C_U) / |η| ^ 2 := by ring
    have ht2 : ‖(2 : ℂ) • ((-((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ)) ^ 2)) •
        deriv (pinM K K' ν β M ω_pin) ((η : ℂ) * I))‖ ≤
        (2 * ϖ * ‖L_pin‖ * C_U * C_R) / |η| ^ 2 := by
      rw [norm_smul, Complex.norm_ofNat, norm_smul, norm_neg, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hϖ, norm_pow]
      have hden2 : |η| ^ 2 ≤ ‖(η : ℂ) * I + (ϖ : ℂ)‖ ^ 2 := pow_le_pow_left₀ hη0.le hden_ge_η 2
      have h1le : C_R / |η| ≤ C_R := by
        calc C_R / |η| ≤ C_R / 1 := div_le_div_of_nonneg_left hCR zero_lt_one hη1
          _ = C_R := div_one C_R
      calc 2 * ((ϖ / ‖(η : ℂ) * I + (ϖ : ℂ)‖ ^ 2) * ‖deriv (pinM K K' ν β M ω_pin) ((η : ℂ) * I)‖)
          ≤ 2 * ((ϖ / |η| ^ 2) * (‖L_pin‖ * (C_U * C_R))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul
              (div_le_div_of_nonneg_left hϖ.le (by positivity) hden2)
              (hpin1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1le hCU) (norm_nonneg L_pin)))
              (norm_nonneg _) (by positivity)) (by norm_num)
        _ = (2 * ϖ * ‖L_pin‖ * C_U * C_R) / |η| ^ 2 := by ring
    have ht3 : ‖φ₁ ((η : ℂ) * I) • deriv (deriv (pinM K K' ν β M ω_pin)) ((η : ℂ) * I)‖ ≤
        (‖L_pin‖ * (2 * C_U * C_R ^ 2)) / |η| ^ 2 := by
      rw [norm_smul]
      have hφ1 : ‖φ₁ ((η : ℂ) * I)‖ ≤ 1 := by
        dsimp only [φ₁]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hϖ]
        exact (div_le_one (lt_of_lt_of_le hϖ hden_ge_ϖ)).mpr hden_ge_ϖ
      calc ‖φ₁ ((η : ℂ) * I)‖ * ‖deriv (deriv (pinM K K' ν β M ω_pin)) ((η : ℂ) * I)‖
          ≤ 1 * (‖L_pin‖ * (2 * C_U * C_R ^ 2 / |η| ^ 2)) :=
            mul_le_mul hφ1 hpin2 (norm_nonneg _) zero_le_one
        _ = (‖L_pin‖ * (2 * C_U * C_R ^ 2)) / |η| ^ 2 := by ring
    have hsum : (2 * ϖ * ‖L_pin‖ * C_U) / |η| ^ 2 + (2 * ϖ * ‖L_pin‖ * C_U * C_R) / |η| ^ 2 +
        (‖L_pin‖ * (2 * C_U * C_R ^ 2)) / |η| ^ 2 = C_k / |η| ^ 2 := by
      dsimp only [C_k]; ring
    linarith
  -- `vM(z) = ϖ • pinM(z) - ϖ • kM(z)` and `WM(z) = Uobs(z) - kM(z).smulRight FaY0`!
  have hv_eq_lin : ∀ z ∈ V, vM K K' ν β M ω_pin ϖ z =
      (ϖ : ℂ) • pinM K K' ν β M ω_pin z - (ϖ : ℂ) • kM K K' ν β M ω_pin ϖ z := fun z hz => by
    refine ContinuousLinearMap.ext fun u => ?_
    simp only [vM, kM, sub_apply, smul_apply, smul_eq_mul]
    field_simp [hneϖ z hz]; ring
  have hv_diff : DifferentiableOn ℂ (vM K K' ν β M ω_pin ϖ) V :=
    ((hpin_diff.const_smul (ϖ : ℂ)).sub (hk_diff.const_smul (ϖ : ℂ))).congr hv_eq_lin
  have hW_diff : DifferentiableOn ℂ (WM K K' ν β M ω_pin ϖ) V :=
    hU_diff.sub (((ContinuousLinearMap.smulRightL ℂ (X2Space a) (Y0Space a P M)).flip
      (FaY0 K K' ν β M)).differentiable.comp_differentiableOn hk_diff)
  have hv_real_d2 : Integrable (deriv (deriv (fun η : ℝ => vM K K' ν β M ω_pin ϖ ((η : ℂ) * I)))) volume := by
    have hvd1 : ∀ z ∈ V, deriv (vM K K' ν β M ω_pin ϖ) z =
        (ϖ : ℂ) • deriv (pinM K K' ν β M ω_pin) z - (ϖ : ℂ) • deriv (kM K K' ν β M ω_pin ϖ) z := fun z hz => by
      have hev : vM K K' ν β M ω_pin ϖ =ᶠ[𝓝 z]
          fun w => (ϖ : ℂ) • pinM K K' ν β M ω_pin w - (ϖ : ℂ) • kM K K' ν β M ω_pin ϖ w := by
        filter_upwards [hV_open.mem_nhds hz] with w hw; exact hv_eq_lin w hw
      have hd := ((hpin_diff.differentiableAt (hV_open.mem_nhds hz)).hasDerivAt.const_smul (ϖ : ℂ)).sub
        ((hk_diff.differentiableAt (hV_open.mem_nhds hz)).hasDerivAt.const_smul (ϖ : ℂ))
      exact (hd.congr_of_eventuallyEq hev).deriv
    have hvd2 : ∀ z ∈ V, deriv (deriv (vM K K' ν β M ω_pin ϖ)) z =
        (ϖ : ℂ) • deriv (deriv (pinM K K' ν β M ω_pin)) z -
          (ϖ : ℂ) • deriv (deriv (kM K K' ν β M ω_pin ϖ)) z := fun z hz => by
      have hev : deriv (vM K K' ν β M ω_pin ϖ) =ᶠ[𝓝 z]
          fun w => (ϖ : ℂ) • deriv (pinM K K' ν β M ω_pin) w -
            (ϖ : ℂ) • deriv (kM K K' ν β M ω_pin ϖ) w := by
        filter_upwards [hV_open.mem_nhds hz] with w hw; exact hvd1 w hw
      have hd := (((hpin_diff.deriv hV_open).differentiableAt (hV_open.mem_nhds hz)).hasDerivAt.const_smul (ϖ : ℂ)).sub
        (((hk_diff.deriv hV_open).differentiableAt (hV_open.mem_nhds hz)).hasDerivAt.const_smul (ϖ : ℂ))
      exact (hd.congr_of_eventuallyEq hev).deriv
    have hd_sub : deriv (deriv (fun η : ℝ => vM K K' ν β M ω_pin ϖ ((η : ℂ) * I))) =
        fun η : ℝ => (ϖ : ℂ) • deriv (deriv (fun t : ℝ => pinM K K' ν β M ω_pin ((t : ℂ) * I))) η -
          (ϖ : ℂ) • deriv (deriv (fun t : ℝ => kM K K' ν β M ω_pin ϖ ((t : ℂ) * I))) η := by
      funext η
      rw [hreal_d2 _ hv_diff η, hreal_d2 _ hpin_diff η, hreal_d2 _ hk_diff η, hvd2 _ (hI_in_V η)]
      simp only [smul_neg]; abel
    rw [hd_sub]
    exact (hpin_real_d2.smul (ϖ : ℂ)).sub (hk_real_d2.smul (ϖ : ℂ))
  have hW_real_d2 : Integrable (deriv (deriv (fun η : ℝ => WM K K' ν β M ω_pin ϖ ((η : ℂ) * I)))) volume := by
    let S_Fa : (X2Space a →L[ℂ] ℂ) →L[ℂ] (X2Space a →L[ℂ] Y0Space a P M) :=
      (ContinuousLinearMap.smulRightL ℂ (X2Space a) (Y0Space a P M)).flip (FaY0 K K' ν β M)
    have heq : deriv (deriv (fun η : ℝ => WM K K' ν β M ω_pin ϖ ((η : ℂ) * I))) =
        fun η : ℝ => -(deriv (deriv (Uobs K K' ν β M)) ((η : ℂ) * I)) -
          S_Fa (deriv (deriv (fun t : ℝ => kM K K' ν β M ω_pin ϖ ((t : ℂ) * I))) η) := by
      funext η
      have hw : deriv (deriv (fun t : ℝ => WM K K' ν β M ω_pin ϖ ((t : ℂ) * I))) η =
          -(deriv (deriv (WM K K' ν β M ω_pin ϖ)) ((η : ℂ) * I)) :=
        hreal_d2 (WM K K' ν β M ω_pin ϖ) hW_diff η
      have hk : deriv (deriv (fun t : ℝ => kM K K' ν β M ω_pin ϖ ((t : ℂ) * I))) η =
          -(deriv (deriv (kM K K' ν β M ω_pin ϖ)) ((η : ℂ) * I)) :=
        hreal_d2 (kM K K' ν β M ω_pin ϖ) hk_diff η
      rw [hw, hk, map_neg, sub_neg_eq_add]
      have hWd1 : ∀ z ∈ V, deriv (WM K K' ν β M ω_pin ϖ) z =
          deriv (Uobs K K' ν β M) z - S_Fa (deriv (kM K K' ν β M ω_pin ϖ) z) := fun z hz =>
        ((hU_diff.differentiableAt (hV_open.mem_nhds hz)).hasDerivAt.sub
          (S_Fa.hasFDerivAt.comp_hasDerivAt z
            (hk_diff.differentiableAt (hV_open.mem_nhds hz)).hasDerivAt)).deriv
      have hev : deriv (WM K K' ν β M ω_pin ϖ) =ᶠ[𝓝 ((η : ℂ) * I)]
          fun w => deriv (Uobs K K' ν β M) w - S_Fa (deriv (kM K K' ν β M ω_pin ϖ) w) := by
        filter_upwards [hV_open.mem_nhds (hI_in_V η)] with w hw; exact hWd1 w hw
      have hd2 := (((hU_diff.deriv hV_open).differentiableAt (hV_open.mem_nhds (hI_in_V η))).hasDerivAt.sub
        (S_Fa.hasFDerivAt.comp_hasDerivAt ((η : ℂ) * I)
          ((hk_diff.deriv hV_open).differentiableAt (hV_open.mem_nhds (hI_in_V η))).hasDerivAt)).congr_of_eventuallyEq hev
      rw [hd2.deriv, neg_sub]
      abel
    rw [heq]; exact hU_d2_int.sub (S_Fa.integrable_comp hk_real_d2)
  -- Combine `(WM, (kM, vM))` into `Mord` via the bounded linear map `prod`!
  refine ⟨hpin_real_d2, ?_⟩
  let P2 : ((X2Space a →L[ℂ] ℂ) × (X2Space a →L[ℂ] ℂ)) →L[ℂ] (X2Space a →L[ℂ] (ℂ × ℂ)) :=
    LinearMap.mkContinuous
      { toFun := fun p => p.1.prod p.2
        map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => Prod.ext rfl rfl
        map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => Prod.ext rfl rfl }
      1 (fun p => by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p) fun u => ?_
        change ‖(p.1 u, p.2 u)‖ ≤ ‖p‖ * ‖u‖
        rw [Prod.norm_def]
        exact max_le
          ((p.1.le_opNorm u).trans (mul_le_mul_of_nonneg_right (norm_fst_le p) (norm_nonneg u)))
          ((p.2.le_opNorm u).trans (mul_le_mul_of_nonneg_right (norm_snd_le p) (norm_nonneg u))))
  let P1 : ((X2Space a →L[ℂ] Y0Space a P M) × (X2Space a →L[ℂ] (ℂ × ℂ))) →L[ℂ]
      (X2Space a →L[ℂ] YSpace a P M) :=
    LinearMap.mkContinuous
      { toFun := fun p => p.1.prod p.2
        map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => Prod.ext rfl rfl
        map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => Prod.ext rfl rfl }
      1 (fun p => by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p) fun u => ?_
        change ‖(p.1 u, p.2 u)‖ ≤ ‖p‖ * ‖u‖
        rw [Prod.norm_def]
        exact max_le
          ((p.1.le_opNorm u).trans (mul_le_mul_of_nonneg_right (norm_fst_le p) (norm_nonneg u)))
          ((p.2.le_opNorm u).trans (mul_le_mul_of_nonneg_right (norm_snd_le p) (norm_nonneg u))))
  have hMord_diff : DifferentiableOn ℂ (Mord K K' ν β M ω_pin ϖ) V :=
    P1.differentiable.comp_differentiableOn
      (hW_diff.prodMk (P2.differentiable.comp_differentiableOn (hk_diff.prodMk hv_diff)))
  have hMord_d2 : ∀ η : ℝ,
      deriv (deriv (fun t : ℝ => Mord K K' ν β M ω_pin ϖ ((t : ℂ) * I))) η =
        P1 (deriv (deriv (fun t : ℝ => WM K K' ν β M ω_pin ϖ ((t : ℂ) * I))) η,
          P2 (deriv (deriv (fun t : ℝ => kM K K' ν β M ω_pin ϖ ((t : ℂ) * I))) η,
              deriv (deriv (fun t : ℝ => vM K K' ν β M ω_pin ϖ ((t : ℂ) * I))) η)) := by
    intro η
    have hMd : deriv (deriv (fun t : ℝ => Mord K K' ν β M ω_pin ϖ ((t : ℂ) * I))) η =
        -(deriv (deriv (Mord K K' ν β M ω_pin ϖ)) ((η : ℂ) * I)) :=
      hreal_d2 (Mord K K' ν β M ω_pin ϖ) hMord_diff η
    have hWd : deriv (deriv (fun t : ℝ => WM K K' ν β M ω_pin ϖ ((t : ℂ) * I))) η =
        -(deriv (deriv (WM K K' ν β M ω_pin ϖ)) ((η : ℂ) * I)) :=
      hreal_d2 (WM K K' ν β M ω_pin ϖ) hW_diff η
    have hkd : deriv (deriv (fun t : ℝ => kM K K' ν β M ω_pin ϖ ((t : ℂ) * I))) η =
        -(deriv (deriv (kM K K' ν β M ω_pin ϖ)) ((η : ℂ) * I)) :=
      hreal_d2 (kM K K' ν β M ω_pin ϖ) hk_diff η
    have hvd : deriv (deriv (fun t : ℝ => vM K K' ν β M ω_pin ϖ ((t : ℂ) * I))) η =
        -(deriv (deriv (vM K K' ν β M ω_pin ϖ)) ((η : ℂ) * I)) :=
      hreal_d2 (vM K K' ν β M ω_pin ϖ) hv_diff η
    rw [hMd, hWd, hkd, hvd]
    have h1 : ∀ z ∈ V, deriv (Mord K K' ν β M ω_pin ϖ) z =
        P1 (deriv (WM K K' ν β M ω_pin ϖ) z,
          P2 (deriv (kM K K' ν β M ω_pin ϖ) z, deriv (vM K K' ν β M ω_pin ϖ) z)) := fun z hz => by
      have hd := P1.hasFDerivAt.comp_hasDerivAt z
        ((hW_diff.differentiableAt (hV_open.mem_nhds hz)).hasDerivAt.prodMk
          (P2.hasFDerivAt.comp_hasDerivAt z
            ((hk_diff.differentiableAt (hV_open.mem_nhds hz)).hasDerivAt.prodMk
              (hv_diff.differentiableAt (hV_open.mem_nhds hz)).hasDerivAt)))
      exact hd.deriv
    have hev : deriv (Mord K K' ν β M ω_pin ϖ) =ᶠ[𝓝 ((η : ℂ) * I)]
        fun w => P1 (deriv (WM K K' ν β M ω_pin ϖ) w,
          P2 (deriv (kM K K' ν β M ω_pin ϖ) w, deriv (vM K K' ν β M ω_pin ϖ) w)) := by
      filter_upwards [hV_open.mem_nhds (hI_in_V η)] with w hw; exact h1 w hw
    have hd2 := (P1.hasFDerivAt.comp_hasDerivAt ((η : ℂ) * I)
      (((hW_diff.deriv hV_open).differentiableAt (hV_open.mem_nhds (hI_in_V η))).hasDerivAt.prodMk
        (P2.hasFDerivAt.comp_hasDerivAt ((η : ℂ) * I)
          (((hk_diff.deriv hV_open).differentiableAt (hV_open.mem_nhds (hI_in_V η))).hasDerivAt.prodMk
            ((hv_diff.deriv hV_open).differentiableAt (hV_open.mem_nhds (hI_in_V η))).hasDerivAt)))).congr_of_eventuallyEq hev
    rw [hd2.deriv]
    rw [← Prod.neg_mk, map_neg P2, ← Prod.neg_mk, map_neg P1]
  rw [show deriv (deriv (fun t : ℝ => Mord K K' ν β M ω_pin ϖ ((t : ℂ) * I))) = _ from
    funext hMord_d2]
  exact P1.integrable_comp (hW_real_d2.prodMk (P2.integrable_comp (hk_real_d2.prodMk hv_real_d2)))

end UobsAndPiCenY0

/-! ### Section 4: Canonical Filtered & Full Artificial Kernels (`artificialv4:fullkernel`) -/

section FullArtificialHeadline

set_option maxHeartbeats 1200000 in
/-- Private helper 1: global `Uobs`/`PiCenY0` strip package, `FaY0`/`pinY0` bounds, central
contour bounds on prepared and burning inputs, and second-derivative integrability of `pinM`/`Mord`. -/
private lemma family_uobs_central_package {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {M H J Kg : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε_cen : ℝ, 0 < ε_cen ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_cen →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ KN : ℝ, ∃ DN : ℕ, ∃ β₀ : ℝ,
          1 ≤ KN ∧
          ∀ β ≥ β₀,
            ∃ (ha : 0 < famA K K' ν β) (hP0 : 0 < famP K K' ν β),
              let a := famA K K' ν β
              let P := famP K K' ν β
              let N := KN * (a + 1) ^ DN
              1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
              ‖FaY0 K K' ν β M‖ ≤ N * P ∧
              ‖pinY0 K K' ν β M ω‖ ≤ N / P ∧
              (∀ x, |innerC0 + P * (x - 1)| ≤ 1 → x ∈ R10.obsStrip P M) ∧
              sphere (0 : ℂ) (a / 32) ⊆ nonEig (lin K K' ν β ha hν1 hν2.le) ∧
              (∀ z : ℂ, |z.re| < a / 64 → a / 32 ≤ ‖z‖ →
                z ∈ nonEig (lin K K' ν β ha hν1 hν2.le)) ∧
              (∀ z ∈ ({z : ℂ | |z.re| < a / 64} : Set ℂ), ∀ g : X2Space a,
                ∃ hU : R10.pairFormDomain ha (RQ K K' ν β z g),
                  Uobs K K' ν β M z g = toY0 (M := M) ha (prof K K' ν β) hP0 (RQ K K' ν β z g) hU) ∧
              DifferentiableOn ℂ (Uobs K K' ν β M) {z : ℂ | |z.re| < a / 64} ∧
              Integrable (deriv (deriv (fun η : ℝ => pinM K K' ν β M ω ((η : ℂ) * I)))) volume ∧
              Integrable (deriv (deriv (fun η : ℝ => Mord K K' ν β M ω P ((η : ℂ) * I)))) volume ∧
              ‖(PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
                  (FaY0 K K' ν β M)).comp (embG K K' ν β H J Kg)‖ ≤ N / P ∧
              ‖((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
                  (embG K K' ν β H J Kg)‖ ≤ N / P ∧
              ‖(PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
                  (FaY0 K K' ν β M)).comp (burnOp K K' ν β)‖ ≤ N ∧
              ‖((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
                  (burnOp K K' ν β)‖ ≤ N / P := by
  obtain ⟨ε_ab, hε_ab, hab_all⟩ := family_strip_ambient_burning hF
  obtain ⟨ε_five, hε_five, hfive_all⟩ := SpecChain.frozenallv4_five_family hF
  obtain ⟨β_hinv, hhinv_fam⟩ := highv4_inverse_family hF hM0
  obtain ⟨C_hc, hChc, hhc_eps⟩ := highv4_coefficients_family hF hω hωs hd₀ hM0
  obtain ⟨β_hc, hhc_fam⟩ := hhc_eps (1 / 2) (by norm_num)
  obtain ⟨β_lg, hlg_fam⟩ := family_a_mu_large hF 100 (μ₀ := 1) one_pos
  refine ⟨min ε_ab ε_five, lt_min hε_ab hε_five, fun {ν} hL1 hL2 => ?_⟩
  have hL2_ab : ν⁻¹ < 1 + ε_ab := hL2.trans_le (by linarith [min_le_left ε_ab ε_five])
  have hL2_five : ν⁻¹ < 1 + ε_five := hL2.trans_le (by linarith [min_le_right ε_ab ε_five])
  obtain ⟨hν1, hν2, _, _, β_ab, _, hab_fam⟩ := hab_all hL1 hL2_ab
  obtain ⟨_, _, _, _, _, _, _, _, β_five, _, _, _, _, _, _, _, _, lamS_fn, lamA_fn, lam1_fn, lam2_fn, lamF_fn, _, _, _, _, hfive_fam⟩ :=
    hfive_all hL1 hL2_five
  have hν0 : 0 < ν := by linarith
  obtain ⟨C_Fa, C_pin_c, β_rf, hCFa0, hCpinc0, hrf_fam⟩ :=
    BurnRows.refCol_y0_pin_family hF (ν := ν) (M₁ := max M 1) hν1 hν2.le (le_max_right M 1) hω hωs hd₀
  obtain ⟨A_geo, -, hgeo⟩ := pocket_cluster_geometry (N₀ := pocketN0) hν1 hν2
    (by linarith [four_le_pocketN0]) (ρ := 1 / 64) (by norm_num)
  obtain ⟨β_geo, hgeo_fam⟩ := family_a_mu_large hF A_geo (μ₀ := 1) one_pos
  have h𝒵_c : IsCompact (sphere (0 : ℂ) (1 / 64)) := isCompact_sphere 0 (1 / 64)
  have h𝒵_sub : ∀ ζ ∈ sphere (0 : ℂ) (1 / 64), -(1 / 32 : ℝ) < ζ.re ∧ ζ ≠ 0 ∧ ζ ≠ 1 ∧ ζ ≠ 2 := by
    intro ζ hζ
    have hn : ‖ζ‖ = 1 / 64 := by simpa [mem_sphere, dist_zero_right] using hζ
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := (abs_le.mp (Complex.abs_re_le_norm ζ)).1; linarith
    · intro h0; rw [h0, norm_zero] at hn; norm_num at hn
    · intro h1; rw [h1, norm_one] at hn; norm_num at hn
    · intro h2; rw [h2, Complex.norm_ofNat] at hn; norm_num at hn
  obtain ⟨δ_pl, C_Qp, C_pinp, D_pinp, _, _, hδpl0, hCQp0, hCpinp0, hDpinp0, _, _, β_pl, hpl_fam⟩ :=
    BurnRows.prelowv4_theorem_family hF (ν := ν) (ρ := 1 / 64) (M := M) (H := H) (J := J)
      (Kg := Kg) (C_N := 1) (D_N := 0) (𝒵 := sphere (0 : ℂ) (1 / 64))
      hν1 hν2 h𝒵_c h𝒵_sub (by norm_num) (by norm_num) hM0.le hH6 hJ0 hKg0
      zero_le_one le_rfl hω hωs hd₀
  obtain ⟨_, C_mixb, D_mixb, C_pinb, _, _, _, hCmixb0, hDmixb0, hCpinb0, _, _, β_bl, hbl_fam⟩ :=
    BurnRows.burnlowv4_theorem_family hF (ν := ν) (ρ := 1 / 64) (M := M)
      hν1 hν2 (by norm_num) (by norm_num) hM0.le hω hωs hd₀
  obtain ⟨K_Fa, hKFa_eq⟩ : ∃ x : ℝ, x = C_Fa := ⟨_, rfl⟩
  obtain ⟨K_pin_ω, hKpinω_eq⟩ : ∃ x : ℝ, x = C_pin_c := ⟨_, rfl⟩
  obtain ⟨K_p, hKp_eq⟩ : ∃ x : ℝ, x = (C_Qp + C_pinp) / 64 := ⟨_, rfl⟩
  obtain ⟨K_b_pin, hKbpin_eq⟩ : ∃ x : ℝ, x = C_pinb / 64 := ⟨_, rfl⟩
  obtain ⟨K_b_chi, hKbchi_eq⟩ : ∃ x : ℝ, x = C_mixb / 64 + (C_pinb / 64) * K_Fa := ⟨_, rfl⟩
  obtain ⟨KN, DN, hKN_eq, hDN_eq⟩ : ∃ (k : ℝ) (d : ℕ),
      k = max (max 1 (max K_Fa K_pin_ω)) (max (max K_p K_b_pin) K_b_chi) ∧
      d = max (Nat.ceil D_pinp + 1) (Nat.ceil D_mixb + 1) := ⟨_, _, rfl, rfl⟩
  have hKN1 : 1 ≤ KN := by rw [hKN_eq]; exact (le_max_left 1 _).trans (le_max_left _ _)
  have hKFa_le_KN : K_Fa ≤ KN := by rw [hKN_eq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hKpinω_le_KN : K_pin_ω ≤ KN := by rw [hKN_eq]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hKp_le_KN : K_p ≤ KN := by rw [hKN_eq]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hKbpin_le_KN : K_b_pin ≤ KN := by rw [hKN_eq]; exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hKbchi_le_KN : K_b_chi ≤ KN := by rw [hKN_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hDpinp_le_DN : Nat.ceil D_pinp + 1 ≤ DN := by rw [hDN_eq]; exact le_max_left _ _
  have hDmixb_le_DN : Nat.ceil D_mixb + 1 ≤ DN := by rw [hDN_eq]; exact le_max_right _ _
  let β₀ : ℝ := max (max (max β_ab β_five) (max β_hinv β_hc))
    (max (max β_rf β_lg) (max β_geo (max β_pl β_bl)))
  refine ⟨hν1, hν2, KN, DN, β₀, hKN1, fun β hβ => ?_⟩
  have hβ_ab : β_ab ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ
  have hβ_five : β_five ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ
  have hβ_hinv : β_hinv ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ
  have hβ_hc : β_hc ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ
  have hβ_rf : β_rf ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_lg : β_lg ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_geo : β_geo ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_pl : β_pl ≤ β :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_bl : β_bl ≤ β :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ
  let a : ℝ := famA K K' ν β
  let P : ℝ := famP K K' ν β
  obtain ⟨ha, ha1, hP1, haP, h2aP, hSph32, hU_out, hRQ_eq_nonEig, hRQ_diff, hRQ_deriv,
    -, hQ_N, -, -, -, -, -, -, -, -⟩ := hab_fam β hβ_ab
  let y := mZero K K' β ν
  let N := KN * (a + 1) ^ DN
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP1
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have ha_geo : A_geo ≤ a := (hgeo_fam β hβ_geo ν ⟨hν1, hν2.le⟩).1
  -- Extract high-frequency inverse data locally
  have hhinv_data :
      let z₀ : ℂ := ((3600 * P ^ 2 : ℝ) : ℂ) * I
      z₀ ∈ nonEig (lin K K' ν β ha hν1 hν2.le) ∧
      (∀ g : X2Space a, R10.stripSup ha P M (res K K' ν β z₀ g) ≤
        (51 * Real.sqrt P * (3600 * P ^ 2) ^ (-(3 / 4 : ℝ))) * ‖g‖) ∧
      (∀ η : ℝ, 3600 * P ^ 2 ≤ |η| →
        ((η : ℂ) * I) ∈ nonEig (lin K K' ν β ha hν1 hν2.le) ∧
        ‖res K K' ν β ((η : ℂ) * I)‖ ≤ 8 / |η| ∧
        ∀ g : X2Space a, R10.y0Norm ha (prof K K' ν β) P M (res K K' ν β ((η : ℂ) * I) g) ≤
          (123 * Real.sqrt P / |η| ^ (3 / 4 : ℝ)) * ‖g‖) := by
    obtain ⟨_, Pr_hi, SE_hi, hPE_hi, hPF_hi, hPμ_hi, hSE_hi, R_hi, HR_hi, hhi_z⟩ :=
      hhinv_fam β hβ_hinv ν ⟨hν1, hν2.le⟩
    obtain ⟨_, hNE_hi, hR_hi⟩ :=
      res_eq_of_isResolventOn ha hν1 hν2.le hPE_hi hPμ_hi hPF_hi HR_hi
    have hSE_eq : (SE_hi.op : XSpace a →L[ℂ] XSpace a) = (prof K K' ν β).SE.op := by
      have hPr_E : (prof K K' ν β).E = profE K K' β ν y := (prof_spec ⟨Pr_hi, hPE_hi, hPμ_hi, hPF_hi⟩).1
      refine ContinuousLinearMap.ext fun u => Lp.ext ?_
      filter_upwards [SE_hi.op_ae u, (prof K K' ν β).SE.op_ae u] with x hx1 hx2
      rw [hx1, hx2, hSE_hi x]
      exact congrArg (fun r : ℝ => (r : ℂ) * u x) (congrArg (fun f : ℝ → ℝ => Real.sqrt (f x)) hPr_E.symm)
    have hhi_im : ∀ η : ℝ, 3600 * P ^ 2 ≤ |η| →
        ((η : ℂ) * I) ∈ nonEig (lin K K' ν β ha hν1 hν2.le) ∧
        ‖res K K' ν β ((η : ℂ) * I)‖ ≤ 8 / |η| ∧
        (∀ g : X2Space a,
          R10.stripSup ha P M (res K K' ν β ((η : ℂ) * I) g) ≤
            (51 * Real.sqrt P * |η| ^ (-(3 / 4 : ℝ))) * ‖g‖ ∧
          R10.y0Norm ha (prof K K' ν β) P M (res K K' ν β ((η : ℂ) * I) g) ≤
            (123 * Real.sqrt P / |η| ^ (3 / 4 : ℝ)) * ‖g‖) := fun η hη => by
      have him : |((η : ℂ) * I).im| = |η| := by simp
      have hre : |((η : ℂ) * I).re| = 0 := by simp
      obtain ⟨hz_hi, hRbd, hvg⟩ := hhi_z ((η : ℂ) * I) (by rw [him]; exact hη) (by rw [hre]; positivity)
      have hzL : ((η : ℂ) * I) ∈ nonEig (lin K K' ν β ha hν1 hν2.le) := by rwa [← hNE_hi]
      have hReq := hR_hi ((η : ℂ) * I) hzL
      refine ⟨hzL, by
          rw [← hReq]
          have hRbd' : ‖R_hi ((η : ℂ) * I)‖ ≤ 8 / |((η : ℂ) * I).im| := hRbd
          rwa [him] at hRbd', fun g => ?_⟩
      obtain ⟨_, _, hpt, hse⟩ := hvg g
      rw [hReq, him] at hpt hse
      have hsup : R10.stripSup ha P M (res K K' ν β ((η : ℂ) * I) g) ≤
          (51 * Real.sqrt P * |η| ^ (-(3 / 4 : ℝ))) * ‖g‖ :=
        R10.stripSup_le (by positivity) fun x hx => hpt x hx.1 hx.2
      refine ⟨hsup, ?_⟩
      change a ^ (-(1 / 4 : ℝ)) * ‖(SE_hi.op : XSpace a →L[ℂ] XSpace a)
          (res K K' ν β ((η : ℂ) * I) g).1‖ ≤
        72 * Real.sqrt P * |η| ^ (-(3 / 4 : ℝ)) * ‖g‖ at hse
      rw [hSE_eq] at hse
      unfold R10.y0Norm
      have hη0 : 0 ≤ |η| := abs_nonneg η
      have hrp : |η| ^ (-(3 / 4 : ℝ)) = 1 / |η| ^ (3 / 4 : ℝ) := by
        rw [Real.rpow_neg hη0, one_div]
      rw [hrp, mul_one_div] at hsup hse
      have hsup' : R10.stripSup ha P M (res K K' ν β ((η : ℂ) * I) g) ≤
          51 * Real.sqrt P / |η| ^ (3 / 4 : ℝ) * ‖g‖ := hsup
      have hse' : a ^ (-(1 / 4 : ℝ)) * ‖(prof K K' ν β).SE.op (res K K' ν β ((η : ℂ) * I) g).1‖ ≤
          72 * Real.sqrt P / |η| ^ (3 / 4 : ℝ) * ‖g‖ := by
        simpa [mul_div_assoc] using hse
      dsimp only [a] at hse'
      calc R10.stripSup ha P M (res K K' ν β ((η : ℂ) * I) g) +
              famA K K' ν β ^ (-(1 / 4 : ℝ)) *
                ‖(prof K K' ν β).SE.op (res K K' ν β ((η : ℂ) * I) g).1‖
          ≤ 51 * Real.sqrt P / |η| ^ (3 / 4 : ℝ) * ‖g‖ +
              72 * Real.sqrt P / |η| ^ (3 / 4 : ℝ) * ‖g‖ := add_le_add hsup' hse'
        _ = 123 * Real.sqrt P / |η| ^ (3 / 4 : ℝ) * ‖g‖ := by ring
    have hz0_im : |(3600 * P ^ 2 : ℝ)| = 3600 * P ^ 2 := abs_of_pos (by positivity)
    obtain ⟨hz0L, -, hz0g⟩ := hhi_im (3600 * P ^ 2) (by rw [hz0_im])
    exact ⟨hz0L, fun g => by simpa [hz0_im] using (hz0g g).1,
      fun η hη => ⟨(hhi_im η hη).1, (hhi_im η hη).2.1, fun g => ((hhi_im η hη).2.2 g).2⟩⟩
  -- Extract `hspec_strip` from `hfive_fam`
  have hspec_strip : ∃ lamS lamA : ℝ, ∀ z : ℂ, |z.re| < a / 64 →
      z ∉ nonEig (lin K K' ν β ha hν1 hν2.le) → z = (lamS : ℂ) ∨ z = (lamA : ℂ) := by
    obtain ⟨_, Pr_5, R_5, hPE_5, hPμ_5, hPF_5, HR_5, _, _, _, _, _, h12, h2F, hexh,
      _, _, _, _, _, _, _, _, _, hd1, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hfive_fam β hβ_five
    obtain ⟨_, hNE_5, -⟩ := res_eq_of_isResolventOn ha hν1 hν2.le hPE_5 hPμ_5 hPF_5 HR_5
    have hlam1_gt : a / 2 < lam1_fn β := by
      change dist (lam1_fn β : ℂ) (a : ℂ) < a / 8 at hd1
      rw [dist_eq_norm] at hd1
      have h1 : (lam1_fn β : ℂ) - (a : ℂ) = ((lam1_fn β - a : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.norm_real, Real.norm_eq_abs] at hd1
      linarith [(abs_lt.mp hd1).1]
    refine ⟨lamS_fn β, lamA_fn β, fun z hz hnot => ?_⟩
    have hnot5 := mt (Set.ext_iff.mp hNE_5 z).mp hnot
    have hre : -(a / 32) ≤ z.re := by linarith [(abs_lt.mp hz).1]
    rcases (hexh z hre).mp hnot5 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; rw [h, Complex.ofReal_re] at hz; linarith [(abs_lt.mp hz).2]
    · exfalso; rw [h, Complex.ofReal_re] at hz; linarith [(abs_lt.mp hz).2, h12]
    · exfalso; rw [h, Complex.ofReal_re] at hz; linarith [(abs_lt.mp hz).2, h12, h2F]
  -- Extract `hpin_in`, `hFa_bd`, `hpinY0_bd` from `hhc_fam` and `hrf_fam`
  have hhc_data :
      (∀ x, |innerC0 + P * (x - 1)| ≤ 1 → x ∈ R10.obsStrip P M) ∧
      ‖pinY0 K K' ν β M ω‖ ≤ K_pin_ω / P ∧
      (R10.pairFormDomain ha (Fa K K' ν β) → ‖FaY0 K K' ν β M‖ ≤ K_Fa * P) := by
    obtain ⟨_, _, hpin_in_raw, -, -, -, -, -, -⟩ := hhc_fam β hβ_hc ν ⟨hν1, hν2.le⟩
    obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, -, -, _, hpin_c_le, hFa_dom_rf, hFa_y0_M1⟩ :=
      hrf_fam β hβ_rf
    have hpin_in : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → x ∈ R10.obsStrip P M := fun x hx =>
      ⟨(hpin_in_raw x hx).1.le, (hpin_in_raw x hx).2⟩
    have hpin_bd : ‖pinY0 K K' ν β M ω‖ ≤ K_pin_ω / P := by
      rw [hKpinω_eq]
      exact (norm_pinY0_le (M := M) hP0 hω hωs).trans (div_le_div_of_nonneg_right hpin_c_le hP0.le)
    refine ⟨hpin_in, hpin_bd, fun hFa_dom => ?_⟩
    rw [FaY0_eq ha hP0 hFa_dom, hKFa_eq]
    refine (norm_toY0_le hFa_dom).trans ?_
    have hPr_E : (prof K K' ν β).E = profE K K' β ν y := by
      obtain ⟨_, Pr_hi, _, hPE_hi, hPF_hi, hPμ_hi, -⟩ := hhinv_fam β hβ_hinv ν ⟨hν1, hν2.le⟩
      exact (prof_spec ⟨Pr_hi, hPE_hi, hPμ_hi, hPF_hi⟩).1
    have hM_le : M ≤ max M 1 := le_max_left M 1
    have hlogP0 : 0 ≤ Real.log P := Real.log_nonneg hP1
    have hsub : R10.obsStrip P M ⊆ R10.obsStrip P (max M 1) := fun x hx =>
      ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right hM_le hlogP0)⟩
    have hsup_mono : R10.stripSup ha P M (Fa K K' ν β) ≤ R10.stripSup ha P (max M 1) (Fa K K' ν β) :=
      R10.stripSup_le (R10.stripSup_nonneg _ _ _ _) fun x hx =>
        ⟨R10.norm_ouRep_fst_le_stripSup hP0 hFa_dom (hsub hx),
         R10.norm_ouRep_snd_le_stripSup hP0 hFa_dom (hsub hx)⟩
    have hy0_mono : R10.y0Norm ha (prof K K' ν β) P M (Fa K K' ν β) ≤
        R10.y0Norm ha (prof K K' ν β) P (max M 1) (Fa K K' ν β) := by
      unfold R10.y0Norm; linarith
    exact hy0_mono.trans (hFa_y0_M1 (prof K K' ν β) hPr_E)
  -- Extract `hSph64`, `hP64_eq`, `hFa_dom`, and burning contour bounds from `hbl_fam`
  have hbl_data :
      sphere (0 : ℂ) (a / 64) ⊆ nonEig (lin K K' ν β ha hν1 hν2.le) ∧
      rieszP (res K K' ν β) 0 (a / 64) = PiCen K K' ν β ∧
      R10.pairFormDomain ha (Fa K K' ν β) ∧
      (∀ w ∈ sphere (0 : ℂ) (a / 64), ∀ h : XSpace a,
        R10.y0Norm ha (prof K K' ν β) P M (res K K' ν β w (burnOp K K' ν β h)) ≤
          C_mixb * a ^ D_mixb * ‖h‖ ∧
        ‖R10.pinX ha ω P (asmW' K K' β ν y) (res K K' ν β w (burnOp K K' ν β h))‖ ≤
          C_pinb * a ^ D_mixb / P * ‖h‖) := by
    obtain ⟨_, Pr_bl, R_bl, lamS_bl, lamA_bl, projS_bl, projA_bl, hPE_bl, hPμ_bl, hPF_bl, HR_bl,
      hSph_bl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFa_dom, hcont_bl, _, _, _⟩ := hbl_fam β hβ_bl
    obtain ⟨_, hNE_bl, hR_bl⟩ := res_eq_of_isResolventOn ha hν1 hν2.le hPE_bl hPμ_bl hPF_bl HR_bl
    have hSph64 : sphere (0 : ℂ) (a / 64) ⊆ nonEig (lin K K' ν β ha hν1 hν2.le) := by
      intro w hw; rw [← hNE_bl]
      refine hSph_bl ?_
      rw [mem_sphere, dist_zero_right] at hw
      rw [mem_sphere, dist_zero_right]
      dsimp only [a, famA] at hw
      linarith
    have hP64_eq : rieszP (res K K' ν β) 0 (a / 64) = PiCen K K' ν β := by
      obtain ⟨HR0, hRd0, hOpen0, hCpt0, -⟩ := res_spec K K' ν β ha hν1 hν2.le
      obtain ⟨hgeo1, hgeo2, -⟩ := hgeo a ha_geo
      obtain ⟨_, Pr_5, R_5, hPE_5, hPμ_5, hPF_5, HR_5, _, _, _, _, _, h12, h2F, hexh,
        _, hdS, _, _, _, hdA, _, _, _, hd1, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hfive_fam β hβ_five
      obtain ⟨_, hNE_5, -⟩ := res_eq_of_isResolventOn ha hν1 hν2.le hPE_5 hPμ_5 hPF_5 HR_5
      change dist (lamS_fn β : ℂ) (pocketZ0 a ν) < 1 / 4 * ‖pocketZ0 a ν‖ at hdS
      change |lamA_fn β| < 2 * a * pocketN0 / kumG (a / 2) at hdA
      change dist (lam1_fn β : ℂ) (a : ℂ) < a / 8 at hd1
      have hlamS_lt : |lamS_fn β| < a / 64 := by
        have h1 : ‖(lamS_fn β : ℂ)‖ ≤ ‖(lamS_fn β : ℂ) - pocketZ0 a ν‖ + ‖pocketZ0 a ν‖ := by
          simpa only [sub_add_cancel] using norm_add_le ((lamS_fn β : ℂ) - pocketZ0 a ν) (pocketZ0 a ν)
        rw [Complex.norm_real, Real.norm_eq_abs] at h1
        rw [dist_eq_norm] at hdS
        linarith only [h1, hdS, hgeo1, ha]
      have hlamA_lt : |lamA_fn β| < a / 64 := by linarith only [hdA, hgeo2, ha]
      have hlam1_gt : a / 2 < lam1_fn β := by
        rw [dist_eq_norm] at hd1
        have h1 : (lam1_fn β : ℂ) - (a : ℂ) = ((lam1_fn β - a : ℝ) : ℂ) := by push_cast; ring
        rw [h1, Complex.norm_real, Real.norm_eq_abs] at hd1
        linarith [(abs_lt.mp hd1).1]
      symm
      refine BurnRows.rieszP_eq_of_no_eigenvalues_annulus HR0 hOpen0 hRd0 hCpt0
        (by positivity) (by linarith) hSph64 hSph32 fun u lam hu hTu hlam32 => ?_
      have hnot : lam ∉ nonEig (lin K K' ν β ha hν1 hν2.le) := fun hmem =>
        hu (hmem u (by rw [hTu]))
      have hnot5 := mt (Set.ext_iff.mp hNE_5 lam).mp hnot
      have hre : -(a / 32) ≤ lam.re := by
        have := (abs_le.mp (Complex.abs_re_le_norm lam)).1; linarith
      rcases (hexh lam hre).mp hnot5 with h | h | h | h | h
      · rw [h, Complex.norm_real, Real.norm_eq_abs]; exact hlamS_lt
      · rw [h, Complex.norm_real, Real.norm_eq_abs]; exact hlamA_lt
      · rw [h, Complex.norm_real, Real.norm_eq_abs] at hlam32; linarith [le_abs_self (lam1_fn β)]
      · rw [h, Complex.norm_real, Real.norm_eq_abs] at hlam32; linarith [le_abs_self (lam2_fn β), h12]
      · rw [h, Complex.norm_real, Real.norm_eq_abs] at hlam32; linarith [le_abs_self (lamF_fn β), h12, h2F]
    have hPr_E : (prof K K' ν β).E = profE K K' β ν y :=
      (prof_spec ⟨Pr_bl, hPE_bl, hPμ_bl, hPF_bl⟩).1
    have hburn_eq : R10.burnSource (a := a) ν Pr_bl = burnOp K K' ν β :=
      burnSource_congr_E (hPE_bl.trans hPr_E.symm)
    refine ⟨hSph64, hP64_eq, hFa_dom, fun w hw h => ?_⟩
    have hw_bl : w ∈ sphere (0 : ℂ) ((1 / 64 : ℝ) * a) := by
      rw [mem_sphere, dist_zero_right] at hw ⊢; linarith
    obtain ⟨-, -, hy0_b, hpin_b⟩ := hcont_bl w hw_bl h
    have harg : R_bl w (R10.burnSource (a := a) ν Pr_bl h) =
        res K K' ν β w (burnOp K K' ν β h) :=
      (congrArg (fun T : X2Space a →L[ℂ] X2Space a => T (R10.burnSource (a := a) ν Pr_bl h))
        (hR_bl w (hSph64 hw))).trans
        (congrArg (res K K' ν β w) (congrArg (fun S : XSpace a →L[ℂ] X2Space a => S h) hburn_eq))
    have hy0_congr : R10.y0Norm ha (prof K K' ν β) P M (res K K' ν β w (burnOp K K' ν β h)) =
        R10.y0Norm ha Pr_bl P M (R_bl w (R10.burnSource (a := a) ν Pr_bl h)) := by
      rw [← harg]; unfold R10.y0Norm; rw [prof_SE_eq (hPE_bl.trans hPr_E.symm)]
    have hpin_congr : ‖R10.pinX ha ω P (asmW' K K' β ν y) (res K K' ν β w (burnOp K K' ν β h))‖ =
        ‖R10.pinX ha ω P (asmW' K K' β ν y) (R_bl w (R10.burnSource (a := a) ν Pr_bl h))‖ :=
      congrArg (fun u => ‖R10.pinX ha ω P (asmW' K K' β ν y) u‖) harg.symm
    exact ⟨hy0_congr.trans_le hy0_b, hpin_congr.trans_le hpin_b⟩
  -- Apply `Uobs_PiCenY0_strip`
  obtain ⟨hUobs_spec, hUobs_deriv, hUobs_diff, hPiCenY0_spec, obsRes, hobsRes_cont, hobsRes_spec,
    hPiCenY0_int⟩ :=
    Uobs_PiCenY0_strip ha hν1 hν2 hP0 hSph32 hbl_data.1 hbl_data.2.1 hU_out hspec_strip
      hhinv_data.1 (by positivity) hhinv_data.2.1
  -- Prepared contour bounds on `sphere 0 (a / 64)` from `hpl_fam`
  have hpl_cont_bd : ∀ w ∈ sphere (0 : ℂ) (a / 64),
      ‖(obsRes w - ((pinY0 K K' ν β M ω).comp (obsRes w)).smulRight (FaY0 K K' ν β M)).comp
        (embG K K' ν β H J Kg)‖ ≤ (C_Qp + C_pinp) * a ^ D_pinp / P ∧
      ‖((pinY0 K K' ν β M ω).comp (obsRes w)).comp (embG K K' ν β H J Kg)‖ ≤
        (C_Qp + C_pinp) * a ^ D_pinp / P := by
    obtain ⟨_, Pr_pl, R_pl, _, _, _, _, hPE_pl, hPμ_pl, hPF_pl, HR_pl, _, _, _, _, _, _, _, _, _,
      _, _, hpl_g⟩ := hpl_fam β hβ_pl
    obtain ⟨_, hNE_pl, hR_pl⟩ := res_eq_of_isResolventOn ha hν1 hν2.le hPE_pl hPμ_pl hPF_pl HR_pl
    have hPr_E : (prof K K' ν β).E = profE K K' β ν y :=
      (prof_spec ⟨Pr_pl, hPE_pl, hPμ_pl, hPF_pl⟩).1
    intro w hw
    let ζ : ℂ := w / (a : ℂ)
    have ha_pos : 0 < a := ha
    have hζ_sph : ζ ∈ sphere (0 : ℂ) (1 / 64) := by
      simp only [mem_sphere, dist_zero_right, ζ, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ha_pos]
      have hwn : ‖w‖ = a / 64 := by simpa [mem_sphere, dist_zero_right] using hw
      rw [hwn]; field_simp [ha_pos.ne']
    have hζ_th : ζ ∈ Metric.thickening δ_pl (sphere (0 : ℂ) (1 / 64)) :=
      Metric.self_subset_thickening hδpl0 _ hζ_sph
    have haζ : (a : ℂ) * ζ = w := by
      have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
      dsimp only [ζ]; field_simp [ha_c]
    have hB0 : 0 ≤ (C_Qp + C_pinp) * a ^ D_pinp / P := by positivity
    constructor
    · refine BurnRows.opNorm_le_of_dense_unit hB0 _ fun v hv hv1 => ?_
      let v' : BurnRows.GPrep a P H J Kg := ⟨v, subset_closure hv⟩
      have hg : R10.PreparedLow P H J Kg (1 * a ^ (0 : ℝ)) (embG K K' ν β H J Kg v') := by
        rw [Real.rpow_zero, mul_one, ← hv1]; exact BurnRows.preparedLow_of_mem_GPrepDense hP0 hv
      obtain ⟨-, hdom_v, hbd_v⟩ := (hpl_g _ hg).1 ζ hζ_th
      change R10.y0Norm ha Pr_pl P M
          (R10.pinProj ha ω P (asmW' K K' β ν y) (Fa K K' ν β) (R_pl ((a : ℂ) * ζ) (embG K K' ν β H J Kg v'))) +
        ‖R10.pinX ha ω P (asmW' K K' β ν y) (R_pl ((a : ℂ) * ζ) (embG K K' ν β H J Kg v'))‖ ≤
        (C_Qp + C_pinp) * a ^ D_pinp / P at hbd_v
      have harg_v : R_pl ((a : ℂ) * ζ) (embG K K' ν β H J Kg v') =
          res K K' ν β w (embG K K' ν β H J Kg v') := by
        rw [haζ]; exact congrArg (fun T : X2Space a →L[ℂ] X2Space a => T _) (hR_pl w (hbl_data.1 hw))
      obtain ⟨hU, hobs_v⟩ := hobsRes_spec w hw (embG K K' ν β H J Kg v')
      have hpin_eq : pinY0 K K' ν β M ω (obsRes w (embG K K' ν β H J Kg v')) =
          R10.pinX ha ω P (asmW' K K' β ν y) (res K K' ν β w (embG K K' ν β H J Kg v')) := by
        rw [hobs_v]; exact pinY0_toY0_eq_pinX ha hP0 hω hωs hhc_data.1 hU
      have hFa_dom := hbl_data.2.2.1
      have hchi_eq : obsRes w (embG K K' ν β H J Kg v') -
            pinY0 K K' ν β M ω (obsRes w (embG K K' ν β H J Kg v')) • FaY0 K K' ν β M =
          toY0 (M := M) ha (prof K K' ν β) hP0
            (R10.pinProj ha ω P (asmW' K K' β ν y) (Fa K K' ν β) (res K K' ν β w (embG K K' ν β H J Kg v')))
            (hU.sub (hFa_dom.smul _)) := by
        rw [hpin_eq, hobs_v, FaY0_eq ha hP0 hFa_dom,
          ← toY0_smul (M := M) (ha := ha) (Pr := prof K K' ν β) (hP0 := hP0) _ hFa_dom,
          ← toY0_sub (M := M) (ha := ha) (Pr := prof K K' ν β) (hP0 := hP0) hU (hFa_dom.smul _)]
        rfl
      change ‖obsRes w (embG K K' ν β H J Kg v') -
          pinY0 K K' ν β M ω (obsRes w (embG K K' ν β H J Kg v')) • FaY0 K K' ν β M‖ ≤ _
      rw [hchi_eq]
      have hy0_eq : R10.y0Norm ha (prof K K' ν β) P M
            (R10.pinProj ha ω P (asmW' K K' β ν y) (Fa K K' ν β) (res K K' ν β w (embG K K' ν β H J Kg v'))) =
          R10.y0Norm ha Pr_pl P M
            (R10.pinProj ha ω P (asmW' K K' β ν y) (Fa K K' ν β) (R_pl ((a : ℂ) * ζ) (embG K K' ν β H J Kg v'))) := by
        rw [harg_v]; unfold R10.y0Norm; rw [prof_SE_eq (hPE_pl.trans hPr_E.symm)]
      have hnn := norm_nonneg (R10.pinX ha ω P (asmW' K K' β ν y) (R_pl ((a : ℂ) * ζ) (embG K K' ν β H J Kg v')))
      exact (norm_toY0_le _).trans (by rw [hy0_eq]; linarith)
    · refine BurnRows.opNorm_le_of_dense_unit hB0 _ fun v hv hv1 => ?_
      let v' : BurnRows.GPrep a P H J Kg := ⟨v, subset_closure hv⟩
      have hg : R10.PreparedLow P H J Kg (1 * a ^ (0 : ℝ)) (embG K K' ν β H J Kg v') := by
        rw [Real.rpow_zero, mul_one, ← hv1]; exact BurnRows.preparedLow_of_mem_GPrepDense hP0 hv
      obtain ⟨-, -, hbd_v⟩ := (hpl_g _ hg).1 ζ hζ_th
      change R10.y0Norm ha Pr_pl P M
          (R10.pinProj ha ω P (asmW' K K' β ν y) (Fa K K' ν β) (R_pl ((a : ℂ) * ζ) (embG K K' ν β H J Kg v'))) +
        ‖R10.pinX ha ω P (asmW' K K' β ν y) (R_pl ((a : ℂ) * ζ) (embG K K' ν β H J Kg v'))‖ ≤
        (C_Qp + C_pinp) * a ^ D_pinp / P at hbd_v
      have harg_v : R_pl ((a : ℂ) * ζ) (embG K K' ν β H J Kg v') =
          res K K' ν β w (embG K K' ν β H J Kg v') := by
        rw [haζ]; exact congrArg (fun T : X2Space a →L[ℂ] X2Space a => T _) (hR_pl w (hbl_data.1 hw))
      obtain ⟨hU, hobs_v⟩ := hobsRes_spec w hw (embG K K' ν β H J Kg v')
      have hpin_eq : pinY0 K K' ν β M ω (obsRes w (embG K K' ν β H J Kg v')) =
          R10.pinX ha ω P (asmW' K K' β ν y) (R_pl ((a : ℂ) * ζ) (embG K K' ν β H J Kg v')) := by
        rw [hobs_v, pinY0_toY0_eq_pinX ha hP0 hω hωs hhc_data.1 hU, harg_v]
      change ‖pinY0 K K' ν β M ω (obsRes w (embG K K' ν β H J Kg v'))‖ ≤ _
      rw [hpin_eq]
      have hnn : 0 ≤ R10.y0Norm ha Pr_pl P M
          (R10.pinProj ha ω P (asmW' K K' β ν y) (Fa K K' ν β) (R_pl ((a : ℂ) * ζ) (embG K K' ν β H J Kg v'))) :=
        R10.y0Norm_nonneg ha Pr_pl P M _
      linarith
  -- Transfer contour bounds on `sphere 0 (a / 64)` to `PiCenY0`
  have hobs_ci : CircleIntegrable obsRes 0 (a / 64) := hobsRes_cont.circleIntegrable (by positivity)
  have hprep_cen_bd :
      ‖(PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
          (FaY0 K K' ν β M)).comp (embG K K' ν β H J Kg)‖ ≤ N / P ∧
      ‖((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (embG K K' ν β H J Kg)‖ ≤ N / P := by
    let L1 : (X2Space a →L[ℂ] Y0Space a P M) →L[ℂ] (GSpace a P H J Kg →L[ℂ] Y0Space a P M) :=
      LinearMap.mkContinuous
        { toFun := fun T => (T - ((pinY0 K K' ν β M ω).comp T).smulRight (FaY0 K K' ν β M)).comp
            (embG K K' ν β H J Kg)
          map_add' := fun T₁ T₂ => ContinuousLinearMap.ext fun v => by
            simp [add_smul]; abel
          map_smul' := fun c T => ContinuousLinearMap.ext fun v => by
            simp [smul_sub, smul_smul] }
        ((1 + ‖pinY0 K K' ν β M ω‖ * ‖FaY0 K K' ν β M‖) * ‖embG K K' ν β H J Kg‖)
        (fun T => by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
          change ‖T (embG K K' ν β H J Kg v) -
            (pinY0 K K' ν β M ω (T (embG K K' ν β H J Kg v))) • FaY0 K K' ν β M‖ ≤ _
          have h1 := norm_sub_le (T (embG K K' ν β H J Kg v))
            ((pinY0 K K' ν β M ω (T (embG K K' ν β H J Kg v))) • FaY0 K K' ν β M)
          rw [norm_smul] at h1
          have h2 : ‖T (embG K K' ν β H J Kg v)‖ ≤ ‖T‖ * ‖embG K K' ν β H J Kg‖ * ‖v‖ :=
            (T.le_opNorm _).trans (by
              calc ‖T‖ * ‖embG K K' ν β H J Kg v‖ ≤ ‖T‖ * (‖embG K K' ν β H J Kg‖ * ‖v‖) :=
                    mul_le_mul_of_nonneg_left ((embG K K' ν β H J Kg).le_opNorm v) (norm_nonneg _)
                _ = _ := by ring)
          have h3 : ‖pinY0 K K' ν β M ω (T (embG K K' ν β H J Kg v))‖ * ‖FaY0 K K' ν β M‖ ≤
              (‖pinY0 K K' ν β M ω‖ * ‖FaY0 K K' ν β M‖) * (‖T‖ * ‖embG K K' ν β H J Kg‖ * ‖v‖) := by
            calc _ ≤ (‖pinY0 K K' ν β M ω‖ * ‖T (embG K K' ν β H J Kg v)‖) * ‖FaY0 K K' ν β M‖ :=
                  mul_le_mul_of_nonneg_right ((pinY0 K K' ν β M ω).le_opNorm _) (norm_nonneg _)
              _ = (‖pinY0 K K' ν β M ω‖ * ‖FaY0 K K' ν β M‖) * ‖T (embG K K' ν β H J Kg v)‖ := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
          linarith)
    let L2 : (X2Space a →L[ℂ] Y0Space a P M) →L[ℂ] (GSpace a P H J Kg →L[ℂ] ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun T => ((pinY0 K K' ν β M ω).comp T).comp (embG K K' ν β H J Kg)
          map_add' := fun T₁ T₂ => ContinuousLinearMap.ext fun v => by simp
          map_smul' := fun c T => ContinuousLinearMap.ext fun v => by simp }
        (‖pinY0 K K' ν β M ω‖ * ‖embG K K' ν β H J Kg‖)
        (fun T => by
          calc ‖((pinY0 K K' ν β M ω).comp T).comp (embG K K' ν β H J Kg)‖
              ≤ ‖(pinY0 K K' ν β M ω).comp T‖ * ‖embG K K' ν β H J Kg‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (‖pinY0 K K' ν β M ω‖ * ‖T‖) * ‖embG K K' ν β H J Kg‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
            _ = _ := by ring)
    have hpoly : K_p * (a * a ^ D_pinp) ≤ N := by
      have ha1D : a * a ^ D_pinp ≤ (a + 1) ^ (Nat.ceil D_pinp + 1) := by
        rw [pow_succ']
        exact mul_le_mul (by linarith) (rpow_le_add_one_natPow ha1 hDpinp0) (by positivity) (by linarith)
      exact mul_le_mul hKp_le_KN (ha1D.trans (pow_le_pow_right₀ ha1_pos hDpinp_le_DN)) (by positivity) (by linarith)
    constructor
    · change ‖L1 (PiCenY0 K K' ν β M)‖ ≤ N / P
      rw [hPiCenY0_int, map_smul, ← clm_circleIntegral L1 hobs_ci]
      refine (norm_cauchy_avg_le (B := (C_Qp + C_pinp) * a ^ D_pinp / P)
        (by positivity) (by positivity) fun w hw => (hpl_cont_bd w hw).1).trans ?_
      calc (a / 64) * ((C_Qp + C_pinp) * a ^ D_pinp / P)
          = (K_p * (a * a ^ D_pinp)) / P := by rw [hKp_eq]; ring
        _ ≤ N / P := div_le_div_of_nonneg_right hpoly hP0.le
    · change ‖L2 (PiCenY0 K K' ν β M)‖ ≤ N / P
      rw [hPiCenY0_int, map_smul, ← clm_circleIntegral L2 hobs_ci]
      refine (norm_cauchy_avg_le (B := (C_Qp + C_pinp) * a ^ D_pinp / P)
        (by positivity) (by positivity) fun w hw => (hpl_cont_bd w hw).2).trans ?_
      calc (a / 64) * ((C_Qp + C_pinp) * a ^ D_pinp / P)
          = (K_p * (a * a ^ D_pinp)) / P := by rw [hKp_eq]; ring
        _ ≤ N / P := div_le_div_of_nonneg_right hpoly hP0.le
  -- Burning contour bounds transferred to `PiCenY0`
  have hFa_KFa : ‖FaY0 K K' ν β M‖ ≤ K_Fa * P := hhc_data.2.2 hbl_data.2.2.1
  have hburn_cen_bd :
      ‖(PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
          (FaY0 K K' ν β M)).comp (burnOp K K' ν β)‖ ≤ N ∧
      ‖((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β)‖ ≤ N / P := by
    let Lb1 : (X2Space a →L[ℂ] Y0Space a P M) →L[ℂ] (XSpace a →L[ℂ] Y0Space a P M) :=
      LinearMap.mkContinuous
        { toFun := fun T => T.comp (burnOp K K' ν β)
          map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl
          map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl }
        ‖burnOp K K' ν β‖ (fun T => by
          rw [mul_comm]; exact ContinuousLinearMap.opNorm_comp_le T (burnOp K K' ν β))
    let Lb2 : (X2Space a →L[ℂ] Y0Space a P M) →L[ℂ] (XSpace a →L[ℂ] ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun T => ((pinY0 K K' ν β M ω).comp T).comp (burnOp K K' ν β)
          map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp
          map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp }
        (‖pinY0 K K' ν β M ω‖ * ‖burnOp K K' ν β‖) (fun T => by
          calc ‖((pinY0 K K' ν β M ω).comp T).comp (burnOp K K' ν β)‖
              ≤ ‖(pinY0 K K' ν β M ω).comp T‖ * ‖burnOp K K' ν β‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (‖pinY0 K K' ν β M ω‖ * ‖T‖) * ‖burnOp K K' ν β‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
            _ = _ := by ring)
    have ha1D : a * a ^ D_mixb ≤ (a + 1) ^ DN := by
      have h1 : a * a ^ D_mixb ≤ (a + 1) ^ (Nat.ceil D_mixb + 1) := by
        rw [pow_succ']
        exact mul_le_mul (by linarith) (rpow_le_add_one_natPow ha1 hDmixb0) (by positivity) (by linarith)
      exact h1.trans (pow_le_pow_right₀ ha1_pos hDmixb_le_DN)
    have hPiB : ‖(PiCenY0 K K' ν β M).comp (burnOp K K' ν β)‖ ≤ (C_mixb / 64) * (a * a ^ D_mixb) := by
      change ‖Lb1 (PiCenY0 K K' ν β M)‖ ≤ _
      rw [hPiCenY0_int, map_smul, ← clm_circleIntegral Lb1 hobs_ci]
      refine (norm_cauchy_avg_le (B := C_mixb * a ^ D_mixb) (by positivity) (by positivity) fun w hw => ?_).trans_eq (by ring)
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
      obtain ⟨hU, hobs_h⟩ := hobsRes_spec w hw (burnOp K K' ν β h)
      change ‖obsRes w (burnOp K K' ν β h)‖ ≤ _
      rw [hobs_h]
      exact (norm_toY0_le hU).trans (hbl_data.2.2.2 w hw h).1
    have hPinB : ‖((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β)‖ ≤
        (C_pinb / 64) * (a * a ^ D_mixb) / P := by
      change ‖Lb2 (PiCenY0 K K' ν β M)‖ ≤ _
      rw [hPiCenY0_int, map_smul, ← clm_circleIntegral Lb2 hobs_ci]
      refine (norm_cauchy_avg_le (B := C_pinb * a ^ D_mixb / P) (by positivity) (by positivity) fun w hw => ?_).trans_eq (by ring)
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
      obtain ⟨hU, hobs_h⟩ := hobsRes_spec w hw (burnOp K K' ν β h)
      change ‖pinY0 K K' ν β M ω (obsRes w (burnOp K K' ν β h))‖ ≤ _
      rw [hobs_h, pinY0_toY0_eq_pinX ha hP0 hω hωs hhc_data.1 hU]
      exact (hbl_data.2.2.2 w hw h).2
    constructor
    · have hsub_eq : (PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
          (FaY0 K K' ν β M)).comp (burnOp K K' ν β) =
          (PiCenY0 K K' ν β M).comp (burnOp K K' ν β) -
          (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β)).smulRight
            (FaY0 K K' ν β M) := by
        refine ContinuousLinearMap.ext fun h => rfl
      rw [hsub_eq]
      have hsr : ‖(((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β)).smulRight
          (FaY0 K K' ν β M)‖ ≤
          ‖((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β)‖ *
            ‖FaY0 K K' ν β M‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
        change ‖((((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β)) h) •
          FaY0 K K' ν β M‖ ≤ _
        rw [norm_smul]
        calc _ ≤ (‖((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β)‖ * ‖h‖) *
              ‖FaY0 K K' ν β M‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ h) (norm_nonneg _)
          _ = _ := by ring
      calc ‖(PiCenY0 K K' ν β M).comp (burnOp K K' ν β) -
            (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β)).smulRight
              (FaY0 K K' ν β M)‖
          ≤ ‖(PiCenY0 K K' ν β M).comp (burnOp K K' ν β)‖ +
            ‖(((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β)).smulRight
              (FaY0 K K' ν β M)‖ := norm_sub_le _ _
        _ ≤ (C_mixb / 64) * (a * a ^ D_mixb) +
            ((C_pinb / 64) * (a * a ^ D_mixb) / P) * (K_Fa * P) :=
            add_le_add hPiB (hsr.trans (mul_le_mul hPinB hFa_KFa (norm_nonneg _) (by positivity)))
        _ = K_b_chi * (a * a ^ D_mixb) := by rw [hKbchi_eq]; field_simp [hP0.ne']
        _ ≤ N := mul_le_mul hKbchi_le_KN ha1D (by positivity) (by linarith)
    · calc ‖((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β)‖
          ≤ (K_b_pin * (a * a ^ D_mixb)) / P := by rw [hKbpin_eq]; exact hPinB
        _ ≤ N / P := div_le_div_of_nonneg_right
            (mul_le_mul hKbpin_le_KN ha1D (by positivity) (by linarith)) hP0.le
  -- Second-derivative integrability of `pinM(iη)` and `Mord P (iη)` on `ℝ`
  have hd2_int :
      Integrable (deriv (deriv (fun η : ℝ => pinM K K' ν β M ω ((η : ℂ) * I)))) volume ∧
      Integrable (deriv (deriv (fun η : ℝ => Mord K K' ν β M ω P ((η : ℂ) * I)))) volume := by
    refine Mord_pinM_second_deriv_integrable ha hP0 hRQ_deriv hUobs_deriv
      (R_hi := 3600 * P ^ 2) (C_R := 8 * ‖QCen K K' ν β‖) (C_U := 123 * Real.sqrt P * ‖QCen K K' ν β‖)
      (by nlinarith) (by positivity) (by positivity) ?_ ?_
    · intro η hη
      obtain ⟨hzL, hRbd, -⟩ := hhinv_data.2.2 η hη
      rw [hRQ_eq_nonEig _ hzL]
      calc ‖res K K' ν β ((η : ℂ) * I) * QCen K K' ν β‖
          ≤ ‖res K K' ν β ((η : ℂ) * I)‖ * ‖QCen K K' ν β‖ := norm_mul_le _ _
        _ ≤ (8 / |η|) * ‖QCen K K' ν β‖ := mul_le_mul_of_nonneg_right hRbd (norm_nonneg _)
        _ = 8 * ‖QCen K K' ν β‖ / |η| := by ring
    · intro η hη
      obtain ⟨hzL, -, hy0_hi⟩ := hhinv_data.2.2 η hη
      have hzU : ((η : ℂ) * I) ∈ {z : ℂ | |z.re| < a / 64} := by simp; positivity
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
      obtain ⟨hU, hobs_g⟩ := hUobs_spec _ hzU g
      rw [hobs_g]
      have hQ_g : RQ K K' ν β ((η : ℂ) * I) g = res K K' ν β ((η : ℂ) * I) (QCen K K' ν β g) :=
        congrArg (fun T : X2Space a →L[ℂ] X2Space a => T g) (hRQ_eq_nonEig _ hzL)
      refine (norm_toY0_le hU).trans ?_
      rw [hQ_g]
      calc R10.y0Norm ha (prof K K' ν β) P M (res K K' ν β ((η : ℂ) * I) (QCen K K' ν β g))
          ≤ (123 * Real.sqrt P / |η| ^ (3 / 4 : ℝ)) * ‖QCen K K' ν β g‖ := hy0_hi (QCen K K' ν β g)
        _ ≤ (123 * Real.sqrt P / |η| ^ (3 / 4 : ℝ)) * (‖QCen K K' ν β‖ * ‖g‖) :=
            mul_le_mul_of_nonneg_left ((QCen K K' ν β).le_opNorm g) (by positivity)
        _ = (123 * Real.sqrt P * ‖QCen K K' ν β‖ / |η| ^ (3 / 4 : ℝ)) * ‖g‖ := by ring
  have hFa_N : ‖FaY0 K K' ν β M‖ ≤ N * P := by
    have hA : (1 : ℝ) ≤ (a + 1) ^ DN := one_le_pow₀ ha1_pos
    calc ‖FaY0 K K' ν β M‖ ≤ K_Fa * P := hFa_KFa
      _ ≤ (KN * 1) * P := mul_le_mul_of_nonneg_right (by linarith) hP0.le
      _ ≤ (KN * (a + 1) ^ DN) * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by linarith)) hP0.le
  have hpin_N : ‖pinY0 K K' ν β M ω‖ ≤ N / P := by
    have hA : (1 : ℝ) ≤ (a + 1) ^ DN := one_le_pow₀ ha1_pos
    refine hhc_data.2.1.trans (div_le_div_of_nonneg_right ?_ hP0.le)
    calc K_pin_ω ≤ KN * 1 := by linarith
      _ ≤ KN * (a + 1) ^ DN := mul_le_mul_of_nonneg_left hA (by linarith)
  exact ⟨ha, hP0, ha1, hP1, h2aP, hFa_N, hpin_N, hhc_data.1, hSph32, hU_out,
    hUobs_spec, hUobs_diff, hd2_int.1, hd2_int.2,
    hprep_cen_bd.1, hprep_cen_bd.2, hburn_cen_bd.1, hburn_cen_bd.2⟩

/-- Transfer a raw kernel with exponential moments and `d²`-integrable Fourier multiplier to its
canonical `invFourierCont` realization. -/
lemma filtered_raw_to_canon {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a b c B_pt : ℝ} {B_mom : ℕ → ℝ} (ha : 0 < a) (hc : 0 < c)
    {M : ℝ → E} {K_raw : ℝ → E}
    (hK_int : Integrable K_raw volume)
    (hK_ft : ∀ η : ℝ, ∫ t : ℝ, Complex.exp (-((η : ℂ) * (t : ℂ) * I)) • K_raw t = M η)
    (hM_d2 : Integrable (deriv (deriv M)) volume)
    (hpt : ∀ t : ℝ, t ≠ 0 → |t| * Real.exp (b * a * |t|) * ‖K_raw t‖ ≤ B_pt)
    (hmom : ∀ q : ℕ, Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_raw t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_raw t‖ ≤ B_mom q) :
    IsInvFourierCont M (invFourierCont M) ∧
    (∀ t : ℝ, t ≠ 0 → |t| * Real.exp (b * a * |t|) * ‖invFourierCont M t‖ ≤ B_pt) ∧
    (∀ q : ℕ, Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖invFourierCont M t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖invFourierCont M t‖ ≤ B_mom q) := by
  have hunwt : ∀ k : ℕ, Integrable (fun t : ℝ => |t| ^ k * ‖K_raw t‖) volume := fun k =>
    (hmom k).1.mono' (((continuous_abs.pow k).aestronglyMeasurable).mul hK_int.norm.aestronglyMeasurable)
      (Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (by positivity)]
        calc |t| ^ k * ‖K_raw t‖ = |t| ^ k * 1 * ‖K_raw t‖ := by ring
          _ ≤ |t| ^ k * Real.exp (c * a * |t|) * ‖K_raw t‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (by positivity))
                (norm_nonneg _))
  have hex : ∃ K0, IsInvFourierCont M K0 :=
    exists_continuousOffZero_of_second_deriv_integrable hK_int (hunwt 2) hK_ft hM_d2
  exact invFourierCont_transfer_bounds hK_int hK_ft hex hpt hmom

/-- Composing a holomorphic `V → E₁` having `L¹` second derivative along `iℝ` with a continuous
linear map `L : E₁ →L[ℂ] E₂` preserves `L¹` second derivative along `iℝ`. -/
lemma clm_comp_holo_imag_d2_integrable {E₁ E₂ : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    {V : Set ℂ} (hV : IsOpen V) (hI : ∀ η : ℝ, (η : ℂ) * I ∈ V)
    (L : E₁ →L[ℂ] E₂) {F : ℂ → E₁} (hF : DifferentiableOn ℂ F V)
    (hd2 : Integrable (deriv (deriv (fun η : ℝ => F ((η : ℂ) * I)))) volume) :
    Integrable (deriv (deriv (fun η : ℝ => L (F ((η : ℂ) * I))))) volume := by
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => F ((s : ℂ) * I)) (I • deriv F ((t : ℂ) * I)) t := by
    intro t
    have hg : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I
    have hF_at := (hF.differentiableAt (hV.mem_nhds (hI t))).hasDerivAt
    have hcomp := (hasDerivAt_iff_hasFDerivAt.mp hF_at).restrictScalars ℝ |>.comp t
      (hasDerivAt_iff_hasFDerivAt.mp hg)
    have hclm : ContinuousLinearMap.toSpanSingleton ℝ (I • deriv F ((t : ℂ) * I)) =
        (ContinuousLinearMap.toSpanSingleton ℂ (deriv F ((t : ℂ) * I))).restrictScalars ℝ ∘L
          ContinuousLinearMap.toSpanSingleton ℝ I := by ext; simp
    rw [← hclm, ← hasDerivAt_iff_hasFDerivAt] at hcomp
    exact hcomp
  have hf1 : ∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ => F ((s : ℂ) * I)) t :=
    fun t => (hd1 t).differentiableAt
  have hf2 : ∀ t : ℝ, DifferentiableAt ℝ (deriv (fun s : ℝ => F ((s : ℂ) * I))) t := by
    intro t
    have hfun : deriv (fun s : ℝ => F ((s : ℂ) * I)) = fun s : ℝ => I • deriv F ((s : ℂ) * I) :=
      funext fun s => (hd1 s).deriv
    rw [hfun]
    have hF' := ((hF.deriv hV).differentiableAt (hV.mem_nhds (hI t))).restrictScalars ℝ
    exact (hF'.comp t ((Complex.ofRealCLM.differentiableAt).mul_const I)).const_smul I
  have h1 : deriv (fun t : ℝ => L (F ((t : ℂ) * I))) =
      fun t : ℝ => L (deriv (fun s : ℝ => F ((s : ℂ) * I)) t) := funext fun t =>
    ((L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hf1 t).hasDerivAt).deriv
  have h2 : deriv (deriv (fun t : ℝ => L (F ((t : ℂ) * I)))) =
      fun t : ℝ => L (deriv (deriv (fun s : ℝ => F ((s : ℂ) * I))) t) := by
    rw [h1]; exact funext fun t =>
      ((L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hf2 t).hasDerivAt).deriv
  rw [h2]; exact L.integrable_comp hd2

/-- Holomorphicity of a `(W, k, v)` triple on `V`. -/
lemma triple_differentiableOn {U Y₀ : Type}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀]
    {V : Set ℂ} {W : ℂ → U →L[ℂ] Y₀} {k v : ℂ → U →L[ℂ] ℂ}
    (hW : DifferentiableOn ℂ W V) (hk : DifferentiableOn ℂ k V) (hv : DifferentiableOn ℂ v V) :
    DifferentiableOn ℂ (fun z => (W z).prod ((k z).prod (v z))) V := by
  let L1 : (U →L[ℂ] Y₀) →L[ℂ] (U →L[ℂ] (Y₀ × (ℂ × ℂ))) :=
    ContinuousLinearMap.compL ℂ U Y₀ (Y₀ × (ℂ × ℂ)) (ContinuousLinearMap.inl ℂ Y₀ (ℂ × ℂ))
  let L2 : (U →L[ℂ] (ℂ × ℂ)) →L[ℂ] (U →L[ℂ] (Y₀ × (ℂ × ℂ))) :=
    ContinuousLinearMap.compL ℂ U (ℂ × ℂ) (Y₀ × (ℂ × ℂ)) (ContinuousLinearMap.inr ℂ Y₀ (ℂ × ℂ))
  let L3 : (U →L[ℂ] ℂ) →L[ℂ] (U →L[ℂ] (ℂ × ℂ)) :=
    ContinuousLinearMap.compL ℂ U ℂ (ℂ × ℂ) (ContinuousLinearMap.inl ℂ ℂ ℂ)
  let L4 : (U →L[ℂ] ℂ) →L[ℂ] (U →L[ℂ] (ℂ × ℂ)) :=
    ContinuousLinearMap.compL ℂ U ℂ (ℂ × ℂ) (ContinuousLinearMap.inr ℂ ℂ ℂ)
  have heq : (fun z => (W z).prod ((k z).prod (v z))) =
      fun z => L1 (W z) + L2 (L3 (k z) + L4 (v z)) := by
    funext z; refine ContinuousLinearMap.ext fun u => Prod.ext (by simp [L1, L2, L3, L4])
      (Prod.ext (by simp [L1, L2, L3, L4]) (by simp [L1, L2, L3, L4]))
  rw [heq]
  exact (L1.differentiable.comp_differentiableOn hW).add
    (L2.differentiable.comp_differentiableOn
      ((L3.differentiable.comp_differentiableOn hk).add
       (L4.differentiable.comp_differentiableOn hv)))

/-- Auxiliary: second-derivative integrability of `Mprep`, `Mburn`, `Mpin` along `iℝ`. -/
private lemma filtered_mult_d2_integrable {K K' : ℝ → ℝ → ℝ} {ν β M H J Kg : ℝ} {ω : ℝ → ℝ}
    (ha : 0 < famA K K' ν β) (hP0 : 0 < famP K K' ν β)
    (hUobs_diff : DifferentiableOn ℂ (Uobs K K' ν β M) {z : ℂ | |z.re| < famA K K' ν β / 64})
    (hd2_Mord : Integrable (deriv (deriv (fun η : ℝ => Mord K K' ν β M ω (famP K K' ν β) ((η : ℂ) * I)))) volume)
    (hd2_pin : Integrable (deriv (deriv (fun η : ℝ => pinM K K' ν β M ω ((η : ℂ) * I)))) volume) :
    Integrable (deriv (deriv (fun η : ℝ => Mprep K K' ν β M H J Kg ω (famP K K' ν β) ((η : ℂ) * I)))) volume ∧
    Integrable (deriv (deriv (fun η : ℝ => Mburn K K' ν β M ω (famP K K' ν β) ((η : ℂ) * I)))) volume ∧
    Integrable (deriv (deriv (fun η : ℝ => Mpin K K' ν β M ω ((η : ℂ) * I)))) volume := by
  let a := famA K K' ν β
  let P := famP K K' ν β
  let V : Set ℂ := {z : ℂ | |z.re| < a / 64} ∩ {z : ℂ | -(P / 2) < z.re}
  have hV_open : IsOpen V :=
    (SpecChain.isOpen_vstrip (a / 64)).inter (isOpen_lt continuous_const Complex.continuous_re)
  have hI_in : ∀ η : ℝ, (η : ℂ) * I ∈ V :=
    fun η => ⟨by simp; positivity, by simp; positivity⟩
  have hpin_holo : DifferentiableOn ℂ (pinM K K' ν β M ω) V :=
    ((ContinuousLinearMap.compL ℂ (X2Space a) (Y0Space a P M) ℂ) (pinY0 K K' ν β M ω)).differentiable.comp_differentiableOn
      (hUobs_diff.mono inter_subset_left)
  have hMord_holo : DifferentiableOn ℂ (Mord K K' ν β M ω P) V := by
    have hneP : ∀ z ∈ V, z + (P : ℂ) ≠ 0 := fun z hz h0 => by
      have := congrArg Complex.re h0; simp at this
      have hre : -(P / 2) < z.re := hz.2; linarith
    have hφ1 : DifferentiableOn ℂ (fun z : ℂ => (P : ℂ) / (z + (P : ℂ))) V := fun z hz =>
      ((hasDerivAt_const z (P : ℂ)).div ((hasDerivAt_id z).add_const (P : ℂ))
        (hneP z hz)).differentiableAt.differentiableWithinAt
    have hφ2 : DifferentiableOn ℂ (fun z : ℂ => z * (P : ℂ) / (z + (P : ℂ))) V := fun z hz =>
      (((hasDerivAt_id z).mul_const (P : ℂ)).div ((hasDerivAt_id z).add_const (P : ℂ))
        (hneP z hz)).differentiableAt.differentiableWithinAt
    have hk_d : DifferentiableOn ℂ (kM K K' ν β M ω P) V := hφ1.smul hpin_holo
    have hv_d : DifferentiableOn ℂ (vM K K' ν β M ω P) V := hφ2.smul hpin_holo
    have hW_d : DifferentiableOn ℂ (WM K K' ν β M ω P) V :=
      (hUobs_diff.mono inter_subset_left).sub
        (((ContinuousLinearMap.smulRightL ℂ (X2Space a) (Y0Space a P M)).flip (FaY0 K K' ν β M)).differentiable.comp_differentiableOn hk_d)
    exact triple_differentiableOn hW_d hk_d hv_d
  exact ⟨clm_comp_holo_imag_d2_integrable hV_open hI_in
      ((ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (X2Space a) (YSpace a P M)).flip
        (embG K K' ν β H J Kg)) hMord_holo hd2_Mord,
    clm_comp_holo_imag_d2_integrable hV_open hI_in
      ((ContinuousLinearMap.compL ℂ (XSpace a) (X2Space a) (YSpace a P M)).flip
        (burnOp K K' ν β)) hMord_holo hd2_Mord,
    clm_comp_holo_imag_d2_integrable hV_open hI_in
      ((ContinuousLinearMap.compL ℂ (XSpace a) (X2Space a) ℂ).flip
        (burnOp K K' ν β)) hpin_holo hd2_pin⟩

set_option maxHeartbeats 1600000 in
/-- **Canonical `filteredkernelv4:theorem` + central contour bounds**:
On the constructed family `hF : ColdFamily K K'`, establishes simultaneously:
1. `‖FaY0‖ ≤ N * P`, `‖pinY0‖ ≤ N / P`;
2. Canonical `IsInvFourierCont`, pointwise, and moment bounds for the reduced rate-`P` kernels
   `Actual.Kprep`, `Actual.Kburn`, `Actual.Kpin`;
3. Basis-free central contour bounds for `C_χ = (PiCenY0 - (pinY0 ∘ PiCenY0) • FaY0) ∘ ι` and
   `C_pin = (pinY0 ∘ PiCenY0) ∘ ι` on BOTH prepared (`ι = embG`) and burning (`ι = burnOp`) inputs. -/
theorem family_filtered_and_central_bounds {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {M H J Kg : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (_ : 1 / 2 ≤ ν) (_ : ν < 1),
        ∃ b c KN : ℝ, ∃ DN : ℕ, ∃ β₀ : ℝ,
          0 < c ∧ c < b ∧ b < 1 / 1024 ∧ 1 ≤ KN ∧
          ∀ β ≥ β₀,
            ∃ (_ : 0 < famA K K' ν β) (_ : 0 < famP K K' ν β),
              let a := famA K K' ν β
              let P := famP K K' ν β
              let N := KN * (a + 1) ^ DN
              1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
              ‖FaY0 K K' ν β M‖ ≤ N * P ∧
              ‖pinY0 K K' ν β M ω‖ ≤ N / P ∧
              -- Prepared central split bounds
              ‖(PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
                  (FaY0 K K' ν β M)).comp (embG K K' ν β H J Kg)‖ ≤ N / P ∧
              ‖((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
                  (embG K K' ν β H J Kg)‖ ≤ N / P ∧
              -- Burning central split bounds
              ‖(PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
                  (FaY0 K K' ν β M)).comp (burnOp K K' ν β)‖ ≤ N ∧
              ‖((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
                  (burnOp K K' ν β)‖ ≤ N / P ∧
              -- Canonical reduced rate-`P` kernels `Kprep`, `Kburn`, `Kpin`
              IsInvFourierCont (fun η => Mprep K K' ν β M H J Kg ω P ((η : ℂ) * I))
                (Kprep K K' ν β M H J Kg ω) ∧
              IsInvFourierCont (fun η => Mburn K K' ν β M ω P ((η : ℂ) * I))
                (Kburn K K' ν β M ω) ∧
              IsInvFourierCont (fun η => Mpin K K' ν β M ω ((η : ℂ) * I))
                (Kpin K K' ν β M ω) ∧
              (∀ t : ℝ, t ≠ 0 →
                |t| * Real.exp (b * a * |t|) * ‖Kprep K K' ν β M H J Kg ω t‖ ≤ N / P ∧
                |t| * Real.exp (b * a * |t|) * ‖Kburn K K' ν β M ω t‖ ≤ N ∧
                |t| * Real.exp (b * a * |t|) * ‖Kpin K K' ν β M ω t‖ ≤ N / P) ∧
              (∀ q : ℕ,
                let Bq : ℝ := (N * (q.factorial : ℝ) / (b - c) ^ q)
                Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                  ‖Kprep K K' ν β M H J Kg ω t‖) ∧
                ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                  ‖Kprep K K' ν β M H J Kg ω t‖ ≤ Bq / (P * a ^ q) ∧
                Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                  ‖Kburn K K' ν β M ω t‖) ∧
                ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                  ‖Kburn K K' ν β M ω t‖ ≤ Bq / a ^ q ∧
                Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                  ‖Kpin K K' ν β M ω t‖) ∧
                ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                  ‖Kpin K K' ν β M ω t‖ ≤ Bq / (P * a ^ q)) := by
  obtain ⟨ε_fk, hε_fk, hfk_all⟩ :=
    BurnRows.filteredkernelv4_theorem_family hF hM0 hH6 hJ0 hKg0 hω hωs hd₀
  obtain ⟨ε_cen, hε_cen, hcen_all⟩ :=
    family_uobs_central_package hF hM0 hH6 hJ0 hKg0 hω hωs hd₀
  refine ⟨min ε_fk ε_cen, lt_min hε_fk hε_cen, fun {ν} hL1 hL2 => ?_⟩
  have hL2_fk : ν⁻¹ < 1 + ε_fk := hL2.trans_le (by linarith [min_le_left ε_fk ε_cen])
  have hL2_cen : ν⁻¹ < 1 + ε_cen := hL2.trans_le (by linarith [min_le_right ε_fk ε_cen])
  obtain ⟨hν1, hν2, b, c, C_fk, D_fk, β_fk, hc0, hcb, hb1024, hCfk0, hDfk0, hfk_fam⟩ :=
    hfk_all hL1 hL2_fk
  obtain ⟨_, _, KN_c, DN_c, β_c, hKNc1, hcen_fam⟩ := hcen_all hL1 hL2_cen
  obtain ⟨KN, DN, hKN_eq, hDN_eq⟩ : ∃ (k : ℝ) (d : ℕ),
      k = max KN_c C_fk ∧ d = max DN_c (Nat.ceil D_fk) := ⟨_, _, rfl, rfl⟩
  have hKN1 : 1 ≤ KN := hKNc1.trans (by rw [hKN_eq]; exact le_max_left _ _)
  have hKNc_le : KN_c ≤ KN := by rw [hKN_eq]; exact le_max_left _ _
  have hCfk_le_KN : C_fk ≤ KN := by rw [hKN_eq]; exact le_max_right _ _
  have hDNc_le : DN_c ≤ DN := by rw [hDN_eq]; exact le_max_left _ _
  have hDfk_le_DN : Nat.ceil D_fk ≤ DN := by rw [hDN_eq]; exact le_max_right _ _
  refine ⟨hν1, hν2, b, c, KN, DN, max β_fk β_c, hc0, hcb, hb1024, hKN1, fun β hβ => ?_⟩
  have hβ_fk : β_fk ≤ β := (le_max_left _ _).trans hβ
  have hβ_c : β_c ≤ β := (le_max_right _ _).trans hβ
  let a := famA K K' ν β
  let P := famP K K' ν β
  let y := mZero K K' β ν
  let N := KN * (a + 1) ^ DN
  obtain ⟨ha, hP0, ha1, hP1, h2aP, hFa_Nc, hpin_Nc, hpin_in, hSph32, hU_out,
    hUobs_spec, hUobs_diff, hd2_pin, hd2_Mord, hpc1, hpc2, hbc1, hbc2⟩ := hcen_fam β hβ_c
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have hNc_le_N : KN_c * (a + 1) ^ DN_c ≤ N :=
    mul_le_mul hKNc_le (pow_le_pow_right₀ ha1_pos hDNc_le) (by positivity) (by linarith)
  -- Unpack `filteredkernelv4_theorem_family` and identify with `Actual.Kprep`, `Kburn`, `Kpin`
  have hfk_canon :
      IsInvFourierCont (fun η => Mprep K K' ν β M H J Kg ω P ((η : ℂ) * I))
        (Kprep K K' ν β M H J Kg ω) ∧
      IsInvFourierCont (fun η => Mburn K K' ν β M ω P ((η : ℂ) * I))
        (Kburn K K' ν β M ω) ∧
      IsInvFourierCont (fun η => Mpin K K' ν β M ω ((η : ℂ) * I))
        (Kpin K K' ν β M ω) ∧
      (∀ t : ℝ, t ≠ 0 →
        |t| * Real.exp (b * a * |t|) * ‖Kprep K K' ν β M H J Kg ω t‖ ≤ N / P ∧
        |t| * Real.exp (b * a * |t|) * ‖Kburn K K' ν β M ω t‖ ≤ N ∧
        |t| * Real.exp (b * a * |t|) * ‖Kpin K K' ν β M ω t‖ ≤ N / P) ∧
      (∀ q : ℕ,
        let Bq : ℝ := N * (q.factorial : ℝ) / (b - c) ^ q
        Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Kprep K K' ν β M H J Kg ω t‖) ∧
        ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖Kprep K K' ν β M H J Kg ω t‖ ≤ Bq / (P * a ^ q) ∧
        Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Kburn K K' ν β M ω t‖) ∧
        ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖Kburn K K' ν β M ω t‖ ≤ Bq / a ^ q ∧
        Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Kpin K K' ν β M ω t‖) ∧
        ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖Kpin K K' ν β M ω t‖ ≤ Bq / (P * a ^ q)) := by
    obtain ⟨_, _, Pr_fk, R_fk, M_p, M_b, M_pin_fk, K_p_raw, K_b_raw, K_pin_raw,
      hPE_fk, hPμ_fk, hPF_fk, HR_fk, -, -, -, -, hFa_dom_fk, -, -, -,
      hMp_eq, hMb_eq, hMpin_eq, hKp_int, hKb_int, hKpin_int,
      hKp_ft, hKb_ft, hKpin_ft, hpt_fk, hmom_fk⟩ := hfk_fam β hβ_fk
    obtain ⟨_, hNE_fk, hR_fk⟩ := res_eq_of_isResolventOn ha hν1 hν2.le hPE_fk hPμ_fk hPF_fk HR_fk
    have hPr_E : (prof K K' ν β).E = profE K K' β ν y :=
      (prof_spec ⟨Pr_fk, hPE_fk, hPμ_fk, hPF_fk⟩).1
    have hRQ_fk : ∀ z : ℂ, |z.re| < a / 64 →
        SpecChain.reducedRes R_fk (a / 32) z = RQ K K' ν β z := fun z hz => by
      change SpecChain.reducedRes R_fk (a / 32) z = SpecChain.reducedRes (res K K' ν β) (a / 32) z
      unfold SpecChain.reducedRes
      by_cases hlt : ‖z‖ < a / 32
      · simp only [hlt, ↓reduceIte, cauchyRes]
        congr 1
        exact circleIntegral.integral_congr (by positivity) fun w hw =>
          congrArg (fun T : X2Space a →L[ℂ] X2Space a => (w - z)⁻¹ • T) (hR_fk w (hSph32 hw))
      · simp only [hlt, ↓reduceIte]
        push Not at hlt
        let P_fk : X2Space a →L[ℂ] X2Space a := rieszP R_fk 0 (a / 32)
        have hP_fk : P_fk = rieszP (res K K' ν β) 0 (a / 32) := by
          unfold P_fk rieszP cInt; congr 1
          exact circleIntegral.integral_congr (by positivity) fun w hw =>
            congrArg (fun T : X2Space a →L[ℂ] X2Space a => (1 : ℂ) • T) (hR_fk w (hSph32 hw))
        exact (congrArg (fun T : X2Space a →L[ℂ] X2Space a => T * (1 - P_fk))
          (hR_fk z (hU_out z hz hlt))).trans
          (congrArg (fun T : X2Space a →L[ℂ] X2Space a => res K K' ν β z * (1 - T)) hP_fk)
    have hburn_fk : R10.burnSource (a := a) ν Pr_fk = burnOp K K' ν β :=
      burnSource_congr_E (hPE_fk.trans hPr_E.symm)
    -- Identify `M_p`, `M_b`, `M_pin_fk` with `Actual.Mprep`, `Actual.Mburn`, `Actual.Mpin` on `i ℝ`
    have hMord_at : ∀ (η : ℝ) (g : X2Space a),
        let z := ((η : ℂ) * I)
        ∃ hW : R10.pairFormDomain ha (R10.filterW ha ω P (asmW' K K' β ν y) (Fa K K' ν β) z (RQ K K' ν β z g)),
          Mord K K' ν β M ω P z g =
            BurnRows.toY0C2 (M := M) ha Pr_fk hP0
              (R10.filterW ha ω P (asmW' K K' β ν y) (Fa K K' ν β) z (RQ K K' ν β z g)) hW
              (R10.filterK ha ω P (asmW' K K' β ν y) z (RQ K K' ν β z g))
              (R10.filterV ha ω P (asmW' K K' β ν y) z (RQ K K' ν β z g)) := fun η g => by
      have hzU : ((η : ℂ) * I) ∈ {z : ℂ | |z.re| < a / 64} := by simp; positivity
      obtain ⟨hU, hobs_g⟩ := hUobs_spec _ hzU g
      have hpin_g : pinM K K' ν β M ω ((η : ℂ) * I) g =
          R10.pinX ha ω P (asmW' K K' β ν y) (RQ K K' ν β ((η : ℂ) * I) g) := by
        change pinY0 K K' ν β M ω (Uobs K K' ν β M ((η : ℂ) * I) g) = _
        rw [hobs_g, pinY0_toY0_eq_pinX ha hP0 hω hωs hpin_in hU]
      have hk_g : kM K K' ν β M ω P ((η : ℂ) * I) g =
          R10.filterK ha ω P (asmW' K K' β ν y) ((η : ℂ) * I) (RQ K K' ν β ((η : ℂ) * I) g) := by
        change ((P : ℂ) / (((η : ℂ) * I) + (P : ℂ))) * pinM K K' ν β M ω ((η : ℂ) * I) g = _
        rw [hpin_g]; rfl
      have hv_g : vM K K' ν β M ω P ((η : ℂ) * I) g =
          R10.filterV ha ω P (asmW' K K' β ν y) ((η : ℂ) * I) (RQ K K' ν β ((η : ℂ) * I) g) := by
        change (((η : ℂ) * I) * (P : ℂ) / (((η : ℂ) * I) + (P : ℂ))) * pinM K K' ν β M ω ((η : ℂ) * I) g = _
        rw [hpin_g]; unfold R10.filterV R10.filterK; ring
      have hFa_dom : R10.pairFormDomain ha (Fa K K' ν β) := hFa_dom_fk
      have hW_dom : R10.pairFormDomain ha
          (R10.filterW ha ω P (asmW' K K' β ν y) (Fa K K' ν β) ((η : ℂ) * I) (RQ K K' ν β ((η : ℂ) * I) g)) :=
        hU.sub (hFa_dom.smul _)
      refine ⟨hW_dom, ?_⟩
      apply Prod.ext
      · change Uobs K K' ν β M ((η : ℂ) * I) g -
            kM K K' ν β M ω P ((η : ℂ) * I) g • FaY0 K K' ν β M =
          toY0 (M := M) ha Pr_fk hP0 _ hW_dom
        rw [hobs_g, hk_g, FaY0_eq ha hP0 hFa_dom,
          ← toY0_smul (M := M) (ha := ha) (Pr := prof K K' ν β) (hP0 := hP0) _ hFa_dom,
          ← toY0_sub (M := M) (ha := ha) (Pr := prof K K' ν β) (hP0 := hP0) hU (hFa_dom.smul _)]
        exact toY0_congr_profile (hPr_E.trans hPE_fk.symm) _ hW_dom
      · exact Prod.ext hk_g hv_g
    have hMp_imag : ∀ η : ℝ, M_p ((η : ℂ) * I) = Mprep K K' ν β M H J Kg ω P ((η : ℂ) * I) := fun η => by
      have hzU : ((η : ℂ) * I) ∈ {z : ℂ | |z.re| < a / 64} := by simp; positivity
      refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨hW1, h1⟩ := hMp_eq _ hzU v
      obtain ⟨hW2, h2⟩ := hMord_at η (embG K K' ν β H J Kg v)
      change M_p ((η : ℂ) * I) v = Mord K K' ν β M ω P ((η : ℂ) * I) (embG K K' ν β H J Kg v)
      rw [h1, h2]
      have hRQ_v : SpecChain.reducedRes R_fk (a / 32) ((η : ℂ) * I) (embX a P H J Kg v) =
          RQ K K' ν β ((η : ℂ) * I) (embG K K' ν β H J Kg v) :=
        congrArg (fun T : X2Space a →L[ℂ] X2Space a => T (embG K K' ν β H J Kg v)) (hRQ_fk _ hzU)
      exact Prod.ext
        (toY0_congr_vec (congrArg (R10.filterW ha ω P (asmW' K K' β ν y) (Fa K K' ν β) ((η : ℂ) * I)) hRQ_v) hW1 hW2)
        (Prod.ext
          (congrArg (R10.filterK ha ω P (asmW' K K' β ν y) ((η : ℂ) * I)) hRQ_v)
          (congrArg (R10.filterV ha ω P (asmW' K K' β ν y) ((η : ℂ) * I)) hRQ_v))
    have hMb_imag : ∀ η : ℝ, M_b ((η : ℂ) * I) = Mburn K K' ν β M ω P ((η : ℂ) * I) := fun η => by
      have hzU : ((η : ℂ) * I) ∈ {z : ℂ | |z.re| < a / 64} := by simp; positivity
      refine ContinuousLinearMap.ext fun h => ?_
      obtain ⟨hW1, h1⟩ := hMb_eq _ hzU h
      obtain ⟨hW2, h2⟩ := hMord_at η (burnOp K K' ν β h)
      change M_b ((η : ℂ) * I) h = Mord K K' ν β M ω P ((η : ℂ) * I) (burnOp K K' ν β h)
      rw [h1, h2]
      have hRQ_h : SpecChain.reducedRes R_fk (a / 32) ((η : ℂ) * I) (R10.burnSource (a := a) ν Pr_fk h) =
          RQ K K' ν β ((η : ℂ) * I) (burnOp K K' ν β h) :=
        (congrArg (fun T : X2Space a →L[ℂ] X2Space a => T (R10.burnSource (a := a) ν Pr_fk h))
          (hRQ_fk _ hzU)).trans
          (congrArg (RQ K K' ν β ((η : ℂ) * I)) (congrArg (fun S : XSpace a →L[ℂ] X2Space a => S h) hburn_fk))
      exact Prod.ext
        (toY0_congr_vec (congrArg (R10.filterW ha ω P (asmW' K K' β ν y) (Fa K K' ν β) ((η : ℂ) * I)) hRQ_h) hW1 hW2)
        (Prod.ext
          (congrArg (R10.filterK ha ω P (asmW' K K' β ν y) ((η : ℂ) * I)) hRQ_h)
          (congrArg (R10.filterV ha ω P (asmW' K K' β ν y) ((η : ℂ) * I)) hRQ_h))
    have hMpin_imag : ∀ η : ℝ, M_pin_fk ((η : ℂ) * I) = Mpin K K' ν β M ω ((η : ℂ) * I) := fun η => by
      have hzU : ((η : ℂ) * I) ∈ {z : ℂ | |z.re| < a / 64} := by simp; positivity
      refine ContinuousLinearMap.ext fun h => ?_
      have hRQ_h : SpecChain.reducedRes R_fk (a / 32) ((η : ℂ) * I) (R10.burnSource (a := a) ν Pr_fk h) =
          RQ K K' ν β ((η : ℂ) * I) (burnOp K K' ν β h) :=
        (congrArg (fun T : X2Space a →L[ℂ] X2Space a => T (R10.burnSource (a := a) ν Pr_fk h))
          (hRQ_fk _ hzU)).trans
          (congrArg (RQ K K' ν β ((η : ℂ) * I)) (congrArg (fun S : XSpace a →L[ℂ] X2Space a => S h) hburn_fk))
      have h1 := hMpin_eq _ hzU h
      obtain ⟨hU, hobs_h⟩ := hUobs_spec _ hzU (burnOp K K' ν β h)
      change M_pin_fk ((η : ℂ) * I) h =
        pinY0 K K' ν β M ω (Uobs K K' ν β M ((η : ℂ) * I) (burnOp K K' ν β h))
      rw [h1, hobs_h, pinY0_toY0_eq_pinX ha hP0 hω hωs hpin_in hU]
      exact congrArg (R10.pinX ha ω P (asmW' K K' β ν y)) hRQ_h
    obtain ⟨hMprep_d2, hMburn_d2, hMpin_d2⟩ :=
      filtered_mult_d2_integrable ha hP0 hUobs_diff hd2_Mord hd2_pin
    have hCfk_le_N : C_fk * a ^ D_fk ≤ N :=
      mul_le_mul hCfk_le_KN ((rpow_le_add_one_natPow ha1 hDfk0).trans (pow_le_pow_right₀ ha1_pos hDfk_le_DN))
        (by positivity) (by linarith)
    obtain ⟨hKp_c, hKp_pt, hKp_m⟩ := filtered_raw_to_canon ha hc0
      hKp_int (fun η => (hKp_ft η).trans (hMp_imag η)) hMprep_d2
      (fun t ht => (hpt_fk t ht).1) (fun q => ⟨(hmom_fk q).1, (hmom_fk q).2.1⟩)
    obtain ⟨hKb_c, hKb_pt, hKb_m⟩ := filtered_raw_to_canon ha hc0
      hKb_int (fun η => (hKb_ft η).trans (hMb_imag η)) hMburn_d2
      (fun t ht => (hpt_fk t ht).2.1) (fun q => ⟨(hmom_fk q).2.2.1, (hmom_fk q).2.2.2.1⟩)
    obtain ⟨hKpin_c, hKpin_pt, hKpin_m⟩ := filtered_raw_to_canon ha hc0
      hKpin_int (fun η => (hKpin_ft η).trans (hMpin_imag η)) hMpin_d2
      (fun t ht => (hpt_fk t ht).2.2) (fun q => ⟨(hmom_fk q).2.2.2.2.1, (hmom_fk q).2.2.2.2.2⟩)
    refine ⟨hKp_c, hKb_c, hKpin_c, fun t ht => ⟨?_, ?_, ?_⟩, fun q => ?_⟩
    · exact (hKp_pt t ht).trans (div_le_div_of_nonneg_right hCfk_le_N hP0.le)
    · exact (hKb_pt t ht).trans hCfk_le_N
    · exact (hKpin_pt t ht).trans (div_le_div_of_nonneg_right hCfk_le_N hP0.le)
    · have hfac_nn : 0 ≤ (q.factorial : ℝ) / (b - c) ^ q := by
        have : 0 < b - c := by linarith
        positivity
      have hNq_le : (C_fk * (q.factorial : ℝ) / (b - c) ^ q) * a ^ D_fk ≤
          N * (q.factorial : ℝ) / (b - c) ^ q := by
        calc (C_fk * (q.factorial : ℝ) / (b - c) ^ q) * a ^ D_fk
            = (C_fk * a ^ D_fk) * ((q.factorial : ℝ) / (b - c) ^ q) := by ring
          _ ≤ N * ((q.factorial : ℝ) / (b - c) ^ q) := mul_le_mul_of_nonneg_right hCfk_le_N hfac_nn
          _ = N * (q.factorial : ℝ) / (b - c) ^ q := by ring
      refine ⟨(hKp_m q).1, (hKp_m q).2.trans (div_le_div_of_nonneg_right hNq_le (by positivity)),
        (hKb_m q).1, (hKb_m q).2.trans (div_le_div_of_nonneg_right hNq_le (by positivity)),
        (hKpin_m q).1, (hKpin_m q).2.trans (div_le_div_of_nonneg_right hNq_le (by positivity))⟩
  -- Final package assembly
  exact ⟨ha, hP0, ha1, hP1, h2aP,
    hFa_Nc.trans (mul_le_mul_of_nonneg_right hNc_le_N hP0.le),
    hpin_Nc.trans (div_le_div_of_nonneg_right hNc_le_N hP0.le),
    hpc1.trans (div_le_div_of_nonneg_right hNc_le_N hP0.le),
    hpc2.trans (div_le_div_of_nonneg_right hNc_le_N hP0.le),
    hbc1.trans hNc_le_N,
    hbc2.trans (div_le_div_of_nonneg_right hNc_le_N hP0.le),
    hfk_canon.1, hfk_canon.2.1, hfk_canon.2.2.1, hfk_canon.2.2.2.1, hfk_canon.2.2.2.2⟩

set_option maxHeartbeats 1200000 in
/-- **Corollary `artificialv4:fullkernel` (unconditional constructed-family headline theorem,
paper lines 17643–17663)**:
For fixed prepared parameters `H ≥ 6`, `J ≥ 0`, `Kg ≥ 0`, observation strip width `M > 0`,
rate-comparison constants `0 < c₁ ≤ c₂`, and admissible pin weight `ω`, there exists `ε_* > 0`
such that for every fixed diffusivity `ν` with `1 < ν⁻¹ < 1 + ε_*`, there exist fixed constants
`0 < c < b < 1 / 1024`, `C_pt > 0`, `C_mom : ℕ → ℝ` (`> 0`), `D_N : ℕ`, and threshold `β₀` such
that for every profile `β ≥ β₀`:
1. The canonical full artificial raw burning pin kernel `Actual.KpinFull K K' ν β M ω` satisfies
   `IsInvFourierCont` for `Actual.MpinArt`, the pointwise bound `|t| e^{b a |t|} ‖KpinFull t‖ ≤ C_pt (a + 1)^{D_N} / P`,
   and all moments `∫ |t|^q e^{c a |t|} ‖KpinFull t‖ dt ≤ C_mom q (a + 1)^{D_N} / (P a^q)`.
2. For EVERY admissible filter rate `ϖ` with `2 a ≤ ϖ` and `c₁ P ≤ ϖ ≤ c₂ P` (including the
   explicit scale `ϖ = P_b = Actual.famP K K' ν β` whenever `c₁ ≤ 1 ≤ c₂`), the canonical full
   artificial prepared and burning filtered kernels `Actual.KprepFull` and `Actual.KburnFull`
   (with field observation space `Y₀ = Actual.Y0Space a P M`) satisfy `IsInvFourierCont` for
   `Actual.MprepArt` and `Actual.MburnArt`, the pointwise bounds
   `|t| e^{b a |t|} ‖KprepFull t‖ ≤ C_pt (a + 1)^{D_N} / P` and
   `|t| e^{b a |t|} ‖KburnFull t‖ ≤ C_pt (a + 1)^{D_N}`, and all moments `q : ℕ`:
   `∫ |t|^q e^{c a |t|} ‖KprepFull t‖ dt ≤ C_mom q (a + 1)^{D_N} / (P a^q)` and
   `∫ |t|^q e^{c a |t|} ‖KburnFull t‖ dt ≤ C_mom q (a + 1)^{D_N} / a^q`.

Existential binders: constants (`ε_star`, `b`, `c`, `C_pt`, `C_mom`, `D_N`, `β₀`) and proofs
(`hν1`, `hν2`, `ha`, `hP0`) ONLY. -/
theorem artificialv4_fullkernel_actual {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {M H J Kg c₁ c₂ : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (_ : 1 / 2 ≤ ν) (_ : ν < 1),
        ∃ b c C_pt : ℝ, ∃ C_mom : ℕ → ℝ, ∃ D_N : ℕ, ∃ β₀ : ℝ,
          0 < c ∧ c < b ∧ b < 1 / 1024 ∧ 0 < C_pt ∧ (∀ q, 0 < C_mom q) ∧
          ∀ β ≥ β₀,
            ∃ (_ : 0 < famA K K' ν β) (_ : 0 < famP K K' ν β),
              let a := famA K K' ν β
              let P := famP K K' ν β
              2 * a ≤ P ∧
              IsInvFourierCont (fun η => MpinArt K K' ν β M ω ((η : ℂ) * I))
                (KpinFull K K' ν β M ω) ∧
              (∀ t : ℝ, t ≠ 0 →
                |t| * Real.exp (b * a * |t|) * ‖KpinFull K K' ν β M ω t‖ ≤
                  C_pt * (a + 1) ^ D_N / P) ∧
              (∀ q : ℕ,
                Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                  ‖KpinFull K K' ν β M ω t‖) ∧
                ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                  ‖KpinFull K K' ν β M ω t‖ ≤
                  C_mom q * (a + 1) ^ D_N / (P * a ^ q)) ∧
              ∀ ϖ : ℝ, 2 * a ≤ ϖ → c₁ * P ≤ ϖ → ϖ ≤ c₂ * P →
                IsInvFourierCont (fun η => MprepArt K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))
                  (KprepFull K K' ν β M H J Kg ω ϖ) ∧
                IsInvFourierCont (fun η => MburnArt K K' ν β M ω ϖ ((η : ℂ) * I))
                  (KburnFull K K' ν β M ω ϖ) ∧
                (∀ t : ℝ, t ≠ 0 →
                  |t| * Real.exp (b * a * |t|) * ‖KprepFull K K' ν β M H J Kg ω ϖ t‖ ≤
                    C_pt * (a + 1) ^ D_N / P ∧
                  |t| * Real.exp (b * a * |t|) * ‖KburnFull K K' ν β M ω ϖ t‖ ≤
                    C_pt * (a + 1) ^ D_N) ∧
                (∀ q : ℕ,
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                    ‖KprepFull K K' ν β M H J Kg ω ϖ t‖) ∧
                  ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                    ‖KprepFull K K' ν β M H J Kg ω ϖ t‖ ≤
                    C_mom q * (a + 1) ^ D_N / (P * a ^ q) ∧
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                    ‖KburnFull K K' ν β M ω ϖ t‖) ∧
                  ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                    ‖KburnFull K K' ν β M ω ϖ t‖ ≤
                    C_mom q * (a + 1) ^ D_N / a ^ q) := by
  obtain ⟨ε_star, hε_star, hbase⟩ :=
    family_filtered_and_central_bounds hF hM0 hH6 hJ0 hKg0 hω hωs hd₀
  refine ⟨ε_star, hε_star, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, b, c, KN, DN, β₀, hc0, hcb, hb1024, hKN1, hfam⟩ := hbase hL1 hL2
  have hc₂0 : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hbc0 : 0 < b - c := by linarith
  have hbc1 : b - c ≤ 1 := by linarith
  let M_q : ℕ → ℝ := fun q => (1 / (b - c)) ^ q
  have hMq0 : M_q 0 = 1 := by simp [M_q]
  have hMq1 : ∀ q : ℕ, 1 ≤ M_q q := fun q =>
    one_le_pow₀ ((one_le_div hbc0).mpr hbc1)
  let C_p_raw : ℝ := 4 + (c₂ + 1) + 8 * (1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) +
    (4 / 3) * (1 + 2 / c₁ + 16 / 3) + (2 / c₁) * (4 + 2 / c₁ + 4) + 12
  let C_pt : ℝ := max (C_p_raw * KN ^ 2) ((1 + 4 / 3) * KN)
  let C_m_raw : ℕ → ℝ := fun q =>
    (3 + (c₂ + 1) + (2 : ℝ) ^ (q + 2) * (1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) +
      (1 + 2 / c₁ + 4) / (1 - c) ^ (q + 1) + (4 / c₁ + 4 + 4 / c₁)) * (q.factorial : ℝ) * M_q q
  let C_mom : ℕ → ℝ := fun q =>
    max (C_m_raw q * KN ^ 2) (((1 + 1 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * M_q q) * KN)
  have h1c : 0 < 1 - c := by linarith
  have hCpt0 : 0 < C_pt := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hCm0 : ∀ q, 0 < C_mom q := fun q => by
    have hMq_pos : 0 < M_q q := lt_of_lt_of_le zero_lt_one (hMq1 q)
    exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨hν1, hν2, b, c, C_pt, C_mom, 2 * DN + 1, β₀, hc0, hcb, hb1024, hCpt0, hCm0, fun β hβ => ?_⟩
  obtain ⟨ha, hP0, ha1, hP1, h2aP, hFa_N, -, hprep_chi, hprep_pin, hburn_chi, hburn_pin,
    hKp_c, hKb_c, hKpin_c, hpt_red, hmom_red⟩ := hfam β hβ
  let a := famA K K' ν β
  let P := famP K K' ν β
  let N := KN * (a + 1) ^ DN
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have hN1 : 1 ≤ N := by
    have h1 : (1 : ℝ) ≤ (a + 1) ^ DN := one_le_pow₀ ha1_pos
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ KN * (a + 1) ^ DN := mul_le_mul hKN1 h1 zero_le_one (by linarith)
  have h1aN2 : (1 + a) * N ^ 2 = KN ^ 2 * (a + 1) ^ (2 * DN + 1) := by
    dsimp only [N]; rw [mul_pow, ← pow_mul, mul_comm DN 2, pow_succ]; ring
  have hN_le_poly : N ≤ KN * (a + 1) ^ (2 * DN + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1_pos (by omega)) (by linarith)
  -- Helper: extract componentwise `W_P`, `k_P`, `v_P` from a product `YSpace` kernel `K_prod`
  let projW : (YSpace a P M) →L[ℂ] (Y0Space a P M) := ContinuousLinearMap.fst ℂ _ _
  let projKV : (YSpace a P M) →L[ℂ] (ℂ × ℂ) := ContinuousLinearMap.snd ℂ _ _
  let projK : (YSpace a P M) →L[ℂ] ℂ := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp projKV
  let projV : (YSpace a P M) →L[ℂ] ℂ := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp projKV
  -- (1) Full artificial raw burning pin kernel `KpinFull`
  have hpin_full := fullArt_pin_basis_free (M_q := M_q)
    ha1 hc0 hcb (by linarith) hN1 (by positivity : 0 ≤ 1 / P) hMq1
    (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β))
    (by simpa [div_eq_mul_inv] using hburn_pin)
    (fun η => Mpin K K' ν β M ω ((η : ℂ) * I)) (Kpin K K' ν β M ω) hKpin_c
    (fun q => ⟨(hmom_red q).2.2.2.2.1, (hmom_red q).2.2.2.2.2.trans_eq (by
      dsimp only [M_q, N, a, P]; rw [div_pow, one_pow]; field_simp [hP0.ne', hbc0.ne', ha.ne'])⟩)
    (fun t ht => (hpt_red t ht).2.2.trans_eq (by ring))
  have hMpin_eq : (fun η : ℝ => Mpin K K' ν β M ω ((η : ℂ) * I) +
        (((η : ℂ) * I + (a : ℂ))⁻¹ •
          (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β)))) =
      fun η : ℝ => MpinArt K K' ν β M ω ((η : ℂ) * I) := by
    funext η; refine ContinuousLinearMap.ext fun h => ?_
    change pinY0 K K' ν β M ω (Uobs K K' ν β M ((η : ℂ) * I) (burnOp K K' ν β h)) +
        ((η : ℂ) * I + (a : ℂ))⁻¹ * pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (burnOp K K' ν β h)) =
      pinY0 K K' ν β M ω (Uobs K K' ν β M ((η : ℂ) * I) (burnOp K K' ν β h) +
        ((η : ℂ) * I + (a : ℂ))⁻¹ • PiCenY0 K K' ν β M (burnOp K K' ν β h))
    rw [map_add, map_smul]; rfl
  dsimp only at hpin_full
  dsimp only [a] at hMpin_eq
  rw [hMpin_eq] at hpin_full
  refine ⟨ha, hP0, h2aP, hpin_full.1, ?_, ?_, ?_⟩
  · intro t ht
    refine (hpin_full.2.1 t ht).trans ?_
    calc (1 + 4 / 3) * N * (1 / P) ≤ ((1 + 4 / 3) * KN) * (a + 1) ^ (2 * DN + 1) / P := by
          have h1 := mul_le_mul_of_nonneg_left hN_le_poly (by norm_num : (0 : ℝ) ≤ 1 + 4 / 3)
          calc (1 + 4 / 3) * N * (1 / P) = ((1 + 4 / 3) * N) / P := by ring
            _ ≤ ((1 + 4 / 3) * (KN * (a + 1) ^ (2 * DN + 1))) / P := div_le_div_of_nonneg_right h1 hP0.le
            _ = _ := by ring
      _ ≤ C_pt * (a + 1) ^ (2 * DN + 1) / P :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hP0.le
  · intro q
    refine ⟨(hpin_full.2.2 q).1, (hpin_full.2.2 q).2.trans ?_⟩
    have hfac_nn : 0 ≤ (1 + 1 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * M_q q := by
      have : 0 ≤ M_q q := le_trans zero_le_one (hMq1 q); positivity
    calc ((1 + 1 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * M_q q) * N * (1 / P) / a ^ q
        = (((1 + 1 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * M_q q) * N) / (P * a ^ q) := by ring
      _ ≤ (((1 + 1 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * M_q q) * (KN * (a + 1) ^ (2 * DN + 1))) / (P * a ^ q) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN_le_poly hfac_nn) (by positivity)
      _ = (((1 + 1 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * M_q q) * KN) * (a + 1) ^ (2 * DN + 1) / (P * a ^ q) := by ring
      _ ≤ C_mom q * (a + 1) ^ (2 * DN + 1) / (P * a ^ q) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
  · -- (2) Prepared & burning full artificial filtered kernels at EVERY admissible rate `ϖ`
    intro ϖ hϖa hϖ1 hϖ2
    -- Prepared branch (`D_in = 1 / P`, `D_pin = 1 / P`)
    let K_pW := fun t => projW.comp (Kprep K K' ν β M H J Kg ω t)
    let K_pk := fun t => projK.comp (Kprep K K' ν β M H J Kg ω t)
    let K_pv := fun t => projV.comp (Kprep K K' ν β M H J Kg ω t)
    have hKp_norm_le : ∀ t, ‖K_pW t‖ ≤ ‖Kprep K K' ν β M H J Kg ω t‖ ∧
        ‖K_pk t‖ ≤ ‖Kprep K K' ν β M H J Kg ω t‖ ∧ ‖K_pv t‖ ≤ ‖Kprep K K' ν β M H J Kg ω t‖ := fun t => by
      refine ⟨?_, ?_, ?_⟩
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
          (norm_fst_le _).trans (ContinuousLinearMap.le_opNorm _ v)
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
          ((norm_fst_le _).trans (norm_snd_le _)).trans (ContinuousLinearMap.le_opNorm _ v)
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
          ((norm_snd_le _).trans (norm_snd_le _)).trans (ContinuousLinearMap.le_opNorm _ v)
    have hprep_full := fullArt_triple_basis_free (M_q := M_q)
      ha1 hP1 hc0 hcb (by linarith) hc₁ hϖa hϖ1 hϖ2 hN1 (by positivity : 0 ≤ 1 / P)
      (by positivity : 0 ≤ 1 / P) le_rfl hMq0 hMq1 hFa_N
      ((PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
          (FaY0 K K' ν β M)).comp (embG K K' ν β H J Kg))
      (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (embG K K' ν β H J Kg))
      (by simpa [div_eq_mul_inv] using hprep_chi) (by simpa [div_eq_mul_inv] using hprep_pin)
      (fun η => (Uobs K K' ν β M ((η : ℂ) * I)).comp (embG K K' ν β H J Kg))
      (fun η => (pinM K K' ν β M ω ((η : ℂ) * I)).comp (embG K K' ν β H J Kg))
      K_pW K_pk K_pv
      (isInvFourierCont_comp_clm
        ((ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (YSpace a P M) (Y0Space a P M)) projW) hKp_c)
      (isInvFourierCont_comp_clm
        ((ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (YSpace a P M) ℂ) projK) hKp_c)
      (isInvFourierCont_comp_clm
        ((ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (YSpace a P M) ℂ) projV) hKp_c)
      (fun q => by
        have hmq := hmom_red q
        have hwt_m : AEStronglyMeasurable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)) volume :=
          ((continuous_abs.pow q).mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable
        have hbd_eq : N * (q.factorial : ℝ) / (b - c) ^ q / (P * a ^ q) =
            N * (q.factorial : ℝ) * M_q q * (1 / P) / a ^ q := by
          dsimp only [M_q]; rw [div_pow, one_pow]; field_simp [hP0.ne', hbc0.ne', ha.ne']
        have hW_i : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pW t‖) volume :=
          hmq.1.mono' (hwt_m.mul ((ContinuousLinearMap.compL ℂ _ _ _) projW |>.continuous.comp_aestronglyMeasurable hKp_c.1.aestronglyMeasurable).norm)
            (Eventually.of_forall fun t => by
              rw [Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (hKp_norm_le t).1 (by positivity))
        have hk_i : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pk t‖) volume :=
          hmq.1.mono' (hwt_m.mul ((ContinuousLinearMap.compL ℂ _ _ _) projK |>.continuous.comp_aestronglyMeasurable hKp_c.1.aestronglyMeasurable).norm)
            (Eventually.of_forall fun t => by
              rw [Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (hKp_norm_le t).2.1 (by positivity))
        have hv_i : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pv t‖) volume :=
          hmq.1.mono' (hwt_m.mul ((ContinuousLinearMap.compL ℂ _ _ _) projV |>.continuous.comp_aestronglyMeasurable hKp_c.1.aestronglyMeasurable).norm)
            (Eventually.of_forall fun t => by
              rw [Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (hKp_norm_le t).2.2 (by positivity))
        exact ⟨hW_i, hk_i, hv_i,
          (integral_mono hW_i hmq.1 fun t => mul_le_mul_of_nonneg_left (hKp_norm_le t).1 (by positivity)).trans (hmq.2.1.trans_eq hbd_eq),
          (integral_mono hk_i hmq.1 fun t => mul_le_mul_of_nonneg_left (hKp_norm_le t).2.1 (by positivity)).trans (hmq.2.1.trans_eq hbd_eq),
          (integral_mono hv_i hmq.1 fun t => mul_le_mul_of_nonneg_left (hKp_norm_le t).2.2 (by positivity)).trans (hmq.2.1.trans_eq hbd_eq)⟩)
      (fun t ht => by
        have hp := (hpt_red t ht).1.trans_eq (by ring : N / P = N * (1 / P))
        exact ⟨(mul_le_mul_of_nonneg_left (hKp_norm_le t).1 (by positivity)).trans hp,
          (mul_le_mul_of_nonneg_left (hKp_norm_le t).2.1 (by positivity)).trans hp,
          (mul_le_mul_of_nonneg_left (hKp_norm_le t).2.2 (by positivity)).trans hp⟩)
    -- Identify the multiplier of `hprep_full` with `MprepArt`
    have hMp_art_eq :
        (fun η : ℝ =>
          (((Uobs K K' ν β M ((η : ℂ) * I)).comp (embG K K' ν β H J Kg) +
              ((η : ℂ) * I + (a : ℂ))⁻¹ •
                ((PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
                    (FaY0 K K' ν β M)).comp (embG K K' ν β H J Kg) +
                  (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
                    (embG K K' ν β H J Kg)).smulRight (FaY0 K K' ν β M))) -
            (((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) •
              ((pinM K K' ν β M ω ((η : ℂ) * I)).comp (embG K K' ν β H J Kg) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ •
                  (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
                    (embG K K' ν β H J Kg)))).smulRight (FaY0 K K' ν β M)).prod
           ((((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) •
              ((pinM K K' ν β M ω ((η : ℂ) * I)).comp (embG K K' ν β H J Kg) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ •
                  (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
                    (embG K K' ν β H J Kg)))).prod
            ((((η : ℂ) * I) * (ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) •
              ((pinM K K' ν β M ω ((η : ℂ) * I)).comp (embG K K' ν β H J Kg) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ •
                  (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
                    (embG K K' ν β H J Kg)))))) =
        fun η : ℝ => MprepArt K K' ν β M H J Kg ω ϖ ((η : ℂ) * I) := by
      funext η; refine ContinuousLinearMap.ext fun v => ?_
      have hpin_v : (pinM K K' ν β M ω ((η : ℂ) * I) (embG K K' ν β H J Kg v) +
            ((η : ℂ) * I + (a : ℂ))⁻¹ * pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (embG K K' ν β H J Kg v))) =
          pinMArt K K' ν β M ω ((η : ℂ) * I) (embG K K' ν β H J Kg v) := by
        change pinY0 K K' ν β M ω (Uobs K K' ν β M ((η : ℂ) * I) (embG K K' ν β H J Kg v)) + _ =
          pinY0 K K' ν β M ω (Uobs K K' ν β M ((η : ℂ) * I) (embG K K' ν β H J Kg v) +
            ((η : ℂ) * I + (a : ℂ))⁻¹ • PiCenY0 K K' ν β M (embG K K' ν β H J Kg v))
        rw [map_add, map_smul]; rfl
      apply Prod.ext
      · change (Uobs K K' ν β M ((η : ℂ) * I) (embG K K' ν β H J Kg v) +
            ((η : ℂ) * I + (a : ℂ))⁻¹ •
              ((PiCenY0 K K' ν β M (embG K K' ν β H J Kg v) -
                pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (embG K K' ν β H J Kg v)) • FaY0 K K' ν β M) +
                pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (embG K K' ν β H J Kg v)) • FaY0 K K' ν β M)) -
            (((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) *
              (pinM K K' ν β M ω ((η : ℂ) * I) (embG K K' ν β H J Kg v) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ *
                  pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (embG K K' ν β H J Kg v)))) • FaY0 K K' ν β M =
          (Uobs K K' ν β M ((η : ℂ) * I) (embG K K' ν β H J Kg v) +
            ((η : ℂ) * I + (a : ℂ))⁻¹ • PiCenY0 K K' ν β M (embG K K' ν β H J Kg v)) -
            (((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) *
              pinMArt K K' ν β M ω ((η : ℂ) * I) (embG K K' ν β H J Kg v)) • FaY0 K K' ν β M
        rw [sub_add_cancel, hpin_v]
      · apply Prod.ext
        · change ((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) *
              (pinM K K' ν β M ω ((η : ℂ) * I) (embG K K' ν β H J Kg v) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ *
                  pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (embG K K' ν β H J Kg v))) =
            ((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) * pinMArt K K' ν β M ω ((η : ℂ) * I) (embG K K' ν β H J Kg v)
          rw [hpin_v]
        · change (((η : ℂ) * I) * (ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) *
              (pinM K K' ν β M ω ((η : ℂ) * I) (embG K K' ν β H J Kg v) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ *
                  pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (embG K K' ν β H J Kg v))) =
            (((η : ℂ) * I) * (ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) *
              pinMArt K K' ν β M ω ((η : ℂ) * I) (embG K K' ν β H J Kg v)
          rw [hpin_v]
    dsimp only at hprep_full
    dsimp only [a] at hMp_art_eq
    rw [hMp_art_eq] at hprep_full
    -- Burning branch (`D_in = 1`, `D_pin = 1 / P`)
    let K_bW := fun t => projW.comp (Kburn K K' ν β M ω t)
    let K_bk := fun t => projK.comp (Kburn K K' ν β M ω t)
    let K_bv := fun t => projV.comp (Kburn K K' ν β M ω t)
    have hKb_norm_le : ∀ t, ‖K_bW t‖ ≤ ‖Kburn K K' ν β M ω t‖ ∧
        ‖K_bk t‖ ≤ ‖Kburn K K' ν β M ω t‖ ∧ ‖K_bv t‖ ≤ ‖Kburn K K' ν β M ω t‖ := fun t => by
      refine ⟨?_, ?_, ?_⟩
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h =>
          (norm_fst_le _).trans (ContinuousLinearMap.le_opNorm _ h)
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h =>
          ((norm_fst_le _).trans (norm_snd_le _)).trans (ContinuousLinearMap.le_opNorm _ h)
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h =>
          ((norm_snd_le _).trans (norm_snd_le _)).trans (ContinuousLinearMap.le_opNorm _ h)
    have hburn_full := fullArt_triple_basis_free (M_q := M_q)
      ha1 hP1 hc0 hcb (by linarith) hc₁ hϖa hϖ1 hϖ2 hN1 zero_le_one
      (by positivity : 0 ≤ 1 / P) ((div_le_one hP0).mpr hP1) hMq0 hMq1 hFa_N
      ((PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
          (FaY0 K K' ν β M)).comp (burnOp K K' ν β))
      (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β))
      (by simpa [mul_one] using hburn_chi) (by simpa [div_eq_mul_inv] using hburn_pin)
      (fun η => (Uobs K K' ν β M ((η : ℂ) * I)).comp (burnOp K K' ν β))
      (fun η => (pinM K K' ν β M ω ((η : ℂ) * I)).comp (burnOp K K' ν β))
      K_bW K_bk K_bv
      (isInvFourierCont_comp_clm
        ((ContinuousLinearMap.compL ℂ (XSpace a) (YSpace a P M) (Y0Space a P M)) projW) hKb_c)
      (isInvFourierCont_comp_clm
        ((ContinuousLinearMap.compL ℂ (XSpace a) (YSpace a P M) ℂ) projK) hKb_c)
      (isInvFourierCont_comp_clm
        ((ContinuousLinearMap.compL ℂ (XSpace a) (YSpace a P M) ℂ) projV) hKb_c)
      (fun q => by
        have hmq := hmom_red q
        have hwt_m : AEStronglyMeasurable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)) volume :=
          ((continuous_abs.pow q).mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable
        have hbd_eq : N * (q.factorial : ℝ) / (b - c) ^ q / a ^ q =
            N * (q.factorial : ℝ) * M_q q * 1 / a ^ q := by
          dsimp only [M_q]; rw [div_pow, one_pow]; field_simp [hbc0.ne', ha.ne']
        have hW_i : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_bW t‖) volume :=
          hmq.2.2.1.mono' (hwt_m.mul ((ContinuousLinearMap.compL ℂ _ _ _) projW |>.continuous.comp_aestronglyMeasurable hKb_c.1.aestronglyMeasurable).norm)
            (Eventually.of_forall fun t => by
              rw [Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (hKb_norm_le t).1 (by positivity))
        have hk_i : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_bk t‖) volume :=
          hmq.2.2.1.mono' (hwt_m.mul ((ContinuousLinearMap.compL ℂ _ _ _) projK |>.continuous.comp_aestronglyMeasurable hKb_c.1.aestronglyMeasurable).norm)
            (Eventually.of_forall fun t => by
              rw [Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (hKb_norm_le t).2.1 (by positivity))
        have hv_i : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_bv t‖) volume :=
          hmq.2.2.1.mono' (hwt_m.mul ((ContinuousLinearMap.compL ℂ _ _ _) projV |>.continuous.comp_aestronglyMeasurable hKb_c.1.aestronglyMeasurable).norm)
            (Eventually.of_forall fun t => by
              rw [Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (hKb_norm_le t).2.2 (by positivity))
        exact ⟨hW_i, hk_i, hv_i,
          (integral_mono hW_i hmq.2.2.1 fun t => mul_le_mul_of_nonneg_left (hKb_norm_le t).1 (by positivity)).trans (hmq.2.2.2.1.trans_eq hbd_eq),
          (integral_mono hk_i hmq.2.2.1 fun t => mul_le_mul_of_nonneg_left (hKb_norm_le t).2.1 (by positivity)).trans (hmq.2.2.2.1.trans_eq hbd_eq),
          (integral_mono hv_i hmq.2.2.1 fun t => mul_le_mul_of_nonneg_left (hKb_norm_le t).2.2 (by positivity)).trans (hmq.2.2.2.1.trans_eq hbd_eq)⟩)
      (fun t ht => by
        have hb := (hpt_red t ht).2.1.trans_eq (mul_one N).symm
        exact ⟨(mul_le_mul_of_nonneg_left (hKb_norm_le t).1 (by positivity)).trans hb,
          (mul_le_mul_of_nonneg_left (hKb_norm_le t).2.1 (by positivity)).trans hb,
          (mul_le_mul_of_nonneg_left (hKb_norm_le t).2.2 (by positivity)).trans hb⟩)
    have hMb_art_eq :
        (fun η : ℝ =>
          (((Uobs K K' ν β M ((η : ℂ) * I)).comp (burnOp K K' ν β) +
              ((η : ℂ) * I + (a : ℂ))⁻¹ •
                ((PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
                    (FaY0 K K' ν β M)).comp (burnOp K K' ν β) +
                  (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
                    (burnOp K K' ν β)).smulRight (FaY0 K K' ν β M))) -
            (((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) •
              ((pinM K K' ν β M ω ((η : ℂ) * I)).comp (burnOp K K' ν β) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ •
                  (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
                    (burnOp K K' ν β)))).smulRight (FaY0 K K' ν β M)).prod
           ((((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) •
              ((pinM K K' ν β M ω ((η : ℂ) * I)).comp (burnOp K K' ν β) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ •
                  (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
                    (burnOp K K' ν β)))).prod
            ((((η : ℂ) * I) * (ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) •
              ((pinM K K' ν β M ω ((η : ℂ) * I)).comp (burnOp K K' ν β) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ •
                  (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
                    (burnOp K K' ν β)))))) =
        fun η : ℝ => MburnArt K K' ν β M ω ϖ ((η : ℂ) * I) := by
      funext η; refine ContinuousLinearMap.ext fun h => ?_
      have hpin_h : (pinM K K' ν β M ω ((η : ℂ) * I) (burnOp K K' ν β h) +
            ((η : ℂ) * I + (a : ℂ))⁻¹ * pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (burnOp K K' ν β h))) =
          pinMArt K K' ν β M ω ((η : ℂ) * I) (burnOp K K' ν β h) := by
        change pinY0 K K' ν β M ω (Uobs K K' ν β M ((η : ℂ) * I) (burnOp K K' ν β h)) + _ =
          pinY0 K K' ν β M ω (Uobs K K' ν β M ((η : ℂ) * I) (burnOp K K' ν β h) +
            ((η : ℂ) * I + (a : ℂ))⁻¹ • PiCenY0 K K' ν β M (burnOp K K' ν β h))
        rw [map_add, map_smul]; rfl
      apply Prod.ext
      · change (Uobs K K' ν β M ((η : ℂ) * I) (burnOp K K' ν β h) +
            ((η : ℂ) * I + (a : ℂ))⁻¹ •
              ((PiCenY0 K K' ν β M (burnOp K K' ν β h) -
                pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (burnOp K K' ν β h)) • FaY0 K K' ν β M) +
                pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (burnOp K K' ν β h)) • FaY0 K K' ν β M)) -
            (((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) *
              (pinM K K' ν β M ω ((η : ℂ) * I) (burnOp K K' ν β h) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ *
                  pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (burnOp K K' ν β h)))) • FaY0 K K' ν β M =
          (Uobs K K' ν β M ((η : ℂ) * I) (burnOp K K' ν β h) +
            ((η : ℂ) * I + (a : ℂ))⁻¹ • PiCenY0 K K' ν β M (burnOp K K' ν β h)) -
            (((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) *
              pinMArt K K' ν β M ω ((η : ℂ) * I) (burnOp K K' ν β h)) • FaY0 K K' ν β M
        rw [sub_add_cancel, hpin_h]
      · apply Prod.ext
        · change ((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) *
              (pinM K K' ν β M ω ((η : ℂ) * I) (burnOp K K' ν β h) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ *
                  pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (burnOp K K' ν β h))) =
            ((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) * pinMArt K K' ν β M ω ((η : ℂ) * I) (burnOp K K' ν β h)
          rw [hpin_h]
        · change (((η : ℂ) * I) * (ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) *
              (pinM K K' ν β M ω ((η : ℂ) * I) (burnOp K K' ν β h) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ *
                  pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (burnOp K K' ν β h))) =
            (((η : ℂ) * I) * (ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) *
              pinMArt K K' ν β M ω ((η : ℂ) * I) (burnOp K K' ν β h)
          rw [hpin_h]
    dsimp only at hburn_full
    dsimp only [a] at hMb_art_eq
    rw [hMb_art_eq] at hburn_full
    refine ⟨hprep_full.1, hburn_full.1, fun t ht => ⟨?_, ?_⟩, fun q => ?_⟩
    · refine (hprep_full.2.1 t ht).trans ?_
      calc C_p_raw * (1 + a) * N ^ 2 * (1 / P)
          = (C_p_raw * KN ^ 2) * (a + 1) ^ (2 * DN + 1) / P := by
            have := h1aN2; dsimp only [N] at this; rw [mul_assoc C_p_raw, this]; ring
        _ ≤ C_pt * (a + 1) ^ (2 * DN + 1) / P :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hP0.le
    · refine (hburn_full.2.1 t ht).trans ?_
      calc C_p_raw * (1 + a) * N ^ 2 * 1
          = (C_p_raw * KN ^ 2) * (a + 1) ^ (2 * DN + 1) := by
            have := h1aN2; dsimp only [N] at this; rw [mul_one, mul_assoc C_p_raw, this]; ring
        _ ≤ C_pt * (a + 1) ^ (2 * DN + 1) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · refine ⟨(hprep_full.2.2 q).1, (hprep_full.2.2 q).2.trans ?_,
        (hburn_full.2.2 q).1, (hburn_full.2.2 q).2.trans ?_⟩
      · calc C_m_raw q * (1 + a) * N ^ 2 * (1 / P) / a ^ q
            = (C_m_raw q * KN ^ 2) * (a + 1) ^ (2 * DN + 1) / (P * a ^ q) := by
              have := h1aN2; dsimp only [N] at this; rw [mul_assoc (C_m_raw q), this]; ring
          _ ≤ C_mom q * (a + 1) ^ (2 * DN + 1) / (P * a ^ q) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
      · calc C_m_raw q * (1 + a) * N ^ 2 * 1 / a ^ q
            = (C_m_raw q * KN ^ 2) * (a + 1) ^ (2 * DN + 1) / a ^ q := by
              have := h1aN2; dsimp only [N] at this; rw [mul_one, mul_assoc (C_m_raw q), this]; ring
          _ ≤ C_mom q * (a + 1) ^ (2 * DN + 1) / a ^ q :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)

end FullArtificialHeadline

end ThermoBlowup.Actual
