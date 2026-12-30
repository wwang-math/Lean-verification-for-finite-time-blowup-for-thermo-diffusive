/-
Copyright (c) 2026. All rights reserved.

# Track A — File A0: Named Banach Spaces, Resolvents, Artificial Operator, and Canonical Kernels

Provides canonical, total `noncomputable def` names (with uniqueness and characterization lemmas)
for all frozen-profile spaces, operators, resolvents, multipliers, and inverse-Fourier kernels
used across Track A (`ActualK1`–`ActualK9`):

1. **Canonical Fourier inversion (`invFourierCont`)**:
   - `invFourierCont M`: the unique integrable function `K : ℝ → E` continuous on `{0}ᶜ` with
     `K 0 = 0` and angular-frequency Fourier transform `∫ t, exp(-iωt) • K t = M ω`.
   - `isInvFourierCont_unique`, `integrable_fourier_eq_ae`, `invFourierCont_ae_eq`,
     `invFourierCont_moment_le`, `invFourierCont_weighted_le`, `invFourierCont_comp_clm`,
     `invFourierCont_add`.
   - `exists_continuousOffZero_of_second_deriv_integrable`: constructs a continuous-off-`0`
     representative from any integrable `K` with `∫ |t|² ‖K t‖ < ∞` and integrable `M''(i·)`.

2. **Named spaces, profile, coupled operator, resolvent, and artificial operator**:
   - `famY`, `famA`, `famP`, `famMu`, `XSpace`, `X2Space`, `GSpace`, `Y0Space`, `YSpace`.
   - `prof`, `lin`, `res`, `PiCen`, `QCen`, `RQ`, `Aart`, `Rart`, with profile-congruence,
     density of `(ouDomain ha).prod (ouDomain ha)`, resolvent-uniqueness, and artificial
     resolvent lemmas (`res_eq_of_isResolventOn`, `Aart_eq_of_sphere`, `Rart_left`, `Rart_right`).

3. **Named observations, pin functionals, dilation multiplier, and all frozen kernels**:
   - `Fa`, `FaY0`, `pin`, `pinY0`, `burnOp`, `embG`, `toY0`, `Uobs`, `PiCenY0`, `UobsArt`.
   - `FD`, `HD`, `KD` (bounded holomorphic extension of `R_Q(z) D` and its dilation kernel).
   - `pinM`, `kM`, `vM`, `WM`, `Mord`, `pinMArt`, `kMArt`, `vMArt`, `WMArt`, `MordArt`,
     `WMX`, `WMXArt`, `MordProd`, `MordProdArt`,
     `Mprep`, `MprepArt`, `Mburn`, `MburnArt`, `Mpin`, `MpinArt`,
     `MrawPrep`, `MrawBurn`, `MrawPrepArt`, `MrawBurnArt`,
     `MfiltPrepX`, `MfiltBurnX`, `MfiltPrepXArt`, `MfiltBurnXArt`.
   - Canonical kernels `KQ`, `Kprep`, `Kburn`, `Kpin`, `KprepFull`, `KburnFull`, `KpinFull`,
     `Kord`, `KordFull`, `KordPin`, `KordPinFull`, `KordProd`, `KordProdFull`, `KW`, `KWFull`,
     `Uprep`, `Uburn`, `UprepFull`, `UburnFull`, `Wprep`, `Wburn`, `WprepFull`, `WburnFull`.
-/
import ThermoBlowup.BurnRows6
import ThermoBlowup.KernelIdent
import ThermoBlowup.FreeGraph
import ThermoBlowup.FixedDomain

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real ComplexConjugate InnerProductSpace ENNReal FourierTransform Convolution

namespace ThermoBlowup.Actual

/-! ### Section 1: Canonical Continuous-Off-Zero Inverse Fourier Kernel -/

section CanonicalFourier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Specification of a canonical continuous-off-zero inverse Fourier kernel for `M : ℝ → E`. -/
def IsInvFourierCont (M : ℝ → E) (K : ℝ → E) : Prop :=
  Integrable K volume ∧
  ContinuousOn K ({0}ᶜ : Set ℝ) ∧
  K 0 = 0 ∧
  ∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • K t = M ω

/-- **Exact pointwise uniqueness everywhere on `ℝ`**: any two integrable functions continuous on
`{0}ᶜ`, vanishing at `0`, with the same angular-frequency Fourier transform are identically equal. -/
theorem isInvFourierCont_unique {M : ℝ → E} {K₁ K₂ : ℝ → E}
    (h₁ : IsInvFourierCont M K₁) (h₂ : IsInvFourierCont M K₂) :
    K₁ = K₂ := by
  funext t
  by_cases ht : t = 0
  · subst ht; exact h₁.2.2.1.trans h₂.2.2.1.symm
  · have hopen : IsOpen ({0}ᶜ : Set ℝ) := isOpen_compl_singleton
    have hc₁ : ContinuousAt K₁ t := h₁.2.1.continuousAt (hopen.mem_nhds ht)
    have hc₂ : ContinuousAt K₂ t := h₂.2.1.continuousAt (hopen.mem_nhds ht)
    exact KernelIdent.fourier_eq_of_continuousAt h₁.1 h₂.1
      (fun ω => (h₁.2.2.2 ω).trans (h₂.2.2.2 ω).symm) hc₁ hc₂

/-- The canonical inverse Fourier kernel of `M : ℝ → E`: the unique integrable function continuous
on `{0}ᶜ` with `K 0 = 0` and Fourier transform `M`, if one exists (and `0` otherwise). -/
noncomputable def invFourierCont (M : ℝ → E) : ℝ → E := by
  classical
  exact if h : ∃ K : ℝ → E, IsInvFourierCont M K then h.choose else 0

omit [CompleteSpace E] in
lemma invFourierCont_spec {M : ℝ → E} (h : ∃ K : ℝ → E, IsInvFourierCont M K) :
    IsInvFourierCont M (invFourierCont M) := by
  classical
  simp only [invFourierCont, dite_eq_left h]
  exact h.choose_spec

lemma invFourierCont_eq_of_spec {M : ℝ → E} {K : ℝ → E} (hK : IsInvFourierCont M K) :
    invFourierCont M = K :=
  isInvFourierCont_unique (invFourierCont_spec ⟨K, hK⟩) hK

/-- Any two integrable kernels with the same Fourier transform agree a.e. (`KernelIdent.fourier_eq_ae`). -/
theorem integrable_fourier_eq_ae {M : ℝ → E} {K₁ K₂ : ℝ → E}
    (h₁ : Integrable K₁ volume) (h₂ : Integrable K₂ volume)
    (hF₁ : ∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • K₁ t = M ω)
    (hF₂ : ∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • K₂ t = M ω) :
    K₁ =ᵐ[volume] K₂ :=
  KernelIdent.fourier_eq_ae h₁ h₂ fun ω => (hF₁ ω).trans (hF₂ ω).symm

/-- If `invFourierCont M` exists and `K` is any integrable kernel with Fourier transform `M`, then
`invFourierCont M =ᵐ[volume] K`. -/
lemma invFourierCont_ae_eq {M : ℝ → E} {K : ℝ → E}
    (hex : ∃ K₀ : ℝ → E, IsInvFourierCont M K₀)
    (hK : Integrable K volume)
    (hFK : ∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • K t = M ω) :
    invFourierCont M =ᵐ[volume] K :=
  integrable_fourier_eq_ae (invFourierCont_spec hex).1 hK (invFourierCont_spec hex).2.2.2 hFK

/-- Automatic transfer of weighted `L¹` moment bounds from any integrable representative `K` to
`invFourierCont M`. -/
lemma invFourierCont_moment_le {M : ℝ → E} {K : ℝ → E} {w : ℝ → ℝ} {B : ℝ}
    (hex : ∃ K₀ : ℝ → E, IsInvFourierCont M K₀)
    (hK : Integrable K volume)
    (hFK : ∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • K t = M ω)
    (hint : Integrable (fun t => w t * ‖K t‖) volume)
    (hle : ∫ t, w t * ‖K t‖ ≤ B) :
    Integrable (fun t => w t * ‖invFourierCont M t‖) volume ∧
    ∫ t, w t * ‖invFourierCont M t‖ ≤ B := by
  have hae : (fun t => w t * ‖K t‖) =ᵐ[volume] (fun t => w t * ‖invFourierCont M t‖) := by
    filter_upwards [(invFourierCont_ae_eq hex hK hFK).symm] with t ht
    rw [ht]
  refine ⟨hint.congr hae, ?_⟩
  rw [← integral_congr_ae hae]
  exact hle

/-- Automatic transfer of a weighted pointwise bound `w t * ‖K t‖ ≤ B` for `t ≠ 0` from any
integrable representative `K` to `invFourierCont M` at EVERY `t ≠ 0`. -/
lemma invFourierCont_weighted_le {M : ℝ → E} {K : ℝ → E} {w : ℝ → ℝ} {B : ℝ}
    (hex : ∃ K₀ : ℝ → E, IsInvFourierCont M K₀)
    (hK : Integrable K volume)
    (hFK : ∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • K t = M ω)
    (hw : ContinuousOn w ({0}ᶜ : Set ℝ))
    (hpt : ∀ t : ℝ, t ≠ 0 → w t * ‖K t‖ ≤ B) :
    ∀ t : ℝ, t ≠ 0 → w t * ‖invFourierCont M t‖ ≤ B := by
  intro t ht
  have hopen : IsOpen ({0}ᶜ : Set ℝ) := isOpen_compl_singleton
  have hae : K =ᵐ[volume] invFourierCont M := (invFourierCont_ae_eq hex hK hFK).symm
  have hbd : ∀ᵐ s ∂volume, w s * ‖K s‖ ≤ B := by
    have hne : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with s hs
    exact hpt s hs
  exact KernelIdent.weighted_norm_le_of_ae_eq_of_continuousAt hae
    ((invFourierCont_spec hex).2.1.continuousAt (hopen.mem_nhds ht))
    (hw.continuousAt (hopen.mem_nhds ht)) hbd

/-- Applying a continuous linear map `L : E →L[ℂ] F` commutes with `invFourierCont`. -/
lemma invFourierCont_comp_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (L : E →L[ℂ] F) {M : ℝ → E}
    (hex : ∃ K₀ : ℝ → E, IsInvFourierCont M K₀) :
    IsInvFourierCont (fun ω => L (M ω)) (fun t => L (invFourierCont M t)) ∧
    invFourierCont (fun ω => L (M ω)) = fun t => L (invFourierCont M t) := by
  have hsp := invFourierCont_spec hex
  have hL : IsInvFourierCont (fun ω => L (M ω)) (fun t => L (invFourierCont M t)) := by
    refine ⟨L.integrable_comp hsp.1, L.continuous.comp_continuousOn hsp.2.1, ?_, fun ω => ?_⟩
    · dsimp only; rw [hsp.2.2.1, map_zero]
    · have hint : Integrable (fun t : ℝ => Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • invFourierCont M t) volume := by
        refine hsp.1.norm.mono'
          (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul
            hsp.1.aestronglyMeasurable)
          (Eventually.of_forall fun t => ?_)
        rw [norm_smul, Complex.norm_exp]; simp
      have h1 := L.integral_comp_comm hint
      have h2 : (fun t : ℝ => L (Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • invFourierCont M t)) =
          fun t : ℝ => Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • L (invFourierCont M t) := by
        funext t; exact map_smul L _ _
      rw [← h2, h1, hsp.2.2.2 ω]
  exact ⟨hL, invFourierCont_eq_of_spec hL⟩

/-- `invFourierCont` is additive when both summands exist. -/
lemma invFourierCont_add {M₁ M₂ : ℝ → E}
    (h₁ : ∃ K₁ : ℝ → E, IsInvFourierCont M₁ K₁)
    (h₂ : ∃ K₂ : ℝ → E, IsInvFourierCont M₂ K₂) :
    IsInvFourierCont (fun ω => M₁ ω + M₂ ω) (fun t => invFourierCont M₁ t + invFourierCont M₂ t) ∧
    invFourierCont (fun ω => M₁ ω + M₂ ω) = fun t => invFourierCont M₁ t + invFourierCont M₂ t := by
  have hs₁ := invFourierCont_spec h₁
  have hs₂ := invFourierCont_spec h₂
  have hadd : IsInvFourierCont (fun ω => M₁ ω + M₂ ω)
      (fun t => invFourierCont M₁ t + invFourierCont M₂ t) := by
    refine ⟨hs₁.1.add hs₂.1, hs₁.2.1.add hs₂.2.1, ?_, fun ω => ?_⟩
    · simp [hs₁.2.2.1, hs₂.2.2.1]
    · have hint : ∀ K : ℝ → E, Integrable K volume →
          Integrable (fun t : ℝ => Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • K t) volume :=
        fun K hK => hK.norm.mono'
          (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul
            hK.aestronglyMeasurable)
          (Eventually.of_forall fun t => by rw [norm_smul, Complex.norm_exp]; simp)
      have heq : (fun t : ℝ => Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) •
          (invFourierCont M₁ t + invFourierCont M₂ t)) =
          (fun t : ℝ => Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • invFourierCont M₁ t +
            Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • invFourierCont M₂ t) := by
        funext t; exact smul_add _ _ _
      rw [heq, integral_add (hint _ hs₁.1) (hint _ hs₂.1), hs₁.2.2.2 ω, hs₂.2.2.2 ω]
  exact ⟨hadd, invFourierCont_eq_of_spec hadd⟩

/-- `invFourierCont` commutes with subtraction when both summands exist. -/
lemma invFourierCont_sub {M₁ M₂ : ℝ → E}
    (h₁ : ∃ K₁ : ℝ → E, IsInvFourierCont M₁ K₁)
    (h₂ : ∃ K₂ : ℝ → E, IsInvFourierCont M₂ K₂) :
    IsInvFourierCont (fun ω => M₁ ω - M₂ ω) (fun t => invFourierCont M₁ t - invFourierCont M₂ t) ∧
    invFourierCont (fun ω => M₁ ω - M₂ ω) = fun t => invFourierCont M₁ t - invFourierCont M₂ t := by
  have hs₁ := invFourierCont_spec h₁
  have hs₂ := invFourierCont_spec h₂
  have hsub : IsInvFourierCont (fun ω => M₁ ω - M₂ ω)
      (fun t => invFourierCont M₁ t - invFourierCont M₂ t) := by
    refine ⟨hs₁.1.sub hs₂.1, hs₁.2.1.sub hs₂.2.1, ?_, fun ω => ?_⟩
    · simp [hs₁.2.2.1, hs₂.2.2.1]
    · have hint : ∀ K : ℝ → E, Integrable K volume →
          Integrable (fun t : ℝ => Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • K t) volume :=
        fun K hK => hK.norm.mono'
          (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul
            hK.aestronglyMeasurable)
          (Eventually.of_forall fun t => by rw [norm_smul, Complex.norm_exp]; simp)
      have heq : (fun t : ℝ => Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) •
          (invFourierCont M₁ t - invFourierCont M₂ t)) =
          (fun t : ℝ => Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • invFourierCont M₁ t -
            Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • invFourierCont M₂ t) := by
        funext t; exact smul_sub _ _ _
      rw [heq, integral_sub (hint _ hs₁.1) (hint _ hs₂.1), hs₁.2.2.2 ω, hs₂.2.2.2 ω]
  exact ⟨hsub, invFourierCont_eq_of_spec hsub⟩

/-- Helper: if `H : ℝ → E` is integrable and `𝓕 H` is integrable, then `H =ᵐ[volume] 𝓕⁻ (𝓕 H)`. -/
lemma ae_eq_fourierInv_fourier {H : ℝ → E} (hH : Integrable H volume)
    (hFH : Integrable (𝓕 H) volume) :
    H =ᵐ[volume] 𝓕⁻ (𝓕 H) := by
  let φ : ℕ → ContDiffBump (0 : ℝ) := fun n =>
    { rIn := 1 / ((n : ℝ) + 1)
      rOut := 2 / ((n : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := div_lt_div_of_pos_right one_lt_two (by positivity) }
  have hφ_out : Tendsto (fun n : ℕ => (φ n).rOut) atTop (𝓝 0) := by
    have hadd : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hadd
  have hφ_ratio : ∀ᶠ n : ℕ in atTop, (φ n).rOut ≤ 2 * (φ n).rIn :=
    Eventually.of_forall fun n => by
      show 2 / ((n : ℝ) + 1) ≤ 2 * (1 / ((n : ℝ) + 1)); ring_nf; rfl
  have hae :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ_out hφ_ratio
      hH.locallyIntegrable
  have hconv_lim : ∀ t : ℝ,
      Tendsto (fun n : ℕ => ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H) t)
        atTop (𝓝 (𝓕⁻ (𝓕 H) t)) := by
    intro t
    have hEq : ∀ n : ℕ, ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H) t =
        ∫ ξ : ℝ, Complex.exp (((2 * π * ξ * t : ℝ) : ℂ) * I) •
          (𝓕 (fun s => ((φ n).normed volume s : ℂ)) ξ • 𝓕 H ξ) := by
      intro n
      let ψ : ℝ → ℝ := (φ n).normed volume
      let ψC : ℝ → ℂ := fun s => (ψ s : ℂ)
      have hψ_cont : Continuous ψ := (φ n).continuous_normed
      have hψ_supp : HasCompactSupport ψ := (φ n).hasCompactSupport_normed
      have hψC_cont : Continuous ψC := Complex.continuous_ofReal.comp hψ_cont
      have hψC_supp : HasCompactSupport ψC := hψ_supp.comp_left Complex.ofReal_zero
      have hψC_int : Integrable ψC volume := hψC_cont.integrable_of_hasCompactSupport hψC_supp
      let h : ℝ → E := ψC ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] H
      have hh_cont : Continuous h :=
        hψC_supp.continuous_convolution_left (ContinuousLinearMap.lsmul ℂ ℂ) hψC_cont hH.locallyIntegrable
      have hh_int : Integrable h volume := hψC_int.integrable_convolution (ContinuousLinearMap.lsmul ℂ ℂ) hH
      have hh_F : ∀ ξ : ℝ, 𝓕 h ξ = 𝓕 ψC ξ • 𝓕 H ξ := fun ξ =>
        Real.fourier_smul_convolution_eq hψC_int hH ξ
      have hFψ_bd : ∀ ξ : ℝ, ‖𝓕 ψC ξ‖ ≤ 1 := fun ξ => by
        rw [Real.fourier_real_eq_integral_exp_smul]
        calc ‖∫ s : ℝ, Complex.exp (((-2 * π * s * ξ : ℝ) : ℂ) * I) • ψC s‖
            ≤ ∫ s : ℝ, ‖Complex.exp (((-2 * π * s * ξ : ℝ) : ℂ) * I) • ψC s‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ s : ℝ, ψ s := by
              refine integral_congr_ae (Eventually.of_forall fun s => ?_)
              dsimp only
              rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
              simp only [ψC, Complex.norm_real, Real.norm_eq_abs]
              exact abs_of_nonneg ((φ n).nonneg_normed s)
          _ = 1 := (φ n).integral_normed
      have hFψC_cont : Continuous (𝓕 ψC) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (show Continuous fun p : ℝ × ℝ => ((innerₗ ℝ) p.1) p.2 from continuous_inner) hψC_int
      have hh_Fi : Integrable (𝓕 h) volume := by
        refine hFH.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
        · have : 𝓕 h = fun ξ => 𝓕 ψC ξ • 𝓕 H ξ := funext hh_F
          rw [this]
          exact hFψC_cont.aestronglyMeasurable.smul hFH.aestronglyMeasurable
        · rw [hh_F ξ, norm_smul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hFψ_bd ξ)
      have hinv := congrFun (hh_cont.fourierInv_fourier_eq hh_int hh_Fi) t
      have hsame : ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H) t = h t := by
        change (∫ s : ℝ, ψ s • H (t - s)) = ∫ s : ℝ, (ψ s : ℂ) • H (t - s)
        exact integral_congr_ae (Eventually.of_forall fun s => (Complex.coe_smul (ψ s) _).symm)
      rw [hsame, ← hinv, Real.fourierInv_eq]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [hh_F ξ, Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
      congr 2; push_cast; ring_nf
    simp_rw [hEq]
    have htarget : 𝓕⁻ (𝓕 H) t =
        ∫ ξ : ℝ, Complex.exp (((2 * π * ξ * t : ℝ) : ℂ) * I) • 𝓕 H ξ := by
      rw [Real.fourierInv_eq]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
      congr 2; push_cast; ring_nf
    rw [htarget]
    refine tendsto_integral_of_dominated_convergence (fun ξ => ‖𝓕 H ξ‖) ?_ hFH.norm ?_ ?_
    · intro n
      let ψC : ℝ → ℂ := fun s => ((φ n).normed volume s : ℂ)
      have hψC_int : Integrable ψC volume :=
        (Complex.continuous_ofReal.comp (φ n).continuous_normed).integrable_of_hasCompactSupport
          ((φ n).hasCompactSupport_normed.comp_left Complex.ofReal_zero)
      have hFψC_cont : Continuous (𝓕 ψC) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (show Continuous fun p : ℝ × ℝ => ((innerₗ ℝ) p.1) p.2 from continuous_inner) hψC_int
      exact ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul
        (hFψC_cont.aestronglyMeasurable.smul hFH.aestronglyMeasurable)
    · intro n
      refine Eventually.of_forall fun ξ => ?_
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_smul]
      have hFψ_bd : ‖𝓕 (fun s => ((φ n).normed volume s : ℂ)) ξ‖ ≤ 1 := by
        rw [Real.fourier_real_eq_integral_exp_smul]
        calc ‖∫ s : ℝ, Complex.exp (((-2 * π * s * ξ : ℝ) : ℂ) * I) • ((φ n).normed volume s : ℂ)‖
            ≤ ∫ s : ℝ, ‖Complex.exp (((-2 * π * s * ξ : ℝ) : ℂ) * I) • ((φ n).normed volume s : ℂ)‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ s : ℝ, (φ n).normed volume s := by
              refine integral_congr_ae (Eventually.of_forall fun s => ?_)
              dsimp only
              rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul,
                Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((φ n).nonneg_normed s)]
          _ = 1 := (φ n).integral_normed
      exact mul_le_of_le_one_left (norm_nonneg _) hFψ_bd
    · refine Eventually.of_forall fun ξ => ?_
      have hF1 : Tendsto (fun n : ℕ => 𝓕 (fun s => ((φ n).normed volume s : ℂ)) ξ) atTop (𝓝 1) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hcont0 : ContinuousAt (fun s : ℝ => Complex.exp (((-2 * π * s * ξ : ℝ) : ℂ) * I)) 0 :=
          (Complex.continuous_exp.comp (by fun_prop)).continuousAt
        rw [Metric.continuousAt_iff] at hcont0
        obtain ⟨δ, hδ, hδ_ball⟩ := hcont0 (ε / 2) (half_pos hε)
        obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
        refine ⟨N, fun n hn => ?_⟩
        rw [dist_eq_norm, Real.fourier_real_eq_integral_exp_smul]
        let ψ : ℝ → ℝ := (φ n).normed volume
        have hψ_int : Integrable ψ volume :=
          (φ n).continuous_normed.integrable_of_hasCompactSupport (φ n).hasCompactSupport_normed
        have hψC_int : Integrable (fun s => (ψ s : ℂ)) volume := hψ_int.ofReal
        have h1 : (1 : ℂ) = ∫ s : ℝ, (ψ s : ℂ) := by
          have hof : ∫ s : ℝ, (ψ s : ℂ) = ((∫ s : ℝ, ψ s : ℝ) : ℂ) := integral_ofReal
          rw [hof, (φ n).integral_normed, Complex.ofReal_one]
        have hint1 : Integrable (fun s : ℝ => Complex.exp (((-2 * π * s * ξ : ℝ) : ℂ) * I) • (ψ s : ℂ)) volume := by
          refine hψ_int.norm.mono'
            (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul
              hψC_int.aestronglyMeasurable)
            (Eventually.of_forall fun s => ?_)
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
        rw [h1, ← integral_sub hint1 hψC_int]
        have hpt : ∀ s : ℝ,
            ‖Complex.exp (((-2 * π * s * ξ : ℝ) : ℂ) * I) • (ψ s : ℂ) - (ψ s : ℂ)‖ ≤
              (ε / 2) * ψ s := by
          intro s
          by_cases hs : s ∈ Metric.ball (0 : ℝ) (φ n).rOut
          · have hdist_s : dist s 0 < δ := by
              rw [Metric.mem_ball] at hs
              have hrOut : (φ n).rOut < δ := by
                show 2 / ((n : ℝ) + 1) < δ
                have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
                have hpos : 0 < (n : ℝ) + 1 := by positivity
                rw [div_lt_iff₀ hpos]
                have h1' : 2 / δ < (n : ℝ) + 1 := by linarith
                rwa [div_lt_iff₀ hδ, mul_comm] at h1'
              exact hs.trans hrOut
            have hce := hδ_ball hdist_s
            simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, dist_eq_norm] at hce
            have hfac : Complex.exp (((-2 * π * s * ξ : ℝ) : ℂ) * I) • (ψ s : ℂ) - (ψ s : ℂ) =
                (Complex.exp (((-2 * π * s * ξ : ℝ) : ℂ) * I) - 1) * (ψ s : ℂ) := by
              rw [smul_eq_mul]; ring
            rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ((φ n).nonneg_normed s)]
            exact mul_le_mul_of_nonneg_right hce.le ((φ n).nonneg_normed s)
          · have hψ0 : ψ s = 0 := by
              have hnot : s ∉ Function.support ψ := by
                rw [(φ n).support_normed_eq]; exact hs
              exact Function.notMem_support.mp hnot
            simp [hψ0]
        calc ‖∫ s : ℝ, (Complex.exp (((-2 * π * s * ξ : ℝ) : ℂ) * I) • (ψ s : ℂ) - (ψ s : ℂ))‖
            ≤ ∫ s : ℝ, (ε / 2) * ψ s := norm_integral_le_of_norm_le (hψ_int.const_mul _)
                (Eventually.of_forall hpt)
          _ = (ε / 2) * ∫ s : ℝ, ψ s := integral_const_mul _ _
          _ = ε / 2 := by rw [(φ n).integral_normed, mul_one]
          _ < ε := half_lt_self hε
      simpa only [one_smul] using
        (tendsto_const_nhds (x := Complex.exp (((2 * π * ξ * t : ℝ) : ℂ) * I))).smul
          (hF1.smul (tendsto_const_nhds (x := 𝓕 H ξ)))
  filter_upwards [hae] with t ht
  exact tendsto_nhds_unique ht (hconv_lim t)

/-- **Existence of a canonical continuous-off-zero representative from `L¹` second derivative**:
if `K : ℝ → E` is integrable with `∫ |t|² ‖K t‖ < ∞` and angular Fourier transform `f`, and
`deriv (deriv f)` is integrable, then `invFourierCont f` exists (`∃ K̃, IsInvFourierCont f K̃`). -/
theorem exists_continuousOffZero_of_second_deriv_integrable {f : ℝ → E} {K : ℝ → E}
    (hK : Integrable K volume)
    (hK2 : Integrable (fun t : ℝ => |t| ^ 2 * ‖K t‖) volume)
    (hFT : ∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • K t = f ω)
    (hf2_int : Integrable (deriv (deriv f)) volume) :
    ∃ K0 : ℝ → E, IsInvFourierCont f K0 := by
  have hK1 : Integrable (fun t : ℝ => |t| * ‖K t‖) volume := by
    refine (hK.norm.add hK2).mono'
      ((continuous_abs.aestronglyMeasurable).mul hK.norm.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg t) (norm_nonneg _))]
    have h1 : |t| ≤ 1 + |t| ^ 2 := by nlinarith [sq_nonneg (|t| - 1), abs_nonneg t]
    calc |t| * ‖K t‖ ≤ (1 + |t| ^ 2) * ‖K t‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖K t‖ + |t| ^ 2 * ‖K t‖ := by ring
  -- Differentiate `f` twice under the integral sign
  let g₁ : ℝ → E := fun ω => ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • ((-((t : ℂ) * I)) • K t)
  let H : ℝ → E := fun t => -((t : ℂ) ^ 2) • K t
  have hH_int : Integrable H volume := by
    refine hK2.mono'
      (((Complex.continuous_ofReal.pow 2).neg.aestronglyMeasurable).smul hK.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    simp only [H, norm_smul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact le_rfl
  have hf_deriv : ∀ ω : ℝ, HasDerivAt f (g₁ ω) ω := by
    intro ω₀
    have heq : f = fun ω : ℝ => ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • K t :=
      funext fun ω => (hFT ω).symm
    rw [heq]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun (ω : ℝ) (t : ℝ) => Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • K t)
      (F' := fun (ω : ℝ) (t : ℝ) => Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • ((-((t : ℂ) * I)) • K t))
      (s := univ) univ_mem ?_ ?_ ?_ ?_ hK1 ?_).2
    · exact Eventually.of_forall fun ω =>
        ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul hK.aestronglyMeasurable
    · refine hK.norm.mono'
        (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul hK.aestronglyMeasurable)
        (Eventually.of_forall fun t => by rw [norm_smul, Complex.norm_exp]; simp)
    · exact ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul
        (((Complex.continuous_ofReal.mul continuous_const).neg.aestronglyMeasurable).smul
          hK.aestronglyMeasurable)
    · refine Eventually.of_forall fun t ω _ => ?_
      rw [norm_smul, Complex.norm_exp, norm_smul, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_I, mul_one]
      simp
    · refine Eventually.of_forall fun t ω _ => ?_
      have harg : HasDerivAt (fun x : ℝ => -((x : ℂ) * (t : ℂ) * I)) (-((t : ℂ) * I)) ω := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 ω := Complex.ofRealCLM.hasDerivAt
        have h2 := (h1.mul_const ((t : ℂ) * I)).neg
        convert h2 using 1
        · funext x; change -((x : ℂ) * (t : ℂ) * I) = -((x : ℂ) * ((t : ℂ) * I)); ring
        · ring
      have hexp := harg.cexp
      have hsm := hexp.smul_const (K t)
      refine hsm.congr_deriv ?_
      rw [smul_smul]
  have hg₁_deriv : ∀ ω : ℝ, HasDerivAt g₁ (∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • H t) ω := by
    intro ω₀
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun (ω : ℝ) (t : ℝ) => Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • ((-((t : ℂ) * I)) • K t))
      (F' := fun (ω : ℝ) (t : ℝ) => Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • H t)
      (s := univ) univ_mem ?_ ?_ ?_ ?_ hK2 ?_).2
    · exact Eventually.of_forall fun ω =>
        ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul
          (((Complex.continuous_ofReal.mul continuous_const).neg.aestronglyMeasurable).smul
            hK.aestronglyMeasurable)
    · refine hK1.mono'
        (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul
          (((Complex.continuous_ofReal.mul continuous_const).neg.aestronglyMeasurable).smul
            hK.aestronglyMeasurable))
        (Eventually.of_forall fun t => ?_)
      rw [norm_smul, Complex.norm_exp, norm_smul, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_I, mul_one]; simp
    · exact ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul
        hH_int.aestronglyMeasurable
    · refine Eventually.of_forall fun t ω _ => ?_
      simp only [H, norm_smul, Complex.norm_exp, norm_neg, norm_pow, Complex.norm_real,
        Real.norm_eq_abs]
      simp
    · refine Eventually.of_forall fun t ω _ => ?_
      have harg : HasDerivAt (fun x : ℝ => -((x : ℂ) * (t : ℂ) * I)) (-((t : ℂ) * I)) ω := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 ω := Complex.ofRealCLM.hasDerivAt
        have h2 := (h1.mul_const ((t : ℂ) * I)).neg
        convert h2 using 1
        · funext x; change -((x : ℂ) * (t : ℂ) * I) = -((x : ℂ) * ((t : ℂ) * I)); ring
        · ring
      have hsm := harg.cexp.smul_const ((-((t : ℂ) * I)) • K t)
      refine hsm.congr_deriv ?_
      simp only [H]
      rw [smul_smul, smul_smul]
      congr 1
      ring_nf; rw [Complex.I_sq]; ring
  have hderiv_f : deriv f = g₁ := funext fun ω => (hf_deriv ω).deriv
  have hderiv2_f : ∀ ω : ℝ, deriv (deriv f) ω = ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • H t := by
    intro ω; rw [hderiv_f]; exact (hg₁_deriv ω).deriv
  -- Hence `𝓕 H ξ = deriv (deriv f) (2 * π * ξ)` is integrable
  have hFH_eq : 𝓕 H = fun ξ : ℝ => deriv (deriv f) (2 * π * ξ) := by
    funext ξ
    rw [KernelIdent.fourier_eq_angular_transform, hderiv2_f (2 * π * ξ)]
  have hFH_int : Integrable (𝓕 H) volume := by
    rw [hFH_eq]
    have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
    exact hf2_int.comp_mul_left' h2pi
  have haeH : H =ᵐ[volume] 𝓕⁻ (𝓕 H) := ae_eq_fourierInv_fourier hH_int hFH_int
  have hcont_g : Continuous (𝓕⁻ (𝓕 H)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (show Continuous fun p : ℝ × ℝ => ((-innerₗ ℝ) p.1) p.2 from continuous_inner.neg) hFH_int
  let K0 : ℝ → E := fun t => if t = 0 then 0 else (-((t : ℂ) ^ 2))⁻¹ • 𝓕⁻ (𝓕 H) t
  have haeK : K0 =ᵐ[volume] K := by
    have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [haeH, hne0] with t ht hne
    simp only [K0, hne, ↓reduceIte]
    rw [← ht]
    simp only [H, smul_smul]
    have ht2 : -((t : ℂ) ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hne))
    rw [inv_mul_cancel₀ ht2, one_smul]
  refine ⟨K0, hK.congr haeK.symm, ?_, by simp [K0], fun ω => ?_⟩
  · have hcont_inv : ContinuousOn (fun t : ℝ => (-((t : ℂ) ^ 2))⁻¹ • 𝓕⁻ (𝓕 H) t) ({0}ᶜ : Set ℝ) := by
      refine ContinuousOn.smul ?_ hcont_g.continuousOn
      refine ContinuousOn.inv₀ ((Complex.continuous_ofReal.pow 2).neg).continuousOn fun t ht => ?_
      exact neg_ne_zero.mpr (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht))
    refine hcont_inv.congr fun t ht => ?_
    simp only [K0, show t ≠ 0 from ht, ↓reduceIte]
  · rw [← hFT ω]
    refine integral_congr_ae ?_
    filter_upwards [haeK] with t ht
    rw [ht]

/-- Helper: `t ↦ if 0 < t then e^{-a t} • v else 0` is canonical (`IsInvFourierCont`) for
`ω ↦ (ω * I + a)⁻¹ • v` when `a > 0`. -/
lemma isInvFourierCont_causalExp {a : ℝ} (ha : 0 < a) (v : E) :
    IsInvFourierCont (fun ω : ℝ => ((ω : ℂ) * I + (a : ℂ))⁻¹ • v)
      (fun t : ℝ => if 0 < t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • v else 0) := by
  have hint_sc : Integrable (fun t : ℝ => if 0 < t then Real.exp (-(a * t)) else 0) volume := by
    have h1 := integrableOn_exp_mul_Ioi (show -a < 0 by linarith) 0
    have heq : (fun t : ℝ => if 0 < t then Real.exp (-(a * t)) else 0) =
        (Ioi (0 : ℝ)).indicator (fun t : ℝ => Real.exp ((-a) * t)) := by
      funext t; by_cases ht : 0 < t <;> simp [ht]
    rw [heq]
    exact (integrable_indicator_iff measurableSet_Ioi).mpr h1
  refine ⟨?_, ?_, by simp, fun ω => ?_⟩
  · refine (hint_sc.norm.mul_const ‖v‖).mono' ?_ (Eventually.of_forall fun t => ?_)
    · have hind : (fun t : ℝ => if 0 < t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • v else 0) =
          (Ioi (0 : ℝ)).indicator (fun t : ℝ => ((Real.exp (-(a * t)) : ℝ) : ℂ) • v) := by
        funext t; by_cases ht : 0 < t <;> simp [ht]
      rw [hind]
      exact (((Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable).smul
        aestronglyMeasurable_const).indicator measurableSet_Ioi
    · by_cases ht : 0 < t
      · simp only [ht, ↓reduceIte, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]; exact le_rfl
      · simp [ht]
  · intro t ht
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · have hev : (fun s : ℝ => if 0 < s then ((Real.exp (-(a * s)) : ℝ) : ℂ) • v else 0) =ᶠ[𝓝 t]
          fun _ => (0 : E) := by
        filter_upwards [(isOpen_Iio (a := (0 : ℝ))).mem_nhds hneg] with s hs
        have hs' : ¬ (0 < s) := not_lt.mpr (le_of_lt (show s < 0 from hs))
        simp [hs']
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · have hev : (fun s : ℝ => if 0 < s then ((Real.exp (-(a * s)) : ℝ) : ℂ) • v else 0) =ᶠ[𝓝 t]
          fun s : ℝ => ((Real.exp (-(a * s)) : ℝ) : ℂ) • v := by
        filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hpos] with s hs
        have hs' : 0 < s := hs
        simp [hs']
      exact ((Complex.continuous_ofReal.comp (by fun_prop)).smul continuous_const).continuousAt.congr
        hev.symm |>.continuousWithinAt
  · have hstep : (fun t : ℝ => Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) •
        (if 0 < t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • v else 0)) =
        (Ioi (0 : ℝ)).indicator (fun t : ℝ =>
          Complex.exp ((-((a : ℂ) + (ω : ℂ) * I)) * (t : ℂ)) • v) := by
      funext t
      by_cases ht : 0 < t
      · simp only [ht, ↓reduceIte, Set.indicator_of_mem (mem_Ioi.mpr ht), smul_smul]
        congr 1
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      · simp [ht]
    rw [hstep, integral_indicator measurableSet_Ioi, integral_smul_const]
    have hre : (-((a : ℂ) + (ω : ℂ) * I)).re < 0 := by simp; linarith
    have hint_c := integral_exp_mul_complex_Ioi hre 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, one_div] at hint_c
    rw [hint_c]
    congr 1
    have hne : (ω : ℂ) * I + (a : ℂ) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this; linarith
    have hneg : -(-((a : ℂ) + (ω : ℂ) * I))⁻¹ = ((ω : ℂ) * I + (a : ℂ))⁻¹ := by
      rw [inv_neg, neg_neg, add_comm]
    exact hneg

omit [CompleteSpace E] in
/-- Continuity of the causal exponential convolution `t ↦ ∫_{u > 0} ϖ e^{-ϖ u} K(t - u) du`
for any integrable `K : ℝ → E`. -/
lemma continuous_causalExpConv_raw {ϖ : ℝ} (hϖ : 0 < ϖ) {K : ℝ → E} (hK : Integrable K volume) :
    Continuous (fun t : ℝ => ∫ u in Ioi (0 : ℝ), ((ϖ * Real.exp (-(ϖ * u)) : ℝ) : ℂ) • K (t - u)) := by
  -- Change variable `s = t - u` (`u = t - s`, `s < t`):
  -- `∫_{u > 0} ϖ e^{-ϖ u} K(t - u) du = e^{-ϖ t} ∫_{s < t} ϖ e^{ϖ s} K(s) ds`?
  -- Wait: `e^{ϖ s} K(s)` need not be globally integrable on `(-∞, t)` unless we keep `e^{-ϖ (t - s)}`!
  -- Instead use dominated convergence directly in `u` via `L¹` continuity of translation, OR
  -- split at `t₀`: for `t` near `t₀` (`|t - t₀| ≤ 1`), rewrite as
  -- `∫_{s < t} ϖ e^{-ϖ(t - s)} K(s) ds = e^{-ϖ(t - t₀)} ∫_{s < t} ϖ e^{-ϖ(t₀ - s)} K(s) ds`,
  -- and on `(-∞, t₀ + 1]`, `e^{-ϖ(t₀ - s)} ≤ e^{ϖ}` so `s ↦ 1_{s < t₀ + 1} e^{-ϖ(t₀ - s)} K(s)` IS integrable!
  rw [continuous_iff_continuousAt]
  intro t₀
  let G : ℝ → E := fun s => ((ϖ * Real.exp (-(ϖ * (t₀ - s))) : ℝ) : ℂ) • K s
  have hG_int : IntegrableOn G (Iic (t₀ + 1)) volume := by
    refine (hK.norm.const_mul (ϖ * Real.exp ϖ)).integrableOn.mono' ?_ ?_
    · exact (((Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable).smul
        hK.aestronglyMeasurable).restrict
    · rw [ae_restrict_iff' measurableSet_Iic]
      refine Eventually.of_forall fun s hs => ?_
      simp only [G, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos hϖ (Real.exp_pos _))]
      have harg : -(ϖ * (t₀ - s)) ≤ ϖ := by
        have : s ≤ t₀ + 1 := hs
        nlinarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hϖ.le) (norm_nonneg _)
  have hrep : ∀ t : ℝ, t < t₀ + 1 →
      (∫ u in Ioi (0 : ℝ), ((ϖ * Real.exp (-(ϖ * u)) : ℝ) : ℂ) • K (t - u)) =
        ((Real.exp (-(ϖ * (t - t₀))) : ℝ) : ℂ) • ∫ s in Iio t, G s := by
    intro t _
    have hcov : ∫ u in Ioi (0 : ℝ), ((ϖ * Real.exp (-(ϖ * u)) : ℝ) : ℂ) • K (t - u) =
        ∫ s in Iio t, ((ϖ * Real.exp (-(ϖ * (t - s))) : ℝ) : ℂ) • K s := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio]
      have hsub := MeasureTheory.integral_sub_left_eq_self
        (fun s => (Iio t).indicator (fun r => ((ϖ * Real.exp (-(ϖ * (t - r))) : ℝ) : ℂ) • K r) s)
        volume t
      rw [← hsub]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      by_cases hu : 0 < u
      · have htu : t - u ∈ Iio t := by show t - u < t; linarith
        simp [Set.indicator_of_mem (mem_Ioi.mpr hu), Set.indicator_of_mem htu, sub_sub_cancel]
      · have htu : t - u ∉ Iio t := by show ¬ (t - u < t); linarith
        simp [Set.indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu), Set.indicator_of_notMem htu]
    rw [hcov, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Iio fun s _ => ?_
    simp only [G, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul]
    congr 1
    have hexp : Real.exp (-(ϖ * (t - t₀))) * (ϖ * Real.exp (-(ϖ * (t₀ - s)))) =
        ϖ * Real.exp (-(ϖ * (t - s))) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring
    exact hexp.symm
  have hcont_int : ContinuousAt (fun t : ℝ => ∫ s in Iio t, G s) t₀ := by
    have hIio : IntegrableOn G (Iio t₀) volume :=
      hG_int.mono_set (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr (by linarith)))
    have hInt_Icc : ∀ a b : ℝ, a ≤ t₀ + 1 → b ≤ t₀ + 1 → IntervalIntegrable G volume a b := by
      intro a b ha hb
      rw [intervalIntegrable_iff]
      refine hG_int.mono_set ?_
      intro x hx
      exact hx.2.trans (sup_le ha hb)
    have hsplit : (fun t : ℝ => ∫ s in Iio t, G s) =ᶠ[𝓝 t₀]
        fun t : ℝ => (∫ s in Iio t₀, G s) + ∫ s in t₀..t, G s := by
      filter_upwards [(isOpen_Iio (a := t₀ + 1)).mem_nhds (show t₀ < t₀ + 1 by linarith)] with t ht
      have ht' : t < t₀ + 1 := ht
      rcases le_or_gt t₀ t with hle | hlt
      · have hdisj : Disjoint (Iio t₀) (Ico t₀ t) :=
          Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx2.1 hx1
        have hunion : Iio t₀ ∪ Ico t₀ t = Iio t := Iio_union_Ico_eq_Iio hle
        have hIco : IntegrableOn G (Ico t₀ t) volume :=
          hG_int.mono_set (fun x hx => hx.2.le.trans ht'.le)
        rw [← hunion, setIntegral_union hdisj measurableSet_Ico hIio hIco,
          intervalIntegral.integral_of_le hle, integral_Ico_eq_integral_Ioo,
          integral_Ioc_eq_integral_Ioo]
      · have hdisj : Disjoint (Iio t) (Ico t t₀) :=
          Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx2.1 hx1
        have hunion : Iio t ∪ Ico t t₀ = Iio t₀ := Iio_union_Ico_eq_Iio hlt.le
        have hIio_t : IntegrableOn G (Iio t) volume :=
          hG_int.mono_set (fun x (hx : x < t) => hx.le.trans ht'.le)
        have hIco : IntegrableOn G (Ico t t₀) volume :=
          hG_int.mono_set (fun x hx => hx.2.le.trans (by linarith))
        have hu := setIntegral_union hdisj measurableSet_Ico hIio_t hIco
        rw [hunion] at hu
        rw [hu, intervalIntegral.integral_symm, intervalIntegral.integral_of_le hlt.le,
          integral_Ico_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        abel
    have hcont_ii : ContinuousAt (fun t : ℝ => (∫ s in Iio t₀, G s) + ∫ s in t₀..t, G s) t₀ := by
      refine continuousAt_const.add ?_
      have h1 : IntervalIntegrable G volume (t₀ - 1) (t₀ + 1) :=
        hInt_Icc (t₀ - 1) (t₀ + 1) (by linarith) le_rfl
      have h2 := intervalIntegral.continuousOn_primitive_interval' h1
        (show t₀ ∈ Set.uIcc (t₀ - 1) (t₀ + 1) from Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
      rw [Set.uIcc_of_le (by linarith : t₀ - 1 ≤ t₀ + 1)] at h2
      exact h2.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    exact hcont_ii.congr hsplit.symm
  have hprod : ContinuousAt
      (fun t : ℝ => ((Real.exp (-(ϖ * (t - t₀))) : ℝ) : ℂ) • ∫ s in Iio t, G s) t₀ :=
    (Complex.continuous_ofReal.comp (by fun_prop)).continuousAt.smul hcont_int
  refine hprod.congr ?_
  filter_upwards [(isOpen_Iio (a := t₀ + 1)).mem_nhds (show t₀ < t₀ + 1 by linarith)] with t ht
  exact (hrep t ht).symm

end CanonicalFourier

/-! ### Section 2: Named Spaces, Profile, Coupled Operator, Resolvent, and Artificial Operator -/

section SpacesAndOperators

/-- Matching zero `y = mZero K K' β ν`. -/
noncomputable def famY (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) : V5 :=
  mZero K K' β ν

/-- Profile parameter `a(β) = (mZero K K' β ν).2.2.2.1`. -/
noncomputable def famA (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) : ℝ :=
  (mZero K K' β ν).2.2.2.1

/-- Explicit profile scale `P_b(β) = Pstar (a(β))`. -/
noncomputable def famP (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) : ℝ :=
  Pstar (famA K K' ν β)

/-- Fuel constant `μ(β) = mMu K ν a y.2.2.1`. -/
noncomputable def famMu (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) : ℝ :=
  mMu K ν (famA K K' ν β) (mZero K K' β ν).2.2.1

/-- Scalar Gaussian space `X_β = L²(ouMeasure a)`. -/
noncomputable abbrev XSpace (a : ℝ) := Lp ℂ 2 (ouMeasure a)

/-- Coupled Gaussian pair space `𝒳 = X_β² = L²(ouMeasure a) × L²(ouMeasure a)`. -/
noncomputable abbrev X2Space (a : ℝ) := Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)

/-- Completed prepared source Banach space `𝒢_β = BurnRows.GPrep a P H J Kg`. -/
noncomputable abbrev GSpace (a P H J Kg : ℝ) := BurnRows.GPrep a P H J Kg

/-- Field observation Banach space `Y₀ = BurnRows.Y0Space a P M`. -/
noncomputable abbrev Y0Space (a P M : ℝ) := BurnRows.Y0Space a P M

/-- Full filtered observation Banach space `𝒴 = Y₀ × ℂ² = BurnRows.Y0C2Space a P M`. -/
noncomputable abbrev YSpace (a P M : ℝ) := BurnRows.Y0C2Space a P M

/-- Density of `ouDomain ha` in `XSpace a`. -/
lemma dense_ouDomain {a : ℝ} (ha : 0 < a) :
    Dense (ouDomain ha : Set (XSpace a)) := by
  have htop : (ouDomain ha).topologicalClosure = ⊤ := by
    rw [eq_top_iff, ← (hermiteBasis ha).dense_span]
    refine Submodule.topologicalClosure_mono ?_
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact hermiteBasis_mem_ouDomain ha n
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr htop

/-- Density of `(ouDomain ha).prod (ouDomain ha)` in `X2Space a`. -/
lemma dense_ouDomain_prod {a : ℝ} (ha : 0 < a) :
    Dense (((ouDomain ha).prod (ouDomain ha) : Submodule ℂ (X2Space a)) : Set (X2Space a)) :=
  (dense_ouDomain ha).prod (dense_ouDomain ha)

/-- Two bounded operators on `X2Space a` agreeing on `(ouDomain ha).prod (ouDomain ha)` are equal. -/
lemma clm_ext_ouDomain_prod {a : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (ha : 0 < a) {T₁ T₂ : X2Space a →L[ℂ] F}
    (h : ∀ u : (ouDomain ha).prod (ouDomain ha), T₁ (u : X2Space a) = T₂ (u : X2Space a)) :
    T₁ = T₂ := by
  refine ContinuousLinearMap.ext fun x => ?_
  have hcl : IsClosed {y : X2Space a | T₁ y = T₂ y} := isClosed_eq T₁.continuous T₂.continuous
  have hsub : (((ouDomain ha).prod (ouDomain ha) : Submodule ℂ (X2Space a)) : Set (X2Space a)) ⊆
      {y : X2Space a | T₁ y = T₂ y} := fun u hu => h ⟨u, hu⟩
  have hmem : x ∈ closure (((ouDomain ha).prod (ouDomain ha) : Submodule ℂ (X2Space a)) : Set (X2Space a)) := by
    rw [(dense_ouDomain_prod ha).closure_eq]; exact Set.mem_univ x
  exact hcl.closure_subset_iff.mpr hsub hmem

/-- Trivial fallback `CoupledProfile` for out-of-range parameters. -/
private def zeroCoupledProfile : CoupledProfile where
  E := fun _ => 0
  F := fun _ => 0
  μ := 0
  hE := measurable_const
  hF := measurable_const
  KE := 0
  KF := 0
  hE0 := fun _ => le_rfl
  hEb := fun _ => le_rfl
  hF0 := fun _ => le_rfl
  hFb := fun _ => le_rfl

/-- Canonical `CoupledProfile` for `(K, K', ν, β)`. -/
noncomputable def prof (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) : CoupledProfile := by
  classical
  let y := mZero K K' β ν
  let a := y.2.2.2.1
  exact if h : ∃ Pr : CoupledProfile,
      Pr.E = profE K K' β ν y ∧
      Pr.μ = mMu K ν a y.2.2.1 ∧
      ∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)
    then h.choose
    else zeroCoupledProfile

lemma prof_spec {K K' : ℝ → ℝ → ℝ} {ν β : ℝ}
    (h : ∃ Pr : CoupledProfile,
      Pr.E = profE K K' β ν (mZero K K' β ν) ∧
      Pr.μ = mMu K ν (famA K K' ν β) (mZero K K' β ν).2.2.1 ∧
      ∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
        asmF K K' β ν (mZero K K' β ν) (max x 0)) :
    (prof K K' ν β).E = profE K K' β ν (mZero K K' β ν) ∧
    (prof K K' ν β).μ = mMu K ν (famA K K' ν β) (mZero K K' β ν).2.2.1 ∧
    ∀ x, (prof K K' ν β).F x = profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0) := by
  classical
  dsimp only [prof, famA] at h ⊢
  rw [dite_eq_left h]
  exact h.choose_spec

/-- Any `Pr` with the same `E` has the identical `SE.op`. -/
lemma prof_SE_eq {a : ℝ} {P₁ P₂ : CoupledProfile} (hE : P₁.E = P₂.E) :
    (P₁.SE.op : XSpace a →L[ℂ] XSpace a) = (P₂.SE.op : XSpace a →L[ℂ] XSpace a) := by
  ext1 u; apply Lp.ext
  filter_upwards [Mult.op_ae P₁.SE u, Mult.op_ae P₂.SE u] with x h1 h2
  rw [h1, h2]; simp only [CoupledProfile.SE, hE]

/-- Any `Pr` with the same `E` has the identical `burnSource`. -/
lemma prof_burnSource_eq {a ν : ℝ} {P₁ P₂ : CoupledProfile} (hE : P₁.E = P₂.E) :
    R10.burnSource (a := a) ν P₁ = R10.burnSource (a := a) ν P₂ := by
  unfold R10.burnSource
  rw [prof_SE_eq hE]

/-- The coupled linear operator `𝓛_β` on `(ouDomain ha).prod (ouDomain ha)`. -/
noncomputable def lin (K K' : ℝ → ℝ → ℝ) (ν β : ℝ)
    (ha : 0 < famA K K' ν β) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) :
    (ouDomain ha).prod (ouDomain ha) →ₗ[ℂ] X2Space (famA K K' ν β) :=
  let Pr := prof K K' ν β
  let hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)

/-- The canonical coupled resolvent `R_β(z) = (z - 𝓛_β)⁻¹` on `nonEig 𝓛_β` (and `0` outside),
uniquely determined at every `z : ℂ`. -/
noncomputable def res (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) (z : ℂ) :
    X2Space (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β) := by
  classical
  exact if h : 0 < famA K K' ν β ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 then
    let Pr := prof K K' ν β
    let hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) h.2.1
    let 𝓛 := coupledLin h.1 h.2.1 h.2.2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
    if z ∈ nonEig 𝓛 then
      (coupled_resolvent h.1 h.2.1 h.2.2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)).choose z
    else 0
  else 0

/-- Characterization of `Actual.res`: it is a holomorphic compact resolvent of `Actual.lin` on
`nonEig (Actual.lin ...)`, and vanishes outside `nonEig`. -/
theorem res_spec (K K' : ℝ → ℝ → ℝ) (ν β : ℝ)
    (ha : 0 < famA K K' ν β) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) :
    let 𝓛 := lin K K' ν β ha hν1 hν2
    IsResolventOn 𝓛 (nonEig 𝓛) (res K K' ν β) ∧
    DifferentiableOn ℂ (res K K' ν β) (nonEig 𝓛) ∧
    IsOpen (nonEig 𝓛) ∧
    (∀ z, IsCompactOperator (res K K' ν β z)) ∧
    (∀ z, z ∉ nonEig 𝓛 → res K K' ν β z = 0) := by
  classical
  set Pr := prof K K' ν β
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  set 𝓛 := lin K K' ν β ha hν1 hν2
  have hcond : 0 < famA K K' ν β ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 := ⟨ha, hν1, hν2⟩
  obtain ⟨HR, hRd, hOpen, hCpt⟩ :=
    (coupled_resolvent ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)).choose_spec
  set Rraw := (coupled_resolvent ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)).choose
  have hres_on : ∀ z ∈ nonEig 𝓛, res K K' ν β z = Rraw z := fun z hz => by
    have hz' : z ∈ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := hz
    simp only [res, dite_eq_left hcond]
    exact ite_eq_left hz'
  have hres_off : ∀ z, z ∉ nonEig 𝓛 → res K K' ν β z = 0 := fun z hz => by
    have hz' : z ∉ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := hz
    simp only [res, dite_eq_left hcond]
    exact ite_eq_right hz'
  refine ⟨⟨fun z hz g => ?_, fun z hz g => ?_, fun z hz u => ?_⟩, ?_, hOpen, fun z => ?_, hres_off⟩
  · rw [hres_on z hz]; exact HR.mem z hz g
  · simp_rw [hres_on z hz]; exact HR.right z hz g
  · rw [hres_on z hz]; exact HR.left z hz u
  · exact hRd.congr hres_on
  · by_cases hz : z ∈ nonEig 𝓛
    · rw [hres_on z hz]; exact hCpt z
    · rw [hres_off z hz]
      simpa using isCompactOperator_zero

/-- **Resolvent congruence**: for ANY `Pr` matching `profE`, `mMu`, `E * f` and ANY resolvent `R`
of its coupled operator, `nonEig` agrees with `Actual.lin` and `R z = Actual.res ... z` at every
`z ∈ nonEig`. -/
lemma res_eq_of_isResolventOn {K K' : ℝ → ℝ → ℝ} {ν β : ℝ}
    (ha : 0 < famA K K' ν β) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {Pr : CoupledProfile}
    (hPE : Pr.E = profE K K' β ν (mZero K K' β ν))
    (hPμ : Pr.μ = mMu K ν (famA K K' ν β) (mZero K K' β ν).2.2.1)
    (hPF : ∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0))
    {R : ℂ → X2Space (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β)}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm
        (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
        (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm
        (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
        (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))) R) :
    have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
    let 𝓛_Pr := coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
    let 𝓛 := lin K K' ν β ha hν1 hν2
    (𝓛_Pr = 𝓛) ∧
    (nonEig 𝓛_Pr = nonEig 𝓛) ∧
    (∀ z ∈ nonEig 𝓛, R z = res K K' ν β z) := by
  intro hν0 𝓛_Pr 𝓛
  have ⟨hE0, hμ0, hF0⟩ := prof_spec ⟨Pr, hPE, hPμ, hPF⟩
  have hLin : 𝓛_Pr = 𝓛 := by
    ext1 w
    exact coupledOp_profile_congr ha hν1 hν2 hν0 (hPE.trans hE0.symm)
      (funext fun x => (hPF x).trans (hF0 x).symm) (hPμ.trans hμ0.symm) w
  have HR0 := (res_spec K K' ν β ha hν1 hν2).1
  refine ⟨hLin, by rw [hLin], fun z hz => ?_⟩
  change IsResolventOn 𝓛_Pr (nonEig 𝓛_Pr) R at HR
  rw [hLin] at HR
  exact HR.eq_of_isResolventOn HR0 hz

/-- The central Riesz projection `Π_β = Π_s + Π_amp = rieszP (Actual.res β) 0 (a / 32)`. -/
noncomputable def PiCen (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) :
    X2Space (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β) :=
  rieszP (res K K' ν β) 0 (famA K K' ν β / 32)

/-- The complementary projection `Q_β = I - Π_β`. -/
noncomputable def QCen (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) :
    X2Space (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β) :=
  (1 : X2Space (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β)) - PiCen K K' ν β

/-- The reduced resolvent `R_Q(z) = SpecChain.reducedRes (Actual.res β) (a / 32) z`. -/
noncomputable def RQ (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) (z : ℂ) :
    X2Space (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β) :=
  SpecChain.reducedRes (res K K' ν β) (famA K K' ν β / 32) z

/-- The full artificial resolvent `R_𝒜(z) = R_Q(z) + (z + a)⁻¹ Π_β`. -/
noncomputable def Rart (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) (z : ℂ) :
    X2Space (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β) :=
  RQ K K' ν β z + (z + (famA K K' ν β : ℂ))⁻¹ • PiCen K K' ν β

/-- The artificial operator `𝒜 = 𝓛 Q - a Π` on `(ouDomain ha).prod (ouDomain ha)` (defined when
`Π` maps `X²` into `D(𝓛)`, and `0` otherwise; see `Aart_apply` when `sphere 0 (a/32) ⊆ nonEig 𝓛`). -/
noncomputable def Aart (K K' : ℝ → ℝ → ℝ) (ν β : ℝ)
    (ha : 0 < famA K K' ν β) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) :
    (ouDomain ha).prod (ouDomain ha) →ₗ[ℂ] X2Space (famA K K' ν β) := by
  classical
  let 𝓛 := lin K K' ν β ha hν1 hν2
  let Pcen := PiCen K K' ν β
  let Q := QCen K K' ν β
  let a := famA K K' ν β
  exact if h : ∀ g : X2Space a, Pcen g ∈ (ouDomain ha).prod (ouDomain ha) then
    { toFun := fun u =>
        𝓛 ⟨Q (u : X2Space a), by
          change (u : X2Space a) - Pcen (u : X2Space a) ∈ (ouDomain ha).prod (ouDomain ha)
          exact ((ouDomain ha).prod (ouDomain ha)).sub_mem u.2 (h u)⟩ - (a : ℂ) • Pcen (u : X2Space a)
      map_add' := fun u v => by
        have hQ : (⟨Q ((u + v : (ouDomain ha).prod (ouDomain ha)) : X2Space a),
            ((ouDomain ha).prod (ouDomain ha)).sub_mem (u + v).2 (h _)⟩ :
            (ouDomain ha).prod (ouDomain ha)) =
          ⟨Q u, ((ouDomain ha).prod (ouDomain ha)).sub_mem u.2 (h u)⟩ +
          ⟨Q v, ((ouDomain ha).prod (ouDomain ha)).sub_mem v.2 (h v)⟩ := by
          apply Subtype.ext; exact map_add Q _ _
        rw [hQ, map_add, Submodule.coe_add, map_add, smul_add]; abel
      map_smul' := fun c u => by
        have hQ : (⟨Q ((c • u : (ouDomain ha).prod (ouDomain ha)) : X2Space a),
            ((ouDomain ha).prod (ouDomain ha)).sub_mem (c • u).2 (h _)⟩ :
            (ouDomain ha).prod (ouDomain ha)) =
          c • ⟨Q u, ((ouDomain ha).prod (ouDomain ha)).sub_mem u.2 (h u)⟩ := by
          apply Subtype.ext; exact map_smul Q c _
        rw [hQ, map_smul, Submodule.coe_smul, map_smul, RingHom.id_apply, smul_sub, smul_comm c] }
  else 0

/-- Abstract algebraic core of `Aart_spec` (fast, zero unfolding of `X2Space`). -/
private theorem Aart_spec_alg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Submodule ℂ E} {U : Set ℂ} {𝓛 𝒜 : D →ₗ[ℂ] E} {R RQ_op Rart_op : ℂ → E →L[ℂ] E}
    {Pcen Q : E →L[ℂ] E} {a : ℝ}
    (HR : IsResolventOn 𝓛 U R)
    (hP_idem : Pcen * Pcen = Pcen)
    (hP_comm : ∀ z ∈ U, Pcen * R z = R z * Pcen)
    (hP_mem : ∀ g, Pcen g ∈ D)
    (hP_L : ∀ u : D, ∃ h : Pcen u ∈ D, 𝓛 ⟨Pcen u, h⟩ = Pcen (𝓛 u))
    (hQ_def : Q = 1 - Pcen)
    (hA_eq : ∀ (u : D) (hQ : Q u ∈ D), 𝒜 u = 𝓛 ⟨Q u, hQ⟩ - (a : ℂ) • Pcen u)
    (hRQ_eq : ∀ z ∈ U, RQ_op z = R z * Q)
    (hRart_def : ∀ z, Rart_op z = RQ_op z + (z + (a : ℂ))⁻¹ • Pcen) :
    (∀ u : D, Pcen u = u → 𝒜 u = -((a : ℂ) • (u : E))) ∧
    (∀ z ∈ U, z ≠ -(a : ℂ) →
      (∀ g, Rart_op z g ∈ D) ∧
      (∀ g, ∃ hmem : Rart_op z g ∈ D,
        z • Rart_op z g - 𝒜 ⟨Rart_op z g, hmem⟩ = g) ∧
      (∀ u : D, Rart_op z (z • (u : E) - 𝒜 u) = (u : E))) := by
  have hPQ : Pcen * Q = 0 := by rw [hQ_def, mul_sub, mul_one, hP_idem, sub_self]
  have hQP : Q * Pcen = 0 := by rw [hQ_def, sub_mul, one_mul, hP_idem, sub_self]
  have hQ_idem : Q * Q = Q := by
    rw [hQ_def, mul_sub, mul_one, sub_mul, one_mul, hP_idem]; abel
  have hQ_apply : ∀ v : E, Q v = v - Pcen v := fun v => by
    rw [hQ_def]; rfl
  refine ⟨?_, ?_⟩
  · intro u hu
    have hQu0 : Q u = 0 := by rw [hQ_apply, hu, sub_self]
    have hQmem : Q u ∈ D := by rw [hQu0]; exact D.zero_mem
    rw [hA_eq u hQmem]
    have hsub0 : (⟨Q u, hQmem⟩ : D) = 0 := Subtype.ext hQu0
    rw [hsub0, map_zero, zero_sub, hu]
  · intro z hz hza
    have hza_ne : z + (a : ℂ) ≠ 0 := fun h => hza (eq_neg_of_add_eq_zero_left h)
    have hQ_comm : R z * Q = Q * R z := by
      rw [hQ_def, mul_sub, sub_mul, mul_one, one_mul, hP_comm z hz]
    have hRart_apply : ∀ v : E, Rart_op z v = R z (Q v) + (z + (a : ℂ))⁻¹ • Pcen v := fun v => by
      rw [hRart_def z, hRQ_eq z hz]; rfl
    have hRart_mem : ∀ g : E, Rart_op z g ∈ D := fun g => by
      rw [hRart_apply g]
      exact D.add_mem (HR.mem z hz (Q g)) (D.smul_mem _ (hP_mem g))
    refine ⟨hRart_mem, fun g => ⟨hRart_mem g, ?_⟩, fun u => ?_⟩
    · have h1 : Pcen (Rart_op z g) = (z + (a : ℂ))⁻¹ • Pcen g := by
        rw [hRart_apply g, map_add, map_smul]
        have hPRQ : Pcen (R z (Q g)) = 0 := by
          have : Pcen * (R z * Q) = 0 := by
            rw [← mul_assoc, hP_comm z hz, mul_assoc, hPQ, mul_zero]
          exact congrArg (fun T => T g) this
        have hPP : Pcen (Pcen g) = Pcen g := congrArg (fun T => T g) hP_idem
        rw [hPRQ, zero_add, hPP]
      have h2 : Q (Rart_op z g) = R z (Q g) := by
        rw [hRart_apply g, map_add, map_smul]
        have hQRQ : Q (R z (Q g)) = R z (Q g) := by
          have : Q * (R z * Q) = R z * Q := by
            rw [← mul_assoc, ← hQ_comm, mul_assoc, hQ_idem]
          exact congrArg (fun T => T g) this
        have hQP0 : Q (Pcen g) = 0 := congrArg (fun T => T g) hQP
        rw [hQRQ, hQP0, smul_zero, add_zero]
      have hQmem : Q (Rart_op z g) ∈ D := by rw [h2]; exact HR.mem z hz (Q g)
      rw [hA_eq ⟨Rart_op z g, hRart_mem g⟩ hQmem]
      have hsub_eq : (⟨Q (Rart_op z g), hQmem⟩ : D) = ⟨R z (Q g), HR.mem z hz (Q g)⟩ :=
        Subtype.ext h2
      rw [hsub_eq, h1, hRart_apply g, smul_add, smul_smul, smul_smul]
      have hright : z • R z (Q g) - 𝓛 ⟨R z (Q g), HR.mem z hz (Q g)⟩ = Q g := HR.right z hz (Q g)
      have hcoeff : z * (z + (a : ℂ))⁻¹ + (a : ℂ) * (z + (a : ℂ))⁻¹ = 1 := by
        rw [← add_mul, mul_inv_cancel₀ hza_ne]
      have hPQ_id : Q g + Pcen g = g := by rw [hQ_apply]; abel
      calc z • R z (Q g) + (z * (z + (a : ℂ))⁻¹) • Pcen g -
            (𝓛 ⟨R z (Q g), HR.mem z hz (Q g)⟩ - ((a : ℂ) * (z + (a : ℂ))⁻¹) • Pcen g)
          = (z • R z (Q g) - 𝓛 ⟨R z (Q g), HR.mem z hz (Q g)⟩) +
              (z * (z + (a : ℂ))⁻¹ + (a : ℂ) * (z + (a : ℂ))⁻¹) • Pcen g := by
            rw [add_smul]; abel
        _ = Q g + (1 : ℂ) • Pcen g := by rw [hright, hcoeff]
        _ = g := by rw [one_smul, hPQ_id]
    · have hQu_mem : Q u ∈ D := by rw [hQ_apply]; exact D.sub_mem u.2 (hP_mem u)
      rw [hA_eq u hQu_mem]
      have hLQu : Pcen (𝓛 ⟨Q u, hQu_mem⟩) = 0 := by
        obtain ⟨hPu, hcomm⟩ := hP_L ⟨Q u, hQu_mem⟩
        rw [← hcomm]
        have hPQu : Pcen (Q u) = 0 := congrArg (fun T => T (u : E)) hPQ
        have hsub0 : (⟨Pcen (Q u), hPu⟩ : D) = 0 := Subtype.ext hPQu
        rw [hsub0, map_zero]
      have hQLQu : Q (𝓛 ⟨Q u, hQu_mem⟩) = 𝓛 ⟨Q u, hQu_mem⟩ := by
        rw [hQ_apply, hLQu, sub_zero]
      have hQ_res : R z (Q (z • (u : E) - (𝓛 ⟨Q u, hQu_mem⟩ - (a : ℂ) • Pcen u))) = Q u := by
        have hQP0 : Q (Pcen u) = 0 := congrArg (fun T => T (u : E)) hQP
        rw [map_sub Q, map_smul Q, map_sub Q, map_smul Q, hQLQu, hQP0, smul_zero, sub_zero]
        exact HR.left z hz ⟨Q u, hQu_mem⟩
      have hP_res : Pcen (z • (u : E) - (𝓛 ⟨Q u, hQu_mem⟩ - (a : ℂ) • Pcen u)) =
          (z + (a : ℂ)) • Pcen u := by
        have hPP : Pcen (Pcen u) = Pcen u := congrArg (fun T => T (u : E)) hP_idem
        rw [map_sub, map_smul, map_sub, map_smul, hLQu, hPP, zero_sub, sub_neg_eq_add, add_smul]
      rw [hRart_apply, hQ_res, hP_res, smul_smul, inv_mul_cancel₀ hza_ne, one_smul, hQ_apply]
      abel

/-- Characterization of `Actual.Aart`: whenever `sphere 0 (a / 32) ⊆ nonEig 𝓛`, `PiCen` maps into
`D(𝓛)`, `𝒜 u = 𝓛 (Q u) - a PiCen u`, `𝒜` acts as `-a` on `ran PiCen`, and `R_𝒜(z)` is the two-sided
inverse of `z - 𝒜` at every `z ∈ nonEig 𝓛` with `z ≠ -a`. -/
theorem Aart_spec {K K' : ℝ → ℝ → ℝ} {ν β : ℝ}
    (ha : 0 < famA K K' ν β) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hSph : sphere (0 : ℂ) (famA K K' ν β / 32) ⊆ nonEig (lin K K' ν β ha hν1 hν2)) :
    let a := famA K K' ν β
    let 𝓛 := lin K K' ν β ha hν1 hν2
    let Pcen := PiCen K K' ν β
    let Q := QCen K K' ν β
    let 𝒜 := Aart K K' ν β ha hν1 hν2
    (∀ g, Pcen g ∈ (ouDomain ha).prod (ouDomain ha)) ∧
    (∀ (u : (ouDomain ha).prod (ouDomain ha)) (hQ : Q u ∈ (ouDomain ha).prod (ouDomain ha)),
      𝒜 u = 𝓛 ⟨Q u, hQ⟩ - (a : ℂ) • Pcen u) ∧
    (∀ (u : (ouDomain ha).prod (ouDomain ha)), Pcen u = u → 𝒜 u = -((a : ℂ) • (u : X2Space a))) ∧
    (∀ z ∈ nonEig 𝓛, z ≠ -(a : ℂ) →
      (∀ g, Rart K K' ν β z g ∈ (ouDomain ha).prod (ouDomain ha)) ∧
      (∀ g, ∃ hmem : Rart K K' ν β z g ∈ (ouDomain ha).prod (ouDomain ha),
        z • Rart K K' ν β z g - 𝒜 ⟨Rart K K' ν β z g, hmem⟩ = g) ∧
      (∀ u : (ouDomain ha).prod (ouDomain ha),
        Rart K K' ν β z (z • (u : X2Space a) - 𝒜 u) = (u : X2Space a))) := by
  classical
  intro a 𝓛 Pcen Q 𝒜
  obtain ⟨HR, hRd, hOpen, hCpt, -⟩ := res_spec K K' ν β ha hν1 hν2
  have hr0 : 0 < a / 32 := by positivity
  obtain ⟨hP_idem, -, hP_comm, hP_mem, hP_L, -, -⟩ := riesz_package HR hOpen hRd hCpt hr0 hSph
  have hP_mem' : ∀ g : X2Space (famA K K' ν β), PiCen K K' ν β g ∈ (ouDomain ha).prod (ouDomain ha) :=
    hP_mem
  have hA_eq : ∀ (u : (ouDomain ha).prod (ouDomain ha))
      (hQ : Q u ∈ (ouDomain ha).prod (ouDomain ha)),
      𝒜 u = 𝓛 ⟨Q u, hQ⟩ - (a : ℂ) • Pcen u := fun u hQ => by
    show (Aart K K' ν β ha hν1 hν2) u = _
    unfold Aart
    dsimp only
    rw [dite_eq_left hP_mem']
    rfl
  have hAlg := Aart_spec_alg (Rart_op := Rart K K' ν β) (RQ_op := RQ K K' ν β)
    HR hP_idem hP_comm hP_mem hP_L rfl hA_eq
    (fun z hz => SpecChain.reducedRes_eq_mul_Q HR hr0 hSph (hRd.continuousOn.mono hSph) hz)
    (fun _ => rfl)
  exact ⟨hP_mem, hA_eq, hAlg.1, hAlg.2⟩

end SpacesAndOperators

/-! ### Section 3: Named `F_a`, Pin Functionals, Observations `Uobs`/`UobsArt`, and `FD` -/

section ObservationsAndMultipliers

/-- The reference column `F_a = (-x f', -x w' - 2)` in `X2Space (famA K K' ν β)`. -/
noncomputable def Fa (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) : X2Space (famA K K' ν β) :=
  let y := mZero K K' β ν
  R10.refCol (famA K K' ν β) (asmF' K K' β ν y) (asmW' K K' β ν y)

/-- The burning source injection `C_r : XSpace a →L[ℂ] X2Space a`. -/
noncomputable def burnOp (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) :
    XSpace (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β) :=
  R10.burnSource ν (prof K K' ν β)

/-- The prepared space embedding `ι_𝒢 : GSpace a P H J Kg →L[ℂ] X2Space a`. -/
noncomputable def embG (K K' : ℝ → ℝ → ℝ) (ν β H J Kg : ℝ) :
    GSpace (famA K K' ν β) (famP K K' ν β) H J Kg →L[ℂ] X2Space (famA K K' ν β) :=
  BurnRows.embX (famA K K' ν β) (famP K K' ν β) H J Kg

/-- Canonical `Y₀` observation map of a `pairFormDomain` vector `U`. -/
noncomputable def toY0 {a P M : ℝ} (ha : 0 < a) (Pr : CoupledProfile) (hP0 : 0 < P)
    (U : X2Space a) (hU : R10.pairFormDomain ha U) : Y0Space a P M :=
  (BurnRows.obsMap (M := M) ha hP0 U hU,
    ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (Pr.SE.op : XSpace a →L[ℂ] XSpace a) U.1)

lemma toY0_eq_toY0C2_fst {a P M : ℝ} (ha : 0 < a) (Pr : CoupledProfile) (hP0 : 0 < P)
    (U : X2Space a) (hU : R10.pairFormDomain ha U) (k v : ℂ) :
    (BurnRows.toY0C2 (M := M) ha Pr hP0 U hU k v).1 = toY0 ha Pr hP0 U hU := rfl

lemma norm_toY0_le {a P M : ℝ} {ha : 0 < a} {Pr : CoupledProfile} {hP0 : 0 < P}
    {U : X2Space a} (hU : R10.pairFormDomain ha U) :
    ‖toY0 (M := M) ha Pr hP0 U hU‖ ≤ R10.y0Norm ha Pr P M U := by
  unfold toY0 R10.y0Norm
  rw [Prod.norm_def, BurnRows.norm_obsMap, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg ha.le _)]
  have h1 := R10.stripSup_nonneg ha P M U
  have h2 : 0 ≤ a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : XSpace a →L[ℂ] XSpace a) U.1‖ := by positivity
  exact max_le (by linarith) (by linarith)

lemma y0Norm_le_two_mul_norm_toY0 {a P M : ℝ} {ha : 0 < a} {Pr : CoupledProfile} {hP0 : 0 < P}
    {U : X2Space a} (hU : R10.pairFormDomain ha U) :
    R10.y0Norm ha Pr P M U ≤ 2 * ‖toY0 (M := M) ha Pr hP0 U hU‖ := by
  unfold toY0 R10.y0Norm
  rw [Prod.norm_def, BurnRows.norm_obsMap, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg ha.le _)]
  have h1 : R10.stripSup ha P M U ≤ max (R10.stripSup ha P M U)
      (a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : XSpace a →L[ℂ] XSpace a) U.1‖) := le_max_left _ _
  have h2 : a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : XSpace a →L[ℂ] XSpace a) U.1‖ ≤
      max (R10.stripSup ha P M U)
        (a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : XSpace a →L[ℂ] XSpace a) U.1‖) := le_max_right _ _
  linarith

lemma toY0_add {a P M : ℝ} {ha : 0 < a} {Pr : CoupledProfile} {hP0 : 0 < P}
    {U V : X2Space a} (hU : R10.pairFormDomain ha U) (hV : R10.pairFormDomain ha V) :
    toY0 (M := M) ha Pr hP0 (U + V) (hU.add hV) =
      toY0 (M := M) ha Pr hP0 U hU + toY0 (M := M) ha Pr hP0 V hV := by
  unfold toY0
  apply Prod.ext
  · exact BurnRows.obsMap_add (hP0 := hP0) hU hV
  · simp [Prod.fst_add, map_add, smul_add]

lemma toY0_smul {a P M : ℝ} {ha : 0 < a} {Pr : CoupledProfile} {hP0 : 0 < P} (c : ℂ)
    {U : X2Space a} (hU : R10.pairFormDomain ha U) :
    toY0 (M := M) ha Pr hP0 (c • U) (hU.smul c) = c • toY0 (M := M) ha Pr hP0 U hU := by
  unfold toY0
  apply Prod.ext
  · exact BurnRows.obsMap_smul (hP0 := hP0) c hU
  · simp only [Prod.smul_fst, map_smul, Prod.smul_snd]
    exact smul_comm _ c _

lemma toY0_sub {a P M : ℝ} {ha : 0 < a} {Pr : CoupledProfile} {hP0 : 0 < P}
    {U V : X2Space a} (hU : R10.pairFormDomain ha U) (hV : R10.pairFormDomain ha V) :
    toY0 (M := M) ha Pr hP0 (U - V) (hU.sub hV) =
      toY0 (M := M) ha Pr hP0 U hU - toY0 (M := M) ha Pr hP0 V hV := by
  unfold toY0
  apply Prod.ext
  · exact BurnRows.obsMap_sub (hP0 := hP0) hU hV
  · simp [Prod.fst_sub, map_sub, smul_sub]

/-- `toY0` depends only on `Pr.E` and is independent of the proof `hU`. -/
lemma toY0_congr_profile {a P M : ℝ} {ha : 0 < a} {P₁ P₂ : CoupledProfile} (hE : P₁.E = P₂.E)
    {hP0 : 0 < P} {U : X2Space a} (hU₁ hU₂ : R10.pairFormDomain ha U) :
    toY0 (M := M) ha P₁ hP0 U hU₁ = toY0 (M := M) ha P₂ hP0 U hU₂ := by
  unfold toY0
  apply Prod.ext
  · rfl
  · rw [prof_SE_eq hE]

/-- Canonical `Y₀` observation of the reference column `F_a`. -/
noncomputable def FaY0 (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) :
    Y0Space (famA K K' ν β) (famP K K' ν β) M := by
  classical
  let a := famA K K' ν β
  let P := famP K K' ν β
  exact if h : ∃ (ha : 0 < a) (_ : 0 < P), R10.pairFormDomain ha (Fa K K' ν β) then
    toY0 (M := M) h.choose (prof K K' ν β) h.choose_spec.choose (Fa K K' ν β)
      h.choose_spec.choose_spec
  else 0

lemma FaY0_eq {K K' : ℝ → ℝ → ℝ} {ν β M : ℝ} (ha : 0 < famA K K' ν β) (hP0 : 0 < famP K K' ν β)
    (hFa : R10.pairFormDomain ha (Fa K K' ν β)) :
    FaY0 K K' ν β M = toY0 (M := M) ha (prof K K' ν β) hP0 (Fa K K' ν β) hFa := by
  classical
  have hex : ∃ (ha' : 0 < famA K K' ν β) (_ : 0 < famP K K' ν β),
      R10.pairFormDomain ha' (Fa K K' ν β) := ⟨ha, hP0, hFa⟩
  simp only [FaY0, dite_eq_left hex]

/-- Canonical normalized pin functional `ℓ : X² →L[ℂ] ℂ` (total). -/
noncomputable def pin (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) (ω : ℝ → ℝ) :
    X2Space (famA K K' ν β) →L[ℂ] ℂ := by
  classical
  let a := famA K K' ν β
  let P := famP K K' ν β
  let w' := asmW' K K' β ν (mZero K K' β ν)
  exact if h : 0 < P ∧ Continuous ω ∧ ∀ η, 1 ≤ |η| → ω η = 0 then
    R10.pinCLM a ω P w' h.1 h.2.1 h.2.2
  else 0

/-- Auxiliary bounded integrand for the pin functional on `Y0Space a P M`. -/
private noncomputable def pinY0Integrand {a P M : ℝ} (ω : ℝ → ℝ)
    (Y : Y0Space a P M) (x : ℝ) : ℂ := by
  classical
  exact if hx : x ∈ R10.obsStrip P M then
    (ω (innerC0 + P * (x - 1)) : ℂ) * (Y.1.toBCF ⟨x, hx⟩).2
  else 0

private lemma isClosed_obsStrip (P M : ℝ) : IsClosed (R10.obsStrip P M) := by
  have h1 : R10.obsStrip P M = {x : ℝ | 0 ≤ x} ∩ {x : ℝ | |innerC0 + P * (x - 1)| ≤ M * Real.log P} := rfl
  rw [h1]
  exact isClosed_Ici.inter (isClosed_le (continuous_abs.comp (by fun_prop)) continuous_const)

private lemma pinY0Integrand_norm_le {a P M : ℝ} (ω : ℝ → ℝ) (Y : Y0Space a P M) (x : ℝ) :
    ‖pinY0Integrand ω Y x‖ ≤ |ω (innerC0 + P * (x - 1))| * ‖Y‖ := by
  classical
  unfold pinY0Integrand
  split_ifs with hx
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖(Y.1.toBCF ⟨x, hx⟩).2‖ ≤ ‖Y.1.toBCF ⟨x, hx⟩‖ := norm_snd_le _
    have h2 : ‖Y.1.toBCF ⟨x, hx⟩‖ ≤ ‖Y.1‖ := Y.1.toBCF.norm_coe_le_norm ⟨x, hx⟩
    have h3 : ‖Y.1‖ ≤ ‖Y‖ := norm_fst_le Y
    exact mul_le_mul_of_nonneg_left ((h1.trans h2).trans h3) (abs_nonneg _)
  · rw [norm_zero]; exact mul_nonneg (abs_nonneg _) (norm_nonneg _)

private lemma pinY0Integrand_integrable {a P M : ℝ} {ω : ℝ → ℝ} (hP : 0 < P)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (Y : Y0Space a P M) :
    IntegrableOn (pinY0Integrand ω Y) (Ioi 0) volume := by
  classical
  have hdom : Integrable (fun x : ℝ => |ω (innerC0 + P * (x - 1))| * ‖Y‖) volume :=
    pin_prod_integrable (ω := fun t => |ω t|) (V := fun _ => ‖Y‖) hP (continuous_abs.comp hω)
      (fun η h => by simp [hωs η h]) (fun _ _ => continuousAt_const)
  refine hdom.integrableOn.mono' ?_ (Eventually.of_forall (pinY0Integrand_norm_le ω Y))
  have hcont_on : ContinuousOn (pinY0Integrand ω Y) (R10.obsStrip P M) := by
    have hsub_cont : Continuous (fun x : R10.obsStrip P M =>
        (ω (innerC0 + P * (x.1 - 1)) : ℂ) * (Y.1.toBCF x).2) :=
      (Complex.continuous_ofReal.comp (hω.comp (by fun_prop))).mul
        (continuous_snd.comp Y.1.toBCF.continuous)
    rw [continuousOn_iff_continuous_domRestrict]
    exact hsub_cont.congr fun x => by simp [pinY0Integrand]
  have haesm : AEStronglyMeasurable (Set.indicator (R10.obsStrip P M) (pinY0Integrand ω Y)) volume :=
    (aestronglyMeasurable_indicator_iff (isClosed_obsStrip P M).measurableSet).mpr
      (hcont_on.aestronglyMeasurable (isClosed_obsStrip P M).measurableSet)
  have hind_eq : Set.indicator (R10.obsStrip P M) (pinY0Integrand ω Y) = pinY0Integrand ω Y := by
    funext x
    by_cases hx : x ∈ R10.obsStrip P M
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, pinY0Integrand, dite_eq_right hx]
  rw [hind_eq] at haesm
  exact haesm.restrict

/-- Canonical continuous pin functional `ℓ : Y0Space a P M →L[ℂ] ℂ` (total). -/
noncomputable def pinY0 (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) :
    Y0Space (famA K K' ν β) (famP K K' ν β) M →L[ℂ] ℂ := by
  classical
  let a := famA K K' ν β
  let P := famP K K' ν β
  let w' := asmW' K K' β ν (mZero K K' β ν)
  exact if h : 0 < P ∧ Continuous ω ∧ ∀ η, 1 ≤ |η| → ω η = 0 then
    let c₀ : ℂ := (((R10.pinNormDenom ω P w')⁻¹ * (∫ η, ω η * deriv innerTheta η)⁻¹ : ℝ) : ℂ)
    LinearMap.mkContinuous
      { toFun := fun Y => c₀ * ∫ x in Ioi (0 : ℝ), pinY0Integrand ω Y x
        map_add' := fun Y₁ Y₂ => by
          have hadd : ∀ x, pinY0Integrand ω (Y₁ + Y₂) x =
              pinY0Integrand ω Y₁ x + pinY0Integrand ω Y₂ x := fun x => by
            unfold pinY0Integrand
            split_ifs with hx
            · change (ω _ : ℂ) * ((Y₁.1.toBCF ⟨x, hx⟩).2 + (Y₂.1.toBCF ⟨x, hx⟩).2) = _
              ring
            · ring
          simp_rw [hadd]
          rw [integral_add (pinY0Integrand_integrable h.1 h.2.1 h.2.2 Y₁)
            (pinY0Integrand_integrable h.1 h.2.1 h.2.2 Y₂), mul_add]
        map_smul' := fun c Y => by
          have hsm : ∀ x, pinY0Integrand ω (c • Y) x = c * pinY0Integrand ω Y x := fun x => by
            unfold pinY0Integrand
            split_ifs with hx
            · change (ω _ : ℂ) * (c * (Y.1.toBCF ⟨x, hx⟩).2) = _
              ring
            · ring
          simp_rw [hsm]
          rw [integral_const_mul, RingHom.id_apply, smul_eq_mul]
          ring }
      (‖c₀‖ * ((∫ η, |ω η|) / P))
      (fun Y => by
        change ‖c₀ * ∫ x in Ioi (0 : ℝ), pinY0Integrand ω Y x‖ ≤
          ‖c₀‖ * ((∫ η, |ω η|) / P) * ‖Y‖
        rw [norm_mul]
        have hdom : Integrable (fun x : ℝ => |ω (innerC0 + P * (x - 1))| * ‖Y‖) volume :=
          pin_prod_integrable (ω := fun t => |ω t|) (V := fun _ => ‖Y‖) h.1
            (continuous_abs.comp h.2.1) (fun η hη => by simp [h.2.2 η hη])
            (fun _ _ => continuousAt_const)
        have hint : ‖∫ x in Ioi (0 : ℝ), pinY0Integrand ω Y x‖ ≤ ((∫ η, |ω η|) / P) * ‖Y‖ := by
          calc ‖∫ x in Ioi (0 : ℝ), pinY0Integrand ω Y x‖
              ≤ ∫ x in Ioi (0 : ℝ), |ω (innerC0 + P * (x - 1))| * ‖Y‖ :=
                norm_integral_le_of_norm_le hdom.integrableOn
                  (Eventually.of_forall (pinY0Integrand_norm_le ω Y))
            _ ≤ ∫ x : ℝ, |ω (innerC0 + P * (x - 1))| * ‖Y‖ :=
                setIntegral_le_integral hdom (Eventually.of_forall fun _ => by positivity)
            _ = (∫ x : ℝ, |ω (innerC0 + P * (x - 1))|) * ‖Y‖ := integral_mul_const _ _
            _ = ((∫ η, |ω η|) / P) * ‖Y‖ := by
                rw [integral_comp_pin (fun t => |ω t|) innerC0 h.1, inv_mul_eq_div]
        calc ‖c₀‖ * ‖∫ x in Ioi (0 : ℝ), pinY0Integrand ω Y x‖
            ≤ ‖c₀‖ * (((∫ η, |ω η|) / P) * ‖Y‖) := mul_le_mul_of_nonneg_left hint (norm_nonneg _)
          _ = ‖c₀‖ * ((∫ η, |ω η|) / P) * ‖Y‖ := by ring)
  else 0

/-- Operator-norm bound on `Actual.pinY0`. -/
lemma norm_pinY0_le {K K' : ℝ → ℝ → ℝ} {ν β M : ℝ} {ω : ℝ → ℝ}
    (hP : 0 < famP K K' ν β) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0) :
    let P := famP K K' ν β
    let w' := asmW' K K' β ν (mZero K K' β ν)
    ‖pinY0 K K' ν β M ω‖ ≤
      (|R10.pinNormDenom ω P w'|⁻¹ * |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|)) / P := by
  classical
  have hcond : 0 < famP K K' ν β ∧ Continuous ω ∧ ∀ η, 1 ≤ |η| → ω η = 0 := ⟨hP, hω, hωs⟩
  simp only [pinY0, dite_eq_left hcond]
  have hnn : 0 ≤ ‖(((R10.pinNormDenom ω (famP K K' ν β) (asmW' K K' β ν (mZero K K' β ν)))⁻¹ *
      (∫ η, ω η * deriv innerTheta η)⁻¹ : ℝ) : ℂ)‖ * ((∫ η, |ω η|) / famP K K' ν β) := by
    have : 0 ≤ ∫ η, |ω η| := integral_nonneg fun _ => abs_nonneg _
    positivity
  refine (LinearMap.mkContinuous_norm_le _ hnn _).trans_eq ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv, abs_inv]
  ring

/-- `Actual.pinY0` agrees identically with `R10.pinX` on `toY0 U` whenever the pin support lies in
`obsStrip P M`. -/
lemma pinY0_toY0_eq_pinX {K K' : ℝ → ℝ → ℝ} {ν β M : ℝ} {ω : ℝ → ℝ}
    (ha : 0 < famA K K' ν β) (hP : 0 < famP K K' ν β)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hpin_in : ∀ x, |innerC0 + famP K K' ν β * (x - 1)| ≤ 1 → x ∈ R10.obsStrip (famP K K' ν β) M)
    {U : X2Space (famA K K' ν β)} (hU : R10.pairFormDomain ha U) :
    pinY0 K K' ν β M ω (toY0 (M := M) ha (prof K K' ν β) hP U hU) =
      R10.pinX ha ω (famP K K' ν β) (asmW' K K' β ν (mZero K K' β ν)) U := by
  classical
  have hcond : 0 < famP K K' ν β ∧ Continuous ω ∧ ∀ η, 1 ≤ |η| → ω η = 0 := ⟨hP, hω, hωs⟩
  simp only [pinY0, dite_eq_left hcond, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  unfold R10.pinX R10.pinRawX R10.pinRawC
  have hint_eq : ∫ x in Ioi (0 : ℝ),
      pinY0Integrand ω (toY0 (M := M) ha (prof K K' ν β) hP U hU) x =
      ∫ x in Ioi (0 : ℝ), (ω (innerC0 + famP K K' ν β * (x - 1)) : ℂ) * ouRep ha U.2 x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    unfold pinY0Integrand
    by_cases hx : x ∈ R10.obsStrip (famP K K' ν β) M
    · simp only [dite_eq_left hx, toY0, BurnRows.obsMap_apply]
    · simp only [dite_eq_right hx]
      have hgt : ¬ |innerC0 + famP K K' ν β * (x - 1)| ≤ 1 := fun h1 => hx (hpin_in x h1)
      push Not at hgt
      rw [hωs _ hgt.le, Complex.ofReal_zero, zero_mul]
  rw [hint_eq, Complex.ofReal_mul, Complex.ofReal_inv, div_eq_inv_mul]
  ring

/-- Canonical `Y₀` observation of the reduced resolvent `R_Q(z)`: the unique bounded operator
`T : X² →L[ℂ] Y₀` satisfying `T g = toY0 (R_Q(z) g)` for all `g`, if one exists (and `0` otherwise). -/
noncomputable def Uobs (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (z : ℂ) :
    X2Space (famA K K' ν β) →L[ℂ] Y0Space (famA K K' ν β) (famP K K' ν β) M := by
  classical
  let a := famA K K' ν β
  let P := famP K K' ν β
  exact if h : ∃ (ha : 0 < a) (hP : 0 < P) (T : X2Space a →L[ℂ] Y0Space a P M),
      ∀ g, ∃ hU : R10.pairFormDomain ha (RQ K K' ν β z g),
        T g = toY0 (M := M) ha (prof K K' ν β) hP (RQ K K' ν β z g) hU
    then h.choose_spec.choose_spec.choose
    else 0

/-- Exact characterization & uniqueness of `Actual.Uobs`. -/
lemma Uobs_eq_of_spec {K K' : ℝ → ℝ → ℝ} {ν β M : ℝ} {z : ℂ}
    (ha : 0 < famA K K' ν β) (hP : 0 < famP K K' ν β)
    (T : X2Space (famA K K' ν β) →L[ℂ] Y0Space (famA K K' ν β) (famP K K' ν β) M)
    (hT : ∀ g, ∃ hU : R10.pairFormDomain ha (RQ K K' ν β z g),
      T g = toY0 (M := M) ha (prof K K' ν β) hP (RQ K K' ν β z g) hU) :
    Uobs K K' ν β M z = T := by
  classical
  have hex : ∃ (ha' : 0 < famA K K' ν β) (hP' : 0 < famP K K' ν β)
      (T' : X2Space (famA K K' ν β) →L[ℂ] Y0Space (famA K K' ν β) (famP K K' ν β) M),
      ∀ g, ∃ hU : R10.pairFormDomain ha' (RQ K K' ν β z g),
        T' g = toY0 (M := M) ha' (prof K K' ν β) hP' (RQ K K' ν β z g) hU := ⟨ha, hP, T, hT⟩
  simp only [Uobs, dite_eq_left hex]
  refine ContinuousLinearMap.ext fun g => ?_
  obtain ⟨hU₁, h1⟩ := hex.choose_spec.choose_spec.choose_spec g
  obtain ⟨hU₂, h2⟩ := hT g
  rw [h1, h2]

/-- Canonical `Y₀` observation of the central projection `Π_β`: the unique bounded operator
`T : X² →L[ℂ] Y₀` satisfying `T g = toY0 (Π_β g)` for all `g`, if one exists (and `0` otherwise). -/
noncomputable def PiCenY0 (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) :
    X2Space (famA K K' ν β) →L[ℂ] Y0Space (famA K K' ν β) (famP K K' ν β) M := by
  classical
  let a := famA K K' ν β
  let P := famP K K' ν β
  exact if h : ∃ (ha : 0 < a) (hP : 0 < P) (T : X2Space a →L[ℂ] Y0Space a P M),
      ∀ g, ∃ hU : R10.pairFormDomain ha (PiCen K K' ν β g),
        T g = toY0 (M := M) ha (prof K K' ν β) hP (PiCen K K' ν β g) hU
    then h.choose_spec.choose_spec.choose
    else 0

lemma PiCenY0_eq_of_spec {K K' : ℝ → ℝ → ℝ} {ν β M : ℝ}
    (ha : 0 < famA K K' ν β) (hP : 0 < famP K K' ν β)
    (T : X2Space (famA K K' ν β) →L[ℂ] Y0Space (famA K K' ν β) (famP K K' ν β) M)
    (hT : ∀ g, ∃ hU : R10.pairFormDomain ha (PiCen K K' ν β g),
      T g = toY0 (M := M) ha (prof K K' ν β) hP (PiCen K K' ν β g) hU) :
    PiCenY0 K K' ν β M = T := by
  classical
  have hex : ∃ (ha' : 0 < famA K K' ν β) (hP' : 0 < famP K K' ν β)
      (T' : X2Space (famA K K' ν β) →L[ℂ] Y0Space (famA K K' ν β) (famP K K' ν β) M),
      ∀ g, ∃ hU : R10.pairFormDomain ha' (PiCen K K' ν β g),
        T' g = toY0 (M := M) ha' (prof K K' ν β) hP' (PiCen K K' ν β g) hU := ⟨ha, hP, T, hT⟩
  simp only [PiCenY0, dite_eq_left hex]
  refine ContinuousLinearMap.ext fun g => ?_
  obtain ⟨hU₁, h1⟩ := hex.choose_spec.choose_spec.choose_spec g
  obtain ⟨hU₂, h2⟩ := hT g
  rw [h1, h2]

/-- Canonical `Y₀` observation of the full artificial resolvent `R_𝒜(z) = R_Q(z) + (z + a)⁻¹ Π_β`. -/
noncomputable def UobsArt (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (z : ℂ) :
    X2Space (famA K K' ν β) →L[ℂ] Y0Space (famA K K' ν β) (famP K K' ν β) M :=
  Uobs K K' ν β M z + (z + (famA K K' ν β : ℂ))⁻¹ • PiCenY0 K K' ν β M

/-- The dilation operator `D = -x ∂_x` on both components of `(ouDomain ha).prod (ouDomain ha)`. -/
noncomputable def dilPair {a : ℝ} (ha : 0 < a) (u : (ouDomain ha).prod (ouDomain ha)) : X2Space a :=
  (-dilOp ha ⟨u.1.1, u.2.1⟩, -dilOp ha ⟨u.1.2, u.2.2⟩)

/-- Canonical bounded dilation multiplier `F_D(z)` extending `R_Q(z) D` from
`(ouDomain ha).prod (ouDomain ha)` to `X2Space a` (uniquely determined by density of
`(ouDomain ha).prod (ouDomain ha)`!). -/
noncomputable def FD (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) (z : ℂ) :
    X2Space (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β) := by
  classical
  let a := famA K K' ν β
  exact if h : ∃ (ha : 0 < a) (F : X2Space a →L[ℂ] X2Space a),
      ∀ u : (ouDomain ha).prod (ouDomain ha), F (u : X2Space a) = RQ K K' ν β z (dilPair ha u)
    then h.choose_spec.choose
    else 0

/-- **Exact uniqueness of `Actual.FD`**: any bounded operator agreeing with `R_Q(z) ∘ D` on
`(ouDomain ha).prod (ouDomain ha)` equals `Actual.FD K K' ν β z`. -/
lemma FD_eq_of_spec {K K' : ℝ → ℝ → ℝ} {ν β : ℝ} {z : ℂ}
    (ha : 0 < famA K K' ν β)
    (F : X2Space (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β))
    (hF : ∀ u : (ouDomain ha).prod (ouDomain ha),
      F (u : X2Space (famA K K' ν β)) = RQ K K' ν β z (dilPair ha u)) :
    FD K K' ν β z = F := by
  classical
  have hex : ∃ (ha' : 0 < famA K K' ν β) (F' : X2Space (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β)),
      ∀ u : (ouDomain ha').prod (ouDomain ha'), F' (u : X2Space (famA K K' ν β)) =
        RQ K K' ν β z (dilPair ha' u) := ⟨ha, F, hF⟩
  simp only [FD, dite_eq_left hex]
  exact clm_ext_ouDomain_prod ha fun u => by
    rw [hex.choose_spec.choose_spec u, hF u]

/-! ### Section 4: Named Multipliers and Canonical Inverse-Fourier Kernels -/

/-- Raw ordinary pin multiplier `ℓ R_Q(z) : 𝒳 →L[ℂ] ℂ`. -/
noncomputable def pinM (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (z : ℂ) :
    X2Space (famA K K' ν β) →L[ℂ] ℂ :=
  (pinY0 K K' ν β M ω).comp (Uobs K K' ν β M z)

/-- Filtered scalar multiplier `k_z = (ϖ / (z + ϖ)) ℓ R_Q(z)`. -/
noncomputable def kM (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (z : ℂ) :
    X2Space (famA K K' ν β) →L[ℂ] ℂ :=
  ((ϖ : ℂ) / (z + (ϖ : ℂ))) • pinM K K' ν β M ω z

/-- Filtered velocity multiplier `v_z = (z ϖ / (z + ϖ)) ℓ R_Q(z)`. -/
noncomputable def vM (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (z : ℂ) :
    X2Space (famA K K' ν β) →L[ℂ] ℂ :=
  (z * (ϖ : ℂ) / (z + (ϖ : ℂ))) • pinM K K' ν β M ω z

/-- Filtered `Y₀`-field multiplier `W_z = U_obs(z) - k_z • F_a`. -/
noncomputable def WM (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (z : ℂ) :
    X2Space (famA K K' ν β) →L[ℂ] Y0Space (famA K K' ν β) (famP K K' ν β) M :=
  Uobs K K' ν β M z - (kM K K' ν β M ω ϖ z).smulRight (FaY0 K K' ν β M)

/-- Ordinary-input filtered multiplier `𝓜_ord(z) = (W_z, k_z, v_z) : 𝒳 →L[ℂ] 𝒴`. -/
noncomputable def Mord (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (z : ℂ) :
    X2Space (famA K K' ν β) →L[ℂ] YSpace (famA K K' ν β) (famP K K' ν β) M :=
  (WM K K' ν β M ω ϖ z).prod ((kM K K' ν β M ω ϖ z).prod (vM K K' ν β M ω ϖ z))

/-- Full artificial raw pin multiplier `ℓ R_𝒜(z) : 𝒳 →L[ℂ] ℂ`. -/
noncomputable def pinMArt (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (z : ℂ) :
    X2Space (famA K K' ν β) →L[ℂ] ℂ :=
  (pinY0 K K' ν β M ω).comp (UobsArt K K' ν β M z)

/-- Full artificial scalar filter multiplier `k_{𝒜,ϖ}(z)`. -/
noncomputable def kMArt (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (z : ℂ) :
    X2Space (famA K K' ν β) →L[ℂ] ℂ :=
  ((ϖ : ℂ) / (z + (ϖ : ℂ))) • pinMArt K K' ν β M ω z

/-- Full artificial velocity multiplier `v_{𝒜,ϖ}(z)`. -/
noncomputable def vMArt (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (z : ℂ) :
    X2Space (famA K K' ν β) →L[ℂ] ℂ :=
  (z * (ϖ : ℂ) / (z + (ϖ : ℂ))) • pinMArt K K' ν β M ω z

/-- Full artificial `Y₀`-field multiplier `W_{𝒜,ϖ}(z)`. -/
noncomputable def WMArt (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (z : ℂ) :
    X2Space (famA K K' ν β) →L[ℂ] Y0Space (famA K K' ν β) (famP K K' ν β) M :=
  UobsArt K K' ν β M z - (kMArt K K' ν β M ω ϖ z).smulRight (FaY0 K K' ν β M)

/-- Full artificial ordinary filtered multiplier `𝓜_{ord,𝒜}(z) : 𝒳 →L[ℂ] 𝒴`. -/
noncomputable def MordArt (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (z : ℂ) :
    X2Space (famA K K' ν β) →L[ℂ] YSpace (famA K K' ν β) (famP K K' ν β) M :=
  (WMArt K K' ν β M ω ϖ z).prod ((kMArt K K' ν β M ω ϖ z).prod (vMArt K K' ν β M ω ϖ z))

/-- Ambient `𝒳`-valued filtered field multiplier `W_X(z) = R_Q(z) - k_z • F_a`. -/
noncomputable def WMX (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (z : ℂ) :
    X2Space (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β) :=
  RQ K K' ν β z - (kM K K' ν β M ω ϖ z).smulRight (Fa K K' ν β)

/-- Full artificial ambient `𝒳`-valued filtered field multiplier `W_{X,𝒜}(z) = R_𝒜(z) - k_{𝒜,z} • F_a`. -/
noncomputable def WMXArt (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (z : ℂ) :
    X2Space (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β) :=
  Rart K K' ν β z - (kMArt K K' ν β M ω ϖ z).smulRight (Fa K K' ν β)

/-- Simultaneous `𝒳 × 𝒴` ordinary filtered multiplier (`ordinarykernelv4:field`). -/
noncomputable def MordProd (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (z : ℂ) :
    X2Space (famA K K' ν β) →L[ℂ]
      (X2Space (famA K K' ν β) × YSpace (famA K K' ν β) (famP K K' ν β) M) :=
  (WMX K K' ν β M ω ϖ z).prod (Mord K K' ν β M ω ϖ z)

/-- Full artificial simultaneous `𝒳 × 𝒴` ordinary filtered multiplier. -/
noncomputable def MordProdArt (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (z : ℂ) :
    X2Space (famA K K' ν β) →L[ℂ]
      (X2Space (famA K K' ν β) × YSpace (famA K K' ν β) (famP K K' ν β) M) :=
  (WMXArt K K' ν β M ω ϖ z).prod (MordArt K K' ν β M ω ϖ z)

/-- Prepared filtered multiplier `M_prep(z) : 𝒢_β →L[ℂ] 𝒴` at rate `ϖ`. -/
noncomputable def Mprep (K K' : ℝ → ℝ → ℝ) (ν β M H J Kg : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (z : ℂ) :
    GSpace (famA K K' ν β) (famP K K' ν β) H J Kg →L[ℂ]
      YSpace (famA K K' ν β) (famP K K' ν β) M :=
  (Mord K K' ν β M ω ϖ z).comp (embG K K' ν β H J Kg)

/-- Full artificial prepared filtered multiplier `M_{prep,𝒜,ϖ}(z) : 𝒢_β →L[ℂ] 𝒴`. -/
noncomputable def MprepArt (K K' : ℝ → ℝ → ℝ) (ν β M H J Kg : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (z : ℂ) :
    GSpace (famA K K' ν β) (famP K K' ν β) H J Kg →L[ℂ]
      YSpace (famA K K' ν β) (famP K K' ν β) M :=
  (MordArt K K' ν β M ω ϖ z).comp (embG K K' ν β H J Kg)

/-- Burning filtered multiplier `M_burn(z) : X →L[ℂ] 𝒴` at rate `ϖ`. -/
noncomputable def Mburn (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (z : ℂ) :
    XSpace (famA K K' ν β) →L[ℂ] YSpace (famA K K' ν β) (famP K K' ν β) M :=
  (Mord K K' ν β M ω ϖ z).comp (burnOp K K' ν β)

/-- Full artificial burning filtered multiplier `M_{burn,𝒜,ϖ}(z) : X →L[ℂ] 𝒴`. -/
noncomputable def MburnArt (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (z : ℂ) :
    XSpace (famA K K' ν β) →L[ℂ] YSpace (famA K K' ν β) (famP K K' ν β) M :=
  (MordArt K K' ν β M ω ϖ z).comp (burnOp K K' ν β)

/-- Raw burning pin multiplier `M_pin(z) = ℓ R_Q(z) C_r : X →L[ℂ] ℂ`. -/
noncomputable def Mpin (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (z : ℂ) :
    XSpace (famA K K' ν β) →L[ℂ] ℂ :=
  (pinM K K' ν β M ω z).comp (burnOp K K' ν β)

/-- Full artificial raw burning pin multiplier `M_{pin,𝒜}(z) = ℓ R_𝒜(z) C_r : X →L[ℂ] ℂ`. -/
noncomputable def MpinArt (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (z : ℂ) :
    XSpace (famA K K' ν β) →L[ℂ] ℂ :=
  (pinMArt K K' ν β M ω z).comp (burnOp K K' ν β)

/-- Raw prepared field multiplier `R_Q(z)|_{𝒢_β} : 𝒢_β →L[ℂ] 𝒳`. -/
noncomputable def MrawPrep (K K' : ℝ → ℝ → ℝ) (ν β H J Kg : ℝ) (z : ℂ) :
    GSpace (famA K K' ν β) (famP K K' ν β) H J Kg →L[ℂ] X2Space (famA K K' ν β) :=
  (RQ K K' ν β z).comp (embG K K' ν β H J Kg)

/-- Raw burning field multiplier `R_Q(z) C_r : X →L[ℂ] 𝒳`. -/
noncomputable def MrawBurn (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) (z : ℂ) :
    XSpace (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β) :=
  (RQ K K' ν β z).comp (burnOp K K' ν β)

/-- Full artificial raw prepared field multiplier `R_𝒜(z)|_{𝒢_β} : 𝒢_β →L[ℂ] 𝒳`. -/
noncomputable def MrawPrepArt (K K' : ℝ → ℝ → ℝ) (ν β H J Kg : ℝ) (z : ℂ) :
    GSpace (famA K K' ν β) (famP K K' ν β) H J Kg →L[ℂ] X2Space (famA K K' ν β) :=
  (Rart K K' ν β z).comp (embG K K' ν β H J Kg)

/-- Full artificial raw burning field multiplier `R_𝒜(z) C_r : X →L[ℂ] 𝒳`. -/
noncomputable def MrawBurnArt (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) (z : ℂ) :
    XSpace (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β) :=
  (Rart K K' ν β z).comp (burnOp K K' ν β)

/-- Ambient filtered prepared field multiplier `W_{prep,X}(z) : 𝒢_β →L[ℂ] 𝒳`. -/
noncomputable def MfiltPrepX (K K' : ℝ → ℝ → ℝ) (ν β M H J Kg : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (z : ℂ) :
    GSpace (famA K K' ν β) (famP K K' ν β) H J Kg →L[ℂ] X2Space (famA K K' ν β) :=
  (WMX K K' ν β M ω ϖ z).comp (embG K K' ν β H J Kg)

/-- Ambient filtered burning field multiplier `W_{burn,X}(z) : X →L[ℂ] 𝒳`. -/
noncomputable def MfiltBurnX (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (z : ℂ) :
    XSpace (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β) :=
  (WMX K K' ν β M ω ϖ z).comp (burnOp K K' ν β)

/-- Full artificial ambient filtered prepared field multiplier `W_{prep,X,𝒜}(z) : 𝒢_β →L[ℂ] 𝒳`. -/
noncomputable def MfiltPrepXArt (K K' : ℝ → ℝ → ℝ) (ν β M H J Kg : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (z : ℂ) :
    GSpace (famA K K' ν β) (famP K K' ν β) H J Kg →L[ℂ] X2Space (famA K K' ν β) :=
  (WMXArt K K' ν β M ω ϖ z).comp (embG K K' ν β H J Kg)

/-- Full artificial ambient filtered burning field multiplier `W_{burn,X,𝒜}(z) : X →L[ℂ] 𝒳`. -/
noncomputable def MfiltBurnXArt (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (z : ℂ) :
    XSpace (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β) :=
  (WMXArt K K' ν β M ω ϖ z).comp (burnOp K K' ν β)

/-! #### Named Canonical Inverse-Fourier Kernels -/

/-- Canonical reduced resolvent kernel `K_Q = 𝓕⁻¹[R_Q(i·)]` (`frozenallv4:kernel`). -/
noncomputable def KQ (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) :
    ℝ → X2Space (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β) :=
  invFourierCont (fun ω => RQ K K' ν β ((ω : ℂ) * I))

/-- Canonical reduced prepared filtered kernel `K_prep` at rate `P` (`filteredkernelv4:theorem`). -/
noncomputable def Kprep (K K' : ℝ → ℝ → ℝ) (ν β M H J Kg : ℝ) (ω : ℝ → ℝ) :
    ℝ → GSpace (famA K K' ν β) (famP K K' ν β) H J Kg →L[ℂ]
      YSpace (famA K K' ν β) (famP K K' ν β) M :=
  invFourierCont (fun η => Mprep K K' ν β M H J Kg ω (famP K K' ν β) ((η : ℂ) * I))

/-- Canonical reduced burning filtered kernel `K_burn` at rate `P` (`filteredkernelv4:theorem`). -/
noncomputable def Kburn (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) :
    ℝ → XSpace (famA K K' ν β) →L[ℂ] YSpace (famA K K' ν β) (famP K K' ν β) M :=
  invFourierCont (fun η => Mburn K K' ν β M ω (famP K K' ν β) ((η : ℂ) * I))

/-- Canonical reduced raw burning pin kernel `K_pin` (`filteredkernelv4:theorem`). -/
noncomputable def Kpin (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) :
    ℝ → XSpace (famA K K' ν β) →L[ℂ] ℂ :=
  invFourierCont (fun η => Mpin K K' ν β M ω ((η : ℂ) * I))

/-- Canonical full artificial prepared filtered kernel at rate `ϖ` (`artificialv4:fullkernel`). -/
noncomputable def KprepFull (K K' : ℝ → ℝ → ℝ) (ν β M H J Kg : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) :
    ℝ → GSpace (famA K K' ν β) (famP K K' ν β) H J Kg →L[ℂ]
      YSpace (famA K K' ν β) (famP K K' ν β) M :=
  invFourierCont (fun η => MprepArt K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))

/-- Canonical full artificial burning filtered kernel at rate `ϖ` (`artificialv4:fullkernel`). -/
noncomputable def KburnFull (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) :
    ℝ → XSpace (famA K K' ν β) →L[ℂ] YSpace (famA K K' ν β) (famP K K' ν β) M :=
  invFourierCont (fun η => MburnArt K K' ν β M ω ϖ ((η : ℂ) * I))

/-- Canonical full artificial raw burning pin kernel (`artificialv4:fullkernel`). -/
noncomputable def KpinFull (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) :
    ℝ → XSpace (famA K K' ν β) →L[ℂ] ℂ :=
  invFourierCont (fun η => MpinArt K K' ν β M ω ((η : ℂ) * I))

/-- Canonical integrable representative `H_D = t K_D` of the dilation kernel (`driftkernelv4:theorem`),
satisfying `∫ e^{-iωt} H_D(t) dt = -F_D'(iω)`. -/
noncomputable def HD (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) :
    ℝ → X2Space (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β) :=
  invFourierCont (fun η => -(deriv (FD K K' ν β) ((η : ℂ) * I)))

/-- Canonical off-zero dilation kernel `K_D(t) = H_D(t) / t` (`0` at `t = 0`). -/
noncomputable def KD (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) (t : ℝ) :
    X2Space (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β) :=
  if t = 0 then 0 else ((t : ℂ)⁻¹) • HD K K' ν β t

/-- Canonical reduced ordinary filtered kernel `K_ord = 𝓕⁻¹[𝓜_ord(i·)]` (`ordinarykernelv4:theorem`). -/
noncomputable def Kord (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) :
    ℝ → X2Space (famA K K' ν β) →L[ℂ] YSpace (famA K K' ν β) (famP K K' ν β) M :=
  invFourierCont (fun η => Mord K K' ν β M ω ϖ ((η : ℂ) * I))

/-- Canonical full artificial ordinary filtered kernel `K_{ord,𝒜}` (`ordinarykernelv4:theorem`). -/
noncomputable def KordFull (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) :
    ℝ → X2Space (famA K K' ν β) →L[ℂ] YSpace (famA K K' ν β) (famP K K' ν β) M :=
  invFourierCont (fun η => MordArt K K' ν β M ω ϖ ((η : ℂ) * I))

/-- Canonical reduced raw ordinary pin kernel `K_{ord,pin} = 𝓕⁻¹[ℓ R_Q(i·)]`. -/
noncomputable def KordPin (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) :
    ℝ → X2Space (famA K K' ν β) →L[ℂ] ℂ :=
  invFourierCont (fun η => pinM K K' ν β M ω ((η : ℂ) * I))

/-- Canonical full artificial raw ordinary pin kernel `K_{ord,pin,𝒜} = 𝓕⁻¹[ℓ R_𝒜(i·)]`. -/
noncomputable def KordPinFull (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) :
    ℝ → XSpace (famA K K' ν β) × XSpace (famA K K' ν β) →L[ℂ] ℂ :=
  invFourierCont (fun η => pinMArt K K' ν β M ω ((η : ℂ) * I))

/-- Simultaneous `𝒳 × 𝒴` ordinary kernel `K_{ord,prod}` (`ordinarykernelv4:field`). -/
noncomputable def KordProd (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) :
    ℝ → X2Space (famA K K' ν β) →L[ℂ]
      (X2Space (famA K K' ν β) × YSpace (famA K K' ν β) (famP K K' ν β) M) :=
  invFourierCont (fun η => MordProd K K' ν β M ω ϖ ((η : ℂ) * I))

/-- Full artificial simultaneous `𝒳 × 𝒴` ordinary kernel `K_{ord,prod,𝒜}`. -/
noncomputable def KordProdFull (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) :
    ℝ → X2Space (famA K K' ν β) →L[ℂ]
      (X2Space (famA K K' ν β) × YSpace (famA K K' ν β) (famP K K' ν β) M) :=
  invFourierCont (fun η => MordProdArt K K' ν β M ω ϖ ((η : ℂ) * I))

/-- Actual `𝒳`-valued filtered field kernel `K_W = fst ∘ K_{ord,prod}` (`ordinarykernelv4:field`). -/
noncomputable def KW (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (t : ℝ) :
    X2Space (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β) :=
  (ContinuousLinearMap.fst ℂ (X2Space (famA K K' ν β))
    (YSpace (famA K K' ν β) (famP K K' ν β) M)).comp (KordProd K K' ν β M ω ϖ t)

/-- Full artificial `𝒳`-valued filtered field kernel `K_{W,𝒜} = fst ∘ K_{ord,prod,𝒜}`. -/
noncomputable def KWFull (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) (t : ℝ) :
    X2Space (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β) :=
  (ContinuousLinearMap.fst ℂ (X2Space (famA K K' ν β))
    (YSpace (famA K K' ν β) (famP K K' ν β) M)).comp (KordProdFull K K' ν β M ω ϖ t)

/-- Raw prepared ambient field kernel `U_prep = 𝓕⁻¹[R_Q(i·)|_{𝒢_β}]` (`ambientkernelv4:theorem`). -/
noncomputable def Uprep (K K' : ℝ → ℝ → ℝ) (ν β H J Kg : ℝ) :
    ℝ → GSpace (famA K K' ν β) (famP K K' ν β) H J Kg →L[ℂ] X2Space (famA K K' ν β) :=
  invFourierCont (fun η => MrawPrep K K' ν β H J Kg ((η : ℂ) * I))

/-- Raw burning ambient field kernel `U_burn = 𝓕⁻¹[R_Q(i·) C_r]` (`ambientkernelv4:theorem`). -/
noncomputable def Uburn (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) :
    ℝ → XSpace (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β) :=
  invFourierCont (fun η => MrawBurn K K' ν β ((η : ℂ) * I))

/-- Full artificial raw prepared ambient field kernel `U_{prep,𝒜}`. -/
noncomputable def UprepFull (K K' : ℝ → ℝ → ℝ) (ν β H J Kg : ℝ) :
    ℝ → GSpace (famA K K' ν β) (famP K K' ν β) H J Kg →L[ℂ] X2Space (famA K K' ν β) :=
  invFourierCont (fun η => MrawPrepArt K K' ν β H J Kg ((η : ℂ) * I))

/-- Full artificial raw burning ambient field kernel `U_{burn,𝒜}`. -/
noncomputable def UburnFull (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) :
    ℝ → XSpace (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β) :=
  invFourierCont (fun η => MrawBurnArt K K' ν β ((η : ℂ) * I))

/-- Ambient filtered prepared field kernel `W_prep` at rate `ϖ` (`ambientkernelv4:theorem`). -/
noncomputable def Wprep (K K' : ℝ → ℝ → ℝ) (ν β M H J Kg : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) :
    ℝ → GSpace (famA K K' ν β) (famP K K' ν β) H J Kg →L[ℂ] X2Space (famA K K' ν β) :=
  invFourierCont (fun η => MfiltPrepX K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))

/-- Ambient filtered burning field kernel `W_burn` at rate `ϖ` (`ambientkernelv4:theorem`). -/
noncomputable def Wburn (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) :
    ℝ → XSpace (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β) :=
  invFourierCont (fun η => MfiltBurnX K K' ν β M ω ϖ ((η : ℂ) * I))

/-- Full artificial ambient filtered prepared field kernel `W_{prep,𝒜}` at rate `ϖ`. -/
noncomputable def WprepFull (K K' : ℝ → ℝ → ℝ) (ν β M H J Kg : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) :
    ℝ → GSpace (famA K K' ν β) (famP K K' ν β) H J Kg →L[ℂ] X2Space (famA K K' ν β) :=
  invFourierCont (fun η => MfiltPrepXArt K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))

/-- Full artificial ambient filtered burning field kernel `W_{burn,𝒜}` at rate `ϖ`. -/
noncomputable def WburnFull (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) :
    ℝ → XSpace (famA K K' ν β) →L[ℂ] X2Space (famA K K' ν β) :=
  invFourierCont (fun η => MfiltBurnXArt K K' ν β M ω ϖ ((η : ℂ) * I))

end ObservationsAndMultipliers

end ThermoBlowup.Actual
