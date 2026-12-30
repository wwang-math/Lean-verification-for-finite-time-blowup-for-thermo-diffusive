/-
# Identification of the frozen kernel with the semigroup (Milestones M1–M3)

This file formalizes Milestones M1–M3 of Task K:

* **M1 (Fourier uniqueness on `L¹`)**: if `f : ℝ → E` (`E` a complex Banach space) is Bochner
  integrable and its angular-frequency Fourier transform `∫ t, exp (-(ω * t * I)) • f t` vanishes
  for every `ω : ℝ`, then `f = 0` almost everywhere (`fourier_unique_ae`) and `f t₀ = 0` at every
  continuity point `t₀` (`fourier_unique_continuousAt`), with corollaries `fourier_eq_ae` and
  `fourier_eq_of_continuousAt`.
* **M2 (Causal semigroup kernel and anti-causal kernel)**: for a sectorial operator `T` with a
  Riesz circle `C(c₀, r₀) ⊆ U` whose exterior spectrum lies in `Re z ≤ -c` (`c > 0`), the causal
  semigroup kernel `k(t) = S(t)(1 - Π)x` for `t > 0` (`0` for `t ≤ 0`) — and its operator-valued
  version `K_op(t) = S(t)(1 - Π)` for `t > 0` — are integrable (even with exponential weight
  `e^{c' t}` for `c' < c`), continuous on `t ≠ 0`, and have angular-frequency Fourier transform
  `reducedRes R c₀ r₀ (ω * I)` (equal to `R (ω * I) * (1 - Π)` when `ω * I ∈ U`). For `λ > 0`, the
  anti-causal kernel `t ↦ -e^{λ t} v` on `t < 0` (`0` on `t ≥ 0`) is integrable (with exponential
  weight `e^{-c' t}` for `c' < λ`), continuous on `t ≠ 0`, and has transform `(ω * I - λ)⁻¹ • v`.
* **M3 (Kernel identification, Lemma `fimiv7:identification` and Lemma `uc8:laplace`)**: when the
  imaginary axis lies in `U` and the Riesz projection `Π = rieszP R c₀ r₀` splits over finitely
  many simple real eigenvalues `λⱼ > 0` (`Π = ∑ⱼ Pⱼ`, `R(z) Pⱼ = (z - λⱼ)⁻¹ Pⱼ`, also derived from
  `T Pⱼ = λⱼ Pⱼ` or from `RieszLaurent.rieszP_eigen_range`), any integrable `K` with Fourier
  transform `R (ω * I) x` (or operator-valued `R (ω * I)`) agrees a.e. with the two-sided semigroup
  kernel `S(t)(1 - Π) 1_{t > 0} - ∑ⱼ e^{λⱼ t} Pⱼ 1_{t < 0}` and agrees pointwise at every
  continuity point `t ≠ 0` (`kernel_ident`, `kernel_ident_op`, `stable_kernel_ident`,
  `stable_kernel_ident_op`, `laplace_formula_of_riesz`, `laplace_formula_op_of_riesz`).
-/
import ThermoBlowup.SemigroupReal2
import ThermoBlowup.RieszLaurent
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

open Complex Metric Set MeasureTheory Filter Topology ContinuousLinearMap
open scoped Real FourierTransform Convolution

namespace ThermoBlowup.KernelIdent

open ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

/-! ### Section 1 (M1): Fourier uniqueness on `L¹` -/

section M1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Relation between Mathlib's `Real.fourierIntegral` (`e^{-2πiξt}`) and the project's
angular-frequency Fourier transform (`e^{-iωt}`, `ω = 2πξ`). -/
lemma fourier_eq_angular_transform (f : ℝ → E) (ξ : ℝ) :
    𝓕 f ξ = ∫ t : ℝ, Complex.exp (-(((2 * π * ξ : ℝ) : ℂ) * (t : ℂ) * I)) • f t := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have harg : ((-2 * π * t * ξ : ℝ) : ℂ) * I =
      -(((2 * π * ξ : ℝ) : ℂ) * (t : ℂ) * I) := by
    push_cast
    ring
  beta_reduce
  rw [harg]

omit [CompleteSpace E] in
/-- If the angular-frequency Fourier transform vanishes at every real `ω`, then `𝓕 f = 0`. -/
lemma fourier_eq_zero_of_angular {f : ℝ → E}
    (h0 : ∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • f t = 0) :
    𝓕 f = 0 := by
  ext ξ
  rw [fourier_eq_angular_transform, Pi.zero_apply]
  exact h0 (2 * π * ξ)

/-- **M1 (Continuity-point Fourier uniqueness on `L¹`)**: if `f : ℝ → E` is integrable, its
angular-frequency Fourier transform vanishes at every real `ω`, and `f` is continuous at `t₀`,
then `f t₀ = 0`. -/
theorem fourier_unique_continuousAt {f : ℝ → E} (hf : Integrable f)
    (h0 : ∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • f t = 0)
    {t₀ : ℝ} (hc : ContinuousAt f t₀) : f t₀ = 0 := by
  have hF : 𝓕 f = 0 := fourier_eq_zero_of_angular h0
  have hFi : Integrable (𝓕 f) := by
    rw [hF]
    exact integrable_zero ℝ E volume
  have hinv := hf.fourierInv_fourier_eq hFi hc
  rw [hF] at hinv
  have hzero : 𝓕⁻ (0 : ℝ → E) t₀ = 0 := by
    simp [Real.fourierInv_eq]
  rw [hzero] at hinv
  exact hinv.symm

/-- **M1 (Almost-everywhere Fourier uniqueness on `L¹`)**: if `f : ℝ → E` is integrable and its
angular-frequency Fourier transform vanishes at every real `ω`, then `f = 0` almost everywhere. -/
theorem fourier_unique_ae {f : ℝ → E} (hf : Integrable f)
    (h0 : ∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • f t = 0) :
    f =ᵐ[volume] 0 := by
  have hF : 𝓕 f = 0 := fourier_eq_zero_of_angular h0
  let φ : ℕ → ContDiffBump (0 : ℝ) := fun n =>
    { rIn := 1 / ((n : ℝ) + 1)
      rOut := 2 / ((n : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := div_lt_div_of_pos_right one_lt_two (by positivity) }
  have hconv_zero : ∀ (n : ℕ) (t : ℝ),
      ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f) t = 0 := by
    intro n t
    let ψ : ℝ → ℝ := (φ n).normed volume
    let ψC : ℝ → ℂ := fun s => (ψ s : ℂ)
    have hψ_cont : Continuous ψ := (φ n).continuous_normed
    have hψ_supp : HasCompactSupport ψ := (φ n).hasCompactSupport_normed
    have hψC_cont : Continuous ψC := Complex.continuous_ofReal.comp hψ_cont
    have hψC_supp : HasCompactSupport ψC := hψ_supp.comp_left Complex.ofReal_zero
    have hψC_int : Integrable ψC := hψC_cont.integrable_of_hasCompactSupport hψC_supp
    let h : ℝ → E := ψC ⋆[lsmul ℂ ℂ, volume] f
    have hh_cont : Continuous h :=
      hψC_supp.continuous_convolution_left (lsmul ℂ ℂ) hψC_cont hf.locallyIntegrable
    have hh_int : Integrable h := hψC_int.integrable_convolution (lsmul ℂ ℂ) hf
    have hh_F : 𝓕 h = 0 := by
      ext ξ
      change 𝓕 (ψC ⋆[lsmul ℂ ℂ] f) ξ = 0
      rw [Real.fourier_smul_convolution_eq hψC_int hf ξ, hF, Pi.zero_apply, smul_zero]
    have hh_Fi : Integrable (𝓕 h) := by
      rw [hh_F]
      exact integrable_zero ℝ E volume
    have hh_eq : h t = 0 := by
      have hinv := hh_cont.fourierInv_fourier_eq hh_int hh_Fi
      have ht := congrFun hinv t
      rw [hh_F] at ht
      have hzero : 𝓕⁻ (0 : ℝ → E) t = 0 := by
        simp [Real.fourierInv_eq]
      rw [hzero] at ht
      exact ht.symm
    have hsame : ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f) t = h t := by
      change (∫ s : ℝ, ψ s • f (t - s)) = ∫ s : ℝ, (ψ s : ℂ) • f (t - s)
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      beta_reduce
      rw [Complex.coe_smul]
    rw [hsame, hh_eq]
  have hφ_out : Tendsto (fun n : ℕ => (φ n).rOut) atTop (𝓝 0) := by
    have hadd : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hadd
  have hφ_ratio : ∀ᶠ n : ℕ in atTop, (φ n).rOut ≤ 2 * (φ n).rIn :=
    Eventually.of_forall fun n => by
      show 2 / ((n : ℝ) + 1) ≤ 2 * (1 / ((n : ℝ) + 1))
      ring_nf
      rfl
  have hae :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ_out hφ_ratio
      hf.locallyIntegrable
  filter_upwards [hae] with t ht
  have ht0 : Tendsto (fun n : ℕ => ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f) t)
      atTop (𝓝 (0 : E)) := by
    simp_rw [hconv_zero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique ht ht0

/-- **M1 (Corollary — a.e. equality from equal Fourier transforms)**: two integrable functions
`f, g : ℝ → E` with the same angular-frequency Fourier transform at every `ω : ℝ` agree almost
everywhere. -/
theorem fourier_eq_ae {f g : ℝ → E} (hf : Integrable f) (hg : Integrable g)
    (heq : ∀ ω : ℝ,
      ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • f t =
        ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • g t) :
    f =ᵐ[volume] g := by
  have hsub : f - g =ᵐ[volume] 0 := by
    refine fourier_unique_ae (hf.sub hg) fun ω => ?_
    have hint : ∀ h : ℝ → E, Integrable h →
        Integrable (fun t : ℝ => Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • h t) := fun h hh => by
      refine hh.norm.mono'
        (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul
          hh.aestronglyMeasurable)
        (Eventually.of_forall fun t => ?_)
      rw [norm_smul, Complex.norm_exp]
      simp
    have hsplit :
        (fun t : ℝ => Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • (f - g) t) =
          (fun t : ℝ => Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • f t -
            Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • g t) := by
      ext t
      simp only [Pi.sub_apply, smul_sub]
    rw [hsplit, integral_sub (hint f hf) (hint g hg), heq ω, sub_self]
  filter_upwards [hsub] with t ht
  exact sub_eq_zero.mp ht

/-- **M1 (Corollary — equality at common continuity points from equal Fourier transforms)**: two
integrable functions `f, g : ℝ → E` with the same angular-frequency Fourier transform at every
`ω : ℝ` agree at every common continuity point `t₀`. -/
theorem fourier_eq_of_continuousAt {f g : ℝ → E} (hf : Integrable f) (hg : Integrable g)
    (heq : ∀ ω : ℝ,
      ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • f t =
        ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • g t)
    {t₀ : ℝ} (hcf : ContinuousAt f t₀) (hcg : ContinuousAt g t₀) : f t₀ = g t₀ := by
  have h0 : (f - g) t₀ = 0 := by
    refine fourier_unique_continuousAt (hf.sub hg) (fun ω => ?_) (hcf.sub hcg)
    have hint : ∀ h : ℝ → E, Integrable h →
        Integrable (fun t : ℝ => Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • h t) := fun h hh => by
      refine hh.norm.mono'
        (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul
          hh.aestronglyMeasurable)
        (Eventually.of_forall fun t => ?_)
      rw [norm_smul, Complex.norm_exp]
      simp
    have hsplit :
        (fun t : ℝ => Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • (f - g) t) =
          (fun t : ℝ => Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • f t -
            Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • g t) := by
      ext t
      simp only [Pi.sub_apply, smul_sub]
    rw [hsplit, integral_sub (hint f hf) (hint g hg), heq ω, sub_self]
  exact sub_eq_zero.mp h0

omit [NormedSpace ℂ E] [CompleteSpace E] in
/-- Transfer an a.e. weighted norm bound from `f` to `g` at a continuity point `t₀` of `g` and `w`. -/
lemma weighted_norm_le_of_ae_eq_of_continuousAt {f g : ℝ → E} {w : ℝ → ℝ} {B t₀ : ℝ}
    (hae : f =ᵐ[volume] g) (hcg : ContinuousAt g t₀) (hcw : ContinuousAt w t₀)
    (hbd : ∀ᵐ t ∂volume, w t * ‖f t‖ ≤ B) :
    w t₀ * ‖g t₀‖ ≤ B := by
  by_contra hlt
  push Not at hlt
  have hcont : ContinuousAt (fun t => w t * ‖g t‖) t₀ := hcw.mul hcg.norm
  have hmem : {t : ℝ | B < w t * ‖g t‖} ∈ 𝓝 t₀ :=
    hcont.eventually (Ioi_mem_nhds hlt)
  obtain ⟨U, hUsub, hUopen, ht₀U⟩ := _root_.mem_nhds_iff.mp hmem
  have hpos : 0 < volume U := hUopen.measure_pos volume ⟨t₀, ht₀U⟩
  have hgood : ∀ᵐ t ∂volume, t ∈ U → f t = g t ∧ w t * ‖f t‖ ≤ B := by
    filter_upwards [hae, hbd] with t h1 h2 _
    exact ⟨h1, h2⟩
  have hne : (U ∩ {t : ℝ | f t = g t ∧ w t * ‖f t‖ ≤ B}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hU0 : ∀ᵐ t ∂volume, t ∉ U := by
      filter_upwards [hgood] with t ht htU
      have : t ∈ (∅ : Set ℝ) := hemp ▸ ⟨htU, ht htU⟩
      exact this
    have hU0' : volume {t : ℝ | ¬ t ∉ U} = 0 := ae_iff.mp hU0
    have hsubU : U ⊆ {t : ℝ | ¬ t ∉ U} := fun _ ht hnot => hnot ht
    have : volume U = 0 := measure_mono_null hsubU hU0'
    exact hpos.ne' this
  obtain ⟨t, htU, heq, hle⟩ := hne
  have hgt : B < w t * ‖g t‖ := hUsub htU
  rw [heq] at hle
  linarith

end M1

/-! ### Section 2 (M2): Causal semigroup kernel and anti-causal kernel -/

section M2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
variable {ω θ M : ℝ}

/-- The operator-valued causal semigroup kernel on the Riesz stable subspace:
`t ↦ S(t)(1 - Π)` for `t > 0`, and `0` for `t ≤ 0`. -/
noncomputable def causalKernelOp (R : ℂ → E →L[ℂ] E) (ω θ : ℝ) (c₀ : ℂ) (r₀ : ℝ)
    (t : ℝ) : E →L[ℂ] E :=
  if 0 < t then semigroup R ω θ t * (1 - rieszP R c₀ r₀) else 0

/-- The vector-valued causal semigroup kernel on the Riesz stable subspace:
`t ↦ S(t)(1 - Π)x` for `t > 0`, and `0` for `t ≤ 0`. -/
noncomputable def causalKernel (R : ℂ → E →L[ℂ] E) (ω θ : ℝ) (c₀ : ℂ) (r₀ : ℝ)
    (x : E) (t : ℝ) : E :=
  if 0 < t then semigroup R ω θ t ((1 - rieszP R c₀ r₀) x) else 0

omit [CompleteSpace E] in
lemma causalKernelOp_apply (R : ℂ → E →L[ℂ] E) (ω θ : ℝ) (c₀ : ℂ) (r₀ : ℝ) (x : E) (t : ℝ) :
    causalKernelOp R ω θ c₀ r₀ t x = causalKernel R ω θ c₀ r₀ x t := by
  unfold causalKernelOp causalKernel
  split_ifs <;> rfl

omit [CompleteSpace E] in
lemma causalKernelOp_pos (R : ℂ → E →L[ℂ] E) (ω θ : ℝ) (c₀ : ℂ) (r₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    causalKernelOp R ω θ c₀ r₀ t = semigroup R ω θ t * (1 - rieszP R c₀ r₀) := by
  simp only [causalKernelOp, ht, ↓reduceIte]

omit [CompleteSpace E] in
lemma causalKernelOp_nonpos (R : ℂ → E →L[ℂ] E) (ω θ : ℝ) (c₀ : ℂ) (r₀ : ℝ) {t : ℝ}
    (ht : t ≤ 0) : causalKernelOp R ω θ c₀ r₀ t = 0 := by
  simp only [causalKernelOp, not_lt.mpr ht, ↓reduceIte]

omit [CompleteSpace E] in
lemma causalKernel_pos (R : ℂ → E →L[ℂ] E) (ω θ : ℝ) (c₀ : ℂ) (r₀ : ℝ) (x : E) {t : ℝ}
    (ht : 0 < t) :
    causalKernel R ω θ c₀ r₀ x t = semigroup R ω θ t ((1 - rieszP R c₀ r₀) x) := by
  simp only [causalKernel, ht, ↓reduceIte]

omit [CompleteSpace E] in
lemma causalKernel_nonpos (R : ℂ → E →L[ℂ] E) (ω θ : ℝ) (c₀ : ℂ) (r₀ : ℝ) (x : E) {t : ℝ}
    (ht : t ≤ 0) : causalKernel R ω θ c₀ r₀ x t = 0 := by
  simp only [causalKernel, not_lt.mpr ht, ↓reduceIte]

omit [CompleteSpace E] in
/-- **M2 (Continuity of `causalKernelOp` on `t ≠ 0`)**. -/
theorem continuousAt_causalKernelOp (hS : IsSectorial T U R ω θ M) (c₀ : ℂ) (r₀ : ℝ)
    {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    ContinuousAt (causalKernelOp R ω θ c₀ r₀) t₀ := by
  rcases lt_or_gt_of_ne ht₀ with hlt | hgt
  · have hev : causalKernelOp R ω θ c₀ r₀ =ᶠ[𝓝 t₀] fun _ => (0 : E →L[ℂ] E) := by
      filter_upwards [isOpen_Iio.mem_nhds (mem_Iio.mpr hlt)] with t ht
      exact causalKernelOp_nonpos R ω θ c₀ r₀ (le_of_lt ht.out)
    exact continuousAt_const.congr hev.symm
  · have hev : causalKernelOp R ω θ c₀ r₀ =ᶠ[𝓝 t₀]
        fun t => semigroup R ω θ t * (1 - rieszP R c₀ r₀) := by
      filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hgt)] with t ht
      exact causalKernelOp_pos R ω θ c₀ r₀ ht.out
    have hc : ContinuousAt (fun t => semigroup R ω θ t * (1 - rieszP R c₀ r₀)) t₀ :=
      (semigroup_hasDerivAt hS hgt).continuousAt.mul continuousAt_const
    exact hc.congr hev.symm

omit [CompleteSpace E] in
/-- **M2 (Continuity of `causalKernel` on `t ≠ 0`)**. -/
theorem continuousAt_causalKernel (hS : IsSectorial T U R ω θ M) (c₀ : ℂ) (r₀ : ℝ)
    (x : E) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    ContinuousAt (causalKernel R ω θ c₀ r₀ x) t₀ := by
  have hcomp : ContinuousAt (fun t => causalKernelOp R ω θ c₀ r₀ t x) t₀ :=
    (ContinuousLinearMap.apply ℂ E x).continuous.continuousAt.comp
      (continuousAt_causalKernelOp hS c₀ r₀ ht₀)
  refine hcomp.congr (Eventually.of_forall fun t => causalKernelOp_apply R ω θ c₀ r₀ x t)

/-- **M2 (Exponential-weight integrability of `causalKernelOp`)**: for every `c' < c`,
`t ↦ e^{c' t} • causalKernelOp t` is Bochner integrable in `E →L[ℂ] E`. -/
theorem integrable_exp_mul_causalKernelOp (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c c' : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (hc' : c' < c) :
    Integrable (fun t : ℝ => Real.exp (c' * t) • causalKernelOp R ω θ c₀ r₀ t) := by
  set δ : ℝ := (c - c') / 2
  have hδ : 0 < δ := by show 0 < (c - c') / 2; linarith
  obtain ⟨C, _, hbound⟩ := norm_semigroup_comp_one_sub_rieszP_le hS hr₀ hS_circ hspec hδ
  have hpos : IntegrableOn (fun t : ℝ => Real.exp (c' * t) • causalKernelOp R ω θ c₀ r₀ t)
      (Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ => C * Real.exp (-δ * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul C
    refine hdom.mono' ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ => Real.exp (c' * t) • causalKernelOp R ω θ c₀ r₀ t)
          (Ioi 0) := fun t ht =>
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.smul
          (continuousAt_causalKernelOp hS c₀ r₀ ht.out.ne')).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [causalKernelOp_pos R ω θ c₀ r₀ ht, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (c' * t) * ‖semigroup R ω θ t * (1 - rieszP R c₀ r₀)‖
          ≤ Real.exp (c' * t) * (C * Real.exp (-(c - δ) * t)) :=
            mul_le_mul_of_nonneg_left (hbound t ht.out.le) (Real.exp_pos _).le
        _ = C * (Real.exp (c' * t) * Real.exp (-(c - δ) * t)) := by ring
        _ = C * Real.exp (-δ * t) := by
            rw [← Real.exp_add]; congr 2; simp only [δ]; ring
  have hneg : IntegrableOn (fun t : ℝ => Real.exp (c' * t) • causalKernelOp R ω θ c₀ r₀ t)
      (Iic 0) := by
    refine (integrableOn_zero (μ := volume) (s := Iic (0 : ℝ))).congr_fun
      (fun t ht => ?_) measurableSet_Iic
    rw [causalKernelOp_nonpos R ω θ c₀ r₀ ht, smul_zero]
  have hunion := hneg.union hpos
  rwa [Iic_union_Ioi, integrableOn_univ] at hunion

/-- **M2 (Integrability of `causalKernelOp`)** when `c > 0`. -/
theorem integrable_causalKernelOp (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (hc : 0 < c) :
    Integrable (causalKernelOp R ω θ c₀ r₀) := by
  have h := integrable_exp_mul_causalKernelOp hS hr₀ hS_circ hspec (c' := 0) hc
  simpa using h

/-- **M2 (Exponential-weight integrability of `causalKernel`)**: for every `c' < c` and `x : E`,
`t ↦ e^{c' t} • causalKernel x t` is integrable. -/
theorem integrable_exp_mul_causalKernel (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c c' : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (hc' : c' < c) (x : E) :
    Integrable (fun t : ℝ => Real.exp (c' * t) • causalKernel R ω θ c₀ r₀ x t) := by
  have h := ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).integrable_comp
    (integrable_exp_mul_causalKernelOp hS hr₀ hS_circ hspec hc')
  refine h.congr (Eventually.of_forall fun t => ?_)
  change (Real.exp (c' * t) • causalKernelOp R ω θ c₀ r₀ t) x = _
  rw [smul_apply, causalKernelOp_apply]

/-- **M2 (Integrability of `causalKernel`)** when `c > 0`. -/
theorem integrable_causalKernel (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (hc : 0 < c) (x : E) :
    Integrable (causalKernel R ω θ c₀ r₀ x) := by
  have h := integrable_exp_mul_causalKernel hS hr₀ hS_circ hspec (c' := 0) hc x
  simpa using h

/-- **M2 (Angular-frequency Fourier transform of `causalKernel`)**: for every real `ω'` and `x : E`,
`∫ t, exp (-(ω' * t * I)) • causalKernel x t = reducedRes R c₀ r₀ (ω' * I) x`. -/
theorem fourier_causalKernel (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (hc : 0 < c)
    (x : E) (ω' : ℝ) :
    (∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • causalKernel R ω θ c₀ r₀ x t) =
      reducedRes R c₀ r₀ ((ω' : ℂ) * I) x := by
  have hint_k := integrable_causalKernel hS hr₀ hS_circ hspec hc x
  have hint : Integrable
      (fun t : ℝ => Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • causalKernel R ω θ c₀ r₀ x t) := by
    refine hint_k.norm.mono'
      (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul
        hint_k.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [norm_smul, Complex.norm_exp]
    simp
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn]
  have hzero : (∫ t in Iic (0 : ℝ),
      Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • causalKernel R ω θ c₀ r₀ x t) = 0 := by
    rw [setIntegral_eq_zero_of_forall_eq_zero]
    intro t ht
    rw [causalKernel_nonpos R ω θ c₀ r₀ x ht, smul_zero]
  rw [hzero, zero_add]
  have hpos : (∫ t in Ioi (0 : ℝ),
      Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • causalKernel R ω θ c₀ r₀ x t) =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(((ω' : ℂ) * I) * (t : ℂ))) •
        semigroup R ω θ t ((1 - rieszP R c₀ r₀) x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [causalKernel_pos R ω θ c₀ r₀ x ht]
    congr 2
    ring
  rw [hpos]
  exact laplace_subspace_complex hS hr₀ hS_circ hspec (z := (ω' : ℂ) * I) (by simp [hc]) x

/-- **M2 (Fourier transform of `causalKernel` when `ω' * I ∈ U`)**. -/
theorem fourier_causalKernel_on_U (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (hc : 0 < c)
    (x : E) {ω' : ℝ} (hω' : (ω' : ℂ) * I ∈ U) :
    (∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • causalKernel R ω θ c₀ r₀ x t) =
      R ((ω' : ℂ) * I) ((1 - rieszP R c₀ r₀) x) := by
  rw [fourier_causalKernel hS hr₀ hS_circ hspec hc x ω',
    reducedRes_eq_on_U hS hr₀ hS_circ hω']
  rfl

/-- **M2 (Operator-valued Fourier transform of `causalKernelOp`)**: for every real `ω'`,
`∫ t, exp (-(ω' * t * I)) • causalKernelOp t = reducedRes R c₀ r₀ (ω' * I)`. -/
theorem fourier_causalKernelOp (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (hc : 0 < c) (ω' : ℝ) :
    (∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • causalKernelOp R ω θ c₀ r₀ t) =
      reducedRes R c₀ r₀ ((ω' : ℂ) * I) := by
  have hint_k := integrable_causalKernelOp hS hr₀ hS_circ hspec hc
  have hint : Integrable
      (fun t : ℝ => Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • causalKernelOp R ω θ c₀ r₀ t) := by
    refine hint_k.norm.mono'
      (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul
        hint_k.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [norm_smul, Complex.norm_exp]
    simp
  ext x
  have hcomm := ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).integral_comp_comm hint
  change ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ)
      (∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • causalKernelOp R ω θ c₀ r₀ t) = _
  rw [← hcomm, ← fourier_causalKernel hS hr₀ hS_circ hspec hc x ω']
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change (Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • causalKernelOp R ω θ c₀ r₀ t) x = _
  rw [smul_apply, causalKernelOp_apply]

/-- **M2 (Operator-valued Fourier transform of `causalKernelOp` when `ω' * I ∈ U`)**. -/
theorem fourier_causalKernelOp_on_U (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (hc : 0 < c)
    {ω' : ℝ} (hω' : (ω' : ℂ) * I ∈ U) :
    (∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • causalKernelOp R ω θ c₀ r₀ t) =
      R ((ω' : ℂ) * I) * (1 - rieszP R c₀ r₀) := by
  rw [fourier_causalKernelOp hS hr₀ hS_circ hspec hc ω',
    reducedRes_eq_on_U hS hr₀ hS_circ hω']

/-! #### Elementary anti-causal kernel -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The elementary anti-causal kernel for real `lam` and `v : F`:
`t ↦ -e^{lam * t} • v` on `t < 0`, and `0` on `t ≥ 0`. -/
noncomputable def antiCausalKernel (lam : ℝ) (v : F) (t : ℝ) : F :=
  if t < 0 then -(Real.exp (lam * t) • v) else 0

omit [CompleteSpace F] in
lemma antiCausalKernel_neg (lam : ℝ) (v : F) {t : ℝ} (ht : t < 0) :
    antiCausalKernel lam v t = -(Real.exp (lam * t) • v) := by
  simp only [antiCausalKernel, ht, ↓reduceIte]

omit [CompleteSpace F] in
lemma antiCausalKernel_nonneg (lam : ℝ) (v : F) {t : ℝ} (ht : 0 ≤ t) :
    antiCausalKernel lam v t = 0 := by
  simp only [antiCausalKernel, not_lt.mpr ht, ↓reduceIte]

omit [CompleteSpace F] in
/-- **M2 (Continuity of `antiCausalKernel` on `t ≠ 0`)**. -/
theorem continuousAt_antiCausalKernel (lam : ℝ) (v : F) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    ContinuousAt (antiCausalKernel lam v) t₀ := by
  rcases lt_or_gt_of_ne ht₀ with hlt | hgt
  · have hev : antiCausalKernel lam v =ᶠ[𝓝 t₀] fun t => -(Real.exp (lam * t) • v) := by
      filter_upwards [isOpen_Iio.mem_nhds (mem_Iio.mpr hlt)] with t ht
      exact antiCausalKernel_neg lam v ht.out
    have hc : ContinuousAt (fun t : ℝ => -(Real.exp (lam * t) • v)) t₀ :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const).neg.continuousAt
    exact hc.congr hev.symm
  · have hev : antiCausalKernel lam v =ᶠ[𝓝 t₀] fun _ => (0 : F) := by
      filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hgt)] with t ht
      exact antiCausalKernel_nonneg lam v (le_of_lt ht.out)
    exact continuousAt_const.congr hev.symm

omit [CompleteSpace F] in
/-- **M2 (Exponential-weight integrability of `antiCausalKernel`)**: for every `c' < lam`,
`t ↦ e^{-c' t} • antiCausalKernel lam v t` is integrable. -/
theorem integrable_exp_mul_antiCausalKernel {lam c' : ℝ} (hc' : c' < lam) (v : F) :
    Integrable (fun t : ℝ => Real.exp (-(c' * t)) • antiCausalKernel lam v t) := by
  have hneg : IntegrableOn (fun t : ℝ => Real.exp (-(c' * t)) • antiCausalKernel lam v t)
      (Iio 0) := by
    have hdom : IntegrableOn (fun t : ℝ => ‖v‖ * Real.exp ((lam - c') * t)) (Iio 0) := by
      have h1 : IntegrableOn (fun t : ℝ => Real.exp ((lam - c') * t)) (Iic 0) :=
        integrableOn_exp_mul_Iic (by linarith) 0
      exact (h1.mono_set Iio_subset_Iic_self).const_mul ‖v‖
    refine hdom.mono' ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ => Real.exp (-(c' * t)) • antiCausalKernel lam v t)
          (Iio 0) := fun t ht =>
        ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)).continuousAt.smul
          (continuousAt_antiCausalKernel lam v ht.out.ne)).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Iio
    · filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
      rw [antiCausalKernel_neg lam v ht, smul_neg, norm_neg, norm_smul, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-(c' * t)) * (Real.exp (lam * t) * ‖v‖) =
          ‖v‖ * Real.exp ((lam - c') * t) := by
        rw [← mul_assoc, ← Real.exp_add, mul_comm]
        congr 2
        ring
      exact hexp.le
  have hpos : IntegrableOn (fun t : ℝ => Real.exp (-(c' * t)) • antiCausalKernel lam v t)
      (Ici 0) := by
    refine (integrableOn_zero (μ := volume) (s := Ici (0 : ℝ))).congr_fun
      (fun t ht => ?_) measurableSet_Ici
    rw [antiCausalKernel_nonneg lam v ht, smul_zero]
  have hunion := hneg.union hpos
  rwa [Iio_union_Ici, integrableOn_univ] at hunion

omit [CompleteSpace F] in
/-- **M2 (Integrability of `antiCausalKernel`)** for real `lam > 0`. -/
theorem integrable_antiCausalKernel {lam : ℝ} (hlam : 0 < lam) (v : F) :
    Integrable (antiCausalKernel lam v) := by
  have h := integrable_exp_mul_antiCausalKernel (c' := 0) hlam v
  simpa using h

/-- **M2 (Fourier transform of `antiCausalKernel`)**: for real `lam > 0`, `v : F`, and `ω' : ℝ`,
`∫ t, exp (-(ω' * t * I)) • antiCausalKernel lam v t = (ω' * I - lam)⁻¹ • v`. -/
theorem fourier_antiCausalKernel {lam : ℝ} (hlam : 0 < lam) (v : F) (ω' : ℝ) :
    (∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • antiCausalKernel lam v t) =
      ((ω' : ℂ) * I - (lam : ℂ))⁻¹ • v := by
  have hint_k := integrable_antiCausalKernel hlam v
  have hint : Integrable
      (fun t : ℝ => Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • antiCausalKernel lam v t) := by
    refine hint_k.norm.mono'
      (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul
        hint_k.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [norm_smul, Complex.norm_exp]
    simp
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn]
  have hzero : (∫ t in Ioi (0 : ℝ),
      Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • antiCausalKernel lam v t) = 0 := by
    rw [setIntegral_eq_zero_of_forall_eq_zero]
    intro t ht
    rw [antiCausalKernel_nonneg lam v (le_of_lt ht), smul_zero]
  rw [hzero, add_zero, integral_Iic_eq_integral_Iio]
  have hneg : (∫ t in Iio (0 : ℝ),
      Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • antiCausalKernel lam v t) =
      ∫ t in Iio (0 : ℝ), -(Complex.exp (((lam : ℂ) - (ω' : ℂ) * I) * (t : ℂ)) • v) := by
    refine setIntegral_congr_fun measurableSet_Iio fun t ht => ?_
    rw [antiCausalKernel_neg lam v ht, smul_neg, ← Complex.coe_smul, smul_smul,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 3
    push_cast
    ring
  rw [hneg, ← integral_Iic_eq_integral_Iio, integral_neg, integral_smul_const]
  have hre : 0 < ((lam : ℂ) - (ω' : ℂ) * I).re := by simp [hlam]
  rw [integral_exp_mul_complex_Iic hre 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_div, ← neg_smul]
  congr 1
  rw [← inv_neg]
  congr 1
  ring

end M2

/-! ### Section 3 (M3): Kernel identification (`uc8:laplace`, `fimiv7:identification`) -/

section M3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
variable {ω θ M : ℝ}

/-- If a bounded operator `P` maps into the `μ`-eigenspace of `T`, then `R z * P = (z - μ)⁻¹ • P`
for every `z ∈ U` with `z ≠ μ`. -/
lemma resolvent_comp_of_eigen (H : IsResolventOn T U R) {P : E →L[ℂ] E} {μ : ℂ}
    (hP : ∀ x : E, ∃ h : P x ∈ D, T ⟨P x, h⟩ = μ • P x)
    {z : ℂ} (hzU : z ∈ U) (hzμ : z ≠ μ) :
    R z * P = (z - μ)⁻¹ • P := by
  ext x
  obtain ⟨hD, hT⟩ := hP x
  have heig := H.apply_eigen hzU ⟨P x, hD⟩ hT
  have hne : z - μ ≠ 0 := sub_ne_zero.mpr hzμ
  change R z (P x) = (z - μ)⁻¹ • P x
  rw [eq_inv_smul_iff₀ hne]
  exact heig

/-- Bridge to `RieszLaurent.rieszP_eigen_range`: if `P = rieszP R c r` is a rank-one Riesz
projection around the unique eigenvalue `μ` inside `ball c r`, then `R z * P = (z - μ)⁻¹ • P`
for every `z ∈ U` with `z ≠ μ`. -/
lemma resolvent_comp_of_rank_one_riesz (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z))
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hS : sphere c r ⊆ U)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) = 1)
    {μ : ℂ} (honly : ∀ (u : D) (ν : ℂ), (u : E) ≠ 0 → T u = ν • (u : E) → dist ν c < r → ν = μ)
    {z : ℂ} (hzU : z ∈ U) (hzμ : z ≠ μ) :
    R z * rieszP R c r = (z - μ)⁻¹ • rieszP R c r := by
  refine resolvent_comp_of_eigen H (fun x => ?_) hzU hzμ
  exact (rieszP_eigen_range H hU hRd hcpt hr hS hrank honly x hzU).1

/-- The operator-valued two-sided semigroup kernel (`uc8:laplace`, `fimiv7:kernel`):
`S(t)(1 - Π)` for `t > 0`, `-∑ j, e^{lam j * t} • P j` for `t < 0`, and `0` at `t = 0`. -/
noncomputable def semigroupKernelOp (R : ℂ → E →L[ℂ] E) (ω θ : ℝ) (c₀ : ℂ) (r₀ : ℝ)
    {ι : Type*} [Fintype ι] (lam : ι → ℝ) (P : ι → E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  if 0 < t then semigroup R ω θ t * (1 - rieszP R c₀ r₀)
  else if t < 0 then -(∑ j, Real.exp (lam j * t) • P j)
  else 0

/-- The vector-valued two-sided semigroup kernel: `semigroupKernelOp ... t x`. -/
noncomputable def semigroupKernel (R : ℂ → E →L[ℂ] E) (ω θ : ℝ) (c₀ : ℂ) (r₀ : ℝ)
    {ι : Type*} [Fintype ι] (lam : ι → ℝ) (P : ι → E →L[ℂ] E) (x : E) (t : ℝ) : E :=
  semigroupKernelOp R ω θ c₀ r₀ lam P t x

omit [CompleteSpace E] in
lemma semigroupKernelOp_pos (R : ℂ → E →L[ℂ] E) (ω θ : ℝ) (c₀ : ℂ) (r₀ : ℝ)
    {ι : Type*} [Fintype ι] (lam : ι → ℝ) (P : ι → E →L[ℂ] E) {t : ℝ} (ht : 0 < t) :
    semigroupKernelOp R ω θ c₀ r₀ lam P t = semigroup R ω θ t * (1 - rieszP R c₀ r₀) := by
  simp only [semigroupKernelOp, ht, ↓reduceIte]

omit [CompleteSpace E] in
lemma semigroupKernelOp_neg (R : ℂ → E →L[ℂ] E) (ω θ : ℝ) (c₀ : ℂ) (r₀ : ℝ)
    {ι : Type*} [Fintype ι] (lam : ι → ℝ) (P : ι → E →L[ℂ] E) {t : ℝ} (ht : t < 0) :
    semigroupKernelOp R ω θ c₀ r₀ lam P t = -(∑ j, Real.exp (lam j * t) • P j) := by
  simp only [semigroupKernelOp, not_lt.mpr (le_of_lt ht), ht, ↓reduceIte]

omit [CompleteSpace E] in
lemma semigroupKernel_pos (R : ℂ → E →L[ℂ] E) (ω θ : ℝ) (c₀ : ℂ) (r₀ : ℝ)
    {ι : Type*} [Fintype ι] (lam : ι → ℝ) (P : ι → E →L[ℂ] E) (x : E) {t : ℝ} (ht : 0 < t) :
    semigroupKernel R ω θ c₀ r₀ lam P x t = semigroup R ω θ t ((1 - rieszP R c₀ r₀) x) := by
  unfold semigroupKernel
  rw [semigroupKernelOp_pos R ω θ c₀ r₀ lam P ht]
  rfl

omit [CompleteSpace E] in
lemma semigroupKernel_neg (R : ℂ → E →L[ℂ] E) (ω θ : ℝ) (c₀ : ℂ) (r₀ : ℝ)
    {ι : Type*} [Fintype ι] (lam : ι → ℝ) (P : ι → E →L[ℂ] E) (x : E) {t : ℝ} (ht : t < 0) :
    semigroupKernel R ω θ c₀ r₀ lam P x t = -(∑ j, Real.exp (lam j * t) • P j x) := by
  unfold semigroupKernel
  rw [semigroupKernelOp_neg R ω θ c₀ r₀ lam P ht]
  simp only [neg_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply]

omit [CompleteSpace E] in
/-- Pointwise decomposition of `semigroupKernelOp` into the causal stable part plus the sum of
anti-causal unstable parts (valid at every `t : ℝ`, including `t = 0`). -/
lemma semigroupKernelOp_eq_causal_add_sum (R : ℂ → E →L[ℂ] E) (ω θ : ℝ) (c₀ : ℂ) (r₀ : ℝ)
    {ι : Type*} [Fintype ι] (lam : ι → ℝ) (P : ι → E →L[ℂ] E) (t : ℝ) :
    semigroupKernelOp R ω θ c₀ r₀ lam P t =
      causalKernelOp R ω θ c₀ r₀ t + ∑ j, antiCausalKernel (lam j) (P j) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · rw [semigroupKernelOp_neg R ω θ c₀ r₀ lam P hlt,
      causalKernelOp_nonpos R ω θ c₀ r₀ (le_of_lt hlt), zero_add]
    have hsum : (∑ j, antiCausalKernel (lam j) (P j) t) =
        ∑ j, -(Real.exp (lam j * t) • P j) :=
      Finset.sum_congr rfl fun j _ => antiCausalKernel_neg (lam j) (P j) hlt
    rw [hsum, Finset.sum_neg_distrib]
  · simp only [semigroupKernelOp, causalKernelOp, antiCausalKernel, lt_irrefl, ↓reduceIte,
      Finset.sum_const_zero, add_zero]
  · rw [semigroupKernelOp_pos R ω θ c₀ r₀ lam P hgt, causalKernelOp_pos R ω θ c₀ r₀ hgt]
    have hsum : (∑ j, antiCausalKernel (lam j) (P j) t) = 0 := by
      refine Finset.sum_eq_zero fun j _ => antiCausalKernel_nonneg (lam j) (P j) (le_of_lt hgt)
    rw [hsum, add_zero]

omit [CompleteSpace E] in
/-- Continuity of `semigroupKernelOp` on `t ≠ 0`. -/
theorem continuousAt_semigroupKernelOp (hS : IsSectorial T U R ω θ M) (c₀ : ℂ) (r₀ : ℝ)
    {ι : Type*} [Fintype ι] (lam : ι → ℝ) (P : ι → E →L[ℂ] E)
    {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    ContinuousAt (semigroupKernelOp R ω θ c₀ r₀ lam P) t₀ := by
  have heq : semigroupKernelOp R ω θ c₀ r₀ lam P =
      fun t => causalKernelOp R ω θ c₀ r₀ t + ∑ j, antiCausalKernel (lam j) (P j) t :=
    funext (semigroupKernelOp_eq_causal_add_sum R ω θ c₀ r₀ lam P)
  rw [heq]
  have hsum : ContinuousAt (fun t => ∑ j : ι, antiCausalKernel (lam j) (P j) t) t₀ := by
    classical
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty =>
      simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : E →L[ℂ] E)) t₀)
    | @insert a s ha ih =>
      have h1 : (fun t => ∑ j ∈ insert a s, antiCausalKernel (lam j) (P j) t) =
          fun t => antiCausalKernel (lam a) (P a) t + ∑ j ∈ s, antiCausalKernel (lam j) (P j) t :=
        funext fun t => Finset.sum_insert (f := fun j => antiCausalKernel (lam j) (P j) t) ha
      rw [h1]
      exact (continuousAt_antiCausalKernel (lam a) (P a) ht₀).add ih
  exact (continuousAt_causalKernelOp hS c₀ r₀ ht₀).add hsum

omit [CompleteSpace E] in
/-- Continuity of `semigroupKernel` on `t ≠ 0`. -/
theorem continuousAt_semigroupKernel (hS : IsSectorial T U R ω θ M) (c₀ : ℂ) (r₀ : ℝ)
    {ι : Type*} [Fintype ι] (lam : ι → ℝ) (P : ι → E →L[ℂ] E) (x : E)
    {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    ContinuousAt (semigroupKernel R ω θ c₀ r₀ lam P x) t₀ :=
  (ContinuousLinearMap.apply ℂ E x).continuous.continuousAt.comp
    (continuousAt_semigroupKernelOp hS c₀ r₀ lam P ht₀)

/-- Integrability of `semigroupKernelOp`. -/
theorem integrable_semigroupKernelOp (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (hc : 0 < c)
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) (P : ι → E →L[ℂ] E) :
    Integrable (semigroupKernelOp R ω θ c₀ r₀ lam P) := by
  have heq : semigroupKernelOp R ω θ c₀ r₀ lam P =
      fun t => causalKernelOp R ω θ c₀ r₀ t + ∑ j, antiCausalKernel (lam j) (P j) t :=
    funext (semigroupKernelOp_eq_causal_add_sum R ω θ c₀ r₀ lam P)
  rw [heq]
  exact (integrable_causalKernelOp hS hr₀ hS_circ hspec hc).add
    (integrable_finsetSum Finset.univ fun j _ => integrable_antiCausalKernel (hlam j) (P j))

/-- Integrability of `semigroupKernel`. -/
theorem integrable_semigroupKernel (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (hc : 0 < c)
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j)
    (P : ι → E →L[ℂ] E) (x : E) :
    Integrable (semigroupKernel R ω θ c₀ r₀ lam P x) :=
  ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).integrable_comp
    (integrable_semigroupKernelOp hS hr₀ hS_circ hspec hc hlam P)

/-- **M3 (Fourier transform of `semigroupKernelOp`)**: when `ω' * I ∈ U`, `Π = ∑ j, P j`, and
`R (ω' * I) * P j = (ω' * I - lam j)⁻¹ • P j`, the angular-frequency Fourier transform of
`semigroupKernelOp` at `ω'` equals `R (ω' * I)`. -/
theorem fourier_semigroupKernelOp (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (hc : 0 < c)
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) {P : ι → E →L[ℂ] E}
    (hsum : rieszP R c₀ r₀ = ∑ j, P j)
    {ω' : ℝ} (hω' : (ω' : ℂ) * I ∈ U)
    (hres : ∀ j, R ((ω' : ℂ) * I) * P j = ((ω' : ℂ) * I - (lam j : ℂ))⁻¹ • P j) :
    (∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) •
      semigroupKernelOp R ω θ c₀ r₀ lam P t) = R ((ω' : ℂ) * I) := by
  have hint_exp : ∀ {f : ℝ → E →L[ℂ] E}, Integrable f →
      Integrable (fun t : ℝ => Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • f t) := fun hf => by
    refine hf.norm.mono'
      (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul
        hf.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [norm_smul, Complex.norm_exp]
    simp
  have hsplit : (fun t : ℝ => Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) •
      semigroupKernelOp R ω θ c₀ r₀ lam P t) =
      fun t : ℝ =>
        Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • causalKernelOp R ω θ c₀ r₀ t +
        ∑ j, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • antiCausalKernel (lam j) (P j) t := by
    ext t
    rw [semigroupKernelOp_eq_causal_add_sum, smul_add, Finset.smul_sum]
  rw [hsplit, integral_add
    (hint_exp (integrable_causalKernelOp hS hr₀ hS_circ hspec hc))
    (integrable_finsetSum Finset.univ fun j _ =>
      hint_exp (integrable_antiCausalKernel (hlam j) (P j))),
    integral_finsetSum Finset.univ fun j _ =>
      hint_exp (integrable_antiCausalKernel (hlam j) (P j)),
    fourier_causalKernelOp_on_U hS hr₀ hS_circ hspec hc hω']
  have hanti : (∑ j : ι, ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) •
      antiCausalKernel (lam j) (P j) t) = ∑ j : ι, R ((ω' : ℂ) * I) * P j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fourier_antiCausalKernel (hlam j) (P j) ω', hres j]
  rw [hanti, ← Finset.mul_sum, ← hsum, mul_sub, mul_one, sub_add_cancel]

/-- **M3 (Fourier transform of `semigroupKernel`)**: vector-valued version of
`fourier_semigroupKernelOp`. -/
theorem fourier_semigroupKernel (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (hc : 0 < c)
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) {P : ι → E →L[ℂ] E}
    (hsum : rieszP R c₀ r₀ = ∑ j, P j)
    {ω' : ℝ} (hω' : (ω' : ℂ) * I ∈ U)
    (hres : ∀ j, R ((ω' : ℂ) * I) * P j = ((ω' : ℂ) * I - (lam j : ℂ))⁻¹ • P j)
    (x : E) :
    (∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) •
      semigroupKernel R ω θ c₀ r₀ lam P x t) = R ((ω' : ℂ) * I) x := by
  have hint_op := integrable_semigroupKernelOp hS hr₀ hS_circ hspec hc hlam P
  have hint : Integrable (fun t : ℝ => Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) •
      semigroupKernelOp R ω θ c₀ r₀ lam P t) := by
    refine hint_op.norm.mono'
      (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul
        hint_op.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [norm_smul, Complex.norm_exp]
    simp
  have hcomm := ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).integral_comp_comm hint
  rw [← fourier_semigroupKernelOp hS hr₀ hS_circ hspec hc hlam hsum hω' hres]
  change _ = ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ)
    (∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • semigroupKernelOp R ω θ c₀ r₀ lam P t)
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  rfl

/-- **M3 (Stable/reduced kernel identification, vector-valued — `frozenallv4:kernel`,
`uc8:laplace`)**: if `K : ℝ → E` is integrable and its angular-frequency Fourier transform at
every real `ω'` equals `reducedRes R c₀ r₀ (ω' * I) x`, then `K` agrees a.e. with `causalKernel`,
equals `S(t)(1 - Π)x` at every continuity point `t > 0`, and equals `0` at every continuity point
`t < 0`. -/
theorem stable_kernel_ident (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (hc : 0 < c)
    (x : E) {K : ℝ → E} (hK : Integrable K)
    (hF : ∀ ω' : ℝ,
      ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • K t =
        reducedRes R c₀ r₀ ((ω' : ℂ) * I) x) :
    K =ᵐ[volume] causalKernel R ω θ c₀ r₀ x ∧
    (∀ t : ℝ, 0 < t → ContinuousAt K t →
      K t = semigroup R ω θ t ((1 - rieszP R c₀ r₀) x)) ∧
    (∀ t : ℝ, t < 0 → ContinuousAt K t → K t = 0) := by
  have hint := integrable_causalKernel hS hr₀ hS_circ hspec hc x
  have heq : ∀ ω' : ℝ,
      ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • K t =
        ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • causalKernel R ω θ c₀ r₀ x t :=
    fun ω' => (hF ω').trans (fourier_causalKernel hS hr₀ hS_circ hspec hc x ω').symm
  refine ⟨fourier_eq_ae hK hint heq, fun t ht hct => ?_, fun t ht hct => ?_⟩
  · rw [← causalKernel_pos R ω θ c₀ r₀ x ht]
    exact fourier_eq_of_continuousAt hK hint heq hct
      (continuousAt_causalKernel hS c₀ r₀ x ht.ne')
  · rw [← causalKernel_nonpos R ω θ c₀ r₀ x (le_of_lt ht)]
    exact fourier_eq_of_continuousAt hK hint heq hct
      (continuousAt_causalKernel hS c₀ r₀ x ht.ne)

/-- **M3 (Stable/reduced kernel identification, operator-valued — `frozenallv4:kernel`,
`uc8:laplace`)**: operator-valued version of `stable_kernel_ident`. -/
theorem stable_kernel_ident_op (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (hc : 0 < c)
    {K : ℝ → E →L[ℂ] E} (hK : Integrable K)
    (hF : ∀ ω' : ℝ,
      ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • K t =
        reducedRes R c₀ r₀ ((ω' : ℂ) * I)) :
    K =ᵐ[volume] causalKernelOp R ω θ c₀ r₀ ∧
    (∀ t : ℝ, 0 < t → ContinuousAt K t →
      K t = semigroup R ω θ t * (1 - rieszP R c₀ r₀)) ∧
    (∀ t : ℝ, t < 0 → ContinuousAt K t → K t = 0) := by
  have hint := integrable_causalKernelOp hS hr₀ hS_circ hspec hc
  have heq : ∀ ω' : ℝ,
      ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • K t =
        ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • causalKernelOp R ω θ c₀ r₀ t :=
    fun ω' => (hF ω').trans (fourier_causalKernelOp hS hr₀ hS_circ hspec hc ω').symm
  refine ⟨fourier_eq_ae hK hint heq, fun t ht hct => ?_, fun t ht hct => ?_⟩
  · rw [← causalKernelOp_pos R ω θ c₀ r₀ ht]
    exact fourier_eq_of_continuousAt hK hint heq hct
      (continuousAt_causalKernelOp hS c₀ r₀ ht.ne')
  · rw [← causalKernelOp_nonpos R ω θ c₀ r₀ (le_of_lt ht)]
    exact fourier_eq_of_continuousAt hK hint heq hct
      (continuousAt_causalKernelOp hS c₀ r₀ ht.ne)

/-- **M3 (Full two-sided kernel identification, vector-valued — Lemma `fimiv7:identification` and
Lemma `uc8:laplace`)**: if `K : ℝ → E` is integrable and `∫ e^{-iω't} K(t) dt = R(ω'i) x` for
every real `ω'`, then `K` agrees a.e. with `semigroupKernel`, equals `S(t)(1 - Π) x` at every
continuity point `t > 0`, and equals `-∑ j, e^{lam j * t} P j x` at every continuity point
`t < 0`. -/
theorem kernel_ident (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (hc : 0 < c)
    (himag : ∀ ω' : ℝ, (ω' : ℂ) * I ∈ U)
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) {P : ι → E →L[ℂ] E}
    (hsum : rieszP R c₀ r₀ = ∑ j, P j)
    (hres : ∀ j, ∀ ω' : ℝ, R ((ω' : ℂ) * I) * P j = ((ω' : ℂ) * I - (lam j : ℂ))⁻¹ • P j)
    (x : E) {K : ℝ → E} (hK : Integrable K)
    (hF : ∀ ω' : ℝ,
      ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • K t = R ((ω' : ℂ) * I) x) :
    K =ᵐ[volume] semigroupKernel R ω θ c₀ r₀ lam P x ∧
    (∀ t : ℝ, 0 < t → ContinuousAt K t →
      K t = semigroup R ω θ t ((1 - rieszP R c₀ r₀) x)) ∧
    (∀ t : ℝ, t < 0 → ContinuousAt K t →
      K t = -(∑ j, Real.exp (lam j * t) • P j x)) := by
  have hint := integrable_semigroupKernel hS hr₀ hS_circ hspec hc hlam P x
  have heq : ∀ ω' : ℝ,
      ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • K t =
        ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) •
          semigroupKernel R ω θ c₀ r₀ lam P x t :=
    fun ω' => (hF ω').trans
      (fourier_semigroupKernel hS hr₀ hS_circ hspec hc hlam hsum (himag ω')
        (fun j => hres j ω') x).symm
  refine ⟨fourier_eq_ae hK hint heq, fun t ht hct => ?_, fun t ht hct => ?_⟩
  · rw [← semigroupKernel_pos R ω θ c₀ r₀ lam P x ht]
    exact fourier_eq_of_continuousAt hK hint heq hct
      (continuousAt_semigroupKernel hS c₀ r₀ lam P x ht.ne')
  · rw [← semigroupKernel_neg R ω θ c₀ r₀ lam P x ht]
    exact fourier_eq_of_continuousAt hK hint heq hct
      (continuousAt_semigroupKernel hS c₀ r₀ lam P x ht.ne)

/-- **M3 (Full two-sided kernel identification, operator-valued — Lemma `fimiv7:identification` and
Lemma `uc8:laplace`)**: operator-valued version of `kernel_ident`. -/
theorem kernel_ident_op (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (hc : 0 < c)
    (himag : ∀ ω' : ℝ, (ω' : ℂ) * I ∈ U)
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) {P : ι → E →L[ℂ] E}
    (hsum : rieszP R c₀ r₀ = ∑ j, P j)
    (hres : ∀ j, ∀ ω' : ℝ, R ((ω' : ℂ) * I) * P j = ((ω' : ℂ) * I - (lam j : ℂ))⁻¹ • P j)
    {K : ℝ → E →L[ℂ] E} (hK : Integrable K)
    (hF : ∀ ω' : ℝ,
      ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • K t = R ((ω' : ℂ) * I)) :
    K =ᵐ[volume] semigroupKernelOp R ω θ c₀ r₀ lam P ∧
    (∀ t : ℝ, 0 < t → ContinuousAt K t →
      K t = semigroup R ω θ t * (1 - rieszP R c₀ r₀)) ∧
    (∀ t : ℝ, t < 0 → ContinuousAt K t →
      K t = -(∑ j, Real.exp (lam j * t) • P j)) := by
  have hint := integrable_semigroupKernelOp hS hr₀ hS_circ hspec hc hlam P
  have heq : ∀ ω' : ℝ,
      ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • K t =
        ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) •
          semigroupKernelOp R ω θ c₀ r₀ lam P t :=
    fun ω' => (hF ω').trans
      (fourier_semigroupKernelOp hS hr₀ hS_circ hspec hc hlam hsum (himag ω')
        (fun j => hres j ω')).symm
  refine ⟨fourier_eq_ae hK hint heq, fun t ht hct => ?_, fun t ht hct => ?_⟩
  · rw [← semigroupKernelOp_pos R ω θ c₀ r₀ lam P ht]
    exact fourier_eq_of_continuousAt hK hint heq hct
      (continuousAt_semigroupKernelOp hS c₀ r₀ lam P ht.ne')
  · rw [← semigroupKernelOp_neg R ω θ c₀ r₀ lam P ht]
    exact fourier_eq_of_continuousAt hK hint heq hct
      (continuousAt_semigroupKernelOp hS c₀ r₀ lam P ht.ne)

/-- **M3 (Convenience wrapper using the eigenrelation `T Pⱼ = λⱼ Pⱼ`, vector-valued)**:
derives `R(ω'i) Pⱼ = (ω'i - λⱼ)⁻¹ Pⱼ` automatically from `T Pⱼ = λⱼ Pⱼ` and `λⱼ > 0`. -/
theorem kernel_ident_of_eigen (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (hc : 0 < c)
    (himag : ∀ ω' : ℝ, (ω' : ℂ) * I ∈ U)
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) {P : ι → E →L[ℂ] E}
    (hsum : rieszP R c₀ r₀ = ∑ j, P j)
    (heig : ∀ j (x : E), ∃ h : P j x ∈ D, T ⟨P j x, h⟩ = (lam j : ℂ) • P j x)
    (x : E) {K : ℝ → E} (hK : Integrable K)
    (hF : ∀ ω' : ℝ,
      ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • K t = R ((ω' : ℂ) * I) x) :
    K =ᵐ[volume] semigroupKernel R ω θ c₀ r₀ lam P x ∧
    (∀ t : ℝ, 0 < t → ContinuousAt K t →
      K t = semigroup R ω θ t ((1 - rieszP R c₀ r₀) x)) ∧
    (∀ t : ℝ, t < 0 → ContinuousAt K t →
      K t = -(∑ j, Real.exp (lam j * t) • P j x)) := by
  refine kernel_ident hS hr₀ hS_circ hspec hc himag hlam hsum (fun j ω' => ?_) x hK hF
  refine resolvent_comp_of_eigen hS.resolvent (heig j) (himag ω') ?_
  intro h
  have hre := congrArg Complex.re h
  simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self] at hre
  linarith [hlam j]

/-- **M3 (Convenience wrapper using the eigenrelation `T Pⱼ = λⱼ Pⱼ`, operator-valued)**. -/
theorem kernel_ident_op_of_eigen (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (hc : 0 < c)
    (himag : ∀ ω' : ℝ, (ω' : ℂ) * I ∈ U)
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) {P : ι → E →L[ℂ] E}
    (hsum : rieszP R c₀ r₀ = ∑ j, P j)
    (heig : ∀ j (x : E), ∃ h : P j x ∈ D, T ⟨P j x, h⟩ = (lam j : ℂ) • P j x)
    {K : ℝ → E →L[ℂ] E} (hK : Integrable K)
    (hF : ∀ ω' : ℝ,
      ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • K t = R ((ω' : ℂ) * I)) :
    K =ᵐ[volume] semigroupKernelOp R ω θ c₀ r₀ lam P ∧
    (∀ t : ℝ, 0 < t → ContinuousAt K t →
      K t = semigroup R ω θ t * (1 - rieszP R c₀ r₀)) ∧
    (∀ t : ℝ, t < 0 → ContinuousAt K t →
      K t = -(∑ j, Real.exp (lam j * t) • P j)) := by
  refine kernel_ident_op hS hr₀ hS_circ hspec hc himag hlam hsum (fun j ω' => ?_) hK hF
  refine resolvent_comp_of_eigen hS.resolvent (heig j) (himag ω') ?_
  intro h
  have hre := congrArg Complex.re h
  simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self] at hre
  linarith [hlam j]

/-- **M3 (Equation `uc8:laplaceformula`, vector-valued)**: for every `z ∈ U` with `Re z > -c`
and `z ≠ λⱼ`,
`R z x = ∫_0^∞ e^{-zt} S(t)(1 - Π)x dt + ∑ j, (z - λⱼ)⁻¹ Pⱼ x`. -/
theorem laplace_formula_of_riesz (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U)
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} {P : ι → E →L[ℂ] E}
    (hsum : rieszP R c₀ r₀ = ∑ j, P j)
    (heig : ∀ j (x : E), ∃ h : P j x ∈ D, T ⟨P j x, h⟩ = (lam j : ℂ) • P j x)
    {z : ℂ} (hz : -c < z.re) (hzU : z ∈ U) (hzlam : ∀ j, z ≠ (lam j : ℂ)) (x : E) :
    R z x =
      (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) •
        semigroup R ω θ t ((1 - rieszP R c₀ r₀) x)) +
      ∑ j, (z - (lam j : ℂ))⁻¹ • P j x := by
  rw [laplace_subspace_complex_on_U hS hr₀ hS_circ hspec hz hzU x]
  have hpoles : (∑ j : ι, (z - (lam j : ℂ))⁻¹ • P j x) = R z (rieszP R c₀ r₀ x) := by
    have hterm : ∀ j : ι, (z - (lam j : ℂ))⁻¹ • P j x = R z (P j x) := fun j => by
      have h := congrArg (fun L : E →L[ℂ] E => L x)
        (resolvent_comp_of_eigen hS.resolvent (heig j) hzU (hzlam j))
      exact h.symm
    simp_rw [hterm, ← map_sum, hsum, FunLike.coe_sum, Finset.sum_apply]
  rw [hpoles, ← map_add]
  simp only [sub_apply, one_apply_eq_self, sub_add_cancel]

/-- **M3 (Equation `uc8:laplaceformula`, operator-valued)**: for every `z ∈ U` with `Re z > -c`
and `z ≠ λⱼ`,
`R z = ∫_0^∞ e^{-zt} S(t)(1 - Π) dt + ∑ j, (z - λⱼ)⁻¹ Pⱼ` in `E →L[ℂ] E`. -/
theorem laplace_formula_op_of_riesz (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U)
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} {P : ι → E →L[ℂ] E}
    (hsum : rieszP R c₀ r₀ = ∑ j, P j)
    (heig : ∀ j (x : E), ∃ h : P j x ∈ D, T ⟨P j x, h⟩ = (lam j : ℂ) • P j x)
    {z : ℂ} (hz : -c < z.re) (hzU : z ∈ U) (hzlam : ∀ j, z ≠ (lam j : ℂ)) :
    R z =
      (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) •
        (semigroup R ω θ t * (1 - rieszP R c₀ r₀))) +
      ∑ j, (z - (lam j : ℂ))⁻¹ • P j := by
  have hint_op : IntegrableOn (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) •
      (semigroup R ω θ t * (1 - rieszP R c₀ r₀))) (Ioi 0) := by
    have h0 := (integrable_exp_mul_causalKernelOp hS hr₀ hS_circ hspec (c' := -z.re)
      (by linarith)).integrableOn (s := Ioi 0)
    refine h0.norm.mono' ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) •
          (semigroup R ω θ t * (1 - rieszP R c₀ r₀))) (Ioi 0) := fun t ht =>
        ((Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).neg)).continuousAt.smul
          ((semigroup_hasDerivAt hS ht).continuousAt.mul continuousAt_const)).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [causalKernelOp_pos R ω θ c₀ r₀ ht, norm_smul, norm_smul, Complex.norm_exp,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hre : (-(z * (t : ℂ))).re = -z.re * t := by simp
      rw [hre]
  ext x
  have hcomm := ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).integral_comp_comm hint_op
  rw [add_apply]
  change R z x = ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ)
      (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) •
        (semigroup R ω θ t * (1 - rieszP R c₀ r₀))) +
      (∑ j, (z - (lam j : ℂ))⁻¹ • P j) x
  rw [← hcomm]
  have hL := laplace_formula_of_riesz hS hr₀ hS_circ hspec hsum heig hz hzU hzlam x
  rw [hL]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rfl
  · simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply]

/-- **M3 (Causal exponential kernel transform — `uc8:laplace`, `K_𝒜(t) = K_Q(t) + 1_{t>0} e^{-at} Π`)**:
for any `a_art > 0` and any `v : F`, the causal exponential kernel `t ↦ e^{-a_art * t} • v` on
`t > 0` (`0` on `t ≤ 0`) is integrable, continuous on `t ≠ 0`, and has angular-frequency Fourier
transform `(ω' * I + a_art)⁻¹ • v`. -/
noncomputable def causalExpKernel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (a_art : ℝ) (v : F) (t : ℝ) : F :=
  if 0 < t then Real.exp (-(a_art * t)) • v else 0

lemma fourier_causalExpKernel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {a_art : ℝ} (ha : 0 < a_art) (v : F) (ω' : ℝ) :
    (∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • causalExpKernel a_art v t) =
      ((ω' : ℂ) * I + (a_art : ℂ))⁻¹ • v := by
  have hint_pos : IntegrableOn
      (fun t : ℝ => Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • causalExpKernel a_art v t)
      (Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ => ‖v‖ * Real.exp (-a_art * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul ‖v‖
    refine hdom.mono' ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ => Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) •
          causalExpKernel a_art v t) (Ioi 0) := by
        have h1 : ContinuousOn (fun t : ℝ => Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) •
            (Real.exp (-(a_art * t)) • v)) (Ioi 0) := by
          have hc : Continuous (fun t : ℝ => Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) •
              (Real.exp (-(a_art * t)) • v)) :=
            (Complex.continuous_exp.comp (by fun_prop)).smul
              ((Real.continuous_exp.comp (by fun_prop)).smul continuous_const)
          exact hc.continuousOn
        refine h1.congr fun t ht => ?_
        simp only [causalExpKernel, ht.out, ↓reduceIte]
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [causalExpKernel, ht.out, ↓reduceIte]
      rw [norm_smul, Complex.norm_exp, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hre : (-((ω' : ℂ) * (t : ℂ) * I)).re = 0 := by simp
      rw [hre, Real.exp_zero, one_mul, mul_comm]
      have : -(a_art * t) = -a_art * t := by ring
      rw [this]
  have hint_neg : IntegrableOn
      (fun t : ℝ => Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • causalExpKernel a_art v t)
      (Iic 0) := by
    refine (integrableOn_zero (μ := volume) (s := Iic (0 : ℝ))).congr_fun
      (fun t ht => ?_) measurableSet_Iic
    have hnot : ¬ (0 < t) := not_lt.mpr ht.out
    simp only [causalExpKernel, hnot, ↓reduceIte, smul_zero]
  rw [← intervalIntegral.integral_Iic_add_Ioi hint_neg hint_pos]
  have hzero : (∫ t in Iic (0 : ℝ),
      Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • causalExpKernel a_art v t) = 0 := by
    rw [setIntegral_eq_zero_of_forall_eq_zero]
    intro t ht
    have hnot : ¬ (0 < t) := not_lt.mpr ht.out
    simp only [causalExpKernel, hnot, ↓reduceIte, smul_zero]
  rw [hzero, zero_add]
  have hpos : (∫ t in Ioi (0 : ℝ),
      Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • causalExpKernel a_art v t) =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(((ω' : ℂ) * I + (a_art : ℂ)) * (t : ℂ))) • v := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [causalExpKernel, ht.out, ↓reduceIte]
    rw [← Complex.coe_smul, smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hpos, integral_smul_const]
  have hre : (-((ω' : ℂ) * I + (a_art : ℂ))).re < 0 := by simp [ha]
  have hI : (∫ t in Ioi (0 : ℝ), Complex.exp (-((ω' : ℂ) * I + (a_art : ℂ)) * (t : ℂ))) =
      ((ω' : ℂ) * I + (a_art : ℂ))⁻¹ := by
    rw [integral_exp_mul_complex_Ioi hre 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      neg_div_neg_eq, one_div]
  have hcongr : (∫ t in Ioi (0 : ℝ),
      Complex.exp (-(((ω' : ℂ) * I + (a_art : ℂ)) * (t : ℂ)))) =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-((ω' : ℂ) * I + (a_art : ℂ)) * (t : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    congr 1; ring
  rw [hcongr, hI]

end M3

end ThermoBlowup.KernelIdent
