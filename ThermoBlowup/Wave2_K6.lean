/-
Copyright (c) 2026. All rights reserved.

# Track K, File 6: Mixed Sources, Mixed Reactions, Boosted Observations, and All-Pair Convolutions

This file formalizes six Track K results from `paper.txt` (lines 19904–20935):
1. **Corollary `mixedsourcev4:Mkernel`** (`mixedsourcev4_Mkernel`, `mixedsourcev4_Mkernel_of_ambient`):
   Direct frozen filtering of a nearby complementary modal derivative `M_i(t)`, for both the reduced
   prepared kernel and the full artificial kernel at any allowed filter rate `ϖ ≍ P_s`, `ϖ ≥ 2a_s`.
2. **Theorem `mixedreactv4:theorem`** (`mixedreactv4_cold_hot_deriv_bounds`, `ouMeasure_strip_le`,
   `mixedreactv4_theorem`): Source-specific mixed reaction factorization
   `(𝓛_t - 𝓛_s) M_t = (a_t - a_s) D M_t + (μ_t - μ_s) (M_{t,u}, 0) + C_{r,s} h_{t,s}`
   with `‖h_{t,s}‖_{X_s} ≤ N(a_s) |t - s|` and `‖M_t‖_{X_s²} + ‖D M_t‖_{X_s²} ≤ N(a_s)` on the
   constructed `ColdFamily K K'` (with unconditional 3-region coefficient bounds and strip measure
   decay, taking only the Track C physical envelopes of `M_t` as explicit hypotheses).
3. **Corollary `depthobsv4:filtered`** (`depthobsv4_mulOp_norm_le`, `depthobsv4_kernel_transfer`,
   `depthobsv4_filtered`): Conditional boosted observations `Y_*` / `𝒴_* = Y_* × ℂ²` of the reduced
   and full artificial prepared/burning kernels (`depthobsv4:prepared`, `depthobsv4:burning`) and
   static pinned central columns (`depthobsv4:central`), applying `depthobsv4:kernel` with `H = 3`
   and `ordinarykernelv4:field`.
4. **Theorem `allpairv4:theorem`** (`allpairv4_time_gap`, `allpairv4_absorption`,
   `allpairv4_monomial_abstract`, `allpairv4_monomial_family` [unconditional for `ColdFamily K K'`],
   `allpairv4_theorem`): All-pair frozen convolutions along a slowly varying profile path, including
   separated-pair `P_s^{-J}` bounds (`allpairv4:far`), arbitrary measurable subsets `E ⊆ I`,
   Bochner integrability, and unconditional admissibility of all monomials `P_b^r μ^m a^n`.
5. **Corollary `allpairv4:unnormalized`** (`allpairv4_unnormalized`): All three unnormalized input
   table rows (`M_i`, `DM_i / Dφ̇_i`, `DF_a / DG / Ḟ_a`) plus separated-pair `P_s^{-J}` bounds.
6. **Theorem `modalpairv4:theorem`** (`modalpairv4_nearvelocity`, `modalpairv4_theorem`): The
   external time factor in `(𝓛_t - 𝓛_s) M_i(t)` giving `≤ N_q(a_s) B 𝒜(a_s) / (P_s^p a_s^{q+1})`
   (`modalpairv4:bound`) and separated-pair `P_s^{-J}` bounds.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import ThermoBlowup.AllPair
import ThermoBlowup.ThermalShape
import ThermoBlowup.FixedCutVelocity
import ThermoBlowup.FuelNatural
import ThermoBlowup.Wave2_K1
import ThermoBlowup.Wave2_K2
import ThermoBlowup.Wave2_K3
import ThermoBlowup.Wave2_K4
import ThermoBlowup.Wave2_K5

open Real Complex MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ThermoBlowup.Wave2

open ThermoBlowup.R10

/-! ## Section 1: Corollary `mixedsourcev4:Mkernel` -/

section MixedSourceMKernel

/-- **Corollary `mixedsourcev4:Mkernel`** (*Direct frozen filtering of a complementary modal
derivative*, paper lines 19904–19943):
Given verified frozen filtered prepared kernels `K_prep` (reduced) and `K_prep_full` (full
artificial at any fixed filter rate `ϖ ≍ P_s`, `ϖ ≥ 2a_s`) satisfying the prepared operator moment
and pointwise bounds (`≤ C_mom q / (P_s a_s^q)` and `≤ C_pt / P_s`), acting on a nearby
complementary modal derivative `M : 𝒢` satisfying `‖M‖ ≤ N_M * √P_s` (from Corollary
`mixedsourcev4:unnormalized`), for every `q : ℕ`:
1. `∫ |τ|^q e^{c a_s |τ|} ‖K_prep(τ) M‖_{𝒴_s} dτ ≤ C_mom q * N_M / (√P_s * a_s^q)` and the exact
   same weighted integral bound holds for `K_prep_full(τ) M`.
2. For every `τ ≠ 0`, `|τ| e^{b a_s |τ|} ‖K_prep(τ) M‖_{𝒴_s} ≤ C_pt * N_M / √P_s` (and likewise for
   `K_prep_full(τ) M`). -/
theorem mixedsourcev4_Mkernel
    {𝒢 𝒴 : Type*} [NormedAddCommGroup 𝒢] [NormedSpace ℂ 𝒢]
    [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴]
    {a_s P_s b c N_M C_pt : ℝ} {C_mom : ℕ → ℝ}
    (ha : 0 < a_s) (hP : 0 < P_s) (hNM : 0 ≤ N_M)
    {K_prep K_prep_full : ℝ → 𝒢 →L[ℂ] 𝒴}
    (hK_meas : AEStronglyMeasurable K_prep volume)
    (hKf_meas : AEStronglyMeasurable K_prep_full volume)
    (hK_pt : ∀ τ : ℝ, τ ≠ 0 → |τ| * Real.exp (b * a_s * |τ|) * ‖K_prep τ‖ ≤ C_pt / P_s)
    (hKf_pt : ∀ τ : ℝ, τ ≠ 0 → |τ| * Real.exp (b * a_s * |τ|) * ‖K_prep_full τ‖ ≤ C_pt / P_s)
    (hK_mom_int : ∀ q : ℕ,
      Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c * a_s * |τ|) * ‖K_prep τ‖) volume)
    (hKf_mom_int : ∀ q : ℕ,
      Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c * a_s * |τ|) * ‖K_prep_full τ‖) volume)
    (hK_mom : ∀ q : ℕ,
      ∫ τ : ℝ, |τ| ^ q * Real.exp (c * a_s * |τ|) * ‖K_prep τ‖ ≤ C_mom q / (P_s * a_s ^ q))
    (hKf_mom : ∀ q : ℕ,
      ∫ τ : ℝ, |τ| ^ q * Real.exp (c * a_s * |τ|) * ‖K_prep_full τ‖ ≤ C_mom q / (P_s * a_s ^ q))
    (M : 𝒢) (hM : ‖M‖ ≤ N_M * √P_s) :
    (∀ q : ℕ,
      Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c * a_s * |τ|) * ‖K_prep τ M‖) volume ∧
      Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c * a_s * |τ|) * ‖K_prep_full τ M‖) volume ∧
      ∫ τ : ℝ, |τ| ^ q * Real.exp (c * a_s * |τ|) * ‖K_prep τ M‖ ≤
        C_mom q * N_M / (√P_s * a_s ^ q) ∧
      ∫ τ : ℝ, |τ| ^ q * Real.exp (c * a_s * |τ|) * ‖K_prep_full τ M‖ ≤
        C_mom q * N_M / (√P_s * a_s ^ q)) ∧
    (∀ τ : ℝ, τ ≠ 0 →
      |τ| * Real.exp (b * a_s * |τ|) * ‖K_prep τ M‖ ≤ C_pt * N_M / √P_s ∧
      |τ| * Real.exp (b * a_s * |τ|) * ‖K_prep_full τ M‖ ≤ C_pt * N_M / √P_s) := by
  have hsP : 0 < √P_s := Real.sqrt_pos.mpr hP
  have hsq : √P_s * √P_s = P_s := Real.mul_self_sqrt hP.le
  have haux : ∀ (K : ℝ → 𝒢 →L[ℂ] 𝒴),
      AEStronglyMeasurable K volume →
      (∀ τ : ℝ, τ ≠ 0 → |τ| * Real.exp (b * a_s * |τ|) * ‖K τ‖ ≤ C_pt / P_s) →
      (∀ q : ℕ, Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c * a_s * |τ|) * ‖K τ‖) volume) →
      (∀ q : ℕ, ∫ τ : ℝ, |τ| ^ q * Real.exp (c * a_s * |τ|) * ‖K τ‖ ≤
        C_mom q / (P_s * a_s ^ q)) →
      (∀ q : ℕ,
        Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c * a_s * |τ|) * ‖K τ M‖) volume ∧
        ∫ τ : ℝ, |τ| ^ q * Real.exp (c * a_s * |τ|) * ‖K τ M‖ ≤
          C_mom q * N_M / (√P_s * a_s ^ q)) ∧
      (∀ τ : ℝ, τ ≠ 0 → |τ| * Real.exp (b * a_s * |τ|) * ‖K τ M‖ ≤ C_pt * N_M / √P_s) := by
    intro K hKm hKpt hKi hKb
    have heval : Continuous (fun L : 𝒢 →L[ℂ] 𝒴 => L M) := ContinuousLinearMap.apply ℂ 𝒴 M |>.continuous
    have hKM_m : AEStronglyMeasurable (fun τ : ℝ => K τ M) volume :=
      heval.comp_aestronglyMeasurable hKm
    constructor
    · intro q
      have hw_cont : Continuous (fun τ : ℝ => |τ| ^ q * Real.exp (c * a_s * |τ|)) := by fun_prop
      have hmeas : AEStronglyMeasurable
          (fun τ : ℝ => |τ| ^ q * Real.exp (c * a_s * |τ|) * ‖K τ M‖) volume :=
        hw_cont.aestronglyMeasurable.mul hKM_m.norm
      have hdom : Integrable
          (fun τ : ℝ => (N_M * √P_s) * (|τ| ^ q * Real.exp (c * a_s * |τ|) * ‖K τ‖)) volume :=
        (hKi q).const_mul (N_M * √P_s)
      have hpt : ∀ τ : ℝ, |τ| ^ q * Real.exp (c * a_s * |τ|) * ‖K τ M‖ ≤
          (N_M * √P_s) * (|τ| ^ q * Real.exp (c * a_s * |τ|) * ‖K τ‖) := fun τ => by
        have h1 : ‖K τ M‖ ≤ ‖K τ‖ * (N_M * √P_s) :=
          ((K τ).le_opNorm M).trans (mul_le_mul_of_nonneg_left hM (norm_nonneg _))
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ |τ| ^ q * Real.exp (c * a_s * |τ|))
        linarith
      have hint : Integrable
          (fun τ : ℝ => |τ| ^ q * Real.exp (c * a_s * |τ|) * ‖K τ M‖) volume := by
        refine hdom.mono' hmeas (ae_of_all _ fun τ => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        exact hpt τ
      refine ⟨hint, ?_⟩
      have hmono := integral_mono hint hdom hpt
      rw [integral_const_mul] at hmono
      have hstep : (N_M * √P_s) * (∫ τ : ℝ, |τ| ^ q * Real.exp (c * a_s * |τ|) * ‖K τ‖) ≤
          (N_M * √P_s) * (C_mom q / (P_s * a_s ^ q)) :=
        mul_le_mul_of_nonneg_left (hKb q) (by positivity)
      have heq : (N_M * √P_s) * (C_mom q / (P_s * a_s ^ q)) =
          C_mom q * N_M / (√P_s * a_s ^ q) := by
        have haq : a_s ^ q ≠ 0 := (pow_pos ha q).ne'
        calc (N_M * √P_s) * (C_mom q / (P_s * a_s ^ q))
            = (N_M * √P_s) * (C_mom q / ((√P_s * √P_s) * a_s ^ q)) := by rw [hsq]
          _ = C_mom q * N_M / (√P_s * a_s ^ q) := by field_simp [hsP.ne', haq]
      linarith
    · intro τ hτ
      have h1 : ‖K τ M‖ ≤ ‖K τ‖ * (N_M * √P_s) :=
        ((K τ).le_opNorm M).trans (mul_le_mul_of_nonneg_left hM (norm_nonneg _))
      have h2 : |τ| * Real.exp (b * a_s * |τ|) * ‖K τ M‖ ≤
          (|τ| * Real.exp (b * a_s * |τ|) * ‖K τ‖) * (N_M * √P_s) := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ |τ| * Real.exp (b * a_s * |τ|))
        linarith
      have h3 : (|τ| * Real.exp (b * a_s * |τ|) * ‖K τ‖) * (N_M * √P_s) ≤
          (C_pt / P_s) * (N_M * √P_s) :=
        mul_le_mul_of_nonneg_right (hKpt τ hτ) (by positivity)
      have heq : (C_pt / P_s) * (N_M * √P_s) = C_pt * N_M / √P_s := by
        calc (C_pt / P_s) * (N_M * √P_s)
            = (C_pt / (√P_s * √P_s)) * (N_M * √P_s) := by rw [hsq]
          _ = C_pt * N_M / √P_s := by field_simp [hsP.ne']
      linarith
  have h1 := haux K_prep hK_meas hK_pt hK_mom_int hK_mom
  have h2 := haux K_prep_full hKf_meas hKf_pt hKf_mom_int hKf_mom
  exact ⟨fun q => ⟨(h1.1 q).1, (h2.1 q).1, (h1.1 q).2, (h2.1 q).2⟩,
    fun τ hτ => ⟨h1.2 τ hτ, h2.2 τ hτ⟩⟩

/-- Component-sum form of Corollary `mixedsourcev4:Mkernel`: when the prepared kernel splits into
field and scalar components `(W, k, v)` into `Y × (ℂ × ℂ)` (as in `ordinarykernelv4:theorem` and
`artificialv4:fullkernel`), applying the prepared moment and pointwise bounds to a nearby modal
derivative `M : 𝒢` with `‖M‖ ≤ N_M * √P_s` yields the exact component-sum moment bound
`≤ C_mom q * N_M / (√P_s * a_s^q)` and pointwise bound `≤ C_pt * N_M / √P_s`. -/
theorem mixedsourcev4_Mkernel_components
    {𝒢 Y : Type*}
    [NormedAddCommGroup 𝒢] [NormedSpace ℂ 𝒢]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {a_s P_s b c N_M C_pt : ℝ} {C_mom : ℕ → ℝ}
    (ha : 0 < a_s) (hP : 0 < P_s) (hNM : 0 ≤ N_M)
    {W_K : ℝ → 𝒢 →L[ℂ] Y} {k_K v_K : ℝ → 𝒢 →L[ℂ] ℂ}
    (hW_m : AEStronglyMeasurable W_K volume)
    (hk_m : AEStronglyMeasurable k_K volume)
    (hv_m : AEStronglyMeasurable v_K volume)
    (hpt : ∀ τ : ℝ, τ ≠ 0 →
      |τ| * Real.exp (b * a_s * |τ|) * (‖W_K τ‖ + ‖k_K τ‖ + ‖v_K τ‖) ≤ C_pt / P_s)
    (hmom_int : ∀ q : ℕ,
      Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c * a_s * |τ|) * (‖W_K τ‖ + ‖k_K τ‖ + ‖v_K τ‖)) volume)
    (hmom : ∀ q : ℕ,
      ∫ τ : ℝ, |τ| ^ q * Real.exp (c * a_s * |τ|) * (‖W_K τ‖ + ‖k_K τ‖ + ‖v_K τ‖) ≤
        C_mom q / (P_s * a_s ^ q))
    (M : 𝒢) (hM : ‖M‖ ≤ N_M * √P_s) :
    (∀ q : ℕ,
      Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c * a_s * |τ|) *
        (‖W_K τ M‖ + ‖k_K τ M‖ + ‖v_K τ M‖)) volume ∧
      ∫ τ : ℝ, |τ| ^ q * Real.exp (c * a_s * |τ|) *
          (‖W_K τ M‖ + ‖k_K τ M‖ + ‖v_K τ M‖) ≤
        C_mom q * N_M / (√P_s * a_s ^ q)) ∧
    (∀ τ : ℝ, τ ≠ 0 →
      |τ| * Real.exp (b * a_s * |τ|) * (‖W_K τ M‖ + ‖k_K τ M‖ + ‖v_K τ M‖) ≤
        C_pt * N_M / √P_s) := by
  have hsP : 0 < √P_s := Real.sqrt_pos.mpr hP
  have hsq : √P_s * √P_s = P_s := Real.mul_self_sqrt hP.le
  have hWm : AEStronglyMeasurable (fun τ : ℝ => W_K τ M) volume :=
    (ContinuousLinearMap.apply ℂ Y M).continuous.comp_aestronglyMeasurable hW_m
  have hkm : AEStronglyMeasurable (fun τ : ℝ => k_K τ M) volume :=
    (ContinuousLinearMap.apply ℂ ℂ M).continuous.comp_aestronglyMeasurable hk_m
  have hvm : AEStronglyMeasurable (fun τ : ℝ => v_K τ M) volume :=
    (ContinuousLinearMap.apply ℂ ℂ M).continuous.comp_aestronglyMeasurable hv_m
  have hsum_le : ∀ τ : ℝ,
      ‖W_K τ M‖ + ‖k_K τ M‖ + ‖v_K τ M‖ ≤ (‖W_K τ‖ + ‖k_K τ‖ + ‖v_K τ‖) * (N_M * √P_s) := fun τ => by
    have h1 : ‖W_K τ M‖ ≤ ‖W_K τ‖ * (N_M * √P_s) :=
      ((W_K τ).le_opNorm M).trans (mul_le_mul_of_nonneg_left hM (norm_nonneg _))
    have h2 : ‖k_K τ M‖ ≤ ‖k_K τ‖ * (N_M * √P_s) :=
      ((k_K τ).le_opNorm M).trans (mul_le_mul_of_nonneg_left hM (norm_nonneg _))
    have h3 : ‖v_K τ M‖ ≤ ‖v_K τ‖ * (N_M * √P_s) :=
      ((v_K τ).le_opNorm M).trans (mul_le_mul_of_nonneg_left hM (norm_nonneg _))
    linarith
  constructor
  · intro q
    have hw_cont : Continuous (fun τ : ℝ => |τ| ^ q * Real.exp (c * a_s * |τ|)) := by fun_prop
    have hmeas : AEStronglyMeasurable
        (fun τ : ℝ => |τ| ^ q * Real.exp (c * a_s * |τ|) *
          (‖W_K τ M‖ + ‖k_K τ M‖ + ‖v_K τ M‖)) volume :=
      hw_cont.aestronglyMeasurable.mul ((hWm.norm.add hkm.norm).add hvm.norm)
    have hdom : Integrable (fun τ : ℝ =>
        (N_M * √P_s) * (|τ| ^ q * Real.exp (c * a_s * |τ|) * (‖W_K τ‖ + ‖k_K τ‖ + ‖v_K τ‖))) volume :=
      (hmom_int q).const_mul (N_M * √P_s)
    have hpt_q : ∀ τ : ℝ, |τ| ^ q * Real.exp (c * a_s * |τ|) * (‖W_K τ M‖ + ‖k_K τ M‖ + ‖v_K τ M‖) ≤
        (N_M * √P_s) * (|τ| ^ q * Real.exp (c * a_s * |τ|) * (‖W_K τ‖ + ‖k_K τ‖ + ‖v_K τ‖)) := fun τ => by
      have := mul_le_mul_of_nonneg_left (hsum_le τ)
        (by positivity : (0 : ℝ) ≤ |τ| ^ q * Real.exp (c * a_s * |τ|))
      linarith
    have hint : Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c * a_s * |τ|) *
        (‖W_K τ M‖ + ‖k_K τ M‖ + ‖v_K τ M‖)) volume := by
      refine hdom.mono' hmeas (ae_of_all _ fun τ => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpt_q τ
    refine ⟨hint, ?_⟩
    have hm := integral_mono hint hdom hpt_q
    rw [integral_const_mul] at hm
    have hstep := mul_le_mul_of_nonneg_left (hmom q) (by positivity : (0 : ℝ) ≤ N_M * √P_s)
    have heq : (N_M * √P_s) * (C_mom q / (P_s * a_s ^ q)) =
        C_mom q * N_M / (√P_s * a_s ^ q) := by
      have haq : a_s ^ q ≠ 0 := (pow_pos ha q).ne'
      calc (N_M * √P_s) * (C_mom q / (P_s * a_s ^ q))
          = (N_M * √P_s) * (C_mom q / ((√P_s * √P_s) * a_s ^ q)) := by rw [hsq]
        _ = C_mom q * N_M / (√P_s * a_s ^ q) := by field_simp [hsP.ne', haq]
    linarith
  · intro τ hτ
    have h1 := mul_le_mul_of_nonneg_left (hsum_le τ)
      (by positivity : (0 : ℝ) ≤ |τ| * Real.exp (b * a_s * |τ|))
    have h2 := mul_le_mul_of_nonneg_right (hpt τ hτ) (by positivity : (0 : ℝ) ≤ N_M * √P_s)
    have heq : (C_pt / P_s) * (N_M * √P_s) = C_pt * N_M / √P_s := by
      calc (C_pt / P_s) * (N_M * √P_s)
          = (C_pt / (√P_s * √P_s)) * (N_M * √P_s) := by rw [hsq]
        _ = C_pt * N_M / √P_s := by field_simp [hsP.ne']
    linarith

end MixedSourceMKernel

/-! ## Section 2: Theorem `mixedreactv4:theorem` -/

section MixedReactTheorem

variable {K K' : ℝ → ℝ → ℝ}

/-- Unconditional Gaussian measure bound for the narrow logarithmic strip
`[1 - K₀ log P_s / P_s, 1 + K₀ log P_s / P_s]`:
`∫ x in Icc x_c x_h, exp (-a_s x² / 2) ≤ 4 * exp 1 * K₀ * a_s² / P_s²`
whenever `a_s ≥ 24`, `K₀ > 0`, and `K₀ * log P_s / P_s ≤ 1 / a_s`. -/
lemma ouMeasure_strip_le {as K₀ : ℝ} (has : 24 ≤ as) (hK₀ : 0 < K₀)
    (hstep : K₀ * Real.log (Pstar as) / Pstar as ≤ 1 / as) :
    let Ps := Pstar as
    let xc := 1 - K₀ * Real.log Ps / Ps
    let xh := 1 + K₀ * Real.log Ps / Ps
    ∫ x in Icc xc xh, Real.exp (-(as * x ^ 2 / 2)) ≤
      32 * Real.exp 1 * K₀ * as ^ 2 / Ps ^ 2 := by
  intro Ps xc xh
  have has0 : 0 < as := by linarith
  have hPs0 : 0 < Ps := Pstar_pos has0
  have hP_up : Ps ≤ 4 * √as * Real.exp (as / 2) := (Pstar_bounds (by linarith)).2
  have hlogPs_pos : 0 < Real.log Ps := by
    apply Real.log_pos
    have h1 : √as * Real.exp (as / 2) ≤ Ps := (Pstar_bounds (by linarith)).1
    have h2 : 1 ≤ √as := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    have h3 : 2 ≤ Real.exp (as / 2) := by linarith [Real.add_one_le_exp (as / 2)]
    nlinarith
  have hlogPs_le : Real.log Ps ≤ as := log_Pstar_le has
  have hxc_ge : 1 - 1 / as ≤ xc := by linarith
  have hxc_nonneg : 0 ≤ xc := by
    have : 1 / as ≤ 1 := by rw [div_le_one has0]; linarith
    linarith
  have hxc_le_xh : xc ≤ xh := by
    have : 0 ≤ K₀ * Real.log Ps / Ps := by positivity
    linarith
  have hxc_sq : 1 - 2 / as ≤ xc ^ 2 := by
    have h1a : 1 / as ≤ 1 := (div_le_one has0).mpr (by linarith)
    have h1 : (1 - 1 / as) ^ 2 ≤ xc ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr h1a) hxc_ge 2
    have h2 : (1 - 1 / as) ^ 2 = 1 - 2 / as + (1 / as) ^ 2 := by ring
    linarith [sq_nonneg (1 / as)]
  have hexp_pt : ∀ x ∈ Icc xc xh,
      Real.exp (-(as * x ^ 2 / 2)) ≤ Real.exp 1 * Real.exp (-(as / 2)) := by
    intro x hx
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hxsq : xc ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hxc_nonneg hx.1 2
    have hmul : as * (1 - 2 / as) ≤ as * x ^ 2 :=
      mul_le_mul_of_nonneg_left (hxc_sq.trans hxsq) has0.le
    have hsimp : as * (1 - 2 / as) = as - 2 := by field_simp [has0.ne']
    linarith
  have hexp_inv : Real.exp (-(as / 2)) ≤ 4 * √as / Ps := by
    rw [le_div_iff₀ hPs0, Real.exp_neg]
    have h1 : Ps * (Real.exp (as / 2))⁻¹ ≤ (4 * √as * Real.exp (as / 2)) * (Real.exp (as / 2))⁻¹ :=
      mul_le_mul_of_nonneg_right hP_up (inv_nonneg.mpr (Real.exp_pos _).le)
    rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one] at h1
    linarith
  have hint_l : IntegrableOn (fun x : ℝ => Real.exp (-(as * x ^ 2 / 2))) (Icc xc xh) volume :=
    (by fun_prop : Continuous fun x : ℝ => Real.exp (-(as * x ^ 2 / 2))).continuousOn.integrableOn_Icc
  have hint_r : IntegrableOn (fun _ : ℝ => Real.exp 1 * Real.exp (-(as / 2))) (Icc xc xh) volume :=
    continuousOn_const.integrableOn_Icc
  have hmono := setIntegral_mono_on hint_l hint_r measurableSet_Icc hexp_pt
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hxc_le_xh] at hmono
  have hlen : xh - xc = 2 * K₀ * Real.log Ps / Ps := by
    show (1 + K₀ * Real.log Ps / Ps) - (1 - K₀ * Real.log Ps / Ps) = _; ring
  rw [hlen] at hmono
  have hsq_le : √as ≤ as := by
    rw [Real.sqrt_le_left has0.le]
    nlinarith
  calc ∫ x in Icc xc xh, Real.exp (-(as * x ^ 2 / 2))
      ≤ (2 * K₀ * Real.log Ps / Ps) * (Real.exp 1 * Real.exp (-(as / 2))) := hmono
    _ ≤ (2 * K₀ * as / Ps) * (Real.exp 1 * (4 * as / Ps)) := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogPs_le (by positivity)) hPs0.le
        · refine mul_le_mul_of_nonneg_left (hexp_inv.trans ?_) (Real.exp_pos _).le
          exact div_le_div_of_nonneg_right (by linarith) hPs0.le
    _ = 8 * Real.exp 1 * K₀ * as ^ 2 / Ps ^ 2 := by ring
    _ ≤ 32 * Real.exp 1 * K₀ * as ^ 2 / Ps ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg Ps)
        have : 0 ≤ Real.exp 1 * K₀ * as ^ 2 := by positivity
        linarith

/-- Uniform polynomial Gaussian moment bound on `(0, ∞)` for `a ≥ 1`:
`∫ x in Ioi 0, (1 + x)^k * exp (-a x^2 / 2) ≤ C_k` for a concrete positive constant `C_k`
independent of `a ≥ 1`. -/
lemma gaussian_poly_moment_uniform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 1 ≤ a →
      IntegrableOn (fun x : ℝ => (1 + x) ^ k * Real.exp (-(a * x ^ 2) / 2)) (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), (1 + x) ^ k * Real.exp (-(a * x ^ 2) / 2) ≤ C := by
  have hint1 : IntegrableOn (fun x : ℝ => (1 + x) ^ k * Real.exp (-(x ^ 2) / 2)) (Ioi 0) volume := by
    have hdom : IntegrableOn (fun x : ℝ =>
        (2 ^ k * (1 + (4 : ℝ) ^ k * (k.factorial : ℝ))) * Real.exp (-(x ^ 2 / 4))) (Ioi 0) volume := by
      have hg := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).integrableOn (s := Ioi 0)
      refine IntegrableOn.congr_fun
        (hg.const_mul (2 ^ k * (1 + (4 : ℝ) ^ k * (k.factorial : ℝ)))) (fun x _ => ?_) measurableSet_Ioi
      congr 2; ring
    refine hdom.mono'
      ((by fun_prop : Continuous fun x : ℝ => (1 + x) ^ k * Real.exp (-(x ^ 2) / 2)).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_))
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow : (1 + x) ^ k ≤ 2 ^ k * (1 + x ^ k) := by
      rcases le_total x 1 with h1 | h1
      · have : (1 + x) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
        nlinarith [pow_nonneg hx0 k, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
      · have h1x : 1 + x ≤ 2 * x := by linarith
        have h2 : (1 + x) ^ k ≤ (2 * x) ^ k := pow_le_pow_left₀ (by linarith) h1x k
        rw [mul_pow] at h2
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
    have hxk : x ^ k * Real.exp (-(x ^ 2 / 4)) ≤ 4 ^ k * (k.factorial : ℝ) := by
      rcases le_total x 1 with h1 | h1
      · have h1' : x ^ k ≤ 1 := pow_le_one₀ hx0 h1
        have h2' : Real.exp (-(x ^ 2 / 4)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        have h3' : (1 : ℝ) ≤ 4 ^ k * (k.factorial : ℝ) := by
          have : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
          have : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
          nlinarith
        have h12 : x ^ k * Real.exp (-(x ^ 2 / 4)) ≤ 1 :=
          (mul_le_mul_of_nonneg_right h1' (Real.exp_pos _).le).trans (by linarith)
        exact h12.trans h3'
      · have hxsq : x ≤ x ^ 2 := by nlinarith
        have hpe := pow_exp_le_factorial hx0 (by norm_num : (0 : ℝ) < 1 / 4) k
        have he2 : Real.exp (-(x ^ 2 / 4)) ≤ Real.exp (-(1 / 4 * x)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hdiv : (k.factorial : ℝ) / (1 / 4 : ℝ) ^ k = 4 ^ k * (k.factorial : ℝ) := by
          rw [one_div, inv_pow, div_inv_eq_mul]; ring
        calc x ^ k * Real.exp (-(x ^ 2 / 4))
            ≤ x ^ k * Real.exp (-(1 / 4 * x)) :=
              mul_le_mul_of_nonneg_left he2 (pow_nonneg hx0 k)
          _ ≤ (k.factorial : ℝ) / (1 / 4 : ℝ) ^ k := hpe
          _ = 4 ^ k * (k.factorial : ℝ) := hdiv
    have hexp_split : Real.exp (-(x ^ 2) / 2) =
        Real.exp (-(x ^ 2 / 4)) * Real.exp (-(x ^ 2 / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he1 : Real.exp (-(x ^ 2 / 4)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc (1 + x) ^ k * Real.exp (-(x ^ 2) / 2)
        ≤ 2 ^ k * (1 + x ^ k) * (Real.exp (-(x ^ 2 / 4)) * Real.exp (-(x ^ 2 / 4))) := by
          rw [hexp_split]
          exact mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = 2 ^ k * (Real.exp (-(x ^ 2 / 4)) + x ^ k * Real.exp (-(x ^ 2 / 4))) *
            Real.exp (-(x ^ 2 / 4)) := by ring
      _ ≤ 2 ^ k * (1 + 4 ^ k * (k.factorial : ℝ)) * Real.exp (-(x ^ 2 / 4)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left (add_le_add he1 hxk) (by positivity)
  refine ⟨(∫ x in Ioi (0 : ℝ), (1 + x) ^ k * Real.exp (-(x ^ 2) / 2)) + 1, ?_, fun a ha => ?_⟩
  · have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), (1 + x) ^ k * Real.exp (-(x ^ 2) / 2) :=
      setIntegral_nonneg measurableSet_Ioi fun x hx => by have : 0 ≤ x := le_of_lt hx; positivity
    linarith
  · have hinta : IntegrableOn (fun x : ℝ => (1 + x) ^ k * Real.exp (-(a * x ^ 2) / 2))
        (Ioi 0) volume := by
      refine hint1.mono'
        ((by fun_prop : Continuous fun x : ℝ =>
            (1 + x) ^ k * Real.exp (-(a * x ^ 2) / 2)).aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_))
      have hx0 : 0 ≤ x := le_of_lt hx
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])) (by positivity)
    exact ⟨hinta, (gaussian_moment_monotone ha k hint1).trans (by linarith)⟩

/-- Cold-interval (`x ≤ 1 - (24/θ) log P_s / P_s`) sharpened step bound for both `Ė_r / √E_s`
and `(Ef)̇_r / √E_s`, yielding `P_s^{-1}` decay (enough to absorb `|M_t| ≤ N √P_s`). -/
private lemma deriv_cold_sharp_steps {as Pr Er Esx wd_scaled fr θ x : ℝ}
    (has : 50000 ≤ as) (hPs : 10 ^ 8 ≤ Pstar as) (hPr0 : 0 < Pr) (hPr_le : Pr ≤ 2 * Pstar as)
    (hEr0 : 0 ≤ Er) (hEs0 : 0 < Esx) (hfr0 : 0 < fr) (hθ0 : 0 < θ) (hx0 : 0 ≤ x)
    (hxc : x ≤ 1 - (24 / θ) * Real.log (Pstar as) / Pstar as)
    (hKc_step : (24 / θ) * Real.log (Pstar as) / Pstar as ≤ 1 / as)
    (hwd : |wd_scaled| ≤ 10200 * (1 + |innerC0 + Pr * (x - 1)|))
    (hfr_le : fr ≤ 4 * Pstar as)
    (hTH_c : x ≤ 1 → Er ≤ 4 * 10 ^ 6 * Pstar as * Real.exp (-(θ * depth as 1 x)) * √Esx) :
    |(Er / √Esx) * wd_scaled| ≤
      (4 * 10 ^ 6 * 10200 * 8 * (1 + 2 / θ)) * as * Pstar as ^ (-(1 : ℝ)) ∧
    (Er / √Esx) * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|)) ≤
      (4 * 10 ^ 6 * 4 * 10200 * 8 * (1 + 2 / θ)) * as * Pstar as ^ (-(1 : ℝ)) := by
  set Ps := Pstar as
  have hPs0 : 0 < Ps := by linarith
  have hPs1 : 1 ≤ Ps := by linarith
  have hlogPs : 0 < Real.log Ps := Real.log_pos (by linarith)
  have hsqEs : 0 < √Esx := Real.sqrt_pos.mpr hEs0
  have hx1 : x ≤ 1 := hxc.trans (by linarith [div_pos (mul_pos (by positivity : 0 < 24 / θ) hlogPs) hPs0])
  have hEr_div : Er / √Esx ≤ 4 * 10 ^ 6 * Ps * Real.exp (-(θ * depth as 1 x)) :=
    (div_le_iff₀ hsqEs).mpr (hTH_c hx1)
  obtain ⟨hdep_min, hdep_lin⟩ := depth_ge_quarter_and_linear (a := as) (by linarith) hx0 hx1
  have hmin0 : 0 ≤ min (1 - x) (1 / as) := le_min (by linarith) (by positivity)
  have hd0 : 0 ≤ depth as 1 x := le_trans (mul_nonneg (by positivity) hmin0) hdep_min
  have hdep_log : (6 / θ) * Real.log Ps ≤ depth as 1 x := by
    have hmin : (24 / θ) * Real.log Ps / Ps ≤ min (1 - x) (1 / as) :=
      le_min (by linarith) hKc_step
    have h1 := mul_le_mul_of_nonneg_left hmin (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * Ps)
    have h2 : (1 / 4 : ℝ) * Ps * ((24 / θ) * Real.log Ps / Ps) = (6 / θ) * Real.log Ps := by
      field_simp; ring
    linarith [hdep_min]
  have hexp_half : Real.exp (-((θ / 2) * depth as 1 x)) ≤ Ps ^ (-(3 : ℝ)) := by
    have h1 : Real.exp (-((θ / 2) * depth as 1 x)) ≤ Real.exp (-(3 * Real.log Ps)) := by
      apply Real.exp_le_exp.mpr
      have h2 := mul_le_mul_of_nonneg_left hdep_log (by positivity : (0 : ℝ) ≤ θ / 2)
      have e : θ / 2 * (6 / θ * Real.log Ps) = 3 * Real.log Ps := by field_simp; ring
      linarith
    refine h1.trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos hPs0]; congr 1; ring
  have hc0 := innerC0_bounds
  have hζ_le : 1 + |innerC0 + Pr * (x - 1)| ≤ 8 * as * (1 + depth as 1 x) := by
    have h1 : |innerC0 + Pr * (x - 1)| ≤ |innerC0| + Pr * (1 - x) := by
      have e : innerC0 + Pr * (x - 1) = innerC0 - Pr * (1 - x) := by ring
      rw [e]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (mul_nonneg hPr0.le (by linarith))])
    have h2 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc0.1], by linarith [hc0.2]⟩
    have h3 : Pr * (1 - x) ≤ 2 * Ps * (1 - x) :=
      mul_le_mul_of_nonneg_right hPr_le (by linarith)
    have h4 : 8 * as * (1 + depth as 1 x) = 8 * as + 8 * as * depth as 1 x := by ring
    linarith [hdep_lin]
  have hexp_split : Real.exp (-(θ * depth as 1 x)) =
      Real.exp (-((θ / 2) * depth as 1 x)) * Real.exp (-((θ / 2) * depth as 1 x)) := by
    rw [← Real.exp_add]; congr 1; ring
  have habs2 := one_add_mul_exp_neg_le (by positivity : 0 < θ / 2) hd0
  have h1θ : 1 + 1 / (θ / 2) = 1 + 2 / θ := by field_simp
  rw [h1θ] at habs2
  have hP_pow2 : Ps * Ps * Ps ^ (-(3 : ℝ)) = Ps ^ (-(1 : ℝ)) := by
    have e : Ps * Ps = Ps ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
    rw [e, ← Real.rpow_add hPs0]; norm_num
  have hP_pow1 : Ps * Ps ^ (-(3 : ℝ)) ≤ Ps ^ (-(1 : ℝ)) := by
    have e : Ps * Ps ^ (-(3 : ℝ)) = Ps ^ (-(2 : ℝ)) := by
      calc Ps * Ps ^ (-(3 : ℝ)) = Ps ^ (1 : ℝ) * Ps ^ (-(3 : ℝ)) := by rw [Real.rpow_one]
        _ = Ps ^ ((1 : ℝ) + -(3 : ℝ)) := (Real.rpow_add hPs0 _ _).symm
        _ = Ps ^ (-(2 : ℝ)) := by norm_num
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
  constructor
  · rw [abs_mul, abs_of_nonneg (div_nonneg hEr0 hsqEs.le)]
    calc (Er / √Esx) * |wd_scaled|
        ≤ (4 * 10 ^ 6 * Ps * Real.exp (-(θ * depth as 1 x))) *
            (10200 * (8 * as * (1 + depth as 1 x))) :=
          mul_le_mul hEr_div (hwd.trans (mul_le_mul_of_nonneg_left hζ_le (by norm_num)))
            (abs_nonneg _) (by positivity)
      _ = 4 * 10 ^ 6 * 10200 * 8 * as *
            ((1 + depth as 1 x) * Real.exp (-((θ / 2) * depth as 1 x))) *
            (Ps * Real.exp (-((θ / 2) * depth as 1 x))) := by
          rw [hexp_split]; ring
      _ ≤ 4 * 10 ^ 6 * 10200 * 8 * as * (1 + 2 / θ) * (Ps * Ps ^ (-(3 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left habs2 (by positivity))
            (mul_le_mul_of_nonneg_left hexp_half hPs0.le) (by positivity) (by positivity)
      _ ≤ 4 * 10 ^ 6 * 10200 * 8 * as * (1 + 2 / θ) * Ps ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hP_pow1 (by positivity)
      _ = (4 * 10 ^ 6 * 10200 * 8 * (1 + 2 / θ)) * as * Ps ^ (-(1 : ℝ)) := by ring
  · calc (Er / √Esx) * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|))
        ≤ (4 * 10 ^ 6 * Ps * Real.exp (-(θ * depth as 1 x))) * (4 * Ps) *
            (10200 * (8 * as * (1 + depth as 1 x))) :=
          mul_le_mul (mul_le_mul hEr_div hfr_le hfr0.le (by positivity))
            (mul_le_mul_of_nonneg_left hζ_le (by norm_num)) (by positivity) (by positivity)
      _ = 4 * 10 ^ 6 * 4 * 10200 * 8 * as *
            ((1 + depth as 1 x) * Real.exp (-((θ / 2) * depth as 1 x))) *
            (Ps * Ps * Real.exp (-((θ / 2) * depth as 1 x))) := by
          rw [hexp_split]; ring
      _ ≤ 4 * 10 ^ 6 * 4 * 10200 * 8 * as * (1 + 2 / θ) * (Ps * Ps * Ps ^ (-(3 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left habs2 (by positivity))
            (mul_le_mul_of_nonneg_left hexp_half (by positivity)) (by positivity) (by positivity)
      _ = (4 * 10 ^ 6 * 4 * 10200 * 8 * (1 + 2 / θ)) * as * Ps ^ (-(1 : ℝ)) := by
          rw [hP_pow2]; ring

set_option maxHeartbeats 2500000 in
/-- Unconditional sharpened 3-region coefficient difference bounds for `ColdFamily K K'` (used in
Theorem `mixedreactv4:theorem`): with the fixed strip cut `K_strip = max (24 / θ) 300`, for all
sufficiently large `β_s = exp s`, `β_t = exp t` with `|a_t - a_s| ≤ 1`:
1. On `[0, x_c]` (`x_c = 1 - K_strip log P_s / P_s`): both `|(E_t - E_s)/√E_s|` and
   `|(F_t - F_s)/√E_s|` are `≤ C * a_s * P_s^{-1} * |t - s|`.
2. On `[x_h, 2]` (`x_h = 1 + K_strip log P_s / P_s`): `|(F_t - F_s)/√E_s| ≤ C * P_s^{-1} * |t - s|`.
3. On `(2, ∞)`: `|(F_t - F_s)/√E_s| ≤ C * P_s^{-3} * (1 + x) * |t - s|`.
4. Everywhere on `ℝ`: `|(E_t - E_s)/√E_s| ≤ C * a_s² * P_s * |t - s|`, and on `x ≤ 2`:
   `|(F_t - F_s)/√E_s| ≤ C * a_s² * P_s * |t - s|`.
5. `K_strip * log P_s / P_s ≤ 1 / a_s` and `24 ≤ a_s`. -/
theorem mixedreactv4_cold_hot_deriv_bounds (hF : ColdFamily K K') :
    let θ : ℝ := Real.exp (-(11 / 20)) - 1 / 2
    let K_strip : ℝ := max (24 / θ) 300
    ∃ C > 0, ∃ β₁ > 0, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ s t : ℝ, β₁ ≤ Real.exp s → β₁ ≤ Real.exp t →
        |(mZero K K' (Real.exp t) ν).2.2.2.1 - (mZero K K' (Real.exp s) ν).2.2.2.1| ≤ 1 →
        let βs := Real.exp s
        let βt := Real.exp t
        let as := (mZero K K' βs ν).2.2.2.1
        let Ps := Pstar as
        let Es := profE K K' βs ν (mZero K K' βs ν)
        let Et := profE K K' βt ν (mZero K K' βt ν)
        let Fs := fun x => Es x * asmF K K' βs ν (mZero K K' βs ν) (max x 0)
        let Ft := fun x => Et x * asmF K K' βt ν (mZero K K' βt ν) (max x 0)
        let xc := 1 - K_strip * Real.log Ps / Ps
        let xh := 1 + K_strip * Real.log Ps / Ps
        24 ≤ as ∧ 1 ≤ Ps ∧ K_strip * Real.log Ps / Ps ≤ 1 / as ∧ xh ≤ 2 ∧
        (∀ x : ℝ, |(Et x - Es x) / √(Es x)| ≤ C * as ^ 2 * Ps * |t - s|) ∧
        (∀ x : ℝ, x ≤ 2 → |(Ft x - Fs x) / √(Es x)| ≤ C * as ^ 2 * Ps * |t - s|) ∧
        (∀ x : ℝ, 0 ≤ x → x ≤ xc →
          |(Et x - Es x) / √(Es x)| ≤ C * as * Ps ^ (-(1 : ℝ)) * |t - s| ∧
          |(Ft x - Fs x) / √(Es x)| ≤ C * as * Ps ^ (-(1 : ℝ)) * |t - s|) ∧
        (∀ x : ℝ, xh ≤ x → x ≤ 2 →
          |(Ft x - Fs x) / √(Es x)| ≤ C * Ps ^ (-(1 : ℝ)) * |t - s|) ∧
        (∀ x : ℝ, 2 < x →
          |(Ft x - Fs x) / √(Es x)| ≤ C * Ps ^ (-(3 : ℝ)) * (1 + x) * |t - s|) := by
  intro θ K_strip
  obtain ⟨Cm, hCm0, βm, hβm0, hMult⟩ := mixedreactv4_multiplier_bounds hF (A := 2) (by norm_num)
  obtain ⟨βS, hTS⟩ := thermal_shapes hF
  obtain ⟨βT, hκ, hTH⟩ := thermal_halfratio hF
  obtain ⟨βP, hPF⟩ := param_functions hF
  obtain ⟨βG, -, hFG⟩ := fixedCut_global hF
  obtain ⟨βH, hHot3⟩ := hot_profile_family hF (B := 3) (by norm_num)
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA_asm⟩ := asm_facts hF
  have hθ0 : 0 < θ := by show 0 < Real.exp (-(11 / 20)) - 1 / 2; linarith
  have hKs_pos : 0 < K_strip := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hKs_24 : 24 / θ ≤ K_strip := le_max_left _ _
  have hKs_300 : 300 ≤ K_strip := le_max_right _ _
  set C1 : ℝ := 4 * 10 ^ 6 * 4 * 10200 * 8 * (1 + 2 / θ)
  set C2 : ℝ := 10 ^ 4 * 24 * 10200 * 5
  set C : ℝ := max (max Cm 100) (max C1 C2)
  have hC0 : 0 < C := lt_of_lt_of_le (by norm_num) ((le_max_right Cm 100).trans (le_max_left _ _))
  set β₁ : ℝ := max (max (max βm βS) (max βT βP))
    (max (max βG βH) (max (max βZ βA) (Real.exp (384 * K_strip + 110))))
  have hβ₁0 : 0 < β₁ := lt_of_lt_of_le (Real.exp_pos _)
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨C, hC0, β₁, hβ₁0, fun ν hν s t hs ht hdiff => ?_⟩
  have hle_m : βm ≤ β₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hle_S : βS ≤ β₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hle_T : βT ≤ β₁ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hle_P : βP ≤ β₁ := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hle_G : βG ≤ β₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hle_H : βH ≤ β₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hle_Z : βZ ≤ β₁ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hle_A : βA ≤ β₁ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hle_cut : Real.exp (384 * K_strip + 110) ≤ β₁ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  set βs := Real.exp s
  set βt := Real.exp t
  set as := (mZero K K' βs ν).2.2.2.1
  set Ps := Pstar as
  set Es := profE K K' βs ν (mZero K K' βs ν)
  set Et := profE K K' βt ν (mZero K K' βt ν)
  set Fs := fun x => Es x * asmF K K' βs ν (mZero K K' βs ν) (max x 0)
  set Ft := fun x => Et x * asmF K K' βt ν (mZero K K' βt ν) (max x 0)
  set xc := 1 - K_strip * Real.log Ps / Ps
  set xh := 1 + K_strip * Real.log Ps / Ps
  obtain ⟨hM1, hM2, hM3⟩ := hMult ν hν s t (hle_m.trans hs) (hle_m.trans ht) hdiff
  obtain ⟨hys, hys0⟩ := hZ βs (hle_Z.trans hs) ν hν
  have Fas := hA_asm βs (hle_A.trans hs) ν hν _ hys hys0
  have has50 : 50000 ≤ as := Fas.ha
  have has0 : 0 < as := by linarith
  have hPs8 : 10 ^ 8 ≤ Ps := Fas.hPb
  have hPs0 : 0 < Ps := by linarith
  have hlogPs_pos : 0 < Real.log Ps := Real.log_pos (by linarith)
  have hlogPs_le_as : Real.log Ps ≤ as := log_Pstar_le (by linarith)
  have has_big : 384 * K_strip + 100 ≤ as := by
    have hlogβs : 384 * K_strip + 110 ≤ Real.log βs := by
      have h := Real.log_le_log (Real.exp_pos _) (hle_cut.trans hs)
      rwa [Real.log_exp] at h
    have hloglog : Real.log (Real.log βs) ≤ Real.log βs - 1 :=
      Real.log_le_sub_one_of_pos (by linarith [Fas.hlog])
    have hab : -(Real.log (Real.log βs) + 7) ≤ as - 2 * Real.log βs := (abs_le.mp Fas.haβ).1
    linarith [Fas.hlog]
  have hKs_step : K_strip * Real.log Ps / Ps ≤ 1 / as := by
    have hP4 : as ^ 4 / 384 ≤ Ps := Pstar_ge_pow4 (by linarith)
    rw [div_le_div_iff₀ hPs0 has0]
    have h1 : K_strip * Real.log Ps * as ≤ K_strip * as ^ 2 := by
      calc K_strip * Real.log Ps * as ≤ K_strip * as * as :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogPs_le_as hKs_pos.le) has0.le
        _ = K_strip * as ^ 2 := by ring
    have h2 : 384 * K_strip ≤ as ^ 2 := by
      have : as ≤ as ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have h3 : K_strip * as ^ 2 ≤ as ^ 4 / 384 := by
      have := mul_le_mul_of_nonneg_right h2 (sq_nonneg as)
      linarith
    linarith
  have hxh_le2 : xh ≤ 2 := by
    have h1 : 1 / as ≤ 1 := by rw [div_le_one has0]; linarith
    linarith
  have hKc_step : (24 / θ) * Real.log Ps / Ps ≤ 1 / as :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKs_24 hlogPs_pos.le) hPs0.le).trans hKs_step
  set lo := min s t
  set hi := max s t
  have hs_mem : s ∈ Icc lo hi := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht_mem : t ∈ Icc lo hi := ⟨min_le_right _ _, le_max_right _ _⟩
  have hβr_ge : ∀ r ∈ Icc lo hi, β₁ ≤ Real.exp r := fun r hr => by
    have hlo : β₁ ≤ Real.exp lo := by
      rcases le_total s t with hst | hts
      · simpa [lo, min_eq_left hst] using hs
      · simpa [lo, min_eq_right hts] using ht
    exact hlo.trans (Real.exp_le_exp.mpr hr.1)
  have hmono_a : StrictMonoOn (fun β => (mZero K K' β ν).2.2.2.1) (Ici βG) := (hFG ν hν).1
  have har_near : ∀ r ∈ Icc lo hi, |(mZero K K' (Real.exp r) ν).2.2.2.1 - as| ≤ 1 := fun r hr => by
    have h1 : βG ≤ Real.exp lo := hle_G.trans (hβr_ge lo ⟨le_rfl, min_le_max⟩)
    have h2 : βG ≤ Real.exp r := hle_G.trans (hβr_ge r hr)
    have h3 : βG ≤ Real.exp hi := hle_G.trans (hβr_ge hi ⟨min_le_max, le_rfl⟩)
    have hlo_le := hmono_a.monotoneOn h1 h2 (Real.exp_le_exp.mpr hr.1)
    have hhi_le := hmono_a.monotoneOn h2 h3 (Real.exp_le_exp.mpr hr.2)
    have hdiff' := abs_le.mp hdiff
    rw [abs_le]
    rcases le_total s t with hst | hts
    · rw [show lo = s from min_eq_left hst] at hlo_le
      rw [show hi = t from max_eq_right hst] at hhi_le
      constructor <;> linarith
    · rw [show lo = t from min_eq_right hts] at hlo_le
      rw [show hi = s from max_eq_left hts] at hhi_le
      constructor <;> linarith
  have hCm_le : Cm ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h100_le : 100 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC1_le : C1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC2_le : C2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨by linarith, by linarith, hKs_step, hxh_le2, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (hM1 x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCm_le (sq_nonneg as)) hPs0.le)
      (abs_nonneg _))
  · intro x hx2
    exact (hM2 x hx2).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCm_le (sq_nonneg as)) hPs0.le)
      (abs_nonneg _))
  · -- Cold region `0 ≤ x ≤ xc`
    intro x hx0 hxc
    have hxc24 : x ≤ 1 - (24 / θ) * Real.log Ps / Ps := by
      have : (24 / θ) * Real.log Ps / Ps ≤ K_strip * Real.log Ps / Ps :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKs_24 hlogPs_pos.le) hPs0.le
      linarith
    have hstep_cold : ∀ r ∈ Icc lo hi,
        ∃ dE dF : ℝ,
          HasDerivAt (fun u => Real.exp (asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x) /
              √(Real.exp (asmW K K' βs ν (mZero K K' βs ν) x))) dE r ∧
          HasDerivAt (fun u => Real.exp (asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x) *
              asmF K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x /
              √(Real.exp (asmW K K' βs ν (mZero K K' βs ν) x))) dF r ∧
          |dE| ≤ C * as * Ps ^ (-(1 : ℝ)) ∧
          |dF| ≤ C * as * Ps ^ (-(1 : ℝ)) := by
      intro r hr
      set βr := Real.exp r
      set yr := mZero K K' βr ν
      set ar := yr.2.2.2.1
      set Pr := Pstar ar
      set Er := Real.exp (asmW K K' βr ν yr x)
      set fr := asmF K K' βr ν yr x
      set Esx := Real.exp (asmW K K' βs ν (mZero K K' βs ν) x)
      have hβr : β₁ ≤ βr := hβr_ge r hr
      have hnear : |ar - as| ≤ 1 := har_near r hr
      obtain ⟨hyr, hyr0⟩ := hZ βr (hle_Z.trans hβr) ν hν
      have Far := hA_asm βr (hle_A.trans hβr) ν hν _ hyr hyr0
      obtain ⟨hPr_le, hTH_c, -⟩ := hTH ν hν βs βr (hle_T.trans hs) (hle_T.trans hβr) hnear
      obtain ⟨wd, -, rd, hwd, -, hrd, hwd_bd, -, hrd_bd⟩ := hPF βr (hle_P.trans hβr) ν hν x hx0
      have hdE : HasDerivAt
          (fun u => Real.exp (asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x))
          (Er * (βr * wd)) r := by
        have h1 : HasDerivAt (fun u => asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x)
            (wd * Real.exp r) r := by
          simpa only [Function.comp_def] using hwd.comp r (Real.hasDerivAt_exp r)
        exact h1.exp.congr_deriv (by
          change Real.exp (asmW K K' βr ν yr x) * (wd * βr) = Er * (βr * wd); ring)
      have hdF : HasDerivAt
          (fun u => Real.exp (asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x) *
              asmF K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x)
          (ν * (βr * rd)) r := by
        have h0 : HasDerivAt
            (fun u => 1 / ν * Real.exp (asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x) *
              asmF K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x)
            (rd * Real.exp r) r := by
          simpa only [Function.comp_def] using hrd.comp r (Real.hasDerivAt_exp r)
        have h1 := h0.const_mul ν
        have hν0 : ν ≠ 0 := by linarith [hν.1]
        have heq : (fun u => ν * (1 / ν * Real.exp (asmW K K' (Real.exp u) ν
              (mZero K K' (Real.exp u) ν) x) *
              asmF K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x)) =
            (fun u => Real.exp (asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x) *
              asmF K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x) := by
          ext u; field_simp [hν0]
        rw [heq] at h1
        exact h1.congr_deriv (by change ν * (rd * βr) = ν * (βr * rd); ring)
      have hx1 : x ≤ 1 := hxc24.trans (by
        have : 0 ≤ (24 / θ) * Real.log Ps / Ps := by positivity
        linarith)
      have hfr_le : fr ≤ 4 * Ps := by
        have hfr1 := (asmF_bounds_from_facts Far).1 x ⟨hx0, hx1⟩
        linarith
      have hwd_bd' : |βr * wd| ≤ 10200 * (1 + |innerC0 + Pr * (x - 1)|) := by
        have hmax : max 0 (-(innerC0 + Pr * (x - 1))) ≤ |innerC0 + Pr * (x - 1)| :=
          max_le (abs_nonneg _) (neg_le_abs _)
        linarith [abs_nonneg (innerC0 + Pr * (x - 1))]
      have hsteps := deriv_cold_sharp_steps has50 hPs8 Far.Pb_pos hPr_le (Real.exp_pos _).le
        (Real.exp_pos _) (Far.fpos x hx0) hθ0 hx0 hxc24 hKc_step hwd_bd' hfr_le
        (fun hx1' => (hTH_c x ⟨hx0, hx1'⟩).2)
      refine ⟨Er * (βr * wd) / √Esx, ν * (βr * rd) / √Esx,
        hdE.div_const _, hdF.div_const _, ?_, ?_⟩
      · have hEeq : Er * (βr * wd) / √Esx = (Er / √Esx) * (βr * wd) := by ring
        rw [hEeq]
        have hC1a : 4 * 10 ^ 6 * 10200 * 8 * (1 + 2 / θ) ≤ C := by
          have : 4 * 10 ^ 6 * 10200 * 8 * (1 + 2 / θ) ≤ C1 := by
            have : 0 ≤ 4 * 10 ^ 6 * 10200 * 8 * (1 + 2 / θ) := by positivity
            show _ ≤ 4 * 10 ^ 6 * 4 * 10200 * 8 * (1 + 2 / θ)
            linarith
          exact this.trans hC1_le
        exact hsteps.1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC1a has0.le) (by positivity))
      · have hν0 : 0 < ν := by linarith [hν.1]
        have hsqEs : 0 < √Esx := Real.sqrt_pos.mpr (Real.exp_pos _)
        have hrd' : |ν * (βr * rd)| ≤ Er * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|)) := by
          rw [abs_mul, abs_of_pos hν0]
          have h1 := mul_le_mul_of_nonneg_left hrd_bd hν0.le
          have h2 : ν * (1 / ν * Er * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|))) =
              Er * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|)) := by field_simp [hν0.ne']
          linarith
        rw [abs_div, abs_of_pos hsqEs]
        calc |ν * (βr * rd)| / √Esx
            ≤ (Er * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|))) / √Esx :=
              div_le_div_of_nonneg_right hrd' hsqEs.le
          _ = (Er / √Esx) * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|)) := by ring
          _ ≤ C1 * as * Ps ^ (-(1 : ℝ)) := hsteps.2
          _ ≤ C * as * Ps ^ (-(1 : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1_le has0.le) (by positivity)
    have hmax : max x 0 = x := max_eq_left hx0
    constructor
    · change |(Real.exp (asmW K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) (max x 0)) -
          Real.exp (asmW K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) (max x 0))) /
          √(Real.exp (asmW K K' βs ν (mZero K K' βs ν) (max x 0)))| ≤
        C * as * Ps ^ (-(1 : ℝ)) * |t - s|
      rw [hmax]
      have hlip := lip_of_local_deriv
        (g := fun u => Real.exp (asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x) /
          √(Real.exp (asmW K K' βs ν (mZero K K' βs ν) x)))
        (lo := lo) (hi := hi) (C := C * as * Ps ^ (-(1 : ℝ)))
        (fun r hr => by obtain ⟨dE, -, hdE, -, hbE, -⟩ := hstep_cold r hr; exact ⟨dE, hdE, hbE⟩)
        hs_mem ht_mem
      simpa only [sub_div] using hlip
    · change |(Real.exp (asmW K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) (max x 0)) *
          asmF K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) (max x 0) -
          Real.exp (asmW K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) (max x 0)) *
          asmF K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) (max x 0)) /
          √(Real.exp (asmW K K' βs ν (mZero K K' βs ν) (max x 0)))| ≤
        C * as * Ps ^ (-(1 : ℝ)) * |t - s|
      rw [hmax]
      have hlip := lip_of_local_deriv
        (g := fun u => Real.exp (asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x) *
          asmF K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x /
          √(Real.exp (asmW K K' βs ν (mZero K K' βs ν) x)))
        (lo := lo) (hi := hi) (C := C * as * Ps ^ (-(1 : ℝ)))
        (fun r hr => by obtain ⟨-, dF, -, hdF, -, hbF⟩ := hstep_cold r hr; exact ⟨dF, hdF, hbF⟩)
        hs_mem ht_mem
      simpa only [sub_div] using hlip
  · -- Hot region `xh ≤ x ≤ 2`
    intro x hxhx hx2
    have hx1 : 1 ≤ x := by
      have : 0 ≤ K_strip * Real.log Ps / Ps := by positivity
      linarith
    have hx0 : 0 ≤ x := by linarith
    have hx300 : 1 + 300 * Real.log Ps / Ps ≤ x := by
      have : 300 * Real.log Ps / Ps ≤ K_strip * Real.log Ps / Ps :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKs_300 hlogPs_pos.le) hPs0.le
      linarith
    have hstep_hot : ∀ r ∈ Icc lo hi,
        ∃ dF : ℝ,
          HasDerivAt (fun u => Real.exp (asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x) *
              asmF K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x /
              √(Real.exp (asmW K K' βs ν (mZero K K' βs ν) x))) dF r ∧
          |dF| ≤ C * Ps ^ (-(1 : ℝ)) := by
      intro r hr
      set βr := Real.exp r
      set yr := mZero K K' βr ν
      set ar := yr.2.2.2.1
      set Pr := Pstar ar
      set Er := Real.exp (asmW K K' βr ν yr x)
      set fr := asmF K K' βr ν yr x
      set Esx := Real.exp (asmW K K' βs ν (mZero K K' βs ν) x)
      have hβr : β₁ ≤ βr := hβr_ge r hr
      have hnear : |ar - as| ≤ 1 := har_near r hr
      have hnear' : |as - ar| ≤ 1 := by rwa [abs_sub_comm]
      obtain ⟨hyr, hyr0⟩ := hZ βr (hle_Z.trans hβr) ν hν
      have Far := hA_asm βr (hle_A.trans hβr) ν hν _ hyr hyr0
      obtain ⟨hPr_le, -, hTH_h⟩ := hTH ν hν βs βr (hle_T.trans hs) (hle_T.trans hβr) hnear
      obtain ⟨hPs_le, -, -⟩ := hTH ν hν βr βs (hle_T.trans hβr) (hle_T.trans hs) hnear'
      obtain ⟨-, -, rd, -, -, hrd, -, -, hrd_bd⟩ := hPF βr (hle_P.trans hβr) ν hν x hx0
      obtain ⟨-, hHot3_x⟩ := hHot3 βr (hle_H.trans hβr) ν hν
      have hdF : HasDerivAt
          (fun u => Real.exp (asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x) *
              asmF K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x)
          (ν * (βr * rd)) r := by
        have h0 : HasDerivAt
            (fun u => 1 / ν * Real.exp (asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x) *
              asmF K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x)
            (rd * Real.exp r) r := by
          simpa only [Function.comp_def] using hrd.comp r (Real.hasDerivAt_exp r)
        have h1 := h0.const_mul ν
        have hν0 : ν ≠ 0 := by linarith [hν.1]
        have heq : (fun u => ν * (1 / ν * Real.exp (asmW K K' (Real.exp u) ν
              (mZero K K' (Real.exp u) ν) x) *
              asmF K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x)) =
            (fun u => Real.exp (asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x) *
              asmF K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x) := by
          ext u; field_simp [hν0]
        rw [heq] at h1
        exact h1.congr_deriv (by change ν * (rd * βr) = ν * (βr * rd); ring)
      have hβr_le_Pr : βr ≤ Pr := by
        have h1 := (abs_le.mp Far.hPβ).1
        have h2 : 50000 * βr ≤ ar * βr := mul_le_mul_of_nonneg_right Far.ha Far.hβ.le
        linarith [Far.hβ]
      have hcut_le : aR βr yr + 20 * 3 * Real.log Pr / Pr ≤ x :=
        (hot_cut_le_xh Far.hβ hPs8 Far.hPb hβr_le_Pr hPr_le hPs_le Far.hηR).trans hx300
      have hfr_hot : fr ≤ 24 * Ps ^ (-(3 : ℝ)) := by
        obtain ⟨hμa_le, hHot3_pt⟩ := hHot3 βr (hle_H.trans hβr) ν hν
        have h1 := (hHot3_pt x hcut_le).1
        have h2 : (1 + x) ^ (mMu K ν ar yr.2.2.1 / ar) ≤ 3 := by
          calc (1 + x) ^ (mMu K ν ar yr.2.2.1 / ar) ≤ (1 + x) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            _ = 1 + x := Real.rpow_one _
            _ ≤ 3 := by linarith
        have h3 : Pr ^ (-(3 : ℝ)) ≤ 8 * Ps ^ (-(3 : ℝ)) := by
          have hPr_ge : Ps / 2 ≤ Pr := by linarith
          have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < Ps / 2) hPr_ge (by norm_num : -(3 : ℝ) ≤ 0)
          have e : (Ps / 2) ^ (-(3 : ℝ)) = 8 * Ps ^ (-(3 : ℝ)) := by
            rw [Real.div_rpow hPs0.le (by norm_num : (0 : ℝ) ≤ 2)]
            have : (2 : ℝ) ^ (-(3 : ℝ)) = 1 / 8 := by
              rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
                Real.rpow_natCast]; norm_num
            rw [this]; ring
          linarith
        calc fr ≤ Pr ^ (-(3 : ℝ)) * (1 + x) ^ (mMu K ν ar yr.2.2.1 / ar) := h1
          _ ≤ (8 * Ps ^ (-(3 : ℝ))) * 3 := mul_le_mul h3 h2 (by positivity) (by positivity)
          _ = 24 * Ps ^ (-(3 : ℝ)) := by ring
      have hν0 : 0 < ν := by linarith [hν.1]
      have hsqEs : 0 < √Esx := Real.sqrt_pos.mpr (Real.exp_pos _)
      have hEr_div : Er / √Esx ≤ 10 ^ 4 * Ps := by
        rw [div_le_iff₀ hsqEs]
        have h2 : 10 ^ 4 * Ps / (1 + x) ≤ 10 ^ 4 * Ps := div_le_self (by positivity) (by linarith)
        exact (hTH_h x hx1).trans (mul_le_mul_of_nonneg_right h2 hsqEs.le)
      have hc0 := innerC0_bounds
      have hζ_le : 1 + |innerC0 + Pr * (x - 1)| ≤ 5 * Ps := by
        have h1 : |innerC0 + Pr * (x - 1)| ≤ |innerC0| + Pr * (x - 1) :=
          (abs_add_le _ _).trans (by
            rw [abs_mul, abs_of_pos Far.Pb_pos, abs_of_nonneg (show 0 ≤ x - 1 by linarith)])
        have h2 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc0.1], by linarith [hc0.2]⟩
        have h3 : Pr * (x - 1) ≤ 2 * Ps := by
          calc Pr * (x - 1) ≤ Pr * 1 := mul_le_mul_of_nonneg_left (by linarith) Far.Pb_pos.le
            _ = Pr := mul_one _
            _ ≤ 2 * Ps := hPr_le
        linarith
      have hP_neg : Ps * Ps ^ (-(3 : ℝ)) * Ps = Ps ^ (-(1 : ℝ)) := by
        have e : Ps * Ps ^ (-(3 : ℝ)) * Ps = Ps ^ (2 : ℝ) * Ps ^ (-(3 : ℝ)) := by
          rw [Real.rpow_two]; ring
        rw [e, ← Real.rpow_add hPs0]; norm_num
      have hrd' : |ν * (βr * rd)| ≤ Er * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|)) := by
        rw [abs_mul, abs_of_pos hν0]
        have h1 := mul_le_mul_of_nonneg_left hrd_bd hν0.le
        have h2 : ν * (1 / ν * Er * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|))) =
            Er * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|)) := by field_simp [hν0.ne']
        linarith
      refine ⟨ν * (βr * rd) / √Esx, hdF.div_const _, ?_⟩
      rw [abs_div, abs_of_pos hsqEs]
      calc |ν * (βr * rd)| / √Esx
          ≤ (Er / √Esx) * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|)) := by
            have := div_le_div_of_nonneg_right hrd' hsqEs.le
            linarith [show (Er * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|))) / √Esx =
              (Er / √Esx) * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|)) by ring]
        _ ≤ (10 ^ 4 * Ps) * (24 * Ps ^ (-(3 : ℝ))) * (10200 * (5 * Ps)) :=
            mul_le_mul (mul_le_mul hEr_div hfr_hot (Far.fpos x hx0).le (by positivity))
              (mul_le_mul_of_nonneg_left hζ_le (by norm_num)) (by positivity) (by positivity)
        _ = C2 * (Ps * Ps ^ (-(3 : ℝ)) * Ps) := by simp only [C2]; ring
        _ = C2 * Ps ^ (-(1 : ℝ)) := by rw [hP_neg]
        _ ≤ C * Ps ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_right hC2_le (by positivity)
    have hmax : max x 0 = x := max_eq_left hx0
    change |(Real.exp (asmW K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) (max x 0)) *
        asmF K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) (max x 0) -
        Real.exp (asmW K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) (max x 0)) *
        asmF K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) (max x 0)) /
        √(Real.exp (asmW K K' βs ν (mZero K K' βs ν) (max x 0)))| ≤
      C * Ps ^ (-(1 : ℝ)) * |t - s|
    rw [hmax]
    have hlip := lip_of_local_deriv
      (g := fun u => Real.exp (asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x) *
        asmF K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x /
        √(Real.exp (asmW K K' βs ν (mZero K K' βs ν) x)))
      (lo := lo) (hi := hi) (C := C * Ps ^ (-(1 : ℝ))) hstep_hot hs_mem ht_mem
    simpa only [sub_div] using hlip
  · -- Remote region `2 < x`
    intro x hx2
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 ≤ x := by linarith
    have hmax : max x 0 = x := max_eq_left hx0
    have hE_low : Ps ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤ Es x := by
      have h1 := ((hTS βs (hle_S.trans hs) ν hν).2.2 x hx1).1
      simpa only [Es, profE, hmax] using h1
    have hsqEs_pos : 0 < √(Es x) := Real.sqrt_pos.mpr (by
      have : 0 < Ps ^ 2 / (10 ^ 4 * (1 + x) ^ 2) := by positivity
      linarith)
    have hsqEs_ge : Ps / (100 * (1 + x)) ≤ √(Es x) := by
      have h1 : √(Ps ^ 2 / (10 ^ 4 * (1 + x) ^ 2)) ≤ √(Es x) := Real.sqrt_le_sqrt hE_low
      have h2 : Ps ^ 2 / (10 ^ 4 * (1 + x) ^ 2) = (Ps / (100 * (1 + x))) ^ 2 := by
        rw [div_pow, mul_pow]; norm_num
      rw [h2, Real.sqrt_sq (by positivity)] at h1
      exact h1
    have hinv_le : 1 / √(Es x) ≤ 100 * (1 + x) / Ps := by
      rw [div_le_div_iff₀ hsqEs_pos hPs0]
      have h1 := mul_le_mul_of_nonneg_left hsqEs_ge (by positivity : (0 : ℝ) ≤ 100 * (1 + x))
      have h2 : 100 * (1 + x) * (Ps / (100 * (1 + x))) = Ps := by
        have : (100 : ℝ) * (1 + x) ≠ 0 := by positivity
        field_simp [this]
      linarith
    have hFdiff := hM3 x hx2
    have hP3 : Ps ^ (-(2 : ℝ)) / Ps = Ps ^ (-(3 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one Ps, ← Real.rpow_add hPs0]; norm_num
    rw [abs_div, abs_of_pos hsqEs_pos]
    calc |Ft x - Fs x| / √(Es x)
        = |Ft x - Fs x| * (1 / √(Es x)) := by ring
      _ ≤ ((1 / 3 : ℝ) * Ps ^ (-(2 : ℝ)) * |t - s|) * (100 * (1 + x) / Ps) :=
          mul_le_mul hFdiff hinv_le (by positivity) (by positivity)
      _ = (100 / 3) * (Ps ^ (-(2 : ℝ)) / Ps) * (1 + x) * |t - s| := by ring
      _ = (100 / 3) * Ps ^ (-(3 : ℝ)) * (1 + x) * |t - s| := by rw [hP3]
      _ ≤ C * Ps ^ (-(3 : ℝ)) * (1 + x) * |t - s| := by
          have : (100 / 3 : ℝ) ≤ C := by linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity))
              (by linarith)) (abs_nonneg _)

/-- Standalone operator identity helper for Theorem `mixedreactv4:theorem`:
if `h_ts ∈ X_s` equals `((E_t - E_s) M_u + (F_t - F_s) M_v) / √E_s` a.e. (with `E_s > 0`
everywhere), then `𝓛_{t;s} M_t - 𝓛_s M_t = (a_t - a_s) D M_t + (μ_t - μ_s) (M_u, 0) + C_{r,s} h_ts`. -/
private lemma mixedreactv4_op_identity {as at' ν : ℝ} (ha_s : 0 < as)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Pr_s Pr_t : CoupledProfile)
    (hEs_pos : ∀ x, 0 < Pr_s.E x)
    (M_t : (ouDomain ha_s).prod (ouDomain ha_s))
    (h_ts : Lp ℂ 2 (ouMeasure as))
    (hh_ae : ∀ᵐ x ∂(ouMeasure as),
      h_ts x =
        (((Pr_t.E x - Pr_s.E x) / √(Pr_s.E x) : ℝ) : ℂ) *
          (M_t : Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as)).1 x +
        (((Pr_t.F x - Pr_s.F x) / √(Pr_s.E x) : ℝ) : ℂ) *
          (M_t : Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as)).2 x) :
    coupledOpFixedSpace ha_s hν1 hν2 Pr_t at' M_t - Pr_s.L ha_s hν1 hν2 M_t =
      ((at' - as : ℝ) : ℂ) • (-dilProd ha_s M_t) +
      ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) •
        ((M_t : Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as)).1,
          (0 : Lp ℂ 2 (ouMeasure as))) +
      burnSource (a := as) ν Pr_s h_ts := by
  have hν0 : 0 < ν := by linarith
  set Mu : Lp ℂ 2 (ouMeasure as) := (M_t : Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as)).1
  set Mv : Lp ℂ 2 (ouMeasure as) := (M_t : Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as)).2
  have hfst_diff :
      (Pr_t.Vm.op Mu - Pr_s.Vm.op Mu) + (Pr_t.Bm.op Mv - Pr_s.Bm.op Mv) =
        ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • Mu + (-(Pr_s.SE.op h_ts)) := by
    apply Lp.ext
    filter_upwards [
      Lp.coeFn_add (Pr_t.Vm.op Mu - Pr_s.Vm.op Mu) (Pr_t.Bm.op Mv - Pr_s.Bm.op Mv),
      Lp.coeFn_sub (Pr_t.Vm.op Mu) (Pr_s.Vm.op Mu),
      Lp.coeFn_sub (Pr_t.Bm.op Mv) (Pr_s.Bm.op Mv),
      Pr_t.Vm.op_ae Mu, Pr_s.Vm.op_ae Mu, Pr_t.Bm.op_ae Mv, Pr_s.Bm.op_ae Mv,
      Lp.coeFn_add (((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • Mu) (-(Pr_s.SE.op h_ts)),
      Lp.coeFn_smul (((Pr_t.μ - Pr_s.μ : ℝ) : ℂ)) Mu,
      Lp.coeFn_neg (Pr_s.SE.op h_ts),
      Pr_s.SE.op_ae h_ts, hh_ae] with x ha1 hs1 hs2 htV hsV htB hsB ha2 hsm hneg hSE hhx
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at ha1 hs1 hs2 ha2 hsm hneg
    rw [ha1, hs1, hs2, htV, hsV, htB, hsB, ha2, hsm, hneg, hSE, hhx]
    have hsq_ne : (√(Pr_s.E x) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (hEs_pos x)).ne'
    change ((Pr_t.μ - Pr_t.E x : ℝ) : ℂ) * Mu x - ((Pr_s.μ - Pr_s.E x : ℝ) : ℂ) * Mu x +
        (((-Pr_t.F x : ℝ) : ℂ) * Mv x - ((-Pr_s.F x : ℝ) : ℂ) * Mv x) =
      ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) * Mu x +
        -((√(Pr_s.E x) : ℂ) * ((((Pr_t.E x - Pr_s.E x) / √(Pr_s.E x) : ℝ) : ℂ) * Mu x +
          (((Pr_t.F x - Pr_s.F x) / √(Pr_s.E x) : ℝ) : ℂ) * Mv x))
    push_cast; field_simp [hsq_ne]; ring
  have hsnd_diff :
      ((Pr_t.Cm hν0).op Mu - (Pr_s.Cm hν0).op Mu) + ((Pr_t.Rm hν0).op Mv - (Pr_s.Rm hν0).op Mv) =
        ((ν : ℂ)⁻¹) • (Pr_s.SE.op h_ts) := by
    apply Lp.ext
    filter_upwards [
      Lp.coeFn_add ((Pr_t.Cm hν0).op Mu - (Pr_s.Cm hν0).op Mu)
        ((Pr_t.Rm hν0).op Mv - (Pr_s.Rm hν0).op Mv),
      Lp.coeFn_sub ((Pr_t.Cm hν0).op Mu) ((Pr_s.Cm hν0).op Mu),
      Lp.coeFn_sub ((Pr_t.Rm hν0).op Mv) ((Pr_s.Rm hν0).op Mv),
      (Pr_t.Cm hν0).op_ae Mu, (Pr_s.Cm hν0).op_ae Mu,
      (Pr_t.Rm hν0).op_ae Mv, (Pr_s.Rm hν0).op_ae Mv,
      Lp.coeFn_smul ((ν : ℂ)⁻¹) (Pr_s.SE.op h_ts),
      Pr_s.SE.op_ae h_ts, hh_ae] with x ha1 hs1 hs2 htC hsC htR hsR hsm hSE hhx
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha1 hs1 hs2 hsm
    rw [ha1, hs1, hs2, htC, hsC, htR, hsR, hsm, hSE, hhx]
    have hsq_ne : (√(Pr_s.E x) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (hEs_pos x)).ne'
    change ((ν⁻¹ * Pr_t.E x : ℝ) : ℂ) * Mu x - ((ν⁻¹ * Pr_s.E x : ℝ) : ℂ) * Mu x +
        (((ν⁻¹ * Pr_t.F x : ℝ) : ℂ) * Mv x - ((ν⁻¹ * Pr_s.F x : ℝ) : ℂ) * Mv x) =
      (ν : ℂ)⁻¹ * ((√(Pr_s.E x) : ℂ) *
        ((((Pr_t.E x - Pr_s.E x) / √(Pr_s.E x) : ℝ) : ℂ) * Mu x +
          (((Pr_t.F x - Pr_s.F x) / √(Pr_s.E x) : ℝ) : ℂ) * Mv x))
    push_cast; field_simp [hsq_ne]
  refine Prod.ext ?_ ?_
  · change (commonOp ha_s hν1 hν2 Pr_t.Vm.f Pr_t.Vm.meas Pr_t.Vm.K0 Pr_t.Vm.bound
        ⟨Mu, (Submodule.mem_prod.mp M_t.2).1⟩ + Pr_t.Bm.op Mv -
        ((at' - as : ℝ) : ℂ) • (dilProd ha_s M_t).1) -
      (commonOp ha_s hν1 hν2 Pr_s.Vm.f Pr_s.Vm.meas Pr_s.Vm.K0 Pr_s.Vm.bound
        ⟨Mu, (Submodule.mem_prod.mp M_t.2).1⟩ + Pr_s.Bm.op Mv) =
      ((at' - as : ℝ) : ℂ) • (-(dilProd ha_s M_t).1) + ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • Mu +
        (-(Pr_s.SE.op h_ts))
    simp only [commonOp]
    change (hermOp ha_s ((lamUnit hν1 hν2 : (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)ˣ) :
            lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
          (ouGen ha_s ⟨Mu, (Submodule.mem_prod.mp M_t.2).1⟩) + Pr_t.Vm.op Mu + Pr_t.Bm.op Mv -
        ((at' - as : ℝ) : ℂ) • (dilProd ha_s M_t).1) -
      (hermOp ha_s ((lamUnit hν1 hν2 : (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)ˣ) :
            lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
          (ouGen ha_s ⟨Mu, (Submodule.mem_prod.mp M_t.2).1⟩) + Pr_s.Vm.op Mu + Pr_s.Bm.op Mv) = _
    have hsub :
        (hermOp ha_s ((lamUnit hν1 hν2 : (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)ˣ) :
            lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
          (ouGen ha_s ⟨Mu, (Submodule.mem_prod.mp M_t.2).1⟩) + Pr_t.Vm.op Mu + Pr_t.Bm.op Mv -
        ((at' - as : ℝ) : ℂ) • (dilProd ha_s M_t).1) -
      (hermOp ha_s ((lamUnit hν1 hν2 : (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)ˣ) :
            lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
          (ouGen ha_s ⟨Mu, (Submodule.mem_prod.mp M_t.2).1⟩) + Pr_s.Vm.op Mu + Pr_s.Bm.op Mv) =
        ((at' - as : ℝ) : ℂ) • (-(dilProd ha_s M_t).1) +
          ((Pr_t.Vm.op Mu - Pr_s.Vm.op Mu) + (Pr_t.Bm.op Mv - Pr_s.Bm.op Mv)) := by
      rw [smul_neg]; abel
    rw [hsub, hfst_diff]; abel
  · change (ouGen ha_s ⟨Mv, (Submodule.mem_prod.mp M_t.2).2⟩ +
        ((Pr_t.Cm hν0).op Mu + (Pr_t.Rm hν0).op Mv) -
        ((at' - as : ℝ) : ℂ) • (dilProd ha_s M_t).2) -
      (ouGen ha_s ⟨Mv, (Submodule.mem_prod.mp M_t.2).2⟩ +
        ((Pr_s.Cm hν0).op Mu + (Pr_s.Rm hν0).op Mv)) =
      ((at' - as : ℝ) : ℂ) • (-(dilProd ha_s M_t).2) +
        ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • (0 : Lp ℂ 2 (ouMeasure as)) +
        ((ν : ℂ)⁻¹) • (Pr_s.SE.op h_ts)
    have hsub :
        (ouGen ha_s ⟨Mv, (Submodule.mem_prod.mp M_t.2).2⟩ +
          ((Pr_t.Cm hν0).op Mu + (Pr_t.Rm hν0).op Mv) -
          ((at' - as : ℝ) : ℂ) • (dilProd ha_s M_t).2) -
        (ouGen ha_s ⟨Mv, (Submodule.mem_prod.mp M_t.2).2⟩ +
          ((Pr_s.Cm hν0).op Mu + (Pr_s.Rm hν0).op Mv)) =
        ((at' - as : ℝ) : ℂ) • (-(dilProd ha_s M_t).2) +
          (((Pr_t.Cm hν0).op Mu - (Pr_s.Cm hν0).op Mu) +
           ((Pr_t.Rm hν0).op Mv - (Pr_s.Rm hν0).op Mv)) := by
      rw [smul_neg]; abel
    rw [hsub, hsnd_diff, smul_zero, add_zero]

private lemma mixedreactv4_h_ts_construct
    {as Ps δ xc xh Cd K_strip G4 H₁ N_M : ℝ}
    (has24 : 24 ≤ as) (hPs1 : 1 ≤ Ps) (hPs_eq : Ps = Pstar as)
    (hH₁ : 1 ≤ H₁) (hCd0 : 0 < Cd) (hKs_pos : 0 < K_strip)
    (hKs_step : K_strip * Real.log Ps / Ps ≤ 1 / as) (hxh2 : xh ≤ 2)
    (hxc_def : xc = 1 - K_strip * Real.log Ps / Ps)
    (hxh_def : xh = 1 + K_strip * Real.log Ps / Ps)
    (hδ0 : 0 ≤ δ) (hNM : 0 ≤ N_M) (hG40 : 0 < G4)
    (hG4_as : IntegrableOn (fun x : ℝ => (1 + x) ^ 4 * Real.exp (-(as * x ^ 2) / 2)) (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * Real.exp (-(as * x ^ 2) / 2) ≤ G4)
    {α β_c : ℝ → ℝ} (hα_m : Measurable α) (hβ_m : Measurable β_c)
    (hE_all : ∀ x, |α x| ≤ Cd * as ^ 2 * Ps * δ)
    (hF_le2 : ∀ x, x ≤ 2 → |β_c x| ≤ Cd * as ^ 2 * Ps * δ)
    (hCold : ∀ x, 0 ≤ x → x ≤ xc →
      |α x| ≤ Cd * as * Ps ^ (-(1 : ℝ)) * δ ∧ |β_c x| ≤ Cd * as * Ps ^ (-(1 : ℝ)) * δ)
    (hHot : ∀ x, xh ≤ x → x ≤ 2 → |β_c x| ≤ Cd * Ps ^ (-(1 : ℝ)) * δ)
    (hRem : ∀ x, 2 < x → |β_c x| ≤ Cd * Ps ^ (-(3 : ℝ)) * (1 + x) * δ)
    (Mu Mv : Lp ℂ 2 (ouMeasure as))
    (hMc : ∀ᵐ x ∂(ouMeasure as), 0 ≤ x → x ≤ xc → ‖Mu x‖ ≤ N_M * √Ps ∧ ‖Mv x‖ ≤ N_M * √Ps)
    (hMm : ∀ᵐ x ∂(ouMeasure as), xc ≤ x → x ≤ xh → ‖Mu x‖ ≤ N_M ∧ ‖Mv x‖ ≤ N_M)
    (hMh : ∀ᵐ x ∂(ouMeasure as), xh ≤ x →
      ‖Mu x‖ ≤ N_M * Ps ^ (-H₁) * (1 + x) ^ ((5 : ℝ) / 4) ∧ ‖Mv x‖ ≤ N_M * (1 + x)) :
    ∃ h_ts : Lp ℂ 2 (ouMeasure as),
      (∀ᵐ x ∂(ouMeasure as), h_ts x = (α x : ℂ) * Mu x + (β_c x : ℂ) * Mv x) ∧
      ‖h_ts‖ ≤ (2 * Cd * √(4 * G4 + 128 * Real.exp 1 * K_strip + 4) + 1) * as ^ 3 * N_M * δ := by
  have has0 : 0 < as := by linarith
  have has1 : 1 ≤ as := by linarith
  have hPs0 : 0 < Ps := by linarith
  set C : ℝ := 2 * Cd * √(4 * G4 + 128 * Real.exp 1 * K_strip + 4) + 1
  set hfun : ℝ → ℂ := fun x => (α x : ℂ) * Mu x + (β_c x : ℂ) * Mv x
  have hfun_m : AEStronglyMeasurable hfun (ouMeasure as) :=
    ((Complex.continuous_ofReal.measurable.comp hα_m).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable Mu)).add
    ((Complex.continuous_ofReal.measurable.comp hβ_m).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable Mv))
  have hpt_ae : ∀ᵐ x ∂(ouMeasure as),
      ‖hfun x‖ ^ 2 ≤
        (2 * Cd * as ^ 2 * N_M * δ) ^ 2 *
          (4 * (1 + x) ^ 4 + (Icc xc xh).indicator (fun _ => 4 * Ps ^ 2) x) := by
    have hpos_ae : ∀ᵐ x ∂(ouMeasure as), 0 < x :=
      ouMeasure_ac' as (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hpos_ae, hMc, hMm, hMh] with x hxpos hc hm hh
    have hx0 : 0 ≤ x := hxpos.le
    have htri : ‖hfun x‖ ≤ |α x| * ‖Mu x‖ + |β_c x| * ‖Mv x‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1x : 1 ≤ 1 + x := by linarith
    have has_le_sq : as ≤ as ^ 2 := le_self_pow₀ has1 (by norm_num)
    by_cases h1 : x ≤ xc
    · obtain ⟨hαc, hβc⟩ := hCold x hx0 h1
      obtain ⟨hMuc, hMvc⟩ := hc hx0 h1
      have hP_half : Ps ^ (-(1 : ℝ)) * √Ps ≤ 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hPs0]
        exact Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
      have hnorm_le : ‖hfun x‖ ≤ 2 * Cd * as ^ 2 * N_M * δ := by
        have hA : |α x| * ‖Mu x‖ ≤ Cd * as ^ 2 * N_M * δ := by
          calc |α x| * ‖Mu x‖
              ≤ (Cd * as * Ps ^ (-(1 : ℝ)) * δ) * (N_M * √Ps) :=
                mul_le_mul hαc hMuc (norm_nonneg _) (by positivity)
            _ = Cd * as * N_M * δ * (Ps ^ (-(1 : ℝ)) * √Ps) := by ring
            _ ≤ Cd * as ^ 2 * N_M * δ * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left has_le_sq hCd0.le) hNM) hδ0)
                  hP_half (by positivity) (by positivity)
            _ = Cd * as ^ 2 * N_M * δ := mul_one _
        have hB : |β_c x| * ‖Mv x‖ ≤ Cd * as ^ 2 * N_M * δ := by
          calc |β_c x| * ‖Mv x‖
              ≤ (Cd * as * Ps ^ (-(1 : ℝ)) * δ) * (N_M * √Ps) :=
                mul_le_mul hβc hMvc (norm_nonneg _) (by positivity)
            _ = Cd * as * N_M * δ * (Ps ^ (-(1 : ℝ)) * √Ps) := by ring
            _ ≤ Cd * as ^ 2 * N_M * δ * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left has_le_sq hCd0.le) hNM) hδ0)
                  hP_half (by positivity) (by positivity)
            _ = Cd * as ^ 2 * N_M * δ := mul_one _
        linarith
      have hsq : ‖hfun x‖ ^ 2 ≤ (2 * Cd * as ^ 2 * N_M * δ) ^ 2 * 1 := by
        rw [mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      have hge1 : 1 ≤ 4 * (1 + x) ^ 4 + (Icc xc xh).indicator (fun _ => 4 * Ps ^ 2) x := by
        have h4 : 1 ≤ (1 + x) ^ 4 := one_le_pow₀ h1x
        have hind : 0 ≤ (Icc xc xh).indicator (fun _ => 4 * Ps ^ 2) x :=
          Set.indicator_nonneg (fun _ _ => by positivity) x
        linarith
      exact hsq.trans (mul_le_mul_of_nonneg_left hge1 (sq_nonneg _))
    · by_cases h2 : x ≤ xh
      · have hx_mem : x ∈ Icc xc xh := ⟨le_of_not_ge h1, h2⟩
        obtain ⟨hMum, hMvm⟩ := hm hx_mem.1 hx_mem.2
        have hαm := hE_all x
        have hβm := hF_le2 x (h2.trans hxh2)
        have hnorm_le : ‖hfun x‖ ≤ (2 * Cd * as ^ 2 * N_M * δ) * Ps := by
          have hA : |α x| * ‖Mu x‖ ≤ Cd * as ^ 2 * Ps * δ * N_M :=
            mul_le_mul hαm hMum (norm_nonneg _) (by positivity)
          have hB : |β_c x| * ‖Mv x‖ ≤ Cd * as ^ 2 * Ps * δ * N_M :=
            mul_le_mul hβm hMvm (norm_nonneg _) (by positivity)
          linarith
        have hsq : ‖hfun x‖ ^ 2 ≤ (2 * Cd * as ^ 2 * N_M * δ) ^ 2 * Ps ^ 2 := by
          calc ‖hfun x‖ ^ 2 ≤ ((2 * Cd * as ^ 2 * N_M * δ) * Ps) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
            _ = (2 * Cd * as ^ 2 * N_M * δ) ^ 2 * Ps ^ 2 := by ring
        rw [Set.indicator_of_mem hx_mem]
        have hge : Ps ^ 2 ≤ 4 * (1 + x) ^ 4 + 4 * Ps ^ 2 := by
          have : 0 ≤ (1 + x) ^ 4 := by positivity
          linarith [sq_nonneg Ps]
        exact hsq.trans (mul_le_mul_of_nonneg_left hge (sq_nonneg _))
      · have hx_xh : xh ≤ x := le_of_not_ge h2
        obtain ⟨hMuh, hMvh⟩ := hh hx_xh
        have hαh := hE_all x
        have hPH1 : Ps * Ps ^ (-H₁) ≤ 1 := by
          calc Ps * Ps ^ (-H₁) = Ps ^ (1 : ℝ) * Ps ^ (-H₁) := by rw [Real.rpow_one]
            _ = Ps ^ ((1 : ℝ) + -H₁) := (Real.rpow_add hPs0 _ _).symm
            _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by linarith)
        have h1x54 : (1 + x) ^ ((5 : ℝ) / 4) ≤ (1 + x) ^ 2 := by
          rw [show (1 + x) ^ 2 = (1 + x) ^ (2 : ℝ) by norm_cast]
          exact Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
        have hA : |α x| * ‖Mu x‖ ≤ Cd * as ^ 2 * N_M * δ * (1 + x) ^ 2 := by
          calc |α x| * ‖Mu x‖
              ≤ (Cd * as ^ 2 * Ps * δ) * (N_M * Ps ^ (-H₁) * (1 + x) ^ ((5 : ℝ) / 4)) :=
                mul_le_mul hαh hMuh (norm_nonneg _) (by positivity)
            _ = Cd * as ^ 2 * N_M * δ * (Ps * Ps ^ (-H₁)) * (1 + x) ^ ((5 : ℝ) / 4) := by ring
            _ ≤ Cd * as ^ 2 * N_M * δ * 1 * (1 + x) ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hPH1 (by positivity)) h1x54
                  (by positivity) (by positivity)
            _ = Cd * as ^ 2 * N_M * δ * (1 + x) ^ 2 := by ring
        have hB : |β_c x| * ‖Mv x‖ ≤ Cd * as ^ 2 * N_M * δ * (1 + x) ^ 2 := by
          rcases le_or_gt x 2 with hx2 | hx2
          · have hβh := hHot x hx_xh hx2
            have hP_le1 : Ps ^ (-(1 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
            have has_ge1 : 1 ≤ as ^ 2 := one_le_pow₀ has1
            have h1x_le : 1 + x ≤ (1 + x) ^ 2 := by nlinarith
            calc |β_c x| * ‖Mv x‖
                ≤ (Cd * Ps ^ (-(1 : ℝ)) * δ) * (N_M * (1 + x)) :=
                  mul_le_mul hβh hMvh (norm_nonneg _) (by positivity)
              _ = Cd * Ps ^ (-(1 : ℝ)) * N_M * δ * (1 + x) := by ring
              _ ≤ Cd * 1 * N_M * δ * (1 + x) ^ 2 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_le1 hCd0.le) hNM) hδ0)
                    h1x_le (by positivity) (by positivity)
              _ ≤ Cd * as ^ 2 * N_M * δ * (1 + x) ^ 2 := by
                  rw [mul_one]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCd0.le has_ge1) hNM) hδ0)
                    (sq_nonneg _)
          · have hβr := hRem x hx2
            have hP_le1 : Ps ^ (-(3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
            have has_ge1 : 1 ≤ as ^ 2 := one_le_pow₀ has1
            calc |β_c x| * ‖Mv x‖
                ≤ (Cd * Ps ^ (-(3 : ℝ)) * (1 + x) * δ) * (N_M * (1 + x)) :=
                  mul_le_mul hβr hMvh (norm_nonneg _) (by positivity)
              _ = Cd * Ps ^ (-(3 : ℝ)) * N_M * δ * (1 + x) ^ 2 := by ring
              _ ≤ Cd * 1 * N_M * δ * (1 + x) ^ 2 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_le1 hCd0.le) hNM) hδ0)
                    (sq_nonneg _)
              _ ≤ Cd * as ^ 2 * N_M * δ * (1 + x) ^ 2 := by
                  rw [mul_one]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCd0.le has_ge1) hNM) hδ0)
                    (sq_nonneg _)
        have hnorm_le : ‖hfun x‖ ≤ (2 * Cd * as ^ 2 * N_M * δ) * (1 + x) ^ 2 := by linarith
        have hsq : ‖hfun x‖ ^ 2 ≤ (2 * Cd * as ^ 2 * N_M * δ) ^ 2 * (1 + x) ^ 4 := by
          calc ‖hfun x‖ ^ 2 ≤ ((2 * Cd * as ^ 2 * N_M * δ) * (1 + x) ^ 2) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
            _ = (2 * Cd * as ^ 2 * N_M * δ) ^ 2 * (1 + x) ^ 4 := by ring
        have hind : 0 ≤ (Icc xc xh).indicator (fun _ => 4 * Ps ^ 2) x :=
          Set.indicator_nonneg (fun _ _ => by positivity) x
        have hge : (1 + x) ^ 4 ≤ 4 * (1 + x) ^ 4 + (Icc xc xh).indicator (fun _ => 4 * Ps ^ 2) x := by
          have : 0 ≤ (1 + x) ^ 4 := by positivity
          linarith
        exact hsq.trans (mul_le_mul_of_nonneg_left hge (sq_nonneg _))
  have hstrip_int : Integrable (fun x : ℝ => (Icc xc xh).indicator (fun _ => 4 * Ps ^ 2) x) (ouMeasure as) := by
    rw [ouMeasure, integrable_withDensity_iff (measurable_ouDensity as) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hcont : ContinuousOn (fun x : ℝ => 4 * Ps ^ 2 * Real.exp (-(as * x ^ 2 / 2))) (Icc xc xh) :=
      (by fun_prop : Continuous fun x : ℝ => 4 * Ps ^ 2 * Real.exp (-(as * x ^ 2 / 2))).continuousOn
    have hi : IntegrableOn (fun x : ℝ => 4 * Ps ^ 2 * Real.exp (-(as * x ^ 2 / 2))) (Icc xc xh) volume :=
      hcont.integrableOn_Icc
    have hi' : IntegrableOn (fun x : ℝ => (Icc xc xh).indicator (fun _ => 4 * Ps ^ 2) x *
        Real.exp (-(as * x ^ 2 / 2))) (Ioi 0) volume := by
      have h1 : Integrable (fun x : ℝ => (Icc xc xh).indicator
          (fun y => 4 * Ps ^ 2 * Real.exp (-(as * y ^ 2 / 2))) x) volume :=
        (integrable_indicator_iff measurableSet_Icc).mpr hi
      refine h1.integrableOn.congr_fun (fun x _ => ?_) measurableSet_Ioi
      by_cases hx : x ∈ Icc xc xh
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    refine hi'.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [ouW, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
  have hpoly_int : Integrable (fun x : ℝ => 4 * (1 + x) ^ 4) (ouMeasure as) := by
    rw [ouMeasure, integrable_withDensity_iff (measurable_ouDensity as) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine IntegrableOn.congr_fun (hG4_as.1.const_mul 4) (fun x _ => ?_) measurableSet_Ioi
    simp only [ouW, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    have e : -(as * x ^ 2) / 2 = -(as * x ^ 2 / 2) := by ring
    rw [e]; ring
  set K_dom : ℝ := (2 * Cd * as ^ 2 * N_M * δ) ^ 2
  have hdom_int : Integrable (fun x : ℝ =>
      K_dom * (4 * (1 + x) ^ 4 + (Icc xc xh).indicator (fun _ => 4 * Ps ^ 2) x)) (ouMeasure as) :=
    (hpoly_int.add hstrip_int).const_mul K_dom
  have hnorm_sq_int : Integrable (fun x : ℝ => ‖hfun x‖ ^ 2) (ouMeasure as) := by
    refine hdom_int.mono' (hfun_m.norm.pow 2) ?_
    filter_upwards [hpt_ae] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  have hmemLp : MemLp hfun 2 (ouMeasure as) :=
    (memLp_two_iff_integrable_sq_norm hfun_m).mpr hnorm_sq_int
  set h_ts : Lp ℂ 2 (ouMeasure as) := hmemLp.toLp hfun
  have hh_ae : ∀ᵐ x ∂(ouMeasure as), h_ts x = hfun x := hmemLp.coeFn_toLp
  have hpoly_val : ∫ x, 4 * (1 + x) ^ 4 ∂(ouMeasure as) ≤ 4 * G4 := by
    rw [integral_ouMeasure]
    have heq : ∫ x in Ioi (0 : ℝ), ouW as x • (4 * (1 + x) ^ 4) =
        4 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * Real.exp (-(as * x ^ 2) / 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [ouW, smul_eq_mul]
      have e : -(as * x ^ 2) / 2 = -(as * x ^ 2 / 2) := by ring
      rw [e]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hG4_as.2 (by norm_num)
  have hstrip_val : ∫ x, (Icc xc xh).indicator (fun _ => 4 * Ps ^ 2) x ∂(ouMeasure as) ≤
      128 * Real.exp 1 * K_strip * as ^ 2 := by
    rw [integral_ouMeasure]
    have hxc_pos : 0 < xc := by
      have h1 : 1 / as ≤ 1 / 24 := by
        rw [div_le_div_iff₀ has0 (by norm_num)]; linarith
      linarith
    have hsub : Icc xc xh ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hxc_pos hx.1
    have heq : ∫ x in Ioi (0 : ℝ),
        ouW as x • (Icc xc xh).indicator (fun _ => 4 * Ps ^ 2) x =
        4 * Ps ^ 2 * ∫ x in Icc xc xh, Real.exp (-(as * x ^ 2 / 2)) := by
      rw [← integral_const_mul, ← integral_indicator measurableSet_Icc,
        ← integral_indicator measurableSet_Ioi]
      congr 1; ext x
      by_cases hx : x ∈ Icc xc xh
      · rw [Set.indicator_of_mem (hsub hx), Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        simp only [ouW, smul_eq_mul]; ring
      · by_cases hx0 : x ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hx0, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx,
            smul_zero]
        · rw [Set.indicator_of_notMem hx0, Set.indicator_of_notMem hx]
    rw [heq, hxc_def, hxh_def, hPs_eq]
    have hst := ouMeasure_strip_le has24 hKs_pos (by rwa [← hPs_eq])
    calc 4 * Pstar as ^ 2 * ∫ x in Icc (1 - K_strip * Real.log (Pstar as) / Pstar as)
            (1 + K_strip * Real.log (Pstar as) / Pstar as), Real.exp (-(as * x ^ 2 / 2))
        ≤ 4 * Pstar as ^ 2 * (32 * Real.exp 1 * K_strip * as ^ 2 / Pstar as ^ 2) :=
          mul_le_mul_of_nonneg_left hst (by positivity)
      _ = 128 * Real.exp 1 * K_strip * as ^ 2 := by
          have hPs_ne : Pstar as ≠ 0 := (by rwa [← hPs_eq] : 0 < Pstar as).ne'
          field_simp [hPs_ne]; ring
  have hnorm_hts : ‖h_ts‖ ≤ C * as ^ 3 * N_M * δ := by
    have hsq_eq : ‖h_ts‖ ^ 2 = ∫ x, ‖hfun x‖ ^ 2 ∂(ouMeasure as) := by
      rw [norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hh_ae] with x hx
      rw [hx]
    have hint_le : ∫ x, ‖hfun x‖ ^ 2 ∂(ouMeasure as) ≤
        K_dom * (4 * G4 + 128 * Real.exp 1 * K_strip * as ^ 2) := by
      have h1 := integral_mono_ae hnorm_sq_int hdom_int hpt_ae
      rw [integral_const_mul, integral_add hpoly_int hstrip_int] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hpoly_val hstrip_val) (sq_nonneg _))
    have hfactor : 4 * G4 + 128 * Real.exp 1 * K_strip * as ^ 2 ≤
        (4 * G4 + 128 * Real.exp 1 * K_strip + 4) * as ^ 2 := by
      have has2 : 1 ≤ as ^ 2 := one_le_pow₀ has1
      nlinarith
    have hsq_le : ‖h_ts‖ ^ 2 ≤ (C * as ^ 3 * N_M * δ) ^ 2 := by
      rw [hsq_eq]
      calc ∫ x, ‖hfun x‖ ^ 2 ∂(ouMeasure as)
          ≤ K_dom * ((4 * G4 + 128 * Real.exp 1 * K_strip + 4) * as ^ 2) :=
            hint_le.trans (mul_le_mul_of_nonneg_left hfactor (sq_nonneg _))
        _ = (2 * Cd * √(4 * G4 + 128 * Real.exp 1 * K_strip + 4) * as ^ 3 * N_M * δ) ^ 2 := by
            simp only [K_dom, mul_pow,
              Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 * G4 + 128 * Real.exp 1 * K_strip + 4)]
            ring
        _ ≤ (C * as ^ 3 * N_M * δ) ^ 2 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            have hleC : 2 * Cd * √(4 * G4 + 128 * Real.exp 1 * K_strip + 4) ≤ C := by
              simp only [C]; linarith
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hleC (by positivity)) hNM) hδ0
    exact le_of_sq_le_sq hsq_le (by positivity)
  exact ⟨h_ts, hh_ae, hnorm_hts⟩

private lemma mixedreactv4_pt_identity {ν as at' μs μt Es Et Fs Ft : ℝ}
    (hν : ν ≠ 0) (hEs : 0 < Es) (x u v u' v' u'' v'' : ℂ) :
    let hpt : ℂ := (((Et - Es) / √Es : ℝ) : ℂ) * u + (((Ft - Fs) / √Es : ℝ) : ℂ) * v
    ((ν : ℂ) * u'' - (at' : ℂ) * (x : ℂ) * u' + ((μt - Et : ℝ) : ℂ) * u - (Ft : ℂ) * v) -
      ((ν : ℂ) * u'' - (as : ℂ) * (x : ℂ) * u' + ((μs - Es : ℝ) : ℂ) * u - (Fs : ℂ) * v) =
      ((at' - as : ℝ) : ℂ) * (-(x : ℂ) * u') + ((μt - μs : ℝ) : ℂ) * u + (-(√Es : ℂ) * hpt) ∧
    (v'' - (at' : ℂ) * (x : ℂ) * v' + ((Et / ν : ℝ) : ℂ) * u + ((Ft / ν : ℝ) : ℂ) * v) -
      (v'' - (as : ℂ) * (x : ℂ) * v' + ((Es / ν : ℝ) : ℂ) * u + ((Fs / ν : ℝ) : ℂ) * v) =
      ((at' - as : ℝ) : ℂ) * (-(x : ℂ) * v') + (((1 / ν) * √Es : ℝ) : ℂ) * hpt := by
  have hsq_ne : (√Es : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hEs).ne'
  have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  constructor <;> (push_cast; field_simp [hsq_ne, hνc]; ring)

/-- **Theorem `mixedreactv4:theorem`** (*Source-specific mixed reaction factorization*, paper lines
20064–20208):
For the constructed family `hF : ColdFamily K K'` and any fixed hot-fuel exponent `H₁ ≥ 1`, there
exist `β₁ > 0` and constants `C, C_n > 0` such that for every `ν ∈ [1/2, 1]`, every pair of
logarithmic parameters `s, t` with `exp s ≥ β₁`, `exp t ≥ β₁`, and `|a_t - a_s| ≤ 1`
(`δ = |t - s|`), and every physical modal column `M_t = (M_u, M_v) ∈ (ouDomain ha_s).prod (ouDomain ha_s)`
satisfying the Track C physical envelopes (`|M_t| ≤ N_M √P_s` on `[0, x_c]`, `|M_t| ≤ N_M` on
`[x_c, x_h]`, `|M_u| ≤ N_M P_s^{-H₁} (1 + x)^{5/4}` and `|M_v| ≤ N_M (1 + x)` on `[x_h, ∞)`,
together with the `X_t²` / `[3, ∞)` envelope of `DM_t` from `mixedsourcev4:unnormalized`):
1. There exists an explicit `h_{t,s} ∈ X_s = Lp ℂ 2 (ouMeasure a_s)` (agreeing a.e. on `[0, ∞)` with
   `((E_t - E_s) M_u + (F_t - F_s) M_v) / √E_s`) satisfying `‖h_{t,s}‖_{X_s} ≤ C * a_s³ * N_M * δ`
   (polynomial in `a_s`, zero positive power of `P_s`!).
2. In `X_s²`, the exact factorization (`mixedreactv4:factorization`) holds with zero remainder:
   `𝓛_{t;s} M_t - 𝓛_s M_t = (a_t - a_s) • (-dilProd ha_s M_t) + (μ_t - μ_s) • (M_t.1, 0)`
   `  + burnSource ν Pr_s h_{t,s}`.
3. The exact same identity holds pointwise for all `x ∈ ℝ`.
4. `‖M_t‖_{X_s²} + ‖-dilProd ha_s M_t‖_{X_s²} ≤ C_n * N_M`. -/
theorem mixedreactv4_theorem (hF : ColdFamily K K') {H₁ : ℝ} (hH₁ : 1 ≤ H₁) :
    let θ : ℝ := Real.exp (-(11 / 20)) - 1 / 2
    let K_strip : ℝ := max (24 / θ) 300
    ∃ (C C_n β₁ : ℝ), 0 < C ∧ 0 < C_n ∧ 0 < β₁ ∧
      ∀ ν : ℝ, (hν : ν ∈ Icc (1 / 2 : ℝ) 1) →
        ∀ s t : ℝ, β₁ ≤ Real.exp s → β₁ ≤ Real.exp t →
          |(mZero K K' (Real.exp t) ν).2.2.2.1 - (mZero K K' (Real.exp s) ν).2.2.2.1| ≤ 1 →
          let βs := Real.exp s
          let βt := Real.exp t
          let as := (mZero K K' βs ν).2.2.2.1
          let at' := (mZero K K' βt ν).2.2.2.1
          let Ps := Pstar as
          let δ := |t - s|
          let xc := 1 - K_strip * Real.log Ps / Ps
          let xh := 1 + K_strip * Real.log Ps / Ps
          ∃ (ha_s : 0 < as) (Pr_s Pr_t : CoupledProfile),
            Pr_s.E = profE K K' βs ν (mZero K K' βs ν) ∧
            (∀ x, Pr_s.F x = profE K K' βs ν (mZero K K' βs ν) x *
              asmF K K' βs ν (mZero K K' βs ν) (max x 0)) ∧
            Pr_s.μ = mMu K ν as (mZero K K' βs ν).2.2.1 ∧
            Pr_t.E = profE K K' βt ν (mZero K K' βt ν) ∧
            (∀ x, Pr_t.F x = profE K K' βt ν (mZero K K' βt ν) x *
              asmF K K' βt ν (mZero K K' βt ν) (max x 0)) ∧
            Pr_t.μ = mMu K ν at' (mZero K K' βt ν).2.2.1 ∧
            ∀ (M_t : (ouDomain ha_s).prod (ouDomain ha_s)) (N_M : ℝ), 0 ≤ N_M →
              -- Track C physical envelopes of `M_t = (M_u, M_v)` on `[0, xc]`, `[xc, xh]`, `[xh, ∞)`
              (∀ᵐ x ∂(ouMeasure as), 0 ≤ x → x ≤ xc →
                ‖(M_t : Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as)).1 x‖ ≤ N_M * √Ps ∧
                ‖(M_t : Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as)).2 x‖ ≤ N_M * √Ps) →
              (∀ᵐ x ∂(ouMeasure as), xc ≤ x → x ≤ xh →
                ‖(M_t : Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as)).1 x‖ ≤ N_M ∧
                ‖(M_t : Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as)).2 x‖ ≤ N_M) →
              (∀ᵐ x ∂(ouMeasure as), xh ≤ x →
                ‖(M_t : Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as)).1 x‖ ≤
                  N_M * Ps ^ (-H₁) * (1 + x) ^ ((5 : ℝ) / 4) ∧
                ‖(M_t : Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as)).2 x‖ ≤ N_M * (1 + x)) →
              -- `X_s²` norm bounds from `[0, 3]` transfer + `[3, ∞)` envelope (`mixedsourcev4:unnormalized`)
              ‖(M_t : Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as))‖ ≤ N_M →
              ‖-dilProd ha_s M_t‖ ≤ N_M →
              ∃ h_ts : Lp ℂ 2 (ouMeasure as),
                (∀ᵐ x ∂(ouMeasure as),
                  h_ts x =
                    (((Pr_t.E x - Pr_s.E x) / √(Pr_s.E x) : ℝ) : ℂ) *
                      (M_t : Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as)).1 x +
                    (((Pr_t.F x - Pr_s.F x) / √(Pr_s.E x) : ℝ) : ℂ) *
                      (M_t : Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as)).2 x) ∧
                ‖h_ts‖ ≤ C * as ^ 3 * N_M * δ ∧
                coupledOpFixedSpace ha_s hν.1 hν.2 Pr_t at' M_t - Pr_s.L ha_s hν.1 hν.2 M_t =
                  ((at' - as : ℝ) : ℂ) • (-dilProd ha_s M_t) +
                  ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) •
                    ((M_t : Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as)).1,
                      (0 : Lp ℂ 2 (ouMeasure as))) +
                  burnSource (a := as) ν Pr_s h_ts ∧
                (∀ (x : ℝ) (u v u' _v' u'' _v'' : ℂ),
                  let hpt : ℂ :=
                    (((Pr_t.E x - Pr_s.E x) / √(Pr_s.E x) : ℝ) : ℂ) * u +
                    (((Pr_t.F x - Pr_s.F x) / √(Pr_s.E x) : ℝ) : ℂ) * v
                  ((ν : ℂ) * u'' - (at' : ℂ) * (x : ℂ) * u' +
                      ((Pr_t.μ - Pr_t.E x : ℝ) : ℂ) * u - (Pr_t.F x : ℂ) * v) -
                    ((ν : ℂ) * u'' - (as : ℂ) * (x : ℂ) * u' +
                      ((Pr_s.μ - Pr_s.E x : ℝ) : ℂ) * u - (Pr_s.F x : ℂ) * v) =
                    ((at' - as : ℝ) : ℂ) * (-(x : ℂ) * u') +
                    ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) * u +
                    (-(√(Pr_s.E x) : ℂ) * hpt) ∧
                  (_v'' - (at' : ℂ) * (x : ℂ) * _v' +
                      ((Pr_t.E x / ν : ℝ) : ℂ) * u + ((Pr_t.F x / ν : ℝ) : ℂ) * v) -
                    (_v'' - (as : ℂ) * (x : ℂ) * _v' +
                      ((Pr_s.E x / ν : ℝ) : ℂ) * u + ((Pr_s.F x / ν : ℝ) : ℂ) * v) =
                    ((at' - as : ℝ) : ℂ) * (-(x : ℂ) * _v') +
                    (((1 / ν) * √(Pr_s.E x) : ℝ) : ℂ) * hpt) ∧
                ‖(M_t : Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as))‖ +
                  ‖-dilProd ha_s M_t‖ ≤ C_n * N_M := by
  intro θ K_strip
  obtain ⟨Cb, hCb0, βb, hβb0, hBdd⟩ := mixedreactv4_bounded hF (A := 2) (by norm_num)
  obtain ⟨Cd, hCd0, βd, hβd0, hDeriv⟩ := mixedreactv4_cold_hot_deriv_bounds hF
  obtain ⟨G4, hG40, hGauss4⟩ := gaussian_poly_moment_uniform 4
  have hKs_pos : 0 < K_strip := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  set C : ℝ := 2 * Cd * √(4 * G4 + 128 * Real.exp 1 * K_strip + 4) + 1
  have hC0 : 0 < C := by positivity
  refine ⟨C, 2, max βb βd, hC0, by norm_num, lt_of_lt_of_le hβb0 (le_max_left _ _),
    fun ν hν s t hs ht hdiff => ?_⟩
  obtain ⟨ha_s, Pr_s, Pr_t, hEs_eq, hFs_eq, hμs_eq, hEt_eq, hFt_eq, hμt_eq, _, _, _, _, _, _, _, _, _⟩ :=
    hBdd ν hν s t ((le_max_left _ _).trans hs) ((le_max_left _ _).trans ht) hdiff
  obtain ⟨has24, hPs1, hKs_step, hxh2, hE_all, hF_le2, hCold, hHot, hRem⟩ :=
    hDeriv ν hν s t ((le_max_right _ _).trans hs) ((le_max_right _ _).trans ht) hdiff
  refine ⟨ha_s, Pr_s, Pr_t, hEs_eq, hFs_eq, hμs_eq, hEt_eq, hFt_eq, hμt_eq,
    fun M_t N_M hNM hMc hMm hMh hMn hDMn => ?_⟩
  have hα_m : Measurable (fun x => (Pr_t.E x - Pr_s.E x) / √(Pr_s.E x)) :=
    (Pr_t.hE.sub Pr_s.hE).div Pr_s.hE.sqrt
  have hβ_m : Measurable (fun x => (Pr_t.F x - Pr_s.F x) / √(Pr_s.E x)) :=
    (Pr_t.hF.sub Pr_s.hF).div Pr_s.hE.sqrt
  have hα_eq : ∀ x, (Pr_t.E x - Pr_s.E x) / √(Pr_s.E x) =
      (profE K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) x -
        profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x) /
      √(profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x) := fun x => by
    rw [hEt_eq, hEs_eq]
  have hβ_eq : ∀ x, (Pr_t.F x - Pr_s.F x) / √(Pr_s.E x) =
      (profE K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) x *
          asmF K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) (max x 0) -
        profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x *
          asmF K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) (max x 0)) /
      √(profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x) := fun x => by
    rw [hFt_eq, hFs_eq, hEs_eq]
  let as_loc := (mZero K K' (Real.exp s) ν).2.2.2.1
  let at_loc := (mZero K K' (Real.exp t) ν).2.2.2.1
  let Ps_loc := Pstar as_loc
  let xc_loc := 1 - K_strip * Real.log Ps_loc / Ps_loc
  let xh_loc := 1 + K_strip * Real.log Ps_loc / Ps_loc
  let Mu_loc : Lp ℂ 2 (ouMeasure as_loc) := M_t.1.1
  let Mv_loc : Lp ℂ 2 (ouMeasure as_loc) := M_t.1.2
  obtain ⟨h_ts, hh_ae, hnorm_hts⟩ := mixedreactv4_h_ts_construct
    (as := as_loc) (Ps := Ps_loc) (δ := |t - s|) (xc := xc_loc) (xh := xh_loc)
    (Cd := Cd) (K_strip := K_strip) (G4 := G4) (H₁ := H₁) (N_M := N_M)
    has24 hPs1 rfl hH₁ hCd0 hKs_pos hKs_step hxh2 rfl rfl (abs_nonneg _) hNM hG40
    (hGauss4 as_loc (by linarith only [has24])) hα_m hβ_m
    (fun x => by rw [hα_eq]; exact hE_all x)
    (fun x hx => by rw [hβ_eq]; exact hF_le2 x hx)
    (fun x h0 h1 => by rw [hα_eq, hβ_eq]; exact hCold x h0 h1)
    (fun x h1 h2 => by rw [hβ_eq]; exact hHot x h1 h2)
    (fun x h2 => by rw [hβ_eq]; exact hRem x h2)
    Mu_loc Mv_loc hMc hMm hMh
  have hop_id := mixedreactv4_op_identity (at' := at_loc) ha_s hν.1 hν.2 Pr_s Pr_t
    (fun x => by rw [hEs_eq]; exact Real.exp_pos _) M_t h_ts hh_ae
  have hsum_bd : ‖(M_t : Lp ℂ 2 (ouMeasure as_loc) × Lp ℂ 2 (ouMeasure as_loc))‖ +
      ‖-dilProd ha_s M_t‖ ≤ 2 * N_M := by
    linarith only [hMn, hDMn]
  exact ⟨h_ts, hh_ae, hnorm_hts, hop_id, fun x u v u' v' u'' v'' =>
    mixedreactv4_pt_identity (by linarith only [hν.1] : ν ≠ 0)
      (by rw [hEs_eq]; exact Real.exp_pos _) x u v u' v' u'' v'', hsum_bd⟩

end MixedReactTheorem

/-! ## Section 3: Corollary `depthobsv4:filtered` -/

section DepthObsFiltered

/-- Pointwise multiplier inequality on `L²(μ)` (inlined from `DepthObsKernelStated`):
if `|ω x| ≤ N * s x + δ` with `s ≥ 0`, then `‖ω u‖ ≤ N ‖s u‖ + δ ‖u‖`. -/
lemma depthobsv4_mulOp_norm_le {μ : Measure ℝ} {ω s : ℝ → ℝ} (hω : Measurable ω) (hs : Measurable s)
    {Kω Ks : ℝ} (hKω0 : 0 ≤ Kω) (hKs0 : 0 ≤ Ks) (hωb : ∀ x, |ω x| ≤ Kω) (hsb : ∀ x, |s x| ≤ Ks)
    {N δ : ℝ} (hN : 0 ≤ N) (hδ : 0 ≤ δ) (hs0 : ∀ x, 0 ≤ s x) (hpt : ∀ x, |ω x| ≤ N * s x + δ)
    (u : Lp ℂ 2 μ) :
    ‖mulOp ω hω hKω0 hωb u‖ ≤ N * ‖mulOp s hs hKs0 hsb u‖ + δ * ‖u‖ := by
  have h1 : ‖mulOp ω hω hKω0 hωb u‖ ≤ ‖(N : ℂ) • mulOp s hs hKs0 hsb u + (δ : ℂ) • u‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [mulOp_ae ω hω hKω0 hωb u, mulOp_ae s hs hKs0 hsb u,
      Lp.coeFn_add ((N : ℂ) • mulOp s hs hKs0 hsb u) ((δ : ℂ) • u),
      Lp.coeFn_smul (N : ℂ) (mulOp s hs hKs0 hsb u), Lp.coeFn_smul (δ : ℂ) u] with x h1 h2 h3 h4 h5
    rw [h1, h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h2, smul_eq_mul, smul_eq_mul]
    have e : (N : ℂ) * ((s x : ℂ) * u x) + (δ : ℂ) * u x = ((N * s x + δ : ℝ) : ℂ) * u x := by
      push_cast; ring
    rw [e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by have := hs0 x; positivity : (0 : ℝ) ≤ N * s x + δ)]
    exact mul_le_mul_of_nonneg_right (hpt x) (norm_nonneg _)
  have h2 : ‖(N : ℂ) • mulOp s hs hKs0 hsb u + (δ : ℂ) • u‖ ≤
      N * ‖mulOp s hs hKs0 hsb u‖ + δ * ‖u‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hN, abs_of_nonneg hδ]
  exact h1.trans h2

/-- Time-moment transfer for operator-valued kernels into `L²(μ)` (Corollary `depthobsv4:kernel`
for any nonnegative measurable time weight `W`). -/
theorem depthobsv4_kernel_transfer {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {μ : Measure ℝ} {ω s : ℝ → ℝ} (hω : Measurable ω) (hs : Measurable s)
    {Kω Ks : ℝ} (hKω0 : 0 ≤ Kω) (hKs0 : 0 ≤ Ks) (hωb : ∀ x, |ω x| ≤ Kω) (hsb : ∀ x, |s x| ≤ Ks)
    {N δ : ℝ} (hN : 0 ≤ N) (hδ : 0 ≤ δ) (hs0 : ∀ x, 0 ≤ s x) (hpt : ∀ x, |ω x| ≤ N * s x + δ)
    {T : ℝ → (G →L[ℂ] Lp ℂ 2 μ)} (hT : AEStronglyMeasurable T volume)
    {W : ℝ → ℝ} (hW0 : ∀ t, 0 ≤ W t) (hWm : AEStronglyMeasurable W volume)
    (hIs : Integrable (fun t : ℝ => W t * ‖(mulOp s hs hKs0 hsb).comp (T t)‖) volume)
    (hIT : Integrable (fun t : ℝ => W t * ‖T t‖) volume) :
    Integrable (fun t : ℝ => W t * ‖(mulOp ω hω hKω0 hωb).comp (T t)‖) volume ∧
      ∫ t : ℝ, W t * ‖(mulOp ω hω hKω0 hωb).comp (T t)‖ ≤
        N * (∫ t : ℝ, W t * ‖(mulOp s hs hKs0 hsb).comp (T t)‖) + δ * ∫ t : ℝ, W t * ‖T t‖ := by
  have hop : ∀ t : ℝ, ‖(mulOp ω hω hKω0 hωb).comp (T t)‖ ≤
      N * ‖(mulOp s hs hKs0 hsb).comp (T t)‖ + δ * ‖T t‖ := fun t => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    have h := depthobsv4_mulOp_norm_le hω hs hKω0 hKs0 hωb hsb hN hδ hs0 hpt (T t g)
    have k1 : ‖mulOp s hs hKs0 hsb (T t g)‖ ≤ ‖(mulOp s hs hKs0 hsb).comp (T t)‖ * ‖g‖ :=
      ((mulOp s hs hKs0 hsb).comp (T t)).le_opNorm g
    have k2 : ‖T t g‖ ≤ ‖T t‖ * ‖g‖ := (T t).le_opNorm g
    rw [ContinuousLinearMap.comp_apply]
    have h1 := mul_le_mul_of_nonneg_left k1 hN
    have h2 := mul_le_mul_of_nonneg_left k2 hδ
    linarith
  have hb : ∀ t : ℝ, W t * ‖(mulOp ω hω hKω0 hωb).comp (T t)‖ ≤
      N * (W t * ‖(mulOp s hs hKs0 hsb).comp (T t)‖) + δ * (W t * ‖T t‖) := fun t => by
    have := mul_le_mul_of_nonneg_left (hop t) (hW0 t)
    linarith
  have hdom : Integrable (fun t : ℝ =>
      N * (W t * ‖(mulOp s hs hKs0 hsb).comp (T t)‖) + δ * (W t * ‖T t‖)) volume :=
    (hIs.const_mul N).add (hIT.const_mul δ)
  have hmeas : AEStronglyMeasurable (fun t : ℝ => W t * ‖(mulOp ω hω hKω0 hωb).comp (T t)‖) volume := by
    have h1 : AEStronglyMeasurable (fun t : ℝ => (mulOp ω hω hKω0 hωb).comp (T t)) volume :=
      ((ContinuousLinearMap.compL ℂ G _ _ (mulOp ω hω hKω0 hωb)).continuous.comp_aestronglyMeasurable
        hT)
    exact hWm.mul h1.norm
  have hI : Integrable (fun t : ℝ => W t * ‖(mulOp ω hω hKω0 hωb).comp (T t)‖) volume := by
    refine hdom.mono' hmeas (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hW0 t) (norm_nonneg _))]
    exact hb t
  refine ⟨hI, ?_⟩
  have hm := integral_mono hI hdom hb
  rwa [integral_add (hIs.const_mul N) (hIT.const_mul δ), integral_const_mul,
    integral_const_mul] at hm

/-- **Corollary `depthobsv4:filtered`** (*Conditional boosted observations of the actual filtered
kernels*, paper lines 20465–20538):
At a fixed actual profile (`a ≥ 1`, `P ≥ 1`, `c > 0`), given the boosted multiplier `ω_*`
satisfying the `H = 3` upgrade inequality `|ω_* x| ≤ N_3 * √(E x) + P^{-3}` (from Theorem
`depthobsv4:upgrade` on `𝒱`), together with:
- the `Y₀ × ℂ²` prepared (`≤ N_q / (P a^q)`) and burning (`≤ N_q / a^q`) moments (with `Y₀`
  splitting into local supremum + `a^{-1/4} ‖√E W_u‖_X`, for both reduced and full artificial
  filtered inverses at any allowed rate `ϖ ≍ P`, `ϖ ≥ 2a`),
- the actual `X`-valued field moments from Corollary `ordinarykernelv4:field` (`≤ N_q √P / a^q`
  for prepared input, `≤ N_q P² / a^q` for burning input), and
- the static central-column bounds (`‖χ_i‖_{Y₀} ≤ N / P`, `‖φ_i‖_{X²} ≤ N`, `|ℓ φ_i| ≤ N / P`,
  `‖F_a‖_{X²} ≤ N P`),

proves for the boosted observation space `Y_*` (`‖W‖_{Y_*} = ‖W‖_{Y_loc} + ‖ω_* W_u‖_X`) and
`𝒴_* = Y_* × ℂ²` (with product sum norm `‖W‖_{Y_loc} + ‖ω_* W_u‖_X + ‖(k, v)‖_{ℂ²}`):
1. (`depthobsv4:prepared`): `∫ |t|^q e^{ca|t|} ‖K_prep(t)‖_{𝒢 → 𝒴_*} dt ≤ N_q'(a) / (P a^q)`
   for every `q : ℕ` (both reduced and full artificial kernels).
2. (`depthobsv4:burning`): `∫ |t|^q e^{ca|t|} ‖K_burn(t)‖_{X → 𝒴_*} dt ≤ N_q'(a) / a^q`
   for every `q : ℕ` (both reduced and full artificial kernels).
3. (`depthobsv4:central`): `‖χ_i‖_{Y_*} ≤ N'(a) / P` for `i : Fin 2`. -/
theorem depthobsv4_filtered
    {𝒢 X Y_loc : Type*}
    [NormedAddCommGroup 𝒢] [NormedSpace ℂ 𝒢]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y_loc] [NormedSpace ℂ Y_loc]
    {μ : Measure ℝ} {a c P N_3 N_stat : ℝ} {N_q : ℕ → ℝ}
    (ha : 1 ≤ a) (hP : 1 ≤ P) (_hc : 0 < c) (hN3 : 0 ≤ N_3) (_hNstat : 0 ≤ N_stat)
    (hNq : ∀ q, 0 ≤ N_q q)
    -- Boosted multiplier `ω_*` and `√E` satisfying `depthobsv4:upgrade` with `H = 3`
    {ω sE : ℝ → ℝ} (hω : Measurable ω) (hsE : Measurable sE)
    {Kω KsE : ℝ} (hKω0 : 0 ≤ Kω) (hKsE0 : 0 ≤ KsE)
    (hωb : ∀ x, |ω x| ≤ Kω) (hsEb : ∀ x, |sE x| ≤ KsE) (hsE0 : ∀ x, 0 ≤ sE x)
    (hup3 : ∀ x, |ω x| ≤ N_3 * sE x + P ^ (-(3 : ℝ)))
    -- Prepared kernel components `(W_loc, W_u, kv)` (reduced or full artificial)
    (K_prep_loc : ℝ → 𝒢 →L[ℂ] Y_loc) (K_prep_u : ℝ → 𝒢 →L[ℂ] Lp ℂ 2 μ)
    (K_prep_kv : ℝ → 𝒢 →L[ℂ] (ℂ × ℂ))
    (hKp_u_meas : AEStronglyMeasurable K_prep_u volume)
    (hKp_loc_int : ∀ q : ℕ, Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_prep_loc t‖) volume)
    (hKp_kv_int : ∀ q : ℕ, Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_prep_kv t‖) volume)
    (hKp_sE_int : ∀ q : ℕ, Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) *
      ‖(mulOp sE hsE hKsE0 hsEb).comp (K_prep_u t)‖) volume)
    (hKp_u_int : ∀ q : ℕ, Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_prep_u t‖) volume)
    -- `Y₀ × ℂ²` prepared bounds (including `a^{-1/4} ‖√E W_u‖`) + `ordinarykernelv4:fieldprep`
    (hKp_Y0 : ∀ q : ℕ,
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_prep_loc t‖ ≤ N_q q / (P * a ^ q) ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_prep_kv t‖ ≤ N_q q / (P * a ^ q) ∧
      a ^ (-(1 : ℝ) / 4) * (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) *
        ‖(mulOp sE hsE hKsE0 hsEb).comp (K_prep_u t)‖) ≤ N_q q / (P * a ^ q))
    (hKp_field : ∀ q : ℕ,
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_prep_u t‖ ≤ N_q q * √P / a ^ q)
    -- Burning kernel components `(W_loc, W_u, kv)` (reduced or full artificial)
    (K_burn_loc : ℝ → X →L[ℂ] Y_loc) (K_burn_u : ℝ → X →L[ℂ] Lp ℂ 2 μ)
    (K_burn_kv : ℝ → X →L[ℂ] (ℂ × ℂ))
    (hKb_u_meas : AEStronglyMeasurable K_burn_u volume)
    (hKb_loc_int : ∀ q : ℕ, Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_burn_loc t‖) volume)
    (hKb_kv_int : ∀ q : ℕ, Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_burn_kv t‖) volume)
    (hKb_sE_int : ∀ q : ℕ, Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) *
      ‖(mulOp sE hsE hKsE0 hsEb).comp (K_burn_u t)‖) volume)
    (hKb_u_int : ∀ q : ℕ, Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_burn_u t‖) volume)
    -- `Y₀ × ℂ²` burning bounds + `ordinarykernelv4:fieldburn`
    (hKb_Y0 : ∀ q : ℕ,
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_burn_loc t‖ ≤ N_q q / a ^ q ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_burn_kv t‖ ≤ N_q q / a ^ q ∧
      a ^ (-(1 : ℝ) / 4) * (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) *
        ‖(mulOp sE hsE hKsE0 hsEb).comp (K_burn_u t)‖) ≤ N_q q / a ^ q)
    (hKb_field : ∀ q : ℕ,
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_burn_u t‖ ≤ N_q q * P ^ 2 / a ^ q)
    -- Static pinned central columns `χ_i = φ_i - (ℓ φ_i) F_a` (`i : Fin 2`)
    (χ_loc : Fin 2 → Y_loc) (φ_u Fa_u : Fin 2 → Lp ℂ 2 μ) (c_pin : Fin 2 → ℝ)
    (hχ_Y0 : ∀ i : Fin 2, ‖χ_loc i‖ ≤ N_stat / P ∧
      a ^ (-(1 : ℝ) / 4) * ‖mulOp sE hsE hKsE0 hsEb (φ_u i - (c_pin i : ℝ) • Fa_u i)‖ ≤ N_stat / P)
    (hφ_X2 : ∀ i : Fin 2, ‖φ_u i‖ ≤ N_stat)
    (hcpin : ∀ i : Fin 2, |c_pin i| ≤ N_stat / P)
    (hFa_X2 : ∀ i : Fin 2, ‖Fa_u i‖ ≤ N_stat * P) :
    let ωOp : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := mulOp ω hω hKω0 hωb
    (∀ q : ℕ,
      -- (`depthobsv4:prepared`)
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) *
        (‖K_prep_loc t‖ + ‖ωOp.comp (K_prep_u t)‖ + ‖K_prep_kv t‖)) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) *
          (‖K_prep_loc t‖ + ‖ωOp.comp (K_prep_u t)‖ + ‖K_prep_kv t‖) ≤
        (3 + N_3 * a ^ ((1 : ℝ) / 4)) * N_q q / (P * a ^ q) ∧
      -- (`depthobsv4:burning`)
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) *
        (‖K_burn_loc t‖ + ‖ωOp.comp (K_burn_u t)‖ + ‖K_burn_kv t‖)) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) *
          (‖K_burn_loc t‖ + ‖ωOp.comp (K_burn_u t)‖ + ‖K_burn_kv t‖) ≤
        (3 + N_3 * a ^ ((1 : ℝ) / 4)) * N_q q / a ^ q) ∧
    -- (`depthobsv4:central`)
    (∀ i : Fin 2,
      ‖χ_loc i‖ + ‖ωOp (φ_u i - (c_pin i : ℝ) • Fa_u i)‖ ≤
        ((1 + N_3 * a ^ ((1 : ℝ) / 4)) * N_stat + (N_stat + N_stat ^ 2)) / P) := by
  intro ωOp
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have ha14_pos : 0 < a ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos ha0 _
  have ha14_cancel : a ^ ((1 : ℝ) / 4) * a ^ (-(1 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add ha0]; norm_num
  have hP3_pos : 0 ≤ P ^ (-(3 : ℝ)) := by positivity
  constructor
  · intro q
    have hw_cont : Continuous (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)) := by fun_prop
    have hw0 : ∀ t : ℝ, 0 ≤ |t| ^ q * Real.exp (c * a * |t|) := fun t => by positivity
    -- (1) Prepared boosted kernel (`depthobsv4:prepared`)
    obtain ⟨hKp_ω_int, hKp_ω_bd⟩ := depthobsv4_kernel_transfer hω hsE hKω0 hKsE0 hωb hsEb
      hN3 hP3_pos hsE0 hup3 hKp_u_meas hw0 hw_cont.aestronglyMeasurable
      (hKp_sE_int q) (hKp_u_int q)
    obtain ⟨hKp1, hKp2, hKp3⟩ := hKp_Y0 q
    have hKp_sE_bd : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) *
        ‖(mulOp sE hsE hKsE0 hsEb).comp (K_prep_u t)‖ ≤
        a ^ ((1 : ℝ) / 4) * (N_q q / (P * a ^ q)) := by
      have h1 := mul_le_mul_of_nonneg_left hKp3 ha14_pos.le
      rw [← mul_assoc, ha14_cancel, one_mul] at h1
      exact h1
    have hP52 : P ^ (-(3 : ℝ)) * √P ≤ P ^ (-(1 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hP0]
      exact Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
    have hKp_extra : P ^ (-(3 : ℝ)) * (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_prep_u t‖) ≤
        N_q q / (P * a ^ q) := by
      have h1 := mul_le_mul_of_nonneg_left (hKp_field q) hP3_pos
      calc P ^ (-(3 : ℝ)) * (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_prep_u t‖)
          ≤ P ^ (-(3 : ℝ)) * (N_q q * √P / a ^ q) := h1
        _ = (P ^ (-(3 : ℝ)) * √P) * (N_q q / a ^ q) := by ring
        _ ≤ P ^ (-(1 : ℝ)) * (N_q q / a ^ q) :=
            mul_le_mul_of_nonneg_right hP52 (div_nonneg (hNq q) (pow_nonneg ha0.le q))
        _ = N_q q / (P * a ^ q) := by rw [Real.rpow_neg_one]; field_simp [hP0.ne', (pow_pos ha0 q).ne']
    have hKp_sum_int : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) *
        (‖K_prep_loc t‖ + ‖ωOp.comp (K_prep_u t)‖ + ‖K_prep_kv t‖)) volume := by
      have h1 := ((hKp_loc_int q).add hKp_ω_int).add (hKp_kv_int q)
      refine h1.congr (ae_of_all _ fun t => ?_)
      simp only [Pi.add_apply]; ring
    have hKp_sum_bd : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) *
        (‖K_prep_loc t‖ + ‖ωOp.comp (K_prep_u t)‖ + ‖K_prep_kv t‖) ≤
        (3 + N_3 * a ^ ((1 : ℝ) / 4)) * N_q q / (P * a ^ q) := by
      have heq : (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) *
          (‖K_prep_loc t‖ + ‖ωOp.comp (K_prep_u t)‖ + ‖K_prep_kv t‖)) =
          (fun t : ℝ => (|t| ^ q * Real.exp (c * a * |t|) * ‖K_prep_loc t‖ +
            |t| ^ q * Real.exp (c * a * |t|) * ‖ωOp.comp (K_prep_u t)‖) +
            |t| ^ q * Real.exp (c * a * |t|) * ‖K_prep_kv t‖) := by ext t; ring
      have hsum12 : Integrable (fun t : ℝ =>
          |t| ^ q * Real.exp (c * a * |t|) * ‖K_prep_loc t‖ +
          |t| ^ q * Real.exp (c * a * |t|) * ‖ωOp.comp (K_prep_u t)‖) volume :=
        (hKp_loc_int q).add hKp_ω_int
      rw [heq, integral_add hsum12 (hKp_kv_int q), integral_add (hKp_loc_int q) hKp_ω_int]
      have hω1 : N_3 * (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) *
          ‖(mulOp sE hsE hKsE0 hsEb).comp (K_prep_u t)‖) ≤
          N_3 * a ^ ((1 : ℝ) / 4) * (N_q q / (P * a ^ q)) := by
        have := mul_le_mul_of_nonneg_left hKp_sE_bd hN3
        linarith
      have hrhs : (3 + N_3 * a ^ ((1 : ℝ) / 4)) * N_q q / (P * a ^ q) =
          N_q q / (P * a ^ q) + (N_3 * a ^ ((1 : ℝ) / 4) * (N_q q / (P * a ^ q)) +
            N_q q / (P * a ^ q)) + N_q q / (P * a ^ q) := by ring
      linarith
    -- (2) Burning boosted kernel (`depthobsv4:burning`)
    obtain ⟨hKb_ω_int, hKb_ω_bd⟩ := depthobsv4_kernel_transfer hω hsE hKω0 hKsE0 hωb hsEb
      hN3 hP3_pos hsE0 hup3 hKb_u_meas hw0 hw_cont.aestronglyMeasurable
      (hKb_sE_int q) (hKb_u_int q)
    obtain ⟨hKb1, hKb2, hKb3⟩ := hKb_Y0 q
    have hKb_sE_bd : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) *
        ‖(mulOp sE hsE hKsE0 hsEb).comp (K_burn_u t)‖ ≤
        a ^ ((1 : ℝ) / 4) * (N_q q / a ^ q) := by
      have h1 := mul_le_mul_of_nonneg_left hKb3 ha14_pos.le
      rw [← mul_assoc, ha14_cancel, one_mul] at h1
      exact h1
    have hP1 : P ^ (-(3 : ℝ)) * P ^ 2 ≤ 1 := by
      rw [show P ^ 2 = P ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hP0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hP (by norm_num)
    have hKb_extra : P ^ (-(3 : ℝ)) * (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_burn_u t‖) ≤
        N_q q / a ^ q := by
      have h1 := mul_le_mul_of_nonneg_left (hKb_field q) hP3_pos
      calc P ^ (-(3 : ℝ)) * (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_burn_u t‖)
          ≤ P ^ (-(3 : ℝ)) * (N_q q * P ^ 2 / a ^ q) := h1
        _ = (P ^ (-(3 : ℝ)) * P ^ 2) * (N_q q / a ^ q) := by ring
        _ ≤ 1 * (N_q q / a ^ q) :=
            mul_le_mul_of_nonneg_right hP1 (div_nonneg (hNq q) (pow_nonneg ha0.le q))
        _ = N_q q / a ^ q := one_mul _
    have hKb_sum_int : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) *
        (‖K_burn_loc t‖ + ‖ωOp.comp (K_burn_u t)‖ + ‖K_burn_kv t‖)) volume := by
      have h1 := ((hKb_loc_int q).add hKb_ω_int).add (hKb_kv_int q)
      refine h1.congr (ae_of_all _ fun t => ?_)
      simp only [Pi.add_apply]; ring
    have hKb_sum_bd : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) *
        (‖K_burn_loc t‖ + ‖ωOp.comp (K_burn_u t)‖ + ‖K_burn_kv t‖) ≤
        (3 + N_3 * a ^ ((1 : ℝ) / 4)) * N_q q / a ^ q := by
      have heq : (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) *
          (‖K_burn_loc t‖ + ‖ωOp.comp (K_burn_u t)‖ + ‖K_burn_kv t‖)) =
          (fun t : ℝ => (|t| ^ q * Real.exp (c * a * |t|) * ‖K_burn_loc t‖ +
            |t| ^ q * Real.exp (c * a * |t|) * ‖ωOp.comp (K_burn_u t)‖) +
            |t| ^ q * Real.exp (c * a * |t|) * ‖K_burn_kv t‖) := by ext t; ring
      have hsum12 : Integrable (fun t : ℝ =>
          |t| ^ q * Real.exp (c * a * |t|) * ‖K_burn_loc t‖ +
          |t| ^ q * Real.exp (c * a * |t|) * ‖ωOp.comp (K_burn_u t)‖) volume :=
        (hKb_loc_int q).add hKb_ω_int
      rw [heq, integral_add hsum12 (hKb_kv_int q), integral_add (hKb_loc_int q) hKb_ω_int]
      have hω1 : N_3 * (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) *
          ‖(mulOp sE hsE hKsE0 hsEb).comp (K_burn_u t)‖) ≤
          N_3 * a ^ ((1 : ℝ) / 4) * (N_q q / a ^ q) := by
        have := mul_le_mul_of_nonneg_left hKb_sE_bd hN3
        linarith
      have hrhs : (3 + N_3 * a ^ ((1 : ℝ) / 4)) * N_q q / a ^ q =
          N_q q / a ^ q + (N_3 * a ^ ((1 : ℝ) / 4) * (N_q q / a ^ q) +
            N_q q / a ^ q) + N_q q / a ^ q := by ring
      linarith
    exact ⟨hKp_sum_int, hKp_sum_bd, hKb_sum_int, hKb_sum_bd⟩
  · -- (3) Static pinned central column bound (`depthobsv4:central`)
    intro i
    set χu : Lp ℂ 2 μ := φ_u i - (c_pin i : ℝ) • Fa_u i
    have hχ_X2 : ‖χu‖ ≤ N_stat + N_stat ^ 2 :=
      pinned_column_X2 hP0 (hφ_X2 i) (hcpin i) (hFa_X2 i)
    have hω_bd := depthobsv4_mulOp_norm_le hω hsE hKω0 hKsE0 hωb hsEb hN3 hP3_pos hsE0 hup3 χu
    obtain ⟨hloc, hsE_i⟩ := hχ_Y0 i
    have hsE_i' : ‖mulOp sE hsE hKsE0 hsEb χu‖ ≤ a ^ ((1 : ℝ) / 4) * (N_stat / P) := by
      have h1 := mul_le_mul_of_nonneg_left hsE_i ha14_pos.le
      rw [← mul_assoc, ha14_cancel, one_mul] at h1
      exact h1
    have hP3_le : P ^ (-(3 : ℝ)) ≤ 1 / P := by
      rw [one_div, ← Real.rpow_neg_one P]
      exact Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
    have hrem : P ^ (-(3 : ℝ)) * ‖χu‖ ≤ (N_stat + N_stat ^ 2) / P := by
      calc P ^ (-(3 : ℝ)) * ‖χu‖
          ≤ (1 / P) * (N_stat + N_stat ^ 2) :=
            mul_le_mul hP3_le hχ_X2 (norm_nonneg _) (by positivity)
        _ = (N_stat + N_stat ^ 2) / P := by ring
    have hmid : N_3 * ‖mulOp sE hsE hKsE0 hsEb χu‖ ≤ N_3 * a ^ ((1 : ℝ) / 4) * N_stat / P := by
      have := mul_le_mul_of_nonneg_left hsE_i' hN3
      linarith [show N_3 * (a ^ ((1 : ℝ) / 4) * (N_stat / P)) =
        N_3 * a ^ ((1 : ℝ) / 4) * N_stat / P by ring]
    have hrhs : ((1 + N_3 * a ^ ((1 : ℝ) / 4)) * N_stat + (N_stat + N_stat ^ 2)) / P =
        N_stat / P + (N_3 * a ^ ((1 : ℝ) / 4) * N_stat / P + (N_stat + N_stat ^ 2) / P) := by ring
    linarith

end DepthObsFiltered

/-! ## Section 4: Theorem `allpairv4:theorem` (with Lemma `allpairv4:separation` and unconditional
monomial admissibility `allpairv4:monomial`) -/

section AllPairTheorem

/-- The slow-path separation density `φ(v) = P_*(v)^p v^{-k}` using the project's `Pstar`. -/
noncomputable def kSepDensity (p k v : ℝ) : ℝ := Pstar v ^ p * v ^ (-k)

/-- The increasing primitive `H(A) = ∫_{a₀}^A P_*(v)^p v^{-k} dv`. -/
noncomputable def kSepH (p k a₀ x : ℝ) : ℝ := ∫ v in a₀..x, kSepDensity p k v

private lemma continuousAt_Pstar {v : ℝ} (hv : 0 < v) : ContinuousAt Pstar v :=
  (hasDerivAt_Pstar hv).continuousAt

private lemma continuousAt_kSepDensity {p k v : ℝ} (hv : 0 < v) :
    ContinuousAt (kSepDensity p k) v :=
  ((continuousAt_Pstar hv).rpow_const (Or.inl (Pstar_pos hv).ne')).mul
    (Real.continuousAt_rpow_const v (-k) (Or.inl hv.ne'))

private lemma kSepDensity_nonneg {p k v : ℝ} (hv : 0 < v) : 0 ≤ kSepDensity p k v :=
  mul_nonneg (Real.rpow_nonneg (Pstar_pos hv).le _) (Real.rpow_nonneg hv.le _)

private lemma kSepDensity_mul_speed {p k v : ℝ} (hv : 0 < v) :
    kSepDensity p k v * (v ^ k * Pstar v ^ (-p)) = 1 := by
  unfold kSepDensity
  have h1 : 0 < Pstar v ^ p := Real.rpow_pos_of_pos (Pstar_pos hv) _
  have h2 : 0 < v ^ k := Real.rpow_pos_of_pos hv _
  rw [Real.rpow_neg hv.le, Real.rpow_neg (Pstar_pos hv).le]
  field_simp [h1.ne', h2.ne']

private lemma intervalIntegrable_kSepDensity {p k c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    IntervalIntegrable (kSepDensity p k) volume c d := by
  apply ContinuousOn.intervalIntegrable
  intro v hv
  have hv0 : 0 < v := by
    rcases le_total c d with h | h
    · rw [uIcc_of_le h] at hv; linarith [hv.1]
    · rw [uIcc_of_ge h] at hv; linarith [hv.1]
  exact (continuousAt_kSepDensity hv0).continuousWithinAt

private lemma hasDerivAt_kSepH {p k a₀ x : ℝ} (ha₀ : 0 < a₀) (hx : 0 < x) :
    HasDerivAt (kSepH p k a₀) (kSepDensity p k x) x :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_kSepDensity ha₀ hx)
    (ContinuousOn.stronglyMeasurableAtFilter (s := Ioi 0) (f := kSepDensity p k)
      isOpen_Ioi (fun _ hv => (continuousAt_kSepDensity hv).continuousWithinAt) x hx)
    (continuousAt_kSepDensity hx)

/-- Unit-interval ratio for `Pstar`: if `1 ≤ v ≤ A ≤ v + 1`, then
`Pstar A ≤ 8 * exp (1 / 2) * Pstar v`. -/
lemma Pstar_unit_ratio {v A : ℝ} (hv : 1 ≤ v) (hvA : v ≤ A) (hAv : A ≤ v + 1) :
    Pstar A ≤ 8 * Real.exp (1 / 2) * Pstar v := by
  have hA : 1 ≤ A := hv.trans hvA
  have h1 : Pstar A ≤ 4 * √A * Real.exp (A / 2) := (Pstar_bounds hA).2
  have h2 : √v * Real.exp (v / 2) ≤ Pstar v := (Pstar_bounds hv).1
  have hsq : √A ≤ 2 * √v := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ v)]
    linarith
  have hexp : Real.exp (A / 2) ≤ Real.exp (1 / 2) * Real.exp (v / 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  calc Pstar A ≤ 4 * √A * Real.exp (A / 2) := h1
    _ ≤ 4 * (2 * √v) * (Real.exp (1 / 2) * Real.exp (v / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) hexp (Real.exp_pos _).le (by positivity)
    _ = 8 * Real.exp (1 / 2) * (√v * Real.exp (v / 2)) := by ring
    _ ≤ 8 * Real.exp (1 / 2) * Pstar v := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `H ∘ a` variation bound along an admissible slow path on `[s, t]`. -/
lemma kSepH_variation_le {p k Cv a₀ : ℝ} (_hCv : 0 < Cv) (ha₀ : 1 ≤ a₀)
    {I : Set ℝ} (hI : I.OrdConnected) {a : ℝ → ℝ}
    (hac : ∀ s ∈ I, ∀ t ∈ I, AbsolutelyContinuousOnInterval a s t)
    (hlow : ∀ t ∈ I, a₀ ≤ a t)
    (hspeed : ∀ᵐ t, t ∈ I → |deriv a t| ≤ Cv * a t ^ k * Pstar (a t) ^ (-p))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    |kSepH p k a₀ (a t) - kSepH p k a₀ (a s)| ≤ Cv * |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · have h := this ht hs (le_of_not_ge hst)
    rwa [abs_sub_comm (kSepH p k a₀ (a s)), abs_sub_comm t s] at h
  have ha₀' : 0 < a₀ := by linarith
  set H := kSepH p k a₀
  have hsub : uIcc s t ⊆ I := hI.uIcc_subset hs ht
  have hacst := hac s hs t ht
  obtain ⟨M, hM⟩ := hacst.exists_bound
  set M' := max M a₀
  have hmaps : MapsTo a (uIcc s t) (Icc a₀ M') := by
    intro u hu
    refine ⟨hlow u (hsub hu), ?_⟩
    have := hM u hu
    rw [Real.norm_eq_abs] at this
    exact le_trans (le_abs_self _) (le_trans this (le_max_left _ _))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := kSepDensity p k)
    (s := Icc a₀ M') (fun v hv => (continuousAt_kSepDensity (by linarith [hv.1])).continuousWithinAt)
  have hLip : LipschitzOnWith K.toNNReal H (Icc a₀ M') := by
    apply (convex_Icc a₀ M').lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := kSepDensity p k)
    · intro x hx; exact (hasDerivAt_kSepH ha₀' (by linarith [hx.1])).hasDerivWithinAt
    · intro x hx
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
      exact le_max_of_le_left (hK x hx)
  have hHac : AbsolutelyContinuousOnInterval (H ∘ a) s t :=
    hLip.comp_absolutelyContinuousOnInterval hmaps hacst
  have hFTC := hHac.integral_deriv_eq_sub
  have hae : ∀ᵐ u, u ∈ Ioc s t → ‖deriv (H ∘ a) u‖ ≤ Cv := by
    filter_upwards [hspeed, hacst.ae_differentiableAt] with u h1 h2 hu
    have huI : u ∈ uIcc s t := by rw [uIcc_of_le hst]; exact Ioc_subset_Icc_self hu
    have hau : 1 ≤ a u := le_trans ha₀ (hlow u (hsub huI))
    have hau0 : 0 < a u := by linarith
    have hd := (hasDerivAt_kSepH (p := p) (k := k) ha₀' hau0).comp u (h2 huI).hasDerivAt
    rw [hd.deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg (kSepDensity_nonneg hau0)]
    have hb := h1 (hsub huI)
    have hφ := kSepDensity_mul_speed (p := p) (k := k) hau0
    have hφ0 := kSepDensity_nonneg (p := p) (k := k) hau0
    calc kSepDensity p k (a u) * |deriv a u|
        ≤ kSepDensity p k (a u) * (Cv * a u ^ k * Pstar (a u) ^ (-p)) :=
          mul_le_mul_of_nonneg_left hb hφ0
      _ = Cv * (kSepDensity p k (a u) * (a u ^ k * Pstar (a u) ^ (-p))) := by ring
      _ = Cv := by rw [hφ, mul_one]
  have hupper := intervalIntegral.norm_integral_le_of_norm_le hst hae
    (intervalIntegrable_const (c := Cv))
  rw [hFTC, intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs] at hupper
  simp only [Function.comp_apply] at hupper
  rw [abs_of_nonpos (by linarith : s - t ≤ 0)]
  linarith

/-- **Lemma `allpairv4:separation`, time gap** (`allpairv4:timegap`, paper lines 20561–20602):
Along any locally AC slow path `a : I → [a₀, ∞)` with `|a'(t)| ≤ C_v a(t)^k P_*(a(t))^{-p}` a.e.,
every separated pair `|a s - a t| > 1` satisfies
`(8 e^{1/2})^{-p} / C_v * P_*(A_{s,t})^p A_{s,t}^{-k} ≤ |s - t|` with `A_{s,t} = max (a s) (a t)`. -/
theorem allpairv4_time_gap {p k Cv a₀ : ℝ} (hp : 0 < p) (hk : 0 ≤ k) (hCv : 0 < Cv) (ha₀ : 1 ≤ a₀)
    {I : Set ℝ} (hI : I.OrdConnected) {a : ℝ → ℝ}
    (hac : ∀ s ∈ I, ∀ t ∈ I, AbsolutelyContinuousOnInterval a s t)
    (hlow : ∀ t ∈ I, a₀ ≤ a t)
    (hspeed : ∀ᵐ t, t ∈ I → |deriv a t| ≤ Cv * a t ^ k * Pstar (a t) ^ (-p))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hsep : 1 < |a s - a t|) :
    (8 * Real.exp (1 / 2)) ^ (-p) / Cv *
        (Pstar (max (a s) (a t)) ^ p * max (a s) (a t) ^ (-k)) ≤ |s - t| := by
  have ha₀' : 0 < a₀ := by linarith
  set A := max (a s) (a t)
  set m := min (a s) (a t)
  have hmA : m + 1 ≤ A := by
    rcases le_total (a s) (a t) with h | h
    · simp only [A, m, max_eq_right h, min_eq_left h]
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hsep; linarith
    · simp only [A, m, max_eq_left h, min_eq_right h]
      rw [abs_of_nonneg (by linarith)] at hsep; linarith
  have hm1 : 1 ≤ m := le_trans ha₀ (le_min (hlow s hs) (hlow t ht))
  have hm0 : 0 < m := by linarith
  have hA0 : 0 < A := by linarith
  have hA1 : 0 < A - 1 := by linarith
  have hupper := kSepH_variation_le hCv ha₀ hI hac hlow hspeed hs ht
  have hdiff_eq : |kSepH p k a₀ (a t) - kSepH p k a₀ (a s)| = |kSepH p k a₀ A - kSepH p k a₀ m| := by
    rcases le_total (a s) (a t) with hl | hl
    · simp only [A, m, max_eq_right hl, min_eq_left hl]
    · simp only [A, m, max_eq_left hl, min_eq_right hl, abs_sub_comm]
  have hH_sub : (8 * Real.exp (1 / 2)) ^ (-p) * (Pstar A ^ p * A ^ (-k)) ≤
      kSepH p k a₀ A - kSepH p k a₀ m := by
    unfold kSepH
    rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_kSepDensity ha₀' hA0)
      (intervalIntegrable_kSepDensity ha₀' hm0)]
    rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_kSepDensity hm0 hA1)
      (intervalIntegrable_kSepDensity hA1 hA0)]
    have h1 : 0 ≤ ∫ v in m..(A - 1), kSepDensity p k v :=
      intervalIntegral.integral_nonneg (by linarith) fun v hv => kSepDensity_nonneg (by linarith [hv.1])
    have h2 : ∫ v in (A - 1)..A, (8 * Real.exp (1 / 2)) ^ (-p) * (Pstar A ^ p * A ^ (-k)) ≤
        ∫ v in (A - 1)..A, kSepDensity p k v := by
      apply intervalIntegral.integral_mono_on (by linarith) (by simp)
        (intervalIntegrable_kSepDensity hA1 hA0)
      intro v hv
      have hv1 : 1 ≤ v := by linarith [hv.1]
      have hv0 : 0 < v := by linarith
      have hc : 0 < 8 * Real.exp (1 / 2) := by positivity
      have hr := Pstar_unit_ratio hv1 hv.2 (by linarith [hv.1])
      have hpA := Pstar_pos hA0
      have h1' : Pstar A / (8 * Real.exp (1 / 2)) ≤ Pstar v := (div_le_iff₀ hc).mpr (by linarith)
      have h2' : (Pstar A / (8 * Real.exp (1 / 2))) ^ p ≤ Pstar v ^ p :=
        Real.rpow_le_rpow (div_nonneg hpA.le hc.le) h1' hp.le
      have h3' : (Pstar A / (8 * Real.exp (1 / 2))) ^ p =
          (8 * Real.exp (1 / 2)) ^ (-p) * Pstar A ^ p := by
        rw [Real.div_rpow hpA.le hc.le, Real.rpow_neg hc.le]; ring
      have h4' : A ^ (-k) ≤ v ^ (-k) := Real.rpow_le_rpow_of_nonpos hv0 hv.2 (by linarith)
      unfold kSepDensity
      calc (8 * Real.exp (1 / 2)) ^ (-p) * (Pstar A ^ p * A ^ (-k))
          = (Pstar A / (8 * Real.exp (1 / 2))) ^ p * A ^ (-k) := by rw [h3']; ring
        _ ≤ Pstar v ^ p * v ^ (-k) :=
            mul_le_mul h2' h4' (Real.rpow_nonneg hA0.le _) (Real.rpow_nonneg (Pstar_pos hv0).le _)
    rw [intervalIntegral.integral_const, smul_eq_mul, show A - (A - 1) = 1 by ring, one_mul] at h2
    linarith
  have hlower : (8 * Real.exp (1 / 2)) ^ (-p) * (Pstar A ^ p * A ^ (-k)) ≤ Cv * |s - t| :=
    hH_sub.trans ((le_abs_self _).trans (by rw [← hdiff_eq]; exact hupper))
  rw [div_mul_eq_mul_div, div_le_iff₀ hCv]
  linarith

/-- **Lemma `allpairv4:separation`, absorption** (`allpairv4:absorption`, paper lines 20574–20614):
For fixed `p, Cv, η, J, D, CP > 0` and `k, d ≥ 0`, there is a uniform threshold `a₁ ≥ 1`
(independent of `I`, `a`, `s`, `t`) such that for any `a₀ ≥ a₁`, any scale `P ≤ CP * Pstar`, and
any separated pair `|a s - a t| > 1`:
`exp (-η * a s * |s - t|) * (1 + A_{s,t})^d * exp (D * A_{s,t}) ≤ P (a s) ^ (-J)`. -/
theorem allpairv4_absorption {p k Cv η J D d CP : ℝ} (hp : 0 < p) (hk : 0 ≤ k) (hCv : 0 < Cv)
    (hη : 0 < η) (hJ : 0 < J) (hD : 0 < D) (hd : 0 ≤ d) (hCP : 0 < CP) :
    ∃ a₁ : ℝ, 1 ≤ a₁ ∧ ∀ a₀ : ℝ, a₁ ≤ a₀ → ∀ P : ℝ → ℝ,
      (∀ x, 1 ≤ x → 0 < P x ∧ P x ≤ CP * Pstar x) →
      ∀ (I : Set ℝ) (a : ℝ → ℝ), I.OrdConnected →
        (∀ s ∈ I, ∀ t ∈ I, AbsolutelyContinuousOnInterval a s t) →
        (∀ t ∈ I, a₀ ≤ a t) →
        (∀ᵐ t, t ∈ I → |deriv a t| ≤ Cv * a t ^ k * Pstar (a t) ^ (-p)) →
        ∀ s ∈ I, ∀ t ∈ I, 1 < |a s - a t| →
          Real.exp (-η * a s * |s - t|) * (1 + max (a s) (a t)) ^ d *
              Real.exp (D * max (a s) (a t)) ≤ P (a s) ^ (-J) := by
  set c := (8 * Real.exp (1 / 2)) ^ (-p) / Cv
  have hc0 : 0 < c := div_pos (Real.rpow_pos_of_pos (by positivity) _) hCv
  set K₁ := d + D + 3 * J / 2
  set K₀ := J * |Real.log (4 * CP)|
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₀0 : 0 ≤ K₀ := by positivity
  have htend := tendsto_exp_mul_div_rpow_atTop (k + 1) (p / 2) (by positivity)
  obtain ⟨A₁, hA₁⟩ := (htend.eventually_ge_atTop ((K₁ + K₀) / (η * c))).exists_forall_of_atTop
  refine ⟨max A₁ 1, le_max_right _ _, fun a₀ ha₀ P hP I a hI hac hlow hspeed s hs t ht hsep => ?_⟩
  have ha₀1 : 1 ≤ a₀ := le_trans (le_max_right _ _) ha₀
  set A := max (a s) (a t)
  have hgap := allpairv4_time_gap hp hk hCv ha₀1 hI hac hlow hspeed hs ht hsep
  have has : a₀ ≤ a s := hlow s hs
  have has1 : 1 ≤ a s := ha₀1.trans has
  have hAs : a s ≤ A := le_max_left _ _
  have hA_ge : a₀ + 1 ≤ A := by
    rcases le_total (a s) (a t) with h | h
    · simp only [A, max_eq_right h]
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hsep; linarith
    · simp only [A, max_eq_left h]
      rw [abs_of_nonneg (by linarith)] at hsep; linarith [hlow t ht]
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  have hAA₁ : A₁ ≤ A := by linarith [le_max_left A₁ 1]
  have hT0 : 0 ≤ |s - t| := abs_nonneg _
  have hpst : Real.exp (p / 2 * A) ≤ Pstar A ^ p := by
    have h1 : Real.exp (A / 2) ≤ Pstar A := by
      have hsq1 : 1 ≤ √A := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hA1
      have hpb := (Pstar_bounds hA1).1
      nlinarith [Real.exp_pos (A / 2)]
    calc Real.exp (p / 2 * A) = Real.exp (A / 2) ^ p := by
          rw [← Real.exp_mul]; congr 1; ring
      _ ≤ Pstar A ^ p := Real.rpow_le_rpow (Real.exp_pos _).le h1 hp.le
  have hAk : 0 < A ^ (-k) := Real.rpow_pos_of_pos hA0 _
  have hgap2 : c * (Real.exp (p / 2 * A) * A ^ (-k)) ≤ |s - t| :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpst hAk.le) hc0.le).trans hgap
  have hbig : (K₁ + K₀) / (η * c) ≤ Real.exp (p / 2 * A) / A ^ (k + 1) := hA₁ A hAA₁
  have hsplit : Real.exp (p / 2 * A) * A ^ (-k) = A * (Real.exp (p / 2 * A) / A ^ (k + 1)) := by
    rw [Real.rpow_add hA0, Real.rpow_one, Real.rpow_neg hA0.le]
    field_simp [(Real.rpow_pos_of_pos hA0 k).ne', hA0.ne']
  have hmain : K₁ * A + K₀ ≤ η * a s * |s - t| := by
    have h1 : (K₁ + K₀) * A ≤ η * c * (Real.exp (p / 2 * A) * A ^ (-k)) := by
      rw [hsplit]
      have hηc : 0 < η * c := mul_pos hη hc0
      rw [div_le_iff₀ hηc] at hbig
      nlinarith
    have h2 : η * c * (Real.exp (p / 2 * A) * A ^ (-k)) ≤ η * |s - t| := by
      have := mul_le_mul_of_nonneg_left hgap2 hη.le; linarith
    have h3 : η * |s - t| ≤ η * a s * |s - t| := by
      have := mul_le_mul_of_nonneg_left has1 (mul_nonneg hη.le hT0); linarith
    nlinarith
  obtain ⟨hP0, hPle⟩ := hP (a s) has1
  have hlogP : Real.log (P (a s)) ≤ Real.log (4 * CP) + 3 / 2 * A := by
    have h1 : Real.log (P (a s)) ≤ Real.log (CP * Pstar (a s)) := Real.log_le_log hP0 hPle
    have hPs_le : Pstar (a s) ≤ 4 * a s * Real.exp (a s / 2) := by
      have hsq : √(a s) ≤ a s := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      exact (Pstar_bounds has1).2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    have h2 : CP * Pstar (a s) ≤ CP * (4 * a s * Real.exp (a s / 2)) :=
      mul_le_mul_of_nonneg_left hPs_le hCP.le
    have h3 : Real.log (CP * Pstar (a s)) ≤ Real.log (CP * (4 * a s * Real.exp (a s / 2))) :=
      Real.log_le_log (mul_pos hCP (Pstar_pos (by linarith))) h2
    have h4 : Real.log (CP * (4 * a s * Real.exp (a s / 2))) =
        Real.log (4 * CP) + Real.log (a s) + a s / 2 := by
      rw [show CP * (4 * a s * Real.exp (a s / 2)) = (4 * CP) * a s * Real.exp (a s / 2) by ring,
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by positivity) (by linarith), Real.log_exp]
    have h5 : Real.log (a s) ≤ a s := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < a s); linarith
    linarith
  have hlog1A : Real.log (1 + A) ≤ A := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + A); linarith
  have hexp : d * Real.log (1 + A) + D * A + J * Real.log (P (a s)) ≤ η * a s * |s - t| := by
    have h1 : d * Real.log (1 + A) ≤ d * A := mul_le_mul_of_nonneg_left hlog1A hd
    have h2 : J * Real.log (P (a s)) ≤ J * |Real.log (4 * CP)| + 3 * J / 2 * A := by
      have := mul_le_mul_of_nonneg_left hlogP hJ.le
      have h3 : J * Real.log (4 * CP) ≤ J * |Real.log (4 * CP)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hJ.le
      linarith
    have : K₁ * A + K₀ = d * A + D * A + (J * |Real.log (4 * CP)| + 3 * J / 2 * A) := by
      simp only [K₁, K₀]; ring
    linarith
  rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 1 + A), Real.rpow_def_of_pos hP0,
    ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Local continuity of a path that is `AbsolutelyContinuousOnInterval` on every pair of points in
an `OrdConnected` set `I ⊆ ℝ`. -/
lemma continuousOn_of_ac_ordConnected {I : Set ℝ} {a : ℝ → ℝ}
    (hac : ∀ s ∈ I, ∀ t ∈ I, AbsolutelyContinuousOnInterval a s t) : ContinuousOn a I := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hleft : ∃ δL > 0, ∀ y ∈ I, y ≤ x → x - y < δL → dist (a y) (a x) < ε := by
    by_cases hL : ∃ l ∈ I, l < x
    · obtain ⟨l, hlI, hlx⟩ := hL
      have hcont := (hac l hlI x hx).continuousOn
      have hmem : x ∈ uIcc l x := right_mem_uIcc
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousWithinAt_iff.mp (hcont x hmem) ε hε
      refine ⟨min δ (x - l), lt_min hδ (by linarith), fun y hyI hyx hxy => ?_⟩
      have hyl : l ≤ y := by linarith [min_le_right δ (x - l)]
      have hy_u : y ∈ uIcc l x := by rw [uIcc_of_le hlx.le]; exact ⟨hyl, hyx⟩
      have hdist : dist y x < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith : y - x ≤ 0)]
        linarith [min_le_left δ (x - l)]
      exact hδ_prop hy_u hdist
    · push Not at hL
      refine ⟨1, one_pos, fun y hyI hyx _ => ?_⟩
      have heq : y = x := le_antisymm hyx (hL y hyI)
      subst heq; simpa using hε
  have hright : ∃ δR > 0, ∀ y ∈ I, x ≤ y → y - x < δR → dist (a y) (a x) < ε := by
    by_cases hR : ∃ r ∈ I, x < r
    · obtain ⟨r, hrI, hxr⟩ := hR
      have hcont := (hac x hx r hrI).continuousOn
      have hmem : x ∈ uIcc x r := left_mem_uIcc
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousWithinAt_iff.mp (hcont x hmem) ε hε
      refine ⟨min δ (r - x), lt_min hδ (by linarith), fun y hyI hxy hyr => ?_⟩
      have hy_r : y ≤ r := by linarith [min_le_right δ (r - x)]
      have hy_u : y ∈ uIcc x r := by rw [uIcc_of_le hxr.le]; exact ⟨hxy, hy_r⟩
      have hdist : dist y x < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ y - x)]
        linarith [min_le_left δ (r - x)]
      exact hδ_prop hy_u hdist
    · push Not at hR
      refine ⟨1, one_pos, fun y hyI hxy _ => ?_⟩
      have heq : y = x := le_antisymm (hR y hyI) hxy
      subst heq; simpa using hε
  obtain ⟨δL, hδL, hL⟩ := hleft
  obtain ⟨δR, hδR, hR⟩ := hright
  refine ⟨min δL δR, lt_min hδL hδR, fun y hyI hyd => ?_⟩
  rw [Real.dist_eq] at hyd
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonpos (by linarith)] at hyd
    exact hL y hyI hyx (lt_of_lt_of_le (by linarith) (min_le_left _ _))
  · rw [abs_of_nonneg (by linarith)] at hyd
    exact hR y hyI hxy (lt_of_lt_of_le (by linarith) (min_le_right _ _))

/-- Measurability of `{t ∈ E | 1 < |a t - a s|}` for any measurable `E ⊆ I` when `a` is
continuous on `I`. -/
lemma measurableSet_separated_subset {I E : Set ℝ} (hE : MeasurableSet E) (hEI : E ⊆ I)
    {a : ℝ → ℝ} (hcont : ContinuousOn a I) (s : ℝ) :
    MeasurableSet (E ∩ {t : ℝ | 1 < |a t - a s|}) := by
  have hcomp : ContinuousOn (fun t : ℝ => |a t - a s|) I :=
    (hcont.sub continuousOn_const).abs
  have hex : ∀ x ∈ I ∩ {t : ℝ | 1 < |a t - a s|},
      ∃ δ > 0, ∀ y ∈ I, y ∈ Metric.ball x δ → 1 < |a y - a s| := by
    intro x ⟨hxI, hx1⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hcomp x hxI
      (|a x - a s| - 1) (sub_pos.mpr hx1)
    refine ⟨δ, hδ, fun y hyI hyb => ?_⟩
    have hdist := hball y hyI hyb
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).1]
  choose δ hδ_pos hδ_prop using hex
  set U : Set ℝ := ⋃ (p : {x : ℝ // x ∈ I ∩ {t : ℝ | 1 < |a t - a s|}}), Metric.ball p.1 (δ p.1 p.2)
  have hU_open : IsOpen U := isOpen_iUnion fun p => Metric.isOpen_ball
  have heq : E ∩ {t : ℝ | 1 < |a t - a s|} = E ∩ U := by
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq, U, mem_iUnion]
    constructor
    · rintro ⟨htE, ht1⟩
      exact ⟨htE, ⟨t, ⟨hEI htE, ht1⟩⟩, Metric.mem_ball_self (hδ_pos t ⟨hEI htE, ht1⟩)⟩
    · rintro ⟨htE, ⟨x, hx⟩, htb⟩
      exact ⟨htE, hδ_prop x hx t (hEI htE) htb⟩
  rw [heq]
  exact hE.inter hU_open.measurableSet

/-- **Theorem `allpairv4:theorem`, admissibility of monomials (`allpairv4:monomial`), abstract form**:
For any `r, m, n : ℝ` and any differentiable positive `μ : ℝ → ℝ` with `|μ'(a)/μ(a)| ≤ C_μ` on
`[10, ∞)`, `𝒜(a) = P_*(a)^r * μ(a)^m * a^n` is positive and differentiable on `[10, ∞)` with
`|(log 𝒜)'(a)| ≤ |r| + |m| * C_μ + |n|`. -/
theorem allpairv4_monomial_abstract {μ μ' : ℝ → ℝ} {C_μ r m n : ℝ}
    (_hCμ : 0 ≤ C_μ)
    (hμ_pos : ∀ a, 10 ≤ a → 0 < μ a)
    (hμ_d : ∀ a, 10 ≤ a → HasDerivAt μ (μ' a) a)
    (hμ_bd : ∀ a, 10 ≤ a → |μ' a / μ a| ≤ C_μ) :
    let 𝒜 : ℝ → ℝ := fun a => Pstar a ^ r * μ a ^ m * a ^ n
    ∀ a, 10 ≤ a →
      0 < 𝒜 a ∧
      ∃ D : ℝ, HasDerivAt (fun x => Real.log (𝒜 x)) D a ∧
        |D| ≤ |r| + |m| * C_μ + |n| := by
  intro 𝒜 a ha
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < Pstar a := Pstar_pos ha0
  have hμ0 : 0 < μ a := hμ_pos a ha
  have hA0 : 0 < 𝒜 a :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hP0 r) (Real.rpow_pos_of_pos hμ0 m))
      (Real.rpow_pos_of_pos ha0 n)
  refine ⟨hA0, ?_⟩
  have hP_d : HasDerivAt Pstar (Pstar a * (1 / 2 + 1 / (2 * a)) + 1) a := hasDerivAt_Pstar ha0
  have hP_log_bd : |(Pstar a * (1 / 2 + 1 / (2 * a)) + 1) / Pstar a| ≤ 1 := by
    have hP4 : a ^ 4 / 384 ≤ Pstar a := Pstar_ge_pow4 (by linarith)
    have h2a : 2 * a ≤ Pstar a := by
      have : 2 * a ≤ a ^ 4 / 384 := by nlinarith [sq_nonneg (a - 10), sq_nonneg a]
      linarith
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hP0]
    have h1 : 1 / (2 * a) ≤ 1 / 20 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 1 ≤ Pstar a / 20 := by linarith
    have h3 : Pstar a * (1 / 2 + 1 / (2 * a)) ≤ Pstar a * (1 / 2 + 1 / 20) :=
      mul_le_mul_of_nonneg_left (by linarith) hP0.le
    linarith
  have h1 : HasDerivAt (fun x => Pstar x ^ r) ((Pstar a * (1 / 2 + 1 / (2 * a)) + 1) * r * Pstar a ^ (r - 1)) a :=
    hP_d.rpow_const (Or.inl hP0.ne')
  have h2 : HasDerivAt (fun x => μ x ^ m) (μ' a * m * μ a ^ (m - 1)) a :=
    (hμ_d a ha).rpow_const (Or.inl hμ0.ne')
  have h3 : HasDerivAt (fun x => x ^ n) (1 * n * a ^ (n - 1)) a :=
    (hasDerivAt_id a).rpow_const (Or.inl ha0.ne')
  have hprod : HasDerivAt 𝒜
      ((((Pstar a * (1 / 2 + 1 / (2 * a)) + 1) * r * Pstar a ^ (r - 1)) * μ a ^ m +
          Pstar a ^ r * (μ' a * m * μ a ^ (m - 1))) * a ^ n +
        (Pstar a ^ r * μ a ^ m) * (1 * n * a ^ (n - 1))) a :=
    (h1.fun_mul h2).fun_mul h3
  set D : ℝ := r * ((Pstar a * (1 / 2 + 1 / (2 * a)) + 1) / Pstar a) + m * (μ' a / μ a) + n * (1 / a)
  refine ⟨D, ?_, ?_⟩
  · refine (hprod.log hA0.ne').congr_deriv ?_
    simp only [𝒜, D]
    rw [Real.rpow_sub_one hP0.ne', Real.rpow_sub_one hμ0.ne', Real.rpow_sub_one ha0.ne']
    have hPr : Pstar a ^ r ≠ 0 := (Real.rpow_pos_of_pos hP0 r).ne'
    have hμm : μ a ^ m ≠ 0 := (Real.rpow_pos_of_pos hμ0 m).ne'
    have han : a ^ n ≠ 0 := (Real.rpow_pos_of_pos ha0 n).ne'
    field_simp [hP0.ne', hμ0.ne', ha0.ne', hPr, hμm, han]
  · have ha_inv : |1 / a| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one ha0]; linarith
    calc |D| ≤ |r * ((Pstar a * (1 / 2 + 1 / (2 * a)) + 1) / Pstar a) + m * (μ' a / μ a)| +
            |n * (1 / a)| := abs_add_le _ _
      _ ≤ |r * ((Pstar a * (1 / 2 + 1 / (2 * a)) + 1) / Pstar a)| + |m * (μ' a / μ a)| +
            |n * (1 / a)| := add_le_add (abs_add_le _ _) le_rfl
      _ = |r| * |(Pstar a * (1 / 2 + 1 / (2 * a)) + 1) / Pstar a| + |m| * |μ' a / μ a| +
            |n| * |1 / a| := by rw [abs_mul, abs_mul, abs_mul]
      _ ≤ |r| * 1 + |m| * C_μ + |n| * 1 :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hP_log_bd (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hμ_bd a ha) (abs_nonneg _)))
            (mul_le_mul_of_nonneg_left ha_inv (abs_nonneg _))
      _ = |r| + |m| * C_μ + |n| := by ring

/-- **Theorem `allpairv4:theorem`, unconditional monomial admissibility (`allpairv4:monomial`) for
the constructed family `hF : ColdFamily K K'`**:
For EVERY real triple `(r, m, n)` and every `ν ∈ [1/2, 1]`, at all large `β ≥ β₁`, the monomial
amplitude `𝒜(β) = P_b(a(β))^r * μ(β)^m * a(β)^n` is strictly positive, differentiable, and obeys
the exact logarithmic `a`-ratio bound
`|log 𝒜(β_t) - log 𝒜(β_s)| ≤ C_A * |a(β_t) - a(β_s)|`
and `𝒜(β_t) ≤ exp (C_A * |a(β_t) - a(β_s)|) * 𝒜(β_s)`
with `C_A = (5 / 3) * |r| + (25 / 9) * |m| + (11 / 9) * |n|`. -/
theorem allpairv4_monomial_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') (r m n : ℝ) :
    let C_A : ℝ := (5 / 3) * |r| + (25 / 9) * |m| + (11 / 9) * |n|
    ∃ β₁ > 0, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let af : ℝ → ℝ := fun β => (mZero K K' β ν).2.2.2.1
      let μf : ℝ → ℝ := fun β => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1
      let 𝒜 : ℝ → ℝ := fun β => Pstar (af β) ^ r * μf β ^ m * af β ^ n
      (∀ β ≥ β₁, 0 < 𝒜 β ∧ ∃ D : ℝ, HasDerivAt (fun b => Real.log (𝒜 (Real.exp b))) D (Real.log β) ∧
        |D| ≤ (9 / 5) * C_A) ∧
      (∀ βs βt : ℝ, β₁ ≤ βs → β₁ ≤ βt →
        |Real.log (𝒜 βt) - Real.log (𝒜 βs)| ≤ C_A * |af βt - af βs| ∧
        𝒜 βt ≤ Real.exp (C_A * |af βt - af βs|) * 𝒜 βs) := by
  intro C_A
  obtain ⟨βC, hC1⟩ := fixedCut_C1 hF
  obtain ⟨βA, hA_asm⟩ := asm_facts hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  set β₁ : ℝ := max (max βC 1) (max βA βZ)
  have hβ₁0 : 0 < β₁ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨β₁, hβ₁0, fun ν hν => ?_⟩
  set af : ℝ → ℝ := fun β => (mZero K K' β ν).2.2.2.1
  set μf : ℝ → ℝ := fun β => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1
  set 𝒜 : ℝ → ℝ := fun β => Pstar (af β) ^ r * μf β ^ m * af β ^ n
  have hloc : ∀ b : ℝ, β₁ ≤ Real.exp b →
      0 < 𝒜 (Real.exp b) ∧
      ∃ da dlog : ℝ,
        HasDerivAt (fun s => af (Real.exp s)) da b ∧
        9 / 5 ≤ da ∧
        HasDerivAt (fun s => Real.log (𝒜 (Real.exp s))) dlog b ∧
        |dlog| ≤ (9 / 5) * C_A := by
    intro b hb
    set β := Real.exp b
    have hβC : βC ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
    have hβA : βA ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
    have hβZ : βZ ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
    obtain ⟨a', _, μ', P', ha_d, ha_lo, ha_hi, _, _, hμ_d, hμ_bd, hμ_pos, hP_d, hP_bd, hP_pos⟩ :=
      hC1 β hβC ν hν
    obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
    have Fa := hA_asm β hβA ν hν _ hy hy0
    have ha1 : 1 ≤ af β := by linarith [Fa.ha]
    have ha0 : 0 < af β := by linarith
    have hA_pos : 0 < 𝒜 β :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos hP_pos r) (Real.rpow_pos_of_pos hμ_pos m))
        (Real.rpow_pos_of_pos ha0 n)
    have ha_b : HasDerivAt (fun s => af (Real.exp s)) (a' * β) b := by
      simpa only [Function.comp_def] using ha_d.comp b (Real.hasDerivAt_exp b)
    have hμ_b : HasDerivAt (fun s => μf (Real.exp s)) (μ' * β) b := by
      simpa only [Function.comp_def] using hμ_d.comp b (Real.hasDerivAt_exp b)
    have hP_b : HasDerivAt (fun s => Pstar (af (Real.exp s))) (P' * β) b := by
      simpa only [Function.comp_def] using hP_d.comp b (Real.hasDerivAt_exp b)
    have h1 := hP_b.rpow_const (p := r) (Or.inl hP_pos.ne')
    have h2 := hμ_b.rpow_const (p := m) (Or.inl hμ_pos.ne')
    have h3 := ha_b.rpow_const (p := n) (Or.inl ha0.ne')
    have hprod := (h1.fun_mul h2).fun_mul h3
    set dlog : ℝ := r * (β * P' / Pstar (af β)) + m * (β * μ' / μf β) + n * (β * a' / af β)
    have hdlog : HasDerivAt (fun s => Real.log (𝒜 (Real.exp s))) dlog b := by
      refine (hprod.log hA_pos.ne').congr_deriv ?_
      change ((P' * β * r * Pstar (af β) ^ (r - 1) * μf β ^ m +
          Pstar (af β) ^ r * (μ' * β * m * μf β ^ (m - 1))) * af β ^ n +
        Pstar (af β) ^ r * μf β ^ m * (a' * β * n * af β ^ (n - 1))) /
          (Pstar (af β) ^ r * μf β ^ m * af β ^ n) =
        r * (β * P' / Pstar (af β)) + m * (β * μ' / μf β) + n * (β * a' / af β)
      have hP0' : Pstar (af β) ≠ 0 := hP_pos.ne'
      have hμ0' : μf β ≠ 0 := hμ_pos.ne'
      have ha0' : af β ≠ 0 := ha0.ne'
      rw [Real.rpow_sub_one hP0', Real.rpow_sub_one hμ0', Real.rpow_sub_one ha0']
      have hPr : Pstar (af β) ^ r ≠ 0 := (Real.rpow_pos_of_pos hP_pos r).ne'
      have hμm : μf β ^ m ≠ 0 := (Real.rpow_pos_of_pos hμ_pos m).ne'
      have han : af β ^ n ≠ 0 := (Real.rpow_pos_of_pos ha0 n).ne'
      field_simp [hP0', hμ0', ha0', hPr, hμm, han]
    have hP_r : |β * P' / Pstar (af β)| ≤ 3 := by
      rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos]; exact hP_bd
    have hμ_r : |β * μ' / μf β| ≤ 5 := by
      rw [abs_div, abs_of_pos hμ_pos, div_le_iff₀ hμ_pos]; exact hμ_bd
    have ha_r : |β * a' / af β| ≤ 11 / 5 := by
      rw [abs_div, abs_of_pos ha0, div_le_iff₀ ha0, abs_of_pos (by linarith)]
      have : 11 / 5 * 1 ≤ 11 / 5 * af β := mul_le_mul_of_nonneg_left ha1 (by norm_num)
      linarith
    have hdlog_bd : |dlog| ≤ (9 / 5) * C_A := by
      have hCA_eq : (9 / 5) * C_A = 3 * |r| + 5 * |m| + (11 / 5) * |n| := by simp only [C_A]; ring
      rw [hCA_eq]
      calc |dlog| ≤ |r * (β * P' / Pstar (af β)) + m * (β * μ' / μf β)| + |n * (β * a' / af β)| :=
              abs_add_le _ _
        _ ≤ |r * (β * P' / Pstar (af β))| + |m * (β * μ' / μf β)| + |n * (β * a' / af β)| :=
              add_le_add (abs_add_le _ _) le_rfl
        _ = |r| * |β * P' / Pstar (af β)| + |m| * |β * μ' / μf β| + |n| * |β * a' / af β| := by
              rw [abs_mul, abs_mul, abs_mul]
        _ ≤ |r| * 3 + |m| * 5 + |n| * (11 / 5) :=
              add_le_add (add_le_add (mul_le_mul_of_nonneg_left hP_r (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hμ_r (abs_nonneg _)))
                (mul_le_mul_of_nonneg_left ha_r (abs_nonneg _))
        _ = 3 * |r| + 5 * |m| + 11 / 5 * |n| := by ring
    exact ⟨hA_pos, a' * β, dlog, ha_b, by linarith, hdlog, hdlog_bd⟩
  constructor
  · intro β hβ
    have hβ0 : 0 < β := lt_of_lt_of_le hβ₁0 hβ
    obtain ⟨hpos, _, dlog, _, _, hdlog, hbd⟩ := hloc (Real.log β) (by rwa [Real.exp_log hβ0])
    rw [Real.exp_log hβ0] at hpos
    exact ⟨hpos, dlog, hdlog, hbd⟩
  · intro βs βt hβs hβt
    have hβs0 : 0 < βs := lt_of_lt_of_le hβ₁0 hβs
    have hβt0 : 0 < βt := lt_of_lt_of_le hβ₁0 hβt
    set bs := Real.log βs
    set bt := Real.log βt
    set lo := min bs bt
    set hi := max bs bt
    have hlo_ge : β₁ ≤ Real.exp lo := by
      rcases le_total bs bt with h | h
      · rw [show lo = bs from min_eq_left h, Real.exp_log hβs0]; exact hβs
      · rw [show lo = bt from min_eq_right h, Real.exp_log hβt0]; exact hβt
    have hmem_s : bs ∈ Icc lo hi := ⟨min_le_left _ _, le_max_left _ _⟩
    have hmem_t : bt ∈ Icc lo hi := ⟨min_le_right _ _, le_max_right _ _⟩
    have hlog_lip : |Real.log (𝒜 βt) - Real.log (𝒜 βs)| ≤ (9 / 5) * C_A * |bt - bs| := by
      have h := lip_of_local_deriv (g := fun s => Real.log (𝒜 (Real.exp s))) (lo := lo) (hi := hi)
        (C := (9 / 5) * C_A)
        (fun b hb => by
          obtain ⟨-, -, dlog, -, -, hdlog, hbd⟩ := hloc b (hlo_ge.trans (Real.exp_le_exp.mpr hb.1))
          exact ⟨dlog, hdlog, hbd⟩)
        hmem_s hmem_t
      simpa only [bs, bt, Real.exp_log hβs0, Real.exp_log hβt0] using h
    have ha_lower : (9 / 5) * |bt - bs| ≤ |af βt - af βs| := by
      have hsub_le : ∀ x y : ℝ, x ∈ Icc lo hi → y ∈ Icc lo hi → x ≤ y →
          (9 / 5) * (y - x) ≤ af (Real.exp y) - af (Real.exp x) := by
        intro x y hx hy hxy
        have hm := sub_le_sub_of_hasDerivAt_le (φ := fun s => (9 / 5) * s) (φ' := fun _ => 9 / 5)
          (ψ := fun s => af (Real.exp s)) (ψ' := fun s => deriv (fun u => af (Real.exp u)) s) hxy
          (fun s _ => by simpa using (hasDerivAt_id s).const_mul (9 / 5 : ℝ))
          (fun s hs => by
            obtain ⟨-, da, -, hda, -, -, -⟩ :=
              hloc s (hlo_ge.trans (Real.exp_le_exp.mpr (hx.1.trans hs.1)))
            rw [hda.deriv]; exact hda)
          (fun s hs => by
            obtain ⟨-, da, -, hda, hda_lo, -, -⟩ :=
              hloc s (hlo_ge.trans (Real.exp_le_exp.mpr (hx.1.trans hs.1)))
            rw [hda.deriv]; exact hda_lo)
        linarith
      rcases le_total bs bt with hst | hts
      · have h1 := hsub_le bs bt hmem_s hmem_t hst
        simp only [bs, bt, Real.exp_log hβs0, Real.exp_log hβt0] at h1
        rw [abs_of_nonneg (by linarith : 0 ≤ bt - bs),
          abs_of_nonneg (by linarith : 0 ≤ af βt - af βs)]
        exact h1
      · have h1 := hsub_le bt bs hmem_t hmem_s hts
        simp only [bs, bt, Real.exp_log hβs0, Real.exp_log hβt0] at h1
        rw [abs_of_nonpos (by linarith : bt - bs ≤ 0),
          abs_of_nonpos (by linarith : af βt - af βs ≤ 0)]
        linarith
    have hCA0 : 0 ≤ C_A := by positivity
    have hdiff_log : |Real.log (𝒜 βt) - Real.log (𝒜 βs)| ≤ C_A * |af βt - af βs| := by
      calc |Real.log (𝒜 βt) - Real.log (𝒜 βs)|
          ≤ (9 / 5) * C_A * |bt - bs| := hlog_lip
        _ = C_A * ((9 / 5) * |bt - bs|) := by ring
        _ ≤ C_A * |af βt - af βs| := mul_le_mul_of_nonneg_left ha_lower hCA0
    have hAs_pos : 0 < 𝒜 βs := by
      have h := (hloc bs (by rwa [Real.exp_log hβs0])).1; rwa [Real.exp_log hβs0] at h
    have hAt_pos : 0 < 𝒜 βt := by
      have h := (hloc bt (by rwa [Real.exp_log hβt0])).1; rwa [Real.exp_log hβt0] at h
    refine ⟨hdiff_log, ?_⟩
    have h1 : Real.log (𝒜 βt) ≤ C_A * |af βt - af βs| + Real.log (𝒜 βs) := by
      linarith [(abs_le.mp hdiff_log).2]
    calc 𝒜 βt = Real.exp (Real.log (𝒜 βt)) := (Real.exp_log hAt_pos).symm
      _ ≤ Real.exp (C_A * |af βt - af βs| + Real.log (𝒜 βs)) := Real.exp_le_exp.mpr h1
      _ = Real.exp (C_A * |af βt - af βs|) * 𝒜 βs := by rw [Real.exp_add, Real.exp_log hAs_pos]

set_option maxHeartbeats 1200000 in
/-- **Theorem `allpairv4:theorem`** (*All-pair frozen convolutions of actual sources*, paper lines
20632–20763):
Under the slow-path bound (`allpairv4:speed`) with `p > 0`, `k ≥ 0`, `C_v > 0`, an admissible
amplitude `𝒜 > 0` with `|(log 𝒜)'| ≤ C_A`, measurable `h : ℝ → ℂ` with `‖h t‖ ≤ B * 𝒜 (a t)`,
and a physical source `g : ℝ → 𝒳` satisfying:
- nearby prepared representation `g t = ι_𝒢 (g_prep t)` with `‖g_prep t‖_𝒢 ≤ N_g * (1 + a_s)^{d_g}`
  when `|a t - a s| ≤ 1`, and
- global ordinary bound `‖g t‖_𝒳 ≤ N_g * (1 + a t)^{d_g}` (which follows from the physical
  envelope `|g(a_t)(x)| ≤ N(a_t)(1 + x)^3` via `gaussian_poly_moment_uniform`),

and a frozen kernel `K_s : ℝ → 𝒳 →L[ℂ] 𝒴` (reduced or full artificial, at any allowed rate) with
prepared (`K_s ∘ ι_𝒢`) and ordinary (`K_s`) weighted moments at exponential rate `c_f > 0`,
put `c_* = c_f / 2`. For every `q : ℕ`, `0 ≤ σ < c_*`, `J > 0`, and EVERY measurable subset
`E ⊆ I` (with a uniform threshold `a₁ ≥ 1` independent of `I`, `E`, `a`, `h`, `B`, `s`):
1. The unweighted vector convolution `t ↦ K_s (s - t) (h t • g t)` is Bochner integrable on `E`,
   and the weighted norm `|s - t|^q e^{σ a_s |s - t|} ‖K_s (s - t) (h t • g t)‖` is integrable on `E`.
2. (`allpairv4:far`): On `E ∩ {t | 1 < |a t - a s|}`, the integral is bounded by
   `M_ord * N_g * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q)`.
3. (`allpairv4:convolution`): On all of `E`, the integral is bounded by
   `(exp C_A * M_prep * (1 + a s) ^ d_g + M_ord * N_g) * B * 𝒜 (a s) / (P (a s) * a s ^ q)`
   (taking `J = 1` for the separated part, or general `J ≥ 1`). -/
theorem allpairv4_theorem
    {𝒢 𝒳 𝒴 : Type*}
    [NormedAddCommGroup 𝒢] [NormedSpace ℂ 𝒢]
    [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳]
    [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴]
    {p k Cv c_f C_A d_g CP J : ℝ}
    (hp : 0 < p) (hk : 0 ≤ k) (hCv : 0 < Cv) (hcf : 0 < c_f)
    (hCA : 0 ≤ C_A) (hdg : 0 ≤ d_g) (hCP : 0 < CP) (hJ : 1 ≤ J) :
    let c_star : ℝ := c_f / 2
    ∃ a₁ : ℝ, 1 ≤ a₁ ∧
      ∀ (a₀ : ℝ), a₁ ≤ a₀ →
      ∀ (P : ℝ → ℝ), (∀ x, 1 ≤ x → 1 ≤ P x ∧ P x ≤ CP * Pstar x) →
      ∀ (𝒜 𝒜' : ℝ → ℝ),
        (∀ x, 0 < 𝒜 x) → (∀ x, HasDerivAt 𝒜 (𝒜' x) x) → (∀ x, |𝒜' x / 𝒜 x| ≤ C_A) →
      ∀ (I E : Set ℝ), I.OrdConnected → MeasurableSet E → E ⊆ I →
      ∀ (a : ℝ → ℝ),
        (∀ u ∈ I, ∀ v ∈ I, AbsolutelyContinuousOnInterval a u v) →
        (∀ t ∈ I, a₀ ≤ a t) →
        (∀ᵐ t, t ∈ I → |deriv a t| ≤ Cv * a t ^ k * Pstar (a t) ^ (-p)) →
      ∀ (s : ℝ), s ∈ I →
      ∀ (B N_g : ℝ) (M_prep M_ord : ℕ → ℝ),
        0 ≤ B → 1 ≤ N_g → (∀ q, 0 ≤ M_prep q) → (∀ q, 0 ≤ M_ord q) →
      ∀ (h : ℝ → ℂ), AEStronglyMeasurable h (volume.restrict E) →
        (∀ t ∈ E, ‖h t‖ ≤ B * 𝒜 (a t)) →
      ∀ (ιG : 𝒢 →L[ℂ] 𝒳) (g : ℝ → 𝒳) (g_prep : ℝ → 𝒢),
        AEStronglyMeasurable g (volume.restrict E) →
        (∀ t ∈ E, |a t - a s| ≤ 1 → g t = ιG (g_prep t) ∧ ‖g_prep t‖ ≤ N_g * (1 + a s) ^ d_g) →
        (∀ t ∈ E, ‖g t‖ ≤ N_g * (1 + a t) ^ d_g) →
      ∀ (K_s : ℝ → 𝒳 →L[ℂ] 𝒴),
        AEStronglyMeasurable K_s volume →
        -- Prepared kernel moments at rate `c_f` for all `q : ℕ`
        (∀ q : ℕ, Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp ιG‖) volume) →
        (∀ q : ℕ, (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp ιG‖) ≤
          M_prep q / (P (a s) * a s ^ q)) →
        -- Ordinary kernel moments at rate `c_f` for all `q : ℕ`
        (∀ q : ℕ, Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) volume) →
        (∀ q : ℕ, (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) ≤
          M_ord q * P (a s) / a s ^ q) →
        -- Conclusions: Bochner integrability + for every `q : ℕ` and `0 ≤ σ < c_*`: weighted integrability,
        -- separated (`allpairv4:far`), and full (`allpairv4:convolution`) bounds
        IntegrableOn (fun t : ℝ => K_s (s - t) (h t • g t)) E volume ∧
        ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_star →
          IntegrableOn (fun t : ℝ => |s - t| ^ q * Real.exp (σ * a s * |s - t|) *
            ‖K_s (s - t) (h t • g t)‖) E volume ∧
          (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) ≤
            M_ord q * N_g * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) ∧
          (∫ t in E,
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) ≤
            (Real.exp C_A * M_prep q * N_g * (1 + a s) ^ d_g + M_ord q * N_g) *
              B * 𝒜 (a s) / (P (a s) * a s ^ q) := by
  intro c_star
  set η : ℝ := c_f / 2
  have hη : 0 < η := by positivity
  obtain ⟨a₁, ha₁_1, habs⟩ := allpairv4_absorption hp hk hCv hη (J := J + 1) (by linarith)
    (D := C_A + 1) (by linarith) hdg hCP
  refine ⟨a₁, ha₁_1, fun a₀ ha₀ P hP 𝒜 𝒜' h𝒜0 h𝒜d h𝒜b I E hI hE hEI a hac hlow hspeed s hs
      B N_g M_prep M_ord hB hNg hMp hMo h hh_m hh_bd ιG g g_prep hg_m hg_near hg_ord
      K_s hKs_m hKp_int hKp_bd hKo_int hKo_bd => ?_⟩
  have has_ge : a₀ ≤ a s := hlow s hs
  have has1 : 1 ≤ a s := (ha₁_1.trans ha₀).trans has_ge
  have has0 : 0 < a s := by linarith
  obtain ⟨hPs1, _⟩ := hP (a s) has1
  have hPs0 : 0 < P (a s) := by linarith
  have h𝒜s0 : 0 < 𝒜 (a s) := h𝒜0 (a s)
  have hcont_a : ContinuousOn a I := continuousOn_of_ac_ordConnected hac
  set E_far : Set ℝ := E ∩ {t : ℝ | 1 < |a t - a s|}
  set E_near : Set ℝ := E ∩ {t : ℝ | |a t - a s| ≤ 1}
  have hE_far_m : MeasurableSet E_far := measurableSet_separated_subset hE hEI hcont_a s
  have hE_near_m : MeasurableSet E_near := by
    have heq : E_near = E \ E_far := by
      ext t
      simp only [E_near, E_far, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]
      constructor
      · rintro ⟨htE, hle⟩; exact ⟨htE, fun h => not_lt_of_ge hle h.2⟩
      · rintro ⟨htE, hnot⟩; exact ⟨htE, not_lt.mp fun hlt => hnot ⟨htE, hlt⟩⟩
    rw [heq]; exact hE.diff hE_far_m
  have hE_union : E = E_near ∪ E_far := by
    ext t; simp only [E_near, E_far, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro ht; rcases le_or_gt |a t - a s| 1 with h1 | h1
      · exact Or.inl ⟨ht, h1⟩
      · exact Or.inr ⟨ht, h1⟩
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hE_disj : Disjoint E_near E_far :=
    Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge (mem_ofPred_eq.mp h1.2) (mem_ofPred_eq.mp h2.2)
  have hKs_sub_m : AEStronglyMeasurable (fun t : ℝ => K_s (s - t)) (volume.restrict E) := by
    have h1 : AEStronglyMeasurable (fun t : ℝ => K_s (s - t)) volume :=
      hKs_m.comp_measurePreserving (Measure.measurePreserving_sub_left volume s)
    exact h1.restrict
  have hvec_m : AEStronglyMeasurable (fun t : ℝ => K_s (s - t) (h t • g t)) (volume.restrict E) :=
    (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := 𝒳) (F := 𝒴)).continuous.comp_aestronglyMeasurable
      (hKs_sub_m.prodMk (hh_m.smul hg_m))
  set C_near : ℝ := Real.exp C_A * N_g * (1 + a s) ^ d_g * B * 𝒜 (a s)
  set C_far : ℝ := N_g * B * 𝒜 (a s) * P (a s) ^ (-(J + 1))
  -- Core pointwise norm bounds (independent of `q`, `σ`)
  have hnear_norm : ∀ t ∈ E_near, ‖K_s (s - t) (h t • g t)‖ ≤ C_near * ‖(K_s (s - t)).comp ιG‖ := by
    intro t ⟨htE, ht_near⟩
    obtain ⟨hgt, hgp⟩ := hg_near t htE ht_near
    have hArat : 𝒜 (a t) ≤ Real.exp C_A * 𝒜 (a s) := by
      have h1 := amplitude_ratio h𝒜0 h𝒜d h𝒜b (x := a s) (y := a t)
      have h2 : Real.exp (C_A * |a t - a s|) ≤ Real.exp C_A :=
        Real.exp_le_exp.mpr (mul_le_of_le_one_right hCA ht_near)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 h𝒜s0.le)
    have hht : ‖h t‖ ≤ B * (Real.exp C_A * 𝒜 (a s)) :=
      (hh_bd t htE).trans (mul_le_mul_of_nonneg_left hArat hB)
    rw [hgt, map_smul, norm_smul]
    have h1 : ‖K_s (s - t) (ιG (g_prep t))‖ ≤ ‖(K_s (s - t)).comp ιG‖ * (N_g * (1 + a s) ^ d_g) :=
      (((K_s (s - t)).comp ιG).le_opNorm (g_prep t)).trans
        (mul_le_mul_of_nonneg_left hgp (norm_nonneg _))
    calc ‖h t‖ * ‖K_s (s - t) (ιG (g_prep t))‖
        ≤ (B * (Real.exp C_A * 𝒜 (a s))) *
            (‖(K_s (s - t)).comp ιG‖ * (N_g * (1 + a s) ^ d_g)) :=
          mul_le_mul hht h1 (norm_nonneg _) (by positivity)
      _ = C_near * ‖(K_s (s - t)).comp ιG‖ := by simp only [C_near]; ring
  have hfar_norm : ∀ t ∈ E_far,
      ‖K_s (s - t) (h t • g t)‖ ≤ C_far * Real.exp (η * a s * |s - t|) * ‖K_s (s - t)‖ := by
    intro t ⟨htE, ht_far⟩
    have htI : t ∈ I := hEI htE
    have hsep' : 1 < |a s - a t| := by rwa [abs_sub_comm]
    have habs_st := habs a₀ ha₀ P (fun x hx => ⟨lt_of_lt_of_le one_pos (hP x hx).1, (hP x hx).2⟩)
      I a hI hac hlow hspeed s hs t htI hsep'
    set A := max (a s) (a t)
    have hdiff_le_A : |a t - a s| ≤ A := by
      have hat_nonneg : 0 ≤ a t := le_trans (by linarith) (hlow t htI)
      rw [abs_le]; constructor <;> linarith [le_max_left (a s) (a t), le_max_right (a s) (a t)]
    have hArat : 𝒜 (a t) ≤ Real.exp ((C_A + 1) * A) * 𝒜 (a s) := by
      have h1 := amplitude_ratio h𝒜0 h𝒜d h𝒜b (x := a s) (y := a t)
      have hA0 : 0 ≤ A := le_trans has0.le (le_max_left _ _)
      exact h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) h𝒜s0.le)
    have hpow_le : (1 + a t) ^ d_g ≤ (1 + A) ^ d_g :=
      Real.rpow_le_rpow (by linarith [hlow t htI, ha₁_1.trans ha₀]) (by linarith [le_max_right (a s) (a t)]) hdg
    have hprod_abs : (1 + a t) ^ d_g * Real.exp ((C_A + 1) * A) ≤
        P (a s) ^ (-(J + 1)) * Real.exp (η * a s * |s - t|) := by
      have h1 : Real.exp (-η * a s * |s - t|) * ((1 + a t) ^ d_g * Real.exp ((C_A + 1) * A)) ≤
          P (a s) ^ (-(J + 1)) := by
        calc Real.exp (-η * a s * |s - t|) * ((1 + a t) ^ d_g * Real.exp ((C_A + 1) * A))
            ≤ Real.exp (-η * a s * |s - t|) * ((1 + A) ^ d_g * Real.exp ((C_A + 1) * A)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le)
                (Real.exp_pos _).le
          _ = Real.exp (-η * a s * |s - t|) * (1 + A) ^ d_g * Real.exp ((C_A + 1) * A) := by ring
          _ ≤ P (a s) ^ (-(J + 1)) := habs_st
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (η * a s * |s - t|)).le
      have hcancel : Real.exp (-η * a s * |s - t|) * Real.exp (η * a s * |s - t|) = 1 := by
        rw [← Real.exp_add]; simp [neg_mul]
      have h3 : Real.exp (-η * a s * |s - t|) * ((1 + a t) ^ d_g * Real.exp ((C_A + 1) * A)) *
          Real.exp (η * a s * |s - t|) = (1 + a t) ^ d_g * Real.exp ((C_A + 1) * A) := by
        calc _ = (Real.exp (-η * a s * |s - t|) * Real.exp (η * a s * |s - t|)) *
              ((1 + a t) ^ d_g * Real.exp ((C_A + 1) * A)) := by ring
          _ = _ := by rw [hcancel, one_mul]
      linarith
    rw [map_smul, norm_smul]
    have h1 : ‖K_s (s - t) (g t)‖ ≤ ‖K_s (s - t)‖ * (N_g * (1 + a t) ^ d_g) :=
      ((K_s (s - t)).le_opNorm (g t)).trans (mul_le_mul_of_nonneg_left (hg_ord t htE) (norm_nonneg _))
    have h2 : ‖h t‖ ≤ B * (Real.exp ((C_A + 1) * A) * 𝒜 (a s)) :=
      (hh_bd t htE).trans (mul_le_mul_of_nonneg_left hArat hB)
    calc ‖h t‖ * ‖K_s (s - t) (g t)‖
        ≤ (B * (Real.exp ((C_A + 1) * A) * 𝒜 (a s))) *
            (‖K_s (s - t)‖ * (N_g * (1 + a t) ^ d_g)) :=
          mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = (N_g * B * 𝒜 (a s)) * ((1 + a t) ^ d_g * Real.exp ((C_A + 1) * A)) * ‖K_s (s - t)‖ := by ring
      _ ≤ (N_g * B * 𝒜 (a s)) * (P (a s) ^ (-(J + 1)) * Real.exp (η * a s * |s - t|)) *
            ‖K_s (s - t)‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod_abs (by positivity)) (norm_nonneg _)
      _ = C_far * Real.exp (η * a s * |s - t|) * ‖K_s (s - t)‖ := by simp only [C_far]; ring
  -- Main proof for arbitrary `(q, σ)`
  have hmain : ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_star →
      IntegrableOn (fun t : ℝ => |s - t| ^ q * Real.exp (σ * a s * |s - t|) *
        ‖K_s (s - t) (h t • g t)‖) E volume ∧
      (∫ t in E_far, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) ≤
        M_ord q * N_g * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) ∧
      (∫ t in E, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) ≤
        (Real.exp C_A * M_prep q * N_g * (1 + a s) ^ d_g + M_ord q * N_g) *
          B * 𝒜 (a s) / (P (a s) * a s ^ q) := by
    intro q σ hσ0 hσlt
    have hw_cont : Continuous (fun t : ℝ => |s - t| ^ q * Real.exp (σ * a s * |s - t|)) := by fun_prop
    have hwnorm_m : AEStronglyMeasurable (fun t : ℝ =>
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) (volume.restrict E) :=
      hw_cont.aestronglyMeasurable.mul hvec_m.norm
    have hKp_shift : Integrable (fun t : ℝ =>
        |s - t| ^ q * Real.exp (c_f * a s * |s - t|) * ‖(K_s (s - t)).comp ιG‖) volume :=
      (hKp_int q).comp_sub_left s
    have hKo_shift : Integrable (fun t : ℝ =>
        |s - t| ^ q * Real.exp (c_f * a s * |s - t|) * ‖K_s (s - t)‖) volume :=
      (hKo_int q).comp_sub_left s
    have hnear_pt : ∀ t ∈ E_near,
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖ ≤
          C_near * (|s - t| ^ q * Real.exp (c_f * a s * |s - t|) * ‖(K_s (s - t)).comp ιG‖) := by
      intro t ht
      have hσ_cf : σ ≤ c_f := by simp only [c_star] at hσlt; linarith
      have hexp : Real.exp (σ * a s * |s - t|) ≤ Real.exp (c_f * a s * |s - t|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hσ_cf has0.le) (abs_nonneg _))
      calc |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖
          ≤ |s - t| ^ q * Real.exp (c_f * a s * |s - t|) * (C_near * ‖(K_s (s - t)).comp ιG‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
              (hnear_norm t ht) (norm_nonneg _) (by positivity)
        _ = C_near * (|s - t| ^ q * Real.exp (c_f * a s * |s - t|) * ‖(K_s (s - t)).comp ιG‖) := by ring
    have hfar_pt : ∀ t ∈ E_far,
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖ ≤
          C_far * (|s - t| ^ q * Real.exp (c_f * a s * |s - t|) * ‖K_s (s - t)‖) := by
      intro t ht
      have hexp : Real.exp (σ * a s * |s - t|) * Real.exp (η * a s * |s - t|) ≤
          Real.exp (c_f * a s * |s - t|) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsum : σ + η ≤ c_f := by simp only [η, c_star] at *; linarith
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum has0.le) (abs_nonneg (s - t))
        linarith
      calc |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖
          ≤ |s - t| ^ q * Real.exp (σ * a s * |s - t|) *
              (C_far * Real.exp (η * a s * |s - t|) * ‖K_s (s - t)‖) :=
            mul_le_mul_of_nonneg_left (hfar_norm t ht) (by positivity)
        _ = C_far * (|s - t| ^ q * (Real.exp (σ * a s * |s - t|) * Real.exp (η * a s * |s - t|)) *
              ‖K_s (s - t)‖) := by ring
        _ ≤ C_far * (|s - t| ^ q * Real.exp (c_f * a s * |s - t|) * ‖K_s (s - t)‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (norm_nonneg _))
              (by positivity)
    have hint_near : IntegrableOn (fun t : ℝ =>
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) E_near volume := by
      refine (hKp_shift.const_mul C_near).integrableOn.mono'
        (hwnorm_m.mono_set inter_subset_left)
        ((ae_restrict_iff' hE_near_m).mpr (ae_of_all _ fun t ht => ?_))
      rw [Real.norm_of_nonneg (by positivity)]
      exact hnear_pt t ht
    have hint_far : IntegrableOn (fun t : ℝ =>
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) E_far volume := by
      refine (hKo_shift.const_mul C_far).integrableOn.mono'
        (hwnorm_m.mono_set inter_subset_left)
        ((ae_restrict_iff' hE_far_m).mpr (ae_of_all _ fun t ht => ?_))
      rw [Real.norm_of_nonneg (by positivity)]
      exact hfar_pt t ht
    have hint_E : IntegrableOn (fun t : ℝ =>
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) E volume := by
      rw [hE_union]; exact hint_near.union hint_far
    have hnear_int_bd : ∫ t in E_near,
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖ ≤
        Real.exp C_A * M_prep q * N_g * (1 + a s) ^ d_g * B * 𝒜 (a s) / (P (a s) * a s ^ q) := by
      have h1 := setIntegral_mono_on hint_near (hKp_shift.const_mul C_near).integrableOn hE_near_m hnear_pt
      have h2 : ∫ t in E_near, C_near * (|s - t| ^ q * Real.exp (c_f * a s * |s - t|) *
          ‖(K_s (s - t)).comp ιG‖) ≤
          C_near * (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp ιG‖) := by
        calc ∫ t in E_near, C_near * (|s - t| ^ q * Real.exp (c_f * a s * |s - t|) *
              ‖(K_s (s - t)).comp ιG‖)
            ≤ ∫ t : ℝ, C_near * (|s - t| ^ q * Real.exp (c_f * a s * |s - t|) *
                ‖(K_s (s - t)).comp ιG‖) :=
              setIntegral_le_integral (hKp_shift.const_mul C_near) (ae_of_all _ fun t => by positivity)
          _ = C_near * (∫ t : ℝ, |s - t| ^ q * Real.exp (c_f * a s * |s - t|) *
                ‖(K_s (s - t)).comp ιG‖) := integral_const_mul _ _
          _ = C_near * (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp ιG‖) := by
              rw [integral_sub_left_eq_self
                (fun τ : ℝ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp ιG‖) volume s]
      have h3 : C_near * (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp ιG‖) ≤
          C_near * (M_prep q / (P (a s) * a s ^ q)) :=
        mul_le_mul_of_nonneg_left (hKp_bd q) (by positivity)
      have h4 : C_near * (M_prep q / (P (a s) * a s ^ q)) =
          Real.exp C_A * M_prep q * N_g * (1 + a s) ^ d_g * B * 𝒜 (a s) / (P (a s) * a s ^ q) := by
        simp only [C_near]; ring
      linarith
    have hfar_int_bd : ∫ t in E_far,
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖ ≤
        M_ord q * N_g * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) := by
      have h1 := setIntegral_mono_on hint_far (hKo_shift.const_mul C_far).integrableOn hE_far_m hfar_pt
      have h2 : ∫ t in E_far, C_far * (|s - t| ^ q * Real.exp (c_f * a s * |s - t|) * ‖K_s (s - t)‖) ≤
          C_far * (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) := by
        calc ∫ t in E_far, C_far * (|s - t| ^ q * Real.exp (c_f * a s * |s - t|) * ‖K_s (s - t)‖)
            ≤ ∫ t : ℝ, C_far * (|s - t| ^ q * Real.exp (c_f * a s * |s - t|) * ‖K_s (s - t)‖) :=
              setIntegral_le_integral (hKo_shift.const_mul C_far) (ae_of_all _ fun t => by positivity)
          _ = C_far * (∫ t : ℝ, |s - t| ^ q * Real.exp (c_f * a s * |s - t|) * ‖K_s (s - t)‖) :=
              integral_const_mul _ _
          _ = C_far * (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) := by
              rw [integral_sub_left_eq_self
                (fun τ : ℝ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) volume s]
      have h3 : C_far * (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) ≤
          C_far * (M_ord q * P (a s) / a s ^ q) :=
        mul_le_mul_of_nonneg_left (hKo_bd q) (by positivity)
      have hP_cancel : P (a s) ^ (-(J + 1)) * P (a s) = (P (a s) ^ J)⁻¹ := by
        calc P (a s) ^ (-(J + 1)) * P (a s)
            = P (a s) ^ (-(J + 1)) * P (a s) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = P (a s) ^ (-(J + 1) + 1) := (Real.rpow_add hPs0 _ _).symm
          _ = P (a s) ^ (-J) := by congr 1; ring
          _ = (P (a s) ^ J)⁻¹ := Real.rpow_neg hPs0.le J
      have h4 : C_far * (M_ord q * P (a s) / a s ^ q) =
          M_ord q * N_g * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) := by
        simp only [C_far]
        calc N_g * B * 𝒜 (a s) * P (a s) ^ (-(J + 1)) * (M_ord q * P (a s) / a s ^ q)
            = M_ord q * N_g * B * 𝒜 (a s) * (P (a s) ^ (-(J + 1)) * P (a s)) / a s ^ q := by ring
          _ = M_ord q * N_g * B * 𝒜 (a s) * (P (a s) ^ J)⁻¹ / a s ^ q := by rw [hP_cancel]
          _ = M_ord q * N_g * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      linarith
    have hsplit_int : ∫ t in E,
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖ =
        (∫ t in E_near, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) +
        (∫ t in E_far, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) := by
      conv_lhs => rw [hE_union]
      exact setIntegral_union hE_disj hE_far_m hint_near hint_far
    have hPJ : P (a s) ≤ P (a s) ^ J := by
      conv_lhs => rw [← Real.rpow_one (P (a s))]
      exact Real.rpow_le_rpow_of_exponent_le hPs1 hJ
    have hfar_P1 : M_ord q * N_g * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) ≤
        M_ord q * N_g * B * 𝒜 (a s) / (P (a s) * a s ^ q) :=
      div_le_div_of_nonneg_left (by have := hMo q; positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hPJ (pow_nonneg has0.le q))
    have hfull_bd : ∫ t in E,
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖ ≤
        (Real.exp C_A * M_prep q * N_g * (1 + a s) ^ d_g + M_ord q * N_g) *
          B * 𝒜 (a s) / (P (a s) * a s ^ q) := by
      rw [hsplit_int]
      have hrhs : (Real.exp C_A * M_prep q * N_g * (1 + a s) ^ d_g + M_ord q * N_g) *
          B * 𝒜 (a s) / (P (a s) * a s ^ q) =
          Real.exp C_A * M_prep q * N_g * (1 + a s) ^ d_g * B * 𝒜 (a s) / (P (a s) * a s ^ q) +
          M_ord q * N_g * B * 𝒜 (a s) / (P (a s) * a s ^ q) := by ring
      linarith
    exact ⟨hint_E, hfar_int_bd, hfull_bd⟩
  -- Deduce unweighted Bochner integrability directly from `(q = 0, σ = 0)`
  have hboch : IntegrableOn (fun t : ℝ => K_s (s - t) (h t • g t)) E volume := by
    have h0 := (hmain 0 0 le_rfl (by positivity : 0 < c_star)).1
    refine h0.mono' hvec_m (ae_of_all _ fun t => ?_)
    simp
  exact ⟨hboch, hmain⟩

end AllPairTheorem

/-! ## Section 5: Corollary `allpairv4:unnormalized` -/

section AllPairUnnormalized

/-- Rescaling a single unnormalized physical source `u(t) = P_b(a(t))^κ • g(t)` (`κ ∈ {1/2, 1, 2}`):
deduces both the full bound (`P_s^{κ - 1} / a_s^q`) and the separated-pair bound (`P_s^{-J} / a_s^q`)
directly from `allpairv4_theorem` and `AllPair.log_deriv_rescale`. -/
lemma allpairv4_unnormalized_row
    {𝒢 𝒳 𝒴 : Type*}
    [NormedAddCommGroup 𝒢] [NormedSpace ℂ 𝒢]
    [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳]
    [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴]
    {p k Cv c_f C_A d_g CP cP J κ : ℝ}
    (hp : 0 < p) (hk : 0 ≤ k) (hCv : 0 < Cv) (hcf : 0 < c_f)
    (hCA : 0 ≤ C_A) (hdg : 0 ≤ d_g) (hcP : 0 < cP) (hCP : 0 < CP) (hJ : 1 ≤ J) (hκ : 0 ≤ κ) :
    let c_star : ℝ := c_f / 2
    ∃ a₁ : ℝ, 10 ≤ a₁ ∧
      ∀ (a₀ : ℝ), a₁ ≤ a₀ →
      ∀ (P : ℝ → ℝ), (∀ x, 1 ≤ x → 1 ≤ P x ∧ cP * Pstar x ≤ P x ∧ P x ≤ CP * Pstar x) →
      ∀ (𝒜 𝒜' : ℝ → ℝ),
        (∀ x, 0 < 𝒜 x) → (∀ x, HasDerivAt 𝒜 (𝒜' x) x) → (∀ x, |𝒜' x / 𝒜 x| ≤ C_A) →
      ∀ (I E : Set ℝ), I.OrdConnected → MeasurableSet E → E ⊆ I →
      ∀ (a : ℝ → ℝ),
        (∀ u ∈ I, ∀ v ∈ I, AbsolutelyContinuousOnInterval a u v) →
        (∀ t ∈ I, a₀ ≤ a t) →
        (∀ᵐ t, t ∈ I → |deriv a t| ≤ Cv * a t ^ k * Pstar (a t) ^ (-p)) →
      ∀ (s : ℝ), s ∈ I →
      ∀ (B N_g : ℝ) (M_prep M_ord : ℕ → ℝ),
        0 ≤ B → 1 ≤ N_g → (∀ q, 0 ≤ M_prep q) → (∀ q, 0 ≤ M_ord q) →
      ∀ (h : ℝ → ℂ), AEStronglyMeasurable h (volume.restrict E) →
        (∀ t ∈ E, ‖h t‖ ≤ B * 𝒜 (a t)) →
      ∀ (ιG : 𝒢 →L[ℂ] 𝒳) (u g : ℝ → 𝒳) (g_prep : ℝ → 𝒢),
        (∀ t ∈ E, u t = ((Pstar (a t) ^ κ : ℝ) : ℂ) • g t) →
        AEStronglyMeasurable g (volume.restrict E) →
        (∀ t ∈ E, |a t - a s| ≤ 1 → g t = ιG (g_prep t) ∧ ‖g_prep t‖ ≤ N_g * (1 + a s) ^ d_g) →
        (∀ t ∈ E, ‖g t‖ ≤ N_g * (1 + a t) ^ d_g) →
      ∀ (K_s : ℝ → 𝒳 →L[ℂ] 𝒴),
        AEStronglyMeasurable K_s volume →
        (∀ q : ℕ, Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp ιG‖) volume) →
        (∀ q : ℕ, (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp ιG‖) ≤
          M_prep q / (P (a s) * a s ^ q)) →
        (∀ q : ℕ, Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) volume) →
        (∀ q : ℕ, (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) ≤
          M_ord q * P (a s) / a s ^ q) →
        IntegrableOn (fun t : ℝ => K_s (s - t) (h t • u t)) E volume ∧
        ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_star →
          IntegrableOn (fun t : ℝ => |s - t| ^ q * Real.exp (σ * a s * |s - t|) *
            ‖K_s (s - t) (h t • u t)‖) E volume ∧
          (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u t)‖) ≤
            (cP ^ (-κ) * M_ord q * N_g) * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) ∧
          (∫ t in E,
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u t)‖) ≤
            cP ^ (-κ) * (Real.exp (C_A + κ) * M_prep q * N_g * (1 + a s) ^ d_g + M_ord q * N_g) *
              B * 𝒜 (a s) * P (a s) ^ (κ - 1) / a s ^ q := by
  intro c_star
  obtain ⟨a₁, ha₁_1, hall⟩ := allpairv4_theorem (𝒢 := 𝒢) (𝒳 := 𝒳) (𝒴 := 𝒴)
    hp hk hCv hcf (C_A := C_A + κ) (by linarith) hdg hCP (J := J + κ) (by linarith)
  refine ⟨max a₁ 10, le_max_right _ _, fun a₀ ha₀ P hP 𝒜 𝒜' h𝒜0 h𝒜d h𝒜b I E hI hE hEI a hac
      hlow hspeed s hs B N_g M_prep M_ord hB hNg hMp hMo h hh_m hh_bd ιG u g g_prep hu_eq
      hg_m hg_near hg_ord K_s hKs_m hKp_int hKp_bd hKo_int hKo_bd => ?_⟩
  have ha₁_le : a₁ ≤ a₀ := (le_max_left _ _).trans ha₀
  have ha10_le : 10 ≤ a₀ := (le_max_right _ _).trans ha₀
  have has10 : 10 ≤ a s := ha10_le.trans (hlow s hs)
  have has1 : 1 ≤ a s := by linarith
  have has0 : 0 < a s := by linarith
  obtain ⟨hPs1, hPs_lo, hPs_hi⟩ := hP (a s) has1
  have hPs0 : 0 < P (a s) := by linarith
  have hPstar_s0 : 0 < Pstar (a s) := Pstar_pos has0
  -- Smooth positive extension of `Pstar` on all of `ℝ` agreeing on `[10, ∞)` (e.g. `exp(log Pstar)`
  -- glued smoothly via `Pstar (max x 10)`? Even simpler: define `Pext x = Pstar (10 + √(1 + (x - 10)^2))`?
  -- No, `Pext x` must EQUAL `Pstar x` for `x ≥ 10`! Let `f(x) = Pstar x` on `[10, ∞)` and linear-exp
  -- below `10`: `Pext x = if 10 ≤ x then Pstar x else Pstar 10 * exp (d10 * (x - 10))` where
  -- `d10 = Pstar' 10 / Pstar 10`! That is `C¹` on ALL of `ℝ`, strictly positive, equals `Pstar x`
  -- on `[10, ∞)`, and has `|Pext' / Pext| ≤ 1` EVERYWHERE on `ℝ`!!).
  set d10 : ℝ := (Pstar 10 * (1 / 2 + 1 / (2 * 10)) + 1) / Pstar 10
  have hP10_0 : 0 < Pstar 10 := Pstar_pos (by norm_num)
  have hd10_bd : |d10| ≤ 1 := by
    have hP4 : (10 : ℝ) ^ 4 / 384 ≤ Pstar 10 := Pstar_ge_pow4 (by norm_num)
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hP10_0]
    nlinarith
  set Pext : ℝ → ℝ := fun x => if 10 ≤ x then Pstar x else Pstar 10 * Real.exp (d10 * (x - 10))
  set Pext' : ℝ → ℝ := fun x =>
    if 10 ≤ x then Pstar x * (1 / 2 + 1 / (2 * x)) + 1
    else Pstar 10 * Real.exp (d10 * (x - 10)) * d10
  have hPext_eq : ∀ x, 10 ≤ x → Pext x = Pstar x := fun x hx => by simp [Pext, hx]
  have hPext_pos : ∀ x, 0 < Pext x := fun x => by
    by_cases hx : 10 ≤ x
    · simp only [Pext, hx, ↓reduceIte]; exact Pstar_pos (by linarith)
    · simp only [Pext, hx, ↓reduceIte]; positivity
  have hPext_d : ∀ x, HasDerivAt Pext (Pext' x) x := fun x => by
    rcases lt_trichotomy x 10 with hx | rfl | hx
    · have h1 : HasDerivAt (fun y => Pstar 10 * Real.exp (d10 * (y - 10)))
          (Pstar 10 * (Real.exp (d10 * (x - 10)) * (d10 * 1))) x :=
        ((((hasDerivAt_id x).sub_const 10).const_mul d10).exp).const_mul (Pstar 10)
      have hev : Pext =ᶠ[𝓝 x] (fun y => Pstar 10 * Real.exp (d10 * (y - 10))) := by
        filter_upwards [gt_mem_nhds hx] with y hy
        simp [Pext, not_le.mpr hy]
      refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
      simp [Pext', not_le.mpr hx]; ring
    · have hright : HasDerivWithinAt Pext (Pstar 10 * (1 / 2 + 1 / (2 * 10)) + 1) (Ici 10) 10 := by
        refine (hasDerivAt_Pstar (by norm_num)).hasDerivWithinAt.congr
          (fun y hy => by simp [Pext, mem_Ici.mp hy]) (by simp [Pext])
      have hleft : HasDerivWithinAt Pext (Pstar 10 * (1 / 2 + 1 / (2 * 10)) + 1) (Iic 10) 10 := by
        have h1 : HasDerivAt (fun y => Pstar 10 * Real.exp (d10 * (y - 10)))
            (Pstar 10 * (Real.exp (d10 * (10 - 10)) * (d10 * 1))) 10 :=
          ((((hasDerivAt_id (10 : ℝ)).sub_const 10).const_mul d10).exp).const_mul (Pstar 10)
        have h1' : HasDerivAt (fun y => Pstar 10 * Real.exp (d10 * (y - 10)))
            (Pstar 10 * (1 / 2 + 1 / (2 * 10)) + 1) 10 := by
          refine h1.congr_deriv ?_
          simp only [sub_self, mul_zero, Real.exp_zero, mul_one, d10]
          field_simp [hP10_0.ne']
        refine h1'.hasDerivWithinAt.congr (fun y hy => ?_) (by simp [Pext])
        rcases eq_or_lt_of_le (mem_Iic.mp hy) with rfl | hlt
        · simp [Pext]
        · simp [Pext, not_le.mpr hlt]
      have hu : HasDerivWithinAt Pext (Pstar 10 * (1 / 2 + 1 / (2 * 10)) + 1)
          (Iic (10 : ℝ) ∪ Ici 10) 10 := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
      simpa [Pext'] using hu
    · have hev : Pext =ᶠ[𝓝 x] Pstar := by
        filter_upwards [lt_mem_nhds hx] with y hy
        simp [Pext, le_of_lt hy]
      simpa [Pext', le_of_lt hx] using (hasDerivAt_Pstar (by linarith)).congr_of_eventuallyEq hev
  have hPext_bd : ∀ x, |Pext' x / Pext x| ≤ 1 := fun x => by
    by_cases hx : 10 ≤ x
    · simp only [Pext, Pext', hx, ↓reduceIte]
      have hPx0 : 0 < Pstar x := Pstar_pos (by linarith)
      have hP4 : x ^ 4 / 384 ≤ Pstar x := Pstar_ge_pow4 (by linarith)
      have h2x : 2 * x ≤ Pstar x := by
        have : 2 * x ≤ x ^ 4 / 384 := by nlinarith [sq_nonneg (x - 10), sq_nonneg x]
        linarith
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hPx0]
      have h1 : 1 / (2 * x) ≤ 1 / 20 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h2 : 1 ≤ Pstar x / 20 := by linarith
      have h3 : Pstar x * (1 / 2 + 1 / (2 * x)) ≤ Pstar x * (1 / 2 + 1 / 20) :=
        mul_le_mul_of_nonneg_left (by linarith) hPx0.le
      linarith
    · simp only [Pext, Pext', hx, ↓reduceIte]
      have he0 : Pstar 10 * Real.exp (d10 * (x - 10)) ≠ 0 := by positivity
      rw [mul_div_cancel_left₀ d10 he0]
      exact hd10_bd
  -- Rescaled amplitude `𝒜_κ x = 𝒜 x * Pext x ^ κ` and scalar `h_κ t = Pstar(a t)^κ * h t`
  set 𝒜κ : ℝ → ℝ := fun x => 𝒜 x * Pext x ^ κ
  set 𝒜κ' : ℝ → ℝ := fun x => (𝒜' x / 𝒜 x + κ * (Pext' x / Pext x)) * 𝒜κ x
  have h𝒜κ_pos : ∀ x, 0 < 𝒜κ x := fun x => mul_pos (h𝒜0 x) (Real.rpow_pos_of_pos (hPext_pos x) κ)
  have h𝒜κ_d : ∀ x, HasDerivAt 𝒜κ (𝒜κ' x) x := fun x => by
    have hlog := (log_deriv_rescale (κ := κ) (h𝒜d x) (hPext_d x) (h𝒜0 x) (hPext_pos x) (h𝒜b x) (hPext_bd x)).1
    have hexp := hlog.exp
    have heq : (fun y => Real.exp (Real.log (𝒜κ y))) = 𝒜κ := funext fun y => Real.exp_log (h𝒜κ_pos y)
    rw [heq] at hexp
    refine hexp.congr_deriv ?_
    rw [Real.exp_log (h𝒜κ_pos x)]
    simp only [𝒜κ', 𝒜κ]; ring
  have h𝒜κ_bd : ∀ x, |𝒜κ' x / 𝒜κ x| ≤ C_A + κ := fun x => by
    have hpos := h𝒜κ_pos x
    simp only [𝒜κ']
    rw [mul_div_cancel_right₀ _ hpos.ne']
    have h := (log_deriv_rescale (κ := κ) (h𝒜d x) (hPext_d x) (h𝒜0 x) (hPext_pos x) (h𝒜b x) (hPext_bd x)).2
    rwa [mul_one, abs_of_nonneg hκ] at h
  set hκ_fun : ℝ → ℂ := fun t => ((Pext (a t) ^ κ : ℝ) : ℂ) * h t
  have hcont_a : ContinuousOn a I := continuousOn_of_ac_ordConnected hac
  have hPext_cont : Continuous Pext := continuous_iff_continuousAt.mpr fun x => (hPext_d x).continuousAt
  have hPext_pow_cont : Continuous (fun x => Pext x ^ κ) :=
    hPext_cont.rpow_const fun x => Or.inl (hPext_pos x).ne'
  have hκ_meas : AEStronglyMeasurable hκ_fun (volume.restrict E) := by
    have ha_cont_E : ContinuousOn (fun t => ((Pext (a t) ^ κ : ℝ) : ℂ)) E :=
      (Complex.continuous_ofReal.comp hPext_pow_cont).comp_continuousOn (hcont_a.mono hEI)
    exact (ha_cont_E.aestronglyMeasurable hE).mul hh_m
  have hκ_bd : ∀ t ∈ E, ‖hκ_fun t‖ ≤ B * 𝒜κ (a t) := fun t ht => by
    simp only [hκ_fun, 𝒜κ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (hPext_pos (a t)).le κ)]
    have h1 := mul_le_mul_of_nonneg_left (hh_bd t ht) (Real.rpow_nonneg (hPext_pos (a t)).le κ)
    linarith
  have hvec_eq : ∀ t ∈ E, K_s (s - t) (h t • u t) = K_s (s - t) (hκ_fun t • g t) := fun t ht => by
    have hat10 : 10 ≤ a t := ha10_le.trans (hlow t (hEI ht))
    rw [hu_eq t ht, smul_smul]
    congr 2
    simp only [hκ_fun, hPext_eq (a t) hat10, mul_comm]
  obtain ⟨hboch', hmain'⟩ := hall a₀ ha₁_le P (fun x hx => ⟨(hP x hx).1, (hP x hx).2.2⟩)
    𝒜κ 𝒜κ' h𝒜κ_pos h𝒜κ_d h𝒜κ_bd I E hI hE hEI a hac hlow hspeed s hs B N_g M_prep M_ord
    hB hNg hMp hMo hκ_fun hκ_meas hκ_bd ιG g g_prep hg_m hg_near hg_ord K_s hKs_m
    hKp_int hKp_bd hKo_int hKo_bd
  have hPstar_s_le : Pstar (a s) ^ κ ≤ cP ^ (-κ) * P (a s) ^ κ := by
    have h1 : Pstar (a s) ≤ P (a s) / cP := (le_div_iff₀ hcP).mpr (by linarith)
    calc Pstar (a s) ^ κ ≤ (P (a s) / cP) ^ κ := Real.rpow_le_rpow hPstar_s0.le h1 hκ
      _ = cP ^ (-κ) * P (a s) ^ κ := by rw [Real.div_rpow hPs0.le hcP.le, Real.rpow_neg hcP.le]; ring
  have h𝒜κ_s : 𝒜κ (a s) = 𝒜 (a s) * Pstar (a s) ^ κ := by simp only [𝒜κ, hPext_eq (a s) has10]
  constructor
  · exact hboch'.congr_fun (fun t ht => (hvec_eq t ht).symm) hE
  · intro q σ hσ0 hσlt
    obtain ⟨hint_q, hfar_q, hfull_q⟩ := hmain' q σ hσ0 hσlt
    refine ⟨hint_q.congr_fun (fun t ht => by rw [hvec_eq t ht]) hE, ?_, ?_⟩
    · have hcongr : ∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
          |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u t)‖ =
          ∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
            |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (hκ_fun t • g t)‖ :=
        setIntegral_congr_fun (measurableSet_separated_subset hE hEI hcont_a s)
          fun t ht => by rw [hvec_eq t ht.1]
      rw [hcongr]
      refine hfar_q.trans ?_
      rw [h𝒜κ_s]
      have hP_cancel : P (a s) ^ κ / P (a s) ^ (J + κ) = 1 / P (a s) ^ J := by
        rw [Real.rpow_add hPs0]
        have h1 : P (a s) ^ J ≠ 0 := (Real.rpow_pos_of_pos hPs0 J).ne'
        have h2 : P (a s) ^ κ ≠ 0 := (Real.rpow_pos_of_pos hPs0 κ).ne'
        field_simp [h1, h2]
      have hMoq := hMo q
      calc M_ord q * N_g * B * (𝒜 (a s) * Pstar (a s) ^ κ) / (P (a s) ^ (J + κ) * a s ^ q)
          ≤ M_ord q * N_g * B * (𝒜 (a s) * (cP ^ (-κ) * P (a s) ^ κ)) / (P (a s) ^ (J + κ) * a s ^ q) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hPstar_s_le (h𝒜0 (a s)).le) (by positivity))
              (by positivity)
        _ = cP ^ (-κ) * M_ord q * N_g * B * 𝒜 (a s) * (P (a s) ^ κ / P (a s) ^ (J + κ)) / a s ^ q := by ring
        _ = cP ^ (-κ) * M_ord q * N_g * B * 𝒜 (a s) * (1 / P (a s) ^ J) / a s ^ q := by rw [hP_cancel]
        _ = (cP ^ (-κ) * M_ord q * N_g) * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) := by ring
    · have hcongr : ∫ t in E,
          |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u t)‖ =
          ∫ t in E,
            |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (hκ_fun t • g t)‖ :=
        setIntegral_congr_fun hE fun t ht => by rw [hvec_eq t ht]
      rw [hcongr]
      refine hfull_q.trans ?_
      rw [h𝒜κ_s]
      have hP_cancel : P (a s) ^ κ / P (a s) = P (a s) ^ (κ - 1) := by
        rw [Real.rpow_sub hPs0, Real.rpow_one]
      have hMpq := hMp q; have hMoq := hMo q
      calc (Real.exp (C_A + κ) * M_prep q * N_g * (1 + a s) ^ d_g + M_ord q * N_g) *
              B * (𝒜 (a s) * Pstar (a s) ^ κ) / (P (a s) * a s ^ q)
          ≤ (Real.exp (C_A + κ) * M_prep q * N_g * (1 + a s) ^ d_g + M_ord q * N_g) *
              B * (𝒜 (a s) * (cP ^ (-κ) * P (a s) ^ κ)) / (P (a s) * a s ^ q) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hPstar_s_le (h𝒜0 (a s)).le) (by positivity))
              (by positivity)
        _ = cP ^ (-κ) * (Real.exp (C_A + κ) * M_prep q * N_g * (1 + a s) ^ d_g + M_ord q * N_g) *
              B * 𝒜 (a s) * (P (a s) ^ κ / P (a s)) / a s ^ q := by ring
        _ = cP ^ (-κ) * (Real.exp (C_A + κ) * M_prep q * N_g * (1 + a s) ^ d_g + M_ord q * N_g) *
              B * 𝒜 (a s) * P (a s) ^ (κ - 1) / a s ^ q := by rw [hP_cancel]

/-- **Corollary `allpairv4:unnormalized`** (*Unnormalized modal and geometric inputs*, paper lines
20765–20794):
All three rows of the paper's unnormalized convolution table simultaneously (plus Bochner
integrability on every measurable subset `E ⊆ I` and separated-pair `P_s^{-J} / a_s^q` bounds for
every `J ≥ 1`):
1. `M_i(t) = P_b(a_t)^{1/2} g_M(t)`: bound `≤ N_q(a_s) B 𝒜(a_s) / (√P_s * a_s^q)`.
2. `DM_i(t)` or `Dφ̇_i(t) = P_b(a_t) g_D(t)`: bound `≤ N_q(a_s) B 𝒜(a_s) / a_s^q`.
3. `DF_a(t)`, `DG(t)`, or `Ḟ_a(t) = P_b(a_t)² g_F(t)`: bound `≤ N_q(a_s) B 𝒜(a_s) P_s / a_s^q`. -/
theorem allpairv4_unnormalized
    {𝒢 𝒳 𝒴 : Type*}
    [NormedAddCommGroup 𝒢] [NormedSpace ℂ 𝒢]
    [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳]
    [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴]
    {p k Cv c_f C_A d_g CP cP J : ℝ}
    (hp : 0 < p) (hk : 0 ≤ k) (hCv : 0 < Cv) (hcf : 0 < c_f)
    (hCA : 0 ≤ C_A) (hdg : 0 ≤ d_g) (hcP : 0 < cP) (hCP : 0 < CP) (hJ : 1 ≤ J) :
    let c_star : ℝ := c_f / 2
    ∃ a₁ : ℝ, 10 ≤ a₁ ∧
      ∀ (a₀ : ℝ), a₁ ≤ a₀ →
      ∀ (P : ℝ → ℝ), (∀ x, 1 ≤ x → 1 ≤ P x ∧ cP * Pstar x ≤ P x ∧ P x ≤ CP * Pstar x) →
      ∀ (𝒜 𝒜' : ℝ → ℝ),
        (∀ x, 0 < 𝒜 x) → (∀ x, HasDerivAt 𝒜 (𝒜' x) x) → (∀ x, |𝒜' x / 𝒜 x| ≤ C_A) →
      ∀ (I E : Set ℝ), I.OrdConnected → MeasurableSet E → E ⊆ I →
      ∀ (a : ℝ → ℝ),
        (∀ u ∈ I, ∀ v ∈ I, AbsolutelyContinuousOnInterval a u v) →
        (∀ t ∈ I, a₀ ≤ a t) →
        (∀ᵐ t, t ∈ I → |deriv a t| ≤ Cv * a t ^ k * Pstar (a t) ^ (-p)) →
      ∀ (s : ℝ), s ∈ I →
      ∀ (B N_g : ℝ) (M_prep M_ord : ℕ → ℝ),
        0 ≤ B → 1 ≤ N_g → (∀ q, 0 ≤ M_prep q) → (∀ q, 0 ≤ M_ord q) →
      ∀ (h : ℝ → ℂ), AEStronglyMeasurable h (volume.restrict E) →
        (∀ t ∈ E, ‖h t‖ ≤ B * 𝒜 (a t)) →
      ∀ (ιG : 𝒢 →L[ℂ] 𝒳),
      -- Row 1 (`M_i`), Row 2 (`DM_i` / `Dφ̇_i`), Row 3 (`DF_a` / `DG` / `Ḟ_a`)
      ∀ (u₁ g₁ u₂ g₂ u₃ g₃ : ℝ → 𝒳) (gp₁ gp₂ gp₃ : ℝ → 𝒢),
        (∀ t ∈ E, u₁ t = ((√(Pstar (a t)) : ℝ) : ℂ) • g₁ t) →
        (∀ t ∈ E, u₂ t = ((Pstar (a t) : ℝ) : ℂ) • g₂ t) →
        (∀ t ∈ E, u₃ t = ((Pstar (a t) ^ 2 : ℝ) : ℂ) • g₃ t) →
        AEStronglyMeasurable g₁ (volume.restrict E) →
        AEStronglyMeasurable g₂ (volume.restrict E) →
        AEStronglyMeasurable g₃ (volume.restrict E) →
        (∀ t ∈ E, |a t - a s| ≤ 1 → g₁ t = ιG (gp₁ t) ∧ ‖gp₁ t‖ ≤ N_g * (1 + a s) ^ d_g) →
        (∀ t ∈ E, |a t - a s| ≤ 1 → g₂ t = ιG (gp₂ t) ∧ ‖gp₂ t‖ ≤ N_g * (1 + a s) ^ d_g) →
        (∀ t ∈ E, |a t - a s| ≤ 1 → g₃ t = ιG (gp₃ t) ∧ ‖gp₃ t‖ ≤ N_g * (1 + a s) ^ d_g) →
        (∀ t ∈ E, ‖g₁ t‖ ≤ N_g * (1 + a t) ^ d_g) →
        (∀ t ∈ E, ‖g₂ t‖ ≤ N_g * (1 + a t) ^ d_g) →
        (∀ t ∈ E, ‖g₃ t‖ ≤ N_g * (1 + a t) ^ d_g) →
      ∀ (K_s : ℝ → 𝒳 →L[ℂ] 𝒴),
        AEStronglyMeasurable K_s volume →
        (∀ q : ℕ, Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp ιG‖) volume) →
        (∀ q : ℕ, (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp ιG‖) ≤
          M_prep q / (P (a s) * a s ^ q)) →
        (∀ q : ℕ, Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) volume) →
        (∀ q : ℕ, (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) ≤
          M_ord q * P (a s) / a s ^ q) →
        IntegrableOn (fun t : ℝ => K_s (s - t) (h t • u₁ t)) E volume ∧
        IntegrableOn (fun t : ℝ => K_s (s - t) (h t • u₂ t)) E volume ∧
        IntegrableOn (fun t : ℝ => K_s (s - t) (h t • u₃ t)) E volume ∧
        ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_star →
          let C_row : ℝ → ℝ := fun κ =>
            cP ^ (-κ) * (Real.exp (C_A + κ) * M_prep q * N_g * (1 + a s) ^ d_g + M_ord q * N_g)
          -- Row 1: `M_i(t)` → `1 / (√P_s * a_s^q)`
          (∫ t in E, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u₁ t)‖) ≤
            C_row (1 / 2) * B * 𝒜 (a s) / (√(P (a s)) * a s ^ q) ∧
          (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u₁ t)‖) ≤
            (cP ^ (-(1 : ℝ) / 2) * M_ord q * N_g) * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) ∧
          -- Row 2: `DM_i(t)` / `Dφ̇_i(t)` → `1 / a_s^q`
          (∫ t in E, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u₂ t)‖) ≤
            C_row 1 * B * 𝒜 (a s) / a s ^ q ∧
          (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u₂ t)‖) ≤
            (cP ^ (-(1 : ℝ)) * M_ord q * N_g) * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) ∧
          -- Row 3: `DF_a(t)` / `DG(t)` / `Ḟ_a(t)` → `P_s / a_s^q`
          (∫ t in E, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u₃ t)‖) ≤
            C_row 2 * B * 𝒜 (a s) * P (a s) / a s ^ q ∧
          (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u₃ t)‖) ≤
            (cP ^ (-(2 : ℝ)) * M_ord q * N_g) * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) := by
  obtain ⟨a₁, ha₁, hrow1⟩ := allpairv4_unnormalized_row (𝒢 := 𝒢) (𝒳 := 𝒳) (𝒴 := 𝒴)
    hp hk hCv hcf hCA hdg hcP hCP hJ (κ := 1 / 2) (by norm_num)
  obtain ⟨a₂, ha₂, hrow2⟩ := allpairv4_unnormalized_row (𝒢 := 𝒢) (𝒳 := 𝒳) (𝒴 := 𝒴)
    hp hk hCv hcf hCA hdg hcP hCP hJ (κ := 1) (by norm_num)
  obtain ⟨a₃, ha₃, hrow3⟩ := allpairv4_unnormalized_row (𝒢 := 𝒢) (𝒳 := 𝒳) (𝒴 := 𝒴)
    hp hk hCv hcf hCA hdg hcP hCP hJ (κ := 2) (by norm_num)
  refine ⟨max a₁ (max a₂ a₃), ha₁.trans (le_max_left _ _),
    fun a₀ ha₀ P hP 𝒜 𝒜' h𝒜0 h𝒜d h𝒜b I E hI hE hEI a hac hlow hspeed s hs B N_g M_prep M_ord
      hB hNg hMp hMo h hh_m hh_bd ιG u₁ g₁ u₂ g₂ u₃ g₃ gp₁ gp₂ gp₃ hu₁ hu₂ hu₃
      hg₁ hg₂ hg₃ hgn₁ hgn₂ hgn₃ hgo₁ hgo₂ hgo₃ K_s hKs_m hKp_int hKp_bd hKo_int hKo_bd => ?_⟩
  have h10 : 10 ≤ a₀ := (ha₁.trans (le_max_left _ _)).trans ha₀
  have has1 : 1 ≤ a s := by linarith [hlow s hs]
  have hPs0 : 0 < P (a s) := lt_of_lt_of_le one_pos (hP (a s) has1).1
  have hu₁' : ∀ t ∈ E, u₁ t = ((Pstar (a t) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) • g₁ t := fun t ht => by
    rw [hu₁ t ht, Real.sqrt_eq_rpow]
  have hu₂' : ∀ t ∈ E, u₂ t = ((Pstar (a t) ^ (1 : ℝ) : ℝ) : ℂ) • g₂ t := fun t ht => by
    rw [hu₂ t ht, Real.rpow_one]
  have hu₃' : ∀ t ∈ E, u₃ t = ((Pstar (a t) ^ (2 : ℝ) : ℝ) : ℂ) • g₃ t := fun t ht => by
    rw [hu₃ t ht]; norm_cast
  obtain ⟨hb1, hm1⟩ := hrow1 a₀ ((le_max_left _ _).trans ha₀) P hP 𝒜 𝒜' h𝒜0 h𝒜d h𝒜b I E hI hE hEI
    a hac hlow hspeed s hs B N_g M_prep M_ord hB hNg hMp hMo h hh_m hh_bd ιG u₁ g₁ gp₁ hu₁'
    hg₁ hgn₁ hgo₁ K_s hKs_m hKp_int hKp_bd hKo_int hKo_bd
  obtain ⟨hb2, hm2⟩ := hrow2 a₀ (((le_max_left _ _).trans (le_max_right _ _)).trans ha₀) P hP
    𝒜 𝒜' h𝒜0 h𝒜d h𝒜b I E hI hE hEI a hac hlow hspeed s hs B N_g M_prep M_ord hB hNg hMp hMo
    h hh_m hh_bd ιG u₂ g₂ gp₂ hu₂' hg₂ hgn₂ hgo₂ K_s hKs_m hKp_int hKp_bd hKo_int hKo_bd
  obtain ⟨hb3, hm3⟩ := hrow3 a₀ (((le_max_right _ _).trans (le_max_right _ _)).trans ha₀) P hP
    𝒜 𝒜' h𝒜0 h𝒜d h𝒜b I E hI hE hEI a hac hlow hspeed s hs B N_g M_prep M_ord hB hNg hMp hMo
    h hh_m hh_bd ιG u₃ g₃ gp₃ hu₃' hg₃ hgn₃ hgo₃ K_s hKs_m hKp_int hKp_bd hKo_int hKo_bd
  refine ⟨hb1, hb2, hb3, fun q σ hσ0 hσlt => ?_⟩
  obtain ⟨-, hfar1, hfull1⟩ := hm1 q σ hσ0 hσlt
  obtain ⟨-, hfar2, hfull2⟩ := hm2 q σ hσ0 hσlt
  obtain ⟨-, hfar3, hfull3⟩ := hm3 q σ hσ0 hσlt
  have hP_half : P (a s) ^ ((1 : ℝ) / 2 - 1) = (√(P (a s)))⁻¹ := by
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg hPs0.le, Real.sqrt_eq_rpow]
  have hP_zero : P (a s) ^ ((1 : ℝ) - 1) = 1 := by simp
  have hP_one : P (a s) ^ ((2 : ℝ) - 1) = P (a s) := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hfull1.trans (le_of_eq ?_)
    dsimp only
    rw [hP_half]
    have hsP0 : √(P (a s)) ≠ 0 := (Real.sqrt_pos.mpr hPs0).ne'
    have haq0 : a s ^ q ≠ 0 := (pow_pos (by linarith : 0 < a s) q).ne'
    field_simp [hsP0, haq0]
  · simpa only [neg_div] using hfar1
  · refine hfull2.trans (le_of_eq ?_)
    rw [hP_zero, mul_one]
  · exact hfar2
  · refine hfull3.trans (le_of_eq ?_)
    rw [hP_one]
  · exact hfar3

end AllPairUnnormalized

/-! ## Section 6: Theorem `modalpairv4:theorem` -/

section ModalPairTheorem

/-- **Theorem `modalpairv4:theorem`, endpoint velocity** (`modalpairv4:nearvelocity`, paper lines
20836–20855):
Along any locally AC slow path `a : I → [a₀, ∞)` (`a₀ ≥ 2`) satisfying `allpairv4:speed`, WITHOUT
assuming monotonicity, every nearby pair `|a t - a s| ≤ 1` obeys
`|a t - a s| ≤ (Cv * (8 e^{1/2})^p * 2^k) * a_s^k * P_*(a_s)^{-p} * |s - t|`. -/
theorem modalpairv4_nearvelocity {p k Cv a₀ : ℝ} (hp : 0 < p) (hk : 0 ≤ k) (hCv : 0 < Cv)
    (ha₀ : 2 ≤ a₀) {I : Set ℝ} (hI : I.OrdConnected) {a : ℝ → ℝ}
    (hac : ∀ s ∈ I, ∀ t ∈ I, AbsolutelyContinuousOnInterval a s t)
    (hlow : ∀ t ∈ I, a₀ ≤ a t)
    (hspeed : ∀ᵐ t, t ∈ I → |deriv a t| ≤ Cv * a t ^ k * Pstar (a t) ^ (-p))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hnear : |a t - a s| ≤ 1) :
    |a t - a s| ≤
      (Cv * (8 * Real.exp (1 / 2)) ^ p * 2 ^ k) * a s ^ k * Pstar (a s) ^ (-p) * |s - t| := by
  have ha₀1 : 1 ≤ a₀ := by linarith
  have ha₀' : 0 < a₀ := by linarith
  have hupper := kSepH_variation_le hCv ha₀1 hI hac hlow hspeed hs ht
  set m := min (a s) (a t)
  set M := max (a s) (a t)
  have hm1 : 1 ≤ m := by linarith [hlow s hs, hlow t ht, le_min (hlow s hs) (hlow t ht)]
  have hm0 : 0 < m := by linarith
  have hM0 : 0 < M := lt_of_lt_of_le hm0 (min_le_max)
  have has1 : 1 ≤ a s := by linarith [hlow s hs]
  have has0 : 0 < a s := by linarith
  have hM_le : M ≤ 2 * a s := by
    have h1 := (abs_le.mp hnear).2
    simp only [M, max_le_iff]; constructor <;> linarith
  have hdiff_eq : |kSepH p k a₀ (a t) - kSepH p k a₀ (a s)| = kSepH p k a₀ M - kSepH p k a₀ m := by
    have hnonneg : 0 ≤ kSepH p k a₀ M - kSepH p k a₀ m := by
      unfold kSepH
      rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_kSepDensity ha₀' hM0)
        (intervalIntegrable_kSepDensity ha₀' hm0)]
      exact intervalIntegral.integral_nonneg min_le_max fun v hv => kSepDensity_nonneg (by linarith [hv.1])
    rcases le_total (a s) (a t) with hl | hl
    · simp only [M, m, max_eq_right hl, min_eq_left hl] at hnonneg ⊢
      exact abs_of_nonneg hnonneg
    · simp only [M, m, max_eq_left hl, min_eq_right hl] at hnonneg ⊢
      rw [abs_sub_comm]; exact abs_of_nonneg hnonneg
  have hM_sub_m : M - m = |a t - a s| := by
    rcases le_total (a s) (a t) with hl | hl
    · simp only [M, m, max_eq_right hl, min_eq_left hl, abs_of_nonneg (by linarith : 0 ≤ a t - a s)]
    · simp only [M, m, max_eq_left hl, min_eq_right hl, abs_of_nonpos (by linarith : a t - a s ≤ 0)]; ring
  set c_vel : ℝ := (8 * Real.exp (1 / 2)) ^ (-p) * 2 ^ (-k)
  have hcvel0 : 0 < c_vel := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos two_pos _)
  have hPpk0 : 0 < Pstar (a s) ^ p * a s ^ (-k) :=
    mul_pos (Real.rpow_pos_of_pos (Pstar_pos has0) _) (Real.rpow_pos_of_pos has0 _)
  have hlower : c_vel * (Pstar (a s) ^ p * a s ^ (-k)) * |a t - a s| ≤
      kSepH p k a₀ M - kSepH p k a₀ m := by
    unfold kSepH
    rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_kSepDensity ha₀' hM0)
      (intervalIntegrable_kSepDensity ha₀' hm0)]
    have hconst : ∫ v in m..M, c_vel * (Pstar (a s) ^ p * a s ^ (-k)) ≤
        ∫ v in m..M, kSepDensity p k v := by
      apply intervalIntegral.integral_mono_on min_le_max (by simp)
        (intervalIntegrable_kSepDensity hm0 hM0)
      intro v hv
      have hv1 : 1 ≤ v := hm1.trans hv.1
      have hv0 : 0 < v := by linarith
      have hv_le_2a : v ≤ 2 * a s := hv.2.trans hM_le
      have hP_rat : Pstar (a s) ≤ 8 * Real.exp (1 / 2) * Pstar v := by
        rcases le_total v (a s) with hva | hav
        · have has_le : a s ≤ v + 1 := by
            have h1 := (abs_le.mp hnear).1
            have h2 : a s - 1 ≤ m := le_min (by linarith) (by linarith)
            linarith [hv.1]
          exact Pstar_unit_ratio hv1 hva has_le
        · have hmono : Pstar (a s) ≤ Pstar v := by
            have h := monotoneOn_of_deriv_nonneg (convex_Ici (1 : ℝ))
              (fun x hx => (continuousAt_Pstar (by linarith [mem_Ici.mp hx])).continuousWithinAt)
              (fun x hx => (hasDerivAt_Pstar (by linarith [mem_Ici.mp (interior_subset hx)])).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                have hx0 : 0 < x := by linarith [mem_Ici.mp (interior_subset hx)]
                rw [(hasDerivAt_Pstar hx0).deriv]
                have := Pstar_pos hx0; positivity)
            exact h has1 hv1 hav
          have h8 : (1 : ℝ) ≤ 8 * Real.exp (1 / 2) := by
            have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
          exact hmono.trans (le_mul_of_one_le_left (Pstar_pos hv0).le h8)
      have hc : 0 < 8 * Real.exp (1 / 2) := by positivity
      have hpAs := Pstar_pos has0
      have h1 : Pstar (a s) / (8 * Real.exp (1 / 2)) ≤ Pstar v := (div_le_iff₀ hc).mpr (by linarith)
      have h2 : (8 * Real.exp (1 / 2)) ^ (-p) * Pstar (a s) ^ p ≤ Pstar v ^ p := by
        have h3 := Real.rpow_le_rpow (div_nonneg hpAs.le hc.le) h1 hp.le
        rw [Real.div_rpow hpAs.le hc.le, div_eq_mul_inv, ← Real.rpow_neg hc.le, mul_comm] at h3
        exact h3
      have h4 : 2 ^ (-k) * a s ^ (-k) ≤ v ^ (-k) := by
        have h5 := Real.rpow_le_rpow_of_nonpos hv0 hv_le_2a (by linarith : -k ≤ 0)
        rwa [Real.mul_rpow (by norm_num) has0.le] at h5
      unfold kSepDensity
      have hPasp : 0 ≤ Pstar (a s) ^ p := Real.rpow_nonneg hpAs.le _
      calc c_vel * (Pstar (a s) ^ p * a s ^ (-k))
          = ((8 * Real.exp (1 / 2)) ^ (-p) * Pstar (a s) ^ p) * (2 ^ (-k) * a s ^ (-k)) := by
            simp only [c_vel]; ring
        _ ≤ Pstar v ^ p * v ^ (-k) :=
            mul_le_mul h2 h4 (by positivity) (Real.rpow_nonneg (Pstar_pos hv0).le _)
    rw [intervalIntegral.integral_const, smul_eq_mul, hM_sub_m] at hconst
    linarith
  have hev := endpoint_velocity (at_ := a t) (as_ := a s) hcvel0 hPpk0
    (by rw [hdiff_eq]; exact hlower) hupper
  refine hev.trans (le_of_eq ?_)
  have h1 : (c_vel)⁻¹ = (8 * Real.exp (1 / 2)) ^ p * 2 ^ k := by
    simp only [c_vel, mul_inv, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 8 * Real.exp (1 / 2)),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
  have h2 : (Pstar (a s) ^ p * a s ^ (-k))⁻¹ = a s ^ k * Pstar (a s) ^ (-p) := by
    rw [mul_inv, Real.rpow_neg (Pstar_pos has0).le, Real.rpow_neg has0.le, inv_inv]; ring
  rw [div_div, div_eq_mul_inv, mul_inv, h1, h2]; ring

set_option maxHeartbeats 1500000 in
/-- **Theorem `modalpairv4:theorem`** (*The external time factor in a modal coefficient difference*,
paper lines 20810–20935):
Under the slow-path bound (`allpairv4:speed`), admissible `𝒜` (`|(log 𝒜)'| ≤ C_A`), measurable
`h : ℝ → ℂ` with `‖h t‖ ≤ B * 𝒜 (a t)`, and frozen kernel `K_s` (reduced or full artificial) with
prepared (`K_s ∘ ι_𝒢`), burning (`K_s ∘ C_{r,s}`), and ordinary (`K_s`) moments at rate `c_f`,
for an actual modal difference `diffM(t) = (𝓛_t - 𝓛_s) M_i(t) ∈ 𝒳` satisfying:
- on nearby pairs `|a t - a s| ≤ 1`, the exact `mixedreactv4:theorem` split
  `diffM t = (a t - a s) • ι_𝒢 (dM_prep t) + (μ t - μ s) • ι_𝒢 (Mu_prep t) + C_{r,s} (H_ts t)`
  with `‖dM_prep t‖_𝒢 ≤ N_m * (1 + a s)^{d_m} * P_s`,
  `‖Mu_prep t‖_𝒢 ≤ N_m * (1 + a s)^{d_m} * √P_s`,
  `‖H_ts t‖_X ≤ N_m * (1 + a s)^{d_m} * |b t - b s|`,
  where `|b t - b s| ≤ C_b * |a t - a s|` and `|μ t - μ s| ≤ C_μ * μ_s * |a t - a s|` with
  `μ_s ≤ 1`, and
- globally on `E`, the coarse physical bound `‖diffM t‖_𝒳 ≤ N_m * (1 + max (a s) (a t))^{d_m} * P_*(max (a s) (a t))^3`,

proves (with `c_* = c_f / 2` and a uniform threshold `a₁ ≥ 2` independent of `I, E, a, h, B, s`)
that for every `q : ℕ`, `0 ≤ σ < c_*`, `J ≥ max 1 (p + 1)`, and every measurable subset `E ⊆ I`:
1. The unweighted vector convolution `t ↦ K_s (s - t) (h t • diffM t)` is Bochner integrable on `E`
   and the weighted norm is integrable on `E`.
2. Separated-pair bound on `E ∩ {t | 1 < |a t - a s|}`:
   `≤ M_ord q * N_m * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q)`.
3. (`modalpairv4:bound`): Full bound on `E`:
   `≤ N_q(a_s) * B * 𝒜 (a s) / (P (a s) ^ p * a s ^ (q + 1))`. -/
theorem modalpairv4_theorem
    {𝒢 X 𝒳 𝒴 : Type*}
    [NormedAddCommGroup 𝒢] [NormedSpace ℂ 𝒢]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳]
    [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴]
    {p k Cv c_f C_A d_m cP CP C_b C_μ J : ℝ}
    (hp : 0 < p) (hk : 0 ≤ k) (hCv : 0 < Cv) (hcf : 0 < c_f)
    (hCA : 0 ≤ C_A) (hdm : 0 ≤ d_m) (hcP : 0 < cP) (hCP : 0 < CP)
    (hCb : 0 ≤ C_b) (hCμ : 0 ≤ C_μ) (hJ : max 1 (p + 1) ≤ J) :
    let c_star : ℝ := c_f / 2
    let C_vel : ℝ := Cv * (8 * Real.exp (1 / 2)) ^ p * 2 ^ k * CP ^ p
    ∃ a₁ : ℝ, 2 ≤ a₁ ∧
      ∀ (a₀ : ℝ), a₁ ≤ a₀ →
      ∀ (P : ℝ → ℝ), (∀ x, 1 ≤ x → 1 ≤ P x ∧ cP * Pstar x ≤ P x ∧ P x ≤ CP * Pstar x) →
      ∀ (𝒜 𝒜' : ℝ → ℝ),
        (∀ x, 0 < 𝒜 x) → (∀ x, HasDerivAt 𝒜 (𝒜' x) x) → (∀ x, |𝒜' x / 𝒜 x| ≤ C_A) →
      ∀ (I E : Set ℝ), I.OrdConnected → MeasurableSet E → E ⊆ I →
      ∀ (a b_par μ_par : ℝ → ℝ),
        (∀ u ∈ I, ∀ v ∈ I, AbsolutelyContinuousOnInterval a u v) →
        (∀ t ∈ I, a₀ ≤ a t) →
        (∀ᵐ t, t ∈ I → |deriv a t| ≤ Cv * a t ^ k * Pstar (a t) ^ (-p)) →
      ∀ (s : ℝ), s ∈ I →
        (0 ≤ μ_par s ∧ μ_par s ≤ 1) →
        (∀ t ∈ E, |a t - a s| ≤ 1 →
          |b_par t - b_par s| ≤ C_b * |a t - a s| ∧
          |μ_par t - μ_par s| ≤ C_μ * μ_par s * |a t - a s|) →
      ∀ (B N_m : ℝ) (M_prep M_burn M_ord : ℕ → ℝ),
        0 ≤ B → 1 ≤ N_m → (∀ q, 0 ≤ M_prep q) → (∀ q, 0 ≤ M_burn q) → (∀ q, 0 ≤ M_ord q) →
      ∀ (h : ℝ → ℂ), AEStronglyMeasurable h (volume.restrict E) →
        (∀ t ∈ E, ‖h t‖ ≤ B * 𝒜 (a t)) →
      ∀ (ιG : 𝒢 →L[ℂ] 𝒳) (Cr : X →L[ℂ] 𝒳)
        (diffM : ℝ → 𝒳) (dM_prep Mu_prep : ℝ → 𝒢) (H_ts : ℝ → X),
        AEStronglyMeasurable diffM (volume.restrict E) →
        -- Nearby `mixedreactv4:theorem` split
        (∀ t ∈ E, |a t - a s| ≤ 1 →
          diffM t =
            ((a t - a s : ℝ) : ℂ) • ιG (dM_prep t) +
            ((μ_par t - μ_par s : ℝ) : ℂ) • ιG (Mu_prep t) +
            Cr (H_ts t) ∧
          ‖dM_prep t‖ ≤ N_m * (1 + a s) ^ d_m * P (a s) ∧
          ‖Mu_prep t‖ ≤ N_m * (1 + a s) ^ d_m * √(P (a s)) ∧
          ‖H_ts t‖ ≤ N_m * (1 + a s) ^ d_m * |b_par t - b_par s|) →
        -- Separated coarse physical bound `‖(𝓛_t - 𝓛_s) M_i(t)‖_{X_s²} ≤ N(A) P_*(A)^3`
        (∀ t ∈ E, ‖diffM t‖ ≤ N_m * (1 + max (a s) (a t)) ^ d_m * Pstar (max (a s) (a t)) ^ 3) →
      ∀ (K_s : ℝ → 𝒳 →L[ℂ] 𝒴),
        AEStronglyMeasurable K_s volume →
        -- Prepared moments at rate `c_f`
        (∀ q : ℕ, Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp ιG‖) volume) →
        (∀ q : ℕ, (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp ιG‖) ≤
          M_prep q / (P (a s) * a s ^ q)) →
        -- Burning moments at rate `c_f`
        (∀ q : ℕ, Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp Cr‖) volume) →
        (∀ q : ℕ, (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp Cr‖) ≤
          M_burn q / a s ^ q) →
        -- Ordinary moments at rate `c_f`
        (∀ q : ℕ, Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) volume) →
        (∀ q : ℕ, (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) ≤
          M_ord q * P (a s) / a s ^ q) →
        -- Conclusions
        IntegrableOn (fun t : ℝ => K_s (s - t) (h t • diffM t)) E volume ∧
        ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_star →
          IntegrableOn (fun t : ℝ => |s - t| ^ q * Real.exp (σ * a s * |s - t|) *
            ‖K_s (s - t) (h t • diffM t)‖) E volume ∧
          (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) ≤
            M_ord q * N_m * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) ∧
          (∫ t in E,
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) ≤
            (Real.exp C_A * C_vel * a s ^ k * N_m * (1 + a s) ^ d_m *
              ((1 + C_μ) * M_prep (q + 1) + C_b * M_burn (q + 1)) + M_ord q * N_m) *
              B * 𝒜 (a s) / (P (a s) ^ p * a s ^ (q + 1)) := by
  intro c_star C_vel
  set η : ℝ := c_f / 2
  have hη : 0 < η := by positivity
  -- Note `Pstar A ^ 3 ≤ (4 * √A * exp (A / 2))^3 ≤ 64 * (1 + A)^2 * exp (3 A / 2)`
  -- Absorbing `64 * (1 + A)^{d_m + 2} * exp ((C_A + 3) * A)`:
  obtain ⟨a_abs, ha_abs1, habs⟩ := allpairv4_absorption hp hk hCv hη (J := J + 1) (by linarith [le_max_left 1 (p + 1)])
    (D := C_A + 4) (by linarith) (d := d_m + 2) (by linarith) hCP
  -- Threshold so `64 ≤ exp A` (i.e. `A ≥ 5`) and `a_s ≤ cP * Pstar a_s` (so `a_s ≤ P (a s) ≤ P (a s)^{J - p}`)
  obtain ⟨a_lin, ha_lin⟩ := (tendsto_exp_mul_div_rpow_atTop (1 : ℝ) (1 / 2) (by norm_num)).eventually_ge_atTop (1 / cP)
    |>.exists_forall_of_atTop
  refine ⟨max (max a_abs 6) (max a_lin 2), (le_max_right _ _).trans (le_max_right _ _),
    fun a₀ ha₀ P hP 𝒜 𝒜' h𝒜0 h𝒜d h𝒜b I E hI hE hEI a b_par μ_par hac hlow hspeed s hs
      hμs hpar_near B N_m M_prep M_burn M_ord hB hNm hMp hMb hMo h hh_m hh_bd ιG Cr diffM
      dM_prep Mu_prep H_ts hdiff_m hsplit hcoarse K_s hKs_m hKp_int hKp_bd hKb_int hKb_bd
      hKo_int hKo_bd => ?_⟩
  have ha_abs_le : a_abs ≤ a₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans ha₀
  have ha6_le : 6 ≤ a₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans ha₀
  have ha_lin_le : a_lin ≤ a₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans ha₀
  have ha2_le : 2 ≤ a₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans ha₀
  have has_ge : a₀ ≤ a s := hlow s hs
  have has1 : 1 ≤ a s := by linarith
  have has0 : 0 < a s := by linarith
  obtain ⟨hPs1, hPs_lo, hPs_hi⟩ := hP (a s) has1
  have hPs0 : 0 < P (a s) := by linarith
  have h𝒜s0 : 0 < 𝒜 (a s) := h𝒜0 (a s)
  have hcont_a : ContinuousOn a I := continuousOn_of_ac_ordConnected hac
  set E_far : Set ℝ := E ∩ {t : ℝ | 1 < |a t - a s|}
  set E_near : Set ℝ := E ∩ {t : ℝ | |a t - a s| ≤ 1}
  have hE_far_m : MeasurableSet E_far := measurableSet_separated_subset hE hEI hcont_a s
  have hE_near_m : MeasurableSet E_near := by
    have heq : E_near = E \ E_far := by
      ext t
      simp only [E_near, E_far, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]
      constructor
      · rintro ⟨htE, hle⟩; exact ⟨htE, fun h => not_lt_of_ge hle h.2⟩
      · rintro ⟨htE, hnot⟩; exact ⟨htE, not_lt.mp fun hlt => hnot ⟨htE, hlt⟩⟩
    rw [heq]; exact hE.diff hE_far_m
  have hE_union : E = E_near ∪ E_far := by
    ext t; simp only [E_near, E_far, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro ht; rcases le_or_gt |a t - a s| 1 with h1 | h1
      · exact Or.inl ⟨ht, h1⟩
      · exact Or.inr ⟨ht, h1⟩
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hE_disj : Disjoint E_near E_far :=
    Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge (mem_ofPred_eq.mp h1.2) (mem_ofPred_eq.mp h2.2)
  have hKs_sub_m : AEStronglyMeasurable (fun t : ℝ => K_s (s - t)) (volume.restrict E) :=
    (hKs_m.comp_measurePreserving (Measure.measurePreserving_sub_left volume s)).restrict
  have hvec_m : AEStronglyMeasurable (fun t : ℝ => K_s (s - t) (h t • diffM t)) (volume.restrict E) :=
    (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := 𝒳) (F := 𝒴)).continuous.comp_aestronglyMeasurable
      (hKs_sub_m.prodMk (hh_m.smul hdiff_m))
  -- `a_s ≤ P (a s)` from `a_lin`, hence `P (a s)^p * a_s ≤ P (a s)^J`
  have has_le_Ps : a s ≤ P (a s) := by
    have h1 := ha_lin (a s) (ha_lin_le.trans has_ge)
    rw [Real.rpow_one, div_le_div_iff₀ hcP has0] at h1
    have h2 : Real.exp (1 / 2 * a s) ≤ Pstar (a s) := by
      have hsq : 1 ≤ √(a s) := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt has1
      have := (Pstar_bounds has1).1
      rw [show (1 : ℝ) / 2 * a s = a s / 2 by ring]
      nlinarith [Real.exp_pos (a s / 2)]
    have h3 : a s ≤ cP * Real.exp (1 / 2 * a s) := by linarith
    have h4 : cP * Real.exp (1 / 2 * a s) ≤ cP * Pstar (a s) := mul_le_mul_of_nonneg_left h2 hcP.le
    linarith
  have hPJ_ge : P (a s) ^ p * a s ≤ P (a s) ^ J := by
    calc P (a s) ^ p * a s ≤ P (a s) ^ p * P (a s) :=
          mul_le_mul_of_nonneg_left has_le_Ps (by positivity)
      _ = P (a s) ^ (p + 1) := by rw [Real.rpow_add hPs0, Real.rpow_one]
      _ ≤ P (a s) ^ J := Real.rpow_le_rpow_of_exponent_le hPs1 ((le_max_right 1 (p + 1)).trans hJ)
  -- Core nearby pointwise bound (gaining a factor `|s - t|` via `modalpairv4_nearvelocity` + `modal_near_sum`)
  set N_near : ℝ := Real.exp C_A * C_vel * a s ^ k * N_m * (1 + a s) ^ d_m * B * 𝒜 (a s) * P (a s) ^ (-p)
  have hPstar_to_P : Pstar (a s) ^ (-p) ≤ CP ^ p * P (a s) ^ (-p) := by
    have h1 : P (a s) / CP ≤ Pstar (a s) := (div_le_iff₀ hCP).mpr (by linarith)
    have h2 := Real.rpow_le_rpow_of_nonpos (div_pos hPs0 hCP) h1 (by linarith : -p ≤ 0)
    calc Pstar (a s) ^ (-p) ≤ (P (a s) / CP) ^ (-p) := h2
      _ = CP ^ p * P (a s) ^ (-p) := by
          rw [Real.div_rpow hPs0.le hCP.le, Real.rpow_neg hCP.le, div_inv_eq_mul]; ring
  have hnear_norm : ∀ t ∈ E_near,
      ‖K_s (s - t) (h t • diffM t)‖ ≤
        N_near * |s - t| *
          (((1 + C_μ) * P (a s)) * ‖(K_s (s - t)).comp ιG‖ + C_b * ‖(K_s (s - t)).comp Cr‖) := by
    intro t ⟨htE, ht_near⟩
    have htI : t ∈ I := hEI htE
    obtain ⟨hsp, hdM, hMu, hH⟩ := hsplit t htE ht_near
    obtain ⟨hb_diff, hμ_diff⟩ := hpar_near t htE ht_near
    have hvel0 := modalpairv4_nearvelocity hp hk hCv ha2_le hI hac hlow hspeed hs htI ht_near
    have hvel : |a t - a s| ≤ C_vel * a s ^ k * P (a s) ^ (-p) * |s - t| := by
      calc |a t - a s|
          ≤ (Cv * (8 * Real.exp (1 / 2)) ^ p * 2 ^ k) * a s ^ k * Pstar (a s) ^ (-p) * |s - t| := hvel0
        _ ≤ (Cv * (8 * Real.exp (1 / 2)) ^ p * 2 ^ k) * a s ^ k * (CP ^ p * P (a s) ^ (-p)) * |s - t| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hPstar_to_P (by positivity)) (abs_nonneg _)
        _ = C_vel * a s ^ k * P (a s) ^ (-p) * |s - t| := by simp only [C_vel]; ring
    have hArat : 𝒜 (a t) ≤ Real.exp C_A * 𝒜 (a s) := by
      have h1 := amplitude_ratio h𝒜0 h𝒜d h𝒜b (x := a s) (y := a t)
      exact h1.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_of_le_one_right hCA ht_near)) h𝒜s0.le)
    have hht : ‖h t‖ ≤ B * (Real.exp C_A * 𝒜 (a s)) :=
      (hh_bd t htE).trans (mul_le_mul_of_nonneg_left hArat hB)
    have hsqP_le : √(P (a s)) ≤ P (a s) := by
      rw [Real.sqrt_le_left hPs0.le]; nlinarith
    have h1 : ‖K_s (s - t) (ιG (dM_prep t))‖ ≤ N_m * (1 + a s) ^ d_m * P (a s) * ‖(K_s (s - t)).comp ιG‖ := by
      calc ‖K_s (s - t) (ιG (dM_prep t))‖
          ≤ ‖(K_s (s - t)).comp ιG‖ * ‖dM_prep t‖ := ((K_s (s - t)).comp ιG).le_opNorm (dM_prep t)
        _ ≤ ‖(K_s (s - t)).comp ιG‖ * (N_m * (1 + a s) ^ d_m * P (a s)) :=
            mul_le_mul_of_nonneg_left hdM (norm_nonneg _)
        _ = N_m * (1 + a s) ^ d_m * P (a s) * ‖(K_s (s - t)).comp ιG‖ := by ring
    have h2 : ‖K_s (s - t) (ιG (Mu_prep t))‖ ≤ N_m * (1 + a s) ^ d_m * P (a s) * ‖(K_s (s - t)).comp ιG‖ := by
      have hMu' : ‖Mu_prep t‖ ≤ N_m * (1 + a s) ^ d_m * P (a s) :=
        hMu.trans (mul_le_mul_of_nonneg_left hsqP_le (by positivity))
      calc ‖K_s (s - t) (ιG (Mu_prep t))‖
          ≤ ‖(K_s (s - t)).comp ιG‖ * ‖Mu_prep t‖ := ((K_s (s - t)).comp ιG).le_opNorm (Mu_prep t)
        _ ≤ ‖(K_s (s - t)).comp ιG‖ * (N_m * (1 + a s) ^ d_m * P (a s)) :=
            mul_le_mul_of_nonneg_left hMu' (norm_nonneg _)
        _ = N_m * (1 + a s) ^ d_m * P (a s) * ‖(K_s (s - t)).comp ιG‖ := by ring
    have h3 : ‖K_s (s - t) (Cr (H_ts t))‖ ≤ N_m * (1 + a s) ^ d_m * |b_par t - b_par s| * ‖(K_s (s - t)).comp Cr‖ := by
      calc ‖K_s (s - t) (Cr (H_ts t))‖
          ≤ ‖(K_s (s - t)).comp Cr‖ * ‖H_ts t‖ := ((K_s (s - t)).comp Cr).le_opNorm (H_ts t)
        _ ≤ ‖(K_s (s - t)).comp Cr‖ * (N_m * (1 + a s) ^ d_m * |b_par t - b_par s|) :=
            mul_le_mul_of_nonneg_left hH (norm_nonneg _)
        _ = N_m * (1 + a s) ^ d_m * |b_par t - b_par s| * ‖(K_s (s - t)).comp Cr‖ := by ring
    have hdiff_norm : ‖K_s (s - t) (diffM t)‖ ≤
        |a t - a s| * (N_m * (1 + a s) ^ d_m * P (a s) * ‖(K_s (s - t)).comp ιG‖) +
        |μ_par t - μ_par s| * (N_m * (1 + a s) ^ d_m * P (a s) * ‖(K_s (s - t)).comp ιG‖) +
        |b_par t - b_par s| * (N_m * (1 + a s) ^ d_m * ‖(K_s (s - t)).comp Cr‖) := by
      rw [hsp, map_add, map_add, map_smul, map_smul]
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      refine add_le_add (add_le_add ?_ ?_) ?_
      · exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      · linarith
    have hμ_le : |μ_par t - μ_par s| ≤ C_μ * (C_vel * a s ^ k * P (a s) ^ (-p) * |s - t|) := by
      calc |μ_par t - μ_par s| ≤ C_μ * μ_par s * |a t - a s| := hμ_diff
        _ ≤ C_μ * 1 * |a t - a s| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμs.2 hCμ) (abs_nonneg _)
        _ = C_μ * |a t - a s| := by ring
        _ ≤ C_μ * (C_vel * a s ^ k * P (a s) ^ (-p) * |s - t|) := mul_le_mul_of_nonneg_left hvel hCμ
    have hsum_step : ‖K_s (s - t) (diffM t)‖ ≤
        (C_vel * a s ^ k * P (a s) ^ (-p) * |s - t|) * (N_m * (1 + a s) ^ d_m) *
          (((1 + C_μ) * P (a s)) * ‖(K_s (s - t)).comp ιG‖ + C_b * ‖(K_s (s - t)).comp Cr‖) := by
      have hb_term : |b_par t - b_par s| * (N_m * (1 + a s) ^ d_m * ‖(K_s (s - t)).comp Cr‖) ≤
          |a t - a s| * (C_b * (N_m * (1 + a s) ^ d_m * ‖(K_s (s - t)).comp Cr‖)) := by
        have := mul_le_mul_of_nonneg_right hb_diff (by positivity : 0 ≤ N_m * (1 + a s) ^ d_m * ‖(K_s (s - t)).comp Cr‖)
        linarith
      have hcomb : ‖K_s (s - t) (diffM t)‖ ≤
          C_vel * a s ^ k * P (a s) ^ (-p) * |s - t| *
            (N_m * (1 + a s) ^ d_m * P (a s) * ‖(K_s (s - t)).comp ιG‖ +
              C_μ * (N_m * (1 + a s) ^ d_m * P (a s) * ‖(K_s (s - t)).comp ιG‖) +
              C_b * (N_m * (1 + a s) ^ d_m * ‖(K_s (s - t)).comp Cr‖)) := by
        have h3' : |a t - a s| * (C_b * (N_m * (1 + a s) ^ d_m * ‖(K_s (s - t)).comp Cr‖)) ≤
            (C_vel * a s ^ k * P (a s) ^ (-p) * |s - t|) *
              (C_b * (N_m * (1 + a s) ^ d_m * ‖(K_s (s - t)).comp Cr‖)) :=
          mul_le_mul_of_nonneg_right hvel (by positivity)
        have h1' := mul_le_mul_of_nonneg_right hvel
          (by positivity : 0 ≤ N_m * (1 + a s) ^ d_m * P (a s) * ‖(K_s (s - t)).comp ιG‖)
        have h2' := mul_le_mul_of_nonneg_right hμ_le
          (by positivity : 0 ≤ N_m * (1 + a s) ^ d_m * P (a s) * ‖(K_s (s - t)).comp ιG‖)
        linarith
      exact hcomb.trans (le_of_eq (by ring))
    rw [map_smul, norm_smul]
    calc ‖h t‖ * ‖K_s (s - t) (diffM t)‖
        ≤ (B * (Real.exp C_A * 𝒜 (a s))) *
            ((C_vel * a s ^ k * P (a s) ^ (-p) * |s - t|) * (N_m * (1 + a s) ^ d_m) *
              (((1 + C_μ) * P (a s)) * ‖(K_s (s - t)).comp ιG‖ + C_b * ‖(K_s (s - t)).comp Cr‖)) :=
          mul_le_mul hht hsum_step (norm_nonneg _) (by positivity)
      _ = N_near * |s - t| *
            (((1 + C_μ) * P (a s)) * ‖(K_s (s - t)).comp ιG‖ + C_b * ‖(K_s (s - t)).comp Cr‖) := by
          simp only [N_near]; ring
  -- Core separated pointwise bound using `allpairv4_absorption`
  set C_far : ℝ := N_m * B * 𝒜 (a s) * P (a s) ^ (-(J + 1))
  have hfar_norm : ∀ t ∈ E_far,
      ‖K_s (s - t) (h t • diffM t)‖ ≤ C_far * Real.exp (η * a s * |s - t|) * ‖K_s (s - t)‖ := by
    intro t ⟨htE, ht_far⟩
    have htI : t ∈ I := hEI htE
    have hsep' : 1 < |a s - a t| := by rwa [abs_sub_comm]
    have habs_st := habs a₀ ha_abs_le P (fun x hx => ⟨lt_of_lt_of_le one_pos (hP x hx).1, (hP x hx).2.2⟩)
      I a hI hac hlow hspeed s hs t htI hsep'
    set A := max (a s) (a t)
    have hA6 : 6 ≤ A := le_trans (ha6_le.trans has_ge) (le_max_left _ _)
    have hA1 : 1 ≤ A := by linarith
    have hA0 : 0 < A := by linarith
    have hdiff_le_A : |a t - a s| ≤ A := by
      have hat_nonneg : 0 ≤ a t := le_trans (by linarith) (hlow t htI)
      rw [abs_le]; constructor <;> linarith [le_max_left (a s) (a t), le_max_right (a s) (a t)]
    have hArat : 𝒜 (a t) ≤ Real.exp (C_A * A) * 𝒜 (a s) := by
      have h1 := amplitude_ratio h𝒜0 h𝒜d h𝒜b (x := a s) (y := a t)
      exact h1.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdiff_le_A hCA)) h𝒜s0.le)
    have hPstar3 : Pstar A ^ 3 ≤ (1 + A) ^ (2 : ℝ) * Real.exp (4 * A) := by
      have h1 : Pstar A ≤ 4 * √A * Real.exp (A / 2) := (Pstar_bounds hA1).2
      have hsq : √A ^ 3 ≤ (1 + A) ^ 2 := by
        have hsqA : √A * √A = A := Real.mul_self_sqrt hA0.le
        have hsq_le : √A ≤ 1 + A := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
        calc √A ^ 3 = (√A * √A) * √A := by ring
          _ = A * √A := by rw [hsqA]
          _ ≤ (1 + A) * (1 + A) := mul_le_mul (by linarith) hsq_le (Real.sqrt_nonneg _) (by linarith)
          _ = (1 + A) ^ 2 := by ring
      have h64 : (64 : ℝ) ≤ Real.exp (5 / 2 * A) := by
        have h2 : (1 + 5 / 2 * A / 2) ^ 2 ≤ Real.exp (5 / 2 * A) := by
          have := Real.add_one_le_exp (5 / 2 * A / 2)
          have hp2 := pow_le_pow_left₀ (by linarith) this 2
          calc (1 + 5 / 2 * A / 2) ^ 2 = (5 / 2 * A / 2 + 1) ^ 2 := by ring
            _ ≤ Real.exp (5 / 2 * A / 2) ^ 2 := hp2
            _ = Real.exp (5 / 2 * A) := by rw [sq, ← Real.exp_add]; congr 1; ring
        nlinarith
      calc Pstar A ^ 3 ≤ (4 * √A * Real.exp (A / 2)) ^ 3 :=
            pow_le_pow_left₀ (Pstar_pos hA0).le h1 3
        _ = 64 * √A ^ 3 * Real.exp (A / 2) ^ 3 := by ring
        _ = 64 * √A ^ 3 * Real.exp (3 / 2 * A) := by
            rw [← Real.exp_nat_mul]; congr 2; ring
        _ ≤ Real.exp (5 / 2 * A) * (1 + A) ^ 2 * Real.exp (3 / 2 * A) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h64 hsq (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = (1 + A) ^ (2 : ℝ) * (Real.exp (5 / 2 * A) * Real.exp (3 / 2 * A)) := by
            rw [show (1 + A) ^ (2 : ℝ) = (1 + A) ^ 2 by norm_cast]; ring
        _ = (1 + A) ^ (2 : ℝ) * Real.exp (4 * A) := by
            rw [← Real.exp_add, show 5 / 2 * A + 3 / 2 * A = 4 * A by ring]
    have hprod_le : (1 + A) ^ d_m * Pstar A ^ 3 * Real.exp (C_A * A) ≤
        (1 + A) ^ (d_m + 2) * Real.exp ((C_A + 4) * A) := by
      calc (1 + A) ^ d_m * Pstar A ^ 3 * Real.exp (C_A * A)
          ≤ (1 + A) ^ d_m * ((1 + A) ^ (2 : ℝ) * Real.exp (4 * A)) * Real.exp (C_A * A) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hPstar3 (by positivity)) (Real.exp_pos _).le
        _ = ((1 + A) ^ d_m * (1 + A) ^ (2 : ℝ)) * (Real.exp (C_A * A) * Real.exp (4 * A)) := by ring
        _ = (1 + A) ^ (d_m + 2) * Real.exp ((C_A + 4) * A) := by
            rw [← Real.rpow_add (by linarith : (0 : ℝ) < 1 + A), ← Real.exp_add,
              show C_A * A + 4 * A = (C_A + 4) * A by ring]
    have hprod_abs : (1 + A) ^ d_m * Pstar A ^ 3 * Real.exp (C_A * A) ≤
        P (a s) ^ (-(J + 1)) * Real.exp (η * a s * |s - t|) := by
      have h1 : Real.exp (-η * a s * |s - t|) * ((1 + A) ^ d_m * Pstar A ^ 3 * Real.exp (C_A * A)) ≤
          P (a s) ^ (-(J + 1)) := by
        calc Real.exp (-η * a s * |s - t|) * ((1 + A) ^ d_m * Pstar A ^ 3 * Real.exp (C_A * A))
            ≤ Real.exp (-η * a s * |s - t|) * ((1 + A) ^ (d_m + 2) * Real.exp ((C_A + 4) * A)) :=
              mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
          _ = Real.exp (-η * a s * |s - t|) * (1 + A) ^ (d_m + 2) * Real.exp ((C_A + 4) * A) := by ring
          _ ≤ P (a s) ^ (-(J + 1)) := habs_st
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (η * a s * |s - t|)).le
      have hcancel : Real.exp (-η * a s * |s - t|) * Real.exp (η * a s * |s - t|) = 1 := by
        rw [← Real.exp_add]; simp [neg_mul]
      have h3 : Real.exp (-η * a s * |s - t|) * ((1 + A) ^ d_m * Pstar A ^ 3 * Real.exp (C_A * A)) *
          Real.exp (η * a s * |s - t|) = (1 + A) ^ d_m * Pstar A ^ 3 * Real.exp (C_A * A) := by
        calc _ = (Real.exp (-η * a s * |s - t|) * Real.exp (η * a s * |s - t|)) *
              ((1 + A) ^ d_m * Pstar A ^ 3 * Real.exp (C_A * A)) := by ring
          _ = _ := by rw [hcancel, one_mul]
      linarith
    rw [map_smul, norm_smul]
    have h1 : ‖K_s (s - t) (diffM t)‖ ≤ ‖K_s (s - t)‖ * (N_m * (1 + A) ^ d_m * Pstar A ^ 3) :=
      ((K_s (s - t)).le_opNorm (diffM t)).trans
        (mul_le_mul_of_nonneg_left (hcoarse t htE) (norm_nonneg _))
    have h2 : ‖h t‖ ≤ B * (Real.exp (C_A * A) * 𝒜 (a s)) :=
      (hh_bd t htE).trans (mul_le_mul_of_nonneg_left hArat hB)
    calc ‖h t‖ * ‖K_s (s - t) (diffM t)‖
        ≤ (B * (Real.exp (C_A * A) * 𝒜 (a s))) *
            (‖K_s (s - t)‖ * (N_m * (1 + A) ^ d_m * Pstar A ^ 3)) :=
          mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = (N_m * B * 𝒜 (a s)) * ((1 + A) ^ d_m * Pstar A ^ 3 * Real.exp (C_A * A)) * ‖K_s (s - t)‖ := by ring
      _ ≤ (N_m * B * 𝒜 (a s)) * (P (a s) ^ (-(J + 1)) * Real.exp (η * a s * |s - t|)) * ‖K_s (s - t)‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod_abs (by positivity)) (norm_nonneg _)
      _ = C_far * Real.exp (η * a s * |s - t|) * ‖K_s (s - t)‖ := by simp only [C_far]; ring
  -- Main proof for arbitrary `(q, σ)`
  have hmain : ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_star →
      IntegrableOn (fun t : ℝ => |s - t| ^ q * Real.exp (σ * a s * |s - t|) *
        ‖K_s (s - t) (h t • diffM t)‖) E volume ∧
      (∫ t in E_far, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) ≤
        M_ord q * N_m * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) ∧
      (∫ t in E, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) ≤
        (Real.exp C_A * C_vel * a s ^ k * N_m * (1 + a s) ^ d_m *
          ((1 + C_μ) * M_prep (q + 1) + C_b * M_burn (q + 1)) + M_ord q * N_m) *
          B * 𝒜 (a s) / (P (a s) ^ p * a s ^ (q + 1)) := by
    intro q σ hσ0 hσlt
    have hw_cont : Continuous (fun t : ℝ => |s - t| ^ q * Real.exp (σ * a s * |s - t|)) := by fun_prop
    have hwnorm_m : AEStronglyMeasurable (fun t : ℝ =>
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖)
        (volume.restrict E) :=
      hw_cont.aestronglyMeasurable.mul hvec_m.norm
    have hKp1_shift : Integrable (fun t : ℝ =>
        |s - t| ^ (q + 1) * Real.exp (c_f * a s * |s - t|) * ‖(K_s (s - t)).comp ιG‖) volume :=
      (hKp_int (q + 1)).comp_sub_left s
    have hKb1_shift : Integrable (fun t : ℝ =>
        |s - t| ^ (q + 1) * Real.exp (c_f * a s * |s - t|) * ‖(K_s (s - t)).comp Cr‖) volume :=
      (hKb_int (q + 1)).comp_sub_left s
    have hKo_shift : Integrable (fun t : ℝ =>
        |s - t| ^ q * Real.exp (c_f * a s * |s - t|) * ‖K_s (s - t)‖) volume :=
      (hKo_int q).comp_sub_left s
    set dom_near : ℝ → ℝ := fun t =>
      N_near * ((1 + C_μ) * P (a s)) *
        (|s - t| ^ (q + 1) * Real.exp (c_f * a s * |s - t|) * ‖(K_s (s - t)).comp ιG‖) +
      N_near * C_b *
        (|s - t| ^ (q + 1) * Real.exp (c_f * a s * |s - t|) * ‖(K_s (s - t)).comp Cr‖)
    have hdom_near_int : Integrable dom_near volume :=
      (hKp1_shift.const_mul _).add (hKb1_shift.const_mul _)
    have hnear_pt : ∀ t ∈ E_near,
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖ ≤ dom_near t := by
      intro t ht
      have hσ_cf : σ ≤ c_f := by simp only [c_star] at hσlt; linarith
      have hexp : Real.exp (σ * a s * |s - t|) ≤ Real.exp (c_f * a s * |s - t|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hσ_cf has0.le) (abs_nonneg _))
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hexp (pow_nonneg (abs_nonneg (s - t)) q))
        (hnear_norm t ht) (norm_nonneg _) (by positivity)
      have hpow : |s - t| ^ q * |s - t| = |s - t| ^ (q + 1) := by rw [pow_succ]
      refine h1.trans (le_of_eq ?_)
      simp only [dom_near]
      rw [← hpow]; ring
    have hfar_pt : ∀ t ∈ E_far,
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖ ≤
          C_far * (|s - t| ^ q * Real.exp (c_f * a s * |s - t|) * ‖K_s (s - t)‖) := by
      intro t ht
      have hexp : Real.exp (σ * a s * |s - t|) * Real.exp (η * a s * |s - t|) ≤
          Real.exp (c_f * a s * |s - t|) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsum : σ + η ≤ c_f := by simp only [η, c_star] at *; linarith
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum has0.le) (abs_nonneg (s - t))
        linarith
      calc |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖
          ≤ |s - t| ^ q * Real.exp (σ * a s * |s - t|) *
              (C_far * Real.exp (η * a s * |s - t|) * ‖K_s (s - t)‖) :=
            mul_le_mul_of_nonneg_left (hfar_norm t ht) (by positivity)
        _ = C_far * (|s - t| ^ q * (Real.exp (σ * a s * |s - t|) * Real.exp (η * a s * |s - t|)) *
              ‖K_s (s - t)‖) := by ring
        _ ≤ C_far * (|s - t| ^ q * Real.exp (c_f * a s * |s - t|) * ‖K_s (s - t)‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (norm_nonneg _))
              (by positivity)
    have hint_near : IntegrableOn (fun t : ℝ =>
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) E_near volume := by
      refine hdom_near_int.integrableOn.mono' (hwnorm_m.mono_set inter_subset_left)
        ((ae_restrict_iff' hE_near_m).mpr (ae_of_all _ fun t ht => ?_))
      rw [Real.norm_of_nonneg (by positivity)]
      exact hnear_pt t ht
    have hint_far : IntegrableOn (fun t : ℝ =>
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) E_far volume := by
      refine (hKo_shift.const_mul C_far).integrableOn.mono' (hwnorm_m.mono_set inter_subset_left)
        ((ae_restrict_iff' hE_far_m).mpr (ae_of_all _ fun t ht => ?_))
      rw [Real.norm_of_nonneg (by positivity)]
      exact hfar_pt t ht
    have hint_E : IntegrableOn (fun t : ℝ =>
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) E volume := by
      rw [hE_union]; exact hint_near.union hint_far
    have hnear_int_bd : ∫ t in E_near,
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖ ≤
        Real.exp C_A * C_vel * a s ^ k * N_m * (1 + a s) ^ d_m *
          ((1 + C_μ) * M_prep (q + 1) + C_b * M_burn (q + 1)) *
          B * 𝒜 (a s) / (P (a s) ^ p * a s ^ (q + 1)) := by
      have h1 := setIntegral_mono_on hint_near hdom_near_int.integrableOn hE_near_m hnear_pt
      have h2 : ∫ t in E_near, dom_near t ≤ ∫ t : ℝ, dom_near t :=
        setIntegral_le_integral hdom_near_int (ae_of_all _ fun t => by simp only [dom_near]; positivity)
      have hdom_eval : ∫ t : ℝ, dom_near t =
          N_near * ((1 + C_μ) * P (a s)) *
            (∫ τ : ℝ, |τ| ^ (q + 1) * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp ιG‖) +
          N_near * C_b *
            (∫ τ : ℝ, |τ| ^ (q + 1) * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp Cr‖) := by
        simp only [dom_near]
        rw [integral_add (hKp1_shift.const_mul _) (hKb1_shift.const_mul _),
          integral_const_mul, integral_const_mul,
          integral_sub_left_eq_self (fun τ : ℝ => |τ| ^ (q + 1) * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp ιG‖) volume s,
          integral_sub_left_eq_self (fun τ : ℝ => |τ| ^ (q + 1) * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp Cr‖) volume s]
      have h3 : ∫ t : ℝ, dom_near t ≤
          N_near * ((1 + C_μ) * P (a s)) * (M_prep (q + 1) / (P (a s) * a s ^ (q + 1))) +
          N_near * C_b * (M_burn (q + 1) / a s ^ (q + 1)) := by
        rw [hdom_eval]
        exact add_le_add (mul_le_mul_of_nonneg_left (hKp_bd (q + 1)) (by positivity))
          (mul_le_mul_of_nonneg_left (hKb_bd (q + 1)) (by positivity))
      have h4 : N_near * ((1 + C_μ) * P (a s)) * (M_prep (q + 1) / (P (a s) * a s ^ (q + 1))) +
            N_near * C_b * (M_burn (q + 1) / a s ^ (q + 1)) =
          Real.exp C_A * C_vel * a s ^ k * N_m * (1 + a s) ^ d_m *
            ((1 + C_μ) * M_prep (q + 1) + C_b * M_burn (q + 1)) *
            B * 𝒜 (a s) / (P (a s) ^ p * a s ^ (q + 1)) := by
        simp only [N_near]
        rw [Real.rpow_neg hPs0.le]
        have hPp : P (a s) ^ p ≠ 0 := (Real.rpow_pos_of_pos hPs0 p).ne'
        have haq1 : a s ^ (q + 1) ≠ 0 := (pow_pos has0 (q + 1)).ne'
        field_simp [hPs0.ne', hPp, haq1]
      linarith
    have hfar_int_bd : ∫ t in E_far,
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖ ≤
        M_ord q * N_m * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) := by
      have h1 := setIntegral_mono_on hint_far (hKo_shift.const_mul C_far).integrableOn hE_far_m hfar_pt
      have h2 : ∫ t in E_far, C_far * (|s - t| ^ q * Real.exp (c_f * a s * |s - t|) * ‖K_s (s - t)‖) ≤
          C_far * (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) := by
        calc ∫ t in E_far, C_far * (|s - t| ^ q * Real.exp (c_f * a s * |s - t|) * ‖K_s (s - t)‖)
            ≤ ∫ t : ℝ, C_far * (|s - t| ^ q * Real.exp (c_f * a s * |s - t|) * ‖K_s (s - t)‖) :=
              setIntegral_le_integral (hKo_shift.const_mul C_far) (ae_of_all _ fun t => by positivity)
          _ = C_far * (∫ t : ℝ, |s - t| ^ q * Real.exp (c_f * a s * |s - t|) * ‖K_s (s - t)‖) :=
              integral_const_mul _ _
          _ = C_far * (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) := by
              rw [integral_sub_left_eq_self
                (fun τ : ℝ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) volume s]
      have h3 : C_far * (∫ τ : ℝ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) ≤
          C_far * (M_ord q * P (a s) / a s ^ q) :=
        mul_le_mul_of_nonneg_left (hKo_bd q) (by positivity)
      have hP_cancel : P (a s) ^ (-(J + 1)) * P (a s) = (P (a s) ^ J)⁻¹ := by
        calc P (a s) ^ (-(J + 1)) * P (a s)
            = P (a s) ^ (-(J + 1)) * P (a s) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = P (a s) ^ (-(J + 1) + 1) := (Real.rpow_add hPs0 _ _).symm
          _ = P (a s) ^ (-J) := by congr 1; ring
          _ = (P (a s) ^ J)⁻¹ := Real.rpow_neg hPs0.le J
      have h4 : C_far * (M_ord q * P (a s) / a s ^ q) =
          M_ord q * N_m * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) := by
        simp only [C_far]
        calc N_m * B * 𝒜 (a s) * P (a s) ^ (-(J + 1)) * (M_ord q * P (a s) / a s ^ q)
            = M_ord q * N_m * B * 𝒜 (a s) * (P (a s) ^ (-(J + 1)) * P (a s)) / a s ^ q := by ring
          _ = M_ord q * N_m * B * 𝒜 (a s) * (P (a s) ^ J)⁻¹ / a s ^ q := by rw [hP_cancel]
          _ = M_ord q * N_m * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      linarith
    have hfar_absorbed : M_ord q * N_m * B * 𝒜 (a s) / (P (a s) ^ J * a s ^ q) ≤
        M_ord q * N_m * B * 𝒜 (a s) / (P (a s) ^ p * a s ^ (q + 1)) := by
      have hden : P (a s) ^ p * a s ^ (q + 1) ≤ P (a s) ^ J * a s ^ q := by
        rw [pow_succ]
        have := mul_le_mul_of_nonneg_right hPJ_ge (pow_nonneg has0.le q)
        linarith
      exact div_le_div_of_nonneg_left (by have := hMo q; positivity) (by positivity) hden
    have hsplit_int : ∫ t in E,
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖ =
        (∫ t in E_near, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) +
        (∫ t in E_far, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) := by
      conv_lhs => rw [hE_union]
      exact setIntegral_union hE_disj hE_far_m hint_near hint_far
    have hfull_bd : ∫ t in E,
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖ ≤
        (Real.exp C_A * C_vel * a s ^ k * N_m * (1 + a s) ^ d_m *
          ((1 + C_μ) * M_prep (q + 1) + C_b * M_burn (q + 1)) + M_ord q * N_m) *
          B * 𝒜 (a s) / (P (a s) ^ p * a s ^ (q + 1)) := by
      rw [hsplit_int]
      have hrhs : (Real.exp C_A * C_vel * a s ^ k * N_m * (1 + a s) ^ d_m *
            ((1 + C_μ) * M_prep (q + 1) + C_b * M_burn (q + 1)) + M_ord q * N_m) *
            B * 𝒜 (a s) / (P (a s) ^ p * a s ^ (q + 1)) =
          Real.exp C_A * C_vel * a s ^ k * N_m * (1 + a s) ^ d_m *
            ((1 + C_μ) * M_prep (q + 1) + C_b * M_burn (q + 1)) *
            B * 𝒜 (a s) / (P (a s) ^ p * a s ^ (q + 1)) +
          M_ord q * N_m * B * 𝒜 (a s) / (P (a s) ^ p * a s ^ (q + 1)) := by ring
      linarith
    exact ⟨hint_E, hfar_int_bd, hfull_bd⟩
  have hboch : IntegrableOn (fun t : ℝ => K_s (s - t) (h t • diffM t)) E volume := by
    have h0 := (hmain 0 0 le_rfl (by positivity : 0 < c_star)).1
    refine h0.mono' hvec_m (ae_of_all _ fun t => ?_)
    simp
  exact ⟨hboch, hmain⟩

end ModalPairTheorem

end ThermoBlowup.Wave2

