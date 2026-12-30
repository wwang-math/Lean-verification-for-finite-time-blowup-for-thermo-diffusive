/-
Copyright (c) 2026. All rights reserved.

# Complete Frozen-Operator Spectral Decomposition, Reduced Strip Bounds, and Two-Sided Kernel

Completes Track S task S7 (paper lines 8920–9080) unconditionally for the constructed family
for every fixed `ν` with `1 < ν⁻¹ < 1 + ε_*` (matching `InnerCount.innercountv4_theorem` and
`SpecChain.fasttransferv4_theorem_family`):

* **`frozenallv4_five_family`** (Theorem `frozenallv4:five`, paper lines 8927–8947):
  the spectrum of `𝓛` in `Re z ≥ -a/32` consists of exactly five distinct real algebraically
  simple eigenvalues `λ_s < 0 < λ_amp < λ_1 < λ_2 < λ_f`, with
  `λ_s (1 - ν) P_s / a⁴ → -1`, `λ_amp / μ → ν⁻¹`, `λ_1 / a → 1`, `λ_2 / a → 2`,
  `|λ_f / P_s² - Ω₁(ν⁻¹)| ≤ CN · a⁴⁴ / P_s` (`Ω₁ > 0`), and Riesz projection bounds
  `‖Π_s‖ + ‖Π_amp‖ + ‖Π_1‖ + ‖Π_2‖ ≤ N(a)`, `‖Π_f‖ ≤ C`.
* **`frozenallv4_strip_family`** (Proposition `frozenallv4:strip`, paper lines 8987–9049):
  with `Π = Π_s + Π_amp = rieszP R 0 (a/32)` and `Q = I - Π`, the reduced resolvent
  `R_Q(z) = (z - 𝓛|_{Q X²})⁻¹ Q` extends holomorphically to `{|Re z| < a/64}` (an open
  neighborhood of `|Re z| ≤ a/128`), obeys `‖R_Q(σ + iω)‖ ≤ N(a) (a + |ω|)^{-3/4}` for all
  `σ ∈ [-a/128, a/128]`, tends to `0` uniformly across the strip as `|ω| → ∞`, and satisfies
  the derivative bounds `‖∂_ω^j R_Q(σ + iω)‖ ≤ j! N(a)^{j+1} (a + |ω|)^{-3(j+1)/4}` for
  `j = 0, 1, 2`.
* **`frozenallv4_kernel_family`** (Corollary `frozenallv4:kernel`, paper lines 9051–9080):
  with `b = 1/128` and any fixed `0 < c < b`, the inverse Fourier transform
  `K_Q = 𝓕⁻¹[R_Q(i·)]` is represented by a Bochner-integrable operator-valued function satisfying
  `∫ e^{-iωt} K_Q(t) dt = R_Q(iω)`, `|t| e^{ba|t|} ‖K_Q(t)‖ ≤ N(a)` for `t ≠ 0`, and
  `∫ |t|^q e^{ca|t|} ‖K_Q(t)‖ dt ≤ N_q(a) a^{-q}` for every `q : ℕ`.
-/
import ThermoBlowup.SpecChain9
import ThermoBlowup.PocketTwoFamily
import ThermoBlowup.ActualB23
import ThermoBlowup.CPCentralProj
import ThermoBlowup.FLResAnnulus
import ThermoBlowup.LowTheoremP
import ThermoBlowup.LowThreshold
import ThermoBlowup.RieszLaurent
import ThermoBlowup.DyadicInversion

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.SpecChain

/-! ### Section 1: Abstract reduced resolvent, holomorphic continuation, and derivative identities -/

section ReducedResolvent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}

/-- Chain rule for `t ↦ f (g t)` with `g : ℝ → ℂ` and `f : ℂ → F`. -/
private lemma hasDerivAt_comp_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → F} {f' : F} {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' (g t)) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun u : ℝ => f (g u)) (g' • f') t := by
  have h1 : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℂ f') (g t) :=
    hasDerivAt_iff_hasFDerivAt.mp hf
  have h2 : HasFDerivAt g (ContinuousLinearMap.toSpanSingleton ℝ g') t :=
    hasDerivAt_iff_hasFDerivAt.mp hg
  have hcomp := (h1.restrictScalars ℝ).comp t h2
  rw [hasDerivAt_iff_hasFDerivAt]
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ (g' • f') =
      (ContinuousLinearMap.toSpanSingleton ℂ f').restrictScalars ℝ ∘L
        ContinuousLinearMap.toSpanSingleton ℝ g' := by
    ext
    simp
  rw [hclm]
  exact hcomp

/-- The first derivative of a holomorphic resolvent family is `R'(z) = -R(z)²`. -/
lemma isResolventOn_hasDerivAt (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt R (-(R z * R z)) z := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcont : ContinuousAt R z := hRd.continuousOn.continuousAt (hU.mem_nhds hz)
  have hlim : Tendsto (fun t : ℂ => -(R (z + t) * R z)) (𝓝[≠] 0) (𝓝 (-(R z * R z))) := by
    have h1 : Tendsto (fun t : ℂ => R (z + t)) (𝓝[≠] 0) (𝓝 (R z)) := by
      have hz0 : Tendsto (fun t : ℂ => z + t) (𝓝[≠] 0) (𝓝 z) := by
        have hadd : ContinuousAt (fun t : ℂ => z + t) 0 := continuousAt_const.add continuousAt_id
        have ht0 : Tendsto (fun t : ℂ => z + t) (𝓝 (0 : ℂ)) (𝓝 z) := by
          simpa only [add_zero] using hadd.tendsto
        exact ht0.mono_left nhdsWithin_le_nhds
      exact hcont.tendsto.comp hz0
    exact (h1.mul tendsto_const_nhds).neg
  refine hlim.congr' ?_
  have hmem : ∀ᶠ t : ℂ in 𝓝[≠] 0, z + t ∈ U ∧ t ≠ 0 := by
    have hadd : ContinuousAt (fun t : ℂ => z + t) 0 := continuousAt_const.add continuousAt_id
    have hzU' : ∀ᶠ y : ℂ in 𝓝 (z + 0), y ∈ U := by rw [add_zero]; exact hU.mem_nhds hz
    have h1 : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), z + t ∈ U := hadd.eventually hzU'
    exact (h1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  filter_upwards [hmem] with t ⟨hzt, ht⟩
  have hid := H.identity hzt hz
  have hsub : z - (z + t) = -t := by ring
  rw [hsub] at hid
  rw [hid, smul_smul, mul_neg, inv_mul_cancel₀ ht, neg_one_smul]

/-- The reduced resolvent `R_Q(z)` across the central circle `C(0, r₀)`, defined by the Cauchy
integral inside `ball 0 r₀` and by `R(z)(I - Π_0)` outside. -/
noncomputable def reducedRes (R : ℂ → E →L[ℂ] E) (r₀ : ℝ) (z : ℂ) : E →L[ℂ] E :=
  if ‖z‖ < r₀ then cauchyRes R 0 r₀ z else R z * (1 - rieszP R 0 r₀)

/-- At every `z ∈ U`, `reducedRes R r₀ z = R z * (1 - rieszP R 0 r₀)`. -/
lemma reducedRes_eq_mul_Q (H : IsResolventOn T U R) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hS : sphere (0 : ℂ) r₀ ⊆ U) (hRc : ContinuousOn R (sphere (0 : ℂ) r₀))
    {z : ℂ} (hz : z ∈ U) :
    reducedRes R r₀ z = R z * (1 - rieszP R 0 r₀) := by
  unfold reducedRes
  split_ifs with h
  · have hd : dist z 0 < r₀ := by simpa [dist_eq_norm] using h
    rw [← resolvent_sub_rieszP H hr₀ hS hRc hd hz, mul_sub, mul_one]
  · rfl

omit [CompleteSpace E] in
/-- Cauchy norm bound on the inner half-disc `‖z‖ ≤ r₀ / 2`: `‖reducedRes R r₀ z‖ ≤ 2 * M`. -/
lemma reducedRes_norm_le_inner {r₀ M : ℝ} (hr₀ : 0 < r₀) (_hM : 0 ≤ M)
    (hR : ∀ w ∈ sphere (0 : ℂ) r₀, ‖R w‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ r₀ / 2) :
    ‖reducedRes R r₀ z‖ ≤ 2 * M := by
  have hlt : ‖z‖ < r₀ := by linarith
  simp only [reducedRes, hlt, ↓reduceIte, cauchyRes]
  have hbd : ∀ w ∈ sphere (0 : ℂ) r₀, ‖(w - z)⁻¹ • R w‖ ≤ (2 / r₀) * M := fun w hw => by
    have hwn : ‖w‖ = r₀ := by simpa using hw
    have hwz : r₀ / 2 ≤ ‖w - z‖ := by
      have htri := norm_sub_norm_le w z
      rw [hwn] at htri; linarith
    have hwz0 : 0 < ‖w - z‖ := by linarith
    rw [norm_smul, norm_inv]
    have hinv : ‖w - z‖⁻¹ ≤ 2 / r₀ := by
      rw [inv_eq_one_div, div_le_div_iff₀ hwz0 hr₀]; linarith
    exact mul_le_mul hinv (hR w hw) (norm_nonneg _) (by positivity)
  have hrb := riesz_projection_bound (f := fun w => (w - z)⁻¹ • R w) (c := 0) hr₀.le hbd
  calc ‖(2 * (Real.pi : ℂ) * I)⁻¹ • ∮ w in C(0, r₀), (w - z)⁻¹ • R w‖
      ≤ r₀ * ((2 / r₀) * M) := hrb
    _ = 2 * M := by field_simp [hr₀.ne']

/-- The open vertical strip `{z : ℂ | |z.re| < s}` is open. -/
lemma isOpen_vstrip (s : ℝ) : IsOpen {z : ℂ | |z.re| < s} :=
  isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const

/-- The open vertical strip `{z : ℂ | |z.re| < s}` is convex, hence preconnected. -/
lemma isPreconnected_vstrip (s : ℝ) : IsPreconnected {z : ℂ | |z.re| < s} := by
  have hconv : Convex ℝ {z : ℂ | |z.re| < s} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    calc |a * x.re + b * y.re| ≤ |a * x.re| + |b * y.re| := abs_add_le _ _
      _ = a * |x.re| + b * |y.re| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * s + b * s := by
          rcases ha.eq_or_lt with rfl | ha'
          · have hb1 : b = 1 := by linarith
            subst hb1; linarith
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
              (mul_le_mul_of_nonneg_left hy.le hb)
      _ = (a + b) * s := by ring
      _ = s := by rw [hab, one_mul]
  exact hconv.isPreconnected

/-- **Holomorphic continuation and derivative identities for `reducedRes` on a vertical strip**. -/
theorem reducedRes_holomorphic_and_derivs (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z))
    {r_in r₀ s : ℝ} (hr_in : 0 < r_in) (hrr : r_in < r₀) (hs : 0 < s)
    (hS : sphere (0 : ℂ) r₀ ⊆ U)
    (hU_out : ∀ z : ℂ, |z.re| < s → r_in < ‖z‖ → z ∈ U) :
    let U_strip : Set ℂ := {z : ℂ | |z.re| < s}
    let R_Q := reducedRes R r₀
    DifferentiableOn ℂ R_Q U_strip ∧
    (∀ z ∈ U_strip, deriv R_Q z = -(R_Q z * R_Q z)) ∧
    (∀ z ∈ U_strip, deriv (deriv R_Q) z = (2 : ℂ) • (R_Q z * R_Q z * R_Q z)) ∧
    (∀ σ : ℝ, |σ| < s → ∀ ω : ℝ,
      ‖deriv (fun t : ℝ => R_Q ((σ : ℂ) + (t : ℂ) * I)) ω‖ =
        ‖deriv R_Q ((σ : ℂ) + (ω : ℂ) * I)‖ ∧
      ‖deriv (deriv (fun t : ℝ => R_Q ((σ : ℂ) + (t : ℂ) * I))) ω‖ =
        ‖deriv (deriv R_Q) ((σ : ℂ) + (ω : ℂ) * I)‖ ∧
      ‖deriv R_Q ((σ : ℂ) + (ω : ℂ) * I)‖ ≤ ‖R_Q ((σ : ℂ) + (ω : ℂ) * I)‖ ^ 2 ∧
      ‖deriv (deriv R_Q) ((σ : ℂ) + (ω : ℂ) * I)‖ ≤ 2 * ‖R_Q ((σ : ℂ) + (ω : ℂ) * I)‖ ^ 3) := by
  intro U_strip R_Q
  have hr₀ : 0 < r₀ := lt_trans hr_in hrr
  have hRc : ContinuousOn R (sphere (0 : ℂ) r₀) := hRd.continuousOn.mono hS
  obtain ⟨hP_idem, -, hP_comm, -, -, -, -⟩ := riesz_package H hU hRd hcpt hr₀ hS
  set P₀ := rieszP R 0 r₀
  set Q₀ := (1 : E →L[ℂ] E) - P₀
  have hQ_idem : Q₀ * Q₀ = Q₀ := by
    simp only [Q₀, sub_mul, mul_sub, one_mul, mul_one, hP_idem]; abel
  have hQ_comm : ∀ z ∈ U, R z * Q₀ = Q₀ * R z := fun z hz => by
    simp only [Q₀, mul_sub, sub_mul, mul_one, one_mul, hP_comm z hz]
  set U_out : Set ℂ := {z : ℂ | |z.re| < s ∧ r_in < ‖z‖}
  have hU_strip_open : IsOpen U_strip := isOpen_vstrip s
  have hU_out_open : IsOpen U_out :=
    hU_strip_open.inter (isOpen_lt continuous_const continuous_norm)
  have hRQ_out : ∀ z ∈ U_out, R_Q z = R z * Q₀ := fun z hz =>
    reducedRes_eq_mul_Q H hr₀ hS hRc (hU_out z hz.1 hz.2)
  have hRQ_diff : DifferentiableOn ℂ R_Q U_strip := by
    intro z hz
    by_cases hlt : ‖z‖ < r₀
    · have hev : R_Q =ᶠ[𝓝 z] cauchyRes R 0 r₀ := by
        filter_upwards [(isOpen_ball (x := (0 : ℂ)) (ε := r₀)).mem_nhds
          (by simpa [mem_ball, dist_eq_norm] using hlt)] with w hw
        have hwn : ‖w‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using hw
        simp only [R_Q, reducedRes, hwn, ↓reduceIte]
      have hns : z ∉ sphere (0 : ℂ) r₀ := by
        simp only [mem_sphere, dist_zero_right]; linarith
      exact ((differentiableAt_cauchyRes hr₀.le hRc hns).congr_of_eventuallyEq hev).differentiableWithinAt
    · push Not at hlt
      have hz_out : z ∈ U_out := ⟨hz, lt_of_lt_of_le hrr hlt⟩
      have hev : R_Q =ᶠ[𝓝 z] fun w => R w * Q₀ := by
        filter_upwards [hU_out_open.mem_nhds hz_out] with w hw
        exact hRQ_out w hw
      have hdR : DifferentiableAt ℂ (fun w => R w * Q₀) z :=
        (hRd.differentiableAt (hU.mem_nhds (hU_out z hz_out.1 hz_out.2))).mul_const Q₀
      exact (hdR.congr_of_eventuallyEq hev).differentiableWithinAt
  have hderiv1_out : ∀ z ∈ U_out, deriv R_Q z = -(R_Q z * R_Q z) := fun z hz => by
    have hev : R_Q =ᶠ[𝓝 z] fun w => R w * Q₀ := by
      filter_upwards [hU_out_open.mem_nhds hz] with w hw
      exact hRQ_out w hw
    have hzU : z ∈ U := hU_out z hz.1 hz.2
    have hd1 : HasDerivAt (fun w => R w * Q₀) (-(R z * R z) * Q₀) z :=
      (isResolventOn_hasDerivAt H hU hRd hzU).mul_const Q₀
    have heq : -(R z * R z) * Q₀ = -(R_Q z * R_Q z) := by
      rw [hRQ_out z hz, neg_mul]
      congr 1
      calc R z * R z * Q₀ = R z * R z * (Q₀ * Q₀) := by rw [hQ_idem]
        _ = R z * (R z * Q₀) * Q₀ := by simp only [mul_assoc]
        _ = R z * (Q₀ * R z) * Q₀ := by rw [hQ_comm z hzU]
        _ = (R z * Q₀) * (R z * Q₀) := by simp only [mul_assoc]
    rw [hev.deriv_eq, hd1.deriv, heq]
  set z_pt : ℂ := (r₀ : ℂ) * I
  have hz_pt_out : z_pt ∈ U_out := by
    refine ⟨?_, ?_⟩
    · simp [z_pt, hs]
    · simp only [z_pt, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀,
        Complex.norm_I, mul_one]; exact hrr
  have hz_pt_strip : z_pt ∈ U_strip := hz_pt_out.1
  have hderiv1_strip : ∀ z ∈ U_strip, deriv R_Q z = -(R_Q z * R_Q z) := by
    have han1 : AnalyticOnNhd ℂ (deriv R_Q) U_strip :=
      (hRQ_diff.deriv hU_strip_open).analyticOnNhd hU_strip_open
    have han2 : AnalyticOnNhd ℂ (fun z => -(R_Q z * R_Q z)) U_strip :=
      ((hRQ_diff.mul hRQ_diff).neg).analyticOnNhd hU_strip_open
    have hev : deriv R_Q =ᶠ[𝓝 z_pt] fun z => -(R_Q z * R_Q z) := by
      filter_upwards [hU_out_open.mem_nhds hz_pt_out] with w hw
      exact hderiv1_out w hw
    exact han1.eqOn_of_preconnected_of_eventuallyEq han2 (isPreconnected_vstrip s) hz_pt_strip hev
  have hderiv2_strip : ∀ z ∈ U_strip,
      deriv (deriv R_Q) z = (2 : ℂ) • (R_Q z * R_Q z * R_Q z) := fun z hz => by
    have hev : deriv R_Q =ᶠ[𝓝 z] fun w => -(R_Q w * R_Q w) := by
      filter_upwards [hU_strip_open.mem_nhds hz] with w hw
      exact hderiv1_strip w hw
    have hdR : HasDerivAt R_Q (-(R_Q z * R_Q z)) z := by
      have hda := (hRQ_diff.differentiableAt (hU_strip_open.mem_nhds hz)).hasDerivAt
      rwa [hderiv1_strip z hz] at hda
    have hd2 : HasDerivAt (fun w => -(R_Q w * R_Q w))
        (-((-(R_Q z * R_Q z)) * R_Q z + R_Q z * (-(R_Q z * R_Q z)))) z :=
      (hdR.mul hdR).neg
    rw [hev.deriv_eq, hd2.deriv]
    simp only [neg_mul, mul_neg, neg_add, neg_neg, mul_assoc, two_smul]
  refine ⟨hRQ_diff, hderiv1_strip, hderiv2_strip, fun σ hσ ω => ?_⟩
  have hmem : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * I) ∈ U_strip := fun t => by
    simp only [U_strip, Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
    exact hσ
  have hline_deriv : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ => (σ : ℂ) + (u : ℂ) * I) I t := fun t => by
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun u : ℝ => (u : ℂ) * I) (1 * I) t := h1.mul_const I
    simpa only [one_mul] using h2.const_add (σ : ℂ)
  have hd_t1 : ∀ t : ℝ, HasDerivAt (fun u : ℝ => R_Q ((σ : ℂ) + (u : ℂ) * I))
      (I • deriv R_Q ((σ : ℂ) + (t : ℂ) * I)) t := fun t =>
    hasDerivAt_comp_real (g := fun u : ℝ => (σ : ℂ) + (u : ℂ) * I)
      (hRQ_diff.differentiableAt (hU_strip_open.mem_nhds (hmem t))).hasDerivAt
      (hline_deriv t)
  have hfun_eq : deriv (fun u : ℝ => R_Q ((σ : ℂ) + (u : ℂ) * I)) =
      fun t : ℝ => I • deriv R_Q ((σ : ℂ) + (t : ℂ) * I) :=
    funext fun t => (hd_t1 t).deriv
  have hd_t2 : HasDerivAt (fun t : ℝ => I • deriv R_Q ((σ : ℂ) + (t : ℂ) * I))
      (I • (I • deriv (deriv R_Q) ((σ : ℂ) + (ω : ℂ) * I))) ω :=
    (hasDerivAt_comp_real (g := fun u : ℝ => (σ : ℂ) + (u : ℂ) * I)
      ((hRQ_diff.deriv hU_strip_open).differentiableAt (hU_strip_open.mem_nhds (hmem ω))).hasDerivAt
      (hline_deriv ω)).const_smul I
  have hn1 : ‖deriv (fun u : ℝ => R_Q ((σ : ℂ) + (u : ℂ) * I)) ω‖ =
      ‖deriv R_Q ((σ : ℂ) + (ω : ℂ) * I)‖ := by
    rw [(hd_t1 ω).deriv, norm_smul, Complex.norm_I, one_mul]
  have hn2 : ‖deriv (deriv (fun u : ℝ => R_Q ((σ : ℂ) + (u : ℂ) * I))) ω‖ =
      ‖deriv (deriv R_Q) ((σ : ℂ) + (ω : ℂ) * I)‖ := by
    rw [hfun_eq, hd_t2.deriv, norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
  have hb1 : ‖deriv R_Q ((σ : ℂ) + (ω : ℂ) * I)‖ ≤ ‖R_Q ((σ : ℂ) + (ω : ℂ) * I)‖ ^ 2 := by
    rw [hderiv1_strip _ (hmem ω), norm_neg, sq]
    exact norm_mul_le _ _
  have hb2 : ‖deriv (deriv R_Q) ((σ : ℂ) + (ω : ℂ) * I)‖ ≤ 2 * ‖R_Q ((σ : ℂ) + (ω : ℂ) * I)‖ ^ 3 := by
    rw [hderiv2_strip _ (hmem ω), norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h3 : ‖R_Q ((σ : ℂ) + (ω : ℂ) * I) * R_Q ((σ : ℂ) + (ω : ℂ) * I) *
        R_Q ((σ : ℂ) + (ω : ℂ) * I)‖ ≤ ‖R_Q ((σ : ℂ) + (ω : ℂ) * I)‖ ^ 3 := by
      calc _ ≤ ‖R_Q ((σ : ℂ) + (ω : ℂ) * I) * R_Q ((σ : ℂ) + (ω : ℂ) * I)‖ *
              ‖R_Q ((σ : ℂ) + (ω : ℂ) * I)‖ := norm_mul_le _ _
        _ ≤ (‖R_Q ((σ : ℂ) + (ω : ℂ) * I)‖ * ‖R_Q ((σ : ℂ) + (ω : ℂ) * I)‖) *
              ‖R_Q ((σ : ℂ) + (ω : ℂ) * I)‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ = _ := by ring
    nlinarith only [h3]
  exact ⟨hn1, hn2, hb1, hb2⟩

end ReducedResolvent

/-! ### Section 2: Unified master spectral & strip package for the constructed family -/

section MasterPackage

/-- A real-valued polynomial bound `(a + 1)^D` absorbs `a^r` for any `r ≥ 0` and `a ≥ 1`. -/
private lemma rpow_le_add_one_pow_ceil {a r : ℝ} (ha : 1 ≤ a) :
    a ^ r ≤ (a + 1) ^ (Nat.ceil r) := by
  have ha0 : 0 < a := by linarith
  calc a ^ r ≤ a ^ ((Nat.ceil r : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le ha (Nat.le_ceil r)
    _ = a ^ (Nat.ceil r) := Real.rpow_natCast a _
    _ ≤ (a + 1) ^ (Nat.ceil r) := pow_le_pow_left₀ ha0.le (by linarith) _

/-- Elementary bound `x ^ (3/4) ≤ x` for `x ≥ 1`. -/
private lemma rpow_three_fourths_le_self {x : ℝ} (hx : 1 ≤ x) :
    x ^ (3 / 4 : ℝ) ≤ x := by
  calc x ^ (3 / 4 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    _ = x := Real.rpow_one x

/-- Helper predicate: `P` is a rank-one idempotent continuous linear projection. -/
private def isRankOneProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : E →L[ℂ] E) : Prop :=
  P * P = P ∧ Module.finrank ℂ (LinearMap.range (P : E →ₗ[ℂ] E)) = 1

/-- Internal proposition bundle at fixed `β`, parameterized by `a, ha, hν0, P, L, R` so `L` and
`Lp ℂ 2 (ouMeasure a)` are elaborated only once. -/
private structure FrozenAllSpec (K K' : ℝ → ℝ → ℝ) (ν : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hν0 : 0 < ν) (Ω₁ ρ_f C_f CN_f K_thr K_proj K_strip : ℝ) (D_proj D_strip : ℕ) (β : ℝ)
    (a : ℝ) (ha : 0 < a) (P : CoupledProfile)
    (L : ((ouDomain ha).prod (ouDomain ha)) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (Ps lamS lamA lam1 lam2 lamF : ℝ) : Prop where
  hPs : 0 < Ps
  ha1 : 1 ≤ a
  hPE : P.E = profE K K' β ν (mZero K K' β ν)
  hPμ : P.μ = mMu K ν a (mZero K K' β ν).2.2.1
  hPμ_pos : 0 < P.μ
  hPμ_le1 : P.μ ≤ 1
  hPF : ∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
    asmF K K' β ν (mZero K K' β ν) (max x 0)
  HR : IsResolventOn L (nonEig L) R
  hRd : DifferentiableOn ℂ R (nonEig L)
  hRo : IsOpen (nonEig L)
  hRcpt : ∀ z, IsCompactOperator (R z)
  hmax : ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
      asmW K K' β ν (mZero K K' β ν) ξm) ∧
    Ps = asmP K K' β ν (mZero K K' β ν) ξm
  hS_neg : lamS < 0
  hA_pos : 0 < lamA
  hA1 : lamA < lam1
  h12 : lam1 < lam2
  h2F : lam2 < lamF
  hS64 : |lamS| < a / 64
  hA64 : |lamA| < a / 64
  hexh : ∀ z : ℂ, -(a / 32) ≤ z.re →
    (z ∉ nonEig L ↔ z = (lamS : ℂ) ∨ z = (lamA : ℂ) ∨ z = (lam1 : ℂ) ∨ z = (lam2 : ℂ) ∨ z = (lamF : ℂ))
  hSpS : sphere (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) ⊆ nonEig L
  hdS : dist (lamS : ℂ) (pocketZ0 a ν) < 1 / 4 * ‖pocketZ0 a ν‖
  hPrS : isRankOneProj (rieszP R (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖))
  hSpA : sphere (0 : ℂ) (2 * a * pocketN0 / kumG (a / 2)) ⊆ nonEig L
  hdA : |lamA| < 2 * a * pocketN0 / kumG (a / 2)
  hPrA : isRankOneProj (rieszP R 0 (2 * a * pocketN0 / kumG (a / 2)))
  hSp1 : sphere (a : ℂ) (a / 8) ⊆ nonEig L
  hd1 : dist (lam1 : ℂ) (a : ℂ) < a / 8
  hPr1 : isRankOneProj (rieszP R (a : ℂ) (a / 8))
  hSp2 : sphere (2 * (a : ℂ)) (a / 8) ⊆ nonEig L
  hd2 : dist (lam2 : ℂ) (2 * (a : ℂ)) < a / 8
  hPr2 : isRankOneProj (rieszP R (2 * (a : ℂ)) (a / 8))
  hSpF : sphere (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ_f * Ps ^ 2) ⊆ nonEig L
  hdF : |lamF / Ps ^ 2 - Ω₁| < ρ_f
  hPrF : isRankOneProj (rieszP R (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ_f * Ps ^ 2))
  hsum : ‖rieszP R (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖)‖ +
    ‖rieszP R 0 (2 * a * pocketN0 / kumG (a / 2))‖ +
    ‖rieszP R (a : ℂ) (a / 8)‖ + ‖rieszP R (2 * (a : ℂ)) (a / 8)‖ ≤ K_proj * (a + 1) ^ D_proj
  hPf_bd : ‖rieszP R (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ_f * Ps ^ 2)‖ ≤ C_f
  hr1 : |lam1 / a - 1| ≤ 2 * K_thr * (1 / a + P.μ)
  hr2 : |lam2 / a - 2| ≤ 2 * K_thr * (1 / a + P.μ)
  hrF : |lamF / Ps ^ 2 - Ω₁| ≤ CN_f * a ^ 44 / Ps
  hSph_cen : sphere (0 : ℂ) (a / 32) ⊆ nonEig L
  hPcen_split : rieszP R 0 (a / 32) =
    rieszP R (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) +
    rieszP R 0 (2 * a * pocketN0 / kumG (a / 2))
  hPcen_idem : rieszP R 0 (a / 32) * rieszP R 0 (a / 32) = rieszP R 0 (a / 32)
  hU_out : ∀ z : ℂ, |z.re| < a / 64 → a / 64 < ‖z‖ → z ∈ nonEig L
  hstrip : ∀ σ : ℝ, σ ∈ Icc (-(a / 128)) (a / 128) → ∀ ω : ℝ,
    ‖reducedRes R (a / 32) ((σ : ℂ) + (ω : ℂ) * I)‖ ≤
      K_strip * (a + 1) ^ D_strip * (a + |ω|) ^ (-(3 / 4 : ℝ))

/-- Lightweight numeric bundle of the scale `Ps` and five eigenvalues (pure `ℝ` fields). -/
private structure FrozenAllNums where
  Ps : ℝ
  lamS : ℝ
  lamA : ℝ
  lam1 : ℝ
  lam2 : ℝ
  lamF : ℝ

set_option maxHeartbeats 4000000 in
/-- Unified master family package combining all 5 spectral regions and the reduced strip bound. -/
private theorem frozenall_master_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ Ω₁ ρ_f C_f CN_f K_thr K_proj K_strip : ℝ, ∃ D_proj D_strip : ℕ, ∃ β₀ : ℝ,
          0 < Ω₁ ∧ 0 < ρ_f ∧ ρ_f < Ω₁ / 4 ∧ 0 < C_f ∧ 0 < CN_f ∧ 0 < K_thr ∧
          1 ≤ K_proj ∧ 1 ≤ K_strip ∧
          (∀ Ω : ℂ, 0 ≤ Ω.re → (InnerCount.IsInnerEigenvalue ν⁻¹ Ω ↔ Ω = (Ω₁ : ℂ))) ∧
          Tendsto (fun β => 2 * K_thr * (1 / (mZero K K' β ν).2.2.2.1 +
            mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)) atTop (𝓝 0) ∧
          ∀ β ≥ β₀,
            ∃ (n : FrozenAllNums) (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
              (R : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
                (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))),
              FrozenAllSpec K K' ν hν1 hν2 (lt_of_lt_of_le (by norm_num) hν1)
                Ω₁ ρ_f C_f CN_f K_thr K_proj K_strip D_proj D_strip β
                (mZero K K' β ν).2.2.2.1 ha P
                (coupledLin ha hν1 hν2.le P.Vm P.Bm
                  (P.Cm (lt_of_lt_of_le (by norm_num) hν1))
                  (P.Rm (lt_of_lt_of_le (by norm_num) hν1)))
                R n.Ps n.lamS n.lamA n.lam1 n.lam2 n.lamF := by
  obtain ⟨ε_star, hε_star, hfast_all⟩ := fasttransferv4_theorem_family hF
  refine ⟨ε_star, hε_star, fun {ν} hL1 hL2 => ?_⟩
  have hcs0 : (0 : ℝ) < 1 / 32 := by norm_num
  have hcs1 : (1 / 32 : ℝ) ≤ 1 / 4 := by norm_num
  obtain ⟨hν1, hν2, Ω₁, ρ_f, C_f, CN_f, _, β_fast, hΩ₁, hρ_f, hρ_f_lt, hCf, hCNf, _,
    huniq_RHP, hfast⟩ := hfast_all hL1 hL2 hcs0 hcs1 (le_refl (2 : ℝ))
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hN₀_ge : pocketN0 ≤ pocketN0 := le_rfl
  have hN₀_nonneg : 0 ≤ pocketN0 := le_trans (by norm_num) four_le_pocketN0
  obtain ⟨M_inter, C_inter, β_inter, hM_inter, hC_inter, hinter⟩ :=
    interresv4_theorem_family hF hν1 hν2 hcs0 hcs1
  set ρ_low : ℝ := 1 / 64
  set B_low : ℝ := max (M_inter + 2) 3
  have hρ_low0 : 0 < ρ_low := by norm_num
  have hρ_low1 : ρ_low ≤ 1 := by norm_num
  have hB_low : 3 / 2 ≤ B_low := le_trans (by norm_num) (le_max_right _ _)
  obtain ⟨β_lt, _, _, _, _, _, hlt⟩ :=
    lowv4_theorem_family hF hν1 hν2 hρ_low0 hρ_low1 hB_low
  set μ₀ : ℝ := (1 - ν) / 400
  have hμ₀ : 0 < μ₀ := by simp only [μ₀]; linarith
  obtain ⟨hΩo, hΩK, hΩ0, hΩs, hΩ1, hΩ2⟩ := lowAnnulus_facts hρ_low0 hρ_low1 hB_low
  obtain ⟨β_thr, K_thr, hK_thr, hthr⟩ :=
    lowv4_threshold_family hF hν1 hν2 hμ₀ le_rfl hΩo hΩK hΩ0 hΩs hΩ1 hΩ2
  obtain ⟨KR, DR, hKR, hDR, β_fl, hfl⟩ :=
    fixedlowv4_resolvent_family_full hF hν1 hν2 hρ_low0 hρ_low1 hB_low
      (ε := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨β_fuel, hfuel⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨β_pock, hpock⟩ :=
    pocketv4_two_family hF hν1 hν2 hN₀_ge (ρ := 1 / 32) (by norm_num) le_rfl (ε := 1 / 2) (by norm_num)
  obtain ⟨β_amp, hamp⟩ :=
    amp_positive_family hF hν1 hν2 hN₀_ge (ε := 1 / 2) (by norm_num)
  obtain ⟨Kc_cp, hKc_cp, β_cp, hcp⟩ :=
    centralprojv4_family hF hν1 hν2 hN₀_ge (r := 1 / 4) (by norm_num) le_rfl
  obtain ⟨A_geo, _, hgeo⟩ := pocket_cluster_geometry hν1 hν2 hN₀_nonneg (ρ := 1 / 64) (by norm_num)
  obtain ⟨KN_sc, _, hsc⟩ := family_scale_data hF 2 (by norm_num)
  obtain ⟨_, _, β_sc, hdat⟩ := hsc KN_sc le_rfl
  obtain ⟨β_mu, hmu⟩ := family_a_mu_large hF
    (max (max A_geo (max M_inter 1000)) (max (32 * K_thr + 1) (1 / M_inter + 24 / (Ω₁ - ρ_f) + 1)))
    (μ₀ := min (1 / (32 * K_thr + 1)) (1 / 2)) (by positivity)
  obtain ⟨L₁, hL₁⟩ := eventually_pow_le_exp_half 48 (by norm_num : (0 : ℝ) < 1)
  set B_exp : ℝ := max (3 ^ 48 + 1) (max (16 / Ω₁ + 1) (1000 : ℝ))
  set L₀ : ℝ := max (max L₁ 100) (2 * Real.log (B_exp + 1) + 10)
  set D_proj : ℕ := max 18 (Nat.ceil DR + 1)
  set K_proj : ℝ := 2 * Kc_cp + 2 * KR + 1
  have hK_proj : 1 ≤ K_proj := by simp only [K_proj]; linarith
  set D_Q : ℕ := Nat.ceil DR + 1
  set K_Q : ℝ := 1 + KR
  have hK_Q_pos : 0 < K_Q := by simp only [K_Q]; linarith
  set M_inv : ℝ := 1 + 1 / M_inter
  have hMinv_ge1 : 1 ≤ M_inv := by simp only [M_inv]; linarith [div_pos one_pos hM_inter]
  set D_strip : ℕ := max (2 * D_Q + 2) (D_Q + 4)
  set K_strip : ℝ := max (max (4 * KR + 1) (2 * (M_inter + 1) * KR * K_Q + 1))
    (max (2 * C_inter * M_inv ^ 3 * K_Q + 1) (2 * C_f * (C_ext + 2) * K_Q + 1))
  have hK_strip : 1 ≤ K_strip := by
    have h1 : 1 ≤ 4 * KR + 1 := by linarith
    exact le_trans h1 ((le_max_left _ _).trans (le_max_left _ _))
  set β₀ : ℝ := max (max (max β_fast β_inter) (max β_lt (max β_thr β_fuel)))
    (max (max (max β_fl β_pock) (max β_amp β_cp)) (max (max β_sc β_mu) (Real.exp L₀)))
  have htend_low : Tendsto (fun β => 2 * K_thr * (1 / (mZero K K' β ν).2.2.2.1 +
      mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨β_e, he⟩ := family_a_mu_large hF (8 * K_thr / ε + 1) (μ₀ := ε / (8 * K_thr)) (by positivity)
    refine ⟨β_e, fun β hβ => ?_⟩
    obtain ⟨ha_e, hμ_pos, hμ_le⟩ := he β hβ ν hνI
    have ha0 : 0 < (mZero K K' β ν).2.2.2.1 := by
      have : 0 < 8 * K_thr / ε + 1 := by positivity
      linarith
    have h1a : 1 / (mZero K K' β ν).2.2.2.1 ≤ ε / (8 * K_thr) := by
      rw [div_le_div_iff₀ ha0 (by positivity)]
      have : 8 * K_thr / ε * ε = 8 * K_thr := by field_simp [hε.ne']
      nlinarith
    have hpos : 0 ≤ 2 * K_thr * (1 / (mZero K K' β ν).2.2.2.1 +
        mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos]
    have hsum : 1 / (mZero K K' β ν).2.2.2.1 +
        mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ≤ ε / (4 * K_thr) := by
      have heq : ε / (8 * K_thr) + ε / (8 * K_thr) = ε / (4 * K_thr) := by ring
      linarith only [h1a, hμ_le, heq]
    calc 2 * K_thr * (1 / (mZero K K' β ν).2.2.2.1 +
            mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
        ≤ 2 * K_thr * (ε / (4 * K_thr)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ε / 2 := by field_simp [hK_thr.ne']; ring
      _ < ε := half_lt_self hε
  refine ⟨hν1, hν2, Ω₁, ρ_f, C_f, CN_f, K_thr, K_proj, K_strip, D_proj, D_strip, β₀,
    hΩ₁, hρ_f, hρ_f_lt, hCf, hCNf, hK_thr, hK_proj, hK_strip, huniq_RHP, htend_low,
    fun β hβ => ?_⟩
  simp only [β₀, ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ_fast, hβ_inter⟩, ⟨hβ_lt, ⟨hβ_thr, hβ_fuel⟩⟩⟩,
    ⟨⟨⟨hβ_fl, hβ_pock⟩, ⟨hβ_amp, hβ_cp⟩⟩, ⟨⟨hβ_sc, hβ_mu⟩, hβ_e⟩⟩⟩ := hβ
  set a := (mZero K K' β ν).2.2.2.1
  -- Extract component packages at `β`
  obtain ⟨ha, Pr, R_fast, Ps, lamF, hPs0, hPE, hPμ, hPμ0, hPF, HR_fast, ⟨ξm, hξm, hmax, hPs_eq⟩,
    hlamF_pos, hlamF_rate, hlamF_disc, hfast_exhaust, hCf_sph, _, hPf_norm, hPf_idem,
    hPf_rank, _, hfast_off⟩ := hfast β hβ_fast
  obtain ⟨_, Pr_int, _, _, R_int, Ps_int, _, hPE_int, hPμ_int, _, hPF_int, _, _, HR_int,
    ⟨ξm_i, hξm_i, hmax_i, hPs_i_eq⟩, hinter_pt⟩ := hinter β hβ_inter
  obtain ⟨_, Pr_lt, Γ_lt, Φ_lt, Ps_lt, hPs_lt0, hPE_lt, hPμ_lt, hPF_lt, HΓ_lt, HΦ_lt,
    _, hlt_red, hlt_small, _, _, _, _, _, _, _⟩ := hlt β hβ_lt
  obtain ⟨_, Pr_thr, Γ_thr, Φ_thr, R_thr, hPE_thr, hPμ_thr, _, hPF_thr, _, _, _, HΓ_thr, HΦ_thr,
    HR_thr, hthr_use⟩ := hthr β hβ_thr
  obtain ⟨_, _, _, _, _, H_fuel, -, -, -⟩ := hfuel β hβ_fuel ν hνI
  obtain ⟨_, Pr_fl, R_fl, hPE_fl, hPμ_fl, hPF_fl, HR_fl, hfl_pt, hfl_cen, hfl_fr⟩ := hfl β hβ_fl
  obtain ⟨_, Pr_pk, R_pk, _, lamS, lamA, hPE_pk, hPμ_pk, hPF_pk, _, _, HR_pk,
    ⟨wS, hwS0, hwSe⟩, hlamS_neg, _, hSph_S, hRank_S, hdist_S, _,
    ⟨wA, hwA0, hwAe⟩, hlamA_rad, _, hSph_A, hRank_A, _,
    _, _, _, hcen_exhaust⟩ := hpock β hβ_pock
  obtain ⟨_, Pr_am, lamA_am, _, _, _, _, D_am, hamp_uniq, _, hlamA_am_pos⟩ := hamp β hβ_amp
  obtain ⟨_, Pr_cp, _, _, R_cp, _, _, hPE_cp, hPμ_cp, hPF_cp, _, _, HR_cp, _, _,
    _, _, hPis_cp, hPia_cp⟩ := hcp β hβ_cp
  obtain ⟨ξm_s, hξm_s, hmax_s, _, _, _, _, hβP_s, _, _, ha3_s, _, _, _, _, _, _⟩ :=
    hdat β hβ_sc ν hνI
  obtain ⟨ha_mu, hμ_pos, hμ_le⟩ := hmu β hβ_mu ν hνI
  -- Canonical resolvent with holomorphy & compactness
  obtain ⟨R, HR, hRd, hRo, hRcpt⟩ :=
    coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  set L := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  -- Scale inequalities
  have ha_geo : A_geo ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha_mu
  have ha1000 : 1000 ≤ a :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) ha_mu)
  have ha1 : 1 ≤ a := by linarith only [ha1000]
  have ha_Kthr : 32 * K_thr + 1 ≤ a :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ha_mu)
  have ha_Minv : 1 / M_inter ≤ a := by
    have h1 : 1 / M_inter + 24 / (Ω₁ - ρ_f) + 1 ≤ a :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ha_mu)
    have h2 : 0 < 24 / (Ω₁ - ρ_f) := by
      have : 0 < Ω₁ - ρ_f := by linarith only [hΩ₁, hρ_f_lt]
      positivity
    linarith only [h1, h2]
  have hMa_ge1 : 1 ≤ M_inter * a := by
    rw [div_le_iff₀ hM_inter] at ha_Minv; linarith only [ha_Minv]
  have hPμ_pos : 0 < Pr.μ := by rw [hPμ]; exact hμ_pos
  have hPμ_le1 : Pr.μ ≤ 1 := hPμ0.2
  have hμ_small : Pr.μ ≤ 1 / (32 * K_thr + 1) := by
    rw [hPμ]; exact le_trans hμ_le (min_le_left _ _)
  have hPs_int_eq : Ps_int = Ps := by
    rw [hPs_i_eq, hPs_eq]; simp only [asmP]
    rw [le_antisymm (hmax_i ξm hξm) (hmax ξm_i hξm_i)]
  have hPs_sc_eq : asmP K K' β ν (mZero K K' β ν) ξm_s = Ps := by
    rw [hPs_eq]; simp only [asmP]
    rw [le_antisymm (hmax_s ξm hξm) (hmax ξm_s hξm_s)]
  have hβP : β ≤ Ps := by rwa [← hPs_sc_eq]
  have ha3 : a ≤ 3 * Real.log Ps := by rwa [← hPs_sc_eq]
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβ_e
  have hlogPs_ge : L₀ ≤ Real.log Ps :=
    ((Real.le_log_iff_exp_le hβ0).mpr hβ_e).trans (Real.log_le_log hβ0 hβP)
  have hlogPs100 : 100 ≤ Real.log Ps :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogPs_ge
  have hBexp_pow : B_exp * Real.log Ps ^ 48 ≤ Ps := by
    have hB0 : 0 ≤ B_exp := by simp only [B_exp]; positivity
    have h1 : B_exp ≤ Real.exp (Real.log Ps / 2) := by
      have h2 : 2 * Real.log (B_exp + 1) + 10 ≤ Real.log Ps := le_trans (le_max_right _ _) hlogPs_ge
      calc B_exp ≤ B_exp + 1 := by linarith
        _ = Real.exp (Real.log (B_exp + 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (Real.log Ps / 2) := Real.exp_le_exp.mpr (by linarith only [h2])
    have h2 : Real.log Ps ^ 48 ≤ Real.exp (Real.log Ps / 2) := by
      simpa [one_mul] using hL₁ (Real.log Ps)
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogPs_ge)
    calc B_exp * Real.log Ps ^ 48
        ≤ Real.exp (Real.log Ps / 2) * Real.exp (Real.log Ps / 2) :=
          mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (Real.log Ps) := by rw [← Real.exp_add]; congr 1; ring
      _ = Ps := Real.exp_log hPs0
  have ha48_le_Ps : a ^ 48 ≤ Ps := by
    have h1 : a ^ 48 ≤ 3 ^ 48 * Real.log Ps ^ 48 := by
      calc a ^ 48 ≤ (3 * Real.log Ps) ^ 48 := pow_le_pow_left₀ ha.le ha3 48
        _ = 3 ^ 48 * Real.log Ps ^ 48 := by ring
    have h2 : 3 ^ 48 ≤ B_exp := le_trans (by norm_num) (le_max_left _ _)
    exact (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))).trans hBexp_pow
  have hPs1 : 1 ≤ Ps := le_trans (one_le_pow₀ ha1) ha48_le_Ps
  have h2a2_le_Ps2 : 2 * a ^ 2 ≤ Ps ^ 2 / a ^ 12 := by
    have ha14 : a ^ 14 ≤ a ^ 48 := pow_le_pow_right₀ ha1 (by norm_num)
    have hPs2 : 2 * Ps ≤ Ps ^ 2 := by
      have ha48_2 : (2 : ℝ) ≤ a ^ 48 := by
        have h2a : (2 : ℝ) ≤ a := by linarith only [ha1000]
        calc (2 : ℝ) ≤ 2 ^ 48 := by norm_num
          _ ≤ a ^ 48 := pow_le_pow_left₀ (by norm_num) h2a 48
      have h2Ps : 2 ≤ Ps := le_trans ha48_2 ha48_le_Ps
      nlinarith only [h2Ps]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < a ^ 12)]
    linarith only [ha14, ha48_le_Ps, hPs2, show 2 * a ^ 2 * a ^ 12 = 2 * a ^ 14 by ring]
  have h16_Ω₁_Ps : 16 * a / Ω₁ ≤ Ps := by
    have h1 : 16 / Ω₁ ≤ B_exp :=
      le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
    have h2 : a ≤ Real.log Ps ^ 48 := by
      have hl1 : 1 ≤ Real.log Ps := by linarith only [hlogPs100]
      have h2p : Real.log Ps ^ 2 ≤ Real.log Ps ^ 48 := pow_le_pow_right₀ hl1 (by norm_num)
      nlinarith only [ha3, hlogPs100, h2p]
    calc 16 * a / Ω₁ = (16 / Ω₁) * a := by ring
      _ ≤ B_exp * Real.log Ps ^ 48 := mul_le_mul h1 h2 ha.le (by positivity)
      _ ≤ Ps := hBexp_pow
  have h16_Ω₁_Ps2 : 16 * a / Ω₁ ≤ Ps ^ 2 := by nlinarith only [h16_Ω₁_Ps, hPs1]
  -- Match all resolvents to canonical `R` on `nonEig L`
  have hR_fast_eq : ∀ z ∈ nonEig L, R_fast z = R z := fun z hz =>
    isResolventOn_eq_at HR_fast HR hz
  obtain ⟨hne_int, hR_int_eq⟩ := coupled_resolvent_eq_of_profile ha hν1 hν2.le
    (hPE.trans hPE_int.symm) (hPμ.trans hPμ_int.symm)
    (fun x => (hPF x).trans (hPF_int x).symm) HR HR_int
  obtain ⟨hne_thr, hR_thr_eq⟩ := coupled_resolvent_eq_of_profile ha hν1 hν2.le
    (hPE.trans hPE_thr.symm) (hPμ.trans hPμ_thr.symm)
    (fun x => (hPF x).trans (hPF_thr x).symm) HR HR_thr
  obtain ⟨hne_fl, hR_fl_eq⟩ := coupled_resolvent_eq_of_profile ha hν1 hν2.le
    (hPE.trans hPE_fl.symm) (hPμ.trans hPμ_fl.symm)
    (fun x => (hPF x).trans (hPF_fl x).symm) HR HR_fl
  obtain ⟨hne_pk, hR_pk_eq⟩ := coupled_resolvent_eq_of_profile ha hν1 hν2.le
    (hPE.trans hPE_pk.symm) (hPμ.trans hPμ_pk.symm)
    (fun x => (hPF x).trans (hPF_pk x).symm) HR HR_pk
  obtain ⟨hne_cp, hR_cp_eq⟩ := coupled_resolvent_eq_of_profile ha hν1 hν2.le
    (hPE.trans hPE_cp.symm) (hPμ.trans hPμ_cp.symm)
    (fun x => (hPF x).trans (hPF_cp x).symm) HR HR_cp
  have hriesz_congr : ∀ {R₁ R₂ : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))} {c : ℂ} {r : ℝ}, 0 ≤ r →
      (∀ z ∈ sphere c r, R₁ z = R₂ z) → rieszP R₁ c r = rieszP R₂ c r := by
    intro R₁ R₂ c r hr heq
    unfold rieszP cInt; congr 1
    exact circleIntegral.integral_congr hr fun z hz => by rw [heq z hz]
  -- (1) Frame eigenvalues `lam1, lam2` from `lowv4_threshold_family` + `lowv4_theorem_family`
  have hVm_thr : Pr_thr.Vm.f = fun x => mMu K ν a (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := funext fun x => by
    show Pr_thr.μ - Pr_thr.E x = _; rw [hPE_thr, hPμ_thr]
  obtain ⟨hΩΓ_thr, hΩΦ_thr⟩ := frame_region_nonEig ha hν1 hν2.le (Ω := lowAnnulus ρ_low B_low)
    (fun b hb => hb.1.le) (fun b hb => lowAnnulusCl_ne hρ_low0 (lowAnnulus_subset ρ_low B_low hb))
    H_fuel Pr_thr.Vm hVm_thr
  have hthr_red : ∀ b ∈ lowAnnulus ρ_low B_low,
      ‖conjU (gaugeU (a := a) (c₀ := innerC0) hPs_lt0).symm
          (schurOp (Pr_thr.Sr hν0) Pr_thr.ME (Γ_thr (2 * (a : ℂ) * b)) (Φ_thr (2 * (a : ℂ) * b))) -
        thresholdOp - cOut a ν Pr_thr.μ (2 * (a : ℂ) * b) • (innerSL ℂ vL).smulRight uL‖ ≤
        1 / a ^ 3 := fun b hb => by
    have hE_tl : Pr_thr.E = Pr_lt.E := hPE_thr.trans hPE_lt.symm
    have hμ_tl : Pr_thr.μ = Pr_lt.μ := hPμ_thr.trans hPμ_lt.symm
    have hF_tl : ∀ x, Pr_thr.F x = Pr_lt.F x := fun x => (hPF_thr x).trans (hPF_lt x).symm
    obtain ⟨-, hS_eq⟩ := schurOp_eq_of_profile ha hν1 hν2.le hE_tl hμ_tl hF_tl
      HΓ_thr HΓ_lt HΦ_thr HΦ_lt (hΩΓ_thr b hb) (hΩΦ_thr b hb)
    rw [hS_eq, hμ_tl]
    exact (hlt_red b hb).trans hlt_small
  have hthr_12 := hthr_use (gaugeU (a := a) (c₀ := innerC0) hPs_lt0) (1 / a ^ 3) hthr_red le_rfl
    (1 / 2) (Or.inr rfl)
  have hthr_1 := hthr_use (gaugeU (a := a) (c₀ := innerC0) hPs_lt0) (1 / a ^ 3) hthr_red le_rfl
    1 (Or.inl rfl)
  have hc1_eq : 2 * (a : ℂ) * (1 / 2 : ℂ) = (a : ℂ) := by ring
  have hc2_eq : 2 * (a : ℂ) * (1 : ℂ) = 2 * (a : ℂ) := by ring
  rw [hc1_eq] at hthr_12
  rw [hc2_eq] at hthr_1
  obtain ⟨hSph1_thr, ⟨z1, hz1_ball, ⟨w1, hw1_ne, hw1_eig⟩, ⟨hz1_im, _⟩, hz1_rate, hz1_uniq⟩,
    hRank1_thr⟩ := hthr_12
  obtain ⟨hSph2_thr, ⟨z2, hz2_ball, ⟨w2, hw2_ne, hw2_eig⟩, ⟨hz2_im, _⟩, hz2_rate, hz2_uniq⟩,
    hRank2_thr⟩ := hthr_1
  set lam1 : ℝ := z1.re
  set lam2 : ℝ := z2.re
  have hz1_eq : z1 = (lam1 : ℂ) := Complex.ext rfl hz1_im
  have hz2_eq : z2 = (lam2 : ℂ) := Complex.ext rfl hz2_im
  have hlam1_rate : |lam1 / a - 1| ≤ 2 * K_thr * (1 / a + Pr.μ) := by
    have heq : (lam1 : ℂ) / (2 * (a : ℂ)) - 1 / 2 = (((lam1 / a - 1) / 2 : ℝ) : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr ha.ne']
    rw [hz1_eq, heq, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
      hPμ_thr, ← hPμ] at hz1_rate
    linarith only [hz1_rate]
  have hlam2_rate : |lam2 / a - 2| ≤ 2 * K_thr * (1 / a + Pr.μ) := by
    have heq : (lam2 : ℂ) / (2 * (a : ℂ)) - 1 = (((lam2 / a - 2) / 2 : ℝ) : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr ha.ne']
    rw [hz2_eq, heq, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
      hPμ_thr, ← hPμ] at hz2_rate
    linarith only [hz2_rate]
  have hrate_small : 2 * K_thr * (1 / a + Pr.μ) ≤ 1 / 8 := by
    have h1a : 1 / a ≤ 1 / (32 * K_thr + 1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) ha_Kthr
    have hsum : 1 / a + Pr.μ ≤ 2 / (32 * K_thr + 1) := by
      have heq : 1 / (32 * K_thr + 1) + 1 / (32 * K_thr + 1) = 2 / (32 * K_thr + 1) := by ring
      linarith only [h1a, hμ_small, heq]
    calc 2 * K_thr * (1 / a + Pr.μ) ≤ 2 * K_thr * (2 / (32 * K_thr + 1)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 4 * K_thr / (32 * K_thr + 1) := by ring
      _ ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hK_thr]
  -- (2) Positivity of `lamA` via `amp_positive_family`
  have hlamA_pos : 0 < lamA := by
    have hwA_am : coupledOp ha hν1 hν2.le Pr_am.Vm Pr_am.Bm (Pr_am.Cm hν0) (Pr_am.Rm hν0) wA =
        (lamA : ℂ) • (wA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
      have hcongr := coupledOp_profile_congr ha hν1 hν2.le hν0
        (D_am.hPE.trans hPE_pk.symm)
        (funext fun x => (D_am.hPF x).trans (hPF_pk x).symm)
        (D_am.hPμ.trans hPμ_pk.symm) wA
      rw [hcongr]; exact hwAe
    have hrad_c : ‖(lamA : ℂ)‖ < 2 * a * pocketN0 / kumG (a / 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hlamA_rad
    have heq_c := hamp_uniq wA (lamA : ℂ) hwA0 hwA_am hrad_c
    have heq_r : lamA = lamA_am := by exact_mod_cast heq_c
    rwa [heq_r]
  -- (3) Central cluster geometry (`ρ = 1/64`) and strict ordering
  obtain ⟨hgeo1, hgeo2, hgeo3⟩ := hgeo a ha_geo
  have hlamS_64 : |lamS| < a / 64 := by
    have h1 : ‖(lamS : ℂ)‖ < 5 / 4 * ‖pocketZ0 a ν‖ := by
      have htri : ‖(lamS : ℂ)‖ ≤ ‖(lamS : ℂ) - pocketZ0 a ν‖ + ‖pocketZ0 a ν‖ := by
        calc ‖(lamS : ℂ)‖ = ‖((lamS : ℂ) - pocketZ0 a ν) + pocketZ0 a ν‖ := by congr 1; ring
          _ ≤ ‖(lamS : ℂ) - pocketZ0 a ν‖ + ‖pocketZ0 a ν‖ := norm_add_le _ _
      rw [dist_eq_norm] at hdist_S
      linarith only [htri, hdist_S]
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    linarith only [h1, hgeo1]
  have hlamA_64 : |lamA| < a / 64 := by linarith only [hlamA_rad, hgeo2]
  have hlam1_lo : 7 / 8 * a ≤ lam1 := by
    have h1 := (abs_le.mp (hlam1_rate.trans hrate_small)).1
    have h2 : 7 / 8 ≤ lam1 / a := by linarith only [h1]
    rwa [le_div_iff₀ ha] at h2
  have hlam1_hi : lam1 ≤ 9 / 8 * a := by
    have h1 := (abs_le.mp (hlam1_rate.trans hrate_small)).2
    have h2 : lam1 / a ≤ 9 / 8 := by linarith only [h1]
    rwa [div_le_iff₀ ha] at h2
  have hlam2_lo : 15 / 8 * a ≤ lam2 := by
    have h1 := (abs_le.mp (hlam2_rate.trans hrate_small)).1
    have h2 : 15 / 8 ≤ lam2 / a := by linarith only [h1]
    rwa [le_div_iff₀ ha] at h2
  have hlam2_hi : lam2 ≤ 17 / 8 * a := by
    have h1 := (abs_le.mp (hlam2_rate.trans hrate_small)).2
    have h2 : lam2 / a ≤ 17 / 8 := by linarith only [h1]
    rwa [div_le_iff₀ ha] at h2
  have hlamF_lo : 3 / 4 * Ω₁ * Ps ^ 2 < lamF := by
    have h1 := (abs_lt.mp hlamF_disc).1
    have h2 : 3 / 4 * Ω₁ < lamF / Ps ^ 2 := by linarith only [h1, hρ_f_lt]
    rwa [lt_div_iff₀ (sq_pos_of_pos hPs0)] at h2
  have hlamF_12a : 12 * a < lamF := by
    have h1 : 12 * a ≤ 3 / 4 * Ω₁ * Ps ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left h16_Ω₁_Ps2 (by positivity : 0 ≤ 3 / 4 * Ω₁)
      have heq : 3 / 4 * Ω₁ * (16 * a / Ω₁) = 12 * a := by field_simp [hΩ₁.ne']; ring
      linarith only [h2, heq]
    linarith only [h1, hlamF_lo]
  have hlamA_lt_1 : lamA < lam1 := by
    have : lamA < a / 64 := lt_of_le_of_lt (le_abs_self lamA) hlamA_64
    linarith only [this, hlam1_lo, ha]
  have hlam1_lt_2 : lam1 < lam2 := by linarith only [hlam1_hi, hlam2_lo, ha]
  have hlam2_lt_F : lam2 < lamF := by linarith only [hlam2_hi, hlamF_12a, ha]
  -- (4) Exact exhaustion of `Re z ≥ -(a / 32)`
  have hSph_S_L : sphere (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) ⊆ nonEig L := by
    rwa [hne_pk]
  have hSph_A_L : sphere (0 : ℂ) (2 * a * pocketN0 / kumG (a / 2)) ⊆ nonEig L := by
    rwa [hne_pk]
  have hSph1_L : sphere (a : ℂ) (a / 8) ⊆ nonEig L := by rwa [hne_thr]
  have hSph2_L : sphere (2 * (a : ℂ)) (a / 8) ⊆ nonEig L := by rwa [hne_thr]
  have hSph_cen_L : sphere (0 : ℂ) (a / 32) ⊆ nonEig L := by
    have h1 := (hfl_cen (1 / 32) (by norm_num) le_rfl).1
    have heq : (1 / 32 : ℝ) * a = a / 32 := by ring
    rw [heq] at h1; rwa [hne_fl]
  have hnonEig_iff_no_eig : ∀ z : ℂ, z ∉ nonEig L ↔
      ∃ w : (ouDomain ha).prod (ouDomain ha),
        (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0 ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) w =
          z • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := fun z => by
    constructor
    · intro hnot; by_contra hno; push Not at hno
      exact hnot fun w hw => by by_contra hw0; exact hno w hw0 hw
    · rintro ⟨w, hw0, hwe⟩ hmem; exact hw0 (hmem w hwe)
  have hlamF_ge_2a2 : 2 * a ^ 2 ≤ ‖(lamF : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlamF_pos]
    have h1 : 2 * a ^ 2 ≤ 12 * Ps := by
      have ha2 : a ^ 2 ≤ a ^ 48 := pow_le_pow_right₀ ha1 (by norm_num)
      linarith only [ha2, ha48_le_Ps, hPs0]
    have h2 : 12 * Ps ≤ 3 / 4 * Ω₁ * Ps ^ 2 := by
      have h3 : 16 / Ω₁ ≤ Ps := by
        have hB1 : 16 / Ω₁ ≤ B_exp :=
          le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
        calc 16 / Ω₁ = (16 / Ω₁) * 1 := by ring
          _ ≤ B_exp * Real.log Ps ^ 48 :=
              mul_le_mul hB1 (one_le_pow₀ (by linarith only [hlogPs100])) zero_le_one (by positivity)
          _ ≤ Ps := hBexp_pow
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 3 / 4 * Ω₁ * Ps)
      have heq : 3 / 4 * Ω₁ * Ps * (16 / Ω₁) = 12 * Ps := by field_simp [hΩ₁.ne']; ring
      have heq2 : 3 / 4 * Ω₁ * Ps * Ps = 3 / 4 * Ω₁ * Ps ^ 2 := by ring
      linarith only [h4, heq, heq2]
    linarith only [h1, h2, hlamF_lo]
  have hspec_exhaust : ∀ z : ℂ, -(a / 32) ≤ z.re →
      (z ∉ nonEig L ↔ z = (lamS : ℂ) ∨ z = (lamA : ℂ) ∨ z = (lam1 : ℂ) ∨
        z = (lam2 : ℂ) ∨ z = (lamF : ℂ)) := by
    intro z hzre
    constructor
    · intro hnot
      by_cases h1 : ‖z‖ < a / 32
      · obtain ⟨w, hw0, hwe⟩ := (hnonEig_iff_no_eig z).mp hnot
        have hwe_pk : coupledOp ha hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) w =
            z • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
          have hcongr := coupledOp_profile_congr ha hν1 hν2.le hν0
            (hPE_pk.trans hPE.symm) (funext fun x => (hPF_pk x).trans (hPF x).symm)
            (hPμ_pk.trans hPμ.symm) w
          rw [hcongr]; exact hwe
        rcases hcen_exhaust w z hw0 hwe_pk (by linarith only [h1]) with hS | hA
        · exact Or.inl hS
        · exact Or.inr (Or.inl hA)
      · push Not at h1
        by_cases h2 : ‖z‖ ≤ M_inter * a
        · set b : ℂ := z / (2 * (a : ℂ))
          have ha_pos : 0 < a := ha
          have hzb : 2 * (a : ℂ) * b = z := by
            simp only [b]
            exact mul_div_cancel₀ z (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ha_pos.ne'))
          have hbn : ‖b‖ = ‖z‖ / (2 * a) := by
            simp only [b, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos ha_pos]
          have hbre : b.re = z.re / (2 * a) := by
            have heq : b = ((1 / (2 * a) : ℝ) : ℂ) * z := by
              simp only [b]; push_cast; ring
            rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            ring
          have hb_ann : b ∈ lowAnnulus ρ_low B_low := by
            refine ⟨?_, ?_, ?_⟩
            · rw [hbre, lt_div_iff₀ (by positivity)]; linarith only [hzre, ha]
            · rw [hbn, lt_div_iff₀ (by positivity)]; simp only [ρ_low]; linarith only [h1, ha]
            · rw [hbn, div_lt_iff₀ (by positivity)]
              have hBM : M_inter + 2 ≤ B_low := le_max_left _ _
              nlinarith only [h2, hBM, ha, hM_inter]
          by_cases hnear12 : ‖b - 1 / 2‖ < 1 / 16
          · have hz_ball1 : z ∈ ball (a : ℂ) (a / 8) := by
              rw [mem_ball, dist_eq_norm, ← hzb,
                show 2 * (a : ℂ) * b - (a : ℂ) = 2 * (a : ℂ) * (b - 1 / 2) by ring,
                norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
                show ‖(2 : ℂ)‖ = 2 by norm_num]
              nlinarith only [hnear12, ha]
            obtain ⟨w, hw0, hwe⟩ := (hnonEig_iff_no_eig z).mp hnot
            have hwe_thr : coupledOp ha hν1 hν2.le Pr_thr.Vm Pr_thr.Bm (Pr_thr.Cm hν0) (Pr_thr.Rm hν0) w =
                z • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
              have hcongr := coupledOp_profile_congr ha hν1 hν2.le hν0
                (hPE_thr.trans hPE.symm) (funext fun x => (hPF_thr x).trans (hPF x).symm)
                (hPμ_thr.trans hPμ.symm) w
              rw [hcongr]; exact hwe
            have hzeq := hz1_uniq z hz_ball1 ⟨w, hw0, hwe_thr⟩
            exact Or.inr (Or.inr (Or.inl (by rw [hzeq, hz1_eq])))
          · push Not at hnear12
            by_cases hnear1 : ‖b - 1‖ < 1 / 16
            · have hz_ball2 : z ∈ ball (2 * (a : ℂ)) (a / 8) := by
                rw [mem_ball, dist_eq_norm, ← hzb,
                  show 2 * (a : ℂ) * b - 2 * (a : ℂ) = 2 * (a : ℂ) * (b - 1) by ring,
                  norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
                  show ‖(2 : ℂ)‖ = 2 by norm_num]
                nlinarith only [hnear1, ha]
              obtain ⟨w, hw0, hwe⟩ := (hnonEig_iff_no_eig z).mp hnot
              have hwe_thr : coupledOp ha hν1 hν2.le Pr_thr.Vm Pr_thr.Bm (Pr_thr.Cm hν0) (Pr_thr.Rm hν0) w =
                  z • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
                have hcongr := coupledOp_profile_congr ha hν1 hν2.le hν0
                  (hPE_thr.trans hPE.symm) (funext fun x => (hPF_thr x).trans (hPF x).symm)
                  (hPμ_thr.trans hPμ.symm) w
                rw [hcongr]; exact hwe
              have hzeq := hz2_uniq z hz_ball2 ⟨w, hw0, hwe_thr⟩
              exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hzeq, hz2_eq]))))
            · push Not at hnear1
              have hmem_fl := (hfl_pt b hb_ann (by linarith only [hnear12]) (by linarith only [hnear1])).1
              rw [hzb, ← hne_fl] at hmem_fl
              exact False.elim (hnot hmem_fl)
        · push Not at h2
          by_cases h3 : ‖z‖ ≤ Ps ^ 2 / a ^ 12
          · have hmem_int := (hinter_pt z (by linarith only [hzre]) h2.le (by rwa [hPs_int_eq])).2.2.1
            rw [← hne_int] at hmem_int
            exact False.elim (hnot hmem_int)
          · push Not at h3
            have hzeq := (hfast_exhaust z (by linarith only [hzre]) (by linarith only [h2a2_le_Ps2, h3])).mp hnot
            exact Or.inr (Or.inr (Or.inr (Or.inr hzeq)))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · rw [hne_pk]; intro hmem; exact hwS0 (hmem wS hwSe)
      · rw [hne_pk]; intro hmem; exact hwA0 (hmem wA hwAe)
      · rw [hne_thr, ← hz1_eq]; intro hmem; exact hw1_ne (hmem w1 hw1_eig)
      · rw [hne_thr, ← hz2_eq]; intro hmem; exact hw2_ne (hmem w2 hw2_eig)
      · exact (hfast_exhaust (lamF : ℂ) (by simp only [Complex.ofReal_re]; linarith only [hlamF_pos, ha])
          hlamF_ge_2a2).mpr rfl
  -- (5) Riesz projections: idempotence, rank-1, splitting, and norm bounds
  have hPs_congr_pk : rieszP R (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) =
      rieszP R_pk (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) :=
    hriesz_congr (by positivity) fun z hz => hR_pk_eq z (hSph_S_L hz)
  have hPs_congr_cp : rieszP R (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) =
      rieszP R_cp (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) :=
    hriesz_congr (by positivity) fun z hz => hR_cp_eq z (hSph_S_L hz)
  have hPa_congr_pk : rieszP R 0 (2 * a * pocketN0 / kumG (a / 2)) =
      rieszP R_pk 0 (2 * a * pocketN0 / kumG (a / 2)) :=
    hriesz_congr (by have := kumG_pos (by positivity : 0 < a / 2); positivity)
      fun z hz => hR_pk_eq z (hSph_A_L hz)
  have hPa_congr_cp : rieszP R 0 (2 * a * pocketN0 / kumG (a / 2)) =
      rieszP R_cp 0 (2 * a * pocketN0 / kumG (a / 2)) :=
    hriesz_congr (by have := kumG_pos (by positivity : 0 < a / 2); positivity)
      fun z hz => hR_cp_eq z (hSph_A_L hz)
  have hP1_congr_thr : rieszP R (a : ℂ) (a / 8) = rieszP R_thr (a : ℂ) (a / 8) :=
    hriesz_congr (by positivity) fun z hz => hR_thr_eq z (hSph1_L hz)
  have hP1_congr_fl : rieszP R (a : ℂ) (a / 8) = rieszP R_fl (a : ℂ) (a / 8) :=
    hriesz_congr (by positivity) fun z hz => hR_fl_eq z (hSph1_L hz)
  have hP2_congr_thr : rieszP R (2 * (a : ℂ)) (a / 8) = rieszP R_thr (2 * (a : ℂ)) (a / 8) :=
    hriesz_congr (by positivity) fun z hz => hR_thr_eq z (hSph2_L hz)
  have hP2_congr_fl : rieszP R (2 * (a : ℂ)) (a / 8) = rieszP R_fl (2 * (a : ℂ)) (a / 8) :=
    hriesz_congr (by positivity) fun z hz => hR_fl_eq z (hSph2_L hz)
  have hPf_congr_fast : rieszP R (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ_f * Ps ^ 2) =
      rieszP R_fast (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ_f * Ps ^ 2) :=
    hriesz_congr (by positivity) fun z hz => (hR_fast_eq z (hCf_sph hz)).symm
  have hPcen_congr_fl : rieszP R 0 (a / 32) = rieszP R_fl 0 (a / 32) :=
    hriesz_congr (by positivity) fun z hz => hR_fl_eq z (hSph_cen_L hz)
  have hz0_pos : 0 < ‖pocketZ0 a ν‖ := by
    rw [norm_pocketZ0 ha hν2]
    have hE := kumG_pos (by positivity : 0 < a / 2)
    have h1ν : 0 < 1 - ν := by linarith only [hν2]
    positivity
  have hradA_pos : 0 < 2 * a * pocketN0 / kumG (a / 2) := by
    have hE := kumG_pos (by positivity : 0 < a / 2)
    have hN4 : 0 < pocketN0 := lt_of_lt_of_le (by norm_num) four_le_pocketN0
    positivity
  have hPs_idem : rieszP R (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) *
      rieszP R (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) =
      rieszP R (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) :=
    rieszP_idem HR hRo hRd (by positivity) hSph_S_L
  have hPa_idem : rieszP R 0 (2 * a * pocketN0 / kumG (a / 2)) *
      rieszP R 0 (2 * a * pocketN0 / kumG (a / 2)) =
      rieszP R 0 (2 * a * pocketN0 / kumG (a / 2)) :=
    rieszP_idem HR hRo hRd hradA_pos hSph_A_L
  have hP1_idem : rieszP R (a : ℂ) (a / 8) * rieszP R (a : ℂ) (a / 8) = rieszP R (a : ℂ) (a / 8) :=
    rieszP_idem HR hRo hRd (by positivity) hSph1_L
  have hP2_idem : rieszP R (2 * (a : ℂ)) (a / 8) * rieszP R (2 * (a : ℂ)) (a / 8) =
      rieszP R (2 * (a : ℂ)) (a / 8) :=
    rieszP_idem HR hRo hRd (by positivity) hSph2_L
  have hPcen_idem : rieszP R 0 (a / 32) * rieszP R 0 (a / 32) = rieszP R 0 (a / 32) :=
    rieszP_idem HR hRo hRd (by positivity) hSph_cen_L
  have hPcen_split : rieszP R 0 (a / 32) =
      rieszP R (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) +
      rieszP R 0 (2 * a * pocketN0 / kumG (a / 2)) := by
    refine rieszP_split HR hRo hRd hRcpt (by positivity) (by positivity) hradA_pos
      hSph_cen_L hSph_S_L hSph_A_L ?_ ?_ ?_ ?_
    · intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball, dist_zero_right]
      have htri : ‖z‖ ≤ ‖z - pocketZ0 a ν‖ + ‖pocketZ0 a ν‖ := by
        calc ‖z‖ = ‖(z - pocketZ0 a ν) + pocketZ0 a ν‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
      linarith only [htri, hz, hgeo1, ha]
    · intro z hz
      rw [mem_closedBall, dist_zero_right] at hz
      rw [mem_ball, dist_zero_right]
      linarith only [hz, hgeo2, ha]
    · rw [dist_zero_right]; linarith only [hgeo3]
    · intro w lam hw0 hwe hlt
      rw [dist_zero_right] at hlt
      have hnot : lam ∉ nonEig L := fun hmem => hw0 (hmem w hwe)
      have hre : -(a / 32) ≤ lam.re := by
        have := (abs_le.mp (Complex.abs_re_le_norm lam)).1; linarith only [this, hlt]
      rcases (hspec_exhaust lam hre).mp hnot with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl hdist_S
      · right; rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hlamA_rad
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [hlam1_lo, ha])] at hlt
        linarith only [hlt, hlam1_lo, ha]
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [hlam2_lo, ha])] at hlt
        linarith only [hlt, hlam2_lo, ha]
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlamF_pos] at hlt
        linarith only [hlt, hlamF_12a, ha]
  -- Projection norm sum
  have ha1_18_le : (a + 1) ^ 18 ≤ (a + 1) ^ D_proj :=
    pow_le_pow_right₀ (by linarith only [ha1]) (le_max_left _ _)
  have haDR_le_Dproj : a ^ (DR + 1) ≤ (a + 1) ^ D_proj := by
    have h1 : a ^ (DR + 1) ≤ (a + 1) ^ (Nat.ceil (DR + 1)) := rpow_le_add_one_pow_ceil ha1
    have hceil : Nat.ceil (DR + 1) ≤ D_proj := by
      have : Nat.ceil (DR + 1) = Nat.ceil DR + 1 := by
        rw [Nat.ceil_add_one hDR]
      rw [this]; exact le_max_right _ _
    exact h1.trans (pow_le_pow_right₀ (by linarith only [ha1]) hceil)
  have haDR_le_DQ : a ^ (DR + 1) ≤ (a + 1) ^ D_Q := by
    have h1 : a ^ (DR + 1) ≤ (a + 1) ^ (Nat.ceil (DR + 1)) := rpow_le_add_one_pow_ceil ha1
    have hceil : Nat.ceil (DR + 1) = D_Q := Nat.ceil_add_one hDR
    rwa [hceil] at h1
  have hPs_norm : ‖rieszP R (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖)‖ ≤ Kc_cp * (a + 1) ^ D_proj := by
    rw [hPs_congr_cp]
    have h1 : 1 / 4 * (Kc_cp * (a + 1) ^ 18) / (1 - 1 / 4) ≤ Kc_cp * (a + 1) ^ 18 := by
      have hpos : 0 ≤ Kc_cp * (a + 1) ^ 18 := by positivity
      have heq : 1 / 4 * (Kc_cp * (a + 1) ^ 18) / (1 - 1 / 4) = (1 / 3) * (Kc_cp * (a + 1) ^ 18) := by ring
      linarith only [hpos, heq]
    exact hPis_cp.trans (h1.trans (mul_le_mul_of_nonneg_left ha1_18_le hKc_cp))
  have hPa_norm : ‖rieszP R 0 (2 * a * pocketN0 / kumG (a / 2))‖ ≤ Kc_cp * (a + 1) ^ D_proj := by
    rw [hPa_congr_cp]
    exact hPia_cp.trans (mul_le_mul_of_nonneg_left ha1_18_le hKc_cp)
  have hP1_norm : ‖rieszP R (a : ℂ) (a / 8)‖ ≤ KR * (a + 1) ^ D_proj := by
    rw [hP1_congr_fl]
    have h1 := (hfl_fr (1 / 8) le_rfl (by norm_num) 1 (Or.inl rfl)).2
    rw [one_mul, show (1 / 8 : ℝ) * a = a / 8 by ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left haDR_le_Dproj hKR)
  have hP2_norm : ‖rieszP R (2 * (a : ℂ)) (a / 8)‖ ≤ KR * (a + 1) ^ D_proj := by
    rw [hP2_congr_fl]
    have h1 := (hfl_fr (1 / 8) le_rfl (by norm_num) 2 (Or.inr rfl)).2
    rw [show (1 / 8 : ℝ) * a = a / 8 by ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left haDR_le_Dproj hKR)
  have hproj_sum : ‖rieszP R (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖)‖ +
      ‖rieszP R 0 (2 * a * pocketN0 / kumG (a / 2))‖ +
      ‖rieszP R (a : ℂ) (a / 8)‖ + ‖rieszP R (2 * (a : ℂ)) (a / 8)‖ ≤
      K_proj * (a + 1) ^ D_proj := by
    have hpos : 0 ≤ (a + 1) ^ D_proj := by positivity
    simp only [K_proj]
    nlinarith only [hPs_norm, hPa_norm, hP1_norm, hP2_norm, hpos]
  -- (6) `nonEig L` on `{|Re z| < a / 64, a / 64 < ‖z‖}` and strip decay of `reducedRes R (a / 32)`
  have hU_out_L : ∀ z : ℂ, |z.re| < a / 64 → a / 64 < ‖z‖ → z ∈ nonEig L := by
    intro z hre hnorm
    by_contra hnot
    have hre32 : -(a / 32) ≤ z.re := by linarith only [(abs_lt.mp hre).1, ha]
    rcases (hspec_exhaust z hre32).mp hnot with rfl | rfl | rfl | rfl | rfl
    · rw [Complex.norm_real, Real.norm_eq_abs] at hnorm; linarith only [hnorm, hlamS_64]
    · rw [Complex.norm_real, Real.norm_eq_abs] at hnorm; linarith only [hnorm, hlamA_64]
    · simp only [Complex.ofReal_re] at hre
      linarith only [(abs_lt.mp hre).2, hlam1_lo, ha]
    · simp only [Complex.ofReal_re] at hre
      linarith only [(abs_lt.mp hre).2, hlam2_lo, ha]
    · simp only [Complex.ofReal_re] at hre
      linarith only [(abs_lt.mp hre).2, hlamF_12a, ha]
  have hQ_norm : ‖(1 : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) - rieszP R 0 (a / 32)‖ ≤
      K_Q * (a + 1) ^ D_Q := by
    have hP_bd : ‖rieszP R 0 (a / 32)‖ ≤ KR * (a + 1) ^ D_Q := by
      rw [hPcen_congr_fl]
      have h1 := (hfl_cen (1 / 32) (by norm_num) le_rfl).2
      rw [show (1 / 32 : ℝ) * a = a / 32 by ring] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left haDR_le_DQ hKR)
    have h1pow : (1 : ℝ) ≤ (a + 1) ^ D_Q := one_le_pow₀ (by linarith only [ha1])
    calc ‖(1 : _ →L[ℂ] _) - rieszP R 0 (a / 32)‖
        ≤ ‖(1 : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))‖ + ‖rieszP R 0 (a / 32)‖ := norm_sub_le _ _
      _ ≤ 1 + KR * (a + 1) ^ D_Q := add_le_add ContinuousLinearMap.norm_id_le hP_bd
      _ ≤ (1 + KR) * (a + 1) ^ D_Q := by nlinarith only [h1pow]
  -- Helper: on `sphere 0 (a / 32)`, `‖R w‖ ≤ KR * a ^ DR`
  have hR_sph32 : ∀ w ∈ sphere (0 : ℂ) (a / 32), ‖R w‖ ≤ KR * a ^ DR := by
    intro w hw
    have hwn : ‖w‖ = a / 32 := by simpa using hw
    set b : ℂ := w / (2 * (a : ℂ))
    have ha_pos : 0 < a := ha
    have hwb : 2 * (a : ℂ) * b = w := by
      simp only [b]
      exact mul_div_cancel₀ w (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ha_pos.ne'))
    have hbn : ‖b‖ = 1 / 64 := by
      simp only [b, norm_div, norm_mul, hwn, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ha_pos]
      field_simp [ha_pos.ne']; ring
    have hbre : -(1 / 32) < b.re := by
      have := (abs_le.mp (Complex.abs_re_le_norm b)).1; rw [hbn] at this; linarith
    have hb12 : (1 / 8 : ℝ) / 2 ≤ ‖b - 1 / 2‖ := by
      have := norm_sub_norm_le (1 / 2 : ℂ) b
      rw [norm_sub_rev, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, hbn] at this; linarith
    have hb1 : (1 / 8 : ℝ) / 2 ≤ ‖b - 1‖ := by
      have := norm_sub_norm_le (1 : ℂ) b
      rw [norm_sub_rev, norm_one, hbn] at this; linarith
    have hb_ann : b ∈ lowAnnulus ρ_low B_low :=
      ⟨hbre, by simp only [ρ_low, hbn]; norm_num, by rw [hbn]; linarith only [hB_low]⟩
    obtain ⟨hmem_fl, hbd_fl⟩ := hfl_pt b hb_ann hb12 hb1
    rw [hwb] at hmem_fl hbd_fl
    rw [hR_fl_eq w (by rwa [hne_fl])]
    exact hbd_fl
  have hstrip_decay : ∀ σ : ℝ, σ ∈ Icc (-(a / 128)) (a / 128) → ∀ ω : ℝ,
      ‖reducedRes R (a / 32) ((σ : ℂ) + (ω : ℂ) * I)‖ ≤
        K_strip * (a + 1) ^ D_strip * (a + |ω|) ^ (-(3 / 4 : ℝ)) := by
    intro σ hσ ω
    set z : ℂ := (σ : ℂ) + (ω : ℂ) * I
    have hz_re : z.re = σ := by simp [z]
    have hz_im : z.im = ω := by simp [z]
    have hω_le_z : |ω| ≤ ‖z‖ := by rw [← hz_im]; exact Complex.abs_im_le_norm z
    have hσ_abs : |σ| ≤ a / 128 := abs_le.mpr ⟨hσ.1, hσ.2⟩
    have haω_pos : 0 < a + |ω| := by linarith only [ha, abs_nonneg ω]
    have h_mul_rpow : ∀ M_val : ℝ, 0 ≤ M_val →
        ‖reducedRes R (a / 32) z‖ * (a + |ω|) ^ (3 / 4 : ℝ) ≤ M_val →
        ‖reducedRes R (a / 32) z‖ ≤ M_val * (a + |ω|) ^ (-(3 / 4 : ℝ)) := by
      intro M_val _ hprod
      have hpos : 0 < (a + |ω|) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos haω_pos _
      rw [Real.rpow_neg haω_pos.le, ← div_eq_mul_inv, le_div_iff₀ hpos]
      exact hprod
    have ha1_pos : 1 ≤ a + 1 := by linarith only [ha1]
    have haDR_le_DQ' : a ^ DR ≤ (a + 1) ^ D_Q :=
      (rpow_le_add_one_pow_ceil ha1).trans (pow_le_pow_right₀ ha1_pos (Nat.le_succ _))
    by_cases hA : ‖z‖ ≤ a / 64
    · -- Case A: inner half-disc `‖z‖ ≤ a / 64`, Cauchy bound
      have hRQ_bd : ‖reducedRes R (a / 32) z‖ ≤ 2 * (KR * a ^ DR) :=
        reducedRes_norm_le_inner (by positivity) (by positivity) hR_sph32 (by linarith only [hA])
      have haω_2a : a + |ω| ≤ 2 * a := by linarith only [hω_le_z, hA, ha]
      have haω_p : (a + |ω|) ^ (3 / 4 : ℝ) ≤ 2 * a :=
        (Real.rpow_le_rpow haω_pos.le haω_2a (by norm_num)).trans
          (rpow_three_fourths_le_self (by linarith only [ha1]))
      refine h_mul_rpow (K_strip * (a + 1) ^ D_strip) (by positivity) ?_
      have h1 : ‖reducedRes R (a / 32) z‖ * (a + |ω|) ^ (3 / 4 : ℝ) ≤
          4 * KR * (a + 1) ^ (D_Q + 1) := by
        calc ‖reducedRes R (a / 32) z‖ * (a + |ω|) ^ (3 / 4 : ℝ)
            ≤ (2 * (KR * a ^ DR)) * (2 * a) :=
              mul_le_mul hRQ_bd haω_p (by positivity) (by positivity)
          _ = 4 * KR * (a ^ DR * a) := by ring
          _ ≤ 4 * KR * ((a + 1) ^ D_Q * (a + 1)) := by
              gcongr; linarith
          _ = 4 * KR * (a + 1) ^ (D_Q + 1) := by rw [pow_succ (a + 1) D_Q]
      have hK1 : 4 * KR ≤ K_strip :=
        le_trans (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
      have hD1 : D_Q + 1 ≤ D_strip := le_trans (by omega) (le_max_right _ _)
      exact h1.trans (mul_le_mul hK1 (pow_le_pow_right₀ ha1_pos hD1) (by positivity) (by positivity))
    · push Not at hA
      have hz_U : z ∈ nonEig L := hU_out_L z (by rw [hz_re]; linarith only [hσ_abs, ha]) hA
      have hRQ_eq : reducedRes R (a / 32) z = R z * (1 - rieszP R 0 (a / 32)) :=
        reducedRes_eq_mul_Q HR (by positivity) hSph_cen_L (hRd.continuousOn.mono hSph_cen_L) hz_U
      have hRQ_mul : ‖reducedRes R (a / 32) z‖ ≤ ‖R z‖ * (K_Q * (a + 1) ^ D_Q) := by
        rw [hRQ_eq]; exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hQ_norm (norm_nonneg _))
      by_cases hB : ‖z‖ ≤ M_inter * a
      · -- Case B: fixed low annulus `a / 64 < ‖z‖ ≤ M_inter * a`
        set b : ℂ := z / (2 * (a : ℂ))
        have ha_pos : 0 < a := ha
        have hzb : 2 * (a : ℂ) * b = z := by
          simp only [b]
          exact mul_div_cancel₀ z (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ha_pos.ne'))
        have hbn : ‖b‖ = ‖z‖ / (2 * a) := by
          simp only [b, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos ha_pos]
        have hbre : b.re = σ / (2 * a) := by
          have heq : b = ((1 / (2 * a) : ℝ) : ℂ) * z := by simp only [b]; push_cast; ring
          rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hz_re]; ring
        have hbre_abs : |b.re| ≤ 1 / 256 := by
          rw [hbre, abs_div, abs_of_pos (by positivity : 0 < 2 * a), div_le_iff₀ (by positivity)]
          linarith only [hσ_abs, ha]
        have hb_ann : b ∈ lowAnnulus ρ_low B_low := by
          refine ⟨by linarith only [(abs_le.mp hbre_abs).1], ?_, ?_⟩
          · rw [hbn, lt_div_iff₀ (by positivity)]; simp only [ρ_low]; linarith only [hA, ha]
          · rw [hbn, div_lt_iff₀ (by positivity)]
            have hBM : M_inter + 2 ≤ B_low := le_max_left _ _
            nlinarith only [hB, hBM, ha, hM_inter]
        have hb12 : (1 / 8 : ℝ) / 2 ≤ ‖b - 1 / 2‖ := by
          have h1 : |(b - 1 / 2).re| ≤ ‖b - 1 / 2‖ := Complex.abs_re_le_norm _
          have h2 : (b - 1 / 2).re = b.re - 1 / 2 := by simp
          rw [h2] at h1
          have := (abs_le.mp hbre_abs).2
          linarith only [h1, neg_le_abs (b.re - 1 / 2), this]
        have hb1 : (1 / 8 : ℝ) / 2 ≤ ‖b - 1‖ := by
          have h1 : |(b - 1).re| ≤ ‖b - 1‖ := Complex.abs_re_le_norm _
          have h2 : (b - 1).re = b.re - 1 := by simp
          rw [h2] at h1
          have := (abs_le.mp hbre_abs).2
          linarith only [h1, neg_le_abs (b.re - 1), this]
        have hR_bd : ‖R z‖ ≤ KR * a ^ DR := by
          obtain ⟨hmem_fl, hbd_fl⟩ := hfl_pt b hb_ann hb12 hb1
          rw [hzb] at hmem_fl hbd_fl
          rw [hR_fl_eq z (by rwa [hne_fl])]
          exact hbd_fl
        have haω_Ma : a + |ω| ≤ (M_inter + 1) * a := by linarith only [hω_le_z, hB]
        have haω_p : (a + |ω|) ^ (3 / 4 : ℝ) ≤ (M_inter + 1) * a :=
          (Real.rpow_le_rpow haω_pos.le haω_Ma (by norm_num)).trans
            (rpow_three_fourths_le_self (by nlinarith only [hM_inter, ha1]))
        refine h_mul_rpow (K_strip * (a + 1) ^ D_strip) (by positivity) ?_
        have h1 : ‖reducedRes R (a / 32) z‖ * (a + |ω|) ^ (3 / 4 : ℝ) ≤
            ((M_inter + 1) * KR * K_Q) * (a + 1) ^ (2 * D_Q + 1) := by
          calc ‖reducedRes R (a / 32) z‖ * (a + |ω|) ^ (3 / 4 : ℝ)
              ≤ (KR * a ^ DR * (K_Q * (a + 1) ^ D_Q)) * ((M_inter + 1) * a) :=
                mul_le_mul (hRQ_mul.trans (mul_le_mul_of_nonneg_right hR_bd (by positivity)))
                  haω_p (by positivity) (by positivity)
            _ = ((M_inter + 1) * KR * K_Q) * (a ^ DR * (a + 1) ^ D_Q * a) := by ring
            _ ≤ ((M_inter + 1) * KR * K_Q) * ((a + 1) ^ D_Q * (a + 1) ^ D_Q * (a + 1)) := by
                gcongr; linarith
            _ = ((M_inter + 1) * KR * K_Q) * (a + 1) ^ (2 * D_Q + 1) := by
                rw [← pow_add, ← pow_succ]; ring_nf
        have hK2 : (M_inter + 1) * KR * K_Q ≤ K_strip := by
          have : 0 ≤ (M_inter + 1) * KR * K_Q := by positivity
          exact le_trans (by linarith) ((le_max_right _ _).trans (le_max_left _ _))
        have hD2 : 2 * D_Q + 1 ≤ D_strip := le_trans (by omega) (le_max_left _ _)
        exact h1.trans (mul_le_mul hK2 (pow_le_pow_right₀ ha1_pos hD2) (by positivity) (by positivity))
      · push Not at hB
        have hz_ge1 : 1 ≤ ‖z‖ := le_trans hMa_ge1 hB.le
        have hz_pos : 0 < ‖z‖ := by linarith only [hz_ge1]
        by_cases hC : ‖z‖ ≤ Ps ^ 2 / a ^ 12
        · -- Case C: intermediate range `M_inter * a < ‖z‖ ≤ Ps^2 / a^12`
          obtain ⟨-, -, -, hR_int_bd, -⟩ := hinter_pt z (by rw [hz_re]; linarith only [hσ.1, ha])
            hB.le (by rwa [hPs_int_eq])
          rw [← hR_int_eq z hz_U] at hR_int_bd
          have ha_le_z : a ≤ (1 / M_inter) * ‖z‖ := by
            rw [one_div_mul_eq_div, le_div_iff₀ hM_inter]; linarith only [hB]
          have haω_z : a + |ω| ≤ M_inv * ‖z‖ := by
            simp only [M_inv]; nlinarith only [ha_le_z, hω_le_z]
          have hzr_le : ‖z‖ ^ (-(3 / 4 : ℝ)) ≤ M_inv * (a + |ω|) ^ (-(3 / 4 : ℝ)) := by
            have h1 : (a + |ω|) ^ (3 / 4 : ℝ) ≤ M_inv ^ (3 / 4 : ℝ) * ‖z‖ ^ (3 / 4 : ℝ) := by
              rw [← Real.mul_rpow (by positivity) hz_pos.le]
              exact Real.rpow_le_rpow haω_pos.le haω_z (by norm_num)
            have h2 : (a + |ω|) ^ (3 / 4 : ℝ) ≤ M_inv * ‖z‖ ^ (3 / 4 : ℝ) :=
              h1.trans (mul_le_mul_of_nonneg_right (rpow_three_fourths_le_self hMinv_ge1) (by positivity))
            have hpos1 : 0 < ‖z‖ ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hz_pos _
            have hpos2 : 0 < (a + |ω|) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos haω_pos _
            rw [Real.rpow_neg hz_pos.le, Real.rpow_neg haω_pos.le, inv_eq_one_div, ← div_eq_mul_inv,
              div_le_div_iff₀ hpos1 hpos2]
            linarith only [h2]
          have hinv_le : 1 / ‖z‖ ≤ ‖z‖ ^ (-(3 / 4 : ℝ)) := by
            have h1 : ‖z‖ ^ (3 / 4 : ℝ) ≤ ‖z‖ := rpow_three_fourths_le_self hz_ge1
            rw [Real.rpow_neg hz_pos.le, inv_eq_one_div]
            exact div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hz_pos _) h1
          have ha2z : a ^ 2 / ‖z‖ ≤ (1 / M_inter) * a := by
            rw [one_div_mul_eq_div, div_le_div_iff₀ hz_pos hM_inter]
            nlinarith only [hB, ha]
          have hsq_term : (1 + a ^ 2 / ‖z‖) ^ 2 ≤ M_inv ^ 2 * (a + 1) ^ 2 := by
            have h1 : 1 + a ^ 2 / ‖z‖ ≤ M_inv * (a + 1) := by
              have hinv0 : 0 < 1 / M_inter := div_pos one_pos hM_inter
              simp only [M_inv]; nlinarith only [ha2z, ha, hinv0]
            calc (1 + a ^ 2 / ‖z‖) ^ 2 ≤ (M_inv * (a + 1)) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) h1 2
              _ = M_inv ^ 2 * (a + 1) ^ 2 := by ring
          have hsq_a : Real.sqrt a ≤ a + 1 := by
            calc Real.sqrt a ≤ Real.sqrt ((a + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [ha])
              _ = a + 1 := Real.sqrt_sq (by linarith only [ha])
          have hR_z_bd : ‖R z‖ ≤ (2 * C_inter * M_inv ^ 3 * (a + 1) ^ 3) * (a + |ω|) ^ (-(3 / 4 : ℝ)) := by
            have h1 : C_inter / ‖z‖ ≤ C_inter * ‖z‖ ^ (-(3 / 4 : ℝ)) := by
              rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv_le hC_inter.le
            have h2 : C_inter * Real.sqrt a * (1 + a ^ 2 / ‖z‖) ^ 2 * ‖z‖ ^ (-(3 / 4 : ℝ)) ≤
                C_inter * M_inv ^ 2 * (a + 1) ^ 3 * ‖z‖ ^ (-(3 / 4 : ℝ)) := by
              have h2a : C_inter * Real.sqrt a * (1 + a ^ 2 / ‖z‖) ^ 2 ≤
                  C_inter * M_inv ^ 2 * (a + 1) ^ 3 := by
                calc C_inter * Real.sqrt a * (1 + a ^ 2 / ‖z‖) ^ 2
                    ≤ C_inter * (a + 1) * (M_inv ^ 2 * (a + 1) ^ 2) :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hsq_a hC_inter.le) hsq_term (by positivity) (by positivity)
                  _ = C_inter * M_inv ^ 2 * (a + 1) ^ 3 := by ring
              exact mul_le_mul_of_nonneg_right h2a (by positivity)
            have h1_le : C_inter ≤ C_inter * M_inv ^ 2 * (a + 1) ^ 3 := by
              have hM1 : 1 ≤ M_inv ^ 2 := one_le_pow₀ hMinv_ge1
              have hA1 : 1 ≤ (a + 1) ^ 3 := one_le_pow₀ ha1_pos
              have hCM : C_inter ≤ C_inter * M_inv ^ 2 := le_mul_of_one_le_right hC_inter.le hM1
              exact hCM.trans (le_mul_of_one_le_right (by positivity) hA1)
            have hsum : ‖R z‖ ≤ (2 * C_inter * M_inv ^ 2 * (a + 1) ^ 3) * ‖z‖ ^ (-(3 / 4 : ℝ)) := by
              have h1' : C_inter * ‖z‖ ^ (-(3 / 4 : ℝ)) ≤
                  C_inter * M_inv ^ 2 * (a + 1) ^ 3 * ‖z‖ ^ (-(3 / 4 : ℝ)) :=
                mul_le_mul_of_nonneg_right h1_le (by positivity)
              linarith only [hR_int_bd, h1, h1', h2]
            calc ‖R z‖ ≤ (2 * C_inter * M_inv ^ 2 * (a + 1) ^ 3) * (M_inv * (a + |ω|) ^ (-(3 / 4 : ℝ))) :=
                  hsum.trans (mul_le_mul_of_nonneg_left hzr_le (by positivity))
              _ = (2 * C_inter * M_inv ^ 3 * (a + 1) ^ 3) * (a + |ω|) ^ (-(3 / 4 : ℝ)) := by ring
          have hK3 : 2 * C_inter * M_inv ^ 3 * K_Q ≤ K_strip :=
            le_trans (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
          have hD3 : D_Q + 3 ≤ D_strip := le_trans (by omega) (le_max_right _ _)
          calc ‖reducedRes R (a / 32) z‖
              ≤ (2 * C_inter * M_inv ^ 3 * (a + 1) ^ 3) * (a + |ω|) ^ (-(3 / 4 : ℝ)) *
                  (K_Q * (a + 1) ^ D_Q) :=
                hRQ_mul.trans (mul_le_mul_of_nonneg_right hR_z_bd (by positivity))
            _ = (2 * C_inter * M_inv ^ 3 * K_Q) * (a + 1) ^ (D_Q + 3) * (a + |ω|) ^ (-(3 / 4 : ℝ)) := by
                rw [pow_add]; ring
            _ ≤ K_strip * (a + 1) ^ D_strip * (a + |ω|) ^ (-(3 / 4 : ℝ)) := by
                gcongr
        · -- Case D: high-frequency range `Ps^2 / a^12 < ‖z‖`
          push Not at hC
          have hfar : ρ_f ≤ ‖z / ((Ps ^ 2 : ℝ) : ℂ) - (Ω₁ : ℂ)‖ := by
            have hre_div : (z / ((Ps ^ 2 : ℝ) : ℂ)).re = σ / Ps ^ 2 := by
              have heq : z / ((Ps ^ 2 : ℝ) : ℂ) = ((1 / Ps ^ 2 : ℝ) : ℂ) * z := by
                rw [Complex.ofReal_div, Complex.ofReal_one, one_div_mul_eq_div]
              rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hz_re]; ring
            have hle_half : σ / Ps ^ 2 ≤ Ω₁ / 2 := by
              rw [div_le_iff₀ (sq_pos_of_pos hPs0)]
              have h1 := mul_le_mul_of_nonneg_left h16_Ω₁_Ps2 (by positivity : 0 ≤ Ω₁ / 2)
              have heq : Ω₁ / 2 * (16 * a / Ω₁) = 8 * a := by field_simp [hΩ₁.ne']; ring
              linarith only [h1, heq, hσ.2, ha]
            have h1 : |(z / ((Ps ^ 2 : ℝ) : ℂ) - (Ω₁ : ℂ)).re| ≤ ‖z / ((Ps ^ 2 : ℝ) : ℂ) - (Ω₁ : ℂ)‖ :=
              Complex.abs_re_le_norm _
            have h2 : (z / ((Ps ^ 2 : ℝ) : ℂ) - (Ω₁ : ℂ)).re = σ / Ps ^ 2 - Ω₁ := by
              rw [Complex.sub_re, hre_div, Complex.ofReal_re]
            rw [h2] at h1
            linarith only [h1, neg_le_abs (σ / Ps ^ 2 - Ω₁), hle_half, hρ_f_lt, hΩ₁]
          obtain ⟨-, hfast_mid, hfast_ext, -⟩ :=
            hfast_off z (by rw [hz_re]; linarith only [hσ.1, ha]) (by linarith only [h2a2_le_Ps2, hC]) hfar
          rw [hR_fast_eq z hz_U] at hfast_mid hfast_ext
          have hR_hi : ‖R z‖ ≤ 2 * C_f * (C_ext + 2) * (a + |ω|) ^ (-(3 / 4 : ℝ)) := by
            by_cases hExt : C_ext * Ps ^ 2 ≤ ‖z‖
            · have hbd := hfast_ext hExt
              have hCext1 : 1 ≤ C_ext := by
                unfold C_ext; linarith [sq_nonneg InnerCount.CwDecay]
              have ha_le_z : a ≤ ‖z‖ := by
                have ha_Ps : a ≤ Ps := (le_self_pow₀ ha1 (by norm_num : 48 ≠ 0)).trans ha48_le_Ps
                have hPs_Ps2 : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
                nlinarith only [ha_Ps, hPs_Ps2, hCext1, hExt]
              have haω_2z : a + |ω| ≤ 2 * ‖z‖ := by linarith only [ha_le_z, hω_le_z]
              have hzr : ‖z‖ ^ (-(3 / 4 : ℝ)) ≤ 2 * (a + |ω|) ^ (-(3 / 4 : ℝ)) := by
                have h1 : (a + |ω|) ^ (3 / 4 : ℝ) ≤ 2 * ‖z‖ ^ (3 / 4 : ℝ) := by
                  calc (a + |ω|) ^ (3 / 4 : ℝ) ≤ (2 * ‖z‖) ^ (3 / 4 : ℝ) :=
                        Real.rpow_le_rpow haω_pos.le haω_2z (by norm_num)
                    _ = 2 ^ (3 / 4 : ℝ) * ‖z‖ ^ (3 / 4 : ℝ) := Real.mul_rpow (by norm_num) hz_pos.le
                    _ ≤ 2 * ‖z‖ ^ (3 / 4 : ℝ) :=
                        mul_le_mul_of_nonneg_right (rpow_three_fourths_le_self (by norm_num)) (by positivity)
                have hpos1 : 0 < ‖z‖ ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hz_pos _
                have hpos2 : 0 < (a + |ω|) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos haω_pos _
                rw [Real.rpow_neg hz_pos.le, Real.rpow_neg haω_pos.le, inv_eq_one_div, ← div_eq_mul_inv,
                  div_le_div_iff₀ hpos1 hpos2]
                linarith only [h1]
              have hinv : 1 / ‖z‖ ≤ ‖z‖ ^ (-(3 / 4 : ℝ)) := by
                rw [Real.rpow_neg hz_pos.le, inv_eq_one_div]
                exact div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hz_pos _)
                  (rpow_three_fourths_le_self hz_ge1)
              have hC_ge : 2 * C_f ≤ 2 * C_f * (C_ext + 2) := by nlinarith only [hCf, hCext1]
              calc ‖R z‖ ≤ C_f / ‖z‖ := hbd
                _ = C_f * (1 / ‖z‖) := by ring
                _ ≤ C_f * (2 * (a + |ω|) ^ (-(3 / 4 : ℝ))) :=
                    mul_le_mul_of_nonneg_left (hinv.trans hzr) hCf.le
                _ = (2 * C_f) * (a + |ω|) ^ (-(3 / 4 : ℝ)) := by ring
                _ ≤ (2 * C_f * (C_ext + 2)) * (a + |ω|) ^ (-(3 / 4 : ℝ)) :=
                    mul_le_mul_of_nonneg_right hC_ge (by positivity)
            · push Not at hExt
              have hbd := hfast_mid hC.le
              have ha_Ps2 : a ≤ Ps ^ 2 := by
                have ha_Ps : a ≤ Ps := (le_self_pow₀ ha1 (by norm_num : 48 ≠ 0)).trans ha48_le_Ps
                nlinarith only [ha_Ps, hPs1]
              have haω_P2 : a + |ω| ≤ (C_ext + 1) * Ps ^ 2 := by linarith only [ha_Ps2, hω_le_z, hExt]
              have hCext_pos : 0 < C_ext := by have := InnerCount.CwDecay_pos; unfold C_ext; positivity
              have haω_p : (a + |ω|) ^ (3 / 4 : ℝ) ≤ (C_ext + 1) * Ps ^ (3 / 2 : ℝ) := by
                have h1 : (a + |ω|) ^ (3 / 4 : ℝ) ≤ ((C_ext + 1) * Ps ^ 2) ^ (3 / 4 : ℝ) :=
                  Real.rpow_le_rpow haω_pos.le haω_P2 (by norm_num)
                rw [Real.mul_rpow (by positivity) (sq_nonneg Ps)] at h1
                have h2 : (C_ext + 1) ^ (3 / 4 : ℝ) ≤ C_ext + 1 :=
                  rpow_three_fourths_le_self (by linarith only [hCext_pos])
                have h3 : (Ps ^ 2) ^ (3 / 4 : ℝ) = Ps ^ (3 / 2 : ℝ) := by
                  rw [show (Ps ^ 2 : ℝ) = Ps ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hPs0.le]
                  norm_num
                rw [h3] at h1
                exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
              have ha24_Ps : a ^ 24 / Ps ^ 2 * Ps ^ (3 / 2 : ℝ) ≤ 1 := by
                have ha24_sqrt : a ^ 24 ≤ Ps ^ (1 / 2 : ℝ) := by
                  have h1 : (a ^ 24) ^ 2 ≤ Ps := by rw [← pow_mul]; exact ha48_le_Ps
                  calc a ^ 24 = ((a ^ 24) ^ 2) ^ (1 / 2 : ℝ) := by
                        rw [show ((a ^ 24) ^ 2 : ℝ) = (a ^ 24) ^ (2 : ℝ) by norm_cast,
                          ← Real.rpow_mul (by positivity)]
                        norm_num
                    _ ≤ Ps ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
                have hPs_split : Ps ^ (1 / 2 : ℝ) * Ps ^ (3 / 2 : ℝ) = Ps ^ 2 := by
                  rw [← Real.rpow_add hPs0]; norm_num
                calc a ^ 24 / Ps ^ 2 * Ps ^ (3 / 2 : ℝ)
                    = (a ^ 24 * Ps ^ (3 / 2 : ℝ)) / Ps ^ 2 := by ring
                  _ ≤ (Ps ^ (1 / 2 : ℝ) * Ps ^ (3 / 2 : ℝ)) / Ps ^ 2 :=
                      div_le_div_of_nonneg_right
                        (mul_le_mul_of_nonneg_right ha24_sqrt (by positivity)) (sq_nonneg Ps)
                  _ = 1 := by rw [hPs_split, div_self (sq_pos_of_pos hPs0).ne']
              have hpos_rpow : 0 < (a + |ω|) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos haω_pos _
              rw [Real.rpow_neg haω_pos.le, ← div_eq_mul_inv, le_div_iff₀ hpos_rpow]
              calc ‖R z‖ * (a + |ω|) ^ (3 / 4 : ℝ)
                  ≤ (C_f * a ^ 24 / Ps ^ 2) * ((C_ext + 1) * Ps ^ (3 / 2 : ℝ)) :=
                    mul_le_mul hbd haω_p (by positivity) (by positivity)
                _ = C_f * (C_ext + 1) * (a ^ 24 / Ps ^ 2 * Ps ^ (3 / 2 : ℝ)) := by ring
                _ ≤ C_f * (C_ext + 1) * 1 := mul_le_mul_of_nonneg_left ha24_Ps (by positivity)
                _ ≤ 2 * C_f * (C_ext + 2) := by nlinarith only [hCf, hCext_pos]
          have hK4 : 2 * C_f * (C_ext + 2) * K_Q ≤ K_strip :=
            le_trans (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
          have hD4 : D_Q ≤ D_strip := le_trans (by omega) (le_max_right _ _)
          calc ‖reducedRes R (a / 32) z‖
              ≤ (2 * C_f * (C_ext + 2) * (a + |ω|) ^ (-(3 / 4 : ℝ))) * (K_Q * (a + 1) ^ D_Q) :=
                hRQ_mul.trans (mul_le_mul_of_nonneg_right hR_hi (by positivity))
            _ = (2 * C_f * (C_ext + 2) * K_Q) * (a + 1) ^ D_Q * (a + |ω|) ^ (-(3 / 4 : ℝ)) := by ring
            _ ≤ K_strip * (a + 1) ^ D_strip * (a + |ω|) ^ (-(3 / 4 : ℝ)) := by
                gcongr
  -- Package all assertions
  exact ⟨⟨Ps, lamS, lamA, lam1, lam2, lamF⟩, ha, Pr, R,
    ⟨hPs0, ha1, hPE, hPμ, hPμ_pos, hPμ_le1,
      hPF, HR, hRd, hRo, hRcpt, ⟨ξm, hξm, hmax, hPs_eq⟩,
      hlamS_neg, hlamA_pos, hlamA_lt_1, hlam1_lt_2, hlam2_lt_F, hlamS_64, hlamA_64, hspec_exhaust,
      hSph_S_L, hdist_S, ⟨hPs_idem, by rw [hPs_congr_pk]; exact hRank_S⟩,
      hSph_A_L, hlamA_rad, ⟨hPa_idem, by rw [hPa_congr_pk]; exact hRank_A⟩,
      hSph1_L, by rw [← hz1_eq]; exact mem_ball.mp hz1_ball,
        ⟨hP1_idem, by rw [hP1_congr_thr]; exact hRank1_thr⟩,
      hSph2_L, by rw [← hz2_eq]; exact mem_ball.mp hz2_ball,
        ⟨hP2_idem, by rw [hP2_congr_thr]; exact hRank2_thr⟩,
      hCf_sph, hlamF_disc,
        ⟨by rw [hPf_congr_fast]; exact hPf_idem, by rw [hPf_congr_fast]; exact hPf_rank⟩,
      hproj_sum, by rw [hPf_congr_fast]; exact hPf_norm,
      hlam1_rate, hlam2_rate, hlamF_rate,
      hSph_cen_L, hPcen_split, hPcen_idem, hU_out_L, hstrip_decay⟩⟩

end MasterPackage

/-! ### Section 3: Theorem `frozenallv4:five` -/

section FrozenAllFive

/-- Helper: asymptotic ratio transfer `X * Y + 1` when `X + 1 → 0` and `Y → 1`. -/
private lemma abs_mul_add_one_le {X Y ε : ℝ} (hε : 0 < ε) (hX : |X + 1| ≤ ε / 4)
    (hY : |Y - 1| ≤ min (ε / 4) (1 / 2)) : |X * Y + 1| ≤ ε := by
  have hY_le : |Y| ≤ 3 / 2 := by
    have h1 := (abs_le.mp (hY.trans (min_le_right _ _))).1
    have h2 := (abs_le.mp (hY.trans (min_le_right _ _))).2
    exact abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
  have hY_eps : |Y - 1| ≤ ε / 4 := hY.trans (min_le_left _ _)
  have heq : X * Y + 1 = (X + 1) * Y + (1 - Y) := by ring
  rw [heq]
  calc |(X + 1) * Y + (1 - Y)| ≤ |(X + 1) * Y| + |1 - Y| := abs_add_le _ _
    _ = |X + 1| * |Y| + |Y - 1| := by rw [abs_mul, abs_sub_comm]
    _ ≤ (ε / 4) * (3 / 2) + ε / 4 :=
        add_le_add (mul_le_mul hX hY_le (abs_nonneg _) (by positivity)) hY_eps
    _ ≤ ε := by linarith only [hε]

set_option maxHeartbeats 2000000 in
/-- **Theorem `frozenallv4:five` (paper lines 8927–8947)** for the constructed family:
for every fixed `ν` with `1 < ν⁻¹ < 1 + ε_*` (matching `InnerCount.innercountv4_theorem`),
there exist `Ω₁ > 0`, `ρ_f ∈ (0, Ω₁/4)`, `C_f > 0`, `CN_f > 0`, `K_N ≥ 1`, `D_N : ℕ`, `β₀`, and
functions `Ps, lamS, lamA, lam1, lam2, lamF : ℝ → ℝ` such that:
1. For every `β ≥ β₀`, the spectrum of `𝓛` in `Re z ≥ -a / 32` consists of exactly the five
   distinct real algebraically simple eigenvalues `lamS β < 0 < lamA β < lam1 β < lam2 β < lamF β`;
2. Their five Riesz projections are rank-one idempotents satisfying
   `‖Π_s‖ + ‖Π_amp‖ + ‖Π_1‖ + ‖Π_2‖ ≤ K_N (a + 1)^{D_N}` and `‖Π_f‖ ≤ C_f`;
3. They obey all five asymptotics of the paper:
   - `lamS β * ((1 - ν) * Ps β / a⁴) → -1`,
   - `lamA β / μ → ν⁻¹`,
   - `lam1 β / a → 1`,
   - `lam2 β / a → 2`,
   - `|lamF β / (Ps β)² - Ω₁| ≤ CN_f · a⁴⁴ / Ps β` (`Ω₁ > 0`). -/
theorem frozenallv4_five_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ Ω₁ ρ_f C_f CN_f KN : ℝ, ∃ DN : ℕ, ∃ β₀ : ℝ,
          0 < Ω₁ ∧ 0 < ρ_f ∧ ρ_f < Ω₁ / 4 ∧ 0 < C_f ∧ 0 < CN_f ∧ 1 ≤ KN ∧
          (∀ Ω : ℂ, 0 ≤ Ω.re → (InnerCount.IsInnerEigenvalue ν⁻¹ Ω ↔ Ω = (Ω₁ : ℂ))) ∧
          ∃ Ps lamS lamA lam1 lam2 lamF : ℝ → ℝ,
            Tendsto (fun β => lamS β * ((1 - ν) * Ps β / (mZero K K' β ν).2.2.2.1 ^ 4))
              atTop (𝓝 (-1)) ∧
            Tendsto (fun β => lamA β / mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
              atTop (𝓝 ν⁻¹) ∧
            Tendsto (fun β => lam1 β / (mZero K K' β ν).2.2.2.1) atTop (𝓝 1) ∧
            Tendsto (fun β => lam2 β / (mZero K K' β ν).2.2.2.1) atTop (𝓝 2) ∧
            ∀ β ≥ β₀,
              ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
                (R : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
                  (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))),
                let a := (mZero K K' β ν).2.2.2.1
                let hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
                let L := coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0)
                let Ps_p := rieszP R (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖)
                let Pa_p := rieszP R 0 (2 * a * pocketN0 / kumG (a / 2))
                let P1_p := rieszP R (a : ℂ) (a / 8)
                let P2_p := rieszP R (2 * (a : ℂ)) (a / 8)
                let Pf_p := rieszP R (((Ps β ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ_f * Ps β ^ 2)
                P.E = profE K K' β ν (mZero K K' β ν) ∧
                P.μ = mMu K ν a (mZero K K' β ν).2.2.1 ∧
                (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
                  asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
                IsResolventOn L (nonEig L) R ∧
                0 < Ps β ∧
                (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
                    asmW K K' β ν (mZero K K' β ν) ξm) ∧
                  Ps β = asmP K K' β ν (mZero K K' β ν) ξm) ∧
                lamS β < 0 ∧ 0 < lamA β ∧ lamA β < lam1 β ∧ lam1 β < lam2 β ∧ lam2 β < lamF β ∧
                (∀ z : ℂ, -(a / 32) ≤ z.re →
                  (z ∉ nonEig L ↔ z = (lamS β : ℂ) ∨ z = (lamA β : ℂ) ∨ z = (lam1 β : ℂ) ∨
                    z = (lam2 β : ℂ) ∨ z = (lamF β : ℂ))) ∧
                sphere (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) ⊆ nonEig L ∧
                dist (lamS β : ℂ) (pocketZ0 a ν) < 1 / 4 * ‖pocketZ0 a ν‖ ∧
                Ps_p * Ps_p = Ps_p ∧
                Module.finrank ℂ (LinearMap.range (Ps_p :
                  (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
                  (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 ∧
                sphere (0 : ℂ) (2 * a * pocketN0 / kumG (a / 2)) ⊆ nonEig L ∧
                |lamA β| < 2 * a * pocketN0 / kumG (a / 2) ∧
                Pa_p * Pa_p = Pa_p ∧
                Module.finrank ℂ (LinearMap.range (Pa_p :
                  (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
                  (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 ∧
                sphere (a : ℂ) (a / 8) ⊆ nonEig L ∧
                dist (lam1 β : ℂ) (a : ℂ) < a / 8 ∧
                P1_p * P1_p = P1_p ∧
                Module.finrank ℂ (LinearMap.range (P1_p :
                  (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
                  (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 ∧
                sphere (2 * (a : ℂ)) (a / 8) ⊆ nonEig L ∧
                dist (lam2 β : ℂ) (2 * (a : ℂ)) < a / 8 ∧
                P2_p * P2_p = P2_p ∧
                Module.finrank ℂ (LinearMap.range (P2_p :
                  (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
                  (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 ∧
                sphere (((Ps β ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ_f * Ps β ^ 2) ⊆ nonEig L ∧
                |lamF β / Ps β ^ 2 - Ω₁| ≤ CN_f * a ^ 44 / Ps β ∧
                Pf_p * Pf_p = Pf_p ∧
                Module.finrank ℂ (LinearMap.range (Pf_p :
                  (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
                  (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 ∧
                ‖Ps_p‖ + ‖Pa_p‖ + ‖P1_p‖ + ‖P2_p‖ ≤ KN * (a + 1) ^ DN ∧
                ‖Pf_p‖ ≤ C_f := by
  obtain ⟨ε_star, hε_star, hmaster⟩ := frozenall_master_family hF
  refine ⟨ε_star, hε_star, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, Ω₁, ρ_f, C_f, CN_f, K_thr, K_proj, _, D_proj, _, β₀,
    hΩ₁, hρ_f, hρ_f_lt, hCf, hCNf, _, hK_proj, _, huniq_RHP, htend_low, hβ_all⟩ :=
    hmaster hL1 hL2
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  -- Define canonical choice functions for `β ≥ β₀`
  let N_at : ∀ β, β ≥ β₀ → FrozenAllNums := fun β hβ => (hβ_all β hβ).choose
  let Ps_fn : ℝ → ℝ := fun β => if h : β ≥ β₀ then (N_at β h).Ps else 0
  let lamS_fn : ℝ → ℝ := fun β => if h : β ≥ β₀ then (N_at β h).lamS else 0
  let lamA_fn : ℝ → ℝ := fun β => if h : β ≥ β₀ then (N_at β h).lamA else 0
  let lam1_fn : ℝ → ℝ := fun β => if h : β ≥ β₀ then (N_at β h).lam1 else 0
  let lam2_fn : ℝ → ℝ := fun β => if h : β ≥ β₀ then (N_at β h).lam2 else 0
  let lamF_fn : ℝ → ℝ := fun β => if h : β ≥ β₀ then (N_at β h).lamF else 0
  have hPs_at : ∀ β (hβ : β ≥ β₀), Ps_fn β = (N_at β hβ).Ps := fun β hβ => by simp only [Ps_fn, hβ, ↓reduceDIte]
  have hS_at : ∀ β (hβ : β ≥ β₀), lamS_fn β = (N_at β hβ).lamS := fun β hβ => by simp only [lamS_fn, hβ, ↓reduceDIte]
  have hA_at : ∀ β (hβ : β ≥ β₀), lamA_fn β = (N_at β hβ).lamA := fun β hβ => by simp only [lamA_fn, hβ, ↓reduceDIte]
  have h1_at : ∀ β (hβ : β ≥ β₀), lam1_fn β = (N_at β hβ).lam1 := fun β hβ => by simp only [lam1_fn, hβ, ↓reduceDIte]
  have h2_at : ∀ β (hβ : β ≥ β₀), lam2_fn β = (N_at β hβ).lam2 := fun β hβ => by simp only [lam2_fn, hβ, ↓reduceDIte]
  have hF_at : ∀ β (hβ : β ≥ β₀), lamF_fn β = (N_at β hβ).lamF := fun β hβ => by simp only [lamF_fn, hβ, ↓reduceDIte]
  -- Prove the 4 `Tendsto` asymptotics
  have htend_S : Tendsto (fun β => lamS_fn β * ((1 - ν) * Ps_fn β / (mZero K K' β ν).2.2.2.1 ^ 4))
      atTop (𝓝 (-1)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨β_pk, hpk⟩ := pocketv4_two_family hF hν1 hν2 (le_refl pocketN0)
      (ρ := 1 / 32) (by norm_num) le_rfl (ε := ε / 8) (by positivity)
    set δ : ℝ := min (ε / 32) (1 / 8)
    have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
    obtain ⟨β_sc_err, hsc_err⟩ := scale_error_eventually hδ0
    obtain ⟨β_asm, hasm⟩ := asm_scale hF
    obtain ⟨KN_s, _, hsc_s⟩ := family_scale_data hF 2 (by norm_num)
    obtain ⟨_, _, β_d, hdat_s⟩ := hsc_s KN_s le_rfl
    refine ⟨max (max β₀ β_pk) (max (max β_sc_err β_asm) β_d), fun β hβ => ?_⟩
    simp only [ge_iff_le, max_le_iff] at hβ
    obtain ⟨⟨hβ₀, hβ_pk⟩, ⟨⟨hβ_err, hβ_asm⟩, hβ_d⟩⟩ := hβ
    let n := N_at β hβ₀
    obtain ⟨ha, P, R, ds⟩ := (hβ_all β hβ₀).choose_spec
    rw [hS_at β hβ₀, hPs_at β hβ₀]
    obtain ⟨ξm, hξm, hmax, hPs_eq⟩ := ds.hmax
    obtain ⟨_, P_pk, R_pk, Ps_pk, lamS_pk, _, hPE_pk, hPμ_pk, hPF_pk, hPs_pk0, hrat_pk, HR_pk,
      _, _, hS_pk_asy, _, _, _, huniq_pk, _⟩ := hpk β hβ_pk
    obtain ⟨_, _, _, hbox, hGt, Fa, _, _, _, _, _, _, _, _, _, _, _⟩ := hdat_s β hβ_d ν hνI
    obtain ⟨_, ξm', hξm', hmax', _, hrat_asm⟩ := hasm β hβ_asm ν hνI _ hbox hGt
    have hPs_eq' : asmP K K' β ν (mZero K K' β ν) ξm' = n.Ps := by
      rw [hPs_eq]; simp only [asmP]; rw [le_antisymm (hmax' ξm hξm) (hmax ξm' hξm')]
    rw [hPs_eq'] at hrat_asm
    -- `n.lamS = lamS_pk` by uniqueness inside the weak disc
    obtain ⟨hne_pk, _⟩ := coupled_resolvent_eq_of_profile ha hν1 hν2.le
      (ds.hPE.trans hPE_pk.symm) (ds.hPμ.trans hPμ_pk.symm)
      (fun x => (ds.hPF x).trans (hPF_pk x).symm) ds.HR HR_pk
    have hnot_S : (n.lamS : ℂ) ∉ nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0)) :=
      (ds.hexh (n.lamS : ℂ) (by
        simp only [Complex.ofReal_re]
        linarith only [(abs_lt.mp ds.hS64).1, ha])).mpr (Or.inl rfl)
    rw [hne_pk] at hnot_S
    have heig_S : ∃ w : (ouDomain ha).prod (ouDomain ha),
        (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 ∧
        coupledOp ha hν1 hν2.le P_pk.Vm P_pk.Bm (P_pk.Cm hν0) (P_pk.Rm hν0) w =
          (n.lamS : ℂ) • (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := by
      by_contra hno; push Not at hno
      exact hnot_S fun w hw => by by_contra hw0; exact hno w hw0 hw
    obtain ⟨w, hw0, hwe⟩ := heig_S
    have hlamS_eq : n.lamS = lamS_pk := by
      have hc := huniq_pk w (n.lamS : ℂ) hw0 hwe ds.hdS
      exact_mod_cast hc
    -- Ratio `n.Ps / Ps_pk` is within `min (ε / 8) (1 / 2)` of `1`
    have hPst_pos : 0 < Pstar (mZero K K' β ν).2.2.2.1 := Fa.Pb_pos
    have hrat1 : |Ps_pk / Pstar (mZero K K' β ν).2.2.2.1 - 1| ≤ δ :=
      hrat_pk.trans (hsc_err β hβ_err)
    have hrat2 : |n.Ps / Pstar (mZero K K' β ν).2.2.2.1 - 1| ≤ δ :=
      hrat_asm.trans ((mul_le_mul_of_nonneg_left Fa.hεβ (by positivity)).trans (hsc_err β hβ_err))
    have hratio_Y : |n.Ps / Ps_pk - 1| ≤ min (ε / 8) (1 / 2) := by
      set u := n.Ps / Pstar (mZero K K' β ν).2.2.2.1
      set v := Ps_pk / Pstar (mZero K K' β ν).2.2.2.1
      have hv_ge : 3 / 4 ≤ v := by
        have := (abs_le.mp (hrat1.trans (min_le_right _ _))).1; linarith only [this]
      have hv0 : 0 < v := by linarith only [hv_ge]
      have heq : n.Ps / Ps_pk - 1 = (u - v) / v := by
        simp only [u, v]; field_simp [hPst_pos.ne', hPs_pk0.ne']
      rw [heq, abs_div, abs_of_pos hv0, div_le_iff₀ hv0]
      have huv : |u - v| ≤ 2 * δ := by
        calc |u - v| = |(u - 1) - (v - 1)| := by congr 1; ring
          _ ≤ |u - 1| + |v - 1| := abs_sub _ _
          _ ≤ δ + δ := add_le_add hrat2 hrat1
          _ = 2 * δ := by ring
      have h2δ : 2 * δ ≤ (3 / 4) * min (ε / 8) (1 / 2) := by
        have hδl : δ ≤ ε / 32 := min_le_left _ _
        have hδr : δ ≤ 1 / 8 := min_le_right _ _
        rcases le_total (ε / 8) (1 / 2) with h | h
        · rw [min_eq_left h]; linarith only [hδl, hε]
        · rw [min_eq_right h]; linarith only [hδr]
      calc |u - v| ≤ 2 * δ := huv
        _ ≤ (3 / 4) * min (ε / 8) (1 / 2) := h2δ
        _ ≤ min (ε / 8) (1 / 2) * v := by
            nlinarith only [hv_ge, lt_min (by positivity : 0 < ε / 8) (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [Real.dist_eq, sub_neg_eq_add]
    have hprod_eq : n.lamS * ((1 - ν) * n.Ps / (mZero K K' β ν).2.2.2.1 ^ 4) =
        (lamS_pk * ((1 - ν) * Ps_pk / (mZero K K' β ν).2.2.2.1 ^ 4)) * (n.Ps / Ps_pk) := by
      rw [hlamS_eq]; field_simp [hPs_pk0.ne']
    rw [hprod_eq]
    have hε2 : ε / 2 < ε := half_lt_self hε
    have hX : |lamS_pk * ((1 - ν) * Ps_pk / (mZero K K' β ν).2.2.2.1 ^ 4) + 1| ≤ (ε / 2) / 4 := by
      linarith only [hS_pk_asy]
    have hY : |n.Ps / Ps_pk - 1| ≤ min ((ε / 2) / 4) (1 / 2) := by
      have heq : (ε / 2) / 4 = ε / 8 := by ring
      rwa [heq]
    exact (abs_mul_add_one_le (by positivity : 0 < ε / 2) hX hY).trans_lt hε2
  have htend_A : Tendsto (fun β => lamA_fn β /
      mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1) atTop (𝓝 ν⁻¹) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨β_a, ha_pos⟩ := amp_positive_family hF hν1 hν2 (le_refl pocketN0) (ε := ε / 2) (by positivity)
    refine ⟨max β₀ β_a, fun β hβ => ?_⟩
    obtain ⟨hβ₀, hβ_a⟩ := max_le_iff.mp hβ
    let n := N_at β hβ₀
    obtain ⟨ha, P, R, ds⟩ := (hβ_all β hβ₀).choose_spec
    rw [hA_at β hβ₀]
    obtain ⟨_, P_am, lamA_am, _, _, _, _, D_am, hamp_uniq, hamp_asy, _⟩ := ha_pos β hβ_a
    obtain ⟨R_am, HR_am, -, -, -⟩ :=
      coupled_resolvent ha hν1 hν2.le P_am.Vm P_am.Bm (P_am.Cm hν0) (P_am.Rm hν0)
    obtain ⟨hne_am, _⟩ := coupled_resolvent_eq_of_profile ha hν1 hν2.le
      (ds.hPE.trans D_am.hPE.symm) (ds.hPμ.trans D_am.hPμ.symm)
      (fun x => (ds.hPF x).trans (D_am.hPF x).symm) ds.HR HR_am
    have hnot_A : (n.lamA : ℂ) ∉ nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0)) :=
      (ds.hexh (n.lamA : ℂ) (by
        simp only [Complex.ofReal_re]
        linarith only [ds.hA_pos, ha])).mpr (Or.inr (Or.inl rfl))
    rw [hne_am] at hnot_A
    have heig_A : ∃ w : (ouDomain ha).prod (ouDomain ha),
        (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 ∧
        coupledOp ha hν1 hν2.le P_am.Vm P_am.Bm (P_am.Cm hν0) (P_am.Rm hν0) w =
          (n.lamA : ℂ) • (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := by
      by_contra hno; push Not at hno
      exact hnot_A fun w hw => by by_contra hw0; exact hno w hw0 hw
    obtain ⟨w, hw0, hwe⟩ := heig_A
    have hlamA_eq : n.lamA = lamA_am := by
      have hc := hamp_uniq w (n.lamA : ℂ) hw0 hwe (by rw [Complex.norm_real, Real.norm_eq_abs]; exact ds.hdA)
      exact_mod_cast hc
    rw [Real.dist_eq, hlamA_eq]
    exact hamp_asy.trans_lt (half_lt_self hε)
  have htend_1 : Tendsto (fun β => lam1_fn β / (mZero K K' β ν).2.2.2.1) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨β_e, he⟩ := (Metric.tendsto_atTop.mp htend_low) ε hε
    refine ⟨max β₀ β_e, fun β hβ => ?_⟩
    obtain ⟨hβ₀, hβ_e⟩ := max_le_iff.mp hβ
    obtain ⟨_, _, _, ds⟩ := (hβ_all β hβ₀).choose_spec
    rw [h1_at β hβ₀]
    have h1 := he β hβ_e
    rw [Real.dist_eq, sub_zero, ← ds.hPμ] at h1
    rw [Real.dist_eq]
    exact ds.hr1.trans_lt (lt_of_le_of_lt (le_abs_self _) h1)
  have htend_2 : Tendsto (fun β => lam2_fn β / (mZero K K' β ν).2.2.2.1) atTop (𝓝 2) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨β_e, he⟩ := (Metric.tendsto_atTop.mp htend_low) ε hε
    refine ⟨max β₀ β_e, fun β hβ => ?_⟩
    obtain ⟨hβ₀, hβ_e⟩ := max_le_iff.mp hβ
    obtain ⟨_, _, _, ds⟩ := (hβ_all β hβ₀).choose_spec
    rw [h2_at β hβ₀]
    have h1 := he β hβ_e
    rw [Real.dist_eq, sub_zero, ← ds.hPμ] at h1
    rw [Real.dist_eq]
    exact ds.hr2.trans_lt (lt_of_le_of_lt (le_abs_self _) h1)
  refine ⟨hν1, hν2, Ω₁, ρ_f, C_f, CN_f, K_proj, D_proj, β₀,
    hΩ₁, hρ_f, hρ_f_lt, hCf, hCNf, hK_proj, huniq_RHP,
    Ps_fn, lamS_fn, lamA_fn, lam1_fn, lam2_fn, lamF_fn,
    htend_S, htend_A, htend_1, htend_2, fun β hβ => ?_⟩
  obtain ⟨ha, P, R, ds⟩ := (hβ_all β hβ).choose_spec
  rw [hPs_at β hβ, hS_at β hβ, hA_at β hβ, h1_at β hβ, h2_at β hβ, hF_at β hβ]
  exact ⟨ha, P, R, ds.hPE, ds.hPμ, ds.hPF, ds.HR, ds.hPs, ds.hmax,
    ds.hS_neg, ds.hA_pos, ds.hA1, ds.h12, ds.h2F, ds.hexh,
    ds.hSpS, ds.hdS, ds.hPrS.1, ds.hPrS.2, ds.hSpA, ds.hdA, ds.hPrA.1, ds.hPrA.2,
    ds.hSp1, ds.hd1, ds.hPr1.1, ds.hPr1.2, ds.hSp2, ds.hd2, ds.hPr2.1, ds.hPr2.2,
    ds.hSpF, ds.hrF, ds.hPrF.1, ds.hPrF.2, ds.hsum, ds.hPf_bd⟩

end FrozenAllFive

/-! ### Section 4: Proposition `frozenallv4:strip` -/

section FrozenAllStrip

set_option maxHeartbeats 1200000 in
/-- **Proposition `frozenallv4:strip` (paper lines 8987–9049)** for the constructed family:
for every fixed `ν` with `1 < ν⁻¹ < 1 + ε_*`, there exist `K_N ≥ 1`, `D_N : ℕ`, `β₀` such that
for all `β ≥ β₀`, with `Π = Π_s + Π_amp = rieszP R 0 (a/32)`, `Q = 1 - Π`, and
`R_Q = reducedRes R (a/32)`:
1. `R_Q` extends `(z - 𝓛)⁻¹ Q` holomorphically to `{|Re z| < a/64}` (an open neighborhood of
   `|Re z| ≤ a/128`);
2. (`frozenallv4:decay`) `‖R_Q(σ + iω)‖ ≤ N(a)(a + |ω|)^{-3/4}` for all `σ ∈ [-a/128, a/128]`;
3. `R_Q(σ + iω) → 0` uniformly in `σ ∈ [-a/128, a/128]` as `|ω| → ∞`;
4. (`frozenallv4:derivatives`) for `j = 0, 1, 2`,
   `‖∂_ω^j R_Q(σ + iω)‖ ≤ j! N(a)^{j+1} (a + |ω|)^{-3(j+1)/4}` (and the same for `∂_z^j R_Q`). -/
theorem frozenallv4_strip_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ KN : ℝ, ∃ DN : ℕ, ∃ β₀ : ℝ, 1 ≤ KN ∧
          ∀ β ≥ β₀,
            ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
              (R : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
                (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))),
              let a := (mZero K K' β ν).2.2.2.1
              let hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
              let L := coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0)
              let P_cen := rieszP R 0 (a / 32)
              let Ps_p := rieszP R (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖)
              let Pa_p := rieszP R 0 (2 * a * pocketN0 / kumG (a / 2))
              let R_Q := reducedRes R (a / 32)
              let N := KN * (a + 1) ^ DN
              1 ≤ a ∧
              P.E = profE K K' β ν (mZero K K' β ν) ∧
              P.μ = mMu K ν a (mZero K K' β ν).2.2.1 ∧
              (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
                asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
              IsResolventOn L (nonEig L) R ∧
              P_cen = Ps_p + Pa_p ∧
              P_cen * P_cen = P_cen ∧
              (∀ z ∈ nonEig L, R_Q z = R z * (1 - P_cen)) ∧
              DifferentiableOn ℂ R_Q {z : ℂ | |z.re| < a / 64} ∧
              -- (1) Decay and spectral derivatives (`j = 0, 1, 2`)
              (∀ σ ∈ Icc (-(a / 128)) (a / 128), ∀ ω : ℝ,
                ‖R_Q ((σ : ℂ) + (ω : ℂ) * I)‖ ≤ N * (a + |ω|) ^ (-(3 / 4 : ℝ)) ∧
                ‖deriv R_Q ((σ : ℂ) + (ω : ℂ) * I)‖ ≤ N ^ 2 * (a + |ω|) ^ (-(6 / 4 : ℝ)) ∧
                ‖deriv (deriv R_Q) ((σ : ℂ) + (ω : ℂ) * I)‖ ≤
                  2 * N ^ 3 * (a + |ω|) ^ (-(9 / 4 : ℝ)) ∧
                ‖deriv (fun t : ℝ => R_Q ((σ : ℂ) + (t : ℂ) * I)) ω‖ ≤
                  N ^ 2 * (a + |ω|) ^ (-(6 / 4 : ℝ)) ∧
                ‖deriv (deriv (fun t : ℝ => R_Q ((σ : ℂ) + (t : ℂ) * I))) ω‖ ≤
                  2 * N ^ 3 * (a + |ω|) ^ (-(9 / 4 : ℝ))) ∧
              -- (2) Uniform decay to `0` across the strip as `|ω| → ∞`
              (∀ ε : ℝ, 0 < ε → ∃ W : ℝ, 0 < W ∧
                ∀ σ ∈ Icc (-(a / 128)) (a / 128), ∀ ω : ℝ, W ≤ |ω| →
                  ‖R_Q ((σ : ℂ) + (ω : ℂ) * I)‖ ≤ ε) := by
  obtain ⟨ε_star, hε_star, hmaster⟩ := frozenall_master_family hF
  refine ⟨ε_star, hε_star, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, _, _, _, _, _, _, K_strip, _, D_strip, β₀,
    _, _, _, _, _, _, _, hK_strip, _, _, hβ_all⟩ := hmaster hL1 hL2
  refine ⟨hν1, hν2, K_strip, D_strip, β₀, hK_strip, fun β hβ => ?_⟩
  obtain ⟨_, ha, P, R, ds⟩ := hβ_all β hβ
  let a := (mZero K K' β ν).2.2.2.1
  let N : ℝ := K_strip * (a + 1) ^ D_strip
  have hN_pos : 0 < N := by positivity
  obtain ⟨hRQ_diff, _, _, hRQ_der⟩ := reducedRes_holomorphic_and_derivs ds.HR ds.hRo ds.hRd ds.hRcpt
    (r_in := a / 64) (r₀ := a / 32) (s := a / 64) (by positivity) (by linarith)
    (by positivity) ds.hSph_cen ds.hU_out
  refine ⟨ha, P, R, ds.ha1, ds.hPE, ds.hPμ, ds.hPF, ds.HR, ds.hPcen_split, ds.hPcen_idem,
    fun z hz => reducedRes_eq_mul_Q ds.HR (by positivity) ds.hSph_cen
      (ds.hRd.continuousOn.mono ds.hSph_cen) hz,
    hRQ_diff, ?_, ?_⟩
  · intro σ hσ ω
    have hσ_lt : |σ| < a / 64 := by
      have h1 : |σ| ≤ a / 128 := abs_le.mpr ⟨hσ.1, hσ.2⟩
      linarith only [h1, ha]
    have h0 := ds.hstrip σ hσ ω
    obtain ⟨hn1, hn2, hb1, hb2⟩ := hRQ_der σ hσ_lt ω
    have haω_pos : 0 < a + |ω| := by linarith only [ha, abs_nonneg ω]
    have h1 : ‖deriv (reducedRes R (a / 32)) ((σ : ℂ) + (ω : ℂ) * I)‖ ≤
        N ^ 2 * (a + |ω|) ^ (-(6 / 4 : ℝ)) := by
      calc _ ≤ ‖reducedRes R (a / 32) ((σ : ℂ) + (ω : ℂ) * I)‖ ^ 2 := hb1
        _ ≤ (N * (a + |ω|) ^ (-(3 / 4 : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
        _ = N ^ 2 * ((a + |ω|) ^ (-(3 / 4 : ℝ))) ^ 2 := by ring
        _ = N ^ 2 * (a + |ω|) ^ (-(6 / 4 : ℝ)) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul haω_pos.le]; norm_num
    have h2 : ‖deriv (deriv (reducedRes R (a / 32))) ((σ : ℂ) + (ω : ℂ) * I)‖ ≤
        2 * N ^ 3 * (a + |ω|) ^ (-(9 / 4 : ℝ)) := by
      calc _ ≤ 2 * ‖reducedRes R (a / 32) ((σ : ℂ) + (ω : ℂ) * I)‖ ^ 3 := hb2
        _ ≤ 2 * (N * (a + |ω|) ^ (-(3 / 4 : ℝ))) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h0 3) (by norm_num)
        _ = 2 * N ^ 3 * ((a + |ω|) ^ (-(3 / 4 : ℝ))) ^ 3 := by ring
        _ = 2 * N ^ 3 * (a + |ω|) ^ (-(9 / 4 : ℝ)) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul haω_pos.le]; norm_num
    exact ⟨h0, h1, h2, hn1.le.trans h1, hn2.le.trans h2⟩
  · intro ε hε
    refine ⟨(N / ε) ^ (4 / 3 : ℝ) + 1, by positivity, fun σ hσ ω hω => ?_⟩
    have h0 := ds.hstrip σ hσ ω
    have haω_pos : 0 < a + |ω| := by linarith only [ha, abs_nonneg ω]
    have h1 : (N / ε) ^ (4 / 3 : ℝ) ≤ a + |ω| := by linarith only [hω, ha]
    have h2 : N / ε ≤ (a + |ω|) ^ (3 / 4 : ℝ) := by
      calc N / ε = ((N / ε) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (a + |ω|) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : N * (a + |ω|) ^ (-(3 / 4 : ℝ)) ≤ ε := by
      rw [Real.rpow_neg haω_pos.le, ← div_eq_mul_inv,
        div_le_iff₀ (Real.rpow_pos_of_pos haω_pos _)]
      rw [div_le_iff₀ hε] at h2
      linarith only [h2]
    exact h0.trans h3

end FrozenAllStrip

/-! ### Section 5: Corollary `frozenallv4:kernel` -/

section FrozenAllKernel

/-- Geometric series bound for `∑' j, (2 ^ (-(1/2 : ℝ))) ^ j ≤ 4`. -/
private lemma summable_and_tsum_inv_sqrt_two :
    Summable (fun j : ℕ => ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j) ∧
    ∑' j : ℕ, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j ≤ 4 := by
  set r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_sq : r ^ 2 = 1 / 2 := by
    simp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hr_le : r ≤ 3 / 4 := by nlinarith only [hr_pos, hr_sq]
  have hr_lt1 : r < 1 := by linarith only [hr_le]
  refine ⟨summable_geometric_of_lt_one hr_pos.le hr_lt1, ?_⟩
  rw [tsum_geometric_of_lt_one hr_pos.le hr_lt1]
  rw [inv_eq_one_div, div_le_iff₀ (by linarith only [hr_lt1])]
  linarith only [hr_le]

set_option maxHeartbeats 1200000 in
/-- **Corollary `frozenallv4:kernel` (paper lines 9051–9080)** for the constructed family:
with `b = 1/128` and every fixed `0 < c < 1/128`, for every fixed `ν` with
`1 < ν⁻¹ < 1 + ε_*`, there exist polynomial constants `K_pt > 0`, `D_pt : ℕ`, `β₀`, and
`K_q : ℕ → ℝ` (`K_q q > 0`) such that for all `β ≥ β₀`, the reduced resolvent `R_Q` of
`frozenallv4_strip_family` has a Bochner-integrable inverse Fourier transform `K_Q` satisfying:
1. `∫ e^{-iωt} K_Q(t) dt = R_Q(iω)` for every `ω : ℝ`;
2. (`frozenallv4:kernel-point`) `|t| e^{(1/128) a |t|} ‖K_Q(t)‖ ≤ K_pt (a + 1)^{D_pt}` for `t ≠ 0`;
3. (`frozenallv4:kernel-L1`) for every `q : ℕ`,
   `∫ |t|^q e^{c a |t|} ‖K_Q(t)‖ dt ≤ (K_q q * (a + 1)^{D_pt}) * a^{-q}`. -/
theorem frozenallv4_kernel_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν c : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star → 0 < c → c < 1 / 128 →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ K_pt : ℝ, ∃ D_pt : ℕ, ∃ K_q : ℕ → ℝ, ∃ β₀ : ℝ,
          0 < K_pt ∧ (∀ q, 0 < K_q q) ∧
          ∀ β ≥ β₀,
            ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
              (R : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
                (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))
              (K_Q : ℝ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
                (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))),
              let a := (mZero K K' β ν).2.2.2.1
              let hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
              let L := coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0)
              let R_Q := reducedRes R (a / 32)
              P.E = profE K K' β ν (mZero K K' β ν) ∧
              P.μ = mMu K ν a (mZero K K' β ν).2.2.1 ∧
              (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
                asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
              IsResolventOn L (nonEig L) R ∧
              Integrable K_Q ∧
              (∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • K_Q t =
                R_Q ((ω : ℂ) * I)) ∧
              (∀ t : ℝ, t ≠ 0 →
                |t| * Real.exp ((1 / 128 : ℝ) * a * |t|) * ‖K_Q t‖ ≤ K_pt * (a + 1) ^ D_pt) ∧
              (∀ q : ℕ,
                Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_Q t‖) ∧
                ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_Q t‖ ≤
                  (K_q q * (a + 1) ^ D_pt) * a ^ (-(q : ℤ))) := by
  obtain ⟨C_dyad, hC_dyad, hband_inv⟩ := Dyadic.band_inversion
  obtain ⟨ε_star, hε_star, hstrip_all⟩ := frozenallv4_strip_family hF
  refine ⟨ε_star, hε_star, fun {ν c} hL1 hL2 hc0 hcb => ?_⟩
  obtain ⟨hν1, hν2, KN, DN, β₀, hKN, hstrip⟩ := hstrip_all hL1 hL2
  set b : ℝ := 1 / 128
  have hbc_pos : 0 < b - c := sub_pos.mpr hcb
  set K_pt : ℝ := C_dyad * (32 * KN ^ 2)
  set D_pt : ℕ := 2 * DN
  set K_q : ℕ → ℝ := fun q => C_dyad * ((q.factorial : ℝ) / (b - c) ^ q) * (32 * KN ^ 2)
  refine ⟨hν1, hν2, K_pt, D_pt, K_q, β₀, by positivity,
    fun q => by simp only [K_q]; positivity, fun β hβ => ?_⟩
  obtain ⟨ha, P, R, ha1, hPE, hPμ, hPF, HR, _, _, _, hRQ_diff, hRQ_bd, _⟩ := hstrip β hβ
  let a := (mZero K K' β ν).2.2.2.1
  let R_Q := reducedRes R (a / 32)
  let N : ℝ := KN * (a + 1) ^ DN
  have hN1 : 1 ≤ N := by
    have h1 : 1 ≤ (a + 1) ^ DN := one_le_pow₀ (by linarith only [ha1])
    nlinarith only [hKN, h1]
  have hN0 : 0 < N := by linarith only [hN1]
  -- Dyadic band parameters `B_j = 2 N R_j^{-3/4}`, `L_j = R_j^{3/4} / (4 N)`
  let B_fn : ℕ → ℝ := fun j => 2 * N * (Dyadic.rad a j) ^ (-(3 / 4 : ℝ))
  let L_fn : ℕ → ℝ := fun j => (Dyadic.rad a j) ^ (3 / 4 : ℝ) / (4 * N)
  have hrad_ge1 : ∀ j, 1 ≤ Dyadic.rad a j := fun j => by
    unfold Dyadic.rad
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    nlinarith only [h1, ha1]
  have hB_nn : ∀ j, 0 ≤ B_fn j := fun j => by
    simp only [B_fn]; have := Dyadic.rad_pos ha j; positivity
  have hL_pos : ∀ j, 0 < L_fn j := fun j => by
    simp only [L_fn]; have := Dyadic.rad_pos ha j; positivity
  have hL_le : ∀ j, L_fn j ≤ Dyadic.rad a j := fun j => by
    simp only [L_fn]
    have hRp : 0 < Dyadic.rad a j := Dyadic.rad_pos ha j
    have h1 : (Dyadic.rad a j) ^ (3 / 4 : ℝ) ≤ Dyadic.rad a j :=
      rpow_three_fourths_le_self (hrad_ge1 j)
    have h2 : 1 ≤ 4 * N := by linarith only [hN1]
    exact (div_le_self (Real.rpow_nonneg hRp.le _) h2).trans h1
  -- Compute `bandWeight a B_fn L_fn j = 8 N² a^{-1/2} (2^{-1/2})^j`
  have hbw_eq : ∀ j, Dyadic.bandWeight a B_fn L_fn j =
      (8 * N ^ 2 * a ^ (-(1 / 2 : ℝ))) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := fun j => by
    unfold Dyadic.bandWeight
    simp only [B_fn, L_fn]
    have hRp : 0 < Dyadic.rad a j := Dyadic.rad_pos ha j
    have hcomb : (Dyadic.rad a j) ^ (-(3 / 4 : ℝ)) * Dyadic.rad a j /
        (Dyadic.rad a j) ^ (3 / 4 : ℝ) = (Dyadic.rad a j) ^ (-(1 / 2 : ℝ)) := by
      calc (Dyadic.rad a j) ^ (-(3 / 4 : ℝ)) * Dyadic.rad a j / (Dyadic.rad a j) ^ (3 / 4 : ℝ)
          = (Dyadic.rad a j) ^ (-(3 / 4 : ℝ)) * (Dyadic.rad a j) ^ (1 : ℝ) *
              (Dyadic.rad a j) ^ (-(3 / 4 : ℝ)) := by
            rw [Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg hRp.le]
        _ = (Dyadic.rad a j) ^ (-(3 / 4 : ℝ) + 1 + -(3 / 4 : ℝ)) := by
            rw [← Real.rpow_add hRp, ← Real.rpow_add hRp]
        _ = (Dyadic.rad a j) ^ (-(1 / 2 : ℝ)) := by congr 1; norm_num
    have hrad_split : (Dyadic.rad a j) ^ (-(1 / 2 : ℝ)) =
        a ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
      unfold Dyadic.rad
      rw [Real.mul_rpow (by positivity) ha.le, mul_comm,
        ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) j,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2; ring
    calc 2 * N * (Dyadic.rad a j) ^ (-(3 / 4 : ℝ)) *
          (Dyadic.rad a j / ((Dyadic.rad a j) ^ (3 / 4 : ℝ) / (4 * N)))
        = (8 * N ^ 2) * ((Dyadic.rad a j) ^ (-(3 / 4 : ℝ)) * Dyadic.rad a j /
            (Dyadic.rad a j) ^ (3 / 4 : ℝ)) := by
          field_simp [hN0.ne', (Real.rpow_pos_of_pos hRp _).ne']; ring
      _ = (8 * N ^ 2) * (Dyadic.rad a j) ^ (-(1 / 2 : ℝ)) := by rw [hcomb]
      _ = (8 * N ^ 2 * a ^ (-(1 / 2 : ℝ))) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
          rw [hrad_split]; ring
  obtain ⟨hgeom_sum, hgeom_tsum⟩ := summable_and_tsum_inv_sqrt_two
  have hW_summ : Summable (Dyadic.bandWeight a B_fn L_fn) := by
    have hfun : Dyadic.bandWeight a B_fn L_fn =
        fun j => (8 * N ^ 2 * a ^ (-(1 / 2 : ℝ))) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j :=
      funext hbw_eq
    rw [hfun]
    exact hgeom_sum.mul_left _
  have hW_tsum_le : ∑' j, Dyadic.bandWeight a B_fn L_fn j ≤ 32 * N ^ 2 := by
    have hfun : Dyadic.bandWeight a B_fn L_fn =
        fun j => (8 * N ^ 2 * a ^ (-(1 / 2 : ℝ))) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j :=
      funext hbw_eq
    rw [hfun, tsum_mul_left]
    have ha_neg : a ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
    calc (8 * N ^ 2 * a ^ (-(1 / 2 : ℝ))) * ∑' j, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j
        ≤ (8 * N ^ 2 * 1) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha_neg (by positivity)) hgeom_tsum
            (tsum_nonneg fun j => by positivity) (by positivity)
      _ = 32 * N ^ 2 := by ring
  -- Verify strip boundedness and boundary band bounds
  have hU_sub : ∀ z : ℂ, |z.re| ≤ b * a → z ∈ {z : ℂ | |z.re| < a / 64} := fun z hz => by
    simp only [Set.mem_ofPred_eq, b] at hz ⊢; linarith only [hz, ha]
  have hBd_strip : ∀ z : ℂ, |z.re| ≤ b * a → ‖R_Q z‖ ≤ N := fun z hz => by
    have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
    have hσ_mem : z.re ∈ Icc (-(a / 128)) (a / 128) := by
      have := abs_le.mp hz; simp only [b] at this; exact ⟨by linarith, by linarith⟩
    have h1 := (hRQ_bd z.re hσ_mem z.im).1
    rw [← hz_eq] at h1
    have h2 : (a + |z.im|) ^ (-(3 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [ha1, abs_nonneg z.im]) (by norm_num)
    exact h1.trans (mul_le_of_le_one_right hN0.le h2)
  have hband_cond : ∀ σ ∈ ({-(b * a), b * a} : Set ℝ), ∀ j : ℕ, ∀ ω ∈ Dyadic.band a j,
      ‖R_Q ((σ : ℂ) + (ω : ℂ) * I)‖ ≤ B_fn j ∧
      ‖deriv R_Q ((σ : ℂ) + (ω : ℂ) * I)‖ ≤ B_fn j / L_fn j ∧
      ‖deriv (deriv R_Q) ((σ : ℂ) + (ω : ℂ) * I)‖ ≤ B_fn j / L_fn j ^ 2 := by
    intro σ hσ j ω hω
    have hσ_mem : σ ∈ Icc (-(a / 128)) (a / 128) := by
      rcases hσ with rfl | rfl <;> simp only [b, mem_Icc] <;> constructor <;> linarith only [ha]
    obtain ⟨h0, h1, h2, -, -⟩ := hRQ_bd σ hσ_mem ω
    have hRp : 0 < Dyadic.rad a j := Dyadic.rad_pos ha j
    have haω_ge : Dyadic.rad a j / 2 ≤ a + |ω| := by
      cases j with
      | zero => simp only [Dyadic.rad_zero]; linarith only [ha, abs_nonneg ω]
      | succ k =>
        have hk : Dyadic.rad a k ≤ |ω| := hω.1
        rw [Dyadic.rad_succ]
        linarith only [hk, ha]
    have hpow_le : ∀ p : ℝ, 0 < p → (a + |ω|) ^ (-p) ≤ (2 : ℝ) ^ p * (Dyadic.rad a j) ^ (-p) := by
      intro p hp
      have h1 : (a + |ω|) ^ (-p) ≤ (Dyadic.rad a j / 2) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) haω_ge (by linarith)
      have h2 : (Dyadic.rad a j / 2) ^ (-p) = (2 : ℝ) ^ p * (Dyadic.rad a j) ^ (-p) := by
        rw [div_eq_mul_inv, Real.mul_rpow hRp.le (by norm_num : (0 : ℝ) ≤ 2⁻¹),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          inv_inv, mul_comm]
      linarith only [h1, h2]
    refine ⟨?_, ?_, ?_⟩
    · have hp := hpow_le (3 / 4) (by norm_num)
      have h2p : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := rpow_three_fourths_le_self (by norm_num)
      calc ‖R_Q ((σ : ℂ) + (ω : ℂ) * I)‖
          ≤ N * ((2 : ℝ) ^ (3 / 4 : ℝ) * (Dyadic.rad a j) ^ (-(3 / 4 : ℝ))) :=
            h0.trans (mul_le_mul_of_nonneg_left hp hN0.le)
        _ ≤ N * (2 * (Dyadic.rad a j) ^ (-(3 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2p (by positivity)) hN0.le
        _ = B_fn j := by simp only [B_fn]; ring
    · have hp := hpow_le (6 / 4) (by norm_num)
      have h2p : (2 : ℝ) ^ (6 / 4 : ℝ) ≤ 8 := by
        calc (2 : ℝ) ^ (6 / 4 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 8 := by norm_num
      have hBL : B_fn j / L_fn j = 8 * N ^ 2 * (Dyadic.rad a j) ^ (-(6 / 4 : ℝ)) := by
        simp only [B_fn, L_fn]
        have heq : (Dyadic.rad a j) ^ (-(3 / 4 : ℝ)) / (Dyadic.rad a j) ^ (3 / 4 : ℝ) =
            (Dyadic.rad a j) ^ (-(6 / 4 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hRp.le, ← Real.rpow_add hRp]; congr 1; norm_num
        calc 2 * N * (Dyadic.rad a j) ^ (-(3 / 4 : ℝ)) /
              ((Dyadic.rad a j) ^ (3 / 4 : ℝ) / (4 * N))
            = 8 * N ^ 2 * ((Dyadic.rad a j) ^ (-(3 / 4 : ℝ)) / (Dyadic.rad a j) ^ (3 / 4 : ℝ)) := by
              field_simp [hN0.ne', (Real.rpow_pos_of_pos hRp _).ne']; ring
          _ = _ := by rw [heq]
      rw [hBL]
      calc ‖deriv R_Q ((σ : ℂ) + (ω : ℂ) * I)‖
          ≤ N ^ 2 * ((2 : ℝ) ^ (6 / 4 : ℝ) * (Dyadic.rad a j) ^ (-(6 / 4 : ℝ))) :=
            h1.trans (mul_le_mul_of_nonneg_left hp (by positivity))
        _ ≤ N ^ 2 * (8 * (Dyadic.rad a j) ^ (-(6 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2p (by positivity)) (by positivity)
        _ = 8 * N ^ 2 * (Dyadic.rad a j) ^ (-(6 / 4 : ℝ)) := by ring
    · have hp := hpow_le (9 / 4) (by norm_num)
      have h2p : (2 : ℝ) ^ (9 / 4 : ℝ) ≤ 16 := by
        calc (2 : ℝ) ^ (9 / 4 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 16 := by norm_num
      have hBL2 : B_fn j / L_fn j ^ 2 = 32 * N ^ 3 * (Dyadic.rad a j) ^ (-(9 / 4 : ℝ)) := by
        simp only [B_fn, L_fn]
        have hsq : ((Dyadic.rad a j) ^ (3 / 4 : ℝ)) ^ 2 = (Dyadic.rad a j) ^ (6 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hRp.le]; congr 1; norm_num
        have heq : (Dyadic.rad a j) ^ (-(3 / 4 : ℝ)) / (Dyadic.rad a j) ^ (6 / 4 : ℝ) =
            (Dyadic.rad a j) ^ (-(9 / 4 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hRp.le, ← Real.rpow_add hRp]; congr 1; norm_num
        calc 2 * N * (Dyadic.rad a j) ^ (-(3 / 4 : ℝ)) /
              ((Dyadic.rad a j) ^ (3 / 4 : ℝ) / (4 * N)) ^ 2
            = 32 * N ^ 3 * ((Dyadic.rad a j) ^ (-(3 / 4 : ℝ)) /
                ((Dyadic.rad a j) ^ (3 / 4 : ℝ)) ^ 2) := by
              field_simp [hN0.ne', (Real.rpow_pos_of_pos hRp _).ne']; ring
          _ = _ := by rw [hsq, heq]
      rw [hBL2]
      calc ‖deriv (deriv R_Q) ((σ : ℂ) + (ω : ℂ) * I)‖
          ≤ 2 * N ^ 3 * ((2 : ℝ) ^ (9 / 4 : ℝ) * (Dyadic.rad a j) ^ (-(9 / 4 : ℝ))) :=
            h2.trans (mul_le_mul_of_nonneg_left hp (by positivity))
        _ ≤ 2 * N ^ 3 * (16 * (Dyadic.rad a j) ^ (-(9 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2p (by positivity)) (by positivity)
        _ = 32 * N ^ 3 * (Dyadic.rad a j) ^ (-(9 / 4 : ℝ)) := by ring
  obtain ⟨K_Q, hK_int, hK_ft, hK_pt, _, _, hK_mom⟩ := hband_inv
    (a := a) (b := b) (c := c) (Bd := N) (B := B_fn) (L := L_fn) (M := R_Q)
    (U := {z : ℂ | |z.re| < a / 64})
    ha hc0 hcb hB_nn hL_pos hL_le hW_summ (isOpen_vstrip (a / 64)) hU_sub hRQ_diff hBd_strip
    hband_cond
  have hN2_eq : 32 * N ^ 2 = 32 * KN ^ 2 * (a + 1) ^ D_pt := by
    simp only [N, D_pt, mul_pow, ← pow_mul, mul_comm DN 2]; ring
  refine ⟨ha, P, R, K_Q, hPE, hPμ, hPF, HR, hK_int, hK_ft, ?_, ?_⟩
  · intro t ht
    calc |t| * Real.exp ((1 / 128 : ℝ) * a * |t|) * ‖K_Q t‖
        ≤ C_dyad * ∑' j, Dyadic.bandWeight a B_fn L_fn j := hK_pt t ht
      _ ≤ C_dyad * (32 * N ^ 2) := mul_le_mul_of_nonneg_left hW_tsum_le hC_dyad.le
      _ = K_pt * (a + 1) ^ D_pt := by simp only [K_pt, hN2_eq]; ring
  · intro q
    obtain ⟨hm_int, hm_le⟩ := hK_mom q
    refine ⟨hm_int, ?_⟩
    have hpow_z : ((q.factorial : ℝ) / ((b - c) * a) ^ q) =
        ((q.factorial : ℝ) / (b - c) ^ q) * a ^ (-(q : ℤ)) := by
      rw [mul_pow, zpow_neg, zpow_natCast, div_mul_eq_div_div, div_eq_mul_inv]
    calc ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_Q t‖
        ≤ C_dyad * ((q.factorial : ℝ) / ((b - c) * a) ^ q) *
            ∑' j, Dyadic.bandWeight a B_fn L_fn j := hm_le
      _ ≤ C_dyad * ((q.factorial : ℝ) / ((b - c) * a) ^ q) * (32 * N ^ 2) :=
          mul_le_mul_of_nonneg_left hW_tsum_le (by positivity)
      _ = (K_q q * (a + 1) ^ D_pt) * a ^ (-(q : ℤ)) := by
          rw [hpow_z, hN2_eq]; simp only [K_q]; ring

end FrozenAllKernel

end ThermoBlowup.SpecChain
