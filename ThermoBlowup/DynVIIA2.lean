/-
Copyright (c) 2026. All rights reserved.

# Track EVIIA (Part 2): `#27 fimiv7:pinderivative`, `#28 fimiv7:projected`, `#39 fimiv7:unstableODE`

This file proves:
* **#27 Lemma `fimiv7:pinderivative`** (`fimiv7_pinderivative_proved`): **unconditional** proof of
  `fimiv7_pinderivative_statement' ν wPin` from `Wave2.pinparamv4_row_C1_family`, `ColdDepthFacts`,
  and `FimiPin.pin_quotient_deriv` / `pin_quotient_bound` (zero cross-track hypotheses, zero `Need.*`).
* **Unconditional spectral helpers**:
  - `fiveMode_psi_star`, `fiveMode_psi_ofReal_im_zero`, `fiveMode_PsiAug_ofReal_im_zero`: realness of
    eigenrows `S.psi i` and augmented rows `S.PsiAug j` on real vectors (from `LpStar.coupledOp_star`).
  - `fiveMode_psiFn_phi`: exact real biorthogonality `S.psiFn i (S.phiU j) (S.phiV j) = δ_{ij}`.
  - `fiveMode_reducedRes_eq`: exact reduced resolvent identities `(D.linOp - λ_j) S_j g = -(g - Π_j g)`
    and `S.psi j (S.reducedRes j g) = 0` (from `RieszProj.redInv_T` and `rieszP_mul_redInv` via shift).
* **#28 Lemma `fimiv7:projected`** (`fimiv7_projected_of`): proved from `cutresv6_identity_statement'`
  (Track EVI) and literal `Need.mode_classical_C1 PF` (`ampparamv4:domain` + `centralgraphv4:rows`
  + `pinmodesv4:theorem`, uncounted Parts III–IV).
* **#39 Proposition `fimiv7:unstableODE`** (`fimiv7_unstableODE_of`): chains `fimiv7_projected_of`,
  `fimiv7_spectral_proved`, `fiveMode_reducedRes_eq`, `fiveMode_psi_star`, and
  `Sectorial.representation_full_of_sectorial` (taking the `δ → 0⁺` limit on `[s₀ + δ, s]`),
  requiring only `cutresv6_identity_statement'` + `Need.mode_classical_C1` + `Need.aug_classical_duhamel`.
-/
import ThermoBlowup.DynVIIA1
import ThermoBlowup.Wave2_W14
import ThermoBlowup.FimiPin
import ThermoBlowup.ProjectedEvolution
import ThermoBlowup.LpStar

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff ComplexConjugate

namespace ThermoBlowup.Dyn.VIIA

/-! ### 1. #27 Lemma `fimiv7:pinderivative` (`fimiv7_pinderivative_statement'`) -/

/-- The derivative of a `C^∞` scalar function is `C^∞`. -/
lemma contDiff_infty_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

/-- Almost every point under `ouMeasure a` is strictly positive. -/
lemma ouMeasure_ae_pos (a : ℝ) : ∀ᵐ x ∂(ouMeasure a), 0 < x :=
  (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)

/-- A `C^∞` function vanishing for `|η| ≥ 1` has `deriv wPin η = 0` for `|η| ≥ 1` and obeys
the quadratic boundary vanishing bound `|wPin η| ≤ M₂ * (1 - |η|) ^ 2` for `|η| ≤ 1`. -/
lemma isPinWeight_quad_bound {wPin : ℝ → ℝ} (hw : IsPinWeight wPin) :
    (∀ η, 1 ≤ |η| → deriv wPin η = 0) ∧
    ∃ M₀ M₁ M₂ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ η, |wPin η| ≤ M₀) ∧
      (∀ η, |deriv wPin η| ≤ M₁) ∧
      (∀ η, |η| ≤ 1 → |wPin η| ≤ M₂ * (1 - |η|) ^ 2) := by
  have hcd : ContDiff ℝ ∞ wPin := hw.1
  have hsupp : ∀ η, 1 ≤ |η| → wPin η = 0 := hw.2.1
  have hcd1 : ContDiff ℝ ∞ (deriv wPin) := contDiff_infty_deriv hcd
  have hcd2 : ContDiff ℝ ∞ (deriv (deriv wPin)) := contDiff_infty_deriv hcd1
  have hω0 : Continuous wPin := hcd.continuous
  have hω1 : Continuous (deriv wPin) := hcd1.continuous
  have hω2 : Continuous (deriv (deriv wPin)) := hcd2.continuous
  have hd1_gt : ∀ η, 1 < |η| → deriv wPin η = 0 := by
    intro η hη
    have hopen : IsOpen {t : ℝ | 1 < |t|} := isOpen_lt continuous_const continuous_abs
    have hev : wPin =ᶠ[𝓝 η] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hη] with t ht
      exact hsupp t ht.le
    exact (hev.deriv_eq).trans (by simp)
  have hd1_ge : ∀ η, 1 ≤ |η| → deriv wPin η = 0 := by
    intro η hη
    rcases eq_or_lt_of_le hη with heq | hlt
    · rcases le_total 0 η with h0 | h0
      · have hη1 : η = 1 := by rw [abs_of_nonneg h0] at heq; exact heq.symm
        subst hη1
        have hseq : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
        have h1 : Tendsto (fun n : ℕ => deriv wPin (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 (deriv wPin 1)) :=
          hω1.continuousAt.tendsto.comp hseq
        have h2 : (fun n : ℕ => deriv wPin (1 + 1 / ((n : ℝ) + 1))) = fun _ => 0 := funext fun n => by
          apply hd1_gt
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          rw [abs_of_pos (by linarith)]; linarith
        rw [h2] at h1
        exact tendsto_nhds_unique h1 tendsto_const_nhds
      · have hη1 : η = -1 := by rw [abs_of_nonpos h0] at heq; linarith
        subst hη1
        have hseq : Tendsto (fun n : ℕ => -(1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (-1)) := by
          simpa using (tendsto_const_nhds (x := (-1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
        have h1 : Tendsto (fun n : ℕ => deriv wPin (-1 - 1 / ((n : ℝ) + 1))) atTop (𝓝 (deriv wPin (-1))) :=
          hω1.continuousAt.tendsto.comp hseq
        have h2 : (fun n : ℕ => deriv wPin (-1 - 1 / ((n : ℝ) + 1))) = fun _ => 0 := funext fun n => by
          apply hd1_gt
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          rw [abs_of_neg (by linarith)]; linarith
        rw [h2] at h1
        exact tendsto_nhds_unique h1 tendsto_const_nhds
    · exact hd1_gt η hlt
  -- Uniform bounds on the compact interval `Icc (-1) 1`
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hω0.continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hω1.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hω2.continuousOn
  set C₀ := max M₀ 0
  set C₁ := max M₁ 0
  set C₂ := max M₂ 0
  have hC₀_all : ∀ η, |wPin η| ≤ C₀ := fun η => by
    by_cases h : |η| ≤ 1
    · have hmem : η ∈ Icc (-1 : ℝ) 1 := abs_le.mp h
      exact le_trans (by simpa [Real.norm_eq_abs] using hM₀ η hmem) (le_max_left _ _)
    · rw [hsupp η (le_of_not_ge h), abs_zero]; exact le_max_right _ _
  have hC₁_all : ∀ η, |deriv wPin η| ≤ C₁ := fun η => by
    by_cases h : |η| ≤ 1
    · have hmem : η ∈ Icc (-1 : ℝ) 1 := abs_le.mp h
      exact le_trans (by simpa [Real.norm_eq_abs] using hM₁ η hmem) (le_max_left _ _)
    · rw [hd1_ge η (le_of_not_ge h), abs_zero]; exact le_max_right _ _
  have hC₂_Icc : ∀ η ∈ Icc (-1 : ℝ) 1, ‖deriv (deriv wPin) η‖ ≤ C₂ := fun η hη =>
    le_trans (hM₂ η hη) (le_max_left _ _)
  have hquad : ∀ η, |η| ≤ 1 → |wPin η| ≤ C₂ * (1 - |η|) ^ 2 := by
    intro η hη
    rcases le_total 0 η with h0 | h0
    · rw [abs_of_nonneg h0] at hη ⊢
      have hderiv_le : ∀ t ∈ Icc η 1, ‖deriv wPin t‖ ≤ C₂ * (1 - η) := by
        intro t ht
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := deriv wPin) (f' := deriv (deriv wPin)) (s := Icc (-1 : ℝ) 1) (C := C₂)
          (fun x _ => (hcd1.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)
          hC₂_Icc (convex_Icc (-1) 1) ⟨by linarith [ht.1], ht.2⟩ ⟨by norm_num, le_rfl⟩
        rw [hd1_ge 1 (by norm_num), zero_sub, norm_neg] at hmvt
        have hdist : ‖(1 : ℝ) - t‖ ≤ 1 - η := by
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
        exact hmvt.trans (mul_le_mul_of_nonneg_left hdist (le_max_right _ _))
      have hmvt0 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := wPin) (f' := deriv wPin) (s := Icc η 1) (C := C₂ * (1 - η))
        (fun x _ => (hcd.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)
        hderiv_le (convex_Icc η 1) ⟨le_rfl, hη⟩ ⟨hη, le_rfl⟩
      rw [hsupp 1 (by norm_num), zero_sub, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ 1 - η)] at hmvt0
      linarith [show C₂ * (1 - η) * (1 - η) = C₂ * (1 - η) ^ 2 by ring]
    · rw [abs_of_nonpos h0] at hη ⊢
      have hderiv_le : ∀ t ∈ Icc (-1 : ℝ) η, ‖deriv wPin t‖ ≤ C₂ * (1 + η) := by
        intro t ht
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := deriv wPin) (f' := deriv (deriv wPin)) (s := Icc (-1 : ℝ) 1) (C := C₂)
          (fun x _ => (hcd1.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)
          hC₂_Icc (convex_Icc (-1) 1) ⟨le_rfl, by norm_num⟩ ⟨ht.1, by linarith [ht.2]⟩
        rw [hd1_ge (-1) (by norm_num), sub_zero] at hmvt
        have hdist : ‖t - (-1 : ℝ)‖ ≤ 1 + η := by
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
        exact hmvt.trans (mul_le_mul_of_nonneg_left hdist (le_max_right _ _))
      have hmvt0 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := wPin) (f' := deriv wPin) (s := Icc (-1 : ℝ) η) (C := C₂ * (1 + η))
        (fun x _ => (hcd.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)
        hderiv_le (convex_Icc (-1) η) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
      rw [hsupp (-1) (by norm_num), sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ η - -1)] at hmvt0
      have hsq : C₂ * (1 + η) * (η - -1) = C₂ * (1 - -η) ^ 2 := by ring
      linarith
  exact ⟨hd1_ge, C₀, C₁, C₂, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    hC₀_all, hC₁_all, hquad⟩

/-- Helper: if `F` is integrable on `ball β r` and `|wPin(η)| ≤ M₂ (1 - |η|)^2` for `|η| ≤ 1`,
then the tail integral over `Ioi xR` (outside `{|etaCoord P x| ≤ 1}`) has derivative `0` at `β`. -/
private lemma pin_tail_hasDerivAt_zero_right {wPin Pfn Uv : ℝ → ℝ} {β P' M₂ : ℝ}
    (hω : Continuous wPin) (hsupp : ∀ η, 1 ≤ |η| → wPin η = 0)
    (hM₂ : 0 ≤ M₂) (hquad : ∀ η, |η| ≤ 1 → |wPin η| ≤ M₂ * (1 - |η|) ^ 2)
    (hP_pos : 2 * (1 + |innerC0|) < Pfn β)
    (hPd : HasDerivAt Pfn P' β)
    {r : ℝ} (hr : 0 < r)
    (hP_cont : ContinuousOn Pfn (ball β r))
    (hP_lo : ∀ β' ∈ ball β r, Pfn β / 2 ≤ Pfn β')
    (hP_lip : ∀ β' ∈ ball β r, |Pfn β' - Pfn β| ≤ (|P'| + 1) * |β' - β|)
    (hint : ∀ β' ∈ ball β r, IntegrableOn (fun x => wPin (etaCoord (Pfn β') x) * Uv x) (Ioi 0)) :
    let xR := 1 + (1 - innerC0) / Pfn β
    HasDerivAt (fun β' => ∫ x in Ioi xR, wPin (etaCoord (Pfn β') x) * Uv x) 0 β := by
  intro xR
  have hP0 : 0 < Pfn β := by linarith [abs_nonneg innerC0]
  have hxR_pos : 0 < xR := by
    have h1 : |1 - innerC0| ≤ 1 + |innerC0| := by
      calc |1 - innerC0| ≤ |1| + |innerC0| := abs_sub 1 innerC0
        _ = 1 + |innerC0| := by simp
    have h2 : |(1 - innerC0) / Pfn β| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hP0, div_le_div_iff₀ hP0 two_pos]; linarith
    linarith [(abs_le.mp h2).1]
  have hetaR_at : etaCoord (Pfn β) xR = 1 := by
    unfold etaCoord; dsimp only [xR]; field_simp [hP0.ne']; ring
  -- At `β' = β`, the integral is `0` since `etaCoord (Pfn β) x > 1` on `Ioi xR`
  have hzero_at : (∫ x in Ioi xR, wPin (etaCoord (Pfn β) x) * Uv x) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hgt : 1 < etaCoord (Pfn β) x := by
      unfold etaCoord
      have h1 : xR - 1 < x - 1 := sub_lt_sub_right (mem_Ioi.mp hx) 1
      have h2 := mul_lt_mul_of_pos_left h1 hP0
      have h3 : innerC0 + Pfn β * (xR - 1) = 1 := hetaR_at
      linarith
    rw [hsupp _ (le_trans hgt.le (le_abs_self _)), zero_mul]
  -- Case split: either the integrand vanishes identically on `ball β r × Ioi xR`, or IVT gives local integrability of `Uv`
  by_cases htriv : ∀ β' ∈ ball β r, ∀ x ∈ Ioi xR, wPin (etaCoord (Pfn β') x) = 0
  · have hev : (fun β' => ∫ x in Ioi xR, wPin (etaCoord (Pfn β') x) * Uv x) =ᶠ[𝓝 β] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds β hr] with β' hβ'
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [htriv β' hβ' x hx, zero_mul]
    exact (hasDerivAt_const β (0 : ℝ)).congr_of_eventuallyEq hev
  · push Not at htriv
    obtain ⟨β₁, hβ₁, x₁, hx₁, hw₁⟩ := htriv
    have hP₁_pos : 0 < Pfn β₁ := lt_of_lt_of_le (half_pos hP0) (hP_lo β₁ hβ₁)
    have hη₁_abs : |etaCoord (Pfn β₁) x₁| < 1 := by
      by_contra hge
      exact hw₁ (hsupp _ (not_lt.mp hge))
    set η₀ := etaCoord (Pfn β₁) x₁
    have hηR₁_lt : etaCoord (Pfn β₁) xR < η₀ := by
      dsimp only [η₀]; unfold etaCoord
      have : xR - 1 < x₁ - 1 := sub_lt_sub_right (mem_Ioi.mp hx₁) 1
      linarith [mul_lt_mul_of_pos_left this hP₁_pos]
    have hη₀_lt1 : η₀ < 1 := (abs_lt.mp hη₁_abs).2
    -- Apply IVT to `t ↦ etaCoord (Pfn t) xR` between `β₁` and `β` to hit `η₀`
    have huIcc_sub : uIcc β₁ β ⊆ ball β r := fun t ht => by
      rw [mem_ball, Real.dist_eq] at hβ₁ ⊢
      rcases mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [abs_lt] at hβ₁ ⊢ <;> constructor <;> linarith
    have hcont_η : ContinuousOn (fun t => etaCoord (Pfn t) xR) (uIcc β₁ β) :=
      continuousOn_const.add ((hP_cont.mono huIcc_sub).mul continuousOn_const)
    have hmem_Icc : η₀ ∈ Icc (etaCoord (Pfn β₁) xR) (etaCoord (Pfn β) xR) := by
      rw [hetaR_at]; exact ⟨hηR₁_lt.le, hη₀_lt1.le⟩
    obtain ⟨β₂, hβ₂_uIcc, hβ₂_eq⟩ := intermediate_value_uIcc hcont_η (Icc_subset_uIcc hmem_Icc)
    dsimp only at hβ₂_eq
    have hβ₂ : β₂ ∈ ball β r := huIcc_sub hβ₂_uIcc
    -- Since `wPin η₀ ≠ 0`, `|wPin (etaCoord (Pfn β₂) x)| ≥ c > 0` on `Ioo xR (xR + δ)`
    have hc_pos : 0 < |wPin η₀| / 2 := half_pos (abs_pos.mpr hw₁)
    have hcont_x : Continuous (fun x => wPin (etaCoord (Pfn β₂) x)) :=
      hω.comp (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont_x.continuousAt (|wPin η₀| / 2) hc_pos
    -- Hence `Uv` is integrable on `Ioo xR (xR + δ)`
    have hUv_int : IntegrableOn Uv (Ioo xR (xR + δ)) := by
      have hprod_int : IntegrableOn (fun x => wPin (etaCoord (Pfn β₂) x) * Uv x) (Ioo xR (xR + δ)) :=
        (hint β₂ hβ₂).mono_set fun x (hx : x ∈ Ioo xR (xR + δ)) => lt_trans hxR_pos hx.1
      have hinv_cont : ContinuousOn (fun x => (wPin (etaCoord (Pfn β₂) x))⁻¹) (Ioo xR (xR + δ)) := by
        refine hcont_x.continuousOn.inv₀ fun x hx => ?_
        have hdist : dist x xR < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]; linarith [hx.2]
        have hfn := hδ_ball hdist
        rw [hβ₂_eq, Real.dist_eq] at hfn
        have hge : |wPin η₀| / 2 ≤ |wPin (etaCoord (Pfn β₂) x)| := by
          have := abs_sub_abs_le_abs_sub (wPin η₀) (wPin (etaCoord (Pfn β₂) x))
          rw [abs_sub_comm] at this
          linarith
        exact abs_pos.mp (lt_of_lt_of_le hc_pos hge)
      have hbd : ∀ x ∈ Ioo xR (xR + δ), ‖(wPin (etaCoord (Pfn β₂) x))⁻¹‖ ≤ (|wPin η₀| / 2)⁻¹ := by
        intro x hx
        have hdist : dist x xR < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]; linarith [hx.2]
        have hfn := hδ_ball hdist
        rw [hβ₂_eq, Real.dist_eq] at hfn
        have hge : |wPin η₀| / 2 ≤ |wPin (etaCoord (Pfn β₂) x)| := by
          have := abs_sub_abs_le_abs_sub (wPin η₀) (wPin (etaCoord (Pfn β₂) x))
          rw [abs_sub_comm] at this
          linarith
        rw [Real.norm_eq_abs, abs_inv]
        exact inv_anti₀ hc_pos hge
      have hmul : IntegrableOn (fun x => (wPin (etaCoord (Pfn β₂) x))⁻¹ *
          (wPin (etaCoord (Pfn β₂) x) * Uv x)) (Ioo xR (xR + δ)) := by
        refine hprod_int.bdd_mul (c := (|wPin η₀| / 2)⁻¹)
          (hinv_cont.aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact hbd x hx
      refine hmul.congr_fun (fun x hx => ?_) measurableSet_Ioo
      have hdist : dist x xR < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]; linarith [hx.2]
      have hfn := hδ_ball hdist
      rw [hβ₂_eq, Real.dist_eq] at hfn
      have hne : wPin (etaCoord (Pfn β₂) x) ≠ 0 := by
        have := abs_sub_abs_le_abs_sub (wPin η₀) (wPin (etaCoord (Pfn β₂) x))
        rw [abs_sub_comm] at this
        exact abs_pos.mp (by linarith)
      field_simp [hne]
    -- Shrink `r' ≤ r` so that for `β' ∈ ball β r'`, `etaCoord (Pfn β') (xR + δ) ≥ 1` and `C₁ |β' - β| ≤ 1/2`
    set C₁ := (|P'| + 1) * (2 * (1 + |innerC0|) / Pfn β)
    have hC₁_pos : 0 < C₁ := by positivity
    have heta_δ_gt : 1 < etaCoord (Pfn β) (xR + δ) := by
      unfold etaCoord
      have : innerC0 + Pfn β * (xR - 1) = 1 := hetaR_at
      nlinarith
    have hcont_δ : ContinuousAt (fun t => etaCoord (Pfn t) (xR + δ)) β :=
      continuousAt_const.add (hPd.continuousAt.mul continuousAt_const)
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hcont_δ
      ((etaCoord (Pfn β) (xR + δ) - 1) / 2) (by linarith)
    set r' := min (min r r₁) (1 / (2 * C₁))
    have hr'_pos : 0 < r' := lt_min (lt_min hr hr₁_pos) (by positivity)
    set I_uv := ∫ x in Ioo xR (xR + δ), |Uv x|
    have hI_uv_nn : 0 ≤ I_uv := setIntegral_nonneg measurableSet_Ioo fun _ _ => abs_nonneg _
    -- Prove quadratic bound `|∫_{Ioi xR} wPin(η(β', x)) Uv x| ≤ M₂ * C₁^2 * I_uv * |β' - β|^2` on `ball β r'`
    have hO2 : ∀ β' ∈ ball β r',
        |(∫ x in Ioi xR, wPin (etaCoord (Pfn β') x) * Uv x) - 0| ≤
          (M₂ * C₁ ^ 2 * I_uv) * |β' - β| ^ 2 := by
      intro β' hβ'
      have hβ'_r : β' ∈ ball β r := (lt_of_lt_of_le (mem_ball.mp hβ')
        (le_trans (min_le_left _ _) (min_le_left _ _)))
      have hβ'_r1 : dist β' β < r₁ := lt_of_lt_of_le (mem_ball.mp hβ')
        (le_trans (min_le_left _ _) (min_le_right _ _))
      have hβ'_C1 : |β' - β| < 1 / (2 * C₁) := by
        rw [← Real.dist_eq]
        exact lt_of_lt_of_le (mem_ball.mp hβ') (min_le_right _ _)
      have hP'_pos : 0 < Pfn β' := lt_of_lt_of_le (half_pos hP0) (hP_lo β' hβ'_r)
      have heta_δ' : 1 ≤ etaCoord (Pfn β') (xR + δ) := by
        have h1 := hr₁ hβ'_r1
        rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).1]
      -- Outside `Ioo xR (xR + δ)`, the integrand on `Ioi xR` vanishes
      have hsplit : (∫ x in Ioi xR, wPin (etaCoord (Pfn β') x) * Uv x) =
          ∫ x in Ioo xR (xR + δ), wPin (etaCoord (Pfn β') x) * Uv x := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
        congr 1; funext x
        by_cases hx : x ∈ Ioo xR (xR + δ)
        · simp [hx, mem_Ioi.mpr hx.1]
        · simp only [Set.indicator, hx, ↓reduceIte]
          split_ifs with hx'
          · have hge : xR + δ ≤ x := not_lt.mp fun hlt => hx ⟨hx', hlt⟩
            have heta_ge : 1 ≤ etaCoord (Pfn β') x := by
              unfold etaCoord at heta_δ' ⊢
              nlinarith
            rw [hsupp _ (le_trans heta_ge (le_abs_self _)), zero_mul]
          · rfl
      rw [sub_zero, hsplit]
      have hpt : ∀ x ∈ Ioo xR (xR + δ),
          |wPin (etaCoord (Pfn β') x) * Uv x| ≤ (M₂ * C₁ ^ 2 * |β' - β| ^ 2) * |Uv x| := by
        intro x hx
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        by_cases hη : |etaCoord (Pfn β') x| ≤ 1
        · have hx1_le : |x - 1| ≤ 2 * (1 + |innerC0|) / Pfn β := by
            have h1 : |Pfn β' * (x - 1)| ≤ 1 + |innerC0| := by
              have : Pfn β' * (x - 1) = etaCoord (Pfn β') x - innerC0 := by unfold etaCoord; ring
              rw [this]; exact (abs_sub _ _).trans (by linarith)
            rw [abs_mul, abs_of_pos hP'_pos] at h1
            have h2 : Pfn β / 2 * |x - 1| ≤ 1 + |innerC0| :=
              le_trans (mul_le_mul_of_nonneg_right (hP_lo β' hβ'_r) (abs_nonneg _)) h1
            rw [le_div_iff₀ hP0]; linarith
          have hdiff : |etaCoord (Pfn β') x - etaCoord (Pfn β) x| ≤ C₁ * |β' - β| := by
            have heq : etaCoord (Pfn β') x - etaCoord (Pfn β) x = (Pfn β' - Pfn β) * (x - 1) := by
              unfold etaCoord; ring
            rw [heq, abs_mul]
            calc |Pfn β' - Pfn β| * |x - 1|
                ≤ ((|P'| + 1) * |β' - β|) * (2 * (1 + |innerC0|) / Pfn β) :=
                  mul_le_mul (hP_lip β' hβ'_r) hx1_le (abs_nonneg _) (by positivity)
              _ = C₁ * |β' - β| := by dsimp only [C₁]; ring
          have hgt1 : 1 < etaCoord (Pfn β) x := by
            unfold etaCoord
            have : innerC0 + Pfn β * (xR - 1) = 1 := hetaR_at
            nlinarith [hx.1]
          have h1_sub : 1 - etaCoord (Pfn β') x ≤ C₁ * |β' - β| := by
            linarith [(abs_le.mp hdiff).1]
          have hpos_η : 0 ≤ etaCoord (Pfn β') x := by
            have : C₁ * |β' - β| < 1 / 2 := by
              calc C₁ * |β' - β| < C₁ * (1 / (2 * C₁)) := mul_lt_mul_of_pos_left hβ'_C1 hC₁_pos
                _ = 1 / 2 := by field_simp [hC₁_pos.ne']
            linarith
          have hq := hquad (etaCoord (Pfn β') x) hη
          rw [abs_of_nonneg hpos_η] at hq
          have hsq : (1 - etaCoord (Pfn β') x) ^ 2 ≤ (C₁ * |β' - β|) ^ 2 :=
            pow_le_pow_left₀ (by linarith [(abs_le.mp hη).2]) h1_sub 2
          calc |wPin (etaCoord (Pfn β') x)|
              ≤ M₂ * (1 - etaCoord (Pfn β') x) ^ 2 := hq
            _ ≤ M₂ * (C₁ * |β' - β|) ^ 2 := mul_le_mul_of_nonneg_left hsq hM₂
            _ = M₂ * C₁ ^ 2 * |β' - β| ^ 2 := by ring
        · rw [hsupp _ (le_of_not_ge hη), abs_zero]; positivity
      have hle_int : |∫ x in Ioo xR (xR + δ), wPin (etaCoord (Pfn β') x) * Uv x| ≤
          ∫ x in Ioo xR (xR + δ), (M₂ * C₁ ^ 2 * |β' - β| ^ 2) * |Uv x| := by
        calc |∫ x in Ioo xR (xR + δ), wPin (etaCoord (Pfn β') x) * Uv x|
            ≤ ∫ x in Ioo xR (xR + δ), |wPin (etaCoord (Pfn β') x) * Uv x| := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (f := fun x => wPin (etaCoord (Pfn β') x) * Uv x)
          _ ≤ ∫ x in Ioo xR (xR + δ), (M₂ * C₁ ^ 2 * |β' - β| ^ 2) * |Uv x| := by
              refine setIntegral_mono_on ?_ (hUv_int.abs.const_mul _) measurableSet_Ioo hpt
              exact ((hint β' hβ'_r).mono_set fun x (hx : x ∈ Ioo xR (xR + δ)) => lt_trans hxR_pos hx.1).norm
      rw [integral_const_mul] at hle_int
      linarith [show M₂ * C₁ ^ 2 * |β' - β| ^ 2 * I_uv = M₂ * C₁ ^ 2 * I_uv * |β' - β| ^ 2 by ring]
    -- Conclude `HasDerivAt ... 0 β` from `|R(β') - R(β)| ≤ K * |β' - β|^2`
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    set K := M₂ * C₁ ^ 2 * I_uv
    have hK_nn : 0 ≤ K := by positivity
    have hrad_pos : 0 < min r' (c / (K + 1)) := lt_min hr'_pos (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hrad_pos] with h hh
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hβ'_mem : β + h ∈ ball β r' := by
      rw [mem_ball, Real.dist_eq]; simpa using lt_of_lt_of_le hh (min_le_left _ _)
    have hle := hO2 (β + h) hβ'_mem
    rw [add_sub_cancel_left] at hle
    rw [hzero_at, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
    have hKh : K * |h| ≤ c := by
      have hh2 : |h| < c / (K + 1) := lt_of_lt_of_le hh (min_le_right _ _)
      have hK1 : 0 < K + 1 := by linarith
      have h1 : (K + 1) * |h| < c := (lt_div_iff₀' hK1).mp hh2
      nlinarith [abs_nonneg h]
    calc |∫ x in Ioi xR, wPin (etaCoord (Pfn (β + h)) x) * Uv x|
        ≤ K * |h| ^ 2 := by simpa [K] using hle
      _ = (K * |h|) * |h| := by ring
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hKh (abs_nonneg h)

/-- Symmetric helper for the left tail `Ioo 0 xL` outside `{|etaCoord P x| ≤ 1}`. -/
private lemma pin_tail_hasDerivAt_zero_left {wPin Pfn Uv : ℝ → ℝ} {β P' M₂ : ℝ}
    (hω : Continuous wPin) (hsupp : ∀ η, 1 ≤ |η| → wPin η = 0)
    (hM₂ : 0 ≤ M₂) (hquad : ∀ η, |η| ≤ 1 → |wPin η| ≤ M₂ * (1 - |η|) ^ 2)
    (hP_pos : 2 * (1 + |innerC0|) < Pfn β)
    (hPd : HasDerivAt Pfn P' β)
    {r : ℝ} (hr : 0 < r)
    (hP_cont : ContinuousOn Pfn (ball β r))
    (hP_lo : ∀ β' ∈ ball β r, Pfn β / 2 ≤ Pfn β')
    (hP_lip : ∀ β' ∈ ball β r, |Pfn β' - Pfn β| ≤ (|P'| + 1) * |β' - β|)
    (hint : ∀ β' ∈ ball β r, IntegrableOn (fun x => wPin (etaCoord (Pfn β') x) * Uv x) (Ioi 0)) :
    let xL := 1 + (-1 - innerC0) / Pfn β
    HasDerivAt (fun β' => ∫ x in Ioo 0 xL, wPin (etaCoord (Pfn β') x) * Uv x) 0 β := by
  intro xL
  have hP0 : 0 < Pfn β := by linarith [abs_nonneg innerC0]
  have hxL_pos : 1 / 2 ≤ xL := by
    have h1 : |-1 - innerC0| ≤ 1 + |innerC0| := by
      have : -1 - innerC0 = -(1 + innerC0) := by ring
      rw [this, abs_neg]
      calc |1 + innerC0| ≤ |1| + |innerC0| := abs_add_le 1 innerC0
        _ = 1 + |innerC0| := by simp
    have h2 : |(-1 - innerC0) / Pfn β| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hP0, div_le_div_iff₀ hP0 two_pos]; linarith
    linarith [(abs_le.mp h2).1]
  have hetaL_at : etaCoord (Pfn β) xL = -1 := by
    unfold etaCoord; dsimp only [xL]; field_simp [hP0.ne']; ring
  have hzero_at : (∫ x in Ioo 0 xL, wPin (etaCoord (Pfn β) x) * Uv x) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hlt : etaCoord (Pfn β) x < -1 := by
      unfold etaCoord
      have h1 : x - 1 < xL - 1 := sub_lt_sub_right hx.2 1
      have h2 := mul_lt_mul_of_pos_left h1 hP0
      have h3 : innerC0 + Pfn β * (xL - 1) = -1 := hetaL_at
      linarith
    have habs : 1 ≤ |etaCoord (Pfn β) x| := by rw [abs_of_neg (by linarith)]; linarith
    rw [hsupp _ habs, zero_mul]
  by_cases htriv : ∀ β' ∈ ball β r, ∀ x ∈ Ioo 0 xL, wPin (etaCoord (Pfn β') x) = 0
  · have hev : (fun β' => ∫ x in Ioo 0 xL, wPin (etaCoord (Pfn β') x) * Uv x) =ᶠ[𝓝 β] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds β hr] with β' hβ'
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [htriv β' hβ' x hx, zero_mul]
    exact (hasDerivAt_const β (0 : ℝ)).congr_of_eventuallyEq hev
  · push Not at htriv
    obtain ⟨β₁, hβ₁, x₁, hx₁, hw₁⟩ := htriv
    have hP₁_pos : 0 < Pfn β₁ := lt_of_lt_of_le (half_pos hP0) (hP_lo β₁ hβ₁)
    have hη₁_abs : |etaCoord (Pfn β₁) x₁| < 1 := by
      by_contra hge
      exact hw₁ (hsupp _ (not_lt.mp hge))
    set η₀ := etaCoord (Pfn β₁) x₁
    have hη₀_ltL : η₀ < etaCoord (Pfn β₁) xL := by
      dsimp only [η₀]; unfold etaCoord
      have : x₁ - 1 < xL - 1 := sub_lt_sub_right hx₁.2 1
      linarith [mul_lt_mul_of_pos_left this hP₁_pos]
    have hneg1_lt : -1 < η₀ := (abs_lt.mp hη₁_abs).1
    have huIcc_sub : uIcc β β₁ ⊆ ball β r := fun t ht => by
      rw [mem_ball, Real.dist_eq] at hβ₁ ⊢
      rcases mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [abs_lt] at hβ₁ ⊢ <;> constructor <;> linarith
    have hcont_η : ContinuousOn (fun t => etaCoord (Pfn t) xL) (uIcc β β₁) :=
      continuousOn_const.add ((hP_cont.mono huIcc_sub).mul continuousOn_const)
    have hmem_Icc : η₀ ∈ Icc (etaCoord (Pfn β) xL) (etaCoord (Pfn β₁) xL) := by
      rw [hetaL_at]; exact ⟨hneg1_lt.le, hη₀_ltL.le⟩
    obtain ⟨β₂, hβ₂_uIcc, hβ₂_eq⟩ := intermediate_value_uIcc hcont_η (Icc_subset_uIcc hmem_Icc)
    dsimp only at hβ₂_eq
    have hβ₂ : β₂ ∈ ball β r := huIcc_sub hβ₂_uIcc
    have hc_pos : 0 < |wPin η₀| / 2 := half_pos (abs_pos.mpr hw₁)
    have hcont_x : Continuous (fun x => wPin (etaCoord (Pfn β₂) x)) :=
      hω.comp (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
    obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.continuousAt_iff.mp hcont_x.continuousAt (|wPin η₀| / 2) hc_pos
    set δ := min δ₀ (xL / 2)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (by linarith)
    have hUv_int : IntegrableOn Uv (Ioo (xL - δ) xL) := by
      have hsub_pos : Ioo (xL - δ) xL ⊆ Ioi 0 := fun x hx => by
        have : δ ≤ xL / 2 := min_le_right _ _
        show 0 < x; linarith [hx.1, hxL_pos]
      have hprod_int : IntegrableOn (fun x => wPin (etaCoord (Pfn β₂) x) * Uv x) (Ioo (xL - δ) xL) :=
        (hint β₂ hβ₂).mono_set hsub_pos
      have hinv_cont : ContinuousOn (fun x => (wPin (etaCoord (Pfn β₂) x))⁻¹) (Ioo (xL - δ) xL) := by
        refine hcont_x.continuousOn.inv₀ fun x hx => ?_
        have hdist : dist x xL < δ₀ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
          have : δ ≤ δ₀ := min_le_left _ _
          linarith [hx.1]
        have hfn := hδ₀_ball hdist
        rw [hβ₂_eq, Real.dist_eq] at hfn
        have hge : |wPin η₀| / 2 ≤ |wPin (etaCoord (Pfn β₂) x)| := by
          have := abs_sub_abs_le_abs_sub (wPin η₀) (wPin (etaCoord (Pfn β₂) x))
          rw [abs_sub_comm] at this
          linarith
        exact abs_pos.mp (lt_of_lt_of_le hc_pos hge)
      have hbd : ∀ x ∈ Ioo (xL - δ) xL, ‖(wPin (etaCoord (Pfn β₂) x))⁻¹‖ ≤ (|wPin η₀| / 2)⁻¹ := by
        intro x hx
        have hdist : dist x xL < δ₀ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
          have : δ ≤ δ₀ := min_le_left _ _
          linarith [hx.1]
        have hfn := hδ₀_ball hdist
        rw [hβ₂_eq, Real.dist_eq] at hfn
        have hge : |wPin η₀| / 2 ≤ |wPin (etaCoord (Pfn β₂) x)| := by
          have := abs_sub_abs_le_abs_sub (wPin η₀) (wPin (etaCoord (Pfn β₂) x))
          rw [abs_sub_comm] at this
          linarith
        rw [Real.norm_eq_abs, abs_inv]
        exact inv_anti₀ hc_pos hge
      have hmul : IntegrableOn (fun x => (wPin (etaCoord (Pfn β₂) x))⁻¹ *
          (wPin (etaCoord (Pfn β₂) x) * Uv x)) (Ioo (xL - δ) xL) := by
        refine hprod_int.bdd_mul (c := (|wPin η₀| / 2)⁻¹)
          (hinv_cont.aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact hbd x hx
      refine hmul.congr_fun (fun x hx => ?_) measurableSet_Ioo
      have hdist : dist x xL < δ₀ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
        have : δ ≤ δ₀ := min_le_left _ _
        linarith [hx.1]
      have hfn := hδ₀_ball hdist
      rw [hβ₂_eq, Real.dist_eq] at hfn
      have hne : wPin (etaCoord (Pfn β₂) x) ≠ 0 := by
        have := abs_sub_abs_le_abs_sub (wPin η₀) (wPin (etaCoord (Pfn β₂) x))
        rw [abs_sub_comm] at this
        exact abs_pos.mp (by linarith)
      field_simp [hne]
    set C₁ := (|P'| + 1) * (2 * (1 + |innerC0|) / Pfn β)
    have hC₁_pos : 0 < C₁ := by positivity
    have heta_δ_lt : etaCoord (Pfn β) (xL - δ) < -1 := by
      unfold etaCoord
      have : innerC0 + Pfn β * (xL - 1) = -1 := hetaL_at
      nlinarith
    have hcont_δ : ContinuousAt (fun t => etaCoord (Pfn t) (xL - δ)) β :=
      continuousAt_const.add (hPd.continuousAt.mul continuousAt_const)
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hcont_δ
      ((-1 - etaCoord (Pfn β) (xL - δ)) / 2) (by linarith)
    set r' := min (min r r₁) (1 / (2 * C₁))
    have hr'_pos : 0 < r' := lt_min (lt_min hr hr₁_pos) (by positivity)
    set I_uv := ∫ x in Ioo (xL - δ) xL, |Uv x|
    have hI_uv_nn : 0 ≤ I_uv := setIntegral_nonneg measurableSet_Ioo fun _ _ => abs_nonneg _
    have hO2 : ∀ β' ∈ ball β r',
        |(∫ x in Ioo 0 xL, wPin (etaCoord (Pfn β') x) * Uv x) - 0| ≤
          (M₂ * C₁ ^ 2 * I_uv) * |β' - β| ^ 2 := by
      intro β' hβ'
      have hβ'_r : β' ∈ ball β r := lt_of_lt_of_le (mem_ball.mp hβ')
        (le_trans (min_le_left _ _) (min_le_left _ _))
      have hβ'_r1 : dist β' β < r₁ := lt_of_lt_of_le (mem_ball.mp hβ')
        (le_trans (min_le_left _ _) (min_le_right _ _))
      have hβ'_C1 : |β' - β| < 1 / (2 * C₁) := by
        rw [← Real.dist_eq]
        exact lt_of_lt_of_le (mem_ball.mp hβ') (min_le_right _ _)
      have hP'_pos : 0 < Pfn β' := lt_of_lt_of_le (half_pos hP0) (hP_lo β' hβ'_r)
      have heta_δ' : etaCoord (Pfn β') (xL - δ) ≤ -1 := by
        have h1 := hr₁ hβ'_r1
        rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).2]
      have hsplit : (∫ x in Ioo 0 xL, wPin (etaCoord (Pfn β') x) * Uv x) =
          ∫ x in Ioo (xL - δ) xL, wPin (etaCoord (Pfn β') x) * Uv x := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        congr 1; funext x
        have hδ_half : δ ≤ xL / 2 := min_le_right _ _
        by_cases hx : x ∈ Ioo (xL - δ) xL
        · simp [hx, show x ∈ Ioo 0 xL from ⟨by linarith [hx.1], hx.2⟩]
        · simp only [Set.indicator, hx, ↓reduceIte]
          split_ifs with hx'
          · have hle : x ≤ xL - δ := not_lt.mp fun hlt => hx ⟨hlt, hx'.2⟩
            have heta_le : etaCoord (Pfn β') x ≤ -1 := by
              unfold etaCoord at heta_δ' ⊢
              nlinarith
            have habs : 1 ≤ |etaCoord (Pfn β') x| := by rw [abs_of_neg (by linarith)]; linarith
            rw [hsupp _ habs, zero_mul]
          · rfl
      rw [sub_zero, hsplit]
      have hpt : ∀ x ∈ Ioo (xL - δ) xL,
          |wPin (etaCoord (Pfn β') x) * Uv x| ≤ (M₂ * C₁ ^ 2 * |β' - β| ^ 2) * |Uv x| := by
        intro x hx
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        by_cases hη : |etaCoord (Pfn β') x| ≤ 1
        · have hx1_le : |x - 1| ≤ 2 * (1 + |innerC0|) / Pfn β := by
            have h1 : |Pfn β' * (x - 1)| ≤ 1 + |innerC0| := by
              have : Pfn β' * (x - 1) = etaCoord (Pfn β') x - innerC0 := by unfold etaCoord; ring
              rw [this]; exact (abs_sub _ _).trans (by linarith)
            rw [abs_mul, abs_of_pos hP'_pos] at h1
            have h2 : Pfn β / 2 * |x - 1| ≤ 1 + |innerC0| :=
              le_trans (mul_le_mul_of_nonneg_right (hP_lo β' hβ'_r) (abs_nonneg _)) h1
            rw [le_div_iff₀ hP0]; linarith
          have hdiff : |etaCoord (Pfn β') x - etaCoord (Pfn β) x| ≤ C₁ * |β' - β| := by
            have heq : etaCoord (Pfn β') x - etaCoord (Pfn β) x = (Pfn β' - Pfn β) * (x - 1) := by
              unfold etaCoord; ring
            rw [heq, abs_mul]
            calc |Pfn β' - Pfn β| * |x - 1|
                ≤ ((|P'| + 1) * |β' - β|) * (2 * (1 + |innerC0|) / Pfn β) :=
                  mul_le_mul (hP_lip β' hβ'_r) hx1_le (abs_nonneg _) (by positivity)
              _ = C₁ * |β' - β| := by dsimp only [C₁]; ring
          have hlt1 : etaCoord (Pfn β) x < -1 := by
            unfold etaCoord
            have : innerC0 + Pfn β * (xL - 1) = -1 := hetaL_at
            nlinarith [hx.2]
          have h1_add : 1 + etaCoord (Pfn β') x ≤ C₁ * |β' - β| := by
            linarith [(abs_le.mp hdiff).2]
          have hneg_η : etaCoord (Pfn β') x ≤ 0 := by
            have : C₁ * |β' - β| < 1 / 2 := by
              calc C₁ * |β' - β| < C₁ * (1 / (2 * C₁)) := mul_lt_mul_of_pos_left hβ'_C1 hC₁_pos
                _ = 1 / 2 := by field_simp [hC₁_pos.ne']
            linarith
          have hq := hquad (etaCoord (Pfn β') x) hη
          rw [abs_of_nonpos hneg_η] at hq
          have hsq : (1 + etaCoord (Pfn β') x) ^ 2 ≤ (C₁ * |β' - β|) ^ 2 :=
            pow_le_pow_left₀ (by linarith [(abs_le.mp hη).1]) h1_add 2
          calc |wPin (etaCoord (Pfn β') x)|
              ≤ M₂ * (1 - -etaCoord (Pfn β') x) ^ 2 := hq
            _ = M₂ * (1 + etaCoord (Pfn β') x) ^ 2 := by ring
            _ ≤ M₂ * (C₁ * |β' - β|) ^ 2 := mul_le_mul_of_nonneg_left hsq hM₂
            _ = M₂ * C₁ ^ 2 * |β' - β| ^ 2 := by ring
        · rw [hsupp _ (le_of_not_ge hη), abs_zero]; positivity
      have hsub_pos : Ioo (xL - δ) xL ⊆ Ioi 0 := fun x hx => by
        have : δ ≤ xL / 2 := min_le_right _ _; show 0 < x; linarith [hx.1, hxL_pos]
      have hle_int : |∫ x in Ioo (xL - δ) xL, wPin (etaCoord (Pfn β') x) * Uv x| ≤
          ∫ x in Ioo (xL - δ) xL, (M₂ * C₁ ^ 2 * |β' - β| ^ 2) * |Uv x| := by
        calc |∫ x in Ioo (xL - δ) xL, wPin (etaCoord (Pfn β') x) * Uv x|
            ≤ ∫ x in Ioo (xL - δ) xL, |wPin (etaCoord (Pfn β') x) * Uv x| := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (f := fun x => wPin (etaCoord (Pfn β') x) * Uv x)
          _ ≤ ∫ x in Ioo (xL - δ) xL, (M₂ * C₁ ^ 2 * |β' - β| ^ 2) * |Uv x| := by
              refine setIntegral_mono_on ?_ (hUv_int.abs.const_mul _) measurableSet_Ioo hpt
              exact ((hint β' hβ'_r).mono_set hsub_pos).norm
      rw [integral_const_mul] at hle_int
      linarith [show M₂ * C₁ ^ 2 * |β' - β| ^ 2 * I_uv = M₂ * C₁ ^ 2 * I_uv * |β' - β| ^ 2 by ring]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    set K := M₂ * C₁ ^ 2 * I_uv
    have hK_nn : 0 ≤ K := by positivity
    have hrad_pos : 0 < min r' (c / (K + 1)) := lt_min hr'_pos (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hrad_pos] with h hh
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hβ'_mem : β + h ∈ ball β r' := by
      rw [mem_ball, Real.dist_eq]; simpa using lt_of_lt_of_le hh (min_le_left _ _)
    have hle := hO2 (β + h) hβ'_mem
    rw [add_sub_cancel_left] at hle
    rw [hzero_at, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
    have hKh : K * |h| ≤ c := by
      have hh2 : |h| < c / (K + 1) := lt_of_lt_of_le hh (min_le_right _ _)
      have hK1 : 0 < K + 1 := by linarith
      have h1 : (K + 1) * |h| < c := (lt_div_iff₀' hK1).mp hh2
      nlinarith [abs_nonneg h]
    calc |∫ x in Ioo 0 xL, wPin (etaCoord (Pfn (β + h)) x) * Uv x|
        ≤ K * |h| ^ 2 := by simpa [K] using hle
      _ = (K * |h|) * |h| := by ring
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hKh (abs_nonneg h)

set_option maxHeartbeats 1200000 in
/-- **#27 Lemma `fimiv7:pinderivative` (Physical derivative of the pin functional, paper line 25931).**
Unconditional proof of `fimiv7_pinderivative_statement' ν wPin` using `Wave2.pinparamv4_row_C1_family`,
`ColdDepthFacts.cold_facts`, and `FimiPin.pin_quotient_deriv` / `pin_quotient_bound`
(zero cross-track hypotheses, zero `Need.*`). -/
theorem fimiv7_pinderivative_proved (ν : ℝ) (wPin : ℝ → ℝ) :
    fimiv7_pinderivative_statement' ν wPin := by
  intro hν1 hν2 hw
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hω : Continuous wPin := hw.1.continuous
  have hω' : Continuous (deriv wPin) := (contDiff_infty_deriv hw.1).continuous
  have hωd : ∀ η, HasDerivAt wPin (deriv wPin η) η := fun η => (hw.1.differentiable (by simp) η).hasDerivAt
  have hsupp : ∀ η, 1 ≤ |η| → wPin η = 0 := hw.2.1
  have hd0 : (∫ η, wPin η * deriv innerTheta η) ≠ 0 := hw.2.2
  obtain ⟨_, M₀, M₁, M₂, hM₀, hM₁, hM₂, hM₀_le, hM₁_le, hquad⟩ := isPinWeight_quad_bound hw
  obtain ⟨βF, hβF1, hF⟩ := refA_facts_eventually
  obtain ⟨CW, hCW0, βW, hW⟩ := Wave2.pinparamv4_row_C1_family canonColdFamily hω hω' hωd hsupp hd0
  -- Prove the sharper Part 2 bound `|refDot (P * pinFnAt ...)| ≤ C_tot * Ssup` uniformly
  set d₀ : ℝ := ∫ η, wPin η * deriv innerTheta η
  have hd0_abs : 0 < |d₀| := abs_pos.mpr hd0
  set C_in : ℝ := max (2 * M₀ / |d₀|) (6 * M₁ * (1 + |innerC0|) / |d₀|)
  have hC_in_nn : 0 ≤ C_in := le_trans (by positivity) (le_max_left _ _)
  set C_p : ℝ := max 3 C_in
  have hC_p_nn : 0 ≤ C_p := le_trans (by norm_num) (le_max_left _ _)
  set C_tot : ℝ :=
    C_p ^ 2 * (2 / 1) + C_p * (3 / 2) * (4 / 1 ^ 2) + C_p * (C_p + CW * 1) * (4 / 1 ^ 2)
  have hC_tot_pos : 0 < C_tot := by
    have : 0 < C_p := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    positivity
  set βstar : ℝ := max (max (βF + 1) (βW + 1)) (max (2 * (1 + |innerC0|) + 2) 2)
  have hβstar_gt1 : 1 < βstar :=
    lt_of_lt_of_le one_lt_two (le_trans (le_max_right _ _) (le_max_right _ _))
  have hpart2 :
      ∀ β ≥ βstar, ∀ (Uu Uv : ℝ → ℝ) (Ssup : ℝ),
        let P := refP ν β
        ContinuousOn Uv {x | 0 ≤ x ∧ |etaCoord P x| ≤ 1} →
        (∀ x ≥ 0, |etaCoord P x| ≤ 1 → |Uv x| ≤ Ssup) →
        |refDot (fun β' => refP ν β' * pinFnAt wPin ν β' Uu Uv) β| ≤ C_tot * Ssup := by
    intro β hβ Uu Uv Ssup P hcontU hbdU
    have hβ_F : βF + 1 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
    have hβ_W : βW + 1 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
    have hβ_c0 : 2 * (1 + |innerC0|) + 2 ≤ β :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
    have hβ0 : 0 < β := lt_trans zero_lt_one (lt_of_lt_of_le hβstar_gt1 hβ)
    have F := hF β (by linarith) ν hν
    have hP_pos : 0 < P := by linarith [F.2.2.2.1]
    have hP_big : 2 * (1 + |innerC0|) < P := by linarith [F.2.2.2.2.1]
    obtain ⟨P', hPd, hPd_bd⟩ := F.2.2.2.2.2.2.2.2.2.2
    -- `0 ≤ Ssup` since `x₀ = 1 - innerC0 / P` lies in `{x | 0 ≤ x ∧ |etaCoord P x| ≤ 1}`
    have hS_nn : 0 ≤ Ssup := by
      let x₀ := 1 - innerC0 / P
      have hx₀_pos : 0 ≤ x₀ := by
        have h1 : |innerC0 / P| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hP_pos, div_le_div_iff₀ hP_pos two_pos]
          linarith [abs_nonneg innerC0]
        linarith [(abs_le.mp h1).2]
      have heta0 : etaCoord P x₀ = 0 := by
        unfold etaCoord; dsimp only [x₀]; field_simp [hP_pos.ne']; ring
      have h0 := hbdU x₀ hx₀_pos (by rw [heta0, abs_zero]; norm_num)
      exact le_trans (abs_nonneg _) h0
    -- Get `j β' = R10.pinNormDenom wPin (refP ν β') (profW' ν β')` regularity from `pinparamv4_row_C1_family`
    obtain ⟨_, _, _, _, _, j', _, _, _, hjd_asm, _, _, hj_lo, hj_hi, hjd_bd, _, _, _, _⟩ :=
      hW β (by linarith) ν hν
    have hj_eq : (fun β' => R10.pinNormDenom wPin (refP ν β') (profW' ν β')) =
        (fun β' => R10.pinNormDenom wPin (Pstar (mZero canonK canonK' β' ν).2.2.2.1)
          (asmW' canonK canonK' β' ν (mZero canonK canonK' β' ν))) := by
      funext β'
      unfold R10.pinNormDenom pinRaw refP refA famA
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
      simp [profW', hx0]
    let jfn : ℝ → ℝ := fun β' => R10.pinNormDenom wPin (refP ν β') (profW' ν β')
    have hjd : HasDerivAt jfn j' β := by
      dsimp only [jfn]; rw [hj_eq]; exact hjd_asm
    have hj_lo' : 1 / 2 ≤ jfn β := by dsimp only [jfn]; rw [congrFun hj_eq β]; exact hj_lo
    have hj_hi' : jfn β ≤ 3 / 2 := by dsimp only [jfn]; rw [congrFun hj_eq β]; exact hj_hi
    have hj_ne : jfn β ≠ 0 := by linarith
    -- Case 1: if `g(β') = refP ν β' * pinFnAt wPin ν β' Uu Uv` is not differentiable at `β`, `deriv = 0`
    let gfn : ℝ → ℝ := fun β' => refP ν β' * pinFnAt wPin ν β' Uu Uv
    by_cases hdiff : DifferentiableAt ℝ gfn β
    swap
    · unfold refDot
      rw [deriv_zero_of_not_differentiableAt hdiff, mul_zero, abs_zero]
      exact mul_nonneg hC_tot_pos.le hS_nn
    -- Case 2: `gfn` is differentiable at `β`, hence `Ffn β' = ∫_{Ioi 0} wPin(etaCoord (refP ν β') x) Uv x` is too
    let Ffn : ℝ → ℝ := fun β' => ∫ x in Ioi (0 : ℝ), wPin (etaCoord (refP ν β') x) * Uv x
    have hg_eq : gfn = fun β' => refP ν β' * ((d₀⁻¹ * Ffn β') / jfn β') := by
      funext β'; unfold gfn pinFnAt pinRaw Ffn jfn d₀; rfl
    have hF_diff : DifferentiableAt ℝ Ffn β := by
      have heq_F : Ffn =ᶠ[𝓝 β] fun β' => d₀ * jfn β' * (refP ν β')⁻¹ * gfn β' := by
        have hP_ev : ∀ᶠ β' in 𝓝 β, refP ν β' ≠ 0 := hPd.continuousAt.eventually_ne hP_pos.ne'
        have hj_ev : ∀ᶠ β' in 𝓝 β, jfn β' ≠ 0 := hjd.continuousAt.eventually_ne hj_ne
        filter_upwards [hP_ev, hj_ev] with β' hPne hjne
        rw [hg_eq]; dsimp only; field_simp [hd0, hPne, hjne]
      have hmul : DifferentiableAt ℝ (fun β' => d₀ * jfn β' * (refP ν β')⁻¹ * gfn β') β :=
        (((differentiableAt_const d₀).mul hjd.differentiableAt).mul
          (hPd.differentiableAt.inv hP_pos.ne')).mul hdiff
      exact hmul.congr_of_eventuallyEq heq_F
    set F' := deriv Ffn β
    have hFd : HasDerivAt Ffn F' β := hF_diff.hasDerivAt
    -- Define the inner interval `I_in = Icc xL xR ⊆ Ioi 0`
    let xL : ℝ := 1 + (-1 - innerC0) / P
    let xR : ℝ := 1 + (1 - innerC0) / P
    have hxL_ge : 1 / 2 ≤ xL := by
      have h1 : |-1 - innerC0| ≤ 1 + |innerC0| := by
        have : -1 - innerC0 = -(1 + innerC0) := by ring
        rw [this, abs_neg]
        calc |1 + innerC0| ≤ |1| + |innerC0| := abs_add_le 1 innerC0
          _ = 1 + |innerC0| := by simp
      have h2 : |(-1 - innerC0) / P| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hP_pos, div_le_div_iff₀ hP_pos two_pos]; linarith
      linarith [(abs_le.mp h2).1]
    have hxLR : xL ≤ xR := by dsimp only [xL, xR]; gcongr; norm_num
    have hIin_eq : {x : ℝ | |etaCoord P x| ≤ 1} = Icc xL xR := by
      ext x; simp only [mem_ofPred_eq, mem_Icc, abs_le, etaCoord, xL, xR]
      constructor
      · intro ⟨h1, h2⟩
        constructor
        · have : -1 - innerC0 ≤ P * (x - 1) := by linarith
          have := (div_le_iff₀' hP_pos).mpr this
          linarith
        · have : P * (x - 1) ≤ 1 - innerC0 := by linarith
          have := (le_div_iff₀' hP_pos).mpr this
          linarith
      · intro ⟨h1, h2⟩
        constructor
        · have := (div_le_iff₀' hP_pos).mp (show (-1 - innerC0) / P ≤ x - 1 by linarith)
          linarith
        · have := (le_div_iff₀' hP_pos).mp (show x - 1 ≤ (1 - innerC0) / P by linarith)
          linarith
    have hIin_sub : Icc xL xR ⊆ {x | 0 ≤ x ∧ |etaCoord P x| ≤ 1} := fun x hx =>
      ⟨by linarith [hx.1], (Set.ext_iff.mp hIin_eq x).mpr hx⟩
    have hcont_Iin : ContinuousOn Uv (Icc xL xR) := hcontU.mono hIin_sub
    have hbd_Iin : ∀ x ∈ Icc xL xR, |Uv x| ≤ Ssup := fun x hx =>
      hbdU x (hIin_sub hx).1 (hIin_sub hx).2
    -- Differentiate `F_in β' = ∫ x in Icc xL xR, wPin (etaCoord (refP ν β') x) * Uv x` at `β`
    let F_in : ℝ → ℝ := fun β' => ∫ x in Icc xL xR, wPin (etaCoord (refP ν β') x) * Uv x
    let F_in' : ℝ := ∫ x in Icc xL xR, deriv wPin (etaCoord P x) * (P' * (x - 1)) * Uv x
    have hF_in_deriv : HasDerivAt F_in F_in' β := by
      -- On `ball β (1/2)`, `refP ν` is differentiable with bounded derivative
      have hP_bd_loc : ∀ β' ∈ ball β (1 / 2),
          ∃ Pβ', HasDerivAt (refP ν) Pβ' β' ∧ |Pβ'| ≤ 6 * (2 * (β + 1) * (3 * Real.log (β + 1))) / β := by
        intro β' hβ'
        rw [mem_ball, Real.dist_eq] at hβ'
        have hβ'F : βF ≤ β' := by linarith [(abs_lt.mp hβ').1]
        have hβ'pos : β / 2 ≤ β' := by linarith [(abs_lt.mp hβ').1, hβ_c0, abs_nonneg innerC0]
        have F' := hF β' hβ'F ν hν
        obtain ⟨Pβ', hPβ'd, hPβ'bd⟩ := F'.2.2.2.2.2.2.2.2.2.2
        refine ⟨Pβ', hPβ'd, ?_⟩
        have hβ'lt : β' ≤ β + 1 := by linarith [(abs_lt.mp hβ').2]
        have hlog_le : Real.log β' ≤ Real.log (β + 1) := Real.log_le_log (by linarith) hβ'lt
        have hP'_le : refP ν β' ≤ 2 * (β + 1) * (3 * Real.log (β + 1)) := by
          have ha' : refA ν β' ≤ 3 * Real.log (β + 1) := le_trans F'.2.1 (by linarith)
          have hPβa := F'.2.2.2.2.2.1
          have ha0 : 0 ≤ refA ν β' := by linarith [F'.1]
          calc refP ν β' ≤ 2 * β' * refA ν β' := hPβa
            _ ≤ 2 * (β + 1) * (3 * Real.log (β + 1)) := by nlinarith
        rw [abs_mul, abs_of_pos (by linarith)] at hPβ'bd
        have h1 : (β / 2) * |Pβ'| ≤ 3 * (2 * (β + 1) * (3 * Real.log (β + 1))) := by
          nlinarith [abs_nonneg Pβ']
        rw [le_div_iff₀ hβ0]; linarith
      set B_P := 6 * (2 * (β + 1) * (3 * Real.log (β + 1))) / β
      have hB_P_nn : 0 ≤ B_P := by
        have : 0 ≤ Real.log (β + 1) := Real.log_nonneg (by linarith)
        positivity
      set B_x := (1 + |innerC0|) / P
      have hB_x_nn : 0 ≤ B_x := by positivity
      have h_dom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume.restrict (Icc xL xR)) (s := ball β (1 / 2))
        (Metric.ball_mem_nhds β (by norm_num))
        (F := fun β' x => wPin (etaCoord (refP ν β') x) * Uv x)
        (F' := fun β' x => deriv wPin (etaCoord (refP ν β') x) * (deriv (refP ν) β' * (x - 1)) * Uv x)
        (x₀ := β) (bound := fun _ => M₁ * B_P * B_x * Ssup)
        (by
          filter_upwards [Metric.ball_mem_nhds β (by norm_num : (0 : ℝ) < 1 / 2)] with β' _
          exact ((hω.comp (continuous_const.add (continuous_const.mul
            (continuous_id.sub continuous_const)))).continuousOn.mul
            hcont_Iin).aestronglyMeasurable measurableSet_Icc)
        (by
          exact ((hω.comp (continuous_const.add (continuous_const.mul
            (continuous_id.sub continuous_const)))).continuousOn.mul
            hcont_Iin).integrableOn_Icc)
        (by
          exact ((((hω'.comp (continuous_const.add (continuous_const.mul
            (continuous_id.sub continuous_const)))).continuousOn.mul
            (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).mul
            hcont_Iin)).aestronglyMeasurable measurableSet_Icc)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx β' hβ'
          obtain ⟨Pβ', hPβ'd, hPβ'bd⟩ := hP_bd_loc β' hβ'
          rw [hPβ'd.deriv, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          have hx1 : |x - 1| ≤ B_x := by
            have h1 := (hIin_sub hx).2
            have heq : P * (x - 1) = etaCoord P x - innerC0 := by unfold etaCoord; ring
            have h2 : P * |x - 1| ≤ 1 + |innerC0| := by
              rw [← abs_of_pos hP_pos, ← abs_mul, heq]; exact (abs_sub _ _).trans (by linarith)
            exact (le_div_iff₀' hP_pos).mpr h2
          calc |deriv wPin (etaCoord (refP ν β') x)| * (|Pβ'| * |x - 1|) * |Uv x|
              ≤ M₁ * (B_P * B_x) * Ssup :=
                mul_le_mul (mul_le_mul (hM₁_le _) (mul_le_mul hPβ'bd hx1 (abs_nonneg _) hB_P_nn)
                  (by positivity) hM₁) (hbd_Iin x hx) (abs_nonneg _) (by positivity)
            _ = M₁ * B_P * B_x * Ssup := by ring)
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x _ β' hβ'
          obtain ⟨Pβ', hPβ'd, _⟩ := hP_bd_loc β' hβ'
          have h1 : HasDerivAt (fun t => etaCoord (refP ν t) x) (Pβ' * (x - 1)) β' := by
            simpa [etaCoord] using (hPβ'd.mul_const (x - 1)).const_add innerC0
          have h2 := (hωd (etaCoord (refP ν β') x)).comp β' h1
          have h3 := h2.mul_const (Uv x)
          rw [hPβ'd.deriv]
          exact h3)
      have hF'_eq : (∫ x in Icc xL xR, deriv wPin (etaCoord P x) * (deriv (refP ν) β * (x - 1)) * Uv x) =
          F_in' := by
        rw [hPd.deriv]
      rw [hF'_eq] at h_dom
      exact h_dom.2
    -- Bounds on `|F_in β|` and `|β * F_in'|`
    have hvol : (volume (Icc xL xR)).toReal = 2 / P := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxLR)]
      dsimp only [xL, xR]; field_simp [hP_pos.ne']; ring
    have hF_in_bd : |F_in β| ≤ (2 * M₀ / P) * Ssup := by
      have h1 : |F_in β| ≤ ∫ x in Icc xL xR, M₀ * Ssup := by
        calc |F_in β| ≤ ∫ x in Icc xL xR, |wPin (etaCoord P x) * Uv x| := by
              simpa [F_in, Real.norm_eq_abs] using
                norm_integral_le_integral_norm (f := fun x => wPin (etaCoord P x) * Uv x)
          _ ≤ ∫ x in Icc xL xR, M₀ * Ssup := by
              refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Icc_lt_top.ne))
                measurableSet_Icc fun x hx => ?_
              · exact ((hω.comp (continuous_const.add (continuous_const.mul
                  (continuous_id.sub continuous_const)))).continuousOn.mul
                  hcont_Iin).integrableOn_Icc.norm
              · rw [abs_mul]; exact mul_le_mul (hM₀_le _) (hbd_Iin x hx) (abs_nonneg _) hM₀
      rw [setIntegral_const, smul_eq_mul, Measure.real, hvol] at h1
      linarith [show 2 / P * (M₀ * Ssup) = 2 * M₀ / P * Ssup by ring]
    have hF_in'_bd : |β * F_in'| ≤ (6 * M₁ * (1 + |innerC0|) / P) * Ssup := by
      have h1 : |F_in'| ≤ (2 / P) * (M₁ * (|P'| * ((1 + |innerC0|) / P)) * Ssup) := by
        have hle : |F_in'| ≤ ∫ x in Icc xL xR, M₁ * (|P'| * ((1 + |innerC0|) / P)) * Ssup := by
          calc |F_in'| ≤ ∫ x in Icc xL xR, |deriv wPin (etaCoord P x) * (P' * (x - 1)) * Uv x| := by
                simpa [F_in', Real.norm_eq_abs] using
                  norm_integral_le_integral_norm
                    (f := fun x => deriv wPin (etaCoord P x) * (P' * (x - 1)) * Uv x)
            _ ≤ ∫ x in Icc xL xR, M₁ * (|P'| * ((1 + |innerC0|) / P)) * Ssup := by
                refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Icc_lt_top.ne))
                  measurableSet_Icc fun x hx => ?_
                · exact ((((hω'.comp (continuous_const.add (continuous_const.mul
                    (continuous_id.sub continuous_const)))).continuousOn.mul
                    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).mul
                    hcont_Iin)).integrableOn_Icc.norm
                · rw [abs_mul, abs_mul, abs_mul]
                  have hx1 : |x - 1| ≤ (1 + |innerC0|) / P := by
                    have h1 := (hIin_sub hx).2
                    have heq : P * (x - 1) = etaCoord P x - innerC0 := by unfold etaCoord; ring
                    have h2 : P * |x - 1| ≤ 1 + |innerC0| := by
                      rw [← abs_of_pos hP_pos, ← abs_mul, heq]; exact (abs_sub _ _).trans (by linarith)
                    exact (le_div_iff₀' hP_pos).mpr h2
                  exact mul_le_mul (mul_le_mul (hM₁_le _)
                    (mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)) (by positivity) hM₁)
                    (hbd_Iin x hx) (abs_nonneg _) (by positivity)
        rw [setIntegral_const, smul_eq_mul, Measure.real, hvol] at hle
        exact hle
      rw [abs_mul, abs_of_pos hβ0]
      have hβP' : β * |P'| ≤ 3 * P := by rwa [abs_mul, abs_of_pos hβ0] at hPd_bd
      calc β * |F_in'| ≤ β * (2 / P * (M₁ * (|P'| * ((1 + |innerC0|) / P)) * Ssup)) :=
            mul_le_mul_of_nonneg_left h1 hβ0.le
        _ = (2 * M₁ * (1 + |innerC0|) / P ^ 2) * (β * |P'|) * Ssup := by ring
        _ ≤ (2 * M₁ * (1 + |innerC0|) / P ^ 2) * (3 * P) * Ssup := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβP' (by positivity)) hS_nn
        _ = 6 * M₁ * (1 + |innerC0|) / P * Ssup := by field_simp [hP_pos.ne']; ring
    -- Show `Ffn β = F_in β` (since `wPin (etaCoord P x) = 0` outside `Icc xL xR`)
    have hF_at_eq : Ffn β = F_in β := by
      unfold Ffn F_in
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
      congr 1; funext x
      by_cases hx : x ∈ Icc xL xR
      · simp [hx, show x ∈ Ioi (0 : ℝ) from by show 0 < x; linarith [hx.1, hxL_ge]]
      · simp only [Set.indicator, hx, ↓reduceIte]
        split_ifs with hx'
        · have hgt : 1 < |etaCoord P x| := by
            by_contra hle
            exact hx (hIin_eq ▸ not_lt.mp hle)
          rw [hsupp _ hgt.le, zero_mul]
        · rfl
    -- Now check whether `wPin(etaCoord (refP ν β') ·) * Uv` is integrable on `Ioi 0` for all `β'` near `β`
    have hF_deriv_case : (Ffn β = 0 ∧ F' = 0) ∨ F' = F_in' := by
      by_cases hint_near : ∃ r > 0, ∀ β' ∈ ball β r,
          IntegrableOn (fun x => wPin (etaCoord (refP ν β') x) * Uv x) (Ioi 0)
      · right
        obtain ⟨r₀, hr₀_pos, hr₀⟩ := hint_near
        -- Shrink `r ≤ r₀` so `refP ν` is continuous, `≥ P/2`, and Lipschitz on `ball β r`
        have hP_lip_ev : ∀ᶠ β' in 𝓝 β, |refP ν β' - P| ≤ (|P'| + 1) * |β' - β| := by
          have h1 := hasDerivAt_iff_isLittleO_nhds_zero.mp hPd
          have h2 := (Asymptotics.isLittleO_iff.mp h1) (c := 1) one_pos
          rw [Metric.eventually_nhds_iff] at h2 ⊢
          obtain ⟨ε, hε, h2'⟩ := h2
          refine ⟨ε, hε, fun β' hβ' => ?_⟩
          have hh := h2' (y := β' - β) (by simpa [Real.dist_eq] using hβ')
          rw [add_sub_cancel, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at hh
          have htri := abs_sub_abs_le_abs_sub (refP ν β' - P) (P' * (β' - β))
          rw [abs_mul] at htri
          have heq_sub : refP ν β' - P - P' * (β' - β) = refP ν β' - refP ν β - (β' - β) * P' := by
            dsimp only [P]; ring
          rw [heq_sub] at htri
          have : |refP ν β' - P| - |P'| * |β' - β| ≤ |β' - β| := by linarith
          linarith
        have hP_lo_ev : ∀ᶠ β' in 𝓝 β, P / 2 ≤ refP ν β' :=
          hPd.continuousAt.eventually (Ici_mem_nhds (by linarith))
        obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp (hP_lip_ev.and hP_lo_ev)
        set r := min (min r₀ r₁) (1 / 2)
        have hr_pos : 0 < r := lt_min (lt_min hr₀_pos hr₁_pos) (by norm_num)
        have hP_cont : ContinuousOn (refP ν) (ball β r) := fun β' hβ' => by
          rw [mem_ball, Real.dist_eq] at hβ'
          have hβ'F : βF ≤ β' := by
            have : |β' - β| < 1 / 2 := lt_of_lt_of_le hβ' (min_le_right _ _)
            linarith [(abs_lt.mp this).1]
          obtain ⟨_, hd, _⟩ := (hF β' hβ'F ν hν).2.2.2.2.2.2.2.2.2.2
          exact hd.continuousAt.continuousWithinAt
        have hhint_r : ∀ β' ∈ ball β r,
            IntegrableOn (fun x => wPin (etaCoord (refP ν β') x) * Uv x) (Ioi 0) :=
          fun β' hβ' => hr₀ β' (lt_of_lt_of_le (mem_ball.mp hβ') (le_trans (min_le_left _ _) (min_le_left _ _)))
        have hlo_r : ∀ β' ∈ ball β r, refP ν β / 2 ≤ refP ν β' :=
          fun β' hβ' => (hr₁ (lt_of_lt_of_le (mem_ball.mp hβ') (le_trans (min_le_left _ _) (min_le_right _ _)))).2
        have hlip_r : ∀ β' ∈ ball β r, |refP ν β' - refP ν β| ≤ (|P'| + 1) * |β' - β| :=
          fun β' hβ' => (hr₁ (lt_of_lt_of_le (mem_ball.mp hβ') (le_trans (min_le_left _ _) (min_le_right _ _)))).1
        have hdR := pin_tail_hasDerivAt_zero_right hω hsupp hM₂ hquad hP_big hPd hr_pos
          hP_cont hlo_r hlip_r hhint_r
        have hdL := pin_tail_hasDerivAt_zero_left hω hsupp hM₂ hquad hP_big hPd hr_pos
          hP_cont hlo_r hlip_r hhint_r
        -- On `ball β r`, `Ffn β' = L β' + F_in β' + R β'`
        have hdecomp : Ffn =ᶠ[𝓝 β] fun β' =>
            (∫ x in Ioo 0 xL, wPin (etaCoord (refP ν β') x) * Uv x) +
            F_in β' +
            (∫ x in Ioi xR, wPin (etaCoord (refP ν β') x) * Uv x) := by
          filter_upwards [Metric.ball_mem_nhds β hr_pos] with β' hβ'
          have hint' := hhint_r β' hβ'
          have h1 : Ioi (0 : ℝ) = Ioo 0 xL ∪ Icc xL xR ∪ Ioi xR := by
            ext x; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Icc]
            constructor
            · intro hx0
              rcases lt_or_ge x xL with hlt | hge
              · left; left; exact ⟨hx0, hlt⟩
              · rcases le_or_gt x xR with hle | hgt
                · left; right; exact ⟨hge, hle⟩
                · right; exact hgt
            · rintro ((⟨hx0, _⟩ | ⟨hge, _⟩) | hgt)
              · exact hx0
              · linarith
              · linarith
          have hd12 : Disjoint (Ioo 0 xL) (Icc xL xR) := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.1 h1.2
          have hd123 : Disjoint (Ioo 0 xL ∪ Icc xL xR) (Ioi xR) :=
            Set.disjoint_left.mpr fun _ h1 h2 => by
              rcases h1 with h1 | h1
              · linarith [h1.2, mem_Ioi.mp h2]
              · linarith [h1.2, mem_Ioi.mp h2]
          have hsub1 : Ioo 0 xL ⊆ Ioi (0 : ℝ) := fun _ hx => hx.1
          have hsub2 : Icc xL xR ⊆ Ioi (0 : ℝ) := fun x hx => show 0 < x by linarith [hx.1, hxL_ge]
          have hsub3 : Ioi xR ⊆ Ioi (0 : ℝ) := fun x hx => show 0 < x by linarith [mem_Ioi.mp hx, hxL_ge, hxLR]
          show (∫ x in Ioi 0, wPin (etaCoord (refP ν β') x) * Uv x) = _
          rw [h1, setIntegral_union hd123 measurableSet_Ioi
              (hint'.mono_set (union_subset hsub1 hsub2)) (hint'.mono_set hsub3),
            setIntegral_union hd12 measurableSet_Icc (hint'.mono_set hsub1) (hint'.mono_set hsub2)]
        have hd_sum : HasDerivAt Ffn (0 + F_in' + 0) β :=
          ((hdL.add hF_in_deriv).add hdR).congr_of_eventuallyEq hdecomp
        have heq := hFd.unique hd_sum
        linarith
      · left
        push Not at hint_near
        -- `wPin (etaCoord P ·) * Uv` IS integrable at `β`, so any non-integrable `β'` has `β' ≠ β`
        have hint_β : IntegrableOn (fun x => wPin (etaCoord P x) * Uv x) (Ioi 0) := by
          have h1 : IntegrableOn (fun x => wPin (etaCoord P x) * Uv x) (Icc xL xR) :=
            ((hω.comp (continuous_const.add (continuous_const.mul
              (continuous_id.sub continuous_const)))).continuousOn.mul hcont_Iin).integrableOn_Icc
          have h2 : IntegrableOn (fun x => (Icc xL xR).indicator
              (fun y => wPin (etaCoord P y) * Uv y) x) (Ioi 0) :=
            (h1.integrable_indicator measurableSet_Icc).integrableOn
          refine h2.congr_fun (fun x _ => ?_) measurableSet_Ioi
          by_cases hx : x ∈ Icc xL xR
          · simp [hx]
          · simp only [Set.indicator, hx, ↓reduceIte]
            have hgt : 1 < |etaCoord P x| := by
              by_contra hle; exact hx (hIin_eq ▸ not_lt.mp hle)
            rw [hsupp _ hgt.le, zero_mul]
        have hex_seq : ∀ n : ℕ, ∃ βn, βn ∈ ball β (1 / ((n : ℝ) + 1)) ∧ βn ≠ β ∧ Ffn βn = 0 := fun n => by
          obtain ⟨βn, hβn, hni⟩ := hint_near (1 / ((n : ℝ) + 1)) (by positivity)
          refine ⟨βn, hβn, ?_, integral_undef hni⟩
          rintro rfl
          exact hni hint_β
        choose βn hβn_ball hβn_ne hβn_zero using hex_seq
        have hβn_tend : Tendsto βn atTop (𝓝 β) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
          refine ⟨N, fun n hn => lt_trans (hβn_ball n) ?_⟩
          have : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
          exact (one_div_le_one_div_of_le (by positivity) this).trans_lt hN
        have hFβ0 : Ffn β = 0 := by
          have h1 := hFd.continuousAt.tendsto.comp hβn_tend
          have h2 : (fun n => Ffn (βn n)) = fun _ => 0 := funext hβn_zero
          rw [show (Ffn ∘ βn) = fun n => Ffn (βn n) from rfl, h2] at h1
          exact tendsto_nhds_unique h1 tendsto_const_nhds
        have hβn_ne_tend : Tendsto βn atTop (𝓝[≠] β) :=
          tendsto_nhdsWithin_iff.mpr ⟨hβn_tend, Eventually.of_forall hβn_ne⟩
        have hslope := (hasDerivAt_iff_tendsto_slope.mp hFd).comp hβn_ne_tend
        have hslope0 : (slope Ffn β ∘ βn) = fun _ => 0 := funext fun k => by
          simp [slope, hβn_zero k, hFβ0]
        rw [hslope0] at hslope
        have hF'0 : F' = 0 := tendsto_nhds_unique hslope tendsto_const_nhds
        exact ⟨hFβ0, hF'0⟩
    -- Apply `FimiPin.pin_quotient_deriv` + `FimiPin.pin_quotient_bound`
    have hIUd : HasDerivAt (fun β' => d₀⁻¹ * Ffn β') (d₀⁻¹ * F') β := hFd.const_mul d₀⁻¹
    have hgd := pin_quotient_deriv hPd hIUd hjd hj_ne
    have hg_deriv : deriv gfn β =
        P' * (d₀⁻¹ * Ffn β / jfn β) +
          P * ((d₀⁻¹ * F' * jfn β - d₀⁻¹ * Ffn β * j') / jfn β ^ 2) := by
      rw [hg_eq]; exact hgd.deriv
    unfold refDot
    show |β * deriv gfn β| ≤ C_tot * Ssup
    rw [hg_deriv]
    rcases hF_deriv_case with ⟨hF0, hF'0⟩ | hF'_eq
    · rw [hF0, hF'0]; simp [mul_nonneg hC_tot_pos.le hS_nn]
    · rw [hF_at_eq, hF'_eq]
      have htri : |β * (P' * (d₀⁻¹ * F_in β / jfn β) +
            P * ((d₀⁻¹ * F_in' * jfn β - d₀⁻¹ * F_in β * j') / jfn β ^ 2))| ≤
          |(β * P') * ((d₀⁻¹ * F_in β) / jfn β)| +
            P * ((|d₀⁻¹ * (β * F_in')| * |jfn β| + |d₀⁻¹ * F_in β| * |β * j'|) / jfn β ^ 2) := by
        have hrew : β * (P' * (d₀⁻¹ * F_in β / jfn β) +
              P * ((d₀⁻¹ * F_in' * jfn β - d₀⁻¹ * F_in β * j') / jfn β ^ 2)) =
            (β * P') * (d₀⁻¹ * F_in β / jfn β) +
              P * ((d₀⁻¹ * (β * F_in') * jfn β - d₀⁻¹ * F_in β * (β * j')) / jfn β ^ 2) := by ring
        rw [hrew]
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_of_pos hP_pos, abs_div, abs_of_pos (sq_pos_of_ne_zero hj_ne)]
        refine mul_le_mul_of_nonneg_left ?_ hP_pos.le
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        calc |d₀⁻¹ * (β * F_in') * jfn β - d₀⁻¹ * F_in β * (β * j')|
            ≤ |d₀⁻¹ * (β * F_in') * jfn β| + |d₀⁻¹ * F_in β * (β * j')| := abs_sub _ _
          _ = |d₀⁻¹ * (β * F_in')| * |jfn β| + |d₀⁻¹ * F_in β| * |β * j'| := by
              rw [abs_mul (d₀⁻¹ * (β * F_in')), abs_mul (d₀⁻¹ * F_in β)]
      have hIU_bd : |d₀⁻¹ * F_in β| ≤ C_p / P * Ssup := by
        rw [abs_mul, abs_inv]
        calc |d₀|⁻¹ * |F_in β| ≤ |d₀|⁻¹ * (2 * M₀ / P * Ssup) :=
              mul_le_mul_of_nonneg_left hF_in_bd (by positivity)
          _ = (2 * M₀ / |d₀|) / P * Ssup := by ring
          _ ≤ C_p / P * Ssup := by
              have h1 : 2 * M₀ / |d₀| ≤ C_p := le_trans (le_max_left _ _) (le_max_right _ _)
              exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hP_pos.le) hS_nn
      have hIUd_bd : |d₀⁻¹ * (β * F_in')| ≤ C_p / P * Ssup := by
        rw [abs_mul, abs_inv]
        calc |d₀|⁻¹ * |β * F_in'| ≤ |d₀|⁻¹ * (6 * M₁ * (1 + |innerC0|) / P * Ssup) :=
              mul_le_mul_of_nonneg_left hF_in'_bd (by positivity)
          _ = (6 * M₁ * (1 + |innerC0|) / |d₀|) / P * Ssup := by ring
          _ ≤ C_p / P * Ssup := by
              have h1 : 6 * M₁ * (1 + |innerC0|) / |d₀| ≤ C_p :=
                le_trans (le_max_right _ _) (le_max_right _ _)
              exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hP_pos.le) hS_nn
      have hqb := pin_quotient_bound (Pd := β * P') (P := P) (IU := d₀⁻¹ * F_in β)
        (IUd := d₀⁻¹ * (β * F_in')) (IF := jfn β) (IFd := β * j')
        (C := C_p) (S := Ssup) (d := 1) (D := 3 / 2) (N := CW) (Pθ := 1)
        hP_pos one_pos hC_p_nn hS_nn
        (by rw [abs_of_pos (by linarith)]; linarith)
        (by rw [abs_of_pos (by linarith)]; exact hj_hi')
        (hPd_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hP_pos.le))
        hIU_bd hIUd_bd
        (by linarith [hjd_bd, hC_p_nn])
      exact htri.trans (by linarith [hqb, show C_tot * Ssup =
        C_p ^ 2 * Ssup * (2 / 1) + C_p * Ssup * (3 / 2) * (4 / 1 ^ 2) +
          C_p * Ssup * (C_p + CW * 1) * (4 / 1 ^ 2) by dsimp only [C_tot]; ring])
  refine ⟨?_, PosPoly.const C_tot hC_tot_pos, βstar, hβstar_gt1, fun β hβ Uu Uv Ssup hcont hbd => ?_⟩
  · -- Part 1 follows directly from Part 2 since `1 ≤ refP ν β ^ θ` for `θ ∈ {0, 1}`
    intro θ d₀' NF hθ _hd₀'
    refine ⟨PosPoly.const C_tot hC_tot_pos, βstar, hβstar_gt1, fun β hβ _ _ Uu Uv Ssup hcont hbd => ?_⟩
    have h2 := hpart2 β hβ Uu Uv Ssup hcont hbd
    have F := hF β (by linarith [le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ]) ν hν
    have hP1 : 1 ≤ refP ν β := by linarith [F.2.2.2.1]
    have hPθ : 1 ≤ refP ν β ^ θ := one_le_pow₀ hP1
    have hS_nn : 0 ≤ Ssup := by
      have hP0 : 0 < refP ν β := by linarith
      have hPbig : 2 * (1 + |innerC0|) < refP ν β := by
        have hβc := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
        linarith [F.2.2.2.2.1]
      let x₀ := 1 - innerC0 / refP ν β
      have hx₀ : 0 ≤ x₀ := by
        have h1 : |innerC0 / refP ν β| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hP0, div_le_div_iff₀ hP0 two_pos]; linarith [abs_nonneg innerC0]
        linarith [(abs_le.mp h1).2]
      have he0 : etaCoord (refP ν β) x₀ = 0 := by
        unfold etaCoord; dsimp only [x₀]; field_simp [hP0.ne']; ring
      exact le_trans (abs_nonneg _) (hbd x₀ hx₀ (by rw [he0, abs_zero]; norm_num))
    simp only [PosPoly.eval_const]
    calc |refDot (fun β' => refP ν β' * pinFnAt wPin ν β' Uu Uv) β|
        ≤ C_tot * Ssup := h2
      _ = C_tot * 1 * Ssup := by ring
      _ ≤ C_tot * refP ν β ^ θ * Ssup :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPθ hC_tot_pos.le) hS_nn
  · simpa [PosPoly.eval_const] using hpart2 β hβ Uu Uv Ssup hcont hbd

/-! ### 2. Unconditional spectral helpers: eigenrow realness, biorthogonality, and reduced resolvent -/

/-- `S.phi i` is `star`-invariant in `H2Space a` (from `S.hphi_real i` and `LpStar.ouRep_star`). -/
lemma fiveMode_phi_star {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) :
    star (S.phi i : H2Space a) = (S.phi i : H2Space a) := by
  have hdom : R10.pairFormDomain D.ha (S.phi i : H2Space a) :=
    R10.pairFormDomain.of_ouDomain (S.phi i).2
  have h1 : star (S.phi i : H2Space a).1 = (S.phi i : H2Space a).1 := by
    refine Lp.ext ?_
    filter_upwards [Lp_star_ae (S.phi i : H2Space a).1, (ouRep_spec D.ha hdom.1).2.1,
      ouMeasure_ae_pos a] with x hst hrep hxpos
    rw [hst, hrep]
    exact Complex.conj_eq_iff_im.mpr (S.hphi_real i x hxpos.le).1
  have h2 : star (S.phi i : H2Space a).2 = (S.phi i : H2Space a).2 := by
    refine Lp.ext ?_
    filter_upwards [Lp_star_ae (S.phi i : H2Space a).2, (ouRep_spec D.ha hdom.2).2.1,
      ouMeasure_ae_pos a] with x hst hrep hxpos
    rw [hst, hrep]
    exact Complex.conj_eq_iff_im.mpr (S.hphi_real i x hxpos.le).2
  exact Prod.ext h1 h2

/-- Conjugation symmetry of the coupled resolvent `D.res`: `D.res (conj z) (star U) = star (D.res z U)`. -/
lemma coupled_res_star {ν β a : ℝ} (D : ProfileCoupledData ν β a) {z : ℂ}
    (hz : z ∈ nonEig D.linOp) :
    conj z ∈ nonEig D.linOp ∧ ∀ U : H2Space a, D.res (conj z) (star U) = star (D.res z U) := by
  have hLstar : ∀ w : (ouDomain D.ha).prod (ouDomain D.ha),
      D.linOp (starProdDom D.ha w) = star (D.linOp w) := fun w =>
    coupledOp_star D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm
      (D.prof.Cm (ν := ν) (by linarith [D.hν1])) (D.prof.Rm (ν := ν) (by linarith [D.hν1])) w
  have hcz : conj z ∈ nonEig D.linOp := by
    intro u hu
    have h1 := hLstar u
    rw [hu, Prod_Lp_star_smul] at h1
    have h2 : D.linOp (starProdDom D.ha u) = z • (starProdDom D.ha u : H2Space a) := by
      simpa [starProdDom] using h1
    have h0 := hz (starProdDom D.ha u) h2
    have h3 : star (star (u : H2Space a)) = star (0 : H2Space a) := congrArg star h0
    have hstar0 : star (0 : H2Space a) = 0 := Prod.ext Lp_star_zero Lp_star_zero
    simpa [starProdDom, hstar0] using h3
  refine ⟨hcz, fun U => ?_⟩
  have hmem := D.hres.mem z hz U
  have hright := D.hres.right z hz U
  let w : (ouDomain D.ha).prod (ouDomain D.ha) := ⟨D.res z U, hmem⟩
  have hleft := D.hres.left (conj z) hcz (starProdDom D.ha w)
  have hProd_sub : ∀ x y : H2Space a, star (x - y) = star x - star y := fun x y => by
    have hneg : ∀ v : H2Space a, star (-v) = -star v := fun v => by
      have := Prod_Lp_star_smul (a := a) (-1 : ℂ) v
      simpa using this
    rw [sub_eq_add_neg, Prod_Lp_star_add, hneg, ← sub_eq_add_neg]
  have heq : (conj z) • (starProdDom D.ha w : H2Space a) - D.linOp (starProdDom D.ha w) = star U := by
    rw [hLstar w]
    change conj z • star (D.res z U) - star (D.linOp w) = star U
    rw [← Prod_Lp_star_smul, ← hProd_sub, hright]
  rw [heq] at hleft
  exact hleft

/-- Every eigenrow `S.psi i` commutes with `star` (and is therefore real on real-valued functions). -/
lemma fiveMode_psi_star {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) (U : H2Space a) :
    S.psi i (star U) = conj (S.psi i U) := by
  -- Show `rieszP D.res (S.eig i) (S.rad i) (star U) = star (rieszP D.res (S.eig i) (S.rad i) U)`
  have hRc : ContinuousOn D.res (sphere (S.eig i : ℂ) (S.rad i)) :=
    D.hres_diff.continuousOn.mono (S.hcirc i)
  have hci : CircleIntegrable (fun z => (1 : ℂ) • D.res z) (S.eig i : ℂ) (S.rad i) :=
    cInt_integrable (S.hrad_pos i).le hRc continuousOn_const
  have hP_apply : ∀ V : H2Space a,
      rieszP D.res (S.eig i : ℂ) (S.rad i) V =
        (2 * Real.pi * Complex.I)⁻¹ • ∮ z in C((S.eig i : ℂ), S.rad i), D.res z V := fun V => by
    unfold rieszP
    rw [smul_apply, cInt_apply hci]
    simp only [one_smul]
  -- Define continuous `ℝ`-linear map `starCLM : H2Space a →L[ℝ] H2Space a`
  let starCLM : H2Space a →L[ℝ] H2Space a :=
    LinearMap.mkContinuous
      { toFun := star
        map_add' := Prod_Lp_star_add
        map_smul' := fun r x => by
          change star ((r : ℂ) • x) = (r : ℂ) • star x
          rw [Prod_Lp_star_smul, Complex.conj_ofReal] }
      1
      (fun x => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        rw [Prod.norm_def, Prod.norm_def, Prod.fst_star, Prod.snd_star, Lp_norm_star, Lp_norm_star])
  have hriesz_star : rieszP D.res (S.eig i : ℂ) (S.rad i) (star U) =
      star (rieszP D.res (S.eig i : ℂ) (S.rad i) U) := by
    rw [hP_apply (star U), hP_apply U, Prod_Lp_star_smul]
    have hconj_pref : conj ((2 * Real.pi * Complex.I : ℂ)⁻¹) = -((2 * Real.pi * Complex.I : ℂ)⁻¹) := by
      simp only [map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj_pref, neg_smul, ← smul_neg]
    congr 1
    -- Compute `∮ D.res z (star U)` vs `- star (∮ D.res z U)` via `θ ↦ 2π - θ`
    unfold circleIntegral
    dsimp only
    have hint : IntervalIntegrable (fun θ : ℝ => deriv (circleMap (S.eig i : ℂ) (S.rad i)) θ •
        D.res (circleMap (S.eig i : ℂ) (S.rad i) θ) U) volume 0 (2 * Real.pi) := by
      have hc_res : Continuous (fun θ : ℝ => D.res (circleMap (S.eig i : ℂ) (S.rad i) θ) U) :=
        (hRc.comp_continuous (continuous_circleMap _ _)
          (fun θ => circleMap_mem_sphere _ (S.hrad_pos i).le θ)).clm_apply continuous_const
      have hc_d : Continuous (fun θ : ℝ => deriv (circleMap (S.eig i : ℂ) (S.rad i)) θ) := by
        simp_rw [deriv_circleMap]
        exact (continuous_circleMap 0 (S.rad i)).mul continuous_const
      exact (hc_d.smul hc_res).intervalIntegrable 0 (2 * Real.pi)
    have hstar_int : -star (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap (S.eig i : ℂ) (S.rad i)) θ •
          D.res (circleMap (S.eig i : ℂ) (S.rad i) θ) U) =
        -(∫ θ in (0 : ℝ)..(2 * Real.pi),
          star (deriv (circleMap (S.eig i : ℂ) (S.rad i)) θ •
            D.res (circleMap (S.eig i : ℂ) (S.rad i) θ) U)) :=
      congrArg Neg.neg (starCLM.intervalIntegral_comp_comm hint).symm
    refine Eq.trans ?_ hstar_int.symm
    rw [← intervalIntegral.integral_neg]
    have hsub_int := intervalIntegral.integral_comp_sub_left
      (fun θ => -(star (deriv (circleMap (S.eig i : ℂ) (S.rad i)) θ •
        D.res (circleMap (S.eig i : ℂ) (S.rad i) θ) U))) (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
    simp only [sub_zero, sub_self] at hsub_int
    rw [← hsub_int]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hcm_conj : circleMap (S.eig i : ℂ) (S.rad i) (2 * Real.pi - θ) =
        conj (circleMap (S.eig i : ℂ) (S.rad i) θ) := by
      unfold circleMap
      rw [map_add, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2; rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      have : ((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I = (2 * Real.pi * Complex.I) + (-(θ : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
      congr 1; ring
    have hdcm_conj : deriv (circleMap (S.eig i : ℂ) (S.rad i)) (2 * Real.pi - θ) =
        -conj (deriv (circleMap (S.eig i : ℂ) (S.rad i)) θ) := by
      rw [deriv_circleMap, deriv_circleMap, map_mul, Complex.conj_I]
      have : circleMap (0 : ℂ) (S.rad i) (2 * Real.pi - θ) =
          conj (circleMap (0 : ℂ) (S.rad i) θ) := by
        unfold circleMap
        rw [zero_add, zero_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        congr 1; rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
        have h1 : ((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I = (2 * Real.pi * Complex.I) + (-(θ : ℂ) * Complex.I) := by
          push_cast; ring
        rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
        congr 1; ring
      rw [this]; ring
    have hmem : circleMap (S.eig i : ℂ) (S.rad i) θ ∈ nonEig D.linOp :=
      S.hcirc i (circleMap_mem_sphere _ (S.hrad_pos i).le θ)
    rw [Prod_Lp_star_smul, ← neg_smul, hdcm_conj, map_neg, Complex.conj_conj, neg_neg,
      hcm_conj]
    have hres_eq : star (D.res (conj (circleMap (S.eig i : ℂ) (S.rad i) θ)) U) =
        D.res (circleMap (S.eig i : ℂ) (S.rad i) θ) (star U) := by
      have h1 := (coupled_res_star D hmem).2 (star U)
      rw [star_star] at h1
      rw [h1, star_star]
    rw [hres_eq]
  have h1 := S.hpsi_riesz i (star U)
  rw [hriesz_star, S.hpsi_riesz i U, Prod_Lp_star_smul, fiveMode_phi_star S i] at h1
  exact smul_left_injective ℂ (fiveMode_phi_ne_zero S i) h1.symm

/-- For real-valued functions `u, v : ℝ → ℝ`, `S.psi i (toLpOU a u, toLpOU a v)` is real
(equals `((S.psiFn i u v : ℝ) : ℂ)`). -/
lemma fiveMode_psi_ofReal_eq {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) (u v : ℝ → ℝ) :
    S.psi i (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ))) =
      ((S.psiFn i u v : ℝ) : ℂ) := by
  have hstar_toLp : ∀ f : ℝ → ℝ, star (R10.toLpOU a (fun x => (f x : ℂ))) =
      R10.toLpOU a (fun x => (f x : ℂ)) := fun f => by
    unfold R10.toLpOU
    split_ifs with hm
    · refine Lp.ext ?_
      filter_upwards [Lp_star_ae (hm.toLp _), hm.coeFn_toLp] with x hst hcoe
      rw [hst, hcoe, Complex.conj_ofReal]
    · exact Lp_star_zero
  have hU_star : star (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ))) =
      (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ))) :=
    Prod.ext (hstar_toLp u) (hstar_toLp v)
  have hconj := fiveMode_psi_star S i (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))
  rw [hU_star] at hconj
  have him : (S.psi i (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))).im = 0 :=
    Complex.conj_eq_iff_im.mp hconj.symm
  apply Complex.ext
  · rfl
  · simp [him]

/-- Exact real biorthogonality `S.psiFn i (S.phiU j) (S.phiV j) = δ_{ij}`. -/
lemma fiveMode_psiFn_phi {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i j : ModeIdx) :
    S.psiFn i (S.phiU j) (S.phiV j) = if i = j then 1 else 0 := by
  have hdom : R10.pairFormDomain D.ha (S.phi j : H2Space a) :=
    R10.pairFormDomain.of_ouDomain (S.phi j).2
  have h1 : R10.toLpOU a (fun x => (S.phiU j x : ℂ)) = (S.phi j : H2Space a).1 := by
    have hae : (fun x => (S.phiU j x : ℂ)) =ᵐ[ouMeasure a] (S.phi j : H2Space a).1 := by
      filter_upwards [(ouRep_spec D.ha hdom.1).2.1, ouMeasure_ae_pos a] with x hrep hxpos
      unfold FiveModeData.phiU
      rw [abs_of_pos hxpos, hrep]
      apply Complex.ext
      · simp
      · exact (S.hphi_real j x hxpos.le).1.symm
    have hmem : MemLp (fun x => (S.phiU j x : ℂ)) 2 (ouMeasure a) :=
      (Lp.memLp (S.phi j : H2Space a).1).ae_eq hae.symm
    exact Lp.ext ((R10.toLpOU_coeFn_of_memLp hmem).trans hae)
  have h2 : R10.toLpOU a (fun x => (S.phiV j x : ℂ)) = (S.phi j : H2Space a).2 := by
    have hae : (fun x => (S.phiV j x : ℂ)) =ᵐ[ouMeasure a] (S.phi j : H2Space a).2 := by
      filter_upwards [(ouRep_spec D.ha hdom.2).2.1, ouMeasure_ae_pos a] with x hrep hxpos
      unfold FiveModeData.phiV
      rw [abs_of_pos hxpos, hrep]
      apply Complex.ext
      · simp
      · exact (S.hphi_real j x hxpos.le).2.symm
    have hmem : MemLp (fun x => (S.phiV j x : ℂ)) 2 (ouMeasure a) :=
      (Lp.memLp (S.phi j : H2Space a).2).ae_eq hae.symm
    exact Lp.ext ((R10.toLpOU_coeFn_of_memLp hmem).trans hae)
  unfold FiveModeData.psiFn
  rw [h1, h2, Prod.mk.eta, S.hbiorth i j]
  split_ifs <;> simp

/-- **Exact reduced resolvent identities** for `S.reducedRes j`:
1. `S.reducedRes j g ∈ dom(D.linOp)` and `D.linOp (S.reducedRes j g) - λ_j • S.reducedRes j g = -(g - S.psi j g • S.phi j)`;
2. `S.psi j (S.reducedRes j g) = 0`.
Proved unconditionally from `RieszProj.redInv_T` and `RieszProj.rieszP_mul_redInv` via shifting
the operator `D.linOp` by `S.eig j`. -/
lemma fiveMode_reducedRes_eq {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (j : ModeIdx) (g : H2Space a) :
    (∃ h : S.reducedRes j g ∈ (ouDomain D.ha).prod (ouDomain D.ha),
      D.linOp ⟨S.reducedRes j g, h⟩ - (S.eig j : ℂ) • S.reducedRes j g =
        -(g - S.psi j g • (S.phi j : H2Space a))) ∧
    S.psi j (S.reducedRes j g) = 0 := by
  set lam : ℂ := (S.eig j : ℂ)
  set r : ℝ := S.rad j
  have hr : 0 < r := S.hrad_pos j
  -- Define shifted operator `T' u = D.linOp u - lam • u`, shifted open set `U'`, shifted resolvent `R'`
  let T' : (ouDomain D.ha).prod (ouDomain D.ha) →ₗ[ℂ] H2Space a :=
    D.linOp - lam • ((ouDomain D.ha).prod (ouDomain D.ha)).subtype
  let U' : Set ℂ := (fun w => w + lam) ⁻¹' nonEig D.linOp
  let R' : ℂ → H2Space a →L[ℂ] H2Space a := fun w => D.res (w + lam)
  have hU'_open : IsOpen U' := D.hres_open.preimage (continuous_id.add continuous_const)
  have hR'_diff : DifferentiableOn ℂ R' U' :=
    D.hres_diff.comp (differentiableOn_id.add (differentiableOn_const lam)) (fun _ hw => hw)
  have hH' : IsResolventOn T' U' R' :=
    { mem := fun w hw x => D.hres.mem (w + lam) hw x
      left := fun w hw u => by
        have h1 := D.hres.left (w + lam) hw u
        have heq : (w + lam) • (u : H2Space a) - D.linOp u = w • (u : H2Space a) - T' u := by
          simp only [T', LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype, add_smul]
          abel
        rwa [heq] at h1
      right := fun w hw x => by
        have h1 := D.hres.right (w + lam) hw x
        have heq : w • R' w x - T' ⟨R' w x, D.hres.mem (w + lam) hw x⟩ =
            (w + lam) • D.res (w + lam) x - D.linOp ⟨D.res (w + lam) x, D.hres.mem (w + lam) hw x⟩ := by
          simp only [T', R', LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype, add_smul]
          abel
        rw [heq]; exact h1 }
  have hS' : sphere (0 : ℂ) r ⊆ U' := fun w hw => by
    apply S.hcirc j
    rw [mem_sphere] at hw ⊢
    dsimp only [lam, r] at hw ⊢
    simpa [dist_eq_norm, add_sub_cancel_right] using hw
  have hRc' : ContinuousOn R' (sphere (0 : ℂ) r) := hR'_diff.continuousOn.mono hS'
  -- Relate `redInv R' r` to `-S.reducedRes j` and `rieszP R' 0 r` to `rieszP D.res lam r`
  have hcInt_shift : ∀ φ : ℂ → ℂ,
      cInt R' (fun w => φ (w + lam)) 0 r = cInt D.res φ lam r := fun φ => by
    unfold cInt circleIntegral
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h1 : circleMap (0 : ℂ) r θ + lam = circleMap lam r θ := by unfold circleMap; ring
    have h2 : deriv (circleMap (0 : ℂ) r) θ = deriv (circleMap lam r) θ := by
      rw [deriv_circleMap, deriv_circleMap]
    dsimp only
    rw [h2, show R' (circleMap 0 r θ) = D.res (circleMap lam r θ) from by dsimp only [R']; rw [h1], h1]
  have hred_eq : redInv R' r = -S.reducedRes j := by
    unfold redInv FiveModeData.reducedRes
    have h1 := hcInt_shift (fun z => (z - lam)⁻¹)
    simp only [add_sub_cancel_right] at h1
    rw [h1]
  have hriesz_eq : rieszP R' 0 r = rieszP D.res lam r := by
    unfold rieszP
    have h1 := hcInt_shift (fun _ => 1)
    rw [h1]
  -- Apply `redInv_T` and `rieszP_mul_redInv`
  obtain ⟨hD', hT'⟩ := redInv_T hH' hr hS' hRc' g
  have hmul0 := rieszP_mul_redInv hH' hU'_open hR'_diff hr hS'
  rw [hred_eq, hriesz_eq] at hmul0
  have hD_neg : -(S.reducedRes j g) ∈ (ouDomain D.ha).prod (ouDomain D.ha) := by
    have : redInv R' r g = -(S.reducedRes j g) := by rw [hred_eq]; rfl
    rwa [← this]
  have hT'_neg : T' ⟨-(S.reducedRes j g), hD_neg⟩ = g - rieszP D.res lam r g := by
    have hsub : (⟨-(S.reducedRes j g), hD_neg⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) =
        ⟨redInv R' r g, hD'⟩ := by ext1; dsimp only; rw [hred_eq]; rfl
    rw [hsub, hT', hriesz_eq]
  have hD : S.reducedRes j g ∈ (ouDomain D.ha).prod (ouDomain D.ha) := by
    have : -(-(S.reducedRes j g)) ∈ (ouDomain D.ha).prod (ouDomain D.ha) :=
      Submodule.neg_mem _ hD_neg
    simpa using this
  refine ⟨⟨hD, ?_⟩, ?_⟩
  · have heq : (⟨-(S.reducedRes j g), hD_neg⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) =
        -(⟨S.reducedRes j g, hD⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) := by ext1; rfl
    rw [heq, map_neg] at hT'_neg
    have hneg : T' ⟨S.reducedRes j g, hD⟩ = -(g - rieszP D.res lam r g) := neg_eq_iff_eq_neg.mp hT'_neg
    rw [S.hpsi_riesz j g] at hneg
    simpa [T'] using hneg
  · have h1 := congrArg (fun L : H2Space a →L[ℂ] H2Space a => L g) hmul0
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, neg_apply, map_neg,
      zero_apply, neg_eq_zero] at h1
    rw [S.hpsi_riesz j (S.reducedRes j g)] at h1
    exact (smul_eq_zero.mp h1).resolve_right (fiveMode_phi_ne_zero S j)

/-! ### 3. Literal `Need.*` propositions for uncounted Parts III–IV facts on `PF` -/

namespace Need

/-- **Uncounted Parts III–IV regularity (`ampparamv4:domain`, `centralgraphv4:rows`,
`pinmodesv4:theorem`, `frozenallv4:five`, `rc9:reg`):**
`PF` is a pointwise-indexed `ProfileFamily`; these are the literal `C¹`-in-`β` and classical
eigenfunction regularity properties of the five modes on `[β₀, ∞)`. -/
def mode_classical_C1 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) : Prop :=
  ∃ β₀ : ℝ, βmin ≤ β₀ ∧
    ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      let a := refA ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      -- (1) Pointwise `C²` eigen-equations and `β`-differentiability of `S.phiU/V i`
      (∀ i : ModeIdx,
        (∀ x : ℝ,
          DifferentiableAt ℝ (S.phiU i) x ∧ DifferentiableAt ℝ (deriv (S.phiU i)) x ∧
          DifferentiableAt ℝ (S.phiV i) x ∧ DifferentiableAt ℝ (deriv (S.phiV i)) x ∧
          linOpPtU ν β (S.phiU i) (S.phiV i) x = S.eig i * S.phiU i x ∧
          linOpPtV ν β (S.phiU i) (S.phiV i) x = S.eig i * S.phiV i x ∧
          DifferentiableAt ℝ (fun β' => if h : βmin ≤ β' then (PF.five β' h).phiU i x else 0) β ∧
          DifferentiableAt ℝ (fun β' => if h : βmin ≤ β' then (PF.five β' h).phiV i x else 0) β) ∧
        MemLp (fun x => (phiDotU PF β i x : ℂ)) 2 (ouMeasure a) ∧
        MemLp (fun x => (phiDotV PF β i x : ℂ)) 2 (ouMeasure a)) ∧
      -- (2) `psiDotFn PF β i` linearity, moving biorthogonality, and differentiated eigen-relation
      (∀ i : ModeIdx,
        (∀ u₁ v₁ u₂ v₂ : ℝ → ℝ,
          MemLp (fun x => (u₁ x : ℂ)) 2 (ouMeasure a) → MemLp (fun x => (v₁ x : ℂ)) 2 (ouMeasure a) →
          MemLp (fun x => (u₂ x : ℂ)) 2 (ouMeasure a) → MemLp (fun x => (v₂ x : ℂ)) 2 (ouMeasure a) →
          psiDotFn PF β i (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) =
            psiDotFn PF β i u₁ v₁ + psiDotFn PF β i u₂ v₂) ∧
        (∀ (c : ℝ) (u v : ℝ → ℝ),
          MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) → MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
          psiDotFn PF β i (fun x => c * u x) (fun x => c * v x) = c * psiDotFn PF β i u v) ∧
        (∀ j : ModeIdx,
          psiDotFn PF β i (S.phiU j) (S.phiV j) = -(S.psiFn i (phiDotU PF β j) (phiDotV PF β j))) ∧
        (∀ (u v : ℝ → ℝ),
          MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) → MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
          let RX : H2Space a := (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))
          let SjR := S.reducedRes i RX
          let SjRu := fun x => (ouRep D.ha SjR.1 |x|).re
          let SjRv := fun x => (ouRep D.ha SjR.2 |x|).re
          psiDotFn PF β i (fun x => -(u x - S.psiFn i u v * S.phiU i x))
            (fun x => -(v x - S.psiFn i u v * S.phiV i x)) =
            -(S.psiFn i (linOpDotPtU ν β SjRu SjRv) (linOpDotPtV ν β SjRu SjRv)))) ∧
      -- (3) Product rule and left-eigenrow action along any `ChartCtx` classical trajectory
      (∀ {ρ : ℕ} {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ} {y : ChartTraj} {s₀ S₁ s : ℝ},
        2 ≤ ρ → 0 < R → IsPhysCutoff R χ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S₁ →
        (∀ t ∈ Icc s₀ S₁, β₀ ≤ y.β t) →
        s ∈ Ioo s₀ S₁ → ∀ (hβeq : y.β s = β),
        let hβs : βmin ≤ y.β s := hβeq.symm ▸ hβ
        let ys := y.state s
        let Uu := ys.augUu ν ρ χ F
        let Uv := ys.augUv ν ρ χ T
        let gu := y.sourceGU_u' ν ρ χ F T (Icc s₀ S₁) s
        let gv := y.sourceGU_v' ν ρ χ F T (Icc s₀ S₁) s
        MemLp (fun x => (Uu x : ℂ)) 2 (ouMeasure a) ∧
        MemLp (fun x => (Uv x : ℂ)) 2 (ouMeasure a) ∧
        MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure a) ∧
        MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure a) ∧
        (∀ i ∈ centralModes,
          HasDerivAt (fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht i else 0)
            ((S.eig i + ys.eps ν ρ) * ys.modeQ PF ρ χ F T hβs i +
              S.psiFn i gu gv + ys.speedE ν ρ * psiDotFn PF β i Uu Uv) s) ∧
        (∀ j ∈ unstableModes,
          let Js := y.factorJ ν ρ s₀ s
          let barRu := fun x => ys.remRu PF ρ χ F T hβs x / Js
          let barRv := fun x => ys.remRv PF ρ χ F T hβs x / Js
          HasDerivAt (fun t => if ht : βmin ≤ y.β t then
              (PF.five (y.β t) ht).psiFn j
                (fun x => (y.state t).remRu PF ρ χ F T ht x / y.factorJ ν ρ s₀ t)
                (fun x => (y.state t).remRv PF ρ χ F T ht x / y.factorJ ν ρ s₀ t)
              else 0)
            (S.eig j * S.psiFn j barRu barRv +
              S.psiFn j (dividedH_u' PF ρ χ F T y (Icc s₀ S₁) s₀ s hβs)
                (dividedH_v' PF ρ χ F T y (Icc s₀ S₁) s₀ s hβs) +
              ys.speedE ν ρ * psiDotFn PF β j barRu barRv) s))

/-- **Uncounted Parts III–IV Hilbert-space lift (`rc9:reg` + `ampparamv4:domain`):**
Along a classical `ChartCtx` trajectory satisfying `ExactGaugeH3`, the divided filtered state
`barState t = (W̄_t, k̄_t)` solves the frozen augmented differential equation
`barState' = B_s barState + 𝔉_s(t)` in `AugSpace a_s` on `Ioo s₀ S`, is continuous at `s₀⁺`,
and its causal forcing `fCausal` is integrable on `Icc s₀ s` (from the `O((t - s₀)^{-1/2})`
parabolic smoothing of first spatial derivatives in `frozenForcingF'`). -/
def aug_classical_duhamel {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (R : ℝ) (χ : ℝ → ℝ) : Prop :=
  2 ≤ ρ → 0 < R → IsPhysCutoff R χ →
  ∃ β₀ : ℝ, βmin ≤ β₀ ∧
    ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
      (∀ t ∈ Icc s₀ S, β₀ ≤ y.β t) →
      ExactGaugeH3 PF ρ χ F T y s₀ S →
      ∀ s ∈ Ioo s₀ S, ∀ hβs : βmin ≤ y.β s,
        let as := refA ν (y.β s)
        let Ds := PF.coupled (y.β s) hβs
        let Ss := PF.five (y.β s) hβs
        let barState : ℝ → AugSpace as := fun t =>
          if ht : βmin ≤ y.β t then
            let Jt := y.factorJ ν ρ s₀ t
            ((R10.toLpOU as (fun x => ((y.state t).filtWu PF ρ χ F T ht x / Jt : ℂ)),
              R10.toLpOU as (fun x => ((y.state t).filtWv PF ρ χ F T ht x / Jt : ℂ))),
             ((y.k t / Jt : ℝ) : ℂ))
          else (0, 0)
        let G : ℝ → AugSpace as := fun t =>
          if ht : βmin ≤ y.β t then frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht else 0
        (∃ hxD : ∀ t ∈ Ioo s₀ S, barState t ∈ SemigroupReal.augDom Ds.ha,
          ∀ t (ht : t ∈ Ioo s₀ S),
            HasDerivAt barState (Ss.augLinOp ⟨barState t, hxD t ht⟩ + G t) t) ∧
        ContinuousOn G (Ioo s₀ S) ∧
        ContinuousWithinAt barState (Ici s₀) s₀ ∧
        IntegrableOn (fun t => Ss.causalKernel (s - t) (G t)) (Icc s₀ s)

end Need

/-! ### 4. #28 Lemma `fimiv7:projected` (`fimiv7_projected_statement'`) -/

/-- Clean version of `linOpPtU/V` linearity when the subtracted function is globally differentiable. -/
lemma linOpPtU_sub_global {ν β : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ} {x : ℝ}
    (hu₁ : ∀ z, DifferentiableAt ℝ u₁ z) (hu₂ : ∀ z, DifferentiableAt ℝ u₂ z)
    (hdu₁ : DifferentiableAt ℝ (deriv u₁) x) (hdu₂ : DifferentiableAt ℝ (deriv u₂) x) :
    linOpPtU ν β (fun z => u₁ z - u₂ z) (fun z => v₁ z - v₂ z) x =
      linOpPtU ν β u₁ v₁ x - linOpPtU ν β u₂ v₂ x := by
  unfold linOpPtU
  have hdeq : deriv (fun z => u₁ z - u₂ z) = fun z => deriv u₁ z - deriv u₂ z :=
    funext fun z => ((hu₁ z).hasDerivAt.sub (hu₂ z).hasDerivAt).deriv
  rw [hdeq]
  have hd2 : deriv (fun z => deriv u₁ z - deriv u₂ z) x = deriv (deriv u₁) x - deriv (deriv u₂) x :=
    (hdu₁.hasDerivAt.sub hdu₂.hasDerivAt).deriv
  rw [hd2]; ring

lemma linOpPtV_sub_global {ν β : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ} {x : ℝ}
    (hv₁ : ∀ z, DifferentiableAt ℝ v₁ z) (hv₂ : ∀ z, DifferentiableAt ℝ v₂ z)
    (hdv₁ : DifferentiableAt ℝ (deriv v₁) x) (hdv₂ : DifferentiableAt ℝ (deriv v₂) x) :
    linOpPtV ν β (fun z => u₁ z - u₂ z) (fun z => v₁ z - v₂ z) x =
      linOpPtV ν β u₁ v₁ x - linOpPtV ν β u₂ v₂ x := by
  unfold linOpPtV
  have hdeq : deriv (fun z => v₁ z - v₂ z) = fun z => deriv v₁ z - deriv v₂ z :=
    funext fun z => ((hv₁ z).hasDerivAt.sub (hv₂ z).hasDerivAt).deriv
  rw [hdeq]
  have hd2 : deriv (fun z => deriv v₁ z - deriv v₂ z) x = deriv (deriv v₁) x - deriv (deriv v₂) x :=
    (hdv₁.hasDerivAt.sub hdv₂.hasDerivAt).deriv
  rw [hd2]; ring

lemma linOpPtU_const_mul {ν β c : ℝ} {u v : ℝ → ℝ} {x : ℝ} :
    linOpPtU ν β (fun z => c * u z) (fun z => c * v z) x = c * linOpPtU ν β u v x := by
  unfold linOpPtU
  have h1 : deriv (fun z => c * u z) = fun z => c * deriv u z := funext fun z => deriv_const_mul_field c
  rw [h1, deriv_const_mul_field c]; ring

lemma linOpPtV_const_mul {ν β c : ℝ} {u v : ℝ → ℝ} {x : ℝ} :
    linOpPtV ν β (fun z => c * u z) (fun z => c * v z) x = c * linOpPtV ν β u v x := by
  unfold linOpPtV
  have h1 : deriv (fun z => c * v z) = fun z => c * deriv v z := funext fun z => deriv_const_mul_field c
  rw [h1, deriv_const_mul_field c]; ring

lemma linOpPtU_div_const {ν β c : ℝ} {u v : ℝ → ℝ} {x : ℝ} :
    linOpPtU ν β (fun z => u z / c) (fun z => v z / c) x = linOpPtU ν β u v x / c := by
  have heq1 : (fun z => u z / c) = (fun z => c⁻¹ * u z) := funext fun z => by ring
  have heq2 : (fun z => v z / c) = (fun z => c⁻¹ * v z) := funext fun z => by ring
  rw [heq1, heq2, linOpPtU_const_mul]; ring

lemma linOpPtV_div_const {ν β c : ℝ} {u v : ℝ → ℝ} {x : ℝ} :
    linOpPtV ν β (fun z => u z / c) (fun z => v z / c) x = linOpPtV ν β u v x / c := by
  have heq1 : (fun z => u z / c) = (fun z => c⁻¹ * u z) := funext fun z => by ring
  have heq2 : (fun z => v z / c) = (fun z => c⁻¹ * v z) := funext fun z => by ring
  rw [heq1, heq2, linOpPtV_const_mul]; ring

set_option maxHeartbeats 1200000 in
/-- **#28 Lemma `fimiv7:projected` (Projected remainder and filter equations, paper line 25966).**
Proved from `cutresv6_identity_statement'` (Track EVI) and `Need.mode_classical_C1 PF`. -/
theorem fimiv7_projected_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (R : ℝ) (χ : ℝ → ℝ)
    (hcut : cutresv6_identity_statement' ν ρ R χ)
    (hC1 : Need.mode_classical_C1 PF) :
    fimiv7_projected_statement' PF ρ R χ := by
  intro hρ hR hχ
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨βcut, _hβcut1, hcut_eq⟩ := hcut PF.hν1 PF.hν2 hρ hR hχ
  obtain ⟨βm, hβm_ge, hm⟩ := hC1
  obtain ⟨βFa, _hβFa1, hFa_ell⟩ := refColAt_ouRep_and_ell_eq_one PF.hwPin
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  obtain ⟨βraw, _hβraw1, hraw⟩ := coldtraj_raw_of_chartCtx
  obtain ⟨βst, hst⟩ := steady_profile_family canonColdFamily
  obtain ⟨βF, _hβF1, hF⟩ := refA_facts_eventually
  set βstar : ℝ := max (max (max βm βcut) (max βFa βC))
    (max (max βraw βst) (max βF (2 * (1 + |innerC0|) + 2)))
  have hβstar_ge_min : βmin ≤ βstar :=
    le_trans hβm_ge (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨βstar, hβstar_ge_min, fun F₀ T₀ F T τmax y s₀ S hctx hβ_ge hH3 s hs hβ => ?_⟩
  have hs_cc : s ∈ Icc s₀ S := Ioo_subset_Icc_self hs
  have hβs_star : βstar ≤ y.β s := hβ_ge s hs_cc
  have hβ_cut : ∀ t ∈ Icc s₀ S, βcut ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) (hβ_ge t ht)
  have hβ_m : ∀ t ∈ Icc s₀ S, βm ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) (hβ_ge t ht)
  have hβ_C : ∀ t ∈ Icc s₀ S, βC ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) (hβ_ge t ht)
  have hβ_Fa : βFa ≤ y.β s :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβs_star
  have hβ_raw : βraw ≤ y.β s :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβs_star
  have hβ_st : βst ≤ y.β s :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβs_star
  have hβ_F : βF ≤ y.β s :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβs_star
  have hβ_c0 : 2 * (1 + |innerC0|) + 2 ≤ y.β s :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβs_star
  -- Basic data at time `s`
  set ys := y.state s
  set P := ys.P ν
  set ε := ys.eps ν ρ
  set J := y.factorJ ν ρ s₀ s
  set Ss := PF.five (y.β s) hβ
  set Ru := ys.remRu PF ρ χ F T hβ
  set Rv := ys.remRv PF ρ χ F T hβ
  set Wu := ys.filtWu PF ρ χ F T hβ
  set Wv := ys.filtWv PF ρ χ F T hβ
  have hJ_pos : 0 < J := Real.exp_pos _
  have hC_cont : ∀ β ≥ βC, ContinuousAt (refA ν) β ∧ ContinuousAt (refMu ν) β := fun β hβ' => by
    obtain ⟨_, _, _, _, da, _, _, _, _, dμ, _, _, _⟩ := hC β hβ' ν hν
    exact ⟨da.continuousAt, dμ.continuousAt⟩
  have hceps : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) :=
    chartPathCtx_continuousOn_eps hctx.toChartPathCtx hC_cont hβ_C
  have hdJ : HasDerivAt (fun t => y.factorJ ν ρ s₀ t) (ε * J) s :=
    (chartPathCtx_hasDerivWithinAt_factorJ hctx.s₀_lt_s₁ hceps hs_cc).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  have hdβ : HasDerivAt y.β (y.β s * ys.speedE ν ρ) s :=
    (hctx.deriv_β s hs_cc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  -- (1) `(fimiv7:keq)` for `y.k`
  have hdk : HasDerivAt y.k (P * (pinFnAt wPin ν (y.β s) Ru Rv - y.k s)) s :=
    (hH3.2.2.1 s hs_cc hβ).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  -- Global `C²` regularity of `profF, profW, refFaU, refFaV, augUu, augUv` at time `s`
  have hSt := hst (y.β s) hβ_st ν hν
  have hν_pos : 0 < ν := by linarith [PF.hν1]
  have hsteady_ev : ∀ z : ℝ,
      HasDerivAt (profF ν (y.β s)) (profF' ν (y.β s) z) z ∧
      HasDerivAt (profF' ν (y.β s)) (steadyF2 (refA ν (y.β s)) (refMu ν (y.β s)) ν
        (asmF canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
        (asmF' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
        (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν)) |z|) z ∧
      HasDerivAt (profW ν (y.β s)) (profW' ν (y.β s) z) z ∧
      HasDerivAt (profW' ν (y.β s)) (steadyW2 (refA ν (y.β s)) ν
        (asmF canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
        (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
        (asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν)) |z|) z := fun z => by
    have h1 := steady_even hSt hν_pos z
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1⟩
  have hFaU_C2 : (∀ z, DifferentiableAt ℝ (refFaU ν (y.β s)) z) ∧
      (∀ z, DifferentiableAt ℝ (deriv (refFaU ν (y.β s))) z) := by
    let f2 : ℝ → ℝ := fun z => (refA ν (y.β s) * z * profF' ν (y.β s) z -
        (refMu ν (y.β s) - Real.exp (profW ν (y.β s) z)) * profF ν (y.β s) z) / ν
    have hf2_eq : ∀ z, steadyF2 (refA ν (y.β s)) (refMu ν (y.β s)) ν
        (asmF canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
        (asmF' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
        (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν)) |z| = f2 z := fun z => by
      unfold steadyF2; dsimp only [f2]
      have h1 : |z| * asmF' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) |z| =
          z * profF' ν (y.β s) z := (mul_oddExt _ z).symm
      rw [mul_assoc, h1, ← mul_assoc]; rfl
    have hFaU1 : ∀ z, HasDerivAt (refFaU ν (y.β s)) (-(profF' ν (y.β s) z + z * f2 z)) z := fun z => by
      have h1 := ((hasDerivAt_id z).mul ((hsteady_ev z).2.1.congr_deriv (hf2_eq z))).neg
      exact h1.congr_deriv (by dsimp only [id]; ring)
    have hderiv_eq : deriv (refFaU ν (y.β s)) = fun z => -(profF' ν (y.β s) z + z * f2 z) :=
      funext fun z => (hFaU1 z).deriv
    refine ⟨fun z => (hFaU1 z).differentiableAt, fun z => ?_⟩
    rw [hderiv_eq]
    have hf2_diff : DifferentiableAt ℝ f2 z := by
      dsimp only [f2]
      refine (((differentiableAt_const _).mul differentiableAt_id).mul
        (hsteady_ev z).2.1.differentiableAt |>.sub
        (((differentiableAt_const _).sub ((hsteady_ev z).2.2.1.differentiableAt.exp)).mul
          (hsteady_ev z).1.differentiableAt)).div_const ν
    exact ((hsteady_ev z).2.1.differentiableAt.add (differentiableAt_id.mul hf2_diff)).neg
  have hFaV_C2 : (∀ z, DifferentiableAt ℝ (refFaV ν (y.β s)) z) ∧
      (∀ z, DifferentiableAt ℝ (deriv (refFaV ν (y.β s))) z) := by
    let w2 : ℝ → ℝ := fun z => refA ν (y.β s) * z * profW' ν (y.β s) z -
        1 / ν * Real.exp (profW ν (y.β s) z) * profF ν (y.β s) z + 2 * refA ν (y.β s)
    have hw2_eq : ∀ z, steadyW2 (refA ν (y.β s)) ν
        (asmF canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
        (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
        (asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν)) |z| = w2 z := fun z => by
      unfold steadyW2; dsimp only [w2]
      have h1 : |z| * asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) |z| =
          z * profW' ν (y.β s) z := (mul_oddExt _ z).symm
      rw [mul_assoc, h1, ← mul_assoc]; rfl
    have hFaV1 : ∀ z, HasDerivAt (refFaV ν (y.β s)) (-(profW' ν (y.β s) z + z * w2 z)) z := fun z => by
      have h1 := ((hasDerivAt_id z).mul ((hsteady_ev z).2.2.2.congr_deriv (hw2_eq z))).neg.sub_const 2
      exact h1.congr_deriv (by dsimp only [id]; ring)
    have hderiv_eq : deriv (refFaV ν (y.β s)) = fun z => -(profW' ν (y.β s) z + z * w2 z) :=
      funext fun z => (hFaV1 z).deriv
    refine ⟨fun z => (hFaV1 z).differentiableAt, fun z => ?_⟩
    rw [hderiv_eq]
    have hw2_diff : DifferentiableAt ℝ w2 z := by
      dsimp only [w2]
      refine ((((differentiableAt_const _).mul differentiableAt_id).mul
        (hsteady_ev z).2.2.2.differentiableAt).sub
        (((differentiableAt_const _).mul ((hsteady_ev z).2.2.1.differentiableAt.exp)).mul
          (hsteady_ev z).1.differentiableAt)).add (differentiableAt_const _)
    exact ((hsteady_ev z).2.2.2.differentiableAt.add (differentiableAt_id.mul hw2_diff)).neg
  have haug_C2 :
      (∀ z, DifferentiableAt ℝ (ys.augUu ν ρ χ F) z) ∧
      (∀ z, DifferentiableAt ℝ (deriv (ys.augUu ν ρ χ F)) z) ∧
      (∀ z, DifferentiableAt ℝ (ys.augUv ν ρ χ T) z) ∧
      (∀ z, DifferentiableAt ℝ (deriv (ys.augUv ν ρ χ T)) z) := by
    have hχ_c : ContDiff ℝ ∞ (fun z => χ (ys.lam ρ * z)) :=
      hχ.1.comp (contDiff_const.mul contDiff_id)
    have hχ_d1 : ∀ z, DifferentiableAt ℝ (fun z => χ (ys.lam ρ * z)) z :=
      fun z => (hχ_c.differentiable (by simp) z)
    have hχ_d2 : ∀ z, DifferentiableAt ℝ (deriv (fun z => χ (ys.lam ρ * z))) z :=
      fun z => ((contDiff_infty_deriv hχ_c).differentiable (by simp) z)
    have hraw_d : ∀ z, DifferentiableAt ℝ (ys.rawZu ν ρ F) z ∧
        DifferentiableAt ℝ (deriv (ys.rawZu ν ρ F)) z ∧
        DifferentiableAt ℝ (ys.rawZv ν ρ T) z ∧
        DifferentiableAt ℝ (deriv (ys.rawZv ν ρ T)) z := fun z => by
      obtain ⟨_, ⟨hu1, hu2, _⟩, ⟨hv1, hv2, _⟩, _⟩ := hraw hν hρ hctx s hs hβ_raw z
      exact ⟨hu1.differentiableAt, hu2.differentiableAt, hv1.differentiableAt, hv2.differentiableAt⟩
    have hUu_d1 : ∀ z, DifferentiableAt ℝ (ys.augUu ν ρ χ F) z := fun z => by
      unfold ChartState.augUu ChartState.cutVu
      exact ((hχ_d1 z).mul (hraw_d z).1).add ((differentiableAt_const _).mul (hFaU_C2.1 z))
    have hUv_d1 : ∀ z, DifferentiableAt ℝ (ys.augUv ν ρ χ T) z := fun z => by
      unfold ChartState.augUv ChartState.cutVv
      exact ((hχ_d1 z).mul (hraw_d z).2.2.1).add ((differentiableAt_const _).mul (hFaV_C2.1 z))
    have hUu_d2 : ∀ z, DifferentiableAt ℝ (deriv (ys.augUu ν ρ χ F)) z := fun z => by
      have heq : deriv (ys.augUu ν ρ χ F) = fun w =>
          deriv (fun t => χ (ys.lam ρ * t)) w * ys.rawZu ν ρ F w +
            χ (ys.lam ρ * w) * deriv (ys.rawZu ν ρ F) w +
            ys.b * deriv (refFaU ν (y.β s)) w := funext fun w => by
        unfold ChartState.augUu ChartState.cutVu
        exact ((((hχ_d1 w).hasDerivAt.mul (hraw_d w).1.hasDerivAt).add
          ((hFaU_C2.1 w).hasDerivAt.const_mul ys.b))).deriv
      rw [heq]
      exact (((hχ_d2 z).mul (hraw_d z).1).add ((hχ_d1 z).mul (hraw_d z).2.1)).add
        ((differentiableAt_const _).mul (hFaU_C2.2 z))
    have hUv_d2 : ∀ z, DifferentiableAt ℝ (deriv (ys.augUv ν ρ χ T)) z := fun z => by
      have heq : deriv (ys.augUv ν ρ χ T) = fun w =>
          deriv (fun t => χ (ys.lam ρ * t)) w * ys.rawZv ν ρ T w +
            χ (ys.lam ρ * w) * deriv (ys.rawZv ν ρ T) w +
            ys.b * deriv (refFaV ν (y.β s)) w := funext fun w => by
        unfold ChartState.augUv ChartState.cutVv
        exact ((((hχ_d1 w).hasDerivAt.mul (hraw_d w).2.2.1.hasDerivAt).add
          ((hFaV_C2.1 w).hasDerivAt.const_mul ys.b))).deriv
      rw [heq]
      exact (((hχ_d2 z).mul (hraw_d z).2.2.1).add ((hχ_d1 z).mul (hraw_d z).2.2.2)).add
        ((differentiableAt_const _).mul (hFaV_C2.2 z))
    exact ⟨hUu_d1, hUu_d2, hUv_d1, hUv_d2⟩
  obtain ⟨hphi_cl, hpsi_cl, htraj⟩ := hm (y.β s) hβ (hβ_m s hs_cc)
  -- (2) `P * (ℓ R - k) = P * ℓ W` using continuity of `Rv` and `refFaV` on `ℝ`
  have hden_ne : R10.pinNormDenom wPin P (profW' ν (y.β s)) ≠ 0 :=
    (hFa_ell Ss hβ_Fa).2.1
  have hpin_Fa : pinFnAt wPin ν (y.β s) (refFaU ν (y.β s)) (refFaV ν (y.β s)) = 1 := by
    unfold pinFnAt R10.pinNormDenom
    exact div_self hden_ne
  have hP_big : 2 * (1 + |innerC0|) < P := by
    have F_s := hF (y.β s) hβ_F ν hν
    have hP_eq' : P = refP ν (y.β s) := rfl
    rw [hP_eq']
    linarith [F_s.2.2.2.2.1]
  have hP_pos : 0 < P := by linarith [abs_nonneg innerC0]
  have hcont_Rv : Continuous Rv := by
    unfold Rv ChartState.remRv
    exact ((continuous_iff_continuousAt.mpr fun z => (haug_C2.2.2.1 z).continuousAt).sub
      (continuous_const.mul (continuous_iff_continuousAt.mpr fun z => ((hphi_cl .weak).1 z).2.2.1.continuousAt))).sub
      (continuous_const.mul (continuous_iff_continuousAt.mpr fun z => ((hphi_cl .amp).1 z).2.2.1.continuousAt))
  have hcont_FaV : Continuous (refFaV ν (y.β s)) :=
    continuous_iff_continuousAt.mpr fun z => (hFaV_C2.1 z).continuousAt
  have hint_pin : ∀ g : ℝ → ℝ, Continuous g →
      IntegrableOn (fun x => wPin (innerC0 + P * (x - 1)) * g x) (Ioi 0) := fun g hg => by
    let xL := 1 + (-1 - innerC0) / P
    let xR := 1 + (1 - innerC0) / P
    have h1 : IntegrableOn (fun x => wPin (innerC0 + P * (x - 1)) * g x) (Icc xL xR) :=
      ((PF.hwPin.1.continuous.comp (continuous_const.add (continuous_const.mul
        (continuous_id.sub continuous_const)))).mul hg).continuousOn.integrableOn_Icc
    have h2 : IntegrableOn (fun x => (Icc xL xR).indicator
        (fun y => wPin (innerC0 + P * (y - 1)) * g y) x) (Ioi 0) :=
      (h1.integrable_indicator measurableSet_Icc).integrableOn
    refine h2.congr_fun (fun x _ => ?_) measurableSet_Ioi
    by_cases hx : x ∈ Icc xL xR
    · simp [hx]
    · simp only [Set.indicator, hx, ↓reduceIte]
      have hge : 1 ≤ |innerC0 + P * (x - 1)| := by
        by_contra hlt
        push Not at hlt
        apply hx
        have ⟨ha1, ha2⟩ := abs_lt.mp hlt
        constructor
        · dsimp only [xL]; have := (div_le_iff₀' hP_pos).mpr (show -1 - innerC0 ≤ P * (x - 1) by linarith); linarith
        · dsimp only [xR]; have := (le_div_iff₀' hP_pos).mpr (show P * (x - 1) ≤ 1 - innerC0 by linarith); linarith
      rw [PF.hwPin.2.1 _ hge, zero_mul]
  have hkeq_W : P * (pinFnAt wPin ν (y.β s) Ru Rv - y.k s) = P * pinFnAt wPin ν (y.β s) Wu Wv := by
    have hsub : pinFnAt wPin ν (y.β s) Wu Wv = pinFnAt wPin ν (y.β s) Ru Rv - y.k s := by
      have hpin_sub : pinFnAt wPin ν (y.β s) Wu Wv =
          pinFnAt wPin ν (y.β s) Ru Rv - y.k s * pinFnAt wPin ν (y.β s) (refFaU ν (y.β s)) (refFaV ν (y.β s)) := by
        unfold pinFnAt pinRaw
        have hP_eq : refP ν (y.β s) = P := rfl
        have hrew : (fun x => wPin (innerC0 + refP ν (y.β s) * (x - 1)) * Wv x) =
            (fun x => wPin (innerC0 + refP ν (y.β s) * (x - 1)) * Rv x -
              y.k s * (wPin (innerC0 + refP ν (y.β s) * (x - 1)) * refFaV ν (y.β s) x)) :=
          funext fun x => by dsimp only [Wv, Rv, ys, ChartTraj.state]; unfold ChartState.filtWv; ring
        rw [hrew, hP_eq, integral_sub (hint_pin Rv hcont_Rv) ((hint_pin (refFaV ν (y.β s)) hcont_FaV).const_mul (y.k s)),
          integral_const_mul]
        ring
      rw [hpin_sub, hpin_Fa, mul_one]
    rw [hsub]
  -- (3) Divided `k̄` equation `(fimiv7:divided)`
  have hdkbar : HasDerivAt (fun t => y.k t / y.factorJ ν ρ s₀ t)
      (P * pinFnAt wPin ν (y.β s) (fun x => Wu x / J) (fun x => Wv x / J) - ε * (y.k s / J)) s := by
    have h1 := projected_kbar hdk hdJ hJ_pos.ne'
    refine h1.congr_deriv ?_
    rw [hkeq_W]
    have hpin_div : pinFnAt wPin ν (y.β s) (fun x => Wu x / J) (fun x => Wv x / J) =
        pinFnAt wPin ν (y.β s) Wu Wv / J := by
      unfold pinFnAt pinRaw
      have : (fun x => wPin (innerC0 + refP ν (y.β s) * (x - 1)) * (Wv x / J)) =
          (fun x => J⁻¹ * (wPin (innerC0 + refP ν (y.β s) * (x - 1)) * Wv x)) :=
        funext fun x => by ring
      rw [this, integral_const_mul]; ring
    rw [hpin_div]; ring
  -- (4) Pointwise `(fimiv7:Req)` and `(fimiv7:divided)`
  obtain ⟨hUu_m, hUv_m, hgu_m, hgv_m, hq_deriv, _⟩ :=
    htraj hρ hR hχ hctx hβ_m hs rfl
  have hcut_s := hcut_eq F₀ T₀ F T τmax y s₀ S hctx hβ_cut s hs
  refine ⟨hdk, hkeq_W, hdkbar, fun x => ?_⟩
  have hU_deriv := hcut_s x
  -- Differentiability of `q_i(t)` and `φ_i(y.β t, x)` at `t = s`
  have hφu_d : ∀ i ∈ centralModes,
      HasDerivAt (fun t => if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiU i x else 0)
        (ys.speedE ν ρ * phiDotU PF (y.β s) i x) s := fun i _ => by
    have hd_β := ((hphi_cl i).1 x).2.2.2.2.2.2.1.hasDerivAt
    have hcomp := hd_β.comp s hdβ
    refine hcomp.congr_deriv ?_
    unfold phiDotU refDot; ring
  have hφv_d : ∀ i ∈ centralModes,
      HasDerivAt (fun t => if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiV i x else 0)
        (ys.speedE ν ρ * phiDotV PF (y.β s) i x) s := fun i _ => by
    have hd_β := ((hphi_cl i).1 x).2.2.2.2.2.2.2.hasDerivAt
    have hcomp := hd_β.comp s hdβ
    refine hcomp.congr_deriv ?_
    unfold phiDotV refDot; ring
  -- Express `remRu` and `remRv` as `Uu - q_weak * φ_weak - q_amp * φ_amp` on `Ioo s₀ S`
  have hRu_ev : (fun t => if ht : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T ht x else 0) =ᶠ[𝓝 s]
      (fun t => (y.state t).augUu ν ρ χ F x -
        (if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .weak else 0) *
          (if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiU .weak x else 0) -
        (if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .amp else 0) *
          (if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiU .amp x else 0)) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    have hβt : βmin ≤ y.β t := le_trans hβstar_ge_min (hβ_ge t (Ioo_subset_Icc_self ht))
    simp only [hβt, ↓reduceDIte, ChartState.remRu]; rfl
  have hRv_ev : (fun t => if ht : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T ht x else 0) =ᶠ[𝓝 s]
      (fun t => (y.state t).augUv ν ρ χ T x -
        (if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .weak else 0) *
          (if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiV .weak x else 0) -
        (if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .amp else 0) *
          (if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiV .amp x else 0)) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    have hβt : βmin ≤ y.β t := le_trans hβstar_ge_min (hβ_ge t (Ioo_subset_Icc_self ht))
    simp only [hβt, ↓reduceDIte, ChartState.remRv]; rfl
  -- Linearity of `psiDotFn PF (y.β s) i` on `U = R + q_weak φ_weak + q_amp φ_amp`
  have hphi_mem : ∀ i : ModeIdx,
      MemLp (fun z => (Ss.phiU i z : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
      MemLp (fun z => (Ss.phiV i z : ℂ)) 2 (ouMeasure (refA ν (y.β s))) := fun i => by
    have hdom : R10.pairFormDomain (PF.coupled (y.β s) hβ).ha (Ss.phi i : H2Space (refA ν (y.β s))) :=
      R10.pairFormDomain.of_ouDomain (Ss.phi i).2
    refine ⟨?_, ?_⟩
    · have hae : (fun z => (Ss.phiU i z : ℂ)) =ᵐ[ouMeasure (refA ν (y.β s))]
          (Ss.phi i : H2Space (refA ν (y.β s))).1 := by
        filter_upwards [(ouRep_spec _ hdom.1).2.1, ouMeasure_ae_pos _] with z hrep hz
        unfold FiveModeData.phiU; rw [abs_of_pos hz, hrep]
        apply Complex.ext
        · simp
        · exact (Ss.hphi_real i z hz.le).1.symm
      exact (Lp.memLp _).ae_eq hae.symm
    · have hae : (fun z => (Ss.phiV i z : ℂ)) =ᵐ[ouMeasure (refA ν (y.β s))]
          (Ss.phi i : H2Space (refA ν (y.β s))).2 := by
        filter_upwards [(ouRep_spec _ hdom.2).2.1, ouMeasure_ae_pos _] with z hrep hz
        unfold FiveModeData.phiV; rw [abs_of_pos hz, hrep]
        apply Complex.ext
        · simp
        · exact (Ss.hphi_real i z hz.le).2.symm
      exact (Lp.memLp _).ae_eq hae.symm
  have hR_mem : MemLp (fun z => (Ru z : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
      MemLp (fun z => (Rv z : ℂ)) 2 (ouMeasure (refA ν (y.β s))) := by
    refine ⟨?_, ?_⟩
    · have heq : (fun z => (Ru z : ℂ)) = (fun z => (ys.augUu ν ρ χ F z : ℂ) -
          (ys.modeQ PF ρ χ F T hβ .weak : ℂ) * (Ss.phiU .weak z : ℂ) -
          (ys.modeQ PF ρ χ F T hβ .amp : ℂ) * (Ss.phiU .amp z : ℂ)) :=
        funext fun z => by
          dsimp only [Ru, Ss]; unfold ChartState.remRu
          change ((ys.augUu ν ρ χ F z - ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak z -
            ys.modeQ PF ρ χ F T hβ .amp * Ss.phiU .amp z : ℝ) : ℂ) = _
          push_cast; ring
      rw [heq]
      exact (hUu_m.sub ((hphi_mem .weak).1.const_mul _)).sub ((hphi_mem .amp).1.const_mul _)
    · have heq : (fun z => (Rv z : ℂ)) = (fun z => (ys.augUv ν ρ χ T z : ℂ) -
          (ys.modeQ PF ρ χ F T hβ .weak : ℂ) * (Ss.phiV .weak z : ℂ) -
          (ys.modeQ PF ρ χ F T hβ .amp : ℂ) * (Ss.phiV .amp z : ℂ)) :=
        funext fun z => by
          dsimp only [Rv, Ss]; unfold ChartState.remRv
          change ((ys.augUv ν ρ χ T z - ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak z -
            ys.modeQ PF ρ χ F T hβ .amp * Ss.phiV .amp z : ℝ) : ℂ) = _
          push_cast; ring
      rw [heq]
      exact (hUv_m.sub ((hphi_mem .weak).2.const_mul _)).sub ((hphi_mem .amp).2.const_mul _)
  have hpsiDot_U : ∀ i ∈ centralModes,
      psiDotFn PF (y.β s) i (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T) =
        psiDotFn PF (y.β s) i Ru Rv -
          ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn i (phiDotU PF (y.β s) .weak) (phiDotV PF (y.β s) .weak) -
          ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn i (phiDotU PF (y.β s) .amp) (phiDotV PF (y.β s) .amp) := by
    intro i _
    have hU_eq_u : ys.augUu ν ρ χ F = fun z => (Ru z + ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak z) +
        ys.modeQ PF ρ χ F T hβ .amp * Ss.phiU .amp z :=
      funext fun z => by dsimp only [Ru, Ss, ys, ChartTraj.state]; unfold ChartState.remRu; ring
    have hU_eq_v : ys.augUv ν ρ χ T = fun z => (Rv z + ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak z) +
        ys.modeQ PF ρ χ F T hβ .amp * Ss.phiV .amp z :=
      funext fun z => by dsimp only [Rv, Ss, ys, ChartTraj.state]; unfold ChartState.remRv; ring
    have hadd := (hpsi_cl i).1
    have hsmul := (hpsi_cl i).2.1
    have hbi := (hpsi_cl i).2.2.1
    have hm1u : MemLp (fun z => (((ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak z : ℝ) : ℂ))) 2 (ouMeasure (refA ν (y.β s))) := by
      convert (hphi_mem .weak).1.const_mul (ys.modeQ PF ρ χ F T hβ .weak : ℂ) using 1
      funext z; push_cast; ring
    have hm1v : MemLp (fun z => (((ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak z : ℝ) : ℂ))) 2 (ouMeasure (refA ν (y.β s))) := by
      convert (hphi_mem .weak).2.const_mul (ys.modeQ PF ρ χ F T hβ .weak : ℂ) using 1
      funext z; push_cast; ring
    have hm2u : MemLp (fun z => (((ys.modeQ PF ρ χ F T hβ .amp * Ss.phiU .amp z : ℝ) : ℂ))) 2 (ouMeasure (refA ν (y.β s))) := by
      convert (hphi_mem .amp).1.const_mul (ys.modeQ PF ρ χ F T hβ .amp : ℂ) using 1
      funext z; push_cast; ring
    have hm2v : MemLp (fun z => (((ys.modeQ PF ρ χ F T hβ .amp * Ss.phiV .amp z : ℝ) : ℂ))) 2 (ouMeasure (refA ν (y.β s))) := by
      convert (hphi_mem .amp).2.const_mul (ys.modeQ PF ρ χ F T hβ .amp : ℂ) using 1
      funext z; push_cast; ring
    have hmR1u : MemLp (fun z => (((Ru z + ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak z : ℝ) : ℂ))) 2 (ouMeasure (refA ν (y.β s))) := by
      convert hR_mem.1.add hm1u using 1
      funext z; simp only [Pi.add_apply]; push_cast; ring
    have hmR1v : MemLp (fun z => (((Rv z + ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak z : ℝ) : ℂ))) 2 (ouMeasure (refA ν (y.β s))) := by
      convert hR_mem.2.add hm1v using 1
      funext z; simp only [Pi.add_apply]; push_cast; ring
    have hadd1 := hadd
      (fun z => Ru z + ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak z)
      (fun z => Rv z + ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak z)
      (fun z => ys.modeQ PF ρ χ F T hβ .amp * Ss.phiU .amp z)
      (fun z => ys.modeQ PF ρ χ F T hβ .amp * Ss.phiV .amp z)
      hmR1u hmR1v hm2u hm2v
    have hadd2 := hadd Ru Rv
      (fun z => ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak z)
      (fun z => ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak z)
      hR_mem.1 hR_mem.2 hm1u hm1v
    have hsm1 := hsmul (ys.modeQ PF ρ χ F T hβ .weak) (Ss.phiU .weak) (Ss.phiV .weak)
      (hphi_mem .weak).1 (hphi_mem .weak).2
    have hsm2 := hsmul (ys.modeQ PF ρ χ F T hβ .amp) (Ss.phiU .amp) (Ss.phiV .amp)
      (hphi_mem .amp).1 (hphi_mem .amp).2
    rw [hU_eq_u, hU_eq_v, hadd1, hadd2, hsm1, hsm2, hbi .weak, hbi .amp]
    ring
  -- Check `linOpPtU ν (y.β s) Ru Rv x = linOpPtU ... Uu Uv x - q_weak λ_weak φ_weak - q_amp λ_amp φ_amp`
  have hlin_diff :
      linOpPtU ν (y.β s) Ru Rv x =
        linOpPtU ν (y.β s) (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T) x -
          ys.modeQ PF ρ χ F T hβ .weak * (Ss.eig .weak * Ss.phiU .weak x) -
          ys.modeQ PF ρ χ F T hβ .amp * (Ss.eig .amp * Ss.phiU .amp x) ∧
      linOpPtV ν (y.β s) Ru Rv x =
        linOpPtV ν (y.β s) (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T) x -
          ys.modeQ PF ρ χ F T hβ .weak * (Ss.eig .weak * Ss.phiV .weak x) -
          ys.modeQ PF ρ χ F T hβ .amp * (Ss.eig .amp * Ss.phiV .amp x) := by
    set qw := ys.modeQ PF ρ χ F T hβ .weak
    set qa := ys.modeQ PF ρ χ F T hβ .amp
    have hφw_u1 : ∀ z, DifferentiableAt ℝ (fun t => qw * Ss.phiU .weak t) z :=
      fun z => (differentiableAt_const _).mul ((hphi_cl .weak).1 z).1
    have hφa_u1 : ∀ z, DifferentiableAt ℝ (fun t => qa * Ss.phiU .amp t) z :=
      fun z => (differentiableAt_const _).mul ((hphi_cl .amp).1 z).1
    have hφw_v1 : ∀ z, DifferentiableAt ℝ (fun t => qw * Ss.phiV .weak t) z :=
      fun z => (differentiableAt_const _).mul ((hphi_cl .weak).1 z).2.2.1
    have hφa_v1 : ∀ z, DifferentiableAt ℝ (fun t => qa * Ss.phiV .amp t) z :=
      fun z => (differentiableAt_const _).mul ((hphi_cl .amp).1 z).2.2.1
    have hφw_u2 : DifferentiableAt ℝ (deriv (fun t => qw * Ss.phiU .weak t)) x := by
      have : deriv (fun t => qw * Ss.phiU .weak t) = fun t => qw * deriv (Ss.phiU .weak) t :=
        funext fun t => deriv_const_mul_field qw
      rw [this]; exact (differentiableAt_const _).mul ((hphi_cl .weak).1 x).2.1
    have hφa_u2 : DifferentiableAt ℝ (deriv (fun t => qa * Ss.phiU .amp t)) x := by
      have : deriv (fun t => qa * Ss.phiU .amp t) = fun t => qa * deriv (Ss.phiU .amp) t :=
        funext fun t => deriv_const_mul_field qa
      rw [this]; exact (differentiableAt_const _).mul ((hphi_cl .amp).1 x).2.1
    have hφw_v2 : DifferentiableAt ℝ (deriv (fun t => qw * Ss.phiV .weak t)) x := by
      have : deriv (fun t => qw * Ss.phiV .weak t) = fun t => qw * deriv (Ss.phiV .weak) t :=
        funext fun t => deriv_const_mul_field qw
      rw [this]; exact (differentiableAt_const _).mul ((hphi_cl .weak).1 x).2.2.2.1
    have hφa_v2 : DifferentiableAt ℝ (deriv (fun t => qa * Ss.phiV .amp t)) x := by
      have : deriv (fun t => qa * Ss.phiV .amp t) = fun t => qa * deriv (Ss.phiV .amp) t :=
        funext fun t => deriv_const_mul_field qa
      rw [this]; exact (differentiableAt_const _).mul ((hphi_cl .amp).1 x).2.2.2.1
    have hsub1_u1 : ∀ z, DifferentiableAt ℝ (fun t => ys.augUu ν ρ χ F t - qw * Ss.phiU .weak t) z :=
      fun z => (haug_C2.1 z).sub (hφw_u1 z)
    have hsub1_u2 : DifferentiableAt ℝ (deriv (fun t => ys.augUu ν ρ χ F t - qw * Ss.phiU .weak t)) x := by
      have : deriv (fun t => ys.augUu ν ρ χ F t - qw * Ss.phiU .weak t) =
          fun t => deriv (ys.augUu ν ρ χ F) t - deriv (fun w => qw * Ss.phiU .weak w) t :=
        funext fun t => ((haug_C2.1 t).hasDerivAt.sub (hφw_u1 t).hasDerivAt).deriv
      rw [this]; exact (haug_C2.2.1 x).sub hφw_u2
    have hsub1_v1 : ∀ z, DifferentiableAt ℝ (fun t => ys.augUv ν ρ χ T t - qw * Ss.phiV .weak t) z :=
      fun z => (haug_C2.2.2.1 z).sub (hφw_v1 z)
    have hsub1_v2 : DifferentiableAt ℝ (deriv (fun t => ys.augUv ν ρ χ T t - qw * Ss.phiV .weak t)) x := by
      have : deriv (fun t => ys.augUv ν ρ χ T t - qw * Ss.phiV .weak t) =
          fun t => deriv (ys.augUv ν ρ χ T) t - deriv (fun w => qw * Ss.phiV .weak w) t :=
        funext fun t => ((haug_C2.2.2.1 t).hasDerivAt.sub (hφw_v1 t).hasDerivAt).deriv
      rw [this]; exact (haug_C2.2.2.2 x).sub hφw_v2
    constructor
    · change linOpPtU ν (y.β s)
        (fun z => (ys.augUu ν ρ χ F z - qw * Ss.phiU .weak z) - qa * Ss.phiU .amp z)
        (fun z => (ys.augUv ν ρ χ T z - qw * Ss.phiV .weak z) - qa * Ss.phiV .amp z) x = _
      rw [linOpPtU_sub_global hsub1_u1 hφa_u1 hsub1_u2 hφa_u2,
        linOpPtU_sub_global haug_C2.1 hφw_u1 (haug_C2.2.1 x) hφw_u2,
        linOpPtU_const_mul, linOpPtU_const_mul,
        ((hphi_cl .weak).1 x).2.2.2.2.1, ((hphi_cl .amp).1 x).2.2.2.2.1]
    · change linOpPtV ν (y.β s)
        (fun z => (ys.augUu ν ρ χ F z - qw * Ss.phiU .weak z) - qa * Ss.phiU .amp z)
        (fun z => (ys.augUv ν ρ χ T z - qw * Ss.phiV .weak z) - qa * Ss.phiV .amp z) x = _
      rw [linOpPtV_sub_global hsub1_v1 hφa_v1 hsub1_v2 hφa_v2,
        linOpPtV_sub_global haug_C2.2.2.1 hφw_v1 (haug_C2.2.2.2 x) hφw_v2,
        linOpPtV_const_mul, linOpPtV_const_mul,
        ((hphi_cl .weak).1 x).2.2.2.2.2.1, ((hphi_cl .amp).1 x).2.2.2.2.2.1]
  -- Assemble `HasDerivAt` for `Ru`, `Rv`, `Ru / J`, `Rv / J`
  have hRu_d : HasDerivAt (fun t => if ht : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T ht x else 0)
      (linOpPtU ν (y.β s) Ru Rv x + ε * Ru x + J * dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ s hβ x) s := by
    have hq_w := hq_deriv .weak (by simp [centralModes])
    have hq_a := hq_deriv .amp (by simp [centralModes])
    have hφ_w := hφu_d .weak (by simp [centralModes])
    have hφ_a := hφu_d .amp (by simp [centralModes])
    have hraw := (hU_deriv.1.sub (hq_w.mul hφ_w)).sub (hq_a.mul hφ_a)
    refine (hraw.congr_of_eventuallyEq hRu_ev).congr_deriv ?_
    simp only [hβ, ↓reduceDIte]
    have hJne : J ≠ 0 := hJ_pos.ne'
    change _ = linOpPtU ν (y.β s) Ru Rv x + ε * Ru x + J * dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ s hβ x
    unfold dividedH_u' projPhiDotU
    simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
    rw [hpsiDot_U .weak (by simp [centralModes]), hpsiDot_U .amp (by simp [centralModes]), hlin_diff.1]
    have hRu_at : Ru x = ys.augUu ν ρ χ F x - ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak x -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.phiU .amp x := rfl
    rw [hRu_at]
    dsimp only [ys, ε, J, Ss]
    have hJne' : y.factorJ ν ρ s₀ s ≠ 0 := hJ_pos.ne'
    field_simp [hJne']
    ring
  have hRv_d : HasDerivAt (fun t => if ht : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T ht x else 0)
      (linOpPtV ν (y.β s) Ru Rv x + ε * Rv x + J * dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ s hβ x) s := by
    have hq_w := hq_deriv .weak (by simp [centralModes])
    have hq_a := hq_deriv .amp (by simp [centralModes])
    have hφ_w := hφv_d .weak (by simp [centralModes])
    have hφ_a := hφv_d .amp (by simp [centralModes])
    have hraw := (hU_deriv.2.sub (hq_w.mul hφ_w)).sub (hq_a.mul hφ_a)
    refine (hraw.congr_of_eventuallyEq hRv_ev).congr_deriv ?_
    simp only [hβ, ↓reduceDIte]
    have hJne : J ≠ 0 := hJ_pos.ne'
    change _ = linOpPtV ν (y.β s) Ru Rv x + ε * Rv x + J * dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ s hβ x
    unfold dividedH_v' projPhiDotV
    simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
    rw [hpsiDot_U .weak (by simp [centralModes]), hpsiDot_U .amp (by simp [centralModes]), hlin_diff.2]
    have hRv_at : Rv x = ys.augUv ν ρ χ T x - ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak x -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.phiV .amp x := rfl
    rw [hRv_at]
    dsimp only [ys, ε, J, Ss]
    have hJne' : y.factorJ ν ρ s₀ s ≠ 0 := hJ_pos.ne'
    field_simp [hJne']
    ring
  have hRu_div_ev : (fun t => if ht : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T ht x / y.factorJ ν ρ s₀ t else 0) =ᶠ[𝓝 s]
      (fun t => (if ht : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T ht x else 0) / y.factorJ ν ρ s₀ t) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    have hβt : βmin ≤ y.β t := le_trans hβstar_ge_min (hβ_ge t (Ioo_subset_Icc_self ht))
    simp [hβt]
  have hRv_div_ev : (fun t => if ht : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T ht x / y.factorJ ν ρ s₀ t else 0) =ᶠ[𝓝 s]
      (fun t => (if ht : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T ht x else 0) / y.factorJ ν ρ s₀ t) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    have hβt : βmin ≤ y.β t := le_trans hβstar_ge_min (hβ_ge t (Ioo_subset_Icc_self ht))
    simp [hβt]
  refine ⟨hRu_d, hRv_d, ?_, ?_⟩
  · refine ((hRu_d.div hdJ hJ_pos.ne').congr_of_eventuallyEq hRu_div_ev).congr_deriv ?_
    simp only [hβ, ↓reduceDIte]
    rw [linOpPtU_div_const]
    dsimp only [Ru, Rv, J, ε, ys]
    have hJne' : y.factorJ ν ρ s₀ s ≠ 0 := hJ_pos.ne'
    field_simp [hJne']; ring
  · refine ((hRv_d.div hdJ hJ_pos.ne').congr_of_eventuallyEq hRv_div_ev).congr_deriv ?_
    simp only [hβ, ↓reduceDIte]
    rw [linOpPtV_div_const]
    dsimp only [Ru, Rv, J, ε, ys]
    have hJne' : y.factorJ ν ρ s₀ s ≠ 0 := hJ_pos.ne'
    field_simp [hJne']; ring

/-! ### 5. #39 Proposition `fimiv7:unstableODE` (`fimiv7_unstableODE_statement'`) -/

set_option maxHeartbeats 1200000 in
/-- **#39 Proposition `fimiv7:unstableODE` (Unstable coordinate ODEs and variation-of-constants split,
paper line 26881).**
Chains `fimiv7_spectral_proved`, `fiveMode_psi_ofReal_eq`, `fiveMode_reducedRes_eq`, and
`Sectorial.representation_full_of_sectorial`, requiring only `Need.mode_classical_C1` and
`Need.aug_classical_duhamel`. -/
theorem fimiv7_unstableODE_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (R : ℝ) (χ : ℝ → ℝ)
    (hC1 : Need.mode_classical_C1 PF)
    (hDuh : Need.aug_classical_duhamel PF ρ R χ) :
    fimiv7_unstableODE_statement' PF ρ R χ := by
  intro hρ hR hχ
  obtain ⟨βspec, hβspec_ge, hspec⟩ := fimiv7_spectral_proved PF
  obtain ⟨βFa, _hβFa1, hFa_ell⟩ := refColAt_ouRep_and_ell_eq_one PF.hwPin
  obtain ⟨βm, hβm_ge, hm⟩ := hC1
  obtain ⟨βd, hβd_ge, hd⟩ := hDuh hρ hR hχ
  set βstar : ℝ := max (max βspec βFa) (max βm βd)
  have hβstar_ge : βmin ≤ βstar := le_trans hβd_ge (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨βstar, hβstar_ge, fun F₀ T₀ F T τmax y s₀ S hctx hβ_ge hH3 s hs hβs => ?_⟩
  have hs_cc : s ∈ Icc s₀ S := Ioo_subset_Icc_self hs
  have hβ_spec : βspec ≤ y.β s :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hβ_ge s hs_cc)
  have hβ_Fa : βFa ≤ y.β s :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hβ_ge s hs_cc)
  have hβ_m : ∀ t ∈ Icc s₀ S, βm ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hβ_ge t ht)
  have hβ_d : ∀ t ∈ Icc s₀ S, βd ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hβ_ge t ht)
  set ys := y.state s
  set as := refA ν (y.β s)
  set Ds := PF.coupled (y.β s) hβs
  set Ss := PF.five (y.β s) hβs
  set Js := y.factorJ ν ρ s₀ s
  set barRu := fun x => ys.remRu PF ρ χ F T hβs x / Js
  set barRv := fun x => ys.remRv PF ρ χ F T hβs x / Js
  obtain ⟨_, hpsi_cl, htraj⟩ := hm (y.β s) hβs (hβ_m s hs_cc)
  obtain ⟨hUu_m, hUv_m, _, _, _, hzeta_d⟩ := htraj hρ hR hχ hctx hβ_m hs rfl
  -- `barRu, barRv ∈ MemLp 2 (ouMeasure as)`
  have hphi_mem : ∀ i : ModeIdx,
      MemLp (fun z => (Ss.phiU i z : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun z => (Ss.phiV i z : ℂ)) 2 (ouMeasure as) := fun i => by
    have hdom : R10.pairFormDomain Ds.ha (Ss.phi i : H2Space as) :=
      R10.pairFormDomain.of_ouDomain (Ss.phi i).2
    refine ⟨?_, ?_⟩
    · have hae : (fun z => (Ss.phiU i z : ℂ)) =ᵐ[ouMeasure as] (Ss.phi i : H2Space as).1 := by
        filter_upwards [(ouRep_spec Ds.ha hdom.1).2.1, ouMeasure_ae_pos as] with z hrep hz
        unfold FiveModeData.phiU; rw [abs_of_pos hz, hrep]
        apply Complex.ext
        · simp
        · exact (Ss.hphi_real i z hz.le).1.symm
      exact (Lp.memLp _).ae_eq hae.symm
    · have hae : (fun z => (Ss.phiV i z : ℂ)) =ᵐ[ouMeasure as] (Ss.phi i : H2Space as).2 := by
        filter_upwards [(ouRep_spec Ds.ha hdom.2).2.1, ouMeasure_ae_pos as] with z hrep hz
        unfold FiveModeData.phiV; rw [abs_of_pos hz, hrep]
        apply Complex.ext
        · simp
        · exact (Ss.hphi_real i z hz.le).2.symm
      exact (Lp.memLp _).ae_eq hae.symm
  have hbarR_mem : MemLp (fun z => (barRu z : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun z => (barRv z : ℂ)) 2 (ouMeasure as) := by
    refine ⟨?_, ?_⟩
    · have heq : (fun z => (barRu z : ℂ)) = (fun z => (Js⁻¹ : ℂ) * ((ys.augUu ν ρ χ F z : ℂ) -
          (ys.modeQ PF ρ χ F T hβs .weak : ℂ) * (Ss.phiU .weak z : ℂ) -
          (ys.modeQ PF ρ χ F T hβs .amp : ℂ) * (Ss.phiU .amp z : ℂ))) :=
        funext fun z => by
          dsimp only [barRu, Ss, ys, ChartTraj.state]; unfold ChartState.remRu
          push_cast; ring
      rw [heq]
      exact ((hUu_m.sub ((hphi_mem .weak).1.const_mul _)).sub
        ((hphi_mem .amp).1.const_mul _)).const_mul _
    · have heq : (fun z => (barRv z : ℂ)) = (fun z => (Js⁻¹ : ℂ) * ((ys.augUv ν ρ χ T z : ℂ) -
          (ys.modeQ PF ρ χ F T hβs .weak : ℂ) * (Ss.phiV .weak z : ℂ) -
          (ys.modeQ PF ρ χ F T hβs .amp : ℂ) * (Ss.phiV .amp z : ℂ))) :=
        funext fun z => by
          dsimp only [barRv, Ss, ys, ChartTraj.state]; unfold ChartState.remRv
          push_cast; ring
      rw [heq]
      exact ((hUv_m.sub ((hphi_mem .weak).2.const_mul _)).sub
        ((hphi_mem .amp).2.const_mul _)).const_mul _
  -- Part 1: `(fimiv7:rowderivative)` and `(fimiv7:zetaODE)` for `j ∈ unstableModes`
  have hpart1 : ∀ j ∈ unstableModes,
      psiDotFn PF (y.β s) j barRu barRv =
        -(modeGamma PF (y.β s) j *
          (if ht : βmin ≤ y.β s then (PF.five (y.β s) ht).psiFn j barRu barRv else 0)) +
          modeLdotSjR PF (y.β s) hβs j barRu barRv ∧
      HasDerivAt (fun t => if ht : βmin ≤ y.β t then
          (PF.five (y.β t) ht).psiFn j
            (fun x => (y.state t).remRu PF ρ χ F T ht x / y.factorJ ν ρ s₀ t)
            (fun x => (y.state t).remRv PF ρ χ F T ht x / y.factorJ ν ρ s₀ t)
          else 0)
        (Ss.eig j * (if ht : βmin ≤ y.β s then (PF.five (y.β s) ht).psiFn j barRu barRv else 0) +
          Ss.psiFn j (dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ s hβs)
            (dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ s hβs) +
          ys.speedE ν ρ * psiDotFn PF (y.β s) j barRu barRv) s := by
    intro j hj
    simp only [hβs, ↓reduceDIte]
    refine ⟨?_, hzeta_d j hj⟩
    -- Prove `(fimiv7:rowderivative)` from `(hpsi_cl j)`
    have hadd := (hpsi_cl j).1
    have hsmul := (hpsi_cl j).2.1
    have hbi := (hpsi_cl j).2.2.1 j
    have heig_d := (hpsi_cl j).2.2.2 barRu barRv hbarR_mem.1 hbarR_mem.2
    set ζj := Ss.psiFn j barRu barRv
    have hneg_eq_u : (fun x => -(barRu x - ζj * Ss.phiU j x)) =
        (fun x => (-1 : ℝ) * barRu x + ζj * Ss.phiU j x) := funext fun x => by ring
    have hneg_eq_v : (fun x => -(barRv x - ζj * Ss.phiV j x)) =
        (fun x => (-1 : ℝ) * barRv x + ζj * Ss.phiV j x) := funext fun x => by ring
    rw [hneg_eq_u, hneg_eq_v] at heig_d
    have hm_neg_u : MemLp (fun x => (((-1 : ℝ) * barRu x : ℝ) : ℂ)) 2 (ouMeasure as) := by
      convert hbarR_mem.1.const_mul (-1 : ℂ) using 1
      funext x; push_cast; ring
    have hm_neg_v : MemLp (fun x => (((-1 : ℝ) * barRv x : ℝ) : ℂ)) 2 (ouMeasure as) := by
      convert hbarR_mem.2.const_mul (-1 : ℂ) using 1
      funext x; push_cast; ring
    have hm_φ_u : MemLp (fun x => (((ζj * Ss.phiU j x : ℝ) : ℂ))) 2 (ouMeasure as) := by
      convert (hphi_mem j).1.const_mul (ζj : ℂ) using 1
      funext x; push_cast; ring
    have hm_φ_v : MemLp (fun x => (((ζj * Ss.phiV j x : ℝ) : ℂ))) 2 (ouMeasure as) := by
      convert (hphi_mem j).2.const_mul (ζj : ℂ) using 1
      funext x; push_cast; ring
    have hadd_eq := hadd (fun x => (-1 : ℝ) * barRu x) (fun x => (-1 : ℝ) * barRv x)
      (fun x => ζj * Ss.phiU j x) (fun x => ζj * Ss.phiV j x)
      hm_neg_u hm_neg_v hm_φ_u hm_φ_v
    have hsm1_eq := hsmul (-1 : ℝ) barRu barRv hbarR_mem.1 hbarR_mem.2
    have hsm2_eq := hsmul ζj (Ss.phiU j) (Ss.phiV j) (hphi_mem j).1 (hphi_mem j).2
    rw [hadd_eq, hsm1_eq, hsm2_eq, hbi] at heig_d
    unfold modeGamma modeLdotSjR
    simp only [hβs, ↓reduceDIte]
    linarith
  -- Part 2: `(fimiv7:split)` via `Sectorial.representation_full_of_sectorial` on `[s₀ + δ, s]` and `δ → 0⁺`
  obtain ⟨⟨hxD, hx_deriv⟩, hG_cont, hbar_cont0, hf_int⟩ :=
    hd F₀ T₀ F T τmax y s₀ S hctx hβ_d hH3 s hs hβs
  set barState : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then
      let Jt := y.factorJ ν ρ s₀ t
      ((R10.toLpOU as (fun x => ((y.state t).filtWu PF ρ χ F T ht x / Jt : ℂ)),
        R10.toLpOU as (fun x => ((y.state t).filtWv PF ρ χ F T ht x / Jt : ℂ))),
       ((y.k t / Jt : ℝ) : ℂ))
    else (0, 0)
  set G : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht else 0
  set fCausal : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then
      Ss.causalKernel (s - t) (frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht)
    else 0
  have hf_eq_G : ∀ t, fCausal t = Ss.causalKernel (s - t) (G t) := fun t => by
    dsimp only [fCausal, G]
    split_ifs with ht
    · rfl
    · unfold FiveModeData.causalKernel; split_ifs <;> simp
  have hf_int' : IntegrableOn fCausal (Icc s₀ s) :=
    hf_int.congr_fun (fun t _ => (hf_eq_G t).symm) measurableSet_Icc
  refine ⟨hpart1, hf_int', ?_⟩
  -- Unstable eigenpairs from `fimiv7_spectral_proved`
  obtain ⟨_, _, _, hspec_unst⟩ := hspec (y.β s) hβs hβ_spec
  let ι := {j : ModeIdx // j ∈ unstableModes}
  let Φ : ι → SemigroupReal.augDom Ds.ha := fun j =>
    ⟨Ss.PhiAug j.1, (hspec_unst j.1 j.2).1.choose⟩
  let Ψ : ι → AugSpace as →L[ℝ] ℝ := fun j =>
    Complex.reCLM.comp ((Ss.PsiAug j.1).restrictScalars ℝ)
  let lam : ι → ℝ := fun j => Ss.eig j.1
  have hΦ_eig : ∀ j : ι, Ss.augLinOp (Φ j) = (lam j : ℂ) • (Φ j : AugSpace as) :=
    fun j => (hspec_unst j.1 j.2).1.choose_spec
  have hΨ_eig : ∀ (j : ι) (u : SemigroupReal.augDom Ds.ha),
      Ψ j (Ss.augLinOp u) = lam j * Ψ j (u : AugSpace as) := fun j u => by
    change (Ss.PsiAug j.1 (Ss.augLinOp u)).re = Ss.eig j.1 * (Ss.PsiAug j.1 (u : AugSpace as)).re
    rw [(hspec_unst j.1 j.2).2.1 u, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  -- Realness of `Ss.PsiAug j` on real augmented vectors `(toLpOU u, toLpOU v, r)`
  have hPsi_real : ∀ (j : ModeIdx) (hj : j ∈ unstableModes) (u v : ℝ → ℝ) (r : ℝ),
      Ss.PsiAug j ((R10.toLpOU as (fun x => (u x : ℂ)), R10.toLpOU as (fun x => (v x : ℂ))), (r : ℂ)) =
        (((Ss.PsiAug j ((R10.toLpOU as (fun x => (u x : ℂ)), R10.toLpOU as (fun x => (v x : ℂ))), (r : ℂ))).re : ℝ) : ℂ) := by
    intro j hj u v r
    rw [(hspec_unst j hj).2.2.2.1]
    have h1 := fiveMode_psi_ofReal_eq Ss j u v
    -- `refColAt ν (y.β s) as` is also real-valued (`refColAt = (toLpOU refFaU, toLpOU refFaV)`)
    have h2 := fiveMode_psi_ofReal_eq Ss j (refFaU ν (y.β s)) (refFaV ν (y.β s))
    have hFa_eq : refColAt ν (y.β s) as =
        (R10.toLpOU as (fun x => (refFaU ν (y.β s) x : ℂ)),
         R10.toLpOU as (fun x => (refFaV ν (y.β s) x : ℂ))) := rfl
    rw [hFa_eq, h1, h2, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
  have hreal_smul : ∀ (r : ℝ) (v : AugSpace as), (r : ℂ) • v = r • v := fun r v => by
    rw [← Complex.coe_algebraMap, algebraMap_smul]
  -- Check `Ss.projStable` equals `x ↦ x - ∑ j : ι, Ψ j x • Φ j` on `barState t` and `G t`
  have hproj_bar : ∀ t ∈ Icc s₀ S,
      Ss.projStable (barState t) = barState t - ∑ j : ι, Ψ j (barState t) • (Φ j : AugSpace as) := by
    intro t ht
    have hβt : βmin ≤ y.β t := le_trans hβstar_ge (hβ_ge t ht)
    unfold FiveModeData.projStable FiveModeData.projUnstable
    simp only [sub_apply, ContinuousLinearMap.id_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply]
    congr 1
    rw [← Finset.sum_coe_sort unstableModes]
    refine Finset.sum_congr rfl fun j _ => ?_
    change Ss.PsiAug j.1 (barState t) • Ss.PhiAug j.1 =
      (Ss.PsiAug j.1 (barState t)).re • Ss.PhiAug j.1
    dsimp only [barState]
    simp only [hβt, ↓reduceDIte]
    rw [← hreal_smul]
    congr 1
    have hr := hPsi_real j.1 j.2
      (fun x => (y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t)
      (fun x => (y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t)
      (y.k t / y.factorJ ν ρ s₀ t)
    simpa only [Complex.ofReal_div] using hr
  have hproj_G : ∀ t ∈ Icc s₀ S,
      Ss.projStable (G t) = G t - ∑ j : ι, Ψ j (G t) • (Φ j : AugSpace as) := by
    intro t ht
    have hβt : βmin ≤ y.β t := le_trans hβstar_ge (hβ_ge t ht)
    unfold FiveModeData.projStable FiveModeData.projUnstable
    simp only [sub_apply, ContinuousLinearMap.id_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply]
    congr 1
    rw [← Finset.sum_coe_sort unstableModes]
    refine Finset.sum_congr rfl fun j _ => ?_
    change Ss.PsiAug j.1 (G t) • Ss.PhiAug j.1 =
      (Ss.PsiAug j.1 (G t)).re • Ss.PhiAug j.1
    dsimp only [G]
    simp only [hβt, ↓reduceDIte]
    -- `frozenForcingF'` is `(HJ - Est • F_s, Est)`, where `HJ = (toLpOU HJu, toLpOU HJv)` and `F_s = refColAt`
    unfold frozenForcingF'
    rw [← hreal_smul]
    congr 1
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im]
      rw [(hspec_unst j.1 j.2).2.2.2.1, map_sub, map_smul, smul_eq_mul, sub_add_cancel,
        fiveMode_psi_ofReal_eq Ss j.1]
      simp
  -- Identify `Ψ j (barState s) = zeta j s` for every `j ∈ unstableModes`
  have hPsi_bar_s : ∀ j : ι,
      Ψ j (barState s) = Ss.psiFn j.1 barRu barRv := fun j => by
    change (Ss.PsiAug j.1 (barState s)).re = Ss.psiFn j.1 barRu barRv
    dsimp only [barState]
    simp only [hβs, ↓reduceDIte]
    rw [(hspec_unst j.1 j.2).2.2.2.1]
    have hW_eq : (R10.toLpOU as (fun x => (ys.filtWu PF ρ χ F T hβs x / Js : ℂ)),
        R10.toLpOU as (fun x => (ys.filtWv PF ρ χ F T hβs x / Js : ℂ))) +
        ((y.k s / Js : ℝ) : ℂ) • refColAt ν (y.β s) as =
        (R10.toLpOU as (fun x => (barRu x : ℂ)), R10.toLpOU as (fun x => (barRv x : ℂ))) := by
      have hdomFa : R10.pairFormDomain Ds.ha (refColAt ν (y.β s) as) :=
        R10.pairFormDomain.of_ouDomain Ss.hFa_dom
      have hrepFa := (hFa_ell Ss hβ_Fa).1
      have hFa_ae1 : (fun x => (refFaU ν (y.β s) x : ℂ)) =ᵐ[ouMeasure as] (refColAt ν (y.β s) as).1 := by
        filter_upwards [(ouRep_spec Ds.ha hdomFa.1).2.1, ouMeasure_ae_pos as] with x hrep hx
        rw [hrep, (hrepFa x hx.le).1]
      have hFa_ae2 : (fun x => (refFaV ν (y.β s) x : ℂ)) =ᵐ[ouMeasure as] (refColAt ν (y.β s) as).2 := by
        filter_upwards [(ouRep_spec Ds.ha hdomFa.2).2.1, ouMeasure_ae_pos as] with x hrep hx
        rw [hrep, (hrepFa x hx.le).2]
      have hFa_m1 : MemLp (fun x => (refFaU ν (y.β s) x : ℂ)) 2 (ouMeasure as) :=
        (Lp.memLp _).ae_eq hFa_ae1.symm
      have hFa_m2 : MemLp (fun x => (refFaV ν (y.β s) x : ℂ)) 2 (ouMeasure as) :=
        (Lp.memLp _).ae_eq hFa_ae2.symm
      have hW_m1 : MemLp (fun x => (ys.filtWu PF ρ χ F T hβs x / Js : ℂ)) 2 (ouMeasure as) := by
        have heq : (fun x => (ys.filtWu PF ρ χ F T hβs x / Js : ℂ)) =
            (fun x => (barRu x : ℂ) - ((y.k s / Js : ℝ) : ℂ) * (refFaU ν (y.β s) x : ℂ)) :=
          funext fun x => by
            dsimp only [barRu, ys, ChartTraj.state]; unfold ChartState.filtWu; push_cast; ring
        rw [heq]; exact hbarR_mem.1.sub (hFa_m1.const_mul _)
      have hW_m2 : MemLp (fun x => (ys.filtWv PF ρ χ F T hβs x / Js : ℂ)) 2 (ouMeasure as) := by
        have heq : (fun x => (ys.filtWv PF ρ χ F T hβs x / Js : ℂ)) =
            (fun x => (barRv x : ℂ) - ((y.k s / Js : ℝ) : ℂ) * (refFaV ν (y.β s) x : ℂ)) :=
          funext fun x => by
            dsimp only [barRv, ys, ChartTraj.state]; unfold ChartState.filtWv; push_cast; ring
        rw [heq]; exact hbarR_mem.2.sub (hFa_m2.const_mul _)
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst]
        refine Lp.ext ?_
        filter_upwards [
          Lp.coeFn_add (R10.toLpOU as (fun x => (ys.filtWu PF ρ χ F T hβs x / Js : ℂ)))
            (((y.k s / Js : ℝ) : ℂ) • (refColAt ν (y.β s) as).1),
          Lp.coeFn_smul ((y.k s / Js : ℝ) : ℂ) (refColAt ν (y.β s) as).1,
          R10.toLpOU_coeFn_of_memLp hW_m1, R10.toLpOU_coeFn_of_memLp hbarR_mem.1, hFa_ae1]
          with x hadd hsmul hW hR hFa
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hW, hR, ← hFa]
        dsimp only [barRu, ys, ChartTraj.state]; unfold ChartState.filtWu; push_cast; ring
      · simp only [Prod.snd_add, Prod.smul_snd]
        refine Lp.ext ?_
        filter_upwards [
          Lp.coeFn_add (R10.toLpOU as (fun x => (ys.filtWv PF ρ χ F T hβs x / Js : ℂ)))
            (((y.k s / Js : ℝ) : ℂ) • (refColAt ν (y.β s) as).2),
          Lp.coeFn_smul ((y.k s / Js : ℝ) : ℂ) (refColAt ν (y.β s) as).2,
          R10.toLpOU_coeFn_of_memLp hW_m2, R10.toLpOU_coeFn_of_memLp hbarR_mem.2, hFa_ae2]
          with x hadd hsmul hW hR hFa
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hW, hR, ← hFa]
        dsimp only [barRv, ys, ChartTraj.state]; unfold ChartState.filtWv; push_cast; ring
    have hpsi_comb : Ss.psi j.1 (R10.toLpOU as (fun x => (ys.filtWu PF ρ χ F T hβs x / Js : ℂ)),
          R10.toLpOU as (fun x => (ys.filtWv PF ρ χ F T hβs x / Js : ℂ))) +
        ((y.k s / Js : ℝ) : ℂ) * Ss.psi j.1 (refColAt ν (y.β s) as) =
        Ss.psi j.1 (R10.toLpOU as (fun x => (barRu x : ℂ)), R10.toLpOU as (fun x => (barRv x : ℂ))) := by
      rw [← smul_eq_mul, ← map_smul, ← map_add, hW_eq]
    have hpsi_comb' : ((PF.five (y.β s) hβs).psi j.1)
          (R10.toLpOU as (fun x => ((y.state s).filtWu PF ρ χ F T hβs x : ℂ) / (y.factorJ ν ρ s₀ s : ℂ)),
           R10.toLpOU as (fun x => ((y.state s).filtWv PF ρ χ F T hβs x : ℂ) / (y.factorJ ν ρ s₀ s : ℂ))) +
        ((y.k s / y.factorJ ν ρ s₀ s : ℝ) : ℂ) * ((PF.five (y.β s) hβs).psi j.1) (refColAt ν (y.β s) as) =
        Ss.psi j.1 (R10.toLpOU as (fun x => (barRu x : ℂ)), R10.toLpOU as (fun x => (barRv x : ℂ))) := by
      simpa only [Complex.ofReal_div] using hpsi_comb
    rw [hpsi_comb']; rfl
  -- Apply `SemigroupReal.representation_full_of_sectorial` on `[s₀ + δ, s]` (with `S := s`)
  have hDense : Dense ((SemigroupReal.augDom Ds.ha : Submodule ℂ (AugSpace as)) : Set (AugSpace as)) :=
    SemigroupReal.dense_prod_submodule (SemigroupReal.coupledDomain_dense Ds.ha) dense_univ
  have hrep_delta : ∀ δ : ℝ, 0 < δ → δ < s - s₀ →
      barState s =
        Ss.augSemigroup (s - (s₀ + δ)) (Ss.projStable (barState (s₀ + δ))) +
        (∫ t in Icc (s₀ + δ) s, fCausal t) +
        ∑ j ∈ unstableModes, ((Ss.psiFn j barRu barRv : ℝ) : ℂ) • Ss.PhiAug j := by
    intro δ hδ0 hδ_lt
    have hsub_oo : Icc (s₀ + δ) s ⊆ Ioo s₀ S := fun t ht => ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hs.2⟩
    have hsub_cc : Icc (s₀ + δ) s ⊆ Icc s₀ S := fun t ht => Ioo_subset_Icc_self (hsub_oo ht)
    have hrep := SemigroupReal.representation_full_of_sectorial Ss.2.2.2.hresB hDense
      (Φ := Φ) (Ψ := Ψ) (lam := lam) (x := barState) (F := G)
      (s₀ := s₀ + δ) (s := s) (S := s) (by linarith) le_rfl
      hΦ_eig (fun t ht => hxD t (hsub_oo ht))
      (fun t ht => hx_deriv t (hsub_oo ht))
      (fun j t ht => hΨ_eig j ⟨barState t, hxD t (hsub_oo ht)⟩)
      (hG_cont.mono hsub_oo)
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, sub_zero] at hrep
    rw [hrep]
    have h1 : Ss.augSemigroup (s - (s₀ + δ)) (barState (s₀ + δ) - ∑ j : ι, Ψ j (barState (s₀ + δ)) • (Φ j : AugSpace as)) =
        Ss.augSemigroup (s - (s₀ + δ)) (Ss.projStable (barState (s₀ + δ))) := by
      rw [← hproj_bar (s₀ + δ) (hsub_cc ⟨le_rfl, by linarith⟩)]
    have h2 : (∫ t in (s₀ + δ)..s, Ss.augSemigroup (s - t) (G t - ∑ j : ι, Ψ j (G t) • (Φ j : AugSpace as))) =
        ∫ t in Icc (s₀ + δ) s, fCausal t := by
      rw [intervalIntegral.integral_of_le (by linarith),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      have hae : (fun t => Ss.augSemigroup (s - t) (G t - ∑ j : ι, Ψ j (G t) • (Φ j : AugSpace as))) =ᵐ[volume.restrict (Icc (s₀ + δ) s)]
          fCausal := by
        have hmem_ne : ∀ᵐ t ∂(volume.restrict (Icc (s₀ + δ) s)), t ∈ Icc (s₀ + δ) s ∧ t ≠ s := by
          filter_upwards [ae_restrict_mem measurableSet_Icc,
            (ae_iff.mpr (by simp) : ∀ᵐ t ∂volume.restrict (Icc (s₀ + δ) s), t ≠ s)]
            with t ht hne using ⟨ht, hne⟩
        filter_upwards [hmem_ne] with t ⟨ht, hne⟩
        rw [← hproj_G t (hsub_cc ht), hf_eq_G t]
        unfold FiveModeData.causalKernel
        have hpos : 0 < s - t := sub_pos.mpr (lt_of_le_of_ne ht.2 hne)
        simp [hpos]
      exact MeasureTheory.integral_congr_ae hae
    have h3 : (∑ j : ι, Ψ j (barState s) • (Φ j : AugSpace as)) =
        ∑ j ∈ unstableModes, ((Ss.psiFn j barRu barRv : ℝ) : ℂ) • Ss.PhiAug j := by
      rw [← Finset.sum_coe_sort unstableModes]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hPsi_bar_s j, ← hreal_smul]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3
  -- Pass to the limit `δ_n = (s - s₀) / (n + 2) → 0⁺`
  let δn : ℕ → ℝ := fun n => (s - s₀) / ((n : ℝ) + 2)
  have hδn_pos : ∀ n, 0 < δn n := fun n => div_pos (sub_pos.mpr hs.1) (by positivity)
  have hδn_lt : ∀ n, δn n < s - s₀ := fun n => by
    dsimp only [δn]
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [sub_pos.mpr hs.1]
  have hδn_tend : Tendsto δn atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h0.congr fun n => ?_
      simp only [Function.comp_apply, one_div, Nat.cast_add, Nat.cast_one]
      ring_nf
    simpa [δn, div_eq_mul_inv] using h1.const_mul (s - s₀)
  -- (a) First term converges: `S(s - (s₀ + δn)) (P⁻ (barState (s₀ + δn))) → S(s - s₀) (P⁻ (barState s₀))`
  have hterm1 : Tendsto (fun n => Ss.augSemigroup (s - (s₀ + δn n)) (Ss.projStable (barState (s₀ + δn n))))
      atTop (𝓝 (Ss.augSemigroup (s - s₀) (Ss.projStable (barState s₀)))) := by
    have hbar_tend : Tendsto (fun n => Ss.projStable (barState (s₀ + δn n))) atTop
        (𝓝 (Ss.projStable (barState s₀))) := by
      have harg : Tendsto (fun n => s₀ + δn n) atTop (𝓝[≥] s₀) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using tendsto_const_nhds.add hδn_tend,
          Eventually.of_forall fun n => by simp [(hδn_pos n).le]⟩
      exact (Ss.projStable.continuous.continuousAt.tendsto).comp (hbar_cont0.tendsto.comp harg)
    have hsemi_tend : Tendsto (fun n => Ss.augSemigroup (s - (s₀ + δn n)) (Ss.projStable (barState s₀)))
        atTop (𝓝 (Ss.augSemigroup (s - s₀) (Ss.projStable (barState s₀)))) := by
      have hcont_s := Sectorial.semigroup_continuousOn Ss.2.2.2.hresB hDense (Ss.projStable (barState s₀))
      have hca : ContinuousAt (fun τ => Ss.augSemigroup τ (Ss.projStable (barState s₀))) (s - s₀) :=
        hcont_s.continuousAt (Ici_mem_nhds (sub_pos.mpr hs.1))
      have harg' : Tendsto (fun n => s - (s₀ + δn n)) atTop (𝓝 (s - s₀)) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.add hδn_tend)
      exact hca.tendsto.comp harg'
    -- Bound `‖S(τ_n)(y_n - y)‖ ≤ K ‖y_n - y‖ → 0`
    rw [Metric.tendsto_nhds]
    intro ε hε
    set K := Sectorial.semigroupBound Ss.θB Ss.MB * Real.exp (max (Ss.ωB * (s - s₀)) 0)
    have hK_pos : 0 < K := mul_pos (Sectorial.semigroupBound_pos _ _) (Real.exp_pos _)
    have hev1 := (Metric.tendsto_nhds.mp hbar_tend) (ε / (2 * K)) (by positivity)
    have hev2 := (Metric.tendsto_nhds.mp hsemi_tend) (ε / 2) (half_pos hε)
    filter_upwards [hev1, hev2] with n h1 h2
    rw [dist_eq_norm] at h1 h2 ⊢
    have hsplit : Ss.augSemigroup (s - (s₀ + δn n)) (Ss.projStable (barState (s₀ + δn n))) -
        Ss.augSemigroup (s - s₀) (Ss.projStable (barState s₀)) =
        Ss.augSemigroup (s - (s₀ + δn n)) (Ss.projStable (barState (s₀ + δn n)) - Ss.projStable (barState s₀)) +
        (Ss.augSemigroup (s - (s₀ + δn n)) (Ss.projStable (barState s₀)) -
          Ss.augSemigroup (s - s₀) (Ss.projStable (barState s₀))) := by
      rw [map_sub]; abel
    rw [hsplit]
    have hτ_nn : 0 ≤ s - (s₀ + δn n) := by linarith [hδn_lt n]
    have hτ_le : s - (s₀ + δn n) ≤ s - s₀ := by linarith [hδn_pos n]
    have hnorm_S : ‖Ss.augSemigroup (s - (s₀ + δn n))‖ ≤ K := by
      refine (Sectorial.norm_semigroup_le Ss.2.2.2.hresB hτ_nn).trans ?_
      dsimp only [K]
      have hC := (Sectorial.semigroupBound_pos Ss.θB Ss.MB).le
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
      change Ss.ωB * (s - (s₀ + δn n)) ≤ max (Ss.ωB * (s - s₀)) 0
      rcases le_or_gt 0 Ss.ωB with hω0 | hω0
      · exact (mul_le_mul_of_nonneg_left hτ_le hω0).trans (le_max_left _ _)
      · exact (mul_nonpos_of_nonpos_of_nonneg hω0.le hτ_nn).trans (le_max_right _ _)
    have hb1 : ‖Ss.augSemigroup (s - (s₀ + δn n)) (Ss.projStable (barState (s₀ + δn n)) -
        Ss.projStable (barState s₀))‖ < ε / 2 := by
      calc ‖Ss.augSemigroup (s - (s₀ + δn n)) (Ss.projStable (barState (s₀ + δn n)) -
              Ss.projStable (barState s₀))‖
          ≤ ‖Ss.augSemigroup (s - (s₀ + δn n))‖ *
              ‖Ss.projStable (barState (s₀ + δn n)) - Ss.projStable (barState s₀)‖ :=
            (Ss.augSemigroup _).le_opNorm _
        _ ≤ K * ‖Ss.projStable (barState (s₀ + δn n)) - Ss.projStable (barState s₀)‖ :=
            mul_le_mul_of_nonneg_right hnorm_S (norm_nonneg _)
        _ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left h1 hK_pos
        _ = ε / 2 := by field_simp [hK_pos.ne']
    exact (norm_add_le _ _).trans_lt (by linarith)
  -- (b) Integral term converges by dominated convergence on `Icc s₀ s`
  have hterm2 : Tendsto (fun n => ∫ t in Icc (s₀ + δn n) s, fCausal t)
      atTop (𝓝 (∫ t in Icc s₀ s, fCausal t)) := by
    have heq_ind : ∀ n, (∫ t in Icc (s₀ + δn n) s, fCausal t) =
        ∫ t in Icc s₀ s, (Icc (s₀ + δn n) s).indicator fCausal t := fun n => by
      rw [setIntegral_indicator measurableSet_Icc,
        inter_eq_right.mpr (Icc_subset_Icc (by linarith [hδn_pos n]) le_rfl)]
    simp_rw [heq_ind]
    refine tendsto_integral_of_dominated_convergence (fun t => ‖fCausal t‖)
      (fun n => hf_int'.aestronglyMeasurable.indicator measurableSet_Icc)
      hf_int'.norm
      (fun n => Eventually.of_forall fun t => by
        by_cases ht : t ∈ Icc (s₀ + δn n) s <;> simp [ht])
      ?_
    have hs₀_zero : volume.restrict (Icc s₀ s) ({s₀} : Set ℝ) = 0 := by simp
    have hae_gt : ∀ᵐ t ∂(volume.restrict (Icc s₀ s)), s₀ < t ∧ t ≤ s := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        (ae_iff.mpr (by simp) : ∀ᵐ t ∂volume.restrict (Icc s₀ s), t ≠ s₀)]
        with t ht hne using ⟨lt_of_le_of_ne ht.1 hne.symm, ht.2⟩
    filter_upwards [hae_gt] with t ⟨ht1, ht2⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_order.1 hδn_tend).2 (t - s₀) (sub_pos.mpr ht1)] with n hn
    have hmem : t ∈ Icc (s₀ + δn n) s := ⟨by linarith, ht2⟩
    simp [hmem]
  have hlim := (hterm1.add hterm2).add
    (tendsto_const_nhds (x := ∑ j ∈ unstableModes, ((Ss.psiFn j barRu barRv : ℝ) : ℂ) • Ss.PhiAug j))
  have hconst : (fun n => Ss.augSemigroup (s - (s₀ + δn n)) (Ss.projStable (barState (s₀ + δn n))) +
      (∫ t in Icc (s₀ + δn n) s, fCausal t) +
      ∑ j ∈ unstableModes, ((Ss.psiFn j barRu barRv : ℝ) : ℂ) • Ss.PhiAug j) =
      fun _ => barState s := funext fun n => (hrep_delta (δn n) (hδn_pos n) (hδn_lt n)).symm
  rw [hconst] at hlim
  have heq := tendsto_nhds_unique tendsto_const_nhds hlim
  simpa only [barState, fCausal, barRu, barRv, ys, Js, as, Ss, hβs, ↓reduceDIte,
    Complex.ofReal_div] using heq

end ThermoBlowup.Dyn.VIIA
