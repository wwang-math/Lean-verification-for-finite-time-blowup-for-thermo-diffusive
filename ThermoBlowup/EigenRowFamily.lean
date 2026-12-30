/-
Copyright (c) 2026. All rights reserved.

# Every adjoint eigenrow of the constructed family (Hypotheses `directv4:hyp:E`)

`EigenRowData` bundles a real left eigenrow `ψ(𝓛U) = λψ(U)` (`U ∈ D(𝓛)`) of the realized
coupled operator of the constructed family with `|λ| ≤ a/16`, together with its classical real
Riesz densities (Lemma `directv4:lem:adj`). `eigenRowData_of_hypE` shows that every such row
carries these data for all large `β`; `rowODE_of_eigen` and `rowGrowth_of_eigen` give the real
adjoint system and the qualitative growth `(directv4:qualitative-growth)` of Lemma
`directv4:tail-growth` for it. These are the amplitude-row statements of `AmpRowData.lean`,
`ActualB.lean` and `ActualB4.lean` for an arbitrary Hyp-E row.
-/
import ThermoBlowup.ActualB29
import ThermoBlowup.AssemblyFacts

open MeasureTheory Set Filter Topology Metric ComplexConjugate

namespace ThermoBlowup

/-- **A Hyp-E row of the constructed family with its data** at the parameter `β`: a real left
eigenrow of the realized coupled operator with `|λ| ≤ a/16`, and its classical real Riesz
densities. -/
structure EigenRowData (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
    (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha) : Prop where
  hPE : P.E = profE K K' β ν (mZero K K' β ν)
  hPμ : P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1
  hPF : ∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0)
  hψe : ∀ U : (ouDomain ha).prod (ouDomain ha),
    ψ (coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
      (P.Rm (ν := ν) (by linarith)) U) = (lamA : ℂ) * ψ (U : Lp ℂ 2 (ouMeasure
        (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
  hreal : ∀ g, ψ (star g) = conj (ψ g)
  hEc : Continuous P.E
  hFc : Continuous P.F
  hlam : |lamA| ≤ (mZero K K' β ν).2.2.2.1 / 16
  hrep : ∀ g : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
    ψ g = inner ℂ (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) g.1 +
      inner ℂ (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) g.2
  hwu : star (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = wu
  hwv : star (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = wv
  hDu0 : ouRepD ha wu 0 = 0
  hDv0 : ouRepD ha wv 0 = 0
  hWuc : ContinuousOn (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) (Ici 0)
  hWvc : ContinuousOn (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) (Ici 0)
  hDuc : ContinuousOn (ouRepD ha wu) (Ici 0)
  hDvc : ContinuousOn (ouRepD ha wv) (Ici 0)
  hode : ∀ x, 0 < x →
    HasDerivAt (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))
      (ouRepD ha wu x) x ∧
    HasDerivAt (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))
      (ouRepD ha wv x) x ∧
    HasDerivAt (ouRepD ha wu) ((ν : ℂ)⁻¹ * ((lamA : ℂ) *
      ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x -
      ((ν⁻¹ * P.E x : ℝ) : ℂ) * ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x -
      ((P.μ - P.E x : ℝ) : ℂ) * ouRep ha (wu : Lp ℂ 2 (ouMeasure
        (mZero K K' β ν).2.2.2.1)) x +
      (((2 * ν - 1) * (mZero K K' β ν).2.2.2.1 * x : ℝ) : ℂ) * ouRepD ha wu x +
      (((1 - ν) * (mZero K K' β ν).2.2.2.1 * ((mZero K K' β ν).2.2.2.1 * x ^ 2 - 1) : ℝ) :
        ℂ) * ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x)) x ∧
    HasDerivAt (ouRepD ha wv) ((((mZero K K' β ν).2.2.2.1 * x : ℝ) : ℂ) * ouRepD ha wv x +
      ((lamA : ℂ) * ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x -
        ((ν⁻¹ * P.F x : ℝ) : ℂ) * ouRep ha (wv : Lp ℂ 2 (ouMeasure
          (mZero K K' β ν).2.2.2.1)) x -
        ((-P.F x : ℝ) : ℂ) * ouRep ha (wu : Lp ℂ 2 (ouMeasure
          (mZero K K' β ν).2.2.2.1)) x)) x

variable {K K' : ℝ → ℝ → ℝ}

/-- **Every Hyp-E row carries the data**: for all large `β`, every real left eigenrow
`ψ(𝓛U) = λψ(U)` (`U ∈ D(𝓛)`) of the realized coupled operator of the constructed family with
`|λ| ≤ a/16` has real Riesz densities in the operator domain that are classical solutions of the
real adjoint system with the Neumann conditions. -/
theorem eigenRowData_of_hypE (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
      (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
      P.E = profE K K' β ν (mZero K K' β ν) →
      P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 →
      (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
        asmF K K' β ν (mZero K K' β ν) (max x 0)) →
      (∀ U : (ouDomain ha).prod (ouDomain ha),
        ψ (coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith)) U) = (lamA : ℂ) * ψ (U : Lp ℂ 2 (ouMeasure
            (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) →
      (∀ g, ψ (star g) = conj (ψ g)) →
      |lamA| ≤ (mZero K K' β ν).2.2.2.1 / 16 →
      ∃ wu wv : ouDomain ha, EigenRowData K K' ν β hν1 hν2 ha P lamA ψ wu wv := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  refine ⟨max βA βZ, fun β hβ ha P lamA ψ hPE hPμ hPF hψe hreal hlam => ?_⟩
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨hy, hy0⟩ := hZ β (le_trans (le_max_right _ _) hβ) ν hνI
  have FA := hA β (le_trans (le_max_left _ _) hβ) ν hνI _ hy hy0
  have hPEc : Continuous P.E := by rw [hPE]; exact profE_continuous FA
  have hPFc : Continuous P.F := by
    have e : P.F = fun x => profE K K' β ν (mZero K K' β ν) x *
        asmF K K' β ν (mZero K K' β ν) (max x 0) := funext hPF
    rw [e]; exact profEF_continuous FA
  have hVc : Continuous P.Vm.f := continuous_const.sub hPEc
  have hBc : Continuous P.Bm.f := hPFc.neg
  have hCc : Continuous (P.Cm (ν := ν) (by linarith)).f := continuous_const.mul hPEc
  have hRrc : Continuous (P.Rm (ν := ν) (by linarith)).f := continuous_const.mul hPFc
  obtain ⟨wu, wv, hrep, hDu0, hDv0, hWuc, hWvc, hDuc, hDvc, hode⟩ :=
    adjoint_row_classical ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
      (P.Rm (ν := ν) (by linarith)) hVc hBc hCc hRrc ψ (lamA : ℂ) hψe
  obtain ⟨hwu, hwv⟩ := row_density_real ψ hrep hreal
  refine ⟨wu, wv, ⟨hPE, hPμ, hPF, hψe, hreal, hPEc, hPFc, hlam, hrep, hwu, hwv, hDu0, hDv0,
    hWuc, hWvc, hDuc, hDvc, fun x hx => ?_⟩⟩
  obtain ⟨h1, h2, h3, h4⟩ := hode x hx
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [Complex.conj_ofReal] at h3; exact h3
  · rw [Complex.conj_ofReal] at h4; exact h4

section Tail

set_option maxHeartbeats 4000000 in
/-- **Lemma `directv4:tail-growth` for every Hyp-E row of the constructed family**: the real parts `u = Re ŵ_u`,
`v = Re ŵ_v` of the Riesz densities satisfy, for `x ≥ R`, `|u| ≤ Cx^{-3/2}`, `|v| ≤ Cx^{1/2}`,
`|u'| + |v'| ≤ Cx^{-1/2}`, and the Gaussian fluxes `mv'`, `m(u' + a(L - 1)xu)` tend to `0`. -/
theorem eigenRow_tail (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
      (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
      EigenRowData K K' ν β hν1 hν2 ha P lamA ψ wu wv →
      ∃ R ≥ 1, ∃ C, (∀ x ≥ R,
          |(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re| ≤
            C * x ^ (-(3 / 2) : ℝ) ∧
          |(ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re| ≤
            C * x ^ (1 / 2 : ℝ) ∧
          |(ouRepD ha wu x).re| + |(ouRepD ha wv x).re| ≤ C * x ^ (-(1 / 2) : ℝ)) ∧
        Tendsto (fun x => gw (mZero K K' β ν).2.2.2.1 x * (ouRepD ha wv x).re) atTop (𝓝 0) ∧
        Tendsto (fun x => gw (mZero K K' β ν).2.2.2.1 x * ((ouRepD ha wu x).re +
          (mZero K K' β ν).2.2.2.1 * (ν⁻¹ - 1) * x *
            (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)) atTop (𝓝 0) := by
  obtain ⟨β₀, hfar⟩ := profile_far_bounds hF
  refine ⟨β₀, fun β hβ ha P lamA ψ wu wv D => ?_⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨a, hadef⟩ : ∃ a, a = (mZero K K' β ν).2.2.2.1 := ⟨_, rfl⟩
  obtain ⟨CE, CF, hCE, hCF⟩ := hfar β hβ ν ⟨hν1, hν2.le⟩ P D.hPE D.hPF
  -- the real parts and their derivatives
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun x => (ouRep ha (wu : Lp ℂ 2
      (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ, v = fun x => (ouRep ha (wv : Lp ℂ 2
      (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re := ⟨_, rfl⟩
  have hu1 : ∀ x, 0 < x → HasDerivAt u (ouRepD ha wu x).re x := fun x hx => by
    rw [hu]; exact hasDerivAt_re (D.hode x hx).1
  have hv1 : ∀ x, 0 < x → HasDerivAt v (ouRepD ha wv x).re x := fun x hx => by
    rw [hv]; exact hasDerivAt_re (D.hode x hx).2.1
  have hdu : ∀ x, 0 < x → deriv u x = (ouRepD ha wu x).re := fun x hx => (hu1 x hx).deriv
  have hdv : ∀ x, 0 < x → deriv v x = (ouRepD ha wv x).re := fun x hx => (hv1 x hx).deriv
  have hu2 : ∀ x, 0 < x → HasDerivAt (deriv u) ((ν : ℂ)⁻¹ * ((lamA : ℂ) *
      ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x -
      ((ν⁻¹ * P.E x : ℝ) : ℂ) * ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x -
      ((P.μ - P.E x : ℝ) : ℂ) * ouRep ha (wu : Lp ℂ 2 (ouMeasure
        (mZero K K' β ν).2.2.2.1)) x +
      (((2 * ν - 1) * (mZero K K' β ν).2.2.2.1 * x : ℝ) : ℂ) * ouRepD ha wu x +
      (((1 - ν) * (mZero K K' β ν).2.2.2.1 * ((mZero K K' β ν).2.2.2.1 * x ^ 2 - 1) : ℝ) :
        ℂ) * ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x)).re x := by
    intro x hx
    refine (hasDerivAt_re (D.hode x hx).2.2.1).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with t ht using hdu t ht
  have hv2 : ∀ x, 0 < x → HasDerivAt (deriv v) (((((mZero K K' β ν).2.2.2.1 * x : ℝ) : ℂ) *
      ouRepD ha wv x + ((lamA : ℂ) * ouRep ha (wv : Lp ℂ 2 (ouMeasure
        (mZero K K' β ν).2.2.2.1)) x - ((ν⁻¹ * P.F x : ℝ) : ℂ) * ouRep ha (wv : Lp ℂ 2
          (ouMeasure (mZero K K' β ν).2.2.2.1)) x - ((-P.F x : ℝ) : ℂ) * ouRep ha (wu : Lp ℂ 2
            (ouMeasure (mZero K K' β ν).2.2.2.1)) x))).re x := by
    intro x hx
    refine (hasDerivAt_re (D.hode x hx).2.2.2).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with t ht using hdv t ht
  -- the system for `(u, v)`
  have hequ : ∀ x ≥ 1, deriv (deriv u) x + (ν⁻¹ - 2) * a * x * deriv u x -
      (a * (ν⁻¹ - 1) * (a * x ^ 2 - 1) + ν⁻¹ * (lamA - P.μ) + ν⁻¹ * P.E x) * u x +
      ν⁻¹ ^ 2 * P.E x * v x = 0 := by
    intro x hx
    have hx0 : 0 < x := by linarith
    rw [(hu2 x hx0).deriv, hdu x hx0, hu, hv, hadef]
    simp only
    rw [← Complex.ofReal_inv]
    simp only [Complex.sub_re, Complex.add_re, re_real_mul]
    field_simp
    ring
  have heqv : ∀ x ≥ 1, deriv (deriv v) x - a * x * deriv v x - (lamA - ν⁻¹ * P.F x) * v x -
      P.F x * u x = 0 := by
    intro x hx
    have hx0 : 0 < x := by linarith
    rw [(hv2 x hx0).deriv, hdv x hx0, hu, hv, hadef]
    simp only
    simp only [Complex.sub_re, Complex.add_re, re_real_mul]
    ring
  -- square integrability
  have hL2 : IntegrableOn (fun s => (u s ^ 2 + v s ^ 2) * gw a s) (Ioi 0) := by
    obtain ⟨hIu, -, -⟩ := domain_sq_facts ha wu (le_refl (0 : ℝ))
    obtain ⟨hIv, -, -⟩ := domain_sq_facts ha wv (le_refl (0 : ℝ))
    refine (hIu.add hIv).mono' ?_ ?_
    · have hc : ContinuousOn (fun s => (u s ^ 2 + v s ^ 2) * gw a s) (Ioi 0) := by
        rw [hu, hv]
        have hgc : Continuous (gw a) := by unfold gw; fun_prop
        refine ContinuousOn.mul ?_ hgc.continuousOn
        exact (((Complex.continuous_re.comp_continuousOn
          (D.hWuc.mono Ioi_subset_Ici_self)).pow 2).add
          ((Complex.continuous_re.comp_continuousOn (D.hWvc.mono Ioi_subset_Ici_self)).pow 2))
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · refine Filter.Eventually.of_forall fun s => ?_
      have hg : gw a s = ouW a s := by rw [ouW_eq_exp]; rfl
      rw [hg, hu, hv, hadef]
      simp only [Real.norm_eq_abs]
      have h1 := Complex.re_sq_le_normSq (ouRep ha (wu : Lp ℂ 2
        (ouMeasure (mZero K K' β ν).2.2.2.1)) s)
      have h2 := Complex.re_sq_le_normSq (ouRep ha (wv : Lp ℂ 2
        (ouMeasure (mZero K K' β ν).2.2.2.1)) s)
      rw [Complex.normSq_eq_norm_sq] at h1 h2
      have hw := (ouW_pos (mZero K K' β ν).2.2.2.1 s).le
      rw [abs_of_nonneg (by positivity), Pi.add_apply]
      have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hw
      nlinarith
  have hL1 : 1 < ν⁻¹ := by rw [lt_inv_comm₀ one_pos hν0, inv_one]; exact hν2
  have hamZ : 0 < a := by rw [hadef]; exact ha
  have hlam : |lamA| ≤ a / 16 := by rw [hadef]; exact D.hlam
  obtain ⟨R, hR1, C, hbd, ht1, ht2⟩ := tail_growth_full (U := Ioi 0) hamZ hL1 hlam isOpen_Ioi
    (fun x hx => mem_Ioi.mpr (lt_of_lt_of_le one_pos hx))
    (fun x hx => (hu1 x hx).differentiableAt) (fun x hx => (hu2 x hx).differentiableAt)
    (fun x hx => (hv1 x hx).differentiableAt) (fun x hx => (hv2 x hx).differentiableAt)
    D.hFc.continuousOn (fun x _ => P.hE0 x) (fun x _ => P.hF0 x) hCE hCF hequ heqv hL2
  refine ⟨R, hR1, C, fun x hx => ?_, ?_, ?_⟩
  · have hx0 : 0 < x := by linarith
    obtain ⟨b1, b2, b3⟩ := hbd x hx
    rw [hdu x hx0, hdv x hx0] at b3
    rw [hu] at b1; rw [hv] at b2
    exact ⟨b1, b2, b3⟩
  · rw [hadef] at ht1
    refine ht1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [hdv x hx]
  · rw [hadef] at ht2
    refine ht2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [hdu x hx, hu]

end Tail

/-- **The real densities of a Hyp-E row solve the real adjoint system.** -/
theorem rowODE_of_eigen {ν β : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν < 1}
    {ha : 0 < (mZero K K' β ν).2.2.2.1} {P : CoupledProfile} {lamA : ℝ}
    {ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ} {wu wv : ouDomain ha}
    (D : EigenRowData K K' ν β hν1 hν2 ha P lamA ψ wu wv) :
    RowODE (mZero K K' β ν).2.2.2.1 ν lamA P.μ P.E P.F
      (fun x => (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
      (fun x => (ouRepD ha wu x).re)
      (fun x => (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
      (fun x => (ouRepD ha wv x).re) where
  du x hx := hasDerivAt_re (D.hode x hx).1
  dv x hx := hasDerivAt_re (D.hode x hx).2.1
  du' x hx := (hasDerivAt_re (D.hode x hx).2.2.1).congr_deriv (by
    rw [← Complex.ofReal_inv]
    simp only [Complex.sub_re, Complex.add_re, re_real_mul] <;> ring)
  dv' x hx := (hasDerivAt_re (D.hode x hx).2.2.2).congr_deriv (by
    simp only [Complex.sub_re, Complex.add_re, re_real_mul] <;> ring)
  cu := Complex.continuous_re.comp_continuousOn D.hWuc
  cv := Complex.continuous_re.comp_continuousOn D.hWvc
  cu' := Complex.continuous_re.comp_continuousOn D.hDuc
  cv' := Complex.continuous_re.comp_continuousOn D.hDvc
  u'0 := by simp only [D.hDu0, Complex.zero_re]
  v'0 := by simp only [D.hDv0, Complex.zero_re]


/-- **Every Hyp-E row has the qualitative growth** (`eigenRow_tail`). -/
theorem rowGrowth_of_eigen (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
      (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
      EigenRowData K K' ν β hν1 hν2 ha P lamA ψ wu wv →
      RowGrowth (mZero K K' β ν).2.2.2.1 ν
        (fun x => (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
        (fun x => (ouRepD ha wu x).re)
        (fun x => (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
        (fun x => (ouRepD ha wv x).re) := by
  obtain ⟨β₀, htail⟩ := eigenRow_tail hF hν1 hν2
  refine ⟨β₀, fun β hβ ha P lamA ψ wu wv D => ?_⟩
  obtain ⟨R, hR1, C, hbd, hlv, hlu⟩ := htail β hβ ha P lamA ψ wu wv D
  have Rd := rowODE_of_eigen D
  have hR0 : 0 < R := by linarith
  have hpow : ∀ x ≥ R, x ^ (-(3 / 2) : ℝ) ≤ x ^ (1 / 2 : ℝ) := fun x hx =>
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hpow' : ∀ x ≥ R, x ^ (-(1 / 2) : ℝ) ≤ x ^ (1 / 2 : ℝ) := fun x hx =>
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hC0 : 0 ≤ C := by
    have h := (hbd R le_rfl).1
    have hp : 0 < R ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos hR0 _
    by_contra hneg
    push Not at hneg
    have : C * R ^ (-(3 / 2) : ℝ) < 0 := mul_neg_of_neg_of_pos hneg hp
    linarith [abs_nonneg ((ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) R).re)]
  obtain ⟨C1, h1⟩ := linear_growth_of_tail hR1 Rd.cu (fun x hx =>
    (hbd x hx).1.trans (mul_le_mul_of_nonneg_left (hpow x hx) hC0))
  obtain ⟨C2, h2⟩ := linear_growth_of_tail hR1 Rd.cv (fun x hx => (hbd x hx).2.1)
  obtain ⟨C3, h3⟩ := linear_growth_of_tail hR1 Rd.cu' (fun x hx => by
    have h := (hbd x hx).2.2
    have := abs_nonneg (ouRepD ha wv x).re
    exact (le_trans (by linarith) h).trans (mul_le_mul_of_nonneg_left (hpow' x hx) hC0))
  obtain ⟨C4, h4⟩ := linear_growth_of_tail hR1 Rd.cv' (fun x hx => by
    have h := (hbd x hx).2.2
    have := abs_nonneg (ouRepD ha wu x).re
    exact (le_trans (by linarith) h).trans (mul_le_mul_of_nonneg_left (hpow' x hx) hC0))
  refine ⟨⟨|C1| + |C2| + |C3| + |C4|, fun x hx => ?_⟩, hlv, hlu⟩
  have hx1 : 0 ≤ 1 + x := by linarith
  have k1 := h1 x hx
  have k2 := h2 x hx
  have k3 := h3 x hx
  have k4 := h4 x hx
  have b1 : C1 ≤ |C1| + |C2| + |C3| + |C4| := by
    linarith [le_abs_self C1, abs_nonneg C2, abs_nonneg C3, abs_nonneg C4]
  have b2 : C2 ≤ |C1| + |C2| + |C3| + |C4| := by
    linarith [le_abs_self C2, abs_nonneg C1, abs_nonneg C3, abs_nonneg C4]
  have b3 : C3 ≤ |C1| + |C2| + |C3| + |C4| := by
    linarith [le_abs_self C3, abs_nonneg C1, abs_nonneg C2, abs_nonneg C4]
  have b4 : C4 ≤ |C1| + |C2| + |C3| + |C4| := by
    linarith [le_abs_self C4, abs_nonneg C1, abs_nonneg C2, abs_nonneg C3]
  have a1 := mul_le_mul_of_nonneg_right b1 hx1
  have a2 := mul_le_mul_of_nonneg_right b2 hx1
  have a3 := mul_le_mul_of_nonneg_right b3 hx1
  have a4 := mul_le_mul_of_nonneg_right b4 hx1
  exact ⟨k1.trans a1, k2.trans a2, k3.trans a3, k4.trans a4⟩


end ThermoBlowup
