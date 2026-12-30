/-
Copyright (c) 2026. All rights reserved.

The data of the actual amplitude row of the constructed family, bundled as a structure, and the
qualitative tail bounds of Lemma `directv4:tail-growth` for it.
-/
import ThermoBlowup.AmpRow
import ThermoBlowup.TailLocal
import ThermoBlowup.ProfileHyp

open MeasureTheory Set Filter Topology Metric ComplexConjugate

namespace ThermoBlowup

/-- **The actual amplitude row data** at the parameter `β` (as a property of the data): the
coupled profile, the real amplitude eigenvalue and column, the real dual row and its classical real
Riesz densities. -/
structure AmpRowData (K K' : ℝ → ℝ → ℝ) (ν N₀ β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
    (φ : (ouDomain ha).prod (ouDomain ha))
    (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha) : Prop where
  hPE : P.E = profE K K' β ν (mZero K K' β ν)
  hPμ : P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1
  hPF : ∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0)
  hφe : coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
    (P.Rm (ν := ν) (by linarith)) φ = (lamA : ℂ) • (φ : Lp ℂ 2 (ouMeasure
      (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
  hφ0 : ouRep ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0 = 1
  hφr : star (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φ
  hψ1 : ψ (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 1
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

/-- **The actual amplitude row exists** for all large `β`. -/
theorem ampRowData_exists (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : pocketN0 ≤ N₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
      (φ : (ouDomain ha).prod (ouDomain ha))
      (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
      AmpRowData K K' ν N₀ β hν1 hν2 ha P lamA φ ψ wu wv := by
  obtain ⟨β₀, h⟩ := ampv4_row_family hF hν1 hν2 hN₀
  refine ⟨β₀, fun β hβ => ?_⟩
  obtain ⟨ha, P, lamA, φ, ψ, wu, wv, hPE, hPμ, hPF, hφe, hφ0, hφr, hψ1, hψe, hreal, hEc, hFc,
    hlam, hrep, hwu, hwv, hDu0, hDv0, hWuc, hWvc, hDuc, hDvc, hode⟩ := h β hβ
  exact ⟨ha, P, lamA, φ, ψ, wu, wv, ⟨hPE, hPμ, hPF, hφe, hφ0, hφr, hψ1, hψe, hreal, hEc, hFc,
    hlam, hrep, hwu, hwv, hDu0, hDv0, hWuc, hWvc, hDuc, hDvc, hode⟩⟩

section Tail

/-- The real part of a derivative. -/
lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t => (f t).re) f'.re x := by
  have := (Complex.reCLM.hasFDerivAt (x := f x)).comp_hasDerivAt x h
  exact this

/-- Far-field coefficient bounds of the constructed profile: `E(1 + x)² ≤ C_E`,
`Ef(1 + x) ≤ C_F` for `x ≥ 1`. -/
lemma profile_far_bounds (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ P : CoupledProfile,
      P.E = profE K K' β ν (mZero K K' β ν) →
      (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
        asmF K K' β ν (mZero K K' β ν) (max x 0)) →
      ∃ CE CF : ℝ, (∀ x ≥ 1, P.E x * (1 + x) ^ 2 ≤ CE) ∧ (∀ x ≥ 1, P.F x * (1 + x) ≤ CF) := by
  obtain ⟨C, -, βH, hH⟩ := profile_hyp_H hF (M := 10) (by norm_num)
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  refine ⟨max βH βZ, fun β hβ ν hν P hPE hPF => ?_⟩
  obtain ⟨hy, hG⟩ := hZ β (le_trans (le_max_right _ _) hβ) ν hν
  obtain ⟨ξm, -, -, ⟨hP1, -⟩, -, ⟨-, hH3b, -, hH3d⟩, -⟩ :=
    hH β (le_trans (le_max_left _ _) hβ) ν hν _ hy hG
  have hPm : 0 < asmP K K' β ν (mZero K K' β ν) ξm := lt_of_lt_of_le (Real.exp_pos _) hP1
  refine ⟨9 * P.KE + 20 * asmP K K' β ν (mZero K K' β ν) ξm ^ 2, 3 * P.KF + 1, fun x hx => ?_,
    fun x hx => ?_⟩
  · have hE0 := P.hE0 x
    by_cases h2 : 2 ≤ x
    · have hEx : P.E x = Real.exp (asmW K K' β ν (mZero K K' β ν) x) := by
        rw [hPE]; unfold profE; rw [max_eq_left (by linarith)]
      have hb := (hH3b x h2).2
      rw [hEx]
      have h1 : (0 : ℝ) < (1 + x) ^ 2 := by positivity
      rw [le_div_iff₀ h1] at hb
      have : 0 ≤ 9 * P.KE := by have := P.KE0; positivity
      linarith
    · have hx2 : (1 + x) ^ 2 ≤ 9 := by nlinarith
      have hEb := P.hEb x
      have : P.E x * (1 + x) ^ 2 ≤ P.KE * 9 := mul_le_mul hEb hx2 (by positivity) P.KE0
      have : 0 ≤ 20 * asmP K K' β ν (mZero K K' β ν) ξm ^ 2 := by positivity
      linarith
  · have hF0 := P.hF0 x
    by_cases h2 : 2 ≤ x
    · have hFx : P.F x = Real.exp (asmW K K' β ν (mZero K K' β ν) x) *
          asmF K K' β ν (mZero K K' β ν) x := by
        rw [hPF]; unfold profE; rw [max_eq_left (by linarith)]
      have hb := hH3d x h2
      rw [hFx]
      have h1 : (0 : ℝ) < 1 + x := by linarith
      rw [le_div_iff₀ h1] at hb
      have he : Real.exp (-(asmP K K' β ν (mZero K K' β ν) ξm / 50)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ asmP K K' β ν (mZero K K' β ν) ξm := hPm.le
        linarith
      have : 0 ≤ 3 * P.KF := by have := P.KF0; positivity
      linarith
    · have hx2 : 1 + x ≤ 3 := by linarith
      have hFb := P.hFb x
      have : P.F x * (1 + x) ≤ P.KF * 3 := mul_le_mul hFb hx2 (by linarith) P.KF0
      linarith

lemma re_real_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by simp

set_option maxHeartbeats 4000000 in
/-- **Lemma `directv4:tail-growth` for the actual amplitude row**: the real parts `u = Re ŵ_u`,
`v = Re ŵ_v` of the Riesz densities satisfy, for `x ≥ R`, `|u| ≤ Cx^{-3/2}`, `|v| ≤ Cx^{1/2}`,
`|u'| + |v'| ≤ Cx^{-1/2}`, and the Gaussian fluxes `mv'`, `m(u' + a(L - 1)xu)` tend to `0`. -/
theorem ampRow_tail (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
      (φ : (ouDomain ha).prod (ouDomain ha))
      (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
      AmpRowData K K' ν N₀ β hν1 hν2 ha P lamA φ ψ wu wv →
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
  refine ⟨β₀, fun β hβ ha P lamA φ ψ wu wv D => ?_⟩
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

end ThermoBlowup
