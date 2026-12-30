/-
Copyright (c) 2026. All rights reserved.

The actual amplitude row of the constructed family satisfies Hypotheses `directv4:hyp:E`: it is a
nonzero real left eigenrow with real eigenvalue `|λ_amp| ≤ a/16`, its Riesz densities are real,
lie in the Hermite domain, and are classical `C²` solutions of the adjoint system (A1), (A2) with
the Neumann conditions (Lemma `directv4:lem:adj` for the actual row).
-/
import ThermoBlowup.AmpNormal
import ThermoBlowup.AdjointRow
import ThermoBlowup.RowEigen

open MeasureTheory Set Filter Topology Metric ComplexConjugate

namespace ThermoBlowup

section AmpRow

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **The actual amplitude row** (Hypotheses `directv4:hyp:E` and Lemma `directv4:lem:adj` for the
constructed family): for fixed `ν ∈ [1/2, 1)`, `N₀ ≥ N_pocket` and all large `β`, the dual row
`ψ_amp` of `Π_amp = φ_amp ⊗ ψ_amp` is a left eigenrow, `ψ(𝓛U) = λ_ampψ(U)` on `D(𝓛)`, it is real,
`ψ(ḡ) = conj ψ(g)`, `ψ(φ_amp) = 1`, `|λ_amp| ≤ a/16`, and its Riesz densities `(w_u, w_v)` are
real, lie in the Hermite domain and are classical: `ŵ_u'(0) = ŵ_v'(0) = 0` and on `(0, ∞)`
`νŵ_u'' = λŵ_u - ν⁻¹Eŵ_v - (μ - E)ŵ_u + (2ν - 1)axŵ_u' + (1 - ν)a(ax² - 1)ŵ_u`,
`ŵ_v'' = axŵ_v' + λŵ_v - ν⁻¹Efŵ_v + Efŵ_u`. -/
theorem ampv4_row_family (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : pocketN0 ≤ N₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith)) φ = (lamA : ℂ) • (φ : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
        ouRep ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0 = 1 ∧
        star (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φ ∧
        ψ (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 1 ∧
        (∀ U : (ouDomain ha).prod (ouDomain ha),
          ψ (coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith)) U) = (lamA : ℂ) * ψ (U : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
        (∀ g, ψ (star g) = conj (ψ g)) ∧ Continuous P.E ∧ Continuous P.F ∧
        |lamA| ≤ (mZero K K' β ν).2.2.2.1 / 16 ∧
        (∀ g : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
          ψ g = inner ℂ (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) g.1 +
            inner ℂ (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) g.2) ∧
        star (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = wu ∧
        star (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = wv ∧
        ouRepD ha wu 0 = 0 ∧ ouRepD ha wv 0 = 0 ∧
        ContinuousOn (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) (Ici 0) ∧
        ContinuousOn (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) (Ici 0) ∧
        ContinuousOn (ouRepD ha wu) (Ici 0) ∧ ContinuousOn (ouRepD ha wv) (Ici 0) ∧
        ∀ x, 0 < x →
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
                (mZero K K' β ν).2.2.2.1)) x)) x := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨KA, KN, -, -, β₀, h⟩ := ampv4_normal_family hF hν1 hν2 hN₀
  refine ⟨β₀, fun β hβ => ?_⟩
  obtain ⟨ha, P, R, lamA, φ, ψ, hPE, hPμ, hPF, HR, -, hφe, hφ0, hφl, -, hψ1, hψP, -, -, hφr,
    hlA, hSa, hl1, ha400, hPEc, hPFc⟩ := h β hβ
  -- the canonical resolvent
  obtain ⟨R₀, H₀, hR₀d, -, -⟩ := coupled_resolvent ha hν1 hν2.le P.Vm P.Bm
    (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith))
  have hra : 0 < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) :=
    lt_of_le_of_lt (abs_nonneg _) hlA
  have hPi0 : ∀ g, rieszP R₀ 0 (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
      kumG ((mZero K K' β ν).2.2.2.1 / 2)) g = ψ g • (φ : Lp ℂ 2 (ouMeasure
        (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := fun g => by
    rw [← rieszP_congr_res HR H₀ hra.le hSa]; exact hψP g
  have hRc : ContinuousOn R₀ (sphere (0 : ℂ) (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
      kumG ((mZero K K' β ν).2.2.2.1 / 2))) := hR₀d.continuousOn.mono hSa
  have hφne : (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hφl
    have : 0 < 1 / (12 * ((mZero K K' β ν).2.2.2.1 + 1)) := by
      have : (0 : ℝ) < (mZero K K' β ν).2.2.2.1 + 1 := by linarith
      positivity
    linarith
  have hlam : dist (lamA : ℂ) 0 < 2 * (mZero K K' β ν).2.2.2.1 * N₀ /
      kumG ((mZero K K' β ν).2.2.2.1 / 2) := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hlA
  -- the left eigenrow and its realness
  have hψe := row_eigen_of_rank_one (T := coupledLin ha hν1 hν2.le P.Vm P.Bm
    (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith))) H₀ hra.le hSa hRc φ ψ hφe hφne
    hPi0
  have hreal := coupled_row_real ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
    (P.Rm (ν := ν) (by linarith)) H₀ hra.le hSa hRc φ ψ hφe hφne hφr hlam hPi0 hψ1
  -- the classical densities
  have hVc : Continuous P.Vm.f := continuous_const.sub hPEc
  have hBc : Continuous P.Bm.f := hPFc.neg
  have hCc : Continuous (P.Cm (ν := ν) (by linarith)).f := continuous_const.mul hPEc
  have hRrc : Continuous (P.Rm (ν := ν) (by linarith)).f := continuous_const.mul hPFc
  obtain ⟨wu, wv, hrep, hDu0, hDv0, hWuc, hWvc, hDuc, hDvc, hode⟩ :=
    adjoint_row_classical ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
      (P.Rm (ν := ν) (by linarith)) hVc hBc hCc hRrc ψ (lamA : ℂ) hψe
  obtain ⟨hwu, hwv⟩ := row_density_real ψ hrep hreal
  refine ⟨ha, P, lamA, φ, ψ, wu, wv, hPE, hPμ, hPF, hφe, hφ0, hφr, hψ1, hψe, hreal, hPEc, hPFc,
    ?_, hrep,
    hwu, hwv, hDu0, hDv0, hWuc, hWvc, hDuc, hDvc, fun x hx => ?_⟩
  · have : (1 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 / 16 := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    linarith
  · obtain ⟨h1, h2, h3, h4⟩ := hode x hx
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [Complex.conj_ofReal] at h3; exact h3
    · rw [Complex.conj_ofReal] at h4; exact h4

end AmpRow

end ThermoBlowup
