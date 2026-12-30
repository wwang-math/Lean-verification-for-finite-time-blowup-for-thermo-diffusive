/-
Copyright (c) 2026. All rights reserved.

# The direct adjoint lemmas for every Hyp-E row of the constructed family

Lemmas `directv4:lem:flux`, `directv4:lem:fuelhot`, `directv4:lem:psiv-hot` and
`directv4:lem:hot`, stated for the constructed family: for all large `β`, every real left
eigenrow `ψ(𝓛U) = λψ(U)` (`U ∈ D(𝓛)`, `λ ∈ ℝ`, `|λ| ≤ a/16`) of the realized frozen operator
(Hypotheses `directv4:hyp:E`, `HypERow`) has Riesz densities `ψ_u = Re ŵ_u`, `ψ_v = Re ŵ_v`
satisfying the conclusions of the lemmas, with the true scale `P` (`νP²/2 = max E`), the cut
`Z = M log P`, `ξ₊ = ξ(Z) = 1 + (Z - c₀)/P` and the family constants of Hypotheses
`directv4:hyp:H` (`η_h = 20`, `c_f = 1/50`, `c_h = 1/400`, so `c₁ = √c_h/2 = 1/40`).
-/
import ThermoBlowup.DirectRowsAbstract

open Real Set Filter Topology MeasureTheory Metric ComplexConjugate

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- The real density `Re ŵ` of a Riesz density `w` (`ψ_u = Re ŵ_u`, `ψ_v = Re ŵ_v`). -/
noncomputable def rowRe {a : ℝ} (ha : 0 < a) (w : ouDomain ha) (x : ℝ) : ℝ :=
  (ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x).re

/-- The derivative `Re ŵ'` of the real density. -/
noncomputable def rowReD {a : ℝ} (ha : 0 < a) (w : ouDomain ha) (x : ℝ) : ℝ :=
  (ouRepD ha w x).re

/-- `E = e^w` of the frozen operator of the constructed family. -/
noncomputable def rowE (K K' : ℝ → ℝ → ℝ) (ν β x : ℝ) : ℝ := profE K K' β ν (mZero K K' β ν) x

/-- `Ef` of the frozen operator of the constructed family. -/
noncomputable def rowEf (K K' : ℝ → ℝ → ℝ) (ν β x : ℝ) : ℝ :=
  profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0)

/-- **Hypotheses `directv4:hyp:E` for the constructed family** at `β`: `Pr` carries the
coefficients `E = e^w`, `Ef`, `μ` of the frozen operator, and `ψ` is a real left eigenrow
`ψ(𝓛U) = λψ(U)` (`U ∈ D(𝓛)`) of the realized operator `𝓛 = 𝓛_β`, `λ ∈ ℝ`, `|λ| ≤ a/16`. -/
def HypERow (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lam : ℝ)
    (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) : Prop :=
  Pr.E = profE K K' β ν (mZero K K' β ν) ∧
  Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
  (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
    asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
  (∀ U : (ouDomain ha).prod (ouDomain ha),
    ψ (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
      (Pr.Rm (ν := ν) (by linarith)) U) = (lam : ℂ) * ψ (U : Lp ℂ 2 (ouMeasure
        (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
  (∀ g, ψ (star g) = conj (ψ g)) ∧
  |lam| ≤ (mZero K K' β ν).2.2.2.1 / 16

/-- `(w_u, w_v)` are the Riesz densities of `ψ`: `ψ(g) = ⟨w_u, g_u⟩ + ⟨w_v, g_v⟩`. -/
def RowDensities {a : ℝ} (ha : 0 < a)
    (ψ : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ) (wu wv : ouDomain ha) : Prop :=
  ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
    ψ g = inner ℂ (wu : Lp ℂ 2 (ouMeasure a)) g.1 + inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) g.2

theorem directHyp_family_scale (hF : ColdFamily K K') :
    ∃ Cq : ℝ, 0 < Cq ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
      ∃ P : ℝ, DirectHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) P innerC0 Cq
        (profE K K' β ν (mZero K K' β ν))
        (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
        (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) ∧
        ∃ ξm, 0 ≤ ξm ∧ profE K K' β ν (mZero K K' β ν) ξm = ν * P ^ 2 / 2 := by
  obtain ⟨Cq, hCq, βH, hH⟩ := profile_hyp_H hF (M := 100) (by norm_num)
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βS, hS⟩ := steady_profile_family hF
  obtain ⟨βE, -, hEnv⟩ := core_envelope_family hF
  obtain ⟨βc, hcore⟩ := core_facts hF
  refine ⟨Cq, hCq, max (max βH βZ) (max βS (max βE βc)), fun β hβ ν hν1 hν2 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβH, hβZ⟩, hβS, hβE, hβc⟩ := hβ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨hy, hG⟩ := hZ β hβZ ν hνI
  obtain ⟨ξm, hξm, hwmax, ⟨hP1, hP2, hμ1, hμ2, hm1, hm2, hf00, hβP, hfc⟩, hH2, ⟨h3i, h3ii, h3iii,
    h3iv⟩, hH4⟩ := hH β hβH ν hνI _ hy hG
  have hSP := hS β hβS ν hνI
  obtain ⟨hfcont, henv⟩ := hEnv β hβE ν hνI
  obtain ⟨ha400, -, -, h1b, -, -, -, -, -, -, -, -⟩ := hcore β hβc ν hνI
  set a := (mZero K K' β ν).2.2.2.1 with hadef
  set P := asmP K K' β ν (mZero K K' β ν) ξm with hPdef
  have hβν : 0 < β * ν := mul_pos (by linarith) hν0
  have hPsq : P ^ 2 = 2 * exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν := by
    rw [hPdef]; unfold asmP
    rw [Real.sq_sqrt (by positivity)]
  have hPl := P_large ha400 hP1
  have hP0 : 0 < P := by linarith
  have hwc : ContinuousOn (asmW K K' β ν (mZero K K' β ν)) (Ici 0) := fun x hx =>
    ((hSP.ode x hx).2.2.1).continuousAt.continuousWithinAt
  have hEc' : ContinuousOn (profE K K' β ν (mZero K K' β ν)) (Ici 0) := by
    have : ContinuousOn (fun x => exp (asmW K K' β ν (mZero K K' β ν) x)) (Ici 0) :=
      continuous_exp.comp_continuousOn hwc
    exact this.congr (fun x hx => by unfold profE; rw [max_eq_left (mem_Ici.mp hx)])
  have hEm : profE K K' β ν (mZero K K' β ν) ξm = ν * P ^ 2 / 2 := by
    unfold profE
    rw [max_eq_left hξm, hPsq]
    field_simp
  refine ⟨P, ?_, ξm, hξm, hEm⟩
  exact {
    ha := ha400
    hν1 := hν1
    hν2 := hν2
    hPa := ⟨hP1, hP2⟩
    hμ := ⟨hμ1, hμ2⟩
    hm1 := ⟨hm1, hm2⟩
    hf0 := by rw [hf00]; exact hβP
    hfcold := fun ξ hξ => (hfc ξ hξ).2
    henv := fun x hx => by
      obtain ⟨h1, h2⟩ := henv x hx
      rw [hf00]
      refine ⟨by have := mul_pos h1 hβν; rwa [div_mul_cancel₀ _ hβν.ne'] at this, ?_⟩
      rw [div_le_iff₀ hβν] at h2
      linarith
    hE := fun x hx => by
      refine ⟨(exp_pos _).le, ?_⟩
      unfold profE
      rw [max_eq_left hx]
      have h1 := exp_le_exp.mpr (hwmax x hx)
      have h2 : exp (asmW K K' β ν (mZero K K' β ν) ξm) = ν * P ^ 2 / 2 := by
        rw [hPsq]; field_simp
      linarith
    hEc := hEc'
    hF := fun x hx => by simp only [max_eq_left hx]
    hFc := by
      have h1 : ContinuousOn (fun x => profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) x) (Ici 0) := hEc'.mul hfcont
      exact h1.congr (fun x hx => by simp only [max_eq_left (mem_Ici.mp hx)])
    hfc := hfcont
    hode := fun x hx => by
      obtain ⟨h1, h2, -, -⟩ := hSP.ode x hx
      refine ⟨h1, ?_⟩
      unfold profE
      rw [max_eq_left hx]
      exact h2
    hf'0 := hSP.nf
    hH2 := fun η hη => by
      have h := hH2 η hη
      unfold momQ momF at h
      unfold profE
      rw [max_eq_left (xi_nonneg_of_cut hPl (by linarith))]
      exact h
    hH3i := fun ξ h1 h2 => by
      unfold profE
      have hc := innerC0_bounds
      have hξ : 0 ≤ ξ := by
        by_contra hneg
        push_neg at hneg
        have : P * (ξ - 1) < 0 := mul_neg_of_pos_of_neg hP0 (by linarith)
        linarith
      rw [max_eq_left hξ]
      exact h3i ξ h1 h2
    hH3ii := fun ξ h2 => by
      unfold profE
      rw [max_eq_left (by linarith)]
      exact h3ii ξ h2
    hH3iii := h3iii
    hH3iv := fun ξ h2 => by
      unfold profE
      rw [max_eq_left (by linarith)]
      exact h3iv ξ h2
    hH4 := fun ξ hξ => by
      unfold profE
      rw [max_eq_left hξ.1]
      exact hH4 ξ hξ }


/-- **Every Hyp-E row of the constructed family, set up**: for all large `β`, with the true scale
`P` (`νP²/2 = max E`) and the profile hypotheses `DirectHyp`, every row satisfying
`HypERow` has Riesz densities whose real parts solve the real adjoint system (`RowODE`) and have
the qualitative growth (`RowGrowth`). -/
theorem hypE_setup (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∃ P : ℝ,
      DirectHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) P innerC0 Cq
        (profE K K' β ν (mZero K K' β ν))
        (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
        (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) ∧
      (∃ ξm, 0 ≤ ξm ∧ profE K K' β ν (mZero K K' β ν) ξm = ν * P ^ 2 / 2) ∧
      ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lam : ℝ)
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        HypERow K K' ν β hν1 hν2 ha Pr lam ψ →
        ∃ wu wv : ouDomain ha, RowDensities ha ψ wu wv ∧
          RowODE (mZero K K' β ν).2.2.2.1 ν lam (famMu K K' ν β)
            (profE K K' β ν (mZero K K' β ν))
            (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
            (rowRe ha wu) (rowReD ha wu) (rowRe ha wv) (rowReD ha wv) ∧
          RowGrowth (mZero K K' β ν).2.2.2.1 ν (rowRe ha wu) (rowReD ha wu) (rowRe ha wv)
            (rowReD ha wv) ∧
          (∀ x, |profE K K' β ν (mZero K K' β ν) x| ≤ Pr.KE) ∧
          (∀ x, |profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0)| ≤
            Pr.KF) := by
  obtain ⟨Cq, hCq, βH, hH⟩ := directHyp_family_scale hF
  obtain ⟨βE, hE⟩ := eigenRowData_of_hypE hF hν1 hν2
  obtain ⟨βG, hG⟩ := rowGrowth_of_eigen hF hν1 hν2
  refine ⟨Cq, hCq, max (max βH βE) βG, fun β hβ => ?_⟩
  have hβH : βH ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβE : βE ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβG : βG ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨P, H, hscale⟩ := hH β hβH ν hν1 hν2
  refine ⟨P, H, hscale, fun ha Pr lam ψ hrow => ?_⟩
  obtain ⟨hPE, hPμ, hPF, hψe, hreal, hlam⟩ := hrow
  obtain ⟨wu, wv, D⟩ := hE β hβE ha Pr lam ψ hPE hPμ hPF hψe hreal hlam
  have G := hG β hβG ha Pr lam ψ wu wv D
  have R0 := rowODE_of_eigen D
  have hPF' : Pr.F = fun x =>
      profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0) :=
    funext D.hPF
  rw [D.hPE, D.hPμ, hPF'] at R0
  refine ⟨wu, wv, D.hrep, R0, G, fun x => ?_, fun x => ?_⟩
  · rw [← hPE, abs_of_nonneg (Pr.hE0 x)]; exact Pr.hEb x
  · rw [← hPF x, abs_of_nonneg (Pr.hF0 x)]; exact Pr.hFb x


/-- `m_ν(ξ)Ψ'(ξ) = m(ξ)(u'(ξ) + a(L - 1)ξu(ξ))` for `Ψ = hu`, `h = e^{a(L-1)ξ²/2}`,
`m_ν = e^{-aLξ²/2}` (`ξ > 0`). -/
lemma RowODE.psi_deriv {a ν lam μ : ℝ} {E F u u' v v' : ℝ → ℝ}
    (R : RowODE a ν lam μ E F u u' v v') {ξ : ℝ} (hξ : 0 < ξ) :
    exp (-(a * ν⁻¹ * ξ ^ 2) / 2) * deriv (fun x => exp (a * (ν⁻¹ - 1) * x ^ 2 / 2) * u x) ξ =
      gw a ξ * (u' ξ + a * (ν⁻¹ - 1) * ξ * u ξ) := by
  have hd : HasDerivAt (fun x => exp (a * (ν⁻¹ - 1) * x ^ 2 / 2) * u x)
      (exp (a * (ν⁻¹ - 1) * ξ ^ 2 / 2) * (a * (ν⁻¹ - 1) * ξ) * u ξ +
        exp (a * (ν⁻¹ - 1) * ξ ^ 2 / 2) * u' ξ) ξ := by
    have h1 : HasDerivAt (fun x => a * (ν⁻¹ - 1) * x ^ 2 / 2) (a * (ν⁻¹ - 1) * ξ) ξ := by
      have := ((hasDerivAt_pow 2 ξ).const_mul (a * (ν⁻¹ - 1))).div_const 2
      refine this.congr_deriv ?_
      push_cast; ring
    exact (h1.exp).mul (R.du ξ hξ)
  rw [hd.deriv]
  have e : exp (-(a * ν⁻¹ * ξ ^ 2) / 2) * exp (a * (ν⁻¹ - 1) * ξ ^ 2 / 2) = gw a ξ := by
    rw [← Real.exp_add]; unfold gw; congr 1; ring
  calc exp (-(a * ν⁻¹ * ξ ^ 2) / 2) * (exp (a * (ν⁻¹ - 1) * ξ ^ 2 / 2) * (a * (ν⁻¹ - 1) * ξ) *
        u ξ + exp (a * (ν⁻¹ - 1) * ξ ^ 2 / 2) * u' ξ) =
      (exp (-(a * ν⁻¹ * ξ ^ 2) / 2) * exp (a * (ν⁻¹ - 1) * ξ ^ 2 / 2)) *
        (u' ξ + a * (ν⁻¹ - 1) * ξ * u ξ) := by ring
    _ = gw a ξ * (u' ξ + a * (ν⁻¹ - 1) * ξ * u ξ) := by rw [e]

/-- **Lemma `directv4:lem:flux` for every Hyp-E row of the constructed family**: for all large
`β` and every row `ψ` with `HypERow`, its densities `ψ_u = Re ŵ_u`, `ψ_v = Re ŵ_v`
(`ς = -ψ_u + Lψ_v`, `L = ν⁻¹`, `m = e^{-aξ²/2}`) satisfy, for every `ξ ≥ 0`,
`(directv4:eq:F1)` `m(ξ)ψ_v'(ξ) = ∫_0^ξ m(λψ_v - Efς) = -∫_ξ^∞ m(λψ_v - Efς)` and
`(directv4:eq:F2)` `νm(ξ)(ψ_u'(ξ) + a(L - 1)ξψ_u(ξ)) = ∫_0^ξ m((λ - μ)ψ_u - Eς)
= -∫_ξ^∞ m((λ - μ)ψ_u - Eς)` (the left side is `νm_ν(ξ)Ψ'(ξ)`, `Ψ = hψ_u`), and the global
identities `(G1)` `∫_0^∞ mEς = (λ - μ)∫_0^∞ mψ_u`, `(G2)` `∫_0^∞ mEfς = λ∫_0^∞ mψ_v`; for
`ξ > 0` the left side of `(directv4:eq:F2)` is literally `νm_ν(ξ)Ψ'(ξ)`. -/
theorem directv4_flux_family (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lam : ℝ)
      (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
      HypERow K K' ν β hν1 hν2 ha Pr lam ψ →
      ∃ wu wv : ouDomain ha, RowDensities ha ψ wu wv ∧
        (∀ ξ, 0 ≤ ξ →
          gw (mZero K K' β ν).2.2.2.1 ξ * rowReD ha wv ξ =
            ∫ x in (0 : ℝ)..ξ, gw (mZero K K' β ν).2.2.2.1 x * (lam * rowRe ha wv x -
              rowEf K K' ν β x * (-rowRe ha wu x + ν⁻¹ * rowRe ha wv x)) ∧
          gw (mZero K K' β ν).2.2.2.1 ξ * rowReD ha wv ξ =
            -∫ x in Ioi ξ, gw (mZero K K' β ν).2.2.2.1 x * (lam * rowRe ha wv x -
              rowEf K K' ν β x * (-rowRe ha wu x + ν⁻¹ * rowRe ha wv x)) ∧
          ν * gw (mZero K K' β ν).2.2.2.1 ξ * (rowReD ha wu ξ +
              (mZero K K' β ν).2.2.2.1 * (ν⁻¹ - 1) * ξ * rowRe ha wu ξ) =
            ∫ x in (0 : ℝ)..ξ, gw (mZero K K' β ν).2.2.2.1 x *
              ((lam - famMu K K' ν β) * rowRe ha wu x -
                rowE K K' ν β x * (-rowRe ha wu x + ν⁻¹ * rowRe ha wv x)) ∧
          ν * gw (mZero K K' β ν).2.2.2.1 ξ * (rowReD ha wu ξ +
              (mZero K K' β ν).2.2.2.1 * (ν⁻¹ - 1) * ξ * rowRe ha wu ξ) =
            -∫ x in Ioi ξ, gw (mZero K K' β ν).2.2.2.1 x *
              ((lam - famMu K K' ν β) * rowRe ha wu x -
                rowE K K' ν β x * (-rowRe ha wu x + ν⁻¹ * rowRe ha wv x))) ∧
        ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x *
            (rowE K K' ν β x * (-rowRe ha wu x + ν⁻¹ * rowRe ha wv x)) =
          (lam - famMu K K' ν β) * ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * rowRe ha wu x ∧
        ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x *
            (rowEf K K' ν β x * (-rowRe ha wu x + ν⁻¹ * rowRe ha wv x)) =
          lam * ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * rowRe ha wv x ∧
        ∀ ξ, 0 < ξ → ν * exp (-((mZero K K' β ν).2.2.2.1 * ν⁻¹ * ξ ^ 2) / 2) *
            deriv (fun x => exp ((mZero K K' β ν).2.2.2.1 * (ν⁻¹ - 1) * x ^ 2 / 2) *
              rowRe ha wu x) ξ =
          ν * gw (mZero K K' β ν).2.2.2.1 ξ * (rowReD ha wu ξ +
            (mZero K K' β ν).2.2.2.1 * (ν⁻¹ - 1) * ξ * rowRe ha wu ξ) := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨Cq, -, β₀, hS⟩ := hypE_setup hF hν1 hν2
  refine ⟨β₀, fun β hβ ha Pr lam ψ hrow => ?_⟩
  obtain ⟨P, H, -, hrows⟩ := hS β hβ
  obtain ⟨wu, wv, hrep, R, G, hEb, hFb⟩ := hrows ha Pr lam ψ hrow
  have h := R.flux_all G ha hν0 H.hEc H.hFc (KE := Pr.KE) (KF := Pr.KF)
    (fun x _ => hEb x) (fun x _ => hFb x)
  refine ⟨wu, wv, hrep, h.1, h.2.1, h.2.2, fun ξ hξ => ?_⟩
  rw [mul_assoc ν, R.psi_deriv hξ, mul_assoc ν]

end ThermoBlowup
