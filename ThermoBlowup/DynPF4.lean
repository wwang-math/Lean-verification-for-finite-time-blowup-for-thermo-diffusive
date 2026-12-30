/-
Copyright (c) 2026. All rights reserved.

# Track E0 (Part b2): Qualitative Growth `(Q)/(Q')` and `ProfileMainsecBounds` for `canonPF'`

This file completes Part (b) of Track E0 (`TRACK_E0_profile_family.md`), building on
`DynPF1.lean`, `DynPF2.lean`, `DynPF3.lean`, and Track R's audited `Canon2b.lean`:

1. **Inhomogeneous cooperative comparison & polynomial zero-flux derivative engine**:
   * `coop_contra_inhom`, `coop_comparison_inhom`, `outer_poly_bounded`: inhomogeneous extension
     of `CoopComparison` / `OuterClassical.outer_bounded` with polynomial barrier `B(x) = (1 + x)^k`
     and Gaussian barrier `g(x) = exp(3 a x² / 8)`.
   * `zero_flux_repr_poly`, `deriv_poly_bound_of_ode`: zero-flux integral representation and
     polynomial derivative bound for any `C²` solution of `w'' - d x w' = g` of arbitrary
     polynomial growth `|w(x)| ≤ C (1 + x)^k`.
2. **Qualitative hypothesis `(Q')` (`DynStmt2.QualHypQ'`)**:
   * `canon_qualHypQ'_at` (with explicit exponent `kY = kg`) and `canonPF'_qualHypQ'`:
     for every `β ≥ βstar`, `(λ - 𝓛_β) Y = g` with `λ ≥ a / 8` and smooth polynomially bounded `g`
     implies polynomial growth of `ouRep Y` and `deriv (ouRep Y)` on `[0, ∞)`.
3. **Qualitative hypothesis `(Q)` (`DynStmt2.QualHypQ`)**:
   * `QualHypQ_prime` and lossless transfer `QualHypQ_prime.toQualHypQ`.
   * `canonPF'_qualHypQ`: holds unconditionally for ALL five modes `j : ModeIdx`
     (central modes via `DynPF2.canonPF'_centralspace_hot`; unstable modes `.frame1, .frame2, .fast`
     via `canon_qualHypQ'_at` with `g = 0, kg = 0` and `DynPF2.canonPF'_frozenall_five`).
4. **Main-section profile bounds (`IsMainsecBound`, `ProfileMainsecBounds`)**:
   * `y0FnNorm_eq_R10_y0Norm` and `ouRep_chiX2_eq`: exact identification between function-level
     `DynStmt1.y0FnNorm` and operator-level `R10.y0Norm` on `S.chiX2 i`.
   * `IsMainsecBound'`, `ProfileMainsecBounds'`, and lossless transfer `toIsMainsecBound` /
     `toProfileMainsecBounds` to `PF'.toProfileFamily`.
   * `canonPF'_isMainsecBound'` and `canonPF'_profileMainsecBounds'`: combines
     `DynPF3.canon_scale_bridge` + `DynPF3.canon_profile_H1` (scalar bounds),
     Track R's `Canon.centralpinv4_theorem_canon` (central pinned `Y₀` and `|c_i|` bounds),
     and direct `formNormSq` + `CentralSp.norm_ouRep_pow_four_le` + `highv4_coefficients_family`
     estimates for the fast mode `.fast`.
5. **Combined hypothesis bundle**:
   * `canonPF'_satisfies_hyp` and conditional `canonPF_satisfies_hyp_of_framePin_ne_zero`.
-/
import ThermoBlowup.DynPF2
import ThermoBlowup.DynPF3
import ThermoBlowup.Canon2b
import ThermoBlowup.DynStmt5
import ThermoBlowup.DynStmtR6
import ThermoBlowup.FuelClassical
import ThermoBlowup.OuterClassical
import ThermoBlowup.CoopComparison
import ThermoBlowup.FuelCommon
import ThermoBlowup.FuelNatural
import ThermoBlowup.HighCoeffStated
import ThermoBlowup.CentralSp1
import ThermoBlowup.CentralSp6
import ThermoBlowup.CentralSp8

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff ComplexConjugate InnerProductSpace Pointwise

namespace ThermoBlowup.Dyn.PF

/-! ### Section 1: Inhomogeneous Cooperative Comparison & Polynomial Zero-Flux Engine -/

section InhomCoopAndZeroFlux

/-- Inhomogeneous interior-maximum contradiction for a cooperative `2 × 2` system:
if `y'' + b y' - c y + e z = f` at `x₀` with `|e| ≤ d`, `|f| ≤ h`, `𝓜B < 0`,
`C * 𝓜B + h ≤ 0`, `𝓜G ≤ 0`, and `|y| ≤ (C + k) B + ε G` attains equality at `x₀ ∈ (R, T)`
with `k > 0`, then `False`. -/
lemma coop_contra_inhom {R T x₀ C ε k : ℝ} {y z B G Bz Gz b c e d f h : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hIU : Icc R T ⊆ U) (hx₀ : x₀ ∈ Ioo R T) (_hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hk : 0 < k)
    (hy1 : ∀ x ∈ U, DifferentiableAt ℝ y x) (hy2 : DifferentiableAt ℝ (deriv y) x₀)
    (hB1 : ∀ x ∈ U, DifferentiableAt ℝ B x) (hB2 : DifferentiableAt ℝ (deriv B) x₀)
    (hG1 : ∀ x ∈ U, DifferentiableAt ℝ G x) (hG2 : DifferentiableAt ℝ (deriv G) x₀)
    (heq : deriv (deriv y) x₀ + b x₀ * deriv y x₀ - c x₀ * y x₀ + e x₀ * z x₀ = f x₀)
    (he : |e x₀| ≤ d x₀)
    (hf : |f x₀| ≤ h x₀)
    (hMB : deriv (deriv B) x₀ + b x₀ * deriv B x₀ - c x₀ * B x₀ + d x₀ * Bz x₀ < 0)
    (hCBh : C * (deriv (deriv B) x₀ + b x₀ * deriv B x₀ - c x₀ * B x₀ + d x₀ * Bz x₀) + h x₀ ≤ 0)
    (hMG : deriv (deriv G) x₀ + b x₀ * deriv G x₀ - c x₀ * G x₀ + d x₀ * Gz x₀ ≤ 0)
    (hz : |z x₀| ≤ (C + k) * Bz x₀ + ε * Gz x₀)
    (hle : ∀ x ∈ Icc R T, |y x| ≤ (C + k) * B x + ε * G x)
    (heq0 : |y x₀| = (C + k) * B x₀ + ε * G x₀) : False := by
  have hx₀U : x₀ ∈ U := hIU (Ioo_subset_Icc_self hx₀)
  obtain ⟨s, hs, hsy⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * y x₀ = |y x₀| := by
    rcases le_total 0 (y x₀) with h0 | h0
    · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h0]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h0]; ring⟩
  have hsabs : ∀ t : ℝ, s * t ≤ |t| := fun t => by
    rcases hs with rfl | rfl
    · simpa using le_abs_self t
    · simpa using neg_le_abs t
  have hsf : -h x₀ ≤ s * f x₀ := by
    have h1 : -(s * f x₀) ≤ |f x₀| := by
      rcases hs with rfl | rfl
      · simpa using neg_le_abs (f x₀)
      · simpa using le_abs_self (f x₀)
    linarith
  set W : ℝ → ℝ := fun x => (C + k) * B x + ε * G x - s * y x with hW
  have hW0 : ∀ x ∈ Icc R T, 0 ≤ W x := fun x hx => by
    have h1 := hle x hx
    have h2 := hsabs (y x)
    simp only [hW]
    linarith
  have hWx₀ : W x₀ = 0 := by simp only [hW]; linarith
  have hloc : IsLocalMin W x₀ := by
    filter_upwards [Icc_mem_nhds hx₀.1 hx₀.2] with x hx
    rw [hWx₀]; exact hW0 x hx
  have hev : deriv W =ᶠ[𝓝 x₀]
      fun x => (C + k) * deriv B x + ε * deriv G x - s * deriv y x := by
    filter_upwards [hU.mem_nhds hx₀U] with x hx
    exact ((((hB1 x hx).hasDerivAt.const_mul (C + k)).add
      ((hG1 x hx).hasDerivAt.const_mul ε)).sub ((hy1 x hx).hasDerivAt.const_mul s)).deriv
  have hd1 : deriv W x₀ = (C + k) * deriv B x₀ + ε * deriv G x₀ - s * deriv y x₀ :=
    hev.eq_of_nhds
  have hd2 : deriv (deriv W) x₀ = (C + k) * deriv (deriv B) x₀ + ε * deriv (deriv G) x₀ -
      s * deriv (deriv y) x₀ := by
    rw [hev.deriv_eq]
    exact (((hB2.hasDerivAt.const_mul (C + k)).add (hG2.hasDerivAt.const_mul ε)).sub
      (hy2.hasDerivAt.const_mul s)).deriv
  have hcont : ContinuousAt W x₀ :=
    ((((hB1 x₀ hx₀U).const_mul (C + k)).add ((hG1 x₀ hx₀U).const_mul ε)).sub
      ((hy1 x₀ hx₀U).const_mul s)).continuousAt
  have h1 : deriv W x₀ = 0 := hloc.deriv_eq_zero
  have h2 : 0 ≤ deriv (deriv W) x₀ := deriv_deriv_nonneg_of_isLocalMin hloc hcont
  rw [hd1] at h1
  rw [hd2] at h2
  have hez : s * (e x₀ * z x₀) ≤ d x₀ * ((C + k) * Bz x₀ + ε * Gz x₀) := by
    have h3 : |s * (e x₀ * z x₀)| = |e x₀| * |z x₀| := by
      rw [abs_mul, abs_mul]
      rcases hs with rfl | rfl <;> simp
    have h4 : |e x₀| * |z x₀| ≤ d x₀ * ((C + k) * Bz x₀ + ε * Gz x₀) :=
      mul_le_mul he hz (abs_nonneg _) (le_trans (abs_nonneg _) he)
    have := le_abs_self (s * (e x₀ * z x₀))
    linarith
  have hseq : s * deriv (deriv y) x₀ + b x₀ * (s * deriv y x₀) - c x₀ * (s * y x₀) +
      s * (e x₀ * z x₀) = s * f x₀ := by
    linear_combination s * heq
  have hsy0 : s * y x₀ = (C + k) * B x₀ + ε * G x₀ := by rw [hsy, heq0]
  have hsy1 : s * deriv y x₀ = (C + k) * deriv B x₀ + ε * deriv G x₀ := by linarith
  rw [hsy0, hsy1] at hseq
  set MB := deriv (deriv B) x₀ + b x₀ * deriv B x₀ - c x₀ * B x₀ + d x₀ * Bz x₀
  set MG := deriv (deriv G) x₀ + b x₀ * deriv G x₀ - c x₀ * G x₀ + d x₀ * Gz x₀
  have key : -h x₀ ≤ (C + k) * MB + ε * MG := by
    simp only [MB, MG]; linarith
  have hkMB : k * MB < 0 := mul_neg_of_pos_of_neg hk hMB
  have hεMG : ε * MG ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε hMG
  have hlin : (C + k) * MB + ε * MG + h x₀ = (C * MB + h x₀) + k * MB + ε * MG := by ring
  linarith

/-- Inhomogeneous comparison principle for cooperative `2 × 2` systems on `[R, T]`. -/
theorem coop_comparison_inhom {R T C ε : ℝ}
    {y₁ y₂ b₁ b₂ c₁ c₂ e₁ e₂ d₁ d₂ f₁ f₂ h₁ h₂ B₁ B₂ G₁ G₂ : ℝ → ℝ} {U : Set ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hU : IsOpen U) (hIU : Icc R T ⊆ U)
    (hy₁ : ∀ x ∈ U, DifferentiableAt ℝ y₁ x)
    (hy₁' : ∀ x ∈ Ioo R T, DifferentiableAt ℝ (deriv y₁) x)
    (hy₂ : ∀ x ∈ U, DifferentiableAt ℝ y₂ x)
    (hy₂' : ∀ x ∈ Ioo R T, DifferentiableAt ℝ (deriv y₂) x)
    (hB₁ : ∀ x ∈ U, DifferentiableAt ℝ B₁ x)
    (hB₁' : ∀ x ∈ Ioo R T, DifferentiableAt ℝ (deriv B₁) x)
    (hB₂ : ∀ x ∈ U, DifferentiableAt ℝ B₂ x)
    (hB₂' : ∀ x ∈ Ioo R T, DifferentiableAt ℝ (deriv B₂) x)
    (hG₁ : ∀ x ∈ U, DifferentiableAt ℝ G₁ x)
    (hG₁' : ∀ x ∈ Ioo R T, DifferentiableAt ℝ (deriv G₁) x)
    (hG₂ : ∀ x ∈ U, DifferentiableAt ℝ G₂ x)
    (hG₂' : ∀ x ∈ Ioo R T, DifferentiableAt ℝ (deriv G₂) x)
    (heq₁ : ∀ x ∈ Ioo R T,
      deriv (deriv y₁) x + b₁ x * deriv y₁ x - c₁ x * y₁ x + e₁ x * y₂ x = f₁ x)
    (heq₂ : ∀ x ∈ Ioo R T,
      deriv (deriv y₂) x + b₂ x * deriv y₂ x - c₂ x * y₂ x + e₂ x * y₁ x = f₂ x)
    (he₁ : ∀ x ∈ Ioo R T, |e₁ x| ≤ d₁ x) (he₂ : ∀ x ∈ Ioo R T, |e₂ x| ≤ d₂ x)
    (hf₁ : ∀ x ∈ Ioo R T, |f₁ x| ≤ h₁ x) (hf₂ : ∀ x ∈ Ioo R T, |f₂ x| ≤ h₂ x)
    (hBpos₁ : ∀ x ∈ Icc R T, 0 < B₁ x) (hBpos₂ : ∀ x ∈ Icc R T, 0 < B₂ x)
    (hMB₁ : ∀ x ∈ Ioo R T,
      deriv (deriv B₁) x + b₁ x * deriv B₁ x - c₁ x * B₁ x + d₁ x * B₂ x < 0)
    (hMB₂ : ∀ x ∈ Ioo R T,
      deriv (deriv B₂) x + b₂ x * deriv B₂ x - c₂ x * B₂ x + d₂ x * B₁ x < 0)
    (hCBh₁ : ∀ x ∈ Ioo R T,
      C * (deriv (deriv B₁) x + b₁ x * deriv B₁ x - c₁ x * B₁ x + d₁ x * B₂ x) + h₁ x ≤ 0)
    (hCBh₂ : ∀ x ∈ Ioo R T,
      C * (deriv (deriv B₂) x + b₂ x * deriv B₂ x - c₂ x * B₂ x + d₂ x * B₁ x) + h₂ x ≤ 0)
    (hMG₁ : ∀ x ∈ Ioo R T,
      deriv (deriv G₁) x + b₁ x * deriv G₁ x - c₁ x * G₁ x + d₁ x * G₂ x ≤ 0)
    (hMG₂ : ∀ x ∈ Ioo R T,
      deriv (deriv G₂) x + b₂ x * deriv G₂ x - c₂ x * G₂ x + d₂ x * G₁ x ≤ 0)
    (hR₁ : |y₁ R| ≤ C * B₁ R + ε * G₁ R) (hR₂ : |y₂ R| ≤ C * B₂ R + ε * G₂ R)
    (hT₁ : |y₁ T| ≤ C * B₁ T + ε * G₁ T) (hT₂ : |y₂ T| ≤ C * B₂ T + ε * G₂ T) :
    ∀ x ∈ Icc R T, |y₁ x| ≤ C * B₁ x + ε * G₁ x ∧ |y₂ x| ≤ C * B₂ x + ε * G₂ x := by
  intro x hx
  have hRT : R ≤ T := hx.1.trans hx.2
  have hne : (Icc R T).Nonempty := ⟨R, le_rfl, hRT⟩
  have hcont : ∀ {y B G : ℝ → ℝ}, (∀ x ∈ U, DifferentiableAt ℝ y x) →
      (∀ x ∈ U, DifferentiableAt ℝ B x) → (∀ x ∈ U, DifferentiableAt ℝ G x) →
      (∀ x ∈ Icc R T, 0 < B x) →
      ContinuousOn (fun x => (|y x| - C * B x - ε * G x) / B x) (Icc R T) := by
    intro y B G hy hB hG hBp
    have cy : ContinuousOn y (Icc R T) := fun t ht => (hy t (hIU ht)).continuousAt.continuousWithinAt
    have cB : ContinuousOn B (Icc R T) := fun t ht => (hB t (hIU ht)).continuousAt.continuousWithinAt
    have cG : ContinuousOn G (Icc R T) := fun t ht => (hG t (hIU ht)).continuousAt.continuousWithinAt
    exact ((cy.abs.sub (cB.const_smul C)).sub (cG.const_smul ε)).div cB (fun t ht => (hBp t ht).ne')
  obtain ⟨x₁, hx₁, hmax₁⟩ := isCompact_Icc.exists_isMaxOn hne (hcont hy₁ hB₁ hG₁ hBpos₁)
  obtain ⟨x₂, hx₂, hmax₂⟩ := isCompact_Icc.exists_isMaxOn hne (hcont hy₂ hB₂ hG₂ hBpos₂)
  rw [isMaxOn_iff] at hmax₁ hmax₂
  set k₁ := (|y₁ x₁| - C * B₁ x₁ - ε * G₁ x₁) / B₁ x₁ with hk₁
  set k₂ := (|y₂ x₂| - C * B₂ x₂ - ε * G₂ x₂) / B₂ x₂ with hk₂
  have conv : ∀ {y B G : ℝ → ℝ} {t k : ℝ}, 0 < B t →
      (|y t| - C * B t - ε * G t) / B t ≤ k → |y t| ≤ (C + k) * B t + ε * G t := by
    intro y B G t k hBt h
    rw [div_le_iff₀ hBt] at h
    linarith
  have hk : k₁ ≤ 0 ∧ k₂ ≤ 0 := by
    by_contra hcon
    rw [not_and_or] at hcon
    rcases le_total k₂ k₁ with h12 | h21
    · have hk1 : 0 < k₁ := by
        rcases hcon with h | h
        · exact lt_of_not_ge h
        · exact lt_of_lt_of_le (lt_of_not_ge h) h12
      have hR : x₁ ≠ R := by
        intro h; rw [h] at hk₁
        have : k₁ ≤ 0 := by rw [hk₁, div_le_iff₀ (hBpos₁ R ⟨le_rfl, hRT⟩)]; linarith
        linarith
      have hT : x₁ ≠ T := by
        intro h; rw [h] at hk₁
        have : k₁ ≤ 0 := by rw [hk₁, div_le_iff₀ (hBpos₁ T ⟨hRT, le_rfl⟩)]; linarith
        linarith
      have hx₁o : x₁ ∈ Ioo R T := ⟨lt_of_le_of_ne hx₁.1 (Ne.symm hR), lt_of_le_of_ne hx₁.2 hT⟩
      have hB0 := hBpos₁ x₁ hx₁
      refine coop_contra_inhom (y := y₁) (z := y₂) (B := B₁) (G := G₁) (Bz := B₂) (Gz := G₂)
        (b := b₁) (c := c₁) (e := e₁) (d := d₁) (f := f₁) (h := h₁)
        hU hIU hx₁o hC hε hk1 hy₁ (hy₁' x₁ hx₁o) hB₁ (hB₁' x₁ hx₁o) hG₁ (hG₁' x₁ hx₁o)
        (heq₁ x₁ hx₁o) (he₁ x₁ hx₁o) (hf₁ x₁ hx₁o) (hMB₁ x₁ hx₁o) (hCBh₁ x₁ hx₁o) (hMG₁ x₁ hx₁o)
        ?_ ?_ ?_
      · exact conv (hBpos₂ x₁ hx₁) (le_trans (hmax₂ x₁ hx₁) h12)
      · exact fun t ht => conv (hBpos₁ t ht) (hmax₁ t ht)
      · have e : k₁ * B₁ x₁ = |y₁ x₁| - C * B₁ x₁ - ε * G₁ x₁ := by
          rw [hk₁]; exact div_mul_cancel₀ _ hB0.ne'
        linarith
    · have hk2 : 0 < k₂ := by
        rcases hcon with h | h
        · exact lt_of_lt_of_le (lt_of_not_ge h) h21
        · exact lt_of_not_ge h
      have hR : x₂ ≠ R := by
        intro h; rw [h] at hk₂
        have : k₂ ≤ 0 := by rw [hk₂, div_le_iff₀ (hBpos₂ R ⟨le_rfl, hRT⟩)]; linarith
        linarith
      have hT : x₂ ≠ T := by
        intro h; rw [h] at hk₂
        have : k₂ ≤ 0 := by rw [hk₂, div_le_iff₀ (hBpos₂ T ⟨hRT, le_rfl⟩)]; linarith
        linarith
      have hx₂o : x₂ ∈ Ioo R T := ⟨lt_of_le_of_ne hx₂.1 (Ne.symm hR), lt_of_le_of_ne hx₂.2 hT⟩
      have hB0 := hBpos₂ x₂ hx₂
      refine coop_contra_inhom (y := y₂) (z := y₁) (B := B₂) (G := G₂) (Bz := B₁) (Gz := G₁)
        (b := b₂) (c := c₂) (e := e₂) (d := d₂) (f := f₂) (h := h₂)
        hU hIU hx₂o hC hε hk2 hy₂ (hy₂' x₂ hx₂o) hB₂ (hB₂' x₂ hx₂o) hG₂ (hG₂' x₂ hx₂o)
        (heq₂ x₂ hx₂o) (he₂ x₂ hx₂o) (hf₂ x₂ hx₂o) (hMB₂ x₂ hx₂o) (hCBh₂ x₂ hx₂o) (hMG₂ x₂ hx₂o)
        ?_ ?_ ?_
      · exact conv (hBpos₁ x₂ hx₂) (le_trans (hmax₁ x₂ hx₂) h21)
      · exact fun t ht => conv (hBpos₂ t ht) (hmax₂ t ht)
      · have e : k₂ * B₂ x₂ = |y₂ x₂| - C * B₂ x₂ - ε * G₂ x₂ := by
          rw [hk₂]; exact div_mul_cancel₀ _ hB0.ne'
        linarith
  constructor
  · have h := conv (hBpos₁ x hx) (le_trans (hmax₁ x hx) hk.1)
    linarith [hBpos₁ x hx]
  · have h := conv (hBpos₂ x hx) (le_trans (hmax₂ x hx) hk.2)
    linarith [hBpos₂ x hx]

/-- Infinite-interval inhomogeneous comparison on `[R, ∞)` against barrier `A B + ε g` (`ε ↓ 0`). -/
theorem outer_poly_bounded {R A : ℝ} {y₁ y₂ b₁ b₂ c₁ c₂ e₁ e₂ d₁ d₂ f₁ f₂ h₁ h₂ B g : ℝ → ℝ}
    {U : Set ℝ}
    (hA : 0 ≤ A) (hU : IsOpen U) (hRU : Ici R ⊆ U)
    (hy₁ : ∀ x ∈ U, DifferentiableAt ℝ y₁ x) (hy₁' : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv y₁) x)
    (hy₂ : ∀ x ∈ U, DifferentiableAt ℝ y₂ x) (hy₂' : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv y₂) x)
    (hB : ∀ x ∈ U, DifferentiableAt ℝ B x) (hB' : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv B) x)
    (hg : ∀ x ∈ U, DifferentiableAt ℝ g x) (hg' : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv g) x)
    (heq₁ : ∀ x ∈ Ioi R, deriv (deriv y₁) x + b₁ x * deriv y₁ x - c₁ x * y₁ x + e₁ x * y₂ x = f₁ x)
    (heq₂ : ∀ x ∈ Ioi R, deriv (deriv y₂) x + b₂ x * deriv y₂ x - c₂ x * y₂ x + e₂ x * y₁ x = f₂ x)
    (he₁ : ∀ x ∈ Ioi R, |e₁ x| ≤ d₁ x) (he₂ : ∀ x ∈ Ioi R, |e₂ x| ≤ d₂ x)
    (hf₁ : ∀ x ∈ Ioi R, |f₁ x| ≤ h₁ x) (hf₂ : ∀ x ∈ Ioi R, |f₂ x| ≤ h₂ x)
    (hBpos : ∀ x ∈ Ici R, 0 < B x) (hgpos : ∀ x ∈ Ici R, 0 < g x)
    (hMB₁ : ∀ x ∈ Ioi R, deriv (deriv B) x + b₁ x * deriv B x - c₁ x * B x + d₁ x * B x < 0)
    (hMB₂ : ∀ x ∈ Ioi R, deriv (deriv B) x + b₂ x * deriv B x - c₂ x * B x + d₂ x * B x < 0)
    (hABh₁ : ∀ x ∈ Ioi R, A * (deriv (deriv B) x + b₁ x * deriv B x - c₁ x * B x + d₁ x * B x) + h₁ x ≤ 0)
    (hABh₂ : ∀ x ∈ Ioi R, A * (deriv (deriv B) x + b₂ x * deriv B x - c₂ x * B x + d₂ x * B x) + h₂ x ≤ 0)
    (hG₁ : ∀ x ∈ Ioi R, deriv (deriv g) x + b₁ x * deriv g x - c₁ x * g x + d₁ x * g x ≤ 0)
    (hG₂ : ∀ x ∈ Ioi R, deriv (deriv g) x + b₂ x * deriv g x - c₂ x * g x + d₂ x * g x ≤ 0)
    (hR₁ : |y₁ R| ≤ A * B R) (hR₂ : |y₂ R| ≤ A * B R)
    {Rn : ℕ → ℝ} (hRn : Tendsto Rn atTop atTop)
    (hlim : Tendsto (fun n => (|y₁ (Rn n)| + |y₂ (Rn n)|) / g (Rn n)) atTop (𝓝 0)) :
    ∀ x, R ≤ x → |y₁ x| ≤ A * B x ∧ |y₂ x| ≤ A * B x := by
  intro x hx
  have key : ∀ ε : ℝ, 0 < ε → |y₁ x| ≤ A * B x + ε * g x ∧ |y₂ x| ≤ A * B x + ε * g x := by
    intro ε hε
    obtain ⟨n, hn1, hn2⟩ := ((hRn.eventually (eventually_ge_atTop (x + 1))).and
      (hlim.eventually (gt_mem_nhds hε))).exists
    set T := Rn n
    have hxT : x ≤ T := by linarith
    have hRT : R ≤ T := hx.trans hxT
    have hgT := hgpos T hRT
    have hBT := hBpos T hRT
    have hgR := hgpos R (mem_Ici.mpr le_rfl)
    have hsmall : |y₁ T| + |y₂ T| < ε * g T := by rwa [div_lt_iff₀ hgT] at hn2
    have hsub : Icc R T ⊆ U := fun t ht => hRU ht.1
    have hIoo : ∀ t ∈ Ioo R T, t ∈ Ioi R := fun t ht => ht.1
    exact coop_comparison_inhom (R := R) (T := T) (C := A) (ε := ε) (U := U)
      (B₁ := B) (B₂ := B) (G₁ := g) (G₂ := g)
      hA hε.le hU hsub
      hy₁ (fun t ht => hy₁' t (hIoo t ht)) hy₂ (fun t ht => hy₂' t (hIoo t ht))
      hB (fun t ht => hB' t (hIoo t ht)) hB (fun t ht => hB' t (hIoo t ht))
      hg (fun t ht => hg' t (hIoo t ht)) hg (fun t ht => hg' t (hIoo t ht))
      (fun t ht => heq₁ t (hIoo t ht)) (fun t ht => heq₂ t (hIoo t ht))
      (fun t ht => he₁ t (hIoo t ht)) (fun t ht => he₂ t (hIoo t ht))
      (fun t ht => hf₁ t (hIoo t ht)) (fun t ht => hf₂ t (hIoo t ht))
      (fun t ht => hBpos t ht.1) (fun t ht => hBpos t ht.1)
      (fun t ht => hMB₁ t (hIoo t ht)) (fun t ht => hMB₂ t (hIoo t ht))
      (fun t ht => hABh₁ t (hIoo t ht)) (fun t ht => hABh₂ t (hIoo t ht))
      (fun t ht => hG₁ t (hIoo t ht)) (fun t ht => hG₂ t (hIoo t ht))
      (by nlinarith [hgR]) (by nlinarith [hgR])
      (by nlinarith [abs_nonneg (y₁ T), abs_nonneg (y₂ T), hBT])
      (by nlinarith [abs_nonneg (y₁ T), abs_nonneg (y₂ T), hBT]) x ⟨hx, hxT⟩
  constructor
  · refine le_of_forall_pos_lt_add fun δ hδ => ?_
    have hgx := hgpos x hx
    obtain ⟨h1, -⟩ := key (δ / (2 * g x)) (by positivity)
    have : δ / (2 * g x) * g x = δ / 2 := by field_simp
    linarith
  · refine le_of_forall_pos_lt_add fun δ hδ => ?_
    have hgx := hgpos x hx
    obtain ⟨-, h2⟩ := key (δ / (2 * g x)) (by positivity)
    have : δ / (2 * g x) * g x = δ / 2 := by field_simp
    linarith

/-- No function with `|w(x)| ≤ C (1 + x)^k` can have `w'(x) ≥ (2C + 1)(k + 1)(1 + x)^k`
for all `x ≥ X ≥ 0`. -/
private lemma poly_vs_deriv_poly {w w' : ℝ → ℝ} {X C : ℝ} {k : ℕ}
    (hX : 0 ≤ X) (hC : 0 ≤ C)
    (hw1 : ∀ x ≥ X, HasDerivAt w (w' x) x)
    (hd : ∀ x ≥ X, (2 * C + 1) * ((k : ℝ) + 1) * (1 + x) ^ k ≤ w' x)
    (hb : ∀ x ≥ X, |w x| ≤ C * (1 + x) ^ k) : False := by
  set F : ℝ → ℝ := fun t => w t - (2 * C + 1) * (1 + t) ^ (k + 1)
  have hF' : ∀ t ≥ X, HasDerivAt F (w' t - (2 * C + 1) * ((k : ℝ) + 1) * (1 + t) ^ k) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => (1 + s) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (1 + t) ^ k) t := by
      simpa [mul_one] using ((hasDerivAt_id' t).const_add 1).fun_pow (k + 1)
    refine ((hw1 t ht).sub (h1.const_mul (2 * C + 1))).congr_deriv ?_
    push_cast; ring
  have hFmono : MonotoneOn F (Ici X) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici X) ?_ ?_ ?_
    · exact fun t ht => (hF' t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hF' t (le_of_lt (by simpa [interior_Ici] using ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      have htx : X ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      rw [(hF' t htx).deriv]
      linarith [hd t htx]
  set t := max X (|F X| + 1)
  have hXt : X ≤ t := le_max_left _ _
  have hFXt : F X ≤ F t := hFmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hXt) hXt
  have hwt : w t ≤ C * (1 + t) ^ k := (le_abs_self _).trans (hb t hXt)
  have h1t : 1 ≤ 1 + t := by linarith [hX.trans hXt]
  have h1tk : (1 : ℝ) ≤ (1 + t) ^ k := one_le_pow₀ h1t
  have hdiff : ((2 * C + 1) * (1 + t) - C) * (1 + t) ^ k ≤ -F X := by
    have h1 : F t = w t - (2 * C + 1) * (1 + t) * (1 + t) ^ k := by
      simp only [F, pow_succ']; ring
    linarith
  have hge : 1 + t ≤ ((2 * C + 1) * (1 + t) - C) * (1 + t) ^ k := by
    have hlin : 1 + t ≤ (2 * C + 1) * (1 + t) - C := by nlinarith
    have hnn : 0 ≤ (2 * C + 1) * (1 + t) - C := by linarith
    calc 1 + t ≤ (2 * C + 1) * (1 + t) - C := hlin
      _ = ((2 * C + 1) * (1 + t) - C) * 1 := (mul_one _).symm
      _ ≤ ((2 * C + 1) * (1 + t) - C) * (1 + t) ^ k := mul_le_mul_of_nonneg_left h1tk hnn
  have ht_hi : |F X| + 1 ≤ t := le_max_right _ _
  have hneg_le : -F X ≤ |F X| := neg_le_abs (F X)
  linarith

/-- General polynomial zero-flux representation on `[R, ∞)`: for any `k : ℕ`, `d > 0`, `R ≥ 1`,
if `w'' - d x w' = g` with `|w(x)| ≤ C (1 + x)^k` and `|g(x)| ≤ K (1 + x)^q` (`q ≥ 0`), then
`gw d x * w'(x) → 0` and `gw d x * w'(x) = -∫_x^∞ gw d y * g(y) dy` for all `x ≥ R`. -/
theorem zero_flux_repr_poly {d R C K q : ℝ} {k : ℕ} {w w' g : ℝ → ℝ}
    (hd : 0 < d) (hR : 1 ≤ R) (hC : 0 ≤ C) (_hK : 0 ≤ K) (hq : 0 ≤ q)
    (hw1 : ∀ x ≥ R, HasDerivAt w (w' x) x)
    (hw2 : ∀ x ≥ R, HasDerivAt w' (d * x * w' x + g x) x)
    (hgc : ContinuousOn g (Ici R))
    (hwb : ∀ x ≥ R, |w x| ≤ C * (1 + x) ^ k)
    (hgb : ∀ x ≥ R, |g x| ≤ K * (1 + x) ^ q) :
    Tendsto (fun x => gw d x * w' x) atTop (𝓝 0) ∧
    ∀ x ≥ R, IntegrableOn (fun y => gw d y * g y) (Ioi x) ∧
      gw d x * w' x = -∫ y in Ioi x, gw d y * g y := by
  have hF' : ∀ x ≥ R, HasDerivAt (fun t => gw d t * w' t) (gw d x * g x) x := fun x hx =>
    ((hasDerivAt_gw d x).mul (hw2 x hx)).congr_deriv (by ring)
  have hint_R : IntegrableOn (fun y => gw d y * g y) (Ioi R) := by
    have hI : IntegrableOn (fun y : ℝ => (1 + y) ^ q * gw d y) (Ioi R) :=
      (integrableOn_poly_gw' hq hd).mono_set (Ioi_subset_Ioi (by linarith))
    refine Integrable.mono' (hI.const_mul K) ?_ ?_
    · exact ((continuous_gw d).continuousOn.mul (hgc.mono Ioi_subset_Ici_self)).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos d y)]
      calc gw d y * |g y| ≤ gw d y * (K * (1 + y) ^ q) :=
            mul_le_mul_of_nonneg_left (hgb y hy.le) (gw_pos d y).le
        _ = K * ((1 + y) ^ q * gw d y) := by ring
  have hlim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun x hx => hF' x (le_of_lt hx)) hint_R
  set ℓ := limUnder atTop (fun x => gw d x * w' x)
  have hpoly_gw : Tendsto (fun x : ℝ => (1 + x) ^ k * gw d x) atTop (𝓝 0) := by
    have hdom : Tendsto (fun x : ℝ => (1 + x) ^ (k : ℝ) * exp (-(d / 2) * x)) atTop (𝓝 0) := by
      have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) (d / 2) (by positivity)
      have h2 := h1.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
      have h3 := h2.const_mul (exp (d / 2))
      rw [mul_zero] at h3
      refine h3.congr fun x => ?_
      have he : exp (d / 2) * exp (-(d / 2) * (1 + x)) = exp (-(d / 2) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      calc exp (d / 2) * ((1 + x) ^ (k : ℝ) * exp (-(d / 2) * (1 + x)))
          = (1 + x) ^ (k : ℝ) * (exp (d / 2) * exp (-(d / 2) * (1 + x))) := by ring
        _ = (1 + x) ^ (k : ℝ) * exp (-(d / 2) * x) := by rw [he]
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have h1x : 0 ≤ 1 + x := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg h1x k) (gw_pos d x).le),
      ← Real.rpow_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h1x _)
    unfold gw; apply Real.exp_le_exp.mpr
    have : x ≤ x ^ 2 := by nlinarith
    nlinarith
  have hℓ0 : ℓ = 0 := by
    by_contra hne
    set M : ℝ := (2 * C + 1) * ((k : ℝ) + 1)
    have hMpos : 0 < M := by positivity
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · set δ : ℝ := -(ℓ / 2) / M
      have hδ : 0 < δ := div_pos (by linarith) hMpos
      obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by linarith : ℓ < ℓ / 2)))
      obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp (hpoly_gw.eventually (gt_mem_nhds hδ))
      set X := max (max X₁ X₂) R
      refine poly_vs_deriv_poly (w := fun x => -w x) (w' := fun x => -w' x) (X := X) (C := C) (k := k)
        (by linarith [le_max_right (max X₁ X₂) R]) hC
        (fun x hx => (hw1 x (le_trans (le_max_right _ _) hx)).neg) ?_ ?_
      · intro x hx
        have h1 : gw d x * w' x < ℓ / 2 :=
          hX₁ x (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx))
        have h2 : (1 + x) ^ k * gw d x < δ :=
          hX₂ x (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx))
        have hg0 := gw_pos d x
        have h3 : M * (1 + x) ^ k * gw d x < -(ℓ / 2) := by
          have := mul_lt_mul_of_pos_left h2 hMpos
          have he : M * δ = -(ℓ / 2) := by simp only [δ]; field_simp [hMpos.ne']
          linarith
        have h4 : M * (1 + x) ^ k * gw d x < gw d x * (-w' x) := by linarith
        exact le_of_lt ((mul_lt_mul_iff_left₀ hg0).mp (by linarith))
      · intro x hx
        show |-w x| ≤ C * (1 + x) ^ k
        rw [abs_neg]; exact hwb x (le_trans (le_max_right _ _) hx)
    · set δ : ℝ := (ℓ / 2) / M
      have hδ : 0 < δ := by positivity
      obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hlim.eventually (lt_mem_nhds (by linarith : ℓ / 2 < ℓ)))
      obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp (hpoly_gw.eventually (gt_mem_nhds hδ))
      set X := max (max X₁ X₂) R
      refine poly_vs_deriv_poly (w := w) (w' := w') (X := X) (C := C) (k := k)
        (by linarith [le_max_right (max X₁ X₂) R]) hC
        (fun x hx => hw1 x (le_trans (le_max_right _ _) hx)) ?_ ?_
      · intro x hx
        have h1 : ℓ / 2 < gw d x * w' x :=
          hX₁ x (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx))
        have h2 : (1 + x) ^ k * gw d x < δ :=
          hX₂ x (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx))
        have hg0 := gw_pos d x
        have h3 : M * (1 + x) ^ k * gw d x < ℓ / 2 := by
          have := mul_lt_mul_of_pos_left h2 hMpos
          have he : M * δ = ℓ / 2 := by simp only [δ]; field_simp [hMpos.ne']
          linarith
        exact le_of_lt ((mul_lt_mul_iff_left₀ hg0).mp (by linarith))
      · intro x hx
        exact hwb x (le_trans (le_max_right _ _) hx)
  rw [hℓ0] at hlim
  refine ⟨hlim, fun x hx => ?_⟩
  have hint_x : IntegrableOn (fun y => gw d y * g y) (Ioi x) :=
    hint_R.mono_set (Ioi_subset_Ioi hx)
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto
    (hF' x hx).continuousAt.continuousWithinAt
    (fun y hy => hF' y (le_trans hx hy.le)) hint_x hlim
  exact ⟨hint_x, by linarith⟩

/-- Polynomial derivative bound from `w'' - d x w' = g`, combining `zero_flux_repr_poly` with
`CentralSp.gw_poly_tail_le`. -/
lemma deriv_poly_bound_of_ode {d R C K : ℝ} {k : ℕ} {w w' g : ℝ → ℝ}
    (hd : 0 < d) (hR : 1 ≤ R) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hw1 : ∀ x ≥ R, HasDerivAt w (w' x) x)
    (hw2 : ∀ x ≥ R, HasDerivAt w' (d * x * w' x + g x) x)
    (hgc : ContinuousOn g (Ici R))
    (hwb : ∀ x ≥ R, |w x| ≤ C * (1 + x) ^ k)
    (hgb : ∀ x ≥ R, |g x| ≤ K * (1 + x) ^ k) :
    let R₁ := max R (2 * (k : ℝ) / d + 1)
    ∀ x ≥ R₁, |w' x| ≤ (2 * K / (d * R₁)) * (1 + x) ^ k := by
  intro R₁ x hx
  have hR₁_R : R ≤ R₁ := le_max_left _ _
  have hR₁_1 : 1 ≤ R₁ := hR.trans hR₁_R
  have hxR : R ≤ x := hR₁_R.trans hx
  have hx0 : 0 < x := by linarith
  have hdx : 2 * (k : ℝ) ≤ d * x * (1 + x) := by
    have h1 : 2 * (k : ℝ) / d ≤ x := by linarith [le_max_right R (2 * (k : ℝ) / d + 1)]
    have h2 : 2 * (k : ℝ) ≤ d * x := by linarith [(div_le_iff₀ hd).mp h1]
    nlinarith [mul_pos hd hx0]
  have hgb' : ∀ y ≥ R, |g y| ≤ K * (1 + y) ^ (k : ℝ) := fun y hy => by
    rw [Real.rpow_natCast]; exact hgb y hy
  obtain ⟨-, hrepr⟩ := zero_flux_repr_poly hd hR hC hK (Nat.cast_nonneg k) hw1 hw2 hgc hwb hgb'
  obtain ⟨hint_g, hflux⟩ := hrepr x hxR
  obtain ⟨hint_p, htail⟩ := CentralSp.gw_poly_tail_le (d := d) (x := x) (q := (k : ℝ)) hd hx0 hdx
  have hflux_abs : gw d x * |w' x| ≤ K * ∫ y in Ioi x, gw d y * (1 + y) ^ (k : ℝ) := by
    have h1 : gw d x * |w' x| = |gw d x * w' x| := by
      rw [abs_mul, abs_of_pos (gw_pos d x)]
    rw [h1, hflux, abs_neg]
    have h2 : |∫ y in Ioi x, gw d y * g y| ≤ ∫ y in Ioi x, K * (gw d y * (1 + y) ^ (k : ℝ)) := by
      calc |∫ y in Ioi x, gw d y * g y|
          = ‖∫ y in Ioi x, gw d y * g y‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y in Ioi x, ‖gw d y * g y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in Ioi x, K * (gw d y * (1 + y) ^ (k : ℝ)) := by
            refine setIntegral_mono_on hint_g.norm (hint_p.const_mul K) measurableSet_Ioi fun y hy => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos d y)]
            have hyR : R ≤ y := hxR.trans (le_of_lt (mem_Ioi.mp hy))
            calc gw d y * |g y| ≤ gw d y * (K * (1 + y) ^ (k : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hgb' y hyR) (gw_pos d y).le
              _ = K * (gw d y * (1 + y) ^ (k : ℝ)) := by ring
    rwa [integral_const_mul] at h2
  have hstep : gw d x * |w' x| ≤ gw d x * ((2 * K / (d * R₁)) * (1 + x) ^ k) := by
    have hdiv : 2 / (d * x) ≤ 2 / (d * R₁) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hx hd.le)
    have h1x : 0 ≤ (1 + x) ^ (k : ℝ) := Real.rpow_nonneg (by linarith) _
    calc gw d x * |w' x|
        ≤ K * (2 / (d * x) * gw d x * (1 + x) ^ (k : ℝ)) :=
          hflux_abs.trans (mul_le_mul_of_nonneg_left htail hK)
      _ = gw d x * (K * (2 / (d * x)) * (1 + x) ^ (k : ℝ)) := by ring
      _ ≤ gw d x * (K * (2 / (d * R₁)) * (1 + x) ^ (k : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hK) h1x)
            (gw_pos d x).le
      _ = gw d x * ((2 * K / (d * R₁)) * (1 + x) ^ k) := by rw [Real.rpow_natCast]; ring
  exact (mul_le_mul_iff_right₀ (gw_pos d x)).mp hstep

end InhomCoopAndZeroFlux

/-! ### Section 2: Qualitative Hypothesis `(Q')` (`DynStmt2.QualHypQ'`) -/

section QualHypQPrimeSection

/-- `deriv` and `deriv (deriv _)` extracted from `HasDerivAt` chains on `(0, ∞)`. -/
private lemma deriv_deriv_of_hasDerivAt_pos {y z w : ℝ → ℝ}
    (hy : ∀ x, 0 < x → HasDerivAt y (z x) x)
    (hz : ∀ x, 0 < x → HasDerivAt z (w x) x) {x : ℝ} (hx : 0 < x) :
    deriv y x = z x ∧ DifferentiableAt ℝ (deriv y) x ∧ deriv (deriv y) x = w x := by
  have hev : deriv y =ᶠ[𝓝 x] z := by
    filter_upwards [Ioi_mem_nhds hx] with t ht using (hy t ht).deriv
  have hd : HasDerivAt (deriv y) (w x) x := (hz x hx).congr_of_eventuallyEq hev
  exact ⟨(hy x hx).deriv, hd.differentiableAt, hd.deriv⟩

/-- Derivatives of the Gaussian barrier `g(x) = exp(3 a x² / 8)`. -/
private lemma expSq_3a8_derivs (a x : ℝ) :
    deriv (expSq (3 * a / 8)) x = 3 * a / 4 * x * expSq (3 * a / 8) x ∧
    deriv (deriv (expSq (3 * a / 8))) x =
      (3 * a / 4 + 9 * a ^ 2 / 16 * x ^ 2) * expSq (3 * a / 8) x := by
  have h1 : ∀ t, deriv (expSq (3 * a / 8)) t = 3 * a / 4 * t * expSq (3 * a / 8) t := fun t => by
    rw [(hasDerivAt_expSq _ t).deriv]; ring
  refine ⟨h1 x, ?_⟩
  have hf : deriv (expSq (3 * a / 8)) = fun t => 3 * a / 4 * t * expSq (3 * a / 8) t := funext h1
  rw [hf]
  have h : HasDerivAt (fun t => 3 * a / 4 * t * expSq (3 * a / 8) t)
      (3 * a / 4 * 1 * expSq (3 * a / 8) x +
        3 * a / 4 * x * (2 * (3 * a / 8) * x * expSq (3 * a / 8) x)) x :=
    ((hasDerivAt_id x).const_mul (3 * a / 4)).mul (hasDerivAt_expSq (3 * a / 8) x)
  rw [h.deriv]; ring

/-- Derivatives of the polynomial barrier `B(x) = (1 + x)^k` (`k : ℕ`). -/
private lemma oneAddPow_derivs (k : ℕ) (x : ℝ) :
    deriv (fun t : ℝ => (1 + t) ^ k) x = (k : ℝ) * (1 + x) ^ (k - 1) ∧
    DifferentiableAt ℝ (deriv (fun t : ℝ => (1 + t) ^ k)) x ∧
    deriv (deriv (fun t : ℝ => (1 + t) ^ k)) x =
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (1 + x) ^ (k - 2) := by
  have h1 : ∀ t : ℝ, deriv (fun s : ℝ => (1 + s) ^ k) t = (k : ℝ) * (1 + t) ^ (k - 1) := fun t => by
    have hd : HasDerivAt (fun s : ℝ => (1 + s) ^ k) ((k : ℝ) * (1 + t) ^ (k - 1)) t := by
      simpa [mul_one] using ((hasDerivAt_id' t).const_add 1).fun_pow k
    exact hd.deriv
  refine ⟨h1 x, ?_, ?_⟩
  · rw [show deriv (fun t : ℝ => (1 + t) ^ k) = fun t : ℝ => (k : ℝ) * (1 + t) ^ (k - 1) from funext h1]
    exact (((differentiableAt_id.const_add 1).pow (k - 1)).const_mul (k : ℝ))
  · rw [show deriv (fun t : ℝ => (1 + t) ^ k) = fun t : ℝ => (k : ℝ) * (1 + t) ^ (k - 1) from funext h1]
    have hd2 : HasDerivAt (fun t : ℝ => (k : ℝ) * (1 + t) ^ (k - 1))
        ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (1 + x) ^ (k - 1 - 1))) x := by
      simpa [mul_one] using (((hasDerivAt_id' x).const_add 1).fun_pow (k - 1)).const_mul (k : ℝ)
    rw [hd2.deriv, Nat.sub_sub]
    ring

set_option maxHeartbeats 1600000 in
/-- Pointwise classical `(Q')` bound with explicit exponent `kY = kg`:
for any `ProfileCoupledData` at a profile satisfying `50000 ≤ a`, continuous `D.prof.E, D.prof.F`,
`D.prof.μ ≤ 1`, and tail decay `0 ≤ E x ≤ 1`, `0 ≤ F x ≤ 1` for `x ≥ R₀`, every solution of
`(λ - 𝓛) Y = (gu, gv)` with `λ ≥ a / 8` and continuous polynomially bounded `gu, gv` of degree `kg`
satisfies `‖ouRep Y‖ + ‖deriv (ouRep Y)‖ ≤ CY (1 + x)^kg` for all `x ≥ 0`. -/
theorem qualHypQ'_at_explicit {ν β a : ℝ} (D : ProfileCoupledData ν β a)
    (ha50 : 50000 ≤ a) (hEc : Continuous D.prof.E) (hFc : Continuous D.prof.F)
    (hμ1 : D.prof.μ ≤ 1)
    {R₀ : ℝ} (hR₀ : 2 ≤ R₀)
    (hE_tail : ∀ x ≥ R₀, 0 ≤ D.prof.E x ∧ D.prof.E x ≤ 1)
    (hF_tail : ∀ x ≥ R₀, 0 ≤ D.prof.F x ∧ D.prof.F x ≤ 1)
    {lam Cg : ℝ} {kg : ℕ} {gu gv : ℝ → ℝ}
    (hlam : a / 8 ≤ lam)
    (hguc : ContinuousOn gu (Ici 0)) (hgvc : ContinuousOn gv (Ici 0))
    (hgb : ∀ x ≥ 0, |gu x| + |gv x| ≤ Cg * (1 + x) ^ kg)
    (Y : (ouDomain D.ha).prod (ouDomain D.ha))
    (heq : (lam : ℂ) • (Y : H2Space a) - D.linOp Y =
      (R10.toLpOU a (fun x => (gu x : ℂ)), R10.toLpOU a (fun x => (gv x : ℂ)))) :
    ∃ CY : ℝ, ∀ x ≥ 0,
      ‖ouRep D.ha (Y : H2Space a).1 x‖ + ‖ouRep D.ha (Y : H2Space a).2 x‖ +
        ‖deriv (ouRep D.ha (Y : H2Space a).1) x‖ + ‖deriv (ouRep D.ha (Y : H2Space a).2) x‖ ≤
        CY * (1 + x) ^ kg := by
  have ha : 0 < a := D.ha
  have hν1 : 1 / 2 ≤ ν := D.hν1
  have hν2 : ν ≤ 1 := D.hν2
  have hν0 : 0 < ν := by linarith
  have hCg0 : 0 ≤ Cg := by
    have h0 := hgb 0 le_rfl
    simp only [add_zero, one_pow, mul_one] at h0
    linarith [abs_nonneg (gu 0), abs_nonneg (gv 0)]
  set W : H2Space a := (Y : H2Space a)
  set u₁ : ouDomain D.ha := ⟨W.1, (Submodule.mem_prod.mp Y.2).1⟩
  set u₂ : ouDomain D.ha := ⟨W.2, (Submodule.mem_prod.mp Y.2).2⟩
  have hf1 : W.1 ∈ formDomain D.ha := mem_formDomain_of_ouDomain D.ha u₁
  have hf2 : W.2 ∈ formDomain D.ha := mem_formDomain_of_ouDomain D.ha u₂
  have hU1 : ∀ x, 0 < x → HasDerivAt (ouRep D.ha W.1) (ouRepD D.ha W.1 x) x :=
    (ouRep_domain D.ha u₁).2.2.1
  have hU2 : ∀ x, 0 < x → HasDerivAt (ouRep D.ha W.2) (ouRepD D.ha W.2 x) x :=
    (ouRep_domain D.ha u₂).2.2.1
  -- Identify `toLpOU gu, toLpOU gv` a.e. via `CentralSp.memLp_of_poly_bound`
  have hmem_gu : MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure a) :=
    CentralSp.memLp_of_poly_bound ha hCg0 (Complex.continuous_ofReal.comp_continuousOn hguc)
      fun x hx => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        linarith [hgb x hx, abs_nonneg (gv x)]
  have hmem_gv : MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure a) :=
    CentralSp.memLp_of_poly_bound ha hCg0 (Complex.continuous_ofReal.comp_continuousOn hgvc)
      fun x hx => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        linarith [hgb x hx, abs_nonneg (gu x)]
  -- Extract classical second-order complex ODEs on `(0, ∞)`
  have hD1 : ∀ x > 0, HasDerivAt (ouRepD D.ha W.1)
      ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD D.ha W.1 x +
        ((lam : ℂ) * ouRep D.ha W.1 x - (D.prof.Bm.f x : ℂ) * ouRep D.ha W.2 x - (gu x : ℂ)) -
        (D.prof.Vm.f x : ℂ) * ouRep D.ha W.1 x)) x := by
    intro x hx
    have h1 := congrArg Prod.fst heq
    change (lam : ℂ) • W.1 -
        (commonOp D.ha hν1 hν2 D.prof.Vm.f D.prof.Vm.meas D.prof.Vm.K0 D.prof.Vm.bound u₁ +
          D.prof.Bm.op W.2) = R10.toLpOU a (fun t => (gu t : ℂ)) at h1
    have hcom : commonOp D.ha hν1 hν2 D.prof.Vm.f D.prof.Vm.meas D.prof.Vm.K0 D.prof.Vm.bound u₁ =
        (lam : ℂ) • W.1 - D.prof.Bm.op W.2 - R10.toLpOU a (fun t => (gu t : ℂ)) := by
      rw [← h1]; abel
    have hae1 : (commonOp D.ha hν1 hν2 D.prof.Vm.f D.prof.Vm.meas D.prof.Vm.K0 D.prof.Vm.bound u₁ :
        ℝ → ℂ) =ᵐ[ouMeasure a] fun t =>
          (lam : ℂ) * ouRep D.ha W.1 t - (D.prof.Bm.f t : ℂ) * ouRep D.ha W.2 t - (gu t : ℂ) := by
      rw [hcom]
      filter_upwards [Lp.coeFn_sub ((lam : ℂ) • W.1 - D.prof.Bm.op W.2)
          (R10.toLpOU a (fun t => (gu t : ℂ))),
        Lp.coeFn_sub ((lam : ℂ) • W.1) (D.prof.Bm.op W.2),
        Lp.coeFn_smul (lam : ℂ) W.1, D.prof.Bm.op_ae W.2,
        R10.toLpOU_coeFn_of_memLp hmem_gu,
        (ouRep_spec D.ha hf1).2.1, (ouRep_spec D.ha hf2).2.1]
        with t h1' h2' h3' h4' h5' h6' h7'
      rw [h1', Pi.sub_apply, h2', Pi.sub_apply, h3', Pi.smul_apply, h4', h5', smul_eq_mul, h6', h7']
    have hVc : Continuous D.prof.Vm.f := continuous_const.sub hEc
    have hBc : Continuous D.prof.Bm.f := hFc.neg
    have hfc : ContinuousOn (fun t =>
        (lam : ℂ) * ouRep D.ha W.1 t - (D.prof.Bm.f t : ℂ) * ouRep D.ha W.2 t - (gu t : ℂ))
        (Ici 0) :=
      ((continuousOn_const.mul (ouRep_spec D.ha hf1).1).sub
        ((Complex.continuous_ofReal.comp hBc).continuousOn.mul (ouRep_spec D.ha hf2).1)).sub
        (Complex.continuous_ofReal.comp_continuousOn hguc)
    exact commonOp_classical_ae D.ha hν1 hν2 D.prof.Vm.meas D.prof.Vm.K0 D.prof.Vm.bound hVc
      u₁ hfc hae1 hx
  have hD2 : ∀ x > 0, HasDerivAt (ouRepD D.ha W.2)
      (((a * x : ℝ) : ℂ) * ouRepD D.ha W.2 x +
        ((lam : ℂ) * ouRep D.ha W.2 x - ((D.prof.Cm hν0).f x : ℂ) * ouRep D.ha W.1 x -
          ((D.prof.Rm hν0).f x : ℂ) * ouRep D.ha W.2 x - (gv x : ℂ))) x := by
    intro x hx
    have h2 := congrArg Prod.snd heq
    change (lam : ℂ) • W.2 -
        (ouGen D.ha u₂ + ((D.prof.Cm hν0).op W.1 + (D.prof.Rm hν0).op W.2)) =
        R10.toLpOU a (fun t => (gv t : ℂ)) at h2
    have hgen : ouGen D.ha u₂ =
        (lam : ℂ) • W.2 - (D.prof.Cm hν0).op W.1 - (D.prof.Rm hν0).op W.2 -
          R10.toLpOU a (fun t => (gv t : ℂ)) := by
      rw [← h2]; abel
    have hae2 : (ouGen D.ha u₂ : ℝ → ℂ) =ᵐ[ouMeasure a] fun t =>
        (lam : ℂ) * ouRep D.ha W.2 t - ((D.prof.Cm hν0).f t : ℂ) * ouRep D.ha W.1 t -
          ((D.prof.Rm hν0).f t : ℂ) * ouRep D.ha W.2 t - (gv t : ℂ) := by
      rw [hgen]
      filter_upwards [Lp.coeFn_sub ((lam : ℂ) • W.2 - (D.prof.Cm hν0).op W.1 - (D.prof.Rm hν0).op W.2)
          (R10.toLpOU a (fun t => (gv t : ℂ))),
        Lp.coeFn_sub ((lam : ℂ) • W.2 - (D.prof.Cm hν0).op W.1) ((D.prof.Rm hν0).op W.2),
        Lp.coeFn_sub ((lam : ℂ) • W.2) ((D.prof.Cm hν0).op W.1),
        Lp.coeFn_smul (lam : ℂ) W.2, (D.prof.Cm hν0).op_ae W.1, (D.prof.Rm hν0).op_ae W.2,
        R10.toLpOU_coeFn_of_memLp hmem_gv,
        (ouRep_spec D.ha hf1).2.1, (ouRep_spec D.ha hf2).2.1]
        with t h1' h2' h3' h4' h5' h6' h7' h8' h9'
      rw [h1', Pi.sub_apply, h2', Pi.sub_apply, h3', Pi.sub_apply, h4', Pi.smul_apply, h5', h6',
        h7', smul_eq_mul, h8', h9']
    have hCc : Continuous (D.prof.Cm hν0).f := continuous_const.mul hEc
    have hRc : Continuous (D.prof.Rm hν0).f := continuous_const.mul hFc
    have hgc : ContinuousOn (fun t =>
        (lam : ℂ) * ouRep D.ha W.2 t - ((D.prof.Cm hν0).f t : ℂ) * ouRep D.ha W.1 t -
          ((D.prof.Rm hν0).f t : ℂ) * ouRep D.ha W.2 t - (gv t : ℂ)) (Ici 0) :=
      (((continuousOn_const.mul (ouRep_spec D.ha hf2).1).sub
        ((Complex.continuous_ofReal.comp hCc).continuousOn.mul (ouRep_spec D.ha hf1).1)).sub
        ((Complex.continuous_ofReal.comp hRc).continuousOn.mul (ouRep_spec D.ha hf2).1)).sub
        (Complex.continuous_ofReal.comp_continuousOn hgvc)
    exact ouGen_classical D.ha u₂ hgc hae2 hx
  -- Construct `L²` sequence `xs n → ∞` with `(|ouRep W.1 (xs n)| + |ouRep W.2 (xs n)|) / g (xs n) → 0`
  set g : ℝ → ℝ := expSq (3 * a / 8) with hg_def
  have hgpos : ∀ x, 0 < g x := fun x => expSq_pos _ x
  set Fsq : ℝ → ℝ := fun x =>
    (‖ouRep D.ha W.1 (max x 0)‖ ^ 2 + ‖ouRep D.ha W.2 (max x 0)‖ ^ 2) * ouW a (max x 0) with hFsq
  have hFsq_c : Continuous Fsq := by
    have hm : Continuous fun x : ℝ => max x 0 := continuous_id.max continuous_const
    have hmI : ∀ x : ℝ, max x 0 ∈ Ici (0 : ℝ) := fun x => le_max_right x 0
    have c1 := (ouRep_spec D.ha hf1).1.comp_continuous hm hmI
    have c2 := (ouRep_spec D.ha hf2).1.comp_continuous hm hmI
    exact ((c1.norm.pow 2).add (c2.norm.pow 2)).mul ((continuous_ouW a).comp hm)
  have hint_sq : Integrable (fun x => ‖ouRep D.ha W.1 x‖ ^ 2 + ‖ouRep D.ha W.2 x‖ ^ 2)
      (ouMeasure a) := by
    have i1 := (Lp.memLp W.1).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have i2 := (Lp.memLp W.2).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at i1 i2
    refine (i1.add i2).congr ?_
    filter_upwards [(ouRep_spec D.ha hf1).2.1, (ouRep_spec D.ha hf2).2.1] with x h1 h2
    simp only [Pi.add_apply]; rw [h1, h2]
  have hFI : IntegrableOn Fsq (Ioi 0) := by
    refine (integrableOn_ouW_mul ha hint_sq).congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [hFsq, max_eq_left (le_of_lt (mem_Ioi.mp hx))]; ring
  have hεt : Tendsto (fun n : ℕ => ∫ x in (n : ℝ)..(n + 1 : ℝ), Fsq x) atTop (𝓝 0) := by
    have t1 := intervalIntegral_tendsto_integral_Ioi 0 hFI
      (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
    have t0 := intervalIntegral_tendsto_integral_Ioi 0 hFI tendsto_natCast_atTop_atTop
    have hsub := t1.sub t0
    rw [sub_self] at hsub
    refine hsub.congr fun n => ?_
    rw [intervalIntegral.integral_interval_sub_left
      (hFsq_c.intervalIntegrable _ _) (hFsq_c.intervalIntegrable _ _)]
  choose xs hxs hFx using fun n : ℕ => exists_le_interval_integral (α := (n : ℝ)) hFsq_c
  have hxs0 : ∀ n, 0 ≤ xs n := fun n => le_trans (Nat.cast_nonneg n) (hxs n).1
  have hxsT : Tendsto xs atTop atTop :=
    tendsto_atTop_mono (fun n => (hxs n).1) tendsto_natCast_atTop_atTop
  have hratio : ∀ x, 0 ≤ x → (‖ouRep D.ha W.1 x‖ + ‖ouRep D.ha W.2 x‖) / g x ≤ √(2 * Fsq x) := by
    intro x hx
    rw [Real.le_sqrt (div_nonneg (by positivity) (hgpos x).le)
      (by simp only [hFsq]; have := ouW_pos a (max x 0); positivity)]
    simp only [hFsq, max_eq_left hx]
    have hg2 : ouW a x * g x ^ 2 ≥ 1 := by
      rw [show g x ^ 2 = g x * g x from sq (g x), hg_def, ouW_eq_exp]
      unfold expSq
      rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [sq_nonneg x, ha.le])
    have hS : (‖ouRep D.ha W.1 x‖ + ‖ouRep D.ha W.2 x‖) ^ 2 ≤
        2 * (‖ouRep D.ha W.1 x‖ ^ 2 + ‖ouRep D.ha W.2 x‖ ^ 2) := by
      nlinarith [sq_nonneg (‖ouRep D.ha W.1 x‖ - ‖ouRep D.ha W.2 x‖)]
    rw [div_pow, div_le_iff₀ (by have := hgpos x; positivity)]
    have hQ : 0 ≤ ‖ouRep D.ha W.1 x‖ ^ 2 + ‖ouRep D.ha W.2 x‖ ^ 2 := by positivity
    nlinarith
  have hlimN : Tendsto (fun n => (‖ouRep D.ha W.1 (xs n)‖ + ‖ouRep D.ha W.2 (xs n)‖) / g (xs n))
      atTop (𝓝 0) := by
    have hs : Tendsto (fun n : ℕ => √(2 * ∫ x in (n : ℝ)..(n + 1 : ℝ), Fsq x)) atTop (𝓝 0) := by
      have h2 := hεt.const_mul 2; rw [mul_zero] at h2
      have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
      rwa [Real.sqrt_zero] at h3
    refine squeeze_zero (fun n => div_nonneg (by positivity) (hgpos _).le) (fun n => ?_) hs
    exact (hratio (xs n) (hxs0 n)).trans (Real.sqrt_le_sqrt (by linarith [hFx n]))
  -- Choose outer radius `R := max R₀ ((kg : ℝ) + 2)`
  set R : ℝ := max R₀ ((kg : ℝ) + 2)
  have hR_R₀ : R₀ ≤ R := le_max_left _ _
  have hR_kg : (kg : ℝ) + 2 ≤ R := le_max_right _ _
  have hR2 : 2 ≤ R := hR₀.trans hR_R₀
  have hR0 : 0 < R := by linarith
  -- Real projection bound for any `L ∈ {Complex.reCLM, Complex.imCLM}`
  have key : ∀ (L : ℂ →L[ℝ] ℝ),
      (∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z) →
      (∀ (r : ℝ), L (r : ℂ) = r * L 1) →
      (∀ z, |L z| ≤ ‖z‖) →
      ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
        (∀ x ≥ R, |L (ouRep D.ha W.1 x)| ≤ C₁ * (1 + x) ^ kg ∧
          |L (ouRep D.ha W.2 x)| ≤ C₁ * (1 + x) ^ kg) ∧
        ∃ R₁ ≥ R, ∀ x ≥ R₁,
          |L (ouRepD D.ha W.1 x)| ≤ C₂ * (1 + x) ^ kg ∧
          |L (ouRepD D.ha W.2 x)| ≤ C₂ * (1 + x) ^ kg := by
    intro L hL hLr hL1
    have hL1_abs : |L 1| ≤ 1 := by simpa using hL1 1
    set y₁ := fun x => L (ouRep D.ha W.1 x)
    set y₂ := fun x => L (ouRep D.ha W.2 x)
    set z₁ := fun x => L (ouRepD D.ha W.1 x)
    set z₂ := fun x => L (ouRepD D.ha W.2 x)
    have hy₁ : ∀ x, 0 < x → HasDerivAt y₁ (z₁ x) x := fun x hx => L.hasFDerivAt.comp_hasDerivAt x (hU1 x hx)
    have hy₂ : ∀ x, 0 < x → HasDerivAt y₂ (z₂ x) x := fun x hx => L.hasFDerivAt.comp_hasDerivAt x (hU2 x hx)
    have hz₁ : ∀ x, 0 < x → HasDerivAt z₁
        (ν⁻¹ * (a * x * z₁ x + (lam + D.prof.E x - D.prof.μ) * y₁ x +
          D.prof.F x * y₂ x - L 1 * gu x)) x := by
      intro x hx
      refine (L.hasFDerivAt.comp_hasDerivAt x (hD1 x hx)).congr_deriv ?_
      have hVm : D.prof.Vm.f x = D.prof.μ - D.prof.E x := rfl
      have hBm : D.prof.Bm.f x = -D.prof.F x := rfl
      have e : (ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD D.ha W.1 x +
          ((lam : ℂ) * ouRep D.ha W.1 x - (D.prof.Bm.f x : ℂ) * ouRep D.ha W.2 x - (gu x : ℂ)) -
          (D.prof.Vm.f x : ℂ) * ouRep D.ha W.1 x) =
          ((ν⁻¹ : ℝ) : ℂ) * (((a * x : ℝ) : ℂ) * ouRepD D.ha W.1 x +
            ((lam + D.prof.E x - D.prof.μ : ℝ) : ℂ) * ouRep D.ha W.1 x +
            ((D.prof.F x : ℝ) : ℂ) * ouRep D.ha W.2 x + ((-gu x : ℝ) : ℂ)) := by
        rw [hVm, hBm]; push_cast; ring
      rw [e, hL, map_add, map_add, map_add, hL, hL, hL, hLr]
      simp only [y₁, y₂, z₁]; ring
    have hz₂ : ∀ x, 0 < x → HasDerivAt z₂
        (a * x * z₂ x + (lam - ν⁻¹ * D.prof.F x) * y₂ x - ν⁻¹ * D.prof.E x * y₁ x -
          L 1 * gv x) x := by
      intro x hx
      refine (L.hasFDerivAt.comp_hasDerivAt x (hD2 x hx)).congr_deriv ?_
      have hCm : (D.prof.Cm hν0).f x = ν⁻¹ * D.prof.E x := rfl
      have hRm : (D.prof.Rm hν0).f x = ν⁻¹ * D.prof.F x := rfl
      have e : ((a * x : ℝ) : ℂ) * ouRepD D.ha W.2 x +
          ((lam : ℂ) * ouRep D.ha W.2 x - ((D.prof.Cm hν0).f x : ℂ) * ouRep D.ha W.1 x -
            ((D.prof.Rm hν0).f x : ℂ) * ouRep D.ha W.2 x - (gv x : ℂ)) =
          ((a * x : ℝ) : ℂ) * ouRepD D.ha W.2 x +
            ((lam - ν⁻¹ * D.prof.F x : ℝ) : ℂ) * ouRep D.ha W.2 x +
            ((-(ν⁻¹ * D.prof.E x) : ℝ) : ℂ) * ouRep D.ha W.1 x + ((-gv x : ℝ) : ℂ) := by
        rw [hCm, hRm]; push_cast; ring
      rw [e, map_add, map_add, map_add, hL, hL, hL, hLr]
      simp only [y₁, y₂, z₂]; ring
    set B : ℝ → ℝ := fun x => (1 + x) ^ kg
    set A : ℝ := max (|y₁ R| + |y₂ R|) (32 * (Cg + 1) / a)
    have hA0 : 0 ≤ A := le_trans (by positivity) (le_max_right _ _)
    have hsubU : Ici R ⊆ Ioi (R / 2) := fun t ht => by
      rw [mem_Ici] at ht; rw [mem_Ioi]; linarith
    have hposU : ∀ t ∈ Ioi (R / 2), 0 < t := fun t ht => by rw [mem_Ioi] at ht; linarith
    have hposR : ∀ t ∈ Ioi R, 0 < t := fun t ht => by rw [mem_Ioi] at ht; linarith
    have hB_diff_le : ∀ t ∈ Ioi R,
        deriv (deriv B) t - a * t * deriv B t ≤ 0 := by
      intro t ht
      have htR : R < t := mem_Ioi.mp ht
      obtain ⟨hB1, -, hB2⟩ := oneAddPow_derivs kg t
      rw [hB1, hB2]
      cases kg with
      | zero => simp
      | succ m =>
        have h1t : 0 ≤ 1 + t := by linarith
        rcases m with _ | m'
        · simp only [Nat.add_sub_cancel, pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_mul]
          have h1 : 0 ≤ a * t := mul_nonneg ha.le (by linarith)
          push_cast; linarith
        · have hpow : (1 + t) ^ (m' + 1) = (1 + t) * (1 + t) ^ m' := by rw [pow_succ']
          have hnn : 0 ≤ ((m' + 1 + 1 : ℕ) : ℝ) * (1 + t) ^ m' := by positivity
          have hlin : ((m' + 1 : ℕ) : ℝ) - a * t * (1 + t) ≤ 0 := by
            have hkg_t : ((m' + 1 : ℕ) : ℝ) ≤ t := by
              have : ((m' + 1 + 1 : ℕ) : ℝ) + 2 ≤ t := lt_of_le_of_lt hR_kg htR |>.le
              push_cast at this ⊢; linarith
            have ht0 : 0 < t := by linarith only [hR2, htR]
            have h1 : t ≤ a * t := by nlinarith only [ha50, ht0]
            have h2 : a * t ≤ a * t * (1 + t) :=
              le_mul_of_one_le_right (mul_nonneg ha.le ht0.le) (by linarith only [ht0])
            linarith only [h1, h2, hkg_t]
          have hfac : ((m' + 1 + 1 : ℕ) : ℝ) * ((m' + 1 : ℕ) : ℝ) * (1 + t) ^ m' -
              a * t * (((m' + 1 + 1 : ℕ) : ℝ) * (1 + t) ^ (m' + 1)) =
              (((m' + 1 + 1 : ℕ) : ℝ) * (1 + t) ^ m') * (((m' + 1 : ℕ) : ℝ) - a * t * (1 + t)) := by
            rw [hpow]; ring
          change ((m' + 1 + 1 : ℕ) : ℝ) * (((m' + 1 + 1 - 1 : ℕ) : ℝ)) * (1 + t) ^ (m' + 1 + 1 - 2) -
            a * t * (((m' + 1 + 1 : ℕ) : ℝ) * (1 + t) ^ (m' + 1 + 1 - 1)) ≤ 0
          simp only [show m' + 1 + 1 - 1 = m' + 1 by omega, show m' + 1 + 1 - 2 = m' by omega]
          rw [hfac]
          exact mul_nonpos_of_nonneg_of_nonpos hnn hlin
    have hrow1 : ∀ t ∈ Ioi R, a / 16 ≤ (lam + D.prof.E t - D.prof.μ) / ν - |D.prof.F t| / ν := by
      intro t ht
      have htR₀ : R₀ ≤ t := hR_R₀.trans (le_of_lt (mem_Ioi.mp ht))
      have hEt := hE_tail t htR₀
      have hFt := hF_tail t htR₀
      rw [abs_of_nonneg hFt.1, ← sub_div, le_div_iff₀ hν0]
      nlinarith [ha50, hlam, hμ1, hν1, hν2, hEt.1, hFt.2]
    have hrow2 : ∀ t ∈ Ioi R, a / 16 ≤ (lam - ν⁻¹ * D.prof.F t) - |ν⁻¹ * D.prof.E t| := by
      intro t ht
      have htR₀ : R₀ ≤ t := hR_R₀.trans (le_of_lt (mem_Ioi.mp ht))
      have hEt := hE_tail t htR₀
      have hFt := hF_tail t htR₀
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) hEt.1)]
      have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
      nlinarith [ha50, hlam, hνi, hEt.1, hEt.2, hFt.1, hFt.2]
    have hMB1_le : ∀ t ∈ Ioi R,
        deriv (deriv B) t + (-(a * t) / ν) * deriv B t -
          ((lam + D.prof.E t - D.prof.μ) / ν) * B t + (|D.prof.F t| / ν) * B t ≤
          -(a / 16) * B t := by
      intro t ht
      have ht0 : 0 < t := hposR t ht
      have hBpos_t : 0 < B t := pow_pos (by linarith) kg
      have hBd0 : 0 ≤ deriv B t := by
        rw [(oneAddPow_derivs kg t).1]; positivity
      have hνi : 1 ≤ ν⁻¹ := one_le_inv₀ hν0 |>.mpr hν2
      have h1 : (-(a * t) / ν) * deriv B t ≤ -(a * t) * deriv B t := by
        rw [div_eq_mul_inv]
        have : a * t * deriv B t ≤ a * t * ν⁻¹ * deriv B t := by
          have : a * t ≤ a * t * ν⁻¹ := le_mul_of_one_le_right (by positivity) hνi
          exact mul_le_mul_of_nonneg_right this hBd0
        linarith
      have h2 := hB_diff_le t ht
      have h3 := mul_le_mul_of_nonneg_right (hrow1 t ht) hBpos_t.le
      linarith
    have hMB2_le : ∀ t ∈ Ioi R,
        deriv (deriv B) t + (-(a * t)) * deriv B t -
          (lam - ν⁻¹ * D.prof.F t) * B t + |ν⁻¹ * D.prof.E t| * B t ≤
          -(a / 16) * B t := by
      intro t ht
      have ht0 : 0 < t := hposR t ht
      have hBpos_t : 0 < B t := pow_pos (by linarith) kg
      have h2 := hB_diff_le t ht
      have h3 := mul_le_mul_of_nonneg_right (hrow2 t ht) hBpos_t.le
      linarith
    have hgd := expSq_3a8_derivs a
    have hG_diff : ∀ t ∈ Ioi R, deriv (deriv g) t - a * t * deriv g t ≤ 0 := by
      intro t ht
      have htR : R < t := mem_Ioi.mp ht
      rw [(hgd t).1, (hgd t).2]
      have hgt := hgpos t
      have haR2 : 4 ≤ a * t ^ 2 := by nlinarith [ha50, hR2, htR]
      have hfac : (3 * a / 4 + 9 * a ^ 2 / 16 * t ^ 2) * expSq (3 * a / 8) t -
          a * t * (3 * a / 4 * t * expSq (3 * a / 8) t) =
          (3 * a / 16 * (4 - a * t ^ 2)) * g t := by simp only [hg_def]; ring
      rw [hfac]
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hgt.le
    have hG1 : ∀ t ∈ Ioi R, deriv (deriv g) t + (-(a * t) / ν) * deriv g t -
        ((lam + D.prof.E t - D.prof.μ) / ν) * g t + (|D.prof.F t| / ν) * g t ≤ 0 := by
      intro t ht
      have hgt := hgpos t
      have ht0 := hposR t ht
      have hgd0 : 0 ≤ deriv g t := by rw [(hgd t).1]; positivity
      have hνi : 1 ≤ ν⁻¹ := one_le_inv₀ hν0 |>.mpr hν2
      have h1 : (-(a * t) / ν) * deriv g t ≤ -(a * t) * deriv g t := by
        rw [div_eq_mul_inv]
        have : a * t * deriv g t ≤ a * t * ν⁻¹ * deriv g t :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hνi) hgd0
        linarith
      have h2 := hG_diff t ht
      have h3 := mul_le_mul_of_nonneg_right (hrow1 t ht) hgt.le
      nlinarith
    have hG2 : ∀ t ∈ Ioi R, deriv (deriv g) t + (-(a * t)) * deriv g t -
        (lam - ν⁻¹ * D.prof.F t) * g t + |ν⁻¹ * D.prof.E t| * g t ≤ 0 := by
      intro t ht
      have hgt := hgpos t
      have h2 := hG_diff t ht
      have h3 := mul_le_mul_of_nonneg_right (hrow2 t ht) hgt.le
      nlinarith
    have hlimL : Tendsto (fun n => (|y₁ (xs n)| + |y₂ (xs n)|) / g (xs n)) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => div_nonneg (by positivity) (hgpos _).le) (fun n => ?_) hlimN
      exact div_le_div_of_nonneg_right (add_le_add (hL1 _) (hL1 _)) (hgpos _).le
    have hA_ge : 32 * (Cg + 1) / a ≤ A := le_max_right _ _
    have hB_R : 1 ≤ B R := one_le_pow₀ (by linarith)
    have hval_bd : ∀ x, R ≤ x → |y₁ x| ≤ A * B x ∧ |y₂ x| ≤ A * B x :=
      outer_poly_bounded (R := R) (A := A) (y₁ := y₁) (y₂ := y₂)
        (b₁ := fun t => -(a * t) / ν) (b₂ := fun t => -(a * t))
        (c₁ := fun t => (lam + D.prof.E t - D.prof.μ) / ν)
        (c₂ := fun t => lam - ν⁻¹ * D.prof.F t)
        (e₁ := fun t => -(D.prof.F t / ν)) (e₂ := fun t => ν⁻¹ * D.prof.E t)
        (d₁ := fun t => |D.prof.F t| / ν) (d₂ := fun t => |ν⁻¹ * D.prof.E t|)
        (f₁ := fun t => -(L 1 * gu t) / ν) (f₂ := fun t => -(L 1 * gv t))
        (h₁ := fun t => 2 * Cg * B t) (h₂ := fun t => 2 * Cg * B t)
        (B := B) (g := g) (U := Ioi (R / 2))
        hA0 isOpen_Ioi hsubU
        (fun t ht => (hy₁ t (hposU t ht)).differentiableAt)
        (fun t ht => (deriv_deriv_of_hasDerivAt_pos hy₁ hz₁ (hposR t ht)).2.1)
        (fun t ht => (hy₂ t (hposU t ht)).differentiableAt)
        (fun t ht => (deriv_deriv_of_hasDerivAt_pos hy₂ hz₂ (hposR t ht)).2.1)
        (fun t _ => ((differentiableAt_id.const_add 1).pow kg))
        (fun t _ => (oneAddPow_derivs kg t).2.1)
        (fun t _ => (hasDerivAt_expSq _ t).differentiableAt)
        (fun t _ => by
          rw [show deriv g = fun s => 3 * a / 4 * s * expSq (3 * a / 8) s from funext fun s => (hgd s).1]
          exact (differentiableAt_id.const_mul _).mul (hasDerivAt_expSq _ t).differentiableAt)
        (fun t ht => by
          obtain ⟨d1, -, d2⟩ := deriv_deriv_of_hasDerivAt_pos hy₁ hz₁ (hposR t ht)
          rw [d1, d2]; field_simp [hν0.ne']; ring)
        (fun t ht => by
          obtain ⟨d1, -, d2⟩ := deriv_deriv_of_hasDerivAt_pos hy₂ hz₂ (hposR t ht)
          rw [d1, d2]; ring)
        (fun t _ => by rw [abs_neg, abs_div, abs_of_pos hν0])
        (fun t _ => le_rfl)
        (fun t ht => by
          have ht0 : 0 ≤ t := (hposR t ht).le
          rw [abs_div, abs_neg, abs_mul, abs_of_pos hν0]
          have h1 : |L 1| * |gu t| ≤ Cg * B t := by
            have hgu : |gu t| ≤ Cg * B t := by linarith [hgb t ht0, abs_nonneg (gv t)]
            calc |L 1| * |gu t| ≤ 1 * (Cg * B t) := mul_le_mul hL1_abs hgu (abs_nonneg _) zero_le_one
              _ = Cg * B t := one_mul _
          rw [div_le_iff₀ hν0]; nlinarith [hν1, h1, show 0 ≤ Cg * B t by positivity])
        (fun t ht => by
          have ht0 : 0 ≤ t := (hposR t ht).le
          rw [abs_neg, abs_mul]
          have hgv : |gv t| ≤ Cg * B t := by linarith [hgb t ht0, abs_nonneg (gu t)]
          have h1 : |L 1| * |gv t| ≤ Cg * B t := by
            calc |L 1| * |gv t| ≤ 1 * (Cg * B t) := mul_le_mul hL1_abs hgv (abs_nonneg _) zero_le_one
              _ = Cg * B t := one_mul _
          have hnn : 0 ≤ Cg * B t := by positivity
          linarith)
        (fun t ht => pow_pos (by linarith [mem_Ici.mp ht]) kg)
        (fun t _ => hgpos t)
        (fun t ht => lt_of_le_of_lt (hMB1_le t ht) (by
          have hBt : 0 < B t := pow_pos (by linarith [hposR t ht]) kg
          nlinarith))
        (fun t ht => lt_of_le_of_lt (hMB2_le t ht) (by
          have hBt : 0 < B t := pow_pos (by linarith [hposR t ht]) kg
          nlinarith))
        (fun t ht => by
          have hBt : 0 < B t := pow_pos (by linarith [hposR t ht]) kg
          have h1 := mul_le_mul_of_nonneg_left (hMB1_le t ht) hA0
          have h2 : A * (a / 16) ≥ 2 * (Cg + 1) := by
            have := mul_le_mul_of_nonneg_right hA_ge (by positivity : 0 ≤ a / 16)
            have he : 32 * (Cg + 1) / a * (a / 16) = 2 * (Cg + 1) := by field_simp [ha.ne']; ring
            linarith
          nlinarith)
        (fun t ht => by
          have hBt : 0 < B t := pow_pos (by linarith [hposR t ht]) kg
          have h1 := mul_le_mul_of_nonneg_left (hMB2_le t ht) hA0
          have h2 : A * (a / 16) ≥ 2 * (Cg + 1) := by
            have := mul_le_mul_of_nonneg_right hA_ge (by positivity : 0 ≤ a / 16)
            have he : 32 * (Cg + 1) / a * (a / 16) = 2 * (Cg + 1) := by field_simp [ha.ne']; ring
            linarith
          nlinarith)
        hG1 hG2
        (by
          have h1 : |y₁ R| ≤ A := le_trans (by linarith [abs_nonneg (y₂ R)]) (le_max_left _ _)
          exact h1.trans (le_mul_of_one_le_right hA0 hB_R))
        (by
          have h2 : |y₂ R| ≤ A := le_trans (by linarith [abs_nonneg (y₁ R)]) (le_max_left _ _)
          exact h2.trans (le_mul_of_one_le_right hA0 hB_R))
        hxsT hlimL
    -- Now apply `deriv_poly_bound_of_ode` to `y₁` (`d = a / ν`) and `y₂` (`d = a`)
    set g₁ : ℝ → ℝ := fun x =>
      ν⁻¹ * ((lam + D.prof.E x - D.prof.μ) * y₁ x + D.prof.F x * y₂ x - L 1 * gu x)
    set g₂ : ℝ → ℝ := fun x =>
      (lam - ν⁻¹ * D.prof.F x) * y₂ x - ν⁻¹ * D.prof.E x * y₁ x - L 1 * gv x
    set K₁ : ℝ := 2 * ((|lam| + 1 + |D.prof.μ| + 1) * A + Cg)
    set K₂ : ℝ := (|lam| + 4) * A + Cg
    have hK₁0 : 0 ≤ K₁ := by positivity
    have hK₂0 : 0 ≤ K₂ := by positivity
    have hg₁c : ContinuousOn g₁ (Ici R) := by
      have cy₁ : ContinuousOn y₁ (Ici R) :=
        L.continuous.comp_continuousOn ((ouRep_spec D.ha hf1).1.mono fun t ht => (hR0.le.trans ht))
      have cy₂ : ContinuousOn y₂ (Ici R) :=
        L.continuous.comp_continuousOn ((ouRep_spec D.ha hf2).1.mono fun t ht => (hR0.le.trans ht))
      have cgu : ContinuousOn gu (Ici R) := hguc.mono fun t ht => hR0.le.trans ht
      exact continuousOn_const.mul
        (((((continuousOn_const.add hEc.continuousOn).sub continuousOn_const).mul cy₁).add
          (hFc.continuousOn.mul cy₂)).sub (continuousOn_const.mul cgu))
    have hg₂c : ContinuousOn g₂ (Ici R) := by
      have cy₁ : ContinuousOn y₁ (Ici R) :=
        L.continuous.comp_continuousOn ((ouRep_spec D.ha hf1).1.mono fun t ht => (hR0.le.trans ht))
      have cy₂ : ContinuousOn y₂ (Ici R) :=
        L.continuous.comp_continuousOn ((ouRep_spec D.ha hf2).1.mono fun t ht => (hR0.le.trans ht))
      have cgv : ContinuousOn gv (Ici R) := hgvc.mono fun t ht => hR0.le.trans ht
      exact (((continuousOn_const.sub (continuousOn_const.mul hFc.continuousOn)).mul cy₂).sub
        ((continuousOn_const.mul hEc.continuousOn).mul cy₁)).sub (continuousOn_const.mul cgv)
    have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
    have hg₁b : ∀ x ≥ R, |g₁ x| ≤ K₁ * (1 + x) ^ kg := by
      intro x hx
      have hx0 : 0 ≤ x := hR0.le.trans hx
      have hxR₀ : R₀ ≤ x := hR_R₀.trans hx
      have hEt := hE_tail x hxR₀
      have hFt := hF_tail x hxR₀
      have hvb := hval_bd x hx
      have hgu : |gu x| ≤ Cg * (1 + x) ^ kg := by linarith [hgb x hx0, abs_nonneg (gv x)]
      have hcoeff1 : |lam + D.prof.E x - D.prof.μ| ≤ |lam| + 1 + |D.prof.μ| := by
        have h1 := abs_sub (lam + D.prof.E x) D.prof.μ
        have h2 := abs_add_le lam (D.prof.E x)
        rw [abs_of_nonneg hEt.1] at h2; linarith
      have ht1 : |(lam + D.prof.E x - D.prof.μ) * y₁ x| ≤
          (|lam| + 1 + |D.prof.μ|) * (A * (1 + x) ^ kg) := by
        rw [abs_mul]; exact mul_le_mul hcoeff1 hvb.1 (abs_nonneg _) (by positivity)
      have ht2 : |D.prof.F x * y₂ x| ≤ 1 * (A * (1 + x) ^ kg) := by
        rw [abs_mul, abs_of_nonneg hFt.1]
        exact mul_le_mul hFt.2 hvb.2 (abs_nonneg _) zero_le_one
      have ht3 : |L 1 * gu x| ≤ Cg * (1 + x) ^ kg := by
        rw [abs_mul]
        calc |L 1| * |gu x| ≤ 1 * (Cg * (1 + x) ^ kg) :=
              mul_le_mul hL1_abs hgu (abs_nonneg _) zero_le_one
          _ = Cg * (1 + x) ^ kg := one_mul _
      have hsum : |(lam + D.prof.E x - D.prof.μ) * y₁ x + D.prof.F x * y₂ x - L 1 * gu x| ≤
          ((|lam| + 1 + |D.prof.μ| + 1) * A + Cg) * (1 + x) ^ kg := by
        have h1 := abs_sub ((lam + D.prof.E x - D.prof.μ) * y₁ x + D.prof.F x * y₂ x) (L 1 * gu x)
        have h2 := abs_add_le ((lam + D.prof.E x - D.prof.μ) * y₁ x) (D.prof.F x * y₂ x)
        linarith
      simp only [g₁, K₁]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
      calc ν⁻¹ * |(lam + D.prof.E x - D.prof.μ) * y₁ x + D.prof.F x * y₂ x - L 1 * gu x|
          ≤ 2 * (((|lam| + 1 + |D.prof.μ| + 1) * A + Cg) * (1 + x) ^ kg) :=
            mul_le_mul hνi hsum (abs_nonneg _) zero_le_two
        _ = 2 * ((|lam| + 1 + |D.prof.μ| + 1) * A + Cg) * (1 + x) ^ kg := by ring
    have hg₂b : ∀ x ≥ R, |g₂ x| ≤ K₂ * (1 + x) ^ kg := by
      intro x hx
      have hx0 : 0 ≤ x := hR0.le.trans hx
      have hxR₀ : R₀ ≤ x := hR_R₀.trans hx
      have hEt := hE_tail x hxR₀
      have hFt := hF_tail x hxR₀
      have hvb := hval_bd x hx
      have hgv : |gv x| ≤ Cg * (1 + x) ^ kg := by linarith [hgb x hx0, abs_nonneg (gu x)]
      have hc2 : |lam - ν⁻¹ * D.prof.F x| ≤ |lam| + 2 := by
        have h1 := abs_sub lam (ν⁻¹ * D.prof.F x)
        rw [abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_nonneg hFt.1] at h1
        nlinarith [hνi, hFt.1, hFt.2]
      have ht1 : |(lam - ν⁻¹ * D.prof.F x) * y₂ x| ≤ (|lam| + 2) * (A * (1 + x) ^ kg) := by
        rw [abs_mul]; exact mul_le_mul hc2 hvb.2 (abs_nonneg _) (by positivity)
      have ht2 : |ν⁻¹ * D.prof.E x * y₁ x| ≤ 2 * (A * (1 + x) ^ kg) := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_nonneg hEt.1]
        have hE2 : ν⁻¹ * D.prof.E x ≤ 2 := by nlinarith [hνi, hEt.1, hEt.2]
        exact mul_le_mul hE2 hvb.1 (abs_nonneg _) zero_le_two
      have ht3 : |L 1 * gv x| ≤ Cg * (1 + x) ^ kg := by
        rw [abs_mul]
        calc |L 1| * |gv x| ≤ 1 * (Cg * (1 + x) ^ kg) :=
              mul_le_mul hL1_abs hgv (abs_nonneg _) zero_le_one
          _ = Cg * (1 + x) ^ kg := one_mul _
      simp only [g₂, K₂]
      have h1 := abs_sub ((lam - ν⁻¹ * D.prof.F x) * y₂ x - ν⁻¹ * D.prof.E x * y₁ x) (L 1 * gv x)
      have h2 := abs_sub ((lam - ν⁻¹ * D.prof.F x) * y₂ x) (ν⁻¹ * D.prof.E x * y₁ x)
      linarith
    have hd1 := deriv_poly_bound_of_ode (d := a / ν) (R := R) (C := A) (K := K₁) (k := kg)
      (w := y₁) (w' := z₁) (g := g₁) (div_pos ha hν0) (by linarith) hA0 hK₁0
      (fun x hx => hy₁ x (lt_of_lt_of_le hR0 hx))
      (fun x hx => (hz₁ x (lt_of_lt_of_le hR0 hx)).congr_deriv (by simp only [g₁]; ring))
      hg₁c (fun x hx => (hval_bd x hx).1) hg₁b
    have hd2 := deriv_poly_bound_of_ode (d := a) (R := R) (C := A) (K := K₂) (k := kg)
      (w := y₂) (w' := z₂) (g := g₂) ha (by linarith) hA0 hK₂0
      (fun x hx => hy₂ x (lt_of_lt_of_le hR0 hx))
      (fun x hx => (hz₂ x (lt_of_lt_of_le hR0 hx)).congr_deriv (by simp only [g₂]; ring))
      hg₂c (fun x hx => (hval_bd x hx).2) hg₂b
    dsimp only at hd1 hd2
    set R₁ : ℝ := max (max R (2 * (kg : ℝ) / (a / ν) + 1)) (max R (2 * (kg : ℝ) / a + 1))
    set C₂ : ℝ := max (2 * K₁ / (a / ν * max R (2 * (kg : ℝ) / (a / ν) + 1)))
      (2 * K₂ / (a * max R (2 * (kg : ℝ) / a + 1)))
    refine ⟨A, C₂, hA0, le_trans (by positivity) (le_max_right _ _), hval_bd, R₁,
      le_trans (le_max_left _ _) (le_max_left _ _), fun x hx => ⟨?_, ?_⟩⟩
    · exact (hd1 x (le_trans (le_max_left _ _) hx)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith [hR0.le.trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx))]) kg))
    · exact (hd2 x (le_trans (le_max_right _ _) hx)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (by linarith [hR0.le.trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx))]) kg))
  -- Apply `key` to `Complex.reCLM` and `Complex.imCLM`
  obtain ⟨Cr1, Cr2, hCr1, hCr2, hre_val, Rr, hRr, hre_der⟩ :=
    key Complex.reCLM (fun r z => by simp) (fun r => by simp) (fun z => Complex.abs_re_le_norm z)
  obtain ⟨Ci1, Ci2, hCi1, hCi2, him_val, Ri, hRi, him_der⟩ :=
    key Complex.imCLM (fun r z => by simp) (fun r => by simp) (fun z => Complex.abs_im_le_norm z)
  set R_big : ℝ := max Rr Ri
  have hR_big_ge : R ≤ R_big := hRr.trans (le_max_left _ _)
  -- Compactness of `ouRep` and `ouRepD` on `[0, R_big]`
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((ouRep_spec D.ha hf1).1.mono (t := Icc 0 R_big) fun _ hx => hx.1)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((ouRep_spec D.ha hf2).1.mono (t := Icc 0 R_big) fun _ hx => hx.1)
  obtain ⟨Md₁, hMd₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((ouRep_domain D.ha u₁).1.mono (t := Icc 0 R_big) fun _ hx => hx.1)
  obtain ⟨Md₂, hMd₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((ouRep_domain D.ha u₂).1.mono (t := Icc 0 R_big) fun _ hx => hx.1)
  set C_pos : ℝ := max (|M₁| + |M₂| + |Md₁| + |Md₂|)
    (2 * (Cr1 + Ci1) + 2 * (Cr2 + Ci2))
  set CY : ℝ := max C_pos
    (‖ouRep D.ha W.1 0‖ + ‖ouRep D.ha W.2 0‖ +
      ‖deriv (ouRep D.ha W.1) 0‖ + ‖deriv (ouRep D.ha W.2) 0‖)
  refine ⟨CY, fun x hx => ?_⟩
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp only [add_zero, one_pow, mul_one]
    exact le_max_right _ _
  · have hd1 : deriv (ouRep D.ha W.1) x = ouRepD D.ha W.1 x := (hU1 x hxpos).deriv
    have hd2 : deriv (ouRep D.ha W.2) x = ouRepD D.ha W.2 x := (hU2 x hxpos).deriv
    rw [hd1, hd2]
    have h1x : 1 ≤ (1 + x) ^ kg := one_le_pow₀ (by linarith)
    have hCpos_le : C_pos ≤ CY := le_max_left _ _
    rcases le_or_gt x R_big with hle | hgt
    · have hb1 := (hM₁ x ⟨hx, hle⟩).trans (le_abs_self M₁)
      have hb2 := (hM₂ x ⟨hx, hle⟩).trans (le_abs_self M₂)
      have hb3 := (hMd₁ x ⟨hx, hle⟩).trans (le_abs_self Md₁)
      have hb4 := (hMd₂ x ⟨hx, hle⟩).trans (le_abs_self Md₂)
      have hsum : ‖ouRep D.ha W.1 x‖ + ‖ouRep D.ha W.2 x‖ +
          ‖ouRepD D.ha W.1 x‖ + ‖ouRepD D.ha W.2 x‖ ≤ C_pos :=
        le_trans (by linarith) (le_max_left _ _)
      have hCpos0 : 0 ≤ C_pos := le_trans (by positivity) (le_max_left _ _)
      calc ‖ouRep D.ha W.1 x‖ + ‖ouRep D.ha W.2 x‖ +
            ‖ouRepD D.ha W.1 x‖ + ‖ouRepD D.ha W.2 x‖
          ≤ C_pos := hsum
        _ ≤ C_pos * (1 + x) ^ kg := le_mul_of_one_le_right hCpos0 h1x
        _ ≤ CY * (1 + x) ^ kg := mul_le_mul_of_nonneg_right hCpos_le (by positivity)
    · have hxR : R ≤ x := hR_big_ge.trans hgt.le
      have hxRr : Rr ≤ x := (le_max_left _ _).trans hgt.le
      have hxRi : Ri ≤ x := (le_max_right _ _).trans hgt.le
      have hn1 : ‖ouRep D.ha W.1 x‖ ≤ (Cr1 + Ci1) * (1 + x) ^ kg := by
        have := Complex.norm_le_abs_re_add_abs_im (ouRep D.ha W.1 x)
        have hr := (hre_val x hxR).1
        have hi := (him_val x hxR).1
        simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hr hi
        linarith
      have hn2 : ‖ouRep D.ha W.2 x‖ ≤ (Cr1 + Ci1) * (1 + x) ^ kg := by
        have := Complex.norm_le_abs_re_add_abs_im (ouRep D.ha W.2 x)
        have hr := (hre_val x hxR).2
        have hi := (him_val x hxR).2
        simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hr hi
        linarith
      have hnd1 : ‖ouRepD D.ha W.1 x‖ ≤ (Cr2 + Ci2) * (1 + x) ^ kg := by
        have := Complex.norm_le_abs_re_add_abs_im (ouRepD D.ha W.1 x)
        have hr := (hre_der x hxRr).1
        have hi := (him_der x hxRi).1
        simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hr hi
        linarith
      have hnd2 : ‖ouRepD D.ha W.2 x‖ ≤ (Cr2 + Ci2) * (1 + x) ^ kg := by
        have := Complex.norm_le_abs_re_add_abs_im (ouRepD D.ha W.2 x)
        have hr := (hre_der x hxRr).2
        have hi := (him_der x hxRi).2
        simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hr hi
        linarith
      have hsum : ‖ouRep D.ha W.1 x‖ + ‖ouRep D.ha W.2 x‖ +
          ‖ouRepD D.ha W.1 x‖ + ‖ouRepD D.ha W.2 x‖ ≤
          (2 * (Cr1 + Ci1) + 2 * (Cr2 + Ci2)) * (1 + x) ^ kg := by linarith
      exact hsum.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans hCpos_le) (by positivity))

set_option maxHeartbeats 800000 in
/-- Helper: continuity and tail decay of `D.prof.E, D.prof.F` and `D.prof.μ ≤ 1` for
any `ProfileCoupledData` at large `β`. -/
private lemma canon_prof_tail_props :
    ∃ β₀ : ℝ, 2 ≤ β₀ ∧ ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ (D : ProfileCoupledData ν β (refA ν β)),
        50000 ≤ refA ν β ∧ Continuous D.prof.E ∧ Continuous D.prof.F ∧
        D.prof.μ ≤ 1 ∧
        ∃ R₀ : ℝ, 2 ≤ R₀ ∧
          (∀ x ≥ R₀, 0 ≤ D.prof.E x ∧ D.prof.E x ≤ 1) ∧
          (∀ x ≥ R₀, 0 ≤ D.prof.F x ∧ D.prof.F x ≤ 1) := by
  obtain ⟨βs, hβs2, hbridge⟩ := canon_scale_bridge (Kc := 10) (by norm_num)
  obtain ⟨β₃, hH3⟩ := canon_profile_H3
  obtain ⟨Np1, β₁, hH1⟩ := canon_profile_H1 canonCutsData
  obtain ⟨A₁, hA₁⟩ := eventually_pow_le_exp_half (Np1.deg + 1)
    (c := Np1.eval 1 + 1) (by linarith [Np1.eval_pos (a := 1) zero_le_one])
  set β₀ : ℝ := max (max βs (max β₃ β₁)) (max (Real.exp (max A₁ 200)) 2)
  refine ⟨β₀, le_trans (le_max_right _ _) (le_max_right _ _), fun β hβ ν hν D => ?_⟩
  have hβs : βs ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβ₃ : β₃ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hβ)
  have hβ₁ : β₁ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hβ)
  have hβe : Real.exp (max A₁ 200) ≤ β :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hβ)
  obtain ⟨_, _, hAsm, ξm, _, _, _, _, _, _, _, ha50, hP8, _, hlogβ_a, _, _, _, _, _, _, _, _, _⟩ :=
    hbridge β hβs ν hν
  obtain ⟨-, hH3_far⟩ := hH3 β hβ₃ ν hν
  obtain ⟨-, -, -, hμ_hi, -⟩ := hH1 β hβ₁ ν hν
  have ha1 : 1 ≤ refA ν β := by linarith
  have hP0 : 0 < refP ν β := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  have hν_le1 : ν ≤ 1 := hν.2
  -- Continuity of `D.prof.E` and `D.prof.F` from `hAsm.ode`
  have hwc : ContinuousOn (asmW canonK canonK' β ν (mZero canonK canonK' β ν)) (Ici 0) :=
    fun x hx => (hAsm.ode x hx).2.2.1.continuousAt.continuousWithinAt
  have hfc : ContinuousOn (asmF canonK canonK' β ν (mZero canonK canonK' β ν)) (Ici 0) :=
    fun x hx => (hAsm.ode x hx).1.continuousAt.continuousWithinAt
  have hm : Continuous fun x : ℝ => max x 0 := continuous_id.max continuous_const
  have hmI : ∀ x : ℝ, max x 0 ∈ Ici (0 : ℝ) := fun x => le_max_right x 0
  have hEc : Continuous D.prof.E := by
    rw [D.hE_eq]; unfold profE
    exact Real.continuous_exp.comp (hwc.comp_continuous hm hmI)
  have hFc : Continuous D.prof.F := by
    rw [D.hF_eq]
    have h1 : Continuous (profE canonK canonK' β ν (mZero canonK canonK' β ν)) := by
      rwa [← D.hE_eq]
    exact h1.mul (hfc.comp_continuous hm hmI)
  -- `D.prof.μ ≤ 1`
  have hμ1 : D.prof.μ ≤ 1 := by
    rw [D.hμ_eq]
    have haA₁ : A₁ ≤ refA ν β :=
      (le_max_left _ _).trans (((Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hβe)).mpr hβe).trans hlogβ_a)
    have hP_ge_exp : Real.exp (refA ν β / 2) ≤ refP ν β := by
      have h1 : 0 ≤ Real.log (refP ν β) - (refA ν β / 2 + Real.log (refA ν β) / 2) := (log_Pstar ha1).1
      have h2 : 0 ≤ Real.log (refA ν β) := Real.log_nonneg ha1
      exact (Real.le_log_iff_exp_le hP0).mp (by linarith only [h1, h2])
    have hNp_le : Np1.eval (refA ν β) ≤ refP ν β := by
      have hpoly : Np1.eval (refA ν β) ≤ Np1.eval 1 * (refA ν β) ^ Np1.deg := by
        unfold PosPoly.eval
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk => ?_
        rw [one_pow, mul_one]
        have hk_le : k ≤ Np1.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 hk_le) (Np1.nonneg k)
      have hstep : Np1.eval 1 * (refA ν β) ^ Np1.deg ≤ (Np1.eval 1 + 1) * (refA ν β) ^ (Np1.deg + 1) := by
        have h1 : (refA ν β) ^ Np1.deg ≤ (refA ν β) ^ (Np1.deg + 1) := pow_le_pow_right₀ ha1 (Nat.le_succ _)
        have hnn : 0 ≤ (refA ν β) ^ Np1.deg := pow_nonneg (by linarith only [ha1]) Np1.deg
        nlinarith only [Np1.eval_pos (a := 1) zero_le_one, h1, hnn]
      exact hpoly.trans (hstep.trans ((hA₁ (refA ν β) haA₁).trans hP_ge_exp))
    have hPinv : refP ν β ^ (-ν⁻¹) ≤ (refP ν β)⁻¹ := by
      rw [← Real.rpow_neg_one (refP ν β)]
      have h1 : -ν⁻¹ ≤ (-1 : ℝ) := by
        have : 1 ≤ ν⁻¹ := one_le_inv₀ hν0 |>.mpr hν_le1
        linarith only [this]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hP8]) h1
    calc refMu ν β ≤ Np1.eval (refA ν β) * refP ν β ^ (-ν⁻¹) := hμ_hi
      _ ≤ refP ν β * (refP ν β)⁻¹ :=
          mul_le_mul hNp_le hPinv (Real.rpow_nonneg hP0.le _) hP0.le
      _ = 1 := mul_inv_cancel₀ hP0.ne'
  -- Tail radius `R₀ := max 2 (5 * refP ν β + 1)`
  set R₀ : ℝ := max 2 (5 * refP ν β + 1)
  refine ⟨ha50, hEc, hFc, hμ1, R₀, le_max_left _ _, fun x hx => ?_, fun x hx => ?_⟩
  · have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hx0 : 0 ≤ x := by linarith
    have hE_eq : D.prof.E x = profEvalE ν β x := by
      rw [D.hE_eq, profEvalE_eq_profE hx0]
    rw [hE_eq]
    refine ⟨by unfold profEvalE; exact (Real.exp_pos _).le, ?_⟩
    have hhi := (hH3_far x hx2).2.1
    have h1x : 5 * refP ν β ≤ 1 + x := by linarith [(le_max_right 2 _).trans hx]
    have hsq : 24 * refP ν β ^ 2 ≤ (1 + x) ^ 2 := by nlinarith
    have hrpow : (1 + x) ^ (-2 : ℝ) = ((1 + x) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast]
    rw [hrpow, ← div_eq_mul_inv] at hhi
    exact hhi.trans ((div_le_one (by positivity)).mpr hsq)
  · have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hx0 : 0 ≤ x := by linarith
    have hF_eq : D.prof.F x = profEvalE ν β x * profF ν β x := by
      rw [D.hF_eq]; dsimp only
      rw [← profEvalE_eq_profE hx0]; unfold profF; rw [abs_of_nonneg hx0, max_eq_left hx0]
    rw [hF_eq]
    refine ⟨mul_nonneg (by unfold profEvalE; exact (Real.exp_pos _).le) ?_, ?_⟩
    · unfold profF; rw [abs_of_nonneg hx0]; exact (hAsm.fpos x hx0).le
    · have hhi := (hH3_far x hx2).2.2
      have h1 : Real.exp (-(1 / 100 * refP ν β)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2 : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      exact hhi.trans (((mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq (mul_one _)).trans h1)

/-- **Explicit `(Q')` bound (`kY = kg`) for any `ProfileCoupledData` at `β ≥ β₀`**. -/
theorem canon_qualHypQ'_at :
    ∃ β₀ : ℝ, 2 ≤ β₀ ∧ ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ (D : ProfileCoupledData ν β (refA ν β))
        (lam Cg : ℝ) (kg : ℕ) (gu gv : ℝ → ℝ),
        refA ν β / 8 ≤ lam →
        ContinuousOn gu (Ici 0) → ContinuousOn gv (Ici 0) →
        (∀ x ≥ 0, |gu x| + |gv x| ≤ Cg * (1 + x) ^ kg) →
        ∀ Y : (ouDomain D.ha).prod (ouDomain D.ha),
        (lam : ℂ) • (Y : H2Space (refA ν β)) - D.linOp Y =
          (R10.toLpOU (refA ν β) (fun x => (gu x : ℂ)),
           R10.toLpOU (refA ν β) (fun x => (gv x : ℂ))) →
        ∃ CY : ℝ, ∀ x ≥ 0,
          ‖ouRep D.ha (Y : H2Space (refA ν β)).1 x‖ +
            ‖ouRep D.ha (Y : H2Space (refA ν β)).2 x‖ +
            ‖deriv (ouRep D.ha (Y : H2Space (refA ν β)).1) x‖ +
            ‖deriv (ouRep D.ha (Y : H2Space (refA ν β)).2) x‖ ≤
            CY * (1 + x) ^ kg := by
  obtain ⟨β₀, hβ₀, hprops⟩ := canon_prof_tail_props
  refine ⟨β₀, hβ₀, fun β hβ ν hν D lam Cg kg gu gv hlam hguc hgvc hgb Y heq => ?_⟩
  obtain ⟨ha50, hEc, hFc, hμ1, R₀, hR₀, hEt, hFt⟩ := hprops β hβ ν hν D
  exact qualHypQ'_at_explicit D ha50 hEc hFc hμ1 hR₀ hEt hFt hlam hguc hgvc hgb Y heq

/-- **Qualitative hypothesis `(Q')` (`DynStmt2.QualHypQ'`) holds unconditionally for `canonPF'`**
at all sufficiently large `β`. -/
theorem canonPF'_qualHypQ' {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) :
    let PF := canonPF' hL1 hL2 hwPin
    ∃ βstar : ℝ, canonBetaMin ν ≤ βstar ∧
      ∀ β (hβ : canonBetaMin ν ≤ β), βstar ≤ β →
        QualHypQ' (PF.coupled β hβ) := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  obtain ⟨β₀, _, hQ'⟩ := canon_qualHypQ'_at
  refine ⟨max β₀ (canonBetaMin ν), le_max_right _ _, fun β hβ hβs => ?_⟩
  intro lam Y gu gv hlam hgu hgv ⟨Cg, kg, hgb⟩ heq
  obtain ⟨CY, hCY⟩ := hQ' β (le_trans (le_max_left _ _) hβs) ν ⟨hν1, hν2.le⟩
    ((canonPF' hL1 hL2 hwPin).coupled β hβ) lam Cg kg gu gv hlam
    hgu.continuous.continuousOn hgv.continuous.continuousOn hgb Y heq
  exact ⟨CY, kg, hCY⟩

/-- `QualHypQ'` transfers identically to `canonPF_of_framePin_ne_zero` (same `coupled` operator). -/
theorem canonPF_qualHypQ' {ν β₁ : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0) :
    let PF := canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin
    ∃ βstar : ℝ, β₁ ≤ βstar ∧
      ∀ β (hβ : β₁ ≤ β), βstar ≤ β →
        QualHypQ' (PF.coupled β hβ) := by
  obtain ⟨β₀, _, hQ'⟩ := canonPF'_qualHypQ' hL1 hL2 hwPin
  refine ⟨max β₀ β₁, le_max_right _ _, fun β hβ hβs => ?_⟩
  exact hQ' β (hβ₁.trans hβ) (le_trans (le_max_left _ _) hβs)

end QualHypQPrimeSection

/-! ### Section 3: Qualitative Hypothesis `(Q)` (`DynStmt2.QualHypQ`) for All Five Modes -/

section QualHypQSection

/-- Qualitative hypothesis `(Q)` stated directly for `FiveModeData'` (identical formula to
`DynStmt2.QualHypQ`). -/
def QualHypQ_prime {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData' ν β a wPin D) (j : ModeIdx) : Prop :=
  ∃ Cφ : ℝ, ∀ x ≥ 0, |S.phiU j x| + |S.phiV j x| + |deriv (S.phiU j) x| + |deriv (S.phiV j) x| ≤
    Cφ * (1 + x)

lemma FiveModeData'.toFiveModeData_phiU {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData' ν β a wPin D) (hc1 : S.pinCoeff .frame1 ≠ 0) (hc2 : S.pinCoeff .frame2 ≠ 0)
    (j : ModeIdx) :
    (S.toFiveModeData hc1 hc2).phiU j = fun x => S.toDynScale j * S.phiU j x := by
  funext x
  have h1 : (S.phi j : H2Space a).1 ∈ formDomain D.ha :=
    mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi j).2).1⟩
  unfold FiveModeData.phiU FiveModeData'.phiU
  change (ouRep D.ha (((S.toDynScale j : ℝ) : ℂ) • (S.phi j : H2Space a).1) |x|).re = _
  rw [ouRep_smul_of_mem D.ha _ h1 (smul_mem_formDomain D.ha _ h1) (abs_nonneg x),
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma FiveModeData'.toFiveModeData_phiV {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData' ν β a wPin D) (hc1 : S.pinCoeff .frame1 ≠ 0) (hc2 : S.pinCoeff .frame2 ≠ 0)
    (j : ModeIdx) :
    (S.toFiveModeData hc1 hc2).phiV j = fun x => S.toDynScale j * S.phiV j x := by
  funext x
  have h2 : (S.phi j : H2Space a).2 ∈ formDomain D.ha :=
    mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi j).2).2⟩
  unfold FiveModeData.phiV FiveModeData'.phiV
  change (ouRep D.ha (((S.toDynScale j : ℝ) : ℂ) • (S.phi j : H2Space a).2) |x|).re = _
  rw [ouRep_smul_of_mem D.ha _ h2 (smul_mem_formDomain D.ha _ h2) (abs_nonneg x),
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Exact lossless transfer of `(Q)` from `FiveModeData'` to `DynStmt2.FiveModeData`. -/
theorem QualHypQ_prime.toQualHypQ {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    {S : FiveModeData' ν β a wPin D} {j : ModeIdx}
    (hQ : QualHypQ_prime S j) (hc1 : S.pinCoeff .frame1 ≠ 0) (hc2 : S.pinCoeff .frame2 ≠ 0) :
    QualHypQ (S.toFiveModeData hc1 hc2) j := by
  obtain ⟨Cφ, hCφ⟩ := hQ
  refine ⟨|S.toDynScale j| * Cφ, fun x hx => ?_⟩
  rw [S.toFiveModeData_phiU hc1 hc2 j, S.toFiveModeData_phiV hc1 hc2 j,
    deriv_const_mul_field, deriv_const_mul_field,
    abs_mul, abs_mul, abs_mul, abs_mul]
  have h1 := mul_le_mul_of_nonneg_left (hCφ x hx) (abs_nonneg (S.toDynScale j))
  linarith

/-- Helper: bounding `|S.phiU j x| + |S.phiV j x| + |deriv (S.phiU j) x| + |deriv (S.phiV j) x|`
from bounds on `ouRep` and `ouRepD` on `(0, ∞)`. -/
private lemma qualHypQ_prime_of_ouRep_bound {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData' ν β a wPin D) (j : ModeIdx)
    {C : ℝ} (_hC : 0 ≤ C)
    (hb : ∀ x > 0,
      ‖ouRep D.ha (S.phi j : H2Space a).1 x‖ + ‖ouRep D.ha (S.phi j : H2Space a).2 x‖ +
        ‖ouRepD D.ha (S.phi j : H2Space a).1 x‖ + ‖ouRepD D.ha (S.phi j : H2Space a).2 x‖ ≤
        C * (1 + x)) :
    QualHypQ_prime S j := by
  set u₁ : ouDomain D.ha := ⟨(S.phi j : H2Space a).1, (Submodule.mem_prod.mp (S.phi j).2).1⟩
  set u₂ : ouDomain D.ha := ⟨(S.phi j : H2Space a).2, (Submodule.mem_prod.mp (S.phi j).2).2⟩
  set Cφ : ℝ := max C (|S.phiU j 0| + |S.phiV j 0| + |deriv (S.phiU j) 0| + |deriv (S.phiV j) 0|)
  refine ⟨Cφ, fun x hx => ?_⟩
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp only [add_zero, mul_one]; exact le_max_right _ _
  · have hu_ev : S.phiU j =ᶠ[𝓝 x] fun t => (ouRep D.ha (S.phi j : H2Space a).1 t).re := by
      filter_upwards [Ioi_mem_nhds hxpos] with t ht
      simp only [FiveModeData'.phiU, abs_of_pos (mem_Ioi.mp ht)]
    have hv_ev : S.phiV j =ᶠ[𝓝 x] fun t => (ouRep D.ha (S.phi j : H2Space a).2 t).re := by
      filter_upwards [Ioi_mem_nhds hxpos] with t ht
      simp only [FiveModeData'.phiV, abs_of_pos (mem_Ioi.mp ht)]
    have hdu : deriv (S.phiU j) x = (ouRepD D.ha (S.phi j : H2Space a).1 x).re := by
      rw [hu_ev.deriv_eq]
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((ouRep_domain D.ha u₁).2.2.1 x hxpos)).deriv
    have hdv : deriv (S.phiV j) x = (ouRepD D.ha (S.phi j : H2Space a).2 x).re := by
      rw [hv_ev.deriv_eq]
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((ouRep_domain D.ha u₂).2.2.1 x hxpos)).deriv
    have h1 : |S.phiU j x| ≤ ‖ouRep D.ha (S.phi j : H2Space a).1 x‖ := by
      unfold FiveModeData'.phiU; rw [abs_of_pos hxpos]; exact Complex.abs_re_le_norm _
    have h2 : |S.phiV j x| ≤ ‖ouRep D.ha (S.phi j : H2Space a).2 x‖ := by
      unfold FiveModeData'.phiV; rw [abs_of_pos hxpos]; exact Complex.abs_re_le_norm _
    have h3 : |deriv (S.phiU j) x| ≤ ‖ouRepD D.ha (S.phi j : H2Space a).1 x‖ := by
      rw [hdu]; exact Complex.abs_re_le_norm _
    have h4 : |deriv (S.phiV j) x| ≤ ‖ouRepD D.ha (S.phi j : H2Space a).2 x‖ := by
      rw [hdv]; exact Complex.abs_re_le_norm _
    calc |S.phiU j x| + |S.phiV j x| + |deriv (S.phiU j) x| + |deriv (S.phiV j) x|
        ≤ C * (1 + x) := le_trans (by linarith) (hb x hxpos)
      _ ≤ Cφ * (1 + x) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)

set_option maxHeartbeats 800000 in
/-- **Qualitative hypothesis `(Q)` (`QualHypQ_prime`) holds unconditionally for `canonPF'`**
for ALL five modes `j : ModeIdx` (central AND unstable). -/
theorem canonPF'_qualHypQ {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) :
    let PF := canonPF' hL1 hL2 hwPin
    ∃ βstar : ℝ, canonBetaMin ν ≤ βstar ∧
      ∀ β (hβ : canonBetaMin ν ≤ β), βstar ≤ β →
        ∀ j : ModeIdx, QualHypQ_prime (PF.five β hβ) j := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  obtain ⟨K_h, C_h, β_hot, _, _, hCh0, hβhot_ge, hhot⟩ :=
    canonPF'_centralspace_hot hL1 hL2 hwPin (N₀ := pocketN0) (r := 1 / 4) (K_strip := 0)
      (Hexp := 1) (q := 0) le_rfl (by norm_num) le_rfl le_rfl one_pos le_rfl
  obtain ⟨_, _, _, _, β_five, _, _, _, _, hβfive_ge, _, _, ht1, _, hfive⟩ :=
    canonPF'_frozenall_five hL1 hL2 hwPin
  obtain ⟨β_lam1, hβ_lam1⟩ := eventually_atTop.mp (ht1.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  obtain ⟨β_q', _, hQ'⟩ := canon_qualHypQ'_at
  set βstar : ℝ := max (max β_hot β_five) (max β_lam1 β_q')
  refine ⟨βstar, le_trans hβhot_ge (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun β hβ hβs j => ?_⟩
  set D := (canonPF' hL1 hL2 hwPin).coupled β hβ
  set S := (canonPF' hL1 hL2 hwPin).five β hβ
  have hβ_hot : β_hot ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβs
  have hβ_five : β_five ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβs
  have hβ_l1 : β_lam1 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβs
  have hβ_q : β_q' ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβs
  have hcen_case : ∀ i ∈ centralModes, QualHypQ_prime S i := fun i hj_mem => by
    obtain ⟨Ps, hPs0, _, _, hxh1, _, hcen⟩ := hhot β hβ hβ_hot
    obtain ⟨hpt, _, _, _⟩ := hcen i hj_mem
    set xh := xof Ps innerC0 (K_h * Real.log Ps)
    set u₁ : ouDomain D.ha := ⟨(S.phi i : H2Space (refA ν β)).1, (Submodule.mem_prod.mp (S.phi i).2).1⟩
    set u₂ : ouDomain D.ha := ⟨(S.phi i : H2Space (refA ν β)).2, (Submodule.mem_prod.mp (S.phi i).2).2⟩
    have hf1 := mem_formDomain_of_ouDomain D.ha u₁
    have hf2 := mem_formDomain_of_ouDomain D.ha u₂
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((ouRep_spec D.ha hf1).1.mono (t := Icc 0 xh) fun _ hx => hx.1)
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((ouRep_spec D.ha hf2).1.mono (t := Icc 0 xh) fun _ hx => hx.1)
    obtain ⟨Md₁, hMd₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((ouRep_domain D.ha u₁).1.mono (t := Icc 0 xh) fun _ hx => hx.1)
    obtain ⟨Md₂, hMd₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((ouRep_domain D.ha u₂).1.mono (t := Icc 0 xh) fun _ hx => hx.1)
    set C_hot : ℝ := C_h * (refA ν β + 1) ^ 22 * (1 + 2 * Ps ^ (-1 : ℝ) + |S.eig i| + Ps ^ (-1 : ℝ))
    set C_tot : ℝ := max (|M₁| + |M₂| + |Md₁| + |Md₂|) C_hot
    refine qualHypQ_prime_of_ouRep_bound S i (C := C_tot)
      (le_trans (by positivity) (le_max_left _ _)) fun x hx => ?_
    rcases le_or_gt x xh with hle | hgt
    · have hb1 := (hM₁ x ⟨hx.le, hle⟩).trans (le_abs_self M₁)
      have hb2 := (hM₂ x ⟨hx.le, hle⟩).trans (le_abs_self M₂)
      have hb3 := (hMd₁ x ⟨hx.le, hle⟩).trans (le_abs_self Md₁)
      have hb4 := (hMd₂ x ⟨hx.le, hle⟩).trans (le_abs_self Md₂)
      have hC0 : 0 ≤ C_tot := le_trans (by positivity) (le_max_left _ _)
      have h1x : 1 ≤ 1 + x := by linarith
      calc ‖ouRep D.ha (S.phi i : H2Space (refA ν β)).1 x‖ +
            ‖ouRep D.ha (S.phi i : H2Space (refA ν β)).2 x‖ +
            ‖ouRepD D.ha (S.phi i : H2Space (refA ν β)).1 x‖ +
            ‖ouRepD D.ha (S.phi i : H2Space (refA ν β)).2 x‖
          ≤ |M₁| + |M₂| + |Md₁| + |Md₂| := by linarith
        _ ≤ C_tot := le_max_left _ _
        _ ≤ C_tot * (1 + x) := le_mul_of_one_le_right hC0 h1x
    · obtain ⟨hv, hu, hdu, _, hdv⟩ := hpt x hgt.le
      have h1x : 1 ≤ 1 + x := by linarith
      have hp14 : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1x (by norm_num : (1 / 4 : ℝ) ≤ 1)
      have hp12 : (1 + x) ^ (1 / 2 : ℝ) ≤ 1 + x := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1x (by norm_num : (1 / 2 : ℝ) ≤ 1)
      have hpm12 : (1 + x) ^ (-(1 / 2 : ℝ)) ≤ 1 + x := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1x (by norm_num : -(1 / 2 : ℝ) ≤ 1)
      have hK_nn : 0 ≤ C_h * (refA ν β + 1) ^ 22 := by
        have := D.ha; positivity
      have hPs_nn : 0 ≤ Ps ^ (-1 : ℝ) := Real.rpow_nonneg hPs0.le _
      have hv' : ‖ouRep D.ha (S.phi i : H2Space (refA ν β)).2 x‖ ≤
          C_h * (refA ν β + 1) ^ 22 * (1 + x) :=
        hv.trans (mul_le_mul_of_nonneg_left hp14 hK_nn)
      have hu' : ‖ouRep D.ha (S.phi i : H2Space (refA ν β)).1 x‖ ≤
          C_h * (refA ν β + 1) ^ 22 * Ps ^ (-1 : ℝ) * (1 + x) :=
        hu.trans (mul_le_mul_of_nonneg_left hp12 (mul_nonneg hK_nn hPs_nn))
      have hdu' : ‖ouRepD D.ha (S.phi i : H2Space (refA ν β)).1 x‖ ≤
          C_h * (refA ν β + 1) ^ 22 * Ps ^ (-1 : ℝ) * (1 + x) :=
        hdu.trans (mul_le_mul_of_nonneg_left hpm12 (mul_nonneg hK_nn hPs_nn))
      have hdv' : ‖ouRepD D.ha (S.phi i : H2Space (refA ν β)).2 x‖ ≤
          C_h * (refA ν β + 1) ^ 22 * (|S.eig i| + Ps ^ (-1 : ℝ)) * (1 + x) :=
        hdv.trans (mul_le_mul_of_nonneg_left hpm12 (mul_nonneg hK_nn (by positivity)))
      have hsum : ‖ouRep D.ha (S.phi i : H2Space (refA ν β)).1 x‖ +
          ‖ouRep D.ha (S.phi i : H2Space (refA ν β)).2 x‖ +
          ‖ouRepD D.ha (S.phi i : H2Space (refA ν β)).1 x‖ +
          ‖ouRepD D.ha (S.phi i : H2Space (refA ν β)).2 x‖ ≤ C_hot * (1 + x) := by
        simp only [C_hot]; linarith
      exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  have huns_case : ∀ i ∈ unstableModes, QualHypQ_prime S i := fun i hi_mem => by
    have hlam1_ge : refA ν β / 8 ≤ S.eig .frame1 := by
      have h1 : 1 / 2 < Canon.lam1 canonK canonK' ν β / refA ν β := hβ_lam1 β hβ_l1
      have ha0 : 0 < refA ν β := D.ha
      have h2 : refA ν β / 2 < Canon.lam1 canonK canonK' ν β := by
        rw [lt_div_iff₀ ha0] at h1; linarith
      change refA ν β / 8 ≤ Canon.lam1 canonK canonK' ν β
      linarith
    have hst := (hfive β hβ hβ_five).2
    have hlam_ge : refA ν β / 8 ≤ S.eig i := by
      simp only [unstableModes, Finset.mem_insert, Finset.mem_singleton] at hi_mem
      rcases hi_mem with rfl | rfl | rfl
      · exact hlam1_ge
      · exact hlam1_ge.trans hst.2.2.2.1.le
      · exact hlam1_ge.trans (hst.2.2.2.1.trans hst.2.2.2.2.1).le
    have hzero_lp : R10.toLpOU (refA ν β) (fun _ => ((0 : ℝ) : ℂ)) = 0 := by
      have hm : MemLp (0 : ℝ → ℂ) 2 (ouMeasure (refA ν β)) := MemLp.zero
      have h1 := R10.toLpOU_eq_of_memLp (a := refA ν β) hm
      change R10.toLpOU (refA ν β) (0 : ℝ → ℂ) = 0
      exact h1.trans (MemLp.toLp_zero hm)
    have heig_sub : (S.eig i : ℂ) • (S.phi i : H2Space (refA ν β)) - D.linOp (S.phi i) =
        (R10.toLpOU (refA ν β) (fun _ => ((0 : ℝ) : ℂ)),
         R10.toLpOU (refA ν β) (fun _ => ((0 : ℝ) : ℂ))) := by
      rw [S.hphi_eig, sub_self, hzero_lp]; rfl
    obtain ⟨CY, hCY⟩ := hQ' β hβ_q ν ⟨hν1, hν2.le⟩ D (S.eig i) 0 0 (fun _ => 0) (fun _ => 0)
      hlam_ge continuousOn_const continuousOn_const (fun _ _ => by simp) (S.phi i) heig_sub
    have hCY0 : 0 ≤ CY := by
      have h0 := hCY 0 le_rfl
      simp only [add_zero, pow_zero, mul_one] at h0
      linarith [norm_nonneg (ouRep D.ha (S.phi i : H2Space (refA ν β)).1 0),
        norm_nonneg (ouRep D.ha (S.phi i : H2Space (refA ν β)).2 0),
        norm_nonneg (deriv (ouRep D.ha (S.phi i : H2Space (refA ν β)).1) 0),
        norm_nonneg (deriv (ouRep D.ha (S.phi i : H2Space (refA ν β)).2) 0)]
    set u₁ : ouDomain D.ha := ⟨(S.phi i : H2Space (refA ν β)).1, (Submodule.mem_prod.mp (S.phi i).2).1⟩
    set u₂ : ouDomain D.ha := ⟨(S.phi i : H2Space (refA ν β)).2, (Submodule.mem_prod.mp (S.phi i).2).2⟩
    refine qualHypQ_prime_of_ouRep_bound S i hCY0 fun x hx => ?_
    have h1 := hCY x hx.le
    simp only [pow_zero, mul_one] at h1
    rw [((ouRep_domain D.ha u₁).2.2.1 x hx).deriv, ((ouRep_domain D.ha u₂).2.2.1 x hx).deriv] at h1
    exact h1.trans (le_mul_of_one_le_right hCY0 (by linarith))
  cases j with
  | weak => exact hcen_case .weak (by simp [centralModes])
  | amp => exact hcen_case .amp (by simp [centralModes])
  | frame1 => exact huns_case .frame1 (by simp [unstableModes])
  | frame2 => exact huns_case .frame2 (by simp [unstableModes])
  | fast => exact huns_case .fast (by simp [unstableModes])

/-- Conditional transfer of `(Q)` to `canonPF_of_framePin_ne_zero` for all five modes. -/
theorem canonPF_qualHypQ {ν β₁ : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0) :
    let PF := canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin
    ∃ βstar : ℝ, β₁ ≤ βstar ∧
      ∀ β (hβ : β₁ ≤ β), βstar ≤ β →
        ∀ j : ModeIdx, QualHypQ (PF.five β hβ) j := by
  obtain ⟨β₀, _, hQ⟩ := canonPF'_qualHypQ hL1 hL2 hwPin
  refine ⟨max β₀ β₁, le_max_right _ _, fun β hβ hβs j => ?_⟩
  exact (hQ β (hβ₁.trans hβ) (le_trans (le_max_left _ _) hβs) j).toQualHypQ
    (hpin β hβ).1 (hpin β hβ).2

end QualHypQSection

/-! ### Section 4: `IsMainsecBound` and `ProfileMainsecBounds` for `canonPF'` -/

section MainsecBoundsSection

/-- Non-existential witness predicate for `ProfileMainsecBounds'` on a `ProfileFamily'`,
mirroring `DynStmtR6.IsMainsecBound` identically. -/
def IsMainsecBound' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily' ν wPin βmin)
    (C : CutsData) (Ncent : PosPoly) (βcent : ℝ) : Prop :=
  βmin ≤ βcent ∧
    ∀ β (hβ : βmin ≤ β), βcent ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let S := PF.five β hβ
      1 ≤ a ∧ a ≤ 3 * Real.log β ∧
      0 ≤ μ ∧ μ ≤ Ncent.eval a * β ^ (-ν⁻¹) ∧
      β ≤ P ∧ 2 ≤ P ∧
      (∀ i ∈ centralModes,
        P * y0FnNorm a P C.M (profEvalE ν β) (S.chiU i) (S.chiV i) ≤ Ncent.eval a ∧
        P * |S.pinCoeff i| ≤ Ncent.eval a) ∧
      8 * y0FnNorm a P C.M (profEvalE ν β) (S.chiU .fast) (S.chiV .fast) ≤ Ncent.eval a * P

/-- `ProfileMainsecBounds` stated for `ProfileFamily'`. -/
def ProfileMainsecBounds' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily' ν wPin βmin)
    (C : CutsData) : Prop :=
  ∃ (Ncent : PosPoly) (βcent : ℝ), IsMainsecBound' PF C Ncent βcent

/-- Scaling property of `y0FnNorm`: `y0FnNorm a P M E (c • u) (c • v) = |c| * y0FnNorm a P M E u v`. -/
lemma y0FnNorm_const_mul {a : ℝ} (P M : ℝ) (E u v : ℝ → ℝ) (c : ℝ) :
    y0FnNorm a P M E (fun x => c * u x) (fun x => c * v x) =
      |c| * y0FnNorm a P M E u v := by
  unfold y0FnNorm stripSupFn xNorm
  have h1 : sSup ((fun x => max |c * u x| |c * v x|) '' stripSet P M) =
      |c| * sSup ((fun x => max |u x| |v x|) '' stripSet P M) := by
    have heq : ((fun x => max |c * u x| |c * v x|) '' stripSet P M) =
        (|c| • ((fun x => max |u x| |v x|) '' stripSet P M)) := by
      ext y; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨max |u x| |v x|, ⟨x, hx, rfl⟩, by rw [abs_mul, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg c)]⟩
      · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by rw [abs_mul, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg c)]⟩
    rw [heq, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]
  have h2 : √(∫ x in Ioi (0 : ℝ), (√(E x) * (c * u x)) ^ 2 * gw a x) =
      |c| * √(∫ x in Ioi (0 : ℝ), (√(E x) * u x) ^ 2 * gw a x) := by
    have he : (fun x => (√(E x) * (c * u x)) ^ 2 * gw a x) =
        fun x => c ^ 2 * ((√(E x) * u x) ^ 2 * gw a x) := by funext x; ring
    rw [he, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  rw [h1, h2]; ring

/-- For `i ∈ {.weak, .amp, .fast}`, the conversion scale `|S.toDynScale i|` is bounded by `2`. -/
private lemma abs_toDynScale_le_two {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData' ν β a wPin D) {i : ModeIdx} (hi : i = .weak ∨ i = .amp ∨ i = .fast) :
    |S.toDynScale i| ≤ 2 := by
  rcases hi with rfl | rfl | rfl
  · have hpos := S.norm_phi_pos .weak
    have hunit : Canon.hilbNormSq (S.phi .weak : H2Space a) = 1 :=
      S.hnorm_unit .weak (by decide)
    have hge : 1 / 2 ≤ ‖(S.phi .weak : H2Space a)‖ := by
      have hsq : 1 ≤ 2 * ‖(S.phi .weak : H2Space a)‖ ^ 2 := by
        unfold Canon.hilbNormSq at hunit
        have h1 : ‖(S.phi .weak : H2Space a).1‖ ≤ ‖(S.phi .weak : H2Space a)‖ := norm_fst_le _
        have h2 : ‖(S.phi .weak : H2Space a).2‖ ≤ ‖(S.phi .weak : H2Space a)‖ := norm_snd_le _
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2]
      nlinarith [norm_nonneg (S.phi .weak : H2Space a)]
    change |‖(S.phi .weak : H2Space a)‖⁻¹| ≤ 2
    rw [abs_of_pos (inv_pos.mpr hpos), inv_le_comm₀ hpos two_pos]
    linarith
  · simp [FiveModeData'.toDynScale]
  · have hpos := S.norm_phi_pos .fast
    have hunit : Canon.hilbNormSq (S.phi .fast : H2Space a) = 1 :=
      S.hnorm_unit .fast (by decide)
    have hge : 1 / 2 ≤ ‖(S.phi .fast : H2Space a)‖ := by
      have hsq : 1 ≤ 2 * ‖(S.phi .fast : H2Space a)‖ ^ 2 := by
        unfold Canon.hilbNormSq at hunit
        have h1 : ‖(S.phi .fast : H2Space a).1‖ ≤ ‖(S.phi .fast : H2Space a)‖ := norm_fst_le _
        have h2 : ‖(S.phi .fast : H2Space a).2‖ ≤ ‖(S.phi .fast : H2Space a)‖ := norm_snd_le _
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2]
      nlinarith [norm_nonneg (S.phi .fast : H2Space a)]
    change |‖(S.phi .fast : H2Space a)‖⁻¹| ≤ 2
    rw [abs_of_pos (inv_pos.mpr hpos), inv_le_comm₀ hpos two_pos]
    linarith

/-- Exact lossless transfer of `IsMainsecBound'` from `ProfileFamily'` to `PF'.toProfileFamily`. -/
theorem IsMainsecBound'.toIsMainsecBound {ν : ℝ} {wPin : ℝ → ℝ} {βmin β₁ : ℝ}
    {PF : ProfileFamily' ν wPin βmin} {C : CutsData} {Ncent : PosPoly} {βcent : ℝ}
    (hM : IsMainsecBound' PF C Ncent βcent) (hβ₁ : βmin ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      (PF.five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      (PF.five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0) :
    IsMainsecBound (PF.toProfileFamily hβ₁ hpin) C (Ncent.smulPos 2 two_pos) (max β₁ βcent) := by
  refine ⟨le_max_left _ _, fun β hβ hβmax => ?_⟩
  have hβ' : βmin ≤ β := hβ₁.trans hβ
  have hβc : βcent ≤ β := (le_max_right _ _).trans hβmax
  obtain ⟨ha1, ha_hi, hμ0, hμ_hi, hβP, h2P, hcen, hfast⟩ := hM.2 β hβ' hβc
  set S := PF.five β hβ'
  set hc1 := (hpin β hβ).1
  set hc2 := (hpin β hβ).2
  have ha0 : 0 < refA ν β := by linarith
  have hP0 : 0 < refP ν β := by linarith
  have hN0 : 0 ≤ Ncent.eval (refA ν β) := Ncent.eval_nonneg ha0.le
  have hchiU : ∀ i : ModeIdx, (S.toFiveModeData hc1 hc2).chiU i = fun x => S.toDynScale i * S.chiU i x := by
    intro i; funext x
    unfold FiveModeData.chiU FiveModeData'.chiU
    rw [S.toFiveModeData_phiU hc1 hc2 i, S.toFiveModeData_pinCoeff hc1 hc2 i]; ring
  have hchiV : ∀ i : ModeIdx, (S.toFiveModeData hc1 hc2).chiV i = fun x => S.toDynScale i * S.chiV i x := by
    intro i; funext x
    unfold FiveModeData.chiV FiveModeData'.chiV
    rw [S.toFiveModeData_phiV hc1 hc2 i, S.toFiveModeData_pinCoeff hc1 hc2 i]; ring
  refine ⟨ha1, ha_hi, hμ0, ?_, hβP, h2P, fun i hi => ?_, ?_⟩
  · rw [PosPoly.eval_smulPos]
    have hβ_pos : 0 < β := lt_of_lt_of_le (lt_trans zero_lt_one PF.hβmin) hβ'
    have hrp : 0 ≤ β ^ (-ν⁻¹) := Real.rpow_nonneg hβ_pos.le _
    exact hμ_hi.trans (mul_le_mul_of_nonneg_right (by linarith) hrp)
  · have hi' : i = .weak ∨ i = .amp ∨ i = .fast := by
      simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    have hsc2 := abs_toDynScale_le_two S hi'
    obtain ⟨hy0_i, hpin_i⟩ := hcen i hi
    rw [PosPoly.eval_smulPos]
    change refP ν β * y0FnNorm (refA ν β) (refP ν β) C.M (profEvalE ν β)
        ((S.toFiveModeData hc1 hc2).chiU i) ((S.toFiveModeData hc1 hc2).chiV i) ≤ _ ∧
      refP ν β * |(S.toFiveModeData hc1 hc2).pinCoeff i| ≤ _
    rw [hchiU i, hchiV i, y0FnNorm_const_mul, S.toFiveModeData_pinCoeff hc1 hc2 i, abs_mul]
    constructor
    · calc refP ν β * (|S.toDynScale i| * y0FnNorm (refA ν β) (refP ν β) C.M (profEvalE ν β)
            (S.chiU i) (S.chiV i))
          = |S.toDynScale i| * (refP ν β * y0FnNorm (refA ν β) (refP ν β) C.M (profEvalE ν β)
              (S.chiU i) (S.chiV i)) := by ring
        _ ≤ 2 * Ncent.eval (refA ν β) :=
            mul_le_mul hsc2 hy0_i (mul_nonneg hP0.le (y0FnNorm_nonneg ha0 _ _ _ _ _)) zero_le_two
    · calc refP ν β * (|S.toDynScale i| * |S.pinCoeff i|)
          = |S.toDynScale i| * (refP ν β * |S.pinCoeff i|) := by ring
        _ ≤ 2 * Ncent.eval (refA ν β) :=
            mul_le_mul hsc2 hpin_i (mul_nonneg hP0.le (abs_nonneg _)) zero_le_two
  · have hsc2 := abs_toDynScale_le_two S (Or.inr (Or.inr rfl))
    rw [PosPoly.eval_smulPos]
    change 8 * y0FnNorm (refA ν β) (refP ν β) C.M (profEvalE ν β)
        ((S.toFiveModeData hc1 hc2).chiU .fast) ((S.toFiveModeData hc1 hc2).chiV .fast) ≤ _
    rw [hchiU .fast, hchiV .fast, y0FnNorm_const_mul]
    calc 8 * (|S.toDynScale .fast| * y0FnNorm (refA ν β) (refP ν β) C.M (profEvalE ν β)
          (S.chiU .fast) (S.chiV .fast))
        = |S.toDynScale .fast| * (8 * y0FnNorm (refA ν β) (refP ν β) C.M (profEvalE ν β)
            (S.chiU .fast) (S.chiV .fast)) := by ring
      _ ≤ 2 * (Ncent.eval (refA ν β) * refP ν β) :=
          mul_le_mul hsc2 hfast (mul_nonneg (by norm_num) (y0FnNorm_nonneg ha0 _ _ _ _ _)) zero_le_two
      _ = 2 * Ncent.eval (refA ν β) * refP ν β := by ring

theorem ProfileMainsecBounds'.toProfileMainsecBounds {ν : ℝ} {wPin : ℝ → ℝ} {βmin β₁ : ℝ}
    {PF : ProfileFamily' ν wPin βmin} {C : CutsData}
    (hM : ProfileMainsecBounds' PF C) (hβ₁ : βmin ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      (PF.five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      (PF.five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0) :
    ProfileMainsecBounds (PF.toProfileFamily hβ₁ hpin) C := by
  obtain ⟨Ncent, βcent, h⟩ := hM
  exact ⟨Ncent.smulPos 2 two_pos, max β₁ βcent, h.toIsMainsecBound hβ₁ hpin⟩

/-- Exact equality between function-level `DynStmt1.y0FnNorm` and operator-level `R10.y0Norm`
for any real-valued `U ∈ pairFormDomain D.ha`. -/
lemma y0FnNorm_eq_R10_y0Norm {ν β a : ℝ} (D : ProfileCoupledData ν β a) {P M : ℝ}
    {U : H2Space a} (hU : R10.pairFormDomain D.ha U) {u v : ℝ → ℝ}
    (hrep : ∀ x ≥ 0, ouRep D.ha U.1 x = (u x : ℂ) ∧ ouRep D.ha U.2 x = (v x : ℂ)) :
    y0FnNorm a P M (profEvalE ν β) u v = R10.y0Norm D.ha D.prof P M U := by
  unfold y0FnNorm R10.y0Norm
  congr 1
  · unfold stripSupFn R10.stripSup
    congr 1; ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [Prod.norm_def, (hrep x hx.1).1, (hrep x hx.1).2,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [Prod.norm_def, (hrep x hx.1).1, (hrep x hx.1).2,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  · congr 1
    have hae : (fun x => ‖((D.prof.SE.op : HSpace a →L[ℂ] HSpace a) U.1 : ℝ → ℂ) x‖ ^ 2)
        =ᵐ[ouMeasure a] fun x => (√(profEvalE ν β x) * u x) ^ 2 := by
      filter_upwards [D.prof.SE.op_ae U.1, (ouRep_spec D.ha hU.1).2.1, ae_pos_ouMeasure a]
        with x h1 h2 hx
      rw [h1, h2, (hrep x hx.le).1, norm_mul, mul_pow]
      change ‖((√(D.prof.E x) : ℝ) : ℂ)‖ ^ 2 * ‖(u x : ℂ)‖ ^ 2 = _
      rw [D.hE_eq, ← profEvalE_eq_profE hx.le, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    have hsq : ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) U.1‖ ^ 2 =
        ∫ x in Ioi (0 : ℝ), (√(profEvalE ν β x) * u x) ^ 2 * gw a x := by
      rw [norm_sq_eq_integral, integral_congr_ae hae, integral_ouMeasure a]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      have he : ouW a x = gw a x := by unfold ouW gw; congr 1; ring
      rw [he, smul_eq_mul, mul_comm]
    unfold xNorm
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Imaginary part of `R10.pinX` vanishes on any real element of `formDomain`. -/
private lemma pinX_im_eq_zero_of_real {a : ℝ} (ha : 0 < a) (wfn : ℝ → ℝ) (P : ℝ) (w' : ℝ → ℝ)
    {U : H2Space a} (hreal : ∀ x ≥ 0, (ouRep ha U.2 x).im = 0) :
    (R10.pinX ha wfn P w' U).im = 0 := by
  unfold R10.pinX R10.pinRawX R10.pinRawC
  have heq : (∫ x in Ioi (0 : ℝ), (wfn (innerC0 + P * (x - 1)) : ℂ) * ouRep ha U.2 x) =
      ((∫ x in Ioi (0 : ℝ), wfn (innerC0 + P * (x - 1)) * (ouRep ha U.2 x).re : ℝ) : ℂ) := by
    calc (∫ x in Ioi (0 : ℝ), (wfn (innerC0 + P * (x - 1)) : ℂ) * ouRep ha U.2 x)
        = ∫ x in Ioi (0 : ℝ), ((wfn (innerC0 + P * (x - 1)) * (ouRep ha U.2 x).re : ℝ) : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
          have hre : ouRep ha U.2 x = ((ouRep ha U.2 x).re : ℂ) :=
            Complex.ext rfl (by simp [hreal x (mem_Ioi.mp hx).le])
          conv_lhs => rw [hre]
          push_cast; rfl
      _ = ((∫ x in Ioi (0 : ℝ), wfn (innerC0 + P * (x - 1)) * (ouRep ha U.2 x).re : ℝ) : ℂ) :=
          integral_ofReal
  rw [heq]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_im]

/-- Exact representation of `ouRep` of `S.chiX2 i` by `(S.chiU i, S.chiV i)` on `x ≥ 0`. -/
lemma ouRep_chiX2_eq {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData' ν β a wPin D) (i : ModeIdx)
    (hFa_rep : ∀ x ≥ 0,
      ouRep D.ha (refColAt ν β a).1 x = (refFaU ν β x : ℂ) ∧
      ouRep D.ha (refColAt ν β a).2 x = (refFaV ν β x : ℂ)) :
    ∀ x ≥ 0,
      ouRep D.ha (S.chiX2 i).1 x = (S.chiU i x : ℂ) ∧
      ouRep D.ha (S.chiX2 i).2 x = (S.chiV i x : ℂ) := by
  intro x hx
  have hφ_dom : R10.pairFormDomain D.ha (S.phi i : H2Space a) :=
    R10.pairFormDomain.of_ouDomain (S.phi i).2
  have hFa_dom : R10.pairFormDomain D.ha (refColAt ν β a) :=
    R10.pairFormDomain.of_ouDomain S.hFa_dom
  have hpin_eq : R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi i : H2Space a) =
      (S.pinCoeff i : ℂ) :=
    Complex.ext rfl (by
      simp only [Complex.ofReal_im]
      exact pinX_im_eq_zero_of_real D.ha wPin (refP ν β) (profW' ν β) fun t ht =>
        (S.hphi_real i t ht).2)
  have hχ_eq : S.chiX2 i = (S.phi i : H2Space a) - (S.pinCoeff i : ℂ) • refColAt ν β a := by
    unfold FiveModeData'.chiX2 R10.pinProj; rw [hpin_eq]
  have hφ_re1 : ouRep D.ha (S.phi i : H2Space a).1 x = (S.phiU i x : ℂ) := by
    unfold FiveModeData'.phiU; rw [abs_of_nonneg hx]
    exact Complex.ext rfl (by simp [(S.hphi_real i x hx).1])
  have hφ_re2 : ouRep D.ha (S.phi i : H2Space a).2 x = (S.phiV i x : ℂ) := by
    unfold FiveModeData'.phiV; rw [abs_of_nonneg hx]
    exact Complex.ext rfl (by simp [(S.hphi_real i x hx).2])
  rw [hχ_eq]
  have hsmul1 : (S.pinCoeff i : ℂ) • (refColAt ν β a).1 ∈ formDomain D.ha :=
    smul_mem_formDomain D.ha _ hFa_dom.1
  have hsmul2 : (S.pinCoeff i : ℂ) • (refColAt ν β a).2 ∈ formDomain D.ha :=
    smul_mem_formDomain D.ha _ hFa_dom.2
  have hsub1 : (S.phi i : H2Space a).1 - (S.pinCoeff i : ℂ) • (refColAt ν β a).1 ∈ formDomain D.ha :=
    (hφ_dom.sub (hFa_dom.smul _)).1
  have hsub2 : (S.phi i : H2Space a).2 - (S.pinCoeff i : ℂ) • (refColAt ν β a).2 ∈ formDomain D.ha :=
    (hφ_dom.sub (hFa_dom.smul _)).2
  constructor
  · change ouRep D.ha ((S.phi i : H2Space a).1 - (S.pinCoeff i : ℂ) • (refColAt ν β a).1) x = _
    rw [CentralSp.ouRep_sub_of_mem D.ha hφ_dom.1 hsmul1 hsub1 hx,
      ouRep_smul_of_mem D.ha _ hFa_dom.1 hsmul1 hx, hφ_re1, (hFa_rep x hx).1]
    unfold FiveModeData'.chiU; push_cast; rfl
  · change ouRep D.ha ((S.phi i : H2Space a).2 - (S.pinCoeff i : ℂ) • (refColAt ν β a).2) x = _
    rw [CentralSp.ouRep_sub_of_mem D.ha hφ_dom.2 hsmul2 hsub2 hx,
      ouRep_smul_of_mem D.ha _ hFa_dom.2 hsmul2 hx, hφ_re2, (hFa_rep x hx).2]
    unfold FiveModeData'.chiV; push_cast; rfl

/-- Pointwise operator norm bound for a multiplication operator `M : Mult` from a sharper
sup-bound `∀ x, |M.f x| ≤ B` (independent of `M.K0`). -/
private lemma norm_mult_op_le_of_bound {a : ℝ} (M : Mult) {B : ℝ} (hB : 0 ≤ B)
    (hMf : ∀ x, |M.f x| ≤ B) (u : HSpace a) :
    ‖(M.op : HSpace a →L[ℂ] HSpace a) u‖ ≤ B * ‖u‖ := by
  have hsq : ‖(M.op : HSpace a →L[ℂ] HSpace a) u‖ ^ 2 ≤ (B * ‖u‖) ^ 2 := by
    rw [norm_sq_eq_integral, mul_pow, norm_sq_eq_integral, ← integral_const_mul]
    have hi_u : Integrable (fun x => ‖(u : ℝ → ℂ) x‖ ^ 2) (ouMeasure a) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
    have hi_Mu : Integrable (fun x => ‖((M.op : HSpace a →L[ℂ] HSpace a) u : ℝ → ℂ) x‖ ^ 2) (ouMeasure a) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    refine integral_mono_ae hi_Mu (hi_u.const_mul (B ^ 2)) ?_
    filter_upwards [M.op_ae u] with x hx
    rw [hx, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hMf x) 2) (sq_nonneg _)
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hB (norm_nonneg _))] at h1

/-- Energy (`formNormSq`) bound for any normalized eigenfunction `U` with eigenvalue `lam > 0`
and `‖u‖, ‖v‖ ≤ 1`. -/
private lemma formNormSq_fast_le {ν β a : ℝ} (D : ProfileCoupledData ν β a)
    {lam C_hc P : ℝ} (hlam : 0 < lam) (hChc : 0 ≤ C_hc) (hP1 : 1 ≤ P) (haP : a ≤ P ^ 2)
    (hE_bd : ∀ x, 0 ≤ D.prof.E x ∧ D.prof.E x ≤ C_hc * P ^ 2)
    (hF_bd : ∀ x, |D.prof.F x| ≤ C_hc * P ^ 2)
    (hμ_bd : D.prof.μ ≤ C_hc * P ^ 2)
    (U : (ouDomain D.ha).prod (ouDomain D.ha))
    (heig : D.linOp U = (lam : ℂ) • (U : H2Space a))
    (hu1 : ‖(U : H2Space a).1‖ ≤ 1) (hv1 : ‖(U : H2Space a).2‖ ≤ 1) :
    formNormSq D.ha (U : H2Space a).1 ≤ (4 * C_hc + 2) * P ^ 2 ∧
    formNormSq D.ha (U : H2Space a).2 ≤ 4 * C_hc * P ^ 2 := by
  have ha := D.ha
  have hν1 := D.hν1
  have hν2 := D.hν2
  have hν0 : 0 < ν := by linarith
  have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
  set u : ouDomain D.ha := ⟨(U : H2Space a).1, (Submodule.mem_prod.mp U.2).1⟩
  set v : ouDomain D.ha := ⟨(U : H2Space a).2, (Submodule.mem_prod.mp U.2).2⟩
  have h1 := congrArg Prod.fst heig
  have h2 := congrArg Prod.snd heig
  change commonOp D.ha hν1 hν2 D.prof.Vm.f D.prof.Vm.meas D.prof.Vm.K0 D.prof.Vm.bound u +
      D.prof.Bm.op (v : HSpace a) = (lam : ℂ) • (u : HSpace a) at h1
  change ouGen D.ha v + ((D.prof.Cm hν0).op (u : HSpace a) + (D.prof.Rm hν0).op (v : HSpace a)) =
      (lam : ℂ) • (v : HSpace a) at h2
  -- Bound `formNormSq v` via `FuelNatural.re_inner_ouGen`
  have hv_form : formNormSq D.ha (v : HSpace a) ≤ 4 * C_hc * P ^ 2 := by
    have hgen : -(ouGen D.ha v) = -((lam : ℂ) • (v : HSpace a)) +
        (D.prof.Cm hν0).op (u : HSpace a) + (D.prof.Rm hν0).op (v : HSpace a) := by
      rw [← h2]; abel
    have hre := re_inner_ouGen D.ha v
    change -(inner ℂ (v : HSpace a) (ouGen D.ha v)).re = formNormSq D.ha (v : HSpace a) at hre
    rw [← hre, ← Complex.neg_re, ← inner_neg_right, hgen, inner_add_right, inner_add_right,
      inner_neg_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.coe_algebraMap, ← Complex.ofReal_pow, zero_mul, sub_zero]
    have hCm : ‖(D.prof.Cm hν0).op (u : HSpace a)‖ ≤ 2 * C_hc * P ^ 2 := by
      have hb := norm_mult_op_le_of_bound (a := a) (D.prof.Cm hν0) (B := 2 * C_hc * P ^ 2)
        (by positivity) (fun x => by
          change |ν⁻¹ * D.prof.E x| ≤ 2 * C_hc * P ^ 2
          rw [abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_nonneg (hE_bd x).1]
          calc ν⁻¹ * D.prof.E x ≤ 2 * (C_hc * P ^ 2) :=
                mul_le_mul hνi (hE_bd x).2 (hE_bd x).1 zero_le_two
            _ = 2 * C_hc * P ^ 2 := by ring) (u : HSpace a)
      exact hb.trans (mul_le_of_le_one_right (by positivity) hu1)
    have hRm : ‖(D.prof.Rm hν0).op (v : HSpace a)‖ ≤ 2 * C_hc * P ^ 2 := by
      have hb := norm_mult_op_le_of_bound (a := a) (D.prof.Rm hν0) (B := 2 * C_hc * P ^ 2)
        (by positivity) (fun x => by
          change |ν⁻¹ * D.prof.F x| ≤ 2 * C_hc * P ^ 2
          rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
          calc ν⁻¹ * |D.prof.F x| ≤ 2 * (C_hc * P ^ 2) :=
                mul_le_mul hνi (hF_bd x) (abs_nonneg _) zero_le_two
            _ = 2 * C_hc * P ^ 2 := by ring) (v : HSpace a)
      exact hb.trans (mul_le_of_le_one_right (by positivity) hv1)
    have hi1 : (inner ℂ (v : HSpace a) ((D.prof.Cm hν0).op (u : HSpace a))).re ≤ 2 * C_hc * P ^ 2 := by
      have hcs := (Complex.re_le_norm _).trans (norm_inner_le_norm (v : HSpace a) ((D.prof.Cm hν0).op (u : HSpace a)))
      exact hcs.trans ((mul_le_mul hv1 hCm (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hi2 : (inner ℂ (v : HSpace a) ((D.prof.Rm hν0).op (v : HSpace a))).re ≤ 2 * C_hc * P ^ 2 := by
      have hcs := (Complex.re_le_norm _).trans (norm_inner_le_norm (v : HSpace a) ((D.prof.Rm hν0).op (v : HSpace a)))
      exact hcs.trans ((mul_le_mul hv1 hRm (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hlam_nn : 0 ≤ lam * ‖(v : HSpace a)‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
    linarith
  -- Bound `formNormSq u` via `FuelCommon.commonOp_realform`
  have hu_form : formNormSq D.ha (u : HSpace a) ≤ (4 * C_hc + 2) * P ^ 2 := by
    have hcom : -(commonOp D.ha hν1 hν2 D.prof.Vm.f D.prof.Vm.meas D.prof.Vm.K0 D.prof.Vm.bound u) =
        -((lam : ℂ) • (u : HSpace a)) + D.prof.Bm.op (v : HSpace a) := by
      rw [← h1]; abel
    have hrf := commonOp_realform (hν1 := hν1) (hν2 := hν2) (hV := D.prof.Vm.meas)
      (hK0 := D.prof.Vm.K0) (hK := D.prof.Vm.bound) D.ha (μ := D.prof.μ) u
    have hV_le : (inner ℂ (u : HSpace a)
        (mulOp D.prof.Vm.f D.prof.Vm.meas D.prof.Vm.K0 D.prof.Vm.bound (u : HSpace a))).re ≤
        D.prof.μ * ‖(u : HSpace a)‖ ^ 2 :=
      re_inner_mulOp_le D.prof.Vm.f D.prof.Vm.meas D.prof.Vm.K0 D.prof.Vm.bound
        (fun x => by change D.prof.μ - D.prof.E x ≤ D.prof.μ; linarith [(hE_bd x).1]) (u : HSpace a)
    have hBm : ‖D.prof.Bm.op (v : HSpace a)‖ ≤ C_hc * P ^ 2 := by
      have hb := norm_mult_op_le_of_bound (a := a) D.prof.Bm (B := C_hc * P ^ 2)
        (by positivity) (fun x => by
          change |-D.prof.F x| ≤ C_hc * P ^ 2; rw [abs_neg]; exact hF_bd x) (v : HSpace a)
      exact hb.trans (mul_le_of_le_one_right (by positivity) hv1)
    have hinner_le : (inner ℂ (u : HSpace a)
        (-(commonOp D.ha hν1 hν2 D.prof.Vm.f D.prof.Vm.meas D.prof.Vm.K0 D.prof.Vm.bound u))).re ≤
        C_hc * P ^ 2 := by
      rw [hcom, inner_add_right, inner_neg_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.coe_algebraMap, ← Complex.ofReal_pow, zero_mul, sub_zero]
      have hcs := (Complex.re_le_norm _).trans (norm_inner_le_norm (u : HSpace a) (D.prof.Bm.op (v : HSpace a)))
      have hi : (inner ℂ (u : HSpace a) (D.prof.Bm.op (v : HSpace a))).re ≤ C_hc * P ^ 2 :=
        hcs.trans ((mul_le_mul hu1 hBm (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      have hlam_nn : 0 ≤ lam * ‖(u : HSpace a)‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
      linarith
    have hseqB : 0 ≤ (1 - ν) * a ^ 2 / 2 * (‖seqB u‖ ^ 2 / a) := by
      have h1mν : 0 ≤ 1 - ν := by linarith
      positivity
    have hu_sq1 : ‖(u : HSpace a)‖ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hu1 2; simpa using this
    have hshift : ((1 - ν) * a / 2 + D.prof.μ) * ‖(u : HSpace a)‖ ^ 2 ≤ (C_hc + 1) * P ^ 2 := by
      have hcoeff : (1 - ν) * a / 2 + D.prof.μ ≤ (C_hc + 1) * P ^ 2 := by
        have h1mν : (1 - ν) * a / 2 ≤ a := by nlinarith
        linarith
      rcases le_or_gt 0 ((1 - ν) * a / 2 + D.prof.μ) with hnn | hneg
      · exact (mul_le_of_le_one_right hnn hu_sq1).trans hcoeff
      · exact (mul_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg _)).trans (by positivity)
    have hν_form : ν * formD2 u ≤ (2 * C_hc + 1) * P ^ 2 := by linarith
    change formD2 u ≤ (4 * C_hc + 2) * P ^ 2
    nlinarith [formD2_nonneg u]
  exact ⟨hu_form, hv_form⟩

set_option maxHeartbeats 2400000 in
/-- **Main-section bounds (`IsMainsecBound'`) hold unconditionally for `canonPF'`** for every
admissible `C : CutsData`. -/
theorem canonPF'_isMainsecBound' {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) (C : CutsData) :
    let PF := canonPF' hL1 hL2 hwPin
    ∃ (Ncent : PosPoly) (βcent : ℝ), IsMainsecBound' PF C Ncent βcent := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨βs, _, hbridge⟩ := canon_scale_bridge (Kc := 10) (by norm_num)
  obtain ⟨Np1, β₁, hH1⟩ := canon_profile_H1 C
  obtain ⟨C_pin, β_pin, hCpin0, hpin_thm⟩ :=
    Canon.centralpinv4_theorem_canon canonColdFamily hν1 hν2 C.hM_pos
      hwPin.1.continuous hwPin.2.1 hwPin.2.2
  obtain ⟨C_hc, hChc0, hhc_eps⟩ :=
    highv4_coefficients_family canonColdFamily hwPin.1.continuous hwPin.2.1 hwPin.2.2 C.hM_pos
  obtain ⟨β_hc, hhc⟩ := hhc_eps (1 / 2) (by norm_num)
  obtain ⟨Np9, β₉, hH9⟩ := canon_profile_H9 C
  obtain ⟨A_strip, hA_strip⟩ := eventually_pow_le_exp_half 2
    (c := 12 * (3 * C.M + 3)) (by linarith [C.hM_pos])
  -- Construct polynomial envelope `Ncent` covering `(1)` `μ`, `(2)` central modes, `(3)` fast mode
  set K_f : ℝ := 12 * (4 * C_hc + 3) + 1
  have hKf1 : 1 ≤ K_f := by simp only [K_f]; linarith only [hChc0]
  set C_fast : ℝ := 8 * (K_f + C_hc + 1 + 2 * C_hc ^ 2 * K_f) + 1
  have hCfast_pos : 0 < C_fast := by positivity
  set N_pin : PosPoly := PosPoly.oneAddPow (C_pin + 1) (by positivity) 50
  set N_fast : PosPoly := PosPoly.const C_fast hCfast_pos
  set Ncent : PosPoly := (Np1.maxPoly N_pin).maxPoly N_fast
  set βcent : ℝ := max (max (max βs β₁) (max β_pin β_hc))
    (max (max β₉ (canonBetaMin ν)) (Real.exp (max A_strip 10)))
  refine ⟨Ncent, βcent, le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
    fun β hβ hβc => ?_⟩
  have hβs : βs ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβc))
  have hβ₁ : β₁ ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβc))
  have hβpin : β_pin ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβc))
  have hβhc : β_hc ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβc))
  have hβ₉ : β₉ ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hβc))
  have hβe : Real.exp (max A_strip 10) ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβc)
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  obtain ⟨_, _, hAsm, _, _, _, _, _, _, _, _, ha50, hP8, _, hlogβ_a, _, hlogP_le, _, _, _, _, _, _, _⟩ :=
    hbridge β hβs ν hνI
  obtain ⟨-, -, hμ_lo, hμ_hi, -⟩ := hH1 β hβ₁ ν hνI
  obtain ⟨_, hpin_at⟩ := hpin_thm β hβpin
  obtain ⟨hhc_bd, _, hhc_pin_mem, hhc_den_ne, _, hhc_pin_bd, hhc_Fa_strip, _, hhc_Fa_se⟩ :=
    hhc β hβhc ν hνI
  obtain ⟨_, hH9_glob⟩ := hH9 β hβ₉ ν hνI
  let a := refA ν β
  let P := refP ν β
  let μ := refMu ν β
  let D := (canonPF' hL1 hL2 hwPin).coupled β hβ
  let S := (canonPF' hL1 hL2 hwPin).five β hβ
  have ha0 : 0 < a := D.ha
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP2 : 2 ≤ P := by linarith only [hP8]
  have hlogβ : 10 ^ 6 ≤ Real.log β := hAsm.hlog
  -- Scalar inequalities: `a ≤ 3 log β`, `β ≤ P`, `0 ≤ μ ≤ Ncent(a) β^{-1/ν}`
  have ha_le_3logβ : a ≤ 3 * Real.log β := by
    have h1 := (abs_le.mp hAsm.haβ).2
    change a - 2 * Real.log β ≤ Real.log (Real.log β) + 7 at h1
    have h2 : Real.log (Real.log β / 2) ≤ Real.log β / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith only [hlogβ])
    rw [Real.log_div (by linarith only [hlogβ]) (by norm_num)] at h2
    have hlog2 := Real.log_two_lt_d9
    linarith only [h1, h2, hlog2, hlogβ]
  have hβ_le_P : β ≤ P := by
    have h1 := (abs_le.mp hAsm.hPβ).1
    change -(4 * β) ≤ P - β * a at h1
    nlinarith only [h1, hβ0, ha50]
  have hμ0 : 0 ≤ μ := by
    have h1 : 0 ≤ (Np1.eval a)⁻¹ * P ^ (-ν⁻¹) :=
      mul_nonneg (inv_nonneg.mpr (Np1.eval_nonneg ha0.le)) (Real.rpow_nonneg hP0.le _)
    change (Np1.eval a)⁻¹ * P ^ (-ν⁻¹) ≤ μ at hμ_lo
    linarith only [h1, hμ_lo]
  have hμ_bound : μ ≤ Ncent.eval a * β ^ (-ν⁻¹) := by
    have hNp1_le : Np1.eval a ≤ Ncent.eval a :=
      (Np1.eval_le_maxPoly_left N_pin ha0.le).trans ((Np1.maxPoly N_pin).eval_le_maxPoly_left N_fast ha0.le)
    have hneg_inv : -ν⁻¹ ≤ 0 := by
      have : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν0.le
      linarith only [this]
    have hrp : P ^ (-ν⁻¹) ≤ β ^ (-ν⁻¹) :=
      Real.rpow_le_rpow_of_nonpos hβ0 hβ_le_P hneg_inv
    exact hμ_hi.trans (mul_le_mul hNp1_le hrp (Real.rpow_nonneg hP0.le _) (Ncent.eval_nonneg ha0.le))
  -- Exact `ouRep` representation of `refColAt ν β a` via continuity + a.e. equality on `(0, ∞)`
  have hFa_rep : ∀ x ≥ 0,
      ouRep D.ha (refColAt ν β a).1 x = (refFaU ν β x : ℂ) ∧
      ouRep D.ha (refColAt ν β a).2 x = (refFaV ν β x : ℂ) := by
    have hFa_dom : R10.pairFormDomain D.ha (refColAt ν β a) :=
      R10.pairFormDomain.of_ouDomain S.hFa_dom
    have hfc' : ContinuousOn (asmF' canonK canonK' β ν (mZero canonK canonK' β ν)) (Ici 0) :=
      fun x hx => (hAsm.ode x hx).2.1.continuousAt.continuousWithinAt
    have hwc' : ContinuousOn (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) (Ici 0) :=
      fun x hx => (hAsm.ode x hx).2.2.2.continuousAt.continuousWithinAt
    have hcU : ContinuousOn (fun x => (refFaU ν β x : ℂ)) (Ici 0) := by
      have h1 : ContinuousOn (fun x => -(x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x)) (Ici 0) :=
        (continuousOn_id.mul hfc').neg
      exact Complex.continuous_ofReal.comp_continuousOn (h1.congr fun x hx => by
        unfold refFaU profF'; simp only [mem_Ici.mp hx, ↓reduceIte])
    have hcV : ContinuousOn (fun x => (refFaV ν β x : ℂ)) (Ici 0) := by
      have h1 : ContinuousOn (fun x => -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2) (Ici 0) :=
        ((continuousOn_id.mul hwc').neg).sub continuousOn_const
      exact Complex.continuous_ofReal.comp_continuousOn (h1.congr fun x hx => by
        unfold refFaV profW'; simp only [mem_Ici.mp hx, ↓reduceIte])
    have hC9 : 0 ≤ Np9.eval a * P := mul_nonneg (Np9.eval_nonneg ha0.le) hP0.le
    have hmU : MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure a) :=
      CentralSp.memLp_of_poly_bound ha0 hC9 hcU fun x hx => by
        rw [Complex.norm_real, Real.norm_eq_abs, pow_one]
        linarith [hH9_glob x hx, abs_nonneg (refFaV ν β x)]
    have hmV : MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure a) :=
      CentralSp.memLp_of_poly_bound ha0 hC9 hcV fun x hx => by
        rw [Complex.norm_real, Real.norm_eq_abs, pow_one]
        linarith [hH9_glob x hx, abs_nonneg (refFaU ν β x)]
    have haeU : ouRep D.ha (refColAt ν β a).1 =ᵐ[ouMeasure a] fun x => (refFaU ν β x : ℂ) := by
      have h1 : (refColAt ν β a).1 = R10.toLpOU a (fun x => (refFaU ν β x : ℂ)) := rfl
      rw [h1]
      exact (ouRep_spec D.ha hFa_dom.1).2.1.symm.trans (R10.toLpOU_coeFn_of_memLp hmU)
    have haeV : ouRep D.ha (refColAt ν β a).2 =ᵐ[ouMeasure a] fun x => (refFaV ν β x : ℂ) := by
      have h1 : (refColAt ν β a).2 = R10.toLpOU a (fun x => (refFaV ν β x : ℂ)) := rfl
      rw [h1]
      exact (ouRep_spec D.ha hFa_dom.2).2.1.symm.trans (R10.toLpOU_coeFn_of_memLp hmV)
    have eq_of_ae : ∀ {f g : ℝ → ℂ}, ContinuousOn f (Ici 0) → ContinuousOn g (Ici 0) →
        f =ᵐ[ouMeasure a] g → ∀ x ≥ 0, f x = g x := by
      intro f g hf hg hae
      have hpos_eq : ∀ x > 0, f x = g x := by
        intro x hx
        by_contra hne
        have hcont_at : ContinuousAt (fun t => f t - g t) x :=
          (hf.sub hg).continuousAt (Ici_mem_nhds hx)
        have hopen : ∀ᶠ t in 𝓝 x, f t - g t ≠ 0 :=
          hcont_at.eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne))
        obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hopen
        set r := min (δ / 2) (x / 2)
        have hr0 : 0 < r := lt_min (by linarith) (by linarith)
        have hsub : Ioo (x - r) (x + r) ⊆ {t | f t ≠ g t} := by
          intro t ht
          have hdist : dist t x < δ := by
            rw [Real.dist_eq, abs_lt]
            have hr_le : r ≤ δ / 2 := min_le_left _ _
            constructor <;> linarith [ht.1, ht.2]
          exact sub_ne_zero.mp (hδ hdist)
        have hsub_pos : Ioo (x - r) (x + r) ⊆ Ioi 0 := fun t ht => by
          have hr_x : r ≤ x / 2 := min_le_right _ _
          rw [mem_Ioi]; linarith [ht.1]
        have hmeas_zero : ouMeasure a (Ioo (x - r) (x + r)) = 0 :=
          measure_mono_null hsub (ae_iff.mp hae)
        have hvol_zero : (volume.restrict (Ioi 0)) (Ioo (x - r) (x + r)) = 0 := by
          unfold ouMeasure at hmeas_zero
          rw [withDensity_apply _ measurableSet_Ioo] at hmeas_zero
          have hae0 := (lintegral_eq_zero_iff (measurable_ouDensity a)).mp hmeas_zero
          have hpos_ae : ∀ᵐ t ∂((volume.restrict (Ioi 0)).restrict (Ioo (x - r) (x + r))),
              0 < ENNReal.ofReal (ouW a t) :=
            ae_of_all _ fun t => ENNReal.ofReal_pos.mpr (ouW_pos a t)
          have hfalse : ∀ᵐ t ∂((volume.restrict (Ioi 0)).restrict (Ioo (x - r) (x + r))), False := by
            filter_upwards [hae0, hpos_ae] with t h0 hp
            exact hp.ne' h0
          have h1 := ae_iff.mp hfalse
          simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at h1
          exact h1
        rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub_pos, Real.volume_Ioo] at hvol_zero
        have hpos_len : 0 < (x + r) - (x - r) := by linarith only [hr0]
        exact (ENNReal.ofReal_pos.mpr hpos_len).ne' hvol_zero
      intro x hx
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · have htf : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
          (hf 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
        have htg : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
          (hg 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
        have hfg : f =ᶠ[𝓝[>] 0] g :=
          eventually_nhdsWithin_of_forall fun t ht => hpos_eq t (mem_Ioi.mp ht)
        exact tendsto_nhds_unique htf (htg.congr' hfg.symm)
      · exact hpos_eq x hxpos
    exact fun x hx =>
      ⟨eq_of_ae (ouRep_spec D.ha hFa_dom.1).1 hcU haeU x hx,
       eq_of_ae (ouRep_spec D.ha hFa_dom.2).1 hcV haeV x hx⟩
  -- Unpack `Canon.centralpinv4_theorem_canon` for the central modes
  obtain ⟨_, _, _, _, _, hℓS_Pb, _, hχS_y0_Pb, _, hℓA_Pb, _, hχA_y0_Pb, _⟩ := hpin_at ha0
  have hpin_eq_canon : ∀ i : ModeIdx,
      R10.pinX D.ha wPin P (profW' ν β) (S.phi i : H2Space a) =
        Canon.pin canonK canonK' wPin ν β (S.phi i : H2Space a) := by
    intro i
    have h2 : (S.phi i : H2Space a).2 ∈ formDomain D.ha :=
      mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi i).2).2⟩
    rw [R10.pinX_eq_pinCLM S.hP_pos hwPin.1.continuous hwPin.2.1 h2]
    exact congrArg (fun L => L (S.phi i : H2Space a))
      (canonPF'_ellCLM_eq_canonPin hL1 hL2 hwPin β hβ)
  have hNpin_le : C_pin * (a + 1) ^ 50 ≤ Ncent.eval a := by
    have h1 : C_pin * (a + 1) ^ 50 ≤ N_pin.eval a := by
      simp only [N_pin, PosPoly.eval_oneAddPow]
      rw [add_comm 1 a]
      have hpow : 0 ≤ (a + 1) ^ 50 := by positivity
      nlinarith
    exact h1.trans ((Np1.eval_le_maxPoly_right N_pin ha0.le).trans
      ((Np1.maxPoly N_pin).eval_le_maxPoly_left N_fast ha0.le))
  -- Central mode bounds
  have hcen_bd : ∀ i ∈ centralModes,
      P * y0FnNorm a P C.M (profEvalE ν β) (S.chiU i) (S.chiV i) ≤ Ncent.eval a ∧
      P * |S.pinCoeff i| ≤ Ncent.eval a := by
    intro i hi
    have hχ_dom : R10.pairFormDomain D.ha (S.chiX2 i) :=
      (R10.pairFormDomain.of_ouDomain (S.phi i).2).sub
        ((R10.pairFormDomain.of_ouDomain S.hFa_dom).smul _)
    have hy0_eq : y0FnNorm a P C.M (profEvalE ν β) (S.chiU i) (S.chiV i) =
        R10.y0Norm D.ha D.prof P C.M (S.chiX2 i) :=
      y0FnNorm_eq_R10_y0Norm D hχ_dom (ouRep_chiX2_eq S i hFa_rep)
    have hpin_abs : |S.pinCoeff i| ≤ ‖Canon.pin canonK canonK' wPin ν β (S.phi i : H2Space a)‖ := by
      unfold FiveModeData'.pinCoeff
      rw [hpin_eq_canon i]
      exact Complex.abs_re_le_norm _
    have hχ_eq_canon : S.chiX2 i =
        (S.phi i : H2Space a) -
          Canon.pin canonK canonK' wPin ν β (S.phi i : H2Space a) • refColAt ν β a := by
      unfold FiveModeData'.chiX2 R10.pinProj
      rw [hpin_eq_canon i]
    simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · have h1 : R10.y0Norm D.ha D.prof P C.M (S.chiX2 .weak) ≤ C_pin * (a + 1) ^ 50 / P := by
        rw [hχ_eq_canon, refColAt_eq_canonFa]
        exact hχS_y0_Pb
      have h2 : |S.pinCoeff .weak| ≤ C_pin * (a + 1) ^ 50 / P := hpin_abs.trans hℓS_Pb
      constructor
      · rw [hy0_eq]
        exact ((mul_le_mul_of_nonneg_left h1 hP0.le).trans_eq (mul_div_cancel₀ _ hP0.ne')).trans hNpin_le
      · exact ((mul_le_mul_of_nonneg_left h2 hP0.le).trans_eq (mul_div_cancel₀ _ hP0.ne')).trans hNpin_le
    · have h1 : R10.y0Norm D.ha D.prof P C.M (S.chiX2 .amp) ≤ C_pin * (a + 1) ^ 50 / P := by
        rw [hχ_eq_canon, refColAt_eq_canonFa]
        exact hχA_y0_Pb
      have h2 : |S.pinCoeff .amp| ≤ C_pin * (a + 1) ^ 50 / P := hpin_abs.trans hℓA_Pb
      constructor
      · rw [hy0_eq]
        exact ((mul_le_mul_of_nonneg_left h1 hP0.le).trans_eq (mul_div_cancel₀ _ hP0.ne')).trans hNpin_le
      · exact ((mul_le_mul_of_nonneg_left h2 hP0.le).trans_eq (mul_div_cancel₀ _ hP0.ne')).trans hNpin_le
  -- Fast mode `.fast` bound via `formNormSq_fast_le` + `CentralSp.norm_ouRep_pow_four_le` + `highv4_coefficients_family`
  have hfast_bd : 8 * y0FnNorm a P C.M (profEvalE ν β) (S.chiU .fast) (S.chiV .fast) ≤
      Ncent.eval a * P := by
    have hP_ge_exp_half : Real.exp (a / 2) ≤ P := by
      have h1 : 0 ≤ Real.log P - (a / 2 + Real.log a / 2) := (log_Pstar ha1).1
      have h2 : 0 ≤ Real.log a := Real.log_nonneg ha1
      exact (Real.le_log_iff_exp_le hP0).mp (by linarith only [h1, h2])
    have hexp_a_le : Real.exp a ≤ P ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hP_ge_exp_half 2
      rwa [← Real.exp_nat_mul, show (2 : ℕ) * (a / 2) = a by push_cast; ring] at h1
    have haA_strip : A_strip ≤ a :=
      (le_max_left _ _).trans (((Real.le_log_iff_exp_le hβ0).mpr hβe).trans hlogβ_a)
    have hstrip_small : 12 * (3 * C.M + 3) * a ^ 2 ≤ P :=
      (hA_strip a haA_strip).trans hP_ge_exp_half
    have hCM3_pos : 0 < 3 * C.M + 3 := by linarith only [C.hM_pos]
    have ha_le_P2 : a ≤ P ^ 2 := by
      have h1 : 1 ≤ 12 * (3 * C.M + 3) := by linarith only [C.hM_pos]
      have h2 : a ≤ a ^ 2 := by nlinarith only [ha1]
      have h3 : a ^ 2 ≤ 12 * (3 * C.M + 3) * a ^ 2 := by nlinarith only [h1, sq_nonneg a]
      have h4 : P ≤ P ^ 2 := by nlinarith only [hP1]
      linarith only [h2, h3, hstrip_small, h4]
    have hE_bd : ∀ x, 0 ≤ D.prof.E x ∧ D.prof.E x ≤ C_hc * P ^ 2 := fun x => by
      have hmax0 : 0 ≤ max x 0 := le_max_right _ _
      have hE_eq : D.prof.E x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0)) := by
        rw [D.hE_eq]; rfl
      rw [hE_eq]
      refine ⟨(Real.exp_pos _).le, ?_⟩
      have h1 := hhc_bd (max x 0) 0 hmax0 le_rfl
      change |Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0))| +
          |Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) 0) *
            asmF canonK canonK' β ν (mZero canonK canonK' β ν) 0| + μ ≤ C_hc * P ^ 2 at h1
      have h3 := le_abs_self (Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0)))
      have h4 := abs_nonneg (Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) 0) *
        asmF canonK canonK' β ν (mZero canonK canonK' β ν) 0)
      linarith only [h1, hμ0, h3, h4]
    have hF_bd : ∀ x, |D.prof.F x| ≤ C_hc * P ^ 2 := fun x => by
      have hmax0 : 0 ≤ max x 0 := le_max_right _ _
      have hF_eq : D.prof.F x =
          Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0)) *
            asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0) := by
        rw [D.hF_eq]; rfl
      rw [hF_eq]
      have h1 := hhc_bd 0 (max x 0) le_rfl hmax0
      change |Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) 0)| +
          |Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0)) *
            asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0)| + μ ≤ C_hc * P ^ 2 at h1
      have h3 := abs_nonneg (Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) 0))
      linarith only [h1, hμ0, h3]
    have hμ_bd : D.prof.μ ≤ C_hc * P ^ 2 := by
      rw [D.hμ_eq]
      have h1 := hhc_bd 0 0 le_rfl le_rfl
      change |Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) 0)| +
          |Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) 0) *
            asmF canonK canonK' β ν (mZero canonK canonK' β ν) 0| + μ ≤ C_hc * P ^ 2 at h1
      have h3 := abs_nonneg (Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) 0))
      have h4 := abs_nonneg (Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) 0) *
        asmF canonK canonK' β ν (mZero canonK canonK' β ν) 0)
      change μ ≤ C_hc * P ^ 2
      linarith only [h1, h3, h4]
    let Uf := S.phi .fast
    have hunit : Canon.hilbNormSq (Uf : H2Space a) = 1 := S.hnorm_unit .fast (by decide)
    have huf1 : ‖(Uf : H2Space a).1‖ ≤ 1 := by
      unfold Canon.hilbNormSq at hunit
      have hsq : ‖(Uf : H2Space a).1‖ ^ 2 ≤ 1 := by linarith only [hunit, sq_nonneg ‖(Uf : H2Space a).2‖]
      nlinarith only [hsq, norm_nonneg (Uf : H2Space a).1]
    have hvf1 : ‖(Uf : H2Space a).2‖ ≤ 1 := by
      unfold Canon.hilbNormSq at hunit
      have hsq : ‖(Uf : H2Space a).2‖ ^ 2 ≤ 1 := by linarith only [hunit, sq_nonneg ‖(Uf : H2Space a).1‖]
      nlinarith only [hsq, norm_nonneg (Uf : H2Space a).2]
    obtain ⟨hform_u, hform_v⟩ := formNormSq_fast_le D
      (S.heig_pos .fast (by simp [unstableModes])) hChc0 hP1 ha_le_P2 hE_bd hF_bd hμ_bd
      Uf (S.hphi_eig .fast) huf1 hvf1
    have hUf_dom : R10.pairFormDomain D.ha (Uf : H2Space a) := R10.pairFormDomain.of_ouDomain Uf.2
    -- Strip bound on `ouRep (Uf.1), ouRep (Uf.2)` via `CentralSp.norm_ouRep_pow_four_le`
    have hUf_strip : ∀ x ∈ R10.obsStrip P C.M,
        ‖ouRep D.ha (Uf : H2Space a).1 x‖ ≤ K_f * P ∧
        ‖ouRep D.ha (Uf : H2Space a).2 x‖ ≤ K_f * P := by
      intro x hx
      have hη := hx.2
      have hc0 := abs_innerC0_le_two
      have hPx1 : P * |x - 1| ≤ C.M * Real.log P + 2 := by
        have h1 : |P * (x - 1)| ≤ |innerC0 + P * (x - 1)| + |innerC0| := by
          have := abs_sub (innerC0 + P * (x - 1)) innerC0
          simpa [add_sub_cancel_left] using this
        rw [abs_mul, abs_of_pos hP0] at h1
        linarith only [h1, hη, hc0]
      have hnum_le : C.M * Real.log P + 2 ≤ (3 * C.M + 3) * a := by
        nlinarith only [C.hM_pos, hlogP_le, ha1]
      have hx1_small : |x - 1| ≤ 1 / 4 := by
        have ha_sq : a ≤ a ^ 2 := by nlinarith only [ha1]
        have h1 : P * |x - 1| ≤ P / 4 := by nlinarith only [hPx1, hnum_le, hstrip_small, ha_sq, hCM3_pos]
        nlinarith only [h1, hP0]
      have hx_add : |x + 1| ≤ 3 := by
        have h1 := (abs_le.mp hx1_small).1
        have h2 := (abs_le.mp hx1_small).2
        rw [abs_le]; constructor <;> linarith only [h1, h2]
      have hax2 : a * (x ^ 2 - 1) ≤ 1 := by
        have hdiff : |x ^ 2 - 1| = |x - 1| * |x + 1| := by rw [← abs_mul]; congr 1; ring
        have h1 : a * |x ^ 2 - 1| ≤ 1 := by
          rw [hdiff]
          have h2 : P * (a * (|x - 1| * |x + 1|)) ≤ P := by
            have hnn1 : 0 ≤ a * |x + 1| := mul_nonneg ha0.le (abs_nonneg _)
            have hnn2 : 0 ≤ (3 * C.M + 3) * a := mul_nonneg hCM3_pos.le ha0.le
            have hnn3 : 0 ≤ (3 * C.M + 3) * a ^ 2 := mul_nonneg hCM3_pos.le (sq_nonneg a)
            calc P * (a * (|x - 1| * |x + 1|))
                = (P * |x - 1|) * (a * |x + 1|) := by ring
              _ ≤ ((3 * C.M + 3) * a) * (a * 3) :=
                  mul_le_mul (hPx1.trans hnum_le) (mul_le_mul_of_nonneg_left hx_add ha0.le) hnn1 hnn2
              _ = 3 * (3 * C.M + 3) * a ^ 2 := by ring
              _ ≤ P := by linarith only [hstrip_small, hnn3]
          nlinarith only [h2, hP0]
        exact (mul_le_mul_of_nonneg_left (le_abs_self _) ha0.le).trans h1
      have hexp_ax2 : Real.exp (a * x ^ 2) ≤ 3 * P ^ 2 := by
        have h1 : Real.exp (a * x ^ 2) ≤ Real.exp 1 * Real.exp a := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hax2])
        have he1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
        exact h1.trans (mul_le_mul he1 hexp_a_le (Real.exp_pos _).le (by norm_num))
      have h4_bound : ∀ {u : HSpace a}, u ∈ formDomain D.ha → ‖u‖ ≤ 1 →
          formNormSq D.ha u ≤ (4 * C_hc + 2) * P ^ 2 → ‖ouRep D.ha u x‖ ≤ K_f * P := by
        intro u hu hu1' hfu
        have h4 := CentralSp.norm_ouRep_pow_four_le D.ha hu hx.1
        have hu_sq : ‖u‖ ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (norm_nonneg u) hu1' 2; simpa using this
        have hinner : formNormSq D.ha u + a / 2 * ‖u‖ ^ 2 ≤ (4 * C_hc + 3) * P ^ 2 := by
          have ha2 : a / 2 * ‖u‖ ^ 2 ≤ P ^ 2 := by nlinarith only [ha_le_P2, hu_sq, ha0]
          linarith only [hfu, ha2]
        have hnn : 0 ≤ formNormSq D.ha u + a / 2 * ‖u‖ ^ 2 := by
          have hfn : 0 ≤ formNormSq D.ha u :=
            tsum_nonneg fun n : ℕ => show 0 ≤ 2 * a * (n : ℝ) *
              ‖((hermiteBasis D.ha).repr u : ℕ → ℂ) n‖ ^ 2 by positivity
          have ha2n : 0 ≤ a / 2 * ‖u‖ ^ 2 := by positivity
          linarith only [hfn, ha2n]
        have hrhs : 4 * ‖u‖ ^ 2 * (formNormSq D.ha u + a / 2 * ‖u‖ ^ 2) ≤
            4 * (4 * C_hc + 3) * P ^ 2 := by
          calc 4 * ‖u‖ ^ 2 * (formNormSq D.ha u + a / 2 * ‖u‖ ^ 2)
              ≤ 4 * 1 * ((4 * C_hc + 3) * P ^ 2) :=
                mul_le_mul (by linarith only [hu_sq]) hinner hnn (by norm_num)
            _ = 4 * (4 * C_hc + 3) * P ^ 2 := by ring
        have hpow4 : ‖ouRep D.ha u x‖ ^ 4 ≤ (K_f * P) ^ 4 := by
          have hK_le4 : 12 * (4 * C_hc + 3) ≤ K_f ^ 4 := by
            have h1 : 12 * (4 * C_hc + 3) ≤ K_f := by simp only [K_f]; linarith only
            have h2 : K_f ≤ K_f ^ 4 := le_self_pow₀ hKf1 (by norm_num)
            exact h1.trans h2
          have hrhs_nn : 0 ≤ 4 * ‖u‖ ^ 2 * (formNormSq D.ha u + a / 2 * ‖u‖ ^ 2) :=
            mul_nonneg (by positivity) hnn
          calc ‖ouRep D.ha u x‖ ^ 4
              ≤ Real.exp (a * x ^ 2) * (4 * ‖u‖ ^ 2 * (formNormSq D.ha u + a / 2 * ‖u‖ ^ 2)) := h4
            _ ≤ (3 * P ^ 2) * (4 * (4 * C_hc + 3) * P ^ 2) :=
                mul_le_mul hexp_ax2 hrhs hrhs_nn (by positivity)
            _ = (12 * (4 * C_hc + 3)) * P ^ 4 := by ring
            _ ≤ K_f ^ 4 * P ^ 4 := mul_le_mul_of_nonneg_right hK_le4 (by positivity)
            _ = (K_f * P) ^ 4 := (mul_pow K_f P 4).symm
        by_contra hgt
        push Not at hgt
        have hlt4 : (K_f * P) ^ 4 < ‖ouRep D.ha u x‖ ^ 4 :=
          pow_lt_pow_left₀ hgt (mul_nonneg (by linarith only [hKf1]) hP0.le) (by norm_num)
        linarith only [hpow4, hlt4]
      exact ⟨h4_bound hUf_dom.1 huf1 hform_u,
        h4_bound hUf_dom.2 hvf1 (hform_v.trans (by nlinarith only [sq_nonneg P]))⟩
    -- `y0Norm` of `Uf`
    have hUf_se : a ^ (-(1 / 4 : ℝ)) *
        ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (Uf : H2Space a).1‖ ≤ (C_hc + 1) * P := by
      have ha4 : a ^ (-(1 / 4 : ℝ)) ≤ 1 := by
        rw [← Real.rpow_zero a]
        exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
      have hSE_op : ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (Uf : H2Space a).1‖ ≤
          (C_hc + 1) * P := by
        have hb := norm_mult_op_le_of_bound (a := a) D.prof.SE (B := (C_hc + 1) * P)
          (by positivity) (fun x => by
            change |√(D.prof.E x)| ≤ (C_hc + 1) * P
            rw [abs_of_nonneg (Real.sqrt_nonneg _)]
            have hsq : D.prof.E x ≤ ((C_hc + 1) * P) ^ 2 := by
              have h1 := (hE_bd x).2
              have h2 : C_hc ≤ (C_hc + 1) ^ 2 := by nlinarith only [hChc0]
              calc D.prof.E x ≤ C_hc * P ^ 2 := h1
                _ ≤ (C_hc + 1) ^ 2 * P ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg P)
                _ = ((C_hc + 1) * P) ^ 2 := (mul_pow _ _ 2).symm
            exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩) (Uf : H2Space a).1
        exact hb.trans (mul_le_of_le_one_right (by positivity) huf1)
      exact (mul_le_of_le_one_left (norm_nonneg _) ha4).trans hSE_op
    have hUf_y0 : R10.y0Norm D.ha D.prof P C.M (Uf : H2Space a) ≤ (K_f + C_hc + 1) * P := by
      have h := R10.y0Norm_le (ha := D.ha) (Pr := D.prof) (P := P) (M := C.M)
        (B₁ := K_f * P) (B₂ := (C_hc + 1) * P) (by positivity) hUf_strip hUf_se
      linarith only [h]
    -- `|S.pinCoeff .fast| ≤ C_hc * K_f` from `highv4_coefficients_family`
    have hpinF_le : |S.pinCoeff .fast| ≤ C_hc * K_f := by
      have hpin_eq : S.pinCoeff .fast =
          pinRaw wPin P (S.phiV .fast) /
            pinRaw wPin P (fun x => -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2) := by
        unfold FiveModeData'.pinCoeff
        rw [pinX_profW'_eq_asmW' D.ha (Uf : H2Space a)]
        unfold R10.pinX R10.pinRawX R10.pinRawC R10.pinNormDenom
        have hre_int : (∫ x in Ioi (0 : ℝ),
            (wPin (innerC0 + P * (x - 1)) : ℂ) * ouRep D.ha (Uf : H2Space a).2 x) =
            ((∫ x in Ioi (0 : ℝ), wPin (innerC0 + P * (x - 1)) * S.phiV .fast x : ℝ) : ℂ) := by
          calc (∫ x in Ioi (0 : ℝ),
                (wPin (innerC0 + P * (x - 1)) : ℂ) * ouRep D.ha (Uf : H2Space a).2 x)
              = ∫ x in Ioi (0 : ℝ), ((wPin (innerC0 + P * (x - 1)) * S.phiV .fast x : ℝ) : ℂ) := by
                refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
                have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
                have hre : ouRep D.ha (Uf : H2Space a).2 x = (S.phiV .fast x : ℂ) := by
                  unfold FiveModeData'.phiV; rw [abs_of_nonneg hx0]
                  exact Complex.ext rfl (by simp only [Complex.ofReal_im]; exact (S.hphi_real .fast x hx0).2)
                rw [hre]; push_cast; rfl
            _ = ((∫ x in Ioi (0 : ℝ), wPin (innerC0 + P * (x - 1)) * S.phiV .fast x : ℝ) : ℂ) :=
                integral_ofReal
        change ((((∫ η, wPin η * deriv innerTheta η)⁻¹ : ℝ) : ℂ) *
            (∫ x in Ioi (0 : ℝ), (wPin (innerC0 + P * (x - 1)) : ℂ) * ouRep D.ha (Uf : H2Space a).2 x) /
          (pinRaw wPin P (fun x => -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2) : ℂ)).re = _
        rw [hre_int]
        simp only [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
        rfl
      rw [hpin_eq]
      have hbd := hhc_pin_bd (S.phiV .fast) (K_f * P) fun x hx hη => by
        have h1 := (hUf_strip x ⟨hx, hη⟩).2
        unfold FiveModeData'.phiV; rw [abs_of_nonneg hx]
        exact (Complex.abs_re_le_norm _).trans h1
      change |pinRaw wPin P (S.phiV .fast) /
          pinRaw wPin P (fun x => -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2)| ≤
        C_hc * (K_f * P) / P at hbd
      have he : C_hc * (K_f * P) / P = C_hc * K_f := by field_simp [hP0.ne']
      rwa [he] at hbd
    -- `y0Norm` of `refColAt` is `≤ 2 * C_hc * P` from `highv4_coefficients_family`
    have hFa_dom : R10.pairFormDomain D.ha (refColAt ν β a) := R10.pairFormDomain.of_ouDomain S.hFa_dom
    have hFa_y0 : R10.y0Norm D.ha D.prof P C.M (refColAt ν β a) ≤ 2 * C_hc * P := by
      have hFa_st : ∀ x ∈ R10.obsStrip P C.M,
          ‖ouRep D.ha (refColAt ν β a).1 x‖ ≤ C_hc * P ∧
          ‖ouRep D.ha (refColAt ν β a).2 x‖ ≤ C_hc * P := fun x hx => by
        rw [(hFa_rep x hx.1).1, (hFa_rep x hx.1).2, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        unfold refFaU refFaV profF' profW'
        simp only [hx.1, ↓reduceIte]
        exact hhc_Fa_strip x hx.1 hx.2
      have hFa_se' : a ^ (-(1 / 4 : ℝ)) *
          ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (refColAt ν β a).1‖ ≤ C_hc * P := by
        have hse_eq : ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (refColAt ν β a).1‖ =
            √(∫ x in Ioi (0 : ℝ),
              (√(Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x)) *
                -(x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x)) ^ 2 * gw a x) := by
          have hae : (fun x => ‖((D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (refColAt ν β a).1 : ℝ → ℂ) x‖ ^ 2)
              =ᵐ[ouMeasure a] fun x =>
                (√(Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x)) *
                  -(x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x)) ^ 2 := by
            filter_upwards [D.prof.SE.op_ae (refColAt ν β a).1,
              (ouRep_spec D.ha hFa_dom.1).2.1, ae_pos_ouMeasure a] with x h1 h2 hx
            rw [h1, h2, (hFa_rep x hx.le).1, norm_mul, mul_pow]
            change ‖((√(D.prof.E x) : ℝ) : ℂ)‖ ^ 2 * ‖(refFaU ν β x : ℂ)‖ ^ 2 = _
            have hEx : D.prof.E x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
              rw [D.hE_eq]; unfold profE; rw [max_eq_left hx.le]
            have hFx : refFaU ν β x = -(x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
              unfold refFaU profF'; simp only [hx.le, ↓reduceIte]
            rw [hEx, hFx, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              sq_abs, sq_abs, mul_pow]
          have hsq : ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (refColAt ν β a).1‖ ^ 2 =
              ∫ x in Ioi (0 : ℝ),
                (√(Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x)) *
                  -(x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x)) ^ 2 * gw a x := by
            rw [norm_sq_eq_integral, integral_congr_ae hae, integral_ouMeasure a]
            refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
            have he : ouW a x = gw a x := by unfold ouW gw; congr 1; ring
            rw [he, smul_eq_mul, mul_comm]
          rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
        rw [hse_eq]; exact hhc_Fa_se
      have h := R10.y0Norm_le (ha := D.ha) (Pr := D.prof) (P := P) (M := C.M)
        (B₁ := C_hc * P) (B₂ := C_hc * P) (by positivity) hFa_st hFa_se'
      linarith only [h]
    -- Combine via triangle inequality on `S.chiX2 .fast`
    have hχF_dom : R10.pairFormDomain D.ha (S.chiX2 .fast) :=
      hUf_dom.sub (hFa_dom.smul _)
    have hy0F_eq : y0FnNorm a P C.M (profEvalE ν β) (S.chiU .fast) (S.chiV .fast) =
        R10.y0Norm D.ha D.prof P C.M (S.chiX2 .fast) :=
      y0FnNorm_eq_R10_y0Norm D hχF_dom (ouRep_chiX2_eq S .fast hFa_rep)
    have hpinF_real : R10.pinX D.ha wPin P (profW' ν β) (Uf : H2Space a) = (S.pinCoeff .fast : ℂ) :=
      Complex.ext rfl (by
        simp only [Complex.ofReal_im]
        exact pinX_im_eq_zero_of_real D.ha wPin P (profW' ν β) fun t ht => (S.hphi_real .fast t ht).2)
    have hχF_sub : S.chiX2 .fast = (Uf : H2Space a) - (S.pinCoeff .fast : ℂ) • refColAt ν β a := by
      unfold FiveModeData'.chiX2 R10.pinProj; rw [hpinF_real]
    have htri : R10.y0Norm D.ha D.prof P C.M (S.chiX2 .fast) ≤
        (K_f + C_hc + 1 + 2 * C_hc ^ 2 * K_f) * P := by
      rw [hχF_sub]
      have h1 := R10.y0Norm_sub_le (Pr := D.prof) (P := P) (M := C.M) hP0 hUf_dom
        (hFa_dom.smul (S.pinCoeff .fast : ℂ))
      have h2 := R10.y0Norm_smul_le (Pr := D.prof) (P := P) (M := C.M) hP0 (S.pinCoeff .fast : ℂ) hFa_dom
      rw [Complex.norm_real, Real.norm_eq_abs] at h2
      have h3 : |S.pinCoeff .fast| * R10.y0Norm D.ha D.prof P C.M (refColAt ν β a) ≤
          (C_hc * K_f) * (2 * C_hc * P) :=
        mul_le_mul hpinF_le hFa_y0 (R10.y0Norm_nonneg D.ha D.prof P C.M _) (by positivity)
      linarith only [h1, h2, h3, hUf_y0]
    have hCfast_le : C_fast ≤ Ncent.eval a := by
      have h1 : N_fast.eval a ≤ Ncent.eval a :=
        (Np1.maxPoly N_pin).eval_le_maxPoly_right N_fast ha0.le
      rwa [PosPoly.eval_const] at h1
    rw [hy0F_eq]
    calc 8 * R10.y0Norm D.ha D.prof P C.M (S.chiX2 .fast)
        ≤ 8 * ((K_f + C_hc + 1 + 2 * C_hc ^ 2 * K_f) * P) := by linarith only [htri]
      _ ≤ C_fast * P := by simp only [C_fast]; nlinarith only [hP0]
      _ ≤ Ncent.eval a * P := mul_le_mul_of_nonneg_right hCfast_le hP0.le
  exact ⟨ha1, ha_le_3logβ, hμ0, hμ_bound, hβ_le_P, hP2, hcen_bd, hfast_bd⟩

/-- `ProfileMainsecBounds'` holds unconditionally for `canonPF'` for every `C : CutsData`. -/
theorem canonPF'_profileMainsecBounds' {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) (C : CutsData) :
    ProfileMainsecBounds' (canonPF' hL1 hL2 hwPin) C :=
  canonPF'_isMainsecBound' hL1 hL2 hwPin C

/-- Conditional transfer of `IsMainsecBound` and `ProfileMainsecBounds` to
`canonPF_of_framePin_ne_zero`. -/
theorem canonPF_isMainsecBound {ν β₁ : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) (C : CutsData) (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0) :
    ∃ (Ncent : PosPoly) (βcent : ℝ),
      IsMainsecBound (canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin) C Ncent βcent := by
  obtain ⟨Ncent, βcent, h⟩ := canonPF'_isMainsecBound' hL1 hL2 hwPin C
  exact ⟨Ncent.smulPos 2 two_pos, max β₁ βcent, h.toIsMainsecBound hβ₁ hpin⟩

theorem canonPF_profileMainsecBounds {ν β₁ : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) (C : CutsData) (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0) :
    ProfileMainsecBounds (canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin) C :=
  (canonPF'_profileMainsecBounds' hL1 hL2 hwPin C).toProfileMainsecBounds hβ₁ hpin

end MainsecBoundsSection

/-! ### Section 5: Combined Hypothesis Bundle for `canonPF'` and `canonPF_of_framePin_ne_zero` -/

section CombinedHyp

/-- **Complete standing-hypothesis package for `canonPF'`** (`(H1)–(H9)`, `(Q)` for all 5 modes,
`(Q')`, and `ProfileMainsecBounds'` / `IsMainsecBound'`). -/
theorem canonPF'_satisfies_hyp {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) (C : CutsData) :
    let PF := canonPF' hL1 hL2 hwPin
    (∃ (Np : PosPoly) (ch Cf cf ηh βstar : ℝ),
      0 < ch ∧ 0 < Cf ∧ 0 < cf ∧ canonBetaMin ν ≤ βstar ∧
      ∀ β (hβ : canonBetaMin ν ≤ β), βstar ≤ β →
        ProfileHypH1_H9 ν β C Np ch Cf cf ηh ∧
        (∀ j : ModeIdx, QualHypQ_prime (PF.five β hβ) j) ∧
        QualHypQ' (PF.coupled β hβ)) ∧
    ProfileMainsecBounds' PF C := by
  obtain ⟨hν1, hν2, _⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  obtain ⟨Np, ch, Cf, cf, ηh, βH, hch, hCf, hcf, _, hH⟩ := canonPF'_profileHypH1_H9 C
  obtain ⟨βQ, hβQ, hQ⟩ := canonPF'_qualHypQ hL1 hL2 hwPin
  obtain ⟨βQ', hβQ', hQ'⟩ := canonPF'_qualHypQ' hL1 hL2 hwPin
  refine ⟨⟨Np, ch, Cf, cf, ηh, max (max (canonBetaMin ν) βH) (max βQ βQ'), hch, hCf, hcf,
    le_trans (le_max_left _ _) (le_max_left _ _), fun β hβ hβs => ?_⟩,
    canonPF'_profileMainsecBounds' hL1 hL2 hwPin C⟩
  exact ⟨hH ν ⟨hν1, hν2.le⟩ β (le_trans (le_max_left _ _) hβs),
    hQ β hβ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hβs)),
    hQ' β hβ (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβs))⟩

/-- **Complete standing-hypothesis package for `canonPF_of_framePin_ne_zero`** (transferring
`(H1)–(H9)`, `(Q)` for all 5 modes, `(Q')`, and `ProfileMainsecBounds` to `DynStmt2.ProfileFamily`). -/
theorem canonPF_satisfies_hyp_of_framePin_ne_zero {ν β₁ : ℝ}
    (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) (C : CutsData) (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0) :
    let PF := canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin
    (∃ (Np : PosPoly) (ch Cf cf ηh βstar : ℝ),
      0 < ch ∧ 0 < Cf ∧ 0 < cf ∧ β₁ ≤ βstar ∧
      ∀ β (hβ : β₁ ≤ β), βstar ≤ β →
        ProfileHypH1_H9 ν β C Np ch Cf cf ηh ∧
        (∀ j : ModeIdx, QualHypQ (PF.five β hβ) j) ∧
        QualHypQ' (PF.coupled β hβ)) ∧
    ProfileMainsecBounds PF C := by
  obtain ⟨⟨Np, ch, Cf, cf, ηh, βH, hch, hCf, hcf, _, hAll⟩, hMain⟩ :=
    canonPF'_satisfies_hyp hL1 hL2 hwPin C
  refine ⟨⟨Np, ch, Cf, cf, ηh, max β₁ βH, hch, hCf, hcf, le_max_left _ _, fun β hβ hβs => ?_⟩,
    hMain.toProfileMainsecBounds hβ₁ hpin⟩
  obtain ⟨hH, hQ, hQ'⟩ := hAll β (hβ₁.trans hβ) (le_trans (le_max_right _ _) hβs)
  exact ⟨hH, fun j => (hQ j).toQualHypQ (hpin β hβ).1 (hpin β hβ).2, hQ'⟩

end CombinedHyp

end ThermoBlowup.Dyn.PF
