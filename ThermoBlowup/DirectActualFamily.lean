/-
Copyright (c) 2026. All rights reserved.

# Corollary `directv4:actual`, as stated, for the constructed family

`weak_burning_family` (`ActualW9.lean`) bounds the burning input of the actual weak row
(real unit eigenvector, dual row with `ψ_s(φ_s) = 1`), and `amp_burning_family` (`ActualB29.lean`)
bounds the burning input of every actual amplitude row with polynomial row norm and
`|λ_amp| ≤ K(a + 1)²¹μ`; `amp_F0_family` (`AmpF0.lean`) supplies such a row in the amplitude
normalization of Theorem `ampv4:theorem`. With `C_r^*ψ = √E(-ψ_u + Lψ_v)`, `L = ν⁻¹`, the two
integrals below are `‖C_r^*ψ_s‖²_{L²(m)}` and `‖C_r^*ψ_amp‖²_{L²(m)}`.
-/
import ThermoBlowup.ActualW9
import ThermoBlowup.AmpF0

open Real Set MeasureTheory Filter

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- **Corollary `directv4:actual`, as stated, for the constructed family.** For fixed
`ν ∈ [1/2, 1)` and all large `β`: the actual weak row (`WeakRowData`: real eigenvector of unit norm,
dual row `ψ_s(φ_s) = 1`) and the actual amplitude row (`AmpRowData`: real eigenvector with
`φ_amp,u(0) = 1`, dual row `ψ_amp(φ_amp) = 1`) satisfy
`‖C_r^*ψ_s‖² = ∫_0^∞ mE(-ψ_{s,u} + ν⁻¹ψ_{s,v})² ≤ K₁(a + 1)^{k₁}/P_*²` and
`‖C_r^*ψ_amp‖² ≤ K₂(a + 1)^{k₂}μ²`. -/
theorem directv4_actual_family (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ K₁ K₂ : ℝ, ∃ k₁ k₂ : ℕ, ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P Q : CoupledProfile) (lamS lamA : ℝ)
        (φs φa : (ouDomain ha).prod (ouDomain ha))
        (ψs ψa : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (us vs ua va : ouDomain ha),
        WeakRowData K K' ν N₀ β hν1 hν2 ha P lamS φs ψs us vs ∧
        AmpRowData K K' ν N₀ β hν1 hν2 ha Q lamA φa ψa ua va ∧
        IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * P.E x *
          (-(ouRep ha (us : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
            ν⁻¹ * (ouRep ha (vs : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2)
          (Ioi 0) ∧
        ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * P.E x *
          (-(ouRep ha (us : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
            ν⁻¹ * (ouRep ha (vs : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2 ≤
          K₁ * ((mZero K K' β ν).2.2.2.1 + 1) ^ k₁ / Pstar (mZero K K' β ν).2.2.2.1 ^ 2 ∧
        IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * Q.E x *
          (-(ouRep ha (ua : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
            ν⁻¹ * (ouRep ha (va : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2)
          (Ioi 0) ∧
        ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * Q.E x *
          (-(ouRep ha (ua : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
            ν⁻¹ * (ouRep ha (va : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2 ≤
          K₂ * ((mZero K K' β ν).2.2.2.1 + 1) ^ k₂ * famMu K K' ν β ^ 2 := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨Kw, -, K₁, k₁, β₁, hW⟩ := weak_burning_family hF hν1 hν2 hN₀
  obtain ⟨KN, -, β₂, hA⟩ := amp_F0_family hF hν1 hν2 hN₀ (ε := 1) one_pos
  obtain ⟨K₂, k₂, β₃, hB⟩ := amp_burning_family hF (N₀ := N₀) hν1 hν2 3 KN
  refine ⟨K₁, K₂, k₁, k₂, max (max β₁ β₂) β₃, fun β hβ => ?_⟩
  have hβ1 : β₁ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβ2 : β₂ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ3 : β₃ ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨ha, P, lamS, φs, ψs, us, vs, hWD, -, -, hWi, hWb⟩ := hW β hβ1
  obtain ⟨ha', Q, lamA, φa, ψa, ua, va, hAD, hψn, hlam, hlam0, -⟩ := hA β hβ2
  -- `|λ_amp| ≤ 3(a + 1)²¹μ`
  set μ := famMu K K' ν β with hμdef
  have hνinv : 1 < ν⁻¹ := (one_lt_inv₀ hν0).2 hν2
  have hνinv2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
  have hμ0 : 0 < μ := by
    by_contra hneg
    push Not at hneg
    have h1 : lamA / μ ≤ 0 := div_nonpos_of_nonneg_of_nonpos hlam0.le hneg
    have h2 := (abs_le.mp hlam).1
    linarith
  have hlamμ : |lamA| ≤ 3 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * μ := by
    have h1 := (abs_le.mp hlam).2
    have h2 : lamA / μ ≤ 3 := by linarith
    have h3 : lamA ≤ 3 * μ := by rwa [div_le_iff₀ hμ0] at h2
    have ha1 : (1 : ℝ) ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 :=
      one_le_pow₀ (by linarith [ha])
    rw [abs_of_pos hlam0]
    nlinarith
  obtain ⟨hBi, hBb⟩ := hB β hβ3 ha Q lamA φa ψa ua va hAD hψn hlamμ
  exact ⟨ha, P, Q, lamS, lamA, φs, φa, ψs, ψa, us, vs, ua, va, hWD, hAD, hWi, hWb, hBi, hBb⟩

end ThermoBlowup
