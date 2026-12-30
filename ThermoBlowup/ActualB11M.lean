import ThermoBlowup.ActualB11
import ThermoBlowup.DirectHypM
import ThermoBlowup.ActualB4M
import ThermoBlowup.ActualB5M
import ThermoBlowup.ActualB6M
import ThermoBlowup.ActualB7M
import ThermoBlowup.ActualB8M
import ThermoBlowup.ActualB9M
import ThermoBlowup.ActualB10M
/-
Copyright (c) 2026. All rights reserved.

Theorem `directv4:thm:B` for the actual amplitude row, part 11: the arithmetic of the closing of
Lemma `directv4:lem:strip` (with Lemma `directv4:lem:alpha`).

The closing is the linear system, for `Σ = sup_I(|ς| + |ς_η|)`, `T = R̃ + |ς(Z)| + |ς_η(Z)|`
and `|α|`:
`Σ ≤ 2|α| + 2κT`, `|α| ≤ α₁Σ + 8κT + β₁X + γ₁S`, `T ≤ α₂Σ + α₃|α| + α₄T + β₂X + γ₂S`,
with `κ = K(1 + Z²)`. If `α₁ ≤ ¼`, `36κα₂ + 17κα₃ + α₄ ≤ ½` and `4α₂ + 2α₃ ≤ 1`, then
`Σ ≤ (72κ + 4)((β₁ + β₂)X + (γ₁ + γ₂)S)` (`strip_close_arithM`).

The coefficients of the actual row are the explicit functions `clα₁M Mc`, …, `clγ₂M Mc` below;
`alpha_massage` and `T_massage` turn the outputs of `actual_alphaM` and of Steps 1–5 into the
two last inequalities.
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {Mc : ℝ}

/-! (General strip width `Mc`: the cut `Z = Mc log P`.)
 ### The coefficients -/

/-- `ρ = 575νPe^{-(Z-20)/50}`. -/
noncomputable def clRhoM (Mc : ℝ) (ν P : ℝ) : ℝ := 575 * ν * P * exp (-((Mc * log P - 20) / 50))
/-- `ρ' = 575e^{-(Z-20)/50}`. -/
noncomputable def clRho'M (Mc : ℝ) (P : ℝ) : ℝ := 575 * exp (-((Mc * log P - 20) / 50))
/-- The coefficient of `S` in `K_h`. -/
noncomputable def clKhSM (Mc : ℝ) (a ν P : ℝ) : ℝ :=
  4 / (1 / 400 * P ^ 2) * ((3 * ν⁻¹ * (ν⁻¹ - 1) / 16 + ν⁻¹ * 3) * a ^ 2 +
    ν⁻¹ * (ν⁻¹ - 1) * a * (18 * ν⁻¹ * clRhoM Mc ν P + 6 * ν⁻¹ * clTau P / (2 * a)))
/-- The coefficient of `Σ` in `K_h`. -/
noncomputable def clKhGM (Mc : ℝ) (a ν P : ℝ) : ℝ :=
  4 / (1 / 400 * P ^ 2) * (ν⁻¹ * (ν⁻¹ - 1) * a * (clRhoM Mc ν P + clTau P / (2 * a)))
/-- `e₁ = e^{1/40}e^{-(Z-20)/40}`. -/
noncomputable def clE1M (Mc : ℝ) (P : ℝ) : ℝ := exp (1 / 40) * exp (-(1 / 40) * (Mc * log P - 20))
/-- `e₂ = e^{1/40}e^{-(c₀+P-Z)/40}`. -/
noncomputable def clE2M (Mc : ℝ) (P : ℝ) : ℝ :=
  exp (1 / 40) * exp (-(1 / 40) * ((innerC0 + P) - Mc * log P))
/-- The bound on `|p̃ - q(1-ϑ)|`. -/
noncomputable def clPcM (Mc : ℝ) (a P Cq : ℝ) : ℝ :=
  5 * a ^ 2 / P ^ 2 + Cq * a ^ 6 / P * (1 + Mc * log P) *
    (2 + (6 + |innerC0| + Mc * log P) + Cq * a ^ 6 / P * (1 + Mc * log P))
/-- `s̃ = (Z + |c₀|)/P`. -/
noncomputable def clStM (Mc : ℝ) (P : ℝ) : ℝ := (Mc * log P + |innerC0|) / P
/-- `κ = K(1 + Z²)`. -/
noncomputable def clKapM (Mc : ℝ) (P K : ℝ) : ℝ := K * (1 + (Mc * log P) ^ 2)
noncomputable def clα₁M (Mc : ℝ) (a ν P : ℝ) : ℝ :=
  24 * a * clStM Mc P + 4 * clRho'M Mc P * (1 + 243 * clKhGM Mc a ν P) +
    960 * clTau P * clM4 * (1 + clKhGM Mc a ν P)
noncomputable def clγ₁M (Mc : ℝ) (a ν P : ℝ) : ℝ :=
  4 * clRho'M Mc P * 243 * clKhSM Mc a ν P + 960 * clTau P * clM4 * clKhSM Mc a ν P
noncomputable def clα₂M (Mc : ℝ) (a ν P Cq : ℝ) : ℝ :=
  12403 * (4 * a / P ^ 2 * (6 * ν * P + clRhoM Mc ν P + clTau P / (2 * a))) +
    (2 * a / P + clPcM Mc a P Cq) + 31 * clE2M Mc P * (1 + 243 * clKhGM Mc a ν P)
noncomputable def clα₃M (Mc : ℝ) (P : ℝ) : ℝ := 31 * clE1M Mc P
noncomputable def clα₄M (Mc : ℝ) (P K : ℝ) : ℝ := 31 * clE1M Mc P * (401 * K)
noncomputable def clγ₂M (Mc : ℝ) (a ν P lam : ℝ) : ℝ :=
  12403 * (4 * a / P ^ 2 * (3 * |lam| / a + 18 * ν⁻¹ * clRhoM Mc ν P +
    6 * ν⁻¹ * clTau P / (2 * a)) + 162 * a ^ 2 / P ^ 2) +
    31 * clE2M Mc P * 243 * clKhSM Mc a ν P

/-! ### The arithmetic -/
/-- **The closing absorption** of Lemma `directv4:lem:strip` with Lemma `directv4:lem:alpha`. -/
theorem strip_close_arithM {Sg T A S X κ α₁ α₂ α₃ α₄ β₁ β₂ γ₁ γ₂ : ℝ}
    (hSg : 0 ≤ Sg) (hT : 0 ≤ T) (hA : 0 ≤ A) (hS : 0 ≤ S) (hX : 0 ≤ X) (hκ : 0 ≤ κ)
    (hα₁0 : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα₃ : 0 ≤ α₃) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (h1 : Sg ≤ 2 * A + 2 * κ * T) (h2 : A ≤ α₁ * Sg + 8 * κ * T + β₁ * X + γ₁ * S)
    (h3 : T ≤ α₂ * Sg + α₃ * A + α₄ * T + β₂ * X + γ₂ * S)
    (hα₁ : α₁ ≤ 1 / 4) (hθ : 36 * κ * α₂ + 17 * κ * α₃ + α₄ ≤ 1 / 2)
    (hα23 : 4 * α₂ + 2 * α₃ ≤ 1) :
    T ≤ 2 * ((β₁ + β₂) * X + (γ₁ + γ₂) * S) ∧
      Sg ≤ (72 * κ + 4) * ((β₁ + β₂) * X + (γ₁ + γ₂) * S) ∧
      A ≤ (34 * κ + 2) * ((β₁ + β₂) * X + (γ₁ + γ₂) * S) := by
  have hκT : 0 ≤ κ * T := mul_nonneg hκ hT
  have hβX : 0 ≤ β₁ * X := mul_nonneg hβ₁ hX
  have hγS : 0 ≤ γ₁ * S := mul_nonneg hγ₁ hS
  -- `Σ ≤ 36κT + 4β₁X + 4γ₁S`
  have i1 : α₁ * Sg ≤ Sg / 4 := by nlinarith
  have hSg' : Sg ≤ 36 * κ * T + 4 * β₁ * X + 4 * γ₁ * S := by linarith
  -- `|α| ≤ 17κT + 2β₁X + 2γ₁S`
  have i2 : α₁ * Sg ≤ α₁ * (36 * κ * T + 4 * β₁ * X + 4 * γ₁ * S) :=
    mul_le_mul_of_nonneg_left hSg' hα₁0
  have i3 : α₁ * (36 * κ * T + 4 * β₁ * X + 4 * γ₁ * S) ≤
      1 / 4 * (36 * κ * T + 4 * β₁ * X + 4 * γ₁ * S) :=
    mul_le_mul_of_nonneg_right hα₁ (by positivity)
  have hA' : A ≤ 17 * κ * T + 2 * β₁ * X + 2 * γ₁ * S := by linarith
  -- `T ≤ ½T + (β₁X + γ₁S) + β₂X + γ₂S`
  have j1 : α₂ * Sg ≤ α₂ * (36 * κ * T + 4 * β₁ * X + 4 * γ₁ * S) :=
    mul_le_mul_of_nonneg_left hSg' hα₂
  have j2 : α₃ * A ≤ α₃ * (17 * κ * T + 2 * β₁ * X + 2 * γ₁ * S) :=
    mul_le_mul_of_nonneg_left hA' hα₃
  have j3 : (36 * κ * α₂ + 17 * κ * α₃ + α₄) * T ≤ 1 / 2 * T := mul_le_mul_of_nonneg_right hθ hT
  have j4 : (4 * α₂ + 2 * α₃) * (β₁ * X + γ₁ * S) ≤ 1 * (β₁ * X + γ₁ * S) :=
    mul_le_mul_of_nonneg_right hα23 (by positivity)
  have hT' : T ≤ 2 * ((β₁ + β₂) * X + (γ₁ + γ₂) * S) := by nlinarith
  have hQ : β₁ * X + γ₁ * S ≤ (β₁ + β₂) * X + (γ₁ + γ₂) * S := by nlinarith
  have k1 : κ * T ≤ κ * (2 * ((β₁ + β₂) * X + (γ₁ + γ₂) * S)) := mul_le_mul_of_nonneg_left hT' hκ
  refine ⟨hT', ?_, ?_⟩
  · nlinarith
  · nlinarith

end ThermoBlowup
