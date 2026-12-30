/-
Copyright (c) 2026. All rights reserved.

Theorem `directv4:thm:B` for the actual amplitude row, part 11: the arithmetic of the closing of
Lemma `directv4:lem:strip` (with Lemma `directv4:lem:alpha`).

The closing is the linear system, for `Σ = sup_I(|ς| + |ς_η|)`, `T = R̃ + |ς(Z)| + |ς_η(Z)|`
and `|α|`:
`Σ ≤ 2|α| + 2κT`, `|α| ≤ α₁Σ + 8κT + β₁X + γ₁S`, `T ≤ α₂Σ + α₃|α| + α₄T + β₂X + γ₂S`,
with `κ = K(1 + Z²)`. If `α₁ ≤ ¼`, `36κα₂ + 17κα₃ + α₄ ≤ ½` and `4α₂ + 2α₃ ≤ 1`, then
`Σ ≤ (72κ + 4)((β₁ + β₂)X + (γ₁ + γ₂)S)` (`strip_close_arith`).

The coefficients of the actual row are the explicit functions `clα₁`, …, `clγ₂` below;
`alpha_massage` and `T_massage` turn the outputs of `actual_alpha` and of Steps 1–5 into the
two last inequalities.
-/
import ThermoBlowup.ActualB10

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-! ### The coefficients -/

/-- `ρ = 575νPe^{-(Z-20)/50}`. -/
noncomputable def clRho (ν P : ℝ) : ℝ := 575 * ν * P * exp (-((100 * log P - 20) / 50))
/-- `ρ' = 575e^{-(Z-20)/50}`. -/
noncomputable def clRho' (P : ℝ) : ℝ := 575 * exp (-((100 * log P - 20) / 50))
/-- `τ = e^{-P/50}`. -/
noncomputable def clTau (P : ℝ) : ℝ := exp (-(P / 50))
/-- The coefficient of `S` in `K_h`. -/
noncomputable def clKhS (a ν P : ℝ) : ℝ :=
  4 / (1 / 400 * P ^ 2) * ((3 * ν⁻¹ * (ν⁻¹ - 1) / 16 + ν⁻¹ * 3) * a ^ 2 +
    ν⁻¹ * (ν⁻¹ - 1) * a * (18 * ν⁻¹ * clRho ν P + 6 * ν⁻¹ * clTau P / (2 * a)))
/-- The coefficient of `Σ` in `K_h`. -/
noncomputable def clKhG (a ν P : ℝ) : ℝ :=
  4 / (1 / 400 * P ^ 2) * (ν⁻¹ * (ν⁻¹ - 1) * a * (clRho ν P + clTau P / (2 * a)))
/-- `e₁ = e^{1/40}e^{-(Z-20)/40}`. -/
noncomputable def clE1 (P : ℝ) : ℝ := exp (1 / 40) * exp (-(1 / 40) * (100 * log P - 20))
/-- `e₂ = e^{1/40}e^{-(c₀+P-Z)/40}`. -/
noncomputable def clE2 (P : ℝ) : ℝ :=
  exp (1 / 40) * exp (-(1 / 40) * ((innerC0 + P) - 100 * log P))
/-- The bound on `|p̃ - q(1-ϑ)|`. -/
noncomputable def clPc (a P Cq : ℝ) : ℝ :=
  5 * a ^ 2 / P ^ 2 + Cq * a ^ 6 / P * (1 + 100 * log P) *
    (2 + (6 + |innerC0| + 100 * log P) + Cq * a ^ 6 / P * (1 + 100 * log P))
/-- `s̃ = (Z + |c₀|)/P`. -/
noncomputable def clSt (P : ℝ) : ℝ := (100 * log P + |innerC0|) / P
/-- `M₄ = ∫_0^∞ (1 + x)⁴e^{-x²/2}`. -/
noncomputable def clM4 : ℝ := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x
/-- `κ = K(1 + Z²)`. -/
noncomputable def clKap (P K : ℝ) : ℝ := K * (1 + (100 * log P) ^ 2)
noncomputable def clα₁ (a ν P : ℝ) : ℝ :=
  24 * a * clSt P + 4 * clRho' P * (1 + 243 * clKhG a ν P) +
    960 * clTau P * clM4 * (1 + clKhG a ν P)
noncomputable def clγ₁ (a ν P : ℝ) : ℝ :=
  4 * clRho' P * 243 * clKhS a ν P + 960 * clTau P * clM4 * clKhS a ν P
noncomputable def clα₂ (a ν P Cq : ℝ) : ℝ :=
  12403 * (4 * a / P ^ 2 * (6 * ν * P + clRho ν P + clTau P / (2 * a))) +
    (2 * a / P + clPc a P Cq) + 31 * clE2 P * (1 + 243 * clKhG a ν P)
noncomputable def clα₃ (P : ℝ) : ℝ := 31 * clE1 P
noncomputable def clα₄ (P K : ℝ) : ℝ := 31 * clE1 P * (401 * K)
noncomputable def clβ₂ (a ν P : ℝ) : ℝ := 12403 * (8 * a * ν / P)
noncomputable def clγ₂ (a ν P lam : ℝ) : ℝ :=
  12403 * (4 * a / P ^ 2 * (3 * |lam| / a + 18 * ν⁻¹ * clRho ν P +
    6 * ν⁻¹ * clTau P / (2 * a)) + 162 * a ^ 2 / P ^ 2) +
    31 * clE2 P * 243 * clKhS a ν P

lemma clM4_nonneg : 0 ≤ clM4 :=
  setIntegral_nonneg measurableSet_Ioi fun x hx => by
    have := gw_pos 1 x
    have : 0 ≤ 1 + x := by linarith [mem_Ioi.mp hx]
    positivity

/-! ### The arithmetic -/

/-- **The closing absorption** of Lemma `directv4:lem:strip` with Lemma `directv4:lem:alpha`. -/
theorem strip_close_arith {Sg T A S X κ α₁ α₂ α₃ α₄ β₁ β₂ γ₁ γ₂ : ℝ}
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

/-- **The alpha bound in the form of the closing**: from the output of `actual_alpha`. -/
lemma alpha_massage {A a sT Sg Z K₁ T X0 m1 Ap Kh ν P e tau M khS khG S : ℝ}
    (hA : A ≤ 4 * (3 * a * sT * (2 * Sg) + 2 * (1 + Z ^ 2) * K₁ * T) +
      4 * (X0 + (m1 * (Ap + 3 ^ 5 * Kh) * (575 * ν * P * e) + tau * (Ap + Kh) * M)) /
        (ν * P * m1))
    (hm1 : 0 < m1) (hνP : 0 < ν * P) (hN : 1 / 240 ≤ ν * P * m1) (he : 0 ≤ e)
    (htau : 0 ≤ tau) (hM : 0 ≤ M) (hAp0 : 0 ≤ Ap) (hKh0 : 0 ≤ Kh)
    (hAp : Ap ≤ Sg) (hKh : Kh ≤ khS * S + khG * Sg) :
    A ≤ (24 * a * sT + 4 * (575 * e) * (1 + 243 * khG) + 960 * tau * M * (1 + khG)) * Sg +
      8 * (K₁ * (1 + Z ^ 2)) * T + 4 * (X0 / (ν * P * m1)) +
      (4 * (575 * e) * 243 * khS + 960 * tau * M * khS) * S := by
  have hD : 0 < ν * P * m1 := by linarith
  have hν0 : ν ≠ 0 := left_ne_zero_of_mul hνP.ne'
  have hP0 : P ≠ 0 := right_ne_zero_of_mul hνP.ne'
  have e1 : 4 * (X0 + (m1 * (Ap + 3 ^ 5 * Kh) * (575 * ν * P * e) + tau * (Ap + Kh) * M)) /
      (ν * P * m1) = 4 * (X0 / (ν * P * m1)) + 4 * (575 * e) * (Ap + 243 * Kh) +
        4 * (tau * (Ap + Kh) * M) / (ν * P * m1) := by
    field_simp
    ring
  have hinv : 1 / (ν * P * m1) ≤ 240 := by
    rw [div_le_iff₀ hD]; linarith
  have e2 : 4 * (tau * (Ap + Kh) * M) / (ν * P * m1) ≤ 960 * tau * M * (Ap + Kh) := by
    have h0 : 0 ≤ 4 * (tau * (Ap + Kh) * M) := by positivity
    calc 4 * (tau * (Ap + Kh) * M) / (ν * P * m1) =
          4 * (tau * (Ap + Kh) * M) * (1 / (ν * P * m1)) := by ring
      _ ≤ 4 * (tau * (Ap + Kh) * M) * 240 := mul_le_mul_of_nonneg_left hinv h0
      _ = 960 * tau * M * (Ap + Kh) := by ring
  have hc1 : 0 ≤ 4 * (575 * e) := by positivity
  have hc2 : 0 ≤ 960 * tau * M := by positivity
  have f1 : 4 * (575 * e) * (Ap + 243 * Kh) ≤ 4 * (575 * e) * (Sg + 243 * (khS * S + khG * Sg)) :=
    mul_le_mul_of_nonneg_left (by linarith) hc1
  have f2 : 960 * tau * M * (Ap + Kh) ≤ 960 * tau * M * (Sg + (khS * S + khG * Sg)) :=
    mul_le_mul_of_nonneg_left (by linarith) hc2
  have e3 : 4 * (3 * a * sT * (2 * Sg) + 2 * (1 + Z ^ 2) * K₁ * T) =
      24 * a * sT * Sg + 8 * (K₁ * (1 + Z ^ 2)) * T := by ring
  rw [e1, e3] at hA
  have e4 : (24 * a * sT + 4 * (575 * e) * (1 + 243 * khG) + 960 * tau * M * (1 + khG)) * Sg +
      8 * (K₁ * (1 + Z ^ 2)) * T + 4 * (X0 / (ν * P * m1)) +
      (4 * (575 * e) * 243 * khS + 960 * tau * M * khS) * S =
      24 * a * sT * Sg + 8 * (K₁ * (1 + Z ^ 2)) * T + 4 * (X0 / (ν * P * m1)) +
      4 * (575 * e) * (Sg + 243 * (khS * S + khG * Sg)) +
      960 * tau * M * (Sg + (khS * S + khG * Sg)) := by ring
  rw [e4]
  linarith

/-- **The bound on `T` in the form of the closing**: from Steps 2–5. -/
lemma T_massage {T Fb a P pc Sg sZ sZ' e0 x1 x2 s20 s2 A K Ap Kh khS khG S X0 m1 ν lam
      rho tau L V Φ : ℝ}
    (hT : T = Fb + (2 * a / P + pc) * Sg + sZ + sZ')
    (hE : sZ + sZ' ≤ (5 + 2 * 13) * (e0 * (s20 * x1 + s2 * x2) + Fb / (1 / 400)) + 2 * Fb)
    (hs20 : s20 ≤ A + K * (1 + 20 ^ 2) * T) (hs2 : s2 ≤ Ap + 3 ^ 5 * Kh)
    (hAp : Ap ≤ Sg) (hKh : Kh ≤ khS * S + khG * Sg)
    (hFb : Fb = (4 * a * V + 162 * a ^ 2 * S) / P ^ 2)
    (hV : V = 2 * X0 / m1 + 6 * ν * P * Sg + 3 * |lam| * S / a + Φ)
    (hΦ : Φ = (Ap + 18 * L * S) * rho + (Ap + 6 * L * S) * tau / (2 * a))
    (ha : 0 < a) (hP : 0 < P) (hm1 : 0 < m1) (hν : 0 < ν) (he0 : 0 ≤ e0) (hx1 : 0 ≤ x1)
    (hx2 : 0 ≤ x2) (hrho : 0 ≤ rho) (htau : 0 ≤ tau) (hL : 0 ≤ L) (hS : 0 ≤ S) (hSg : 0 ≤ Sg)
    (hAp0 : 0 ≤ Ap) (hs200 : 0 ≤ s20) (hs20' : 0 ≤ s2) (hK : 0 ≤ K) (hKh0 : 0 ≤ Kh) :
    T ≤ (12403 * (4 * a / P ^ 2 * (6 * ν * P + rho + tau / (2 * a))) + (2 * a / P + pc) +
        31 * (e0 * x2) * (1 + 243 * khG)) * Sg + 31 * (e0 * x1) * A +
      31 * (e0 * x1) * (401 * K) * T + 12403 * (8 * a * ν / P) * (X0 / (ν * P * m1)) +
      (12403 * (4 * a / P ^ 2 * (3 * |lam| / a + 18 * L * rho + 6 * L * tau / (2 * a)) +
        162 * a ^ 2 / P ^ 2) + 31 * (e0 * x2) * 243 * khS) * S := by
  have hc1 : 0 ≤ e0 * x1 := mul_nonneg he0 hx1
  have hc2 : 0 ≤ e0 * x2 := mul_nonneg he0 hx2
  -- `Φ ≤ (ρ + τ/(2a))Σ + (18Lρ + 6Lτ/(2a))S`
  have hΦ' : Φ ≤ (rho + tau / (2 * a)) * Sg + (18 * L * rho + 6 * L * tau / (2 * a)) * S := by
    rw [hΦ]
    have i1 : Ap * rho ≤ Sg * rho := mul_le_mul_of_nonneg_right hAp hrho
    have i2 : Ap * tau / (2 * a) ≤ Sg * tau / (2 * a) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAp htau) (by positivity)
    have e : (Ap + 18 * L * S) * rho + (Ap + 6 * L * S) * tau / (2 * a) =
        Ap * rho + Ap * tau / (2 * a) + (18 * L * rho + 6 * L * tau / (2 * a)) * S := by ring
    have e' : (rho + tau / (2 * a)) * Sg = Sg * rho + Sg * tau / (2 * a) := by ring
    linarith
  -- `F̄ ≤ (8aν/P)X + (4a/P²)(6νP + ρ + τ/(2a))Σ + (4a/P²(3|λ|/a + …) + 162a²/P²)S`
  have hFb' : Fb ≤ 8 * a * ν / P * (X0 / (ν * P * m1)) +
      4 * a / P ^ 2 * (6 * ν * P + rho + tau / (2 * a)) * Sg +
      (4 * a / P ^ 2 * (3 * |lam| / a + 18 * L * rho + 6 * L * tau / (2 * a)) +
        162 * a ^ 2 / P ^ 2) * S := by
    rw [hFb, hV]
    have hc : 0 ≤ 4 * a / P ^ 2 := by positivity
    have i1 := mul_le_mul_of_nonneg_left hΦ' hc
    have e1 : (4 * a * (2 * X0 / m1 + 6 * ν * P * Sg + 3 * |lam| * S / a + Φ) +
        162 * a ^ 2 * S) / P ^ 2 = 8 * a * ν / P * (X0 / (ν * P * m1)) +
        4 * a / P ^ 2 * (6 * ν * P * Sg + 3 * |lam| * S / a) + 4 * a / P ^ 2 * Φ +
        162 * a ^ 2 / P ^ 2 * S := by
      field_simp
      ring
    have e2 : 4 * a / P ^ 2 * (6 * ν * P + rho + tau / (2 * a)) * Sg +
        (4 * a / P ^ 2 * (3 * |lam| / a + 18 * L * rho + 6 * L * tau / (2 * a)) +
          162 * a ^ 2 / P ^ 2) * S =
        4 * a / P ^ 2 * (6 * ν * P * Sg + 3 * |lam| * S / a) +
        4 * a / P ^ 2 * ((rho + tau / (2 * a)) * Sg + (18 * L * rho + 6 * L * tau / (2 * a)) * S) +
        162 * a ^ 2 / P ^ 2 * S := by
      field_simp
      ring
    rw [e1]
    linarith
  -- the endpoint and `T`
  have hs2' : s2 ≤ Ap + 243 * Kh := by
    have e : (3 : ℝ) ^ 5 = 243 := by norm_num
    rw [e] at hs2; exact hs2
  have hs20' : s20 ≤ A + K * 401 * T := by
    have e : K * (1 + 20 ^ 2) * T = K * 401 * T := by ring
    rw [e] at hs20; exact hs20
  have hE' : sZ + sZ' ≤ 31 * ((e0 * x1) * s20 + (e0 * x2) * s2) + 12402 * Fb := by
    have e : (5 + 2 * 13) * (e0 * (s20 * x1 + s2 * x2) + Fb / (1 / 400)) + 2 * Fb =
        31 * ((e0 * x1) * s20 + (e0 * x2) * s2) + 12402 * Fb := by ring
    linarith
  have k2 : (e0 * x1) * s20 ≤ (e0 * x1) * (A + K * 401 * T) :=
    mul_le_mul_of_nonneg_left hs20' hc1
  have k3 : (e0 * x2) * s2 ≤ (e0 * x2) * (Sg + 243 * (khS * S + khG * Sg)) :=
    mul_le_mul_of_nonneg_left (by linarith) hc2
  have hT' : T ≤ 12403 * Fb + (2 * a / P + pc) * Sg + 31 * ((e0 * x1) * (A + K * 401 * T)) +
      31 * ((e0 * x2) * (Sg + 243 * (khS * S + khG * Sg))) := by
    have h := hT
    linarith
  have hFb0 : 12403 * Fb ≤ 12403 * (8 * a * ν / P * (X0 / (ν * P * m1)) +
      4 * a / P ^ 2 * (6 * ν * P + rho + tau / (2 * a)) * Sg +
      (4 * a / P ^ 2 * (3 * |lam| / a + 18 * L * rho + 6 * L * tau / (2 * a)) +
        162 * a ^ 2 / P ^ 2) * S) := by linarith
  have e3 : (12403 * (4 * a / P ^ 2 * (6 * ν * P + rho + tau / (2 * a))) + (2 * a / P + pc) +
        31 * (e0 * x2) * (1 + 243 * khG)) * Sg + 31 * (e0 * x1) * A +
      31 * (e0 * x1) * (401 * K) * T + 12403 * (8 * a * ν / P) * (X0 / (ν * P * m1)) +
      (12403 * (4 * a / P ^ 2 * (3 * |lam| / a + 18 * L * rho + 6 * L * tau / (2 * a)) +
        162 * a ^ 2 / P ^ 2) + 31 * (e0 * x2) * 243 * khS) * S =
      12403 * (8 * a * ν / P * (X0 / (ν * P * m1)) +
      4 * a / P ^ 2 * (6 * ν * P + rho + tau / (2 * a)) * Sg +
      (4 * a / P ^ 2 * (3 * |lam| / a + 18 * L * rho + 6 * L * tau / (2 * a)) +
        162 * a ^ 2 / P ^ 2) * S) + (2 * a / P + pc) * Sg +
      31 * ((e0 * x1) * (A + K * 401 * T)) +
      31 * ((e0 * x2) * (Sg + 243 * (khS * S + khG * Sg))) := by ring
  rw [e3]
  linarith

end ThermoBlowup
