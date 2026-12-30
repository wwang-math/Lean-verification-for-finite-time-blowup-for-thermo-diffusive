/-
Copyright (c) 2026. All rights reserved.
-/
import ThermoBlowup.UC8PairFam
import ThermoBlowup.UC8WeakHyp
import ThermoBlowup.UC8ProfileLp
import ThermoBlowup.PinPair
import ThermoBlowup.AmpOverlap
import ThermoBlowup.ActualB29

/-!
# Lemma `uc8:pairings` for the constructed family

`uc8_pairings_family`: for the actual weak row `ψ_s` and the actual amplitude row `ψ_amp` of the
constructed family, at the true scale `P` of `DirectHyp` (the maximum scale `√(2e^{max w}/ν)`):

* `(uc8:pairD)`: `|ψ_s(g)| ≤ N(a)G`, `|ψ_amp(g)| ≤ N(a)μPG` for every field `g` satisfying the
  three inequalities of `(uc8:T9)` with `C_GΔ` replaced by `G`;
* `(uc8:pairprofile)`: `|ψ_amp(F₀ − Ṡ)| + |ψ_amp(Ḟ_a)| ≤ N(a)μP²`, `|ψ_amp((0, y))| ≤ N(a)μP‖y‖`
  (so `≤ N(a)μP²` for `‖y_h‖ ≤ N(a)P`), `|ψᵢ(F_a)| ≤ N(a)μP`, `|ψ_s(C_rh)| ≤ N(a)P⁻¹‖h‖` and
  `|ψ_amp(C_rh)| ≤ N(a)μ‖h‖` for the burning column `C_rh = (−Vh, ν⁻¹Vh)` with `V² ≤ E`.
-/

open MeasureTheory Set Real Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace ThermoBlowup

/-- The arithmetic of the profile pairings. -/
lemma prof_bound_arith {A Kd C μ P M S₁ S₂ K₁ : ℝ} (hA : 1 ≤ A) (hKd : 0 ≤ Kd) (hC : 0 ≤ C)
    (hμ : 0 ≤ μ) (hP : 1 ≤ P) (hM : 0 ≤ M) (hS₁0 : 0 ≤ S₁) (hS₂0 : 0 ≤ S₂)
    (hS₁ : S₁ ≤ 480 * C * A ^ 8 * P) (hS₂ : S₂ ≤ 480 * C * A ^ 8 * P)
    (hK₁ : K₁ ≤ C * A * μ * P) :
    Kd * A ^ 261 * μ * P * √(120 + 720 * M) * S₁ +
        Kd * A ^ 65 * (2 * K₁ + √(5040 * M) * 1.44e9 * A ^ 4 * μ * P * S₁) +
        Kd * A ^ 261 * μ * P * √(1 + 720 * M) * S₂ ≤
      10 ^ 13 * (1 + √(120 + 720 * M) + √(1 + 720 * M) + √(5040 * M)) * Kd * C * A ^ 270 *
        μ * P ^ 2 := by
  have hA0 : 0 ≤ A := by linarith
  have ha1 := Real.sqrt_nonneg (120 + 720 * M)
  have hc1 := Real.sqrt_nonneg (1 + 720 * M)
  have hb1 := Real.sqrt_nonneg (5040 * M)
  have hP0 : 0 ≤ P := by linarith
  have hPP : P ≤ P ^ 2 := by nlinarith
  have hQ : 0 ≤ Kd * C * μ := by positivity
  have hmono : ∀ j ≤ 270, A ^ j ≤ A ^ 270 := fun j hj => pow_le_pow_right₀ hA hj
  -- term 1
  have t1 : Kd * A ^ 261 * μ * P * √(120 + 720 * M) * S₁ ≤
      480 * √(120 + 720 * M) * (Kd * C * μ) * A ^ 270 * P ^ 2 := by
    have h1 : Kd * A ^ 261 * μ * P * √(120 + 720 * M) * S₁ ≤
        Kd * A ^ 261 * μ * P * √(120 + 720 * M) * (480 * C * A ^ 8 * P) :=
      mul_le_mul_of_nonneg_left hS₁ (by positivity)
    have e : Kd * A ^ 261 * μ * P * √(120 + 720 * M) * (480 * C * A ^ 8 * P) =
        480 * √(120 + 720 * M) * (Kd * C * μ) * A ^ 269 * P ^ 2 := by ring
    rw [e] at h1
    refine h1.trans ?_
    have := hmono 269 (by norm_num)
    have h0 : 0 ≤ 480 * √(120 + 720 * M) * (Kd * C * μ) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) (sq_nonneg P)
  have t4 : Kd * A ^ 261 * μ * P * √(1 + 720 * M) * S₂ ≤
      480 * √(1 + 720 * M) * (Kd * C * μ) * A ^ 270 * P ^ 2 := by
    have h1 : Kd * A ^ 261 * μ * P * √(1 + 720 * M) * S₂ ≤
        Kd * A ^ 261 * μ * P * √(1 + 720 * M) * (480 * C * A ^ 8 * P) :=
      mul_le_mul_of_nonneg_left hS₂ (by positivity)
    have e : Kd * A ^ 261 * μ * P * √(1 + 720 * M) * (480 * C * A ^ 8 * P) =
        480 * √(1 + 720 * M) * (Kd * C * μ) * A ^ 269 * P ^ 2 := by ring
    rw [e] at h1
    refine h1.trans ?_
    have := hmono 269 (by norm_num)
    have h0 : 0 ≤ 480 * √(1 + 720 * M) * (Kd * C * μ) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) (sq_nonneg P)
  -- term 2
  have t2 : Kd * A ^ 65 * (2 * K₁) ≤ 2 * (Kd * C * μ) * A ^ 270 * P ^ 2 := by
    have h1 : Kd * A ^ 65 * (2 * K₁) ≤ Kd * A ^ 65 * (2 * (C * A * μ * P)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : Kd * A ^ 65 * (2 * (C * A * μ * P)) = 2 * (Kd * C * μ) * A ^ 66 * P := by ring
    rw [e] at h1
    refine h1.trans ?_
    have h66 := hmono 66 (by norm_num)
    have h0 : 0 ≤ 2 * (Kd * C * μ) := by positivity
    calc 2 * (Kd * C * μ) * A ^ 66 * P ≤ 2 * (Kd * C * μ) * A ^ 270 * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h66 h0) hP0
      _ ≤ 2 * (Kd * C * μ) * A ^ 270 * P ^ 2 :=
          mul_le_mul_of_nonneg_left hPP (by positivity)
  -- term 3
  have t3 : Kd * A ^ 65 * (√(5040 * M) * 1.44e9 * A ^ 4 * μ * P * S₁) ≤
      6.912e11 * √(5040 * M) * (Kd * C * μ) * A ^ 270 * P ^ 2 := by
    have h1 : Kd * A ^ 65 * (√(5040 * M) * 1.44e9 * A ^ 4 * μ * P * S₁) ≤
        Kd * A ^ 65 * (√(5040 * M) * 1.44e9 * A ^ 4 * μ * P * (480 * C * A ^ 8 * P)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS₁ (by positivity)) (by positivity)
    have e : Kd * A ^ 65 * (√(5040 * M) * 1.44e9 * A ^ 4 * μ * P * (480 * C * A ^ 8 * P)) =
        6.912e11 * √(5040 * M) * (Kd * C * μ) * A ^ 77 * P ^ 2 := by ring
    rw [e] at h1
    refine h1.trans ?_
    have := hmono 77 (by norm_num)
    have h0 : 0 ≤ 6.912e11 * √(5040 * M) * (Kd * C * μ) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) (sq_nonneg P)
  have hsplit : Kd * A ^ 65 * (2 * K₁ + √(5040 * M) * 1.44e9 * A ^ 4 * μ * P * S₁) =
      Kd * A ^ 65 * (2 * K₁) + Kd * A ^ 65 * (√(5040 * M) * 1.44e9 * A ^ 4 * μ * P * S₁) := by
    ring
  rw [hsplit]
  have hfin : 480 * √(120 + 720 * M) * (Kd * C * μ) * A ^ 270 * P ^ 2 +
      (2 * (Kd * C * μ) * A ^ 270 * P ^ 2 +
        6.912e11 * √(5040 * M) * (Kd * C * μ) * A ^ 270 * P ^ 2) +
      480 * √(1 + 720 * M) * (Kd * C * μ) * A ^ 270 * P ^ 2 ≤
      10 ^ 13 * (1 + √(120 + 720 * M) + √(1 + 720 * M) + √(5040 * M)) * Kd * C * A ^ 270 *
        μ * P ^ 2 := by
    have hZ : 0 ≤ (Kd * C * μ) * A ^ 270 * P ^ 2 := by positivity
    have e1 : 480 * √(120 + 720 * M) * (Kd * C * μ) * A ^ 270 * P ^ 2 +
        (2 * (Kd * C * μ) * A ^ 270 * P ^ 2 +
          6.912e11 * √(5040 * M) * (Kd * C * μ) * A ^ 270 * P ^ 2) +
        480 * √(1 + 720 * M) * (Kd * C * μ) * A ^ 270 * P ^ 2 =
        (480 * √(120 + 720 * M) + 2 + 6.912e11 * √(5040 * M) + 480 * √(1 + 720 * M)) *
          ((Kd * C * μ) * A ^ 270 * P ^ 2) := by ring
    have e2 : 10 ^ 13 * (1 + √(120 + 720 * M) + √(1 + 720 * M) + √(5040 * M)) * Kd * C *
        A ^ 270 * μ * P ^ 2 =
        (10 ^ 13 * (1 + √(120 + 720 * M) + √(1 + 720 * M) + √(5040 * M))) *
          ((Kd * C * μ) * A ^ 270 * P ^ 2) := by ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_right _ hZ
    nlinarith
  linarith

/-- Lifting `x ≤ c(a + 1)^jY` to `x ≤ C(a + 1)^kY` (`0 ≤ c ≤ C`, `j ≤ k`, `Y ≥ 0`). -/
lemma lift_bound {a x c C Y : ℝ} {j k : ℕ} (ha : 0 ≤ a) (hc0 : 0 ≤ c) (hcC : c ≤ C) (hjk : j ≤ k)
    (hY : 0 ≤ Y) (h : x ≤ c * (a + 1) ^ j * Y) : x ≤ C * (a + 1) ^ k * Y :=
  h.trans (mul_le_mul_of_nonneg_right (poly_mono ha hcC hc0 hjk) hY)

/-- `R_J` for the amplitude remainder: `120PB₁² + 2m(x_c)M₂B₂² ≤ R_J²`. -/
lemma rj_arith {A a Kd μ P M g : ℝ} (hA : 1 ≤ A) (haA : a ≤ A) (ha : 0 ≤ a) (hKd : 0 ≤ Kd)
    (hμ : 0 ≤ μ) (hP : 1 ≤ P) (hM : 0 ≤ M) (hg0 : 0 ≤ g) (hPg : P * g ≤ 360 * a ^ 2) :
    (Kd * A ^ 130 * μ) ^ 2 * (120 * P) + (Kd * A ^ 260 * (μ * P)) ^ 2 * (2 * g * M) ≤
      (Kd * A ^ 261 * μ * P * √(120 + 720 * M)) ^ 2 := by
  have hA0 : 0 ≤ A := by linarith
  have hs : √(120 + 720 * M) ^ 2 = 120 + 720 * M := Real.sq_sqrt (by positivity)
  have e : (Kd * A ^ 261 * μ * P * √(120 + 720 * M)) ^ 2 =
      Kd ^ 2 * μ ^ 2 * A ^ 522 * P ^ 2 * (120 + 720 * M) := by
    rw [mul_pow, hs]; ring
  rw [e]
  have hQ : 0 ≤ Kd ^ 2 * μ ^ 2 := by positivity
  have h1 : (Kd * A ^ 130 * μ) ^ 2 * (120 * P) ≤ 120 * (Kd ^ 2 * μ ^ 2 * A ^ 522 * P ^ 2) := by
    have e1 : (Kd * A ^ 130 * μ) ^ 2 * (120 * P) = 120 * (Kd ^ 2 * μ ^ 2 * A ^ 260 * P) := by ring
    rw [e1]
    have hA2 : A ^ 260 ≤ A ^ 522 := pow_le_pow_right₀ hA (by norm_num)
    have hP2 : P ≤ P ^ 2 := by nlinarith
    have := mul_le_mul hA2 hP2 (by linarith) (pow_nonneg hA0 _)
    have := mul_le_mul_of_nonneg_left this hQ
    nlinarith
  have h2 : (Kd * A ^ 260 * (μ * P)) ^ 2 * (2 * g * M) ≤
      720 * M * (Kd ^ 2 * μ ^ 2 * A ^ 522 * P ^ 2) := by
    have e2 : (Kd * A ^ 260 * (μ * P)) ^ 2 * (2 * g * M) =
        2 * M * (Kd ^ 2 * μ ^ 2 * A ^ 520 * P) * (P * g) := by ring
    rw [e2]
    have hg' : P * g ≤ 360 * A ^ 2 := by
      have : a ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ ha haA 2
      linarith
    have h0 : 0 ≤ 2 * M * (Kd ^ 2 * μ ^ 2 * A ^ 520 * P) := by positivity
    calc 2 * M * (Kd ^ 2 * μ ^ 2 * A ^ 520 * P) * (P * g) ≤
        2 * M * (Kd ^ 2 * μ ^ 2 * A ^ 520 * P) * (360 * A ^ 2) := mul_le_mul_of_nonneg_left hg' h0
      _ = 720 * M * (Kd ^ 2 * μ ^ 2 * A ^ 522 * P) := by ring
      _ ≤ 720 * M * (Kd ^ 2 * μ ^ 2 * A ^ 522 * P ^ 2) := by
          have hP2 : P ≤ P ^ 2 := by nlinarith
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hP2 (by positivity)
  have e3 : Kd ^ 2 * μ ^ 2 * A ^ 522 * P ^ 2 * (120 + 720 * M) =
      120 * (Kd ^ 2 * μ ^ 2 * A ^ 522 * P ^ 2) + 720 * M * (Kd ^ 2 * μ ^ 2 * A ^ 522 * P ^ 2) := by
    ring
  rw [e3]
  linarith

/-- `R_v` for the temperature density: `B₃² + 2m(x_c)M₂B₄² ≤ R_v²`. -/
lemma rv_arith {A a Kd μ P M g : ℝ} (hA : 1 ≤ A) (haA : a ≤ A) (ha : 0 ≤ a) (hKd : 0 ≤ Kd)
    (hμ : 0 ≤ μ) (hP : 1 ≤ P) (hM : 0 ≤ M) (hg0 : 0 ≤ g) (hPg : P * g ≤ 360 * a ^ 2) :
    (Kd * A ^ 260 * (μ * P)) ^ 2 + (Kd * A ^ 260 * (μ * P)) ^ 2 * (2 * g * M) ≤
      (Kd * A ^ 261 * μ * P * √(1 + 720 * M)) ^ 2 := by
  have hA0 : 0 ≤ A := by linarith
  have hs : √(1 + 720 * M) ^ 2 = 1 + 720 * M := Real.sq_sqrt (by positivity)
  have e : (Kd * A ^ 261 * μ * P * √(1 + 720 * M)) ^ 2 =
      Kd ^ 2 * μ ^ 2 * A ^ 522 * P ^ 2 * (1 + 720 * M) := by
    rw [mul_pow, hs]; ring
  rw [e]
  have hQ : 0 ≤ Kd ^ 2 * μ ^ 2 * P ^ 2 := by positivity
  have h1 : (Kd * A ^ 260 * (μ * P)) ^ 2 ≤ Kd ^ 2 * μ ^ 2 * A ^ 522 * P ^ 2 := by
    have e1 : (Kd * A ^ 260 * (μ * P)) ^ 2 = (Kd ^ 2 * μ ^ 2 * P ^ 2) * A ^ 520 := by ring
    have e2 : Kd ^ 2 * μ ^ 2 * A ^ 522 * P ^ 2 = (Kd ^ 2 * μ ^ 2 * P ^ 2) * A ^ 522 := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by norm_num)) hQ
  have h2 : (Kd * A ^ 260 * (μ * P)) ^ 2 * (2 * g * M) ≤
      720 * M * (Kd ^ 2 * μ ^ 2 * A ^ 522 * P ^ 2) := by
    have e2 : (Kd * A ^ 260 * (μ * P)) ^ 2 * (2 * g * M) =
        2 * M * (Kd ^ 2 * μ ^ 2 * A ^ 520 * P) * (P * g) := by ring
    rw [e2]
    have hg' : P * g ≤ 360 * A ^ 2 := by
      have : a ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ ha haA 2
      linarith
    have h0 : 0 ≤ 2 * M * (Kd ^ 2 * μ ^ 2 * A ^ 520 * P) := by positivity
    calc 2 * M * (Kd ^ 2 * μ ^ 2 * A ^ 520 * P) * (P * g) ≤
        2 * M * (Kd ^ 2 * μ ^ 2 * A ^ 520 * P) * (360 * A ^ 2) := mul_le_mul_of_nonneg_left hg' h0
      _ = 720 * M * (Kd ^ 2 * μ ^ 2 * A ^ 522 * P) := by ring
      _ ≤ 720 * M * (Kd ^ 2 * μ ^ 2 * A ^ 522 * P ^ 2) := by
          have hP2 : P ≤ P ^ 2 := by nlinarith
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hP2 (by positivity)
  have e3 : Kd ^ 2 * μ ^ 2 * A ^ 522 * P ^ 2 * (1 + 720 * M) =
      Kd ^ 2 * μ ^ 2 * A ^ 522 * P ^ 2 + 720 * M * (Kd ^ 2 * μ ^ 2 * A ^ 522 * P ^ 2) := by ring
  rw [e3]
  linarith

/-- `R_e` for the exterior natural column: `2e^{−(2a/ν−a)x_c²/2}M₂ ≤ R_e²`. -/
lemma re_arith {A a μ P M g : ℝ} (hA : 1 ≤ A) (haA : a ≤ A) (ha : 0 ≤ a) (hμ : 0 ≤ μ)
    (hP : 1 ≤ P) (hM : 0 ≤ M) (hg : g ≤ 2520 * (10 ^ 5 * (120 * a ^ 2) ^ 2 * μ) ^ 2 * P) :
    2 * g * M ≤ (√(5040 * M) * 1.44e9 * A ^ 4 * μ * P) ^ 2 := by
  have hs : √(5040 * M) ^ 2 = 5040 * M := Real.sq_sqrt (by positivity)
  have e : (√(5040 * M) * 1.44e9 * A ^ 4 * μ * P) ^ 2 =
      5040 * M * (1.44e9) ^ 2 * A ^ 8 * μ ^ 2 * P ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, hs]; ring
  rw [e]
  have h1 : 2 * g * M ≤ 2 * (2520 * (10 ^ 5 * (120 * a ^ 2) ^ 2 * μ) ^ 2 * P) * M :=
    mul_le_mul_of_nonneg_right (by linarith) hM
  have e2 : 2 * (2520 * (10 ^ 5 * (120 * a ^ 2) ^ 2 * μ) ^ 2 * P) * M =
      5040 * M * (1.44e9) ^ 2 * a ^ 8 * μ ^ 2 * P := by ring
  rw [e2] at h1
  refine h1.trans ?_
  have h8 : a ^ 8 ≤ A ^ 8 := pow_le_pow_left₀ ha haA 8
  have hP2 : P ≤ P ^ 2 := by nlinarith
  have h0 : 0 ≤ 5040 * M * (1.44e9 : ℝ) ^ 2 := by positivity
  have := mul_le_mul h8 hP2 (by linarith) (pow_nonneg (by linarith) 8)
  have := mul_le_mul_of_nonneg_left this (mul_nonneg h0 (sq_nonneg μ))
  calc 5040 * M * (1.44e9) ^ 2 * a ^ 8 * μ ^ 2 * P =
      (5040 * M * (1.44e9) ^ 2 * μ ^ 2) * (a ^ 8 * P) := by ring
    _ ≤ (5040 * M * (1.44e9) ^ 2 * μ ^ 2) * (A ^ 8 * P ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul h8 hP2 (by linarith) (pow_nonneg (by linarith) 8)
    _ = 5040 * M * (1.44e9) ^ 2 * A ^ 8 * μ ^ 2 * P ^ 2 := by ring

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 16000000 in
/-- **Lemma `uc8:pairings` for the constructed family.** For every `ν ∈ [1/2, 1)` there are `C, k`
such that for all large `β`, with the actual weak row `ψ_s` (`WeakRowData`, `λ_s < 0`), the actual
amplitude row `ψ_amp` (`AmpRowData`; `λ_amp` is the only eigenvalue of `𝓛` in
`|z| < 2aN₀/ℰ_a`), the true scale `P` of `DirectHyp`, `F₀ − Ṡ = (f − ḟ, −ẇ)`,
`Ḟ_a = (−xḟ', −xẇ')` and `F_a = (−xf', −xw' − 2)`:
`(uc8:pairD)` `|ψ_s(g)| ≤ C(a + 1)^kG`, `|ψ_amp(g)| ≤ C(a + 1)^kμPG` for every field `g` satisfying
the three inequalities of `(uc8:T9)` with `C_GΔ` replaced by `G`; `(uc8:pairprofile)`
`|ψ_amp(F₀ − Ṡ)| + |ψ_amp(Ḟ_a)| ≤ C(a + 1)^kμP²`, `|ψ_amp((0, y))| ≤ C(a + 1)^kμP‖y‖`,
`|ψᵢ(F_a)| ≤ C(a + 1)^kμP`, and for the burning column `C_rh = (−Vh, ν⁻¹Vh)`, `V² ≤ E`:
`|ψ_s(C_rh)| ≤ C(a + 1)^k‖h‖/P`, `|ψ_amp(C_rh)| ≤ C(a + 1)^kμ‖h‖`. -/
theorem uc8_pairings_family (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : pocketN0 ≤ N₀) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1)
        (Ps : CoupledProfile) (lamS : ℝ) (φs : (ouDomain ha).prod (ouDomain ha))
        (ψs : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wus wvs : ouDomain ha)
        (Pa : CoupledProfile) (lamA : ℝ) (φa : (ouDomain ha).prod (ouDomain ha))
        (ψa : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wua wva : ouDomain ha)
        (Pd : ℝ) (V₁ V₂ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (hS : SteadyProfile (famA K K' ν β) (famMu K K' ν β) ν
          (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν))
          (asmW K K' β ν (mZero K K' β ν)) (asmW' K K' β ν (mZero K K' β ν))),
        WeakRowData K K' ν N₀ β hν1 hν2 ha Ps lamS φs ψs wus wvs ∧ lamS < 0 ∧
        AmpRowData K K' ν N₀ β hν1 hν2 ha Pa lamA φa ψa wua wva ∧
        (∀ (w : (ouDomain ha).prod (ouDomain ha)) (z : ℂ),
          (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 →
          coupledOp ha hν1 hν2.le Pa.Vm Pa.Bm (Pa.Cm (ν := ν) (by linarith))
            (Pa.Rm (ν := ν) (by linarith)) w = z • (w : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →
          ‖z‖ < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) →
          z = lamA) ∧
        DirectHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) Pd innerC0 Cq
          (profE K K' β ν (mZero K K' β ν))
          (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
          (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) ∧
        ((V₁.1 : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] fun x =>
          ((asmF K K' β ν (mZero K K' β ν) x -
            β * deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β : ℝ) : ℂ)) ∧
        ((V₁.2 : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] fun x =>
          ((-(β * deriv (fun b => asmW K K' b ν (mZero K K' b ν) x) β) : ℝ) : ℂ)) ∧
        ((V₂.1 : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] fun x =>
          ((-(x * (β * deriv (fun b => asmF' K K' b ν (mZero K K' b ν) x) β)) : ℝ) : ℂ)) ∧
        ((V₂.2 : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] fun x =>
          ((-(x * (β * deriv (fun b => asmW' K K' b ν (mZero K K' b ν) x) β)) : ℝ) : ℂ)) ∧
        -- `(uc8:pairD)`
        (∀ (g : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) (gu gv : ℝ → ℂ) (G : ℝ), 0 ≤ G →
          (g.1 : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] gu →
          (g.2 : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] gv →
          T9Bound (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) Pd G gu gv →
          ‖ψs g‖ ≤ C * ((mZero K K' β ν).2.2.2.1 + 1) ^ k * G ∧
          ‖ψa g‖ ≤ C * ((mZero K K' β ν).2.2.2.1 + 1) ^ k * (famMu K K' ν β * Pd * G)) ∧
        -- `(uc8:pairprofile)`
        ‖ψa V₁‖ + ‖ψa V₂‖ ≤ C * ((mZero K K' β ν).2.2.2.1 + 1) ^ k * (famMu K K' ν β * Pd ^ 2) ∧
        (∀ y : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
          ‖ψa (0, y)‖ ≤ C * ((mZero K K' β ν).2.2.2.1 + 1) ^ k * (famMu K K' ν β * Pd * ‖y‖)) ∧
        ‖ψs (hS.cnFaU.toH ha, hS.cnFaV.toH ha)‖ ≤
          C * ((mZero K K' β ν).2.2.2.1 + 1) ^ k * (famMu K K' ν β * Pd) ∧
        ‖ψa (hS.cnFaU.toH ha, hS.cnFaV.toH ha)‖ ≤
          C * ((mZero K K' β ν).2.2.2.1 + 1) ^ k * (famMu K K' ν β * Pd) ∧
        (∀ (V : ℝ → ℝ) (hV : Measurable V) (KV : ℝ) (hK0 : 0 ≤ KV) (hK : ∀ x, |V x| ≤ KV),
          (∀ x, 0 < x → V x ^ 2 ≤ profE K K' β ν (mZero K K' β ν) x) →
          ∀ h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
            ‖ψs (-(mulOp V hV hK0 hK h), ((ν⁻¹ : ℝ) : ℂ) • mulOp V hV hK0 hK h)‖ ≤
              C * ((mZero K K' β ν).2.2.2.1 + 1) ^ k * (‖h‖ / Pd) ∧
            ‖ψa (-(mulOp V hV hK0 hK h), ((ν⁻¹ : ℝ) : ℂ) • mulOp V hV hK0 hK h)‖ ≤
              C * ((mZero K K' β ν).2.2.2.1 + 1) ^ k * (famMu K K' ν β * ‖h‖)) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨Cq, hCq, βH, hH⟩ := directHyp_family_max hF
  obtain ⟨Kw, hKw0, Kb, Kn, kb, kn, βW, hW⟩ := weak_row_family_hyp hF hν1 hν2 hN₀ hCq
  obtain ⟨KA, KN, K₁, K₃, K₄, -, hKN, -, -, -, βO, hO⟩ := amp_overlap_family hF hν1 hν2 hN₀
  obtain ⟨Kd, hKd, βA, hA⟩ := amp_pointwise_family hF (N₀ := N₀) hν1 hν2 hCq KA KN
  obtain ⟨Kb', kb', βB, hB⟩ := amp_burning_family hF (N₀ := N₀) hν1 hν2 KA KN
  obtain ⟨Cp, hCp, βP, hPf⟩ := profile_fields_family hF
  obtain ⟨βF, hFa⟩ := row_Fa_family hF hν1 hν2
  -- the moments
  obtain ⟨M9, hM9⟩ : ∃ M, M = ∫ x in Ioi (0 : ℝ), (1 + x) ^ 9 * gw 1 x := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = ∫ x in Ioi (0 : ℝ), (1 + x) ^ 5 * gw 1 x := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * gw 1 x := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x := ⟨_, rfl⟩
  have hmom : ∀ j : ℕ, 0 ≤ ∫ x in Ioi (0 : ℝ), (1 + x) ^ j * gw 1 x := fun j =>
    setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) j) (gw_pos 1 x).le
  have hM90 : 0 ≤ M9 := by rw [hM9]; exact hmom 9
  have hM50 : 0 ≤ M5 := by rw [hM5]; exact hmom 5
  have hM20 : 0 ≤ M2 := by rw [hM2]; exact hmom 2
  have hM40 : 0 ≤ M4 := by rw [hM4]; exact hmom 4
  obtain ⟨Kn', hKn'0, hKn'⟩ : ∃ x : ℝ, 0 ≤ x ∧ Kn ≤ x :=
    ⟨max Kn 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨Kb₁, hKb₁0, hKb₁⟩ : ∃ x : ℝ, 0 ≤ x ∧ Kb ≤ x :=
    ⟨max Kb 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨Kb₂, hKb₂0, hKb₂⟩ : ∃ x : ℝ, 0 ≤ x ∧ Kb' ≤ x :=
    ⟨max Kb' 0, le_max_right _ _, le_max_left _ _⟩
  -- the individual constants
  obtain ⟨c1, hc1⟩ : ∃ c, c = 10 ^ 14 * (1 + M9) * Kn' := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c, c = 10 ^ 14 * (1 + M5) * Kd := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c, c = 2 * (10 ^ 13 * (1 + √(120 + 720 * M2) + √(1 + 720 * M2) +
      √(5040 * M2)) * Kd * Cp) := ⟨_, rfl⟩
  obtain ⟨c4, hc4⟩ : ∃ c, c = Kd * √(1 + 720 * M2) := ⟨_, rfl⟩
  obtain ⟨c5, hc5⟩ : ∃ c, c = 115200 * √M4 * (Kw + KN) := ⟨_, rfl⟩
  obtain ⟨c6, hc6⟩ : ∃ c, c = 120 * (1 + Kb₁) := ⟨_, rfl⟩
  obtain ⟨c7, hc7⟩ : ∃ c, c = 1 + Kb₂ := ⟨_, rfl⟩
  have hc10 : 0 ≤ c1 := by rw [hc1]; positivity
  have hc20 : 0 ≤ c2 := by rw [hc2]; positivity
  have hc30 : 0 ≤ c3 := by rw [hc3]; positivity
  have hc40 : 0 ≤ c4 := by rw [hc4]; positivity
  have hc50 : 0 ≤ c5 := by rw [hc5]; positivity
  have hc60 : 0 ≤ c6 := by rw [hc6]; positivity
  have hc70 : 0 ≤ c7 := by rw [hc7]; positivity
  refine ⟨Cq, hCq, c1 + c2 + c3 + c4 + c5 + c6 + c7, by positivity, kn + kb + kb' + 300,
    max (max (max βH βW) (max βO βA)) (max (max βB βP) βF), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβH, hβW⟩, hβO, hβA⟩, ⟨hβB, hβP⟩, hβF⟩ := hβ
  obtain ⟨ξm, hξm, hmax, H⟩ := hH β hβH ν hν1 hν2
  obtain ⟨ha, Ps, lamS, φs, ψs, wus, wvs, Ds, hψs, hlamS, hWb⟩ := hW β hβW
  obtain ⟨hIs, hbs, q1, q2, q3⟩ := hWb _ H
  obtain ⟨ha', Pa, lamA, φa, ψa, wua, wva, Da, honly, -, -, hψa, hlamA, -⟩ := hO β hβO
  obtain ⟨p1, p2, p3, p4, p5⟩ :=
    hA β hβA ha' Pa lamA φa ψa wua wva Da hψa hlamA _ H
  obtain ⟨hIa, hba⟩ := hB β hβB ha' Pa lamA φa ψa wua wva Da hψa hlamA
  obtain ⟨V₁, V₂, r1, r2, r3, r4, n1, n2, n3, n4, ξm', hξm', hmax', hcold⟩ :=
    hPf β hβP ν hνI ha
  obtain ⟨hS, -, hFrow⟩ := hFa β hβF
  -- basic facts
  have hPl := P_large H.ha H.hPa.1
  have hP1 : 1 ≤ asmP K K' β ν (mZero K K' β ν) ξm := by linarith only [hPl]
  have hP0 : 0 < asmP K K' β ν (mZero K K' β ν) ξm := by linarith only [hPl]
  have ha0 : 0 ≤ (mZero K K' β ν).2.2.2.1 := ha.le
  have hA1 : 1 ≤ (mZero K K' β ν).2.2.2.1 + 1 := by linarith only [ha]
  have haA : (mZero K K' β ν).2.2.2.1 ≤ (mZero K K' β ν).2.2.2.1 + 1 := by linarith only
  have hμ0 : 0 ≤ famMu K K' ν β := le_trans (by positivity) H.hμ.1
  have hCsum : ∀ c ∈ ({c1, c2, c3, c4, c5, c6, c7} : Set ℝ), c ≤ c1 + c2 + c3 + c4 + c5 + c6 + c7 := by
    intro c hc
    rcases hc with h | h | h | h | h | h | h <;> subst h <;>
      linarith only [hc10, hc20, hc30, hc40, hc50, hc60, hc70]
  obtain ⟨X, hXdef⟩ : ∃ X, X = stripX (asmP K K' β ν (mZero K K' β ν) ξm)
      (-(100 * log (asmP K K' β ν (mZero K K' β ν) ξm))) := ⟨_, rfl⟩
  obtain ⟨hX0, hX1, hPm, -, -⟩ := cut_weights H
  have hPstar := Pstar_le_P H
  have hscale := DirectHyp.scale_facts H
  -- the scale of `(H8)`
  have hPeq : asmP K K' β ν (mZero K K' β ν) ξm' = asmP K K' β ν (mZero K K' β ν) ξm :=
    asmP_max_eq hξm' hξm hmax' hmax
  rw [hPeq] at hcold
  -- `(uc8:pairD)`
  have hpairD : ∀ (g : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) (gu gv : ℝ → ℂ) (G : ℝ), 0 ≤ G →
      (g.1 : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] gu →
      (g.2 : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] gv →
      T9Bound (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) (asmP K K' β ν (mZero K K' β ν) ξm)
        G gu gv →
      ‖ψs g‖ ≤ (c1 + c2 + c3 + c4 + c5 + c6 + c7) * ((mZero K K' β ν).2.2.2.1 + 1) ^
          (kn + kb + kb' + 300) * G ∧
      ‖ψa g‖ ≤ (c1 + c2 + c3 + c4 + c5 + c6 + c7) * ((mZero K K' β ν).2.2.2.1 + 1) ^
          (kn + kb + kb' + 300) *
        (famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm * G) := by
    intro g gu gv G hG hgu hgv hT
    constructor
    · have hN0 : 0 ≤ Kn * ((mZero K K' β ν).2.2.2.1 + 1) ^ kn :=
        le_trans (abs_nonneg _) (q1 0 ⟨le_rfl, (xi_minus_facts H).1⟩).1
      have hKn0 : 0 ≤ Kn := by
        by_contra hneg
        have : Kn * ((mZero K K' β ν).2.2.2.1 + 1) ^ kn < 0 :=
          mul_neg_of_neg_of_pos (lt_of_not_ge hneg) (pow_pos (by linarith only [hA1]) _)
        exact absurd hN0 (not_le.2 this)
      have h := weak_T9_core H ha (mem_formDomain_of_ouDomain ha wus)
        (mem_formDomain_of_ouDomain ha wvs) Ds.hwu Ds.hwv hN0 q1 (fun x hx => (q2 x hx).1) q3
        hgu hgv hG (fun x hx => (hT.1 x hx).1) (fun x hx => (hT.1 x hx).2)
        (fun x hx => (hT.2 x hx).1) (fun x hx => (hT.2 x hx).2)
      rw [← Ds.hrep g, ← hM9] at h
      have e : ∀ A' : ℝ, 10 ^ 14 * (1 + M9) * (Kn * A' ^ kn) * A' ^ 8 * G =
          (10 ^ 14 * (1 + M9) * Kn) * A' ^ (kn + 8) * G := fun A' => by rw [pow_add]; ring
      rw [e] at h
      have hc : 10 ^ 14 * (1 + M9) * Kn ≤ c1 := by
        rw [hc1]; exact mul_le_mul_of_nonneg_left hKn' (by positivity)
      exact lift_bound ha0 (by positivity) (hc.trans (hCsum c1 (by simp))) (by omega) hG h
    · have h := amp_T9_core H ha' (mem_formDomain_of_ouDomain ha' wua)
        (mem_formDomain_of_ouDomain ha' wva) Da.hwu Da.hwv hKd p1 p2 p3 p4 p5 hgu hgv hG
        (fun x hx => (hT.1 x hx).1) (fun x hx => (hT.1 x hx).2)
        (fun x hx => (hT.2 x hx).1) (fun x hx => (hT.2 x hx).2)
      rw [← Da.hrep g, ← hM5] at h
      have e : ∀ A' : ℝ, 10 ^ 14 * (1 + M5) * Kd * A' ^ 262 *
          (famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm) * G =
          c2 * A' ^ 262 * (famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm * G) :=
        fun A' => by rw [hc2]; ring
      rw [e] at h
      exact lift_bound ha0 hc20 (hCsum c2 (by simp)) (by omega)
        (mul_nonneg (mul_nonneg hμ0 hP0.le) hG) h
  -- the norm bounds `R_J`, `R_e`, `R_v` of the amplitude row
  have hXh : stripX (asmP K K' β ν (mZero K K' β ν) ξm)
      (-(100 * log (asmP K K' β ν (mZero K K' β ν) ξm))) ∈
      Icc (stripX (asmP K K' β ν (mZero K K' β ν) ξm)
        (-(100 * log (asmP K K' β ν (mZero K K' β ν) ξm))))
        (stripX (asmP K K' β ν (mZero K K' β ν) ξm)
          (100 * log (asmP K K' β ν (mZero K K' β ν) ξm))) :=
    ⟨le_rfl, (xi_minus_facts H).2⟩
  obtain ⟨-, -, -, -, -, hstrip⟩ := strip_facts H (P_big_of_hyp H)
  have hgb := (hstrip _ hXh).2
  rw [gw_sq_div] at hgb
  have hRj := rj_arith (A := (mZero K K' β ν).2.2.2.1 + 1) (Kd := Kd) hA1 haA ha0 hKd hμ0 hP1
    (hmom 2) (gw_pos _ _).le hPm
  have hRv := rv_arith (A := (mZero K K' β ν).2.2.2.1 + 1) (Kd := Kd) hA1 haA ha0 hKd hμ0 hP1
    (hmom 2) (gw_pos _ _).le hPm
  have hRe := re_arith (A := (mZero K K' β ν).2.2.2.1 + 1) hA1 haA ha0 hμ0 hP1 (hmom 2) hgb
  have hRj0 : 0 ≤ Kd * ((mZero K K' β ν).2.2.2.1 + 1) ^ 261 * famMu K K' ν β *
      asmP K K' β ν (mZero K K' β ν) ξm * √(120 + 720 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * gw 1 x) :=
    by positivity
  have hRv0 : 0 ≤ Kd * ((mZero K K' β ν).2.2.2.1 + 1) ^ 261 * famMu K K' ν β *
      asmP K K' β ν (mZero K K' β ν) ξm * √(1 + 720 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * gw 1 x) :=
    by positivity
  have hRe0 : 0 ≤ √(5040 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * gw 1 x) * 1.44e9 *
      ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 * famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm :=
    by positivity
  -- `‖V‖ ≤ 480C_p(a + 1)⁸P`
  have hVn : ∀ t : ℝ, t ≤ Cp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 7 *
      Pstar (mZero K K' β ν).2.2.2.1 →
      t ≤ 480 * Cp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 8 * asmP K K' β ν (mZero K K' β ν) ξm := by
    intro t ht
    refine ht.trans ?_
    have h1 : Pstar (mZero K K' β ν).2.2.2.1 ≤
        480 * ((mZero K K' β ν).2.2.2.1 + 1) * asmP K K' β ν (mZero K K' β ν) ξm := by
      refine hPstar.trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith only [haA]) hP0.le
    have e : ∀ A' : ℝ, 480 * Cp * A' ^ 8 * asmP K K' β ν (mZero K K' β ν) ξm =
        Cp * A' ^ 7 * (480 * A' * asmP K K' β ν (mZero K K' β ν) ξm) := fun A' => by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hCp (pow_nonneg (by linarith only [hA1]) _))
  -- the profile pairings
  have hprof : ∀ (V : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) (Vu : ℝ → ℂ),
      (V.1 : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] Vu →
      (∀ x ∈ Icc 0 (stripX (asmP K K' β ν (mZero K K' β ν) ξm)
        (-(100 * log (asmP K K' β ν (mZero K K' β ν) ξm)))),
        gw ((mZero K K' β ν).2.2.2.1 / ν) x * ‖Vu x‖ ≤
          Cp * (mZero K K' β ν).2.2.2.1 * famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm) →
      ‖V.1‖ ≤ Cp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 7 * Pstar (mZero K K' β ν).2.2.2.1 →
      ‖V.2‖ ≤ Cp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 7 * Pstar (mZero K K' β ν).2.2.2.1 →
      ‖ψa V‖ ≤ 10 ^ 13 * (1 + √(120 + 720 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * gw 1 x) +
          √(1 + 720 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * gw 1 x) +
          √(5040 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * gw 1 x)) * Kd * Cp *
        ((mZero K K' β ν).2.2.2.1 + 1) ^ 270 * famMu K K' ν β *
          asmP K K' β ν (mZero K K' β ν) ξm ^ 2 := by
    intro V Vu hVu hc hn1 hn2
    have h := amp_profile_gen H ha' Da.hwu Da.hwv p1 p2 p3 p4 p5 hVu hc hRj0 hRe0 hRv0 hRj hRe hRv
    rw [← Da.hrep V] at h
    refine h.trans ?_
    exact prof_bound_arith hA1 hKd hCp hμ0 hP1 (hmom 2) (norm_nonneg _) (norm_nonneg _)
      (hVn _ hn1) (hVn _ hn2)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left haA hCp) hμ0) hP0.le)
  have hV1 := hprof V₁ _ r1 (fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact (hcold x hx).1) n1 n2
  have hV2 := hprof V₂ _ r3 (fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]; exact (hcold x hx).2) n3 n4
  have hprofile : ‖ψa V₁‖ + ‖ψa V₂‖ ≤ (c1 + c2 + c3 + c4 + c5 + c6 + c7) *
      ((mZero K K' β ν).2.2.2.1 + 1) ^ (kn + kb + kb' + 300) *
        (famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm ^ 2) := by
    have hsum := add_le_add hV1 hV2
    have e : ∀ A' : ℝ, 10 ^ 13 * (1 + √(120 + 720 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * gw 1 x) +
          √(1 + 720 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * gw 1 x) +
          √(5040 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * gw 1 x)) * Kd * Cp *
        A' ^ 270 * famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm ^ 2 +
        10 ^ 13 * (1 + √(120 + 720 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * gw 1 x) +
          √(1 + 720 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * gw 1 x) +
          √(5040 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * gw 1 x)) * Kd * Cp *
        A' ^ 270 * famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm ^ 2 =
        c3 * A' ^ 270 * (famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm ^ 2) :=
      fun A' => by rw [hc3, ← hM2]; ring
    rw [e] at hsum
    exact lift_bound ha0 hc30 (hCsum c3 (by simp)) (by omega) (by positivity) hsum
  -- `(0, y)`
  have hzero : ∀ y : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
      ‖ψa (0, y)‖ ≤ (c1 + c2 + c3 + c4 + c5 + c6 + c7) *
        ((mZero K K' β ν).2.2.2.1 + 1) ^ (kn + kb + kb' + 300) *
          (famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm * ‖y‖) := by
    intro y
    have hVu : (((0 : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)), y).1 : ℝ → ℂ) =ᵐ[ouMeasure
        (mZero K K' β ν).2.2.2.1] fun _ => (0 : ℂ) := Lp.coeFn_zero _ _ _
    have h := amp_profile_gen H ha' Da.hwu Da.hwv p1 p2 p3 p4 p5 hVu (K₁ := 0)
      (fun x hx => by simp) hRj0 hRe0 hRv0 hRj hRe hRv
    rw [← Da.hrep] at h
    simp only [norm_zero, mul_zero, zero_add, add_zero] at h
    refine h.trans ?_
    have e : ∀ A' : ℝ, Kd * A' ^ 261 * famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm *
        √(1 + 720 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * gw 1 x) * ‖y‖ =
        c4 * A' ^ 261 * (famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm * ‖y‖) :=
      fun A' => by rw [hc4, ← hM2]; ring
    rw [e]
    exact lift_bound ha0 hc40 (hCsum c4 (by simp)) (by omega) (by positivity) le_rfl
  -- the geometric column `F_a`
  have hFa_bound : ∀ (N : ℝ) (j : ℕ) (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ), 0 ≤ N → N ≤ Kw + KN → j ≤ 19 →
      ‖ψ‖ ≤ N * ((mZero K K' β ν).2.2.2.1 + 1) ^ j →
      ‖ψ (hS.cnFaU.toH ha, hS.cnFaV.toH ha)‖ ≤ 240 * √M4 * (mZero K K' β ν).2.2.2.1 * ‖ψ‖ *
        (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1) →
      ‖ψ (hS.cnFaU.toH ha, hS.cnFaV.toH ha)‖ ≤ (c1 + c2 + c3 + c4 + c5 + c6 + c7) *
        ((mZero K K' β ν).2.2.2.1 + 1) ^ (kn + kb + kb' + 300) *
          (famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm) := by
    intro N j ψ hN hNle hj hψn hb
    refine hb.trans ?_
    have h1 : Pstar (mZero K K' β ν).2.2.2.1 ≤
        480 * ((mZero K K' β ν).2.2.2.1 + 1) * asmP K K' β ν (mZero K K' β ν) ξm :=
      hPstar.trans (mul_le_mul_of_nonneg_right (by linarith only [haA]) hP0.le)
    have hs : 0 ≤ 240 * √M4 := by positivity
    have step : 240 * √M4 * (mZero K K' β ν).2.2.2.1 * ‖ψ‖ *
        (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1) ≤
        240 * √M4 * ((mZero K K' β ν).2.2.2.1 + 1) * (N * ((mZero K K' β ν).2.2.2.1 + 1) ^ j) *
          (famMu K K' ν β * (480 * ((mZero K K' β ν).2.2.2.1 + 1) *
            asmP K K' β ν (mZero K K' β ν) ξm)) := by
      have hPst0 : 0 ≤ Pstar (mZero K K' β ν).2.2.2.1 :=
        le_trans (by positivity) (Pstar_bounds (by linarith only [H.ha])).1
      apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left haA hs) hψn (norm_nonneg _)
        (by positivity)) (mul_le_mul_of_nonneg_left h1 hμ0) (mul_nonneg hμ0 hPst0)
        (mul_nonneg (mul_nonneg hs (by linarith only [hA1]))
          (mul_nonneg hN (pow_nonneg (by linarith only [hA1]) _)))
    refine step.trans ?_
    have e : ∀ A' : ℝ, 240 * √M4 * A' * (N * A' ^ j) *
        (famMu K K' ν β * (480 * A' * asmP K K' β ν (mZero K K' β ν) ξm)) =
        (115200 * √M4 * N) * A' ^ (j + 2) *
          (famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm) := fun A' => by ring
    rw [e]
    have hc : 115200 * √M4 * N ≤ c5 := by
      rw [hc5]; exact mul_le_mul_of_nonneg_left hNle (by positivity)
    exact lift_bound ha0 (mul_nonneg (by positivity) hN) (hc.trans (hCsum c5 (by simp)))
      (by omega) (mul_nonneg hμ0 hP0.le) le_rfl
  have hFas : ‖ψs (hS.cnFaU.toH ha, hS.cnFaV.toH ha)‖ ≤ (c1 + c2 + c3 + c4 + c5 + c6 + c7) *
      ((mZero K K' β ν).2.2.2.1 + 1) ^ (kn + kb + kb' + 300) *
        (famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm) := by
    obtain ⟨-, -, hb⟩ := hFrow ha Ps lamS ψs Ds.hPE Ds.hPF Ds.hPμ Ds.hψe Ds.hlam
    rw [← hM4] at hb
    exact hFa_bound Kw 18 ψs hKw0 (by linarith only [hKN]) (by norm_num) hψs hb
  have hFaa : ‖ψa (hS.cnFaU.toH ha, hS.cnFaV.toH ha)‖ ≤ (c1 + c2 + c3 + c4 + c5 + c6 + c7) *
      ((mZero K K' β ν).2.2.2.1 + 1) ^ (kn + kb + kb' + 300) *
        (famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm) := by
    obtain ⟨-, -, hb⟩ := hFrow ha' Pa lamA ψa Da.hPE Da.hPF Da.hPμ Da.hψe Da.hlam
    rw [← hM4] at hb
    exact hFa_bound KN 19 ψa hKN (by linarith only [hKw0]) le_rfl hψa hb
  -- the burning rows
  have hburn : ∀ (V : ℝ → ℝ) (hV : Measurable V) (KV : ℝ) (hK0 : 0 ≤ KV) (hK : ∀ x, |V x| ≤ KV),
      (∀ x, 0 < x → V x ^ 2 ≤ profE K K' β ν (mZero K K' β ν) x) →
      ∀ h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
        ‖ψs (-(mulOp V hV hK0 hK h), ((ν⁻¹ : ℝ) : ℂ) • mulOp V hV hK0 hK h)‖ ≤
          (c1 + c2 + c3 + c4 + c5 + c6 + c7) *
            ((mZero K K' β ν).2.2.2.1 + 1) ^ (kn + kb + kb' + 300) *
              (‖h‖ / asmP K K' β ν (mZero K K' β ν) ξm) ∧
        ‖ψa (-(mulOp V hV hK0 hK h), ((ν⁻¹ : ℝ) : ℂ) • mulOp V hV hK0 hK h)‖ ≤
          (c1 + c2 + c3 + c4 + c5 + c6 + c7) *
            ((mZero K K' β ν).2.2.2.1 + 1) ^ (kn + kb + kb' + 300) * (famMu K K' ν β * ‖h‖) := by
    intro V hV KV hK0 hK hVE h
    have hPst0 : 0 < Pstar (mZero K K' β ν).2.2.2.1 :=
      lt_of_lt_of_le (by positivity) (Pstar_bounds (by linarith only [H.ha])).1
    have hApow : ∀ j : ℕ, 1 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ j := fun j => one_le_pow₀ hA1
    constructor
    · have hVE' : ∀ x, 0 < x → V x ^ 2 ≤ Ps.E x := by rw [Ds.hPE]; exact hVE
      have h1 := burn_pair_le ha Ds.hwu Ds.hwv hV hK0 hK hVE' ν⁻¹ hIs h
      rw [Ds.hrep]
      refine h1.trans ?_
      -- `√(∫) ≤ (1 + K_b)(a + 1)^{k_b}/P_*`
      have hI0 : 0 ≤ ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * Ps.E x *
          (-(ouRep ha (wus : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
            ν⁻¹ * (ouRep ha (wvs : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2 := by
        refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
        have hE : 0 ≤ Ps.E x := by rw [Ds.hPE]; exact (H.hE x (le_of_lt hx)).1
        exact mul_nonneg (mul_nonneg (gw_pos _ _).le hE) (sq_nonneg _)
      have hKb0 : 0 ≤ Kb * ((mZero K K' β ν).2.2.2.1 + 1) ^ kb := by
        have := hI0.trans hbs
        have h2 : 0 < Pstar (mZero K K' β ν).2.2.2.1 ^ 2 := by positivity
        exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 h2))
      have hs1 : √(∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * Ps.E x *
          (-(ouRep ha (wus : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
            ν⁻¹ * (ouRep ha (wvs : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2) ≤
          √(Kb₁ * ((mZero K K' β ν).2.2.2.1 + 1) ^ kb) / Pstar (mZero K K' β ν).2.2.2.1 := by
        rw [← Real.sqrt_sq hPst0.le, ← Real.sqrt_div' _ (sq_nonneg _)]
        refine Real.sqrt_le_sqrt (hbs.trans ?_)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKb₁
          (pow_nonneg (by linarith only [hA1]) _)) (sq_nonneg _)
      have hs2 := sqrt_le_poly hKb₁0 (hApow kb)
      have hP' : 1 / Pstar (mZero K K' β ν).2.2.2.1 ≤
          120 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 / asmP K K' β ν (mZero K K' β ν) ξm := by
        rw [div_le_div_iff₀ hPst0 hP0]
        have h1 := hscale.1
        have h2 : (mZero K K' β ν).2.2.2.1 ^ 2 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 :=
          pow_le_pow_left₀ ha0 haA 2
        have h3 := mul_le_mul_of_nonneg_right h2 hPst0.le
        have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 120)
        calc 1 * asmP K K' β ν (mZero K K' β ν) ξm = asmP K K' β ν (mZero K K' β ν) ξm :=
              one_mul _
          _ ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 * Pstar (mZero K K' β ν).2.2.2.1 := h1
          _ = 120 * ((mZero K K' β ν).2.2.2.1 ^ 2 * Pstar (mZero K K' β ν).2.2.2.1) := by ring
          _ ≤ 120 * (((mZero K K' β ν).2.2.2.1 + 1) ^ 2 * Pstar (mZero K K' β ν).2.2.2.1) := h4
          _ = 120 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 * Pstar (mZero K K' β ν).2.2.2.1 := by
              ring
      have hstep : √(Kb₁ * ((mZero K K' β ν).2.2.2.1 + 1) ^ kb) /
          Pstar (mZero K K' β ν).2.2.2.1 * ‖h‖ ≤
          (1 + Kb₁) * ((mZero K K' β ν).2.2.2.1 + 1) ^ kb *
            (120 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 / asmP K K' β ν (mZero K K' β ν) ξm) *
              ‖h‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [div_eq_mul_one_div]
        exact mul_le_mul hs2 hP' (by positivity) (by positivity)
      refine (mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)).trans (hstep.trans ?_)
      have e : ∀ A' : ℝ, (1 + Kb₁) * A' ^ kb *
          (120 * A' ^ 2 / asmP K K' β ν (mZero K K' β ν) ξm) * ‖h‖ =
          c6 * A' ^ (kb + 2) * (‖h‖ / asmP K K' β ν (mZero K K' β ν) ξm) :=
        fun A' => by rw [hc6, pow_add]; ring
      rw [e]
      exact lift_bound ha0 hc60 (hCsum c6 (by simp)) (by omega) (by positivity) le_rfl
    · have hVE' : ∀ x, 0 < x → V x ^ 2 ≤ Pa.E x := by rw [Da.hPE]; exact hVE
      have h1 := burn_pair_le ha' Da.hwu Da.hwv hV hK0 hK hVE' ν⁻¹ hIa h
      rw [Da.hrep]
      refine h1.trans ?_
      have hI0 : 0 ≤ ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * Pa.E x *
          (-(ouRep ha' (wua : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
            ν⁻¹ * (ouRep ha' (wva : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2 := by
        refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
        have hE : 0 ≤ Pa.E x := by rw [Da.hPE]; exact (H.hE x (le_of_lt hx)).1
        exact mul_nonneg (mul_nonneg (gw_pos _ _).le hE) (sq_nonneg _)
      have hs1 : √(∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * Pa.E x *
          (-(ouRep ha' (wua : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
            ν⁻¹ * (ouRep ha' (wva : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2) ≤
          √(Kb₂ * ((mZero K K' β ν).2.2.2.1 + 1) ^ kb') * famMu K K' ν β := by
        rw [← Real.sqrt_sq hμ0, ← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt (hba.trans ?_)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKb₂
          (pow_nonneg (by linarith only [hA1]) _)) (sq_nonneg _)
      have hs2 := sqrt_le_poly hKb₂0 (hApow kb')
      have hstep : √(Kb₂ * ((mZero K K' β ν).2.2.2.1 + 1) ^ kb') * famMu K K' ν β * ‖h‖ ≤
          (1 + Kb₂) * ((mZero K K' β ν).2.2.2.1 + 1) ^ kb' * famMu K K' ν β * ‖h‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs2 hμ0) (norm_nonneg _)
      refine (mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)).trans (hstep.trans ?_)
      have e : ∀ A' : ℝ, (1 + Kb₂) * A' ^ kb' * famMu K K' ν β * ‖h‖ =
          c7 * A' ^ kb' * (famMu K K' ν β * ‖h‖) := fun A' => by rw [hc7]; ring
      rw [e]
      exact lift_bound ha0 hc70 (hCsum c7 (by simp)) (by omega) (by positivity) le_rfl
  exact ⟨ha, Ps, lamS, φs, ψs, wus, wvs, Pa, lamA, φa, ψa, wua, wva, _, V₁, V₂, hS, Ds, hlamS,
    Da, honly, H, r1, r2, r3, r4, hpairD, hprofile, hzero, hFas, hFaa, hburn⟩

end ThermoBlowup
