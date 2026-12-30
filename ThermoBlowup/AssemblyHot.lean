/-
# Theorem `assemblev3:theorem`, Step 7: the hot hypotheses of the adjoint argument

With the maximum scale `P = (2e^{max w}/ν)^{1/2}`, `η = c₀ + P(ξ - 1)`, `E = e^w` and
`q_β = E/(νP²)`, the assembled profile satisfies, with `η_h = 20`, `c_h = 1/400`,
`C_f = 23` and `c_f = 1/50`:

* `assemblev3:H3a`: `q_β(1 - f) ≥ c_h` for `η_h ≤ η ≤ η(2)`;
* `assemblev3:H3b`: `c_hP²(1 + ξ)⁻² ≤ E ≤ 20P²(1 + ξ)⁻²` for `ξ ≥ 2`;
* `assemblev3:H3c`: `f ≤ C_fe^{-c_f(η - η_h)}` for `η_h ≤ η ≤ η(2)`;
* `assemblev3:H3d`: `Ef ≤ e^{-c_fP}(1 + ξ)⁻¹` for `ξ ≥ 2`.

On the reaction portion `f = ϑ(λ(ζ + Δ - s))` with `ζ = c₀ + P_b(ξ - 1)` and `e^w = νP_b²q`,
`q = e^{d - f}/2`; on the hot portion the hot estimates `P_b²/(50ξ²) ≤ E ≤ 6P_b²/ξ²`,
`f ≤ Ae^{-P_b(ξ - R)/20}` and `f ≤ Ae^{-P_b/25}(ξ/2)^{μ/a}` apply; `P/P_b = 1 + O(ε)`
(`assembled_scales`, `scale_ratio`).

Corollary `hotstripv5:referenceinitial` for the assembled profile: with `P ≥ P_b/2`, `(H3c)` gives
`f(x) ≤ 46e^{-c_*P_b(x - 1)}`, `c_* = c_f/2 = 1/100` (`assembled_reference_bound`), and
`reference_initial_ratio` turns it into the ratio bound (`assembled_reference_initial`).
-/
import ThermoBlowup.AssemblyScales
import ThermoBlowup.HotStrip

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-! ### Elementary inequalities -/

/-- `x² ≤ e^{x/100}/5` for `x ≥ 10⁸`. -/
lemma sq_le_exp_div {x : ℝ} (hx : 10 ^ 8 ≤ x) : 5 * x ^ 2 ≤ exp (x / 100) := by
  have h3 := Real.pow_div_factorial_le_exp (x := x / 100) (by positivity) 3
  have hf : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hf] at h3
  have : 5 * x ^ 2 ≤ (x / 100) ^ 3 / 6 := by
    rw [div_pow, le_div_iff₀ (by norm_num)]
    have hx0 : 0 ≤ x ^ 2 := sq_nonneg x
    have e : x ^ 3 = x * x ^ 2 := by ring
    rw [e]
    have : 5 * 6 * 100 ^ 3 * x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hx0
    linarith
  linarith

/-- `(H3a)` on the reaction portion: `q = (P_b/P)²e^{d - f}/2`, `f ≤ 1/100`, `d ≥ 2 log λ - 1/100`. -/
lemma h3a_mid {ν P Pb F D L : ℝ} (hν0 : 0 < ν) (hPb : 0 < Pb) (hP0 : 0 < P)
    (hPhi : P ≤ 101 / 100 * Pb) (hF : F ≤ 1 / 100) (hD : 2 * L - 1 / 100 ≤ D)
    (hL : -(1 / 9) ≤ L) :
    1 / 400 ≤ ν * Pb ^ 2 / 2 * exp (D - F) / (ν * P ^ 2) * (1 - F) := by
  have he : 3 / 4 ≤ exp (D - F) := by
    have := Real.add_one_le_exp (D - F); linarith
  have e : ν * Pb ^ 2 / 2 * exp (D - F) / (ν * P ^ 2) = exp (D - F) / 2 * (Pb ^ 2 / P ^ 2) := by
    field_simp
  rw [e]
  have hPr : 9 / 10 ≤ Pb ^ 2 / P ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : P ^ 2 ≤ (101 / 100 * Pb) ^ 2 := pow_le_pow_left₀ hP0.le hPhi 2
    nlinarith
  have h1 : 3 / 8 * (9 / 10) ≤ exp (D - F) / 2 * (Pb ^ 2 / P ^ 2) :=
    mul_le_mul (by linarith) hPr (by norm_num) (by positivity)
  have h2 : 0 ≤ exp (D - F) / 2 * (Pb ^ 2 / P ^ 2) := by positivity
  have h3 : 3 / 8 * (9 / 10) * (99 / 100) ≤ exp (D - F) / 2 * (Pb ^ 2 / P ^ 2) * (1 - F) :=
    mul_le_mul h1 (by linarith) (by norm_num) h2
  linarith

/-- `(H3a)` on the hot portion: `E ≥ P_b²/(50ξ²)`, `ξ ≤ 2`, `f ≤ 1/100`. -/
lemma h3a_hot {ν P Pb E f ξ : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hPb : 0 < Pb) (hP0 : 0 < P)
    (hPhi : P ≤ 101 / 100 * Pb) (hξ0 : 0 < ξ) (hξ2 : ξ ≤ 2) (hE : Pb ^ 2 / (50 * ξ ^ 2) ≤ E)
    (hf : f ≤ 1 / 100) : 1 / 400 ≤ E / (ν * P ^ 2) * (1 - f) := by
  have hE2 : Pb ^ 2 / 200 ≤ E := by
    refine le_trans ?_ hE
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    nlinarith
  have hq : Pb ^ 2 / 200 / (ν * P ^ 2) ≤ E / (ν * P ^ 2) :=
    div_le_div_of_nonneg_right hE2 (by positivity)
  have hq2 : 1 / 250 ≤ Pb ^ 2 / 200 / (ν * P ^ 2) := by
    rw [div_div, le_div_iff₀ (by positivity)]
    have h1 : P ^ 2 ≤ (101 / 100 * Pb) ^ 2 := pow_le_pow_left₀ hP0.le hPhi 2
    have h2 : ν * P ^ 2 ≤ P ^ 2 := by nlinarith [sq_nonneg P]
    nlinarith
  have h3 : 1 / 250 * (99 / 100) ≤ E / (ν * P ^ 2) * (1 - f) :=
    mul_le_mul (hq2.trans hq) (by linarith) (by norm_num) (by linarith)
  linarith

/-- `(H3b)`: `P_b²/(50ξ²) ≤ E ≤ 6P_b²/ξ²` and `P ≈ P_b` give the bounds in `(1 + ξ)⁻²`. -/
lemma h3b {P Pb E ξ : ℝ} (hPb : 0 < Pb) (hP0 : 0 < P) (hPlo : 99 / 100 * Pb ≤ P)
    (hPhi : P ≤ 101 / 100 * Pb) (hξ : 2 ≤ ξ) (hE1 : Pb ^ 2 / (50 * ξ ^ 2) ≤ E)
    (hE2 : E ≤ 6 * Pb ^ 2 / ξ ^ 2) :
    P ^ 2 / (400 * (1 + ξ) ^ 2) ≤ E ∧ E ≤ 20 * P ^ 2 / (1 + ξ) ^ 2 := by
  have hξ0 : 0 < ξ := by linarith
  have hq1 : ξ ^ 2 ≤ (1 + ξ) ^ 2 := pow_le_pow_left₀ hξ0.le (by linarith) 2
  have hq2 : (1 + ξ) ^ 2 ≤ 9 / 4 * ξ ^ 2 := by nlinarith
  have hP2 : P ^ 2 ≤ (101 / 100 * Pb) ^ 2 := pow_le_pow_left₀ hP0.le hPhi 2
  have hP3 : (99 / 100 * Pb) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by positivity) hPlo 2
  constructor
  · refine le_trans ?_ hE1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : P ^ 2 * (50 * ξ ^ 2) ≤ (101 / 100 * Pb) ^ 2 * (50 * (1 + ξ) ^ 2) :=
      mul_le_mul hP2 (by linarith) (by positivity) (by positivity)
    nlinarith
  · refine hE2.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 6 * Pb ^ 2 * (1 + ξ) ^ 2 ≤ 6 * Pb ^ 2 * (9 / 4 * ξ ^ 2) :=
      mul_le_mul_of_nonneg_left hq2 (by positivity)
    have h2 : 6 * Pb ^ 2 * (9 / 4 * ξ ^ 2) ≤ 20 * ((99 / 100 * Pb) ^ 2) * ξ ^ 2 := by nlinarith
    have h3 : 20 * ((99 / 100 * Pb) ^ 2) * ξ ^ 2 ≤ 20 * P ^ 2 * ξ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hP3 (by norm_num : (0 : ℝ) ≤ 20)
      exact mul_le_mul_of_nonneg_right this (sq_nonneg ξ)
    linarith

/-- `(H3d)`: `E ≤ 6P_b²/ξ²`, `f ≤ e^{-P_b/25}ξ/2` and `P ≤ 1.01P_b`, `P_b ≥ 10⁸`. -/
lemma h3d {P Pb E f ξ : ℝ} (hPb : 10 ^ 8 ≤ Pb) (hPhi : P ≤ 101 / 100 * Pb) (hξ : 2 ≤ ξ)
    (hE2 : E ≤ 6 * Pb ^ 2 / ξ ^ 2) (hf0 : 0 ≤ f) (hf : f ≤ exp (-(Pb / 25)) * (ξ / 2)) :
    E * f ≤ exp (-(P / 50)) / (1 + ξ) := by
  have hξ0 : 0 < ξ := by linarith
  have hPb0 : 0 < Pb := by linarith
  have hEf : E * f ≤ 6 * Pb ^ 2 / ξ ^ 2 * (exp (-(Pb / 25)) * (ξ / 2)) :=
    mul_le_mul hE2 hf hf0 (by positivity)
  have h3 : 6 * Pb ^ 2 / ξ ^ 2 * (exp (-(Pb / 25)) * (ξ / 2)) =
      3 * Pb ^ 2 * exp (-(Pb / 25)) / ξ := by field_simp; ring
  have h4 : 3 * Pb ^ 2 * exp (-(Pb / 25)) / ξ ≤ 9 / 2 * Pb ^ 2 * exp (-(Pb / 25)) / (1 + ξ) := by
    rw [div_le_div_iff₀ hξ0 (by linarith)]
    have : 0 ≤ Pb ^ 2 * exp (-(Pb / 25)) := by positivity
    nlinarith
  have h5 : 9 / 2 * Pb ^ 2 * exp (-(Pb / 25)) ≤ exp (-(P / 50)) := by
    have h6 := sq_le_exp_div hPb
    have h7 : exp (Pb / 100) * exp (-(Pb / 25)) ≤ exp (-(P / 50)) := by
      rw [← exp_add]; apply exp_le_exp.mpr; linarith
    have h8 : 9 / 2 * Pb ^ 2 * exp (-(Pb / 25)) ≤ exp (Pb / 100) * exp (-(Pb / 25)) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le; linarith [sq_nonneg Pb]
    linarith
  have h6 : 9 / 2 * Pb ^ 2 * exp (-(Pb / 25)) / (1 + ξ) ≤ exp (-(P / 50)) / (1 + ξ) :=
    div_le_div_of_nonneg_right h5 (by linarith)
  linarith

/-- `e^{-10} ≤ 1/1000`. -/
lemma exp_neg_ten_le : exp (-10 : ℝ) ≤ 1 / 1000 := by
  have h6 := Real.pow_div_factorial_le_exp (x := (10 : ℝ)) (by norm_num) 6
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hf] at h6
  rw [Real.exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
  norm_num at h6 ⊢
  linarith

variable {K K' : ℝ → ℝ → ℝ}

/-- The maximum scale `P = (2e^{w(ξ_m)}/ν)^{1/2}`. -/
noncomputable def asmP (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) (y : V5) (ξm : ℝ) : ℝ :=
  √(2 * exp (asmW K K' β ν y ξm) / ν)


/-- `(H3c)` on the reaction portion: `f ≤ 2e^{-(0.9ζ - 1)/√2}` with `ζ - c₀ ≥ 0.99(η - c₀)`. -/
lemma h3c_mid {ζ η c F : ℝ} (hc : |c| ≤ 5 / 4) (hη : 20 ≤ η) (hζ : c + 99 / 100 * (η - c) ≤ ζ)
    (hF : F ≤ 2 * exp (-((9 / 10 * ζ - 1) / √2))) : F ≤ 23 * exp (-((η - 20) / 50)) := by
  have hcb := abs_le.mp hc
  have hs2 : √2 < 1415 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs20 : 0 < √2 := by positivity
  have hX : 0 < 9 / 10 * ζ - 1 := by nlinarith
  have h1 : (9 / 10 * ζ - 1) / (1415 / 1000) ≤ (9 / 10 * ζ - 1) / √2 :=
    div_le_div_of_nonneg_left hX.le hs20 hs2.le
  have h2 : (η - 20) / 50 ≤ (9 / 10 * ζ - 1) / (1415 / 1000) := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
  have h3 : exp (-((9 / 10 * ζ - 1) / √2)) ≤ exp (-((η - 20) / 50)) := by
    apply exp_le_exp.mpr; linarith
  have h4 := exp_pos (-((η - 20) / 50))
  linarith

/-- `(H3c)` on the hot portion: `f ≤ Ae^{-u/20}`, `A ≤ 2e^{-0.9(Z - 1)/√2}`,
`η - c₀ ≤ 1.01(Z - c₀ + u)`. -/
lemma h3c_hot {Z u η c A f : ℝ} (hc : |c| ≤ 5 / 4) (hZ : 100 ≤ Z) (hu : 0 ≤ u)
    (hη : η - c ≤ 101 / 100 * (Z - c + u)) (hA : A ≤ 2 * exp (-(9 / 10 * (Z - 1) / √2)))
    (hf : f ≤ A * exp (-(u / 20))) : f ≤ 23 * exp (-((η - 20) / 50)) := by
  have hcb := abs_le.mp hc
  have hs2 : √2 < 1415 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs20 : 0 < √2 := by positivity
  have h1 : 9 / 10 * (Z - 1) / (1415 / 1000) ≤ 9 / 10 * (Z - 1) / √2 :=
    div_le_div_of_nonneg_left (by nlinarith) hs20 hs2.le
  have h2 : A * exp (-(u / 20)) ≤ 2 * exp (-(9 / 10 * (Z - 1) / √2)) * exp (-(u / 20)) :=
    mul_le_mul_of_nonneg_right hA (exp_pos _).le
  have h3 : 2 * exp (-(9 / 10 * (Z - 1) / √2)) * exp (-(u / 20)) =
      2 * exp (-(9 / 10 * (Z - 1) / √2) + -(u / 20)) := by rw [mul_assoc, ← exp_add]
  have h4 : exp (-(9 / 10 * (Z - 1) / √2) + -(u / 20)) ≤ exp (-((η - 20) / 50)) := by
    apply exp_le_exp.mpr
    have h5 : (η - 20) / 50 ≤ 9 / 10 * (Z - 1) / (1415 / 1000) + u / 20 := by
      rw [div_le_iff₀ (by norm_num)]
      have : 9 / 10 * (Z - 1) / (1415 / 1000) = 900 / 1415 * (Z - 1) := by ring
      rw [this]
      nlinarith
    linarith
  have h6 := exp_pos (-((η - 20) / 50))
  linarith

set_option maxHeartbeats 16000000 in
/-- **Theorem `assemblev3:theorem`, Step 7 (`assemblev3:H3a`–`assemblev3:H3d`)** with `η_h = 20`,
`c_h = 1/400`, `C_f = 23`, `c_f = 1/50`, the maximum scale `P = (2e^{max w}/ν)^{1/2}` and
`η = c₀ + P(ξ - 1)`; also `0.99P_b ≤ P ≤ 1.01P_b`. -/
theorem assembled_hot_hyp (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        -- the equivalence of the scales
        (0 < Pstar y.2.2.2.1 ∧ 99 / 100 * Pstar y.2.2.2.1 ≤ asmP K K' β ν y ξm ∧
          asmP K K' β ν y ξm ≤ 101 / 100 * Pstar y.2.2.2.1) ∧
        -- `assemblev3:H3a`
        (∀ ξ, 20 ≤ innerC0 + asmP K K' β ν y ξm * (ξ - 1) → ξ ≤ 2 →
          1 / 400 ≤ exp (asmW K K' β ν y ξ) / (ν * asmP K K' β ν y ξm ^ 2) *
            (1 - asmF K K' β ν y ξ)) ∧
        -- `assemblev3:H3b`
        (∀ ξ ≥ 2, asmP K K' β ν y ξm ^ 2 / (400 * (1 + ξ) ^ 2) ≤ exp (asmW K K' β ν y ξ) ∧
          exp (asmW K K' β ν y ξ) ≤ 20 * asmP K K' β ν y ξm ^ 2 / (1 + ξ) ^ 2) ∧
        -- `assemblev3:H3c`
        (∀ ξ, 20 ≤ innerC0 + asmP K K' β ν y ξm * (ξ - 1) → ξ ≤ 2 →
          asmF K K' β ν y ξ ≤ 23 * exp (-((innerC0 + asmP K K' β ν y ξm * (ξ - 1) - 20) / 50))) ∧
        -- `assemblev3:H3d`
        (∀ ξ ≥ 2, exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ ≤
          exp (-(asmP K K' β ν y ξm / 50)) / (1 + ξ)) := by
  obtain ⟨βI, hI⟩ := input_facts hF
  obtain ⟨βS, hS⟩ := assembled_scales hF
  refine ⟨max βI βS, ?_⟩
  intro β hβ ν hν y hy hG
  have I := hI β (le_trans (le_max_left _ _) hβ) ν hν
  have S := I.S
  have hb := S.β_pos
  have hν0 : 0 < ν := by linarith [hν.1]
  have hν1 := hν.2
  have hZ := S.Z_pos
  have hZg := S.Z_ge
  obtain ⟨h1, h2, hz, ha, -, -⟩ := I.box_mem hy
  have ha0 : 0 < y.2.2.2.1 := S.a_pos ha
  have hP : 0 < Pstar y.2.2.2.1 := Pstar_pos ha0
  have hε0 := S.ε_pos
  have hc := innerC0_bounds
  have hcabs : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  -- the maximum and the scale
  obtain ⟨-, -, ξm, hξm0, hmax, hδ⟩ := hS β (le_trans (le_max_right _ _) hβ) ν hν y hy hG
  have hδ1 : 10 ^ 28 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)) ≤ 1 / 100 := by
    have h := S.small
    have hZ5 : 10 ^ 4 ≤ cutZ β ^ 5 := by
      have h1' : (1 : ℝ) ≤ cutZ β := S.Z_one
      calc (10 : ℝ) ^ 4 ≤ cutZ β := by linarith
        _ = cutZ β ^ 1 := (pow_one _).symm
        _ ≤ cutZ β ^ 5 := pow_le_pow_right₀ h1' (by norm_num)
    have : 10 ^ 25 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)) * 10 ^ 4 ≤
        10 ^ 25 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)) * cutZ β ^ 5 :=
      mul_le_mul_of_nonneg_left hZ5 (by positivity)
    nlinarith
  have hratio : |asmP K K' β ν y ξm / Pstar y.2.2.2.1 - 1| ≤ 1 / 100 :=
    (scale_ratio hν0 hP (by linarith) hδ).trans hδ1
  have hPP := abs_le.mp hratio
  have hP0 : 0 < asmP K K' β ν y ξm := by
    have : 99 / 100 ≤ asmP K K' β ν y ξm / Pstar y.2.2.2.1 := by linarith
    have := (le_div_iff₀ hP).mp this
    nlinarith
  have hPlo : 99 / 100 * Pstar y.2.2.2.1 ≤ asmP K K' β ν y ξm := by
    have : 99 / 100 ≤ asmP K K' β ν y ξm / Pstar y.2.2.2.1 := by linarith
    rwa [le_div_iff₀ hP] at this
  have hPhi : asmP K K' β ν y ξm ≤ 101 / 100 * Pstar y.2.2.2.1 := by
    have : asmP K K' β ν y ξm / Pstar y.2.2.2.1 ≤ 101 / 100 := by linarith
    rwa [div_le_iff₀ hP] at this
  -- the regional pieces
  have hμ := I.hμ _ ha _ hz
  have hreg := I.hotBox.reg ha hμ.1 hμ.2 h1 h2
  obtain ⟨-, -, -, -, -, -, -, -, -, hμa4, -, -⟩ := hreg.facts
  obtain ⟨-, -, -, -, -, -, hHE, hHpos, hHf12, hHf2, -⟩ := hotSol_spec hreg
  have hHE' : ∀ x ≥ aR β y, Pstar y.2.2.2.1 ^ 2 / (50 * x ^ 2) ≤ exp ((hPiece K β ν y).2.2.1 x) ∧
      exp ((hPiece K β ν y).2.2.1 x) ≤ 6 * Pstar y.2.2.2.1 ^ 2 / x ^ 2 := hHE
  have hHpos' : ∀ x ≥ aR β y, 0 < (hPiece K β ν y).1 x := hHpos
  have hHf12' : ∀ x ∈ Icc (aR β y) 2, (hPiece K β ν y).1 x ≤
      hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 * (x - aR β y) / 20)) := hHf12
  have hHf2' : ∀ x ≥ 2, (hPiece K β ν y).1 x ≤ hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 / 25)) *
      (x / 2) ^ (mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1) := hHf2
  have hMid := zoneAt_spec hreg
  unfold ZoneOut at hMid
  obtain ⟨-, -, -, -, -, hMpt, -, -⟩ := hMid
  have hMpt' : ∀ η ∈ Icc (-cutZ β) (cutZ β), 0 < (mPiece K β ν y).1 η ∧
      (mPiece K β ν y).2.1 η < 0 ∧
      |(mPiece K β ν y).2.2.1 η - 2 * log y.1| ≤
        2 * (3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) ∧
      |(mPiece K β ν y).2.2.2 η| ≤
        (3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) / cutZ β ∧
      ∃ Δ, (mPiece K β ν y).1 η = innerTheta (y.1 * (η + Δ - y.2.1)) ∧
        |Δ| ≤ 70 * (3 * 10 ^ 9 + 5) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) * cutZ β := hMpt
  -- the interfaces
  have hPbig : 10 ^ 8 ≤ Pstar y.2.2.2.1 := by
    have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ S.Z_one
    have h3 := S.hPc₁
    have hac := S.ac_ge
    have hPc := (S.hPwin _ ha).1
    have hbig := S.hbig
    have h4 : β * 10 ^ 6 ≤ β * mAc K K' β ν := mul_le_mul_of_nonneg_left hac hb.le
    linarith
  have hZP : cutZ β + 2 ≤ Pstar y.2.2.2.1 := by
    have h7 : cutZ β ≤ cutZ β ^ 7 := by
      calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
        _ ≤ cutZ β ^ 7 := pow_le_pow_right₀ S.Z_one (by norm_num)
    have h3 := S.hPc₁
    have hac := S.ac_ge
    have hPc := (S.hPwin _ ha).1
    have hbig := S.hbig
    have h70 : (0 : ℝ) ≤ cutZ β ^ 7 := by positivity
    have h4 : β * 10 ^ 6 ≤ β * mAc K K' β ν := mul_le_mul_of_nonneg_left hac hb.le
    linarith
  have hℓ1 : aEll β y < 1 := by
    unfold aEll ellZ
    have : 0 < (cutZ β + innerC0) / Pstar y.2.2.2.1 := div_pos (by linarith) hP
    linarith
  have hℓR : aEll β y < aR β y := by
    unfold aEll ellZ aR hotR
    have : -(cutZ β + innerC0) / Pstar y.2.2.2.1 < (cutZ β - innerC0) / Pstar y.2.2.2.1 :=
      div_lt_div_of_pos_right (by linarith) hP
    rw [neg_div] at this; linarith
  have hR2 : aR β y < 2 := by
    unfold aR hotR
    have : (cutZ β - innerC0) / Pstar y.2.2.2.1 < 1 := by rw [div_lt_one hP]; linarith
    linarith
  have hηR : innerC0 + Pstar y.2.2.2.1 * (aR β y - 1) = cutZ β := by
    unfold aR hotR; field_simp; ring
  have hηℓ : innerC0 + Pstar y.2.2.2.1 * (aEll β y - 1) = -cutZ β := by
    unfold aEll ellZ; field_simp; ring
  have hηmem : ∀ ξ, aEll β y < ξ → ξ ≤ aR β y →
      innerC0 + Pstar y.2.2.2.1 * (ξ - 1) ∈ Icc (-cutZ β) (cutZ β) := by
    intro ξ h h'
    constructor
    · rw [← hηℓ]
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right h.le 1) hP.le; linarith
    · rw [← hηR]
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right h' 1) hP.le; linarith
  -- the profile on the regions
  have fmid : ∀ ξ, aEll β y < ξ → ξ ≤ aR β y →
      asmF K K' β ν y ξ = (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) :=
    fun ξ h h' => glue3_mid h h'
  have wmid : ∀ ξ, aEll β y < ξ → ξ ≤ aR β y →
      asmW K K' β ν y ξ = log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
        (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) +
        (mPiece K β ν y).2.2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) :=
    fun ξ h h' => glue3_mid h h'
  have fhot : ∀ ξ, aR β y < ξ → asmF K K' β ν y ξ = (hPiece K β ν y).1 ξ :=
    fun ξ h => glue3_right hℓR.le h
  have whot : ∀ ξ, aR β y < ξ → asmW K K' β ν y ξ = (hPiece K β ν y).2.2.1 ξ :=
    fun ξ h => glue3_right hℓR.le h
  -- smallness of the middle errors
  have hzE := S.zEps_le ha
  have hsm := S.small
  have hZ5 : cutZ β ≤ cutZ β ^ 5 := by
    calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
      _ ≤ cutZ β ^ 5 := pow_le_pow_right₀ S.Z_one (by norm_num)
  have hεZ5 : (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)) * cutZ β ≤
      (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)) * cutZ β ^ 5 :=
    mul_le_mul_of_nonneg_left hZ5 hε0.le
  have hεZ : 70 * (3 * 10 ^ 9 + 5) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) * cutZ β ≤ 1 / 10 := by
    have h1' : 70 * (3 * 10 ^ 9 + 5) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) * cutZ β ≤
        70 * (3 * 10 ^ 9 + 5) * (32 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν))) *
          cutZ β := by
      apply mul_le_mul_of_nonneg_right _ hZ.le
      exact mul_le_mul_of_nonneg_left hzE (by norm_num)
    nlinarith
  have hdE : 2 * (3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) ≤ 1 / 100 := by
    have h1' : 2 * (3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) ≤
        2 * (3 * 10 ^ 9 + 13) * (32 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν))) :=
      mul_le_mul_of_nonneg_left hzE (by norm_num)
    have : (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)) ≤
        (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)) * cutZ β ^ 5 := by
      have h1'' : 1 ≤ cutZ β ^ 5 := one_le_pow₀ S.Z_one
      exact le_mul_of_one_le_right hε0.le h1''
    nlinarith
  have hlam0 : 0 < y.1 := by linarith [h1.1]
  have hloglam : -(1 / 9) ≤ log y.1 := by
    have := Real.one_sub_inv_le_log_of_pos hlam0
    have h3 : y.1⁻¹ ≤ 10 / 9 := by
      rw [inv_le_comm₀ hlam0 (by norm_num)]; linarith [h1.1]
    linarith
  -- the middle fuel decays
  have hs20 : 0 < √2 := by positivity
  have Fdecay : ∀ ξ, aEll β y < ξ → ξ ≤ aR β y → 17 ≤ innerC0 + Pstar y.2.2.2.1 * (ξ - 1) →
      (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) ≤
        2 * exp (-((9 / 10 * (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) - 1) / √2)) := by
    intro ξ h h' hζ
    obtain ⟨-, -, -, -, Δ, hFΔ, hΔ⟩ := hMpt' _ (hηmem ξ h h')
    have hΔ' : |Δ| ≤ 1 / 10 := hΔ.trans hεZ
    have hΔb := abs_le.mp hΔ'
    rw [hFΔ]
    obtain ⟨ζ, hζdef⟩ : ∃ x, x = innerC0 + Pstar y.2.2.2.1 * (ξ - 1) := ⟨_, rfl⟩
    rw [← hζdef] at hζ ⊢
    have hpos : 0 ≤ ζ + Δ - y.2.1 := by linarith [h2.2]
    have hT : 9 / 10 * ζ - 1 ≤ y.1 * (ζ + Δ - y.2.1) := by
      have := mul_le_mul_of_nonneg_right h1.1 hpos
      nlinarith [h2.2]
    have hT0 : 0 ≤ y.1 * (ζ + Δ - y.2.1) := by linarith
    have := innerTheta_le_two_exp hT0
    have h3 : exp (-(y.1 * (ζ + Δ - y.2.1) / √2)) ≤ exp (-((9 / 10 * ζ - 1) / √2)) := by
      apply exp_le_exp.mpr
      have := div_le_div_of_nonneg_right hT hs20.le
      linarith
    linarith
  -- `ζ` versus `η`
  have hξ1 : ∀ ξ, 20 ≤ innerC0 + asmP K K' β ν y ξm * (ξ - 1) → 1 ≤ ξ := by
    intro ξ hξ
    by_contra hlt
    have : asmP K K' β ν y ξm * (ξ - 1) < 0 := mul_neg_of_pos_of_neg hP0 (by linarith)
    linarith [hc.2]
  have hζη : ∀ ξ, 1 ≤ ξ → 99 / 100 * (asmP K K' β ν y ξm * (ξ - 1)) ≤
      Pstar y.2.2.2.1 * (ξ - 1) ∧
      asmP K K' β ν y ξm * (ξ - 1) ≤ 101 / 100 * (Pstar y.2.2.2.1 * (ξ - 1)) := by
    intro ξ hξ
    have h0 : 0 ≤ ξ - 1 := by linarith
    have k1 := mul_le_mul_of_nonneg_right hPhi h0
    constructor
    · have : 99 / 100 * asmP K K' β ν y ξm ≤ Pstar y.2.2.2.1 := by linarith
      have := mul_le_mul_of_nonneg_right this h0
      linarith
    · linarith
  -- the hot fuel is small
  have hAl := hotA_le S.Z_one h1 h2
  have hA6 : hotA β y.1 y.2.1 ≤ 1 / 100 := by
    have he := S.hexpA
    have h3 : 3 / β ^ 3 ≤ 3 / β := by
      apply div_le_div_of_nonneg_left (by norm_num) hb
      calc β = β ^ 1 := (pow_one β).symm
        _ ≤ β ^ 3 := pow_le_pow_right₀ S.hβ (by norm_num)
    have h4 : 3 / β ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ hb (by norm_num)]
      have := S.hbig
      have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ S.Z_one
      nlinarith
    linarith
  have hA0 : 0 < hotA β y.1 y.2.1 := innerTheta_pos _
  refine ⟨ξm, hξm0, hmax, ⟨hP, hPlo, hPhi⟩, ?_, ?_, ?_, ?_⟩
  -- `assemblev3:H3a`
  · intro ξ hη hξ2
    have hξ1' := hξ1 ξ hη
    have hℓξ : aEll β y < ξ := lt_of_lt_of_le hℓ1 hξ1'
    obtain ⟨hz1, -⟩ := hζη ξ hξ1'
    rcases le_or_gt ξ (aR β y) with h | h
    · have hζ : 17 ≤ innerC0 + Pstar y.2.2.2.1 * (ξ - 1) := by linarith [hc.1, hc.2]
      rw [fmid ξ hℓξ h, wmid ξ hℓξ h]
      have hF := Fdecay ξ hℓξ h hζ
      obtain ⟨-, -, hd, -, -⟩ := hMpt' _ (hηmem ξ hℓξ h)
      have hdb := (abs_le.mp (hd.trans hdE)).1
      have hFs : (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) ≤ 1 / 100 := by
        have hs2 : √2 < 1415 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have h3 : exp (-((9 / 10 * (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) - 1) / √2)) ≤
            exp (-10) := by
          apply exp_le_exp.mpr
          have : 10 * √2 ≤ 9 / 10 * (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) - 1 := by linarith
          rw [neg_le_neg_iff, le_div_iff₀ hs20]; linarith
        have := exp_neg_ten_le
        linarith
      have hexp : exp (log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
          (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) +
          (mPiece K β ν y).2.2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))) =
          ν * Pstar y.2.2.2.1 ^ 2 / 2 * exp ((mPiece K β ν y).2.2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) -
            (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))) := by
        rw [show log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
            (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) +
            (mPiece K β ν y).2.2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) =
            log (ν * Pstar y.2.2.2.1 ^ 2 / 2) +
              ((mPiece K β ν y).2.2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) -
                (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))) by ring,
          exp_add, exp_log (by positivity)]
      rw [hexp]
      exact h3a_mid hν0 hP hP0 hPhi hFs (by linarith) hloglam
    · rw [fhot ξ h, whot ξ h]
      have hξ0 : 0 < ξ := by linarith
      have hf := hHf12' ξ ⟨h.le, hξ2⟩
      have hexpf : exp (-(Pstar y.2.2.2.1 * (ξ - aR β y) / 20)) ≤ 1 := by
        apply exp_le_one_iff.mpr
        have : 0 ≤ Pstar y.2.2.2.1 * (ξ - aR β y) := mul_nonneg hP.le (by linarith)
        linarith
      have hfs : (hPiece K β ν y).1 ξ ≤ 1 / 100 := by
        have := mul_le_mul_of_nonneg_left hexpf hA0.le
        linarith
      exact h3a_hot hν0 hν1 hP hP0 hPhi hξ0 hξ2 (hHE' ξ h.le).1 hfs
  -- `assemblev3:H3b`
  · intro ξ hξ
    have hRξ : aR β y < ξ := by linarith
    rw [whot ξ hRξ]
    exact h3b hP hP0 hPlo hPhi hξ (hHE' ξ hRξ.le).1 (hHE' ξ hRξ.le).2
  -- `assemblev3:H3c`
  · intro ξ hη hξ2
    have hξ1' := hξ1 ξ hη
    have hℓξ : aEll β y < ξ := lt_of_lt_of_le hℓ1 hξ1'
    obtain ⟨hz1, hz2⟩ := hζη ξ hξ1'
    rcases le_or_gt ξ (aR β y) with h | h
    · have hζ : 17 ≤ innerC0 + Pstar y.2.2.2.1 * (ξ - 1) := by linarith [hc.1, hc.2]
      rw [fmid ξ hℓξ h]
      exact h3c_mid hcabs hη (by linarith) (Fdecay ξ hℓξ h hζ)
    · rw [fhot ξ h]
      have hu : 0 ≤ Pstar y.2.2.2.1 * (ξ - aR β y) := mul_nonneg hP.le (by linarith)
      have hζR : Pstar y.2.2.2.1 * (ξ - 1) = cutZ β - innerC0 + Pstar y.2.2.2.1 * (ξ - aR β y) := by
        have e : Pstar y.2.2.2.1 * (ξ - 1) =
            Pstar y.2.2.2.1 * (aR β y - 1) + Pstar y.2.2.2.1 * (ξ - aR β y) := by ring
        rw [e]; linarith [hηR]
      have hf := hHf12' ξ ⟨h.le, hξ2⟩
      have hf' : (hPiece K β ν y).1 ξ ≤ hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 * (ξ - aR β y) / 20)) :=
        hf
      refine h3c_hot (Z := cutZ β) (u := Pstar y.2.2.2.1 * (ξ - aR β y)) hcabs (by linarith) hu
        ?_ hAl ?_
      · have : innerC0 + asmP K K' β ν y ξm * (ξ - 1) - innerC0 =
            asmP K K' β ν y ξm * (ξ - 1) := by ring
        rw [this]; linarith
      · have e : -(Pstar y.2.2.2.1 * (ξ - aR β y) / 20) = -(Pstar y.2.2.2.1 * (ξ - aR β y) / 20) := rfl
        exact hf'
  -- `assemblev3:H3d`
  · intro ξ hξ
    have hRξ : aR β y < ξ := by linarith
    rw [whot ξ hRξ, fhot ξ hRξ]
    have hξ0 : 0 < ξ := by linarith
    have hμa : mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1 ≤ 1 := by
      rw [div_le_one ha0]; linarith
    have hpow : (ξ / 2) ^ (mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1) ≤ ξ / 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ ξ / 2) hμa
      rwa [Real.rpow_one] at this
    have hpow0 : 0 ≤ (ξ / 2) ^ (mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1) :=
      Real.rpow_nonneg (by linarith) _
    have hf' : (hPiece K β ν y).1 ξ ≤ exp (-(Pstar y.2.2.2.1 / 25)) * (ξ / 2) := by
      have h3 : hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 / 25)) *
          (ξ / 2) ^ (mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1) ≤
          1 * exp (-(Pstar y.2.2.2.1 / 25)) * (ξ / 2) := by
        apply mul_le_mul _ hpow hpow0 (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
      have := hHf2' ξ hξ
      linarith
    exact h3d hPbig hPhi hξ (hHE' ξ hRξ.le).2 (hHpos' ξ hRξ.le).le hf'


/-- **Corollary `hotstripv5:referenceinitial`, the reference bound in the differentiable scale.**
From `(assemblev3:H3c)` and `P ≥ P_b/2` (`x ≥ 1`): `f(x) ≤ 46e^{-c_*P_b(x - 1)}` with
`c_* = c_f/2 = 1/100`, wherever `P_b(x - 1) ≥ 22` and `x ≤ 2`. -/
theorem assembled_reference_bound (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 → 0 < Pstar y.2.2.2.1 ∧
      ∀ x, 22 ≤ Pstar y.2.2.2.1 * (x - 1) → x ≤ 2 →
        asmF K K' β ν y x ≤ 46 * exp (-(1 / 100 * (Pstar y.2.2.2.1 * (x - 1)))) := by
  obtain ⟨β₀, h⟩ := assembled_hot_hyp hF
  refine ⟨β₀, fun β hβ ν hν y hy hG => ?_⟩
  obtain ⟨ξm, -, -, ⟨hP, hPlo, -⟩, -, -, hH3c, -⟩ := h β hβ ν hν y hy hG
  refine ⟨hP, fun x hx hx2 => ?_⟩
  have hc := innerC0_bounds
  have hx1 : 0 ≤ x - 1 := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg hP hneg
    linarith
  have hPx : 99 / 100 * (Pstar y.2.2.2.1 * (x - 1)) ≤ asmP K K' β ν y ξm * (x - 1) := by
    have := mul_le_mul_of_nonneg_right hPlo hx1
    linarith
  have hf := hH3c x (by linarith [hc.1]) hx2
  have h1 : exp (-((innerC0 + asmP K K' β ν y ξm * (x - 1) - 20) / 50)) ≤
      exp (1 / 2) * exp (-(1 / 100 * (Pstar y.2.2.2.1 * (x - 1)))) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    linarith [hc.1]
  have h2 := exp_half_lt_two
  have h3 := exp_pos (-(1 / 100 * (Pstar y.2.2.2.1 * (x - 1))))
  have h4 : exp (1 / 2) * exp (-(1 / 100 * (Pstar y.2.2.2.1 * (x - 1)))) ≤
      2 * exp (-(1 / 100 * (Pstar y.2.2.2.1 * (x - 1)))) :=
    mul_le_mul_of_nonneg_right h2.le h3.le
  linarith

/-- **Corollary `hotstripv5:referenceinitial`** for the assembled profile: on the strip
`P_b(x - 1) = d_L + k_L log P_b - c₀` with `d_L ≥ 0`, `P_b(x - 1) ≥ 22`, `x ≤ 2`, and `σ ≤ c_*`,
`Nf/(Kβe^{-σd_L}) ≤ (46Ne^{c_*c₀}/(Kβ))P_b^{-c_*k_L}`, `c_* = 1/100` (`reference_initial_ratio`
applied to the proved `(assemblev3:H3c)`). -/
theorem assembled_reference_initial (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 →
      ∀ x dL kL N Kc σ : ℝ, 22 ≤ Pstar y.2.2.2.1 * (x - 1) → x ≤ 2 →
        Pstar y.2.2.2.1 * (x - 1) = dL + kL * log (Pstar y.2.2.2.1) - innerC0 →
        σ ≤ 1 / 100 → 0 ≤ dL → 0 ≤ N → 0 < Kc * β →
        N * asmF K K' β ν y x / (Kc * β * exp (-(σ * dL))) ≤
          46 * N * exp (1 / 100 * innerC0) / (Kc * β) *
            Pstar y.2.2.2.1 ^ (-(1 / 100 * kL)) := by
  obtain ⟨β₀, h⟩ := assembled_reference_bound hF
  refine ⟨β₀, fun β hβ ν hν y hy hG x dL kL N Kc σ hx hx2 hd hσ hdL hN hKβ => ?_⟩
  obtain ⟨hP, hb⟩ := h β hβ ν hν y hy hG
  exact reference_initial_ratio hP (hb x hx hx2) hd hσ hdL hN hKβ (by norm_num)

end ThermoBlowup
