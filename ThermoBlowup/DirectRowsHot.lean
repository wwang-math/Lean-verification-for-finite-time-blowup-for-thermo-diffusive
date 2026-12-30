/-
Copyright (c) 2026. All rights reserved.

# The hot-side direct lemmas for every Hyp-E row of the constructed family

Lemmas `directv4:lem:fuelhot`, `directv4:lem:psiv-hot` and `directv4:lem:hot` for every Hyp-E row
of the constructed family, with the cut `Z = M log P`, `ξ₊ = 1 + (Z - c₀)/P` (`η(ξ₊) = Z`) and
the family constants `η_h = 20`, `c_f = 1/50`, `c_h = 1/400`, `c₁ = 1/40`.
-/
import ThermoBlowup.DirectRowsFamily
import ThermoBlowup.HotFuelProfileStated

open Real Set Filter Topology MeasureTheory Metric ComplexConjugate

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-! ### The cut, the scales and the arithmetic of the hot-side constants -/

/-- `P^{1-M/50}e^{-(η - M log P)/50} = Pe^{-η/50}`. -/
lemma rpow_cut_eq {P M η : ℝ} (hP : 0 < P) :
    P ^ (1 - M / 50) * exp (-((η - M * log P) / 50)) = P * exp (-(η / 50)) := by
  rw [Real.rpow_def_of_pos hP, ← Real.exp_add]
  have e : log P * (1 - M / 50) + -((η - M * log P) / 50) = log P + -(η / 50) := by ring
  rw [e, Real.exp_add, Real.exp_log hP]

/-- `P^{-M/50} = e^{-M log P/50}`. -/
lemma rpow_negcut_eq {P M : ℝ} (hP : 0 < P) : P ^ (-(M / 50)) = exp (-(M * log P / 50)) := by
  rw [Real.rpow_def_of_pos hP]; congr 1; ring

/-- `P^{-(1 + M/50)} = P^{-M/50}/P`. -/
lemma rpow_negcut1_eq {P M : ℝ} (hP : 0 < P) :
    P ^ (-(1 + M / 50)) = P ^ (-(M / 50)) / P := by
  rw [show -(1 + M / 50) = -(M / 50) + -1 by ring, Real.rpow_add hP, Real.rpow_neg_one]
  ring

/-- `e⁴ ≥ 46`. -/
lemma exp_four_ge : (46 : ℝ) ≤ exp 4 := by
  have h1 := Real.exp_one_gt_d9
  have e : exp 4 = exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have h2 : (2.7 : ℝ) ^ 4 ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  norm_num at h2
  linarith

/-- The cut is large and fits below `P`: `220 ≤ M log P` and `M log P + 2 ≤ P` for large `P`. -/
lemma cut_large {M : ℝ} (hM : 0 < M) :
    ∃ P₁ : ℝ, 1 ≤ P₁ ∧ ∀ P, P₁ ≤ P → 220 ≤ M * log P ∧ M * log P + 2 ≤ P := by
  refine ⟨max (exp (220 / M)) ((M + 2) ^ 2 + 1), le_trans (by nlinarith [sq_nonneg (M + 2)])
    (le_max_right _ _), fun P hP => ?_⟩
  have hP1 : exp (220 / M) ≤ P := le_trans (le_max_left _ _) hP
  have hP2 : (M + 2) ^ 2 + 1 ≤ P := le_trans (le_max_right _ _) hP
  have hPpos : 0 < P := lt_of_lt_of_le (exp_pos _) hP1
  constructor
  · have h1 : 220 / M ≤ log P := by
      have := Real.log_le_log (exp_pos _) hP1; rwa [Real.log_exp] at this
    rw [div_le_iff₀ hM] at h1
    linarith
  · have hls : log P ≤ √P := log_le_sqrt_self hPpos
    have hsP : M + 2 ≤ √P := by
      rw [show M + 2 = √((M + 2) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hPP : √P * √P = P := Real.mul_self_sqrt hPpos.le
    have h1 : M * log P ≤ M * √P := mul_le_mul_of_nonneg_left hls hM.le
    have h2 : (M + 2) * √P ≤ √P * √P := mul_le_mul_of_nonneg_right hsP (Real.sqrt_nonneg _)
    have h3 : 1 ≤ √P := by linarith
    nlinarith

/-- **The hot-side conditions** for the cut `Z = M log P`: with `ξ₊ = 1 + (Z - c₀)/P`,
`1 ≤ ξ₊ ≤ 2`, `η(ξ₊) = Z`, `23e^{-(Z - 20)/50} ≤ ½`, `80a ≤ 3P`, `0 ≤ μ ≤ 1`, and the conditions
`hcond`–`hcond4` on `ν` and `a`. -/
lemma hot_side_conditions {a ν μ P Cq M : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHyp a ν μ P innerC0 Cq E F f f')
    (hZ : 220 ≤ M * log P) (hZP : M * log P + 2 ≤ P)
    (ha480 : 480 ≤ a) (haν : 2 + 400 / (ν⁻¹ - 1) ≤ a) (hμP : 10 ^ 5 * (a + 1) ^ 6 ≤ P) :
    1 ≤ 1 + (M * log P - innerC0) / P ∧ 1 + (M * log P - innerC0) / P ≤ 2 ∧
      innerC0 + P * (1 + (M * log P - innerC0) / P - 1) = M * log P ∧
      23 * exp (-((innerC0 + P * (1 + (M * log P - innerC0) / P - 1) - 20) / 50)) ≤ 1 / 2 ∧
      80 * a ≤ 3 * P ∧ 0 ≤ μ ∧ μ ≤ 1 ∧
      ν⁻¹ / 16 + ν⁻¹ * μ / a ≤ (ν⁻¹ - 1) * (a / 2 - 1) ∧ |ν⁻¹ - 2| ≤ a * (ν⁻¹ - 1) ∧
      ν⁻¹ ≤ a ^ 2 * (ν⁻¹ - 1) ∧ 20 + 5 * |ν⁻¹ - 2| * a ≤ a ^ 2 * (ν⁻¹ - 1) / 8 := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have hc := innerC0_bounds
  have hη : innerC0 + P * (1 + (M * log P - innerC0) / P - 1) = M * log P := by
    field_simp; ring
  have hμ0 : 0 ≤ μ := by
    have := H.hμ.1
    have : 0 ≤ P ^ (-(1 / ν)) / 10 ^ 5 := by positivity
    linarith
  have hL1 : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith [H.hν2]
  have hP1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ 10 ^ 5 * (a + 1) ^ 6 := by
      have : (1 : ℝ) ≤ (a + 1) ^ 6 := one_le_pow₀ (by linarith)
      nlinarith
    linarith
  have hμ1 : μ ≤ 1 := by
    have hrp : P ^ (-(1 / ν)) ≤ P ^ (-1 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hP1
      rw [one_div]; linarith
    have e : P ^ (-1 : ℝ) = 1 / P := by rw [Real.rpow_neg_one, one_div]
    have h1 : μ ≤ 10 ^ 5 * a ^ 6 * (1 / P) := by
      calc μ ≤ 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν)) := H.hμ.2
        _ ≤ 10 ^ 5 * a ^ 6 * (1 / P) := by rw [← e]; gcongr
    have h2 : 10 ^ 5 * a ^ 6 ≤ P := by
      have : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ ha0.le (by linarith) 6
      nlinarith
    have h3 : 10 ^ 5 * a ^ 6 * (1 / P) ≤ 1 := by
      rw [mul_one_div, div_le_one hP0]; exact h2
    linarith
  obtain ⟨c1, c2, c3, c4⟩ := nu_conditions H.hν1 H.hν2 (by linarith) haν hμ0 hμ1
  refine ⟨?_, ?_, hη, ?_, ?_, hμ0, hμ1, c1, c2, c3, c4⟩
  · have : 0 ≤ (M * log P - innerC0) / P := div_nonneg (by linarith) hP0.le
    linarith
  · have : (M * log P - innerC0) / P ≤ 1 := by rw [div_le_one hP0]; linarith
    linarith
  · rw [hη]
    have h1 : exp (-((M * log P - 20) / 50)) ≤ exp (-4) := exp_le_exp.mpr (by linarith)
    have h2 : exp (-4) = 1 / exp 4 := by rw [Real.exp_neg, one_div]
    have h3 : 1 / exp 4 ≤ 1 / 46 := one_div_le_one_div_of_le (by norm_num) exp_four_ge
    linarith
  · -- `P ≥ e^{a/3} ≥ a²/18 ≥ 80a/3`
    have h1 := H.hPa.1
    have h2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ a / 3 by linarith)
    nlinarith

/-- **The near slope constant**: `(A + 18LS)·575νP·e^{2/5}X + (A + 6LS)Y/(2a) ≤ 20706e^{2/5}PX(A + S)`
for `Y ≤ e^{2/5}X`. -/
lemma near_arith {A S L ν a P X Y e4 : ℝ} (hA : 0 ≤ A) (hS : 0 ≤ S) (hL : 0 ≤ L) (hL2 : L ≤ 2)
    (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (ha : 1 ≤ a) (hP : 1 ≤ P) (hX : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hY : Y ≤ e4 * X) (he4 : 1 ≤ e4) :
    (A + 18 * L * S) * (575 * ν * P * (e4 * X)) + (A + 6 * L * S) * Y / (2 * a) ≤
      20706 * e4 * P * X * (A + S) := by
  have hB : A + 18 * L * S ≤ 36 * (A + S) := by nlinarith
  have hB0 : 0 ≤ A + 18 * L * S := by positivity
  have hB' : A + 6 * L * S ≤ 12 * (A + S) := by nlinarith
  have hB0' : 0 ≤ A + 6 * L * S := by positivity
  have hPX : 0 ≤ e4 * X := by positivity
  have t1 : (A + 18 * L * S) * (575 * ν * P * (e4 * X)) ≤ 36 * (A + S) * (575 * P * (e4 * X)) := by
    have h1 : 575 * ν * P * (e4 * X) ≤ 575 * P * (e4 * X) := by
      have : 0 ≤ P * (e4 * X) := by positivity
      nlinarith
    exact mul_le_mul hB h1 (by positivity) (by positivity)
  have t2 : (A + 6 * L * S) * Y / (2 * a) ≤ 12 * (A + S) * (e4 * X) / 2 := by
    have h1 : (A + 6 * L * S) * Y ≤ 12 * (A + S) * (e4 * X) :=
      mul_le_mul hB' hY hY0 (by positivity)
    have h2 : (A + 6 * L * S) * Y / (2 * a) ≤ (A + 6 * L * S) * Y / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have h3 : (A + 6 * L * S) * Y / 2 ≤ 12 * (A + S) * (e4 * X) / 2 :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    linarith
  have t3 : 12 * (A + S) * (e4 * X) / 2 ≤ 6 * e4 * P * X * (A + S) := by
    have : 0 ≤ (A + S) * (e4 * X) := by positivity
    nlinarith
  nlinarith

/-- **The integrated slope constant**:
`K₁d + B·28750νe^{2/5}Q ≤ 3|λ|S/a·d + 1035006e^{2/5}Q(A + S)(1 + d)` with
`K₁ = 3|λ|S/a + (A + 6LS)Y/(2a)`, `B = A + 18LS`, `Y ≤ Q`. -/
lemma int_arith {A S L ν a Q Y e4 d s : ℝ} (hA : 0 ≤ A) (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hL2 : L ≤ 2) (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (ha : 1 ≤ a) (hQ : 0 ≤ Q) (hY0 : 0 ≤ Y)
    (hY : Y ≤ Q) (he4 : 1 ≤ e4) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    (s + (A + 6 * L * S) * Y / (2 * a)) * d + (A + 18 * L * S) * (28750 * ν * (e4 * Q)) ≤
      s * d + 1035006 * e4 * Q * (A + S) * (1 + d) := by
  have hB : A + 18 * L * S ≤ 36 * (A + S) := by nlinarith
  have hB' : A + 6 * L * S ≤ 12 * (A + S) := by nlinarith
  have hB0' : 0 ≤ A + 6 * L * S := by positivity
  have t1 : (A + 6 * L * S) * Y / (2 * a) ≤ 6 * (A + S) * Q := by
    have h1 : (A + 6 * L * S) * Y ≤ 12 * (A + S) * Q := mul_le_mul hB' hY hY0 (by positivity)
    have h2 : (A + 6 * L * S) * Y / (2 * a) ≤ (A + 6 * L * S) * Y / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    linarith
  have t2 : (A + 18 * L * S) * (28750 * ν * (e4 * Q)) ≤ 36 * (A + S) * (28750 * (e4 * Q)) := by
    have h1 : 28750 * ν * (e4 * Q) ≤ 28750 * (e4 * Q) := by
      have : 0 ≤ e4 * Q := by positivity
      nlinarith
    exact mul_le_mul hB h1 (by positivity) (by positivity)
  have t3 : (s + (A + 6 * L * S) * Y / (2 * a)) * d ≤ s * d + 6 * (A + S) * Q * d := by
    nlinarith
  have hAS : 0 ≤ (A + S) * Q := by positivity
  have t4 : 6 * (A + S) * Q * d ≤ 6 * e4 * Q * (A + S) * d := by
    have h : 6 * (A + S) * Q * d * 1 ≤ 6 * (A + S) * Q * d * e4 :=
      mul_le_mul_of_nonneg_left he4 (by positivity)
    linarith
  have t5 : 36 * (A + S) * (28750 * (e4 * Q)) = 1035000 * e4 * Q * (A + S) := by ring
  have t6 : 1035000 * e4 * Q * (A + S) + 6 * e4 * Q * (A + S) * d ≤
      1035006 * e4 * Q * (A + S) * (1 + d) := by
    have : 0 ≤ e4 * Q * (A + S) := by positivity
    nlinarith
  linarith

/-- **The constant of `(directv4:eq:K)`**: with `Φ = 20706e^{2/5}(A + S)PQ`, `PQ ≤ 1`,
`4(c_hP²)⁻¹[(3L(L - 1)/16 + 3L)a²S + L(L - 1)aΦ] ≤ 7·10⁷e^{2/5}(a²S/P² + a(Q/P)A)`. -/
lemma K_arith {A S L a P Q e4 : ℝ} (hA : 0 ≤ A) (hS : 0 ≤ S) (hL1 : 1 ≤ L) (hL2 : L ≤ 2)
    (ha : 1 ≤ a) (hP : 0 < P) (hQ : 0 ≤ Q) (hPQ : P * Q ≤ 1) (he4 : 1 ≤ e4) :
    4 / (1 / 400 * P ^ 2) * ((3 * L * (L - 1) / 16 + L * 3) * a ^ 2 * S +
      L * (L - 1) * a * (20706 * e4 * (A + S) * P * Q)) ≤
      7 * 10 ^ 7 * e4 * (a ^ 2 / P ^ 2 * S + a * (Q / P) * A) := by
  have hc1 : 3 * L * (L - 1) / 16 + L * 3 ≤ 7 := by nlinarith
  have hc0 : 0 ≤ 3 * L * (L - 1) / 16 + L * 3 := by nlinarith
  have hLL : L * (L - 1) ≤ 2 := by nlinarith
  have hLL0 : 0 ≤ L * (L - 1) := by nlinarith
  have ha2 : a ≤ a ^ 2 := by nlinarith
  set T := (3 * L * (L - 1) / 16 + L * 3) * a ^ 2 * S +
    L * (L - 1) * a * (20706 * e4 * (A + S) * P * Q) with hT
  have hT1 : (3 * L * (L - 1) / 16 + L * 3) * a ^ 2 * S ≤ 7 * a ^ 2 * S :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 (by positivity)) hS
  have hT2 : L * (L - 1) * a * (20706 * e4 * (A + S) * P * Q) ≤
      41412 * e4 * a * A * (P * Q) + 41412 * e4 * a ^ 2 * S := by
    have h1 : L * (L - 1) * a * (20706 * e4 * (A + S) * P * Q) ≤
        2 * a * (20706 * e4 * (A + S) * P * Q) := by
      have : 0 ≤ a * (20706 * e4 * (A + S) * P * Q) := by positivity
      nlinarith
    have h2 : 2 * a * (20706 * e4 * (A + S) * P * Q) =
        41412 * e4 * a * A * (P * Q) + 41412 * e4 * a * S * (P * Q) := by ring
    have h3 : 41412 * e4 * a * S * (P * Q) ≤ 41412 * e4 * a ^ 2 * S := by
      have h4 : a * S * (P * Q) ≤ a ^ 2 * S := by
        have : a * S * (P * Q) ≤ a * S * 1 := mul_le_mul_of_nonneg_left hPQ (by positivity)
        nlinarith
      have : 0 ≤ 41412 * e4 := by positivity
      nlinarith
    linarith
  have hP2 : 0 < P ^ 2 := by positivity
  have hD : 4 / (1 / 400 * P ^ 2) = 1600 / P ^ 2 := by field_simp; ring
  rw [hD]
  have hTle : T ≤ (7 + 41412 * e4) * a ^ 2 * S + 41412 * e4 * a * A * (P * Q) := by
    rw [hT]; nlinarith
  have h1 : 1600 / P ^ 2 * T ≤
      1600 / P ^ 2 * ((7 + 41412 * e4) * a ^ 2 * S + 41412 * e4 * a * A * (P * Q)) :=
    mul_le_mul_of_nonneg_left hTle (by positivity)
  have h2 : 1600 / P ^ 2 * ((7 + 41412 * e4) * a ^ 2 * S + 41412 * e4 * a * A * (P * Q)) =
      1600 * (7 + 41412 * e4) * (a ^ 2 / P ^ 2 * S) + 66259200 * e4 * (a * (Q / P) * A) := by
    field_simp; ring
  have h3 : 1600 * (7 + 41412 * e4) ≤ 7 * 10 ^ 7 * e4 := by nlinarith
  have h4 : 0 ≤ a ^ 2 / P ^ 2 * S := by positivity
  have h5 : 0 ≤ a * (Q / P) * A := by positivity
  have h6 : 66259200 * e4 ≤ 7 * 10 ^ 7 * e4 := by nlinarith
  nlinarith


/-- `(A + 6LS)Y/(2a) ≤ (1035006e^{2/5}/a)Y(A + S)`. -/
lemma far_arith {A S L a Y e4 : ℝ} (hA : 0 ≤ A) (hS : 0 ≤ S) (hL : 0 ≤ L) (hL2 : L ≤ 2)
    (ha : 0 < a) (hY0 : 0 ≤ Y) (he4 : 1 ≤ e4) :
    (A + 6 * L * S) * Y / (2 * a) ≤ 1035006 * e4 / a * Y * (A + S) := by
  have hB' : A + 6 * L * S ≤ 12 * (A + S) := by nlinarith
  have h1 : (A + 6 * L * S) * Y / (2 * a) = (A + 6 * L * S) / 2 * (Y / a) := by
    field_simp
  have h2 : 1035006 * e4 / a * Y * (A + S) = 1035006 * e4 * (A + S) * (Y / a) := by
    field_simp
  rw [h1, h2]
  have hYa : 0 ≤ Y / a := div_nonneg hY0 ha.le
  have h3 : (A + 6 * L * S) / 2 ≤ 1035006 * e4 * (A + S) := by nlinarith
  exact mul_le_mul_of_nonneg_right h3 hYa

/-- **The hot-side setup for the cut `Z = M log P`**: for all large `β`, the true scale `P`, the
profile hypotheses, the size conditions of `hot_side_conditions`, and the data of every Hyp-E
row. -/
theorem hypE_hot_setup (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {M : ℝ}
    (hM : 0 < M) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∃ P Cq : ℝ,
      DirectHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) P innerC0 Cq
        (profE K K' β ν (mZero K K' β ν))
        (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
        (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) ∧
      (∃ ξm, 0 ≤ ξm ∧ profE K K' β ν (mZero K K' β ν) ξm = ν * P ^ 2 / 2) ∧
      220 ≤ M * log P ∧ M * log P + 2 ≤ P ∧ 480 ≤ (mZero K K' β ν).2.2.2.1 ∧
      2 + 400 / (ν⁻¹ - 1) ≤ (mZero K K' β ν).2.2.2.1 ∧
      10 ^ 5 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 ≤ P ∧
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
            (rowReD ha wv) := by
  obtain ⟨Cq, -, β₁, hS⟩ := hypE_setup hF hν1 hν2
  obtain ⟨P₁, hP₁, hcut⟩ := cut_large hM
  obtain ⟨a₀, ha₀⟩ := Filter.eventually_atTop.1
    (eventually_poly_le_exp (10 ^ 5) (1 / 3) 6 (by norm_num))
  obtain ⟨β₂, hβ₂⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF ⟨hν1, hν2.le⟩).eventually_ge_atTop
      (max (max 480 (2 + 400 / (ν⁻¹ - 1))) (max (3 * log P₁) a₀)))
  refine ⟨max β₁ β₂, fun β hβ => ?_⟩
  obtain ⟨P, H, hscale, hrows⟩ := hS β (le_trans (le_max_left _ _) hβ)
  have hA := hβ₂ β (le_trans (le_max_right _ _) hβ)
  simp only [famA, max_le_iff] at hA
  obtain ⟨⟨h480, hν⟩, hlog, ha₀'⟩ := hA
  have hPe := H.hPa.1
  have hP1 : P₁ ≤ P := by
    have h1 : log P₁ ≤ (mZero K K' β ν).2.2.2.1 / 3 := by linarith
    have h2 : P₁ ≤ exp ((mZero K K' β ν).2.2.2.1 / 3) := by
      calc P₁ = exp (log P₁) := (Real.exp_log (by linarith)).symm
        _ ≤ exp ((mZero K K' β ν).2.2.2.1 / 3) := exp_le_exp.mpr h1
    linarith
  obtain ⟨hc1, hc2⟩ := hcut P hP1
  have hμP : 10 ^ 5 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 ≤ P := by
    have h1 := ha₀ _ ha₀'
    have e : exp (1 / 3 * (mZero K K' β ν).2.2.2.1) = exp ((mZero K K' β ν).2.2.2.1 / 3) := by
      congr 1; ring
    rw [e] at h1
    linarith
  refine ⟨P, Cq, H, hscale, hc1, hc2, h480, hν, hμP, fun ha Pr lam ψ hrow => ?_⟩
  obtain ⟨wu, wv, hrep, R, G, -, -⟩ := hrows ha Pr lam ψ hrow
  exact ⟨wu, wv, hrep, R, G⟩

/-- **Lemma `directv4:lem:fuelhot` for every Hyp-E row of the constructed family**: for every
fixed `M > 0` and all large `β`, with the true scale `P` (`νP²/2 = max E`) and
`ξ₊ = 1 + (M log P - c₀)/P`, every row with `HypERow` has densities with, for every `S` with
`|ψ_v| ≤ S(1 + ξ)` on `[ξ₊, ∞)` (in particular `S = S_v`) and every `ξ ≥ ξ₊`,
`|ψ_u(ξ)| ≤ |ψ_u(ξ₊)| + 2LS(1 + ξ)` and `|ς(ξ)| ≤ A₊ + 6LS(1 + ξ)`, `A₊ = |ς(ξ₊)|`. -/
theorem directv4_fuelhot_family (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {M : ℝ} (hM : 0 < M) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∃ P : ℝ, 0 < P ∧ (∀ x, 0 ≤ x → rowE K K' ν β x ≤ ν * P ^ 2 / 2) ∧
      (∃ ξm, 0 ≤ ξm ∧ rowE K K' ν β ξm = ν * P ^ 2 / 2) ∧
      ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lam : ℝ)
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        HypERow K K' ν β hν1 hν2 ha Pr lam ψ →
        ∃ wu wv : ouDomain ha, RowDensities ha ψ wu wv ∧
          ∀ S : ℝ, (∀ x ≥ 1 + (M * log P - innerC0) / P, |rowRe ha wv x| ≤ S * (1 + x)) →
          ∀ x ≥ 1 + (M * log P - innerC0) / P,
            |rowRe ha wu x| ≤ |rowRe ha wu (1 + (M * log P - innerC0) / P)| +
              2 * ν⁻¹ * S * (1 + x) ∧
            |-rowRe ha wu x + ν⁻¹ * rowRe ha wv x| ≤
              |-rowRe ha wu (1 + (M * log P - innerC0) / P) +
                ν⁻¹ * rowRe ha wv (1 + (M * log P - innerC0) / P)| + 6 * ν⁻¹ * S * (1 + x) := by
  obtain ⟨β₀, hS⟩ := hypE_hot_setup hF hν1 hν2 hM
  refine ⟨β₀, fun β hβ => ?_⟩
  obtain ⟨P, Cq, H, hscale, hc1, hc2, h480, hν, hμP, hrows⟩ := hS β hβ
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
  refine ⟨P, hP0, fun x hx => (H.hE x hx).2, hscale, fun ha Pr lam ψ hrow => ?_⟩
  obtain ⟨wu, wv, hrep, R, G⟩ := hrows ha Pr lam ψ hrow
  have hlam : |lam| ≤ (mZero K K' β ν).2.2.2.1 / 16 := hrow.2.2.2.2.2
  obtain ⟨hξ1, hξ2, -, -, -, -, -, k1, k2, -, -⟩ := hot_side_conditions H hc1 hc2 h480 hν hμP
  refine ⟨wu, wv, hrep, fun S hSv => ?_⟩
  obtain ⟨C, hC⟩ := G.lin
  have hgrowth : ∀ x ≥ 1 + (M * log P - innerC0) / P, |rowRe ha wu x| ≤ |C| * (1 + x) :=
    fun x hx => (hC x (by linarith)).1.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))
  exact actual_fuelhot R hν1 hν2 (by linarith) (fun x hx => (H.hE x hx).1) hlam k1 k2 hξ1 hξ2
    hSv hgrowth

/-- The constant of Lemma `directv4:lem:psiv-hot` for the constructed family. -/
noncomputable def psivC : ℝ := 1035006 * exp (2 / 5)

set_option maxHeartbeats 4000000 in
/-- **Lemma `directv4:lem:psiv-hot` for every Hyp-E row of the constructed family**: for every
fixed `M > 0` and all large `β`, with `ξ₊ = 1 + (Z - c₀)/P`, `Z = M log P`, `η(ξ) = c₀ + P(ξ - 1)`,
`c_f = 1/50`, `A₊ = |ς(ξ₊)|` and `C = psivC`: for every `S` with `|ψ_v| ≤ S(1 + ξ)` on `[ξ₊, ∞)`,
`|ψ_v'(ξ)| ≤ 3a⁻¹|λ|S + CP^{1-c_fM}e^{-c_f(η(ξ) - Z)}(A₊ + S)` on `[ξ₊, 2]`,
`|ψ_v'(ξ)| ≤ 3a⁻¹|λ|S + Ca⁻¹e^{-c_fP}(A₊ + S)` for `ξ ≥ 2`, and `(directv4:eq:psiv-hot-int)`
`|ψ_v(ξ) - ψ_v(ξ₊)| ≤ 3a⁻¹|λ|S(ξ - ξ₊) + CP^{-c_fM}(A₊ + S)(1 + ξ - ξ₊)` for `ξ ≥ ξ₊`. -/
theorem directv4_psivhot_family (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {M : ℝ} (hM : 0 < M) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∃ P : ℝ, 0 < P ∧ (∀ x, 0 ≤ x → rowE K K' ν β x ≤ ν * P ^ 2 / 2) ∧
      (∃ ξm, 0 ≤ ξm ∧ rowE K K' ν β ξm = ν * P ^ 2 / 2) ∧
      ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lam : ℝ)
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        HypERow K K' ν β hν1 hν2 ha Pr lam ψ →
        ∃ wu wv : ouDomain ha, RowDensities ha ψ wu wv ∧
          ∀ S : ℝ, (∀ x ≥ 1 + (M * log P - innerC0) / P, |rowRe ha wv x| ≤ S * (1 + x)) →
          (∀ t ∈ Icc (1 + (M * log P - innerC0) / P) 2,
            |rowReD ha wv t| ≤ 3 * |lam| * S / (mZero K K' β ν).2.2.2.1 +
              psivC * P ^ (1 - M / 50) *
                exp (-((innerC0 + P * (t - 1) - M * log P) / 50)) *
              (|-rowRe ha wu (1 + (M * log P - innerC0) / P) +
                ν⁻¹ * rowRe ha wv (1 + (M * log P - innerC0) / P)| + S)) ∧
          (∀ t ≥ (2 : ℝ), |rowReD ha wv t| ≤ 3 * |lam| * S / (mZero K K' β ν).2.2.2.1 +
              psivC / (mZero K K' β ν).2.2.2.1 * exp (-(P / 50)) *
              (|-rowRe ha wu (1 + (M * log P - innerC0) / P) +
                ν⁻¹ * rowRe ha wv (1 + (M * log P - innerC0) / P)| + S)) ∧
          (∀ ξ ≥ 1 + (M * log P - innerC0) / P,
            |rowRe ha wv ξ - rowRe ha wv (1 + (M * log P - innerC0) / P)| ≤
              3 * |lam| * S / (mZero K K' β ν).2.2.2.1 *
                (ξ - (1 + (M * log P - innerC0) / P)) +
              psivC * P ^ (-(M / 50)) *
                (|-rowRe ha wu (1 + (M * log P - innerC0) / P) +
                  ν⁻¹ * rowRe ha wv (1 + (M * log P - innerC0) / P)| + S) *
                (1 + ξ - (1 + (M * log P - innerC0) / P))) := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨β₀, hS⟩ := hypE_hot_setup hF hν1 hν2 hM
  refine ⟨β₀, fun β hβ => ?_⟩
  obtain ⟨P, Cq, H, hscale, hc1, hc2, h480, hν, hμP, hrows⟩ := hS β hβ
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
  refine ⟨P, hP0, fun x hx => (H.hE x hx).2, hscale, fun ha Pr lam ψ hrow => ?_⟩
  obtain ⟨wu, wv, hrep, R, G⟩ := hrows ha Pr lam ψ hrow
  have hlam : |lam| ≤ (mZero K K' β ν).2.2.2.1 / 16 := hrow.2.2.2.2.2
  obtain ⟨hξ1, hξ2, hη, -, -, -, -, k1, k2, -, -⟩ := hot_side_conditions H hc1 hc2 h480 hν hμP
  refine ⟨wu, wv, hrep, fun S hSv => ?_⟩
  set a := (mZero K K' β ν).2.2.2.1 with hadef
  set ξp := 1 + (M * log P - innerC0) / P with hξp
  set A := |-rowRe ha wu ξp + ν⁻¹ * rowRe ha wv ξp| with hAdef
  set e4 := exp (2 / 5) with he4def
  have he4 : 1 ≤ e4 := by rw [he4def]; exact Real.one_le_exp (by norm_num)
  have hA0 : 0 ≤ A := abs_nonneg _
  have hS0 : 0 ≤ S := by
    have h1 := hSv ξp le_rfl
    have h2 : 0 < 1 + ξp := by linarith
    by_contra hneg
    push Not at hneg
    have : S * (1 + ξp) < 0 := mul_neg_of_neg_of_pos hneg h2
    linarith [abs_nonneg (rowRe ha wv ξp)]
  have hL0 : 0 ≤ ν⁻¹ := by positivity
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
  have ha1 : 1 ≤ a := by linarith
  have hP1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ 10 ^ 5 * (a + 1) ^ 6 := by
      have : (1 : ℝ) ≤ (a + 1) ^ 6 := one_le_pow₀ (by linarith)
      nlinarith
    linarith
  -- the fuel row bound and the slope bounds
  obtain ⟨C, hC⟩ := G.lin
  have hgrowth : ∀ x ≥ ξp, |rowRe ha wu x| ≤ |C| * (1 + x) :=
    fun x hx => (hC x (by linarith)).1.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))
  have hfh := actual_fuelhot R hν1 hν2 (by linarith) (fun x hx => (H.hE x hx).1) hlam k1 k2 hξ1
    hξ2 hSv hgrowth
  have hς : ∀ t ≥ ξp, |-rowRe ha wu t + ν⁻¹ * rowRe ha wv t| ≤ A + 6 * ν⁻¹ * S * (1 + t) :=
    fun t ht => (hfh t ht).2
  have hZ20 : 20 ≤ innerC0 + P * (ξp - 1) := by rw [hη]; linarith
  have near := actual_slope_hot R H G (by linarith) hZ20 hS0 hA0 hSv hς
  have far := R.slope_far H G hξ2 hS0 hA0 hSv hς
  have hc := innerC0_bounds
  -- the exponential factors
  have hsplit : ∀ η : ℝ, exp (-((η - 20) / 50)) = e4 * exp (-(η / 50)) := fun η => by
    rw [he4def, ← Real.exp_add]; congr 1; ring
  have hQdef : P ^ (-(M / 50)) = exp (-(M * log P / 50)) := rpow_negcut_eq hP0
  have hYQ : exp (-(P / 50)) ≤ exp (-(M * log P / 50)) := exp_le_exp.mpr (by linarith)
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun ξ hξ => ?_⟩
  · -- the hot interval
    have h := near t ht.1
    rw [hsplit] at h
    have hηt : innerC0 + P * (t - 1) ≤ P + 20 := by nlinarith [ht.2]
    have hY : exp (-(P / 50)) ≤ e4 * exp (-((innerC0 + P * (t - 1)) / 50)) := by
      rw [he4def, ← Real.exp_add]; exact exp_le_exp.mpr (by linarith)
    have harith := near_arith hA0 hS0 hL0 hL2 hν0.le hν2.le ha1 hP1 (exp_pos _).le (exp_pos _).le
      hY he4
    have hcut := rpow_cut_eq (M := M) (η := innerC0 + P * (t - 1)) hP0
    have hfin : 20706 * e4 * P * exp (-((innerC0 + P * (t - 1)) / 50)) * (A + S) ≤
        psivC * P ^ (1 - M / 50) * exp (-((innerC0 + P * (t - 1) - M * log P) / 50)) * (A + S) := by
      rw [show psivC * P ^ (1 - M / 50) * exp (-((innerC0 + P * (t - 1) - M * log P) / 50)) *
          (A + S) = psivC * (P ^ (1 - M / 50) * exp (-((innerC0 + P * (t - 1) - M * log P) / 50)))
          * (A + S) by ring, hcut, psivC]
      have h0 : 0 ≤ P * exp (-((innerC0 + P * (t - 1)) / 50)) * (A + S) := by positivity
      have h1 : 20706 * e4 ≤ 1035006 * e4 := by nlinarith
      nlinarith
    linarith
  · -- the far field
    have h := far t ht
    have harith := far_arith hA0 hS0 hL0 hL2 (by linarith : (0 : ℝ) < a) (exp_pos (-(P / 50))).le
      he4
    rw [psivC]
    linarith
  · -- `(directv4:eq:psiv-hot-int)`
    have hslope : ∀ t ≥ ξp, |rowReD ha wv t| ≤
        (3 * |lam| * S / a + (A + 6 * ν⁻¹ * S) * exp (-(P / 50)) / (2 * a)) +
        (A + 18 * ν⁻¹ * S) * (575 * ν * P * exp (-((innerC0 + P * (t - 1) - 20) / 50))) :=
      fun t ht => by have := near t ht; linarith
    have hint := v_hot_int hP0 hν0.le (by positivity : (0 : ℝ) ≤ A + 18 * ν⁻¹ * S)
      (fun t ht => R.dv t (by linarith)) hslope ξ hξ
    rw [hη, hsplit] at hint
    have harith := int_arith (s := 3 * |lam| * S / a) (d := ξ - ξp) hA0 hS0 hL0 hL2 hν0.le
      hν2.le ha1 (exp_pos (-(M * log P / 50))).le (exp_pos (-(P / 50))).le hYQ he4
      (by linarith) (by positivity)
    have e1 : exp (-((M * log P) / 50)) = exp (-(M * log P / 50)) := by ring_nf
    rw [e1] at hint
    rw [hQdef, psivC]
    have e2 : 1 + ξ - ξp = 1 + (ξ - ξp) := by ring
    rw [e2]
    linarith


/-- `F_ς = L(L - 1)aξψ_v' - L(V₁ - λ)ψ_v`, `V₁ = a(L - 1)(aξ² - 1) + L(λ - μ)`, `L = ν⁻¹`
(equation `(directv4:eq:sigma)`). -/
noncomputable def rowFs (K K' : ℝ → ℝ → ℝ) (ν β lam : ℝ) (ha : 0 < (mZero K K' β ν).2.2.2.1)
    (wv : ouDomain ha) (x : ℝ) : ℝ :=
  ν⁻¹ * (ν⁻¹ - 1) * (mZero K K' β ν).2.2.2.1 * x * rowReD ha wv x -
    ν⁻¹ * (((mZero K K' β ν).2.2.2.1 * (ν⁻¹ - 1) * ((mZero K K' β ν).2.2.2.1 * x ^ 2 - 1) +
      ν⁻¹ * (lam - famMu K K' ν β)) - lam) * rowRe ha wv x

/-- `W = V₁ + LE(1 - f)` (equation `(directv4:eq:sigma)`). -/
noncomputable def rowW (K K' : ℝ → ℝ → ℝ) (ν β lam x : ℝ) : ℝ :=
  ((mZero K K' β ν).2.2.2.1 * (ν⁻¹ - 1) * ((mZero K K' β ν).2.2.2.1 * x ^ 2 - 1) +
    ν⁻¹ * (lam - famMu K K' ν β)) + ν⁻¹ * (rowE K K' ν β x - rowEf K K' ν β x)

/-- The constant of `(directv4:eq:K)` for the constructed family. -/
noncomputable def hotKC : ℝ := 7 * 10 ^ 7 * exp (2 / 5)

set_option maxHeartbeats 4000000 in
/-- **Lemma `directv4:lem:hot` for every Hyp-E row of the constructed family**: for every fixed
`M ≥ 50` (`c_fM ≥ 1`, `c_f = 1/50`) and all large `β`, with `ξ₊ = 1 + (M log P - c₀)/P` and
`A₊ = |ς(ξ₊)|`: for every `S` with `|ψ_v| ≤ S(1 + ξ)` on `[ξ₊, ∞)`,
`(directv4:eq:K)`: `|F_ς| ≤ (K/2)W(1 + ξ)⁵` on `[ξ₊, ∞)` for `K = C(a²P⁻²S + aP^{-1-c_fM}A₊)`,
`C = hotKC`, i.e. (as `W > 0` there) `K_h = 2sup|F_ς|/(W(1 + ξ)⁵) ≤ Ca²P⁻²S + CaP^{-1-c_fM}A₊`;
and for every `K`
with `|F_ς| ≤ (K/2)W(1 + ξ)⁵` on `[ξ₊, ∞)` (in particular `K = K_h`),
`(directv4:eq:hot1)` `|ς(ξ)| ≤ A₊ + K(1 + ξ)⁵` on `[ξ₊, ∞)` and `(directv4:eq:hot2)`
`|ς(ξ)| ≤ A₊e^{-c₁P(ξ-ξ₊)} + (A₊ + 3⁵K)e^{-c₁P(2-ξ)} + K(1 + ξ)⁵` on `[ξ₊, 2]`,
`c₁ = √c_h/2 = 1/40`. -/
theorem directv4_hot_family (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {M : ℝ} (hM : 50 ≤ M) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∃ P : ℝ, 0 < P ∧ (∀ x, 0 ≤ x → rowE K K' ν β x ≤ ν * P ^ 2 / 2) ∧
      (∃ ξm, 0 ≤ ξm ∧ rowE K K' ν β ξm = ν * P ^ 2 / 2) ∧
      ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lam : ℝ)
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        HypERow K K' ν β hν1 hν2 ha Pr lam ψ →
        ∃ wu wv : ouDomain ha, RowDensities ha ψ wu wv ∧
          ∀ S : ℝ, (∀ x ≥ 1 + (M * log P - innerC0) / P, |rowRe ha wv x| ≤ S * (1 + x)) →
          (∀ x ≥ 1 + (M * log P - innerC0) / P, 0 < rowW K K' ν β lam x) ∧
          (∀ x ≥ 1 + (M * log P - innerC0) / P,
            |rowFs K K' ν β lam ha wv x| ≤
              hotKC * ((mZero K K' β ν).2.2.2.1 ^ 2 / P ^ 2 * S +
                (mZero K K' β ν).2.2.2.1 * P ^ (-(1 + M / 50)) *
                  |-rowRe ha wu (1 + (M * log P - innerC0) / P) +
                    ν⁻¹ * rowRe ha wv (1 + (M * log P - innerC0) / P)|) / 2 *
                rowW K K' ν β lam x * (1 + x) ^ 5) ∧
          ∀ Kh : ℝ, (∀ x ≥ 1 + (M * log P - innerC0) / P,
              |rowFs K K' ν β lam ha wv x| ≤ Kh / 2 * rowW K K' ν β lam x * (1 + x) ^ 5) →
            (∀ x ≥ 1 + (M * log P - innerC0) / P,
              |-rowRe ha wu x + ν⁻¹ * rowRe ha wv x| ≤
                |-rowRe ha wu (1 + (M * log P - innerC0) / P) +
                  ν⁻¹ * rowRe ha wv (1 + (M * log P - innerC0) / P)| + Kh * (1 + x) ^ 5) ∧
            (∀ x ∈ Icc (1 + (M * log P - innerC0) / P) 2,
              |-rowRe ha wu x + ν⁻¹ * rowRe ha wv x| ≤
                |-rowRe ha wu (1 + (M * log P - innerC0) / P) +
                  ν⁻¹ * rowRe ha wv (1 + (M * log P - innerC0) / P)| *
                    exp (-(1 / 40 * P * (x - (1 + (M * log P - innerC0) / P)))) +
                (|-rowRe ha wu (1 + (M * log P - innerC0) / P) +
                  ν⁻¹ * rowRe ha wv (1 + (M * log P - innerC0) / P)| + 3 ^ 5 * Kh) *
                    exp (-(1 / 40 * P * (2 - x))) +
                Kh * (1 + x) ^ 5) := by
  have hν0 : 0 < ν := by linarith
  have hM0 : 0 < M := by linarith
  obtain ⟨β₀, hS⟩ := hypE_hot_setup hF hν1 hν2 hM0
  refine ⟨β₀, fun β hβ => ?_⟩
  obtain ⟨P, Cq, H, hscale, hc1, hc2, h480, hν, hμP, hrows⟩ := hS β hβ
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
  refine ⟨P, hP0, fun x hx => (H.hE x hx).2, hscale, fun ha Pr lam ψ hrow => ?_⟩
  obtain ⟨wu, wv, hrep, R, G⟩ := hrows ha Pr lam ψ hrow
  have hlam : |lam| ≤ (mZero K K' β ν).2.2.2.1 / 16 := hrow.2.2.2.2.2
  obtain ⟨hξ1, hξ2, hη, hfs, hPa80, hμ0, hμ1, k1, k2, k3, k4⟩ :=
    hot_side_conditions H hc1 hc2 h480 hν hμP
  refine ⟨wu, wv, hrep, fun S hSv => ⟨fun x hx => ?_, ?_, fun Kh hKh => ?_⟩⟩
  rotate_left 2
  · -- `(directv4:eq:hot1)`, `(directv4:eq:hot2)` for every admissible `K`
    exact actual_hot12_K R H G hξ1 hξ2 (by rw [hη]; linarith) hlam k1 k3 k4 hfs hPa80
      (fun x hx => hKh x hx)
  · -- `W > 0` on `[ξ₊, ∞)`
    have hW := (actual_W_lower H hξ1 (by rw [hη]; linarith) hlam k1 k3 hfs hx).1
    have hx1 : 1 ≤ x := le_trans hξ1 hx
    have hLm : 0 < ν⁻¹ - 1 := by
      have : 1 < ν⁻¹ := by rw [lt_inv_comm₀ one_pos hν0, inv_one]; exact hν2
      linarith
    have hpos : 0 < 1 / 4 * (mZero K K' β ν).2.2.2.1 ^ 2 * (ν⁻¹ - 1) * x ^ 2 := by
      have : 0 < (mZero K K' β ν).2.2.2.1 := by linarith
      have : 0 < x := by linarith
      positivity
    have e1 : (((mZero K K' β ν).2.2.2.1 * (ν⁻¹ - 1) * ((mZero K K' β ν).2.2.2.1 * x ^ 2 - 1) +
        ν⁻¹ * (lam - famMu K K' ν β)) + ν⁻¹ * (profE K K' β ν (mZero K K' β ν) x -
          profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))) =
        rowW K K' ν β lam x := by unfold rowW rowE rowEf; rfl
    rw [e1] at hW
    linarith
  -- `(directv4:eq:K)`
  set a := (mZero K K' β ν).2.2.2.1 with hadef
  set ξp := 1 + (M * log P - innerC0) / P with hξp
  set A := |-rowRe ha wu ξp + ν⁻¹ * rowRe ha wv ξp| with hAdef
  set e4 := exp (2 / 5) with he4def
  have he4 : 1 ≤ e4 := by rw [he4def]; exact Real.one_le_exp (by norm_num)
  have hA0 : 0 ≤ A := abs_nonneg _
  have hS0 : 0 ≤ S := by
    have h1 := hSv ξp le_rfl
    have h2 : 0 < 1 + ξp := by linarith
    by_contra hneg
    push Not at hneg
    have : S * (1 + ξp) < 0 := mul_neg_of_neg_of_pos hneg h2
    linarith [abs_nonneg (rowRe ha wv ξp)]
  have hL0 : 0 ≤ ν⁻¹ := by positivity
  have hL1 : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
  have ha1 : 1 ≤ a := by linarith
  have hP1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ 10 ^ 5 * (a + 1) ^ 6 := by
      have : (1 : ℝ) ≤ (a + 1) ^ 6 := one_le_pow₀ (by linarith)
      nlinarith
    linarith
  obtain ⟨C, hC⟩ := G.lin
  have hgrowth : ∀ x ≥ ξp, |rowRe ha wu x| ≤ |C| * (1 + x) :=
    fun x hx => (hC x (by linarith)).1.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))
  have hfh := actual_fuelhot R hν1 hν2 (by linarith) (fun x hx => (H.hE x hx).1) hlam k1 k2 hξ1
    hξ2 hSv hgrowth
  have hς : ∀ t ≥ ξp, |-rowRe ha wu t + ν⁻¹ * rowRe ha wv t| ≤ A + 6 * ν⁻¹ * S * (1 + t) :=
    fun t ht => (hfh t ht).2
  have hZ20 : 20 ≤ innerC0 + P * (ξp - 1) := by rw [hη]; linarith
  have near := actual_slope_hot R H G (by linarith) hZ20 hS0 hA0 hSv hς
  have far := R.slope_far H G hξ2 hS0 hA0 hSv hς
  have hc := innerC0_bounds
  have hsplit : ∀ η : ℝ, exp (-((η - 20) / 50)) = e4 * exp (-(η / 50)) := fun η => by
    rw [he4def, ← Real.exp_add]; congr 1; ring
  set Q := exp (-(M * log P / 50)) with hQ
  have hQ0 : 0 ≤ Q := (exp_pos _).le
  have hYQ : exp (-(P / 50)) ≤ Q := exp_le_exp.mpr (by linarith)
  have hPQ : P * Q ≤ 1 := by
    have hlogP : 0 ≤ log P := Real.log_nonneg hP1
    have h1 : Q ≤ exp (-log P) := exp_le_exp.mpr (by nlinarith)
    have h2 : exp (-log P) = P⁻¹ := by rw [Real.exp_neg, Real.exp_log hP0]
    rw [h2] at h1
    calc P * Q ≤ P * P⁻¹ := mul_le_mul_of_nonneg_left h1 hP0.le
      _ = 1 := mul_inv_cancel₀ hP0.ne'
  -- the slope bound with `Φ = 20706e^{2/5}(A + S)PQ` on `[ξ₊, ∞)`
  set Φ := 20706 * e4 * (A + S) * P * Q with hΦ
  have hΦ0 : 0 ≤ Φ := by positivity
  have hslope : ∀ t ≥ ξp, |rowReD ha wv t| ≤ 3 * |lam| * S / a + Φ := by
    intro t ht
    by_cases ht2 : t ≤ 2
    · have h := near t ht
      rw [hsplit] at h
      have hηt : innerC0 + P * (t - 1) ≤ P + 20 := by nlinarith
      have hY : exp (-(P / 50)) ≤ e4 * exp (-((innerC0 + P * (t - 1)) / 50)) := by
        rw [he4def, ← Real.exp_add]; exact exp_le_exp.mpr (by linarith)
      have harith := near_arith hA0 hS0 hL0 hL2 hν0.le hν2.le ha1 hP1 (exp_pos _).le
        (exp_pos _).le hY he4
      have hXQ : exp (-((innerC0 + P * (t - 1)) / 50)) ≤ Q := by
        apply exp_le_exp.mpr
        have : P * (ξp - 1) ≤ P * (t - 1) := mul_le_mul_of_nonneg_left (by linarith) hP0.le
        have h2 : innerC0 + P * (ξp - 1) ≤ innerC0 + P * (t - 1) := by linarith
        rw [hη] at h2
        linarith
      have hfin : 20706 * e4 * P * exp (-((innerC0 + P * (t - 1)) / 50)) * (A + S) ≤ Φ := by
        rw [hΦ]
        have h0 : 0 ≤ 20706 * e4 * P * (A + S) := by positivity
        have := mul_le_mul_of_nonneg_left hXQ h0
        nlinarith
      linarith
    · push Not at ht2
      have h := far t ht2.le
      have hB' : ν⁻¹ * S ≤ 2 * S := by nlinarith
      have h1 : (A + 6 * ν⁻¹ * S) * exp (-(P / 50)) / (2 * a) ≤ 6 * (A + S) * Q := by
        have k1 : (A + 6 * ν⁻¹ * S) * exp (-(P / 50)) ≤ 12 * (A + S) * Q :=
          mul_le_mul (by nlinarith) hYQ (exp_pos _).le (by positivity)
        have k2 : (A + 6 * ν⁻¹ * S) * exp (-(P / 50)) / (2 * a) ≤
            (A + 6 * ν⁻¹ * S) * exp (-(P / 50)) / 2 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        linarith
      have h2 : 6 * (A + S) * Q ≤ Φ := by
        rw [hΦ]
        have h0 : 0 ≤ (A + S) * Q := by positivity
        have h3 : 6 ≤ 20706 * e4 * P := by nlinarith
        nlinarith
      linarith
  intro x hx
  have hx0 : 0 ≤ x := by linarith
  have hW := actual_W_lower H hξ1 hZ20 hlam k1 k3 hfs hx
  have hV := V1_sub_lam_le (x := x) (by linarith) hL1 hL2 hlam hμ0 hμ1 hx0
  have hKb := hot_K_bound hL1 ha1 hx0 hlam hP0 (by norm_num : (0 : ℝ) < 1 / 400) (by norm_num)
    hS0 hΦ0 (hSv x hx) (hslope x hx) hV hW.2
  have hKa := K_arith hA0 hS0 hL1 hL2 ha1 hP0 hQ0 hPQ he4
  have hneg1 : P ^ (-(1 + M / 50)) = Q / P := by
    rw [rpow_negcut1_eq hP0, rpow_negcut_eq hP0]
  have hW0 : 0 ≤ ((a * (ν⁻¹ - 1) * (a * x ^ 2 - 1) + ν⁻¹ * (lam - famMu K K' ν β)) +
      ν⁻¹ * (profE K K' β ν (mZero K K' β ν) x -
        profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))) *
      (1 + x) ^ 5 := le_trans (by positivity) hW.2
  have e1 : ((a * (ν⁻¹ - 1) * (a * x ^ 2 - 1) + ν⁻¹ * (lam - famMu K K' ν β)) +
      ν⁻¹ * (profE K K' β ν (mZero K K' β ν) x -
        profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))) =
      rowW K K' ν β lam x := by unfold rowW rowE rowEf; rfl
  have e2 : ν⁻¹ * (ν⁻¹ - 1) * a * x * rowReD ha wv x -
      ν⁻¹ * ((a * (ν⁻¹ - 1) * (a * x ^ 2 - 1) + ν⁻¹ * (lam - famMu K K' ν β)) - lam) *
        rowRe ha wv x = rowFs K K' ν β lam ha wv x := by unfold rowFs; rfl
  rw [e1] at hKb hW0
  rw [e2] at hKb
  rw [hneg1]
  set Ka := 4 / (1 / 400 * P ^ 2) * ((3 * ν⁻¹ * (ν⁻¹ - 1) / 16 + ν⁻¹ * 3) * a ^ 2 * S +
    ν⁻¹ * (ν⁻¹ - 1) * a * Φ) with hKadef
  have hKa' : Ka ≤ hotKC * (a ^ 2 / P ^ 2 * S + a * (Q / P) * A) := by
    rw [hKadef, hotKC, hΦ]; exact hKa
  have h3 : Ka / 2 * rowW K K' ν β lam x * (1 + x) ^ 5 ≤
      hotKC * (a ^ 2 / P ^ 2 * S + a * (Q / P) * A) / 2 * rowW K K' ν β lam x * (1 + x) ^ 5 := by
    have e3 : ∀ k : ℝ, k / 2 * rowW K K' ν β lam x * (1 + x) ^ 5 =
        k / 2 * (rowW K K' ν β lam x * (1 + x) ^ 5) := fun k => by ring
    rw [e3, e3]
    exact mul_le_mul_of_nonneg_right (by linarith) hW0
  linarith


/-- **The true scale is unique**: `νP²/2 = max E` determines `P > 0`. -/
lemma true_scale_unique {E : ℝ → ℝ} {ν P P' : ℝ} (hν : 0 < ν) (hP : 0 < P) (hP' : 0 < P')
    (hb : ∀ x, 0 ≤ x → E x ≤ ν * P ^ 2 / 2) (hm : ∃ ξm, 0 ≤ ξm ∧ E ξm = ν * P ^ 2 / 2)
    (hb' : ∀ x, 0 ≤ x → E x ≤ ν * P' ^ 2 / 2) (hm' : ∃ ξm, 0 ≤ ξm ∧ E ξm = ν * P' ^ 2 / 2) :
    P = P' := by
  obtain ⟨ξ₁, h₁, e₁⟩ := hm
  obtain ⟨ξ₂, h₂, e₂⟩ := hm'
  have k1 := hb' ξ₁ h₁
  have k2 := hb ξ₂ h₂
  rw [e₁] at k1
  rw [e₂] at k2
  have hsq : P ^ 2 = P' ^ 2 := by nlinarith
  nlinarith [sq_nonneg (P - P'), sq_nonneg (P + P')]

/-- `9 log P(M log P + 2) ≤ P` for large `P`. -/
lemma xlow_cut {M : ℝ} (hM : 0 < M) :
    ∃ P₂ : ℝ, 1 ≤ P₂ ∧ ∀ P, P₂ ≤ P → 9 * log P * (M * log P + 2) ≤ P := by
  refine ⟨(144 * M + 18) ^ 2 + 1, by nlinarith [sq_nonneg (144 * M + 18)], fun P hP => ?_⟩
  have hPpos : 0 < P := by nlinarith [sq_nonneg (144 * M + 18)]
  have hP1 : 1 ≤ P := by nlinarith [sq_nonneg (144 * M + 18)]
  have hlog0 : 0 ≤ log P := Real.log_nonneg hP1
  have hl4 : log P ≤ P ^ (1 / 4 : ℝ) / (1 / 4) :=
    Real.log_le_rpow_div hPpos.le (by norm_num)
  have hq : (P ^ (1 / 4 : ℝ)) ^ 2 = √P := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hPpos.le, Real.sqrt_eq_rpow]; norm_num
  have hlsq : log P ^ 2 ≤ 16 * √P := by
    have h1 : log P ≤ 4 * P ^ (1 / 4 : ℝ) := by linarith
    have h2 : log P ^ 2 ≤ (4 * P ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog0 h1 2
    nlinarith
  have hls : log P ≤ √P := log_le_sqrt_self hPpos
  have hsP : 144 * M + 18 ≤ √P := by
    rw [show 144 * M + 18 = √((144 * M + 18) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hPP : √P * √P = P := Real.mul_self_sqrt hPpos.le
  have h1 : 9 * log P * (M * log P + 2) = 9 * M * log P ^ 2 + 18 * log P := by ring
  have h2 : 9 * M * log P ^ 2 ≤ 9 * M * (16 * √P) := mul_le_mul_of_nonneg_left hlsq (by positivity)
  have h3 : (144 * M + 18) * √P ≤ √P * √P := mul_le_mul_of_nonneg_right hsP (Real.sqrt_nonneg _)
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **Lemma `directv4:lem:Xlow` for every Hyp-E row of the constructed family**: for every fixed
`M > 0` and all large `β`, with `ξ₊ = 1 + (M log P - c₀)/P`, `A₊ = |ς(ξ₊)|`, `C = 2·psivC` and
`N(a) = 11e²(1 + a)`: for every `S` with `|ψ_v| ≤ S(1 + ξ)` on `[ξ₊, ∞)`,
`|ψ_v(ξ₊)| ≤ N(a)P^{1/2}‖w_v‖ + (3/(16a) + CP^{-c_fM})S + CP^{-c_fM}A₊`, where `‖w_v‖ ≤ ‖ψ‖` is the
`L²(m)` norm of the temperature density. -/
theorem directv4_xlow_family (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {M : ℝ} (hM : 0 < M) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∃ P : ℝ, 0 < P ∧ (∀ x, 0 ≤ x → rowE K K' ν β x ≤ ν * P ^ 2 / 2) ∧
      (∃ ξm, 0 ≤ ξm ∧ rowE K K' ν β ξm = ν * P ^ 2 / 2) ∧
      ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lam : ℝ)
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        HypERow K K' ν β hν1 hν2 ha Pr lam ψ →
        ∃ wu wv : ouDomain ha, RowDensities ha ψ wu wv ∧
          ‖(wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤ ‖ψ‖ ∧
          ∀ S : ℝ, (∀ x ≥ 1 + (M * log P - innerC0) / P, |rowRe ha wv x| ≤ S * (1 + x)) →
          |rowRe ha wv (1 + (M * log P - innerC0) / P)| ≤
            11 * exp 2 * (1 + (mZero K K' β ν).2.2.2.1) * √P *
              ‖(wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ +
            (3 / (16 * (mZero K K' β ν).2.2.2.1) + 2 * psivC * P ^ (-(M / 50))) * S +
            2 * psivC * P ^ (-(M / 50)) *
              |-rowRe ha wu (1 + (M * log P - innerC0) / P) +
                ν⁻¹ * rowRe ha wv (1 + (M * log P - innerC0) / P)| := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨β₁, hPS⟩ := directv4_psivhot_family hF hν1 hν2 hM
  obtain ⟨β₂, hSet⟩ := hypE_hot_setup hF hν1 hν2 hM
  obtain ⟨P₂, hP₂, hcut2⟩ := xlow_cut hM
  obtain ⟨β₃, hβ₃⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF ⟨hν1, hν2.le⟩).eventually_ge_atTop (3 * log P₂))
  refine ⟨max (max β₁ β₂) β₃, fun β hβ => ?_⟩
  have hβ1 : β₁ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβ2 : β₂ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ3 : β₃ ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨P, hP0, hPb, hPm, hrows⟩ := hPS β hβ1
  obtain ⟨P', Cq, H, hscale', hc1, hc2, h480, hν, hμP, -⟩ := hSet β hβ2
  have hP'0 : 0 < P' := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have hPP' : P' = P := true_scale_unique hν0 hP'0 hP0 (fun x hx => (H.hE x hx).2) hscale'
    hPb hPm
  subst hPP'
  refine ⟨P', hP0, hPb, hPm, fun ha Pr lam ψ hrow => ?_⟩
  obtain ⟨wu, wv, hrep, hpsi⟩ := hrows ha Pr lam ψ hrow
  have hlam : |lam| ≤ (mZero K K' β ν).2.2.2.1 / 16 := hrow.2.2.2.2.2
  obtain ⟨hnu, hnv⟩ := density_norm_le ψ _ _ hrep
  refine ⟨wu, wv, hrep, hnv, fun S hSv => ?_⟩
  obtain ⟨hξ1, hξ2, hη, -, -, -, -, -, -, -, -⟩ := hot_side_conditions H hc1 hc2 h480 hν hμP
  obtain ⟨-, -, hint⟩ := hpsi S hSv
  set a := (mZero K K' β ν).2.2.2.1 with hadef
  set P := P' with hPdef
  set ξp := 1 + (M * log P - innerC0) / P with hξp
  set A := |-rowRe ha wu ξp + ν⁻¹ * rowRe ha wv ξp| with hAdef
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hA0 : 0 ≤ A := abs_nonneg _
  have hS0 : 0 ≤ S := by
    have h1 := hSv ξp le_rfl
    have h2 : 0 < 1 + ξp := by linarith
    by_contra hneg
    push Not at hneg
    have : S * (1 + ξp) < 0 := mul_neg_of_neg_of_pos hneg h2
    linarith [abs_nonneg (rowRe ha wv ξp)]
  have hC0 : 0 ≤ psivC := by unfold psivC; positivity
  have hQ0 : 0 ≤ P ^ (-(M / 50)) := Real.rpow_nonneg hP0.le _
  -- the variation on `J = [ξ₊, ξ₊ + 1/a]`
  set δ := 3 * S / (16 * a) + 2 * psivC * P ^ (-(M / 50)) * (A + S) with hδ
  have hvar : ∀ t ∈ Icc ξp (ξp + 1 / a), |rowRe ha wv t - rowRe ha wv ξp| ≤ δ := by
    intro t ht
    have h := hint t ht.1
    have hd0 : 0 ≤ t - ξp := by linarith [ht.1]
    have hd1 : t - ξp ≤ 1 / a := by linarith [ht.2]
    have k1 : 3 * |lam| * S / a * (t - ξp) ≤ 3 * S / (16 * a) := by
      have e1 : 3 * |lam| * S / a * (t - ξp) ≤ 3 * (a / 16) * S / a * (1 / a) := by
        have h0 : 0 ≤ 3 * |lam| * S / a := by positivity
        calc 3 * |lam| * S / a * (t - ξp) ≤ 3 * |lam| * S / a * (1 / a) :=
              mul_le_mul_of_nonneg_left hd1 h0
          _ ≤ 3 * (a / 16) * S / a * (1 / a) := by gcongr
      have e2 : 3 * (a / 16) * S / a * (1 / a) = 3 * S / (16 * a) := by field_simp
      linarith
    have k2 : psivC * P ^ (-(M / 50)) * (A + S) * (1 + t - ξp) ≤
        2 * psivC * P ^ (-(M / 50)) * (A + S) := by
      have h0 : 0 ≤ psivC * P ^ (-(M / 50)) * (A + S) := by positivity
      have h1 : 1 + t - ξp ≤ 2 := by
        have : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha1
        linarith
      nlinarith
    linarith
  -- the `L²(m)` norm on `J`
  obtain ⟨hIv, hv2⟩ := re_sq_integral_le ha wv
  have hJ : ξp ≤ ξp + 1 / a := by have : 0 < 1 / a := by positivity
                                  linarith
  have hnorm : ∫ t in ξp..(ξp + 1 / a), rowRe ha wv t ^ 2 * gw a t ≤
      ‖(wv : Lp ℂ 2 (ouMeasure a))‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hJ]
    have e : (fun t => rowRe ha wv t ^ 2 * gw a t) =
        fun x => gw a x * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re ^ 2 := by
      funext x; unfold rowRe; ring
    rw [e]
    refine le_trans (setIntegral_mono_set hIv ?_ ?_) hv2
    · exact Filter.Eventually.of_forall fun x => mul_nonneg (gw_pos a x).le (sq_nonneg _)
    · exact Filter.Eventually.of_forall fun x hx => by
        simp only [mem_Ioc] at hx
        exact (lt_of_lt_of_le (by linarith) hx.1.le : (0 : ℝ) < x)
  have hc : ContinuousOn (rowRe ha wv) (Icc ξp (ξp + 1 / a)) := by
    have hcv : ContinuousOn (rowRe ha wv) (Ici 0) :=
      Complex.continuous_re.comp_continuousOn (by
        have := (mem_formDomain_of_ouDomain ha wv)
        exact (ouRep_spec ha this).1)
    exact hcv.mono fun x hx => mem_Ici.mpr (by linarith [hx.1])
  have hX := xlow_bound ha0 (by linarith) (norm_nonneg _) hc hvar hnorm
  -- `a e^{ξ₊ + 1/(2a)}/m(ξ₊) ≤ 120e³aP`
  have hlogP : a ≤ 3 * log P := by
    have h1 := Real.log_le_log (exp_pos _) H.hPa.1
    rw [Real.log_exp] at h1; linarith
  have hP2 : P₂ ≤ P := by
    have h1 : log P₂ ≤ a / 3 := by have := hβ₃ β hβ3; simp only [famA] at this; linarith
    have h2 : P₂ ≤ exp (a / 3) := by
      calc P₂ = exp (log P₂) := (Real.exp_log (by linarith)).symm
        _ ≤ exp (a / 3) := exp_le_exp.mpr h1
    linarith [H.hPa.1]
  have hc2' := hcut2 P hP2
  have hc := innerC0_bounds
  have hξd : ξp - 1 ≤ (M * log P + 2) / P := by
    rw [hξp]
    have : (M * log P - innerC0) / P ≤ (M * log P + 2) / P :=
      div_le_div_of_nonneg_right (by linarith) hP0.le
    linarith
  have hgw : gw a 1 * exp (-(1 / 2)) ≤ gw a ξp := by
    unfold gw
    rw [← Real.exp_add]
    apply exp_le_exp.mpr
    have h0 : 0 ≤ ξp - 1 := by linarith
    have h1 : a * (ξp ^ 2 - 1) ≤ 3 * a * (ξp - 1) := by
      have : ξp ^ 2 - 1 = (ξp - 1) * (ξp + 1) := by ring
      rw [this]
      have : (ξp - 1) * (ξp + 1) ≤ (ξp - 1) * 3 := mul_le_mul_of_nonneg_left (by linarith) h0
      nlinarith
    have h2 : 3 * a * (ξp - 1) ≤ 3 * (3 * log P) * ((M * log P + 2) / P) := by
      have hlog0 : 0 ≤ log P := by linarith
      exact mul_le_mul (by linarith) hξd h0 (by positivity)
    have h3 : 3 * (3 * log P) * ((M * log P + 2) / P) ≤ 1 := by
      rw [show 3 * (3 * log P) * ((M * log P + 2) / P) = 9 * log P * (M * log P + 2) / P by ring,
        div_le_one hP0]
      exact hc2'
    nlinarith
  have hm1 := H.hm1.1
  have hgw1 : gw a 1 = exp (-(a / 2)) := by unfold gw; congr 1; ring
  have hratio : a * exp (ξp + 1 / (2 * a)) / gw a ξp ≤ 120 * exp 3 * a * P := by
    have hgpos : 0 < gw a ξp := gw_pos a ξp
    rw [div_le_iff₀ hgpos]
    have hexp : exp (ξp + 1 / (2 * a)) ≤ exp (5 / 2) := by
      apply exp_le_exp.mpr
      have : 1 / (2 * a) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hm1' : 1 ≤ 120 * (P * gw a 1) := by rw [hgw1]; linarith
    have e : exp (5 / 2) = exp 3 * exp (-(1 / 2)) := by rw [← Real.exp_add]; norm_num
    calc a * exp (ξp + 1 / (2 * a)) ≤ a * exp (5 / 2) := mul_le_mul_of_nonneg_left hexp ha0.le
      _ = a * exp 3 * exp (-(1 / 2)) * 1 := by rw [e]; ring
      _ ≤ a * exp 3 * exp (-(1 / 2)) * (120 * (P * gw a 1)) :=
          mul_le_mul_of_nonneg_left hm1' (by positivity)
      _ = 120 * exp 3 * a * P * (gw a 1 * exp (-(1 / 2))) := by ring
      _ ≤ 120 * exp 3 * a * P * gw a ξp :=
          mul_le_mul_of_nonneg_left hgw (by positivity)
  have hsqrt : √(a * exp (ξp + 1 / (2 * a)) / gw a ξp) ≤ 11 * exp 2 * (1 + a) * √P := by
    have h1 : √(a * exp (ξp + 1 / (2 * a)) / gw a ξp) ≤ √(120 * exp 3 * a * P) :=
      Real.sqrt_le_sqrt hratio
    have h2 : √(120 * exp 3 * a * P) = √(120 * exp 3 * a) * √P := by
      rw [Real.sqrt_mul (by positivity)]
    have h3 : √(120 * exp 3 * a) ≤ 11 * exp 2 * (1 + a) := by
      rw [Real.sqrt_le_left (by positivity)]
      have e1 : exp 3 ≤ exp 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; exact exp_le_exp.mpr (by norm_num)
      have e2 : 1 ≤ exp 2 := Real.one_le_exp (by norm_num)
      have e3 : a ≤ (1 + a) ^ 2 := by nlinarith
      have e4 : 120 * exp 3 * a ≤ 120 * exp 2 ^ 2 * (1 + a) ^ 2 := by
        have : 0 ≤ exp 3 := (exp_pos _).le
        have k1 : 120 * exp 3 * a ≤ 120 * exp 3 * (1 + a) ^ 2 :=
          mul_le_mul_of_nonneg_left e3 (by positivity)
        have k2 : 120 * exp 3 * (1 + a) ^ 2 ≤ 120 * exp 2 ^ 2 * (1 + a) ^ 2 := by
          have : 0 ≤ (1 + a) ^ 2 := by positivity
          nlinarith
        linarith
      nlinarith [sq_nonneg (exp 2 * (1 + a))]
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _))
  have hfin : ‖(wv : Lp ℂ 2 (ouMeasure a))‖ * √(a * exp (ξp + 1 / (2 * a)) / gw a ξp) ≤
      11 * exp 2 * (1 + a) * √P * ‖(wv : Lp ℂ 2 (ouMeasure a))‖ := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)
  have e : δ = (3 / (16 * a) + 2 * psivC * P ^ (-(M / 50))) * S +
      2 * psivC * P ^ (-(M / 50)) * A := by
    rw [hδ]; field_simp; ring
  linarith

end ThermoBlowup
