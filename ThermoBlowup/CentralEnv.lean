import ThermoBlowup.WeakArtificial

/-!
# Central modal derivatives as prepared sources and the ambient kernel moments:
`centralenvv4:forcing`, `centralenvv4:hot`, `centralenvv4:spatial`, `centralenvv4:prepared`,
`ambientkernelv4:theorem`

* Lemma `centralenvv4:forcing`: `diff_eigen_equation` (equation `centralenvv4:equation`,
  `(λ - 𝓛)φ̇ = (𝓛̇ - λ̇)φ` from differentiating `(𝓛 - λ)φ = 0`).
* Theorem `centralenvv4:hot`: `hot_power_supersolution` (`w = (1 + x)^{5/4}` satisfies
  `-νw'' + axw' ≥ (a/2)w` for `x ≥ 1`, `0 < ν ≤ 1`, `a ≥ 2`).
* Theorem `centralenvv4:spatial`: `dilation_compact_bound` (`|DW| = x|W'| ≤ 3|W'|` on `[0, 3]`).
* Corollary `centralenvv4:prepared`: `prepared_three_terms` (`√PN + NP + N ≤ 3NP`),
  `tail_weight_absorb` (`(1 + x)^{5/4}/(1 + x)^J ≤ 1` for `J ≥ 5/4`).
* Theorem `ambientkernelv4:theorem`: `field_component_chain`
  (`‖R‖ + |k|‖F_a‖ ≤ (A + BC)/√P`).
-/

open Real Set

namespace ThermoBlowup

/-! ### Lemma `centralenvv4:forcing` -/

section Forcing

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- **Lemma `centralenvv4:forcing`, equation `centralenvv4:equation`.** Differentiating
`(𝓛 - λ)φ = 0` gives `𝓛̇φ + 𝓛φ̇ - λ̇φ - λφ̇ = 0`, i.e. `λφ̇ - 𝓛φ̇ = 𝓛̇φ - λ̇φ = F`. -/
theorem diff_eigen_equation {Ldφ Lφd φ φd : X} {lam lamd : ℝ}
    (h : Ldφ + Lφd - lamd • φ - lam • φd = 0) : lam • φd - Lφd = Ldφ - lamd • φ := by
  have e : lam • φd - Lφd - (Ldφ - lamd • φ) = -(Ldφ + Lφd - lamd • φ - lam • φd) := by abel
  rw [h, neg_zero] at e
  exact sub_eq_zero.mp e

end Forcing

/-! ### Theorem `centralenvv4:hot` -/

/-- **Theorem `centralenvv4:hot`, the hot barrier.** For `x ≥ 1`, `ν ≤ 1` and `a ≥ 2`, the
function `w = (1 + x)^{5/4}`, with `w' = (5/4)(1 + x)^{1/4}` and `w'' = (5/16)(1 + x)^{-3/4}`,
satisfies `-νw'' + axw' ≥ (a/2)w`. -/
theorem hot_power_supersolution {x ν a : ℝ} (hx : 1 ≤ x) (hν1 : ν ≤ 1)
    (ha : 2 ≤ a) :
    a / 2 * (1 + x) ^ ((5 : ℝ) / 4) ≤
      -(ν * (5 / 16 * (1 + x) ^ (-((3 : ℝ) / 4)))) + a * x * (5 / 4 * (1 + x) ^ ((1 : ℝ) / 4)) := by
  set y := 1 + x with hy
  have hy2 : 2 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  set s := y ^ ((1 : ℝ) / 4) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hy0 _
  have h54 : y ^ ((5 : ℝ) / 4) = y * s := by
    rw [hs, show (5 : ℝ) / 4 = 1 + 1 / 4 by norm_num, Real.rpow_add hy0, Real.rpow_one]
  have h34 : y ^ (-((3 : ℝ) / 4)) = s / y := by
    rw [hs, show (-((3 : ℝ) / 4)) = 1 / 4 - 1 by norm_num, Real.rpow_sub hy0, Real.rpow_one]
  rw [h54, h34]
  have hxy : x = y - 1 := by rw [hy]; ring
  rw [hxy]
  have key : ν * (5 / 16) / y ≤ a * (3 * y / 4 - 5 / 4) := by
    have h1 : ν * (5 / 16) / y ≤ 5 / 32 := by
      rw [div_le_iff₀ hy0]; nlinarith
    have h2 : 1 / 2 ≤ a * (3 * y / 4 - 5 / 4) := by nlinarith
    linarith
  have e : -(ν * (5 / 16 * (s / y))) + a * (y - 1) * (5 / 4 * s) - a / 2 * (y * s) =
      s * (a * (3 * y / 4 - 5 / 4) - ν * (5 / 16) / y) := by
    field_simp; ring
  have : 0 ≤ s * (a * (3 * y / 4 - 5 / 4) - ν * (5 / 16) / y) :=
    mul_nonneg hs0.le (by linarith)
  linarith

/-! ### Theorem `centralenvv4:spatial` -/

/-- **Theorem `centralenvv4:spatial`, equation `centralenvv4:compact`.** On `[0, 3]`:
`|DW| = |xW'| ≤ 3|W'|`, so `sup_{[0,3]}|DW| ≤ 3NP` from `|W'| ≤ NP`. -/
theorem dilation_compact_bound {x W' N P : ℝ} (hx0 : 0 ≤ x) (hx3 : x ≤ 3) (hW : |W'| ≤ N * P) :
    |x * W'| ≤ 3 * (N * P) := by
  rw [abs_mul, abs_of_nonneg hx0]
  calc x * |W'| ≤ 3 * |W'| := mul_le_mul_of_nonneg_right hx3 (abs_nonneg _)
    _ ≤ 3 * (N * P) := by linarith

/-! ### Corollary `centralenvv4:prepared` -/

/-- **Corollary `centralenvv4:prepared`, equation `centralenvv4:preparedbound`.** The three terms
of the prepared norm, `√P‖Dφ̇‖ ≤ √PN`, `sup_{[0,3]} ≤ NP`, tail `≤ N`, add to `≤ 3NP` for
`P ≥ 1`. -/
theorem prepared_three_terms {x y z N P : ℝ} (hP : 1 ≤ P) (hN : 0 ≤ N) (hx0 : 0 ≤ x)
    (hx : x ≤ N) (hy : y ≤ N * P) (hz : z ≤ N) : √P * x + y + z ≤ 3 * (N * P) := by
  have hP0 : 0 ≤ P := by linarith
  have hsP : √P ≤ P := by
    rw [Real.sqrt_le_left hP0]; nlinarith
  have h1 : √P * x ≤ P * N := mul_le_mul hsP hx hx0 hP0
  have h2 : N ≤ N * P := le_mul_of_one_le_right hN hP
  linarith

/-- **Corollary `centralenvv4:prepared`, the fuel tail weight.** For `x ≥ 0` and `J ≥ 5/4`:
`(1 + x)^{5/4}/(1 + x)^J ≤ 1`. -/
theorem tail_weight_absorb {x J : ℝ} (hx : 0 ≤ x) (hJ : 5 / 4 ≤ J) :
    (1 + x) ^ ((5 : ℝ) / 4) / (1 + x) ^ J ≤ 1 := by
  have h1 : 1 ≤ 1 + x := by linarith
  have hpos : 0 < (1 + x) ^ J := Real.rpow_pos_of_pos (by linarith) J
  rw [div_le_one hpos]
  exact Real.rpow_le_rpow_of_exponent_le h1 hJ

/-! ### Theorem `ambientkernelv4:theorem` -/

/-- **Theorem `ambientkernelv4:theorem`, the field component.** With `‖R‖ ≤ A/√P`,
`|k| ≤ B/P` and `‖F_a‖_X ≤ C√P` (`P > 0`, `B ≥ 0`): `‖W‖ ≤ ‖R‖ + |k|‖F_a‖ ≤ (A + BC)/√P`. -/
theorem field_component_chain {nR k nF A B C P : ℝ} (hP : 0 < P) (hB : 0 ≤ B)
    (hR : nR ≤ A / √P) (hk : |k| ≤ B / P) (hF : nF ≤ C * √P) (hnF : 0 ≤ nF) :
    nR + |k| * nF ≤ (A + B * C) / √P := by
  have hs : 0 < √P := Real.sqrt_pos.mpr hP
  have h1 : |k| * nF ≤ B / P * (C * √P) := mul_le_mul hk hF hnF (by positivity)
  have e : B / P * (C * √P) = B * C / √P := by
    have hss : √P * √P = P := Real.mul_self_sqrt hP.le
    rw [div_mul_eq_mul_div, div_eq_div_iff hP.ne' hs.ne']
    linear_combination (B * C) * hss
  have e2 : (A + B * C) / √P = A / √P + B * C / √P := by ring
  linarith

end ThermoBlowup
