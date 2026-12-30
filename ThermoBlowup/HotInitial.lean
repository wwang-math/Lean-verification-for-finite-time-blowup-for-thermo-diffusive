import ThermoBlowup.HotFlat

/-!
# Hot initial data and hot gradients: `hottempv5:initialdata`, `hottempgradv5:theorem`,
`hotfuelgradv5:prepared`

* Proposition `hottempv5:initialdata`: `cutoff_perturbation_nonpos`
  (`v₀ = (χ - 1)(ρB₀ + y_h) ≤ 0`), `cutoff_cap` (`χ(Θ + y_h/q) ≤ CΘ`), `exp_quarter_dominates`
  (`e^{B/4} ≥ B²/32`, so `δ₀(R/(λb_h))^{1/2} ≫ B₀`).
* Theorem `hottempgradv5:theorem`: `far_radius_bounds` (for `r = c/(Nax)`: `r·ax ≤ c/N`,
  `r²a ≤ c²/(N²a x²)`), `far_gradient_chain`
  (`x(r⁻¹A + rB) ≤ (Nax²/c)A + (c/(Na))B`), `outer_end_ratio` (`4Ξ(t) ≥ 3Ξ(s)`).
* Corollary `hotfuelgradv5:prepared`: `absorption_cap` (`λ²e^{T^ρ} ≤ e^{W - (1 - σ^ρ)B} ≤ 1`),
  `prepared_tail_chain`.
-/

open Real Set

namespace ThermoBlowup

/-! ### Proposition `hottempv5:initialdata` -/

/-- **Proposition `hottempv5:initialdata`, the initial perturbation.** If `0 ≤ χ ≤ 1` and
`ρB₀ + y_h ≥ 0`, then `v₀ = (χ - 1)(ρB₀ + y_h) ≤ 0`. -/
theorem cutoff_perturbation_nonpos {χ ρB yh : ℝ} (hχ1 : χ ≤ 1) (hpos : 0 ≤ ρB + yh) :
    (χ - 1) * (ρB + yh) ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos

/-- **Proposition `hottempv5:initialdata`, the temperature cap.** If `0 ≤ χ ≤ 1`,
`0 ≤ Θ + y_h/q ≤ CΘ`, then `0 ≤ χ(Θ + y_h/q) ≤ CΘ`. -/
theorem cutoff_cap {χ Θ yhq C : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) (h0 : 0 ≤ Θ + yhq)
    (h1 : Θ + yhq ≤ C * Θ) : 0 ≤ χ * (Θ + yhq) ∧ χ * (Θ + yhq) ≤ C * Θ := by
  refine ⟨mul_nonneg hχ0 h0, ?_⟩
  calc χ * (Θ + yhq) ≤ 1 * (Θ + yhq) := mul_le_mul_of_nonneg_right hχ1 h0
    _ = Θ + yhq := one_mul _
    _ ≤ C * Θ := h1

/-- **Proposition `hottempv5:initialdata`, the exterior growth.** For `B ≥ 0`,
`e^{B/4} ≥ B²/32`; hence `e^{B/4} ≥ CB` once `B ≥ 32C`. -/
theorem exp_quarter_dominates {B C : ℝ} (hB : 0 ≤ B) (hBC : 32 * C ≤ B) :
    B ^ 2 / 32 ≤ Real.exp (B / 4) ∧ C * B ≤ Real.exp (B / 4) := by
  have h := Real.pow_div_factorial_le_exp (B / 4) (by positivity) 2
  norm_num [Nat.factorial] at h
  have h1 : B ^ 2 / 32 ≤ Real.exp (B / 4) := by
    have : (B / 4) ^ 2 / 2 = B ^ 2 / 32 := by ring
    linarith
  refine ⟨h1, ?_⟩
  have h2 : C * B ≤ B ^ 2 / 32 := by nlinarith
  linarith

/-! ### Theorem `hottempgradv5:theorem` -/

/-- **Theorem `hottempgradv5:theorem`, the far radius.** For `r = c/(Nax)` (`c, N, a, x > 0`):
`r·ax = c/N` and `r²a = c²/(N²ax²)`. -/
theorem far_radius_bounds {c N a x : ℝ} (hc : 0 < c) (hN : 0 < N) (ha : 0 < a) (hx : 0 < x) :
    c / (N * a * x) * (a * x) = c / N ∧ (c / (N * a * x)) ^ 2 * a = c ^ 2 / (N ^ 2 * a * x ^ 2) := by
  constructor <;> field_simp

/-- **Theorem `hottempgradv5:theorem`, equation `hottempgradv5:far`.** With the local estimate
`|v_x| ≤ C(r⁻¹A + rB)` and `r = c/(Nax)`, `|Dv| = x|v_x| ≤ C((Nax²/c)A + (c/(Na))B)`. -/
theorem far_gradient_chain {vx A B C c N a x : ℝ} (hc : 0 < c) (hN : 0 < N) (ha : 0 < a)
    (hx : 0 < x) (hv : |vx| ≤ C * ((c / (N * a * x))⁻¹ * A + c / (N * a * x) * B)) :
    x * |vx| ≤ C * (N * a * x ^ 2 / c * A + c / (N * a) * B) := by
  have e : x * (C * ((c / (N * a * x))⁻¹ * A + c / (N * a * x) * B)) =
      C * (N * a * x ^ 2 / c * A + c / (N * a) * B) := by
    field_simp
  rw [← e]
  exact mul_le_mul_of_nonneg_left hv hx.le

/-- **Theorem `hottempgradv5:theorem`, the outer end.** If `Ξ(t) = Ξ(s)e^{-I}` with
`0 ≤ I ≤ log(4/3)`, then `4Ξ(t) ≥ 3Ξ(s)` (`Ξ(s) ≥ 0`). -/
theorem outer_end_ratio {Ξs I : ℝ} (hΞ : 0 ≤ Ξs) (hI : I ≤ Real.log (4 / 3)) :
    3 * Ξs ≤ 4 * (Ξs * Real.exp (-I)) := by
  have h : 3 / 4 ≤ Real.exp (-I) := by
    have h1 : -Real.log (4 / 3) ≤ -I := by linarith
    have h2 : Real.exp (-Real.log (4 / 3)) = 3 / 4 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [← h2]
    exact Real.exp_le_exp.mpr h1
  nlinarith

/-! ### Corollary `hotfuelgradv5:prepared` -/

/-- **Corollary `hotfuelgradv5:prepared`, the remote absorption.** If
`log(λ²) = W - B` and `T^ρ ≤ σ^ρB` (`T ≤ σΘ`, `Θ^ρ = B`), then
`λ²e^{T^ρ} ≤ e^{W - (1 - σ^ρ)B}`, which is `≤ 1` once `W ≤ (1 - σ^ρ)B`. -/
theorem absorption_cap {lam2 W B Tρ σρ : ℝ} (hlam : 0 < lam2) (hlog : Real.log lam2 = W - B)
    (hT : Tρ ≤ σρ * B) (hW : W ≤ (1 - σρ) * B) :
    lam2 * Real.exp Tρ ≤ Real.exp (W - (1 - σρ) * B) ∧ lam2 * Real.exp Tρ ≤ 1 := by
  have h1 : lam2 = Real.exp (W - B) := by rw [← hlog, Real.exp_log hlam]
  have h2 : lam2 * Real.exp Tρ ≤ Real.exp (W - (1 - σρ) * B) := by
    rw [h1, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  refine ⟨h2, h2.trans ?_⟩
  rw [Real.exp_le_one_iff]; linarith

/-- **Corollary `hotfuelgradv5:prepared`, the prepared fuel tail.** If
`|g_u| ≤ NΔP^{-J-2}(1+x)^{7/2}`, `J_sp ≥ 7/2`, `J ≥ H` and `P ≥ 1`, then
`P^H(1+x)^{-J_sp}|g_u| ≤ NΔ` for `x ≥ 0`. -/
theorem prepared_tail_chain {gu N Δ P J H Jsp x : ℝ} (hP : 1 ≤ P) (hx : 0 ≤ x)
    (hNΔ : 0 ≤ N * Δ) (hJ : H ≤ J) (hJsp : 7 / 2 ≤ Jsp)
    (hg : |gu| ≤ N * Δ * P ^ (-J - 2) * (1 + x) ^ ((7 : ℝ) / 2)) :
    P ^ H * (1 + x) ^ (-Jsp) * |gu| ≤ N * Δ := by
  have hP0 : 0 < P := by linarith
  have h1x : 1 ≤ 1 + x := by linarith
  have hPpow : P ^ H * P ^ (-J - 2) ≤ 1 := by
    rw [← Real.rpow_add hP0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hP (by linarith)
  have hxpow : (1 + x) ^ (-Jsp) * (1 + x) ^ ((7 : ℝ) / 2) ≤ 1 := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1x (by linarith)
  have hA : 0 ≤ P ^ H * (1 + x) ^ (-Jsp) := by positivity
  calc P ^ H * (1 + x) ^ (-Jsp) * |gu| ≤ P ^ H * (1 + x) ^ (-Jsp) *
        (N * Δ * P ^ (-J - 2) * (1 + x) ^ ((7 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hg hA
    _ = N * Δ * (P ^ H * P ^ (-J - 2)) * ((1 + x) ^ (-Jsp) * (1 + x) ^ ((7 : ℝ) / 2)) := by ring
    _ ≤ N * Δ * 1 * 1 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hPpow hNΔ) hxpow (by positivity)
        positivity
    _ = N * Δ := by ring

end ThermoBlowup
