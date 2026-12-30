import ThermoBlowup.GramCompatibility

/-!
# Prepared initial fuel: `hotfuelv5:initial`, `hotfuelgradv5:initial`

* `k_rho_pred_ge`, `initial_numerator_neg` (Corollary `hotfuelv5:initial`): for `ρ > 1`,
  `(1 - 1/ρ)^{ρ-1} ≥ e⁻¹`, so the numerator `α + k_f - 2(1 - ρ⁻¹)^{ρ-1} + o` of
  `∂_x log(f/F̄)` is negative once `α + k_f + o < 2e⁻¹`.
* `ratio_antitone`, `initial_fuel_bound`: if `(log f)' ≤ (log F̄)'` on `[b, X]` (positive `f`,
  `F̄`), then `f/F̄` decreases there; hence `N f(b) ≤ F̄(b)` gives `N f ≤ F̄` on `[b, X]`.
* `cutoff_fuel_deriv`, `initial_cutoff_gradient` (Corollary `hotfuelgradv5:initial`):
  `∂_x[χ(λ₀x)f(x)] = λ₀χ'(λ₀x)f + χ(λ₀x)f'`, and with `|χ'| ≤ C`, `0 ≤ χ ≤ 1`,
  `|f'| ≤ CP₀f/x`, `f ≤ F̄`, `x ≥ 1`, `λ₀ ≤ 1 ≤ a₀`: `|∂_x𝓕| ≤ C(P₀ + a₀x)F̄`.

> **Corollary `hotfuelv5:initial`.** If at the initial chart time
> `0 ≤ 𝓕(s₀, x) ≤ N_in(a₀)f_{β₀}(x)` on `[b_h(s₀), X_e(s₀)]`, then `(hotfuelv5:initialdata)`
> follows by choosing `K_h` large and then increasing the initial threshold.
> *Proof.* `∂_x log(f/F̄) = f'/f + H^{ρ-1}w₀' + k_f/x ≤ (α + k_f - 2(1-ρ⁻¹)^{ρ-1} + o(1))/x`;
> since `α → 0` and `(1-ρ⁻¹)^{ρ-1} ≥ e⁻¹`, `f/F̄` decreases; at `b_h`, `N_in f(b_h) ≤ F̄(b_h)`.

> **Corollary `hotfuelgradv5:initial`.** If `𝓕(s₀, x) = χ(λ₀x)f_{β₀}(x)` with a fixed smooth
> cutoff `0 ≤ χ ≤ 1` with bounded derivative, then `(hotfuelgradv5:initialgradient)` holds:
> `|∂_x𝓕(s₀, x)| ≤ C(P₀/x + λ₀)f_{β₀}(x) ≤ C(P₀ + a₀x)F̄(s₀, x)`.
-/

namespace ThermoBlowup

open Set

/-- **Corollary `hotfuelv5:initial`, the constant.** For `ρ > 1`, `e⁻¹ ≤ (1 - 1/ρ)^{ρ-1}`. -/
theorem k_rho_pred_ge {ρ : ℝ} (hρ : 1 < ρ) : Real.exp (-1) ≤ (1 - 1 / ρ) ^ (ρ - 1) := by
  have hρ0 : 0 < ρ := by linarith
  have hx : 0 < 1 - 1 / ρ := by rw [sub_pos, div_lt_one hρ0]; exact hρ
  rw [Real.rpow_def_of_pos hx]
  apply Real.exp_le_exp.mpr
  have hlog := Real.one_sub_inv_le_log_of_pos hx
  have hinv : 1 - (1 - 1 / ρ)⁻¹ = -(1 / (ρ - 1)) := by
    have hρ1 : ρ - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hinv] at hlog
  have h2 : -(1 / (ρ - 1)) * (ρ - 1) ≤ Real.log (1 - 1 / ρ) * (ρ - 1) :=
    mul_le_mul_of_nonneg_right hlog (by linarith)
  have e : -(1 / (ρ - 1)) * (ρ - 1) = -1 := by
    have hρ1 : ρ - 1 ≠ 0 := by linarith
    rw [neg_mul, one_div_mul_cancel hρ1]
  linarith

/-- **Corollary `hotfuelv5:initial`, the numerator.** If `α + k_f + o < 2e⁻¹`, then
`α + k_f - 2(1 - 1/ρ)^{ρ-1} + o < 0`. With `k_f = 1/2` the margin is `2e⁻¹ - 1/2 > 0`. -/
theorem initial_numerator_neg {ρ α kf o : ℝ} (hρ : 1 < ρ) (h : α + kf + o < 2 * Real.exp (-1)) :
    α + kf - 2 * (1 - 1 / ρ) ^ (ρ - 1) + o < 0 := by
  have := k_rho_pred_ge hρ
  linarith

/-- **Corollary `hotfuelv5:initial`, the monotone ratio.** If `f, F̄ > 0` are differentiable on
`[b, X]` with `f'/f ≤ F̄'/F̄` there, then `f/F̄` is antitone on `[b, X]`. -/
theorem ratio_antitone {f F f' F' : ℝ → ℝ} {b X : ℝ}
    (hf : ∀ x ∈ Icc b X, HasDerivAt f (f' x) x) (hF : ∀ x ∈ Icc b X, HasDerivAt F (F' x) x)
    (hfpos : ∀ x ∈ Icc b X, 0 < f x) (hFpos : ∀ x ∈ Icc b X, 0 < F x)
    (hlog : ∀ x ∈ Icc b X, f' x / f x ≤ F' x / F x) :
    AntitoneOn (fun x => f x / F x) (Icc b X) := by
  have hderiv : ∀ x ∈ Icc b X, HasDerivAt (fun x => f x / F x)
      ((f' x * F x - f x * F' x) / F x ^ 2) x :=
    fun x hx => (hf x hx).div (hF x hx) (hFpos x hx).ne'
  have hcont : ContinuousOn (fun x => f x / F x) (Icc b X) := fun x hx =>
    (hderiv x hx).continuousAt.continuousWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc b X) hcont ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hderiv x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx' := Ioo_subset_Icc_self hx
    rw [(hderiv x hx').deriv]
    have h1 := hlog x hx'
    have hfx := hfpos x hx'
    have hFx := hFpos x hx'
    rw [div_le_div_iff₀ hfx hFx] at h1
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    nlinarith

/-- **Corollary `hotfuelv5:initial`, the conclusion.** If `f/F̄` is antitone on `[b, X]`,
`F̄ > 0` and `N f(b) ≤ F̄(b)`, then `N f ≤ F̄` on `[b, X]`. -/
theorem initial_fuel_bound {f F : ℝ → ℝ} {b X N : ℝ} (hbX : b ≤ X)
    (hanti : AntitoneOn (fun x => f x / F x) (Icc b X)) (hFpos : ∀ x ∈ Icc b X, 0 < F x)
    (hN : 0 ≤ N) (hb : N * f b ≤ F b) : ∀ x ∈ Icc b X, N * f x ≤ F x := by
  intro x hx
  have hbmem : b ∈ Icc b X := ⟨le_refl b, hbX⟩
  have h1 : f x / F x ≤ f b / F b := hanti hbmem hx hx.1
  have hFb := hFpos b hbmem
  have hFx := hFpos x hx
  have h2 : N * (f x / F x) ≤ N * (f b / F b) := mul_le_mul_of_nonneg_left h1 hN
  have h3 : N * (f b / F b) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hFb]
    exact hb
  have h4 : N * (f x / F x) ≤ 1 := le_trans h2 h3
  rw [← mul_div_assoc, div_le_one hFx] at h4
  exact h4

/-- **Corollary `hotfuelgradv5:initial`, the derivative of the cutoff fuel.**
`∂_x[χ(λ₀x)f(x)] = λ₀χ'(λ₀x)f(x) + χ(λ₀x)f'(x)`. -/
theorem cutoff_fuel_deriv {χ χ' f : ℝ → ℝ} {f' l0 x : ℝ}
    (hχ : HasDerivAt χ (χ' (l0 * x)) (l0 * x)) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => χ (l0 * y) * f y)
      (l0 * χ' (l0 * x) * f x + χ (l0 * x) * f') x := by
  have h1 : HasDerivAt (fun y => χ (l0 * y)) (χ' (l0 * x) * l0) x :=
    hχ.comp x ((hasDerivAt_id' x).const_mul l0 |>.congr_deriv (mul_one l0))
  convert h1.mul hf using 1
  ring

/-- **Corollary `hotfuelgradv5:initial`, equation `hotfuelgradv5:initialgradient`.** If
`|χ'| ≤ C`, `0 ≤ χ ≤ 1`, `|f'| ≤ CP₀f/x`, `0 ≤ f ≤ F̄`, `x ≥ 1`, `0 ≤ λ₀ ≤ 1 ≤ a₀`, then
`|λ₀χ'f + χf'| ≤ C(P₀ + a₀x)F̄`. -/
theorem initial_cutoff_gradient {χv χd fv fd lam P₀ a₀ C x Fb : ℝ} (hC : 0 ≤ C)
    (hχ0 : 0 ≤ χv) (hχ1 : χv ≤ 1) (hχd : |χd| ≤ C) (hfd : |fd| ≤ C * P₀ / x * fv)
    (hf0 : 0 ≤ fv) (hfF : fv ≤ Fb) (hx : 1 ≤ x) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (ha : 1 ≤ a₀) (hP : 0 ≤ P₀) :
    |lam * χd * fv + χv * fd| ≤ C * (P₀ + a₀ * x) * Fb := by
  have hx0 : 0 < x := by linarith
  have h1 : |lam * χd * fv| ≤ C * fv := by
    rw [abs_mul, abs_mul, abs_of_nonneg hl0, abs_of_nonneg hf0]
    have : lam * |χd| ≤ 1 * C := mul_le_mul hl1 hχd (abs_nonneg _) zero_le_one
    nlinarith
  have h2 : |χv * fd| ≤ C * P₀ * fv := by
    rw [abs_mul, abs_of_nonneg hχ0]
    have h3 : C * P₀ / x * fv ≤ C * P₀ * fv := by
      have h4 : C * P₀ / x ≤ C * P₀ := div_le_self (mul_nonneg hC hP) hx
      exact mul_le_mul_of_nonneg_right h4 hf0
    have h5 : χv * |fd| ≤ 1 * |fd| := mul_le_mul_of_nonneg_right hχ1 (abs_nonneg _)
    linarith
  have h6 : |lam * χd * fv + χv * fd| ≤ C * (P₀ + 1) * fv := by
    have := abs_add_le (lam * χd * fv) (χv * fd)
    nlinarith
  have h7 : C * (P₀ + 1) * fv ≤ C * (P₀ + a₀ * x) * Fb := by
    have h8 : P₀ + 1 ≤ P₀ + a₀ * x := by nlinarith
    have h9 : C * (P₀ + 1) ≤ C * (P₀ + a₀ * x) := mul_le_mul_of_nonneg_left h8 hC
    have h10 : 0 ≤ C * (P₀ + 1) := mul_nonneg hC (by linarith)
    calc C * (P₀ + 1) * fv ≤ C * (P₀ + a₀ * x) * fv := mul_le_mul_of_nonneg_right h9 hf0
      _ ≤ C * (P₀ + a₀ * x) * Fb :=
        mul_le_mul_of_nonneg_left hfF (le_trans h10 h9)
  linarith

end ThermoBlowup
