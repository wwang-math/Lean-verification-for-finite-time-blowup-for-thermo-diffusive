import ThermoBlowup.AllPair

/-!
# Hot gradient estimates: `hottempgradv5:localheat`, `hotfuelgradv5:local`,
`hottempgradv5:forcing`, `hotflatv5:comparison`

* Lemma `hottempgradv5:localheat`: `affine_characteristic` (`φ = my + h` with `m' = b₁m`,
  `h' = b₀ + b₁h` solves `φ_t = b₀ + b₁φ`), `characteristic_transform`
  (`W(t,y) = U(t,φ(t,y))` satisfies `W_t = (d/m²)W_yy + F`), `characteristic_size`
  (`|e^κ - 1| ≤ 2|κ|` for `|κ| ≤ 1`), `half_gaussian_moment`
  (`∫_0^∞ye^{-cy²}dy = 1/(2c)`), `heat_derivative_L1` (`∫_0^∞|∂_yG_τ| = (4πτ)^{-1/2}`).
* Lemma `hotfuelgradv5:local`: `fuel_gradient_chain` (`F = cU`, `sup|F| ≤ C₀sup|U|`).
* Lemma `hottempgradv5:forcing`: `log_growth_bound` (`1 + log x ≤ 3√(1 + x)`),
  `monotone_of_log_deriv_nonneg` (`G(v) ≤ G(2δ)`).
* Corollary `hotflatv5:comparison`: `barrier_heat_identity`
  (`(∂_τ - ∂_X²)[εe^{C(τ-τ₀)}(1 + X²)] = εe^{C(τ-τ₀)}(C(1 + X²) - 2)`).
-/

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

/-! ### Lemma `hottempgradv5:localheat` -/

/-- **Lemma `hottempgradv5:localheat`, the affine characteristic.** If `m' = b₁m` and
`h' = b₀ + b₁h` at `t`, then `φ(t, y) = m(t)y + h(t)` has `∂_tφ = b₀ + b₁φ`. -/
theorem affine_characteristic {m h : ℝ → ℝ} {md hd b₀ b₁ t y : ℝ} (hm : HasDerivAt m md t)
    (hh : HasDerivAt h hd t) (hmd : md = b₁ * m t) (hhd : hd = b₀ + b₁ * h t) :
    HasDerivAt (fun t => m t * y + h t) (b₀ + b₁ * (m t * y + h t)) t := by
  have := (hm.mul_const y).add hh
  refine this.congr_deriv ?_
  rw [hmd, hhd]; ring

/-- **Lemma `hottempgradv5:localheat`, the change of variables.** At a point, if
`U_t = dU_yy - (b₀ + b₁φ)U_y + F`, `W_t = U_t + U_yφ_t` with `φ_t = b₀ + b₁φ`, and
`W_yy = m²U_yy` (`m ≠ 0`), then `W_t = (d/m²)W_yy + F`. -/
theorem characteristic_transform {Ut Uy Uyy Wt Wyy d b₀ b₁ φ φt F m : ℝ} (hm : m ≠ 0)
    (hU : Ut = d * Uyy - (b₀ + b₁ * φ) * Uy + F) (hW : Wt = Ut + Uy * φt)
    (hφ : φt = b₀ + b₁ * φ) (hWyy : Wyy = m ^ 2 * Uyy) :
    Wt = d / m ^ 2 * Wyy + F := by
  rw [hW, hU, hφ, hWyy]
  field_simp
  ring

/-- **Lemma `hottempgradv5:localheat`, `m = 1 + O(c_*)`.** For `|κ| ≤ 1`, `|e^κ - 1| ≤ 2|κ|`. -/
theorem characteristic_size {κ : ℝ} (hκ : |κ| ≤ 1) : |Real.exp κ - 1| ≤ 2 * |κ| := by
  have h := Real.abs_exp_sub_one_le hκ
  linarith [abs_nonneg κ]

/-- **Lemma `hottempgradv5:localheat`, the half-Gaussian first moment.**
`∫_0^∞ye^{-cy²}dy = 1/(2c)` for `c > 0`. -/
theorem half_gaussian_moment {c : ℝ} (hc : 0 < c) :
    ∫ y in Ioi (0 : ℝ), y * Real.exp (-c * y ^ 2) = 1 / (2 * c) := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t => -Real.exp (-c * t ^ 2) / (2 * c))
      (t * Real.exp (-c * t ^ 2)) t := by
    intro t _
    have h := (((hasDerivAt_pow 2 t).const_mul (-c)).exp).neg.div_const (2 * c)
    convert h using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [eq_div_iff (by positivity)]
    ring
  have hlim : Tendsto (fun t => -Real.exp (-c * t ^ 2) / (2 * c)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -c * t ^ 2) atTop atBot := by
      have := (tendsto_pow_atTop (two_ne_zero (α := ℕ))).const_mul_atTop hc
      exact tendsto_neg_atTop_atBot.comp this |>.congr fun t => by simp [neg_mul]
    have h2 := (Real.tendsto_exp_atBot.comp h1).neg.div_const (2 * c)
    simpa using h2
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrable_mul_exp_neg_mul_sq hc).integrableOn hlim]
  simp
  field_simp

/-- **Lemma `hottempgradv5:localheat`, the derivative of the heat kernel.** For
`G_τ(y) = (4πτ)^{-1/2}e^{-y²/(4τ)}`, `∫_0^∞|∂_yG_τ| = ∫_0^∞(y/(2τ))G_τ = (4πτ)^{-1/2}`, so the
full-line `L¹` norm is `C τ^{-1/2}`. -/
theorem heat_derivative_L1 {τ : ℝ} (hτ : 0 < τ) :
    ∫ y in Ioi (0 : ℝ), y / (2 * τ) * ((4 * π * τ) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / (4 * τ)) * y ^ 2)) =
      (4 * π * τ) ^ (-(1 : ℝ) / 2) := by
  have h := half_gaussian_moment (c := 1 / (4 * τ)) (by positivity)
  have e : (fun y => y / (2 * τ) * ((4 * π * τ) ^ (-(1 : ℝ) / 2) *
      Real.exp (-(1 / (4 * τ)) * y ^ 2))) =
      fun y => (1 / (2 * τ) * (4 * π * τ) ^ (-(1 : ℝ) / 2)) *
        (y * Real.exp (-(1 / (4 * τ)) * y ^ 2)) := by
    funext y; ring
  rw [e, integral_const_mul, h]
  field_simp
  ring

/-! ### Lemma `hotfuelgradv5:local` -/

/-- **Lemma `hotfuelgradv5:local`.** With `F = cU` and `|c| ≤ C₀`, `sup|F| ≤ C₀sup|U|`; the unit
estimate `|U_y(t₁, 0)| ≤ C(sup|U| + sup|F|)` then gives `|U_y(t₁, 0)| ≤ C(1 + C₀)sup|U|`. -/
theorem fuel_gradient_chain {Uy S F c C C₀ : ℝ} (hC : 0 ≤ C) (hc : |c| ≤ C₀) (hS : 0 ≤ S)
    (hF : |F| ≤ |c| * S) (hunit : |Uy| ≤ C * (S + |F|)) : |Uy| ≤ C * (1 + C₀) * S := by
  have h1 : |F| ≤ C₀ * S := le_trans hF (mul_le_mul_of_nonneg_right hc hS)
  have h2 : C * (S + |F|) ≤ C * (S + C₀ * S) := mul_le_mul_of_nonneg_left (by linarith) hC
  linarith [show C * (S + C₀ * S) = C * (1 + C₀) * S by ring]

/-! ### Lemma `hottempgradv5:forcing` -/

/-- **Lemma `hottempgradv5:forcing`, the logarithm.** For `x ≥ 1`, `1 + log x ≤ 3√(1 + x)`. -/
theorem log_growth_bound {x : ℝ} (hx : 1 ≤ x) : 1 + Real.log x ≤ 3 * √(1 + x) := by
  have h1 : Real.log x ≤ x ^ ((1 : ℝ) / 2) / (1 / 2) :=
    Real.log_le_rpow_div (by linarith) (by norm_num)
  have h2 : x ^ ((1 : ℝ) / 2) = √x := (Real.sqrt_eq_rpow x).symm
  have h3 : √x ≤ √(1 + x) := Real.sqrt_le_sqrt (by linarith)
  have h4 : 1 ≤ √(1 + x) := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  rw [h2] at h1
  linarith

/-- **Lemma `hottempgradv5:forcing`, the reaction factor.** If `∂_v log G ≥ 0`, i.e. `G' ≥ 0`
on `[v, w]`, then `G(v) ≤ G(w)`; with `v ≤ 2δ` this is `G(v) ≤ G(2δ)`. -/
theorem monotone_of_log_deriv_nonneg {G G' : ℝ → ℝ} {v w : ℝ} (hvw : v ≤ w)
    (hd : ∀ z, HasDerivAt G (G' z) z) (hpos : ∀ z ∈ Icc v w, 0 ≤ G' z) : G v ≤ G w := by
  have hmono : MonotoneOn G (Icc v w) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc v w)
    · exact fun z _ => (hd z).continuousAt.continuousWithinAt
    · exact fun z _ => (hd z).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      rw [(hd z).deriv]
      exact hpos z ⟨hz.1.le, hz.2.le⟩
  exact hmono ⟨le_refl v, hvw⟩ ⟨hvw, le_refl w⟩ hvw

/-! ### Corollary `hotflatv5:comparison` -/

/-- **Corollary `hotflatv5:comparison`, the auxiliary barrier.** For
`w(τ, X) = εe^{C(τ - τ₀)}(1 + X²)`: `∂_τw = Cw` and `∂_X²w = 2εe^{C(τ-τ₀)}`, so
`(∂_τ - ∂_X²)w = εe^{C(τ-τ₀)}(C(1 + X²) - 2)`, which dominates any Lipschitz reaction
`Λw` when `C ≥ Λ + 2`. -/
theorem barrier_heat_identity {ε C τ₀ τ X : ℝ} :
    HasDerivAt (fun τ => ε * Real.exp (C * (τ - τ₀)) * (1 + X ^ 2))
      (C * (ε * Real.exp (C * (τ - τ₀)) * (1 + X ^ 2))) τ ∧
    HasDerivAt (fun X => ε * Real.exp (C * (τ - τ₀)) * (2 * X))
      (2 * (ε * Real.exp (C * (τ - τ₀)))) X ∧
    HasDerivAt (fun X => ε * Real.exp (C * (τ - τ₀)) * (1 + X ^ 2))
      (ε * Real.exp (C * (τ - τ₀)) * (2 * X)) X := by
  refine ⟨?_, ?_, ?_⟩
  · have h := ((((hasDerivAt_id' τ).sub_const τ₀).const_mul C).exp.const_mul ε).mul_const
      (1 + X ^ 2)
    convert h using 1
    ring
  · have h := ((hasDerivAt_id' X).const_mul 2).const_mul (ε * Real.exp (C * (τ - τ₀)))
    convert h using 1
    ring
  · have h := ((hasDerivAt_pow 2 X).const_add 1).const_mul (ε * Real.exp (C * (τ - τ₀)))
    convert h using 1
    simp

/-- **Corollary `hotflatv5:comparison`, positivity of the barrier.** If `C ≥ Λ + 2` and `ε ≥ 0`,
then `εe^{C(τ-τ₀)}(C(1 + X²) - 2) ≥ Λεe^{C(τ-τ₀)}(1 + X²)`. -/
theorem barrier_dominates {ε C Λ τ₀ τ X : ℝ} (hε : 0 ≤ ε) (hC : Λ + 2 ≤ C) :
    Λ * (ε * Real.exp (C * (τ - τ₀)) * (1 + X ^ 2)) ≤
      ε * Real.exp (C * (τ - τ₀)) * (C * (1 + X ^ 2) - 2) := by
  have hE : 0 ≤ ε * Real.exp (C * (τ - τ₀)) := mul_nonneg hε (Real.exp_pos _).le
  have h1 : Λ * (1 + X ^ 2) ≤ C * (1 + X ^ 2) - 2 := by nlinarith [sq_nonneg X]
  have := mul_le_mul_of_nonneg_left h1 hE
  linarith

end ThermoBlowup
