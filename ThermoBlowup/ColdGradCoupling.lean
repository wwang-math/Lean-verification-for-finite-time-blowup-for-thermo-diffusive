/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Gradient estimates from undifferentiated forcing: the weighted supremum conclusion

This file proves the weighted supremum conclusion (`r = ∞`) of Theorem `coldgradv5:theorem`
of the paper (`coldgradv5_sup`): for a scalar field with

  `z_s = d z_xx − A(s) x z_x + ε(s) z + G`,  `z_x(s, 0) = 0`,  `|z_x(s, ζ(s))| ≤ H(s)`

on the moving interval `0 ≤ x ≤ ζ(s)`, `0 < d ≤ k`, and `m_k(s, x) = e^{−a(s)x²/(2k)}`,

  `m_k|z_x(s)| ≤ N(a(s)){F(s) + H(s)m_k(s, ζ(s))} + N(a(s₀))e^{−c∫_{s₀}^s a}sup m_k|z_x(s₀)|`

whenever `sup m_k|G(s)| ≤ F(s)`, under the slow-variation hypotheses of the statement.  No
derivative of `G` is used.

The proof is not the paper's (which goes through the evolution family of the differentiated
equation and a short-time smoothing estimate).  It is a coupling argument.  The two-point
function `Z(s, x, y) = z(s, x) − z(s, y)` solves a degenerate parabolic equation on the triangle
`0 ≤ y ≤ x ≤ ζ(s)` whose forcing is `G(s, x) − G(s, y)` (`CouplingComparison.lean`).  The barrier

  `Ψ(s, x, y) = c(s)·J(θ(s), x, y) + α(s)·𝓛(8κ(s) + 4, J(κ(s), x, y))`,  `κ = a/k`,

with `J(θ, x, y) = ∫_y^x e^{θt²/2}dt` and the concave profile
`𝓛(L, ρ) = Lρ − 2[(2 + ρ)log(1 + ρ/2) − ρ]`, is a supersolution:

* the Gaussian part `c·J(θ)` carries the initial gradient; its exponent
  `θ = a/k − 1 − a·g(Θ)`, `Θ = ∫_{s₀}^s a`, moves away from the critical value `a/k` along a
  logistic transition `g`, which makes the amplitude `c = S₀Λ(Θ)` decay like `e^{−(d/(4k))Θ}`;
* the concave part absorbs the forcing: `−d𝓛''(ρ)(e^{κx²/2} + e^{κy²/2})²` dominates
  `F(e^{κx²/2} + e^{κy²/2})` when `α ≥ (2/d)F`, and `α ≥ H m_k(ζ)` gives the boundary inequality
  at `x = ζ(s)`.

On the diagonal `−Ψ_y(s, x, x) = c e^{θx²/2} + α(8κ + 4)e^{κx²/2}`, which is the bound.

The weighted `L¹` conclusion (`r = 1`) of the theorem is not treated here.
-/
import ThermoBlowup.CouplingComparison
import ThermoBlowup.ColdGradSup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Real Set Filter Topology MeasureTheory
open scoped Interval

namespace ThermoBlowup

namespace Coupling

/-! ### The Gaussian primitives -/

/-- `gP θ u = ∫₀ᵘ e^{θt²/2} dt`. -/
noncomputable def gP (θ u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, Real.exp (θ * t ^ 2 / 2)

/-- `gPD θ u = ∫₀ᵘ (t²/2) e^{θt²/2} dt`, the derivative of `gP` in `θ`. -/
noncomputable def gPD (θ u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, t ^ 2 / 2 * Real.exp (θ * t ^ 2 / 2)

lemma gP_hasDerivAt (θ u : ℝ) : HasDerivAt (gP θ) (Real.exp (θ * u ^ 2 / 2)) u := by
  have hc : Continuous fun t : ℝ => Real.exp (θ * t ^ 2 / 2) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
    (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt

lemma gPD_hasDerivAt (θ u : ℝ) :
    HasDerivAt (gPD θ) (u ^ 2 / 2 * Real.exp (θ * u ^ 2 / 2)) u := by
  have hc : Continuous fun t : ℝ => t ^ 2 / 2 * Real.exp (θ * t ^ 2 / 2) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
    (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt

lemma gP_hasDerivAt_param (θ u : ℝ) : HasDerivAt (fun θ => gP θ u) (gPD θ u) θ := by
  have hF : ∀ θ' : ℝ, Continuous fun t : ℝ => Real.exp (θ' * t ^ 2 / 2) := fun θ' => by fun_prop
  have hF' : ∀ θ' : ℝ, Continuous fun t : ℝ => t ^ 2 / 2 * Real.exp (θ' * t ^ 2 / 2) :=
    fun θ' => by fun_prop
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun θ' t => Real.exp (θ' * t ^ 2 / 2))
    (F' := fun θ' t => t ^ 2 / 2 * Real.exp (θ' * t ^ 2 / 2))
    (x₀ := θ) (s := Metric.ball θ 1) (a := 0) (b := u)
    (bound := fun _ => |u| ^ 2 / 2 * Real.exp ((|θ| + 1) * |u| ^ 2 / 2))
    (Metric.ball_mem_nhds θ one_pos)
    (Eventually.of_forall fun θ' => (hF θ').aestronglyMeasurable)
    ((hF θ).intervalIntegrable 0 u) (hF' θ).aestronglyMeasurable
    (Eventually.of_forall fun t ht θ' hθ' => ?_) intervalIntegrable_const
    (Eventually.of_forall fun t ht θ' hθ' => ?_)).2
  · have ht' : |t| ≤ |u| := by
      rcases Set.mem_uIoc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos h1]; exact h2.trans (le_abs_self u)
      · rw [abs_of_nonpos h2]; exact (neg_le_neg h1.le).trans (neg_le_abs u)
    have hθ'' : θ' ≤ |θ| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hθ'
      have := (abs_lt.mp hθ').2
      linarith [le_abs_self θ]
    have h1 : t ^ 2 ≤ |u| ^ 2 := by
      rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht' 2
    have h2 : θ' * t ^ 2 / 2 ≤ (|θ| + 1) * |u| ^ 2 / 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hθ'') (sq_nonneg t),
        mul_nonneg (by positivity : (0 : ℝ) ≤ |θ| + 1) (sub_nonneg.mpr h1)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), Real.abs_exp]
    exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity)
  · have h := ((hasDerivAt_id θ').mul_const (t ^ 2 / 2)).exp
    convert h using 1
    · funext θ''; simp only [id]; ring_nf
    · simp only [id]; ring_nf

lemma continuous_gP : Continuous fun p : ℝ × ℝ => gP p.1 p.2 :=
  intervalIntegral.continuous_parametric_primitive_of_continuous
    (f := fun (θ : ℝ) (t : ℝ) => Real.exp (θ * t ^ 2 / 2)) (by fun_prop)

lemma gP_monotone (θ : ℝ) : Monotone (gP θ) :=
  monotone_of_deriv_nonneg (fun u => (gP_hasDerivAt θ u).differentiableAt)
    fun u => by rw [(gP_hasDerivAt θ u).deriv]; exact (Real.exp_pos _).le

lemma gPD_monotone (θ : ℝ) : Monotone (gPD θ) :=
  monotone_of_deriv_nonneg (fun u => (gPD_hasDerivAt θ u).differentiableAt)
    fun u => by rw [(gPD_hasDerivAt θ u).deriv]; positivity

/-- `J(θ, x, y) = ∫_y^x e^{θt²/2} dt`. -/
noncomputable def Jint (θ x y : ℝ) : ℝ := gP θ x - gP θ y

/-- `∂_θ J(θ, x, y) = ∫_y^x (t²/2) e^{θt²/2} dt`. -/
noncomputable def JintD (θ x y : ℝ) : ℝ := gPD θ x - gPD θ y

lemma Jint_self (θ x : ℝ) : Jint θ x x = 0 := sub_self _

lemma Jint_nonneg (θ : ℝ) {x y : ℝ} (hyx : y ≤ x) : 0 ≤ Jint θ x y :=
  sub_nonneg.mpr (gP_monotone θ hyx)

lemma JintD_nonneg (θ : ℝ) {x y : ℝ} (hyx : y ≤ x) : 0 ≤ JintD θ x y :=
  sub_nonneg.mpr (gPD_monotone θ hyx)

lemma Jint_hasDerivAt_x (θ x y : ℝ) :
    HasDerivAt (fun t => Jint θ t y) (Real.exp (θ * x ^ 2 / 2)) x :=
  (gP_hasDerivAt θ x).sub_const _

lemma Jint_hasDerivAt_y (θ x y : ℝ) :
    HasDerivAt (fun t => Jint θ x t) (-Real.exp (θ * y ^ 2 / 2)) y :=
  (gP_hasDerivAt θ y).const_sub _

lemma Jint_hasDerivAt_param (θ x y : ℝ) : HasDerivAt (fun t => Jint t x y) (JintD θ x y) θ :=
  (gP_hasDerivAt_param θ x).sub (gP_hasDerivAt_param θ y)

/-- `J ≤ (x − y) e^{θx²/2}`. -/
lemma Jint_le {θ x y : ℝ} (hθ : 0 ≤ θ) (hy : 0 ≤ y) (hyx : y ≤ x) :
    Jint θ x y ≤ (x - y) * Real.exp (θ * x ^ 2 / 2) := by
  have h := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc y x) (f := gP θ)
    (C := Real.exp (θ * x ^ 2 / 2))
    (fun u _ => (gP_hasDerivAt θ u).continuousAt.continuousWithinAt)
    (fun u _ => (gP_hasDerivAt θ u).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [interior_Icc] at hu
      rw [(gP_hasDerivAt θ u).deriv]
      apply Real.exp_le_exp.mpr
      have h0 : 0 ≤ u := hy.trans hu.1.le
      have : u ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0 hu.2.le 2
      nlinarith)
    y (left_mem_Icc.mpr hyx) x (right_mem_Icc.mpr hyx) hyx
  unfold Jint
  linarith

/-- `∂_θJ ≤ 2J` on `[0, 2]`. -/
lemma JintD_le (θ : ℝ) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 2) :
    JintD θ x y ≤ 2 * Jint θ x y := by
  have hmono : MonotoneOn (fun u => 2 * gP θ u - gPD θ u) (Icc 0 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2) ?_ ?_ ?_
    · exact fun u _ => (((gP_hasDerivAt θ u).const_mul 2).sub
        (gPD_hasDerivAt θ u)).continuousAt.continuousWithinAt
    · exact fun u _ => (((gP_hasDerivAt θ u).const_mul 2).sub
        (gPD_hasDerivAt θ u)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hd : HasDerivAt (fun u => 2 * gP θ u - gPD θ u)
          (2 * Real.exp (θ * u ^ 2 / 2) - u ^ 2 / 2 * Real.exp (θ * u ^ 2 / 2)) u :=
        ((gP_hasDerivAt θ u).const_mul 2).sub (gPD_hasDerivAt θ u)
      rw [hd.deriv]
      have h4 : u ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hu.1.le hu.2.le 2
      have he := Real.exp_pos (θ * u ^ 2 / 2)
      nlinarith
  have := hmono ⟨hy, hyx.trans hx⟩ ⟨hy.trans hyx, hx⟩ hyx
  unfold JintD Jint
  linarith

/-- `x e^{θx²/2} − y e^{θy²/2} = J + 2θ∂_θJ`. -/
lemma Jint_identity (θ x y : ℝ) :
    x * Real.exp (θ * x ^ 2 / 2) - y * Real.exp (θ * y ^ 2 / 2)
      = Jint θ x y + 2 * θ * JintD θ x y := by
  have hd : ∀ u : ℝ, HasDerivAt
      (fun u => u * Real.exp (θ * u ^ 2 / 2) - gP θ u - 2 * θ * gPD θ u) 0 u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => θ * u ^ 2 / 2) (θ * u) u := by
      have := ((hasDerivAt_pow 2 u).const_mul θ).div_const 2
      convert this using 1
      ring
    have h2 : HasDerivAt (fun u : ℝ => u * Real.exp (θ * u ^ 2 / 2))
        (1 * Real.exp (θ * u ^ 2 / 2) + u * (Real.exp (θ * u ^ 2 / 2) * (θ * u))) u :=
      (hasDerivAt_id' u).mul h1.exp
    have h3 : HasDerivAt (fun u : ℝ => u * Real.exp (θ * u ^ 2 / 2) - gP θ u - 2 * θ * gPD θ u)
        (1 * Real.exp (θ * u ^ 2 / 2) + u * (Real.exp (θ * u ^ 2 / 2) * (θ * u))
          - Real.exp (θ * u ^ 2 / 2) - 2 * θ * (u ^ 2 / 2 * Real.exp (θ * u ^ 2 / 2))) u :=
      (h2.sub (gP_hasDerivAt θ u)).sub ((gPD_hasDerivAt θ u).const_mul (2 * θ))
    have e : (0 : ℝ) = 1 * Real.exp (θ * u ^ 2 / 2) + u * (Real.exp (θ * u ^ 2 / 2) * (θ * u))
          - Real.exp (θ * u ^ 2 / 2) - 2 * θ * (u ^ 2 / 2 * Real.exp (θ * u ^ 2 / 2)) := by ring
    rw [e]
    exact h3
  have hc := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) x y
  unfold Jint JintD
  linarith

/-- Comparison of two exponents on `[0, 2]`. -/
lemma Jint_le_exp_four {κ θ x y : ℝ} (hκθ : κ - θ ≤ 2) (hy : 0 ≤ y) (hyx : y ≤ x)
    (hx : x ≤ 2) : Jint κ x y ≤ Real.exp 4 * Jint θ x y := by
  have hmono : MonotoneOn (fun u => Real.exp 4 * gP θ u - gP κ u) (Icc 0 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2) ?_ ?_ ?_
    · exact fun u _ => (((gP_hasDerivAt θ u).const_mul (Real.exp 4)).sub
        (gP_hasDerivAt κ u)).continuousAt.continuousWithinAt
    · exact fun u _ => (((gP_hasDerivAt θ u).const_mul (Real.exp 4)).sub
        (gP_hasDerivAt κ u)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hd : HasDerivAt (fun u => Real.exp 4 * gP θ u - gP κ u)
          (Real.exp 4 * Real.exp (θ * u ^ 2 / 2) - Real.exp (κ * u ^ 2 / 2)) u :=
        ((gP_hasDerivAt θ u).const_mul (Real.exp 4)).sub (gP_hasDerivAt κ u)
      rw [hd.deriv]
      have h4 : u ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hu.1.le hu.2.le 2
      rw [sub_nonneg, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg u]
  have := hmono ⟨hy, hyx.trans hx⟩ ⟨hy.trans hyx, hx⟩ hyx
  unfold Jint
  linarith

/-! ### The concave profile -/

/-- `𝓛(L, ρ) = Lρ − 2[(2 + ρ) log(1 + ρ/2) − ρ]`. -/
noncomputable def Lf (L ρ : ℝ) : ℝ := L * ρ - 2 * ((2 + ρ) * Real.log (1 + ρ / 2) - ρ)

/-- `∂_ρ𝓛 = L − 2 log(1 + ρ/2)`. -/
noncomputable def Lf1 (L ρ : ℝ) : ℝ := L - 2 * Real.log (1 + ρ / 2)

/-- `∂_ρ²𝓛 = −2/(2 + ρ)`. -/
noncomputable def Lf2 (ρ : ℝ) : ℝ := -2 / (2 + ρ)

lemma Lf_zero (L : ℝ) : Lf L 0 = 0 := by simp [Lf]

lemma log_hasDerivAt_half {ρ : ℝ} (hρ : -2 < ρ) :
    HasDerivAt (fun r : ℝ => Real.log (1 + r / 2)) (1 / (2 + ρ)) ρ := by
  have h1 : HasDerivAt (fun r : ℝ => 1 + r / 2) (1 / 2) ρ := by
    simpa using ((hasDerivAt_id ρ).div_const 2).const_add 1
  have h2 := h1.log (by linarith : (1 : ℝ) + ρ / 2 ≠ 0)
  convert h2 using 1
  field_simp

lemma Lf_hasDerivAt (L : ℝ) {ρ : ℝ} (hρ : -2 < ρ) : HasDerivAt (fun r => Lf L r) (Lf1 L ρ) ρ := by
  have h1 := log_hasDerivAt_half hρ
  have h2 : HasDerivAt (fun r : ℝ => 2 + r) 1 ρ := by simpa using (hasDerivAt_id ρ).const_add 2
  have h3 : HasDerivAt (fun r : ℝ => (2 + r) * Real.log (1 + r / 2))
      (1 * Real.log (1 + ρ / 2) + (2 + ρ) * (1 / (2 + ρ))) ρ := h2.mul h1
  have h4 : HasDerivAt (fun r : ℝ => L * r - 2 * ((2 + r) * Real.log (1 + r / 2) - r))
      (L * 1 - 2 * (1 * Real.log (1 + ρ / 2) + (2 + ρ) * (1 / (2 + ρ)) - 1)) ρ :=
    ((hasDerivAt_id' ρ).const_mul L).sub ((h3.sub (hasDerivAt_id' ρ)).const_mul 2)
  have e : Lf1 L ρ = L * 1 - 2 * (1 * Real.log (1 + ρ / 2) + (2 + ρ) * (1 / (2 + ρ)) - 1) := by
    unfold Lf1
    have : (2 + ρ) * (1 / (2 + ρ)) = 1 := mul_one_div_cancel (by linarith)
    rw [this]; ring
  rw [e]
  exact h4

lemma Lf1_hasDerivAt (L : ℝ) {ρ : ℝ} (hρ : -2 < ρ) :
    HasDerivAt (fun r => Lf1 L r) (Lf2 ρ) ρ := by
  have h1 : HasDerivAt (fun r : ℝ => L - 2 * Real.log (1 + r / 2)) (-(2 * (1 / (2 + ρ)))) ρ :=
    ((log_hasDerivAt_half hρ).const_mul 2).const_sub L
  have e : Lf2 ρ = -(2 * (1 / (2 + ρ))) := by unfold Lf2; ring
  rw [e]
  exact h1

lemma log_half_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ Real.log (1 + ρ / 2) :=
  Real.log_nonneg (by linarith)

lemma Lf1_le {L ρ : ℝ} (hρ : 0 ≤ ρ) : Lf1 L ρ ≤ L := by
  unfold Lf1; linarith [log_half_nonneg hρ]

lemma Lf1_ge {L ρ : ℝ} (hlog : 2 * Real.log (1 + ρ / 2) ≤ L / 2) : L / 2 ≤ Lf1 L ρ := by
  unfold Lf1; linarith

lemma Lf_le {L ρ : ℝ} (hρ : 0 ≤ ρ) : Lf L ρ ≤ L * ρ := by
  have hpos : (0 : ℝ) < 1 + ρ / 2 := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : ρ ≤ (2 + ρ) * Real.log (1 + ρ / 2) := by
    have h3 : (2 + ρ) * (1 - (1 + ρ / 2)⁻¹) = ρ := by field_simp; ring
    calc ρ = (2 + ρ) * (1 - (1 + ρ / 2)⁻¹) := h3.symm
      _ ≤ (2 + ρ) * Real.log (1 + ρ / 2) := mul_le_mul_of_nonneg_left h (by linarith)
  unfold Lf
  linarith

lemma Lf_nonneg {L ρ : ℝ} (hL : 4 ≤ L) (hρ : 0 ≤ ρ)
    (hlog : 2 * Real.log (1 + ρ / 2) ≤ L / 2) : 0 ≤ Lf L ρ := by
  have hpos : (0 : ℝ) < 1 + ρ / 2 := by linarith
  unfold Lf
  rcases le_total ρ 4 with h4 | h4
  · have h := Real.log_le_sub_one_of_pos hpos
    have h2 : (2 + ρ) * Real.log (1 + ρ / 2) ≤ (2 + ρ) * (ρ / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  · have h2 : (2 + ρ) * (2 * Real.log (1 + ρ / 2)) ≤ (2 + ρ) * (L / 2) :=
      mul_le_mul_of_nonneg_left hlog (by linarith)
    nlinarith

/-- The logarithm of the profile variable is controlled by the exponent. -/
lemma log_profile_le {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 2 * Real.exp (2 * κ)) :
    2 * Real.log (1 + ρ / 2) ≤ (8 * κ + 4) / 2 := by
  have hpos : (0 : ℝ) < 1 + ρ / 2 := by linarith
  have h1 : 1 + ρ / 2 ≤ Real.exp (2 * κ + 1) := by
    rw [Real.exp_add]
    have he : (1 : ℝ) ≤ Real.exp (2 * κ) := Real.one_le_exp (by linarith)
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    nlinarith
  have h2 := Real.log_le_log hpos h1
  rw [Real.log_exp] at h2
  linarith


/-! ### The barrier and its derivatives -/

/-- The barrier as a function of its parameters:
`c J(θ, x, y) + α 𝓛(L, J(κ, x, y))`. -/
noncomputable def Bar (c θ α L κ x y : ℝ) : ℝ := c * Jint θ x y + α * Lf L (Jint κ x y)

/-- `∂ₓ` of the barrier. -/
noncomputable def BarX (c θ α L κ x y : ℝ) : ℝ :=
  c * Real.exp (θ * x ^ 2 / 2) + α * (Lf1 L (Jint κ x y) * Real.exp (κ * x ^ 2 / 2))

/-- `∂_y` of the barrier. -/
noncomputable def BarY (c θ α L κ x y : ℝ) : ℝ :=
  -(c * Real.exp (θ * y ^ 2 / 2)) - α * (Lf1 L (Jint κ x y) * Real.exp (κ * y ^ 2 / 2))

/-- `(∂ₓ − ∂_y)²` of the barrier. -/
noncomputable def BarHH (c θ α L κ x y : ℝ) : ℝ :=
  c * (θ * (x * Real.exp (θ * x ^ 2 / 2) - y * Real.exp (θ * y ^ 2 / 2)))
  + α * (Lf2 (Jint κ x y) * (Real.exp (κ * x ^ 2 / 2) + Real.exp (κ * y ^ 2 / 2)) ^ 2
      + Lf1 L (Jint κ x y)
        * (κ * (x * Real.exp (κ * x ^ 2 / 2) - y * Real.exp (κ * y ^ 2 / 2))))

/-- The time derivative of the barrier along parameters with derivatives `c', θ', α', L', κ'`. -/
noncomputable def BarS (c θ α L κ c' θ' α' L' κ' x y : ℝ) : ℝ :=
  c' * Jint θ x y + c * (JintD θ x y * θ') + α' * Lf L (Jint κ x y)
    + α * (L' * Jint κ x y + Lf1 L (Jint κ x y) * (JintD κ x y * κ'))

lemma Bar_diag (c θ α L κ x : ℝ) : Bar c θ α L κ x x = 0 := by
  simp [Bar, Jint_self, Lf_zero]

lemma Bar_hasDerivAt_x (c θ α L κ : ℝ) {x y : ℝ} (hyx : y ≤ x) :
    HasDerivAt (fun t => Bar c θ α L κ t y) (BarX c θ α L κ x y) x := by
  have hρ : -2 < Jint κ x y := by linarith [Jint_nonneg κ hyx]
  have h1 : HasDerivAt (fun t => c * Jint θ t y) (c * Real.exp (θ * x ^ 2 / 2)) x :=
    (Jint_hasDerivAt_x θ x y).const_mul c
  have h2 : HasDerivAt (fun t => Lf L (Jint κ t y))
      (Lf1 L (Jint κ x y) * Real.exp (κ * x ^ 2 / 2)) x :=
    HasDerivAt.comp (h₂ := fun r => Lf L r) (h := fun t => Jint κ t y) x
      (Lf_hasDerivAt L hρ) (Jint_hasDerivAt_x κ x y)
  have h3 : HasDerivAt (fun t => c * Jint θ t y + α * Lf L (Jint κ t y))
      (c * Real.exp (θ * x ^ 2 / 2)
        + α * (Lf1 L (Jint κ x y) * Real.exp (κ * x ^ 2 / 2))) x := h1.add (h2.const_mul α)
  exact h3

lemma Bar_hasDerivAt_y (c θ α L κ : ℝ) {x y : ℝ} (hyx : y ≤ x) :
    HasDerivAt (fun t => Bar c θ α L κ x t) (BarY c θ α L κ x y) y := by
  have hρ : -2 < Jint κ x y := by linarith [Jint_nonneg κ hyx]
  have h1 : HasDerivAt (fun t => c * Jint θ x t) (c * -Real.exp (θ * y ^ 2 / 2)) y :=
    (Jint_hasDerivAt_y θ x y).const_mul c
  have h2 : HasDerivAt (fun t => Lf L (Jint κ x t))
      (Lf1 L (Jint κ x y) * -Real.exp (κ * y ^ 2 / 2)) y :=
    HasDerivAt.comp (h₂ := fun r => Lf L r) (h := fun t => Jint κ x t) y
      (Lf_hasDerivAt L hρ) (Jint_hasDerivAt_y κ x y)
  have h3 : HasDerivAt (fun t => c * Jint θ x t + α * Lf L (Jint κ x t))
      (c * -Real.exp (θ * y ^ 2 / 2)
        + α * (Lf1 L (Jint κ x y) * -Real.exp (κ * y ^ 2 / 2))) y := h1.add (h2.const_mul α)
  have e : BarY c θ α L κ x y = c * -Real.exp (θ * y ^ 2 / 2)
      + α * (Lf1 L (Jint κ x y) * -Real.exp (κ * y ^ 2 / 2)) := by
    unfold BarY; ring
  rw [e]
  exact h3

/-- Derivative at `h = 0` of the Gaussian exponential along `x + h`. -/
lemma exp_shift_add (θ x : ℝ) : HasDerivAt (fun h : ℝ => Real.exp (θ * (x + h) ^ 2 / 2))
    (Real.exp (θ * x ^ 2 / 2) * (θ * x)) 0 := by
  have h1 : HasDerivAt (fun h : ℝ => θ * (x + h) ^ 2 / 2) (θ * x) 0 := by
    have h0 : HasDerivAt (fun h : ℝ => x + h) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add x
    have := ((h0.pow 2).const_mul θ).div_const 2
    convert this using 1
    ring
  have h2 := h1.exp
  simp only [add_zero] at h2
  exact h2

/-- Derivative at `h = 0` of the Gaussian exponential along `y − h`. -/
lemma exp_shift_sub (θ y : ℝ) : HasDerivAt (fun h : ℝ => Real.exp (θ * (y - h) ^ 2 / 2))
    (Real.exp (θ * y ^ 2 / 2) * (-(θ * y))) 0 := by
  have h1 : HasDerivAt (fun h : ℝ => θ * (y - h) ^ 2 / 2) (-(θ * y)) 0 := by
    have h0 : HasDerivAt (fun h : ℝ => y - h) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub y
    have := ((h0.pow 2).const_mul θ).div_const 2
    convert this using 1
    ring
  have h2 := h1.exp
  simp only [sub_zero] at h2
  exact h2

lemma Jint_hasDerivAt_h (θ x y : ℝ) : HasDerivAt (fun h => Jint θ (x + h) (y - h))
    (Real.exp (θ * x ^ 2 / 2) + Real.exp (θ * y ^ 2 / 2)) 0 := by
  have h1 : HasDerivAt (fun h : ℝ => gP θ (x + h)) (Real.exp (θ * x ^ 2 / 2)) 0 := by
    have h0 : HasDerivAt (gP θ) (Real.exp (θ * x ^ 2 / 2)) (x + 0) := by
      rw [add_zero]; exact gP_hasDerivAt θ x
    have h' := HasDerivAt.comp (h₂ := gP θ) (h := fun h : ℝ => x + h) 0 h0
      ((hasDerivAt_id (0 : ℝ)).const_add x)
    rw [mul_one] at h'
    exact h'
  have h2 : HasDerivAt (fun h : ℝ => gP θ (y - h)) (-Real.exp (θ * y ^ 2 / 2)) 0 := by
    have h0 : HasDerivAt (gP θ) (Real.exp (θ * y ^ 2 / 2)) (y - 0) := by
      rw [sub_zero]; exact gP_hasDerivAt θ y
    have h' := HasDerivAt.comp (h₂ := gP θ) (h := fun h : ℝ => y - h) 0 h0
      ((hasDerivAt_id (0 : ℝ)).const_sub y)
    rw [mul_neg_one] at h'
    exact h'
  have h3 : HasDerivAt (fun h : ℝ => gP θ (x + h) - gP θ (y - h))
      (Real.exp (θ * x ^ 2 / 2) - -Real.exp (θ * y ^ 2 / 2)) 0 := h1.sub h2
  rw [sub_neg_eq_add] at h3
  exact h3

lemma Lf_comp_h (L κ : ℝ) {x y : ℝ} (hyx : y ≤ x) :
    HasDerivAt (fun h => Lf L (Jint κ (x + h) (y - h)))
      (Lf1 L (Jint κ x y) * (Real.exp (κ * x ^ 2 / 2) + Real.exp (κ * y ^ 2 / 2))) 0 := by
  have hρ : -2 < Jint κ x y := by linarith [Jint_nonneg κ hyx]
  have h0 : HasDerivAt (fun r => Lf L r) (Lf1 L (Jint κ x y)) (Jint κ (x + 0) (y - 0)) := by
    rw [add_zero, sub_zero]; exact Lf_hasDerivAt L hρ
  exact HasDerivAt.comp (h₂ := fun r => Lf L r) (h := fun h => Jint κ (x + h) (y - h)) 0 h0
    (Jint_hasDerivAt_h κ x y)

lemma Lf1_comp_h (L κ : ℝ) {x y : ℝ} (hyx : y ≤ x) :
    HasDerivAt (fun h => Lf1 L (Jint κ (x + h) (y - h)))
      (Lf2 (Jint κ x y) * (Real.exp (κ * x ^ 2 / 2) + Real.exp (κ * y ^ 2 / 2))) 0 := by
  have hρ : -2 < Jint κ x y := by linarith [Jint_nonneg κ hyx]
  have h0 : HasDerivAt (fun r => Lf1 L r) (Lf2 (Jint κ x y)) (Jint κ (x + 0) (y - 0)) := by
    rw [add_zero, sub_zero]; exact Lf1_hasDerivAt L hρ
  exact HasDerivAt.comp (h₂ := fun r => Lf1 L r) (h := fun h => Jint κ (x + h) (y - h)) 0 h0
    (Jint_hasDerivAt_h κ x y)

lemma Bar_hasDerivAt_h (c θ α L κ : ℝ) {x y : ℝ} (hyx : y ≤ x) :
    HasDerivAt (fun h => Bar c θ α L κ (x + h) (y - h))
      (BarX c θ α L κ x y - BarY c θ α L κ x y) 0 := by
  have h1 : HasDerivAt (fun h => c * Jint θ (x + h) (y - h))
      (c * (Real.exp (θ * x ^ 2 / 2) + Real.exp (θ * y ^ 2 / 2))) 0 :=
    (Jint_hasDerivAt_h θ x y).const_mul c
  have h3 : HasDerivAt
      (fun h => c * Jint θ (x + h) (y - h) + α * Lf L (Jint κ (x + h) (y - h)))
      (c * (Real.exp (θ * x ^ 2 / 2) + Real.exp (θ * y ^ 2 / 2))
        + α * (Lf1 L (Jint κ x y) * (Real.exp (κ * x ^ 2 / 2) + Real.exp (κ * y ^ 2 / 2)))) 0 :=
    h1.add ((Lf_comp_h L κ hyx).const_mul α)
  have e : BarX c θ α L κ x y - BarY c θ α L κ x y
      = c * (Real.exp (θ * x ^ 2 / 2) + Real.exp (θ * y ^ 2 / 2))
        + α * (Lf1 L (Jint κ x y) * (Real.exp (κ * x ^ 2 / 2) + Real.exp (κ * y ^ 2 / 2))) := by
    unfold BarX BarY; ring
  rw [e]
  exact h3

lemma Bar_hasDerivAt_hh (c θ α L κ : ℝ) {x y : ℝ} (hyx : y ≤ x) :
    HasDerivAt (fun h => BarX c θ α L κ (x + h) (y - h) - BarY c θ α L κ (x + h) (y - h))
      (BarHH c θ α L κ x y) 0 := by
  have hS : ∀ ϑ : ℝ, HasDerivAt
      (fun h : ℝ => Real.exp (ϑ * (x + h) ^ 2 / 2) + Real.exp (ϑ * (y - h) ^ 2 / 2))
      (Real.exp (ϑ * x ^ 2 / 2) * (ϑ * x) + Real.exp (ϑ * y ^ 2 / 2) * (-(ϑ * y))) 0 :=
    fun ϑ => (exp_shift_add ϑ x).add (exp_shift_sub ϑ y)
  have hR := Lf1_comp_h L κ hyx
  have hprod : HasDerivAt
      (fun h => Lf1 L (Jint κ (x + h) (y - h))
        * (Real.exp (κ * (x + h) ^ 2 / 2) + Real.exp (κ * (y - h) ^ 2 / 2)))
      (Lf2 (Jint κ x y) * (Real.exp (κ * x ^ 2 / 2) + Real.exp (κ * y ^ 2 / 2))
          * (Real.exp (κ * x ^ 2 / 2) + Real.exp (κ * y ^ 2 / 2))
        + Lf1 L (Jint κ x y) * (Real.exp (κ * x ^ 2 / 2) * (κ * x)
          + Real.exp (κ * y ^ 2 / 2) * (-(κ * y)))) 0 := by
    have h := hR.mul (hS κ)
    simp only [add_zero, sub_zero] at h
    exact h
  have h3 : HasDerivAt
      (fun h => c * (Real.exp (θ * (x + h) ^ 2 / 2) + Real.exp (θ * (y - h) ^ 2 / 2))
        + α * (Lf1 L (Jint κ (x + h) (y - h))
          * (Real.exp (κ * (x + h) ^ 2 / 2) + Real.exp (κ * (y - h) ^ 2 / 2))))
      (c * (Real.exp (θ * x ^ 2 / 2) * (θ * x) + Real.exp (θ * y ^ 2 / 2) * (-(θ * y)))
        + α * (Lf2 (Jint κ x y) * (Real.exp (κ * x ^ 2 / 2) + Real.exp (κ * y ^ 2 / 2))
            * (Real.exp (κ * x ^ 2 / 2) + Real.exp (κ * y ^ 2 / 2))
          + Lf1 L (Jint κ x y) * (Real.exp (κ * x ^ 2 / 2) * (κ * x)
            + Real.exp (κ * y ^ 2 / 2) * (-(κ * y))))) 0 :=
    ((hS θ).const_mul c).add (hprod.const_mul α)
  have efun : (fun h => BarX c θ α L κ (x + h) (y - h) - BarY c θ α L κ (x + h) (y - h))
      = fun h => c * (Real.exp (θ * (x + h) ^ 2 / 2) + Real.exp (θ * (y - h) ^ 2 / 2))
        + α * (Lf1 L (Jint κ (x + h) (y - h))
          * (Real.exp (κ * (x + h) ^ 2 / 2) + Real.exp (κ * (y - h) ^ 2 / 2))) := by
    funext h; unfold BarX BarY; ring
  rw [efun]
  have e : BarHH c θ α L κ x y
      = c * (Real.exp (θ * x ^ 2 / 2) * (θ * x) + Real.exp (θ * y ^ 2 / 2) * (-(θ * y)))
        + α * (Lf2 (Jint κ x y) * (Real.exp (κ * x ^ 2 / 2) + Real.exp (κ * y ^ 2 / 2))
            * (Real.exp (κ * x ^ 2 / 2) + Real.exp (κ * y ^ 2 / 2))
          + Lf1 L (Jint κ x y) * (Real.exp (κ * x ^ 2 / 2) * (κ * x)
            + Real.exp (κ * y ^ 2 / 2) * (-(κ * y)))) := by
    unfold BarHH; ring
  rw [e]
  exact h3

lemma Bar_hasDerivAt_s {cf θf αf Lfn κf : ℝ → ℝ} {c' θ' α' L' κ' s : ℝ}
    (hc : HasDerivAt cf c' s) (hθ : HasDerivAt θf θ' s) (hα : HasDerivAt αf α' s)
    (hL : HasDerivAt Lfn L' s) (hκ : HasDerivAt κf κ' s) {x y : ℝ} (hyx : y ≤ x) :
    HasDerivAt (fun t => Bar (cf t) (θf t) (αf t) (Lfn t) (κf t) x y)
      (BarS (cf s) (θf s) (αf s) (Lfn s) (κf s) c' θ' α' L' κ' x y) s := by
  have hρ : -2 < Jint (κf s) x y := by linarith [Jint_nonneg (κf s) hyx]
  have h1 : HasDerivAt (fun t => Jint (θf t) x y) (JintD (θf s) x y * θ') s :=
    HasDerivAt.comp (h₂ := fun ϑ => Jint ϑ x y) (h := θf) s
      (Jint_hasDerivAt_param (θf s) x y) hθ
  have h2 : HasDerivAt (fun t => Jint (κf t) x y) (JintD (κf s) x y * κ') s :=
    HasDerivAt.comp (h₂ := fun ϑ => Jint ϑ x y) (h := κf) s
      (Jint_hasDerivAt_param (κf s) x y) hκ
  have h3 : HasDerivAt (fun t => Lf (Lfn t) (Jint (κf t) x y))
      (L' * Jint (κf s) x y + Lf1 (Lfn s) (Jint (κf s) x y) * (JintD (κf s) x y * κ')) s := by
    have e : (fun t => Lf (Lfn t) (Jint (κf t) x y))
        = fun t => (Lfn t - Lfn s) * Jint (κf t) x y + Lf (Lfn s) (Jint (κf t) x y) := by
      funext t; unfold Lf; ring
    rw [e]
    have a1 : HasDerivAt (fun t => (Lfn t - Lfn s) * Jint (κf t) x y)
        (L' * Jint (κf s) x y + (Lfn s - Lfn s) * (JintD (κf s) x y * κ')) s :=
      (hL.sub_const (Lfn s)).mul h2
    have a2 : HasDerivAt (fun t => Lf (Lfn s) (Jint (κf t) x y))
        (Lf1 (Lfn s) (Jint (κf s) x y) * (JintD (κf s) x y * κ')) s :=
      HasDerivAt.comp (h₂ := fun r => Lf (Lfn s) r) (h := fun t => Jint (κf t) x y) s
        (Lf_hasDerivAt (Lfn s) hρ) h2
    have a3 : HasDerivAt
        (fun t => (Lfn t - Lfn s) * Jint (κf t) x y + Lf (Lfn s) (Jint (κf t) x y))
        (L' * Jint (κf s) x y + (Lfn s - Lfn s) * (JintD (κf s) x y * κ')
          + Lf1 (Lfn s) (Jint (κf s) x y) * (JintD (κf s) x y * κ')) s := a1.add a2
    rw [sub_self, zero_mul, add_zero] at a3
    exact a3
  have h4 : HasDerivAt (fun t => cf t * Jint (θf t) x y)
      (c' * Jint (θf s) x y + cf s * (JintD (θf s) x y * θ')) s := hc.mul h1
  have h5 : HasDerivAt (fun t => αf t * Lf (Lfn t) (Jint (κf t) x y))
      (α' * Lf (Lfn s) (Jint (κf s) x y) + αf s * (L' * Jint (κf s) x y
        + Lf1 (Lfn s) (Jint (κf s) x y) * (JintD (κf s) x y * κ'))) s := hα.mul h3
  have h6 : HasDerivAt
      (fun t => cf t * Jint (θf t) x y + αf t * Lf (Lfn t) (Jint (κf t) x y))
      (c' * Jint (θf s) x y + cf s * (JintD (θf s) x y * θ')
        + (α' * Lf (Lfn s) (Jint (κf s) x y) + αf s * (L' * Jint (κf s) x y
          + Lf1 (Lfn s) (Jint (κf s) x y) * (JintD (κf s) x y * κ')))) s := h4.add h5
  have e : BarS (cf s) (θf s) (αf s) (Lfn s) (κf s) c' θ' α' L' κ' x y
      = c' * Jint (θf s) x y + cf s * (JintD (θf s) x y * θ')
        + (α' * Lf (Lfn s) (Jint (κf s) x y) + αf s * (L' * Jint (κf s) x y
          + Lf1 (Lfn s) (Jint (κf s) x y) * (JintD (κf s) x y * κ'))) := by
    unfold BarS; ring
  rw [e]
  exact h6

lemma Jint_continuousOn {f : ℝ → ℝ} {S : Set ℝ} (hf : ContinuousOn f S) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => Jint (f p.1) p.2.1 p.2.2)
      {p | p.1 ∈ S ∧ p.2.2 ≤ p.2.1} := by
  have hfst : ContinuousOn (fun p : ℝ × ℝ × ℝ => f p.1) {p | p.1 ∈ S ∧ p.2.2 ≤ p.2.1} :=
    hf.comp continuous_fst.continuousOn fun p hp => hp.1
  have hx : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.1) {p | p.1 ∈ S ∧ p.2.2 ≤ p.2.1} :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hy : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.2) {p | p.1 ∈ S ∧ p.2.2 ≤ p.2.1} :=
    (continuous_snd.comp continuous_snd).continuousOn
  have h1 : ContinuousOn ((fun q : ℝ × ℝ => gP q.1 q.2) ∘ fun p : ℝ × ℝ × ℝ => (f p.1, p.2.1))
      {p | p.1 ∈ S ∧ p.2.2 ≤ p.2.1} := continuous_gP.comp_continuousOn (hfst.prodMk hx)
  have h2 : ContinuousOn ((fun q : ℝ × ℝ => gP q.1 q.2) ∘ fun p : ℝ × ℝ × ℝ => (f p.1, p.2.2))
      {p | p.1 ∈ S ∧ p.2.2 ≤ p.2.1} := continuous_gP.comp_continuousOn (hfst.prodMk hy)
  exact (h1.sub h2).congr fun p _ => rfl

lemma Bar_continuousOn {cf θf αf Lfn κf : ℝ → ℝ} {S : Set ℝ} (hc : ContinuousOn cf S)
    (hθ : ContinuousOn θf S) (hα : ContinuousOn αf S) (hL : ContinuousOn Lfn S)
    (hκ : ContinuousOn κf S) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => Bar (cf p.1) (θf p.1) (αf p.1) (Lfn p.1) (κf p.1)
      p.2.1 p.2.2) {p | p.1 ∈ S ∧ p.2.2 ≤ p.2.1} := by
  have hfst : ∀ f : ℝ → ℝ, ContinuousOn f S →
      ContinuousOn (fun p : ℝ × ℝ × ℝ => f p.1) {p | p.1 ∈ S ∧ p.2.2 ≤ p.2.1} := fun f hf =>
    hf.comp continuous_fst.continuousOn fun p hp => hp.1
  have hρ : ContinuousOn (fun p : ℝ × ℝ × ℝ => Jint (κf p.1) p.2.1 p.2.2)
      {p | p.1 ∈ S ∧ p.2.2 ≤ p.2.1} := Jint_continuousOn hκ
  have hJθ : ContinuousOn (fun p : ℝ × ℝ × ℝ => Jint (θf p.1) p.2.1 p.2.2)
      {p | p.1 ∈ S ∧ p.2.2 ≤ p.2.1} := Jint_continuousOn hθ
  have hlog : ContinuousOn
      (fun p : ℝ × ℝ × ℝ => Real.log (1 + Jint (κf p.1) p.2.1 p.2.2 / 2))
      {p | p.1 ∈ S ∧ p.2.2 ≤ p.2.1} := by
    refine ContinuousOn.log (continuousOn_const.add (hρ.div_const 2)) fun p hp => ?_
    have := Jint_nonneg (κf p.1) hp.2
    positivity
  have hLf : ContinuousOn (fun p : ℝ × ℝ × ℝ => Lfn p.1 * Jint (κf p.1) p.2.1 p.2.2
      - 2 * ((2 + Jint (κf p.1) p.2.1 p.2.2)
        * Real.log (1 + Jint (κf p.1) p.2.1 p.2.2 / 2) - Jint (κf p.1) p.2.1 p.2.2))
      {p | p.1 ∈ S ∧ p.2.2 ≤ p.2.1} :=
    ((hfst Lfn hL).mul hρ).sub (continuousOn_const.mul
      (((continuousOn_const.add hρ).mul hlog).sub hρ))
  have h1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => cf p.1 * Jint (θf p.1) p.2.1 p.2.2
      + αf p.1 * (Lfn p.1 * Jint (κf p.1) p.2.1 p.2.2
      - 2 * ((2 + Jint (κf p.1) p.2.1 p.2.2)
        * Real.log (1 + Jint (κf p.1) p.2.1 p.2.2 / 2) - Jint (κf p.1) p.2.1 p.2.2)))
      {p | p.1 ∈ S ∧ p.2.2 ≤ p.2.1} :=
    ((hfst cf hc).mul hJθ).add ((hfst αf hα).mul hLf)
  exact h1.congr fun p _ => rfl

/-! ### The differential inequalities -/

/-- The Gaussian part of the barrier is a supersolution. -/
lemma gauss_part_nonneg {d a g A ε c θ θ' x y : ℝ} (hc : 0 ≤ c) (hyx : y ≤ x)
    (hb1 : 0 ≤ -(d * a * g) + A - d * θ - ε) (hb2 : 0 ≤ θ' + 2 * θ * (A - d * θ)) :
    0 ≤ -(d * a * g) * c * Jint θ x y + c * (JintD θ x y * θ')
      - d * (c * (θ * (x * Real.exp (θ * x ^ 2 / 2) - y * Real.exp (θ * y ^ 2 / 2))))
      + A * (x * (c * Real.exp (θ * x ^ 2 / 2)) + y * (-(c * Real.exp (θ * y ^ 2 / 2))))
      - ε * (c * Jint θ x y) := by
  have hid := Jint_identity θ x y
  have hJ := Jint_nonneg θ hyx
  have hJD := JintD_nonneg θ hyx
  have key : -(d * a * g) * c * Jint θ x y + c * (JintD θ x y * θ')
      - d * (c * (θ * (x * Real.exp (θ * x ^ 2 / 2) - y * Real.exp (θ * y ^ 2 / 2))))
      + A * (x * (c * Real.exp (θ * x ^ 2 / 2)) + y * (-(c * Real.exp (θ * y ^ 2 / 2))))
      - ε * (c * Jint θ x y)
      = c * Jint θ x y * (-(d * a * g) + A - d * θ - ε)
        + c * JintD θ x y * (θ' + 2 * θ * (A - d * θ)) := by
    linear_combination (c * (A - d * θ)) * hid
  rw [key]
  exact add_nonneg (mul_nonneg (mul_nonneg hc hJ) hb1) (mul_nonneg (mul_nonneg hc hJD) hb2)

set_option maxHeartbeats 800000 in
/-- The algebra of the concave part. -/
lemma profile_core {d k κ κ' δ δα A ε α α' F x y ρ JD Ex Ey L l0 l1 l2 : ℝ} (hd : 0 < d)
    (hk : 0 < k) (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) (hδα : 0 ≤ δα) (hA : -δ ≤ A - d * κ)
    (hε : |ε| ≤ δ) (hκ' : |κ'| ≤ δ / k) (hα : 0 < α) (hα' : |α'| ≤ δα * α)
    (hF : 2 / d * F ≤ α) (hid : x * Ex - y * Ey = ρ + 2 * κ * JD) (hρ0 : 0 ≤ ρ)
    (hJD0 : 0 ≤ JD) (hJD2 : JD ≤ 2 * ρ) (hEx1 : 1 ≤ Ex) (hEy1 : 1 ≤ Ey) (hρE : ρ ≤ 2 * Ex)
    (hL0 : 0 ≤ L) (hl1 : l1 ≤ L) (hl1pos : 0 ≤ l1) (hlf0 : 0 ≤ l0) (hlf : l0 ≤ L * ρ)
    (hl2 : l2 = -2 / (2 + ρ))
    (hsm : (δ * (1 + 4 * κ) + 2 * δ / k + δα + δ) * L + 8 * δ / k ≤ d / 4) :
    F * (Ex + Ey)
      ≤ α' * l0 + α * (8 * κ' * ρ + l1 * (JD * κ'))
        - d * (α * (l2 * (Ex + Ey) ^ 2 + l1 * (κ * (x * Ex - y * Ey))))
        + A * (x * (α * (l1 * Ex)) + y * (-(α * (l1 * Ey))))
        - ε * (α * l0) := by
  have hαρ : 0 ≤ α * ρ := mul_nonneg hα.le hρ0
  -- the good term
  have hgood : d * α * (Ex + Ey) ≤ -(d * (α * (l2 * (Ex + Ey) ^ 2))) := by
    rw [hl2]
    have h2ρ : 0 < 2 + ρ := by linarith
    have h3 : 2 + ρ ≤ 2 * (Ex + Ey) := by linarith
    have h4 : (Ex + Ey) ≤ 2 * (Ex + Ey) ^ 2 / (2 + ρ) := by
      rw [le_div_iff₀ h2ρ]
      nlinarith
    have h5 : -(d * (α * (-2 / (2 + ρ) * (Ex + Ey) ^ 2)))
        = d * α * (2 * (Ex + Ey) ^ 2 / (2 + ρ)) := by ring
    rw [h5]
    exact mul_le_mul_of_nonneg_left h4 (mul_nonneg hd.le hα.le)
  -- the drift term
  have hT1 : -(δ * ((1 + 4 * κ) * (L * (α * ρ))))
      ≤ α * l1 * (A - d * κ) * (x * Ex - y * Ey) := by
    rw [hid]
    have hP0 : 0 ≤ α * l1 * (ρ + 2 * κ * JD) :=
      mul_nonneg (mul_nonneg hα.le hl1pos) (by positivity)
    have hP1 : α * l1 * (ρ + 2 * κ * JD) ≤ α * L * ((1 + 4 * κ) * ρ) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hl1 hα.le) _ (by positivity)
        (mul_nonneg hα.le hL0)
      nlinarith
    have h1 : -δ * (α * l1 * (ρ + 2 * κ * JD)) ≤ (A - d * κ) * (α * l1 * (ρ + 2 * κ * JD)) :=
      mul_le_mul_of_nonneg_right hA hP0
    have h2 : δ * (α * l1 * (ρ + 2 * κ * JD)) ≤ δ * (α * L * ((1 + 4 * κ) * ρ)) :=
      mul_le_mul_of_nonneg_left hP1 hδ
    linarith
  -- the weight variation
  have hT2 : -(2 * δ / k * (L * (α * ρ))) ≤ α * (l1 * (JD * κ')) := by
    have hQ0 : 0 ≤ α * (l1 * JD) := mul_nonneg hα.le (mul_nonneg hl1pos hJD0)
    have hQ1 : α * (l1 * JD) ≤ α * (L * (2 * ρ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hl1 hJD2 hJD0 hL0) hα.le
    have hκ1 := (abs_le.mp hκ').1
    have hδk : 0 ≤ δ / k := div_nonneg hδ hk.le
    have h1 : -(δ / k) * (α * (l1 * JD)) ≤ κ' * (α * (l1 * JD)) :=
      mul_le_mul_of_nonneg_right hκ1 hQ0
    have h2 : δ / k * (α * (l1 * JD)) ≤ δ / k * (α * (L * (2 * ρ))) :=
      mul_le_mul_of_nonneg_left hQ1 hδk
    have e : 2 * δ / k * (L * (α * ρ)) = δ / k * (α * (L * (2 * ρ))) := by ring
    rw [e]
    linarith
  -- the envelope variation
  have hT3 : -(δα * (L * (α * ρ))) ≤ α' * l0 := by
    have hα1 := (abs_le.mp hα').1
    have h1 : -(δα * α) * l0 ≤ α' * l0 := mul_le_mul_of_nonneg_right hα1 hlf0
    have h2 : δα * α * l0 ≤ δα * α * (L * ρ) :=
      mul_le_mul_of_nonneg_left hlf (mul_nonneg hδα hα.le)
    linarith
  have hT4 : -(8 * δ / k * (α * ρ)) ≤ α * (8 * κ' * ρ) := by
    have hκ1 := (abs_le.mp hκ').1
    have h1 : -(δ / k) * (α * ρ) ≤ κ' * (α * ρ) := mul_le_mul_of_nonneg_right hκ1 hαρ
    have e : 8 * δ / k * (α * ρ) = 8 * (δ / k * (α * ρ)) := by ring
    rw [e]
    linarith
  have hT5 : -(δ * (L * (α * ρ))) ≤ -(ε * (α * l0)) := by
    have hε2 := (abs_le.mp hε).2
    have h0 : 0 ≤ α * l0 := mul_nonneg hα.le hlf0
    have h1 : ε * (α * l0) ≤ δ * (α * l0) := mul_le_mul_of_nonneg_right hε2 h0
    have h2 : δ * (α * l0) ≤ δ * (α * (L * ρ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlf hα.le) hδ
    linarith
  -- smallness
  have hsm' := mul_le_mul_of_nonneg_right hsm hαρ
  have hρS : α * ρ ≤ 2 * (α * (Ex + Ey)) := by
    have := mul_le_mul_of_nonneg_left (show ρ ≤ 2 * (Ex + Ey) by linarith) hα.le
    linarith
  have hFα : F * (Ex + Ey) ≤ d / 2 * (α * (Ex + Ey)) := by
    have h1 : F ≤ d / 2 * α := by
      have := mul_le_mul_of_nonneg_left hF (by positivity : (0 : ℝ) ≤ d / 2)
      have e : d / 2 * (2 / d * F) = F := by field_simp
      linarith
    have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ Ex + Ey by linarith)
    linarith
  have hd4 : d / 4 * (α * ρ) ≤ d / 2 * (α * (Ex + Ey)) := by
    have := mul_le_mul_of_nonneg_left hρS (by positivity : (0 : ℝ) ≤ d / 4)
    linarith
  -- assemble
  have etot : α' * l0 + α * (8 * κ' * ρ + l1 * (JD * κ'))
        - d * (α * (l2 * (Ex + Ey) ^ 2 + l1 * (κ * (x * Ex - y * Ey))))
        + A * (x * (α * (l1 * Ex)) + y * (-(α * (l1 * Ey))))
        - ε * (α * l0)
      = α' * l0 + α * (8 * κ' * ρ) + α * (l1 * (JD * κ'))
        + -(d * (α * (l2 * (Ex + Ey) ^ 2)))
        + α * l1 * (A - d * κ) * (x * Ex - y * Ey) + -(ε * (α * l0)) := by ring
  rw [etot]
  linarith [hgood, hT1, hT2, hT3, hT4, hT5, hsm', hFα, hd4]

/-- The concave part of the barrier absorbs the forcing `F(e^{κx²/2} + e^{κy²/2})`. -/
lemma profile_part_ge {d k κ κ' δ δα A ε α α' F x y : ℝ} (hd : 0 < d) (hk : 0 < k)
    (hκ : 0 ≤ κ) (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 2) (hδ : 0 ≤ δ) (hδα : 0 ≤ δα)
    (hA : -δ ≤ A - d * κ) (hε : |ε| ≤ δ) (hκ' : |κ'| ≤ δ / k) (hα : 0 < α)
    (hα' : |α'| ≤ δα * α) (hF : 2 / d * F ≤ α)
    (hsm : (δ * (1 + 4 * κ) + 2 * δ / k + δα + δ) * (8 * κ + 4) + 8 * δ / k ≤ d / 4) :
    F * (Real.exp (κ * x ^ 2 / 2) + Real.exp (κ * y ^ 2 / 2))
      ≤ α' * Lf (8 * κ + 4) (Jint κ x y)
        + α * (8 * κ' * Jint κ x y + Lf1 (8 * κ + 4) (Jint κ x y) * (JintD κ x y * κ'))
        - d * (α * (Lf2 (Jint κ x y) * (Real.exp (κ * x ^ 2 / 2) + Real.exp (κ * y ^ 2 / 2)) ^ 2
          + Lf1 (8 * κ + 4) (Jint κ x y)
            * (κ * (x * Real.exp (κ * x ^ 2 / 2) - y * Real.exp (κ * y ^ 2 / 2)))))
        + A * (x * (α * (Lf1 (8 * κ + 4) (Jint κ x y) * Real.exp (κ * x ^ 2 / 2)))
          + y * (-(α * (Lf1 (8 * κ + 4) (Jint κ x y) * Real.exp (κ * y ^ 2 / 2)))))
        - ε * (α * Lf (8 * κ + 4) (Jint κ x y)) := by
  have hρ0 : 0 ≤ Jint κ x y := Jint_nonneg κ hyx
  have hEx1 : 1 ≤ Real.exp (κ * x ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hEy1 : 1 ≤ Real.exp (κ * y ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hρE : Jint κ x y ≤ 2 * Real.exp (κ * x ^ 2 / 2) := by
    have h1 := Jint_le hκ hy hyx
    have h2 : (x - y) * Real.exp (κ * x ^ 2 / 2) ≤ 2 * Real.exp (κ * x ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hExmax : Real.exp (κ * x ^ 2 / 2) ≤ Real.exp (2 * κ) := by
    apply Real.exp_le_exp.mpr
    have hx0 : 0 ≤ x := hy.trans hyx
    have : x ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hx0 hx 2
    nlinarith
  have hlog : 2 * Real.log (1 + Jint κ x y / 2) ≤ (8 * κ + 4) / 2 :=
    log_profile_le hκ hρ0 (by linarith)
  have hL4 : (4 : ℝ) ≤ 8 * κ + 4 := by linarith
  exact profile_core hd hk hκ hδ hδα hA hε hκ' hα hα' hF (Jint_identity κ x y) hρ0
    (JintD_nonneg κ hyx) (JintD_le κ hy hyx hx) hEx1 hEy1 hρE (by linarith) (Lf1_le hρ0)
    (by linarith [Lf1_ge hlog]) (Lf_nonneg hL4 hρ0 hlog) (Lf_le hρ0) rfl hsm


/-! ### The logistic transition -/

/-- The logistic function `g(Θ) = g_∞ g₀ e^{rΘ}/(g₀ e^{rΘ} + g_∞)`: it grows from about `g₀` to
`g_∞` at the exponential rate `r`. -/
noncomputable def logiG (g₀ gi r Θ : ℝ) : ℝ :=
  gi * (g₀ * Real.exp (r * Θ)) / (g₀ * Real.exp (r * Θ) + gi)

/-- The amplitude `Λ(Θ) = e⁴(g₀ + g_∞)/(g₀ e^{rΘ} + g_∞)`, with `Λ' = −(r/g_∞) g Λ`. -/
noncomputable def logiL (g₀ gi r Θ : ℝ) : ℝ :=
  Real.exp 4 * (g₀ + gi) / (g₀ * Real.exp (r * Θ) + gi)

section Logistic

variable {g₀ gi r : ℝ}

lemma logi_den_pos (hg₀ : 0 < g₀) (hgi : 0 < gi) (Θ : ℝ) :
    0 < g₀ * Real.exp (r * Θ) + gi := by positivity

lemma logi_den_hasDerivAt (Θ : ℝ) : HasDerivAt (fun t : ℝ => g₀ * Real.exp (r * t) + gi)
    (g₀ * (Real.exp (r * Θ) * r)) Θ := by
  have h1 : HasDerivAt (fun t : ℝ => r * t) r Θ := by
    simpa using (hasDerivAt_id Θ).const_mul r
  exact (h1.exp.const_mul g₀).add_const gi

lemma logiG_pos (hg₀ : 0 < g₀) (hgi : 0 < gi) (Θ : ℝ) : 0 < logiG g₀ gi r Θ := by
  unfold logiG; positivity

lemma logiG_lt (hg₀ : 0 < g₀) (hgi : 0 < gi) (Θ : ℝ) : logiG g₀ gi r Θ < gi := by
  unfold logiG
  rw [div_lt_iff₀ (logi_den_pos hg₀ hgi Θ)]
  nlinarith [Real.exp_pos (r * Θ)]

lemma logiG_zero_le (hg₀ : 0 < g₀) (hgi : 0 < gi) : logiG g₀ gi r 0 ≤ g₀ := by
  unfold logiG
  rw [mul_zero, Real.exp_zero, mul_one, div_le_iff₀ (by positivity)]
  nlinarith

lemma logiG_hasDerivAt (hg₀ : 0 < g₀) (hgi : 0 < gi) (Θ : ℝ) :
    HasDerivAt (logiG g₀ gi r)
      (r * logiG g₀ gi r Θ * (gi / (g₀ * Real.exp (r * Θ) + gi))) Θ := by
  have hD := logi_den_hasDerivAt (g₀ := g₀) (gi := gi) (r := r) Θ
  have hne : g₀ * Real.exp (r * Θ) + gi ≠ 0 := (logi_den_pos hg₀ hgi Θ).ne'
  have h1 : HasDerivAt (fun t : ℝ => r * t) r Θ := by
    simpa using (hasDerivAt_id Θ).const_mul r
  have hN : HasDerivAt (fun t : ℝ => gi * (g₀ * Real.exp (r * t)))
      (gi * (g₀ * (Real.exp (r * Θ) * r))) Θ := (h1.exp.const_mul g₀).const_mul gi
  have h := hN.div hD hne
  unfold logiG
  convert h using 1
  field_simp
  ring

lemma logiL_pos (hg₀ : 0 < g₀) (hgi : 0 < gi) (Θ : ℝ) : 0 < logiL g₀ gi r Θ := by
  unfold logiL; positivity

lemma logiL_zero (hg₀ : 0 < g₀) (hgi : 0 < gi) : logiL g₀ gi r 0 = Real.exp 4 := by
  unfold logiL
  rw [mul_zero, Real.exp_zero, mul_one]
  field_simp

lemma logiL_hasDerivAt (hg₀ : 0 < g₀) (hgi : 0 < gi) (Θ : ℝ) :
    HasDerivAt (logiL g₀ gi r) (-(r / gi * logiG g₀ gi r Θ * logiL g₀ gi r Θ)) Θ := by
  have hD := logi_den_hasDerivAt (g₀ := g₀) (gi := gi) (r := r) Θ
  have hne : g₀ * Real.exp (r * Θ) + gi ≠ 0 := (logi_den_pos hg₀ hgi Θ).ne'
  have h := (hasDerivAt_const Θ (Real.exp 4 * (g₀ + gi))).div hD hne
  unfold logiL logiG
  convert h using 1
  field_simp
  ring

lemma logiL_le (hg₀ : 0 < g₀) (hgi : 0 < gi) (hle : g₀ ≤ gi) (Θ : ℝ) :
    logiL g₀ gi r Θ ≤ Real.exp 4 * (2 * gi / g₀) * Real.exp (-(r * Θ)) := by
  unfold logiL
  have he := Real.exp_pos (r * Θ)
  rw [div_le_iff₀ (logi_den_pos hg₀ hgi Θ)]
  have h1 : Real.exp 4 * (2 * gi / g₀) * Real.exp (-(r * Θ)) * (g₀ * Real.exp (r * Θ) + gi)
      = Real.exp 4 * (2 * gi) * (Real.exp (-(r * Θ)) * Real.exp (r * Θ))
        + Real.exp 4 * (2 * gi / g₀) * Real.exp (-(r * Θ)) * gi := by
    field_simp
  rw [h1, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h2 : 0 ≤ Real.exp 4 * (2 * gi / g₀) * Real.exp (-(r * Θ)) * gi := by positivity
  have h3 : Real.exp 4 * (g₀ + gi) ≤ Real.exp 4 * (2 * gi) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 4).le
  linarith

end Logistic


/-! ### The barrier inequalities at one time -/

/-- The quadratic bracket of the Gaussian supersolution is nonnegative. -/
lemma theta_bracket {d k a a' A δ g q : ℝ} (hd : 0 < d) (hk : 0 < k) (hdk : d ≤ k)
    (ha4 : 4 * k ≤ a) (ha2 : 2 ≤ a) (hδ0 : 0 ≤ δ) (hδ : δ ≤ d / 2) (hA : |A - a| ≤ δ)
    (ha' : |a'| ≤ δ) (hg0 : 0 ≤ g) (hg : g ≤ 1 / (4 * k)) (hq1 : q ≤ 1) :
    0 ≤ (a' / k - (a' * g + a * (d / (4 * k) * g * q * a)))
        + 2 * (a / k - 1 - a * g) * (A - d * (a / k - 1 - a * g)) := by
  have ha0 : 0 < a := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = a / k := ⟨_, rfl⟩
  have hu4 : 4 ≤ u := by rw [hu, le_div_iff₀ hk]; linarith
  have hw0 : 0 ≤ a * g := mul_nonneg ha0.le hg0
  have hw : a * g ≤ u / 4 := by
    have := mul_le_mul_of_nonneg_left hg ha0.le
    have e : a * (1 / (4 * k)) = a / k / 4 := by field_simp
    rw [e, ← hu] at this
    exact this
  have hθ1 : u / 2 ≤ u - 1 - a * g := by linarith
  have hdu : d * u ≤ a := by
    rw [hu]
    have h1 : d / k ≤ 1 := (div_le_one hk).mpr hdk
    have e : d * (a / k) = d / k * a := by field_simp
    rw [e]
    nlinarith
  have hA1 := (abs_le.mp hA).1
  have hAd : d / 2 + d * (a * g) ≤ A - d * (u - 1 - a * g) := by nlinarith
  have h4 : u / 2 * (d / 2 + d * (a * g)) ≤ (u - 1 - a * g) * (A - d * (u - 1 - a * g)) :=
    mul_le_mul hθ1 hAd (by positivity) (by linarith)
  have ha'1 := (abs_le.mp ha').1
  have ha'2 := (abs_le.mp ha').2
  have hδk : 0 ≤ δ / k := div_nonneg hδ0 hk.le
  have e3 : a * (d / (4 * k) * g * q * a) = d / 4 * (a * g) * u * q := by
    rw [hu]; field_simp
  have h3a : -(δ / k) ≤ a' / k := by
    have := div_le_div_of_nonneg_right ha'1 hk.le
    rw [neg_div] at this
    exact this
  have h3b : a' * g ≤ δ / k / 4 := by
    have h1 : a' * g ≤ δ * g := mul_le_mul_of_nonneg_right ha'2 hg0
    have h2 : δ * g ≤ δ * (1 / (4 * k)) := mul_le_mul_of_nonneg_left hg hδ0
    have e : δ * (1 / (4 * k)) = δ / k / 4 := by field_simp
    linarith
  have h3c : d / 4 * (a * g) * u * q ≤ d / 4 * (a * g) * u := by
    have h0 : 0 ≤ d / 4 * (a * g) * u := by positivity
    nlinarith
  have h5 : 5 * (δ / k) / 4 ≤ u * d / 2 := by
    rw [hu]
    have h1 : 5 * δ / 4 ≤ a * d / 2 := by nlinarith
    have := div_le_div_of_nonneg_right h1 hk.le
    have e1 : 5 * δ / 4 / k = 5 * (δ / k) / 4 := by field_simp
    have e2 : a * d / 2 / k = a / k * d / 2 := by field_simp
    rw [e1, e2] at this
    exact this
  rw [← hu, e3]
  have hprod : 0 ≤ d * (a * g) * u := by positivity
  nlinarith [h4, h3a, h3b, h3c, h5, hprod]

set_option maxHeartbeats 800000 in
/-- **The barrier inequality at one time.** -/
lemma barrier_interior {d k a a' A ε δ g q c α α' F x y : ℝ} (hd : 0 < d) (hk : 0 < k)
    (hdk : d ≤ k) (ha4 : 4 * k ≤ a) (ha2 : 2 ≤ a) (hδ : δ ≤ d / 2)
    (hslow : |A - a| + |ε| + |a'| ≤ δ)
    (hg0 : 0 ≤ g) (hg : g ≤ 1 / (4 * k)) (hq1 : q ≤ 1) (hc : 0 ≤ c)
    (hα : 0 < α) (hα' : |α'| ≤ δ * (1 + 2 / k + 2 * a / k) * α) (hF : 2 / d * F ≤ α)
    (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 2)
    (hsm : (δ * (1 + 4 * (a / k)) + 2 * δ / k + δ * (1 + 2 / k + 2 * a / k) + δ)
      * (8 * (a / k) + 4) + 8 * δ / k ≤ d / 4) :
    F * (Real.exp (a / k * x ^ 2 / 2) + Real.exp (a / k * y ^ 2 / 2))
      ≤ BarS c (a / k - 1 - a * g) α (8 * (a / k) + 4) (a / k) (-(d * a * g) * c)
          (a' / k - (a' * g + a * (d / (4 * k) * g * q * a))) α' (8 * (a' / k)) (a' / k) x y
        - d * BarHH c (a / k - 1 - a * g) α (8 * (a / k) + 4) (a / k) x y
        + A * (x * BarX c (a / k - 1 - a * g) α (8 * (a / k) + 4) (a / k) x y
          + y * BarY c (a / k - 1 - a * g) α (8 * (a / k) + 4) (a / k) x y)
        - ε * Bar c (a / k - 1 - a * g) α (8 * (a / k) + 4) (a / k) x y := by
  have ha0 : 0 < a := by linarith
  have hAabs : 0 ≤ |A - a| := abs_nonneg _
  have hεabs : 0 ≤ |ε| := abs_nonneg _
  have ha'abs : 0 ≤ |a'| := abs_nonneg _
  have hδ0 : 0 ≤ δ := by linarith
  have hκ : 0 ≤ a / k := by positivity
  have hdu : d * (a / k) ≤ a := by
    have h1 : d / k ≤ 1 := (div_le_one hk).mpr hdk
    have e : d * (a / k) = d / k * a := by field_simp
    rw [e]
    nlinarith
  have hA1 := (abs_le.mp (show |A - a| ≤ δ by linarith)).1
  -- the Gaussian part
  have hb1 : 0 ≤ -(d * a * g) + A - d * (a / k - 1 - a * g) - ε := by
    have hε2 := (abs_le.mp (show |ε| ≤ δ by linarith)).2
    nlinarith
  have hb2 := theta_bracket (g := g) (q := q) (a' := a') hd hk hdk ha4 ha2 hδ0 hδ
    (show |A - a| ≤ δ by linarith) (show |a'| ≤ δ by linarith) hg0 hg hq1
  have hG := gauss_part_nonneg (d := d) (a := a) (g := g) (A := A) (ε := ε) (c := c)
    (θ := a / k - 1 - a * g) (θ' := a' / k - (a' * g + a * (d / (4 * k) * g * q * a)))
    (x := x) (y := y) hc hyx hb1 hb2
  -- the concave part
  have hκ' : |a' / k| ≤ δ / k := by
    rw [abs_div, abs_of_pos hk]
    exact div_le_div_of_nonneg_right (by linarith) hk.le
  have hP := profile_part_ge (d := d) (k := k) (κ := a / k) (κ' := a' / k) (δ := δ)
    (δα := δ * (1 + 2 / k + 2 * a / k)) (A := A) (ε := ε) (α := α) (α' := α') (F := F)
    (x := x) (y := y) hd hk hκ hy hyx hx hδ0 (by positivity) (by linarith)
    (by linarith) hκ' hα hα' hF hsm
  unfold BarS BarHH BarX BarY Bar
  linarith [hG, hP]

/-- The first derivative of the concave profile is at least `(8κ + 4)/2 ≥ 2`. -/
lemma Lf1_lower {κ x y : ℝ} (hκ : 0 ≤ κ) (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 2) :
    (8 * κ + 4) / 2 ≤ Lf1 (8 * κ + 4) (Jint κ x y) ∧ 0 ≤ Lf (8 * κ + 4) (Jint κ x y) := by
  have hρ0 : 0 ≤ Jint κ x y := Jint_nonneg κ hyx
  have hEx1 : 1 ≤ Real.exp (κ * x ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hρE : Jint κ x y ≤ 2 * Real.exp (κ * x ^ 2 / 2) := by
    have h1 := Jint_le hκ hy hyx
    have h2 : (x - y) * Real.exp (κ * x ^ 2 / 2) ≤ 2 * Real.exp (κ * x ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hExmax : Real.exp (κ * x ^ 2 / 2) ≤ Real.exp (2 * κ) := by
    apply Real.exp_le_exp.mpr
    have hx0 : 0 ≤ x := hy.trans hyx
    have : x ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hx0 hx 2
    nlinarith
  have hlog : 2 * Real.log (1 + Jint κ x y / 2) ≤ (8 * κ + 4) / 2 :=
    log_profile_le hκ hρ0 (by linarith)
  exact ⟨Lf1_ge hlog, Lf_nonneg (by linarith) hρ0 hlog⟩

lemma BarY_neg {c θ α κ x : ℝ} (hc : 0 ≤ c) (hα : 0 < α) (hκ : 0 ≤ κ) (hx0 : 0 ≤ x)
    (hx : x ≤ 2) : BarY c θ α (8 * κ + 4) κ x 0 < 0 := by
  have h := (Lf1_lower hκ le_rfl hx0 hx).1
  unfold BarY
  have e1 : Real.exp (θ * (0 : ℝ) ^ 2 / 2) = 1 := by simp
  have e2 : Real.exp (κ * (0 : ℝ) ^ 2 / 2) = 1 := by simp
  rw [e1, e2, mul_one, mul_one]
  have h2 : 0 < α * Lf1 (8 * κ + 4) (Jint κ x 0) := mul_pos hα (by linarith)
  linarith

lemma BarX_gt {c θ α κ H ζ y : ℝ} (hc : 0 ≤ c) (hH : 0 < H) (hκ : 0 ≤ κ)
    (hα : H * Real.exp (-(κ * ζ ^ 2 / 2)) ≤ α) (hy : 0 ≤ y) (hyζ : y ≤ ζ) (hζ : ζ ≤ 2) :
    H < BarX c θ α (8 * κ + 4) κ ζ y := by
  have h := (Lf1_lower hκ hy hyζ hζ).1
  unfold BarX
  have he := Real.exp_pos (κ * ζ ^ 2 / 2)
  have h0 : 0 ≤ c * Real.exp (θ * ζ ^ 2 / 2) := mul_nonneg hc (Real.exp_pos _).le
  have h1 : (2 : ℝ) ≤ Lf1 (8 * κ + 4) (Jint κ ζ y) := by linarith
  have h2 : H * Real.exp (-(κ * ζ ^ 2 / 2)) * (2 * Real.exp (κ * ζ ^ 2 / 2))
      ≤ α * (Lf1 (8 * κ + 4) (Jint κ ζ y) * Real.exp (κ * ζ ^ 2 / 2)) :=
    mul_le_mul hα (mul_le_mul_of_nonneg_right h1 he.le) (by positivity)
      (le_trans (by positivity) hα)
  have h3 : H * Real.exp (-(κ * ζ ^ 2 / 2)) * (2 * Real.exp (κ * ζ ^ 2 / 2)) = 2 * H := by
    have : Real.exp (-(κ * ζ ^ 2 / 2)) * Real.exp (κ * ζ ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc H * Real.exp (-(κ * ζ ^ 2 / 2)) * (2 * Real.exp (κ * ζ ^ 2 / 2))
        = 2 * H * (Real.exp (-(κ * ζ ^ 2 / 2)) * Real.exp (κ * ζ ^ 2 / 2)) := by ring
      _ = 2 * H := by rw [this, mul_one]
  linarith

lemma BarY_diag (c θ α L κ x : ℝ) :
    -BarY c θ α L κ x x = c * Real.exp (θ * x ^ 2 / 2) + α * (L * Real.exp (κ * x ^ 2 / 2)) := by
  unfold BarY Lf1
  rw [Jint_self]
  simp
  ring

lemma BarX_zero (c θ α L κ : ℝ) : BarX c θ α L κ 0 0 = c + α * L := by
  unfold BarX Lf1
  rw [Jint_self]
  simp


/-! ### The integrated rate and the coefficients of the barrier -/

/-- The integrated rate `Θ(s) = ∫_{s₀}^s a`. -/
noncomputable def rateInt (a : ℝ → ℝ) (s₀ s : ℝ) : ℝ := ∫ σ in s₀..s, a σ

lemma rateInt_self (a : ℝ → ℝ) (s₀ : ℝ) : rateInt a s₀ s₀ = 0 := by
  unfold rateInt
  exact intervalIntegral.integral_same

lemma rateInt_hasDerivAt {a : ℝ → ℝ} {s₀ s₁ s : ℝ} (hac : ContinuousOn a (Icc s₀ s₁))
    (hs : s ∈ Ioo s₀ s₁) : HasDerivAt (rateInt a s₀) (a s) s := by
  have hint : IntervalIntegrable a volume s₀ s :=
    ContinuousOn.intervalIntegrable_of_Icc hs.1.le (hac.mono (Icc_subset_Icc le_rfl hs.2.le))
  have hmeas : StronglyMeasurableAtFilter a (𝓝 s) volume :=
    (hac.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
  have hcont : ContinuousAt a s := hac.continuousAt (Icc_mem_nhds hs.1 hs.2)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont

lemma rateInt_continuousOn {a : ℝ → ℝ} {s₀ s₁ : ℝ} (h01 : s₀ ≤ s₁)
    (hac : ContinuousOn a (Icc s₀ s₁)) : ContinuousOn (rateInt a s₀) (Icc s₀ s₁) := by
  have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := a) (a := s₀)
    (b := s₁) (by rw [uIcc_of_le h01]; exact hac.integrableOn_Icc)
  rw [uIcc_of_le h01] at h
  exact h

lemma logiG_continuous {g₀ gi r : ℝ} (hg₀ : 0 < g₀) (hgi : 0 < gi) :
    Continuous (logiG g₀ gi r) :=
  continuous_iff_continuousAt.mpr fun Θ => (logiG_hasDerivAt hg₀ hgi Θ).continuousAt

lemma logiL_continuous {g₀ gi r : ℝ} (hg₀ : 0 < g₀) (hgi : 0 < gi) :
    Continuous (logiL g₀ gi r) :=
  continuous_iff_continuousAt.mpr fun Θ => (logiL_hasDerivAt hg₀ hgi Θ).continuousAt

/-- The value of the logistic transition along the trajectory. -/
noncomputable def cgG (d k : ℝ) (a : ℝ → ℝ) (s₀ s : ℝ) : ℝ :=
  logiG (1 / a s₀) (1 / (4 * k)) (d / (4 * k)) (rateInt a s₀ s)

/-- The saturation factor of the logistic transition. -/
noncomputable def cgQ (d k : ℝ) (a : ℝ → ℝ) (s₀ s : ℝ) : ℝ :=
  1 / (4 * k) / (1 / a s₀ * Real.exp (d / (4 * k) * rateInt a s₀ s) + 1 / (4 * k))

/-- The amplitude of the Gaussian part of the barrier. -/
noncomputable def cgC (d k S₀ : ℝ) (a : ℝ → ℝ) (s₀ s : ℝ) : ℝ :=
  S₀ * logiL (1 / a s₀) (1 / (4 * k)) (d / (4 * k)) (rateInt a s₀ s)

/-- The exponent of the Gaussian part of the barrier. -/
noncomputable def cgTheta (d k : ℝ) (a : ℝ → ℝ) (s₀ s : ℝ) : ℝ :=
  a s / k - 1 - a s * cgG d k a s₀ s

/-- The amplitude of the concave part of the barrier. -/
noncomputable def cgAlpha (d k : ℝ) (a ζ F H : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 / d * F s + H s * Real.exp (-(a s / k * ζ s ^ 2 / 2))

/-- The time derivative of `cgAlpha`. -/
noncomputable def cgAlphaD (d k : ℝ) (a a' ζ ζ' F' H H' : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 / d * F' s + (H' s * Real.exp (-(a s / k * ζ s ^ 2 / 2))
    + H s * (Real.exp (-(a s / k * ζ s ^ 2 / 2))
      * (-(a' s / k * ζ s ^ 2 / 2 + a s / k * (ζ s * ζ' s)))))

/-- The barrier along the trajectory. -/
noncomputable def cgBar (d k S₀ : ℝ) (a ζ F H : ℝ → ℝ) (s₀ s x y : ℝ) : ℝ :=
  Bar (cgC d k S₀ a s₀ s) (cgTheta d k a s₀ s) (cgAlpha d k a ζ F H s)
    (8 * (a s / k) + 4) (a s / k) x y

section Coefficients

variable {d k : ℝ} {a : ℝ → ℝ} {s₀ s₁ : ℝ}

lemma cgG_nonneg (hk : 0 < k) (ha0 : 0 < a s₀) (s : ℝ) : 0 ≤ cgG d k a s₀ s :=
  (logiG_pos (by positivity) (by positivity) _).le

lemma cgG_le (hk : 0 < k) (ha0 : 0 < a s₀) (s : ℝ) : cgG d k a s₀ s ≤ 1 / (4 * k) :=
  (logiG_lt (by positivity) (by positivity) _).le

lemma cgG_init (hk : 0 < k) (ha0 : 0 < a s₀) : cgG d k a s₀ s₀ ≤ 1 / a s₀ := by
  unfold cgG
  rw [rateInt_self]
  exact logiG_zero_le (by positivity) (by positivity)

lemma cgQ_nonneg (hk : 0 < k) (ha0 : 0 < a s₀) (s : ℝ) : 0 ≤ cgQ d k a s₀ s := by
  unfold cgQ
  positivity

lemma cgQ_le_one (hk : 0 < k) (ha0 : 0 < a s₀) (s : ℝ) : cgQ d k a s₀ s ≤ 1 := by
  unfold cgQ
  have h1 : 0 < 1 / a s₀ * Real.exp (d / (4 * k) * rateInt a s₀ s) := by positivity
  have h2 : (0 : ℝ) < 1 / (4 * k) := by positivity
  rw [div_le_one (by linarith)]
  linarith

lemma cgG_hasDerivAt (hk : 0 < k) (ha0 : 0 < a s₀) (hac : ContinuousOn a (Icc s₀ s₁)) {s : ℝ}
    (hs : s ∈ Ioo s₀ s₁) :
    HasDerivAt (cgG d k a s₀) (d / (4 * k) * cgG d k a s₀ s * cgQ d k a s₀ s * a s) s := by
  have h1 := logiG_hasDerivAt (g₀ := 1 / a s₀) (gi := 1 / (4 * k)) (r := d / (4 * k))
    (by positivity) (by positivity) (rateInt a s₀ s)
  have h2 := rateInt_hasDerivAt hac hs
  have h3 : HasDerivAt
      (fun t => logiG (1 / a s₀) (1 / (4 * k)) (d / (4 * k)) (rateInt a s₀ t))
      (d / (4 * k) * cgG d k a s₀ s * cgQ d k a s₀ s * a s) s :=
    HasDerivAt.comp (h₂ := logiG (1 / a s₀) (1 / (4 * k)) (d / (4 * k)))
      (h := rateInt a s₀) s h1 h2
  exact h3

lemma cgC_hasDerivAt (hk : 0 < k) (ha0 : 0 < a s₀) (hac : ContinuousOn a (Icc s₀ s₁))
    (S₀ : ℝ) {s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    HasDerivAt (cgC d k S₀ a s₀) (-(d * a s * cgG d k a s₀ s) * cgC d k S₀ a s₀ s) s := by
  have h1 := logiL_hasDerivAt (g₀ := 1 / a s₀) (gi := 1 / (4 * k)) (r := d / (4 * k))
    (by positivity) (by positivity) (rateInt a s₀ s)
  have h2 := rateInt_hasDerivAt hac hs
  have h3 : HasDerivAt
      (fun t => logiL (1 / a s₀) (1 / (4 * k)) (d / (4 * k)) (rateInt a s₀ t))
      (-(d / (4 * k) / (1 / (4 * k))
          * logiG (1 / a s₀) (1 / (4 * k)) (d / (4 * k)) (rateInt a s₀ s)
          * logiL (1 / a s₀) (1 / (4 * k)) (d / (4 * k)) (rateInt a s₀ s)) * a s) s :=
    HasDerivAt.comp (h₂ := logiL (1 / a s₀) (1 / (4 * k)) (d / (4 * k)))
      (h := rateInt a s₀) s h1 h2
  have h4 := h3.const_mul S₀
  have e : d / (4 * k) / (1 / (4 * k)) = d := by field_simp
  have key : HasDerivAt
      (fun t => S₀ * logiL (1 / a s₀) (1 / (4 * k)) (d / (4 * k)) (rateInt a s₀ t))
      (-(d * a s * cgG d k a s₀ s) * cgC d k S₀ a s₀ s) s := by
    convert h4 using 1
    unfold cgG cgC
    rw [e]
    ring
  exact key

lemma cgTheta_hasDerivAt (hk : 0 < k) (ha0 : 0 < a s₀) (hac : ContinuousOn a (Icc s₀ s₁))
    {s a' : ℝ} (hs : s ∈ Ioo s₀ s₁) (ha : HasDerivAt a a' s) :
    HasDerivAt (cgTheta d k a s₀)
      (a' / k - (a' * cgG d k a s₀ s
        + a s * (d / (4 * k) * cgG d k a s₀ s * cgQ d k a s₀ s * a s))) s := by
  have hg := cgG_hasDerivAt (d := d) hk ha0 hac hs
  have h1 : HasDerivAt (fun t => a t / k - 1) (a' / k) s := (ha.div_const k).sub_const 1
  have h2 : HasDerivAt (fun t => a t * cgG d k a s₀ t)
      (a' * cgG d k a s₀ s + a s * (d / (4 * k) * cgG d k a s₀ s * cgQ d k a s₀ s * a s)) s :=
    ha.mul hg
  have h3 : HasDerivAt (fun t => a t / k - 1 - a t * cgG d k a s₀ t)
      (a' / k - (a' * cgG d k a s₀ s
        + a s * (d / (4 * k) * cgG d k a s₀ s * cgQ d k a s₀ s * a s))) s := h1.sub h2
  exact h3

lemma cgAlpha_hasDerivAt {ζ F H a' ζ' F' H' : ℝ → ℝ} {s : ℝ} (ha : HasDerivAt a (a' s) s)
    (hζ : HasDerivAt ζ (ζ' s) s) (hF : HasDerivAt F (F' s) s) (hH : HasDerivAt H (H' s) s) :
    HasDerivAt (cgAlpha d k a ζ F H) (cgAlphaD d k a a' ζ ζ' F' H H' s) s := by
  have h2 : HasDerivAt (fun t => ζ t ^ 2) (2 * ζ s * ζ' s) s := by
    have h := hζ.pow 2
    convert h using 1
    norm_num
  have h1 : HasDerivAt (fun t => a t / k * ζ t ^ 2 / 2)
      (a' s / k * ζ s ^ 2 / 2 + a s / k * (ζ s * ζ' s)) s := by
    have h3 : HasDerivAt (fun t => a t / k * ζ t ^ 2 / 2)
        ((a' s / k * ζ s ^ 2 + a s / k * (2 * ζ s * ζ' s)) / 2) s :=
      ((ha.div_const k).mul h2).div_const 2
    convert h3 using 1
    ring
  have h4 : HasDerivAt (fun t => Real.exp (-(a t / k * ζ t ^ 2 / 2)))
      (Real.exp (-(a s / k * ζ s ^ 2 / 2))
        * (-(a' s / k * ζ s ^ 2 / 2 + a s / k * (ζ s * ζ' s)))) s := h1.neg.exp
  have h5 : HasDerivAt (fun t => 2 / d * F t + H t * Real.exp (-(a t / k * ζ t ^ 2 / 2)))
      (cgAlphaD d k a a' ζ ζ' F' H H' s) s := (hF.const_mul (2 / d)).add (hH.mul h4)
  exact h5

lemma cgG_continuousOn (hk : 0 < k) (ha0 : 0 < a s₀) (h01 : s₀ ≤ s₁)
    (hac : ContinuousOn a (Icc s₀ s₁)) : ContinuousOn (cgG d k a s₀) (Icc s₀ s₁) :=
  (logiG_continuous (by positivity) (by positivity)).comp_continuousOn
    (rateInt_continuousOn h01 hac)

lemma cgC_continuousOn (hk : 0 < k) (ha0 : 0 < a s₀) (h01 : s₀ ≤ s₁)
    (hac : ContinuousOn a (Icc s₀ s₁)) (S₀ : ℝ) :
    ContinuousOn (cgC d k S₀ a s₀) (Icc s₀ s₁) :=
  continuousOn_const.mul ((logiL_continuous (g₀ := 1 / a s₀) (gi := 1 / (4 * k))
    (r := d / (4 * k)) (by positivity) (by positivity)).comp_continuousOn
    (rateInt_continuousOn h01 hac))

lemma cgTheta_continuousOn (hk : 0 < k) (ha0 : 0 < a s₀) (h01 : s₀ ≤ s₁)
    (hac : ContinuousOn a (Icc s₀ s₁)) : ContinuousOn (cgTheta d k a s₀) (Icc s₀ s₁) :=
  ((hac.div_const k).sub continuousOn_const).sub (hac.mul (cgG_continuousOn hk ha0 h01 hac))

lemma cgAlpha_continuousOn {ζ F H : ℝ → ℝ} (hac : ContinuousOn a (Icc s₀ s₁))
    (hζc : ContinuousOn ζ (Icc s₀ s₁)) (hFc : ContinuousOn F (Icc s₀ s₁))
    (hHc : ContinuousOn H (Icc s₀ s₁)) : ContinuousOn (cgAlpha d k a ζ F H) (Icc s₀ s₁) :=
  (continuousOn_const.mul hFc).add (hHc.mul (Real.continuous_exp.comp_continuousOn
    ((((hac.div_const k).mul (hζc.pow 2)).div_const 2).neg)))

lemma cgAlpha_pos {ζ F H : ℝ → ℝ} (hd : 0 < d) {s : ℝ} (hF : 0 ≤ F s) (hH : 0 < H s) :
    0 < cgAlpha d k a ζ F H s := by
  unfold cgAlpha
  have h1 : 0 ≤ 2 / d * F s := by positivity
  have h2 : 0 < H s * Real.exp (-(a s / k * ζ s ^ 2 / 2)) := by positivity
  linarith

lemma cgAlpha_ge_F {ζ F H : ℝ → ℝ} {s : ℝ} (hH : 0 < H s) :
    2 / d * F s ≤ cgAlpha d k a ζ F H s := by
  unfold cgAlpha
  have h2 : 0 < H s * Real.exp (-(a s / k * ζ s ^ 2 / 2)) := by positivity
  linarith

lemma cgAlpha_ge_H {ζ F H : ℝ → ℝ} (hd : 0 < d) {s : ℝ} (hF : 0 ≤ F s) :
    H s * Real.exp (-(a s / k * ζ s ^ 2 / 2)) ≤ cgAlpha d k a ζ F H s := by
  unfold cgAlpha
  have h1 : 0 ≤ 2 / d * F s := by positivity
  linarith

/-- The logarithmic derivative of `cgAlpha` is slow. -/
lemma alpha_deriv_bound {a a' ζ ζ' F F' H H' δ E : ℝ} (hd : 0 < d) (hk : 0 < k)
    (ha : 0 ≤ a) (hζ0 : 0 ≤ ζ) (hζ2 : ζ ≤ 2) (hF : 0 ≤ F) (hH : 0 ≤ H) (hE : 0 ≤ E)
    (hδ : 0 ≤ δ) (ha' : |a'| ≤ δ) (hζ' : |ζ'| ≤ δ) (hF' : |F'| ≤ δ * F)
    (hH' : |H'| ≤ δ * H) :
    |2 / d * F' + (H' * E + H * (E * (-(a' / k * ζ ^ 2 / 2 + a / k * (ζ * ζ')))))|
      ≤ δ * (1 + 2 / k + 2 * a / k) * (2 / d * F + H * E) := by
  have h1 : |2 / d * F'| ≤ 2 / d * (δ * F) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / d)]
    exact mul_le_mul_of_nonneg_left hF' (by positivity)
  have h2 : |H' * E| ≤ δ * H * E := by
    rw [abs_mul, abs_of_nonneg hE]
    exact mul_le_mul_of_nonneg_right hH' hE
  have h31 : |a' / k * ζ ^ 2 / 2| ≤ δ / k * 2 := by
    rw [abs_div, abs_mul, abs_div, abs_of_pos hk, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ζ ^ 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hz : ζ ^ 2 ≤ 4 := by nlinarith
    have h5 : |a'| / k ≤ δ / k := div_le_div_of_nonneg_right ha' hk.le
    have h6 : |a'| / k * ζ ^ 2 ≤ δ / k * 4 :=
      mul_le_mul h5 hz (sq_nonneg ζ) (div_nonneg hδ hk.le)
    linarith
  have h32 : |a / k * (ζ * ζ')| ≤ a / k * (2 * δ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a / k), abs_mul, abs_of_nonneg hζ0]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hζ2 hζ' (abs_nonneg _) (by norm_num))
      (by positivity)
  have h3 : |a' / k * ζ ^ 2 / 2 + a / k * (ζ * ζ')| ≤ δ * (2 / k + 2 * a / k) := by
    calc |a' / k * ζ ^ 2 / 2 + a / k * (ζ * ζ')|
        ≤ |a' / k * ζ ^ 2 / 2| + |a / k * (ζ * ζ')| := abs_add_le _ _
      _ ≤ δ / k * 2 + a / k * (2 * δ) := add_le_add h31 h32
      _ = δ * (2 / k + 2 * a / k) := by ring
  have h4 : |H * (E * (-(a' / k * ζ ^ 2 / 2 + a / k * (ζ * ζ'))))|
      ≤ H * E * (δ * (2 / k + 2 * a / k)) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hH, abs_of_nonneg hE, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (mul_nonneg hH hE)
  have h5 : |2 / d * F' + (H' * E + H * (E * (-(a' / k * ζ ^ 2 / 2 + a / k * (ζ * ζ')))))|
      ≤ |2 / d * F'| + (|H' * E| + |H * (E * (-(a' / k * ζ ^ 2 / 2 + a / k * (ζ * ζ'))))|) :=
    (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
  have h6 : 0 ≤ δ * (2 / k + 2 * a / k) * (2 / d * F) := by positivity
  have e : δ * (1 + 2 / k + 2 * a / k) * (2 / d * F + H * E)
      = 2 / d * (δ * F) + δ * H * E + H * E * (δ * (2 / k + 2 * a / k))
        + δ * (2 / k + 2 * a / k) * (2 / d * F) := by ring
  rw [e]
  linarith

end Coefficients


/-! ### The gradient estimate -/

/-- A one-sided bound on the derivative integrates to a bound on differences. -/
lemma diff_le_of_deriv_le {z zx : ℝ → ℝ} {S κ ζ : ℝ}
    (hzx : ∀ x ∈ Icc 0 ζ, HasDerivAt z (zx x) x)
    (hb : ∀ x ∈ Icc 0 ζ, zx x ≤ S * Real.exp (κ * x ^ 2 / 2)) {x y : ℝ} (hy : 0 ≤ y)
    (hyx : y ≤ x) (hx : x ≤ ζ) : z x - z y ≤ S * Jint κ x y := by
  have hφ : ∀ u ∈ Icc 0 ζ, HasDerivAt (fun t => S * gP κ t - z t)
      (S * Real.exp (κ * u ^ 2 / 2) - zx u) u :=
    fun u hu => ((gP_hasDerivAt κ u).const_mul S).sub (hzx u hu)
  have hmono : MonotoneOn (fun t => S * gP κ t - z t) (Icc 0 ζ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ζ)
      (fun u hu => (hφ u hu).continuousAt.continuousWithinAt) (fun u hu => ?_) (fun u hu => ?_)
    · rw [interior_Icc] at hu
      exact (hφ u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hu
      rw [(hφ u (Ioo_subset_Icc_self hu)).deriv]
      linarith [hb u (Ioo_subset_Icc_self hu)]
  have h : S * gP κ y - z y ≤ S * gP κ x - z x :=
    hmono ⟨hy, hyx.trans hx⟩ ⟨hy.trans hyx, hx⟩ hyx
  unfold Jint
  linarith

/-- Passing to the diagonal: a barrier bound on differences bounds the derivative. -/
lemma deriv_le_of_diff_le {z zx : ℝ → ℝ} {c θ α L κ ζ : ℝ} (hζ : 0 < ζ)
    (hzx : ∀ x ∈ Icc 0 ζ, HasDerivAt z (zx x) x)
    (hdiff : ∀ x y, 0 ≤ y → y ≤ x → x ≤ ζ → z x - z y ≤ Bar c θ α L κ x y) :
    ∀ x ∈ Icc 0 ζ,
      zx x ≤ c * Real.exp (θ * x ^ 2 / 2) + α * (L * Real.exp (κ * x ^ 2 / 2)) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · subst h0
    have hg : HasDerivAt (fun t => z t - z 0 - Bar c θ α L κ t 0)
        (zx 0 - BarX c θ α L κ 0 0) 0 :=
      ((hzx 0 hx).sub_const (z 0)).sub (Bar_hasDerivAt_x c θ α L κ le_rfl)
    have h := hasDerivAt_nonpos_of_right_max hg hζ (fun t ht => by
      have h1 := hdiff t 0 le_rfl ht.1 ht.2.le
      show z t - z 0 - Bar c θ α L κ t 0 ≤ z 0 - z 0 - Bar c θ α L κ 0 0
      rw [Bar_diag]
      linarith)
    rw [BarX_zero] at h
    have e1 : Real.exp (θ * (0 : ℝ) ^ 2 / 2) = 1 := by simp
    have e2 : Real.exp (κ * (0 : ℝ) ^ 2 / 2) = 1 := by simp
    rw [e1, e2, mul_one, mul_one]
    linarith
  · have hg : HasDerivAt (fun t => z x - z t - Bar c θ α L κ x t)
        (-zx x - BarY c θ α L κ x x) x :=
      ((hzx x hx).const_sub (z x)).sub (Bar_hasDerivAt_y c θ α L κ le_rfl)
    have h := hasDerivAt_nonneg_of_left_max hg h0 (fun t ht => by
      have h1 := hdiff x t ht.1.le ht.2 hx.2
      show z x - z t - Bar c θ α L κ x t ≤ z x - z x - Bar c θ α L κ x x
      rw [Bar_diag]
      linarith)
    have h2 := BarY_diag c θ α L κ x
    linarith

set_option maxHeartbeats 1600000 in
/-- **The coupling bound**: differences of values of `z` lie below the barrier. -/
theorem coldgrad_difference {d k s₀ s₁ S₀ : ℝ} (hd : 0 < d) (hk : 0 < k) (hdk : d ≤ k)
    (h01 : s₀ ≤ s₁) {a a' ζ ζ' A ε F F' H H' δ : ℝ → ℝ} {z zs zx zxx : ℝ → ℝ → ℝ}
    (hac : ContinuousOn a (Icc s₀ s₁)) (hζc : ContinuousOn ζ (Icc s₀ s₁))
    (hFc : ContinuousOn F (Icc s₀ s₁)) (hHc : ContinuousOn H (Icc s₀ s₁))
    (ha : ∀ s ∈ Ioo s₀ s₁, HasDerivAt a (a' s) s) (hζ : ∀ s ∈ Ioo s₀ s₁, HasDerivAt ζ (ζ' s) s)
    (hF : ∀ s ∈ Ioo s₀ s₁, HasDerivAt F (F' s) s) (hH : ∀ s ∈ Ioo s₀ s₁, HasDerivAt H (H' s) s)
    (ha4 : ∀ s ∈ Icc s₀ s₁, 4 * k ≤ a s) (ha2 : ∀ s ∈ Icc s₀ s₁, 2 ≤ a s)
    (hζ1 : ∀ s ∈ Icc s₀ s₁, 1 / 2 ≤ ζ s) (hζ2 : ∀ s ∈ Icc s₀ s₁, ζ s ≤ 2)
    (hFpos : ∀ s ∈ Icc s₀ s₁, 0 ≤ F s) (hHpos : ∀ s ∈ Icc s₀ s₁, 0 < H s)
    (hδ : ∀ s ∈ Ioo s₀ s₁, δ s ≤ d / 2)
    (hslow : ∀ s ∈ Ioo s₀ s₁, |A s - a s| + |ε s| + |a' s| + |ζ' s| ≤ δ s)
    (hF' : ∀ s ∈ Ioo s₀ s₁, |F' s| ≤ δ s * F s) (hH' : ∀ s ∈ Ioo s₀ s₁, |H' s| ≤ δ s * H s)
    (hsm : ∀ s ∈ Ioo s₀ s₁,
      (δ s * (1 + 4 * (a s / k)) + 2 * δ s / k + δ s * (1 + 2 / k + 2 * a s / k) + δ s)
        * (8 * (a s / k) + 4) + 8 * δ s / k ≤ d / 4)
    (hzc : ContinuousOn (fun p : ℝ × ℝ => z p.1 p.2)
      {p | p.1 ∈ Icc s₀ s₁ ∧ p.2 ∈ Icc 0 (ζ p.1)})
    (hzs : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Icc 0 (ζ s), HasDerivAt (fun t => z t x) (zs s x) s)
    (hzx : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ s), HasDerivAt (z s) (zx s x) x)
    (hzxx : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 (ζ s), HasDerivAt (zx s) (zxx s x) x)
    (hG : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 (ζ s),
      |zs s x - d * zxx s x + A s * (x * zx s x) - ε s * z s x|
        ≤ F s * Real.exp (a s / k * x ^ 2 / 2))
    (hz0 : ∀ s ∈ Ioo s₀ s₁, zx s 0 = 0) (hzζ : ∀ s ∈ Ioo s₀ s₁, zx s (ζ s) ≤ H s)
    (hS₀ : 0 ≤ S₀)
    (hinit : ∀ x ∈ Icc 0 (ζ s₀), zx s₀ x ≤ S₀ * Real.exp (a s₀ / k * x ^ 2 / 2)) :
    ∀ s ∈ Icc s₀ s₁, ∀ x y, 0 ≤ y → y ≤ x → x ≤ ζ s →
      z s x - z s y ≤ cgBar d k S₀ a ζ F H s₀ s x y := by
  have hs₀ : s₀ ∈ Icc s₀ s₁ := left_mem_Icc.mpr h01
  have ha0 : 0 < a s₀ := by linarith [ha2 s₀ hs₀]
  have hapos : ∀ s ∈ Icc s₀ s₁, 0 < a s := fun s hs => by linarith [ha2 s hs]
  have hcpos : ∀ s, 0 ≤ cgC d k S₀ a s₀ s := fun s =>
    mul_nonneg hS₀ (logiL_pos (by positivity) (by positivity) _).le
  have hLc : ContinuousOn (fun t => 8 * (a t / k) + 4) (Icc s₀ s₁) :=
    (continuousOn_const.mul (hac.div_const k)).add continuousOn_const
  refine coupling_comparison (d := d) (K := d) (ζ := ζ) (A := A) (ε := ε) (H := H) (z := z)
    (zs := zs) (zx := zx) (zxx := zxx)
    (Gb := fun s x => F s * Real.exp (a s / k * x ^ 2 / 2))
    (Ψ := fun s x y => cgBar d k S₀ a ζ F H s₀ s x y)
    (Ψs := fun s x y => BarS (cgC d k S₀ a s₀ s) (cgTheta d k a s₀ s) (cgAlpha d k a ζ F H s)
      (8 * (a s / k) + 4) (a s / k) (-(d * a s * cgG d k a s₀ s) * cgC d k S₀ a s₀ s)
      (a' s / k - (a' s * cgG d k a s₀ s
        + a s * (d / (4 * k) * cgG d k a s₀ s * cgQ d k a s₀ s * a s)))
      (cgAlphaD d k a a' ζ ζ' F' H H' s) (8 * (a' s / k)) (a' s / k) x y)
    (Ψx := fun s x y => BarX (cgC d k S₀ a s₀ s) (cgTheta d k a s₀ s) (cgAlpha d k a ζ F H s)
      (8 * (a s / k) + 4) (a s / k) x y)
    (Ψy := fun s x y => BarY (cgC d k S₀ a s₀ s) (cgTheta d k a s₀ s) (cgAlpha d k a ζ F H s)
      (8 * (a s / k) + 4) (a s / k) x y)
    (Ψhh := fun s x y => BarHH (cgC d k S₀ a s₀ s) (cgTheta d k a s₀ s)
      (cgAlpha d k a ζ F H s) (8 * (a s / k) + 4) (a s / k) x y)
    hd.le hζc (fun s hs => by linarith [hζ1 s hs]) ?_ hzc hzs
    (fun s hs => hzx s (Ioo_subset_Icc_self hs)) hzxx hG hz0 hzζ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- `ε < d`
    intro s hs
    have h1 := hslow s hs
    have h2 := hδ s hs
    have h3 := le_abs_self (ε s)
    have h4 := abs_nonneg (A s - a s)
    have h5 := abs_nonneg (a' s)
    have h6 := abs_nonneg (ζ' s)
    linarith
  · -- continuity of the barrier
    exact Bar_continuousOn (cf := cgC d k S₀ a s₀) (θf := cgTheta d k a s₀)
      (αf := cgAlpha d k a ζ F H) (Lfn := fun t => 8 * (a t / k) + 4) (κf := fun t => a t / k)
      (cgC_continuousOn hk ha0 h01 hac S₀) (cgTheta_continuousOn hk ha0 h01 hac)
      (cgAlpha_continuousOn hac hζc hFc hHc) hLc (hac.div_const k)
  · -- the time derivative
    intro s hs x y _ hyx _
    exact Bar_hasDerivAt_s (cf := cgC d k S₀ a s₀) (θf := cgTheta d k a s₀)
      (αf := cgAlpha d k a ζ F H) (Lfn := fun t => 8 * (a t / k) + 4) (κf := fun t => a t / k)
      (cgC_hasDerivAt hk ha0 hac S₀ hs) (cgTheta_hasDerivAt hk ha0 hac hs (ha s hs))
      (cgAlpha_hasDerivAt (ha s hs) (hζ s hs) (hF s hs) (hH s hs))
      ((((ha s hs).div_const k).const_mul 8).add_const 4) ((ha s hs).div_const k) hyx.le
  · intro s _ x y hyx
    exact Bar_hasDerivAt_x _ _ _ _ _ hyx.le
  · intro s _ x y hyx
    exact Bar_hasDerivAt_y _ _ _ _ _ hyx.le
  · intro s _ x y hyx
    exact Bar_hasDerivAt_h _ _ _ _ _ hyx.le
  · intro s _ x y hyx
    exact Bar_hasDerivAt_hh _ _ _ _ _ hyx.le
  · intro s _ x
    exact (Bar_diag _ _ _ _ _ x).ge
  · -- the interior inequality
    intro s hs x y hy hyx hxζ
    have hs' := Ioo_subset_Icc_self hs
    have h1 := hslow s hs
    have hA0 := abs_nonneg (A s - a s)
    have hε0 := abs_nonneg (ε s)
    have ha'0 := abs_nonneg (a' s)
    have hζ'0 := abs_nonneg (ζ' s)
    have hδ0 : 0 ≤ δ s := by linarith
    have hα' : |cgAlphaD d k a a' ζ ζ' F' H H' s|
        ≤ δ s * (1 + 2 / k + 2 * a s / k) * cgAlpha d k a ζ F H s := by
      unfold cgAlphaD cgAlpha
      exact alpha_deriv_bound hd hk (hapos s hs').le (by linarith [hζ1 s hs']) (hζ2 s hs')
        (hFpos s hs') (hHpos s hs').le (Real.exp_pos _).le hδ0 (by linarith) (by linarith)
        (hF' s hs) (hH' s hs)
    have h := barrier_interior (d := d) (k := k) (a := a s) (a' := a' s) (A := A s) (ε := ε s)
      (δ := δ s) (g := cgG d k a s₀ s) (q := cgQ d k a s₀ s) (c := cgC d k S₀ a s₀ s)
      (α := cgAlpha d k a ζ F H s) (α' := cgAlphaD d k a a' ζ ζ' F' H H' s) (F := F s)
      (x := x) (y := y) hd hk hdk (ha4 s hs') (ha2 s hs') (hδ s hs) (by linarith)
      (cgG_nonneg hk ha0 s) (cgG_le hk ha0 s) (cgQ_le_one hk ha0 s) (hcpos s)
      (cgAlpha_pos hd (hFpos s hs') (hHpos s hs')) hα' (cgAlpha_ge_F (hHpos s hs')) hy.le
      hyx.le (hxζ.le.trans (hζ2 s hs')) (hsm s hs)
    show F s * Real.exp (a s / k * x ^ 2 / 2) + F s * Real.exp (a s / k * y ^ 2 / 2) ≤ _
    rw [← mul_add]
    exact h
  · -- the left boundary
    intro s hs x hx0 hxζ
    have hs' := Ioo_subset_Icc_self hs
    exact BarY_neg (hcpos s) (cgAlpha_pos hd (hFpos s hs') (hHpos s hs'))
      (div_nonneg (hapos s hs').le hk.le) hx0.le (hxζ.trans (hζ2 s hs'))
  · -- the right boundary
    intro s hs y hy hyζ
    have hs' := Ioo_subset_Icc_self hs
    exact BarX_gt (hcpos s) (hHpos s hs') (div_nonneg (hapos s hs').le hk.le)
      (cgAlpha_ge_H hd (hFpos s hs')) hy hyζ.le (hζ2 s hs')
  · -- the initial time
    intro x y hy hyx hxζ
    have hx2 : x ≤ 2 := hxζ.trans (hζ2 s₀ hs₀)
    have hκ0 : 0 ≤ a s₀ / k := div_nonneg ha0.le hk.le
    have hA := diff_le_of_deriv_le (hzx s₀ hs₀) hinit hy hyx hxζ
    have hκθ : a s₀ / k - cgTheta d k a s₀ s₀ ≤ 2 := by
      unfold cgTheta
      have h1 := cgG_init (d := d) hk ha0
      have h2 : a s₀ * cgG d k a s₀ s₀ ≤ a s₀ * (1 / a s₀) :=
        mul_le_mul_of_nonneg_left h1 ha0.le
      have h3 : a s₀ * (1 / a s₀) = 1 := by field_simp
      linarith
    have hB := Jint_le_exp_four hκθ hy hyx hx2
    have hC : cgC d k S₀ a s₀ s₀ = S₀ * Real.exp 4 := by
      unfold cgC
      rw [rateInt_self, logiL_zero (by positivity) (by positivity)]
    have hD : 0 ≤ cgAlpha d k a ζ F H s₀ * Lf (8 * (a s₀ / k) + 4) (Jint (a s₀ / k) x y) :=
      mul_nonneg (cgAlpha_pos hd (hFpos s₀ hs₀) (hHpos s₀ hs₀)).le
        (Lf1_lower hκ0 hy hyx hx2).2
    have hE : S₀ * Jint (a s₀ / k) x y
        ≤ S₀ * (Real.exp 4 * Jint (cgTheta d k a s₀ s₀) x y) :=
      mul_le_mul_of_nonneg_left hB hS₀
    show z s₀ x - z s₀ y ≤ cgBar d k S₀ a ζ F H s₀ s₀ x y
    unfold cgBar Bar
    rw [hC]
    linarith

/-- **The one-sided weighted gradient bound.** -/
theorem coldgrad_upper {d k s₀ s₁ S₀ : ℝ} (hd : 0 < d) (hk : 0 < k) (hdk : d ≤ k)
    (h01 : s₀ ≤ s₁) {a a' ζ ζ' A ε F F' H H' δ : ℝ → ℝ} {z zs zx zxx : ℝ → ℝ → ℝ}
    (hac : ContinuousOn a (Icc s₀ s₁)) (hζc : ContinuousOn ζ (Icc s₀ s₁))
    (hFc : ContinuousOn F (Icc s₀ s₁)) (hHc : ContinuousOn H (Icc s₀ s₁))
    (ha : ∀ s ∈ Ioo s₀ s₁, HasDerivAt a (a' s) s) (hζ : ∀ s ∈ Ioo s₀ s₁, HasDerivAt ζ (ζ' s) s)
    (hF : ∀ s ∈ Ioo s₀ s₁, HasDerivAt F (F' s) s) (hH : ∀ s ∈ Ioo s₀ s₁, HasDerivAt H (H' s) s)
    (ha4 : ∀ s ∈ Icc s₀ s₁, 4 * k ≤ a s) (ha2 : ∀ s ∈ Icc s₀ s₁, 2 ≤ a s)
    (hζ1 : ∀ s ∈ Icc s₀ s₁, 1 / 2 ≤ ζ s) (hζ2 : ∀ s ∈ Icc s₀ s₁, ζ s ≤ 2)
    (hFpos : ∀ s ∈ Icc s₀ s₁, 0 ≤ F s) (hHpos : ∀ s ∈ Icc s₀ s₁, 0 < H s)
    (hδ : ∀ s ∈ Ioo s₀ s₁, δ s ≤ d / 2)
    (hslow : ∀ s ∈ Ioo s₀ s₁, |A s - a s| + |ε s| + |a' s| + |ζ' s| ≤ δ s)
    (hF' : ∀ s ∈ Ioo s₀ s₁, |F' s| ≤ δ s * F s) (hH' : ∀ s ∈ Ioo s₀ s₁, |H' s| ≤ δ s * H s)
    (hsm : ∀ s ∈ Ioo s₀ s₁,
      (δ s * (1 + 4 * (a s / k)) + 2 * δ s / k + δ s * (1 + 2 / k + 2 * a s / k) + δ s)
        * (8 * (a s / k) + 4) + 8 * δ s / k ≤ d / 4)
    (hzc : ContinuousOn (fun p : ℝ × ℝ => z p.1 p.2)
      {p | p.1 ∈ Icc s₀ s₁ ∧ p.2 ∈ Icc 0 (ζ p.1)})
    (hzs : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Icc 0 (ζ s), HasDerivAt (fun t => z t x) (zs s x) s)
    (hzx : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ s), HasDerivAt (z s) (zx s x) x)
    (hzxx : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 (ζ s), HasDerivAt (zx s) (zxx s x) x)
    (hG : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 (ζ s),
      |zs s x - d * zxx s x + A s * (x * zx s x) - ε s * z s x|
        ≤ F s * Real.exp (a s / k * x ^ 2 / 2))
    (hz0 : ∀ s ∈ Ioo s₀ s₁, zx s 0 = 0) (hzζ : ∀ s ∈ Ioo s₀ s₁, zx s (ζ s) ≤ H s)
    (hS₀ : 0 ≤ S₀)
    (hinit : ∀ x ∈ Icc 0 (ζ s₀), zx s₀ x ≤ S₀ * Real.exp (a s₀ / k * x ^ 2 / 2)) :
    ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ s),
      zx s x ≤ (cgC d k S₀ a s₀ s + cgAlpha d k a ζ F H s * (8 * (a s / k) + 4))
        * Real.exp (a s / k * x ^ 2 / 2) := by
  intro s hs x hx
  have hs₀ : s₀ ∈ Icc s₀ s₁ := left_mem_Icc.mpr h01
  have ha0 : 0 < a s₀ := by linarith [ha2 s₀ hs₀]
  have hdiff := coldgrad_difference hd hk hdk h01 hac hζc hFc hHc ha hζ hF hH ha4 ha2 hζ1 hζ2
    hFpos hHpos hδ hslow hF' hH' hsm hzc hzs hzx hzxx hG hz0 hzζ hS₀ hinit s hs
  have hb := deriv_le_of_diff_le (z := z s) (zx := zx s) (c := cgC d k S₀ a s₀ s)
    (θ := cgTheta d k a s₀ s) (α := cgAlpha d k a ζ F H s) (L := 8 * (a s / k) + 4)
    (κ := a s / k) (by linarith [hζ1 s hs]) (hzx s hs) hdiff x hx
  have hθκ : cgTheta d k a s₀ s ≤ a s / k := by
    unfold cgTheta
    have h1 : 0 ≤ a s * cgG d k a s₀ s :=
      mul_nonneg (by linarith [ha2 s hs]) (cgG_nonneg hk ha0 s)
    linarith
  have hexp : Real.exp (cgTheta d k a s₀ s * x ^ 2 / 2) ≤ Real.exp (a s / k * x ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr
    have h2 : cgTheta d k a s₀ s * x ^ 2 ≤ a s / k * x ^ 2 :=
      mul_le_mul_of_nonneg_right hθκ (sq_nonneg x)
    linarith
  have hc : 0 ≤ cgC d k S₀ a s₀ s :=
    mul_nonneg hS₀ (logiL_pos (by positivity) (by positivity) _).le
  have h3 := mul_le_mul_of_nonneg_left hexp hc
  have e : (cgC d k S₀ a s₀ s + cgAlpha d k a ζ F H s * (8 * (a s / k) + 4))
      * Real.exp (a s / k * x ^ 2 / 2)
      = cgC d k S₀ a s₀ s * Real.exp (a s / k * x ^ 2 / 2)
        + cgAlpha d k a ζ F H s * ((8 * (a s / k) + 4) * Real.exp (a s / k * x ^ 2 / 2)) := by
    ring
  rw [e]
  linarith


set_option maxHeartbeats 1600000 in
/-- **The weighted supremum gradient estimate with an explicit slow rate** `δ`.  The scalar field
solves `z_s = d z_xx − A x z_x + ε z + G` on `0 < x < ζ(s)`, with `z_x(s,0) = 0` and
`|z_x(s,ζ(s))| ≤ H(s)`; the forcing is only bounded in the weighted supremum norm. -/
theorem coldgrad_sup_core {d k s₀ s₁ S₀ : ℝ} (hd : 0 < d) (hk : 0 < k) (hdk : d ≤ k)
    (h01 : s₀ ≤ s₁) {a a' ζ ζ' A ε F F' H H' δ : ℝ → ℝ} {z zs zx zxx G : ℝ → ℝ → ℝ}
    (hac : ContinuousOn a (Icc s₀ s₁)) (hζc : ContinuousOn ζ (Icc s₀ s₁))
    (hFc : ContinuousOn F (Icc s₀ s₁)) (hHc : ContinuousOn H (Icc s₀ s₁))
    (ha : ∀ s ∈ Ioo s₀ s₁, HasDerivAt a (a' s) s) (hζ : ∀ s ∈ Ioo s₀ s₁, HasDerivAt ζ (ζ' s) s)
    (hF : ∀ s ∈ Ioo s₀ s₁, HasDerivAt F (F' s) s) (hH : ∀ s ∈ Ioo s₀ s₁, HasDerivAt H (H' s) s)
    (ha4 : ∀ s ∈ Icc s₀ s₁, 4 * k ≤ a s) (ha2 : ∀ s ∈ Icc s₀ s₁, 2 ≤ a s)
    (hζ1 : ∀ s ∈ Icc s₀ s₁, 1 / 2 ≤ ζ s) (hζ2 : ∀ s ∈ Icc s₀ s₁, ζ s ≤ 2)
    (hFpos : ∀ s ∈ Icc s₀ s₁, 0 ≤ F s) (hHpos : ∀ s ∈ Icc s₀ s₁, 0 < H s)
    (hδ : ∀ s ∈ Ioo s₀ s₁, δ s ≤ d / 2)
    (hslow : ∀ s ∈ Ioo s₀ s₁, |A s - a s| + |ε s| + |a' s| + |ζ' s| ≤ δ s)
    (hF' : ∀ s ∈ Ioo s₀ s₁, |F' s| ≤ δ s * F s) (hH' : ∀ s ∈ Ioo s₀ s₁, |H' s| ≤ δ s * H s)
    (hsm : ∀ s ∈ Ioo s₀ s₁,
      (δ s * (1 + 4 * (a s / k)) + 2 * δ s / k + δ s * (1 + 2 / k + 2 * a s / k) + δ s)
        * (8 * (a s / k) + 4) + 8 * δ s / k ≤ d / 4)
    (hzc : ContinuousOn (fun p : ℝ × ℝ => z p.1 p.2)
      {p | p.1 ∈ Icc s₀ s₁ ∧ p.2 ∈ Icc 0 (ζ p.1)})
    (hzs : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Icc 0 (ζ s), HasDerivAt (fun t => z t x) (zs s x) s)
    (hzx : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ s), HasDerivAt (z s) (zx s x) x)
    (hzxx : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 (ζ s), HasDerivAt (zx s) (zxx s x) x)
    (heq : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 (ζ s),
      zs s x = d * zxx s x - A s * (x * zx s x) + ε s * z s x + G s x)
    (hz0 : ∀ s ∈ Ioo s₀ s₁, zx s 0 = 0) (hzζ : ∀ s ∈ Ioo s₀ s₁, |zx s (ζ s)| ≤ H s)
    (hG : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 (ζ s),
      Real.exp (-(a s * x ^ 2 / (2 * k))) * |G s x| ≤ F s)
    (hinit : ∀ x ∈ Icc 0 (ζ s₀), Real.exp (-(a s₀ * x ^ 2 / (2 * k))) * |zx s₀ x| ≤ S₀) :
    ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ s),
      Real.exp (-(a s * x ^ 2 / (2 * k))) * |zx s x|
        ≤ (8 * a s / k + 4) * (2 / d * F s + H s * Real.exp (-(a s * ζ s ^ 2 / (2 * k))))
          + Real.exp 4 * (a s₀ / (2 * k))
            * Real.exp (-(d / (4 * k) * ∫ σ in s₀..s, a σ)) * S₀ := by
  have hs₀ : s₀ ∈ Icc s₀ s₁ := left_mem_Icc.mpr h01
  have ha0 : 0 < a s₀ := by linarith [ha2 s₀ hs₀]
  have hw : ∀ b x : ℝ, b * x ^ 2 / (2 * k) = b / k * x ^ 2 / 2 := fun b x => by ring
  have hS₀ : 0 ≤ S₀ := by
    have h := hinit 0 ⟨le_rfl, by linarith [hζ1 s₀ hs₀]⟩
    exact le_trans (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) h
  have hunw : ∀ b x v B : ℝ, Real.exp (-(b * x ^ 2 / (2 * k))) * |v| ≤ B →
      |v| ≤ B * Real.exp (b / k * x ^ 2 / 2) := by
    intro b x v B h
    have h1 := mul_le_mul_of_nonneg_right h (Real.exp_pos (b / k * x ^ 2 / 2)).le
    have h2 : Real.exp (-(b * x ^ 2 / (2 * k))) * |v| * Real.exp (b / k * x ^ 2 / 2) = |v| := by
      rw [hw b x, mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith
  have hGabs : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 (ζ s),
      |zs s x - d * zxx s x + A s * (x * zx s x) - ε s * z s x|
        ≤ F s * Real.exp (a s / k * x ^ 2 / 2) := by
    intro s hs x hx
    have e : zs s x - d * zxx s x + A s * (x * zx s x) - ε s * z s x = G s x := by
      rw [heq s hs x hx]; ring
    rw [e]
    exact hunw _ _ _ _ (hG s hs x hx)
  have hup := coldgrad_upper hd hk hdk h01 hac hζc hFc hHc ha hζ hF hH ha4 ha2 hζ1 hζ2 hFpos
    hHpos hδ hslow hF' hH' hsm hzc hzs hzx hzxx hGabs hz0
    (fun s hs => (le_abs_self _).trans (hzζ s hs)) hS₀
    (fun x hx => (le_abs_self _).trans (hunw _ _ _ _ (hinit x hx)))
  have hlo := coldgrad_upper (z := fun s x => -z s x) (zs := fun s x => -zs s x)
    (zx := fun s x => -zx s x) (zxx := fun s x => -zxx s x)
    hd hk hdk h01 hac hζc hFc hHc ha hζ hF hH ha4 ha2 hζ1 hζ2 hFpos hHpos
    hδ hslow hF' hH' hsm hzc.neg (fun s hs x hx => (hzs s hs x hx).neg)
    (fun s hs x hx => (hzx s hs x hx).neg) (fun s hs x hx => (hzxx s hs x hx).neg)
    (fun s hs x hx => by
      have e : -zs s x - d * -zxx s x + A s * (x * -zx s x) - ε s * -z s x
          = -(zs s x - d * zxx s x + A s * (x * zx s x) - ε s * z s x) := by ring
      rw [e, abs_neg]
      exact hGabs s hs x hx)
    (fun s hs => by
      show -zx s 0 = 0
      rw [hz0 s hs, neg_zero])
    (fun s hs => (neg_le_abs _).trans (hzζ s hs)) hS₀
    (fun x hx => (neg_le_abs _).trans (hunw _ _ _ _ (hinit x hx)))
  intro s hs x hx
  have h1 := hup s hs x hx
  have h2 : -zx s x ≤ (cgC d k S₀ a s₀ s + cgAlpha d k a ζ F H s * (8 * (a s / k) + 4))
      * Real.exp (a s / k * x ^ 2 / 2) := hlo s hs x hx
  have habs : |zx s x| ≤ (cgC d k S₀ a s₀ s + cgAlpha d k a ζ F H s * (8 * (a s / k) + 4))
      * Real.exp (a s / k * x ^ 2 / 2) := abs_le.mpr ⟨by linarith, h1⟩
  have h3 : Real.exp (-(a s * x ^ 2 / (2 * k))) * |zx s x|
      ≤ cgC d k S₀ a s₀ s + cgAlpha d k a ζ F H s * (8 * (a s / k) + 4) := by
    have h4 := mul_le_mul_of_nonneg_left habs (Real.exp_pos (-(a s * x ^ 2 / (2 * k)))).le
    have h5 : Real.exp (-(a s * x ^ 2 / (2 * k)))
        * ((cgC d k S₀ a s₀ s + cgAlpha d k a ζ F H s * (8 * (a s / k) + 4))
          * Real.exp (a s / k * x ^ 2 / 2))
        = cgC d k S₀ a s₀ s + cgAlpha d k a ζ F H s * (8 * (a s / k) + 4) := by
      rw [hw (a s) x, mul_comm, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        mul_one]
    linarith
  have h6 : cgC d k S₀ a s₀ s
      ≤ Real.exp 4 * (a s₀ / (2 * k))
        * Real.exp (-(d / (4 * k) * ∫ σ in s₀..s, a σ)) * S₀ := by
    have hL := logiL_le (g₀ := 1 / a s₀) (gi := 1 / (4 * k)) (r := d / (4 * k))
      (by positivity) (by positivity)
      (one_div_le_one_div_of_le (by positivity) (ha4 s₀ hs₀)) (rateInt a s₀ s)
    have e : 2 * (1 / (4 * k)) / (1 / a s₀) = a s₀ / (2 * k) := by
      field_simp
      ring
    rw [e] at hL
    have h7 := mul_le_mul_of_nonneg_left hL hS₀
    show S₀ * logiL (1 / a s₀) (1 / (4 * k)) (d / (4 * k)) (rateInt a s₀ s)
      ≤ Real.exp 4 * (a s₀ / (2 * k)) * Real.exp (-(d / (4 * k) * rateInt a s₀ s)) * S₀
    linarith
  have h7 : cgAlpha d k a ζ F H s * (8 * (a s / k) + 4)
      = (8 * a s / k + 4)
        * (2 / d * F s + H s * Real.exp (-(a s * ζ s ^ 2 / (2 * k)))) := by
    unfold cgAlpha
    rw [hw (a s) (ζ s)]
    ring
  linarith

/-- Smallness of the slow rate from exponential decay. -/
lemma small_of_decay {d k a δ : ℝ} (hk : 0 < k) (ha : 1 ≤ a) (hδ : 0 ≤ δ)
    (h : δ * a ^ 2 ≤ d / (4 * ((3 + 10 / k) * (8 / k + 4) + 8 / k))) :
    (δ * (1 + 4 * (a / k)) + 2 * δ / k + δ * (1 + 2 / k + 2 * a / k) + δ) * (8 * (a / k) + 4)
      + 8 * δ / k ≤ d / 4 := by
  have hCpos : 0 < (3 + 10 / k) * (8 / k + 4) + 8 / k := by positivity
  have h1 : δ * a ^ 2 * ((3 + 10 / k) * (8 / k + 4) + 8 / k) ≤ d / 4 := by
    have h2 := mul_le_mul_of_nonneg_right h hCpos.le
    have e : d / (4 * ((3 + 10 / k) * (8 / k + 4) + 8 / k))
        * ((3 + 10 / k) * (8 / k + 4) + 8 / k) = d / 4 := by
      field_simp
    linarith
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / k := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have e1 : (δ * (1 + 4 * (a / k)) + 2 * δ / k + δ * (1 + 2 / k + 2 * a / k) + δ)
      * (8 * (a / k) + 4) + 8 * δ / k
      = δ * ((3 + 4 * u + 6 * a * u) * (8 * (a * u) + 4)) + 8 * δ * u := by
    rw [hu]; ring
  have e2 : δ * a ^ 2 * ((3 + 10 / k) * (8 / k + 4) + 8 / k)
      = δ * (a * (3 + 10 * u) * (a * (8 * u + 4))) + δ * a ^ 2 * (8 * u) := by
    rw [hu]; ring
  rw [e1]
  rw [e2] at h1
  have ha0 : 0 ≤ a := by linarith
  have hA : 3 + 4 * u + 6 * a * u ≤ a * (3 + 10 * u) := by nlinarith
  have hB : 8 * (a * u) + 4 ≤ a * (8 * u + 4) := by nlinarith
  have hAB : (3 + 4 * u + 6 * a * u) * (8 * (a * u) + 4)
      ≤ a * (3 + 10 * u) * (a * (8 * u + 4)) :=
    mul_le_mul hA hB (by positivity) (by positivity)
  have hD := mul_le_mul_of_nonneg_left hAB hδ
  have hC : 8 * δ * u ≤ δ * a ^ 2 * (8 * u) := by
    have h3 : (1 : ℝ) ≤ a ^ 2 := by nlinarith
    have h4 : 0 ≤ δ * (8 * u) := by positivity
    nlinarith
  linarith

set_option maxHeartbeats 1600000 in
/-- **Theorem `coldgradv5:theorem`, weighted supremum conclusion (`r = ∞`).**
For `0 < d ≤ k`, `γ > 0` and any `M` there are `a₀`, a constant `C` (so that
`N(a) = C(1 + a)` is the polynomial of the statement) and a rate `c > 0` such that the
weighted gradient bound holds along every trajectory with `a ≥ a₀`, `1/2 ≤ ζ ≤ 2` and the
slow-variation hypotheses with the rate `a^M e^{-γ a}`.  No spatial derivative of `G` and no
time derivative of `A` is used; `A`, `ε` need not even be continuous. -/
theorem coldgradv5_sup {d k γ M : ℝ} (hd : 0 < d) (hdk : d ≤ k) (hγ : 0 < γ) :
    ∃ a₀ C c : ℝ, 0 < a₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ {s₀ s₁ S₀ : ℝ} {a a' ζ ζ' A ε F F' H H' : ℝ → ℝ} {z zs zx zxx G : ℝ → ℝ → ℝ},
        s₀ ≤ s₁ →
        ContinuousOn a (Icc s₀ s₁) → ContinuousOn ζ (Icc s₀ s₁) →
        ContinuousOn F (Icc s₀ s₁) → ContinuousOn H (Icc s₀ s₁) →
        (∀ s ∈ Ioo s₀ s₁, HasDerivAt a (a' s) s) → (∀ s ∈ Ioo s₀ s₁, HasDerivAt ζ (ζ' s) s) →
        (∀ s ∈ Ioo s₀ s₁, HasDerivAt F (F' s) s) → (∀ s ∈ Ioo s₀ s₁, HasDerivAt H (H' s) s) →
        (∀ s ∈ Icc s₀ s₁, a₀ ≤ a s) → (∀ s ∈ Icc s₀ s₁, 1 / 2 ≤ ζ s ∧ ζ s ≤ 2) →
        (∀ s ∈ Icc s₀ s₁, 0 < F s ∧ 0 < H s) →
        (∀ s ∈ Ioo s₀ s₁,
          |A s - a s| + |ε s| + |a' s| + |ζ' s| ≤ a s ^ M * Real.exp (-γ * a s)) →
        (∀ s ∈ Ioo s₀ s₁, |H' s / H s| + |F' s / F s| ≤ a s ^ M * Real.exp (-γ * a s)) →
        ContinuousOn (fun p : ℝ × ℝ => z p.1 p.2)
          {p | p.1 ∈ Icc s₀ s₁ ∧ p.2 ∈ Icc 0 (ζ p.1)} →
        (∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Icc 0 (ζ s), HasDerivAt (fun t => z t x) (zs s x) s) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ s), HasDerivAt (z s) (zx s x) x) →
        (∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 (ζ s), HasDerivAt (zx s) (zxx s x) x) →
        (∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 (ζ s),
          zs s x = d * zxx s x - A s * (x * zx s x) + ε s * z s x + G s x) →
        (∀ s ∈ Ioo s₀ s₁, zx s 0 = 0) → (∀ s ∈ Ioo s₀ s₁, |zx s (ζ s)| ≤ H s) →
        (∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 (ζ s),
          Real.exp (-(a s * x ^ 2 / (2 * k))) * |G s x| ≤ F s) →
        (∀ x ∈ Icc 0 (ζ s₀), Real.exp (-(a s₀ * x ^ 2 / (2 * k))) * |zx s₀ x| ≤ S₀) →
        ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ s),
          Real.exp (-(a s * x ^ 2 / (2 * k))) * |zx s x|
            ≤ C * (1 + a s) * (F s + H s * Real.exp (-(a s * ζ s ^ 2 / (2 * k))))
              + C * (1 + a s₀) * Real.exp (-(c * ∫ σ in s₀..s, a σ)) * S₀ := by
  have hk : 0 < k := hd.trans_le hdk
  have hC₁pos : 0 < (3 + 10 / k) * (8 / k + 4) + 8 / k := by positivity
  have hev1 : ∀ᶠ x : ℝ in atTop, x ^ M * Real.exp (-γ * x) ≤ d / 2 :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero M γ hγ).eventually
      (Iic_mem_nhds (by positivity))
  have hev2 : ∀ᶠ x : ℝ in atTop, x ^ (M + 2) * Real.exp (-γ * x)
      ≤ d / (4 * ((3 + 10 / k) * (8 / k + 4) + 8 / k)) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (M + 2) γ hγ).eventually
      (Iic_mem_nhds (by positivity))
  obtain ⟨a₁, ha₁⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  refine ⟨max a₁ (max (4 * k) 2), (8 / k + 4) * (2 / d + 1) + Real.exp 4 / (2 * k),
    d / (4 * k), lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans (le_max_right _ _)),
    by positivity, by positivity, ?_⟩
  intro s₀ s₁ S₀ a a' ζ ζ' A ε F F' H H' z zs zx zxx G h01 hac hζc hFc hHc ha hζ hF hH haa hζb
    hFH hslow hlog hzc hzs hzx hzxx heq hz0 hzζ hG hinit
  have ha4 : ∀ s ∈ Icc s₀ s₁, 4 * k ≤ a s := fun s hs =>
    ((le_max_left _ _).trans (le_max_right _ _)).trans (haa s hs)
  have ha2 : ∀ s ∈ Icc s₀ s₁, 2 ≤ a s := fun s hs =>
    ((le_max_right _ _).trans (le_max_right _ _)).trans (haa s hs)
  have hbig : ∀ s ∈ Icc s₀ s₁, a s ^ M * Real.exp (-γ * a s) ≤ d / 2
      ∧ a s ^ (M + 2) * Real.exp (-γ * a s)
        ≤ d / (4 * ((3 + 10 / k) * (8 / k + 4) + 8 / k)) :=
    fun s hs => ha₁ (a s) ((le_max_left _ _).trans (haa s hs))
  have hδ0 : ∀ s ∈ Icc s₀ s₁, 0 ≤ a s ^ M * Real.exp (-γ * a s) := fun s hs =>
    mul_nonneg (Real.rpow_nonneg (by linarith [ha2 s hs]) M) (Real.exp_pos _).le
  have hF' : ∀ s ∈ Ioo s₀ s₁, |F' s| ≤ a s ^ M * Real.exp (-γ * a s) * F s := by
    intro s hs
    have hFp := (hFH s (Ioo_subset_Icc_self hs)).1
    have h1 := hlog s hs
    have h2 := abs_nonneg (H' s / H s)
    have h3 : |F' s / F s| ≤ a s ^ M * Real.exp (-γ * a s) := by linarith
    rw [abs_div, abs_of_pos hFp, div_le_iff₀ hFp] at h3
    exact h3
  have hH' : ∀ s ∈ Ioo s₀ s₁, |H' s| ≤ a s ^ M * Real.exp (-γ * a s) * H s := by
    intro s hs
    have hHp := (hFH s (Ioo_subset_Icc_self hs)).2
    have h1 := hlog s hs
    have h2 := abs_nonneg (F' s / F s)
    have h3 : |H' s / H s| ≤ a s ^ M * Real.exp (-γ * a s) := by linarith
    rw [abs_div, abs_of_pos hHp, div_le_iff₀ hHp] at h3
    exact h3
  have hsm : ∀ s ∈ Ioo s₀ s₁,
      (a s ^ M * Real.exp (-γ * a s) * (1 + 4 * (a s / k))
          + 2 * (a s ^ M * Real.exp (-γ * a s)) / k
          + a s ^ M * Real.exp (-γ * a s) * (1 + 2 / k + 2 * a s / k)
          + a s ^ M * Real.exp (-γ * a s))
        * (8 * (a s / k) + 4) + 8 * (a s ^ M * Real.exp (-γ * a s)) / k ≤ d / 4 := by
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have hap : 0 < a s := by linarith [ha2 s hs']
    refine small_of_decay hk (by linarith [ha2 s hs']) (hδ0 s hs') ?_
    have h1 := (hbig s hs').2
    have e : a s ^ (M + 2) = a s ^ M * a s ^ 2 := by
      rw [Real.rpow_add hap, Real.rpow_two]
    rw [e] at h1
    have e2 : a s ^ M * Real.exp (-γ * a s) * a s ^ 2
        = a s ^ M * a s ^ 2 * Real.exp (-γ * a s) := by ring
    rw [e2]
    exact h1
  have hcore := coldgrad_sup_core (δ := fun s => a s ^ M * Real.exp (-γ * a s)) hd hk hdk h01
    hac hζc hFc hHc ha hζ hF hH ha4 ha2 (fun s hs => (hζb s hs).1) (fun s hs => (hζb s hs).2)
    (fun s hs => (hFH s hs).1.le) (fun s hs => (hFH s hs).2)
    (fun s hs => (hbig s (Ioo_subset_Icc_self hs)).1) hslow hF' hH' hsm hzc hzs hzx hzxx heq
    hz0 hzζ hG hinit
  intro s hs x hx
  have h := hcore s hs x hx
  have hs₀ : s₀ ∈ Icc s₀ s₁ := left_mem_Icc.mpr h01
  have hS₀ : 0 ≤ S₀ := by
    have h := hinit 0 ⟨le_rfl, by linarith [(hζb s₀ hs₀).1]⟩
    exact le_trans (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) h
  have hap : 0 ≤ a s := by linarith [ha2 s hs]
  have hap0 : 0 ≤ a s₀ := by linarith [ha2 s₀ hs₀]
  have hP : 0 ≤ F s := (hFH s hs).1.le
  have hQ : 0 ≤ H s * Real.exp (-(a s * ζ s ^ 2 / (2 * k))) :=
    mul_nonneg (hFH s hs).2.le (Real.exp_pos _).le
  have hT1 : (8 * a s / k + 4)
        * (2 / d * F s + H s * Real.exp (-(a s * ζ s ^ 2 / (2 * k))))
      ≤ ((8 / k + 4) * (2 / d + 1) + Real.exp 4 / (2 * k)) * (1 + a s)
        * (F s + H s * Real.exp (-(a s * ζ s ^ 2 / (2 * k)))) := by
    have i1 : 8 * a s / k + 4 ≤ (8 / k + 4) * (1 + a s) := by
      have e : (8 / k + 4) * (1 + a s) = 8 * a s / k + 4 + (8 / k + 4 * a s) := by ring
      have : 0 ≤ 8 / k + 4 * a s := by positivity
      linarith
    have i2 : 2 / d * F s + H s * Real.exp (-(a s * ζ s ^ 2 / (2 * k)))
        ≤ (2 / d + 1) * (F s + H s * Real.exp (-(a s * ζ s ^ 2 / (2 * k)))) := by
      have : 0 ≤ 2 / d * (H s * Real.exp (-(a s * ζ s ^ 2 / (2 * k)))) := by positivity
      nlinarith
    have i3 := mul_le_mul i1 i2 (by positivity) (by positivity)
    have i4 : 0 ≤ Real.exp 4 / (2 * k) * (1 + a s)
        * (F s + H s * Real.exp (-(a s * ζ s ^ 2 / (2 * k)))) := by positivity
    nlinarith
  have hT2 : Real.exp 4 * (a s₀ / (2 * k))
        * Real.exp (-(d / (4 * k) * ∫ σ in s₀..s, a σ)) * S₀
      ≤ ((8 / k + 4) * (2 / d + 1) + Real.exp 4 / (2 * k)) * (1 + a s₀)
        * Real.exp (-(d / (4 * k) * ∫ σ in s₀..s, a σ)) * S₀ := by
    have j1 : Real.exp 4 * (a s₀ / (2 * k))
        ≤ ((8 / k + 4) * (2 / d + 1) + Real.exp 4 / (2 * k)) * (1 + a s₀) := by
      have e : ((8 / k + 4) * (2 / d + 1) + Real.exp 4 / (2 * k)) * (1 + a s₀)
          = Real.exp 4 * (a s₀ / (2 * k))
            + ((8 / k + 4) * (2 / d + 1) * (1 + a s₀) + Real.exp 4 / (2 * k)) := by ring
      have : 0 ≤ (8 / k + 4) * (2 / d + 1) * (1 + a s₀) + Real.exp 4 / (2 * k) := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right j1 (Real.exp_pos _).le) hS₀
  linarith

end Coupling

end ThermoBlowup
