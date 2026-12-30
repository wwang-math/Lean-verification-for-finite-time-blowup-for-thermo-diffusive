/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Parabolic comparison principles on moving domains

The paper uses "the parabolic comparison principle" many times: on finite intervals, on moving
intervals, on moving half-lines, in physical and in chart variables, with drift terms
`a x ∂ₓ` and with Lipschitz reactions. Its proof on unbounded domains is sketched in
Corollary `hotflatv5:comparison`: subtract `ε e^{C(τ - τ₀)}(1 + X²)` from the difference, choose
`C` above the Lipschitz constant, use a distant endpoint and let `ε ↓ 0`.

This file proves that principle in one general form and specializes it.

* `comparison_region`: for a region `Ω ⊆ [t₀, t₁] × ℝ` whose bounded parts are compact, a
  function `u` that is bounded above, satisfies
  `u_t - d u_xx + b u_x ≤ L u` (with `0 ≤ d ≤ D`, `|b| ≤ B(1 + |x|)`) where it is positive, and
  is positive only at parabolic-interior points, is `≤ 0` on `Ω`.
* `comparison_halfline`, `comparison_interval`, `comparison_line`: moving half-lines
  `ℓ(t) ≤ x`, moving intervals `ℓ(t) ≤ x ≤ r(t)` and the whole line.
* `semilinear_comparison_halfline`, `semilinear_comparison_interval`: sub- and supersolutions of
  `w_t - d w_xx + b w_x = f(t, x, w)` with `f` one-sided Lipschitz on the relevant values.
* `expPow_lipschitz`: `e^{T^ρ}` is Lipschitz on `[-M, M]`.
* `temperature_comparison_halfline`: the temperature of a classical solution lies below every
  bounded supersolution of `T_τ = T_XX + F e^{T^ρ}` on a moving half-line that dominates it
  initially and at the moving endpoint (Corollary `hotflatv5:comparison`).
* `fuel_comparison_halfline`: the same for the fuel equation `F_τ = νF_XX - F e^{T^ρ}`.
-/
import ThermoBlowup.MaxPrinciple
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set Filter Topology

namespace ThermoBlowup

/-! ### One-variable facts at a maximum -/

/-- At a local maximum (of a function continuous there) the second derivative is `≤ 0`. -/
lemma deriv_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {x₀ : ℝ} (hmax : IsLocalMax f x₀)
    (hc : ContinuousAt f x₀) : deriv (deriv f) x₀ ≤ 0 := by
  have h := deriv_deriv_nonneg_of_isLocalMin (f := fun y => -f y) hmax.neg hc.neg
  have e1 : deriv (fun y => -f y) = fun y => -deriv f y := by
    funext y
    simp
  rw [e1] at h
  have e2 : deriv (fun y => -deriv f y) x₀ = -deriv (deriv f) x₀ := by simp
  linarith

/-- If `g` attains at `t₀` its maximum over `(a, t₀]` and `g'(t₀)` exists, then `g'(t₀) ≥ 0`. -/
lemma hasDerivAt_nonneg_of_left_max {g : ℝ → ℝ} {g' a t₀ : ℝ} (hg : HasDerivAt g g' t₀)
    (ha : a < t₀) (hmax : ∀ t ∈ Ioc a t₀, g t ≤ g t₀) : 0 ≤ g' := by
  have h1 : Tendsto (slope g t₀) (𝓝[<] t₀) (𝓝 g') :=
    (hasDerivAt_iff_tendsto_slope.mp hg).mono_left
      (nhdsWithin_mono _ fun t ht => ne_of_lt ht)
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with t ht
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith [hmax t ⟨ht.1, ht.2.le⟩]) (by linarith [ht.2])

/-! ### The auxiliary function and the contradiction at an interior maximum -/

/-- The auxiliary function of the comparison argument,
`V(s, y) = e^{-L(s - t₀)} u(s, y) - ε e^{C(s - t₀)} (1 + y²)`. -/
noncomputable def cmpAux (L C t₀ ε : ℝ) (u : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  Real.exp (-L * (s - t₀)) * u s y - ε * (Real.exp (C * (s - t₀)) * (1 + y ^ 2))

/-- `|b x| ≤ (3/2) B (1 + x²)` when `|b| ≤ B(1 + |x|)`. -/
lemma drift_times_x_bound {b B x : ℝ} (hb : |b| ≤ B * (1 + |x|)) :
    -(3 / 2 * B * (1 + x ^ 2)) ≤ b * x := by
  have hB : 0 ≤ B := by
    have h1 : 0 < 1 + |x| := by positivity
    have h2 : 0 ≤ B * (1 + |x|) := le_trans (abs_nonneg b) hb
    exact nonneg_of_mul_nonneg_left h2 h1
  have h1 : |b * x| ≤ B * (1 + |x|) * |x| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg x)
  have h2 : B * (1 + |x|) * |x| ≤ 3 / 2 * B * (1 + x ^ 2) := by
    have hx : |x| ≤ (1 + x ^ 2) / 2 := by
      nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    have : (1 + |x|) * |x| ≤ 3 / 2 * (1 + x ^ 2) := by
      nlinarith [sq_abs x]
    nlinarith
  have := neg_abs_le (b * x)
  linarith

/-- **The contradiction at an interior positive maximum.** If `V = cmpAux L C t₀ ε u` has, at
`(t, x)`, a positive local maximum in `x` and a maximum over `(a, t]` in time, then the
differential inequality `u_t - d u_xx + b u_x ≤ L u` fails at `(t, x)` as soon as
`C > 2D + 3B`. -/
lemma cmp_core {L C t₀ ε D B d b : ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hε : 0 < ε) (hC : 2 * D + 3 * B < C) (hd : 0 ≤ d) (hdD : d ≤ D)
    (hb : |b| ≤ B * (1 + |x|))
    (hU : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (u t) y)
    (hu2 : DifferentiableAt ℝ (deriv (u t)) x)
    (hut : DifferentiableAt ℝ (fun s => u s x) t)
    (hspace : ∀ᶠ y in 𝓝 x, cmpAux L C t₀ ε u t y ≤ cmpAux L C t₀ ε u t x)
    (htime : ∃ a < t, ∀ s ∈ Ioc a t, cmpAux L C t₀ ε u s x ≤ cmpAux L C t₀ ε u t x)
    (hpde : deriv (fun s => u s x) t - d * deriv (deriv (u t)) x + b * deriv (u t) x
      ≤ L * u t x) : False := by
  set E := Real.exp (-L * (t - t₀)) with hE
  set G := Real.exp (C * (t - t₀)) with hG
  have hEpos : 0 < E := Real.exp_pos _
  have hGpos : 0 < G := Real.exp_pos _
  -- spatial derivatives of `V(t, ·)`
  have hdv : ∀ᶠ y in 𝓝 x, HasDerivAt (cmpAux L C t₀ ε u t)
      (E * deriv (u t) y - ε * (G * (2 * y))) y := by
    filter_upwards [hU] with y hy
    have h1 := hy.hasDerivAt.const_mul E
    have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    have h2 : HasDerivAt (fun y : ℝ => ε * (G * (1 + y ^ 2))) (ε * (G * (2 * y))) y :=
      ((hp.const_add 1).const_mul G).const_mul ε
    exact h1.sub h2
  have hderiv_eq : deriv (cmpAux L C t₀ ε u t) =ᶠ[𝓝 x]
      fun y => E * deriv (u t) y - ε * (G * (2 * y)) :=
    hdv.mono fun y hy => hy.deriv
  have hmax : IsLocalMax (cmpAux L C t₀ ε u t) x := hspace
  have hfirst : E * deriv (u t) x - ε * (G * (2 * x)) = 0 := by
    rw [← hderiv_eq.eq_of_nhds]
    exact hmax.deriv_eq_zero
  have hv2 : deriv (deriv (cmpAux L C t₀ ε u t)) x = E * deriv (deriv (u t)) x - 2 * ε * G := by
    rw [hderiv_eq.deriv_eq]
    have h1 := hu2.hasDerivAt.const_mul E
    have h2 : HasDerivAt (fun y : ℝ => ε * (G * (2 * y))) (2 * ε * G) x := by
      have h := (((hasDerivAt_id' x).const_mul 2).const_mul G).const_mul ε
      convert h using 1
      ring
    exact (h1.sub h2).deriv
  have hcont : ContinuousAt (cmpAux L C t₀ ε u t) x := hdv.self_of_nhds.continuousAt
  have hsecond : E * deriv (deriv (u t)) x - 2 * ε * G ≤ 0 := by
    rw [← hv2]
    exact deriv_deriv_nonpos_of_isLocalMax hmax hcont
  -- the time derivative of `V(·, x)`
  have hvt : HasDerivAt (fun s => cmpAux L C t₀ ε u s x)
      (-L * E * u t x + E * deriv (fun s => u s x) t - ε * (C * G * (1 + x ^ 2))) t := by
    have he : HasDerivAt (fun s => Real.exp (-L * (s - t₀))) (E * (-L)) t := by
      have h := HasDerivAt.exp (((hasDerivAt_id' t).sub_const t₀).const_mul (-L))
      convert h using 1
      simp [hE]
    have hg : HasDerivAt (fun s => Real.exp (C * (s - t₀))) (G * C) t := by
      have h := HasDerivAt.exp (((hasDerivAt_id' t).sub_const t₀).const_mul C)
      convert h using 1
      simp [hG]
    have h1 := he.mul hut.hasDerivAt
    have h2 := (hg.mul_const (1 + x ^ 2)).const_mul ε
    have h3 := h1.sub h2
    unfold cmpAux
    convert h3 using 1
    ring
  have htime' : 0 ≤ -L * E * u t x + E * deriv (fun s => u s x) t
      - ε * (C * G * (1 + x ^ 2)) := by
    obtain ⟨a, ha, hamax⟩ := htime
    exact hasDerivAt_nonneg_of_left_max hvt ha hamax
  -- combine
  have hP : E * (deriv (fun s => u s x) t - d * deriv (deriv (u t)) x + b * deriv (u t) x)
      ≤ E * (L * u t x) := mul_le_mul_of_nonneg_left hpde hEpos.le
  have hS : d * (E * deriv (deriv (u t)) x) ≤ d * (2 * ε * G) :=
    mul_le_mul_of_nonneg_left (by linarith) hd
  have hD : d * (2 * ε * G) ≤ D * (2 * ε * G * (1 + x ^ 2)) := by
    have h1 : d * (2 * ε * G) ≤ D * (2 * ε * G) :=
      mul_le_mul_of_nonneg_right hdD (by positivity)
    have h2 : D * (2 * ε * G) ≤ D * (2 * ε * G * (1 + x ^ 2)) := by
      have hD0 : 0 ≤ D := le_trans hd hdD
      apply mul_le_mul_of_nonneg_left _ hD0
      have : 0 ≤ 2 * ε * G * x ^ 2 := by positivity
      nlinarith
    linarith
  have hbx := drift_times_x_bound hb
  have hF : b * (E * deriv (u t) x) = (2 * ε * G) * (b * x) := by
    have : E * deriv (u t) x = ε * (G * (2 * x)) := by linarith
    rw [this]; ring
  have hFb : (2 * ε * G) * (-(3 / 2 * B * (1 + x ^ 2))) ≤ (2 * ε * G) * (b * x) :=
    mul_le_mul_of_nonneg_left hbx (by positivity)
  have hkey : 0 < ε * G * (1 + x ^ 2) * (C - 2 * D - 3 * B) := by
    have : 0 < C - 2 * D - 3 * B := by linarith
    positivity
  have hexp : E * (deriv (fun s => u s x) t - d * deriv (deriv (u t)) x + b * deriv (u t) x)
      = E * deriv (fun s => u s x) t - d * (E * deriv (deriv (u t)) x)
        + b * (E * deriv (u t) x) := by ring
  rw [hexp, hF] at hP
  nlinarith

/-! ### The comparison principle on a general region -/

/-- **Parabolic comparison principle on a general region.**

Setting:
* `Ω ⊆ [t₀, t₁] × ℝ`, and `Ω ∩ {|x| ≤ R}` is compact for every `R`.
* `u` is continuous on `Ω` and bounded above there.
* Every point of `Ω` at which `u > 0` is a parabolic-interior point. That is, it has `t > t₀`,
  the nearby points of its time slice lie in `Ω`, and so do the points `(s, x)` for `s` in some
  `(a, t]`. At such a point `u` is differentiable in `t`, twice differentiable in `x`, and
  `u_t - d u_xx + b u_x ≤ L u` holds with `0 ≤ d ≤ D` and `|b| ≤ B(1 + |x|)`.

Conclusion: `u ≤ 0` on `Ω`. The boundary and initial data enter only through the requirement
that `u > 0` happens only at interior points. -/
theorem comparison_region {t₀ t₁ L D B : ℝ} {Ω : Set (ℝ × ℝ)} {u : ℝ → ℝ → ℝ}
    (hΩt : ∀ p ∈ Ω, p.1 ∈ Icc t₀ t₁)
    (hΩc : ∀ R, IsCompact (Ω ∩ {p | |p.2| ≤ R}))
    (hcont : ContinuousOn (Function.uncurry u) Ω)
    (hbdd : ∃ M, ∀ p ∈ Ω, u p.1 p.2 ≤ M)
    (hint : ∀ p ∈ Ω, 0 < u p.1 p.2 →
      t₀ < p.1 ∧ (∀ᶠ y in 𝓝 p.2, (p.1, y) ∈ Ω) ∧ (∃ a < p.1, ∀ s ∈ Ioc a p.1, (s, p.2) ∈ Ω) ∧
      DifferentiableAt ℝ (fun s => u s p.2) p.1 ∧
      (∀ᶠ y in 𝓝 p.2, DifferentiableAt ℝ (u p.1) y) ∧
      DifferentiableAt ℝ (deriv (u p.1)) p.2 ∧
      ∃ d b : ℝ, 0 ≤ d ∧ d ≤ D ∧ |b| ≤ B * (1 + |p.2|) ∧
        deriv (fun s => u s p.2) p.1 - d * deriv (deriv (u p.1)) p.2
          + b * deriv (u p.1) p.2 ≤ L * u p.1 p.2) :
    ∀ p ∈ Ω, u p.1 p.2 ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p, hpΩ, hpu⟩ := hcon
  obtain ⟨M, hM⟩ := hbdd
  have hpt := hΩt p hpΩ
  set C : ℝ := 2 * |D| + 3 * |B| + 1 with hCdef
  have hC : 2 * |D| + 3 * |B| < C := by linarith
  have hC0 : 0 ≤ C := by positivity
  set V : ℝ → ℝ → ℝ := cmpAux L C t₀ 0 u with hV0
  -- the constants
  set E' := Real.exp (-L * (p.1 - t₀)) with hE'
  set G' := Real.exp (C * (p.1 - t₀)) with hG'
  have hE'pos : 0 < E' := Real.exp_pos _
  have hG'pos : 0 < G' := Real.exp_pos _
  set ε : ℝ := E' * u p.1 p.2 / (2 * (G' * (1 + p.2 ^ 2))) with hεdef
  have hεpos : 0 < ε := by positivity
  have hVp : cmpAux L C t₀ ε u p.1 p.2 = E' * u p.1 p.2 / 2 := by
    unfold cmpAux
    rw [← hE', ← hG', hεdef]
    field_simp
    ring
  have hVppos : 0 < cmpAux L C t₀ ε u p.1 p.2 := by rw [hVp]; positivity
  set Λ : ℝ := Real.exp (|L| * (t₁ - t₀)) with hΛ
  set M' : ℝ := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set R : ℝ := |p.2| + Real.sqrt (Λ * M' / ε) + 1 with hR
  -- the far field
  have hfar : ∀ q ∈ Ω, R ≤ |q.2| → cmpAux L C t₀ ε u q.1 q.2 < 0 := by
    intro q hq hqR
    have hqt := hΩt q hq
    have hEq : Real.exp (-L * (q.1 - t₀)) ≤ Λ := by
      apply Real.exp_le_exp.mpr
      have h1 : -L * (q.1 - t₀) ≤ |L| * (q.1 - t₀) := by
        have := neg_abs_le L
        have h0 : 0 ≤ q.1 - t₀ := by linarith [hqt.1]
        nlinarith [le_abs_self L]
      have h2 : |L| * (q.1 - t₀) ≤ |L| * (t₁ - t₀) :=
        mul_le_mul_of_nonneg_left (by linarith [hqt.2]) (abs_nonneg L)
      linarith
    have hGq : 1 ≤ Real.exp (C * (q.1 - t₀)) := by
      apply Real.one_le_exp
      exact mul_nonneg hC0 (by linarith [hqt.1])
    have huq : Real.exp (-L * (q.1 - t₀)) * u q.1 q.2 ≤ Λ * M' := by
      have h1 : u q.1 q.2 ≤ M' := le_trans (hM q hq) (le_max_left _ _)
      calc Real.exp (-L * (q.1 - t₀)) * u q.1 q.2
          ≤ Real.exp (-L * (q.1 - t₀)) * M' :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ ≤ Λ * M' := mul_le_mul_of_nonneg_right hEq hM'0
    have hsq : Real.sqrt (Λ * M' / ε) ≤ |q.2| := by
      have := abs_nonneg p.2
      linarith
    have hx2 : Λ * M' / ε ≤ q.2 ^ 2 := by
      have h1 : Real.sqrt (Λ * M' / ε) ^ 2 = Λ * M' / ε :=
        Real.sq_sqrt (div_nonneg (mul_nonneg (Real.exp_pos _).le hM'0) hεpos.le)
      have h2 : Real.sqrt (Λ * M' / ε) ^ 2 ≤ |q.2| ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
      rw [sq_abs] at h2
      linarith
    have hεx : Λ * M' ≤ ε * q.2 ^ 2 := by
      rw [div_le_iff₀ hεpos] at hx2
      linarith
    have hG2 : ε * (1 + q.2 ^ 2) ≤ ε * (Real.exp (C * (q.1 - t₀)) * (1 + q.2 ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hεpos.le
      have : 0 ≤ 1 + q.2 ^ 2 := by positivity
      nlinarith
    unfold cmpAux
    linarith
  -- maximize over the compact part
  set K : Set (ℝ × ℝ) := Ω ∩ {q | |q.2| ≤ R} with hK
  have hKc : IsCompact K := hΩc R
  have hpK : p ∈ K := by
    refine ⟨hpΩ, ?_⟩
    show |p.2| ≤ R
    have := Real.sqrt_nonneg (Λ * M' / ε)
    linarith
  have hVc : ContinuousOn (fun q : ℝ × ℝ => cmpAux L C t₀ ε u q.1 q.2) K := by
    unfold cmpAux
    have h1 : ContinuousOn (Function.uncurry u) K := hcont.mono inter_subset_left
    have h2 : Continuous (fun q : ℝ × ℝ => Real.exp (-L * (q.1 - t₀))) := by fun_prop
    have h3 : Continuous (fun q : ℝ × ℝ => ε * (Real.exp (C * (q.1 - t₀)) * (1 + q.2 ^ 2))) := by
      fun_prop
    exact (h2.continuousOn.mul h1).sub h3.continuousOn
  obtain ⟨q, hqK, hqmax⟩ := hKc.exists_isMaxOn ⟨p, hpK⟩ hVc
  rw [isMaxOn_iff] at hqmax
  have hVq : cmpAux L C t₀ ε u p.1 p.2 ≤ cmpAux L C t₀ ε u q.1 q.2 := hqmax p hpK
  have hVqpos : 0 < cmpAux L C t₀ ε u q.1 q.2 := lt_of_lt_of_le hVppos hVq
  -- the maximum is global on `Ω`
  have hglob : ∀ q' ∈ Ω, cmpAux L C t₀ ε u q'.1 q'.2 ≤ cmpAux L C t₀ ε u q.1 q.2 := by
    intro q' hq'
    by_cases h : |q'.2| ≤ R
    · exact hqmax q' ⟨hq', h⟩
    · exact le_of_lt (lt_trans (hfar q' hq' (le_of_not_ge h)) hVqpos)
  -- `u > 0` at the maximum
  have hqΩ : q ∈ Ω := hqK.1
  have huq : 0 < u q.1 q.2 := by
    have h1 : 0 < ε * (Real.exp (C * (q.1 - t₀)) * (1 + q.2 ^ 2)) := by positivity
    have h2 : 0 < Real.exp (-L * (q.1 - t₀)) * u q.1 q.2 := by
      have := hVqpos
      unfold cmpAux at this
      linarith
    exact pos_of_mul_pos_right h2 (Real.exp_pos _).le
  obtain ⟨-, hsl, ⟨a, ha, hamem⟩, hut, hU, hu2, d, b, hd, hdD, hb, hpde⟩ := hint q hqΩ huq
  refine cmp_core (L := L) (C := C) (t₀ := t₀) (ε := ε) (D := |D|) (B := |B|) (d := d) (b := b)
    (u := u) (t := q.1) (x := q.2) hεpos hC hd (le_trans hdD (le_abs_self D)) ?_ hU hu2 hut ?_
    ⟨a, ha, fun s hs => hglob (s, q.2) (hamem s hs)⟩ hpde
  · calc |b| ≤ B * (1 + |q.2|) := hb
      _ ≤ |B| * (1 + |q.2|) := mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
  · filter_upwards [hsl] with y hy
    exact hglob (q.1, y) hy

/-! ### Moving half-lines, moving intervals and the whole line -/

/-- **Comparison on a moving half-line** `{(t, x) : t ∈ [t₀, t₁], ℓ(t) ≤ x}`, `ℓ` continuous.
If `u` is bounded above, `≤ 0` initially and at the moving endpoint, and satisfies
`u_t - d u_xx + b u_x ≤ L u` (with `0 ≤ d ≤ D`, `|b| ≤ B(1 + |x|)`) wherever it is positive
in the interior, then `u ≤ 0`. -/
theorem comparison_halfline {t₀ t₁ L D B : ℝ} {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    {u d b : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry u) {p : ℝ × ℝ | p.1 ∈ Icc t₀ t₁ ∧ ℓ p.1 ≤ p.2})
    (hbdd : ∃ M, ∀ t ∈ Icc t₀ t₁, ∀ x, ℓ t ≤ x → u t x ≤ M)
    (ht : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → DifferentiableAt ℝ (fun s => u s x) t)
    (hx : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → DifferentiableAt ℝ (u t) x)
    (hxx : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → DifferentiableAt ℝ (deriv (u t)) x)
    (hdD : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → 0 ≤ d t x ∧ d t x ≤ D)
    (hbB : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → |b t x| ≤ B * (1 + |x|))
    (hpde : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → 0 < u t x →
      deriv (fun s => u s x) t - d t x * deriv (deriv (u t)) x + b t x * deriv (u t) x
        ≤ L * u t x)
    (hinit : ∀ x, ℓ t₀ ≤ x → u t₀ x ≤ 0)
    (hbdry : ∀ t ∈ Icc t₀ t₁, u t (ℓ t) ≤ 0) :
    ∀ t ∈ Icc t₀ t₁, ∀ x, ℓ t ≤ x → u t x ≤ 0 := by
  set Ω : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Icc t₀ t₁ ∧ ℓ p.1 ≤ p.2} with hΩ
  have hmain : ∀ p ∈ Ω, u p.1 p.2 ≤ 0 := by
    refine comparison_region (t₀ := t₀) (t₁ := t₁) (L := L) (D := D) (B := B)
      (fun p hp => hp.1) ?_ hcont ?_ ?_
    · -- compactness of the bounded parts
      intro R
      obtain ⟨m, hm⟩ := ((isCompact_Icc (a := t₀) (b := t₁)).image_of_continuousOn
        hℓ.continuousOn).bddBelow
      have hclosed : IsClosed (Ω ∩ {p : ℝ × ℝ | |p.2| ≤ R}) :=
        ((isClosed_Icc.preimage continuous_fst).inter
          (isClosed_le (hℓ.comp continuous_fst) continuous_snd)).inter
          (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)
      refine ((isCompact_Icc (a := t₀) (b := t₁)).prod
        (isCompact_Icc (a := min m (-|R|)) (b := |R|))).of_isClosed_subset
        hclosed ?_
      intro p hp
      have h1 : |p.2| ≤ R := hp.2
      have h2 : m ≤ ℓ p.1 := hm ⟨p.1, hp.1.1, rfl⟩
      refine ⟨hp.1.1, le_trans (min_le_left _ _) (le_trans h2 hp.1.2), ?_⟩
      exact le_trans (le_abs_self _) (le_trans h1 (le_abs_self R))
    · obtain ⟨M, hM⟩ := hbdd
      exact ⟨M, fun p hp => hM p.1 hp.1 p.2 hp.2⟩
    · intro p hp hpos
      have ht0 : t₀ < p.1 := by
        rcases hp.1.1.lt_or_eq with h | h
        · exact h
        · exfalso
          have := hinit p.2 (h ▸ hp.2)
          rw [← h] at hpos
          linarith
      have hℓx : ℓ p.1 < p.2 := by
        rcases hp.2.lt_or_eq with h | h
        · exact h
        · exfalso
          have := hbdry p.1 hp.1
          rw [h] at this
          linarith
      have hpI : p.1 ∈ Ioc t₀ t₁ := ⟨ht0, hp.1.2⟩
      refine ⟨ht0, ?_, ?_, ht p.1 hpI p.2 hℓx, ?_, hxx p.1 hpI p.2 hℓx, d p.1 p.2, b p.1 p.2,
        (hdD p.1 hpI p.2 hℓx).1, (hdD p.1 hpI p.2 hℓx).2, hbB p.1 hpI p.2 hℓx,
        hpde p.1 hpI p.2 hℓx hpos⟩
      · filter_upwards [lt_mem_nhds hℓx] with y hy
        exact ⟨hp.1, hy.le⟩
      · -- the points `(s, x)` with `s` slightly below `t` stay in `Ω`
        have hev : ∀ᶠ s in 𝓝 p.1, ℓ s < p.2 := hℓ.continuousAt.eventually (gt_mem_nhds hℓx)
        obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.mp hev
        refine ⟨max t₀ (p.1 - δ / 2), max_lt ht0 (by linarith), fun s hs => ?_⟩
        have hs1 : t₀ < s := lt_of_le_of_lt (le_max_left _ _) hs.1
        have hs2 : p.1 - δ / 2 < s := lt_of_le_of_lt (le_max_right _ _) hs.1
        refine ⟨⟨hs1.le, le_trans hs.2 hp.1.2⟩, ?_⟩
        refine (hδs ?_).le
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.2]
      · filter_upwards [lt_mem_nhds hℓx] with y hy
        exact hx p.1 hpI y hy
  intro t ht x hx'
  exact hmain (t, x) ⟨ht, hx'⟩

/-- **Comparison on a moving interval** `{(t, x) : t ∈ [t₀, t₁], ℓ(t) ≤ x ≤ r(t)}`, with `ℓ` and
`r` continuous. If `u ≤ 0` initially and at both moving endpoints, and
`u_t - d u_xx + b u_x ≤ L u` (with `0 ≤ d ≤ D`, `|b| ≤ B`) wherever `u > 0` in the interior,
then `u ≤ 0`. No boundedness hypothesis is needed. -/
theorem comparison_interval {t₀ t₁ L D B : ℝ} {ℓ r : ℝ → ℝ} (hℓ : Continuous ℓ)
    (hr : Continuous r) {u d b : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry u)
      {p : ℝ × ℝ | p.1 ∈ Icc t₀ t₁ ∧ ℓ p.1 ≤ p.2 ∧ p.2 ≤ r p.1})
    (ht : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → x < r t → DifferentiableAt ℝ (fun s => u s x) t)
    (hx : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → x < r t → DifferentiableAt ℝ (u t) x)
    (hxx : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → x < r t → DifferentiableAt ℝ (deriv (u t)) x)
    (hdD : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → x < r t → 0 ≤ d t x ∧ d t x ≤ D)
    (hbB : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → x < r t → |b t x| ≤ B)
    (hpde : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → x < r t → 0 < u t x →
      deriv (fun s => u s x) t - d t x * deriv (deriv (u t)) x + b t x * deriv (u t) x
        ≤ L * u t x)
    (hinit : ∀ x, ℓ t₀ ≤ x → x ≤ r t₀ → u t₀ x ≤ 0)
    (hleft : ∀ t ∈ Icc t₀ t₁, ℓ t ≤ r t → u t (ℓ t) ≤ 0)
    (hright : ∀ t ∈ Icc t₀ t₁, ℓ t ≤ r t → u t (r t) ≤ 0) :
    ∀ t ∈ Icc t₀ t₁, ∀ x, ℓ t ≤ x → x ≤ r t → u t x ≤ 0 := by
  set Ω : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Icc t₀ t₁ ∧ ℓ p.1 ≤ p.2 ∧ p.2 ≤ r p.1} with hΩ
  have hclosed : IsClosed Ω :=
    (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (hℓ.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd (hr.comp continuous_fst)))
  have hΩc : IsCompact Ω := by
    obtain ⟨m, hm⟩ := ((isCompact_Icc (a := t₀) (b := t₁)).image_of_continuousOn
      hℓ.continuousOn).bddBelow
    obtain ⟨m', hm'⟩ := ((isCompact_Icc (a := t₀) (b := t₁)).image_of_continuousOn
      hr.continuousOn).bddAbove
    refine ((isCompact_Icc (a := t₀) (b := t₁)).prod
      (isCompact_Icc (a := m) (b := m'))).of_isClosed_subset
      hclosed ?_
    intro p hp
    exact ⟨hp.1, le_trans (hm ⟨p.1, hp.1, rfl⟩) hp.2.1, le_trans hp.2.2 (hm' ⟨p.1, hp.1, rfl⟩)⟩
  have hmain : ∀ p ∈ Ω, u p.1 p.2 ≤ 0 := by
    refine comparison_region (t₀ := t₀) (t₁ := t₁) (L := L) (D := D) (B := B)
      (fun p hp => hp.1) (fun R => hΩc.inter_right
        (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)) hcont ?_ ?_
    · obtain ⟨M, hM⟩ := hΩc.bddAbove_image hcont
      exact ⟨M, fun p hp => hM ⟨p, hp, rfl⟩⟩
    · intro p hp hpos
      have ht0 : t₀ < p.1 := by
        rcases hp.1.1.lt_or_eq with h | h
        · exact h
        · exfalso
          have := hinit p.2 (h ▸ hp.2.1) (h ▸ hp.2.2)
          rw [← h] at hpos
          linarith
      have hlr : ℓ p.1 ≤ r p.1 := le_trans hp.2.1 hp.2.2
      have hℓx : ℓ p.1 < p.2 := by
        rcases hp.2.1.lt_or_eq with h | h
        · exact h
        · exfalso
          have := hleft p.1 hp.1 hlr
          rw [h] at this
          linarith
      have hxr : p.2 < r p.1 := by
        rcases hp.2.2.lt_or_eq with h | h
        · exact h
        · exfalso
          have := hright p.1 hp.1 hlr
          rw [← h] at this
          linarith
      have hpI : p.1 ∈ Ioc t₀ t₁ := ⟨ht0, hp.1.2⟩
      refine ⟨ht0, ?_, ?_, ht p.1 hpI p.2 hℓx hxr, ?_, hxx p.1 hpI p.2 hℓx hxr, d p.1 p.2,
        b p.1 p.2, (hdD p.1 hpI p.2 hℓx hxr).1, (hdD p.1 hpI p.2 hℓx hxr).2, ?_,
        hpde p.1 hpI p.2 hℓx hxr hpos⟩
      · filter_upwards [lt_mem_nhds hℓx, gt_mem_nhds hxr] with y hy1 hy2
        exact ⟨hp.1, hy1.le, hy2.le⟩
      · have hev1 : ∀ᶠ s in 𝓝 p.1, ℓ s < p.2 := hℓ.continuousAt.eventually (gt_mem_nhds hℓx)
        have hev2 : ∀ᶠ s in 𝓝 p.1, p.2 < r s := hr.continuousAt.eventually (lt_mem_nhds hxr)
        obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
        refine ⟨max t₀ (p.1 - δ / 2), max_lt ht0 (by linarith), fun s hs => ?_⟩
        have hs1 : t₀ < s := lt_of_le_of_lt (le_max_left _ _) hs.1
        have hs2 : p.1 - δ / 2 < s := lt_of_le_of_lt (le_max_right _ _) hs.1
        have hds : dist s p.1 < δ := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hs.2]
        exact ⟨⟨hs1.le, le_trans hs.2 hp.1.2⟩, (hδs hds).1.le, (hδs hds).2.le⟩
      · filter_upwards [lt_mem_nhds hℓx, gt_mem_nhds hxr] with y hy1 hy2
        exact hx p.1 hpI y hy1 hy2
      · have hB := hbB p.1 hpI p.2 hℓx hxr
        have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hB
        calc |b p.1 p.2| ≤ B := hB
          _ ≤ B * (1 + |p.2|) := by
            have : 0 ≤ B * |p.2| := mul_nonneg hB0 (abs_nonneg _)
            nlinarith
  intro t ht x hx1 hx2
  exact hmain (t, x) ⟨ht, hx1, hx2⟩

/-- **Comparison on the whole line** `[t₀, t₁] × ℝ`, with drift and a linear bound on the
reaction: if `u` is bounded above, `u(t₀, ·) ≤ 0` and `u_t - d u_xx + b u_x ≤ L u` wherever
`u > 0`, then `u ≤ 0`. -/
theorem comparison_line {t₀ t₁ L D B : ℝ} {u d b : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc t₀ t₁ ×ˢ univ))
    (hbdd : ∃ M, ∀ t ∈ Icc t₀ t₁, ∀ x, u t x ≤ M)
    (ht : ∀ t ∈ Ioc t₀ t₁, ∀ x, DifferentiableAt ℝ (fun s => u s x) t)
    (hx : ∀ t ∈ Ioc t₀ t₁, ∀ x, DifferentiableAt ℝ (u t) x)
    (hxx : ∀ t ∈ Ioc t₀ t₁, ∀ x, DifferentiableAt ℝ (deriv (u t)) x)
    (hdD : ∀ t ∈ Ioc t₀ t₁, ∀ x, 0 ≤ d t x ∧ d t x ≤ D)
    (hbB : ∀ t ∈ Ioc t₀ t₁, ∀ x, |b t x| ≤ B * (1 + |x|))
    (hpde : ∀ t ∈ Ioc t₀ t₁, ∀ x, 0 < u t x →
      deriv (fun s => u s x) t - d t x * deriv (deriv (u t)) x + b t x * deriv (u t) x
        ≤ L * u t x)
    (hinit : ∀ x, u t₀ x ≤ 0) :
    ∀ t ∈ Icc t₀ t₁, ∀ x, u t x ≤ 0 := by
  have hmain : ∀ p ∈ Icc t₀ t₁ ×ˢ (univ : Set ℝ), u p.1 p.2 ≤ 0 := by
    refine comparison_region (t₀ := t₀) (t₁ := t₁) (L := L) (D := D) (B := B)
      (fun p hp => hp.1) ?_ hcont ?_ ?_
    · intro R
      have hclosed : IsClosed (Icc t₀ t₁ ×ˢ (univ : Set ℝ) ∩ {p : ℝ × ℝ | |p.2| ≤ R}) :=
        (isClosed_Icc.prod isClosed_univ).inter
          (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)
      refine ((isCompact_Icc (a := t₀) (b := t₁)).prod
        (isCompact_Icc (a := -|R|) (b := |R|))).of_isClosed_subset hclosed ?_
      intro p hp
      have h1 : |p.2| ≤ R := hp.2
      exact ⟨hp.1.1, abs_le.mp (le_trans h1 (le_abs_self R))⟩
    · obtain ⟨M, hM⟩ := hbdd
      exact ⟨M, fun p hp => hM p.1 hp.1 p.2⟩
    · intro p hp hpos
      have ht0 : t₀ < p.1 := by
        rcases hp.1.1.lt_or_eq with h | h
        · exact h
        · exfalso
          have := hinit p.2
          rw [h] at this
          linarith
      have hpI : p.1 ∈ Ioc t₀ t₁ := ⟨ht0, hp.1.2⟩
      refine ⟨ht0, Eventually.of_forall fun y => ⟨hp.1, mem_univ _⟩,
        ⟨t₀, ht0, fun s hs => ⟨⟨hs.1.le, le_trans hs.2 hp.1.2⟩, mem_univ _⟩⟩,
        ht p.1 hpI p.2, Eventually.of_forall fun y => hx p.1 hpI y, hxx p.1 hpI p.2,
        d p.1 p.2, b p.1 p.2, (hdD p.1 hpI p.2).1, (hdD p.1 hpI p.2).2, hbB p.1 hpI p.2,
        hpde p.1 hpI p.2 hpos⟩
  intro t ht x
  exact hmain (t, x) ⟨ht, mem_univ _⟩

/-! ### Sub- and supersolutions of semilinear equations -/

/-- Derivatives of a difference `w₁ - w₂` of functions that are differentiable in time at
`(t, x)`, differentiable in space on an open set around `x`, and whose space derivatives are
differentiable at `x`. -/
lemma diff_derivs {w₁ w₂ : ℝ → ℝ → ℝ} {t x : ℝ} {U : Set ℝ} (hU : IsOpen U) (hxU : x ∈ U)
    (h1t : DifferentiableAt ℝ (fun s => w₁ s x) t) (h2t : DifferentiableAt ℝ (fun s => w₂ s x) t)
    (h1x : ∀ y ∈ U, DifferentiableAt ℝ (w₁ t) y) (h2x : ∀ y ∈ U, DifferentiableAt ℝ (w₂ t) y)
    (h1xx : DifferentiableAt ℝ (deriv (w₁ t)) x) (h2xx : DifferentiableAt ℝ (deriv (w₂ t)) x) :
    DifferentiableAt ℝ (fun s => w₁ s x - w₂ s x) t ∧
    (∀ y ∈ U, DifferentiableAt ℝ (fun z => w₁ t z - w₂ t z) y) ∧
    DifferentiableAt ℝ (deriv (fun z => w₁ t z - w₂ t z)) x ∧
    deriv (fun s => w₁ s x - w₂ s x) t =
      deriv (fun s => w₁ s x) t - deriv (fun s => w₂ s x) t ∧
    deriv (fun z => w₁ t z - w₂ t z) x = deriv (w₁ t) x - deriv (w₂ t) x ∧
    deriv (deriv (fun z => w₁ t z - w₂ t z)) x =
      deriv (deriv (w₁ t)) x - deriv (deriv (w₂ t)) x := by
  have hev : deriv (fun z => w₁ t z - w₂ t z) =ᶠ[𝓝 x]
      fun y => deriv (w₁ t) y - deriv (w₂ t) y := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    exact deriv_sub (h1x y hy) (h2x y hy)
  have hdd : DifferentiableAt ℝ (fun y => deriv (w₁ t) y - deriv (w₂ t) y) x := h1xx.sub h2xx
  refine ⟨h1t.sub h2t, fun y hy => (h1x y hy).sub (h2x y hy),
    hdd.congr_of_eventuallyEq hev, deriv_sub h1t h2t, hev.eq_of_nhds, ?_⟩
  rw [hev.deriv_eq]
  exact deriv_sub h1xx h2xx

/-- **Semilinear comparison on a moving half-line.** Let `w₁` be a subsolution and `w₂` a
supersolution of `w_t - d w_xx + b w_x = f(t, x, w)` on `{t ∈ [t₀, t₁], ℓ(t) ≤ x}`, with
`0 ≤ d ≤ D`, `|b| ≤ B(1 + |x|)`, and `f` one-sided Lipschitz:
`f(t, x, w₁) - f(t, x, w₂) ≤ L(w₁ - w₂)` where `w₁ > w₂`. If `w₁` is bounded above, `w₂` is
bounded below, and `w₁ ≤ w₂` initially and at the moving endpoint, then `w₁ ≤ w₂`. -/
theorem semilinear_comparison_halfline {t₀ t₁ L D B : ℝ} {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    {w₁ w₂ d b : ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hc₁ : ContinuousOn (Function.uncurry w₁) {p : ℝ × ℝ | p.1 ∈ Icc t₀ t₁ ∧ ℓ p.1 ≤ p.2})
    (hc₂ : ContinuousOn (Function.uncurry w₂) {p : ℝ × ℝ | p.1 ∈ Icc t₀ t₁ ∧ ℓ p.1 ≤ p.2})
    (hb₁ : ∃ M, ∀ t ∈ Icc t₀ t₁, ∀ x, ℓ t ≤ x → w₁ t x ≤ M)
    (hb₂ : ∃ M, ∀ t ∈ Icc t₀ t₁, ∀ x, ℓ t ≤ x → M ≤ w₂ t x)
    (h1t : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → DifferentiableAt ℝ (fun s => w₁ s x) t)
    (h2t : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → DifferentiableAt ℝ (fun s => w₂ s x) t)
    (h1x : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → DifferentiableAt ℝ (w₁ t) x)
    (h2x : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → DifferentiableAt ℝ (w₂ t) x)
    (h1xx : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → DifferentiableAt ℝ (deriv (w₁ t)) x)
    (h2xx : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → DifferentiableAt ℝ (deriv (w₂ t)) x)
    (hdD : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → 0 ≤ d t x ∧ d t x ≤ D)
    (hbB : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → |b t x| ≤ B * (1 + |x|))
    (hsub : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x →
      deriv (fun s => w₁ s x) t - d t x * deriv (deriv (w₁ t)) x + b t x * deriv (w₁ t) x
        ≤ f t x (w₁ t x))
    (hsup : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x →
      f t x (w₂ t x) ≤
        deriv (fun s => w₂ s x) t - d t x * deriv (deriv (w₂ t)) x + b t x * deriv (w₂ t) x)
    (hlip : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → w₂ t x < w₁ t x →
      f t x (w₁ t x) - f t x (w₂ t x) ≤ L * (w₁ t x - w₂ t x))
    (hinit : ∀ x, ℓ t₀ ≤ x → w₁ t₀ x ≤ w₂ t₀ x)
    (hbdry : ∀ t ∈ Icc t₀ t₁, w₁ t (ℓ t) ≤ w₂ t (ℓ t)) :
    ∀ t ∈ Icc t₀ t₁, ∀ x, ℓ t ≤ x → w₁ t x ≤ w₂ t x := by
  have key := comparison_halfline (t₀ := t₀) (t₁ := t₁) (L := L) (D := D) (B := B) hℓ
    (u := fun s y => w₁ s y - w₂ s y) (d := d) (b := b) (hc₁.sub hc₂) ?_ ?_ ?_ ?_ hdD hbB ?_
    (fun x hx => by have := hinit x hx;  linarith)
    (fun t ht => by have := hbdry t ht;  linarith)
  · intro t ht x hx
    have := key t ht x hx
    linarith
  · obtain ⟨M₁, hM₁⟩ := hb₁
    obtain ⟨M₂, hM₂⟩ := hb₂
    exact ⟨M₁ - M₂, fun t ht x hx => by
      have := hM₁ t ht x hx; have := hM₂ t ht x hx; linarith⟩
  · intro t ht x hx
    exact (h1t t ht x hx).sub (h2t t ht x hx)
  · intro t ht x hx
    exact (h1x t ht x hx).sub (h2x t ht x hx)
  · intro t ht x hx
    exact (diff_derivs isOpen_Ioi (show x ∈ Ioi (ℓ t) from hx) (h1t t ht x hx) (h2t t ht x hx)
      (fun y hy => h1x t ht y hy) (fun y hy => h2x t ht y hy) (h1xx t ht x hx)
      (h2xx t ht x hx)).2.2.1
  · intro t ht x hx hpos
    obtain ⟨-, -, -, e1, e2, e3⟩ := diff_derivs isOpen_Ioi (show x ∈ Ioi (ℓ t) from hx)
      (h1t t ht x hx) (h2t t ht x hx) (fun y hy => h1x t ht y hy) (fun y hy => h2x t ht y hy)
      (h1xx t ht x hx) (h2xx t ht x hx)
    have hpos' : w₂ t x < w₁ t x := by linarith
    have h1 := hsub t ht x hx
    have h2 := hsup t ht x hx
    have h3 := hlip t ht x hx hpos'
    show deriv (fun s => w₁ s x - w₂ s x) t - d t x * deriv (deriv (fun z => w₁ t z - w₂ t z)) x
      + b t x * deriv (fun z => w₁ t z - w₂ t z) x ≤ L * (w₁ t x - w₂ t x)
    rw [e1, e2, e3]
    nlinarith

/-- **Semilinear comparison on a moving interval** `ℓ(t) ≤ x ≤ r(t)`: a subsolution and a
supersolution of `w_t - d w_xx + b w_x = f(t, x, w)` (with `0 ≤ d ≤ D`, `|b| ≤ B` and `f`
one-sided Lipschitz) that are ordered initially and at both moving endpoints stay ordered. -/
theorem semilinear_comparison_interval {t₀ t₁ L D B : ℝ} {ℓ r : ℝ → ℝ} (hℓ : Continuous ℓ)
    (hr : Continuous r) {w₁ w₂ d b : ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hc₁ : ContinuousOn (Function.uncurry w₁)
      {p : ℝ × ℝ | p.1 ∈ Icc t₀ t₁ ∧ ℓ p.1 ≤ p.2 ∧ p.2 ≤ r p.1})
    (hc₂ : ContinuousOn (Function.uncurry w₂)
      {p : ℝ × ℝ | p.1 ∈ Icc t₀ t₁ ∧ ℓ p.1 ≤ p.2 ∧ p.2 ≤ r p.1})
    (h1t : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → x < r t → DifferentiableAt ℝ (fun s => w₁ s x) t)
    (h2t : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → x < r t → DifferentiableAt ℝ (fun s => w₂ s x) t)
    (h1x : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → x < r t → DifferentiableAt ℝ (w₁ t) x)
    (h2x : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → x < r t → DifferentiableAt ℝ (w₂ t) x)
    (h1xx : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → x < r t → DifferentiableAt ℝ (deriv (w₁ t)) x)
    (h2xx : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → x < r t → DifferentiableAt ℝ (deriv (w₂ t)) x)
    (hdD : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → x < r t → 0 ≤ d t x ∧ d t x ≤ D)
    (hbB : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → x < r t → |b t x| ≤ B)
    (hsub : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → x < r t →
      deriv (fun s => w₁ s x) t - d t x * deriv (deriv (w₁ t)) x + b t x * deriv (w₁ t) x
        ≤ f t x (w₁ t x))
    (hsup : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → x < r t →
      f t x (w₂ t x) ≤
        deriv (fun s => w₂ s x) t - d t x * deriv (deriv (w₂ t)) x + b t x * deriv (w₂ t) x)
    (hlip : ∀ t ∈ Ioc t₀ t₁, ∀ x, ℓ t < x → x < r t → w₂ t x < w₁ t x →
      f t x (w₁ t x) - f t x (w₂ t x) ≤ L * (w₁ t x - w₂ t x))
    (hinit : ∀ x, ℓ t₀ ≤ x → x ≤ r t₀ → w₁ t₀ x ≤ w₂ t₀ x)
    (hleft : ∀ t ∈ Icc t₀ t₁, ℓ t ≤ r t → w₁ t (ℓ t) ≤ w₂ t (ℓ t))
    (hright : ∀ t ∈ Icc t₀ t₁, ℓ t ≤ r t → w₁ t (r t) ≤ w₂ t (r t)) :
    ∀ t ∈ Icc t₀ t₁, ∀ x, ℓ t ≤ x → x ≤ r t → w₁ t x ≤ w₂ t x := by
  have key := comparison_interval (t₀ := t₀) (t₁ := t₁) (L := L) (D := D) (B := B) hℓ hr
    (u := fun s y => w₁ s y - w₂ s y) (d := d) (b := b) (hc₁.sub hc₂) ?_ ?_ ?_ hdD hbB ?_
    (fun x hx1 hx2 => by have := hinit x hx1 hx2;  linarith)
    (fun t ht h => by have := hleft t ht h;  linarith)
    (fun t ht h => by have := hright t ht h;  linarith)
  · intro t ht x hx1 hx2
    have := key t ht x hx1 hx2
    linarith
  · intro t ht x hx1 hx2
    exact (h1t t ht x hx1 hx2).sub (h2t t ht x hx1 hx2)
  · intro t ht x hx1 hx2
    exact (h1x t ht x hx1 hx2).sub (h2x t ht x hx1 hx2)
  · intro t ht x hx1 hx2
    exact (diff_derivs (isOpen_Ioo (a := ℓ t) (b := r t)) ⟨hx1, hx2⟩ (h1t t ht x hx1 hx2)
      (h2t t ht x hx1 hx2) (fun y hy => h1x t ht y hy.1 hy.2) (fun y hy => h2x t ht y hy.1 hy.2)
      (h1xx t ht x hx1 hx2) (h2xx t ht x hx1 hx2)).2.2.1
  · intro t ht x hx1 hx2 hpos
    obtain ⟨-, -, -, e1, e2, e3⟩ := diff_derivs (isOpen_Ioo (a := ℓ t) (b := r t))
      ⟨hx1, hx2⟩ (h1t t ht x hx1 hx2) (h2t t ht x hx1 hx2)
      (fun y hy => h1x t ht y hy.1 hy.2) (fun y hy => h2x t ht y hy.1 hy.2)
      (h1xx t ht x hx1 hx2) (h2xx t ht x hx1 hx2)
    have hpos' : w₂ t x < w₁ t x := by linarith
    have h1 := hsub t ht x hx1 hx2
    have h2 := hsup t ht x hx1 hx2
    have h3 := hlip t ht x hx1 hx2 hpos'
    show deriv (fun s => w₁ s x - w₂ s x) t - d t x * deriv (deriv (fun z => w₁ t z - w₂ t z)) x
      + b t x * deriv (fun z => w₁ t z - w₂ t z) x ≤ L * (w₁ t x - w₂ t x)
    rw [e1, e2, e3]
    nlinarith

/-! ### The reaction `e^{T^ρ}` and the thermo-diffusive equations -/

/-- The derivative of `g(T) = e^{T^ρ}`. -/
lemma expPow_hasDerivAt (ρ : ℕ) (y : ℝ) :
    HasDerivAt (expPow ρ) (Real.exp (y ^ ρ) * ((ρ : ℝ) * y ^ (ρ - 1))) y := by
  unfold expPow
  exact (hasDerivAt_pow ρ y).exp

/-- **`e^{T^ρ}` is Lipschitz on `[-M, M]`**, with constant `ρ M^{ρ-1} e^{M^ρ}`. -/
theorem expPow_lipschitz (ρ : ℕ) {M a c : ℝ} (ha : |a| ≤ M) (hc : |c| ≤ M) :
    |expPow ρ a - expPow ρ c| ≤ ρ * M ^ (ρ - 1) * Real.exp (M ^ ρ) * |a - c| := by
  have hM : 0 ≤ M := le_trans (abs_nonneg a) ha
  have hbound : ∀ y ∈ Icc (-M) M,
      ‖Real.exp (y ^ ρ) * ((ρ : ℝ) * y ^ (ρ - 1))‖ ≤ ρ * M ^ (ρ - 1) * Real.exp (M ^ ρ) := by
    intro y hy
    have hy' : |y| ≤ M := abs_le.mpr hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp, abs_pow, Nat.abs_cast]
    have h1 : Real.exp (y ^ ρ) ≤ Real.exp (M ^ ρ) := by
      apply Real.exp_le_exp.mpr
      calc y ^ ρ ≤ |y ^ ρ| := le_abs_self _
        _ = |y| ^ ρ := abs_pow y ρ
        _ ≤ M ^ ρ := pow_le_pow_left₀ (abs_nonneg y) hy' ρ
    have h2 : |y| ^ (ρ - 1) ≤ M ^ (ρ - 1) := pow_le_pow_left₀ (abs_nonneg y) hy' _
    have h3 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
    calc Real.exp (y ^ ρ) * ((ρ : ℝ) * |y| ^ (ρ - 1))
        ≤ Real.exp (M ^ ρ) * ((ρ : ℝ) * M ^ (ρ - 1)) := by
          apply mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 h3) (by positivity) (by positivity)
      _ = ρ * M ^ (ρ - 1) * Real.exp (M ^ ρ) := by ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := expPow ρ)
    (f' := fun y => Real.exp (y ^ ρ) * ((ρ : ℝ) * y ^ (ρ - 1))) (s := Icc (-M) M)
    (fun y _ => (expPow_hasDerivAt ρ y).hasDerivWithinAt) hbound (convex_Icc _ _)
    (abs_le.mp hc) (abs_le.mp ha)
  simpa [Real.norm_eq_abs] using h

section Thermo

variable {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}

/-- Regularity of a classical solution at interior points of a slab `(τ₀, τ₁] ⊆ (0, τmax)`. -/
lemma IsClassicalSolution.slab_regular {g : ℝ → ℝ}
    (_hsol : IsClassicalSolution ν g F₀ T₀ τmax F T) {τ₀ τ₁ τ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (hτ₁ : τ₁ < τmax) (hτ : τ ∈ Ioc τ₀ τ₁) :
    τ ∈ Ioo 0 τmax := ⟨lt_of_le_of_lt hτ₀ hτ.1, lt_of_le_of_lt hτ.2 hτ₁⟩

/-- **Upper comparison for the temperature on a moving half-line** (Corollary
`hotflatv5:comparison`). Let `(F, T)` be a classical solution of the thermo-diffusive system
with `g(T) = e^{T^ρ}`. Let `T̄` be bounded and `C^{1,2}` on the moving half-line
`{τ ∈ [τ₀, τ₁], ℓ(τ) ≤ X}` (`0 ≤ τ₀`, `τ₁ < τmax`), a supersolution there:
`T̄_τ ≥ T̄_XX + F e^{T̄^ρ}`. If `T ≤ T̄` at `τ₀` and at the moving endpoint, then `T ≤ T̄` on the
whole moving half-line. -/
theorem temperature_comparison_halfline
    (hsol : IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T) {τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (hτ₁ : τ₁ < τmax) {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) {Tb : ℝ → ℝ → ℝ}
    (hcb : ContinuousOn (Function.uncurry Tb) {p : ℝ × ℝ | p.1 ∈ Icc τ₀ τ₁ ∧ ℓ p.1 ≤ p.2})
    (hbb : ∃ M, ∀ τ ∈ Icc τ₀ τ₁, ∀ X, ℓ τ ≤ X → |Tb τ X| ≤ M)
    (hbt : ∀ τ ∈ Ioc τ₀ τ₁, ∀ X, ℓ τ < X → DifferentiableAt ℝ (fun s => Tb s X) τ)
    (hbx : ∀ τ ∈ Ioc τ₀ τ₁, ∀ X, ℓ τ < X → DifferentiableAt ℝ (Tb τ) X)
    (hbxx : ∀ τ ∈ Ioc τ₀ τ₁, ∀ X, ℓ τ < X → DifferentiableAt ℝ (deriv (Tb τ)) X)
    (hsuper : ∀ τ ∈ Ioc τ₀ τ₁, ∀ X, ℓ τ < X →
      dSpace2 Tb τ X + F τ X * expPow ρ (Tb τ X) ≤ dTime Tb τ X)
    (hinit : ∀ X, ℓ τ₀ ≤ X → T τ₀ X ≤ Tb τ₀ X)
    (hbdry : ∀ τ ∈ Icc τ₀ τ₁, T τ (ℓ τ) ≤ Tb τ (ℓ τ)) :
    ∀ τ ∈ Icc τ₀ τ₁, ∀ X, ℓ τ ≤ X → T τ X ≤ Tb τ X := by
  rcases lt_or_ge τ₁ τ₀ with h01 | h01
  · intro τ hτ; exact absurd (le_trans hτ.1 hτ.2) (not_le.mpr h01)
  obtain ⟨MT, hMT⟩ := hsol.bounded τ₁ ⟨le_trans hτ₀ h01, hτ₁⟩
  obtain ⟨Mb, hMb⟩ := hbb
  set M : ℝ := max MT Mb with hMdef
  have hslab : ∀ τ ∈ Icc τ₀ τ₁, τ ∈ Icc 0 τ₁ := fun τ hτ => ⟨le_trans hτ₀ hτ.1, hτ.2⟩
  have hcT : ContinuousOn (Function.uncurry T) {p : ℝ × ℝ | p.1 ∈ Icc τ₀ τ₁ ∧ ℓ p.1 ≤ p.2} :=
    hsol.cont_T.mono fun p hp => ⟨⟨le_trans hτ₀ hp.1.1, lt_of_le_of_lt hp.1.2 hτ₁⟩, mem_univ _⟩
  refine semilinear_comparison_halfline (t₀ := τ₀) (t₁ := τ₁)
    (L := MT * (ρ * M ^ (ρ - 1) * Real.exp (M ^ ρ))) (D := 1) (B := 0) hℓ
    (w₁ := T) (w₂ := Tb) (d := fun _ _ => 1) (b := fun _ _ => 0)
    (f := fun τ X y => F τ X * expPow ρ y) hcT hcb ?_ ?_ ?_ hbt ?_ hbx ?_ hbxx ?_ ?_ ?_ ?_ ?_
    hinit hbdry
  · exact ⟨MT, fun τ hτ X _ => le_trans (le_abs_self _) (hMT τ (hslab τ hτ) X).2⟩
  · exact ⟨-Mb, fun τ hτ X hX => by have := hMb τ hτ X hX; rw [abs_le] at this; linarith⟩
  · intro τ hτ X _
    exact hsol.diffTime_T τ (hsol.slab_regular hτ₀ hτ₁ hτ) X
  · intro τ hτ X _
    exact (differentiable_and_deriv_of_contDiff_two
      (hsol.contDiffSpace_T τ (hsol.slab_regular hτ₀ hτ₁ hτ))).1 X
  · intro τ hτ X _
    exact (differentiable_and_deriv_of_contDiff_two
      (hsol.contDiffSpace_T τ (hsol.slab_regular hτ₀ hτ₁ hτ))).2 X
  · intro τ _ X _; exact ⟨zero_le_one, le_rfl⟩
  · intro τ _ X _; simp
  · intro τ hτ X _
    have h := hsol.pde_T τ (hsol.slab_regular hτ₀ hτ₁ hτ) X
    unfold dTime dSpace2 at h
    simp only [one_mul, zero_mul, add_zero]
    linarith
  · intro τ hτ X hX
    have h := hsuper τ hτ X hX
    unfold dTime dSpace2 at h
    simp only [one_mul, zero_mul, add_zero]
    linarith
  · intro τ hτ X hX _
    have hT := hMT τ (hslab τ ⟨hτ.1.le, hτ.2⟩) X
    have hTb := hMb τ ⟨hτ.1.le, hτ.2⟩ X hX.le
    have hTM : |T τ X| ≤ M := le_trans hT.2 (le_max_left _ _)
    have hTbM : |Tb τ X| ≤ M := le_trans hTb (le_max_right _ _)
    have hlip := expPow_lipschitz ρ hTM hTbM
    have hF : |F τ X| ≤ MT := hT.1
    have hK : 0 ≤ ρ * M ^ (ρ - 1) * Real.exp (M ^ ρ) := by
      have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hTM
      positivity
    have e : F τ X * expPow ρ (T τ X) - F τ X * expPow ρ (Tb τ X)
        = F τ X * (expPow ρ (T τ X) - expPow ρ (Tb τ X)) := by ring
    rw [e]
    have h1 : F τ X * (expPow ρ (T τ X) - expPow ρ (Tb τ X))
        ≤ |F τ X| * |expPow ρ (T τ X) - expPow ρ (Tb τ X)| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |F τ X| * |expPow ρ (T τ X) - expPow ρ (Tb τ X)|
        ≤ MT * (ρ * M ^ (ρ - 1) * Real.exp (M ^ ρ) * |T τ X - Tb τ X|) :=
      mul_le_mul hF hlip (abs_nonneg _) (le_trans (abs_nonneg _) hF)
    have h3 : |T τ X - Tb τ X| = T τ X - Tb τ X := abs_of_nonneg (by linarith)
    rw [h3] at h2
    linarith

/-- **Lower comparison for the temperature on a moving half-line.** A bounded
`C^{1,2}` subsolution `T_ ≤`-ordered with `T` initially and at the moving endpoint,
`T_τ ≤ T_XX + F e^{T_^ρ}`, stays below `T`. -/
theorem temperature_lower_comparison_halfline
    (hsol : IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T) {τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (hτ₁ : τ₁ < τmax) {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) {Tb : ℝ → ℝ → ℝ}
    (hcb : ContinuousOn (Function.uncurry Tb) {p : ℝ × ℝ | p.1 ∈ Icc τ₀ τ₁ ∧ ℓ p.1 ≤ p.2})
    (hbb : ∃ M, ∀ τ ∈ Icc τ₀ τ₁, ∀ X, ℓ τ ≤ X → |Tb τ X| ≤ M)
    (hbt : ∀ τ ∈ Ioc τ₀ τ₁, ∀ X, ℓ τ < X → DifferentiableAt ℝ (fun s => Tb s X) τ)
    (hbx : ∀ τ ∈ Ioc τ₀ τ₁, ∀ X, ℓ τ < X → DifferentiableAt ℝ (Tb τ) X)
    (hbxx : ∀ τ ∈ Ioc τ₀ τ₁, ∀ X, ℓ τ < X → DifferentiableAt ℝ (deriv (Tb τ)) X)
    (hsubs : ∀ τ ∈ Ioc τ₀ τ₁, ∀ X, ℓ τ < X →
      dTime Tb τ X ≤ dSpace2 Tb τ X + F τ X * expPow ρ (Tb τ X))
    (hinit : ∀ X, ℓ τ₀ ≤ X → Tb τ₀ X ≤ T τ₀ X)
    (hbdry : ∀ τ ∈ Icc τ₀ τ₁, Tb τ (ℓ τ) ≤ T τ (ℓ τ)) :
    ∀ τ ∈ Icc τ₀ τ₁, ∀ X, ℓ τ ≤ X → Tb τ X ≤ T τ X := by
  rcases lt_or_ge τ₁ τ₀ with h01 | h01
  · intro τ hτ; exact absurd (le_trans hτ.1 hτ.2) (not_le.mpr h01)
  obtain ⟨MT, hMT⟩ := hsol.bounded τ₁ ⟨le_trans hτ₀ h01, hτ₁⟩
  obtain ⟨Mb, hMb⟩ := hbb
  set M : ℝ := max MT Mb with hMdef
  have hslab : ∀ τ ∈ Icc τ₀ τ₁, τ ∈ Icc 0 τ₁ := fun τ hτ => ⟨le_trans hτ₀ hτ.1, hτ.2⟩
  have hcT : ContinuousOn (Function.uncurry T) {p : ℝ × ℝ | p.1 ∈ Icc τ₀ τ₁ ∧ ℓ p.1 ≤ p.2} :=
    hsol.cont_T.mono fun p hp => ⟨⟨le_trans hτ₀ hp.1.1, lt_of_le_of_lt hp.1.2 hτ₁⟩, mem_univ _⟩
  refine semilinear_comparison_halfline (t₀ := τ₀) (t₁ := τ₁)
    (L := MT * (ρ * M ^ (ρ - 1) * Real.exp (M ^ ρ))) (D := 1) (B := 0) hℓ
    (w₁ := Tb) (w₂ := T) (d := fun _ _ => 1) (b := fun _ _ => 0)
    (f := fun τ X y => F τ X * expPow ρ y) hcb hcT ?_ ?_ hbt ?_ hbx ?_ hbxx ?_ ?_ ?_ ?_ ?_ ?_
    hinit hbdry
  · exact ⟨Mb, fun τ hτ X hX => le_trans (le_abs_self _) (hMb τ hτ X hX)⟩
  · exact ⟨-MT, fun τ hτ X _ => by
      have := (hMT τ (hslab τ hτ) X).2; rw [abs_le] at this; linarith⟩
  · intro τ hτ X _
    exact hsol.diffTime_T τ (hsol.slab_regular hτ₀ hτ₁ hτ) X
  · intro τ hτ X _
    exact (differentiable_and_deriv_of_contDiff_two
      (hsol.contDiffSpace_T τ (hsol.slab_regular hτ₀ hτ₁ hτ))).1 X
  · intro τ hτ X _
    exact (differentiable_and_deriv_of_contDiff_two
      (hsol.contDiffSpace_T τ (hsol.slab_regular hτ₀ hτ₁ hτ))).2 X
  · intro τ _ X _; exact ⟨zero_le_one, le_rfl⟩
  · intro τ _ X _; simp
  · intro τ hτ X hX
    have h := hsubs τ hτ X hX
    unfold dTime dSpace2 at h
    simp only [one_mul, zero_mul, add_zero]
    linarith
  · intro τ hτ X _
    have h := hsol.pde_T τ (hsol.slab_regular hτ₀ hτ₁ hτ) X
    unfold dTime dSpace2 at h
    simp only [one_mul, zero_mul, add_zero]
    linarith
  · intro τ hτ X hX _
    have hT := hMT τ (hslab τ ⟨hτ.1.le, hτ.2⟩) X
    have hTb := hMb τ ⟨hτ.1.le, hτ.2⟩ X hX.le
    have hTM : |T τ X| ≤ M := le_trans hT.2 (le_max_left _ _)
    have hTbM : |Tb τ X| ≤ M := le_trans hTb (le_max_right _ _)
    have hlip := expPow_lipschitz ρ hTbM hTM
    have hF : |F τ X| ≤ MT := hT.1
    have e : F τ X * expPow ρ (Tb τ X) - F τ X * expPow ρ (T τ X)
        = F τ X * (expPow ρ (Tb τ X) - expPow ρ (T τ X)) := by ring
    rw [e]
    have h1 : F τ X * (expPow ρ (Tb τ X) - expPow ρ (T τ X))
        ≤ |F τ X| * |expPow ρ (Tb τ X) - expPow ρ (T τ X)| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |F τ X| * |expPow ρ (Tb τ X) - expPow ρ (T τ X)|
        ≤ MT * (ρ * M ^ (ρ - 1) * Real.exp (M ^ ρ) * |Tb τ X - T τ X|) :=
      mul_le_mul hF hlip (abs_nonneg _) (le_trans (abs_nonneg _) hF)
    have h3 : |Tb τ X - T τ X| = Tb τ X - T τ X := abs_of_nonneg (by linarith)
    rw [h3] at h2
    linarith

/-- **Upper comparison for the fuel on a moving half-line.** For `ν ≥ 0`, a bounded
`C^{1,2}` supersolution of the fuel equation with the actual temperature,
`F̄_τ ≥ νF̄_XX - F̄ e^{T^ρ}`, that dominates `F` initially and at the moving endpoint dominates it
on the whole moving half-line. -/
theorem fuel_comparison_halfline (hν : 0 ≤ ν)
    (hsol : IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T) {τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (hτ₁ : τ₁ < τmax) {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) {Fb : ℝ → ℝ → ℝ}
    (hcb : ContinuousOn (Function.uncurry Fb) {p : ℝ × ℝ | p.1 ∈ Icc τ₀ τ₁ ∧ ℓ p.1 ≤ p.2})
    (hbb : ∃ M, ∀ τ ∈ Icc τ₀ τ₁, ∀ X, ℓ τ ≤ X → M ≤ Fb τ X)
    (hbt : ∀ τ ∈ Ioc τ₀ τ₁, ∀ X, ℓ τ < X → DifferentiableAt ℝ (fun s => Fb s X) τ)
    (hbx : ∀ τ ∈ Ioc τ₀ τ₁, ∀ X, ℓ τ < X → DifferentiableAt ℝ (Fb τ) X)
    (hbxx : ∀ τ ∈ Ioc τ₀ τ₁, ∀ X, ℓ τ < X → DifferentiableAt ℝ (deriv (Fb τ)) X)
    (hsuper : ∀ τ ∈ Ioc τ₀ τ₁, ∀ X, ℓ τ < X →
      ν * dSpace2 Fb τ X - Fb τ X * expPow ρ (T τ X) ≤ dTime Fb τ X)
    (hinit : ∀ X, ℓ τ₀ ≤ X → F τ₀ X ≤ Fb τ₀ X)
    (hbdry : ∀ τ ∈ Icc τ₀ τ₁, F τ (ℓ τ) ≤ Fb τ (ℓ τ)) :
    ∀ τ ∈ Icc τ₀ τ₁, ∀ X, ℓ τ ≤ X → F τ X ≤ Fb τ X := by
  rcases lt_or_ge τ₁ τ₀ with h01 | h01
  · intro τ hτ; exact absurd (le_trans hτ.1 hτ.2) (not_le.mpr h01)
  obtain ⟨MT, hMT⟩ := hsol.bounded τ₁ ⟨le_trans hτ₀ h01, hτ₁⟩
  have hslab : ∀ τ ∈ Icc τ₀ τ₁, τ ∈ Icc 0 τ₁ := fun τ hτ => ⟨le_trans hτ₀ hτ.1, hτ.2⟩
  have hcF : ContinuousOn (Function.uncurry F) {p : ℝ × ℝ | p.1 ∈ Icc τ₀ τ₁ ∧ ℓ p.1 ≤ p.2} :=
    hsol.cont_F.mono fun p hp => ⟨⟨le_trans hτ₀ hp.1.1, lt_of_le_of_lt hp.1.2 hτ₁⟩, mem_univ _⟩
  refine semilinear_comparison_halfline (t₀ := τ₀) (t₁ := τ₁) (L := 0) (D := ν) (B := 0) hℓ
    (w₁ := F) (w₂ := Fb) (d := fun _ _ => ν) (b := fun _ _ => 0)
    (f := fun τ X y => -(y * expPow ρ (T τ X))) hcF hcb ?_ hbb ?_ hbt ?_ hbx ?_ hbxx ?_ ?_ ?_ ?_
    ?_ hinit hbdry
  · exact ⟨MT, fun τ hτ X _ => le_trans (le_abs_self _) (hMT τ (hslab τ hτ) X).1⟩
  · intro τ hτ X _
    exact hsol.diffTime_F τ (hsol.slab_regular hτ₀ hτ₁ hτ) X
  · intro τ hτ X _
    exact (differentiable_and_deriv_of_contDiff_two
      (hsol.contDiffSpace_F τ (hsol.slab_regular hτ₀ hτ₁ hτ))).1 X
  · intro τ hτ X _
    exact (differentiable_and_deriv_of_contDiff_two
      (hsol.contDiffSpace_F τ (hsol.slab_regular hτ₀ hτ₁ hτ))).2 X
  · intro τ _ X _; exact ⟨hν, le_rfl⟩
  · intro τ _ X _; simp
  · intro τ hτ X _
    have h := hsol.pde_F τ (hsol.slab_regular hτ₀ hτ₁ hτ) X
    unfold dTime dSpace2 at h
    simp only [zero_mul, add_zero]
    linarith
  · intro τ hτ X hX
    have h := hsuper τ hτ X hX
    unfold dTime dSpace2 at h
    simp only [zero_mul, add_zero]
    linarith
  · intro τ _ X _ hlt
    have hg : 0 ≤ expPow ρ (T τ X) := (expPow_pos ρ _).le
    have : 0 ≤ (F τ X - Fb τ X) * expPow ρ (T τ X) := mul_nonneg (by linarith) hg
    nlinarith

end Thermo

end ThermoBlowup
