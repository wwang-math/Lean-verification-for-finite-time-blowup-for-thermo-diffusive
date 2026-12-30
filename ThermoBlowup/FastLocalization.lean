/-
# Localization of the fast eigenvector on the cold side (Lemma `rc9:fastloc`)

> **Lemma `rc9:fastloc`.** There is `c₂ > 0` such that, for every fixed `H` and suitable cuts,
> `|φ_f(x)| + P^{-1}|φ_f'(x)| ≤ N(a)Pe^{-c₂P(x_c - x)} + P^{-H}` for `0 ≤ x ≤ x_c`, and
> `|φ_f(x)| + P^{-1}|φ_f'(x)| ≤ N(a)Pe^{-c₂P(x - x_Z)} + P^{-H}(1 + x)` for `x ≥ x_Z`.

The cold side of the proof: with `λ = λ_f ≥ ½Ω₁P²` and `κ = c₂P`, `c₂² ≤ Ω₁/16`, one has
`E(1 + f) ≤ P^{-H-4}` on `[0, x_c]`, and the eigenvector `(u, v)` solves
`(λ - μ + E - A_ν)u = -Efv`, `(λ - LEf - A_1)v = LEu`, with `A_d y = dy'' - axy'`. The even
function `ω = cosh(κx)/cosh(κx_c)` satisfies `(λ - 2μ - A_d)ω ≥ ½λω`. With
`𝔐 = sup_{[0,x_c]}(|u| + |v|) ≤ NP`, the functions `|y(x_c)|ω + P^{-H-3} ∓ y` are
supersolutions that are even and nonnegative at `x_c`, and the minimum principle on `[0, x_c]`
gives `|y| ≤ NPω + P^{-H-3}`.

## What is formalized

The value bound on the cold side.

* `cosh_barrier_comparison`: if `|(k - A_d)y| ≤ λ'δ` on `[0, x_c)` with `k ≥ λ' + dκ²`,
  `y'(0) = 0` and `|y(x_c)| ≤ A`, then `|y| ≤ Aω + δ` on `[0, x_c]`. The barrier `Aω + δ` is
  compared with `y` by the Neumann comparison principle `interval_comparison_neumann`.
* `fastloc_cold`: the coupled cold system. Under `2μ + κ² + Lε ≤ λ/2` (the paper's
  `λ - 2μ - dκ² ≥ ½λ`, with the small term `LEf ≤ Lε` included), `E(1 + f) ≤ ε` and
  `|u| + |v| ≤ 𝔐` on `[0, x_c]`, one gets `|u| ≤ |u(x_c)|ω + 2(1 + L)ε𝔐/λ` and the same for `v`.
* `cosh_ratio_le` and `fastloc_cold_exp`: `ω ≤ 2e^{-κ(x_c - x)}`, so
  `|u| + |v| ≤ 2𝔐e^{-κ(x_c - x)} + 4(1 + L)ε𝔐/λ`. With `𝔐 ≤ NP`, `κ = c₂P`, `ε = P^{-H-4}` and
  `λ ≥ ½Ω₁P²` this is the value part of the first estimate of the lemma.

Not formalized: the derivative bounds (from an interpolation inequality on intervals of length
`1/P`) and the hot side, which rests on Lemma `uc8:fastcol`.
-/
import ThermoBlowup.ElementaryTools

open Real Set Filter Topology

namespace ThermoBlowup

/-- **The even cosh barrier on `[0, x_c]`.** If `|(k - A_d)y| ≤ λ'δ` on `[0, x_c)` with
`k ≥ λ' + dκ²`, `y'(0) = 0` and `|y(x_c)| ≤ A`, then `|y(x)| ≤ A cosh(κx)/cosh(κx_c) + δ`. -/
theorem cosh_barrier_comparison {d a κ xc A δ lam' : ℝ} {k y : ℝ → ℝ} {U : Set ℝ}
    (hxc : 0 < xc) (hd : 0 ≤ d) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hlam : 0 < lam') (hδ : 0 ≤ δ)
    (hA : 0 ≤ A) (hU : IsOpen U) (hIU : Icc 0 xc ⊆ U)
    (hy1 : ∀ x ∈ U, DifferentiableAt ℝ y x)
    (hy2 : ∀ x ∈ Ico 0 xc, DifferentiableAt ℝ (deriv y) x) (hneu : deriv y 0 = 0)
    (hk : ∀ x ∈ Ico 0 xc, lam' + d * κ ^ 2 ≤ k x)
    (hode : ∀ x ∈ Ico 0 xc, |odeOp d (fun x => a * x) k y x| ≤ lam' * δ)
    (hbdry : |y xc| ≤ A) :
    ∀ x ∈ Icc 0 xc, |y x| ≤ A * (cosh (κ * x) / cosh (κ * xc)) + δ := by
  set B := A / cosh (κ * xc) with hB
  have hB0 : 0 ≤ B := div_nonneg hA (cosh_pos _).le
  set Ω : ℝ → ℝ := fun x => B * cosh (κ * (x - 0)) + δ with hΩ
  have hΩd : ∀ z, HasDerivAt Ω (B * (κ * sinh (κ * (z - 0)))) z := fun z =>
    ((hasDerivAt_coshAff κ 0 z).const_mul B).add_const _
  have hΩderiv : deriv Ω = fun z => B * (κ * sinh (κ * (z - 0))) :=
    funext fun z => (hΩd z).deriv
  have hΩd2 : ∀ z, HasDerivAt (deriv Ω) (B * (κ * (κ * cosh (κ * (z - 0))))) z := by
    intro z
    rw [hΩderiv]
    exact (hasDerivAt_sinhAff κ 0 z).const_mul B
  have hdκ : 0 ≤ d * κ ^ 2 := mul_nonneg hd (sq_nonneg κ)
  have hcmp := interval_comparison_neumann (α := 0) (β := xc) (d := d) (b := fun x => a * x)
    (κ := k) (y := y) (Ω := Ω) (U := U) hxc hd hU hIU hy1 hy2
    (fun z _ => (hΩd z).differentiableAt) (fun z _ => (hΩd2 z).differentiableAt)
    (fun x hx => lt_of_lt_of_le (add_pos_of_pos_of_nonneg hlam hdκ) (hk x hx)) ?_ hneu ?_ ?_
  · intro x hx
    have h := hcmp x hx
    simp only [hΩ, sub_zero] at h
    calc |y x| ≤ B * cosh (κ * x) + δ := h
      _ = A * (cosh (κ * x) / cosh (κ * xc)) + δ := by rw [hB]; ring
  · intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hkx := hk x hx
    have hsh : 0 ≤ sinh (κ * (x - 0)) := sinh_nonneg_iff.mpr (by rw [sub_zero]; positivity)
    have hch := cosh_pos (κ * (x - 0))
    have hΩop : odeOp d (fun x => a * x) k Ω x =
        B * cosh (κ * (x - 0)) * (k x - d * κ ^ 2) + a * x * (B * (κ * sinh (κ * (x - 0)))) +
          k x * δ := by
      unfold odeOp
      rw [(hΩd2 x).deriv, hΩderiv]
      simp only [hΩ]
      ring
    rw [hΩop]
    have t1 : 0 ≤ B * cosh (κ * (x - 0)) * (k x - d * κ ^ 2) :=
      mul_nonneg (mul_nonneg hB0 hch.le) (by linarith)
    have t2 : 0 ≤ a * x * (B * (κ * sinh (κ * (x - 0)))) :=
      mul_nonneg (mul_nonneg ha hx0) (mul_nonneg hB0 (mul_nonneg hκ hsh))
    have t3 : lam' * δ ≤ k x * δ := mul_le_mul_of_nonneg_right (by linarith) hδ
    linarith [hode x hx]
  · rw [hΩderiv]
    simp
  · show |y xc| ≤ B * cosh (κ * (xc - 0)) + δ
    rw [sub_zero, hB, div_mul_cancel₀ A (cosh_pos _).ne']
    linarith

/-- **Lemma `rc9:fastloc`, cold side (values).** The cold system
`(λ - μ + E - A_ν)u = -Efv`, `(λ - LEf - A_1)v = LEu` on `[0, x_c]`, with even `u, v`,
`E, f ≥ 0`, `E(1 + f) ≤ ε`, `|u| + |v| ≤ 𝔐` and `2μ + κ² + Lε ≤ λ/2`, gives
`|u(x)| ≤ |u(x_c)|ω(x) + 2(1 + L)ε𝔐/λ` and the same for `v`, `ω = cosh(κx)/cosh(κx_c)`. -/
theorem fastloc_cold {ν a μ L lam κ xc ε M : ℝ} {E f u v : ℝ → ℝ} {U : Set ℝ}
    (hxc : 0 < xc) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (ha : 0 ≤ a) (hμ : 0 ≤ μ) (hL : 0 ≤ L)
    (hκ : 0 ≤ κ) (hlam : 0 < lam) (hmargin : 2 * μ + κ ^ 2 + L * ε ≤ lam / 2)
    (hU : IsOpen U) (hIU : Icc 0 xc ⊆ U)
    (hu1 : ∀ x ∈ U, DifferentiableAt ℝ u x)
    (hu2 : ∀ x ∈ Ico 0 xc, DifferentiableAt ℝ (deriv u) x)
    (hv1 : ∀ x ∈ U, DifferentiableAt ℝ v x)
    (hv2 : ∀ x ∈ Ico 0 xc, DifferentiableAt ℝ (deriv v) x)
    (hneu : deriv u 0 = 0) (hnev : deriv v 0 = 0)
    (hE : ∀ x ∈ Icc 0 xc, 0 ≤ E x) (hf : ∀ x ∈ Icc 0 xc, 0 ≤ f x)
    (hEf : ∀ x ∈ Icc 0 xc, E x * (1 + f x) ≤ ε)
    (hM : ∀ x ∈ Icc 0 xc, |u x| + |v x| ≤ M)
    (hequ : ∀ x ∈ Ico 0 xc,
      odeOp ν (fun x => a * x) (fun x => lam - μ + E x) u x = -(E x * f x * v x))
    (heqv : ∀ x ∈ Ico 0 xc,
      odeOp 1 (fun x => a * x) (fun x => lam - L * E x * f x) v x = L * E x * u x) :
    ∀ x ∈ Icc 0 xc,
      |u x| ≤ |u xc| * (cosh (κ * x) / cosh (κ * xc)) + 2 * (1 + L) * ε * M / lam ∧
      |v x| ≤ |v xc| * (cosh (κ * x) / cosh (κ * xc)) + 2 * (1 + L) * ε * M / lam := by
  have h0 : (0 : ℝ) ∈ Icc 0 xc := ⟨le_rfl, hxc.le⟩
  have hε : 0 ≤ ε := le_trans (mul_nonneg (hE 0 h0) (by linarith [hf 0 h0])) (hEf 0 h0)
  have hM0 : 0 ≤ M := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) (hM 0 h0)
  have hδ : 0 ≤ 2 * (1 + L) * ε * M / lam := by positivity
  have hlamδ : lam / 2 * (2 * (1 + L) * ε * M / lam) = (1 + L) * ε * M := by
    have e : lam / 2 * (2 * (1 + L) * ε * M / lam) = (1 + L) * ε * M * (lam / lam) := by ring
    rw [e, div_self hlam.ne', mul_one]
  have hEle : ∀ x ∈ Icc 0 xc, E x ≤ ε := fun x hx => by
    have h1 := hEf x hx
    have h2 := mul_nonneg (hE x hx) (hf x hx)
    nlinarith
  have hEfle : ∀ x ∈ Icc 0 xc, E x * f x ≤ ε := fun x hx => by
    have h1 := hEf x hx
    have h2 := hE x hx
    nlinarith
  have hLε : 0 ≤ L * ε := mul_nonneg hL hε
  have hνκ : ν * κ ^ 2 ≤ κ ^ 2 := mul_le_of_le_one_left (sq_nonneg κ) hν1
  have hεM : 0 ≤ ε * M := mul_nonneg hε hM0
  intro x hx
  constructor
  · refine cosh_barrier_comparison (d := ν) (k := fun x => lam - μ + E x) (lam' := lam / 2)
      hxc hν0 ha hκ (by positivity) hδ (abs_nonneg _) hU hIU hu1 hu2 hneu ?_ ?_ le_rfl x hx
    · intro z hz
      have := hE z (Ico_subset_Icc_self hz)
      show lam / 2 + ν * κ ^ 2 ≤ lam - μ + E z
      linarith
    · intro z hz
      have hzI := Ico_subset_Icc_self hz
      rw [hequ z hz, hlamδ, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (hE z hzI) (hf z hzI))]
      have hv : |v z| ≤ M := by have := hM z hzI; linarith [abs_nonneg (u z)]
      calc E z * f z * |v z| ≤ ε * M := mul_le_mul (hEfle z hzI) hv (abs_nonneg _) hε
        _ ≤ (1 + L) * ε * M := by nlinarith
  · refine cosh_barrier_comparison (d := 1) (k := fun x => lam - L * E x * f x)
      (lam' := lam / 2) hxc zero_le_one ha hκ (by positivity) hδ (abs_nonneg _) hU hIU hv1 hv2
      hnev ?_ ?_ le_rfl x hx
    · intro z hz
      have hzI := Ico_subset_Icc_self hz
      have h1 : L * (E z * f z) ≤ L * ε := mul_le_mul_of_nonneg_left (hEfle z hzI) hL
      show lam / 2 + 1 * κ ^ 2 ≤ lam - L * E z * f z
      have e : L * E z * f z = L * (E z * f z) := by ring
      rw [e]
      linarith
    · intro z hz
      have hzI := Ico_subset_Icc_self hz
      rw [heqv z hz, hlamδ, abs_mul, abs_mul, abs_of_nonneg hL, abs_of_nonneg (hE z hzI)]
      have hu : |u z| ≤ M := by have := hM z hzI; linarith [abs_nonneg (v z)]
      have h1 : E z * |u z| ≤ ε * M := mul_le_mul (hEle z hzI) hu (abs_nonneg _) hε
      calc L * E z * |u z| = L * (E z * |u z|) := by ring
        _ ≤ L * (ε * M) := mul_le_mul_of_nonneg_left h1 hL
        _ ≤ (1 + L) * ε * M := by nlinarith

/-- `cosh(κx)/cosh(κx_c) ≤ 2e^{-κ(x_c - x)}` for `κ, x ≥ 0`. -/
lemma cosh_ratio_le {κ x xc : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x) :
    cosh (κ * x) / cosh (κ * xc) ≤ 2 * exp (-(κ * (xc - x))) := by
  have h1 : cosh (κ * x) ≤ exp (κ * x) := by
    rw [cosh_eq]
    have : exp (-(κ * x)) ≤ exp (κ * x) :=
      exp_le_exp.mpr (by nlinarith [mul_nonneg hκ hx])
    linarith
  have h2 : exp (κ * xc) / 2 ≤ cosh (κ * xc) := by
    rw [cosh_eq]
    have := exp_pos (-(κ * xc))
    linarith
  have hc := cosh_pos (κ * xc)
  have hE : exp (κ * x) = 2 * exp (-(κ * (xc - x))) * (exp (κ * xc) / 2) := by
    rw [show -(κ * (xc - x)) = κ * x - κ * xc by ring, exp_sub]
    field_simp
  rw [div_le_iff₀ hc]
  calc cosh (κ * x) ≤ exp (κ * x) := h1
    _ = 2 * exp (-(κ * (xc - x))) * (exp (κ * xc) / 2) := hE
    _ ≤ 2 * exp (-(κ * (xc - x))) * cosh (κ * xc) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Lemma `rc9:fastloc`, cold side, exponential form.** Under the hypotheses of
`fastloc_cold`, `|u(x)| + |v(x)| ≤ 2𝔐e^{-κ(x_c - x)} + 4(1 + L)ε𝔐/λ` on `[0, x_c]`. -/
theorem fastloc_cold_exp {ν a μ L lam κ xc ε M : ℝ} {E f u v : ℝ → ℝ} {U : Set ℝ}
    (hxc : 0 < xc) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (ha : 0 ≤ a) (hμ : 0 ≤ μ) (hL : 0 ≤ L)
    (hκ : 0 ≤ κ) (hlam : 0 < lam) (hmargin : 2 * μ + κ ^ 2 + L * ε ≤ lam / 2)
    (hU : IsOpen U) (hIU : Icc 0 xc ⊆ U)
    (hu1 : ∀ x ∈ U, DifferentiableAt ℝ u x)
    (hu2 : ∀ x ∈ Ico 0 xc, DifferentiableAt ℝ (deriv u) x)
    (hv1 : ∀ x ∈ U, DifferentiableAt ℝ v x)
    (hv2 : ∀ x ∈ Ico 0 xc, DifferentiableAt ℝ (deriv v) x)
    (hneu : deriv u 0 = 0) (hnev : deriv v 0 = 0)
    (hE : ∀ x ∈ Icc 0 xc, 0 ≤ E x) (hf : ∀ x ∈ Icc 0 xc, 0 ≤ f x)
    (hEf : ∀ x ∈ Icc 0 xc, E x * (1 + f x) ≤ ε)
    (hM : ∀ x ∈ Icc 0 xc, |u x| + |v x| ≤ M)
    (hequ : ∀ x ∈ Ico 0 xc,
      odeOp ν (fun x => a * x) (fun x => lam - μ + E x) u x = -(E x * f x * v x))
    (heqv : ∀ x ∈ Ico 0 xc,
      odeOp 1 (fun x => a * x) (fun x => lam - L * E x * f x) v x = L * E x * u x) :
    ∀ x ∈ Icc 0 xc,
      |u x| + |v x| ≤ 2 * M * exp (-(κ * (xc - x))) + 4 * (1 + L) * ε * M / lam := by
  intro x hx
  obtain ⟨hu, hv⟩ := fastloc_cold hxc hν0 hν1 ha hμ hL hκ hlam hmargin hU hIU hu1 hu2 hv1 hv2
    hneu hnev hE hf hEf hM hequ heqv x hx
  have hω := cosh_ratio_le (xc := xc) hκ hx.1
  have hω0 : 0 ≤ cosh (κ * x) / cosh (κ * xc) := div_nonneg (cosh_pos _).le (cosh_pos _).le
  have hMc := hM xc ⟨hxc.le, le_rfl⟩
  have h1 : (|u xc| + |v xc|) * (cosh (κ * x) / cosh (κ * xc)) ≤
      M * (2 * exp (-(κ * (xc - x)))) :=
    mul_le_mul hMc hω hω0 (le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) hMc)
  have e : 4 * (1 + L) * ε * M / lam = 2 * (2 * (1 + L) * ε * M / lam) := by ring
  rw [e]
  nlinarith

end ThermoBlowup
