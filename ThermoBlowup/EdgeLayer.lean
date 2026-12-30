/-
# The edge layer of the reference profile and the cold fuel remainder
# (Lemma `rc9:layer` (a), (b) and the cold-fuel step of Proposition `rc9:amp`)

> **Lemma `rc9:layer`.** There are polynomials `N₂(a), N_e(a) ≥ 2` such that, with
> `ℓ_e = 4(aL)^{-1} log N₂(a)` and `x_e = x_c - ℓ_e`, for large `β`:
> (a) `U₀` is decreasing on `[0, x_c]`, `½ ≤ U₀ ≤ 1` on `[0, x_e]`, and `m_ν|U₀'| ≤ N(a)μ` on
>     `[0, x_c]`;
> (b) `|U₀'(x)| ≥ 1/N_e(a)` on `[x_e, x_c]`, hence `f(x) ≥ f(x_c) + (x_c - x)P/N(a)` there;
>     `f(x_c) ≥ 1`, and `f ≥ P/N(a)` on `[0, x_e]`;
> (c) `d(x) ≥ (x_c - x)P/N(a) - C` on `[x_e, x_c]`, `d ≥ P/N(a)` on `[0, x_e]`, and
>     `d ≤ N(a)P` on `[0, x_c]`.

> **Proposition `rc9:amp`.** With `θ_amp := N(a)/P`: on `[0, x_c]`,
> `|χ_amp,u| ≤ θ_amp f`, `|χ_amp,v| ≤ θ_amp(1 + d)`, ...

The proof of (a) integrates the profile equation, `νm_ν U₀'(x) = -∫₀ˣ(μ - E)m_ν U₀ dt`, and
uses `μ - E ≥ ½μ > 0` and `U₀ > 0`: so `U₀' < 0`, `0 < U₀ ≤ 1` and
`m_ν|U₀'| ≤ ν^{-1}μ∫₀^∞ m_ν`. In (b), `f(x) - f(x_c) = (β/L)∫ₓ^{x_c}|U₀'|`. In the cold-fuel
step of `rc9:amp`, `|χ_amp,u'| ≤ N(a)` on the edge layer `[x_e, x_c]` and
`|χ_amp,u(x_c)| ≤ N/P` give `|χ_amp,u(x)| ≤ N/P + N(x_c - x) ≤ N(a)U₀(x)` there, because
`U₀(x) ≥ U₀(x_c) + (x_c - x)/N_e` and `U₀(x_c) = Lf(x_c)/β ≥ 1/P`; on `[0, x_e]`,
`|χ_amp,u| ≤ N` and `U₀ ≥ ½`. Thus `|χ_amp,u| ≤ NU₀ = NLf/β ≤ N(a)f/P` on `[0, x_c]`.

## What is formalized

* `layer_flux_bounds`: from the integrated equation `νmU'(x) = -∫₀ˣkmU` with `0 < k ≤ μ`,
  `m > 0` and `0 < U ≤ 1`: `U' < 0` on `(0, X]`, `U` is antitone on `[0, X]`, and
  `m|U'| ≤ (μ/ν)∫₀ˣm`. This is the part of (a) that does not use the shape of `m_ν`
  (take `k = μ - E`).
* `layer_fuel_growth` and `layer_fuel_growth_f`: if `U' ≤ -1/N_e` on `[x_e, x_c]`, then
  `U(x) ≥ U(x_c) + (x_c - x)/N_e` there, and for `f = (β/L)U`,
  `f(x) ≥ f(x_c) + β/(LN_e)·(x_c - x)` (the first assertion of (b)).
* `amp_cold_fuel` and `amp_cold_fuel_f`: the cold-fuel step of `rc9:amp`,
  `|χ| ≤ 2N_eN·U` on `[0, x_c]`, and with `U = Lf/β`, `β ≥ P/N_β`:
  `|χ| ≤ 2N_eN L N_β f/P`.

The properties of `U₀` that rest on the shape of `m_ν` and on (H1), (H2) (`½ ≤ U₀` on
`[0, x_e]`, the lower bound for `|U₀'|`, `f(x_c) ≥ 1`, `f ≥ P/N` on `[0, x_e]`) and part (c) are
in `EdgeLayerShape.lean`. Not formalized here: the other assertions of `rc9:amp`.
-/
import ThermoBlowup.GaussPoincare

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- **Lemma `rc9:layer` (a), from the integrated equation.** If `νmU'(x) = -∫₀ˣkmU` on
`[0, X]` with `m > 0`, `0 < k ≤ μ` and `0 < U ≤ 1`, then `U' < 0` on `(0, X]`, `U` is antitone
on `[0, X]`, and `m|U'| ≤ (μ/ν)∫₀ˣm`. -/
theorem layer_flux_bounds {ν μ X : ℝ} {m k U U' : ℝ → ℝ} (hν : 0 < ν)
    (hmc : ContinuousOn m (Icc 0 X)) (hkc : ContinuousOn k (Icc 0 X))
    (hUd : ∀ x ∈ Icc 0 X, HasDerivAt U (U' x) x)
    (hm : ∀ x ∈ Icc 0 X, 0 < m x) (hk0 : ∀ x ∈ Icc 0 X, 0 < k x)
    (hkμ : ∀ x ∈ Icc 0 X, k x ≤ μ)
    (hU0 : ∀ x ∈ Icc 0 X, 0 < U x) (hU1 : ∀ x ∈ Icc 0 X, U x ≤ 1)
    (hflux : ∀ x ∈ Icc 0 X, ν * m x * U' x = -∫ t in (0)..x, k t * m t * U t) :
    (∀ x ∈ Ioc 0 X, U' x < 0) ∧ AntitoneOn U (Icc 0 X) ∧
      ∀ x ∈ Icc 0 X, m x * |U' x| ≤ μ / ν * ∫ t in (0)..x, m t := by
  have hUc : ContinuousOn U (Icc 0 X) := fun x hx =>
    (hUd x hx).continuousAt.continuousWithinAt
  have hsub : ∀ x ∈ Icc 0 X, Icc 0 x ⊆ Icc 0 X := fun x hx => Icc_subset_Icc le_rfl hx.2
  have hint : ∀ x ∈ Icc 0 X, IntervalIntegrable (fun t => k t * m t * U t) volume 0 x := by
    intro x hx
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.1]
    exact ((hkc.mul hmc).mul hUc).mono (hsub x hx)
  have hneg : ∀ x ∈ Ioc 0 X, U' x < 0 := by
    intro x hx
    have hxI : x ∈ Icc 0 X := Ioc_subset_Icc_self hx
    have hpos : 0 < ∫ t in (0)..x, k t * m t * U t := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (hint x hxI) (fun t ht => ?_) hx.1
      have htI : t ∈ Icc 0 X := ⟨ht.1.le, ht.2.le.trans hx.2⟩
      exact mul_pos (mul_pos (hk0 t htI) (hm t htI)) (hU0 t htI)
    have h := hflux x hxI
    have hνm : 0 < ν * m x := mul_pos hν (hm x hxI)
    by_contra hc
    push Not at hc
    have : 0 ≤ ν * m x * U' x := mul_nonneg hνm.le hc
    linarith
  refine ⟨hneg, ?_, ?_⟩
  · apply antitoneOn_of_deriv_nonpos (convex_Icc 0 X) hUc
    · intro x hx
      rw [interior_Icc] at hx
      exact (hUd x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hUd x (Ioo_subset_Icc_self hx)).deriv]
      exact (hneg x ⟨hx.1, hx.2.le⟩).le
  · intro x hx
    have hmint : IntervalIntegrable m volume 0 x := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hx.1]
      exact hmc.mono (hsub x hx)
    have hnn : 0 ≤ ∫ t in (0)..x, k t * m t * U t := by
      refine intervalIntegral.integral_nonneg hx.1 fun t ht => ?_
      have htI := hsub x hx ht
      exact (mul_pos (mul_pos (hk0 t htI) (hm t htI)) (hU0 t htI)).le
    have hle : ∫ t in (0)..x, k t * m t * U t ≤ ∫ t in (0)..x, μ * m t := by
      refine intervalIntegral.integral_mono_on hx.1 (hint x hx) (hmint.const_mul μ)
        fun t ht => ?_
      have htI := hsub x hx ht
      have h1 : k t * U t ≤ μ := by
        have := hU1 t htI
        have := hk0 t htI
        have := hkμ t htI
        have := hU0 t htI
        nlinarith
      have := hm t htI
      nlinarith
    rw [intervalIntegral.integral_const_mul] at hle
    have habs : ν * (m x * |U' x|) = ∫ t in (0)..x, k t * m t * U t := by
      have e : |ν * m x * U' x| = ν * (m x * |U' x|) := by
        rw [abs_mul, abs_mul, abs_of_pos hν, abs_of_pos (hm x hx)]
        ring
      rw [← e, hflux x hx, abs_neg, abs_of_nonneg hnn]
    rw [div_mul_eq_mul_div, le_div_iff₀ hν]
    linarith

/-- **Lemma `rc9:layer` (b), growth on the edge layer.** If `U' ≤ -1/N_e` on `[x_e, x_c]`, then
`U(x) ≥ U(x_c) + (x_c - x)/N_e` there. -/
theorem layer_fuel_growth {xe xc Ne : ℝ} {U U' : ℝ → ℝ}
    (hd : ∀ x ∈ Icc xe xc, HasDerivAt U (U' x) x)
    (hslope : ∀ x ∈ Icc xe xc, U' x ≤ -(1 / Ne)) :
    ∀ x ∈ Icc xe xc, U xc + (xc - x) / Ne ≤ U x := by
  intro x hx
  rcases eq_or_lt_of_le hx.2 with h | h
  · rw [h]
    simp
  · have hUc : ContinuousOn U (Icc x xc) := fun t ht =>
      (hd t ⟨hx.1.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope'⟩ := exists_hasDerivAt_eq_slope U U' h hUc
      (fun t ht => hd t ⟨hx.1.trans ht.1.le, ht.2.le⟩)
    have hs := hslope c ⟨hx.1.trans hc.1.le, hc.2.le⟩
    rw [hslope'] at hs
    have hpos : 0 < xc - x := by linarith
    rw [div_le_iff₀ hpos] at hs
    have e : (xc - x) / Ne = 1 / Ne * (xc - x) := by ring
    rw [e]
    linarith

/-- **Lemma `rc9:layer` (b) for the scaled fuel.** If `f = (β/L)U` with `β/L ≥ 0` and
`U' ≤ -1/N_e` on `[x_e, x_c]`, then `f(x) ≥ f(x_c) + β/(LN_e)·(x_c - x)` there. -/
theorem layer_fuel_growth_f {xe xc Ne β L : ℝ} {U U' f : ℝ → ℝ}
    (hβL : 0 ≤ β / L) (hd : ∀ x ∈ Icc xe xc, HasDerivAt U (U' x) x)
    (hslope : ∀ x ∈ Icc xe xc, U' x ≤ -(1 / Ne))
    (hf : ∀ x ∈ Icc xe xc, f x = β / L * U x) :
    ∀ x ∈ Icc xe xc, f xc + β / (L * Ne) * (xc - x) ≤ f x := by
  intro x hx
  have h := layer_fuel_growth hd hslope x hx
  have hxc : xc ∈ Icc xe xc := ⟨hx.1.trans hx.2, le_rfl⟩
  rw [hf x hx, hf xc hxc]
  have e : β / (L * Ne) * (xc - x) = β / L * ((xc - x) / Ne) := by ring
  rw [e]
  have := mul_le_mul_of_nonneg_left h hβL
  linarith

/-- **Proposition `rc9:amp`, the cold-fuel step.** If `|χ'| ≤ N` on the edge layer
`[x_e, x_c]`, `|χ(x_c)| ≤ N/P`, `U(x_c) ≥ 1/P` and `U(x) ≥ U(x_c) + (x_c - x)/N_e` there, while
`|χ| ≤ N` and `U ≥ ½` on `[0, x_e]`, then `|χ| ≤ 2N_eN·U` on `[0, x_c]`. -/
theorem amp_cold_fuel {xe xc N Ne P : ℝ} {χ χ' U : ℝ → ℝ}
    (hxe : xe ≤ xc) (hN : 0 ≤ N) (hNe : 1 ≤ Ne) (hP : 0 < P)
    (hd : ∀ x ∈ Icc xe xc, HasDerivAt χ (χ' x) x) (hχ' : ∀ x ∈ Icc xe xc, |χ' x| ≤ N)
    (hχc : |χ xc| ≤ N / P) (hUc : 1 / P ≤ U xc)
    (hUgrow : ∀ x ∈ Icc xe xc, U xc + (xc - x) / Ne ≤ U x)
    (hχcold : ∀ x ∈ Icc 0 xe, |χ x| ≤ N) (hUcold : ∀ x ∈ Icc 0 xe, 1 / 2 ≤ U x) :
    ∀ x ∈ Icc 0 xc, |χ x| ≤ 2 * Ne * N * U x := by
  intro x hx
  have hNe0 : 0 < Ne := by linarith
  rcases le_total x xe with h | h
  · have h1 := hχcold x ⟨hx.1, h⟩
    have h2 := hUcold x ⟨hx.1, h⟩
    have hU0 : 0 ≤ U x := by linarith
    have h3 : N ≤ 2 * N * U x := by nlinarith
    have h4 : 2 * N * U x ≤ 2 * Ne * N * U x := by
      have h5 : 0 ≤ 2 * N * U x := by positivity
      nlinarith
    linarith
  · have hxI : x ∈ Icc xe xc := ⟨h, hx.2⟩
    have hxcI : xc ∈ Icc xe xc := ⟨hxe, le_rfl⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd t ht).hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hχ' t ht) (convex_Icc xe xc) hxcI hxI
    have hxx : (0 : ℝ) ≤ xc - x := by linarith [hx.2]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm x xc, abs_of_nonneg hxx] at hmv
    have hχx : |χ x| ≤ N / P + N * (xc - x) := by
      have := abs_sub_abs_le_abs_sub (χ x) (χ xc)
      linarith
    have hg : (xc - x) / Ne ≤ U x - U xc := by linarith [hUgrow x hxI]
    rw [div_le_iff₀ hNe0] at hg
    have hUc0 : 0 < U xc := lt_of_lt_of_le (by positivity) hUc
    have p1 : N / P ≤ N * U xc := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hUc hN
    have p2 : N * (xc - x) ≤ N * ((U x - U xc) * Ne) := mul_le_mul_of_nonneg_left hg hN
    have p3 : N * U xc ≤ Ne * (N * U xc) := le_mul_of_one_le_left (by positivity) hNe
    have hUx : 0 ≤ U x := by nlinarith
    have p4 : 0 ≤ Ne * N * U x := by positivity
    nlinarith

/-- **Proposition `rc9:amp`, cold fuel in terms of `f`.** Under the hypotheses of
`amp_cold_fuel`, with `U = Lf/β`, `f ≥ 0`, `L ≥ 0` and `β ≥ P/N_β`:
`|χ| ≤ 2N_eN L N_β f/P` on `[0, x_c]`, i.e. `|χ_amp,u| ≤ N(a)f/P`. -/
theorem amp_cold_fuel_f {xe xc N Ne P β L Nβ : ℝ} {χ χ' U f : ℝ → ℝ}
    (hxe : xe ≤ xc) (hN : 0 ≤ N) (hNe : 1 ≤ Ne) (hP : 0 < P) (hL : 0 ≤ L) (hNβ : 0 < Nβ)
    (hβ : P / Nβ ≤ β)
    (hd : ∀ x ∈ Icc xe xc, HasDerivAt χ (χ' x) x) (hχ' : ∀ x ∈ Icc xe xc, |χ' x| ≤ N)
    (hχc : |χ xc| ≤ N / P) (hUc : 1 / P ≤ U xc)
    (hUgrow : ∀ x ∈ Icc xe xc, U xc + (xc - x) / Ne ≤ U x)
    (hχcold : ∀ x ∈ Icc 0 xe, |χ x| ≤ N) (hUcold : ∀ x ∈ Icc 0 xe, 1 / 2 ≤ U x)
    (hUf : ∀ x ∈ Icc 0 xc, U x = L * f x / β) (hf : ∀ x ∈ Icc 0 xc, 0 ≤ f x) :
    ∀ x ∈ Icc 0 xc, |χ x| ≤ 2 * Ne * N * L * Nβ * f x / P := by
  intro x hx
  have h := amp_cold_fuel hxe hN hNe hP hd hχ' hχc hUc hUgrow hχcold hUcold x hx
  have hβ0 : 0 < β := lt_of_lt_of_le (div_pos hP hNβ) hβ
  rw [hUf x hx] at h
  have hinv : 1 / β ≤ Nβ / P := by
    rw [div_le_div_iff₀ hβ0 hP]
    rw [div_le_iff₀ hNβ] at hβ
    linarith
  have hLf : 0 ≤ 2 * Ne * N * (L * f x) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hN) (mul_nonneg hL (hf x hx))
  calc |χ x| ≤ 2 * Ne * N * (L * f x / β) := h
    _ = 2 * Ne * N * (L * f x) * (1 / β) := by ring
    _ ≤ 2 * Ne * N * (L * f x) * (Nβ / P) := mul_le_mul_of_nonneg_left hinv hLf
    _ = 2 * Ne * N * L * Nβ * f x / P := by ring

end ThermoBlowup
