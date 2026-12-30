import ThermoBlowup.BurnLow

/-!
# Agmon estimates and the intermediate frame rows: `agmonv4:scalar`, `agmonv4:physical`,
`agmonv4:coupled`, `interframev4:kernel`, `interframev4:prepared`

* Theorem `agmonv4:scalar`: `agmon_absorb` (the exponential-weight perturbation
  `κ²R‖u‖² + 2κ√R‖u‖‖u'‖` is absorbed by the rotated coercivity once `κ²(1 + 2/c) ≤ c_δ/2`).
* Corollary `agmonv4:physical`: `gaussian_factor_compact` (`√(m(y)/m(x)) ≤ e^{aB|x-y|/2}` on
  `[0, B]`), `agmon_absorb_gaussian`, `agmon_row_chain` (`R^{-1/2}·4/(c√R) = 4/(cR)`).
* Corollary `agmonv4:coupled`: `reaction_absorb_high` (`CP² ≤ (c/2)R` for `R ≥ (2C/c)P²`).
* Lemma `interframev4:kernel`: `weighted_kernel_pointwise`
  (`|𝓕|²/m(y) ≤ K²R(1 + y)⁴e^{-2c√R|x-y|}/m(x)`).
* Corollary `interframev4:prepared`: `exp_dominates_sqrt`, `prepared_tail_absorb`.
-/

open Real Set

namespace ThermoBlowup

/-! ### Theorem `agmonv4:scalar` -/

/-- **Theorem `agmonv4:scalar`, the Agmon absorption.** With `s = √R`, `Q ≥ u'²`, `c > 0`,
`κ ≥ 0` and `κ²(1 + 2/c) ≤ c_δ/2`:
`cQ + (c_δs² - Ca)u² - (κ²s²u² + 2κsuu') ≥ (c/2)Q + (c_δs²/2 - Ca)u²`. -/
theorem agmon_absorb {c cδ κ s u u' Q Ca : ℝ} (hc : 0 < c) (hQ : u' ^ 2 ≤ Q)
    (hκ : κ ^ 2 * (1 + 2 / c) ≤ cδ / 2) :
    c / 2 * Q + (cδ * s ^ 2 / 2 - Ca) * u ^ 2 ≤
      c * Q + (cδ * s ^ 2 - Ca) * u ^ 2 - (κ ^ 2 * s ^ 2 * u ^ 2 + 2 * κ * s * u * u') := by
  have amgm : 2 * κ * s * u * u' ≤ c / 2 * u' ^ 2 + 2 / c * (κ * s * u) ^ 2 := by
    have h := sq_nonneg (c / 2 * u' - κ * s * u)
    have e : c / 2 * u' ^ 2 + 2 / c * (κ * s * u) ^ 2 - 2 * κ * s * u * u' =
        2 / c * (c / 2 * u' - κ * s * u) ^ 2 := by field_simp; ring
    have : 0 ≤ 2 / c * (c / 2 * u' - κ * s * u) ^ 2 := by positivity
    linarith
  have h1 : κ ^ 2 * s ^ 2 * u ^ 2 + 2 / c * (κ * s * u) ^ 2 ≤ cδ / 2 * s ^ 2 * u ^ 2 := by
    have e : κ ^ 2 * s ^ 2 * u ^ 2 + 2 / c * (κ * s * u) ^ 2 = κ ^ 2 * (1 + 2 / c) * (s ^ 2 * u ^ 2) := by
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hκ (by positivity : (0 : ℝ) ≤ s ^ 2 * u ^ 2)
    linarith
  nlinarith

/-! ### Corollary `agmonv4:physical` -/

/-- **Corollary `agmonv4:physical`, the Gaussian factor on a compact set.** For `x, y ∈ [0, B]`
and `a ≥ 0`: `√(m(y)/m(x)) = √(e^{-ay²/2}/e^{-ax²/2}) ≤ e^{aB|x-y|/2}`. -/
theorem gaussian_factor_compact {a B x y : ℝ} (ha : 0 ≤ a) (hx : x ∈ Icc 0 B) (hy : y ∈ Icc 0 B) :
    √(Real.exp (-(a * y ^ 2) / 2) / Real.exp (-(a * x ^ 2) / 2)) ≤ Real.exp (a * B * |x - y| / 2) := by
  rw [← Real.exp_sub, Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  have h1 : x ^ 2 - y ^ 2 ≤ |x - y| * (2 * B) := by
    have e : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
    rw [e]
    calc (x - y) * (x + y) ≤ |(x - y) * (x + y)| := le_abs_self _
      _ = |x - y| * (x + y) := by
          rw [abs_mul, abs_of_nonneg (by linarith [hx.1, hy.1] : (0 : ℝ) ≤ x + y)]
      _ ≤ |x - y| * (2 * B) := mul_le_mul_of_nonneg_left (by linarith [hx.2, hy.2]) (abs_nonneg _)
  have := mul_le_mul_of_nonneg_left h1 ha
  nlinarith

/-- **Corollary `agmonv4:physical`, absorption in half the Agmon exponent.** If `aB ≤ c√R` and
`d ≥ 0`, then `e^{aBd/2}e^{-c√Rd} ≤ e^{-c√Rd/2}`. -/
theorem agmon_absorb_gaussian {a B c sR d : ℝ} (hd : 0 ≤ d) (h : a * B ≤ c * sR) :
    Real.exp (a * B * d / 2) * Real.exp (-(c * sR * d)) ≤ Real.exp (-(c * sR * d / 2)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_right h hd
  nlinarith

/-- **Corollary `agmonv4:physical`, the compact row.** `CR^{-1/2}·(2/k)` with `k = c√R/2` is
`4C/(cR)`. -/
theorem agmon_row_chain {C c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    C / √R * (2 / (c * √R / 2)) = 4 * C / (c * R) := by
  have hs : 0 < √R := Real.sqrt_pos.mpr hR
  have hss : √R * √R = R := Real.mul_self_sqrt hR.le
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-2 * C * c) * hss

/-! ### Corollary `agmonv4:coupled` -/

/-- **Corollary `agmonv4:coupled`.** The reaction matrix (`≤ CP²`) is absorbed by `(c/2)R` once
`R ≥ (2C/c)P²`. -/
theorem reaction_absorb_high {C c P R : ℝ} (hc : 0 < c) (hR : 2 * C / c * P ^ 2 ≤ R) :
    C * P ^ 2 ≤ c / 2 * R := by
  have := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ c / 2)
  have e : c / 2 * (2 * C / c * P ^ 2) = C * P ^ 2 := by field_simp
  linarith

/-! ### Lemma `interframev4:kernel` -/

/-- **Lemma `interframev4:kernel`, equation `interframev4:weighted`.** From
`|𝓕| ≤ K√R(1 + y)²√(m(y)/m(x))e^{-c√R|x-y|}` (`m > 0`):
`|𝓕|²/m(y) ≤ K²R(1 + y)⁴e^{-2c√R|x-y|}/m(x)`. -/
theorem weighted_kernel_pointwise {F K R y mx my e : ℝ} (hR : 0 ≤ R) (hmx : 0 < mx) (hmy : 0 < my)
    (hF : |F| ≤ K * √R * (1 + y) ^ 2 * √(my / mx) * e) :
    F ^ 2 / my ≤ K ^ 2 * R * (1 + y) ^ 4 * e ^ 2 / mx := by
  have h1 : F ^ 2 ≤ (K * √R * (1 + y) ^ 2 * √(my / mx) * e) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hF 2
  have e1 : (K * √R * (1 + y) ^ 2 * √(my / mx) * e) ^ 2 =
      K ^ 2 * R * (1 + y) ^ 4 * e ^ 2 * (my / mx) := by
    rw [show (K * √R * (1 + y) ^ 2 * √(my / mx) * e) ^ 2 =
      K ^ 2 * (√R) ^ 2 * (1 + y) ^ 4 * e ^ 2 * (√(my / mx)) ^ 2 by ring,
      Real.sq_sqrt hR, Real.sq_sqrt (by positivity)]
  rw [e1] at h1
  rw [div_le_div_iff₀ hmy hmx]
  have e2 : K ^ 2 * R * (1 + y) ^ 4 * e ^ 2 * (my / mx) * mx = K ^ 2 * R * (1 + y) ^ 4 * e ^ 2 * my := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right h1 hmx.le]

/-! ### Corollary `interframev4:prepared` -/

/-- **Corollary `interframev4:prepared`.** For `y ≥ 0`: `y²/2 ≤ e^y`; so `√t ≤ e^{ct/4}` once
`c²t²/32 ≥ √t`. -/
theorem exp_dominates_sqrt {c t : ℝ} (hct : 0 ≤ c * t) (h : √t ≤ (c * t / 4) ^ 2 / 2) :
    √t ≤ Real.exp (c * t / 4) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ c * t / 4)
  have h2 : 0 ≤ 1 + c * t / 4 := by positivity
  linarith

/-- **Corollary `interframev4:prepared`, the separated tail.** If `A + B ≤ ct/2` and `√t ≤ e^B`,
then `e^A√te^{-ct/2} ≤ 1`: the exponential absorbs `e^{Ca}` and the quarter-power loss. -/
theorem prepared_tail_absorb {A B c t : ℝ} (h1 : A + B ≤ c * t / 2) (h2 : √t ≤ Real.exp B) :
    Real.exp A * √t * Real.exp (-(c * t / 2)) ≤ 1 := by
  have h3 : Real.exp A * √t * Real.exp (-(c * t / 2)) ≤
      Real.exp A * Real.exp B * Real.exp (-(c * t / 2)) := by
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have h4 : Real.exp A * Real.exp B * Real.exp (-(c * t / 2)) ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    linarith
  linarith

end ThermoBlowup
