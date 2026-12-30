import ThermoBlowup.SectorCoupled

/-!
# Intermediate and transition burning rows: `burninterv4:scalar`, `burninterv4:theorem`,
`burntransitionv4:scalar`, `burntransitionv4:rows`, `burncompactv4:rows`

* Lemma `burninterv4:scalar`: `burning_energy_chain` (`c(‖√Eu‖² + R‖u‖²) ≤ ‖h‖‖√Eu‖` gives
  `‖√Eu‖ ≤ ‖h‖/c` and `‖u‖² ≤ ‖h‖²/(c²R)`, equation `burninterv4:energy-E`).
* Theorem `burninterv4:theorem`: `filter_derivatives` (`∂[P/(z + P)] = -P/(z + P)²`,
  `∂[-P/(z + P)²] = 2P/(z + P)³`), `filter_power_bound` (`P/(c(P + R))^{j+1} ≤ c^{-(j+1)}R^{-j}`).
* Lemma `burntransitionv4:scalar`: `robin_ibp` (`-∫u''u = ∫u'² + θu(α)²` under
  `u'(α) = θu(α)`, `u(β) = 0`).
* Theorem `burntransitionv4:rows`: `shifted_norm_lower` (`|z + P| ≥ (P + |z|)/6` for
  `Re z ≥ -P/2`), `central_subtraction_small` (`a^{1/2}/R ≤ R^{-1/2}` for `R ≥ a`).
* Corollary `burncompactv4:rows`: `thin_strip_distance` (`|ζ - 1| ≥ 1/2`, `|ζ - 2| ≥ 3/2` for
  `|Re ζ| ≤ 1/2`).
-/

open Real Set

namespace ThermoBlowup

/-! ### Lemma `burninterv4:scalar` -/

/-- **Lemma `burninterv4:scalar`, equation `burninterv4:energy-E`.** If
`c(e² + Ru²) ≤ he` (`e = ‖√Eu‖`, `u = ‖u‖`, `h = ‖h‖`, all `≥ 0`, `c, R > 0`), then `e ≤ h/c`
and `u² ≤ h²/(c²R)`. -/
theorem burning_energy_chain {c R e u h : ℝ} (hc : 0 < c) (hR : 0 < R) (he : 0 ≤ e)
    (hh : 0 ≤ h) (H : c * (e ^ 2 + R * u ^ 2) ≤ h * e) : e ≤ h / c ∧ u ^ 2 ≤ h ^ 2 / (c ^ 2 * R) := by
  have hRu : 0 ≤ R * u ^ 2 := by positivity
  have h1 : c * e ^ 2 ≤ h * e := by nlinarith
  have he' : e ≤ h / c := by
    rcases he.eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · rw [le_div_iff₀ hc]
      have := le_of_mul_le_mul_right (by nlinarith : c * e * e ≤ h * e) hpos
      linarith
  refine ⟨he', ?_⟩
  have h2 : c * (R * u ^ 2) ≤ h * e := by nlinarith [mul_nonneg hc.le (sq_nonneg e)]
  have h3 : h * e ≤ h * (h / c) := mul_le_mul_of_nonneg_left he' hh
  rw [le_div_iff₀ (by positivity)]
  have h4 : c * (R * u ^ 2) * c ≤ h * (h / c) * c := mul_le_mul_of_nonneg_right (h2.trans h3) hc.le
  have e1 : h * (h / c) * c = h ^ 2 := by field_simp
  nlinarith

/-! ### Theorem `burninterv4:theorem` -/

/-- **Theorem `burninterv4:theorem`, the rational filter.** For `z + P ≠ 0`:
`∂_z[P/(z + P)] = -P/(z + P)²` and `∂_z[-P/(z + P)²] = 2P/(z + P)³`. -/
theorem filter_derivatives {P z : ℂ} (hz : z + P ≠ 0) :
    HasDerivAt (fun w => P / (w + P)) (-P / (z + P) ^ 2) z ∧
      HasDerivAt (fun w => -P / (w + P) ^ 2) (2 * P / (z + P) ^ 3) z := by
  have hd : HasDerivAt (fun w : ℂ => w + P) 1 z := (hasDerivAt_id z).add_const P
  constructor
  · have h := (hasDerivAt_const z P).div hd hz
    refine h.congr_deriv ?_
    field_simp
    ring
  · have hz2 : (z + P) ^ 2 ≠ 0 := pow_ne_zero 2 hz
    have hp : HasDerivAt (fun w : ℂ => (w + P) ^ 2) (2 * (z + P)) z := by
      have h := hd.pow 2
      refine h.congr_deriv ?_
      simp
    have h := (hasDerivAt_const z (-P)).div hp hz2
    refine h.congr_deriv ?_
    field_simp
    ring

/-- **Theorem `burninterv4:theorem`, the filter derivatives.** If `‖z + P‖ ≥ c(P + R)` with
`c, P, R > 0`, then `P/(c(P + R))^{j+1} ≤ (1/c)^{j+1}/R^j`. -/
theorem filter_power_bound {P R c : ℝ} (hP : 0 < P) (hR : 0 < R) (hc : 0 < c) (j : ℕ) :
    P / (c * (P + R)) ^ (j + 1) ≤ (1 / c) ^ (j + 1) / R ^ j := by
  have h1 : P * R ^ j ≤ (P + R) ^ (j + 1) := by
    rw [pow_succ']
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ hR.le (by linarith) j) (by positivity)
      (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_pow, one_div_pow]
  have hcj : 0 < c ^ (j + 1) := by positivity
  rw [show (1 : ℝ) / c ^ (j + 1) * (c ^ (j + 1) * (P + R) ^ (j + 1)) = (P + R) ^ (j + 1) by
    field_simp]
  linarith

/-! ### Lemma `burntransitionv4:scalar` -/

/-- **Lemma `burntransitionv4:scalar`, the Robin form.** If `u'(α) = θu(α)` and `u(β) = 0`, then
`-∫_α^βu''u = ∫_α^βu'² + θu(α)²`. -/
theorem robin_ibp {u u' u'' : ℝ → ℝ} {α β θ : ℝ} (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (u'' x) x) (hc : Continuous u'') (hrob : u' α = θ * u α)
    (hβ : u β = 0) :
    -∫ x in α..β, u'' x * u x = (∫ x in α..β, u' x ^ 2) + θ * u α ^ 2 := by
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have cu' : Continuous u' := continuous_iff_continuousAt.mpr fun t => (hu' t).continuousAt
  have hd : ∀ x, HasDerivAt (fun x => u' x * u x) (u'' x * u x + u' x ^ 2) x := by
    intro x
    exact ((hu' x).mul (hu x)).congr_deriv (by ring)
  have c1 : Continuous fun x => u'' x * u x := hc.mul cu
  have c2 : Continuous fun x => u' x ^ 2 := cu'.pow 2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((c1.add c2).intervalIntegrable α β)
  rw [intervalIntegral.integral_add (c1.intervalIntegrable α β) (c2.intervalIntegrable α β),
    hβ, hrob] at h
  linarith

/-! ### Theorem `burntransitionv4:rows` -/

/-- **Theorem `burntransitionv4:rows`, the filter denominator.** If `Re z ≥ -P/2` and `P > 0`,
then `|z + P| ≥ (P + |z|)/6`. -/
theorem shifted_norm_lower {z : ℂ} {P : ℝ} (hP : 0 < P) (hre : -(P / 2) ≤ z.re) :
    (P + ‖z‖) / 6 ≤ ‖z + P‖ := by
  have h1 : P / 2 ≤ ‖z + P‖ := by
    have h := Complex.abs_re_le_norm (z + (P : ℂ))
    have e : (z + (P : ℂ)).re = z.re + P := by simp
    rw [e] at h
    have := le_abs_self (z.re + P)
    linarith
  have h2 : ‖z‖ - P ≤ ‖z + P‖ := by
    have h := norm_sub_norm_le z (-(P : ℂ))
    rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP] at h
    linarith
  rcases le_or_gt ‖z‖ (2 * P) with h | h
  · linarith
  · linarith

/-- **Theorem `burntransitionv4:rows`, the central subtraction.** For `0 < a ≤ R`:
`√a/R ≤ 1/√R`. -/
theorem central_subtraction_small {a R : ℝ} (ha : 0 < a) (haR : a ≤ R) : √a / R ≤ 1 / √R := by
  have hR : 0 < R := lt_of_lt_of_le ha haR
  have hsR : 0 < √R := Real.sqrt_pos.mpr hR
  rw [div_le_div_iff₀ hR hsR, one_mul]
  have h1 : √a ≤ √R := Real.sqrt_le_sqrt haR
  have h2 : √R * √R = R := Real.mul_self_sqrt hR.le
  nlinarith

/-! ### Corollary `burncompactv4:rows` -/

/-- **Corollary `burncompactv4:rows`, the thin strip avoids the frame roots.** If
`|Re ζ| ≤ 1/2`, then `|ζ - 1| ≥ 1/2` and `|ζ - 2| ≥ 3/2`. -/
theorem thin_strip_distance {ζ : ℂ} (h : |ζ.re| ≤ 1 / 2) : 1 / 2 ≤ ‖ζ - 1‖ ∧ 3 / 2 ≤ ‖ζ - 2‖ := by
  have hr := abs_le.mp h
  constructor
  · have h1 := Complex.abs_re_le_norm (ζ - 1)
    have e : (ζ - 1).re = ζ.re - 1 := by simp
    rw [e] at h1
    have := neg_abs_le (ζ.re - 1)
    linarith [abs_sub_comm (ζ.re) 1, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - ζ.re)]
  · have h1 := Complex.abs_re_le_norm (ζ - 2)
    have e : (ζ - 2).re = ζ.re - 2 := by simp
    rw [e] at h1
    have := neg_abs_le (ζ.re - 2)
    linarith

end ThermoBlowup
