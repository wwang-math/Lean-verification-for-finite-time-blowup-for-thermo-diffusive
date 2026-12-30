import ThermoBlowup.BurnInter

/-!
# Prepared intermediate rows: `preinterv4:ambient`, `preinterv4:pin`, `preinterv4:sector`,
`preinterv4:transition`

* Lemma `preinterv4:ambient`: `reaction_mass_identity` (`∫_0^Xrm = 2a∫_0^Xm - m(X)w'(X)`, from
  `(mw')' = m(w'' - axw') = m(2a - r)`; letting `X → ∞` gives `∫rm = 2a∫m`), `sqrt_r_v0_chain`.
* Lemma `preinterv4:pin`: `sqrt_split_chain` (`Q ≤ K²u² + gu ⟹ √Q ≤ Ku + √(gu)`, the common-form
  estimate).
* Theorem `preinterv4:sector`: `large_R_chain` (`R ≥ P` turns the `R`-gains into `P`-gains).
* Theorem `preinterv4:transition`: `cauchy_radius_half` (`j!M/(R/2)^j = j!2^jM/R^j`).
-/

open Real Set

namespace ThermoBlowup

/-! ### Lemma `preinterv4:ambient` -/

/-- **Lemma `preinterv4:ambient`, the reaction-mass identity.** If
`w'' - axw' = 2a - r` and `w'(0) = 0`, then
`∫_0^X r e^{-ax²/2} = 2a∫_0^X e^{-ax²/2} - e^{-aX²/2}w'(X)`. -/
theorem reaction_mass_identity {w' w'' r : ℝ → ℝ} {a X : ℝ}
    (hw : ∀ x, HasDerivAt w' (w'' x) x) (hode : ∀ x, w'' x - a * x * w' x = 2 * a - r x)
    (hr : Continuous r) (h0 : w' 0 = 0) :
    ∫ x in (0 : ℝ)..X, r x * Real.exp (-(a * x ^ 2) / 2) =
      2 * a * (∫ x in (0 : ℝ)..X, Real.exp (-(a * x ^ 2) / 2)) -
        Real.exp (-(a * X ^ 2) / 2) * w' X := by
  have hm : ∀ x, HasDerivAt (fun x => Real.exp (-(a * x ^ 2) / 2))
      (Real.exp (-(a * x ^ 2) / 2) * (-(a * x))) x := by
    intro x
    have h := ((((hasDerivAt_pow 2 x).const_mul a).neg).div_const 2).exp
    simp only [Pi.neg_apply] at h
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hd : ∀ x, HasDerivAt (fun x => Real.exp (-(a * x ^ 2) / 2) * w' x)
      (Real.exp (-(a * x ^ 2) / 2) * (2 * a - r x)) x := by
    intro x
    refine ((hm x).mul (hw x)).congr_deriv ?_
    rw [← hode x]
    ring
  have cm : Continuous fun x => Real.exp (-(a * x ^ 2) / 2) := by fun_prop
  have c1 : Continuous fun x => Real.exp (-(a * x ^ 2) / 2) * (2 * a - r x) :=
    cm.mul (continuous_const.sub hr)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (c1.intervalIntegrable 0 X)
  have e : (fun x => Real.exp (-(a * x ^ 2) / 2) * (2 * a - r x)) =
      fun x => 2 * a * Real.exp (-(a * x ^ 2) / 2) - r x * Real.exp (-(a * x ^ 2) / 2) := by
    funext x; ring
  have hsub : ∫ x in (0 : ℝ)..X, (2 * a * Real.exp (-(a * x ^ 2) / 2) -
      r x * Real.exp (-(a * x ^ 2) / 2)) =
      (∫ x in (0 : ℝ)..X, 2 * a * Real.exp (-(a * x ^ 2) / 2)) -
        ∫ x in (0 : ℝ)..X, r x * Real.exp (-(a * x ^ 2) / 2) :=
    intervalIntegral.integral_sub ((continuous_const.mul cm).intervalIntegrable 0 X)
      ((hr.mul cm).intervalIntegrable 0 X)
  have hconst : ∫ x in (0 : ℝ)..X, 2 * a * Real.exp (-(a * x ^ 2) / 2) =
      2 * a * ∫ x in (0 : ℝ)..X, Real.exp (-(a * x ^ 2) / 2) :=
    intervalIntegral.integral_const_mul _ _
  rw [e] at h
  rw [hsub, hconst, h0, mul_zero, sub_zero] at h
  linarith

/-- **Lemma `preinterv4:ambient`.** If `‖√rv₀‖² ≤ S²∫rm` with `S = sup|v₀| ≤ N/R` and
`∫rm ≤ 2a∫m = 2aM`, then `‖√rv₀‖² ≤ (N/R)²·2aM`. -/
theorem sqrt_r_v0_chain {I S N R J a M : ℝ} (hS0 : 0 ≤ S) (hJ0 : 0 ≤ J) (hI : I ≤ S ^ 2 * J) (hS : S ≤ N / R) (hJ : J ≤ 2 * a * M) :
    I ≤ (N / R) ^ 2 * (2 * a * M) := by
  have h1 : S ^ 2 ≤ (N / R) ^ 2 := pow_le_pow_left₀ hS0 hS 2
  have h2 : S ^ 2 * J ≤ (N / R) ^ 2 * (2 * a * M) :=
    mul_le_mul h1 hJ hJ0 (sq_nonneg _)
  linarith

/-! ### Lemma `preinterv4:pin` -/

/-- **Lemma `preinterv4:pin`, the common-form estimate.** If `Q ≤ K²u² + gu` (`K, u, g ≥ 0`), then
`√Q ≤ Ku + √(gu)`. -/
theorem sqrt_split_chain {Q K u g : ℝ} (hK : 0 ≤ K) (hu : 0 ≤ u) (hg : 0 ≤ g)
    (h : Q ≤ K ^ 2 * u ^ 2 + g * u) : √Q ≤ K * u + √(g * u) := by
  have h1 : √Q ≤ √(K ^ 2 * u ^ 2 + g * u) := Real.sqrt_le_sqrt h
  have h2 : √(K ^ 2 * u ^ 2 + g * u) ≤ √(K ^ 2 * u ^ 2) + √(g * u) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hs1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ K ^ 2 * u ^ 2)
    have hs2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ g * u)
    nlinarith [Real.sqrt_nonneg (K ^ 2 * u ^ 2), Real.sqrt_nonneg (g * u)]
  have h3 : √(K ^ 2 * u ^ 2) = K * u := by
    rw [show K ^ 2 * u ^ 2 = (K * u) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  linarith

/-! ### Theorem `preinterv4:sector` -/

/-- **Theorem `preinterv4:sector`, the range `R ≥ P`.** For `0 < P ≤ R`, `N ≥ 0`:
`N/R ≤ N/P`, `N/√(RP) ≤ N/P`, and `(NP)(N/(PR)) ≤ N²/P`. -/
theorem large_R_chain {N P R : ℝ} (hP : 0 < P) (hPR : P ≤ R) (hN : 0 ≤ N) :
    N / R ≤ N / P ∧ N / √(R * P) ≤ N / P ∧ N * P * (N / (P * R)) ≤ N ^ 2 / P := by
  have hR : 0 < R := lt_of_lt_of_le hP hPR
  refine ⟨div_le_div_of_nonneg_left hN hP hPR, ?_, ?_⟩
  · apply div_le_div_of_nonneg_left hN hP
    calc P = √(P * P) := (Real.sqrt_mul_self hP.le).symm
      _ ≤ √(R * P) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hPR hP.le)
  · have e : N * P * (N / (P * R)) = N ^ 2 / R := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) hP hPR

/-! ### Theorem `preinterv4:transition` -/

/-- **Theorem `preinterv4:transition`, the derivative loss.** Cauchy on discs of radius `R/2`:
`j!M/(R/2)^j = j!2^jM/R^j`. -/
theorem cauchy_radius_half {M R : ℝ} (hR : 0 < R) (j : ℕ) :
    (j.factorial : ℝ) * M / (R / 2) ^ j = j.factorial * 2 ^ j * M / R ^ j := by
  rw [div_pow]
  field_simp

end ThermoBlowup
