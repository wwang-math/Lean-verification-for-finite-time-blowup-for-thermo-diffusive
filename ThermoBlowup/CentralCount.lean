import ThermoBlowup.LowAnnulus

/-!
# The central count and the fixed low annulus: `centralv4:pole-count`, `centralv4:two`,
`fixedlowv4:localized`, `fixedlowv4:resolvent`

* Lemma `centralv4:pole-count`: `jacobson_inverse` (`(I - BA)⁻¹ = I + B(I - AB)⁻¹A`, the `AB/BA`
  identity).
* Theorem `centralv4:two`: `quadratic_near_one` (`|(1 - b)(1 - 2b) - 1| ≤ 3|b| + 2|b|²`),
  `central_disc_numeric` (`< 1/16` for `|b| ≤ 1/64`), `cout_in_disc`, `disc_excludes_zero`.
* Lemma `fixedlowv4:localized`: `K_factorization` (`𝒦 = Γ(I - EΦ) = (ΓT)Φ`),
  `gaussian_conj_derivative` (`(e^{-ax²/4}u)' = e^{-ax²/4}(u' - (ax/2)u)`),
  `gaussian_conj_square`, `gaussian_flux_derivative` (the integration-by-parts flux).
* Theorem `fixedlowv4:resolvent`: `column_row_cancel` (the factor `P^{1/2}` cancels),
  `riesz_projection_bound` (`‖(2πi)⁻¹∮R‖ ≤ ρa·sup‖R‖`).
-/

open Real Set Metric

namespace ThermoBlowup

/-! ### Lemma `centralv4:pole-count` -/

/-- **Lemma `centralv4:pole-count`, the `AB/BA` identity.** In any ring, if `J` inverts `1 - ab`
on both sides, then `1 + bJa` inverts `1 - ba` on both sides. -/
theorem jacobson_inverse {R : Type*} [Ring R] {a b J : R} (h1 : (1 - a * b) * J = 1)
    (h2 : J * (1 - a * b) = 1) :
    (1 - b * a) * (1 + b * J * a) = 1 ∧ (1 + b * J * a) * (1 - b * a) = 1 := by
  constructor
  · have e : (1 - b * a) * (1 + b * J * a) = 1 - b * a + b * ((1 - a * b) * J) * a := by noncomm_ring
    rw [e, h1]; noncomm_ring
  · have e : (1 + b * J * a) * (1 - b * a) = 1 - b * a + b * (J * (1 - a * b)) * a := by noncomm_ring
    rw [e, h2]; noncomm_ring

/-! ### Theorem `centralv4:two` -/

/-- **Theorem `centralv4:two`.** `|(1 - b)(1 - 2b) - 1| ≤ 3|b| + 2|b|²`. -/
theorem quadratic_near_one (b : ℂ) : ‖(1 - b) * (1 - 2 * b) - 1‖ ≤ 3 * ‖b‖ + 2 * ‖b‖ ^ 2 := by
  have e : (1 - b) * (1 - 2 * b) - 1 = -(3 * b) + 2 * b ^ 2 := by ring
  rw [e]
  calc ‖-(3 * b) + 2 * b ^ 2‖ ≤ ‖-(3 * b)‖ + ‖2 * b ^ 2‖ := norm_add_le _ _
    _ = 3 * ‖b‖ + 2 * ‖b‖ ^ 2 := by
        rw [norm_neg, norm_mul, norm_mul, norm_pow]; norm_num

/-- **Theorem `centralv4:two`.** For `|b| ≤ 1/64`: `3|b| + 2|b|² < 1/16`. -/
theorem central_disc_numeric {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 64) : 3 * t + 2 * t ^ 2 < 1 / 16 := by
  nlinarith

/-- **Theorem `centralv4:two`, the loop lies in `D_*`.** If `‖w - 1‖ ≤ 1/8` and `c_* > 0`, then
`‖c_*w - c_*‖ ≤ c_*/4`. -/
theorem cout_in_disc {w : ℂ} {cs : ℝ} (hcs : 0 < cs) (hw : ‖w - 1‖ ≤ 1 / 8) :
    ‖(cs : ℂ) * w - cs‖ ≤ cs / 4 := by
  have e : (cs : ℂ) * w - cs = cs * (w - 1) := by ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcs]
  nlinarith [norm_nonneg (w - 1)]

/-- **Theorem `centralv4:two`, `D_*` does not meet zero.** If `‖c - c_*‖ ≤ c_*/4` with `c_* > 0`,
then `‖c‖ ≥ 3c_*/4 > 0`. -/
theorem disc_excludes_zero {c : ℂ} {cs : ℝ} (hcs : 0 < cs) (hc : ‖c - cs‖ ≤ cs / 4) :
    3 * cs / 4 ≤ ‖c‖ ∧ c ≠ 0 := by
  have h := norm_sub_norm_le (cs : ℂ) c
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcs, norm_sub_rev] at h
  have h1 : 3 * cs / 4 ≤ ‖c‖ := by linarith
  refine ⟨h1, fun h0 => ?_⟩
  rw [h0, norm_zero] at h1
  linarith

/-! ### Lemma `fixedlowv4:localized` -/

/-- **Lemma `fixedlowv4:localized`, equation `fixedlowv4:Kidentity`.** If `TΦ = 1 - EΦ`
(`T = z - 𝒜_ν - μ`), then `𝒦 = Γ(1 - EΦ) = (ΓT)Φ`. -/
theorem K_factorization {R : Type*} [Ring R] {T Φ E Γ : R} (h : T * Φ = 1 - E * Φ) :
    Γ * (1 - E * Φ) = (Γ * T) * Φ := by
  rw [mul_assoc, h]

/-- **Lemma `fixedlowv4:localized`, the conjugated derivative.**
`(e^{-ax²/4}u)' = e^{-ax²/4}(u' - (ax/2)u)`. -/
theorem gaussian_conj_derivative {u u' : ℝ → ℝ} {a x : ℝ} (hu : HasDerivAt u (u' x) x) :
    HasDerivAt (fun x => Real.exp (-(a * x ^ 2) / 4) * u x)
      (Real.exp (-(a * x ^ 2) / 4) * (u' x - a * x / 2 * u x)) x := by
  have h1 : HasDerivAt (fun x => Real.exp (-(a * x ^ 2) / 4))
      (Real.exp (-(a * x ^ 2) / 4) * (-(a * (2 * x)) / 4)) x := by
    have h := ((((hasDerivAt_pow 2 x).const_mul a).neg).div_const 4).exp
    simp only [Pi.neg_apply] at h
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  refine (h1.mul hu).congr_deriv ?_
  ring

/-- **Lemma `fixedlowv4:localized`, the square.** `(e^{-ax²/4}(u' - (ax/2)u))² =
e^{-ax²/2}(u'² - axuu' + (a²x²/4)u²)`. -/
theorem gaussian_conj_square (a x u u' : ℝ) :
    (Real.exp (-(a * x ^ 2) / 4) * (u' - a * x / 2 * u)) ^ 2 =
      Real.exp (-(a * x ^ 2) / 2) * (u' ^ 2 - a * x * u * u' + a ^ 2 * x ^ 2 / 4 * u ^ 2) := by
  have e : Real.exp (-(a * x ^ 2) / 4) ^ 2 = Real.exp (-(a * x ^ 2) / 2) := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [mul_pow, e]
  ring

/-- **Lemma `fixedlowv4:localized`, the flux.** With `m = e^{-ax²/2}`:
`(xmu²)' = mu²(1 - ax²) + 2xmuu'`, so `-axmuu' = (a/2)[mu²(1 - ax²) - (xmu²)']`, which integrates
to `‖v'‖² = ‖u'‖²_X + (a/2)‖u‖²_X - (a²/4)‖xu‖²_X`. -/
theorem gaussian_flux_derivative {u u' : ℝ → ℝ} {a x : ℝ} (hu : HasDerivAt u (u' x) x) :
    HasDerivAt (fun x => x * Real.exp (-(a * x ^ 2) / 2) * u x ^ 2)
      (Real.exp (-(a * x ^ 2) / 2) * u x ^ 2 * (1 - a * x ^ 2) +
        2 * x * Real.exp (-(a * x ^ 2) / 2) * u x * u' x) x := by
  have hm : HasDerivAt (fun x => Real.exp (-(a * x ^ 2) / 2))
      (Real.exp (-(a * x ^ 2) / 2) * (-(a * (2 * x)) / 2)) x := by
    have h := ((((hasDerivAt_pow 2 x).const_mul a).neg).div_const 2).exp
    simp only [Pi.neg_apply] at h
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hu2 : HasDerivAt (fun x => u x ^ 2) (2 * u x * u' x) x := by
    refine (hu.pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  refine (((hasDerivAt_id' x).mul hm).mul hu2).congr_deriv ?_
  simp only [Pi.mul_apply]
  ring

/-! ### Theorem `fixedlowv4:resolvent` -/

/-- **Theorem `fixedlowv4:resolvent`, the cancellation of `P^{1/2}`.** With `‖h‖ ≤ K√P‖g‖` and the
column `‖Φ√r‖ ≤ N/√P`: `(N/√P)(K√P) = NK`. -/
theorem column_row_cancel {N K P : ℝ} (hP : 0 < P) : N / √P * (K * √P) = N * K := by
  have hs : 0 < √P := Real.sqrt_pos.mpr hP
  field_simp

/-- **Theorem `fixedlowv4:resolvent`, the Riesz projection.** If `‖f‖ ≤ C` on the circle
`|z - c| = R`, then `‖(2πi)⁻¹∮f‖ ≤ RC`; with `R = ρa` and `C = N(a)` the projection is
`≤ ρaN(a)`. -/
theorem riesz_projection_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {c : ℂ} {R C : ℝ} (hR : 0 ≤ R) (hf : ∀ z ∈ sphere c R, ‖f z‖ ≤ C) :
    ‖(2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), f z‖ ≤ R * C :=
  circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR hf

end ThermoBlowup
