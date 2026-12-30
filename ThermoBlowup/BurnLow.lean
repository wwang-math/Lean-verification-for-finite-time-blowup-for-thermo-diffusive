import ThermoBlowup.FastTransfer

/-!
# Burning inputs on the fixed low contour and the prepared gain: `burnlowv4:scalar`,
`burnlowv4:frame`, `burnlowv4:theorem`, `prelowv4:theorem`

* Lemma `burnlowv4:scalar`: `hot_reaction_tail` (`r = P²q_βf ≤ C²P^{2-k}` beyond the hot cut),
  `reaction_mass_chain` (`∫r dx = P∫V_βdη ≤ CP`).
* Lemma `burnlowv4:frame`: `frame_ibp` (the integration by parts behind the free-frame identity,
  `∫_0^R(G + yG')Y = -∫_0^R yGY'` when `Y(R) = 0`).
* Theorem `burnlowv4:theorem`: `burning_source_v0` (for the burning source `C_rh`,
  `Γg_v + LΓEΦg_u = L·B(Φ√Eh)`).
* Theorem `prelowv4:theorem`: `local_weight_bound` (`m(x) ≥ m(1)e^{-C(2+C)/2}` on
  `|x - 1| ≤ C/a`), with `column_row_cancel`.
-/

open Real Set

namespace ThermoBlowup

/-! ### Lemma `burnlowv4:scalar` -/

/-- **Lemma `burnlowv4:scalar`, equation `burnlowv4:tails`.** With `q_β ≤ C(1 + x)⁻²`,
`f ≤ CP^{-k}(1 + x)^{1/4}` (`x ≥ 0`, `P > 0`): `P²q_βf ≤ C²P^{2-k}`. -/
theorem hot_reaction_tail {q f C P k x : ℝ} (hP : 0 < P) (hx : 0 ≤ x) (hC : 0 ≤ C) (hq0 : 0 ≤ q)
    (hq : q ≤ C / (1 + x) ^ 2) (hf : f ≤ C * P ^ (-k) * (1 + x) ^ ((1 : ℝ) / 4)) :
    P ^ 2 * q * f ≤ C ^ 2 * P ^ (2 - k) := by
  have h1x : 1 ≤ 1 + x := by linarith
  have hr : (1 + x) ^ ((1 : ℝ) / 4) ≤ (1 + x) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
  have hr2 : (1 + x) ^ (2 : ℝ) = (1 + x) ^ 2 := by norm_cast
  have hPk : 0 ≤ P ^ (-k) := (Real.rpow_pos_of_pos hP _).le
  have hf' : f ≤ C * P ^ (-k) * (1 + x) ^ 2 := by
    rw [← hr2]
    exact hf.trans (mul_le_mul_of_nonneg_left hr (by positivity))
  rcases le_or_gt f 0 with hf0 | hf0
  · have : P ^ 2 * q * f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hf0
    have : 0 ≤ C ^ 2 * P ^ (2 - k) := by positivity
    linarith
  have h2 : q * f ≤ C / (1 + x) ^ 2 * (C * P ^ (-k) * (1 + x) ^ 2) :=
    mul_le_mul hq hf' hf0.le (by positivity)
  have e : C / (1 + x) ^ 2 * (C * P ^ (-k) * (1 + x) ^ 2) = C ^ 2 * P ^ (-k) := by
    field_simp
  have e2 : P ^ 2 * P ^ (-k) = P ^ (2 - k) := by
    rw [sub_eq_add_neg, Real.rpow_add hP]; norm_cast
  calc P ^ 2 * q * f = P ^ 2 * (q * f) := by ring
    _ ≤ P ^ 2 * (C ^ 2 * P ^ (-k)) := by rw [← e]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = C ^ 2 * P ^ (2 - k) := by rw [← e2]; ring

/-- **Lemma `burnlowv4:scalar`, the total reaction mass.** With `r = P²V_β` and `dx = dη/P`:
`∫r dx = P²(I/P) = PI ≤ CP` when `I = ∫V_βdη ≤ C`. -/
theorem reaction_mass_chain {I C P : ℝ} (hP : 0 < P) (hI : I ≤ C) : P ^ 2 * (I / P) ≤ C * P := by
  have e : P ^ 2 * (I / P) = P * I := by field_simp
  rw [e]
  nlinarith

/-! ### Lemma `burnlowv4:frame` -/

/-- **Lemma `burnlowv4:frame`, the integration by parts.** If `Y(R) = 0` and the derivatives are
continuous, then `∫_0^R(G + yG')Y = -∫_0^R yGY'`; the boundary terms vanish at `0` by the factor
`y` and at `R` by the support of `Y`. -/
theorem frame_ibp {G G' Y Y' : ℝ → ℝ} {R : ℝ} (hG : ∀ y, HasDerivAt G (G' y) y)
    (hY : ∀ y, HasDerivAt Y (Y' y) y) (hGc : Continuous G') (hYc : Continuous Y') (hYR : Y R = 0) :
    ∫ y in (0 : ℝ)..R, (G y + y * G' y) * Y y = -∫ y in (0 : ℝ)..R, y * G y * Y' y := by
  have cG : Continuous G := continuous_iff_continuousAt.mpr fun t => (hG t).continuousAt
  have cY : Continuous Y := continuous_iff_continuousAt.mpr fun t => (hY t).continuousAt
  have hd : ∀ y, HasDerivAt (fun y => y * G y * Y y)
      ((G y + y * G' y) * Y y + y * G y * Y' y) y := by
    intro y
    exact (((hasDerivAt_id' y).mul (hG y)).mul (hY y)).congr_deriv
      (by simp only [Pi.mul_apply]; ring)
  have c1 : Continuous fun y => (G y + y * G' y) * Y y := by fun_prop
  have c2 : Continuous fun y => y * G y * Y' y := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    ((c1.add c2).intervalIntegrable 0 R)
  rw [intervalIntegral.integral_add (c1.intervalIntegrable 0 R) (c2.intervalIntegrable 0 R),
    hYR] at h
  simp only [mul_zero, zero_mul, sub_zero] at h
  linarith

/-! ### Theorem `burnlowv4:theorem` -/

section Burning

variable {𝕜 M : Type*} [Field 𝕜] [AddCommGroup M] [Module 𝕜 M]

/-- **Theorem `burnlowv4:theorem`, the burning source.** For `g_u = -s`, `g_v = Ls`
(`s = √Eh`) and `Γ(x - EΦx) = B(Φx)` (`𝒦 = BΦ`): `Γg_v + LΓEΦg_u = L·B(Φs)`, so
`v₀ = ν⁻¹BY` with `Y = Φ√Eh`. -/
theorem burning_source_v0 (Φ Γ E B : M →ₗ[𝕜] M) (L : 𝕜) (s : M)
    (hK : ∀ x, Γ (x - E (Φ x)) = B (Φ x)) :
    Γ (L • s) + L • Γ (E (Φ (-s))) = L • B (Φ s) := by
  rw [← hK, map_neg, map_neg, map_neg, map_smul, map_sub, smul_sub, smul_neg]
  abel

end Burning

/-! ### Theorem `prelowv4:theorem` -/

/-- **Theorem `prelowv4:theorem`, the local weight.** For `|x - 1| ≤ C/a` (`a ≥ 1`, `C ≥ 0`):
`e^{-ax²/2} ≥ e^{-a/2}e^{-C(2 + C)/2}`, so `m(x)^{-1/2} ≤ N√P` from `Pm(1) ≍ √a`. -/
theorem local_weight_bound {a x C : ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C) (hx : |x - 1| ≤ C / a) :
    Real.exp (-(a / 2)) * Real.exp (-(C * (2 + C) / 2)) ≤ Real.exp (-(a * x ^ 2) / 2) := by
  have ha0 : 0 < a := by linarith
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : |x + 1| ≤ 2 + C := by
    have : |x + 1| ≤ |x - 1| + 2 := by
      calc |x + 1| = |(x - 1) + 2| := by ring_nf
        _ ≤ |x - 1| + |(2 : ℝ)| := abs_add_le _ _
        _ = |x - 1| + 2 := by norm_num
    have hCa : C / a ≤ C := div_le_self hC ha
    linarith
  have h2 : a * |x - 1| ≤ C := by
    have := mul_le_mul_of_nonneg_left hx ha0.le
    rwa [mul_div_cancel₀ _ ha0.ne'] at this
  have h3 : a * (x ^ 2 - 1) ≤ C * (2 + C) := by
    have e : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
    have h4 : a * (x ^ 2 - 1) ≤ a * |x - 1| * |x + 1| := by
      rw [e, mul_assoc]
      have := le_abs_self ((x - 1) * (x + 1))
      rw [abs_mul] at this
      exact mul_le_mul_of_nonneg_left this ha0.le
    have h5 : a * |x - 1| * |x + 1| ≤ C * (2 + C) :=
      mul_le_mul h2 h1 (abs_nonneg _) hC
    linarith
  nlinarith

end ThermoBlowup
