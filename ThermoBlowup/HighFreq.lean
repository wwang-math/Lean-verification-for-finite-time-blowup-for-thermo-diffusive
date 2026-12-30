import ThermoBlowup.RC9Closure

/-!
# Initial gradients and the high-frequency sector: `hottempgradv5:initialdata`,
`highv4:coefficients`, `highv4:inverse`, `highv4:filtered`

* Proposition `hottempgradv5:initialdata`: `initial_Dv0` (the product rule for
  `v₀ = (χ - 1)(ρB₀ + y_{h,0})`), `initial_Dv0_bound` (`|Dv₀| ≤ CB₀`), `far_lipschitz_margin`.
* Lemma `highv4:coefficients`: `pin_bound` (`|∫ω(Px + d)U| ≤ (S/P)∫|ω|`, the factor `P⁻¹` from
  the physical length of the pin), `sqrt_coefficient_bound` (`√E ≤ √CP`),
  `middle_weight_chain`.
* Lemma `highv4:inverse`: `form_real_part`, `imag_form_bound`
  (`a(1 - d)‖xu‖‖u'‖ ≤ Q_d[u]/√3` for `d ∈ [1/2, 1]`), `rotated_coercivity`,
  `coercive_resolvent_chain` (`‖U‖ ≤ ‖g‖/(cR)`, `Q ≤ ‖g‖²/(c²R)`), `gn_exponent`.
* Proposition `highv4:filtered`: `high_sector_multipliers` (`|P/(z + P)| ≤ P/R`,
  `|zP/(z + P)| ≤ 2P`), `filtered_output_chain`, `prepared_filter_exponent`,
  `burning_filter_exponent`.
-/

open Real Set MeasureTheory

namespace ThermoBlowup

/-! ### Proposition `hottempgradv5:initialdata` -/

/-- **Proposition `hottempgradv5:initialdata`.** For `v₀ = (χ - 1)(c + y_h)` (`c = ρB₀`):
`v₀' = χ'(c + y_h) + (χ - 1)y_h'`. -/
theorem initial_Dv0 {χ χ' y y' : ℝ → ℝ} {c x : ℝ} (hχ : HasDerivAt χ (χ' x) x)
    (hy : HasDerivAt y (y' x) x) :
    HasDerivAt (fun x => (χ x - 1) * (c + y x)) (χ' x * (c + y x) + (χ x - 1) * y' x) x :=
  (hχ.sub_const 1).mul (hy.const_add c)

/-- **Proposition `hottempgradv5:initialdata`, `|Dv₀| ≤ CB₀`.** With `|Dχ| ≤ C`, `|χ - 1| ≤ 1`,
`|y_h| ≤ CB`, `|Dy_h| ≤ C`, `c = ρB`, `B ≥ 1`: `|Dχ(c + y) + (χ - 1)Dy| ≤ (C(ρ + C) + C)B`. -/
theorem initial_Dv0_bound {Dχ χ c y Dy C B ρ : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hDχ : |Dχ| ≤ C) (hχ : |χ - 1| ≤ 1) (hc : c = ρ * B) (hy : |y| ≤ C * B) (hDy : |Dy| ≤ C) :
    |Dχ * (c + y) + (χ - 1) * Dy| ≤ (C * (ρ + C) + C) * B := by
  have h1 : |c + y| ≤ (ρ + C) * B := by
    calc |c + y| ≤ |c| + |y| := abs_add_le _ _
      _ ≤ ρ * B + C * B := by
          rw [hc, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ρ * B)]; linarith
      _ = (ρ + C) * B := by ring
  have h2 : |Dχ * (c + y)| ≤ C * ((ρ + C) * B) := by
    rw [abs_mul]; exact mul_le_mul hDχ h1 (abs_nonneg _) hC
  have h3 : |(χ - 1) * Dy| ≤ C * B := by
    rw [abs_mul]
    calc |χ - 1| * |Dy| ≤ 1 * C := mul_le_mul hχ hDy (abs_nonneg _) zero_le_one
      _ ≤ C * B := by nlinarith
  calc |Dχ * (c + y) + (χ - 1) * Dy| ≤ |Dχ * (c + y)| + |(χ - 1) * Dy| := abs_add_le _ _
    _ ≤ (C * (ρ + C) + C) * B := by nlinarith

/-- **Proposition `hottempgradv5:initialdata`, the far margin.** If `log B + E ≤ 5B/4`, then
`B ≤ e^{5B/4 - E}` (i.e. `δ₀Ξ₀^{5/2} ≫ B₀`). -/
theorem far_lipschitz_margin {B E : ℝ} (hB : 0 < B) (h : Real.log B + E ≤ 5 * B / 4) :
    B ≤ Real.exp (5 * B / 4 - E) := by
  calc B = Real.exp (Real.log B) := (Real.exp_log hB).symm
    _ ≤ Real.exp (5 * B / 4 - E) := Real.exp_le_exp.mpr (by linarith)

/-! ### Lemma `highv4:coefficients` -/

/-- **Lemma `highv4:coefficients`, equation `highv4:pinbounds`.** For `P > 0` and `|U| ≤ S` on
`[α, β]`: `|∫_α^βω(Px + d)U(x)dx| ≤ (S/P)∫_{Pα+d}^{Pβ+d}|ω|`. -/
theorem pin_bound {ω U : ℝ → ℝ} {α β P d S : ℝ} (hαβ : α ≤ β) (hP : 0 < P)
    (hω : Continuous ω) (hU : Continuous U) (hS : ∀ x ∈ Icc α β, |U x| ≤ S) :
    |∫ x in α..β, ω (P * x + d) * U x| ≤ S / P * ∫ y in P * α + d..P * β + d, |ω y| := by
  have c1 : Continuous fun x => |ω (P * x + d) * U x| := by fun_prop
  have c2 : Continuous fun x => |ω (P * x + d)| * S := by fun_prop
  have h1 : |∫ x in α..β, ω (P * x + d) * U x| ≤ ∫ x in α..β, |ω (P * x + d)| * S := by
    calc |∫ x in α..β, ω (P * x + d) * U x| ≤ ∫ x in α..β, |ω (P * x + d) * U x| :=
          intervalIntegral.abs_integral_le_integral_abs hαβ
      _ ≤ ∫ x in α..β, |ω (P * x + d)| * S := by
          apply intervalIntegral.integral_mono_on hαβ (c1.intervalIntegrable _ _)
            (c2.intervalIntegrable _ _)
          intro x hx
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hS x hx) (abs_nonneg _)
  have h2 : ∫ x in α..β, |ω (P * x + d)| * S = S / P * ∫ y in P * α + d..P * β + d, |ω y| := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_mul_add (fun y => |ω y|) hP.ne' d, smul_eq_mul]
    ring
  linarith

/-- **Lemma `highv4:coefficients`, `‖C_r‖ ≤ CP`.** `E ≤ CP²` gives `√E ≤ √CP`. -/
theorem sqrt_coefficient_bound {E C P : ℝ} (hC : 0 ≤ C) (hP : 0 ≤ P) (hE : E ≤ C * P ^ 2) :
    √E ≤ √C * P := by
  calc √E ≤ √(C * P ^ 2) := Real.sqrt_le_sqrt hE
    _ = √C * P := by rw [Real.sqrt_mul hC, Real.sqrt_sq hP]

/-- **Lemma `highv4:coefficients`, the middle interval.** With `s = √a`, `Pm(1) ≤ Ks` and
`∫mEx²|f'|² ≤ Cm(1)P³`: `a^{-1/4}(Cm(1)P³)^{1/2} = √(CmP³)/√s ≤ √(CK)P`. -/
theorem middle_weight_chain {s m P C K : ℝ} (hs : 0 < s) (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hmP : m * P ≤ K * s) : √(C * m * P ^ 3) / √s ≤ √(C * K) * P := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hs)]
  have h1 : C * m * P ^ 3 ≤ C * K * P ^ 2 * s := by
    have := mul_le_mul_of_nonneg_left hmP (mul_nonneg hC (sq_nonneg P))
    nlinarith
  calc √(C * m * P ^ 3) ≤ √(C * K * P ^ 2 * s) := Real.sqrt_le_sqrt h1
    _ = √(C * K) * P * √s := by
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ C * K * P ^ 2) s,
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ C * K) (P ^ 2), Real.sqrt_sq hP]

/-! ### Lemma `highv4:inverse` -/

/-- **Lemma `highv4:inverse`, equation `highv4:formidentities`, the real part.** The drift
contributes `-a(1 - d)‖u‖²/2` and the constant `-da/2`, total `Q_d - (a/2)‖u‖²`. -/
theorem form_real_part (a d Q u2 : ℝ) :
    Q - a * (1 - d) / 2 * u2 - d * a / 2 * u2 = Q - a / 2 * u2 := by ring

/-- **Lemma `highv4:inverse`, equation `highv4:formidentities`, the imaginary part.** For
`d ∈ [1/2, 1]`, `a ≥ 0`: `a(1 - d)XY ≤ (1/√3)(dY² + a²(2 - d)X²/4)` with `X = ‖xu‖`,
`Y = ‖u'‖`. -/
theorem imag_form_bound {a d X Y : ℝ} (hd1 : 1 / 2 ≤ d) (hd2 : d ≤ 1) :
    a * (1 - d) * X * Y ≤ 1 / √3 * (d * Y ^ 2 + a ^ 2 * (2 - d) / 4 * X ^ 2) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hd : 0 < d := by linarith
  have hdisc : 0 ≤ d * (2 - d) - 3 * (1 - d) ^ 2 := by nlinarith
  have e : 4 * d * (d * Y ^ 2 - √3 * (1 - d) * Y * (a * X) + (2 - d) / 4 * (a * X) ^ 2) =
      (2 * d * Y - √3 * (1 - d) * (a * X)) ^ 2 +
        (a * X) ^ 2 * (d * (2 - d) - 3 * (1 - d) ^ 2) := by
    linear_combination (-(1 - d) ^ 2 * (a * X) ^ 2) * h3
  have key : 0 ≤ 4 * d * (d * Y ^ 2 - √3 * (1 - d) * Y * (a * X) + (2 - d) / 4 * (a * X) ^ 2) := by
    rw [e]; exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hdisc)
  have key2 : 0 ≤ d * Y ^ 2 - √3 * (1 - d) * Y * (a * X) + (2 - d) / 4 * (a * X) ^ 2 :=
    (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 4 * d)).mp key
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hs3]
  nlinarith

/-- **Lemma `highv4:inverse`, the rotated form.** With `Re⟨Hu,u⟩ = Q - A`, `|Im⟨Hu,u⟩| ≤ Q/√3`,
`τ ≥ R` and `|σ| ≤ R/4`, the rotation by `π/4` gives
`(σ + Re) + (τ + Im) ≥ (1 - 1/√3)Q + (3/4)R - A`. -/
theorem rotated_coercivity {σ τ R re im Q A : ℝ} (hre : re = Q - A) (him : |im| ≤ Q / √3)
    (hτ : R ≤ τ) (hσ : |σ| ≤ R / 4) :
    (1 - 1 / √3) * Q + 3 / 4 * R - A ≤ (σ + re) + (τ + im) := by
  have h1 := (abs_le.mp him).1
  have h2 := (abs_le.mp hσ).1
  have e : (1 - 1 / √3) * Q = Q - Q / √3 := by ring
  rw [hre, e]
  linarith

/-- **Lemma `highv4:inverse`, equation `highv4:energy`.** `c(Q + R‖U‖²) ≤ ‖g‖‖U‖` gives
`‖U‖ ≤ ‖g‖/(cR)` and `Q ≤ ‖g‖²/(c²R)` (so `‖U'‖ ≤ CR^{-1/2}‖g‖`). -/
theorem coercive_resolvent_chain {c R Q u g : ℝ} (hc : 0 < c) (hR : 0 < R) (hQ : 0 ≤ Q)
    (hu : 0 ≤ u) (hg : 0 ≤ g) (h : c * (Q + R * u ^ 2) ≤ g * u) :
    u ≤ g / (c * R) ∧ Q ≤ g ^ 2 / (c ^ 2 * R) := by
  have h1 : c * R * u * u ≤ g * u := by nlinarith [mul_nonneg hc.le hQ]
  have hu1 : u ≤ g / (c * R) := by
    rcases hu.eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · rw [le_div_iff₀ (by positivity)]
      have := le_of_mul_le_mul_right h1 hpos
      linarith
  refine ⟨hu1, ?_⟩
  have hRu : 0 ≤ c * (R * u ^ 2) := mul_nonneg hc.le (mul_nonneg hR.le (sq_nonneg u))
  have h2 : c * Q ≤ g * u := by nlinarith
  have h3 : g * u ≤ g * (g / (c * R)) := mul_le_mul_of_nonneg_left hu1 hg
  have h4 : c * Q * (c * R) ≤ g ^ 2 := by
    have := mul_le_mul_of_nonneg_right (h2.trans h3) (by positivity : (0 : ℝ) ≤ c * R)
    have e : g * (g / (c * R)) * (c * R) = g ^ 2 := by field_simp
    linarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- **Lemma `highv4:inverse`, equation `highv4:mixed`.** `√(R⁻¹R^{-1/2}) = R^{-3/4}`. -/
theorem gn_exponent {R : ℝ} (hR : 0 < R) :
    √(R⁻¹ * R ^ (-((1 : ℝ) / 2))) = R ^ (-((3 : ℝ) / 4)) := by
  rw [show R⁻¹ = R ^ (-1 : ℝ) by rw [Real.rpow_neg_one], ← Real.rpow_add hR, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hR.le]
  congr 1
  norm_num

/-! ### Proposition `highv4:filtered` -/

/-- **Proposition `highv4:filtered`, the multipliers.** For `P > 0` and `P ≤ R = |Im z|`:
`|P/(z + P)| ≤ P/R` and `|zP/(z + P)| ≤ 2P`. -/
theorem high_sector_multipliers {z : ℂ} {P : ℝ} (hP : 0 < P) (hR : P ≤ |z.im|) :
    ‖(P : ℂ) / (z + P)‖ ≤ P / |z.im| ∧ ‖z * P / (z + P)‖ ≤ 2 * P := by
  have him : |z.im| ≤ ‖z + P‖ := by
    have := Complex.abs_im_le_norm (z + (P : ℂ))
    rwa [Complex.add_im, Complex.ofReal_im, add_zero] at this
  have hR0 : 0 < |z.im| := lt_of_lt_of_le hP hR
  have hzP : 0 < ‖z + P‖ := lt_of_lt_of_le hR0 him
  constructor
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP]
    exact div_le_div_of_nonneg_left hP.le hR0 him
  · rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP, div_le_iff₀ hzP]
    have h1 : ‖z‖ ≤ ‖z + P‖ + P := by
      have h := norm_sub_le (z + (P : ℂ)) (P : ℂ)
      rwa [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP] at h
    have h2 : ‖z‖ ≤ 2 * ‖z + P‖ := by linarith [hR.trans him]
    nlinarith [mul_le_mul_of_nonneg_right h2 hP.le]

/-- **Proposition `highv4:filtered`, `‖W_g‖ + |k_g| + |v_g| ≤ C‖R_g‖`.** With `|ℓR| ≤ (C/P)‖R‖`,
`‖F_a‖ ≤ CP`, `|k| ≤ |ℓR|`, `|v| ≤ 2P|ℓR|`, `‖W‖ ≤ ‖R‖ + |k|‖F_a‖` and `P ≥ 1`. -/
theorem filtered_output_chain {nR lR nF k v W P C : ℝ} (hP : 1 ≤ P) (hC : 0 ≤ C) (hnR : 0 ≤ nR)
    (hl : |lR| ≤ C / P * nR) (hF : nF ≤ C * P) (hk : |k| ≤ |lR|) (hv : |v| ≤ 2 * P * |lR|)
    (hW : W ≤ nR + |k| * nF) (hnF : 0 ≤ nF) : W + |k| + |v| ≤ (1 + C ^ 2 + 3 * C) * nR := by
  have hP0 : 0 < P := by linarith
  have hk' : |k| ≤ C / P * nR := hk.trans hl
  have h1 : |k| * nF ≤ C ^ 2 * nR := by
    have := mul_le_mul hk' hF hnF (by positivity)
    have e : C / P * nR * (C * P) = C ^ 2 * nR := by field_simp
    linarith
  have h2 : C / P * nR ≤ C * nR := mul_le_mul_of_nonneg_right (div_le_self hC hP) hnR
  have h3 : |v| ≤ 2 * C * nR := by
    have := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * P)
    have e : 2 * P * (C / P * nR) = 2 * C * nR := by field_simp
    linarith
  nlinarith

/-- **Proposition `highv4:filtered`, equation `highv4:prepared-filter`.**
`P^{-3/2}(P²/R)^{3/4} = R^{-3/4}`. -/
theorem prepared_filter_exponent {P R : ℝ} (hP : 0 < P) (hR : 0 < R) :
    P ^ (-((3 : ℝ) / 2)) * (P ^ 2 / R) ^ ((3 : ℝ) / 4) = R ^ (-((3 : ℝ) / 4)) := by
  have h1 : (P ^ 2 / R) ^ ((3 : ℝ) / 4) = P ^ ((3 : ℝ) / 2) / R ^ ((3 : ℝ) / 4) := by
    rw [Real.div_rpow (by positivity) hR.le]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le]
    norm_num
  have hP32 : 0 < P ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hP _
  rw [h1, Real.rpow_neg hP.le, Real.rpow_neg hR.le, mul_div_assoc', inv_mul_cancel₀ hP32.ne',
    one_div]

/-- **Proposition `highv4:filtered`, equation `highv4:burning-filter`.**
`P·P^{1/2}R^{-3/4} = (P²/R)^{3/4}`. -/
theorem burning_filter_exponent {P R : ℝ} (hP : 0 < P) (hR : 0 < R) :
    P * (P ^ ((1 : ℝ) / 2) * R ^ (-((3 : ℝ) / 4))) = (P ^ 2 / R) ^ ((3 : ℝ) / 4) := by
  have h1 : (P ^ 2 / R) ^ ((3 : ℝ) / 4) = P ^ ((3 : ℝ) / 2) / R ^ ((3 : ℝ) / 4) := by
    rw [Real.div_rpow (by positivity) hR.le]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le]
    norm_num
  have h2 : P * P ^ ((1 : ℝ) / 2) = P ^ ((3 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hP, Real.rpow_one]
  rw [h1, ← mul_assoc, h2, Real.rpow_neg hR.le]
  exact (div_eq_mul_inv _ _).symm

end ThermoBlowup
