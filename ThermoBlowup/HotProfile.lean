import ThermoBlowup.HotStrip

/-!
# The actual hot profile and the exterior fuel comparison: `hotfuelv5:profile`,
`hotfuelv5:theorem`

* Lemma `hotfuelv5:profile`: `gaussian_tail_power` (`T_a(t^{-q})(x) ≤ a^{-1}x^{-q-1}` for
  `T_ag(x) = e^{ax²/2}∫_x^∞e^{-at²/2}g`), `Tq_hasDerivAt` (`(T_ag)' = axT_ag - g`),
  `Phi_le_one` (`Φ(t) = ∫_0^∞e^{-z-tz²/2}dz ≤ 1`), `log_reaction_deriv` (`r'/r = w₀' + f'/f`).
* Theorem `hotfuelv5:theorem`: `outer_coefficient_positive`
  (`1 - (1 - 1/ρ)^ρ - k_f/2 ≥ 1 - e^{-1} - 1/4 > 0`), `drop_absorption`
  (`(∂_s - ν∂² + a_effx∂ - ε)𝓕 = -Ee^{…}𝓕 ≤ 0`).
-/

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

/-! ### Lemma `hotfuelv5:profile` -/

/-- **Lemma `hotfuelv5:profile`, the elementary Gaussian bound.** For `x, a > 0`, `q ≥ 0`:
`e^{ax²/2}∫_x^∞e^{-at²/2}t^{-q}dt ≤ a^{-1}x^{-q-1}`. -/
theorem gaussian_tail_power {a x q : ℝ} (ha : 0 < a) (hx : 0 < x) (hq : 0 ≤ q) :
    Real.exp (a / 2 * x ^ 2) * ∫ t in Ioi x, Real.exp (-(a / 2) * t ^ 2) * t ^ (-q) ≤
      a⁻¹ * x ^ (-q - 1) := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-(a / 2) * t ^ 2)) (Ioi x) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < a / 2)).integrableOn
  have hle : ∀ t ∈ Ioi x, Real.exp (-(a / 2) * t ^ 2) * t ^ (-q) ≤
      x ^ (-q) * Real.exp (-(a / 2) * t ^ 2) := by
    intro t ht
    have ht0 : x < t := ht
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact Real.rpow_le_rpow_of_nonpos hx ht0.le (by linarith)
  have hint2 : IntegrableOn (fun t : ℝ => Real.exp (-(a / 2) * t ^ 2) * t ^ (-q)) (Ioi x) := by
    refine (hint.const_mul (x ^ (-q))).mono' ?_ ?_
    · exact (ContinuousOn.mul (by fun_prop) (fun t ht => (Real.continuousAt_rpow_const _ _
        (Or.inl (ne_of_gt (lt_trans hx ht)))).continuousWithinAt)).aestronglyMeasurable
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht0 : x < t := ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg (by linarith) _))]
      exact hle t ht
  have h1 := setIntegral_mono_on hint2 (hint.const_mul _) measurableSet_Ioi hle
  rw [integral_const_mul] at h1
  have hm := mills_ratio (c := a / 2) (by positivity) hx
  have hE := Real.exp_pos (a / 2 * x ^ 2)
  have hxq : 0 < x ^ (-q) := Real.rpow_pos_of_pos hx _
  calc Real.exp (a / 2 * x ^ 2) * ∫ t in Ioi x, Real.exp (-(a / 2) * t ^ 2) * t ^ (-q)
      ≤ Real.exp (a / 2 * x ^ 2) * (x ^ (-q) * ∫ t in Ioi x, Real.exp (-(a / 2) * t ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 hE.le
    _ ≤ Real.exp (a / 2 * x ^ 2) * (x ^ (-q) * (Real.exp (-(a / 2) * x ^ 2) / (2 * (a / 2) * x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hxq.le) hE.le
    _ = a⁻¹ * x ^ (-q - 1) := by
        rw [Real.rpow_sub_one hx.ne']
        have hinv : Real.exp (-(a / 2) * x ^ 2) = (Real.exp (a / 2 * x ^ 2))⁻¹ := by
          rw [← Real.exp_neg]; ring_nf
        rw [hinv]
        field_simp

/-- **Lemma `hotfuelv5:profile`, the derivative of `T_a`.** If `g` is continuous and
`e^{-at²/2}g` is integrable on `(0, ∞)`, then `T_ag(x) = e^{ax²/2}∫_x^∞e^{-at²/2}g` has
`(T_ag)' = axT_ag - g`. -/
theorem Tq_hasDerivAt {a x : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hint : Integrable (fun t => Real.exp (-(a / 2) * t ^ 2) * g t)) :
    HasDerivAt (fun x => Real.exp (a / 2 * x ^ 2) * ∫ t in Ioi x, Real.exp (-(a / 2) * t ^ 2) * g t)
      (a * x * (Real.exp (a / 2 * x ^ 2) * ∫ t in Ioi x, Real.exp (-(a / 2) * t ^ 2) * g t) - g x) x := by
  have hc : Continuous fun t => Real.exp (-(a / 2) * t ^ 2) * g t := by fun_prop
  have hsplit : ∀ y, ∫ t in Ioi y, Real.exp (-(a / 2) * t ^ 2) * g t =
      (∫ t in Ioi (0 : ℝ), Real.exp (-(a / 2) * t ^ 2) * g t) -
        ∫ t in (0 : ℝ)..y, Real.exp (-(a / 2) * t ^ 2) * g t := by
    intro y
    have := intervalIntegral.integral_Ioi_sub_Ioi' (μ := volume) (a := 0) (b := y)
      (hint.integrableOn) (hint.integrableOn)
    linarith
  have hF : HasDerivAt (fun y => ∫ t in Ioi y, Real.exp (-(a / 2) * t ^ 2) * g t)
      (-(Real.exp (-(a / 2) * x ^ 2) * g x)) x := by
    have e : (fun y => ∫ t in Ioi y, Real.exp (-(a / 2) * t ^ 2) * g t) =
        fun y => (∫ t in Ioi (0 : ℝ), Real.exp (-(a / 2) * t ^ 2) * g t) -
          ∫ t in (0 : ℝ)..y, Real.exp (-(a / 2) * t ^ 2) * g t := funext hsplit
    rw [e]
    exact (hasDerivAt_const x _).sub (hc.integral_hasStrictDerivAt 0 x).hasDerivAt |>.congr_deriv
      (by ring)
  have hE : HasDerivAt (fun x => Real.exp (a / 2 * x ^ 2))
      (Real.exp (a / 2 * x ^ 2) * (a / 2 * (2 * x))) x := by
    have := ((hasDerivAt_pow 2 x).const_mul (a / 2)).exp
    convert this using 1
    simp
  have h := hE.mul hF
  refine h.congr_deriv ?_
  have e1 : Real.exp (a / 2 * x ^ 2) * Real.exp (-(a / 2) * x ^ 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  linear_combination (-(g x)) * e1

/-- **Lemma `hotfuelv5:profile`, the curvature representation.** For `t ≥ 0`,
`Φ(t) = ∫_0^∞e^{-z-tz²/2}dz ≤ 1`. -/
theorem Phi_le_one {t : ℝ} (ht : 0 ≤ t) :
    ∫ z in Ioi (0 : ℝ), Real.exp (-z - t * z ^ 2 / 2) ≤ 1 := by
  have hle : ∀ z ∈ Ioi (0 : ℝ), Real.exp (-z - t * z ^ 2 / 2) ≤ Real.exp (-1 * z) := by
    intro z _
    apply Real.exp_le_exp.mpr
    have : 0 ≤ t * z ^ 2 := by positivity
    linarith
  have hint : IntegrableOn (fun z : ℝ => Real.exp (-1 * z)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 one_pos
  have hint2 : IntegrableOn (fun z : ℝ => Real.exp (-z - t * z ^ 2 / 2)) (Ioi 0) := by
    refine hint.mono' (by fun_prop : Continuous fun z : ℝ =>
      Real.exp (-z - t * z ^ 2 / 2)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun z hz => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hle z hz
  have h := setIntegral_mono_on hint2 hint measurableSet_Ioi hle
  rw [integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0] at h
  simpa using h

/-- **Lemma `hotfuelv5:profile`, `r'/r = w₀' + f'/f`.** For `r = κe^{w₀}f` (`κ, f > 0`). -/
theorem log_reaction_deriv {w f : ℝ → ℝ} {w' f' κ x : ℝ} (hw : HasDerivAt w w' x)
    (hf : HasDerivAt f f' x) (hf0 : 0 < f x) (hκ : 0 < κ) :
    HasDerivAt (fun x => Real.log (κ * Real.exp (w x) * f x)) (w' + f' / f x) x := by
  have hpos : 0 < κ * Real.exp (w x) * f x := by positivity
  have h := (((hw.exp).const_mul κ).mul hf).log hpos.ne'
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp

/-! ### Theorem `hotfuelv5:theorem` -/

/-- **Theorem `hotfuelv5:theorem`, the outer coefficient.** For `ρ ≥ 1` and `k_f ≤ 1/2`,
`1 - (1 - 1/ρ)^ρ - k_f/2 ≥ 1 - e^{-1} - 1/4 > 0`, so `F̄(s, X_e) ≥ C_Fβ` for large profiles. -/
theorem outer_coefficient_positive {ρ kf : ℝ} (hρ : 1 ≤ ρ) (hkf : kf ≤ 1 / 2) :
    1 - Real.exp (-1) - 1 / 4 ≤ 1 - (1 - 1 / ρ) ^ ρ - kf / 2 ∧ 0 < 1 - Real.exp (-1) - 1 / 4 := by
  have hρ0 : 0 < ρ := by linarith
  have h1 : 0 ≤ 1 - 1 / ρ := by
    rw [sub_nonneg, div_le_one hρ0]; exact hρ
  have h2 : 1 - 1 / ρ ≤ Real.exp (-(1 / ρ)) := by
    have := Real.add_one_le_exp (-(1 / ρ)); linarith
  have h3 : (1 - 1 / ρ) ^ ρ ≤ Real.exp (-(1 / ρ)) ^ ρ := Real.rpow_le_rpow h1 h2 hρ0.le
  have h4 : Real.exp (-(1 / ρ)) ^ ρ = Real.exp (-1) := by
    rw [← Real.exp_mul]; congr 1; field_simp
  have he : Real.exp (-1) < 1 / 2 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  constructor
  · rw [h4] at h3; linarith
  · linarith

/-- **Theorem `hotfuelv5:theorem`, dropping the absorption.** If
`𝓕_s = ν𝓕_xx - a_effx𝓕_x + (ε - A)𝓕` with `A ≥ 0` and `𝓕 ≥ 0`, then
`𝓕_s - ν𝓕_xx + a_effx𝓕_x - ε𝓕 ≤ 0`. -/
theorem drop_absorption {Fs Fxx Fx F ν aeff x ε A : ℝ}
    (heq : Fs = ν * Fxx - aeff * x * Fx + (ε - A) * F) (hA : 0 ≤ A) (hF : 0 ≤ F) :
    Fs - ν * Fxx + aeff * x * Fx - ε * F ≤ 0 := by
  rw [heq]; nlinarith [mul_nonneg hA hF]

end ThermoBlowup
