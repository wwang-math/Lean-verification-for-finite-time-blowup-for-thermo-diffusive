/-
Copyright (c) 2026. All rights reserved.

# Differentiating a moving Gaussian norm (`weakgaugev4:theorem`)

For columns `v(β, ·)` with a locally uniform polynomial envelope
`|v|, |∂_βv| ≤ C(1 + x)^M` and a `C¹` Gaussian rate `a(β) ≥ a_min > 0` with `|ȧ| ≤ C`, the squared
Gaussian norm `n(β)² = ∫_0^∞ v(β, x)²e^{-a(β)x²/2}dx` is differentiable with
`(n²)˙ = ∫_0^∞(2vv̇ - (ȧ/2)x²v²)e^{-ax²/2}` (`gaussNormSq_hasDerivAt`, dominated differentiation;
the derivative of the moving Gaussian density is `gauss_density_sq_deriv`). Hence the normalized
column `v/n` is differentiable wherever `n > 0` (`gaussNormalized_hasDerivAt`): the qualitative
`C¹` construction of the normalization `n(β)` in Lemma `weakgaugev4:theorem`.
-/
import ThermoBlowup.WeakGauge

open Real MeasureTheory Set Filter Topology

namespace ThermoBlowup

/-- `(1 + x)^k ≤ 2^k(1 + x^k)` for `x ≥ 0`. -/
lemma one_add_pow_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : (1 + x) ^ k ≤ 2 ^ k * (1 + x ^ k) := by
  rcases le_total x 1 with h | h
  · calc (1 + x) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ ≤ 2 ^ k * (1 + x ^ k) := by
          have : 0 ≤ x ^ k := pow_nonneg hx k
          nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]
  · calc (1 + x) ^ k ≤ (2 * x) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ = 2 ^ k * x ^ k := mul_pow 2 x k
      _ ≤ 2 ^ k * (1 + x ^ k) := by
          have : (0 : ℝ) ≤ 2 ^ k := by positivity
          nlinarith

/-- Polynomial times Gaussian is integrable on the half-line. -/
lemma integrableOn_poly_gauss {b : ℝ} (hb : 0 < b) (k : ℕ) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ k * Real.exp (-b * x ^ 2)) (Ioi 0) := by
  have h1 := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := (k : ℝ)) (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith)
  have h0 := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := (0 : ℝ)) (by norm_num)
  refine ((h0.add h1).const_mul (2 ^ k)).mono' ?_ ?_
  · exact ((by fun_prop : Continuous fun x : ℝ => (1 + x) ^ k * Real.exp (-b * x ^ 2))
      ).aestronglyMeasurable.restrict
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx0 : 0 < x := hx
    simp only [Pi.add_apply, Real.rpow_zero, Real.rpow_natCast]
    rw [Real.norm_of_nonneg (by positivity)]
    have := one_add_pow_le k hx0.le
    have he := Real.exp_pos (-b * x ^ 2)
    calc (1 + x) ^ k * Real.exp (-b * x ^ 2) ≤ 2 ^ k * (1 + x ^ k) * Real.exp (-b * x ^ 2) :=
          mul_le_mul_of_nonneg_right this he.le
      _ = 2 ^ k * (1 * Real.exp (-b * x ^ 2) + x ^ k * Real.exp (-b * x ^ 2)) := by ring

/-- **The derivative of a squared moving Gaussian norm.** -/
theorem gaussNormSq_hasDerivAt {v vd : ℝ → ℝ → ℝ} {A Ad : ℝ → ℝ} {β₀ ε C amin : ℝ} {M : ℕ}
    (hε : 0 < ε) (hamin : 0 < amin)
    (hA : ∀ β ∈ Metric.ball β₀ ε, HasDerivAt A (Ad β) β)
    (hApos : ∀ β ∈ Metric.ball β₀ ε, amin ≤ A β) (hAd : ∀ β ∈ Metric.ball β₀ ε, |Ad β| ≤ C)
    (hv : ∀ x, 0 < x → ∀ β ∈ Metric.ball β₀ ε, HasDerivAt (fun β => v β x) (vd β x) β)
    (hvb : ∀ x, 0 < x → ∀ β ∈ Metric.ball β₀ ε, |v β x| ≤ C * (1 + x) ^ M)
    (hvdb : ∀ x, 0 < x → ∀ β ∈ Metric.ball β₀ ε, |vd β x| ≤ C * (1 + x) ^ M)
    (hvm : ∀ β, AEStronglyMeasurable (v β) (volume.restrict (Ioi 0)))
    (hvdm : AEStronglyMeasurable (vd β₀) (volume.restrict (Ioi 0))) :
    HasDerivAt (fun β => ∫ x in Ioi 0, v β x ^ 2 * Real.exp (-(A β * x ^ 2 / 2)))
      (∫ x in Ioi 0, (2 * v β₀ x * vd β₀ x - Ad β₀ / 2 * x ^ 2 * v β₀ x ^ 2) *
        Real.exp (-(A β₀ * x ^ 2 / 2))) β₀ := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hAd β₀ (Metric.mem_ball_self hε))
  set F : ℝ → ℝ → ℝ := fun β x => v β x ^ 2 * Real.exp (-(A β * x ^ 2 / 2)) with hF
  set F' : ℝ → ℝ → ℝ := fun β x => (2 * v β x * vd β x - Ad β / 2 * x ^ 2 * v β x ^ 2) *
    Real.exp (-(A β * x ^ 2 / 2)) with hF'
  set b := amin / 2 with hb
  have hbpos : 0 < b := by positivity
  -- the Gaussian factor is dominated uniformly near `β₀`
  have hexp : ∀ β ∈ Metric.ball β₀ ε, ∀ x : ℝ, Real.exp (-(A β * x ^ 2 / 2)) ≤
      Real.exp (-b * x ^ 2) := by
    intro β hβ x
    apply Real.exp_le_exp.mpr
    have := hApos β hβ
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    rw [hb]; nlinarith
  set bound : ℝ → ℝ := fun x => (2 * C ^ 2 + C ^ 3 / 2) * ((1 + x) ^ (2 * M + 2) *
    Real.exp (-b * x ^ 2)) with hbound
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    (integrableOn_poly_gauss hbpos (2 * M + 2)).const_mul _
  have hball : Metric.ball β₀ ε ∈ 𝓝 β₀ := Metric.ball_mem_nhds β₀ hε
  have hexpc : ∀ β, Continuous fun x : ℝ => Real.exp (-(A β * x ^ 2 / 2)) := fun β => by fun_prop
  have hF_meas : ∀ᶠ β in 𝓝 β₀, AEStronglyMeasurable (F β) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun β => ((hvm β).pow 2).mul (hexpc β).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' β₀) (volume.restrict (Ioi 0)) := by
    have h1 : AEStronglyMeasurable (fun x => 2 * v β₀ x * vd β₀ x) (volume.restrict (Ioi 0)) :=
      ((hvm β₀).const_mul 2).mul hvdm
    have h2 : AEStronglyMeasurable (fun x => Ad β₀ / 2 * x ^ 2 * v β₀ x ^ 2)
        (volume.restrict (Ioi 0)) :=
      ((by fun_prop : Continuous fun x : ℝ => Ad β₀ / 2 * x ^ 2).aestronglyMeasurable).mul
        ((hvm β₀).pow 2)
    exact (h1.sub h2).mul (hexpc β₀).aestronglyMeasurable
  -- pointwise bounds for `x > 0`
  have hpoly : ∀ x : ℝ, 0 < x → (1 + x) ^ M * (1 + x) ^ M * x ^ 2 ≤ (1 + x) ^ (2 * M + 2) := by
    intro x hx
    have h1 : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx.le (by linarith) 2
    calc (1 + x) ^ M * (1 + x) ^ M * x ^ 2 ≤ (1 + x) ^ M * (1 + x) ^ M * (1 + x) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 + x) ^ (2 * M + 2) := by ring
  have hpoly' : ∀ x : ℝ, 0 < x → (1 + x) ^ M * (1 + x) ^ M ≤ (1 + x) ^ (2 * M + 2) := by
    intro x hx
    have h1 : (1 : ℝ) ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith)
    calc (1 + x) ^ M * (1 + x) ^ M = (1 + x) ^ M * (1 + x) ^ M * 1 := by ring
      _ ≤ (1 + x) ^ M * (1 + x) ^ M * (1 + x) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 + x) ^ (2 * M + 2) := by ring
  have h_bound : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ β ∈ Metric.ball β₀ ε,
      ‖F' β x‖ ≤ bound x := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx β hβ
    have hx0 : 0 < x := hx
    have hv1 := hvb x hx0 β hβ
    have hv2 := hvdb x hx0 β hβ
    have hA1 := hAd β hβ
    have he := hexp β hβ x
    have hep := Real.exp_pos (-(A β * x ^ 2 / 2))
    have hPx : 0 ≤ (1 + x) ^ M := by positivity
    rw [hF', Real.norm_eq_abs, abs_mul, abs_of_pos hep]
    have hterm : |2 * v β x * vd β x - Ad β / 2 * x ^ 2 * v β x ^ 2| ≤
        (2 * C ^ 2 + C ^ 3 / 2) * (1 + x) ^ (2 * M + 2) := by
      have t1 : |2 * v β x * vd β x| ≤ 2 * C ^ 2 * ((1 + x) ^ M * (1 + x) ^ M) := by
        rw [abs_mul, abs_mul, abs_two]
        have := mul_le_mul hv1 hv2 (abs_nonneg _) (by positivity)
        nlinarith
      have t2 : |Ad β / 2 * x ^ 2 * v β x ^ 2| ≤
          C ^ 3 / 2 * ((1 + x) ^ M * (1 + x) ^ M * x ^ 2) := by
        rw [abs_mul, abs_mul, abs_div, abs_two, abs_of_nonneg (sq_nonneg x), abs_pow]
        have hv12 : |v β x| ^ 2 ≤ (C * (1 + x) ^ M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hv1 2
        have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
        calc |Ad β| / 2 * x ^ 2 * |v β x| ^ 2 ≤ C / 2 * x ^ 2 * (C * (1 + x) ^ M) ^ 2 := by
              gcongr
          _ = C ^ 3 / 2 * ((1 + x) ^ M * (1 + x) ^ M * x ^ 2) := by ring
      have t1' := mul_le_mul_of_nonneg_left (hpoly' x hx0) (by positivity : (0 : ℝ) ≤ 2 * C ^ 2)
      have t2' := mul_le_mul_of_nonneg_left (hpoly x hx0) (by positivity : (0 : ℝ) ≤ C ^ 3 / 2)
      calc |2 * v β x * vd β x - Ad β / 2 * x ^ 2 * v β x ^ 2|
          ≤ |2 * v β x * vd β x| + |Ad β / 2 * x ^ 2 * v β x ^ 2| := abs_sub _ _
        _ ≤ 2 * C ^ 2 * (1 + x) ^ (2 * M + 2) + C ^ 3 / 2 * (1 + x) ^ (2 * M + 2) := by
            linarith
        _ = (2 * C ^ 2 + C ^ 3 / 2) * (1 + x) ^ (2 * M + 2) := by ring
    calc |2 * v β x * vd β x - Ad β / 2 * x ^ 2 * v β x ^ 2| * Real.exp (-(A β * x ^ 2 / 2))
        ≤ (2 * C ^ 2 + C ^ 3 / 2) * (1 + x) ^ (2 * M + 2) * Real.exp (-b * x ^ 2) :=
          mul_le_mul hterm he hep.le (by positivity)
      _ = bound x := by simp only [hbound]; ring
  have h_diff : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ β ∈ Metric.ball β₀ ε,
      HasDerivAt (fun β => F β x) (F' β x) β := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx β hβ
    have h1 := hv x hx β hβ
    have h2 : HasDerivAt (fun β => -(A β * x ^ 2 / 2)) (-(Ad β * x ^ 2 / 2)) β :=
      (((hA β hβ).mul_const (x ^ 2)).div_const 2).neg
    have h3 := (h1.pow 2).mul h2.exp
    simp only [hF, hF']
    convert h3 using 1
    simp only [Nat.cast_ofNat, Pi.pow_apply]
    ring
  have hF_int : Integrable (F β₀) (volume.restrict (Ioi 0)) := by
    refine ((integrableOn_poly_gauss hbpos (2 * M)).const_mul (C ^ 2)).mono'
      (hF_meas.self_of_nhds) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx0 : 0 < x := hx
    have hv1 := hvb x hx0 β₀ (Metric.mem_ball_self hε)
    have he := hexp β₀ (Metric.mem_ball_self hε) x
    have hep := Real.exp_pos (-(A β₀ * x ^ 2 / 2))
    rw [hF, Real.norm_eq_abs, abs_mul, abs_of_pos hep, abs_pow]
    have hv12 : |v β₀ x| ^ 2 ≤ (C * (1 + x) ^ M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hv1 2
    calc |v β₀ x| ^ 2 * Real.exp (-(A β₀ * x ^ 2 / 2)) ≤
          (C * (1 + x) ^ M) ^ 2 * Real.exp (-b * x ^ 2) := mul_le_mul hv12 he hep.le (by positivity)
      _ = C ^ 2 * ((1 + x) ^ (2 * M) * Real.exp (-b * x ^ 2)) := by ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int hF'_meas h_bound
    hbound_int h_diff).2

/-- The pointwise bound on the derivative integrand. -/
lemma gauss_integrand_bound {C amin a ad v vd x : ℝ} {M : ℕ} (hx : 0 < x) (hC : 0 ≤ C)
    (hA : amin ≤ a) (hAd : |ad| ≤ C) (hv : |v| ≤ C * (1 + x) ^ M)
    (hvd : |vd| ≤ C * (1 + x) ^ M) :
    ‖(2 * v * vd - ad / 2 * x ^ 2 * v ^ 2) * Real.exp (-(a * x ^ 2 / 2))‖ ≤
      (2 * C ^ 2 + C ^ 3 / 2) * ((1 + x) ^ (2 * M + 2) * Real.exp (-(amin / 2) * x ^ 2)) := by
  have he : Real.exp (-(a * x ^ 2 / 2)) ≤ Real.exp (-(amin / 2) * x ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    nlinarith
  have hep := Real.exp_pos (-(a * x ^ 2 / 2))
  have hPx : 0 ≤ (1 + x) ^ M := by positivity
  have hpoly : (1 + x) ^ M * (1 + x) ^ M * x ^ 2 ≤ (1 + x) ^ (2 * M + 2) := by
    have h1 : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx.le (by linarith) 2
    calc (1 + x) ^ M * (1 + x) ^ M * x ^ 2 ≤ (1 + x) ^ M * (1 + x) ^ M * (1 + x) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 + x) ^ (2 * M + 2) := by ring
  have hpoly' : (1 + x) ^ M * (1 + x) ^ M ≤ (1 + x) ^ (2 * M + 2) := by
    have h1 : (1 : ℝ) ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith)
    calc (1 + x) ^ M * (1 + x) ^ M = (1 + x) ^ M * (1 + x) ^ M * 1 := by ring
      _ ≤ (1 + x) ^ M * (1 + x) ^ M * (1 + x) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 + x) ^ (2 * M + 2) := by ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hep]
  have t1 : |2 * v * vd| ≤ 2 * C ^ 2 * ((1 + x) ^ M * (1 + x) ^ M) := by
    rw [abs_mul, abs_mul, abs_two]
    have := mul_le_mul hv hvd (abs_nonneg _) (by positivity)
    nlinarith
  have t2 : |ad / 2 * x ^ 2 * v ^ 2| ≤ C ^ 3 / 2 * ((1 + x) ^ M * (1 + x) ^ M * x ^ 2) := by
    rw [abs_mul, abs_mul, abs_div, abs_two, abs_of_nonneg (sq_nonneg x), abs_pow]
    have hv12 : |v| ^ 2 ≤ (C * (1 + x) ^ M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hv 2
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    calc |ad| / 2 * x ^ 2 * |v| ^ 2 ≤ C / 2 * x ^ 2 * (C * (1 + x) ^ M) ^ 2 := by gcongr
      _ = C ^ 3 / 2 * ((1 + x) ^ M * (1 + x) ^ M * x ^ 2) := by ring
  have t1' := mul_le_mul_of_nonneg_left hpoly' (by positivity : (0 : ℝ) ≤ 2 * C ^ 2)
  have t2' := mul_le_mul_of_nonneg_left hpoly (by positivity : (0 : ℝ) ≤ C ^ 3 / 2)
  have hterm : |2 * v * vd - ad / 2 * x ^ 2 * v ^ 2| ≤
      (2 * C ^ 2 + C ^ 3 / 2) * (1 + x) ^ (2 * M + 2) := by
    calc |2 * v * vd - ad / 2 * x ^ 2 * v ^ 2| ≤ |2 * v * vd| + |ad / 2 * x ^ 2 * v ^ 2| :=
          abs_sub _ _
      _ ≤ 2 * C ^ 2 * (1 + x) ^ (2 * M + 2) + C ^ 3 / 2 * (1 + x) ^ (2 * M + 2) := by linarith
      _ = (2 * C ^ 2 + C ^ 3 / 2) * (1 + x) ^ (2 * M + 2) := by ring
  calc |2 * v * vd - ad / 2 * x ^ 2 * v ^ 2| * Real.exp (-(a * x ^ 2 / 2))
      ≤ (2 * C ^ 2 + C ^ 3 / 2) * (1 + x) ^ (2 * M + 2) * Real.exp (-(amin / 2) * x ^ 2) :=
        mul_le_mul hterm he hep.le (by positivity)
    _ = _ := by ring

/-- **The derivative of the squared Gaussian norm is continuous**, so `n²` and (where `n > 0`)
`n` and the normalized column are `C¹`: dominated continuity with the same envelope. -/
theorem gaussNormSq_deriv_continuousAt {v vd : ℝ → ℝ → ℝ} {A Ad : ℝ → ℝ} {β₀ ε C amin : ℝ}
    {M : ℕ} (hε : 0 < ε) (hamin : 0 < amin) (hAc : ContinuousAt A β₀) (hAdc : ContinuousAt Ad β₀)
    (hApos : ∀ β ∈ Metric.ball β₀ ε, amin ≤ A β) (hAd : ∀ β ∈ Metric.ball β₀ ε, |Ad β| ≤ C)
    (hvc : ∀ x, 0 < x → ContinuousAt (fun β => v β x) β₀)
    (hvdc : ∀ x, 0 < x → ContinuousAt (fun β => vd β x) β₀)
    (hvb : ∀ x, 0 < x → ∀ β ∈ Metric.ball β₀ ε, |v β x| ≤ C * (1 + x) ^ M)
    (hvdb : ∀ x, 0 < x → ∀ β ∈ Metric.ball β₀ ε, |vd β x| ≤ C * (1 + x) ^ M)
    (hvm : ∀ β, AEStronglyMeasurable (v β) (volume.restrict (Ioi 0)))
    (hvdm : ∀ β, AEStronglyMeasurable (vd β) (volume.restrict (Ioi 0))) :
    ContinuousAt (fun β => ∫ x in Ioi 0, (2 * v β x * vd β x - Ad β / 2 * x ^ 2 * v β x ^ 2) *
        Real.exp (-(A β * x ^ 2 / 2))) β₀ := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hAd β₀ (Metric.mem_ball_self hε))
  have hball : Metric.ball β₀ ε ∈ 𝓝 β₀ := Metric.ball_mem_nhds β₀ hε
  have hb : 0 < amin / 2 := by positivity
  apply continuousAt_of_dominated (bound := fun x => (2 * C ^ 2 + C ^ 3 / 2) *
    ((1 + x) ^ (2 * M + 2) * Real.exp (-(amin / 2) * x ^ 2)))
  · refine Eventually.of_forall fun β => ?_
    have h1 : AEStronglyMeasurable (fun x => 2 * v β x * vd β x) (volume.restrict (Ioi 0)) :=
      ((hvm β).const_mul 2).mul (hvdm β)
    have h2 : AEStronglyMeasurable (fun x => Ad β / 2 * x ^ 2 * v β x ^ 2)
        (volume.restrict (Ioi 0)) :=
      ((by fun_prop : Continuous fun x : ℝ => Ad β / 2 * x ^ 2).aestronglyMeasurable).mul
        ((hvm β).pow 2)
    exact (h1.sub h2).mul
      ((by fun_prop : Continuous fun x : ℝ => Real.exp (-(A β * x ^ 2 / 2))).aestronglyMeasurable)
  · filter_upwards [hball] with β hβ
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    exact gauss_integrand_bound hx hC (hApos β hβ) (hAd β hβ) (hvb x hx β hβ) (hvdb x hx β hβ)
  · exact (integrableOn_poly_gauss hb (2 * M + 2)).const_mul _
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have h1 := hvc x hx
    have h2 := hvdc x hx
    have hA' : ContinuousAt (fun β => -(A β * x ^ 2 / 2)) β₀ :=
      ((hAc.mul continuousAt_const).div_const 2).neg
    have hq : ContinuousAt (fun β => Ad β / 2 * x ^ 2 * v β x ^ 2) β₀ :=
      ((hAdc.div_const 2).mul continuousAt_const).mul (h1.pow 2)
    have hp : ContinuousAt (fun β => 2 * v β x * vd β x) β₀ :=
      (continuousAt_const.mul h1).mul h2
    exact (hp.sub hq).mul hA'.rexp

/-- **The normalized column is differentiable.** If `n(β)² = ∫v²e^{-ax²/2}` has derivative
`D` at `β₀` (`gaussNormSq_hasDerivAt`) and `n(β₀) > 0`, then `n = √(n²)` has derivative
`D/(2n)` and the normalized value `v(β, x)/n(β)` has derivative `(v̇n - v·D/(2n))/n²`. -/
theorem gaussNormalized_hasDerivAt {N2 : ℝ → ℝ} {D β₀ : ℝ} (hN : HasDerivAt N2 D β₀)
    (hpos : 0 < N2 β₀) {w : ℝ → ℝ} {wd : ℝ} (hw : HasDerivAt w wd β₀) :
    HasDerivAt (fun β => √(N2 β)) (D / (2 * √(N2 β₀))) β₀ ∧
      HasDerivAt (fun β => w β / √(N2 β))
        ((wd * √(N2 β₀) - w β₀ * (D / (2 * √(N2 β₀)))) / (√(N2 β₀)) ^ 2) β₀ := by
  have hs : HasDerivAt (fun β => √(N2 β)) (D / (2 * √(N2 β₀))) β₀ := hN.sqrt hpos.ne'
  refine ⟨hs, ?_⟩
  exact hw.div hs (Real.sqrt_pos.mpr hpos).ne'

end ThermoBlowup
