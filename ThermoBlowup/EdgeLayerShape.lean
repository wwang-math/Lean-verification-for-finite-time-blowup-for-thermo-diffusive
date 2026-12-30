/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Lemma `rc9:layer` (a), (b): the parts that use the shape of `m_ν` and (H1), (H2)

With `m_ν(x) = e^{−aLx²/2}`, the integrated fuel equation `νm_νU₀'(x) = −∫₀ˣ(μ − E)m_νU₀`,
`½μ ≤ μ − E ≤ μ`, `U₀(0) = 1`, and (H1) in the form `N₁⁻¹ ≤ μ/m_ν(1) ≤ N₁`:

* `layer_shape`: `m_ν|U₀'| ≤ Lμ` on `[0, x_c]`; `½ ≤ U₀ ≤ 1` on `[0, x_e]` with
  `x_e = x_c − ℓ_e`, `ℓ_e = 4(aL)⁻¹ log N₂`, `N₂ = 2N₁`; and `|U₀'| ≥ 1/N_e` on `[x_e, x_c]`
  with `N_e = 8N₁N₂⁴e^{L/2}√a/L`.
* `innerTheta_neg_ge`: `ϑ(−Z) ≥ 1 + Z/2`, hence `f(x_c) ≥ 1` under (H2) (`layer_fuel_edge`).
* `layer_fuel_cold`: `f ≥ β/(2L) ≥ P/(2LN_β)` on `[0, x_e]`.
* `layer_depth`: Lemma `rc9:layer` (c) from `|d − d_a| ≤ C`, `d_a(x) = ∫ₓ¹V_a`, and (H1) in the
  form `N₁⁻¹ ≤ Pe^{−a/2} ≤ N₁`: `d(x) ≥ (x_c − x)√aP/(N₁e^K) − C` on `[x_e, x_c]`,
  `d ≥ (x_c − x_e)√aP/(N₁e^K) − C` on `[0, x_e]`, and `d ≤ 2aN₁P + C` on `[0, 1]`, where
  `a(1 − x_e) ≤ K`.
-/
import ThermoBlowup.EdgeLayer
import ThermoBlowup.ZoneTransfer
import ThermoBlowup.MixedReact

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- The Gaussian weight `m_ν(x) = e^{−aLx²/2}`. -/
noncomputable def gmL (a L x : ℝ) : ℝ := exp (-(a * L * x ^ 2 / 2))

lemma gmL_pos (a L x : ℝ) : 0 < gmL a L x := exp_pos _

lemma gmL_le_one {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (x : ℝ) : gmL a L x ≤ 1 := by
  unfold gmL
  rw [exp_le_one_iff]
  have : 0 ≤ a * L * x ^ 2 := by positivity
  linarith

lemma continuous_gmL (a L : ℝ) : Continuous (gmL a L) := by
  unfold gmL; fun_prop

/-- The ratio of the weight at two points: `m(y)/m(x) = e^{aL(x² − y²)/2}`. -/
lemma gmL_ratio (a L x y : ℝ) : gmL a L y = gmL a L x * exp (a * L * (x ^ 2 - y ^ 2) / 2) := by
  unfold gmL
  rw [← exp_add]
  congr 1
  ring

/-- `∫₀ˣ t/m(t) dt ≤ 1/(aL m(x))`. -/
lemma integral_t_div_gmL_le {a L x : ℝ} (ha : 0 < a) (hL : 0 < L) (hx : 0 ≤ x) :
    ∫ t in (0)..x, t / gmL a L t ≤ 1 / (a * L * gmL a L x) := by
  have hd : ∀ t, HasDerivAt (fun t => exp (a * L * t ^ 2 / 2) / (a * L))
      (t / gmL a L t) t := by
    intro t
    have h1 : HasDerivAt (fun t => a * L * t ^ 2 / 2) (a * L * t) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (a * L)).div_const 2
      convert this using 1; push_cast; ring
    have h2 := (h1.exp).div_const (a * L)
    convert h2 using 1
    unfold gmL
    rw [exp_neg]
    field_simp
  have hcont : Continuous fun t => t / gmL a L t :=
    continuous_id.div (continuous_gmL a L) fun t => (gmL_pos a L t).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hcont.intervalIntegrable _ _)]
  have h0 : 0 ≤ exp (a * L * 0 ^ 2 / 2) / (a * L) := by positivity
  have e : exp (a * L * x ^ 2 / 2) / (a * L) = 1 / (a * L * gmL a L x) := by
    unfold gmL
    rw [exp_neg]
    field_simp
  rw [e]
  linarith

/-- **Lemma `rc9:layer` (a) and the slope bound of (b).** -/
theorem layer_shape {a L μ N₁ xc : ℝ} {k U U' : ℝ → ℝ} (ha : 1 ≤ a) (hL : 1 ≤ L)
    (hμ : 0 < μ) (hN₁ : 1 ≤ N₁) (hxc1 : xc ≤ 1) (hxc2 : 1 / 2 ≤ xc)
    (hkc : ContinuousOn k (Icc 0 xc)) (hUd : ∀ x ∈ Icc 0 xc, HasDerivAt U (U' x) x)
    (hk : ∀ x ∈ Icc 0 xc, μ / 2 ≤ k x ∧ k x ≤ μ)
    (hU0 : U 0 = 1) (hUpos : ∀ x ∈ Icc 0 xc, 0 < U x) (hU1 : ∀ x ∈ Icc 0 xc, U x ≤ 1)
    (hflux : ∀ x ∈ Icc 0 xc, (1 / L) * gmL a L x * U' x =
      -∫ t in (0)..x, k t * gmL a L t * U t)
    (hH1 : μ ≤ N₁ * gmL a L 1 ∧ gmL a L 1 ≤ N₁ * μ)
    (hmxc : gmL a L xc ≤ 2 * gmL a L 1)
    (hxe : 1 / √a ≤ xc - 4 * log (2 * N₁) / (a * L)) :
    (∀ x ∈ Icc 0 xc, gmL a L x * |U' x| ≤ L * μ) ∧
    (∀ x ∈ Icc 0 (xc - 4 * log (2 * N₁) / (a * L)), 1 / 2 ≤ U x ∧ U x ≤ 1) ∧
    (∀ x ∈ Icc (xc - 4 * log (2 * N₁) / (a * L)) xc,
      1 / (8 * N₁ * (2 * N₁) ^ 4 * exp (L / 2) * √a / L) ≤ |U' x|) := by
  set N₂ := 2 * N₁ with hN₂
  set ℓe := 4 * log N₂ / (a * L) with hℓe
  set xe := xc - ℓe with hxe_def
  have ha0 : 0 < a := by linarith
  have hL0 : 0 < L := by linarith
  have hν : (0 : ℝ) < 1 / L := by positivity
  have hN₂1 : 2 ≤ N₂ := by linarith
  have hlogN₂ : 0 < log N₂ := log_pos (by linarith)
  have hℓe0 : 0 ≤ ℓe := by positivity
  have hsa : 0 < √a := sqrt_pos.mpr ha0
  have hxe0 : 0 < xe := lt_of_lt_of_le (by positivity) hxe
  have hxexc : xe ≤ xc := by linarith
  -- the flux bounds of `layer_flux_bounds`
  obtain ⟨hneg, hanti, hfl⟩ := layer_flux_bounds (ν := 1 / L) (μ := μ) (X := xc) (m := gmL a L)
    (k := k) (U := U) (U' := U') hν (continuous_gmL a L).continuousOn hkc hUd
    (fun x _ => gmL_pos a L x) (fun x hx => lt_of_lt_of_le (by positivity) (hk x hx).1)
    (fun x hx => (hk x hx).2) hUpos hU1 hflux
  -- (a1): `m|U'| ≤ Lμ`
  have ha1 : ∀ x ∈ Icc 0 xc, gmL a L x * |U' x| ≤ x * (L * μ) := by
    intro x hx
    have h := hfl x hx
    have hint : ∫ t in (0)..x, gmL a L t ≤ x := by
      have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 x := by simp
      have := intervalIntegral.integral_mono_on (f := gmL a L) (g := fun _ => (1 : ℝ)) hx.1
        ((continuous_gmL a L).intervalIntegrable 0 x) h1 (fun t _ => gmL_le_one ha0.le hL0.le t)
      simpa using this
    calc gmL a L x * |U' x| ≤ μ / (1 / L) * ∫ t in (0)..x, gmL a L t := h
      _ ≤ μ / (1 / L) * x := mul_le_mul_of_nonneg_left hint (by positivity)
      _ = x * (L * μ) := by field_simp
  -- (a2): `1 - U(x) ≤ μ/(a m(x))`
  have hdrop : ∀ x ∈ Icc 0 xc, 1 - U x ≤ μ / (a * gmL a L x) := by
    intro x hx
    have hUc : ContinuousOn U (Icc 0 x) := fun t ht =>
      (hUd t ⟨ht.1, ht.2.trans hx.2⟩).continuousAt.continuousWithinAt
    have hsl : ∀ t ∈ Icc 0 x, -U' t ≤ L * μ * (t / gmL a L t) := by
      intro t ht
      have htI : t ∈ Icc 0 xc := ⟨ht.1, ht.2.trans hx.2⟩
      have h := ha1 t htI
      have hm := gmL_pos a L t
      have h2 : |U' t| ≤ t * (L * μ) / gmL a L t := by rw [le_div_iff₀ hm]; linarith
      calc -U' t ≤ |U' t| := neg_le_abs _
        _ ≤ t * (L * μ) / gmL a L t := h2
        _ = L * μ * (t / gmL a L t) := by ring
    -- integrate the slope bound
    have hcont : Continuous fun t => L * μ * (t / gmL a L t) :=
      continuous_const.mul (continuous_id.div (continuous_gmL a L) fun t => (gmL_pos a L t).ne')
    have hBd : ∀ t, HasDerivAt (fun t => -U 0 + ∫ s in (0)..t, L * μ * (s / gmL a L s))
        (L * μ * (t / gmL a L t)) t := fun t =>
      (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
        hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).const_add _
    have hmono := image_le_of_deriv_right_le_deriv_boundary (f := fun t => -U t)
      (f' := fun t => -U' t) (B := fun t => -U 0 + ∫ s in (0)..t, L * μ * (s / gmL a L s))
      (B' := fun t => L * μ * (t / gmL a L t)) (a := 0) (b := x) hUc.neg
      (fun t ht => ((hUd t ⟨ht.1, ht.2.le.trans hx.2⟩).neg).hasDerivWithinAt)
      (by simp)
      (continuous_iff_continuousAt.mpr fun t => (hBd t).continuousAt).continuousOn
      (fun t _ => (hBd t).hasDerivWithinAt)
      (fun t ht => hsl t ⟨ht.1, ht.2.le⟩)
    have hx' := hmono ⟨hx.1, le_rfl⟩
    rw [intervalIntegral.integral_const_mul] at hx'
    have hI := integral_t_div_gmL_le ha0 hL0 hx.1
    have e : L * μ * (1 / (a * L * gmL a L x)) = μ / (a * gmL a L x) := by
      field_simp
    have : L * μ * ∫ s in (0)..x, s / gmL a L s ≤ L * μ * (1 / (a * L * gmL a L x)) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    rw [hU0] at hx'
    linarith
  -- the weight ratio on the cold side of the layer
  have hratio : ∀ x ∈ Icc 0 xe, gmL a L 1 ≤ gmL a L x / N₂ := by
    intro x hx
    have h1 : gmL a L 1 ≤ gmL a L xc := by
      unfold gmL
      rw [exp_le_exp]
      have : a * L * xc ^ 2 ≤ a * L * 1 ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      linarith
    rw [gmL_ratio a L x xc] at h1
    have hgap : a * L * ℓe / 4 ≤ a * L * (xc ^ 2 - x ^ 2) / 2 := by
      have h3 : ℓe ≤ xc - x := by linarith [hx.2]
      have h4 : (xc - x) * (1 / 2) ≤ (xc - x) * (xc + x) :=
        mul_le_mul_of_nonneg_left (by linarith [hx.1]) (by linarith [hx.2])
      have h5 : a * L * (ℓe * (1 / 2)) ≤ a * L * ((xc - x) * (xc + x)) :=
        mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right h3 (by norm_num)) h4)
          (by positivity)
      have e : (xc - x) * (xc + x) = xc ^ 2 - x ^ 2 := by ring
      rw [e] at h5
      linarith
    have hexp : exp (a * L * (x ^ 2 - xc ^ 2) / 2) ≤ 1 / N₂ := by
      have e2 : a * L * ℓe / 4 = log N₂ := by
        rw [hℓe]; field_simp
      rw [e2] at hgap
      have : exp (a * L * (x ^ 2 - xc ^ 2) / 2) ≤ exp (-log N₂) :=
        exp_le_exp.mpr (by linarith)
      rw [exp_neg, exp_log (by positivity)] at this
      simpa [one_div] using this
    have hm := gmL_pos a L x
    calc gmL a L 1 ≤ gmL a L x * exp (a * L * (x ^ 2 - xc ^ 2) / 2) := h1
      _ ≤ gmL a L x * (1 / N₂) := mul_le_mul_of_nonneg_left hexp hm.le
      _ = gmL a L x / N₂ := by rw [mul_one_div]
  -- (a2)
  have ha2 : ∀ x ∈ Icc 0 xe, 1 / 2 ≤ U x ∧ U x ≤ 1 := by
    intro x hx
    have hxI : x ∈ Icc 0 xc := ⟨hx.1, hx.2.trans hxexc⟩
    refine ⟨?_, hU1 x hxI⟩
    have h1 := hdrop x hxI
    have hm := gmL_pos a L x
    have h2 : μ ≤ N₁ * (gmL a L x / N₂) :=
      le_trans hH1.1 (mul_le_mul_of_nonneg_left (hratio x hx) (by linarith))
    have h3 : μ / (a * gmL a L x) ≤ N₁ / (a * N₂) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have e : N₁ * (gmL a L x / N₂) * (a * N₂) = N₁ * (a * gmL a L x) := by field_simp
      calc μ * (a * N₂) ≤ N₁ * (gmL a L x / N₂) * (a * N₂) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = N₁ * (a * gmL a L x) := e
    have h4 : N₁ / (a * N₂) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : N₁ ≤ a * N₁ := le_mul_of_one_le_left (by linarith) ha
      rw [hN₂]
      linarith
    linarith
  refine ⟨fun x hx => le_trans (ha1 x hx)
    (mul_le_of_le_one_left (by positivity) (hx.2.trans hxc1)), ha2, ?_⟩
  -- (b): the slope on the layer
  intro x hx
  have hxI : x ∈ Icc 0 xc := ⟨le_trans hxe0.le hx.1, hx.2⟩
  set x₀ := 1 / √a with hx₀
  have hx₀0 : 0 < x₀ := by positivity
  have hx₀x : x₀ ≤ x := le_trans hxe hx.1
  -- the integrand is nonnegative
  have hUc : ContinuousOn U (Icc 0 xc) := fun t ht => (hUd t ht).continuousAt.continuousWithinAt
  have hint_c : ContinuousOn (fun t => k t * gmL a L t * U t) (Icc 0 xc) :=
    (hkc.mul (continuous_gmL a L).continuousOn).mul hUc
  have hlow : (μ / 2) * (x₀ * (exp (-(L / 2)) / 2)) ≤ ∫ t in (0)..x, k t * gmL a L t * U t := by
    have hsplit : ∫ t in (0)..x, k t * gmL a L t * U t =
        (∫ t in (0)..x₀, k t * gmL a L t * U t) + ∫ t in x₀..x, k t * gmL a L t * U t := by
      rw [intervalIntegral.integral_add_adjacent_intervals]
      · exact (hint_c.mono (Icc_subset_Icc le_rfl (hx₀x.trans hx.2))).intervalIntegrable_of_Icc
          hx₀0.le
      · exact (hint_c.mono (Icc_subset_Icc hx₀0.le hx.2)).intervalIntegrable_of_Icc hx₀x
    have h2 : 0 ≤ ∫ t in x₀..x, k t * gmL a L t * U t := by
      refine intervalIntegral.integral_nonneg hx₀x fun t ht => ?_
      have htI : t ∈ Icc 0 xc := ⟨hx₀0.le.trans ht.1, ht.2.trans hx.2⟩
      exact (mul_pos (mul_pos (lt_of_lt_of_le (by positivity) (hk t htI).1) (gmL_pos a L t))
        (hUpos t htI)).le
    have h1 : ∫ t in (0)..x₀, (μ / 2) * (exp (-(L / 2)) / 2) ≤
        ∫ t in (0)..x₀, k t * gmL a L t * U t := by
      refine intervalIntegral.integral_mono_on hx₀0.le (continuous_const.intervalIntegrable _ _)
        ((hint_c.mono (Icc_subset_Icc le_rfl (hx₀x.trans hx.2))).intervalIntegrable_of_Icc
          hx₀0.le) fun t ht => ?_
      have htI : t ∈ Icc 0 xc := ⟨ht.1, ht.2.trans (hx₀x.trans hx.2)⟩
      have htxe : t ∈ Icc 0 xe := ⟨ht.1, ht.2.trans hxe⟩
      have hU := (ha2 t htxe).1
      have hm : exp (-(L / 2)) ≤ gmL a L t := by
        unfold gmL
        rw [exp_le_exp]
        have ht2 : t ^ 2 ≤ 1 / a := by
          have : t ^ 2 ≤ x₀ ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
          rwa [hx₀, div_pow, sq_sqrt ha0.le, one_pow] at this
        have : a * t ^ 2 ≤ 1 := by
          rw [le_div_iff₀ ha0] at ht2; linarith
        nlinarith
      have hk1 := (hk t htI).1
      have hEpos : 0 < exp (-(L / 2)) := exp_pos _
      calc (μ / 2) * (exp (-(L / 2)) / 2) = (μ / 2) * exp (-(L / 2)) * (1 / 2) := by ring
        _ ≤ k t * gmL a L t * U t := by
          apply mul_le_mul (mul_le_mul hk1 hm hEpos.le (by linarith)) hU (by norm_num)
          exact (mul_pos (lt_of_lt_of_le (by positivity) hk1) (gmL_pos a L t)).le
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    rw [hsplit]
    nlinarith
  -- the weight at `x` is at most `2N₁N₂⁴μ`
  have hmx : gmL a L x ≤ 2 * N₁ * N₂ ^ 4 * μ := by
    have h1 : gmL a L x ≤ gmL a L xe := by
      unfold gmL
      rw [exp_le_exp]
      have : a * L * xe ^ 2 ≤ a * L * x ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxe0.le hx.1 2) (by positivity)
      linarith
    have h2 : gmL a L xe ≤ gmL a L xc * N₂ ^ 4 := by
      rw [gmL_ratio a L xc xe]
      apply mul_le_mul_of_nonneg_left _ (gmL_pos a L xc).le
      have hgap : a * L * (xc ^ 2 - xe ^ 2) / 2 ≤ 4 * log N₂ := by
        have : xc ^ 2 - xe ^ 2 ≤ 2 * ℓe := by
          have e : xc ^ 2 - xe ^ 2 = (xc - xe) * (xc + xe) := by ring
          rw [e, show xc - xe = ℓe by rw [hxe_def]; ring]
          have : xc + xe ≤ 2 := by linarith
          nlinarith
        have e2 : a * L * (2 * ℓe) / 2 = 4 * log N₂ := by rw [hℓe]; field_simp
        have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ a * L)
        linarith
      calc exp (a * L * (xc ^ 2 - xe ^ 2) / 2) ≤ exp (4 * log N₂) := exp_le_exp.mpr hgap
        _ = N₂ ^ 4 := by
          rw [show 4 * log N₂ = log (N₂ ^ 4) by rw [log_pow]; push_cast; ring,
            exp_log (by positivity)]
    have h3 : gmL a L xc * N₂ ^ 4 ≤ 2 * (N₁ * μ) * N₂ ^ 4 :=
      mul_le_mul_of_nonneg_right (le_trans hmxc (by linarith [hH1.2])) (by positivity)
    linarith
  -- combine
  have hfx := hflux x hxI
  have hU'neg : U' x < 0 := hneg x ⟨hxe0.trans_le hx.1, hx.2⟩
  have habs : (1 / L) * gmL a L x * |U' x| = ∫ t in (0)..x, k t * gmL a L t * U t := by
    rw [abs_of_neg hU'neg]
    linarith
  have hm := gmL_pos a L x
  have hkey : (μ / 2) * (x₀ * (exp (-(L / 2)) / 2)) ≤ (1 / L) * (2 * N₁ * N₂ ^ 4 * μ) * |U' x| :=
    le_trans hlow (habs ▸ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmx (by positivity)) (abs_nonneg _))
  have hEpos : 0 < exp (L / 2) := exp_pos _
  have hexpinv : exp (-(L / 2)) = 1 / exp (L / 2) := by rw [exp_neg, one_div]
  rw [hexpinv, hx₀] at hkey
  rw [div_le_iff₀ (by positivity)]
  have e : (μ / 2) * (1 / √a * (1 / exp (L / 2) / 2)) * (8 * N₁ * N₂ ^ 4 * exp (L / 2) * √a / L) =
      (1 / L) * (2 * N₁ * N₂ ^ 4 * μ) := by
    field_simp
    ring
  have hpos : 0 < (μ / 2) * (1 / √a * (1 / exp (L / 2) / 2)) := by positivity
  have := mul_le_mul_of_nonneg_right hkey
    (by positivity : (0 : ℝ) ≤ 8 * N₁ * N₂ ^ 4 * exp (L / 2) * √a / L)
  rw [e] at this
  nlinarith [abs_nonneg (U' x)]

/-- `ϑ(−Z) ≥ 1 + Z/2` for `Z ≥ 0`. -/
theorem innerTheta_neg_ge {Z : ℝ} (hZ : 0 ≤ Z) : 1 + Z / 2 ≤ innerTheta (-Z) := by
  -- on `(−∞, 0]`, `ϑ ≥ 1`, so `ϑ' = −√F(ϑ) ≤ −√F(1) ≤ −1/2`
  have hslope : ∀ η ∈ Icc (-Z) 0, -√(innerF (innerTheta η)) ≤ -(1 / 2) := by
    intro η hη
    have h1 : 1 ≤ innerTheta η := one_le_innerTheta hη.2
    have hF : innerF 1 ≤ innerF (innerTheta η) :=
      innerF_monotoneOn (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (by linarith)) h1
    have h4 := innerF_one_ge
    have : 1 / 2 ≤ √(innerF (innerTheta η)) := by
      rw [show (1 : ℝ) / 2 = √(1 / 4) by
        rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]]
      exact sqrt_le_sqrt (by linarith)
    linarith
  rcases eq_or_lt_of_le hZ with h | h
  · rw [← h, neg_zero, innerTheta_zero]; norm_num
  · have hcont : ContinuousOn innerTheta (Icc (-Z) 0) := continuous_innerTheta.continuousOn
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope innerTheta
      (fun η => -√(innerF (innerTheta η))) (by linarith : -Z < 0) hcont
      (fun η _ => hasDerivAt_innerTheta η)
    have hs := hslope c ⟨hc.1.le, hc.2.le⟩
    rw [hmv, innerTheta_zero, div_le_iff₀ (by linarith)] at hs
    linarith

/-- **`f(x_c) ≥ 1`** (Lemma `rc9:layer` (b)) from (H2): if `|f(x_c) − ϑ(−Z)| ≤ Z/2`, then
`f(x_c) ≥ 1`. -/
theorem layer_fuel_edge {Z fxc : ℝ} (hZ : 0 ≤ Z) (hH2 : |fxc - innerTheta (-Z)| ≤ Z / 2) :
    1 ≤ fxc := by
  have h := innerTheta_neg_ge hZ
  have := neg_abs_le (fxc - innerTheta (-Z))
  linarith

/-- **`f ≥ P/N(a)` on `[0, x_e]`** (Lemma `rc9:layer` (b)): `f = (β/L)U₀ ≥ β/(2L)`, and
`β ≥ P/N_β`. -/
theorem layer_fuel_cold {β L P Nβ xe : ℝ} {U f : ℝ → ℝ} (hL : 0 < L) (hNβ : 0 < Nβ)
    (hβ : P / Nβ ≤ β) (hU : ∀ x ∈ Icc 0 xe, 1 / 2 ≤ U x) (hf : ∀ x ∈ Icc 0 xe, f x = β / L * U x)
    (hβ0 : 0 ≤ β) : ∀ x ∈ Icc 0 xe, P / (2 * L * Nβ) ≤ f x := by
  intro x hx
  rw [hf x hx]
  have h1 : β / L * (1 / 2) ≤ β / L * U x := mul_le_mul_of_nonneg_left (hU x hx) (by positivity)
  have h2 : P / (2 * L * Nβ) ≤ β / L * (1 / 2) := by
    rw [show β / L * (1 / 2) = β / (2 * L) by ring, show P / (2 * L * Nβ) = P / Nβ / (2 * L) by
      field_simp]
    exact div_le_div_of_nonneg_right hβ (by positivity)
  linarith

/-! ### Lemma `rc9:layer` (c): the cold depth -/

/-- `V_a(y) = 2ae^{ay²/2}∫₀^y e^{−az²/2}dz`. -/
lemma thermalV_eq (a y : ℝ) :
    thermalV a y = 2 * a * exp (a * y ^ 2 / 2) * ∫ z in (0 : ℝ)..y, exp (-(a * z ^ 2 / 2)) := by
  unfold thermalV
  have h : ∫ z in (0 : ℝ)..y, exp (a * (y ^ 2 - z ^ 2) / 2) =
      exp (a * y ^ 2 / 2) * ∫ z in (0 : ℝ)..y, exp (-(a * z ^ 2 / 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ => ?_
    rw [← exp_add]
    congr 1
    ring
  rw [h]
  ring

lemma continuous_thermalV (a : ℝ) : Continuous (thermalV a) := by
  have h : thermalV a = fun y =>
      2 * a * exp (a * y ^ 2 / 2) * ∫ z in (0 : ℝ)..y, exp (-(a * z ^ 2 / 2)) :=
    funext (thermalV_eq a)
  rw [h]
  have hc : Continuous fun z : ℝ => exp (-(a * z ^ 2 / 2)) := by fun_prop
  exact (by fun_prop : Continuous fun y : ℝ => 2 * a * exp (a * y ^ 2 / 2)).mul
    (intervalIntegral.continuous_primitive (fun _ _ => hc.intervalIntegrable _ _) 0)

/-- `V_a(t) ≥ √a e^{at²/2}` for `t ≥ a^{−1/2}`. -/
lemma thermalV_ge {a t : ℝ} (ha : 0 < a) (ht : 1 / √a ≤ t) :
    √a * exp (a * t ^ 2 / 2) ≤ thermalV a t := by
  rw [thermalV_eq]
  have hsa : 0 < √a := sqrt_pos.mpr ha
  have hc : Continuous fun z : ℝ => exp (-(a * z ^ 2 / 2)) := by fun_prop
  have hlow : (1 / √a) * exp (-(1 / 2)) ≤ ∫ z in (0 : ℝ)..t, exp (-(a * z ^ 2 / 2)) := by
    have hsplit : ∫ z in (0 : ℝ)..t, exp (-(a * z ^ 2 / 2)) =
        (∫ z in (0 : ℝ)..(1 / √a), exp (-(a * z ^ 2 / 2))) +
          ∫ z in (1 / √a)..t, exp (-(a * z ^ 2 / 2)) :=
      (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)).symm
    have h2 : 0 ≤ ∫ z in (1 / √a)..t, exp (-(a * z ^ 2 / 2)) :=
      intervalIntegral.integral_nonneg ht fun z _ => (exp_pos _).le
    have h1 : ∫ z in (0 : ℝ)..(1 / √a), exp (-(1 / 2)) ≤
        ∫ z in (0 : ℝ)..(1 / √a), exp (-(a * z ^ 2 / 2)) := by
      refine intervalIntegral.integral_mono_on (by positivity)
        (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _) fun z hz => ?_
      rw [exp_le_exp]
      have hz2 : z ^ 2 ≤ 1 / a := by
        have : z ^ 2 ≤ (1 / √a) ^ 2 := pow_le_pow_left₀ hz.1 hz.2 2
        rwa [div_pow, sq_sqrt ha.le, one_pow] at this
      have : a * z ^ 2 ≤ 1 := by rw [le_div_iff₀ ha] at hz2; linarith
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    linarith
  have he : 1 ≤ 2 * exp (-(1 / 2)) := by
    have h := Real.add_one_le_exp (-(1 / 2))
    linarith
  have hE := exp_pos (a * t ^ 2 / 2)
  calc √a * exp (a * t ^ 2 / 2) ≤ √a * exp (a * t ^ 2 / 2) * (2 * exp (-(1 / 2))) :=
        le_mul_of_one_le_right (by positivity) he
    _ = 2 * a * exp (a * t ^ 2 / 2) * ((1 / √a) * exp (-(1 / 2))) := by
        field_simp
        exact sq_sqrt ha.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

/-- `V_a(t) ≤ 2ae^{a/2}` for `0 ≤ t ≤ 1`. -/
lemma thermalV_le {a t : ℝ} (ha : 0 < a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    thermalV a t ≤ 2 * a * exp (a / 2) := by
  unfold thermalV
  have h : ∫ z in (0 : ℝ)..t, exp (a * (t ^ 2 - z ^ 2) / 2) ≤ ∫ z in (0 : ℝ)..t, exp (a / 2) := by
    have hc : Continuous fun z : ℝ => exp (a * (t ^ 2 - z ^ 2) / 2) := by fun_prop
    refine intervalIntegral.integral_mono_on ht0 (hc.intervalIntegrable 0 t)
      (continuous_const.intervalIntegrable _ _) fun z hz => ?_
    rw [exp_le_exp]
    have : t ^ 2 - z ^ 2 ≤ 1 := by nlinarith [hz.1]
    nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  have : t * exp (a / 2) ≤ exp (a / 2) := mul_le_of_le_one_left (exp_pos _).le ht1
  nlinarith [exp_pos (a / 2)]

/-- **Lemma `rc9:layer` (c).** -/
theorem layer_depth {a P N₁ K C xe xc : ℝ} {d : ℝ → ℝ} (ha : 0 < a) (hP : 0 < P)
    (hN₁ : 0 < N₁) (hH1 : P * exp (-(a / 2)) ≤ N₁ ∧ 1 ≤ N₁ * (P * exp (-(a / 2))))
    (hxe : 1 / √a ≤ xe) (hxexc : xe ≤ xc) (hxc : xc ≤ 1) (hK : a * (1 - xe) ≤ K)
    (hd : ∀ x ∈ Icc 0 1, |d x - ∫ t in x..1, thermalV a t| ≤ C) :
    (∀ x ∈ Icc xe xc, (xc - x) * (√a * P / (N₁ * exp K)) - C ≤ d x) ∧
    (∀ x ∈ Icc 0 xe, (xc - xe) * (√a * P / (N₁ * exp K)) - C ≤ d x) ∧
    (∀ x ∈ Icc 0 1, d x ≤ 2 * a * N₁ * P + C) := by
  have hsa : 0 < √a := sqrt_pos.mpr ha
  have hxe0 : 0 < xe := lt_of_lt_of_le (by positivity) hxe
  have hVc := continuous_thermalV a
  have hVnn : ∀ t, 1 / √a ≤ t → 0 ≤ thermalV a t := fun t ht =>
    le_trans (by positivity) (thermalV_ge ha ht)
  -- the lower bound of `V_a` on `[x_e, 1]`
  have hVlow : ∀ t ∈ Icc xe 1, √a * P / (N₁ * exp K) ≤ thermalV a t := by
    intro t ht
    have h1 := thermalV_ge ha (hxe.trans ht.1)
    have h2 : exp (a / 2 - a * (1 - t)) ≤ exp (a * t ^ 2 / 2) := by
      rw [exp_le_exp]; nlinarith [sq_nonneg (t - 1)]
    have h3 : exp (a / 2) * exp (-K) ≤ exp (a / 2 - a * (1 - t)) := by
      rw [← exp_add, exp_le_exp]
      have : a * (1 - t) ≤ a * (1 - xe) := mul_le_mul_of_nonneg_left (by linarith [ht.1]) ha.le
      linarith
    have h4 : P / N₁ ≤ exp (a / 2) := by
      rw [div_le_iff₀ hN₁]
      have := hH1.1
      have e : exp (a / 2) * exp (-(a / 2)) = 1 := by rw [← exp_add]; simp
      nlinarith [exp_pos (a / 2), exp_pos (-(a / 2))]
    have h5 : √a * P / (N₁ * exp K) = √a * (P / N₁ * exp (-K)) := by
      rw [exp_neg]; field_simp
    rw [h5]
    calc √a * (P / N₁ * exp (-K)) ≤ √a * (exp (a / 2) * exp (-K)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (exp_pos _).le) hsa.le
      _ ≤ √a * exp (a * t ^ 2 / 2) := mul_le_mul_of_nonneg_left (h3.trans h2) hsa.le
      _ ≤ thermalV a t := h1
  -- `d_a(x) ≥ ∫ₓ^{x_c}V_a`
  have hda : ∀ x ∈ Icc xe xc, (xc - x) * (√a * P / (N₁ * exp K)) ≤ ∫ t in x..1, thermalV a t := by
    intro x hx
    have hsplit : ∫ t in x..1, thermalV a t =
        (∫ t in x..xc, thermalV a t) + ∫ t in xc..1, thermalV a t :=
      (intervalIntegral.integral_add_adjacent_intervals (hVc.intervalIntegrable _ _)
        (hVc.intervalIntegrable _ _)).symm
    have h2 : 0 ≤ ∫ t in xc..1, thermalV a t :=
      intervalIntegral.integral_nonneg hxc fun t ht => hVnn t (hxe.trans (hxexc.trans ht.1))
    have h1 : ∫ t in x..xc, √a * P / (N₁ * exp K) ≤ ∫ t in x..xc, thermalV a t :=
      intervalIntegral.integral_mono_on hx.2 (continuous_const.intervalIntegrable _ _)
        (hVc.intervalIntegrable _ _) fun t ht => hVlow t ⟨hx.1.trans ht.1, ht.2.trans hxc⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h := hd x ⟨hxe0.le.trans hx.1, hx.2.trans hxc⟩
    have := hda x hx
    have := neg_abs_le (d x - ∫ t in x..1, thermalV a t)
    linarith
  · have h := hd x ⟨hx.1, hx.2.trans (hxexc.trans hxc)⟩
    have h1 := hda xe ⟨le_rfl, hxexc⟩
    have h2 : ∫ t in xe..1, thermalV a t ≤ ∫ t in x..1, thermalV a t := by
      have hsplit : ∫ t in x..1, thermalV a t =
          (∫ t in x..xe, thermalV a t) + ∫ t in xe..1, thermalV a t :=
        (intervalIntegral.integral_add_adjacent_intervals (hVc.intervalIntegrable _ _)
          (hVc.intervalIntegrable _ _)).symm
      have : 0 ≤ ∫ t in x..xe, thermalV a t := by
        refine intervalIntegral.integral_nonneg hx.2 fun t ht => ?_
        rw [thermalV_eq]
        have : 0 ≤ ∫ z in (0 : ℝ)..t, exp (-(a * z ^ 2 / 2)) :=
          intervalIntegral.integral_nonneg (hx.1.trans ht.1) fun z _ => (exp_pos _).le
        positivity
      linarith
    have := neg_abs_le (d x - ∫ t in x..1, thermalV a t)
    linarith
  · have h := hd x hx
    have hup : ∫ t in x..1, thermalV a t ≤ ∫ t in x..1, 2 * a * exp (a / 2) :=
      intervalIntegral.integral_mono_on hx.2 (hVc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun t ht => thermalV_le ha (hx.1.trans ht.1) ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hup
    have h4 : exp (a / 2) ≤ N₁ * P := by
      have e : exp (a / 2) * exp (-(a / 2)) = 1 := by rw [← exp_add]; simp
      have := hH1.2
      have hE := exp_pos (-(a / 2))
      nlinarith [exp_pos (a / 2)]
    have h5 : (1 - x) * (2 * a * exp (a / 2)) ≤ 2 * a * N₁ * P := by
      have : (1 - x) * (2 * a * exp (a / 2)) ≤ 1 * (2 * a * exp (a / 2)) :=
        mul_le_mul_of_nonneg_right (by linarith [hx.1]) (by positivity)
      nlinarith
    have := le_abs_self (d x - ∫ t in x..1, thermalV a t)
    linarith

end ThermoBlowup
