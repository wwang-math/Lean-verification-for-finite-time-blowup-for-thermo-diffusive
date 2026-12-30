/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Lemma `rc9:fastloc`: the derivative bounds on the cold side

The paper obtains the derivative bounds on the cold side "from the interpolation inequality on
intervals of length `1/P`", the term `axφ'/P` being absorbed. This is a weighted interpolation
argument:

* `landau_interval`: for `x ∈ [p, p + h]`, `|y'(x)| ≤ 2M₀/h + hM₂`.
* `weighted_interpolation`: if `|y| ≤ W` and `|y''| ≤ A|y'| + BW` on `[0, X]`, with `W > 0`
  nondecreasing, `W(t + h) ≤ ρW(t)` and `ρAh ≤ ½`, then `|y'| ≤ 2ρ(2/h + hB)W` on `[0, X]`.
* `fastloc_cold_deriv`: for the cold system of `rc9:fastloc`, with the value bound
  `|u| + |v| ≤ W = 2𝔐e^{−κ(x_c − x)} + δ` (`fastloc_cold_exp`), `h = 1/P`, `κ ≤ c₂P`:
  `|u'| ≤ 2e^{c₂}(2P + (λ + 2ε)/(νP))W` and `|v'| ≤ 2e^{c₂}(2P + (λ + 2Lε)/P)W` on `[0, x_c]`.
-/
import ThermoBlowup.FastLocalization

open Real Set Filter Topology

namespace ThermoBlowup

/-- **The interpolation inequality on an interval containing the point.** -/
theorem landau_interval {y y' y'' : ℝ → ℝ} {p h M0 M2 x : ℝ} (hh : 0 < h)
    (hy : ∀ t ∈ Icc p (p + h), HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Icc p (p + h), HasDerivAt y' (y'' t) t)
    (hM0 : ∀ t ∈ Icc p (p + h), |y t| ≤ M0) (hM2 : ∀ t ∈ Icc p (p + h), |y'' t| ≤ M2)
    (hx : x ∈ Icc p (p + h)) : |y' x| ≤ 2 * M0 / h + h * M2 := by
  have cy : ContinuousOn y (Icc p (p + h)) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y y' (by linarith : p < p + h) cy
    (fun t ht => hy t (Ioo_subset_Icc_self ht))
  have hph : p + h - p = h := by ring
  rw [hph] at hslope
  have h1 : |y' ξ| ≤ 2 * M0 / h := by
    rw [hslope, abs_div, abs_of_pos hh]
    have a1 := hM0 (p + h) ⟨by linarith, le_rfl⟩
    have a2 := hM0 p ⟨le_rfl, by linarith⟩
    have := abs_sub (y (p + h)) (y p)
    exact div_le_div_of_nonneg_right (by linarith) hh.le
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := y') (f' := y'')
    (C := M2) (s := Icc p (p + h)) (fun t ht => (hy' t ht).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hM2 t ht) (convex_Icc p (p + h))
    (Ioo_subset_Icc_self hξ) hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hdist : |x - ξ| ≤ h := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hξ.1, hξ.2]
  have hM2 : 0 ≤ M2 := le_trans (abs_nonneg _) (hM2 x hx)
  have := abs_sub_abs_le_abs_sub (y' x) (y' ξ)
  have h3 : M2 * |x - ξ| ≤ h * M2 := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hdist hM2
  linarith

/-- **Weighted interpolation.** -/
theorem weighted_interpolation {y y' y'' W : ℝ → ℝ} {X h A B ρ : ℝ} (hh : 0 < h) (hhX : h ≤ X)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hρ : 1 ≤ ρ)
    (hy : ∀ t ∈ Icc 0 X, HasDerivAt y (y' t) t) (hy' : ∀ t ∈ Icc 0 X, HasDerivAt y' (y'' t) t)
    (hW : ∀ t ∈ Icc 0 X, 0 < W t) (hWmono : MonotoneOn W (Icc 0 X))
    (hWstep : ∀ t ∈ Icc 0 X, t + h ≤ X → W (t + h) ≤ ρ * W t)
    (hy0 : ∀ t ∈ Icc 0 X, |y t| ≤ W t) (hy2 : ∀ t ∈ Icc 0 X, |y'' t| ≤ A * |y' t| + B * W t)
    (hsmall : ρ * A * h ≤ 1 / 2) :
    ∀ t ∈ Icc 0 X, |y' t| ≤ 2 * ρ * (2 / h + h * B) * W t := by
  have hX : 0 < X := lt_of_lt_of_le hh hhX
  have hW0 : 0 < W 0 := hW 0 ⟨le_rfl, hX.le⟩
  -- the weighted supremum
  have hy'c : ContinuousOn y' (Icc 0 X) := fun t ht => (hy' t ht).continuousAt.continuousWithinAt
  obtain ⟨K, hK⟩ := (isCompact_Icc.exists_bound_of_continuousOn hy'c)
  set S : Set ℝ := (fun t => |y' t| / W t) '' Icc 0 X with hS
  have hSbdd : BddAbove S := by
    refine ⟨K / W 0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h1 := hK t ht
    rw [Real.norm_eq_abs] at h1
    have hK0 : 0 ≤ K := le_trans (abs_nonneg _) h1
    calc |y' t| / W t ≤ K / W t := div_le_div_of_nonneg_right h1 (hW t ht).le
      _ ≤ K / W 0 := div_le_div_of_nonneg_left hK0 hW0 (hWmono ⟨le_rfl, hX.le⟩ ht ht.1)
  have hSne : S.Nonempty := ⟨_, 0, ⟨le_rfl, hX.le⟩, rfl⟩
  set Q := sSup S with hQ
  have hle : ∀ t ∈ Icc 0 X, |y' t| ≤ Q * W t := by
    intro t ht
    have := le_csSup hSbdd ⟨t, ht, rfl⟩
    simp only at this
    rwa [div_le_iff₀ (hW t ht)] at this
  have hQ0 : 0 ≤ Q := le_trans (div_nonneg (abs_nonneg _) hW0.le) (le_csSup hSbdd ⟨0, ⟨le_rfl, hX.le⟩, rfl⟩)
  -- the pointwise estimate
  have hpt : ∀ t ∈ Icc 0 X, |y' t| / W t ≤ ρ * (2 / h + h * B) + Q / 2 := by
    intro t ht
    set p := min t (X - h) with hp
    have hp0 : 0 ≤ p := le_min ht.1 (by linarith)
    have hpt : p ≤ t := min_le_left _ _
    have hph : p + h ≤ X := by have := min_le_right t (X - h); linarith
    have htph : t ≤ p + h := by
      rcases le_total t (X - h) with h1 | h1
      · rw [hp, min_eq_left h1]; linarith
      · rw [hp, min_eq_right h1]; linarith [ht.2]
    have hJ : Icc p (p + h) ⊆ Icc 0 X := Icc_subset_Icc hp0 hph
    have hWJ : ∀ s ∈ Icc p (p + h), W s ≤ ρ * W t := by
      intro s hs
      have h1 : W s ≤ W (p + h) := hWmono (hJ hs) ⟨by linarith, hph⟩ hs.2
      have h2 : W (p + h) ≤ ρ * W p := hWstep p ⟨hp0, by linarith⟩ hph
      have h3 : W p ≤ W t := hWmono ⟨hp0, by linarith⟩ ht hpt
      have := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ ρ)
      linarith
    have hWt := hW t ht
    have hL := landau_interval (y := y) (y' := y') (y'' := y'') (p := p) (h := h)
      (M0 := ρ * W t) (M2 := (A * Q + B) * (ρ * W t)) hh
      (fun s hs => hy s (hJ hs)) (fun s hs => hy' s (hJ hs))
      (fun s hs => le_trans (hy0 s (hJ hs)) (hWJ s hs))
      (fun s hs => by
        have h1 := hy2 s (hJ hs)
        have h2 := hle s (hJ hs)
        have h3 := hWJ s hs
        have hWs := hW s (hJ hs)
        calc |y'' s| ≤ A * |y' s| + B * W s := h1
          _ ≤ A * (Q * W s) + B * W s := by gcongr
          _ = (A * Q + B) * W s := by ring
          _ ≤ (A * Q + B) * (ρ * W t) := mul_le_mul_of_nonneg_left h3 (by positivity))
      ⟨hpt, htph⟩
    rw [div_le_iff₀ hWt]
    have e : 2 * (ρ * W t) / h + h * ((A * Q + B) * (ρ * W t)) =
        (ρ * (2 / h + h * B) + ρ * A * h * Q) * W t := by
      field_simp
      ring
    rw [e] at hL
    have hAQ : ρ * A * h * Q ≤ Q / 2 := by nlinarith
    nlinarith
  have hQle : Q ≤ ρ * (2 / h + h * B) + Q / 2 :=
    csSup_le hSne (by rintro _ ⟨t, ht, rfl⟩; exact hpt t ht)
  intro t ht
  have h1 := hle t ht
  have h2 : Q ≤ 2 * (ρ * (2 / h + h * B)) := by linarith
  calc |y' t| ≤ Q * W t := h1
    _ ≤ 2 * (ρ * (2 / h + h * B)) * W t := mul_le_mul_of_nonneg_right h2 (hW t ht).le
    _ = 2 * ρ * (2 / h + h * B) * W t := by ring

/-- The weight `W(x) = 2𝔐e^{−κ(x_c − x)} + δ` of the value bound. -/
lemma fastloc_weight {M κ xc δ h : ℝ} (hM : 0 ≤ M) (hκ : 0 ≤ κ) (hδ : 0 < δ) (hh : 0 ≤ h) :
    (∀ t, 0 < 2 * M * exp (-(κ * (xc - t))) + δ) ∧
    Monotone (fun t => 2 * M * exp (-(κ * (xc - t))) + δ) ∧
    ∀ t, 2 * M * exp (-(κ * (xc - (t + h)))) + δ ≤
      exp (κ * h) * (2 * M * exp (-(κ * (xc - t))) + δ) := by
  refine ⟨fun t => by positivity, fun s t hst => ?_, fun t => ?_⟩
  · have : exp (-(κ * (xc - s))) ≤ exp (-(κ * (xc - t))) := by
      rw [exp_le_exp]; nlinarith
    simp only
    nlinarith
  · have e : exp (-(κ * (xc - (t + h)))) = exp (κ * h) * exp (-(κ * (xc - t))) := by
      rw [← exp_add]; ring_nf
    rw [e]
    have h1 : 1 ≤ exp (κ * h) := one_le_exp (by positivity)
    nlinarith [exp_pos (-(κ * (xc - t))), exp_pos (κ * h)]

/-- **Lemma `rc9:fastloc`, cold-side derivative bounds.** -/
theorem fastloc_cold_deriv {ν a μ L lam ε M κ δ xc P : ℝ} {E f u u' u'' v v' v'' : ℝ → ℝ}
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (ha : 0 ≤ a) (hμ0 : 0 ≤ μ) (hμ : μ ≤ lam) (hL : 0 ≤ L)
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (hκ : 0 ≤ κ) (hδ : 0 < δ) (hP : 0 < P) (hxc1 : xc ≤ 1)
    (hPxc : 1 / P ≤ xc)
    (hsmall : exp (κ / P) * (a / ν) * (1 / P) ≤ 1 / 2)
    (hu : ∀ t ∈ Icc 0 xc, HasDerivAt u (u' t) t) (hu' : ∀ t ∈ Icc 0 xc, HasDerivAt u' (u'' t) t)
    (hv : ∀ t ∈ Icc 0 xc, HasDerivAt v (v' t) t) (hv' : ∀ t ∈ Icc 0 xc, HasDerivAt v' (v'' t) t)
    (hE : ∀ t ∈ Icc 0 xc, 0 ≤ E t ∧ E t ≤ ε) (hEf : ∀ t ∈ Icc 0 xc, 0 ≤ E t * f t ∧ E t * f t ≤ ε)
    (hequ : ∀ t ∈ Icc 0 xc,
      ν * u'' t = a * t * u' t + (lam - μ + E t) * u t + E t * f t * v t)
    (heqv : ∀ t ∈ Icc 0 xc, v'' t = a * t * v' t + (lam - L * (E t * f t)) * v t - L * E t * u t)
    (hval : ∀ t ∈ Icc 0 xc, |u t| + |v t| ≤ 2 * M * exp (-(κ * (xc - t))) + δ) :
    ∀ t ∈ Icc 0 xc,
      |u' t| ≤ 2 * exp (κ / P) * (2 * P + (lam + 2 * ε) / ν / P) *
        (2 * M * exp (-(κ * (xc - t))) + δ) ∧
      |v' t| ≤ 2 * exp (κ / P) * (2 * P + (lam + 2 * L * ε) / P) *
        (2 * M * exp (-(κ * (xc - t))) + δ) := by
  set W : ℝ → ℝ := fun t => 2 * M * exp (-(κ * (xc - t))) + δ with hWdef
  obtain ⟨hWpos, hWmono, hWstep⟩ := fastloc_weight (xc := xc) hM hκ hδ (by positivity : (0:ℝ) ≤ 1 / P)
  have hlam : 0 ≤ lam := le_trans hμ0 hμ
  have hρ : 1 ≤ exp (κ / P) := one_le_exp (by positivity)
  have hstep : ∀ t ∈ Icc 0 xc, t + 1 / P ≤ xc → W (t + 1 / P) ≤ exp (κ / P) * W t := by
    intro t _ _
    have := hWstep t
    rwa [show κ * (1 / P) = κ / P by ring] at this
  have hu0 : ∀ t ∈ Icc 0 xc, |u t| ≤ W t := fun t ht => by
    have := hval t ht; have := abs_nonneg (v t); simp only [hWdef]; linarith
  have hv0 : ∀ t ∈ Icc 0 xc, |v t| ≤ W t := fun t ht => by
    have := hval t ht; have := abs_nonneg (u t); simp only [hWdef]; linarith
  have hP1 : (1 : ℝ) / P * P = 1 := by field_simp
  have partU : ∀ t ∈ Icc 0 xc, |u' t| ≤ 2 * exp (κ / P) * (2 * P + (lam + 2 * ε) / ν / P) *
      (2 * M * exp (-(κ * (xc - t))) + δ) := by
    have hU := weighted_interpolation (y := u) (y' := u') (y'' := u'') (W := W) (X := xc)
      (h := 1 / P) (A := a / ν) (B := (lam + 2 * ε) / ν) (ρ := exp (κ / P)) (by positivity)
      hPxc (by positivity) (by positivity) hρ hu hu' (fun t _ => hWpos t)
      (hWmono.monotoneOn _) hstep hu0 (fun t ht => by
        have h1 := hequ t ht
        obtain ⟨e0, e1⟩ := hE t ht
        obtain ⟨g0, g1⟩ := hEf t ht
        have ht1 : t ≤ 1 := ht.2.trans hxc1
        have hu'' : u'' t = (a * t * u' t + (lam - μ + E t) * u t + E t * f t * v t) / ν := by
          rw [← h1]; field_simp
        rw [hu'', abs_div, abs_of_pos hν0, div_le_iff₀ hν0]
        have k1 : |a * t * u' t| ≤ a * |u' t| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg ht.1]
          have := mul_le_mul_of_nonneg_left ht1 (mul_nonneg ha (abs_nonneg (u' t)))
          nlinarith
        have k2 : |(lam - μ + E t) * u t| ≤ (lam + ε) * W t := by
          rw [abs_mul, abs_of_nonneg (by linarith)]
          exact mul_le_mul (by linarith) (hu0 t ht) (abs_nonneg _) (by linarith)
        have k3 : |E t * f t * v t| ≤ ε * W t := by
          rw [abs_mul, abs_of_nonneg g0]
          exact mul_le_mul g1 (hv0 t ht) (abs_nonneg _) hε
        have k4 := abs_add_le (a * t * u' t + (lam - μ + E t) * u t) (E t * f t * v t)
        have k5 := abs_add_le (a * t * u' t) ((lam - μ + E t) * u t)
        have e : (a / ν * |u' t| + (lam + 2 * ε) / ν * W t) * ν =
            a * |u' t| + (lam + 2 * ε) * W t := by field_simp
        rw [e]
        nlinarith)
      (by rw [show exp (κ / P) * (a / ν) * (1 / P) = exp (κ / P) * (a / ν) * (1 / P) from rfl]
          exact hsmall)
    intro t ht
    have := hU t ht
    have e : 2 / (1 / P) + 1 / P * ((lam + 2 * ε) / ν) = 2 * P + (lam + 2 * ε) / ν / P := by
      field_simp
    rw [e] at this
    exact this
  have partV : ∀ t ∈ Icc 0 xc, |v' t| ≤ 2 * exp (κ / P) * (2 * P + (lam + 2 * L * ε) / P) *
      (2 * M * exp (-(κ * (xc - t))) + δ) := by
    have hsmall' : exp (κ / P) * a * (1 / P) ≤ 1 / 2 := by
      have : exp (κ / P) * a * (1 / P) ≤ exp (κ / P) * (a / ν) * (1 / P) := by
        have : a ≤ a / ν := by rw [le_div_iff₀ hν0]; nlinarith
        gcongr
      linarith
    have hV := weighted_interpolation (y := v) (y' := v') (y'' := v'') (W := W) (X := xc)
      (h := 1 / P) (A := a) (B := lam + 2 * L * ε) (ρ := exp (κ / P)) (by positivity)
      hPxc ha (by positivity) hρ hv hv' (fun t _ => hWpos t)
      (hWmono.monotoneOn _) hstep hv0 (fun t ht => by
        rw [heqv t ht]
        obtain ⟨e0, e1⟩ := hE t ht
        obtain ⟨g0, g1⟩ := hEf t ht
        have ht1 : t ≤ 1 := ht.2.trans hxc1
        have k1 : |a * t * v' t| ≤ a * |v' t| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg ht.1]
          have := mul_le_mul_of_nonneg_left ht1 (mul_nonneg ha (abs_nonneg (v' t)))
          nlinarith
        have k2 : |(lam - L * (E t * f t)) * v t| ≤ (lam + L * ε) * W t := by
          rw [abs_mul]
          refine mul_le_mul ?_ (hv0 t ht) (abs_nonneg _) (by positivity)
          rw [abs_le]
          constructor <;> nlinarith
        have k3 : |L * E t * u t| ≤ L * ε * W t := by
          rw [abs_mul, abs_mul, abs_of_nonneg hL, abs_of_nonneg e0]
          exact mul_le_mul (mul_le_mul_of_nonneg_left e1 hL) (hu0 t ht) (abs_nonneg _)
            (by positivity)
        have k4 := abs_sub (a * t * v' t + (lam - L * (E t * f t)) * v t) (L * E t * u t)
        have k5 := abs_add_le (a * t * v' t) ((lam - L * (E t * f t)) * v t)
        nlinarith)
      hsmall'
    intro t ht
    have := hV t ht
    have e : 2 / (1 / P) + 1 / P * (lam + 2 * L * ε) = 2 * P + (lam + 2 * L * ε) / P := by
      field_simp
    rw [e] at this
    exact this
  exact fun t ht => ⟨partU t ht, partV t ht⟩

end ThermoBlowup
