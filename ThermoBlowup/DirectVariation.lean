/-
# The integrated slope bound and Lemma `directv4:lem:Xlow`

> **Lemma `directv4:lem:psiv-hot`** (last assertion). Consequently, for `ξ ≥ ξ₊`,
> `|ψ_v(ξ) - ψ_v(ξ₊)| ≤ 3a^{-1}|λ|S_v(ξ - ξ₊) + CP^{-c_fM}(A₊ + S_v)(1 + ξ - ξ₊)`.
>                                                                  `(directv4:eq:psiv-hot-int)`
> Proof: integrate the slope bounds, using `∫_{ξ₊}^2 P^{1-c_fM}e^{-c_f(η(t)-Z)}dt ≤ P^{-c_fM}/c_f`
> and `a^{-1}e^{-c_fP} ≤ P^{-c_fM}`.

> **Lemma `directv4:lem:Xlow`.**
> `|ψ_v(ξ₊)| ≤ N(a)P^{1/2}‖ψ‖ + (3/(16a) + CP^{-c_fM})S_v + CP^{-c_fM}A₊`.
> Proof: let `J := [ξ₊, ξ₊ + a^{-1}]`. By `(directv4:eq:psiv-hot-int)` and `|λ| ≤ a/16`, `ψ_v`
> varies on `J` by at most `δ := (3/(16a) + CP^{-c_fM})S_v + CP^{-c_fM}A₊`. Also
> `∫_J m ≥ e^{-1-o(1)}m(1)/a`. Hence
> `‖ψ‖ ≥ (∫_J ψ_v²m)^{1/2} ≥ (|ψ_v(ξ₊)| - δ)₊e^{-1/2-o(1)}(m(1)/a)^{1/2}`, and
> `(a/m(1))^{1/2} ≤ N(a)P^{1/2}` by (H1).

## What is formalized

* `variation_bound`: `|ψ(x₁) - ψ(x₀)| ≤ α(x₁ - x₀) + ∫_{x₀}^{x₁}β` when `|ψ'| ≤ α + β`.
* `integral_exp_decay_le`: `∫_{x₀}^{x₁} e^{-κ(t-x₀)}dt ≤ 1/κ`.
* `psiv_hot_int`: `(directv4:eq:psiv-hot-int)` for a slope bounded by
  `α + K₁e^{-κ(t-ξ₊)} + K₂` (the two cases of `lem:psiv-hot` together, with `κ = c_fP`,
  `K₁ = CP^{1-c_fM}(A₊ + S_v)` and `K₂ = Ca^{-1}e^{-c_fP}(A₊ + S_v)`):
  `|ψ_v(ξ) - ψ_v(ξ₊)| ≤ α(ξ - ξ₊) + (K₁/κ + K₂)(1 + ξ - ξ₊)`.
* `gw_shift`: `m(ξ + 1/a) = m(ξ)e^{-ξ - 1/(2a)}`, the exact form of `∫_J m ≥ e^{-1-o(1)}m(1)/a`.
* `xlow_bound`: if `ψ_v` varies on `J` by at most `δ` and `∫_J ψ_v²m ≤ N²`, then
  `|ψ_v(ξ₊)| ≤ δ + N(a e^{ξ₊ + 1/(2a)}/m(ξ₊))^{1/2}`.
* `xlow_from_slope`: Lemma `directv4:lem:Xlow` from the slope bound: with `α = 3|λ|S_v/a` and
  `|λ| ≤ a/16`,
  `|ψ_v(ξ₊)| ≤ ‖ψ‖(a e^{ξ₊ + 1/(2a)}/m(ξ₊))^{1/2} + 3S_v/(16a) + (K₁/κ + K₂)(1 + 1/a)`.
  With `ξ₊ = 1 + o(1)` and (H1), `(a e^{ξ₊+1/(2a)}/m(ξ₊))^{1/2} ≤ N(a)P^{1/2}`.
-/
import ThermoBlowup.DirectSlope
import ThermoBlowup.DirectHot

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- **Variation from a slope bound.** If `|ψ'| ≤ α + β` on `[x₀, x₁]`, with `ψ'`, `β`
continuous, then `|ψ(x₁) - ψ(x₀)| ≤ α(x₁ - x₀) + ∫_{x₀}^{x₁} β`. -/
theorem variation_bound {x₀ x₁ α : ℝ} {ψ ψ' β : ℝ → ℝ} (h01 : x₀ ≤ x₁)
    (hd : ∀ t ∈ Icc x₀ x₁, HasDerivAt ψ (ψ' t) t) (hc : ContinuousOn ψ' (Icc x₀ x₁))
    (hβc : ContinuousOn β (Icc x₀ x₁)) (hb : ∀ t ∈ Icc x₀ x₁, |ψ' t| ≤ α + β t) :
    |ψ x₁ - ψ x₀| ≤ α * (x₁ - x₀) + ∫ t in x₀..x₁, β t := by
  have hI : uIcc x₀ x₁ = Icc x₀ x₁ := uIcc_of_le h01
  have hint : IntervalIntegrable ψ' volume x₀ x₁ := by
    apply ContinuousOn.intervalIntegrable
    rw [hI]
    exact hc
  have hβint : IntervalIntegrable β volume x₀ x₁ := by
    apply ContinuousOn.intervalIntegrable
    rw [hI]
    exact hβc
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (hI ▸ ht)) hint
  rw [← hFTC]
  have h1 := intervalIntegral.abs_integral_le_integral_abs (f := ψ') (μ := volume) h01
  have h2 : ∫ t in x₀..x₁, |ψ' t| ≤ ∫ t in x₀..x₁, (α + β t) := by
    refine intervalIntegral.integral_mono_on h01 hint.abs ?_ hb
    exact (intervalIntegrable_const).add hβint
  have h3 : ∫ t in x₀..x₁, (α + β t) = α * (x₁ - x₀) + ∫ t in x₀..x₁, β t := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hβint,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

/-- `∫_{x₀}^{x₁} e^{-κ(t - x₀)}dt ≤ 1/κ` for `κ > 0`. -/
lemma integral_exp_decay_le {κ x₀ x₁ : ℝ} (hκ : 0 < κ) :
    ∫ t in x₀..x₁, exp (-κ * (t - x₀)) ≤ 1 / κ := by
  have hd : ∀ t ∈ uIcc x₀ x₁, HasDerivAt (fun t => -1 / κ * exp (-κ * (t - x₀)))
      (exp (-κ * (t - x₀))) t := by
    intro t _
    refine ((hasDerivAt_expAff (-κ) x₀ t).const_mul (-1 / κ)).congr_deriv ?_
    rw [show -1 / κ * (-κ * exp (-κ * (t - x₀))) = κ / κ * exp (-κ * (t - x₀)) by ring,
      div_self hκ.ne', one_mul]
  have hint : IntervalIntegrable (fun t => exp (-κ * (t - x₀))) volume x₀ x₁ :=
    (by fun_prop : Continuous fun t => exp (-κ * (t - x₀))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hpos := exp_pos (-κ * (x₁ - x₀))
  rw [sub_self, mul_zero, exp_zero]
  have e : -1 / κ * exp (-κ * (x₁ - x₀)) - -1 / κ * 1 = 1 / κ - exp (-κ * (x₁ - x₀)) / κ := by
    ring
  rw [e]
  have : 0 < exp (-κ * (x₁ - x₀)) / κ := div_pos hpos hκ
  linarith

/-- **`(directv4:eq:psiv-hot-int)`.** If `|ψ_v'(t)| ≤ α + K₁e^{-κ(t-ξ₊)} + K₂` on `[ξ₊, ξ]`,
then `|ψ_v(ξ) - ψ_v(ξ₊)| ≤ α(ξ - ξ₊) + (K₁/κ + K₂)(1 + ξ - ξ₊)`. -/
theorem psiv_hot_int {ξp ξ α K₁ K₂ κ : ℝ} {ψv ψv' : ℝ → ℝ} (hξ : ξp ≤ ξ) (hκ : 0 < κ)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hd : ∀ t ∈ Icc ξp ξ, HasDerivAt ψv (ψv' t) t) (hc : ContinuousOn ψv' (Icc ξp ξ))
    (hb : ∀ t ∈ Icc ξp ξ, |ψv' t| ≤ α + (K₁ * exp (-κ * (t - ξp)) + K₂)) :
    |ψv ξ - ψv ξp| ≤ α * (ξ - ξp) + (K₁ / κ + K₂) * (1 + ξ - ξp) := by
  have hβc : ContinuousOn (fun t => K₁ * exp (-κ * (t - ξp)) + K₂) (Icc ξp ξ) := by
    fun_prop
  have h := variation_bound (β := fun t => K₁ * exp (-κ * (t - ξp)) + K₂) hξ hd hc hβc hb
  have hint : IntervalIntegrable (fun t => exp (-κ * (t - ξp))) volume ξp ξ :=
    (by fun_prop : Continuous fun t => exp (-κ * (t - ξp))).intervalIntegrable _ _
  have h2 : ∫ t in ξp..ξ, (K₁ * exp (-κ * (t - ξp)) + K₂) =
      K₁ * (∫ t in ξp..ξ, exp (-κ * (t - ξp))) + K₂ * (ξ - ξp) := by
    rw [intervalIntegral.integral_add (hint.const_mul K₁) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [h2] at h
  have h3 : K₁ * (∫ t in ξp..ξ, exp (-κ * (t - ξp))) ≤ K₁ * (1 / κ) :=
    mul_le_mul_of_nonneg_left (integral_exp_decay_le hκ) hK₁
  have h4 : 0 ≤ K₁ / κ * (ξ - ξp) := mul_nonneg (div_nonneg hK₁ hκ.le) (by linarith)
  have e : (K₁ / κ + K₂) * (1 + ξ - ξp) = K₁ * (1 / κ) + K₁ / κ * (ξ - ξp) + K₂ * (ξ - ξp) + K₂ := by
    ring
  linarith

/-- `m(ξ + 1/a) = m(ξ)e^{-(ξ + 1/(2a))}`. -/
lemma gw_shift {a : ℝ} (ha : a ≠ 0) (ξ : ℝ) :
    gw a (ξ + 1 / a) = gw a ξ * exp (-(ξ + 1 / (2 * a))) := by
  unfold gw
  rw [← exp_add]
  congr 1
  field_simp
  ring

/-- **Lemma `directv4:lem:Xlow`, the averaging step.** If `|ψ_v(t) - ψ_v(ξ₊)| ≤ δ` on
`J = [ξ₊, ξ₊ + 1/a]` and `∫_J ψ_v²m ≤ N²`, then
`|ψ_v(ξ₊)| ≤ δ + N(a e^{ξ₊ + 1/(2a)}/m(ξ₊))^{1/2}`. -/
theorem xlow_bound {a ξp δ N : ℝ} {ψv : ℝ → ℝ} (ha : 0 < a) (hξp : 0 ≤ ξp) (hN : 0 ≤ N) (hc : ContinuousOn ψv (Icc ξp (ξp + 1 / a)))
    (hvar : ∀ t ∈ Icc ξp (ξp + 1 / a), |ψv t - ψv ξp| ≤ δ)
    (hnorm : ∫ t in ξp..(ξp + 1 / a), ψv t ^ 2 * gw a t ≤ N ^ 2) :
    |ψv ξp| ≤ δ + N * √(a * exp (ξp + 1 / (2 * a)) / gw a ξp) := by
  have hJ : ξp ≤ ξp + 1 / a := by have : 0 < 1 / a := by positivity
                                  linarith
  set g₀ := gw a (ξp + 1 / a) with hg₀
  have hg₀pos : 0 < g₀ := gw_pos a _
  have hratio : a / g₀ = a * exp (ξp + 1 / (2 * a)) / gw a ξp := by
    rw [hg₀, gw_shift ha.ne', exp_neg]
    field_simp
  rw [← hratio]
  have hsq : 0 ≤ N * √(a / g₀) := mul_nonneg hN (Real.sqrt_nonneg _)
  by_cases hsmall : |ψv ξp| ≤ δ
  · linarith
  push Not at hsmall
  set d := |ψv ξp| - δ with hd
  have hd0 : 0 < d := by linarith
  -- on `J`, `ψ_v² m ≥ d² m(ξ₊ + 1/a)`
  have hpt : ∀ t ∈ Icc ξp (ξp + 1 / a), d ^ 2 * g₀ ≤ ψv t ^ 2 * gw a t := by
    intro t ht
    have h1 : d ≤ |ψv t| := by
      have := hvar t ht
      have h2 : |ψv ξp| - |ψv t| ≤ |ψv t - ψv ξp| := by
        have := abs_sub_abs_le_abs_sub (ψv ξp) (ψv t)
        rw [abs_sub_comm] at this
        linarith
      linarith
    have h3 : d ^ 2 ≤ ψv t ^ 2 := by
      rw [← sq_abs (ψv t)]
      exact pow_le_pow_left₀ hd0.le h1 2
    have h4 : g₀ ≤ gw a t := gw_le_of_le ha.le (le_trans hξp ht.1) ht.2
    exact mul_le_mul h3 h4 hg₀pos.le (sq_nonneg _)
  have hint : IntervalIntegrable (fun t => ψv t ^ 2 * gw a t) volume ξp (ξp + 1 / a) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hJ]
    exact (hc.pow 2).mul (continuous_gw a).continuousOn
  have hlow : ∫ t in ξp..(ξp + 1 / a), d ^ 2 * g₀ ≤
      ∫ t in ξp..(ξp + 1 / a), ψv t ^ 2 * gw a t :=
    intervalIntegral.integral_mono_on hJ intervalIntegrable_const hint hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  have hlen : ξp + 1 / a - ξp = 1 / a := by ring
  rw [hlen] at hlow
  -- hence `d² ≤ N² a/g₀`
  have hd2 : d ^ 2 ≤ N ^ 2 * (a / g₀) := by
    have h1 : 1 / a * (d ^ 2 * g₀) ≤ N ^ 2 := le_trans hlow hnorm
    have e : d ^ 2 = 1 / a * (d ^ 2 * g₀) * (a / g₀) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hdle : d ≤ N * √(a / g₀) := by
    rw [← Real.sqrt_sq hN, ← Real.sqrt_mul (sq_nonneg N)]
    exact (Real.le_sqrt hd0.le (by positivity)).mpr hd2
  linarith

/-- **Lemma `directv4:lem:Xlow`.** If `|ψ_v'(t)| ≤ 3|λ|S_v/a + K₁e^{-κ(t-ξ₊)} + K₂` on
`J = [ξ₊, ξ₊ + 1/a]` (the slope bounds of `lem:psiv-hot`), `|λ| ≤ a/16` and `∫_J ψ_v²m ≤ ‖ψ‖²`,
then `|ψ_v(ξ₊)| ≤ ‖ψ‖(a e^{ξ₊+1/(2a)}/m(ξ₊))^{1/2} + 3S_v/(16a) + (K₁/κ + K₂)(1 + 1/a)`. -/
theorem xlow_from_slope {a ξp lam Sv K₁ K₂ κ N : ℝ} {ψv ψv' : ℝ → ℝ} (ha : 0 < a)
    (hξp : 0 ≤ ξp) (hlam : |lam| ≤ a / 16) (hSv : 0 ≤ Sv) (hκ : 0 < κ) (hK₁ : 0 ≤ K₁)
    (hK₂ : 0 ≤ K₂) (hN : 0 ≤ N)
    (hd : ∀ t ∈ Icc ξp (ξp + 1 / a), HasDerivAt ψv (ψv' t) t)
    (hc : ContinuousOn ψv' (Icc ξp (ξp + 1 / a)))
    (hb : ∀ t ∈ Icc ξp (ξp + 1 / a),
      |ψv' t| ≤ 3 * |lam| * Sv / a + (K₁ * exp (-κ * (t - ξp)) + K₂))
    (hnorm : ∫ t in ξp..(ξp + 1 / a), ψv t ^ 2 * gw a t ≤ N ^ 2) :
    |ψv ξp| ≤ N * √(a * exp (ξp + 1 / (2 * a)) / gw a ξp) + 3 * Sv / (16 * a) +
      (K₁ / κ + K₂) * (1 + 1 / a) := by
  have hJ : ξp ≤ ξp + 1 / a := by have : 0 < 1 / a := by positivity
                                  linarith
  set δ := 3 * Sv / (16 * a) + (K₁ / κ + K₂) * (1 + 1 / a)
  have hψc : ContinuousOn ψv (Icc ξp (ξp + 1 / a)) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  have hvar : ∀ t ∈ Icc ξp (ξp + 1 / a), |ψv t - ψv ξp| ≤ δ := by
    intro t ht
    have hsub : Icc ξp t ⊆ Icc ξp (ξp + 1 / a) := Icc_subset_Icc le_rfl ht.2
    have h := psiv_hot_int ht.1 hκ hK₁ hK₂ (fun s hs => hd s (hsub hs)) (hc.mono hsub)
      (fun s hs => hb s (hsub hs))
    have h1 : t - ξp ≤ 1 / a := by linarith [ht.2]
    have h2 : 0 ≤ t - ξp := by linarith [ht.1]
    have h3 : 3 * |lam| * Sv / a * (t - ξp) ≤ 3 * Sv / (16 * a) := by
      have h4 : 3 * |lam| * Sv / a ≤ 3 * (a / 16) * Sv / a := by
        apply div_le_div_of_nonneg_right _ ha.le
        have := mul_le_mul_of_nonneg_right hlam hSv
        nlinarith
      have h5 : 3 * (a / 16) * Sv / a = 3 * Sv / 16 := by field_simp
      rw [h5] at h4
      have h6 : 3 * |lam| * Sv / a * (t - ξp) ≤ 3 * Sv / 16 * (1 / a) :=
        mul_le_mul h4 h1 h2 (by positivity)
      have e : 3 * Sv / 16 * (1 / a) = 3 * Sv / (16 * a) := by field_simp
      linarith
    have h7 : (K₁ / κ + K₂) * (1 + t - ξp) ≤ (K₁ / κ + K₂) * (1 + 1 / a) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h := xlow_bound ha hξp hN hψc hvar hnorm
  linarith

end ThermoBlowup
