/-
Copyright (c) 2026. All rights reserved.

# The hot-side lemmas of the direct adjoint argument in the paper's form

For a solution `(u, v)` of the real adjoint system (`RowODE`) with the qualitative growth
(`RowGrowth`) and the profile hypotheses (`DirectHyp`):

* `RowODE.flux_all`: both forms of the fluxes `(directv4:eq:F1)`, `(directv4:eq:F2)` for every
  `ξ ≥ 0`, and the global identities `(G1)`, `(G2)` (Lemma `directv4:lem:flux`);
* `RowODE.slope_far`: the slope bound of Lemma `directv4:lem:psiv-hot` for `ξ ≥ 2`;
* `actual_hot12_K`: `(directv4:eq:hot1)` and `(directv4:eq:hot2)` for **every** `K` with
  `|F_ς| ≤ (K/2)W(1 + ξ)⁵` on `[ξ₊, ∞)`, in particular for `K_h = 2 sup|F_ς|/(W(1 + ξ)⁵)`
  (Lemma `directv4:lem:hot`).
-/
import ThermoBlowup.EigenRowFamily

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

section FluxAll

variable {a ν lam μ : ℝ} {E F u u' v v' : ℝ → ℝ}

/-- `m g` is integrable on `(0, ∞)` for `g` continuous on `[0, ∞)` with `|g| ≤ C(1 + t)`. -/
lemma gw_lin_integrable {C : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hb : ∀ t, 0 ≤ t → |g t| ≤ C * (1 + t)) : IntegrableOn (fun t => gw a t * g t) (Ioi 0) :=
  integrableOn_gw_of_poly (r := 1) ha le_rfl zero_le_one hg (fun t ht => by
    rw [Real.rpow_one]; exact hb t ht)

/-- **Lemma `directv4:lem:flux` for a solution of the adjoint system** with linear growth,
vanishing Gaussian fluxes and bounded coefficients: for every `ξ ≥ 0`, with `ς = -u + Lv`,
`m(ξ)v'(ξ) = ∫_0^ξ m(λv - Fς) = -∫_ξ^∞ m(λv - Fς)` (`(directv4:eq:F1)`, `F = Ef`),
`νm(ξ)(u'(ξ) + a(L - 1)ξu(ξ)) = ∫_0^ξ m((λ - μ)u - Eς) = -∫_ξ^∞ m((λ - μ)u - Eς)`
(`(directv4:eq:F2)`, the left side being `νm_ν(ξ)Ψ'(ξ)`, `Ψ = hu`), and
`(G1)` `∫_0^∞ mEς = (λ - μ)∫_0^∞ mu`, `(G2)` `∫_0^∞ mFς = λ∫_0^∞ mv`. -/
theorem RowODE.flux_all (R : RowODE a ν lam μ E F u u' v v') (G : RowGrowth a ν u u' v v')
    (ha : 0 < a) (hν : 0 < ν) (hEc : ContinuousOn E (Ici 0)) (hFc : ContinuousOn F (Ici 0))
    {KE KF : ℝ} (hEb : ∀ x, 0 ≤ x → |E x| ≤ KE) (hFb : ∀ x, 0 ≤ x → |F x| ≤ KF) :
    (∀ ξ, 0 ≤ ξ →
      gw a ξ * v' ξ = ∫ x in (0 : ℝ)..ξ, gw a x * (lam * v x - F x * (-u x + ν⁻¹ * v x)) ∧
      gw a ξ * v' ξ = -∫ x in Ioi ξ, gw a x * (lam * v x - F x * (-u x + ν⁻¹ * v x)) ∧
      ν * gw a ξ * (u' ξ + a * (ν⁻¹ - 1) * ξ * u ξ) =
        ∫ x in (0 : ℝ)..ξ, gw a x * ((lam - μ) * u x - E x * (-u x + ν⁻¹ * v x)) ∧
      ν * gw a ξ * (u' ξ + a * (ν⁻¹ - 1) * ξ * u ξ) =
        -∫ x in Ioi ξ, gw a x * ((lam - μ) * u x - E x * (-u x + ν⁻¹ * v x))) ∧
    ∫ x in Ioi 0, gw a x * (E x * (-u x + ν⁻¹ * v x)) = (lam - μ) * ∫ x in Ioi 0, gw a x * u x ∧
    ∫ x in Ioi 0, gw a x * (F x * (-u x + ν⁻¹ * v x)) = lam * ∫ x in Ioi 0, gw a x * v x := by
  obtain ⟨C, hC⟩ := G.lin
  have hL0 : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν.le
  have hu : ∀ t, 0 ≤ t → |u t| ≤ |C| * (1 + t) := fun t ht =>
    (hC t ht).1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))
  have hv : ∀ t, 0 ≤ t → |v t| ≤ |C| * (1 + t) := fun t ht =>
    (hC t ht).2.1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))
  have hς : ∀ t, 0 ≤ t → |-u t + ν⁻¹ * v t| ≤ (|C| + ν⁻¹ * |C|) * (1 + t) := by
    intro t ht
    calc |-u t + ν⁻¹ * v t| ≤ |u t| + ν⁻¹ * |v t| := by
          have := abs_add_le (-u t) (ν⁻¹ * v t)
          rwa [abs_neg, abs_mul, abs_of_nonneg hL0] at this
      _ ≤ |C| * (1 + t) + ν⁻¹ * (|C| * (1 + t)) := by gcongr <;> [exact hu t ht; exact hv t ht]
      _ = (|C| + ν⁻¹ * |C|) * (1 + t) := by ring
  have hςc : ContinuousOn (fun t => -u t + ν⁻¹ * v t) (Ici 0) :=
    R.cu.neg.add (continuousOn_const.mul R.cv)
  have hKE : 0 ≤ KE := le_trans (abs_nonneg _) (hEb 0 le_rfl)
  have hKF : 0 ≤ KF := le_trans (abs_nonneg _) (hFb 0 le_rfl)
  have iu : IntegrableOn (fun t => gw a t * u t) (Ioi 0) := gw_lin_integrable ha R.cu hu
  have iv : IntegrableOn (fun t => gw a t * v t) (Ioi 0) := gw_lin_integrable ha R.cv hv
  have iEς : IntegrableOn (fun t => gw a t * (E t * (-u t + ν⁻¹ * v t))) (Ioi 0) :=
    gw_lin_integrable (C := KE * (|C| + ν⁻¹ * |C|)) ha (hEc.mul hςc) (fun t ht => by
      rw [abs_mul]
      calc |E t| * |-u t + ν⁻¹ * v t| ≤ KE * ((|C| + ν⁻¹ * |C|) * (1 + t)) :=
            mul_le_mul (hEb t ht) (hς t ht) (abs_nonneg _) hKE
        _ = KE * (|C| + ν⁻¹ * |C|) * (1 + t) := by ring)
  have iFς : IntegrableOn (fun t => gw a t * (F t * (-u t + ν⁻¹ * v t))) (Ioi 0) :=
    gw_lin_integrable (C := KF * (|C| + ν⁻¹ * |C|)) ha (hFc.mul hςc) (fun t ht => by
      rw [abs_mul]
      calc |F t| * |-u t + ν⁻¹ * v t| ≤ KF * ((|C| + ν⁻¹ * |C|) * (1 + t)) :=
            mul_le_mul (hFb t ht) (hς t ht) (abs_nonneg _) hKF
        _ = KF * (|C| + ν⁻¹ * |C|) * (1 + t) := by ring)
  have e1 : (fun x => gw a x * (lam * v x - F x * (-u x + ν⁻¹ * v x))) =
      fun x => lam * (gw a x * v x) - gw a x * (F x * (-u x + ν⁻¹ * v x)) := by
    funext x; ring
  have e2 : (fun x => gw a x * ((lam - μ) * u x - E x * (-u x + ν⁻¹ * v x))) =
      fun x => (lam - μ) * (gw a x * u x) - gw a x * (E x * (-u x + ν⁻¹ * v x)) := by
    funext x; ring
  have ig1 : IntegrableOn (fun x => gw a x * (lam * v x - F x * (-u x + ν⁻¹ * v x))) (Ioi 0) := by
    rw [e1]; exact (iv.const_mul lam).sub iFς
  have ig2 : IntegrableOn (fun x => gw a x * ((lam - μ) * u x - E x * (-u x + ν⁻¹ * v x)))
      (Ioi 0) := by
    rw [e2]; exact (iu.const_mul (lam - μ)).sub iEς
  -- the fluxes from `0`
  have F1a : ∀ ξ, 0 ≤ ξ →
      gw a ξ * v' ξ = ∫ x in (0 : ℝ)..ξ, gw a x * (lam * v x - F x * (-u x + ν⁻¹ * v x)) := by
    intro ξ hξ
    rw [R.flux_v hFc hξ]
    congr 1; funext x; ring
  have F2a : ∀ ξ, 0 ≤ ξ → ν * gw a ξ * (u' ξ + a * (ν⁻¹ - 1) * ξ * u ξ) =
      ∫ x in (0 : ℝ)..ξ, gw a x * ((lam - μ) * u x - E x * (-u x + ν⁻¹ * v x)) :=
    fun ξ hξ => R.flux_u hν.ne' hEc hξ
  -- the total integrals vanish
  have hI1 : ∫ x in Ioi 0, gw a x * (lam * v x - F x * (-u x + ν⁻¹ * v x)) = 0 := by
    have h1 := intervalIntegral_tendsto_integral_Ioi (μ := volume) 0 ig1 tendsto_id
    have h2 : Tendsto (fun ξ => ∫ x in (0 : ℝ)..ξ,
        gw a x * (lam * v x - F x * (-u x + ν⁻¹ * v x))) atTop (𝓝 0) := by
      refine G.limv.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with ξ hξ
      exact F1a ξ hξ
    exact tendsto_nhds_unique h1 h2
  have hI2 : ∫ x in Ioi 0, gw a x * ((lam - μ) * u x - E x * (-u x + ν⁻¹ * v x)) = 0 := by
    have h1 := intervalIntegral_tendsto_integral_Ioi (μ := volume) 0 ig2 tendsto_id
    have h2 : Tendsto (fun ξ => ∫ x in (0 : ℝ)..ξ,
        gw a x * ((lam - μ) * u x - E x * (-u x + ν⁻¹ * v x))) atTop (𝓝 0) := by
      have hl : Tendsto (fun x => ν * (gw a x * (u' x + a * (ν⁻¹ - 1) * x * u x))) atTop
          (𝓝 (ν * 0)) := G.limu.const_mul ν
      rw [mul_zero] at hl
      refine hl.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with ξ hξ
      rw [← F2a ξ hξ]; ring
    exact tendsto_nhds_unique h1 h2
  refine ⟨fun ξ hξ => ⟨F1a ξ hξ, ?_, F2a ξ hξ, ?_⟩, ?_, ?_⟩
  · rw [F1a ξ hξ, ← intervalIntegral.integral_Ioi_sub_Ioi ig1 hξ, hI1, zero_sub]
  · rw [F2a ξ hξ, ← intervalIntegral.integral_Ioi_sub_Ioi ig2 hξ, hI2, zero_sub]
  · have h := hI2
    rw [e2, integral_sub (iu.const_mul (lam - μ)) iEς, integral_const_mul] at h
    linarith
  · have h := hI1
    rw [e1, integral_sub (iv.const_mul lam) iFς, integral_const_mul] at h
    linarith

end FluxAll

section SlopeFar

variable {a ν lam μ P c₀ Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

/-- **Lemma `directv4:lem:psiv-hot` for `ξ ≥ 2`**: `|v'(t)| ≤ 3|λ|S/a + (A + 6LS)e^{-P/50}/(2a)`
whenever `|v| ≤ S(1 + t)` and `|ς| ≤ A + 6LS(1 + t)` on `[ξ₊, ∞)`. -/
theorem RowODE.slope_far (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHyp a ν μ P c₀ Cq E F f f') (G : RowGrowth a ν u u' v v') {ξp S A : ℝ}
    (hξp2 : ξp ≤ 2) (hS0 : 0 ≤ S) (hA0 : 0 ≤ A)
    (hS : ∀ t ≥ ξp, |v t| ≤ S * (1 + t))
    (hς : ∀ t ≥ ξp, |-u t + ν⁻¹ * v t| ≤ A + 6 * ν⁻¹ * S * (1 + t)) :
    ∀ t ≥ (2 : ℝ), |v' t| ≤ 3 * |lam| * S / a + (A + 6 * ν⁻¹ * S) * exp (-(P / 50)) / (2 * a) := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have hL0 : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν0.le
  obtain ⟨C, hC⟩ := G.lin
  have hint : ∀ t, 0 ≤ t → IntegrableOn
      (fun x => gw a x * (lam * v x - F x * 1 * (-u x + ν⁻¹ * v x))) (Ioi t) := by
    intro t ht
    refine integrableOn_gw_of_poly (C := |lam| * |C| + ν * P ^ 2 / 2 * P * (|C| + ν⁻¹ * |C|))
      (r := 2) ha0 ht (by norm_num) ?_ ?_
    · refine ((continuousOn_const.mul R.cv).sub (((H.hFc.mul continuousOn_const).mul
        (R.cu.neg.add (continuousOn_const.mul R.cv))))).mono ?_
      exact fun x hx => mem_Ici.mpr (le_trans ht hx)
    · intro x hx
      have hx0 : 0 ≤ x := le_trans ht hx
      obtain ⟨c1, c2, -, -⟩ := hC x hx0
      have hx1 : 1 ≤ 1 + x := by linarith
      have hp : (1 + x) ^ (2 : ℝ) = (1 + x) ^ 2 := Real.rpow_two _
      rw [hp]
      have hF0 : 0 ≤ F x := by rw [H.hF x hx0]; exact mul_nonneg (H.hE x hx0).1 (H.henv x hx0).1.le
      have hFle : F x ≤ ν * P ^ 2 / 2 * P * (1 + x) := by
        rw [H.hF x hx0]
        have h1 := (H.hE x hx0).2
        have h2 := (H.henv x hx0).2
        have h3 : f 0 * (1 + x) ^ (1 / 4 : ℝ) ≤ P * (1 + x) := by
          have h4 : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
            have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
            rwa [Real.rpow_one] at this
          have hf00 : 0 ≤ f 0 := (H.henv 0 le_rfl).1.le
          exact mul_le_mul H.hf0 h4 (by positivity) hP0.le
        calc E x * f x ≤ ν * P ^ 2 / 2 * (P * (1 + x)) :=
              mul_le_mul h1 (h2.trans h3) (H.henv x hx0).1.le (by positivity)
          _ = ν * P ^ 2 / 2 * P * (1 + x) := by ring
      have hCa : |C| * (1 + x) ≥ |C * (1 + x)| := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + x)]
      have hu : |u x| ≤ |C| * (1 + x) := c1.trans (le_abs_self _ |>.trans hCa)
      have hv : |v x| ≤ |C| * (1 + x) := c2.trans (le_abs_self _ |>.trans hCa)
      have hς' : |-u x + ν⁻¹ * v x| ≤ (|C| + ν⁻¹ * |C|) * (1 + x) := by
        calc |-u x + ν⁻¹ * v x| ≤ |u x| + ν⁻¹ * |v x| := by
              have := abs_add_le (-u x) (ν⁻¹ * v x)
              rwa [abs_neg, abs_mul, abs_of_nonneg hL0] at this
          _ ≤ |C| * (1 + x) + ν⁻¹ * (|C| * (1 + x)) := by gcongr
          _ = (|C| + ν⁻¹ * |C|) * (1 + x) := by ring
      calc |lam * v x - F x * 1 * (-u x + ν⁻¹ * v x)| =
            |lam * v x - F x * (-u x + ν⁻¹ * v x)| := by rw [mul_one]
        _ ≤ |lam| * |v x| + F x * |-u x + ν⁻¹ * v x| := by
            have := abs_sub (lam * v x) (F x * (-u x + ν⁻¹ * v x))
            rwa [abs_mul, abs_mul, abs_of_nonneg hF0] at this
        _ ≤ |lam| * (|C| * (1 + x)) + ν * P ^ 2 / 2 * P * (1 + x) *
              ((|C| + ν⁻¹ * |C|) * (1 + x)) := by
            gcongr
        _ ≤ (|lam| * |C| + ν * P ^ 2 / 2 * P * (|C| + ν⁻¹ * |C|)) * (1 + x) ^ 2 := by
            have h1 : |lam| * (|C| * (1 + x)) ≤ |lam| * |C| * (1 + x) ^ 2 := by
              have : (1 + x) ≤ (1 + x) ^ 2 := by nlinarith
              have h0 : 0 ≤ |lam| * |C| := by positivity
              calc |lam| * (|C| * (1 + x)) = |lam| * |C| * (1 + x) := by ring
                _ ≤ |lam| * |C| * (1 + x) ^ 2 := mul_le_mul_of_nonneg_left this h0
            nlinarith
  intro t ht2
  have ht0 : 0 < t := by linarith
  have ht : ξp ≤ t := le_trans hξp2 ht2
  have hflux := R.flux_v_tail ht0 G.limv (hint t ht0.le)
  have hS' : ∀ x ≥ t, |v x| ≤ S * (1 + x) := fun x hx => hS x (le_trans ht hx)
  have hς'' : ∀ x ≥ t, |-u x + ν⁻¹ * v x| ≤ A + 6 * ν⁻¹ * S * (1 + x) := fun x hx =>
    hς x (le_trans ht hx)
  have hEf0 : ∀ x ≥ t, 0 ≤ F x * 1 := fun x hx => by
    have hx0 : 0 ≤ x := by linarith
    rw [mul_one, H.hF x hx0]; exact mul_nonneg (H.hE x hx0).1 (H.henv x hx0).1.le
  have hEf : ∀ x ≥ (2 : ℝ), F x * 1 * (1 + x) ≤ exp (-(P / 50)) := fun x hx => by
    have hx0 : 0 ≤ x := by linarith
    rw [mul_one, H.hF x hx0]
    have h := H.hH3iv x hx
    rwa [le_div_iff₀ (by linarith)] at h
  exact psiv_hot_far (E := F) (f := fun _ => 1) (ς := fun x => -u x + ν⁻¹ * v x) ha0 ht2
    hL0 hS0 hA0 hflux (hint t ht0.le) hS' hEf0 (fun x hx => hEf x (le_trans ht2 hx)) hς''

end SlopeFar

section HotK

variable {a ν lam μ P c₀ Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

/-- **`(directv4:eq:hot1)` and `(directv4:eq:hot2)` for every admissible `K`**: if
`|F_ς| ≤ (K/2)W(1 + ξ)⁵` on `[ξ₊, ∞)` (`W = V₁ + L(E - F)`, `F_ς = L(L - 1)aξv' - L(V₁ - λ)v`,
`V₁ = a(L - 1)(aξ² - 1) + L(λ - μ)`), then `|ς(ξ)| ≤ |ς(ξ₊)| + K(1 + ξ)⁵` on `[ξ₊, ∞)` and
`|ς(ξ)| ≤ |ς(ξ₊)|e^{-P(ξ-ξ₊)/40} + (|ς(ξ₊)| + 3⁵K)e^{-P(2-ξ)/40} + K(1 + ξ)⁵` on `[ξ₊, 2]`
(`c₁ = √c_h/2 = 1/40`). -/
theorem actual_hot12_K (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHyp a ν μ P c₀ Cq E F f f') (G : RowGrowth a ν u u' v v') {ξp K : ℝ}
    (hξp1 : 1 ≤ ξp) (hξp2 : ξp ≤ 2) (hξpZ : 20 ≤ c₀ + P * (ξp - 1))
    (hlam : |lam| ≤ a / 16)
    (hcond : ν⁻¹ / 16 + ν⁻¹ * μ / a ≤ (ν⁻¹ - 1) * (a / 2 - 1))
    (hcond3 : ν⁻¹ ≤ a ^ 2 * (ν⁻¹ - 1))
    (hcond4 : 20 + 5 * |ν⁻¹ - 2| * a ≤ a ^ 2 * (ν⁻¹ - 1) / 8)
    (hfsmall : 23 * exp (-((c₀ + P * (ξp - 1) - 20) / 50)) ≤ 1 / 2)
    (hPa : 80 * a ≤ 3 * P)
    (hFς : ∀ x ≥ ξp, |ν⁻¹ * (ν⁻¹ - 1) * a * x * v' x -
      ν⁻¹ * ((a * (ν⁻¹ - 1) * (a * x ^ 2 - 1) + ν⁻¹ * (lam - μ)) - lam) * v x| ≤
      K / 2 * ((a * (ν⁻¹ - 1) * (a * x ^ 2 - 1) + ν⁻¹ * (lam - μ)) + ν⁻¹ * (E x - F x)) *
        (1 + x) ^ 5) :
    (∀ x ≥ ξp, |-u x + ν⁻¹ * v x| ≤ |-u ξp + ν⁻¹ * v ξp| + K * (1 + x) ^ 5) ∧
    (∀ x ∈ Icc ξp 2, |-u x + ν⁻¹ * v x| ≤
      |-u ξp + ν⁻¹ * v ξp| * exp (-(1 / 40 * P * (x - ξp))) +
      (|-u ξp + ν⁻¹ * v ξp| + 3 ^ 5 * K) * exp (-(1 / 40 * P * (2 - x))) +
      K * (1 + x) ^ 5) := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have hL1 : 1 < ν⁻¹ := by rw [lt_inv_comm₀ one_pos hν0, inv_one]; exact H.hν2
  have hL2 : ν⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  set L := ν⁻¹ with hLdef
  have hW := fun x (hx : ξp ≤ x) => actual_W_lower H hξp1 hξpZ hlam hcond hcond3 hfsmall hx
  -- `K ≥ 0`, from `W > 0` at `ξ₊`
  have hK0 : 0 ≤ K := by
    have h1 := hFς ξp le_rfl
    have h2 := (hW ξp le_rfl).2
    have h3 : 0 < 1 / 2 * (1 / 400) * P ^ 2 * (1 + ξp) ^ 3 := by
      have : 0 < 1 + ξp := by linarith
      positivity
    have h4 : 0 < ((a * (L - 1) * (a * ξp ^ 2 - 1) + L * (lam - μ)) + L * (E ξp - F ξp)) *
        (1 + ξp) ^ 5 := lt_of_lt_of_le h3 h2
    by_contra hneg
    push Not at hneg
    have h5 : K / 2 * ((a * (L - 1) * (a * ξp ^ 2 - 1) + L * (lam - μ)) + L * (E ξp - F ξp)) *
        (1 + ξp) ^ 5 < 0 := by
      have e : K / 2 * ((a * (L - 1) * (a * ξp ^ 2 - 1) + L * (lam - μ)) + L * (E ξp - F ξp)) *
          (1 + ξp) ^ 5 = K / 2 * (((a * (L - 1) * (a * ξp ^ 2 - 1) + L * (lam - μ)) +
            L * (E ξp - F ξp)) * (1 + ξp) ^ 5) := by ring
      rw [e]
      exact mul_neg_of_neg_of_pos (by linarith) h4
    linarith [abs_nonneg (L * (L - 1) * a * ξp * v' ξp -
      L * ((a * (L - 1) * (a * ξp ^ 2 - 1) + L * (lam - μ)) - lam) * v ξp)]
  -- the maximum principle on `[ξ₊, ∞)`
  have hIU : Ici ξp ⊆ Ioi 0 := fun x hx => mem_Ioi.mpr (lt_of_lt_of_le (by linarith) hx)
  have hς1 : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (fun y => -u y + L * v y) x := fun x hx =>
    (R.hd1s hx).differentiableAt
  have hς2 : ∀ x ≥ ξp, DifferentiableAt ℝ (deriv (fun y => -u y + L * v y)) x := fun x hx =>
    (R.hd2s (by linarith)).differentiableAt
  have heq : ∀ x ≥ ξp, deriv (deriv (fun y => -u y + L * v y)) x +
      (L - 2) * a * x * deriv (fun y => -u y + L * v y) x -
      (fun x => (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) + L * (E x - F x)) x *
        (-u x + L * v x) =
      (fun x => L * (L - 1) * a * x * v' x -
        L * ((a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) - lam) * v x) x :=
    fun x hx => R.eq_sigma hν0 (by linarith)
  set γ := (L - 1) / (32 * (1 + |L - 2|)) * a with hγ
  have hγ0 : 0 < γ := by
    have : 0 < 1 + |L - 2| := by positivity
    have : 0 < L - 1 := by linarith
    positivity
  have hW5 : ∀ x ≥ ξp, 20 + 5 * |L - 2| * a ≤
      (fun x => (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) + L * (E x - F x)) x / 2 := by
    intro x hx
    have h1 := (hW x hx).1
    have hx1 : 1 ≤ x ^ 2 := by nlinarith
    have hLm : 0 ≤ L - 1 := by linarith
    have h2 : 1 / 4 * a ^ 2 * (L - 1) * 1 ≤ 1 / 4 * a ^ 2 * (L - 1) * x ^ 2 :=
      mul_le_mul_of_nonneg_left hx1 (by positivity)
    simp only
    linarith
  have hWg : ∀ x ≥ ξp, 2 * γ + (4 * γ ^ 2 + 2 * (L - 2) * a * γ) * x ^ 2 ≤
      (fun x => (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) + L * (E x - F x)) x := by
    intro x hx
    exact gaussian_barrier_margin (by linarith [H.ha]) hL1.le (by linarith) (hW x hx).1
  obtain ⟨C, hC⟩ := G.lin
  have hgrowth : ∀ x ≥ ξp, |-u x + L * v x| ≤ (|C| + L * |C|) * (1 + x) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith
    obtain ⟨c1, c2, -, -⟩ := hC x hx0
    have hCa : C * (1 + x) ≤ |C| * (1 + x) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
    calc |-u x + L * v x| ≤ |u x| + L * |v x| := by
          have := abs_add_le (-u x) (L * v x)
          rwa [abs_neg, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ L)] at this
      _ ≤ |C| * (1 + x) + L * (|C| * (1 + x)) := by
          gcongr
          · exact c1.trans hCa
          · exact c2.trans hCa
      _ = (|C| + L * |C|) * (1 + x) := by ring
  have h1 := hot_sigma_bound ha0.le (by linarith) hγ0 hK0 isOpen_Ioi hIU hς1 hς2 heq hW5 hWg hFς
    hgrowth
  refine ⟨h1, ?_⟩
  -- `(directv4:eq:hot2)`
  have hend : |-u 2 + L * v 2| ≤ |-u ξp + L * v ξp| + 3 ^ 5 * K := by
    have h := h1 2 hξp2
    have e : (1 + (2 : ℝ)) ^ 5 = 3 ^ 5 := by norm_num
    rw [e] at h
    linarith
  have hIU2 : Icc ξp 2 ⊆ Ioi 0 := fun x hx => mem_Ioi.mpr (lt_of_lt_of_le (by linarith) hx.1)
  have hς2' : ∀ x ∈ Ioo ξp 2, DifferentiableAt ℝ (deriv (fun y => -u y + L * v y)) x :=
    fun x hx => (R.hd2s (by linarith [hx.1])).differentiableAt
  have heq' : ∀ x ∈ Ioo ξp 2, deriv (deriv (fun y => -u y + L * v y)) x +
      (L - 2) * a * x * deriv (fun y => -u y + L * v y) x -
      (fun x => (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) + L * (E x - F x)) x *
        (-u x + L * v x) =
      (fun x => L * (L - 1) * a * x * v' x -
        L * ((a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) - lam) * v x) x :=
    fun x hx => R.eq_sigma hν0 (by linarith [hx.1])
  have hW5' : ∀ x ∈ Ioo ξp 2, 20 + 5 * |L - 2| * a ≤
      (fun x => (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) + L * (E x - F x)) x / 2 :=
    fun x hx => hW5 x hx.1.le
  have hWc : ∀ x ∈ Ioo ξp 2, (1 / 40 : ℝ) ^ 2 * P ^ 2 + 2 * |L - 2| * a * (1 / 40) * P ≤
      (fun x => (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) + L * (E x - F x)) x := by
    intro x hx
    have hWh := actual_W_hot H hξp1 hξpZ hlam hcond hfsmall hx.1.le hx.2.le
    have habs : |L - 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have k1 : 2 * |L - 2| * a * (1 / 40) * P ≤ 2 * 1 * a * (1 / 40) * P := by
      have : 0 ≤ a * (1 / 40) * P := by positivity
      nlinarith
    have k2 : 2 * 1 * a * (1 / 40) * P ≤ 3 * P ^ 2 / 1600 := by nlinarith
    simp only
    nlinarith
  have hF2 : ∀ x ∈ Ioo ξp 2, |(fun x => L * (L - 1) * a * x * v' x -
        L * ((a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) - lam) * v x) x| ≤
      K / 2 * (fun x => (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ)) + L * (E x - F x)) x *
        (1 + x) ^ 5 := fun x hx => hFς x hx.1.le
  have hcmp := hot_sigma_interval (L := L) (c₁ := 1 / 40) ha0.le (by linarith) (by norm_num)
    hP0.le hK0 isOpen_Ioi hIU2 hς1 hς2' heq' hW5' hWc hF2 hend
  intro x hx
  have h := hcmp x hx
  obtain ⟨e1, e2⟩ := hot2_exp_forms (1 / 40) P x ξp
  rw [e1, e2] at h
  exact h

end HotK

end ThermoBlowup
