/-
Copyright (c) 2026. All rights reserved.

# The weighted Mills estimate (`geomprepv4:theorem`)

For `x ≥ 1`, `ax ≥ 1`, `0 < d ≤ 1` and `m_d(t) = e^{-at²/(2d)}`,
`∫_x^∞ m_d(t)(1 + t)^q(1 + log t)dt ≤ (2^{q+3}(q+1)!/(ax))(1 + x)^q(1 + log x)m_d(x)`
(`weighted_mills`). The proof is the one in the paper: with `t = x + u`,
`(1 + t) ≤ (1 + x)(1 + u)`, `1 + log t ≤ (1 + log x)(1 + u)` and `m_d(t) ≤ m_d(x)e^{-axu}`; the
polynomial `(1 + u)^{q+1}` is absorbed by half of the exponential.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Real MeasureTheory Set Filter Topology

namespace ThermoBlowup

/-- `(1 + u)^n e^{-u/2} ≤ 2^{n+1}n!` for `u ≥ 0`. -/
lemma one_add_pow_mul_exp_neg_half_le (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ n * Real.exp (-(u / 2)) ≤ 2 ^ (n + 1) * n.factorial := by
  have h := Real.pow_div_factorial_le_exp (x := (1 + u) / 2) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_iff₀ hf, div_pow, div_le_iff₀ h2] at h
  have hsplit : Real.exp ((1 + u) / 2) = Real.exp (1 / 2) * Real.exp (u / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hcancel : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he12 : Real.exp (1 / 2) ≤ 2 := by
    have h1 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 := Real.add_one_le_exp (-(1 / 2 : ℝ))
    have h3 := Real.exp_pos (1 / 2)
    nlinarith [mul_le_mul_of_nonneg_left h2 h3.le]
  have hE := Real.exp_pos (-(u / 2))
  calc (1 + u) ^ n * Real.exp (-(u / 2))
      ≤ Real.exp ((1 + u) / 2) * n.factorial * 2 ^ n * Real.exp (-(u / 2)) :=
        mul_le_mul_of_nonneg_right h hE.le
    _ = Real.exp (1 / 2) * (Real.exp (u / 2) * Real.exp (-(u / 2))) * n.factorial * 2 ^ n := by
        rw [hsplit]; ring
    _ = Real.exp (1 / 2) * n.factorial * 2 ^ n := by rw [hcancel]; ring
    _ ≤ 2 * n.factorial * 2 ^ n := by gcongr
    _ = 2 ^ (n + 1) * n.factorial := by ring

/-- The pointwise shift bound behind the weighted Mills estimate. -/
lemma weighted_mills_pointwise (q : ℕ) {a d x t : ℝ} (ha : 0 < a) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hx : 1 ≤ x) (hxt : x ≤ t) :
    Real.exp (-(a * t ^ 2 / (2 * d))) * ((1 + t) ^ q * (1 + Real.log t)) ≤
      Real.exp (-(a * x ^ 2 / (2 * d))) * ((1 + x) ^ q * (1 + Real.log x)) *
        ((1 + (t - x)) ^ (q + 1) * Real.exp (-(a * x * (t - x)))) := by
  have hx0 : 0 < x := by linarith
  have ht0 : 0 < t := by linarith
  obtain ⟨u, hu0, rfl⟩ : ∃ u, 0 ≤ u ∧ t = x + u := ⟨t - x, by linarith, by ring⟩
  have hux : x + u - x = u := by ring
  rw [hux]
  have hG : Real.exp (-(a * (x + u) ^ 2 / (2 * d))) ≤
      Real.exp (-(a * x ^ 2 / (2 * d))) * Real.exp (-(a * x * u)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h0 : 0 ≤ a * x * u := by positivity
    have h1 : a * x * u ≤ a * x * u / d := by
      rw [le_div_iff₀ hd0]; nlinarith
    have h2 : a * (x + u) ^ 2 / (2 * d) =
        a * x ^ 2 / (2 * d) + a * x * u / d + a * u ^ 2 / (2 * d) := by
      field_simp; ring
    have h3 : 0 ≤ a * u ^ 2 / (2 * d) := by positivity
    rw [h2]; linarith
  have hP : (1 + (x + u)) ^ q ≤ (1 + x) ^ q * (1 + u) ^ q := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by linarith)
    have : 0 ≤ x * u := by positivity
    nlinarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hL : 1 + Real.log (x + u) ≤ (1 + Real.log x) * (1 + u) := by
    have h1 : Real.log (x + u) ≤ Real.log x + u := by
      have : x + u ≤ x * (1 + u) := by nlinarith
      calc Real.log (x + u) ≤ Real.log (x * (1 + u)) := Real.log_le_log ht0 this
        _ = Real.log x + Real.log (1 + u) := Real.log_mul hx0.ne' (by linarith)
        _ ≤ Real.log x + u := by
          have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u)
          linarith
    nlinarith [mul_nonneg hlogx hu0]
  have hlogt : 0 ≤ 1 + Real.log (x + u) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ x + u); linarith
  calc Real.exp (-(a * (x + u) ^ 2 / (2 * d))) * ((1 + (x + u)) ^ q * (1 + Real.log (x + u)))
      ≤ (Real.exp (-(a * x ^ 2 / (2 * d))) * Real.exp (-(a * x * u))) *
          (((1 + x) ^ q * (1 + u) ^ q) * ((1 + Real.log x) * (1 + u))) := by
        apply mul_le_mul hG _ (by positivity) (by positivity)
        exact mul_le_mul hP hL hlogt (by positivity)
    _ = _ := by ring

/-- **The weighted Mills estimate** of Theorem `geomprepv4:theorem`. -/
theorem weighted_mills (q : ℕ) {a d x : ℝ} (ha : 0 < a) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hx : 1 ≤ x) (hax : 1 ≤ a * x) :
    IntegrableOn (fun t => Real.exp (-(a * t ^ 2 / (2 * d))) * ((1 + t) ^ q * (1 + Real.log t)))
        (Ioi x) ∧
    ∫ t in Ioi x, Real.exp (-(a * t ^ 2 / (2 * d))) * ((1 + t) ^ q * (1 + Real.log t)) ≤
      2 ^ (q + 3) * (q + 1).factorial / (a * x) * ((1 + x) ^ q * (1 + Real.log x)) *
        Real.exp (-(a * x ^ 2 / (2 * d))) := by
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  set K := Real.exp (-(a * x ^ 2 / (2 * d))) * ((1 + x) ^ q * (1 + Real.log x)) with hK
  have hK0 : 0 ≤ K := by positivity
  set k := a * x with hk
  have hk0 : 0 < k := by linarith
  set g : ℝ → ℝ := fun t => K * (2 ^ (q + 2) * (q + 1).factorial) *
    Real.exp (-(k / 2) * t) * Real.exp (k / 2 * x) with hg
  have hgI : IntegrableOn g (Ioi x) := by
    have := integrableOn_exp_mul_Ioi (a := -(k / 2)) (by linarith) x
    exact (this.const_mul (K * (2 ^ (q + 2) * (q + 1).factorial))).mul_const _
  have hbound : ∀ t ∈ Ioi x, Real.exp (-(a * t ^ 2 / (2 * d))) *
      ((1 + t) ^ q * (1 + Real.log t)) ≤ g t := by
    intro t ht
    have hxt : x ≤ t := le_of_lt ht
    have h1 := weighted_mills_pointwise q ha hd0 hd1 hx hxt
    have hu0 : 0 ≤ t - x := by linarith
    have h2 := one_add_pow_mul_exp_neg_half_le (q + 1) hu0
    have h3 : (1 + (t - x)) ^ (q + 1) * Real.exp (-(a * x * (t - x))) ≤
        2 ^ (q + 2) * (q + 1).factorial * Real.exp (-(k / 2) * t) * Real.exp (k / 2 * x) := by
      have hsplit : Real.exp (-(a * x * (t - x))) =
          Real.exp (-((t - x) / 2)) * Real.exp (-((k - 1 / 2) * (t - x))) := by
        rw [← Real.exp_add]; congr 1; rw [hk]; ring
      have hdecay : Real.exp (-((k - 1 / 2) * (t - x))) ≤
          Real.exp (-(k / 2) * t) * Real.exp (k / 2 * x) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        nlinarith
      rw [hsplit]
      calc (1 + (t - x)) ^ (q + 1) *
            (Real.exp (-((t - x) / 2)) * Real.exp (-((k - 1 / 2) * (t - x))))
          = ((1 + (t - x)) ^ (q + 1) * Real.exp (-((t - x) / 2))) *
              Real.exp (-((k - 1 / 2) * (t - x))) := by ring
        _ ≤ (2 ^ (q + 1 + 1) * (q + 1).factorial) *
              (Real.exp (-(k / 2) * t) * Real.exp (k / 2 * x)) :=
            mul_le_mul h2 hdecay (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    calc Real.exp (-(a * t ^ 2 / (2 * d))) * ((1 + t) ^ q * (1 + Real.log t))
        ≤ K * ((1 + (t - x)) ^ (q + 1) * Real.exp (-(a * x * (t - x)))) := h1
      _ ≤ K * (2 ^ (q + 2) * (q + 1).factorial * Real.exp (-(k / 2) * t) *
            Real.exp (k / 2 * x)) := mul_le_mul_of_nonneg_left h3 hK0
      _ = g t := by simp only [hg]; ring
  have hfI : IntegrableOn (fun t => Real.exp (-(a * t ^ 2 / (2 * d))) *
      ((1 + t) ^ q * (1 + Real.log t))) (Ioi x) := by
    refine hgI.mono' ?_ ?_
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      intro t ht
      have ht0 : t ≠ 0 := by
        have : x < t := ht
        linarith
      have hc1 : ContinuousAt (fun t : ℝ => Real.exp (-(a * t ^ 2 / (2 * d)))) t := by fun_prop
      have hc2 : ContinuousAt (fun t : ℝ => (1 + t) ^ q) t := by fun_prop
      have hc3 : ContinuousAt (fun t : ℝ => 1 + Real.log t) t :=
        continuousAt_const.add (Real.continuousAt_log ht0)
      exact (hc1.mul (hc2.mul hc3)).continuousWithinAt
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with t ht
      have hxt : x < t := ht
      have hlt : 0 ≤ 1 + Real.log t := by
        have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ t); linarith
      have ht1 : 0 ≤ 1 + t := by linarith
      rw [Real.norm_of_nonneg (by positivity)]
      exact hbound t ht
  refine ⟨hfI, ?_⟩
  have hprod : Real.exp (-(k / 2) * x) * Real.exp (k / 2 * x) = 1 := by
    rw [← Real.exp_add, show -(k / 2) * x + k / 2 * x = 0 by ring, Real.exp_zero]
  calc ∫ t in Ioi x, Real.exp (-(a * t ^ 2 / (2 * d))) * ((1 + t) ^ q * (1 + Real.log t))
      ≤ ∫ t in Ioi x, g t := setIntegral_mono_on hfI hgI measurableSet_Ioi hbound
    _ = K * (2 ^ (q + 2) * (q + 1).factorial) * (2 / k) := by
        simp only [hg]
        rw [integral_mul_const, integral_const_mul, integral_exp_mul_Ioi (by linarith) x,
          neg_div_neg_eq]
        have : K * (2 ^ (q + 2) * (q + 1).factorial) * (Real.exp (-(k / 2) * x) / (k / 2)) *
            Real.exp (k / 2 * x) = K * (2 ^ (q + 2) * (q + 1).factorial) *
              (Real.exp (-(k / 2) * x) * Real.exp (k / 2 * x)) / (k / 2) := by ring
        rw [this, hprod]
        field_simp
    _ = 2 ^ (q + 3) * (q + 1).factorial / k * ((1 + x) ^ q * (1 + Real.log x)) *
          Real.exp (-(a * x ^ 2 / (2 * d))) := by
        rw [hK]; field_simp; ring

/-- The form used in the two fluxes: multiplying by `x` (the factor of `D = -x∂_x`) cancels the
Mills factor `x⁻¹`. -/
theorem weighted_mills_mul_x (q : ℕ) {a d x : ℝ} (ha : 0 < a) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hx : 1 ≤ x) (hax : 1 ≤ a * x) :
    x * ∫ t in Ioi x, Real.exp (-(a * t ^ 2 / (2 * d))) * ((1 + t) ^ q * (1 + Real.log t)) ≤
      2 ^ (q + 3) * (q + 1).factorial / a * ((1 + x) ^ q * (1 + Real.log x)) *
        Real.exp (-(a * x ^ 2 / (2 * d))) := by
  have hx0 : 0 < x := by linarith
  have h := (weighted_mills q ha hd0 hd1 hx hax).2
  calc x * ∫ t in Ioi x, Real.exp (-(a * t ^ 2 / (2 * d))) * ((1 + t) ^ q * (1 + Real.log t))
      ≤ x * (2 ^ (q + 3) * (q + 1).factorial / (a * x) * ((1 + x) ^ q * (1 + Real.log x)) *
          Real.exp (-(a * x ^ 2 / (2 * d)))) := mul_le_mul_of_nonneg_left h hx0.le
    _ = _ := by field_simp

end ThermoBlowup
