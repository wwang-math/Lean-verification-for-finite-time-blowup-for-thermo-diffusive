/-
Copyright (c) 2026. All rights reserved.

# Variation of constants with a variable-sign decay rate, and the cold perturbation estimates
(`largeinterv4:cold-error`, `nativesectorv4:cold-perturbation`)

* `factor_ratio`: if `I' = ωI` and `Re ω ≥ κ` on `[x₀, x]` (any real `κ`), then
  `|I(t)| ≤ |I(x)|e^{-κ(x - t)}`.
* `vc_of_ratio`: for `e' = -ωe + f`, `|f| ≤ F`, and a ratio bound `|I(t)| ≤ |I(x)|φ(t)`,
  `|e(x)| ≤ |e(x₀)|φ(x₀) + F∫φ`.
* `vc_bound_neg` (`Re ω ≥ -K`): `|e(x)| ≤ e^{K(x - x₀)}(|e(x₀)| + F(x - x₀))`.
* `factor_ratio_two`, `vc_bound_two`: two regimes, `Re ω ≥ -K` on a short initial interval of
  length `ℓ` and `Re ω ≥ κ > 0` afterwards; the loss is the fixed factor `e^{(K + κ)ℓ}`.
-/
import ThermoBlowup.ColdRiccati

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace ThermoBlowup

/-- **The ratio of an integrating factor**: `|I(t)| ≤ |I(x)|e^{-κ(x - t)}` when `Re ω ≥ κ`. -/
theorem factor_ratio {ω I : ℝ → ℂ} {x₀ x κ : ℝ} (hx : x₀ ≤ x)
    (hI : ∀ y ∈ Icc x₀ x, HasDerivAt I (ω y * I y) y)
    (hω : ∀ y ∈ Icc x₀ x, κ ≤ (ω y).re) :
    ∀ t ∈ Icc x₀ x, ‖I t‖ ≤ ‖I x‖ * Real.exp (-(κ * (x - t))) := by
  have hDer : ∀ y ∈ Icc x₀ x, HasDerivAt (fun y => ‖I y‖ ^ 2 * Real.exp (-(2 * κ * y)))
      (2 * (ω y).re * ‖I y‖ ^ 2 * Real.exp (-(2 * κ * y)) +
        ‖I y‖ ^ 2 * (Real.exp (-(2 * κ * y)) * -(2 * κ * 1))) y := fun y hy =>
    (normSq_hasDerivAt_of_linear (hI y hy)).fun_mul
      ((hasDerivAt_id' y).const_mul (2 * κ)).neg.exp
  have hmono : MonotoneOn (fun y => ‖I y‖ ^ 2 * Real.exp (-(2 * κ * y))) (Icc x₀ x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x₀ x)
    · intro y hy
      exact (hDer y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hDer y (Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hyI := Ioo_subset_Icc_self hy
      rw [(hDer y hyI).deriv]
      have h1 := hω y hyI
      have h2 : 0 ≤ ‖I y‖ ^ 2 := sq_nonneg _
      have h3 := Real.exp_pos (-(2 * κ * y))
      have : 2 * (ω y).re * ‖I y‖ ^ 2 * Real.exp (-(2 * κ * y)) +
          ‖I y‖ ^ 2 * (Real.exp (-(2 * κ * y)) * -(2 * κ * 1)) =
          2 * ((ω y).re - κ) * ‖I y‖ ^ 2 * Real.exp (-(2 * κ * y)) := by ring
      rw [this]
      have : 0 ≤ (ω y).re - κ := by linarith
      positivity
  intro t ht
  have h := hmono ht (right_mem_Icc.mpr hx) ht.2
  simp only at h
  have hsq : ‖I t‖ ^ 2 ≤ (‖I x‖ * Real.exp (-(κ * (x - t)))) ^ 2 := by
    have e1 : (‖I x‖ * Real.exp (-(κ * (x - t)))) ^ 2 =
        ‖I x‖ ^ 2 * Real.exp (-(2 * κ * x)) * Real.exp (2 * κ * t) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      push_cast; ring
    rw [e1]
    have h2 := mul_le_mul_of_nonneg_right h (Real.exp_pos (2 * κ * t)).le
    calc ‖I t‖ ^ 2 = ‖I t‖ ^ 2 * Real.exp (-(2 * κ * t)) * Real.exp (2 * κ * t) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ _ := h2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Variation of constants from a ratio bound.** -/
theorem vc_of_ratio {e ω f I : ℝ → ℂ} {φ : ℝ → ℝ} {x₀ x F : ℝ} (hx : x₀ ≤ x)
    (he : ∀ y ∈ Icc x₀ x, HasDerivAt e (-(ω y) * e y + f y) y)
    (hI : ∀ y ∈ Icc x₀ x, HasDerivAt I (ω y * I y) y) (hI0 : ∀ y ∈ Icc x₀ x, I y ≠ 0)
    (hfc : ContinuousOn f (Icc x₀ x)) (hφc : Continuous φ)
    (hf : ∀ y ∈ Icc x₀ x, ‖f y‖ ≤ F)
    (hratio : ∀ t ∈ Icc x₀ x, ‖I t‖ ≤ ‖I x‖ * φ t) :
    ‖e x‖ ≤ ‖e x₀‖ * φ x₀ + F * ∫ t in x₀..x, φ t := by
  have hF : 0 ≤ F := le_trans (norm_nonneg _) (hf x₀ (left_mem_Icc.mpr hx))
  have hJ : ∀ y ∈ uIcc x₀ x, HasDerivAt (fun y => e y * I y) (f y * I y) y := by
    intro y hy
    rw [uIcc_of_le hx] at hy
    refine ((he y hy).fun_mul (hI y hy)).congr_deriv ?_
    ring
  have hIc : ContinuousOn I (Icc x₀ x) := fun y hy => (hI y hy).continuousAt.continuousWithinAt
  have hfI : IntervalIntegrable (fun y => f y * I y) volume x₀ x :=
    ((hfc.mul hIc).mono (by rw [uIcc_of_le hx])).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hJ hfI
  have hJx : e x * I x = e x₀ * I x₀ + ∫ y in x₀..x, f y * I y := by linear_combination -hFTC
  have hIx : 0 < ‖I x‖ := norm_pos_iff.mpr (hI0 x (right_mem_Icc.mpr hx))
  have hint : ‖∫ y in x₀..x, f y * I y‖ ≤ ∫ y in x₀..x, F * (‖I x‖ * φ y) := by
    apply intervalIntegral.norm_integral_le_of_norm_le hx
    · filter_upwards with y hy
      have hy' : y ∈ Icc x₀ x := ⟨hy.1.le, hy.2⟩
      rw [norm_mul]
      exact mul_le_mul (hf y hy') (hratio y hy') (norm_nonneg _) hF
    · exact (continuous_const.mul (continuous_const.mul hφc)).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  have h1 : ‖e x * I x‖ ≤ ‖e x₀ * I x₀‖ + ‖∫ y in x₀..x, f y * I y‖ := by
    rw [hJx]; exact norm_add_le _ _
  rw [norm_mul, norm_mul] at h1
  have h3 : ‖e x₀‖ * ‖I x₀‖ ≤ ‖e x₀‖ * (‖I x‖ * φ x₀) :=
    mul_le_mul_of_nonneg_left (hratio x₀ (left_mem_Icc.mpr hx)) (norm_nonneg _)
  have h4 : ‖e x‖ * ‖I x‖ ≤ (‖e x₀‖ * φ x₀ + F * ∫ t in x₀..x, φ t) * ‖I x‖ := by
    have : (‖e x₀‖ * φ x₀ + F * ∫ t in x₀..x, φ t) * ‖I x‖ =
        ‖e x₀‖ * (‖I x‖ * φ x₀) + F * (‖I x‖ * ∫ t in x₀..x, φ t) := by ring
    rw [this]; linarith
  exact le_of_mul_le_mul_right h4 hIx

/-- **Variation of constants with `Re ω ≥ -K`**: `|e(x)| ≤ e^{K(x - x₀)}(|e(x₀)| + F(x - x₀))`. -/
theorem vc_bound_neg {e ω f I : ℝ → ℂ} {x₀ x K F : ℝ} (hx : x₀ ≤ x) (hK : 0 ≤ K)
    (he : ∀ y ∈ Icc x₀ x, HasDerivAt e (-(ω y) * e y + f y) y)
    (hI : ∀ y ∈ Icc x₀ x, HasDerivAt I (ω y * I y) y) (hI0 : ∀ y ∈ Icc x₀ x, I y ≠ 0)
    (hfc : ContinuousOn f (Icc x₀ x))
    (hω : ∀ y ∈ Icc x₀ x, -K ≤ (ω y).re) (hf : ∀ y ∈ Icc x₀ x, ‖f y‖ ≤ F) :
    ‖e x‖ ≤ Real.exp (K * (x - x₀)) * (‖e x₀‖ + F * (x - x₀)) := by
  have hF : 0 ≤ F := le_trans (norm_nonneg _) (hf x₀ (left_mem_Icc.mpr hx))
  have hr := factor_ratio hx hI hω
  have hratio : ∀ t ∈ Icc x₀ x, ‖I t‖ ≤ ‖I x‖ * Real.exp (K * (x - x₀)) := by
    intro t ht
    have h1 := hr t ht
    have h2 : Real.exp (-(-K * (x - t))) ≤ Real.exp (K * (x - x₀)) := by
      apply Real.exp_le_exp.mpr
      have : x - t ≤ x - x₀ := by linarith [ht.1]
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  have h := vc_of_ratio (φ := fun _ => Real.exp (K * (x - x₀))) hx he hI hI0 hfc
    continuous_const hf hratio
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h
  calc ‖e x‖ ≤ ‖e x₀‖ * Real.exp (K * (x - x₀)) + F * ((x - x₀) * Real.exp (K * (x - x₀))) := h
    _ = Real.exp (K * (x - x₀)) * (‖e x₀‖ + F * (x - x₀)) := by ring

/-- **Two regimes for the integrating factor**: `Re ω ≥ -K` on `[x₀, x]` and `Re ω ≥ κ` on
`[x₁, x]`, `x₀ ≤ x₁`, `K, κ ≥ 0`. Then `|I(t)| ≤ |I(x)|e^{(K + κ)(x₁ - x₀)}e^{-κ(x - t)}`. -/
theorem factor_ratio_two {ω I : ℝ → ℂ} {x₀ x₁ x K κ : ℝ} (hx : x₀ ≤ x) (hx01 : x₀ ≤ x₁)
    (hK : 0 ≤ K) (hκ : 0 ≤ κ)
    (hI : ∀ y ∈ Icc x₀ x, HasDerivAt I (ω y * I y) y)
    (hωK : ∀ y ∈ Icc x₀ x, -K ≤ (ω y).re) (hωκ : ∀ y ∈ Icc x₀ x, x₁ ≤ y → κ ≤ (ω y).re) :
    ∀ t ∈ Icc x₀ x, ‖I t‖ ≤
      ‖I x‖ * (Real.exp ((K + κ) * (x₁ - x₀)) * Real.exp (-(κ * (x - t)))) := by
  intro t ht
  have hnorm := norm_nonneg (I x)
  rcases le_or_gt x x₁ with hxx | hxx
  · -- the whole interval lies in the first regime
    have h1 := factor_ratio hx hI hωK t ht
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hnorm)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : x - t ≤ x₁ - x₀ := by linarith [ht.1]
    have : 0 ≤ x - t := by linarith [ht.2]
    nlinarith
  rcases le_or_gt x₁ t with htx | htx
  · have hsub : ∀ y ∈ Icc t x, y ∈ Icc x₀ x := fun y hy => ⟨ht.1.trans hy.1, hy.2⟩
    have h1 := factor_ratio ht.2 (fun y hy => hI y (hsub y hy))
      (fun y hy => hωκ y (hsub y hy) (htx.trans hy.1)) t (left_mem_Icc.mpr ht.2)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hnorm)
    have : 1 ≤ Real.exp ((K + κ) * (x₁ - x₀)) :=
      Real.one_le_exp (mul_nonneg (by linarith) (by linarith))
    have h2 := Real.exp_pos (-(κ * (x - t)))
    nlinarith
  · -- `t < x₁ < x`
    have hsub1 : ∀ y ∈ Icc x₁ x, y ∈ Icc x₀ x := fun y hy => ⟨hx01.trans hy.1, hy.2⟩
    have hsub2 : ∀ y ∈ Icc t x₁, y ∈ Icc x₀ x := fun y hy => ⟨ht.1.trans hy.1, hy.2.trans hxx.le⟩
    have h1 := factor_ratio hxx.le (fun y hy => hI y (hsub1 y hy))
      (fun y hy => hωκ y (hsub1 y hy) hy.1) x₁ (left_mem_Icc.mpr hxx.le)
    have h2 := factor_ratio htx.le (fun y hy => hI y (hsub2 y hy))
      (fun y hy => hωK y (hsub2 y hy)) t (left_mem_Icc.mpr htx.le)
    have h3 : ‖I t‖ ≤ ‖I x‖ * Real.exp (-(κ * (x - x₁))) * Real.exp (-(-K * (x₁ - t))) :=
      h2.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
    refine h3.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hnorm
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : x₁ - t ≤ x₁ - x₀ := by linarith [ht.1]
    have : 0 ≤ x₁ - t := by linarith
    nlinarith

/-- **Variation of constants in two regimes**:
`|e(x)| ≤ e^{(K + κ)ℓ}(|e(x₀)|e^{-κ(x - x₀)} + F/κ)`, `ℓ = x₁ - x₀`, `κ > 0`. -/
theorem vc_bound_two {e ω f I : ℝ → ℂ} {x₀ x₁ x K κ F : ℝ} (hx : x₀ ≤ x) (hx01 : x₀ ≤ x₁)
    (hK : 0 ≤ K) (hκ : 0 < κ)
    (he : ∀ y ∈ Icc x₀ x, HasDerivAt e (-(ω y) * e y + f y) y)
    (hI : ∀ y ∈ Icc x₀ x, HasDerivAt I (ω y * I y) y) (hI0 : ∀ y ∈ Icc x₀ x, I y ≠ 0)
    (hfc : ContinuousOn f (Icc x₀ x))
    (hωK : ∀ y ∈ Icc x₀ x, -K ≤ (ω y).re) (hωκ : ∀ y ∈ Icc x₀ x, x₁ ≤ y → κ ≤ (ω y).re)
    (hf : ∀ y ∈ Icc x₀ x, ‖f y‖ ≤ F) :
    ‖e x‖ ≤ Real.exp ((K + κ) * (x₁ - x₀)) *
      (‖e x₀‖ * Real.exp (-(κ * (x - x₀))) + F / κ) := by
  have hF : 0 ≤ F := le_trans (norm_nonneg _) (hf x₀ (left_mem_Icc.mpr hx))
  have hr := factor_ratio_two hx hx01 hK hκ.le hI hωK hωκ
  have h := vc_of_ratio (φ := fun t => Real.exp ((K + κ) * (x₁ - x₀)) *
    Real.exp (-(κ * (x - t)))) hx he hI hI0 hfc (by fun_prop) hf hr
  have hexpint : ∫ y in x₀..x, Real.exp (-(κ * (x - y))) ≤ 1 / κ := by
    have hd : ∀ y ∈ uIcc x₀ x, HasDerivAt (fun y => Real.exp (-(κ * (x - y))) / κ)
        (Real.exp (-(κ * (x - y)))) y := by
      intro y _
      have h0 := ((hasDerivAt_id' y).const_sub x).const_mul κ
      have h1 : HasDerivAt (fun y => -(κ * (x - y))) κ y :=
        (h0.neg.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      refine (h1.exp.div_const κ).congr_deriv ?_
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun y => Real.exp (-(κ * (x - y)))).intervalIntegrable _ _)]
    rw [sub_self, mul_zero, neg_zero, Real.exp_zero]
    have : 0 ≤ Real.exp (-(κ * (x - x₀))) / κ := by positivity
    linarith
  rw [intervalIntegral.integral_const_mul] at h
  have hM := Real.exp_pos ((K + κ) * (x₁ - x₀))
  have h2 : F * (Real.exp ((K + κ) * (x₁ - x₀)) * ∫ y in x₀..x, Real.exp (-(κ * (x - y)))) ≤
      F * (Real.exp ((K + κ) * (x₁ - x₀)) * (1 / κ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexpint hM.le) hF
  have e1 : Real.exp ((K + κ) * (x₁ - x₀)) * (‖e x₀‖ * Real.exp (-(κ * (x - x₀))) + F / κ) =
      ‖e x₀‖ * (Real.exp ((K + κ) * (x₁ - x₀)) * Real.exp (-(κ * (x - x₀)))) +
        F * (Real.exp ((K + κ) * (x₁ - x₀)) * (1 / κ)) := by ring
  rw [e1]
  linarith

/-! ### The Riccati difference equation -/

/-- The logarithmic derivative of an even solution satisfies the Riccati equation
`V' = (λ + E)/d - (ay/d)V - V²`. -/
lemma riccati_logDeriv_hasDerivAt {g g1 g2 : ℝ → ℂ} {a d E y : ℝ} {lam : ℂ} (hd : d ≠ 0)
    (hg : HasDerivAt g (g1 y) y) (hg1 : HasDerivAt g1 (g2 y) y) (hgy : g y ≠ 0)
    (hode : (d : ℂ) * g2 y + (a * y : ℝ) * g1 y - (E : ℂ) * g y = lam * g y) :
    HasDerivAt (fun x => g1 x / g x)
      ((lam + E) / d - ((a * y / d : ℝ) : ℂ) * (g1 y / g y) - (g1 y / g y) ^ 2) y := by
  have h := hg1.div hg hgy
  refine h.congr_deriv ?_
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hg2 : g2 y = (lam * g y + E * g y - (a * y : ℝ) * g1 y) / d := by
    field_simp; linear_combination hode
  rw [hg2]
  push_cast
  field_simp

/-- **The difference equation** `D' = -(ay/d + V + W)D + (E - E')/d` for `D = V - W`. -/
lemma riccati_difference_hasDerivAt {g g1 g2 h h1 h2 : ℝ → ℂ} {a d E E' y : ℝ} {lam : ℂ}
    (hd : d ≠ 0) (hg : HasDerivAt g (g1 y) y) (hg1 : HasDerivAt g1 (g2 y) y) (hgy : g y ≠ 0)
    (hh : HasDerivAt h (h1 y) y) (hh1 : HasDerivAt h1 (h2 y) y) (hhy : h y ≠ 0)
    (hodeg : (d : ℂ) * g2 y + (a * y : ℝ) * g1 y - (E : ℂ) * g y = lam * g y)
    (hodeh : (d : ℂ) * h2 y + (a * y : ℝ) * h1 y - (E' : ℂ) * h y = lam * h y) :
    HasDerivAt (fun x => g1 x / g x - h1 x / h x)
      (-(((a * y / d : ℝ) : ℂ) + g1 y / g y + h1 y / h y) * (g1 y / g y - h1 y / h y) +
        (((E - E') / d : ℝ) : ℂ)) y := by
  have k1 := riccati_logDeriv_hasDerivAt hd hg hg1 hgy hodeg
  have k2 := riccati_logDeriv_hasDerivAt hd hh hh1 hhy hodeh
  refine ((k1.sub k2).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  push_cast
  field_simp
  ring

/-- **The product factor** `I = gh e^{ay²/(2d)}` solves `I' = (ay/d + g'/g + h'/h)I`. -/
lemma pair_factor_hasDerivAt {g g1 h h1 : ℝ → ℂ} {a d y : ℝ} (hd : d ≠ 0)
    (hg : HasDerivAt g (g1 y) y) (hgy : g y ≠ 0) (hh : HasDerivAt h (h1 y) y) (hhy : h y ≠ 0) :
    HasDerivAt (fun x => g x * h x * ((Real.exp (a * x ^ 2 / (2 * d)) : ℝ) : ℂ))
      ((((a * y / d : ℝ) : ℂ) + g1 y / g y + h1 y / h y) *
        (g y * h y * ((Real.exp (a * y ^ 2 / (2 * d)) : ℝ) : ℂ))) y := by
  have he : HasDerivAt (fun x => Real.exp (a * x ^ 2 / (2 * d)))
      (Real.exp (a * y ^ 2 / (2 * d)) * (a * y / d)) y := by
    have k := (((hasDerivAt_pow 2 y).const_mul a).div_const (2 * d)).exp
    refine k.congr_deriv ?_
    field_simp
    ring
  have k := (hg.mul hh).mul he.ofReal_comp
  refine (k.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  simp only [Pi.mul_apply]
  push_cast
  field_simp
  ring

/-- **The cold ratio integral**: if `|I(t)| ≤ |I(b)|φ(t)` and `0 ≤ E ≤ ε`, then
`|∫₀^b (I(t)/I(b))E(t) dt| ≤ ε∫₀^bφ`. -/
lemma ratio_integral_bound {I : ℝ → ℂ} {E φ : ℝ → ℝ} {b ε : ℝ} (hb : 0 ≤ b)
    (hI0 : I b ≠ 0) (hφc : Continuous φ) (hE0 : ∀ t, 0 ≤ E t) (hEε : ∀ t, E t ≤ ε)
    (hratio : ∀ t ∈ Icc 0 b, ‖I t‖ ≤ ‖I b‖ * φ t) :
    ‖∫ t in (0 : ℝ)..b, I t / I b * (E t : ℂ)‖ ≤ ε * ∫ t in (0 : ℝ)..b, φ t := by
  have hIb : 0 < ‖I b‖ := norm_pos_iff.mpr hI0
  have hε : 0 ≤ ε := (hE0 0).trans (hEε 0)
  have h := intervalIntegral.norm_integral_le_of_norm_le (f := fun t => I t / I b * (E t : ℂ))
    (g := fun t => ε * φ t) hb ?_ ((continuous_const.mul hφc).intervalIntegrable (μ := volume) _ _)
  · rwa [intervalIntegral.integral_const_mul] at h
  · filter_upwards with t ht
    have ht' : t ∈ Icc 0 b := ⟨ht.1.le, ht.2⟩
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hE0 t)]
    have h1 : ‖I t‖ / ‖I b‖ ≤ φ t := by
      rw [div_le_iff₀ hIb]; linarith [hratio t ht']
    have h2 : 0 ≤ ‖I t‖ / ‖I b‖ := by positivity
    calc ‖I t‖ / ‖I b‖ * E t ≤ φ t * ε := mul_le_mul h1 (hEε t) (hE0 t) (h2.trans h1)
      _ = ε * φ t := by ring

/-! ### Bundled hypotheses on an even solution -/

/-- `g` is the even solution of `dg'' + axg' = (z - a - μ + E)g` on `[0, 1]`, `g(0) = 1`,
`g'(0) = 0`, with a continuous potential `E ≥ 0`. -/
structure EvenSol (z : ℂ) (a μ d : ℝ) (E : ℝ → ℝ) (g g1 g2 : ℝ → ℂ) : Prop where
  hg : ∀ x, HasDerivAt g (g1 x) x
  hg1 : ∀ x, HasDerivAt g1 (g2 x) x
  hgc : Continuous g
  hg1c : Continuous g1
  hEc : Continuous E
  hE0 : ∀ x, 0 ≤ E x
  hode : ∀ x ∈ Icc (0 : ℝ) 1, (d : ℂ) * g2 x + (a * x : ℝ) * g1 x - (E x : ℂ) * g x =
    (z - ((a + μ : ℝ) : ℂ)) * g x
  hneu : g1 0 = 0
  hg0 : g 0 = 1

lemma EvenSol.cone_form {z : ℂ} {a μ d : ℝ} {E : ℝ → ℝ} {g g1 g2 : ℝ → ℂ}
    (hS : EvenSol z a μ d E g g1 g2) :
    ∀ x ∈ Icc (0 : ℝ) 1, (d : ℂ) * g2 x - ((-a) * x : ℝ) * g1 x - (E x : ℂ) * g x =
      (z - ((a + μ : ℝ) : ℂ)) * g x := by
  intro x hx
  have := hS.hode x hx
  push_cast at this ⊢
  linear_combination this

/-- The cone bound with sector constant `c`: `Re V ≥ -c|V|`. -/
lemma EvenSol.re_lower {z : ℂ} {a μ d c : ℝ} {E : ℝ → ℝ} {g g1 g2 : ℝ → ℂ}
    (hS : EvenSol z a μ d E g g1 g2) (hd : 0 < d) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hsec : -(c * ‖z - ((a + μ : ℝ) : ℂ)‖) ≤ (z - ((a + μ : ℝ) : ℂ)).re)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hnz : g x ≠ 0) :
    -(c * ‖g1 x / g x‖) ≤ (g1 x / g x).re := by
  obtain ⟨s', t, hs', ht, heq⟩ := cone_logDeriv hd hS.hg hS.hg1 hS.hgc hS.hg1c hS.hEc hS.hE0
    hS.cone_form hS.hneu hx hnz
  rw [heq]
  exact cone_sector_re hc0 hc1 hsec hs' ht

/-- `∫_{x₀}^x e^{-κ(x - y)} dy ≤ 1/κ`. -/
lemma exp_decay_integral_le {x₀ x κ : ℝ} (hκ : 0 < κ) :
    ∫ y in x₀..x, Real.exp (-(κ * (x - y))) ≤ 1 / κ := by
  have hd : ∀ y ∈ uIcc x₀ x, HasDerivAt (fun y => Real.exp (-(κ * (x - y))) / κ)
      (Real.exp (-(κ * (x - y)))) y := by
    intro y _
    have h0 := ((hasDerivAt_id' y).const_sub x).const_mul κ
    have h1 : HasDerivAt (fun y => -(κ * (x - y))) κ y :=
      (h0.neg.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    refine (h1.exp.div_const κ).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun y => Real.exp (-(κ * (x - y)))).intervalIntegrable _ _)]
  rw [sub_self, mul_zero, neg_zero, Real.exp_zero]
  have : 0 ≤ Real.exp (-(κ * (x - x₀))) / κ := by positivity
  linarith

/-! ### `largeinterv4:cold-error` -/

section Strip

variable {z : ℂ} {a μ c d ε : ℝ} {E : ℝ → ℝ} {g g1 g2 h h1 h2 : ℝ → ℂ}

/-- **The cold difference without exponential loss** (`largeinterv4:cold-error`):
`|V_E - V_ν| ≤ 2e^{648}ε` on `[0, 1]`; the constant does not grow with `|z|`. -/
theorem cold_strip_difference (ha : 50 ≤ a) (hc1 : c ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hd1 : 1 / 2 ≤ d) (hd2 : d ≤ 1) (hε1 : ε ≤ 1)
    (hre : -(c * a) ≤ z.re) (hR : 2 * a ^ 2 ≤ ‖z‖)
    (hSg : EvenSol z a μ d E g g1 g2) (hEε : ∀ x, E x ≤ ε)
    (hSh : EvenSol z a μ d (fun _ => 0) h h1 h2) :
    ∀ x ∈ Icc (0 : ℝ) 1, ‖g1 x / g x - h1 x / h x‖ ≤ Real.exp 648 * (2 * ε) := by
  have hd : 0 < d := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hε : 0 ≤ ε := (hSg.hE0 0).trans (hEε 0)
  have hBg := cold_strip_bootstrap ha hc1 hμ0 hμ1 hd1 hd2 hε1 hre hR hSg.hg hSg.hg1 hSg.hgc
    hSg.hg1c hSg.hEc hSg.hE0 hEε hSg.hode hSg.hneu hSg.hg0
  have hBh := cold_strip_bootstrap (ε := 0) ha hc1 hμ0 hμ1 hd1 hd2 zero_le_one hre hR hSh.hg
    hSh.hg1 hSh.hgc hSh.hg1c hSh.hEc hSh.hE0 (fun _ => le_rfl) hSh.hode hSh.hneu hSh.hg0
  intro x hx
  have hsub : ∀ y ∈ Icc 0 x, y ∈ Icc (0 : ℝ) 1 := fun y hy => ⟨hy.1, hy.2.trans hx.2⟩
  have he : ∀ y ∈ Icc 0 x, HasDerivAt (fun y => g1 y / g y - h1 y / h y)
      (-((fun y => ((a * y / d : ℝ) : ℂ) + g1 y / g y + h1 y / h y) y) *
          (fun y => g1 y / g y - h1 y / h y) y +
        (fun y => (((E y - 0) / d : ℝ) : ℂ)) y) y := fun y hy =>
    riccati_difference_hasDerivAt hd.ne' (hSg.hg y) (hSg.hg1 y) (hBg y (hsub y hy)).1
      (hSh.hg y) (hSh.hg1 y) (hBh y (hsub y hy)).1 (hSg.hode y (hsub y hy))
      (hSh.hode y (hsub y hy))
  have hI : ∀ y ∈ Icc 0 x, HasDerivAt
      (fun y => g y * h y * ((Real.exp (a * y ^ 2 / (2 * d)) : ℝ) : ℂ))
      ((fun y => ((a * y / d : ℝ) : ℂ) + g1 y / g y + h1 y / h y) y *
        (fun y => g y * h y * ((Real.exp (a * y ^ 2 / (2 * d)) : ℝ) : ℂ)) y) y := fun y hy =>
    pair_factor_hasDerivAt hd.ne' (hSg.hg y) (hBg y (hsub y hy)).1 (hSh.hg y)
      (hBh y (hsub y hy)).1
  have hI0 : ∀ y ∈ Icc 0 x,
      (fun y => g y * h y * ((Real.exp (a * y ^ 2 / (2 * d)) : ℝ) : ℂ)) y ≠ 0 := fun y hy =>
    mul_ne_zero (mul_ne_zero (hBg y (hsub y hy)).1 (hBh y (hsub y hy)).1)
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  have hfc : ContinuousOn (fun y => (((E y - 0) / d : ℝ) : ℂ)) (Icc 0 x) :=
    (Complex.continuous_ofReal.comp ((hSg.hEc.sub continuous_const).div_const d)).continuousOn
  have hω : ∀ y ∈ Icc 0 x, -648 ≤ ((fun y => ((a * y / d : ℝ) : ℂ) + g1 y / g y +
      h1 y / h y) y).re := by
    intro y hy
    have k1 := (hBg y (hsub y hy)).2.2
    have k2 := (hBh y (hsub y hy)).2.2
    have k3 : 0 ≤ a * y / d := div_nonneg (mul_nonneg ha0 hy.1) hd.le
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hf : ∀ y ∈ Icc 0 x, ‖(fun y => (((E y - 0) / d : ℝ) : ℂ)) y‖ ≤ ε / d := by
    intro y _
    simp only [Complex.norm_real, Real.norm_eq_abs, sub_zero]
    rw [abs_of_nonneg (div_nonneg (hSg.hE0 y) hd.le)]
    exact div_le_div_of_nonneg_right (hEε y) hd.le
  have k := vc_bound_neg hx.1 (by norm_num) he hI hI0 hfc hω hf
  have e0 : g1 0 / g 0 - h1 0 / h 0 = 0 := by rw [hSg.hneu, hSh.hneu]; simp
  simp only [e0, norm_zero, zero_add, sub_zero] at k
  have hεd : ε / d * x ≤ 2 * ε := by
    have : ε / d ≤ 2 * ε := by rw [div_le_iff₀ hd]; nlinarith
    calc ε / d * x ≤ ε / d * 1 := mul_le_mul_of_nonneg_left hx.2 (by positivity)
      _ ≤ 2 * ε := by linarith
  calc ‖g1 x / g x - h1 x / h x‖ ≤ Real.exp (648 * x) * (ε / d * x) := k
    _ ≤ Real.exp 648 * (2 * ε) :=
        mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hx.2])) hεd
          (mul_nonneg (by positivity) hx.1) (Real.exp_pos _).le

/-- **The cold ratio integral** (`ι` of `largeinterv4:cold`):
`|∫_0^b (g₁H_E)(t)/(g₁H_E)(b) E(t) dt| ≤ e^{648}ε` for `b ∈ [0, 1]`, with
`H_E = e^{ax²/(2ν)}g_E`. -/
theorem cold_strip_iota {ν b : ℝ} {g₁ g₁1 g₁2 : ℝ → ℂ} (ha : 50 ≤ a) (hc1 : c ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hε1 : ε ≤ 1)
    (hre : -(c * a) ≤ z.re) (hR : 2 * a ^ 2 ≤ ‖z‖)
    (hS1 : EvenSol z a 0 1 (fun _ => 0) g₁ g₁1 g₁2)
    (hSE : EvenSol z a μ ν E g g1 g2) (hEε : ∀ x, E x ≤ ε) (hb : b ∈ Icc (0 : ℝ) 1) :
    ‖∫ t in (0 : ℝ)..b, (g₁ t * g t * ((Real.exp (a * t ^ 2 / (2 * ν)) : ℝ) : ℂ)) /
        (g₁ b * g b * ((Real.exp (a * b ^ 2 / (2 * ν)) : ℝ) : ℂ)) * (E t : ℂ)‖ ≤
      Real.exp 648 * ε := by
  have hν : 0 < ν := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hε : 0 ≤ ε := (hSE.hE0 0).trans (hEε 0)
  have hB1 := cold_strip_bootstrap (μ := 0) (d := 1) (ε := 0) ha hc1 le_rfl zero_le_one
    (by norm_num) le_rfl zero_le_one hre hR hS1.hg hS1.hg1 hS1.hgc hS1.hg1c hS1.hEc hS1.hE0
    (fun _ => le_rfl) hS1.hode hS1.hneu hS1.hg0
  have hBE := cold_strip_bootstrap ha hc1 hμ0 hμ1 hν1 hν2 hε1 hre hR hSE.hg hSE.hg1 hSE.hgc
    hSE.hg1c hSE.hEc hSE.hE0 hEε hSE.hode hSE.hneu hSE.hg0
  have hsub : ∀ y ∈ Icc 0 b, y ∈ Icc (0 : ℝ) 1 := fun y hy => ⟨hy.1, hy.2.trans hb.2⟩
  have hI : ∀ y ∈ Icc 0 b, HasDerivAt
      (fun y => g₁ y * g y * ((Real.exp (a * y ^ 2 / (2 * ν)) : ℝ) : ℂ))
      ((fun y => ((a * y / ν : ℝ) : ℂ) + g₁1 y / g₁ y + g1 y / g y) y *
        (fun y => g₁ y * g y * ((Real.exp (a * y ^ 2 / (2 * ν)) : ℝ) : ℂ)) y) y := fun y hy =>
    pair_factor_hasDerivAt hν.ne' (hS1.hg y) (hB1 y (hsub y hy)).1 (hSE.hg y)
      (hBE y (hsub y hy)).1
  have hω : ∀ y ∈ Icc 0 b, -648 ≤ ((fun y => ((a * y / ν : ℝ) : ℂ) + g₁1 y / g₁ y +
      g1 y / g y) y).re := by
    intro y hy
    have k1 := (hB1 y (hsub y hy)).2.2
    have k2 := (hBE y (hsub y hy)).2.2
    have k3 : 0 ≤ a * y / ν := div_nonneg (mul_nonneg ha0 hy.1) hν.le
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hr := factor_ratio hb.1 hI hω
  have hratio : ∀ t ∈ Icc 0 b,
      ‖g₁ t * g t * ((Real.exp (a * t ^ 2 / (2 * ν)) : ℝ) : ℂ)‖ ≤
        ‖g₁ b * g b * ((Real.exp (a * b ^ 2 / (2 * ν)) : ℝ) : ℂ)‖ * Real.exp 648 := by
    intro t ht
    refine (hr t ht).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    apply Real.exp_le_exp.mpr
    have : b - t ≤ 1 := by linarith [hb.2, ht.1]
    have : 0 ≤ b - t := by linarith [ht.2]
    nlinarith
  have hIb : g₁ b * g b * ((Real.exp (a * b ^ 2 / (2 * ν)) : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hB1 b hb).1 (hBE b hb).1)
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  have k := ratio_integral_bound (I := fun t => g₁ t * g t *
      ((Real.exp (a * t ^ 2 / (2 * ν)) : ℝ) : ℂ)) (φ := fun _ => Real.exp 648) hb.1 hIb
    continuous_const hSE.hE0 hEε hratio
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at k
  calc _ ≤ ε * (b * Real.exp 648) := k
    _ ≤ ε * (1 * Real.exp 648) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb.2 (Real.exp_pos _).le) hε
    _ = Real.exp 648 * ε := by ring

end Strip

/-! ### `nativesectorv4:cold-perturbation` -/

section Native

variable {z : ℂ} {a μ σ d ε : ℝ} {E : ℝ → ℝ} {g g1 g2 h h1 h2 : ℝ → ℂ}

/-- The logarithmic derivative in the fixed sector: no zero, `|V| ≤ 36√|z|`,
`Re V ≥ -(3/4)√|z|` (cone), and `Re V ≥ √|z|/32` once `x ≥ 100/√|z|`. -/
theorem native_logDeriv_bounds (ha : 10 ≤ a) (hσ : σ ≤ 1 / 96) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hd1 : 1 / 2 ≤ d) (hd2 : d ≤ 1) (hε1 : ε ≤ 1)
    (hre : -(σ * ‖z‖) ≤ z.re) (hR : 196 * a ^ 2 ≤ ‖z‖)
    (hS : EvenSol z a μ d E g g1 g2) (hEε : ∀ x, E x ≤ ε) :
    ∀ y ∈ Icc (0 : ℝ) 1, g y ≠ 0 ∧ ‖g1 y / g y‖ ≤ 36 * √‖z‖ ∧
      -(3 / 4 * √‖z‖) ≤ (g1 y / g y).re ∧ (100 ≤ √‖z‖ * y → √‖z‖ / 32 ≤ (g1 y / g y).re) := by
  have hd : 0 < d := by linarith
  have hsize := native_cold_size (by linarith) hσ hμ0 hμ1 hd1 hd2 hε1 hre hR hS.hg hS.hg1 hS.hgc
    hS.hg1c hS.hEc hS.hE0 hEε hS.hode hS.hneu hS.hg0
  have hgrow := native_cold_growth (by linarith) hσ hμ0 hμ1 hd1 hd2 hε1 hre hR hS.hg hS.hg1
    hS.hgc hS.hg1c hS.hEc hS.hE0 hEε hS.hode hS.hneu hS.hg0
  obtain ⟨-, hsec, -, -⟩ := fixed_lambda_sector (by linarith) hσ hμ0 hμ1 hre hR
  intro y hy
  obtain ⟨hnz, hV⟩ := hsize y hy
  refine ⟨hnz, hV, ?_, fun h => (hgrow y hy h).2.2⟩
  have k := hS.re_lower hd (by norm_num) (by norm_num) hsec hy hnz
  linarith

/-- **The cold perturbation in the fixed sector** (`nativesectorv4:cold-perturbation`):
`sup_{[0,1]}|V_E - V_ν| ≤ 32e^{625/4}ε/√|z|`. -/
theorem native_cold_difference (ha : 10 ≤ a) (hσ : σ ≤ 1 / 96) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hd1 : 1 / 2 ≤ d) (hd2 : d ≤ 1) (hε1 : ε ≤ 1)
    (hre : -(σ * ‖z‖) ≤ z.re) (hR : 196 * a ^ 2 ≤ ‖z‖)
    (hSg : EvenSol z a μ d E g g1 g2) (hEε : ∀ x, E x ≤ ε)
    (hSh : EvenSol z a μ d (fun _ => 0) h h1 h2) :
    ∀ x ∈ Icc (0 : ℝ) 1, ‖g1 x / g x - h1 x / h x‖ ≤ 32 * Real.exp (625 / 4) * ε / √‖z‖ := by
  have hd : 0 < d := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hε : 0 ≤ ε := (hSg.hE0 0).trans (hEε 0)
  have hBg := native_logDeriv_bounds ha hσ hμ0 hμ1 hd1 hd2 hε1 hre hR hSg hEε
  have hBh := native_logDeriv_bounds (ε := 0) ha hσ hμ0 hμ1 hd1 hd2 zero_le_one hre hR hSh
    (fun _ => le_rfl)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √‖z‖ := ⟨_, rfl⟩
  rw [← hρ] at hBg hBh ⊢
  have hρ2 : ρ ^ 2 = ‖z‖ := by rw [hρ]; exact Real.sq_sqrt (norm_nonneg _)
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact Real.sqrt_nonneg _
  have hρpos : 0 < ρ := by
    have : 0 < ρ ^ 2 := by rw [hρ2]; nlinarith
    rcases hρ0.lt_or_eq with h | h
    · exact h
    · rw [← h] at this; norm_num at this
  intro x hx
  have hsub : ∀ y ∈ Icc 0 x, y ∈ Icc (0 : ℝ) 1 := fun y hy => ⟨hy.1, hy.2.trans hx.2⟩
  have he : ∀ y ∈ Icc 0 x, HasDerivAt (fun y => g1 y / g y - h1 y / h y)
      (-((fun y => ((a * y / d : ℝ) : ℂ) + g1 y / g y + h1 y / h y) y) *
          (fun y => g1 y / g y - h1 y / h y) y +
        (fun y => (((E y - 0) / d : ℝ) : ℂ)) y) y := fun y hy =>
    riccati_difference_hasDerivAt hd.ne' (hSg.hg y) (hSg.hg1 y) (hBg y (hsub y hy)).1
      (hSh.hg y) (hSh.hg1 y) (hBh y (hsub y hy)).1 (hSg.hode y (hsub y hy))
      (hSh.hode y (hsub y hy))
  have hI : ∀ y ∈ Icc 0 x, HasDerivAt
      (fun y => g y * h y * ((Real.exp (a * y ^ 2 / (2 * d)) : ℝ) : ℂ))
      ((fun y => ((a * y / d : ℝ) : ℂ) + g1 y / g y + h1 y / h y) y *
        (fun y => g y * h y * ((Real.exp (a * y ^ 2 / (2 * d)) : ℝ) : ℂ)) y) y := fun y hy =>
    pair_factor_hasDerivAt hd.ne' (hSg.hg y) (hBg y (hsub y hy)).1 (hSh.hg y)
      (hBh y (hsub y hy)).1
  have hI0 : ∀ y ∈ Icc 0 x,
      (fun y => g y * h y * ((Real.exp (a * y ^ 2 / (2 * d)) : ℝ) : ℂ)) y ≠ 0 := fun y hy =>
    mul_ne_zero (mul_ne_zero (hBg y (hsub y hy)).1 (hBh y (hsub y hy)).1)
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  have hfc : ContinuousOn (fun y => (((E y - 0) / d : ℝ) : ℂ)) (Icc 0 x) :=
    (Complex.continuous_ofReal.comp ((hSg.hEc.sub continuous_const).div_const d)).continuousOn
  have hre_eq : ∀ y, ((fun y => ((a * y / d : ℝ) : ℂ) + g1 y / g y + h1 y / h y) y).re =
      a * y / d + (g1 y / g y).re + (h1 y / h y).re := by
    intro y; simp only [Complex.add_re, Complex.ofReal_re]
  have hωK : ∀ y ∈ Icc 0 x, -(3 / 2 * ρ) ≤
      ((fun y => ((a * y / d : ℝ) : ℂ) + g1 y / g y + h1 y / h y) y).re := by
    intro y hy
    have k1 := (hBg y (hsub y hy)).2.2.1
    have k2 := (hBh y (hsub y hy)).2.2.1
    have k3 : 0 ≤ a * y / d := div_nonneg (mul_nonneg ha0 hy.1) hd.le
    rw [hre_eq]; linarith
  have hωκ : ∀ y ∈ Icc 0 x, 100 / ρ ≤ y → ρ / 16 ≤
      ((fun y => ((a * y / d : ℝ) : ℂ) + g1 y / g y + h1 y / h y) y).re := by
    intro y hy hy1
    have hρy : 100 ≤ ρ * y := by
      rw [div_le_iff₀ hρpos] at hy1; linarith
    have k1 := (hBg y (hsub y hy)).2.2.2 hρy
    have k2 := (hBh y (hsub y hy)).2.2.2 hρy
    have k3 : 0 ≤ a * y / d := div_nonneg (mul_nonneg ha0 hy.1) hd.le
    rw [hre_eq]; linarith
  have hf : ∀ y ∈ Icc 0 x, ‖(fun y => (((E y - 0) / d : ℝ) : ℂ)) y‖ ≤ ε / d := by
    intro y _
    simp only [Complex.norm_real, Real.norm_eq_abs, sub_zero]
    rw [abs_of_nonneg (div_nonneg (hSg.hE0 y) hd.le)]
    exact div_le_div_of_nonneg_right (hEε y) hd.le
  have k := vc_bound_two (x₁ := 100 / ρ) hx.1 (by positivity) (by positivity)
    (by positivity) he hI hI0 hfc hωK hωκ hf
  have e0 : g1 0 / g 0 - h1 0 / h 0 = 0 := by rw [hSg.hneu, hSh.hneu]; simp
  simp only [e0, norm_zero, zero_mul, zero_add] at k
  have hexp : (3 / 2 * ρ + ρ / 16) * (100 / ρ - 0) = 625 / 4 := by field_simp; ring
  rw [hexp] at k
  have hF : ε / d / (ρ / 16) ≤ 32 * ε / ρ := by
    rw [div_div, div_le_div_iff₀ (by positivity) hρpos]
    nlinarith [mul_le_mul_of_nonneg_left hd1 (mul_nonneg hε hρ0)]
  calc ‖g1 x / g x - h1 x / h x‖ ≤ Real.exp (625 / 4) * (ε / d / (ρ / 16)) := k
    _ ≤ Real.exp (625 / 4) * (32 * ε / ρ) :=
        mul_le_mul_of_nonneg_left hF (Real.exp_pos _).le
    _ = 32 * Real.exp (625 / 4) * ε / ρ := by ring

/-- **The cold ratio integral in the fixed sector** (`nativesectorv4:cold-perturbation`):
`|∫_0^b (g₁H_E)(t)/(g₁H_E)(b) E(t) dt| ≤ 16e^{625/4}ε/√|z|`, `H_E = e^{ax²/(2ν)}g_E`. -/
theorem native_cold_iota {ν b : ℝ} {g₁ g₁1 g₁2 : ℝ → ℂ} (ha : 10 ≤ a) (hσ : σ ≤ 1 / 96)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hε1 : ε ≤ 1)
    (hre : -(σ * ‖z‖) ≤ z.re) (hR : 196 * a ^ 2 ≤ ‖z‖)
    (hS1 : EvenSol z a 0 1 (fun _ => 0) g₁ g₁1 g₁2)
    (hSE : EvenSol z a μ ν E g g1 g2) (hEε : ∀ x, E x ≤ ε) (hb : b ∈ Icc (0 : ℝ) 1) :
    ‖∫ t in (0 : ℝ)..b, (g₁ t * g t * ((Real.exp (a * t ^ 2 / (2 * ν)) : ℝ) : ℂ)) /
        (g₁ b * g b * ((Real.exp (a * b ^ 2 / (2 * ν)) : ℝ) : ℂ)) * (E t : ℂ)‖ ≤
      16 * Real.exp (625 / 4) * ε / √‖z‖ := by
  have hν : 0 < ν := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hε : 0 ≤ ε := (hSE.hE0 0).trans (hEε 0)
  have hB1 := native_logDeriv_bounds (μ := 0) (d := 1) (ε := 0) ha hσ le_rfl zero_le_one
    (by norm_num) le_rfl zero_le_one hre hR hS1 (fun _ => le_rfl)
  have hBE := native_logDeriv_bounds ha hσ hμ0 hμ1 hν1 hν2 hε1 hre hR hSE hEε
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √‖z‖ := ⟨_, rfl⟩
  rw [← hρ] at hB1 hBE ⊢
  have hρ2 : ρ ^ 2 = ‖z‖ := by rw [hρ]; exact Real.sq_sqrt (norm_nonneg _)
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact Real.sqrt_nonneg _
  have hρpos : 0 < ρ := by
    have : 0 < ρ ^ 2 := by rw [hρ2]; nlinarith
    rcases hρ0.lt_or_eq with h | h
    · exact h
    · rw [← h] at this; norm_num at this
  have hsub : ∀ y ∈ Icc 0 b, y ∈ Icc (0 : ℝ) 1 := fun y hy => ⟨hy.1, hy.2.trans hb.2⟩
  have hI : ∀ y ∈ Icc 0 b, HasDerivAt
      (fun y => g₁ y * g y * ((Real.exp (a * y ^ 2 / (2 * ν)) : ℝ) : ℂ))
      ((fun y => ((a * y / ν : ℝ) : ℂ) + g₁1 y / g₁ y + g1 y / g y) y *
        (fun y => g₁ y * g y * ((Real.exp (a * y ^ 2 / (2 * ν)) : ℝ) : ℂ)) y) y := fun y hy =>
    pair_factor_hasDerivAt hν.ne' (hS1.hg y) (hB1 y (hsub y hy)).1 (hSE.hg y)
      (hBE y (hsub y hy)).1
  have hre_eq : ∀ y, ((fun y => ((a * y / ν : ℝ) : ℂ) + g₁1 y / g₁ y + g1 y / g y) y).re =
      a * y / ν + (g₁1 y / g₁ y).re + (g1 y / g y).re := by
    intro y; simp only [Complex.add_re, Complex.ofReal_re]
  have hωK : ∀ y ∈ Icc 0 b, -(3 / 2 * ρ) ≤
      ((fun y => ((a * y / ν : ℝ) : ℂ) + g₁1 y / g₁ y + g1 y / g y) y).re := by
    intro y hy
    have k1 := (hB1 y (hsub y hy)).2.2.1
    have k2 := (hBE y (hsub y hy)).2.2.1
    have k3 : 0 ≤ a * y / ν := div_nonneg (mul_nonneg ha0 hy.1) hν.le
    rw [hre_eq]; linarith
  have hωκ : ∀ y ∈ Icc 0 b, 100 / ρ ≤ y → ρ / 16 ≤
      ((fun y => ((a * y / ν : ℝ) : ℂ) + g₁1 y / g₁ y + g1 y / g y) y).re := by
    intro y hy hy1
    have hρy : 100 ≤ ρ * y := by
      rw [div_le_iff₀ hρpos] at hy1; linarith
    have k1 := (hB1 y (hsub y hy)).2.2.2 hρy
    have k2 := (hBE y (hsub y hy)).2.2.2 hρy
    have k3 : 0 ≤ a * y / ν := div_nonneg (mul_nonneg ha0 hy.1) hν.le
    rw [hre_eq]; linarith
  have hr := factor_ratio_two (x₁ := 100 / ρ) hb.1 (by positivity) (by positivity)
    (by positivity) hI hωK hωκ
  have hexp : (3 / 2 * ρ + ρ / 16) * (100 / ρ - 0) = 625 / 4 := by field_simp; ring
  rw [hexp] at hr
  have hIb : g₁ b * g b * ((Real.exp (a * b ^ 2 / (2 * ν)) : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hB1 b hb).1 (hBE b hb).1)
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  have k := ratio_integral_bound (I := fun t => g₁ t * g t *
      ((Real.exp (a * t ^ 2 / (2 * ν)) : ℝ) : ℂ))
    (φ := fun t => Real.exp (625 / 4) * Real.exp (-(ρ / 16 * (b - t)))) hb.1 hIb
    (by fun_prop) hSE.hE0 hEε hr
  rw [intervalIntegral.integral_const_mul] at k
  have hint := exp_decay_integral_le (x₀ := 0) (x := b) (by positivity : 0 < ρ / 16)
  calc _ ≤ ε * (Real.exp (625 / 4) * ∫ t in (0 : ℝ)..b, Real.exp (-(ρ / 16 * (b - t)))) := k
    _ ≤ ε * (Real.exp (625 / 4) * (1 / (ρ / 16))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le) hε
    _ = 16 * Real.exp (625 / 4) * ε / ρ := by field_simp

end Native

end ThermoBlowup
