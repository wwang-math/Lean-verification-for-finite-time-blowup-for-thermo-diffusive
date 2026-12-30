/-
Copyright (c) 2026. All rights reserved.

# The dominant (even) logarithmic derivative to second order (`lowv4:Vexp`, forward part)

After the even solution has escaped the recessive branch, its logarithmic derivative is
attracted to the dominant root `w₊ = (-ax + Q)/(2d)` of `dw² + axw = λ`. For `x ≥ x₁` in the low
regime the error `e = g'/g - w₊` solves `e' = -(Q/d + e)e + aw₊/Q`; the forward variation of
constants with the forward Mills bound `∫_{x₁}^x e^{-c(x² - t²)/2}t^{-k}dt ≤ 2/(cx^{k+1})`
gives first `|e(x)| ≤ |e(x₁)|e^{-c(x² - x₁²)/2} + 64d|λ|/(a²x³)` (`c = a/(8d)`) and then, for
`ε = e - h₊`, `h₊ = d·a·w₊/Q²`, the second-order bound (`dominant_second_order`). The exact
algebra `w₊ = λ/(ax) - dλ²/(a³x³) + O(|λ|³/(a⁵x⁵))`, `h₊ = dλ/(a²x³) + O(|λ|²/(a⁴x⁵))`
(`dominant_root_expansion`, `dominant_quasi_expansion`) then gives the expansion `(lowv4:Vexp)`
once the escape is established.
-/
import ThermoBlowup.RecessiveLowHolo

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- **Forward variation of constants** with a Gaussian integrating factor: for
`e' = -ωe + f`, `J' = -ωJ`, `J ≠ 0`, `Re ω ≥ cy` on `[x₁, x]`,
`|e(x)| ≤ |e(x₁)|e^{-c(x² - x₁²)/2} + ∫_{x₁}^x e^{-c(x² - t²)/2}|f(t)|dt`. -/
theorem vc_forward_gauss {e ω f J : ℝ → ℂ} {x₁ x c : ℝ} (hx : x₁ ≤ x)
    (he : ∀ y ∈ Icc x₁ x, HasDerivAt e (-(ω y) * e y + f y) y)
    (hJ : ∀ y ∈ Icc x₁ x, HasDerivAt J (-(ω y) * J y) y) (hJ0 : ∀ y ∈ Icc x₁ x, J y ≠ 0)
    (hfc : ContinuousOn f (Icc x₁ x)) (hω : ∀ y ∈ Icc x₁ x, c * y ≤ (ω y).re) :
    ‖e x‖ ≤ ‖e x₁‖ * Real.exp (-(c * (x ^ 2 - x₁ ^ 2) / 2)) +
      ∫ t in x₁..x, Real.exp (-(c * (x ^ 2 - t ^ 2) / 2)) * ‖f t‖ := by
  have hJx := hJ0 x (right_mem_Icc.mpr hx)
  -- `(e/J)' = f/J`
  have hq : ∀ y ∈ uIcc x₁ x, HasDerivAt (fun y => e y / J y) (f y / J y) y := by
    intro y hy
    rw [uIcc_of_le hx] at hy
    refine ((he y hy).div (hJ y hy) (hJ0 y hy)).congr_deriv ?_
    have := hJ0 y hy
    field_simp
    ring
  have hJc : ContinuousOn J (Icc x₁ x) := fun y hy => (hJ y hy).continuousAt.continuousWithinAt
  have hfJ : IntervalIntegrable (fun y => f y / J y) volume x₁ x :=
    ((hfc.div hJc hJ0).mono (by rw [uIcc_of_le hx])).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hq hfJ
  -- `e(x) = e(x₁)J(x)/J(x₁) + ∫ f(t)J(x)/J(t)`
  have hrep : e x = e x₁ * (J x / J x₁) + ∫ t in x₁..x, f t * (J x / J t) := by
    have hJ1 := hJ0 x₁ (left_mem_Icc.mpr hx)
    have : ∫ t in x₁..x, f t * (J x / J t) = J x * ∫ t in x₁..x, f t / J t := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext t; ring
    rw [this, hftc]
    field_simp
    ring
  -- the ratio bound `|J(x)/J(t)| ≤ e^{-c(x² - t²)/2}`
  have hratio : ∀ t ∈ Icc x₁ x, ‖J x / J t‖ ≤ Real.exp (-(c * (x ^ 2 - t ^ 2) / 2)) := by
    intro t ht
    have h := factor_ratio_gauss ht.2 (fun y hy => hJ y ⟨ht.1.trans hy.1, hy.2⟩)
      (fun y hy => hω y ⟨ht.1.trans hy.1, hy.2⟩) x ⟨ht.2, le_rfl⟩
    have hJt : 0 < ‖J t‖ := norm_pos_iff.mpr (hJ0 t ht)
    rw [norm_div, div_le_iff₀ hJt]
    linarith [h]
  rw [hrep]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hratio x₁ (left_mem_Icc.mpr hx)) (norm_nonneg _)
  · refine intervalIntegral.norm_integral_le_of_norm_le hx ?_ ?_
    · filter_upwards with t ht
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hratio t ⟨ht.1.le, ht.2⟩) (norm_nonneg _)
    · have hfn : ContinuousOn (fun t => ‖f t‖) (Icc x₁ x) := hfc.norm
      exact (((by fun_prop : Continuous fun t => Real.exp (-(c * (x ^ 2 - t ^ 2) / 2))).continuousOn.mul
        hfn).mono (by rw [uIcc_of_le hx])).intervalIntegrable

/-- **The forward Mills bound**: `∫_{x₁}^x e^{-c(x² - t²)/2}t^{-k}dt ≤ 2/(cx^{k+1})` for
`cx₁² ≥ 2(k + 1)`, `0 < x₁ ≤ x`. -/
lemma mills_forward {x₁ x c : ℝ} (k : ℕ) (hx₁ : 0 < x₁) (hx : x₁ ≤ x) (hc : 0 < c)
    (hk : 2 * ((k : ℝ) + 1) ≤ c * x₁ ^ 2) :
    ∫ t in x₁..x, Real.exp (-(c * (x ^ 2 - t ^ 2) / 2)) * (1 / t ^ k) ≤ 2 / (c * x ^ (k + 1)) := by
  have hx0 : 0 < x := lt_of_lt_of_le hx₁ hx
  set F : ℝ → ℝ := fun t => Real.exp (-(c * (x ^ 2 - t ^ 2) / 2)) / (c * t ^ (k + 1)) with hF
  have hFd : ∀ t ∈ uIcc x₁ x, HasDerivAt F (Real.exp (-(c * (x ^ 2 - t ^ 2) / 2)) *
      (1 / t ^ k - (k + 1) / (c * t ^ (k + 2)))) t := by
    intro t ht
    rw [uIcc_of_le hx] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hx₁ ht.1
    have h1 : HasDerivAt (fun t : ℝ => -(c * (x ^ 2 - t ^ 2) / 2)) (c * t) t := by
      have := (((hasDerivAt_pow 2 t).const_sub (x ^ 2)).const_mul c).div_const 2 |>.neg
      refine this.congr_deriv ?_
      push_cast; ring
    have h2 : HasDerivAt (fun t : ℝ => c * t ^ (k + 1)) (c * (((k + 1 : ℕ) : ℝ) * t ^ k)) t := by
      have := (hasDerivAt_pow (k + 1) t).const_mul c
      simpa using this
    have h3 := h1.exp.div h2 (by positivity)
    refine h3.congr_deriv ?_
    have : t ^ (k + 2) = t ^ (k + 1) * t := by ring
    push_cast
    field_simp
    ring
  have hint : IntervalIntegrable (fun t => Real.exp (-(c * (x ^ 2 - t ^ 2) / 2)) *
      (1 / t ^ k - (k + 1) / (c * t ^ (k + 2)))) volume x₁ x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx]
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx₁ ht.1
    apply ContinuousAt.continuousWithinAt
    have : t ≠ 0 := ht0.ne'
    fun_prop (disch := positivity)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hFd hint
  have hmono : ∫ t in x₁..x, Real.exp (-(c * (x ^ 2 - t ^ 2) / 2)) * (1 / t ^ k) ≤
      ∫ t in x₁..x, 2 * (Real.exp (-(c * (x ^ 2 - t ^ 2) / 2)) *
        (1 / t ^ k - (k + 1) / (c * t ^ (k + 2)))) := by
    apply intervalIntegral.integral_mono_on hx
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hx]
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hx₁ ht.1
      apply ContinuousAt.continuousWithinAt
      have : t ≠ 0 := ht0.ne'
      fun_prop (disch := positivity)
    · exact hint.const_mul 2
    · intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hx₁ ht.1
      have hE := Real.exp_pos (-(c * (x ^ 2 - t ^ 2) / 2))
      have hct : 2 * ((k : ℝ) + 1) ≤ c * t ^ 2 := by
        have : x₁ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hx₁.le ht.1 2
        nlinarith
      have key : (k + 1) / (c * t ^ (k + 2)) ≤ 1 / 2 * (1 / t ^ k) := by
        rw [div_le_iff₀ (by positivity)]
        have : t ^ (k + 2) = t ^ k * t ^ 2 := by ring
        rw [this]
        field_simp
        nlinarith [pow_pos ht0 k]
      have : 0 ≤ Real.exp (-(c * (x ^ 2 - t ^ 2) / 2)) * (1 / t ^ k) := by positivity
      nlinarith
  rw [intervalIntegral.integral_const_mul, hftc] at hmono
  have hFx : F x = 1 / (c * x ^ (k + 1)) := by
    simp only [hF, sub_self, mul_zero, zero_div, neg_zero, Real.exp_zero]
  have hF1 : 0 ≤ F x₁ := by simp only [hF]; positivity
  rw [hFx] at hmono
  calc _ ≤ 2 * (1 / (c * x ^ (k + 1)) - F x₁) := hmono
    _ ≤ 2 / (c * x ^ (k + 1)) := by
        have : 2 * (1 / (c * x ^ (k + 1))) = 2 / (c * x ^ (k + 1)) := by ring
        linarith

section Dominant

variable {a d X₀ : ℝ} {lam : ℂ}

lemma rootV_quadratic_low (hd : 0 < d) (hlam : 16 * d * ‖lam‖ ≤ (a * X₀) ^ 2) (hX₀ : 0 ≤ X₀)
    {x : ℝ} (hx : X₀ ≤ x) :
    (d : ℂ) * rootV a d lam x ^ 2 + ((a * x : ℝ) : ℂ) * rootV a d lam x = lam := by
  obtain ⟨hsq, -, -, -⟩ := rootQ_facts_low (x := x) hd hlam hX₀ hx
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold rootV
  unfold rootW at hsq
  field_simp
  push_cast at hsq ⊢
  linear_combination hsq

lemma rootV_hasDerivAt_low (hd : 0 < d) (ha : 0 < a) (hlam : 16 * d * ‖lam‖ ≤ (a * X₀) ^ 2)
    (hX₀ : 0 < X₀) {x : ℝ} (hx : X₀ ≤ x) :
    HasDerivAt (rootV a d lam) (-(a : ℂ) * rootV a d lam x / rootQ a d lam x) x := by
  have hQd := rootQ_hasDerivAt_low hd ha hlam hX₀ hx
  have hQ0 := rootQ_ne_zero_low hd ha hlam hX₀ hx
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hlin : HasDerivAt (fun x : ℝ => -(((a * x : ℝ)) : ℂ)) (-(a : ℂ)) x := by
    have := ((hasDerivAt_id' x).const_mul a).ofReal_comp.neg
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    simp
  have h := (hlin.add hQd).div_const (2 * (d : ℂ))
  unfold rootV
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  field_simp
  push_cast
  ring

/-- Size facts in the low regime: `ax/2 ≤ |Q| ≤ 2ax`, `|Q + ax| ≥ ax`,
`w₊ = 2λ/(Q + ax)`, `|w₊| ≤ 2|λ|/(ax)`. -/
lemma dominant_facts (hd : 0 < d) (ha : 0 < a) (hlam : 16 * d * ‖lam‖ ≤ (a * X₀) ^ 2)
    (hX₀ : 0 < X₀) {x : ℝ} (hx : X₀ ≤ x) :
    a * x / 2 ≤ ‖rootQ a d lam x‖ ∧ ‖rootQ a d lam x‖ ≤ 2 * (a * x) ∧
      a * x / 4 ≤ (rootQ a d lam x).re ∧
      a * x ≤ ‖rootQ a d lam x + ((a * x : ℝ) : ℂ)‖ ∧
      rootV a d lam x = 2 * lam / (rootQ a d lam x + ((a * x : ℝ) : ℂ)) ∧
      ‖rootV a d lam x‖ ≤ 2 * ‖lam‖ / (a * x) := by
  have hx0 : 0 < x := lt_of_lt_of_le hX₀ hx
  have hax : 0 < a * x := by positivity
  obtain ⟨hsq, hnorm, hre, habs⟩ := rootQ_facts_low (x := x) hd hlam hX₀.le hx
  rw [abs_of_pos hax] at habs
  set Q := rootQ a d lam x with hQdef
  have hQlow : a * x / 2 ≤ ‖Q‖ := by linarith
  have hQre : a * x / 4 ≤ Q.re := by linarith
  have hQup : ‖Q‖ ≤ 2 * (a * x) := by
    have hW : ‖rootW a d lam x‖ ≤ (a * x) ^ 2 + 4 * d * ‖lam‖ := by
      unfold rootW
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have : ‖(4 : ℂ) * d * lam‖ = 4 * d * ‖lam‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]; norm_num
      linarith
    have hX2 : (a * X₀) ^ 2 ≤ (a * x) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX₀.le hx 2) (sq_nonneg a)
    have h4 : ‖Q‖ ^ 2 ≤ (2 * (a * x)) ^ 2 := by
      rw [hnorm]; nlinarith [norm_nonneg lam]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h4
  have hQa : a * x ≤ ‖Q + ((a * x : ℝ) : ℂ)‖ := by
    have : (Q + ((a * x : ℝ) : ℂ)).re = Q.re + a * x := by simp
    have h2 := Complex.re_le_norm (Q + ((a * x : ℝ) : ℂ))
    linarith
  have hQa0 : Q + ((a * x : ℝ) : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hQa; linarith
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hV : rootV a d lam x = 2 * lam / (Q + ((a * x : ℝ) : ℂ)) := by
    unfold rootV
    rw [← hQdef]
    unfold rootW at hsq
    field_simp
    push_cast at hsq ⊢
    linear_combination hsq
  refine ⟨hQlow, hQup, hQre, hQa, hV, ?_⟩
  rw [hV, norm_div, norm_mul, div_le_div_iff₀ (by linarith) hax]
  have : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [this]
  have := mul_le_mul_of_nonneg_left hQa (by positivity : (0 : ℝ) ≤ 2 * ‖lam‖)
  linarith

/-- The error `e = g'/g - w₊` solves `e' = -(Q/d + e)e + aw₊/Q`. -/
lemma dominant_error_hasDerivAt {g g1 g2 : ℝ → ℂ} {y : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hlam : 16 * d * ‖lam‖ ≤ (a * X₀) ^ 2) (hX₀ : 0 < X₀) (hy : X₀ ≤ y)
    (hg : HasDerivAt g (g1 y) y) (hg1 : HasDerivAt g1 (g2 y) y) (hgy : g y ≠ 0)
    (hode : (d : ℂ) * g2 y + (a * y : ℝ) * g1 y = lam * g y) :
    HasDerivAt (fun x => g1 x / g x - rootV a d lam x)
      (-(rootQ a d lam y / d + (g1 y / g y - rootV a d lam y)) * (g1 y / g y - rootV a d lam y) +
        (a : ℂ) * rootV a d lam y / rootQ a d lam y) y := by
  have hV := hg1.div hg hgy
  have hv := rootV_hasDerivAt_low hd ha hlam hX₀ hy
  refine ((hV.sub hv).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hquad := rootV_quadratic_low hd hlam hX₀.le hy
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hQ0 := rootQ_ne_zero_low hd ha hlam hX₀ hy
  have hQv : rootQ a d lam y = 2 * d * rootV a d lam y + ((a * y : ℝ) : ℂ) := by
    unfold rootV; field_simp; ring
  have hg2 : g2 y = (lam * g y - (a * y : ℝ) * g1 y) / d := by
    field_simp; linear_combination hode
  have e1 : (g2 y * g y - g1 y * g1 y) / g y ^ 2 =
      (lam - ((a * y : ℝ) : ℂ) * (g1 y / g y)) / d - (g1 y / g y) ^ 2 := by
    rw [hg2]; field_simp
  rw [e1, hQv]
  generalize g1 y / g y = U
  field_simp
  linear_combination -hquad

end Dominant

section DominantBounds

variable {a d X₀ : ℝ} {lam : ℂ}

/-- The forcing and quasi-static bounds: `|aw₊/Q| ≤ 4|λ|/(ax²)`,
`|d·a·w₊/Q²| ≤ 8d|λ|/(a²x³)`, `|d·a²·w₊(Q + 2ax)/Q⁴| ≤ 80d|λ|/(a²x⁴)`. -/
lemma dominant_bounds (hd : 0 < d) (ha : 0 < a) (hlam : 16 * d * ‖lam‖ ≤ (a * X₀) ^ 2)
    (hX₀ : 0 < X₀) {x : ℝ} (hx : X₀ ≤ x) :
    ‖(a : ℂ) * rootV a d lam x / rootQ a d lam x‖ ≤ 4 * ‖lam‖ / (a * x ^ 2) ∧
    ‖(d : ℂ) * a * rootV a d lam x / rootQ a d lam x ^ 2‖ ≤ 8 * d * ‖lam‖ / (a ^ 2 * x ^ 3) ∧
    ‖(d : ℂ) * a ^ 2 * rootV a d lam x * (rootQ a d lam x + 2 * ((a * x : ℝ) : ℂ)) /
      rootQ a d lam x ^ 4‖ ≤ 80 * d * ‖lam‖ / (a ^ 2 * x ^ 4) := by
  have hx0 : 0 < x := lt_of_lt_of_le hX₀ hx
  have hax : 0 < a * x := by positivity
  obtain ⟨hQlow, hQup, -, -, -, hVn⟩ := dominant_facts hd ha hlam hX₀ hx
  set Q := rootQ a d lam x
  set V := rootV a d lam x
  have hQp : 0 < ‖Q‖ := by linarith
  have hl := norm_nonneg lam
  have hVn' : ‖V‖ * (a * x) ≤ 2 * ‖lam‖ := by rwa [le_div_iff₀ hax] at hVn
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      div_le_div_iff₀ hQp (by positivity)]
    -- `a‖V‖ ax² ≤ 4|λ|‖Q‖`
    have h1 : a * ‖V‖ * (a * x ^ 2) = (‖V‖ * (a * x)) * (a * x) := by ring
    rw [h1]
    have h2 : (‖V‖ * (a * x)) * (a * x) ≤ 2 * ‖lam‖ * (a * x) :=
      mul_le_mul_of_nonneg_right hVn' hax.le
    nlinarith
  · rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hd, abs_of_pos ha, norm_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hQ2 : (a * x) ^ 2 / 4 ≤ ‖Q‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ a * x / 2) hQlow 2
      nlinarith
    have h1 : d * a * ‖V‖ * (a ^ 2 * x ^ 3) = d * a * (‖V‖ * (a * x)) * (a * x ^ 2) := by ring
    rw [h1]
    have h2 : d * a * (‖V‖ * (a * x)) * (a * x ^ 2) ≤ d * a * (2 * ‖lam‖) * (a * x ^ 2) := by
      gcongr
    have h3 : 8 * d * ‖lam‖ * ((a * x) ^ 2 / 4) ≤ 8 * d * ‖lam‖ * ‖Q‖ ^ 2 := by gcongr
    nlinarith
  · have hn : ‖Q + 2 * ((a * x : ℝ) : ℂ)‖ ≤ 5 * ‖Q‖ := by
      calc ‖Q + 2 * ((a * x : ℝ) : ℂ)‖ ≤ ‖Q‖ + ‖2 * ((a * x : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = ‖Q‖ + 2 * (a * x) := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hax]; norm_num
        _ ≤ 5 * ‖Q‖ := by linarith
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hd, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, norm_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hQ3 : (a * x) ^ 3 / 8 ≤ ‖Q‖ ^ 3 := by
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ a * x / 2) hQlow 3
      nlinarith
    -- `d a² ‖V‖ ‖Q + 2ax‖ a² x⁴ ≤ 80 d |λ| ‖Q‖⁴`
    have k1 : d * a ^ 2 * ‖V‖ * ‖Q + 2 * ((a * x : ℝ) : ℂ)‖ * (a ^ 2 * x ^ 4) ≤
        d * a ^ 2 * ‖V‖ * (5 * ‖Q‖) * (a ^ 2 * x ^ 4) := by gcongr
    have k2 : d * a ^ 2 * ‖V‖ * (5 * ‖Q‖) * (a ^ 2 * x ^ 4) =
        5 * d * ‖Q‖ * (‖V‖ * (a * x)) * (a * x) ^ 3 := by ring
    have k3 : 5 * d * ‖Q‖ * (‖V‖ * (a * x)) * (a * x) ^ 3 ≤
        5 * d * ‖Q‖ * (2 * ‖lam‖) * (a * x) ^ 3 := by gcongr
    have k4 : 5 * d * ‖Q‖ * (2 * ‖lam‖) * (a * x) ^ 3 ≤
        5 * d * ‖Q‖ * (2 * ‖lam‖) * (8 * ‖Q‖ ^ 3) := by gcongr; linarith
    have k5 : 5 * d * ‖Q‖ * (2 * ‖lam‖) * (8 * ‖Q‖ ^ 3) = 80 * d * ‖lam‖ * ‖Q‖ ^ 4 := by
      ring
    linarith

lemma dominant_h_hasDerivAt (hd : 0 < d) (ha : 0 < a) (hlam : 16 * d * ‖lam‖ ≤ (a * X₀) ^ 2)
    (hX₀ : 0 < X₀) {x : ℝ} (hx : X₀ ≤ x) :
    HasDerivAt (fun x => (d : ℂ) * a * rootV a d lam x / rootQ a d lam x ^ 2)
      (-((d : ℂ) * a ^ 2 * rootV a d lam x * (rootQ a d lam x + 2 * ((a * x : ℝ) : ℂ)) /
        rootQ a d lam x ^ 4)) x := by
  have hQd := rootQ_hasDerivAt_low hd ha hlam hX₀ hx
  have hvd := rootV_hasDerivAt_low hd ha hlam hX₀ hx
  have hq0 := rootQ_ne_zero_low hd ha hlam hX₀ hx
  have k := (hvd.const_mul ((d : ℂ) * a)).div (hQd.pow 2) (pow_ne_zero 2 hq0)
  refine (k.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  simp only [Pi.pow_apply]
  field_simp
  push_cast
  ring

/-- `∫_{x₁}^x t^{-3} ≤ 1/(2x₁²)`. -/
lemma integral_inv_cube_le {x₁ x : ℝ} (hx₁ : 0 < x₁) (hx : x₁ ≤ x) :
    ∫ t in x₁..x, 1 / t ^ 3 ≤ 1 / (2 * x₁ ^ 2) := by
  have hd : ∀ t ∈ uIcc x₁ x, HasDerivAt (fun t : ℝ => -(1 / (2 * t ^ 2))) (1 / t ^ 3) t := by
    intro t ht
    rw [uIcc_of_le hx] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hx₁ ht.1
    have := ((hasDerivAt_pow 2 t).const_mul 2).inv (by positivity) |>.neg
    refine (this.congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp [one_div])
    field_simp
    ring
  have hint : IntervalIntegrable (fun t : ℝ => 1 / t ^ 3) volume x₁ x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx]
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx₁ ht.1
    apply ContinuousAt.continuousWithinAt
    have : t ≠ 0 := ht0.ne'
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hx0 : 0 < x := lt_of_lt_of_le hx₁ hx
  have : 0 ≤ 1 / (2 * x ^ 2) := by positivity
  linarith

end DominantBounds

section DominantFirst

variable {a d : ℝ} {lam : ℂ}

/-- The integrating factor `J = e^{-ay²/(4d)}e^{-Ψ}/g` (`Ψ' = Q/(2d)`) of the dominant error
equation: `J' = -(Q/d + e)J`. -/
lemma dominant_factor_exists {g g1 : ℝ → ℂ} {X₁ : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hlam : 16 * d * ‖lam‖ ≤ (a * X₁) ^ 2) (hX₁ : 0 < X₁)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hgnz : ∀ x, X₁ ≤ x → g x ≠ 0) :
    ∃ J : ℝ → ℂ, (∀ y, X₁ ≤ y → HasDerivAt J (-(rootQ a d lam y / d +
        (g1 y / g y - rootV a d lam y)) * J y) y) ∧ (∀ y, X₁ ≤ y → J y ≠ 0) := by
  have hQcont : ContinuousOn (rootQ a d lam) (Ici X₁) := rootQ_continuousOn_low hd ha hlam hX₁
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → ℂ,
      Ψ = fun y => ∫ t in X₁..y, rootQ a d lam (max X₁ t) / (2 * d) := ⟨_, rfl⟩
  have hΨd : ∀ y, HasDerivAt Ψ (rootQ a d lam (max X₁ y) / (2 * d)) y := fun y => by
    rw [hΨ]
    exact (((clamp_continuous hQcont).div_const _).integral_hasStrictDerivAt X₁ y).hasDerivAt
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨fun y => Complex.exp (((-(a * y ^ 2 / (4 * d)) : ℝ) : ℂ)) * Complex.exp (-Ψ y) / g y,
    ?_, ?_⟩
  · intro y hy
    have hq : HasDerivAt (fun y : ℝ => -(a * y ^ 2 / (4 * d))) (-(a * y / (2 * d))) y := by
      have := (((hasDerivAt_pow 2 y).const_mul a).div_const (4 * d)).neg
      refine this.congr_deriv ?_
      field_simp; ring
    have hΨy : HasDerivAt Ψ (rootQ a d lam y / (2 * d)) y := by
      have := hΨd y; rwa [max_eq_right hy] at this
    have k := ((hq.ofReal_comp.cexp).mul hΨy.neg.cexp).div (hg y) (hgnz y hy)
    refine (k.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hgy := hgnz y hy
    simp only [Pi.mul_apply, Pi.neg_apply]
    unfold rootV
    push_cast
    field_simp
    ring
  · intro y hy
    exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) (hgnz y hy)

lemma dominant_forcing_small (ha : 0 < a) (hd : 0 < d) {X₁ x : ℝ} (hX₁ : 0 < X₁)
    (hlam2 : 2048 * d ^ 2 * ‖lam‖ ≤ a ^ 3 * X₁ ^ 4) (hx : X₁ ≤ x) :
    64 * d * ‖lam‖ / (a ^ 2 * x ^ 3) ≤ a * x / (32 * d) := by
  have hx0 : 0 < x := lt_of_lt_of_le hX₁ hx
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : X₁ ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ hX₁.le hx 4
  have : a ^ 3 * X₁ ^ 4 ≤ a ^ 3 * x ^ 4 := mul_le_mul_of_nonneg_left h4 (by positivity)
  have e1 : 64 * d * ‖lam‖ * (32 * d) = 2048 * d ^ 2 * ‖lam‖ := by ring
  have e2 : a * x * (a ^ 2 * x ^ 3) = a ^ 3 * x ^ 4 := by ring
  rw [e1, e2]
  linarith

set_option maxHeartbeats 1000000 in
/-- **The forward first-order estimate on the dominant branch**: if
`|g'/g - w₊| ≤ ax₁/(32d)` at `x₁` and `g ≠ 0` on `[x₁, ∞)`, then on `[x₁, ∞)`
`|g'/g - w₊| ≤ ax/(16d)` and `|g'/g - w₊| ≤ |e(x₁)|e^{-c(x² - x₁²)/2} + 64d|λ|/(a²x³)`,
`c = a/(8d)`. -/
theorem dominant_first_order {g g1 g2 : ℝ → ℂ} {X₁ : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hX₁ : 0 < X₁) (haX : 48 * d ≤ a * X₁ ^ 2) (hlam : 16 * d * ‖lam‖ ≤ (a * X₁) ^ 2)
    (hlam2 : 2048 * d ^ 2 * ‖lam‖ ≤ a ^ 3 * X₁ ^ 4)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hode : ∀ x, X₁ ≤ x → (d : ℂ) * g2 x + (a * x : ℝ) * g1 x = lam * g x)
    (hgnz : ∀ x, X₁ ≤ x → g x ≠ 0)
    (he1 : ‖g1 X₁ / g X₁ - rootV a d lam X₁‖ ≤ a * X₁ / (32 * d)) :
    ∀ x, X₁ ≤ x → ‖g1 x / g x - rootV a d lam x‖ ≤ a * x / (16 * d) ∧
      ‖g1 x / g x - rootV a d lam x‖ ≤ ‖g1 X₁ / g X₁ - rootV a d lam X₁‖ *
          Real.exp (-(a / (8 * d) * (x ^ 2 - X₁ ^ 2) / 2)) + 64 * d * ‖lam‖ / (a ^ 2 * x ^ 3) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℂ, Q = rootQ a d lam := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℂ, w = rootV a d lam := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ → ℂ, e = fun x => g1 x / g x - w x := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, f = fun x => (a : ℂ) * w x / Q x := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ → ℂ, ω = fun x => Q x / d + e x := ⟨_, rfl⟩
  have hgoal : ∀ x, g1 x / g x - rootV a d lam x = e x := by intro x; rw [he, hw]
  simp only [hgoal] at he1 ⊢
  obtain ⟨J, hJd, hJ0⟩ := dominant_factor_exists hd ha hlam hX₁ hg hgnz
  have hJd' : ∀ y, X₁ ≤ y → HasDerivAt J (-(ω y) * J y) y := by
    intro y hy; rw [hω, he, hw, hQ]; exact hJd y hy
  have hed : ∀ y, X₁ ≤ y → HasDerivAt e (-(ω y) * e y + f y) y := by
    intro y hy
    have k := dominant_error_hasDerivAt (X₀ := X₁) hd ha hlam hX₁ hy (hg y) (hg1 y) (hgnz y hy)
      (hode y hy)
    rw [hω, he, hf, hw, hQ]
    exact k
  have hfb : ∀ y, X₁ ≤ y → ‖f y‖ ≤ 4 * ‖lam‖ / (a * y ^ 2) := fun y hy => by
    rw [hf, hw, hQ]; exact (dominant_bounds hd ha hlam hX₁ hy).1
  have hQre : ∀ y, X₁ ≤ y → a * y / 4 ≤ (Q y).re := fun y hy => by
    rw [hQ]; exact (dominant_facts hd ha hlam hX₁ hy).2.2.1
  have hfc : ∀ y, X₁ ≤ y → ContinuousAt f y := by
    intro y hy
    rw [hf]
    have hq0 : Q y ≠ 0 := by rw [hQ]; exact rootQ_ne_zero_low hd ha hlam hX₁ hy
    have hwc : ContinuousAt w y := by
      rw [hw]; exact (rootV_hasDerivAt_low hd ha hlam hX₁ hy).continuousAt
    have hQc : ContinuousAt Q y := by
      rw [hQ]; exact (rootQ_hasDerivAt_low hd ha hlam hX₁ hy).continuousAt
    exact (continuousAt_const.mul hwc).div hQc hq0
  have hωre : ∀ y, X₁ ≤ y → ‖e y‖ ≤ a * y / (8 * d) → a / (8 * d) * y ≤ (ω y).re := by
    intro y hy hey
    rw [hω]
    have h1 : (Q y / d + e y).re = (Q y).re / d + (e y).re := by
      rw [Complex.add_re, Complex.div_ofReal_re]
    have h2 : -‖e y‖ ≤ (e y).re := (abs_le.mp (Complex.abs_re_le_norm (e y))).1
    have h3 : a * y / 4 / d ≤ (Q y).re / d := div_le_div_of_nonneg_right (hQre y hy) hd.le
    have h4 : a / (8 * d) * y = a * y / 4 / d - a * y / (8 * d) := by field_simp; ring
    rw [h1, h4]
    linarith
  have hc : 0 < a / (8 * d) := by positivity
  have hstep : ∀ x, X₁ ≤ x → (∀ y ∈ Icc X₁ x, ‖e y‖ ≤ a * y / (8 * d)) →
      ‖e x‖ ≤ ‖e X₁‖ * Real.exp (-(a / (8 * d) * (x ^ 2 - X₁ ^ 2) / 2)) +
        64 * d * ‖lam‖ / (a ^ 2 * x ^ 3) := by
    intro x hx hb
    have hx0 : 0 < x := lt_of_lt_of_le hX₁ hx
    have hv := vc_forward_gauss (e := e) (ω := ω) (f := f) (J := J) (c := a / (8 * d)) hx
      (fun y hy => hed y hy.1) (fun y hy => hJd' y hy.1) (fun y hy => hJ0 y hy.1)
      (fun y hy => (hfc y hy.1).continuousWithinAt) (fun y hy => hωre y hy.1 (hb y hy))
    have hint : ∫ t in X₁..x, Real.exp (-(a / (8 * d) * (x ^ 2 - t ^ 2) / 2)) * ‖f t‖ ≤
        ∫ t in X₁..x, 4 * ‖lam‖ / a *
          (Real.exp (-(a / (8 * d) * (x ^ 2 - t ^ 2) / 2)) * (1 / t ^ 2)) := by
      apply intervalIntegral.integral_mono_on hx
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hx]
        exact (by fun_prop : Continuous fun t =>
          Real.exp (-(a / (8 * d) * (x ^ 2 - t ^ 2) / 2))).continuousOn.mul
          (fun t ht => (hfc t ht.1).norm.continuousWithinAt)
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hx]
        intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le hX₁ ht.1
        apply ContinuousAt.continuousWithinAt
        have : t ≠ 0 := ht0.ne'
        fun_prop (disch := positivity)
      · intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le hX₁ ht.1
        have hE := Real.exp_pos (-(a / (8 * d) * (x ^ 2 - t ^ 2) / 2))
        have := hfb t ht.1
        calc Real.exp (-(a / (8 * d) * (x ^ 2 - t ^ 2) / 2)) * ‖f t‖ ≤
            Real.exp (-(a / (8 * d) * (x ^ 2 - t ^ 2) / 2)) * (4 * ‖lam‖ / (a * t ^ 2)) :=
              mul_le_mul_of_nonneg_left this hE.le
          _ = 4 * ‖lam‖ / a * (Real.exp (-(a / (8 * d) * (x ^ 2 - t ^ 2) / 2)) * (1 / t ^ 2)) := by
              field_simp
    rw [intervalIntegral.integral_const_mul] at hint
    have hmills := mills_forward 2 hX₁ hx hc (by
      have : a / (8 * d) * X₁ ^ 2 = a * X₁ ^ 2 / (8 * d) := by ring
      rw [this, le_div_iff₀ (by positivity)]
      push_cast
      linarith)
    have hlam0 : 0 ≤ 4 * ‖lam‖ / a := by positivity
    have hfin : 4 * ‖lam‖ / a * (2 / (a / (8 * d) * x ^ (2 + 1))) = 64 * d * ‖lam‖ / (a ^ 2 * x ^ 3) := by
      field_simp
      ring
    have := mul_le_mul_of_nonneg_left hmills hlam0
    rw [hfin] at this
    linarith
  -- the bootstrap
  have hboot : ∀ x, X₁ ≤ x → ∀ y ∈ Icc X₁ x, ‖e y‖ ≤ a * y / (8 * d) := by
    intro x hx
    have hfe := first_exit_bootstrap (e := fun s => e (X₁ + s)) (q := fun s => X₁ + s)
      (X := x - X₁) (B := a / (8 * d)) (by linarith) hc
      (fun s hs => (hed (X₁ + s) (by linarith [hs.1])).continuousAt.comp
        (continuous_const.add continuous_id).continuousAt |>.continuousWithinAt)
      (continuous_const.add continuous_id).continuousOn
      (fun s hs => by linarith [hs.1]) (by
        simp only [add_zero]
        have : a * X₁ / (32 * d) < a / (8 * d) * X₁ := by
          rw [div_lt_iff₀ (by positivity)]
          have : a / (8 * d) * X₁ * (32 * d) = 4 * (a * X₁) := by field_simp; ring
          rw [this]; nlinarith [mul_pos ha hX₁]
        exact lt_of_le_of_lt he1 this) (by
        intro s hs hprev
        have hb : ∀ y ∈ Icc X₁ (X₁ + s), ‖e y‖ ≤ a * y / (8 * d) := by
          intro y hy
          have := hprev (y - X₁) ⟨by linarith [hy.1], by linarith [hy.2]⟩
          simp only [add_sub_cancel] at this
          have e1 : a / (8 * d) * y = a * y / (8 * d) := by ring
          rw [e1] at this
          exact this
        have hst := hstep (X₁ + s) (by linarith [hs.1]) hb
        have hE : Real.exp (-(a / (8 * d) * ((X₁ + s) ^ 2 - X₁ ^ 2) / 2)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ a / (8 * d) * ((X₁ + s) ^ 2 - X₁ ^ 2) / 2 := by
            apply div_nonneg _ (by norm_num)
            apply mul_nonneg hc.le
            nlinarith [hs.1]
          linarith
        have hfs := dominant_forcing_small ha hd hX₁ hlam2 (x := X₁ + s) (by linarith [hs.1])
        have h1 : ‖e X₁‖ * Real.exp (-(a / (8 * d) * ((X₁ + s) ^ 2 - X₁ ^ 2) / 2)) ≤
            a * (X₁ + s) / (32 * d) := by
          calc _ ≤ ‖e X₁‖ * 1 := mul_le_mul_of_nonneg_left hE (norm_nonneg _)
            _ ≤ a * X₁ / (32 * d) := by rw [mul_one]; exact he1
            _ ≤ a * (X₁ + s) / (32 * d) := by
                apply div_le_div_of_nonneg_right _ (by positivity)
                nlinarith [hs.1]
        have e2 : a / (8 * d) / 2 * (X₁ + s) = a * (X₁ + s) / (32 * d) + a * (X₁ + s) / (32 * d) := by
          field_simp; ring
        rw [e2]
        linarith)
    intro y hy
    have := hfe (y - X₁) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simp only [add_sub_cancel] at this
    have e1 : a / (8 * d) * y = a * y / (8 * d) := by ring
    rw [e1] at this
    exact this
  intro x hx
  have hst := hstep x hx (hboot x hx)
  refine ⟨?_, hst⟩
  have hE : Real.exp (-(a / (8 * d) * (x ^ 2 - X₁ ^ 2) / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ a / (8 * d) * (x ^ 2 - X₁ ^ 2) / 2 := by
      apply div_nonneg _ (by norm_num)
      apply mul_nonneg hc.le
      nlinarith
    linarith
  have hfs := dominant_forcing_small ha hd hX₁ hlam2 hx
  have h1 : ‖e X₁‖ * Real.exp (-(a / (8 * d) * (x ^ 2 - X₁ ^ 2) / 2)) ≤ a * x / (32 * d) := by
    calc _ ≤ ‖e X₁‖ * 1 := mul_le_mul_of_nonneg_left hE (norm_nonneg _)
      _ ≤ a * X₁ / (32 * d) := by rw [mul_one]; exact he1
      _ ≤ a * x / (32 * d) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith
  have e2 : a * x / (16 * d) = a * x / (32 * d) + a * x / (32 * d) := by field_simp; ring
  rw [e2]
  linarith

end DominantFirst

section DominantSecond

variable {a d : ℝ} {lam : ℂ}

/-- The forcing of the second-order dominant error, pointwise. -/
lemma dominant_forcing_bound {e h k : ℂ} {L ε₁ E t a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (ht : 0 < t) (hL : 0 ≤ L) (hsmall : 16 * d * L ≤ (a * t) ^ 2)
    (he : ‖e‖ ≤ ε₁ * E + 64 * d * L / (a ^ 2 * t ^ 3)) (hε₁ : 0 ≤ ε₁) (hE : 0 ≤ E)
    (hh : ‖h‖ ≤ 8 * d * L / (a ^ 2 * t ^ 3)) (hk : ‖k‖ ≤ 80 * d * L / (a ^ 2 * t ^ 4)) :
    ‖k - e * h‖ ≤ 112 * d * L / a ^ 2 * (1 / t ^ 4) + 8 * d * L * ε₁ / a ^ 2 * E * (1 / t ^ 3) := by
  have h1 : ‖e * h‖ ≤ (ε₁ * E + 64 * d * L / (a ^ 2 * t ^ 3)) * (8 * d * L / (a ^ 2 * t ^ 3)) := by
    rw [norm_mul]; exact mul_le_mul he hh (norm_nonneg _) (by positivity)
  have h2 : 64 * d * L / (a ^ 2 * t ^ 3) * (8 * d * L / (a ^ 2 * t ^ 3)) ≤
      32 * d * L / a ^ 2 * (1 / t ^ 4) := by
    have e1 : 64 * d * L / (a ^ 2 * t ^ 3) * (8 * d * L / (a ^ 2 * t ^ 3)) =
        32 * d * L / a ^ 2 * (1 / t ^ 4) * (16 * d * L / (a * t) ^ 2) := by
      field_simp; ring
    rw [e1]
    apply mul_le_of_le_one_right (by positivity)
    rw [div_le_one (by positivity)]
    exact hsmall
  have e2 : (ε₁ * E + 64 * d * L / (a ^ 2 * t ^ 3)) * (8 * d * L / (a ^ 2 * t ^ 3)) =
      8 * d * L * ε₁ / a ^ 2 * E * (1 / t ^ 3) +
        64 * d * L / (a ^ 2 * t ^ 3) * (8 * d * L / (a ^ 2 * t ^ 3)) := by
    field_simp
  have e3 : 80 * d * L / (a ^ 2 * t ^ 4) = 80 * d * L / a ^ 2 * (1 / t ^ 4) := by
    field_simp
  have e4 : 112 * d * L / a ^ 2 * (1 / t ^ 4) =
      80 * d * L / a ^ 2 * (1 / t ^ 4) + 32 * d * L / a ^ 2 * (1 / t ^ 4) := by ring
  calc ‖k - e * h‖ ≤ ‖k‖ + ‖e * h‖ := norm_sub_le _ _
    _ ≤ 80 * d * L / (a ^ 2 * t ^ 4) +
        (ε₁ * E + 64 * d * L / (a ^ 2 * t ^ 3)) * (8 * d * L / (a ^ 2 * t ^ 3)) := add_le_add hk h1
    _ ≤ _ := by rw [e2, e3, e4]; linarith

set_option maxHeartbeats 2000000 in
/-- **The forward second-order estimate on the dominant branch.** Under the hypotheses of
`dominant_first_order` and `80d ≤ ax₁²`, the error `ε = g'/g - w₊ - h₊`, `h₊ = d·a·w₊/Q²`,
satisfies on `[x₁, ∞)`
`|ε(x)| ≤ (|ε(x₁)| + 4d|λ||e(x₁)|/(a²x₁²))e^{-c(x² - x₁²)/2} + 1792d²|λ|/(a³x⁵)`,
`c = a/(8d)`. -/
theorem dominant_second_order {g g1 g2 : ℝ → ℂ} {X₁ : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hX₁ : 0 < X₁) (haX : 80 * d ≤ a * X₁ ^ 2) (hlam : 16 * d * ‖lam‖ ≤ (a * X₁) ^ 2)
    (hlam2 : 2048 * d ^ 2 * ‖lam‖ ≤ a ^ 3 * X₁ ^ 4)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hode : ∀ x, X₁ ≤ x → (d : ℂ) * g2 x + (a * x : ℝ) * g1 x = lam * g x)
    (hgnz : ∀ x, X₁ ≤ x → g x ≠ 0)
    (he1 : ‖g1 X₁ / g X₁ - rootV a d lam X₁‖ ≤ a * X₁ / (32 * d)) :
    ∀ x, X₁ ≤ x →
      ‖(g1 x / g x - rootV a d lam x) - (d : ℂ) * a * rootV a d lam x / rootQ a d lam x ^ 2‖ ≤
        (‖(g1 X₁ / g X₁ - rootV a d lam X₁) -
            (d : ℂ) * a * rootV a d lam X₁ / rootQ a d lam X₁ ^ 2‖ +
          4 * d * ‖lam‖ * ‖g1 X₁ / g X₁ - rootV a d lam X₁‖ / (a ^ 2 * X₁ ^ 2)) *
          Real.exp (-(a / (8 * d) * (x ^ 2 - X₁ ^ 2) / 2)) +
        1792 * d ^ 2 * ‖lam‖ / (a ^ 3 * x ^ 5) := by
  have hfo := dominant_first_order ha hd hX₁ (by linarith) hlam hlam2 hg hg1 hode hgnz he1
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℂ, Q = rootQ a d lam := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℂ, w = rootV a d lam := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ → ℂ, e = fun x => g1 x / g x - w x := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, f = fun x => (a : ℂ) * w x / Q x := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ → ℂ, ω = fun x => Q x / d + e x := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℂ, h = fun x => (d : ℂ) * a * w x / Q x ^ 2 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℂ,
      k = fun x => (d : ℂ) * a ^ 2 * w x * (Q x + 2 * ((a * x : ℝ) : ℂ)) / Q x ^ 4 := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℂ, φ = fun x => k x - e x * h x := ⟨_, rfl⟩
  have hgoal1 : ∀ x, g1 x / g x - rootV a d lam x = e x := by intro x; rw [he, hw]
  have hgoal2 : ∀ x, e x - (d : ℂ) * a * rootV a d lam x / rootQ a d lam x ^ 2 = e x - h x := by
    intro x; rw [hh, hw, hQ]
  simp only [hgoal1, hgoal2] at hfo ⊢
  obtain ⟨J, hJd, hJ0⟩ := dominant_factor_exists hd ha hlam hX₁ hg hgnz
  have hJd' : ∀ y, X₁ ≤ y → HasDerivAt J (-(ω y) * J y) y := by
    intro y hy; rw [hω, he, hw, hQ]; exact hJd y hy
  have hed : ∀ y, X₁ ≤ y → HasDerivAt e (-(ω y) * e y + f y) y := by
    intro y hy
    have k := dominant_error_hasDerivAt (X₀ := X₁) hd ha hlam hX₁ hy (hg y) (hg1 y) (hgnz y hy)
      (hode y hy)
    rw [hω, he, hf, hw, hQ]
    exact k
  have hQ0 : ∀ y, X₁ ≤ y → Q y ≠ 0 := fun y hy => by
    rw [hQ]; exact rootQ_ne_zero_low hd ha hlam hX₁ hy
  have hhd : ∀ y, X₁ ≤ y → HasDerivAt h (-(k y)) y := fun y hy => by
    rw [hh, hk, hw, hQ]; exact dominant_h_hasDerivAt hd ha hlam hX₁ hy
  have hεd : ∀ y, X₁ ≤ y → HasDerivAt (fun x => e x - h x) (-(ω y) * (e y - h y) + φ y) y := by
    intro y hy
    refine ((hed y hy).sub (hhd y hy)).congr_deriv ?_
    have hq0 := hQ0 y hy
    rw [hω, hφ, hh, hf]
    field_simp
    ring
  have hQre : ∀ y, X₁ ≤ y → a * y / 4 ≤ (Q y).re := fun y hy => by
    rw [hQ]; exact (dominant_facts hd ha hlam hX₁ hy).2.2.1
  have hc : 0 < a / (8 * d) := by positivity
  have hωre : ∀ y, X₁ ≤ y → a / (8 * d) * y ≤ (ω y).re := by
    intro y hy
    rw [hω]
    have hey : ‖e y‖ ≤ a * y / (16 * d) := (hfo y hy).1
    have h1 : (Q y / d + e y).re = (Q y).re / d + (e y).re := by
      rw [Complex.add_re, Complex.div_ofReal_re]
    have h2 : -‖e y‖ ≤ (e y).re := (abs_le.mp (Complex.abs_re_le_norm (e y))).1
    have h3 : a * y / 4 / d ≤ (Q y).re / d := div_le_div_of_nonneg_right (hQre y hy) hd.le
    have hy0 : 0 < y := lt_of_lt_of_le hX₁ hy
    have h4 : a / (8 * d) * y ≤ a * y / 4 / d - a * y / (16 * d) := by
      have : a * y / 4 / d - a * y / (16 * d) - a / (8 * d) * y = a * y / (16 * d) := by
        field_simp; ring
      have : 0 ≤ a * y / (16 * d) := by positivity
      linarith
    rw [h1]
    linarith
  have hφc : ∀ y, X₁ ≤ y → ContinuousAt φ y := by
    intro y hy
    rw [hφ]
    have hq0 := hQ0 y hy
    have hwc : ContinuousAt w y := by
      rw [hw]; exact (rootV_hasDerivAt_low hd ha hlam hX₁ hy).continuousAt
    have hQc : ContinuousAt Q y := by
      rw [hQ]; exact (rootQ_hasDerivAt_low hd ha hlam hX₁ hy).continuousAt
    have hkc : ContinuousAt k y := by
      rw [hk]
      exact ((continuousAt_const.mul hwc).mul (hQc.add (continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.mul continuousAt_id))))).div (hQc.pow 4) (pow_ne_zero 4 hq0)
    exact hkc.sub ((hed y hy).continuousAt.mul (hhd y hy).continuousAt)
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le hX₁ hx
  set ε₁ := ‖e X₁‖ with hε₁
  set c := a / (8 * d) with hcdef
  have hv := vc_forward_gauss (e := fun x => e x - h x) (ω := ω) (f := φ) (J := J) (c := c) hx
    (fun y hy => hεd y hy.1) (fun y hy => hJd' y hy.1) (fun y hy => hJ0 y hy.1)
    (fun y hy => (hφc y hy.1).continuousWithinAt) (fun y hy => hωre y hy.1)
  -- pointwise bound for the integrand
  have hpt : ∀ t ∈ Icc X₁ x, Real.exp (-(c * (x ^ 2 - t ^ 2) / 2)) * ‖φ t‖ ≤
      112 * d * ‖lam‖ / a ^ 2 * (Real.exp (-(c * (x ^ 2 - t ^ 2) / 2)) * (1 / t ^ 4)) +
        8 * d * ‖lam‖ * ε₁ / a ^ 2 * Real.exp (-(c * (x ^ 2 - X₁ ^ 2) / 2)) * (1 / t ^ 3) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hX₁ ht.1
    have hsm : 16 * d * ‖lam‖ ≤ (a * t) ^ 2 := by
      have : (a * X₁) ^ 2 ≤ (a * t) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        exact mul_le_mul_of_nonneg_left ht.1 ha.le
      linarith
    obtain ⟨-, hhb, hkb⟩ := dominant_bounds hd ha hlam hX₁ ht.1
    have hb := dominant_forcing_bound (e := e t) (h := h t) (k := k t)
      (E := Real.exp (-(c * (t ^ 2 - X₁ ^ 2) / 2))) ha hd ht0 (norm_nonneg _) hsm
      (hfo t ht.1).2 (norm_nonneg _) (Real.exp_pos _).le
      (by rw [hh, hw, hQ]; exact hhb) (by rw [hk, hw, hQ]; exact hkb)
    rw [hφ]
    have hE := Real.exp_pos (-(c * (x ^ 2 - t ^ 2) / 2))
    have hmul := mul_le_mul_of_nonneg_left hb hE.le
    have hexp : Real.exp (-(c * (x ^ 2 - t ^ 2) / 2)) * Real.exp (-(c * (t ^ 2 - X₁ ^ 2) / 2)) =
        Real.exp (-(c * (x ^ 2 - X₁ ^ 2) / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(c * (x ^ 2 - t ^ 2) / 2)) * ‖k t - e t * h t‖ ≤
        Real.exp (-(c * (x ^ 2 - t ^ 2) / 2)) * (112 * d * ‖lam‖ / a ^ 2 * (1 / t ^ 4) +
          8 * d * ‖lam‖ * ε₁ / a ^ 2 * Real.exp (-(c * (t ^ 2 - X₁ ^ 2) / 2)) * (1 / t ^ 3)) := hmul
      _ = 112 * d * ‖lam‖ / a ^ 2 * (Real.exp (-(c * (x ^ 2 - t ^ 2) / 2)) * (1 / t ^ 4)) +
          8 * d * ‖lam‖ * ε₁ / a ^ 2 * (Real.exp (-(c * (x ^ 2 - t ^ 2) / 2)) *
            Real.exp (-(c * (t ^ 2 - X₁ ^ 2) / 2))) * (1 / t ^ 3) := by ring
      _ = _ := by rw [hexp]
  have hcont4 : ContinuousOn (fun t => Real.exp (-(c * (x ^ 2 - t ^ 2) / 2)) * (1 / t ^ 4))
      (Icc X₁ x) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hX₁ ht.1
    apply ContinuousAt.continuousWithinAt
    have : t ≠ 0 := ht0.ne'
    fun_prop (disch := positivity)
  have hcont3 : ContinuousOn (fun t : ℝ => 1 / t ^ 3) (Icc X₁ x) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hX₁ ht.1
    apply ContinuousAt.continuousWithinAt
    have : t ≠ 0 := ht0.ne'
    fun_prop (disch := positivity)
  have hi4 : IntervalIntegrable (fun t => Real.exp (-(c * (x ^ 2 - t ^ 2) / 2)) * (1 / t ^ 4))
      volume X₁ x := (hcont4.mono (by rw [uIcc_of_le hx])).intervalIntegrable
  have hi3 : IntervalIntegrable (fun t : ℝ => 1 / t ^ 3) volume X₁ x :=
    (hcont3.mono (by rw [uIcc_of_le hx])).intervalIntegrable
  have hint : ∫ t in X₁..x, Real.exp (-(c * (x ^ 2 - t ^ 2) / 2)) * ‖φ t‖ ≤
      ∫ t in X₁..x, (112 * d * ‖lam‖ / a ^ 2 *
          (Real.exp (-(c * (x ^ 2 - t ^ 2) / 2)) * (1 / t ^ 4)) +
        8 * d * ‖lam‖ * ε₁ / a ^ 2 * Real.exp (-(c * (x ^ 2 - X₁ ^ 2) / 2)) * (1 / t ^ 3)) := by
    apply intervalIntegral.integral_mono_on hx
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hx]
      exact (by fun_prop : Continuous fun t =>
        Real.exp (-(c * (x ^ 2 - t ^ 2) / 2))).continuousOn.mul
        (fun t ht => (hφc t ht.1).norm.continuousWithinAt)
    · exact (hi4.const_mul _).add (hi3.const_mul _)
    · exact hpt
  rw [intervalIntegral.integral_add (hi4.const_mul _) (hi3.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  have hm4 := mills_forward 4 hX₁ hx hc (by
    have : c * X₁ ^ 2 = a * X₁ ^ 2 / (8 * d) := by rw [hcdef]; ring
    rw [this, le_div_iff₀ (by positivity)]
    push_cast
    linarith)
  have hm3 := integral_inv_cube_le hX₁ hx
  have hA : 0 ≤ 112 * d * ‖lam‖ / a ^ 2 := by positivity
  have hB : 0 ≤ 8 * d * ‖lam‖ * ε₁ / a ^ 2 * Real.exp (-(c * (x ^ 2 - X₁ ^ 2) / 2)) := by
    positivity
  have k1 := mul_le_mul_of_nonneg_left hm4 hA
  have k2 := mul_le_mul_of_nonneg_left hm3 hB
  have f1 : 112 * d * ‖lam‖ / a ^ 2 * (2 / (c * x ^ (4 + 1))) =
      1792 * d ^ 2 * ‖lam‖ / (a ^ 3 * x ^ 5) := by
    rw [hcdef]; field_simp; ring
  have f2 : 8 * d * ‖lam‖ * ε₁ / a ^ 2 * Real.exp (-(c * (x ^ 2 - X₁ ^ 2) / 2)) *
      (1 / (2 * X₁ ^ 2)) = 4 * d * ‖lam‖ * ε₁ / (a ^ 2 * X₁ ^ 2) *
        Real.exp (-(c * (x ^ 2 - X₁ ^ 2) / 2)) := by
    field_simp; ring
  rw [f1] at k1
  rw [f2] at k2
  have f3 : (‖e X₁ - h X₁‖ + 4 * d * ‖lam‖ * ε₁ / (a ^ 2 * X₁ ^ 2)) *
      Real.exp (-(c * (x ^ 2 - X₁ ^ 2) / 2)) = ‖e X₁ - h X₁‖ *
        Real.exp (-(c * (x ^ 2 - X₁ ^ 2) / 2)) + 4 * d * ‖lam‖ * ε₁ / (a ^ 2 * X₁ ^ 2) *
        Real.exp (-(c * (x ^ 2 - X₁ ^ 2) / 2)) := by ring
  rw [f3]
  linarith

end DominantSecond

section DominantAlgebra

/-- **The algebra of the dominant branch.** With `Q² = X² + 4dλ`, `X/2 ≤ |Q| ≤ 2X`,
`|Q + X| ≥ X`, the dominant root `w₊ = 2λ/(Q + X)` and the quasi-static correction satisfy
`|w₊ - λ/X + dλ²/X³| ≤ 12d²|λ|³/X⁵` and `|d·w₊/Q² - dλ/X³| ≤ 160d²|λ|²/X⁵`. -/
lemma dominant_root_algebra {Q lam : ℂ} {X d : ℝ} (hX : 0 < X) (hd : 0 < d)
    (hsq : Q ^ 2 = (X : ℂ) ^ 2 + 4 * d * lam)
    (hQlow : X / 2 ≤ ‖Q‖) (hQup : ‖Q‖ ≤ 2 * X) (hQX : X ≤ ‖Q + X‖) :
    ‖2 * lam / (Q + X) - lam / X + d * lam ^ 2 / X ^ 3‖ ≤ 12 * d ^ 2 * ‖lam‖ ^ 3 / X ^ 5 ∧
    ‖(d : ℂ) * (2 * lam / (Q + X)) / Q ^ 2 - d * lam / X ^ 3‖ ≤
      160 * d ^ 2 * ‖lam‖ ^ 2 / X ^ 5 := by
  set s := Q + (X : ℂ) with hsdef
  have hs0 : s ≠ 0 := by intro h0; rw [h0, norm_zero] at hQX; linarith
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hQ0 : Q ≠ 0 := by intro h0; rw [h0, norm_zero] at hQlow; linarith
  have hsn : X ≤ ‖s‖ := hQX
  have hsp : 0 < ‖s‖ := by linarith
  have hL := norm_nonneg lam
  constructor
  · have hs2 : s * (s - 2 * X) = 4 * d * lam := by rw [hsdef]; linear_combination hsq
    have iden : 2 * lam / s - lam / X + d * lam ^ 2 / X ^ 3 =
        4 * d ^ 2 * lam ^ 3 * (s + 2 * X) / (X ^ 3 * s ^ 3) := by
      field_simp
      linear_combination (lam * (-s ^ 3 + (2 * (s ^ 2 - 2 * X * s) -
        (s * (s - 2 * X) - 4 * d * lam)) * (s + 2 * X)) / 4) * hs2
    rw [iden]
    have hn : ‖s + 2 * (X : ℂ)‖ ≤ 3 * ‖s‖ := by
      calc ‖s + 2 * (X : ℂ)‖ ≤ ‖s‖ + ‖2 * (X : ℂ)‖ := norm_add_le _ _
        _ = ‖s‖ + 2 * X := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX]; norm_num
        _ ≤ 3 * ‖s‖ := by linarith
    have hnorm : ‖4 * d ^ 2 * lam ^ 3 * (s + 2 * X) / (X ^ 3 * s ^ 3)‖ =
        4 * d ^ 2 * ‖lam‖ ^ 3 * ‖s + 2 * (X : ℂ)‖ / (X ^ 3 * ‖s‖ ^ 3) := by
      simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hX, abs_of_pos hd]
      norm_num
    rw [hnorm]
    calc 4 * d ^ 2 * ‖lam‖ ^ 3 * ‖s + 2 * (X : ℂ)‖ / (X ^ 3 * ‖s‖ ^ 3) ≤
        4 * d ^ 2 * ‖lam‖ ^ 3 * (3 * ‖s‖) / (X ^ 3 * ‖s‖ ^ 3) := by gcongr
      _ = 12 * d ^ 2 * ‖lam‖ ^ 3 / (X ^ 3 * ‖s‖ ^ 2) := by field_simp; ring
      _ ≤ 12 * d ^ 2 * ‖lam‖ ^ 3 / (X ^ 3 * X ^ 2) := by gcongr
      _ = 12 * d ^ 2 * ‖lam‖ ^ 3 / X ^ 5 := by ring
  · have hsQ : s * (Q - X) = 4 * d * lam := by rw [hsdef]; linear_combination hsq
    have iden : (d : ℂ) * (2 * lam / s) / Q ^ 2 - d * lam / X ^ 3 =
        -((d : ℂ) * lam * (Q - X) * (2 * X ^ 2 + 2 * X * Q + Q ^ 2)) / (s * Q ^ 2 * X ^ 3) := by
      have hQX0 : Q + (X : ℂ) ≠ 0 := by rw [← hsdef]; exact hs0
      rw [hsdef]
      field_simp
      ring
    rw [iden]
    have hQX' : ‖Q - X‖ = 4 * d * ‖lam‖ / ‖s‖ := by
      rw [eq_div_iff hsp.ne']
      have := congrArg norm hsQ
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd] at this
      norm_num at this
      linarith
    have hP : ‖2 * (X : ℂ) ^ 2 + 2 * X * Q + Q ^ 2‖ ≤ 10 * X ^ 2 := by
      calc ‖2 * (X : ℂ) ^ 2 + 2 * X * Q + Q ^ 2‖ ≤ ‖2 * (X : ℂ) ^ 2 + 2 * X * Q‖ + ‖Q ^ 2‖ :=
            norm_add_le _ _
        _ ≤ ‖2 * (X : ℂ) ^ 2‖ + ‖2 * (X : ℂ) * Q‖ + ‖Q ^ 2‖ := by
            gcongr; exact norm_add_le _ _
        _ = 2 * X ^ 2 + 2 * X * ‖Q‖ + ‖Q‖ ^ 2 := by
            rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos hX]
            norm_num
        _ ≤ 2 * X ^ 2 + 2 * X * (2 * X) + (2 * X) ^ 2 := by gcongr
        _ = 10 * X ^ 2 := by ring
    have hnorm : ‖-((d : ℂ) * lam * (Q - X) * (2 * X ^ 2 + 2 * X * Q + Q ^ 2)) /
        (s * Q ^ 2 * X ^ 3)‖ = d * ‖lam‖ * ‖Q - X‖ * ‖2 * (X : ℂ) ^ 2 + 2 * X * Q + Q ^ 2‖ /
          (‖s‖ * ‖Q‖ ^ 2 * X ^ 3) := by
      simp only [norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hX, abs_of_pos hd]
    rw [hnorm, hQX']
    have hQ2 : X ^ 2 / 4 ≤ ‖Q‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ X / 2) hQlow 2
      nlinarith
    calc d * ‖lam‖ * (4 * d * ‖lam‖ / ‖s‖) * ‖2 * (X : ℂ) ^ 2 + 2 * X * Q + Q ^ 2‖ /
          (‖s‖ * ‖Q‖ ^ 2 * X ^ 3) =
        4 * d ^ 2 * ‖lam‖ ^ 2 * ‖2 * (X : ℂ) ^ 2 + 2 * X * Q + Q ^ 2‖ /
          (‖s‖ ^ 2 * ‖Q‖ ^ 2 * X ^ 3) := by field_simp
      _ ≤ 4 * d ^ 2 * ‖lam‖ ^ 2 * (10 * X ^ 2) / (X ^ 2 * (X ^ 2 / 4) * X ^ 3) := by
          gcongr
      _ = 160 * d ^ 2 * ‖lam‖ ^ 2 / X ^ 5 := by field_simp; ring

/-- **The second-order dominant asymptotics** in the low regime: for `x ≥ X₀`,
`|w₊ + d·a·w₊/Q² - (λ/(ax) - dλ²/(a³x³) + dλ/(a²x³))| ≤ (12d²|λ|³ + 160ad²|λ|²)/(ax)⁵`. -/
lemma dominant_expansion {a d X₀ : ℝ} {lam : ℂ} (hd : 0 < d) (ha : 0 < a)
    (hlam : 16 * d * ‖lam‖ ≤ (a * X₀) ^ 2) (hX₀ : 0 < X₀) {x : ℝ} (hx : X₀ ≤ x) :
    ‖rootV a d lam x + (d : ℂ) * a * rootV a d lam x / rootQ a d lam x ^ 2 -
        (lam / (a * x : ℝ) - d * lam ^ 2 / ((a * x : ℝ) : ℂ) ^ 3 + d * a * lam / ((a * x : ℝ) : ℂ) ^ 3)‖
      ≤ (12 * d ^ 2 * ‖lam‖ ^ 3 + 160 * a * d ^ 2 * ‖lam‖ ^ 2) / (a * x) ^ 5 := by
  have hx0 : 0 < x := lt_of_lt_of_le hX₀ hx
  have hax : 0 < a * x := by positivity
  obtain ⟨hQlow, hQup, -, hQa, hV, -⟩ := dominant_facts hd ha hlam hX₀ hx
  obtain ⟨hsq, -, -, -⟩ := rootQ_facts_low (x := x) hd hlam hX₀.le hx
  unfold rootW at hsq
  have hsq' : rootQ a d lam x ^ 2 = ((a * x : ℝ) : ℂ) ^ 2 + 4 * d * lam := by
    rw [hsq]; push_cast; ring
  obtain ⟨h1, h2⟩ := dominant_root_algebra (X := a * x) hax hd hsq' hQlow hQup hQa
  rw [hV]
  set w := 2 * lam / (rootQ a d lam x + ((a * x : ℝ) : ℂ))
  have e : w + (d : ℂ) * a * w / rootQ a d lam x ^ 2 -
      (lam / (a * x : ℝ) - d * lam ^ 2 / ((a * x : ℝ) : ℂ) ^ 3 + d * a * lam / ((a * x : ℝ) : ℂ) ^ 3) =
      (w - lam / (a * x : ℝ) + d * lam ^ 2 / ((a * x : ℝ) : ℂ) ^ 3) +
        (a : ℂ) * ((d : ℂ) * w / rootQ a d lam x ^ 2 - d * lam / ((a * x : ℝ) : ℂ) ^ 3) := by
    ring
  rw [e]
  calc _ ≤ ‖w - lam / (a * x : ℝ) + d * lam ^ 2 / ((a * x : ℝ) : ℂ) ^ 3‖ +
        ‖(a : ℂ) * ((d : ℂ) * w / rootQ a d lam x ^ 2 - d * lam / ((a * x : ℝ) : ℂ) ^ 3)‖ :=
        norm_add_le _ _
    _ ≤ 12 * d ^ 2 * ‖lam‖ ^ 3 / (a * x) ^ 5 + a * (160 * d ^ 2 * ‖lam‖ ^ 2 / (a * x) ^ 5) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 ha.le)
    _ = _ := by ring

end DominantAlgebra

section Escape

variable {a d : ℝ} {lam : ℂ}

/-- `T = G·R·e^{at²/(2d)}` solves `T' = -pT + W`, `p = -at/d - 2R'/R`, `W` the Abel constant. -/
lemma escape_T_hasDerivAt {G G1 G2 R R1 R2 : ℝ → ℂ} {y₀ t : ℝ} (hd : 0 < d) (ht : y₀ ≤ t)
    (hG : ∀ x, HasDerivAt G (G1 x) x) (hG1 : ∀ x, HasDerivAt G1 (G2 x) x)
    (hR : ∀ x, HasDerivAt R (R1 x) x) (hR1 : ∀ x, HasDerivAt R1 (R2 x) x)
    (hodeG : ∀ x, y₀ ≤ x → (d : ℂ) * G2 x + (a * x : ℝ) * G1 x = lam * G x)
    (hodeR : ∀ x, y₀ ≤ x → (d : ℂ) * R2 x + (a * x : ℝ) * R1 x = lam * R x)
    (hRnz : R t ≠ 0) :
    HasDerivAt (fun t => G t * R t * Complex.exp ((a * t ^ 2 / (2 * d) : ℝ)))
      (-(-(((a * t / d : ℝ)) : ℂ) - 2 * (R1 t / R t)) *
          (G t * R t * Complex.exp ((a * t ^ 2 / (2 * d) : ℝ))) +
        (R y₀ * G1 y₀ - R1 y₀ * G y₀) * Complex.exp ((a * y₀ ^ 2 / (2 * d) : ℝ))) t := by
  have hab := abel_identity (g := R) (h := G) (c := lam) (a := a) hd ht
    (fun s _ => hR s) (fun s _ => hR1 s) (fun s _ => hG s) (fun s _ => hG1 s)
    (fun s hs => hodeR s hs.1) (fun s hs => hodeG s hs.1) t ⟨ht, le_rfl⟩
  rw [← hab]
  have hq : HasDerivAt (fun t : ℝ => a * t ^ 2 / (2 * d)) (a * t / d) t := by
    have := ((hasDerivAt_pow 2 t).const_mul a).div_const (2 * d)
    refine this.congr_deriv ?_
    field_simp; ring
  have k := ((hG t).mul (hR t)).mul hq.ofReal_comp.cexp
  refine k.congr_deriv ?_
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [Pi.mul_apply]
  push_cast
  field_simp
  ring

/-- The rate bounds of the escape problem: with `p = Q/d - 2e₋`,
`Re p ≥ at/(8d)`, `|p| ≤ 3at/d`, `|p'| ≤ 54a/d`. -/
lemma escape_p_bounds {Q em wm : ℂ} {t : ℝ} (ha : 0 < a) (hd : 0 < d) (ht : 0 < t)
    (hat : 288 * d ≤ a * t ^ 2) (hQlow : a * t / 2 ≤ ‖Q‖) (hQup : ‖Q‖ ≤ 2 * (a * t))
    (hQre : a * t / 4 ≤ Q.re) (hwm : ‖wm‖ ≤ 3 * ‖Q‖ / (2 * d)) (hem : ‖em‖ ≤ 12 / t) :
    a / (8 * d) * t ≤ (Q / d - 2 * em).re ∧ ‖Q / d - 2 * em‖ ≤ 3 * (a * t) / d ∧
    ‖((a ^ 2 * t : ℝ) : ℂ) / Q / d - 2 * ((Q / d - em) * em - a * wm / Q)‖ ≤ 54 * a / d := by
  have hQp : 0 < ‖Q‖ := by have : 0 < a * t := by positivity
                           linarith
  have hQ0 : Q ≠ 0 := norm_pos_iff.mp hQp
  have h24 : 24 / t ≤ a * t / (8 * d) := by
    rw [div_le_div_iff₀ ht (by positivity)]; nlinarith
  have h24' : 24 / t ≤ a * t / d := by
    rw [div_le_div_iff₀ ht hd]; nlinarith
  have h144 : 144 / t ^ 2 ≤ a / (2 * d) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hem' : ‖2 * em‖ ≤ 24 / t := by
    rw [norm_mul]; norm_num
    calc 2 * ‖em‖ ≤ 2 * (12 / t) := by linarith
      _ = 24 / t := by ring
  have hQd : ‖Q / d‖ = ‖Q‖ / d := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (Q / d - 2 * em).re = Q.re / d - (2 * em).re := by
      rw [Complex.sub_re, Complex.div_ofReal_re]
    have h2 : (2 * em).re ≤ 24 / t :=
      (Complex.re_le_norm _).trans hem'
    have h3 : a * t / 4 / d ≤ Q.re / d := div_le_div_of_nonneg_right hQre hd.le
    have h4 : a / (8 * d) * t = a * t / 4 / d - a * t / (8 * d) := by field_simp; ring
    rw [h1, h4]
    linarith
  · calc ‖Q / d - 2 * em‖ ≤ ‖Q / d‖ + ‖2 * em‖ := norm_sub_le _ _
      _ ≤ 2 * (a * t) / d + 24 / t := by
          rw [hQd]; exact add_le_add (div_le_div_of_nonneg_right hQup hd.le) hem'
      _ ≤ 3 * (a * t) / d := by
          have : 3 * (a * t) / d = 2 * (a * t) / d + a * t / d := by ring
          linarith
  · have k1 : ‖((a ^ 2 * t : ℝ) : ℂ) / Q / d‖ ≤ 2 * a / d := by
      rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, div_div,
        div_le_div_iff₀ (by positivity) hd]
      have : a ^ 2 * t * d = 2 * a * (a * t / 2) * d := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left hQlow (by positivity : (0 : ℝ) ≤ 2 * a)
      nlinarith
    have k2 : ‖(Q / d - em) * em‖ ≤ 24 * a / d + a / (2 * d) := by
      rw [norm_mul]
      have hq : ‖Q / d - em‖ ≤ 2 * (a * t) / d + 12 / t := by
        calc ‖Q / d - em‖ ≤ ‖Q / d‖ + ‖em‖ := norm_sub_le _ _
          _ ≤ 2 * (a * t) / d + 12 / t := by
              rw [hQd]; exact add_le_add (div_le_div_of_nonneg_right hQup hd.le) hem
      calc ‖Q / d - em‖ * ‖em‖ ≤ (2 * (a * t) / d + 12 / t) * (12 / t) :=
            mul_le_mul hq hem (norm_nonneg _) (by positivity)
        _ = 24 * a / d + 144 / t ^ 2 := by field_simp; ring
        _ ≤ 24 * a / d + a / (2 * d) := by linarith
    have k3 : ‖(a : ℂ) * wm / Q‖ ≤ 3 * a / (2 * d) := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
        div_le_div_iff₀ hQp (by positivity)]
      have := mul_le_mul_of_nonneg_left hwm ha.le
      have e : a * (3 * ‖Q‖ / (2 * d)) * (2 * d) = 3 * a * ‖Q‖ := by field_simp
      nlinarith
    calc ‖((a ^ 2 * t : ℝ) : ℂ) / Q / d - 2 * ((Q / d - em) * em - a * wm / Q)‖ ≤
        ‖((a ^ 2 * t : ℝ) : ℂ) / Q / d‖ + ‖2 * ((Q / d - em) * em - a * wm / Q)‖ :=
          norm_sub_le _ _
      _ ≤ 2 * a / d + 2 * (‖(Q / d - em) * em‖ + ‖(a : ℂ) * wm / Q‖) := by
          have k4 : ‖2 * ((Q / d - em) * em - a * wm / Q)‖ ≤
              2 * (‖(Q / d - em) * em‖ + ‖(a : ℂ) * wm / Q‖) := by
            rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
            exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
          linarith
      _ ≤ 2 * a / d + 2 * ((24 * a / d + a / (2 * d)) + 3 * a / (2 * d)) := by gcongr
      _ = 54 * a / d := by field_simp; ring

end Escape

section EscapeMain

variable {a d : ℝ} {lam : ℂ}

lemma exp_neg_le_inv {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 1 / u := by
  rw [Real.exp_neg, inv_eq_one_div]
  apply one_div_le_one_div_of_le hu
  linarith [Real.add_one_le_exp u]

set_option maxHeartbeats 4000000 in
/-- **Escape from the recessive branch.** Let `R` be a recessive solution (`R ≠ 0`,
`|R'/R - w₋| ≤ 12/x` on `[y₀, ∞)`) and `G` a solution with nonzero Wronskian
`W₀ = R(y₀)G'(y₀) - R'(y₀)G(y₀)`. Then `T = GRe^{at²/(2d)}` solves `T' = -pT + W`
(`p = -at/d - 2R'/R`, Abel), and `σ = T/W - 1/p` solves `σ' = -pσ + p'/p²`; the forward
variation of constants and the forward Mills bound give `|pσ| ≤ 1/384` at every `y` with
`y² ≥ 2y₀²`, `y ≥ 73728(|G(y₀)R(y₀)/W₀| + 8d/(ay₀))` and `ay² ≥ 127401984d`. There
`G(y) ≠ 0` and `G'/G - w₊ = -(R'/R - w₋) - pδ/(1 + δ)`, `δ = pσ`, so
`|G'(y)/G(y) - w₊(y)| ≤ ay/(32d)`: the dominant forward estimate can start at `y`. -/
theorem even_escape {G G1 G2 R R1 R2 : ℝ → ℂ} {y₀ : ℝ} (ha : 0 < a) (hd : 0 < d) (hy₀ : 0 < y₀)
    (hay : 288 * d ≤ a * y₀ ^ 2) (hlam : 16 * d * ‖lam‖ ≤ (a * y₀) ^ 2)
    (hG : ∀ x, HasDerivAt G (G1 x) x) (hG1 : ∀ x, HasDerivAt G1 (G2 x) x)
    (hR : ∀ x, HasDerivAt R (R1 x) x) (hR1 : ∀ x, HasDerivAt R1 (R2 x) x)
    (hodeG : ∀ x, y₀ ≤ x → (d : ℂ) * G2 x + (a * x : ℝ) * G1 x = lam * G x)
    (hodeR : ∀ x, y₀ ≤ x → (d : ℂ) * R2 x + (a * x : ℝ) * R1 x = lam * R x)
    (hRnz : ∀ x, R x ≠ 0) (hRb : ∀ x, y₀ ≤ x → ‖R1 x / R x - rootVmd a d lam x‖ ≤ 12 / x)
    (hW : R y₀ * G1 y₀ - R1 y₀ * G y₀ ≠ 0) {y : ℝ} (hy : y₀ ≤ y)
    (hy2 : 2 * y₀ ^ 2 ≤ y ^ 2)
    (hyS : 73728 * (‖G y₀ * R y₀ / (R y₀ * G1 y₀ - R1 y₀ * G y₀)‖ + 8 * d / (a * y₀)) ≤ y)
    (hya : 127401984 * d ≤ a * y ^ 2) :
    G y ≠ 0 ∧ ‖G1 y / G y - rootV a d lam y‖ ≤ a * y / (32 * d) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hy0 : 0 < y := lt_of_lt_of_le hy₀ hy
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℂ, Q = rootQ a d lam := ⟨_, rfl⟩
  obtain ⟨wm, hwm⟩ : ∃ w : ℝ → ℂ, w = rootVmd a d lam := ⟨_, rfl⟩
  obtain ⟨em, hem⟩ : ∃ e : ℝ → ℂ, e = fun t => R1 t / R t - wm t := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℂ, p = fun t => Q t / d - 2 * em t := ⟨_, rfl⟩
  obtain ⟨pd, hpd⟩ : ∃ pd : ℝ → ℂ, pd = fun t => ((a ^ 2 * t : ℝ) : ℂ) / Q t / d -
      2 * ((Q t / d - em t) * em t - a * wm t / Q t) := ⟨_, rfl⟩
  obtain ⟨W0, hW0⟩ : ∃ W0 : ℂ, W0 = R y₀ * G1 y₀ - R1 y₀ * G y₀ := ⟨_, rfl⟩
  rw [← hW0] at hW hyS
  obtain ⟨Wc, hWc⟩ : ∃ Wc : ℂ, Wc = W0 * Complex.exp ((a * y₀ ^ 2 / (2 * d) : ℝ)) := ⟨_, rfl⟩
  have hWc0 : Wc ≠ 0 := by rw [hWc]; exact mul_ne_zero hW (Complex.exp_ne_zero _)
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ℂ,
      T = fun t => G t * R t * Complex.exp ((a * t ^ 2 / (2 * d) : ℝ)) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℂ,
      J = fun t => R t ^ 2 * Complex.exp ((a * t ^ 2 / (2 * d) : ℝ)) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → ℂ, σ = fun t => T t / Wc - (p t)⁻¹ := ⟨_, rfl⟩
  have hfacts : ∀ t, y₀ ≤ t → a / (8 * d) * t ≤ (p t).re ∧ ‖p t‖ ≤ 3 * (a * t) / d ∧
      ‖pd t‖ ≤ 54 * a / d := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hy₀ ht
    obtain ⟨hQlow, hQup, hQre, -, -, -⟩ := dominant_facts hd ha hlam hy₀ ht
    have hat : 288 * d ≤ a * t ^ 2 :=
      le_trans hay (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy₀.le ht 2) ha.le)
    have hwmb := rootVmd_norm_le hd hlam hy₀.le ht
    have k := escape_p_bounds (Q := Q t) (em := em t) (wm := wm t) ha hd ht0 hat
      (by rw [hQ]; exact hQlow) (by rw [hQ]; exact hQup) (by rw [hQ]; exact hQre)
      (by rw [hwm, hQ]; exact hwmb) (by rw [hem, hwm]; exact hRb t ht)
    rw [hp, hpd]
    exact k
  have hp0 : ∀ t, y₀ ≤ t → p t ≠ 0 := by
    intro t ht h0
    have h1 := (hfacts t ht).1
    rw [h0, Complex.zero_re] at h1
    have : 0 < a / (8 * d) * t := by have := lt_of_lt_of_le hy₀ ht; positivity
    linarith
  have hp_alt : ∀ t, p t = -(((a * t / d : ℝ)) : ℂ) - 2 * (R1 t / R t) := by
    intro t
    rw [hp, hem, hwm, hQ]
    simp only
    unfold rootVmd
    push_cast
    field_simp
    ring
  -- derivatives
  have hQd : ∀ t, y₀ ≤ t → HasDerivAt Q (((a ^ 2 * t : ℝ) : ℂ) / Q t) t := fun t ht => by
    rw [hQ]; exact rootQ_hasDerivAt_low hd ha hlam hy₀ ht
  have hemd : ∀ t, y₀ ≤ t → HasDerivAt em ((Q t / d - em t) * em t - a * wm t / Q t) t := by
    intro t ht
    have k := recessive_error_hasDerivAt_low (X₀ := y₀) hd ha hlam hy₀ ht (hR t) (hR1 t)
      (hRnz t) (hodeR t ht)
    rw [hem, hwm, hQ]
    exact k
  have hpdd : ∀ t, y₀ ≤ t → HasDerivAt p (pd t) t := by
    intro t ht
    have k := ((hQd t ht).div_const (d : ℂ)).sub ((hemd t ht).const_mul 2)
    rw [hp, hpd]
    exact k
  have hTd : ∀ t, y₀ ≤ t → HasDerivAt T (-(p t) * T t + Wc) t := by
    intro t ht
    have k := escape_T_hasDerivAt (lam := lam) (a := a) hd ht hG hG1 hR hR1 hodeG hodeR (hRnz t)
    rw [hT, hp_alt, hWc, hW0]
    exact k
  have hJd : ∀ t, y₀ ≤ t → HasDerivAt J (-(p t) * J t) t := by
    intro t ht
    have hq : HasDerivAt (fun t : ℝ => a * t ^ 2 / (2 * d)) (a * t / d) t := by
      have := ((hasDerivAt_pow 2 t).const_mul a).div_const (2 * d)
      refine this.congr_deriv ?_
      field_simp; ring
    have k := ((hR t).pow 2).mul hq.ofReal_comp.cexp
    rw [hJ, hp_alt]
    refine k.congr_deriv ?_
    have hRt := hRnz t
    simp only [Pi.pow_apply]
    push_cast
    field_simp
    ring
  have hJ0 : ∀ t, J t ≠ 0 := fun t => by
    rw [hJ]; exact mul_ne_zero (pow_ne_zero 2 (hRnz t)) (Complex.exp_ne_zero _)
  have hσd : ∀ t, y₀ ≤ t → HasDerivAt σ (-(p t) * σ t + pd t / p t ^ 2) t := by
    intro t ht
    have k := ((hTd t ht).div_const Wc).sub ((hpdd t ht).inv (hp0 t ht))
    rw [hσ]
    refine k.congr_deriv ?_
    have hpt := hp0 t ht
    field_simp
    ring
  have hpdc : ∀ t, y₀ ≤ t → ContinuousAt (fun t => pd t / p t ^ 2) t := by
    intro t ht
    have hQ0 : Q t ≠ 0 := by rw [hQ]; exact rootQ_ne_zero_low hd ha hlam hy₀ ht
    have hQc : ContinuousAt Q t := (hQd t ht).continuousAt
    have hemc : ContinuousAt em t := (hemd t ht).continuousAt
    have hwmc : ContinuousAt wm t := by
      rw [hwm]; exact (rootVmd_hasDerivAt hd ha hlam hy₀ ht).continuousAt
    have hpdc' : ContinuousAt pd t := by
      rw [hpd]
      exact (((Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.mul continuousAt_id)).div hQc hQ0).div continuousAt_const hd').sub
        (continuousAt_const.mul (((hQc.div continuousAt_const hd').sub hemc).mul hemc |>.sub
          ((continuousAt_const.mul hwmc).div hQc hQ0)))
    exact hpdc'.div ((hpdd t ht).continuousAt.pow 2) (pow_ne_zero 2 (hp0 t ht))
  have hc : 0 < a / (8 * d) := by positivity
  have hv := vc_forward_gauss (e := σ) (ω := p) (f := fun t => pd t / p t ^ 2) (J := J)
    (c := a / (8 * d)) hy (fun t ht => hσd t ht.1) (fun t ht => hJd t ht.1)
    (fun t _ => hJ0 t) (fun t ht => (hpdc t ht.1).continuousWithinAt)
    (fun t ht => (hfacts t ht.1).1)
  -- the forcing bound
  have hfb : ∀ t, y₀ ≤ t → ‖pd t / p t ^ 2‖ ≤ 3456 * d / a * (1 / t ^ 2) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hy₀ ht
    obtain ⟨hre, -, hpdb⟩ := hfacts t ht
    have hpn : a / (8 * d) * t ≤ ‖p t‖ := hre.trans (Complex.re_le_norm _)
    have hpos : 0 < a / (8 * d) * t := by positivity
    rw [norm_div, norm_pow]
    calc ‖pd t‖ / ‖p t‖ ^ 2 ≤ (54 * a / d) / (a / (8 * d) * t) ^ 2 := by
          gcongr
      _ = 3456 * d / a * (1 / t ^ 2) := by field_simp; ring
  have hint : ∫ t in y₀..y, Real.exp (-(a / (8 * d) * (y ^ 2 - t ^ 2) / 2)) *
      ‖(fun t => pd t / p t ^ 2) t‖ ≤ ∫ t in y₀..y, 3456 * d / a *
        (Real.exp (-(a / (8 * d) * (y ^ 2 - t ^ 2) / 2)) * (1 / t ^ 2)) := by
    apply intervalIntegral.integral_mono_on hy
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hy]
      exact (by fun_prop : Continuous fun t =>
        Real.exp (-(a / (8 * d) * (y ^ 2 - t ^ 2) / 2))).continuousOn.mul
        (fun t ht => (hpdc t ht.1).norm.continuousWithinAt)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hy]
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hy₀ ht.1
      apply ContinuousAt.continuousWithinAt
      have : t ≠ 0 := ht0.ne'
      fun_prop (disch := positivity)
    · intro t ht
      have hE := Real.exp_pos (-(a / (8 * d) * (y ^ 2 - t ^ 2) / 2))
      calc Real.exp (-(a / (8 * d) * (y ^ 2 - t ^ 2) / 2)) * ‖pd t / p t ^ 2‖ ≤
          Real.exp (-(a / (8 * d) * (y ^ 2 - t ^ 2) / 2)) * (3456 * d / a * (1 / t ^ 2)) :=
            mul_le_mul_of_nonneg_left (hfb t ht.1) hE.le
        _ = _ := by ring
  rw [intervalIntegral.integral_const_mul] at hint
  have hmills := mills_forward 2 hy₀ hy hc (by
    have : a / (8 * d) * y₀ ^ 2 = a * y₀ ^ 2 / (8 * d) := by ring
    rw [this, le_div_iff₀ (by positivity)]
    push_cast
    linarith)
  have hm2 : 3456 * d / a * (2 / (a / (8 * d) * y ^ (2 + 1))) = 55296 * d ^ 2 / (a ^ 2 * y ^ 3) := by
    field_simp; ring
  have hcoef : 0 ≤ 3456 * d / a := by positivity
  have hI := mul_le_mul_of_nonneg_left hmills hcoef
  rw [hm2] at hI
  -- the initial value of `σ`
  set S := ‖G y₀ * R y₀ / W0‖ + 8 * d / (a * y₀) with hS
  have hσ0 : ‖σ y₀‖ ≤ S := by
    have hTW : T y₀ / Wc = G y₀ * R y₀ / W0 := by
      rw [hT, hWc]
      field_simp
    have hpn : a / (8 * d) * y₀ ≤ ‖p y₀‖ := (hfacts y₀ le_rfl).1.trans (Complex.re_le_norm _)
    have hpinv : ‖(p y₀)⁻¹‖ ≤ 8 * d / (a * y₀) := by
      rw [norm_inv]
      have hpos : 0 < a / (8 * d) * y₀ := by positivity
      calc ‖p y₀‖⁻¹ ≤ (a / (8 * d) * y₀)⁻¹ := inv_anti₀ hpos hpn
        _ = 8 * d / (a * y₀) := by field_simp
    rw [hσ]
    simp only
    rw [hTW, hS]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hpinv)
  -- the exponential factor
  have hexp : Real.exp (-(a / (8 * d) * (y ^ 2 - y₀ ^ 2) / 2)) ≤ 32 * d / (a * y ^ 2) := by
    have hu : 0 < a * y ^ 2 / (32 * d) := by positivity
    have hle : a * y ^ 2 / (32 * d) ≤ a / (8 * d) * (y ^ 2 - y₀ ^ 2) / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : a / (8 * d) * (y ^ 2 - y₀ ^ 2) / 2 * (32 * d) = 2 * a * (y ^ 2 - y₀ ^ 2) := by
        field_simp; ring
      rw [this]
      nlinarith
    calc Real.exp (-(a / (8 * d) * (y ^ 2 - y₀ ^ 2) / 2)) ≤
        Real.exp (-(a * y ^ 2 / (32 * d))) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / (a * y ^ 2 / (32 * d)) := exp_neg_le_inv hu
      _ = 32 * d / (a * y ^ 2) := by field_simp
  -- `|σ(y)|` and `δ = pσ`
  have hσy : ‖σ y‖ ≤ S * (32 * d / (a * y ^ 2)) + 55296 * d ^ 2 / (a ^ 2 * y ^ 3) := by
    have hS0 : 0 ≤ S := by positivity
    have h1 : ‖σ y₀‖ * Real.exp (-(a / (8 * d) * (y ^ 2 - y₀ ^ 2) / 2)) ≤
        S * (32 * d / (a * y ^ 2)) :=
      mul_le_mul hσ0 hexp (Real.exp_pos _).le hS0
    linarith
  obtain ⟨-, hpy, -⟩ := hfacts y hy
  set δ := p y * σ y with hδ
  have hδb : ‖δ‖ ≤ 1 / 384 := by
    rw [hδ, norm_mul]
    have hS0 : 0 ≤ S := by positivity
    calc ‖p y‖ * ‖σ y‖ ≤ 3 * (a * y) / d * (S * (32 * d / (a * y ^ 2)) +
          55296 * d ^ 2 / (a ^ 2 * y ^ 3)) := mul_le_mul hpy hσy (norm_nonneg _) (by positivity)
      _ = 96 * S / y + 165888 * d / (a * y ^ 2) := by field_simp; ring
      _ ≤ 1 / 768 + 1 / 768 := by
          have h96 : 96 * S / y ≤ 1 / 768 := by
            rw [div_le_div_iff₀ hy0 (by norm_num)]; linarith
          have h165 : 165888 * d / (a * y ^ 2) ≤ 1 / 768 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          exact add_le_add h96 h165
      _ = 1 / 384 := by norm_num
  have h1δ : 383 / 384 ≤ ‖1 + δ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-δ)
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  have h1δ0 : 1 + δ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1δ; linarith
  have hpy0 := hp0 y hy
  have hTWy : T y / Wc = (1 + δ) / p y := by
    rw [hδ]
    have : σ y = T y / Wc - (p y)⁻¹ := by rw [hσ]
    rw [this]
    field_simp
    ring
  have hTy0 : T y ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hTWy
    exact div_ne_zero h1δ0 hpy0 hTWy.symm
  have hGy0 : G y ≠ 0 := by
    intro h0
    apply hTy0
    rw [hT]
    simp [h0]
  refine ⟨hGy0, ?_⟩
  -- the logarithmic derivative
  have hab := abel_identity (g := R) (h := G) (c := lam) (a := a) hd hy
    (fun s _ => hR s) (fun s _ => hR1 s) (fun s _ => hG s) (fun s _ => hG1 s)
    (fun s hs => hodeR s hs.1) (fun s hs => hodeG s hs.1) y ⟨hy, le_rfl⟩
  rw [← hW0, ← hWc] at hab
  have hWT : Wc / T y = G1 y / G y - R1 y / R y := by
    rw [← hab, hT]
    have := hRnz y
    field_simp
  have hWT' : Wc / T y = p y / (1 + δ) := by
    rw [← inv_div, hTWy, inv_div]
  have hident : G1 y / G y - rootV a d lam y = -(em y) - p y * δ / (1 + δ) := by
    have hrv : rootV a d lam y = wm y + Q y / d := by
      rw [hwm, hQ]; unfold rootV rootVmd; field_simp; ring
    have hG1 : G1 y / G y = R1 y / R y + p y / (1 + δ) := by rw [← hWT', hWT]; ring
    have hR1R : R1 y / R y = em y + wm y := by rw [hem]; ring
    have hQd' : Q y / d = p y + 2 * em y := by rw [hp]; ring
    rw [hG1, hrv, hR1R]
    calc em y + wm y + p y / (1 + δ) - (wm y + Q y / d) = em y + p y / (1 + δ) - Q y / d := by
          ring
      _ = em y + p y / (1 + δ) - (p y + 2 * em y) := by rw [hQd']
      _ = -(em y) - p y * δ / (1 + δ) := by field_simp; ring
  rw [hident]
  have hemb : ‖em y‖ ≤ 12 / y := by rw [hem, hwm]; exact hRb y hy
  have hfrac : ‖p y * δ / (1 + δ)‖ ≤ a * y / (64 * d) := by
    rw [norm_div, norm_mul, div_le_iff₀ (by linarith)]
    calc ‖p y‖ * ‖δ‖ ≤ 3 * (a * y) / d * (1 / 384) :=
          mul_le_mul hpy hδb (norm_nonneg _) (by positivity)
      _ ≤ a * y / (64 * d) * (383 / 384) := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_pos ha hy0]
      _ ≤ a * y / (64 * d) * ‖1 + δ‖ := by gcongr
  have h12 : 12 / y ≤ a * y / (64 * d) := by
    rw [div_le_div_iff₀ hy0 (by positivity)]; nlinarith
  calc ‖-(em y) - p y * δ / (1 + δ)‖ ≤ ‖em y‖ + ‖p y * δ / (1 + δ)‖ := by
        rw [norm_sub_rev, sub_neg_eq_add, add_comm]
        exact (norm_add_le _ _).trans (by rw [add_comm])
    _ ≤ a * y / (64 * d) + a * y / (64 * d) := add_le_add (hemb.trans h12) hfrac
    _ = a * y / (32 * d) := by field_simp; ring

end EscapeMain

section NonRecessive

open ComplexConjugate

/-- `y^j e^{-y²/D} → 0`. -/
lemma tendsto_pow_mul_exp_neg_sq (j : ℕ) {D : ℝ} (hD : 0 < D) :
    Tendsto (fun y : ℝ => y ^ j * Real.exp (-(y ^ 2 / D))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => y ^ 2 / D) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).atTop_div_const hD
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp h1
  have h3 : Tendsto (fun y : ℝ => D ^ j * ((y ^ 2 / D) ^ j * Real.exp (-(y ^ 2 / D)))) atTop
      (𝓝 0) := by
    have := h2.const_mul (D ^ j)
    simpa using this
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hyj : y ^ j ≤ y ^ (2 * j) := pow_le_pow_right₀ hy (by omega)
    have e : D ^ j * ((y ^ 2 / D) ^ j * Real.exp (-(y ^ 2 / D))) =
        y ^ (2 * j) * Real.exp (-(y ^ 2 / D)) := by
      rw [div_pow, ← pow_mul]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hyj (Real.exp_pos _).le

set_option maxHeartbeats 1000000 in
/-- **The energy identity for the Hermite-type operator.** If `dP'' - yP' = γP` on `[0, ∞)`,
`P'(0) = 0`, `P(0) ≠ 0` and `e^{-Y²/(2d)}|P'(Y)||P(Y)| → 0`, then
`dm P' P̄ |_0^Y = γ∫₀^Y m|P|² + d∫₀^Y m|P'|²` (`m = e^{-y²/(2d)}`) forces `γ` to be real and
`γ ≤ 0`. -/
theorem energy_sign {d : ℝ} {γ : ℂ} {P P1 P2 : ℝ → ℂ} (hd : 0 < d)
    (hP : ∀ y, HasDerivAt P (P1 y) y) (hP1 : ∀ y, HasDerivAt P1 (P2 y) y)
    (hode : ∀ y, 0 ≤ y → (d : ℂ) * P2 y - (y : ℂ) * P1 y = γ * P y)
    (h10 : P1 0 = 0) (hP0 : P 0 ≠ 0)
    (hlim : Tendsto (fun Y => Real.exp (-(Y ^ 2 / (2 * d))) * (‖P1 Y‖ * ‖P Y‖)) atTop (𝓝 0)) :
    γ.im = 0 ∧ γ.re ≤ 0 := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ, m = fun y => Real.exp (-(y ^ 2 / (2 * d))) := ⟨_, rfl⟩
  have hmd : ∀ y, HasDerivAt m (-(y / d) * m y) y := by
    intro y
    rw [hm]
    have := ((hasDerivAt_pow 2 y).div_const (2 * d)).neg.exp
    refine this.congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp
    ring
  have hmpos : ∀ y, 0 < m y := fun y => by rw [hm]; exact Real.exp_pos _
  have hmc : Continuous m := by rw [hm]; fun_prop
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun y => (hP y).continuousAt
  have hP1c : Continuous P1 := continuous_iff_continuousAt.mpr fun y => (hP1 y).continuousAt
  have hconj : ∀ y, HasDerivAt (fun y => conj (P y)) (conj (P1 y)) y := by
    intro y
    have := (hP y).star
    simpa [Complex.star_def] using this
  have hF : ∀ y, 0 ≤ y → HasDerivAt (fun y => (d : ℂ) * (m y : ℂ) * P1 y * conj (P y))
      (γ * ((m y * ‖P y‖ ^ 2 : ℝ) : ℂ) + d * ((m y * ‖P1 y‖ ^ 2 : ℝ) : ℂ)) y := by
    intro y hy
    have k := ((((hmd y).ofReal_comp).const_mul (d : ℂ)).mul (hP1 y)).mul (hconj y)
    refine k.congr_deriv ?_
    have e1 : (‖P y‖ : ℂ) ^ 2 = P y * conj (P y) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    have e2 : (‖P1 y‖ : ℂ) ^ 2 = P1 y * conj (P1 y) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    simp only [Pi.mul_apply]
    push_cast
    rw [e1, e2]
    have ho := hode y hy
    field_simp
    linear_combination ((m y : ℂ) * conj (P y)) * ho
  have hiden : ∀ Y, 0 ≤ Y → (d : ℂ) * (m Y : ℂ) * P1 Y * conj (P Y) =
      γ * ((∫ t in (0 : ℝ)..Y, m t * ‖P t‖ ^ 2 : ℝ) : ℂ) +
        d * ((∫ t in (0 : ℝ)..Y, m t * ‖P1 t‖ ^ 2 : ℝ) : ℂ) := by
    intro Y hY
    have hint1 : IntervalIntegrable (fun t => ((m t * ‖P t‖ ^ 2 : ℝ) : ℂ)) volume 0 Y :=
      (Complex.continuous_ofReal.comp (hmc.mul (hPc.norm.pow 2))).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t => ((m t * ‖P1 t‖ ^ 2 : ℝ) : ℂ)) volume 0 Y :=
      (Complex.continuous_ofReal.comp (hmc.mul (hP1c.norm.pow 2))).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Y)
      (f := fun y => (d : ℂ) * (m y : ℂ) * P1 y * conj (P y))
      (fun y hy => hF y (by rw [uIcc_of_le hY] at hy; exact hy.1))
      ((hint1.const_mul γ).add (hint2.const_mul (d : ℂ)))
    rw [intervalIntegral.integral_add (hint1.const_mul γ) (hint2.const_mul (d : ℂ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal] at hftc
    have hf0 : (d : ℂ) * (m 0 : ℂ) * P1 0 * conj (P 0) = 0 := by rw [h10]; ring
    rw [hf0, sub_zero] at hftc
    exact hftc.symm
  -- positivity of the mass near `0`
  obtain ⟨ε, hε, hεP⟩ : ∃ ε > 0, ∀ t, dist t 0 < ε → P t ≠ 0 :=
    Metric.eventually_nhds_iff.mp ((hP 0).continuousAt.eventually_ne hP0)
  set δ := ε / 2 with hδdef
  have hδ : 0 < δ := half_pos hε
  have hIA : ∀ u v : ℝ, IntervalIntegrable (fun t => m t * ‖P t‖ ^ 2) volume u v :=
    fun u v => (hmc.mul (hPc.norm.pow 2)).intervalIntegrable _ _
  set A₁ := ∫ t in (0 : ℝ)..δ, m t * ‖P t‖ ^ 2 with hA₁def
  have hA₁ : 0 < A₁ := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hIA 0 δ)
    · intro t ht
      have hPt : P t ≠ 0 := hεP t (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2])
      have h1 : 0 < ‖P t‖ := norm_pos_iff.mpr hPt
      have := hmpos t
      positivity
    · exact hδ
  have hAmono : ∀ Y, δ ≤ Y → A₁ ≤ ∫ t in (0 : ℝ)..Y, m t * ‖P t‖ ^ 2 := by
    intro Y hY
    rw [← intervalIntegral.integral_add_adjacent_intervals (hIA 0 δ) (hIA δ Y)]
    have : 0 ≤ ∫ t in δ..Y, m t * ‖P t‖ ^ 2 :=
      intervalIntegral.integral_nonneg hY (fun t _ => by have := hmpos t; positivity)
    linarith
  have hBnn : ∀ Y, 0 ≤ Y → 0 ≤ ∫ t in (0 : ℝ)..Y, m t * ‖P1 t‖ ^ 2 :=
    fun Y hY => intervalIntegral.integral_nonneg hY (fun t _ => by have := hmpos t; positivity)
  have hFn : ∀ Y, ‖(d : ℂ) * (m Y : ℂ) * P1 Y * conj (P Y)‖ = d * (m Y * (‖P1 Y‖ * ‖P Y‖)) := by
    intro Y
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hd, abs_of_pos (hmpos Y), Complex.norm_conj]
    ring
  have hlim' : Tendsto (fun Y => d * (m Y * (‖P1 Y‖ * ‖P Y‖))) atTop (𝓝 0) := by
    have := hlim.const_mul d
    rw [mul_zero] at this
    rw [hm]
    exact this
  constructor
  · by_contra him
    have hpos : 0 < |γ.im| * A₁ := mul_pos (abs_pos.mpr him) hA₁
    obtain ⟨Y, hY1, hY2⟩ := ((hlim'.eventually (gt_mem_nhds hpos)).and
      (eventually_ge_atTop δ)).exists
    have hY0 : 0 ≤ Y := hδ.le.trans hY2
    have hid := hiden Y hY0
    have him_eq : ((d : ℂ) * (m Y : ℂ) * P1 Y * conj (P Y)).im =
        γ.im * ∫ t in (0 : ℝ)..Y, m t * ‖P t‖ ^ 2 := by
      rw [hid]; simp [Complex.mul_im]
    have h1 : |γ.im| * (∫ t in (0 : ℝ)..Y, m t * ‖P t‖ ^ 2) ≤
        ‖(d : ℂ) * (m Y : ℂ) * P1 Y * conj (P Y)‖ := by
      have hA0 : 0 ≤ ∫ t in (0 : ℝ)..Y, m t * ‖P t‖ ^ 2 := le_trans hA₁.le (hAmono Y hY2)
      rw [← abs_of_nonneg hA0, ← abs_mul, ← him_eq]
      exact Complex.abs_im_le_norm _
    rw [hFn] at h1
    have h2 := mul_le_mul_of_nonneg_left (hAmono Y hY2) (abs_nonneg γ.im)
    linarith
  · by_contra hre
    push Not at hre
    have hpos : 0 < γ.re * A₁ := mul_pos hre hA₁
    obtain ⟨Y, hY1, hY2⟩ := ((hlim'.eventually (gt_mem_nhds hpos)).and
      (eventually_ge_atTop δ)).exists
    have hY0 : 0 ≤ Y := hδ.le.trans hY2
    have hid := hiden Y hY0
    have hre_eq : ((d : ℂ) * (m Y : ℂ) * P1 Y * conj (P Y)).re =
        γ.re * (∫ t in (0 : ℝ)..Y, m t * ‖P t‖ ^ 2) + d * ∫ t in (0 : ℝ)..Y, m t * ‖P1 t‖ ^ 2 := by
      rw [hid]; simp [Complex.mul_re]
    have h1 := Complex.re_le_norm ((d : ℂ) * (m Y : ℂ) * P1 Y * conj (P Y))
    rw [hre_eq, hFn] at h1
    have h2 := mul_le_mul_of_nonneg_left (hAmono Y hY2) hre.le
    have h3 : 0 ≤ d * ∫ t in (0 : ℝ)..Y, m t * ‖P1 t‖ ^ 2 := mul_nonneg hd.le (hBnn Y hY0)
    linarith

/-- The recessive solution grows at most like `e^{-t²/(2d) + Kt/y₀}` in modulus:
`|R(t)|²e^{t²/d} ≤ |R(y₀)|²e^{y₀²/d - 2K}e^{2Kt/y₀}` when `Re R'/R ≤ -t/d + K/t`. -/
lemma recessive_growth {R R1 : ℝ → ℂ} {d K y₀ : ℝ} (hd : 0 < d) (hy₀ : 0 < y₀) (hK : 0 ≤ K)
    (hR : ∀ x, HasDerivAt R (R1 x) x) (hRnz : ∀ x, R x ≠ 0)
    (hU : ∀ t, y₀ ≤ t → (R1 t / R t).re ≤ -(t / d) + K / t) :
    ∀ t, y₀ ≤ t → ‖R t‖ ^ 2 * Real.exp (t ^ 2 / d) ≤
      ‖R y₀‖ ^ 2 * Real.exp (y₀ ^ 2 / d - 2 * K) * Real.exp (2 * K * t / y₀) := by
  have hlin : ∀ t, HasDerivAt R ((R1 t / R t) * R t) t := fun t => by
    rw [div_mul_cancel₀ _ (hRnz t)]; exact hR t
  have hDer : ∀ t, HasDerivAt (fun t => ‖R t‖ ^ 2 * Real.exp (t ^ 2 / d - 2 * K * t / y₀))
      (2 * (R1 t / R t).re * ‖R t‖ ^ 2 * Real.exp (t ^ 2 / d - 2 * K * t / y₀) +
        ‖R t‖ ^ 2 * (Real.exp (t ^ 2 / d - 2 * K * t / y₀) * (2 * t / d - 2 * K / y₀))) t := by
    intro t
    have h1 := normSq_hasDerivAt_of_linear (hlin t)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / d - 2 * K * t / y₀) (2 * t / d - 2 * K / y₀) t := by
      have := ((hasDerivAt_pow 2 t).div_const d).sub
        (((hasDerivAt_id t).const_mul (2 * K)).div_const y₀)
      refine this.congr_deriv ?_
      simp
    exact h1.mul h2.exp
  have hanti : AntitoneOn (fun t => ‖R t‖ ^ 2 * Real.exp (t ^ 2 / d - 2 * K * t / y₀))
      (Ici y₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici y₀)
    · exact fun t _ => (hDer t).continuousAt.continuousWithinAt
    · intro t _; exact (hDer t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht' : y₀ ≤ t := le_of_lt ht
      have ht0 : 0 < t := lt_of_lt_of_le hy₀ ht'
      rw [(hDer t).deriv]
      have hUt := hU t ht'
      have hKt : K / t ≤ K / y₀ := div_le_div_of_nonneg_left hK hy₀ ht'
      have e : 2 * (R1 t / R t).re * ‖R t‖ ^ 2 * Real.exp (t ^ 2 / d - 2 * K * t / y₀) +
          ‖R t‖ ^ 2 * (Real.exp (t ^ 2 / d - 2 * K * t / y₀) * (2 * t / d - 2 * K / y₀)) =
          2 * ‖R t‖ ^ 2 * Real.exp (t ^ 2 / d - 2 * K * t / y₀) *
            ((R1 t / R t).re + t / d - K / y₀) := by ring
      rw [e]
      have h1 : (R1 t / R t).re + t / d - K / y₀ ≤ 0 := by
        have : -(t / d) + t / d = 0 := by ring
        linarith
      have h2 : 0 ≤ 2 * ‖R t‖ ^ 2 * Real.exp (t ^ 2 / d - 2 * K * t / y₀) := by positivity
      nlinarith
  intro t ht
  have h := hanti (Set.mem_Ici.mpr le_rfl) ht ht
  simp only at h
  have e1 : ‖R t‖ ^ 2 * Real.exp (t ^ 2 / d) = ‖R t‖ ^ 2 *
      Real.exp (t ^ 2 / d - 2 * K * t / y₀) * Real.exp (2 * K * t / y₀) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have e2 : ‖R y₀‖ ^ 2 * Real.exp (y₀ ^ 2 / d - 2 * K * y₀ / y₀) =
      ‖R y₀‖ ^ 2 * Real.exp (y₀ ^ 2 / d - 2 * K) := by
    congr 2; field_simp
  rw [e1]
  rw [e2] at h
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- The recessive logarithmic derivative in the scaled problem (`a = 1`):
`|R'/R + t/d| ≤ (12 + 2|β|)/t` on `[y₀, ∞)`. -/
lemma recessive_shift_bound {R R1 : ℝ → ℂ} {d y₀ : ℝ} {β : ℂ} (hd : 0 < d) (hy₀ : 0 < y₀)
    (hlam : 16 * d * ‖β‖ ≤ (1 * y₀) ^ 2)
    (hRb : ∀ x, y₀ ≤ x → ‖R1 x / R x - rootVmd 1 d β x‖ ≤ 12 / x) :
    ∀ t, y₀ ≤ t → ‖R1 t / R t + ((t / d : ℝ) : ℂ)‖ ≤ (12 + 2 * ‖β‖) / t := by
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le hy₀ ht
  obtain ⟨-, -, -, -, -, hV⟩ := dominant_facts (a := 1) hd one_pos hlam hy₀ ht
  have e : R1 t / R t + ((t / d : ℝ) : ℂ) = (R1 t / R t - rootVmd 1 d β t) - rootV 1 d β t := by
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    unfold rootVmd rootV
    push_cast
    field_simp
    ring
  rw [e]
  calc ‖(R1 t / R t - rootVmd 1 d β t) - rootV 1 d β t‖ ≤
      ‖R1 t / R t - rootVmd 1 d β t‖ + ‖rootV 1 d β t‖ := norm_sub_le _ _
    _ ≤ 12 / t + 2 * ‖β‖ / (1 * t) := add_le_add (hRb t ht) hV
    _ = (12 + 2 * ‖β‖) / t := by field_simp

/-- Bounds for the second derivative of `H = e^{y²/(2d)}G` from `|H'| ≤ L|H|`. -/
lemma hermite_W_bounds {h h1 w w1 c : ℂ} {Y d L : ℝ} (hY : 1 ≤ Y) (hd : 0 < d) (hL : 0 ≤ L)
    (hh1 : ‖h1‖ ≤ L * ‖h‖) (hw : w = ((Y : ℂ) * h1 + c * h) / d)
    (hw1 : w1 = ((c + 1) * h1 + (Y : ℂ) * w) / d) :
    ‖w1‖ * ‖w‖ ≤ Y ^ 3 * (((L + ‖c‖) / d) * ((‖c + 1‖ * L + (L + ‖c‖) / d) / d)) * ‖h‖ ^ 2 := by
  have hY0 : 0 < Y := by linarith
  have hd' : ‖(d : ℂ)‖ = d := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  have hYn : ‖(Y : ℂ)‖ = Y := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY0]
  have hhn := norm_nonneg h
  have hwb : ‖w‖ ≤ Y * ((L + ‖c‖) / d) * ‖h‖ := by
    rw [hw, norm_div, hd']
    rw [div_le_iff₀ hd]
    calc ‖(Y : ℂ) * h1 + c * h‖ ≤ ‖(Y : ℂ) * h1‖ + ‖c * h‖ := norm_add_le _ _
      _ = Y * ‖h1‖ + ‖c‖ * ‖h‖ := by rw [norm_mul, norm_mul, hYn]
      _ ≤ Y * (L * ‖h‖) + ‖c‖ * ‖h‖ := by gcongr
      _ ≤ Y * (L * ‖h‖) + Y * (‖c‖ * ‖h‖) := by
          have : ‖c‖ * ‖h‖ ≤ Y * (‖c‖ * ‖h‖) := le_mul_of_one_le_left (by positivity) hY
          linarith
      _ = Y * ((L + ‖c‖) / d) * ‖h‖ * d := by field_simp
  have hw1b : ‖w1‖ ≤ Y ^ 2 * ((‖c + 1‖ * L + (L + ‖c‖) / d) / d) * ‖h‖ := by
    rw [hw1, norm_div, hd', div_le_iff₀ hd]
    calc ‖(c + 1) * h1 + (Y : ℂ) * w‖ ≤ ‖(c + 1) * h1‖ + ‖(Y : ℂ) * w‖ := norm_add_le _ _
      _ = ‖c + 1‖ * ‖h1‖ + Y * ‖w‖ := by rw [norm_mul, norm_mul, hYn]
      _ ≤ ‖c + 1‖ * (L * ‖h‖) + Y * (Y * ((L + ‖c‖) / d) * ‖h‖) := by gcongr
      _ ≤ Y ^ 2 * (‖c + 1‖ * (L * ‖h‖)) + Y * (Y * ((L + ‖c‖) / d) * ‖h‖) := by
          have hY2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
          have : ‖c + 1‖ * (L * ‖h‖) ≤ Y ^ 2 * (‖c + 1‖ * (L * ‖h‖)) :=
            le_mul_of_one_le_left (by positivity) hY2
          linarith
      _ = Y ^ 2 * ((‖c + 1‖ * L + (L + ‖c‖) / d) / d) * ‖h‖ * d := by field_simp
  calc ‖w1‖ * ‖w‖ ≤ (Y ^ 2 * ((‖c + 1‖ * L + (L + ‖c‖) / d) / d) * ‖h‖) *
        (Y * ((L + ‖c‖) / d) * ‖h‖) := mul_le_mul hw1b hwb (norm_nonneg _) (by positivity)
    _ = _ := by ring

end NonRecessive

section NonRecessiveMain

open ComplexConjugate

set_option maxHeartbeats 4000000 in
/-- **The even solution is not recessive** (scaled problem `dG'' + yG' = βG`, `G(0) = 1`,
`G'(0) = 0`): if `β ≠ -1` and `Re β > -3`, the Wronskian of `G` with any recessive solution
`R` is nonzero. Otherwise `G = κR` on `[y₀, ∞)` (Abel), so `H = e^{y²/(2d)}G` satisfies
`|H'| ≤ L|H|` and `|H|²e^{-y²/(2d)} ≤ Ce^{-y²/(4d)}` there; `W = H''` solves
`dW'' - yW' = (β + 3)W` with `W'(0) = 0` and `W(0) = (β + 1)/d ≠ 0`, and the energy identity
(`energy_sign`) forces `Re(β + 3) ≤ 0`. -/
theorem even_not_recessive {d y₀ : ℝ} {β : ℂ} {R R1 R2 : ℝ → ℂ} (hd : 0 < d) (hy₀ : 0 < y₀)
    (hlam : 16 * d * ‖β‖ ≤ (1 * y₀) ^ 2) (hβ1 : β ≠ -1) (hβ3 : -3 < β.re)
    (hR : ∀ x, HasDerivAt R (R1 x) x) (hR1 : ∀ x, HasDerivAt R1 (R2 x) x)
    (hodeR : ∀ x, y₀ ≤ x → (d : ℂ) * R2 x + ((1 * x : ℝ) : ℂ) * R1 x = β * R x)
    (hRnz : ∀ x, R x ≠ 0) (hRb : ∀ x, y₀ ≤ x → ‖R1 x / R x - rootVmd 1 d β x‖ ≤ 12 / x) :
    R y₀ * serSol1 d 1 0 β y₀ - R1 y₀ * serSol d 1 0 β y₀ ≠ 0 := by
  intro hW
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℂ, G = serSol d 1 0 β := ⟨_, rfl⟩
  obtain ⟨G1, hG1def⟩ : ∃ G1 : ℝ → ℂ, G1 = serSol1 d 1 0 β := ⟨_, rfl⟩
  obtain ⟨G2, hG2def⟩ : ∃ G2 : ℝ → ℂ, G2 = serSol2 d 1 0 β := ⟨_, rfl⟩
  rw [← hGdef, ← hG1def] at hW
  have hG : ∀ x, HasDerivAt G (G1 x) x := fun x => by
    rw [hGdef, hG1def]; exact serSol_hasDerivAt hd 1 (by norm_num) β x
  have hG1 : ∀ x, HasDerivAt G1 (G2 x) x := fun x => by
    rw [hG1def, hG2def]; exact serSol1_hasDerivAt hd 1 (by norm_num) β x
  have hodeG : ∀ x, (d : ℂ) * G2 x + ((1 * x : ℝ) : ℂ) * G1 x = β * G x := fun x => by
    rw [hGdef, hG1def, hG2def]; exact serSol_ode hd 1 (by norm_num) β x
  have hG0 : G 0 = 1 := by rw [hGdef]; exact serSol_even_zero d 1 β
  have hG10 : G1 0 = 0 := by rw [hG1def]; exact serSol1_even_zero d 1 β
  -- Step 1: `G = κR` on `[y₀, ∞)`
  have hWr : ∀ t, y₀ ≤ t → R t * G1 t - R1 t * G t = 0 := by
    intro t ht
    have hab := abel_identity (g := R) (h := G) (c := β) (a := 1) hd ht
      (fun s _ => hR s) (fun s _ => hR1 s) (fun s _ => hG s) (fun s _ => hG1 s)
      (fun s hs => hodeR s hs.1) (fun s _ => hodeG s) t ⟨ht, le_rfl⟩
    rw [hW, zero_mul] at hab
    exact (mul_eq_zero.mp hab).resolve_right (Complex.exp_ne_zero _)
  set κ := G y₀ / R y₀ with hκ
  have hq : ∀ t, y₀ ≤ t → G t / R t = κ := by
    intro t ht
    have hc : ContinuousOn (fun s => G s / R s) (Icc y₀ t) := fun s _ =>
      ((hG s).continuousAt.div (hR s).continuousAt (hRnz s)).continuousWithinAt
    have hder : ∀ s ∈ Ico y₀ t, HasDerivWithinAt (fun s => G s / R s) 0 (Ici s) s := by
      intro s hs
      have k := (hG s).div (hR s) (hRnz s)
      have h0 : (G1 s * R s - G s * R1 s) / R s ^ 2 = 0 := by
        have := hWr s hs.1
        rw [div_eq_zero_iff]; left; linear_combination this
      rw [h0] at k
      exact k.hasDerivWithinAt
    exact constant_of_has_deriv_right_zero hc hder t ⟨ht, le_rfl⟩
  have hGk : ∀ t, y₀ ≤ t → G t = κ * R t := fun t ht => by
    have := hq t ht; rwa [div_eq_iff (hRnz t)] at this
  have hG1k : ∀ t, y₀ ≤ t → G1 t = κ * R1 t := fun t ht => by
    apply mul_left_cancel₀ (hRnz t)
    linear_combination (hWr t ht) + R1 t * (hGk t ht)
  -- Step 2: `H = e^{y²/(2d)}G` and `W = H''`
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun y => Real.exp (y ^ 2 / (2 * d)) := ⟨_, rfl⟩
  have hEd : ∀ y, HasDerivAt E (y / d * E y) y := by
    intro y
    rw [hE]
    have := ((hasDerivAt_pow 2 y).div_const (2 * d)).exp
    refine this.congr_deriv ?_
    field_simp
    ring
  have hEpos : ∀ y, 0 < E y := fun y => by rw [hE]; exact Real.exp_pos _
  set c : ℂ := β + 1 with hc
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℂ, H = fun y => ((E y : ℝ) : ℂ) * G y := ⟨_, rfl⟩
  obtain ⟨H1, hH1⟩ : ∃ H1 : ℝ → ℂ,
      H1 = fun y => ((E y : ℝ) : ℂ) * (G1 y + ((y / d : ℝ) : ℂ) * G y) := ⟨_, rfl⟩
  obtain ⟨W, hWd⟩ : ∃ W : ℝ → ℂ, W = fun y : ℝ => ((y : ℂ) * H1 y + c * H y) / d := ⟨_, rfl⟩
  obtain ⟨W1, hW1d⟩ : ∃ W1 : ℝ → ℂ,
      W1 = fun y : ℝ => ((c + 1) * H1 y + (y : ℂ) * W y) / d := ⟨_, rfl⟩
  obtain ⟨W2, hW2d⟩ : ∃ W2 : ℝ → ℂ,
      W2 = fun y : ℝ => ((c + 2) * W y + (y : ℂ) * W1 y) / d := ⟨_, rfl⟩
  have hHd : ∀ y, HasDerivAt H (H1 y) y := by
    intro y
    have k := ((hEd y).ofReal_comp).mul (hG y)
    rw [hH, hH1]
    refine k.congr_deriv ?_
    push_cast
    ring
  have hH1d : ∀ y, HasDerivAt H1 (W y) y := by
    intro y
    have hl : HasDerivAt (fun y : ℝ => ((y / d : ℝ) : ℂ)) ((1 / d : ℝ) : ℂ) y := by
      have := ((hasDerivAt_id y).div_const d).ofReal_comp
      simpa using this
    have k := ((hEd y).ofReal_comp).mul ((hG1 y).add (hl.mul (hG y)))
    rw [hH1, hWd]
    refine k.congr_deriv ?_
    simp only [hH, hH1, Pi.add_apply, Pi.mul_apply]
    have ho := hodeG y
    push_cast at ho ⊢
    have hG2 : G2 y = (β * G y - (y : ℂ) * G1 y) / d := by
      field_simp; linear_combination ho
    rw [hG2]
    field_simp
    ring
  have hWdd : ∀ y, HasDerivAt W (W1 y) y := by
    intro y
    have k := ((((hasDerivAt_id' y).ofReal_comp).mul (hH1d y)).add ((hHd y).const_mul c)).div_const
      (d : ℂ)
    rw [hWd, hW1d]
    refine k.congr_deriv ?_
    simp only [hWd]
    push_cast
    ring
  have hW1dd : ∀ y, HasDerivAt W1 (W2 y) y := by
    intro y
    have k := (((hH1d y).const_mul (c + 1)).add
      (((hasDerivAt_id' y).ofReal_comp).mul (hWdd y))).div_const (d : ℂ)
    rw [hW1d, hW2d]
    refine k.congr_deriv ?_
    push_cast
    ring
  have hodeW : ∀ y, 0 ≤ y → (d : ℂ) * W2 y - (y : ℂ) * W1 y = (c + 2) * W y := by
    intro y _
    rw [hW2d]
    field_simp
    ring
  have hH10 : H1 0 = 0 := by rw [hH1]; simp [hG10]
  have hH0 : H 0 = 1 := by rw [hH, hE]; simp [hG0]
  have hW10 : W1 0 = 0 := by rw [hW1d]; simp [hH10]
  have hW0 : W 0 ≠ 0 := by
    rw [hWd]
    simp only [Complex.ofReal_zero, zero_mul, zero_add, hH0, mul_one]
    have hc0 : c ≠ 0 := by
      rw [hc]; intro h0; apply hβ1; linear_combination h0
    exact div_ne_zero hc0 hd'
  -- Step 3: the boundary term
  set K := 12 + 2 * ‖β‖ with hK
  have hK0 : 0 ≤ K := by positivity
  have hshift := recessive_shift_bound hd hy₀ hlam hRb
  have hUre : ∀ t, y₀ ≤ t → (R1 t / R t).re ≤ -(t / d) + K / t := by
    intro t ht
    have h1 := (Complex.re_le_norm _).trans (hshift t ht)
    rw [Complex.add_re, Complex.ofReal_re] at h1
    linarith
  have hgrow := recessive_growth hd hy₀ hK0 hR hRnz hUre
  set L := K / y₀ with hL
  have hL0 : 0 ≤ L := by positivity
  have hH1b : ∀ t, y₀ ≤ t → ‖H1 t‖ ≤ L * ‖H t‖ := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hy₀ ht
    have e : H1 t = H t * (R1 t / R t + ((t / d : ℝ) : ℂ)) := by
      rw [hH1, hH]
      simp only
      rw [hG1k t ht, hGk t ht]
      field_simp [hRnz t]
    rw [e, norm_mul, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc ‖R1 t / R t + ((t / d : ℝ) : ℂ)‖ ≤ K / t := hshift t ht
      _ ≤ K / y₀ := div_le_div_of_nonneg_left hK0 hy₀ ht
  set N₀ := ‖R y₀‖ ^ 2 * Real.exp (y₀ ^ 2 / d - 2 * K) with hN₀
  have hHsq : ∀ t, y₀ ≤ t → Real.exp (-(t ^ 2 / (2 * d))) * ‖H t‖ ^ 2 ≤
      ‖κ‖ ^ 2 * N₀ * Real.exp (4 * K ^ 2 * d / y₀ ^ 2) * Real.exp (-(t ^ 2 / (4 * d))) := by
    intro t ht
    have hHt : ‖H t‖ ^ 2 = ‖κ‖ ^ 2 * (‖R t‖ ^ 2 * Real.exp (t ^ 2 / d)) := by
      rw [hH]
      simp only
      rw [hGk t ht, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hEpos t), hE]
      simp only
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
      have : ((2 : ℕ) : ℝ) * (t ^ 2 / (2 * d)) = t ^ 2 / d := by
        rw [Nat.cast_ofNat]; field_simp
      rw [this]
      ring
    rw [hHt]
    have hg := hgrow t ht
    have hexp : Real.exp (-(t ^ 2 / (2 * d))) * Real.exp (2 * K * t / y₀) ≤
        Real.exp (4 * K ^ 2 * d / y₀ ^ 2) * Real.exp (-(t ^ 2 / (4 * d))) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have h1 : -(t ^ 2 / (2 * d)) + 2 * K * t / y₀ - (4 * K ^ 2 * d / y₀ ^ 2 + -(t ^ 2 / (4 * d)))
          = -((t - 4 * K * d / y₀) ^ 2 / (4 * d)) := by
        field_simp; ring
      have h2 : 0 ≤ (t - 4 * K * d / y₀) ^ 2 / (4 * d) := by positivity
      linarith
    calc Real.exp (-(t ^ 2 / (2 * d))) * (‖κ‖ ^ 2 * (‖R t‖ ^ 2 * Real.exp (t ^ 2 / d))) ≤
        Real.exp (-(t ^ 2 / (2 * d))) * (‖κ‖ ^ 2 * (N₀ * Real.exp (2 * K * t / y₀))) := by
          gcongr
      _ = ‖κ‖ ^ 2 * N₀ * (Real.exp (-(t ^ 2 / (2 * d))) * Real.exp (2 * K * t / y₀)) := by ring
      _ ≤ ‖κ‖ ^ 2 * N₀ * (Real.exp (4 * K ^ 2 * d / y₀ ^ 2) * Real.exp (-(t ^ 2 / (4 * d)))) := by
          gcongr
      _ = _ := by ring
  set M := ((L + ‖c‖) / d) * ((‖c + 1‖ * L + (L + ‖c‖) / d) / d) with hM
  have hM0 : 0 ≤ M := by positivity
  have hlim : Tendsto (fun Y => Real.exp (-(Y ^ 2 / (2 * d))) * (‖W1 Y‖ * ‖W Y‖)) atTop
      (𝓝 0) := by
    have hT := (tendsto_pow_mul_exp_neg_sq 3 (by positivity : (0 : ℝ) < 4 * d)).const_mul
      (M * (‖κ‖ ^ 2 * N₀ * Real.exp (4 * K ^ 2 * d / y₀ ^ 2)))
    rw [mul_zero] at hT
    refine squeeze_zero' ?_ ?_ hT
    · filter_upwards with Y
      positivity
    · filter_upwards [eventually_ge_atTop (max y₀ 1)] with Y hY
      have hYy : y₀ ≤ Y := le_trans (le_max_left _ _) hY
      have hY1 : 1 ≤ Y := le_trans (le_max_right _ _) hY
      have hWb := hermite_W_bounds (h := H Y) (h1 := H1 Y) (w := W Y) (w1 := W1 Y) (c := c)
        hY1 hd hL0 (hH1b Y hYy) (by rw [hWd]) (by rw [hW1d])
      have hsq := hHsq Y hYy
      calc Real.exp (-(Y ^ 2 / (2 * d))) * (‖W1 Y‖ * ‖W Y‖) ≤
          Real.exp (-(Y ^ 2 / (2 * d))) * (Y ^ 3 * M * ‖H Y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hWb (Real.exp_pos _).le
        _ = Y ^ 3 * M * (Real.exp (-(Y ^ 2 / (2 * d))) * ‖H Y‖ ^ 2) := by ring
        _ ≤ Y ^ 3 * M * (‖κ‖ ^ 2 * N₀ * Real.exp (4 * K ^ 2 * d / y₀ ^ 2) *
            Real.exp (-(Y ^ 2 / (4 * d)))) := by
            have : 0 ≤ Y ^ 3 * M := by positivity
            exact mul_le_mul_of_nonneg_left hsq this
        _ = M * (‖κ‖ ^ 2 * N₀ * Real.exp (4 * K ^ 2 * d / y₀ ^ 2)) *
            (Y ^ 3 * Real.exp (-(Y ^ 2 / (4 * d)))) := by ring
  -- Step 4: the energy identity
  obtain ⟨-, hre⟩ := energy_sign (P := W) (P1 := W1) (P2 := W2) (γ := c + 2) hd hWdd hW1dd
    hodeW hW10 hW0 hlim
  rw [hc] at hre
  simp only [Complex.add_re, Complex.one_re] at hre
  norm_num at hre
  linarith

end NonRecessiveMain

section EvenAssembly

/-- Gaussian decay against `y⁻⁵`: `e^{-(y² - y₁²)/D} ≤ 6D³e^{y₁²/D}/y₁ · y⁻⁵` for `y ≥ y₁ > 0`. -/
lemma exp_gauss_le_inv_pow5 {y₁ y D : ℝ} (hy₁ : 0 < y₁) (hy : y₁ ≤ y) (hD : 0 < D) :
    Real.exp (-((y ^ 2 - y₁ ^ 2) / D)) ≤ 6 * D ^ 3 * Real.exp (y₁ ^ 2 / D) / y₁ * (1 / y ^ 5) := by
  have hy0 : 0 < y := lt_of_lt_of_le hy₁ hy
  have h3 := Real.pow_div_factorial_le_exp (y ^ 2 / D) (by positivity) 3
  have hpos : 0 < y ^ 6 / (6 * D ^ 3) := by positivity
  have hge : y ^ 6 / (6 * D ^ 3) ≤ Real.exp (y ^ 2 / D) := by
    have e : (y ^ 2 / D) ^ 3 / ((Nat.factorial 3 : ℕ) : ℝ) = y ^ 6 / (6 * D ^ 3) := by
      norm_num [Nat.factorial]; field_simp
    rw [← e]; exact h3
  have hE : Real.exp (-(y ^ 2 / D)) ≤ 6 * D ^ 3 / y ^ 6 := by
    rw [Real.exp_neg]
    calc (Real.exp (y ^ 2 / D))⁻¹ ≤ (y ^ 6 / (6 * D ^ 3))⁻¹ := inv_anti₀ hpos hge
      _ = 6 * D ^ 3 / y ^ 6 := by rw [inv_div]
  have hsplit : -((y ^ 2 - y₁ ^ 2) / D) = y₁ ^ 2 / D + -(y ^ 2 / D) := by ring
  rw [hsplit, Real.exp_add]
  have hy6 : y₁ * y ^ 5 ≤ y ^ 6 := by
    have : y ^ 6 = y * y ^ 5 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hy (by positivity)
  calc Real.exp (y₁ ^ 2 / D) * Real.exp (-(y ^ 2 / D)) ≤ Real.exp (y₁ ^ 2 / D) *
      (6 * D ^ 3 / y ^ 6) := mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le
    _ ≤ Real.exp (y₁ ^ 2 / D) * (6 * D ^ 3 / (y₁ * y ^ 5)) := by
        gcongr
    _ = _ := by field_simp

set_option maxHeartbeats 8000000 in
/-- **The even expansion in the scaled variable** (`lowv4:Vexp`, `a = 1`): for a compact set
`K` of parameters with `β ≠ -1` and `Re β > -3`, there are `Y, C` such that for `β ∈ K`,
`y ≥ Y` the even solution `G` of `dG'' + yG' = βG` does not vanish and
`|G'/G - β/y + dβ(β - 1)/y³| ≤ C/y⁵`. The proof: compactness bounds the escape constant
(`even_not_recessive` and continuity of `recUlow`, `serSol`), `even_escape` starts the forward
estimate, and `dominant_second_order` with `dominant_expansion` gives the expansion. -/
theorem even_expansion_scaled {d : ℝ} {K : Set ℂ} (hd : 0 < d) (hK : IsCompact K)
    (hK1 : ∀ β ∈ K, β ≠ -1) (hK3 : ∀ β ∈ K, -3 < β.re) :
    ∃ Y C : ℝ, 0 < Y ∧ ∀ β ∈ K, ∀ y, Y ≤ y → serSol d 1 0 β y ≠ 0 ∧
      ‖serSol1 d 1 0 β y / serSol d 1 0 β y - (β / y - d * β * (β - 1) / y ^ 3)‖ ≤ C / y ^ 5 := by
  -- a bound for `|β|`
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn (f := fun β : ℂ => β) continuousOn_id
  set B := max B₀ 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ β ∈ K, ‖β‖ ≤ B := fun β hβ => (hB₀ β hβ).trans (le_max_left _ _)
  -- the matching point `y₀`
  set y₀ := 1 + 288 * d + 32 * d * B with hy₀def
  have hy₀1 : 1 ≤ y₀ := by have : 0 ≤ 288 * d + 32 * d * B := by positivity
                           linarith
  have hy₀ : 0 < y₀ := by linarith
  have hy₀sq : y₀ ≤ y₀ ^ 2 := by nlinarith
  have h200 : 200 * d ≤ 1 * y₀ ^ 2 := by
    have : 0 ≤ 32 * d * B := by positivity
    nlinarith
  have h288 : 288 * d ≤ 1 * y₀ ^ 2 := by
    have : 0 ≤ 32 * d * B := by positivity
    nlinarith
  have hdisc : ∀ β ∈ K, 32 * d * ‖β‖ < (1 * y₀) ^ 2 := by
    intro β hβ
    have : 32 * d * ‖β‖ ≤ 32 * d * B := by have := hB β hβ; gcongr
    nlinarith
  have hlow32 : ∀ β ∈ K, 32 * d * ‖β‖ ≤ (1 * y₀) ^ 2 := fun β hβ => (hdisc β hβ).le
  have hlow16 : ∀ β ∈ K, 16 * d * ‖β‖ ≤ (1 * y₀) ^ 2 := by
    intro β hβ; have := hlow32 β hβ; have : 0 ≤ 16 * d * ‖β‖ := by positivity
    linarith
  -- continuity in `β` of the Wronskian quotient
  have hKdisc : K ⊆ lowDisc d 1 y₀ := fun β hβ => hdisc β hβ
  have hUc : ContinuousOn (recUlow d 1 y₀) K :=
    ((recUlow_differentiableOn one_pos hd hy₀ (by linarith)).continuousOn).mono hKdisc
  have hGc : Continuous fun β => serSol d 1 0 β y₀ :=
    (serSol_differentiable hd 1 (by norm_num) y₀).continuous
  have hG1c : Continuous fun β => serSol1 d 1 0 β y₀ :=
    (serSol1_differentiable hd 1 (by norm_num) y₀).continuous
  set φ : ℂ → ℂ := fun β => serSol1 d 1 0 β y₀ - recUlow d 1 y₀ β * serSol d 1 0 β y₀ with hφ
  have hφc : ContinuousOn φ K :=
    hG1c.continuousOn.sub (hUc.mul hGc.continuousOn)
  -- the recessive solutions and the nonvanishing of `φ`
  have hrec : ∀ β ∈ K, ∃ R R1 R2 : ℝ → ℂ, (∀ x, HasDerivAt R (R1 x) x) ∧
      (∀ x, HasDerivAt R1 (R2 x) x) ∧
      (∀ x, y₀ ≤ x → (d : ℂ) * R2 x + ((1 * x : ℝ) : ℂ) * R1 x = β * R x) ∧
      (∀ x, R x ≠ 0) ∧ (∀ x, y₀ ≤ x → ‖R1 x / R x - rootVmd 1 d β x‖ ≤ 12 / x) ∧
      recUlow d 1 y₀ β = R1 y₀ / R y₀ := by
    intro β hβ
    obtain ⟨R, R1, R2, hR, hR1, -, -, hodeR, hRnz, -, hRb⟩ :=
      recessive_exists_low (lam := β) one_pos hd hy₀ (by linarith) (hlow32 β hβ)
    exact ⟨R, R1, R2, hR, hR1, hodeR, hRnz, hRb,
      recUlow_eq one_pos hd hy₀ (by linarith) (hlow32 β hβ) hR hR1 hodeR (fun x _ => hRnz x) hRb⟩
  have hφ0 : ∀ β ∈ K, 0 < ‖φ β‖ := by
    intro β hβ
    obtain ⟨R, R1, R2, hR, hR1, hodeR, hRnz, hRb, hU⟩ := hrec β hβ
    have hnr := even_not_recessive hd hy₀ (hlow16 β hβ) (hK1 β hβ) (hK3 β hβ) hR hR1 hodeR hRnz hRb
    apply norm_pos_iff.mpr
    intro h0
    apply hnr
    have : φ β = serSol1 d 1 0 β y₀ - R1 y₀ / R y₀ * serSol d 1 0 β y₀ := by rw [hφ]; simp only; rw [hU]
    rw [this] at h0
    have hR0 := hRnz y₀
    field_simp at h0
    linear_combination h0
  obtain ⟨m, hm0, hm⟩ := hK.exists_forall_le' hφc.norm hφ0
  obtain ⟨Mψ₀, hMψ₀⟩ := hK.exists_bound_of_continuousOn hGc.continuousOn
  set Mψ := max Mψ₀ 0 with hMψdef
  have hMψ0 : 0 ≤ Mψ := le_max_right _ _
  have hMψ : ∀ β ∈ K, ‖serSol d 1 0 β y₀‖ ≤ Mψ := fun β hβ => (hMψ₀ β hβ).trans (le_max_left _ _)
  set Sst := Mψ / m + 8 * d / (1 * y₀) with hSst
  have hSst0 : 0 ≤ Sst := by positivity
  -- the escape point `y₁`
  set y₁ := 2 * y₀ + 73728 * Sst + 127401984 * d + 2048 * d ^ 2 * B + 80 * d + 16 * d * B + 1
    with hy₁def
  have hy₁ge : 2 * y₀ ≤ y₁ := by
    have : 0 ≤ 73728 * Sst + 127401984 * d + 2048 * d ^ 2 * B + 80 * d + 16 * d * B := by
      positivity
    linarith
  have hy₁1 : 1 ≤ y₁ := by linarith
  have hy₁0 : 0 < y₁ := by linarith
  have hy₁sq : y₁ ≤ y₁ ^ 2 := by nlinarith
  have hy₁4 : y₁ ≤ y₁ ^ 4 := by
    have : y₁ ^ 2 ≤ y₁ ^ 4 := by nlinarith
    linarith
  -- constants
  set E₁ := y₁ / (32 * d) with hE₁
  set Mm := E₁ + 8 * d * B / y₁ ^ 3 + 4 * d * B * E₁ / y₁ ^ 2 with hMm
  set Cexp := 6 * (16 * d) ^ 3 * Real.exp (y₁ ^ 2 / (16 * d)) / y₁ with hCexp
  refine ⟨y₁, Mm * Cexp + 1792 * d ^ 2 * B + (12 * d ^ 2 * B ^ 3 + 160 * 1 * d ^ 2 * B ^ 2),
    hy₁0, ?_⟩
  intro β hβ
  obtain ⟨R, R1, R2, hR, hR1, hodeR, hRnz, hRb, hU⟩ := hrec β hβ
  have hβB := hB β hβ
  set G := serSol d 1 0 β with hGdef
  set G1 := serSol1 d 1 0 β with hG1def
  set G2 := serSol2 d 1 0 β with hG2def
  have hG : ∀ x, HasDerivAt G (G1 x) x := fun x => serSol_hasDerivAt hd 1 (by norm_num) β x
  have hG1 : ∀ x, HasDerivAt G1 (G2 x) x := fun x => serSol1_hasDerivAt hd 1 (by norm_num) β x
  have hodeG : ∀ x, (d : ℂ) * G2 x + ((1 * x : ℝ) : ℂ) * G1 x = β * G x := fun x =>
    serSol_ode hd 1 (by norm_num) β x
  have hW0 : R y₀ * G1 y₀ - R1 y₀ * G y₀ ≠ 0 :=
    even_not_recessive hd hy₀ (hlow16 β hβ) (hK1 β hβ) (hK3 β hβ) hR hR1 hodeR hRnz hRb
  -- the escape constant
  have hS : ‖G y₀ * R y₀ / (R y₀ * G1 y₀ - R1 y₀ * G y₀)‖ + 8 * d / (1 * y₀) ≤ Sst := by
    have hR0 := hRnz y₀
    have e : G y₀ * R y₀ / (R y₀ * G1 y₀ - R1 y₀ * G y₀) = G y₀ / φ β := by
      have hφβ : φ β = G1 y₀ - R1 y₀ / R y₀ * G y₀ := by rw [hφ]; simp only; rw [hU]
      have hφ0' : φ β ≠ 0 := norm_pos_iff.mp (hφ0 β hβ)
      rw [hφβ] at hφ0' ⊢
      field_simp
    rw [e, norm_div]
    have h1 : ‖G y₀‖ / ‖φ β‖ ≤ Mψ / m := by
      apply div_le_div₀ hMψ0 (hMψ β hβ) hm0 (hm β hβ)
    rw [hSst]
    linarith
  -- escape at every `y ≥ y₁`
  have hesc : ∀ y, y₁ ≤ y → G y ≠ 0 ∧ ‖G1 y / G y - rootV 1 d β y‖ ≤ 1 * y / (32 * d) := by
    intro y hy
    have hyy : y₀ ≤ y := by linarith
    have hy2 : 2 * y₀ ^ 2 ≤ y ^ 2 := by nlinarith
    have hyS : 73728 * (‖G y₀ * R y₀ / (R y₀ * G1 y₀ - R1 y₀ * G y₀)‖ + 8 * d / (1 * y₀)) ≤ y := by
      have : 73728 * Sst ≤ y₁ := by
        have : 0 ≤ 2 * y₀ + 127401984 * d + 2048 * d ^ 2 * B + 80 * d + 16 * d * B + 1 := by
          positivity
        linarith
      nlinarith
    have hya : 127401984 * d ≤ 1 * y ^ 2 := by
      have h1 : 127401984 * d ≤ y₁ := by
        have : 0 ≤ 2 * y₀ + 73728 * Sst + 2048 * d ^ 2 * B + 80 * d + 16 * d * B + 1 := by
          positivity
        linarith
      nlinarith
    exact even_escape one_pos hd hy₀ (by linarith) (hlow16 β hβ) hG hG1 hR hR1
      (fun x _ => hodeG x) hodeR hRnz hRb hW0 hyy hy2 hyS hya
  -- the forward second-order estimate from `y₁`
  have h80 : 80 * d ≤ 1 * y₁ ^ 2 := by
    have : 80 * d ≤ y₁ := by
      have : 0 ≤ 2 * y₀ + 73728 * Sst + 127401984 * d + 2048 * d ^ 2 * B + 16 * d * B + 1 := by
        positivity
      linarith
    nlinarith
  have hl16 : 16 * d * ‖β‖ ≤ (1 * y₁) ^ 2 := by
    have : 16 * d * ‖β‖ ≤ 16 * d * B := by gcongr
    have : 16 * d * B ≤ y₁ := by
      have : 0 ≤ 2 * y₀ + 73728 * Sst + 127401984 * d + 2048 * d ^ 2 * B + 80 * d + 1 := by
        positivity
      linarith
    nlinarith
  have hl2048 : 2048 * d ^ 2 * ‖β‖ ≤ 1 ^ 3 * y₁ ^ 4 := by
    have : 2048 * d ^ 2 * ‖β‖ ≤ 2048 * d ^ 2 * B := by gcongr
    have : 2048 * d ^ 2 * B ≤ y₁ := by
      have : 0 ≤ 2 * y₀ + 73728 * Sst + 127401984 * d + 80 * d + 16 * d * B + 1 := by
        positivity
      linarith
    nlinarith
  have hstart := (hesc y₁ le_rfl).2
  have hso := dominant_second_order (a := 1) one_pos hd hy₁0 h80 hl16 hl2048 hG hG1
    (fun x _ => hodeG x) (fun x hx => (hesc x hx).1) hstart
  intro y hy
  refine ⟨(hesc y hy).1, ?_⟩
  have hy0 : 0 < y := by linarith
  have hsoy := hso y hy
  -- the memory coefficient
  have he1 : ‖G1 y₁ / G y₁ - rootV 1 d β y₁‖ ≤ E₁ := by
    rw [hE₁]; have := hstart; rwa [one_mul] at this
  have hh1 : ‖(d : ℂ) * ((1 : ℝ) : ℂ) * rootV 1 d β y₁ / rootQ 1 d β y₁ ^ 2‖ ≤
      8 * d * B / y₁ ^ 3 := by
    have := (dominant_bounds (a := 1) hd one_pos hl16 hy₁0 le_rfl).2.1
    calc _ ≤ 8 * d * ‖β‖ / (1 ^ 2 * y₁ ^ 3) := this
      _ ≤ 8 * d * B / y₁ ^ 3 := by rw [one_pow, one_mul]; gcongr
  have hmem : ‖(G1 y₁ / G y₁ - rootV 1 d β y₁) -
        (d : ℂ) * ((1 : ℝ) : ℂ) * rootV 1 d β y₁ / rootQ 1 d β y₁ ^ 2‖ +
      4 * d * ‖β‖ * ‖G1 y₁ / G y₁ - rootV 1 d β y₁‖ / (1 ^ 2 * y₁ ^ 2) ≤ Mm := by
    have k1 := (norm_sub_le _ _).trans (add_le_add he1 hh1)
    have k2 : 4 * d * ‖β‖ * ‖G1 y₁ / G y₁ - rootV 1 d β y₁‖ / (1 ^ 2 * y₁ ^ 2) ≤
        4 * d * B * E₁ / y₁ ^ 2 := by
      rw [one_pow, one_mul]
      gcongr
    rw [hMm]
    linarith
  have hexp : Real.exp (-(1 / (8 * d) * (y ^ 2 - y₁ ^ 2) / 2)) ≤ Cexp * (1 / y ^ 5) := by
    have e : -(1 / (8 * d) * (y ^ 2 - y₁ ^ 2) / 2) = -((y ^ 2 - y₁ ^ 2) / (16 * d)) := by
      field_simp; ring
    rw [e, hCexp]
    exact exp_gauss_le_inv_pow5 hy₁0 hy (by positivity)
  have hεb : ‖(G1 y / G y - rootV 1 d β y) -
      (d : ℂ) * ((1 : ℝ) : ℂ) * rootV 1 d β y / rootQ 1 d β y ^ 2‖ ≤
      Mm * Cexp / y ^ 5 + 1792 * d ^ 2 * B / y ^ 5 := by
    have hMm0 : 0 ≤ Mm := by positivity
    calc _ ≤ _ := hsoy
      _ ≤ Mm * (Cexp * (1 / y ^ 5)) + 1792 * d ^ 2 * B / (1 ^ 3 * y ^ 5) := by
          gcongr
      _ = Mm * Cexp / y ^ 5 + 1792 * d ^ 2 * B / y ^ 5 := by ring
  -- the algebraic expansion
  have hexpn := dominant_expansion (a := 1) (x := y) hd one_pos hl16 hy₁0 hy
  have hexpn' : ‖rootV 1 d β y + (d : ℂ) * ((1 : ℝ) : ℂ) * rootV 1 d β y / rootQ 1 d β y ^ 2 -
      (β / y - d * β * (β - 1) / y ^ 3)‖ ≤ (12 * d ^ 2 * B ^ 3 + 160 * 1 * d ^ 2 * B ^ 2) / y ^ 5 := by
    have e : (β / y - d * β * (β - 1) / y ^ 3 : ℂ) = β / ((1 * y : ℝ) : ℂ) -
        d * β ^ 2 / ((1 * y : ℝ) : ℂ) ^ 3 + d * ((1 : ℝ) : ℂ) * β / ((1 * y : ℝ) : ℂ) ^ 3 := by
      push_cast; ring
    rw [e]
    calc _ ≤ _ := hexpn
      _ ≤ (12 * d ^ 2 * B ^ 3 + 160 * 1 * d ^ 2 * B ^ 2) / y ^ 5 := by
          rw [one_mul]
          gcongr
  have hsplit : G1 y / G y - (β / y - d * β * (β - 1) / y ^ 3) =
      ((G1 y / G y - rootV 1 d β y) - (d : ℂ) * ((1 : ℝ) : ℂ) * rootV 1 d β y / rootQ 1 d β y ^ 2) +
      (rootV 1 d β y + (d : ℂ) * ((1 : ℝ) : ℂ) * rootV 1 d β y / rootQ 1 d β y ^ 2 -
        (β / y - d * β * (β - 1) / y ^ 3)) := by ring
  rw [hsplit]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ (Mm * Cexp / y ^ 5 + 1792 * d ^ 2 * B / y ^ 5) +
        (12 * d ^ 2 * B ^ 3 + 160 * 1 * d ^ 2 * B ^ 2) / y ^ 5 := add_le_add hεb hexpn'
    _ = _ := by ring

end EvenAssembly

section Rescale

/-- The series coefficients scale: `κₙ(d, a, aβ) = aⁿκₙ(d, 1, β)` (even case). -/
lemma serCoef_scale (d a : ℝ) (β : ℂ) (n : ℕ) :
    serCoef d a 0 ((a : ℂ) * β) n = (a : ℂ) ^ n * serCoef d 1 0 β n := by
  induction n with
  | zero => simp [serCoef_zero]
  | succ n ih =>
    rw [serCoef_succ, serCoef_succ, ih]
    push_cast
    ring

/-- `g(x; aβ) = G(√a x; β)`: the even solution of `dg'' + axg' = aβg` is the rescaled even
solution of `dG'' + yG' = βG`. -/
lemma serSol_scale (d : ℝ) {a : ℝ} (ha : 0 ≤ a) (β : ℂ) (x : ℝ) :
    serSol d a 0 ((a : ℂ) * β) x = serSol d 1 0 β (Real.sqrt a * x) := by
  unfold serSol
  congr 1
  funext n
  rw [serCoef_scale]
  have hs : ((Real.sqrt a : ℝ) : ℂ) ^ 2 = (a : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt ha]
  push_cast
  simp only [add_zero, mul_pow]
  rw [pow_mul ((Real.sqrt a : ℝ) : ℂ) 2 n, hs]
  ring

/-- `g'(x; aβ) = √a G'(√a x; β)`. -/
lemma serSol1_scale {d : ℝ} (hd : 0 < d) {a : ℝ} (ha : 0 ≤ a) (β : ℂ) (x : ℝ) :
    serSol1 d a 0 ((a : ℂ) * β) x = (Real.sqrt a : ℂ) * serSol1 d 1 0 β (Real.sqrt a * x) := by
  have h1 := serSol_hasDerivAt (p := 0) hd a (by norm_num) ((a : ℂ) * β) x
  have h2 := (serSol_hasDerivAt (p := 0) hd 1 (by norm_num) β (Real.sqrt a * x)).scomp x
    ((hasDerivAt_id x).const_mul (Real.sqrt a))
  have hf : serSol d a 0 ((a : ℂ) * β) = (serSol d 1 0 β) ∘ (fun x => Real.sqrt a * x) := by
    funext y; simp only [Function.comp]; exact serSol_scale d ha β y
  rw [hf] at h1
  have := h1.unique h2
  rw [this, Complex.real_smul]
  simp

set_option maxHeartbeats 2000000 in
/-- **Lemma `lowv4:outer`, equation `(lowv4:Vexp)`.** For `b` in a compact set with `b ≠ 0`
and `Re b > -1` (the paper's region `Re b > -1/4`, `b ≠ 0` is contained in it), there are
`A₀, C` such that for `a ≥ A₀` and `x ≥ 1/2` the even solution `g` of
`dg'' + axg' = (2ab - a)g`, `g(0) = 1`, `g'(0) = 0` (that is, `e^{-ax²/(2d)}M(b, 1/2, ax²/(2d))`,
so that `g'/g = 𝒱_d`) does not vanish and
`|g'/g - (2b - 1)/x + 2d(1 - b)(1 - 2b)/(ax³)| ≤ C/(a²x⁵)`. -/
theorem lowv4_Vexp {d : ℝ} {Kb : Set ℂ} (hd : 0 < d) (hK : IsCompact Kb)
    (hK0 : ∀ b ∈ Kb, b ≠ 0) (hKre : ∀ b ∈ Kb, -1 < b.re) :
    ∃ A₀ C : ℝ, 0 < A₀ ∧ ∀ a, A₀ ≤ a → ∀ b ∈ Kb, ∀ x, 1 / 2 ≤ x →
      serSol d a 0 (2 * a * b - a) x ≠ 0 ∧
      ‖serSol1 d a 0 (2 * a * b - a) x / serSol d a 0 (2 * a * b - a) x -
          ((2 * b - 1) / x - 2 * d * (1 - b) * (1 - 2 * b) / (a * x ^ 3))‖ ≤ C / (a ^ 2 * x ^ 5) := by
  set K := (fun b : ℂ => 2 * b - 1) '' Kb with hKdef
  have hKc : IsCompact K := hK.image (by fun_prop)
  have hK1 : ∀ β ∈ K, β ≠ -1 := by
    rintro β ⟨b, hb, rfl⟩ h
    apply hK0 b hb
    linear_combination h / 2
  have hK3 : ∀ β ∈ K, -3 < β.re := by
    rintro β ⟨b, hb, rfl⟩
    have := hKre b hb
    simp only [Complex.sub_re, Complex.mul_re, Complex.one_re]
    norm_num
    linarith
  obtain ⟨Y, C, hY, hYC⟩ := even_expansion_scaled hd hKc hK1 hK3
  refine ⟨4 * Y ^ 2, C, by positivity, ?_⟩
  intro a ha b hb x hx
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hx0 : 0 < x := by linarith
  set s := Real.sqrt a with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr ha0
  have hs2 : s ^ 2 = a := Real.sq_sqrt ha0.le
  have hsY : 2 * Y ≤ s := by
    rw [hs]
    have : Real.sqrt (4 * Y ^ 2) = 2 * Y := by
      rw [show (4 : ℝ) * Y ^ 2 = (2 * Y) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [← this]
    exact Real.sqrt_le_sqrt ha
  have hyY : Y ≤ s * x := by nlinarith
  set β := 2 * b - 1 with hβ
  have hβK : β ∈ K := ⟨b, hb, rfl⟩
  have hlam : (2 * (a : ℂ) * b - a) = (a : ℂ) * β := by rw [hβ]; ring
  rw [hlam, serSol_scale d ha0.le, serSol1_scale hd ha0.le]
  obtain ⟨hne, hexp⟩ := hYC β hβK (s * x) hyY
  refine ⟨hne, ?_⟩
  set W := serSol1 d 1 0 β (s * x) / serSol d 1 0 β (s * x) with hW
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have haC : (a : ℂ) = (s : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, hs2]
  have e : (s : ℂ) * serSol1 d 1 0 β (s * x) / serSol d 1 0 β (s * x) -
      ((2 * b - 1) / x - 2 * d * (1 - b) * (1 - 2 * b) / (a * x ^ 3)) =
      (s : ℂ) * (W - (β / ((s * x : ℝ) : ℂ) - d * β * (β - 1) / ((s * x : ℝ) : ℂ) ^ 3)) := by
    rw [hW, haC, hβ]
    push_cast
    field_simp
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
  calc s * ‖W - (β / ((s * x : ℝ) : ℂ) - d * β * (β - 1) / ((s * x : ℝ) : ℂ) ^ 3)‖ ≤
      s * (C / (s * x) ^ 5) := mul_le_mul_of_nonneg_left hexp hs0.le
    _ = C / (a ^ 2 * x ^ 5) := by
        rw [← hs2]
        field_simp

end Rescale

section OuterCoefficient

/-- The two shooting constructions agree for `d = 1`: `shU 1 a λ 1 X = shootU a λ X`. -/
lemma shU_one_eq (a : ℝ) (lam : ℂ) (X : ℝ) : shU 1 a lam 1 X = shootU a lam X := by
  unfold shU shootU shG shG1 shootG shootG1
  simp only [rootVmd_one]

/-- The recessive logarithmic derivative of the outer coefficient is the low-regime one:
`recU1 a λ = recUlow 1 a 1 λ`. -/
lemma recU1_eq_recUlow (a : ℝ) (lam : ℂ) : recU1 a lam = recUlow 1 a 1 lam := by
  have h : (fun n : ℕ => shootU a lam (n + 1)) = (fun n : ℕ => shU 1 a lam 1 (1 + n)) := by
    funext n; rw [shU_one_eq, add_comm]
  unfold recU1 recUlow
  rw [h]

/-- **The thermal value at `x = 1`** (`lowv4:Uexp` at the endpoint):
`|U(1) + a + 2b| ≤ (528 + 4(2B + 1)² + 40(2B + 1))/a` for the recessive logarithmic derivative
`U(1) = recUlow 1 a 1 (2ab - a)`. -/
theorem recUlow_thermal {a B : ℝ} {b : ℂ} (hB : ‖b‖ ≤ B) (ha8 : 800 ≤ a)
    (haB : 128 * (2 * B + 1) ≤ a) :
    ‖recUlow 1 a 1 (2 * a * b - a) + a + 2 * b‖ ≤
      (528 + 4 * (2 * B + 1) ^ 2 + 40 * (2 * B + 1)) / a := by
  have ha0 : 0 < a := by linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  obtain ⟨⟨gm, gm1, gm2, hm, hm1, hode, hnz, hlim, hbd⟩, hexp⟩ := lowv4_Uexp hB ha8 haB
  have hlam : 32 * 1 * ‖2 * (a : ℂ) * b - a‖ ≤ (a * 1) ^ 2 := by
    have h1 : ‖2 * (a : ℂ) * b - a‖ ≤ a * (2 * B + 1) := by
      calc ‖2 * (a : ℂ) * b - a‖ ≤ ‖2 * (a : ℂ) * b‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
        _ = 2 * a * ‖b‖ + a := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
            norm_num
        _ ≤ a * (2 * B + 1) := by nlinarith
    have h2 : 32 * (2 * B + 1) ≤ a := by linarith
    nlinarith
  have hU := recUlow_eq (d := 1) (X₁ := 1) ha0 one_pos one_pos (by linarith) hlam hm hm1
    (fun x hx => by rw [Complex.ofReal_one, one_mul]; exact hode x (by linarith))
    (fun x _ => hnz x) (fun x hx => hbd x (by linarith))
  have h1 := hexp gm gm1 gm2 hm hm1 hode (fun x _ => hnz x) hbd hlim 1 (by norm_num)
  rw [hU]
  simp only [mul_one, one_pow, div_one, Complex.ofReal_one] at h1
  exact h1

end OuterCoefficient

end ThermoBlowup
