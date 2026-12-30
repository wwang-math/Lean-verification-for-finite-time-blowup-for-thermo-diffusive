/-
Copyright (c) 2026. All rights reserved.

# Second-order expansion of the recessive logarithmic derivative (`lowv4:Uexp`)

For a recessive solution of `dg'' + axg' = λg` on `[X₁, ∞)` (`aX₁² ≥ 200d`, `32d|λ| ≤ (aX₁)²`,
`|e₋| ≤ 12/x`, `e₋ → 0`, `e₋ = g'/g - v₋`), the quasi-static part of the error is
`h = d·a·v₋/Q²`, and `ε = e₋ - h` solves `ε' = (Q/d - e₋)ε + (e₋h + h')` with
`|e₋h + h'| ≤ 66/x²`; the backward variation of constants gives

`|e₋(x) - d·a·v₋(x)/Q(x)²| ≤ 528d/(ax³)`    (`recessive_second_order`).

For `d = 1` the exact algebra `v₋ + av₋/Q² + ax + (λ/a + 1)/x = 4λ²/(ax(Q + ax)²) +
2λ(2Q + ax)/(x(Q + ax)Q²)` then gives the thermal expansion of Lemma `lowv4:outer`,

`g₋'/g₋ = -ax - (λ/a + 1)/x + O((1 + |λ|/a)²/(ax³))`,

i.e. with `λ = z - a = a(2b - 1)`: `U = -ax - 2b/x + O(a⁻¹x⁻³)` (`recessive_U_expansion`).
-/
import ThermoBlowup.RiccatiFixedPoint

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

section Expansion

variable {a d X₀ : ℝ} {lam : ℂ}

/-- The error `e₋ = g'/g - v₋` solves `e₋' = (Q/d - e₋)e₋ - av₋/Q` (low regime, general `d`). -/
lemma recessive_error_hasDerivAt_low {g g1 g2 : ℝ → ℂ} {y : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hlam : 16 * d * ‖lam‖ ≤ (a * X₀) ^ 2) (hX₀ : 0 < X₀) (hy : X₀ ≤ y)
    (hg : HasDerivAt g (g1 y) y) (hg1 : HasDerivAt g1 (g2 y) y) (hgy : g y ≠ 0)
    (hode : (d : ℂ) * g2 y + (a * y : ℝ) * g1 y = lam * g y) :
    HasDerivAt (fun x => g1 x / g x - rootVmd a d lam x)
      ((rootQ a d lam y / d - (g1 y / g y - rootVmd a d lam y)) * (g1 y / g y - rootVmd a d lam y) -
        (a : ℂ) * rootVmd a d lam y / rootQ a d lam y) y := by
  have hV := hg1.div hg hgy
  have hv := rootVmd_hasDerivAt hd ha hlam hX₀ hy
  refine ((hV.sub hv).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hquad := rootVmd_quadratic hd hlam hX₀.le hy
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hQv : rootQ a d lam y = -2 * d * rootVmd a d lam y - ((a * y : ℝ) : ℂ) := by
    unfold rootVmd; field_simp; ring
  have hg2 : g2 y = (lam * g y - (a * y : ℝ) * g1 y) / d := by
    field_simp; linear_combination hode
  have e1 : (g2 y * g y - g1 y * g1 y) / g y ^ 2 =
      (lam - ((a * y : ℝ) : ℂ) * (g1 y / g y)) / d - (g1 y / g y) ^ 2 := by
    rw [hg2]; field_simp
  rw [e1, hQv]
  generalize g1 y / g y = U
  field_simp
  linear_combination -hquad

/-- `|d·a·v/Q²| ≤ 3/x` from `ax/2 ≤ |Q|`, `|v| ≤ 3|Q|/(2d)`. -/
lemma quasi_bound {x : ℝ} {v Q : ℂ} (hd : 0 < d) (ha : 0 < a) (hx : 0 < x)
    (hQ : a * x / 2 ≤ ‖Q‖) (hv : ‖v‖ ≤ 3 * ‖Q‖ / (2 * d)) :
    ‖(d : ℂ) * a * v / Q ^ 2‖ ≤ 3 / x := by
  have hQp : 0 < ‖Q‖ := by have : 0 < a * x / 2 := by positivity
                           linarith
  rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hd, abs_of_pos ha, norm_pow,
    div_le_div_iff₀ (by positivity) hx]
  have h1 : d * ‖v‖ ≤ 3 * ‖Q‖ / 2 := by
    rw [le_div_iff₀ (by positivity)] at hv
    linarith
  have h2 : a * x ≤ 2 * ‖Q‖ := by linarith
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  nlinarith

/-- `|d·a²·v(Q - 2ax)/Q⁴| ≤ 30/x²`. -/
lemma quasi_deriv_bound {x : ℝ} {v Q : ℂ} (hd : 0 < d) (ha : 0 < a) (hx : 0 < x)
    (hQ : a * x / 2 ≤ ‖Q‖) (hv : ‖v‖ ≤ 3 * ‖Q‖ / (2 * d)) :
    ‖(d : ℂ) * a ^ 2 * v * (Q - 2 * ((a * x : ℝ) : ℂ)) / Q ^ 4‖ ≤ 30 / x ^ 2 := by
  have hQp : 0 < ‖Q‖ := by have : 0 < a * x / 2 := by positivity
                           linarith
  have hn : ‖Q - 2 * ((a * x : ℝ) : ℂ)‖ ≤ 5 * ‖Q‖ := by
    calc ‖Q - 2 * ((a * x : ℝ) : ℂ)‖ ≤ ‖Q‖ + ‖2 * ((a * x : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = ‖Q‖ + 2 * (a * x) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]; norm_num
      _ ≤ 5 * ‖Q‖ := by linarith
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hd, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, norm_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : d * ‖v‖ ≤ 3 * ‖Q‖ / 2 := by
    rw [le_div_iff₀ (by positivity)] at hv
    linarith
  have key : d * ‖v‖ * ‖Q - 2 * ((a * x : ℝ) : ℂ)‖ ≤ 15 / 2 * ‖Q‖ ^ 2 := by
    have := mul_le_mul h1 hn (norm_nonneg _) (by positivity)
    nlinarith
  have hQ4 : (a * x) ^ 2 / 4 * ‖Q‖ ^ 2 ≤ ‖Q‖ ^ 4 := by
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ a * x / 2) hQ 2
    have : (a * x) ^ 2 / 4 ≤ ‖Q‖ ^ 2 := by
      calc (a * x) ^ 2 / 4 = (a * x / 2) ^ 2 := by ring
        _ ≤ ‖Q‖ ^ 2 := hsq
    nlinarith [sq_nonneg (‖Q‖)]
  have k2 : d * a ^ 2 * ‖v‖ * ‖Q - 2 * ((a * x : ℝ) : ℂ)‖ * x ^ 2 ≤
      15 / 2 * ‖Q‖ ^ 2 * (a * x) ^ 2 := by
    have := mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ (a * x) ^ 2)
    nlinarith
  nlinarith

/-- The rate: `Re(Q/d - e) ≥ (a/(8d))x` for `Re Q ≥ ax/4`, `|e| ≤ 12/x`, `aX₁² ≥ 200d`,
`x ≥ X₁`. -/
lemma low_rate_bound {x X₁ : ℝ} {Q e : ℂ} (hd : 0 < d) (ha : 0 < a) (hX₁ : 0 < X₁)
    (haX : 200 * d ≤ a * X₁ ^ 2) (hx : X₁ ≤ x) (hQ : a * x / 4 ≤ Q.re) (he : ‖e‖ ≤ 12 / x) :
    a / (8 * d) * x ≤ (Q / d - e).re := by
  have hx0 : 0 < x := by linarith
  have h12 : 12 / x ≤ 12 * (a * x) / (200 * d) := by
    rw [div_le_div_iff₀ hx0 (by positivity)]
    have : X₁ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hX₁.le hx 2
    nlinarith
  have h3 := Complex.re_le_norm e
  rw [Complex.sub_re, Complex.div_ofReal_re]
  have h4 : a * x / 4 / d ≤ Q.re / d := div_le_div_of_nonneg_right hQ hd.le
  have h5 : a * x / 4 / d = 50 * (a * x) / (200 * d) := by field_simp; ring
  have h6 : a / (8 * d) * x = 25 * (a * x) / (200 * d) := by field_simp; ring
  have h8 : 0 ≤ (a * x) / (200 * d) := by positivity
  have h9 : 12 * (a * x) / (200 * d) = 12 * ((a * x) / (200 * d)) := by ring
  have h10 : 50 * (a * x) / (200 * d) = 50 * ((a * x) / (200 * d)) := by ring
  have h11 : 25 * (a * x) / (200 * d) = 25 * ((a * x) / (200 * d)) := by ring
  rw [h5, h10] at h4; rw [h6, h11]; rw [h9] at h12
  linarith

/-- The integrating factor `I = g·e^{ay²/(4d)}·e^{-Ψ}` with `Ψ' = Q/(2d)` solves
`I' = -(Q/d - e₋)I`. -/
lemma low_factor_hasDerivAt {g g1 Ψ : ℝ → ℂ} {y : ℝ} {Qy : ℂ} (hd : 0 < d)
    (hg : HasDerivAt g (g1 y) y) (hgy : g y ≠ 0) (hΨ : HasDerivAt Ψ (Qy / (2 * d)) y) :
    HasDerivAt (fun y => g y * Complex.exp (((a * y ^ 2 / (4 * d) : ℝ)) : ℂ) * Complex.exp (-Ψ y))
      (-(Qy / d - (g1 y / g y - (-((a * y : ℝ) : ℂ) - Qy) / (2 * d))) *
        (g y * Complex.exp (((a * y ^ 2 / (4 * d) : ℝ)) : ℂ) * Complex.exp (-Ψ y))) y := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hq : HasDerivAt (fun y : ℝ => a * y ^ 2 / (4 * d)) (a * y / (2 * d)) y := by
    have := ((hasDerivAt_pow 2 y).const_mul a).div_const (4 * d)
    refine this.congr_deriv ?_
    field_simp; ring
  have k := (hg.mul hq.ofReal_comp.cexp).mul hΨ.neg.cexp
  refine (k.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  simp only [Pi.neg_apply, Pi.mul_apply]
  push_cast
  field_simp
  ring

set_option maxHeartbeats 1000000 in
/-- **The second-order recessive estimate**: `|e₋(x) - d·a·v₋(x)/Q(x)²| ≤ 528d/(ax³)` on
`[X₁, ∞)`. -/
theorem recessive_second_order {gm gm1 gm2 : ℝ → ℂ} {X₁ : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hX₁ : 0 < X₁) (haX : 200 * d ≤ a * X₁ ^ 2) (hlam : 32 * d * ‖lam‖ ≤ (a * X₁) ^ 2)
    (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hodem : ∀ x, X₁ ≤ x → (d : ℂ) * gm2 x + (a * x : ℝ) * gm1 x = lam * gm x)
    (hmnz : ∀ x, X₁ ≤ x → gm x ≠ 0)
    (hmb : ∀ x, X₁ ≤ x → ‖gm1 x / gm x - rootVmd a d lam x‖ ≤ 12 / x)
    (hmlim : Tendsto (fun x => gm1 x / gm x - rootVmd a d lam x) atTop (𝓝 0)) :
    ∀ x, X₁ ≤ x → ‖(gm1 x / gm x - rootVmd a d lam x) -
      (d : ℂ) * a * rootVmd a d lam x / rootQ a d lam x ^ 2‖ ≤ 528 * d / (a * x ^ 3) := by
  have hX₀ : 0 < 49 / 50 * X₁ := by positivity
  have hX01 : 49 / 50 * X₁ < X₁ := by linarith
  have hlam0 : 16 * d * ‖lam‖ ≤ (a * (49 / 50 * X₁)) ^ 2 := by
    have : (a * (49 / 50 * X₁)) ^ 2 = 2401 / 2500 * (a * X₁) ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg (a * X₁)]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  -- opaque names
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℂ, Q = rootQ a d lam := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℂ, v = rootVmd a d lam := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ → ℂ, e = fun x => gm1 x / gm x - v x := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℂ, h = fun x => (d : ℂ) * a * v x / Q x ^ 2 := ⟨_, rfl⟩
  obtain ⟨h', hh'⟩ : ∃ h' : ℝ → ℂ,
      h' = fun x => (d : ℂ) * a ^ 2 * v x * (Q x - 2 * ((a * x : ℝ) : ℂ)) / Q x ^ 4 := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ → ℂ, ω = fun x => Q x / d - e x := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℂ, φ = fun x => e x * h x + h' x := ⟨_, rfl⟩
  have hgoal : ∀ x, (gm1 x / gm x - rootVmd a d lam x) -
      (d : ℂ) * a * rootVmd a d lam x / rootQ a d lam x ^ 2 = e x - h x := by
    intro x; rw [he, hh, hv, hQ]
  have hmb' : ∀ x, X₁ ≤ x → ‖e x‖ ≤ 12 / x := by
    intro x hx; rw [he, hv]; exact hmb x hx
  -- facts on `[X₁, ∞)`
  have hQ0 : ∀ x, X₁ ≤ x → Q x ≠ 0 := fun x hx => by
    rw [hQ]; exact rootQ_ne_zero_low hd ha hlam0 hX₀ (hX01.le.trans hx)
  have hQlow : ∀ x, X₁ ≤ x → a * x / 2 ≤ ‖Q x‖ := by
    intro x hx
    obtain ⟨-, -, -, hax⟩ := rootQ_facts_low (x := x) hd hlam0 hX₀.le (hX01.le.trans hx)
    have hx0 : 0 ≤ x := by linarith
    rw [abs_of_nonneg (mul_nonneg ha.le hx0)] at hax
    rw [hQ]; linarith
  have hQre : ∀ x, X₁ ≤ x → a * x / 4 ≤ (Q x).re := by
    intro x hx
    obtain ⟨-, -, hre, -⟩ := rootQ_facts_low (x := x) hd hlam0 hX₀.le (hX01.le.trans hx)
    have := hQlow x hx
    rw [hQ] at this ⊢
    linarith
  have hvn : ∀ x, X₁ ≤ x → ‖v x‖ ≤ 3 * ‖Q x‖ / (2 * d) := fun x hx => by
    rw [hv, hQ]; exact rootVmd_norm_le hd hlam0 hX₀.le (hX01.le.trans hx)
  have hQd : ∀ x, X₁ ≤ x → HasDerivAt Q (((a ^ 2 * x : ℝ) : ℂ) / Q x) x := fun x hx => by
    rw [hQ]; exact rootQ_hasDerivAt_low hd ha hlam0 hX₀ (hX01.le.trans hx)
  have hvd : ∀ x, X₁ ≤ x → HasDerivAt v ((a : ℂ) * v x / Q x) x := fun x hx => by
    rw [hv, hQ]; exact rootVmd_hasDerivAt hd ha hlam0 hX₀ (hX01.le.trans hx)
  have hhb : ∀ x, X₁ ≤ x → ‖h x‖ ≤ 3 / x := fun x hx => by
    rw [hh]; exact quasi_bound hd ha (by linarith) (hQlow x hx) (hvn x hx)
  have hh'b : ∀ x, X₁ ≤ x → ‖h' x‖ ≤ 30 / x ^ 2 := fun x hx => by
    rw [hh']; exact quasi_deriv_bound hd ha (by linarith) (hQlow x hx) (hvn x hx)
  have hhd : ∀ x, X₁ ≤ x → HasDerivAt h (h' x) x := by
    intro x hx
    have hq0 := hQ0 x hx
    have k := ((hvd x hx).const_mul ((d : ℂ) * a)).div ((hQd x hx).pow 2) (pow_ne_zero 2 hq0)
    rw [hh, hh']
    refine (k.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  have hed : ∀ x, X₁ ≤ x → HasDerivAt e ((Q x / d - e x) * e x - (a : ℂ) * v x / Q x) x := by
    intro x hx
    have k := recessive_error_hasDerivAt_low hd ha hlam0 hX₀ (hX01.le.trans hx) (hm x)
      (hm1 x) (hmnz x hx) (hodem x hx)
    rw [he, hv, hQ]
    exact k
  have hεd : ∀ x, X₁ ≤ x → HasDerivAt (fun x => e x - h x) (ω x * (e x - h x) - φ x) x := by
    intro x hx
    refine ((hed x hx).sub (hhd x hx)).congr_deriv ?_
    have hq0 := hQ0 x hx
    rw [hω, hφ, hh]
    field_simp
    ring
  -- the integrating factor
  have hQcont : ContinuousOn Q (Ici (49 / 50 * X₁)) := by
    rw [hQ]; exact rootQ_continuousOn_low hd ha hlam0 hX₀
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → ℂ, Ψ = fun y => ∫ t in X₁..y, Q (max (49 / 50 * X₁) t) / (2 * d) :=
    ⟨_, rfl⟩
  have hΨd : ∀ y, HasDerivAt Ψ (Q (max (49 / 50 * X₁) y) / (2 * d)) y := fun y => by
    rw [hΨ]
    exact (((clamp_continuous hQcont).div_const _).integral_hasStrictDerivAt X₁ y).hasDerivAt
  obtain ⟨I, hI⟩ : ∃ I : ℝ → ℂ, I = fun y => gm y *
      Complex.exp (((a * y ^ 2 / (4 * d) : ℝ)) : ℂ) * Complex.exp (-Ψ y) := ⟨_, rfl⟩
  have hId : ∀ y, X₁ ≤ y → HasDerivAt I (-(ω y) * I y) y := by
    intro y hy
    have k := low_factor_hasDerivAt (a := a) (Qy := Q y) hd (hm y) (hmnz y hy)
      (by have := hΨd y; rwa [max_eq_right (hX01.le.trans hy)] at this)
    have hvy : v y = (-((a * y : ℝ) : ℂ) - Q y) / (2 * d) := by rw [hv, hQ]; rfl
    rw [hI, hω, he]
    simp only
    rw [hvy]
    exact k
  intro x hx
  have hx0 : 0 < x := by linarith
  have hc : 0 < a / (8 * d) := by positivity
  have hIx : I x ≠ 0 := by
    rw [hI]
    exact mul_ne_zero (mul_ne_zero (hmnz x hx) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have hωre : ∀ y, X₁ ≤ y → a / (8 * d) * y ≤ (ω y).re := by
    intro y hy
    rw [hω]
    exact low_rate_bound hd ha hX₁ haX hy (hQre y hy) (hmb' y hy)
  have hφc : ∀ y, X₁ ≤ y → ContinuousAt φ y := by
    intro y hy
    have hc1 : ContinuousAt e y := by
      rw [he]
      exact ((hm1 y).continuousAt.div (hm y).continuousAt (hmnz y hy)).sub (hvd y hy).continuousAt
    have hc3 : ContinuousAt h' y := (hhd y hy).continuousAt |>.congr (by rfl) |> fun _ => by
      rw [hh']
      have hq0 := hQ0 y hy
      exact ((continuousAt_const.mul (hvd y hy).continuousAt).mul
        ((hQd y hy).continuousAt.sub
          (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
            (continuousAt_const.mul continuousAt_id))))).div
        ((hQd y hy).continuousAt.pow 4) (pow_ne_zero 4 hq0)
    rw [hφ]
    exact (hc1.mul (hhd y hy).continuousAt).add hc3
  have hφb : ∀ y, x ≤ y → ‖φ y‖ ≤ 66 / x ^ 2 := by
    intro y hy
    have hy1 : X₁ ≤ y := hx.trans hy
    have hy0 : 0 < y := by linarith
    have h1 : ‖e y * h y‖ ≤ 36 / y ^ 2 := by
      rw [norm_mul]
      calc _ ≤ 12 / y * (3 / y) :=
            mul_le_mul (hmb' y hy1) (hhb y hy1) (norm_nonneg _) (by positivity)
        _ = 36 / y ^ 2 := by ring
    have h3 : 66 / y ^ 2 ≤ 66 / x ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hx0.le hy 2)
    rw [hφ]
    calc _ ≤ ‖e y * h y‖ + ‖h' y‖ := norm_add_le _ _
      _ ≤ 36 / y ^ 2 + 30 / y ^ 2 := add_le_add h1 (hh'b y hy1)
      _ = 66 / y ^ 2 := by ring
      _ ≤ 66 / x ^ 2 := h3
  -- the backward variation of constants on `[x, X]`, then `X → ∞`
  have hstep : ∀ X, x ≤ X → ‖e x - h x‖ ≤ ‖e X - h X‖ + 66 / x ^ 2 / (a / (8 * d) * x) := by
    intro X hX
    exact vc_backward_gauss (e := fun y => e y - h y) (ω := ω) (f := φ) (I := I) hx0 hX hc
      (fun y hy => hεd y (hx.trans hy.1)) (fun y hy => hId y (hx.trans hy.1)) hIx
      (fun y hy => (hφc y (hx.trans hy.1)).continuousWithinAt)
      (fun y hy => hωre y (hx.trans hy.1)) (fun y hy => hφb y hy.1)
  have hconst : 66 / x ^ 2 / (a / (8 * d) * x) = 528 * d / (a * x ^ 3) := by
    field_simp; ring
  rw [hconst] at hstep
  have hεlim : Tendsto (fun X => e X - h X) atTop (𝓝 0) := by
    have hh0 : Tendsto h atTop (𝓝 0) := by
      have h3 : Tendsto (fun x : ℝ => 3 / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      refine squeeze_zero_norm' ?_ h3
      filter_upwards [eventually_ge_atTop X₁] with y hy using hhb y hy
    have hel : Tendsto e atTop (𝓝 0) := by rw [he, hv]; exact hmlim
    simpa using hel.sub hh0
  rw [hgoal x]
  by_contra hcon
  push Not at hcon
  have hη : 0 < ‖e x - h x‖ - 528 * d / (a * x ^ 3) := by linarith
  obtain ⟨X, hXb, hXge⟩ := ((hεlim.eventually (Metric.ball_mem_nhds 0 hη)).and
    (eventually_ge_atTop x)).exists
  simp only [dist_zero_right] at hXb
  have := hstep X hXge
  linarith

lemma rootVmd_one (a : ℝ) (lam : ℂ) (x : ℝ) : rootVmd a 1 lam x = rootVm a lam x := by
  unfold rootVmd rootVm; push_cast; ring

/-- The algebra of the thermal expansion: with `Q² = (ax)² + 4λ`, `v = (-ax - Q)/2`,
`v + av/Q² + ax + (λ/a + 1)/x = 4λ²/(ax(Q + ax)²) + 2λ(2Q + ax)/(x(Q + ax)Q²)`. -/
lemma thermal_expansion_identity {a x : ℝ} {lam Q : ℂ} (ha : a ≠ 0) (hx : x ≠ 0) (hQ0 : Q ≠ 0)
    (hQa : Q + ((a * x : ℝ) : ℂ) ≠ 0) (hsq : Q ^ 2 = ((a * x : ℝ) : ℂ) ^ 2 + 4 * lam) :
    (-((a * x : ℝ) : ℂ) - Q) / 2 + (a : ℂ) * ((-((a * x : ℝ) : ℂ) - Q) / 2) / Q ^ 2 +
        ((a * x : ℝ) : ℂ) + (lam / a + 1) / x =
      4 * lam ^ 2 / (((a * x : ℝ) : ℂ) * (Q + ((a * x : ℝ) : ℂ)) ^ 2) +
        2 * lam * (2 * Q + ((a * x : ℝ) : ℂ)) / ((x : ℂ) * (Q + ((a * x : ℝ) : ℂ)) * Q ^ 2) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hlamQ : lam = (Q ^ 2 - ((a * x : ℝ) : ℂ) ^ 2) / 4 := by linear_combination (-1 / 4 : ℂ) * hsq
  rw [hlamQ]
  push_cast at hQa ⊢
  field_simp
  ring

/-- **The thermal expansion of the recessive logarithmic derivative** (`lowv4:Uexp`): for
`d = 1`, `aX₁² ≥ 200`, `32|λ| ≤ (aX₁)²` and a recessive solution on `[X₁, ∞)`,
`|g₋'/g₋ + ax + (λ/a + 1)/x| ≤ (528 + 4|λ|²/a² + 40|λ|/a)/(ax³)`. With `λ = z - a = a(2b - 1)`
this is `U = -ax - 2b/x + O(a⁻¹x⁻³)`. -/
theorem recessive_U_expansion {gm gm1 gm2 : ℝ → ℂ} {X₁ : ℝ} (ha : 0 < a) (hX₁ : 0 < X₁)
    (haX : 200 ≤ a * X₁ ^ 2) (hlam : 32 * ‖lam‖ ≤ (a * X₁) ^ 2)
    (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hodem : ∀ x, X₁ ≤ x → gm2 x + (a * x : ℝ) * gm1 x = lam * gm x)
    (hmnz : ∀ x, X₁ ≤ x → gm x ≠ 0)
    (hmb : ∀ x, X₁ ≤ x → ‖gm1 x / gm x - rootVmd a 1 lam x‖ ≤ 12 / x)
    (hmlim : Tendsto (fun x => gm1 x / gm x - rootVmd a 1 lam x) atTop (𝓝 0)) :
    ∀ x, X₁ ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ) + (lam / a + 1) / x‖ ≤
      (528 + 4 * ‖lam‖ ^ 2 / a ^ 2 + 40 * ‖lam‖ / a) / (a * x ^ 3) := by
  have hsec := recessive_second_order (d := 1) ha one_pos hX₁ (by linarith) (by linarith) hm hm1
    (fun x hx => by have := hodem x hx; push_cast at this ⊢; linear_combination this) hmnz hmb
    hmlim
  intro x hx
  have hx0 : 0 < x := by linarith
  have hlam1 : 16 * 1 * ‖lam‖ ≤ (a * X₁) ^ 2 := by linarith [norm_nonneg lam]
  obtain ⟨hsq, hnorm, hre, hax⟩ := rootQ_facts_low (x := x) one_pos hlam1 hX₁.le hx
  have hQ0 : rootQ a 1 lam x ≠ 0 := rootQ_ne_zero_low one_pos ha hlam1 hX₁ hx
  set Q := rootQ a 1 lam x with hQdef
  rw [abs_of_nonneg (by positivity)] at hax
  have hQp : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have hQre0 : 0 ≤ Q.re := le_trans (by positivity) hre
  -- `|Q + ax| ≥ ax`
  have hQa : a * x ≤ ‖Q + ((a * x : ℝ) : ℂ)‖ := by
    have : (Q + ((a * x : ℝ) : ℂ)).re = Q.re + a * x := by simp
    have h2 := Complex.re_le_norm (Q + ((a * x : ℝ) : ℂ))
    linarith
  have hQa0 : Q + ((a * x : ℝ) : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hQa; have : 0 < a * x := by positivity
    linarith
  -- `|Q| ≤ 2ax`
  have hQup : ‖Q‖ ≤ 2 * (a * x) := by
    have hW : ‖rootW a 1 lam x‖ ≤ (a * x) ^ 2 + 4 * ‖lam‖ := by
      unfold rootW
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, norm_mul]
      simp
    have hX2 : (a * X₁) ^ 2 ≤ (a * x) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX₁.le hx 2) (sq_nonneg a)
    have h4 : ‖Q‖ ^ 2 ≤ (2 * (a * x)) ^ 2 := by
      rw [hnorm]; nlinarith [norm_nonneg lam]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h4
  have hQlow : a * x / 2 ≤ ‖Q‖ := by linarith
  -- the identity
  have hsq' : Q ^ 2 = ((a * x : ℝ) : ℂ) ^ 2 + 4 * lam := by
    rw [hsq]; unfold rootW; push_cast; ring
  have hid := thermal_expansion_identity (lam := lam) ha.ne' hx0.ne' hQ0 hQa0 hsq'
  have hv : rootVmd a 1 lam x = (-((a * x : ℝ) : ℂ) - Q) / 2 := by
    unfold rootVmd; rw [← hQdef]; push_cast; ring
  have hdecomp : gm1 x / gm x + ((a * x : ℝ) : ℂ) + (lam / a + 1) / x =
      ((gm1 x / gm x - rootVmd a 1 lam x) - ((1 : ℝ) : ℂ) * a * rootVmd a 1 lam x / Q ^ 2) +
        (4 * lam ^ 2 / (((a * x : ℝ) : ℂ) * (Q + ((a * x : ℝ) : ℂ)) ^ 2) +
          2 * lam * (2 * Q + ((a * x : ℝ) : ℂ)) / ((x : ℂ) * (Q + ((a * x : ℝ) : ℂ)) * Q ^ 2)) := by
    rw [← hid, hv]; push_cast; ring
  rw [hdecomp]
  have h1 := hsec x hx
  rw [← hQdef] at h1
  have hA : ‖4 * lam ^ 2 / (((a * x : ℝ) : ℂ) * (Q + ((a * x : ℝ) : ℂ)) ^ 2)‖ ≤
      4 * ‖lam‖ ^ 2 / (a ^ 3 * x ^ 3) := by
    have hnum : ‖4 * lam ^ 2‖ = 4 * ‖lam‖ ^ 2 := by rw [norm_mul, norm_pow]; norm_num
    have hden : ‖((a * x : ℝ) : ℂ) * (Q + ((a * x : ℝ) : ℂ)) ^ 2‖ =
        a * x * ‖Q + ((a * x : ℝ) : ℂ)‖ ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [norm_div, hnum, hden, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq2 : (a * x) ^ 2 ≤ ‖Q + ((a * x : ℝ) : ℂ)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hQa 2
    have hl := sq_nonneg ‖lam‖
    calc 4 * ‖lam‖ ^ 2 * (a ^ 3 * x ^ 3) = 4 * ‖lam‖ ^ 2 * (a * x) * (a * x) ^ 2 := by ring
      _ ≤ 4 * ‖lam‖ ^ 2 * (a * x) * ‖Q + ((a * x : ℝ) : ℂ)‖ ^ 2 := by gcongr
      _ = 4 * ‖lam‖ ^ 2 * (a * x * ‖Q + ((a * x : ℝ) : ℂ)‖ ^ 2) := by ring
  have hB : ‖2 * lam * (2 * Q + ((a * x : ℝ) : ℂ)) / ((x : ℂ) * (Q + ((a * x : ℝ) : ℂ)) * Q ^ 2)‖ ≤
      40 * ‖lam‖ / (a ^ 2 * x ^ 3) := by
    have hn2 : ‖2 * Q + ((a * x : ℝ) : ℂ)‖ ≤ 5 * (a * x) := by
      calc ‖2 * Q + ((a * x : ℝ) : ℂ)‖ ≤ ‖2 * Q‖ + ‖((a * x : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = 2 * ‖Q‖ + a * x := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            norm_num
        _ ≤ 5 * (a * x) := by linarith
    have hnum : ‖2 * lam * (2 * Q + ((a * x : ℝ) : ℂ))‖ =
        2 * ‖lam‖ * ‖2 * Q + ((a * x : ℝ) : ℂ)‖ := by rw [norm_mul, norm_mul]; norm_num
    have hden : ‖(x : ℂ) * (Q + ((a * x : ℝ) : ℂ)) * Q ^ 2‖ =
        x * ‖Q + ((a * x : ℝ) : ℂ)‖ * ‖Q‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    rw [norm_div, hnum, hden, div_le_div_iff₀ (by positivity) (by positivity)]
    have hQ2 : (a * x) ^ 2 / 4 ≤ ‖Q‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ a * x / 2) hQlow 2
      nlinarith
    have hl := norm_nonneg lam
    have k3 : 2 * ‖lam‖ * ‖2 * Q + ((a * x : ℝ) : ℂ)‖ * (a ^ 2 * x ^ 3) ≤
        2 * ‖lam‖ * (5 * (a * x)) * (a ^ 2 * x ^ 3) := by gcongr
    have k2 : a * x * ((a * x) ^ 2 / 4) ≤ ‖Q + ((a * x : ℝ) : ℂ)‖ * ‖Q‖ ^ 2 :=
      mul_le_mul hQa hQ2 (by positivity) (norm_nonneg _)
    have k4 : 40 * ‖lam‖ * (x * (a * x * ((a * x) ^ 2 / 4))) ≤
        40 * ‖lam‖ * (x * (‖Q + ((a * x : ℝ) : ℂ)‖ * ‖Q‖ ^ 2)) := by gcongr
    calc 2 * ‖lam‖ * ‖2 * Q + ((a * x : ℝ) : ℂ)‖ * (a ^ 2 * x ^ 3)
        ≤ 2 * ‖lam‖ * (5 * (a * x)) * (a ^ 2 * x ^ 3) := k3
      _ = 40 * ‖lam‖ * (x * (a * x * ((a * x) ^ 2 / 4))) := by ring
      _ ≤ 40 * ‖lam‖ * (x * (‖Q + ((a * x : ℝ) : ℂ)‖ * ‖Q‖ ^ 2)) := k4
      _ = 40 * ‖lam‖ * (x * ‖Q + ((a * x : ℝ) : ℂ)‖ * ‖Q‖ ^ 2) := by ring
  have htot : (528 + 4 * ‖lam‖ ^ 2 / a ^ 2 + 40 * ‖lam‖ / a) / (a * x ^ 3) =
      528 * 1 / (a * x ^ 3) + (4 * ‖lam‖ ^ 2 / (a ^ 3 * x ^ 3) + 40 * ‖lam‖ / (a ^ 2 * x ^ 3)) := by
    field_simp
    ring
  rw [htot]
  exact (norm_add_le _ _).trans (add_le_add h1 ((norm_add_le _ _).trans (add_le_add hA hB)))

/-- **`lowv4:Uexp`**: for `λ = z - a` with `b = z/(2a)`, `|b| ≤ B`, and `a ≥ 800`,
`a ≥ 128(2B + 1)`, the recessive thermal solution exists on `[1/2, ∞)` and every recessive
solution there satisfies `|U(x) + ax + 2b/x| ≤ (528 + 4(2B + 1)² + 40(2B + 1))/(ax³)`
for `x ≥ 1/2` (equation `(lowv4:Uexp)`: `Y'/Y = -2b/x + O(a⁻¹x⁻³)`). -/
theorem lowv4_Uexp {B : ℝ} {b : ℂ} (hB : ‖b‖ ≤ B) (ha8 : 800 ≤ a)
    (haB : 128 * (2 * B + 1) ≤ a) :
    (∃ gm gm1 gm2 : ℝ → ℂ, (∀ x, HasDerivAt gm (gm1 x) x) ∧ (∀ x, HasDerivAt gm1 (gm2 x) x) ∧
      (∀ x, 1 / 2 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = (2 * a * b - a) * gm x) ∧
      (∀ x, gm x ≠ 0) ∧
      Tendsto (fun x => gm1 x / gm x - rootVmd a 1 (2 * a * b - a) x) atTop (𝓝 0) ∧
      ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x - rootVmd a 1 (2 * a * b - a) x‖ ≤ 12 / x) ∧
    ∀ gm gm1 gm2 : ℝ → ℂ, (∀ x, HasDerivAt gm (gm1 x) x) → (∀ x, HasDerivAt gm1 (gm2 x) x) →
      (∀ x, 1 / 2 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = (2 * a * b - a) * gm x) →
      (∀ x, 1 / 2 ≤ x → gm x ≠ 0) →
      (∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x - rootVmd a 1 (2 * a * b - a) x‖ ≤ 12 / x) →
      Tendsto (fun x => gm1 x / gm x - rootVmd a 1 (2 * a * b - a) x) atTop (𝓝 0) →
      ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ) + 2 * b / x‖ ≤
        (528 + 4 * (2 * B + 1) ^ 2 + 40 * (2 * B + 1)) / (a * x ^ 3) := by
  have ha : 0 < a := by linarith
  have hB0 : 0 ≤ B := (norm_nonneg b).trans hB
  have hlamn : ‖2 * (a : ℂ) * b - a‖ ≤ a * (2 * B + 1) := by
    calc ‖2 * (a : ℂ) * b - a‖ ≤ ‖2 * (a : ℂ) * b‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
      _ = 2 * a * ‖b‖ + a := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]; norm_num
      _ ≤ a * (2 * B + 1) := by nlinarith
  have haX : 200 ≤ a * (1 / 2) ^ 2 := by nlinarith
  have hlam : 32 * ‖2 * (a : ℂ) * b - a‖ ≤ (a * (1 / 2)) ^ 2 := by
    have : 32 * (a * (2 * B + 1)) ≤ (a * (1 / 2)) ^ 2 := by nlinarith
    linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨gm, gm1, gm2, hm, hm1, -, -, hode, hnz, hlim, hb⟩ :=
      recessive_exists_low (d := 1) (lam := 2 * (a : ℂ) * b - a) (X₁ := 1 / 2) ha one_pos
        (by norm_num) (by linarith) (by linarith)
    refine ⟨gm, gm1, gm2, hm, hm1, fun x hx => ?_, hnz, hlim, hb⟩
    have := hode x hx
    push_cast at this ⊢
    linear_combination this
  · intro gm gm1 gm2 hm hm1 hode hnz hb hlim x hx
    have h := recessive_U_expansion (lam := 2 * (a : ℂ) * b - a) ha (by norm_num) haX hlam
      hm hm1 hode hnz hb hlim x hx
    have hx0 : 0 < x := by linarith
    have hb2 : (2 * (a : ℂ) * b - a) / a + 1 = 2 * b := by
      have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      field_simp; ring
    rw [hb2] at h
    refine h.trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : ‖2 * (a : ℂ) * b - a‖ / a ≤ 2 * B + 1 := by
      rw [div_le_iff₀ ha]; linarith
    have h2 : ‖2 * (a : ℂ) * b - a‖ ^ 2 / a ^ 2 ≤ (2 * B + 1) ^ 2 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by positivity) h1 2
    have h3 : 40 * ‖2 * (a : ℂ) * b - a‖ / a ≤ 40 * (2 * B + 1) := by
      rw [mul_div_assoc]; linarith
    have h2' : 4 * ‖2 * (a : ℂ) * b - a‖ ^ 2 / a ^ 2 ≤ 4 * (2 * B + 1) ^ 2 := by
      rw [mul_div_assoc]; linarith
    linarith

end Expansion

end ThermoBlowup
