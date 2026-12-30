/-
Copyright (c) 2026. All rights reserved.

# The restarted even-root estimate and the numerator of `c_out` (`outv4:theorem`)

* `riccati_even_restart` (`outv4:even-error`): restarting variation of constants at `x₀ ≥ 0`,
  with `q = √((a²x₀² + 4d|λ|)/2)` (a lower bound for `|Q|` on `[x₀, X]`),
  `|e(x)| ≤ |e(x₀)|e^{-q(x - x₀)/(8d)} + 8d(4a|λ|/(q(q + ax₀)) + ε/d)/q`.
* `rootV_shift`: `|v₊(x; λ) - v₊(x; λ')| ≤ 4|λ - λ'|/(|Q(x; λ)| + |Q(x; λ')|)`.
* `Delta_norm_lower`: `|Δ| ≥ 8(1 - ν)|λ|²/((|Q₁| + |Q_ν|)(a + |Q_ν|)(a + |Q₁|))`.
-/
import ThermoBlowup.RiccatiPerturb
import ThermoBlowup.TransOut

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace ThermoBlowup

section Restart

variable {a d s : ℝ} {lam : ℂ}

/-- `|Q(y)| ≥ √((a²y² + 4d|λ|)/2)`. -/
lemma rootQ_norm_ge (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hsec : -(s * ‖lam‖) ≤ lam.re) (y : ℝ) :
    √(((a * y) ^ 2 + 4 * d * ‖lam‖) / 2) ≤ ‖rootQ a d lam y‖ := by
  obtain ⟨-, hn, -⟩ := rootQ_facts (a := a) hd hs0 hs1 hsec y
  have hw := (rootW_sector (a := a) hd hs0 hs1 hsec y).2
  rw [← hn] at hw
  calc √(((a * y) ^ 2 + 4 * d * ‖lam‖) / 2) ≤ √(‖rootQ a d lam y‖ ^ 2) := Real.sqrt_le_sqrt hw
    _ = ‖rootQ a d lam y‖ := Real.sqrt_sq (norm_nonneg _)

/-- `|Q(y)|² ≤ a²y² + 4d|λ|`. -/
lemma rootQ_norm_sq_le (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hsec : -(s * ‖lam‖) ≤ lam.re) (y : ℝ) :
    ‖rootQ a d lam y‖ ^ 2 ≤ (a * y) ^ 2 + 4 * d * ‖lam‖ := by
  obtain ⟨-, hn, -⟩ := rootQ_facts (a := a) hd hs0 hs1 hsec y
  rw [hn]
  unfold rootW
  have e2 : ‖(4 : ℂ) * d * lam‖ = 4 * d * ‖lam‖ := by
    rw [show (4 : ℂ) * d * lam = ((4 * d : ℝ) : ℂ) * lam by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc ‖(((a * y) ^ 2 : ℝ) : ℂ) + 4 * d * lam‖
      ≤ ‖(((a * y) ^ 2 : ℝ) : ℂ)‖ + ‖(4 : ℂ) * d * lam‖ := norm_add_le _ _
    _ = (a * y) ^ 2 + 4 * d * ‖lam‖ := by
        rw [e2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

/-- The rationalized root: `v₊ = 2λ/(Q + ay)`, hence `|v₊| ≤ 4|λ|/(|Q| + ay)`. -/
lemma rootV_norm_rational (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hsec : -(s * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) {y : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a) :
    ‖rootV a d lam y‖ ≤ 4 * ‖lam‖ / (‖rootQ a d lam y‖ + a * y) := by
  obtain ⟨hsq, -, hQre⟩ := rootQ_facts (a := a) hd hs0 hs1 hsec y
  have hQ0 := rootQ_ne_zero (a := a) hd hs0 hs1 hsec hlam0 y
  have hQpos : 0 < ‖rootQ a d lam y‖ := norm_pos_iff.mpr hQ0
  have hay : 0 ≤ a * y := mul_nonneg ha hy
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hv : (2 * d : ℂ) * rootV a d lam y = -((a * y : ℝ) : ℂ) + rootQ a d lam y := by
    unfold rootV; field_simp
  have hprod : rootV a d lam y * (rootQ a d lam y + ((a * y : ℝ) : ℂ)) = 2 * lam := by
    have h4 : (2 * d : ℂ) * (rootV a d lam y * (rootQ a d lam y + ((a * y : ℝ) : ℂ)) - 2 * lam)
        = 0 := by
      unfold rootW at hsq
      push_cast at hsq hv ⊢
      linear_combination (rootQ a d lam y + a * y) * hv + hsq
    have h2d : (2 * d : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hdC
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left h2d)
  have hre : ‖rootQ a d lam y‖ / 2 + a * y ≤ ‖rootQ a d lam y + ((a * y : ℝ) : ℂ)‖ := by
    have := Complex.re_le_norm (rootQ a d lam y + ((a * y : ℝ) : ℂ))
    rw [Complex.add_re, Complex.ofReal_re] at this
    linarith
  have hn : ‖rootV a d lam y‖ * ‖rootQ a d lam y + ((a * y : ℝ) : ℂ)‖ = 2 * ‖lam‖ := by
    rw [← norm_mul, hprod, norm_mul]; simp
  rw [le_div_iff₀ (by positivity)]
  have h1 : ‖rootV a d lam y‖ * (‖rootQ a d lam y‖ / 2 + a * y) ≤ 2 * ‖lam‖ := by
    rw [← hn]; exact mul_le_mul_of_nonneg_left hre (norm_nonneg _)
  nlinarith [mul_nonneg (norm_nonneg (rootV a d lam y)) hay]

/-- The decay rate of the error equation: under the cone bound `Re V ≥ -s|V|` (`s ≤ 1/48`)
and `|V - v₊| ≤ 4|Q|/d`, `Re(V + (Q + ay)/(2d)) ≥ |Q|/(8d)`. -/
lemma riccati_omega_lower {y : ℝ} {V : ℂ} (hd : 0 < d) (ha : 0 ≤ a) (hs0 : 0 ≤ s)
    (hs : s ≤ 1 / 48) (hsec : -(s * ‖lam‖) ≤ lam.re) (hy : 0 ≤ y)
    (hcone : -(s * ‖V‖) ≤ V.re) (hb : ‖V - rootV a d lam y‖ ≤ 4 * (‖rootQ a d lam y‖ / d)) :
    ‖rootQ a d lam y‖ / (8 * d) ≤ (V + (rootQ a d lam y + ((a * y : ℝ) : ℂ)) / (2 * d)).re := by
  have hs1 : s ≤ 1 / 2 := by linarith
  have hvn := rootV_norm_le (a := a) hd hs0 hs1 hsec hy ha
  obtain ⟨-, -, hQre⟩ := rootQ_facts (a := a) hd hs0 hs1 hsec y
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ‖rootQ a d lam y‖ / d := ⟨_, rfl⟩
  have hV : ‖V‖ ≤ 6 * u := by
    have h1 := norm_sub_norm_le V (rootV a d lam y)
    have h2 : ‖rootV a d lam y‖ ≤ 2 * u := by rw [hu, ← mul_div_assoc]; exact hvn
    rw [← hu] at hb
    linarith
  have hre : (V + (rootQ a d lam y + ((a * y : ℝ) : ℂ)) / (2 * d)).re =
      V.re + ((rootQ a d lam y).re + a * y) / (2 * d) := by
    rw [Complex.add_re, show (2 * d : ℂ) = ((2 * d : ℝ) : ℂ) by push_cast; ring,
      Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re]
  rw [hre]
  have h1 : u / 4 ≤ ((rootQ a d lam y).re + a * y) / (2 * d) := by
    have hay : 0 ≤ a * y := mul_nonneg ha hy
    calc u / 4 = (‖rootQ a d lam y‖ / 2) / (2 * d) := by rw [hu]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h2 : ‖rootQ a d lam y‖ / (8 * d) = u / 8 := by rw [hu]; ring
  have h3 : s * ‖V‖ ≤ 1 / 48 * (6 * u) := mul_le_mul hs hV (norm_nonneg _) (by norm_num)
  rw [h2]
  linarith

/-- **The restarted even-root estimate** (`outv4:even-error`). -/
theorem riccati_even_restart {ε X x₀ x q : ℝ} {g g1 g2 : ℝ → ℂ} {E : ℝ → ℝ}
    (hd : 0 < d) (ha : 0 ≤ a) (hs0 : 0 ≤ s)
    (hs : s ≤ 1 / 48) (hsec : -(s * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0)
    (hlam : 8 * a + 4 * ε ≤ ‖lam‖)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hgc : Continuous g) (hg1c : Continuous g1) (hEc : Continuous E)
    (hE0 : ∀ x, 0 ≤ E x) (hEε : ∀ x, E x ≤ ε)
    (hode : ∀ x ∈ Icc 0 X, (d : ℂ) * g2 x + (a * x : ℝ) * g1 x - (E x : ℂ) * g x = lam * g x)
    (hneu : g1 0 = 0) (hg0 : g 0 = 1) (hx₀ : 0 ≤ x₀) (hx : x₀ ≤ x) (hxX : x ≤ X)
    (hq : q = √(((a * x₀) ^ 2 + 4 * d * ‖lam‖) / 2)) :
    ‖g1 x / g x - rootV a d lam x‖ ≤
      ‖g1 x₀ / g x₀ - rootV a d lam x₀‖ * Real.exp (-(q / (8 * d) * (x - x₀))) +
        (4 * a * ‖lam‖ / (q * (q + a * x₀)) + ε / d) / (q / (8 * d)) := by
  have hs1 : s ≤ 1 / 2 := by linarith
  have hlampos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
  have hroot := riccati_even_root hd ha hs0 hs hsec hlam0 hlam hg hg1 hgc hg1c hEc hE0 hEε
    hode hneu hg0
  have hode' : ∀ x ∈ Icc 0 X, (d : ℂ) * g2 x - ((-a) * x : ℝ) * g1 x - (E x : ℂ) * g x =
      lam * g x := by
    intro x hx
    have := hode x hx
    push_cast at this ⊢
    linear_combination this
  have hsub : ∀ y ∈ Icc x₀ x, y ∈ Icc 0 X := fun y hy => ⟨hx₀.trans hy.1, hy.2.trans hxX⟩
  have hqpos : 0 < q := by rw [hq]; exact Real.sqrt_pos.mpr (by positivity)
  have hQc := rootQ_continuous (a := a) hd hs0 hs1 hsec hlam0
  have hVc := rootV_continuous (a := a) hd hs0 hs1 hsec hlam0
  have hQ0 := rootQ_ne_zero (a := a) hd hs0 hs1 hsec hlam0
  have hqle : ∀ y ∈ Icc x₀ x, q ≤ ‖rootQ a d lam y‖ := by
    intro y hy
    refine le_trans ?_ (rootQ_norm_ge (a := a) hd hs0 hs1 hsec y)
    rw [hq]
    apply Real.sqrt_le_sqrt
    have h1 : a * x₀ ≤ a * y := mul_le_mul_of_nonneg_left hy.1 ha
    have h2 : 0 ≤ a * x₀ := mul_nonneg ha hx₀
    have : (a * x₀) ^ 2 ≤ (a * y) ^ 2 := pow_le_pow_left₀ h2 h1 2
    linarith
  apply vc_bound (e := fun y => g1 y / g y - rootV a d lam y)
    (ω := fun y => g1 y / g y + (rootQ a d lam y + ((a * y : ℝ) : ℂ)) / (2 * d))
    (f := fun y => (a : ℂ) * rootV a d lam y / rootQ a d lam y + (E y : ℂ) / d)
    (I := fun y => g y * Complex.exp (rootPhase a d lam y)) hx (by positivity)
  · intro y hy
    exact riccati_error_hasDerivAt hd hs0 hs1 hsec hlam0 (hg y) (hg1 y)
      (hroot y (hsub y hy)).1 (hode y (hsub y hy))
  · intro y hy
    exact riccati_factor_hasDerivAt hd hs0 hs1 hsec hlam0 (hg y) (hroot y (hsub y hy)).1
  · intro y hy
    exact mul_ne_zero (hroot y (hsub y hy)).1 (Complex.exp_ne_zero _)
  · have : Continuous (fun y => (a : ℂ) * rootV a d lam y / rootQ a d lam y + (E y : ℂ) / d) :=
      ((continuous_const.mul hVc).div hQc hQ0).add
        ((Complex.continuous_ofReal.comp hEc).div_const _)
    exact this.continuousOn
  · intro y hy
    have hyX := hsub y hy
    obtain ⟨s', t, hs', ht, heq⟩ :=
      cone_logDeriv hd hg hg1 hgc hg1c hEc hE0 hode' hneu hyX (hroot y hyX).1
    have hcone : -(s * ‖g1 y / g y‖) ≤ (g1 y / g y).re := by
      rw [heq]; exact cone_sector_re hs0 (by linarith) hsec hs' ht
    have k := riccati_omega_lower hd ha hs0 hs hsec hyX.1 hcone (hroot y hyX).2.1
    have k2 : q / (8 * d) ≤ ‖rootQ a d lam y‖ / (8 * d) :=
      div_le_div_of_nonneg_right (hqle y hy) (by positivity)
    exact k2.trans k
  · intro y hy
    have hyX := hsub y hy
    have hvn := rootV_norm_rational (a := a) hd hs0 hs1 hsec hlam0 hyX.1 ha
    have hQpos : 0 < ‖rootQ a d lam y‖ := norm_pos_iff.mpr (hQ0 y)
    have hay : a * x₀ ≤ a * y := mul_le_mul_of_nonneg_left hy.1 ha
    have hqQ := hqle y hy
    have e1 : ‖(a : ℂ) * rootV a d lam y / rootQ a d lam y‖ =
        a * ‖rootV a d lam y‖ / ‖rootQ a d lam y‖ := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
    have e2 : a * ‖rootV a d lam y‖ / ‖rootQ a d lam y‖ ≤ 4 * a * ‖lam‖ / (q * (q + a * x₀)) := by
      have hax0 : 0 ≤ a * x₀ := mul_nonneg ha hx₀
      have h1 : a * ‖rootV a d lam y‖ ≤ a * (4 * ‖lam‖ / (‖rootQ a d lam y‖ + a * y)) :=
        mul_le_mul_of_nonneg_left hvn ha
      have h2 : a * (4 * ‖lam‖ / (‖rootQ a d lam y‖ + a * y)) / ‖rootQ a d lam y‖ =
          4 * a * ‖lam‖ / (‖rootQ a d lam y‖ * (‖rootQ a d lam y‖ + a * y)) := by
        field_simp
      have h3 : q * (q + a * x₀) ≤ ‖rootQ a d lam y‖ * (‖rootQ a d lam y‖ + a * y) :=
        mul_le_mul hqQ (by linarith) (by positivity) (norm_nonneg _)
      calc a * ‖rootV a d lam y‖ / ‖rootQ a d lam y‖
          ≤ a * (4 * ‖lam‖ / (‖rootQ a d lam y‖ + a * y)) / ‖rootQ a d lam y‖ :=
            div_le_div_of_nonneg_right h1 hQpos.le
        _ = 4 * a * ‖lam‖ / (‖rootQ a d lam y‖ * (‖rootQ a d lam y‖ + a * y)) := h2
        _ ≤ 4 * a * ‖lam‖ / (q * (q + a * x₀)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h3
    have e3 : ‖(E y : ℂ) / d‖ ≤ ε / d := by
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hE0 y), abs_of_pos hd]
      exact div_le_div_of_nonneg_right (hEε y) hd.le
    calc ‖(a : ℂ) * rootV a d lam y / rootQ a d lam y + (E y : ℂ) / d‖
        ≤ ‖(a : ℂ) * rootV a d lam y / rootQ a d lam y‖ + ‖(E y : ℂ) / d‖ := norm_add_le _ _
      _ ≤ 4 * a * ‖lam‖ / (q * (q + a * x₀)) + ε / d := by rw [e1]; linarith

end Restart

/-! ### The numerator `V_ν(1) - V₁(1) = Δ + 𝓔_N` -/

section Numerator

variable {a d s : ℝ}

/-- **The fuel shift**: `|v₊(x; λ) - v₊(x; λ')| ≤ 4|λ - λ'|/(|Q(x; λ)| + |Q(x; λ')|)`. -/
lemma rootV_shift {lam lam' : ℂ} (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hsec : -(s * ‖lam‖) ≤ lam.re) (hsec' : -(s * ‖lam'‖) ≤ lam'.re) (hlam0 : lam ≠ 0)
    (x : ℝ) :
    ‖rootV a d lam x - rootV a d lam' x‖ ≤
      4 * ‖lam - lam'‖ / (‖rootQ a d lam x‖ + ‖rootQ a d lam' x‖) := by
  obtain ⟨hsq, -, hre⟩ := rootQ_facts (a := a) hd hs0 hs1 hsec x
  obtain ⟨hsq', -, hre'⟩ := rootQ_facts (a := a) hd hs0 hs1 hsec' x
  have hQ0 := rootQ_ne_zero (a := a) hd hs0 hs1 hsec hlam0 x
  have hpos : 0 < ‖rootQ a d lam x‖ := norm_pos_iff.mpr hQ0
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hdiff : rootV a d lam x - rootV a d lam' x =
      (rootQ a d lam x - rootQ a d lam' x) / (2 * d) := by
    unfold rootV; field_simp; ring
  have hprod : (rootQ a d lam x - rootQ a d lam' x) * (rootQ a d lam x + rootQ a d lam' x) =
      4 * d * (lam - lam') := by
    unfold rootW at hsq hsq'
    linear_combination hsq - hsq'
  have hsum : (‖rootQ a d lam x‖ + ‖rootQ a d lam' x‖) / 2 ≤
      ‖rootQ a d lam x + rootQ a d lam' x‖ := by
    have := Complex.re_le_norm (rootQ a d lam x + rootQ a d lam' x)
    rw [Complex.add_re] at this; linarith
  have h4d : ‖(4 : ℂ) * d * (lam - lam')‖ = 4 * d * ‖lam - lam'‖ := by
    rw [show (4 : ℂ) * d * (lam - lam') = ((4 * d : ℝ) : ℂ) * (lam - lam') by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hnQ : ‖rootQ a d lam x - rootQ a d lam' x‖ * ‖rootQ a d lam x + rootQ a d lam' x‖ =
      4 * d * ‖lam - lam'‖ := by
    rw [← norm_mul, hprod, h4d]
  have h2d : ‖(2 * d : ℂ)‖ = 2 * d := by
    rw [show (2 * d : ℂ) = ((2 * d : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hdiff, norm_div, h2d, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left hsum (norm_nonneg (rootQ a d lam x - rootQ a d lam' x))
  nlinarith

/-- **The size of `Δ`** (`outv4:Delta`): with `Q_d = Q_d(1)` for the common `λ`,
`|Δ| ≥ 8(1 - ν)|λ|²/((|Q₁| + |Q_ν|)(a + |Q_ν|)(a + |Q₁|))`. -/
lemma Delta_norm_lower {ν : ℝ} {lam : ℂ} (ha : 0 ≤ a) (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) (hsec : -(s * ‖lam‖) ≤ lam.re) (hlam0 : lam ≠ 0) :
    8 * (1 - ν) * ‖lam‖ ^ 2 / ((‖rootQ a 1 lam 1‖ + ‖rootQ a ν lam 1‖) *
        (a + ‖rootQ a ν lam 1‖) * (a + ‖rootQ a 1 lam 1‖)) ≤
      ‖rootV a ν lam 1 - rootV a 1 lam 1‖ := by
  have hν : 0 < ν := by linarith
  obtain ⟨hsq1, -, hre1⟩ := rootQ_facts (a := a) one_pos hs0 hs1 hsec 1
  obtain ⟨hsqν, -, hreν⟩ := rootQ_facts (a := a) hν hs0 hs1 hsec 1
  have hQ1 := rootQ_ne_zero (a := a) one_pos hs0 hs1 hsec hlam0 1
  have hQν := rootQ_ne_zero (a := a) hν hs0 hs1 hsec hlam0 1
  have hp1 : 0 < ‖rootQ a 1 lam 1‖ := norm_pos_iff.mpr hQ1
  have hpν : 0 < ‖rootQ a ν lam 1‖ := norm_pos_iff.mpr hQν
  -- real parts are positive, so the sums do not vanish
  have hre_a1 : ‖rootQ a 1 lam 1‖ / 2 + a ≤ ‖rootQ a 1 lam 1 + (a : ℂ)‖ := by
    have := Complex.re_le_norm (rootQ a 1 lam 1 + (a : ℂ))
    rw [Complex.add_re, Complex.ofReal_re] at this; linarith
  have hre_aν : ‖rootQ a ν lam 1‖ / 2 + a ≤ ‖rootQ a ν lam 1 + (a : ℂ)‖ := by
    have := Complex.re_le_norm (rootQ a ν lam 1 + (a : ℂ))
    rw [Complex.add_re, Complex.ofReal_re] at this; linarith
  have hre_s : (‖rootQ a 1 lam 1‖ + ‖rootQ a ν lam 1‖) / 2 ≤
      ‖rootQ a 1 lam 1 + rootQ a ν lam 1‖ := by
    have := Complex.re_le_norm (rootQ a 1 lam 1 + rootQ a ν lam 1)
    rw [Complex.add_re] at this; linarith
  have h1 : rootQ a 1 lam 1 + (a : ℂ) ≠ 0 := by
    intro h; rw [h, norm_zero] at hre_a1; linarith
  have hνa : rootQ a ν lam 1 + (a : ℂ) ≠ 0 := by
    intro h; rw [h, norm_zero] at hre_aν; linarith
  have hs : rootQ a 1 lam 1 + rootQ a ν lam 1 ≠ 0 := by
    intro h; rw [h, norm_zero] at hre_s; linarith
  have hQ1sq : rootQ a 1 lam 1 ^ 2 = (a : ℂ) ^ 2 + 4 * lam := by
    rw [hsq1]; unfold rootW; push_cast; ring
  have hQνsq : rootQ a ν lam 1 ^ 2 = (a : ℂ) ^ 2 + 4 * (ν : ℂ) * lam := by
    rw [hsqν]; unfold rootW; push_cast; ring
  have hΔ := Delta_identity hQ1sq hQνsq (Complex.ofReal_ne_zero.mpr hν.ne') h1 hνa hs
  have hv1 : rootV a 1 lam 1 = (rootQ a 1 lam 1 - a) / (2 * 1) := by
    unfold rootV; push_cast; ring
  have hvν : rootV a ν lam 1 = (rootQ a ν lam 1 - a) / (2 * ν) := by
    unfold rootV; push_cast; ring
  rw [hv1, hvν, hΔ, norm_div]
  have hnum : ‖(8 : ℂ) * (1 - ν) * lam ^ 2‖ = 8 * (1 - ν) * ‖lam‖ ^ 2 := by
    rw [show (8 : ℂ) * (1 - ν) * lam ^ 2 = ((8 * (1 - ν) : ℝ) : ℂ) * lam ^ 2 by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), norm_pow]
  rw [hnum, norm_mul, norm_mul]
  have hd1 : ‖rootQ a 1 lam 1 + rootQ a ν lam 1‖ ≤ ‖rootQ a 1 lam 1‖ + ‖rootQ a ν lam 1‖ :=
    norm_add_le _ _
  have hd2 : ‖(a : ℂ) + rootQ a ν lam 1‖ ≤ a + ‖rootQ a ν lam 1‖ := by
    calc _ ≤ ‖(a : ℂ)‖ + ‖rootQ a ν lam 1‖ := norm_add_le _ _
      _ = a + ‖rootQ a ν lam 1‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  have hd3 : ‖(a : ℂ) + rootQ a 1 lam 1‖ ≤ a + ‖rootQ a 1 lam 1‖ := by
    calc _ ≤ ‖(a : ℂ)‖ + ‖rootQ a 1 lam 1‖ := norm_add_le _ _
      _ = a + ‖rootQ a 1 lam 1‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  have hpos2 : 0 < ‖rootQ a 1 lam 1 + rootQ a ν lam 1‖ := norm_pos_iff.mpr hs
  have hpos3 : 0 < ‖(a : ℂ) + rootQ a ν lam 1‖ := by
    rw [add_comm]; exact norm_pos_iff.mpr hνa
  have hpos4 : 0 < ‖(a : ℂ) + rootQ a 1 lam 1‖ := by
    rw [add_comm]; exact norm_pos_iff.mpr h1
  apply div_le_div_of_nonneg_left (by have : 0 < 1 - ν := by linarith
                                      positivity) (by positivity)
  exact mul_le_mul (mul_le_mul hd1 hd2 hpos3.le (by positivity)) hd3 hpos4.le (by positivity)

/-- The elementary inequality behind `|𝓔_N| ≤ |Δ|/2`. -/
lemma numerator_numeric {a ρ t ν X1 X2 X3 Δ : ℝ} (ha : 25 ≤ a) (hν00 : 0 ≤ ν) (hν : ν < 1)
    (hρ : 248832 * a ≤ (1 - ν) * ρ) (ht : t ^ 2 = a ^ 2 + ρ) (ht0 : 0 ≤ t)
    (hX1 : X1 ≤ 36 * t * Real.exp (-(t / 48))) (hX2 : X2 ≤ 3456 * a * ρ / t ^ 3)
    (hX3 : X3 ≤ 4 / t) (hΔ : (1 - ν) * ρ ^ 2 / (12 * t ^ 3) ≤ Δ) :
    X1 + X2 + X3 ≤ Δ / 2 := by
  have hν0 : 0 < 1 - ν := by linarith
  have hρ0 : 0 < ρ := by
    by_contra hneg
    push Not at hneg
    have : (1 - ν) * ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hν0.le hneg
    linarith
  have hρa : 248832 * a ≤ ρ := by
    have : (1 - ν) * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ0.le
    linarith
  have hat : a ≤ t := by
    have : a ^ 2 ≤ t ^ 2 := by rw [ht]; linarith
    exact (sq_le_sq₀ (by linarith) ht0).mp this
  have htpos : 0 < t := by linarith
  -- the three pieces, each at most a third of `(1 - ν)ρ²/(24t³)`
  have hD : 0 < (1 - ν) * ρ ^ 2 / (24 * t ^ 3) := by positivity
  have k2 : 3456 * a * ρ / t ^ 3 ≤ (1 - ν) * ρ ^ 2 / (24 * t ^ 3) / 3 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ ρ * t ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hρ this]
  have k3 : 4 / t ≤ (1 - ν) * ρ ^ 2 / (24 * t ^ 3) / 3 := by
    rw [div_div, div_le_div_iff₀ htpos (by positivity)]
    -- `288 t² ≤ (1 - ν)ρ²`
    have h1 : (1 - ν) * ρ ^ 2 ≥ 248832 * a * ρ := by nlinarith
    have h2 : 288 * t ^ 2 ≤ 576 * a * ρ := by
      rw [ht]
      have : a ^ 2 ≤ a * ρ := by nlinarith
      have : ρ ≤ a * ρ := by nlinarith
      linarith
    have h3 : 288 * t ^ 2 ≤ (1 - ν) * ρ ^ 2 := by nlinarith
    have : 4 * (24 * t ^ 3 * 3) = 288 * t ^ 2 * t := by ring
    rw [this]
    nlinarith
  have k1 : 36 * t * Real.exp (-(t / 48)) ≤ (1 - ν) * ρ ^ 2 / (24 * t ^ 3) / 3 := by
    -- `e^{t/48} ≥ (t/48)⁶/720`
    have he : (t / 48) ^ 6 / 720 ≤ Real.exp (t / 48) := by
      have := Real.pow_div_factorial_le_exp (t / 48) (by positivity) 6
      norm_num [Nat.factorial] at this ⊢
      linarith
    have hepos := Real.exp_pos (t / 48)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_div, div_le_div_iff₀ hepos (by positivity)]
    -- `36t·(24t³·3) ≤ (1 - ν)ρ² e^{t/48}`
    have h1 : (1 - ν) * ρ ^ 2 ≥ 248832 ^ 2 * a ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hρa (by positivity : (0 : ℝ) ≤ 248832 * a)
      nlinarith
    have h2 : (1 - ν) * ρ ^ 2 * ((t / 48) ^ 6 / 720) ≤ (1 - ν) * ρ ^ 2 * Real.exp (t / 48) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    have h3 : 36 * t * (24 * t ^ 3 * 3) ≤ (1 - ν) * ρ ^ 2 * ((t / 48) ^ 6 / 720) := by
      have h4 : 248832 ^ 2 * a ^ 2 * ((t / 48) ^ 6 / 720) ≤
          (1 - ν) * ρ ^ 2 * ((t / 48) ^ 6 / 720) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h5 : 36 * t * (24 * t ^ 3 * 3) ≤ 248832 ^ 2 * a ^ 2 * ((t / 48) ^ 6 / 720) := by
        have ht2 : 625 ≤ t ^ 2 := by nlinarith
        have ha2 : 625 ≤ a ^ 2 := by nlinarith
        -- `2592 t⁴ ≤ 248832² a² t⁶/(48⁶·720)`, i.e. `2592·48⁶·720 ≤ 248832² a² t²`
        have : (2592 * 48 ^ 6 * 720 : ℝ) ≤ 248832 ^ 2 * a ^ 2 * t ^ 2 := by
          have := mul_le_mul ha2 ht2 (by norm_num) (by positivity)
          nlinarith
        have e : 248832 ^ 2 * a ^ 2 * ((t / 48) ^ 6 / 720) =
            248832 ^ 2 * a ^ 2 * t ^ 2 * t ^ 4 / (48 ^ 6 * 720) := by ring
        rw [e, le_div_iff₀ (by norm_num)]
        have ht4 : 0 ≤ t ^ 4 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right this ht4]
      linarith
    linarith
  have hhalf : (1 - ν) * ρ ^ 2 / (24 * t ^ 3) = (1 - ν) * ρ ^ 2 / (12 * t ^ 3) / 2 := by
    field_simp; ring
  linarith

/-- The exponential piece of the restarted estimate at `x₀ = 1/2`, `x = 1`. -/
lemma restart_exp_piece {e Qn q d t : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) (ht0 : 0 ≤ t)
    (he0 : 0 ≤ e) (he : e ≤ 4 * (Qn / d)) (hQ : Qn ≤ 3 * t) (hq : t / 3 ≤ q) :
    e * Real.exp (-(q / (8 * d) * (1 - 1 / 2))) ≤ 12 * t / d * Real.exp (-(t / 48)) := by
  have h1 : e ≤ 12 * t / d := by
    calc e ≤ 4 * (Qn / d) := he
      _ ≤ 4 * (3 * t / d) := by gcongr
      _ = 12 * t / d := by ring
  have h2 : Real.exp (-(q / (8 * d) * (1 - 1 / 2))) ≤ Real.exp (-(t / 48)) := by
    apply Real.exp_le_exp.mpr
    have hq0 : 0 ≤ q := le_trans (by positivity) hq
    have : q / 16 ≤ q / (8 * d) * (1 - 1 / 2) := by
      rw [show q / (8 * d) * (1 - 1 / 2) = q / (16 * d) by field_simp; ring]
      exact div_le_div_of_nonneg_left hq0 (by positivity) (by linarith)
    linarith
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

/-- The polynomial piece of the restarted estimate at `x₀ = 1/2`: at most `1728aρ/t³`. -/
lemma restart_poly_piece {a L q d t ρ : ℝ} (ha : 0 ≤ a) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hL0 : 0 ≤ L) (hL : L ≤ 2 * ρ) (ht0 : 0 < t) (hq : t / 3 ≤ q) :
    (4 * a * L / (q * (q + a * (1 / 2))) + 0 / d) / (q / (8 * d)) ≤ 1728 * a * ρ / t ^ 3 := by
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have e1 : (4 * a * L / (q * (q + a * (1 / 2))) + 0 / d) / (q / (8 * d)) =
      (32 * a * L) * (d / (q ^ 2 * (q + a / 2))) := by
    field_simp; ring
  rw [e1]
  have h1 : d / (q ^ 2 * (q + a / 2)) ≤ 1 / q ^ 3 := by
    calc d / (q ^ 2 * (q + a / 2)) ≤ 1 / (q ^ 2 * (q + a / 2)) :=
          div_le_div_of_nonneg_right hd1 (by positivity)
      _ ≤ 1 / q ^ 3 := by
          apply one_div_le_one_div_of_le (by positivity)
          have : q ^ 3 = q ^ 2 * q := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : 1 / q ^ 3 ≤ 27 / t ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (t / 3) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by positivity) hq 3
    nlinarith
  have h3 : 32 * a * L ≤ 32 * a * (2 * ρ) := by
    have := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 32 * a)
    linarith
  calc (32 * a * L) * (d / (q ^ 2 * (q + a / 2))) ≤ (32 * a * (2 * ρ)) * (27 / t ^ 3) :=
        mul_le_mul h3 (h1.trans h2) (by positivity) (by nlinarith)
    _ = 1728 * a * ρ / t ^ 3 := by ring

/-- `|Q_d(x; l)| ≤ 3t` for `x ∈ [0, 1]`, `d ≤ 1`, `|l| ≤ 2ρ`, `t² = a² + ρ`. -/
lemma outer_Q_upper {a d ρ t x : ℝ} {l : ℂ} (ha0 : 0 ≤ a) (hd : 0 < d) (hd1 : d ≤ 1)
    (hsl : -(1 / 48 * ‖l‖) ≤ l.re) (hl : ‖l‖ ≤ 2 * ρ) (hx : x ∈ Icc (0 : ℝ) 1)
    (ht2 : t ^ 2 = a ^ 2 + ρ) (ht0 : 0 ≤ t) : ‖rootQ a d l x‖ ≤ 3 * t := by
  have k := rootQ_norm_sq_le (a := a) hd (by norm_num) (by norm_num) hsl x
  have hx2 : (a * x) ^ 2 ≤ a ^ 2 := by
    have : a * x ≤ a := mul_le_of_le_one_right ha0 hx.2
    exact pow_le_pow_left₀ (mul_nonneg ha0 hx.1) this 2
  have h4 : 4 * d * ‖l‖ ≤ 8 * ρ := by
    have := mul_le_mul_of_nonneg_right hd1 (norm_nonneg l); nlinarith
  have hρ0 : 0 ≤ ρ := by have := norm_nonneg l; linarith
  have : ‖rootQ a d l x‖ ^ 2 ≤ (3 * t) ^ 2 := by nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp this

/-- `|Q_d(1; l)| ≥ t/2` for `d ≥ 1/2`, `|l| ≥ ρ/2`, `t² = a² + ρ`. -/
lemma outer_Q_lower {a d ρ t : ℝ} {l : ℂ} (hd : 1 / 2 ≤ d)
    (hsl : -(1 / 48 * ‖l‖) ≤ l.re) (hl : ρ / 2 ≤ ‖l‖) (ht2 : t ^ 2 = a ^ 2 + ρ) (ht0 : 0 ≤ t) :
    t / 2 ≤ ‖rootQ a d l 1‖ := by
  refine le_trans ?_ (rootQ_norm_ge (a := a) (by linarith) (by norm_num) (by norm_num) hsl 1)
  rw [show t / 2 = √((t / 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  apply Real.sqrt_le_sqrt
  have : ρ ≤ 4 * d * ‖l‖ := by nlinarith [norm_nonneg l]
  nlinarith

/-- `q = √((a²/4 + 4dL)/2) ≥ t/3` for `d ≥ 1/2`, `L ≥ ρ/2`, `t² = a² + ρ`. -/
lemma outer_q_lower {a d L q ρ t : ℝ} (hd : 1 / 2 ≤ d) (hL : ρ / 2 ≤ L) (hρ0 : 0 ≤ ρ)
    (hq : q = √(((a * (1 / 2)) ^ 2 + 4 * d * L) / 2)) (ht2 : t ^ 2 = a ^ 2 + ρ) (ht0 : 0 ≤ t) :
    t / 3 ≤ q := by
  rw [hq, show t / 3 = √((t / 3) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  apply Real.sqrt_le_sqrt
  have : ρ ≤ 4 * d * L := by nlinarith
  nlinarith

set_option maxHeartbeats 400000 in
/-- **The numerator error** (`outv4:num`), sector form. Let `ν ∈ [1/2, 1)`, `0 ≤ μ ≤ 1`, `a ≥ 25`,
`Re λ ≥ -|λ|/96` and `|λ| ≥ 248832a/(1 - ν)` (so `M = 248832/(1 - ν)` and `a₀ = 25`). Let `g₁`
solve `g'' + axg' = λg` and `g_ν` solve `νg'' + axg' = (λ - μ)g` on `[0, 1]` with even data. Then
neither vanishes at `1`, and with `Δ = v_{+,ν}(1; λ) - v_{+,1}(1; λ)`,
`|V_ν(1) - V₁(1) - Δ| ≤ |Δ|/2`. -/
theorem outer_numerator_error_sec {a ν μ : ℝ} {lam : ℂ} {g g1 g2 h h1 h2 : ℝ → ℂ}
    (ha : 25 ≤ a) (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hsec96 : -(1 / 96 * ‖lam‖) ≤ lam.re) (hM : 248832 * a ≤ (1 - ν) * ‖lam‖)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hgc : Continuous g) (hg1c : Continuous g1)
    (hodeg : ∀ x ∈ Icc (0 : ℝ) 1, g2 x + (a * x : ℝ) * g1 x = lam * g x)
    (hneug : g1 0 = 0) (hg0 : g 0 = 1)
    (hh : ∀ x, HasDerivAt h (h1 x) x) (hh1 : ∀ x, HasDerivAt h1 (h2 x) x)
    (hhc : Continuous h) (hh1c : Continuous h1)
    (hodeh : ∀ x ∈ Icc (0 : ℝ) 1, (ν : ℂ) * h2 x + (a * x : ℝ) * h1 x = (lam - μ) * h x)
    (hneuh : h1 0 = 0) (hh0 : h 0 = 1) :
    g 1 ≠ 0 ∧ h 1 ≠ 0 ∧
      ‖(h1 1 / h 1 - g1 1 / g 1) - (rootV a ν lam 1 - rootV a 1 lam 1)‖ ≤
        ‖rootV a ν lam 1 - rootV a 1 lam 1‖ / 2 := by
  have ha0 : 0 ≤ a := by linarith
  have hν : 0 < ν := by linarith
  have hνpos : 0 < 1 - ν := by linarith
  -- sizes of `λ` and `λ' = λ - μ`
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖lam‖ := ⟨_, rfl⟩
  have hρa : 248832 * a ≤ ρ := by
    rw [hρ]
    have : (1 - ν) * ‖lam‖ ≤ 1 * ‖lam‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  have hlam0 : lam ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hρ; linarith
  have hμn : ‖(μ : ℂ)‖ = μ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
  have hl1 : ρ - 1 ≤ ‖lam - μ‖ := by
    have := norm_sub_norm_le lam (μ : ℂ); rw [hμn] at this; linarith
  have hl2 : ‖lam - μ‖ ≤ ρ + 1 := by
    have := norm_sub_le lam (μ : ℂ); rw [hμn] at this; linarith
  have hl0 : lam - μ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hl1; linarith
  have hsec96' : -(1 / 96 * ρ) ≤ lam.re := by rw [hρ]; exact hsec96
  have hsec : -(1 / 48 * ‖lam‖) ≤ lam.re := by rw [← hρ]; linarith
  have hsec' : -(1 / 48 * ‖lam - μ‖) ≤ (lam - μ).re := by
    rw [Complex.sub_re, Complex.ofReal_re]; linarith
  have hl8 : 8 * a + 4 * 0 ≤ ‖lam‖ := by rw [← hρ]; linarith
  have hl8' : 8 * a + 4 * 0 ≤ ‖lam - μ‖ := by linarith
  -- the two even solutions in the form of `riccati_even_root`
  have hodeg' : ∀ x ∈ Icc (0 : ℝ) 1, ((1 : ℝ) : ℂ) * g2 x + (a * x : ℝ) * g1 x -
      (((fun _ : ℝ => (0 : ℝ)) x : ℝ) : ℂ) * g x = lam * g x := by
    intro x hx; have := hodeg x hx
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero]; exact this
  have hodeh' : ∀ x ∈ Icc (0 : ℝ) 1, (ν : ℂ) * h2 x + (a * x : ℝ) * h1 x -
      (((fun _ : ℝ => (0 : ℝ)) x : ℝ) : ℂ) * h x = (lam - μ) * h x := by
    intro x hx; have := hodeh x hx
    simp only [Complex.ofReal_zero, zero_mul, sub_zero]; exact this
  have hr1 := riccati_even_root (E := fun _ => 0) (ε := 0) one_pos ha0 (by norm_num) (by norm_num)
    hsec hlam0 hl8 hg hg1 hgc hg1c continuous_const (fun _ => le_rfl) (fun _ => le_rfl) hodeg'
    hneug hg0
  have hrν := riccati_even_root (E := fun _ => 0) (ε := 0) hν ha0 (by norm_num) (by norm_num)
    hsec' hl0 hl8' hh hh1 hhc hh1c continuous_const (fun _ => le_rfl) (fun _ => le_rfl) hodeh'
    hneuh hh0
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨(hr1 1 h1mem).1, (hrν 1 h1mem).1, ?_⟩
  -- the restarted estimates
  obtain ⟨q1, hq1⟩ : ∃ q, q = √(((a * (1 / 2)) ^ 2 + 4 * 1 * ‖lam‖) / 2) := ⟨_, rfl⟩
  obtain ⟨qν, hqν⟩ : ∃ q, q = √(((a * (1 / 2)) ^ 2 + 4 * ν * ‖lam - μ‖) / 2) := ⟨_, rfl⟩
  have hR1 := riccati_even_restart (E := fun _ => 0) (ε := 0) (X := 1) one_pos ha0 (by norm_num)
    (by norm_num) hsec hlam0 hl8 hg hg1 hgc hg1c continuous_const (fun _ => le_rfl)
    (fun _ => le_rfl) hodeg' hneug hg0 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) le_rfl hq1
  have hRν := riccati_even_restart (E := fun _ => 0) (ε := 0) (X := 1) hν ha0 (by norm_num)
    (by norm_num) hsec' hl0 hl8' hh hh1 hhc hh1c continuous_const (fun _ => le_rfl)
    (fun _ => le_rfl) hodeh' hneuh hh0 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) le_rfl hqν
  -- the scale `t = √(a² + ρ)`
  obtain ⟨t, ht⟩ : ∃ t, t = √(a ^ 2 + ρ) := ⟨_, rfl⟩
  have hρ00 : 0 ≤ ρ := by rw [hρ]; exact norm_nonneg _
  have ht2 : t ^ 2 = a ^ 2 + ρ := by rw [ht]; exact Real.sq_sqrt (add_nonneg (sq_nonneg a) hρ00)
  have ht0 : 0 ≤ t := by rw [ht]; exact Real.sqrt_nonneg _
  have hat : a ≤ t := (sq_le_sq₀ ha0 ht0).mp (by rw [ht2]; linarith)
  have htpos : 0 < t := by linarith
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact norm_nonneg _
  have hQup : ∀ (d : ℝ) (l : ℂ) (x : ℝ), 0 < d → d ≤ 1 → -(1 / 48 * ‖l‖) ≤ l.re →
      ‖l‖ ≤ 2 * ρ → x ∈ Icc (0 : ℝ) 1 → ‖rootQ a d l x‖ ≤ 3 * t :=
    fun d l x hd hd1 hsl hl hx => outer_Q_upper ha0 hd hd1 hsl hl hx ht2 ht0
  have hQlo : ∀ (d : ℝ) (l : ℂ), 1 / 2 ≤ d → -(1 / 48 * ‖l‖) ≤ l.re → ρ / 2 ≤ ‖l‖ →
      t / 2 ≤ ‖rootQ a d l 1‖ :=
    fun d l hd hsl hl => outer_Q_lower hd hsl hl ht2 ht0
  have hqlo : ∀ (d L q : ℝ), 1 / 2 ≤ d → ρ / 2 ≤ L → q = √(((a * (1 / 2)) ^ 2 + 4 * d * L) / 2) →
      t / 3 ≤ q :=
    fun d L q hd hL hq => outer_q_lower hd hL hρ0 hq ht2 ht0
  have hρ2 : ρ / 2 ≤ ρ - 1 := by linarith
  have hlam2 : ‖lam‖ ≤ 2 * ρ := by rw [← hρ]; linarith
  have hlam2' : ‖lam - μ‖ ≤ 2 * ρ := by linarith
  have hlamh : ρ / 2 ≤ ‖lam‖ := by rw [← hρ]; linarith
  have hlamh' : ρ / 2 ≤ ‖lam - μ‖ := by linarith
  have hq1t := hqlo 1 ‖lam‖ q1 (by norm_num) hlamh hq1
  have hqνt := hqlo ν ‖lam - μ‖ qν hν0 hlamh' hqν
  -- the pieces
  have hX1a := restart_exp_piece one_pos le_rfl ht0 (norm_nonneg _) (hr1 (1 / 2) hhalf).2.1
    (hQup 1 lam (1 / 2) one_pos le_rfl hsec hlam2 hhalf) hq1t
  have hX1b := restart_exp_piece hν hν1.le ht0 (norm_nonneg _) (hrν (1 / 2) hhalf).2.1
    (hQup ν (lam - μ) (1 / 2) hν hν1.le hsec' hlam2' hhalf) hqνt
  have hX2a := restart_poly_piece ha0 one_pos le_rfl (norm_nonneg _) hlam2 htpos hq1t
  have hX2b := restart_poly_piece ha0 hν hν1.le (norm_nonneg _) hlam2' htpos hqνt
  have hshift := rootV_shift (a := a) hν (by norm_num) (by norm_num) hsec' hsec hl0 1
  have hX3 : 4 * ‖(lam - μ) - lam‖ / (‖rootQ a ν (lam - μ) 1‖ + ‖rootQ a ν lam 1‖) ≤ 4 / t := by
    have hn : ‖(lam - μ) - lam‖ = μ := by
      rw [show (lam - μ) - lam = -(μ : ℂ) by ring, norm_neg, hμn]
    rw [hn]
    have k1 := hQlo ν (lam - μ) hν0 hsec' hlamh'
    have k2 := hQlo ν lam hν0 hsec hlamh
    calc 4 * μ / (‖rootQ a ν (lam - μ) 1‖ + ‖rootQ a ν lam 1‖) ≤ 4 * 1 / (t / 2 + t / 2) :=
          div_le_div₀ (by norm_num) (by linarith) (by positivity) (by linarith)
      _ = 4 / t := by field_simp; ring
  have hΔ := Delta_norm_lower (a := a) (s := 1 / 48) ha0 hν0 hν1 (by norm_num) (by norm_num)
    hsec hlam0
  have hΔ' : (1 - ν) * ρ ^ 2 / (12 * t ^ 3) ≤ ‖rootV a ν lam 1 - rootV a 1 lam 1‖ := by
    refine le_trans ?_ hΔ
    have k1 := hQup 1 lam 1 one_pos le_rfl hsec hlam2 h1mem
    have k2 := hQup ν lam 1 hν hν1.le hsec hlam2 h1mem
    rw [← hρ]
    have hden : (‖rootQ a 1 lam 1‖ + ‖rootQ a ν lam 1‖) * (a + ‖rootQ a ν lam 1‖) *
        (a + ‖rootQ a 1 lam 1‖) ≤ (6 * t) * (4 * t) * (4 * t) := by
      have e1 : ‖rootQ a 1 lam 1‖ + ‖rootQ a ν lam 1‖ ≤ 6 * t := by linarith
      have e2 : a + ‖rootQ a ν lam 1‖ ≤ 4 * t := by linarith
      have e3 : a + ‖rootQ a 1 lam 1‖ ≤ 4 * t := by linarith
      have p1 : 0 ≤ ‖rootQ a 1 lam 1‖ + ‖rootQ a ν lam 1‖ := by positivity
      have p2 : 0 ≤ a + ‖rootQ a ν lam 1‖ := by positivity
      have p3 : 0 ≤ a + ‖rootQ a 1 lam 1‖ := by positivity
      exact mul_le_mul (mul_le_mul e1 e2 p2 (by positivity)) e3 p3 (by positivity)
    have hdenpos : 0 < (‖rootQ a 1 lam 1‖ + ‖rootQ a ν lam 1‖) * (a + ‖rootQ a ν lam 1‖) *
        (a + ‖rootQ a 1 lam 1‖) := by
      have hQ1p : 0 < ‖rootQ a 1 lam 1‖ :=
        lt_of_lt_of_le (half_pos htpos) (hQlo 1 lam (by norm_num) hsec hlamh)
      have p1 : 0 < ‖rootQ a 1 lam 1‖ + ‖rootQ a ν lam 1‖ := by
        have := norm_nonneg (rootQ a ν lam 1); linarith
      have p2 : 0 < a + ‖rootQ a ν lam 1‖ := by
        have := hQlo ν lam hν0 hsec hlamh; linarith [half_pos htpos]
      have p3 : 0 < a + ‖rootQ a 1 lam 1‖ := by linarith
      exact mul_pos (mul_pos p1 p2) p3
    have hnum0 : 0 ≤ 8 * (1 - ν) * ρ ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hνpos.le) (sq_nonneg ρ)
    calc (1 - ν) * ρ ^ 2 / (12 * t ^ 3) = 8 * (1 - ν) * ρ ^ 2 / ((6 * t) * (4 * t) * (4 * t)) := by
          field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left hnum0 hdenpos hden
  -- the decomposition `𝓔_N = e_ν(1) - e₁(1) + (shift)`
  have hdec : (h1 1 / h 1 - g1 1 / g 1) - (rootV a ν lam 1 - rootV a 1 lam 1) =
      (h1 1 / h 1 - rootV a ν (lam - μ) 1) - (g1 1 / g 1 - rootV a 1 lam 1) +
        (rootV a ν (lam - μ) 1 - rootV a ν lam 1) := by ring
  rw [hdec]
  have htri := norm_add_le ((h1 1 / h 1 - rootV a ν (lam - μ) 1) - (g1 1 / g 1 - rootV a 1 lam 1))
    (rootV a ν (lam - μ) 1 - rootV a ν lam 1)
  have htri2 := norm_sub_le (h1 1 / h 1 - rootV a ν (lam - μ) 1) (g1 1 / g 1 - rootV a 1 lam 1)
  have key := numerator_numeric (ρ := ρ) (t := t) (ν := ν) ha (by linarith) hν1 (by rw [← hρ] at hM; exact hM)
    ht2 ht0 (X1 := 12 * t / 1 * Real.exp (-(t / 48)) + 12 * t / ν * Real.exp (-(t / 48)))
    (X2 := 1728 * a * ρ / t ^ 3 + 1728 * a * ρ / t ^ 3) (X3 := 4 / t) ?_ ?_ le_rfl hΔ'
  · -- assemble
    have hR1' : ‖g1 1 / g 1 - rootV a 1 lam 1‖ ≤
        12 * t / 1 * Real.exp (-(t / 48)) + 1728 * a * ρ / t ^ 3 := by
      refine hR1.trans ?_
      have := hX2a
      rw [← hρ] at this
      linarith
    have hRν' : ‖h1 1 / h 1 - rootV a ν (lam - μ) 1‖ ≤
        12 * t / ν * Real.exp (-(t / 48)) + 1728 * a * ρ / t ^ 3 := by
      refine hRν.trans ?_
      linarith
    linarith
  · -- `X1 ≤ 36te^{-t/48}`
    have hν2 : 12 * t / ν ≤ 24 * t := by
      rw [div_le_iff₀ hν]
      have := mul_le_mul_of_nonneg_left hν0 (by linarith : (0 : ℝ) ≤ 24 * t)
      linarith
    have he := (Real.exp_pos (-(t / 48))).le
    have k2 := mul_le_mul_of_nonneg_right hν2 he
    have k1 : 12 * t / 1 * Real.exp (-(t / 48)) = 12 * t * Real.exp (-(t / 48)) := by ring
    rw [k1]
    linarith
  · exact le_of_eq (by ring)

/-- **The numerator error** (`outv4:num`) on the strip `Re λ ≥ -2a`. -/
theorem outer_numerator_error {a ν μ : ℝ} {lam : ℂ} {g g1 g2 h h1 h2 : ℝ → ℂ}
    (ha : 25 ≤ a) (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hre : -(2 * a) ≤ lam.re) (hM : 248832 * a ≤ (1 - ν) * ‖lam‖)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hgc : Continuous g) (hg1c : Continuous g1)
    (hodeg : ∀ x ∈ Icc (0 : ℝ) 1, g2 x + (a * x : ℝ) * g1 x = lam * g x)
    (hneug : g1 0 = 0) (hg0 : g 0 = 1)
    (hh : ∀ x, HasDerivAt h (h1 x) x) (hh1 : ∀ x, HasDerivAt h1 (h2 x) x)
    (hhc : Continuous h) (hh1c : Continuous h1)
    (hodeh : ∀ x ∈ Icc (0 : ℝ) 1, (ν : ℂ) * h2 x + (a * x : ℝ) * h1 x = (lam - μ) * h x)
    (hneuh : h1 0 = 0) (hh0 : h 0 = 1) :
    g 1 ≠ 0 ∧ h 1 ≠ 0 ∧
      ‖(h1 1 / h 1 - g1 1 / g 1) - (rootV a ν lam 1 - rootV a 1 lam 1)‖ ≤
        ‖rootV a ν lam 1 - rootV a 1 lam 1‖ / 2 := by
  have hsec96 : -(1 / 96 * ‖lam‖) ≤ lam.re := by
    have : (1 - ν) * ‖lam‖ ≤ 1 * ‖lam‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  exact outer_numerator_error_sec ha hν0 hν1 hμ0 hμ1 hsec96 hM hg hg1 hgc hg1c hodeg hneug hg0
    hh hh1 hhc hh1c hodeh hneuh hh0

end Numerator

end ThermoBlowup
