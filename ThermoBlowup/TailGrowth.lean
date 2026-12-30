/-
# Qualitative adjoint tail bounds (Lemma `directv4:tail-growth`, the value bounds)

> **Lemma `directv4:tail-growth`.** Fix `a > 0`, `L > 1`, and `μ ∈ ℝ`. Suppose that `E` and `Ef`
> are continuous and nonnegative and that, for `x ≥ 1`, `E(x) ≤ C_E(1+x)^{-2}` and
> `(Ef)(x) ≤ C_F(1+x)^{-1}`. Let `λ ∈ ℝ`, `|λ| ≤ a/16`, and let the real-valued pair
> `(u, v) ∈ C²([0,∞))² ∩ L²(m)²` solve
> `u'' + (L-2)axu' - A(x)u + L²Ev = 0`, `v'' - axv' - (λ - LEf)v - (Ef)u = 0`,
> where `A(x) = a(L-1)(ax² - 1) + L(λ - μ) + LE`. There are `R ≥ 1` and `C < ∞` such that, for
> `x ≥ R`, `|u(x)| ≤ Cx^{-3/2}`, `|v(x)| ≤ Cx^{1/2}`, `|u'(x)| + |v'(x)| ≤ Cx^{-1/2}`. ...

The paper's proof: a preliminary bound `|u| + |v| ≤ Cx^{1/2}e^{ax²/4}‖(u,v)‖` from a local
estimate and `(u, v) ∈ L²(m)`; the cooperative majorant `𝓜` of the system; the comparison
functions `B = (x^{-3/2}, x^{1/2})` and `G = (e^{γx²}, e^{γx²})`, `γ = 3a/8`, for which
`𝓜B < 0` and `𝓜G < 0` on `[R, ∞)`; comparison of `(|u|, |v|)` with `CB + εG` on finite
intervals `[R, T]` (the endpoint `T` is handled by the preliminary bound, since `γ > a/4`); then
`ε ↓ 0`. Afterwards, the derivative bounds and the flux limits.

## What is formalized

* `tail_MB1`, `tail_MB2`, `tail_MG1`, `tail_MG2`: the four barrier inequalities, from the
  paper's expansions, e.g.
  `(𝓜B)₁/x^{-3/2} = (15/4)x^{-2} - (3/2)(L-2)a - A + L²Ex²`, with explicit thresholds.
* `tail_growth_values`: the value bounds `|u(x)| ≤ Cx^{-3/2}`, `|v(x)| ≤ Cx^{1/2}` for
  `x ≥ R`, from the cooperative comparison principle `coop_comparison` on `[R, T]`, `T → ∞`,
  `ε ↓ 0`.

The preliminary bound is a hypothesis, in the form `|u| + |v| ≤ C_p(1+x)e^{ax²/4}` (any
polynomial factor would do). Not formalized: the local estimate behind it, and the derivative
bounds and flux limits that follow the value bounds.
-/
import ThermoBlowup.CoopComparison
import ThermoBlowup.ElementaryTools
import ThermoBlowup.GaussianReserve

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-! ### Power functions -/

lemma rpow_deriv_eventually {p x : ℝ} (hx : 0 < x) :
    deriv (fun x : ℝ => x ^ p) =ᶠ[𝓝 x] fun x => p * x ^ (p - 1) := by
  filter_upwards [lt_mem_nhds hx] with y hy
  exact (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).deriv

lemma hasDerivAt_deriv_rpow {p x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (fun x : ℝ => x ^ p)) (p * ((p - 1) * x ^ (p - 2))) x := by
  have h := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.ne')).const_mul p
  rw [show p - 1 - 1 = p - 2 by ring] at h
  exact h.congr_of_eventuallyEq (rpow_deriv_eventually hx)

lemma deriv_rpow_eq {p x : ℝ} (hx : 0 < x) :
    deriv (fun x : ℝ => x ^ p) x = p * x ^ p * x⁻¹ := by
  rw [(Real.hasDerivAt_rpow_const (Or.inl hx.ne')).deriv, Real.rpow_sub hx, Real.rpow_one]
  ring

lemma deriv2_rpow_eq {p x : ℝ} (hx : 0 < x) :
    deriv (deriv (fun x : ℝ => x ^ p)) x = p * (p - 1) * x ^ p * x⁻¹ ^ 2 := by
  rw [(hasDerivAt_deriv_rpow hx).deriv, Real.rpow_sub hx, Real.rpow_two]
  ring

/-- `x^{1/2} = x^{-3/2}·x²` for `x > 0`. -/
lemma rpow_half_eq {x : ℝ} (hx : 0 < x) : x ^ (1 / 2 : ℝ) = x ^ (-(3 / 2) : ℝ) * x ^ 2 := by
  rw [← Real.rpow_two, ← Real.rpow_add hx]
  norm_num

/-! ### The four barrier inequalities -/

/-- `(𝓜B)₁ < 0`: `B₁ = x^{-3/2}`, `B₂ = x^{1/2}`. -/
lemma tail_MB1 {a L lam μ CE x Ex : ℝ} (ha : 0 < a) (hL : 1 < L) (hx : 1 ≤ x) (hE0 : 0 ≤ Ex)
    (hE : Ex * (1 + x) ^ 2 ≤ CE)
    (hK : 15 / 4 + 3 / 2 * |L - 2| * a + a * (L - 1) + L * |lam - μ| + L ^ 2 * CE <
      a ^ 2 * (L - 1) * x ^ 2) :
    deriv (deriv (fun x : ℝ => x ^ (-(3 / 2) : ℝ))) x +
      (L - 2) * a * x * deriv (fun x : ℝ => x ^ (-(3 / 2) : ℝ)) x -
      (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ) + L * Ex) * x ^ (-(3 / 2) : ℝ) +
      L ^ 2 * Ex * x ^ (1 / 2 : ℝ) < 0 := by
  have hx0 : 0 < x := by linarith
  rw [deriv2_rpow_eq hx0, deriv_rpow_eq hx0, rpow_half_eq hx0]
  set y := x ^ (-(3 / 2) : ℝ) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
  set t := x⁻¹ with ht
  have hxt : x * t = 1 := mul_inv_cancel₀ hx0.ne'
  have ht0 : 0 < t := inv_pos.mpr hx0
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ hx
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  set br := 15 / 4 * t ^ 2 - 3 / 2 * (L - 2) * a -
    (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ) + L * Ex) + L ^ 2 * Ex * x ^ 2 with hbr
  have e : -(3 / 2) * (-(3 / 2) - 1) * y * t ^ 2 + (L - 2) * a * x * (-(3 / 2) * y * t) -
      (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ) + L * Ex) * y +
      L ^ 2 * Ex * (y * x ^ 2) = y * br := by
    rw [hbr]
    linear_combination ((L - 2) * a * (-(3 / 2)) * y) * hxt
  rw [e]
  apply mul_neg_of_pos_of_neg hy0
  have h1 : -(3 / 2 * (L - 2) * a) ≤ 3 / 2 * |L - 2| * a := by
    have := neg_le_abs (L - 2)
    nlinarith
  have h2 : -(L * (lam - μ)) ≤ L * |lam - μ| := by
    have := neg_le_abs (lam - μ)
    nlinarith
  have h3 : Ex * x ^ 2 ≤ CE := by
    have : Ex * x ^ 2 ≤ Ex * (1 + x) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hE0
    linarith
  have h4 : L ^ 2 * (Ex * x ^ 2) ≤ L ^ 2 * CE := mul_le_mul_of_nonneg_left h3 (sq_nonneg L)
  have h5 : 0 ≤ L * Ex := mul_nonneg (by linarith) hE0
  have h6 : 15 / 4 * t ^ 2 ≤ 15 / 4 := by nlinarith
  rw [hbr]
  nlinarith

/-- `(𝓜B)₂ < 0`. -/
lemma tail_MB2 {a L lam CF x Efx : ℝ} (ha : 0 < a) (hL : 1 < L) (hx : 1 ≤ x)
    (hlam : |lam| ≤ a / 16) (hEf0 : 0 ≤ Efx) (hEf : Efx * (1 + x) ≤ CF)
    (hK : 16 * (L + 1) * CF < 7 * a * x) :
    deriv (deriv (fun x : ℝ => x ^ (1 / 2 : ℝ))) x +
      -(a * x) * deriv (fun x : ℝ => x ^ (1 / 2 : ℝ)) x -
      (lam - L * Efx) * x ^ (1 / 2 : ℝ) + Efx * x ^ (-(3 / 2) : ℝ) < 0 := by
  have hx0 : 0 < x := by linarith
  rw [deriv2_rpow_eq hx0, deriv_rpow_eq hx0]
  set t := x⁻¹ with ht
  have hxt : x * t = 1 := mul_inv_cancel₀ hx0.ne'
  have ht0 : 0 < t := inv_pos.mpr hx0
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ hx
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  set z := x ^ (1 / 2 : ℝ) with hz
  have hz0 : 0 < z := Real.rpow_pos_of_pos hx0 _
  have hy : x ^ (-(3 / 2) : ℝ) = z * t ^ 2 := by
    have h := rpow_half_eq hx0
    rw [← hz] at h
    have e : x ^ (-(3 / 2) : ℝ) * (x * t) ^ 2 = z * t ^ 2 := by rw [h]; ring
    rw [hxt, one_pow, mul_one] at e
    exact e
  rw [hy]
  set br := -(1 / 4) * t ^ 2 - a / 2 - lam + L * Efx + Efx * t ^ 2 with hbr
  have e : 1 / 2 * (1 / 2 - 1) * z * t ^ 2 + -(a * x) * (1 / 2 * z * t) -
      (lam - L * Efx) * z + Efx * (z * t ^ 2) = z * br := by
    rw [hbr]
    linear_combination (-(a / 2) * z) * hxt
  rw [e]
  apply mul_neg_of_pos_of_neg hz0
  have hlam' : -lam ≤ a / 16 := by
    have := neg_le_abs lam
    linarith
  -- `(L + 1)Ef < 7a/16`
  have hEfa : (L + 1) * Efx < 7 * a / 16 := by
    have h1 : (L + 1) * (Efx * (1 + x)) ≤ (L + 1) * CF := mul_le_mul_of_nonneg_left hEf (by linarith)
    have h2 : (L + 1) * CF < 7 * a / 16 * x := by linarith
    have h3 : 7 * a / 16 * x < 7 * a / 16 * (1 + x) := by nlinarith
    have h4 : (L + 1) * Efx * (1 + x) < 7 * a / 16 * (1 + x) := by nlinarith
    exact lt_of_mul_lt_mul_right h4 (by linarith)
  have h5 : Efx * t ^ 2 ≤ Efx := by nlinarith
  rw [hbr]
  nlinarith

/-- `(𝓜G)₁ < 0` for `G = e^{γx²}`, `γ = 3a/8`. -/
lemma tail_MG1 {a L lam μ CE x Ex : ℝ} (ha : 0 < a) (hL : 1 < L) (hx : 1 ≤ x) (hE0 : 0 ≤ Ex)
    (hE : Ex * (1 + x) ^ 2 ≤ CE)
    (hK : 3 * a / 4 + a * (L - 1) + L * |lam - μ| + L ^ 2 * CE < 3 * a ^ 2 / 16 * x ^ 2) :
    deriv (deriv (expSq (3 * a / 8))) x + (L - 2) * a * x * deriv (expSq (3 * a / 8)) x -
      (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ) + L * Ex) * expSq (3 * a / 8) x +
      L ^ 2 * Ex * expSq (3 * a / 8) x < 0 := by
  rw [(hasDerivAt_deriv_expSq (3 * a / 8) x).deriv, deriv_expSq]
  have hG := expSq_pos (3 * a / 8) x
  set G := expSq (3 * a / 8) x
  have e : (2 * (3 * a / 8) + 4 * (3 * a / 8) ^ 2 * x ^ 2) * G +
      (L - 2) * a * x * (2 * (3 * a / 8) * x * G) -
      (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ) + L * Ex) * G + L ^ 2 * Ex * G =
      G * (3 * a / 4 + a ^ 2 * x ^ 2 * (1 / 16 - L / 4) + a * (L - 1) - L * (lam - μ) -
        L * Ex + L ^ 2 * Ex) := by ring
  rw [e]
  apply mul_neg_of_pos_of_neg hG
  have h1 : a ^ 2 * x ^ 2 * (1 / 16 - L / 4) ≤ -(3 * a ^ 2 / 16 * x ^ 2) := by
    have : 0 ≤ a ^ 2 * x ^ 2 := by positivity
    nlinarith
  have h2 : -(L * (lam - μ)) ≤ L * |lam - μ| := by
    have := neg_le_abs (lam - μ)
    nlinarith
  have h3 : Ex ≤ CE := by
    have : Ex * 1 ≤ Ex * (1 + x) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hE0
    linarith
  have h4 : L ^ 2 * Ex ≤ L ^ 2 * CE := mul_le_mul_of_nonneg_left h3 (sq_nonneg L)
  have h5 : 0 ≤ L * Ex := mul_nonneg (by linarith) hE0
  linarith

/-- `(𝓜G)₂ < 0` for `G = e^{γx²}`, `γ = 3a/8`. -/
lemma tail_MG2 {a L lam CF x Efx : ℝ} (hL : 1 < L) (hx : 1 ≤ x)
    (hlam : |lam| ≤ a / 16) (hEf0 : 0 ≤ Efx) (hEf : Efx * (1 + x) ≤ CF)
    (hK : 13 * a / 16 + (L + 1) * CF < 3 * a ^ 2 / 16 * x ^ 2) :
    deriv (deriv (expSq (3 * a / 8))) x + -(a * x) * deriv (expSq (3 * a / 8)) x -
      (lam - L * Efx) * expSq (3 * a / 8) x + Efx * expSq (3 * a / 8) x < 0 := by
  rw [(hasDerivAt_deriv_expSq (3 * a / 8) x).deriv, deriv_expSq]
  have hG := expSq_pos (3 * a / 8) x
  set G := expSq (3 * a / 8) x
  have e : (2 * (3 * a / 8) + 4 * (3 * a / 8) ^ 2 * x ^ 2) * G +
      -(a * x) * (2 * (3 * a / 8) * x * G) - (lam - L * Efx) * G + Efx * G =
      G * (3 * a / 4 - 3 * a ^ 2 / 16 * x ^ 2 - lam + (L + 1) * Efx) := by ring
  rw [e]
  apply mul_neg_of_pos_of_neg hG
  have hlam' : -lam ≤ a / 16 := by
    have := neg_le_abs lam
    linarith
  have h3 : Efx ≤ CF := by
    have : Efx * 1 ≤ Efx * (1 + x) := mul_le_mul_of_nonneg_left (by linarith) hEf0
    linarith
  have h4 : (L + 1) * Efx ≤ (L + 1) * CF := mul_le_mul_of_nonneg_left h3 (by linarith)
  linarith

/-! ### The value bounds -/

/-- **Lemma `directv4:tail-growth`, value bounds.** Under the hypotheses of the lemma (on
`[1, ∞)`), with the preliminary bound `|u| + |v| ≤ C_p(1+x)e^{ax²/4}` as a hypothesis, there
are `R ≥ 1` and `C` with `|u(x)| ≤ Cx^{-3/2}` and `|v(x)| ≤ Cx^{1/2}` for `x ≥ R`. -/
theorem tail_growth_values {a L lam μ CE CF Cp : ℝ} {E Ef u v : ℝ → ℝ} {U : Set ℝ}
    (ha : 0 < a) (hL : 1 < L) (hlam : |lam| ≤ a / 16)
    (hU : IsOpen U) (hIU : Ici 1 ⊆ U)
    (hu1 : ∀ x ∈ U, DifferentiableAt ℝ u x) (hu2 : ∀ x ∈ U, DifferentiableAt ℝ (deriv u) x)
    (hv1 : ∀ x ∈ U, DifferentiableAt ℝ v x) (hv2 : ∀ x ∈ U, DifferentiableAt ℝ (deriv v) x)
    (hE0 : ∀ x ≥ 1, 0 ≤ E x) (hEf0 : ∀ x ≥ 1, 0 ≤ Ef x)
    (hE : ∀ x ≥ 1, E x * (1 + x) ^ 2 ≤ CE) (hEf : ∀ x ≥ 1, Ef x * (1 + x) ≤ CF)
    (hequ : ∀ x ≥ 1, deriv (deriv u) x + (L - 2) * a * x * deriv u x -
      (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ) + L * E x) * u x +
      L ^ 2 * E x * v x = 0)
    (heqv : ∀ x ≥ 1, deriv (deriv v) x - a * x * deriv v x - (lam - L * Ef x) * v x -
      Ef x * u x = 0)
    (hpre : ∀ x ≥ 1, |u x| + |v x| ≤ Cp * (1 + x) * expSq (a / 4) x) :
    ∃ R ≥ 1, ∃ C, ∀ x ≥ R, |u x| ≤ C * x ^ (-(3 / 2) : ℝ) ∧ |v x| ≤ C * x ^ (1 / 2 : ℝ) := by
  -- the thresholds
  have hx2 : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have hL1 : 0 < L - 1 := by linarith
  have ev1 := (hx2.const_mul_atTop (by positivity : 0 < a ^ 2 * (L - 1))).eventually_gt_atTop
    (15 / 4 + 3 / 2 * |L - 2| * a + a * (L - 1) + L * |lam - μ| + L ^ 2 * CE)
  have ev3 := (hx2.const_mul_atTop (by positivity : 0 < 3 * a ^ 2 / 16)).eventually_gt_atTop
    (max (3 * a / 4 + a * (L - 1) + L * |lam - μ| + L ^ 2 * CE) (13 * a / 16 + (L + 1) * CF))
  have ev2 := (tendsto_id.const_mul_atTop (by positivity : 0 < 7 * a)).eventually_gt_atTop
    (16 * (L + 1) * CF)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((ev1.and ev3).and ev2)
  set R := max R₀ 1 with hRdef
  have hR1 : 1 ≤ R := le_max_right _ _
  have hRR₀ : R₀ ≤ R := le_max_left _ _
  have hthr : ∀ x ≥ R, 1 ≤ x ∧
      15 / 4 + 3 / 2 * |L - 2| * a + a * (L - 1) + L * |lam - μ| + L ^ 2 * CE <
        a ^ 2 * (L - 1) * x ^ 2 ∧
      3 * a / 4 + a * (L - 1) + L * |lam - μ| + L ^ 2 * CE < 3 * a ^ 2 / 16 * x ^ 2 ∧
      13 * a / 16 + (L + 1) * CF < 3 * a ^ 2 / 16 * x ^ 2 ∧
      16 * (L + 1) * CF < 7 * a * x := by
    intro x hx
    obtain ⟨⟨h1, h3⟩, h2⟩ := hR₀ x (le_trans hRR₀ hx)
    exact ⟨le_trans hR1 hx, h1, lt_of_le_of_lt (le_max_left _ _) h3,
      lt_of_le_of_lt (le_max_right _ _) h3, h2⟩
  -- the comparison functions
  set B₁ : ℝ → ℝ := fun x => x ^ (-(3 / 2) : ℝ) with hB₁
  set B₂ : ℝ → ℝ := fun x => x ^ (1 / 2 : ℝ) with hB₂
  set G : ℝ → ℝ := expSq (3 * a / 8) with hG
  have hB₁pos : ∀ x ≥ R, 0 < B₁ x := fun x hx => Real.rpow_pos_of_pos (by linarith) _
  have hB₂pos : ∀ x ≥ R, 0 < B₂ x := fun x hx => Real.rpow_pos_of_pos (by linarith) _
  set C := max (|u R| / B₁ R) (|v R| / B₂ R) with hC
  have hC0 : 0 ≤ C := le_trans (div_nonneg (abs_nonneg _) (hB₁pos R le_rfl).le) (le_max_left _ _)
  have hCR₁ : |u R| ≤ C * B₁ R := by
    have h := le_max_left (|u R| / B₁ R) (|v R| / B₂ R)
    rw [← hC, div_le_iff₀ (hB₁pos R le_rfl)] at h
    exact h
  have hCR₂ : |v R| ≤ C * B₂ R := by
    have h := le_max_right (|u R| / B₁ R) (|v R| / B₂ R)
    rw [← hC, div_le_iff₀ (hB₂pos R le_rfl)] at h
    exact h
  -- the comparison on `[R, T]`
  set U' := U ∩ Ioi (1 / 2 : ℝ) with hU'
  have hU'o : IsOpen U' := hU.inter isOpen_Ioi
  have key : ∀ ε > 0, ∀ x ≥ R, |u x| ≤ C * B₁ x + ε * G x ∧ |v x| ≤ C * B₂ x + ε * G x := by
    intro ε hε x hx
    -- a far endpoint `T`
    have hfar : ∀ᶠ T in atTop, Cp * (1 + T) ^ (1 : ℝ) < ε * expSq (a / 8) T :=
      eventually_poly_lt_expSq (by positivity) hε
    obtain ⟨T, hT, hTx⟩ := (hfar.and (eventually_ge_atTop (max x R + 1))).exists
    have hTR : R ≤ T := by have := le_max_right x R; linarith
    have hxT : x ≤ T := by have := le_max_left x R; linarith
    have hT1 : 1 ≤ T := le_trans hR1 hTR
    have hTend : |u T| + |v T| < ε * G T := by
      have h1 := hpre T hT1
      rw [Real.rpow_one] at hT
      have h2 : Cp * (1 + T) * expSq (a / 4) T < ε * expSq (a / 8) T * expSq (a / 4) T :=
        mul_lt_mul_of_pos_right hT (expSq_pos _ _)
      have e : ε * expSq (a / 8) T * expSq (a / 4) T = ε * G T := by
        rw [mul_assoc, expSq_mul_expSq, hG, show a / 8 + a / 4 = 3 * a / 8 by ring]
      linarith
    have hIU' : Icc R T ⊆ U' := fun z hz =>
      ⟨hIU (show (1 : ℝ) ≤ z from le_trans hR1 hz.1), show (1 / 2 : ℝ) < z by linarith [hz.1]⟩
    have hdiffB : ∀ {p : ℝ}, ∀ z ∈ U', DifferentiableAt ℝ (fun x : ℝ => x ^ p) z :=
      fun z hz => (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hz.2.out] : (0 : ℝ) < z).ne')).differentiableAt
    have hdiffB' : ∀ {p : ℝ}, ∀ z ∈ Ioo R T, DifferentiableAt ℝ (deriv (fun x : ℝ => x ^ p)) z :=
      fun z hz => (hasDerivAt_deriv_rpow (by linarith [hz.1] : (0 : ℝ) < z)).differentiableAt
    have hzU : ∀ z ∈ Ioo R T, z ∈ U := fun z hz => hIU (show (1 : ℝ) ≤ z by linarith [hz.1])
    have hcmp := coop_comparison (R := R) (T := T) (C := C) (ε := ε) (y₁ := u) (y₂ := v)
      (b₁ := fun x => (L - 2) * a * x)
      (c₁ := fun x => a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ) + L * E x)
      (e₁ := fun x => L ^ 2 * E x) (d₁ := fun x => L ^ 2 * E x)
      (b₂ := fun x => -(a * x)) (c₂ := fun x => lam - L * Ef x) (e₂ := fun x => -Ef x)
      (d₂ := fun x => Ef x) (B₁ := B₁) (B₂ := B₂) (G₁ := G) (G₂ := G) (U := U')
      hC0 hε.le hU'o hIU' (fun z hz => hu1 z hz.1) (fun z hz => hu2 z (hzU z hz))
      (fun z hz => hv1 z hz.1) (fun z hz => hv2 z (hzU z hz)) hdiffB hdiffB' hdiffB hdiffB'
      (fun z _ => differentiable_expSq _ z)
      (fun z _ => (hasDerivAt_deriv_expSq _ z).differentiableAt)
      (fun z _ => differentiable_expSq _ z)
      (fun z _ => (hasDerivAt_deriv_expSq _ z).differentiableAt)
      (fun z hz => hequ z (by linarith [hz.1]))
      (fun z hz => by linear_combination heqv z (by linarith [hz.1]))
      (fun z hz => by
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg L) (hE0 z (by linarith [hz.1])))])
      (fun z hz => by rw [abs_neg, abs_of_nonneg (hEf0 z (by linarith [hz.1]))])
      (fun z hz => hB₁pos z hz.1) (fun z hz => hB₂pos z hz.1)
      (fun z hz => by
        obtain ⟨h1, hK1, -, -, -⟩ := hthr z hz.1.le
        exact tail_MB1 ha hL h1 (hE0 z h1) (hE z h1) hK1)
      (fun z hz => by
        obtain ⟨h1, -, -, -, hK2⟩ := hthr z hz.1.le
        exact tail_MB2 ha hL h1 hlam (hEf0 z h1) (hEf z h1) hK2)
      (fun z hz => by
        obtain ⟨h1, -, hK3, -, -⟩ := hthr z hz.1.le
        exact (tail_MG1 ha hL h1 (hE0 z h1) (hE z h1) hK3).le)
      (fun z hz => by
        obtain ⟨h1, -, -, hK4, -⟩ := hthr z hz.1.le
        exact (tail_MG2 hL h1 hlam (hEf0 z h1) (hEf z h1) hK4).le)
      (by have := mul_nonneg hε.le (expSq_pos (3 * a / 8) R).le; linarith)
      (by have := mul_nonneg hε.le (expSq_pos (3 * a / 8) R).le; linarith)
      (by
        have h1 : 0 ≤ C * B₁ T := mul_nonneg hC0 (hB₁pos T hTR).le
        have h2 := abs_nonneg (v T)
        linarith)
      (by
        have h1 : 0 ≤ C * B₂ T := mul_nonneg hC0 (hB₂pos T hTR).le
        have h2 := abs_nonneg (u T)
        linarith)
    exact hcmp x ⟨hx, hxT⟩
  refine ⟨R, hR1, C, fun x hx => ⟨?_, ?_⟩⟩
  · apply le_of_forall_pos_le_add
    intro δ hδ
    have hGx := expSq_pos (3 * a / 8) x
    have h := (key (δ / G x) (div_pos hδ hGx) x hx).1
    rwa [div_mul_cancel₀ _ hGx.ne'] at h
  · apply le_of_forall_pos_le_add
    intro δ hδ
    have hGx := expSq_pos (3 * a / 8) x
    have h := (key (δ / G x) (div_pos hδ hGx) x hx).2
    rwa [div_mul_cancel₀ _ hGx.ne'] at h

/-! ### The flux limit `m v' → 0` -/

/-- A function with `w' ≥ c > 0` on `[X, ∞)` cannot be `O(√x)`. -/
lemma linear_vs_sqrt {w w' : ℝ → ℝ} {X c C : ℝ} (hX : 0 ≤ X) (hc : 0 < c)
    (hd : ∀ x ≥ X, HasDerivAt w (w' x) x) (hw' : ∀ x ≥ X, c ≤ w' x)
    (hw : ∀ x ≥ X, |w x| ≤ C * √x) : False := by
  set C' := max C 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hCC' : C ≤ C' := le_max_left _ _
  set x := 2 * X + 2 * |w X| / c + C' ^ 2 / c ^ 2 + 1 with hx
  have hxX : X ≤ x := by
    have h1 : 0 ≤ 2 * |w X| / c := by positivity
    have h2 : 0 ≤ C' ^ 2 / c ^ 2 := by positivity
    linarith
  -- `t ↦ w t - ct` is monotone on `[X, ∞)`
  have hmono : MonotoneOn (fun t => w t - c * t) (Ici X) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici X)
    · exact fun t ht => ((hd t ht).continuousAt.sub
        (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact ((hd t (le_of_lt ht)).sub ((hasDerivAt_id' t).const_mul c)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hder : HasDerivAt (fun t => w t - c * t) (w' t - c * 1) t :=
        (hd t (le_of_lt ht)).sub ((hasDerivAt_id' t).const_mul c)
      rw [hder.deriv]
      have := hw' t (le_of_lt ht)
      linarith
  have h1 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hxX) hxX
  simp only at h1
  -- the growth bound at `x`
  have hx0 : 0 ≤ x := le_trans hX hxX
  have hs : √x ^ 2 = x := Real.sq_sqrt hx0
  have hsq0 := Real.sqrt_nonneg x
  have h2 : w x ≤ C' * √x := by
    have := hw x hxX
    have := le_abs_self (w x)
    have : C * √x ≤ C' * √x := mul_le_mul_of_nonneg_right hCC' hsq0
    linarith
  have h3 : -|w X| ≤ w X := neg_abs_le _
  have key1 : c * (x - X) - |w X| ≤ C' * √x := by linarith
  have key2 : 2 * c * (C' * √x) ≤ c ^ 2 * x + C' ^ 2 := by
    nlinarith [sq_nonneg (c * √x - C')]
  have key3 : 2 * c * (c * (x - X) - |w X|) ≤ c ^ 2 * x + C' ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_left key1 (by positivity)) key2
  have e1 : c ^ 2 * (2 * |w X| / c) = 2 * c * |w X| * (c / c) := by ring
  have e2 : c ^ 2 * (C' ^ 2 / c ^ 2) = C' ^ 2 * (c ^ 2 / c ^ 2) := by ring
  rw [div_self hc.ne', mul_one] at e1
  rw [div_self (by positivity), mul_one] at e2
  have e3 : c ^ 2 * x = 2 * c ^ 2 * X + 2 * c * |w X| + C' ^ 2 + c ^ 2 := by
    rw [hx]
    have : c ^ 2 * (2 * X + 2 * |w X| / c + C' ^ 2 / c ^ 2 + 1) =
        2 * c ^ 2 * X + c ^ 2 * (2 * |w X| / c) + c ^ 2 * (C' ^ 2 / c ^ 2) + c ^ 2 := by ring
    rw [this, e1, e2]
  have hc2 : 0 < c ^ 2 := by positivity
  nlinarith

/-- **Lemma `directv4:tail-growth`, the flux limit `m v' → 0`.** If `v` solves the temperature
equation `v'' - axv' - (λ - LEf)v - (Ef)u = 0` on `[R, ∞)` (`R ≥ 1`), `Ef` is continuous with
`0 ≤ Ef ≤ C_F(1+x)^{-1}`, `u` is continuous and `|u| ≤ Cx^{-3/2}`, `|v| ≤ Cx^{1/2}` (the value
bounds), then `m(x)v'(x) → 0`. This is the flux hypothesis of Lemma `directv4:lem:flux`
(`flux_F1`). -/
theorem tail_flux_limit {a L lam R C CF : ℝ} {Ef u v : ℝ → ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hR : 1 ≤ R) (hv1 : ∀ x ≥ R, DifferentiableAt ℝ v x)
    (hv2 : ∀ x ≥ R, DifferentiableAt ℝ (deriv v) x) (huc : ContinuousOn u (Ici R))
    (hEfc : ContinuousOn Ef (Ici R)) (hEf0 : ∀ x ≥ R, 0 ≤ Ef x)
    (hEf : ∀ x ≥ R, Ef x * (1 + x) ≤ CF)
    (heqv : ∀ x ≥ R, deriv (deriv v) x - a * x * deriv v x - (lam - L * Ef x) * v x -
      Ef x * u x = 0)
    (hub : ∀ x ≥ R, |u x| ≤ C * x ^ (-(3 / 2) : ℝ))
    (hvb : ∀ x ≥ R, |v x| ≤ C * x ^ (1 / 2 : ℝ)) :
    Tendsto (fun x => gw a x * deriv v x) atTop (𝓝 0) := by
  set g : ℝ → ℝ := fun x => (lam - L * Ef x) * v x + Ef x * u x with hg
  -- the derivative of the flux
  have hF' : ∀ x ∈ Ioi R, HasDerivAt (fun x => gw a x * deriv v x) (gw a x * g x) x := by
    intro x hx
    have hxR : R ≤ x := le_of_lt hx
    refine ((hasDerivAt_gw a x).mul (hv2 x hxR).hasDerivAt).congr_deriv ?_
    have := heqv x hxR
    simp only [hg]
    linear_combination gw a x * this
  -- integrability of `m g` on `(R, ∞)`
  have hC0 : 0 ≤ C := by
    have h := hvb R le_rfl
    have hp : 0 < R ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    by_contra hneg
    push Not at hneg
    have : C * R ^ (1 / 2 : ℝ) < 0 := mul_neg_of_neg_of_pos hneg hp
    linarith [abs_nonneg (v R)]
  have hCF0 : 0 ≤ CF := le_trans (mul_nonneg (hEf0 R le_rfl) (by linarith)) (hEf R le_rfl)
  set K := (|lam| + L * CF + CF) * C with hK
  have hK0 : 0 ≤ K := by positivity
  have hgb : ∀ x ≥ R, |g x| ≤ K * (1 + x) := by
    intro x hx
    have hx1 : 1 ≤ x := le_trans hR hx
    have hx0 : 0 < x := by linarith
    have hEfx : Ef x ≤ CF := by
      have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ 1 + x) (hEf0 x hx)
      linarith [hEf x hx]
    have hhalf : x ^ (1 / 2 : ℝ) ≤ 1 + x := by
      have : x ^ (1 / 2 : ℝ) ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      rw [Real.rpow_one] at this
      linarith
    have hneg : x ^ (-(3 / 2) : ℝ) ≤ 1 + x := by
      have : x ^ (-(3 / 2) : ℝ) ≤ x ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      rw [Real.rpow_zero] at this
      linarith
    have hv' : |v x| ≤ C * (1 + x) :=
      le_trans (hvb x hx) (mul_le_mul_of_nonneg_left hhalf hC0)
    have hu' : |u x| ≤ C * (1 + x) :=
      le_trans (hub x hx) (mul_le_mul_of_nonneg_left hneg hC0)
    have hcoef : |lam - L * Ef x| ≤ |lam| + L * CF := by
      have h1 : |lam - L * Ef x| ≤ |lam| + |L * Ef x| := abs_sub _ _
      have h2 : |L * Ef x| ≤ L * CF := by
        rw [abs_mul, abs_of_nonneg hL, abs_of_nonneg (hEf0 x hx)]
        exact mul_le_mul_of_nonneg_left hEfx hL
      linarith
    calc |g x| ≤ |(lam - L * Ef x) * v x| + |Ef x * u x| := abs_add_le _ _
      _ = |lam - L * Ef x| * |v x| + Ef x * |u x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hEf0 x hx)]
      _ ≤ (|lam| + L * CF) * (C * (1 + x)) + CF * (C * (1 + x)) :=
          add_le_add (mul_le_mul hcoef hv' (abs_nonneg _) (by positivity))
            (mul_le_mul hEfx hu' (abs_nonneg _) hCF0)
      _ = K * (1 + x) := by rw [hK]; ring
  have hgc : ContinuousOn g (Ici R) := by
    have hvc : ContinuousOn v (Ici R) := fun x hx =>
      (hv1 x hx).continuousAt.continuousWithinAt
    exact ((continuousOn_const.sub (continuousOn_const.mul hEfc)).mul hvc).add (hEfc.mul huc)
  have hint : IntegrableOn (fun x => gw a x * g x) (Ioi R) := by
    have hI : IntegrableOn (fun x : ℝ => (1 + x) ^ (1 : ℝ) * gw a x) (Ioi R) :=
      (integrableOn_poly_gw' zero_le_one ha).mono_set (Ioi_subset_Ioi (by linarith))
    refine Integrable.mono' (hI.const_mul K) ?_ ?_
    · exact ((continuous_gw a).continuousOn.mul (hgc.mono Ioi_subset_Ici_self)).aestronglyMeasurable
        measurableSet_Ioi
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun x hx => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos a x), Real.rpow_one]
      calc gw a x * |g x| ≤ gw a x * (K * (1 + x)) :=
            mul_le_mul_of_nonneg_left (hgb x (le_of_lt hx)) (gw_pos a x).le
        _ = K * ((1 + x) * gw a x) := by ring
  -- the flux has a limit `ℓ`
  have hlim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hF' hint
  set ℓ := limUnder atTop (fun x => gw a x * deriv v x) with hℓ
  -- `gw ≤ 1`
  have hgw1 : ∀ x, gw a x ≤ 1 := fun x => by
    unfold gw
    rw [exp_le_one_iff]
    have : 0 ≤ a * x ^ 2 := by positivity
    linarith
  have hsqrt : ∀ x ≥ R, |v x| ≤ C * √x := fun x hx => by
    rw [Real.sqrt_eq_rpow]
    exact hvb x hx
  -- `ℓ = 0`
  have hℓ0 : ℓ = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · -- `ℓ < 0`: `v' ≤ ℓ/2 < 0` eventually
      have hev := hlim.eventually (gt_mem_nhds (by linarith : ℓ < ℓ / 2))
      obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
      set X := max X₀ R
      refine linear_vs_sqrt (w := fun x => -v x) (w' := fun x => -deriv v x) (X := X)
        (c := -(ℓ / 2)) (C := C) (by positivity) (by linarith) ?_ ?_ ?_
      · intro x hx
        exact (hv1 x (le_trans (le_max_right _ _) hx)).hasDerivAt.neg
      · intro x hx
        have h1 := hX₀ x (le_trans (le_max_left _ _) hx)
        have hg0 := gw_pos a x
        have h2 : gw a x * deriv v x < ℓ / 2 := h1
        have h3 : deriv v x < ℓ / 2 / gw a x := by rw [lt_div_iff₀ hg0]; linarith
        have h4 : ℓ / 2 / gw a x ≤ ℓ / 2 := by
          rw [div_le_iff₀ hg0]
          have := hgw1 x
          nlinarith
        show -(ℓ / 2) ≤ -deriv v x
        linarith
      · intro x hx
        show |-v x| ≤ C * √x
        rw [abs_neg]
        exact hsqrt x (le_trans (le_max_right _ _) hx)
    · -- `ℓ > 0`: `v' ≥ ℓ/2 > 0` eventually
      have hev := hlim.eventually (lt_mem_nhds (by linarith : ℓ / 2 < ℓ))
      obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
      set X := max X₀ R
      refine linear_vs_sqrt (w := v) (w' := deriv v) (X := X) (c := ℓ / 2) (C := C)
        (by positivity) (by linarith) ?_ ?_ ?_
      · intro x hx
        exact (hv1 x (le_trans (le_max_right _ _) hx)).hasDerivAt
      · intro x hx
        have h1 := hX₀ x (le_trans (le_max_left _ _) hx)
        have hg0 := gw_pos a x
        have h2 : ℓ / 2 < gw a x * deriv v x := h1
        have h3 : ℓ / 2 / gw a x < deriv v x := by rw [div_lt_iff₀ hg0]; linarith
        have h4 : ℓ / 2 ≤ ℓ / 2 / gw a x := by
          rw [le_div_iff₀ hg0]
          have := hgw1 x
          nlinarith
        linarith
      · intro x hx
        exact hsqrt x (le_trans (le_max_right _ _) hx)
  rw [hℓ0] at hlim
  exact hlim

end ThermoBlowup
