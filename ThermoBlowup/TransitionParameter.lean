/-
# The actual transition parameter (Corollary `outv4:scale`)

> **Corollary `outv4:scale`.** Let `r₋ = (a - Q₁)/2` and `p_ν = (a + Q_ν)/(2ν)`, with the
> common argument `λ`. Then the constant-drift coefficient is exactly
> `c_tr(λ) := Δ/Q₁ = ((1-ν)/ν) r₋² / (Q₁(p_ν - r₋))`. The identity follows from
> `(Q₁ + Q_ν)(a + Q_ν) = (a + Q₁)((1-ν)a + Q_ν + νQ₁)`. Thus the transition parameter is
> `λ/a²`. For `a ≪ |λ| ≪ a²`, `c_tr ~ (1-ν)λ²/a⁴`; for `|λ| ≫ a²`, `c_tr → (ν^{-1/2} - 1)/2`.
> At the real sequence `z = a^{3/2}`, ... `c_out(a^{3/2}) = (1-ν)/a + O_ν(a^{-3/2})`.

Here (Theorem `outv4:theorem`) `Q_d = (a² + 4dλ)^{1/2}`, `v_{+,d} = (Q_d - a)/(2d)` and
`Δ = v_{+,ν} - v_{+,1}`.

* `transition_identity`, `delta_formula`, `ctr_formula`: the exact identities, including the
  paper's formula `Δ = 8(1-ν)λ²/((Q₁+Q_ν)(a+Q_ν)(a+Q₁))` (`outv4:Delta`). They are proved over
  any field, for any square roots `Q₁² = a² + 4λ`, `Q_ν² = a² + 4νλ` with nonvanishing
  denominators, so they hold for the complex principal roots of the theorem.
* `ctr_scaling`: for real `a > 0`, `λ ≥ 0`, `c_tr = Φ_ν(λ/a²)` with the explicit function
  `Φ_ν(w) = 8(1-ν)w²/(S₁(S₁+S_ν)(1+S_ν)(1+S₁))`, `S_d = √(1 + 4dw)`: the transition parameter
  is `λ/a²`.
* `ctr_small`, `ctr_large`: `Φ_ν(w)/w² → 1 - ν` as `w → 0`, and `Φ_ν(w) → (ν^{-1/2} - 1)/2` as
  `w → +∞` (real `w`).
* `ctr_three_halves`: along `λ = a^{3/2} - a`, `a · c_tr → 1 - ν`.

The complex form of the scaling and of the two limits, and the statement about `c_out` itself
(which uses the numerator and denominator expansions in the proof of `outv4:theorem`), are proved
in `OuterScale.lean` (`ctr_scaling_complex`, `ctrC_small`, `ctrC_large`, `cout_three_halves`).
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real Filter Topology

namespace ThermoBlowup

section Algebra

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- **The identity** `(Q₁ + Q_ν)(a + Q_ν) = (a + Q₁)((1-ν)a + Q_ν + νQ₁)` for any square roots
`Q₁² = a² + 4λ`, `Q_ν² = a² + 4νλ`. -/
theorem transition_identity {a ν lam Q₁ Qν : 𝕜} (h₁ : Q₁ ^ 2 = a ^ 2 + 4 * lam)
    (hν : Qν ^ 2 = a ^ 2 + 4 * ν * lam) :
    (Q₁ + Qν) * (a + Qν) = (a + Q₁) * ((1 - ν) * a + Qν + ν * Q₁) := by
  linear_combination hν - ν * h₁

/-- **`Δ = 8(1-ν)λ²/((Q₁+Q_ν)(a+Q_ν)(a+Q₁))`** (`outv4:Delta`), with
`Δ = (Q_ν - a)/(2ν) - (Q₁ - a)/2`. -/
theorem delta_formula {a ν lam Q₁ Qν : 𝕜} (h₁ : Q₁ ^ 2 = a ^ 2 + 4 * lam)
    (hν : Qν ^ 2 = a ^ 2 + 4 * ν * lam) (hν0 : ν ≠ 0) (h1 : a + Q₁ ≠ 0) (h2 : a + Qν ≠ 0)
    (h3 : Q₁ + Qν ≠ 0) :
    (Qν - a) / (2 * ν) - (Q₁ - a) / 2 =
      8 * (1 - ν) * lam ^ 2 / ((Q₁ + Qν) * (a + Qν) * (a + Q₁)) := by
  field_simp
  linear_combination (4 * ν * lam - ν * (a + Qν) * (Q₁ + Qν)) * h₁ +
    ((a + Q₁) * (Q₁ + Qν) - 4 * ν * lam) * hν

/-- **`c_tr = Δ/Q₁ = ((1-ν)/ν) r₋²/(Q₁(p_ν - r₋))`** with `r₋ = (a - Q₁)/2`,
`p_ν = (a + Q_ν)/(2ν)`. -/
theorem ctr_formula {a ν lam Q₁ Qν : 𝕜} (h₁ : Q₁ ^ 2 = a ^ 2 + 4 * lam)
    (hν : Qν ^ 2 = a ^ 2 + 4 * ν * lam) (hν0 : ν ≠ 0) (h1 : a + Q₁ ≠ 0) (h2 : a + Qν ≠ 0)
    (h3 : Q₁ + Qν ≠ 0) (hQ : Q₁ ≠ 0) :
    ((Qν - a) / (2 * ν) - (Q₁ - a) / 2) / Q₁ =
      (1 - ν) / ν * ((a - Q₁) / 2) ^ 2 / (Q₁ * ((a + Qν) / (2 * ν) - (a - Q₁) / 2)) := by
  -- the factor `(1-ν)a + Q_ν + νQ₁` does not vanish, by the identity
  have h4 : a + Qν - ν * (a - Q₁) ≠ 0 := by
    intro h
    have hid := transition_identity h₁ hν
    have : (Q₁ + Qν) * (a + Qν) = 0 := by
      rw [hid, show (1 - ν) * a + Qν + ν * Q₁ = a + Qν - ν * (a - Q₁) by ring, h, mul_zero]
    rcases mul_eq_zero.mp this with h' | h'
    · exact h3 h'
    · exact h2 h'
  have h5 : (a + Qν) / (2 * ν) - (a - Q₁) / 2 = (a + Qν - ν * (a - Q₁)) / (2 * ν) := by
    field_simp
  rw [delta_formula h₁ hν hν0 h1 h2 h3, h5]
  field_simp
  linear_combination (-((1 - ν) * (a + Qν - ν * (a - Q₁)) * (8 * lam + (Q₁ ^ 2 - a ^ 2 - 4 * lam)) -
    ν * (1 - ν) * (a - Q₁) ^ 2 * (a + Q₁))) * h₁ - ((1 - ν) * (a - Q₁) ^ 2 * (a + Q₁)) * hν

end Algebra

/-! ### The scale-free coefficient -/

/-- `Φ_ν(w) = 8(1-ν)w²/(S₁(S₁+S_ν)(1+S_ν)(1+S₁))`, `S_d = √(1 + 4dw)`. -/
noncomputable def ctrScaled (ν w : ℝ) : ℝ :=
  8 * (1 - ν) * w ^ 2 / (√(1 + 4 * w) * (√(1 + 4 * w) + √(1 + 4 * ν * w)) *
    (1 + √(1 + 4 * ν * w)) * (1 + √(1 + 4 * w)))

/-- **The transition parameter is `λ/a²`**: for real `a > 0`, `λ ≥ 0` and `ν ∈ (0, 1]`, with
`Q_d = √(a² + 4dλ)`, `Δ/Q₁ = Φ_ν(λ/a²)`. -/
theorem ctr_scaling {a ν lam : ℝ} (ha : 0 < a) (hν0 : 0 < ν) (hlam : 0 ≤ lam) :
    ((√(a ^ 2 + 4 * ν * lam) - a) / (2 * ν) - (√(a ^ 2 + 4 * lam) - a) / 2) /
        √(a ^ 2 + 4 * lam) = ctrScaled ν (lam / a ^ 2) := by
  have ha2 : 0 < a ^ 2 := by positivity
  have hw0 : 0 ≤ lam / a ^ 2 := by positivity
  have hS : ∀ d : ℝ, √(a ^ 2 + 4 * d * lam) = a * √(1 + 4 * d * (lam / a ^ 2)) := by
    intro d
    have e : a ^ 2 + 4 * d * lam = a ^ 2 * (1 + 4 * d * (lam / a ^ 2)) := by field_simp
    rw [e, sqrt_mul ha2.le, sqrt_sq ha.le]
  have h1' : √(a ^ 2 + 4 * lam) = a * √(1 + 4 * (lam / a ^ 2)) := by
    have := hS 1
    simp only [mul_one] at this
    exact this
  have hν' := hS ν
  have hr1 : 0 ≤ 1 + 4 * (lam / a ^ 2) := by linarith
  have hνw : 0 ≤ ν * (lam / a ^ 2) := by positivity
  have hrν : 0 ≤ 1 + 4 * ν * (lam / a ^ 2) := by nlinarith
  set S₁ := √(1 + 4 * (lam / a ^ 2)) with hS₁
  set Sν := √(1 + 4 * ν * (lam / a ^ 2)) with hSν
  have hS₁0 : 0 < S₁ := sqrt_pos.mpr (by linarith)
  have hSν0 : 0 < Sν := sqrt_pos.mpr (by nlinarith)
  have hQ1 : (a * S₁) ^ 2 = a ^ 2 + 4 * lam := by
    rw [mul_pow, hS₁, sq_sqrt hr1]; field_simp
  have hQν : (a * Sν) ^ 2 = a ^ 2 + 4 * ν * lam := by
    rw [mul_pow, hSν, sq_sqrt hrν]; field_simp
  rw [h1', hν', delta_formula hQ1 hQν hν0.ne' (by positivity) (by positivity) (by positivity)]
  unfold ctrScaled
  rw [← hS₁, ← hSν]
  field_simp

/-- **`c_tr ~ (1-ν)λ²/a⁴` for `λ/a² → 0`**: `Φ_ν(w)/w² → 1 - ν` as `w → 0`, `w ≠ 0`. -/
theorem ctr_small (ν : ℝ) :
    Tendsto (fun w => ctrScaled ν w / w ^ 2) (𝓝[≠] 0) (𝓝 (1 - ν)) := by
  set D : ℝ → ℝ := fun w => √(1 + 4 * w) * (√(1 + 4 * w) + √(1 + 4 * ν * w)) *
    (1 + √(1 + 4 * ν * w)) * (1 + √(1 + 4 * w)) with hD
  have hDc : Continuous D := by simp only [hD]; fun_prop
  have hD0 : D 0 = 8 := by simp only [hD]; norm_num
  have hlim : Tendsto (fun w => 8 * (1 - ν) / D w) (𝓝 0) (𝓝 (8 * (1 - ν) / D 0)) :=
    tendsto_const_nhds.div (hDc.tendsto 0) (by rw [hD0]; norm_num)
  rw [hD0, show 8 * (1 - ν) / 8 = 1 - ν by ring] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw0 : w ≠ 0 := hw
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
  have e : ctrScaled ν w = w ^ 2 * (8 * (1 - ν) / D w) := by
    simp only [ctrScaled, hD]; ring
  rw [e, mul_div_cancel_left₀ _ hw2]

/-- **`c_tr → (ν^{-1/2} - 1)/2` for `λ/a² → ∞`**: `Φ_ν(w) → (1/√ν - 1)/2` as `w → +∞`. -/
theorem ctr_large {ν : ℝ} (hν0 : 0 < ν) :
    Tendsto (ctrScaled ν) atTop (𝓝 ((1 / √ν - 1) / 2)) := by
  set G : ℝ → ℝ := fun t => √(t + 4) * (√(t + 4) + √(t + 4 * ν)) * (√t + √(t + 4 * ν)) *
    (√t + √(t + 4)) with hG
  have hGc : Continuous G := by simp only [hG]; fun_prop
  have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have h4ν : √(4 * ν) = 2 * √ν := by rw [sqrt_mul (by norm_num), h4]
  have hG0 : G 0 = 16 * √ν * (1 + √ν) := by
    simp only [hG, zero_add, sqrt_zero]
    rw [h4, h4ν]; ring
  have hsν : 0 < √ν := sqrt_pos.mpr hν0
  have hG0pos : G 0 ≠ 0 := by rw [hG0]; positivity
  have hlim : Tendsto (fun w : ℝ => 8 * (1 - ν) / G w⁻¹) atTop (𝓝 (8 * (1 - ν) / G 0)) :=
    tendsto_const_nhds.div ((hGc.tendsto 0).comp tendsto_inv_atTop_zero) hG0pos
  have hval : 8 * (1 - ν) / G 0 = (1 / √ν - 1) / 2 := by
    rw [hG0]
    set r := √ν with hr
    have hr2 : r ^ 2 = ν := sq_sqrt hν0.le
    rw [← hr2]
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with w hw
  have hsw : 0 < √w := sqrt_pos.mpr hw
  have hA : √(1 + 4 * w) = √w * √(w⁻¹ + 4) := by
    rw [← sqrt_mul hw.le]; congr 1; field_simp
  have hB : √(1 + 4 * ν * w) = √w * √(w⁻¹ + 4 * ν) := by
    rw [← sqrt_mul hw.le]; congr 1; field_simp
  have hC : √w * √w⁻¹ = 1 := by rw [← sqrt_mul hw.le, mul_inv_cancel₀ hw.ne', sqrt_one]
  have hD1 : ∀ X : ℝ, 1 + √w * X = √w * (√w⁻¹ + X) := fun X => by rw [mul_add, hC]
  have hr4 : √w ^ 4 = w ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt hw.le]
  have hden : √(1 + 4 * w) * (√(1 + 4 * w) + √(1 + 4 * ν * w)) * (1 + √(1 + 4 * ν * w)) *
      (1 + √(1 + 4 * w)) = w ^ 2 * G w⁻¹ := by
    rw [hA, hB, hD1, hD1, ← hr4]
    simp only [hG]
    ring
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw.ne'
  unfold ctrScaled
  rw [hden, show 8 * (1 - ν) * w ^ 2 = w ^ 2 * (8 * (1 - ν)) by ring, mul_div_mul_left _ _ hw2]

/-- **Along the real sequence `z = a^{3/2}`** (`λ = a^{3/2} - a`): `a · Φ_ν(λ/a²) → 1 - ν`,
i.e. `c_tr = (1-ν)/a + o(1/a)`. -/
theorem ctr_three_halves (ν : ℝ) :
    Tendsto (fun a : ℝ => a * ctrScaled ν ((a * √a - a) / a ^ 2)) atTop (𝓝 (1 - ν)) := by
  set w : ℝ → ℝ := fun a => (a * √a - a) / a ^ 2 with hw
  have hw_eq : ∀ a : ℝ, 0 < a → w a = (√a)⁻¹ - a⁻¹ := by
    intro a ha
    have hs : 0 < √a := sqrt_pos.mpr ha
    have hsa : √a * √a = a := mul_self_sqrt ha.le
    simp only [hw]
    field_simp
    nlinarith [hsa]
  have hsqrt : Tendsto (fun a : ℝ => (√a)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop
  have hw0lim : Tendsto w atTop (𝓝 0) := by
    have := hsqrt.sub tendsto_inv_atTop_zero
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with a ha
    rw [hw_eq a ha]
  have hwne : ∀ᶠ a in atTop, w a ∈ ({0} : Set ℝ)ᶜ := by
    filter_upwards [eventually_gt_atTop 1] with a ha
    have ha0 : 0 < a := by linarith
    rw [Set.mem_compl_singleton_iff, hw_eq a ha0]
    have h1 : 1 < √a := by
      rw [show (1 : ℝ) = √1 by simp]; exact sqrt_lt_sqrt zero_le_one ha
    have h2 : (√a)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    have h3 : a⁻¹ < (√a)⁻¹ := by
      have hsa : √a < a := by
        have := mul_self_sqrt ha0.le
        nlinarith
      exact inv_strictAnti₀ (sqrt_pos.mpr ha0) hsa
    linarith
  have hwlim : Tendsto w atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨hw0lim, hwne⟩
  have hsmall := (ctr_small ν).comp hwlim
  have haw : Tendsto (fun a : ℝ => a * w a ^ 2) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hsqrt
    have h2 := h.pow 2
    rw [sub_zero, one_pow] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with a ha
    have hs : 0 < √a := sqrt_pos.mpr ha
    have hsa : √a ^ 2 = a := sq_sqrt ha.le
    rw [hw_eq a ha]
    field_simp
    nlinarith [hsa]
  have hprod := haw.mul hsmall
  rw [one_mul] at hprod
  have hfin : Tendsto (fun a => a * ctrScaled ν (w a)) atTop (𝓝 (1 - ν)) := by
    refine hprod.congr' ?_
    filter_upwards [hwne] with a ha
    have hw0 : w a ≠ 0 := ha
    have hw2 : w a ^ 2 ≠ 0 := pow_ne_zero 2 hw0
    simp only [Function.comp]
    field_simp
  exact hfin

end ThermoBlowup
