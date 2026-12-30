/-
# The regional premises, III: the reaction on the middle interval

Step 4 of the proof of Proposition `inputv3:all-premises`:

> On `[-Z, Z]`, the nonlinear and variational estimates imply `|f - F₀| ≤ Cε_cZW`,
> `|d - 2 log λ| ≤ Cε_c` ... `|qf - q₀F₀| ≤ Cε_cZJ` ... An exact differentiation gives
> `∂_r(qf - q₀F₀) = (qf - q₀F₀)ζ₀ + qfΥ + [q(1 - f) - q₀(1 - F₀)]Φ₀ + q(1 - f)Ψ` ...
> `|∂_r(qf - q₀F₀)| ≤ Cε_cZ⁴(1 + |η|)J`.

Here `q = ½e^{d-f}`, `q₀ = ½λ²e^{-F₀}`, so `q₀F₀ = λ²ϑ''(λ(η - s))`. The pointwise ratio estimate
is `reaction_ratio`, the phase shift of the zone solution `f(η) = ϑ(λ(η + Δ - s))` is converted by
`theta_shift_bounds`, and the exact differentiation with the paper's four terms is
`reaction_deriv_bound`. All bounds are in terms of `q₀F₀`, which `J ≤ 4ϑ''` (`J_le_th2`) makes
equivalent to the paper's majorant `J`.
-/
import ThermoBlowup.InputProfile

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- `|e^D - 1| ≤ 3|D|` for `|D| ≤ 1`. -/
lemma abs_exp_sub_one_le_three {D : ℝ} (hD : |D| ≤ 1) : |exp D - 1| ≤ 3 * |D| := by
  have h1 := Real.abs_exp_sub_one_le (x := D) (by linarith [abs_nonneg D] : |D| ≤ 1)
  linarith [abs_nonneg D]

/-- **The reaction ratio**: if `|d - 2 log λ| ≤ D₁`, `|f - F₀| ≤ δ`, `|log f - log F₀| ≤ δ` and
`D₁ + 2δ ≤ 1`, then `|½e^{d-f}f - ½λ²e^{-F₀}F₀| ≤ 3(D₁ + 2δ)·½λ²e^{-F₀}F₀`. -/
lemma reaction_ratio {d f F₀ lam D₁ δ : ℝ} (hlam : 0 < lam) (hF₀ : 0 < F₀) (hf : 0 < f)
    (hd : |d - 2 * log lam| ≤ D₁) (hdiff : |f - F₀| ≤ δ) (hlog : |log f - log F₀| ≤ δ)
    (hsmall : D₁ + 2 * δ ≤ 1) :
    |exp (d - f) * f / 2 - lam ^ 2 * (F₀ * exp (-F₀) / 2)| ≤
      3 * (D₁ + 2 * δ) * (lam ^ 2 * (F₀ * exp (-F₀) / 2)) := by
  set D := (d - 2 * log lam) - (f - F₀) + (log f - log F₀) with hD
  have hDb : |D| ≤ D₁ + 2 * δ := by
    have h1 := abs_add_le ((d - 2 * log lam) - (f - F₀)) (log f - log F₀)
    have h2 := abs_sub (d - 2 * log lam) (f - F₀)
    rw [hD]; linarith
  have e : exp (d - f) * f / 2 = lam ^ 2 * (F₀ * exp (-F₀) / 2) * exp D := by
    have h2log : exp (2 * log lam) = lam ^ 2 := by
      rw [show (2 : ℝ) * log lam = log (lam ^ 2) by rw [log_pow]; push_cast; ring,
        exp_log (by positivity)]
    rw [hD]
    simp only [exp_add, exp_sub, exp_neg, exp_log hf, exp_log hF₀, h2log]
    field_simp
  rw [e]
  have h3 := abs_exp_sub_one_le_three (hDb.trans hsmall)
  have hpos : 0 ≤ lam ^ 2 * (F₀ * exp (-F₀) / 2) := by positivity
  have e2 : lam ^ 2 * (F₀ * exp (-F₀) / 2) * exp D - lam ^ 2 * (F₀ * exp (-F₀) / 2) =
      lam ^ 2 * (F₀ * exp (-F₀) / 2) * (exp D - 1) := by ring
  rw [e2, abs_mul, abs_of_nonneg hpos, mul_comm]
  exact mul_le_mul_of_nonneg_right (h3.trans (by linarith)) hpos

/-- **The phase shift**: for `|δ| ≤ 1`, `|ϑ(t + δ) - ϑ(t)| ≤ 3|δ|w(t)` and
`|log ϑ(t + δ) - log ϑ(t)| ≤ |δ|`. -/
lemma theta_shift_bounds (t δ : ℝ) (hδ : |δ| ≤ 1) :
    |innerTheta (t + δ) - innerTheta t| ≤ 3 * |δ| * thw t ∧
      |log (innerTheta (t + δ)) - log (innerTheta t)| ≤ |δ| := by
  constructor
  · have h := innerTheta_shift t δ
    have h1 : exp |δ| ≤ 3 := by
      have := Real.exp_one_lt_d9
      have : exp |δ| ≤ exp 1 := exp_le_exp.mpr hδ
      linarith
    have h2 : |δ| * exp |δ| * thw t ≤ |δ| * 3 * thw t := by
      apply mul_le_mul_of_nonneg_right _ (thw_pos t).le
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    linarith
  · -- `(log ϑ)' = -w/ϑ ∈ [-1, 0]`
    have hd : ∀ x, HasDerivAt (fun x => log (innerTheta x)) (-thw x / innerTheta x) x :=
      fun x => (hasDerivAt_innerTheta' x).log (innerTheta_pos x).ne'
    have hb : ∀ x, |-thw x / innerTheta x| ≤ 1 := by
      intro x
      rw [abs_div, abs_neg, abs_of_pos (thw_pos x), abs_of_pos (innerTheta_pos x),
        div_le_one (innerTheta_pos x)]
      exact thw_le_theta x
    rcases le_total 0 δ with h0 | h0
    · have h := abs_sub_le_of_hasDerivAt (by linarith : t ≤ t + δ) (fun x _ => hd x)
        (fun x _ => hb x)
      rw [abs_of_nonneg h0]
      calc _ ≤ 1 * (t + δ - t) := h
        _ = δ := by ring
    · have h := abs_sub_le_of_hasDerivAt (by linarith : t + δ ≤ t) (fun x _ => hd x)
        (fun x _ => hb x)
      rw [abs_sub_comm, abs_of_nonpos h0]
      calc _ ≤ 1 * (t - (t + δ)) := h
        _ = -δ := by ring

/-- `ϑ''(t) = ϑ(t)e^{-ϑ(t)}/2`, written as in `reaction_ratio`. -/
lemma th2_eq (t : ℝ) : th2 t = innerTheta t * exp (-innerTheta t) / 2 := rfl

/-- **The reaction error, pointwise.** For a zone solution `f(η) = ϑ(λ(η + Δ - s))` with
`|d - 2 log λ| ≤ D₁` and `|λΔ| ≤ δ`, `D₁ + 2δ ≤ 1`, `δ ≤ 1`:
`|½e^{d-f}f - λ²ϑ''(λ(η - s))| ≤ 3(D₁ + 6δ)λ²ϑ''(λ(η - s))`. -/
lemma reaction_error_le {d lam s η Δ D₁ δ : ℝ} (hlam : 0 < lam)
    (hd : |d - 2 * log lam| ≤ D₁) (hΔ : |lam * Δ| ≤ δ) (hsmall : D₁ + 6 * δ ≤ 1) (hδ1 : δ ≤ 1) :
    |exp (d - innerTheta (lam * (η + Δ - s))) * innerTheta (lam * (η + Δ - s)) / 2 -
        lam ^ 2 * th2 (lam * (η - s))| ≤ 3 * (D₁ + 6 * δ) * (lam ^ 2 * th2 (lam * (η - s))) := by
  have e : lam * (η + Δ - s) = lam * (η - s) + lam * Δ := by ring
  obtain ⟨h1, h2⟩ := theta_shift_bounds (lam * (η - s)) (lam * Δ) (hΔ.trans hδ1)
  have hw := thw_le_one (lam * (η - s))
  have h3 : |innerTheta (lam * (η - s) + lam * Δ) - innerTheta (lam * (η - s))| ≤ 3 * δ := by
    have : 3 * |lam * Δ| * thw (lam * (η - s)) ≤ 3 * δ * 1 :=
      mul_le_mul (by linarith) hw (thw_pos _).le (by linarith [abs_nonneg (lam * Δ)])
    linarith
  have h4 : |log (innerTheta (lam * (η - s) + lam * Δ)) - log (innerTheta (lam * (η - s)))| ≤ 3 * δ := by
    linarith [abs_nonneg (lam * Δ)]
  rw [e, th2_eq]
  have := reaction_ratio (D₁ := D₁) (δ := 3 * δ) hlam (innerTheta_pos _) (innerTheta_pos _) hd h3 h4
    (by linarith)
  have e2 : 3 * (D₁ + 2 * (3 * δ)) = 3 * (D₁ + 6 * δ) := by ring
  rw [e2] at this
  exact this

/-! ### The exact differentiation -/

/-- The derivative of `g = ½e^{d-f}f - λ²ϑ''(λ(η - s))` along a curve:
`g' = qfΘ + q(1 - f)Φ - (q₀F₀ζ₀ + q₀(1 - F₀)Φ₀)` with `q = ½e^{d-f}`, `q₀ = ½λ²e^{-F₀}`,
`ζ₀ = 2λ'/λ`, `Φ₀ = -w(t)t'`, `t = λ(η - s)`. -/
lemma hasDerivAt_reaction_gap {f d : ℝ → ℝ} {lam s : ℝ → ℝ} {η r₀ Φ Θ lam' s' : ℝ}
    (hf : HasDerivAt f Φ r₀) (hd : HasDerivAt d Θ r₀) (hl : HasDerivAt lam lam' r₀)
    (hs : HasDerivAt s s' r₀) (hl0 : lam r₀ ≠ 0) :
    HasDerivAt (fun r => exp (d r - f r) * f r / 2 - lam r ^ 2 * th2 (lam r * (η - s r)))
      (exp (d r₀ - f r₀) / 2 * f r₀ * Θ + exp (d r₀ - f r₀) / 2 * (1 - f r₀) * Φ -
        (lam r₀ ^ 2 * exp (-innerTheta (lam r₀ * (η - s r₀))) / 2 * innerTheta (lam r₀ * (η - s r₀)) *
            (2 * lam' / lam r₀) +
          lam r₀ ^ 2 * exp (-innerTheta (lam r₀ * (η - s r₀))) / 2 *
            (1 - innerTheta (lam r₀ * (η - s r₀))) *
            (-thw (lam r₀ * (η - s r₀)) * (lam' * (η - s r₀) - lam r₀ * s')))) r₀ := by
  have ht : HasDerivAt (fun r => lam r * (η - s r)) (lam' * (η - s r₀) - lam r₀ * s') r₀ := by
    have := hl.mul (hs.const_sub η)
    refine this.congr_deriv ?_; ring
  have h2 := (hasDerivAt_th2 (lam r₀ * (η - s r₀))).comp r₀ ht
  have h1 := (((hd.fun_sub hf).exp).fun_mul hf).div_const 2
  have h3 := (hl.fun_pow 2).fun_mul h2
  refine (h1.fun_sub h3).congr_deriv ?_
  simp only [Function.comp]
  unfold th2
  field_simp
  ring

/-- **The derivative bound, abstract form** (the paper's four terms). -/
lemma reaction_deriv_bound {q q₀ f F₀ W Θ Φ ζ₀ Φ₀ ρ ρ' δ B₁ B₂ B₃ B₄ : ℝ} (hq₀ : 0 ≤ q₀)
    (hF₀ : 0 < F₀) (hW0 : 0 ≤ W) (hJ : q₀ * (1 + F₀) * W ≤ 2 * (q₀ * F₀))
    (hqf : |q * f - q₀ * F₀| ≤ ρ * (q₀ * F₀)) (hq : |q - q₀| ≤ ρ' * q₀) (hfd : |f - F₀| ≤ δ)
    (hf1 : f ≤ F₀ + 1) (hf0 : 0 < f) (hρ1 : ρ ≤ 1) (hρ'1 : ρ' ≤ 1) (hρ' : 0 ≤ ρ') (hδ : 0 ≤ δ)
    (hB₁ : |Θ - ζ₀| ≤ B₁) (hB₂ : |Φ - Φ₀| ≤ B₂ * W) (hB₃ : |Φ₀| ≤ B₃ * W) (hB₄ : |ζ₀| ≤ B₄)
    (hB₂0 : 0 ≤ B₂) (hB₃0 : 0 ≤ B₃) :
    |q * f * Θ + q * (1 - f) * Φ - (q₀ * F₀ * ζ₀ + q₀ * (1 - F₀) * Φ₀)| ≤
      q₀ * F₀ * (ρ * B₄ + 2 * B₁ + 4 * (ρ' + δ) * B₃ + 8 * B₂) := by
  have hqF : 0 ≤ q₀ * F₀ := mul_nonneg hq₀ hF₀.le
  have e : q * f * Θ + q * (1 - f) * Φ - (q₀ * F₀ * ζ₀ + q₀ * (1 - F₀) * Φ₀) =
      (q * f - q₀ * F₀) * ζ₀ + q * f * (Θ - ζ₀) + (q * (1 - f) - q₀ * (1 - F₀)) * Φ₀ +
        q * (1 - f) * (Φ - Φ₀) := by ring
  rw [e]
  have hq0 : 0 ≤ q := by
    have := (abs_le.mp hq).1; nlinarith
  have hqle : q ≤ 2 * q₀ := by have := (abs_le.mp hq).2; nlinarith
  have hqf0 : 0 ≤ q * f := mul_nonneg hq0 hf0.le
  have hqfle : q * f ≤ 2 * (q₀ * F₀) := by have := (abs_le.mp hqf).2; nlinarith
  -- term 1
  have t1 : |(q * f - q₀ * F₀) * ζ₀| ≤ ρ * (q₀ * F₀) * B₄ := by
    rw [abs_mul]; exact mul_le_mul hqf hB₄ (abs_nonneg _) (by
      have := abs_nonneg (q * f - q₀ * F₀); linarith)
  -- term 2
  have t2 : |q * f * (Θ - ζ₀)| ≤ 2 * (q₀ * F₀) * B₁ := by
    rw [abs_mul, abs_of_nonneg hqf0]
    exact mul_le_mul hqfle hB₁ (abs_nonneg _) (by positivity)
  -- term 3
  have h1f : |1 - f| ≤ 2 * (1 + F₀) := by rw [abs_le]; constructor <;> linarith
  have t3a : |q * (1 - f) - q₀ * (1 - F₀)| ≤ (2 * ρ' + δ) * (q₀ * (1 + F₀)) := by
    have e3 : q * (1 - f) - q₀ * (1 - F₀) = (q - q₀) * (1 - f) - q₀ * (f - F₀) := by ring
    rw [e3]
    have h1 := abs_sub ((q - q₀) * (1 - f)) (q₀ * (f - F₀))
    have h2 : |(q - q₀) * (1 - f)| ≤ ρ' * q₀ * (2 * (1 + F₀)) := by
      rw [abs_mul]; exact mul_le_mul hq h1f (abs_nonneg _) (by positivity)
    have h3 : |q₀ * (f - F₀)| ≤ q₀ * δ := by
      rw [abs_mul, abs_of_nonneg hq₀]; exact mul_le_mul_of_nonneg_left hfd hq₀
    have h4 : q₀ * δ ≤ δ * (q₀ * (1 + F₀)) := by nlinarith
    nlinarith
  have t3 : |(q * (1 - f) - q₀ * (1 - F₀)) * Φ₀| ≤ 4 * (ρ' + δ) * (q₀ * F₀) * B₃ := by
    rw [abs_mul]
    have h1 := mul_le_mul t3a hB₃ (abs_nonneg _) (by positivity)
    have h2 : (2 * ρ' + δ) * (q₀ * (1 + F₀)) * (B₃ * W) =
        (2 * ρ' + δ) * B₃ * (q₀ * (1 + F₀) * W) := by ring
    have h3 : (2 * ρ' + δ) * B₃ * (q₀ * (1 + F₀) * W) ≤ (2 * ρ' + δ) * B₃ * (2 * (q₀ * F₀)) :=
      mul_le_mul_of_nonneg_left hJ (by positivity)
    have h4 : (2 * ρ' + δ) * B₃ * (2 * (q₀ * F₀)) ≤ 4 * (ρ' + δ) * (q₀ * F₀) * B₃ := by
      have : 0 ≤ B₃ * (q₀ * F₀) := mul_nonneg hB₃0 hqF
      nlinarith
    linarith
  -- term 4
  have t4 : |q * (1 - f) * (Φ - Φ₀)| ≤ 8 * (q₀ * F₀) * B₂ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hq0]
    have h1 : q * |1 - f| ≤ 2 * q₀ * (2 * (1 + F₀)) :=
      mul_le_mul hqle h1f (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hB₂ (abs_nonneg _) (by positivity)
    have h3 : 2 * q₀ * (2 * (1 + F₀)) * (B₂ * W) = 4 * B₂ * (q₀ * (1 + F₀) * W) := by ring
    have h4 : 4 * B₂ * (q₀ * (1 + F₀) * W) ≤ 4 * B₂ * (2 * (q₀ * F₀)) :=
      mul_le_mul_of_nonneg_left hJ (by positivity)
    linarith
  have s1 := abs_add_le ((q * f - q₀ * F₀) * ζ₀ + q * f * (Θ - ζ₀) +
    (q * (1 - f) - q₀ * (1 - F₀)) * Φ₀) (q * (1 - f) * (Φ - Φ₀))
  have s2 := abs_add_le ((q * f - q₀ * F₀) * ζ₀ + q * f * (Θ - ζ₀))
    ((q * (1 - f) - q₀ * (1 - F₀)) * Φ₀)
  have s3 := abs_add_le ((q * f - q₀ * F₀) * ζ₀) (q * f * (Θ - ζ₀))
  have e2 : q₀ * F₀ * (ρ * B₄ + 2 * B₁ + 4 * (ρ' + δ) * B₃ + 8 * B₂) =
      ρ * (q₀ * F₀) * B₄ + 2 * (q₀ * F₀) * B₁ + 4 * (ρ' + δ) * (q₀ * F₀) * B₃ +
        8 * (q₀ * F₀) * B₂ := by ring
  rw [e2]
  linarith

/-- **The reaction gap derivative for a shifted profile** (Step 4 of `inputv3:all-premises`):
the zone solution `f = ϑ(λ(η + Δ - s))` with `|d - 2 log λ| ≤ D₁`, `|λΔ| ≤ δ`, and derivatives
`Φ`, `Θ` with `|Θ - 2λ'/λ| ≤ B₁`, `|Φ - Φ₀| ≤ B₂w`, `|Φ₀| ≤ B₃w`, `|2λ'/λ| ≤ B₄`, give
`|g'| ≤ λ²ϑ''(t)(3(D₁ + 6δ)B₄ + 2B₁ + 4(3D₁ + 12δ)B₃ + 8B₂)`. -/
lemma zone_gap_pointwise {lam s η Δ d Φ Θ lam' s' D₁ δ B₁ B₂ B₃ B₄ : ℝ}
    (hlam : |lam - 1| ≤ 1 / 10) (hd : |d - 2 * log lam| ≤ D₁) (hΔ : |lam * Δ| ≤ δ)
    (hsmall : D₁ + 6 * δ ≤ 1 / 3) (hD₁ : 0 ≤ D₁)
    (hB₁ : |Θ - 2 * lam' / lam| ≤ B₁)
    (hB₂ : |Φ - zPhi0 lam s lam' s' η| ≤ B₂ * thw (lam * (η - s)))
    (hB₃ : |zPhi0 lam s lam' s' η| ≤ B₃ * thw (lam * (η - s))) (hB₄ : |2 * lam' / lam| ≤ B₄)
    (hB₂0 : 0 ≤ B₂) (hB₃0 : 0 ≤ B₃) :
    |exp (d - innerTheta (lam * (η + Δ - s))) / 2 * innerTheta (lam * (η + Δ - s)) * Θ +
        exp (d - innerTheta (lam * (η + Δ - s))) / 2 * (1 - innerTheta (lam * (η + Δ - s))) * Φ -
        (lam ^ 2 * exp (-innerTheta (lam * (η - s))) / 2 * innerTheta (lam * (η - s)) *
            (2 * lam' / lam) +
          lam ^ 2 * exp (-innerTheta (lam * (η - s))) / 2 * (1 - innerTheta (lam * (η - s))) *
            (-thw (lam * (η - s)) * (lam' * (η - s) - lam * s')))| ≤
      lam ^ 2 * th2 (lam * (η - s)) *
        (3 * (D₁ + 6 * δ) * B₄ + 2 * B₁ + 4 * (3 * D₁ + 12 * δ) * B₃ + 8 * B₂) := by
  have hl := abs_le.mp hlam
  have hl0 : 0 < lam := by linarith
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hΔ
  set t := lam * (η - s) with htdef
  set F₀ := innerTheta t with hF₀
  set f := innerTheta (lam * (η + Δ - s)) with hfdef
  have e : lam * (η + Δ - s) = t + lam * Δ := by rw [htdef]; ring
  obtain ⟨hsh1, hsh2⟩ := theta_shift_bounds t (lam * Δ) (hΔ.trans (by linarith))
  rw [← e] at hsh1 hsh2
  have hW := thw_le_one t
  have hW0 := (thw_pos t).le
  have hF0 : 0 < F₀ := innerTheta_pos t
  have hf0 : 0 < f := innerTheta_pos _
  have hfd : |f - F₀| ≤ 3 * δ := by
    have : 3 * |lam * Δ| * thw t ≤ 3 * δ * 1 :=
      mul_le_mul (by linarith) hW hW0 (by linarith)
    linarith
  set q₀ := lam ^ 2 * exp (-F₀) / 2 with hq₀
  set q := exp (d - f) / 2 with hq
  have hq₀0 : 0 ≤ q₀ := by positivity
  -- `|qf - q₀F₀| ≤ 3(D₁ + 6δ)q₀F₀`
  have hqf : |q * f - q₀ * F₀| ≤ 3 * (D₁ + 6 * δ) * (q₀ * F₀) := by
    have h := reaction_error_le (η := η) (s := s) hl0 hd hΔ (by linarith) (by linarith)
    have e1 : q * f = exp (d - f) * f / 2 := by rw [hq]; ring
    have e2 : q₀ * F₀ = lam ^ 2 * th2 t := by rw [hq₀, th2_eq]; ring
    rw [e1, e2]; exact h
  -- `|q - q₀| ≤ 3(D₁ + 3δ)q₀`
  have hqq : |q - q₀| ≤ 3 * (D₁ + 3 * δ) * q₀ := by
    have h2log : exp (2 * log lam) = lam ^ 2 := by
      rw [show (2 : ℝ) * log lam = log (lam ^ 2) by rw [log_pow]; push_cast; ring,
        exp_log (by positivity)]
    have e1 : q = q₀ * exp ((d - 2 * log lam) - (f - F₀)) := by
      rw [hq, hq₀]
      simp only [exp_sub, exp_neg, h2log]
      field_simp
    have hD : |(d - 2 * log lam) - (f - F₀)| ≤ D₁ + 3 * δ := by
      have := abs_sub (d - 2 * log lam) (f - F₀); linarith
    have h3 := abs_exp_sub_one_le_three (hD.trans (by linarith))
    rw [e1, show q₀ * exp ((d - 2 * log lam) - (f - F₀)) - q₀ =
      q₀ * (exp ((d - 2 * log lam) - (f - F₀)) - 1) by ring, abs_mul, abs_of_nonneg hq₀0]
    have := mul_le_mul_of_nonneg_left (h3.trans (by linarith : 3 * |(d - 2 * log lam) - (f - F₀)| ≤
      3 * (D₁ + 3 * δ))) hq₀0
    linarith
  have hJ : q₀ * (1 + F₀) * thw t ≤ 2 * (q₀ * F₀) := by
    have h := J_le_th2 t
    rw [th2_eq] at h
    have e1 : q₀ * (1 + F₀) * thw t = lam ^ 2 / 2 * ((1 + F₀) * exp (-F₀) * thw t) := by
      rw [hq₀]; ring
    have e2 : 2 * (q₀ * F₀) = lam ^ 2 / 2 * (4 * (F₀ * exp (-F₀) / 2)) := by rw [hq₀]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hf1 : f ≤ F₀ + 1 := by have := (abs_le.mp hfd).2; linarith
  have hB₃' : |-thw t * (lam' * (η - s) - lam * s')| ≤ B₃ * thw t := hB₃
  have hmain := reaction_deriv_bound (q := q) (Θ := Θ) (Φ := Φ) (ζ₀ := 2 * lam' / lam)
    (Φ₀ := -thw t * (lam' * (η - s) - lam * s')) hq₀0 hF0 hW0 hJ hqf hqq hfd hf1 hf0
    (by linarith) (by linarith) (by linarith) (by linarith) hB₁ hB₂ hB₃' hB₄ hB₂0 hB₃0
  have e3 : q₀ * F₀ = lam ^ 2 * th2 t := by rw [hq₀, th2_eq]; ring
  have e4 : 4 * (3 * (D₁ + 3 * δ) + 3 * δ) = 4 * (3 * D₁ + 12 * δ) := by ring
  have e5 : exp (d - f) / 2 * f * Θ + exp (d - f) / 2 * (1 - f) * Φ -
      (lam ^ 2 * exp (-F₀) / 2 * F₀ * (2 * lam' / lam) +
        lam ^ 2 * exp (-F₀) / 2 * (1 - F₀) * (-thw t * (lam' * (η - s) - lam * s'))) =
      q * f * Θ + q * (1 - f) * Φ - (q₀ * F₀ * (2 * lam' / lam) +
        q₀ * (1 - F₀) * (-thw t * (lam' * (η - s) - lam * s'))) := by
    rw [hq, hq₀]
  rw [e5, ← e3, ← e4]
  exact hmain

/-! ### Integration against `η - c₀` -/

/-- `|η - c| ≤ (5/4)(1 + |η|)` for `|c| ≤ 5/4`. -/
lemma abs_sub_c_le {η c : ℝ} (hc : |c| ≤ 5 / 4) : |η - c| ≤ 5 / 4 * (1 + |η|) := by
  have := abs_sub η c
  have := abs_nonneg η
  linarith

/-- **The localized reaction gap, zeroth order**: if `|g| ≤ ρλ²ϑ''(λ(η - s))` on `[-Z, Z]`, then
`|∫_{-Z}^Z(η - c)g| ≤ 1400ρ`. -/
lemma centroid_gap_le {g : ℝ → ℝ} {Z c lam s ρ : ℝ} (hZ : 0 ≤ Z) (hc : |c| ≤ 5 / 4)
    (hlam : |lam - 1| ≤ 1 / 10) (hs : |s| ≤ 1) (hρ : 0 ≤ ρ)
    (hg : ∀ η ∈ Icc (-Z) Z, |g η| ≤ ρ * (lam ^ 2 * th2 (lam * (η - s)))) :
    |∫ η in (-Z)..Z, (η - c) * g η| ≤ 1400 * ρ := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by linarith : -Z ≤ Z)
    (f := fun η => (η - c) * g η)
    (g := fun η => 5 / 4 * (70 * ρ) * ((1 + |η|) * exp (-(9 / 20 * |η|))))
    (Filter.Eventually.of_forall fun η hη => by
      have hη' : η ∈ Icc (-Z) Z := ⟨hη.1.le, hη.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := abs_sub_c_le (η := η) hc
      have h2 := hg η hη'
      have h3 := th2_majorant (η := η) hlam hs
      have h4 : |g η| ≤ ρ * (70 * exp (-(9 / 20 * |η|))) :=
        h2.trans (mul_le_mul_of_nonneg_left h3 hρ)
      calc |η - c| * |g η| ≤ 5 / 4 * (1 + |η|) * (ρ * (70 * exp (-(9 / 20 * |η|)))) :=
            mul_le_mul h1 h4 (abs_nonneg _) (by positivity)
        _ = _ := by ring)
    ((by fun_prop : Continuous fun η : ℝ =>
      5 / 4 * (70 * ρ) * ((1 + |η|) * exp (-(9 / 20 * |η|)))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs] at hb
  have hI := integral_majorant_le hZ
  have h5 : 5 / 4 * (70 * ρ) * ∫ η in (-Z)..Z, (1 + |η|) * exp (-(9 / 20 * |η|)) ≤
      5 / 4 * (70 * ρ) * 15 := mul_le_mul_of_nonneg_left hI (by positivity)
  linarith

/-- **The localized reaction gap, Lipschitz bound**: pointwise derivatives in `r` with
`|∂_rg| ≤ Be^{-9|η|/20}` give `|∫(η - c)g(r₁) - ∫(η - c)g(r₀)| ≤ 19B(r₁ - r₀)`. -/
lemma centroid_gap_lip {g g' : ℝ → ℝ → ℝ} {Z c r₀ r₁ B : ℝ} (hZ : 0 ≤ Z) (hc : |c| ≤ 5 / 4)
    (hr : r₀ ≤ r₁) (hB : 0 ≤ B)
    (hd : ∀ η ∈ Icc (-Z) Z, ∀ r ∈ Icc r₀ r₁, HasDerivAt (fun r => g η r) (g' η r) r)
    (hb : ∀ η ∈ Icc (-Z) Z, ∀ r ∈ Icc r₀ r₁, |g' η r| ≤ B * exp (-(9 / 20 * |η|)))
    (hi₀ : IntervalIntegrable (fun η => (η - c) * g η r₀) volume (-Z) Z)
    (hi₁ : IntervalIntegrable (fun η => (η - c) * g η r₁) volume (-Z) Z) :
    |(∫ η in (-Z)..Z, (η - c) * g η r₁) - ∫ η in (-Z)..Z, (η - c) * g η r₀| ≤
      19 * B * (r₁ - r₀) := by
  rw [← intervalIntegral.integral_sub hi₁ hi₀]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by linarith : -Z ≤ Z)
    (f := fun η => (η - c) * g η r₁ - (η - c) * g η r₀)
    (g := fun η => 5 / 4 * (B * (r₁ - r₀)) * ((1 + |η|) * exp (-(9 / 20 * |η|))))
    (Filter.Eventually.of_forall fun η hη => by
      have hη' : η ∈ Icc (-Z) Z := ⟨hη.1.le, hη.2⟩
      have hmv := abs_sub_le_of_hasDerivAt hr (fun r hr' => hd η hη' r hr')
        (fun r hr' => hb η hη' r hr')
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      have h1 := abs_sub_c_le (η := η) hc
      calc |η - c| * |g η r₁ - g η r₀| ≤
            5 / 4 * (1 + |η|) * (B * exp (-(9 / 20 * |η|)) * (r₁ - r₀)) :=
            mul_le_mul h1 hmv (abs_nonneg _) (by positivity)
        _ = _ := by ring)
    ((by fun_prop : Continuous fun η : ℝ =>
      5 / 4 * (B * (r₁ - r₀)) * ((1 + |η|) * exp (-(9 / 20 * |η|)))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs] at hbd
  have hI := integral_majorant_le hZ
  have h5 : 5 / 4 * (B * (r₁ - r₀)) * ∫ η in (-Z)..Z, (1 + |η|) * exp (-(9 / 20 * |η|)) ≤
      5 / 4 * (B * (r₁ - r₀)) * 15 :=
    mul_le_mul_of_nonneg_left hI (by
      have h0 : 0 ≤ r₁ - r₀ := by linarith
      positivity)
  have e : 5 / 4 * (B * (r₁ - r₀)) * 15 ≤ 19 * B * (r₁ - r₀) := by
    have : 0 ≤ B * (r₁ - r₀) := mul_nonneg hB (by linarith)
    nlinarith
  linarith

end ThermoBlowup
