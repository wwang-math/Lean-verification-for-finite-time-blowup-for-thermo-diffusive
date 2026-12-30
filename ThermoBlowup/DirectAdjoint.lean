/-
# The adjoint system: the equation for `ς` and the fluxes (Lemmas `directv4:lem:sigma`, `directv4:lem:flux`)

The adjoint eigenfunction `ψ = (ψ_u, ψ_v)` solves (Lemma `directv4:lem:adj`)
* (A1) `ψ_u'' + (L-2) a ξ ψ_u' - V₁ ψ_u + L E ς = 0`,
* (A2) `ψ_v'' - a ξ ψ_v' - λ ψ_v + E f ς = 0`,

with `ς = -ψ_u + L ψ_v`, `V₁ = a(L-1)(aξ² - 1) + L(λ - μ)` and `ψ_u'(0) = ψ_v'(0) = 0`.

> **Lemma `directv4:lem:sigma`.** `ς'' + (L-2) a ξ ς' - W ς = F_ς` with `W = V₁ + L E (1 - f)`
> and `F_ς = L(L-1) a ξ ψ_v' - L(V₁ - λ) ψ_v`; in the variable `η` (`∂_ξ = P ∂_η`, `Lν = 1`),
> `ς_ηη + ε̃ ς_η - p̃ ς = F̃` with `ε̃ = (L-2)aξ/P`, `p̃ = q_β(1 - f_β) + V₁/P²`, `F̃ = F_ς/P²`.
>
> **Lemma `directv4:lem:flux`.** With `Ψ = hψ_u`, for every `ξ ≥ 0`,
> (F1) `m ψ_v'(ξ) = ∫_0^ξ m(λψ_v - Efς) = -∫_ξ^∞ m(λψ_v - Efς)`,
> (F2) `ν m_ν Ψ'(ξ) = ∫_0^ξ m((λ-μ)ψ_u - Eς) = -∫_ξ^∞ m((λ-μ)ψ_u - Eς)`,
> and (G1) `∫_0^∞ mEς = (λ-μ) ∫_0^∞ mψ_u`, (G2) `∫_0^∞ mEfς = λ ∫_0^∞ mψ_v`.

Here `m = e^{-aξ²/2}`, `m_ν = e^{-aξ²/(2ν)}` and `h = m/m_ν`, so that
`ν m_ν Ψ' = ν m (ψ_u' + a(L-1) ξ ψ_u)`; the formal statements use this right-hand side.
The vanishing of the fluxes at infinity and the integrability of the integrands (which the
paper derives from (H3) and the qualitative growth bound) are hypotheses.
-/
import ThermoBlowup.ProfileFacts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-! ### Lemma `directv4:lem:sigma` -/

/-- **Lemma `directv4:lem:sigma`**, in the variable `ξ` (pointwise): (A1) and (A2) imply
`ς'' + (L-2)aξς' - Wς = F_ς`. -/
theorem sigma_equation {L a ξ V₁ E f lam ψu ψu' ψu'' ψv ψv' ψv'' : ℝ}
    (hA1 : ψu'' + (L - 2) * a * ξ * ψu' - V₁ * ψu + L * E * (-ψu + L * ψv) = 0)
    (hA2 : ψv'' - a * ξ * ψv' - lam * ψv + E * f * (-ψu + L * ψv) = 0) :
    (-ψu'' + L * ψv'') + (L - 2) * a * ξ * (-ψu' + L * ψv') -
        (V₁ + L * E * (1 - f)) * (-ψu + L * ψv) =
      L * (L - 1) * a * ξ * ψv' - L * (V₁ - lam) * ψv := by
  linear_combination (-1) * hA1 + L * hA2

/-- **Lemma `directv4:lem:sigma`**, in the variable `η` (`∂_ξ = P ∂_η`, `Lν = 1`,
`q_β = E/(νP²)`): with `ς_η = ς'/P`, `ς_ηη = ς''/P²`, `ψ_{v,η} = ψ_v'/P`,
`ς_ηη + ε̃ ς_η - p̃ ς = F̃`, where `ε̃ = (L-2)aξ/P`, `p̃ = q_β(1-f) + V₁/P²` and
`F̃ = L(L-1)(aξ/P) ψ_{v,η} - L(V₁ - λ)ψ_v/P²`. -/
theorem sigma_equation_eta {L ν a ξ P V₁ E f lam ψv ψv' ς ς' ς'' : ℝ} (hLν : L * ν = 1)
    (hP : P ≠ 0)
    (heq : ς'' + (L - 2) * a * ξ * ς' - (V₁ + L * E * (1 - f)) * ς =
      L * (L - 1) * a * ξ * ψv' - L * (V₁ - lam) * ψv) :
    ς'' / P ^ 2 + (L - 2) * a * ξ / P * (ς' / P) - (E / (ν * P ^ 2) * (1 - f) + V₁ / P ^ 2) * ς =
      L * (L - 1) * (a * ξ / P) * (ψv' / P) - L * (V₁ - lam) / P ^ 2 * ψv := by
  have hν : ν ≠ 0 := by
    rintro rfl; simp at hLν
  have hL : L = 1 / ν := by field_simp; linarith
  have key : ς'' / P ^ 2 + (L - 2) * a * ξ / P * (ς' / P) -
      (E / (ν * P ^ 2) * (1 - f) + V₁ / P ^ 2) * ς =
      (ς'' + (L - 2) * a * ξ * ς' - (V₁ + L * E * (1 - f)) * ς) / P ^ 2 := by
    rw [hL]; field_simp; ring
  rw [key, heq]
  field_simp

/-! ### Lemma `directv4:lem:flux` -/

/-- The fundamental theorem of calculus for a flux which vanishes at `0` and at `∞`. -/
lemma flux_integrated {Φ g : ℝ → ℝ} (hd : ∀ ξ ≥ 0, HasDerivAt Φ (g ξ) ξ) (h0 : Φ 0 = 0)
    (hlim : Tendsto Φ atTop (𝓝 0)) (hint : IntegrableOn g (Ioi 0)) :
    (∀ ξ ≥ 0, Φ ξ = (∫ x in (0 : ℝ)..ξ, g x) ∧ Φ ξ = -∫ x in Ioi ξ, g x) ∧
      ∫ x in Ioi 0, g x = 0 := by
  have htail : ∀ ξ ≥ 0, ∫ x in Ioi ξ, g x = 0 - Φ ξ := fun ξ hξ =>
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun x hx => hd x (le_trans hξ hx))
      (hint.mono_set (Ioi_subset_Ioi hξ)) hlim
  refine ⟨fun ξ hξ => ⟨?_, by rw [htail ξ hξ]; ring⟩, by rw [htail 0 le_rfl, h0]; ring⟩
  have hii : IntervalIntegrable g volume 0 ξ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hξ).mpr (hint.mono_set Ioc_subset_Ioi_self)
  rw [integral_eq_sub_of_hasDerivAt (fun x hx => hd x (by rw [uIcc_of_le hξ] at hx; exact hx.1))
    hii, h0, sub_zero]

/-- The derivative of the Gaussian weight `e^{-aξ²/2}`. -/
lemma hasDerivAt_gaussExpW (a ξ : ℝ) :
    HasDerivAt (fun x : ℝ => exp (-(a * x ^ 2) / 2)) (exp (-(a * ξ ^ 2) / 2) * (-(a * ξ))) ξ := by
  have h3 : HasDerivAt (fun t : ℝ => -(a * t ^ 2) / 2) (-(a * ξ)) ξ := by
    have := (((hasDerivAt_pow 2 ξ).const_mul a).fun_neg).div_const 2
    convert this using 1
    norm_num
    ring
  exact h3.exp

/-- **Lemma `directv4:lem:flux`, (F1) and (G2).** If `ψ_v` solves (A2) on `[0, ∞)` with
`ψ_v'(0) = 0`, the flux `m ψ_v'` tends to `0` at infinity, and the integrands are integrable,
then `m ψ_v'(ξ) = ∫_0^ξ m(λψ_v - Efς) = -∫_ξ^∞ m(λψ_v - Efς)` and
`∫_0^∞ m E f ς = λ ∫_0^∞ m ψ_v`. -/
theorem flux_F1 {a lam : ℝ} {ψv ψv' ψv'' E f ς : ℝ → ℝ}
    (hd' : ∀ ξ ≥ 0, HasDerivAt ψv' (ψv'' ξ) ξ)
    (hA2 : ∀ ξ ≥ 0, ψv'' ξ - a * ξ * ψv' ξ - lam * ψv ξ + E ξ * f ξ * ς ξ = 0)
    (h0 : ψv' 0 = 0)
    (hlim : Tendsto (fun ξ => exp (-(a * ξ ^ 2) / 2) * ψv' ξ) atTop (𝓝 0))
    (hint1 : IntegrableOn (fun ξ => exp (-(a * ξ ^ 2) / 2) * ψv ξ) (Ioi 0))
    (hint2 : IntegrableOn (fun ξ => exp (-(a * ξ ^ 2) / 2) * (E ξ * f ξ * ς ξ)) (Ioi 0)) :
    (∀ ξ ≥ 0, exp (-(a * ξ ^ 2) / 2) * ψv' ξ =
        (∫ x in (0 : ℝ)..ξ, exp (-(a * x ^ 2) / 2) * (lam * ψv x - E x * f x * ς x)) ∧
      exp (-(a * ξ ^ 2) / 2) * ψv' ξ =
        -∫ x in Ioi ξ, exp (-(a * x ^ 2) / 2) * (lam * ψv x - E x * f x * ς x)) ∧
    ∫ ξ in Ioi 0, exp (-(a * ξ ^ 2) / 2) * (E ξ * f ξ * ς ξ) =
      lam * ∫ ξ in Ioi 0, exp (-(a * ξ ^ 2) / 2) * ψv ξ := by
  have hint : IntegrableOn (fun x => exp (-(a * x ^ 2) / 2) * (lam * ψv x - E x * f x * ς x))
      (Ioi 0) := by
    have e : (fun x => exp (-(a * x ^ 2) / 2) * (lam * ψv x - E x * f x * ς x)) =
        fun x => lam * (exp (-(a * x ^ 2) / 2) * ψv x) -
          exp (-(a * x ^ 2) / 2) * (E x * f x * ς x) := by ext x; ring
    rw [e]; exact (hint1.const_mul lam).sub hint2
  have hderiv : ∀ ξ ≥ 0, HasDerivAt (fun x => exp (-(a * x ^ 2) / 2) * ψv' x)
      (exp (-(a * ξ ^ 2) / 2) * (lam * ψv ξ - E ξ * f ξ * ς ξ)) ξ := by
    intro ξ hξ
    refine ((hasDerivAt_gaussExpW a ξ).fun_mul (hd' ξ hξ)).congr_deriv ?_
    have := hA2 ξ hξ
    linear_combination exp (-(a * ξ ^ 2) / 2) * this
  obtain ⟨hF, hG⟩ := flux_integrated hderiv (by simp [h0]) hlim hint
  refine ⟨hF, ?_⟩
  have e : ∫ x in Ioi 0, exp (-(a * x ^ 2) / 2) * (lam * ψv x - E x * f x * ς x) =
      lam * (∫ x in Ioi 0, exp (-(a * x ^ 2) / 2) * ψv x) -
        ∫ x in Ioi 0, exp (-(a * x ^ 2) / 2) * (E x * f x * ς x) := by
    rw [← MeasureTheory.integral_const_mul, ← integral_sub (hint1.const_mul lam) hint2]
    congr 1; ext x; ring
  rw [e] at hG
  linarith

/-- **Lemma `directv4:lem:flux`, (F2) and (G1).** If `ψ_u` solves (A1) on `[0, ∞)` with
`V₁ = a(L-1)(aξ² - 1) + L(λ - μ)`, `Lν = 1`, `ψ_u'(0) = 0`, the flux
`ν m_ν Ψ' = ν m (ψ_u' + a(L-1)ξψ_u)` tends to `0` at infinity, and the integrands are integrable,
then `ν m (ψ_u' + a(L-1)ξψ_u)(ξ) = ∫_0^ξ m((λ-μ)ψ_u - Eς) = -∫_ξ^∞ m((λ-μ)ψ_u - Eς)` and
`∫_0^∞ m E ς = (λ - μ) ∫_0^∞ m ψ_u`. -/
theorem flux_F2 {a lam μ L ν : ℝ} (hLν : L * ν = 1) {ψu ψu' ψu'' E ς : ℝ → ℝ}
    (hd : ∀ ξ ≥ 0, HasDerivAt ψu (ψu' ξ) ξ) (hd' : ∀ ξ ≥ 0, HasDerivAt ψu' (ψu'' ξ) ξ)
    (hA1 : ∀ ξ ≥ 0, ψu'' ξ + (L - 2) * a * ξ * ψu' ξ -
      (a * (L - 1) * (a * ξ ^ 2 - 1) + L * (lam - μ)) * ψu ξ + L * E ξ * ς ξ = 0)
    (h0 : ψu' 0 = 0)
    (hlim : Tendsto (fun ξ => ν * exp (-(a * ξ ^ 2) / 2) * (ψu' ξ + a * (L - 1) * ξ * ψu ξ))
      atTop (𝓝 0))
    (hint1 : IntegrableOn (fun ξ => exp (-(a * ξ ^ 2) / 2) * ψu ξ) (Ioi 0))
    (hint2 : IntegrableOn (fun ξ => exp (-(a * ξ ^ 2) / 2) * (E ξ * ς ξ)) (Ioi 0)) :
    (∀ ξ ≥ 0, ν * exp (-(a * ξ ^ 2) / 2) * (ψu' ξ + a * (L - 1) * ξ * ψu ξ) =
        (∫ x in (0 : ℝ)..ξ, exp (-(a * x ^ 2) / 2) * ((lam - μ) * ψu x - E x * ς x)) ∧
      ν * exp (-(a * ξ ^ 2) / 2) * (ψu' ξ + a * (L - 1) * ξ * ψu ξ) =
        -∫ x in Ioi ξ, exp (-(a * x ^ 2) / 2) * ((lam - μ) * ψu x - E x * ς x)) ∧
    ∫ ξ in Ioi 0, exp (-(a * ξ ^ 2) / 2) * (E ξ * ς ξ) =
      (lam - μ) * ∫ ξ in Ioi 0, exp (-(a * ξ ^ 2) / 2) * ψu ξ := by
  have hint : IntegrableOn (fun x => exp (-(a * x ^ 2) / 2) * ((lam - μ) * ψu x - E x * ς x))
      (Ioi 0) := by
    have e : (fun x => exp (-(a * x ^ 2) / 2) * ((lam - μ) * ψu x - E x * ς x)) =
        fun x => (lam - μ) * (exp (-(a * x ^ 2) / 2) * ψu x) -
          exp (-(a * x ^ 2) / 2) * (E x * ς x) := by ext x; ring
    rw [e]; exact (hint1.const_mul _).sub hint2
  have hderiv : ∀ ξ ≥ 0, HasDerivAt
      (fun x => ν * exp (-(a * x ^ 2) / 2) * (ψu' x + a * (L - 1) * x * ψu x))
      (exp (-(a * ξ ^ 2) / 2) * ((lam - μ) * ψu ξ - E ξ * ς ξ)) ξ := by
    intro ξ hξ
    have hlin : HasDerivAt (fun x => ψu' x + a * (L - 1) * x * ψu x)
        (ψu'' ξ + (a * (L - 1) * ψu ξ + a * (L - 1) * ξ * ψu' ξ)) ξ := by
      refine (hd' ξ hξ).fun_add ?_
      refine ((((hasDerivAt_id' ξ).const_mul (a * (L - 1))).fun_mul (hd ξ hξ))).congr_deriv ?_
      ring
    refine (((hasDerivAt_gaussExpW a ξ).const_mul ν).fun_mul hlin).congr_deriv ?_
    have h1 := hA1 ξ hξ
    have hm := exp_pos (-(a * ξ ^ 2) / 2)
    -- `ν m [ψ_u'' + (L-2)aξψ_u' + a(L-1)(1 - aξ²)ψ_u] = ν m L[(λ-μ)ψ_u - Eς]`, and `νL = 1`
    linear_combination (ν * exp (-(a * ξ ^ 2) / 2)) * h1 +
      (exp (-(a * ξ ^ 2) / 2) * ((lam - μ) * ψu ξ - E ξ * ς ξ)) * hLν
  obtain ⟨hF, hG⟩ := flux_integrated hderiv (by simp [h0]) hlim hint
  refine ⟨hF, ?_⟩
  have e : ∫ x in Ioi 0, exp (-(a * x ^ 2) / 2) * ((lam - μ) * ψu x - E x * ς x) =
      (lam - μ) * (∫ x in Ioi 0, exp (-(a * x ^ 2) / 2) * ψu x) -
        ∫ x in Ioi 0, exp (-(a * x ^ 2) / 2) * (E x * ς x) := by
    rw [← MeasureTheory.integral_const_mul, ← integral_sub (hint1.const_mul _) hint2]
    congr 1; ext x; ring
  rw [e] at hG
  linarith

end ThermoBlowup
