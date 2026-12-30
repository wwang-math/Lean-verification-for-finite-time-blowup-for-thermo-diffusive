/-
Copyright (c) 2026. All rights reserved.

# The fuel comparison of the low-annulus reduction in the native weight (`lowv4:reduction`)

Steps 2–3 of Theorem `transv4:theorem`, by energy instead of Green-function domination.
For the classical fuel solution `νu'' = axu' + (z - μ + E)u - g`, the native-weight function
`w = e^{-ax²/(4ν)}u` solves `w'' = Q̃w - σ` with
`Q̃ = (z - μ + E - a/2)/ν + a²x²/(4ν²)`, `σ = ν⁻¹e^{-ax²/(4ν)}g` (`gauss_transform`); in the inner
variable `η = c₀ + P(x - 1)` the ideal solution `v₀ = R₀s` of `-v₀'' + qv₀ = s`,
`s(η) = P⁻²σ(1 + (η - c₀)/P)`, pulls back to `w₀(x) = v₀(η(x))` with
`w₀'' = P²q(η(x))w₀ - σ` (`ideal_pullback`). The difference `d = w - w₀` then solves
`-d'' + Q̃d = -(Q̃ - P²q∘η)w₀`, to which the half-line energy estimates of `RedEnergy.lean` apply.
-/
import ThermoBlowup.RedThermal

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace ThermoBlowup

section Transform

variable {a ν : ℝ}

/-- The native Gaussian factor `e^{-ax²/(4ν)}`. -/
noncomputable def natW (a ν x : ℝ) : ℝ := Real.exp (-(a * x ^ 2 / (4 * ν)))

lemma natW_pos (a ν x : ℝ) : 0 < natW a ν x := Real.exp_pos _

lemma hasDerivAt_natW (hν : 0 < ν) (x : ℝ) :
    HasDerivAt (fun t => (natW a ν t : ℂ)) ((natW a ν x * (-(a * x / (2 * ν))) : ℝ) : ℂ) x := by
  have h1 : HasDerivAt (fun t : ℝ => -(a * t ^ 2 / (4 * ν))) (-(a * x / (2 * ν))) x := by
    have := ((hasDerivAt_pow 2 x).const_mul a).div_const (4 * ν) |>.neg
    convert this using 1
    field_simp
    ring
  exact h1.exp.ofReal_comp

/-- The native potential `Q̃ = (z - μ + E - a/2)/ν + a²x²/(4ν²)`. -/
noncomputable def natQ (a ν μ : ℝ) (z : ℂ) (E : ℝ → ℝ) (x : ℝ) : ℂ :=
  (z - μ + E x - a / 2) / ν + ((a ^ 2 * x ^ 2 / (4 * ν ^ 2) : ℝ) : ℂ)

/-- **The native transform**: `w = e^{-ax²/(4ν)}u`, `w' = e^{-ax²/(4ν)}(u' - (ax/(2ν))u)`,
`w'' = Q̃w - ν⁻¹e^{-ax²/(4ν)}g`. -/
theorem gauss_transform (hν : 0 < ν) {u u₁ g : ℝ → ℂ} {z : ℂ} {μ : ℝ} {E : ℝ → ℝ} {x : ℝ}
    (hu : HasDerivAt u (u₁ x) x)
    (hu₁ : HasDerivAt u₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * u₁ x + (z - μ + E x) * u x - g x)) x) :
    HasDerivAt (fun t => (natW a ν t : ℂ) * u t)
        ((natW a ν x : ℂ) * (u₁ x - ((a * x / (2 * ν) : ℝ) : ℂ) * u x)) x ∧
      HasDerivAt (fun t => (natW a ν t : ℂ) * (u₁ t - ((a * t / (2 * ν) : ℝ) : ℂ) * u t))
        (natQ a ν μ z E x * ((natW a ν x : ℂ) * u x) - (ν : ℂ)⁻¹ * ((natW a ν x : ℂ) * g x)) x := by
  have hW := hasDerivAt_natW (a := a) hν x
  have hlin : HasDerivAt (fun t => ((a * t / (2 * ν) : ℝ) : ℂ)) ((a / (2 * ν) : ℝ) : ℂ) x := by
    have : HasDerivAt (fun t : ℝ => a * t / (2 * ν)) (a / (2 * ν)) x := by
      simpa using ((hasDerivAt_id x).const_mul a).div_const (2 * ν)
    exact this.ofReal_comp
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  constructor
  · refine (hW.mul hu).congr_deriv ?_
    push_cast
    field_simp
    ring
  · refine (hW.mul (hu₁.sub (hlin.mul hu))).congr_deriv ?_
    unfold natQ
    simp only [Pi.mul_apply, Pi.sub_apply]
    push_cast
    field_simp
    ring

end Transform

section Pullback

/-- **The ideal solution in the outer variable**: with `η(x) = c₀ + P(x - 1)` and
`P²s(η(x)) = σ(x)`, `w₀(x) = v₀(η(x))` has `w₀' = Pv₀'(η(x))`,
`w₀'' = P²q(η(x))w₀ - σ(x)`. -/
theorem ideal_pullback {s σ : ℝ → ℂ} {A B P c₀ : ℝ} (hs : Continuous s)
    (hsσ : ∀ x, ((P ^ 2 : ℝ) : ℂ) * s (c₀ + P * (x - 1)) = σ x) (x : ℝ) :
    HasDerivAt (fun t => idealSol s A B (c₀ + P * (t - 1)))
        ((P : ℂ) * idealSolD s A B (c₀ + P * (x - 1))) x ∧
      HasDerivAt (fun t => (P : ℂ) * idealSolD s A B (c₀ + P * (t - 1)))
        (((P ^ 2 * innerQ (c₀ + P * (x - 1)) : ℝ) : ℂ) * idealSol s A B (c₀ + P * (x - 1)) - σ x) x := by
  have hη : HasDerivAt (fun t : ℝ => c₀ + P * (t - 1)) P x := by
    simpa using (((hasDerivAt_id x).sub_const 1).const_mul P).const_add c₀
  constructor
  · have hcomp : HasDerivAt (idealSol s A B ∘ fun t : ℝ => c₀ + P * (t - 1))
        (P • idealSolD s A B (c₀ + P * (x - 1))) x :=
      HasDerivAt.scomp x (hasDerivAt_idealSol (A := A) (B := B) hs _) hη
    exact hcomp.congr_deriv (by rw [Complex.real_smul])
  · have hcomp : HasDerivAt (idealSolD s A B ∘ fun t : ℝ => c₀ + P * (t - 1))
        (P • ((innerQ (c₀ + P * (x - 1)) : ℂ) * idealSol s A B (c₀ + P * (x - 1)) -
          s (c₀ + P * (x - 1)))) x :=
      HasDerivAt.scomp x (hasDerivAt_idealSolD (A := A) (B := B) hs _) hη
    have h2 := hcomp.const_mul (P : ℂ)
    refine h2.congr_deriv ?_
    rw [← hsσ x, Complex.real_smul]
    push_cast
    ring

end Pullback

end ThermoBlowup
