/-
# Statement of Theorem A

This file contains the formal statement of the main result of the paper
*Finite-time blowup with bounded fuel in a thermo-diffusive system* (Theorem A, `ct17:main`).

> **Theorem A (Finite-time blowup).** There exists `ε* > 0` with the following property. Suppose
> `1 < L = ν⁻¹ < min {3/2, 1 + ε*}`, `ρ ∈ ℕ`, `ρ > 1/(1-ν)`. For `g(T) = exp(T^ρ)` there are even
> nonnegative `F₀, T₀ ∈ C_c^∞(ℝ)` for which the maximal classical solution of (1) has a finite
> existence time `τ*`. It satisfies `0 ≤ F(τ,X) ≤ ‖F₀‖∞` and `lim_{τ ↑ τ*} T(τ,0) = +∞`.
> For every `r > 0` the temperature remains bounded on `[0,τ*) × {|X| ≥ r}`.

Remarks on the formalization.
* `τ*` is a real number, so it is finite; `0 < τ*` is part of `IsClassicalSolution`.
* "the maximal classical solution" is rendered as "a classical solution which admits no classical
  continuation"; by the standard uniqueness of bounded classical solutions this is *the* maximal
  solution. Maximality is in fact a consequence of `T(τ,0) → +∞` (see
  `ThermoBlowup.isMaximal_of_tendsto_atTop`).
* Since `F₀ ≥ 0`, `‖F₀‖∞ = ⨆ x, F₀ x`.
-/
import ThermoBlowup.Defs

open Set Filter Topology

namespace ThermoBlowup

/-- **Theorem A** of the paper, as a proposition. -/
def TheoremA : Prop :=
  ∃ εstar : ℝ, 0 < εstar ∧
    ∀ (ν : ℝ) (ρ : ℕ), 1 < ν⁻¹ → ν⁻¹ < min (3 / 2) (1 + εstar) → 1 / (1 - ν) < (ρ : ℝ) →
      ∃ F₀ T₀ : ℝ → ℝ, IsAdmissibleDatum F₀ ∧ IsAdmissibleDatum T₀ ∧
        ∃ τstar : ℝ, ∃ F T : ℝ → ℝ → ℝ,
          IsMaximalClassicalSolution ν (expPow ρ) F₀ T₀ τstar F T ∧
          (∀ τ ∈ Ico 0 τstar, ∀ X, 0 ≤ F τ X ∧ F τ X ≤ ⨆ x, F₀ x) ∧
          Tendsto (fun τ => T τ 0) (𝓝[<] τstar) atTop ∧
          ∀ r > 0, ∃ M, ∀ τ ∈ Ico 0 τstar, ∀ X, r ≤ |X| → |T τ X| ≤ M

end ThermoBlowup
