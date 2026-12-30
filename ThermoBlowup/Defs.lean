/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Basic definitions: the thermo-diffusive system on the line

We formalize the objects appearing in the statement of Theorem A of the paper
*Finite-time blowup with bounded fuel in a thermo-diffusive system*:

* the system (equation (1) of the paper)
  `∂τ F = ν ∂XX F - F g(T)`, `∂τ T = ∂XX T + F g(T)`, `X ∈ ℝ`;
* bounded classical solutions on a time strip `[0, τmax) × ℝ`;
* maximal (non-extendable) classical solutions;
* the reaction rate `g(T) = exp(T^ρ)`.

Conventions. Functions of time and space are curried with time first: `F τ X`.
Partial derivatives are expressed with Mathlib's one-variable `deriv`:
`∂τ F (τ, X) = deriv (fun t => F t X) τ`, `∂XX F (τ, X) = deriv (deriv (F τ)) X`.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Support

open Set Filter Topology
open scoped ContDiff

namespace ThermoBlowup

/-- The reaction rate `g(T) = exp(T^ρ)` of Theorem A (with `ρ` a natural number, so that
`T^ρ` is a polynomial and `g` is smooth on all of `ℝ`). -/
noncomputable def expPow (ρ : ℕ) (T : ℝ) : ℝ := Real.exp (T ^ ρ)

lemma expPow_pos (ρ : ℕ) (T : ℝ) : 0 < expPow ρ T := Real.exp_pos _

/-- Time derivative `∂τ u (τ, X)`. -/
noncomputable def dTime (u : ℝ → ℝ → ℝ) (τ X : ℝ) : ℝ := deriv (fun t => u t X) τ

/-- First space derivative `∂X u (τ, X)`. -/
noncomputable def dSpace (u : ℝ → ℝ → ℝ) (τ X : ℝ) : ℝ := deriv (u τ) X

/-- Second space derivative `∂XX u (τ, X)`. -/
noncomputable def dSpace2 (u : ℝ → ℝ → ℝ) (τ X : ℝ) : ℝ := deriv (deriv (u τ)) X

/-- `(F, T)` is a **bounded classical solution** on `[0, τmax) × ℝ` of the thermo-diffusive
system
`∂τ F = ν ∂XX F - F g(T)`, `∂τ T = ∂XX T + F g(T)`
with initial data `(F₀, T₀)`.

This is the usual `C([0,τmax) × ℝ) ∩ C^{1,2}((0,τmax) × ℝ)` notion: the functions are jointly
continuous up to `τ = 0`, the derivatives `∂τ`, `∂X`, `∂XX` exist and are jointly continuous in
the open strip, and the equations hold pointwise there. In addition the solution is bounded on
`[0, τ'] × ℝ` for every `τ' < τmax`; this is the class in which the Cauchy problem on the line is
well posed (and the class of Lemma `rc9:physical` of the paper). -/
structure IsClassicalSolution (ν : ℝ) (g : ℝ → ℝ) (F₀ T₀ : ℝ → ℝ) (τmax : ℝ)
    (F T : ℝ → ℝ → ℝ) : Prop where
  pos_time : 0 < τmax
  initial_F : ∀ X, F 0 X = F₀ X
  initial_T : ∀ X, T 0 X = T₀ X
  cont_F : ContinuousOn (Function.uncurry F) (Ico 0 τmax ×ˢ univ)
  cont_T : ContinuousOn (Function.uncurry T) (Ico 0 τmax ×ˢ univ)
  /-- existence of the time derivative in the open strip -/
  diffTime_F : ∀ τ ∈ Ioo 0 τmax, ∀ X, DifferentiableAt ℝ (fun t => F t X) τ
  diffTime_T : ∀ τ ∈ Ioo 0 τmax, ∀ X, DifferentiableAt ℝ (fun t => T t X) τ
  /-- `C²` regularity in space in the open strip -/
  contDiffSpace_F : ∀ τ ∈ Ioo 0 τmax, ContDiff ℝ 2 (F τ)
  contDiffSpace_T : ∀ τ ∈ Ioo 0 τmax, ContDiff ℝ 2 (T τ)
  /-- joint continuity of the derivatives in the open strip -/
  contDeriv_F : ContinuousOn (Function.uncurry (dTime F)) (Ioo 0 τmax ×ˢ univ) ∧
    ContinuousOn (Function.uncurry (dSpace F)) (Ioo 0 τmax ×ˢ univ) ∧
    ContinuousOn (Function.uncurry (dSpace2 F)) (Ioo 0 τmax ×ˢ univ)
  contDeriv_T : ContinuousOn (Function.uncurry (dTime T)) (Ioo 0 τmax ×ˢ univ) ∧
    ContinuousOn (Function.uncurry (dSpace T)) (Ioo 0 τmax ×ˢ univ) ∧
    ContinuousOn (Function.uncurry (dSpace2 T)) (Ioo 0 τmax ×ˢ univ)
  /-- the fuel equation `∂τ F = ν ∂XX F - F g(T)` -/
  pde_F : ∀ τ ∈ Ioo 0 τmax, ∀ X,
    dTime F τ X = ν * dSpace2 F τ X - F τ X * g (T τ X)
  /-- the temperature equation `∂τ T = ∂XX T + F g(T)` -/
  pde_T : ∀ τ ∈ Ioo 0 τmax, ∀ X,
    dTime T τ X = dSpace2 T τ X + F τ X * g (T τ X)
  /-- boundedness on `[0, τ'] × ℝ` for every `τ' < τmax` -/
  bounded : ∀ τ' ∈ Ico 0 τmax, ∃ M, ∀ τ ∈ Icc 0 τ', ∀ X, |F τ X| ≤ M ∧ |T τ X| ≤ M

/-- A classical solution on `[0, τmax)` is **maximal** if it cannot be continued: there is no
classical solution on a strictly longer interval `[0, τ')` with the same data which agrees with it
on `[0, τmax) × ℝ`. -/
def IsMaximalClassicalSolution (ν : ℝ) (g : ℝ → ℝ) (F₀ T₀ : ℝ → ℝ) (τmax : ℝ)
    (F T : ℝ → ℝ → ℝ) : Prop :=
  IsClassicalSolution ν g F₀ T₀ τmax F T ∧
    ∀ τ' > τmax, ∀ F' T' : ℝ → ℝ → ℝ, IsClassicalSolution ν g F₀ T₀ τ' F' T' →
      ¬ ∀ τ ∈ Ico 0 τmax, ∀ X, F' τ X = F τ X ∧ T' τ X = T τ X

/-- The initial data of Theorem A: smooth, compactly supported, even and nonnegative. -/
structure IsAdmissibleDatum (u : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  compactSupport : HasCompactSupport u
  even : ∀ x, u (-x) = u x
  nonneg : ∀ x, 0 ≤ u x

end ThermoBlowup
