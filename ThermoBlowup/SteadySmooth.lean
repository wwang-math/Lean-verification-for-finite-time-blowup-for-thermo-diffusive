/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Smoothness of classical steady profiles

The even extension of a classical steady profile `(f, w)` (`SteadyProfile`: the steady equations
`νf″ − ayf′ = (e^w − μ)f`, `w″ − ayw′ = 2a − ν⁻¹e^wf` on `[0, ∞)` with Neumann conditions at `0`)
is `C^∞` on `ℝ`, by bootstrapping the equations (`SteadyProfile.contDiff_ext`).  In particular
the reference profile of the constructed family is smooth for all large `β`
(`refProfile_contDiff`).  This is the regularity behind "the reference is even and smooth at
zero by its Neumann equations" in Proposition `hottempv5:initialdata`.
-/
import ThermoBlowup.AmpFamilyG
import ThermoBlowup.ColdRawFamily

open Real Set Filter Topology
open scoped ContDiff

namespace ThermoBlowup

/-- **A classical steady profile is smooth**: the even extensions of `f`, `w` and the odd
extensions of `f′`, `w′` are `C^∞` on `ℝ` (bootstrap of the steady equations
`νf″ = ayf′ + (e^w − μ)f`, `w″ = ayw′ + 2a − ν⁻¹e^wf`). -/
theorem SteadyProfile.contDiff_ext {a μ ν : ℝ} {f f' w w' : ℝ → ℝ}
    (hS : SteadyProfile a μ ν f f' w w') (hν : 0 < ν) :
    ContDiff ℝ ∞ (evenExt f) ∧ ContDiff ℝ ∞ (oddExt f') ∧ ContDiff ℝ ∞ (evenExt w) ∧
      ContDiff ℝ ∞ (oddExt w') := by
  have hd := fun y => steady_even hS hν y
  have e1 : deriv (evenExt f) = oddExt f' := funext fun y => (hd y).1.deriv
  have e3 : deriv (evenExt w) = oddExt w' := funext fun y => (hd y).2.2.1.deriv
  have e2 : deriv (oddExt f') = fun y =>
      (a * y * oddExt f' y + (Real.exp (evenExt w y) - μ) * evenExt f y) / ν := by
    funext y
    rw [(hd y).2.1.deriv]
    have := (hd y).2.2.2.2.1
    field_simp
    linarith
  have e4 : deriv (oddExt w') = fun y =>
      a * y * oddExt w' y + 2 * a - 1 / ν * Real.exp (evenExt w y) * evenExt f y := by
    funext y
    rw [(hd y).2.2.2.1.deriv]
    have := (hd y).2.2.2.2.2
    linarith
  have key : ∀ n : ℕ, ContDiff ℝ n (evenExt f) ∧ ContDiff ℝ n (oddExt f') ∧
      ContDiff ℝ n (evenExt w) ∧ ContDiff ℝ n (oddExt w') := by
    intro n
    induction n with
    | zero =>
      refine ⟨contDiff_zero.mpr ?_, contDiff_zero.mpr ?_, contDiff_zero.mpr ?_,
        contDiff_zero.mpr ?_⟩
      · exact continuous_iff_continuousAt.mpr fun y => (hd y).1.continuousAt
      · exact continuous_iff_continuousAt.mpr fun y => (hd y).2.1.continuousAt
      · exact continuous_iff_continuousAt.mpr fun y => (hd y).2.2.1.continuousAt
      · exact continuous_iff_continuousAt.mpr fun y => (hd y).2.2.2.1.continuousAt
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      have hc : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by norm_cast
      rw [hc]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [contDiff_succ_iff_deriv]
        refine ⟨fun y => (hd y).1.differentiableAt, fun h => absurd h (by simp), ?_⟩
        rw [e1]; exact h2
      · rw [contDiff_succ_iff_deriv]
        refine ⟨fun y => (hd y).2.1.differentiableAt, fun h => absurd h (by simp), ?_⟩
        rw [e2]
        exact ((((contDiff_const.mul contDiff_id).mul h2).add
          ((h3.exp.sub contDiff_const).mul h1)).div_const ν)
      · rw [contDiff_succ_iff_deriv]
        refine ⟨fun y => (hd y).2.2.1.differentiableAt, fun h => absurd h (by simp), ?_⟩
        rw [e3]; exact h4
      · rw [contDiff_succ_iff_deriv]
        refine ⟨fun y => (hd y).2.2.2.1.differentiableAt, fun h => absurd h (by simp), ?_⟩
        rw [e4]
        exact ((((contDiff_const.mul contDiff_id).mul h4).add contDiff_const).sub
          ((contDiff_const.mul h3.exp).mul h1))
  exact ⟨contDiff_infty.mpr fun n => (key n).1, contDiff_infty.mpr fun n => (key n).2.1,
    contDiff_infty.mpr fun n => (key n).2.2.1, contDiff_infty.mpr fun n => (key n).2.2.2⟩

/-- **The reference profile of the constructed family is smooth**: for all large `β` and
`ν ∈ [1/2, 1]`, `f_β = refF`, `f_β′ = refF'`, `w_{0,β} = refW`, `w_{0,β}′ = refW'` are `C^∞`
on `ℝ`. -/
theorem refProfile_contDiff {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ContDiff ℝ ∞ (refF K K' ν β) ∧ ContDiff ℝ ∞ (refF' K K' ν β) ∧
      ContDiff ℝ ∞ (refW K K' ν β) ∧ ContDiff ℝ ∞ (refW' K K' ν β) := by
  obtain ⟨β₁, hS⟩ := steady_profile_family hF
  exact ⟨β₁, fun β hβ ν hν => (hS β hβ ν hν).contDiff_ext (by linarith [hν.1])⟩

end ThermoBlowup
