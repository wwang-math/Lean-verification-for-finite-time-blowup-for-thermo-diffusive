/-
Copyright (c) 2026. All rights reserved.

# The scalar reduction of the characteristic values (`lowv4:theorem`)

**Rank-one perturbations** (`isUnit_one_sub_rankOne_iff`): `I - ℓ ⊗ u` (`x ↦ x - ℓ(x)u`) is
invertible iff `1 - ℓ(u) ≠ 0`, with inverse `I + (1 - ℓ(u))⁻¹ℓ ⊗ u`. **Sherman–Morrison**
(`isUnit_sub_rankOne_iff`): for invertible `A`, `A - ℓ ⊗ w` is invertible iff `1 - ℓ(A⁻¹w) ≠ 0`.

**The characteristic values** (`charValue_iff`): if `S = S₀ + ℓ ⊗ w + E` with `I - S₀ - E`
invertible, then `I - S` fails to be invertible exactly where the scalar
`φ = 1 - ℓ((I - S₀ - E)⁻¹w)` vanishes; `φ` is holomorphic when the data are
(`charScalar_differentiableOn`), and it is within `‖ℓ‖‖w‖‖A⁻¹‖‖A₀⁻¹‖‖E‖` of the unperturbed scalar
(`charScalar_close`). Combined with `frame_root_count` this turns the reduction `lowv4:reduction`
into the count of the two frame roots (`frame_charValues`).
-/
import ThermoBlowup.RootCount

open Complex Metric Set Filter Topology
open scoped Real

namespace ThermoBlowup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Rank-one perturbations of the identity.** -/
theorem isUnit_one_sub_rankOne_iff (ℓ : X →L[ℂ] ℂ) (u : X) :
    IsUnit (1 - ℓ.smulRight u) ↔ 1 - ℓ u ≠ 0 := by
  constructor
  · rintro ⟨V, hV⟩ h0
    have hVu : (V : X →L[ℂ] X) u = 0 := by
      rw [hV, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
        ContinuousLinearMap.smulRight_apply]
      have : ℓ u = 1 := by linear_combination -h0
      rw [this, one_smul, sub_self]
    have hinv := congrArg (fun T : X →L[ℂ] X => T u) V.inv_mul
    simp only [ContinuousLinearMap.mul_apply, hVu, map_zero, ContinuousLinearMap.one_apply]
      at hinv
    rw [← hinv, map_zero, sub_zero] at h0
    exact one_ne_zero h0
  · intro hne
    set κ := (1 - ℓ u)⁻¹ with hκ
    set T := ℓ.smulRight u with hT
    have hTT : ∀ x, T (T x) = ℓ u • T x := by
      intro x
      simp only [hT, ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul, smul_smul]
      ring_nf
    have hκ1 : κ * (1 - ℓ u) = 1 := inv_mul_cancel₀ hne
    have key : (κ * (1 - ℓ u)) • T = T := by rw [hκ1, one_smul]
    have key' : ∀ x, (κ * (1 - ℓ u)) • T x = T x := fun x => by
      rw [← ContinuousLinearMap.smul_apply, key]
    refine ⟨⟨1 - T, 1 + κ • T, ?_, ?_⟩, rfl⟩
    · ext x
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
        ContinuousLinearMap.smul_apply, map_add, map_smul, hTT, ContinuousLinearMap.map_sub]
      calc _ = x + ((κ * (1 - ℓ u)) • T x - T x) := by module
        _ = x := by rw [key' x, sub_self, add_zero]
    · ext x
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
        ContinuousLinearMap.smul_apply, map_sub, hTT]
      calc _ = x + ((κ * (1 - ℓ u)) • T x - T x) := by module
        _ = x := by rw [key' x, sub_self, add_zero]

/-- **Sherman–Morrison.** -/
theorem isUnit_sub_rankOne_iff {A : X →L[ℂ] X} (hA : IsUnit A) (ℓ : X →L[ℂ] ℂ) (w : X) :
    IsUnit (A - ℓ.smulRight w) ↔ 1 - ℓ (Ring.inverse A w) ≠ 0 := by
  obtain ⟨U, rfl⟩ := hA
  have hfac : (U : X →L[ℂ] X) - ℓ.smulRight w =
      (U : X →L[ℂ] X) * (1 - ℓ.smulRight (((U⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) w)) := by
    ext x
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.smulRight_apply, map_sub, map_smul]
    have : (U : X →L[ℂ] X) (((U⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) w) = w := by
      rw [← ContinuousLinearMap.mul_apply, U.mul_inv, ContinuousLinearMap.one_apply]
    rw [this]
  rw [hfac, Units.isUnit_units_mul, Ring.inverse_unit, isUnit_one_sub_rankOne_iff]

/-- **The characteristic values as the zeros of a scalar.** -/
theorem charValue_iff {S S₀ E : X →L[ℂ] X} (ℓ : X →L[ℂ] ℂ) (w : X)
    (hS : S = S₀ + ℓ.smulRight w + E) (hA : IsUnit (1 - S₀ - E)) :
    ¬ IsUnit (1 - S) ↔ 1 - ℓ (Ring.inverse (1 - S₀ - E) w) = 0 := by
  have e : 1 - S = (1 - S₀ - E) - ℓ.smulRight w := by rw [hS]; abel
  rw [e, isUnit_sub_rankOne_iff hA, not_not]

/-- The characteristic scalar is holomorphic. -/
theorem charScalar_differentiableOn {Ω : Set ℂ} {A : ℂ → X →L[ℂ] X}
    (hA : DifferentiableOn ℂ A Ω) (hAu : ∀ z ∈ Ω, IsUnit (A z)) {L : ℂ → X →L[ℂ] ℂ}
    (hL : DifferentiableOn ℂ L Ω) {w : ℂ → X} (hw : DifferentiableOn ℂ w Ω) :
    DifferentiableOn ℂ (fun z => 1 - L z (Ring.inverse (A z) (w z))) Ω :=
  (differentiableOn_const 1).sub (hL.clm_apply ((hA.inverse hAu).clm_apply hw))

/-- **The perturbation of the characteristic scalar**: for `A = A₀ - E` with both invertible,
`|ℓ(A⁻¹w) - ℓ(A₀⁻¹w)| ≤ ‖ℓ‖‖A⁻¹‖‖A₀⁻¹‖‖E‖‖w‖`. -/
theorem charScalar_close {A₀ E : X →L[ℂ] X} (hA : IsUnit (A₀ - E)) (hA₀ : IsUnit A₀)
    (ℓ : X →L[ℂ] ℂ) (w : X) :
    ‖(1 - ℓ (Ring.inverse (A₀ - E) w)) - (1 - ℓ (Ring.inverse A₀ w))‖ ≤
      ‖ℓ‖ * (‖Ring.inverse (A₀ - E)‖ * ‖E‖ * ‖Ring.inverse A₀‖) * ‖w‖ := by
  -- the resolvent identity `A⁻¹ - A₀⁻¹ = A⁻¹EA₀⁻¹`
  have hid : Ring.inverse (A₀ - E) - Ring.inverse A₀ =
      Ring.inverse (A₀ - E) * E * Ring.inverse A₀ := by
    obtain ⟨U, hU⟩ := hA
    obtain ⟨U₀, hU₀⟩ := hA₀
    rw [← hU, ← hU₀, Ring.inverse_unit, Ring.inverse_unit]
    have h1 : (E : X →L[ℂ] X) = (U₀ : X →L[ℂ] X) - (U : X →L[ℂ] X) := by rw [hU, hU₀]; abel
    rw [h1, mul_sub, sub_mul, mul_assoc ((U⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) (U₀ : X →L[ℂ] X),
      Units.mul_inv, mul_one, Units.inv_mul, one_mul]
  have e : (1 - ℓ (Ring.inverse (A₀ - E) w)) - (1 - ℓ (Ring.inverse A₀ w)) =
      -ℓ ((Ring.inverse (A₀ - E) - Ring.inverse A₀) w) := by
    rw [ContinuousLinearMap.sub_apply, map_sub]; ring
  rw [e, norm_neg, hid]
  calc ‖ℓ ((Ring.inverse (A₀ - E) * E * Ring.inverse A₀) w)‖
      ≤ ‖ℓ‖ * ‖(Ring.inverse (A₀ - E) * E * Ring.inverse A₀) w‖ := ℓ.le_opNorm _
    _ ≤ ‖ℓ‖ * (‖Ring.inverse (A₀ - E) * E * Ring.inverse A₀‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ ‖ℓ‖ * ((‖Ring.inverse (A₀ - E)‖ * ‖E‖ * ‖Ring.inverse A₀‖) * ‖w‖) := by
        gcongr
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
          (norm_nonneg _))
    _ = ‖ℓ‖ * (‖Ring.inverse (A₀ - E)‖ * ‖E‖ * ‖Ring.inverse A₀‖) * ‖w‖ := by ring

/-- **Theorem `lowv4:theorem`, the characteristic values.** Let `S(b) = S₀(b) + ℓ_b ⊗ w + E(b)`
be a holomorphic family on an open `Ω` with `I - S₀(b) - E(b)` invertible, and suppose the
characteristic scalar `φ(b) = 1 - ℓ_b((I - S₀(b) - E(b))⁻¹w)` is within `‖κ‖/200` of the frame
quadratic `κ(1 - b)(1 - 2b)` on `Ω`, which contains the closed discs of radius `1/8` about `1` and
`1/2`. Then `I - S(b)` fails to be invertible at exactly one point of each disc of radius `1/16`
about `1` and `1/2` (where `φ` has a simple zero) and nowhere else in `Ω`. -/
theorem frame_charValues {Ω : Set ℂ} (hΩ : IsOpen Ω) {S S₀ E : ℂ → X →L[ℂ] X}
    {L : ℂ → X →L[ℂ] ℂ} {w : X} (hS : ∀ b, S b = S₀ b + (L b).smulRight w + E b)
    (hA : DifferentiableOn ℂ (fun b => 1 - S₀ b - E b) Ω)
    (hAu : ∀ b ∈ Ω, IsUnit (1 - S₀ b - E b)) (hL : DifferentiableOn ℂ L Ω)
    {κ : ℂ} (hκ : κ ≠ 0) {ε : ℝ} (hε : ε ≤ ‖κ‖ / 200)
    (hclose : ∀ b ∈ Ω, ‖(1 - L b (Ring.inverse (1 - S₀ b - E b) w)) -
      κ * ((1 - b) * (1 - 2 * b))‖ ≤ ε)
    (h1 : closedBall (1 : ℂ) (1 / 8) ⊆ Ω) (h2 : closedBall (1 / 2 : ℂ) (1 / 8) ⊆ Ω) :
    (∃! u, u ∈ ball (1 : ℂ) (1 / 16) ∧ ¬ IsUnit (1 - S u)) ∧
      (∃! u, u ∈ ball (1 / 2 : ℂ) (1 / 16) ∧ ¬ IsUnit (1 - S u)) ∧
      (∀ b ∈ Ω, ¬ IsUnit (1 - S b) → b ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16)) := by
  set φ : ℂ → ℂ := fun b => 1 - L b (Ring.inverse (1 - S₀ b - E b) w) with hφ
  have hφd : DifferentiableOn ℂ φ Ω :=
    charScalar_differentiableOn hA hAu hL (differentiableOn_const w)
  have hiff : ∀ b ∈ Ω, ¬ IsUnit (1 - S b) ↔ φ b = 0 := fun b hb =>
    charValue_iff (L b) w (hS b) (hAu b hb)
  obtain ⟨e1, e2, -, hout⟩ := frame_root_count hΩ hφd hκ hε hclose h1 h2
  have hb1 : ball (1 : ℂ) (1 / 16) ⊆ Ω :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans h1
  have hb2 : ball (1 / 2 : ℂ) (1 / 16) ⊆ Ω :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans h2
  refine ⟨?_, ?_, fun b hb hnb => hout b hb ((hiff b hb).mp hnb)⟩
  · obtain ⟨u, ⟨hu, hφu⟩, huniq⟩ := e1
    exact ⟨u, ⟨hu, (hiff u (hb1 hu)).mpr hφu⟩, fun v ⟨hv, hnv⟩ =>
      huniq v ⟨hv, (hiff v (hb1 hv)).mp hnv⟩⟩
  · obtain ⟨u, ⟨hu, hφu⟩, huniq⟩ := e2
    exact ⟨u, ⟨hu, (hiff u (hb2 hu)).mpr hφu⟩, fun v ⟨hv, hnv⟩ =>
      huniq v ⟨hv, (hiff v (hb2 hv)).mp hnv⟩⟩

end ThermoBlowup
