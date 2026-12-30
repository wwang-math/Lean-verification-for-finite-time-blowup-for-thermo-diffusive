/-
Copyright (c) 2026. All rights reserved.

# Rank-one Riesz projections at simple zeros of the Schur scalar

For `T = I - S` with the Schur block `B = QTQ + P` invertible (`P = e⟨e,·⟩`, `Q = I - P`), the
block factorization of `LowSchur.lean` gives the exact inverse

`T⁻¹ = (1 - DTP)D(1 - PTD) + s⁻¹(1 - DTP)P(1 - PTD)`,  `D = B⁻¹Q`,

whose singular part is `s⁻¹` times an operator of rank at most one (`schur_inverse_formula`).
At a simple zero `z₀` of the Schur scalar `s(z)` of a holomorphic family, the Cauchy integral
formula computes the contour integral of `F(z) + s(z)⁻¹G(z)` as `2πi·s'(z₀)⁻¹G(z₀)`
(`circleIntegral_simple_pole`). Hence, if a resolvent `R(z) = (z - T)⁻¹` is, near a circle,
`𝓐(z) + 𝔅(z)(I - S(z))⁻¹ℭ(z)` with holomorphic `𝓐, 𝔅, ℭ, S`, its Riesz projection about the
characteristic value `z₀` has rank at most one, and exactly one when `z₀` is an eigenvalue
(`rieszP_rank_one_of_schur`): the identification of the ranks in Corollary
`lowv4:coupled-spectrum`.
-/
import ThermoBlowup.LowSchur
import ThermoBlowup.RieszProj

open Complex Metric Set Filter Topology
open scoped Real InnerProductSpace

namespace ThermoBlowup

/-! ### The Cauchy integral at a simple zero -/

section SimplePole

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **The contour integral at a simple zero**: if `f`, `g`, `s` are holomorphic on a
neighbourhood of the closed disc, `s` vanishes in the disc only at `z₀`, simply, then
`∮(f + s⁻¹g) = 2πi·s'(z₀)⁻¹g(z₀)`. -/
theorem circleIntegral_simple_pole {f g : ℂ → F} {s : ℂ → ℂ} {c z₀ : ℂ} {r : ℝ} {V : Set ℂ}
    (hV : IsOpen V) (hcV : closedBall c r ⊆ V) (hf : DifferentiableOn ℂ f V)
    (hg : DifferentiableOn ℂ g V) (hs : DifferentiableOn ℂ s V) (hz₀ : z₀ ∈ ball c r)
    (hs0 : s z₀ = 0) (hs' : deriv s z₀ ≠ 0)
    (hsne : ∀ z ∈ closedBall c r, z ≠ z₀ → s z ≠ 0) :
    (∮ z in C(c, r), (f z + (s z)⁻¹ • g z)) = (2 * π * I : ℂ) • ((deriv s z₀)⁻¹ • g z₀) := by
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (mem_ball.mp hz₀)
  have hz₀V : z₀ ∈ V := hcV (ball_subset_closedBall hz₀)
  set σ := dslope s z₀ with hσdef
  have hσd : DifferentiableOn ℂ σ V := (differentiableOn_dslope (hV.mem_nhds hz₀V)).mpr hs
  have hσ0 : σ z₀ = deriv s z₀ := dslope_same s z₀
  have hsσ : ∀ z, z ≠ z₀ → s z = (z - z₀) * σ z := by
    intro z hz
    rw [hσdef, dslope_of_ne s hz, slope_def_field, hs0, sub_zero]
    field_simp [sub_ne_zero.mpr hz]
  have hσne : ∀ z ∈ closedBall c r, σ z ≠ 0 := by
    intro z hz
    by_cases h : z = z₀
    · rw [h, hσ0]; exact hs'
    · intro h0
      have := hsσ z h
      rw [h0, mul_zero] at this
      exact hsne z hz h this
  set k : ℂ → F := fun z => (σ z)⁻¹ • g z with hk
  have hkd : DiffContOnCl ℂ k (ball c r) := by
    refine ⟨?_, ?_⟩
    · intro z hz
      have hzV : z ∈ V := hcV (ball_subset_closedBall hz)
      have hσz : σ z ≠ 0 := hσne z (ball_subset_closedBall hz)
      exact (((hσd.differentiableAt (hV.mem_nhds hzV)).inv hσz).smul
        (hg.differentiableAt (hV.mem_nhds hzV))).differentiableWithinAt
    · rw [closure_ball c hr.ne']
      intro z hz
      have hzV : z ∈ V := hcV hz
      exact (((hσd.differentiableAt (hV.mem_nhds hzV)).continuousAt.inv₀ (hσne z hz)).smul
        (hg.differentiableAt (hV.mem_nhds hzV)).continuousAt).continuousWithinAt
  have hcauchy := hkd.circleIntegral_sub_inv_smul hz₀
  have hf0 : (∮ z in C(c, r), f z) = 0 := by
    refine circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
      (hf.continuousOn.mono hcV) (fun z hz => ?_)
    exact hf.differentiableAt (hV.mem_nhds (hcV (ball_subset_closedBall hz.1)))
  have hsphere : ∀ z ∈ sphere c r, z ≠ z₀ := by
    intro z hz h
    rw [h, mem_sphere] at hz
    have := mem_ball.mp hz₀
    linarith
  have hEq : EqOn (fun z => f z + (s z)⁻¹ • g z) (fun z => f z + (z - z₀)⁻¹ • k z)
      (sphere c r) := by
    intro z hz
    simp only [hk]
    rw [hsσ z (hsphere z hz), mul_inv, mul_smul]
  rw [circleIntegral.integral_congr hr.le hEq]
  have hi1 : CircleIntegrable f c r :=
    (hf.continuousOn.mono (sphere_subset_closedBall.trans hcV)).circleIntegrable hr.le
  have hi2 : CircleIntegrable (fun z => (z - z₀)⁻¹ • k z) c r := by
    refine ContinuousOn.circleIntegrable hr.le ?_
    refine ContinuousOn.smul ?_ (hkd.continuousOn.mono ?_)
    · exact (continuousOn_id.sub continuousOn_const).inv₀
        (fun z hz => sub_ne_zero.mpr (hsphere z hz))
    · rw [closure_ball c hr.ne']; exact sphere_subset_closedBall
  rw [circleIntegral.integral_add hi1 hi2, hf0, zero_add, hcauchy]
  simp only [hk, hσ0]

end SimplePole

/-! ### The Schur inverse formula -/

section SchurFormula

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {e : H} (he : ⟪e, e⟫_ℂ = 1)
include he

/-- **The Schur inverse formula**: with `B = QTQ + P` invertible and `s ≠ 0`,
`T⁻¹ = (1 - DTP)D(1 - PTD) + s⁻¹(1 - DTP)P(1 - PTD)`. -/
theorem schur_inverse_formula {T : H →L[ℂ] H} (hB : IsUnit (schurB e T)) (hs : schurS e T ≠ 0) :
    IsUnit T ∧ Ring.inverse T = schurF e T + (schurS e T)⁻¹ • schurG e T := by
  set P := projE e with hPdef
  set Q : H →L[ℂ] H := 1 - P with hQdef
  set B := Q * T * Q + P with hBdef
  have hBB : schurB e T = B := rfl
  rw [hBB] at hB
  have hPP : P * P = P := projE_idem he
  have hQQ : Q * Q = Q := by rw [hQdef, sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]
  have hPQ : P * Q = 0 := by rw [hQdef, mul_sub, mul_one, hPP, sub_self]
  have hQP : Q * P = 0 := by rw [hQdef, sub_mul, one_mul, hPP, sub_self]
  have hBP : B * P = P := by
    rw [hBdef, add_mul, mul_assoc (Q * T), hQP, mul_zero, zero_add, hPP]
  have hPB : P * B = P := by
    rw [hBdef, mul_add, ← mul_assoc, ← mul_assoc, hPQ, zero_mul, zero_mul, zero_add, hPP]
  have hBQ : B * Q = Q * T * Q := by
    rw [hBdef, add_mul, mul_assoc (Q * T), hQQ, hPQ, add_zero]
  have hQB : Q * B = Q * T * Q := by
    rw [hBdef, mul_add, ← mul_assoc, ← mul_assoc, hQQ, hQP, add_zero]
  obtain ⟨Bu, hBu⟩ := hB
  set Bi : H →L[ℂ] H := Ring.inverse B with hBidef
  have hBi : Bi = ((Bu⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := by
    rw [hBidef, ← hBu, Ring.inverse_unit]
  have hBiB : Bi * B = 1 := by rw [hBi, ← hBu, Units.inv_mul]
  have hBBi : B * Bi = 1 := by rw [hBi, ← hBu, Units.mul_inv]
  have hBiP : Bi * P = P := by
    calc Bi * P = Bi * (B * P) := by rw [hBP]
      _ = P := by rw [← mul_assoc, hBiB, one_mul]
  have hPBi : P * Bi = P := by
    calc P * Bi = (P * B) * Bi := by rw [hPB]
      _ = P := by rw [mul_assoc, hBBi, mul_one]
  have hBiQ : Bi * Q = Q * Bi := by
    calc Bi * Q = Bi * Q * (B * Bi) := by rw [hBBi, mul_one]
      _ = Bi * (Q * B) * Bi := by noncomm_ring
      _ = Bi * (B * Q) * Bi := by rw [hQB, hBQ]
      _ = (Bi * B) * Q * Bi := by noncomm_ring
      _ = Q * Bi := by rw [hBiB, one_mul]
  set D := Bi * Q with hDdef
  have hDD : schurD e T = D := rfl
  have hQD : Q * D = D := by rw [hDdef, ← mul_assoc, ← hBiQ, mul_assoc, hQQ]
  have hDQ : D * Q = D := by rw [hDdef, mul_assoc, hQQ]
  have hPD : P * D = 0 := by rw [hDdef, ← mul_assoc, hPBi, hPQ]
  have hDP : D * P = 0 := by rw [hDdef, mul_assoc, hQP, mul_zero]
  have hDQTQ : D * (Q * T * Q) = Q := by
    calc D * (Q * T * Q) = Bi * ((Q * Q) * T * Q) := by rw [hDdef]; noncomm_ring
      _ = Bi * (B * Q) := by rw [hQQ, hBQ]
      _ = Q := by rw [← mul_assoc, hBiB, one_mul]
  have hQTQD : (Q * T * Q) * D = Q := by
    calc (Q * T * Q) * D = (Q * B) * Bi * Q := by rw [hQB, hDdef]; noncomm_ring
      _ = Q * (B * Bi) * Q := by noncomm_ring
      _ = Q := by rw [hBBi, mul_one, hQQ]
  set s : ℂ := ⟪e, T e⟫_ℂ - ⟪e, T (Bi (Q (T e)))⟫_ℂ with hsdef
  have hss : schurS e T = s := rfl
  have hsP : P * (T - T * D * T) * P = s • P := by
    rw [projE_sandwich he]
    congr 1
    rw [hsdef, ContinuousLinearMap.sub_apply, inner_sub_right]
    simp only [ContinuousLinearMap.mul_apply, hDdef]
  have hfac : T = (1 + P * T * D) * (s • P + Q * T * Q) * (1 + D * T * P) := by
    have hPQ1 : P + Q = 1 := by rw [hQdef]; abel
    have hT : T = (P + Q) * T * (P + Q) := by rw [hPQ1, one_mul, mul_one]
    have hsP' : s • P = P * T * P - P * T * D * T * P := by
      rw [← hsP]; noncomm_ring
    have e1 : (s • P + Q * T * Q) * (1 + D * T * P) = s • P + Q * T * Q + Q * T * P := by
      have k1 : s • P * (D * T * P) = 0 := by
        rw [smul_mul_assoc, ← mul_assoc, ← mul_assoc, hPD, zero_mul, zero_mul, smul_zero]
      have k2 : Q * T * Q * (D * T * P) = Q * T * P := by
        rw [← mul_assoc, ← mul_assoc, hQTQD]
      rw [mul_add, mul_one, add_mul, k1, k2]; abel
    have e2 : (1 + P * T * D) * (s • P + Q * T * Q + Q * T * P) =
        s • P + Q * T * Q + Q * T * P + P * T * Q + P * T * D * T * P := by
      have k1 : P * T * D * (s • P) = 0 := by
        rw [mul_smul_comm, mul_assoc, hDP, mul_zero, smul_zero]
      have k2 : P * T * D * (Q * T * Q) = P * T * Q := by
        rw [mul_assoc, hDQTQ]
      have k3 : P * T * D * (Q * T * P) = P * T * D * T * P := by
        rw [show P * T * D * (Q * T * P) = P * T * (D * Q) * T * P by noncomm_ring, hDQ]
      rw [one_add_mul, mul_add, mul_add, k1, k2, k3]; abel
    rw [mul_assoc, e1, e2, hsP']
    conv_lhs => rw [hT]
    noncomm_ring
  set X : H →L[ℂ] H := (1 - D * T * P) * (s⁻¹ • P + D) * (1 - P * T * D) with hXdef
  have hUU : (1 + P * T * D) * (1 - P * T * D) = 1 ∧ (1 - P * T * D) * (1 + P * T * D) = 1 := by
    have h0 : P * T * D * (P * T * D) = 0 := by
      rw [show P * T * D * (P * T * D) = P * T * (D * P) * T * D by noncomm_ring, hDP]
      noncomm_ring
    constructor
    · rw [show (1 + P * T * D) * (1 - P * T * D) = 1 - P * T * D * (P * T * D) by noncomm_ring,
        h0, sub_zero]
    · rw [show (1 - P * T * D) * (1 + P * T * D) = 1 - P * T * D * (P * T * D) by noncomm_ring,
        h0, sub_zero]
  have hVV : (1 + D * T * P) * (1 - D * T * P) = 1 ∧ (1 - D * T * P) * (1 + D * T * P) = 1 := by
    have h0 : D * T * P * (D * T * P) = 0 := by
      rw [show D * T * P * (D * T * P) = D * T * (P * D) * T * P by noncomm_ring, hPD]
      noncomm_ring
    constructor
    · rw [show (1 + D * T * P) * (1 - D * T * P) = 1 - D * T * P * (D * T * P) by noncomm_ring,
        h0, sub_zero]
    · rw [show (1 - D * T * P) * (1 + D * T * P) = 1 - D * T * P * (D * T * P) by noncomm_ring,
        h0, sub_zero]
  have hs' : s ≠ 0 := hs
  have hMM : (s • P + Q * T * Q) * (s⁻¹ • P + D) = 1 ∧
      (s⁻¹ • P + D) * (s • P + Q * T * Q) = 1 := by
    constructor
    · have k1 : s • P * (s⁻¹ • P) = P := by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hs', one_smul, hPP]
      have k2 : s • P * D = 0 := by rw [smul_mul_assoc, hPD, smul_zero]
      have k3 : Q * T * Q * (s⁻¹ • P) = 0 := by
        rw [mul_smul_comm, mul_assoc, hQP, mul_zero, smul_zero]
      rw [add_mul, mul_add, mul_add, k1, k2, k3, hQTQD, hQdef]; abel
    · have k1 : s⁻¹ • P * (s • P) = P := by
        rw [smul_mul_smul_comm, inv_mul_cancel₀ hs', one_smul, hPP]
      have k2 : s⁻¹ • P * (Q * T * Q) = 0 := by
        rw [smul_mul_assoc, ← mul_assoc, ← mul_assoc, hPQ, zero_mul, zero_mul, smul_zero]
      have k3 : D * (s • P) = 0 := by rw [mul_smul_comm, hDP, smul_zero]
      rw [add_mul, mul_add, mul_add, k1, k2, k3, hDQTQ, hQdef]; abel
  have hTX : T * X = 1 := by
    have hf := congrArg (fun Y : H →L[ℂ] H => Y * X) hfac
    rw [hf, hXdef]
    calc (1 + P * T * D) * (s • P + Q * T * Q) * (1 + D * T * P) *
          ((1 - D * T * P) * (s⁻¹ • P + D) * (1 - P * T * D)) =
        (1 + P * T * D) * (s • P + Q * T * Q) * ((1 + D * T * P) * (1 - D * T * P)) *
          (s⁻¹ • P + D) * (1 - P * T * D) := by noncomm_ring
      _ = (1 + P * T * D) * ((s • P + Q * T * Q) * (s⁻¹ • P + D)) * (1 - P * T * D) := by
          rw [hVV.1]; noncomm_ring
      _ = 1 := by rw [hMM.1, mul_one, hUU.1]
  have hXT : X * T = 1 := by
    have hf := congrArg (fun Y : H →L[ℂ] H => X * Y) hfac
    rw [hf, hXdef]
    calc (1 - D * T * P) * (s⁻¹ • P + D) * (1 - P * T * D) *
          ((1 + P * T * D) * (s • P + Q * T * Q) * (1 + D * T * P)) =
        (1 - D * T * P) * (s⁻¹ • P + D) * ((1 - P * T * D) * (1 + P * T * D)) *
          (s • P + Q * T * Q) * (1 + D * T * P) := by noncomm_ring
      _ = (1 - D * T * P) * ((s⁻¹ • P + D) * (s • P + Q * T * Q)) * (1 + D * T * P) := by
          rw [hUU.2]; noncomm_ring
      _ = 1 := by rw [hMM.2, mul_one, hVV.2]
  have hu : IsUnit T := ⟨⟨T, X, hTX, hXT⟩, rfl⟩
  have hinv : Ring.inverse T = X := by
    calc Ring.inverse T = Ring.inverse T * (T * X) := by rw [hTX, mul_one]
      _ = (Ring.inverse T * T) * X := by rw [mul_assoc]
      _ = X := by rw [Ring.inverse_mul_cancel T hu, one_mul]
  refine ⟨hu, ?_⟩
  rw [hinv, hss]
  show (1 - D * T * P) * (s⁻¹ • P + D) * (1 - P * T * D) =
    (1 - D * T * P) * D * (1 - P * T * D) + s⁻¹ • ((1 - D * T * P) * P * (1 - P * T * D))
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, add_comm]

omit he in
/-- The rank-one part is `x ↦ ⟨e, (1 - PTD)x⟩(1 - DTP)e`. -/
lemma schurG_apply (T : H →L[ℂ] H) (x : H) :
    schurG e T x = ⟪e, (1 - projE e * T * schurD e T) x⟫_ℂ •
      ((1 - schurD e T * T * projE e) e) := by
  simp only [schurG, ContinuousLinearMap.mul_apply, projE_apply, map_smul]

end SchurFormula

/-! ### Holomorphy of the Schur data -/

section SchurHolo

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {e : H} {S : ℂ → H →L[ℂ] H} {V : Set ℂ}

/-- The Schur data of `T(z) = I - S(z)` are holomorphic where `S` is and the Schur block is
invertible. -/
theorem schur_data_differentiableOn (hS : DifferentiableOn ℂ S V)
    (hB : ∀ z ∈ V, IsUnit (schurB e (1 - S z))) :
    DifferentiableOn ℂ (fun z => schurS e (1 - S z)) V ∧
      DifferentiableOn ℂ (fun z => schurF e (1 - S z)) V ∧
      DifferentiableOn ℂ (fun z => schurG e (1 - S z)) V := by
  have hT : DifferentiableOn ℂ (fun z => (1 : H →L[ℂ] H) - S z) V :=
    (differentiableOn_const _).sub hS
  have hBd : DifferentiableOn ℂ (fun z => schurB e (1 - S z)) V := by
    have h1 : DifferentiableOn ℂ (fun z => (1 - projE e) * ((1 : H →L[ℂ] H) - S z)) V :=
      (differentiableOn_const (1 - projE e)).mul hT
    have h2 : DifferentiableOn ℂ
        (fun z => (1 - projE e) * ((1 : H →L[ℂ] H) - S z) * (1 - projE e)) V :=
      h1.mul (differentiableOn_const (1 - projE e))
    exact h2.add (differentiableOn_const (projE e))
  have hBi : DifferentiableOn ℂ (fun z => Ring.inverse (schurB e (1 - S z))) V :=
    hBd.inverse hB
  have hD : DifferentiableOn ℂ (fun z => schurD e (1 - S z)) V := by
    have h1 : DifferentiableOn ℂ
        (fun z => Ring.inverse (schurB e (1 - S z)) * (1 - projE e)) V :=
      hBi.mul (differentiableOn_const (1 - projE e))
    exact h1
  have k1 : DifferentiableOn ℂ (fun z => schurD e (1 - S z) * (1 - S z)) V := hD.mul hT
  have k2 : DifferentiableOn ℂ (fun z => schurD e (1 - S z) * (1 - S z) * projE e) V :=
    k1.mul (differentiableOn_const (projE e))
  have k3 : DifferentiableOn ℂ (fun z => 1 - schurD e (1 - S z) * (1 - S z) * projE e) V :=
    (differentiableOn_const (1 : H →L[ℂ] H)).sub k2
  have k4 : DifferentiableOn ℂ (fun z => projE e * (1 - S z)) V :=
    (differentiableOn_const (projE e)).mul hT
  have k5 : DifferentiableOn ℂ (fun z => projE e * (1 - S z) * schurD e (1 - S z)) V :=
    k4.mul hD
  have k6 : DifferentiableOn ℂ (fun z => 1 - projE e * (1 - S z) * schurD e (1 - S z)) V :=
    (differentiableOn_const (1 : H →L[ℂ] H)).sub k5
  refine ⟨?_, ?_, ?_⟩
  · have hTe : DifferentiableOn ℂ (fun z => ((1 : H →L[ℂ] H) - S z) e) V :=
      hT.clm_apply (differentiableOn_const e)
    have h3 : DifferentiableOn ℂ (fun z => ((1 : H →L[ℂ] H) - S z)
        (Ring.inverse (schurB e (1 - S z)) ((1 - projE e) ((1 - S z) e)))) V :=
      hT.clm_apply (hBi.clm_apply ((differentiableOn_const _).clm_apply hTe))
    have k : (fun z => schurS e (1 - S z)) = fun z => innerSL ℂ e (((1 : H →L[ℂ] H) - S z) e) -
        innerSL ℂ e (((1 : H →L[ℂ] H) - S z)
          (Ring.inverse (schurB e (1 - S z)) ((1 - projE e) ((1 - S z) e)))) := by
      funext z; simp only [schurS, innerSL_apply_apply]
    rw [k]
    exact ((differentiableOn_const (innerSL ℂ e)).clm_apply hTe).sub
      ((differentiableOn_const (innerSL ℂ e)).clm_apply h3)
  · have h : DifferentiableOn ℂ (fun z => (1 - schurD e (1 - S z) * (1 - S z) * projE e) *
        schurD e (1 - S z) * (1 - projE e * (1 - S z) * schurD e (1 - S z))) V :=
      (k3.mul hD).mul k6
    exact h
  · have h : DifferentiableOn ℂ (fun z => (1 - schurD e (1 - S z) * (1 - S z) * projE e) *
        projE e * (1 - projE e * (1 - S z) * schurD e (1 - S z))) V :=
      (k3.mul (differentiableOn_const (projE e))).mul k6
    exact h

end SchurHolo

/-! ### Rank-one Riesz projections -/

section RankOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The range of an operator of the form `x ↦ φ(x)w` lies in the span of `w`. -/
lemma range_le_span_of_eq_smul (L : E →L[ℂ] E) (w : E) (φ : E → ℂ) (h : ∀ x, L x = φ x • w) :
    LinearMap.range (L : E →ₗ[ℂ] E) ≤ Submodule.span ℂ {w} := by
  rintro y ⟨x, rfl⟩
  rw [ContinuousLinearMap.coe_coe, h x]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- An operator of the form `x ↦ φ(x)w` has rank at most one. -/
lemma finrank_range_le_one_of_eq_smul (L : E →L[ℂ] E) (w : E) (φ : E → ℂ)
    (h : ∀ x, L x = φ x • w) :
    Module.finrank ℂ (LinearMap.range (L : E →ₗ[ℂ] E)) ≤ 1 := by
  have hle := range_le_span_of_eq_smul L w φ h
  calc Module.finrank ℂ (LinearMap.range (L : E →ₗ[ℂ] E)) ≤
      Module.finrank ℂ (Submodule.span ℂ ({w} : Set E)) := Submodule.finrank_mono hle
    _ ≤ 1 := (finrank_span_le_card ({w} : Set E)).trans (by simp)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}

/-- **The Riesz projection about a simple zero of the Schur scalar has rank one**: suppose that on
a circle `C(c, r)` in the resolvent set, `R(z) = 𝓐(z) + 𝔅(z)(I - S(z))⁻¹ℭ(z)` with `𝓐, 𝔅, ℭ, S`
holomorphic on a neighbourhood `V` of the closed disc, the Schur block of `I - S(z)` invertible
on `V`, and the Schur scalar `s(z)` vanishing in the closed disc only at `z₀`, simply. Then
`Π = (2πi)⁻¹∮R = s'(z₀)⁻¹𝔅(z₀)G(z₀)ℭ(z₀)` has rank at most one, and exactly one if `z₀` is an
eigenvalue of `T`. -/
theorem rieszP_rank_one_of_schur {c z₀ : ℂ} {r : ℝ} (H' : IsResolventOn T U R)
    (hRc : ContinuousOn R (sphere c r)) (hSU : sphere c r ⊆ U) {e : H} (he : ⟪e, e⟫_ℂ = 1)
    {S : ℂ → H →L[ℂ] H} {𝓐 : ℂ → E →L[ℂ] E} {𝔅 : ℂ → H →L[ℂ] E} {ℭ : ℂ → E →L[ℂ] H}
    {V : Set ℂ} (hV : IsOpen V) (hcV : closedBall c r ⊆ V) (hSd : DifferentiableOn ℂ S V)
    (h𝓐 : DifferentiableOn ℂ 𝓐 V) (h𝔅 : DifferentiableOn ℂ 𝔅 V) (hℭ : DifferentiableOn ℂ ℭ V)
    (hB : ∀ z ∈ V, IsUnit (schurB e (1 - S z))) (hz₀ : z₀ ∈ ball c r)
    (hs0 : schurS e (1 - S z₀) = 0) (hs' : deriv (fun z => schurS e (1 - S z)) z₀ ≠ 0)
    (hsne : ∀ z ∈ closedBall c r, z ≠ z₀ → schurS e (1 - S z) ≠ 0)
    (hrep : ∀ z ∈ sphere c r, R z = 𝓐 z + (𝔅 z).comp ((Ring.inverse (1 - S z)).comp (ℭ z))) :
    Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) ≤ 1 ∧
      ((∃ u : D, (u : E) ≠ 0 ∧ T u = z₀ • (u : E)) →
        Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) = 1) := by
  set σ : ℂ → ℂ := fun z => schurS e (1 - S z) with hσdef
  obtain ⟨hσd, hFd, hGd⟩ := schur_data_differentiableOn (e := e) hSd hB
  set f : ℂ → E →L[ℂ] E := fun z => 𝓐 z + (𝔅 z).comp ((schurF e (1 - S z)).comp (ℭ z))
    with hfdef
  set g : ℂ → E →L[ℂ] E := fun z => (𝔅 z).comp ((schurG e (1 - S z)).comp (ℭ z)) with hgdef
  have hfd : DifferentiableOn ℂ f V := h𝓐.add (h𝔅.clm_comp (hFd.clm_comp hℭ))
  have hgd : DifferentiableOn ℂ g V := h𝔅.clm_comp (hGd.clm_comp hℭ)
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (mem_ball.mp hz₀)
  have hsphere : ∀ z ∈ sphere c r, z ≠ z₀ := by
    intro z hz h
    rw [h, mem_sphere] at hz
    have := mem_ball.mp hz₀
    linarith
  have hEq : EqOn (fun z => (1 : ℂ) • R z) (fun z => f z + (σ z)⁻¹ • g z) (sphere c r) := by
    intro z hz
    have hzV : z ∈ V := hcV (sphere_subset_closedBall hz)
    have hsz : σ z ≠ 0 := hsne z (sphere_subset_closedBall hz) (hsphere z hz)
    obtain ⟨-, hinv⟩ := schur_inverse_formula he (hB z hzV) hsz
    simp only [one_smul, hfdef, hgdef]
    rw [hrep z hz, hinv, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, add_assoc]
  have hint : (∮ z in C(c, r), (1 : ℂ) • R z) =
      (2 * π * I : ℂ) • ((deriv σ z₀)⁻¹ • g z₀) := by
    rw [circleIntegral.integral_congr hr.le hEq]
    exact circleIntegral_simple_pole hV hcV hfd hgd hσd hz₀ hs0 hs' hsne
  have hP : rieszP R c r = (deriv σ z₀)⁻¹ • g z₀ := by
    rw [rieszP, cInt, hint, smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul]
  set w : E := (deriv σ z₀)⁻¹ • 𝔅 z₀ ((1 - schurD e (1 - S z₀) * (1 - S z₀) * projE e) e)
    with hwdef
  have hform : ∀ x, rieszP R c r x =
      ⟪e, (1 - projE e * (1 - S z₀) * schurD e (1 - S z₀)) (ℭ z₀ x)⟫_ℂ • w := by
    intro x
    rw [hP, hwdef]
    simp only [hgdef, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      schurG_apply, map_smul]
    rw [smul_comm]
  have hle := range_le_span_of_eq_smul _ w _ hform
  refine ⟨finrank_range_le_one_of_eq_smul _ w _ hform, fun ⟨u, hu0, hTu⟩ => ?_⟩
  have hPu : rieszP R c r u = u := rieszP_eigen_in H' hr.le hSU hRc u hTu (mem_ball.mp hz₀)
  haveI : FiniteDimensional ℂ (Submodule.span ℂ ({w} : Set E)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton w)
  haveI : FiniteDimensional ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) :=
    Submodule.finiteDimensional_of_le hle
  have hne : LinearMap.range (rieszP R c r : E →ₗ[ℂ] E) ≠ ⊥ := by
    intro h
    have hmem : (u : E) ∈ LinearMap.range (rieszP R c r : E →ₗ[ℂ] E) := ⟨u, hPu⟩
    rw [h, Submodule.mem_bot] at hmem
    exact hu0 hmem
  have h0 : Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) ≠ 0 := by
    intro h
    exact hne (Submodule.finrank_eq_zero.mp h)
  have h1 := finrank_range_le_one_of_eq_smul _ w _ hform
  omega

end RankOne

end ThermoBlowup
