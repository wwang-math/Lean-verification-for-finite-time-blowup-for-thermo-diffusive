/-
Copyright (c) 2026. All rights reserved.

# The Schur complement count of `lowv4:theorem`

With the normalized threshold eigenvector `e` (`S₀e = e`), `P = e⟨e,·⟩` and `Q = I - P`, an operator
`T` with `QTQ + P` invertible is invertible iff its Schur complement
`s = ⟨e,Te⟩ - ⟨e,T(QTQ + P)⁻¹QTe⟩` is nonzero (`schur_isUnit_iff`): the block factorization
`T = (1 + PTD)(sP + QTQ)(1 + DTP)`, `D = (QTQ + P)⁻¹Q`, has unipotent outer factors.  For
`T = I - S₀ - G` with `e` a two-sided eigenvector of `S₀`, `s = -⟨e,Ge⟩ - ⟨e,G(QTQ + P)⁻¹QGe⟩`
(`schur_scalar_eq`), so `|s + ⟨e,Ge⟩| ≤ 2‖(QTQ + P)⁻¹‖‖G‖²`; this is the paper's comparison of
the characteristic scalar with the frame quadratic, without inverting `I - S₀ - G`.
-/
import ThermoBlowup.RankOneReduction
import ThermoBlowup.LowOuterCoefficient
import Mathlib.Analysis.InnerProductSpace.Basic

open Complex Metric Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace ThermoBlowup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The rank-one projection `P_e = e⟨e,·⟩`. -/
noncomputable def projE (e : H) : H →L[ℂ] H := (innerSL ℂ e).smulRight e

lemma projE_apply (e x : H) : projE e x = ⟪e, x⟫_ℂ • e := by
  simp [projE]

/-- The Schur block `B = QTQ + P`. -/
noncomputable def schurB (e : H) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  (1 - projE e) * T * (1 - projE e) + projE e

/-- `D = B⁻¹Q`. -/
noncomputable def schurD (e : H) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  Ring.inverse (schurB e T) * (1 - projE e)

/-- The Schur scalar `s = ⟨e,Te⟩ - ⟨e,TB⁻¹QTe⟩`. -/
noncomputable def schurS (e : H) (T : H →L[ℂ] H) : ℂ :=
  ⟪e, T e⟫_ℂ - ⟪e, T (Ring.inverse (schurB e T) ((1 - projE e) (T e)))⟫_ℂ

/-- The regular part `(1 - DTP)D(1 - PTD)` of `T⁻¹`. -/
noncomputable def schurF (e : H) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  (1 - schurD e T * T * projE e) * schurD e T * (1 - projE e * T * schurD e T)

/-- The rank-one part `(1 - DTP)P(1 - PTD)` of `T⁻¹`. -/
noncomputable def schurG (e : H) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  (1 - schurD e T * T * projE e) * projE e * (1 - projE e * T * schurD e T)

lemma isUnit_one_add_of_sq_zero {R : Type*} [Ring R] {X : R} (h : X * X = 0) :
    IsUnit (1 + X) :=
  ⟨⟨1 + X, 1 - X, by rw [show (1 + X) * (1 - X) = 1 - X * X by noncomm_ring, h, sub_zero],
    by rw [show (1 - X) * (1 + X) = 1 - X * X by noncomm_ring, h, sub_zero]⟩, rfl⟩

section Schur

variable {e : H} (he : ⟪e, e⟫_ℂ = 1)
include he

lemma projE_idem : projE e * projE e = projE e := by
  ext x
  simp only [ContinuousLinearMap.mul_apply, projE_apply, inner_smul_right, he, mul_one]

lemma projE_sandwich (X : H →L[ℂ] H) :
    projE e * X * projE e = ⟪e, X e⟫_ℂ • projE e := by
  ext x
  simp only [ContinuousLinearMap.mul_apply, projE_apply, map_smul, inner_smul_right,
    ContinuousLinearMap.smul_apply, smul_smul]
  ring_nf

lemma projE_apply_self : projE e e = e := by
  rw [projE_apply, he, one_smul]

lemma one_sub_projE_self : (1 - projE e) e = 0 := by
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, projE_apply_self he, sub_self]

lemma e_ne_zero : e ≠ 0 := by
  intro h; rw [h, inner_zero_left] at he; exact zero_ne_one he

/-- **The Schur complement criterion.** If `B = QTQ + P` is invertible (`P = e⟨e,·⟩`,
`Q = I - P`), then `T` is invertible iff `s = ⟨e,Te⟩ - ⟨e,TB⁻¹QTe⟩ ≠ 0`. -/
theorem schur_isUnit_iff {T : H →L[ℂ] H}
    (hB : IsUnit ((1 - projE e) * T * (1 - projE e) + projE e)) :
    IsUnit T ↔ ⟪e, T e⟫_ℂ -
      ⟪e, T (Ring.inverse ((1 - projE e) * T * (1 - projE e) + projE e) ((1 - projE e) (T e)))⟫_ℂ
        ≠ 0 := by
  set P := projE e with hPdef
  set Q : H →L[ℂ] H := 1 - P with hQdef
  set B := Q * T * Q + P with hBdef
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
  -- the Schur scalar
  set s : ℂ := ⟪e, T e⟫_ℂ - ⟪e, T (Bi (Q (T e)))⟫_ℂ with hsdef
  have hsP : P * (T - T * D * T) * P = s • P := by
    rw [projE_sandwich he]
    congr 1
    rw [hsdef, ContinuousLinearMap.sub_apply, inner_sub_right]
    simp only [ContinuousLinearMap.mul_apply, hDdef]
  -- the factorization
  have hfac : T = (1 + P * T * D) * (s • P + Q * T * Q) * (1 + D * T * P) := by
    have hPQ1 : P + Q = 1 := by rw [hQdef]; abel
    have hT : T = (P + Q) * T * (P + Q) := by rw [hPQ1, one_mul, mul_one]
    have hsP' : s • P = P * T * P - P * T * D * T * P := by
      rw [← hsP]; noncomm_ring
    -- expand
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
  have hU : IsUnit (1 + P * T * D) := by
    have : P * T * D * (P * T * D) = 0 := by
      rw [show P * T * D * (P * T * D) = P * T * (D * P) * T * D by noncomm_ring, hDP]
      noncomm_ring
    exact isUnit_one_add_of_sq_zero this
  have hV : IsUnit (1 + D * T * P) := by
    have : D * T * P * (D * T * P) = 0 := by
      rw [show D * T * P * (D * T * P) = D * T * (P * D) * T * P by noncomm_ring, hPD]
      noncomm_ring
    exact isUnit_one_add_of_sq_zero this
  have hmid : IsUnit (s • P + Q * T * Q) ↔ s ≠ 0 := by
    constructor
    · intro hu hs0
      rw [hs0, zero_smul, zero_add] at hu
      obtain ⟨W, hW⟩ := hu
      have hQe : Q e = 0 := one_sub_projE_self he
      have hk : (Q * T * Q) e = 0 := by
        rw [ContinuousLinearMap.mul_apply, hQe, map_zero]
      have := congrArg (fun X : H →L[ℂ] H => X e) W.inv_mul
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at this
      rw [hW, hk, map_zero] at this
      exact e_ne_zero he this.symm
    · intro hs0
      refine ⟨⟨s • P + Q * T * Q, s⁻¹ • P + D, ?_, ?_⟩, rfl⟩
      · have k1 : s • P * (s⁻¹ • P) = P := by
          rw [smul_mul_smul_comm, mul_inv_cancel₀ hs0, one_smul, hPP]
        have k2 : s • P * D = 0 := by rw [smul_mul_assoc, hPD, smul_zero]
        have k3 : Q * T * Q * (s⁻¹ • P) = 0 := by
          rw [mul_smul_comm, mul_assoc, hQP, mul_zero, smul_zero]
        rw [add_mul, mul_add, mul_add, k1, k2, k3, hQTQD, hQdef]; abel
      · have k1 : s⁻¹ • P * (s • P) = P := by
          rw [smul_mul_smul_comm, inv_mul_cancel₀ hs0, one_smul, hPP]
        have k2 : s⁻¹ • P * (Q * T * Q) = 0 := by
          rw [smul_mul_assoc, ← mul_assoc, ← mul_assoc, hPQ, zero_mul, zero_mul, smul_zero]
        have k3 : D * (s • P) = 0 := by rw [mul_smul_comm, hDP, smul_zero]
        rw [add_mul, mul_add, mul_add, k1, k2, k3, hDQTQ, hQdef]; abel
  obtain ⟨Uu, hUu⟩ := hU
  obtain ⟨Vu, hVu⟩ := hV
  have hM : s • P + Q * T * Q = (↑Uu⁻¹ : H →L[ℂ] H) * T * ↑Vu⁻¹ := by
    conv_rhs => rw [hfac]
    rw [← hUu, ← hVu]
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv, mul_one]
  rw [← hmid]
  constructor
  · intro hT
    rw [hM]
    exact ((Units.isUnit Uu⁻¹).mul hT).mul (Units.isUnit Vu⁻¹)
  · intro hm
    rw [hfac, ← hUu, ← hVu]
    exact ((Units.isUnit Uu).mul hm).mul (Units.isUnit Vu)

/-- **The Schur scalar of `I - S₀ - G`**: for a two-sided eigenvector `e` of `S₀`
(`S₀e = e`, `⟨e,S₀y⟩ = ⟨e,y⟩`), `s = -⟨e,Ge⟩ - ⟨e,GB⁻¹QGe⟩`. -/
theorem schur_scalar_eq {S₀ G : H →L[ℂ] H} (hS₀e : S₀ e = e)
    (hS₀l : ∀ y, ⟪e, S₀ y⟫_ℂ = ⟪e, y⟫_ℂ) (Bi : H →L[ℂ] H) :
    ⟪e, (1 - S₀ - G) e⟫_ℂ - ⟪e, (1 - S₀ - G) (Bi ((1 - projE e) ((1 - S₀ - G) e)))⟫_ℂ =
      -⟪e, G e⟫_ℂ - ⟪e, G (Bi ((1 - projE e) (G e)))⟫_ℂ := by
  have hTe : (1 - S₀ - G) e = -G e := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hS₀e, sub_self,
      zero_sub]
  have hTl : ∀ y, ⟪e, (1 - S₀ - G) y⟫_ℂ = -⟪e, G y⟫_ℂ := by
    intro y
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_right,
      hS₀l, sub_self, zero_sub]
  rw [hTe, hTl]
  simp only [map_neg, inner_neg_right]
  ring

lemma norm_projE_le : ‖projE e‖ ≤ 1 := by
  have hn : ‖e‖ = 1 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) e
    rw [he] at h
    have h2 : (‖e‖ : ℂ) ^ 2 = 1 := h.symm
    have h3 : ‖e‖ ^ 2 = 1 := by exact_mod_cast h2
    nlinarith [norm_nonneg e]
  rw [projE, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, hn, mul_one]

lemma norm_one_sub_projE_le : ‖(1 : H →L[ℂ] H) - projE e‖ ≤ 2 := by
  calc ‖(1 : H →L[ℂ] H) - projE e‖ ≤ ‖(1 : H →L[ℂ] H)‖ + ‖projE e‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add ContinuousLinearMap.norm_id_le (norm_projE_le he)
    _ = 2 := by norm_num

/-- **The inverse through the Schur complement**: if `B = QTQ + P` is invertible and the
Schur scalar `s ≠ 0`, then `T` is invertible with
`‖T⁻¹‖ ≤ (1 + 2‖T‖‖B⁻¹‖)²(1/|s| + 2‖B⁻¹‖)`. -/
theorem schur_inverse_bound {T : H →L[ℂ] H}
    (hB : IsUnit ((1 - projE e) * T * (1 - projE e) + projE e))
    (hs : ⟪e, T e⟫_ℂ -
      ⟪e, T (Ring.inverse ((1 - projE e) * T * (1 - projE e) + projE e) ((1 - projE e) (T e)))⟫_ℂ
        ≠ 0) :
    IsUnit T ∧ ‖Ring.inverse T‖ ≤
      (1 + ‖T‖ * (2 * ‖Ring.inverse ((1 - projE e) * T * (1 - projE e) + projE e)‖)) ^ 2 *
        (1 / ‖⟪e, T e⟫_ℂ - ⟪e, T (Ring.inverse ((1 - projE e) * T * (1 - projE e) + projE e)
          ((1 - projE e) (T e)))⟫_ℂ‖ +
          2 * ‖Ring.inverse ((1 - projE e) * T * (1 - projE e) + projE e)‖) := by
  set P := projE e with hPdef
  set Q : H →L[ℂ] H := 1 - P with hQdef
  set B := Q * T * Q + P with hBdef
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
  -- the Schur scalar
  set s : ℂ := ⟪e, T e⟫_ℂ - ⟪e, T (Bi (Q (T e)))⟫_ℂ with hsdef
  have hsP : P * (T - T * D * T) * P = s • P := by
    rw [projE_sandwich he]
    congr 1
    rw [hsdef, ContinuousLinearMap.sub_apply, inner_sub_right]
    simp only [ContinuousLinearMap.mul_apply, hDdef]
  -- the factorization
  have hfac : T = (1 + P * T * D) * (s • P + Q * T * Q) * (1 + D * T * P) := by
    have hPQ1 : P + Q = 1 := by rw [hQdef]; abel
    have hT : T = (P + Q) * T * (P + Q) := by rw [hPQ1, one_mul, mul_one]
    have hsP' : s • P = P * T * P - P * T * D * T * P := by
      rw [← hsP]; noncomm_ring
    -- expand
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
  have hU : IsUnit (1 + P * T * D) := by
    have : P * T * D * (P * T * D) = 0 := by
      rw [show P * T * D * (P * T * D) = P * T * (D * P) * T * D by noncomm_ring, hDP]
      noncomm_ring
    exact isUnit_one_add_of_sq_zero this
  have hV : IsUnit (1 + D * T * P) := by
    have : D * T * P * (D * T * P) = 0 := by
      rw [show D * T * P * (D * T * P) = D * T * (P * D) * T * P by noncomm_ring, hPD]
      noncomm_ring
    exact isUnit_one_add_of_sq_zero this
  have hQn : ‖Q‖ ≤ 2 := norm_one_sub_projE_le he
  have hPn : ‖P‖ ≤ 1 := norm_projE_le he
  have hDn : ‖D‖ ≤ 2 * ‖Bi‖ := by
    calc ‖D‖ ≤ ‖Bi‖ * ‖Q‖ := norm_mul_le _ _
      _ ≤ ‖Bi‖ * 2 := mul_le_mul_of_nonneg_left hQn (norm_nonneg _)
      _ = 2 * ‖Bi‖ := by ring
  have hs' : s ≠ 0 := hs
  -- the explicit inverse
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
  have hMM : (s • P + Q * T * Q) * (s⁻¹ • P + D) = 1 ∧ (s⁻¹ • P + D) * (s • P + Q * T * Q) = 1 := by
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
  have hinv : Ring.inverse T = X := by
    have hu : IsUnit T := ⟨⟨T, X, hTX, hXT⟩, rfl⟩
    calc Ring.inverse T = Ring.inverse T * (T * X) := by rw [hTX, mul_one]
      _ = (Ring.inverse T * T) * X := by rw [mul_assoc]
      _ = X := by rw [Ring.inverse_mul_cancel T hu, one_mul]
  refine ⟨⟨⟨T, X, hTX, hXT⟩, rfl⟩, ?_⟩
  rw [hinv, hXdef]
  have hT1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have k1 : ‖(1 : H →L[ℂ] H) - D * T * P‖ ≤ 1 + ‖T‖ * (2 * ‖Bi‖) := by
    calc ‖(1 : H →L[ℂ] H) - D * T * P‖ ≤ ‖(1 : H →L[ℂ] H)‖ + ‖D * T * P‖ := norm_sub_le _ _
      _ ≤ 1 + ‖D‖ * ‖T‖ * ‖P‖ := by
          refine add_le_add hT1 ?_
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
            (norm_nonneg _))
      _ ≤ 1 + 2 * ‖Bi‖ * ‖T‖ * 1 := by gcongr
      _ = 1 + ‖T‖ * (2 * ‖Bi‖) := by ring
  have k2 : ‖(1 : H →L[ℂ] H) - P * T * D‖ ≤ 1 + ‖T‖ * (2 * ‖Bi‖) := by
    calc ‖(1 : H →L[ℂ] H) - P * T * D‖ ≤ ‖(1 : H →L[ℂ] H)‖ + ‖P * T * D‖ := norm_sub_le _ _
      _ ≤ 1 + ‖P‖ * ‖T‖ * ‖D‖ := by
          refine add_le_add hT1 ?_
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
            (norm_nonneg _))
      _ ≤ 1 + 1 * ‖T‖ * (2 * ‖Bi‖) := by gcongr
      _ = 1 + ‖T‖ * (2 * ‖Bi‖) := by ring
  have k3 : ‖s⁻¹ • P + D‖ ≤ 1 / ‖s‖ + 2 * ‖Bi‖ := by
    calc ‖s⁻¹ • P + D‖ ≤ ‖s⁻¹‖ * ‖P‖ + ‖D‖ := (norm_add_le _ _).trans (by rw [norm_smul])
      _ ≤ ‖s‖⁻¹ * 1 + 2 * ‖Bi‖ := by rw [norm_inv]; gcongr
      _ = 1 / ‖s‖ + 2 * ‖Bi‖ := by rw [mul_one, one_div]
  calc ‖(1 - D * T * P) * (s⁻¹ • P + D) * (1 - P * T * D)‖ ≤
      ‖(1 : H →L[ℂ] H) - D * T * P‖ * ‖s⁻¹ • P + D‖ * ‖(1 : H →L[ℂ] H) - P * T * D‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1 + ‖T‖ * (2 * ‖Bi‖)) * (1 / ‖s‖ + 2 * ‖Bi‖) * (1 + ‖T‖ * (2 * ‖Bi‖)) := by
        gcongr
    _ = (1 + ‖T‖ * (2 * ‖Bi‖)) ^ 2 * (1 / ‖s‖ + 2 * ‖Bi‖) := by ring

/-- `|s + ⟨e,Ge⟩| ≤ ‖G‖²‖B⁻¹‖‖Q‖`. -/
lemma schur_remainder_le (G Bi : H →L[ℂ] H) :
    ‖⟪e, G (Bi ((1 - projE e) (G e)))⟫_ℂ‖ ≤ ‖G‖ * ‖Bi‖ * 2 * ‖G‖ := by
  have hn : ‖e‖ = 1 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) e
    rw [he] at h
    have h2 : (‖e‖ : ℂ) ^ 2 = 1 := h.symm
    have h3 : ‖e‖ ^ 2 = 1 := by exact_mod_cast h2
    nlinarith [norm_nonneg e]
  have hGe : ‖G e‖ ≤ ‖G‖ := by have := G.le_opNorm e; rwa [hn, mul_one] at this
  calc ‖⟪e, G (Bi ((1 - projE e) (G e)))⟫_ℂ‖ ≤ ‖e‖ * ‖G (Bi ((1 - projE e) (G e)))‖ :=
        norm_inner_le_norm _ _
    _ ≤ 1 * (‖G‖ * (‖Bi‖ * (2 * ‖G‖))) := by
        rw [hn]
        refine mul_le_mul_of_nonneg_left ?_ zero_le_one
        refine (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        refine (Bi.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact ((1 - projE e).le_opNorm _).trans
          (mul_le_mul (norm_one_sub_projE_le he) hGe (norm_nonneg _) (by norm_num))
    _ = ‖G‖ * ‖Bi‖ * 2 * ‖G‖ := by ring

end Schur

/-- **Neumann perturbation of an invertible operator**: if `‖B₀⁻¹‖ ≤ M` and `M‖X‖ ≤ 1/2`, then
`B₀ - X` is invertible with `‖(B₀ - X)⁻¹‖ ≤ 2M`. -/
lemma neumann_inverse_bound {B₀ X : H →L[ℂ] H} (hB₀ : IsUnit B₀) {M : ℝ}
    (hM : ‖Ring.inverse B₀‖ ≤ M) (hX : M * ‖X‖ ≤ 1 / 2) :
    IsUnit (B₀ - X) ∧ ‖Ring.inverse (B₀ - X)‖ ≤ 2 * M := by
  obtain ⟨U, hU⟩ := hB₀
  have hUi : Ring.inverse B₀ = ((U⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := by
    rw [← hU, Ring.inverse_unit]
  set y : H →L[ℂ] H := ((U⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * X with hy
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) hM
  have hyn : ‖y‖ ≤ 1 / 2 := by
    calc ‖y‖ ≤ ‖((U⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ * ‖X‖ := norm_mul_le _ _
      _ ≤ M * ‖X‖ := by rw [← hUi]; exact mul_le_mul_of_nonneg_right hM (norm_nonneg _)
      _ ≤ 1 / 2 := hX
  have hy1 : ‖y‖ < 1 := by linarith
  have hfac : B₀ - X = ((U * Units.oneSub y hy1 : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := by
    rw [Units.val_mul, Units.val_oneSub, hy, mul_sub, mul_one, ← mul_assoc, Units.mul_inv,
      one_mul, hU]
  refine ⟨by rw [hfac]; exact Units.isUnit _, ?_⟩
  rw [hfac, Ring.inverse_unit, mul_inv_rev, Units.val_mul]
  have hgeo : ‖((Units.oneSub y hy1)⁻¹ : (H →L[ℂ] H)ˣ).val‖ ≤ 2 := by
    have h := tsum_geometric_le_of_norm_lt_one y hy1
    have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h2 : (1 - ‖y‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have : ((Units.oneSub y hy1)⁻¹ : (H →L[ℂ] H)ˣ).val = ∑' n : ℕ, y ^ n := rfl
    rw [this]; linarith
  calc ‖((Units.oneSub y hy1)⁻¹ : (H →L[ℂ] H)ˣ).val * ((U⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ ≤
      ‖((Units.oneSub y hy1)⁻¹ : (H →L[ℂ] H)ˣ).val‖ * ‖((U⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ :=
        norm_mul_le _ _
    _ ≤ 2 * M := by
        rw [← hUi]; exact mul_le_mul hgeo hM (norm_nonneg _) (by norm_num)

/-- **Quantitative injectivity from a derivative bound**: `‖f v - f u‖ ≥ (‖A‖ - δ)‖v - u‖` when
`‖f' - A‖ ≤ δ` on a convex set (mean value inequality for `f - A·id`). -/
theorem norm_sub_ge_of_deriv_near {f : ℂ → ℂ} {s : Set ℂ} (hs : Convex ℝ s)
    (hf : ∀ z ∈ s, DifferentiableAt ℂ f z) {A : ℂ} {δ : ℝ}
    (hd : ∀ z ∈ s, ‖deriv f z - A‖ ≤ δ) {u v : ℂ} (hu : u ∈ s) (hv : v ∈ s) :
    (‖A‖ - δ) * ‖v - u‖ ≤ ‖f v - f u‖ := by
  set k : ℂ → ℂ := fun z => f z - A * z with hk
  have hkd : ∀ z ∈ s, DifferentiableAt ℂ k z := fun z hz =>
    (hf z hz).sub (differentiableAt_id.const_mul A)
  have hkderiv : ∀ z ∈ s, deriv k z = deriv f z - A := by
    intro z hz
    have h : HasDerivAt k (deriv f z - A) z := by
      have := (hf z hz).hasDerivAt.sub ((hasDerivAt_id' z).const_mul A)
      convert this using 1; ring
    exact h.deriv
  have hb := hs.norm_image_sub_le_of_norm_deriv_le hkd
    (fun z hz => by rw [hkderiv z hz]; exact hd z hz) hu hv
  have e : k v - k u = (f v - f u) - A * (v - u) := by simp only [hk]; ring
  rw [e] at hb
  have h2 : ‖A * (v - u)‖ ≤ ‖f v - f u‖ + ‖(f v - f u) - A * (v - u)‖ := by
    calc ‖A * (v - u)‖ = ‖(f v - f u) - ((f v - f u) - A * (v - u))‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  rw [norm_mul] at h2
  rw [sub_mul]
  linarith

/-- The derivative of a function close to the frame quadratic, near a frame root `p`:
`‖f' - κ(4p - 3)‖ ≤ ‖κ‖/2` on the disc of radius `1/16` (Cauchy estimate). -/
theorem frame_deriv_near {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω)
    {κ : ℂ} {ε : ℝ} (hε : ε ≤ ‖κ‖ / 200)
    (hclose : ∀ b ∈ Ω, ‖f b - κ * ((1 - b) * (1 - 2 * b))‖ ≤ ε) {p : ℂ}
    (hsub : closedBall p (1 / 8) ⊆ Ω) :
    ∀ z ∈ ball p (1 / 16), ‖deriv f z - κ * (4 * p - 3)‖ ≤ ‖κ‖ / 2 := by
  set g : ℂ → ℂ := fun b => κ * ((1 - b) * (1 - 2 * b)) with hgdef
  have hgd : DifferentiableOn ℂ g Ω := by rw [hgdef]; fun_prop
  intro z hz
  have hz' : ‖z - p‖ < 1 / 16 := by rw [← dist_eq_norm]; exact mem_ball.mp hz
  have hcb : closedBall z (1 / 16) ⊆ Ω := by
    refine (closedBall_subset_closedBall' ?_).trans hsub
    rw [dist_eq_norm]; linarith
  have h1 := norm_deriv_sub_le hΩ hf hgd hclose (by norm_num : (0 : ℝ) < 1 / 16) hcb
  have h2 : deriv g z - κ * (4 * p - 3) = κ * (4 * (z - p)) := by
    rw [hgdef, deriv_frame_quadratic]; ring
  have h3 : ‖deriv g z - κ * (4 * p - 3)‖ ≤ ‖κ‖ / 4 := by
    rw [h2, norm_mul, norm_mul]
    have : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [this]; nlinarith [norm_nonneg κ]
  calc ‖deriv f z - κ * (4 * p - 3)‖ =
      ‖(deriv f z - deriv g z) + (deriv g z - κ * (4 * p - 3))‖ := by congr 1; ring
    _ ≤ ‖deriv f z - deriv g z‖ + ‖deriv g z - κ * (4 * p - 3)‖ := norm_add_le _ _
    _ ≤ ε / (1 / 16) + ‖κ‖ / 4 := add_le_add h1 h3
    _ ≤ ‖κ‖ / 2 := by
        have : ε / (1 / 16) = 16 * ε := by ring
        rw [this]; linarith [norm_nonneg κ]

/-- **Linear lower bound at a frame root**: if `f(u) = 0` in the disc of radius `1/16` about a
frame root `p`, then `‖f(b)‖ ≥ ‖κ‖‖b - u‖/2` on that disc (so the zero is simple, with a
quantitative bound). -/
theorem frame_root_lower {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω)
    {κ : ℂ} {ε : ℝ} (hε : ε ≤ ‖κ‖ / 200)
    (hclose : ∀ b ∈ Ω, ‖f b - κ * ((1 - b) * (1 - 2 * b))‖ ≤ ε) {p : ℂ} (hp : p = 1 ∨ p = 1 / 2)
    (hsub : closedBall p (1 / 8) ⊆ Ω) {u : ℂ} (hu : u ∈ ball p (1 / 16)) (hfu : f u = 0) :
    ∀ b ∈ ball p (1 / 16), ‖κ‖ / 2 * ‖b - u‖ ≤ ‖f b‖ := by
  intro b hb
  have hball_sub : ball p (1 / 16) ⊆ Ω := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by norm_num))).trans hsub
  have hdiffb : ∀ z ∈ ball p (1 / 16), DifferentiableAt ℂ f z := fun z hz =>
    hf.differentiableAt (hΩ.mem_nhds (hball_sub hz))
  have h := norm_sub_ge_of_deriv_near (convex_ball p (1 / 16)) hdiffb
    (frame_deriv_near hΩ hf hε hclose hsub) hu hb
  have hA : ‖κ * (4 * p - 3)‖ = ‖κ‖ := by
    rw [norm_mul]; rcases hp with rfl | rfl <;> norm_num
  rw [hA, hfu, sub_zero] at h
  have e : ‖κ‖ - ‖κ‖ / 2 = ‖κ‖ / 2 := by ring
  rw [e] at h
  exact h

/-- The frame quadratic off the two discs: `‖κ(1 - b)(1 - 2b)‖ ≥ ‖κ‖/128`. -/
lemma frame_quadratic_lower_off {κ b : ℂ}
    (hb : b ∉ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16)) :
    ‖κ‖ / 128 ≤ ‖κ * ((1 - b) * (1 - 2 * b))‖ := by
  simp only [mem_union, mem_ball, dist_eq_norm, not_or, not_lt] at hb
  rw [frame_quadratic_eq, norm_mul, norm_mul, norm_mul]
  have : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [this]
  have := mul_le_mul hb.1 hb.2 (by norm_num) (norm_nonneg _)
  nlinarith [norm_nonneg κ]

/-- **The location of a frame root**: a zero `u` of `f` in the disc of radius `1/16` about the
frame root `p`, with `‖κ(1 - u)(1 - 2u)‖ = ‖f(u) - κ(1 - u)(1 - 2u)‖ ≤ ε`, lies within
`8ε/(7‖κ‖)` of `p`. -/
lemma frame_root_location {κ u p : ℂ} (hκ : κ ≠ 0) (hp : p = 1 ∨ p = 1 / 2)
    (hu : u ∈ ball p (1 / 16)) {ε : ℝ} (hc : ‖κ * ((1 - u) * (1 - 2 * u))‖ ≤ ε) :
    ‖u - p‖ ≤ 8 * ε / (7 * ‖κ‖) := by
  have hκn : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  have hup : ‖u - p‖ < 1 / 16 := by rw [← dist_eq_norm]; exact mem_ball.mp hu
  rw [frame_quadratic_eq, norm_mul, norm_mul, norm_mul] at hc
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2] at hc
  rw [le_div_iff₀ (by positivity)]
  rcases hp with rfl | rfl
  · have hk : 7 / 16 ≤ ‖u - 1 / 2‖ := by
      have h4 : ‖(1 : ℂ) - 1 / 2‖ ≤ ‖u - 1 / 2‖ + ‖u - 1‖ := by
        calc ‖(1 : ℂ) - 1 / 2‖ = ‖(u - 1 / 2) - (u - 1)‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
      have h12 : ‖(1 : ℂ) - 1 / 2‖ = 1 / 2 := by norm_num
      linarith
    have := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 2 * ‖κ‖ * ‖u - 1‖)
    nlinarith
  · have hk : 7 / 16 ≤ ‖u - 1‖ := by
      have h4 : ‖(1 / 2 : ℂ) - 1‖ ≤ ‖u - 1‖ + ‖u - 1 / 2‖ := by
        calc ‖(1 / 2 : ℂ) - 1‖ = ‖(u - 1) - (u - 1 / 2)‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
      have h12 : ‖(1 / 2 : ℂ) - 1‖ = 1 / 2 := by norm_num
      linarith
    have := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 2 * ‖κ‖ * ‖u - 1 / 2‖)
    nlinarith

/-- **Complex conjugation preserves the pencil**: if an additive bijection `J` of `H` intertwines
`Š_z` and `Š_{z̄}` (`J(Š_z x) = Š_{z̄}(Jx)`; for real kernels `J` is the complex conjugation of
functions), then `I - Š_{z̄}` is invertible exactly when `I - Š_z` is. -/
theorem isUnit_conj_pencil {Š : ℂ → H →L[ℂ] H} (J : H →+ H) (hJ : Function.Bijective J)
    (hcomm : ∀ z x, J (Š z x) = Š (conj z) (J x)) (z : ℂ) :
    IsUnit (1 - Š (conj z)) ↔ IsUnit (1 - Š z) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective, ContinuousLinearMap.isUnit_iff_bijective]
  have hfun : ⇑(1 - Š (conj z)) ∘ J = J ∘ ⇑(1 - Š z) := by
    funext x
    simp only [Function.comp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      map_sub, hcomm]
  constructor
  · intro h
    have : Function.Bijective (J ∘ ⇑(1 - Š z)) := by rw [← hfun]; exact h.comp hJ
    exact (Function.Bijective.of_comp_iff' hJ _).mp this
  · intro h
    have : Function.Bijective (⇑(1 - Š (conj z)) ∘ J) := by rw [hfun]; exact hJ.comp h
    exact (Function.Bijective.of_comp_iff _ hJ).mp this

/-- **Theorem `lowv4:theorem`, the count of the characteristic values by the Schur
complement.** Let `S(b) = S₀ + G(b)` with `e` a normalized two-sided eigenvector of `S₀` for the
eigenvalue one, `B₀ = Q(I - S₀)Q + P` invertible with `‖B₀⁻¹‖ ≤ M` (the inverse of `I - S₀` on
`e^⊥`), `G` holomorphic on an open `Ω` with `‖G‖ ≤ γ`, `4Mγ ≤ 1/2`, and suppose
`λ·(-⟨e,G(b)e⟩)` is within `ε` of the frame quadratic `κ(1 - b)(1 - 2b)` with
`ε + |λ|·4Mγ² ≤ |κ|/200`, `Ω ⊇` the closed discs of radius `1/8` about `1` and `1/2`. Then
`I - S(b)` fails to be invertible at exactly one point of each disc of radius `1/16` about `1`
and `1/2`, and nowhere else in `Ω`; these points lie within `8(ε + |λ|4Mγ²)/(7|κ|)` of `1` and
`1/2`; off the two discs `‖(I - S(b))⁻¹‖ ≤ L(3200|λ|/(9|κ|) + 4M)`, and near a characteristic
value `u` the resolvent has a first-order pole, `‖b - u‖‖(I - S(b))⁻¹‖ ≤ L(2|λ|/|κ| + M/2)`,
with `L = (1 + (‖I - S₀‖ + γ)4M)²` (the Schur factorization with `|s| ≥ c/|λ|`). -/
theorem frame_charValues_schur {Ω : Set ℂ} (hΩ : IsOpen Ω) {e : H} (he : ⟪e, e⟫_ℂ = 1)
    {S₀ : H →L[ℂ] H} (hS₀e : S₀ e = e) (hS₀l : ∀ y, ⟪e, S₀ y⟫_ℂ = ⟪e, y⟫_ℂ)
    (hB₀ : IsUnit ((1 - projE e) * (1 - S₀) * (1 - projE e) + projE e)) {M : ℝ}
    (hM : ‖Ring.inverse ((1 - projE e) * (1 - S₀) * (1 - projE e) + projE e)‖ ≤ M)
    {G : ℂ → H →L[ℂ] H} (hG : DifferentiableOn ℂ G Ω) {γ : ℝ} (hGs : ∀ b ∈ Ω, ‖G b‖ ≤ γ)
    (hMγ : M * (4 * γ) ≤ 1 / 2) {lam κ : ℂ} (hlam : lam ≠ 0) (hκ : κ ≠ 0) {ε : ℝ}
    (hclose : ∀ b ∈ Ω, ‖lam * (-⟪e, G b e⟫_ℂ) - κ * ((1 - b) * (1 - 2 * b))‖ ≤ ε)
    (hε : ε + ‖lam‖ * (4 * M * γ ^ 2) ≤ ‖κ‖ / 200)
    (h1 : closedBall (1 : ℂ) (1 / 8) ⊆ Ω) (h2 : closedBall (1 / 2 : ℂ) (1 / 8) ⊆ Ω) :
    (∃! u, u ∈ ball (1 : ℂ) (1 / 16) ∧ ¬ IsUnit (1 - S₀ - G u)) ∧
      (∃! u, u ∈ ball (1 / 2 : ℂ) (1 / 16) ∧ ¬ IsUnit (1 - S₀ - G u)) ∧
      (∀ b ∈ Ω, ¬ IsUnit (1 - S₀ - G b) →
        b ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16)) ∧
      (∀ p : ℂ, p = 1 ∨ p = 1 / 2 → ∀ u ∈ ball p (1 / 16), ¬ IsUnit (1 - S₀ - G u) →
        ‖u - p‖ ≤ 8 * (ε + ‖lam‖ * (4 * M * γ ^ 2)) / (7 * ‖κ‖)) ∧
      (∀ b ∈ Ω, b ∉ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16) →
        IsUnit (1 - S₀ - G b) ∧ ‖Ring.inverse (1 - S₀ - G b)‖ ≤
          (1 + (‖(1 : H →L[ℂ] H) - S₀‖ + γ) * (4 * M)) ^ 2 *
            (3200 * ‖lam‖ / (9 * ‖κ‖) + 4 * M)) ∧
      (∀ p : ℂ, p = 1 ∨ p = 1 / 2 → ∀ u ∈ ball p (1 / 16), ¬ IsUnit (1 - S₀ - G u) →
        ∀ b ∈ ball p (1 / 16), b ≠ u → IsUnit (1 - S₀ - G b) ∧
          ‖b - u‖ * ‖Ring.inverse (1 - S₀ - G b)‖ ≤
            (1 + (‖(1 : H →L[ℂ] H) - S₀‖ + γ) * (4 * M)) ^ 2 * (2 * ‖lam‖ / ‖κ‖ + M / 2)) ∧
      (∀ b ∈ Ω, IsUnit (schurB e (1 - S₀ - G b))) ∧
      (∀ b ∈ Ω, ¬ IsUnit (1 - S₀ - G b) ↔ schurS e (1 - S₀ - G b) = 0) ∧
      (∀ u ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16),
        deriv (fun b => schurS e (1 - S₀ - G b)) u ≠ 0) := by
  set P := projE e with hPdef
  set Q : H →L[ℂ] H := 1 - P with hQdef
  set B₀ := Q * (1 - S₀) * Q + P with hB₀def
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) hM
  have hQn : ‖Q‖ ≤ 2 := norm_one_sub_projE_le he
  set T : ℂ → H →L[ℂ] H := fun b => 1 - S₀ - G b with hTdef
  set B : ℂ → H →L[ℂ] H := fun b => Q * T b * Q + P with hBdef
  have hBb : ∀ b, B b = B₀ - Q * G b * Q := by
    intro b; simp only [hBdef, hTdef, hB₀def]; noncomm_ring
  have hQGQ : ∀ b ∈ Ω, ‖Q * G b * Q‖ ≤ 4 * γ := by
    intro b hb
    calc ‖Q * G b * Q‖ ≤ ‖Q‖ * ‖G b‖ * ‖Q‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 2 * γ * 2 := by
          have hγ : 0 ≤ γ := le_trans (norm_nonneg _) (hGs b hb)
          gcongr
          exact hGs b hb
      _ = 4 * γ := by ring
  have hBu : ∀ b ∈ Ω, IsUnit (B b) ∧ ‖Ring.inverse (B b)‖ ≤ 2 * M := by
    intro b hb
    rw [hBb]
    exact neumann_inverse_bound hB₀ hM
      (le_trans (mul_le_mul_of_nonneg_left (hQGQ b hb) hM0) hMγ)
  -- the scaled Schur scalar
  set f : ℂ → ℂ := fun b => lam * (innerSL ℂ e (T b e) -
      innerSL ℂ e (T b (Ring.inverse (B b) (Q (T b e))))) with hfdef
  have hTd : DifferentiableOn ℂ T Ω := (differentiableOn_const _).sub hG
  have hBd : DifferentiableOn ℂ B Ω :=
    ((differentiableOn_const Q).mul (hTd.mul (differentiableOn_const Q))).add
      (differentiableOn_const P)
  have hBid : DifferentiableOn ℂ (fun b => Ring.inverse (B b)) Ω :=
    hBd.inverse fun b hb => (hBu b hb).1
  have hfd : DifferentiableOn ℂ f Ω := by
    have hTe : DifferentiableOn ℂ (fun b => T b e) Ω := hTd.clm_apply (differentiableOn_const e)
    have h3 : DifferentiableOn ℂ (fun b => T b (Ring.inverse (B b) (Q (T b e)))) Ω :=
      hTd.clm_apply (hBid.clm_apply ((differentiableOn_const Q).clm_apply hTe))
    exact (differentiableOn_const lam).mul
      (((differentiableOn_const (innerSL ℂ e)).clm_apply hTe).sub
        ((differentiableOn_const (innerSL ℂ e)).clm_apply h3))
  have hiff : ∀ b ∈ Ω, ¬ IsUnit (1 - S₀ - G b) ↔ f b = 0 := by
    intro b hb
    have h := schur_isUnit_iff he (T := 1 - S₀ - G b) (hBu b hb).1
    rw [h, hfdef]
    simp only [innerSL_apply_apply, hTdef, hBdef, mul_eq_zero, hlam, false_or, not_not]
    exact Iff.rfl
  have hclose0 : ∀ b ∈ Ω, ‖f b - κ * ((1 - b) * (1 - 2 * b))‖ ≤
      ε + ‖lam‖ * (4 * M * γ ^ 2) := by
    intro b hb
    have hs := schur_scalar_eq he hS₀e hS₀l (G := G b) (Ring.inverse (B b))
    have hrem := schur_remainder_le he (G b) (Ring.inverse (B b))
    have hfb : f b = lam * (-⟪e, G b e⟫_ℂ) - lam * ⟪e, G b (Ring.inverse (B b)
        ((1 - projE e) (G b e)))⟫_ℂ := by
      simp only [hfdef, innerSL_apply_apply, hTdef]
      rw [hs]; ring
    rw [hfb]
    have hγ : 0 ≤ γ := le_trans (norm_nonneg _) (hGs b hb)
    have hr : ‖⟪e, G b (Ring.inverse (B b) ((1 - projE e) (G b e)))⟫_ℂ‖ ≤ 4 * M * γ ^ 2 := by
      refine hrem.trans ?_
      have k := (hBu b hb).2
      have kG := hGs b hb
      calc ‖G b‖ * ‖Ring.inverse (B b)‖ * 2 * ‖G b‖ ≤ γ * (2 * M) * 2 * γ := by gcongr
        _ = 4 * M * γ ^ 2 := by ring
    calc ‖lam * (-⟪e, G b e⟫_ℂ) - lam * ⟪e, G b (Ring.inverse (B b)
          ((1 - projE e) (G b e)))⟫_ℂ - κ * ((1 - b) * (1 - 2 * b))‖ =
        ‖(lam * (-⟪e, G b e⟫_ℂ) - κ * ((1 - b) * (1 - 2 * b))) -
          lam * ⟪e, G b (Ring.inverse (B b) ((1 - projE e) (G b e)))⟫_ℂ‖ := by congr 1; ring
      _ ≤ ε + ‖lam‖ * (4 * M * γ ^ 2) := by
          refine (norm_sub_le _ _).trans (add_le_add (hclose b hb) ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)
  have hclose' : ∀ b ∈ Ω, ‖f b - κ * ((1 - b) * (1 - 2 * b))‖ ≤ ‖κ‖ / 200 :=
    fun b hb => (hclose0 b hb).trans hε
  obtain ⟨e1, e2, hder, hout⟩ := frame_root_count hΩ hfd hκ le_rfl hclose' h1 h2
  have hb1 : ball (1 : ℂ) (1 / 16) ⊆ Ω :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans h1
  have hb2 : ball (1 / 2 : ℂ) (1 / 16) ⊆ Ω :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans h2
  have hκn : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  have hlamn : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  have hγ0 : 0 ≤ γ := le_trans (norm_nonneg _) (hGs 1 (h1 (mem_closedBall_self (by norm_num))))
  -- the inverse through the Schur factorization, given a lower bound for the scalar
  have hinvb : ∀ b ∈ Ω, ∀ m : ℝ, 0 < m → m ≤ ‖f b‖ →
      IsUnit (1 - S₀ - G b) ∧ ‖Ring.inverse (1 - S₀ - G b)‖ ≤
        (1 + (‖(1 : H →L[ℂ] H) - S₀‖ + γ) * (4 * M)) ^ 2 * (‖lam‖ / m + 4 * M) := by
    intro b hb m hm hmf
    set s : ℂ := ⟪e, T b e⟫_ℂ - ⟪e, T b (Ring.inverse (B b) (Q (T b e)))⟫_ℂ with hsdef
    have hfs : f b = lam * s := by simp only [hfdef, hsdef, innerSL_apply_apply]
    have hsn : ‖f b‖ = ‖lam‖ * ‖s‖ := by rw [hfs, norm_mul]
    have hspos : 0 < ‖s‖ := by
      by_contra h0
      have h00 : ‖s‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
      rw [h00, mul_zero] at hsn
      linarith
    have hs0 : s ≠ 0 := norm_pos_iff.mp hspos
    obtain ⟨hU, hbd⟩ := schur_inverse_bound he (T := 1 - S₀ - G b) (hBu b hb).1 hs0
    have hbd' : ‖Ring.inverse (1 - S₀ - G b)‖ ≤
        (1 + ‖T b‖ * (2 * ‖Ring.inverse (B b)‖)) ^ 2 *
          (1 / ‖s‖ + 2 * ‖Ring.inverse (B b)‖) := hbd
    refine ⟨hU, hbd'.trans ?_⟩
    have hTn : ‖T b‖ ≤ ‖(1 : H →L[ℂ] H) - S₀‖ + γ :=
      (norm_sub_le _ _).trans (add_le_add le_rfl (hGs b hb))
    have hBi : 2 * ‖Ring.inverse (B b)‖ ≤ 4 * M := by linarith [(hBu b hb).2]
    have h1s : 1 / ‖s‖ ≤ ‖lam‖ / m := by
      rw [div_le_div_iff₀ hspos hm]; linarith
    have hA : (1 + ‖T b‖ * (2 * ‖Ring.inverse (B b)‖)) ^ 2 ≤
        (1 + (‖(1 : H →L[ℂ] H) - S₀‖ + γ) * (4 * M)) ^ 2 := by
      have h0 : 0 ≤ 1 + ‖T b‖ * (2 * ‖Ring.inverse (B b)‖) := by positivity
      have h1' : 1 + ‖T b‖ * (2 * ‖Ring.inverse (B b)‖) ≤
          1 + (‖(1 : H →L[ℂ] H) - S₀‖ + γ) * (4 * M) :=
        add_le_add le_rfl (mul_le_mul hTn hBi (by positivity)
          (add_nonneg (norm_nonneg _) hγ0))
      exact pow_le_pow_left₀ h0 h1' 2
    have hB' : 1 / ‖s‖ + 2 * ‖Ring.inverse (B b)‖ ≤ ‖lam‖ / m + 4 * M := add_le_add h1s hBi
    exact mul_le_mul hA hB' (by positivity) (by positivity)
  have hball : ∀ p : ℂ, p = 1 ∨ p = 1 / 2 → closedBall p (1 / 8) ⊆ Ω := by
    rintro p (rfl | rfl)
    · exact h1
    · exact h2
  have hballΩ : ∀ p : ℂ, p = 1 ∨ p = 1 / 2 → ball p (1 / 16) ⊆ Ω := fun p hp =>
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans (hball p hp)
  have hloc : ∀ p : ℂ, p = 1 ∨ p = 1 / 2 → ∀ u ∈ ball p (1 / 16), ¬ IsUnit (1 - S₀ - G u) →
      ‖u - p‖ ≤ 8 * (ε + ‖lam‖ * (4 * M * γ ^ 2)) / (7 * ‖κ‖) := by
    intro p hp u hu hnu
    have hfu : f u = 0 := (hiff u (hballΩ p hp hu)).mp hnu
    have hc := hclose0 u (hballΩ p hp hu)
    rw [hfu, zero_sub, norm_neg] at hc
    exact frame_root_location hκ hp hu hc
  have hoff : ∀ b ∈ Ω, b ∉ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16) →
      IsUnit (1 - S₀ - G b) ∧ ‖Ring.inverse (1 - S₀ - G b)‖ ≤
        (1 + (‖(1 : H →L[ℂ] H) - S₀‖ + γ) * (4 * M)) ^ 2 *
          (3200 * ‖lam‖ / (9 * ‖κ‖) + 4 * M) := by
    intro b hb hnot
    have hg := frame_quadratic_lower_off (κ := κ) hnot
    have hc := hclose' b hb
    have hm : 9 * ‖κ‖ / 3200 ≤ ‖f b‖ := by
      have := norm_sub_norm_le (κ * ((1 - b) * (1 - 2 * b))) (f b)
      rw [norm_sub_rev] at this
      linarith
    have hmpos : 0 < 9 * ‖κ‖ / 3200 := by positivity
    obtain ⟨hU, hbd⟩ := hinvb b hb _ hmpos hm
    have e : ‖lam‖ / (9 * ‖κ‖ / 3200) = 3200 * ‖lam‖ / (9 * ‖κ‖) := by
      rw [div_div_eq_mul_div, mul_comm]
    rw [e] at hbd
    exact ⟨hU, hbd⟩
  have hpole : ∀ p : ℂ, p = 1 ∨ p = 1 / 2 → ∀ u ∈ ball p (1 / 16), ¬ IsUnit (1 - S₀ - G u) →
      ∀ b ∈ ball p (1 / 16), b ≠ u → IsUnit (1 - S₀ - G b) ∧
        ‖b - u‖ * ‖Ring.inverse (1 - S₀ - G b)‖ ≤
          (1 + (‖(1 : H →L[ℂ] H) - S₀‖ + γ) * (4 * M)) ^ 2 * (2 * ‖lam‖ / ‖κ‖ + M / 2) := by
    intro p hp u hu hnu b hb hbu
    have hfu : f u = 0 := (hiff u (hballΩ p hp hu)).mp hnu
    have hlow := frame_root_lower hΩ hfd le_rfl hclose' hp (hball p hp) hu hfu b hb
    have hbu' : 0 < ‖b - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hbu)
    have hm : 0 < ‖κ‖ / 2 * ‖b - u‖ := by positivity
    obtain ⟨hU, hB⟩ := hinvb b (hballΩ p hp hb) _ hm hlow
    refine ⟨hU, ?_⟩
    have hbu8 : ‖b - u‖ ≤ 1 / 8 := by
      have k1 : ‖b - p‖ < 1 / 16 := by rw [← dist_eq_norm]; exact mem_ball.mp hb
      have k2 : ‖u - p‖ < 1 / 16 := by rw [← dist_eq_norm]; exact mem_ball.mp hu
      calc ‖b - u‖ = ‖(b - p) - (u - p)‖ := by congr 1; ring
        _ ≤ ‖b - p‖ + ‖u - p‖ := norm_sub_le _ _
        _ ≤ 1 / 8 := by linarith
    obtain ⟨L, hL⟩ : ∃ L, L = (1 + (‖(1 : H →L[ℂ] H) - S₀‖ + γ) * (4 * M)) ^ 2 := ⟨_, rfl⟩
    rw [← hL] at hB ⊢
    have hL0 : 0 ≤ L := by rw [hL]; positivity
    have hκ0 : ‖κ‖ ≠ 0 := hκn.ne'
    have hbu0 : ‖b - u‖ ≠ 0 := hbu'.ne'
    have e : ‖b - u‖ * (L * (‖lam‖ / (‖κ‖ / 2 * ‖b - u‖) + 4 * M)) =
        L * (2 * ‖lam‖ / ‖κ‖ + 4 * M * ‖b - u‖) := by
      field_simp
    have h4 : 4 * M * ‖b - u‖ ≤ M / 2 := by
      have := mul_le_mul_of_nonneg_left hbu8 (by linarith : (0 : ℝ) ≤ 4 * M)
      linarith
    calc ‖b - u‖ * ‖Ring.inverse (1 - S₀ - G b)‖ ≤
        ‖b - u‖ * (L * (‖lam‖ / (‖κ‖ / 2 * ‖b - u‖) + 4 * M)) :=
          mul_le_mul_of_nonneg_left hB (norm_nonneg _)
      _ = L * (2 * ‖lam‖ / ‖κ‖ + 4 * M * ‖b - u‖) := e
      _ ≤ L * (2 * ‖lam‖ / ‖κ‖ + M / 2) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl h4) hL0
  have hfS : ∀ b, f b = lam * schurS e (1 - S₀ - G b) := by
    intro b
    simp only [hfdef, innerSL_apply_apply]
    rfl
  have hiffS : ∀ b ∈ Ω, ¬ IsUnit (1 - S₀ - G b) ↔ schurS e (1 - S₀ - G b) = 0 := by
    intro b hb
    refine (hiff b hb).trans ?_
    rw [hfS b]
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hlam, fun h => by rw [h, mul_zero]⟩
  have hderS : ∀ u ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16),
      deriv (fun b => schurS e (1 - S₀ - G b)) u ≠ 0 := by
    intro u hu h0
    apply hder u hu
    have hfe : f = fun b => lam * schurS e (1 - S₀ - G b) := funext hfS
    rw [hfe]
    simp only [deriv_const_mul_field', h0, mul_zero]
  refine ⟨?_, ?_, fun b hb hnb => hout b hb ((hiff b hb).mp hnb), hloc, hoff, hpole,
    fun b hb => (hBu b hb).1, hiffS, hderS⟩
  · obtain ⟨u, ⟨hu, hfu⟩, huniq⟩ := e1
    exact ⟨u, ⟨hu, (hiff u (hb1 hu)).mpr hfu⟩, fun v ⟨hv, hnv⟩ =>
      huniq v ⟨hv, (hiff v (hb1 hv)).mp hnv⟩⟩
  · obtain ⟨u, ⟨hu, hfu⟩, huniq⟩ := e2
    exact ⟨u, ⟨hu, (hiff u (hb2 hu)).mpr hfu⟩, fun v ⟨hv, hnv⟩ =>
      huniq v ⟨hv, (hiff v (hb2 hv)).mp hnv⟩⟩

lemma norm_eq_one_of_inner_self {e : H} (he : ⟪e, e⟫_ℂ = 1) : ‖e‖ = 1 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) e
  rw [he] at h
  have h2 : (‖e‖ : ℂ) ^ 2 = 1 := h.symm
  have h3 : ‖e‖ ^ 2 = 1 := by exact_mod_cast h2
  nlinarith [norm_nonneg e]

/-- Arithmetic for the root location in `lowv4_count`. -/
lemma lowv4_loc_aux {X a μ ν : ℝ} (hX : 0 ≤ X) (ha : 0 < a) (hμ : 0 ≤ μ) (hν : ν < 1) :
    8 * (X / a + 3 / 2 * μ) / (7 * (3 * (1 - ν))) ≤
      8 * (X + 3 / 2) / (21 * (1 - ν)) * (1 / a + μ) := by
  have key : X / a + 3 / 2 * μ ≤ (X + 3 / 2) * (1 / a + μ) := by
    have e : (X + 3 / 2) * (1 / a + μ) = X / a + 3 / 2 * μ + (3 / 2 / a + X * μ) := by ring
    rw [e]
    have : 0 ≤ 3 / 2 / a + X * μ := by positivity
    linarith
  have e1 : 8 * (X / a + 3 / 2 * μ) / (7 * (3 * (1 - ν))) =
      8 / (21 * (1 - ν)) * (X / a + 3 / 2 * μ) := by ring
  have e2 : 8 * (X + 3 / 2) / (21 * (1 - ν)) * (1 / a + μ) =
      8 / (21 * (1 - ν)) * ((X + 3 / 2) * (1 / a + μ)) := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left key (div_nonneg (by norm_num) (by linarith))

/-- Arithmetic for the inverse bounds in `lowv4_count`. -/
lemma lowv4_inv_aux {L L₀ x y a K : ℝ} (hL0 : 0 ≤ L) (hL : L ≤ L₀) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 1 ≤ a) (hK : L₀ * (x + y) ≤ K) : L * (x * a ^ 2 + y) ≤ K * a ^ 2 := by
  have ha2 : 1 ≤ a ^ 2 := by nlinarith
  calc L * (x * a ^ 2 + y) ≤ L₀ * (x * a ^ 2 + y * a ^ 2) := by
        apply mul_le_mul hL (by nlinarith) (by positivity) (by linarith)
    _ = L₀ * (x + y) * a ^ 2 := by ring
    _ ≤ K * a ^ 2 := by apply mul_le_mul_of_nonneg_right hK (by positivity)

/-- Arithmetic for the first-order pole bound in `lowv4_count`. -/
lemma lowv4_pole_aux {ν M L₀ Ki : ℝ} (hν : ν < 1) (hM : 0 ≤ M) (hL₀ : 0 ≤ L₀)
    (hKi : Ki = L₀ * (3200 / (27 * (1 - ν)) + 4 * M)) :
    L₀ * (2 / (3 * (1 - ν)) + M / 2) ≤ Ki := by
  rw [hKi]
  apply mul_le_mul_of_nonneg_left _ hL₀
  have hx : 2 / (3 * (1 - ν)) ≤ 3200 / (27 * (1 - ν)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  linarith

set_option maxHeartbeats 4000000 in
/-- **Theorem `lowv4:theorem`, the two characteristic values, uniformly in the threshold data.**
The threshold `A` and the constant `K` depend only on `ν`, `μ₀`, `Ω` and on bounds `M`, `N`, `T`
for `‖B₀⁻¹‖`, `‖u‖‖v‖` and `‖I - S₀‖` (not on the Hilbert space). Let `e` be a normalized two-sided
eigenvector of `S₀` for the eigenvalue one with `B₀ = Q(I - S₀)Q + P` invertible
(`‖B₀⁻¹‖ ≤ M`), and `u, v` with `⟨e,u⟩⟨v,e⟩ = 3/2` (`u = w`, `v = ϑw`). Let `Ω` be an open set of
`b = z/(2a)` with compact closure avoiding `0`, `Re b > -1` on it, containing the closed discs of
radius `1/8` about `1` and `1/2`, and `0 ≤ μ ≤ μ₀ ≤ (1 - ν)/400`. Then for all large `a`, every
family `Š` holomorphic in `b` with the reduction estimate
`‖Š_{2ab} - S₀ - c_out(2ab)u⟨v,·⟩‖ ≤ ε ≤ a⁻³` (equation `lowv4:reduction`) has exactly one
characteristic value (`I - Š` not invertible) in each disc of radius `1/16` about `b = 1`
and `b = 1/2`, and none elsewhere in `Ω`. -/
theorem lowv4_count_uniform {ν μ₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ₀ : 0 ≤ μ₀)
    (hμ₀s : μ₀ ≤ (1 - ν) / 400) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩK : IsCompact (closure Ω))
    (hΩ0 : ∀ b ∈ closure Ω, b ≠ 0) (hΩre : ∀ b ∈ closure Ω, -1 < b.re)
    (h1 : closedBall (1 : ℂ) (1 / 8) ⊆ Ω) (h2 : closedBall (1 / 2 : ℂ) (1 / 8) ⊆ Ω)
    {M N T : ℝ} (hM0 : 0 ≤ M) (hN0 : 0 ≤ N) (hT0 : 0 ≤ T) :
    ∃ A K : ℝ, 0 < K ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] {e u v : H} (_he : ⟪e, e⟫_ℂ = 1) {S₀ : H →L[ℂ] H} (_hS₀e : S₀ e = e)
      (_hS₀l : ∀ y, ⟪e, S₀ y⟫_ℂ = ⟪e, y⟫_ℂ) (_huv : ⟪e, u⟫_ℂ * ⟪v, e⟫_ℂ = 3 / 2)
      (_hB₀ : IsUnit ((1 - projE e) * (1 - S₀) * (1 - projE e) + projE e))
      (_hM : ‖Ring.inverse ((1 - projE e) * (1 - S₀) * (1 - projE e) + projE e)‖ ≤ M)
      (_hN : ‖u‖ * ‖v‖ ≤ N) (_hTb : ‖(1 : H →L[ℂ] H) - S₀‖ ≤ T),
      ∀ a, A ≤ a → ∀ μ ∈ Icc 0 μ₀, ∀ (Š : ℂ → H →L[ℂ] H) (ε : ℝ),
      DifferentiableOn ℂ (fun b => Š (2 * a * b)) Ω →
      (∀ b ∈ Ω, ‖Š (2 * a * b) - S₀ -
        cOut a ν μ (2 * a * b) • (innerSL ℂ v).smulRight u‖ ≤ ε) → ε ≤ 1 / a ^ 3 →
      (∃! b, b ∈ ball (1 : ℂ) (1 / 16) ∧ ¬ IsUnit (1 - Š (2 * a * b))) ∧
      (∃! b, b ∈ ball (1 / 2 : ℂ) (1 / 16) ∧ ¬ IsUnit (1 - Š (2 * a * b))) ∧
      (∀ b ∈ Ω, ¬ IsUnit (1 - Š (2 * a * b)) →
        b ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16)) ∧
      (∀ p : ℂ, p = 1 ∨ p = 1 / 2 → ∀ b ∈ ball p (1 / 16), ¬ IsUnit (1 - Š (2 * a * b)) →
        ‖b - p‖ ≤ K * (1 / a + μ)) ∧
      (∀ b ∈ Ω, b ∉ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16) →
        IsUnit (1 - Š (2 * a * b)) ∧ ‖Ring.inverse (1 - Š (2 * a * b))‖ ≤ K * a ^ 2) ∧
      (∀ p : ℂ, p = 1 ∨ p = 1 / 2 → ∀ w ∈ ball p (1 / 16), ¬ IsUnit (1 - Š (2 * a * w)) →
        ∀ b ∈ ball p (1 / 16), b ≠ w → IsUnit (1 - Š (2 * a * b)) ∧
          ‖b - w‖ * ‖Ring.inverse (1 - Š (2 * a * b))‖ ≤ K * a ^ 2) ∧
      ((∀ b ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16),
          IsUnit (1 - Š (2 * a * conj b)) ↔ IsUnit (1 - Š (2 * a * b))) →
        ∀ b ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16),
          ¬ IsUnit (1 - Š (2 * a * b)) → b.im = 0 ∧ 0 < b.re) ∧
      (∀ b ∈ Ω, IsUnit (schurB e (1 - Š (2 * a * b)))) ∧
      (∀ b ∈ Ω, ¬ IsUnit (1 - Š (2 * a * b)) ↔ schurS e (1 - Š (2 * a * b)) = 0) ∧
      (∀ w ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16),
        deriv (fun b => schurS e (1 - Š (2 * a * b))) w ≠ 0) := by
  have hν0 : 0 < ν := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  obtain ⟨A₀, C, hA₀, hcexp⟩ := lowv4_cexp hν0 hμ₀ hΩK hΩ0 hΩre
  set C' := |C| with hC'
  have hC'0 : 0 ≤ C' := abs_nonneg C
  obtain ⟨R, hR⟩ := hΩK.isBounded.exists_norm_le
  have h1Ω : (1 : ℂ) ∈ Ω := h1 (mem_closedBall_self (by norm_num))
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) (hR 1 (subset_closure h1Ω))
  set Kq := (1 + R) * (1 + 2 * R) with hKq
  have hKq0 : 0 ≤ Kq := by positivity
  have hq : ∀ b ∈ Ω, ‖(1 - b) * (1 - 2 * b)‖ ≤ Kq := by
    intro b hb
    have hb := hR b (subset_closure hb)
    rw [norm_mul]
    have k1 : ‖1 - b‖ ≤ 1 + R := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have k2 : ‖1 - 2 * b‖ ≤ 1 + 2 * R := (norm_sub_le _ _).trans (by
      rw [norm_one, norm_mul]; norm_num; linarith)
    exact mul_le_mul k1 k2 (norm_nonneg _) (by positivity)
  set K₁ := 2 * Kq + C' + μ₀ with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set Kγ := K₁ * N + 1 with hKγ
  have hKγ0 : 1 ≤ Kγ := by have : 0 ≤ K₁ * N := mul_nonneg hK₁0 hN0
                           linarith
  obtain ⟨L₀, hL₀⟩ : ∃ x : ℝ, x = (1 + (T + Kγ) * (4 * M)) ^ 2 := ⟨_, rfl⟩
  have hL₀1 : 1 ≤ L₀ := by
    rw [hL₀]
    have h0 : 1 ≤ 1 + (T + Kγ) * (4 * M) := by
      have : 0 ≤ (T + Kγ) * (4 * M) :=
        mul_nonneg (add_nonneg hT0 (by linarith)) (by linarith)
      linarith
    exact one_le_pow₀ h0
  obtain ⟨Kl, hKl⟩ : ∃ x : ℝ, x = 8 * (3 / 2 * C' + 1 + 4 * M * Kγ ^ 2 + 3 / 2) / (21 * (1 - ν)) :=
    ⟨_, rfl⟩
  have hKl0 : 0 ≤ Kl := by
    rw [hKl]; exact div_nonneg (by positivity) (by linarith)
  obtain ⟨Ki, hKi⟩ : ∃ x : ℝ, x = L₀ * (3200 / (27 * (1 - ν)) + 4 * M) := ⟨_, rfl⟩
  have hKi0 : 0 < Ki := by
    rw [hKi]
    have : 0 < 3200 / (27 * (1 - ν)) := div_pos (by norm_num) (by linarith)
    exact mul_pos (by linarith) (by linarith)
  refine ⟨max (max A₀ 1) (max (8 * M * Kγ + 1)
    (800 * (2 * C' + 1 + 4 * M * Kγ ^ 2) / (9 * (1 - ν)))), Kl + Ki, by linarith, ?_⟩
  intro H _ _ _ e u v he S₀ hS₀e hS₀l huv hB₀ hM hN hTb a ha μ hμ Š ε hŠd hred hε
  have hen := norm_eq_one_of_inner_self he
  have haA₀ : A₀ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have ha1 : 1 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have haM : 8 * M * Kγ + 1 ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha
  have haε : 800 * (2 * C' + 1 + 4 * M * Kγ ^ 2) / (9 * (1 - ν)) ≤ a :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha
  have ha0 : 0 < a := by linarith
  obtain ⟨hμ0, hμ1⟩ := hμ
  set R₁ : H →L[ℂ] H := (innerSL ℂ v).smulRight u with hR₁
  have hR₁n : ‖R₁‖ = ‖v‖ * ‖u‖ := by
    rw [hR₁, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
  set G : ℂ → H →L[ℂ] H := fun b => Š (2 * a * b) - S₀ with hGdef
  have hGd : DifferentiableOn ℂ G Ω := hŠd.sub (differentiableOn_const _)
  have hε0 : 0 ≤ ε := le_trans (norm_nonneg _) (hred 1 h1Ω)
  -- the coefficient on `Ω`
  have hc : ∀ b ∈ Ω, ‖(a : ℂ) ^ 2 * cOut a ν μ (2 * a * b) -
      2 * (1 - ν) * (1 - b) * (1 - 2 * b)‖ ≤ C' / a + μ := by
    intro b hb
    obtain ⟨-, k⟩ := hcexp a haA₀ b (subset_closure hb) μ ⟨hμ0, hμ1⟩
    refine k.trans ?_
    have : C / a ≤ C' / a := div_le_div_of_nonneg_right (le_abs_self C) ha0.le
    linarith
  have hcn : ∀ b ∈ Ω, ‖cOut a ν μ (2 * a * b)‖ ≤ K₁ / a ^ 2 := by
    intro b hb
    have k := hc b hb
    have kq : ‖(2 * (1 - ν) : ℂ) * (1 - b) * (1 - 2 * b)‖ ≤ 2 * Kq := by
      rw [mul_assoc, norm_mul]
      have : ‖(2 * (1 - ν) : ℂ)‖ ≤ 2 := by
        rw [show (2 * (1 - ν) : ℂ) = ((2 * (1 - ν) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
      exact mul_le_mul this (hq b hb) (norm_nonneg _) (by norm_num)
    have k2 : ‖(a : ℂ) ^ 2 * cOut a ν μ (2 * a * b)‖ ≤ K₁ := by
      have := norm_sub_le_norm_sub_add_norm_sub ((a : ℂ) ^ 2 * cOut a ν μ (2 * a * b))
        ((2 * (1 - ν) : ℂ) * (1 - b) * (1 - 2 * b)) 0
      simp only [sub_zero] at this
      have hCa : C' / a ≤ C' := div_le_self hC'0 ha1
      linarith
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0] at k2
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- the size of `G`
  have hGs : ∀ b ∈ Ω, ‖G b‖ ≤ Kγ / a ^ 2 := by
    intro b hb
    have hdec : G b = cOut a ν μ (2 * a * b) • R₁ +
        (Š (2 * a * b) - S₀ - cOut a ν μ (2 * a * b) • R₁) := by simp only [hGdef]; abel
    rw [hdec]
    have hε3 : ε ≤ 1 / a ^ 2 := by
      refine hε.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    calc ‖cOut a ν μ (2 * a * b) • R₁ + (Š (2 * a * b) - S₀ - cOut a ν μ (2 * a * b) • R₁)‖ ≤
        ‖cOut a ν μ (2 * a * b)‖ * ‖R₁‖ + ε := by
          refine (norm_add_le _ _).trans (add_le_add ?_ (hred b hb))
          rw [norm_smul]
      _ ≤ K₁ / a ^ 2 * (‖u‖ * ‖v‖) + 1 / a ^ 2 := by
          rw [hR₁n, mul_comm ‖v‖]
          exact add_le_add (mul_le_mul_of_nonneg_right (hcn b hb) (by positivity)) hε3
      _ ≤ K₁ / a ^ 2 * N + 1 / a ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hN (div_nonneg hK₁0 (by positivity))) le_rfl
      _ = Kγ / a ^ 2 := by rw [hKγ]; ring
  -- the scalar closeness
  have hclose : ∀ b ∈ Ω, ‖(a : ℂ) ^ 2 * (-⟪e, G b e⟫_ℂ) -
      (-(3 * (1 - ν)) : ℂ) * ((1 - b) * (1 - 2 * b))‖ ≤ 3 / 2 * (C' / a + μ) + a ^ 2 * ε := by
    intro b hb
    set c := cOut a ν μ (2 * a * b) with hcdef
    set Er := Š (2 * a * b) - S₀ - c • R₁ with hEr
    have hGe : ⟪e, G b e⟫_ℂ = 3 / 2 * c + ⟪e, Er e⟫_ℂ := by
      have hdec : G b = c • R₁ + Er := by simp only [hGdef, hEr]; abel
      rw [hdec, ContinuousLinearMap.add_apply, inner_add_right, ContinuousLinearMap.smul_apply,
        hR₁, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right,
        inner_smul_right, ← huv]
      ring
    have hEre : ‖⟪e, Er e⟫_ℂ‖ ≤ ε := by
      calc ‖⟪e, Er e⟫_ℂ‖ ≤ ‖e‖ * ‖Er e‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖Er‖ * 1) := by
            rw [hen]; refine mul_le_mul_of_nonneg_left ?_ zero_le_one
            have := Er.le_opNorm e; rwa [hen] at this
        _ ≤ ε := by rw [one_mul, mul_one]; exact hred b hb
    rw [hGe]
    have e1 : (a : ℂ) ^ 2 * -(3 / 2 * c + ⟪e, Er e⟫_ℂ) -
        (-(3 * (1 - ν)) : ℂ) * ((1 - b) * (1 - 2 * b)) =
        -(3 / 2) * ((a : ℂ) ^ 2 * c - 2 * (1 - ν) * (1 - b) * (1 - 2 * b)) -
          (a : ℂ) ^ 2 * ⟪e, Er e⟫_ℂ := by ring
    rw [e1]
    calc ‖-(3 / 2) * ((a : ℂ) ^ 2 * c - 2 * (1 - ν) * (1 - b) * (1 - 2 * b)) -
          (a : ℂ) ^ 2 * ⟪e, Er e⟫_ℂ‖ ≤
        ‖-(3 / 2 : ℂ)‖ * ‖(a : ℂ) ^ 2 * c - 2 * (1 - ν) * (1 - b) * (1 - 2 * b)‖ +
          ‖(a : ℂ) ^ 2‖ * ‖⟪e, Er e⟫_ℂ‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
      _ ≤ 3 / 2 * (C' / a + μ) + a ^ 2 * ε := by
          have k1 : ‖-(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
          have k2 : ‖(a : ℂ) ^ 2‖ = a ^ 2 := by
            rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
          rw [k1, k2]
          exact add_le_add (mul_le_mul_of_nonneg_left (hc b hb) (by norm_num))
            (mul_le_mul_of_nonneg_left hEre (by positivity))
  -- the numerical conditions
  have hMγ : M * (4 * (Kγ / a ^ 2)) ≤ 1 / 2 := by
    have ha2 : a ≤ a ^ 2 := by nlinarith
    rw [show M * (4 * (Kγ / a ^ 2)) = 4 * M * Kγ / a ^ 2 by ring, div_le_iff₀ (by positivity)]
    nlinarith
  have hκ : (-(3 * (1 - ν)) : ℂ) ≠ 0 := by
    have : (3 * (1 - ν) : ℝ) ≠ 0 := by positivity
    intro h; apply this; exact_mod_cast neg_eq_zero.mp h
  have hκn : ‖(-(3 * (1 - ν)) : ℂ)‖ = 3 * (1 - ν) := by
    rw [norm_neg, show (3 * (1 - ν) : ℂ) = ((3 * (1 - ν) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hlam : ((a : ℂ) ^ 2) ≠ 0 := pow_ne_zero _ (by exact_mod_cast ha0.ne')
  have hlamn : ‖(a : ℂ) ^ 2‖ = a ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
  have hε₀ : 3 / 2 * (C' / a + μ) + a ^ 2 * ε + ‖(a : ℂ) ^ 2‖ * (4 * M * (Kγ / a ^ 2) ^ 2) ≤
      (3 / 2 * C' + 1 + 4 * M * Kγ ^ 2) / a + 3 / 2 * μ := by
    rw [hlamn]
    have k1 : a ^ 2 * ε ≤ 1 / a := by
      have := mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ a ^ 2)
      have e : a ^ 2 * (1 / a ^ 3) = 1 / a := by field_simp
      linarith
    have k2 : a ^ 2 * (4 * M * (Kγ / a ^ 2) ^ 2) ≤ 4 * M * Kγ ^ 2 / a := by
      have e : a ^ 2 * (4 * M * (Kγ / a ^ 2) ^ 2) = 4 * M * Kγ ^ 2 / a ^ 2 := by
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_left (by positivity) ha0 (by nlinarith)
    have e : 3 / 2 * (C' / a) + 1 / a + 4 * M * Kγ ^ 2 / a =
        (3 / 2 * C' + 1 + 4 * M * Kγ ^ 2) / a := by ring
    have e2 : 3 / 2 * (C' / a + μ) = 3 / 2 * (C' / a) + 3 / 2 * μ := by ring
    linarith
  have hεtot : 3 / 2 * (C' / a + μ) + a ^ 2 * ε + ‖(a : ℂ) ^ 2‖ * (4 * M * (Kγ / a ^ 2) ^ 2) ≤
      ‖(-(3 * (1 - ν)) : ℂ)‖ / 200 := by
    rw [hκn]
    have k3 : 3 / 2 * μ ≤ 3 * (1 - ν) / 800 := by nlinarith
    have k4 : (3 / 2 * C' + 1 + 4 * M * Kγ ^ 2) / a ≤ 9 * (1 - ν) / 800 := by
      rw [div_le_iff₀ ha0]
      rw [div_le_iff₀ (by positivity)] at haε
      nlinarith
    linarith [hε₀]
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := frame_charValues_schur hΩ he hS₀e hS₀l hB₀ hM
    hGd hGs hMγ hlam hκ hclose hεtot h1 h2
  have hT : ∀ b, (1 : H →L[ℂ] H) - S₀ - G b = 1 - Š (2 * a * b) := by
    intro b; simp only [hGdef]; abel
  simp only [hT] at r1 r2 r3 r4 r5 r6 r7 r8 r9
  -- the constants
  have hKγa : Kγ / a ^ 2 ≤ Kγ := div_le_self (zero_le_one.trans hKγ0) (one_le_pow₀ ha1)
  have hM4 : (0 : ℝ) ≤ 4 * M := mul_nonneg (by norm_num) hM0
  have hLle : (1 + (‖(1 : H →L[ℂ] H) - S₀‖ + Kγ / a ^ 2) * (4 * M)) ^ 2 ≤ L₀ := by
    rw [hL₀]
    have h0 : 0 ≤ 1 + (‖(1 : H →L[ℂ] H) - S₀‖ + Kγ / a ^ 2) * (4 * M) :=
      add_nonneg zero_le_one (mul_nonneg (add_nonneg (norm_nonneg _)
        (div_nonneg (zero_le_one.trans hKγ0) (by positivity))) hM4)
    exact pow_le_pow_left₀ h0 (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (add_le_add hTb hKγa) hM4)) 2
  have hL0 : 0 ≤ (1 + (‖(1 : H →L[ℂ] H) - S₀‖ + Kγ / a ^ 2) * (4 * M)) ^ 2 := by positivity
  have h1ν' : (0 : ℝ) ≤ 1 - ν := h1ν.le
  refine ⟨r1, r2, r3, ?_, ?_, ?_, ?_, r7, r8, r9⟩
  · intro p hp b hb hnb
    have h := r4 p hp b hb hnb
    rw [hκn] at h
    refine h.trans ?_
    have hX : 0 ≤ 3 / 2 * C' + 1 + 4 * M * Kγ ^ 2 := by positivity
    have h8 : 8 * (3 / 2 * (C' / a + μ) + a ^ 2 * ε + ‖(a : ℂ) ^ 2‖ * (4 * M * (Kγ / a ^ 2) ^ 2)) ≤
        8 * ((3 / 2 * C' + 1 + 4 * M * Kγ ^ 2) / a + 3 / 2 * μ) :=
      mul_le_mul_of_nonneg_left hε₀ (by norm_num)
    calc _ ≤ 8 * ((3 / 2 * C' + 1 + 4 * M * Kγ ^ 2) / a + 3 / 2 * μ) / (7 * (3 * (1 - ν))) :=
          div_le_div_of_nonneg_right h8 (by positivity)
      _ ≤ Kl * (1 / a + μ) := by rw [hKl]; exact lowv4_loc_aux hX ha0 hμ0 hν2
      _ ≤ (Kl + Ki) * (1 / a + μ) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hKi0.le) (by positivity)
  · intro b hb hnot
    obtain ⟨hU, hbd⟩ := r5 b hb hnot
    refine ⟨hU, hbd.trans ?_⟩
    rw [hlamn, hκn]
    have e : 3200 * a ^ 2 / (9 * (3 * (1 - ν))) = 3200 / (27 * (1 - ν)) * a ^ 2 := by ring
    rw [e]
    refine lowv4_inv_aux hL0 hLle (div_nonneg (by norm_num) (by positivity)) hM4 ha1 ?_
    calc L₀ * (3200 / (27 * (1 - ν)) + 4 * M) = Ki := hKi.symm
      _ ≤ Kl + Ki := le_add_of_nonneg_left hKl0
  · intro p hp w hw hnw b hb hbw
    obtain ⟨hU, hbd⟩ := r6 p hp w hw hnw b hb hbw
    refine ⟨hU, hbd.trans ?_⟩
    rw [hlamn, hκn]
    have e : 2 * a ^ 2 / (3 * (1 - ν)) = 2 / (3 * (1 - ν)) * a ^ 2 := by ring
    rw [e]
    refine lowv4_inv_aux hL0 hLle (div_nonneg (by norm_num) (by positivity))
      (div_nonneg hM0 (by norm_num)) ha1 ?_
    exact (lowv4_pole_aux hν2 hM0 (zero_le_one.trans hL₀1) hKi).trans
      (le_add_of_nonneg_left hKl0)
  · intro hsym b hb hnb
    have hsymb : IsUnit (1 - Š (2 * a * conj b)) ↔ IsUnit (1 - Š (2 * a * b)) := hsym b hb
    have hdist : ∀ p : ℂ, p.im = 0 → dist (conj b) p = dist b p := by
      intro p hp
      have : p = conj p := by
        apply Complex.ext <;> simp [hp]
      rw [this, dist_eq_norm, dist_eq_norm, ← map_sub, Complex.norm_conj, ← this]
    have hnc : ¬ IsUnit (1 - Š (2 * a * conj b)) := by rw [hsymb]; exact hnb
    have key : conj b = b := by
      rcases hb with hb | hb
      · have hc : conj b ∈ ball (1 : ℂ) (1 / 16) := by
          rw [mem_ball, hdist 1 (by simp)]; exact hb
        exact r1.unique ⟨hc, hnc⟩ ⟨hb, hnb⟩
      · have hc : conj b ∈ ball (1 / 2 : ℂ) (1 / 16) := by
          rw [mem_ball, hdist (1 / 2) (by simp)]; exact hb
        exact r2.unique ⟨hc, hnc⟩ ⟨hb, hnb⟩
    have him : b.im = 0 := by
      have := congrArg Complex.im key
      rw [Complex.conj_im] at this
      linarith only [this]
    refine ⟨him, ?_⟩
    have hre : ∀ p : ℂ, b ∈ ball p (1 / 16) → p.re - 1 / 16 < b.re := by
      intro p hp
      have k1 := mem_ball.mp hp
      rw [dist_eq_norm] at k1
      have k2 := Complex.abs_re_le_norm (b - p)
      rw [Complex.sub_re] at k2
      have k3 := neg_abs_le (b.re - p.re)
      linarith only [k1, k2, k3]
    rcases hb with hb | hb
    · have := hre 1 hb
      simp only [Complex.one_re] at this
      linarith only [this]
    · have := hre (1 / 2) hb
      have h12 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
      rw [h12] at this
      linarith only [this]


/-- **Theorem `lowv4:theorem`, the two characteristic values** (for fixed threshold data; see
`lowv4_count_uniform` for thresholds depending only on bounds of the data). Let `e` be a normalized
two-sided eigenvector of `S₀` for the eigenvalue one with `B₀ = Q(I - S₀)Q + P` invertible
(`‖B₀⁻¹‖ ≤ M`), and `u, v` with `⟨e,u⟩⟨v,e⟩ = 3/2` (`u = w`, `v = ϑw`). Let `Ω` be an open set of
`b = z/(2a)` with compact closure avoiding `0`, `Re b > -1` on it, containing the closed discs of
radius `1/8` about `1` and `1/2`, and `0 ≤ μ ≤ μ₀ ≤ (1 - ν)/400`. Then for all large `a`, every
family `Š` holomorphic in `b` with the reduction estimate
`‖Š_{2ab} - S₀ - c_out(2ab)u⟨v,·⟩‖ ≤ ε ≤ a⁻³` (equation `lowv4:reduction`) has exactly one
characteristic value (`I - Š` not invertible) in each disc of radius `1/16` about `b = 1`
and `b = 1/2`, and none elsewhere in `Ω`, with the location, inverse, pole and reality bounds and
the Schur data of `lowv4_count_uniform`. -/
theorem lowv4_count {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ν μ₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ₀ : 0 ≤ μ₀)
    (hμ₀s : μ₀ ≤ (1 - ν) / 400) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩK : IsCompact (closure Ω))
    (hΩ0 : ∀ b ∈ closure Ω, b ≠ 0) (hΩre : ∀ b ∈ closure Ω, -1 < b.re)
    (h1 : closedBall (1 : ℂ) (1 / 8) ⊆ Ω) (h2 : closedBall (1 / 2 : ℂ) (1 / 8) ⊆ Ω)
    {e u v : H} (he : ⟪e, e⟫_ℂ = 1) {S₀ : H →L[ℂ] H} (hS₀e : S₀ e = e)
    (hS₀l : ∀ y, ⟪e, S₀ y⟫_ℂ = ⟪e, y⟫_ℂ) (huv : ⟪e, u⟫_ℂ * ⟪v, e⟫_ℂ = 3 / 2)
    (hB₀ : IsUnit ((1 - projE e) * (1 - S₀) * (1 - projE e) + projE e)) {M : ℝ}
    (hM : ‖Ring.inverse ((1 - projE e) * (1 - S₀) * (1 - projE e) + projE e)‖ ≤ M) :
    ∃ A K : ℝ, 0 < K ∧ ∀ a, A ≤ a → ∀ μ ∈ Icc 0 μ₀, ∀ (Š : ℂ → H →L[ℂ] H) (ε : ℝ),
      DifferentiableOn ℂ (fun b => Š (2 * a * b)) Ω →
      (∀ b ∈ Ω, ‖Š (2 * a * b) - S₀ -
        cOut a ν μ (2 * a * b) • (innerSL ℂ v).smulRight u‖ ≤ ε) → ε ≤ 1 / a ^ 3 →
      (∃! b, b ∈ ball (1 : ℂ) (1 / 16) ∧ ¬ IsUnit (1 - Š (2 * a * b))) ∧
      (∃! b, b ∈ ball (1 / 2 : ℂ) (1 / 16) ∧ ¬ IsUnit (1 - Š (2 * a * b))) ∧
      (∀ b ∈ Ω, ¬ IsUnit (1 - Š (2 * a * b)) →
        b ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16)) ∧
      (∀ p : ℂ, p = 1 ∨ p = 1 / 2 → ∀ b ∈ ball p (1 / 16), ¬ IsUnit (1 - Š (2 * a * b)) →
        ‖b - p‖ ≤ K * (1 / a + μ)) ∧
      (∀ b ∈ Ω, b ∉ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16) →
        IsUnit (1 - Š (2 * a * b)) ∧ ‖Ring.inverse (1 - Š (2 * a * b))‖ ≤ K * a ^ 2) ∧
      (∀ p : ℂ, p = 1 ∨ p = 1 / 2 → ∀ w ∈ ball p (1 / 16), ¬ IsUnit (1 - Š (2 * a * w)) →
        ∀ b ∈ ball p (1 / 16), b ≠ w → IsUnit (1 - Š (2 * a * b)) ∧
          ‖b - w‖ * ‖Ring.inverse (1 - Š (2 * a * b))‖ ≤ K * a ^ 2) ∧
      ((∀ b ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16),
          IsUnit (1 - Š (2 * a * conj b)) ↔ IsUnit (1 - Š (2 * a * b))) →
        ∀ b ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16),
          ¬ IsUnit (1 - Š (2 * a * b)) → b.im = 0 ∧ 0 < b.re) ∧
      (∀ b ∈ Ω, IsUnit (schurB e (1 - Š (2 * a * b)))) ∧
      (∀ b ∈ Ω, ¬ IsUnit (1 - Š (2 * a * b)) ↔ schurS e (1 - Š (2 * a * b)) = 0) ∧
      (∀ w ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16),
        deriv (fun b => schurS e (1 - Š (2 * a * b))) w ≠ 0) := by
  obtain ⟨A, K, hK, hmain⟩ := lowv4_count_uniform hν1 hν2 hμ₀ hμ₀s hΩ hΩK hΩ0 hΩre h1 h2
    (le_trans (norm_nonneg _) hM) (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    (norm_nonneg ((1 : H →L[ℂ] H) - S₀))
  exact ⟨A, K, hK, hmain H he hS₀e hS₀l huv hB₀ hM le_rfl le_rfl⟩
end ThermoBlowup
