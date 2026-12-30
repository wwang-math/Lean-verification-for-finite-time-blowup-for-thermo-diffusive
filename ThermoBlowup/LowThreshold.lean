/-
Copyright (c) 2026. All rights reserved.

# Theorem `lowv4:theorem` with the actual threshold operator

The Schur family `S_z` of the coupled operator acts on `X = L²(m)`; the paper compares its unitary
conjugate `Š_z = US_zU⁻¹` on `L²(ℝ)` (the inner scaling) with the threshold operator `S₀` of
Lemma `thresholdv4:lemma`. Unitary conjugation transports the threshold data (`e`, `u`, `v`,
`S₀`, the invertible block `B₀`, the norms) to `X`, so the count, the location, the inverse bounds
and the rank-one Riesz projections of `lowv4_coupled_family` hold with the actual threshold
operator `thresholdOp` (`ThresholdOp.lean`): the only remaining hypothesis is the reduction
estimate `lowv4:reduction` for `US_zU⁻¹`.
-/
import ThermoBlowup.ThresholdOp
import ThermoBlowup.CoupledRank

open MeasureTheory Set Filter Topology Complex Metric
open scoped InnerProductSpace ENNReal

namespace ThermoBlowup

section Transfer

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- Conjugation `A ↦ U⁻¹AU` by a unitary `U : H → H'`. -/
noncomputable def conjU (U : H ≃ₗᵢ[ℂ] H') (A : H' →L[ℂ] H') : H →L[ℂ] H :=
  (U.symm.toContinuousLinearEquiv : H' →L[ℂ] H).comp
    (A.comp (U.toContinuousLinearEquiv : H →L[ℂ] H'))

variable (U : H ≃ₗᵢ[ℂ] H')

@[simp] lemma conjU_apply (A : H' →L[ℂ] H') (x : H) : conjU U A x = U.symm (A (U x)) := rfl

lemma conjU_mul (A B : H' →L[ℂ] H') : conjU U (A * B) = conjU U A * conjU U B := by
  ext x; simp

lemma conjU_one : conjU U (1 : H' →L[ℂ] H') = 1 := by
  ext x; simp

lemma conjU_sub (A B : H' →L[ℂ] H') : conjU U (A - B) = conjU U A - conjU U B := by
  ext x; simp

lemma conjU_add (A B : H' →L[ℂ] H') : conjU U (A + B) = conjU U A + conjU U B := by
  ext x; simp

lemma conjU_smul (c : ℂ) (A : H' →L[ℂ] H') : conjU U (c • A) = c • conjU U A := by
  ext x; simp

lemma norm_conjU_le (A : H' →L[ℂ] H') : ‖conjU U A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [conjU_apply, LinearIsometryEquiv.norm_map]
  calc ‖A (U x)‖ ≤ ‖A‖ * ‖U x‖ := A.le_opNorm _
    _ = ‖A‖ * ‖x‖ := by rw [LinearIsometryEquiv.norm_map]

lemma conjU_symm_conjU (A : H →L[ℂ] H) : conjU U (conjU U.symm A) = A := by
  ext x; simp

lemma conjU_isUnit {A : H' →L[ℂ] H'} (hA : IsUnit A) :
    IsUnit (conjU U A) ∧ Ring.inverse (conjU U A) = conjU U (Ring.inverse A) := by
  have h1 : conjU U A * conjU U (Ring.inverse A) = 1 := by
    rw [← conjU_mul, Ring.mul_inverse_cancel _ hA, conjU_one]
  have h2 : conjU U (Ring.inverse A) * conjU U A = 1 := by
    rw [← conjU_mul, Ring.inverse_mul_cancel _ hA, conjU_one]
  have hu : IsUnit (conjU U A) := ⟨⟨_, _, h1, h2⟩, rfl⟩
  refine ⟨hu, ?_⟩
  calc Ring.inverse (conjU U A) = Ring.inverse (conjU U A) * (conjU U A * conjU U (Ring.inverse A)) := by
        rw [h1, mul_one]
    _ = conjU U (Ring.inverse A) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

lemma projE_symm (e : H') : projE (U.symm e) = conjU U (projE e) := by
  ext x
  rw [projE_apply, conjU_apply, projE_apply, map_smul]
  congr 1
  rw [← LinearIsometryEquiv.inner_map_map U, LinearIsometryEquiv.apply_symm_apply]

lemma rankOne_symm (u v : H') :
    (innerSL ℂ (U.symm v)).smulRight (U.symm u) = conjU U ((innerSL ℂ v).smulRight u) := by
  ext x
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, conjU_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_smul,
    ← LinearIsometryEquiv.inner_map_map U, LinearIsometryEquiv.apply_symm_apply]

end Transfer


/-- The threshold block `B₀` and its inverse bound. -/
noncomputable def thresholdB0 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (1 - projE eL) * (1 - thresholdOp) * (1 - projE eL) + projE eL

set_option maxHeartbeats 1600000 in
/-- **Theorem `lowv4:theorem` and Corollary `lowv4:coupled-spectrum` with the actual threshold
operator**: for a cold family, fixed `ν ∈ [1/2, 1)`, `0 < μ₀ ≤ (1 - ν)/400` and a frame region
`Ω`, for all large `β`: the coupled profile, the resolvent families and `0 < μ ≤ μ₀` are as in
`lowv4_coupled_family`, and for every unitary `U : X → L²(ℝ)` such that `US_{2ab}U⁻¹` satisfies the
reduction estimate `‖US_{2ab}U⁻¹ - S₀ - c_out(2ab)u⟨v,·⟩‖ ≤ ε ≤ a⁻³` on `Ω` with the threshold
operator `S₀` of Lemma `thresholdv4:lemma` (`u = √V`, `v = ϑ√V`), the circles `|z - 2ap| = a/8`
(`p = 1, 1/2`) lie in the resolvent set of `𝓛`, each disc contains exactly one eigenvalue `z_p`,
`|z_p/(2a) - p| ≤ K(a⁻¹ + μ)`, and the Riesz projections have rank one. -/
theorem lowv4_threshold_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν μ₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ₀ : 0 < μ₀) (hμ₀s : μ₀ ≤ (1 - ν) / 400) {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hΩK : IsCompact (closure Ω)) (hΩ0 : ∀ b ∈ closure Ω, b ≠ 0)
    (hΩs : ∀ b ∈ Ω, -(1 / 32) ≤ b.re) (h1 : closedBall (1 : ℂ) (1 / 8) ⊆ Ω)
    (h2 : closedBall (1 / 2 : ℂ) (1 / 8) ⊆ Ω) :
    ∃ β₀ Kc : ℝ, 0 < Kc ∧ ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧ P.μ ∈ Icc 0 μ₀ ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        Continuous P.E ∧ Continuous P.F ∧
        (∀ x, P.F x ≤ 100 * ν * Pstar (mZero K K' β ν).2.2.2.1 ^ 2) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith))) (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) R ∧
        ∀ (U : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
          (ε : ℝ),
          (∀ b ∈ Ω, ‖conjU U.symm (schurOp (P.Sr (ν := ν) (by linarith)) P.ME
              (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))) -
            thresholdOp - cOut (mZero K K' β ν).2.2.2.1 ν P.μ (2 * (mZero K K' β ν).2.2.2.1 * b) •
              (innerSL ℂ vL).smulRight uL‖ ≤ ε) →
          ε ≤ 1 / (mZero K K' β ν).2.2.2.1 ^ 3 → ∀ p : ℂ, p = 1 ∨ p = 1 / 2 →
            sphere (2 * (mZero K K' β ν).2.2.2.1 * p) ((mZero K K' β ν).2.2.2.1 / 8) ⊆
              nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
                (P.Rm (ν := ν) (by linarith))) ∧
            (∃ z₀ ∈ ball (2 * (mZero K K' β ν).2.2.2.1 * p) ((mZero K K' β ν).2.2.2.1 / 8),
              (∃ w : (ouDomain ha).prod (ouDomain ha),
                (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 ∧
                coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
                  (P.Rm (ν := ν) (by linarith)) w = z₀ • (w : Lp ℂ 2 (ouMeasure
                    (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
              (z₀.im = 0 ∧ 0 < z₀.re) ∧
              ‖z₀ / (2 * (mZero K K' β ν).2.2.2.1) - p‖ ≤
                Kc * (1 / (mZero K K' β ν).2.2.2.1 + P.μ) ∧
              ∀ z ∈ ball (2 * (mZero K K' β ν).2.2.2.1 * p) ((mZero K K' β ν).2.2.2.1 / 8),
                (∃ w : (ouDomain ha).prod (ouDomain ha),
                  (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 ∧
                  coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
                    (P.Rm (ν := ν) (by linarith)) w = z • (w : Lp ℂ 2 (ouMeasure
                      (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) →
                z = z₀) ∧
            Module.finrank ℂ (LinearMap.range (rieszP R (2 * (mZero K K' β ν).2.2.2.1 * p)
              ((mZero K K' β ν).2.2.2.1 / 8) :
              (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →ₗ[ℂ]
              (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))) = 1 := by
  set M := ‖Ring.inverse thresholdB0‖ with hMdef
  set N := ‖uL‖ * ‖vL‖ with hNdef
  set T := ‖(1 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) - thresholdOp‖
    with hTdef
  obtain ⟨β₀, Kc, hKc, hmain⟩ := lowv4_coupled_family hF hν1 hν2 hμ₀ hμ₀s hΩ hΩK hΩ0 hΩs h1 h2
    (norm_nonneg _ : 0 ≤ M) (mul_nonneg (norm_nonneg _) (norm_nonneg _) : 0 ≤ N)
    (norm_nonneg _ : 0 ≤ T)
  refine ⟨β₀, Kc, hKc, fun β hβ => ?_⟩
  obtain ⟨ha, P, Γ, Φ, R, hPE, hPμ, hPμ0, hPF, hPEc, hPFc, hPFb, HΓ, HΦ, HR, -, -, hrest⟩ :=
    hmain β hβ
  refine ⟨ha, P, Γ, Φ, R, hPE, hPμ, hPμ0, hPF, hPEc, hPFc, hPFb, HΓ, HΦ, HR,
    fun U ε hred hε p hp => ?_⟩
  -- the threshold data transported to `X`
  have he' : ⟪U.symm eL, U.symm eL⟫_ℂ = 1 := by
    rw [LinearIsometryEquiv.inner_map_map]; exact eL_inner_self
  have hS₀e' : conjU U thresholdOp (U.symm eL) = U.symm eL := by
    rw [conjU_apply, LinearIsometryEquiv.apply_symm_apply, thresholdOp_eL]
  have hS₀l' : ∀ y, ⟪U.symm eL, conjU U thresholdOp y⟫_ℂ = ⟪U.symm eL, y⟫_ℂ := by
    intro y
    rw [conjU_apply, LinearIsometryEquiv.inner_map_map, inner_eL_thresholdOp,
      ← LinearIsometryEquiv.inner_map_map U.symm, LinearIsometryEquiv.symm_apply_apply]
  have huv' : ⟪U.symm eL, U.symm uL⟫_ℂ * ⟪U.symm vL, U.symm eL⟫_ℂ = 3 / 2 := by
    rw [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]; exact eL_uL_vL
  have hB : (1 - projE (U.symm eL)) * (1 - conjU U thresholdOp) * (1 - projE (U.symm eL)) +
      projE (U.symm eL) = conjU U thresholdB0 := by
    rw [projE_symm, thresholdB0, conjU_add, conjU_mul, conjU_mul, conjU_sub, conjU_sub, conjU_one]
  obtain ⟨hBu, hBinv⟩ := conjU_isUnit U (A := thresholdB0) threshold_B0_isUnit
  have hB₀' : IsUnit ((1 - projE (U.symm eL)) * (1 - conjU U thresholdOp) *
      (1 - projE (U.symm eL)) + projE (U.symm eL)) := by
    rw [hB]; exact hBu
  have hM' : ‖Ring.inverse ((1 - projE (U.symm eL)) * (1 - conjU U thresholdOp) *
      (1 - projE (U.symm eL)) + projE (U.symm eL))‖ ≤ M := by
    rw [hB, hBinv]
    exact norm_conjU_le U _
  have hN' : ‖U.symm uL‖ * ‖U.symm vL‖ ≤ N := by
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  have hT' : ‖(1 : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) - conjU U thresholdOp‖ ≤ T := by
    rw [← conjU_one U, ← conjU_sub]
    exact norm_conjU_le U _
  have hred' : ∀ b ∈ Ω, ‖schurOp (P.Sr (ν := ν) (by linarith)) P.ME
      (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b)) -
      conjU U thresholdOp - cOut (mZero K K' β ν).2.2.2.1 ν P.μ
        (2 * (mZero K K' β ν).2.2.2.1 * b) • (innerSL ℂ (U.symm vL)).smulRight (U.symm uL)‖ ≤
        ε := by
    intro b hb
    refine le_trans (le_of_eq ?_) ((norm_conjU_le U _).trans (hred b hb))
    rw [conjU_sub, conjU_sub, conjU_smul, conjU_symm_conjU, rankOne_symm]
  exact hrest he' hS₀e' hS₀l' huv' hB₀' hM' hN' hT' ε hred' hε p hp

end ThermoBlowup
