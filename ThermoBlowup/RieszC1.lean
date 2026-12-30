/-
# Differentiability of Riesz projections at every nearby parameter (`rc9:reg`(c))

`RieszPerturb.lean` differentiates the perturbed Riesz projections
`Π_β = (2πi)⁻¹∮R(z)(1 - K_βG(z))⁻¹dz`, `G(z) = 1 + (z₀ - z)R(z)`, at the base parameter
(`K_{β₀} = 0`). Here the base point is arbitrary: wherever `K` is differentiable and the Neumann
factor is small on the circle,
`Π̇_β = (2πi)⁻¹∮R_β(z) K̇_β G(z) (1 - K_βG(z))⁻¹ dz`, which is `(2πi)⁻¹∮R_β𝓛̇R_β` when
`K̇_β = 𝓛̇R(z₀)`. Consequently a relatively differentiable family has Riesz projections that are
differentiable at every parameter near `β₀`.
-/
import ThermoBlowup.RieszPerturb

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real

namespace ThermoBlowup

/-- **The Neumann remainder at a general base point**: with `Y_i = (1 - K_iG)⁻¹`,
`RY₂ - RY₁ - tRY₁(K̇G)Y₁ = RY₂DY₁DY₁ + RY₁((K₂ - K₁ - tK̇)G)Y₁`, `D = (K₂ - K₁)G`. -/
lemma pert_remainder_at {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [HasSummableGeomSeries 𝔸]
    (Rz K₁ K₂ Kd Gz : 𝔸) (t : ℂ) (h₁ : ‖K₁ * Gz‖ < 1 / 2) (h₂ : ‖K₂ * Gz‖ < 1 / 2) :
    ‖Rz * Ring.inverse (1 - K₂ * Gz) - Rz * Ring.inverse (1 - K₁ * Gz) -
        t • (Rz * Ring.inverse (1 - K₁ * Gz) * (Kd * Gz) * Ring.inverse (1 - K₁ * Gz))‖ ≤
      ‖Rz‖ * (‖(1 : 𝔸)‖ + 1) ^ 3 * (‖K₂ - K₁‖ * ‖Gz‖) ^ 2 +
        ‖Rz‖ * (‖(1 : 𝔸)‖ + 1) ^ 2 * (‖K₂ - K₁ - t • Kd‖ * ‖Gz‖) := by
  obtain ⟨hu₁, hY₁⟩ := neumann_bound h₁
  obtain ⟨hu₂, hY₂⟩ := neumann_bound h₂
  set Y₁ := Ring.inverse (1 - K₁ * Gz) with hY₁def
  set Y₂ := Ring.inverse (1 - K₂ * Gz) with hY₂def
  have r₁ : (1 - K₁ * Gz) * Y₁ = 1 := Ring.mul_inverse_cancel _ hu₁
  have l₂ : Y₂ * (1 - K₂ * Gz) = 1 := Ring.inverse_mul_cancel _ hu₂
  set D := (K₂ - K₁) * Gz with hD
  have hdiff : Y₂ - Y₁ = Y₂ * D * Y₁ := by
    calc Y₂ - Y₁ = Y₂ * ((1 - K₁ * Gz) * Y₁) - (Y₂ * (1 - K₂ * Gz)) * Y₁ := by
          rw [r₁, l₂, mul_one, one_mul]
      _ = Y₂ * D * Y₁ := by rw [hD]; noncomm_ring
  have h2 : Y₂ - Y₁ = Y₁ * D * Y₁ + Y₂ * D * Y₁ * D * Y₁ := by
    calc Y₂ - Y₁ = Y₂ * D * Y₁ := hdiff
      _ = Y₁ * D * Y₁ + (Y₂ - Y₁) * D * Y₁ := by noncomm_ring
      _ = Y₁ * D * Y₁ + Y₂ * D * Y₁ * D * Y₁ := by rw [hdiff]
  have e : Rz * Y₂ - Rz * Y₁ - t • (Rz * Y₁ * (Kd * Gz) * Y₁) =
      Rz * (Y₂ * D * Y₁ * D * Y₁) + Rz * (Y₁ * ((K₂ - K₁ - t • Kd) * Gz) * Y₁) := by
    rw [← mul_sub, h2, hD]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_add, mul_assoc]
    abel
  rw [e]
  have hc0 : 0 ≤ ‖(1 : 𝔸)‖ + 1 := by positivity
  have hDn : ‖D‖ ≤ ‖K₂ - K₁‖ * ‖Gz‖ := norm_mul_le _ _
  have b1 : ‖Rz * (Y₂ * D * Y₁ * D * Y₁)‖ ≤
      ‖Rz‖ * (‖(1 : 𝔸)‖ + 1) ^ 3 * (‖K₂ - K₁‖ * ‖Gz‖) ^ 2 := by
    have hp : ‖Y₂ * D * Y₁ * D * Y₁‖ ≤ ‖Y₂‖ * ‖D‖ * ‖Y₁‖ * ‖D‖ * ‖Y₁‖ := by
      calc ‖Y₂ * D * Y₁ * D * Y₁‖ ≤ ‖Y₂ * D * Y₁ * D‖ * ‖Y₁‖ := norm_mul_le _ _
        _ ≤ ‖Y₂ * D * Y₁‖ * ‖D‖ * ‖Y₁‖ := by gcongr; exact norm_mul_le _ _
        _ ≤ ‖Y₂ * D‖ * ‖Y₁‖ * ‖D‖ * ‖Y₁‖ := by gcongr; exact norm_mul_le _ _
        _ ≤ ‖Y₂‖ * ‖D‖ * ‖Y₁‖ * ‖D‖ * ‖Y₁‖ := by gcongr; exact norm_mul_le _ _
    have hq : ‖Y₂‖ * ‖D‖ * ‖Y₁‖ * ‖D‖ * ‖Y₁‖ ≤
        (‖(1 : 𝔸)‖ + 1) * (‖K₂ - K₁‖ * ‖Gz‖) * (‖(1 : 𝔸)‖ + 1) * (‖K₂ - K₁‖ * ‖Gz‖) *
          (‖(1 : 𝔸)‖ + 1) := by
      gcongr
    calc ‖Rz * (Y₂ * D * Y₁ * D * Y₁)‖ ≤ ‖Rz‖ * ‖Y₂ * D * Y₁ * D * Y₁‖ := norm_mul_le _ _
      _ ≤ ‖Rz‖ * ((‖(1 : 𝔸)‖ + 1) * (‖K₂ - K₁‖ * ‖Gz‖) * (‖(1 : 𝔸)‖ + 1) *
            (‖K₂ - K₁‖ * ‖Gz‖) * (‖(1 : 𝔸)‖ + 1)) :=
          mul_le_mul_of_nonneg_left (hp.trans hq) (norm_nonneg _)
      _ = ‖Rz‖ * (‖(1 : 𝔸)‖ + 1) ^ 3 * (‖K₂ - K₁‖ * ‖Gz‖) ^ 2 := by ring
  have b2 : ‖Rz * (Y₁ * ((K₂ - K₁ - t • Kd) * Gz) * Y₁)‖ ≤
      ‖Rz‖ * (‖(1 : 𝔸)‖ + 1) ^ 2 * (‖K₂ - K₁ - t • Kd‖ * ‖Gz‖) := by
    have hp : ‖Y₁ * ((K₂ - K₁ - t • Kd) * Gz) * Y₁‖ ≤
        ‖Y₁‖ * (‖K₂ - K₁ - t • Kd‖ * ‖Gz‖) * ‖Y₁‖ := by
      calc ‖Y₁ * ((K₂ - K₁ - t • Kd) * Gz) * Y₁‖
          ≤ ‖Y₁ * ((K₂ - K₁ - t • Kd) * Gz)‖ * ‖Y₁‖ := norm_mul_le _ _
        _ ≤ ‖Y₁‖ * ‖(K₂ - K₁ - t • Kd) * Gz‖ * ‖Y₁‖ := by gcongr; exact norm_mul_le _ _
        _ ≤ ‖Y₁‖ * (‖K₂ - K₁ - t • Kd‖ * ‖Gz‖) * ‖Y₁‖ := by gcongr; exact norm_mul_le _ _
    have hq : ‖Y₁‖ * (‖K₂ - K₁ - t • Kd‖ * ‖Gz‖) * ‖Y₁‖ ≤
        (‖(1 : 𝔸)‖ + 1) * (‖K₂ - K₁ - t • Kd‖ * ‖Gz‖) * (‖(1 : 𝔸)‖ + 1) := by
      gcongr
    calc ‖Rz * (Y₁ * ((K₂ - K₁ - t • Kd) * Gz) * Y₁)‖
        ≤ ‖Rz‖ * ‖Y₁ * ((K₂ - K₁ - t • Kd) * Gz) * Y₁‖ := norm_mul_le _ _
      _ ≤ ‖Rz‖ * ((‖(1 : 𝔸)‖ + 1) * (‖K₂ - K₁ - t • Kd‖ * ‖Gz‖) * (‖(1 : 𝔸)‖ + 1)) :=
          mul_le_mul_of_nonneg_left (hp.trans hq) (norm_nonneg _)
      _ = ‖Rz‖ * (‖(1 : 𝔸)‖ + 1) ^ 2 * (‖K₂ - K₁ - t • Kd‖ * ‖Gz‖) := by ring
  exact (norm_add_le _ _).trans (add_le_add b1 b2)

/-- **Continuity of the derivative integrand**: with `Y_i = (1 - X_iG)⁻¹`,
`RY₂(D₂G)Y₂ - RY₁(D₁G)Y₁ = R[Y₂ΔY₁(D₂G)Y₂ + Y₁((D₂ - D₁)G)Y₂ + Y₁(D₁G)Y₂ΔY₁]`, `Δ = (X₂ - X₁)G`. -/
lemma pdot_integrand_diff {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [HasSummableGeomSeries 𝔸]
    (Rz X₁ X₂ D₁ D₂ Gz : 𝔸) (h₁ : ‖X₁ * Gz‖ < 1 / 2) (h₂ : ‖X₂ * Gz‖ < 1 / 2) :
    ‖Rz * Ring.inverse (1 - X₂ * Gz) * (D₂ * Gz) * Ring.inverse (1 - X₂ * Gz) -
        Rz * Ring.inverse (1 - X₁ * Gz) * (D₁ * Gz) * Ring.inverse (1 - X₁ * Gz)‖ ≤
      ‖Rz‖ * ((‖(1 : 𝔸)‖ + 1) ^ 3 * (‖X₂ - X₁‖ * ‖Gz‖) * (‖D₂‖ * ‖Gz‖) +
        (‖(1 : 𝔸)‖ + 1) ^ 2 * (‖D₂ - D₁‖ * ‖Gz‖) +
        (‖(1 : 𝔸)‖ + 1) ^ 3 * (‖D₁‖ * ‖Gz‖) * (‖X₂ - X₁‖ * ‖Gz‖)) := by
  obtain ⟨hu₁, hY₁⟩ := neumann_bound h₁
  obtain ⟨hu₂, hY₂⟩ := neumann_bound h₂
  set Y₁ := Ring.inverse (1 - X₁ * Gz) with hY₁def
  set Y₂ := Ring.inverse (1 - X₂ * Gz) with hY₂def
  have r₁ : (1 - X₁ * Gz) * Y₁ = 1 := Ring.mul_inverse_cancel _ hu₁
  have l₂ : Y₂ * (1 - X₂ * Gz) = 1 := Ring.inverse_mul_cancel _ hu₂
  set Δ := (X₂ - X₁) * Gz with hΔ
  have hdiff : Y₂ - Y₁ = Y₂ * Δ * Y₁ := by
    calc Y₂ - Y₁ = Y₂ * ((1 - X₁ * Gz) * Y₁) - (Y₂ * (1 - X₂ * Gz)) * Y₁ := by
          rw [r₁, l₂, mul_one, one_mul]
      _ = Y₂ * Δ * Y₁ := by rw [hΔ]; noncomm_ring
  have e : Rz * Y₂ * (D₂ * Gz) * Y₂ - Rz * Y₁ * (D₁ * Gz) * Y₁ =
      Rz * (Y₂ * Δ * Y₁ * (D₂ * Gz) * Y₂ + Y₁ * ((D₂ - D₁) * Gz) * Y₂ +
        Y₁ * (D₁ * Gz) * (Y₂ * Δ * Y₁)) := by
    rw [← hdiff]
    noncomm_ring
  rw [e]
  have hc0 : 0 ≤ ‖(1 : 𝔸)‖ + 1 := by positivity
  have hΔn : ‖Δ‖ ≤ ‖X₂ - X₁‖ * ‖Gz‖ := norm_mul_le _ _
  have hA₂ : ‖D₂ * Gz‖ ≤ ‖D₂‖ * ‖Gz‖ := norm_mul_le _ _
  have hA₁ : ‖D₁ * Gz‖ ≤ ‖D₁‖ * ‖Gz‖ := norm_mul_le _ _
  have hA : ‖(D₂ - D₁) * Gz‖ ≤ ‖D₂ - D₁‖ * ‖Gz‖ := norm_mul_le _ _
  have n5 : ∀ a b c d f : 𝔸, ‖a * b * c * d * f‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ * ‖f‖ := by
    intro a b c d f
    calc ‖a * b * c * d * f‖ ≤ ‖a * b * c * d‖ * ‖f‖ := norm_mul_le _ _
      _ ≤ ‖a * b * c‖ * ‖d‖ * ‖f‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ ‖a * b‖ * ‖c‖ * ‖d‖ * ‖f‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ * ‖f‖ := by gcongr; exact norm_mul_le _ _
  have n3 : ∀ a b c : 𝔸, ‖a * b * c‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ := by
    intro a b c
    calc ‖a * b * c‖ ≤ ‖a * b‖ * ‖c‖ := norm_mul_le _ _
      _ ≤ ‖a‖ * ‖b‖ * ‖c‖ := by gcongr; exact norm_mul_le _ _
  have t1 : ‖Y₂ * Δ * Y₁ * (D₂ * Gz) * Y₂‖ ≤
      (‖(1 : 𝔸)‖ + 1) ^ 3 * (‖X₂ - X₁‖ * ‖Gz‖) * (‖D₂‖ * ‖Gz‖) := by
    refine (n5 _ _ _ _ _).trans ?_
    calc ‖Y₂‖ * ‖Δ‖ * ‖Y₁‖ * ‖D₂ * Gz‖ * ‖Y₂‖
        ≤ (‖(1 : 𝔸)‖ + 1) * (‖X₂ - X₁‖ * ‖Gz‖) * (‖(1 : 𝔸)‖ + 1) * (‖D₂‖ * ‖Gz‖) *
          (‖(1 : 𝔸)‖ + 1) := by gcongr
      _ = _ := by ring
  have t2 : ‖Y₁ * ((D₂ - D₁) * Gz) * Y₂‖ ≤ (‖(1 : 𝔸)‖ + 1) ^ 2 * (‖D₂ - D₁‖ * ‖Gz‖) := by
    refine (n3 _ _ _).trans ?_
    calc ‖Y₁‖ * ‖(D₂ - D₁) * Gz‖ * ‖Y₂‖
        ≤ (‖(1 : 𝔸)‖ + 1) * (‖D₂ - D₁‖ * ‖Gz‖) * (‖(1 : 𝔸)‖ + 1) := by gcongr
      _ = _ := by ring
  have t3 : ‖Y₁ * (D₁ * Gz) * (Y₂ * Δ * Y₁)‖ ≤
      (‖(1 : 𝔸)‖ + 1) ^ 3 * (‖D₁‖ * ‖Gz‖) * (‖X₂ - X₁‖ * ‖Gz‖) := by
    refine (norm_mul_le _ _).trans ?_
    calc ‖Y₁ * (D₁ * Gz)‖ * ‖Y₂ * Δ * Y₁‖ ≤ (‖Y₁‖ * ‖D₁ * Gz‖) * (‖Y₂‖ * ‖Δ‖ * ‖Y₁‖) := by
          gcongr
          · exact norm_mul_le _ _
          · exact n3 _ _ _
      _ ≤ ((‖(1 : 𝔸)‖ + 1) * (‖D₁‖ * ‖Gz‖)) *
            ((‖(1 : 𝔸)‖ + 1) * (‖X₂ - X₁‖ * ‖Gz‖) * (‖(1 : 𝔸)‖ + 1)) := by gcongr
      _ = _ := by ring
  calc ‖Rz * (Y₂ * Δ * Y₁ * (D₂ * Gz) * Y₂ + Y₁ * ((D₂ - D₁) * Gz) * Y₂ +
        Y₁ * (D₁ * Gz) * (Y₂ * Δ * Y₁))‖
      ≤ ‖Rz‖ * ‖Y₂ * Δ * Y₁ * (D₂ * Gz) * Y₂ + Y₁ * ((D₂ - D₁) * Gz) * Y₂ +
          Y₁ * (D₁ * Gz) * (Y₂ * Δ * Y₁)‖ := norm_mul_le _ _
    _ ≤ ‖Rz‖ * (‖Y₂ * Δ * Y₁ * (D₂ * Gz) * Y₂‖ + ‖Y₁ * ((D₂ - D₁) * Gz) * Y₂‖ +
          ‖Y₁ * (D₁ * Gz) * (Y₂ * Δ * Y₁)‖) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by gcongr

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {R : ℂ → E →L[ℂ] E}

lemma inv_relComp_continuousOn {c : ℂ} {r : ℝ} (hRc : ContinuousOn R (sphere c r)) {z₀ : ℂ}
    {K : E →L[ℂ] E} (hQ : ∀ z ∈ sphere c r, IsUnit (1 - relComp R K z₀ z)) :
    ContinuousOn (fun z => Ring.inverse (1 - relComp R K z₀ z)) (sphere c r) := by
  intro z hz
  have hQc : ContinuousOn (fun z => 1 - relComp R K z₀ z) (sphere c r) := by
    unfold relComp
    exact continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc)))
  have hinv : ContinuousAt Ring.inverse (1 - relComp R K z₀ z) := by
    obtain ⟨u, hu⟩ := hQ z hz
    rw [← hu]; exact NormedRing.inverse_continuousAt u
  exact ContinuousAt.comp_continuousWithinAt (f := fun w => 1 - relComp R K z₀ w) hinv (hQc z hz)

/-- The derivative of the Riesz projections at a general parameter:
`(2πi)⁻¹∮R_X(z) X'G(z)(1 - XG(z))⁻¹dz`, i.e. `(2πi)⁻¹∮R_X𝓛̇R_X` when `X' = 𝓛̇R(z₀)`. -/
noncomputable def pdotInt (R : ℂ → E →L[ℂ] E) (X Xd : E →L[ℂ] E) (z₀ c : ℂ) (r : ℝ) :
    E →L[ℂ] E :=
  (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r),
    pertRes R X z₀ z * relComp R Xd z₀ z * Ring.inverse (1 - relComp R X z₀ z)

/-- **Differentiability of the perturbed Riesz projections at a general parameter**
(`rc9:reg`(c)): wherever `K` is differentiable and the Neumann factor is at most `1/4` on the
circle, `β ↦ Π_β = (2πi)⁻¹∮R_β` has derivative `pdotInt R K_β K̇_β`. -/
theorem rieszP_pert_hasDerivAt_at {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hRc : ContinuousOn R (sphere c r)) (z₀ : ℂ) {K : ℝ → E →L[ℂ] E} {Kd : E →L[ℂ] E} {β₁ : ℝ}
    (hK : HasDerivAt K Kd β₁) (hsmall : ∀ z ∈ sphere c r, ‖relComp R (K β₁) z₀ z‖ ≤ 1 / 4) :
    HasDerivAt (fun β => rieszP (pertRes R (K β) z₀) c r) (pdotInt R (K β₁) Kd z₀ c r) β₁ := by
  have hGc : ContinuousOn (fun z => 1 + (z₀ - z) • R z) (sphere c r) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc)
  obtain ⟨M, hM⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hRc
  obtain ⟨N, hN⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hGc
  obtain ⟨M₁, hM1, hMb⟩ : ∃ M₁ : ℝ, 1 ≤ M₁ ∧ ∀ z ∈ sphere c r, ‖R z‖ ≤ M₁ :=
    ⟨max M 1, le_max_right _ _, fun z hz => (hM z hz).trans (le_max_left _ _)⟩
  obtain ⟨N₁, hN1, hNb⟩ : ∃ N₁ : ℝ, 1 ≤ N₁ ∧ ∀ z ∈ sphere c r, ‖1 + (z₀ - z) • R z‖ ≤ N₁ :=
    ⟨max N 1, le_max_right _ _, fun z hz => (hN z hz).trans (le_max_left _ _)⟩
  have hM0 : 0 < M₁ := by linarith
  have hN0 : 0 < N₁ := by linarith
  have hone : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hKo := hasDerivAt_iff_isLittleO.mp hK
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨C₁, hC₁, hC0⟩ : ∃ C₁ : ℝ, C₁ = ‖Kd‖ + 1 ∧ 0 < C₁ := ⟨_, rfl, by positivity⟩
  have hε₁pos : 0 < ε / (8 * r * M₁ * N₁) := by positivity
  have hA := Asymptotics.isLittleO_iff.mp hKo hε₁pos
  have hB := Asymptotics.isLittleO_iff.mp hKo one_pos
  obtain ⟨δ, hδpos, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (8 * C₁ * N₁) ≤ 1 ∧
      δ * (16 * r * M₁ * C₁ ^ 2 * N₁ ^ 2) ≤ ε := by
    refine ⟨min (1 / (8 * C₁ * N₁)) (ε / (16 * r * M₁ * C₁ ^ 2 * N₁ ^ 2)), by positivity, ?_, ?_⟩
    · calc min (1 / (8 * C₁ * N₁)) (ε / (16 * r * M₁ * C₁ ^ 2 * N₁ ^ 2)) * (8 * C₁ * N₁)
          ≤ 1 / (8 * C₁ * N₁) * (8 * C₁ * N₁) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = 1 := div_mul_cancel₀ _ (by positivity)
    · calc min (1 / (8 * C₁ * N₁)) (ε / (16 * r * M₁ * C₁ ^ 2 * N₁ ^ 2)) *
            (16 * r * M₁ * C₁ ^ 2 * N₁ ^ 2)
          ≤ ε / (16 * r * M₁ * C₁ ^ 2 * N₁ ^ 2) * (16 * r * M₁ * C₁ ^ 2 * N₁ ^ 2) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hA, hB, Metric.ball_mem_nhds β₁ hδpos] with β hβA hβB hβδ
  rw [Metric.mem_ball, Real.dist_eq] at hβδ
  simp only [Real.norm_eq_abs] at hβA hβB ⊢
  have hsm : ∀ X : E →L[ℂ] E, (β - β₁) • X = ((β - β₁ : ℝ) : ℂ) • X :=
    fun X => (Complex.coe_smul _ X).symm
  rw [hsm] at hβA hβB
  set tc : ℂ := ((β - β₁ : ℝ) : ℂ) with htc
  have hnt : ‖tc‖ = |β - β₁| := by rw [htc, Complex.norm_real, Real.norm_eq_abs]
  have hKn : ‖K β - K β₁‖ ≤ C₁ * |β - β₁| := by
    calc ‖K β - K β₁‖ = ‖(K β - K β₁ - tc • Kd) + tc • Kd‖ := by rw [sub_add_cancel]
      _ ≤ ‖K β - K β₁ - tc • Kd‖ + ‖tc • Kd‖ := norm_add_le _ _
      _ ≤ 1 * |β - β₁| + |β - β₁| * ‖Kd‖ := by rw [norm_smul, hnt]; linarith
      _ = C₁ * |β - β₁| := by rw [hC₁]; ring
  have ht1 : |β - β₁| * (8 * C₁ * N₁) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hβδ.le (by positivity)).trans hδ1
  have ht2 : |β - β₁| * (16 * r * M₁ * C₁ ^ 2 * N₁ ^ 2) ≤ ε :=
    (mul_le_mul_of_nonneg_right hβδ.le (by positivity)).trans hδ2
  have hΔ : ∀ z ∈ sphere c r,
      ‖K β - K β₁‖ * ‖1 + (z₀ - z) • R z‖ ≤ C₁ * |β - β₁| * N₁ := fun z hz =>
    mul_le_mul hKn (hNb z hz) (norm_nonneg _) (by positivity)
  have hQ1 : ∀ z ∈ sphere c r, ‖K β₁ * (1 + (z₀ - z) • R z)‖ < 1 / 2 := fun z hz =>
    lt_of_le_of_lt (hsmall z hz) (by norm_num)
  have hQ2 : ∀ z ∈ sphere c r, ‖K β * (1 + (z₀ - z) • R z)‖ < 1 / 2 := by
    intro z hz
    have e : K β * (1 + (z₀ - z) • R z) =
        K β₁ * (1 + (z₀ - z) • R z) + (K β - K β₁) * (1 + (z₀ - z) • R z) := by
      rw [← add_mul, add_sub_cancel]
    rw [e]
    calc ‖K β₁ * (1 + (z₀ - z) • R z) + (K β - K β₁) * (1 + (z₀ - z) • R z)‖
        ≤ ‖K β₁ * (1 + (z₀ - z) • R z)‖ + ‖(K β - K β₁) * (1 + (z₀ - z) • R z)‖ :=
          norm_add_le _ _
      _ ≤ 1 / 4 + C₁ * |β - β₁| * N₁ :=
          add_le_add (hsmall z hz) ((norm_mul_le _ _).trans (hΔ z hz))
      _ < 1 / 2 := by nlinarith
  have hpt : ∀ z ∈ sphere c r,
      ‖pertRes R (K β) z₀ z - pertRes R (K β₁) z₀ z - tc • (pertRes R (K β₁) z₀ z *
          relComp R Kd z₀ z * Ring.inverse (1 - relComp R (K β₁) z₀ z))‖ ≤
        M₁ * 2 ^ 3 * (C₁ * |β - β₁| * N₁) ^ 2 +
          M₁ * 2 ^ 2 * (ε / (8 * r * M₁ * N₁) * |β - β₁| * N₁) := by
    intro z hz
    have h := pert_remainder_at (R z) (K β₁) (K β) Kd (1 + (z₀ - z) • R z) tc (hQ1 z hz)
      (hQ2 z hz)
    refine h.trans ?_
    have hRz := hMb z hz
    have hGz := hNb z hz
    have h12 : ‖(1 : E →L[ℂ] E)‖ + 1 ≤ 2 := by linarith
    have hΔz := hΔ z hz
    have hAz : ‖K β - K β₁ - tc • Kd‖ * ‖1 + (z₀ - z) • R z‖ ≤
        ε / (8 * r * M₁ * N₁) * |β - β₁| * N₁ :=
      mul_le_mul hβA hGz (norm_nonneg _) (by positivity)
    gcongr
  have hRβc : ContinuousOn (pertRes R (K β) z₀) (sphere c r) :=
    pertRes_continuousOn hRc fun z hz =>
      isUnit_one_sub_of_norm_lt_one ((hQ2 z hz).trans (by norm_num))
  have hRβ₁c : ContinuousOn (pertRes R (K β₁) z₀) (sphere c r) :=
    pertRes_continuousOn hRc fun z hz =>
      isUnit_one_sub_of_norm_lt_one ((hQ1 z hz).trans (by norm_num))
  have hinvc := inv_relComp_continuousOn hRc (K := K β₁) (z₀ := z₀) fun z hz =>
    isUnit_one_sub_of_norm_lt_one ((hQ1 z hz).trans (by norm_num))
  have hdc : ContinuousOn (fun z => pertRes R (K β₁) z₀ z * relComp R Kd z₀ z *
      Ring.inverse (1 - relComp R (K β₁) z₀ z)) (sphere c r) :=
    (hRβ₁c.mul (continuousOn_const.mul hGc)).mul hinvc
  have iβ : CircleIntegrable (pertRes R (K β) z₀) c r := hRβc.circleIntegrable hr.le
  have iβ₁ : CircleIntegrable (pertRes R (K β₁) z₀) c r := hRβ₁c.circleIntegrable hr.le
  have i1 : CircleIntegrable (fun z => pertRes R (K β) z₀ z - pertRes R (K β₁) z₀ z) c r :=
    iβ.sub iβ₁
  have i2 : CircleIntegrable (fun z => tc • (pertRes R (K β₁) z₀ z * relComp R Kd z₀ z *
      Ring.inverse (1 - relComp R (K β₁) z₀ z))) c r :=
    (hdc.const_smul tc).circleIntegrable hr.le
  have hident : rieszP (pertRes R (K β) z₀) c r - rieszP (pertRes R (K β₁) z₀) c r -
      (β - β₁) • pdotInt R (K β₁) Kd z₀ c r =
      (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r),
        (pertRes R (K β) z₀ z - pertRes R (K β₁) z₀ z - tc • (pertRes R (K β₁) z₀ z *
          relComp R Kd z₀ z * Ring.inverse (1 - relComp R (K β₁) z₀ z))) := by
    rw [hsm, circleIntegral.integral_sub i1 i2, circleIntegral.integral_sub iβ iβ₁,
      circleIntegral.integral_smul]
    simp only [rieszP, cInt, pdotInt, one_smul, smul_sub]
    rw [smul_comm tc ((2 * π * I : ℂ)⁻¹)]
  rw [hident]
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hpt).trans ?_
  have e2 : r * (M₁ * 2 ^ 2 * (ε / (8 * r * M₁ * N₁) * |β - β₁| * N₁)) = ε / 2 * |β - β₁| := by
    field_simp
    ring
  have e1 : r * (M₁ * 2 ^ 3 * (C₁ * |β - β₁| * N₁) ^ 2) ≤ ε / 2 * |β - β₁| := by
    have := mul_le_mul_of_nonneg_left ht2 (abs_nonneg (β - β₁))
    nlinarith [abs_nonneg (β - β₁)]
  nlinarith [abs_nonneg (β - β₁)]

/-- **The Riesz projections of a relatively differentiable family are differentiable at every
parameter near `β₀`** (`rc9:reg`(c)): if `K_{β₀} = 0` and `K` has derivative `K̇_β` at every `β`
near `β₀`, then `β ↦ Π_β` has derivative `pdotInt R K_β K̇_β` there. -/
theorem rieszP_pert_eventually_hasDerivAt {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hRc : ContinuousOn R (sphere c r)) (z₀ : ℂ) {K Kd : ℝ → E →L[ℂ] E} {β₀ : ℝ}
    (hK0 : K β₀ = 0) (hK : ∀ᶠ β in 𝓝 β₀, HasDerivAt K (Kd β) β) :
    ∀ᶠ β in 𝓝 β₀, HasDerivAt (fun β => rieszP (pertRes R (K β) z₀) c r)
      (pdotInt R (K β) (Kd β) z₀ c r) β := by
  have hGc : ContinuousOn (fun z => 1 + (z₀ - z) • R z) (sphere c r) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc)
  obtain ⟨N, hN⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hGc
  have hN1 : 0 < max N 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKc : Tendsto K (𝓝 β₀) (𝓝 0) := by
    have := hK.self_of_nhds.continuousAt.tendsto
    rwa [hK0] at this
  have hev : ∀ᶠ β in 𝓝 β₀, ‖K β‖ < 1 / (4 * max N 1) := by
    have h := hKc.norm
    rw [norm_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hK, hev] with β hβ hβs
  refine rieszP_pert_hasDerivAt_at hr hRc z₀ hβ fun z hz => ?_
  calc ‖relComp R (K β) z₀ z‖ ≤ ‖K β‖ * ‖1 + (z₀ - z) • R z‖ := norm_mul_le _ _
    _ ≤ 1 / (4 * max N 1) * max N 1 :=
        mul_le_mul hβs.le ((hN z hz).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
    _ = 1 / 4 := by field_simp

/-- **Continuity of the projection derivative** in the Neumann factor and its derivative. -/
theorem pdotInt_continuousAt {c : ℂ} {r : ℝ} (hr : 0 < r) (hRc : ContinuousOn R (sphere c r))
    (z₀ : ℂ) {X Xd : ℝ → E →L[ℂ] E} {β₁ : ℝ} (hX : ContinuousAt X β₁)
    (hXd : ContinuousAt Xd β₁) (hsmall : ∀ z ∈ sphere c r, ‖relComp R (X β₁) z₀ z‖ ≤ 1 / 4) :
    ContinuousAt (fun β => pdotInt R (X β) (Xd β) z₀ c r) β₁ := by
  have hGc : ContinuousOn (fun z => 1 + (z₀ - z) • R z) (sphere c r) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc)
  obtain ⟨M, hM⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hRc
  obtain ⟨N, hN⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hGc
  obtain ⟨M₁, hM1, hMb⟩ : ∃ M₁ : ℝ, 1 ≤ M₁ ∧ ∀ z ∈ sphere c r, ‖R z‖ ≤ M₁ :=
    ⟨max M 1, le_max_right _ _, fun z hz => (hM z hz).trans (le_max_left _ _)⟩
  obtain ⟨N₁, hN1, hNb⟩ : ∃ N₁ : ℝ, 1 ≤ N₁ ∧ ∀ z ∈ sphere c r, ‖1 + (z₀ - z) • R z‖ ≤ N₁ :=
    ⟨max N 1, le_max_right _ _, fun z hz => (hN z hz).trans (le_max_left _ _)⟩
  have hM0 : 0 < M₁ := by linarith
  have hN0 : 0 < N₁ := by linarith
  have hone : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h1 : ContinuousAt (fun β => ‖X β - X β₁‖) β₁ := (hX.sub continuousAt_const).norm
  have h2 : ContinuousAt (fun β => ‖Xd β - Xd β₁‖) β₁ := (hXd.sub continuousAt_const).norm
  have h3 : ContinuousAt (fun β => ‖Xd β‖) β₁ := hXd.norm
  have hFc : ContinuousAt (fun β => r * (M₁ * (2 ^ 3 * (‖X β - X β₁‖ * N₁) * (‖Xd β‖ * N₁) +
      2 ^ 2 * (‖Xd β - Xd β₁‖ * N₁) + 2 ^ 3 * (‖Xd β₁‖ * N₁) * (‖X β - X β₁‖ * N₁)))) β₁ := by
    fun_prop
  have hFt : Tendsto (fun β => r * (M₁ * (2 ^ 3 * (‖X β - X β₁‖ * N₁) * (‖Xd β‖ * N₁) +
      2 ^ 2 * (‖Xd β - Xd β₁‖ * N₁) + 2 ^ 3 * (‖Xd β₁‖ * N₁) * (‖X β - X β₁‖ * N₁))))
      (𝓝 β₁) (𝓝 0) := by
    have := hFc.tendsto
    simp only [sub_self, norm_zero, zero_mul, mul_zero, add_zero] at this
    exact this
  have hev : ∀ᶠ β in 𝓝 β₁, ‖X β - X β₁‖ < 1 / (8 * N₁) := by
    have h := h1.tendsto
    simp only [sub_self, norm_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun β => norm_nonneg _) ?_ hFt
  filter_upwards [hev] with β hβ
  have hQ1 : ∀ z ∈ sphere c r, ‖X β₁ * (1 + (z₀ - z) • R z)‖ < 1 / 2 := fun z hz =>
    lt_of_le_of_lt (hsmall z hz) (by norm_num)
  have hQ2 : ∀ z ∈ sphere c r, ‖X β * (1 + (z₀ - z) • R z)‖ < 1 / 2 := by
    intro z hz
    have e : X β * (1 + (z₀ - z) • R z) =
        X β₁ * (1 + (z₀ - z) • R z) + (X β - X β₁) * (1 + (z₀ - z) • R z) := by
      rw [← add_mul, add_sub_cancel]
    have hd : ‖(X β - X β₁) * (1 + (z₀ - z) • R z)‖ ≤ 1 / (8 * N₁) * N₁ :=
      (norm_mul_le _ _).trans (mul_le_mul hβ.le (hNb z hz) (norm_nonneg _) (by positivity))
    have hq : 1 / (8 * N₁) * N₁ = 1 / 8 := by field_simp
    rw [e]
    calc ‖X β₁ * (1 + (z₀ - z) • R z) + (X β - X β₁) * (1 + (z₀ - z) • R z)‖
        ≤ ‖X β₁ * (1 + (z₀ - z) • R z)‖ + ‖(X β - X β₁) * (1 + (z₀ - z) • R z)‖ :=
          norm_add_le _ _
      _ ≤ 1 / 4 + 1 / 8 := add_le_add (hsmall z hz) (hd.trans hq.le)
      _ < 1 / 2 := by norm_num
  have hpt : ∀ z ∈ sphere c r,
      ‖pertRes R (X β) z₀ z * relComp R (Xd β) z₀ z * Ring.inverse (1 - relComp R (X β) z₀ z) -
        pertRes R (X β₁) z₀ z * relComp R (Xd β₁) z₀ z *
          Ring.inverse (1 - relComp R (X β₁) z₀ z)‖ ≤
        M₁ * (2 ^ 3 * (‖X β - X β₁‖ * N₁) * (‖Xd β‖ * N₁) + 2 ^ 2 * (‖Xd β - Xd β₁‖ * N₁) +
          2 ^ 3 * (‖Xd β₁‖ * N₁) * (‖X β - X β₁‖ * N₁)) := by
    intro z hz
    have h := pdot_integrand_diff (R z) (X β₁) (X β) (Xd β₁) (Xd β) (1 + (z₀ - z) • R z)
      (hQ1 z hz) (hQ2 z hz)
    refine h.trans ?_
    have hRz := hMb z hz
    have hGz := hNb z hz
    have h12 : ‖(1 : E →L[ℂ] E)‖ + 1 ≤ 2 := by linarith
    gcongr
  have hcont : ∀ Y : E →L[ℂ] E, (∀ z ∈ sphere c r, ‖Y * (1 + (z₀ - z) • R z)‖ < 1 / 2) →
      ∀ Yd : E →L[ℂ] E, ContinuousOn (fun z => pertRes R Y z₀ z * relComp R Yd z₀ z *
        Ring.inverse (1 - relComp R Y z₀ z)) (sphere c r) := by
    intro Y hY Yd
    have hu : ∀ z ∈ sphere c r, IsUnit (1 - relComp R Y z₀ z) := fun z hz =>
      isUnit_one_sub_of_norm_lt_one ((hY z hz).trans (by norm_num))
    exact ((pertRes_continuousOn hRc hu).mul (continuousOn_const.mul hGc)).mul
      (inv_relComp_continuousOn hRc hu)
  have iβ := (hcont (X β) hQ2 (Xd β)).circleIntegrable hr.le
  have iβ₁ := (hcont (X β₁) hQ1 (Xd β₁)).circleIntegrable hr.le
  have hident : pdotInt R (X β) (Xd β) z₀ c r - pdotInt R (X β₁) (Xd β₁) z₀ c r =
      (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r),
        (pertRes R (X β) z₀ z * relComp R (Xd β) z₀ z * Ring.inverse (1 - relComp R (X β) z₀ z) -
          pertRes R (X β₁) z₀ z * relComp R (Xd β₁) z₀ z *
            Ring.inverse (1 - relComp R (X β₁) z₀ z)) := by
    simp only [pdotInt]
    rw [← smul_sub, circleIntegral.integral_sub iβ iβ₁]
  rw [hident]
  exact circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hpt

/-- **`C¹` dependence of the Riesz projections** (`rc9:reg`(c)): if `K_{β₀} = 0` and near `β₀`
the relative difference `K` is differentiable with a derivative `K̇` continuous there, then near
`β₀` the projections `Π_β` are differentiable with continuous derivative `pdotInt R K_β K̇_β`. -/
theorem rieszP_pert_C1 {c : ℂ} {r : ℝ} (hr : 0 < r) (hRc : ContinuousOn R (sphere c r))
    (z₀ : ℂ) {K Kd : ℝ → E →L[ℂ] E} {β₀ : ℝ} (hK0 : K β₀ = 0)
    (hK : ∀ᶠ β in 𝓝 β₀, HasDerivAt K (Kd β) β) (hKd : ∀ᶠ β in 𝓝 β₀, ContinuousAt Kd β) :
    ∀ᶠ β in 𝓝 β₀, HasDerivAt (fun β => rieszP (pertRes R (K β) z₀) c r)
        (pdotInt R (K β) (Kd β) z₀ c r) β ∧
      ContinuousAt (fun β => pdotInt R (K β) (Kd β) z₀ c r) β := by
  have hGc : ContinuousOn (fun z => 1 + (z₀ - z) • R z) (sphere c r) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc)
  obtain ⟨N, hN⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hGc
  have hN1 : 0 < max N 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKc : Tendsto K (𝓝 β₀) (𝓝 0) := by
    have := hK.self_of_nhds.continuousAt.tendsto
    rwa [hK0] at this
  have hev : ∀ᶠ β in 𝓝 β₀, ‖K β‖ < 1 / (4 * max N 1) := by
    have h := hKc.norm
    rw [norm_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hK, hKd, hev] with β hβ hβd hβs
  have hsm : ∀ z ∈ sphere c r, ‖relComp R (K β) z₀ z‖ ≤ 1 / 4 := fun z hz => by
    calc ‖relComp R (K β) z₀ z‖ ≤ ‖K β‖ * ‖1 + (z₀ - z) • R z‖ := norm_mul_le _ _
      _ ≤ 1 / (4 * max N 1) * max N 1 :=
          mul_le_mul hβs.le ((hN z hz).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
      _ = 1 / 4 := by field_simp
  exact ⟨rieszP_pert_hasDerivAt_at hr hRc z₀ hβ hsm,
    pdotInt_continuousAt hr hRc z₀ hβ.continuousAt hβd hsm⟩

end Family

section Eigen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}

/-- **A rank-one Riesz projection has exactly one eigenvalue inside its circle**, with
`(z - λ)R(z)Π = Π` on the resolvent set. -/
theorem rank_one_eigenvalue (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z)) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : sphere c r ⊆ U)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) = 1) :
    ∃ lam : ℂ, dist lam c < r ∧
      (∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → T u = μ • (u : E) → dist μ c < r → μ = lam) ∧
      ∀ g, ∀ z ∈ U, (z - lam) • R z (rieszP R c r g) = rieszP R c r g := by
  obtain ⟨hid, hfin, -, hm, hcomm, -, hout⟩ := riesz_package H hU hRd hcpt hr hS
  have hP0 : rieszP R c r ≠ 0 := by
    intro h
    rw [h, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot] at hrank
    exact zero_ne_one hrank
  have hcomm' : ∀ u : D, T ⟨rieszP R c r u, hm u⟩ = rieszP R c r (T u) := fun u => by
    obtain ⟨h, e⟩ := hcomm u
    exact e
  obtain ⟨w, μ, hw0, hPw, hTw⟩ := exists_eigen_of_idem hid hfin hm hcomm' hP0
  have hμ : dist μ c < r := by
    refine lt_of_le_of_ne (not_lt.mp fun h => hw0 ?_) fun h => ?_
    · rw [← hPw]; exact hout w μ hTw h
    · have := H.apply_eigen (hS (mem_sphere.mpr h)) w hTw
      rw [sub_self, zero_smul] at this
      exact hw0 this.symm
  have honly : ∀ (u : D) (μ' : ℂ), (u : E) ≠ 0 → T u = μ' • (u : E) → dist μ' c < r →
      μ' = μ := by
    intro u μ' hu0 hu hμ'
    have hPu : rieszP R c r u = u :=
      ((rieszP_eigen_iff H hr.le hS (hRd.continuousOn.mono hS) u hu0 hu).1).mp hμ'
    have hwV : (w : E) ∈ LinearMap.range (rieszP R c r : E →ₗ[ℂ] E) := ⟨w, hPw⟩
    have hwne : (⟨(w : E), hwV⟩ : LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) ≠ 0 :=
      fun h => hw0 (congrArg Subtype.val h)
    obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' _ hwne).mp hrank ⟨u, ⟨u, hPu⟩⟩
    have hut : (u : E) = t • (w : E) := (congrArg Subtype.val ht).symm
    have hud : u = t • w := Subtype.ext hut
    have h1 : T u = μ • (u : E) := by
      rw [hud, map_smul, hTw, Submodule.coe_smul, smul_comm]
    have h2 : (μ' - μ) • (u : E) = 0 := by rw [sub_smul, ← hu, ← h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hu0)
  exact ⟨μ, hμ, honly, fun g z hz =>
    (rieszP_eigen_range H hU hRd hcpt hr hS hrank honly g hz).2⟩

/-- **Differentiability of the eigenvalue of a rank-one branch** (`rc9:reg`(c)): if
`(z₁ - λ_β)R_β(z₁)Π_β = Π_β` near `β₀`, `β ↦ R_β(z₁)` and `β ↦ Π_β` are differentiable at
`β₀` and `ψ(Π_{β₀}φ) ≠ 0`, then `λ_β = z₁ - ψ(Π_βφ)/ψ(R_β(z₁)Π_βφ)` is differentiable at `β₀`. -/
theorem eigenvalue_hasDerivAt {Rz Pβ : ℝ → E →L[ℂ] E} {lam : ℝ → ℂ} {z₁ : ℂ} {β₀ : ℝ}
    {Rd Pd : E →L[ℂ] E} (hR : HasDerivAt Rz Rd β₀) (hP : HasDerivAt Pβ Pd β₀)
    (heig : ∀ᶠ β in 𝓝 β₀, ∀ g, (z₁ - lam β) • Rz β (Pβ β g) = Pβ β g)
    (ψ : E →L[ℂ] ℂ) (φ : E) (hψ : ψ (Pβ β₀ φ) ≠ 0) :
    ∃ ld : ℂ, HasDerivAt lam ld β₀ := by
  have hd : HasDerivAt (fun β => ψ (Pβ β φ)) (ψ (Pd φ)) β₀ := by
    have h1 : HasDerivAt (fun β => Pβ β φ) (Pd φ) β₀ :=
      ((ContinuousLinearMap.apply ℂ E φ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β₀ hP
    exact (ψ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β₀ h1
  have hn : HasDerivAt (fun β => ψ (Rz β (Pβ β φ))) (ψ ((Rd * Pβ β₀ + Rz β₀ * Pd) φ)) β₀ := by
    have h0 : HasDerivAt (fun β => Rz β * Pβ β) (Rd * Pβ β₀ + Rz β₀ * Pd) β₀ := hR.mul hP
    have h1 : HasDerivAt (fun β => (Rz β * Pβ β) φ) ((Rd * Pβ β₀ + Rz β₀ * Pd) φ) β₀ :=
      ((ContinuousLinearMap.apply ℂ E φ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β₀ h0
    exact (ψ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β₀ h1
  have hrel : ∀ᶠ β in 𝓝 β₀, (z₁ - lam β) * ψ (Rz β (Pβ β φ)) = ψ (Pβ β φ) := by
    filter_upwards [heig] with β hβ
    have := congrArg ψ (hβ φ)
    rwa [map_smul, smul_eq_mul] at this
  have hn0 : ψ (Rz β₀ (Pβ β₀ φ)) ≠ 0 := by
    intro h
    have := hrel.self_of_nhds
    rw [h, mul_zero] at this
    exact hψ this.symm
  have hnc : ∀ᶠ β in 𝓝 β₀, ψ (Rz β (Pβ β φ)) ≠ 0 := hn.continuousAt.eventually_ne hn0
  have hlam : (fun β => z₁ - ψ (Pβ β φ) / ψ (Rz β (Pβ β φ))) =ᶠ[𝓝 β₀] lam := by
    filter_upwards [hrel, hnc] with β h1 h2
    show z₁ - ψ (Pβ β φ) / ψ (Rz β (Pβ β φ)) = lam β
    rw [← h1, mul_div_cancel_right₀ _ h2]
    ring
  exact ⟨_, ((hasDerivAt_const β₀ z₁).sub (hd.div hn hn0)).congr_of_eventuallyEq hlam.symm⟩

/-- **Lemma `rc9:reg`(c) for a simple eigenvalue**: in the setting of `riesz_simple_branch`,
there is a function `λ_β` which, for `β` near `β₀`, is the unique eigenvalue of `T_β` inside
the circle, with `(z - λ_β)R_β(z)Π_β = Π_β`, and `λ_β` is differentiable at `β₀`. -/
theorem riesz_eigen_branch (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z)) {lam : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : sphere lam r ⊆ U)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R lam r : E →ₗ[ℂ] E)) = 1)
    (hdisc : ∀ z, dist z lam ≤ r → z ≠ lam → z ∈ U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) {Ld : D →ₗ[ℂ] E} {A₀ : E →L[ℂ] E}
    (hA₀ : ∀ g, A₀ g = Ld ⟨R z₀ g, H.mem z₀ hz₀ g⟩)
    {Tβ : ℝ → D →ₗ[ℂ] E} {K : ℝ → E →L[ℂ] E} {β₀ : ℝ}
    (hK : ∀ β g, K β g = Tβ β ⟨R z₀ g, H.mem z₀ hz₀ g⟩ - T ⟨R z₀ g, H.mem z₀ hz₀ g⟩)
    (hKd : HasDerivAt K A₀ β₀) (hT0 : Tβ β₀ = T) :
    ∃ lamβ : ℝ → ℂ, (∀ᶠ β in 𝓝 β₀, dist (lamβ β) lam < r ∧
        (∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → Tβ β u = μ • (u : E) → dist μ lam < r → μ = lamβ β) ∧
        ∀ g, ∀ z ∈ {z | z ∈ U ∧ IsUnit (1 - relComp R (K β) z₀ z)},
          (z - lamβ β) • pertRes R (K β) z₀ z (rieszP (pertRes R (K β) z₀) lam r g) =
            rieszP (pertRes R (K β) z₀) lam r g) ∧
      ∃ ld : ℂ, HasDerivAt lamβ ld β₀ := by
  obtain ⟨hres, hev, Pd, hderiv, -⟩ :=
    riesz_simple_branch H hU hRd hcpt hr hS hrank hdisc hz₀ hA₀ hK hKd hT0
  have hK0 : K β₀ = 0 := by
    ext g; simp [hK, hT0]
  -- the eigenvalue exists eventually
  have hex : ∀ᶠ β in 𝓝 β₀, ∃ l : ℂ, dist l lam < r ∧
      (∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → Tβ β u = μ • (u : E) → dist μ lam < r → μ = l) ∧
      ∀ g, ∀ z ∈ {z | z ∈ U ∧ IsUnit (1 - relComp R (K β) z₀ z)},
        (z - l) • pertRes R (K β) z₀ z (rieszP (pertRes R (K β) z₀) lam r g) =
          rieszP (pertRes R (K β) z₀) lam r g := by
    filter_upwards [hev] with β ⟨hsub, hrk⟩
    obtain ⟨hVo, hVd, hVc⟩ := pert_open_diff hU hRd hcpt z₀ (K β)
    exact rank_one_eigenvalue (hres β) hVo hVd hVc hr hsub hrk
  classical
  let lamβ : ℝ → ℂ := fun β => if h : ∃ l : ℂ, dist l lam < r ∧
      (∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → Tβ β u = μ • (u : E) → dist μ lam < r → μ = l) ∧
      ∀ g, ∀ z ∈ {z | z ∈ U ∧ IsUnit (1 - relComp R (K β) z₀ z)},
        (z - l) • pertRes R (K β) z₀ z (rieszP (pertRes R (K β) z₀) lam r g) =
          rieszP (pertRes R (K β) z₀) lam r g then h.choose else 0
  have hspec : ∀ᶠ β in 𝓝 β₀, dist (lamβ β) lam < r ∧
      (∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → Tβ β u = μ • (u : E) → dist μ lam < r → μ = lamβ β) ∧
      ∀ g, ∀ z ∈ {z | z ∈ U ∧ IsUnit (1 - relComp R (K β) z₀ z)},
        (z - lamβ β) • pertRes R (K β) z₀ z (rieszP (pertRes R (K β) z₀) lam r g) =
          rieszP (pertRes R (K β) z₀) lam r g := by
    filter_upwards [hex] with β h
    have e : lamβ β = h.choose := dif_pos h
    rw [e]
    exact h.choose_spec
  refine ⟨lamβ, hspec, ?_⟩
  -- the point `z₁ = λ + r` on the circle
  set z₁ : ℂ := lam + r with hz₁
  have hz₁s : z₁ ∈ sphere lam r := by
    rw [hz₁, mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
  -- `β ↦ R_β(z₁)` is differentiable at `β₀`
  have hA : HasDerivAt (fun β => 1 - K β * (1 + (z₀ - z₁) • R z₁))
      (-(A₀ * (1 + (z₀ - z₁) • R z₁))) β₀ := by
    exact (hKd.mul_const (1 + (z₀ - z₁) • R z₁)).const_sub 1
  have hA1 : 1 - K β₀ * (1 + (z₀ - z₁) • R z₁) = ((1 : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) := by
    rw [hK0, zero_mul, sub_zero, Units.val_one]
  have hinv := ring_inverse_hasDerivAt (1 : (E →L[ℂ] E)ˣ) hA hA1
  have hRz : HasDerivAt (fun β => pertRes R (K β) z₀ z₁) _ β₀ := hinv.const_mul (R z₁)
  -- the eigen relation at `z₁`, eventually
  have heig : ∀ᶠ β in 𝓝 β₀, ∀ g, (z₁ - lamβ β) • pertRes R (K β) z₀ z₁
      (rieszP (pertRes R (K β) z₀) lam r g) = rieszP (pertRes R (K β) z₀) lam r g := by
    filter_upwards [hspec, hev] with β h hb
    exact fun g => h.2.2 g z₁ (hb.1 hz₁s)
  -- a test vector and functional
  have hbase : pertRes R (K β₀) z₀ = R := by
    funext z; simp [pertRes, relComp, hK0]
  have hP0 : rieszP R lam r ≠ 0 := by
    intro h
    rw [h, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot] at hrank
    exact zero_ne_one hrank
  obtain ⟨φ, hφ⟩ : ∃ φ, rieszP R lam r φ ≠ 0 := by
    by_contra h
    push Not at h
    exact hP0 (ContinuousLinearMap.ext h)
  obtain ⟨ψ, -, hψ⟩ := exists_dual_vector ℂ (rieszP R lam r φ) (norm_ne_zero_iff.mpr hφ)
  have hψ0 : ψ (rieszP (pertRes R (K β₀) z₀) lam r φ) ≠ 0 := by
    rw [hbase, hψ]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hφ)
  exact eigenvalue_hasDerivAt hRz hderiv heig ψ φ hψ0

end Eigen

end ThermoBlowup
