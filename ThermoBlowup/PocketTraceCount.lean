/-
Copyright (c) 2026. All rights reserved.

# The count on the pocket circles (`pocketv4:two`)

On any circle `C(z₀, r)` in the resolvent sets of the scalar and coupled operators, where the
Schur family is invertible and close to the threshold model `S₀ + c_out u⟨v, ·⟩` relative to the
inverse, the number of coupled eigenvalues inside (the rank of the Riesz projection) is the number
of scalar eigenvalues inside plus the winding number of `c_out`:
`rank P_𝓛 = rank P_Φ + rank P_Γ + (2πi)⁻¹∮c_out'/c_out` (`pocket_count_formula`). This is the
`det₂`-free form of the pole-aware formula `centralv4:countformula` with model winding. With the data of the pocket circles
(`PocketCircle`, `pocket_count_family_data`) this gives `rank P_𝓛 = 0 + 0 + 1` on the weak circles
and `1 + 1 - 1` on the central pocket circle (`pocketv4_two_ranks_family`).
-/
import ThermoBlowup.CentralTraceCount
import ThermoBlowup.PocketCountData

open MeasureTheory Set Filter Topology Complex Metric Real
open scoped ComplexConjugate InnerProductSpace ENNReal
open ThermoBlowup.BasisTrace

namespace ThermoBlowup

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

set_option maxHeartbeats 4000000 in
/-- **The count formula with model winding** (`pocketv4:two`, the `det₂`-free form of
`centralv4:countformula`): on a circle `C(z₀, r)` in the resolvent sets where `I - S_z` is
invertible, `‖(I - S_z)⁻¹‖·‖US_zU⁻¹ - S₀ - c_out(z)u⟨v, ·⟩‖ < 1` and `c_out` is holomorphic near
the circle without zeros on it,
`rank P_𝓛 = rank P_Φ + rank P_Γ + (2πi)⁻¹∮c_out'/c_out`. -/
theorem pocket_count_formula {ha : 0 < a} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {hν : 0 < ν}
    {P : CoupledProfile} {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗} {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (U : 𝓗 ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (hΓd : DifferentiableOn ℂ Γ (nonEig (ouGenLin ha))) (hΓo : IsOpen (nonEig (ouGenLin ha)))
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ)
    (hΦd : DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2 P.Vm)))
    (hΦo : IsOpen (nonEig (commonLin ha hν1 hν2 P.Vm)))
    (HR : IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))
      (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))) R)
    (hRd : DifferentiableOn ℂ R (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))))
    (hRo : IsOpen (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))))
    (hRc : ∀ z, IsCompactOperator (R z)) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hΓS : sphere z₀ r ⊆ nonEig (ouGenLin ha))
    (hΦS : sphere z₀ r ⊆ nonEig (commonLin ha hν1 hν2 P.Vm))
    (hRS : sphere z₀ r ⊆ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)))
    (hunit : ∀ z ∈ sphere z₀ r, IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)))
    (hsmall : ∀ z ∈ sphere z₀ r,
      ‖Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))‖ *
        ‖conjU U.symm (schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) - thresholdOp -
          cOut a ν P.μ z • (innerSL ℂ vL).smulRight uL‖ < 1)
    (hcU : ∃ V : Set ℂ, IsOpen V ∧ sphere z₀ r ⊆ V ∧ DifferentiableOn ℂ (cOut a ν P.μ) V)
    (hc0 : ∀ z ∈ sphere z₀ r, cOut a ν P.μ z ≠ 0)
    (hfΦ : FiniteDimensional ℂ (LinearMap.range (rieszP Φ z₀ r : 𝓗 →ₗ[ℂ] 𝓗)))
    (hfΓ : FiniteDimensional ℂ (LinearMap.range (rieszP Γ z₀ r : 𝓗 →ₗ[ℂ] 𝓗))) :
    (Module.finrank ℂ (LinearMap.range (rieszP R z₀ r : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) : ℂ) =
      (Module.finrank ℂ (LinearMap.range (rieszP Φ z₀ r : 𝓗 →ₗ[ℂ] 𝓗)) : ℂ) +
        Module.finrank ℂ (LinearMap.range (rieszP Γ z₀ r : 𝓗 →ₗ[ℂ] 𝓗)) +
        (2 * π * I : ℂ)⁻¹ * ∮ z in C(z₀, r), deriv (cOut a ν P.μ) z / cOut a ν P.μ z := by
  have hformula := pole_count_formula HΓ hΓd hΓo HΦ hΦd hΦo HR hRd hRo hRc hr hΓS hΦS hRS hunit
    hfΦ hfΓ
  have h1re : -(a / 8) ≤ (1 : ℂ).re := by simp; linarith
  have h1Γ : (1 : ℂ) ∈ nonEig (ouGenLin ha) := mem_nonEig_ouGenLin ha h1re one_ne_zero
  have hz₀ : z₀ + r ∈ sphere z₀ r := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
  -- the trace-class continuity of `S'`
  have hΓc : ContinuousOn Γ (sphere z₀ r) := hΓd.continuousOn.mono hΓS
  have hΦc : ContinuousOn Φ (sphere z₀ r) := hΦd.continuousOn.mono hΦS
  have hΓhs : HSContinuousOn (hermiteBasis ha) Γ (sphere z₀ r) :=
    hsContinuousOn_resolvent (hermiteBasis ha) HΓ h1Γ
      (isHS_thermal_resolvent ha HΓ h1Γ h1re one_ne_zero) hΓS hΓc
  have hΦhs : HSContinuousOn (hermiteBasis ha) Φ (sphere z₀ r) :=
    hsContinuousOn_resolvent (hermiteBasis ha) HΦ (hΦS hz₀)
      (isHS_fuel_resolvent ha hν1 hν2 P.Vm HΦ (hΦS hz₀)) hΦS hΦc
  have hSc : ContinuousOn (fun z => schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) (sphere z₀ r) := by
    refine ContinuousOn.congr (f := fun z => ((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗) *
      (Γ z * ((1 - (P.ME.op : 𝓗 →L[ℂ] 𝓗) * Φ z) * ((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗)))) ?_
      fun z _ => schurOp_eq_assoc _ _ _ _
    exact continuousOn_const.mul (hΓc.mul ((continuousOn_const.sub
      (continuousOn_const.mul hΦc)).mul continuousOn_const))
  have hJc : ContinuousOn (fun z => Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)))
      (sphere z₀ r) := by
    intro z hz
    have hu := hunit z hz
    have h1 : ContinuousWithinAt (fun w => 1 - schurOp (P.Sr hν) P.ME (Γ w) (Φ w))
        (sphere z₀ r) z := continuousWithinAt_const.sub (hSc z hz)
    have h2 := NormedRing.inverse_continuousAt hu.unit
    rw [hu.unit_spec] at h2
    exact ContinuousAt.comp_continuousWithinAt
      (f := fun w => 1 - schurOp (P.Sr hν) P.ME (Γ w) (Φ w)) (x := z) h2 h1
  obtain ⟨-, -, hS'tc⟩ := tc_blocks_abstract (hermiteBasis ha) hΓhs hΦhs hJc
    ((P.Sr hν).op) (P.ME.op) (P.Bm.op) ((P.Cm hν).op)
  -- the index
  obtain ⟨Vc, hVco, hVcS, hcd⟩ := hcU
  have hΓdA : ∀ z ∈ nonEig (ouGenLin ha), HasDerivAt Γ (-(Γ z * Γ z)) z := fun z hz =>
    HΓ.hasDerivAt_of_differentiableOn hΓo hΓd hz
  have hΦdA : ∀ z ∈ nonEig (commonLin ha hν1 hν2 P.Vm), HasDerivAt Φ (-(Φ z * Φ z)) z :=
    fun z hz => HΦ.hasDerivAt_of_differentiableOn hΦo hΦd hz
  have hSd : ∀ z ∈ nonEig (ouGenLin ha) ∩ nonEig (commonLin ha hν1 hν2 P.Vm),
      HasDerivAt (fun w => schurOp (P.Sr hν) P.ME (Γ w) (Φ w))
        (schurDeriv (P.Sr hν) P.ME (Γ z) (Φ z)) z := fun z hz =>
    schurOp_hasDerivAt (P.Sr hν) P.ME (hΓdA z hz.1) (hΦdA z hz.2)
  have hW₁o : IsOpen (nonEig (ouGenLin ha) ∩ nonEig (commonLin ha hν1 hν2 P.Vm) ∩ Vc) :=
    (hΓo.inter hΦo).inter hVco
  have hcont : ContinuousOn (fun z => 1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))
      (nonEig (ouGenLin ha) ∩ nonEig (commonLin ha hν1 hν2 P.Vm) ∩ Vc) := fun z hz =>
    (continuousAt_const.sub (hSd z hz.1).continuousAt).continuousWithinAt
  have hV₀o := hcont.isOpen_inter_preimage hW₁o (Units.isOpen (R := 𝓗 →L[ℂ] 𝓗))
  have hSV₀ : sphere z₀ r ⊆ (nonEig (ouGenLin ha) ∩
      nonEig (commonLin ha hν1 hν2 P.Vm) ∩ Vc) ∩
        (fun z => 1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) ⁻¹' {x | IsUnit x} := fun z hz =>
    ⟨⟨⟨hΓS hz, hΦS hz⟩, hVcS hz⟩, hunit z hz⟩
  have hsmall' : ∀ z ∈ sphere z₀ r,
      ‖Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))‖ *
        ‖schurOp (P.Sr hν) P.ME (Γ z) (Φ z) - conjU U thresholdOp - cOut a ν P.μ z •
          InnerProductSpace.rankOne ℂ (U.symm uL) (U.symm vL)‖ < 1 := by
    intro z hz
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (hsmall z hz)
    exact reduction_transport U (schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) (cOut a ν P.μ z)
  obtain ⟨he, heu⟩ := threshold_transport U
  have hindex := index_factor_general (hermiteBasis ha)
    (S := fun w => schurOp (P.Sr hν) P.ME (Γ w) (Φ w))
    (S' := fun z => schurDeriv (P.Sr hν) P.ME (Γ z) (Φ z)) (c := cOut a ν P.μ)
    (c' := deriv (cOut a ν P.μ)) (conjU U thresholdOp) (e := U.symm eL) hr hV₀o hSV₀
    (fun z hz => hSd z hz.1.1)
    (fun z hz => (hcd.differentiableAt (hVco.mem_nhds hz.1.2)).hasDerivAt)
    ((hcd.deriv hVco).continuousOn.mono fun z hz => hz.1.2) (fun z hz => hz.2) hS'tc he heu
    hc0 hsmall'
  have hneg : (∮ z in C(z₀, r), -btr (hermiteBasis ha)
      (Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) *
        schurDeriv (P.Sr hν) P.ME (Γ z) (Φ z))) =
      -∮ z in C(z₀, r), btr (hermiteBasis ha)
        (Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) *
          schurDeriv (P.Sr hν) P.ME (Γ z) (Φ z)) := by
    simp [circleIntegral, intervalIntegral.integral_neg]
  rw [hneg, hindex, neg_neg] at hformula
  linear_combination hformula

set_option maxHeartbeats 4000000 in
/-- **The count on one circle**: on a circle `C(z₀, r)` in both scalar resolvent sets, if the reduction
error is `≤ ε` and the outer coefficient satisfies the smallness conditions of
`model_inverse_small` with the threshold constants, with
`(1 + 4M(T + |c|N + ε))²(1/|c| + 4M)ε < 1`, then the circle lies in the resolvent set of `𝓛` and
`rank P_𝓛 = rank P_Φ + rank P_Γ + (2πi)⁻¹∮c_out'/c_out`. -/
theorem pocket_circle_count {ha : 0 < a} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {hν : 0 < ν}
    {P : CoupledProfile} {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗} {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (U : 𝓗 ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (hΓd : DifferentiableOn ℂ Γ (nonEig (ouGenLin ha))) (hΓo : IsOpen (nonEig (ouGenLin ha)))
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ)
    (hΦd : DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2 P.Vm)))
    (hΦo : IsOpen (nonEig (commonLin ha hν1 hν2 P.Vm)))
    (HR : IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))
      (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))) R)
    (hRd : DifferentiableOn ℂ R (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))))
    (hRo : IsOpen (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))))
    (hRc : ∀ z, IsCompactOperator (R z)) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hΓS : sphere z₀ r ⊆ nonEig (ouGenLin ha))
    (hΦS : sphere z₀ r ⊆ nonEig (commonLin ha hν1 hν2 P.Vm)) {ε : ℝ}
    (hred : ∀ z ∈ sphere z₀ r,
      ‖conjU U.symm (schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν P.μ z • (innerSL ℂ vL).smulRight uL‖ ≤ ε)
    (hc : ∀ z ∈ sphere z₀ r, cOut a ν P.μ z ≠ 0 ∧
      8 * thrM * (‖cOut a ν P.μ z‖ * thrN + ε) ≤ 1 ∧
      16 * thrM * (‖cOut a ν P.μ z‖ * thrN + ε) ^ 2 + ε ≤ ‖cOut a ν P.μ z‖ / 2 ∧
      (1 + (thrT + (‖cOut a ν P.μ z‖ * thrN + ε)) * (4 * thrM)) ^ 2 *
        (1 / ‖cOut a ν P.μ z‖ + 4 * thrM) * ε < 1)
    (hcU : ∃ V : Set ℂ, IsOpen V ∧ sphere z₀ r ⊆ V ∧ DifferentiableOn ℂ (cOut a ν P.μ) V)
    (hfΦ : FiniteDimensional ℂ (LinearMap.range (rieszP Φ z₀ r : 𝓗 →ₗ[ℂ] 𝓗)))
    (hfΓ : FiniteDimensional ℂ (LinearMap.range (rieszP Γ z₀ r : 𝓗 →ₗ[ℂ] 𝓗))) :
    sphere z₀ r ⊆ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)) ∧
    (Module.finrank ℂ (LinearMap.range (rieszP R z₀ r : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) : ℂ) =
      (Module.finrank ℂ (LinearMap.range (rieszP Φ z₀ r : 𝓗 →ₗ[ℂ] 𝓗)) : ℂ) +
        Module.finrank ℂ (LinearMap.range (rieszP Γ z₀ r : 𝓗 →ₗ[ℂ] 𝓗)) +
        (2 * π * I : ℂ)⁻¹ * ∮ z in C(z₀, r), deriv (cOut a ν P.μ) z / cOut a ν P.μ z := by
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
      (1 - projE (U.symm eL)) + projE (U.symm eL))‖ ≤ thrM := by
    rw [hB, hBinv]
    exact norm_conjU_le U _
  have hN' : ‖U.symm uL‖ * ‖U.symm vL‖ ≤ thrN := by
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]; rfl
  have hT' : ‖(1 : 𝓗 →L[ℂ] 𝓗) - conjU U thresholdOp‖ ≤ thrT := by
    rw [← conjU_one U, ← conjU_sub]
    exact norm_conjU_le U _
  -- the inverse on the circle
  have hinv : ∀ z ∈ sphere z₀ r, IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) ∧
      ‖Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))‖ ≤
        (1 + (thrT + (‖cOut a ν P.μ z‖ * thrN + ε)) * (4 * thrM)) ^ 2 *
          (1 / ‖cOut a ν P.μ z‖ + 4 * thrM) := by
    intro z hz
    obtain ⟨hc0, hc1, hc2, -⟩ := hc z hz
    have hred' : ‖schurOp (P.Sr hν) P.ME (Γ z) (Φ z) - conjU U thresholdOp -
        cOut a ν P.μ z • (innerSL ℂ (U.symm vL)).smulRight (U.symm uL)‖ ≤ ε := by
      refine le_trans (le_of_eq ?_) ((norm_conjU_le U _).trans (hred z hz))
      rw [conjU_sub, conjU_sub, conjU_smul, conjU_symm_conjU, rankOne_symm]
    exact model_inverse_small he' hS₀e' hS₀l' huv' hB₀' hM' hN' hT' hred' hc0 hc1 hc2
  have hRS : sphere z₀ r ⊆ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)) := by
    intro z hz w hw
    by_contra hw0
    obtain ⟨g, hg0, hSg⟩ := (coupled_eigen_iff_schur ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)
      (P.Sr hν) P.ME (P.hβ hν) (P.hγ hν) (P.hρ hν) z (Γ z) (Φ z) (HΓ.mem z (hΓS hz))
      (HΓ.right z (hΓS hz)) (HΓ.left z (hΓS hz)) (HΦ.mem z (hΦS hz)) (HΦ.right z (hΦS hz))
      (hΦS hz)).mp ⟨w, hw0, hw⟩
    apply hg0
    apply (ContinuousLinearMap.isUnit_iff_bijective.mp (hinv z hz).1).1
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hSg, sub_self,
      map_zero]
  refine ⟨hRS, pocket_count_formula U HΓ hΓd hΓo HΦ hΦd hΦo HR hRd hRo hRc hr hΓS hΦS hRS
    (fun z hz => (hinv z hz).1) (fun z hz => ?_) hcU (fun z hz => (hc z hz).1) hfΦ hfΓ⟩
  have hε0 : 0 ≤ ε := le_trans (norm_nonneg _) (hred z hz)
  calc ‖Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))‖ *
        ‖conjU U.symm (schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) - thresholdOp -
          cOut a ν P.μ z • (innerSL ℂ vL).smulRight uL‖
      ≤ (1 + (thrT + (‖cOut a ν P.μ z‖ * thrN + ε)) * (4 * thrM)) ^ 2 *
          (1 / ‖cOut a ν P.μ z‖ + 4 * thrM) * ε :=
        mul_le_mul (hinv z hz).2 (hred z hz) (norm_nonneg _)
          ((norm_nonneg _).trans (hinv z hz).2)
    _ < 1 := (hc z hz).2.2.2

/-- **The count on a pocket circle**: from the pocket data `C(z₀, ρ)` (ranks `n_Γ`, `n_Φ`, winding
`w`), the circle lies in the resolvent set of `𝓛` and `rank P_𝓛 = n_Φ + n_Γ + w`. -/
theorem pocket_circle_rank {ha : 0 < a} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {hν : 0 < ν}
    {P : CoupledProfile} {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗} {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    {U : 𝓗 ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (hΓd : DifferentiableOn ℂ Γ (nonEig (ouGenLin ha))) (hΓo : IsOpen (nonEig (ouGenLin ha)))
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ)
    (hΦd : DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2 P.Vm)))
    (hΦo : IsOpen (nonEig (commonLin ha hν1 hν2 P.Vm)))
    (HR : IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))
      (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))) R)
    (hRd : DifferentiableOn ℂ R (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))))
    (hRo : IsOpen (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))))
    (hRc : ∀ z, IsCompactOperator (R z)) {z₀ : ℂ} {ρ : ℝ} {nΓ nΦ : ℕ} {w : ℂ}
    (D : PocketCircle ha hν1 hν2 hν P Γ Φ U z₀ ρ nΓ nΦ w) :
    sphere z₀ ρ ⊆ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)) ∧
    (Module.finrank ℂ (LinearMap.range (rieszP R z₀ ρ : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) : ℂ) =
      nΦ + nΓ + w := by
  obtain ⟨hS, hrank⟩ := pocket_circle_count U HΓ hΓd hΓo HΦ hΦd hΦo HR hRd hRo hRc D.hr D.hΓS
    D.hΦS D.hred D.hc D.hcU D.hfΦ D.hfΓ
  refine ⟨hS, ?_⟩
  rw [hrank, D.hrankΦ, D.hrankΓ, D.hwind]
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  field_simp

set_option maxHeartbeats 1600000 in
/-- **Theorem `pocketv4:two`, the two counts for the constructed family**: fix `ν ∈ [1/2, 1)`,
`N₀ ≥ N₀*` and `0 < r ≤ 1/4`. For all large `β`, the weak circles `|z - z₀| = r|z₀|`,
`|z - z₀| = |z₀|/4` (`z₀ = -(2a/ℰ_a)(1 + a²/(2(1 - ν)))`) and the central pocket circle
`|z| = 2aN₀/ℰ_a` lie in the resolvent set of the coupled operator `𝓛`, and each of the three discs
contains exactly one eigenvalue counted with algebraic multiplicity: the Riesz projections have
rank one (`0 + 0 + 1` on the weak discs, `1 + 1 - 1` on the pocket disc). -/
theorem pocketv4_two_ranks_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν N₀ r : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) (hr0 : 0 < r) (hr : r ≤ 1 / 4) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
        (Ps : ℝ),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        0 < Ps ∧ |Ps / Pstar (mZero K K' β ν).2.2.2.1 - 1| ≤ 10 ^ 28 * (2 * cutZ β ^ 2 / β) ∧
        Real.log β ≤ (mZero K K' β ν).2.2.2.1 ∧
        IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith))) (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) R ∧
        DifferentiableOn ℂ R (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) ∧
        IsOpen (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) ∧
        (∀ z, IsCompactOperator (R z)) ∧
        sphere (pocketZ0 (mZero K K' β ν).2.2.2.1 ν) (r * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) ⊆
          nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith))) ∧
        Module.finrank ℂ (LinearMap.range (rieszP R (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
          (r * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) :
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →ₗ[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))) = 1 ∧
        sphere (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
            (1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) ⊆
          nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith))) ∧
        Module.finrank ℂ (LinearMap.range (rieszP R (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
          (1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) :
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →ₗ[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))) = 1 ∧
        sphere (0 : ℂ) (2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)) ⊆
          nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith))) ∧
        Module.finrank ℂ (LinearMap.range (rieszP R 0
          (2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)) :
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →ₗ[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))) = 1 := by
  obtain ⟨β₀, hdata⟩ := pocket_count_family_data hF hν1 hν2 hN₀ hr0 hr
  refine ⟨β₀, fun β hβ => ?_⟩
  obtain ⟨ha, P, Γ, Φ, R, Ps, hPs, hPE, hPμ, hPF, hratio, hla, HΓ, hΓd, hΓo, HΦ, hΦd, hΦo, HR,
    hRd, hRo, hRc, c1, c2, c3⟩ := hdata β hβ
  obtain ⟨s1, k1⟩ := pocket_circle_rank HΓ hΓd hΓo HΦ hΦd hΦo HR hRd hRo hRc c1
  obtain ⟨s2, k2⟩ := pocket_circle_rank HΓ hΓd hΓo HΦ hΦd hΦo HR hRd hRo hRc c2
  obtain ⟨s3, k3⟩ := pocket_circle_rank HΓ hΓd hΓo HΦ hΦd hΦo HR hRd hRo hRc c3
  refine ⟨ha, P, R, Ps, hPE, hPμ, hPF, hPs, hratio, hla, HR, hRd, hRo, hRc, s1, ?_, s2, ?_, s3, ?_⟩
  · exact_mod_cast k1.trans (by norm_num : ((0 : ℕ) : ℂ) + ((0 : ℕ) : ℂ) + 1 = 1)
  · exact_mod_cast k2.trans (by norm_num : ((0 : ℕ) : ℂ) + ((0 : ℕ) : ℂ) + 1 = 1)
  · exact_mod_cast k3.trans (by norm_num : ((1 : ℕ) : ℂ) + ((1 : ℕ) : ℂ) + -1 = 1)

end ThermoBlowup
