/-
Copyright (c) 2026. All rights reserved.

# The inverse bound of `lowv4:theorem` for the constructed family on the low annulus

With the reduction estimate proved on the low annulus `Ω(ρ, B)` (`lowv4_annulus_family`), the
paper's Schur complement argument (`lowv4_count_uniform`, for any admissible region:
`region_inverse_uniform`) gives, for the actual Schur family `S_z` of the constructed profile:
`I - S_{2ab}` is invertible with `‖(I - S_{2ab})⁻¹‖ ≤ Ka²` for `b ∈ Ω` off the discs `B(1, 1/16)`,
`B(1/2, 1/16)`, and the characteristic values in the discs are first-order poles,
`|b - w|‖(I - S_{2ab})⁻¹‖ ≤ Ka²` (`lowv4_annulus_inverse_family`; the frame region
`B(3/4, 1/2)`: `lowv4_frame_inverse_family`).
-/
import ThermoBlowup.RedFamilyFrame

open MeasureTheory Set Filter Topology Complex Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section Unique

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ}

/-- Two resolvent families of the same operator agree on their common set. -/
lemma IsResolventOn.eq_of_isResolventOn {R R' : ℂ → E →L[ℂ] E} (H : IsResolventOn T U R)
    (H' : IsResolventOn T U R') {z : ℂ} (hz : z ∈ U) : R z = R' z := by
  ext1 g
  have h1 := H'.right z hz g
  have h2 := H.left z hz ⟨R' z g, H'.mem z hz g⟩
  rw [h1] at h2
  exact h2

end Unique

section FrameInverse

set_option maxHeartbeats 4000000 in
/-- **The inverse bound on an admissible region, uniform form**: for an open `Ω` with compact
closure avoiding `0`, `Re b > -1` on the closure and containing the closed discs `B̄(1, 1/8)`,
`B̄(1/2, 1/8)`, for all large `a`, every coupled profile with `0 ≤ μ ≤ μ₀` and holomorphic
resolvent families whose Schur family, conjugated by a unitary `U : X → L²(ℝ)`, satisfies the
reduction estimate with error `≤ a⁻³` on `Ω`:
`I - S_{2ab}` is invertible with `‖(I - S_{2ab})⁻¹‖ ≤ Ka²` off the two small discs, and the
characteristic values in the discs are first-order poles. -/
theorem region_inverse_uniform {ν μ₀ : ℝ} {Ω : Set ℂ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hμ₀ : 0 ≤ μ₀) (hμ₀s : μ₀ ≤ (1 - ν) / 400) (hΩo : IsOpen Ω) (hΩK : IsCompact (closure Ω))
    (hΩ0 : ∀ b ∈ closure Ω, b ≠ 0) (hΩre : ∀ b ∈ closure Ω, -1 < b.re)
    (hΩ1 : closedBall (1 : ℂ) (1 / 8) ⊆ Ω) (hΩ2 : closedBall (1 / 2 : ℂ) (1 / 8) ⊆ Ω) :
    ∃ A Kc : ℝ, 0 < Kc ∧ ∀ (a : ℝ) (ha : 0 < a), A ≤ a → ∀ (P : CoupledProfile),
      P.μ ∈ Icc 0 μ₀ → ∀ (U : Lp ℂ 2 (ouMeasure a) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
        {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)},
        DifferentiableOn ℂ Γ (nonEig (ouGenLin ha)) →
        DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2.le P.Vm)) →
        (∀ b ∈ Ω, 2 * (a : ℂ) * b ∈ nonEig (ouGenLin ha)) →
        (∀ b ∈ Ω, 2 * (a : ℂ) * b ∈ nonEig (commonLin ha hν1 hν2.le P.Vm)) →
        (∀ b ∈ Ω,
          ‖conjU U.symm (schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ (2 * a * b))
              (Φ (2 * a * b))) - thresholdOp -
            cOut a ν P.μ (2 * a * b) • (innerSL ℂ vL).smulRight uL‖ ≤ 1 / a ^ 3) →
        (∀ b ∈ Ω, b ∉ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16) →
          IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ (2 * a * b)) (Φ (2 * a * b))) ∧
          ‖Ring.inverse (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ (2 * a * b))
            (Φ (2 * a * b)))‖ ≤ Kc * a ^ 2) ∧
        (∀ p : ℂ, p = 1 ∨ p = 1 / 2 → ∀ w ∈ ball p (1 / 16),
          ¬ IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ (2 * a * w))
            (Φ (2 * a * w))) →
          ∀ b ∈ ball p (1 / 16), b ≠ w →
            IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ (2 * a * b))
              (Φ (2 * a * b))) ∧
            ‖b - w‖ * ‖Ring.inverse (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME
              (Γ (2 * a * b)) (Φ (2 * a * b)))‖ ≤ Kc * a ^ 2) := by
  have hν : 0 < ν := by linarith
  set M := ‖Ring.inverse thresholdB0‖ with hMdef
  set N := ‖uL‖ * ‖vL‖ with hNdef
  set T := ‖(1 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) - thresholdOp‖
    with hTdef
  obtain ⟨A, K, hK, hcount⟩ := lowv4_count_uniform hν1 hν2 hμ₀ hμ₀s hΩo hΩK hΩ0 hΩre hΩ1 hΩ2
    (norm_nonneg _ : 0 ≤ M) (mul_nonneg (norm_nonneg _) (norm_nonneg _) : 0 ≤ N)
    (norm_nonneg _ : 0 ≤ T)
  refine ⟨A, K, hK, fun a ha haA P hPμ U Γ Φ hΓd hΦd hΩΓ hΩΦ hred => ?_⟩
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
  have hT' : ‖(1 : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) - conjU U thresholdOp‖ ≤ T := by
    rw [← conjU_one U, ← conjU_sub]
    exact norm_conjU_le U _
  have hred' : ∀ b ∈ Ω, ‖schurOp (P.Sr (ν := ν) (by linarith)) P.ME
      (Γ (2 * a * b)) (Φ (2 * a * b)) - conjU U thresholdOp - cOut a ν P.μ (2 * a * b) •
        (innerSL ℂ (U.symm vL)).smulRight (U.symm uL)‖ ≤ 1 / a ^ 3 := by
    intro b hb
    refine le_trans (le_of_eq ?_) ((norm_conjU_le U _).trans (hred b hb))
    rw [conjU_sub, conjU_sub, conjU_smul, conjU_symm_conjU, rankOne_symm]
  -- the holomorphy of the Schur family on the frame region
  have ha0' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hscale : ∀ z : ℂ, 2 * (a : ℂ) * (z / (2 * a)) = z := fun z => by field_simp
  have hscale' : ∀ b : ℂ, 2 * (a : ℂ) * b / (2 * a) = b := fun b => by field_simp
  set V : Set ℂ := (fun z => z / (2 * (a : ℂ))) ⁻¹' Ω with hVdef
  have hVΓ : V ⊆ nonEig (ouGenLin ha) := fun z hz => by
    have := hΩΓ (z / (2 * a)) hz
    rwa [hscale] at this
  have hVΦ : V ⊆ nonEig (commonLin ha hν1 hν2.le P.Vm) := fun z hz => by
    have := hΩΦ (z / (2 * a)) hz
    rwa [hscale] at this
  have hSd : DifferentiableOn ℂ (fun z => schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) V :=
    schurOpF_differentiableOn (P.Sr hν) P.ME (hΓd.mono hVΓ) (hΦd.mono hVΦ)
  have hmap : MapsTo (fun b : ℂ => 2 * (a : ℂ) * b) (Ω) V := fun b hb => by
    show 2 * (a : ℂ) * b / (2 * a) ∈ Ω
    rwa [hscale']
  have hŠd : DifferentiableOn ℂ (fun b => schurOp (P.Sr hν) P.ME (Γ (2 * a * b))
      (Φ (2 * a * b))) (Ω) :=
    hSd.comp ((differentiable_const _).mul differentiable_id).differentiableOn hmap
  obtain ⟨-, -, -, -, r5, r6, -⟩ := hcount (Lp ℂ 2 (ouMeasure a)) he' hS₀e' hS₀l' huv' hB₀' hM'
    hN' hT' a haA P.μ hPμ (fun z => schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) (1 / a ^ 3) hŠd hred'
    le_rfl
  exact ⟨r5, r6⟩

set_option maxHeartbeats 4000000 in
/-- **The inverse bound on the frame region, uniform form** (`region_inverse_uniform` for
`Ω = B(3/4, 1/2)`). -/
theorem frame_inverse_uniform {ν μ₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ₀ : 0 ≤ μ₀)
    (hμ₀s : μ₀ ≤ (1 - ν) / 400) :
    ∃ A Kc : ℝ, 0 < Kc ∧ ∀ (a : ℝ) (ha : 0 < a), A ≤ a → ∀ (P : CoupledProfile),
      P.μ ∈ Icc 0 μ₀ → ∀ (U : Lp ℂ 2 (ouMeasure a) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
        {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)},
        DifferentiableOn ℂ Γ (nonEig (ouGenLin ha)) →
        DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2.le P.Vm)) →
        (∀ b ∈ ball (3 / 4 : ℂ) (1 / 2), 2 * (a : ℂ) * b ∈ nonEig (ouGenLin ha)) →
        (∀ b ∈ ball (3 / 4 : ℂ) (1 / 2), 2 * (a : ℂ) * b ∈ nonEig (commonLin ha hν1 hν2.le P.Vm)) →
        (∀ b ∈ ball (3 / 4 : ℂ) (1 / 2),
          ‖conjU U.symm (schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ (2 * a * b))
              (Φ (2 * a * b))) - thresholdOp -
            cOut a ν P.μ (2 * a * b) • (innerSL ℂ vL).smulRight uL‖ ≤ 1 / a ^ 3) →
        (∀ b ∈ ball (3 / 4 : ℂ) (1 / 2), b ∉ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16) →
          IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ (2 * a * b)) (Φ (2 * a * b))) ∧
          ‖Ring.inverse (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ (2 * a * b))
            (Φ (2 * a * b)))‖ ≤ Kc * a ^ 2) ∧
        (∀ p : ℂ, p = 1 ∨ p = 1 / 2 → ∀ w ∈ ball p (1 / 16),
          ¬ IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ (2 * a * w))
            (Φ (2 * a * w))) →
          ∀ b ∈ ball p (1 / 16), b ≠ w →
            IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ (2 * a * b))
              (Φ (2 * a * b))) ∧
            ‖b - w‖ * ‖Ring.inverse (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME
              (Γ (2 * a * b)) (Φ (2 * a * b)))‖ ≤ Kc * a ^ 2) := by
  obtain ⟨hΩo, hΩK, hΩ0, -, hΩ1, hΩ2⟩ := frameBall_facts
  have hΩre : ∀ b ∈ closure (ball (3 / 4 : ℂ) (1 / 2)), -1 < b.re := by
    intro b hb
    rw [closure_ball _ (by norm_num)] at hb
    exact (frameBall_closed_ne hb).2
  exact region_inverse_uniform hν1 hν2 hμ₀ hμ₀s hΩo hΩK hΩ0 hΩre hΩ1 hΩ2

set_option maxHeartbeats 4000000 in
/-- **The inverse bound of Theorem `lowv4:theorem` for the constructed family on the frame
region**: for a cold family and fixed `ν ∈ [1/2, 1)`, `0 < μ₀ ≤ (1 - ν)/400`, for all large `β`,
for the coupled profile and the scalar resolvent families, `I - S_{2ab}` is invertible with
`‖(I - S_{2ab})⁻¹‖ ≤ Ka²` for `b ∈ B(3/4, 1/2)` off the discs `B(1, 1/16)`, `B(1/2, 1/16)`, and
the characteristic values in the discs are first-order poles. -/
theorem lowv4_frame_inverse_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν μ₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ₀ : 0 < μ₀) (hμ₀s : μ₀ ≤ (1 - ν) / 400) :
    ∃ β₀ Kc : ℝ, 0 < Kc ∧ ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧ P.μ ∈ Icc 0 μ₀ ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        (∀ b ∈ ball (3 / 4 : ℂ) (1 / 2), b ∉ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16) →
          IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME
            (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))) ∧
          ‖Ring.inverse (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME
            (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b)))‖ ≤
            Kc * (mZero K K' β ν).2.2.2.1 ^ 2) ∧
        (∀ p : ℂ, p = 1 ∨ p = 1 / 2 → ∀ w ∈ ball p (1 / 16),
          ¬ IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME
            (Γ (2 * (mZero K K' β ν).2.2.2.1 * w)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * w))) →
          ∀ b ∈ ball p (1 / 16), b ≠ w →
            IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME
              (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))) ∧
            ‖b - w‖ * ‖Ring.inverse (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME
              (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b)))‖ ≤
              Kc * (mZero K K' β ν).2.2.2.1 ^ 2) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨A, Kc, hKc, hinv⟩ := frame_inverse_uniform hν1 hν2 hμ₀.le hμ₀s
  obtain ⟨β₁, Kc₁, -, hfr⟩ := lowv4_frame_family hF hν1 hν2 hμ₀ hμ₀s
  obtain ⟨β₂, hlarge⟩ := family_a_mu_large hF A hμ₀
  obtain ⟨β₃, hfuel⟩ := fuelcommonv4_family_uniform hF
  refine ⟨max (max β₁ β₂) β₃, Kc, hKc, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ₁, hβ₂⟩, hβ₃⟩ := hβ
  obtain ⟨ha, P, Γ, Φ, R, Ps, hPs, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, -, -, hred, -⟩ := hfr β hβ₁
  obtain ⟨haA, -, -⟩ := hlarge β hβ₂ ν hνI
  obtain ⟨ha', hEm, KEf, hEK, hcn, H, -, -, -⟩ := hfuel β hβ₃ ν hνI
  -- the canonical holomorphic families agree with `Γ`, `Φ`
  obtain ⟨Γ', HΓ', hΓ'd, -, -⟩ := thermal_resolvent_family ha
  obtain ⟨Φ', HΦ', hΦ'd, -, -⟩ := fuel_resolvent_family ha hν1 hν2.le P.Vm
  have hΓd : DifferentiableOn ℂ Γ (nonEig (ouGenLin ha)) :=
    hΓ'd.congr fun z hz => HΓ.eq_of_isResolventOn HΓ' hz
  have hΦd : DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2.le P.Vm)) :=
    hΦ'd.congr fun z hz => HΦ.eq_of_isResolventOn HΦ' hz
  have hVm : P.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x
    show P.μ - P.E x = _
    rw [hPE, hPμ]
  obtain ⟨hΩΓ, hΩΦ⟩ := frame_region_nonEig ha hν1 hν2.le (Ω := ball (3 / 4 : ℂ) (1 / 2))
    (fun b hb => by have := frameBall_re hb; linarith)
    (fun b hb h0 => by have := frameBall_re hb; rw [h0, Complex.zero_re] at this; linarith)
    H P.Vm hVm
  obtain ⟨r5, r6⟩ := hinv _ ha haA P hPμ0 (gaugeU (a := (mZero K K' β ν).2.2.2.1)
    (c₀ := innerC0) hPs) hΓd hΦd hΩΓ hΩΦ hred
  exact ⟨ha, P, Γ, Φ, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, r5, r6⟩

set_option maxHeartbeats 4000000 in
/-- **The inverse bound of Theorem `lowv4:theorem` for the constructed family on the low
annulus**: for a cold family, fixed `ν ∈ [1/2, 1)`, `0 < μ₀ ≤ (1 - ν)/400`, `0 < ρ ≤ 1` and
`B ≥ 3/2`, for all large `β`, for the coupled profile and the scalar resolvent families,
`I - S_{2ab}` is invertible with `‖(I - S_{2ab})⁻¹‖ ≤ Ka²` for `b ∈ Ω(ρ, B)` off the discs
`B(1, 1/16)`, `B(1/2, 1/16)`, and the characteristic values in the discs are first-order poles.
In `z = 2ab`, `Ω(ρ, B)` contains the paper's `A_{ρ,B}`. -/
theorem lowv4_annulus_inverse_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν μ₀ ρ B : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ₀ : 0 < μ₀) (hμ₀s : μ₀ ≤ (1 - ν) / 400)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hB : 3 / 2 ≤ B) :
    ∃ β₀ Kc : ℝ, 0 < Kc ∧ ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧ P.μ ∈ Icc 0 μ₀ ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        (∀ b ∈ lowAnnulus ρ B, b ∉ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16) →
          IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME
            (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))) ∧
          ‖Ring.inverse (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME
            (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b)))‖ ≤
            Kc * (mZero K K' β ν).2.2.2.1 ^ 2) ∧
        (∀ p : ℂ, p = 1 ∨ p = 1 / 2 → ∀ w ∈ ball p (1 / 16),
          ¬ IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME
            (Γ (2 * (mZero K K' β ν).2.2.2.1 * w)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * w))) →
          ∀ b ∈ ball p (1 / 16), b ≠ w →
            IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME
              (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))) ∧
            ‖b - w‖ * ‖Ring.inverse (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME
              (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b)))‖ ≤
              Kc * (mZero K K' β ν).2.2.2.1 ^ 2) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨hΩo, hΩK, hΩ0, -, hΩ1, hΩ2⟩ := lowAnnulus_facts hρ0 hρ1 hB
  have hΩre : ∀ b ∈ closure (lowAnnulus ρ B), -1 < b.re := fun b hb => by
    have := (closure_minimal (lowAnnulus_subset ρ B) (isClosed_lowAnnulusCl ρ B) hb).1
    linarith
  obtain ⟨A, Kc, hKc, hinv⟩ :=
    region_inverse_uniform hν1 hν2 hμ₀.le hμ₀s hΩo hΩK hΩ0 hΩre hΩ1 hΩ2
  obtain ⟨β₁, Kc₁, -, hfr⟩ := lowv4_annulus_family hF hν1 hν2 hμ₀ hμ₀s hρ0 hρ1 hB
  obtain ⟨β₂, hlarge⟩ := family_a_mu_large hF A hμ₀
  obtain ⟨β₃, hfuel⟩ := fuelcommonv4_family_uniform hF
  refine ⟨max (max β₁ β₂) β₃, Kc, hKc, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ₁, hβ₂⟩, hβ₃⟩ := hβ
  obtain ⟨ha, P, Γ, Φ, R, Ps, hPs, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, -, -, hred, -⟩ := hfr β hβ₁
  obtain ⟨haA, -, -⟩ := hlarge β hβ₂ ν hνI
  obtain ⟨ha', hEm, KEf, hEK, hcn, H, -, -, -⟩ := hfuel β hβ₃ ν hνI
  -- the canonical holomorphic families agree with `Γ`, `Φ`
  obtain ⟨Γ', HΓ', hΓ'd, -, -⟩ := thermal_resolvent_family ha
  obtain ⟨Φ', HΦ', hΦ'd, -, -⟩ := fuel_resolvent_family ha hν1 hν2.le P.Vm
  have hΓd : DifferentiableOn ℂ Γ (nonEig (ouGenLin ha)) :=
    hΓ'd.congr fun z hz => HΓ.eq_of_isResolventOn HΓ' hz
  have hΦd : DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2.le P.Vm)) :=
    hΦ'd.congr fun z hz => HΦ.eq_of_isResolventOn HΦ' hz
  have hVm : P.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x
    show P.μ - P.E x = _
    rw [hPE, hPμ]
  obtain ⟨hΩΓ, hΩΦ⟩ := frame_region_nonEig ha hν1 hν2.le (Ω := lowAnnulus ρ B)
    (fun b hb => hb.1.le) (fun b hb => lowAnnulusCl_ne hρ0 (lowAnnulus_subset ρ B hb))
    H P.Vm hVm
  obtain ⟨r5, r6⟩ := hinv _ ha haA P hPμ0 (gaugeU (a := (mZero K K' β ν).2.2.2.1)
    (c₀ := innerC0) hPs) hΓd hΦd hΩΓ hΩΦ hred
  exact ⟨ha, P, Γ, Φ, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, r5, r6⟩

end FrameInverse

end ThermoBlowup
