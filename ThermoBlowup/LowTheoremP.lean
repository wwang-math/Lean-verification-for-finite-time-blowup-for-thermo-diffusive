/-
Copyright (c) 2026. All rights reserved.

# Theorem `lowv4:theorem` for the constructed family, all assertions

* `region_count_uniform`: the Schur complement count (`lowv4_count_uniform`) for the actual Schur
  family on an admissible region, with the conjugation symmetry of the actual family
  (`isUnit_one_sub_schurOp_conj`): exactly one characteristic value in each small disc about
  `b = 1` and `b = 1/2`, none elsewhere, real and positive, `|b - p| ≤ K(a⁻¹ + μ)`, the inverse
  bound `O(a²)` off the discs and first-order poles.
* `lowv4_theorem_family`: with the reduction estimate `≤ C_N a¹⁸/P` of `lowv4_annulus_family_P`
  and `a → ∞`, `μ → 0` along the family (`family_a_mu_large`), all assertions of
  Theorem `lowv4:theorem` for the constructed family on the low annulus `Ω(ρ, B) ⊇ A_{ρ,B}`.
-/
import ThermoBlowup.RedFamilyP
import ThermoBlowup.RedFamilyInverse

open MeasureTheory Set Filter Topology Complex Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section LowTheorem

set_option maxHeartbeats 4000000 in
/-- **The characteristic values on an admissible region, uniform form** (Theorem `lowv4:theorem`
from the reduction estimate): as `region_inverse_uniform`, with the resolvent families: for all
large `a`, `I - S_{2ab}` fails to be invertible at exactly one point of each disc `B(1, 1/16)`,
`B(1/2, 1/16)` and nowhere else in `Ω`; these points are real and positive, at distance
`≤ K(a⁻¹ + μ)` from `1` and `1/2`; off the discs `‖(I - S_{2ab})⁻¹‖ ≤ Ka²`, and the characteristic
values are first-order poles. -/
theorem region_count_uniform {ν μ₀ : ℝ} {Ω : Set ℂ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hμ₀ : 0 ≤ μ₀) (hμ₀s : μ₀ ≤ (1 - ν) / 400) (hΩo : IsOpen Ω) (hΩK : IsCompact (closure Ω))
    (hΩ0 : ∀ b ∈ closure Ω, b ≠ 0) (hΩre : ∀ b ∈ closure Ω, -1 < b.re)
    (hΩ1 : closedBall (1 : ℂ) (1 / 8) ⊆ Ω) (hΩ2 : closedBall (1 / 2 : ℂ) (1 / 8) ⊆ Ω) :
    ∃ A Kc : ℝ, 0 < Kc ∧ ∀ (a : ℝ) (ha : 0 < a), A ≤ a → ∀ (P : CoupledProfile),
      P.μ ∈ Icc 0 μ₀ → ∀ (U : Lp ℂ 2 (ouMeasure a) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
        {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)},
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ →
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ →
        DifferentiableOn ℂ Γ (nonEig (ouGenLin ha)) →
        DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2.le P.Vm)) →
        (∀ b ∈ Ω, 2 * (a : ℂ) * b ∈ nonEig (ouGenLin ha)) →
        (∀ b ∈ Ω, 2 * (a : ℂ) * b ∈ nonEig (commonLin ha hν1 hν2.le P.Vm)) →
        (∀ b ∈ Ω,
          ‖conjU U.symm (schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ (2 * a * b))
              (Φ (2 * a * b))) - thresholdOp -
            cOut a ν P.μ (2 * a * b) • (innerSL ℂ vL).smulRight uL‖ ≤ 1 / a ^ 3) →
        (∃! b, b ∈ ball (1 : ℂ) (1 / 16) ∧ ¬ IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith))
          P.ME (Γ (2 * a * b)) (Φ (2 * a * b)))) ∧
        (∃! b, b ∈ ball (1 / 2 : ℂ) (1 / 16) ∧ ¬ IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith))
          P.ME (Γ (2 * a * b)) (Φ (2 * a * b)))) ∧
        (∀ b ∈ Ω, ¬ IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ (2 * a * b))
            (Φ (2 * a * b))) → b ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16)) ∧
        (∀ b ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16),
          ¬ IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ (2 * a * b))
            (Φ (2 * a * b))) → b.im = 0 ∧ 0 < b.re) ∧
        (∀ p : ℂ, p = 1 ∨ p = 1 / 2 → ∀ b ∈ ball p (1 / 16),
          ¬ IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ (2 * a * b))
            (Φ (2 * a * b))) → ‖b - p‖ ≤ Kc * (1 / a + P.μ)) ∧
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
  refine ⟨A, K, hK, fun a ha haA P hPμ U Γ Φ HΓ HΦ hΓd hΦd hΩΓ hΩΦ hred => ?_⟩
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
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, -⟩ := hcount (Lp ℂ 2 (ouMeasure a)) he' hS₀e' hS₀l' huv'
    hB₀' hM' hN' hT' a haA P.μ hPμ (fun z => schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) (1 / a ^ 3) hŠd
    hred' le_rfl
  -- the conjugation symmetry of the characteristic values
  have hsym : ∀ b ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16),
      IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ (2 * a * conj b)) (Φ (2 * a * conj b))) ↔
        IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ (2 * a * b)) (Φ (2 * a * b))) := by
    intro b hb
    have hbΩ : b ∈ Ω := by
      rcases hb with hb | hb
      · exact hΩ1 (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) hb)
      · exact hΩ2 (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) hb)
    have e : 2 * (a : ℂ) * conj b = conj (2 * (a : ℂ) * b) := by
      rw [map_mul, map_mul, Complex.conj_ofReal, map_ofNat]
    rw [e]
    exact isUnit_one_sub_schurOp_conj ha hν1 hν2.le P.Vm (P.Sr hν) P.ME HΓ HΦ (hΩΓ b hbΩ)
      (hΩΦ b hbΩ)
  exact ⟨r1, r2, r3, r7 hsym, r4, r5, r6⟩

set_option maxHeartbeats 8000000 in
/-- **Theorem `lowv4:theorem` for the constructed family, all assertions** (on the low annulus
`Ω(ρ, B) = {Re b > -1/32, ρ/4 < |b| < B}`, `0 < ρ ≤ 1`, `B ≥ 3/2`, which contains the paper's
`A_{ρ,B}` in `b = z/(2a)`): for a cold family and fixed `ν ∈ [1/2, 1)` there are `β₀`, `K` and
`C_N` such that for every `β ≥ β₀`, with the coupled profile, the resolvent families and the
inner-scaling unitary `U` of the maximum scale `P`:
* the reduction estimate `‖US_{2ab}U⁻¹ - S₀ - c_out(2ab)w⟨ϑw,·⟩‖ ≤ C_N a¹⁸/P` on `Ω(ρ, B)`
  (equation `lowv4:reduction`, `N(a) = C_N a¹⁸`), and `C_N a¹⁸/P ≤ a⁻³ = o(a⁻²)`;
* `I - S_{2ab}` fails to be invertible at exactly one point `b_p` of each disc `B(p, 1/16)`,
  `p = 1, 1/2`, and nowhere else in `Ω(ρ, B)`; the points `b_p` are real and positive, with
  `|b_p - p| ≤ K(a⁻¹ + μ)`, and `K(a⁻¹ + μ) → 0` as `β → ∞` (so `z_p/a = 2b_p → 2p`: `z₁/a → 1`,
  `z₂/a → 2`);
* off the two discs `‖(I - S_{2ab})⁻¹‖ ≤ Ka²`, and the characteristic values are first-order
  poles, `|b - b_p|‖(I - S_{2ab})⁻¹‖ ≤ Ka²` (simple characteristic values). -/
theorem lowv4_theorem_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν ρ B : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hB : 3 / 2 ≤ B) :
    ∃ β₀ Kc CN : ℝ, 0 < Kc ∧ 0 < CN ∧
      Tendsto (fun β => Kc * (1 / (mZero K K' β ν).2.2.2.1 +
        mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)) atTop (𝓝 0) ∧
      ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        (∀ b ∈ lowAnnulus ρ B,
          ‖conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
              (schurOp (P.Sr (ν := ν) (by linarith)) P.ME
                (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))) -
            thresholdOp - cOut (mZero K K' β ν).2.2.2.1 ν P.μ (2 * (mZero K K' β ν).2.2.2.1 * b) •
              (innerSL ℂ vL).smulRight uL‖ ≤ CN * (mZero K K' β ν).2.2.2.1 ^ 18 / Ps) ∧
        CN * (mZero K K' β ν).2.2.2.1 ^ 18 / Ps ≤ 1 / (mZero K K' β ν).2.2.2.1 ^ 3 ∧
        (∃! b, b ∈ ball (1 : ℂ) (1 / 16) ∧ ¬ IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith))
          P.ME (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b)))) ∧
        (∃! b, b ∈ ball (1 / 2 : ℂ) (1 / 16) ∧ ¬ IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith))
          P.ME (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b)))) ∧
        (∀ b ∈ lowAnnulus ρ B, ¬ IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME
            (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))) →
          b ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16)) ∧
        (∀ b ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16),
          ¬ IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME
            (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))) →
          b.im = 0 ∧ 0 < b.re) ∧
        (∀ p : ℂ, p = 1 ∨ p = 1 / 2 → ∀ b ∈ ball p (1 / 16),
          ¬ IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME
            (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))) →
          ‖b - p‖ ≤ Kc * (1 / (mZero K K' β ν).2.2.2.1 + P.μ)) ∧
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
  set μ₀ := (1 - ν) / 400 with hμ₀d
  have hμ₀ : 0 < μ₀ := by rw [hμ₀d]; linarith
  obtain ⟨hΩo, hΩK, hΩ0, -, hΩ1, hΩ2⟩ := lowAnnulus_facts hρ0 hρ1 hB
  have hΩre : ∀ b ∈ closure (lowAnnulus ρ B), -1 < b.re := fun b hb => by
    have := (closure_minimal (lowAnnulus_subset ρ B) (isClosed_lowAnnulusCl ρ B) hb).1
    linarith
  obtain ⟨A, Kc, hKc, hcnt⟩ :=
    region_count_uniform hν1 hν2 hμ₀.le le_rfl hΩo hΩK hΩ0 hΩre hΩ1 hΩ2
  obtain ⟨β₁, Kc₁, CN, hKc₁, hCN0, hfr⟩ := lowv4_annulus_family_P hF hν1 hν2 hμ₀ le_rfl hρ0 hρ1 hB
  obtain ⟨β₂, hlarge⟩ := family_a_mu_large hF A hμ₀
  obtain ⟨β₃, hfuel⟩ := fuelcommonv4_family_uniform hF
  refine ⟨max (max β₁ β₂) β₃, Kc, CN, hKc, hCN0, ?_, fun β hβ => ?_⟩
  · -- `a → ∞` and `μ → 0`
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨β₄, h4⟩ := family_a_mu_large hF (4 * Kc / ε + 1) (μ₀ := ε / (4 * Kc)) (by positivity)
    refine ⟨β₄, fun β hβ => ?_⟩
    obtain ⟨haβ, hμpos, hμle⟩ := h4 β hβ ν hνI
    have ha0 : 0 < (mZero K K' β ν).2.2.2.1 := by
      have : 0 < 4 * Kc / ε + 1 := by positivity
      linarith
    have h1a : 1 / (mZero K K' β ν).2.2.2.1 ≤ ε / (4 * Kc) := by
      rw [div_le_div_iff₀ ha0 (by positivity)]
      have : 4 * Kc / ε * ε = 4 * Kc := by field_simp
      nlinarith
    have hpos : 0 ≤ Kc * (1 / (mZero K K' β ν).2.2.2.1 +
        mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos]
    calc Kc * (1 / (mZero K K' β ν).2.2.2.1 +
          mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1) ≤
          Kc * (ε / (4 * Kc) + ε / (4 * Kc)) := by gcongr
      _ = ε / 2 := by field_simp; ring
      _ < ε := by linarith
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ₁, hβ₂⟩, hβ₃⟩ := hβ
  obtain ⟨ha, P, Γ, Φ, R, Ps, hPs, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, -, hmaxd, hredP, hsmall, -⟩ :=
    hfr β hβ₁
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
  have hred : ∀ b ∈ lowAnnulus ρ B,
      ‖conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
          (schurOp (P.Sr (ν := ν) (by linarith)) P.ME
            (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))) -
        thresholdOp - cOut (mZero K K' β ν).2.2.2.1 ν P.μ (2 * (mZero K K' β ν).2.2.2.1 * b) •
          (innerSL ℂ vL).smulRight uL‖ ≤ 1 / (mZero K K' β ν).2.2.2.1 ^ 3 :=
    fun b hb => (hredP b hb).trans hsmall
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcnt _ ha haA P hPμ0
    (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs) HΓ HΦ hΓd hΦd hΩΓ hΩΦ hred
  exact ⟨ha, P, Γ, Φ, Ps, hPs, hPE, hPμ, hPF, HΓ, HΦ, hmaxd, hredP, hsmall, c1, c2, c3, c4, c5,
    c6, c7⟩

end LowTheorem

end ThermoBlowup
