/-
Copyright (c) 2026. All rights reserved.

# The polynomial coupled resolvent on the low annulus (Theorem `fixedlowv4:resolvent`)

For the constructed family, fixed `ν ∈ [1/2, 1)`, `0 < ρ ≤ 1`, `B ≥ 3/2`, `0 < ε ≤ 1/2` and all
large `β`:
* at every `z = 2ab`, `b` in the low annulus `Ω(ρ, B)` with `|z/a - 1|, |z/a - 2| ≥ ε`, the point
  `z` is not an eigenvalue of `𝓛` and `‖(z - 𝓛)⁻¹‖ ≤ N(a) = K_Ra^{D_R}`
  (`fixedlowv4_resolvent_annulus_family`): the frame roots lie within `K(a⁻¹ + μ) ≤ ε/4` of
  `1/2` and `1` (`region_count_uniform`), so `‖(I - S_z)⁻¹‖ ≤ Ka²(1 + 4/ε)`; the exact
  reconstruction of `(z - 𝓛)⁻¹` (`coupled_eq_elimSol`) is bounded through the localized columns,
  rows and scalar norms of Lemma `fixedlowv4:localized` (`fl_res_point`), and the factor `√P`
  cancels (`fl_res_const_le`);
* the central Riesz projections on `|z| = ra`, `ρ/2 < r ≤ 1/32`, and the Riesz projections on
  `|z - a| = δa`, `|z - 2a| = δa`, `ε ≤ δ ≤ 1/4`, have norm `≤ K_Ra^{D_R + 1}`
  (`fixedlowv4_resolvent_family_full`).
-/
import ThermoBlowup.FLLocalized
import ThermoBlowup.LowTheoremP

open MeasureTheory Set Filter Topology Complex Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section FLResPoint

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

set_option maxHeartbeats 2000000 in
/-- **The coupled resolvent at a point from the localized estimates** (Theorem
`fixedlowv4:resolvent` at a point): if `I - S_z` is invertible with `‖(I - S_z)⁻¹‖ ≤ M_w`, the
scalar norms are `≤ A_Φ, A_Γ, A_K`, the columns `‖Φ_z√r‖_HS ≤ κ_Φ`, `‖𝒦_z√r‖_HS ≤ κ_K` and the
rows `‖√rΓ_z‖_HS ≤ ρ_Γ`, `‖√r𝒦_z‖_HS ≤ ρ_K`, then `z` is not an eigenvalue of `𝓛` and
`‖(z - 𝓛)⁻¹‖ ≤ A_Φ + 3A_Γ + 2A_K + (κ_Φ + κ_K)M_w(3ρ_Γ + 2ρ_K)`. -/
theorem fl_res_point (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hν0 : 0 < ν) {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (HR : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (hu : IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)))
    {Mw AΦ AΓ AK κΦ κK ρΓ ρK : ℝ}
    (hMw : ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ Mw)
    (hAΦ : ‖Φ z‖ ≤ AΦ) (hAΓ : ‖Γ z‖ ≤ AΓ)
    (hAK : ‖(Γ z).comp (1 - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z))‖ ≤ AK)
    (hκΦ : BasisTrace.IsHS (hermiteBasis ha) ((Φ z).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)) ∧
      BasisTrace.hsNorm (hermiteBasis ha) ((Φ z).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)) ≤ κΦ)
    (hκK : BasisTrace.IsHS (hermiteBasis ha) (((Γ z).comp
        (1 - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z))).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)) ∧
      BasisTrace.hsNorm (hermiteBasis ha) (((Γ z).comp
        (1 - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z))).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)) ≤ κK)
    (hρΓ : BasisTrace.IsHS (hermiteBasis ha) (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗).comp (Γ z)) ∧
      BasisTrace.hsNorm (hermiteBasis ha) (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗).comp (Γ z)) ≤ ρΓ)
    (hρK : BasisTrace.IsHS (hermiteBasis ha) (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗).comp
        ((Γ z).comp (1 - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)))) ∧
      BasisTrace.hsNorm (hermiteBasis ha) (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗).comp
        ((Γ z).comp (1 - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)))) ≤ ρK) :
    z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) ∧
      ‖R z‖ ≤ AΦ + (3 * AΓ + 2 * AK) + (κΦ + κK) * (Mw * (3 * ρΓ + 2 * ρK)) := by
  have hzR : z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := by
    intro w hw
    by_contra hw0
    obtain ⟨g, hg0, hSg⟩ := (coupled_eigen_iff_schur ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0)
      (Pr.Rm hν0) (Pr.Sr hν0) Pr.ME (Pr.hβ hν0) (Pr.hγ hν0) (Pr.hρ hν0) z (Γ z) (Φ z)
      (HΓ.mem z hzΓ) (HΓ.right z hzΓ) (HΓ.left z hzΓ) (HΦ.mem z hzΦ) (HΦ.right z hzΦ)
      hzΦ).mp ⟨w, hw0, hw⟩
    apply hg0
    apply (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hSg, sub_self,
      map_zero]
  refine ⟨hzR, ?_⟩
  have hReq := coupled_eq_elimSol Pr ha hν1 hν2.le hν0 HΓ HΦ HR hzΓ hzΦ hzR hu
  set sr := Pr.Sr hν0 with hsrd
  have hK0 : 0 ≤ AK := (norm_nonneg _).trans hAK
  have hAK' : ∀ x, ‖Γ z (x - Pr.ME.op (Φ z x))‖ ≤ AK * ‖x‖ := by
    intro x
    have h := ((Γ z).comp (1 - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z))).le_opNorm x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right hAK (norm_nonneg _))
  have hρΓ0 : 0 ≤ ρΓ := (BasisTrace.hsNorm_nonneg _ _).trans hρΓ.2
  have hρΓ' : ∀ x, ‖sr.op (Γ z x)‖ ≤ ρΓ * ‖x‖ := by
    intro x
    have h := ((sr.op : 𝓗 →L[ℂ] 𝓗).comp (Γ z)).le_opNorm x
    have hn := (BasisTrace.IsHS.norm_le (hermiteBasis ha) hρΓ.1).trans hρΓ.2
    simp only [ContinuousLinearMap.comp_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hρK0 : 0 ≤ ρK := (BasisTrace.hsNorm_nonneg _ _).trans hρK.2
  have hρK' : ∀ x, ‖sr.op (Γ z (x - Pr.ME.op (Φ z x)))‖ ≤ ρK * ‖x‖ := by
    intro x
    have h := ((sr.op : 𝓗 →L[ℂ] 𝓗).comp ((Γ z).comp
      (1 - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)))).le_opNorm x
    have hn := (BasisTrace.IsHS.norm_le (hermiteBasis ha) hρK.1).trans hρK.2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hκΦ0 : 0 ≤ κΦ := (BasisTrace.hsNorm_nonneg _ _).trans hκΦ.2
  have hκΦ' : ∀ x, ‖Φ z (sr.op x)‖ ≤ κΦ * ‖x‖ := by
    intro x
    have h := ((Φ z).comp (sr.op : 𝓗 →L[ℂ] 𝓗)).le_opNorm x
    have hn := (BasisTrace.IsHS.norm_le (hermiteBasis ha) hκΦ.1).trans hκΦ.2
    simp only [ContinuousLinearMap.comp_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hκK0 : 0 ≤ κK := (BasisTrace.hsNorm_nonneg _ _).trans hκK.2
  have hκK' : ∀ x, ‖Γ z (sr.op x - Pr.ME.op (Φ z (sr.op x)))‖ ≤ κK * ‖x‖ := by
    intro x
    have h := (((Γ z).comp (1 - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z))).comp
      (sr.op : 𝓗 →L[ℂ] 𝓗)).le_opNorm x
    have hn := (BasisTrace.IsHS.norm_le (hermiteBasis ha) hκK.1).trans hκK.2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hAΦ0 : 0 ≤ AΦ := (norm_nonneg _).trans hAΦ
  have hAΓ0 : 0 ≤ AΓ := (norm_nonneg _).trans hAΓ
  have hMw0 : 0 ≤ Mw := (norm_nonneg _).trans hMw
  rw [hReq]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  exact elim_bound_rc sr Pr.ME (Γ z) (Φ z) _ hAΦ hAΓ hK0 hAK' hρΓ0 hρΓ' hρK0 hρK' hκΦ0 hκΦ'
    hκK0 hκK' hMw hν1 hν2.le g

end FLResPoint

section FLResArith

/-- A root `w` with `|w - p| ≤ ε/4` is at distance `≥ ε/4` from `b` with `|b - p| ≥ ε/2`. -/
lemma dist_root_ge {b w p : ℂ} {ε : ℝ} (hb : ε / 2 ≤ ‖b - p‖) (hw : ‖w - p‖ ≤ ε / 4) :
    ε / 4 ≤ ‖b - w‖ := by
  have := norm_sub_le_norm_sub_add_norm_sub b w p
  linarith

/-- `d·x ≤ K` with `d ≥ ε/4` gives `x ≤ K(1 + 4/ε)`. -/
lemma le_of_dist_mul_le {x d K ε : ℝ} (hε : 0 < ε) (hd : ε / 4 ≤ d) (hx : 0 ≤ x) (hK : 0 ≤ K)
    (h : d * x ≤ K) : x ≤ K * (1 + 4 / ε) := by
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have h1 : x ≤ K / d := by rw [le_div_iff₀ hd0]; linarith [mul_comm d x]
  have h2 : K / d ≤ K / (ε / 4) := div_le_div_of_nonneg_left hK (by positivity) hd
  have h3 : K / (ε / 4) = 4 * K / ε := by field_simp
  have h4 : 0 ≤ 4 * K / ε := by positivity
  have h5 : K * (1 + 4 / ε) = K + 4 * K / ε := by field_simp
  linarith

/-- The polynomial resolvent constant: `√P` cancels between the columns and the rows. -/
lemma fl_res_const_le {a Ps Kn Kc Dc Kr Kci ε ρ : ℝ} (ha : 1 ≤ a) (hPs : 0 < Ps)
    (hKn : 0 ≤ Kn) (hKc : 0 ≤ Kc) (hDc : 0 ≤ Dc) (hKr : 0 ≤ Kr) (hKci : 0 ≤ Kci) (hε : 0 < ε)
    (hρ : 0 < ρ) :
    Kn / a + (3 * (Kn / a) + 2 * (Kn / a)) +
      (Kc * a ^ Dc / Real.sqrt Ps + (9 + 12 / ρ) * (Kc * a ^ Dc / Real.sqrt Ps)) *
        (Kci * a ^ 2 * (1 + 4 / ε) *
          (3 * (Kr * Real.sqrt Ps / Real.sqrt (Real.sqrt (a ^ 3))) +
            2 * (Kr * Real.sqrt Ps / Real.sqrt (Real.sqrt (a ^ 3))))) ≤
      (6 * Kn + 5 * (10 + 12 / ρ) * Kc * Kci * (1 + 4 / ε) * Kr) * a ^ (Dc + 2) := by
  have ha0 : 0 < a := by linarith
  have hs : 0 < Real.sqrt Ps := Real.sqrt_pos.mpr hPs
  have hq1 : 1 ≤ Real.sqrt (Real.sqrt (a ^ 3)) := by
    have h1 : 1 ≤ a ^ 3 := one_le_pow₀ ha
    have h2 : 1 ≤ Real.sqrt (a ^ 3) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h1
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h2
  have hq0 : 0 < Real.sqrt (Real.sqrt (a ^ 3)) := by linarith
  have hA1 : 1 ≤ a ^ Dc := Real.one_le_rpow ha hDc
  have hp2 : a ^ (Dc + 2) = a ^ Dc * a ^ 2 := by
    rw [Real.rpow_add ha0, Real.rpow_two]
  set q := Real.sqrt (Real.sqrt (a ^ 3)) with hqd
  set A := a ^ Dc with hAd
  set c := 5 * (10 + 12 / ρ) * Kc * Kci * (1 + 4 / ε) * Kr with hcd
  have hc0 : 0 ≤ c := by rw [hcd]; positivity
  have e : Kn / a + (3 * (Kn / a) + 2 * (Kn / a)) +
      (Kc * A / Real.sqrt Ps + (9 + 12 / ρ) * (Kc * A / Real.sqrt Ps)) *
        (Kci * a ^ 2 * (1 + 4 / ε) *
          (3 * (Kr * Real.sqrt Ps / q) + 2 * (Kr * Real.sqrt Ps / q))) =
      6 * Kn / a + c * (A * a ^ 2 / q) := by
    rw [hcd]; field_simp; ring
  rw [e, hp2]
  have h1 : 6 * Kn / a ≤ 6 * Kn * (A * a ^ 2) := by
    have hAa : 1 ≤ A * a ^ 2 := by nlinarith [one_le_pow₀ (n := 2) ha]
    calc 6 * Kn / a ≤ 6 * Kn := div_le_self (by positivity) ha
      _ ≤ 6 * Kn * (A * a ^ 2) := le_mul_of_one_le_right (by positivity) hAa
  have h2 : A * a ^ 2 / q ≤ A * a ^ 2 := div_le_self (by positivity) hq1
  have h3 : c * (A * a ^ 2 / q) ≤ c * (A * a ^ 2) := mul_le_mul_of_nonneg_left h2 hc0
  nlinarith

/-- `K(1/a + μ) ≤ ε/4` once `a ≥ 8K/ε` and `μ ≤ ε/(8K)`. -/
lemma kc_small {Kc a μ ε : ℝ} (hK : 0 < Kc) (hε : 0 < ε) (ha : 8 * Kc / ε ≤ a)
    (hμ : μ ≤ ε / (8 * Kc)) : Kc * (1 / a + μ) ≤ ε / 4 := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have h1 : 1 / a ≤ ε / (8 * Kc) := by
    rw [div_le_div_iff₀ ha0 (by positivity)]
    rw [div_le_iff₀ hε] at ha
    linarith
  have h2 : Kc * (1 / a + μ) ≤ Kc * (ε / (8 * Kc) + ε / (8 * Kc)) :=
    mul_le_mul_of_nonneg_left (add_le_add h1 hμ) hK.le
  have h3 : Kc * (ε / (8 * Kc) + ε / (8 * Kc)) = ε / 4 := by field_simp; ring
  linarith

end FLResArith


section FLResFamily

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 32000000 in
/-- **Theorem `fixedlowv4:resolvent` for the constructed family, the resolvent bound**: for fixed
`ν ∈ [1/2, 1)`, `0 < ρ ≤ 1`, `B ≥ 3/2` and `ε > 0` there are `K_R`, `D_R` such that for all large
`β`, at every `z = 2ab` with `b` in the low annulus `Ω(ρ, B)` and `|b - 1/2|, |b - 1| ≥ ε/2`
(i.e. `|z/a - 1|, |z/a - 2| ≥ ε`), `z` is not an eigenvalue of the coupled operator `𝓛` and
`‖(z - 𝓛)⁻¹‖ ≤ K_R a^{D_R}`. The Schur inverse is `≤ K a²(1 + 4/ε)` there (the frame roots are
within `K(a⁻¹ + μ) ≤ ε/4` of `1/2` and `1`), and the factor `√P` of the rows cancels against the
`P^{-1/2}` of the columns. -/
theorem fixedlowv4_resolvent_annulus_family (hF : ColdFamily K K') {ν ρ B ε : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hB : 3 / 2 ≤ B)
    (hεpos : 0 < ε) :
    ∃ KR DR : ℝ, 0 ≤ KR ∧ 0 ≤ DR ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith))) (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) R ∧
        ∀ b ∈ lowAnnulus ρ B, ε / 2 ≤ ‖b - 1 / 2‖ → ε / 2 ≤ ‖b - 1‖ →
          2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b ∈ nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
            (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith))) ∧
          ‖R (2 * (mZero K K' β ν).2.2.2.1 * b)‖ ≤ KR * (mZero K K' β ν).2.2.2.1 ^ DR := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨μ₀, hμ₀d⟩ : ∃ μ₀ : ℝ, μ₀ = (1 - ν) / 400 := ⟨_, rfl⟩
  have hμ₀ : 0 < μ₀ := by rw [hμ₀d]; linarith
  have hμ₀s : μ₀ ≤ (1 - ν) / 400 := hμ₀d.le
  have hμ₀1 : μ₀ ≤ 1 := by rw [hμ₀d]; linarith
  have hB1 : 1 ≤ B := by linarith
  obtain ⟨hΩo, hΩK, hΩ0, hΩs, hΩ1, hΩ2⟩ := lowAnnulus_facts hρ0 hρ1 hB
  obtain ⟨β₁, Kc₀, -, hmain⟩ :=
    lowv4_threshold_family hF hν1 hν2 hμ₀ hμ₀s hΩo hΩK hΩ0 hΩs hΩ1 hΩ2
  obtain ⟨A₀, M₀, hA₀, hM₀1, hout⟩ := local_outer (ν := ν) (μ₀ := μ₀) hν0 hμ₀.le
    (Kb := lowAnnulusCl ρ B) (isCompact_lowAnnulusCl ρ B)
    (fun b hb => lowAnnulusCl_ne hρ0 hb) (fun b hb => by have := hb.1; linarith)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max M₀ (max (2 / ρ) (3 * B + 3)) := ⟨_, rfl⟩
  have hM₀M : M₀ ≤ M := by rw [hM]; exact le_max_left _ _
  have hM1 : 1 ≤ M := hM₀1.trans hM₀M
  have hM0 : 0 ≤ M := by linarith
  have hMρ : 2 ≤ M * ρ := by
    have : 2 / ρ ≤ M := by rw [hM]; exact (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hρ0] at this; linarith
  have hM3 : 3 * B + 3 ≤ M := by rw [hM]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hMB : 2 * B ≤ M := by linarith
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF (12 * M + 30) (by linarith)
  obtain ⟨C, hC, β₂, hdat⟩ := hdata (KN + 96) (by linarith)
  obtain ⟨β₃, hfuel⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = Real.sqrt (12 * resN) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; exact Real.sqrt_nonneg _
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = 2 + 5 * M ^ 4 * C₁ ^ 4 + 116352 * (1 + C₁) ^ 4 := ⟨_, rfl⟩
  have hCf0 : 0 ≤ Cf := by rw [hCf]; positivity
  obtain ⟨L₀, hL₀1, herr⟩ := reduction_error_eventually M innerC0 C Cf (KN + 96) hM1
    (by linarith) hC.le hCf0
  obtain ⟨Ar, Cr₀, Dr, hAr, hCr₀, hDr, hfree⟩ := fl_free_ratio (B := B) hν0 hρ0 hρ1
  have hΩre : ∀ b ∈ closure (lowAnnulus ρ B), -1 < b.re := fun b hb => by
    have := (closure_minimal (lowAnnulus_subset ρ B) (isClosed_lowAnnulusCl ρ B) hb).1
    linarith
  obtain ⟨Acnt, Kci, hKci, hcount⟩ :=
    region_count_uniform hν1 hν2 hμ₀.le hμ₀s hΩo hΩK hΩ0 hΩre hΩ1 hΩ2
  obtain ⟨β₅, hamu⟩ := family_a_mu_large hF 0 (μ₀ := ε / (8 * Kci)) (by positivity)
  -- the constants
  have hCrho0 := Crho_nonneg
  obtain ⟨cN, hcN⟩ : ∃ cN : ℝ, cN = (9 + 12 / ρ) * (13 * C₁ + 12) * (2 / ρ) := ⟨_, rfl⟩
  obtain ⟨cD, hcD⟩ : ∃ cD : ℝ, cD = 24 / 5 * C₁ ^ 2 / ρ ^ 2 + 260 * (1 + C₁) ^ 2 := ⟨_, rfl⟩
  have hcN0 : 0 ≤ cN := by rw [hcN]; positivity
  have hcD0 : 0 ≤ cD := by rw [hcD]; positivity
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ,
      Kc = 5 * (6 * (KN + 97) * Real.sqrt Crho + 1) * (Cr₀ + 1) + Cf := ⟨_, rfl⟩
  obtain ⟨Kr, hKr⟩ : ∃ Kr : ℝ, Kr = (Real.sqrt (Real.sqrt (128 / ρ ^ 3 + 512 / ρ ^ 4)) +
      Real.sqrt (Real.sqrt (4 * cN ^ 2 * (16 * cD + cN ^ 2 / 2)))) *
        Real.sqrt (1 + 2 * Crho) := ⟨_, rfl⟩
  obtain ⟨Kn, hKn⟩ : ∃ Kn : ℝ, Kn = 4 / ρ + 2 / ρ * (13 * C₁ + 12) + cN := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have hKr0 : 0 ≤ Kr := by rw [hKr]; positivity
  have hKn0 : 0 ≤ Kn := by rw [hKn]; positivity
  obtain ⟨KR, hKRd⟩ : ∃ KR : ℝ,
      KR = 6 * Kn + 5 * (10 + 12 / ρ) * Kc * Kci * (1 + 4 / ε) * Kr := ⟨_, rfl⟩
  have hKR0 : 0 ≤ KR := by rw [hKRd]; positivity
  refine ⟨KR, Dr + 1 + 2, hKR0, by linarith,
    max (max (max β₁ β₂) (max β₃ β₄)) (max β₅ (Real.exp (max (max L₀ A₀)
      (max (8 * M + 400) (max Ar (max Acnt (8 * Kci / ε))))))), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, hβ₃, hβ₄⟩, hβ₅', hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  have hlogβ : max (max L₀ A₀) (max (8 * M + 400) (max Ar (max Acnt (8 * Kci / ε)))) ≤
      Real.log β := by
    rw [Real.le_log_iff_exp_le hβ0]; exact hβe
  simp only [max_le_iff] at hlogβ
  obtain ⟨⟨hlL₀, hlA₀⟩, hlM, hlAr, hlAc, hlKε⟩ := hlogβ
  obtain ⟨ha, Pr, Γ, Φ, R, hPE, hPμ, hPμ0, hPF, hPEc, hPFc, hPFb, HΓ, HΦ, HR, -⟩ :=
    hmain β hβ₁
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, -, hla, ha3, hPstar, hrel, hhot, hc0, htail,
    hcold⟩ := hdat β hβ₂ ν hνI
  obtain ⟨ha', hEm, KEf, hEK, hcn, H, -, hPf, -⟩ := hfuel β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', -, hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  have hlogP : Real.log β ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) :=
    Real.log_le_log hβ0 hβP
  -- the scale `P ≤ 2P_*`
  have hPs' : asmP K K' β ν (mZero K K' β ν) ξm' = asmP K K' β ν (mZero K K' β ν) ξm := by
    have h1 := hmax ξm' hξm'
    have h2 := hmax' ξm hξm
    simp only [asmP]
    rw [le_antisymm h1 h2]
  have hcz : 1 ≤ cutZ β := by
    unfold cutZ; have := Fa.hlog; linarith
  have hsmall := Fa.hsmall
  have hε0 := Fa.hε0
  have hcz5 : 1 ≤ cutZ β ^ 5 := one_le_pow₀ hcz
  have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 := by
    have : 10 ^ 25 * asmEps K K' β ν ≤ 1 / 1000 := by
      have h1 : 10 ^ 25 * asmEps K K' β ν * 1 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
        mul_le_mul_of_nonneg_left hcz5 (by positivity)
      linarith
    linarith
  have hPup : asmP K K' β ν (mZero K K' β ν) ξm ≤ 2 * Pstar (mZero K K' β ν).2.2.2.1 := by
    rw [hPs'] at hratio
    have hPb := Fa.Pb_pos
    have := (abs_le.mp (hratio.trans hεs)).2
    rw [div_sub_one hPb.ne', div_le_iff₀ hPb] at this
    linarith
  have hLP : L₀ ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := le_trans hlL₀ hlogP
  have ha400 : 400 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have ha64 : 64 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have haA : A₀ ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have haM : 8 * M ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have haR : Ar ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have haAc : Acnt ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have haKε : 8 * Kci / ε ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have hPstar0 : 0 ≤ Pstar (mZero K K' β ν).2.2.2.1 := Fa.Pb_pos.le
  obtain ⟨hwin, hfin⟩ := herr (mZero K K' β ν).2.2.2.1 (asmP K K' β ν (mZero K K' β ν) ξm) ν
    (10 * Pstar (mZero K K' β ν).2.2.2.1) hPs0 hLP ha64 ha3 hνI (by positivity) (by linarith)
  have hVm : Pr.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x
    show Pr.μ - Pr.E x = _
    rw [hPE, hPμ]
  have hzΦ : ∀ z : ℂ, -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → z ≠ 0 →
      z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) := fun z hz hz0 =>
    mem_nonEig_commonLin ha hν1 hν2.le H Pr.Vm hVm hz hz0
  have hPf' : ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ C₁ := by
    rw [hC₁]; exact hPf
  have hr : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
      commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ 1 + C₁ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hPf')
  have hΦadj : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → (mZero K K' β ν).2.2.2.1 ≤ M * ‖z‖ →
      ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
        ∀ t, 0 ≤ t → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) t‖ ≤ Cf * ‖g‖ := by
    intro z hzΦ' hz0 hzre hzM g
    obtain ⟨hmem, hpt⟩ := fuel_adjoint_point H Pr.Vm hVm HΦ hzΦ' hz0 hzre g
    refine ⟨hmem, fun t ht => (hpt t ht).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have hzn' : (mZero K K' β ν).2.2.2.1 / M ≤ ‖z‖ := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [hCf]
    exact fuel_const_le (by linarith) hM1 hzn' (norm_nonneg _) hPf' (norm_nonneg _) hr
  have hP1w : 1 ≤ (asmP K K' β ν (mZero K K' β ν) ξm) := hwin.2.2.2.2.2.2.2.2.1
  have hMCf : M * Cf ≤ (asmP K K' β ν (mZero K K' β ν) ξm) := hwin.2.2.2.2.2.2.2.2.2.1
  have hΦP : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → (mZero K K' β ν).2.2.2.1 ≤ M * ‖z‖ →
      ‖Φ z‖ ≤ (asmP K K' β ν (mZero K K' β ν) ξm) := by
    intro z hzΦ' hz0 hzre hzM
    have h1 := fuel_opNorm_le H Pr.Vm hVm HΦ hzΦ' hz0 hzre
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hnum : ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ +
        12 * ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
          commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ 13 * (1 + C₁) := by
      linarith
    have hinv' : 1 / ‖z‖ ≤ M / (mZero K K' β ν).2.2.2.1 := by
      rw [div_le_div_iff₀ hzn ha]; linarith
    have hCfge : 1 + C₁ ≤ Cf := by
      have h1' : 1 ≤ 1 + C₁ := by linarith
      have h2' : 1 + C₁ ≤ (1 + C₁) ^ 4 := by
        calc 1 + C₁ = (1 + C₁) ^ 1 := (pow_one _).symm
          _ ≤ (1 + C₁) ^ 4 := pow_le_pow_right₀ h1' (by norm_num)
      have h3' : 0 ≤ 5 * M ^ 4 * C₁ ^ 4 := by positivity
      rw [hCf]; linarith
    have k1 : M * (1 + C₁) ≤ M * Cf := mul_le_mul_of_nonneg_left hCfge hM0
    have k0 : 0 ≤ M * Cf := by positivity
    have k2 : M * Cf * 64 ≤ M * Cf * (mZero K K' β ν).2.2.2.1 :=
      mul_le_mul_of_nonneg_left ha64 k0
    calc ‖Φ z‖ ≤ _ := h1
      _ = (‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ +
          12 * ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
            commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖) * (1 / ‖z‖) := by ring
      _ ≤ (13 * (1 + C₁)) * (M / (mZero K K' β ν).2.2.2.1) :=
          mul_le_mul hnum hinv' (by positivity) (by positivity)
      _ ≤ M * Cf := by
          rw [mul_div_assoc', div_le_iff₀ ha]
          nlinarith
      _ ≤ _ := hMCf
  have htail13 := htail.trans
    (Real.rpow_le_rpow_of_exponent_le (z := -(13 : ℝ)) hP1w (by linarith))
  have htail21 : (∫ η in (innerC0 - (asmP K K' β ν (mZero K K' β ν) ξm))..(-(KN *
        Real.log (asmP K K' β ν (mZero K K' β ν) ξm))),
        momQ K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η *
          momF K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η) +
      (∫ η in Ioi (KN * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)),
        momQ K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η *
          momF K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η) ≤
      (asmP K K' β ν (mZero K K' β ν) ξm) ^ (-(((20 : ℕ) : ℝ) + 1)) := by
    refine htail.trans (Real.rpow_le_rpow_of_exponent_le hP1w ?_)
    push_cast; linarith
  have hlog1 : 1 ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := le_trans hL₀1 hLP
  obtain ⟨hPlo, hPhi⟩ := Pstar_bounds ha1
  have hlogPa : Real.log (asmP K K' β ν (mZero K K' β ν) ξm) ≤ (mZero K K' β ν).2.2.2.1 :=
    log_Ps_le ha400 hPs0 (by linarith)
  -- the column through the compact-parameter Kummer ratio
  have hPμI : Pr.μ ∈ Icc (0 : ℝ) 1 := ⟨hPμ0.1, hPμ0.2.trans hμ₀1⟩
  have hkum : ∀ b ∈ lowAnnulus ρ B, ∀ X ∈ Icc (1 / 2 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) X,
      ‖freeH ν (mZero K K' β ν).2.2.2.1 (2 * (mZero K K' β ν).2.2.2.1 * b - Pr.μ -
          (mZero K K' β ν).2.2.2.1) x‖ ≤
        Cr₀ * (mZero K K' β ν).2.2.2.1 ^ Dr *
          Real.exp (-((mZero K K' β ν).2.2.2.1 * (X ^ 2 - x ^ 2) / (2 * ν))) *
          ‖freeH ν (mZero K K' β ν).2.2.2.1 (2 * (mZero K K' β ν).2.2.2.1 * b - Pr.μ -
            (mZero K K' β ν).2.2.2.1) X‖ :=
    fun b hb X hX x hx => hfree _ haR Pr.μ hPμI b hb X hX x hx
  have hcol := fl_column_annulus_at hν1 hν2 hμ₀1 ha Pr hPE hPμ0 hPF hPEc hPFc HΦ hCf0 hM₀1
    hM₀M haM hMρ hMB hzΦ hΦadj (hout _ haA) hmax Fa hPs0 ha64 hPstar hrel hhot hc0 htail13
    hcold hKN0 hlog1 hwin hfin htail21 ha3 ha400 hM3 hρ0 hB1 (by positivity) hkum
  -- the reduction, the Schur count and the location of the frame roots
  have hred := family_reduction_at hν1 hν2 hμ₀1 ha Pr hPE hPμ0 hPF hPEc hPFc hPFb HΓ HΦ hCf0
    hM₀1 hM₀M haM hMρ hMB hzΦ hΦadj hΦP (hout _ haA) hmax Fa hPs0 ha64 hPstar hrel hhot hc0
    htail13 hcold hKN0 hlog1 hwin hfin
  obtain ⟨Γ', HΓ', hΓ'd, -, -⟩ := thermal_resolvent_family ha
  obtain ⟨Φ', HΦ', hΦ'd, -, -⟩ := fuel_resolvent_family ha hν1 hν2.le Pr.Vm
  have hΓd : DifferentiableOn ℂ Γ (nonEig (ouGenLin ha)) :=
    hΓ'd.congr fun z hz => HΓ.eq_of_isResolventOn HΓ' hz
  have hΦd : DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) :=
    hΦ'd.congr fun z hz => HΦ.eq_of_isResolventOn HΦ' hz
  have hμle := (hamu β hβ₅' ν hνI).2.2
  have hμε : Pr.μ ≤ ε / (8 * Kci) := by rw [hPμ]; exact hμle
  have hKμ : Kci * (1 / (mZero K K' β ν).2.2.2.1 + Pr.μ) ≤ ε / 4 :=
    kc_small hKci hεpos haKε hμε
  -- the total reaction
  obtain ⟨hRi, hR⟩ := fl_total_reaction Fa Pr hν0 hPF hPFc hPs0 hP1w hKN0 hlog1 hc0 htail21
    hrel hC.le hwin.2.2.2.2.2.1 hwin.2.1 hwin.2.2.1
  -- the frame region
  obtain ⟨hΩΓ, hΩΦ⟩ := frame_region_nonEig ha hν1 hν2.le (Ω := lowAnnulus ρ B)
    (fun b hb => hb.1.le) (fun b hb => lowAnnulusCl_ne hρ0 (lowAnnulus_subset ρ B hb))
    H Pr.Vm hVm
  obtain ⟨hex1, hex2, -, -, hloc, hoff, hin⟩ := hcount _ ha haAc Pr hPμ0
    (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs0) HΓ HΦ hΓd hΦd hΩΓ hΩΦ hred
  have hZ0 : 0 ≤ (KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := by
    have : 0 ≤ KN + 96 := by linarith
    positivity
  have hZle : (KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) ≤
      (KN + 96) * (mZero K K' β ν).2.2.2.1 :=
    mul_le_mul_of_nonneg_left hlogPa (by linarith)
  have hcolC := fl_col_const_le ha1 hZ0 hZle hKN0.le hCr₀.le hDr hCf0
  rw [← hKc] at hcolC
  have hsP := Real.sqrt_nonneg (asmP K K' β ν (mZero K K' β ν) ξm)
  have hsR : Real.sqrt ((1 + 2 * Crho) * asmP K K' β ν (mZero K K' β ν) ξm) =
      Real.sqrt (1 + 2 * Crho) * Real.sqrt (asmP K K' β ν (mZero K K' β ν) ξm) :=
    Real.sqrt_mul (by positivity) _
  have ha3s : 0 < Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) := by positivity
  have e6 : (9 : ℝ) + 6 / (ρ / 2) = 9 + 12 / ρ := by field_simp; ring
  refine ⟨ha, Pr, R, hPE, hPμ, hPF, HR, fun b hb hb12 hb1 => ?_⟩
  obtain ⟨hcolI, hcolN⟩ := hcol b hb
  obtain ⟨hbre, hbρ, hbB⟩ := hb
  have hbn : 0 < ‖b‖ := lt_of_le_of_lt (by positivity) hbρ
  have hz0 : 2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b ≠ 0 := by
    have : ((mZero K K' β ν).2.2.2.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    exact mul_ne_zero (mul_ne_zero two_ne_zero this) (norm_pos_iff.mp hbn)
  have hzn : ‖2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b‖ = 2 * (mZero K K' β ν).2.2.2.1 * ‖b‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]; norm_num
  have hzδ : ρ / 2 * (mZero K K' β ν).2.2.2.1 ≤ ‖2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b‖ := by
    rw [hzn]; nlinarith
  have hzre : (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b).re = 2 * (mZero K K' β ν).2.2.2.1 * b.re := by
    simp [Complex.mul_re]
  have hz16 : -((mZero K K' β ν).2.2.2.1 / 16) ≤ (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b).re := by
    rw [hzre]; nlinarith
  have hbΩ : b ∈ lowAnnulus ρ B := ⟨hbre, hbρ, hbB⟩
  obtain ⟨hΓn, hΦn, h𝒦n, ⟨hΓI, hΓH⟩, ⟨h𝒦I, h𝒦H⟩, hcolK⟩ :=
    fl_point_bounds Pr ha hν1 hν2 HΓ HΦ (hΩΓ b hbΩ) (hΩΦ b hbΩ) hz16 hz0 (δ := ρ / 2)
      (by positivity) hzδ hPμ0.1 (by linarith [hPμI.2]) H hVm hPf' hRi hR
  -- the column bound
  have hcol1 : BasisTrace.hsNorm (hermiteBasis ha) ((Φ (2 * (mZero K K' β ν).2.2.2.1 * b)).comp
      ((Pr.Sr (ν := ν) (by linarith)).op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ≤
      Kc * (mZero K K' β ν).2.2.2.1 ^ (Dr + 1) /
        Real.sqrt (asmP K K' β ν (mZero K K' β ν) ξm) :=
    hcolN.trans (div_le_div_of_nonneg_right hcolC hsP)
  obtain ⟨hKI, hKH⟩ := hcolK hcolI
  -- the rows
  have hrowΓ : Real.sqrt (Real.sqrt (16 / ‖2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b‖ ^ 3 +
      32 * (mZero K K' β ν).2.2.2.1 / ‖2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b‖ ^ 4)) *
      Real.sqrt ((1 + 2 * Crho) * asmP K K' β ν (mZero K K' β ν) ξm) ≤
      Real.sqrt (Real.sqrt (128 / ρ ^ 3 + 512 / ρ ^ 4)) * Real.sqrt (1 + 2 * Crho) *
        Real.sqrt (asmP K K' β ν (mZero K K' β ν) ξm) /
        Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) := by
    have h1 := sqrt_sqrt_div_le ha (by positivity) (rowΓ_le ha hρ0 hzδ)
    rw [hsR]
    calc _ ≤ Real.sqrt (Real.sqrt (128 / ρ ^ 3 + 512 / ρ ^ 4)) /
          Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) *
          (Real.sqrt (1 + 2 * Crho) * Real.sqrt (asmP K K' β ν (mZero K K' β ν) ξm)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hrow𝒦 : Real.sqrt (Real.sqrt (4 * ((9 + 6 / (ρ / 2)) * ((C₁ + 12 * (1 + C₁)) /
        ‖2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b‖)) ^ 2 *
      (16 * (2 * (3 * (mZero K K' β ν).2.2.2.1 / 5) *
        (C₁ / ‖2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b‖) ^ 2 +
        2 * (130 * (1 + C₁) ^ 2 / ((mZero K K' β ν).2.2.2.1 +
          ‖2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b‖))) +
        (mZero K K' β ν).2.2.2.1 / 2 * ((9 + 6 / (ρ / 2)) * ((C₁ + 12 * (1 + C₁)) /
          ‖2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b‖)) ^ 2))) *
      Real.sqrt ((1 + 2 * Crho) * asmP K K' β ν (mZero K K' β ν) ξm) ≤
      Real.sqrt (Real.sqrt (4 * cN ^ 2 * (16 * cD + cN ^ 2 / 2))) * Real.sqrt (1 + 2 * Crho) *
        Real.sqrt (asmP K K' β ν (mZero K K' β ν) ξm) /
        Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) := by
    have h0 := row𝒦_le ha hρ0 hC₁0 hzδ
    rw [← hcN, ← hcD] at h0
    have h1 := sqrt_sqrt_div_le ha (by positivity) h0
    rw [hsR]
    calc _ ≤ Real.sqrt (Real.sqrt (4 * cN ^ 2 * (16 * cD + cN ^ 2 / 2))) /
          Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) *
          (Real.sqrt (1 + 2 * Crho) * Real.sqrt (asmP K K' β ν (mZero K K' β ν) ξm)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hKrΓ : Real.sqrt (Real.sqrt (128 / ρ ^ 3 + 512 / ρ ^ 4)) * Real.sqrt (1 + 2 * Crho) *
      Real.sqrt (asmP K K' β ν (mZero K K' β ν) ξm) /
      Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) ≤
      Kr * Real.sqrt (asmP K K' β ν (mZero K K' β ν) ξm) /
        Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) := by
    refine div_le_div_of_nonneg_right ?_ ha3s.le
    refine mul_le_mul_of_nonneg_right ?_ hsP
    rw [hKr]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have hKr𝒦 : Real.sqrt (Real.sqrt (4 * cN ^ 2 * (16 * cD + cN ^ 2 / 2))) *
      Real.sqrt (1 + 2 * Crho) * Real.sqrt (asmP K K' β ν (mZero K K' β ν) ξm) /
      Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) ≤
      Kr * Real.sqrt (asmP K K' β ν (mZero K K' β ν) ξm) /
        Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) := by
    refine div_le_div_of_nonneg_right ?_ ha3s.le
    refine mul_le_mul_of_nonneg_right ?_ hsP
    rw [hKr]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have hΓrow := hΓH.trans (hrowΓ.trans hKrΓ)
  have h𝒦row := h𝒦H.trans (hrow𝒦.trans hKr𝒦)
  -- the bracket column and the scalar norms
  have hKH' := hKH.trans (mul_le_mul_of_nonneg_left hcol1 (by positivity : (0 : ℝ) ≤ 9 + 6 / (ρ / 2)))
  rw [e6] at hKH'
  have hsum := fl_norms_le ha hρ0 hC₁0 hzδ hΦn hΓn h𝒦n
  rw [← hcN, ← hKn] at hsum
  have hn1 := norm_nonneg (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))
  have hn2 := norm_nonneg (Γ (2 * (mZero K K' β ν).2.2.2.1 * b))
  have hn3 := norm_nonneg ((Γ (2 * (mZero K K' β ν).2.2.2.1 * b)).comp
    (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))))
  have hAΦ : ‖Φ (2 * (mZero K K' β ν).2.2.2.1 * b)‖ ≤ Kn / (mZero K K' β ν).2.2.2.1 := by
    linarith
  have hAΓ : ‖Γ (2 * (mZero K K' β ν).2.2.2.1 * b)‖ ≤ Kn / (mZero K K' β ν).2.2.2.1 := by
    linarith
  have hAK : ‖(Γ (2 * (mZero K K' β ν).2.2.2.1 * b)).comp
      (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp
        (Φ (2 * (mZero K K' β ν).2.2.2.1 * b)))‖ ≤ Kn / (mZero K K' β ν).2.2.2.1 := by
    linarith
  -- the Schur inverse: off the frame discs, or inside one at distance `≥ ε/4` from its root
  have hKa : 0 ≤ Kci * (mZero K K' β ν).2.2.2.1 ^ 2 := by positivity
  have hdisc : ∀ p : ℂ, p = 1 ∨ p = 1 / 2 → b ∈ ball p (1 / 16) → ε / 2 ≤ ‖b - p‖ →
      IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ (2 * (mZero K K' β ν).2.2.2.1 * b))
        (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))) ∧
      ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ (2 * (mZero K K' β ν).2.2.2.1 * b))
        (Φ (2 * (mZero K K' β ν).2.2.2.1 * b)))‖ ≤
        Kci * (mZero K K' β ν).2.2.2.1 ^ 2 * (1 + 4 / ε) := by
    intro p hp hbp hbpε
    have hex : ∃ w, w ∈ ball p (1 / 16) ∧ ¬ IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME
        (Γ (2 * (mZero K K' β ν).2.2.2.1 * w)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * w))) := by
      rcases hp with rfl | rfl
      · obtain ⟨w, hw, -⟩ := hex1; exact ⟨w, hw⟩
      · obtain ⟨w, hw, -⟩ := hex2; exact ⟨w, hw⟩
    obtain ⟨w, hw, hwnu⟩ := hex
    have hwp : ‖w - p‖ ≤ ε / 4 := (hloc p hp w hw hwnu).trans hKμ
    have hbw := dist_root_ge hbpε hwp
    have hbw0 : b ≠ w := by
      intro h; rw [h, sub_self, norm_zero] at hbw; linarith
    obtain ⟨hu, hinvb⟩ := hin p hp w hw hwnu b hbp hbw0
    exact ⟨hu, le_of_dist_mul_le hεpos hbw (norm_nonneg _) hKa hinvb⟩
  have hSchur : IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ (2 * (mZero K K' β ν).2.2.2.1 * b))
        (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))) ∧
      ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ (2 * (mZero K K' β ν).2.2.2.1 * b))
        (Φ (2 * (mZero K K' β ν).2.2.2.1 * b)))‖ ≤
        Kci * (mZero K K' β ν).2.2.2.1 ^ 2 * (1 + 4 / ε) := by
    by_cases hbd : b ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16)
    · rcases hbd with h1 | h2
      · exact hdisc 1 (Or.inl rfl) h1 hb1
      · exact hdisc (1 / 2) (Or.inr rfl) h2 hb12
    · obtain ⟨hu, hinvb⟩ := hoff b hbΩ hbd
      have h4 : 0 ≤ 4 / ε := by positivity
      exact ⟨hu, hinvb.trans (le_mul_of_one_le_right hKa (by linarith))⟩
  -- the elimination
  obtain ⟨hzR, hRb⟩ := fl_res_point Pr ha hν1 hν2 hν0 HΓ HΦ HR (hΩΓ b hbΩ) (hΩΦ b hbΩ)
    hSchur.1 hSchur.2 hAΦ hAΓ hAK ⟨hcolI, hcol1⟩ ⟨hKI, hKH'⟩ ⟨hΓI, hΓrow⟩ ⟨h𝒦I, h𝒦row⟩
  refine ⟨hzR, hRb.trans ?_⟩
  rw [hKRd]
  exact fl_res_const_le ha1 hPs0 hKn0 hKc0 (by linarith) hKr0 hKci.le hεpos hρ0

end FLResFamily

section FLResCircles

variable {K K' : ℝ → ℝ → ℝ}

/-- The point `b = z/(2a)`: `z = 2ab`, `|b| = |z|/(2a)` and `|b - c| = |z - 2ac|/(2a)`. -/
lemma b_of_z {a : ℝ} (ha : 0 < a) (z : ℂ) :
    z = 2 * (a : ℂ) * (z / (2 * (a : ℂ))) ∧
      ∀ c : ℂ, ‖z / (2 * (a : ℂ)) - c‖ = ‖z - 2 * (a : ℂ) * c‖ / (2 * a) := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h2 : (2 * (a : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero ha'
  have hn : ‖(2 * (a : ℂ))‖ = 2 * a := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]; norm_num
  refine ⟨by field_simp, fun c => ?_⟩
  have e : z / (2 * (a : ℂ)) - c = (z - 2 * (a : ℂ) * c) / (2 * (a : ℂ)) := by field_simp
  rw [e, norm_div, hn]

/-- **The Riesz projection on a circle** of radius `r ≤ a` where `‖R‖ ≤ C`: `‖Π‖ ≤ aC`. -/
lemma rieszP_norm_le_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {R : ℂ → E →L[ℂ] E} {c : ℂ} {r a C : ℝ} (hr : 0 ≤ r) (hra : r ≤ a) (hC : 0 ≤ C)
    (hR : ∀ z ∈ sphere c r, ‖R z‖ ≤ C) : ‖rieszP R c r‖ ≤ a * C := by
  have h := riesz_projection_bound (f := fun z => (1 : ℂ) • R z) (c := c) hr
    (fun z hz => by rw [one_smul]; exact hR z hz)
  calc ‖rieszP R c r‖ = ‖(2 * (Real.pi : ℂ) * I)⁻¹ • ∮ z in C(c, r), (1 : ℂ) • R z‖ := rfl
    _ ≤ r * C := h
    _ ≤ a * C := mul_le_mul_of_nonneg_right hra hC

set_option maxHeartbeats 4000000 in
/-- **Theorem `fixedlowv4:resolvent` for the constructed family** (all assertions): for fixed
`ν ∈ [1/2, 1)`, `0 < ρ ≤ 1`, `B ≥ 3/2`, `0 < ε ≤ 1/2` and all large `β`:
* on the set `z = 2ab`, `b ∈ Ω(ρ, B)`, `|z/a - 1|, |z/a - 2| ≥ ε` (which contains
  `Re z ≥ -a/32`, `ρa ≤ |z| ≤ Ba`, `min(|z/a - 1|, |z/a - 2|) ≥ ε`), `z` is not an eigenvalue of
  `𝓛` and `‖(z - 𝓛)⁻¹‖ ≤ N(a) = K_Ra^{D_R}`;
* the central Riesz projection on every circle `|z| = ra`, `ρ/2 < r ≤ 1/32`, has norm
  `≤ K_Ra^{D_R + 1}`;
* the Riesz projections on the circles `|z - a| = δa` and `|z - 2a| = δa`, `ε ≤ δ ≤ 1/4`, have
  norm `≤ K_Ra^{D_R + 1}`. -/
theorem fixedlowv4_resolvent_family_full (hF : ColdFamily K K') {ν ρ B ε : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hB : 3 / 2 ≤ B)
    (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ KR DR : ℝ, 0 ≤ KR ∧ 0 ≤ DR ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith))) (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) R ∧
        (∀ b ∈ lowAnnulus ρ B, ε / 2 ≤ ‖b - 1 / 2‖ → ε / 2 ≤ ‖b - 1‖ →
          2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b ∈ nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
            (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith))) ∧
          ‖R (2 * (mZero K K' β ν).2.2.2.1 * b)‖ ≤ KR * (mZero K K' β ν).2.2.2.1 ^ DR) ∧
        (∀ r : ℝ, ρ / 2 < r → r ≤ 1 / 32 →
          sphere (0 : ℂ) (r * (mZero K K' β ν).2.2.2.1) ⊆ nonEig (coupledLin ha hν1 hν2.le
            P.Vm P.Bm (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith))) ∧
          ‖rieszP R 0 (r * (mZero K K' β ν).2.2.2.1)‖ ≤
            KR * (mZero K K' β ν).2.2.2.1 ^ (DR + 1)) ∧
        (∀ δ : ℝ, ε ≤ δ → δ ≤ 1 / 4 → ∀ p : ℂ, p = 1 ∨ p = 2 →
          sphere (p * (mZero K K' β ν).2.2.2.1) (δ * (mZero K K' β ν).2.2.2.1) ⊆
            nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
              (P.Rm (ν := ν) (by linarith))) ∧
          ‖rieszP R (p * (mZero K K' β ν).2.2.2.1) (δ * (mZero K K' β ν).2.2.2.1)‖ ≤
            KR * (mZero K K' β ν).2.2.2.1 ^ (DR + 1)) := by
  obtain ⟨KR, DR, hKR, hDR, β₀, hmain⟩ :=
    fixedlowv4_resolvent_annulus_family hF hν1 hν2 hρ0 hρ1 hB hε0
  refine ⟨KR, DR, hKR, hDR, β₀, fun β hβ => ?_⟩
  obtain ⟨ha, P, R, hPE, hPμ, hPF, HR, hpt⟩ := hmain β hβ
  refine ⟨ha, P, R, hPE, hPμ, hPF, HR, hpt, ?_, ?_⟩
  · -- the central circles
    intro r hr hr32
    have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hr
    have hon : ∀ z ∈ sphere (0 : ℂ) (r * (mZero K K' β ν).2.2.2.1),
        z ∈ nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith))) ∧
        ‖R z‖ ≤ KR * (mZero K K' β ν).2.2.2.1 ^ DR := by
      intro z hz
      have hzn : ‖z‖ = r * (mZero K K' β ν).2.2.2.1 := by simpa using hz
      obtain ⟨hzb, hdist⟩ := b_of_z ha z
      set b := z / (2 * ((mZero K K' β ν).2.2.2.1 : ℂ)) with hbd
      have hb0 : ‖b‖ = r / 2 := by
        have := hdist 0
        rw [sub_zero, mul_zero, sub_zero, hzn] at this
        rw [this, mul_div_mul_right _ _ ha.ne']
      have hre : -(1 / 32) < b.re := by
        have := (abs_le.mp (Complex.abs_re_le_norm b)).1
        rw [hb0] at this; linarith
      have hbΩ : b ∈ lowAnnulus ρ B := ⟨hre, by rw [hb0]; linarith, by rw [hb0]; linarith⟩
      have hb12 : ε / 2 ≤ ‖b - 1 / 2‖ := by
        have := norm_sub_norm_le (1 / 2 : ℂ) b
        rw [norm_sub_rev] at this
        have e : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [e, hb0] at this; linarith
      have hb1 : ε / 2 ≤ ‖b - 1‖ := by
        have := norm_sub_norm_le (1 : ℂ) b
        rw [norm_sub_rev] at this
        rw [norm_one, hb0] at this; linarith
      obtain ⟨h1, h2⟩ := hpt b hbΩ hb12 hb1
      rw [hzb]
      exact ⟨h1, h2⟩
    refine ⟨fun z hz => (hon z hz).1, ?_⟩
    have h := rieszP_norm_le_of (R := R) (c := 0) (a := (mZero K K' β ν).2.2.2.1)
      (by positivity) (by nlinarith) (by positivity) (fun z hz => (hon z hz).2)
    rw [Real.rpow_add_one ha.ne']
    calc _ ≤ (mZero K K' β ν).2.2.2.1 * (KR * (mZero K K' β ν).2.2.2.1 ^ DR) := h
      _ = _ := by ring
  · -- the frame circles about `a` and `2a`
    intro δ hδ hδ4 p hp
    have hδ0 : 0 < δ := lt_of_lt_of_le hε0 hδ
    have hon : ∀ z ∈ sphere (p * (mZero K K' β ν).2.2.2.1) (δ * (mZero K K' β ν).2.2.2.1),
        z ∈ nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith))) ∧
        ‖R z‖ ≤ KR * (mZero K K' β ν).2.2.2.1 ^ DR := by
      intro z hz
      have hzn : ‖z - p * (mZero K K' β ν).2.2.2.1‖ = δ * (mZero K K' β ν).2.2.2.1 := by
        simpa [dist_eq_norm] using hz
      obtain ⟨hzb, hdist⟩ := b_of_z ha z
      set b := z / (2 * ((mZero K K' β ν).2.2.2.1 : ℂ)) with hbd
      have hbp : ‖b - p / 2‖ = δ / 2 := by
        have := hdist (p / 2)
        have e : 2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * (p / 2) =
            p * (mZero K K' β ν).2.2.2.1 := by ring
        rw [e, hzn] at this
        rw [this, mul_div_mul_right _ _ ha.ne']
      -- the geometry around the center `p/2 ∈ {1/2, 1}`
      have hgeo : ∀ c : ℂ, ‖b - c‖ ≥ ‖p / 2 - c‖ - δ / 2 := by
        intro c
        have := norm_sub_le_norm_sub_add_norm_sub (p / 2) b c
        rw [norm_sub_rev (p / 2) b, hbp] at this
        linarith
      have hgeo' : ∀ c : ℂ, ‖b - c‖ ≤ ‖p / 2 - c‖ + δ / 2 := by
        intro c
        have := norm_sub_le_norm_sub_add_norm_sub b (p / 2) c
        rw [hbp] at this
        linarith
      have hre : -(1 / 32) < b.re := by
        have h1 := (abs_le.mp (Complex.abs_re_le_norm (b - p / 2))).1
        rw [hbp, Complex.sub_re] at h1
        have hp2 : (p / 2).re ≥ 1 / 2 := by
          rcases hp with rfl | rfl <;> norm_num
        linarith
      have hc12 : ε / 2 ≤ ‖b - 1 / 2‖ ∧ ε / 2 ≤ ‖b - 1‖ ∧ ρ / 4 < ‖b‖ ∧ ‖b‖ < B := by
        have g0 := hgeo 0
        have g0' := hgeo' 0
        have g1 := hgeo 1
        have g12 := hgeo (1 / 2)
        simp only [sub_zero] at g0 g0'
        rcases hp with rfl | rfl
        · have e1 : ‖(1 : ℂ) / 2‖ = 1 / 2 := by norm_num
          have e2 : ‖(1 : ℂ) / 2 - 1‖ = 1 / 2 := by norm_num
          rw [e1] at g0 g0'
          rw [e2] at g1
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · have e1 : ‖(2 : ℂ) / 2‖ = 1 := by norm_num
          have e2 : ‖(2 : ℂ) / 2 - 1 / 2‖ = 1 / 2 := by norm_num
          have e3 : (2 : ℂ) / 2 = 1 := by norm_num
          rw [e1] at g0 g0'
          rw [e2] at g12
          rw [e3] at hbp
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      obtain ⟨hb12, hb1, hbρ, hbB⟩ := hc12
      obtain ⟨h1, h2⟩ := hpt b ⟨hre, hbρ, hbB⟩ hb12 hb1
      rw [hzb]
      exact ⟨h1, h2⟩
    refine ⟨fun z hz => (hon z hz).1, ?_⟩
    have h := rieszP_norm_le_of (R := R) (c := p * (mZero K K' β ν).2.2.2.1)
      (a := (mZero K K' β ν).2.2.2.1) (by positivity) (by nlinarith) (by positivity)
      (fun z hz => (hon z hz).2)
    rw [Real.rpow_add_one ha.ne']
    calc _ ≤ (mZero K K' β ν).2.2.2.1 * (KR * (mZero K K' β ν).2.2.2.1 ^ DR) := h
      _ = _ := by ring

end FLResCircles

end ThermoBlowup
