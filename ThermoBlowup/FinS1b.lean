/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track S (Part S-a2): `Need.uc8_pairings_PF Φ.PF C` (N7)

Discharges `Dyn.VIIB.Need.uc8_pairings_PF Φ.PF C` for `Φ : FinalData ν wPin` and every `C : CutsData`:
- Aligns the weak row `S.psi .weak` and amplitude row `S.psi .amp` of `Φ.PF` with the actual
  weak/amplitude rows of `ActualW3.weakRowData_exists` / `UC8PairingsFamily.uc8_pairings_family`
  via `CentralCol.central_rows_family` and rank-one Riesz uniqueness.
- Bridges `(uc8:pairD)` at cut `cutPoint (-C.K) P` to `T9Bound` at `stripX Pd (-100 log Pd)`.
- Combines `(uc8:pairprofile)`, burning-source row bounds, and `X²` / `MemLp` profile bounds
  (`UC8ProfileLp.profile_fields_family`, `FinS1b0.canon_x2Norm_refFa_le_sqrtP`,
  `FinS1b0.canon_profW_sub_calW_bound`).
-/
import ThermoBlowup.FinalFamily
import ThermoBlowup.FinS1b0
import ThermoBlowup.UC8PairingsFamily
import ThermoBlowup.CentralPairs
import ThermoBlowup.DynVIIB2a

open Real Set Filter Topology MeasureTheory Metric
open scoped ComplexConjugate

namespace ThermoBlowup.Dyn.Final.S

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.PF ThermoBlowup.Modes ThermoBlowup.CentralCol

/-! ### Helper 1: Rank-one Riesz range dimension -/

/-- A rank-one Riesz projection `P U = ψ U • φ` with `ψ φ = 1` has one-dimensional range. -/
lemma finrank_range_rank_one_riesz {a : ℝ} (P : H2Space a →L[ℂ] H2Space a)
    (φ : H2Space a) (ψ : H2Space a →L[ℂ] ℂ)
    (hP : ∀ U, P U = ψ U • φ) (h1 : ψ φ = 1) :
    Module.finrank ℂ (LinearMap.range (P : H2Space a →ₗ[ℂ] H2Space a)) = 1 := by
  have hφ0 : φ ≠ 0 := by
    intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
  have hrange : LinearMap.range (P : H2Space a →ₗ[ℂ] H2Space a) = Submodule.span ℂ {φ} := by
    ext x
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨U, rfl⟩; exact ⟨ψ U, (hP U).symm⟩
    · rintro ⟨c, rfl⟩; refine ⟨c • φ, ?_⟩; rw [hP, map_smul, h1, smul_eq_mul, mul_one]
  rw [hrange, finrank_span_singleton hφ0]

/-! ### Helper 2: Sharp weak-row family retaining `|lamS| ≤ a / 32` -/

set_option maxHeartbeats 4000000 in
/-- `UC8WeakHyp.weak_row_family_hyp` retaining the eigenvalue bound `|lamS| ≤ a / 32`
needed to identify `lamS = Φ.lam .weak β` inside `Re z ≥ -a / 32`. -/
lemma weak_row_family_hyp_sharp {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : pocketN0 ≤ N₀) {Cq : ℝ} (hCq : 0 < Cq) :
    ∃ Kw : ℝ, 0 ≤ Kw ∧ ∃ Kb Kn : ℝ, ∃ kb kn : ℕ, ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero canonK canonK' β ν).2.2.2.1) (P : CoupledProfile) (lamS : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : H2Space (mZero canonK canonK' β ν).2.2.2.1 →L[ℂ] ℂ) (wu wv : ouDomain ha),
        WeakRowData canonK canonK' ν N₀ β hν1 hν2 ha P lamS φ ψ wu wv ∧
        ‖ψ‖ ≤ Kw * ((mZero canonK canonK' β ν).2.2.2.1 + 1) ^ 18 ∧ lamS < 0 ∧
        ∀ Pd : ℝ, DirectHyp (mZero canonK canonK' β ν).2.2.2.1 ν (famMu canonK canonK' ν β) Pd
            innerC0 Cq (profE canonK canonK' β ν (mZero canonK canonK' β ν))
            (fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
              asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0))
            (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
            (asmF' canonK canonK' β ν (mZero canonK canonK' β ν)) →
        |lamS| ≤ (mZero canonK canonK' β ν).2.2.2.1 / 32 ∧
        IntegrableOn (fun x => gw (mZero canonK canonK' β ν).2.2.2.1 x * P.E x *
          (-(ouRep ha (wu : HSpace (mZero canonK canonK' β ν).2.2.2.1) x).re +
            ν⁻¹ * (ouRep ha (wv : HSpace (mZero canonK canonK' β ν).2.2.2.1) x).re) ^ 2)
          (Ioi 0) ∧
        ∫ x in Ioi 0, gw (mZero canonK canonK' β ν).2.2.2.1 x * P.E x *
          (-(ouRep ha (wu : HSpace (mZero canonK canonK' β ν).2.2.2.1) x).re +
            ν⁻¹ * (ouRep ha (wv : HSpace (mZero canonK canonK' β ν).2.2.2.1) x).re) ^ 2 ≤
          Kb * ((mZero canonK canonK' β ν).2.2.2.1 + 1) ^ kb /
            Pstar (mZero canonK canonK' β ν).2.2.2.1 ^ 2 ∧
        (∀ x ∈ Icc 0 (stripX Pd (-(100 * log Pd))),
          |(ouRep ha (wv : HSpace (mZero canonK canonK' β ν).2.2.2.1) x).re| ≤
            Kn * ((mZero canonK canonK' β ν).2.2.2.1 + 1) ^ kn ∧
          |(ouRep ha (wu : HSpace (mZero canonK canonK' β ν).2.2.2.1) x).re| ≤
            Kn * ((mZero canonK canonK' β ν).2.2.2.1 + 1) ^ kn *
              (gw ((mZero canonK canonK' β ν).2.2.2.1 * (ν⁻¹ - 1)) x +
                1 / (Pd * gw (mZero canonK canonK' β ν).2.2.2.1 x))) ∧
        (∀ x ∈ Icc (stripX Pd (-(100 * log Pd))) (stripX Pd (100 * log Pd)),
          |(ouRep ha (wu : HSpace (mZero canonK canonK' β ν).2.2.2.1) x).re| +
            |(ouRep ha (wv : HSpace (mZero canonK canonK' β ν).2.2.2.1) x).re| ≤
            Kn * ((mZero canonK canonK' β ν).2.2.2.1 + 1) ^ kn ∧
          |-(ouRep ha (wu : HSpace (mZero canonK canonK' β ν).2.2.2.1) x).re +
            ν⁻¹ * (ouRep ha (wv : HSpace (mZero canonK canonK' β ν).2.2.2.1) x).re| ≤
            Kn * ((mZero canonK canonK' β ν).2.2.2.1 + 1) ^ kn / Pd) ∧
        (∀ x ≥ stripX Pd (100 * log Pd),
          |(ouRep ha (wv : HSpace (mZero canonK canonK' β ν).2.2.2.1) x).re| ≤
            Kn * ((mZero canonK canonK' β ν).2.2.2.1 + 1) ^ kn * (1 + x) ∧
          |(ouRep ha (wu : HSpace (mZero canonK canonK' β ν).2.2.2.1) x).re| ≤
            Kn * ((mZero canonK canonK' β ν).2.2.2.1 + 1) ^ kn * (1 + x) ^ 5) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have h1ν : 0 < 1 - ν := by linarith
  obtain ⟨Kw, hKw0, βW, hW⟩ := weakRowData_exists canonColdFamily hν1 hν2 hN₀
  obtain ⟨βG, hG⟩ := weakRowGrowth_of_data canonColdFamily (N₀ := N₀) hν1 hν2
  obtain ⟨Ksv, hKsv0, hKsv⟩ := strip_variation (ηh := 20) (by norm_num)
  obtain ⟨βE, hβE⟩ := scale_error_eventually (δ := 1 / 2) (by norm_num)
  set KS : ℝ := 720 / (1 - ν) with hKSdef
  have hKS0 : 0 ≤ KS := by positivity
  obtain ⟨a₀, ha₀⟩ := Filter.eventually_atTop.1
    (((eventually_poly_le_exp (10 ^ 40 * (1 + 0) * (1 + Cq)) (1 / 3) 30 (by norm_num)).and
      (eventually_poly_le_exp (clDbig Ksv Cq) (1 / 3) 12 (by norm_num))).and
      (eventually_poly_le_exp (2 * (1 + KS)) (1 / 3) 6 (by norm_num)))
  obtain ⟨βA, hAβ⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop canonColdFamily ⟨hν1, hν2.le⟩).eventually_ge_atTop
      (max a₀ (2 + 400 / (ν⁻¹ - 1))))
  refine ⟨Kw, hKw0, 230400 * (10 ^ 78 * (1 + clM10) * (1 + clM4) ^ 2 * (1 + KS) ^ 2) *
    (10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) ^ 17,
    10 ^ 36 * (1 + clM4) * (1 + KS) ^ 2 *
      (10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) ^ 8,
    1106, 520, max (max βW (max βG βE)) βA, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβW, hβG, hβE'⟩, hβA⟩ := hβ
  obtain ⟨ha, P, lamS, φ, ψ, wu, wv, Ps, D, hψ, hlamS0, hPs0, hratio, hlamS⟩ := hW β hβW
  refine ⟨ha, P, lamS, φ, ψ, wu, wv, D, hψ, hlamS0, fun Pd H => ?_⟩
  have G := hG β hβG ha P lamS φ ψ wu wv D
  have hAa : max a₀ (2 + 400 / (ν⁻¹ - 1)) ≤ (mZero canonK canonK' β ν).2.2.2.1 := hAβ β hβA
  have ha₀a : a₀ ≤ (mZero canonK canonK' β ν).2.2.2.1 := le_trans (le_max_left _ _) hAa
  have haν : 2 + 400 / (ν⁻¹ - 1) ≤ (mZero canonK canonK' β ν).2.2.2.1 := le_trans (le_max_right _ _) hAa
  obtain ⟨⟨e1, e2⟩, e3⟩ := ha₀ _ ha₀a
  obtain ⟨hPbig, hPD⟩ := fin_thresholds H.hPa.1 e1 e2
  have hPd0 : 0 < Pd := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have hPS2 : 2 * (1 + KS) * ((mZero canonK canonK' β ν).2.2.2.1 + 1) ^ 6 ≤ Pd := by
    have e : 1 / 3 * (mZero canonK canonK' β ν).2.2.2.1 = (mZero canonK canonK' β ν).2.2.2.1 / 3 := by ring
    rw [e] at e3; exact e3.trans H.hPa.1
  have hPS : (1 + KS) * ((mZero canonK canonK' β ν).2.2.2.1 + 1) ^ 6 ≤ Pd := by
    have : 0 ≤ (1 + KS) * ((mZero canonK canonK' β ν).2.2.2.1 + 1) ^ 6 := by
      have : 0 < (mZero canonK canonK' β ν).2.2.2.1 + 1 := by linarith
      positivity
    linarith
  have ha1 : 1 ≤ (mZero canonK canonK' β ν).2.2.2.1 := by linarith [H.ha]
  have hlS : |lamS| ≤ KS * ((mZero canonK canonK' β ν).2.2.2.1 + 1) ^ 6 / Pd := by
    have hPst : exp ((mZero canonK canonK' β ν).2.2.2.1 / 2) ≤
        Pstar (mZero canonK canonK' β ν).2.2.2.1 := by
      have h1 := (Pstar_bounds ha1).1
      have hsa : 1 ≤ √(mZero canonK canonK' β ν).2.2.2.1 := by
        rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
      have := mul_le_mul_of_nonneg_right hsa (exp_pos ((mZero canonK canonK' β ν).2.2.2.1 / 2)).le
      linarith
    exact weak_lam_bound ha1 hν2 hPs0 (hratio.trans (hβE β hβE')) hPst hPd0 H.hm1.2 hlamS
  have hlS32 : |lamS| ≤ (mZero canonK canonK' β ν).2.2.2.1 / 32 := by
    have hle1 : KS * ((mZero canonK canonK' β ν).2.2.2.1 + 1) ^ 6 / Pd ≤ 1 := by
      rw [div_le_one hPd0]
      have hpos : 0 ≤ ((mZero canonK canonK' β ν).2.2.2.1 + 1) ^ 6 := by positivity
      nlinarith only [hPS, hpos]
    linarith only [hlS, hle1, H.ha]
  have hA0 : 0 ≤ (mZero canonK canonK' β ν).2.2.2.1 + 1 := (add_pos ha one_pos).le
  have hψ19 : ‖ψ‖ ≤ Kw * ((mZero canonK canonK' β ν).2.2.2.1 + 1) ^ 19 :=
    hψ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) hKw0)
  have FH : FinHyp (mZero canonK canonK' β ν).2.2.2.1 ν (famMu canonK canonK' ν β) Pd Cq Ksv 0 Kw 0 ‖ψ‖ :=
    { ha := H.ha, hν1 := hν1, hν2 := hν2, hPa := H.hPa, hm1 := H.hm1, hμ := H.hμ,
      hCq := hCq.le, hK := hKsv0, hKA := le_rfl, hKN := hKw0,
      hlam := by simp, hNp0 := norm_nonneg _, hNp := hψ19, hPbig := hPbig, hPD := hPD }
  have R : RowODE (mZero canonK canonK' β ν).2.2.2.1 ν lamS (famMu canonK canonK' ν β)
      (profE canonK canonK' β ν (mZero canonK canonK' β ν))
      (fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
        asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0))
      (fun x => (ouRep ha (wu : HSpace (mZero canonK canonK' β ν).2.2.2.1) x).re)
      (fun x => (ouRepD ha wu x).re)
      (fun x => (ouRep ha (wv : HSpace (mZero canonK canonK' β ν).2.2.2.1) x).re)
      (fun x => (ouRepD ha wv x).re) := by
    have R0 := weakRowODE_of_data D
    have hPF' : P.F = fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
        asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0) := funext D.hPF
    rw [D.hPE, D.hPμ, hPF'] at R0; exact R0
  obtain ⟨hIu, hu⟩ := re_sq_integral_le ha wu
  obtain ⟨hIv, hv⟩ := re_sq_integral_le ha wv
  obtain ⟨hnu, hnv⟩ := density_norm_le ψ _ _ D.hrep
  have hu2 := hu.trans (pow_le_pow_left₀ (norm_nonneg _) hnu 2)
  have hv2 := hv.trans (pow_le_pow_left₀ (norm_nonneg _) hnv 2)
  obtain ⟨hint, hb⟩ := weak_burning_core R H G FH hIu hu2 hIv hv2 hKsv haν hKS0 hPS hlS
  obtain ⟨hcold, hstrip, hhot⟩ :=
    weak_row_pointwise_core R H G FH hIu hu2 hIv hv2 hKsv haν hKS0 hPS2 hlS
  have hNW : clNW (mZero canonK canonK' β ν).2.2.2.1 Cq Ksv Kw KS =
      10 ^ 36 * (1 + clM4) * (1 + KS) ^ 2 *
        (10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) ^ 8 *
          ((mZero canonK canonK' β ν).2.2.2.1 + 1) ^ 520 := by
    unfold clNW; rw [finR_zero_eq]; exact clNW_aux _ _ _
  rw [hNW] at hcold hstrip hhot
  rw [D.hPE]
  refine ⟨hlS32, hint, hb.trans ?_, hcold, hstrip, hhot⟩
  have hPP := Pstar_sq_le ha1 H.hm1.1
  have hPst0 : 0 < Pstar (mZero canonK canonK' β ν).2.2.2.1 :=
    lt_of_lt_of_le (mul_pos (Real.sqrt_pos.2 ha) (exp_pos _)) (Pstar_bounds ha1).1
  have hT0 : 0 ≤ 10 ^ 78 * (1 + clM10) * (1 + clM4) ^ 2 * (1 + KS) ^ 2 := by
    have := clM10_nonneg; have := clM4_nonneg; positivity
  have hc0 : 0 ≤ 10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv)) := by
    have := hCq.le; positivity
  have hR : finR (mZero canonK canonK' β ν).2.2.2.1 Cq Ksv 0 Kw ^ 17 =
      (10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) ^ 17 *
        ((mZero canonK canonK' β ν).2.2.2.1 + 1) ^ 1105 := by
    rw [finR_zero_eq]; exact pow17_aux _ _
  rw [hR, pow1106_aux]
  exact weak_final_aux (T := 10 ^ 78 * (1 + clM10) * (1 + clM4) ^ 2 * (1 + KS) ^ 2)
    (c := 10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) hT0 hc0
    (pow_nonneg hA0 _) hPd0 hPst0 (le_add_of_nonneg_right zero_le_one) hPP

/-! ### Helper 3: `MemLp` and `T9Bound` bridge for `(uc8:pairD)` -/

/-- Any measurable `(gu, gv)` satisfying the hypotheses of `(uc8:pairD)` belongs to `L²(ouMeasure a)`. -/
lemma memLp_of_pairD {a ν μ P G xc : ℝ} (ha : 1 ≤ a) (hν0 : 0 < ν)
    (hG : 0 ≤ G) (hμ : 0 ≤ μ) (hP : 0 < P) (_hxc0 : 0 ≤ xc) (hxc1 : xc ≤ 1)
    {gu gv : ℝ → ℝ} (hgu : Measurable gu) (hgv : Measurable gv)
    (hcold : ∀ x ∈ Icc 0 xc, |gu x| ≤ G * μ * P / gwNu a ν x ∧ |gv x| ≤ G * (1 + x ^ 2 / gw a x))
    (hext : ∀ x ≥ xc, |gu x| + |gv x| ≤ G * P * (1 + x) ^ 4) :
    MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure a) ∧ MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure a) := by
  have hM8 := integrableOn_one_add_pow_gw1 8
  have hgw_mono : ∀ x : ℝ, gw a x ≤ gw 1 x := fun x => by
    unfold gw; exact Real.exp_le_exp.mpr (by nlinarith [ha, sq_nonneg x])
  have hgw_le1 : ∀ x : ℝ, gw a x ≤ 1 := fun x =>
    Real.exp_le_one_iff.mpr (by nlinarith [ha, sq_nonneg x])
  have hgwNu1 : 0 < gwNu a ν 1 := by unfold gwNu; exact Real.exp_pos _
  have hgwA1 : 0 < gw a 1 := gw_pos a 1
  have hgw11 : 0 < gw 1 1 := gw_pos 1 1
  constructor
  · apply memLp_complex
    refine memLp_of_sq_integrableOn hgu.aestronglyMeasurable ?_
    set Cu := max ((G * μ * P / gwNu a ν 1) ^ 2 / gw 1 1) ((G * P) ^ 2)
    refine (hM8.const_mul Cu).mono' ((hgu.pow_const 2).mul (continuous_gw a).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
    by_cases hle : x ≤ xc
    · have hx1 : x ≤ 1 := hle.trans hxc1
      have hbd := (hcold x ⟨hx0.le, hle⟩).1
      have hgwNu_ge : gwNu a ν 1 ≤ gwNu a ν x := by
        unfold gwNu; exact Real.exp_le_exp.mpr (by
          have h1 : x ^ 2 ≤ 1 := by nlinarith only [hx0, hx1]
          have h2 : 0 < a / ν := by positivity
          nlinarith only [h1, h2])
      have hgu_le : |gu x| ≤ G * μ * P / gwNu a ν 1 :=
        hbd.trans (div_le_div_of_nonneg_left (by positivity) hgwNu1 hgwNu_ge)
      have hsq : gu x ^ 2 ≤ (G * μ * P / gwNu a ν 1) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hgu_le 2
      have hgw1_ge : gw 1 1 ≤ gw 1 x := by
        unfold gw; exact Real.exp_le_exp.mpr (by nlinarith only [hx0, hx1])
      have h1x8 : 1 ≤ (1 + x) ^ 8 := one_le_pow₀ (by linarith only [hx0])
      calc gu x ^ 2 * gw a x ≤ (G * μ * P / gwNu a ν 1) ^ 2 * 1 :=
            mul_le_mul hsq (hgw_le1 x) (gw_pos a x).le (sq_nonneg _)
        _ = ((G * μ * P / gwNu a ν 1) ^ 2 / gw 1 1) * (1 * gw 1 1) := by field_simp [hgw11.ne']
        _ ≤ Cu * ((1 + x) ^ 8 * gw 1 x) :=
            mul_le_mul (le_max_left _ _) (mul_le_mul h1x8 hgw1_ge hgw11.le (by positivity))
              (by positivity) (le_trans (by positivity) (le_max_left _ _))
    · push Not at hle
      have hbd : |gu x| ≤ G * P * (1 + x) ^ 4 := by
        linarith only [(hext x hle.le), abs_nonneg (gv x)]
      have hsq : gu x ^ 2 ≤ (G * P) ^ 2 * (1 + x) ^ 8 := by
        rw [← sq_abs]
        have h := pow_le_pow_left₀ (abs_nonneg _) hbd 2
        refine h.trans_eq ?_; ring
      calc gu x ^ 2 * gw a x ≤ ((G * P) ^ 2 * (1 + x) ^ 8) * gw 1 x :=
            mul_le_mul hsq (hgw_mono x) (gw_pos a x).le (by positivity)
        _ = (G * P) ^ 2 * ((1 + x) ^ 8 * gw 1 x) := by ring
        _ ≤ Cu * ((1 + x) ^ 8 * gw 1 x) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (by positivity) (gw_pos 1 x).le)
  · apply memLp_complex
    refine memLp_of_sq_integrableOn hgv.aestronglyMeasurable ?_
    set Cv := max ((G * (1 + 1 / gw a 1)) ^ 2 / gw 1 1) ((G * P) ^ 2)
    refine (hM8.const_mul Cv).mono' ((hgv.pow_const 2).mul (continuous_gw a).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
    by_cases hle : x ≤ xc
    · have hx1 : x ≤ 1 := hle.trans hxc1
      have hbd := (hcold x ⟨hx0.le, hle⟩).2
      have hgwA_ge : gw a 1 ≤ gw a x := by
        have hx2 : x ^ 2 ≤ 1 := by nlinarith only [hx0, hx1]
        unfold gw; exact Real.exp_le_exp.mpr (by nlinarith only [ha, hx2])
      have hx2_le : x ^ 2 ≤ 1 := by nlinarith only [hx0, hx1]
      have hgv_le : |gv x| ≤ G * (1 + 1 / gw a 1) := by
        refine hbd.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hG)
        calc x ^ 2 / gw a x ≤ 1 / gw a x := div_le_div_of_nonneg_right hx2_le (gw_pos a x).le
          _ ≤ 1 / gw a 1 := one_div_le_one_div_of_le hgwA1 hgwA_ge
      have hsq : gv x ^ 2 ≤ (G * (1 + 1 / gw a 1)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hgv_le 2
      have hgw1_ge : gw 1 1 ≤ gw 1 x := by
        unfold gw; exact Real.exp_le_exp.mpr (by nlinarith only [hx0, hx1])
      have h1x8 : 1 ≤ (1 + x) ^ 8 := one_le_pow₀ (by linarith only [hx0])
      calc gv x ^ 2 * gw a x ≤ (G * (1 + 1 / gw a 1)) ^ 2 * 1 :=
            mul_le_mul hsq (hgw_le1 x) (gw_pos a x).le (sq_nonneg _)
        _ = ((G * (1 + 1 / gw a 1)) ^ 2 / gw 1 1) * (1 * gw 1 1) := by field_simp [hgw11.ne']
        _ ≤ Cv * ((1 + x) ^ 8 * gw 1 x) :=
            mul_le_mul (le_max_left _ _) (mul_le_mul h1x8 hgw1_ge hgw11.le (by positivity))
              (by positivity) (le_trans (by positivity) (le_max_left _ _))
    · push Not at hle
      have hbd : |gv x| ≤ G * P * (1 + x) ^ 4 := by
        linarith only [(hext x hle.le), abs_nonneg (gu x)]
      have hsq : gv x ^ 2 ≤ (G * P) ^ 2 * (1 + x) ^ 8 := by
        rw [← sq_abs]
        have h := pow_le_pow_left₀ (abs_nonneg _) hbd 2
        refine h.trans_eq ?_; ring
      calc gv x ^ 2 * gw a x ≤ ((G * P) ^ 2 * (1 + x) ^ 8) * gw 1 x :=
            mul_le_mul hsq (hgw_mono x) (gw_pos a x).le (by positivity)
        _ = (G * P) ^ 2 * ((1 + x) ^ 8 * gw 1 x) := by ring
        _ ≤ Cv * ((1 + x) ^ 8 * gw 1 x) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (by positivity) (gw_pos 1 x).le)

/-- Bridge from `(uc8:pairD)` hypotheses at cut `cutPoint (-K) P` (`K ≥ 1000`) to `T9Bound` at
`stripX Pd (-100 log Pd)` with scale factor `10^13 * a^4`. -/
lemma t9Bound_of_pairD {a ν μ P Pd K Cq G : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHyp a ν μ Pd innerC0 Cq E F f f')
    (ha50 : 50000 ≤ a) (hP8 : (10 : ℝ) ^ 8 ≤ P) (hK : 1000 ≤ K)
    (hPd_lo : P / 2 ≤ Pd) (hPd_hi : Pd ≤ 2 * P)
    (hlogP_ge : 10 ≤ Real.log P)
    (hsmall : a * (K * Real.log P + innerC0) / P ≤ 1 / 2)
    (hG : 0 ≤ G) {gu gv : ℝ → ℝ}
    (hcold : ∀ x ∈ Icc 0 (cutPoint (-K) P),
      |gu x| ≤ G * μ * P / gwNu a ν x ∧ |gv x| ≤ G * (1 + x ^ 2 / gw a x))
    (hext : ∀ x ≥ cutPoint (-K) P, |gu x| + |gv x| ≤ G * P * (1 + x) ^ 4) :
    T9Bound a ν μ Pd (10 ^ 13 * a ^ 4 * G) (fun x => (gu x : ℂ)) (fun x => (gv x : ℂ)) := by
  set xc := cutPoint (-K) P
  set Xd := stripX Pd (-(100 * Real.log Pd))
  have ha0 : 0 < a := by linarith only [ha50]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hP0 : 0 < P := by linarith only [hP8]
  have hPd0 : 0 < Pd := by linarith only [hPd_lo, hP8]
  have hν0 : 0 < ν := by linarith only [H.hν1]
  have hL2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith only [H.hν1]
  have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
  have hci := innerC0_bounds
  have hNt_ge2 : (2 : ℝ) ≤ 10 ^ 13 * a ^ 4 := by
    have : (1 : ℝ) ≤ a ^ 4 := one_le_pow₀ ha1; nlinarith only [this]
  obtain ⟨hXd0, hXd1, hPd_gw, hgwNu_Xd, _⟩ := cut_weights H
  have hxc_ge_half : 1 / 2 ≤ xc := by
    have h1 : (K * Real.log P + innerC0) / P ≤ 1 / 2 := by
      have : 1 * ((K * Real.log P + innerC0) / P) ≤ a * (K * Real.log P + innerC0) / P := by
        rw [one_mul, mul_div_assoc]
        exact le_mul_of_one_le_left (div_nonneg (by nlinarith only [hK, hlogP_ge, hci.1]) hP0.le) ha1
      linarith only [this, hsmall]
    have heq : xc = 1 - (K * Real.log P + innerC0) / P := by unfold xc cutPoint; ring
    linarith only [heq, h1]
  have hxc_le_Xd : xc ≤ Xd := by
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlogPd : Real.log Pd ≤ Real.log P + 1 := by
      calc Real.log Pd ≤ Real.log (2 * P) := Real.log_le_log hPd0 hPd_hi
        _ = Real.log 2 + Real.log P := Real.log_mul two_ne_zero hP0.ne'
        _ ≤ Real.log P + 1 := by linarith only [hlog2]
    have hnum : 100 * Real.log Pd + innerC0 ≤ 200 * Real.log P := by
      linarith only [hlogPd, hci.2, hlogP_ge]
    have hdiv : (100 * Real.log Pd + innerC0) / Pd ≤ (K * Real.log P + innerC0) / P := by
      calc (100 * Real.log Pd + innerC0) / Pd
          ≤ (200 * Real.log P) / (P / 2) :=
            div_le_div₀ (by linarith only [hlogP_ge]) hnum (by positivity) hPd_lo
        _ = (400 * Real.log P) / P := by field_simp [hP0.ne']; ring
        _ ≤ (K * Real.log P + innerC0) / P :=
            div_le_div_of_nonneg_right (by nlinarith only [hK, hlogP_ge, hci.1]) hP0.le
    have hxc_eq : xc = 1 - (K * Real.log P + innerC0) / P := by unfold xc cutPoint; ring
    have hXd_eq : Xd = 1 - (100 * Real.log Pd + innerC0) / Pd := by unfold Xd stripX; ring
    linarith only [hxc_eq, hXd_eq, hdiv]
  have he1_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  constructor
  · intro x hx
    simp only [Complex.norm_real, Real.norm_eq_abs]
    by_cases hle : x ≤ xc
    · obtain ⟨h1, h2⟩ := hcold x ⟨hx.1, hle⟩
      have hgw_eq : gwNu a ν x = gw (a / ν) x := rfl
      rw [hgw_eq] at h1
      constructor
      · calc |gu x| ≤ G * μ * P / gw (a / ν) x := h1
          _ ≤ (10 ^ 13 * a ^ 4 * G) * (μ * Pd) / gw (a / ν) x := by
              refine div_le_div_of_nonneg_right ?_ (gw_pos _ _).le
              have hP2 : P ≤ 2 * Pd := by linarith only [hPd_lo]
              have hmul : 2 * (G * μ * Pd) ≤ 10 ^ 13 * a ^ 4 * (G * μ * Pd) :=
                mul_le_mul_of_nonneg_right hNt_ge2 (by positivity)
              have h1' : G * μ * P ≤ G * μ * (2 * Pd) :=
                mul_le_mul_of_nonneg_left hP2 (mul_nonneg hG hμ0)
              linarith only [h1', hmul]
      · calc |gv x| ≤ G * (1 + x ^ 2 / gw a x) := h2
          _ ≤ (10 ^ 13 * a ^ 4 * G) * (1 + x ^ 2 / gw a x) := by
              refine mul_le_mul_of_nonneg_right ?_ (add_nonneg zero_le_one (div_nonneg (sq_nonneg x) (gw_pos a x).le))
              nlinarith only [hNt_ge2, hG]
    · push Not at hle
      have hx_le1 : x ≤ 1 := hx.2.trans hXd1
      have hx_half : 1 / 2 ≤ x := hxc_ge_half.trans hle.le
      have hsum : |gu x| + |gv x| ≤ 32 * G * Pd := by
        have h1 := hext x hle.le
        have h1x4 : (1 + x) ^ 4 ≤ 16 := by
          have : 1 + x ≤ 2 := by linarith only [hx_le1]
          calc (1 + x) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by linarith only [hx.1]) this 4
            _ = 16 := by norm_num
        have h2 : G * P * (1 + x) ^ 4 ≤ 16 * G * P := by
          have := mul_le_mul_of_nonneg_left h1x4 (mul_nonneg hG hP0.le); linarith only [this]
        have hP2 : P ≤ 2 * Pd := by linarith only [hPd_lo]
        nlinarith only [h1, h2, hP2, hG]
      have h1mx : 1 - x ≤ (K * Real.log P + innerC0) / P := by
        have heq : xc = 1 - (K * Real.log P + innerC0) / P := by unfold xc cutPoint; ring
        linarith only [hle, heq]
      have ha1mx : a * (1 - x) ≤ 1 / 2 := by
        calc a * (1 - x) ≤ a * ((K * Real.log P + innerC0) / P) := mul_le_mul_of_nonneg_left h1mx ha0.le
          _ = a * (K * Real.log P + innerC0) / P := by ring
          _ ≤ 1 / 2 := hsmall
      have h1mx2 : 1 - x ^ 2 ≤ 2 * (1 - x) := by
        have : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
        nlinarith only [this, hx_le1]
      constructor
      · have hgwNu_x : gw (a / ν) x ≤ 3 * gw (a / ν) Xd := by
          have h1 : gw (a / ν) x ≤ Real.exp 1 * gw (a / ν) 1 := by
            unfold gw; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
            have hnu1 : a / ν * (1 - x ^ 2) / 2 ≤ 1 := by
              have hA : a / ν * (1 - x) ≤ 1 := by
                have : a / ν * (1 - x) = (1 / ν) * (a * (1 - x)) := by ring
                rw [this]
                have := mul_le_mul hL2 ha1mx (mul_nonneg ha0.le (sub_nonneg.mpr hx_le1)) (by norm_num)
                linarith only [this]
              have hB : a / ν * (1 - x ^ 2) ≤ a / ν * (2 * (1 - x)) :=
                mul_le_mul_of_nonneg_left h1mx2 (by positivity)
              linarith only [hA, hB]
            linarith only [hnu1]
          have h2 : gw (a / ν) 1 ≤ gw (a / ν) Xd := gw_anti_x (by positivity) hXd0.le hXd1
          exact h1.trans (mul_le_mul he1_le3 h2 (gw_pos _ _).le (by norm_num))
        have hgu_le : |gu x| ≤ 32 * G * Pd := by linarith only [hsum, abs_nonneg (gv x)]
        rw [le_div_iff₀ (gw_pos (a / ν) x)]
        have hgw_bound : gw (a / ν) x ≤ 3 * (8 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * μ) :=
          hgwNu_x.trans (mul_le_mul_of_nonneg_left hgwNu_Xd (by norm_num))
        calc |gu x| * gw (a / ν) x
            ≤ (32 * G * Pd) * (3 * (8 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * μ)) :=
              mul_le_mul hgu_le hgw_bound (gw_pos _ _).le (by positivity)
          _ = 110592 * 10 ^ 7 * a ^ 4 * (G * (μ * Pd)) := by ring
          _ ≤ 10 ^ 13 * a ^ 4 * (G * (μ * Pd)) := by
              have hnn : 0 ≤ a ^ 4 * (G * (μ * Pd)) := by positivity
              nlinarith only [hnn]
          _ = 10 ^ 13 * a ^ 4 * G * (μ * Pd) := by ring
      · have hgwA_x : gw a x ≤ 3 * gw a Xd := by
          have h1 : gw a x ≤ Real.exp 1 * gw a 1 := by
            unfold gw; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
            have hA : a * (1 - x ^ 2) / 2 ≤ 1 := by
              have hB : a * (1 - x ^ 2) ≤ a * (2 * (1 - x)) :=
                mul_le_mul_of_nonneg_left h1mx2 ha0.le
              linarith only [hB, ha1mx]
            linarith only [hA]
          have h2 : gw a 1 ≤ gw a Xd := gw_anti_x ha0.le hXd0.le hXd1
          exact h1.trans (mul_le_mul he1_le3 h2 (gw_pos _ _).le (by norm_num))
        have hgv_le : |gv x| ≤ 32 * G * Pd := by linarith only [hsum, abs_nonneg (gu x)]
        have hPd_le : Pd ≤ 4320 * a ^ 2 * (x ^ 2 / gw a x) := by
          have h1 : Pd * gw a x ≤ 1080 * a ^ 2 := by
            calc Pd * gw a x ≤ Pd * (3 * gw a Xd) := mul_le_mul_of_nonneg_left hgwA_x hPd0.le
              _ = 3 * (Pd * gw a Xd) := by ring
              _ ≤ 3 * (360 * a ^ 2) := by linarith only [hPd_gw]
              _ = 1080 * a ^ 2 := by ring
          have hx2 : (1 / 4 : ℝ) ≤ x ^ 2 := by nlinarith only [hx_half]
          have h2 : Pd ≤ 1080 * a ^ 2 / gw a x := (le_div_iff₀ (gw_pos a x)).mpr h1
          have h3 : 1080 * a ^ 2 / gw a x ≤ 4320 * a ^ 2 * (x ^ 2 / gw a x) := by
            rw [mul_div_assoc']; refine div_le_div_of_nonneg_right ?_ (gw_pos a x).le
            have : 0 ≤ a ^ 2 := sq_nonneg a
            nlinarith only [hx2, this]
          exact h2.trans h3
        have h1_le : 138240 * a ^ 2 ≤ 10 ^ 13 * a ^ 4 := by
          have : a ^ 2 ≤ a ^ 4 := pow_le_pow_right₀ ha1 (by norm_num)
          have hnn : 0 ≤ a ^ 2 := sq_nonneg a
          nlinarith only [this, hnn]
        calc |gv x| ≤ 32 * G * Pd := hgv_le
          _ ≤ 32 * G * (4320 * a ^ 2 * (x ^ 2 / gw a x)) :=
              mul_le_mul_of_nonneg_left hPd_le (by positivity)
          _ = 138240 * a ^ 2 * G * (x ^ 2 / gw a x) := by ring
          _ ≤ 10 ^ 13 * a ^ 4 * G * (1 + x ^ 2 / gw a x) := by
              have hq : 0 ≤ x ^ 2 / gw a x := div_nonneg (sq_nonneg x) (gw_pos a x).le
              have h1 : 138240 * a ^ 2 * G * (x ^ 2 / gw a x) ≤
                  10 ^ 13 * a ^ 4 * G * (x ^ 2 / gw a x) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1_le hG) hq
              have h2 : 0 ≤ 10 ^ 13 * a ^ 4 * G := by positivity
              nlinarith only [h1, h2]
  · intro x hx
    simp only [Complex.norm_real, Real.norm_eq_abs]
    have hsum := hext x (hxc_le_Xd.trans hx.le)
    have hP2 : P ≤ 2 * Pd := by linarith only [hPd_lo]
    have h1x : 0 ≤ (1 + x) ^ 4 := pow_nonneg (by linarith only [hXd0, hx]) 4
    have hbd : G * P * (1 + x) ^ 4 ≤ 10 ^ 13 * a ^ 4 * G * Pd * (1 + x) ^ 4 := by
      have h1 : G * P ≤ (10 ^ 13 * a ^ 4 * G) * Pd := by
        calc G * P ≤ G * (2 * Pd) := mul_le_mul_of_nonneg_left hP2 hG
          _ = 2 * (G * Pd) := by ring
          _ ≤ 10 ^ 13 * a ^ 4 * (G * Pd) := mul_le_mul_of_nonneg_right hNt_ge2 (mul_nonneg hG hPd0.le)
          _ = 10 ^ 13 * a ^ 4 * G * Pd := by ring
      exact mul_le_mul_of_nonneg_right h1 h1x
    exact ⟨(by linarith only [hsum, abs_nonneg (gv x)] : |gu x| ≤ G * P * (1 + x) ^ 4).trans hbd,
           (by linarith only [hsum, abs_nonneg (gu x)] : |gv x| ≤ G * P * (1 + x) ^ 4).trans hbd⟩

/-! ### Helper 4: `x2Norm` from `Lp` representatives -/

lemma x2Norm_le_add_norms {a : ℝ} (ha : 0 < a) {V : H2Space a} {u v : ℝ → ℝ}
    (hu : (V.1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (u x : ℂ))
    (hv : (V.2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (v x : ℂ)) :
    x2Norm a u v ≤ ‖V.1‖ + ‖V.2‖ := by
  have h1 := norm_sq_of_real_rep V.1 hu
  have h2 := norm_sq_of_real_rep V.2 hv
  have hIu : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) := by
    have hm : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) := (Lp.memLp V.1).ae_eq hu
    have hi := integrableOn_ouW_mul ha ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
    refine hi.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, ouW_eq_gw]; ring
  have hIv : IntegrableOn (fun x => v x ^ 2 * gw a x) (Ioi 0) := by
    have hm : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) := (Lp.memLp V.2).ae_eq hv
    have hi := integrableOn_ouW_mul ha ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
    refine hi.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, ouW_eq_gw]; ring
  have hsum : (∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x) = ‖V.1‖ ^ 2 + ‖V.2‖ ^ 2 := by
    have heq : (∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x) =
        (∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x) + ∫ x in Ioi (0 : ℝ), v x ^ 2 * gw a x := by
      rw [← integral_add hIu hIv]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    have he1 : (∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x) = ‖V.1‖ ^ 2 := by
      rw [h1]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    have he2 : (∫ x in Ioi (0 : ℝ), v x ^ 2 * gw a x) = ‖V.2‖ ^ 2 := by
      rw [h2]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    rw [heq, he1, he2]
  unfold x2Norm
  rw [hsum]
  calc √(‖V.1‖ ^ 2 + ‖V.2‖ ^ 2) ≤ √((‖V.1‖ + ‖V.2‖) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [norm_nonneg V.1, norm_nonneg V.2])
    _ = ‖V.1‖ + ‖V.2‖ := Real.sqrt_sq (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-! ### Headline Theorem (`N7`): `Dyn.VIIB.Need.uc8_pairings_PF Φ.PF C` -/

set_option maxHeartbeats 4000000 in
/-- **Track S-a2 headline theorem (`N7`)**: `Dyn.VIIB.Need.uc8_pairings_PF Φ.PF C` holds
unconditionally for every `Φ : FinalData ν wPin` and every `C : CutsData`. -/
theorem uc8_pairings_PF_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (C : CutsData) :
    Dyn.VIIB.Need.uc8_pairings_PF Φ.PF C := by
  intro _ _
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith only [hν1]
  -- Gather all underlying family results
  obtain ⟨Cq, hCq, C_uc, hC_uc, k_uc, β_uc, huc⟩ :=
    uc8_pairings_family canonColdFamily hν1 hν2 (N₀ := pocketN0) le_rfl
  obtain ⟨Kw, hKw0, Kb, Kn, kb, kn, β_wk, hwk⟩ :=
    weak_row_family_hyp_sharp hν1 hν2 (N₀ := pocketN0) le_rfl hCq
  obtain ⟨C_cr, n_cr, hC_cr, β_cr, hcr⟩ :=
    CentralCol.central_rows_family hν1 hν2 Φ.isNamed.named.central
  obtain ⟨β_five, hfive⟩ := Φ.isNamed.named.five
  obtain ⟨β_asympA, hasympA⟩ :=
    (Metric.tendsto_atTop.mp Φ.isNamed.named.central.asympA) 1 one_pos
  obtain ⟨β_sc, hsc⟩ := CentralCol.direct_scale_near (Cq := Cq) (ε := 1 / 2) hCq.le (by norm_num)
  obtain ⟨Cp, hCp, β_pf, hpf⟩ := profile_fields_family canonColdFamily
  obtain ⟨N_Fa, β_Fa, _, hFa_norm⟩ := canon_x2Norm_refFa_le_sqrtP
  obtain ⟨β_wcal, _, hwcal⟩ := canon_profW_sub_calW_bound
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  -- Thresholds for `a`, `log β`, and `a * (C.K * log P + c₀) / P ≤ 1/2`
  have hCK : 1000 ≤ C.K := cutsData_K_ge_thousand C
  obtain ⟨A_K, hA_K⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_exp (2 * (C.K + 1)) (1 / 2) 2 (by norm_num))
  have hL_sub : 0 < 1 / ν - 1 := by
    have : 1 < 1 / ν := (one_lt_div hν0).mpr hν2; linarith only [this]
  obtain ⟨L_mu, hL_mu⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_exp (96 * Real.exp 7 * 27) (1 / ν - 1) 3 hL_sub)
  -- Moments
  let M2 : ℝ := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * gw 1 x
  let M9 : ℝ := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 9 * gw 1 x
  have hM2_nn : 0 ≤ M2 := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 2) (gw_pos 1 x).le
  have hM9_nn : 0 ≤ M9 := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 9) (gw_pos 1 x).le
  let Kn' : ℝ := max Kn 0
  let Kb' : ℝ := max Kb 0
  have hKn'0 : 0 ≤ Kn' := le_max_right _ _
  have hKb'0 : 0 ≤ Kb' := le_max_right _ _
  -- Combined uniform polynomial `N`
  let C_big : ℝ :=
    10 ^ 28 * (1 + M9) * (1 + Kn') +
    10 ^ 14 * (C_uc + 1) * (1 + 66 * √M2) +
    C_cr + 240 * (1 + Kb') + 2 * Cp + 1
  have hC_big : 0 < C_big := by positivity
  let k_big : ℕ := max (max (kn + 12) (k_uc + 4)) (max (max n_cr (kb + 2)) 7)
  let N : PosPoly := (PosPoly.oneAddPow C_big hC_big k_big).add N_Fa
  -- Combined threshold `βstar`
  let β_A : ℝ := Real.exp (max A_K (max L_mu 10))
  let βstar : ℝ := max (max (max Φ.β₁ β_uc) (max β_wk β_cr))
    (max (max (max β_five β_asympA) (max β_sc β_pf)) (max (max β_Fa β_wcal) (max β_cf β_A)))
  refine ⟨N, βstar, le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun β hβ hβs => ?_⟩
  -- Unpack all `β ≥ ...` hypotheses
  have hβ_uc : β_uc ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hβs)
  have hβ_wk : β_wk ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hβs)
  have hβ_cr : β_cr ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hβs)
  have hβ_five : β_five ≤ β :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (((le_max_left _ _).trans (le_max_right _ _)).trans hβs)
  have hβ_asympA : β_asympA ≤ β :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (((le_max_left _ _).trans (le_max_right _ _)).trans hβs)
  have hβ_sc : β_sc ≤ β :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (((le_max_left _ _).trans (le_max_right _ _)).trans hβs)
  have hβ_pf : β_pf ≤ β :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (((le_max_left _ _).trans (le_max_right _ _)).trans hβs)
  have hβ_Fa : β_Fa ≤ β :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (((le_max_right _ _).trans (le_max_right _ _)).trans hβs)
  have hβ_wcal : β_wcal ≤ β :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (((le_max_right _ _).trans (le_max_right _ _)).trans hβs)
  have hβ_cf : β_cf ≤ β :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (((le_max_right _ _).trans (le_max_right _ _)).trans hβs)
  have hβ_A : β_A ≤ β :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (((le_max_right _ _).trans (le_max_right _ _)).trans hβs)
  -- Local abbreviations (`let`, preserving defeq with `(mZero canonK canonK' β ν).2.2.2.1`)
  let a := refA ν β
  let P := refP ν β
  let μ := refMu ν β
  let D := Φ.PF.coupled β hβ
  let S := Φ.PF.five β hβ
  let xc := cutPoint (-C.K) P
  have hCF := hcf β hβ_cf ν hνI
  have ha50 : 50000 ≤ a := hCF.ha
  have ha0 : 0 < a := by linarith only [ha50]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hA1 : 1 ≤ a + 1 := by linarith only [ha50]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hμ0 : 0 < μ := hCF.hmu
  have hlogβ_ge : max A_K (max L_mu 10) ≤ Real.log β := by
    have := Real.log_le_log (Real.exp_pos _) hβ_A
    rwa [Real.log_exp] at this
  have hlogP_ge : 10 ≤ Real.log P := by
    have h1 : 10 ≤ Real.log β := (le_max_right _ _).trans ((le_max_right _ _).trans hlogβ_ge)
    exact h1.trans (Real.log_le_log (by linarith only [hCF.hβ]) hCF.hPβ)
  -- Helper to lift `c * (a + 1)^k ≤ N.eval a`
  have hN_lift : ∀ {c : ℝ} {k : ℕ}, 0 ≤ c → c ≤ C_big → k ≤ k_big → c * (a + 1) ^ k ≤ N.eval a := by
    intro c k hc hcle hkle
    have h1 : c * (a + 1) ^ k ≤ C_big * (1 + a) ^ k_big := by
      rw [add_comm 1 a]
      exact mul_le_mul hcle (pow_le_pow_right₀ hA1 hkle) (pow_nonneg (by linarith only [ha0]) k) hC_big.le
    dsimp only [N]
    rw [PosPoly.eval_add, PosPoly.eval_oneAddPow]
    linarith only [h1, N_Fa.eval_nonneg ha0.le]
  -- Instantiate family theorems at `β`
  obtain ⟨ha_uc, _, _, _, _, _, _, Pa, lamA, φa, ψa, wua, wva, Pd, V₁, V₂, hSt, _, _, Da, honly,
    Hdir, r1, r2, r3, r4, hpairD_uc, hprof_uc, hzero_uc, _, _, hburn_uc⟩ := huc β hβ_uc
  obtain ⟨ha_wk, Ps_wk, lamS, φs, ψs, wus, wvs, Ds, _, hlamS_neg, hwk_Pd⟩ := hwk β hβ_wk
  obtain ⟨hlamS32, hIs, hbs, q1, q2, q3⟩ := hwk_Pd Pd Hdir
  obtain ⟨hSpec_nonempty, hSpec_all⟩ := hfive β hβ_five
  have hSpec := hSpec_all D
  -- Compare `Pd` and `P` via `direct_scale_near`
  have hPd_near : |Pd / P - 1| ≤ 1 / 2 := hsc β hβ_sc ν hν1 hν2 Pd Hdir
  have hPd_lo : P / 2 ≤ Pd := by
    have h1 : 1 / 2 ≤ Pd / P := by linarith only [(abs_le.mp hPd_near).1]
    rw [le_div_iff₀ hP0] at h1; linarith only [h1]
  have hPd_hi : Pd ≤ 2 * P := by
    have h1 : Pd / P ≤ 3 / 2 := by linarith only [(abs_le.mp hPd_near).2]
    rw [div_le_iff₀ hP0] at h1; linarith only [h1, hP0]
  have hPd0 : 0 < Pd := by linarith only [hPd_lo, hP8]
  -- Operator congruence
  have hLin_s : D.linOp = coupledLin ha_wk hν1 hν2.le Ps_wk.Vm Ps_wk.Bm
      (Ps_wk.Cm hν0) (Ps_wk.Rm hν0) :=
    CentralCol.linOp_eq_of_profile hν1 hν2 hν0 ha_wk Ps_wk Ds.hPE Ds.hPμ Ds.hPF D
  have hLin_a : D.linOp = coupledLin ha_uc hν1 hν2.le Pa.Vm Pa.Bm
      (Pa.Cm hν0) (Pa.Rm hν0) :=
    CentralCol.linOp_eq_of_profile hν1 hν2 hν0 ha_uc Pa Da.hPE Da.hPμ Da.hPF D
  -- Step A: Identify `lamS = Φ.lam .weak β` and `lamA = Φ.lam .amp β`
  have hlamS_eq : lamS = Φ.lam .weak β := by
    have hφs_ne : (φs.1 : H2Space a) ≠ 0 := by
      intro h0; have hφn := Ds.hφn; rw [h0, norm_zero] at hφn; norm_num at hφn
    have heig : D.linOp φs = (lamS : ℂ) • (φs.1 : H2Space a) := by
      rw [hLin_s]; exact Ds.hφe
    have hlamS32' : |lamS| ≤ a / 32 := hlamS32
    have hre : -(a / 32) ≤ (lamS : ℂ).re := by
      rw [Complex.ofReal_re]; linarith only [(abs_le.mp hlamS32').1]
    obtain ⟨i, hi⟩ := S.hspec_only φs (lamS : ℂ) hφs_ne heig hre
    have heq : lamS = S.eig i := Complex.ofReal_injective hi
    have hSeig : ∀ j, S.eig j = Φ.lam j β := fun j => Φ.isNamed.eig_eq β hβ j
    cases i with
    | weak => rw [heq, hSeig]
    | amp => rw [hSeig] at heq; linarith only [hlamS_neg, hSpec.amp_pos, heq]
    | frame1 => linarith only [hlamS_neg, S.heig_pos .frame1 (by simp [unstableModes]), heq]
    | frame2 => linarith only [hlamS_neg, S.heig_pos .frame2 (by simp [unstableModes]), heq]
    | fast => linarith only [hlamS_neg, S.heig_pos .fast (by simp [unstableModes]), heq]
  have hlamA_eq : lamA = Φ.lam .amp β := by
    have hφA_ne : (S.phi .amp : H2Space a) ≠ 0 := by
      intro h0
      have h1 := S.hnorm_amp
      rw [h0, Prod.fst_zero, CentralSp.ouRep_zero D.ha le_rfl, Complex.zero_re] at h1
      norm_num at h1
    have heig : coupledOp ha_uc hν1 hν2.le Pa.Vm Pa.Bm (Pa.Cm hν0) (Pa.Rm hν0) (S.phi .amp) =
        (S.eig .amp : ℂ) • (S.phi .amp : H2Space a) := by
      change coupledLin ha_uc hν1 hν2.le Pa.Vm Pa.Bm (Pa.Cm hν0) (Pa.Rm hν0) (S.phi .amp) = _
      rw [← hLin_a]; exact S.hphi_eig .amp
    have hnorm_lt : ‖(S.eig .amp : ℂ)‖ < 2 * a * pocketN0 / kumG (a / 2) := by
      have hkum_pos : 0 < kumG (a / 2) := kumG_pos (half_pos ha0)
      have hkum_hi : kumG (a / 2) ≤ 2 * P :=
        (KummerFrame.kumG_le_two_exp (half_pos ha0).le).trans
          (mul_le_mul_of_nonneg_left hCF.hexpP zero_le_two)
      have hA_eq : S.eig .amp = Φ.lam .amp β := Φ.isNamed.eig_eq β hβ .amp
      have hA_bd : |S.eig .amp| ≤ 3 * μ := by
        have h1 : |Φ.lam .amp β / μ - ν⁻¹| < 1 := by
          simpa [Real.dist_eq] using hasympA β hβ_asympA
        have h2 : Φ.lam .amp β / μ ≤ ν⁻¹ + 1 := by linarith only [(abs_lt.mp h1).2]
        have hL2 : ν⁻¹ ≤ 2 := (inv_le_comm₀ hν0 two_pos).mpr (by linarith only [hν1])
        have h3 : 0 < Φ.lam .amp β := hSpec.amp_pos
        rw [hA_eq, abs_of_pos h3]
        have h4 : Φ.lam .amp β ≤ (ν⁻¹ + 1) * μ := (div_le_iff₀ hμ0).mp h2
        nlinarith only [h4, hL2, hμ0]
      have hlog_ge_L : L_mu ≤ Real.log β := (le_max_left _ _).trans ((le_max_right _ _).trans hlogβ_ge)
      have hmuP_small : 6 * (μ * P) ≤ 1 := by
        have h1 : μ * P ≤ 16 * Real.exp 7 * a ^ 3 * β ^ (1 - 1 / ν) := hCF.hmuP
        have halog : a ≤ 3 * Real.log β := hCF.halog
        have ha3 : a ^ 3 ≤ 27 * (Real.log β + 1) ^ 3 := by
          have : a ≤ 3 * (Real.log β + 1) := by linarith only [halog]
          calc a ^ 3 ≤ (3 * (Real.log β + 1)) ^ 3 := pow_le_pow_left₀ ha0.le this 3
            _ = 27 * (Real.log β + 1) ^ 3 := by ring
        have hexp_le := hL_mu (Real.log β) hlog_ge_L
        have hβpow : β ^ (1 - 1 / ν) = (Real.exp ((1 / ν - 1) * Real.log β))⁻¹ := by
          rw [Real.rpow_def_of_pos (by linarith only [hCF.hβ]), ← Real.exp_neg]
          congr 1; ring
        have hprod : 6 * (16 * Real.exp 7 * a ^ 3) ≤ Real.exp ((1 / ν - 1) * Real.log β) := by
          calc 6 * (16 * Real.exp 7 * a ^ 3)
              ≤ 6 * (16 * Real.exp 7 * (27 * (Real.log β + 1) ^ 3)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha3 (by positivity)) (by positivity)
            _ = 96 * Real.exp 7 * 27 * (Real.log β + 1) ^ 3 := by ring
            _ ≤ Real.exp ((1 / ν - 1) * Real.log β) := hexp_le
        calc 6 * (μ * P) ≤ 6 * (16 * Real.exp 7 * a ^ 3 * β ^ (1 - 1 / ν)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 6 * (16 * Real.exp 7 * a ^ 3) * (Real.exp ((1 / ν - 1) * Real.log β))⁻¹ := by
              rw [hβpow]; ring
          _ ≤ Real.exp ((1 / ν - 1) * Real.log β) * (Real.exp ((1 / ν - 1) * Real.log β))⁻¹ :=
              mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr (Real.exp_pos _).le)
          _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
      rw [Complex.norm_real, Real.norm_eq_abs, lt_div_iff₀ hkum_pos]
      have h4 : (4 : ℝ) ≤ pocketN0 := four_le_pocketN0
      calc |S.eig .amp| * kumG (a / 2) ≤ (3 * μ) * (2 * P) :=
            mul_le_mul hA_bd hkum_hi hkum_pos.le (by positivity)
        _ = 6 * (μ * P) := by ring
        _ ≤ 1 := hmuP_small
        _ < 2 * a * pocketN0 := by nlinarith only [ha50, h4]
    have hEqC := honly (S.phi .amp) (S.eig .amp : ℂ) hφA_ne heig hnorm_lt
    have hEqR : S.eig .amp = lamA := Complex.ofReal_injective hEqC
    rw [← hEqR, Φ.isNamed.eig_eq β hβ .amp]
  -- Step B: Identify `‖S.psi .weak g‖ = ‖ψs g‖` and `S.psi .amp g = ψa g` via `central_rows_family`
  have hCP : CentralCol.CentralPair D (Φ.lam .weak β) (Φ.lam .amp β) φs φa ψs ψa :=
    { eigS := by rw [hLin_s, ← hlamS_eq]; exact Ds.hφe
      eigA := by rw [hLin_a, ← hlamA_eq]; exact Da.hφe
      normS := Ds.hφn
      normA := Da.hφ0
      rowS := fun u => by rw [hLin_s, ← hlamS_eq]; exact Ds.hψe u
      rowA := fun u => by rw [hLin_a, ← hlamA_eq]; exact Da.hψe u
      SS := Ds.hψ1
      AA := Da.hψ1 }
  obtain ⟨_, _, hCR_all⟩ := hcr β hβ_cr D
  obtain ⟨hRS_riesz, hRA_riesz, _, _, hFa_weak, hFa_amp⟩ := hCR_all φs φa ψs ψa hCP
  have hS_eig_w : S.eig .weak = Φ.lam .weak β := Φ.isNamed.eig_eq β hβ .weak
  have hS_eig_a : S.eig .amp = Φ.lam .amp β := Φ.isNamed.eig_eq β hβ .amp
  have hrank_w : Module.finrank ℂ (LinearMap.range
      (rieszP D.res (S.eig .weak : ℂ) (S.rad .weak) : H2Space a →ₗ[ℂ] H2Space a)) = 1 :=
    finrank_range_rank_one_riesz _ _ _ (S.hpsi_riesz .weak) (by simpa using S.hbiorth .weak .weak)
  have hrank_a : Module.finrank ℂ (LinearMap.range
      (rieszP D.res (S.eig .amp : ℂ) (S.rad .amp) : H2Space a →ₗ[ℂ] H2Space a)) = 1 :=
    finrank_range_rank_one_riesz _ _ _ (S.hpsi_riesz .amp) (by simpa using S.hbiorth .amp .amp)
  have hpsi_weak_norm : ∀ g : H2Space a, ‖S.psi .weak g‖ = ‖ψs g‖ := fun g => by
    have h1 := hRS_riesz (S.eig .weak : ℂ) (S.rad .weak) (S.hrad_pos .weak) (S.hcirc .weak)
      (by rw [hS_eig_w, dist_self]; exact S.hrad_pos .weak) hrank_w g
    rw [S.hpsi_riesz .weak g] at h1
    have h2 : ‖S.psi .weak g • (S.phi .weak : H2Space a)‖ = ‖ψs g • (φs.1 : H2Space a)‖ :=
      congrArg norm h1
    have hφn : ‖(φs.1 : H2Space a)‖ = 1 := Ds.hφn
    rw [norm_smul, norm_smul, S.hnorm_weak, hφn, mul_one, mul_one] at h2
    exact h2
  have hpsi_amp_eq : ∀ g : H2Space a, S.psi .amp g = ψa g := fun g => by
    have h1 := hRA_riesz (S.eig .amp : ℂ) (S.rad .amp) (S.hrad_pos .amp) (S.hcirc .amp)
      (by rw [hS_eig_a, dist_self]; exact S.hrad_pos .amp) hrank_a g
    rw [S.hpsi_riesz .amp g] at h1
    have hpfS : R10.pairFormDomain D.ha (S.phi .amp : H2Space a) :=
      R10.pairFormDomain.of_ouDomain (S.phi .amp).2
    have hpfa : R10.pairFormDomain D.ha (φa.1 : H2Space a) :=
      R10.pairFormDomain.of_ouDomain φa.2
    have h2 : ouRep D.ha (S.psi .amp g • (S.phi .amp : H2Space a)).1 0 =
        ouRep D.ha (ψa g • (φa.1 : H2Space a)).1 0 :=
      congrArg (fun U : H2Space a => ouRep D.ha U.1 0) h1
    have hφa0 : ouRep D.ha (φa.1 : H2Space a).1 0 = 1 := Da.hφ0
    have hS0 : ouRep D.ha (S.phi .amp : H2Space a).1 0 = 1 :=
      Complex.ext S.hnorm_amp (S.hphi_real .amp 0 le_rfl).1
    have hL := ouRep_smul_of_mem D.ha (S.psi .amp g) hpfS.1 (hpfS.smul (S.psi .amp g)).1 le_rfl
    have hR := ouRep_smul_of_mem D.ha (ψa g) hpfa.1 (hpfa.smul (ψa g)).1 le_rfl
    rw [Prod.smul_fst, Prod.smul_fst] at h2
    calc S.psi .amp g = S.psi .amp g * ouRep D.ha (S.phi .amp : H2Space a).1 0 := by rw [hS0, mul_one]
      _ = ouRep D.ha (S.psi .amp g • (S.phi .amp : H2Space a).1) 0 := hL.symm
      _ = ouRep D.ha (ψa g • (φa.1 : H2Space a).1) 0 := h2
      _ = ψa g * ouRep D.ha (φa.1 : H2Space a).1 0 := hR
      _ = ψa g := by rw [hφa0, mul_one]
  -- Threshold `a * (C.K * log P + innerC0) / P ≤ 1 / 2` and `0 ≤ xc ≤ 1`
  have hsmall_cut : a * (C.K * Real.log P + innerC0) / P ≤ 1 / 2 := by
    have ha_AK : A_K ≤ a := ((le_max_left _ _).trans hlogβ_ge).trans hCF.hloga
    have h1 := hA_K a ha_AK
    rw [show (1 / 2 : ℝ) * a = a / 2 by ring] at h1
    have hP_ge : 2 * (C.K + 1) * (a + 1) ^ 2 ≤ P := h1.trans hCF.hexpP
    have hci := innerC0_bounds
    have hnum : a * (C.K * Real.log P + innerC0) ≤ (C.K + 1) * (a + 1) ^ 2 := by
      have hlog : Real.log P ≤ a := hCF.hlogP
      have hK_le : C.K * Real.log P + innerC0 ≤ (C.K + 1) * (a + 1) := by
        nlinarith only [hlog, hci.2, hCK, ha1]
      have h2 : a * (C.K * Real.log P + innerC0) ≤ a * ((C.K + 1) * (a + 1)) :=
        mul_le_mul_of_nonneg_left hK_le ha0.le
      nlinarith only [h2, hCK, ha1]
    rw [div_le_iff₀ hP0]
    nlinarith only [hnum, hP_ge]
  have hxc_bounds : 0 ≤ xc ∧ xc ≤ 1 := by
    have hci := innerC0_bounds
    have hheq : xc = 1 - (C.K * Real.log P + innerC0) / P := by unfold xc cutPoint; ring
    have hnn : 0 ≤ (C.K * Real.log P + innerC0) / P :=
      div_nonneg (by nlinarith only [hCK, hlogP_ge, hci.1]) hP0.le
    have hle1 : (C.K * Real.log P + innerC0) / P ≤ 1 / 2 := by
      have h1 : 1 * ((C.K * Real.log P + innerC0) / P) ≤ a * (C.K * Real.log P + innerC0) / P := by
        rw [one_mul, mul_div_assoc]; exact le_mul_of_one_le_left hnn ha1
      linarith only [h1, hsmall_cut]
    exact ⟨by linarith only [hheq, hle1], by linarith only [hheq, hnn]⟩
  -- Helper: `|S.psiFn i u v| ≤ ‖S.psi i (toLpOU u, toLpOU v)‖`
  have habs_psiFn : ∀ i u v, |S.psiFn i u v| ≤
      ‖S.psi i (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))‖ :=
    fun i u v => Complex.abs_re_le_norm _
  -- Instantiate `profile_fields_family` for `V₁`, `V₂` norms
  obtain ⟨V₁p, V₂p, r1p, r2p, r3p, r4p, n1p, n2p, n3p, n4p, _⟩ := hpf β hβ_pf ν hνI D.ha
  -- Helper: agreement on `Ioi 0` gives `=ᵐ[ouMeasure a]`
  have hae_pos : ∀ᵐ x ∂(ouMeasure a), 0 < x := by
    have h1 : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), 0 < x := ae_restrict_mem measurableSet_Ioi
    exact (ouMeasure_ac' a).ae_le h1
  have hV1_1_ae : (V₁.1 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((refF0U ν β x - refSdotU ν β x : ℝ) : ℂ) := by
    filter_upwards [r1, hae_pos] with x hx hpos
    rw [hx]; congr 1
    have hF : refF0U ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      unfold refF0U profF; rw [abs_of_pos hpos]
    have hS : refSdotU ν β x = β * deriv (fun b => asmF canonK canonK' b ν (mZero canonK canonK' b ν) x) β := by
      unfold refSdotU refDot profF
      have heq : (fun b => asmF canonK canonK' b ν (mZero canonK canonK' b ν) |x|) =
          fun b => asmF canonK canonK' b ν (mZero canonK canonK' b ν) x := by
        funext b; rw [abs_of_pos hpos]
      rw [heq]
    rw [hF, hS]
  have hV1_2_ae : (V₁.2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((-(refSdotV ν β x) : ℝ) : ℂ) := by
    filter_upwards [r2, hae_pos] with x hx hpos
    rw [hx]; congr 1
    have hS : refSdotV ν β x = β * deriv (fun b => asmW canonK canonK' b ν (mZero canonK canonK' b ν) x) β := by
      unfold refSdotV refDot profW
      have heq : (fun b => asmW canonK canonK' b ν (mZero canonK canonK' b ν) |x|) =
          fun b => asmW canonK canonK' b ν (mZero canonK canonK' b ν) x := by
        funext b; rw [abs_of_pos hpos]
      rw [heq]
    rw [hS]
  have hV2_1_ae : (V₂.1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((refFaDotU ν β x : ℝ) : ℂ) := by
    filter_upwards [r3, hae_pos] with x hx hpos
    rw [hx]; congr 1
    unfold refFaDotU refDot refFaU profF'
    have heq : (fun b => -(x * if 0 ≤ x then asmF' canonK canonK' b ν (mZero canonK canonK' b ν) x
        else -asmF' canonK canonK' b ν (mZero canonK canonK' b ν) (-x))) =
        fun b => (-x) * asmF' canonK canonK' b ν (mZero canonK canonK' b ν) x := by
      funext b; simp only [hpos.le, ↓reduceIte]; ring
    rw [heq, deriv_const_mul_field]; ring
  have hV2_2_ae : (V₂.2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((refFaDotV ν β x : ℝ) : ℂ) := by
    filter_upwards [r4, hae_pos] with x hx hpos
    rw [hx]; congr 1
    unfold refFaDotV refDot refFaV profW'
    have heq : (fun b => -(x * if 0 ≤ x then asmW' canonK canonK' b ν (mZero canonK canonK' b ν) x
        else -asmW' canonK canonK' b ν (mZero canonK canonK' b ν) (-x)) - 2) =
        fun b => (-x) * asmW' canonK canonK' b ν (mZero canonK canonK' b ν) x - 2 := by
      funext b; simp only [hpos.le, ↓reduceIte]; ring
    rw [heq, deriv_sub_const, deriv_const_mul_field]; ring
  have hMem_V1_1 : MemLp (fun x => ((refF0U ν β x - refSdotU ν β x : ℝ) : ℂ)) 2 (ouMeasure a) :=
    (Lp.memLp V₁.1).ae_eq hV1_1_ae
  have hMem_V1_2 : MemLp (fun x => ((-(refSdotV ν β x) : ℝ) : ℂ)) 2 (ouMeasure a) :=
    (Lp.memLp V₁.2).ae_eq hV1_2_ae
  have hMem_V2_1 : MemLp (fun x => ((refFaDotU ν β x : ℝ) : ℂ)) 2 (ouMeasure a) :=
    (Lp.memLp V₂.1).ae_eq hV2_1_ae
  have hMem_V2_2 : MemLp (fun x => ((refFaDotV ν β x : ℝ) : ℂ)) 2 (ouMeasure a) :=
    (Lp.memLp V₂.2).ae_eq hV2_2_ae
  have hMem_FaU : MemLp (fun x => ((refFaU ν β x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    refine (memLp_complex (hSt.cnFaU.memLp0 ha_uc)).ae_eq ?_
    filter_upwards [hae_pos] with x hpos
    congr 1; unfold refFaU profF'; simp only [hpos.le, ↓reduceIte]
  have hMem_FaV : MemLp (fun x => ((refFaV ν β x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    refine (memLp_complex (hSt.cnFaV.memLp0 ha_uc)).ae_eq ?_
    filter_upwards [hae_pos] with x hpos
    congr 1; unfold refFaV profW'; simp only [hpos.le, ↓reduceIte]
  have hMem_F0U : MemLp (fun x => ((refF0U ν β x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    refine (memLp_complex (hSt.cnF.memLp0 ha_uc)).ae_eq ?_
    filter_upwards [hae_pos] with x hpos
    congr 1; unfold refF0U profF; rw [abs_of_pos hpos]
  -- Assemble all conjuncts of `Need.uc8_pairings_PF`
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `(uc8:pairD)`
    intro gu gv G hG hgu hgv hcold hext
    obtain ⟨hmu_lp, hmv_lp⟩ := memLp_of_pairD ha1 hν0 hG hμ0.le hP0 hxc_bounds.1 hxc_bounds.2
      hgu hgv hcold hext
    set g : H2Space a := (R10.toLpOU a (fun x => (gu x : ℂ)), R10.toLpOU a (fun x => (gv x : ℂ)))
    have hg1 : (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (gu x : ℂ) := R10.toLpOU_coeFn_of_memLp hmu_lp
    have hg2 : (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (gv x : ℂ) := R10.toLpOU_coeFn_of_memLp hmv_lp
    have hT9 := t9Bound_of_pairD Hdir ha50 hP8 hCK hPd_lo hPd_hi hlogP_ge hsmall_cut hG hcold hext
    constructor
    · -- weak row via `weak_T9_core` on identified `ψs`
      have hN0 : 0 ≤ Kn * (a + 1) ^ kn := le_trans (abs_nonneg _) (q1 0 ⟨le_rfl, (xi_minus_facts Hdir).1⟩).1
      have hKn0 : 0 ≤ Kn := by
        by_contra hneg
        have : Kn * (a + 1) ^ kn < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) (pow_pos (by linarith only [hA1]) _)
        exact absurd hN0 (not_le.2 this)
      have hwk_bd := weak_T9_core Hdir ha_wk (mem_formDomain_of_ouDomain ha_wk wus)
        (mem_formDomain_of_ouDomain ha_wk wvs) Ds.hwu Ds.hwv hN0 q1 (fun x hx => (q2 x hx).1) q3
        hg1 hg2 (by positivity) (fun x hx => (hT9.1 x hx).1) (fun x hx => (hT9.1 x hx).2)
        (fun x hx => (hT9.2 x hx).1) (fun x hx => (hT9.2 x hx).2)
      rw [← Ds.hrep g] at hwk_bd
      have hbd1 : ‖ψs g‖ ≤ (10 ^ 28 * (1 + M9) * (1 + Kn')) * (a + 1) ^ (kn + 12) * G := by
        refine hwk_bd.trans ?_
        have hKn_le : Kn ≤ 1 + Kn' := by linarith only [le_max_left Kn 0]
        have ha4 : a ^ 4 ≤ (a + 1) ^ 4 := pow_le_pow_left₀ ha0.le (by linarith only) 4
        have hstep1 : 10 ^ 14 * (1 + M9) * (Kn * (a + 1) ^ kn) * (a + 1) ^ 8 * (10 ^ 13 * a ^ 4 * G) ≤
            10 ^ 27 * (1 + M9) * (1 + Kn') * ((a + 1) ^ kn * (a + 1) ^ 8 * (a + 1) ^ 4) * G := by
          have hA : (10 ^ 14 * (1 + M9)) * Kn ≤ 10 ^ 14 * (1 + M9) * (1 + Kn') :=
            mul_le_mul_of_nonneg_left hKn_le (by positivity)
          have hB := mul_le_mul hA ha4 (pow_nonneg ha0.le 4) (by positivity)
          have hC := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hB (pow_nonneg (show 0 ≤ a + 1 by linarith only [hA1]) (kn + 8)))
            (mul_nonneg (by positivity : (0 : ℝ) ≤ 10 ^ 13) hG)
          have e1 : 10 ^ 14 * (1 + M9) * (Kn * (a + 1) ^ kn) * (a + 1) ^ 8 * (10 ^ 13 * a ^ 4 * G) =
              10 ^ 14 * (1 + M9) * Kn * a ^ 4 * (a + 1) ^ (kn + 8) * (10 ^ 13 * G) := by
            rw [pow_add]; ring
          have e2 : 10 ^ 27 * (1 + M9) * (1 + Kn') * ((a + 1) ^ kn * (a + 1) ^ 8 * (a + 1) ^ 4) * G =
              10 ^ 14 * (1 + M9) * (1 + Kn') * (a + 1) ^ 4 * (a + 1) ^ (kn + 8) * (10 ^ 13 * G) := by
            rw [pow_add]; ring
          rw [e1, e2]; exact hC
        refine hstep1.trans ?_
        have hp : (a + 1) ^ kn * (a + 1) ^ 8 * (a + 1) ^ 4 = (a + 1) ^ (kn + 12) := by
          rw [← pow_add, ← pow_add]
        rw [hp]
        have hnn : 0 ≤ (1 + M9) * (1 + Kn') * (a + 1) ^ (kn + 12) * G := by positivity
        nlinarith only [hnn]
      calc |S.psiFn .weak gu gv| ≤ ‖S.psi .weak g‖ := habs_psiFn .weak gu gv
        _ = ‖ψs g‖ := hpsi_weak_norm g
        _ ≤ (10 ^ 28 * (1 + M9) * (1 + Kn')) * (a + 1) ^ (kn + 12) * G := hbd1
        _ ≤ N.eval a * G := mul_le_mul_of_nonneg_right
            (hN_lift (by positivity)
              (by dsimp only [C_big]
                  have h1 : 0 ≤ 10 ^ 14 * (C_uc + 1) * (1 + 66 * √M2) := by positivity
                  linarith only [h1, hC_cr, hKb'0, hCp])
              (le_trans (le_max_left _ _) (le_max_left _ _))) hG
    · -- amplitude row via `uc8_pairings_family` on identified `ψa`
      have hamp_bd := (hpairD_uc g _ _ (10 ^ 13 * a ^ 4 * G) (by positivity) hg1 hg2 hT9).2
      have hbd1 : ‖ψa g‖ ≤ (10 ^ 14 * (C_uc + 1)) * (a + 1) ^ (k_uc + 4) * (μ * P * G) := by
        refine hamp_bd.trans ?_
        have ha4 : a ^ 4 ≤ (a + 1) ^ 4 := pow_le_pow_left₀ ha0.le (by linarith only) 4
        have hstep : C_uc * (a + 1) ^ k_uc * (μ * Pd * (10 ^ 13 * a ^ 4 * G)) ≤
            2 * 10 ^ 13 * C_uc * (a + 1) ^ (k_uc + 4) * (μ * P * G) := by
          have h1 : μ * Pd * (10 ^ 13 * a ^ 4 * G) ≤ μ * (2 * P) * (10 ^ 13 * (a + 1) ^ 4 * G) := by
            have hA : μ * Pd ≤ μ * (2 * P) := mul_le_mul_of_nonneg_left hPd_hi hμ0.le
            have hB : 10 ^ 13 * a ^ 4 * G ≤ 10 ^ 13 * (a + 1) ^ 4 * G :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha4 (by positivity)) hG
            exact mul_le_mul hA hB (by positivity) (by positivity)
          calc C_uc * (a + 1) ^ k_uc * (μ * Pd * (10 ^ 13 * a ^ 4 * G))
              ≤ C_uc * (a + 1) ^ k_uc * (μ * (2 * P) * (10 ^ 13 * (a + 1) ^ 4 * G)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 2 * 10 ^ 13 * C_uc * ((a + 1) ^ k_uc * (a + 1) ^ 4) * (μ * P * G) := by ring
            _ = 2 * 10 ^ 13 * C_uc * (a + 1) ^ (k_uc + 4) * (μ * P * G) := by rw [← pow_add]
        refine hstep.trans ?_
        have hc : 2 * 10 ^ 13 * C_uc ≤ 10 ^ 14 * (C_uc + 1) := by linarith only [hC_uc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc (pow_nonneg (show 0 ≤ a + 1 by linarith only [hA1]) _))
          (by positivity)
      calc |S.psiFn .amp gu gv| ≤ ‖S.psi .amp g‖ := habs_psiFn .amp gu gv
        _ = ‖ψa g‖ := by rw [hpsi_amp_eq g]
        _ ≤ (10 ^ 14 * (C_uc + 1)) * (a + 1) ^ (k_uc + 4) * (μ * P * G) := hbd1
        _ ≤ N.eval a * (μ * P * G) := mul_le_mul_of_nonneg_right
            (hN_lift (by positivity)
              (by dsimp only [C_big]
                  have h1 : 10 ^ 14 * (C_uc + 1) ≤ 10 ^ 14 * (C_uc + 1) * (1 + 66 * √M2) :=
                    le_mul_of_one_le_right (by positivity) (by linarith [Real.sqrt_nonneg M2])
                  have h2 : 0 ≤ 10 ^ 28 * (1 + M9) * (1 + Kn') := by positivity
                  linarith only [h1, h2, hC_cr, hKb'0, hCp])
              (le_trans (le_max_right _ _) (le_max_left _ _))) (by positivity)
        _ = N.eval a * μ * P * G := by ring
  · -- (2a) `|ψ_amp(F₀ - Ṡ)| + |ψ_amp(Ḟ_a)| ≤ N(a) μ P²`
    have hEq1 : (R10.toLpOU a (fun x => ((refF0U ν β x - refSdotU ν β x : ℝ) : ℂ)),
        R10.toLpOU a (fun x => ((-(refSdotV ν β x) : ℝ) : ℂ))) = V₁ := by
      refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
      · exact (R10.toLpOU_coeFn_of_memLp hMem_V1_1).trans hV1_1_ae.symm
      · exact (R10.toLpOU_coeFn_of_memLp hMem_V1_2).trans hV1_2_ae.symm
    have hEq2 : (R10.toLpOU a (fun x => ((refFaDotU ν β x : ℝ) : ℂ)),
        R10.toLpOU a (fun x => ((refFaDotV ν β x : ℝ) : ℂ))) = V₂ := by
      refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
      · exact (R10.toLpOU_coeFn_of_memLp hMem_V2_1).trans hV2_1_ae.symm
      · exact (R10.toLpOU_coeFn_of_memLp hMem_V2_2).trans hV2_2_ae.symm
    have h1 : |S.psiFn .amp (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x))| ≤
        ‖ψa V₁‖ := by
      calc _ ≤ ‖S.psi .amp _‖ := habs_psiFn .amp _ _
        _ = ‖ψa V₁‖ := by rw [hEq1]; exact congrArg norm (hpsi_amp_eq V₁)
    have h2 : |S.psiFn .amp (refFaDotU ν β) (refFaDotV ν β)| ≤ ‖ψa V₂‖ := by
      calc _ ≤ ‖S.psi .amp _‖ := habs_psiFn .amp _ _
        _ = ‖ψa V₂‖ := by rw [hEq2]; exact congrArg norm (hpsi_amp_eq V₂)
    have hPd2 : Pd ^ 2 ≤ 4 * P ^ 2 := by nlinarith only [hPd_hi, hPd0, hP0]
    have hsum : ‖ψa V₁‖ + ‖ψa V₂‖ ≤ (4 * C_uc) * (a + 1) ^ k_uc * (μ * P ^ 2) := by
      calc ‖ψa V₁‖ + ‖ψa V₂‖ ≤ C_uc * (a + 1) ^ k_uc * (μ * Pd ^ 2) := hprof_uc
        _ ≤ C_uc * (a + 1) ^ k_uc * (μ * (4 * P ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPd2 hμ0.le) (by positivity)
        _ = (4 * C_uc) * (a + 1) ^ k_uc * (μ * P ^ 2) := by ring
    have hlift : (4 * C_uc) * (a + 1) ^ k_uc ≤ N.eval a :=
      hN_lift (by positivity)
        (by dsimp only [C_big]
            have hA : 4 * C_uc ≤ 10 ^ 14 * (C_uc + 1) * (1 + 66 * √M2) := by
              have h1 : 4 * C_uc ≤ 10 ^ 14 * (C_uc + 1) := by linarith only [hC_uc]
              exact h1.trans (le_mul_of_one_le_right (by positivity) (by linarith [Real.sqrt_nonneg M2]))
            have hB : 0 ≤ 10 ^ 28 * (1 + M9) * (1 + Kn') := by positivity
            linarith only [hA, hB, hC_cr, hKb'0, hCp])
        (by omega)
    calc _ ≤ ‖ψa V₁‖ + ‖ψa V₂‖ := add_le_add h1 h2
      _ ≤ (4 * C_uc) * (a + 1) ^ k_uc * (μ * P ^ 2) := hsum
      _ ≤ N.eval a * (μ * P ^ 2) := mul_le_mul_of_nonneg_right hlift (by positivity)
      _ = N.eval a * μ * P ^ 2 := by ring
  · -- (2b) `|ψ_amp(0, w₀ - (𝒲 + 2h))| ≤ N(a) μ P²`
    intro h hh
    obtain ⟨hcont_y, hbd_y⟩ := hwcal β hβ_wcal ν hνI h hh
    set yf : ℝ → ℝ := fun x => profW ν β x - (calW β + 2 * h)
    have hM2 := integrableOn_one_add_pow_gw1 2
    have hIy : IntegrableOn (fun x => yf x ^ 2 * gw a x) (Ioi 0) := by
      refine (hM2.const_mul ((66 * P) ^ 2)).mono'
        (((hcont_y.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).pow 2 |>.mul
          (continuous_gw a).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := mem_Ioi.mp hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
      have hsq : yf x ^ 2 ≤ (66 * P) ^ 2 * (1 + x) ^ 2 := by
        rw [← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg _) (hbd_y x hx0.le) 2
        refine this.trans_eq ?_; ring
      have hgw : gw a x ≤ gw 1 x := by
        unfold gw; exact Real.exp_le_exp.mpr (by nlinarith only [ha1, sq_nonneg x])
      calc yf x ^ 2 * gw a x ≤ ((66 * P) ^ 2 * (1 + x) ^ 2) * gw 1 x :=
            mul_le_mul hsq hgw (gw_pos a x).le (by positivity)
        _ = (66 * P) ^ 2 * ((1 + x) ^ 2 * gw 1 x) := by ring
    have hmy : MemLp yf 2 (ouMeasure a) :=
      memLp_of_sq_integrableOn ((hcont_y.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) hIy
    have hmyC : MemLp (fun x => (yf x : ℂ)) 2 (ouMeasure a) := memLp_complex hmy
    set y : HSpace a := R10.toLpOU a (fun x => (yf x : ℂ))
    have hy_eq : y = (memLp_complex hmy).toLp _ := R10.toLpOU_eq_of_memLp hmyC
    have hynorm : ‖y‖ ≤ 66 * √M2 * P := by
      rw [hy_eq, norm_toLp_real hmy]
      have hint : (∫ x in Ioi (0 : ℝ), yf x ^ 2 * gw a x) ≤ (66 * P) ^ 2 * M2 := by
        calc (∫ x in Ioi (0 : ℝ), yf x ^ 2 * gw a x)
            ≤ ∫ x in Ioi (0 : ℝ), (66 * P) ^ 2 * ((1 + x) ^ 2 * gw 1 x) :=
              setIntegral_mono_on hIy (hM2.const_mul _) measurableSet_Ioi fun x hx => by
                have hx0 : 0 < x := mem_Ioi.mp hx
                have hsq : yf x ^ 2 ≤ (66 * P) ^ 2 * (1 + x) ^ 2 := by
                  rw [← sq_abs]
                  have := pow_le_pow_left₀ (abs_nonneg _) (hbd_y x hx0.le) 2
                  refine this.trans_eq ?_; ring
                have hgw : gw a x ≤ gw 1 x := by
                  unfold gw; exact Real.exp_le_exp.mpr (by nlinarith only [ha1, sq_nonneg x])
                calc yf x ^ 2 * gw a x ≤ ((66 * P) ^ 2 * (1 + x) ^ 2) * gw 1 x :=
                      mul_le_mul hsq hgw (gw_pos a x).le (by positivity)
                  _ = (66 * P) ^ 2 * ((1 + x) ^ 2 * gw 1 x) := by ring
          _ = (66 * P) ^ 2 * M2 := integral_const_mul _ _
      calc √(∫ x in Ioi (0 : ℝ), yf x ^ 2 * gw a x) ≤ √((66 * P) ^ 2 * M2) := Real.sqrt_le_sqrt hint
        _ = 66 * √M2 * P := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
    have h0_eq : R10.toLpOU a (fun _ : ℝ => ((0 : ℝ) : ℂ)) = 0 := by
      have h0m : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a) := by
        simp only [Complex.ofReal_zero]; exact MemLp.zero
      refine Lp.ext ((R10.toLpOU_coeFn_of_memLp h0m).trans ?_)
      exact (Lp.coeFn_zero ℂ 2 (ouMeasure a)).symm
    have hstep : |S.psiFn .amp (fun _ => 0) yf| ≤ (132 * √M2 * C_uc) * (a + 1) ^ k_uc * (μ * P ^ 2) := by
      calc |S.psiFn .amp (fun _ => 0) yf|
          ≤ ‖S.psi .amp (R10.toLpOU a (fun _ => ((0 : ℝ) : ℂ)), y)‖ := habs_psiFn .amp _ _
        _ = ‖ψa (0, y)‖ := by rw [h0_eq]; exact congrArg norm (hpsi_amp_eq (0, y))
        _ ≤ C_uc * (a + 1) ^ k_uc * (μ * Pd * ‖y‖) := hzero_uc y
        _ ≤ C_uc * (a + 1) ^ k_uc * (μ * (2 * P) * (66 * √M2 * P)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left hPd_hi hμ0.le) hynorm (norm_nonneg y) (by positivity))
              (by positivity)
        _ = (132 * √M2 * C_uc) * (a + 1) ^ k_uc * (μ * P ^ 2) := by ring
    have hlift : (132 * √M2 * C_uc) * (a + 1) ^ k_uc ≤ N.eval a :=
      hN_lift (by positivity)
        (by dsimp only [C_big]
            have h1 : 132 * √M2 * C_uc ≤ 10 ^ 14 * (C_uc + 1) * (1 + 66 * √M2) := by
              nlinarith only [hC_uc, Real.sqrt_nonneg M2]
            have h2 : 0 ≤ 10 ^ 28 * (1 + M9) * (1 + Kn') := by positivity
            linarith only [h1, h2, hC_cr, hKb'0, hCp])
        (by omega)
    exact hstep.trans (by
      calc _ ≤ N.eval a * (μ * P ^ 2) := mul_le_mul_of_nonneg_right hlift (by positivity)
        _ = N.eval a * μ * P ^ 2 := by ring)
  · -- (2c) `∀ i ∈ centralModes, |S.psiFn i (refFaU) (refFaV)| ≤ N(a) μ P`
    intro i hi
    have hEqFa : (R10.toLpOU a (fun x => ((refFaU ν β x : ℝ) : ℂ)),
        R10.toLpOU a (fun x => ((refFaV ν β x : ℝ) : ℂ))) = refColAt ν β a := rfl
    have ha_pow : C_cr * a ^ n_cr ≤ N.eval a := by
      have h1 : C_cr * a ^ n_cr ≤ C_cr * (a + 1) ^ n_cr :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0.le (by linarith only) n_cr) (by linarith only [hC_cr])
      refine h1.trans (hN_lift (by linarith only [hC_cr]) ?_ (by omega))
      dsimp only [C_big]
      have hA : 0 ≤ 10 ^ 28 * (1 + M9) * (1 + Kn') := by positivity
      have hB : 0 ≤ 10 ^ 14 * (C_uc + 1) * (1 + 66 * √M2) := by positivity
      linarith only [hA, hB, hKb'0, hCp]
    simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · calc |S.psiFn .weak (refFaU ν β) (refFaV ν β)|
          ≤ ‖S.psi .weak (refColAt ν β a)‖ := by rw [← hEqFa]; exact habs_psiFn .weak _ _
        _ = ‖ψs (refColAt ν β a)‖ := hpsi_weak_norm _
        _ ≤ C_cr * a ^ n_cr * (μ * P) := hFa_weak
        _ ≤ N.eval a * (μ * P) := mul_le_mul_of_nonneg_right ha_pow (by positivity)
        _ = N.eval a * μ * P := by ring
    · calc |S.psiFn .amp (refFaU ν β) (refFaV ν β)|
          ≤ ‖S.psi .amp (refColAt ν β a)‖ := by rw [← hEqFa]; exact habs_psiFn .amp _ _
        _ = ‖ψa (refColAt ν β a)‖ := by rw [hpsi_amp_eq]
        _ ≤ C_cr * a ^ n_cr * (μ * P) := hFa_amp
        _ ≤ N.eval a * (μ * P) := mul_le_mul_of_nonneg_right ha_pow (by positivity)
        _ = N.eval a * μ * P := by ring
  · -- (2d) Burning-source row bounds
    intro h
    have hSE_sq : ∀ x, 0 < x → D.prof.SE.f x ^ 2 ≤ profE canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      intro x _
      show Real.sqrt (D.prof.E x) ^ 2 ≤ _
      rw [Real.sq_sqrt (D.prof.hE0 x), D.hE_eq]
    have hburn_eq : R10.burnSource ν D.prof h =
        (-(mulOp D.prof.SE.f D.prof.SE.meas D.prof.SE.K0 D.prof.SE.bound h),
         ((ν⁻¹ : ℝ) : ℂ) • mulOp D.prof.SE.f D.prof.SE.meas D.prof.SE.K0 D.prof.SE.bound h) := by
      simp only [R10.burnSource_apply, Mult.op, Complex.ofReal_inv]
    constructor
    · -- weak row via `burn_pair_le` on identified `ψs`
      have hVE' : ∀ x, 0 < x → D.prof.SE.f x ^ 2 ≤ Ps_wk.E x := by rw [Ds.hPE]; exact hSE_sq
      have h1 := burn_pair_le ha_wk Ds.hwu Ds.hwv D.prof.SE.meas D.prof.SE.K0 D.prof.SE.bound hVE' ν⁻¹ hIs h
      have hrep : ψs (R10.burnSource ν D.prof h) =
          inner ℂ wus.1 (-(mulOp D.prof.SE.f D.prof.SE.meas D.prof.SE.K0 D.prof.SE.bound h)) +
          inner ℂ wvs.1 (((ν⁻¹ : ℝ) : ℂ) • mulOp D.prof.SE.f D.prof.SE.meas D.prof.SE.K0 D.prof.SE.bound h) := by
        have hEqb : ψs (R10.burnSource ν D.prof h) =
            ψs (-(mulOp D.prof.SE.f D.prof.SE.meas D.prof.SE.K0 D.prof.SE.bound h),
                ((ν⁻¹ : ℝ) : ℂ) • mulOp D.prof.SE.f D.prof.SE.meas D.prof.SE.K0 D.prof.SE.bound h) :=
          congrArg ψs hburn_eq
        rw [hEqb]
        exact Ds.hrep _
      have h1' : ‖ψs (R10.burnSource ν D.prof h)‖ ≤
          √(∫ x in Ioi 0, gw (mZero canonK canonK' β ν).2.2.2.1 x * Ps_wk.E x *
            (-(ouRep ha_wk wus.1 x).re + ν⁻¹ * (ouRep ha_wk wvs.1 x).re) ^ 2) * ‖h‖ := by
        rw [hrep]; exact h1
      have hs1 : √(∫ x in Ioi 0, gw (mZero canonK canonK' β ν).2.2.2.1 x * Ps_wk.E x *
          (-(ouRep ha_wk wus.1 x).re + ν⁻¹ * (ouRep ha_wk wvs.1 x).re) ^ 2) ≤
          √(Kb' * (a + 1) ^ kb) / P := by
        rw [← Real.sqrt_sq hP0.le, ← Real.sqrt_div' _ (sq_nonneg _)]
        refine Real.sqrt_le_sqrt (hbs.trans ?_)
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left Kb 0) (pow_nonneg (by positivity) kb)) (sq_nonneg _)
      have hs2 : √(Kb' * (a + 1) ^ kb) ≤ (1 + Kb') * (a + 1) ^ kb :=
        sqrt_le_poly hKb'0 (one_le_pow₀ hA1)
      have hlift : (1 + Kb') * (a + 1) ^ kb ≤ N.eval a :=
        hN_lift (by positivity)
          (by dsimp only [C_big]
              have hA : 0 ≤ 10 ^ 28 * (1 + M9) * (1 + Kn') := by positivity
              have hB : 0 ≤ 10 ^ 14 * (C_uc + 1) * (1 + 66 * √M2) := by positivity
              linarith only [hA, hB, hC_cr, hKb'0, hCp])
          (by omega)
      calc ‖S.psi .weak (R10.burnSource ν D.prof h)‖
          = ‖ψs (R10.burnSource ν D.prof h)‖ := hpsi_weak_norm _
        _ ≤ √(∫ x in Ioi 0, gw (mZero canonK canonK' β ν).2.2.2.1 x * Ps_wk.E x *
              (-(ouRep ha_wk wus.1 x).re + ν⁻¹ * (ouRep ha_wk wvs.1 x).re) ^ 2) * ‖h‖ := h1'
        _ ≤ ((1 + Kb') * (a + 1) ^ kb / P) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (hs1.trans (div_le_div_of_nonneg_right hs2 hP0.le)) (norm_nonneg h)
        _ ≤ N.eval a / P * ‖h‖ :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlift hP0.le) (norm_nonneg h)
    · -- amplitude row via `uc8_pairings_family`
      have h1 := (hburn_uc D.prof.SE.f D.prof.SE.meas D.prof.SE.K D.prof.SE.K0 D.prof.SE.bound hSE_sq h).2
      have hlift : C_uc * (a + 1) ^ k_uc ≤ N.eval a :=
        hN_lift hC_uc
          (by dsimp only [C_big]
              have hA : C_uc ≤ 10 ^ 14 * (C_uc + 1) * (1 + 66 * √M2) := by
                have : C_uc ≤ 10 ^ 14 * (C_uc + 1) := by linarith only [hC_uc]
                exact this.trans (le_mul_of_one_le_right (by positivity) (by linarith [Real.sqrt_nonneg M2]))
              have hB : 0 ≤ 10 ^ 28 * (1 + M9) * (1 + Kn') := by positivity
              linarith only [hA, hB, hC_cr, hKb'0, hCp])
          (by omega)
      have h1' : ‖ψa (R10.burnSource ν D.prof h)‖ ≤ C_uc * (a + 1) ^ k_uc * (μ * ‖h‖) := by
        have hEqb : ψa (R10.burnSource ν D.prof h) =
            ψa (-(mulOp D.prof.SE.f D.prof.SE.meas D.prof.SE.K0 D.prof.SE.bound h),
                ((ν⁻¹ : ℝ) : ℂ) • mulOp D.prof.SE.f D.prof.SE.meas D.prof.SE.K0 D.prof.SE.bound h) :=
          congrArg ψa hburn_eq
        rw [hEqb]; exact h1
      calc ‖S.psi .amp (R10.burnSource ν D.prof h)‖
          = ‖ψa (R10.burnSource ν D.prof h)‖ := congrArg norm (hpsi_amp_eq _)
        _ ≤ C_uc * (a + 1) ^ k_uc * (μ * ‖h‖) := h1'
        _ ≤ N.eval a * (μ * ‖h‖) := mul_le_mul_of_nonneg_right hlift (by positivity)
        _ = N.eval a * μ * ‖h‖ := by ring
  · -- (3) Profile `MemLp` & `X²` bounds
    have hV1_eq : V₁p = V₁ := by
      refine Prod.ext (Lp.ext (r1p.trans r1.symm)) (Lp.ext (r2p.trans r2.symm))
    have hV2_eq : V₂p = V₂ := by
      refine Prod.ext (Lp.ext (r3p.trans r3.symm)) (Lp.ext (r4p.trans r4.symm))
    have hCp_lift : (2 * Cp) * (a + 1) ^ 7 ≤ N.eval a :=
      hN_lift (by positivity)
        (by dsimp only [C_big]
            have hA : 0 ≤ 10 ^ 28 * (1 + M9) * (1 + Kn') := by positivity
            have hB : 0 ≤ 10 ^ 14 * (C_uc + 1) * (1 + 66 * √M2) := by positivity
            linarith only [hA, hB, hC_cr, hKb'0, hCp])
        (by omega)
    have hNFa_le : N_Fa.eval a ≤ N.eval a := by
      dsimp only [N]; rw [PosPoly.eval_add]
      linarith only [(PosPoly.oneAddPow C_big hC_big k_big).eval_nonneg ha0.le]
    refine ⟨hMem_V1_1, hMem_V1_2, hMem_V2_1, hMem_V2_2, hMem_FaU, hMem_FaV, hMem_F0U, ?_, ?_, ?_⟩
    · calc x2Norm a (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x))
          ≤ ‖V₁.1‖ + ‖V₁.2‖ := x2Norm_le_add_norms ha0 hV1_1_ae hV1_2_ae
        _ = ‖V₁p.1‖ + ‖V₁p.2‖ := by rw [hV1_eq]
        _ ≤ Cp * (a + 1) ^ 7 * P + Cp * (a + 1) ^ 7 * P := add_le_add n1p n2p
        _ = (2 * Cp) * (a + 1) ^ 7 * P := by ring
        _ ≤ N.eval a * P := mul_le_mul_of_nonneg_right hCp_lift hP0.le
    · calc x2Norm a (refFaDotU ν β) (refFaDotV ν β)
          ≤ ‖V₂.1‖ + ‖V₂.2‖ := x2Norm_le_add_norms ha0 hV2_1_ae hV2_2_ae
        _ = ‖V₂p.1‖ + ‖V₂p.2‖ := by rw [hV2_eq]
        _ ≤ Cp * (a + 1) ^ 7 * P + Cp * (a + 1) ^ 7 * P := add_le_add n3p n4p
        _ = (2 * Cp) * (a + 1) ^ 7 * P := by ring
        _ ≤ N.eval a * P := mul_le_mul_of_nonneg_right hCp_lift hP0.le
    · exact (hFa_norm β hβ_Fa ν hνI).trans (mul_le_mul_of_nonneg_right hNFa_le (Real.sqrt_nonneg P))

end ThermoBlowup.Dyn.Final.S
