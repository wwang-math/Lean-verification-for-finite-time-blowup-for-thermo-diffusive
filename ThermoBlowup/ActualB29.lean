/-
Copyright (c) 2026. All rights reserved.

**Corollary `directv4:cor:239` for the amplitude row of the constructed family**: for every
`K_A, K_N` and all large `β`, the actual amplitude row with `‖ψ_amp‖ ≤ K_N(a + 1)¹⁹` and
`|λ_amp| ≤ K_A(a + 1)²¹μ` has
`‖C_r^*ψ_amp‖² = ∫_0^∞ mE(-Re ŵ_u + L Re ŵ_v)² ≤ K_b(a + 1)⁷¹⁵μ²`,
`K_b = 5·10¹³(1 + M₁₀)10¹⁵⁴((1 + K_A⁺)(1 + K_N⁺)²(1 + C_q)(1 + K))¹¹`, i.e.
`‖C_r^*ψ_amp‖ ≤ N(a)μ` for the density `C_r^*ψ = √E(-ψ_u + Lψ_v)` of the adjoint row.
-/
import ThermoBlowup.ActualB28

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- **Corollary `directv4:cor:239` for the amplitude row of the constructed family.** -/
theorem amp_burning_family (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∀ KA KN : ℝ, ∃ Kb : ℝ, ∃ k : ℕ, ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
        AmpRowData K K' ν N₀ β hν1 hν2 ha P lamA φ ψ wu wv →
        ‖ψ‖ ≤ KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 →
        |lamA| ≤ KA * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * famMu K K' ν β →
        IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * P.E x *
          (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
            ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2)
          (Ioi 0) ∧
        ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * P.E x *
          (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
            ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2 ≤
          Kb * ((mZero K K' β ν).2.2.2.1 + 1) ^ k * famMu K K' ν β ^ 2 := by
  intro KA KN
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hL : 0 < (ν⁻¹ - 1) / 3 := by
    have h1 : 1 < ν⁻¹ := (one_lt_inv₀ hν0).2 hν2
    have h2 : 0 < ν⁻¹ - 1 := sub_pos.2 h1
    positivity
  obtain ⟨Cq, hCq, βH, hH⟩ := directHyp_family hF
  obtain ⟨βG, hG⟩ := rowGrowth_of_data hF (N₀ := N₀) hν1 hν2
  obtain ⟨Ksv, hKsv0, hKsv⟩ := strip_variation (ηh := 20) (by norm_num)
  obtain ⟨KA', hKA'0, hKA'⟩ : ∃ x : ℝ, 0 ≤ x ∧ KA ≤ x :=
    ⟨max KA 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨KN', hKN'0, hKN'⟩ : ∃ x : ℝ, 0 ≤ x ∧ KN ≤ x :=
    ⟨max KN 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨a₀, ha₀⟩ := Filter.eventually_atTop.1
    ((eventually_poly_le_exp (10 ^ 40 * (1 + KA') * (1 + Cq)) (1 / 3) 30 (by norm_num)).and
      (eventually_poly_le_exp (clDbig Ksv Cq) (1 / 3) 12 (by norm_num)))
  obtain ⟨βA, hAβ⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF ⟨hν1, hν2.le⟩).eventually_ge_atTop (max a₀ (2 + 400 / (ν⁻¹ - 1))))
  refine ⟨5 * 10 ^ 13 * (1 + clM10) * 10 ^ 154 *
    ((1 + KA') * (1 + KN') ^ 2 * (1 + Cq) * (1 + Ksv)) ^ 11, 715,
    max (max βH βG) (max βA 1), ?_⟩
  intro β hβ ha P lamA φ ψ wu wv D hψ hlam
  have hβH : βH ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβG : βG ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβA : βA ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  obtain ⟨Ps, H⟩ := hH β hβH ν hν1 hν2
  have G := hG β hβG ha P lamA φ ψ wu wv D
  have hAa : max a₀ (2 + 400 / (ν⁻¹ - 1)) ≤ (mZero K K' β ν).2.2.2.1 := hAβ β hβA
  have ha₀a : a₀ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_left _ _) hAa
  have haν : 2 + 400 / (ν⁻¹ - 1) ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_right _ _) hAa
  obtain ⟨e1, e2⟩ := ha₀ _ ha₀a
  obtain ⟨hPbig, hPD⟩ := fin_thresholds H.hPa.1 e1 e2
  have hP0 : 0 < Ps := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have hμ0 : 0 < famMu K K' ν β := lt_of_lt_of_le (by positivity) H.hμ.1
  have hA0 : 0 ≤ (mZero K K' β ν).2.2.2.1 + 1 := (add_pos ha one_pos).le
  have FH : FinHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) Ps Cq Ksv KA' KN' lamA ‖ψ‖ :=
    { ha := H.ha, hν1 := hν1, hν2 := hν2, hPa := H.hPa, hm1 := H.hm1, hμ := H.hμ,
      hCq := hCq.le, hK := hKsv0, hKA := hKA'0, hKN := hKN'0,
      hlam := scale_le3 hlam hKA' (pow_nonneg hA0 _) hμ0.le,
      hNp0 := norm_nonneg _, hNp := scale_le2 hψ hKN' (pow_nonneg hA0 _),
      hPbig := hPbig, hPD := hPD }
  have R : RowODE (mZero K K' β ν).2.2.2.1 ν lamA (famMu K K' ν β)
      (profE K K' β ν (mZero K K' β ν))
      (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
      (fun x => (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
      (fun x => (ouRepD ha wu x).re)
      (fun x => (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
      (fun x => (ouRepD ha wv x).re) := by
    have R0 := rowODE_of_data D
    have hPF' : P.F = fun x =>
        profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0) :=
      funext D.hPF
    rw [D.hPE, D.hPμ, hPF'] at R0
    exact R0
  obtain ⟨hIu, hu⟩ := re_sq_integral_le ha wu
  obtain ⟨hIv, hv⟩ := re_sq_integral_le ha wv
  obtain ⟨hnu, hnv⟩ := density_norm_le ψ _ _ D.hrep
  have hu2 := hu.trans (pow_le_pow_left₀ (norm_nonneg _) hnu 2)
  have hv2 := hv.trans (pow_le_pow_left₀ (norm_nonneg _) hnv 2)
  obtain ⟨hint, hb⟩ := actual_burning_core R H G FH hIu hu2 hIv hv2 hKsv haν
  rw [D.hPE]
  refine ⟨hint, hb.trans ?_⟩
  rw [burn_constant]

end ThermoBlowup
