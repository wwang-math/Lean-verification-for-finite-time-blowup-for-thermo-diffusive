/-
Copyright (c) 2026. All rights reserved.

**Lemma `uc8:weakrow` and Corollary `directv4:cor:239` for the weak (stable) row of the
constructed family**: for all large `β`, the actual weak row (`WeakRowData`, `λ_s < 0`,
`‖ψ_s‖ ≤ K_w(a + 1)¹⁸`), with the profile scale `P` of `DirectHyp` (`P² = 2 max E/ν`) and the cuts
`x_c = x(-Z)`, `x_h = x(Z)` (`Z = 100 log P`), satisfies, with `N = K_n(a + 1)⁵²⁰`,
`|ψ_v| ≤ N`, `|ψ_u| ≤ N(m_ν/m + 1/(Pm))` on `[0, x_c]`; `|ψ_u| + |ψ_v| ≤ N`, `|ς| ≤ N/P` on
`[x_c, x_h]`; `|ψ_v| ≤ N(1 + x)`, `|ψ_u| ≤ N(1 + x)⁵` on `[x_h, ∞)`; and
`‖C_r^*ψ_s‖² ≤ K_b(a + 1)¹¹⁰⁶/P_*²`.
-/
import ThermoBlowup.ActualW11

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

lemma clNW_aux (A c X : ℝ) : A * (c * X ^ 65) ^ 8 = A * c ^ 8 * X ^ 520 := by
  rw [mul_pow, ← pow_mul]; ring

variable {K K' : ℝ → ℝ → ℝ}

/-- **Lemma `uc8:weakrow` and Corollary `directv4:cor:239` for the weak row of the constructed
family.** -/
theorem weak_row_family (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : pocketN0 ≤ N₀) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∃ Kw : ℝ, 0 ≤ Kw ∧ ∃ Kb Kn : ℝ, ∃ kb kn : ℕ, ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamS : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha) (Pd : ℝ),
        WeakRowData K K' ν N₀ β hν1 hν2 ha P lamS φ ψ wu wv ∧
        ‖ψ‖ ≤ Kw * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 ∧ lamS < 0 ∧
        DirectHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) Pd innerC0 Cq
          (profE K K' β ν (mZero K K' β ν))
          (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
          (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) ∧
        IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * P.E x *
          (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
            ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2)
          (Ioi 0) ∧
        ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * P.E x *
          (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
            ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2 ≤
          Kb * ((mZero K K' β ν).2.2.2.1 + 1) ^ kb / Pstar (mZero K K' β ν).2.2.2.1 ^ 2 ∧
        (∀ x ∈ Icc 0 (stripX Pd (-(100 * log Pd))),
          |(ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re| ≤
            Kn * ((mZero K K' β ν).2.2.2.1 + 1) ^ kn ∧
          |(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re| ≤
            Kn * ((mZero K K' β ν).2.2.2.1 + 1) ^ kn *
              (gw ((mZero K K' β ν).2.2.2.1 * (ν⁻¹ - 1)) x +
                1 / (Pd * gw (mZero K K' β ν).2.2.2.1 x))) ∧
        (∀ x ∈ Icc (stripX Pd (-(100 * log Pd))) (stripX Pd (100 * log Pd)),
          |(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re| +
            |(ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re| ≤
            Kn * ((mZero K K' β ν).2.2.2.1 + 1) ^ kn ∧
          |-(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
            ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re| ≤
            Kn * ((mZero K K' β ν).2.2.2.1 + 1) ^ kn / Pd) ∧
        (∀ x ≥ stripX Pd (100 * log Pd),
          |(ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re| ≤
            Kn * ((mZero K K' β ν).2.2.2.1 + 1) ^ kn * (1 + x) ∧
          |(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re| ≤
            Kn * ((mZero K K' β ν).2.2.2.1 + 1) ^ kn * (1 + x) ^ 5) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have h1ν : 0 < 1 - ν := by linarith
  obtain ⟨Kw, hKw0, βW, hW⟩ := weakRowData_exists hF hν1 hν2 hN₀
  obtain ⟨Cq, hCq, βH, hH⟩ := directHyp_family hF
  obtain ⟨βG, hG⟩ := weakRowGrowth_of_data hF (N₀ := N₀) hν1 hν2
  obtain ⟨Ksv, hKsv0, hKsv⟩ := strip_variation (ηh := 20) (by norm_num)
  obtain ⟨βE, hβE⟩ := scale_error_eventually (δ := 1 / 2) (by norm_num)
  set KS : ℝ := 720 / (1 - ν) with hKSdef
  have hKS0 : 0 ≤ KS := by positivity
  obtain ⟨a₀, ha₀⟩ := Filter.eventually_atTop.1
    (((eventually_poly_le_exp (10 ^ 40 * (1 + 0) * (1 + Cq)) (1 / 3) 30 (by norm_num)).and
      (eventually_poly_le_exp (clDbig Ksv Cq) (1 / 3) 12 (by norm_num))).and
      (eventually_poly_le_exp (2 * (1 + KS)) (1 / 3) 6 (by norm_num)))
  obtain ⟨βA, hAβ⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF ⟨hν1, hν2.le⟩).eventually_ge_atTop (max a₀ (2 + 400 / (ν⁻¹ - 1))))
  refine ⟨Cq, hCq, Kw, hKw0, 230400 * (10 ^ 78 * (1 + clM10) * (1 + clM4) ^ 2 * (1 + KS) ^ 2) *
    (10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) ^ 17,
    10 ^ 36 * (1 + clM4) * (1 + KS) ^ 2 * (10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) ^ 8,
    1106, 520, max (max (max βW βH) (max βG βE)) βA, ?_⟩
  intro β hβ
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβW, hβH⟩, hβG, hβE'⟩, hβA⟩ := hβ
  obtain ⟨ha, P, lamS, φ, ψ, wu, wv, Ps, D, hψ, hlamS0, hPs0, hratio, hlamS⟩ := hW β hβW
  obtain ⟨Pd, H⟩ := hH β hβH ν hν1 hν2
  refine ⟨ha, P, lamS, φ, ψ, wu, wv, Pd, D, hψ, hlamS0, H, ?_⟩
  have G := hG β hβG ha P lamS φ ψ wu wv D
  have hAa : max a₀ (2 + 400 / (ν⁻¹ - 1)) ≤ (mZero K K' β ν).2.2.2.1 := hAβ β hβA
  have ha₀a : a₀ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_left _ _) hAa
  have haν : 2 + 400 / (ν⁻¹ - 1) ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_right _ _) hAa
  obtain ⟨⟨e1, e2⟩, e3⟩ := ha₀ _ ha₀a
  obtain ⟨hPbig, hPD⟩ := fin_thresholds H.hPa.1 e1 e2
  have hPd0 : 0 < Pd := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have hPS2 : 2 * (1 + KS) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 ≤ Pd := by
    have e : 1 / 3 * (mZero K K' β ν).2.2.2.1 = (mZero K K' β ν).2.2.2.1 / 3 := by ring
    rw [e] at e3
    exact e3.trans H.hPa.1
  have hPS : (1 + KS) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 ≤ Pd := by
    have : 0 ≤ (1 + KS) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 := by
      have : 0 < (mZero K K' β ν).2.2.2.1 + 1 := by linarith
      positivity
    linarith
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith [H.ha]
  have hlS : |lamS| ≤ KS * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 / Pd := by
    have hPst : exp ((mZero K K' β ν).2.2.2.1 / 2) ≤ Pstar (mZero K K' β ν).2.2.2.1 := by
      have h1 := (Pstar_bounds ha1).1
      have hsa : 1 ≤ √(mZero K K' β ν).2.2.2.1 := by
        rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
      have := mul_le_mul_of_nonneg_right hsa (exp_pos ((mZero K K' β ν).2.2.2.1 / 2)).le
      linarith
    exact weak_lam_bound ha1 hν2 hPs0 ((hratio.trans (hβE β hβE'))) hPst hPd0 H.hm1.2 hlamS
  have hμ0 : 0 < famMu K K' ν β := lt_of_lt_of_le (by positivity) H.hμ.1
  have hA0 : 0 ≤ (mZero K K' β ν).2.2.2.1 + 1 := (add_pos ha one_pos).le
  have hψ19 : ‖ψ‖ ≤ Kw * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 := by
    refine hψ.trans (mul_le_mul_of_nonneg_left ?_ hKw0)
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have FH : FinHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) Pd Cq Ksv 0 Kw 0 ‖ψ‖ :=
    { ha := H.ha, hν1 := hν1, hν2 := hν2, hPa := H.hPa, hm1 := H.hm1, hμ := H.hμ,
      hCq := hCq.le, hK := hKsv0, hKA := le_rfl, hKN := hKw0,
      hlam := by simp,
      hNp0 := norm_nonneg _, hNp := hψ19,
      hPbig := hPbig, hPD := hPD }
  have R : RowODE (mZero K K' β ν).2.2.2.1 ν lamS (famMu K K' ν β)
      (profE K K' β ν (mZero K K' β ν))
      (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
      (fun x => (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
      (fun x => (ouRepD ha wu x).re)
      (fun x => (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
      (fun x => (ouRepD ha wv x).re) := by
    have R0 := weakRowODE_of_data D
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
  obtain ⟨hint, hb⟩ := weak_burning_core R H G FH hIu hu2 hIv hv2 hKsv haν hKS0 hPS hlS
  obtain ⟨hcold, hstrip, hhot⟩ :=
    weak_row_pointwise_core R H G FH hIu hu2 hIv hv2 hKsv haν hKS0 hPS2 hlS
  have hNW : clNW (mZero K K' β ν).2.2.2.1 Cq Ksv Kw KS =
      10 ^ 36 * (1 + clM4) * (1 + KS) ^ 2 *
        (10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) ^ 8 *
          ((mZero K K' β ν).2.2.2.1 + 1) ^ 520 := by
    unfold clNW; rw [finR_zero_eq]; exact clNW_aux _ _ _
  rw [hNW] at hcold hstrip hhot
  rw [D.hPE]
  refine ⟨hint, hb.trans ?_, hcold, hstrip, hhot⟩
  have hPP := Pstar_sq_le ha1 H.hm1.1
  have hPst0 : 0 < Pstar (mZero K K' β ν).2.2.2.1 :=
    lt_of_lt_of_le (mul_pos (Real.sqrt_pos.2 ha) (exp_pos _)) (Pstar_bounds ha1).1
  have hT0 : 0 ≤ 10 ^ 78 * (1 + clM10) * (1 + clM4) ^ 2 * (1 + KS) ^ 2 := by
    have := clM10_nonneg; have := clM4_nonneg; positivity
  have hc0 : 0 ≤ 10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv)) := by
    have := hCq.le; positivity
  have hR : finR (mZero K K' β ν).2.2.2.1 Cq Ksv 0 Kw ^ 17 =
      (10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) ^ 17 *
        ((mZero K K' β ν).2.2.2.1 + 1) ^ 1105 := by
    rw [finR_zero_eq]; exact pow17_aux _ _
  rw [hR, pow1106_aux]
  exact weak_final_aux (T := 10 ^ 78 * (1 + clM10) * (1 + clM4) ^ 2 * (1 + KS) ^ 2)
    (c := 10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) hT0 hc0
    (pow_nonneg hA0 _) hPd0 hPst0 (le_add_of_nonneg_right zero_le_one) hPP

end ThermoBlowup
