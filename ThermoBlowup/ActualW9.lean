/-
Copyright (c) 2026. All rights reserved.

**Corollary `directv4:cor:239` for the weak (stable) row of the constructed family**: for all
large `β` the actual weak row (`WeakRowData`, `λ_s < 0`, `‖ψ_s‖ ≤ K_w(a + 1)¹⁸`) has
`‖C_r^*ψ_s‖² = ∫_0^∞ mE(-Re ŵ_u + L Re ŵ_v)² ≤ K_b(a + 1)¹¹⁰⁶/P_*(a)²`, i.e.
`‖C_r^*ψ_s‖ ≤ N(a)/P_*` (equivalently `≤ N(a)/P`, since `P ≍ P_*` up to powers of `a`).
-/
import ThermoBlowup.ActualW8
import ThermoBlowup.ActualW3
import ThermoBlowup.ActualB29

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

section WeakFamArith

/-- The weak eigenvalue in the scale of the amplitude `P`: from `|λ_s| ≤ 3a⁴/((1 - ν)P_s)`,
`P_s ≥ P_*/2 ≥ e^{a/2}/2` and `P ≤ 120a²e^{a/2}`, `|λ_s| ≤ (720/(1 - ν))(a + 1)⁶/P`. -/
lemma weak_lam_bound {a ν Ps P Pst lamS : ℝ} (ha : 1 ≤ a) (hν : ν < 1) (hPs0 : 0 < Ps)
    (hratio : |Ps / Pst - 1| ≤ 1 / 2) (hPst : exp (a / 2) ≤ Pst) (hP0 : 0 < P)
    (hPm : P * exp (-(a / 2)) ≤ 120 * a ^ 2) (hl : |lamS| ≤ 3 * a ^ 4 / ((1 - ν) * Ps)) :
    |lamS| ≤ 720 / (1 - ν) * (a + 1) ^ 6 / P := by
  have h1ν : 0 < 1 - ν := by linarith
  have hPst0 : 0 < Pst := lt_of_lt_of_le (exp_pos _) hPst
  have hr : 1 / 2 ≤ Ps / Pst := by have := (abs_le.mp hratio).1; linarith
  have hPs : Pst / 2 ≤ Ps := by
    rw [le_div_iff₀ hPst0] at hr; linarith
  have hPe : P ≤ 120 * a ^ 2 * exp (a / 2) := by
    have e : P * exp (-(a / 2)) * exp (a / 2) = P := by
      rw [mul_assoc, ← exp_add]; simp
    have := mul_le_mul_of_nonneg_right hPm (exp_pos (a / 2)).le
    linarith
  have hP240 : P ≤ 240 * a ^ 2 * Ps := by
    have h2 : exp (a / 2) ≤ 2 * Ps := by linarith
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 120 * a ^ 2)
    linarith
  refine hl.trans ?_
  rw [div_le_div_iff₀ (by positivity) hP0]
  have e : 720 / (1 - ν) * (a + 1) ^ 6 * ((1 - ν) * Ps) = 720 * (a + 1) ^ 6 * Ps := by
    field_simp
  rw [e]
  have k1 : 3 * a ^ 4 * P ≤ 3 * a ^ 4 * (240 * a ^ 2 * Ps) :=
    mul_le_mul_of_nonneg_left hP240 (by positivity)
  have k2 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
  have k3 : 720 * a ^ 6 * Ps ≤ 720 * (a + 1) ^ 6 * Ps := by
    apply mul_le_mul_of_nonneg_right _ hPs0.le
    linarith
  have e2 : 3 * a ^ 4 * (240 * a ^ 2 * Ps) = 720 * a ^ 6 * Ps := by ring
  linarith

/-- `P_*² ≤ 230400·a·P²` (from `P ≥ e^{a/2}/120` and `P_* ≤ 4√a e^{a/2}`). -/
lemma Pstar_sq_le {a P : ℝ} (ha : 1 ≤ a) (hm : 1 / 120 ≤ P * exp (-(a / 2))) :
    Pstar a ^ 2 ≤ 230400 * a * P ^ 2 := by
  have h2 := (Pstar_bounds ha).2
  have hP1 : exp (a / 2) ≤ 120 * P := by
    have e : P * exp (-(a / 2)) * exp (a / 2) = P := by
      rw [mul_assoc, ← exp_add]; simp
    have := mul_le_mul_of_nonneg_right hm (exp_pos (a / 2)).le
    linarith
  have hs0 : 0 ≤ √a := Real.sqrt_nonneg a
  have h3 : Pstar a ≤ 480 * √a * P := by
    have := mul_le_mul_of_nonneg_left hP1 (by positivity : (0 : ℝ) ≤ 4 * √a)
    linarith
  have hPs0 : 0 ≤ Pstar a := by
    have := (Pstar_bounds ha).1
    have : 0 ≤ √a * exp (a / 2) := by positivity
    linarith
  have h4 := pow_le_pow_left₀ hPs0 h3 2
  have e : (480 * √a * P) ^ 2 = 230400 * a * P ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
  linarith

/-- `finR` with `K_A = 0` as a constant times `(a + 1)⁶⁵`. -/
lemma finR_zero_eq (a Cq K KN : ℝ) :
    finR a Cq K 0 KN = 10 ^ 14 * ((1 + 0) * (1 + KN) ^ 2 * (1 + Cq) * (1 + K)) * (a + 1) ^ 65 := by
  have aux : ∀ c₁ c₂ c₃ c₄ X : ℝ,
      10 ^ 14 * c₁ * c₂ * c₃ * c₄ * X = 10 ^ 14 * (c₁ * c₂ * c₃ * c₄) * X := fun _ _ _ _ _ => by
    ring
  unfold finR
  exact aux _ _ _ _ _

lemma pow17_aux (c X : ℝ) : (c * X ^ 65) ^ 17 = c ^ 17 * X ^ 1105 := by
  rw [mul_pow, ← pow_mul]

lemma pow1106_aux (X : ℝ) : X ^ 1106 = X ^ 1105 * X := pow_succ X 1105

/-- The final constant for the weak row. -/
lemma weak_final_aux {T c Y P Ps a X : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c) (hY : 0 ≤ Y) (hP : 0 < P)
    (hPs : 0 < Ps) (haX : a ≤ X) (hPP : Ps ^ 2 ≤ 230400 * a * P ^ 2) :
    T * (c ^ 17 * Y) / P ^ 2 ≤ 230400 * T * c ^ 17 * (Y * X) / Ps ^ 2 := by
  have hP2 : 0 < P ^ 2 := by positivity
  have hPs2 : 0 < Ps ^ 2 := by positivity
  rw [div_le_div_iff₀ hP2 hPs2]
  have h1 : Ps ^ 2 ≤ 230400 * X * P ^ 2 := by
    refine hPP.trans ?_
    apply mul_le_mul_of_nonneg_right _ hP2.le
    linarith
  have hW : 0 ≤ T * c ^ 17 * Y := by positivity
  have := mul_le_mul_of_nonneg_left h1 hW
  have e1 : T * (c ^ 17 * Y) * Ps ^ 2 = T * c ^ 17 * Y * Ps ^ 2 := by ring
  have e2 : 230400 * T * c ^ 17 * (Y * X) * P ^ 2 = T * c ^ 17 * Y * (230400 * X * P ^ 2) := by
    ring
  rw [e1, e2]
  exact this

end WeakFamArith

variable {K K' : ℝ → ℝ → ℝ}

/-- **Corollary `directv4:cor:239` for the weak (stable) row of the constructed family.** -/
theorem weak_burning_family (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : pocketN0 ≤ N₀) :
    ∃ Kw : ℝ, 0 ≤ Kw ∧ ∃ Kb : ℝ, ∃ k : ℕ, ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamS : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
        WeakRowData K K' ν N₀ β hν1 hν2 ha P lamS φ ψ wu wv ∧
        ‖ψ‖ ≤ Kw * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 ∧ lamS < 0 ∧
        IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * P.E x *
          (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
            ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2)
          (Ioi 0) ∧
        ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * P.E x *
          (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
            ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2 ≤
          Kb * ((mZero K K' β ν).2.2.2.1 + 1) ^ k / Pstar (mZero K K' β ν).2.2.2.1 ^ 2 := by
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
      (eventually_poly_le_exp (1 + KS) (1 / 3) 6 (by norm_num)))
  obtain ⟨βA, hAβ⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF ⟨hν1, hν2.le⟩).eventually_ge_atTop (max a₀ (2 + 400 / (ν⁻¹ - 1))))
  refine ⟨Kw, hKw0, 230400 * (10 ^ 78 * (1 + clM10) * (1 + clM4) ^ 2 * (1 + KS) ^ 2) *
    (10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) ^ 17, 1106,
    max (max (max βW βH) (max βG βE)) βA, ?_⟩
  intro β hβ
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβW, hβH⟩, hβG, hβE'⟩, hβA⟩ := hβ
  obtain ⟨ha, P, lamS, φ, ψ, wu, wv, Ps, D, hψ, hlamS0, hPs0, hratio, hlamS⟩ := hW β hβW
  refine ⟨ha, P, lamS, φ, ψ, wu, wv, D, hψ, hlamS0, ?_⟩
  obtain ⟨Pd, H⟩ := hH β hβH ν hν1 hν2
  have G := hG β hβG ha P lamS φ ψ wu wv D
  have hAa : max a₀ (2 + 400 / (ν⁻¹ - 1)) ≤ (mZero K K' β ν).2.2.2.1 := hAβ β hβA
  have ha₀a : a₀ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_left _ _) hAa
  have haν : 2 + 400 / (ν⁻¹ - 1) ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_right _ _) hAa
  obtain ⟨⟨e1, e2⟩, e3⟩ := ha₀ _ ha₀a
  obtain ⟨hPbig, hPD⟩ := fin_thresholds H.hPa.1 e1 e2
  have hPd0 : 0 < Pd := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have hPS : (1 + KS) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 ≤ Pd := by
    have e : 1 / 3 * (mZero K K' β ν).2.2.2.1 = (mZero K K' β ν).2.2.2.1 / 3 := by ring
    rw [e] at e3
    exact e3.trans H.hPa.1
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
  rw [D.hPE]
  refine ⟨hint, hb.trans ?_⟩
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
