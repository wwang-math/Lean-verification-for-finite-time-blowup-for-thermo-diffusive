/-
Copyright (c) 2026. All rights reserved.

# Theorem `ampadjv4:theorem` with `c = ψ_u(0)`, and Corollary `ampoverlapv4:positive` as stated

`actual_decomp`/`ampAdjDecomp_holds` prove the decomposition `ψ = c⟨H₀, ·⟩ + J` with an
existential `c`; their proofs (through `lp_decomp`) take `c = ψ_u(0)(βν)/f(0)`, which is
`ψ_u(0)` since `f(0) = βν`. Here this choice is made explicit (`lp_decomp_explicit`,
`actual_decomp_explicit`, `ampAdjDecomp_explicit`, copies of the original proofs with the
explicit coefficient and the representer of `J`).
-/
import ThermoBlowup.ActualB23
import ThermoBlowup.AmpF0
import ThermoBlowup.AmpPointwise
import ThermoBlowup.FuelValueDeriv

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace ThermoBlowup

section LpDecompExplicit

variable {a : ℝ}

/-- `lp_decomp` with the explicit coefficient `c = ψ_u(0)(βν)/f(0)` and the representer of `J`. -/
theorem lp_decomp_explicit (ha : 0 < a) {ν β : ℝ} (hν : ν ≠ 0) (hβ : β ≠ 0) {f : ℝ → ℝ} (hf0 : f 0 ≠ 0)
    (wu wv : ouDomain ha)
    (ψ : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ)
    (hrep : ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
      ψ g = inner ℂ (wu : Lp ℂ 2 (ouMeasure a)) g.1 + inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) g.2)
    (hwu : star (wu : Lp ℂ 2 (ouMeasure a)) = wu) (hwv : star (wv : Lp ℂ 2 (ouMeasure a)) = wv)
    (h₀ : Lp ℂ 2 (ouMeasure a))
    (hh₀ : (h₀ : ℝ → ℂ) =ᵐ[ouMeasure a]
      (fun x => ((gw (a / ν) x / gw a x * (f x / (β * ν)) : ℝ) : ℂ)))
    {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hU : ∫ x in Ioi 0, gw a x * ((ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re -
      (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) 0).re * (f x / f 0) / hRat a ν x) ^ 2 ≤ T₁ ^ 2)
    (hV : ∫ x in Ioi 0, gw a x * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re ^ 2 ≤ T₂ ^ 2) :
    ∃ J : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ,
      (∀ g, ψ g = (((ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) 0).re * (β * ν) / f 0 : ℝ) : ℂ) *
        inner ℂ h₀ g.1 + J g) ∧
      (∀ g, J g = inner ℂ ((wu : Lp ℂ 2 (ouMeasure a)) -
          (((ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) 0).re * (β * ν) / f 0 : ℝ) : ℂ) • h₀) g.1 +
        inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) g.2) ∧ ‖J‖ ≤ T₁ + T₂ := by
  set u0 := (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) 0).re with hu0
  set c₀ := u0 * (β * ν) / f 0 with hc₀
  obtain ⟨J, hJ, hJn⟩ := decomp_clm ψ (wu : Lp ℂ 2 (ouMeasure a)) wv h₀ c₀ hrep
  refine ⟨J, hJ, fun g => ?_, hJn.trans (add_le_add ?_ ?_)⟩
  · have h1 := hJ g
    rw [hrep g] at h1
    rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal]
    linear_combination -h1
  · -- the fuel remainder
    have hrepu := real_rep ha wu hwu
    have hp : (((wu : Lp ℂ 2 (ouMeasure a)) - (c₀ : ℂ) • h₀ : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ)
        =ᵐ[ouMeasure a] fun x => (((ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re -
          c₀ * (gw (a / ν) x / gw a x * (f x / (β * ν))) : ℝ) : ℂ) := by
      filter_upwards [Lp.coeFn_sub (wu : Lp ℂ 2 (ouMeasure a)) ((c₀ : ℂ) • h₀),
        Lp.coeFn_smul (c₀ : ℂ) h₀, hrepu, hh₀] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
      push_cast; ring
    have hn := norm_sq_of_real_rep _ hp
    have hfun : ∀ x, c₀ * (gw (a / ν) x / gw a x * (f x / (β * ν))) =
        u0 * (f x / f 0) / hRat a ν x := by
      intro x
      have e1 : gw a x = gw (a * ν⁻¹) x * hRat a ν x := gw_eq_mul_hRat a ν x
      have e2 : a / ν = a * ν⁻¹ := div_eq_mul_inv a ν
      have hg := gw_pos (a * ν⁻¹) x
      have hg' : gw (a / ν) x ≠ 0 := (gw_pos _ x).ne'
      have hh := hRat_pos a ν x
      rw [hc₀, e1, e2]
      field_simp
    simp only [hfun] at hn
    apply norm_le_of_sq hT₁
    rw [hn]; exact hU
  · -- the temperature row
    have hrepv := real_rep ha wv hwv
    have hn := norm_sq_of_real_rep _ hrepv
    apply norm_le_of_sq hT₂
    rw [hn]; exact hV

end LpDecompExplicit

section Pointwise

set_option maxHeartbeats 4000000 in
/-- `actual_decomp` with the explicit coefficient `c = ψ_u(0)(βν)/f(0)`. -/
theorem actual_decomp_explicit {a : ℝ} (ha : 0 < a) {ν lam μ P Cq K KA KN β : ℝ} {E F f f' : ℝ → ℝ}
    (wu wv : ouDomain ha)
    (ψ : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ)
    (hrep : ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
      ψ g = inner ℂ (wu : Lp ℂ 2 (ouMeasure a)) g.1 + inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) g.2)
    (hwu : star (wu : Lp ℂ 2 (ouMeasure a)) = wu) (hwv : star (wv : Lp ℂ 2 (ouMeasure a)) = wv)
    (R : RowODE a ν lam μ E F (fun x => (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re)
      (fun x => (ouRepD ha wu x).re) (fun x => (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re)
      (fun x => (ouRepD ha wv x).re))
    (H : DirectHyp a ν μ P innerC0 Cq E F f f')
    (G : RowGrowth a ν (fun x => (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re)
      (fun x => (ouRepD ha wu x).re) (fun x => (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re)
      (fun x => (ouRepD ha wv x).re))
    (FH : FinHyp a ν μ P Cq K KA KN lam ‖ψ‖)
    (hK : ∀ (Z Rt : ℝ) (ς ς' r : ℝ → ℝ), 20 ≤ Z →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς (ς' η) η) →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς' (stripQ η * ς η + r η) η) →
      (∀ η ∈ Icc (-Z) Z, |r η| ≤ Rt) →
      ∀ η ∈ Icc (-Z) Z,
        |ς η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1 η| ≤
            K * (1 + η ^ 2) * (Rt + |ς Z| + |ς' Z|) ∧
        |ς' η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1' η| ≤
            K * (1 + |η|) * (Rt + |ς Z| + |ς' Z|))
    (hev3 : 4.8 * 10 ^ 7 * (1 + KA) * (a + 1) ^ 27 ≤ exp ((ν⁻¹ - 1) / 3 * a))
    (haν : 2 + 400 / (ν⁻¹ - 1) ≤ a) (hβ : β ≠ 0)
    (h₀ : Lp ℂ 2 (ouMeasure a))
    (hh₀ : (h₀ : ℝ → ℂ) =ᵐ[ouMeasure a]
      (fun x => ((gw (a / ν) x / gw a x * (f x / (β * ν)) : ℝ) : ℂ))) :
    ∃ J : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ,
      (∀ g, ψ g = (((ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) 0).re * (β * ν) / f 0 : ℝ) : ℂ) *
        inner ℂ h₀ g.1 + J g) ∧
      (∀ g, J g = inner ℂ ((wu : Lp ℂ 2 (ouMeasure a)) -
          (((ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) 0).re * (β * ν) / f 0 : ℝ) : ℂ) • h₀) g.1 +
        inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) g.2) ∧
      ‖J‖ ≤ 37335 * √clM2 * 10 ^ 70 * ((1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (1 + K)) ^ 5 *
        (a + 1) ^ 325 * (μ * Pstar a) := by
  obtain ⟨hIu, hu⟩ := re_sq_integral_le ha wu
  obtain ⟨hIv, hv⟩ := re_sq_integral_le ha wv
  obtain ⟨hnu, hnv⟩ := density_norm_le ψ _ _ hrep
  have hu2 := hu.trans (pow_le_pow_left₀ (norm_nonneg _) hnu 2)
  have hv2 := hv.trans (pow_le_pow_left₀ (norm_nonneg _) hnv 2)
  obtain ⟨hU, hV⟩ := actual_decomp_core R H G FH hIu hu2 hIv hv2 hK hev3 haν
  have hf0 : f 0 ≠ 0 := (H.henv 0 le_rfl).1.ne'
  have hν0 : ν ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) H.hν1)
  have hμ0 := FH.μ0
  have hP0 := FH.P0
  have hM0 : 0 ≤ √clM2 := Real.sqrt_nonneg _
  have hR0 : 0 ≤ finR a Cq K KA KN := le_trans zero_le_one FH.R_bounds.1
  have hT₁ : 0 ≤ 23535 * finR a Cq K KA KN ^ 4 * (μ * P) * √clM2 := by positivity
  have hT₂ : 0 ≤ 13800 * finR a Cq K KA KN ^ 4 * (μ * P) * √clM2 := by positivity
  obtain ⟨J, hJ, hJr, hJn⟩ :=
    lp_decomp_explicit ha hν0 hβ hf0 wu wv ψ hrep hwu hwv h₀ hh₀ hT₁ hT₂ hU hV
  exact ⟨J, hJ, hJr, hJn.trans (final_constant FH)⟩

end Pointwise

variable {K K' : ℝ → ℝ → ℝ}

/-- **Theorem `ampadjv4:theorem` for the constructed family, with the explicit coefficient**
`c = ψ_u(0)(βν)/f(0)` (the proof of `ampAdjDecomp_holds`). -/
theorem ampAdjDecomp_explicit (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∀ KA KN : ℝ, ∃ Kd : ℝ, ∃ k : ℕ, ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1)
      (P : CoupledProfile) (lamA : ℝ) (φ : (ouDomain ha).prod (ouDomain ha))
      (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
      AmpRowData K K' ν N₀ β hν1 hν2 ha P lamA φ ψ wu wv →
      ‖ψ‖ ≤ KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 →
      |lamA| ≤ KA * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * famMu K K' ν β →
      ∀ h₀ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
        (h₀ : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] (fun x =>
          ((gw ((mZero K K' β ν).2.2.2.1 / ν) x / gw (mZero K K' β ν).2.2.2.1 x *
            (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) : ℝ) : ℂ)) →
        ∃ J : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ,
          (∀ g, ψ g = (((ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re *
              (β * ν) / asmF K K' β ν (mZero K K' β ν) 0 : ℝ) : ℂ) * inner ℂ h₀ g.1 + J g) ∧
          (∀ g, J g = inner ℂ ((wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
              (((ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re *
                (β * ν) / asmF K K' β ν (mZero K K' β ν) 0 : ℝ) : ℂ) • h₀) g.1 +
            inner ℂ (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) g.2) ∧
          ‖J‖ ≤ Kd * ((mZero K K' β ν).2.2.2.1 + 1) ^ k *
            (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1) := by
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
      ((eventually_poly_le_exp (clDbig Ksv Cq) (1 / 3) 12 (by norm_num)).and
        (eventually_poly_le_exp (4.8 * 10 ^ 7 * (1 + KA')) ((ν⁻¹ - 1) / 3) 27 hL)))
  obtain ⟨βA, hAβ⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF ⟨hν1, hν2.le⟩).eventually_ge_atTop (max a₀ (2 + 400 / (ν⁻¹ - 1))))
  refine ⟨37335 * √clM2 * 10 ^ 70 * ((1 + KA') * (1 + KN') ^ 2 * (1 + Cq) * (1 + Ksv)) ^ 5, 325,
    max (max βH βG) (max βA 1), ?_⟩
  intro β hβ ha P lamA φ ψ wu wv D hψ hlam h₀ hh₀
  have hβH : βH ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβG : βG ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβA : βA ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβ1 : (1 : ℝ) ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨Ps, H⟩ := hH β hβH ν hν1 hν2
  have G := hG β hβG ha P lamA φ ψ wu wv D
  have hAa : max a₀ (2 + 400 / (ν⁻¹ - 1)) ≤ (mZero K K' β ν).2.2.2.1 := hAβ β hβA
  have ha₀a : a₀ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_left _ _) hAa
  have haν : 2 + 400 / (ν⁻¹ - 1) ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_right _ _) hAa
  obtain ⟨e1, e2, e3⟩ := ha₀ _ ha₀a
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
  have hβ0 : β ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hβ1)
  exact actual_decomp_explicit ha wu wv ψ D.hrep D.hwu D.hwv R H G FH hKsv e3 haν hβ0 h₀ hh₀

end ThermoBlowup
