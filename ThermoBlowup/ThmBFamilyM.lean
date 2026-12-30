/-
Copyright (c) 2026. All rights reserved.

**Theorem `directv4:thm:B` for the constructed family**, at every strip width `M ≥ 100`.

For fixed `ν ∈ [1/2, 1)` and `M ≥ 100` (the hot decay rate of the family is `c_f = 1/50`, and with
`c_f = 1/100` the paper's threshold is `M₀ = max{5, 2L + 2, 1/c_f} = 100`), for all large `β`, with
the true scale `P` (`νP²/2 = max E`) and the cut `Z = M log P`, every nonzero real left eigenrow
`ψ(𝓛U) = λψ(U)` of the realized operator with `|λ| ≤ a/16` (Hypothesis `directv4:hyp:E`) satisfies
(a), (b) and (c) with `N(a) = K_b(a + 1)^k`:

* (a) `‖C_r^*ψ‖ ≤ N(a)[|λ|‖ψ‖ + P^{-3/2}S + P^{1-M/2}‖ψ‖]` for every `S ≥ S_v`;
* (b) `S_v ≤ N(a)(P^{1/2} + |λ|)‖ψ‖` and `‖C_r^*ψ‖ ≤ N(a)(|λ| + P^{-1})‖ψ‖`;
* (c) for every fixed polynomial `N₀`, if `|λ - μ| ≤ N₀(a)μ` then `S_v ≤ N(a)μP‖ψ‖` and
  `‖C_r^*ψ‖ ≤ N(a)μ‖ψ‖`.

Here `S_v = sup_{ξ ≥ ξ₋}(1 + ξ)^{-1}|ψ_v(ξ)|` enters through the bounds `|ψ_v| ≤ S(1 + ξ)` on
`[ξ₋, ∞)`, and `‖C_r^*ψ‖² = ∫_0^∞ mE(-ψ_u + Lψ_v)²`.
-/
import ThermoBlowup.ThmBRowM
import ThermoBlowup.DirectRowsHot

open Real Set Filter Topology MeasureTheory ComplexConjugate

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `Pe^{-M log P/2} = P^{1-M/2}`. -/
lemma rpow_cut_half_eq {P M : ℝ} (hP : 0 < P) : P * exp (-(M * log P) / 2) = P ^ (1 - M / 2) := by
  rw [Real.rpow_def_of_pos hP, show log P * (1 - M / 2) = log P + (-(M * log P) / 2) by ring,
    Real.exp_add, Real.exp_log hP]

/-- `μ ≤ 10⁵a⁶/P` under `DirectHypM`. -/
lemma mu_le_of_hypM {Mc a ν μ P Cq : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') : μ ≤ 10 ^ 5 * a ^ 6 / P := by
  have hPl := P_large H.ha H.hPa.1
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hL1 : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith [H.hν2]
  have hrp : P ^ (-(1 / ν)) ≤ P ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  rw [Real.rpow_neg_one] at hrp
  have h1 : 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν)) ≤ 10 ^ 5 * a ^ 6 * P⁻¹ :=
    mul_le_mul_of_nonneg_left hrp (by positivity)
  rw [div_eq_mul_inv]
  linarith [H.hμ.2]

/-- **The Hyp-E rows of the constructed family at a general strip width**: for all large `β`, with
the true scale `P` and `DirectHypM` at `M`, every Hyp-E row has Riesz densities whose real parts
solve the real adjoint system and have the qualitative growth. -/
theorem hypE_setupM (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {M : ℝ}
    (hM : 10 ≤ M) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∃ P : ℝ,
      DirectHypM M (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) P innerC0 Cq
        (profE K K' β ν (mZero K K' β ν))
        (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
        (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) ∧
      (∃ ξm, 0 ≤ ξm ∧ profE K K' β ν (mZero K K' β ν) ξm = ν * P ^ 2 / 2) ∧
      ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lam : ℝ)
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        HypERow K K' ν β hν1 hν2 ha Pr lam ψ →
        ∃ wu wv : ouDomain ha, RowDensities ha ψ wu wv ∧
          RowODE (mZero K K' β ν).2.2.2.1 ν lam (famMu K K' ν β)
            (profE K K' β ν (mZero K K' β ν))
            (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
            (rowRe ha wu) (rowReD ha wu) (rowRe ha wv) (rowReD ha wv) ∧
          RowGrowth (mZero K K' β ν).2.2.2.1 ν (rowRe ha wu) (rowReD ha wu) (rowRe ha wv)
            (rowReD ha wv) := by
  obtain ⟨Cq, hCq, βH, hH⟩ := directHypM_family hF hM
  obtain ⟨βE, hE⟩ := eigenRowData_of_hypE hF hν1 hν2
  obtain ⟨βG, hG⟩ := rowGrowth_of_eigen hF hν1 hν2
  refine ⟨Cq, hCq, max (max βH βE) βG, fun β hβ => ?_⟩
  have hβH : βH ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβE : βE ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβG : βG ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨P, H, hscale, -⟩ := hH β hβH ν hν1 hν2
  refine ⟨P, H, hscale, fun ha Pr lam ψ hrow => ?_⟩
  obtain ⟨hPE, hPμ, hPF, hψe, hreal, hlam⟩ := hrow
  obtain ⟨wu, wv, D⟩ := hE β hβE ha Pr lam ψ hPE hPμ hPF hψe hreal hlam
  have G := hG β hβG ha Pr lam ψ wu wv D
  have R0 := rowODE_of_eigen D
  have hPF' : Pr.F = fun x =>
      profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0) :=
    funext D.hPF
  rw [D.hPE, D.hPμ, hPF'] at R0
  exact ⟨wu, wv, D.hrep, R0, G⟩

/-- The family-level setup shared by (a)–(c): for all large `β`, the scale relations and the Hyp-E
rows with their norms. -/
theorem thmB_family_setup (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {M : ℝ} (hM : 100 ≤ M) (D₁ : ℝ) (k₁ : ℕ) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∃ Ksv : ℝ, 0 ≤ Ksv ∧
      (∀ (Z Rt : ℝ) (ς ς' r : ℝ → ℝ), 20 ≤ Z →
        (∀ η ∈ Icc (-Z) Z, HasDerivAt ς (ς' η) η) →
        (∀ η ∈ Icc (-Z) Z, HasDerivAt ς' (stripQ η * ς η + r η) η) →
        (∀ η ∈ Icc (-Z) Z, |r η| ≤ Rt) →
        ∀ η ∈ Icc (-Z) Z,
          |ς η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1 η| ≤
              Ksv * (1 + η ^ 2) * (Rt + |ς Z| + |ς' Z|) ∧
          |ς' η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1' η| ≤
              Ksv * (1 + |η|) * (Rt + |ς Z| + |ς' Z|)) ∧
      ∃ β₀ : ℝ, ∀ β ≥ β₀, ∃ P : ℝ,
        DirectHypM M (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) P innerC0 Cq
          (profE K K' β ν (mZero K K' β ν))
          (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
          (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) ∧
        (∃ ξm, 0 ≤ ξm ∧ profE K K' β ν (mZero K K' β ν) ξm = ν * P ^ 2 / 2) ∧
        thmBD M Ksv Cq * ((mZero K K' β ν).2.2.2.1 + 1) ^ 12 ≤ P ∧
        10 ^ 40 * thmBY M Ksv Cq (mZero K K' β ν).2.2.2.1 ^ 20 ≤ P ∧
        2 + 400 / (ν⁻¹ - 1) ≤ (mZero K K' β ν).2.2.2.1 ∧
        D₁ * ((mZero K K' β ν).2.2.2.1 + 1) ^ k₁ ≤ P ∧
        ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lam : ℝ)
          (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
          HypERow K K' ν β hν1 hν2 ha Pr lam ψ →
          ∃ wu wv : ouDomain ha, RowDensities ha ψ wu wv ∧
            RowODE (mZero K K' β ν).2.2.2.1 ν lam (famMu K K' ν β)
              (profE K K' β ν (mZero K K' β ν))
              (fun x => profE K K' β ν (mZero K K' β ν) x *
                asmF K K' β ν (mZero K K' β ν) (max x 0))
              (rowRe ha wu) (rowReD ha wu) (rowRe ha wv) (rowReD ha wv) ∧
            RowGrowth (mZero K K' β ν).2.2.2.1 ν (rowRe ha wu) (rowReD ha wu) (rowRe ha wv)
              (rowReD ha wv) ∧
            IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * rowRe ha wu x ^ 2) (Ioi 0) ∧
            IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * rowRe ha wv x ^ 2) (Ioi 0) ∧
            ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * rowRe ha wu x ^ 2 ≤ ‖ψ‖ ^ 2 ∧
            ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * rowRe ha wv x ^ 2 ≤ ‖ψ‖ ^ 2 ∧
            |lam| ≤ (mZero K K' β ν).2.2.2.1 / 16 := by
  have hM10 : (10 : ℝ) ≤ M := by linarith
  obtain ⟨Cq, hCq, β₁, hS⟩ := hypE_setupM hF hν1 hν2 hM10
  obtain ⟨Ksv, hKsv0, hKsv⟩ := strip_variation (ηh := 20) (by norm_num)
  set W := (1 + clM10) * (1 + clM4) * M * (1 + Ksv) * (1 + Cq) with hWdef
  obtain ⟨a₀, ha₀⟩ := Filter.eventually_atTop.1
    ((((eventually_poly_le_exp (thmBD M Ksv Cq) (1 / 3) 12 (by norm_num)).and
      (eventually_poly_le_exp (10 ^ 40 * W ^ 20) (1 / 3) 20 (by norm_num))).and
      (eventually_ge_atTop (2 + 400 / (ν⁻¹ - 1)))).and
      (eventually_poly_le_exp D₁ (1 / 3) k₁ (by norm_num)))
  obtain ⟨β₂, hβ₂⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF ⟨hν1, hν2.le⟩).eventually_ge_atTop a₀)
  refine ⟨Cq, hCq, Ksv, hKsv0, hKsv, max β₁ β₂, fun β hβ => ?_⟩
  obtain ⟨P, H, hscale, hrows⟩ := hS β (le_trans (le_max_left _ _) hβ)
  have haa : a₀ ≤ (mZero K K' β ν).2.2.2.1 := hβ₂ β (le_trans (le_max_right _ _) hβ)
  obtain ⟨⟨⟨hD, hYb⟩, haν⟩, hD1⟩ := ha₀ _ haa
  have hPa := H.hPa.1
  have e3 : exp (1 / 3 * (mZero K K' β ν).2.2.2.1) = exp ((mZero K K' β ν).2.2.2.1 / 3) := by
    congr 1; ring
  rw [e3] at hD hYb hD1
  have hY : thmBY M Ksv Cq (mZero K K' β ν).2.2.2.1 = W * ((mZero K K' β ν).2.2.2.1 + 1) := by
    rw [hWdef]; rfl
  refine ⟨P, H, hscale, hD.trans hPa, ?_, haν, hD1.trans hPa, fun ha Pr lam ψ hrow => ?_⟩
  · rw [hY, mul_pow, ← mul_assoc]; exact hYb.trans hPa
  obtain ⟨wu, wv, hrep, R, G⟩ := hrows ha Pr lam ψ hrow
  obtain ⟨hnu, hnv⟩ := density_norm_le ψ _ _ hrep
  obtain ⟨hIu, hu2⟩ := re_sq_integral_le ha wu
  obtain ⟨hIv, hv2⟩ := re_sq_integral_le ha wv
  refine ⟨wu, wv, hrep, R, G, hIu, hIv,
    hu2.trans (pow_le_pow_left₀ (norm_nonneg _) hnu 2),
    hv2.trans (pow_le_pow_left₀ (norm_nonneg _) hnv 2), hrow.2.2.2.2.2⟩

set_option maxHeartbeats 2000000 in
/-- **Theorem `directv4:thm:B`(a), (b) for the constructed family** at every strip width
`M ≥ 100`: for fixed `ν ∈ [1/2, 1)` there are `K_b` and `β₀` such that for `β ≥ β₀`, with the true
scale `P`, every nonzero Hyp-E row `ψ` (densities `ψ_u = Re ŵ_u`, `ψ_v = Re ŵ_v`) satisfies, with
`N(a) = K_b(a + 1)^k` and `ξ₋ = 1 + (-M log P - c₀)/P`:
`(b)` `|ψ_v| ≤ N(a)(P^{1/2} + |λ|)‖ψ‖(1 + ξ)` on `[ξ₋, ∞)` (`k = 8`);
`(a)` for every `S` with `|ψ_v| ≤ S(1 + ξ)` on `[ξ₋, ∞)`:
`‖C_r^*ψ‖ ≤ N(a)[|λ|‖ψ‖ + P^{-3/2}S + P^{1-M/2}‖ψ‖]` (`k = 10`);
`(b)` `‖C_r^*ψ‖ ≤ N(a)(|λ| + P^{-1})‖ψ‖` (`k = 18`). -/
theorem directv4_thmB_family (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {M : ℝ} (hM : 100 ≤ M) :
    ∃ Kb : ℝ, 0 ≤ Kb ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∃ P : ℝ, 0 < P ∧
      (∀ x, 0 ≤ x → rowE K K' ν β x ≤ ν * P ^ 2 / 2) ∧
      (∃ ξm, 0 ≤ ξm ∧ rowE K K' ν β ξm = ν * P ^ 2 / 2) ∧
      ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lam : ℝ)
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        HypERow K K' ν β hν1 hν2 ha Pr lam ψ → ψ ≠ 0 →
        ∃ wu wv : ouDomain ha, RowDensities ha ψ wu wv ∧
          (∀ ξ ≥ 1 + (-(M * log P) - innerC0) / P, |rowRe ha wv ξ| ≤
            Kb * ((mZero K K' β ν).2.2.2.1 + 1) ^ 8 * (√P + |lam|) * ‖ψ‖ * (1 + ξ)) ∧
          (∀ S : ℝ, 0 ≤ S → (∀ ξ ≥ 1 + (-(M * log P) - innerC0) / P,
              |rowRe ha wv ξ| ≤ S * (1 + ξ)) →
            √(∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * rowE K K' ν β x *
                (-rowRe ha wu x + ν⁻¹ * rowRe ha wv x) ^ 2) ≤
              Kb * ((mZero K K' β ν).2.2.2.1 + 1) ^ 10 *
                (|lam| * ‖ψ‖ + S / (P * √P) + P ^ (1 - M / 2) * ‖ψ‖)) ∧
          √(∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * rowE K K' ν β x *
              (-rowRe ha wu x + ν⁻¹ * rowRe ha wv x) ^ 2) ≤
            Kb * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 * (|lam| + 1 / P) * ‖ψ‖ := by
  obtain ⟨Cq, hCq, Ksv, hKsv0, hKsv, β₀, hS⟩ := thmB_family_setup hF hν1 hν2 hM 0 0
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = (1 + clM10) * (1 + clM4) * M * (1 + Ksv) * (1 + Cq) :=
    ⟨_, rfl⟩
  have hM10 := clM10_nonneg
  have hM4 := clM4_nonneg
  have hW1 : 1 ≤ W := by
    have h1 : 1 ≤ (1 + clM10) * (1 + clM4) := by nlinarith
    have h2 : 1 ≤ (1 + clM10) * (1 + clM4) * M := by nlinarith
    have h3 : 1 ≤ (1 + clM10) * (1 + clM4) * M * (1 + Ksv) := by nlinarith
    rw [hWdef]; nlinarith
  have hW0 : 0 ≤ W := by linarith
  refine ⟨10 ^ 25 * W ^ 18, by positivity, β₀, fun β hβ => ?_⟩
  obtain ⟨P, H, hscale, hPbig, -, haν, -, hrows⟩ := hS β hβ
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
  refine ⟨P, hP0, fun x hx => (H.hE x hx).2, hscale, fun ha Pr lam ψ hrow hψ => ?_⟩
  obtain ⟨wu, wv, hrep, R, G, hIu, hIv, hu2, hv2, hlam⟩ := hrows ha Pr lam ψ hrow
  have hNp : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  obtain ⟨hb, -, ha', hb2⟩ := thmB_row R H G hIu hIv hNp hu2 hv2 hM hKsv0 hKsv hCq.le hlam haν
    hPbig
  have hY : thmBY M Ksv Cq (mZero K K' β ν).2.2.2.1 = W * ((mZero K K' β ν).2.2.2.1 + 1) := by
    rw [hWdef]; rfl
  have hA1 : 1 ≤ (mZero K K' β ν).2.2.2.1 + 1 := by linarith [H.ha]
  have hsP : 0 ≤ √P := Real.sqrt_nonneg _
  have hnorm := norm_nonneg ψ
  refine ⟨wu, wv, hrep, fun ξ hξ => ?_, fun S hS0 hSv => ?_, ?_⟩
  · have hξ0 : 0 ≤ 1 + ξ := by have := (xi_minus_factsM H).1; unfold stripX at this; linarith
    refine (hb ξ hξ).trans ?_
    rw [hY]
    have k : 3 * 10 ^ 7 * W ^ 8 ≤ 10 ^ 25 * W ^ 18 := by
      have : W ^ 8 ≤ W ^ 18 := pow_le_pow_right₀ hW1 (by norm_num)
      nlinarith [pow_nonneg hW0 8]
    calc 3 * 10 ^ 7 * (W * ((mZero K K' β ν).2.2.2.1 + 1)) ^ 8 * (√P + |lam|) * ‖ψ‖ * (1 + ξ) =
          (3 * 10 ^ 7 * W ^ 8) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 8 * (√P + |lam|) * ‖ψ‖ *
            (1 + ξ) := by ring
      _ ≤ (10 ^ 25 * W ^ 18) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 8 * (√P + |lam|) * ‖ψ‖ *
            (1 + ξ) := by gcongr
  · refine (ha' S hS0 hSv).trans ?_
    rw [hY, ← rpow_cut_half_eq hP0]
    have k : 10 ^ 17 * W ^ 10 ≤ 10 ^ 25 * W ^ 18 := by
      have : W ^ 10 ≤ W ^ 18 := pow_le_pow_right₀ hW1 (by norm_num)
      nlinarith [pow_nonneg hW0 10]
    have hT : 0 ≤ |lam| * ‖ψ‖ + S / (P * √P) + P * exp (-(M * log P) / 2) * ‖ψ‖ := by
      positivity
    calc 10 ^ 17 * (W * ((mZero K K' β ν).2.2.2.1 + 1)) ^ 10 *
          (|lam| * ‖ψ‖ + S / (P * √P) + P * exp (-(M * log P) / 2) * ‖ψ‖) =
          (10 ^ 17 * W ^ 10) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 10 *
            (|lam| * ‖ψ‖ + S / (P * √P) + P * exp (-(M * log P) / 2) * ‖ψ‖) := by ring
      _ ≤ (10 ^ 25 * W ^ 18) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 10 *
            (|lam| * ‖ψ‖ + S / (P * √P) + P * exp (-(M * log P) / 2) * ‖ψ‖) := by gcongr
  · refine hb2.trans (le_of_eq ?_)
    rw [hY]; ring

set_option maxHeartbeats 2000000 in
/-- **Theorem `directv4:thm:B`(c) for the constructed family** at every strip width `M ≥ 100`: for
fixed `ν ∈ [1/2, 1)` and every fixed polynomial `N₀(a) = c₀(a + 1)^{k₀}` there are `K_c` and `β₀`
such that for `β ≥ β₀`, every nonzero Hyp-E row with `|λ - μ| ≤ N₀(a)μ` satisfies
`S_v ≤ N(a)μP‖ψ‖` (`|ψ_v| ≤ K_c(a + 1)^{10+k₀}μP‖ψ‖(1 + ξ)` on `[ξ₋, ∞)`) and
`‖C_r^*ψ‖ ≤ K_c(a + 1)^{20+k₀}μ‖ψ‖`. -/
theorem directv4_thmB_c_family (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {M : ℝ} (hM : 100 ≤ M) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (k₀ : ℕ) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∃ P : ℝ, 0 < P ∧
      (∀ x, 0 ≤ x → rowE K K' ν β x ≤ ν * P ^ 2 / 2) ∧
      (∃ ξm, 0 ≤ ξm ∧ rowE K K' ν β ξm = ν * P ^ 2 / 2) ∧
      ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lam : ℝ)
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        HypERow K K' ν β hν1 hν2 ha Pr lam ψ → ψ ≠ 0 →
        |lam - famMu K K' ν β| ≤ c₀ * ((mZero K K' β ν).2.2.2.1 + 1) ^ k₀ * famMu K K' ν β →
        ∃ wu wv : ouDomain ha, RowDensities ha ψ wu wv ∧
          (∀ ξ ≥ 1 + (-(M * log P) - innerC0) / P, |rowRe ha wv ξ| ≤
            Kc * ((mZero K K' β ν).2.2.2.1 + 1) ^ (10 + k₀) * famMu K K' ν β * P * ‖ψ‖ *
              (1 + ξ)) ∧
          √(∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * rowE K K' ν β x *
              (-rowRe ha wu x + ν⁻¹ * rowRe ha wv x) ^ 2) ≤
            Kc * ((mZero K K' β ν).2.2.2.1 + 1) ^ (20 + k₀) * famMu K K' ν β * ‖ψ‖ := by
  obtain ⟨Cq, hCq, Ksv, hKsv0, hKsv, β₀, hS⟩ :=
    thmB_family_setup hF hν1 hν2 hM (10 ^ 5 * c₀) (k₀ + 6)
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = (1 + clM10) * (1 + clM4) * M * (1 + Ksv) * (1 + Cq) :=
    ⟨_, rfl⟩
  have hM10 := clM10_nonneg
  have hM4 := clM4_nonneg
  have hW1 : 1 ≤ W := by
    have h1 : 1 ≤ (1 + clM10) * (1 + clM4) := by nlinarith
    have h2 : 1 ≤ (1 + clM10) * (1 + clM4) * M := by nlinarith
    have h3 : 1 ≤ (1 + clM10) * (1 + clM4) * M * (1 + Ksv) := by nlinarith
    rw [hWdef]; nlinarith
  have hW0 : 0 ≤ W := by linarith
  refine ⟨3 * 10 ^ 41 * W ^ 20 * (1 + c₀), by positivity, β₀, fun β hβ => ?_⟩
  obtain ⟨P, H, hscale, hPbig, hPY, haν, hPc, hrows⟩ := hS β hβ
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
  refine ⟨P, hP0, fun x hx => (H.hE x hx).2, hscale, fun ha Pr lam ψ hrow hψ hℓ => ?_⟩
  obtain ⟨wu, wv, hrep, R, G, hIu, hIv, hu2, hv2, hlam⟩ := hrows ha Pr lam ψ hrow
  have hNp : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  obtain ⟨hμ0, -⟩ := mu_le_one_of_hypM H hM hKsv0 hCq.le hPbig
  have hA1 : 1 ≤ (mZero K K' β ν).2.2.2.1 + 1 := by linarith [H.ha]
  have hAk : 1 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ k₀ := one_le_pow₀ hA1
  obtain ⟨C₀, hC₀def⟩ : ∃ C₀ : ℝ, C₀ = c₀ * ((mZero K K' β ν).2.2.2.1 + 1) ^ k₀ := ⟨_, rfl⟩
  rw [← hC₀def] at hℓ
  have hC₀ : 0 ≤ C₀ := by rw [hC₀def]; exact mul_nonneg hc₀ (by linarith)
  have hC₀μ : C₀ * famMu K K' ν β ≤ 1 := by
    have h1 := mu_le_of_hypM H
    have ha6 : (mZero K K' β ν).2.2.2.1 ^ 6 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 :=
      pow_le_pow_left₀ (by linarith [H.ha]) (by linarith) 6
    calc C₀ * famMu K K' ν β ≤ C₀ * (10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 / P) :=
          mul_le_mul_of_nonneg_left h1 hC₀
      _ ≤ C₀ * (10 ^ 5 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 / P) := by gcongr
      _ = 10 ^ 5 * c₀ * ((mZero K K' β ν).2.2.2.1 + 1) ^ (k₀ + 6) / P := by
          rw [hC₀def, pow_add]; ring
      _ ≤ 1 := by rw [div_le_one hP0]; exact hPc
  obtain ⟨hSv, hCr⟩ := thmB_row_c R H G hIu hIv hNp hu2 hv2 hM hKsv0 hKsv hCq.le hlam haν hPbig
    hC₀ hℓ hC₀μ hPY
  have hY : thmBY M Ksv Cq (mZero K K' β ν).2.2.2.1 = W * ((mZero K K' β ν).2.2.2.1 + 1) := by
    rw [hWdef]; rfl
  have h1C : 1 + C₀ ≤ (1 + c₀) * ((mZero K K' β ν).2.2.2.1 + 1) ^ k₀ := by
    rw [hC₀def]; nlinarith
  have hnorm := norm_nonneg ψ
  have hμP : 0 ≤ famMu K K' ν β := hμ0
  refine ⟨wu, wv, hrep, fun ξ hξ => ?_, ?_⟩
  · have hξ0 : 0 ≤ 1 + ξ := by have := (xi_minus_factsM H).1; unfold stripX at this; linarith
    refine (hSv ξ hξ).trans ?_
    rw [hY]
    have k : 2 * 10 ^ 24 * W ^ 10 ≤ 3 * 10 ^ 41 * W ^ 20 := by
      have : W ^ 10 ≤ W ^ 20 := pow_le_pow_right₀ hW1 (by norm_num)
      nlinarith [pow_nonneg hW0 10]
    calc 2 * 10 ^ 24 * (W * ((mZero K K' β ν).2.2.2.1 + 1)) ^ 10 * (1 + C₀) * famMu K K' ν β *
          P * ‖ψ‖ * (1 + ξ) =
          (2 * 10 ^ 24 * W ^ 10) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 10 * (1 + C₀) *
            famMu K K' ν β * P * ‖ψ‖ * (1 + ξ) := by ring
      _ ≤ (3 * 10 ^ 41 * W ^ 20) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 10 *
            ((1 + c₀) * ((mZero K K' β ν).2.2.2.1 + 1) ^ k₀) * famMu K K' ν β * P * ‖ψ‖ *
              (1 + ξ) := by gcongr
      _ = 3 * 10 ^ 41 * W ^ 20 * (1 + c₀) * ((mZero K K' β ν).2.2.2.1 + 1) ^ (10 + k₀) *
            famMu K K' ν β * P * ‖ψ‖ * (1 + ξ) := by rw [pow_add]; ring
  · refine hCr.trans ?_
    rw [hY]
    calc 3 * 10 ^ 41 * (W * ((mZero K K' β ν).2.2.2.1 + 1)) ^ 20 * (1 + C₀) * famMu K K' ν β *
          ‖ψ‖ = (3 * 10 ^ 41 * W ^ 20) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 20 * (1 + C₀) *
            famMu K K' ν β * ‖ψ‖ := by ring
      _ ≤ (3 * 10 ^ 41 * W ^ 20) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 20 *
            ((1 + c₀) * ((mZero K K' β ν).2.2.2.1 + 1) ^ k₀) * famMu K K' ν β * ‖ψ‖ := by
          gcongr
      _ = 3 * 10 ^ 41 * W ^ 20 * (1 + c₀) * ((mZero K K' β ν).2.2.2.1 + 1) ^ (20 + k₀) *
            famMu K K' ν β * ‖ψ‖ := by rw [pow_add]; ring

end ThermoBlowup
