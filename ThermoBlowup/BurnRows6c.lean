/-
Copyright (c) 2026. All rights reserved.

# Track B, Part 6c: Compact Low-Frequency Prepared Band & High-Frequency Filtered Rows

This file proves the remaining two band theorems required to stitch the all-frequency frozen
filtered source kernels (Theorem `filteredkernelv4:theorem`, `BurnRows6.lean`):

1. **Section 1 (`PreCompactRowsFamily`)**:
   * `precompactv4_rows_family`: compact low-frequency prepared band on
     `{|Re z| ≤ γ a, |Im z| ≤ B a}` (`0 < ρ < 1/32`, `0 < γ < ρ/16`, `B > 1`) for `j = 0, 1, 2`.
     Uses `BurnRows3.prelowv4_theorem_family` twice — on `sphere 0 ρ` (giving the interior chart
     `cauchyRes R 0 (ρ a)` on `closedBall 0 (ρa/2)`) and on the compact scaled annulus
     `{|ζ.re| ≤ 2γ, ρ/8 ≤ ‖ζ‖ ≤ B + 1}` with small circle `ρ/16` — combined with
     `pocketv4_two_family` + `pocket_cluster_geometry` (`rieszP R 0 (ρ a) = rieszP R 0 (ρ/16 * a)`),
     `BurnRows5c.cauchyRes_filtered_cauchy_deriv_bounds`, and `BurnRows4.filtered_cauchy_deriv_bounds`.
2. **Section 2 (`HighFilteredFamily`)**:
   * `highv4_filtered_family` (**Proposition `highv4:filtered`**, paper lines 4421–4500):
     combines `HighInverseFamily.highv4_inverse_family` (`3600 P² ≤ |Im z|`, `|Re z| ≤ |Im z| / 4`)
     with `refCol_y0_pin_family`, `high_coefficients_family`, and Banach-valued Cauchy
     differentiation (`BurnRows4.filtered_cauchy_deriv_bounds`, `resolvent_cauchy_deriv_bounds`)
     on discs `closedBall z (|Im z| / 32)` to establish:
     - (`highv4:prepared-filter`) `‖∂_z^j M(z) g‖_{Y₀ × ℂ²} ≤ C N_Q N_g P^{-3/2} (P² / |Im z|)^{3/4} |Im z|^{-j}`;
     - (`highv4:burning-filter`) `‖∂_z^j M(z) (C_r h)‖_{Y₀ × ℂ²} ≤ C N_Q (P² / |Im z|)^{3/4} |Im z|^{-j} ‖h‖`;
     - (`highv4:burning-pin`) `‖∂_z^j [ℓ R(z) Q C_r h]‖ ≤ C N_Q P^{-1} (P² / |Im z|)^{3/4} |Im z|^{-j} ‖h‖`
     on the full high sector (`j = 0`) and on the vertical strip `|Re z| ≤ b a`, `8000 P² ≤ |Im z|`
     (`j = 0, 1, 2`), for any fixed `Q : X² →L[ℂ] X²` with `‖Q‖ ≤ N_Q`.
-/
import ThermoBlowup.BurnRows5
import ThermoBlowup.BurnRows6a3
import ThermoBlowup.HighInverseFamily

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real ComplexConjugate InnerProductSpace ENNReal Nat

namespace ThermoBlowup.BurnRows

open ThermoBlowup ThermoBlowup.R10

/-! ### Section 1: Compact low-frequency prepared band (`precompactv4_rows_family`) -/

section PreCompactRowsFamily

variable {K K' : ℝ → ℝ → ℝ}

/-- Compactness and avoidance of `{0, 1, 2}` for the scaled compact annulus
`{|ζ.re| ≤ 2γ, ρ/8 ≤ ‖ζ‖ ≤ B + 1}` when `0 < ρ < 1/32`, `0 < γ < ρ/16`. -/
private lemma compactAnnulus_isCompact_and_good {ρ B γ : ℝ} (hρ0 : 0 < ρ) (hρ32 : ρ < 1 / 32)
    (hγρ : γ < ρ / 16) :
    let 𝒵 : Set ℂ := {ζ : ℂ | |ζ.re| ≤ 2 * γ ∧ ρ / 8 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ B + 1}
    IsCompact 𝒵 ∧ ∀ ζ ∈ 𝒵, -(1 / 32 : ℝ) < ζ.re ∧ ζ ≠ 0 ∧ ζ ≠ 1 ∧ ζ ≠ 2 := by
  intro 𝒵
  have hcl : IsClosed 𝒵 :=
    (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  have hsub : 𝒵 ⊆ closedBall (0 : ℂ) (B + 1) := fun ζ hζ => by
    rw [mem_closedBall_zero_iff]; exact hζ.2.2
  refine ⟨(isCompact_closedBall (0 : ℂ) (B + 1)).of_isClosed_subset hcl hsub, fun ζ hζ => ?_⟩
  have hre_le : |ζ.re| ≤ 2 * γ := hζ.1
  have h2γ : 2 * γ < 1 / 256 := by linarith only [hγρ, hρ32]
  have hre_gt : -(1 / 32 : ℝ) < ζ.re := by
    have := (abs_le.mp hre_le).1; linarith only [this, h2γ]
  refine ⟨hre_gt, ?_, ?_, ?_⟩
  · intro h; have h1 := hζ.2.1; rw [h, norm_zero] at h1; linarith only [h1, hρ0]
  · intro h; rw [h, Complex.one_re, abs_one] at hre_le; linarith only [hre_le, h2γ]
  · intro h
    have h2 : (2 : ℂ).re = 2 := by norm_num
    rw [h, h2, abs_of_pos two_pos] at hre_le; linarith only [hre_le, h2γ]

set_option maxHeartbeats 3000000 in
/-- **Compact low-frequency prepared band** (used in Theorem `filteredkernelv4:theorem`, paper lines
14585–14600): for fixed `ν ∈ [1/2, 1)`, `B > 1`, `0 < ρ < 1/32`, `0 < γ < ρ/16`, `M > 0`,
prepared parameters `H ≥ 6, J ≥ 0, Kg ≥ 0, C_N ≥ 0, D_N ≥ 0`, and admissible `ω`:
for all sufficiently large `β`, `R_Q := SpecChain.reducedRes R (ρ * a)` is holomorphic on
`compactBoxOpen γ B a`, equals `R w * Q_c` on `compactBoxOpen γ B a ∩ nonEig 𝓛`, and for every
`z` with `|Re z| ≤ γ a, |Im z| ≤ B a`, `j ≤ 2`, and every prepared source `g`
(`R10.PreparedLow P H J Kg (C_N * a ^ D_N) g`), the filtered outputs `(W_z, k_z, v_z)` of
`f(w) = R_Q w g` satisfy:
* `R10.pairFormDomain ha (iteratedDeriv j Wf z)` and
* `‖∂_z^j Wf z‖_{Y₀} + ‖∂_z^j kf z‖ + ‖∂_z^j vf z‖ ≤ C_out * a ^ D_out / P * a ^ (-j)`. -/
theorem precompactv4_rows_family (hF : ColdFamily K K')
    {ν ρ B γ M H J Kg C_N D_N : ℝ} {ω : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hB : 1 < B) (hρ0 : 0 < ρ) (hρ32 : ρ < 1 / 32)
    (hγ0 : 0 < γ) (hγρ : γ < ρ / 16)
    (hM0 : 0 < M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg)
    (hCN0 : 0 ≤ C_N) (hDN0 : 0 ≤ D_N)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ C_out D_out β₀ : ℝ, 0 < C_out ∧ 0 ≤ D_out ∧
      ∀ β ≥ β₀,
        let y := mZero K K' β ν
        let a := y.2.2.2.1
        let P := Pstar a
        let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
        ∃ (ha : 0 < a) (Pr : CoupledProfile)
          (R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))),
          let hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
          let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
          let projC := rieszP R 0 (ρ * a)
          let Q_c := (1 : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
              (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) - projC
          let R_Q := SpecChain.reducedRes R (ρ * a)
          Pr.E = profE K K' β ν y ∧
          Pr.μ = mMu K ν a y.2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
          IsResolventOn 𝓛 (nonEig 𝓛) R ∧
          sphere (0 : ℂ) (ρ * a) ⊆ nonEig 𝓛 ∧
          R10.pinNormDenom ω P (asmW' K K' β ν y) ≠ 0 ∧
          R10.pairFormDomain ha Fa ∧
          DifferentiableOn ℂ R_Q (compactBoxOpen γ B a) ∧
          (∀ w ∈ compactBoxOpen γ B a, w ∈ nonEig 𝓛 → R_Q w = R w * Q_c) ∧
          ∀ z : ℂ, |z.re| ≤ γ * a → |z.im| ≤ B * a → ∀ j : ℕ, j ≤ 2 →
            ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
              R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
              let f : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) := fun w => R_Q w g
              let kf : ℂ → ℂ := fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (f w)
              let Wf : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
                fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (f w)
              let vf : ℂ → ℂ := fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (f w)
              R10.pairFormDomain ha (iteratedDeriv j Wf z) ∧
              R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) +
                ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
                C_out * a ^ D_out / P * a ^ (-(j : ℝ)) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  -- (1) `prelowv4_theorem_family` on `sphere 0 ρ` (interior chart on `closedBall 0 (ρa/2)`)
  have hSρ_c : IsCompact (sphere (0 : ℂ) ρ) := isCompact_sphere 0 ρ
  have hSρ_sub : ∀ ζ ∈ sphere (0 : ℂ) ρ, -(1 / 32 : ℝ) < ζ.re ∧ ζ ≠ 0 ∧ ζ ≠ 1 ∧ ζ ≠ 2 := by
    intro ζ hζ
    have hn : ‖ζ‖ = ρ := mem_sphere_zero_iff_norm.mp hζ
    refine ⟨by linarith only [neg_abs_le ζ.re, Complex.abs_re_le_norm ζ, hn, hρ32],
      fun h => by rw [h, norm_zero] at hn; linarith only [hn, hρ0],
      fun h => by rw [h, norm_one] at hn; linarith only [hn, hρ32],
      fun h => by rw [h, show ‖(2 : ℂ)‖ = 2 by norm_num] at hn; linarith only [hn, hρ32]⟩
  obtain ⟨_, _, _, _, C_in, D_in, _, _, _, _, hCin0, hDin0, β_in, hin_fam⟩ :=
    prelowv4_theorem_family hF hν1 hν2 hSρ_c hSρ_sub hρ0 hρ32 hM0.le hH6 hJ0 hKg0 hCN0 hDN0 hω hωs hd₀
  -- (2) `prelowv4_theorem_family` on compact annulus `𝒵_ann` with small circle `ρ / 16`
  obtain ⟨hAnn_c, hAnn_sub⟩ := compactAnnulus_isCompact_and_good (B := B) hρ0 hρ32 hγρ
  obtain ⟨δ_ann, C_Qa, C_pina, D_ann, _, _, hδ_ann, hCQa0, hCpina0, hDann0, _, _, β_ann, hann_fam⟩ :=
    prelowv4_theorem_family hF hν1 hν2 hAnn_c hAnn_sub (ρ := ρ / 16) (by positivity) (by linarith only [hρ32])
      hM0.le hH6 hJ0 hKg0 hCN0 hDN0 hω hωs hd₀
  -- (3) `prelowv4_theorem_family` on `sphere 0 (ρ / 16)` (small-circle contour bounds for exterior subtraction)
  have hSsm_c : IsCompact (sphere (0 : ℂ) (ρ / 16)) := isCompact_sphere 0 (ρ / 16)
  have hSsm_sub : ∀ ζ ∈ sphere (0 : ℂ) (ρ / 16), -(1 / 32 : ℝ) < ζ.re ∧ ζ ≠ 0 ∧ ζ ≠ 1 ∧ ζ ≠ 2 := by
    intro ζ hζ
    have hn : ‖ζ‖ = ρ / 16 := mem_sphere_zero_iff_norm.mp hζ
    refine ⟨by linarith only [neg_abs_le ζ.re, Complex.abs_re_le_norm ζ, hn, hρ32],
      fun h => by rw [h, norm_zero] at hn; linarith only [hn, hρ0],
      fun h => by rw [h, norm_one] at hn; linarith only [hn, hρ32],
      fun h => by rw [h, show ‖(2 : ℂ)‖ = 2 by norm_num] at hn; linarith only [hn, hρ32]⟩
  obtain ⟨δ_sm, C_Qsm, C_pinsm, D_sm, _, _, hδ_sm, hCQsm0, hCpinsm0, hDsm0, _, _, β_sm, hsm_fam⟩ :=
    prelowv4_theorem_family hF hν1 hν2 hSsm_c hSsm_sub (ρ := ρ / 16) (by positivity) (by linarith only [hρ32])
      hM0.le hH6 hJ0 hKg0 hCN0 hDN0 hω hωs hd₀
  -- (4) Central pocket geometry for `rieszP R 0 (ρ a) = rieszP R 0 ((ρ/16) a)`
  obtain ⟨β_pk, hpk⟩ :=
    pocketv4_two_family hF hν1 hν2 (N₀ := pocketN0) le_rfl (ρ := ρ) hρ0 hρ32.le (ε := 1 / 2) (by norm_num)
  obtain ⟨A_geom, _, hgeom⟩ :=
    pocket_cluster_geometry hν1 hν2 (N₀ := pocketN0) (by linarith [four_le_pocketN0]) (show 0 < ρ / 16 by positivity)
  let a_req : ℝ := max A_geom (max (16 * (B + 1)) 100)
  obtain ⟨β_a, ha_fam⟩ := family_a_mu_large hF a_req (μ₀ := 1) one_pos
  -- (5) `refCol_y0_pin_family` for `‖Fa‖_{Y₀} ≤ C_Fa P`
  obtain ⟨C_Fa, _, β_ref, hCFa0, _, href_fam⟩ :=
    refCol_y0_pin_family hF (M₁ := max M 1) hν1 hν2.le (le_max_right M 1) hω hωs hd₀
  -- Constants
  let c_d : ℝ := min (γ / 2) (ρ / 16)
  have hcd_pos : 0 < c_d := lt_min (by positivity) (by positivity)
  let C_ann : ℝ := C_Qa + C_pina
  let C_sm : ℝ := C_Qsm + C_pinsm
  let C_comb : ℝ := C_ann + C_sm
  have hCann0 : 0 ≤ C_ann := add_nonneg hCQa0 hCpina0
  have hCsm0 : 0 ≤ C_sm := add_nonneg hCQsm0 hCpinsm0
  have hCcomb0 : 0 ≤ C_comb := add_nonneg hCann0 hCsm0
  let C_filt_out : ℝ := (2 * C_comb + 4 * (B + 1) * C_Fa * C_comb) + 2 * C_comb + 2 * (B + 1) * C_comb
  let C_base : ℝ := max (4 * C_in) C_filt_out + 1
  have hCbase_pos : 0 < C_base := by
    dsimp only [C_base]
    have : 0 ≤ max (4 * C_in) C_filt_out := le_trans (by positivity) (le_max_left _ _)
    linarith only [this]
  let C_out : ℝ := (2 / min (c_d ^ 2) 1) * C_base
  have hCout_pos : 0 < C_out := mul_pos (div_pos two_pos (lt_min (by positivity) one_pos)) hCbase_pos
  let D_out : ℝ := max D_in (max D_ann D_sm + 1)
  have hDout_nn : 0 ≤ D_out := le_trans hDin0 (le_max_left _ _)
  let β₀ : ℝ := max (max (max β_in β_ann) (max β_sm β_pk)) (max β_ref β_a)
  refine ⟨C_out, D_out, β₀, hCout_pos, hDout_nn, fun β hβ => ?_⟩
  have hβ1 := (le_max_left _ _).trans hβ
  have hβ2 := (le_max_right _ _).trans hβ
  have hβ_in : β_in ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ1
  have hβ_ann : β_ann ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ1
  have hβ_sm : β_sm ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ1
  have hβ_pk : β_pk ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ1
  have hβ_ref : β_ref ≤ β := (le_max_left _ _).trans hβ2
  have hβ_a : β_a ≤ β := (le_max_right _ _).trans hβ2
  let y := mZero K K' β ν
  let a := y.2.2.2.1
  let P := Pstar a
  let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
  -- Instantiate upstream families
  obtain ⟨ha, Pr, R_in, _, _, _, _, hPE, hPμ, hPF, HR_in, hS_in, _, _, _, _, _, _, _, _,
    hpin_nz, hFa_dom, hin_pts⟩ := hin_fam β hβ_in
  obtain ⟨_, Pr_ann, R_ann, _, _, _, _, hPE_ann, hPμ_ann, hPF_ann, HR_ann, hS_sm_ann,
    _, _, _, _, _, _, _, _, _, _, hann_pts⟩ := hann_fam β hβ_ann
  obtain ⟨_, Pr_sm, R_sm, _, _, _, _, hPE_sm, hPμ_sm, hPF_sm, HR_sm, hS_sm_raw,
    _, _, _, _, _, _, _, _, _, _, hsm_pts⟩ := hsm_fam β hβ_sm
  obtain ⟨_, Pr_pk, R_pk, _, _, _, hPE_pk, hPμ_pk, hPF_pk, _, _, HR_pk, _, _, _, hS_z0_pk, _, hdistS_pk, _,
    _, hlamA_pk, _, hS_amp_pk, _, _, _, _, _, hcluster_pk⟩ := hpk β hβ_pk
  obtain ⟨_, _, _, _, ha5e4, hP16, _, _, _, _, _, _, _, _, _, _, _, hFa_y0_fn⟩ := href_fam β hβ_ref
  obtain ⟨ha_req, _, _⟩ := ha_fam β hβ_a ν ⟨hν1, hν2.le⟩
  -- Canonical coupled operator `𝓛` and holomorphic resolvent `R` on `Pr`
  let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  obtain ⟨R, HR, hRd, hRo, hRc_cpt⟩ := coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  -- Identify `R_in`, `R_ann`, `R_sm`, `R_pk` with `R`
  obtain ⟨h𝓛_in, hR_in_eq⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0 rfl rfl rfl HR_in HR
  have hPE_ann_eq : Pr_ann.E = Pr.E := hPE_ann.trans hPE.symm
  have hPμ_ann_eq : Pr_ann.μ = Pr.μ := hPμ_ann.trans hPμ.symm
  have hPF_ann_eq : Pr_ann.F = Pr.F := funext fun x => (hPF_ann x).trans (hPF x).symm
  obtain ⟨h𝓛_ann, hR_ann_eq⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0 hPE_ann_eq hPμ_ann_eq hPF_ann_eq HR_ann HR
  have hPE_sm_eq : Pr_sm.E = Pr.E := hPE_sm.trans hPE.symm
  have hPμ_sm_eq : Pr_sm.μ = Pr.μ := hPμ_sm.trans hPμ.symm
  have hPF_sm_eq : Pr_sm.F = Pr.F := funext fun x => (hPF_sm x).trans (hPF x).symm
  obtain ⟨h𝓛_sm, hR_sm_eq⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0 hPE_sm_eq hPμ_sm_eq hPF_sm_eq HR_sm HR
  have hPE_pk_eq : Pr_pk.E = Pr.E := hPE_pk.trans hPE.symm
  have hPμ_pk_eq : Pr_pk.μ = Pr.μ := hPμ_pk.trans hPμ.symm
  have hPF_pk_eq : Pr_pk.F = Pr.F := funext fun x => (hPF_pk x).trans (hPF x).symm
  obtain ⟨h𝓛_pk, _⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0 hPE_pk_eq hPμ_pk_eq hPF_pk_eq HR_pk HR
  -- Basic scales
  have ha1 : 1 ≤ a := by linarith only [ha5e4]
  have hP0 : 0 < P := by linarith only [hP16]
  have hP1 : 1 ≤ P := by linarith only [hP16]
  have hρa_pos : 0 < ρ * a := mul_pos hρ0 ha
  have hρ16a_pos : 0 < (ρ / 16) * a := by positivity
  have h2BaP : 2 * (B + 1) * a ≤ P := by
    have haB : 16 * (B + 1) ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha_req
    have hP_exp : Real.exp (a / 2) ≤ P := by
      have h1 := (Pstar_bounds ha1).1
      have h2 : (1 : ℝ) ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
      show Real.exp (a / 2) ≤ Pstar a
      nlinarith only [h1, h2, Real.exp_pos (a / 2)]
    have hsq := Real.pow_div_factorial_le_exp (a / 2) (by positivity) 2
    norm_num [Nat.factorial] at hsq
    have h1 : a ^ 2 / 8 ≤ P := by linarith only [hsq, hP_exp, show (a / 2) ^ 2 / 2 = a ^ 2 / 8 by ring]
    nlinarith only [haB, h1, ha]
  -- Spheres and `rieszP R 0 (ρ * a) = rieszP R 0 ((ρ / 16) * a)` via `rieszP_split`
  have hS_big : sphere (0 : ℂ) (ρ * a) ⊆ nonEig 𝓛 := fun w hw => by have := hS_in hw; rwa [h𝓛_in] at this
  have hS_small : sphere (0 : ℂ) ((ρ / 16) * a) ⊆ nonEig 𝓛 := fun w hw => by
    have := hS_sm_raw hw; rwa [h𝓛_sm] at this
  obtain ⟨hg1, hg2, hg3⟩ := hgeom a ((le_max_left _ _).trans ha_req)
  let c₁ : ℂ := pocketZ0 a ν
  let r₁ : ℝ := 1 / 4 * ‖c₁‖
  let r₂ : ℝ := 2 * a * pocketN0 / kumG (a / 2)
  have hr₂_pos : 0 < r₂ := by
    have hN4 : (0 : ℝ) < pocketN0 := by linarith [four_le_pocketN0]
    have hkum : 0 < kumG (a / 2) := kumG_pos (by positivity)
    positivity
  have hr₁_pos : 0 < r₁ := by dsimp only [r₁, c₁]; linarith only [hr₂_pos, hg3]
  have hS1_sub : sphere c₁ r₁ ⊆ nonEig 𝓛 := fun w hw => by have := hS_z0_pk hw; rwa [h𝓛_pk] at this
  have hS2_sub : sphere (0 : ℂ) r₂ ⊆ nonEig 𝓛 := fun w hw => by have := hS_amp_pk hw; rwa [h𝓛_pk] at this
  have hsplit_for : ∀ {r_c : ℝ}, (ρ / 16) * a ≤ r_c → r_c ≤ ρ * a →
      sphere (0 : ℂ) r_c ⊆ nonEig 𝓛 → rieszP R 0 r_c = rieszP R c₁ r₁ + rieszP R 0 r₂ :=
    fun {r_c} hrc_lo hrc_hi hSc => by
      have hrc_pos : 0 < r_c := lt_of_lt_of_le (by positivity) hrc_lo
      refine rieszP_split HR hRo hRd hRc_cpt hrc_pos hr₁_pos hr₂_pos hSc hS1_sub hS2_sub ?_ ?_ ?_ ?_
      · intro w hw
        rw [mem_closedBall, dist_eq_norm] at hw; rw [mem_ball_zero_iff]
        have htri : ‖w‖ ≤ ‖w - c₁‖ + ‖c₁‖ := by
          have := norm_add_le (w - c₁) c₁; simpa only [sub_add_cancel] using this
        dsimp only [r₁, c₁] at hw ⊢; linarith only [htri, hw, hg1, hrc_lo]
      · intro w hw
        rw [mem_closedBall_zero_iff] at hw; rw [mem_ball_zero_iff]
        dsimp only [r₂] at hw; linarith only [hw, hg2, hrc_lo]
      · rw [dist_zero_right]; dsimp only [r₁, r₂, c₁]; linarith only [hg3]
      · intro u lam hu hTu hdist
        rw [dist_zero_right] at hdist
        have hTu' : coupledOp ha hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) u =
            lam • (u : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
          have h1 := congrArg (fun L => L u) h𝓛_pk; exact h1.trans hTu
        rcases hcluster_pk u lam hu hTu' (lt_of_lt_of_le hdist hrc_hi) with rfl | rfl
        · exact Or.inl hdistS_pk
        · exact Or.inr (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hlamA_pk)
  have hP_eq : rieszP R 0 (ρ * a) = rieszP R 0 ((ρ / 16) * a) := by
    rw [hsplit_for (by nlinarith only [hρ0, ha]) le_rfl hS_big,
      hsplit_for le_rfl (by nlinarith only [hρ0, ha]) hS_small]
  -- Non-eigenvalue on `compactOutOpen ρ γ B a` from `hann_pts`
  have hOut_nonEig : ∀ w : ℂ, |w.re| ≤ 2 * γ * a → (ρ / 8) * a ≤ ‖w‖ → ‖w‖ ≤ (B + 1) * a →
      w ∈ nonEig 𝓛 := fun w h1 h2 h3 => by
    let ζ : ℂ := w / (a : ℂ)
    have haζ : (a : ℂ) * ζ = w := mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr ha.ne')
    have hζ_mem : ζ ∈ {ζ : ℂ | |ζ.re| ≤ 2 * γ ∧ ρ / 8 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ B + 1} := by
      dsimp only [ζ, Set.mem_ofPred_eq]
      have hre_div : (w / (a : ℂ)).re = w.re / a := Complex.div_ofReal_re w a
      have hn_div : ‖w / (a : ℂ)‖ = ‖w‖ / a := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      rw [hre_div, hn_div, abs_div, abs_of_pos ha]
      exact ⟨(div_le_iff₀ ha).mpr h1, (le_div_iff₀ ha).mpr h2, (div_le_iff₀ ha).mpr h3⟩
    have h0 : R10.PreparedLow P H J Kg (C_N * a ^ D_N) (0 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) :=
      ⟨⟨0, 0, continuousOn_const, continuousOn_const, Lp.coeFn_zero _ _ _, Lp.coeFn_zero _ _ _,
        fun _ _ => ⟨by simp; positivity, by simp; positivity⟩,
        fun x hx _ => by simp only [Pi.zero_apply, norm_zero]; positivity⟩,
       by simp; positivity, by simp; positivity⟩
    have hz_ann := ((hann_pts 0 h0).1 ζ (Metric.self_subset_thickening hδ_ann _ hζ_mem)).1
    rw [haζ, h𝓛_ann] at hz_ann
    exact hz_ann
  -- Holomorphicity of `R_Q := SpecChain.reducedRes R (ρ * a)` on `compactBoxOpen γ B a`
  let projC := rieszP R 0 (ρ * a)
  let Q_c := (1 : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) - projC
  let R_Q := SpecChain.reducedRes R (ρ * a)
  have hRc_big : ContinuousOn R (sphere (0 : ℂ) (ρ * a)) := hRd.continuousOn.mono hS_big
  have hRc_sm : ContinuousOn R (sphere (0 : ℂ) ((ρ / 16) * a)) := hRd.continuousOn.mono hS_small
  have hRQ_eqQ : ∀ w ∈ compactBoxOpen γ B a, w ∈ nonEig 𝓛 → R_Q w = R w * Q_c := fun w _ hwn =>
    SpecChain.reducedRes_eq_mul_Q HR hρa_pos hS_big hRc_big hwn
  have hRQ_diff : DifferentiableOn ℂ R_Q (compactBoxOpen γ B a) := by
    intro w hw
    by_cases hlt : ‖w‖ < ρ * a
    · have hw_ball : w ∈ ball (0 : ℂ) (ρ * a) := by simpa [mem_ball_zero_iff] using hlt
      have hev : R_Q =ᶠ[𝓝 w] cauchyRes R 0 (ρ * a) := by
        filter_upwards [isOpen_ball.mem_nhds hw_ball] with u hu
        have hun : ‖u‖ < ρ * a := by simpa [mem_ball_zero_iff] using hu
        simp only [R_Q, SpecChain.reducedRes, hun, ↓reduceIte]
      have hns : w ∉ sphere (0 : ℂ) (ρ * a) := by
        simp only [mem_sphere, dist_zero_right]; linarith only [hlt]
      exact ((differentiableAt_cauchyRes hρa_pos.le hRc_big hns).congr_of_eventuallyEq hev).differentiableWithinAt
    · push Not at hlt
      have hw_out : w ∈ compactOutOpen ρ γ B a := ⟨hw.1, by linarith only [hlt, hρa_pos], hw.2⟩
      have hev : R_Q =ᶠ[𝓝 w] fun u => R u * Q_c := by
        filter_upwards [(isOpen_compactOutOpen ρ γ B a).mem_nhds hw_out] with u hu
        exact hRQ_eqQ u ⟨hu.1, hu.2.2⟩ (hOut_nonEig u hu.1.le hu.2.1.le hu.2.2.le)
      have hwn : w ∈ nonEig 𝓛 := hOut_nonEig w hw_out.1.le hw_out.2.1.le hw_out.2.2.le
      have hdR : DifferentiableAt ℂ (fun u => R u * Q_c) w :=
        (hRd.differentiableAt (hRo.mem_nhds hwn)).mul_const Q_c
      exact (hdR.congr_of_eventuallyEq hev).differentiableWithinAt
  -- Reference column `Fa` bounds on `obsStrip P M`
  have hFa_y0 : R10.y0Norm ha Pr P M Fa ≤ C_Fa * P := by
    have hM1 := hFa_y0_fn Pr hPE
    unfold R10.y0Norm at hM1 ⊢
    have h1 := R10.stripSup_le (R10.stripSup_nonneg ha P (max M 1) Fa) fun x hx =>
      ⟨R10.norm_ouRep_fst_le_stripSup hP0 hFa_dom (R10.obsStrip_mono hP1 (le_max_left M 1) hx),
       R10.norm_ouRep_snd_le_stripSup hP0 hFa_dom (R10.obsStrip_mono hP1 (le_max_left M 1) hx)⟩
    linarith only [h1, hM1]
  have hFa_sup : R10.stripSup ha P M Fa ≤ C_Fa * P := by
    unfold R10.y0Norm at hFa_y0
    linarith only [hFa_y0, show 0 ≤ a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ by positivity]
  have hFa_SE : a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ ≤ C_Fa * P := by
    unfold R10.y0Norm at hFa_y0
    linarith only [hFa_y0, R10.stripSup_nonneg ha P M Fa]
  -- Transfer `cauchyRes` interior bounds (`closedBall 0 (ρa/2)`), annulus bounds, and small-circle bounds to `Pr, R`
  have hIn_filt : ∀ w ∈ closedBall (0 : ℂ) (ρ * a / 2),
      ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
        R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
        R10.stripSup ha P M (R10.filterW ha ω P (asmW' K K' β ν y) Fa w (cauchyRes R 0 (ρ * a) w g)) ≤
          C_in * a ^ D_in / P ∧
        a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
            (R10.filterW ha ω P (asmW' K K' β ν y) Fa w (cauchyRes R 0 (ρ * a) w g)).1‖ ≤
          C_in * a ^ D_in / P ∧
        ‖R10.filterK ha ω P (asmW' K K' β ν y) w (cauchyRes R 0 (ρ * a) w g)‖ ≤ C_in * a ^ D_in / P ∧
        ‖R10.filterV ha ω P (asmW' K K' β ν y) w (cauchyRes R 0 (ρ * a) w g)‖ ≤ C_in * a ^ D_in / P := by
    intro w hw g hg
    have hc_eq : cauchyRes R 0 (ρ * a) w = cauchyRes R_in 0 (ρ * a) w := by
      unfold cauchyRes; congr 1
      refine circleIntegral.integral_congr hρa_pos.le fun u hu => ?_
      rw [hR_in_eq u (hS_big hu)]
    have h1 := (hin_pts g hg).2.2 w hw
    rw [← hc_eq] at h1
    unfold R10.y0C2Norm R10.filterTriple R10.y0Norm at h1; dsimp only at h1
    have hs0 := R10.stripSup_nonneg ha P M (R10.filterW ha ω P (asmW' K K' β ν y) Fa w (cauchyRes R 0 (ρ * a) w g))
    have hE0 : 0 ≤ a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.filterW ha ω P (asmW' K K' β ν y) Fa w (cauchyRes R 0 (ρ * a) w g)).1‖ := by positivity
    have hk0 := norm_nonneg (R10.filterK ha ω P (asmW' K K' β ν y) w (cauchyRes R 0 (ρ * a) w g))
    have hv0 := norm_nonneg (R10.filterV ha ω P (asmW' K K' β ν y) w (cauchyRes R 0 (ρ * a) w g))
    exact ⟨by linarith only [h1, hE0, hk0, hv0], by linarith only [h1, hs0, hk0, hv0],
      by linarith only [h1, hs0, hE0, hv0], by linarith only [h1, hs0, hE0, hk0]⟩
  have hAnn_pt : ∀ w : ℂ, |w.re| ≤ 2 * γ * a → (ρ / 8) * a ≤ ‖w‖ → ‖w‖ ≤ (B + 1) * a →
      ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
        R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
        R10.pairFormDomain ha (R w g) ∧
        R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)) ≤ C_ann * a ^ D_ann / P ∧
        a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
            (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)).1‖ ≤ C_ann * a ^ D_ann / P ∧
        ‖R10.pinX ha ω P (asmW' K K' β ν y) (R w g)‖ ≤ C_ann * a ^ D_ann / P := by
    intro w h1 h2 h3 g hg
    let ζ : ℂ := w / (a : ℂ)
    have haζ : (a : ℂ) * ζ = w := mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr ha.ne')
    have hζ_mem : ζ ∈ {ζ : ℂ | |ζ.re| ≤ 2 * γ ∧ ρ / 8 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ B + 1} := by
      dsimp only [ζ, Set.mem_ofPred_eq]
      rw [Complex.div_ofReal_re, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
        abs_div, abs_of_pos ha]
      exact ⟨(div_le_iff₀ ha).mpr h1, (le_div_iff₀ ha).mpr h2, (div_le_iff₀ ha).mpr h3⟩
    obtain ⟨_, hdom, hsum⟩ := (hann_pts g hg).1 ζ (Metric.self_subset_thickening hδ_ann _ hζ_mem)
    rw [haζ, hR_ann_eq w (hOut_nonEig w h1 h2 h3)] at hdom hsum
    have hSE_eq : (Pr_ann.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr.SE.op :=
      profile_SE_eq hPE_ann_eq
    have hy0_eq : R10.y0Norm ha Pr_ann P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)) =
        R10.y0Norm ha Pr P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)) := by
      unfold R10.y0Norm; rw [hSE_eq]
    rw [hy0_eq] at hsum; unfold R10.y0Norm at hsum
    have hs0 := R10.stripSup_nonneg ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g))
    have hE0 : 0 ≤ a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)).1‖ := by positivity
    have hp0 := norm_nonneg (R10.pinX ha ω P (asmW' K K' β ν y) (R w g))
    exact ⟨hdom, by linarith only [hsum, hE0, hp0], by linarith only [hsum, hs0, hp0],
      by linarith only [hsum, hs0, hE0]⟩
  have hSm_pt : ∀ w ∈ sphere (0 : ℂ) ((ρ / 16) * a),
      ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
        R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
        R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)) ≤ C_sm * a ^ D_sm / P ∧
        a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
            (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)).1‖ ≤ C_sm * a ^ D_sm / P ∧
        ‖R10.pinX ha ω P (asmW' K K' β ν y) (R w g)‖ ≤ C_sm * a ^ D_sm / P := by
    intro w hw g hg
    let ζ : ℂ := w / (a : ℂ)
    have haζ : (a : ℂ) * ζ = w := mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr ha.ne')
    have hζ_mem : ζ ∈ sphere (0 : ℂ) (ρ / 16) := by
      rw [mem_sphere_zero_iff_norm]; dsimp only [ζ]
      rw [norm_div, mem_sphere_zero_iff_norm.mp hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      exact mul_div_cancel_right₀ (ρ / 16) ha.ne'
    obtain ⟨_, _, hsum⟩ := (hsm_pts g hg).1 ζ (Metric.self_subset_thickening hδ_sm _ hζ_mem)
    rw [haζ, hR_sm_eq w (hS_small hw)] at hsum
    have hSE_eq : (Pr_sm.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr.SE.op :=
      profile_SE_eq hPE_sm_eq
    have hy0_eq : R10.y0Norm ha Pr_sm P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)) =
        R10.y0Norm ha Pr P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)) := by
      unfold R10.y0Norm; rw [hSE_eq]
    rw [hy0_eq] at hsum; unfold R10.y0Norm at hsum
    have hs0 := R10.stripSup_nonneg ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g))
    have hE0 : 0 ≤ a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)).1‖ := by positivity
    have hp0 := norm_nonneg (R10.pinX ha ω P (asmW' K K' β ν y) (R w g))
    exact ⟨by linarith only [hsum, hE0, hp0], by linarith only [hsum, hs0, hp0],
      by linarith only [hsum, hs0, hE0]⟩
  -- Exponent inequalities
  let D_m : ℝ := max D_ann D_sm
  have hDm_nn : 0 ≤ D_m := hDann0.trans (le_max_left _ _)
  have hpow_le : ∀ {e₁ e₂ : ℝ}, e₁ ≤ e₂ → a ^ e₁ ≤ a ^ e₂ := fun h =>
    Real.rpow_le_rpow_of_exponent_le ha1 h
  have hpow_in : a ^ D_in ≤ a ^ D_out := hpow_le (le_max_left _ _)
  have hpow_ann : a ^ D_ann ≤ a ^ D_m := hpow_le (le_max_left _ _)
  have hpow_sm : a ^ D_sm ≤ a ^ D_m := hpow_le (le_max_right _ _)
  have hpow_m_out : a ^ D_m ≤ a ^ D_out := (hpow_le (by linarith)).trans (hpow_le (le_max_right _ _))
  have hpow_m1_out : a ^ D_m * a ≤ a ^ D_out := by
    rw [← Real.rpow_add_one ha.ne']; exact hpow_le (le_max_right _ _)
  -- Exterior filtered bounds on `compactOutOpen ρ γ B a`
  have hOut_filt : ∀ w ∈ compactOutOpen ρ γ B a,
      ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
        R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
        R10.stripSup ha P M (R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R w (Q_c g))) ≤
          (C_comb + 2 * (B + 1) * C_Fa * C_comb) * a ^ D_out / P ∧
        a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
            (R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R w (Q_c g))).1‖ ≤
          (C_comb + 2 * (B + 1) * C_Fa * C_comb) * a ^ D_out / P ∧
        ‖R10.filterK ha ω P (asmW' K K' β ν y) w (R w (Q_c g))‖ ≤ 2 * C_comb * a ^ D_out / P ∧
        ‖R10.filterV ha ω P (asmW' K K' β ν y) w (R w (Q_c g))‖ ≤ 2 * (B + 1) * C_comb * a ^ D_out / P := by
    intro w hw g hg
    have hwn : w ∈ nonEig 𝓛 := hOut_nonEig w hw.1.le hw.2.1.le hw.2.2.le
    have h2r_le : 2 * ((ρ / 16) * a) ≤ ‖w‖ := by linarith only [hw.2.1]
    have hw_out_sm : (ρ / 16) * a < dist w 0 := by rw [dist_zero_right]; linarith only [h2r_le, hρ16a_pos]
    have hQc_eq : R w (Q_c g) = R w g + cauchyRes R 0 ((ρ / 16) * a) w g := by
      have h1 : R w * Q_c = R w * (1 - rieszP R 0 ((ρ / 16) * a)) := by dsimp only [Q_c, projC]; rw [hP_eq]
      have h2 := resolvent_mul_one_sub_rieszP_out HR hρ16a_pos hS_small hRc_sm hw_out_sm hwn
      have h3 := congrArg (fun T => T g) (h1.trans h2)
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, add_apply] using h3
    obtain ⟨hU_dom, hU_s, hU_E, hU_p⟩ := hAnn_pt w hw.1.le hw.2.1.le hw.2.2.le g hg
    obtain ⟨hC_dom, hC_s, hC_E, _, hC_p⟩ :=
      cauchyRes_pinProj_out_bounds Pr ha hν1 hν2.le hν0 hP0 hω hωs hρ16a_pos HR hS_small hRc_sm hFa_dom
        (by positivity) (by positivity) (by positivity)
        (fun u hu => (hSm_pt u hu g hg).1) (fun u hu => (hSm_pt u hu g hg).2.1)
        (fun u hu => (hSm_pt u hu g hg).2.2) h2r_le
    have hw0 : 0 < ‖w‖ := by linarith only [hw.2.1, hρ16a_pos]
    have hfac1 : 2 * ((ρ / 16) * a) / ‖w‖ ≤ 1 := (div_le_one hw0).mpr h2r_le
    have hUQ_dom : R10.pairFormDomain ha (R w (Q_c g)) := by rw [hQc_eq]; exact hU_dom.add hC_dom
    have hQp_add : R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w (Q_c g)) =
        R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g) +
        R10.pinProj ha ω P (asmW' K K' β ν y) Fa (cauchyRes R 0 ((ρ / 16) * a) w g) := by
      rw [hQc_eq]; unfold R10.pinProj
      rw [R10.pinX_add hP0 hω hωs hU_dom.2 hC_dom.2, add_smul]; abel
    have hUQ_s : R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w (Q_c g))) ≤
        C_comb * a ^ D_m / P := by
      rw [hQp_add]
      have htri : R10.stripSup ha P M
            (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g) +
             R10.pinProj ha ω P (asmW' K K' β ν y) Fa (cauchyRes R 0 ((ρ / 16) * a) w g)) ≤
          R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)) +
          R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (cauchyRes R 0 ((ρ / 16) * a) w g)) :=
        R10.stripSup_add_le (M := M) hP0
          (hU_dom.sub (hFa_dom.smul (R10.pinX ha ω P (asmW' K K' β ν y) (R w g))))
          (hC_dom.sub (hFa_dom.smul (R10.pinX ha ω P (asmW' K K' β ν y) (cauchyRes R 0 ((ρ / 16) * a) w g))))
      have ht1 : R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)) ≤
          C_ann * a ^ D_m / P :=
        hU_s.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ann hCann0) hP0.le)
      have ht2 : R10.stripSup ha P M
          (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (cauchyRes R 0 ((ρ / 16) * a) w g)) ≤
          C_sm * a ^ D_m / P :=
        (hC_s.trans (mul_le_of_le_one_left (by positivity) hfac1)).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_sm hCsm0) hP0.le)
      dsimp only [C_comb]
      linarith only [htri, ht1, ht2,
        show (C_ann + C_sm) * a ^ D_m / P = C_ann * a ^ D_m / P + C_sm * a ^ D_m / P by ring]
    have hUQ_E : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w (Q_c g))).1‖ ≤ C_comb * a ^ D_m / P := by
      rw [hQp_add, Prod.fst_add, map_add]
      have htri := (mul_le_mul_of_nonneg_left
        (norm_add_le
          ((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
            (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)).1)
          ((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
            (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (cauchyRes R 0 ((ρ / 16) * a) w g)).1))
        (Real.rpow_nonneg ha.le (-(1 / 4 : ℝ)))).trans_eq (mul_add _ _ _)
      have ht1 : a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
            (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)).1‖ ≤ C_ann * a ^ D_m / P :=
        hU_E.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ann hCann0) hP0.le)
      have ht2 : a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
            (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (cauchyRes R 0 ((ρ / 16) * a) w g)).1‖ ≤
          C_sm * a ^ D_m / P :=
        (hC_E.trans (mul_le_of_le_one_left (by positivity) hfac1)).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_sm hCsm0) hP0.le)
      dsimp only [C_comb]
      linarith only [htri, ht1, ht2,
        show (C_ann + C_sm) * a ^ D_m / P = C_ann * a ^ D_m / P + C_sm * a ^ D_m / P by ring]
    have hUQ_p : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R w (Q_c g))‖ ≤ C_comb * a ^ D_m / P := by
      rw [hQc_eq, R10.pinX_add hP0 hω hωs hU_dom.2 hC_dom.2]
      have ht1 : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R w g)‖ ≤ C_ann * a ^ D_m / P :=
        hU_p.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ann hCann0) hP0.le)
      have ht2 : ‖R10.pinX ha ω P (asmW' K K' β ν y) (cauchyRes R 0 ((ρ / 16) * a) w g)‖ ≤
          C_sm * a ^ D_m / P :=
        (hC_p.trans (mul_le_of_le_one_left (by positivity) hfac1)).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_sm hCsm0) hP0.le)
      dsimp only [C_comb]
      linarith only [norm_add_le (R10.pinX ha ω P (asmW' K K' β ν y) (R w g))
        (R10.pinX ha ω P (asmW' K K' β ν y) (cauchyRes R 0 ((ρ / 16) * a) w g)), ht1, ht2,
        show (C_ann + C_sm) * a ^ D_m / P = C_ann * a ^ D_m / P + C_sm * a ^ D_m / P by ring]
    obtain ⟨hwP_den, hwP_ne, hwP_rat⟩ := compact_box_shift_lower hP0 h2BaP ⟨hw.1, hw.2.2⟩
    have hk_bd : ‖R10.filterK ha ω P (asmW' K K' β ν y) w (R w (Q_c g))‖ ≤ 2 * C_comb * a ^ D_m / P := by
      unfold R10.filterK; rw [norm_mul]
      calc ‖(P : ℂ) / (w + (P : ℂ))‖ * ‖R10.pinX ha ω P (asmW' K K' β ν y) (R w (Q_c g))‖
          ≤ 2 * (C_comb * a ^ D_m / P) := mul_le_mul hwP_rat hUQ_p (norm_nonneg _) zero_le_two
        _ = 2 * C_comb * a ^ D_m / P := by ring
    have hv_bd : ‖R10.filterV ha ω P (asmW' K K' β ν y) w (R w (Q_c g))‖ ≤
        2 * (B + 1) * C_comb * a ^ D_out / P := by
      unfold R10.filterV; rw [norm_mul]
      calc ‖w‖ * ‖R10.filterK ha ω P (asmW' K K' β ν y) w (R w (Q_c g))‖
          ≤ ((B + 1) * a) * (2 * C_comb * a ^ D_m / P) :=
            mul_le_mul hw.2.2.le hk_bd (norm_nonneg _) (by positivity)
        _ = 2 * (B + 1) * C_comb * (a ^ D_m * a) / P := by ring
        _ ≤ 2 * (B + 1) * C_comb * a ^ D_out / P :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_m1_out (by positivity)) hP0.le
    have hcoeff_bd : ‖(w / (w + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R w (Q_c g))‖ * (C_Fa * P) ≤
        2 * (B + 1) * C_Fa * C_comb * a ^ D_out / P := by
      rw [norm_mul, norm_div]
      have hw_rat : ‖w‖ / ‖w + (P : ℂ)‖ ≤ 2 * (B + 1) * a / P := by
        calc ‖w‖ / ‖w + (P : ℂ)‖ ≤ ((B + 1) * a) / (P / 2) :=
              div_le_div₀ (by positivity) hw.2.2.le (by positivity) hwP_den
          _ = 2 * (B + 1) * a / P := by field_simp [hP0.ne']
      calc ‖w‖ / ‖w + (P : ℂ)‖ * ‖R10.pinX ha ω P (asmW' K K' β ν y) (R w (Q_c g))‖ * (C_Fa * P)
          ≤ (2 * (B + 1) * a / P) * (C_comb * a ^ D_m / P) * (C_Fa * P) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hw_rat hUQ_p (norm_nonneg _) (by positivity)) (by positivity)
        _ = 2 * (B + 1) * C_Fa * C_comb * (a ^ D_m * a) / P := by field_simp [hP0.ne']
        _ ≤ 2 * (B + 1) * C_Fa * C_comb * a ^ D_out / P :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_m1_out (by positivity)) hP0.le
    have hWs : R10.stripSup ha P M (R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R w (Q_c g))) ≤
        (C_comb + 2 * (B + 1) * C_Fa * C_comb) * a ^ D_out / P := by
      rw [R10.filterW_eq_pinProj_add hwP_ne]
      have htri : R10.stripSup ha P M
            (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w (Q_c g)) +
              ((w / (w + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R w (Q_c g))) • Fa) ≤
          R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w (Q_c g))) +
          R10.stripSup ha P M
            (((w / (w + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R w (Q_c g))) • Fa) :=
        R10.stripSup_add_le (M := M) hP0
          (hUQ_dom.sub (hFa_dom.smul (R10.pinX ha ω P (asmW' K K' β ν y) (R w (Q_c g)))))
          (hFa_dom.smul ((w / (w + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R w (Q_c g))))
      have hsm : R10.stripSup ha P M
            (((w / (w + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R w (Q_c g))) • Fa) ≤
          ‖(w / (w + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R w (Q_c g))‖ *
            R10.stripSup ha P M Fa :=
        R10.stripSup_smul_le (M := M) hP0
          ((w / (w + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R w (Q_c g))) hFa_dom
      have ht1 := hUQ_s.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_m_out hCcomb0) hP0.le)
      have ht2 := (mul_le_mul_of_nonneg_left hFa_sup (norm_nonneg _)).trans hcoeff_bd
      linarith only [htri, hsm, ht1, ht2,
        show (C_comb + 2 * (B + 1) * C_Fa * C_comb) * a ^ D_out / P =
          C_comb * a ^ D_out / P + 2 * (B + 1) * C_Fa * C_comb * a ^ D_out / P by ring]
    have hWE : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R w (Q_c g))).1‖ ≤
        (C_comb + 2 * (B + 1) * C_Fa * C_comb) * a ^ D_out / P := by
      rw [R10.filterW_eq_pinProj_add hwP_ne, Prod.fst_add, Prod.smul_fst, map_add, map_smul]
      have h1 := norm_add_le
        ((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w (Q_c g))).1)
        (((w / (w + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R w (Q_c g))) •
          (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1)
      rw [norm_smul] at h1
      have htri := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ha.le (-(1 / 4 : ℝ)))
      have ht1 := hUQ_E.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_m_out hCcomb0) hP0.le)
      have ht2 := (mul_le_mul_of_nonneg_left hFa_SE (norm_nonneg _)).trans hcoeff_bd
      linarith only [htri, ht1, ht2,
        show a ^ (-(1 / 4 : ℝ)) *
            (‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
              (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w (Q_c g))).1‖ +
            ‖(w / (w + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R w (Q_c g))‖ *
              ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖) =
          a ^ (-(1 / 4 : ℝ)) *
            ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
              (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w (Q_c g))).1‖ +
          ‖(w / (w + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R w (Q_c g))‖ *
            (a ^ (-(1 / 4 : ℝ)) *
              ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖) by ring,
        show (C_comb + 2 * (B + 1) * C_Fa * C_comb) * a ^ D_out / P =
          C_comb * a ^ D_out / P + 2 * (B + 1) * C_Fa * C_comb * a ^ D_out / P by ring]
    exact ⟨hWs, hWE, hk_bd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_m_out (by positivity)) hP0.le),
      hv_bd⟩
  -- Assemble the full compact prepared band theorem using the two-chart Cauchy discs
  refine ⟨ha, Pr, R, hPE, hPμ, hPF, HR, hS_big, hpin_nz, hFa_dom, hRQ_diff, hRQ_eqQ,
    fun z hre him j hj g hg => ?_⟩
  obtain ⟨_, _, hcase_in, hcase_out⟩ := compact_strip_disc_geom hρ0 hρ32.le hB hγ0 hγρ ha hre him
  let rd : ℝ := c_d * a
  have hrd : 0 < rd := mul_pos hcd_pos ha
  have hcau := compact_cauchy_factor_le hcd_pos ha1 hj
  by_cases hsmall : ‖z‖ ≤ (ρ / 4) * a
  · -- Inner chart: `closedBall z rd ⊆ closedBall 0 (ρa/2) ⊆ ball 0 (ρa)`
    obtain ⟨hball_half, hball_big⟩ := hcase_in hsmall
    have hz_in : z ∈ ball (0 : ℂ) (ρ * a) := hball_big (mem_closedBall_self hrd.le)
    have hf_ev : (fun w => R_Q w g) =ᶠ[𝓝 z] fun w => cauchyRes R 0 (ρ * a) w g := by
      filter_upwards [isOpen_ball.mem_nhds hz_in] with w hw
      have hwn : ‖w‖ < ρ * a := by simpa [mem_ball_zero_iff] using hw
      simp only [R_Q, SpecChain.reducedRes, hwn, ↓reduceIte]
    have hPne_ball : ∀ w ∈ ball (0 : ℂ) (ρ * a), w + (P : ℂ) ≠ 0 := fun w hw => by
      have hwn : ‖w‖ < ρ * a := by simpa [mem_ball_zero_iff] using hw
      have hden : P / 2 ≤ ‖w + (P : ℂ)‖ := by
        have ht := norm_sub_norm_le (P : ℂ) (-w)
        rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0, add_comm] at ht
        nlinarith only [ht, hwn, hρ32, hB, h2BaP, ha]
      exact norm_pos_iff.mp (by linarith only [hden, hP0])
    obtain ⟨hWdom, _, _, _, _, _, hWsum⟩ :=
      cauchyRes_filtered_cauchy_deriv_bounds Pr ha hν1 hν2.le hν0 hP0 hω hωs hρa_pos hrd HR hS_big hRc_big
        hPne_ball hFa_dom hball_big
        (B_Wsup := C_in * a ^ D_in / P) (B_WE := C_in * a ^ D_in / P)
        (B_k := C_in * a ^ D_in / P) (B_v := C_in * a ^ D_in / P)
        (by positivity) (by positivity) (by positivity) (by positivity)
        (fun w hw => (hIn_filt w (hball_half (sphere_subset_closedBall hw)) g hg).1)
        (fun w hw => (hIn_filt w (hball_half (sphere_subset_closedBall hw)) g hg).2.1)
        (fun w hw => (hIn_filt w (hball_half (sphere_subset_closedBall hw)) g hg).2.2.1)
        (fun w hw => (hIn_filt w (hball_half (sphere_subset_closedBall hw)) g hg).2.2.2) j
    have hWev : (fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R_Q w g)) =ᶠ[𝓝 z]
        fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (cauchyRes R 0 (ρ * a) w g) :=
      hf_ev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
    have hkev : (fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (R_Q w g)) =ᶠ[𝓝 z]
        fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (cauchyRes R 0 (ρ * a) w g) :=
      hf_ev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
    have hvev : (fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (R_Q w g)) =ᶠ[𝓝 z]
        fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (cauchyRes R 0 (ρ * a) w g) :=
      hf_ev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
    dsimp only [R_Q, P, Fa, a, y] at hWev hkev hvev
    dsimp only
    rw [hWev.iteratedDeriv_eq, hkev.iteratedDeriv_eq, hvev.iteratedDeriv_eq]
    refine ⟨hWdom, ?_⟩
    have h4in : 4 * C_in ≤ C_base := by
      dsimp only [C_base]; linarith only [le_max_left (4 * C_in) C_filt_out]
    calc R10.y0Norm ha Pr P M _ + ‖_‖ + ‖_‖
        ≤ ((j.factorial : ℝ) / rd ^ j) * (4 * C_in * a ^ D_in / P) := by
          linarith only [hWsum, show (j.factorial : ℝ) * (C_in * a ^ D_in / P + C_in * a ^ D_in / P +
            C_in * a ^ D_in / P + C_in * a ^ D_in / P) / rd ^ j =
            ((j.factorial : ℝ) / rd ^ j) * (4 * C_in * a ^ D_in / P) by ring]
      _ ≤ ((2 / min (c_d ^ 2) 1) * a ^ (-(j : ℝ))) * (C_base * a ^ D_out / P) :=
          mul_le_mul hcau
            (div_le_div_of_nonneg_right (mul_le_mul h4in hpow_in (Real.rpow_nonneg ha.le _) hCbase_pos.le) hP0.le)
            (by positivity) (by positivity)
      _ = C_out * a ^ D_out / P * a ^ (-(j : ℝ)) := by dsimp only [C_out]; ring
  · -- Outer chart: `closedBall z rd ⊆ compactOutOpen ρ γ B a`
    push Not at hsmall
    have hball_out := hcase_out hsmall
    have hUopen := isOpen_compactOutOpen ρ γ B a
    have hUn : compactOutOpen ρ γ B a ⊆ nonEig 𝓛 := fun w hw => hOut_nonEig w hw.1.le hw.2.1.le hw.2.2.le
    have hPne_out : ∀ w ∈ compactOutOpen ρ γ B a, w + (P : ℂ) ≠ 0 := fun w hw =>
      (compact_box_shift_lower hP0 h2BaP ⟨hw.1, hw.2.2⟩).2.1
    have hz_out : z ∈ compactOutOpen ρ γ B a := hball_out (mem_closedBall_self hrd.le)
    have hf_ev : (fun w => R_Q w g) =ᶠ[𝓝 z] fun w => R w (Q_c g) := by
      filter_upwards [hUopen.mem_nhds hz_out] with w hw
      have h1 := hRQ_eqQ w ⟨hw.1, hw.2.2⟩ (hUn hw)
      exact congrArg (fun T => T g) h1
    obtain ⟨hWdom, _, _, _, _, _, hWsum⟩ :=
      filtered_cauchy_deriv_bounds Pr ha hν1 hν2.le hν0 hP0 hω hωs hrd HR hUopen hUn (hRd.mono hUn)
        hPne_out hFa_dom hball_out
        (B_Wsup := (C_comb + 2 * (B + 1) * C_Fa * C_comb) * a ^ D_out / P)
        (B_WE := (C_comb + 2 * (B + 1) * C_Fa * C_comb) * a ^ D_out / P)
        (B_k := 2 * C_comb * a ^ D_out / P)
        (B_v := 2 * (B + 1) * C_comb * a ^ D_out / P)
        (by positivity) (by positivity) (by positivity) (by positivity)
        (fun w hw => (hOut_filt w (hball_out (sphere_subset_closedBall hw)) g hg).1)
        (fun w hw => (hOut_filt w (hball_out (sphere_subset_closedBall hw)) g hg).2.1)
        (fun w hw => (hOut_filt w (hball_out (sphere_subset_closedBall hw)) g hg).2.2.1)
        (fun w hw => (hOut_filt w (hball_out (sphere_subset_closedBall hw)) g hg).2.2.2) j
    have hWev : (fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R_Q w g)) =ᶠ[𝓝 z]
        fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R w (Q_c g)) :=
      hf_ev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
    have hkev : (fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (R_Q w g)) =ᶠ[𝓝 z]
        fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (R w (Q_c g)) :=
      hf_ev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
    have hvev : (fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (R_Q w g)) =ᶠ[𝓝 z]
        fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (R w (Q_c g)) :=
      hf_ev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
    dsimp only [R_Q, P, Fa, a, y] at hWev hkev hvev
    dsimp only
    rw [hWev.iteratedDeriv_eq, hkev.iteratedDeriv_eq, hvev.iteratedDeriv_eq]
    refine ⟨hWdom, ?_⟩
    have hBsum : (C_comb + 2 * (B + 1) * C_Fa * C_comb) * a ^ D_out / P +
        (C_comb + 2 * (B + 1) * C_Fa * C_comb) * a ^ D_out / P +
        2 * C_comb * a ^ D_out / P + 2 * (B + 1) * C_comb * a ^ D_out / P =
        C_filt_out * a ^ D_out / P := by dsimp only [C_filt_out]; ring
    have hCf_le : C_filt_out ≤ C_base := by
      dsimp only [C_base]; linarith only [le_max_right (4 * C_in) C_filt_out]
    rw [hBsum] at hWsum
    calc R10.y0Norm ha Pr P M _ + ‖_‖ + ‖_‖
        ≤ ((j.factorial : ℝ) / rd ^ j) * (C_filt_out * a ^ D_out / P) := by
          linarith only [hWsum, show (j.factorial : ℝ) * (C_filt_out * a ^ D_out / P) / rd ^ j =
            ((j.factorial : ℝ) / rd ^ j) * (C_filt_out * a ^ D_out / P) by ring]
      _ ≤ ((2 / min (c_d ^ 2) 1) * a ^ (-(j : ℝ))) * (C_base * a ^ D_out / P) :=
          mul_le_mul hcau
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCf_le (Real.rpow_nonneg ha.le _)) hP0.le)
            (by positivity) (by positivity)
      _ = C_out * a ^ D_out / P * a ^ (-(j : ℝ)) := by dsimp only [C_out]; ring

end PreCompactRowsFamily

/-! ### Section 2: Proposition `highv4:filtered` (summable high bands for full filtered rows) -/

section HighFilteredFamily

variable {K K' : ℝ → ℝ → ℝ}

/-- Open high-frequency sector `3600 P² < |Im w|, |Re w| < |Im w| / 4`. -/
def highSectorOpen (P : ℝ) : Set ℂ :=
  {w : ℂ | 3600 * P ^ 2 < |w.im| ∧ |w.re| < |w.im| / 4}

lemma isOpen_highSectorOpen (P : ℝ) : IsOpen (highSectorOpen P) :=
  (isOpen_lt continuous_const (continuous_abs.comp Complex.continuous_im)).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_re)
      ((continuous_abs.comp Complex.continuous_im).div_const 4))

/-- On `|Re z| ≤ b a`, `8000 P² ≤ |Im z|` (with `b a ≤ P²`), the disc `closedBall z (|Im z| / 32)`
lies inside `highSectorOpen P` and satisfies `31 / 32 * |Im z| ≤ |Im w|`. -/
lemma closedBall_subset_highSectorOpen {P b a : ℝ} (hP0 : 0 < P) (hbaP : b * a ≤ P ^ 2)
    {z : ℂ} (hre : |z.re| ≤ b * a) (him : 8000 * P ^ 2 ≤ |z.im|) :
    closedBall z (|z.im| / 32) ⊆ highSectorOpen P ∧
    ∀ w ∈ closedBall z (|z.im| / 32), (31 / 32 : ℝ) * |z.im| ≤ |w.im| := by
  have hz0 : 0 < |z.im| := lt_of_lt_of_le (by positivity) him
  have him_lo : ∀ w ∈ closedBall z (|z.im| / 32), (31 / 32 : ℝ) * |z.im| ≤ |w.im| := fun w hw => by
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 : |z.im| - |w.im| ≤ |z.im - w.im| := abs_sub_abs_le_abs_sub z.im w.im
    have h2 : |z.im - w.im| ≤ ‖w - z‖ := by
      have : z.im - w.im = -(w - z).im := by simp
      rw [this, abs_neg]; exact Complex.abs_im_le_norm _
    linarith only [h1, h2, hw]
  refine ⟨fun w hw => ?_, him_lo⟩
  have hwi := him_lo w hw
  rw [mem_closedBall, dist_eq_norm] at hw
  have hwre : |w.re| ≤ |z.re| + ‖w - z‖ := by
    have : w.re = z.re + (w - z).re := by simp
    rw [this]; exact (abs_add_le _ _).trans (add_le_add le_rfl (Complex.abs_re_le_norm _))
  exact ⟨by nlinarith only [hwi, him, sq_pos_of_pos hP0],
    by nlinarith only [hwre, hre, hbaP, him, hw, hwi, hz0]⟩

/-- Algebra for `P ^ (1/2) * |τ| ^ (-3/4)` vs `(P² / |τ|) ^ (3/4)`:
1. `|τ| ^ (-3/4) = P ^ (-3/2) * (P² / |τ|) ^ (3/4)`
2. `√P * P * |τ| ^ (-3/4) = (P² / |τ|) ^ (3/4)`
3. `(1 / √P) * P * |τ| ^ (-3/4) = P⁻¹ * (P² / |τ|) ^ (3/4)`. -/
private lemma high_rpow_identities {P τ : ℝ} (hP0 : 0 < P) (hτ0 : 0 < τ) :
    τ ^ (-(3 / 4 : ℝ)) = P ^ (-(3 / 2 : ℝ)) * (P ^ 2 / τ) ^ (3 / 4 : ℝ) ∧
    Real.sqrt P * P * τ ^ (-(3 / 4 : ℝ)) = (P ^ 2 / τ) ^ (3 / 4 : ℝ) ∧
    Real.sqrt P * τ ^ (-(3 / 4 : ℝ)) = P⁻¹ * (P ^ 2 / τ) ^ (3 / 4 : ℝ) := by
  have h1 : (P ^ 2 / τ) ^ (3 / 4 : ℝ) = P ^ (3 / 2 : ℝ) * τ ^ (-(3 / 4 : ℝ)) := by
    rw [div_eq_mul_inv, Real.mul_rpow (sq_nonneg P) (inv_nonneg.mpr hτ0.le),
      ← Real.rpow_natCast P 2, ← Real.rpow_mul hP0.le, Real.inv_rpow hτ0.le, ← Real.rpow_neg hτ0.le]
    norm_num
  have h2 : P ^ (-(3 / 2 : ℝ)) * P ^ (3 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hP0]; norm_num
  have h3 : Real.sqrt P * P = P ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => arg 2; rw [← Real.rpow_one P]
    rw [← Real.rpow_add hP0]; norm_num
  have h4 : Real.sqrt P = P⁻¹ * P ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hP0]
    congr 1; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, ← mul_assoc, h2, one_mul]
  · rw [h1, h3]
  · rw [h1, ← mul_assoc, ← h4]

set_option maxHeartbeats 2500000 in
/-- **Proposition `highv4:filtered` (paper lines 4421–4500) for the constructed family**:
for any `ColdFamily K K'`, fixed `ν ∈ [1/2, 1]`, width `M > 0`, strip width `b > 0`, and
admissible pin weight `ω`, there exist fixed constants `C_hi > 0`, `C_hi2 > 0`, `β₀` such that
for all `β ≥ β₀`:
1. On the full high-frequency sector `3600 * P ^ 2 ≤ |z.im|`, `|z.re| ≤ |z.im| / 4`, for any
   `Q : X² →L[ℂ] X²` with `‖Q‖ ≤ N_Q`:
   * (`highv4:prepared-filter`) for `‖g‖ ≤ N_g / √P`,
     `‖M(z) g‖_{Y₀ × ℂ²} ≤ C_hi * N_Q * N_g * P ^ (-(3/2 : ℝ)) * (P ^ 2 / |z.im|) ^ (3/4 : ℝ)`;
   * (`highv4:burning-filter`) for `h ∈ X`,
     `‖M(z) (C_r h)‖_{Y₀ × ℂ²} ≤ C_hi * N_Q * (P ^ 2 / |z.im|) ^ (3/4 : ℝ) * ‖h‖`;
   * (`highv4:burning-pin`) for `h ∈ X`,
     `‖ℓ (R z (Q (C_r h)))‖ ≤ C_hi * N_Q / P * (P ^ 2 / |z.im|) ^ (3/4 : ℝ) * ‖h‖`.
2. On the vertical strip `|z.re| ≤ b * a`, `8000 * P ^ 2 ≤ |z.im|`, for ALL `j ≤ 2`, the same
   three bounds hold for the `j`-th spectral derivatives `∂_z^j` with additional factor `|z.im|^{-j}`
   (and constant `C_hi2`), with `pairFormDomain ha (iteratedDeriv j W z)` and
   `ℓ (∂_z^j (R · (Q (C_r h)))) = ∂_z^j (ℓ (R · (Q (C_r h))))`. -/
theorem highv4_filtered_family (hF : ColdFamily K K')
    {ν M b : ℝ} {ω : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (_hM0 : 0 < M) (_hb0 : 0 < b)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ C_hi C_hi2 β₀ : ℝ, 0 < C_hi ∧ 0 < C_hi2 ∧
      ∀ β ≥ β₀,
        let y := mZero K K' β ν
        let a := y.2.2.2.1
        let P := Pstar a
        let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
        let hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
        ∃ (ha : 0 < a) (Pr : CoupledProfile)
          (R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))),
          let 𝓛 := coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
          Pr.E = profE K K' β ν y ∧
          Pr.μ = mMu K ν a y.2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
          IsResolventOn 𝓛 (nonEig 𝓛) R ∧
          R10.pinNormDenom ω P (asmW' K K' β ν y) ≠ 0 ∧
          R10.pairFormDomain ha Fa ∧
          -- 1. High-frequency sector (`j = 0`): prepared, burning, raw burning pin
          (∀ z : ℂ, 3600 * P ^ 2 ≤ |z.im| → |z.re| ≤ |z.im| / 4 →
            z ∈ nonEig 𝓛 ∧
            ‖R z‖ ≤ 8 / |z.im| ∧
            ∀ (Q : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
                (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) {N_Q : ℝ},
              0 ≤ N_Q → ‖Q‖ ≤ N_Q →
              (∀ {N_g : ℝ}, 0 ≤ N_g →
                ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a), ‖g‖ ≤ N_g / Real.sqrt P →
                  R10.pairFormDomain ha (R z (Q g)) ∧
                  R10.y0C2Norm ha Pr P M (R10.filterTriple ha ω P (asmW' K K' β ν y) Fa z (R z (Q g))) ≤
                    C_hi * N_Q * N_g * P ^ (-(3 / 2 : ℝ)) * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ)) ∧
              (∀ h : Lp ℂ 2 (ouMeasure a),
                let Rg := R z (Q (R10.burnSource ν Pr h))
                R10.pairFormDomain ha Rg ∧
                R10.y0C2Norm ha Pr P M (R10.filterTriple ha ω P (asmW' K K' β ν y) Fa z Rg) ≤
                  C_hi * N_Q * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) * ‖h‖ ∧
                ‖R10.pinX ha ω P (asmW' K K' β ν y) Rg‖ ≤
                  C_hi * N_Q / P * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) * ‖h‖)) ∧
          -- 2. Vertical strip `|Re z| ≤ b a`, `8000 P² ≤ |Im z|` (`j = 0, 1, 2`)
          (∀ z : ℂ, |z.re| ≤ b * a → 8000 * P ^ 2 ≤ |z.im| → ∀ j : ℕ, j ≤ 2 →
            ∀ (Q : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
                (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) {N_Q : ℝ},
              0 ≤ N_Q → ‖Q‖ ≤ N_Q →
              (∀ {N_g : ℝ}, 0 ≤ N_g →
                ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a), ‖g‖ ≤ N_g / Real.sqrt P →
                  let f : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) := fun w => R w (Q g)
                  let kf : ℂ → ℂ := fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (f w)
                  let Wf : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
                    fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (f w)
                  let vf : ℂ → ℂ := fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (f w)
                  R10.pairFormDomain ha (iteratedDeriv j Wf z) ∧
                  R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) +
                    ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
                    C_hi2 * N_Q * N_g * P ^ (-(3 / 2 : ℝ)) * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ j) ∧
              (∀ h : Lp ℂ 2 (ouMeasure a),
                let f : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
                  fun w => R w (Q (R10.burnSource ν Pr h))
                let kf : ℂ → ℂ := fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (f w)
                let Wf : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
                  fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (f w)
                let vf : ℂ → ℂ := fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (f w)
                R10.pairFormDomain ha (iteratedDeriv j Wf z) ∧
                R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) +
                  ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
                  C_hi2 * N_Q * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ j * ‖h‖ ∧
                ‖iteratedDeriv j (fun w => R10.pinX ha ω P (asmW' K K' β ν y) (f w)) z‖ ≤
                  C_hi2 * N_Q / P * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ j * ‖h‖)) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2⟩
  let M₁ : ℝ := max M 1
  have hM₁_ge1 : 1 ≤ M₁ := le_max_right M 1
  have hM₁_pos : 0 < M₁ := by linarith only [hM₁_ge1]
  -- Upstream family calls
  obtain ⟨β_hi, hhi_fam⟩ := highv4_inverse_family hF hM₁_pos
  obtain ⟨β_hc, hhc_fam⟩ := high_coefficients_family hF
  obtain ⟨C_Fa, C_pin_c, β_ref, hCFa0, hCpinc0, href_fam⟩ :=
    refCol_y0_pin_family hF hν1 hν2 hM₁_ge1 hω hωs hd₀
  obtain ⟨β_a, ha_fam⟩ := family_a_mu_large hF (max (16 * b) 100) (μ₀ := 1) one_pos
  -- Constants
  let C_ws : ℝ := 51 + 51 * C_Fa * C_pin_c
  let C_we : ℝ := 72 + 51 * C_Fa * C_pin_c
  let C_kf : ℝ := 51 * C_pin_c
  let C_vf : ℝ := 64 * C_pin_c
  let C_sum : ℝ := C_ws + C_we + C_kf + C_vf
  let C_hi : ℝ := 18 * C_sum + 918 * C_pin_c + 1
  let C_hi2 : ℝ := 4096 * C_hi
  have hCsum_pos : 0 < C_sum := by dsimp only [C_sum, C_ws, C_we, C_kf, C_vf]; positivity
  have hChi_pos : 0 < C_hi := by dsimp only [C_hi]; positivity
  have hChi2_pos : 0 < C_hi2 := by dsimp only [C_hi2]; positivity
  let β₀ : ℝ := max (max β_hi β_hc) (max β_ref β_a)
  refine ⟨C_hi, C_hi2, β₀, hChi_pos, hChi2_pos, fun β hβ => ?_⟩
  have hβ_hi : β_hi ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ
  have hβ_hc : β_hc ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ
  have hβ_ref : β_ref ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
  have hβ_a : β_a ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
  let y := mZero K K' β ν
  let a := y.2.2.2.1
  let P := Pstar a
  let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
  obtain ⟨ha, Pr, SE_hi, hPE, hPF, hPμ, hSE_f, R_hi, HR_hi, hhi_at⟩ := hhi_fam β hβ_hi ν hνI
  obtain ⟨hco, _, _⟩ := hhc_fam β hβ_hc ν hνI
  obtain ⟨_, _, _, _, ha5e4, hP16, _, _, _, _, _, _, hpin_nz, _, hpin_in, hpin_c_le, hFa_dom, hFa_y0_fn⟩ :=
    href_fam β hβ_ref
  obtain ⟨ha_req, _, _⟩ := ha_fam β hβ_a ν hνI
  have ha1 : 1 ≤ a := by linarith only [ha5e4]
  have hP0 : 0 < P := by linarith only [hP16]
  have hP1 : 1 ≤ P := by linarith only [hP16]
  -- Canonical holomorphic resolvent `R` on `Pr`
  let 𝓛 := coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  obtain ⟨R, HR, hRd, _, _⟩ := coupled_resolvent ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  obtain ⟨_, hR_hi_eq⟩ := coupled_resolvent_eq ha hν1 hν2 hν0 rfl rfl rfl HR_hi HR
  -- Identify `SE_hi.op = Pr.SE.op`
  have hSE_eq : (SE_hi.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr.SE.op := by
    refine mult_op_eq_of_eq SE_hi Pr.SE fun x => ?_
    rw [hSE_f x, ← hPE]; rfl
  -- `b * a ≤ P ^ 2`
  have hbaP : b * a ≤ P ^ 2 := by
    have ha_b : 16 * b ≤ a := (le_max_left _ _).trans ha_req
    have hP_exp : Real.exp (a / 2) ≤ P := by
      have h1 := (Pstar_bounds ha1).1
      have h2 : (1 : ℝ) ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
      show Real.exp (a / 2) ≤ Pstar a
      nlinarith only [h1, h2, Real.exp_pos (a / 2)]
    have hsq := Real.pow_div_factorial_le_exp (a / 2) (by positivity) 2
    norm_num [Nat.factorial] at hsq
    have h1 : a ^ 2 / 8 ≤ P := by linarith only [hsq, hP_exp, show (a / 2) ^ 2 / 2 = a ^ 2 / 8 by ring]
    have h2 : P ≤ P ^ 2 := by nlinarith only [hP1]
    nlinarith only [ha_b, h1, h2, ha]
  -- Burning source operator bound `‖R10.burnSource ν Pr h‖ ≤ 18 * P * ‖h‖`
  have hburn_norm : ∀ h : Lp ℂ 2 (ouMeasure a), ‖R10.burnSource ν Pr h‖ ≤ 18 * P * ‖h‖ := fun h => by
    have hEb : ∀ x, 0 < x → |Pr.SE.f x| ≤ 9 * P := fun x hx => by
      show |Real.sqrt (Pr.E x)| ≤ 9 * P
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by positivity), hPE]
      unfold profE; rw [max_eq_left hx.le]
      have h1 := hco x hx.le
      have h2 : 0 ≤ Real.exp (asmW K K' β ν y x) * asmF K K' β ν y x :=
        mul_nonneg (Real.exp_pos _).le (by
          have hF0 := Pr.hF0 x
          rw [hPF x, max_eq_left hx.le] at hF0; unfold profE at hF0; rw [max_eq_left hx.le] at hF0
          exact nonneg_of_mul_nonneg_right hF0 (Real.exp_pos _))
      have hμ0' : 0 ≤ mMu K ν a y.2.2.1 := by
        have h3 := (ha_fam β hβ_a ν hνI).2.1
        linarith only [h3]
      nlinarith only [h1, h2, hμ0', sq_nonneg P]
    have hSE_n : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h‖ ≤ 9 * P * ‖h‖ :=
      norm_mult_op_le_of_bound (by positivity) Pr.SE hEb h
    have hνi : ‖(ν : ℂ)⁻¹‖ ≤ 2 := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
      exact (inv_le_comm₀ hν0 two_pos).mpr (by linarith only [hν1])
    unfold R10.burnSource
    rw [Prod.norm_def]
    simp only [ContinuousLinearMap.prod_apply, neg_apply, smul_apply]
    refine max_le ?_ ?_
    · rw [norm_neg]; nlinarith only [hSE_n, hP0, norm_nonneg h]
    · rw [norm_smul]
      calc ‖(ν : ℂ)⁻¹‖ * ‖Pr.SE.op h‖ ≤ 2 * (9 * P * ‖h‖) :=
            mul_le_mul hνi hSE_n (norm_nonneg _) zero_le_two
        _ = 18 * P * ‖h‖ := by ring
  -- Reference column `Fa` bounds on `obsStrip P M₁`
  have hFa_y0_M1 : R10.y0Norm ha Pr P M₁ Fa ≤ C_Fa * P := hFa_y0_fn Pr hPE
  have hFa_sup : R10.stripSup ha P M₁ Fa ≤ C_Fa * P := by
    unfold R10.y0Norm at hFa_y0_M1
    linarith only [hFa_y0_M1, show 0 ≤ a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ by positivity]
  have hFa_SE : a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ ≤ C_Fa * P := by
    unfold R10.y0Norm at hFa_y0_M1
    linarith only [hFa_y0_M1, R10.stripSup_nonneg ha P M₁ Fa]
  have hM_mono : ∀ U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
      R10.pairFormDomain ha U → R10.y0Norm ha Pr P M U ≤ R10.y0Norm ha Pr P M₁ U := fun U hU => by
    unfold R10.y0Norm
    have h1 := R10.stripSup_le (R10.stripSup_nonneg ha P M₁ U) fun x hx =>
      ⟨R10.norm_ouRep_fst_le_stripSup hP0 hU (R10.obsStrip_mono hP1 (le_max_left M 1) hx),
       R10.norm_ouRep_snd_le_stripSup hP0 hU (R10.obsStrip_mono hP1 (le_max_left M 1) hx)⟩
    linarith only [h1]
  -- Core pointwise bounds on the high sector for ANY `v : X²`
  have hSec_v : ∀ w : ℂ, 3600 * P ^ 2 ≤ |w.im| → |w.re| ≤ |w.im| / 4 →
      w ∈ nonEig 𝓛 ∧ ‖R w‖ ≤ 8 / |w.im| ∧
      ∀ v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
        R10.pairFormDomain ha (R w v) ∧
        R10.stripSup ha P M₁ (R w v) ≤ 51 * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ ∧
        a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (R w v).1‖ ≤
          72 * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ ∧
        ‖R10.pinX ha ω P (asmW' K K' β ν y) (R w v)‖ ≤
          51 * C_pin_c / Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ ∧
        R10.stripSup ha P M₁ (R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R w v)) ≤
          C_ws * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ ∧
        a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
            (R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R w v)).1‖ ≤
          C_we * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ ∧
        ‖R10.filterK ha ω P (asmW' K K' β ν y) w (R w v)‖ ≤
          C_kf * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ ∧
        ‖R10.filterV ha ω P (asmW' K K' β ν y) w (R w v)‖ ≤
          C_vf * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by
    intro w him hre
    obtain ⟨hw_ne, hRn, hvg⟩ := hhi_at w him hre
    have hRw_eq : R_hi w = R w := hR_hi_eq w hw_ne
    rw [hRw_eq] at hRn
    refine ⟨hw_ne, hRn, fun v => ?_⟩
    obtain ⟨_, _, hpt, hSE_hi⟩ := hvg v
    rw [hRw_eq] at hpt
    rw [hRw_eq, hSE_eq] at hSE_hi
    have hdom : R10.pairFormDomain ha (R w v) := R10.pairFormDomain.of_ouDomain (HR.mem w hw_ne v)
    have hwi0 : 0 < |w.im| := lt_of_lt_of_le (by positivity) him
    have hsqP0 : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
    have hst : R10.stripSup ha P M₁ (R w v) ≤ 51 * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ :=
      R10.stripSup_le (by positivity) fun x hx => hpt x hx.1 hx.2
    have hpin : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R w v)‖ ≤
        51 * C_pin_c / Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by
      have hpb := R10.pinX_bound_of_stripSup (w' := asmW' K K' β ν y) (M := M₁) hP0 hω hωs
        (fun x hx => (hpin_in x hx).1) (fun x hx => (hpin_in x hx).2) hdom
      calc ‖R10.pinX ha ω P (asmW' K K' β ν y) (R w v)‖
          ≤ (C_pin_c / P) * (51 * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖) :=
            hpb.trans (mul_le_mul (div_le_div_of_nonneg_right hpin_c_le hP0.le) hst
              (R10.stripSup_nonneg _ _ _ _) (by positivity))
        _ = 51 * C_pin_c * (Real.sqrt P / P) * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by ring
        _ = 51 * C_pin_c / Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by
            have : Real.sqrt P / P = 1 / Real.sqrt P := by
              rw [div_eq_div_iff hP0.ne' hsqP0.ne', Real.mul_self_sqrt hP0.le, one_mul]
            rw [this]; ring
    have hwP_ge : |w.im| ≤ ‖w + (P : ℂ)‖ := by
      have h1 : (w + (P : ℂ)).im = w.im := by simp
      rw [← h1]; exact Complex.abs_im_le_norm (w + (P : ℂ))
    have hwP_pos : 0 < ‖w + (P : ℂ)‖ := lt_of_lt_of_le hwi0 hwP_ge
    have hPrat_lo : ‖(P : ℂ) / (w + (P : ℂ))‖ ≤ 1 / P := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0]
      calc P / ‖w + (P : ℂ)‖ ≤ P / |w.im| := div_le_div_of_nonneg_left hP0.le hwi0 hwP_ge
        _ ≤ P / (P ^ 2) := div_le_div_of_nonneg_left hP0.le (sq_pos_of_pos hP0) (by nlinarith only [him, sq_pos_of_pos hP0])
        _ = 1 / P := by field_simp [hP0.ne']
    have hwn_le : ‖w‖ ≤ (5 / 4 : ℝ) * |w.im| := by
      have := Complex.norm_le_abs_re_add_abs_im w; linarith only [this, hre]
    have hzwP_le : ‖w * ((P : ℂ) / (w + (P : ℂ)))‖ ≤ (5 / 4 : ℝ) * P := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0]
      calc ‖w‖ * (P / ‖w + (P : ℂ)‖) ≤ ((5 / 4 : ℝ) * |w.im|) * (P / |w.im|) :=
            mul_le_mul hwn_le (div_le_div_of_nonneg_left hP0.le hwi0 hwP_ge) (by positivity) (by positivity)
        _ = (5 / 4 : ℝ) * P := by field_simp [hwi0.ne']
    have hk_P : ‖R10.filterK ha ω P (asmW' K K' β ν y) w (R w v)‖ * P ≤
        51 * C_pin_c * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by
      unfold R10.filterK; rw [norm_mul]
      calc ‖(P : ℂ) / (w + (P : ℂ))‖ * ‖R10.pinX ha ω P (asmW' K K' β ν y) (R w v)‖ * P
          ≤ (1 / P) * (51 * C_pin_c / Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖) * P :=
            mul_le_mul_of_nonneg_right (mul_le_mul hPrat_lo hpin (norm_nonneg _) (by positivity)) hP0.le
        _ = 51 * C_pin_c * (1 / Real.sqrt P) * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by
            field_simp [hP0.ne', hsqP0.ne']
        _ ≤ 51 * C_pin_c * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by
            have h1 : 1 / Real.sqrt P ≤ Real.sqrt P := by
              rw [div_le_iff₀ hsqP0, Real.mul_self_sqrt hP0.le]; exact hP1
            gcongr
    have hk_bd : ‖R10.filterK ha ω P (asmW' K K' β ν y) w (R w v)‖ ≤
        C_kf * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by
      have h1 : ‖R10.filterK ha ω P (asmW' K K' β ν y) w (R w v)‖ ≤
          ‖R10.filterK ha ω P (asmW' K K' β ν y) w (R w v)‖ * P :=
        le_mul_of_one_le_right (norm_nonneg _) hP1
      exact h1.trans hk_P
    have hv_bd : ‖R10.filterV ha ω P (asmW' K K' β ν y) w (R w v)‖ ≤
        C_vf * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by
      unfold R10.filterV R10.filterK
      rw [← mul_assoc, norm_mul]
      calc ‖w * ((P : ℂ) / (w + (P : ℂ)))‖ * ‖R10.pinX ha ω P (asmW' K K' β ν y) (R w v)‖
          ≤ ((5 / 4 : ℝ) * P) * (51 * C_pin_c / Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖) :=
            mul_le_mul hzwP_le hpin (norm_nonneg _) (by positivity)
        _ = (255 / 4 : ℝ) * C_pin_c * (P / Real.sqrt P) * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by ring
        _ = (255 / 4 : ℝ) * C_pin_c * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by
            have : P / Real.sqrt P = Real.sqrt P := by rw [div_eq_iff hsqP0.ne', Real.mul_self_sqrt hP0.le]
            rw [this]
        _ ≤ C_vf * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by
            dsimp only [C_vf]
            have : 0 ≤ C_pin_c * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by positivity
            linarith only [this]
    have hWs : R10.stripSup ha P M₁ (R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R w v)) ≤
        C_ws * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by
      unfold R10.filterW
      have h1 := R10.stripSup_sub_le (M := M₁) hP0 hdom
        (hFa_dom.smul (R10.filterK ha ω P (asmW' K K' β ν y) w (R w v)))
      have h2 := R10.stripSup_smul_le (M := M₁) hP0 (R10.filterK ha ω P (asmW' K K' β ν y) w (R w v)) hFa_dom
      have h3 : ‖R10.filterK ha ω P (asmW' K K' β ν y) w (R w v)‖ * R10.stripSup ha P M₁ Fa ≤
          51 * C_Fa * C_pin_c * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by
        calc _ ≤ ‖R10.filterK ha ω P (asmW' K K' β ν y) w (R w v)‖ * (C_Fa * P) :=
              mul_le_mul_of_nonneg_left hFa_sup (norm_nonneg _)
          _ = C_Fa * (‖R10.filterK ha ω P (asmW' K K' β ν y) w (R w v)‖ * P) := by ring
          _ ≤ C_Fa * (51 * C_pin_c * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖) :=
              mul_le_mul_of_nonneg_left hk_P hCFa0.le
          _ = 51 * C_Fa * C_pin_c * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by ring
      dsimp only [C_ws]
      linarith only [h1, h2, h3, hst,
        show (51 + 51 * C_Fa * C_pin_c) * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ =
          51 * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ +
          51 * C_Fa * C_pin_c * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ by ring]
    have hWE : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R w v)).1‖ ≤
        C_we * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by
      unfold R10.filterW
      have hsub : (R w v - R10.filterK ha ω P (asmW' K K' β ν y) w (R w v) • Fa).1 =
          (R w v).1 - R10.filterK ha ω P (asmW' K K' β ν y) w (R w v) • Fa.1 := rfl
      rw [hsub, map_sub, map_smul]
      have htri : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (R w v).1 -
            R10.filterK ha ω P (asmW' K K' β ν y) w (R w v) •
              (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ ≤
          ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (R w v).1‖ +
          ‖R10.filterK ha ω P (asmW' K K' β ν y) w (R w v)‖ *
            ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ := by
        simpa only [norm_smul] using norm_sub_le
          ((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (R w v).1)
          (R10.filterK ha ω P (asmW' K K' β ν y) w (R w v) •
            (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1)
      have h3 : ‖R10.filterK ha ω P (asmW' K K' β ν y) w (R w v)‖ *
          (a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖) ≤
          51 * C_Fa * C_pin_c * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by
        calc _ ≤ ‖R10.filterK ha ω P (asmW' K K' β ν y) w (R w v)‖ * (C_Fa * P) :=
              mul_le_mul_of_nonneg_left hFa_SE (norm_nonneg _)
          _ = C_Fa * (‖R10.filterK ha ω P (asmW' K K' β ν y) w (R w v)‖ * P) := by ring
          _ ≤ C_Fa * (51 * C_pin_c * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖) :=
              mul_le_mul_of_nonneg_left hk_P hCFa0.le
          _ = 51 * C_Fa * C_pin_c * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by ring
      have h4 := mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg ha.le (-(1 / 4 : ℝ)))
      dsimp only [C_we]
      linarith only [h4, hSE_hi, h3,
        show a ^ (-(1 / 4 : ℝ)) *
            (‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (R w v).1‖ +
            ‖R10.filterK ha ω P (asmW' K K' β ν y) w (R w v)‖ *
              ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖) =
          a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (R w v).1‖ +
          ‖R10.filterK ha ω P (asmW' K K' β ν y) w (R w v)‖ *
            (a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖) by ring,
        show (72 + 51 * C_Fa * C_pin_c) * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ =
          72 * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ +
          51 * C_Fa * C_pin_c * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ by ring]
    exact ⟨hdom, hst, hSE_hi, hpin, hWs, hWE, hk_bd, hv_bd⟩
  -- Assemble Part 1 (sector `j = 0`) and Part 2 (vertical strip `j = 0, 1, 2`)
  refine ⟨ha, Pr, R, hPE, hPμ, hPF, HR, hpin_nz, hFa_dom, ?_, ?_⟩
  · -- Part 1: high-frequency sector (`j = 0`)
    intro z him hre
    have hzi0 : 0 < |z.im| := lt_of_lt_of_le (by positivity) him
    obtain ⟨hzne, hRn, hzv⟩ := hSec_v z him hre
    obtain ⟨hid1, hid2, hid3⟩ := high_rpow_identities hP0 hzi0
    refine ⟨hzne, hRn, fun Q N_Q hNQ hQ => ⟨?_, ?_⟩⟩
    · intro N_g hNg g hg
      obtain ⟨hdom, _, _, _, hWs, hWE, hk, hv⟩ := hzv (Q g)
      have hQg : ‖Q g‖ ≤ N_Q * N_g / Real.sqrt P := by
        calc ‖Q g‖ ≤ ‖Q‖ * ‖g‖ := Q.le_opNorm g
          _ ≤ N_Q * (N_g / Real.sqrt P) := mul_le_mul hQ hg (norm_nonneg g) hNQ
          _ = N_Q * N_g / Real.sqrt P := by ring
      have hWdom : R10.pairFormDomain ha (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R z (Q g))) :=
        hdom.sub (hFa_dom.smul _)
      refine ⟨hdom, ?_⟩
      unfold R10.y0C2Norm R10.filterTriple; dsimp only
      have hmono := hM_mono _ hWdom
      have htot : R10.y0Norm ha Pr P M (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R z (Q g))) +
          ‖R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Q g))‖ +
          ‖R10.filterV ha ω P (asmW' K K' β ν y) z (R z (Q g))‖ ≤
          C_sum * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖Q g‖ := by
        dsimp only [C_sum]
        have hsumM1 : R10.y0Norm ha Pr P M₁ (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R z (Q g))) ≤
            (C_ws + C_we) * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖Q g‖ := by
          unfold R10.y0Norm
          linarith only [hWs, hWE,
            show (C_ws + C_we) * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖Q g‖ =
              C_ws * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖Q g‖ +
              C_we * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖Q g‖ by ring]
        linarith only [hmono, hsumM1, hk, hv,
          show (C_ws + C_we + C_kf + C_vf) * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖Q g‖ =
            (C_ws + C_we) * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖Q g‖ +
            C_kf * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖Q g‖ +
            C_vf * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖Q g‖ by ring]
      refine htot.trans ?_
      have hCsum_le : C_sum ≤ C_hi := by dsimp only [C_hi]; linarith only [hCsum_pos, hCpinc0]
      calc C_sum * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖Q g‖
          ≤ C_sum * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * (N_Q * N_g / Real.sqrt P) :=
            mul_le_mul_of_nonneg_left hQg (by positivity)
        _ = C_sum * N_Q * N_g * |z.im| ^ (-(3 / 4 : ℝ)) := by
            field_simp [(Real.sqrt_pos.mpr hP0).ne']
        _ = C_sum * N_Q * N_g * P ^ (-(3 / 2 : ℝ)) * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) := by
            rw [hid1]; ring
        _ ≤ C_hi * N_Q * N_g * P ^ (-(3 / 2 : ℝ)) * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) := by
            gcongr
    · intro h
      obtain ⟨hdom, _, _, hpin, hWs, hWE, hk, hv⟩ := hzv (Q (R10.burnSource ν Pr h))
      have hQh : ‖Q (R10.burnSource ν Pr h)‖ ≤ 18 * N_Q * P * ‖h‖ := by
        calc ‖Q (R10.burnSource ν Pr h)‖ ≤ ‖Q‖ * ‖R10.burnSource ν Pr h‖ := Q.le_opNorm _
          _ ≤ N_Q * (18 * P * ‖h‖) := mul_le_mul hQ (hburn_norm h) (norm_nonneg _) hNQ
          _ = 18 * N_Q * P * ‖h‖ := by ring
      have hWdom : R10.pairFormDomain ha (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R z (Q (R10.burnSource ν Pr h)))) :=
        hdom.sub (hFa_dom.smul _)
      refine ⟨hdom, ?_, ?_⟩
      · unfold R10.y0C2Norm R10.filterTriple; dsimp only
        have hmono := hM_mono _ hWdom
        have htot : R10.y0Norm ha Pr P M (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R z (Q (R10.burnSource ν Pr h)))) +
            ‖R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Q (R10.burnSource ν Pr h)))‖ +
            ‖R10.filterV ha ω P (asmW' K K' β ν y) z (R z (Q (R10.burnSource ν Pr h)))‖ ≤
            C_sum * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖Q (R10.burnSource ν Pr h)‖ := by
          dsimp only [C_sum]
          have hsumM1 : R10.y0Norm ha Pr P M₁
                (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R z (Q (R10.burnSource ν Pr h)))) ≤
              (C_ws + C_we) * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖Q (R10.burnSource ν Pr h)‖ := by
            unfold R10.y0Norm
            linarith only [hWs, hWE,
              show (C_ws + C_we) * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖Q (R10.burnSource ν Pr h)‖ =
                C_ws * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖Q (R10.burnSource ν Pr h)‖ +
                C_we * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖Q (R10.burnSource ν Pr h)‖ by ring]
          linarith only [hmono, hsumM1, hk, hv,
            show (C_ws + C_we + C_kf + C_vf) * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖Q (R10.burnSource ν Pr h)‖ =
              (C_ws + C_we) * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖Q (R10.burnSource ν Pr h)‖ +
              C_kf * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖Q (R10.burnSource ν Pr h)‖ +
              C_vf * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖Q (R10.burnSource ν Pr h)‖ by ring]
        have h18 : 18 * C_sum ≤ C_hi := by dsimp only [C_hi]; linarith only [hCsum_pos, hCpinc0]
        calc _ ≤ C_sum * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * (18 * N_Q * P * ‖h‖) :=
              htot.trans (mul_le_mul_of_nonneg_left hQh (by positivity))
          _ = (18 * C_sum) * N_Q * (Real.sqrt P * P * |z.im| ^ (-(3 / 4 : ℝ))) * ‖h‖ := by ring
          _ = (18 * C_sum) * N_Q * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) * ‖h‖ := by rw [hid2]
          _ ≤ C_hi * N_Q * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) * ‖h‖ := by gcongr
      · have h918 : 918 * C_pin_c ≤ C_hi := by dsimp only [C_hi]; linarith only [hCsum_pos, hCpinc0]
        have hPdiv : P / Real.sqrt P = Real.sqrt P := by
          rw [div_eq_iff (Real.sqrt_pos.mpr hP0).ne', Real.mul_self_sqrt hP0.le]
        calc ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (Q (R10.burnSource ν Pr h)))‖
            ≤ 51 * C_pin_c / Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * (18 * N_Q * P * ‖h‖) :=
              hpin.trans (mul_le_mul_of_nonneg_left hQh (by positivity))
          _ = (918 * C_pin_c) * N_Q * ((P / Real.sqrt P) * |z.im| ^ (-(3 / 4 : ℝ))) * ‖h‖ := by ring
          _ = (918 * C_pin_c) * N_Q * (P⁻¹ * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ)) * ‖h‖ := by rw [hPdiv, hid3]
          _ = (918 * C_pin_c) * N_Q / P * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) * ‖h‖ := by ring
          _ ≤ C_hi * N_Q / P * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) * ‖h‖ := by gcongr
  · -- Part 2: vertical strip `|z.re| ≤ b a`, `8000 P² ≤ |z.im|` (`j = 0, 1, 2`)
    intro z hre him j hj Q N_Q hNQ hQ
    have hzi0 : 0 < |z.im| := lt_of_lt_of_le (by positivity) him
    let r : ℝ := |z.im| / 32
    have hr0 : 0 < r := by dsimp only [r]; positivity
    obtain ⟨hball, hwi_lo⟩ := closedBall_subset_highSectorOpen hP0 hbaP hre him
    have hUopen : IsOpen (highSectorOpen P) := isOpen_highSectorOpen P
    have hUn : highSectorOpen P ⊆ nonEig 𝓛 := fun w hw => (hSec_v w hw.1.le hw.2.le).1
    have hPne : ∀ w ∈ highSectorOpen P, w + (P : ℂ) ≠ 0 := fun w hw => by
      have h1 : (w + (P : ℂ)).im = w.im := by simp
      have h2 : |w.im| ≤ ‖w + (P : ℂ)‖ := by rw [← h1]; exact Complex.abs_im_le_norm _
      exact norm_pos_iff.mp (lt_of_lt_of_le (lt_trans (by positivity) hw.1) h2)
    -- `|w.im| ^ (-3/4) ≤ 2 * |z.im| ^ (-3/4)` on `sphere z r`
    have hwi_rpow : ∀ w ∈ sphere z r, |w.im| ^ (-(3 / 4 : ℝ)) ≤ 2 * |z.im| ^ (-(3 / 4 : ℝ)) := fun w hw => by
      have h1 := hwi_lo w (sphere_subset_closedBall hw)
      have hwi0 : 0 < |w.im| := lt_of_lt_of_le (by positivity) h1
      calc |w.im| ^ (-(3 / 4 : ℝ)) ≤ ((31 / 32 : ℝ) * |z.im|) ^ (-(3 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
        _ = (31 / 32 : ℝ) ^ (-(3 / 4 : ℝ)) * |z.im| ^ (-(3 / 4 : ℝ)) :=
            Real.mul_rpow (by norm_num) hzi0.le
        _ ≤ 2 * |z.im| ^ (-(3 / 4 : ℝ)) := by
            have h32 : (31 / 32 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 := by
              have h4 : ((31 / 32 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 ≤ 2 ^ 4 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                norm_num
              exact le_of_pow_le_pow_left₀ (n := 4) (by norm_num) zero_le_two h4
            exact mul_le_mul_of_nonneg_right h32 (Real.rpow_nonneg hzi0.le _)
    have hcau_fac : (j.factorial : ℝ) / r ^ j ≤ 2048 / |z.im| ^ j := by
      have hfac : (j.factorial : ℝ) ≤ 2 := by interval_cases j <;> norm_num [Nat.factorial]
      have h32 : (32 : ℝ) ^ j ≤ 1024 := by interval_cases j <;> norm_num
      dsimp only [r]; rw [div_pow, div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (by nlinarith only [hfac, h32]) (pow_nonneg hzi0.le j)
    obtain ⟨hid1, hid2, hid3⟩ := high_rpow_identities hP0 hzi0
    -- Helper for any `v : X²`: Cauchy bounds on `closedBall z r`
    have hCau_v : ∀ v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
        R10.pairFormDomain ha (iteratedDeriv j (fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R w v)) z) ∧
        R10.y0Norm ha Pr P M (iteratedDeriv j (fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R w v)) z) +
          ‖iteratedDeriv j (fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (R w v)) z‖ +
          ‖iteratedDeriv j (fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (R w v)) z‖ ≤
          4096 * C_sum * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) / |z.im| ^ j * ‖v‖ ∧
        ‖iteratedDeriv j (fun w => R10.pinX ha ω P (asmW' K K' β ν y) (R w v)) z‖ ≤
          4096 * (51 * C_pin_c) / Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) / |z.im| ^ j * ‖v‖ := by
      intro v
      obtain ⟨hWdom, _, _, _, _, _, hWsum⟩ :=
        filtered_cauchy_deriv_bounds (M := M₁) Pr ha hν1 hν2 hν0 hP0 hω hωs hr0 HR hUopen hUn (hRd.mono hUn)
          hPne hFa_dom hball
          (B_Wsup := 2 * C_ws * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖)
          (B_WE := 2 * C_we * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖)
          (B_k := 2 * C_kf * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖)
          (B_v := 2 * C_vf * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖)
          (by positivity) (by positivity) (by positivity) (by positivity)
          (fun w hw => by
            have hwU := hball (sphere_subset_closedBall hw)
            exact ((hSec_v w hwU.1.le hwU.2.le).2.2 v).2.2.2.2.1.trans (by
              have hrp := hwi_rpow w hw
              calc C_ws * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖
                  ≤ C_ws * Real.sqrt P * (2 * |z.im| ^ (-(3 / 4 : ℝ))) * ‖v‖ := by gcongr
                _ = 2 * C_ws * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by ring))
          (fun w hw => by
            have hwU := hball (sphere_subset_closedBall hw)
            exact ((hSec_v w hwU.1.le hwU.2.le).2.2 v).2.2.2.2.2.1.trans (by
              have hrp := hwi_rpow w hw
              calc C_we * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖
                  ≤ C_we * Real.sqrt P * (2 * |z.im| ^ (-(3 / 4 : ℝ))) * ‖v‖ := by gcongr
                _ = 2 * C_we * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by ring))
          (fun w hw => by
            have hwU := hball (sphere_subset_closedBall hw)
            exact ((hSec_v w hwU.1.le hwU.2.le).2.2 v).2.2.2.2.2.2.1.trans (by
              have hrp := hwi_rpow w hw
              calc C_kf * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖
                  ≤ C_kf * Real.sqrt P * (2 * |z.im| ^ (-(3 / 4 : ℝ))) * ‖v‖ := by gcongr
                _ = 2 * C_kf * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by ring))
          (fun w hw => by
            have hwU := hball (sphere_subset_closedBall hw)
            exact ((hSec_v w hwU.1.le hwU.2.le).2.2 v).2.2.2.2.2.2.2.trans (by
              have hrp := hwi_rpow w hw
              calc C_vf * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖
                  ≤ C_vf * Real.sqrt P * (2 * |z.im| ^ (-(3 / 4 : ℝ))) * ‖v‖ := by gcongr
                _ = 2 * C_vf * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by ring)) j
      obtain ⟨_, _, _, _, _, hpin_bd, hpin_eq⟩ :=
        resolvent_cauchy_deriv_bounds (M := M₁) Pr ha hν1 hν2 hν0 hP0 hω hωs hr0 HR hUopen hUn (hRd.mono hUn) hball
          (B_amb := 16 / |z.im| * ‖v‖)
          (B_sup := 102 * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖)
          (B_E := 144 * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖)
          (B_pin := 2 * (51 * C_pin_c) / Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖)
          (by positivity) (by positivity) (by positivity) (by positivity)
          (fun w hw => by
            have hwU := hball (sphere_subset_closedBall hw)
            have h1 := hwi_lo w (sphere_subset_closedBall hw)
            have hRn := (hSec_v w hwU.1.le hwU.2.le).2.1
            calc ‖R w v‖ ≤ ‖R w‖ * ‖v‖ := (R w).le_opNorm v
              _ ≤ (8 / |w.im|) * ‖v‖ := mul_le_mul_of_nonneg_right hRn (norm_nonneg v)
              _ ≤ (16 / |z.im|) * ‖v‖ := by
                  apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
                  rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h1) hzi0]; linarith only [h1, hzi0]
              _ = 16 / |z.im| * ‖v‖ := rfl)
          (fun w hw => by
            have hwU := hball (sphere_subset_closedBall hw)
            have hrp := hwi_rpow w hw
            exact ((hSec_v w hwU.1.le hwU.2.le).2.2 v).2.1.trans (by
              calc 51 * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖
                  ≤ 51 * Real.sqrt P * (2 * |z.im| ^ (-(3 / 4 : ℝ))) * ‖v‖ := by gcongr
                _ = 102 * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by ring))
          (fun w hw => by
            have hwU := hball (sphere_subset_closedBall hw)
            have hrp := hwi_rpow w hw
            exact ((hSec_v w hwU.1.le hwU.2.le).2.2 v).2.2.1.trans (by
              calc 72 * Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖
                  ≤ 72 * Real.sqrt P * (2 * |z.im| ^ (-(3 / 4 : ℝ))) * ‖v‖ := by gcongr
                _ = 144 * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by ring))
          (fun w hw => by
            have hwU := hball (sphere_subset_closedBall hw)
            have hrp := hwi_rpow w hw
            exact ((hSec_v w hwU.1.le hwU.2.le).2.2 v).2.2.2.1.trans (by
              calc 51 * C_pin_c / Real.sqrt P * |w.im| ^ (-(3 / 4 : ℝ)) * ‖v‖
                  ≤ 51 * C_pin_c / Real.sqrt P * (2 * |z.im| ^ (-(3 / 4 : ℝ))) * ‖v‖ := by gcongr
                _ = 2 * (51 * C_pin_c) / Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by ring)) j
      refine ⟨hWdom, ?_, ?_⟩
      · have hmono := hM_mono _ hWdom
        have hB : 2 * C_ws * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ +
            2 * C_we * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ +
            2 * C_kf * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ +
            2 * C_vf * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ =
            2 * C_sum * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖ := by dsimp only [C_sum]; ring
        rw [hB] at hWsum
        calc R10.y0Norm ha Pr P M _ + ‖_‖ + ‖_‖
            ≤ ((j.factorial : ℝ) / r ^ j) * (2 * C_sum * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖) := by
              linarith only [hmono, hWsum, show (j.factorial : ℝ) *
                (2 * C_sum * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖) / r ^ j =
                ((j.factorial : ℝ) / r ^ j) * (2 * C_sum * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖) by ring]
          _ ≤ (2048 / |z.im| ^ j) * (2 * C_sum * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖) :=
              mul_le_mul_of_nonneg_right hcau_fac (by positivity)
          _ = 4096 * C_sum * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) / |z.im| ^ j * ‖v‖ := by ring
      · rw [← hpin_eq]
        calc ‖R10.pinX ha ω P (asmW' K K' β ν y) (iteratedDeriv j (fun w => R w v) z)‖
            ≤ ((j.factorial : ℝ) / r ^ j) * (2 * (51 * C_pin_c) / Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖) := by
              linarith only [hpin_bd, show (j.factorial : ℝ) *
                (2 * (51 * C_pin_c) / Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖) / r ^ j =
                ((j.factorial : ℝ) / r ^ j) * (2 * (51 * C_pin_c) / Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖) by ring]
          _ ≤ (2048 / |z.im| ^ j) * (2 * (51 * C_pin_c) / Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖v‖) :=
              mul_le_mul_of_nonneg_right hcau_fac (by positivity)
          _ = 4096 * (51 * C_pin_c) / Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) / |z.im| ^ j * ‖v‖ := by ring
    constructor
    · intro N_g hNg g hg
      obtain ⟨hWdom, hWbd, _⟩ := hCau_v (Q g)
      have hQg : ‖Q g‖ ≤ N_Q * N_g / Real.sqrt P := by
        calc ‖Q g‖ ≤ ‖Q‖ * ‖g‖ := Q.le_opNorm g
          _ ≤ N_Q * (N_g / Real.sqrt P) := mul_le_mul hQ hg (norm_nonneg g) hNQ
          _ = N_Q * N_g / Real.sqrt P := by ring
      have hC_le : 4096 * C_sum ≤ C_hi2 := by
        dsimp only [C_hi2, C_hi]; linarith only [hCsum_pos, hCpinc0]
      refine ⟨hWdom, hWbd.trans ?_⟩
      calc 4096 * C_sum * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) / |z.im| ^ j * ‖Q g‖
          ≤ 4096 * C_sum * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) / |z.im| ^ j * (N_Q * N_g / Real.sqrt P) :=
            mul_le_mul_of_nonneg_left hQg (by positivity)
        _ = (4096 * C_sum) * N_Q * N_g * |z.im| ^ (-(3 / 4 : ℝ)) / |z.im| ^ j := by
            field_simp [(Real.sqrt_pos.mpr hP0).ne']
        _ = (4096 * C_sum) * N_Q * N_g * P ^ (-(3 / 2 : ℝ)) * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ j := by
            rw [hid1]; ring
        _ ≤ C_hi2 * N_Q * N_g * P ^ (-(3 / 2 : ℝ)) * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ j := by gcongr
    · intro h
      obtain ⟨hWdom, hWbd, hpin_bd⟩ := hCau_v (Q (R10.burnSource ν Pr h))
      have hQh : ‖Q (R10.burnSource ν Pr h)‖ ≤ 18 * N_Q * P * ‖h‖ := by
        calc ‖Q (R10.burnSource ν Pr h)‖ ≤ ‖Q‖ * ‖R10.burnSource ν Pr h‖ := Q.le_opNorm _
          _ ≤ N_Q * (18 * P * ‖h‖) := mul_le_mul hQ (hburn_norm h) (norm_nonneg _) hNQ
          _ = 18 * N_Q * P * ‖h‖ := by ring
      have h18 : 4096 * (18 * C_sum) ≤ C_hi2 := by
        dsimp only [C_hi2, C_hi]; linarith only [hCsum_pos, hCpinc0]
      have h918 : 4096 * (918 * C_pin_c) ≤ C_hi2 := by
        dsimp only [C_hi2, C_hi]; linarith only [hCsum_pos, hCpinc0]
      refine ⟨hWdom, hWbd.trans ?_, hpin_bd.trans ?_⟩
      · calc 4096 * C_sum * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) / |z.im| ^ j * ‖Q (R10.burnSource ν Pr h)‖
            ≤ 4096 * C_sum * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) / |z.im| ^ j * (18 * N_Q * P * ‖h‖) :=
              mul_le_mul_of_nonneg_left hQh (by positivity)
          _ = (4096 * (18 * C_sum)) * N_Q * (Real.sqrt P * P * |z.im| ^ (-(3 / 4 : ℝ))) / |z.im| ^ j * ‖h‖ := by ring
          _ = (4096 * (18 * C_sum)) * N_Q * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ j * ‖h‖ := by rw [hid2]
          _ ≤ C_hi2 * N_Q * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ j * ‖h‖ := by gcongr
      · have hPdiv : P / Real.sqrt P = Real.sqrt P := by
          rw [div_eq_iff (Real.sqrt_pos.mpr hP0).ne', Real.mul_self_sqrt hP0.le]
        calc 4096 * (51 * C_pin_c) / Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) / |z.im| ^ j * ‖Q (R10.burnSource ν Pr h)‖
            ≤ 4096 * (51 * C_pin_c) / Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) / |z.im| ^ j * (18 * N_Q * P * ‖h‖) :=
              mul_le_mul_of_nonneg_left hQh (by positivity)
          _ = (4096 * (918 * C_pin_c)) * N_Q * ((P / Real.sqrt P) * |z.im| ^ (-(3 / 4 : ℝ))) / |z.im| ^ j * ‖h‖ := by ring
          _ = (4096 * (918 * C_pin_c)) * N_Q * (P⁻¹ * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ)) / |z.im| ^ j * ‖h‖ := by
              rw [hPdiv, hid3]
          _ = (4096 * (918 * C_pin_c)) * N_Q / P * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ j * ‖h‖ := by ring
          _ ≤ C_hi2 * N_Q / P * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ j * ‖h‖ := by gcongr

end HighFilteredFamily

end ThermoBlowup.BurnRows
