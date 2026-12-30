/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track K (Part 1): Uniform Diffusivity Window & `filteredkernelv4:theorem` (SEAMS S9)

Defines the cut-independent diffusivity window constant `unifEpsStar hF` (depending ONLY on
`hF : ColdFamily K K'`, strictly before any cuts `M, H, J, Kg, c₁, c₂` or pin weight `ω`),
and re-proves `BurnRows6.filteredkernelv4_theorem_family` with the repaired quantifier order
`∃ ε_star > 0, ∀ {ν}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star → ∀ {M H J Kg} {ω} (hyps), ...`.
Also exports uniform-window wrappers for `ActualK1` (`family_strip_ambient_burning` and
`driftkernelv4:*`), which are already independent of cuts.
-/
import ThermoBlowup.BurnRows6
import ThermoBlowup.ActualK1

open MeasureTheory Set Filter Topology Complex Metric ThermoBlowup.AgmonScalar
open scoped Real ComplexConjugate InnerProductSpace ENNReal BoundedContinuousFunction

namespace ThermoBlowup.Dyn.Final.K

/-! ### Section 1: Cut-independent diffusivity window `unifEpsStar` -/

/-- Single cut-independent diffusivity window constant for any cold family `hF : ColdFamily K K'`.
Combines the five upstream cut-independent windows:
1. `SpecChain.frozenallv4_five_family hF`,
2. `SpecChain.frozenallv4_strip_family hF`,
3. `BurnRows.upperbridgev4_rows_family hF`,
4. `Actual.family_strip_ambient_burning hF`,
5. `SpecChain.frozenallv4_kernel_family hF`. -/
noncomputable def unifEpsStar {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') : ℝ :=
  min (min (SpecChain.frozenallv4_five_family hF).choose
           (SpecChain.frozenallv4_strip_family hF).choose)
      (min (BurnRows.upperbridgev4_rows_family hF).choose
           (min (Actual.family_strip_ambient_burning hF).choose
                (SpecChain.frozenallv4_kernel_family hF).choose))

lemma unifEpsStar_pos {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    0 < unifEpsStar hF :=
  lt_min
    (lt_min (SpecChain.frozenallv4_five_family hF).choose_spec.1
            (SpecChain.frozenallv4_strip_family hF).choose_spec.1)
    (lt_min (BurnRows.upperbridgev4_rows_family hF).choose_spec.1
            (lt_min (Actual.family_strip_ambient_burning hF).choose_spec.1
                    (SpecChain.frozenallv4_kernel_family hF).choose_spec.1))

lemma unifEpsStar_le_five {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    unifEpsStar hF ≤ (SpecChain.frozenallv4_five_family hF).choose :=
  (min_le_left _ _).trans (min_le_left _ _)

lemma unifEpsStar_le_strip {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    unifEpsStar hF ≤ (SpecChain.frozenallv4_strip_family hF).choose :=
  (min_le_left _ _).trans (min_le_right _ _)

lemma unifEpsStar_le_ub {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    unifEpsStar hF ≤ (BurnRows.upperbridgev4_rows_family hF).choose :=
  (min_le_right _ _).trans (min_le_left _ _)

lemma unifEpsStar_le_ab {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    unifEpsStar hF ≤ (Actual.family_strip_ambient_burning hF).choose :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

lemma unifEpsStar_le_kern {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    unifEpsStar hF ≤ (SpecChain.frozenallv4_kernel_family hF).choose :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

lemma lt_one_add_five_of_unifEpsStar {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν : ℝ} (hν : ν⁻¹ < 1 + unifEpsStar hF) :
    ν⁻¹ < 1 + (SpecChain.frozenallv4_five_family hF).choose :=
  lt_of_lt_of_le hν (add_le_add le_rfl (unifEpsStar_le_five hF))

lemma lt_one_add_strip_of_unifEpsStar {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν : ℝ} (hν : ν⁻¹ < 1 + unifEpsStar hF) :
    ν⁻¹ < 1 + (SpecChain.frozenallv4_strip_family hF).choose :=
  lt_of_lt_of_le hν (add_le_add le_rfl (unifEpsStar_le_strip hF))

lemma lt_one_add_ub_of_unifEpsStar {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν : ℝ} (hν : ν⁻¹ < 1 + unifEpsStar hF) :
    ν⁻¹ < 1 + (BurnRows.upperbridgev4_rows_family hF).choose :=
  lt_of_lt_of_le hν (add_le_add le_rfl (unifEpsStar_le_ub hF))

lemma lt_one_add_ab_of_unifEpsStar {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν : ℝ} (hν : ν⁻¹ < 1 + unifEpsStar hF) :
    ν⁻¹ < 1 + (Actual.family_strip_ambient_burning hF).choose :=
  lt_of_lt_of_le hν (add_le_add le_rfl (unifEpsStar_le_ab hF))

lemma lt_one_add_kern_of_unifEpsStar {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν : ℝ} (hν : ν⁻¹ < 1 + unifEpsStar hF) :
    ν⁻¹ < 1 + (SpecChain.frozenallv4_kernel_family hF).choose :=
  lt_of_lt_of_le hν (add_le_add le_rfl (unifEpsStar_le_kern hF))

/-! ### Section 2: Uniform-window `filteredkernelv4_theorem_family` (SEAMS S9) -/

section FilteredKernelUnif

open ThermoBlowup.BurnRows

/-- Opaque bundle of `β`-independent constants for `filteredkernelv4_theorem_family_at_unifEpsStar`. -/
private structure FKConsts where
  Astar : ℝ
  B_max : ℝ
  C_Q : ℝ
  D_Q : ℝ
  C_base : ℝ
  D_base : ℝ
  C_N : ℝ
  D_N : ℝ

set_option maxHeartbeats 4000000 in
/-- **Uniform-window Theorem `filteredkernelv4:theorem`** at the cut-independent window
`unifEpsStar hF` (repaired quantifier order of `BurnRows6.filteredkernelv4_theorem_family`,
SEAMS S9). -/
theorem filteredkernelv4_theorem_family_at_unifEpsStar {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν : ℝ} (hν_lo : 1 < ν⁻¹) (hν_hi : ν⁻¹ < 1 + unifEpsStar hF)
    {M H J Kg : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
    ∃ b c C_N D_N β₀ : ℝ,
      0 < c ∧ c < b ∧ b < 1 / 1024 ∧ 0 < C_N ∧ 0 ≤ D_N ∧
      ∀ β ≥ β₀,
        let y := mZero K K' β ν
        let a := y.2.2.2.1
        let P := Pstar a
        let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
        let hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
        ∃ (ha : 0 < a) (hP0 : 0 < P) (Pr : CoupledProfile)
          (R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
          (M_prep : ℂ → GPrep a P H J Kg →L[ℂ] Y0C2Space a P M)
          (M_burn : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Y0C2Space a P M)
          (M_pin : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] ℂ)
          (K_prep : ℝ → GPrep a P H J Kg →L[ℂ] Y0C2Space a P M)
          (K_burn : ℝ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Y0C2Space a P M)
          (K_pin : ℝ → Lp ℂ 2 (ouMeasure a) →L[ℂ] ℂ),
          let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
          let P_cen := rieszP R 0 (a / 32)
          let Ps_p := rieszP R (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖)
          let Pa_p := rieszP R 0 (2 * a * pocketN0 / kumG (a / 2))
          let Q_c := (1 : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) - P_cen
          let R_Q := SpecChain.reducedRes R (a / 32)
          let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
          Pr.E = profE K K' β ν y ∧
          Pr.μ = mMu K ν a y.2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
          IsResolventOn 𝓛 (nonEig 𝓛) R ∧
          P_cen = Ps_p + Pa_p ∧
          (∀ z ∈ nonEig 𝓛, R_Q z = R z * Q_c) ∧
          DifferentiableOn ℂ R_Q U_strip ∧
          R10.pinNormDenom ω P (asmW' K K' β ν y) ≠ 0 ∧
          R10.pairFormDomain ha Fa ∧
          DifferentiableOn ℂ M_prep U_strip ∧
          DifferentiableOn ℂ M_burn U_strip ∧
          DifferentiableOn ℂ M_pin U_strip ∧
          (∀ z ∈ U_strip, ∀ v : GPrep a P H J Kg,
            ∃ hW : R10.pairFormDomain ha
                (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R_Q z (embX a P H J Kg v))),
              M_prep z v = toY0C2 (M := M) ha Pr hP0
                (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R_Q z (embX a P H J Kg v))) hW
                (R10.filterK ha ω P (asmW' K K' β ν y) z (R_Q z (embX a P H J Kg v)))
                (R10.filterV ha ω P (asmW' K K' β ν y) z (R_Q z (embX a P H J Kg v)))) ∧
          (∀ z ∈ U_strip, ∀ h : Lp ℂ 2 (ouMeasure a),
            ∃ hW : R10.pairFormDomain ha
                (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R_Q z (R10.burnSource ν Pr h))),
              M_burn z h = toY0C2 (M := M) ha Pr hP0
                (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R_Q z (R10.burnSource ν Pr h))) hW
                (R10.filterK ha ω P (asmW' K K' β ν y) z (R_Q z (R10.burnSource ν Pr h)))
                (R10.filterV ha ω P (asmW' K K' β ν y) z (R_Q z (R10.burnSource ν Pr h)))) ∧
          (∀ z ∈ U_strip, ∀ h : Lp ℂ 2 (ouMeasure a),
            M_pin z h = R10.pinX ha ω P (asmW' K K' β ν y) (R_Q z (R10.burnSource ν Pr h))) ∧
          Integrable K_prep ∧
          Integrable K_burn ∧
          Integrable K_pin ∧
          (∀ ω_f : ℝ, ∫ t : ℝ, Complex.exp (-(ω_f * t * I)) • K_prep t = M_prep (ω_f * I)) ∧
          (∀ ω_f : ℝ, ∫ t : ℝ, Complex.exp (-(ω_f * t * I)) • K_burn t = M_burn (ω_f * I)) ∧
          (∀ ω_f : ℝ, ∫ t : ℝ, Complex.exp (-(ω_f * t * I)) • K_pin t = M_pin (ω_f * I)) ∧
          (∀ t : ℝ, t ≠ 0 →
            |t| * Real.exp (b * a * |t|) * ‖K_prep t‖ ≤ C_N * a ^ D_N / P ∧
            |t| * Real.exp (b * a * |t|) * ‖K_burn t‖ ≤ C_N * a ^ D_N ∧
            |t| * Real.exp (b * a * |t|) * ‖K_pin t‖ ≤ C_N * a ^ D_N / P) ∧
          (∀ q : ℕ,
            let N_q : ℝ := (C_N * (q.factorial : ℝ) / (b - c) ^ q) * a ^ D_N
            Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_prep t‖) ∧
            ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K_prep t‖ ≤ N_q / (P * a ^ q) ∧
            Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_burn t‖) ∧
            ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K_burn t‖ ≤ N_q / a ^ q ∧
            Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pin t‖) ∧
            ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K_pin t‖ ≤ N_q / (P * a ^ q)) := by
  obtain ⟨C_dy, hC_dy, hdy_five⟩ := dyadic_inversion_of_five_bands
  have hν_five := lt_one_add_five_of_unifEpsStar hF hν_hi
  have hν_strip := lt_one_add_strip_of_unifEpsStar hF hν_hi
  have hν_ub := lt_one_add_ub_of_unifEpsStar hF hν_hi
  obtain ⟨hν1, hν2, _, _, _, _, K_proj, D_proj, β_five,
    _, _, _, _, _, hK_proj, _, _, lamS_fn, lamA_fn, lam1_fn, _, _, _, _, htend_1, _, hfive_fam⟩ :=
    (SpecChain.frozenallv4_five_family hF).choose_spec.2 hν_lo hν_five
  obtain ⟨_, _, _, _, β_strip, _, hstrip_fam⟩ :=
    (SpecChain.frozenallv4_strip_family hF).choose_spec.2 hν_lo hν_strip
  -- Upper bridge (`Cstar = 64000`)
  obtain ⟨_, _, ε_cone, C_ub, β_ub, hε_cone, _, hCub0, hub_fam⟩ :=
    (upperbridgev4_rows_family hF).choose_spec.2 hν_lo hν_ub (Cstar := 64000) (by norm_num) hM0 hω hωs hd₀
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  -- Fixed geometric parameters (`ρ = 1/64, c_strip = 1/32, γ = 1/2048, b = 1/4096, c = 1/8192`)
  let ρ : ℝ := 1 / 64
  let c_strip : ℝ := 1 / 32
  let γ : ℝ := 1 / 2048
  let b : ℝ := 1 / 4096
  let c : ℝ := 1 / 8192
  have hρ0 : 0 < ρ := by dsimp only [ρ]; norm_num
  have hρ32 : ρ < 1 / 32 := by dsimp only [ρ]; norm_num
  have hcs0 : 0 < c_strip := by dsimp only [c_strip]; norm_num
  have hcs32 : c_strip ≤ 1 / 32 := by dsimp only [c_strip]; norm_num
  have hγ0 : 0 < γ := by dsimp only [γ]; norm_num
  have hγρ : γ < ρ / 16 := by dsimp only [γ, ρ]; norm_num
  have hc0 : 0 < c := by dsimp only [c]; norm_num
  have hcb : c < b := by dsimp only [c, b]; norm_num
  have hb1024 : b < 1 / 1024 := by dsimp only [b]; norm_num
  have hb64 : b < 1 / 64 := by dsimp only [b]; norm_num
  -- Band 3: Intermediate sector (burning + prepared with `C_N = 1, D_N = 0`)
  obtain ⟨A₀_b, C_bsec, D_bsec, C_db, β_bsec, hA0b2, hCbsec0, _, hCdb0, hbsec_fam⟩ :=
    burninterv4_theorem_family hF hν1 hν2 hρ0 hρ32.le hM0.le hω hωs hd₀
  obtain ⟨A₀_p, _, _, _, _, C_psec, D_psec, C_dp, β_psec, hA0p2, _, _, _, _, hCpsec0, _,
    hCdp0, hpsec_fam⟩ :=
    preinterv4_sector_family hF hν1 hν2 hρ0 hρ32 hM0.le hH6 hJ0 hKg0 zero_le_one le_rfl hω hωs hd₀
  let Astar : ℝ := 4 * max A₀_b A₀_p
  have hAstar_ge8 : 8 ≤ Astar := by
    dsimp only [Astar]; linarith only [hA0b2, le_max_left A₀_b A₀_p]
  have hAstar0 : 0 < Astar := by linarith only [hAstar_ge8]
  -- Band 2: Transition (burning + prepared with `C_N = 1, D_N = 0`)
  obtain ⟨B_btr, C_btr, D_btr, β_btr, _, _, _, hbtr_fam⟩ :=
    burntransitionv4_rows_family hF hν1 hν2 hcs0 hcs32 hAstar0 hρ0 hρ32.le hM0.le hω hωs hd₀
  obtain ⟨B_ptr, C_ptr, D_ptr, β_ptr, _, _, _, hptr_fam⟩ :=
    preinterv4_transition_family hF hν1 hν2 hAstar0 hcs0 hcs32 hρ0 hρ32 hM0.le hH6 hJ0 hKg0
      zero_le_one le_rfl hω hωs hd₀
  let B_max : ℝ := max (max B_btr B_ptr) 2 + 1
  have hBmax_ge3 : 3 ≤ B_max := by
    dsimp only [B_max]; linarith only [le_max_right (max B_btr B_ptr) 2]
  have hBmax1 : 1 < B_max := by linarith only [hBmax_ge3]
  have hBmax2 : 2 ≤ B_max := by linarith only [hBmax_ge3]
  -- Band 1: Compact low (burning + prepared with `C_N = 1, D_N = 0`)
  obtain ⟨C_bcmp, D_bcmp, β_bcmp, hCbcmp0, hDbcmp0, hbcmp_fam⟩ :=
    burncompactv4_rows_family hF hν1 hν2 hBmax1 hρ0 hρ32.le hγ0 hγρ hM0 hω hωs hd₀
  obtain ⟨C_pcmp, D_pcmp, β_pcmp, _, _, hpcmp_fam⟩ :=
    precompactv4_rows_family hF hν1 hν2 hBmax1 hρ0 hρ32 hγ0 hγρ hM0 hH6 hJ0 hKg0
      zero_le_one le_rfl hω hωs hd₀
  -- Band 5: High-frequency filtered + high-frequency inverse at `z₀ = 3600 P² I`
  obtain ⟨_, C_hi2, β_hi, _, _, hhi_fam⟩ :=
    highv4_filtered_family hF hν1 hν2.le hM0 (lt_trans hc0 hcb) hω hωs hd₀
  obtain ⟨β_hinv, hhinv_fam⟩ := highv4_inverse_family hF (M := max M 1) (by positivity)
  -- Threshold for `lam1 / a ≥ 1 / 2` from `htend_1`
  obtain ⟨β_lam1, hlam1_lim⟩ := (Metric.tendsto_atTop.mp htend_1) (1 / 2) (by norm_num)
  -- Large `a` ensuring all geometric overlaps (`B_max a ≤ Astar a² ≤ Ps²/(2 a¹²)` etc.)
  let a_req : ℝ := max (8 * (Nat.factorial 15 : ℝ) * (Astar + 8 / ε_cone + B_max + 100)) 1000
  obtain ⟨β_abig, habig_fam⟩ := family_a_mu_large hF a_req (μ₀ := 1) one_pos
  -- Bundle opaque β-independent constants
  let C_Q_val : ℝ := 1 + K_proj * (2 : ℝ) ^ D_proj
  let D_Q_val : ℝ := (D_proj : ℝ)
  let C_sec_b_val : ℝ := 2 * max 1 (C_db ^ 2) * C_bsec
  let C_sec_p_val : ℝ := 2 * max 1 (C_dp ^ 2) * C_psec
  let C_ub_val : ℝ := 20 * C_ub * C_Q_val
  let C_hi_val : ℝ := C_hi2 * C_Q_val
  let C_base_val : ℝ :=
    max (max (max C_bcmp C_pcmp) (max C_btr C_ptr))
        (max (max C_sec_b_val C_sec_p_val) (max C_ub_val C_hi_val)) + 1
  let D_base_val : ℝ :=
    max (max (max D_bcmp D_pcmp) (max D_btr D_ptr))
        (max (max D_bsec D_psec) (D_Q_val + 24))
  let C_band_val : ℝ := max ((2 * B_max) ^ 2) 4
  let C_N_val : ℝ := 10 * C_dy * C_band_val * C_base_val
  let D_N_val : ℝ := D_base_val + 1
  obtain ⟨cs, _, _, hCQ_eq, hDQ_eq, hCb_eq, hDb_eq, hCN_eq, hDN_eq⟩ : ∃ cs : FKConsts,
      cs.Astar = Astar ∧ cs.B_max = B_max ∧ cs.C_Q = C_Q_val ∧ cs.D_Q = D_Q_val ∧
      cs.C_base = C_base_val ∧ cs.D_base = D_base_val ∧ cs.C_N = C_N_val ∧ cs.D_N = D_N_val :=
    ⟨⟨Astar, B_max, C_Q_val, D_Q_val, C_base_val, D_base_val, C_N_val, D_N_val⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hCQ_pos : 0 < cs.C_Q := by rw [hCQ_eq]; dsimp only [C_Q_val]; positivity
  have hCbase_pos : 0 < cs.C_base := by
    rw [hCb_eq]; dsimp only [C_base_val]
    have h1 : 0 ≤ C_bcmp := hCbcmp0
    have h2 : C_bcmp ≤ max (max (max C_bcmp C_pcmp) (max C_btr C_ptr))
        (max (max C_sec_b_val C_sec_p_val) (max C_ub_val C_hi_val)) :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    linarith only [h1, h2]
  have hDbase_nn : 0 ≤ cs.D_base := by
    rw [hDb_eq]; dsimp only [D_base_val]
    exact hDbcmp0.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hCband_pos : 0 < C_band_val := by
    dsimp only [C_band_val]; linarith only [le_max_right ((2 * B_max) ^ 2) 4]
  have hCN_pos : 0 < cs.C_N := by rw [hCN_eq]; dsimp only [C_N_val]; positivity
  have hDN_nn : 0 ≤ cs.D_N := by
    rw [hDN_eq]; dsimp only [D_N_val]; rw [hDb_eq] at hDbase_nn; linarith only [hDbase_nn]
  let β₀ : ℝ :=
    max (max (max β_five β_strip) (max β_ub β_lam1))
        (max (max (max β_bsec β_psec) (max β_btr β_ptr))
             (max (max β_bcmp β_pcmp) (max (max β_hi β_hinv) β_abig)))
  refine ⟨hν1, hν2, b, c, cs.C_N, cs.D_N, β₀, hc0, hcb, hb1024, hCN_pos, hDN_nn, fun β hβ => ?_⟩
  -- Unpack β ≥ each threshold
  have hβ_five : β_five ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ
  have hβ_strip : β_strip ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ
  have hβ_ub : β_ub ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ
  have hβ_lam1 : β_lam1 ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ
  have hβ_bsec : β_bsec ≤ β :=
    ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_psec : β_psec ≤ β :=
    ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_btr : β_btr ≤ β :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_ptr : β_ptr ≤ β :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_bcmp : β_bcmp ≤ β :=
    ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_pcmp : β_pcmp ≤ β :=
    ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_hi : β_hi ≤ β :=
    (((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hβ
  have hβ_hinv : β_hinv ≤ β :=
    (((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hβ
  have hβ_abig : β_abig ≤ β :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ
  -- Instantiate ONLY the primary reduced-strip package at `β` in the outer context;
  -- all secondary upstream families are unpacked locally inside small `have` blocks so their
  -- large existential tuples never pollute the outer goal motive.
  let y := mZero K K' β ν
  let a := y.2.2.2.1
  let P := Pstar a
  let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
  obtain ⟨ha, Pr, R_st, ha1, hPE, hPμ, hPF, HR_st, hPcen_split_st, _, hRQ_eq_st, hRQ_diff_st, _, _⟩ :=
    hstrip_fam β hβ_strip
  let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  let P_cen := rieszP R_st 0 (a / 32)
  let Ps_p := rieszP R_st (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖)
  let Pa_p := rieszP R_st 0 (2 * a * pocketN0 / kumG (a / 2))
  let Q_c := (1 : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
    (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) - P_cen
  let R_Q := SpecChain.reducedRes R_st (a / 32)
  let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
  have ha_big : a_req ≤ a := (habig_fam β hβ_abig ν ⟨hν1, hν2.le⟩).1
  have hburn_eq : ∀ Pr' : CoupledProfile, Pr'.E = profE K K' β ν y →
      R10.burnSource (a := a) ν Pr' = R10.burnSource (a := a) ν Pr := fun Pr' hE' => by
    unfold R10.burnSource; rw [profile_SE_eq (hE'.trans hPE.symm)]
  have hy0_eq : ∀ Pr' : CoupledProfile, Pr'.E = profE K K' β ν y →
      ∀ U, R10.y0Norm ha Pr' P M U = R10.y0Norm ha Pr P M U := fun Pr' hE' U => by
    unfold R10.y0Norm; rw [profile_SE_eq (hE'.trans hPE.symm)]
  have hriesz_congr : ∀ {R' : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))} {c₀ : ℂ} {r₀ : ℝ},
      0 ≤ r₀ → sphere c₀ r₀ ⊆ nonEig 𝓛 → (∀ z ∈ nonEig 𝓛, R' z = R_st z) →
      rieszP R' c₀ r₀ = rieszP R_st c₀ r₀ := fun {R' c₀ r₀} hr₀ hS hReq => by
    unfold rieszP; congr 1
    exact circleIntegral.integral_congr hr₀ fun u hu => by simp only [hReq u (hS hu)]
  have hrS_nn : 0 ≤ 1 / 4 * ‖pocketZ0 a ν‖ := by positivity
  have hrA_nn : 0 ≤ 2 * a * pocketN0 / kumG (a / 2) := by
    have hN0 : 0 ≤ pocketN0 := le_trans (by norm_num) four_le_pocketN0
    have hG : 0 < kumG (a / 2) := kumG_pos (by positivity)
    positivity
  -- Extract five-root data (`hSpS_L`, `hSpA_L`, `hQc_norm`, `hspec_strip`) locally
  have hfive_data :
      sphere (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) ⊆ nonEig 𝓛 ∧
      sphere (0 : ℂ) (2 * a * pocketN0 / kumG (a / 2)) ⊆ nonEig 𝓛 ∧
      ‖Q_c‖ ≤ cs.C_Q * a ^ cs.D_Q ∧
      (∀ z : ℂ, |z.re| < a / 64 → z ∉ nonEig 𝓛 →
        z = (lamS_fn β : ℂ) ∨ z = (lamA_fn β : ℂ)) := by
    obtain ⟨_, Pr_5, R_5, hPE_5, hPμ_5, hPF_5, HR_5, _, _, _, _, _, h12, h2F, hexh_5,
      hSpS_5, _, _, _, hSpA_5, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsum_5, _⟩ :=
      hfive_fam β hβ_five
    obtain ⟨h𝓛_5, hR_5⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
      (hPE_5.trans hPE.symm) (hPμ_5.trans hPμ.symm) (funext fun x => (hPF_5 x).trans (hPF x).symm) HR_5 HR_st
    have hSpS_L : sphere (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) ⊆ nonEig 𝓛 := by rwa [h𝓛_5] at hSpS_5
    have hSpA_L : sphere (0 : ℂ) (2 * a * pocketN0 / kumG (a / 2)) ⊆ nonEig 𝓛 := by rwa [h𝓛_5] at hSpA_5
    have hQc_norm : ‖Q_c‖ ≤ cs.C_Q * a ^ cs.D_Q := by
      have hPs_eq5 : rieszP R_5 (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) = Ps_p :=
        hriesz_congr hrS_nn hSpS_L hR_5
      have hPa_eq5 : rieszP R_5 0 (2 * a * pocketN0 / kumG (a / 2)) = Pa_p :=
        hriesz_congr hrA_nn hSpA_L hR_5
      rw [hPs_eq5, hPa_eq5] at hsum_5
      have hPcen_norm : ‖P_cen‖ ≤ K_proj * (a + 1) ^ D_proj := by
        have h1 : P_cen = Ps_p + Pa_p := hPcen_split_st
        rw [h1]
        have htri := norm_add_le Ps_p Pa_p
        have h3 := norm_nonneg (rieszP R_5 (a : ℂ) (a / 8))
        have h4 := norm_nonneg (rieszP R_5 (2 * (a : ℂ)) (a / 8))
        linarith only [htri, hsum_5, h3, h4]
      have h1norm : ‖(1 : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))‖ ≤ 1 :=
        ContinuousLinearMap.norm_id_le
      have hQ1 : ‖Q_c‖ ≤ 1 + K_proj * (a + 1) ^ D_proj := by
        dsimp only [Q_c]
        exact (norm_sub_le _ _).trans (add_le_add h1norm hPcen_norm)
      have ha1_2a : (a + 1) ^ D_proj ≤ (2 : ℝ) ^ D_proj * a ^ D_proj := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith only [ha1]) (by linarith only [ha1]) D_proj
      have haD_ge1 : (1 : ℝ) ≤ a ^ D_proj := one_le_pow₀ ha1
      rw [hCQ_eq, hDQ_eq]; dsimp only [C_Q_val, D_Q_val]
      rw [Real.rpow_natCast]
      have hK0 : 0 ≤ K_proj := by linarith only [hK_proj]
      calc ‖Q_c‖ ≤ 1 + K_proj * (a + 1) ^ D_proj := hQ1
        _ ≤ 1 * a ^ D_proj + K_proj * ((2 : ℝ) ^ D_proj * a ^ D_proj) :=
            add_le_add (by linarith only [haD_ge1]) (mul_le_mul_of_nonneg_left ha1_2a hK0)
        _ = (1 + K_proj * (2 : ℝ) ^ D_proj) * a ^ D_proj := by ring
    have hlam1_ge : a / 2 ≤ lam1_fn β := by
      have h1 := hlam1_lim β hβ_lam1
      rw [Real.dist_eq] at h1
      have h2 : 1 / 2 ≤ lam1_fn β / a := by linarith only [(abs_lt.mp h1).1]
      have h3 : (1 / 2 : ℝ) * a ≤ lam1_fn β := (le_div_iff₀ ha).mp h2
      linarith only [h3]
    have hspec_strip : ∀ z : ℂ, |z.re| < a / 64 → z ∉ nonEig 𝓛 →
        z = (lamS_fn β : ℂ) ∨ z = (lamA_fn β : ℂ) := by
      intro z hre hz_not
      have hre32 : -(a / 32) ≤ z.re := by linarith only [(abs_lt.mp hre).1, ha]
      have hz5 : z ∉ nonEig (coupledLin ha hν1 hν2.le Pr_5.Vm Pr_5.Bm (Pr_5.Cm hν0) (Pr_5.Rm hν0)) := by
        rwa [h𝓛_5]
      rcases (hexh_5 z hre32).mp hz5 with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; have h1 := congrArg Complex.re h
        simp only [Complex.ofReal_re] at h1
        linarith only [h1, (abs_lt.mp hre).2, hlam1_ge, ha]
      · exfalso; have h1 := congrArg Complex.re h
        simp only [Complex.ofReal_re] at h1
        linarith only [h1, (abs_lt.mp hre).2, hlam1_ge, h12, ha]
      · exfalso; have h1 := congrArg Complex.re h
        simp only [Complex.ofReal_re] at h1
        linarith only [h1, (abs_lt.mp hre).2, hlam1_ge, h12, h2F, ha]
    exact ⟨hSpS_L, hSpA_L, hQc_norm, hspec_strip⟩
  have hSpS_L := hfive_data.1
  have hSpA_L := hfive_data.2.1
  have hQc_norm := hfive_data.2.2.1
  have hspec_strip := hfive_data.2.2.2
  -- Extract `Ps` and `P ≤ 2 * Ps` locally from `hub_fam`
  have hPs_exists : ∃ Ps : ℝ, 0 < Ps ∧
      (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        Ps = asmP K K' β ν y ξm) ∧
      P ≤ 2 * Ps := by
    obtain ⟨_, _, _, Ps, hPs0, _, _, _, _, _, _, hmax_ub, _, hP_2Ps, _, _, _⟩ := hub_fam β hβ_ub
    exact ⟨Ps, hPs0, hmax_ub, hP_2Ps⟩
  obtain ⟨Ps, hPs0, hmax_ub, hP_2Ps⟩ := hPs_exists
  -- Basic quantitative bounds on `a, P, Ps`
  have ha1000 : 1000 ≤ a := (le_max_right _ _).trans ha_big
  have ha100 : 100 ≤ a := by linarith only [ha1000]
  have ha_req_lo : 8 * (Nat.factorial 15 : ℝ) * (Astar + 8 / ε_cone + B_max + 100) ≤ a :=
    (le_max_left _ _).trans ha_big
  have hP_lo_up := Pstar_bounds ha1
  have hP_up : P ≤ 4 * Real.sqrt a * Real.exp (a / 2) := hP_lo_up.2
  have hP_exp : Real.exp (a / 2) ≤ P := by
    have h1 : (1 : ℝ) ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
    show Real.exp (a / 2) ≤ Pstar a
    nlinarith only [hP_lo_up.1, h1, Real.exp_pos (a / 2)]
  have hP1 : 1 ≤ P := (Real.one_le_exp (by positivity)).trans hP_exp
  have hP0 : 0 < P := by linarith only [hP1]
  have haP : a ≤ P := by
    have hsq := Real.pow_div_factorial_le_exp (a / 2) (by positivity) 2
    norm_num [Nat.factorial] at hsq
    nlinarith only [hsq, hP_exp, ha100]
  have hPs_sq_lo : (Astar + 8 / ε_cone + B_max + 100) * a ^ 14 ≤ Ps ^ 2 / 2 := by
    have h1 : Real.exp a ≤ 4 * Ps ^ 2 := by
      have h2 : Real.exp (a / 2) ≤ 2 * Ps := hP_exp.trans hP_2Ps
      have h3 : (Real.exp (a / 2)) ^ 2 ≤ (2 * Ps) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le h2 2
      rw [← Real.exp_nat_mul] at h3
      have h4 : (2 : ℕ) * (a / 2) = a := by push_cast; ring
      rw [h4] at h3; linarith only [h3, show (2 * Ps) ^ 2 = 4 * Ps ^ 2 by ring]
    have h15 := Real.pow_div_factorial_le_exp a ha.le 15
    have h15' : a ^ 15 ≤ 4 * (Nat.factorial 15 : ℝ) * Ps ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at h15
      have hf15 : (0 : ℝ) ≤ (Nat.factorial 15 : ℝ) := by positivity
      nlinarith only [h1, h15, hf15]
    have h14 : (Astar + 8 / ε_cone + B_max + 100) * a ^ 14 ≤ a ^ 15 / (8 * (Nat.factorial 15 : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hpow15 : a ^ 15 = a * a ^ 14 := by ring
      rw [hpow15]
      calc (Astar + 8 / ε_cone + B_max + 100) * a ^ 14 * (8 * (Nat.factorial 15 : ℝ))
          = (8 * (Nat.factorial 15 : ℝ) * (Astar + 8 / ε_cone + B_max + 100)) * a ^ 14 := by ring
        _ ≤ a * a ^ 14 := mul_le_mul_of_nonneg_right ha_req_lo (pow_nonneg ha.le 14)
    have hdiv : a ^ 15 / (8 * (Nat.factorial 15 : ℝ)) ≤ Ps ^ 2 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith only [h15']
    exact h14.trans hdiv
  have hPs2_div : (Astar + 8 / ε_cone + B_max + 100) * a ^ 2 ≤ Ps ^ 2 / (2 * a ^ 12) := by
    rw [le_div_iff₀ (by positivity)]
    have : (Astar + 8 / ε_cone + B_max + 100) * a ^ 2 * (2 * a ^ 12) =
        2 * ((Astar + 8 / ε_cone + B_max + 100) * a ^ 14) := by ring
    linarith only [this, hPs_sq_lo]
  -- Extract `hSph_ρ_L`, `hP_eq_Rst`, `hpin_nz`, `hFa_dom` locally from `hbcmp_fam`
  have hbcmp_setup :
      sphere (0 : ℂ) (ρ * a) ⊆ nonEig 𝓛 ∧
      rieszP R_st 0 (ρ * a) = P_cen ∧
      R10.pinNormDenom ω P (asmW' K K' β ν y) ≠ 0 ∧
      R10.pairFormDomain ha Fa := by
    obtain ⟨_, Pr_bcmp, R_bcmp, _, _, hPE_bcmp, hPμ_bcmp, hPF_bcmp, HR_bcmp, hSph_ρ_bcmp,
      _, _, _, hP_split_bcmp, hpin_nz, hFa_dom, _, _, _⟩ := hbcmp_fam β hβ_bcmp
    obtain ⟨h𝓛_bcmp, hR_bcmp⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
      (hPE_bcmp.trans hPE.symm) (hPμ_bcmp.trans hPμ.symm)
      (funext fun x => (hPF_bcmp x).trans (hPF x).symm) HR_bcmp HR_st
    have hP_bcmp_eq : rieszP R_bcmp 0 (ρ * a) = P_cen := by
      rw [hP_split_bcmp, hriesz_congr hrS_nn hSpS_L hR_bcmp, hriesz_congr hrA_nn hSpA_L hR_bcmp]
      exact hPcen_split_st.symm
    have hSph_ρ_L : sphere (0 : ℂ) (ρ * a) ⊆ nonEig 𝓛 := by rwa [h𝓛_bcmp] at hSph_ρ_bcmp
    have hP_eq_Rst : rieszP R_st 0 (ρ * a) = P_cen := by
      rw [← hP_bcmp_eq]; exact (hriesz_congr (by positivity) hSph_ρ_L hR_bcmp).symm
    exact ⟨hSph_ρ_L, hP_eq_Rst, hpin_nz, hFa_dom⟩
  have hSph_ρ_L := hbcmp_setup.1
  have hP_eq_Rst := hbcmp_setup.2.1
  have hpin_nz := hbcmp_setup.2.2.1
  have hFa_dom := hbcmp_setup.2.2.2
  -- Identify `SpecChain.reducedRes R' (ρ * a) = R_Q` on `compactBoxOpen γ B_max a`
  have hRQ_eq_compact : ∀ {R' : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))},
      DifferentiableOn ℂ (SpecChain.reducedRes R' (ρ * a)) (compactBoxOpen γ B_max a) →
      (∀ w ∈ compactBoxOpen γ B_max a, w ∈ nonEig 𝓛 →
        SpecChain.reducedRes R' (ρ * a) w = R_st w * Q_c) →
      ∀ z ∈ compactBoxOpen γ B_max a, SpecChain.reducedRes R' (ρ * a) z = R_Q z := by
    intro R' hdiff' heq' z hz
    have hbox_sub : compactBoxOpen γ B_max a ⊆ U_strip := fun w hw => by
      show |w.re| < a / 64
      have h1 : |w.re| < 2 * γ * a := hw.1
      have h2 : 2 * γ * a < a / 64 := by dsimp only [γ]; linarith only [ha]
      exact h1.trans h2
    by_cases hzL : z ∈ nonEig 𝓛
    · exact (heq' z hz hzL).trans (hRQ_eq_st z hzL).symm
    · have hzim : z.im = 0 := by
        rcases hspec_strip z (hbox_sub hz) hzL with h | h <;> rw [h] <;> simp
      let w : ℕ → ℂ := fun n => z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I
      have hw_lim : Tendsto w atTop (𝓝 z) := by
        have h0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using
            (Complex.continuous_ofReal.tendsto 0 |>.comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const I
        simpa only [w, add_zero] using tendsto_const_nhds.add h0
      have hbox_open : IsOpen (compactBoxOpen γ B_max a) := isOpen_compactBoxOpen γ B_max a
      have hU_open : IsOpen U_strip := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
      have hw_ev : ∀ᶠ n in atTop, SpecChain.reducedRes R' (ρ * a) (w n) = R_Q (w n) := by
        filter_upwards [hw_lim.eventually (hbox_open.mem_nhds hz)] with n hn
        have hwnL : w n ∈ nonEig 𝓛 := by
          by_contra hnot
          have him_pos : 0 < (w n).im := by
            simp only [w, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
              Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, hzim, zero_add]
            positivity
          rcases hspec_strip (w n) (hbox_sub hn) hnot with h1 | h1 <;>
            (rw [h1, Complex.ofReal_im] at him_pos; exact lt_irrefl 0 him_pos)
        exact (heq' (w n) hn hwnL).trans (hRQ_eq_st (w n) hwnL).symm
      have ht1 : Tendsto (fun n => SpecChain.reducedRes R' (ρ * a) (w n)) atTop
          (𝓝 (SpecChain.reducedRes R' (ρ * a) z)) :=
        (hdiff'.continuousOn.continuousAt (hbox_open.mem_nhds hz)).tendsto.comp hw_lim
      have ht2 : Tendsto (fun n => R_Q (w n)) atTop (𝓝 (R_Q z)) :=
        (hRQ_diff_st.continuousOn.continuousAt (hU_open.mem_nhds (hbox_sub hz))).tendsto.comp hw_lim
      exact tendsto_nhds_unique ht1 (ht2.congr' (hw_ev.mono fun _ h => h.symm))
  -- Build the holomorphic multipliers `M_raw, pinOp` via `R_st z₀` at `z₀ = (3600 * P ^ 2 : ℂ) * I`
  let z₀ : ℂ := ((3600 * P ^ 2 : ℝ) : ℂ) * I
  let C_r0 : ℝ := 51 * Real.sqrt P * |z₀.im| ^ (-(3 / 4 : ℝ))
  have hhinv_data : z₀ ∈ nonEig 𝓛 ∧ ∀ v, R10.stripSup ha P M (R_st z₀ v) ≤ C_r0 * ‖v‖ := by
    obtain ⟨_, Pr_hinv, _, hPE_hinv, hPF_hinv, hPμ_hinv, _, R_hinv, HR_hinv, hhinv_at⟩ :=
      hhinv_fam β hβ_hinv ν ⟨hν1, hν2.le⟩
    obtain ⟨h𝓛_hinv, hR_hinv⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
      (hPE_hinv.trans hPE.symm) (hPμ_hinv.trans hPμ.symm)
      (funext fun x => (hPF_hinv x).trans (hPF x).symm) HR_hinv HR_st
    have hz0_im : |z₀.im| = 3600 * P ^ 2 := by
      simp only [z₀, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero, abs_of_pos (by positivity : 0 < 3600 * P ^ 2)]
    have hz0_re : |z₀.re| = 0 := by
      have h0 : z₀.re = 0 := by
        simp only [z₀, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self]
      rw [h0, abs_zero]
    obtain ⟨hz0_hinv, _, hz0_vg⟩ := hhinv_at z₀ (by linarith only [hz0_im]) (by rw [hz0_re]; positivity)
    have hz0_L : z₀ ∈ nonEig 𝓛 := by dsimp only [𝓛]; rwa [← h𝓛_hinv]
    refine ⟨hz0_L, fun v => ?_⟩
    obtain ⟨_, _, hpt, _⟩ := hz0_vg v
    rw [hR_hinv z₀ hz0_L] at hpt
    refine R10.stripSup_le (by dsimp only [C_r0]; positivity) fun x hx => ?_
    have hx' : x ∈ R10.obsStrip P (max M 1) := R10.obsStrip_mono hP1 (le_max_left M 1) hx
    exact hpt x hx'.1 hx'.2
  have hz0_L := hhinv_data.1
  have hR0_sup := hhinv_data.2
  have hRQ_fac : ∀ z : ℂ, |z.re| < a / 64 → R_Q z = R_st z₀ * (Q_c - (z - z₀) • R_Q z) :=
    reducedRes_factor_strip HR_st hz0_L hRQ_diff_st hRQ_eq_st hspec_strip
  have hR0_dom : ∀ v, R10.pairFormDomain ha (R_st z₀ v) := fun v =>
    R10.pairFormDomain.of_ouDomain (HR_st.mem z₀ hz0_L v)
  have hsP : a / 64 < P := by linarith only [haP, ha]
  obtain ⟨M_raw, pinOp, hMraw_diff, hpinOp_diff, hMraw_pt, hMraw_der⟩ :=
    holo_filtered_multiplier_derivs (M := M) (w' := asmW' K K' β ν y) ha Pr hP0 hω hωs
      (by dsimp only [C_r0]; positivity) hR0_dom hR0_sup hFa_dom hsP hRQ_diff_st hRQ_fac
  -- Define the three target operator-valued multipliers `M_prep`, `M_burn`, `M_pin`
  let compEmbX : ((Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] Y0C2Space a P M) →L[ℂ]
      (GPrep a P H J Kg →L[ℂ] Y0C2Space a P M) :=
    LinearMap.mkContinuous
      { toFun := fun T => T.comp (embX a P H J Kg)
        map_add' := fun T₁ T₂ => by ext v <;> rfl
        map_smul' := fun c T => by ext v <;> rfl }
      ‖embX a P H J Kg‖
      (fun T => (ContinuousLinearMap.opNorm_comp_le T (embX a P H J Kg)).trans (le_of_eq (mul_comm _ _)))
  let compBurnY : ((Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] Y0C2Space a P M) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) →L[ℂ] Y0C2Space a P M) :=
    LinearMap.mkContinuous
      { toFun := fun T => T.comp (R10.burnSource ν Pr)
        map_add' := fun T₁ T₂ => by ext h <;> rfl
        map_smul' := fun c T => by ext h <;> rfl }
      ‖R10.burnSource ν Pr‖
      (fun T => (ContinuousLinearMap.opNorm_comp_le T (R10.burnSource ν Pr)).trans (le_of_eq (mul_comm _ _)))
  let compBurnC : ((Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) →L[ℂ] ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun T => T.comp (R10.burnSource ν Pr)
        map_add' := fun T₁ T₂ => by ext h; rfl
        map_smul' := fun c T => by ext h; rfl }
      ‖R10.burnSource ν Pr‖
      (fun T => (ContinuousLinearMap.opNorm_comp_le T (R10.burnSource ν Pr)).trans (le_of_eq (mul_comm _ _)))
  let M_prep : ℂ → GPrep a P H J Kg →L[ℂ] Y0C2Space a P M :=
    fun w => compEmbX (M_raw w)
  let M_burn : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Y0C2Space a P M :=
    fun w => compBurnY (M_raw w)
  let M_pin : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] ℂ :=
    fun w => compBurnC (pinOp w)
  have hMprep_diff : DifferentiableOn ℂ M_prep U_strip :=
    compEmbX.differentiable.comp_differentiableOn hMraw_diff
  have hMburn_diff : DifferentiableOn ℂ M_burn U_strip :=
    compBurnY.differentiable.comp_differentiableOn hMraw_diff
  have hMpin_diff : DifferentiableOn ℂ M_pin U_strip :=
    compBurnC.differentiable.comp_differentiableOn hpinOp_diff
  have hU_open : IsOpen U_strip := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  -- Helper: `(iteratedDeriv k M_prep z) v = (iteratedDeriv k M_raw z) (embX v)` and similarly for `M_burn, M_pin`
  have hMprep_der_at : ∀ z ∈ U_strip, ∀ k : ℕ, ∀ v : GPrep a P H J Kg,
      (iteratedDeriv k M_prep z) v = (iteratedDeriv k M_raw z) (embX a P H J Kg v) := fun z hz k v => by
    have h1 := clm_iteratedDeriv compEmbX hU_open hMraw_diff k z hz
    exact congrArg (fun T => T v) h1
  have hMburn_der_at : ∀ z ∈ U_strip, ∀ k : ℕ, ∀ h : Lp ℂ 2 (ouMeasure a),
      (iteratedDeriv k M_burn z) h = (iteratedDeriv k M_raw z) (R10.burnSource ν Pr h) := fun z hz k h => by
    have h1 := clm_iteratedDeriv compBurnY hU_open hMraw_diff k z hz
    exact congrArg (fun T => T h) h1
  have hMpin_der_at : ∀ z ∈ U_strip, ∀ k : ℕ, ∀ h : Lp ℂ 2 (ouMeasure a),
      (iteratedDeriv k M_pin z) h = (iteratedDeriv k pinOp z) (R10.burnSource ν Pr h) := fun z hz k h => by
    have h1 := clm_iteratedDeriv compBurnC hU_open hpinOp_diff k z hz
    exact congrArg (fun T => T h) h1
  -- Common `a ^ D` monotonicity helper & `C_base` comparison helper
  let D_p : ℝ := cs.C_base * a ^ cs.D_base / P
  let D_b : ℝ := cs.C_base * a ^ cs.D_base
  have hDp0 : 0 ≤ D_p := by dsimp only [D_p]; positivity
  have hDb0 : 0 ≤ D_b := by dsimp only [D_b]; positivity
  have hstrip_mem : ∀ z : ℂ, |z.re| ≤ b * a → z ∈ U_strip := fun z hz => by
    show |z.re| < a / 64; dsimp only [b] at hz; linarith only [hz, ha]
  -- Helper transferring `R_Q` derivative bounds from `R' w (Q' v)` whenever `z ∈ nonEig 𝓛` and `R' = R_st` on `nonEig 𝓛`
  have hfilt_ev_eq : ∀ {z : ℂ}, z ∈ U_strip → z ∈ nonEig 𝓛 →
      ∀ {R' : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
        (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))} {v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)},
      (∀ w ∈ nonEig 𝓛, R' w = R_st w) →
      ∀ k : ℕ,
        iteratedDeriv k (fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R_Q w v)) z =
          iteratedDeriv k (fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R' w (Q_c v))) z ∧
        iteratedDeriv k (fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (R_Q w v)) z =
          iteratedDeriv k (fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (R' w (Q_c v))) z ∧
        iteratedDeriv k (fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (R_Q w v)) z =
          iteratedDeriv k (fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (R' w (Q_c v))) z ∧
        iteratedDeriv k (fun w => R10.pinX ha ω P (asmW' K K' β ν y) (R_Q w v)) z =
          iteratedDeriv k (fun w => R10.pinX ha ω P (asmW' K K' β ν y) (R' w (Q_c v))) z := by
    intro z _ hzL R' v hR' k
    have hRo_st : IsOpen (nonEig 𝓛) := by
      obtain ⟨_, _, _, hRo, _⟩ := coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
      exact hRo
    have hev : (fun w => R_Q w v) =ᶠ[𝓝 z] fun w => R' w (Q_c v) := by
      filter_upwards [hRo_st.mem_nhds hzL] with w hw
      have h1 := congrArg (fun T => T v) (hRQ_eq_st w hw)
      rw [← hR' w hw] at h1
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using h1
    have hW : (fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R_Q w v)) =ᶠ[𝓝 z]
        fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R' w (Q_c v)) :=
      hev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
    have hk : (fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (R_Q w v)) =ᶠ[𝓝 z]
        fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (R' w (Q_c v)) :=
      hev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
    have hv : (fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (R_Q w v)) =ᶠ[𝓝 z]
        fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (R' w (Q_c v)) :=
      hev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
    have hp : (fun w => R10.pinX ha ω P (asmW' K K' β ν y) (R_Q w v)) =ᶠ[𝓝 z]
        fun w => R10.pinX ha ω P (asmW' K K' β ν y) (R' w (Q_c v)) :=
      hev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
    exact ⟨hW.iteratedDeriv_eq k, hk.iteratedDeriv_eq k, hv.iteratedDeriv_eq k, hp.iteratedDeriv_eq k⟩
  -- Helper: `a ^ D ≤ a ^ cs.D_base` when `D ≤ cs.D_base`
  have hpow_le : ∀ {D : ℝ}, D ≤ cs.D_base → a ^ D ≤ a ^ cs.D_base := fun hD =>
    Real.rpow_le_rpow_of_exponent_le ha1 hD
  -- Check the 5 bands simultaneously for `M_prep`, `M_burn`, `M_pin`!
  -- Band 1 (Compact low): `|z.re| ≤ b * a`, `|z.im| ≤ B_max * a`, `k ≤ 2`
  have hB1 : ∀ z : ℂ, |z.re| ≤ b * a → |z.im| ≤ B_max * a → ∀ k : ℕ, k ≤ 2 →
      ‖iteratedDeriv k M_prep z‖ ≤ D_p / a ^ k ∧
      ‖iteratedDeriv k M_burn z‖ ≤ D_b / a ^ k ∧
      ‖iteratedDeriv k M_pin z‖ ≤ D_p / a ^ k := by
    obtain ⟨_, Pr_bcmp, R_bcmp, _, _, hPE_bcmp, hPμ_bcmp, hPF_bcmp, HR_bcmp, _,
      _, _, _, _, _, _, hRQ_diff_bcmp, hRQ_eq_bcmp, hbcmp_pts⟩ := hbcmp_fam β hβ_bcmp
    obtain ⟨_, Pr_pcmp, R_pcmp, hPE_pcmp, hPμ_pcmp, hPF_pcmp, HR_pcmp, _, _, _,
      hRQ_diff_pcmp, hRQ_eq_pcmp, hpcmp_pts⟩ := hpcmp_fam β hβ_pcmp
    obtain ⟨h𝓛_bcmp, hR_bcmp⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
      (hPE_bcmp.trans hPE.symm) (hPμ_bcmp.trans hPμ.symm)
      (funext fun x => (hPF_bcmp x).trans (hPF x).symm) HR_bcmp HR_st
    obtain ⟨h𝓛_pcmp, hR_pcmp⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
      (hPE_pcmp.trans hPE.symm) (hPμ_pcmp.trans hPμ.symm)
      (funext fun x => (hPF_pcmp x).trans (hPF x).symm) HR_pcmp HR_st
    have hP_bcmp_eq : rieszP R_bcmp 0 (ρ * a) = P_cen :=
      (hriesz_congr (by positivity) hSph_ρ_L hR_bcmp).trans hP_eq_Rst
    have hP_pcmp_eq : rieszP R_pcmp 0 (ρ * a) = P_cen :=
      (hriesz_congr (by positivity) hSph_ρ_L hR_pcmp).trans hP_eq_Rst
    have hRQ_bcmp_box : ∀ z ∈ compactBoxOpen γ B_max a,
        SpecChain.reducedRes R_bcmp (ρ * a) z = R_Q z :=
      hRQ_eq_compact hRQ_diff_bcmp fun w hw hwL => by
        have hwL' : w ∈ nonEig (coupledLin ha hν1 hν2.le Pr_bcmp.Vm Pr_bcmp.Bm (Pr_bcmp.Cm hν0) (Pr_bcmp.Rm hν0)) := by
          rwa [h𝓛_bcmp]
        rw [hRQ_eq_bcmp w hw hwL', hR_bcmp w hwL, hP_bcmp_eq]
    have hRQ_pcmp_box : ∀ z ∈ compactBoxOpen γ B_max a,
        SpecChain.reducedRes R_pcmp (ρ * a) z = R_Q z :=
      hRQ_eq_compact hRQ_diff_pcmp fun w hw hwL => by
        have hwL' : w ∈ nonEig (coupledLin ha hν1 hν2.le Pr_pcmp.Vm Pr_pcmp.Bm (Pr_pcmp.Cm hν0) (Pr_pcmp.Rm hν0)) := by
          rwa [h𝓛_pcmp]
        rw [hRQ_eq_pcmp w hw hwL', hR_pcmp w hwL, hP_pcmp_eq]
    intro z hre him k hk
    have hzU : z ∈ U_strip := hstrip_mem z hre
    have hreγ : |z.re| ≤ γ * a := by dsimp only [b, γ] at hre ⊢; linarith only [hre, ha]
    have hz_box : z ∈ compactBoxOpen γ B_max a := by
      have hγa : 0 < γ * a := mul_pos hγ0 ha
      refine ⟨by linarith only [hreγ, hγa], ?_⟩
      have h1 := Complex.norm_le_abs_re_add_abs_im z
      have h2 : γ * a < a := by dsimp only [γ]; linarith only [ha]
      linarith only [h1, hreγ, him, h2]
    have hbox_open : IsOpen (compactBoxOpen γ B_max a) := isOpen_compactBoxOpen γ B_max a
    have ha_inv_k : a ^ (-(k : ℝ)) = 1 / a ^ k := by
      rw [Real.rpow_neg ha.le, Real.rpow_natCast, one_div]
    refine ⟨?_, ?_, ?_⟩
    · -- `M_prep` on Band 1
      refine opNorm_le_of_dense_unit (div_nonneg hDp0 (pow_nonneg ha.le k)) _ fun v hv hv1 => ?_
      let v' : GPrep a P H J Kg := ⟨v, subset_closure hv⟩
      have hg : R10.PreparedLow P H J Kg (1 * a ^ (0 : ℝ)) (embX a P H J Kg v') := by
        rw [Real.rpow_zero, mul_one, ← hv1]; exact preparedLow_of_mem_GPrepDense hP0 hv
      change ‖(iteratedDeriv k M_prep z) v'‖ ≤ D_p / a ^ k
      rw [hMprep_der_at z hzU k v']
      have hder := (hMraw_der z hzU k (embX a P H J Kg v')).2.1
      have hpc := (hpcmp_pts z hreγ him k hk _ hg).2
      rw [hy0_eq Pr_pcmp hPE_pcmp] at hpc
      have hev : (fun w => R_Q w (embX a P H J Kg v')) =ᶠ[𝓝 z]
          fun w => SpecChain.reducedRes R_pcmp (ρ * a) w (embX a P H J Kg v') := by
        filter_upwards [hbox_open.mem_nhds hz_box] with w hw
        exact congrArg (fun T : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) => T (embX a P H J Kg v')) (hRQ_pcmp_box w hw).symm
      have hW_eq : (fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R_Q w (embX a P H J Kg v'))) =ᶠ[𝓝 z]
          fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (SpecChain.reducedRes R_pcmp (ρ * a) w (embX a P H J Kg v')) :=
        hev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
      have hk_eq : (fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (R_Q w (embX a P H J Kg v'))) =ᶠ[𝓝 z]
          fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (SpecChain.reducedRes R_pcmp (ρ * a) w (embX a P H J Kg v')) :=
        hev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
      have hv_eq : (fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (R_Q w (embX a P H J Kg v'))) =ᶠ[𝓝 z]
          fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (SpecChain.reducedRes R_pcmp (ρ * a) w (embX a P H J Kg v')) :=
        hev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
      dsimp only at hder hpc
      rw [hW_eq.iteratedDeriv_eq, hk_eq.iteratedDeriv_eq, hv_eq.iteratedDeriv_eq] at hder
      have hC_le : C_pcmp ≤ cs.C_base := by
        rw [hCb_eq]; dsimp only [C_base_val]
        exact (((le_max_right C_bcmp C_pcmp).trans (le_max_left _ _)).trans (le_max_left _ _)).trans
          (le_add_of_nonneg_right zero_le_one)
      have hD_le : D_pcmp ≤ cs.D_base := by
        rw [hDb_eq]; dsimp only [D_base_val]
        exact ((le_max_right C_bcmp C_pcmp |> fun _ => le_max_right D_bcmp D_pcmp).trans
          (le_max_left _ _)).trans (le_max_left _ _)
      refine hder.trans (hpc.trans ?_)
      rw [ha_inv_k]; dsimp only [D_p]
      calc C_pcmp * a ^ D_pcmp / P * (1 / a ^ k)
          = (C_pcmp * a ^ D_pcmp / P) / a ^ k := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base / P) / a ^ k :=
            div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul hC_le (hpow_le hD_le) (Real.rpow_nonneg ha.le _) hCbase_pos.le) hP0.le)
              (pow_nonneg ha.le k)
    · -- `M_burn` on Band 1
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hDb0 (pow_nonneg ha.le k)) fun h => ?_
      rw [hMburn_der_at z hzU k h]
      have hder := (hMraw_der z hzU k (R10.burnSource ν Pr h)).2.1
      have hbc := (hbcmp_pts z hreγ him k hk h).2.2.2.2.2.2
      rw [hy0_eq Pr_bcmp hPE_bcmp, hburn_eq Pr_bcmp hPE_bcmp] at hbc
      have hev : (fun w => R_Q w (R10.burnSource ν Pr h)) =ᶠ[𝓝 z]
          fun w => SpecChain.reducedRes R_bcmp (ρ * a) w (R10.burnSource ν Pr h) := by
        filter_upwards [hbox_open.mem_nhds hz_box] with w hw
        exact congrArg (fun T : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) => T (R10.burnSource ν Pr h))
          (hRQ_bcmp_box w hw).symm
      have hW_eq : (fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R_Q w (R10.burnSource ν Pr h))) =ᶠ[𝓝 z]
          fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (SpecChain.reducedRes R_bcmp (ρ * a) w (R10.burnSource ν Pr h)) :=
        hev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
      have hk_eq : (fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (R_Q w (R10.burnSource ν Pr h))) =ᶠ[𝓝 z]
          fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (SpecChain.reducedRes R_bcmp (ρ * a) w (R10.burnSource ν Pr h)) :=
        hev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
      have hv_eq : (fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (R_Q w (R10.burnSource ν Pr h))) =ᶠ[𝓝 z]
          fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (SpecChain.reducedRes R_bcmp (ρ * a) w (R10.burnSource ν Pr h)) :=
        hev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
      dsimp only at hder hbc
      rw [hW_eq.iteratedDeriv_eq, hk_eq.iteratedDeriv_eq, hv_eq.iteratedDeriv_eq] at hder
      have hC_le : C_bcmp ≤ cs.C_base := by
        rw [hCb_eq]; dsimp only [C_base_val]
        exact (((le_max_left C_bcmp C_pcmp).trans (le_max_left _ _)).trans (le_max_left _ _)).trans
          (le_add_of_nonneg_right zero_le_one)
      have hD_le : D_bcmp ≤ cs.D_base := by
        rw [hDb_eq]; dsimp only [D_base_val]
        exact ((le_max_left D_bcmp D_pcmp).trans (le_max_left _ _)).trans (le_max_left _ _)
      refine hder.trans (hbc.trans ?_)
      rw [ha_inv_k]; dsimp only [D_b]
      calc C_bcmp * a ^ D_bcmp * (1 / a ^ k) * ‖h‖
          = (C_bcmp * a ^ D_bcmp) / a ^ k * ‖h‖ := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base) / a ^ k * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul hC_le (hpow_le hD_le) (Real.rpow_nonneg ha.le _) hCbase_pos.le)
                (pow_nonneg ha.le k)) (norm_nonneg h)
    · -- `M_pin` on Band 1
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hDp0 (pow_nonneg ha.le k)) fun h => ?_
      rw [hMpin_der_at z hzU k h, (hMraw_der z hzU k (R10.burnSource ν Pr h)).2.2]
      have hbc_p := (hbcmp_pts z hreγ him k hk h).2.2.2.1
      have hbc_peq := (hbcmp_pts z hreγ him k hk h).2.2.2.2.1
      rw [hbc_peq, hburn_eq Pr_bcmp hPE_bcmp] at hbc_p
      have hev : (fun w => R_Q w (R10.burnSource ν Pr h)) =ᶠ[𝓝 z]
          fun w => SpecChain.reducedRes R_bcmp (ρ * a) w (R10.burnSource ν Pr h) := by
        filter_upwards [hbox_open.mem_nhds hz_box] with w hw
        exact congrArg (fun T : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) => T (R10.burnSource ν Pr h))
          (hRQ_bcmp_box w hw).symm
      have hp_eq : (fun w => R10.pinX ha ω P (asmW' K K' β ν y) (R_Q w (R10.burnSource ν Pr h))) =ᶠ[𝓝 z]
          fun w => R10.pinX ha ω P (asmW' K K' β ν y) (SpecChain.reducedRes R_bcmp (ρ * a) w (R10.burnSource ν Pr h)) :=
        hev.mono fun w hw => by dsimp only at hw ⊢; rw [hw]
      rw [hp_eq.iteratedDeriv_eq]
      have hC_le : C_bcmp ≤ cs.C_base := by
        rw [hCb_eq]; dsimp only [C_base_val]
        exact (((le_max_left C_bcmp C_pcmp).trans (le_max_left _ _)).trans (le_max_left _ _)).trans
          (le_add_of_nonneg_right zero_le_one)
      have hD_le : D_bcmp ≤ cs.D_base := by
        rw [hDb_eq]; dsimp only [D_base_val]
        exact ((le_max_left D_bcmp D_pcmp).trans (le_max_left _ _)).trans (le_max_left _ _)
      refine hbc_p.trans ?_
      rw [ha_inv_k]; dsimp only [D_p]
      calc C_bcmp * a ^ D_bcmp / P * (1 / a ^ k) * ‖h‖
          = (C_bcmp * a ^ D_bcmp / P) / a ^ k * ‖h‖ := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base / P) / a ^ k * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (div_le_div_of_nonneg_right
                  (mul_le_mul hC_le (hpow_le hD_le) (Real.rpow_nonneg ha.le _) hCbase_pos.le) hP0.le)
                (pow_nonneg ha.le k)) (norm_nonneg h)
  -- Band 2 (Transition): `|z.re| ≤ b * a`, `B_max * a ≤ ‖z‖ ≤ Astar * a ^ 2`, `k ≤ 2`
  have hB2 : ∀ z : ℂ, |z.re| ≤ b * a → B_max * a ≤ ‖z‖ → ‖z‖ ≤ Astar * a ^ 2 → ∀ k : ℕ, k ≤ 2 →
      ‖iteratedDeriv k M_prep z‖ ≤ D_p / ‖z‖ ^ k ∧
      ‖iteratedDeriv k M_burn z‖ ≤ D_b / ‖z‖ ^ k ∧
      ‖iteratedDeriv k M_pin z‖ ≤ D_p / ‖z‖ ^ k := by
    obtain ⟨_, Pr_btr, R_btr, _, _, _, _, hPE_btr, hPμ_btr, hPF_btr, HR_btr, _, _,
      _, _, _, _, _, _, _, _, _, _, hbtr_pts⟩ := hbtr_fam β hβ_btr
    obtain ⟨_, Pr_ptr, R_ptr, _, _, _, _, hPE_ptr, hPμ_ptr, hPF_ptr, HR_ptr,
      _, _, _, _, _, _, _, hptr_pts⟩ := hptr_fam β hβ_ptr
    obtain ⟨h𝓛_btr, hR_btr⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
      (hPE_btr.trans hPE.symm) (hPμ_btr.trans hPμ.symm)
      (funext fun x => (hPF_btr x).trans (hPF x).symm) HR_btr HR_st
    obtain ⟨_, hR_ptr⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
      (hPE_ptr.trans hPE.symm) (hPμ_ptr.trans hPμ.symm)
      (funext fun x => (hPF_ptr x).trans (hPF x).symm) HR_ptr HR_st
    have hP_btr_eq : rieszP R_btr 0 (ρ * a) = P_cen :=
      (hriesz_congr (by positivity) hSph_ρ_L hR_btr).trans hP_eq_Rst
    have hP_ptr_eq : rieszP R_ptr 0 (ρ * a) = P_cen :=
      (hriesz_congr (by positivity) hSph_ρ_L hR_ptr).trans hP_eq_Rst
    intro z hre hzlo hzhi k hk
    have hzU : z ∈ U_strip := hstrip_mem z hre
    have hre_cs : -(c_strip / 2 * a) ≤ z.re := by
      have h1 := (abs_le.mp hre).1; dsimp only [b, c_strip] at h1 ⊢; linarith only [h1, ha]
    have hz_btr : B_btr * a ≤ ‖z‖ := by
      have h1 : B_btr ≤ B_max := by
        dsimp only [B_max]; linarith only [(le_max_left B_btr B_ptr).trans (le_max_left _ 2)]
      nlinarith only [h1, hzlo, ha]
    have hz_ptr : B_ptr * a ≤ ‖z‖ := by
      have h1 : B_ptr ≤ B_max := by
        dsimp only [B_max]; linarith only [(le_max_right B_btr B_ptr).trans (le_max_left _ 2)]
      nlinarith only [h1, hzlo, ha]
    obtain ⟨hzL_btr, _, hbtr_at⟩ := hbtr_pts z hre_cs hz_btr hzhi
    obtain ⟨hzL_ptr, _, hptr_at⟩ := hptr_pts z hre_cs hz_ptr hzhi
    have hzL : z ∈ nonEig 𝓛 := by dsimp only [𝓛]; rwa [← h𝓛_btr]
    have hz_pos : 0 < ‖z‖ := by nlinarith only [hBmax_ge3, hzlo, ha]
    refine ⟨?_, ?_, ?_⟩
    · -- `M_prep` on Band 2
      refine opNorm_le_of_dense_unit (div_nonneg hDp0 (pow_nonneg hz_pos.le k)) _ fun v hv hv1 => ?_
      let v' : GPrep a P H J Kg := ⟨v, subset_closure hv⟩
      have hg : R10.PreparedLow P H J Kg (1 * a ^ (0 : ℝ)) (embX a P H J Kg v') := by
        rw [Real.rpow_zero, mul_one, ← hv1]; exact preparedLow_of_mem_GPrepDense hP0 hv
      change ‖(iteratedDeriv k M_prep z) v'‖ ≤ D_p / ‖z‖ ^ k
      rw [hMprep_der_at z hzU k v']
      have hder := (hMraw_der z hzU k (embX a P H J Kg v')).2.1
      have hpt := ((hptr_at _ hg).2.2 k hk).2
      rw [hy0_eq Pr_ptr hPE_ptr, hP_ptr_eq] at hpt
      obtain ⟨hWeq, hkeq, hveq, _⟩ := hfilt_ev_eq hzU hzL (v := embX a P H J Kg v') hR_ptr k
      dsimp only at hder hpt
      rw [hWeq, hkeq, hveq] at hder
      have hC_le : C_ptr ≤ cs.C_base := by
        rw [hCb_eq]; dsimp only [C_base_val]
        exact (((le_max_right C_btr C_ptr).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
          (le_add_of_nonneg_right zero_le_one)
      have hD_le : D_ptr ≤ cs.D_base := by
        rw [hDb_eq]; dsimp only [D_base_val]
        exact ((le_max_right D_btr D_ptr).trans (le_max_right _ _)).trans (le_max_left _ _)
      refine hder.trans (hpt.trans ?_)
      dsimp only [D_p]
      rw [← div_div]
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right
          (mul_le_mul hC_le (hpow_le hD_le) (Real.rpow_nonneg ha.le _) hCbase_pos.le) hP0.le)
        (pow_nonneg hz_pos.le k)
    · -- `M_burn` on Band 2
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hDb0 (pow_nonneg hz_pos.le k)) fun h => ?_
      rw [hMburn_der_at z hzU k h]
      have hder := (hMraw_der z hzU k (R10.burnSource ν Pr h)).2.1
      have hbt := (hbtr_at k hk h).2.2.2
      rw [hy0_eq Pr_btr hPE_btr, hburn_eq Pr_btr hPE_btr, hP_btr_eq] at hbt
      obtain ⟨hWeq, hkeq, hveq, _⟩ := hfilt_ev_eq hzU hzL (v := R10.burnSource ν Pr h) hR_btr k
      dsimp only at hder hbt
      rw [hWeq, hkeq, hveq] at hder
      have hC_le : C_btr ≤ cs.C_base := by
        rw [hCb_eq]; dsimp only [C_base_val]
        exact (((le_max_left C_btr C_ptr).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
          (le_add_of_nonneg_right zero_le_one)
      have hD_le : D_btr ≤ cs.D_base := by
        rw [hDb_eq]; dsimp only [D_base_val]
        exact ((le_max_left D_btr D_ptr).trans (le_max_right _ _)).trans (le_max_left _ _)
      refine hder.trans (hbt.trans ?_)
      dsimp only [D_b]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (mul_le_mul hC_le (hpow_le hD_le) (Real.rpow_nonneg ha.le _) hCbase_pos.le)
          (pow_nonneg hz_pos.le k)) (norm_nonneg h)
    · -- `M_pin` on Band 2
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hDp0 (pow_nonneg hz_pos.le k)) fun h => ?_
      rw [hMpin_der_at z hzU k h, (hMraw_der z hzU k (R10.burnSource ν Pr h)).2.2]
      have hbt_p := (hbtr_at k hk h).2.1.2.2.2.1
      have hbt_peq := (hbtr_at k hk h).2.1.2.2.2.2
      rw [hbt_peq, hburn_eq Pr_btr hPE_btr, hP_btr_eq] at hbt_p
      obtain ⟨_, _, _, hpeq⟩ := hfilt_ev_eq hzU hzL (v := R10.burnSource ν Pr h) hR_btr k
      rw [hpeq]
      have hC_le : C_btr ≤ cs.C_base := by
        rw [hCb_eq]; dsimp only [C_base_val]
        exact (((le_max_left C_btr C_ptr).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
          (le_add_of_nonneg_right zero_le_one)
      have hD_le : D_btr ≤ cs.D_base := by
        rw [hDb_eq]; dsimp only [D_base_val]
        exact ((le_max_left D_btr D_ptr).trans (le_max_right _ _)).trans (le_max_left _ _)
      refine hbt_p.trans ?_
      dsimp only [D_p]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right
            (mul_le_mul hC_le (hpow_le hD_le) (Real.rpow_nonneg ha.le _) hCbase_pos.le) hP0.le)
          (pow_nonneg hz_pos.le k)) (norm_nonneg h)
  -- Band 3 (Intermediate sector): `|z.re| ≤ b * a`, `Astar * a ^ 2 ≤ ‖z‖ ≤ Ps ^ 2 / (2 * a ^ 12)`, `k ≤ 2`
  have hB3 : ∀ z : ℂ, |z.re| ≤ b * a → Astar * a ^ 2 ≤ ‖z‖ → ‖z‖ ≤ Ps ^ 2 / (2 * a ^ 12) →
      ∀ k : ℕ, k ≤ 2 →
        ‖iteratedDeriv k M_prep z‖ ≤ D_p / ‖z‖ ^ k ∧
        ‖iteratedDeriv k M_burn z‖ ≤ D_b / ‖z‖ ^ k ∧
        ‖iteratedDeriv k M_pin z‖ ≤ D_p / ‖z‖ ^ k := by
    obtain ⟨_, Pr_bsec, R_bsec, Ps_bsec, _, _, _, hPE_bsec, hPμ_bsec, hPF_bsec, HR_bsec, _, _,
      hmax_bsec, _, _, _, _, _, _, _, _, _, hbsec_wider, hbsec_der⟩ := hbsec_fam β hβ_bsec
    obtain ⟨_, Pr_psec, R_psec, Ps_psec, _, _, _, hPE_psec, hPμ_psec, hPF_psec, HR_psec,
      hmax_psec, _, _, _, _, _, _, _, hpsec_der⟩ := hpsec_fam β hβ_psec
    obtain ⟨h𝓛_bsec, hR_bsec⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
      (hPE_bsec.trans hPE.symm) (hPμ_bsec.trans hPμ.symm)
      (funext fun x => (hPF_bsec x).trans (hPF x).symm) HR_bsec HR_st
    obtain ⟨_, hR_psec⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
      (hPE_psec.trans hPE.symm) (hPμ_psec.trans hPμ.symm)
      (funext fun x => (hPF_psec x).trans (hPF x).symm) HR_psec HR_st
    have hP_bsec_eq : rieszP R_bsec 0 (ρ * a) = P_cen :=
      (hriesz_congr (by positivity) hSph_ρ_L hR_bsec).trans hP_eq_Rst
    have hP_psec_eq : rieszP R_psec 0 (ρ * a) = P_cen :=
      (hriesz_congr (by positivity) hSph_ρ_L hR_psec).trans hP_eq_Rst
    have hPs_bsec_eq : Ps_bsec = Ps := by
      obtain ⟨ξ₁, hξ₁, hm₁, hP₁⟩ := hmax_bsec
      obtain ⟨ξ₂, hξ₂, hm₂, hP₂⟩ := hmax_ub
      rw [hP₁, hP₂]; unfold asmP; rw [le_antisymm (hm₂ ξ₁ hξ₁) (hm₁ ξ₂ hξ₂)]
    have hPs_psec_eq : Ps_psec = Ps := by
      obtain ⟨ξ₁, hξ₁, hm₁, hP₁⟩ := hmax_psec
      obtain ⟨ξ₂, hξ₂, hm₂, hP₂⟩ := hmax_ub
      rw [hP₁, hP₂]; unfold asmP; rw [le_antisymm (hm₂ ξ₁ hξ₁) (hm₁ ξ₂ hξ₂)]
    intro z hre hzlo hzhi k hk
    have hzU : z ∈ U_strip := hstrip_mem z hre
    have hz_pos : 0 < ‖z‖ := by nlinarith only [hAstar_ge8, hzlo, ha1]
    have hre384 : -(1 / 384 * ‖z‖) ≤ z.re := by
      have h1 := (abs_le.mp hre).1
      have h2 : a ≤ a ^ 2 := by nlinarith only [ha1]
      dsimp only [b] at h1
      nlinarith only [h1, hzlo, hAstar_ge8, h2, ha]
    have h2A0b : 2 * A₀_b * a ^ 2 ≤ ‖z‖ := by
      have h1 : 2 * A₀_b ≤ Astar := by dsimp only [Astar]; linarith only [le_max_left A₀_b A₀_p, hA0b2]
      nlinarith only [h1, hzlo, sq_nonneg a]
    have h2A0p : 2 * A₀_p * a ^ 2 ≤ ‖z‖ := by
      have h1 : 2 * A₀_p ≤ Astar := by dsimp only [Astar]; linarith only [le_max_right A₀_b A₀_p, hA0p2]
      nlinarith only [h1, hzlo, sq_nonneg a]
    have hzhi_b : ‖z‖ ≤ Ps_bsec ^ 2 / (2 * a ^ 12) := by rwa [hPs_bsec_eq]
    have hzhi_p : ‖z‖ ≤ Ps_psec ^ 2 / (2 * a ^ 12) := by rwa [hPs_psec_eq]
    have hzL : z ∈ nonEig 𝓛 := by
      have hre192 : -(1 / 192 * ‖z‖) ≤ z.re := by linarith only [hre384, hz_pos]
      have hA0b_lo : A₀_b * a ^ 2 ≤ ‖z‖ := by nlinarith only [h2A0b, hA0b2, sq_nonneg a]
      have hzhi_w : ‖z‖ ≤ Ps_bsec ^ 2 / a ^ 12 := by
        have h1 : Ps_bsec ^ 2 / (2 * a ^ 12) ≤ Ps_bsec ^ 2 / a ^ 12 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [sq_nonneg Ps_bsec, pow_nonneg ha.le 12]
        exact hzhi_b.trans h1
      have h1 := (hbsec_wider z hre192 hA0b_lo hzhi_w).1
      dsimp only [𝓛]; rwa [← h𝓛_bsec]
    have hfac_k : (k.factorial : ℝ) ≤ 2 := by interval_cases k <;> norm_num [Nat.factorial]
    refine ⟨?_, ?_, ?_⟩
    · -- `M_prep` on Band 3
      refine opNorm_le_of_dense_unit (div_nonneg hDp0 (pow_nonneg hz_pos.le k)) _ fun v hv hv1 => ?_
      let v' : GPrep a P H J Kg := ⟨v, subset_closure hv⟩
      have hg : R10.PreparedLow P H J Kg (1 * a ^ (0 : ℝ)) (embX a P H J Kg v') := by
        rw [Real.rpow_zero, mul_one, ← hv1]; exact preparedLow_of_mem_GPrepDense hP0 hv
      change ‖(iteratedDeriv k M_prep z) v'‖ ≤ D_p / ‖z‖ ^ k
      rw [hMprep_der_at z hzU k v']
      have hder := (hMraw_der z hzU k (embX a P H J Kg v')).2.1
      have hps := (hpsec_der z hre384 h2A0p hzhi_p _ hg k).2
      rw [hy0_eq Pr_psec hPE_psec, hP_psec_eq] at hps
      obtain ⟨hWeq, hkeq, hveq, _⟩ := hfilt_ev_eq hzU hzL (v := embX a P H J Kg v') hR_psec k
      rw [hWeq, hkeq, hveq] at hder
      have hCk : (k.factorial : ℝ) * C_dp ^ k * C_psec ≤ cs.C_base := by
        have hCdp_k : C_dp ^ k ≤ max 1 (C_dp ^ 2) := by
          interval_cases k
          · simp
          · rw [pow_one]
            by_cases hc1 : C_dp ≤ 1
            · exact hc1.trans (le_max_left _ _)
            · push Not at hc1; exact (by nlinarith only [hc1] : C_dp ≤ C_dp ^ 2).trans (le_max_right _ _)
          · exact le_max_right _ _
        have h1 : (k.factorial : ℝ) * C_dp ^ k * C_psec ≤ C_sec_p_val := by
          dsimp only [C_sec_p_val]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hfac_k hCdp_k (pow_nonneg hCdp0.le k) zero_le_two) hCpsec0.le
        have h2 : C_sec_p_val ≤ cs.C_base := by
          rw [hCb_eq]; dsimp only [C_base_val]
          exact (((le_max_right C_sec_b_val C_sec_p_val).trans (le_max_left _ _)).trans (le_max_right _ _)).trans
            (le_add_of_nonneg_right zero_le_one)
        exact h1.trans h2
      have hD_le : D_psec ≤ cs.D_base := by
        rw [hDb_eq]; dsimp only [D_base_val]
        exact ((le_max_right D_bsec D_psec).trans (le_max_left _ _)).trans (le_max_right _ _)
      refine hder.trans (hps.trans ?_)
      dsimp only [D_p]
      calc (k.factorial : ℝ) * C_dp ^ k * (C_psec * a ^ D_psec / P) / ‖z‖ ^ k
          = (((k.factorial : ℝ) * C_dp ^ k * C_psec) * a ^ D_psec / P) / ‖z‖ ^ k := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base / P) / ‖z‖ ^ k :=
            div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul hCk (hpow_le hD_le) (Real.rpow_nonneg ha.le _) hCbase_pos.le) hP0.le)
              (pow_nonneg hz_pos.le k)
    · -- `M_burn` on Band 3
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hDb0 (pow_nonneg hz_pos.le k)) fun h => ?_
      rw [hMburn_der_at z hzU k h]
      have hder := (hMraw_der z hzU k (R10.burnSource ν Pr h)).2.1
      have hbs := (hbsec_der z hre384 h2A0b hzhi_b k h).2.2.2
      rw [hy0_eq Pr_bsec hPE_bsec, hburn_eq Pr_bsec hPE_bsec, hP_bsec_eq] at hbs
      obtain ⟨hWeq, hkeq, hveq, _⟩ := hfilt_ev_eq hzU hzL (v := R10.burnSource ν Pr h) hR_bsec k
      dsimp only at hder hbs
      rw [hWeq, hkeq, hveq] at hder
      have hCk : (k.factorial : ℝ) * C_db ^ k * C_bsec ≤ cs.C_base := by
        have hCdb_k : C_db ^ k ≤ max 1 (C_db ^ 2) := by
          interval_cases k
          · simp
          · rw [pow_one]
            by_cases hc1 : C_db ≤ 1
            · exact hc1.trans (le_max_left _ _)
            · push Not at hc1; exact (by nlinarith only [hc1] : C_db ≤ C_db ^ 2).trans (le_max_right _ _)
          · exact le_max_right _ _
        have h1 : (k.factorial : ℝ) * C_db ^ k * C_bsec ≤ C_sec_b_val := by
          dsimp only [C_sec_b_val]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hfac_k hCdb_k (pow_nonneg hCdb0.le k) zero_le_two) hCbsec0.le
        have h2 : C_sec_b_val ≤ cs.C_base := by
          rw [hCb_eq]; dsimp only [C_base_val]
          exact (((le_max_left C_sec_b_val C_sec_p_val).trans (le_max_left _ _)).trans (le_max_right _ _)).trans
            (le_add_of_nonneg_right zero_le_one)
        exact h1.trans h2
      have hD_le : D_bsec ≤ cs.D_base := by
        rw [hDb_eq]; dsimp only [D_base_val]
        exact ((le_max_left D_bsec D_psec).trans (le_max_left _ _)).trans (le_max_right _ _)
      refine hder.trans (hbs.trans ?_)
      dsimp only [D_b]
      calc (k.factorial : ℝ) * C_db ^ k * (C_bsec * a ^ D_bsec) / ‖z‖ ^ k * ‖h‖
          = (((k.factorial : ℝ) * C_db ^ k * C_bsec) * a ^ D_bsec) / ‖z‖ ^ k * ‖h‖ := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base) / ‖z‖ ^ k * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul hCk (hpow_le hD_le) (Real.rpow_nonneg ha.le _) hCbase_pos.le)
                (pow_nonneg hz_pos.le k)) (norm_nonneg h)
    · -- `M_pin` on Band 3
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hDp0 (pow_nonneg hz_pos.le k)) fun h => ?_
      rw [hMpin_der_at z hzU k h, (hMraw_der z hzU k (R10.burnSource ν Pr h)).2.2]
      have hbs_p := (hbsec_der z hre384 h2A0b hzhi_b k h).2.1.2.2.2.1
      have hbs_peq := (hbsec_der z hre384 h2A0b hzhi_b k h).2.1.2.2.2.2
      rw [hbs_peq, hburn_eq Pr_bsec hPE_bsec, hP_bsec_eq] at hbs_p
      obtain ⟨_, _, _, hpeq⟩ := hfilt_ev_eq hzU hzL (v := R10.burnSource ν Pr h) hR_bsec k
      rw [hpeq]
      have hCk : (k.factorial : ℝ) * C_db ^ k * C_bsec ≤ cs.C_base := by
        have hCdb_k : C_db ^ k ≤ max 1 (C_db ^ 2) := by
          interval_cases k
          · simp
          · rw [pow_one]
            by_cases hc1 : C_db ≤ 1
            · exact hc1.trans (le_max_left _ _)
            · push Not at hc1; exact (by nlinarith only [hc1] : C_db ≤ C_db ^ 2).trans (le_max_right _ _)
          · exact le_max_right _ _
        have h1 : (k.factorial : ℝ) * C_db ^ k * C_bsec ≤ C_sec_b_val := by
          dsimp only [C_sec_b_val]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hfac_k hCdb_k (pow_nonneg hCdb0.le k) zero_le_two) hCbsec0.le
        have h2 : C_sec_b_val ≤ cs.C_base := by
          rw [hCb_eq]; dsimp only [C_base_val]
          exact (((le_max_left C_sec_b_val C_sec_p_val).trans (le_max_left _ _)).trans (le_max_right _ _)).trans
            (le_add_of_nonneg_right zero_le_one)
        exact h1.trans h2
      have hD_le : D_bsec ≤ cs.D_base := by
        rw [hDb_eq]; dsimp only [D_base_val]
        exact ((le_max_left D_bsec D_psec).trans (le_max_left _ _)).trans (le_max_right _ _)
      refine hbs_p.trans ?_
      dsimp only [D_p]
      calc (k.factorial : ℝ) * C_db ^ k * (C_bsec * a ^ D_bsec / P) / ‖z‖ ^ k * ‖h‖
          = (((k.factorial : ℝ) * C_db ^ k * C_bsec) * a ^ D_bsec / P) / ‖z‖ ^ k * ‖h‖ := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base / P) / ‖z‖ ^ k * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (div_le_div_of_nonneg_right
                  (mul_le_mul hCk (hpow_le hD_le) (Real.rpow_nonneg ha.le _) hCbase_pos.le) hP0.le)
                (pow_nonneg hz_pos.le k)) (norm_nonneg h)
  -- Band 4 (Upper bridge): `|z.re| ≤ b * a`, `Ps ^ 2 / (2 * a ^ 12) ≤ ‖z‖`, `|z.im| ≤ 8000 * P ^ 2`, `k ≤ 2`
  have hB4 : ∀ z : ℂ, |z.re| ≤ b * a → Ps ^ 2 / (2 * a ^ 12) ≤ ‖z‖ → |z.im| ≤ 8000 * P ^ 2 →
      ∀ k : ℕ, k ≤ 2 →
        ‖iteratedDeriv k M_prep z‖ ≤ D_p / ‖z‖ ^ k ∧
        ‖iteratedDeriv k M_burn z‖ ≤ D_b / ‖z‖ ^ k ∧
        ‖iteratedDeriv k M_pin z‖ ≤ D_p / ‖z‖ ^ k := by
    obtain ⟨_, Pr_ub, R_ub, Ps_ub, _, hPE_ub, hPμ_ub, hPF_ub, HR_ub, _, _, hmax_ub',
      _, _, _, _, hub_pts⟩ := hub_fam β hβ_ub
    obtain ⟨h𝓛_ub, hR_ub⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
      (hPE_ub.trans hPE.symm) (hPμ_ub.trans hPμ.symm)
      (funext fun x => (hPF_ub x).trans (hPF x).symm) HR_ub HR_st
    have hPs_ub_eq : Ps_ub = Ps := by
      obtain ⟨ξ₁, hξ₁, hm₁, hP₁⟩ := hmax_ub'
      obtain ⟨ξ₂, hξ₂, hm₂, hP₂⟩ := hmax_ub
      rw [hP₁, hP₂]; unfold asmP; rw [le_antisymm (hm₂ ξ₁ hξ₁) (hm₁ ξ₂ hξ₂)]
    intro z hre hzlo him_hi k hk
    have hzU : z ∈ U_strip := hstrip_mem z hre
    have hPs_lo4 : Ps ^ 2 / (4 * a ^ 12) ≤ ‖z‖ := by
      have : Ps ^ 2 / (4 * a ^ 12) ≤ Ps ^ 2 / (2 * a ^ 12) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [sq_nonneg Ps, pow_nonneg ha.le 12]
      exact this.trans hzlo
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hPs_lo4
    have hba_small : b * a ≤ Ps ^ 2 / (4 * a ^ 12) := by
      have h8e_pos : 0 < 8 / ε_cone := by positivity
      have h2 : 100 * a ^ 2 ≤ Ps ^ 2 / (2 * a ^ 12) := by
        have : 100 ≤ Astar + 8 / ε_cone + B_max + 100 := by linarith only [hAstar0, h8e_pos, hBmax_ge3]
        nlinarith only [this, hPs2_div, sq_nonneg a]
      have h4 : 2 * b * a ≤ Ps ^ 2 / (2 * a ^ 12) := by
        have ha2 : a ≤ a ^ 2 := by nlinarith only [ha1]
        dsimp only [b]; nlinarith only [h2, ha2, ha]
      linarith only [h4, show Ps ^ 2 / (2 * a ^ 12) = 2 * (Ps ^ 2 / (4 * a ^ 12)) by ring]
    have him_lo : Ps ^ 2 / (4 * a ^ 12) ≤ |z.im| := by
      have h1 := Complex.norm_le_abs_re_add_abs_im z
      have h2eq : Ps ^ 2 / (2 * a ^ 12) = 2 * (Ps ^ 2 / (4 * a ^ 12)) := by ring
      have hzlo' : 2 * (Ps ^ 2 / (4 * a ^ 12)) ≤ ‖z‖ := by rwa [← h2eq]
      have hre4 : |z.re| ≤ Ps ^ 2 / (4 * a ^ 12) := hre.trans hba_small
      have hsum : 2 * (Ps ^ 2 / (4 * a ^ 12)) ≤ |z.re| + |z.im| := hzlo'.trans h1
      linarith only [hre4, hsum]
    have hre_cone : |z.re| ≤ ε_cone / 2 * |z.im| := by
      have h1 : (8 / ε_cone) * a ^ 2 ≤ Ps ^ 2 / (2 * a ^ 12) := by
        have : 8 / ε_cone ≤ Astar + 8 / ε_cone + B_max + 100 := by linarith only [hAstar0, hBmax_ge3]
        nlinarith only [this, hPs2_div, sq_nonneg a]
      have h2 : (4 / ε_cone) * a ≤ Ps ^ 2 / (4 * a ^ 12) := by
        have ha2 : a ≤ a ^ 2 := by nlinarith only [ha1]
        have h2a : (4 / ε_cone) * a ≤ (4 / ε_cone) * a ^ 2 := mul_le_mul_of_nonneg_left ha2 (by positivity)
        have hhalf : (4 / ε_cone) * a ^ 2 = ((8 / ε_cone) * a ^ 2) / 2 := by ring
        linarith only [h2a, hhalf, h1, show Ps ^ 2 / (2 * a ^ 12) = 2 * (Ps ^ 2 / (4 * a ^ 12)) by ring]
      have h3 : (4 / ε_cone) * a ≤ |z.im| := h2.trans him_lo
      have h4 : 2 * a ≤ ε_cone / 2 * |z.im| := by
        have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ε_cone / 2)
        have heq : ε_cone / 2 * ((4 / ε_cone) * a) = 2 * a := by field_simp [hε_cone.ne']; ring
        linarith only [this, heq]
      have h5 : b * a ≤ 2 * a := by dsimp only [b]; linarith only [ha]
      linarith only [hre, h5, h4]
    have hz_hi64 : ‖z‖ ≤ 64000 * Ps ^ 2 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im z
      have hbaP2 : b * a ≤ 8000 * P ^ 2 := by
        dsimp only [b]; nlinarith only [haP, hP1]
      have hP2_4Ps2 : P ^ 2 ≤ 4 * Ps ^ 2 := by nlinarith only [hP_2Ps, hP0, hPs0]
      linarith only [h1, hre, him_hi, hbaP2, hP2_4Ps2]
    have hPs_lo4' : Ps_ub ^ 2 / (4 * a ^ 12) ≤ ‖z‖ := by rw [hPs_ub_eq]; exact hPs_lo4
    have hz_hi64' : ‖z‖ ≤ 64000 * Ps_ub ^ 2 := by rw [hPs_ub_eq]; exact hz_hi64
    obtain ⟨hzL_ub, hub_at⟩ := hub_pts z hre_cone hPs_lo4' hz_hi64'
    have hzL : z ∈ nonEig 𝓛 := by dsimp only [𝓛]; rwa [← h𝓛_ub]
    have hD_ub : cs.D_Q + 24 ≤ cs.D_base := by
      rw [hDb_eq, hDQ_eq]; dsimp only [D_base_val, D_Q_val]
      exact (le_max_right _ _).trans (le_max_right _ _)
    have hpow_ub : a ^ (24 : ℕ) * a ^ cs.D_Q ≤ a ^ cs.D_base := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ha, add_comm]
      exact hpow_le hD_ub
    have hCub_le : C_ub * cs.C_Q ≤ cs.C_base := by
      have h1 : C_ub * cs.C_Q ≤ C_ub_val := by
        dsimp only [C_ub_val]; rw [hCQ_eq]; nlinarith only [hCub0, hCQ_pos, hCQ_eq]
      have h2 : C_ub_val ≤ cs.C_base := by
        rw [hCb_eq]; dsimp only [C_base_val]
        exact (((le_max_left C_ub_val C_hi_val).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_add_of_nonneg_right zero_le_one)
      exact h1.trans h2
    have h20Cub_le : 20 * C_ub * cs.C_Q ≤ cs.C_base := by
      have h1 : 20 * C_ub * cs.C_Q = C_ub_val := by rw [hCQ_eq]
      have h2 : C_ub_val ≤ cs.C_base := by
        rw [hCb_eq]; dsimp only [C_base_val]
        exact (((le_max_left C_ub_val C_hi_val).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_add_of_nonneg_right zero_le_one)
      linarith only [h1, h2]
    refine ⟨?_, ?_, ?_⟩
    · -- `M_prep` on Band 4
      refine opNorm_le_of_dense_unit (div_nonneg hDp0 (pow_nonneg hz_pos.le k)) _ fun v hv hv1 => ?_
      let v' : GPrep a P H J Kg := ⟨v, subset_closure hv⟩
      have hg_n : ‖embX a P H J Kg v'‖ ≤ 1 / Real.sqrt P := by
        have h1 := norm_embX_le hP0 v'
        have hvn : ‖v'‖ = 1 := hv1
        rwa [hvn] at h1
      change ‖(iteratedDeriv k M_prep z) v'‖ ≤ D_p / ‖z‖ ^ k
      rw [hMprep_der_at z hzU k v']
      have hder := (hMraw_der z hzU k (embX a P H J Kg v')).2.1
      have hub := ((hub_at k hk).2.1 Q_c (by positivity) zero_le_one hQc_norm
        (embX a P H J Kg v') hg_n).2
      rw [hy0_eq Pr_ub hPE_ub] at hub
      obtain ⟨hWeq, hkeq, hveq, _⟩ := hfilt_ev_eq hzU hzL (v := embX a P H J Kg v') hR_ub k
      dsimp only at hder hub
      rw [hWeq, hkeq, hveq] at hder
      have hsqP1 : 1 ≤ Real.sqrt P := Real.one_le_sqrt.mpr hP1
      refine hder.trans (hub.trans ?_)
      dsimp only [D_p]
      calc C_ub * a ^ 24 * (cs.C_Q * a ^ cs.D_Q) * 1 / (P * Real.sqrt P) / ‖z‖ ^ k
          ≤ C_ub * a ^ 24 * (cs.C_Q * a ^ cs.D_Q) / (P * 1) / ‖z‖ ^ k := by
            rw [mul_one]
            exact div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [hsqP1, hP0]))
              (pow_nonneg hz_pos.le k)
        _ = ((C_ub * cs.C_Q) * (a ^ (24 : ℕ) * a ^ cs.D_Q) / P) / ‖z‖ ^ k := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base / P) / ‖z‖ ^ k :=
            div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul hCub_le hpow_ub (by positivity) hCbase_pos.le) hP0.le)
              (pow_nonneg hz_pos.le k)
    · -- `M_burn` on Band 4
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hDb0 (pow_nonneg hz_pos.le k)) fun h => ?_
      rw [hMburn_der_at z hzU k h]
      have hder := (hMraw_der z hzU k (R10.burnSource ν Pr h)).2.1
      have hub := ((hub_at k hk).2.2 Q_c (by positivity) hQc_norm h).2.1
      rw [hy0_eq Pr_ub hPE_ub, hburn_eq Pr_ub hPE_ub] at hub
      obtain ⟨hWeq, hkeq, hveq, _⟩ := hfilt_ev_eq hzU hzL (v := R10.burnSource ν Pr h) hR_ub k
      dsimp only at hder hub
      rw [hWeq, hkeq, hveq] at hder
      refine hder.trans (hub.trans ?_)
      dsimp only [D_b]
      calc 20 * C_ub * a ^ 24 * (cs.C_Q * a ^ cs.D_Q) / ‖z‖ ^ k * ‖h‖
          = ((20 * C_ub * cs.C_Q) * (a ^ (24 : ℕ) * a ^ cs.D_Q)) / ‖z‖ ^ k * ‖h‖ := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base) / ‖z‖ ^ k * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul h20Cub_le hpow_ub (by positivity) hCbase_pos.le)
                (pow_nonneg hz_pos.le k)) (norm_nonneg h)
    · -- `M_pin` on Band 4
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hDp0 (pow_nonneg hz_pos.le k)) fun h => ?_
      rw [hMpin_der_at z hzU k h, (hMraw_der z hzU k (R10.burnSource ν Pr h)).2.2]
      have hub_p := ((hub_at k hk).2.2 Q_c (by positivity) hQc_norm h).2.2
      rw [hburn_eq Pr_ub hPE_ub] at hub_p
      obtain ⟨_, _, _, hpeq⟩ := hfilt_ev_eq hzU hzL (v := R10.burnSource ν Pr h) hR_ub k
      rw [hpeq]
      refine hub_p.trans ?_
      dsimp only [D_p]
      calc 20 * C_ub * a ^ 24 * (cs.C_Q * a ^ cs.D_Q) / P / ‖z‖ ^ k * ‖h‖
          = ((20 * C_ub * cs.C_Q) * (a ^ (24 : ℕ) * a ^ cs.D_Q) / P) / ‖z‖ ^ k * ‖h‖ := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base / P) / ‖z‖ ^ k * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (div_le_div_of_nonneg_right
                  (mul_le_mul h20Cub_le hpow_ub (by positivity) hCbase_pos.le) hP0.le)
                (pow_nonneg hz_pos.le k)) (norm_nonneg h)
  -- Band 5 (High band): `|z.re| ≤ b * a`, `8000 * P ^ 2 ≤ |z.im|`, `k ≤ 2`
  have hB5 : ∀ z : ℂ, |z.re| ≤ b * a → 8000 * P ^ 2 ≤ |z.im| → ∀ k : ℕ, k ≤ 2 →
      ‖iteratedDeriv k M_prep z‖ ≤ D_p * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k ∧
      ‖iteratedDeriv k M_burn z‖ ≤ D_b * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k ∧
      ‖iteratedDeriv k M_pin z‖ ≤ D_p * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k := by
    obtain ⟨_, Pr_hi, R_hi, hPE_hi, hPμ_hi, hPF_hi, HR_hi, _, _, _, hhi_strip⟩ := hhi_fam β hβ_hi
    obtain ⟨_, hR_hi⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
      (hPE_hi.trans hPE.symm) (hPμ_hi.trans hPμ.symm)
      (funext fun x => (hPF_hi x).trans (hPF x).symm) HR_hi HR_st
    intro z hre him k hk
    have hzU : z ∈ U_strip := hstrip_mem z hre
    have hzi0 : 0 < |z.im| := lt_of_lt_of_le (by positivity) him
    have hzL : z ∈ nonEig 𝓛 := by
      by_contra hnot
      have him0 : z.im = 0 := by rcases hspec_strip z hzU hnot with h | h <;> rw [h] <;> simp
      rw [him0, abs_zero] at hzi0; exact lt_irrefl 0 hzi0
    have hD_hi : cs.D_Q ≤ cs.D_base := by
      rw [hDb_eq, hDQ_eq]; dsimp only [D_base_val, D_Q_val]
      exact le_trans (le_add_of_nonneg_right (by norm_num)) ((le_max_right _ _).trans (le_max_right _ _))
    have hChi_le : C_hi2 * cs.C_Q ≤ cs.C_base := by
      have h1 : C_hi2 * cs.C_Q = C_hi_val := by rw [hCQ_eq]
      have h2 : C_hi_val ≤ cs.C_base := by
        rw [hCb_eq]; dsimp only [C_base_val]
        exact (((le_max_right C_ub_val C_hi_val).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_add_of_nonneg_right zero_le_one)
      linarith only [h1, h2]
    have hfac_nn : 0 ≤ (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k := by positivity
    obtain ⟨hhi_p, hhi_b⟩ := hhi_strip z hre him k hk Q_c (by positivity) hQc_norm
    refine ⟨?_, ?_, ?_⟩
    · -- `M_prep` on Band 5
      refine opNorm_le_of_dense_unit (by positivity) _ fun v hv hv1 => ?_
      let v' : GPrep a P H J Kg := ⟨v, subset_closure hv⟩
      have hg_n : ‖embX a P H J Kg v'‖ ≤ 1 / Real.sqrt P := by
        have h1 := norm_embX_le hP0 v'
        have hvn : ‖v'‖ = 1 := hv1
        rwa [hvn] at h1
      change ‖(iteratedDeriv k M_prep z) v'‖ ≤ D_p * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k
      rw [hMprep_der_at z hzU k v']
      have hder := (hMraw_der z hzU k (embX a P H J Kg v')).2.1
      have hhi := (hhi_p zero_le_one (embX a P H J Kg v') hg_n).2
      rw [hy0_eq Pr_hi hPE_hi] at hhi
      obtain ⟨hWeq, hkeq, hveq, _⟩ := hfilt_ev_eq hzU hzL (v := embX a P H J Kg v') hR_hi k
      dsimp only at hder hhi
      rw [hWeq, hkeq, hveq] at hder
      have hP32 : P ^ (-(3 / 2 : ℝ)) ≤ 1 / P := by
        calc P ^ (-(3 / 2 : ℝ)) ≤ P ^ (-(1 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
          _ = 1 / P := by rw [Real.rpow_neg_one, one_div]
      refine hder.trans (hhi.trans ?_)
      dsimp only [D_p]
      calc C_hi2 * (cs.C_Q * a ^ cs.D_Q) * 1 * P ^ (-(3 / 2 : ℝ)) *
              (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k
          = ((C_hi2 * cs.C_Q) * a ^ cs.D_Q * P ^ (-(3 / 2 : ℝ))) *
              ((P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k) := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base * (1 / P)) *
              ((P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul hChi_le (hpow_le hD_hi) (Real.rpow_nonneg ha.le _) hCbase_pos.le)
                hP32 (Real.rpow_nonneg hP0.le _) (by positivity)) hfac_nn
        _ = cs.C_base * a ^ cs.D_base / P * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k := by ring
    · -- `M_burn` on Band 5
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
      rw [hMburn_der_at z hzU k h]
      have hder := (hMraw_der z hzU k (R10.burnSource ν Pr h)).2.1
      have hhi := (hhi_b h).2.1
      rw [hy0_eq Pr_hi hPE_hi, hburn_eq Pr_hi hPE_hi] at hhi
      obtain ⟨hWeq, hkeq, hveq, _⟩ := hfilt_ev_eq hzU hzL (v := R10.burnSource ν Pr h) hR_hi k
      dsimp only at hder hhi
      rw [hWeq, hkeq, hveq] at hder
      refine hder.trans (hhi.trans ?_)
      dsimp only [D_b]
      calc C_hi2 * (cs.C_Q * a ^ cs.D_Q) * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k * ‖h‖
          = ((C_hi2 * cs.C_Q) * a ^ cs.D_Q) *
              ((P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k) * ‖h‖ := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base) *
              ((P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k) * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul hChi_le (hpow_le hD_hi) (Real.rpow_nonneg ha.le _) hCbase_pos.le)
                hfac_nn) (norm_nonneg h)
        _ = cs.C_base * a ^ cs.D_base * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k * ‖h‖ := by ring
    · -- `M_pin` on Band 5
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
      rw [hMpin_der_at z hzU k h, (hMraw_der z hzU k (R10.burnSource ν Pr h)).2.2]
      have hhi := (hhi_b h).2.2
      rw [hburn_eq Pr_hi hPE_hi] at hhi
      obtain ⟨_, _, _, hpeq⟩ := hfilt_ev_eq hzU hzL (v := R10.burnSource ν Pr h) hR_hi k
      rw [hpeq]
      refine hhi.trans ?_
      dsimp only [D_p]
      calc C_hi2 * (cs.C_Q * a ^ cs.D_Q) / P * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k * ‖h‖
          = ((C_hi2 * cs.C_Q) * a ^ cs.D_Q / P) *
              ((P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k) * ‖h‖ := by ring
        _ ≤ (cs.C_base * a ^ cs.D_base / P) *
              ((P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k) * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right
                  (mul_le_mul hChi_le (hpow_le hD_hi) (Real.rpow_nonneg ha.le _) hCbase_pos.le)
                  hP0.le)
                hfac_nn) (norm_nonneg h)
        _ = cs.C_base * a ^ cs.D_base / P * (P ^ 2 / |z.im|) ^ (3 / 4 : ℝ) / |z.im| ^ k * ‖h‖ := by ring
  -- Invoke `dyadic_inversion_of_five_bands` on all three multipliers!
  obtain ⟨K_prep, hKp_int, hKp_ft, hKp_pt, hKp_mom⟩ :=
    hdy_five (Ps := Ps) (B_max := B_max) (Astar := Astar) ha100 hP1 haP hP_up hc0 hcb hb64 hBmax2 hDp0
      hMprep_diff
      (fun z h1 h2 k hk => (hB1 z h1 h2 k hk).1)
      (fun z h1 h2 h3 k hk => (hB2 z h1 h2 h3 k hk).1)
      (fun z h1 h2 h3 k hk => (hB3 z h1 h2 h3 k hk).1)
      (fun z h1 h2 h3 k hk => (hB4 z h1 h2 h3 k hk).1)
      (fun z h1 h2 k hk => (hB5 z h1 h2 k hk).1)
  obtain ⟨K_burn, hKb_int, hKb_ft, hKb_pt, hKb_mom⟩ :=
    hdy_five (Ps := Ps) (B_max := B_max) (Astar := Astar) ha100 hP1 haP hP_up hc0 hcb hb64 hBmax2 hDb0
      hMburn_diff
      (fun z h1 h2 k hk => (hB1 z h1 h2 k hk).2.1)
      (fun z h1 h2 h3 k hk => (hB2 z h1 h2 h3 k hk).2.1)
      (fun z h1 h2 h3 k hk => (hB3 z h1 h2 h3 k hk).2.1)
      (fun z h1 h2 h3 k hk => (hB4 z h1 h2 h3 k hk).2.1)
      (fun z h1 h2 k hk => (hB5 z h1 h2 k hk).2.1)
  obtain ⟨K_pin, hKl_int, hKl_ft, hKl_pt, hKl_mom⟩ :=
    hdy_five (Ps := Ps) (B_max := B_max) (Astar := Astar) ha100 hP1 haP hP_up hc0 hcb hb64 hBmax2 hDp0
      hMpin_diff
      (fun z h1 h2 k hk => (hB1 z h1 h2 k hk).2.2)
      (fun z h1 h2 h3 k hk => (hB2 z h1 h2 h3 k hk).2.2)
      (fun z h1 h2 h3 k hk => (hB3 z h1 h2 h3 k hk).2.2)
      (fun z h1 h2 h3 k hk => (hB4 z h1 h2 h3 k hk).2.2)
      (fun z h1 h2 k hk => (hB5 z h1 h2 k hk).2.2)
  -- Algebra: `10 * C_dy * C_band_val * (cs.C_base * a ^ cs.D_base) * a = cs.C_N * a ^ cs.D_N`
  have ha_DN : a ^ cs.D_base * a = a ^ cs.D_N := by
    rw [hDN_eq]; dsimp only [D_N_val]
    rw [← hDb_eq, Real.rpow_add ha, Real.rpow_one]
  -- Assemble the complete Theorem `filteredkernelv4:theorem` witness!
  refine ⟨ha, hP0, Pr, R_st, M_prep, M_burn, M_pin, K_prep, K_burn, K_pin,
    hPE, hPμ, hPF, HR_st, hPcen_split_st, hRQ_eq_st, hRQ_diff_st, hpin_nz, hFa_dom,
    hMprep_diff, hMburn_diff, hMpin_diff, ?_, ?_, ?_,
    hKp_int, hKb_int, hKl_int, hKp_ft, hKb_ft, hKl_ft, ?_, ?_⟩
  · intro z hz v
    exact (hMraw_pt z hz (embX a P H J Kg v)).2.2
  · intro z hz h
    exact (hMraw_pt z hz (R10.burnSource ν Pr h)).2.2
  · intro z hz h
    exact (hMraw_pt z hz (R10.burnSource ν Pr h)).2.1
  · intro t ht
    refine ⟨?_, ?_, ?_⟩
    · refine (hKp_pt t ht).trans (le_of_eq ?_)
      rw [hCN_eq]; dsimp only [C_N_val, C_band_val, D_p]; rw [← hCb_eq]
      calc 10 * C_dy * max ((2 * B_max) ^ 2) 4 * (cs.C_base * a ^ cs.D_base / P) * a
          = 10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * (a ^ cs.D_base * a) / P := by ring
        _ = 10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * a ^ cs.D_N / P := by rw [ha_DN]
    · refine (hKb_pt t ht).trans (le_of_eq ?_)
      rw [hCN_eq]; dsimp only [C_N_val, C_band_val, D_b]; rw [← hCb_eq]
      calc 10 * C_dy * max ((2 * B_max) ^ 2) 4 * (cs.C_base * a ^ cs.D_base) * a
          = 10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * (a ^ cs.D_base * a) := by ring
        _ = 10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * a ^ cs.D_N := by rw [ha_DN]
    · refine (hKl_pt t ht).trans (le_of_eq ?_)
      rw [hCN_eq]; dsimp only [C_N_val, C_band_val, D_p]; rw [← hCb_eq]
      calc 10 * C_dy * max ((2 * B_max) ^ 2) 4 * (cs.C_base * a ^ cs.D_base / P) * a
          = 10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * (a ^ cs.D_base * a) / P := by ring
        _ = 10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * a ^ cs.D_N / P := by rw [ha_DN]
  · intro q
    refine ⟨(hKp_mom q).1, ?_, (hKb_mom q).1, ?_, (hKl_mom q).1, ?_⟩
    · refine (hKp_mom q).2.trans (le_of_eq ?_)
      rw [hCN_eq]; dsimp only [C_N_val, C_band_val, D_p]; rw [← hCb_eq]
      calc 10 * C_dy * max ((2 * B_max) ^ 2) 4 * ((q.factorial : ℝ) / (b - c) ^ q) *
              (cs.C_base * a ^ cs.D_base / P) * a / a ^ q
          = (10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * (q.factorial : ℝ) / (b - c) ^ q) *
              (a ^ cs.D_base * a) / (P * a ^ q) := by ring
        _ = (10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * (q.factorial : ℝ) / (b - c) ^ q) *
              a ^ cs.D_N / (P * a ^ q) := by rw [ha_DN]
    · refine (hKb_mom q).2.trans (le_of_eq ?_)
      rw [hCN_eq]; dsimp only [C_N_val, C_band_val, D_b]; rw [← hCb_eq]
      calc 10 * C_dy * max ((2 * B_max) ^ 2) 4 * ((q.factorial : ℝ) / (b - c) ^ q) *
              (cs.C_base * a ^ cs.D_base) * a / a ^ q
          = (10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * (q.factorial : ℝ) / (b - c) ^ q) *
              (a ^ cs.D_base * a) / a ^ q := by ring
        _ = (10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * (q.factorial : ℝ) / (b - c) ^ q) *
              a ^ cs.D_N / a ^ q := by rw [ha_DN]
    · refine (hKl_mom q).2.trans (le_of_eq ?_)
      rw [hCN_eq]; dsimp only [C_N_val, C_band_val, D_p]; rw [← hCb_eq]
      calc 10 * C_dy * max ((2 * B_max) ^ 2) 4 * ((q.factorial : ℝ) / (b - c) ^ q) *
              (cs.C_base * a ^ cs.D_base / P) * a / a ^ q
          = (10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * (q.factorial : ℝ) / (b - c) ^ q) *
              (a ^ cs.D_base * a) / (P * a ^ q) := by ring
        _ = (10 * C_dy * max ((2 * B_max) ^ 2) 4 * cs.C_base * (q.factorial : ℝ) / (b - c) ^ q) *
              a ^ cs.D_N / (P * a ^ q) := by rw [ha_DN]

/-- **Headline Uniform-Window `filteredkernelv4_theorem_family_unif` (SEAMS S9)**:
`∃ ε_star > 0` quantified strictly BEFORE `ν` and BEFORE all cuts `M, H, J, Kg` and `ω`. -/
theorem filteredkernelv4_theorem_family_unif {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∀ {M H J Kg : ℝ} {ω : ℝ → ℝ},
          0 < M → 6 ≤ H → 0 ≤ J → 0 ≤ Kg →
          Continuous ω → (∀ η, 1 ≤ |η| → ω η = 0) →
          (∫ η, ω η * deriv innerTheta η ≠ 0) →
          ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
          ∃ b c C_N D_N β₀ : ℝ,
            0 < c ∧ c < b ∧ b < 1 / 1024 ∧ 0 < C_N ∧ 0 ≤ D_N ∧
            ∀ β ≥ β₀,
              let y := mZero K K' β ν
              let a := y.2.2.2.1
              let P := Pstar a
              let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
              let hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
              ∃ (ha : 0 < a) (hP0 : 0 < P) (Pr : CoupledProfile)
                (R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
                  (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
                (M_prep : ℂ → GPrep a P H J Kg →L[ℂ] Y0C2Space a P M)
                (M_burn : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Y0C2Space a P M)
                (M_pin : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] ℂ)
                (K_prep : ℝ → GPrep a P H J Kg →L[ℂ] Y0C2Space a P M)
                (K_burn : ℝ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Y0C2Space a P M)
                (K_pin : ℝ → Lp ℂ 2 (ouMeasure a) →L[ℂ] ℂ),
                let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
                let P_cen := rieszP R 0 (a / 32)
                let Ps_p := rieszP R (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖)
                let Pa_p := rieszP R 0 (2 * a * pocketN0 / kumG (a / 2))
                let Q_c := (1 : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
                  (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) - P_cen
                let R_Q := SpecChain.reducedRes R (a / 32)
                let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
                Pr.E = profE K K' β ν y ∧
                Pr.μ = mMu K ν a y.2.2.1 ∧
                (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
                IsResolventOn 𝓛 (nonEig 𝓛) R ∧
                P_cen = Ps_p + Pa_p ∧
                (∀ z ∈ nonEig 𝓛, R_Q z = R z * Q_c) ∧
                DifferentiableOn ℂ R_Q U_strip ∧
                R10.pinNormDenom ω P (asmW' K K' β ν y) ≠ 0 ∧
                R10.pairFormDomain ha Fa ∧
                DifferentiableOn ℂ M_prep U_strip ∧
                DifferentiableOn ℂ M_burn U_strip ∧
                DifferentiableOn ℂ M_pin U_strip ∧
                (∀ z ∈ U_strip, ∀ v : GPrep a P H J Kg,
                  ∃ hW : R10.pairFormDomain ha
                      (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R_Q z (embX a P H J Kg v))),
                    M_prep z v = toY0C2 (M := M) ha Pr hP0
                      (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R_Q z (embX a P H J Kg v))) hW
                      (R10.filterK ha ω P (asmW' K K' β ν y) z (R_Q z (embX a P H J Kg v)))
                      (R10.filterV ha ω P (asmW' K K' β ν y) z (R_Q z (embX a P H J Kg v)))) ∧
                (∀ z ∈ U_strip, ∀ h : Lp ℂ 2 (ouMeasure a),
                  ∃ hW : R10.pairFormDomain ha
                      (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R_Q z (R10.burnSource ν Pr h))),
                    M_burn z h = toY0C2 (M := M) ha Pr hP0
                      (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R_Q z (R10.burnSource ν Pr h))) hW
                      (R10.filterK ha ω P (asmW' K K' β ν y) z (R_Q z (R10.burnSource ν Pr h)))
                      (R10.filterV ha ω P (asmW' K K' β ν y) z (R_Q z (R10.burnSource ν Pr h)))) ∧
                (∀ z ∈ U_strip, ∀ h : Lp ℂ 2 (ouMeasure a),
                  M_pin z h = R10.pinX ha ω P (asmW' K K' β ν y) (R_Q z (R10.burnSource ν Pr h))) ∧
                Integrable K_prep ∧
                Integrable K_burn ∧
                Integrable K_pin ∧
                (∀ ω_f : ℝ, ∫ t : ℝ, Complex.exp (-(ω_f * t * I)) • K_prep t = M_prep (ω_f * I)) ∧
                (∀ ω_f : ℝ, ∫ t : ℝ, Complex.exp (-(ω_f * t * I)) • K_burn t = M_burn (ω_f * I)) ∧
                (∀ ω_f : ℝ, ∫ t : ℝ, Complex.exp (-(ω_f * t * I)) • K_pin t = M_pin (ω_f * I)) ∧
                (∀ t : ℝ, t ≠ 0 →
                  |t| * Real.exp (b * a * |t|) * ‖K_prep t‖ ≤ C_N * a ^ D_N / P ∧
                  |t| * Real.exp (b * a * |t|) * ‖K_burn t‖ ≤ C_N * a ^ D_N ∧
                  |t| * Real.exp (b * a * |t|) * ‖K_pin t‖ ≤ C_N * a ^ D_N / P) ∧
                (∀ q : ℕ,
                  let N_q : ℝ := (C_N * (q.factorial : ℝ) / (b - c) ^ q) * a ^ D_N
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_prep t‖) ∧
                  ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K_prep t‖ ≤ N_q / (P * a ^ q) ∧
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_burn t‖) ∧
                  ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K_burn t‖ ≤ N_q / a ^ q ∧
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pin t‖) ∧
                  ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K_pin t‖ ≤ N_q / (P * a ^ q)) :=
  ⟨unifEpsStar hF, unifEpsStar_pos hF, fun {_ν} h1 h2 {_M _H _J _Kg} {_ω} hM hH hJ hKg hω hωs hd =>
    filteredkernelv4_theorem_family_at_unifEpsStar hF h1 h2 hM hH hJ hKg hω hωs hd⟩

end FilteredKernelUnif

/-! ### Section 3: Uniform-window `ActualK1` bridge (`unifEpsStar hF`) -/

section ActualK1Unif

/-- `Actual.family_strip_ambient_burning` specialized directly to the common uniform window
`unifEpsStar hF` (takes no cuts). -/
theorem family_strip_ambient_burning_at_unifEpsStar {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + unifEpsStar hF) :
    ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
    ∃ KN : ℝ, ∃ DN : ℕ, ∃ β₀ : ℝ, 1 ≤ KN ∧
      ∀ β ≥ β₀,
        ∃ (ha : 0 < Actual.famA K K' ν β),
          let a := Actual.famA K K' ν β
          let P := Actual.famP K K' ν β
          let 𝓛 := Actual.lin K K' ν β ha hν1 hν2.le
          let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
          let N := KN * (a + 1) ^ DN
          1 ≤ a ∧ 1 ≤ P ∧ a ≤ P ∧ 2 * a ≤ P ∧
          sphere (0 : ℂ) (a / 32) ⊆ nonEig 𝓛 ∧
          (∀ z : ℂ, |z.re| < a / 64 → a / 32 ≤ ‖z‖ → z ∈ nonEig 𝓛) ∧
          (∀ z ∈ nonEig 𝓛, Actual.RQ K K' ν β z = Actual.res K K' ν β z * Actual.QCen K K' ν β) ∧
          DifferentiableOn ℂ (Actual.RQ K K' ν β) U_strip ∧
          (∀ z ∈ U_strip, HasDerivAt (Actual.RQ K K' ν β)
            (-(Actual.RQ K K' ν β z * Actual.RQ K K' ν β z)) z) ∧
          ‖Actual.PiCen K K' ν β‖ ≤ N ∧
          ‖Actual.QCen K K' ν β‖ ≤ N ∧
          ‖Actual.burnOp K K' ν β‖ ≤ N * P ∧
          (∀ z : ℂ, |z.re| ≤ (1 / 128 : ℝ) * a →
            ‖Actual.RQ K K' ν β z‖ ≤ N * (a + |z.im|) ^ (-(3 / 4 : ℝ))) ∧
          (∀ z : ℂ, |z.re| ≤ (1 / 128 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
            ‖Actual.RQ K K' ν β z‖ ≤ N / (a + |z.im|)) ∧
          (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → a + |z.im| ≤ 7200 * P ^ 2 →
            ‖(Actual.RQ K K' ν β z).comp (Actual.burnOp K K' ν β)‖ ≤ N * (a + |z.im|) ^ (-(1 / 2 : ℝ))) ∧
          (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
            ‖(Actual.RQ K K' ν β z).comp (Actual.burnOp K K' ν β)‖ ≤ N * P / (a + |z.im|)) ∧
          (∀ z ∈ U_strip, ∀ u : (ouDomain ha).prod (ouDomain ha),
            Actual.FD K K' ν β z (u : Actual.X2Space a) = Actual.RQ K K' ν β z (Actual.dilPair ha u)) ∧
          (∀ z ∈ U_strip,
            HasDerivAt (Actual.FD K K' ν β) (-(Actual.RQ K K' ν β z * Actual.FD K K' ν β z)) z) ∧
          (∀ z ∈ U_strip,
            ‖Actual.FD K K' ν β z‖ ≤ (N / a) *
              (‖Actual.QCen K K' ν β‖ + (a + ‖z‖) * ‖Actual.RQ K K' ν β z‖ +
                P * ‖(Actual.RQ K K' ν β z).comp (Actual.burnOp K K' ν β)‖)) :=
  (Actual.family_strip_ambient_burning hF).choose_spec.2 hL1 (lt_one_add_ab_of_unifEpsStar hF hL2)

end ActualK1Unif

end ThermoBlowup.Dyn.Final.K
