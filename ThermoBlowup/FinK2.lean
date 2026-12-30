/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track K (Part 2): Uniform-Window `ActualK2` (`family_filtered_and_central_bounds`,
`artificialv4_fullkernel_actual`, SEAMS S9)

Re-proves `ActualK2.family_filtered_and_central_bounds` and `ActualK2.artificialv4_fullkernel_actual`
with the repaired quantifier order `∃ ε_star > 0, ∀ {ν}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star → ∀ cuts, ...`
using the single cut-independent window `unifEpsStar hF` from `FinK1.lean`.
-/
import ThermoBlowup.FinK1
import ThermoBlowup.ActualK2

open MeasureTheory Set Filter Topology Metric Complex ThermoBlowup.SpecChain
  ThermoBlowup.BurnRows ThermoBlowup.Wave2 ThermoBlowup.Actual
open scoped Real ComplexConjugate

namespace ThermoBlowup.Dyn.Final.K

set_option maxHeartbeats 1200000 in
/-- Uniform-window `family_uobs_central_package` at `unifEpsStar hF` (cuts quantified AFTER `ν`). -/
private lemma family_uobs_central_package_at_unifEpsStar {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + unifEpsStar hF)
    {M H J Kg : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
    ∃ KN : ℝ, ∃ DN : ℕ, ∃ β₀ : ℝ,
      1 ≤ KN ∧
      ∀ β ≥ β₀,
        ∃ (ha : 0 < Actual.famA K K' ν β) (hP0 : 0 < famP K K' ν β),
          let a := Actual.famA K K' ν β
          let P := famP K K' ν β
          let N := KN * (a + 1) ^ DN
          1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
          ‖FaY0 K K' ν β M‖ ≤ N * P ∧
          ‖pinY0 K K' ν β M ω‖ ≤ N / P ∧
          (∀ x, |innerC0 + P * (x - 1)| ≤ 1 → x ∈ R10.obsStrip P M) ∧
          sphere (0 : ℂ) (a / 32) ⊆ nonEig (lin K K' ν β ha hν1 hν2.le) ∧
          (∀ z : ℂ, |z.re| < a / 64 → a / 32 ≤ ‖z‖ →
            z ∈ nonEig (lin K K' ν β ha hν1 hν2.le)) ∧
          (∀ z ∈ ({z : ℂ | |z.re| < a / 64} : Set ℂ), ∀ g : X2Space a,
            ∃ hU : R10.pairFormDomain ha (RQ K K' ν β z g),
              Uobs K K' ν β M z g = Actual.toY0 (M := M) ha (prof K K' ν β) hP0 (RQ K K' ν β z g) hU) ∧
          DifferentiableOn ℂ (Uobs K K' ν β M) {z : ℂ | |z.re| < a / 64} ∧
          Integrable (deriv (deriv (fun η : ℝ => pinM K K' ν β M ω ((η : ℂ) * I)))) volume ∧
          Integrable (deriv (deriv (fun η : ℝ => Mord K K' ν β M ω P ((η : ℂ) * I)))) volume ∧
          ‖(PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
              (FaY0 K K' ν β M)).comp (embG K K' ν β H J Kg)‖ ≤ N / P ∧
          ‖((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
              (embG K K' ν β H J Kg)‖ ≤ N / P ∧
          ‖(PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
              (FaY0 K K' ν β M)).comp (burnOp K K' ν β)‖ ≤ N ∧
          ‖((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
              (burnOp K K' ν β)‖ ≤ N / P := by
  obtain ⟨β_hinv, hhinv_fam⟩ := highv4_inverse_family hF hM0
  obtain ⟨C_hc, hChc, hhc_eps⟩ := highv4_coefficients_family hF hω hωs hd₀ hM0
  obtain ⟨β_hc, hhc_fam⟩ := hhc_eps (1 / 2) (by norm_num)
  obtain ⟨β_lg, hlg_fam⟩ := family_a_mu_large hF 100 (μ₀ := 1) one_pos
  obtain ⟨hν1, hν2, _, _, β_ab, _, hab_fam⟩ :=
    family_strip_ambient_burning_at_unifEpsStar hF hL1 hL2
  obtain ⟨_, _, _, _, _, _, _, _, β_five, _, _, _, _, _, _, _, _, lamS_fn, lamA_fn, lam1_fn, lam2_fn, lamF_fn, _, _, _, _, hfive_fam⟩ :=
    (SpecChain.frozenallv4_five_family hF).choose_spec.2 hL1 (lt_one_add_five_of_unifEpsStar hF hL2)
  have hν0 : 0 < ν := by linarith
  obtain ⟨C_Fa, C_pin_c, β_rf, hCFa0, hCpinc0, hrf_fam⟩ :=
    BurnRows.refCol_y0_pin_family hF (ν := ν) (M₁ := max M 1) hν1 hν2.le (le_max_right M 1) hω hωs hd₀
  obtain ⟨A_geo, -, hgeo⟩ := pocket_cluster_geometry (N₀ := pocketN0) hν1 hν2
    (by linarith [four_le_pocketN0]) (ρ := 1 / 64) (by norm_num)
  obtain ⟨β_geo, hgeo_fam⟩ := family_a_mu_large hF A_geo (μ₀ := 1) one_pos
  have h𝒵_c : IsCompact (sphere (0 : ℂ) (1 / 64)) := isCompact_sphere 0 (1 / 64)
  have h𝒵_sub : ∀ ζ ∈ sphere (0 : ℂ) (1 / 64), -(1 / 32 : ℝ) < ζ.re ∧ ζ ≠ 0 ∧ ζ ≠ 1 ∧ ζ ≠ 2 := by
    intro ζ hζ
    have hn : ‖ζ‖ = 1 / 64 := by simpa [mem_sphere, dist_zero_right] using hζ
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := (abs_le.mp (Complex.abs_re_le_norm ζ)).1; linarith
    · intro h0; rw [h0, norm_zero] at hn; norm_num at hn
    · intro h1; rw [h1, norm_one] at hn; norm_num at hn
    · intro h2; rw [h2, Complex.norm_ofNat] at hn; norm_num at hn
  obtain ⟨δ_pl, C_Qp, C_pinp, D_pinp, _, _, hδpl0, hCQp0, hCpinp0, hDpinp0, _, _, β_pl, hpl_fam⟩ :=
    BurnRows.prelowv4_theorem_family hF (ν := ν) (ρ := 1 / 64) (M := M) (H := H) (J := J)
      (Kg := Kg) (C_N := 1) (D_N := 0) (𝒵 := sphere (0 : ℂ) (1 / 64))
      hν1 hν2 h𝒵_c h𝒵_sub (by norm_num) (by norm_num) hM0.le hH6 hJ0 hKg0
      zero_le_one le_rfl hω hωs hd₀
  obtain ⟨_, C_mixb, D_mixb, C_pinb, _, _, _, hCmixb0, hDmixb0, hCpinb0, _, _, β_bl, hbl_fam⟩ :=
    BurnRows.burnlowv4_theorem_family hF (ν := ν) (ρ := 1 / 64) (M := M)
      hν1 hν2 (by norm_num) (by norm_num) hM0.le hω hωs hd₀
  obtain ⟨K_Fa, hKFa_eq⟩ : ∃ x : ℝ, x = C_Fa := ⟨_, rfl⟩
  obtain ⟨K_pin_ω, hKpinω_eq⟩ : ∃ x : ℝ, x = C_pin_c := ⟨_, rfl⟩
  obtain ⟨K_p, hKp_eq⟩ : ∃ x : ℝ, x = (C_Qp + C_pinp) / 64 := ⟨_, rfl⟩
  obtain ⟨K_b_pin, hKbpin_eq⟩ : ∃ x : ℝ, x = C_pinb / 64 := ⟨_, rfl⟩
  obtain ⟨K_b_chi, hKbchi_eq⟩ : ∃ x : ℝ, x = C_mixb / 64 + (C_pinb / 64) * K_Fa := ⟨_, rfl⟩
  obtain ⟨KN, DN, hKN_eq, hDN_eq⟩ : ∃ (k : ℝ) (d : ℕ),
      k = max (max 1 (max K_Fa K_pin_ω)) (max (max K_p K_b_pin) K_b_chi) ∧
      d = max (Nat.ceil D_pinp + 1) (Nat.ceil D_mixb + 1) := ⟨_, _, rfl, rfl⟩
  have hKN1 : 1 ≤ KN := by rw [hKN_eq]; exact (le_max_left 1 _).trans (le_max_left _ _)
  have hKFa_le_KN : K_Fa ≤ KN := by rw [hKN_eq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hKpinω_le_KN : K_pin_ω ≤ KN := by rw [hKN_eq]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hKp_le_KN : K_p ≤ KN := by rw [hKN_eq]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hKbpin_le_KN : K_b_pin ≤ KN := by rw [hKN_eq]; exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hKbchi_le_KN : K_b_chi ≤ KN := by rw [hKN_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hDpinp_le_DN : Nat.ceil D_pinp + 1 ≤ DN := by rw [hDN_eq]; exact le_max_left _ _
  have hDmixb_le_DN : Nat.ceil D_mixb + 1 ≤ DN := by rw [hDN_eq]; exact le_max_right _ _
  let β₀ : ℝ := max (max (max β_ab β_five) (max β_hinv β_hc))
    (max (max β_rf β_lg) (max β_geo (max β_pl β_bl)))
  refine ⟨hν1, hν2, KN, DN, β₀, hKN1, fun β hβ => ?_⟩
  have hβ_ab : β_ab ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ
  have hβ_five : β_five ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ
  have hβ_hinv : β_hinv ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ
  have hβ_hc : β_hc ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ
  have hβ_rf : β_rf ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_lg : β_lg ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_geo : β_geo ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_pl : β_pl ≤ β :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_bl : β_bl ≤ β :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ
  let a : ℝ := Actual.famA K K' ν β
  let P : ℝ := famP K K' ν β
  obtain ⟨ha, ha1, hP1, haP, h2aP, hSph32, hU_out, hRQ_eq_nonEig, hRQ_diff, hRQ_deriv,
    -, hQ_N, -, -, -, -, -, -, -, -⟩ := hab_fam β hβ_ab
  let y := mZero K K' β ν
  let N := KN * (a + 1) ^ DN
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP1
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have ha_geo : A_geo ≤ a := (hgeo_fam β hβ_geo ν ⟨hν1, hν2.le⟩).1
  -- Extract high-frequency inverse data locally
  have hhinv_data :
      let z₀ : ℂ := ((3600 * P ^ 2 : ℝ) : ℂ) * I
      z₀ ∈ nonEig (lin K K' ν β ha hν1 hν2.le) ∧
      (∀ g : X2Space a, R10.stripSup ha P M (res K K' ν β z₀ g) ≤
        (51 * Real.sqrt P * (3600 * P ^ 2) ^ (-(3 / 4 : ℝ))) * ‖g‖) ∧
      (∀ η : ℝ, 3600 * P ^ 2 ≤ |η| →
        ((η : ℂ) * I) ∈ nonEig (lin K K' ν β ha hν1 hν2.le) ∧
        ‖res K K' ν β ((η : ℂ) * I)‖ ≤ 8 / |η| ∧
        ∀ g : X2Space a, R10.y0Norm ha (prof K K' ν β) P M (res K K' ν β ((η : ℂ) * I) g) ≤
          (123 * Real.sqrt P / |η| ^ (3 / 4 : ℝ)) * ‖g‖) := by
    obtain ⟨_, Pr_hi, SE_hi, hPE_hi, hPF_hi, hPμ_hi, hSE_hi, R_hi, HR_hi, hhi_z⟩ :=
      hhinv_fam β hβ_hinv ν ⟨hν1, hν2.le⟩
    obtain ⟨_, hNE_hi, hR_hi⟩ :=
      res_eq_of_isResolventOn ha hν1 hν2.le hPE_hi hPμ_hi hPF_hi HR_hi
    have hSE_eq : (SE_hi.op : XSpace a →L[ℂ] XSpace a) = (prof K K' ν β).SE.op := by
      have hPr_E : (prof K K' ν β).E = profE K K' β ν y := (prof_spec ⟨Pr_hi, hPE_hi, hPμ_hi, hPF_hi⟩).1
      refine ContinuousLinearMap.ext fun u => Lp.ext ?_
      filter_upwards [SE_hi.op_ae u, (prof K K' ν β).SE.op_ae u] with x hx1 hx2
      rw [hx1, hx2, hSE_hi x]
      exact congrArg (fun r : ℝ => (r : ℂ) * u x) (congrArg (fun f : ℝ → ℝ => Real.sqrt (f x)) hPr_E.symm)
    have hhi_im : ∀ η : ℝ, 3600 * P ^ 2 ≤ |η| →
        ((η : ℂ) * I) ∈ nonEig (lin K K' ν β ha hν1 hν2.le) ∧
        ‖res K K' ν β ((η : ℂ) * I)‖ ≤ 8 / |η| ∧
        (∀ g : X2Space a,
          R10.stripSup ha P M (res K K' ν β ((η : ℂ) * I) g) ≤
            (51 * Real.sqrt P * |η| ^ (-(3 / 4 : ℝ))) * ‖g‖ ∧
          R10.y0Norm ha (prof K K' ν β) P M (res K K' ν β ((η : ℂ) * I) g) ≤
            (123 * Real.sqrt P / |η| ^ (3 / 4 : ℝ)) * ‖g‖) := fun η hη => by
      have him : |((η : ℂ) * I).im| = |η| := by simp
      have hre : |((η : ℂ) * I).re| = 0 := by simp
      obtain ⟨hz_hi, hRbd, hvg⟩ := hhi_z ((η : ℂ) * I) (by rw [him]; exact hη) (by rw [hre]; positivity)
      have hzL : ((η : ℂ) * I) ∈ nonEig (lin K K' ν β ha hν1 hν2.le) := by rwa [← hNE_hi]
      have hReq := hR_hi ((η : ℂ) * I) hzL
      refine ⟨hzL, by
          rw [← hReq]
          have hRbd' : ‖R_hi ((η : ℂ) * I)‖ ≤ 8 / |((η : ℂ) * I).im| := hRbd
          rwa [him] at hRbd', fun g => ?_⟩
      obtain ⟨_, _, hpt, hse⟩ := hvg g
      rw [hReq, him] at hpt hse
      have hsup : R10.stripSup ha P M (res K K' ν β ((η : ℂ) * I) g) ≤
          (51 * Real.sqrt P * |η| ^ (-(3 / 4 : ℝ))) * ‖g‖ :=
        R10.stripSup_le (by positivity) fun x hx => hpt x hx.1 hx.2
      refine ⟨hsup, ?_⟩
      change a ^ (-(1 / 4 : ℝ)) * ‖(SE_hi.op : XSpace a →L[ℂ] XSpace a)
          (res K K' ν β ((η : ℂ) * I) g).1‖ ≤
        72 * Real.sqrt P * |η| ^ (-(3 / 4 : ℝ)) * ‖g‖ at hse
      rw [hSE_eq] at hse
      unfold R10.y0Norm
      have hη0 : 0 ≤ |η| := abs_nonneg η
      have hrp : |η| ^ (-(3 / 4 : ℝ)) = 1 / |η| ^ (3 / 4 : ℝ) := by
        rw [Real.rpow_neg hη0, one_div]
      rw [hrp, mul_one_div] at hsup hse
      have hsup' : R10.stripSup ha P M (res K K' ν β ((η : ℂ) * I) g) ≤
          51 * Real.sqrt P / |η| ^ (3 / 4 : ℝ) * ‖g‖ := hsup
      have hse' : a ^ (-(1 / 4 : ℝ)) * ‖(prof K K' ν β).SE.op (res K K' ν β ((η : ℂ) * I) g).1‖ ≤
          72 * Real.sqrt P / |η| ^ (3 / 4 : ℝ) * ‖g‖ := by
        simpa [mul_div_assoc] using hse
      dsimp only [a] at hse'
      calc R10.stripSup ha P M (res K K' ν β ((η : ℂ) * I) g) +
              Actual.famA K K' ν β ^ (-(1 / 4 : ℝ)) *
                ‖(prof K K' ν β).SE.op (res K K' ν β ((η : ℂ) * I) g).1‖
          ≤ 51 * Real.sqrt P / |η| ^ (3 / 4 : ℝ) * ‖g‖ +
              72 * Real.sqrt P / |η| ^ (3 / 4 : ℝ) * ‖g‖ := add_le_add hsup' hse'
        _ = 123 * Real.sqrt P / |η| ^ (3 / 4 : ℝ) * ‖g‖ := by ring
    have hz0_im : |(3600 * P ^ 2 : ℝ)| = 3600 * P ^ 2 := abs_of_pos (by positivity)
    obtain ⟨hz0L, -, hz0g⟩ := hhi_im (3600 * P ^ 2) (by rw [hz0_im])
    exact ⟨hz0L, fun g => by simpa [hz0_im] using (hz0g g).1,
      fun η hη => ⟨(hhi_im η hη).1, (hhi_im η hη).2.1, fun g => ((hhi_im η hη).2.2 g).2⟩⟩
  -- Extract `hspec_strip` from `hfive_fam`
  have hspec_strip : ∃ lamS lamA : ℝ, ∀ z : ℂ, |z.re| < a / 64 →
      z ∉ nonEig (lin K K' ν β ha hν1 hν2.le) → z = (lamS : ℂ) ∨ z = (lamA : ℂ) := by
    obtain ⟨_, Pr_5, R_5, hPE_5, hPμ_5, hPF_5, HR_5, _, _, _, _, _, h12, h2F, hexh,
      _, _, _, _, _, _, _, _, _, hd1, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hfive_fam β hβ_five
    obtain ⟨_, hNE_5, -⟩ := res_eq_of_isResolventOn ha hν1 hν2.le hPE_5 hPμ_5 hPF_5 HR_5
    have hlam1_gt : a / 2 < lam1_fn β := by
      change dist (lam1_fn β : ℂ) (a : ℂ) < a / 8 at hd1
      rw [dist_eq_norm] at hd1
      have h1 : (lam1_fn β : ℂ) - (a : ℂ) = ((lam1_fn β - a : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.norm_real, Real.norm_eq_abs] at hd1
      linarith [(abs_lt.mp hd1).1]
    refine ⟨lamS_fn β, lamA_fn β, fun z hz hnot => ?_⟩
    have hnot5 := mt (Set.ext_iff.mp hNE_5 z).mp hnot
    have hre : -(a / 32) ≤ z.re := by linarith [(abs_lt.mp hz).1]
    rcases (hexh z hre).mp hnot5 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; rw [h, Complex.ofReal_re] at hz; linarith [(abs_lt.mp hz).2]
    · exfalso; rw [h, Complex.ofReal_re] at hz; linarith [(abs_lt.mp hz).2, h12]
    · exfalso; rw [h, Complex.ofReal_re] at hz; linarith [(abs_lt.mp hz).2, h12, h2F]
  -- Extract `hpin_in`, `hFa_bd`, `hpinY0_bd` from `hhc_fam` and `hrf_fam`
  have hhc_data :
      (∀ x, |innerC0 + P * (x - 1)| ≤ 1 → x ∈ R10.obsStrip P M) ∧
      ‖pinY0 K K' ν β M ω‖ ≤ K_pin_ω / P ∧
      (R10.pairFormDomain ha (Fa K K' ν β) → ‖FaY0 K K' ν β M‖ ≤ K_Fa * P) := by
    obtain ⟨_, _, hpin_in_raw, -, -, -, -, -, -⟩ := hhc_fam β hβ_hc ν ⟨hν1, hν2.le⟩
    obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, -, -, _, hpin_c_le, hFa_dom_rf, hFa_y0_M1⟩ :=
      hrf_fam β hβ_rf
    have hpin_in : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → x ∈ R10.obsStrip P M := fun x hx =>
      ⟨(hpin_in_raw x hx).1.le, (hpin_in_raw x hx).2⟩
    have hpin_bd : ‖pinY0 K K' ν β M ω‖ ≤ K_pin_ω / P := by
      rw [hKpinω_eq]
      exact (norm_pinY0_le (M := M) hP0 hω hωs).trans (div_le_div_of_nonneg_right hpin_c_le hP0.le)
    refine ⟨hpin_in, hpin_bd, fun hFa_dom => ?_⟩
    rw [FaY0_eq ha hP0 hFa_dom, hKFa_eq]
    refine (norm_toY0_le hFa_dom).trans ?_
    have hPr_E : (prof K K' ν β).E = profE K K' β ν y := by
      obtain ⟨_, Pr_hi, _, hPE_hi, hPF_hi, hPμ_hi, -⟩ := hhinv_fam β hβ_hinv ν ⟨hν1, hν2.le⟩
      exact (prof_spec ⟨Pr_hi, hPE_hi, hPμ_hi, hPF_hi⟩).1
    have hM_le : M ≤ max M 1 := le_max_left M 1
    have hlogP0 : 0 ≤ Real.log P := Real.log_nonneg hP1
    have hsub : R10.obsStrip P M ⊆ R10.obsStrip P (max M 1) := fun x hx =>
      ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right hM_le hlogP0)⟩
    have hsup_mono : R10.stripSup ha P M (Fa K K' ν β) ≤ R10.stripSup ha P (max M 1) (Fa K K' ν β) :=
      R10.stripSup_le (R10.stripSup_nonneg _ _ _ _) fun x hx =>
        ⟨R10.norm_ouRep_fst_le_stripSup hP0 hFa_dom (hsub hx),
         R10.norm_ouRep_snd_le_stripSup hP0 hFa_dom (hsub hx)⟩
    have hy0_mono : R10.y0Norm ha (prof K K' ν β) P M (Fa K K' ν β) ≤
        R10.y0Norm ha (prof K K' ν β) P (max M 1) (Fa K K' ν β) := by
      unfold R10.y0Norm; linarith
    exact hy0_mono.trans (hFa_y0_M1 (prof K K' ν β) hPr_E)
  -- Extract `hSph64`, `hP64_eq`, `hFa_dom`, and burning contour bounds from `hbl_fam`
  have hbl_data :
      sphere (0 : ℂ) (a / 64) ⊆ nonEig (lin K K' ν β ha hν1 hν2.le) ∧
      rieszP (res K K' ν β) 0 (a / 64) = PiCen K K' ν β ∧
      R10.pairFormDomain ha (Fa K K' ν β) ∧
      (∀ w ∈ sphere (0 : ℂ) (a / 64), ∀ h : XSpace a,
        R10.y0Norm ha (prof K K' ν β) P M (res K K' ν β w (burnOp K K' ν β h)) ≤
          C_mixb * a ^ D_mixb * ‖h‖ ∧
        ‖R10.pinX ha ω P (asmW' K K' β ν y) (res K K' ν β w (burnOp K K' ν β h))‖ ≤
          C_pinb * a ^ D_mixb / P * ‖h‖) := by
    obtain ⟨_, Pr_bl, R_bl, lamS_bl, lamA_bl, projS_bl, projA_bl, hPE_bl, hPμ_bl, hPF_bl, HR_bl,
      hSph_bl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFa_dom, hcont_bl, _, _, _⟩ := hbl_fam β hβ_bl
    obtain ⟨_, hNE_bl, hR_bl⟩ := res_eq_of_isResolventOn ha hν1 hν2.le hPE_bl hPμ_bl hPF_bl HR_bl
    have hSph64 : sphere (0 : ℂ) (a / 64) ⊆ nonEig (lin K K' ν β ha hν1 hν2.le) := by
      intro w hw; rw [← hNE_bl]
      refine hSph_bl ?_
      rw [mem_sphere, dist_zero_right] at hw
      rw [mem_sphere, dist_zero_right]
      dsimp only [a, Actual.famA] at hw
      linarith
    have hP64_eq : rieszP (res K K' ν β) 0 (a / 64) = PiCen K K' ν β := by
      obtain ⟨HR0, hRd0, hOpen0, hCpt0, -⟩ := res_spec K K' ν β ha hν1 hν2.le
      obtain ⟨hgeo1, hgeo2, -⟩ := hgeo a ha_geo
      obtain ⟨_, Pr_5, R_5, hPE_5, hPμ_5, hPF_5, HR_5, _, _, _, _, _, h12, h2F, hexh,
        _, hdS, _, _, _, hdA, _, _, _, hd1, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hfive_fam β hβ_five
      obtain ⟨_, hNE_5, -⟩ := res_eq_of_isResolventOn ha hν1 hν2.le hPE_5 hPμ_5 hPF_5 HR_5
      change dist (lamS_fn β : ℂ) (pocketZ0 a ν) < 1 / 4 * ‖pocketZ0 a ν‖ at hdS
      change |lamA_fn β| < 2 * a * pocketN0 / kumG (a / 2) at hdA
      change dist (lam1_fn β : ℂ) (a : ℂ) < a / 8 at hd1
      have hlamS_lt : |lamS_fn β| < a / 64 := by
        have h1 : ‖(lamS_fn β : ℂ)‖ ≤ ‖(lamS_fn β : ℂ) - pocketZ0 a ν‖ + ‖pocketZ0 a ν‖ := by
          simpa only [sub_add_cancel] using norm_add_le ((lamS_fn β : ℂ) - pocketZ0 a ν) (pocketZ0 a ν)
        rw [Complex.norm_real, Real.norm_eq_abs] at h1
        rw [dist_eq_norm] at hdS
        linarith only [h1, hdS, hgeo1, ha]
      have hlamA_lt : |lamA_fn β| < a / 64 := by linarith only [hdA, hgeo2, ha]
      have hlam1_gt : a / 2 < lam1_fn β := by
        rw [dist_eq_norm] at hd1
        have h1 : (lam1_fn β : ℂ) - (a : ℂ) = ((lam1_fn β - a : ℝ) : ℂ) := by push_cast; ring
        rw [h1, Complex.norm_real, Real.norm_eq_abs] at hd1
        linarith [(abs_lt.mp hd1).1]
      symm
      refine BurnRows.rieszP_eq_of_no_eigenvalues_annulus HR0 hOpen0 hRd0 hCpt0
        (by positivity) (by linarith) hSph64 hSph32 fun u lam hu hTu hlam32 => ?_
      have hnot : lam ∉ nonEig (lin K K' ν β ha hν1 hν2.le) := fun hmem =>
        hu (hmem u (by rw [hTu]))
      have hnot5 := mt (Set.ext_iff.mp hNE_5 lam).mp hnot
      have hre : -(a / 32) ≤ lam.re := by
        have := (abs_le.mp (Complex.abs_re_le_norm lam)).1; linarith
      rcases (hexh lam hre).mp hnot5 with h | h | h | h | h
      · rw [h, Complex.norm_real, Real.norm_eq_abs]; exact hlamS_lt
      · rw [h, Complex.norm_real, Real.norm_eq_abs]; exact hlamA_lt
      · rw [h, Complex.norm_real, Real.norm_eq_abs] at hlam32; linarith [le_abs_self (lam1_fn β)]
      · rw [h, Complex.norm_real, Real.norm_eq_abs] at hlam32; linarith [le_abs_self (lam2_fn β), h12]
      · rw [h, Complex.norm_real, Real.norm_eq_abs] at hlam32; linarith [le_abs_self (lamF_fn β), h12, h2F]
    have hPr_E : (prof K K' ν β).E = profE K K' β ν y :=
      (prof_spec ⟨Pr_bl, hPE_bl, hPμ_bl, hPF_bl⟩).1
    have hburn_eq : R10.burnSource (a := a) ν Pr_bl = burnOp K K' ν β :=
      burnSource_congr_E (hPE_bl.trans hPr_E.symm)
    refine ⟨hSph64, hP64_eq, hFa_dom, fun w hw h => ?_⟩
    have hw_bl : w ∈ sphere (0 : ℂ) ((1 / 64 : ℝ) * a) := by
      rw [mem_sphere, dist_zero_right] at hw ⊢; linarith
    obtain ⟨-, -, hy0_b, hpin_b⟩ := hcont_bl w hw_bl h
    have harg : R_bl w (R10.burnSource (a := a) ν Pr_bl h) =
        res K K' ν β w (burnOp K K' ν β h) :=
      (congrArg (fun T : X2Space a →L[ℂ] X2Space a => T (R10.burnSource (a := a) ν Pr_bl h))
        (hR_bl w (hSph64 hw))).trans
        (congrArg (res K K' ν β w) (congrArg (fun S : XSpace a →L[ℂ] X2Space a => S h) hburn_eq))
    have hy0_congr : R10.y0Norm ha (prof K K' ν β) P M (res K K' ν β w (burnOp K K' ν β h)) =
        R10.y0Norm ha Pr_bl P M (R_bl w (R10.burnSource (a := a) ν Pr_bl h)) := by
      rw [← harg]; unfold R10.y0Norm; rw [prof_SE_eq (hPE_bl.trans hPr_E.symm)]
    have hpin_congr : ‖R10.pinX ha ω P (asmW' K K' β ν y) (res K K' ν β w (burnOp K K' ν β h))‖ =
        ‖R10.pinX ha ω P (asmW' K K' β ν y) (R_bl w (R10.burnSource (a := a) ν Pr_bl h))‖ :=
      congrArg (fun u => ‖R10.pinX ha ω P (asmW' K K' β ν y) u‖) harg.symm
    exact ⟨hy0_congr.trans_le hy0_b, hpin_congr.trans_le hpin_b⟩
  -- Apply `Uobs_PiCenY0_strip`
  obtain ⟨hUobs_spec, hUobs_deriv, hUobs_diff, hPiCenY0_spec, obsRes, hobsRes_cont, hobsRes_spec,
    hPiCenY0_int⟩ :=
    Uobs_PiCenY0_strip ha hν1 hν2 hP0 hSph32 hbl_data.1 hbl_data.2.1 hU_out hspec_strip
      hhinv_data.1 (by positivity) hhinv_data.2.1
  -- Prepared contour bounds on `sphere 0 (a / 64)` from `hpl_fam`
  have hpl_cont_bd : ∀ w ∈ sphere (0 : ℂ) (a / 64),
      ‖(obsRes w - ((pinY0 K K' ν β M ω).comp (obsRes w)).smulRight (FaY0 K K' ν β M)).comp
        (embG K K' ν β H J Kg)‖ ≤ (C_Qp + C_pinp) * a ^ D_pinp / P ∧
      ‖((pinY0 K K' ν β M ω).comp (obsRes w)).comp (embG K K' ν β H J Kg)‖ ≤
        (C_Qp + C_pinp) * a ^ D_pinp / P := by
    obtain ⟨_, Pr_pl, R_pl, _, _, _, _, hPE_pl, hPμ_pl, hPF_pl, HR_pl, _, _, _, _, _, _, _, _, _,
      _, _, hpl_g⟩ := hpl_fam β hβ_pl
    obtain ⟨_, hNE_pl, hR_pl⟩ := res_eq_of_isResolventOn ha hν1 hν2.le hPE_pl hPμ_pl hPF_pl HR_pl
    have hPr_E : (prof K K' ν β).E = profE K K' β ν y :=
      (prof_spec ⟨Pr_pl, hPE_pl, hPμ_pl, hPF_pl⟩).1
    intro w hw
    let ζ : ℂ := w / (a : ℂ)
    have ha_pos : 0 < a := ha
    have hζ_sph : ζ ∈ sphere (0 : ℂ) (1 / 64) := by
      simp only [mem_sphere, dist_zero_right, ζ, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ha_pos]
      have hwn : ‖w‖ = a / 64 := by simpa [mem_sphere, dist_zero_right] using hw
      rw [hwn]; field_simp [ha_pos.ne']
    have hζ_th : ζ ∈ Metric.thickening δ_pl (sphere (0 : ℂ) (1 / 64)) :=
      Metric.self_subset_thickening hδpl0 _ hζ_sph
    have haζ : (a : ℂ) * ζ = w := by
      have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
      dsimp only [ζ]; field_simp [ha_c]
    have hB0 : 0 ≤ (C_Qp + C_pinp) * a ^ D_pinp / P := by positivity
    constructor
    · refine BurnRows.opNorm_le_of_dense_unit hB0 _ fun v hv hv1 => ?_
      let v' : BurnRows.GPrep a P H J Kg := ⟨v, subset_closure hv⟩
      have hg : R10.PreparedLow P H J Kg (1 * a ^ (0 : ℝ)) (embG K K' ν β H J Kg v') := by
        rw [Real.rpow_zero, mul_one, ← hv1]; exact BurnRows.preparedLow_of_mem_GPrepDense hP0 hv
      obtain ⟨-, hdom_v, hbd_v⟩ := (hpl_g _ hg).1 ζ hζ_th
      change R10.y0Norm ha Pr_pl P M
          (R10.pinProj ha ω P (asmW' K K' β ν y) (Fa K K' ν β) (R_pl ((a : ℂ) * ζ) (embG K K' ν β H J Kg v'))) +
        ‖R10.pinX ha ω P (asmW' K K' β ν y) (R_pl ((a : ℂ) * ζ) (embG K K' ν β H J Kg v'))‖ ≤
        (C_Qp + C_pinp) * a ^ D_pinp / P at hbd_v
      have harg_v : R_pl ((a : ℂ) * ζ) (embG K K' ν β H J Kg v') =
          res K K' ν β w (embG K K' ν β H J Kg v') := by
        rw [haζ]; exact congrArg (fun T : X2Space a →L[ℂ] X2Space a => T _) (hR_pl w (hbl_data.1 hw))
      obtain ⟨hU, hobs_v⟩ := hobsRes_spec w hw (embG K K' ν β H J Kg v')
      have hpin_eq : pinY0 K K' ν β M ω (obsRes w (embG K K' ν β H J Kg v')) =
          R10.pinX ha ω P (asmW' K K' β ν y) (res K K' ν β w (embG K K' ν β H J Kg v')) := by
        rw [hobs_v]; exact pinY0_toY0_eq_pinX ha hP0 hω hωs hhc_data.1 hU
      have hFa_dom := hbl_data.2.2.1
      have hchi_eq : obsRes w (embG K K' ν β H J Kg v') -
            pinY0 K K' ν β M ω (obsRes w (embG K K' ν β H J Kg v')) • FaY0 K K' ν β M =
          Actual.toY0 (M := M) ha (prof K K' ν β) hP0
            (R10.pinProj ha ω P (asmW' K K' β ν y) (Fa K K' ν β) (res K K' ν β w (embG K K' ν β H J Kg v')))
            (hU.sub (hFa_dom.smul _)) := by
        rw [hpin_eq, hobs_v, FaY0_eq ha hP0 hFa_dom,
          ← toY0_smul (M := M) (ha := ha) (Pr := prof K K' ν β) (hP0 := hP0) _ hFa_dom,
          ← toY0_sub (M := M) (ha := ha) (Pr := prof K K' ν β) (hP0 := hP0) hU (hFa_dom.smul _)]
        rfl
      change ‖obsRes w (embG K K' ν β H J Kg v') -
          pinY0 K K' ν β M ω (obsRes w (embG K K' ν β H J Kg v')) • FaY0 K K' ν β M‖ ≤ _
      rw [hchi_eq]
      have hy0_eq : R10.y0Norm ha (prof K K' ν β) P M
            (R10.pinProj ha ω P (asmW' K K' β ν y) (Fa K K' ν β) (res K K' ν β w (embG K K' ν β H J Kg v'))) =
          R10.y0Norm ha Pr_pl P M
            (R10.pinProj ha ω P (asmW' K K' β ν y) (Fa K K' ν β) (R_pl ((a : ℂ) * ζ) (embG K K' ν β H J Kg v'))) := by
        rw [harg_v]; unfold R10.y0Norm; rw [prof_SE_eq (hPE_pl.trans hPr_E.symm)]
      have hnn := norm_nonneg (R10.pinX ha ω P (asmW' K K' β ν y) (R_pl ((a : ℂ) * ζ) (embG K K' ν β H J Kg v')))
      exact (norm_toY0_le _).trans (by rw [hy0_eq]; linarith)
    · refine BurnRows.opNorm_le_of_dense_unit hB0 _ fun v hv hv1 => ?_
      let v' : BurnRows.GPrep a P H J Kg := ⟨v, subset_closure hv⟩
      have hg : R10.PreparedLow P H J Kg (1 * a ^ (0 : ℝ)) (embG K K' ν β H J Kg v') := by
        rw [Real.rpow_zero, mul_one, ← hv1]; exact BurnRows.preparedLow_of_mem_GPrepDense hP0 hv
      obtain ⟨-, -, hbd_v⟩ := (hpl_g _ hg).1 ζ hζ_th
      change R10.y0Norm ha Pr_pl P M
          (R10.pinProj ha ω P (asmW' K K' β ν y) (Fa K K' ν β) (R_pl ((a : ℂ) * ζ) (embG K K' ν β H J Kg v'))) +
        ‖R10.pinX ha ω P (asmW' K K' β ν y) (R_pl ((a : ℂ) * ζ) (embG K K' ν β H J Kg v'))‖ ≤
        (C_Qp + C_pinp) * a ^ D_pinp / P at hbd_v
      have harg_v : R_pl ((a : ℂ) * ζ) (embG K K' ν β H J Kg v') =
          res K K' ν β w (embG K K' ν β H J Kg v') := by
        rw [haζ]; exact congrArg (fun T : X2Space a →L[ℂ] X2Space a => T _) (hR_pl w (hbl_data.1 hw))
      obtain ⟨hU, hobs_v⟩ := hobsRes_spec w hw (embG K K' ν β H J Kg v')
      have hpin_eq : pinY0 K K' ν β M ω (obsRes w (embG K K' ν β H J Kg v')) =
          R10.pinX ha ω P (asmW' K K' β ν y) (R_pl ((a : ℂ) * ζ) (embG K K' ν β H J Kg v')) := by
        rw [hobs_v, pinY0_toY0_eq_pinX ha hP0 hω hωs hhc_data.1 hU, harg_v]
      change ‖pinY0 K K' ν β M ω (obsRes w (embG K K' ν β H J Kg v'))‖ ≤ _
      rw [hpin_eq]
      have hnn : 0 ≤ R10.y0Norm ha Pr_pl P M
          (R10.pinProj ha ω P (asmW' K K' β ν y) (Fa K K' ν β) (R_pl ((a : ℂ) * ζ) (embG K K' ν β H J Kg v'))) :=
        R10.y0Norm_nonneg ha Pr_pl P M _
      linarith
  -- Transfer contour bounds on `sphere 0 (a / 64)` to `PiCenY0`
  have hobs_ci : CircleIntegrable obsRes 0 (a / 64) := hobsRes_cont.circleIntegrable (by positivity)
  have hprep_cen_bd :
      ‖(PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
          (FaY0 K K' ν β M)).comp (embG K K' ν β H J Kg)‖ ≤ N / P ∧
      ‖((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (embG K K' ν β H J Kg)‖ ≤ N / P := by
    let L1 : (X2Space a →L[ℂ] Actual.Y0Space a P M) →L[ℂ] (GSpace a P H J Kg →L[ℂ] Actual.Y0Space a P M) :=
      LinearMap.mkContinuous
        { toFun := fun T => (T - ((pinY0 K K' ν β M ω).comp T).smulRight (FaY0 K K' ν β M)).comp
            (embG K K' ν β H J Kg)
          map_add' := fun T₁ T₂ => ContinuousLinearMap.ext fun v => by
            simp [add_smul]; abel
          map_smul' := fun c T => ContinuousLinearMap.ext fun v => by
            simp [smul_sub, smul_smul] }
        ((1 + ‖pinY0 K K' ν β M ω‖ * ‖FaY0 K K' ν β M‖) * ‖embG K K' ν β H J Kg‖)
        (fun T => by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
          change ‖T (embG K K' ν β H J Kg v) -
            (pinY0 K K' ν β M ω (T (embG K K' ν β H J Kg v))) • FaY0 K K' ν β M‖ ≤ _
          have h1 := norm_sub_le (T (embG K K' ν β H J Kg v))
            ((pinY0 K K' ν β M ω (T (embG K K' ν β H J Kg v))) • FaY0 K K' ν β M)
          rw [norm_smul] at h1
          have h2 : ‖T (embG K K' ν β H J Kg v)‖ ≤ ‖T‖ * ‖embG K K' ν β H J Kg‖ * ‖v‖ :=
            (T.le_opNorm _).trans (by
              calc ‖T‖ * ‖embG K K' ν β H J Kg v‖ ≤ ‖T‖ * (‖embG K K' ν β H J Kg‖ * ‖v‖) :=
                    mul_le_mul_of_nonneg_left ((embG K K' ν β H J Kg).le_opNorm v) (norm_nonneg _)
                _ = _ := by ring)
          have h3 : ‖pinY0 K K' ν β M ω (T (embG K K' ν β H J Kg v))‖ * ‖FaY0 K K' ν β M‖ ≤
              (‖pinY0 K K' ν β M ω‖ * ‖FaY0 K K' ν β M‖) * (‖T‖ * ‖embG K K' ν β H J Kg‖ * ‖v‖) := by
            calc _ ≤ (‖pinY0 K K' ν β M ω‖ * ‖T (embG K K' ν β H J Kg v)‖) * ‖FaY0 K K' ν β M‖ :=
                  mul_le_mul_of_nonneg_right ((pinY0 K K' ν β M ω).le_opNorm _) (norm_nonneg _)
              _ = (‖pinY0 K K' ν β M ω‖ * ‖FaY0 K K' ν β M‖) * ‖T (embG K K' ν β H J Kg v)‖ := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
          linarith)
    let L2 : (X2Space a →L[ℂ] Actual.Y0Space a P M) →L[ℂ] (GSpace a P H J Kg →L[ℂ] ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun T => ((pinY0 K K' ν β M ω).comp T).comp (embG K K' ν β H J Kg)
          map_add' := fun T₁ T₂ => ContinuousLinearMap.ext fun v => by simp
          map_smul' := fun c T => ContinuousLinearMap.ext fun v => by simp }
        (‖pinY0 K K' ν β M ω‖ * ‖embG K K' ν β H J Kg‖)
        (fun T => by
          calc ‖((pinY0 K K' ν β M ω).comp T).comp (embG K K' ν β H J Kg)‖
              ≤ ‖(pinY0 K K' ν β M ω).comp T‖ * ‖embG K K' ν β H J Kg‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (‖pinY0 K K' ν β M ω‖ * ‖T‖) * ‖embG K K' ν β H J Kg‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
            _ = _ := by ring)
    have hpoly : K_p * (a * a ^ D_pinp) ≤ N := by
      have ha1D : a * a ^ D_pinp ≤ (a + 1) ^ (Nat.ceil D_pinp + 1) := by
        rw [pow_succ']
        exact mul_le_mul (by linarith) (rpow_le_add_one_natPow ha1 hDpinp0) (by positivity) (by linarith)
      exact mul_le_mul hKp_le_KN (ha1D.trans (pow_le_pow_right₀ ha1_pos hDpinp_le_DN)) (by positivity) (by linarith)
    constructor
    · change ‖L1 (PiCenY0 K K' ν β M)‖ ≤ N / P
      rw [hPiCenY0_int, map_smul, ← clm_circleIntegral L1 hobs_ci]
      refine (norm_cauchy_avg_le (B := (C_Qp + C_pinp) * a ^ D_pinp / P)
        (by positivity) (by positivity) fun w hw => (hpl_cont_bd w hw).1).trans ?_
      calc (a / 64) * ((C_Qp + C_pinp) * a ^ D_pinp / P)
          = (K_p * (a * a ^ D_pinp)) / P := by rw [hKp_eq]; ring
        _ ≤ N / P := div_le_div_of_nonneg_right hpoly hP0.le
    · change ‖L2 (PiCenY0 K K' ν β M)‖ ≤ N / P
      rw [hPiCenY0_int, map_smul, ← clm_circleIntegral L2 hobs_ci]
      refine (norm_cauchy_avg_le (B := (C_Qp + C_pinp) * a ^ D_pinp / P)
        (by positivity) (by positivity) fun w hw => (hpl_cont_bd w hw).2).trans ?_
      calc (a / 64) * ((C_Qp + C_pinp) * a ^ D_pinp / P)
          = (K_p * (a * a ^ D_pinp)) / P := by rw [hKp_eq]; ring
        _ ≤ N / P := div_le_div_of_nonneg_right hpoly hP0.le
  -- Burning contour bounds transferred to `PiCenY0`
  have hFa_KFa : ‖FaY0 K K' ν β M‖ ≤ K_Fa * P := hhc_data.2.2 hbl_data.2.2.1
  have hburn_cen_bd :
      ‖(PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
          (FaY0 K K' ν β M)).comp (burnOp K K' ν β)‖ ≤ N ∧
      ‖((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β)‖ ≤ N / P := by
    let Lb1 : (X2Space a →L[ℂ] Actual.Y0Space a P M) →L[ℂ] (XSpace a →L[ℂ] Actual.Y0Space a P M) :=
      LinearMap.mkContinuous
        { toFun := fun T => T.comp (burnOp K K' ν β)
          map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl
          map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl }
        ‖burnOp K K' ν β‖ (fun T => by
          rw [mul_comm]; exact ContinuousLinearMap.opNorm_comp_le T (burnOp K K' ν β))
    let Lb2 : (X2Space a →L[ℂ] Actual.Y0Space a P M) →L[ℂ] (XSpace a →L[ℂ] ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun T => ((pinY0 K K' ν β M ω).comp T).comp (burnOp K K' ν β)
          map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp
          map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp }
        (‖pinY0 K K' ν β M ω‖ * ‖burnOp K K' ν β‖) (fun T => by
          calc ‖((pinY0 K K' ν β M ω).comp T).comp (burnOp K K' ν β)‖
              ≤ ‖(pinY0 K K' ν β M ω).comp T‖ * ‖burnOp K K' ν β‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (‖pinY0 K K' ν β M ω‖ * ‖T‖) * ‖burnOp K K' ν β‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
            _ = _ := by ring)
    have ha1D : a * a ^ D_mixb ≤ (a + 1) ^ DN := by
      have h1 : a * a ^ D_mixb ≤ (a + 1) ^ (Nat.ceil D_mixb + 1) := by
        rw [pow_succ']
        exact mul_le_mul (by linarith) (rpow_le_add_one_natPow ha1 hDmixb0) (by positivity) (by linarith)
      exact h1.trans (pow_le_pow_right₀ ha1_pos hDmixb_le_DN)
    have hPiB : ‖(PiCenY0 K K' ν β M).comp (burnOp K K' ν β)‖ ≤ (C_mixb / 64) * (a * a ^ D_mixb) := by
      change ‖Lb1 (PiCenY0 K K' ν β M)‖ ≤ _
      rw [hPiCenY0_int, map_smul, ← clm_circleIntegral Lb1 hobs_ci]
      refine (norm_cauchy_avg_le (B := C_mixb * a ^ D_mixb) (by positivity) (by positivity) fun w hw => ?_).trans_eq (by ring)
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
      obtain ⟨hU, hobs_h⟩ := hobsRes_spec w hw (burnOp K K' ν β h)
      change ‖obsRes w (burnOp K K' ν β h)‖ ≤ _
      rw [hobs_h]
      exact (norm_toY0_le hU).trans (hbl_data.2.2.2 w hw h).1
    have hPinB : ‖((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β)‖ ≤
        (C_pinb / 64) * (a * a ^ D_mixb) / P := by
      change ‖Lb2 (PiCenY0 K K' ν β M)‖ ≤ _
      rw [hPiCenY0_int, map_smul, ← clm_circleIntegral Lb2 hobs_ci]
      refine (norm_cauchy_avg_le (B := C_pinb * a ^ D_mixb / P) (by positivity) (by positivity) fun w hw => ?_).trans_eq (by ring)
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
      obtain ⟨hU, hobs_h⟩ := hobsRes_spec w hw (burnOp K K' ν β h)
      change ‖pinY0 K K' ν β M ω (obsRes w (burnOp K K' ν β h))‖ ≤ _
      rw [hobs_h, pinY0_toY0_eq_pinX ha hP0 hω hωs hhc_data.1 hU]
      exact (hbl_data.2.2.2 w hw h).2
    constructor
    · have hsub_eq : (PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
          (FaY0 K K' ν β M)).comp (burnOp K K' ν β) =
          (PiCenY0 K K' ν β M).comp (burnOp K K' ν β) -
          (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β)).smulRight
            (FaY0 K K' ν β M) := by
        refine ContinuousLinearMap.ext fun h => rfl
      rw [hsub_eq]
      have hsr : ‖(((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β)).smulRight
          (FaY0 K K' ν β M)‖ ≤
          ‖((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β)‖ *
            ‖FaY0 K K' ν β M‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
        change ‖((((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β)) h) •
          FaY0 K K' ν β M‖ ≤ _
        rw [norm_smul]
        calc _ ≤ (‖((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β)‖ * ‖h‖) *
              ‖FaY0 K K' ν β M‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ h) (norm_nonneg _)
          _ = _ := by ring
      calc ‖(PiCenY0 K K' ν β M).comp (burnOp K K' ν β) -
            (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β)).smulRight
              (FaY0 K K' ν β M)‖
          ≤ ‖(PiCenY0 K K' ν β M).comp (burnOp K K' ν β)‖ +
            ‖(((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β)).smulRight
              (FaY0 K K' ν β M)‖ := norm_sub_le _ _
        _ ≤ (C_mixb / 64) * (a * a ^ D_mixb) +
            ((C_pinb / 64) * (a * a ^ D_mixb) / P) * (K_Fa * P) :=
            add_le_add hPiB (hsr.trans (mul_le_mul hPinB hFa_KFa (norm_nonneg _) (by positivity)))
        _ = K_b_chi * (a * a ^ D_mixb) := by rw [hKbchi_eq]; field_simp [hP0.ne']
        _ ≤ N := mul_le_mul hKbchi_le_KN ha1D (by positivity) (by linarith)
    · calc ‖((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β)‖
          ≤ (K_b_pin * (a * a ^ D_mixb)) / P := by rw [hKbpin_eq]; exact hPinB
        _ ≤ N / P := div_le_div_of_nonneg_right
            (mul_le_mul hKbpin_le_KN ha1D (by positivity) (by linarith)) hP0.le
  -- Second-derivative integrability of `pinM(iη)` and `Mord P (iη)` on `ℝ`
  have hd2_int :
      Integrable (deriv (deriv (fun η : ℝ => pinM K K' ν β M ω ((η : ℂ) * I)))) volume ∧
      Integrable (deriv (deriv (fun η : ℝ => Mord K K' ν β M ω P ((η : ℂ) * I)))) volume := by
    refine Mord_pinM_second_deriv_integrable ha hP0 hRQ_deriv hUobs_deriv
      (R_hi := 3600 * P ^ 2) (C_R := 8 * ‖QCen K K' ν β‖) (C_U := 123 * Real.sqrt P * ‖QCen K K' ν β‖)
      (by nlinarith) (by positivity) (by positivity) ?_ ?_
    · intro η hη
      obtain ⟨hzL, hRbd, -⟩ := hhinv_data.2.2 η hη
      rw [hRQ_eq_nonEig _ hzL]
      calc ‖res K K' ν β ((η : ℂ) * I) * QCen K K' ν β‖
          ≤ ‖res K K' ν β ((η : ℂ) * I)‖ * ‖QCen K K' ν β‖ := norm_mul_le _ _
        _ ≤ (8 / |η|) * ‖QCen K K' ν β‖ := mul_le_mul_of_nonneg_right hRbd (norm_nonneg _)
        _ = 8 * ‖QCen K K' ν β‖ / |η| := by ring
    · intro η hη
      obtain ⟨hzL, -, hy0_hi⟩ := hhinv_data.2.2 η hη
      have hzU : ((η : ℂ) * I) ∈ {z : ℂ | |z.re| < a / 64} := by simp; positivity
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
      obtain ⟨hU, hobs_g⟩ := hUobs_spec _ hzU g
      rw [hobs_g]
      have hQ_g : RQ K K' ν β ((η : ℂ) * I) g = res K K' ν β ((η : ℂ) * I) (QCen K K' ν β g) :=
        congrArg (fun T : X2Space a →L[ℂ] X2Space a => T g) (hRQ_eq_nonEig _ hzL)
      refine (norm_toY0_le hU).trans ?_
      rw [hQ_g]
      calc R10.y0Norm ha (prof K K' ν β) P M (res K K' ν β ((η : ℂ) * I) (QCen K K' ν β g))
          ≤ (123 * Real.sqrt P / |η| ^ (3 / 4 : ℝ)) * ‖QCen K K' ν β g‖ := hy0_hi (QCen K K' ν β g)
        _ ≤ (123 * Real.sqrt P / |η| ^ (3 / 4 : ℝ)) * (‖QCen K K' ν β‖ * ‖g‖) :=
            mul_le_mul_of_nonneg_left ((QCen K K' ν β).le_opNorm g) (by positivity)
        _ = (123 * Real.sqrt P * ‖QCen K K' ν β‖ / |η| ^ (3 / 4 : ℝ)) * ‖g‖ := by ring
  have hFa_N : ‖FaY0 K K' ν β M‖ ≤ N * P := by
    have hA : (1 : ℝ) ≤ (a + 1) ^ DN := one_le_pow₀ ha1_pos
    calc ‖FaY0 K K' ν β M‖ ≤ K_Fa * P := hFa_KFa
      _ ≤ (KN * 1) * P := mul_le_mul_of_nonneg_right (by linarith) hP0.le
      _ ≤ (KN * (a + 1) ^ DN) * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by linarith)) hP0.le
  have hpin_N : ‖pinY0 K K' ν β M ω‖ ≤ N / P := by
    have hA : (1 : ℝ) ≤ (a + 1) ^ DN := one_le_pow₀ ha1_pos
    refine hhc_data.2.1.trans (div_le_div_of_nonneg_right ?_ hP0.le)
    calc K_pin_ω ≤ KN * 1 := by linarith
      _ ≤ KN * (a + 1) ^ DN := mul_le_mul_of_nonneg_left hA (by linarith)
  exact ⟨ha, hP0, ha1, hP1, h2aP, hFa_N, hpin_N, hhc_data.1, hSph32, hU_out,
    hUobs_spec, hUobs_diff, hd2_int.1, hd2_int.2,
    hprep_cen_bd.1, hprep_cen_bd.2, hburn_cen_bd.1, hburn_cen_bd.2⟩


private lemma filtered_mult_d2_integrable {K K' : ℝ → ℝ → ℝ} {ν β M H J Kg : ℝ} {ω : ℝ → ℝ}
    (ha : 0 < Actual.famA K K' ν β) (hP0 : 0 < famP K K' ν β)
    (hUobs_diff : DifferentiableOn ℂ (Uobs K K' ν β M) {z : ℂ | |z.re| < Actual.famA K K' ν β / 64})
    (hd2_Mord : Integrable (deriv (deriv (fun η : ℝ => Mord K K' ν β M ω (famP K K' ν β) ((η : ℂ) * I)))) volume)
    (hd2_pin : Integrable (deriv (deriv (fun η : ℝ => pinM K K' ν β M ω ((η : ℂ) * I)))) volume) :
    Integrable (deriv (deriv (fun η : ℝ => Mprep K K' ν β M H J Kg ω (famP K K' ν β) ((η : ℂ) * I)))) volume ∧
    Integrable (deriv (deriv (fun η : ℝ => Mburn K K' ν β M ω (famP K K' ν β) ((η : ℂ) * I)))) volume ∧
    Integrable (deriv (deriv (fun η : ℝ => Mpin K K' ν β M ω ((η : ℂ) * I)))) volume := by
  let a := Actual.famA K K' ν β
  let P := famP K K' ν β
  let V : Set ℂ := {z : ℂ | |z.re| < a / 64} ∩ {z : ℂ | -(P / 2) < z.re}
  have hV_open : IsOpen V :=
    (SpecChain.isOpen_vstrip (a / 64)).inter (isOpen_lt continuous_const Complex.continuous_re)
  have hI_in : ∀ η : ℝ, (η : ℂ) * I ∈ V :=
    fun η => ⟨by simp; positivity, by simp; positivity⟩
  have hpin_holo : DifferentiableOn ℂ (pinM K K' ν β M ω) V :=
    ((ContinuousLinearMap.compL ℂ (X2Space a) (Actual.Y0Space a P M) ℂ) (pinY0 K K' ν β M ω)).differentiable.comp_differentiableOn
      (hUobs_diff.mono inter_subset_left)
  have hMord_holo : DifferentiableOn ℂ (Mord K K' ν β M ω P) V := by
    have hneP : ∀ z ∈ V, z + (P : ℂ) ≠ 0 := fun z hz h0 => by
      have := congrArg Complex.re h0; simp at this
      have hre : -(P / 2) < z.re := hz.2; linarith
    have hφ1 : DifferentiableOn ℂ (fun z : ℂ => (P : ℂ) / (z + (P : ℂ))) V := fun z hz =>
      ((hasDerivAt_const z (P : ℂ)).div ((hasDerivAt_id z).add_const (P : ℂ))
        (hneP z hz)).differentiableAt.differentiableWithinAt
    have hφ2 : DifferentiableOn ℂ (fun z : ℂ => z * (P : ℂ) / (z + (P : ℂ))) V := fun z hz =>
      (((hasDerivAt_id z).mul_const (P : ℂ)).div ((hasDerivAt_id z).add_const (P : ℂ))
        (hneP z hz)).differentiableAt.differentiableWithinAt
    have hk_d : DifferentiableOn ℂ (kM K K' ν β M ω P) V := hφ1.smul hpin_holo
    have hv_d : DifferentiableOn ℂ (vM K K' ν β M ω P) V := hφ2.smul hpin_holo
    have hW_d : DifferentiableOn ℂ (WM K K' ν β M ω P) V :=
      (hUobs_diff.mono inter_subset_left).sub
        (((ContinuousLinearMap.smulRightL ℂ (X2Space a) (Actual.Y0Space a P M)).flip (FaY0 K K' ν β M)).differentiable.comp_differentiableOn hk_d)
    exact triple_differentiableOn hW_d hk_d hv_d
  exact ⟨clm_comp_holo_imag_d2_integrable hV_open hI_in
      ((ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (X2Space a) (YSpace a P M)).flip
        (embG K K' ν β H J Kg)) hMord_holo hd2_Mord,
    clm_comp_holo_imag_d2_integrable hV_open hI_in
      ((ContinuousLinearMap.compL ℂ (XSpace a) (X2Space a) (YSpace a P M)).flip
        (burnOp K K' ν β)) hMord_holo hd2_Mord,
    clm_comp_holo_imag_d2_integrable hV_open hI_in
      ((ContinuousLinearMap.compL ℂ (XSpace a) (X2Space a) ℂ).flip
        (burnOp K K' ν β)) hpin_holo hd2_pin⟩


set_option maxHeartbeats 1600000 in
/-- **Uniform-window `family_filtered_and_central_bounds`** at `unifEpsStar hF` (SEAMS S9). -/
theorem family_filtered_and_central_bounds_at_unifEpsStar {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + unifEpsStar hF)
    {M H J Kg : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ (_ : 1 / 2 ≤ ν) (_ : ν < 1),
    ∃ b c KN : ℝ, ∃ DN : ℕ, ∃ β₀ : ℝ,
      0 < c ∧ c < b ∧ b < 1 / 1024 ∧ 1 ≤ KN ∧
      ∀ β ≥ β₀,
        ∃ (_ : 0 < Actual.famA K K' ν β) (_ : 0 < famP K K' ν β),
          let a := Actual.famA K K' ν β
          let P := famP K K' ν β
          let N := KN * (a + 1) ^ DN
          1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
          ‖FaY0 K K' ν β M‖ ≤ N * P ∧
          ‖pinY0 K K' ν β M ω‖ ≤ N / P ∧
          ‖(PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
              (FaY0 K K' ν β M)).comp (embG K K' ν β H J Kg)‖ ≤ N / P ∧
          ‖((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
              (embG K K' ν β H J Kg)‖ ≤ N / P ∧
          ‖(PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
              (FaY0 K K' ν β M)).comp (burnOp K K' ν β)‖ ≤ N ∧
          ‖((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
              (burnOp K K' ν β)‖ ≤ N / P ∧
          IsInvFourierCont (fun η => Mprep K K' ν β M H J Kg ω P ((η : ℂ) * I))
            (Kprep K K' ν β M H J Kg ω) ∧
          IsInvFourierCont (fun η => Mburn K K' ν β M ω P ((η : ℂ) * I))
            (Kburn K K' ν β M ω) ∧
          IsInvFourierCont (fun η => Mpin K K' ν β M ω ((η : ℂ) * I))
            (Kpin K K' ν β M ω) ∧
          (∀ t : ℝ, t ≠ 0 →
            |t| * Real.exp (b * a * |t|) * ‖Kprep K K' ν β M H J Kg ω t‖ ≤ N / P ∧
            |t| * Real.exp (b * a * |t|) * ‖Kburn K K' ν β M ω t‖ ≤ N ∧
            |t| * Real.exp (b * a * |t|) * ‖Kpin K K' ν β M ω t‖ ≤ N / P) ∧
          (∀ q : ℕ,
            let Bq : ℝ := (N * (q.factorial : ℝ) / (b - c) ^ q)
            Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
              ‖Kprep K K' ν β M H J Kg ω t‖) ∧
            ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
              ‖Kprep K K' ν β M H J Kg ω t‖ ≤ Bq / (P * a ^ q) ∧
            Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
              ‖Kburn K K' ν β M ω t‖) ∧
            ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
              ‖Kburn K K' ν β M ω t‖ ≤ Bq / a ^ q ∧
            Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
              ‖Kpin K K' ν β M ω t‖) ∧
            ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
              ‖Kpin K K' ν β M ω t‖ ≤ Bq / (P * a ^ q)) := by
  obtain ⟨hν1, hν2, b, c, C_fk, D_fk, β_fk, hc0, hcb, hb1024, hCfk0, hDfk0, hfk_fam⟩ :=
    filteredkernelv4_theorem_family_at_unifEpsStar hF hL1 hL2 hM0 hH6 hJ0 hKg0 hω hωs hd₀
  obtain ⟨_, _, KN_c, DN_c, β_c, hKNc1, hcen_fam⟩ :=
    family_uobs_central_package_at_unifEpsStar hF hL1 hL2 hM0 hH6 hJ0 hKg0 hω hωs hd₀
  obtain ⟨KN, DN, hKN_eq, hDN_eq⟩ : ∃ (k : ℝ) (d : ℕ),
      k = max KN_c C_fk ∧ d = max DN_c (Nat.ceil D_fk) := ⟨_, _, rfl, rfl⟩
  have hKN1 : 1 ≤ KN := hKNc1.trans (by rw [hKN_eq]; exact le_max_left _ _)
  have hKNc_le : KN_c ≤ KN := by rw [hKN_eq]; exact le_max_left _ _
  have hCfk_le_KN : C_fk ≤ KN := by rw [hKN_eq]; exact le_max_right _ _
  have hDNc_le : DN_c ≤ DN := by rw [hDN_eq]; exact le_max_left _ _
  have hDfk_le_DN : Nat.ceil D_fk ≤ DN := by rw [hDN_eq]; exact le_max_right _ _
  refine ⟨hν1, hν2, b, c, KN, DN, max β_fk β_c, hc0, hcb, hb1024, hKN1, fun β hβ => ?_⟩
  have hβ_fk : β_fk ≤ β := (le_max_left _ _).trans hβ
  have hβ_c : β_c ≤ β := (le_max_right _ _).trans hβ
  let a := Actual.famA K K' ν β
  let P := famP K K' ν β
  let y := mZero K K' β ν
  let N := KN * (a + 1) ^ DN
  obtain ⟨ha, hP0, ha1, hP1, h2aP, hFa_Nc, hpin_Nc, hpin_in, hSph32, hU_out,
    hUobs_spec, hUobs_diff, hd2_pin, hd2_Mord, hpc1, hpc2, hbc1, hbc2⟩ := hcen_fam β hβ_c
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have hNc_le_N : KN_c * (a + 1) ^ DN_c ≤ N :=
    mul_le_mul hKNc_le (pow_le_pow_right₀ ha1_pos hDNc_le) (by positivity) (by linarith)
  -- Unpack `filteredkernelv4_theorem_family` and identify with `Actual.Kprep`, `Kburn`, `Kpin`
  have hfk_canon :
      IsInvFourierCont (fun η => Mprep K K' ν β M H J Kg ω P ((η : ℂ) * I))
        (Kprep K K' ν β M H J Kg ω) ∧
      IsInvFourierCont (fun η => Mburn K K' ν β M ω P ((η : ℂ) * I))
        (Kburn K K' ν β M ω) ∧
      IsInvFourierCont (fun η => Mpin K K' ν β M ω ((η : ℂ) * I))
        (Kpin K K' ν β M ω) ∧
      (∀ t : ℝ, t ≠ 0 →
        |t| * Real.exp (b * a * |t|) * ‖Kprep K K' ν β M H J Kg ω t‖ ≤ N / P ∧
        |t| * Real.exp (b * a * |t|) * ‖Kburn K K' ν β M ω t‖ ≤ N ∧
        |t| * Real.exp (b * a * |t|) * ‖Kpin K K' ν β M ω t‖ ≤ N / P) ∧
      (∀ q : ℕ,
        let Bq : ℝ := N * (q.factorial : ℝ) / (b - c) ^ q
        Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Kprep K K' ν β M H J Kg ω t‖) ∧
        ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖Kprep K K' ν β M H J Kg ω t‖ ≤ Bq / (P * a ^ q) ∧
        Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Kburn K K' ν β M ω t‖) ∧
        ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖Kburn K K' ν β M ω t‖ ≤ Bq / a ^ q ∧
        Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Kpin K K' ν β M ω t‖) ∧
        ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖Kpin K K' ν β M ω t‖ ≤ Bq / (P * a ^ q)) := by
    obtain ⟨_, _, Pr_fk, R_fk, M_p, M_b, M_pin_fk, K_p_raw, K_b_raw, K_pin_raw,
      hPE_fk, hPμ_fk, hPF_fk, HR_fk, -, -, -, -, hFa_dom_fk, -, -, -,
      hMp_eq, hMb_eq, hMpin_eq, hKp_int, hKb_int, hKpin_int,
      hKp_ft, hKb_ft, hKpin_ft, hpt_fk, hmom_fk⟩ := hfk_fam β hβ_fk
    obtain ⟨_, hNE_fk, hR_fk⟩ := res_eq_of_isResolventOn ha hν1 hν2.le hPE_fk hPμ_fk hPF_fk HR_fk
    have hPr_E : (prof K K' ν β).E = profE K K' β ν y :=
      (prof_spec ⟨Pr_fk, hPE_fk, hPμ_fk, hPF_fk⟩).1
    have hRQ_fk : ∀ z : ℂ, |z.re| < a / 64 →
        SpecChain.reducedRes R_fk (a / 32) z = RQ K K' ν β z := fun z hz => by
      change SpecChain.reducedRes R_fk (a / 32) z = SpecChain.reducedRes (res K K' ν β) (a / 32) z
      unfold SpecChain.reducedRes
      by_cases hlt : ‖z‖ < a / 32
      · simp only [hlt, ↓reduceIte, cauchyRes]
        congr 1
        exact circleIntegral.integral_congr (by positivity) fun w hw =>
          congrArg (fun T : X2Space a →L[ℂ] X2Space a => (w - z)⁻¹ • T) (hR_fk w (hSph32 hw))
      · simp only [hlt, ↓reduceIte]
        push Not at hlt
        let P_fk : X2Space a →L[ℂ] X2Space a := rieszP R_fk 0 (a / 32)
        have hP_fk : P_fk = rieszP (res K K' ν β) 0 (a / 32) := by
          unfold P_fk rieszP cInt; congr 1
          exact circleIntegral.integral_congr (by positivity) fun w hw =>
            congrArg (fun T : X2Space a →L[ℂ] X2Space a => (1 : ℂ) • T) (hR_fk w (hSph32 hw))
        exact (congrArg (fun T : X2Space a →L[ℂ] X2Space a => T * (1 - P_fk))
          (hR_fk z (hU_out z hz hlt))).trans
          (congrArg (fun T : X2Space a →L[ℂ] X2Space a => res K K' ν β z * (1 - T)) hP_fk)
    have hburn_fk : R10.burnSource (a := a) ν Pr_fk = burnOp K K' ν β :=
      burnSource_congr_E (hPE_fk.trans hPr_E.symm)
    -- Identify `M_p`, `M_b`, `M_pin_fk` with `Actual.Mprep`, `Actual.Mburn`, `Actual.Mpin` on `i ℝ`
    have hMord_at : ∀ (η : ℝ) (g : X2Space a),
        let z := ((η : ℂ) * I)
        ∃ hW : R10.pairFormDomain ha (R10.filterW ha ω P (asmW' K K' β ν y) (Fa K K' ν β) z (RQ K K' ν β z g)),
          Mord K K' ν β M ω P z g =
            BurnRows.toY0C2 (M := M) ha Pr_fk hP0
              (R10.filterW ha ω P (asmW' K K' β ν y) (Fa K K' ν β) z (RQ K K' ν β z g)) hW
              (R10.filterK ha ω P (asmW' K K' β ν y) z (RQ K K' ν β z g))
              (R10.filterV ha ω P (asmW' K K' β ν y) z (RQ K K' ν β z g)) := fun η g => by
      have hzU : ((η : ℂ) * I) ∈ {z : ℂ | |z.re| < a / 64} := by simp; positivity
      obtain ⟨hU, hobs_g⟩ := hUobs_spec _ hzU g
      have hpin_g : pinM K K' ν β M ω ((η : ℂ) * I) g =
          R10.pinX ha ω P (asmW' K K' β ν y) (RQ K K' ν β ((η : ℂ) * I) g) := by
        change pinY0 K K' ν β M ω (Uobs K K' ν β M ((η : ℂ) * I) g) = _
        rw [hobs_g, pinY0_toY0_eq_pinX ha hP0 hω hωs hpin_in hU]
      have hk_g : kM K K' ν β M ω P ((η : ℂ) * I) g =
          R10.filterK ha ω P (asmW' K K' β ν y) ((η : ℂ) * I) (RQ K K' ν β ((η : ℂ) * I) g) := by
        change ((P : ℂ) / (((η : ℂ) * I) + (P : ℂ))) * pinM K K' ν β M ω ((η : ℂ) * I) g = _
        rw [hpin_g]; rfl
      have hv_g : vM K K' ν β M ω P ((η : ℂ) * I) g =
          R10.filterV ha ω P (asmW' K K' β ν y) ((η : ℂ) * I) (RQ K K' ν β ((η : ℂ) * I) g) := by
        change (((η : ℂ) * I) * (P : ℂ) / (((η : ℂ) * I) + (P : ℂ))) * pinM K K' ν β M ω ((η : ℂ) * I) g = _
        rw [hpin_g]; unfold R10.filterV R10.filterK; ring
      have hFa_dom : R10.pairFormDomain ha (Fa K K' ν β) := hFa_dom_fk
      have hW_dom : R10.pairFormDomain ha
          (R10.filterW ha ω P (asmW' K K' β ν y) (Fa K K' ν β) ((η : ℂ) * I) (RQ K K' ν β ((η : ℂ) * I) g)) :=
        hU.sub (hFa_dom.smul _)
      refine ⟨hW_dom, ?_⟩
      apply Prod.ext
      · change Uobs K K' ν β M ((η : ℂ) * I) g -
            kM K K' ν β M ω P ((η : ℂ) * I) g • FaY0 K K' ν β M =
          Actual.toY0 (M := M) ha Pr_fk hP0 _ hW_dom
        rw [hobs_g, hk_g, FaY0_eq ha hP0 hFa_dom,
          ← toY0_smul (M := M) (ha := ha) (Pr := prof K K' ν β) (hP0 := hP0) _ hFa_dom,
          ← toY0_sub (M := M) (ha := ha) (Pr := prof K K' ν β) (hP0 := hP0) hU (hFa_dom.smul _)]
        exact toY0_congr_profile (hPr_E.trans hPE_fk.symm) _ hW_dom
      · exact Prod.ext hk_g hv_g
    have hMp_imag : ∀ η : ℝ, M_p ((η : ℂ) * I) = Mprep K K' ν β M H J Kg ω P ((η : ℂ) * I) := fun η => by
      have hzU : ((η : ℂ) * I) ∈ {z : ℂ | |z.re| < a / 64} := by simp; positivity
      refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨hW1, h1⟩ := hMp_eq _ hzU v
      obtain ⟨hW2, h2⟩ := hMord_at η (embG K K' ν β H J Kg v)
      change M_p ((η : ℂ) * I) v = Mord K K' ν β M ω P ((η : ℂ) * I) (embG K K' ν β H J Kg v)
      rw [h1, h2]
      have hRQ_v : SpecChain.reducedRes R_fk (a / 32) ((η : ℂ) * I) (embX a P H J Kg v) =
          RQ K K' ν β ((η : ℂ) * I) (embG K K' ν β H J Kg v) :=
        congrArg (fun T : X2Space a →L[ℂ] X2Space a => T (embG K K' ν β H J Kg v)) (hRQ_fk _ hzU)
      exact Prod.ext
        (toY0_congr_vec (congrArg (R10.filterW ha ω P (asmW' K K' β ν y) (Fa K K' ν β) ((η : ℂ) * I)) hRQ_v) hW1 hW2)
        (Prod.ext
          (congrArg (R10.filterK ha ω P (asmW' K K' β ν y) ((η : ℂ) * I)) hRQ_v)
          (congrArg (R10.filterV ha ω P (asmW' K K' β ν y) ((η : ℂ) * I)) hRQ_v))
    have hMb_imag : ∀ η : ℝ, M_b ((η : ℂ) * I) = Mburn K K' ν β M ω P ((η : ℂ) * I) := fun η => by
      have hzU : ((η : ℂ) * I) ∈ {z : ℂ | |z.re| < a / 64} := by simp; positivity
      refine ContinuousLinearMap.ext fun h => ?_
      obtain ⟨hW1, h1⟩ := hMb_eq _ hzU h
      obtain ⟨hW2, h2⟩ := hMord_at η (burnOp K K' ν β h)
      change M_b ((η : ℂ) * I) h = Mord K K' ν β M ω P ((η : ℂ) * I) (burnOp K K' ν β h)
      rw [h1, h2]
      have hRQ_h : SpecChain.reducedRes R_fk (a / 32) ((η : ℂ) * I) (R10.burnSource (a := a) ν Pr_fk h) =
          RQ K K' ν β ((η : ℂ) * I) (burnOp K K' ν β h) :=
        (congrArg (fun T : X2Space a →L[ℂ] X2Space a => T (R10.burnSource (a := a) ν Pr_fk h))
          (hRQ_fk _ hzU)).trans
          (congrArg (RQ K K' ν β ((η : ℂ) * I)) (congrArg (fun S : XSpace a →L[ℂ] X2Space a => S h) hburn_fk))
      exact Prod.ext
        (toY0_congr_vec (congrArg (R10.filterW ha ω P (asmW' K K' β ν y) (Fa K K' ν β) ((η : ℂ) * I)) hRQ_h) hW1 hW2)
        (Prod.ext
          (congrArg (R10.filterK ha ω P (asmW' K K' β ν y) ((η : ℂ) * I)) hRQ_h)
          (congrArg (R10.filterV ha ω P (asmW' K K' β ν y) ((η : ℂ) * I)) hRQ_h))
    have hMpin_imag : ∀ η : ℝ, M_pin_fk ((η : ℂ) * I) = Mpin K K' ν β M ω ((η : ℂ) * I) := fun η => by
      have hzU : ((η : ℂ) * I) ∈ {z : ℂ | |z.re| < a / 64} := by simp; positivity
      refine ContinuousLinearMap.ext fun h => ?_
      have hRQ_h : SpecChain.reducedRes R_fk (a / 32) ((η : ℂ) * I) (R10.burnSource (a := a) ν Pr_fk h) =
          RQ K K' ν β ((η : ℂ) * I) (burnOp K K' ν β h) :=
        (congrArg (fun T : X2Space a →L[ℂ] X2Space a => T (R10.burnSource (a := a) ν Pr_fk h))
          (hRQ_fk _ hzU)).trans
          (congrArg (RQ K K' ν β ((η : ℂ) * I)) (congrArg (fun S : XSpace a →L[ℂ] X2Space a => S h) hburn_fk))
      have h1 := hMpin_eq _ hzU h
      obtain ⟨hU, hobs_h⟩ := hUobs_spec _ hzU (burnOp K K' ν β h)
      change M_pin_fk ((η : ℂ) * I) h =
        pinY0 K K' ν β M ω (Uobs K K' ν β M ((η : ℂ) * I) (burnOp K K' ν β h))
      rw [h1, hobs_h, pinY0_toY0_eq_pinX ha hP0 hω hωs hpin_in hU]
      exact congrArg (R10.pinX ha ω P (asmW' K K' β ν y)) hRQ_h
    obtain ⟨hMprep_d2, hMburn_d2, hMpin_d2⟩ :=
      filtered_mult_d2_integrable ha hP0 hUobs_diff hd2_Mord hd2_pin
    have hCfk_le_N : C_fk * a ^ D_fk ≤ N :=
      mul_le_mul hCfk_le_KN ((rpow_le_add_one_natPow ha1 hDfk0).trans (pow_le_pow_right₀ ha1_pos hDfk_le_DN))
        (by positivity) (by linarith)
    obtain ⟨hKp_c, hKp_pt, hKp_m⟩ := filtered_raw_to_canon ha hc0
      hKp_int (fun η => (hKp_ft η).trans (hMp_imag η)) hMprep_d2
      (fun t ht => (hpt_fk t ht).1) (fun q => ⟨(hmom_fk q).1, (hmom_fk q).2.1⟩)
    obtain ⟨hKb_c, hKb_pt, hKb_m⟩ := filtered_raw_to_canon ha hc0
      hKb_int (fun η => (hKb_ft η).trans (hMb_imag η)) hMburn_d2
      (fun t ht => (hpt_fk t ht).2.1) (fun q => ⟨(hmom_fk q).2.2.1, (hmom_fk q).2.2.2.1⟩)
    obtain ⟨hKpin_c, hKpin_pt, hKpin_m⟩ := filtered_raw_to_canon ha hc0
      hKpin_int (fun η => (hKpin_ft η).trans (hMpin_imag η)) hMpin_d2
      (fun t ht => (hpt_fk t ht).2.2) (fun q => ⟨(hmom_fk q).2.2.2.2.1, (hmom_fk q).2.2.2.2.2⟩)
    refine ⟨hKp_c, hKb_c, hKpin_c, fun t ht => ⟨?_, ?_, ?_⟩, fun q => ?_⟩
    · exact (hKp_pt t ht).trans (div_le_div_of_nonneg_right hCfk_le_N hP0.le)
    · exact (hKb_pt t ht).trans hCfk_le_N
    · exact (hKpin_pt t ht).trans (div_le_div_of_nonneg_right hCfk_le_N hP0.le)
    · have hfac_nn : 0 ≤ (q.factorial : ℝ) / (b - c) ^ q := by
        have : 0 < b - c := by linarith
        positivity
      have hNq_le : (C_fk * (q.factorial : ℝ) / (b - c) ^ q) * a ^ D_fk ≤
          N * (q.factorial : ℝ) / (b - c) ^ q := by
        calc (C_fk * (q.factorial : ℝ) / (b - c) ^ q) * a ^ D_fk
            = (C_fk * a ^ D_fk) * ((q.factorial : ℝ) / (b - c) ^ q) := by ring
          _ ≤ N * ((q.factorial : ℝ) / (b - c) ^ q) := mul_le_mul_of_nonneg_right hCfk_le_N hfac_nn
          _ = N * (q.factorial : ℝ) / (b - c) ^ q := by ring
      refine ⟨(hKp_m q).1, (hKp_m q).2.trans (div_le_div_of_nonneg_right hNq_le (by positivity)),
        (hKb_m q).1, (hKb_m q).2.trans (div_le_div_of_nonneg_right hNq_le (by positivity)),
        (hKpin_m q).1, (hKpin_m q).2.trans (div_le_div_of_nonneg_right hNq_le (by positivity))⟩
  -- Final package assembly
  exact ⟨ha, hP0, ha1, hP1, h2aP,
    hFa_Nc.trans (mul_le_mul_of_nonneg_right hNc_le_N hP0.le),
    hpin_Nc.trans (div_le_div_of_nonneg_right hNc_le_N hP0.le),
    hpc1.trans (div_le_div_of_nonneg_right hNc_le_N hP0.le),
    hpc2.trans (div_le_div_of_nonneg_right hNc_le_N hP0.le),
    hbc1.trans hNc_le_N,
    hbc2.trans (div_le_div_of_nonneg_right hNc_le_N hP0.le),
    hfk_canon.1, hfk_canon.2.1, hfk_canon.2.2.1, hfk_canon.2.2.2.1, hfk_canon.2.2.2.2⟩


/-- **Headline uniform-window `family_filtered_and_central_bounds_unif` (SEAMS S9)**. -/
theorem family_filtered_and_central_bounds_unif {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∀ {M H J Kg : ℝ} {ω : ℝ → ℝ},
          0 < M → 6 ≤ H → 0 ≤ J → 0 ≤ Kg →
          Continuous ω → (∀ η, 1 ≤ |η| → ω η = 0) →
          (∫ η, ω η * deriv innerTheta η ≠ 0) →
          ∃ (_ : 1 / 2 ≤ ν) (_ : ν < 1),
          ∃ b c KN : ℝ, ∃ DN : ℕ, ∃ β₀ : ℝ,
            0 < c ∧ c < b ∧ b < 1 / 1024 ∧ 1 ≤ KN ∧
            ∀ β ≥ β₀,
              ∃ (_ : 0 < Actual.famA K K' ν β) (_ : 0 < famP K K' ν β),
                let a := Actual.famA K K' ν β
                let P := famP K K' ν β
                let N := KN * (a + 1) ^ DN
                1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
                ‖FaY0 K K' ν β M‖ ≤ N * P ∧
                ‖pinY0 K K' ν β M ω‖ ≤ N / P ∧
                ‖(PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
                    (FaY0 K K' ν β M)).comp (embG K K' ν β H J Kg)‖ ≤ N / P ∧
                ‖((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
                    (embG K K' ν β H J Kg)‖ ≤ N / P ∧
                ‖(PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
                    (FaY0 K K' ν β M)).comp (burnOp K K' ν β)‖ ≤ N ∧
                ‖((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
                    (burnOp K K' ν β)‖ ≤ N / P ∧
                IsInvFourierCont (fun η => Mprep K K' ν β M H J Kg ω P ((η : ℂ) * I))
                  (Kprep K K' ν β M H J Kg ω) ∧
                IsInvFourierCont (fun η => Mburn K K' ν β M ω P ((η : ℂ) * I))
                  (Kburn K K' ν β M ω) ∧
                IsInvFourierCont (fun η => Mpin K K' ν β M ω ((η : ℂ) * I))
                  (Kpin K K' ν β M ω) ∧
                (∀ t : ℝ, t ≠ 0 →
                  |t| * Real.exp (b * a * |t|) * ‖Kprep K K' ν β M H J Kg ω t‖ ≤ N / P ∧
                  |t| * Real.exp (b * a * |t|) * ‖Kburn K K' ν β M ω t‖ ≤ N ∧
                  |t| * Real.exp (b * a * |t|) * ‖Kpin K K' ν β M ω t‖ ≤ N / P) ∧
                (∀ q : ℕ,
                  let Bq : ℝ := (N * (q.factorial : ℝ) / (b - c) ^ q)
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                    ‖Kprep K K' ν β M H J Kg ω t‖) ∧
                  ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                    ‖Kprep K K' ν β M H J Kg ω t‖ ≤ Bq / (P * a ^ q) ∧
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                    ‖Kburn K K' ν β M ω t‖) ∧
                  ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                    ‖Kburn K K' ν β M ω t‖ ≤ Bq / a ^ q ∧
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                    ‖Kpin K K' ν β M ω t‖) ∧
                  ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                    ‖Kpin K K' ν β M ω t‖ ≤ Bq / (P * a ^ q)) :=
  ⟨unifEpsStar hF, unifEpsStar_pos hF, fun {_ν} h1 h2 {_M _H _J _Kg} {_ω} hM hH hJ hKg hω hωs hd =>
    family_filtered_and_central_bounds_at_unifEpsStar hF h1 h2 hM hH hJ hKg hω hωs hd⟩

set_option maxHeartbeats 1200000 in
/-- **Uniform-window Corollary `artificialv4:fullkernel`** at `unifEpsStar hF` (SEAMS S9). -/
theorem artificialv4_fullkernel_actual_at_unifEpsStar {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + unifEpsStar hF)
    {M H J Kg c₁ c₂ : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ (_ : 1 / 2 ≤ ν) (_ : ν < 1),
    ∃ b c C_pt : ℝ, ∃ C_mom : ℕ → ℝ, ∃ D_N : ℕ, ∃ β₀ : ℝ,
      0 < c ∧ c < b ∧ b < 1 / 1024 ∧ 0 < C_pt ∧ (∀ q, 0 < C_mom q) ∧
      ∀ β ≥ β₀,
        ∃ (_ : 0 < Actual.famA K K' ν β) (_ : 0 < famP K K' ν β),
          let a := Actual.famA K K' ν β
          let P := famP K K' ν β
          2 * a ≤ P ∧
          IsInvFourierCont (fun η => MpinArt K K' ν β M ω ((η : ℂ) * I))
            (KpinFull K K' ν β M ω) ∧
          (∀ t : ℝ, t ≠ 0 →
            |t| * Real.exp (b * a * |t|) * ‖KpinFull K K' ν β M ω t‖ ≤
              C_pt * (a + 1) ^ D_N / P) ∧
          (∀ q : ℕ,
            Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
              ‖KpinFull K K' ν β M ω t‖) ∧
            ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
              ‖KpinFull K K' ν β M ω t‖ ≤
              C_mom q * (a + 1) ^ D_N / (P * a ^ q)) ∧
          ∀ ϖ : ℝ, 2 * a ≤ ϖ → c₁ * P ≤ ϖ → ϖ ≤ c₂ * P →
            IsInvFourierCont (fun η => MprepArt K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))
              (KprepFull K K' ν β M H J Kg ω ϖ) ∧
            IsInvFourierCont (fun η => MburnArt K K' ν β M ω ϖ ((η : ℂ) * I))
              (KburnFull K K' ν β M ω ϖ) ∧
            (∀ t : ℝ, t ≠ 0 →
              |t| * Real.exp (b * a * |t|) * ‖KprepFull K K' ν β M H J Kg ω ϖ t‖ ≤
                C_pt * (a + 1) ^ D_N / P ∧
              |t| * Real.exp (b * a * |t|) * ‖KburnFull K K' ν β M ω ϖ t‖ ≤
                C_pt * (a + 1) ^ D_N) ∧
            (∀ q : ℕ,
              Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                ‖KprepFull K K' ν β M H J Kg ω ϖ t‖) ∧
              ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                ‖KprepFull K K' ν β M H J Kg ω ϖ t‖ ≤
                C_mom q * (a + 1) ^ D_N / (P * a ^ q) ∧
              Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                ‖KburnFull K K' ν β M ω ϖ t‖) ∧
              ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                ‖KburnFull K K' ν β M ω ϖ t‖ ≤
                C_mom q * (a + 1) ^ D_N / a ^ q) := by
  obtain ⟨hν1, hν2, b, c, KN, DN, β₀, hc0, hcb, hb1024, hKN1, hfam⟩ :=
    family_filtered_and_central_bounds_at_unifEpsStar hF hL1 hL2 hM0 hH6 hJ0 hKg0 hω hωs hd₀
  have hc₂0 : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hbc0 : 0 < b - c := by linarith
  have hbc1 : b - c ≤ 1 := by linarith
  let M_q : ℕ → ℝ := fun q => (1 / (b - c)) ^ q
  have hMq0 : M_q 0 = 1 := by simp [M_q]
  have hMq1 : ∀ q : ℕ, 1 ≤ M_q q := fun q =>
    one_le_pow₀ ((one_le_div hbc0).mpr hbc1)
  let C_p_raw : ℝ := 4 + (c₂ + 1) + 8 * (1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) +
    (4 / 3) * (1 + 2 / c₁ + 16 / 3) + (2 / c₁) * (4 + 2 / c₁ + 4) + 12
  let C_pt : ℝ := max (C_p_raw * KN ^ 2) ((1 + 4 / 3) * KN)
  let C_m_raw : ℕ → ℝ := fun q =>
    (3 + (c₂ + 1) + (2 : ℝ) ^ (q + 2) * (1 + (c₂ + 1) + 2 * (c₂ + 1) / c₁) +
      (1 + 2 / c₁ + 4) / (1 - c) ^ (q + 1) + (4 / c₁ + 4 + 4 / c₁)) * (q.factorial : ℝ) * M_q q
  let C_mom : ℕ → ℝ := fun q =>
    max (C_m_raw q * KN ^ 2) (((1 + 1 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * M_q q) * KN)
  have h1c : 0 < 1 - c := by linarith
  have hCpt0 : 0 < C_pt := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hCm0 : ∀ q, 0 < C_mom q := fun q => by
    have hMq_pos : 0 < M_q q := lt_of_lt_of_le zero_lt_one (hMq1 q)
    exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨hν1, hν2, b, c, C_pt, C_mom, 2 * DN + 1, β₀, hc0, hcb, hb1024, hCpt0, hCm0, fun β hβ => ?_⟩
  obtain ⟨ha, hP0, ha1, hP1, h2aP, hFa_N, -, hprep_chi, hprep_pin, hburn_chi, hburn_pin,
    hKp_c, hKb_c, hKpin_c, hpt_red, hmom_red⟩ := hfam β hβ
  let a := Actual.famA K K' ν β
  let P := famP K K' ν β
  let N := KN * (a + 1) ^ DN
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have hN1 : 1 ≤ N := by
    have h1 : (1 : ℝ) ≤ (a + 1) ^ DN := one_le_pow₀ ha1_pos
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ KN * (a + 1) ^ DN := mul_le_mul hKN1 h1 zero_le_one (by linarith)
  have h1aN2 : (1 + a) * N ^ 2 = KN ^ 2 * (a + 1) ^ (2 * DN + 1) := by
    dsimp only [N]; rw [mul_pow, ← pow_mul, mul_comm DN 2, pow_succ]; ring
  have hN_le_poly : N ≤ KN * (a + 1) ^ (2 * DN + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1_pos (by omega)) (by linarith)
  -- Helper: extract componentwise `W_P`, `k_P`, `v_P` from a product `YSpace` kernel `K_prod`
  let projW : (YSpace a P M) →L[ℂ] (Actual.Y0Space a P M) := ContinuousLinearMap.fst ℂ _ _
  let projKV : (YSpace a P M) →L[ℂ] (ℂ × ℂ) := ContinuousLinearMap.snd ℂ _ _
  let projK : (YSpace a P M) →L[ℂ] ℂ := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp projKV
  let projV : (YSpace a P M) →L[ℂ] ℂ := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp projKV
  -- (1) Full artificial raw burning pin kernel `KpinFull`
  have hpin_full := fullArt_pin_basis_free (M_q := M_q)
    ha1 hc0 hcb (by linarith) hN1 (by positivity : 0 ≤ 1 / P) hMq1
    (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β))
    (by simpa [div_eq_mul_inv] using hburn_pin)
    (fun η => Mpin K K' ν β M ω ((η : ℂ) * I)) (Kpin K K' ν β M ω) hKpin_c
    (fun q => ⟨(hmom_red q).2.2.2.2.1, (hmom_red q).2.2.2.2.2.trans_eq (by
      dsimp only [M_q, N, a, P]; rw [div_pow, one_pow]; field_simp [hP0.ne', hbc0.ne', ha.ne'])⟩)
    (fun t ht => (hpt_red t ht).2.2.trans_eq (by ring))
  have hMpin_eq : (fun η : ℝ => Mpin K K' ν β M ω ((η : ℂ) * I) +
        (((η : ℂ) * I + (a : ℂ))⁻¹ •
          (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β)))) =
      fun η : ℝ => MpinArt K K' ν β M ω ((η : ℂ) * I) := by
    funext η; refine ContinuousLinearMap.ext fun h => ?_
    change pinY0 K K' ν β M ω (Uobs K K' ν β M ((η : ℂ) * I) (burnOp K K' ν β h)) +
        ((η : ℂ) * I + (a : ℂ))⁻¹ * pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (burnOp K K' ν β h)) =
      pinY0 K K' ν β M ω (Uobs K K' ν β M ((η : ℂ) * I) (burnOp K K' ν β h) +
        ((η : ℂ) * I + (a : ℂ))⁻¹ • PiCenY0 K K' ν β M (burnOp K K' ν β h))
    rw [map_add, map_smul]; rfl
  dsimp only at hpin_full
  dsimp only [a] at hMpin_eq
  rw [hMpin_eq] at hpin_full
  refine ⟨ha, hP0, h2aP, hpin_full.1, ?_, ?_, ?_⟩
  · intro t ht
    refine (hpin_full.2.1 t ht).trans ?_
    calc (1 + 4 / 3) * N * (1 / P) ≤ ((1 + 4 / 3) * KN) * (a + 1) ^ (2 * DN + 1) / P := by
          have h1 := mul_le_mul_of_nonneg_left hN_le_poly (by norm_num : (0 : ℝ) ≤ 1 + 4 / 3)
          calc (1 + 4 / 3) * N * (1 / P) = ((1 + 4 / 3) * N) / P := by ring
            _ ≤ ((1 + 4 / 3) * (KN * (a + 1) ^ (2 * DN + 1))) / P := div_le_div_of_nonneg_right h1 hP0.le
            _ = _ := by ring
      _ ≤ C_pt * (a + 1) ^ (2 * DN + 1) / P :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hP0.le
  · intro q
    refine ⟨(hpin_full.2.2 q).1, (hpin_full.2.2 q).2.trans ?_⟩
    have hfac_nn : 0 ≤ (1 + 1 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * M_q q := by
      have : 0 ≤ M_q q := le_trans zero_le_one (hMq1 q); positivity
    calc ((1 + 1 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * M_q q) * N * (1 / P) / a ^ q
        = (((1 + 1 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * M_q q) * N) / (P * a ^ q) := by ring
      _ ≤ (((1 + 1 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * M_q q) * (KN * (a + 1) ^ (2 * DN + 1))) / (P * a ^ q) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN_le_poly hfac_nn) (by positivity)
      _ = (((1 + 1 / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * M_q q) * KN) * (a + 1) ^ (2 * DN + 1) / (P * a ^ q) := by ring
      _ ≤ C_mom q * (a + 1) ^ (2 * DN + 1) / (P * a ^ q) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
  · -- (2) Prepared & burning full artificial filtered kernels at EVERY admissible rate `ϖ`
    intro ϖ hϖa hϖ1 hϖ2
    -- Prepared branch (`D_in = 1 / P`, `D_pin = 1 / P`)
    let K_pW := fun t => projW.comp (Kprep K K' ν β M H J Kg ω t)
    let K_pk := fun t => projK.comp (Kprep K K' ν β M H J Kg ω t)
    let K_pv := fun t => projV.comp (Kprep K K' ν β M H J Kg ω t)
    have hKp_norm_le : ∀ t, ‖K_pW t‖ ≤ ‖Kprep K K' ν β M H J Kg ω t‖ ∧
        ‖K_pk t‖ ≤ ‖Kprep K K' ν β M H J Kg ω t‖ ∧ ‖K_pv t‖ ≤ ‖Kprep K K' ν β M H J Kg ω t‖ := fun t => by
      refine ⟨?_, ?_, ?_⟩
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
          (norm_fst_le _).trans (ContinuousLinearMap.le_opNorm _ v)
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
          ((norm_fst_le _).trans (norm_snd_le _)).trans (ContinuousLinearMap.le_opNorm _ v)
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
          ((norm_snd_le _).trans (norm_snd_le _)).trans (ContinuousLinearMap.le_opNorm _ v)
    have hprep_full := fullArt_triple_basis_free (M_q := M_q)
      ha1 hP1 hc0 hcb (by linarith) hc₁ hϖa hϖ1 hϖ2 hN1 (by positivity : 0 ≤ 1 / P)
      (by positivity : 0 ≤ 1 / P) le_rfl hMq0 hMq1 hFa_N
      ((PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
          (FaY0 K K' ν β M)).comp (embG K K' ν β H J Kg))
      (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (embG K K' ν β H J Kg))
      (by simpa [div_eq_mul_inv] using hprep_chi) (by simpa [div_eq_mul_inv] using hprep_pin)
      (fun η => (Uobs K K' ν β M ((η : ℂ) * I)).comp (embG K K' ν β H J Kg))
      (fun η => (pinM K K' ν β M ω ((η : ℂ) * I)).comp (embG K K' ν β H J Kg))
      K_pW K_pk K_pv
      (isInvFourierCont_comp_clm
        ((ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (YSpace a P M) (Actual.Y0Space a P M)) projW) hKp_c)
      (isInvFourierCont_comp_clm
        ((ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (YSpace a P M) ℂ) projK) hKp_c)
      (isInvFourierCont_comp_clm
        ((ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (YSpace a P M) ℂ) projV) hKp_c)
      (fun q => by
        have hmq := hmom_red q
        have hwt_m : AEStronglyMeasurable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)) volume :=
          ((continuous_abs.pow q).mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable
        have hbd_eq : N * (q.factorial : ℝ) / (b - c) ^ q / (P * a ^ q) =
            N * (q.factorial : ℝ) * M_q q * (1 / P) / a ^ q := by
          dsimp only [M_q]; rw [div_pow, one_pow]; field_simp [hP0.ne', hbc0.ne', ha.ne']
        have hW_i : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pW t‖) volume :=
          hmq.1.mono' (hwt_m.mul ((ContinuousLinearMap.compL ℂ _ _ _) projW |>.continuous.comp_aestronglyMeasurable hKp_c.1.aestronglyMeasurable).norm)
            (Eventually.of_forall fun t => by
              rw [Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (hKp_norm_le t).1 (by positivity))
        have hk_i : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pk t‖) volume :=
          hmq.1.mono' (hwt_m.mul ((ContinuousLinearMap.compL ℂ _ _ _) projK |>.continuous.comp_aestronglyMeasurable hKp_c.1.aestronglyMeasurable).norm)
            (Eventually.of_forall fun t => by
              rw [Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (hKp_norm_le t).2.1 (by positivity))
        have hv_i : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pv t‖) volume :=
          hmq.1.mono' (hwt_m.mul ((ContinuousLinearMap.compL ℂ _ _ _) projV |>.continuous.comp_aestronglyMeasurable hKp_c.1.aestronglyMeasurable).norm)
            (Eventually.of_forall fun t => by
              rw [Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (hKp_norm_le t).2.2 (by positivity))
        exact ⟨hW_i, hk_i, hv_i,
          (integral_mono hW_i hmq.1 fun t => mul_le_mul_of_nonneg_left (hKp_norm_le t).1 (by positivity)).trans (hmq.2.1.trans_eq hbd_eq),
          (integral_mono hk_i hmq.1 fun t => mul_le_mul_of_nonneg_left (hKp_norm_le t).2.1 (by positivity)).trans (hmq.2.1.trans_eq hbd_eq),
          (integral_mono hv_i hmq.1 fun t => mul_le_mul_of_nonneg_left (hKp_norm_le t).2.2 (by positivity)).trans (hmq.2.1.trans_eq hbd_eq)⟩)
      (fun t ht => by
        have hp := (hpt_red t ht).1.trans_eq (by ring : N / P = N * (1 / P))
        exact ⟨(mul_le_mul_of_nonneg_left (hKp_norm_le t).1 (by positivity)).trans hp,
          (mul_le_mul_of_nonneg_left (hKp_norm_le t).2.1 (by positivity)).trans hp,
          (mul_le_mul_of_nonneg_left (hKp_norm_le t).2.2 (by positivity)).trans hp⟩)
    -- Identify the multiplier of `hprep_full` with `MprepArt`
    have hMp_art_eq :
        (fun η : ℝ =>
          (((Uobs K K' ν β M ((η : ℂ) * I)).comp (embG K K' ν β H J Kg) +
              ((η : ℂ) * I + (a : ℂ))⁻¹ •
                ((PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
                    (FaY0 K K' ν β M)).comp (embG K K' ν β H J Kg) +
                  (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
                    (embG K K' ν β H J Kg)).smulRight (FaY0 K K' ν β M))) -
            (((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) •
              ((pinM K K' ν β M ω ((η : ℂ) * I)).comp (embG K K' ν β H J Kg) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ •
                  (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
                    (embG K K' ν β H J Kg)))).smulRight (FaY0 K K' ν β M)).prod
           ((((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) •
              ((pinM K K' ν β M ω ((η : ℂ) * I)).comp (embG K K' ν β H J Kg) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ •
                  (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
                    (embG K K' ν β H J Kg)))).prod
            ((((η : ℂ) * I) * (ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) •
              ((pinM K K' ν β M ω ((η : ℂ) * I)).comp (embG K K' ν β H J Kg) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ •
                  (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
                    (embG K K' ν β H J Kg)))))) =
        fun η : ℝ => MprepArt K K' ν β M H J Kg ω ϖ ((η : ℂ) * I) := by
      funext η; refine ContinuousLinearMap.ext fun v => ?_
      have hpin_v : (pinM K K' ν β M ω ((η : ℂ) * I) (embG K K' ν β H J Kg v) +
            ((η : ℂ) * I + (a : ℂ))⁻¹ * pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (embG K K' ν β H J Kg v))) =
          pinMArt K K' ν β M ω ((η : ℂ) * I) (embG K K' ν β H J Kg v) := by
        change pinY0 K K' ν β M ω (Uobs K K' ν β M ((η : ℂ) * I) (embG K K' ν β H J Kg v)) + _ =
          pinY0 K K' ν β M ω (Uobs K K' ν β M ((η : ℂ) * I) (embG K K' ν β H J Kg v) +
            ((η : ℂ) * I + (a : ℂ))⁻¹ • PiCenY0 K K' ν β M (embG K K' ν β H J Kg v))
        rw [map_add, map_smul]; rfl
      apply Prod.ext
      · change (Uobs K K' ν β M ((η : ℂ) * I) (embG K K' ν β H J Kg v) +
            ((η : ℂ) * I + (a : ℂ))⁻¹ •
              ((PiCenY0 K K' ν β M (embG K K' ν β H J Kg v) -
                pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (embG K K' ν β H J Kg v)) • FaY0 K K' ν β M) +
                pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (embG K K' ν β H J Kg v)) • FaY0 K K' ν β M)) -
            (((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) *
              (pinM K K' ν β M ω ((η : ℂ) * I) (embG K K' ν β H J Kg v) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ *
                  pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (embG K K' ν β H J Kg v)))) • FaY0 K K' ν β M =
          (Uobs K K' ν β M ((η : ℂ) * I) (embG K K' ν β H J Kg v) +
            ((η : ℂ) * I + (a : ℂ))⁻¹ • PiCenY0 K K' ν β M (embG K K' ν β H J Kg v)) -
            (((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) *
              pinMArt K K' ν β M ω ((η : ℂ) * I) (embG K K' ν β H J Kg v)) • FaY0 K K' ν β M
        rw [sub_add_cancel, hpin_v]
      · apply Prod.ext
        · change ((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) *
              (pinM K K' ν β M ω ((η : ℂ) * I) (embG K K' ν β H J Kg v) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ *
                  pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (embG K K' ν β H J Kg v))) =
            ((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) * pinMArt K K' ν β M ω ((η : ℂ) * I) (embG K K' ν β H J Kg v)
          rw [hpin_v]
        · change (((η : ℂ) * I) * (ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) *
              (pinM K K' ν β M ω ((η : ℂ) * I) (embG K K' ν β H J Kg v) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ *
                  pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (embG K K' ν β H J Kg v))) =
            (((η : ℂ) * I) * (ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) *
              pinMArt K K' ν β M ω ((η : ℂ) * I) (embG K K' ν β H J Kg v)
          rw [hpin_v]
    dsimp only at hprep_full
    dsimp only [a] at hMp_art_eq
    rw [hMp_art_eq] at hprep_full
    -- Burning branch (`D_in = 1`, `D_pin = 1 / P`)
    let K_bW := fun t => projW.comp (Kburn K K' ν β M ω t)
    let K_bk := fun t => projK.comp (Kburn K K' ν β M ω t)
    let K_bv := fun t => projV.comp (Kburn K K' ν β M ω t)
    have hKb_norm_le : ∀ t, ‖K_bW t‖ ≤ ‖Kburn K K' ν β M ω t‖ ∧
        ‖K_bk t‖ ≤ ‖Kburn K K' ν β M ω t‖ ∧ ‖K_bv t‖ ≤ ‖Kburn K K' ν β M ω t‖ := fun t => by
      refine ⟨?_, ?_, ?_⟩
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h =>
          (norm_fst_le _).trans (ContinuousLinearMap.le_opNorm _ h)
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h =>
          ((norm_fst_le _).trans (norm_snd_le _)).trans (ContinuousLinearMap.le_opNorm _ h)
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h =>
          ((norm_snd_le _).trans (norm_snd_le _)).trans (ContinuousLinearMap.le_opNorm _ h)
    have hburn_full := fullArt_triple_basis_free (M_q := M_q)
      ha1 hP1 hc0 hcb (by linarith) hc₁ hϖa hϖ1 hϖ2 hN1 zero_le_one
      (by positivity : 0 ≤ 1 / P) ((div_le_one hP0).mpr hP1) hMq0 hMq1 hFa_N
      ((PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
          (FaY0 K K' ν β M)).comp (burnOp K K' ν β))
      (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp (burnOp K K' ν β))
      (by simpa [mul_one] using hburn_chi) (by simpa [div_eq_mul_inv] using hburn_pin)
      (fun η => (Uobs K K' ν β M ((η : ℂ) * I)).comp (burnOp K K' ν β))
      (fun η => (pinM K K' ν β M ω ((η : ℂ) * I)).comp (burnOp K K' ν β))
      K_bW K_bk K_bv
      (isInvFourierCont_comp_clm
        ((ContinuousLinearMap.compL ℂ (XSpace a) (YSpace a P M) (Actual.Y0Space a P M)) projW) hKb_c)
      (isInvFourierCont_comp_clm
        ((ContinuousLinearMap.compL ℂ (XSpace a) (YSpace a P M) ℂ) projK) hKb_c)
      (isInvFourierCont_comp_clm
        ((ContinuousLinearMap.compL ℂ (XSpace a) (YSpace a P M) ℂ) projV) hKb_c)
      (fun q => by
        have hmq := hmom_red q
        have hwt_m : AEStronglyMeasurable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)) volume :=
          ((continuous_abs.pow q).mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable
        have hbd_eq : N * (q.factorial : ℝ) / (b - c) ^ q / a ^ q =
            N * (q.factorial : ℝ) * M_q q * 1 / a ^ q := by
          dsimp only [M_q]; rw [div_pow, one_pow]; field_simp [hbc0.ne', ha.ne']
        have hW_i : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_bW t‖) volume :=
          hmq.2.2.1.mono' (hwt_m.mul ((ContinuousLinearMap.compL ℂ _ _ _) projW |>.continuous.comp_aestronglyMeasurable hKb_c.1.aestronglyMeasurable).norm)
            (Eventually.of_forall fun t => by
              rw [Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (hKb_norm_le t).1 (by positivity))
        have hk_i : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_bk t‖) volume :=
          hmq.2.2.1.mono' (hwt_m.mul ((ContinuousLinearMap.compL ℂ _ _ _) projK |>.continuous.comp_aestronglyMeasurable hKb_c.1.aestronglyMeasurable).norm)
            (Eventually.of_forall fun t => by
              rw [Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (hKb_norm_le t).2.1 (by positivity))
        have hv_i : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖K_bv t‖) volume :=
          hmq.2.2.1.mono' (hwt_m.mul ((ContinuousLinearMap.compL ℂ _ _ _) projV |>.continuous.comp_aestronglyMeasurable hKb_c.1.aestronglyMeasurable).norm)
            (Eventually.of_forall fun t => by
              rw [Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (hKb_norm_le t).2.2 (by positivity))
        exact ⟨hW_i, hk_i, hv_i,
          (integral_mono hW_i hmq.2.2.1 fun t => mul_le_mul_of_nonneg_left (hKb_norm_le t).1 (by positivity)).trans (hmq.2.2.2.1.trans_eq hbd_eq),
          (integral_mono hk_i hmq.2.2.1 fun t => mul_le_mul_of_nonneg_left (hKb_norm_le t).2.1 (by positivity)).trans (hmq.2.2.2.1.trans_eq hbd_eq),
          (integral_mono hv_i hmq.2.2.1 fun t => mul_le_mul_of_nonneg_left (hKb_norm_le t).2.2 (by positivity)).trans (hmq.2.2.2.1.trans_eq hbd_eq)⟩)
      (fun t ht => by
        have hb := (hpt_red t ht).2.1.trans_eq (mul_one N).symm
        exact ⟨(mul_le_mul_of_nonneg_left (hKb_norm_le t).1 (by positivity)).trans hb,
          (mul_le_mul_of_nonneg_left (hKb_norm_le t).2.1 (by positivity)).trans hb,
          (mul_le_mul_of_nonneg_left (hKb_norm_le t).2.2 (by positivity)).trans hb⟩)
    have hMb_art_eq :
        (fun η : ℝ =>
          (((Uobs K K' ν β M ((η : ℂ) * I)).comp (burnOp K K' ν β) +
              ((η : ℂ) * I + (a : ℂ))⁻¹ •
                ((PiCenY0 K K' ν β M - ((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).smulRight
                    (FaY0 K K' ν β M)).comp (burnOp K K' ν β) +
                  (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
                    (burnOp K K' ν β)).smulRight (FaY0 K K' ν β M))) -
            (((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) •
              ((pinM K K' ν β M ω ((η : ℂ) * I)).comp (burnOp K K' ν β) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ •
                  (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
                    (burnOp K K' ν β)))).smulRight (FaY0 K K' ν β M)).prod
           ((((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) •
              ((pinM K K' ν β M ω ((η : ℂ) * I)).comp (burnOp K K' ν β) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ •
                  (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
                    (burnOp K K' ν β)))).prod
            ((((η : ℂ) * I) * (ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) •
              ((pinM K K' ν β M ω ((η : ℂ) * I)).comp (burnOp K K' ν β) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ •
                  (((pinY0 K K' ν β M ω).comp (PiCenY0 K K' ν β M)).comp
                    (burnOp K K' ν β)))))) =
        fun η : ℝ => MburnArt K K' ν β M ω ϖ ((η : ℂ) * I) := by
      funext η; refine ContinuousLinearMap.ext fun h => ?_
      have hpin_h : (pinM K K' ν β M ω ((η : ℂ) * I) (burnOp K K' ν β h) +
            ((η : ℂ) * I + (a : ℂ))⁻¹ * pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (burnOp K K' ν β h))) =
          pinMArt K K' ν β M ω ((η : ℂ) * I) (burnOp K K' ν β h) := by
        change pinY0 K K' ν β M ω (Uobs K K' ν β M ((η : ℂ) * I) (burnOp K K' ν β h)) + _ =
          pinY0 K K' ν β M ω (Uobs K K' ν β M ((η : ℂ) * I) (burnOp K K' ν β h) +
            ((η : ℂ) * I + (a : ℂ))⁻¹ • PiCenY0 K K' ν β M (burnOp K K' ν β h))
        rw [map_add, map_smul]; rfl
      apply Prod.ext
      · change (Uobs K K' ν β M ((η : ℂ) * I) (burnOp K K' ν β h) +
            ((η : ℂ) * I + (a : ℂ))⁻¹ •
              ((PiCenY0 K K' ν β M (burnOp K K' ν β h) -
                pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (burnOp K K' ν β h)) • FaY0 K K' ν β M) +
                pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (burnOp K K' ν β h)) • FaY0 K K' ν β M)) -
            (((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) *
              (pinM K K' ν β M ω ((η : ℂ) * I) (burnOp K K' ν β h) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ *
                  pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (burnOp K K' ν β h)))) • FaY0 K K' ν β M =
          (Uobs K K' ν β M ((η : ℂ) * I) (burnOp K K' ν β h) +
            ((η : ℂ) * I + (a : ℂ))⁻¹ • PiCenY0 K K' ν β M (burnOp K K' ν β h)) -
            (((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) *
              pinMArt K K' ν β M ω ((η : ℂ) * I) (burnOp K K' ν β h)) • FaY0 K K' ν β M
        rw [sub_add_cancel, hpin_h]
      · apply Prod.ext
        · change ((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) *
              (pinM K K' ν β M ω ((η : ℂ) * I) (burnOp K K' ν β h) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ *
                  pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (burnOp K K' ν β h))) =
            ((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) * pinMArt K K' ν β M ω ((η : ℂ) * I) (burnOp K K' ν β h)
          rw [hpin_h]
        · change (((η : ℂ) * I) * (ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) *
              (pinM K K' ν β M ω ((η : ℂ) * I) (burnOp K K' ν β h) +
                ((η : ℂ) * I + (a : ℂ))⁻¹ *
                  pinY0 K K' ν β M ω (PiCenY0 K K' ν β M (burnOp K K' ν β h))) =
            (((η : ℂ) * I) * (ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) *
              pinMArt K K' ν β M ω ((η : ℂ) * I) (burnOp K K' ν β h)
          rw [hpin_h]
    dsimp only at hburn_full
    dsimp only [a] at hMb_art_eq
    rw [hMb_art_eq] at hburn_full
    refine ⟨hprep_full.1, hburn_full.1, fun t ht => ⟨?_, ?_⟩, fun q => ?_⟩
    · refine (hprep_full.2.1 t ht).trans ?_
      calc C_p_raw * (1 + a) * N ^ 2 * (1 / P)
          = (C_p_raw * KN ^ 2) * (a + 1) ^ (2 * DN + 1) / P := by
            have := h1aN2; dsimp only [N] at this; rw [mul_assoc C_p_raw, this]; ring
        _ ≤ C_pt * (a + 1) ^ (2 * DN + 1) / P :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hP0.le
    · refine (hburn_full.2.1 t ht).trans ?_
      calc C_p_raw * (1 + a) * N ^ 2 * 1
          = (C_p_raw * KN ^ 2) * (a + 1) ^ (2 * DN + 1) := by
            have := h1aN2; dsimp only [N] at this; rw [mul_one, mul_assoc C_p_raw, this]; ring
        _ ≤ C_pt * (a + 1) ^ (2 * DN + 1) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · refine ⟨(hprep_full.2.2 q).1, (hprep_full.2.2 q).2.trans ?_,
        (hburn_full.2.2 q).1, (hburn_full.2.2 q).2.trans ?_⟩
      · calc C_m_raw q * (1 + a) * N ^ 2 * (1 / P) / a ^ q
            = (C_m_raw q * KN ^ 2) * (a + 1) ^ (2 * DN + 1) / (P * a ^ q) := by
              have := h1aN2; dsimp only [N] at this; rw [mul_assoc (C_m_raw q), this]; ring
          _ ≤ C_mom q * (a + 1) ^ (2 * DN + 1) / (P * a ^ q) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
      · calc C_m_raw q * (1 + a) * N ^ 2 * 1 / a ^ q
            = (C_m_raw q * KN ^ 2) * (a + 1) ^ (2 * DN + 1) / a ^ q := by
              have := h1aN2; dsimp only [N] at this; rw [mul_one, mul_assoc (C_m_raw q), this]; ring
          _ ≤ C_mom q * (a + 1) ^ (2 * DN + 1) / a ^ q :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)


/-- **Headline uniform-window `artificialv4_fullkernel_actual_unif` (SEAMS S9)**:
`∃ ε_star > 0` quantified strictly BEFORE `ν` and BEFORE all cuts `M, H, J, Kg, c₁, c₂` and `ω`. -/
theorem artificialv4_fullkernel_actual_unif {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∀ {M H J Kg c₁ c₂ : ℝ} {ω : ℝ → ℝ},
          0 < M → 6 ≤ H → 0 ≤ J → 0 ≤ Kg → 0 < c₁ → c₁ ≤ c₂ →
          Continuous ω → (∀ η, 1 ≤ |η| → ω η = 0) →
          (∫ η, ω η * deriv innerTheta η ≠ 0) →
          ∃ (_ : 1 / 2 ≤ ν) (_ : ν < 1),
          ∃ b c C_pt : ℝ, ∃ C_mom : ℕ → ℝ, ∃ D_N : ℕ, ∃ β₀ : ℝ,
            0 < c ∧ c < b ∧ b < 1 / 1024 ∧ 0 < C_pt ∧ (∀ q, 0 < C_mom q) ∧
            ∀ β ≥ β₀,
              ∃ (_ : 0 < Actual.famA K K' ν β) (_ : 0 < famP K K' ν β),
                let a := Actual.famA K K' ν β
                let P := famP K K' ν β
                2 * a ≤ P ∧
                IsInvFourierCont (fun η => MpinArt K K' ν β M ω ((η : ℂ) * I))
                  (KpinFull K K' ν β M ω) ∧
                (∀ t : ℝ, t ≠ 0 →
                  |t| * Real.exp (b * a * |t|) * ‖KpinFull K K' ν β M ω t‖ ≤
                    C_pt * (a + 1) ^ D_N / P) ∧
                (∀ q : ℕ,
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                    ‖KpinFull K K' ν β M ω t‖) ∧
                  ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                    ‖KpinFull K K' ν β M ω t‖ ≤
                    C_mom q * (a + 1) ^ D_N / (P * a ^ q)) ∧
                ∀ ϖ : ℝ, 2 * a ≤ ϖ → c₁ * P ≤ ϖ → ϖ ≤ c₂ * P →
                  IsInvFourierCont (fun η => MprepArt K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))
                    (KprepFull K K' ν β M H J Kg ω ϖ) ∧
                  IsInvFourierCont (fun η => MburnArt K K' ν β M ω ϖ ((η : ℂ) * I))
                    (KburnFull K K' ν β M ω ϖ) ∧
                  (∀ t : ℝ, t ≠ 0 →
                    |t| * Real.exp (b * a * |t|) * ‖KprepFull K K' ν β M H J Kg ω ϖ t‖ ≤
                      C_pt * (a + 1) ^ D_N / P ∧
                    |t| * Real.exp (b * a * |t|) * ‖KburnFull K K' ν β M ω ϖ t‖ ≤
                      C_pt * (a + 1) ^ D_N) ∧
                  (∀ q : ℕ,
                    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                      ‖KprepFull K K' ν β M H J Kg ω ϖ t‖) ∧
                    ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                      ‖KprepFull K K' ν β M H J Kg ω ϖ t‖ ≤
                      C_mom q * (a + 1) ^ D_N / (P * a ^ q) ∧
                    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                      ‖KburnFull K K' ν β M ω ϖ t‖) ∧
                    ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                      ‖KburnFull K K' ν β M ω ϖ t‖ ≤
                      C_mom q * (a + 1) ^ D_N / a ^ q) :=
  ⟨unifEpsStar hF, unifEpsStar_pos hF,
    fun {_ν} h1 h2 {_M _H _J _Kg _c₁ _c₂} {_ω} hM hH hJ hKg hc₁ hc₁₂ hω hωs hd =>
      artificialv4_fullkernel_actual_at_unifEpsStar hF h1 h2 hM hH hJ hKg hc₁ hc₁₂ hω hωs hd⟩

end ThermoBlowup.Dyn.Final.K
