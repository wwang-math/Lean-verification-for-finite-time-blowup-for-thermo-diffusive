/-
Copyright (c) 2026. All rights reserved.

# The amplitude row numerators with the row pinned
-/
import ThermoBlowup.Wave2_W10

open MeasureTheory Set Filter Topology Metric Real
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Wave2

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **Theorem `ampparamv4:lambda` with the amplitude row pinned**: the statement of `ampparamv4_lambda_family`
together with the eigenrow relation `ψ_amp ∘ 𝓛 = λ_ampψ_amp`, which determines the row `ψ_amp`, and the
location of the two eigenvalues. (Same proof.) -/
theorem amp_numerator_pinned_family (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ C_num : ℝ, ∃ k_num : ℕ, 0 ≤ C_num ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lamS lamA : ℝ)
        (φS φA : (ouDomain ha).prod (ouDomain ha))
        (ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        Pr.E = profE K K' β ν (mZero K K' β ν) ∧
        Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
          (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) φS = (lamS : ℂ) •
          (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
        ‖(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ = 1 ∧
        star (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φS ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
          (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) φA = (lamA : ℂ) •
          (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
        ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0 = 1 ∧
        star (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA ∧
        ψA (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 1 ∧
        (∀ U : (ouDomain ha).prod (ouDomain ha),
          ψA (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) U) =
            (lamA : ℂ) * ψA (U : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
        lamS < 0 ∧ |lamS| ≤ 1 ∧ 0 < lamA ∧
        |lamA| < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) ∧
        lamS = actualLamS K K' ν β ∧ lamA = actualLamA K K' ν N₀ β ∧
        -- Equation `ampparamv4:numerator` for BOTH central columns `φS` and `φA`
        ‖ψA (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φS))‖ ≤
          C_num * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_num * Pr.μ ∧
        ‖ψA (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φA))‖ ≤
          C_num * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_num * Pr.μ ∧
        -- Differentiability, Hellmann–Feynman identity, and equation `ampparamv4:lambdabound`
        DifferentiableAt ℝ (actualLamA K K' ν N₀) β ∧
        ((β * deriv (actualLamA K K' ν N₀) β : ℝ) : ℂ) =
          ψA (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φA)) ∧
        |β * deriv (actualLamA K K' ν N₀) β| ≤
          C_num * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_num * Pr.μ := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_dom, hdom⟩ := ampparamv4_domain_family hF hν1 hν2 hN₀
  obtain ⟨K_h, C_h, C_tv2, _, C_v1, C_nat, _, _, _, _, hCh0, hCtv20, _, hCv10, hCnat0, _, _, _,
    β_var, hvar⟩ := CentralSp.centralspacev4_variation_family hF hν1 hν2 hN₀ (r := 1 / 4)
    (by norm_num) le_rfl (R_end := 2) two_pos (J := 1) zero_le_one (Hexp := 3) (by norm_num)
    (q := 2) (by norm_num)
  obtain ⟨C_R, hCR0, β_re, hreac⟩ :=
    ampparamv4_reaction_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
  obtain ⟨KA, KN, Kp, _, _, hKN0, hKp0, _, hamp_all⟩ := ampadjv4_theorem_family hF hν1 hν2 hN₀
  obtain ⟨β_amp, hamp⟩ := hamp_all (1 / 2) (by norm_num)
  obtain ⟨Kb, k_b, β_burn, hburn⟩ := amp_burning_family hF (N₀ := N₀) hν1 hν2 KA KN
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, hE_cd, hR_cd, _, hFW_pt, hasm⟩ := hasm_all ν hνI
  obtain ⟨β_pk, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ (ρ := 1 / 32) (by norm_num) le_rfl
    (ε := 1 / 2) (by norm_num)
  obtain ⟨β_core, hcore⟩ := core_facts hF
  obtain ⟨A₀, hA₀⟩ := CentralSp.variation_scale_thresholds hν1 hν2 (C₁ := 0) (C₂ := 0) (C₃ := 0)
    le_rfl le_rfl le_rfl
  set C_dr : ℝ := Kp * (C_nat + 6 * 10 ^ 5 * 14400 * C_tv2 + 10 ^ 5 * (27 * C_h)) +
    Kp * (C_tv2 + 2160 * C_tv2 + 27 * C_h + 14400 * C_v1)
  have hCdr0 : 0 ≤ C_dr := by positivity
  set C_num : ℝ := (21 / 10) * C_dr + 9 * KN * max KN 1 + Real.sqrt (max Kb 0) * C_R
  set k_num : ℕ := max 291 ((k_b + 1) / 2 + 26)
  refine ⟨C_num, k_num, by positivity,
    max (max (max β_dom β_var) (max β_re β_amp))
      (max (max β_burn (β_asm + 1)) (max (max β_pk β_core) (Real.exp (max A₀ 800)))), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ_dom, hβ_var⟩, hβ_re, hβ_amp⟩, ⟨hβ_burn, hβ_asm⟩, ⟨hβ_pk, hβ_core⟩, hβ_exp⟩ := hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβ_exp
  have hβ_asm_lt : β_asm < β := by linarith only [hβ_asm]
  -- Unpack all upstream theorems at `β`
  obtain ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψA, hPE, hPμ, hPF, _, _, ha800, _, hDir, HR,
    hlamS_neg, hlamS_le1, _, hφS_eig, hφS_norm, hφS_star, _, hlamA_lt, hφA_eig, hφA0, hφA_star,
    hψA1, hψAP, hxh1, hxh2, hS_tv2, _, hA_tv2, _, hS_tvv, hA_tvv, hS_nat, hA_nat,
    hS_hotu', hA_hotu'⟩ := hvar β hβ_var
  obtain ⟨ha', P', lamA', φ', ψ', wu', wv', _, _, Pd, hD, honlyA', hφ'n, hψ'n, hlamA'b, Hpd,
    _, _, _, _, _, _, _, _, hc_hi, hJu_cold, hwv_cold, hJu_hot, hwv_hot, _, _, hlamA'_pos, hc_pos, _⟩ :=
    hamp β hβ_amp
  obtain ⟨ha_re, Pr_re, _, _, lamS_re, lamA_re, φS_re, φA_re, _, hmemS_re, hmemA_re,
    hPE_re, hPμ_re, hPF_re, _, hlamS_re_neg, hlamS_re_le1, hlamA_re_lt, hφS_re_eig, hφS_re_norm, _,
    hφA_re_eig, hφA_re_0, _, _, _, hnormS_re, hnormA_re⟩ := hreac β hβ_re
  obtain ⟨ha_pk, Pr_pk, R_pk, _, lamS_pk, lamA_pk, hPE_pk, hPμ_pk, hPF_pk, _, _, HR_pk,
    hlamS_pk_ex, _, _, hSs_pk, hks_pk, hdistS_pk, honlyS_pk,
    hlamA_pk_ex, habsA_pk, _, hSa_pk, hka_pk, honlyA_pk, _, _, _, honly2_pk⟩ := hpk β hβ_pk
  obtain ⟨ha_d, Pr_d, δ_d, _, _, _, φ_amp_dom, hδ_d, hPE_d, hPμ_d, hPF_d,
    hOp_d_cd, hOp_d_hd, _, _, _, _, _, _, hactA_cd, hφdom_cd, hφdom_spec⟩ := hdom β hβ_dom
  obtain ⟨-, hla, -, -, -, -, hμpos, -, -⟩ := hcore β hβ_core ν hνI
  obtain ⟨_, _, _, _, hf_pos, _, _, _, hvel, _, _, _, _, hER_eval⟩ := hasm β hβ_asm_lt.le
  have ha_need : max A₀ 800 ≤ (mZero K K' β ν).2.2.2.1 :=
    ((Real.le_log_iff_exp_le hβ_pos).mpr hβ_exp).trans hla
  have hA0_a : A₀ ≤ (mZero K K' β ν).2.2.2.1 := (le_max_left _ _).trans ha_need
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 + 1 := by linarith only [ha800]
  have hμ0 : 0 < Pr.μ := by rw [hPμ]; exact hμpos
  -- Align operators across `Pr, P', Pr_re, Pr_pk, Pr_d`
  have hop_P' : ∀ U : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le P'.Vm P'.Bm (P'.Cm hν0) (P'.Rm hν0) U =
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hD.hPE.trans hPE.symm)
      (fun x => (hD.hPF x).trans (hPF x).symm) (hD.hPμ.trans hPμ.symm) U
  have hop_re : ∀ U : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le Pr_re.Vm Pr_re.Bm (Pr_re.Cm hν0) (Pr_re.Rm hν0) U =
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hPE_re.trans hPE.symm)
      (fun x => (hPF_re x).trans (hPF x).symm) (hPμ_re.trans hPμ.symm) U
  have hop_pk : ∀ U : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) U =
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hPE_pk.trans hPE.symm)
      (fun x => (hPF_pk x).trans (hPF x).symm) (hPμ_pk.trans hPμ.symm) U
  have hop_d : ∀ U : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0) U =
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hPE_d.trans hPE.symm)
      (fun x => (hPF_d x).trans (hPF x).symm) (hPμ_d.trans hPμ.symm) U
  -- Align `(lamA', φ', ψ') = (lamA, φA, ψA)` via `CentralSp.amp_row_align`
  set ra : ℝ := 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)
  have hra0 : 0 < ra := lt_of_le_of_lt (abs_nonneg _) hlamA_lt
  have hSa : sphere (0 : ℂ) ra ⊆ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := by
    intro z hz U hU
    exact hSa_pk hz U (by change coupledOp ha hν1 hν2.le Pr_pk.Vm _ _ _ U = _; rw [hop_pk]; exact hU)
  obtain ⟨hlamA'_eq, hφ'_eq, hψ'_eq⟩ :=
    CentralSp.amp_row_align ha hν1 hν2.le HR hra0 hSa hφA_eig hφA0 hlamA_lt hψAP
      (fun w z hne heig hz => honlyA' w z hne (by rw [hop_P']; exact heig) hz)
      (by rw [← hop_P']; exact hD.hφe) hD.hφ0 hD.hψ1
      (fun U => by rw [← hop_P']; exact hD.hψe U)
  -- Align `lamS = actualLamS`, `lamA = actualLamA`, `φA_re = φA`, and `φS = t • φS_re` (`‖t‖ = 1`)
  have hφS_ne : (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφS_norm; exact zero_ne_one hφS_norm
  have hφS_re_ne : (φS_re : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφS_re_norm; exact zero_ne_one hφS_re_norm
  have hφA_ne : (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 := by
    intro h0; have := hφA0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha le_rfl] at this; exact zero_ne_one this
  have hφA_re_ne : (φA_re : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 := by
    intro h0; have := hφA_re_0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha le_rfl] at this; exact zero_ne_one this
  have hlamA_eq_pk : lamA = lamA_pk :=
    Complex.ofReal_injective (honlyA_pk φA (lamA : ℂ) hφA_ne (by rw [hop_pk]; exact hφA_eig)
      (by rwa [Complex.norm_real, Real.norm_eq_abs]))
  have hlamA_re_eq_pk : lamA_re = lamA_pk :=
    Complex.ofReal_injective (honlyA_pk φA_re (lamA_re : ℂ) hφA_re_ne
      (by rw [hop_pk, ← hop_re]; exact hφA_re_eig)
      (by rwa [Complex.norm_real, Real.norm_eq_abs]))
  have hlamA_pos : 0 < lamA := by linarith only [hlamA'_eq, hlamA'_pos]
  have hlamS_eq_pk : lamS = lamS_pk := by
    have hlt : ‖(lamS : ℂ)‖ < 1 / 32 * (mZero K K' β ν).2.2.2.1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS_le1, ha800]
    rcases honly2_pk φS (lamS : ℂ) hφS_ne (by rw [hop_pk]; exact hφS_eig) hlt with h | h
    · exact Complex.ofReal_injective h
    · exfalso; have := Complex.ofReal_injective h; linarith only [this, hlamS_neg, hlamA_eq_pk, hlamA_pos]
  have hlamS_re_eq_pk : lamS_re = lamS_pk := by
    have hlt : ‖(lamS_re : ℂ)‖ < 1 / 32 * (mZero K K' β ν).2.2.2.1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS_re_le1, ha800]
    rcases honly2_pk φS_re (lamS_re : ℂ) hφS_re_ne (by rw [hop_pk, ← hop_re]; exact hφS_re_eig) hlt with h | h
    · exact Complex.ofReal_injective h
    · exfalso; have := Complex.ofReal_injective h; linarith only [this, hlamS_re_neg, hlamA_eq_pk, hlamA_pos]
  have hactS : lamS = actualLamS K K' ν β :=
    ((actualLamS_eq hν1 hν2.le hPE_pk hPμ_pk hPF_pk hlamS_pk_ex hdistS_pk honlyS_pk).trans
      hlamS_eq_pk.symm).symm
  have hactA : lamA = actualLamA K K' ν N₀ β :=
    ((actualLamA_eq hν1 hν2.le hPE_pk hPμ_pk hPF_pk hlamA_pk_ex habsA_pk honlyA_pk).trans
      hlamA_eq_pk.symm).symm
  -- Rank-1 alignment of `φA_re = φA` and `φS = t • φS_re` (`‖t‖ = 1`) via helper lemmas
  have hφA_re_eq : (φA_re : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA :=
    ampparamv4_ampCol_unique ha_pk hν1 hν2 HR_pk hra0 hSa_pk hka_pk
      (by rw [hop_pk, ← hop_re]; exact hφA_re_eig) (by rw [hop_pk]; exact hφA_eig)
      hφA_re_0 hφA0 hlamA_re_lt hlamA_lt
  have hφS_scale : ∃ t : ℂ, ‖t‖ = 1 ∧
      (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = t • φS_re.1 :=
    ampparamv4_weakCol_scale ha_pk hν1 hν2 HR_pk (lt_of_le_of_lt dist_nonneg hdistS_pk)
      hSs_pk hks_pk (by rw [hop_pk]; exact hφS_eig) (by rw [hop_pk, ← hop_re]; exact hφS_re_eig)
      hφS_norm hφS_re_norm (by rw [hlamS_eq_pk]; exact hdistS_pk)
      (by rw [hlamS_re_eq_pk]; exact hdistS_pk)
  -- Part A: Dilation pairing bound for `ψA` on `φS` and `φA` via `CentralSp.amp_drift_pairing_at`!
  have hrep_ψA : ∀ g, ψA g = inner ℂ (wu' : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) g.1 +
      inner ℂ (wv' : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) g.2 := fun g => by
    rw [← hψ'_eq]; exact hD.hrep g
  obtain ⟨hPs_xc_a, _, _, _, hPs_mu⟩ := hA₀ _ hA0_a Ps hDir.hPa.1 hDir.hPa.2
  obtain ⟨hPd_xc_a', _, _, _, _⟩ := hA₀ _ hA0_a Pd Hpd.hPa.1 Hpd.hPa.2
  have hPd_big : 160801 ≤ Pd := P_large Hpd.ha Hpd.hPa.1
  have hPd_xc_a : (mZero K K' β ν).2.2.2.1 * (200 * log Pd + 4) ≤ Pd :=
    hPd_xc_a'.trans (by nlinarith only [hν2, hPd_big])
  have hp130 : ((mZero K K' β ν).2.2.2.1 + 1) ^ 130 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 :=
    pow_le_pow_right₀ ha1 (by norm_num)
  have hJu_cold' : ∀ x ∈ Icc 0 (stripX Pd (-(100 * log Pd))),
      gw (mZero K K' β ν).2.2.2.1 x *
        |(ouRep ha (wu' : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re -
          (ouRep ha (wu' : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re *
            (asmF K K' β ν (mZero K K' β ν) x / asmF K K' β ν (mZero K K' β ν) 0) /
            hRat (mZero K K' β ν).2.2.2.1 ν x| ≤
        Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 * Pr.μ := fun x hx => by
    rw [hPμ]
    exact (hJu_cold x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp130 hKp0) hμpos.le)
  have h3cube : (3 : ℝ) ^ ((2 : ℝ) + 1) = 27 := by
    rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hPdrS := CentralSp.amp_drift_pairing_at
    (N_c := Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 65)
    (N_J := Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260)
    (N_tv := C_tv2 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28)
    (N_nat := C_nat * ((mZero K K' β ν).2.2.2.1 + 1) ^ 35)
    (N_hot := 27 * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22)
    (N_v := C_v1 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 29)
    ha ha800 hν1 hν2 hDir Hpd.hm1.2 hPd_big hPd_xc_a hPs_xc_a hPs_mu hμ0
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (xi_minus_facts hDir).1 (xi_minus_le_one hDir).1
    (xi_minus_facts Hpd).1 (xi_minus_le_one Hpd).1 hxh1 hxh2
    ψA wu' wv' hrep_ψA hD.hwu hD.hwv rfl ⟨hc_pos.le, hc_hi⟩
    hJu_cold' (fun x hx => by rw [hPμ]; exact hJu_hot x hx)
    (fun x hx => by rw [hPμ]; exact hwv_cold x hx)
    (fun x hx => by rw [hPμ]; exact hwv_hot x hx)
    φS hS_nat hS_tv2
    ⟨hS_hotu'.1, by rw [← h3cube]; exact hS_hotu'.2⟩ hS_tvv
  have hPdrA := CentralSp.amp_drift_pairing_at
    (N_c := Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 65)
    (N_J := Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260)
    (N_tv := C_tv2 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28)
    (N_nat := C_nat * ((mZero K K' β ν).2.2.2.1 + 1) ^ 35)
    (N_hot := 27 * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22)
    (N_v := C_v1 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 29)
    ha ha800 hν1 hν2 hDir Hpd.hm1.2 hPd_big hPd_xc_a hPs_xc_a hPs_mu hμ0
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (xi_minus_facts hDir).1 (xi_minus_le_one hDir).1
    (xi_minus_facts Hpd).1 (xi_minus_le_one Hpd).1 hxh1 hxh2
    ψA wu' wv' hrep_ψA hD.hwu hD.hwv rfl ⟨hc_pos.le, hc_hi⟩
    hJu_cold' (fun x hx => by rw [hPμ]; exact hJu_hot x hx)
    (fun x hx => by rw [hPμ]; exact hwv_cold x hx)
    (fun x hx => by rw [hPμ]; exact hwv_hot x hx)
    φA hA_nat hA_tv2
    ⟨hA_hotu'.1, by rw [← h3cube]; exact hA_hotu'.2⟩ hA_tvv
  -- Collapse the `amp_drift_pairing_at` polynomial bound to `C_dr * (a + 1)^291`
  have hBdr_le := amp_drift_poly_collapse ha hKp0 hCnat0 hCtv20 hCh0 hCv10
  have hdrS_bd : ‖ψA (dom0Dil ha (dom0OfDom ha φS))‖ ≤
      C_dr * ((mZero K K' β ν).2.2.2.1 + 1) ^ 291 * Pr.μ :=
    hPdrS.2.2.2.trans (mul_le_mul_of_nonneg_right hBdr_le hμ0.le)
  have hdrA_bd : ‖ψA (dom0Dil ha (dom0OfDom ha φA))‖ ≤
      C_dr * ((mZero K K' β ν).2.2.2.1 + 1) ^ 291 * Pr.μ :=
    hPdrA.2.2.2.trans (mul_le_mul_of_nonneg_right hBdr_le hμ0.le)
  -- Part B: Burning-row bound from `ActualB29.amp_burning_family`
  obtain ⟨hint_burn, hbd_burn⟩ := hburn β hβ_burn ha' P' lamA' φ' ψ' wu' wv' hD hψ'n hlamA'b
  have hnum_of : ∀ (φ : (ouDomain ha).prod (ouDomain ha))
      (Bφ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)),
      ‖(φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
        max KN 1 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 →
      ‖ψA (dom0Dil ha (dom0OfDom ha φ))‖ ≤ C_dr * ((mZero K K' β ν).2.2.2.1 + 1) ^ 291 * Pr.μ →
      (Bφ : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1]
        reactionDerivFactor K K' ν β
          (ouRep ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1)
          (ouRep ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2) →
      ‖Bφ‖ ≤ C_R * ((mZero K K' β ν).2.2.2.1 + 1) ^ 26 →
      ‖ψA (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φ))‖ ≤
        C_num * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_num * Pr.μ :=
    fun φ Bφ hφn hdrB hBφ_ae hBn =>
      ampparamv4_lambda_num_at ha hν0 hμ0.le hKN0 (by positivity) hCR0 hβ_asm_lt hE_cd hR_cd
        (fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).1)
        (fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).2)
        hf_pos (fun ξ hξ => ((hFW_pt ξ hξ).2.contDiffAt
          (Filter.mem_of_superset (Ioi_mem_nhds hβ_asm_lt) Ioi_subset_Ici_self)).differentiableAt one_ne_zero)
        (abs_le.mpr ⟨by linarith only [hvel.1], hvel.2.1⟩)
        (by rw [hPμ]; exact hvel.2.2.1)
        (fun x hx => by rw [hD.hPE]; unfold profE ProfileC1.refE ProfileC1.refW; rw [max_eq_left hx.le])
        hD.hwu hD.hwv hrep_ψA (by rw [← hψ'_eq]; exact hψ'n) hint_burn
        (by rw [hPμ]; exact hbd_burn) φ Bφ hφn hdrB hBφ_ae hBn
  -- Apply `hnum_of` to `φS` and `φA`!
  obtain ⟨tS, hntS, hφS_eq_t⟩ := hφS_scale
  have hBφS_ae : ((tS • hmemS_re.toLp _ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1]
      reactionDerivFactor K K' ν β
        (ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1)
        (ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2) := by
    filter_upwards [Lp.coeFn_smul tS (hmemS_re.toLp _), hmemS_re.coeFn_toLp,
      ae_ouMeasure_of_pos (b := (mZero K K' β ν).2.2.2.1) fun x hx => hx] with x hsm hlp hpos
    rw [hsm, Pi.smul_apply, hlp, smul_eq_mul]
    have h1 : ouRep ha φS.1.1 x = tS * ouRep ha φS_re.1.1 x := by
      have hfm := mem_formDomain_of_ouDomain ha ⟨φS_re.1.1, (Submodule.mem_prod.mp φS_re.2).1⟩
      rw [hφS_eq_t, Prod.smul_fst, ouRep_smul_of_mem ha tS hfm (smul_mem_formDomain ha tS hfm) hpos.le]
    have h2 : ouRep ha φS.1.2 x = tS * ouRep ha φS_re.1.2 x := by
      have hfm := mem_formDomain_of_ouDomain ha ⟨φS_re.1.2, (Submodule.mem_prod.mp φS_re.2).2⟩
      rw [hφS_eq_t, Prod.smul_snd, ouRep_smul_of_mem ha tS hfm (smul_mem_formDomain ha tS hfm) hpos.le]
    unfold reactionDerivFactor; rw [h1, h2]; ring
  have hBφA_ae : ((hmemA_re.toLp _ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1]
      reactionDerivFactor K K' ν β
        (ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1)
        (ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2) := by
    simpa only [hφA_re_eq] using hmemA_re.coeFn_toLp
  have hφS_nle : ‖(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
      max KN 1 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 := by
    rw [hφS_norm]
    exact one_le_mul_of_one_le_of_one_le (le_max_right KN 1) (one_le_pow₀ ha1)
  have hφA_nle : ‖(φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
      max KN 1 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 := by
    rw [← hφ'_eq]
    exact hφ'n.trans (mul_le_mul_of_nonneg_right (le_max_left KN 1) (sq_nonneg _))
  have hnumS := hnum_of φS (tS • hmemS_re.toLp _) hφS_nle hdrS_bd hBφS_ae
    (by rw [norm_smul, hntS, one_mul]; exact hnormS_re)
  have hnumA := hnum_of φA (hmemA_re.toLp _) hφA_nle hdrA_bd hBφA_ae hnormA_re
  -- Part C: Hellmann–Feynman differentiation of `L_dom t (φ_amp_dom t) = actualLamA t • dom0Incl (φ_amp_dom t)` at `t = β`!
  have hβ_mem : β ∈ ball β δ_d := Metric.mem_ball_self hδ_d
  have hnhds_d : ball β δ_d ∈ 𝓝 β := isOpen_ball.mem_nhds hβ_mem
  have hd_lamA : HasDerivAt (actualLamA K K' ν N₀) (deriv (actualLamA K K' ν N₀) β) β :=
    ((hactA_cd.contDiffAt hnhds_d).differentiableAt one_ne_zero).hasDerivAt
  have hd_φ : HasDerivAt φ_amp_dom (deriv φ_amp_dom β) β :=
    ((hφdom_cd.contDiffAt hnhds_d).differentiableAt one_ne_zero).hasDerivAt
  have hd_L : HasDerivAt (physOpDom K K' β ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0))
      (physOpDomDeriv K K' ν ha_d β) β := hOp_d_hd β hβ_mem
  have hd_lhs : HasDerivAt (fun t => physOpDom K K' β ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm
      (Pr_d.Cm hν0) (Pr_d.Rm hν0) t (φ_amp_dom t))
      (physOpDomDeriv K K' ν ha_d β (φ_amp_dom β) +
        physOpDom K K' β ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0) β
          (deriv φ_amp_dom β)) β :=
    hasDerivAt_clm_apply_clm hd_L hd_φ
  have hd_rhs : HasDerivAt (fun t => (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha_d (φ_amp_dom t))
      (((deriv (actualLamA K K' ν N₀) β : ℝ) : ℂ) • dom0Incl ha_d (φ_amp_dom β) +
        (actualLamA K K' ν N₀ β : ℂ) • dom0Incl ha_d (deriv φ_amp_dom β)) β := by
    have hd1 : HasDerivAt (fun t => (actualLamA K K' ν N₀ t : ℂ))
        ((deriv (actualLamA K K' ν N₀) β : ℝ) : ℂ) β :=
      hd_lamA.ofReal_comp
    have hd2 : HasDerivAt (fun t => dom0Incl ha_d (φ_amp_dom t)) (dom0Incl ha_d (deriv φ_amp_dom β)) β :=
      hasDerivAt_clm_map (dom0Incl ha_d) hd_φ
    exact (hd1.smul hd2).congr_deriv (add_comm _ _)
  have hev_eq : (fun t => physOpDom K K' β ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0)
      t (φ_amp_dom t)) =ᶠ[𝓝 β]
      (fun t => (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha_d (φ_amp_dom t)) := by
    filter_upwards [hnhds_d] with t ht; exact (hφdom_spec t ht).1
  have hderiv_eq : physOpDomDeriv K K' ν ha_d β (φ_amp_dom β) +
      physOpDom K K' β ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0) β
        (deriv φ_amp_dom β) =
      ((deriv (actualLamA K K' ν N₀) β : ℝ) : ℂ) • dom0Incl ha_d (φ_amp_dom β) +
        (actualLamA K K' ν N₀ β : ℂ) • dom0Incl ha_d (deriv φ_amp_dom β) :=
    (hd_lhs.congr_of_eventuallyEq hev_eq.symm).unique hd_rhs
  have hφdom_at_β : φ_amp_dom β = dom0OfDom ha_d φA := by
    obtain ⟨hrep1, hrep2⟩ := (hφdom_spec β hβ_mem).2.2 ha' P' lamA' φ' ψ' wu' wv' hD
      (by rw [hlamA'_eq]; exact hlamA_lt)
    apply dom0Incl_injective ha_d
    rw [dom0Incl_dom0OfDom, ← hφ'_eq]
    refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
    · filter_upwards [(ouRep_spec ha_d (mem_formDomain_of_ouDomain ha_d
          ⟨(dom0Incl ha_d (φ_amp_dom β)).1, (Submodule.mem_prod.mp (dom0ToDom ha_d (φ_amp_dom β)).2).1⟩)).2.1,
        (ouRep_spec ha' (mem_formDomain_of_ouDomain ha' ⟨φ'.1.1, (Submodule.mem_prod.mp φ'.2).1⟩)).2.1,
        ae_ouMeasure_of_pos (b := (mZero K K' β ν).2.2.2.1) fun x hx => hx] with x h1 h2 hpos
      rw [h1, h2, hrep1 x hpos.le]
    · filter_upwards [(ouRep_spec ha_d (mem_formDomain_of_ouDomain ha_d
          ⟨(dom0Incl ha_d (φ_amp_dom β)).2, (Submodule.mem_prod.mp (dom0ToDom ha_d (φ_amp_dom β)).2).2⟩)).2.1,
        (ouRep_spec ha' (mem_formDomain_of_ouDomain ha' ⟨φ'.1.2, (Submodule.mem_prod.mp φ'.2).2⟩)).2.1,
        ae_ouMeasure_of_pos (b := (mZero K K' β ν).2.2.2.1) fun x hx => hx] with x h1 h2 hpos
      rw [h1, h2, hrep2 x hpos.le]
  have hψA_L0 : ∀ w : dom0Submodule ha_d,
      ψA (physOpDom K K' β ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0) β w) =
        (lamA : ℂ) * ψA (dom0Incl ha_d w) := fun w => by
    rw [physOpDom_apply_eq_driftFamily]
    have hdrift0 : driftFamily ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0)
        (ProfileC1.refA K K' ν) (physMultPert K K' ν β ha_d) β (dom0ToDom ha_d w) =
        coupledOp ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0) (dom0ToDom ha_d w) := by
      simp [driftFamily, ProfileC1.refA, physMultPert_self]; rfl
    rw [hdrift0, hop_d, ← hop_P', ← hψ'_eq, ← hlamA'_eq]
    exact hD.hψe (dom0ToDom ha_d w)
  have hHF_raw : ((deriv (actualLamA K K' ν N₀) β : ℝ) : ℂ) =
      ψA (physOpDomDeriv K K' ν ha β (dom0OfDom ha φA)) := by
    have h1 := congrArg ψA hderiv_eq
    rw [map_add, map_add, map_smul, map_smul, hψA_L0, hφdom_at_β, dom0Incl_dom0OfDom, hψA1,
      ← hactA, smul_eq_mul, smul_eq_mul, mul_one] at h1
    linear_combination -h1
  have hHF : ((β * deriv (actualLamA K K' ν N₀) β : ℝ) : ℂ) =
      ψA (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φA)) := by
    rw [ψA.map_smul_of_tower, ← hHF_raw, Complex.real_smul, Complex.ofReal_mul]
  have hlam_bd : |β * deriv (actualLamA K K' ν N₀) β| ≤
      C_num * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_num * Pr.μ := by
    have h1 := congrArg norm hHF
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    rw [h1]; exact hnumA
  exact ⟨ha, Pr, lamS, lamA, φS, φA, ψA, hPE, hPμ, hPF, hφS_eig, hφS_norm, hφS_star,
    hφA_eig, hφA0, hφA_star, hψA1,
    (fun U => by rw [← hop_P' U, ← hψ'_eq, ← hlamA'_eq]; exact hD.hψe U),
    hlamS_neg, hlamS_le1, hlamA_pos, hlamA_lt,
    hactS, hactA, hnumS, hnumA, hd_lamA.differentiableAt, hHF, hlam_bd⟩

end ThermoBlowup.Wave2
