/-
Copyright (c) 2026. All rights reserved.

# Track R (Item 0, Part 1b): Canonical Static Headline Theorems (`ampparamv4:lambda`, `geompairv4:theorem`)

Re-exports `ThermoBlowup.Canon2a` (`rowDensityU`, `rowDensityV`, `canon_central_static_family`,
`actualLamA_and_rieszAN0_eq_family`, `centralspacev4_dilationnorm_canon`,
`centralspacev4_ampdrift_canon`) and provides the remaining two static headline theorems:
* `ampparamv4_lambda_canon` (`ampparamv4:lambda`, paper line 15119, both displays)
* `geompairv4_theorem_canon` (`geompairv4:theorem`, paper line 16914)
-/
import ThermoBlowup.Canon2a

open MeasureTheory Set Filter Topology Metric Complex ThermoBlowup.Wave2
open scoped Real ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Canon

section StaticHeadlines

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 1200000 in
/-- **Theorem `ampparamv4:lambda`** (`paper.txt` lines 15119–15155, both displays
`ampparamv4:numerator` and `ampparamv4:lambdabound`) for the named canonical objects `Canon.lamA`,
`Canon.phiS`, `Canon.phiA`, `Canon.psiA`, `Canon.LdomDeriv`:
for every fixed `ν ∈ [1/2, 1)`, there exist `C_num ≥ 0`, `k_num : ℕ`, and `β_min` such that for
all `β ≥ β_min`:
1. `|ψ_amp (β ∂_β 𝓛 φ_s)| ≤ C_num (a + 1)^k_num μ` and
   `|ψ_amp (β ∂_β 𝓛 φ_amp)| ≤ C_num (a + 1)^k_num μ` (`ampparamv4:numerator`);
2. `Canon.lamA K K' ν` is differentiable at `β` with exact Hellmann–Feynman formula
   `β ∂_β λ_amp = ψ_amp (β ∂_β 𝓛 φ_amp)` and sharp bound `|β ∂_β λ_amp| ≤ C_num (a + 1)^k_num μ`
   (`ampparamv4:lambdabound`). -/
theorem ampparamv4_lambda_canon (hF : ColdFamily K K') {ν : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ (C_num : ℝ) (k_num : ℕ) (β_min : ℝ), 0 ≤ C_num ∧ ∀ β ≥ β_min,
      0 < Canon.a K K' ν β ∧
      DifferentiableAt ℝ (Canon.lamA K K' ν) β ∧
      |β * deriv (Canon.lamA K K' ν) β| ≤
        C_num * (Canon.a K K' ν β + 1) ^ k_num * Canon.mu K K' ν β ∧
      ∀ (ha : 0 < Canon.a K K' ν β),
        let a := Canon.a K K' ν β
        let φS := Canon.phiS K K' ν β hν1 hν2.le ha
        let φA := Canon.phiA K K' ν β hν1 hν2.le ha
        let ψA := Canon.psiA K K' ν β hν1 hν2.le ha
        ‖ψA (β • Canon.LdomDeriv K K' ν β ha β (dom0OfDom ha φS))‖ ≤
          C_num * (a + 1) ^ k_num * Canon.mu K K' ν β ∧
        ‖ψA (β • Canon.LdomDeriv K K' ν β ha β (dom0OfDom ha φA))‖ ≤
          C_num * (a + 1) ^ k_num * Canon.mu K K' ν β ∧
        ((β * deriv (Canon.lamA K K' ν) β : ℝ) : ℂ) =
          ψA (β • Canon.LdomDeriv K K' ν β ha β (dom0OfDom ha φA)) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨C_drift, β_dr, hCdr0, hdr⟩ := centralspacev4_ampdrift_canon hF hν1 hν2
  obtain ⟨C_R, hCR0, β_re, hreac⟩ :=
    ampparamv4_reaction_family hF hν1 hν2 (le_refl pocketN0) (r := 1 / 4) (by norm_num) le_rfl
  obtain ⟨KA, KN, Kp, _, _, hKN0, hKp0, _, hamp_all⟩ :=
    ampadjv4_theorem_family hF hν1 hν2 (le_refl pocketN0)
  obtain ⟨β_amp, hamp⟩ := hamp_all (1 / 2) (by norm_num)
  obtain ⟨Kb, k_b, β_burn, hburn⟩ := amp_burning_family hF (N₀ := pocketN0) hν1 hν2 KA KN
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, hE_cd, hR_cd, _, hFW_pt, hasm⟩ := hasm_all ν hνI
  obtain ⟨β_dom, hdom⟩ := ampparamv4_domain_family hF hν1 hν2 (le_refl pocketN0)
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := canon_central_static_family hF hν1 hν2
  set C_num : ℝ := (21 / 10) * C_drift + 9 * KN * max KN 1 + Real.sqrt (max Kb 0) * C_R
  set k_num : ℕ := max 291 ((k_b + 1) / 2 + 26)
  refine ⟨C_num, k_num,
    max (max (max β_dr β_re) (max β_amp β_burn)) (max (max (β_asm + 1) β_dom) β_st),
    by positivity, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ_dr, hβ_re⟩, hβ_amp, hβ_burn⟩, ⟨hβ_asm, hβ_dom⟩, hβ_st⟩ := hβ
  have hβ_asm_lt : β_asm < β := by linarith only [hβ_asm]
  obtain ⟨ha0, hstβ⟩ := hst β hβ_st
  -- Prove the bounds for an arbitrary `ha : 0 < Canon.a K K' ν β` (proof-irrelevant!)
  have hmain : ∀ (ha : 0 < Canon.a K K' ν β),
      DifferentiableAt ℝ (Canon.lamA K K' ν) β ∧
      ‖Canon.psiA K K' ν β hν1 hν2.le ha
        (β • Canon.LdomDeriv K K' ν β ha β (dom0OfDom ha (Canon.phiS K K' ν β hν1 hν2.le ha)))‖ ≤
        C_num * (Canon.a K K' ν β + 1) ^ k_num * Canon.mu K K' ν β ∧
      ‖Canon.psiA K K' ν β hν1 hν2.le ha
        (β • Canon.LdomDeriv K K' ν β ha β (dom0OfDom ha (Canon.phiA K K' ν β hν1 hν2.le ha)))‖ ≤
        C_num * (Canon.a K K' ν β + 1) ^ k_num * Canon.mu K K' ν β ∧
      ((β * deriv (Canon.lamA K K' ν) β : ℝ) : ℂ) =
        Canon.psiA K K' ν β hν1 hν2.le ha
          (β • Canon.LdomDeriv K K' ν β ha β (dom0OfDom ha (Canon.phiA K K' ν β hν1 hν2.le ha))) := by
    intro ha
    obtain ⟨ha800, hc, _, _, hμ0, _, _, _, _, _,
      _, _, _, _, _,
      hSs, hdistS, hks, _, hSa, habsA, hka, honlyA, _, honly2,
      hφS_eig, hφS_hilb, hφS_star, _, _, _,
      hφA_eig, hφA0, _,
      _, _, _, hψA_1, _, _, _, hψA_eig, _, _, _⟩ := hstβ ha
    have ha1 : 1 ≤ Canon.a K K' ν β + 1 := by linarith only [ha800]
    obtain ⟨_, hdrβ⟩ := hdr β hβ_dr
    obtain ⟨_, _, _, _, _, _, hdr_sum⟩ := hdrβ ha
    obtain ⟨_, P', lamA', φ'_raw, ψ'_raw, wu'_raw, wv'_raw, _, _, _, hD_raw, honlyA'_raw, hφ'n_raw, hψ'n_raw, hlamA'b_raw, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hamp β hβ_amp
    obtain ⟨_, Pr_re, _, _, lamS_re, lamA_re, φS_re_raw, φA_re_raw, _, hmemS_re_raw, hmemA_re_raw,
      hPE_re, hPμ_re, hPF_re, _, hlamS_re_neg, hlamS_re_le1, hlamA_re_lt_raw, hφS_re_eig_raw, hφS_re_norm_raw,
      hφS_re_star_raw, hφA_re_eig_raw, hφA_re_0_raw, _, _, _, hnormS_re_raw, hnormA_re_raw⟩ := hreac β hβ_re
    let φ' : (ouDomain ha).prod (ouDomain ha) := φ'_raw
    let ψ' : H2 (Canon.a K K' ν β) →L[ℂ] ℂ := ψ'_raw
    let wu' : ouDomain ha := wu'_raw
    let wv' : ouDomain ha := wv'_raw
    have hD : AmpRowData K K' ν pocketN0 β hν1 hν2 ha P' lamA' φ' ψ' wu' wv' := hD_raw
    have honlyA' : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (z : ℂ), (w : H2 (Canon.a K K' ν β)) ≠ 0 →
        coupledOp ha hν1 hν2.le P'.Vm P'.Bm (P'.Cm hν0) (P'.Rm hν0) w = z • (w : H2 (Canon.a K K' ν β)) →
        ‖z‖ < 2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2) → z = (lamA' : ℂ) := honlyA'_raw
    have hφ'n : ‖(φ' : H2 (Canon.a K K' ν β))‖ ≤ KN * (Canon.a K K' ν β + 1) ^ 2 := hφ'n_raw
    have hψ'n : ‖ψ'‖ ≤ KN * (Canon.a K K' ν β + 1) ^ 19 := hψ'n_raw
    have hlamA'b : |lamA'| ≤ KA * (Canon.a K K' ν β + 1) ^ 21 * Canon.mu K K' ν β := hlamA'b_raw
    let φS_re : (ouDomain ha).prod (ouDomain ha) := φS_re_raw
    let φA_re : (ouDomain ha).prod (ouDomain ha) := φA_re_raw
    have hlamA_re_lt : |lamA_re| < 2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2) := hlamA_re_lt_raw
    have hφS_re_eig : coupledOp ha hν1 hν2.le Pr_re.Vm Pr_re.Bm (Pr_re.Cm hν0) (Pr_re.Rm hν0) φS_re =
        (lamS_re : ℂ) • (φS_re : H2 (Canon.a K K' ν β)) := hφS_re_eig_raw
    have hφS_re_norm : ‖(φS_re : H2 (Canon.a K K' ν β))‖ = 1 := hφS_re_norm_raw
    have hφS_re_star : star (φS_re : H2 (Canon.a K K' ν β)) = (φS_re : H2 (Canon.a K K' ν β)) := hφS_re_star_raw
    have hφA_re_eig : coupledOp ha hν1 hν2.le Pr_re.Vm Pr_re.Bm (Pr_re.Cm hν0) (Pr_re.Rm hν0) φA_re =
        (lamA_re : ℂ) • (φA_re : H2 (Canon.a K K' ν β)) := hφA_re_eig_raw
    have hφA_re_0 : ouRep ha (φA_re : H2 (Canon.a K K' ν β)).1 0 = 1 := hφA_re_0_raw
    have hmemS_re : MemLp (reactionDerivFactor K K' ν β
        (ouRep ha (φS_re : H2 (Canon.a K K' ν β)).1) (ouRep ha (φS_re : H2 (Canon.a K K' ν β)).2))
        2 (ouMeasure (Canon.a K K' ν β)) := hmemS_re_raw
    have hmemA_re : MemLp (reactionDerivFactor K K' ν β
        (ouRep ha (φA_re : H2 (Canon.a K K' ν β)).1) (ouRep ha (φA_re : H2 (Canon.a K K' ν β)).2))
        2 (ouMeasure (Canon.a K K' ν β)) := hmemA_re_raw
    have hnormS_re : ‖hmemS_re.toLp _‖ ≤ C_R * (Canon.a K K' ν β + 1) ^ 26 := hnormS_re_raw
    have hnormA_re : ‖hmemA_re.toLp _‖ ≤ C_R * (Canon.a K K' ν β + 1) ^ 26 := hnormA_re_raw
    obtain ⟨_, Pr_d, δ_d, _, _, _, φ_amp_dom_raw, hδ_d, hPE_d, hPμ_d, hPF_d,
      _, hOp_d_hd_raw, _, _, _, _, _, _, hactA_cd, hφdom_cd_raw, hφdom_spec_raw⟩ := hdom β hβ_dom
    let φ_amp_dom : ℝ → dom0Submodule ha := φ_amp_dom_raw
    have hOp_d_hd : ∀ t ∈ ball β δ_d,
        HasDerivAt (physOpDom K K' β ha hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0))
          (physOpDomDeriv K K' ν ha t) t := hOp_d_hd_raw
    have hφdom_cd : ContDiffOn ℝ 1 φ_amp_dom (ball β δ_d) := hφdom_cd_raw
    have hφdom_spec : ∀ t ∈ ball β δ_d,
        physOpDom K K' β ha hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0) t (φ_amp_dom t) =
          (Canon.lamA K K' ν t : ℂ) • dom0Incl ha (φ_amp_dom t) ∧
        dom0EvalU0 ha (φ_amp_dom t) = 1 :=
      fun t ht => ⟨(hφdom_spec_raw t ht).1, (hφdom_spec_raw t ht).2.1⟩
    obtain ⟨_, _, _, _, hf_pos, _, _, _, hvel, _, _, _, _, _⟩ := hasm β hβ_asm_lt.le
    obtain ⟨hint_burn, hbd_burn⟩ := hburn β hβ_burn ha P' lamA' φ' ψ' wu' wv' hD hψ'n hlamA'b
    -- Align `P'`, `Pr_re`, `Pr_d` with `Canon.L`
    have hL_P' := coupledOp_eq_canonL hν1 hν2.le ha hD.hPE hD.hPμ hD.hPF
    have hL_re := coupledOp_eq_canonL hν1 hν2.le ha hPE_re hPμ_re hPF_re
    have hφ'_0 : ouRep ha (φ' : H2 (Canon.a K K' ν β)).1 0 = 1 := hD.hφ0
    have hψ'_1 : ψ' (φ' : H2 (Canon.a K K' ν β)) = 1 := hD.hψ1
    have hφ'_ne : (φ' : H2 (Canon.a K K' ν β)) ≠ 0 := by
      intro h0; have := hφ'_0
      rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha le_rfl] at this; exact zero_ne_one this
    have hlamA'_eq : lamA' = Canon.lamA K K' ν β := by
      have habs' : |lamA'| < 2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2) := by
        have := honlyA' (Canon.phiA K K' ν β hν1 hν2.le ha) (Canon.lamA K K' ν β : ℂ)
          (by intro h0; have := hφA0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha le_rfl] at this; exact zero_ne_one this)
          (by rw [hL_P']; exact hφA_eig)
          (by rwa [Complex.norm_real, Real.norm_eq_abs])
        rw [← Complex.ofReal_injective this]; exact habsA
      exact Complex.ofReal_injective (honlyA φ' (lamA' : ℂ) hφ'_ne
        (by rw [← hL_P']; exact hD.hφe) (by rwa [Complex.norm_real, Real.norm_eq_abs]))
    have hφ'_eq : Canon.phiA K K' ν β hν1 hν2.le ha = φ' :=
      phiA_eq hν1 hν2 ha hSa hka habsA (by rw [← hlamA'_eq, ← hL_P']; exact hD.hφe) hφ'_0
    -- Identify `Canon.psiA = ψ'`
    have hhra0 : 0 < 2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2) :=
      lt_of_le_of_lt (abs_nonneg _) habsA
    obtain ⟨ψA_r, hψAr_fac, _, _, hψAr_uniq⟩ :=
      rank_one_eigenrow (res_isResolventOn hν1 hν2.le ha) (nonEig_L_isOpen hν1 hν2.le ha)
        (res_differentiableOn hν1 hν2.le ha) (res_isCompact hν1 hν2.le ha)
        hhra0 hSa hka
        (fun u μ hne heig hd => honlyA u μ hne heig (by rwa [dist_zero_right] at hd))
        (by rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs])
        φ' hφ'_ne (by rw [← hlamA'_eq, ← hL_P']; exact hD.hφe)
    have hψ'_eq_r : ψ' = ψA_r := by
      have h := hψAr_uniq ψ' (fun U => by rw [← hlamA'_eq, ← hL_P']; exact hD.hψe U)
      rwa [hψ'_1, one_smul] at h
    have hpsiA_eq : Canon.psiA K K' ν β hν1 hν2.le ha = ψ' := by
      unfold Canon.psiA; rw [hφ'_eq, hψ'_eq_r]; exact rankOneDual_eq hφ'_ne hψAr_fac
    -- Align `φA_re = Canon.phiA` and `Canon.phiS = cS • φS_re` (`|cS| ≤ 1`)
    have hφA_re_ne : (φA_re : H2 (Canon.a K K' ν β)) ≠ 0 := by
      intro h0; have := hφA_re_0
      rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha le_rfl] at this; exact zero_ne_one this
    have hlamA_re_eq : lamA_re = Canon.lamA K K' ν β :=
      Complex.ofReal_injective (honlyA φA_re (lamA_re : ℂ) hφA_re_ne
        (by rw [← hL_re]; exact hφA_re_eig) (by rwa [Complex.norm_real, Real.norm_eq_abs]))
    have hφA_re_eq : Canon.phiA K K' ν β hν1 hν2.le ha = φA_re :=
      phiA_eq hν1 hν2 ha hSa hka habsA (by rw [← hlamA_re_eq, ← hL_re]; exact hφA_re_eig) hφA_re_0
    have hφS_re_ne : (φS_re : H2 (Canon.a K K' ν β)) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hφS_re_norm; exact zero_ne_one hφS_re_norm
    have hlamS_re_eq : lamS_re = Canon.lamS K K' ν β := by
      have hlt : ‖(lamS_re : ℂ)‖ < 1 / 32 * Canon.a K K' ν β := by
        rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS_re_le1, ha800]
      rcases honly2 φS_re (lamS_re : ℂ) hφS_re_ne (by rw [← hL_re]; exact hφS_re_eig) hlt with h | h
      · exact Complex.ofReal_injective h
      · exfalso; have := Complex.ofReal_injective h
        have hposA : 0 < Canon.lamA K K' ν β := (hstβ ha).2.2.2.2.2.2.2.2.2.2.2.2.1
        linarith only [this, hlamS_re_neg, hposA]
    have hrs_pos : 0 < 1 / 4 * ‖pocketZ0 (Canon.a K K' ν β) ν‖ := lt_of_le_of_lt dist_nonneg hdistS
    obtain ⟨s, hs_pm, hφS_sc⟩ := real_eigen_eq_smul_canonUnitEigen hν1 hν2.le ha hrs_pos hSs hks
      hdistS (by rw [← hlamS_re_eq, ← hL_re]; exact hφS_re_eig) hφS_re_star hφS_re_ne
    have hhilb_ge1 : 1 ≤ hilbNorm (φS_re : H2 (Canon.a K K' ν β)) :=
      hφS_re_norm.symm.trans_le (norm_le_hilbNorm (a := Canon.a K K' ν β) (φS_re : H2 (Canon.a K K' ν β)))
    have hhilb_pos : 0 < hilbNorm (φS_re : H2 (Canon.a K K' ν β)) := lt_of_lt_of_le zero_lt_one hhilb_ge1
    set cS : ℝ := (s * hilbNorm (φS_re : H2 (Canon.a K K' ν β)))⁻¹
    have hcS_le1 : ‖(cS : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      simp only [cS, abs_inv, abs_mul]
      have hs1 : |s| = 1 := by rcases hs_pm with rfl | rfl <;> norm_num
      rw [hs1, one_mul, abs_of_pos hhilb_pos]
      exact inv_le_one_of_one_le₀ hhilb_ge1
    have hphiS_eq_sc : (Canon.phiS K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β)) =
        (cS : ℂ) • (φS_re : H2 (Canon.a K K' ν β)) := by
      rw [hφS_sc, smul_smul, ← Complex.ofReal_mul]
      have hne : s * hilbNorm (φS_re : H2 (Canon.a K K' ν β)) ≠ 0 :=
        mul_ne_zero (by rcases hs_pm with rfl | rfl <;> norm_num) hhilb_pos.ne'
      rw [inv_mul_cancel₀ hne, Complex.ofReal_one, one_smul]
      rfl
    -- Apply `ampparamv4_lambda_num_at` to `Canon.phiS` and `Canon.phiA`
    have hnum_of : ∀ (φ : (ouDomain ha).prod (ouDomain ha))
        (Bφ : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β))),
        ‖(φ : H2 (Canon.a K K' ν β))‖ ≤ max KN 1 * (Canon.a K K' ν β + 1) ^ 2 →
        ‖Canon.psiA K K' ν β hν1 hν2.le ha (dom0Dil ha (dom0OfDom ha φ))‖ ≤
          C_drift * (Canon.a K K' ν β + 1) ^ 291 * Canon.mu K K' ν β →
        (Bφ : ℝ → ℂ) =ᵐ[ouMeasure (Canon.a K K' ν β)]
          reactionDerivFactor K K' ν β (ouRep ha (φ : H2 (Canon.a K K' ν β)).1)
            (ouRep ha (φ : H2 (Canon.a K K' ν β)).2) →
        ‖Bφ‖ ≤ C_R * (Canon.a K K' ν β + 1) ^ 26 →
        ‖Canon.psiA K K' ν β hν1 hν2.le ha
          (β • Canon.LdomDeriv K K' ν β ha β (dom0OfDom ha φ))‖ ≤
          C_num * (Canon.a K K' ν β + 1) ^ k_num * Canon.mu K K' ν β := by
      intro φ Bφ hφn hdrB hBφ_ae hBn
      exact ampparamv4_lambda_num_at ha hν0 hμ0.le hKN0 hCdr0 hCR0 hβ_asm_lt hE_cd hR_cd
        (fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).1)
        (fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).2)
        hf_pos
        (fun ξ hξ => ((hFW_pt ξ hξ).2.contDiffAt
          (Filter.mem_of_superset (Ioi_mem_nhds hβ_asm_lt) Ioi_subset_Ici_self)).differentiableAt one_ne_zero)
        (abs_le.mpr ⟨by linarith only [hvel.1], hvel.2.1⟩) hvel.2.2.1
        (fun x hx => by rw [hD.hPE]; unfold profE ProfileC1.refE ProfileC1.refW; rw [max_eq_left hx.le])
        hD.hwu hD.hwv (fun g => by rw [hpsiA_eq]; exact hD.hrep g)
        (by rw [hpsiA_eq]; exact hψ'n) hint_burn hbd_burn φ Bφ hφn hdrB hBφ_ae hBn
    have hdrS_bd : ‖Canon.psiA K K' ν β hν1 hν2.le ha
        (dom0Dil ha (dom0OfDom ha (Canon.phiS K K' ν β hν1 hν2.le ha)))‖ ≤
        C_drift * (Canon.a K K' ν β + 1) ^ 291 * Canon.mu K K' ν β := by
      have h1 : ‖Canon.psiA K K' ν β hν1 hν2.le ha
          (-dom0Dil ha (dom0OfDom ha (Canon.phiS K K' ν β hν1 hν2.le ha)))‖ ≤
          C_drift * (Canon.a K K' ν β + 1) ^ 291 * Canon.mu K K' ν β :=
        (le_add_of_nonneg_right (norm_nonneg _)).trans hdr_sum
      rwa [map_neg, norm_neg] at h1
    have hdrA_bd : ‖Canon.psiA K K' ν β hν1 hν2.le ha
        (dom0Dil ha (dom0OfDom ha (Canon.phiA K K' ν β hν1 hν2.le ha)))‖ ≤
        C_drift * (Canon.a K K' ν β + 1) ^ 291 * Canon.mu K K' ν β := by
      have h1 : ‖Canon.psiA K K' ν β hν1 hν2.le ha
          (-dom0Dil ha (dom0OfDom ha (Canon.phiA K K' ν β hν1 hν2.le ha)))‖ ≤
          C_drift * (Canon.a K K' ν β + 1) ^ 291 * Canon.mu K K' ν β :=
        (le_add_of_nonneg_left (norm_nonneg _)).trans hdr_sum
      rwa [map_neg, norm_neg] at h1
    have hBφS_ae : (((cS : ℂ) • hmemS_re.toLp _ : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β))) : ℝ → ℂ) =ᵐ[ouMeasure (Canon.a K K' ν β)]
        reactionDerivFactor K K' ν β
          (ouRep ha (Canon.phiS K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β)).1)
          (ouRep ha (Canon.phiS K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β)).2) := by
      filter_upwards [Lp.coeFn_smul (cS : ℂ) (hmemS_re.toLp _), hmemS_re.coeFn_toLp,
        ae_ouMeasure_of_pos (b := Canon.a K K' ν β) fun x hx => hx] with x hsm hlp hpos
      rw [hsm, Pi.smul_apply, hlp, smul_eq_mul]
      have h1 : ouRep ha (Canon.phiS K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β)).1 x =
          (cS : ℂ) * ouRep ha (φS_re : H2 (Canon.a K K' ν β)).1 x := by
        have hfm := mem_formDomain_of_ouDomain ha ⟨(φS_re : H2 (Canon.a K K' ν β)).1, (Submodule.mem_prod.mp φS_re.2).1⟩
        rw [hphiS_eq_sc, Prod.smul_fst, ouRep_smul_of_mem ha (cS : ℂ) hfm (smul_mem_formDomain ha _ hfm) hpos.le]
      have h2 : ouRep ha (Canon.phiS K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β)).2 x =
          (cS : ℂ) * ouRep ha (φS_re : H2 (Canon.a K K' ν β)).2 x := by
        have hfm := mem_formDomain_of_ouDomain ha ⟨(φS_re : H2 (Canon.a K K' ν β)).2, (Submodule.mem_prod.mp φS_re.2).2⟩
        rw [hphiS_eq_sc, Prod.smul_snd, ouRep_smul_of_mem ha (cS : ℂ) hfm (smul_mem_formDomain ha _ hfm) hpos.le]
      unfold reactionDerivFactor; rw [h1, h2]; ring
    have hBφA_ae : ((hmemA_re.toLp _ : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β))) : ℝ → ℂ) =ᵐ[ouMeasure (Canon.a K K' ν β)]
        reactionDerivFactor K K' ν β
          (ouRep ha (Canon.phiA K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β)).1)
          (ouRep ha (Canon.phiA K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β)).2) := by
      simpa only [hφA_re_eq] using hmemA_re.coeFn_toLp
    have hφS_nle : ‖(Canon.phiS K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β))‖ ≤
        max KN 1 * (Canon.a K K' ν β + 1) ^ 2 := by
      have h1 : ‖(Canon.phiS K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β))‖ ≤ 1 := by
        calc ‖(Canon.phiS K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β))‖
            ≤ hilbNorm (Canon.phiS K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β)) :=
              norm_le_hilbNorm (a := Canon.a K K' ν β) _
          _ = 1 := by unfold hilbNorm; rw [hφS_hilb, Real.sqrt_one]
      exact h1.trans (one_le_mul_of_one_le_of_one_le (le_max_right KN 1) (one_le_pow₀ ha1))
    have hφA_nle : ‖(Canon.phiA K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β))‖ ≤
        max KN 1 * (Canon.a K K' ν β + 1) ^ 2 := by
      rw [hφ'_eq]
      exact hφ'n.trans (mul_le_mul_of_nonneg_right (le_max_left KN 1) (sq_nonneg _))
    have hnumS := hnum_of (Canon.phiS K K' ν β hν1 hν2.le ha) ((cS : ℂ) • hmemS_re.toLp _)
      hφS_nle hdrS_bd hBφS_ae
      (by rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) hcS_le1).trans hnormS_re)
    have hnumA := hnum_of (Canon.phiA K K' ν β hν1 hν2.le ha) (hmemA_re.toLp _)
      hφA_nle hdrA_bd hBφA_ae hnormA_re
    -- Hellmann–Feynman identity from `hdom`
    have hβ_mem : β ∈ ball β δ_d := Metric.mem_ball_self hδ_d
    have hnhds_d : ball β δ_d ∈ 𝓝 β := isOpen_ball.mem_nhds hβ_mem
    have hdiff_lamA : DifferentiableAt ℝ (Canon.lamA K K' ν) β :=
      (hactA_cd.contDiffAt hnhds_d).differentiableAt one_ne_zero
    have hd_lamA : HasDerivAt (Canon.lamA K K' ν) (deriv (Canon.lamA K K' ν) β) β :=
      hdiff_lamA.hasDerivAt
    have hd_φA : HasDerivAt φ_amp_dom (deriv φ_amp_dom β) β :=
      ((hφdom_cd.contDiffAt hnhds_d).differentiableAt one_ne_zero).hasDerivAt
    have hφA_at : φ_amp_dom β = dom0OfDom ha (Canon.phiA K K' ν β hν1 hν2.le ha) := by
      obtain ⟨hφd_eig, hφd_0⟩ := hφdom_spec β hβ_mem
      have hφ_eig_at : Canon.L K K' ν β hν1 hν2.le ha (dom0ToDom ha (φ_amp_dom β)) =
          (Canon.lamA K K' ν β : ℂ) • (dom0ToDom ha (φ_amp_dom β) : H2 (Canon.a K K' ν β)) := by
        have := hφd_eig
        rw [← Ldom_eq_physOpDom hν1 hν2.le ha hPE_d hPμ_d hPF_d β, Ldom_self] at this
        exact this
      have hφ_0_at : ouRep ha (dom0ToDom ha (φ_amp_dom β) : H2 (Canon.a K K' ν β)).1 0 = 1 := by
        change dom0EvalU0 ha (φ_amp_dom β) = 1
        exact hφd_0
      have hsub := phiA_eq hν1 hν2 ha hSa hka habsA hφ_eig_at hφ_0_at
      rw [hsub, dom0OfDom_dom0ToDom]
    have hL_d_hd : HasDerivAt (Canon.Ldom K K' ν β hν1 hν2.le ha)
        (Canon.LdomDeriv K K' ν β ha β) β := by
      have hcongr : Canon.Ldom K K' ν β hν1 hν2.le ha =
          physOpDom K K' β ha hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0) :=
        funext fun t => Ldom_eq_physOpDom hν1 hν2.le ha hPE_d hPμ_d hPF_d t
      rw [hcongr]; exact hOp_d_hd β hβ_mem
    have hLHS : HasDerivAt (fun t => Canon.Ldom K K' ν β hν1 hν2.le ha t (φ_amp_dom t))
        (Canon.LdomDeriv K K' ν β ha β (φ_amp_dom β) +
          Canon.Ldom K K' ν β hν1 hν2.le ha β (deriv φ_amp_dom β)) β :=
      hasDerivAt_clm_apply_clm hL_d_hd hd_φA
    have hRHS : HasDerivAt (fun t => (Canon.lamA K K' ν t : ℂ) • dom0Incl ha (φ_amp_dom t))
        (((deriv (Canon.lamA K K' ν) β : ℝ) : ℂ) • dom0Incl ha (φ_amp_dom β) +
          (Canon.lamA K K' ν β : ℂ) • dom0Incl ha (deriv φ_amp_dom β)) β := by
      have hd_c : HasDerivAt (fun t => (Canon.lamA K K' ν t : ℂ))
          ((deriv (Canon.lamA K K' ν) β : ℝ) : ℂ) β :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt β hd_lamA
      have hd_i : HasDerivAt (fun t => dom0Incl ha (φ_amp_dom t)) (dom0Incl ha (deriv φ_amp_dom β)) β :=
        ((dom0Incl ha).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β hd_φA
      exact (hd_c.smul hd_i).congr_deriv (add_comm _ _)
    have hev_eig : (fun t => Canon.Ldom K K' ν β hν1 hν2.le ha t (φ_amp_dom t)) =ᶠ[𝓝 β]
        (fun t => (Canon.lamA K K' ν t : ℂ) • dom0Incl ha (φ_amp_dom t)) := by
      filter_upwards [hnhds_d] with t ht
      rw [Ldom_eq_physOpDom hν1 hν2.le ha hPE_d hPμ_d hPF_d t]
      exact (hφdom_spec t ht).1
    have hderiv_eq : Canon.LdomDeriv K K' ν β ha β (φ_amp_dom β) +
        Canon.Ldom K K' ν β hν1 hν2.le ha β (deriv φ_amp_dom β) =
        ((deriv (Canon.lamA K K' ν) β : ℝ) : ℂ) • dom0Incl ha (φ_amp_dom β) +
        (Canon.lamA K K' ν β : ℂ) • dom0Incl ha (deriv φ_amp_dom β) :=
      (hLHS.congr_of_eventuallyEq hev_eig.symm).unique hRHS
    have hψ_app := congrArg (Canon.psiA K K' ν β hν1 hν2.le ha) hderiv_eq
    rw [map_add, map_add, map_smul, map_smul, Ldom_self, hψA_eig, hφA_at, dom0Incl_dom0OfDom,
      hψA_1, smul_eq_mul, mul_one, smul_eq_mul] at hψ_app
    have hhf_base : ((deriv (Canon.lamA K K' ν) β : ℝ) : ℂ) =
        Canon.psiA K K' ν β hν1 hν2.le ha
          (Canon.LdomDeriv K K' ν β ha β (dom0OfDom ha (Canon.phiA K K' ν β hν1 hν2.le ha))) := by
      have hcan : Canon.psiA K K' ν β hν1 hν2.le ha
          (Canon.LdomDeriv K K' ν β ha β (dom0OfDom ha (Canon.phiA K K' ν β hν1 hν2.le ha))) +
          (Canon.lamA K K' ν β : ℂ) * Canon.psiA K K' ν β hν1 hν2.le ha (dom0Incl ha (deriv φ_amp_dom β)) =
          ((deriv (Canon.lamA K K' ν) β : ℝ) : ℂ) +
          (Canon.lamA K K' ν β : ℂ) * Canon.psiA K K' ν β hν1 hν2.le ha (dom0Incl ha (deriv φ_amp_dom β)) :=
        hψ_app
      exact (add_right_cancel hcan).symm
    have hhf : ((β * deriv (Canon.lamA K K' ν) β : ℝ) : ℂ) =
        Canon.psiA K K' ν β hν1 hν2.le ha
          (β • Canon.LdomDeriv K K' ν β ha β (dom0OfDom ha (Canon.phiA K K' ν β hν1 hν2.le ha))) := by
      rw [Complex.ofReal_mul, hhf_base]
      have hsm : β • Canon.LdomDeriv K K' ν β ha β (dom0OfDom ha (Canon.phiA K K' ν β hν1 hν2.le ha)) =
          (β : ℂ) • Canon.LdomDeriv K K' ν β ha β (dom0OfDom ha (Canon.phiA K K' ν β hν1 hν2.le ha)) :=
        (Complex.coe_smul β _).symm
      rw [hsm, map_smul, smul_eq_mul]
    exact ⟨hdiff_lamA, hnumS, hnumA, hhf⟩
  obtain ⟨hdiff0, _, hnumA0, hhf0⟩ := hmain ha0
  have hlam_bd : |β * deriv (Canon.lamA K K' ν) β| ≤
      C_num * (Canon.a K K' ν β + 1) ^ k_num * Canon.mu K K' ν β := by
    have hnorm : |β * deriv (Canon.lamA K K' ν) β| =
        ‖((β * deriv (Canon.lamA K K' ν) β : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, hhf0]
    exact hnumA0
  exact ⟨ha0, hdiff0, hlam_bd, fun ha =>
    let ⟨_, hS, hA, hhf⟩ := hmain ha
    ⟨hS, hA, hhf⟩⟩

set_option maxHeartbeats 1200000 in
/-- **Theorem `geompairv4:theorem`** (`paper.txt` lines 16914–17030, equation `geompairv4:bounds`)
for the named canonical central rows `Canon.psiS`, `Canon.psiA`, geometric columns `Canon.Fa`,
`Canon.Sderiv`, `Canon.G`, and moving geometric family `Canon.FaDom`:
for every fixed `ν ∈ [1/2, 1)`, there exist `C > 0`, `D : ℕ`, and `β_min` such that for all
`β₀ ≥ β_min`:
1. `Canon.Fa`, `Canon.Sderiv`, `Canon.G` lie in `(ouDomain ha₀).prod (ouDomain ha₀)`;
2. `t ↦ Canon.FaDom K K' ν β₀ t` is strongly differentiable at `β₀` in `X_{β₀}²` with
   `HasDerivAt (Canon.FaDom K K' ν β₀) (D Ṡ) β₀` and exact identity
   `β₀ • deriv (Canon.FaDom K K' ν β₀) β₀ = D G - (β₀ ȧ / (2 a₀)) • D F_a`;
3. **Equation `geompairv4:bounds`** (for both `P_b` and `P_s`):
   `‖ψ_amp (D F_a)‖ + ‖ψ_amp (Ḟ_a)‖ ≤ C (a₀ + 1)^D μ₀ P_b` (and `≤ 2 C (a₀ + 1)^D μ₀ P_s`),
   `‖ψ_amp (D G)‖ ≤ C (a₀ + 1)^D μ₀ P_b`, and
   `‖ψ_s (Ḟ_a)‖ ≤ C (a₀ + 1)^D P_b` (and `≤ 2 C (a₀ + 1)^D P_s`). -/
theorem geompairv4_theorem_canon (hF : ColdFamily K K') {ν : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ (C : ℝ) (D : ℕ) (β_min : ℝ), 0 < C ∧ ∀ β₀ ≥ β_min,
      0 < Canon.a K K' ν β₀ ∧
      ∀ (ha₀ : 0 < Canon.a K K' ν β₀),
        let a₀ := Canon.a K K' ν β₀
        let P_b := Canon.Pb K K' ν β₀
        let Ps := Canon.Ps K K' ν β₀
        let ψS := Canon.psiS K K' ν β₀ hν1 hν2.le ha₀
        let ψA := Canon.psiA K K' ν β₀ hν1 hν2.le ha₀
        ∃ (hFa_dom : Canon.Fa K K' ν β₀ ∈ (ouDomain ha₀).prod (ouDomain ha₀))
          (hSd_dom : Canon.Sderiv K K' ν β₀ ∈ (ouDomain ha₀).prod (ouDomain ha₀))
          (hG_dom : Canon.G K K' ν β₀ ∈ (ouDomain ha₀).prod (ouDomain ha₀)),
          let Fa_d : dom0Submodule ha₀ := dom0OfDom ha₀ ⟨Canon.Fa K K' ν β₀, hFa_dom⟩
          let Sd_d : dom0Submodule ha₀ := dom0OfDom ha₀ ⟨Canon.Sderiv K K' ν β₀, hSd_dom⟩
          let G_d : dom0Submodule ha₀ := dom0OfDom ha₀ ⟨Canon.G K K' ν β₀, hG_dom⟩
          HasDerivAt (Canon.FaDom K K' ν β₀) (-dom0Dil ha₀ Sd_d) β₀ ∧
          β₀ • deriv (Canon.FaDom K K' ν β₀) β₀ =
            -dom0Dil ha₀ G_d -
              ((β₀ * deriv (Canon.a K K' ν) β₀ / (2 * a₀) : ℝ) : ℂ) • (-dom0Dil ha₀ Fa_d) ∧
          ‖ψA (-dom0Dil ha₀ Fa_d)‖ ≤ C * (a₀ + 1) ^ D * Canon.mu K K' ν β₀ * P_b ∧
          ‖ψA (-dom0Dil ha₀ G_d)‖ ≤ C * (a₀ + 1) ^ D * Canon.mu K K' ν β₀ * P_b ∧
          ‖ψA (-dom0Dil ha₀ Fa_d)‖ + ‖ψA (β₀ • deriv (Canon.FaDom K K' ν β₀) β₀)‖ ≤
            C * (a₀ + 1) ^ D * Canon.mu K K' ν β₀ * P_b ∧
          ‖ψA (-dom0Dil ha₀ Fa_d)‖ + ‖ψA (β₀ • deriv (Canon.FaDom K K' ν β₀) β₀)‖ ≤
            2 * C * (a₀ + 1) ^ D * Canon.mu K K' ν β₀ * Ps ∧
          ‖ψS (β₀ • deriv (Canon.FaDom K K' ν β₀) β₀)‖ ≤ C * (a₀ + 1) ^ D * P_b ∧
          ‖ψS (β₀ • deriv (Canon.FaDom K K' ν β₀) β₀)‖ ≤ 2 * C * (a₀ + 1) ^ D * Ps := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  obtain ⟨Kw, KN, _, hKw0, hKN0, _, β_st, hst⟩ := canon_central_static_family hF hν1 hν2
  obtain ⟨K_adj, k_adj, hKadj0, β_adj, hadj⟩ :=
    central_rows_real_and_Dstar_family hF hν1 hν2 (le_refl pocketN0)
  obtain ⟨C_Sd, C_Fa, C_F0, C_G, hCSd0, _, hCF00, hCG0, β_Fa, hFa_fam⟩ :=
    geompairv4_Fa_deriv_family hF hν1 hν2
  obtain ⟨C_DFa, C_dr, KF, hCDFa0, hCdr0, hKF0, β_ap, hap⟩ :=
    geompairv4_amp_pairings_family hF hν1 hν2 (le_refl pocketN0)
  set C_DG : ℝ := 24 * Real.sqrt 2 * Kw * C_F0 * C_dr * (14400 * 10 ^ 5 * 480) +
    KN * C_G * C_dr + 192 * K_adj * KF * C_F0
  set C : ℝ := max (2 * C_DFa + C_DG) (K_adj * C_Sd) + 1
  set D : ℕ := max 319 (k_adj + 17)
  have hCDG0 : 0 ≤ C_DG := by positivity
  have hC0 : 0 < C := by positivity
  refine ⟨C, D, max (max β_st β_adj) (max β_Fa β_ap), hC0, fun β₀ hβ₀ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ₀
  obtain ⟨⟨hβ_st, hβ_adj⟩, hβ_Fa, hβ_ap⟩ := hβ₀
  obtain ⟨ha0, hstβ⟩ := hst β₀ hβ_st
  refine ⟨ha0, fun ha₀ => ?_⟩
  obtain ⟨ha800, hc, _, _, hμ0, hμ1, hPs0, hPb0, hPs_le_2Pb, hPb_le_2Ps,
    hlamS_neg, hlamS_le1, hlamA_pos, hlamA_le1, hlam_ne,
    _, _, _, _, _, _, _, _, _, _,
    hφS_eig, hφS_hilb, hφS_star, _, _, _,
    hφA_eig, hφA0, hφA_star,
    hψS_1, hψS_A, hψA_S, hψA_1, _, _,
    hψS_eig, hψA_eig, hψS_n, hψA_n, _⟩ := hstβ ha₀
  let Pr₀ := Canon.prof K K' ν β₀
  have hPE₀ : Pr₀.E = profE K K' β₀ ν (mZero K K' β₀ ν) := hc.1
  have hPμ₀ : Pr₀.μ = Canon.mu K K' ν β₀ := hc.2.1
  have hPF₀ : ∀ x, Pr₀.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x *
      asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0) := fun x => congrFun hc.2.2 x
  obtain ⟨_, _, ψS_D, ψA_D, hψSD_n, hψAD_n, hψSD_eq, hψAD_eq⟩ :=
    hadj β₀ hβ_adj ha₀ Pr₀ (Canon.lamS K K' ν β₀) (Canon.lamA K K' ν β₀)
      (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀) (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀)
      (Canon.psiS K K' ν β₀ hν1 hν2.le ha₀) (Canon.psiA K K' ν β₀ hν1 hν2.le ha₀)
      ha800 hPE₀ hPμ₀ hPF₀ (by rwa [hPμ₀])
      hlamS_neg hlamS_le1 hlamA_pos hlamA_le1 hlam_ne
      hφS_eig hφS_hilb hφS_star hφA_eig hφA0 hφA_star
      hψS_1 hψS_A hψA_S hψA_1 hψS_eig hψA_eig
  obtain ⟨_, hS₀, Fa_fn, hβ₀0, _, _, hc0_raw, hc1_raw, hγ_bd, hFa_at, hFa_ball, _, hF0_n, hFa_P⟩ :=
    hFa_fam β₀ hβ_Fa
  obtain ⟨hfd, hwd, Sdot_raw, G_dom_raw, hSd_eq_raw, hG_eq_raw, hLG, hFa_hd_raw, hSdot_bd_raw, hG_bd⟩ :=
    hFa_P Pr₀ hPE₀ hPF₀ hPμ₀
  let Sdot : (ouDomain ha₀).prod (ouDomain ha₀) := Sdot_raw
  let G_dom : (ouDomain ha₀).prod (ouDomain ha₀) := G_dom_raw
  have hc0 : 0 ≤ β₀ * deriv (Canon.a K K' ν) β₀ / (2 * Canon.a K K' ν β₀) := hc0_raw
  have hc1 : β₀ * deriv (Canon.a K K' ν) β₀ / (2 * Canon.a K K' ν β₀) ≤ 1 := hc1_raw
  have hSd_eq : (Sdot : H2 (Canon.a K K' ν β₀)) = (hfd.toLp _, hwd.toLp _) := hSd_eq_raw
  have hG_eq : (G_dom : H2 (Canon.a K K' ν β₀)) =
      (β₀ : ℂ) • (Sdot : H2 (Canon.a K K' ν β₀)) +
        ((β₀ * deriv (Canon.a K K' ν) β₀ / (2 * Canon.a K K' ν β₀) : ℝ) : ℂ) •
          (hS₀.cnFaU.toH ha₀, hS₀.cnFaV.toH ha₀) := hG_eq_raw
  have hFa_hd : HasDerivAt Fa_fn (-dom0Dil ha₀ (dom0OfDom ha₀ Sdot)) β₀ := hFa_hd_raw
  have hSdot_bd : ‖(β₀ : ℂ) • (Sdot : H2 (Canon.a K K' ν β₀))‖ ≤
      C_Sd * (Canon.a K K' ν β₀ + 1) * Canon.Pb K K' ν β₀ := hSdot_bd_raw
  obtain ⟨R₀, _, _, _, _, _, HR₀, hU₀, hRd₀, hS0, hR_bd,
    hP0_split, hlamS_Pb, hμP_0, hDFa_bd, hdrS, hdrA⟩ :=
    hap β₀ hβ_ap ha₀ Pr₀ hS₀ (Canon.lamS K K' ν β₀) (Canon.lamA K K' ν β₀)
      (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀) (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀)
      (Canon.psiS K K' ν β₀ hν1 hν2.le ha₀) (Canon.psiA K K' ν β₀ hν1 hν2.le ha₀)
      ha800 hPE₀ hPμ₀ hPF₀ (by rwa [hPμ₀])
      hlamS_neg hlamS_le1 hlamA_pos hlamA_le1 hlam_ne
      hφS_eig hφS_hilb hφS_star hφA_eig hφA0 hφA_star
      hψS_1 hψS_A hψA_S hψA_1 hψS_eig hψA_eig
  -- Identify `Fa_fn =ᶠ[𝓝 β₀] Canon.FaDom`, `Fa₀ = Canon.Fa`, `Sdot = Canon.Sderiv`, `G_dom = Canon.G`
  have hFa_dom_eq : ∀ b ∈ ball β₀ (β₀ / 2), Fa_fn b = Canon.FaDom K K' ν β₀ b := by
    intro b hb
    obtain ⟨hSb, hFb⟩ := hFa_ball b hb
    rw [hFb]
    unfold Canon.FaDom R10.refCol
    exact Prod.ext
      (R10.toLpOU_eq_of_memLp (memLp_complex (hSb.cnFaU.memLp0 ha₀))).symm
      (R10.toLpOU_eq_of_memLp (memLp_complex (hSb.cnFaV.memLp0 ha₀))).symm
  have hFa_ev : Fa_fn =ᶠ[𝓝 β₀] Canon.FaDom K K' ν β₀ :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball β₀ (β₀ / 2), Metric.ball_mem_nhds β₀ (half_pos hβ₀0), hFa_dom_eq⟩
  let Fa₀ : (ouDomain ha₀).prod (ouDomain ha₀) :=
    ⟨(hS₀.cnFaU.toH ha₀, hS₀.cnFaV.toH ha₀),
      Submodule.mem_prod.mpr ⟨hS₀.cnFaU.mem_ouDomain ha₀, hS₀.cnFaV.mem_ouDomain ha₀⟩⟩
  have hFa_val_eq : (Fa₀ : H2 (Canon.a K K' ν β₀)) = Canon.Fa K K' ν β₀ := by
    have h1 := hFa_dom_eq β₀ (Metric.mem_ball_self (half_pos hβ₀0))
    rw [hFa_at] at h1; exact h1
  have hSd_val_eq : (Sdot : H2 (Canon.a K K' ν β₀)) = Canon.Sderiv K K' ν β₀ := by
    rw [hSd_eq]
    unfold Canon.Sderiv
    exact Prod.ext (R10.toLpOU_eq_of_memLp hfd).symm (R10.toLpOU_eq_of_memLp hwd).symm
  have hG_val_eq : (G_dom : H2 (Canon.a K K' ν β₀)) = Canon.G K K' ν β₀ := by
    have hFa0_pair : (hS₀.cnFaU.toH ha₀, hS₀.cnFaV.toH ha₀) = Canon.Fa K K' ν β₀ := hFa_val_eq
    rw [hG_eq, hSd_val_eq, hFa0_pair]; rfl
  have hFa_mem : Canon.Fa K K' ν β₀ ∈ (ouDomain ha₀).prod (ouDomain ha₀) := hFa_val_eq ▸ Fa₀.2
  have hSd_mem : Canon.Sderiv K K' ν β₀ ∈ (ouDomain ha₀).prod (ouDomain ha₀) := hSd_val_eq ▸ Sdot.2
  have hG_mem : Canon.G K K' ν β₀ ∈ (ouDomain ha₀).prod (ouDomain ha₀) := hG_val_eq ▸ G_dom.2
  have hFa_sub : (⟨Canon.Fa K K' ν β₀, hFa_mem⟩ : (ouDomain ha₀).prod (ouDomain ha₀)) = Fa₀ :=
    Subtype.ext hFa_val_eq.symm
  have hSd_sub : (⟨Canon.Sderiv K K' ν β₀, hSd_mem⟩ : (ouDomain ha₀).prod (ouDomain ha₀)) = Sdot :=
    Subtype.ext hSd_val_eq.symm
  have hG_sub : (⟨Canon.G K K' ν β₀, hG_mem⟩ : (ouDomain ha₀).prod (ouDomain ha₀)) = G_dom :=
    Subtype.ext hG_val_eq.symm
  have hFaDom_hd : HasDerivAt (Canon.FaDom K K' ν β₀) (-dom0Dil ha₀ (dom0OfDom ha₀ Sdot)) β₀ :=
    hFa_hd.congr_of_eventuallyEq hFa_ev.symm
  have hβFa_eq1 : β₀ • deriv (Canon.FaDom K K' ν β₀) β₀ =
      -dom0Dil ha₀ (dom0OfDom ha₀ ((β₀ : ℂ) • Sdot)) := by
    rw [hFaDom_hd.deriv]
    have hsc : dom0OfDom ha₀ ((β₀ : ℂ) • Sdot) = (β₀ : ℂ) • dom0OfDom ha₀ Sdot :=
      dom0Incl_injective ha₀ (by rw [dom0Incl_dom0OfDom, map_smul, dom0Incl_dom0OfDom]; rfl)
    rw [hsc, (dom0Dil ha₀).map_smul, ← smul_neg,
      ← IsScalarTower.algebraMap_smul ℂ β₀ (-dom0Dil ha₀ (dom0OfDom ha₀ Sdot)), Complex.coe_algebraMap]
  have hβFa_eq2 : β₀ • deriv (Canon.FaDom K K' ν β₀) β₀ =
      -dom0Dil ha₀ (dom0OfDom ha₀ G_dom) -
        ((β₀ * deriv (Canon.a K K' ν) β₀ / (2 * Canon.a K K' ν β₀) : ℝ) : ℂ) •
          (-dom0Dil ha₀ (dom0OfDom ha₀ Fa₀)) := by
    rw [hβFa_eq1]
    have hdom_eq : dom0OfDom ha₀ ((β₀ : ℂ) • Sdot) =
        dom0OfDom ha₀ G_dom -
          ((β₀ * deriv (Canon.a K K' ν) β₀ / (2 * Canon.a K K' ν β₀) : ℝ) : ℂ) • dom0OfDom ha₀ Fa₀ :=
      dom0Incl_injective ha₀ (by
        simp only [dom0Incl_dom0OfDom, map_sub, map_smul]
        change (β₀ : ℂ) • (Sdot : H2 (Canon.a K K' ν β₀)) =
          (G_dom : H2 (Canon.a K K' ν β₀)) -
            ((β₀ * deriv (Canon.a K K' ν) β₀ / (2 * Canon.a K K' ν β₀) : ℝ) : ℂ) •
              (Fa₀ : H2 (Canon.a K K' ν β₀))
        rw [hG_eq]; abel)
    rw [hdom_eq, (dom0Dil ha₀).map_sub, (dom0Dil ha₀).map_smul, neg_sub, smul_neg,
      sub_neg_eq_add, sub_eq_add_neg, add_comm]
  -- Bounds via `geompairv4_DG_at` and `hψSD_eq`
  have ha1 : 1 ≤ Canon.a K K' ν β₀ + 1 := by linarith only [ha800]
  have hDG_bd : ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (-dom0Dil ha₀ (dom0OfDom ha₀ G_dom))‖ ≤
      C_DG * (Canon.a K K' ν β₀ + 1) ^ D * Canon.mu K K' ν β₀ * Canon.Pb K K' ν β₀ := by
    have hγ' : |β₀ * (famMu K K' ν β₀ * deriv (famA K K' ν) β₀ / Canon.a K K' ν β₀ -
        deriv (famMu K K' ν) β₀)| ≤ 6 * Pr₀.μ := by rw [hPμ₀]; exact hγ_bd
    have h1 := geompairv4_DG_at ha₀ ha800 (by rw [hPμ₀]; exact hμ0.le) hPb0 hKw0 hKN0 hCF00 hCG0
      hCdr0 hKadj0 hKF0 HR₀ hU₀ hRd₀ hS0 hR_bd hlamS_neg.ne hlamS_Pb hP0_split hψS_eig hLG
      hγ' hψS_n hψA_n hF0_n hG_bd hμP_0 hdrS hdrA hψAD_n hψAD_eq
    rwa [hPμ₀] at h1
  have hDFa_bd' : ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (-dom0Dil ha₀ (dom0OfDom ha₀ Fa₀))‖ ≤
      C_DFa * (Canon.a K K' ν β₀ + 1) ^ D * Canon.mu K K' ν β₀ * Canon.Pb K K' ν β₀ := by
    rw [hPμ₀] at hDFa_bd
    have hp : (Canon.a K K' ν β₀ + 1) ^ 272 ≤ (Canon.a K K' ν β₀ + 1) ^ D :=
      pow_le_pow_right₀ ha1 (le_trans (by norm_num) (le_max_left 319 (k_adj + 17)))
    exact hDFa_bd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hCDFa0) hμ0.le) hPb0.le)
  have hFaDot_amp : ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (β₀ • deriv (Canon.FaDom K K' ν β₀) β₀)‖ ≤
      (C_DG + C_DFa) * (Canon.a K K' ν β₀ + 1) ^ D * Canon.mu K K' ν β₀ * Canon.Pb K K' ν β₀ := by
    rw [hβFa_eq2, map_sub, map_smul]
    have hc_norm : ‖((β₀ * deriv (Canon.a K K' ν) β₀ / (2 * Canon.a K K' ν β₀) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]; exact hc1
    calc ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (-dom0Dil ha₀ (dom0OfDom ha₀ G_dom)) -
            ((β₀ * deriv (Canon.a K K' ν) β₀ / (2 * Canon.a K K' ν β₀) : ℝ) : ℂ) •
              Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (-dom0Dil ha₀ (dom0OfDom ha₀ Fa₀))‖
        ≤ ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (-dom0Dil ha₀ (dom0OfDom ha₀ G_dom))‖ +
          ‖((β₀ * deriv (Canon.a K K' ν) β₀ / (2 * Canon.a K K' ν β₀) : ℝ) : ℂ)‖ *
            ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (-dom0Dil ha₀ (dom0OfDom ha₀ Fa₀))‖ :=
          (norm_sub_le _ _).trans (by rw [norm_smul])
      _ ≤ C_DG * (Canon.a K K' ν β₀ + 1) ^ D * Canon.mu K K' ν β₀ * Canon.Pb K K' ν β₀ +
          1 * (C_DFa * (Canon.a K K' ν β₀ + 1) ^ D * Canon.mu K K' ν β₀ * Canon.Pb K K' ν β₀) :=
          add_le_add hDG_bd (mul_le_mul hc_norm hDFa_bd' (norm_nonneg _) zero_le_one)
      _ = (C_DG + C_DFa) * (Canon.a K K' ν β₀ + 1) ^ D * Canon.mu K K' ν β₀ * Canon.Pb K K' ν β₀ := by
          rw [one_mul, ← add_mul, ← add_mul, ← add_mul]
  have hFaDot_weak : ‖Canon.psiS K K' ν β₀ hν1 hν2.le ha₀ (β₀ • deriv (Canon.FaDom K K' ν β₀) β₀)‖ ≤
      (K_adj * C_Sd) * (Canon.a K K' ν β₀ + 1) ^ D * Canon.Pb K K' ν β₀ := by
    rw [hβFa_eq1, dom0Dil_apply, dom0ToDom_dom0OfDom]
    let ψS_D' : H2 (Canon.a K K' ν β₀) →L[ℂ] ℂ := ψS_D
    have hψSD_n' : ‖ψS_D'‖ ≤ K_adj * (Canon.a K K' ν β₀ + 1) ^ k_adj := hψSD_n
    have hψSD_eq' : ∀ (U₁ U₂ : ouDomain ha₀),
        Canon.psiS K K' ν β₀ hν1 hν2.le ha₀ (-dilOp ha₀ U₁, -dilOp ha₀ U₂) =
          ψS_D' (U₁.1, U₂.1) := hψSD_eq
    have hneg_dil : -(dilProd ha₀ ((β₀ : ℂ) • Sdot)) =
        (-dilOp ha₀ ⟨(((β₀ : ℂ) • Sdot : (ouDomain ha₀).prod (ouDomain ha₀)) : H2 (Canon.a K K' ν β₀)).1,
            (Submodule.mem_prod.mp ((β₀ : ℂ) • Sdot).2).1⟩,
         -dilOp ha₀ ⟨(((β₀ : ℂ) • Sdot : (ouDomain ha₀).prod (ouDomain ha₀)) : H2 (Canon.a K K' ν β₀)).2,
            (Submodule.mem_prod.mp ((β₀ : ℂ) • Sdot).2).2⟩) := rfl
    rw [hneg_dil, hψSD_eq']
    have hpair : ((((β₀ : ℂ) • Sdot : (ouDomain ha₀).prod (ouDomain ha₀)) : H2 (Canon.a K K' ν β₀)).1,
        (((β₀ : ℂ) • Sdot : (ouDomain ha₀).prod (ouDomain ha₀)) : H2 (Canon.a K K' ν β₀)).2) =
        (β₀ : ℂ) • (Sdot : H2 (Canon.a K K' ν β₀)) := rfl
    rw [hpair]
    have hp : (Canon.a K K' ν β₀ + 1) ^ k_adj * (Canon.a K K' ν β₀ + 1) ≤ (Canon.a K K' ν β₀ + 1) ^ D := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ ha1 (by omega)
    calc ‖ψS_D' ((β₀ : ℂ) • (Sdot : H2 (Canon.a K K' ν β₀)))‖
        ≤ ‖ψS_D'‖ * ‖(β₀ : ℂ) • (Sdot : H2 (Canon.a K K' ν β₀))‖ := ψS_D'.le_opNorm _
      _ ≤ (K_adj * (Canon.a K K' ν β₀ + 1) ^ k_adj) * (C_Sd * (Canon.a K K' ν β₀ + 1) * Canon.Pb K K' ν β₀) :=
          mul_le_mul hψSD_n' hSdot_bd (norm_nonneg _) (by positivity)
      _ = (K_adj * C_Sd) * ((Canon.a K K' ν β₀ + 1) ^ k_adj * (Canon.a K K' ν β₀ + 1)) * Canon.Pb K K' ν β₀ := by
          generalize (Canon.a K K' ν β₀ + 1) ^ k_adj = P1
          generalize (Canon.a K K' ν β₀ + 1) = P2
          ring
      _ ≤ (K_adj * C_Sd) * (Canon.a K K' ν β₀ + 1) ^ D * Canon.Pb K K' ν β₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hPb0.le
  have hC_amp : 2 * C_DFa + C_DG ≤ C :=
    le_add_of_le_of_nonneg (le_max_left (2 * C_DFa + C_DG) (K_adj * C_Sd)) zero_le_one
  have hC_wk : K_adj * C_Sd ≤ C :=
    le_add_of_le_of_nonneg (le_max_right (2 * C_DFa + C_DG) (K_adj * C_Sd)) zero_le_one
  have hsum_Pb : ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (-dom0Dil ha₀ (dom0OfDom ha₀ Fa₀))‖ +
      ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (β₀ • deriv (Canon.FaDom K K' ν β₀) β₀)‖ ≤
      C * (Canon.a K K' ν β₀ + 1) ^ D * Canon.mu K K' ν β₀ * Canon.Pb K K' ν β₀ := by
    calc _ ≤ (2 * C_DFa + C_DG) * (Canon.a K K' ν β₀ + 1) ^ D * Canon.mu K K' ν β₀ * Canon.Pb K K' ν β₀ :=
          (add_le_add hDFa_bd' hFaDot_amp).trans_eq (by
            rw [← add_mul, ← add_mul, ← add_mul, add_comm C_DG C_DFa, ← add_assoc, ← two_mul])
      _ ≤ C * (Canon.a K K' ν β₀ + 1) ^ D * Canon.mu K K' ν β₀ * Canon.Pb K K' ν β₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_amp (by positivity)) hμ0.le) hPb0.le
  have hwk_Pb : ‖Canon.psiS K K' ν β₀ hν1 hν2.le ha₀ (β₀ • deriv (Canon.FaDom K K' ν β₀) β₀)‖ ≤
      C * (Canon.a K K' ν β₀ + 1) ^ D * Canon.Pb K K' ν β₀ :=
    hFaDot_weak.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC_wk (by positivity)) hPb0.le)
  refine ⟨hFa_mem, hSd_mem, hG_mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hSd_sub] using hFaDom_hd
  · simpa only [hG_sub, hFa_sub] using hβFa_eq2
  · rw [hFa_sub]
    exact hDFa_bd'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hCDFa0, hCDG0, hC_amp]) (by positivity)) hμ0.le) hPb0.le)
  · rw [hG_sub]
    exact hDG_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hCDFa0, hC_amp]) (by positivity)) hμ0.le) hPb0.le)
  · simpa only [hFa_sub] using hsum_Pb
  · rw [hFa_sub]
    exact hsum_Pb.trans ((mul_le_mul_of_nonneg_left hPb_le_2Ps (by positivity)).trans_eq (by
      generalize (Canon.a K K' ν β₀ + 1) ^ D = PD; ring))
  · exact hwk_Pb
  · exact hwk_Pb.trans ((mul_le_mul_of_nonneg_left hPb_le_2Ps (by positivity)).trans_eq (by
      generalize (Canon.a K K' ν β₀ + 1) ^ D = PD; ring))

end StaticHeadlines

end ThermoBlowup.Canon
