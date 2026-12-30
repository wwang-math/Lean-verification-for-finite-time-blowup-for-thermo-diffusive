/-
Copyright (c) 2026. All rights reserved.

# The core-normalized amplitude branch with the branch pinned

* `amp_cold_pinned_family`: Lemma `ampdiagv4:cold` for the branch of eigenvectors
  `𝓛_tφ_t = λ_amp(t)φ_t`, `φ_{t,u}(0) = 1`;
* **`amp_diag_pinned_family`**: `|ψ_amp(φ̇_amp)| ≤ N(a)μP` for this branch.
The statements of `ampdiagv4_cold_family`, `ampdiagv4_theorem_family` (`Wave2_W10.lean`) do not record that the
differentiated family consists of the eigenvectors of `𝓛_t`; here this is part of the conclusion.
(Same proofs.)
-/
import ThermoBlowup.AmpNumerator

open MeasureTheory Set Filter Topology Metric Real
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Wave2

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 3000000 in
/-- **Lemma `ampdiagv4:cold` for the pinned branch.** -/
theorem amp_cold_pinned_family (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_cold C_col Cq : ℝ) (k_cold k_col : ℕ), 0 ≤ C_cold ∧ 0 ≤ C_col ∧ 0 < Cq ∧
      ∃ β_min : ℝ, ∀ β ≥ β_min,
        ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (δ : ℝ)
          (Pi_amp_dom : ℝ →
            (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] dom0Submodule ha)
          (φ_amp_dom : ℝ → dom0Submodule ha)
          (Ps lamA : ℝ)
          (φA : (ouDomain ha).prod (ouDomain ha))
          (ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
          0 < δ ∧
          Pr.E = profE K K' β ν (mZero K K' β ν) ∧
          Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
            asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
          0 < Ps ∧
          DirectHyp (mZero K K' β ν).2.2.2.1 ν Pr.μ Ps innerC0 Cq Pr.E Pr.F
            (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) ∧
          ContDiffOn ℝ 1 Pi_amp_dom (ball β δ) ∧
          ContDiffOn ℝ 1 φ_amp_dom (ball β δ) ∧
          (∀ t ∈ ball β δ,
            physOpDom K K' β ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
              (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) t (φ_amp_dom t) =
              (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha (φ_amp_dom t) ∧
            Pi_amp_dom t (dom0Incl ha (φ_amp_dom t)) = φ_amp_dom t ∧
            dom0EvalU0 ha (φ_amp_dom t) = 1) ∧
          (∀ g, dom0Incl ha (Pi_amp_dom β g) = ψA g • (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
          φ_amp_dom β = dom0OfDom ha φA ∧
          actualLamA K K' ν N₀ β = lamA ∧
          |lamA| < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) ∧
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) φA =
            (lamA : ℂ) • (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
          ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0 = 1 ∧
          ψA (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 1 ∧
          -- (1) Polynomial derivative norm from `ampdiagv4:column`
          ‖dom0Incl ha (β • deriv φ_amp_dom β)‖ ≤ C_col * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_col ∧
          -- (2) Natural-weight differentiated cold fuel bound (`ampdiagv4:coldbound`)
          (∀ x ∈ Icc 0 (stripX Ps (-(100 * Real.log Ps))),
            gw ((mZero K K' β ν).2.2.2.1 / ν) x *
              ‖ouRep ha (dom0Incl ha (β • deriv φ_amp_dom β)).1 x‖ ≤
              C_cold * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_cold * Pr.μ) ∧
          -- (3) Exact Riesz projection characterization of `ψA, φA`
          (∀ R' : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
              (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)),
            IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
              (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))
              (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
                (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))) R' →
            ∀ g, rieszP R' 0 (2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)) g =
              ψA g • (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨C_col, k_col, hCcol0, β_col, hcol⟩ := ampdiagv4_column_family hF hν1 hν2 hN₀
  obtain ⟨C_lam, k_lam, hClam0, β_lam, hlam⟩ := ampparamv4_lambda_family hF hν1 hν2 hN₀
  obtain ⟨C_R, hCR0, β_re, hreac⟩ :=
    ampparamv4_reaction_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
  obtain ⟨_, _, C_tv2, _, _, C_nat, _, _, Cq, _, _, hCtv0, _, _, hCnat0, _, _, hCq0, β_var, hvar⟩ :=
    CentralSp.centralspacev4_variation_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
      (R_end := 2) two_pos (J := 0) le_rfl (Hexp := 1) one_pos (q := 0) le_rfl
  obtain ⟨β_pk, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ (ρ := 1 / 32) (by norm_num) le_rfl
    (ε := 1 / 2) (by norm_num)
  obtain ⟨_, _, _, _, _, _, _, _, hamp_all⟩ := ampadjv4_theorem_family hF hν1 hν2 hN₀
  obtain ⟨β_amp, hamp⟩ := hamp_all (1 / 2) (by norm_num)
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, hE_cd, hR_cd, _, hW_pt_cd, hasm⟩ := hasm_all ν hνI
  obtain ⟨β_core, hcore⟩ := core_facts hF
  obtain ⟨A_small, hA_small⟩ := Filter.eventually_atTop.1
    (eventually_poly_le_exp (max (3 * 10 ^ 5) Cq + 1) (1 / 3) 8 (by norm_num))
  let C_cold : ℝ := 4 * ((21 / 10) * C_nat + (C_lam + 9) * (1 + C_tv2)) + 16 * 10 ^ 5 * (C_R + C_col)
  let k_cold : ℕ := max (max 35 (k_lam + 28)) (max 26 k_col)
  refine ⟨C_cold, C_col, Cq, k_cold, k_col, by positivity, hCcol0, hCq0,
    max (max (max β_col β_lam) (max β_re β_var))
      (max (max β_pk β_amp) (max (max (β_asm + 1) β_core) (Real.exp (max 800 A_small)))),
    fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ_col, hβ_lam⟩, hβ_re, hβ_var⟩, ⟨hβ_pk, hβ_amp⟩, ⟨hβ_asm, hβ_core⟩, hβ_exp⟩ := hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβ_exp
  have hβ_asm_lt : β_asm < β := by linarith only [hβ_asm]
  -- Unpack upstream theorems at `β`
  obtain ⟨ha, Pr, δ, Pi_amp_dom, φ_amp_dom, _, _, lamA, φA, ψA,
    hδ, hPE, hPμ, hPF, hEc, hFc, _, hPa_cd, hφdom_cd, hφdom_props, hPi_amp_at_β, hφdom_at_β,
    _, hactA, hφA_eig, hφA0, hψA1, hcol_bd, hdiff_u0, hdiff_eig, hR_a_riesz⟩ := hcol β hβ_col
  obtain ⟨_, Pr_lam, _, _, _, _, _, _, hPμ_lam, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hlamAdot_bd⟩ := hlam β hβ_lam
  obtain ⟨_, Pr_re, _, _, _, lamA_re, _, φA_re, _, _, hmemA_re, hPE_re, hPμ_re, hPF_re,
    _, _, _, hlamA_re_lt, _, _, _, hφA_re_eig, hφA_re_0, _, _, _, _, hnormA_re⟩ := hreac β hβ_re
  obtain ⟨_, Pr_var, _, Ps_var, _, lamA_var, _, φA_var, _,
    hPE_var, hPμ_var, hPF_var, _, _, ha800, hPs_var_pos, hDir_var, _,
    _, _, _, _, _, _, _, hlamA_var_lt, hφA_var_eig, hφA_var_0, _, _, _, _, _,
    _, _, htv2_A, _, _, _, _, hnat_A, _, _⟩ := hvar β hβ_var
  obtain ⟨ha_pk, Pr_pk, R_pk, _, _, lamA_pk, hPE_pk, hPμ_pk, hPF_pk, _, _, HR_pk,
    _, _, _, _, _, _, _, hlamA_pk_ex, habsA_pk, _, hSa_pk, hka_pk, honlyA_pk, _, _, _, _⟩ := hpk β hβ_pk
  obtain ⟨_, P_a, lamA_a, _, _, _, _, _, _, _, hDA, honlyA_a, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, hlamA_a_rat, hlamA_a_pos, _, _⟩ := hamp β hβ_amp
  obtain ⟨-, hla, -, -, -, -, hμpos, -, -⟩ := hcore β hβ_core ν hνI
  obtain ⟨_, _, _, _, hf_pos, _, _, _, hvel, _, _, _, _, _⟩ := hasm β hβ_asm_lt.le
  have ha_big : max 800 A_small ≤ (mZero K K' β ν).2.2.2.1 :=
    ((Real.le_log_iff_exp_le hβ_pos).mpr hβ_exp).trans hla
  have ha_small : A_small ≤ (mZero K K' β ν).2.2.2.1 := (le_max_right 800 A_small).trans ha_big
  have ha1_le : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith only [ha800]
  have hμ0 : 0 < Pr.μ := by rw [hPμ]; exact hμpos
  have hPs1 : 1 ≤ Ps_var := by linarith only [P_large hDir_var.ha hDir_var.hPa.1]
  have hPs0 : 0 < Ps_var := by linarith only [hPs1]
  -- Transfer `DirectHyp` from `Pr_var` to `Pr`
  have hDir : DirectHyp (mZero K K' β ν).2.2.2.1 ν Pr.μ Ps_var innerC0 Cq Pr.E Pr.F
      (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) := by
    have hEeq : Pr.E = Pr_var.E := hPE.trans hPE_var.symm
    have hFeq : Pr.F = Pr_var.F := funext fun x => (hPF x).trans (hPF_var x).symm
    have hμeq : Pr.μ = Pr_var.μ := hPμ.trans hPμ_var.symm
    rw [hEeq, hFeq, hμeq]; exact hDir_var
  -- Scale bounds `Cq ≤ Ps_var`, `Pr.μ ≤ 1/3`, `|lamA| ≤ 1`, `Ps_var^(-3) ≤ 10^5 * Pr.μ`
  have hPs_ge : (max (3 * 10 ^ 5) Cq + 1) * (mZero K K' β ν).2.2.2.1 ^ 8 ≤ Ps_var := by
    have ha_pow : (mZero K K' β ν).2.2.2.1 ^ 8 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 8 :=
      pow_le_pow_left₀ ha.le (le_add_of_nonneg_right zero_le_one) 8
    have h1 : (max (3 * 10 ^ 5) Cq + 1) * (mZero K K' β ν).2.2.2.1 ^ 8 ≤
        exp (1 / 3 * (mZero K K' β ν).2.2.2.1) :=
      (mul_le_mul_of_nonneg_left ha_pow (by positivity)).trans (hA_small _ ha_small)
    rw [show 1 / 3 * (mZero K K' β ν).2.2.2.1 = (mZero K K' β ν).2.2.2.1 / 3 by ring] at h1
    exact h1.trans hDir.hPa.1
  have hCq_Ps : Cq ≤ Ps_var := by
    have hpow1 : (1 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 ^ 8 := one_le_pow₀ ha1_le
    have h1 : Cq ≤ (max (3 * 10 ^ 5) Cq + 1) * (mZero K K' β ν).2.2.2.1 ^ 8 := by
      have := le_max_right (3 * 10 ^ 5 : ℝ) Cq; nlinarith only [this, hpow1, hCq0]
    exact h1.trans hPs_ge
  have hPrμ_third : Pr.μ ≤ 1 / 3 := by
    have hinv : Ps_var ^ (-(1 / ν)) ≤ Ps_var⁻¹ := by
      have h1 : -(1 / ν) ≤ -(1 : ℝ) := by
        have : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith only [hν2]
        linarith only [this]
      exact (Real.rpow_le_rpow_of_exponent_le hPs1 h1).trans_eq (Real.rpow_neg_one _)
    have h1 : Pr.μ ≤ 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * Ps_var⁻¹ :=
      hDir.hμ.2.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
    refine h1.trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ hPs0 (by norm_num : (0 : ℝ) < 3), one_mul]
    have ha68 : (mZero K K' β ν).2.2.2.1 ^ 6 ≤ (mZero K K' β ν).2.2.2.1 ^ 8 :=
      pow_le_pow_right₀ ha1_le (by norm_num)
    have h305 : (3 * 10 ^ 5 : ℝ) ≤ max (3 * 10 ^ 5) Cq + 1 := by
      linarith only [le_max_left (3 * 10 ^ 5 : ℝ) Cq]
    calc 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * 3 =
          3 * 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 := by ring
      _ ≤ (max (3 * 10 ^ 5) Cq + 1) * (mZero K K' β ν).2.2.2.1 ^ 8 :=
          mul_le_mul h305 ha68 (by positivity) (by positivity)
      _ ≤ Ps_var := hPs_ge
  have hPrμ1 : Pr.μ ≤ 1 := by linarith only [hPrμ_third]
  have hPs_mu : Ps_var ^ (-(3 : ℝ)) ≤ 10 ^ 5 * Pr.μ := by
    have hinv : -(3 : ℝ) ≤ -(1 / ν) := by
      have h1 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith only [hν1]
      linarith only [h1]
    have hpow : Ps_var ^ (-(3 : ℝ)) ≤ Ps_var ^ (-(1 / ν)) :=
      Real.rpow_le_rpow_of_exponent_le hPs1 hinv
    have hμlo := hDir.hμ.1
    have hmul : Ps_var ^ (-(1 / ν)) ≤ 10 ^ 5 * Pr.μ := by linarith only [hμlo]
    exact hpow.trans hmul
  -- Align operators & `φA` across `Pr, Pr_re, Pr_var, Pr_pk, P_a`
  have hL_eq_of : ∀ (Q : CoupledProfile), Q.E = profE K K' β ν (mZero K K' β ν) →
      Q.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 →
      (∀ x, Q.F x = profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0)) →
      ∀ U : (ouDomain ha).prod (ouDomain ha),
        coupledOp ha hν1 hν2.le Q.Vm Q.Bm (Q.Cm hν0) (Q.Rm hν0) U =
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U := fun Q hQE hQμ hQF U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hQE.trans hPE.symm)
      (fun x => (hQF x).trans (hPF x).symm) (hQμ.trans hPμ.symm) U
  have hop_pk := hL_eq_of Pr_pk hPE_pk hPμ_pk hPF_pk
  have hop_a := hL_eq_of P_a hDA.hPE hDA.hPμ hDA.hPF
  have hlamA_eq_pk : lamA = lamA_pk := by
    rw [← hactA]; exact actualLamA_eq hν1 hν2.le hPE_pk hPμ_pk hPF_pk hlamA_pk_ex habsA_pk honlyA_pk
  have hlamA_lt : |lamA| < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) := by
    rw [hlamA_eq_pk]; exact habsA_pk
  have hlamA_a_eq_pk : lamA_a = lamA_pk := by
    obtain ⟨w_p, hw_ne, hw_eig⟩ := hlamA_pk_ex
    exact (Complex.ofReal_injective (honlyA_a w_p (lamA_pk : ℂ) hw_ne
      ((hop_a w_p).trans ((hop_pk w_p).symm.trans hw_eig))
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact habsA_pk))).symm
  have hlamA_le1 : |lamA| ≤ 1 := by
    rw [hlamA_eq_pk, ← hlamA_a_eq_pk, abs_of_pos hlamA_a_pos]
    have hhi : lamA_a / Pr.μ ≤ ν⁻¹ + 1 / 2 := by
      have h1 := (abs_le.mp hlamA_a_rat).2
      change lamA_a / mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 - ν⁻¹ ≤ 1 / 2 at h1
      rw [← hPμ] at h1; linarith only [h1]
    have hνinv : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
    have h1 : lamA_a ≤ (5 / 2) * Pr.μ := by
      have := (div_le_iff₀ hμ0).mp hhi; nlinarith only [this, hνinv, hμ0]
    linarith only [h1, hPrμ_third]
  let ra : ℝ := 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)
  have hra0 : 0 < ra := lt_of_le_of_lt (abs_nonneg _) hlamA_lt
  have hφA_re_eq : (φA_re : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA :=
    ampparamv4_ampCol_unique ha_pk hν1 hν2 HR_pk hra0 hSa_pk hka_pk
      ((hop_pk φA_re).trans ((hL_eq_of Pr_re hPE_re hPμ_re hPF_re φA_re).symm.trans hφA_re_eig))
      ((hop_pk φA).trans hφA_eig) hφA_re_0 hφA0 hlamA_re_lt hlamA_lt
  have hφA_var_eq : (φA_var : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA :=
    ampparamv4_ampCol_unique ha_pk hν1 hν2 HR_pk hra0 hSa_pk hka_pk
      ((hop_pk φA_var).trans ((hL_eq_of Pr_var hPE_var hPμ_var hPF_var φA_var).symm.trans hφA_var_eig))
      ((hop_pk φA).trans hφA_eig) hφA_var_0 hφA0 hlamA_var_lt hlamA_lt
  -- Cold cut bounds `x_c ∈ [0, 1]`, `Pr.E ≤ Cq Ps^2 / Ps^100`, `Pr.F ≤ Cq Ps^3 / Ps^100`
  let x_c : ℝ := stripX Ps_var (-(100 * log Ps_var))
  have hxc0 : 0 ≤ x_c := (xi_minus_facts hDir).1
  have hxc1 : x_c ≤ 1 := (xi_minus_le_one hDir).1
  have hE_xc : ∀ s ∈ Icc 0 x_c, Pr.E s ≤ Cq * Ps_var ^ 2 * (Ps_var ^ 100)⁻¹ := fun s hs => by
    have h := hDir.hH4 s hs
    rwa [exp_neg, show 100 * log Ps_var = ((100 : ℕ) : ℝ) * log Ps_var by norm_num,
      exp_nat_mul, exp_log hPs0] at h
  have hF_xc : ∀ s ∈ Icc 0 x_c, Pr.F s ≤ Cq * Ps_var ^ 3 * (Ps_var ^ 100)⁻¹ := fun s hs => by
    have hE1 := hE_xc s hs
    have hf1 : asmF K K' β ν (mZero K K' β ν) s ≤ Ps_var := (hDir.hfcold s hs).trans hDir.hf0
    have hFeq : Pr.F s = Pr.E s * asmF K K' β ν (mZero K K' β ν) s := hDir.hF s hs.1
    rw [hFeq]
    calc Pr.E s * asmF K K' β ν (mZero K K' β ν) s
        ≤ (Cq * Ps_var ^ 2 * (Ps_var ^ 100)⁻¹) * Ps_var :=
          mul_le_mul hE1 hf1 (hDir.henv s hs.1).1.le (by positivity)
      _ = Cq * Ps_var ^ 3 * (Ps_var ^ 100)⁻¹ := by ring
  -- Fuel cold uniform bound `‖ouRep ha φA.1 s‖ ≤ 1 + C_tv2 * (a + 1)^28` from FTC + `htv2_A`
  have hu_xc : ∀ s ∈ Icc 0 x_c, ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 s‖ ≤
      1 + C_tv2 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28 := fun s hs => by
    let φA1 : ouDomain ha := ⟨(φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1, (Submodule.mem_prod.mp φA.2).1⟩
    have hftc : ∫ t in (0 : ℝ)..s, ouRepD ha φA1.1 t = ouRep ha φA1.1 s - ouRep ha φA1.1 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        ((ouRep_spec ha (mem_formDomain_of_ouDomain ha φA1)).1.mono Icc_subset_Ici_self)
        (fun t ht => (ouRep_domain ha φA1).2.2.1 t ht.1)
        (((ouRep_domain ha φA1).1.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1)
    have hdiff_le : ‖ouRep ha φA1.1 s - ouRep ha φA1.1 0‖ ≤ ∫ t in (0 : ℝ)..2, ‖ouRepD ha φA1.1 t‖ := by
      rw [← hftc, intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      calc ‖∫ t in Ioc 0 s, ouRepD ha φA1.1 t‖
          ≤ ∫ t in Ioc 0 s, ‖ouRepD ha φA1.1 t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioc 0 2, ‖ouRepD ha φA1.1 t‖ :=
            setIntegral_mono_set
              ((((ouRep_domain ha φA1).1.norm).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun _ _ => norm_nonneg _))
              (Eventually.of_forall (Ioc_subset_Ioc_right (hs.2.trans (hxc1.trans (by norm_num)))))
    have htv2' : ∫ t in (0 : ℝ)..2, ‖ouRepD ha φA1.1 t‖ ≤ C_tv2 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28 := by
      simpa only [φA1, hφA_var_eq] using htv2_A
    have htri : ‖ouRep ha φA1.1 s‖ ≤ ‖ouRep ha φA1.1 0‖ + ‖ouRep ha φA1.1 s - ouRep ha φA1.1 0‖ := by
      have := norm_add_le (ouRep ha φA1.1 0) (ouRep ha φA1.1 s - ouRep ha φA1.1 0)
      simpa only [add_sub_cancel] using this
    rw [show ouRep ha φA1.1 0 = 1 from hφA0, norm_one] at htri
    rw [show ouRep ha φA1.1 0 = 1 from hφA0] at hdiff_le
    change ‖ouRep ha φA1.1 s‖ ≤ _
    linarith only [htri, hdiff_le, htv2']
  have hu'_xc : ∀ s ∈ Icc 0 x_c, gw ((mZero K K' β ν).2.2.2.1 / ν) s *
      ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 s‖ ≤
      C_nat * ((mZero K K' β ν).2.2.2.1 + 1) ^ 35 * Pr.μ := fun s hs => by
    have h := hnat_A s hs
    rw [hφA_var_eq, hPμ_var, ← hPμ] at h
    exact h
  let BφA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) := hmemA_re.toLp _
  have hBφA_ae : (BφA : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1]
      reactionDerivFactor K K' ν β
        (ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1)
        (ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2) := by
    filter_upwards [hmemA_re.coeFn_toLp] with x hx; rw [hx, hφA_re_eq]
  have hcold := ampdiagv4_cold_at ha800 hν1 hν2 hβ_asm_lt hPs1 hxc0 hxc1 hCq0 hCq_Ps
    hClam0 hCtv0 hCnat0 hCR0 hCcol0 hE_cd hR_cd
    (fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).1)
    (fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).2)
    hf_pos (fun ξ hξ => ((hW_pt_cd ξ hξ).2.contDiffAt
      (Filter.mem_of_superset (Ioi_mem_nhds hβ_asm_lt) Ioi_subset_Ici_self)).differentiableAt one_ne_zero)
    (abs_le.mpr ⟨by linarith only [hvel.1], hvel.2.1⟩) hvel.2.2.1 hEc hFc
    (fun x hx => by rw [hPE]; unfold profE ProfileC1.refE ProfileC1.refW; rw [max_eq_left hx.le])
    hPμ hμ0 hPrμ1 hE_xc hF_xc hPs_mu hlamA_le1 (by rw [hPμ, ← hPμ_lam]; exact hlamAdot_bd)
    hdiff_eig hdiff_u0 hu_xc hu'_xc hBφA_ae hnormA_re hcol_bd
  exact ⟨ha, Pr, δ, Pi_amp_dom, φ_amp_dom, Ps_var, lamA, φA, ψA,
    hδ, hPE, hPμ, hPF, hPs_var_pos, hDir, hPa_cd, hφdom_cd,
    hφdom_props,
    hPi_amp_at_β, hφdom_at_β, hactA, hlamA_lt, hφA_eig, hφA0, hψA1, hcol_bd, hcold, hR_a_riesz⟩

set_option maxHeartbeats 2000000 in
/-- **Theorem `ampdiagv4:theorem` for the pinned branch**: `|ψ_amp(φ̇_amp)| ≤ N(a)μP` for the branch of
eigenvectors with `φ_u(0) = 1`. -/
theorem amp_diag_pinned_family (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_diag : ℝ) (k_diag : ℕ), 0 ≤ C_diag ∧ ∃ β_min : ℝ, ∀ β ≥ β_min,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (δ : ℝ)
        (Pi_amp_dom : ℝ →
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] dom0Submodule ha)
        (φ_amp_dom : ℝ → dom0Submodule ha)
        (lamA : ℝ)
        (φA : (ouDomain ha).prod (ouDomain ha))
        (ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        let ℓ_amp : ℝ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ :=
          fun t => (dom0EvalU0 ha).comp (Pi_amp_dom t)
        0 < δ ∧
        Pr.E = profE K K' β ν (mZero K K' β ν) ∧
        Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        ContDiffOn ℝ 1 Pi_amp_dom (ball β δ) ∧
        ContDiffOn ℝ 1 φ_amp_dom (ball β δ) ∧
        ContDiffOn ℝ 1 ℓ_amp (ball β δ) ∧
        ℓ_amp β = ψA ∧
        (∀ t ∈ ball β δ,
          physOpDom K K' β ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) t (φ_amp_dom t) =
            (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha (φ_amp_dom t) ∧
          Pi_amp_dom t (dom0Incl ha (φ_amp_dom t)) = φ_amp_dom t ∧
          dom0EvalU0 ha (φ_amp_dom t) = 1) ∧
        φ_amp_dom β = dom0OfDom ha φA ∧
        actualLamA K K' ν N₀ β = lamA ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
          (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) φA =
          (lamA : ℂ) • (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
        ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0 = 1 ∧
        ψA (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 1 ∧
        (∀ U : (ouDomain ha).prod (ouDomain ha),
          ψA (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) U) =
            (lamA : ℂ) * ψA (U : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
        -- (1) Sharp physical diagonal amplitude connection (`ampdiagv4:connection`)
        ‖ψA (dom0Incl ha (β • deriv φ_amp_dom β))‖ ≤
          C_diag * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_diag * Pr.μ * Pstar (mZero K K' β ν).2.2.2.1 ∧
        -- (2) Exact cancellation identity `(ℓ̇_{amp,phys}) φ_amp + ψ_amp (φ̇_amp) = 0`
        (β • deriv ℓ_amp β) (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) +
          ψA (dom0Incl ha (β • deriv φ_amp_dom β)) = 0 ∧
        -- (3) Equivalent dual functional derivative bound
        ‖(β • deriv ℓ_amp β) (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
          C_diag * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_diag * Pr.μ * Pstar (mZero K K' β ν).2.2.2.1 := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨C_cold, C_col, Cq, k_cold, k_col, hCcold0, hCcol0, _, β_cold, hcold⟩ :=
    amp_cold_pinned_family hF hν1 hν2 hN₀
  obtain ⟨_, _, Kp, _, kJ, _, hKp0, _, hamp_all⟩ := ampadjv4_theorem_family hF hν1 hν2 hN₀
  obtain ⟨β_amp, hamp⟩ := hamp_all (1 / 2) (by norm_num)
  obtain ⟨β_core, hcore⟩ := core_facts hF
  obtain ⟨β_f0, hf0_all⟩ := mZero_f0 hF
  obtain ⟨β_pk, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ (ρ := 1 / 32) (by norm_num) le_rfl
    (ε := 1 / 2) (by norm_num)
  obtain ⟨A_xc, hA_xc⟩ := Filter.eventually_atTop.1
    (eventually_poly_le_exp (204 : ℝ) (1 / 3) 2 (by norm_num))
  let C_diag : ℝ := Kp * C_cold + 120 * 10 ^ 13 * Kp * C_col + 120 * Kp * C_col
  let k_diag : ℕ := max (k_cold + 65) (max (k_col + 71) (kJ + k_col + 3))
  refine ⟨C_diag, k_diag, by positivity,
    max (max (max β_cold β_amp) (max β_core β_f0)) (max β_pk (Real.exp (max 800 A_xc))),
    fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ_cold, hβ_amp⟩, hβ_core, hβ_f0⟩, hβ_pk, hβ_exp⟩ := hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβ_exp
  -- Unpack upstream theorems at `β`
  obtain ⟨ha, Pr, δ, Pi_amp_dom, φ_amp_dom, Ps, lamA, φA, ψA,
    hδ, hPE, hPμ, hPF, _, hDir, hPa_cd, hφdom_cd, hφdom_props, hPi_amp_at_β, hφdom_at_β,
    hactA, hlamA_lt, hφA_eig, hφA0, hψA1, hcol_bd, hcold_bd, hR_a_riesz⟩ := hcold β hβ_cold
  obtain ⟨ha_a, P_a, lamA_a, φA_a, ψA_a, wu_a, wv_a, h₀_a, J_a, Pd_a,
    hDA, honlyA_a, _, _, _, hDir_a, hh₀_ae, hψA_a_dec, _, _, _, hJ_bd, _,
    _, hc0_hi, _, _, _, _, _, _, _, hc0_pos, _⟩ := hamp β hβ_amp
  obtain ⟨ha_pk, Pr_pk, R_pk, _, _, lamA_pk, hPE_pk, hPμ_pk, hPF_pk, _, _, HR_pk,
    _, _, _, _, _, _, _, hlamA_pk_ex, habsA_pk, _, hSa_pk, hka_pk, honlyA_pk, _, _, _, _⟩ := hpk β hβ_pk
  obtain ⟨-, hla, -, -, -, -, hμpos, -, -⟩ := hcore β hβ_core ν hνI
  have hf0_eq : asmF K K' β ν (mZero K K' β ν) 0 = β * ν := hf0_all β hβ_f0 ν hνI
  have ha_big : max 800 A_xc ≤ (mZero K K' β ν).2.2.2.1 :=
    ((Real.le_log_iff_exp_le hβ_pos).mpr hβ_exp).trans hla
  have ha800 : 800 ≤ (mZero K K' β ν).2.2.2.1 := (le_max_left 800 A_xc).trans ha_big
  have ha_xc : A_xc ≤ (mZero K K' β ν).2.2.2.1 := (le_max_right 800 A_xc).trans ha_big
  have ha1_le : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith only [ha800]
  have hμ0 : 0 < Pr.μ := by rw [hPμ]; exact hμpos
  -- Scale bounds `a * (200 log Ps + 4) ≤ Ps`, `Ps ≤ 120 a^2 Pstar a`, `Pd_a ≤ 120 a^2 Pstar a`
  have hP_le_Pstar : ∀ P', P' * exp (-((mZero K K' β ν).2.2.2.1 / 2)) ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 →
      P' ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 * Pstar (mZero K K' β ν).2.2.2.1 := fun P' hm2 => by
    have h1 : P' ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 * exp ((mZero K K' β ν).2.2.2.1 / 2) := by
      have h := mul_le_mul_of_nonneg_right hm2 (exp_pos ((mZero K K' β ν).2.2.2.1 / 2)).le
      rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h; exact h
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (mZero K K' β ν).2.2.2.1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1_le
    calc P' ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 * (1 * exp ((mZero K K' β ν).2.2.2.1 / 2)) := by
          simpa only [one_mul] using h1
      _ ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 *
            (Real.sqrt (mZero K K' β ν).2.2.2.1 * exp ((mZero K K' β ν).2.2.2.1 / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq1 (exp_pos _).le) (by positivity)
      _ ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 * Pstar (mZero K K' β ν).2.2.2.1 :=
          mul_le_mul_of_nonneg_left (Pstar_bounds ha1_le).1 (by positivity)
  have hPs_Pstar := hP_le_Pstar Ps hDir.hm1.2
  have hPd_Pstar := hP_le_Pstar Pd_a hDir_a.hm1.2
  have hPs_xc_a : (mZero K K' β ν).2.2.2.1 * (200 * log Ps + 4) ≤ Ps := by
    have hlog_le : log Ps ≤ (mZero K K' β ν).2.2.2.1 :=
      (Real.log_le_iff_le_exp (lt_of_lt_of_le (by norm_num) (P_large hDir.ha hDir.hPa.1))).mpr hDir.hPa.2
    have h2 : (mZero K K' β ν).2.2.2.1 * (200 * log Ps + 4) ≤ 204 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 := by
      nlinarith only [hlog_le, ha1_le]
    have h3 : 204 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 ≤ exp ((mZero K K' β ν).2.2.2.1 / 3) := by
      have h := hA_xc _ ha_xc
      rwa [show 1 / 3 * (mZero K K' β ν).2.2.2.1 = (mZero K K' β ν).2.2.2.1 / 3 by ring] at h
    exact h2.trans (h3.trans hDir.hPa.1)
  -- Identify `ψA_a = ψA`!
  have hop_pk : ∀ U : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) U =
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hPE_pk.trans hPE.symm)
      (fun x => (hPF_pk x).trans (hPF x).symm) (hPμ_pk.trans hPμ.symm) U
  have hop_a : ∀ U : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le P_a.Vm P_a.Bm (P_a.Cm hν0) (P_a.Rm hν0) U =
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hDA.hPE.trans hPE.symm)
      (fun x => (hDA.hPF x).trans (hPF x).symm) (hDA.hPμ.trans hPμ.symm) U
  let ra : ℝ := 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)
  have hra0 : 0 < ra := lt_of_le_of_lt (abs_nonneg _) hlamA_lt
  have hlamA_eq_pk : lamA = lamA_pk := by
    rw [← hactA]; exact actualLamA_eq hν1 hν2.le hPE_pk hPμ_pk hPF_pk hlamA_pk_ex habsA_pk honlyA_pk
  have hlamA_a_eq_pk : lamA_a = lamA_pk := by
    obtain ⟨w_p, hw_ne, hw_eig⟩ := hlamA_pk_ex
    exact (Complex.ofReal_injective (honlyA_a w_p (lamA_pk : ℂ) hw_ne
      ((hop_a w_p).trans ((hop_pk w_p).symm.trans hw_eig))
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact habsA_pk))).symm
  have hφA_a_eq : (φA_a : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA :=
    ampparamv4_ampCol_unique ha_pk hν1 hν2 HR_pk hra0 hSa_pk hka_pk
      ((hop_pk φA_a).trans ((hop_a φA_a).symm.trans hDA.hφe))
      ((hop_pk φA).trans hφA_eig) hDA.hφ0 hφA0 (by rw [hlamA_a_eq_pk]; exact habsA_pk) hlamA_lt
  have hψA_eq : ψA = ψA_a := by
    obtain ⟨R, HR, hRd, _, _⟩ :=
      coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
    have hL_pk : coupledLin ha_pk hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) =
        coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) := LinearMap.ext hop_pk
    have hSa_Pr : sphere (0 : ℂ) ra ⊆
        nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := by
      rw [← hL_pk]; exact hSa_pk
    have hne : ∀ ζ ∈ sphere (0 : ℂ) ra, ζ - (lamA : ℂ) ≠ 0 := by
      intro ζ hζ h0; rw [sub_eq_zero] at h0; subst h0
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs] at hζ
      linarith only [hζ, hlamA_lt]
    have hψa_eig : ∀ U : (ouDomain ha).prod (ouDomain ha),
        ψA_a (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U) =
          (lamA : ℂ) * ψA_a (U : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := fun U => by
      change ψA_a (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U) = _
      rw [← hop_a U, hDA.hψe U, hlamA_a_eq_pk, ← hlamA_eq_pk]
    have hinv : ∀ g, ψA_a (rieszP R 0 ra g) = ψA_a g := fun g => by
      have hpt : EqOn (fun ζ => ψA_a (R ζ g)) (fun ζ => (ζ - (lamA : ℂ))⁻¹ • ψA_a g) (sphere 0 ra) := by
        intro ζ hζ
        have h1 := congrArg ψA_a (HR.right ζ (hSa_Pr hζ) g)
        rw [map_sub, map_smul, smul_eq_mul, hψa_eig ⟨R ζ g, HR.mem ζ (hSa_Pr hζ) g⟩] at h1
        have h2 : (ζ - (lamA : ℂ)) * ψA_a (R ζ g) = ψA_a g := by linear_combination h1
        have h3 := congrArg ((ζ - (lamA : ℂ))⁻¹ * ·) h2
        simpa only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hne ζ hζ), one_mul] using h3
      have hRc := hRd.continuousOn.mono hSa_Pr
      have hint_R : CircleIntegrable (fun ζ => R ζ g) 0 ra :=
        (hRc.clm_apply continuousOn_const).circleIntegrable hra0.le
      have hev : (∮ ζ in C(0, ra), R ζ) g = ∮ ζ in C(0, ra), R ζ g :=
        (clm_circleIntegral (ContinuousLinearMap.apply ℂ _ g) (hRc.circleIntegrable hra0.le)).symm
      unfold rieszP cInt
      simp only [smul_apply, one_smul]
      rw [map_smul, hev, ← clm_circleIntegral ψA_a hint_R, circleIntegral.integral_congr hra0.le hpt,
        circleIntegral.integral_smul_const,
        circleIntegral_sub_inv_in (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hlamA_lt),
        smul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ two_pi_I_ne, one_mul]
    apply ContinuousLinearMap.ext; intro g
    have h1 := hinv g
    rw [hR_a_riesz R HR g, map_smul, smul_eq_mul, ← hφA_a_eq, hDA.hψ1, mul_one] at h1
    exact h1
  -- Now apply `ampdiagv4_pairing_at`!
  have hpair : ‖ψA (dom0Incl ha (β • deriv φ_amp_dom β))‖ ≤
      C_diag * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_diag * Pr.μ * Pstar (mZero K K' β ν).2.2.2.1 := by
    rw [hψA_eq]
    have hh₀_ae' : (h₀_a : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1]
        fun x => ((gw ((mZero K K' β ν).2.2.2.1 / ν) x / gw (mZero K K' β ν).2.2.2.1 x *
          (asmF K K' β ν (mZero K K' β ν) x / asmF K K' β ν (mZero K K' β ν) 0) : ℝ) : ℂ) := by
      simpa only [hf0_eq] using hh₀_ae
    have hc0_bd : |(ouRep ha_a (wu_a : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re| ≤
        Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 65 := by
      rw [abs_of_pos hc0_pos]; exact hc0_hi
    have hJ_bd' : ‖J_a‖ ≤ Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ (kJ + 1) * Pr.μ * Pd_a := by
      rw [hPμ]; exact hJ_bd
    exact ampdiagv4_pairing_at ha800 hν1 hν2 hμ0 hCcold0 hCcol0 hKp0 hDir hPs_xc_a hPd_Pstar
      hPs_Pstar hh₀_ae' hψA_a_dec hc0_bd hJ_bd' hcol_bd hcold_bd
  -- Define `ℓ_amp(t) := (dom0EvalU0 ha).comp (Pi_amp_dom t)` and differentiate `ℓ_amp(t) (dom0Incl (φ_amp_dom t)) = 1`
  let H₀ := Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)
  let ℓ_amp : ℝ → H₀ →L[ℂ] ℂ :=
    fun t => (dom0EvalU0 ha).comp (Pi_amp_dom t)
  let compEval : (H₀ →L[ℂ] dom0Submodule ha) →L[ℝ] (H₀ →L[ℂ] ℂ) :=
    ({ toFun := fun T => (dom0EvalU0 ha).comp T
       map_add' := fun S T => ContinuousLinearMap.comp_add _ S T
       map_smul' := fun r T => ContinuousLinearMap.ext fun g => by
         change dom0EvalU0 ha (r • T g) = r • dom0EvalU0 ha (T g)
         exact (dom0EvalU0 ha).map_smul_of_tower r (T g) } :
      (H₀ →L[ℂ] dom0Submodule ha) →ₗ[ℝ] (H₀ →L[ℂ] ℂ)).mkContinuous
      ‖dom0EvalU0 ha‖ fun T => ContinuousLinearMap.opNorm_comp_le _ T
  have hℓ_cd : ContDiffOn ℝ 1 ℓ_amp (ball β δ) := by
    change ContDiffOn ℝ 1 (⇑compEval ∘ Pi_amp_dom) (ball β δ)
    exact compEval.contDiff.comp_contDiffOn hPa_cd
  have hℓ_at_β : ℓ_amp β = ψA := by
    apply ContinuousLinearMap.ext; intro g
    change ouRep ha (dom0Incl ha (Pi_amp_dom β g)).1 0 = ψA g
    rw [hPi_amp_at_β g, Prod.smul_fst]
    have hfm := mem_formDomain_of_ouDomain ha ⟨(φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1, (Submodule.mem_prod.mp φA.2).1⟩
    rw [ouRep_smul_of_mem ha (ψA g) hfm (smul_mem_formDomain ha (ψA g) hfm) le_rfl, hφA0, mul_one]
  have hcancel : (β • deriv ℓ_amp β) (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) +
      ψA (dom0Incl ha (β • deriv φ_amp_dom β)) = 0 := by
    have hβ_mem : β ∈ ball β δ := Metric.mem_ball_self hδ
    have hnhds : ball β δ ∈ 𝓝 β := isOpen_ball.mem_nhds hβ_mem
    have hd_ℓ : HasDerivAt ℓ_amp (deriv ℓ_amp β) β :=
      ((hℓ_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
    have hd_φ : HasDerivAt φ_amp_dom (deriv φ_amp_dom β) β :=
      ((hφdom_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
    have hd_φH : HasDerivAt (fun t => dom0Incl ha (φ_amp_dom t)) (dom0Incl ha (deriv φ_amp_dom β)) β :=
      ((dom0Incl ha).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β hd_φ
    have hd_pair := hasDerivAt_clm_apply_clm hd_ℓ hd_φH
    have hev1 : (fun t => ℓ_amp t (dom0Incl ha (φ_amp_dom t))) =ᶠ[𝓝 β] fun _ => (1 : ℂ) := by
      filter_upwards [hnhds] with t ht
      change dom0EvalU0 ha (Pi_amp_dom t (dom0Incl ha (φ_amp_dom t))) = 1
      rw [(hφdom_props t ht).2.1, (hφdom_props t ht).2.2]
    have hraw : deriv ℓ_amp β (dom0Incl ha (φ_amp_dom β)) + ℓ_amp β (dom0Incl ha (deriv φ_amp_dom β)) = 0 :=
      (hd_pair.congr_of_eventuallyEq hev1.symm).unique (hasDerivAt_const β (1 : ℂ))
    rw [hφdom_at_β, dom0Incl_dom0OfDom, hℓ_at_β] at hraw
    have h1 := congrArg (β • ·) hraw
    rw [smul_add, smul_zero] at h1
    have h2 : β • ψA (dom0Incl ha (deriv φ_amp_dom β)) = ψA (dom0Incl ha (β • deriv φ_amp_dom β)) := by
      rw [(dom0Incl ha).map_smul_of_tower, ψA.map_smul_of_tower]
    have h3 : β • deriv ℓ_amp β (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) =
        (β • deriv ℓ_amp β) (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := rfl
    rw [h2, h3] at h1
    exact h1
  have hdual_bd : ‖(β • deriv ℓ_amp β) (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
      C_diag * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_diag * Pr.μ * Pstar (mZero K K' β ν).2.2.2.1 := by
    have heq : (β • deriv ℓ_amp β) (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = -ψA (dom0Incl ha (β • deriv φ_amp_dom β)) :=
      eq_neg_of_add_eq_zero_left hcancel
    rw [heq, norm_neg]; exact hpair
  exact ⟨ha, Pr, δ, Pi_amp_dom, φ_amp_dom, lamA, φA, ψA,
    hδ, hPE, hPμ, hPF, hPa_cd, hφdom_cd, hℓ_cd, hℓ_at_β, hφdom_props, hφdom_at_β, hactA,
    hφA_eig, hφA0, hψA1,
    (fun U => by rw [hψA_eq, ← hop_a U, hDA.hψe U, hlamA_a_eq_pk, ← hlamA_eq_pk]),
    hpair, hcancel, hdual_bd⟩

end ThermoBlowup.Wave2
