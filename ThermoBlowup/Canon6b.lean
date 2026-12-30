/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Track R Item 10, Part 2 (`Canon6b.lean`):
Re-exports `ThermoBlowup.Canon6b1` (`Canon.embedDom`, `Canon.MS_in_s`, `Canon.MA_in_s`,
`Canon.mixedReactH`, `Canon.hMixedS`, `Canon.hMixedA`) and proves the rigid Rule-5 canonical
formulation of Theorem `mixedreactv4:theorem` (`paper.txt` lines 20064–20208),
`mixedreactv4_theorem_canon`.

Every existential binder in `mixedreactv4_theorem_canon` is strictly a constant (`ℝ`/`ℕ`) or a
positivity proof (`ha_s`, `ha_t`), with ZERO hypotheses on `M_t`.
-/
import ThermoBlowup.Canon6b1

open Real MeasureTheory Set Filter Topology Metric Complex
open ThermoBlowup.CentralSp ThermoBlowup.Wave2
open scoped Real ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Canon

/-! ### Section 2b: Modular Per-Mode Envelopes, Embedding, and Closing Lemmas -/

section ModePack

variable {K K' : ℝ → ℝ → ℝ}

/-- Linear decomposition of `ouRep` and `ouRepD` for `M_col = W_col - cS • φS - cA • φA`. -/
private lemma mixedreact_mode_rep_linear {at' : ℝ} (ha_t : 0 < at')
    (W_col φS φA : (ouDomain ha_t).prod (ouDomain ha_t)) (cS cA : ℂ) :
    let M_col : (ouDomain ha_t).prod (ouDomain ha_t) := W_col - cS • φS - cA • φA
    (∀ x ≥ 0, ouRep ha_t (M_col : H2 at').1 x =
      ouRep ha_t (W_col : H2 at').1 x - cS * ouRep ha_t (φS : H2 at').1 x -
        cA * ouRep ha_t (φA : H2 at').1 x) ∧
    (∀ x ≥ 0, ouRep ha_t (M_col : H2 at').2 x =
      ouRep ha_t (W_col : H2 at').2 x - cS * ouRep ha_t (φS : H2 at').2 x -
        cA * ouRep ha_t (φA : H2 at').2 x) ∧
    (∀ x ≥ 0, ouRepD ha_t (M_col : H2 at').1 x =
      ouRepD ha_t (W_col : H2 at').1 x - cS * ouRepD ha_t (φS : H2 at').1 x -
        cA * ouRepD ha_t (φA : H2 at').1 x) ∧
    (∀ x ≥ 0, ouRepD ha_t (M_col : H2 at').2 x =
      ouRepD ha_t (W_col : H2 at').2 x - cS * ouRepD ha_t (φS : H2 at').2 x -
        cA * ouRepD ha_t (φA : H2 at').2 x) := by
  intro M_col
  have hfmW1 := mem_formDomain_of_ouDomain ha_t ⟨(W_col : H2 at').1, (Submodule.mem_prod.mp W_col.2).1⟩
  have hfmW2 := mem_formDomain_of_ouDomain ha_t ⟨(W_col : H2 at').2, (Submodule.mem_prod.mp W_col.2).2⟩
  have hfmS1 := mem_formDomain_of_ouDomain ha_t ⟨(φS : H2 at').1, (Submodule.mem_prod.mp φS.2).1⟩
  have hfmS2 := mem_formDomain_of_ouDomain ha_t ⟨(φS : H2 at').2, (Submodule.mem_prod.mp φS.2).2⟩
  have hfmA1 := mem_formDomain_of_ouDomain ha_t ⟨(φA : H2 at').1, (Submodule.mem_prod.mp φA.2).1⟩
  have hfmA2 := mem_formDomain_of_ouDomain ha_t ⟨(φA : H2 at').2, (Submodule.mem_prod.mp φA.2).2⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hm1 := smul_mem_formDomain ha_t cS hfmS1
    have hm2 := smul_mem_formDomain ha_t cA hfmA1
    have hm12 := sub_mem_formDomain ha_t hfmW1 hm1
    change ouRep ha_t ((W_col : H2 at').1 - cS • (φS : H2 at').1 - cA • (φA : H2 at').1) x = _
    rw [ouRep_sub_of_mem ha_t hm12 hm2 (sub_mem_formDomain ha_t hm12 hm2) hx,
      ouRep_sub_of_mem ha_t hfmW1 hm1 hm12 hx,
      ouRep_smul_of_mem ha_t _ hfmS1 hm1 hx, ouRep_smul_of_mem ha_t _ hfmA1 hm2 hx]
  · have hm1 := smul_mem_formDomain ha_t cS hfmS2
    have hm2 := smul_mem_formDomain ha_t cA hfmA2
    have hm12 := sub_mem_formDomain ha_t hfmW2 hm1
    change ouRep ha_t ((W_col : H2 at').2 - cS • (φS : H2 at').2 - cA • (φA : H2 at').2) x = _
    rw [ouRep_sub_of_mem ha_t hm12 hm2 (sub_mem_formDomain ha_t hm12 hm2) hx,
      ouRep_sub_of_mem ha_t hfmW2 hm1 hm12 hx,
      ouRep_smul_of_mem ha_t _ hfmS2 hm1 hx, ouRep_smul_of_mem ha_t _ hfmA2 hm2 hx]
  · let w1 : ouDomain ha_t := ⟨(W_col : H2 at').1, (Submodule.mem_prod.mp W_col.2).1⟩
    let s1 : ouDomain ha_t := ⟨(φS : H2 at').1, (Submodule.mem_prod.mp φS.2).1⟩
    let a1 : ouDomain ha_t := ⟨(φA : H2 at').1, (Submodule.mem_prod.mp φA.2).1⟩
    have heq : (M_col : H2 at').1 = ((w1 + (-cS) • s1 + (-cA) • a1 : ouDomain ha_t) :
        Lp ℂ 2 (ouMeasure at')) := by
      change (W_col : H2 at').1 - cS • (φS : H2 at').1 - cA • (φA : H2 at').1 =
        (W_col : H2 at').1 + (-cS) • (φS : H2 at').1 + (-cA) • (φA : H2 at').1
      simp only [neg_smul, sub_eq_add_neg]
    rw [heq, CentralSp.ouRepD_add_of_ouDomain ha_t (w1 + (-cS) • s1) ((-cA) • a1) hx,
      CentralSp.ouRepD_add_of_ouDomain ha_t w1 ((-cS) • s1) hx,
      CentralSp.ouRepD_smul_of_ouDomain ha_t (-cS) s1 hx,
      CentralSp.ouRepD_smul_of_ouDomain ha_t (-cA) a1 hx]
    ring
  · let w2 : ouDomain ha_t := ⟨(W_col : H2 at').2, (Submodule.mem_prod.mp W_col.2).2⟩
    let s2 : ouDomain ha_t := ⟨(φS : H2 at').2, (Submodule.mem_prod.mp φS.2).2⟩
    let a2 : ouDomain ha_t := ⟨(φA : H2 at').2, (Submodule.mem_prod.mp φA.2).2⟩
    have heq : (M_col : H2 at').2 = ((w2 + (-cS) • s2 + (-cA) • a2 : ouDomain ha_t) :
        Lp ℂ 2 (ouMeasure at')) := by
      change (W_col : H2 at').2 - cS • (φS : H2 at').2 - cA • (φA : H2 at').2 =
        (W_col : H2 at').2 + (-cS) • (φS : H2 at').2 + (-cA) • (φA : H2 at').2
      simp only [neg_smul, sub_eq_add_neg]
    rw [heq, CentralSp.ouRepD_add_of_ouDomain ha_t (w2 + (-cS) • s2) ((-cA) • a2) hx,
      CentralSp.ouRepD_add_of_ouDomain ha_t w2 ((-cS) • s2) hx,
      CentralSp.ouRepD_smul_of_ouDomain ha_t (-cS) s2 hx,
      CentralSp.ouRepD_smul_of_ouDomain ha_t (-cA) a2 hx]
    ring

set_option maxHeartbeats 600000 in
/-- Realness, `X_t²` norm, `dilProd` norm, and `formNormSq` bounds for
`M_col = W_col - ψS W_col • φS - ψA W_col • φA` at `βt`. -/
private lemma mixedreact_mode_norm_dil_form
    {ν N₀ K_strip_in H_in K_s K_g C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq : ℝ}
    {k_ld k_W k_H k_sp : ℕ} {βt : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν < 1}
    {ha_t : 0 < Canon.a K K' ν βt} {Pt_dir : ℝ}
    (Et : CanonCentralEnvAt K K' (ν := ν) (N₀ := N₀) (K_strip := K_strip_in) (H := H_in)
      K_s K_g C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq
      k_ld k_W k_H k_sp βt hν1 hν2 ha_t Pt_dir)
    (hKs100 : 100 ≤ K_s) (hKg100 : 100 ≤ K_g) (hKg_s : K_s + 200 * (max (H_in + 5) 9 + 7) ≤ K_g)
    (hKg_50 : 50 * (max (H_in + 5) 9 + 11) ≤ K_g) (hHin6 : 6 ≤ H_in)
    (hCW0 : 0 ≤ C_W) (hCh0 : 0 ≤ C_h) (hCsp0 : 0 ≤ C_sp)
    (hNmode0 : 0 ≤ N_mode) (hND0 : 0 ≤ N_D) (hKN0 : 0 ≤ KN)
    {C_φv C_ef C_mdil C_lam B_0 : ℝ} {k_0 : ℕ}
    (hCφv_def : C_φv = KN + 1 + N_mode + 3 * C_h + 1)
    (hCef_def : C_ef = 500 * (K_g + 100) * C_φv)
    (hCmdil_def : C_mdil = 2 * N_D + 2 * C_h + 1)
    (hB0_def : B_0 =
      max (C_W + 2 * C_W * C_W * C_φv)
        (max (4 * (C_H + 2 * C_W * C_W * (2 * C_h * (C_lam + 1))))
          (max (4 * (C_sp + 2 * C_W * C_W * C_ef + 1))
            (C_sp + 2 * C_W * C_W * C_mdil))) + 1)
    (hk0_def : k_0 = max (max k_W (max k_H k_sp)) (2 * k_W + 26))
    (W_col : (ouDomain ha_t).prod (ouDomain ha_t))
    (hW_star : star (W_col : H2 (Canon.a K K' ν βt)) = W_col)
    (hW_n : ‖(W_col : H2 (Canon.a K K' ν βt))‖ ≤ C_W * (Canon.a K K' ν βt + 1) ^ k_W)
    (hW_sp : √(formNormSq ha_t (W_col : H2 (Canon.a K K' ν βt)).1) +
        √(formNormSq ha_t (W_col : H2 (Canon.a K K' ν βt)).2) +
        ‖dilOp ha_t ⟨(W_col : H2 (Canon.a K K' ν βt)).1, (Submodule.mem_prod.mp W_col.2).1⟩‖ +
        ‖dilOp ha_t ⟨(W_col : H2 (Canon.a K K' ν βt)).2, (Submodule.mem_prod.mp W_col.2).2⟩‖ ≤
          C_sp * (Canon.a K K' ν βt + 1) ^ k_sp) :
    let at' := Canon.a K K' ν βt
    let φS := Canon.phiS K K' ν βt hν1 hν2.le ha_t
    let φA := Canon.phiA K K' ν βt hν1 hν2.le ha_t
    let ψS := Canon.psiS K K' ν βt hν1 hν2.le ha_t
    let ψA := Canon.psiA K K' ν βt hν1 hν2.le ha_t
    let M_col : (ouDomain ha_t).prod (ouDomain ha_t) :=
      W_col - ψS (W_col : H2 at') • φS - ψA (W_col : H2 at') • φA
    let N_t : ℝ := B_0 * (at' + 1) ^ k_0
    star (M_col : H2 at') = M_col ∧
    ‖(M_col : H2 at')‖ ≤ N_t ∧
    ‖dilProd ha_t M_col‖ ≤ N_t ∧
    √(formNormSq ha_t (M_col : H2 at').1 + 1) ≤ N_t ∧
    √(formNormSq ha_t (M_col : H2 at').2 + 1) ≤ N_t := by
  intro at' φS φA ψS ψA M_col N_t
  have hat1_ge : 1 ≤ at' + 1 := by linarith only [Et.ha800]
  have hCφv0 : 0 ≤ C_φv := by rw [hCφv_def]; linarith only [hKN0, hNmode0, hCh0]
  have hCef0 : 0 ≤ C_ef := by rw [hCef_def]; positivity
  have hCmdil0 : 0 ≤ C_mdil := by rw [hCmdil_def]; linarith only [hND0, hCh0]
  have hkW_le : k_W ≤ k_0 := by rw [hk0_def]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hksp_le : k_sp ≤ k_0 := by rw [hk0_def]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hk2W26_le : 2 * k_W + 26 ≤ k_0 := by rw [hk0_def]; exact le_max_right _ _
  have hk2W24_le : 2 * k_W + 24 ≤ k_0 := by omega
  have hk2W22_le : 2 * k_W + 22 ≤ k_0 := by omega
  have hB0_v : C_W + 2 * C_W * C_W * C_φv ≤ B_0 := by
    rw [hB0_def]; exact le_add_of_le_of_nonneg (le_max_left _ _) zero_le_one
  have hB0_ef : 4 * (C_sp + 2 * C_W * C_W * C_ef + 1) ≤ B_0 := by
    rw [hB0_def]
    exact le_add_of_le_of_nonneg (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) zero_le_one
  have hB0_dil : C_sp + 2 * C_W * C_W * C_mdil ≤ B_0 := by
    rw [hB0_def]
    exact le_add_of_le_of_nonneg (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) zero_le_one
  have hcS_conj : conj (ψS (W_col : H2 at')) = ψS (W_col : H2 at') := by rw [← Et.hψS_real, hW_star]
  have hcA_conj : conj (ψA (W_col : H2 at')) = ψA (W_col : H2 at') := by rw [← Et.hψA_real, hW_star]
  have hM_star : star (M_col : H2 at') = M_col := by
    change star ((W_col : H2 at') - ψS (W_col : H2 at') • (φS : H2 at') -
      ψA (W_col : H2 at') • (φA : H2 at')) = _
    rw [sub_eq_add_neg, sub_eq_add_neg, Prod_Lp_star_add, Prod_Lp_star_add,
      Prod_Lp_star_neg, Prod_Lp_star_neg, Prod_Lp_star_smul, Prod_Lp_star_smul,
      hW_star, Et.hφS_star, Et.hφA_star, hcS_conj, hcA_conj, ← sub_eq_add_neg, ← sub_eq_add_neg]; rfl
  have hcS_bd : ‖ψS (W_col : H2 at')‖ ≤ C_W * C_W * (at' + 1) ^ (2 * k_W) := by
    calc ‖ψS (W_col : H2 at')‖ ≤ ‖ψS‖ * ‖(W_col : H2 at')‖ := ψS.le_opNorm _
      _ ≤ (C_W * (at' + 1) ^ k_W) * (C_W * (at' + 1) ^ k_W) := mul_le_mul Et.hψS_n hW_n (norm_nonneg _) (by positivity)
      _ = C_W * C_W * (at' + 1) ^ (2 * k_W) := by
          rw [two_mul, pow_add]; generalize (at' + 1) ^ k_W = PW; ring
  have hcA_bd : ‖ψA (W_col : H2 at')‖ ≤ C_W * C_W * (at' + 1) ^ (2 * k_W) := by
    calc ‖ψA (W_col : H2 at')‖ ≤ ‖ψA‖ * ‖(W_col : H2 at')‖ := ψA.le_opNorm _
      _ ≤ (C_W * (at' + 1) ^ k_W) * (C_W * (at' + 1) ^ k_W) := mul_le_mul Et.hψA_n hW_n (norm_nonneg _) (by positivity)
      _ = C_W * C_W * (at' + 1) ^ (2 * k_W) := by
          rw [two_mul, pow_add]; generalize (at' + 1) ^ k_W = PW; ring
  have hpack_v : C_W * (at' + 1) ^ k_W + 2 * (C_W * C_W * (at' + 1) ^ (2 * k_W)) * (C_φv * (at' + 1) ^ 22) ≤ N_t := by
    have hpW : (at' + 1) ^ k_W ≤ (at' + 1) ^ k_0 := pow_le_pow_right₀ hat1_ge hkW_le
    have hp22 : (at' + 1) ^ (2 * k_W + 22) ≤ (at' + 1) ^ k_0 := pow_le_pow_right₀ hat1_ge hk2W22_le
    have hrew : 2 * (C_W * C_W * (at' + 1) ^ (2 * k_W)) * (C_φv * (at' + 1) ^ 22) =
        (2 * C_W * C_W * C_φv) * (at' + 1) ^ (2 * k_W + 22) := by
      rw [pow_add]; generalize (at' + 1) ^ (2 * k_W) = P1; generalize (at' + 1) ^ 22 = P2; ring
    rw [hrew]
    have h1 := mul_le_mul_of_nonneg_left hpW hCW0
    have h2 := mul_le_mul_of_nonneg_left hp22 (show 0 ≤ 2 * C_W * C_W * C_φv by positivity)
    have h3 := mul_le_mul_of_nonneg_right hB0_v (pow_nonneg (show 0 ≤ at' + 1 by positivity) k_0)
    dsimp only [N_t]
    generalize (at' + 1) ^ k_W = PW at h1 ⊢
    generalize (at' + 1) ^ (2 * k_W + 22) = P22 at h2 ⊢
    generalize (at' + 1) ^ k_0 = P0 at h1 h2 h3 ⊢
    linarith only [h1, h2, h3]
  -- 1. `X_t²` norm bound
  have hM_norm_t : ‖(M_col : H2 at')‖ ≤ N_t := by
    have hφ_le : ∀ φ : (ouDomain ha_t).prod (ouDomain ha_t),
        ‖(φ : H2 at')‖ ≤ (KN + 1) * (at' + 1) ^ 2 → ‖(φ : H2 at')‖ ≤ C_φv * (at' + 1) ^ 22 := fun φ h =>
      h.trans (mul_le_mul (by rw [hCφv_def]; linarith only [hNmode0, hCh0])
        (pow_le_pow_right₀ hat1_ge (by norm_num)) (by positivity) hCφv0)
    have htri : ‖(M_col : H2 at')‖ ≤ ‖(W_col : H2 at')‖ +
        ‖ψS (W_col : H2 at')‖ * ‖(φS : H2 at')‖ + ‖ψA (W_col : H2 at')‖ * ‖(φA : H2 at')‖ := by
      have h1 := norm_sub_le ((W_col : H2 at') - ψS (W_col : H2 at') • (φS : H2 at')) (ψA (W_col : H2 at') • (φA : H2 at'))
      have h2 := norm_sub_le (W_col : H2 at') (ψS (W_col : H2 at') • (φS : H2 at'))
      rw [norm_smul] at h1 h2
      change ‖(W_col : H2 at') - ψS (W_col : H2 at') • (φS : H2 at') - ψA (W_col : H2 at') • (φA : H2 at')‖ ≤ _
      linarith only [h1, h2]
    have hS1 := mul_le_mul hcS_bd (hφ_le φS Et.hφS_n) (norm_nonneg _) (by positivity)
    have hA1 := mul_le_mul hcA_bd (hφ_le φA Et.hφA_n) (norm_nonneg _) (by positivity)
    generalize (at' + 1) ^ 22 = P22 at hS1 hA1 hpack_v
    generalize (at' + 1) ^ (2 * k_W) = P2W at hS1 hA1 hpack_v
    generalize (at' + 1) ^ k_W = PW at hW_n hpack_v
    generalize N_t = Nt at hpack_v ⊢
    linarith only [htri, hW_n, hS1, hA1, hpack_v]
  -- 2. `dilProd ha_t` norm bound
  have hM_dil_t : ‖dilProd ha_t M_col‖ ≤ N_t := by
    have hdil_lin : dilProd ha_t M_col = dilProd ha_t W_col -
        ψS (W_col : H2 at') • dilProd ha_t φS - ψA (W_col : H2 at') • dilProd ha_t φA := by
      change (dilProd ha_t) (W_col - ψS (W_col : H2 at') • φS - ψA (W_col : H2 at') • φA) = _
      rw [map_sub, map_sub, map_smul, map_smul]
    have hW_d : ‖dilProd ha_t W_col‖ ≤ C_sp * (at' + 1) ^ k_sp := by
      rw [Prod.norm_def]
      exact max_le
        (by change ‖dilOp ha_t ⟨(W_col : H2 at').1, (Submodule.mem_prod.mp W_col.2).1⟩‖ ≤ _
            linarith only [hW_sp, Real.sqrt_nonneg (formNormSq ha_t (W_col : H2 at').1),
              Real.sqrt_nonneg (formNormSq ha_t (W_col : H2 at').2),
              norm_nonneg (dilOp ha_t ⟨(W_col : H2 at').2, (Submodule.mem_prod.mp W_col.2).2⟩)])
        (by change ‖dilOp ha_t ⟨(W_col : H2 at').2, (Submodule.mem_prod.mp W_col.2).2⟩‖ ≤ _
            linarith only [hW_sp, Real.sqrt_nonneg (formNormSq ha_t (W_col : H2 at').1),
              Real.sqrt_nonneg (formNormSq ha_t (W_col : H2 at').2),
              norm_nonneg (dilOp ha_t ⟨(W_col : H2 at').1, (Submodule.mem_prod.mp W_col.2).1⟩)])
    have hφS_d : ‖dilProd ha_t φS‖ ≤ C_mdil * (at' + 1) ^ 24 := by
      rw [Prod.norm_def, hCmdil_def]; exact max_le Et.hφS_dil.1 Et.hφS_dil.2
    have hφA_d : ‖dilProd ha_t φA‖ ≤ C_mdil * (at' + 1) ^ 24 := by
      rw [Prod.norm_def, hCmdil_def]; exact max_le Et.hφA_dil.1 Et.hφA_dil.2
    have htri : ‖dilProd ha_t M_col‖ ≤ ‖dilProd ha_t W_col‖ +
        ‖ψS (W_col : H2 at')‖ * ‖dilProd ha_t φS‖ + ‖ψA (W_col : H2 at')‖ * ‖dilProd ha_t φA‖ := by
      rw [hdil_lin]
      have h1 := norm_sub_le (dilProd ha_t W_col - ψS (W_col : H2 at') • dilProd ha_t φS)
        (ψA (W_col : H2 at') • dilProd ha_t φA)
      have h2 := norm_sub_le (dilProd ha_t W_col) (ψS (W_col : H2 at') • dilProd ha_t φS)
      rw [norm_smul] at h1 h2; linarith only [h1, h2]
    have hpsp : (at' + 1) ^ k_sp ≤ (at' + 1) ^ k_0 := pow_le_pow_right₀ hat1_ge hksp_le
    have hp24 : (at' + 1) ^ (2 * k_W + 24) ≤ (at' + 1) ^ k_0 := pow_le_pow_right₀ hat1_ge hk2W24_le
    have hS1 : ‖ψS (W_col : H2 at')‖ * ‖dilProd ha_t φS‖ ≤ C_W * C_W * C_mdil * (at' + 1) ^ (2 * k_W + 24) := by
      calc ‖ψS (W_col : H2 at')‖ * ‖dilProd ha_t φS‖
          ≤ (C_W * C_W * (at' + 1) ^ (2 * k_W)) * (C_mdil * (at' + 1) ^ 24) :=
            mul_le_mul hcS_bd hφS_d (norm_nonneg _) (by positivity)
        _ = C_W * C_W * C_mdil * (at' + 1) ^ (2 * k_W + 24) := by
            rw [pow_add]; generalize (at' + 1) ^ (2 * k_W) = P1; generalize (at' + 1) ^ 24 = P2; ring
    have hA1 : ‖ψA (W_col : H2 at')‖ * ‖dilProd ha_t φA‖ ≤ C_W * C_W * C_mdil * (at' + 1) ^ (2 * k_W + 24) := by
      calc ‖ψA (W_col : H2 at')‖ * ‖dilProd ha_t φA‖
          ≤ (C_W * C_W * (at' + 1) ^ (2 * k_W)) * (C_mdil * (at' + 1) ^ 24) :=
            mul_le_mul hcA_bd hφA_d (norm_nonneg _) (by positivity)
        _ = C_W * C_W * C_mdil * (at' + 1) ^ (2 * k_W + 24) := by
            rw [pow_add]; generalize (at' + 1) ^ (2 * k_W) = P1; generalize (at' + 1) ^ 24 = P2; ring
    have hsum : C_sp * (at' + 1) ^ k_sp + 2 * (C_W * C_W * C_mdil * (at' + 1) ^ (2 * k_W + 24)) ≤ N_t := by
      have h1 := mul_le_mul_of_nonneg_left hpsp hCsp0
      have h2 := mul_le_mul_of_nonneg_left hp24 (show 0 ≤ 2 * C_W * C_W * C_mdil by positivity)
      have h3 := mul_le_mul_of_nonneg_right hB0_dil (pow_nonneg (show 0 ≤ at' + 1 by positivity) k_0)
      dsimp only [N_t]
      generalize (at' + 1) ^ k_sp = Psp at h1 ⊢
      generalize (at' + 1) ^ (2 * k_W + 24) = P24 at h2 ⊢
      generalize (at' + 1) ^ k_0 = P0 at h1 h2 h3 ⊢
      linarith only [h1, h2, h3]
    generalize (at' + 1) ^ (2 * k_W + 24) = P24 at hS1 hA1 hsum
    generalize (at' + 1) ^ k_sp = Psp at hW_d hsum
    generalize N_t = Nt at hsum ⊢
    linarith only [htri, hW_d, hS1, hA1, hsum]
  -- 3. `formNormSq` bounds
  obtain ⟨hD_φS1, hD_φS2, hD_φA1, hD_φA2⟩ :=
    eigen_formNormSq_of_bundle Et hKs100 hKg100 hKg_s hKg_50 hHin6 hKN0 hNmode0 hCh0
  have hEeig_eq : 500 ^ 2 * (K_g + 100) ^ 2 * (at' + 1) ^ 4 *
      ((KN + 1 + N_mode + 3 * C_h + 1) * (at' + 1) ^ 22) ^ 2 = (C_ef * (at' + 1) ^ 24) ^ 2 := by
    rw [hCef_def, hCφv_def]
    calc 500 ^ 2 * (K_g + 100) ^ 2 * (at' + 1) ^ 4 *
            ((KN + 1 + N_mode + 3 * C_h + 1) * (at' + 1) ^ 22) ^ 2
        = 500 ^ 2 * (K_g + 100) ^ 2 * (KN + 1 + N_mode + 3 * C_h + 1) ^ 2 *
            ((at' + 1) ^ 4 * ((at' + 1) ^ 22) ^ 2) := by
            rw [mul_pow]
            generalize (at' + 1) ^ 4 = A4
            generalize ((at' + 1) ^ 22) ^ 2 = A44
            generalize (KN + 1 + N_mode + 3 * C_h + 1) ^ 2 = S2
            generalize (K_g + 100) ^ 2 = G2
            ring
      _ = (500 * (K_g + 100) * (KN + 1 + N_mode + 3 * C_h + 1)) ^ 2 * ((at' + 1) ^ 24) ^ 2 := by
            congr 1
            · rw [mul_pow, mul_pow]
            · rw [← pow_mul, ← pow_mul, ← pow_add]
      _ = (500 * (K_g + 100) * (KN + 1 + N_mode + 3 * C_h + 1) * (at' + 1) ^ 24) ^ 2 :=
            (mul_pow _ _ 2).symm
  rw [hEeig_eq] at hD_φS1 hD_φS2 hD_φA1 hD_φA2
  have hfmW1 := mem_formDomain_of_ouDomain ha_t ⟨(W_col : H2 at').1, (Submodule.mem_prod.mp W_col.2).1⟩
  have hfmW2 := mem_formDomain_of_ouDomain ha_t ⟨(W_col : H2 at').2, (Submodule.mem_prod.mp W_col.2).2⟩
  have hfmS1 := mem_formDomain_of_ouDomain ha_t ⟨(φS : H2 at').1, (Submodule.mem_prod.mp φS.2).1⟩
  have hfmS2 := mem_formDomain_of_ouDomain ha_t ⟨(φS : H2 at').2, (Submodule.mem_prod.mp φS.2).2⟩
  have hfmA1 := mem_formDomain_of_ouDomain ha_t ⟨(φA : H2 at').1, (Submodule.mem_prod.mp φA.2).1⟩
  have hfmA2 := mem_formDomain_of_ouDomain ha_t ⟨(φA : H2 at').2, (Submodule.mem_prod.mp φA.2).2⟩
  have hD_pack : ∀ (uW uS uA : Lp ℂ 2 (ouMeasure at')),
      uW ∈ formDomain ha_t → uS ∈ formDomain ha_t → uA ∈ formDomain ha_t →
      √(formNormSq ha_t uW) ≤ C_sp * (at' + 1) ^ k_sp →
      formNormSq ha_t uS ≤ (C_ef * (at' + 1) ^ 24) ^ 2 →
      formNormSq ha_t uA ≤ (C_ef * (at' + 1) ^ 24) ^ 2 →
      √(formNormSq ha_t (uW - ψS (W_col : H2 at') • uS - ψA (W_col : H2 at') • uA) + 1) ≤ N_t := by
    intro uW uS uA huW huS huA hDW hDS hDA
    have hm1 := smul_mem_formDomain ha_t (ψS (W_col : H2 at')) huS
    have hm2 := smul_mem_formDomain ha_t (ψA (W_col : H2 at')) huA
    have h1 := formNormSq_sub_le ha_t (sub_mem_formDomain ha_t huW hm1) hm2
    have h2 := formNormSq_sub_le ha_t huW hm1
    rw [formNormSq_smul] at h1 h2
    have hDW2 : formNormSq ha_t uW ≤ (C_sp * (at' + 1) ^ k_sp) ^ 2 := by
      have hnn : 0 ≤ formNormSq ha_t uW := tsum_nonneg fun n => by positivity
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hDW 2
      rwa [Real.sq_sqrt hnn] at this
    have hS2 : ‖ψS (W_col : H2 at')‖ ^ 2 * formNormSq ha_t uS ≤ (C_W * C_W * C_ef * (at' + 1) ^ (2 * k_W + 24)) ^ 2 := by
      calc ‖ψS (W_col : H2 at')‖ ^ 2 * formNormSq ha_t uS
          ≤ (C_W * C_W * (at' + 1) ^ (2 * k_W)) ^ 2 * (C_ef * (at' + 1) ^ 24) ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hcS_bd 2) hDS (tsum_nonneg fun n => by positivity) (by positivity)
        _ = (C_W * C_W * C_ef * (at' + 1) ^ (2 * k_W + 24)) ^ 2 := by
            rw [← mul_pow]; congr 1; rw [pow_add]
            generalize (at' + 1) ^ (2 * k_W) = P1; generalize (at' + 1) ^ 24 = P2; ring
    have hA2 : ‖ψA (W_col : H2 at')‖ ^ 2 * formNormSq ha_t uA ≤ (C_W * C_W * C_ef * (at' + 1) ^ (2 * k_W + 24)) ^ 2 := by
      calc ‖ψA (W_col : H2 at')‖ ^ 2 * formNormSq ha_t uA
          ≤ (C_W * C_W * (at' + 1) ^ (2 * k_W)) ^ 2 * (C_ef * (at' + 1) ^ 24) ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hcA_bd 2) hDA (tsum_nonneg fun n => by positivity) (by positivity)
        _ = (C_W * C_W * C_ef * (at' + 1) ^ (2 * k_W + 24)) ^ 2 := by
            rw [← mul_pow]; congr 1; rw [pow_add]
            generalize (at' + 1) ^ (2 * k_W) = P1; generalize (at' + 1) ^ 24 = P2; ring
    have hpsp : (at' + 1) ^ k_sp ≤ (at' + 1) ^ k_0 := pow_le_pow_right₀ hat1_ge hksp_le
    have hp24 : (at' + 1) ^ (2 * k_W + 24) ≤ (at' + 1) ^ k_0 := pow_le_pow_right₀ hat1_ge hk2W24_le
    have h1_le : (1 : ℝ) ≤ (at' + 1) ^ k_0 := one_le_pow₀ hat1_ge
    let A_t : ℝ := C_sp * (at' + 1) ^ k_sp
    let B_t : ℝ := C_W * C_W * C_ef * (at' + 1) ^ (2 * k_W + 24)
    have hsq : formNormSq ha_t (uW - ψS (W_col : H2 at') • uS - ψA (W_col : H2 at') • uA) + 1 ≤
        (4 * (A_t + 2 * B_t + 1)) ^ 2 := by
      have hAt0 : 0 ≤ A_t := by positivity
      have hBt0 : 0 ≤ B_t := by positivity
      have hDW2' : formNormSq ha_t uW ≤ A_t ^ 2 := hDW2
      have hS2' : ‖ψS (W_col : H2 at')‖ ^ 2 * formNormSq ha_t uS ≤ B_t ^ 2 := hS2
      have hA2' : ‖ψA (W_col : H2 at')‖ ^ 2 * formNormSq ha_t uA ≤ B_t ^ 2 := hA2
      generalize A_t = Av at hDW2' hAt0 ⊢
      generalize B_t = Bv at hS2' hA2' hBt0 ⊢
      nlinarith only [h1, h2, hDW2', hS2', hA2', hAt0, hBt0]
    have hlin : 4 * (A_t + 2 * B_t + 1) ≤ N_t := by
      have h1' := mul_le_mul_of_nonneg_left hpsp hCsp0
      have h2' := mul_le_mul_of_nonneg_left hp24 (show 0 ≤ 2 * C_W * C_W * C_ef by positivity)
      have h3' := mul_le_mul_of_nonneg_right hB0_ef (pow_nonneg (show 0 ≤ at' + 1 by positivity) k_0)
      dsimp only [A_t, B_t, N_t]
      generalize (at' + 1) ^ k_sp = Psp at h1' ⊢
      generalize (at' + 1) ^ (2 * k_W + 24) = P24 at h2' ⊢
      generalize (at' + 1) ^ k_0 = P0 at h1' h2' h1_le h3' ⊢
      linarith only [h1', h2', h1_le, h3']
    exact (Real.sqrt_le_sqrt hsq).trans ((Real.sqrt_sq (by positivity)).le.trans hlin)
  have hM_form1 : √(formNormSq ha_t (M_col : H2 at').1 + 1) ≤ N_t :=
    hD_pack _ _ _ hfmW1 hfmS1 hfmA1
      (by linarith only [hW_sp, Real.sqrt_nonneg (formNormSq ha_t (W_col : H2 at').2),
          norm_nonneg (dilOp ha_t ⟨(W_col : H2 at').1, (Submodule.mem_prod.mp W_col.2).1⟩),
          norm_nonneg (dilOp ha_t ⟨(W_col : H2 at').2, (Submodule.mem_prod.mp W_col.2).2⟩)])
      hD_φS1 hD_φA1
  have hM_form2 : √(formNormSq ha_t (M_col : H2 at').2 + 1) ≤ N_t :=
    hD_pack _ _ _ hfmW2 hfmS2 hfmA2
      (by linarith only [hW_sp, Real.sqrt_nonneg (formNormSq ha_t (W_col : H2 at').1),
          norm_nonneg (dilOp ha_t ⟨(W_col : H2 at').1, (Submodule.mem_prod.mp W_col.2).1⟩),
          norm_nonneg (dilOp ha_t ⟨(W_col : H2 at').2, (Submodule.mem_prod.mp W_col.2).2⟩)])
      hD_φS2 hD_φA2
  exact ⟨hM_star, hM_norm_t, hM_dil_t, hM_form1, hM_form2⟩

set_option maxHeartbeats 400000 in
/-- Strip bound on `-(K_s log Pt_dir) ≤ η ≤ K_g log Pt_dir` for
`M_col = W_col - ψS W_col • φS - ψA W_col • φA`. -/
private lemma mixedreact_mode_strip
    {ν N₀ K_strip_in H_in K_s K_g C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq : ℝ}
    {k_ld k_W k_H k_sp : ℕ} {βt : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν < 1}
    {ha_t : 0 < Canon.a K K' ν βt} {Pt_dir : ℝ}
    (Et : CanonCentralEnvAt K K' (ν := ν) (N₀ := N₀) (K_strip := K_strip_in) (H := H_in)
      K_s K_g C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq
      k_ld k_W k_H k_sp βt hν1 hν2 ha_t Pt_dir)
    (hHin6 : 6 ≤ H_in)
    (hCW0 : 0 ≤ C_W) (hCh0 : 0 ≤ C_h) (hNmode0 : 0 ≤ N_mode) (hKN0 : 0 ≤ KN)
    {C_φv C_ef C_mdil C_lam B_0 : ℝ} {k_0 : ℕ}
    (hCφv_def : C_φv = KN + 1 + N_mode + 3 * C_h + 1)
    (hB0_def : B_0 =
      max (C_W + 2 * C_W * C_W * C_φv)
        (max (4 * (C_H + 2 * C_W * C_W * (2 * C_h * (C_lam + 1))))
          (max (4 * (C_sp + 2 * C_W * C_W * C_ef + 1))
            (C_sp + 2 * C_W * C_W * C_mdil))) + 1)
    (hk0_def : k_0 = max (max k_W (max k_H k_sp)) (2 * k_W + 26))
    (W_col : (ouDomain ha_t).prod (ouDomain ha_t))
    (hW_n : ‖(W_col : H2 (Canon.a K K' ν βt))‖ ≤ C_W * (Canon.a K K' ν βt + 1) ^ k_W)
    (hW_strip : ∀ η : ℝ, |η| ≤ K_g * Real.log Pt_dir →
      ‖ouRep ha_t (W_col : H2 (Canon.a K K' ν βt)).1 (xof Pt_dir innerC0 η)‖ +
      ‖ouRep ha_t (W_col : H2 (Canon.a K K' ν βt)).2 (xof Pt_dir innerC0 η)‖ ≤
        C_W * (Canon.a K K' ν βt + 1) ^ k_W) :
    let at' := Canon.a K K' ν βt
    let φS := Canon.phiS K K' ν βt hν1 hν2.le ha_t
    let φA := Canon.phiA K K' ν βt hν1 hν2.le ha_t
    let ψS := Canon.psiS K K' ν βt hν1 hν2.le ha_t
    let ψA := Canon.psiA K K' ν βt hν1 hν2.le ha_t
    let M_col : (ouDomain ha_t).prod (ouDomain ha_t) :=
      W_col - ψS (W_col : H2 at') • φS - ψA (W_col : H2 at') • φA
    let N_t : ℝ := B_0 * (at' + 1) ^ k_0
    ∀ η : ℝ, |η| ≤ K_g * Real.log Pt_dir → -(K_s * Real.log Pt_dir) ≤ η →
      ‖ouRep ha_t (M_col : H2 at').1 (xof Pt_dir innerC0 η)‖ ≤ N_t ∧
      ‖ouRep ha_t (M_col : H2 at').2 (xof Pt_dir innerC0 η)‖ ≤ N_t := by
  intro at' φS φA ψS ψA M_col N_t η hη hη_lo
  have hat1_ge : 1 ≤ at' + 1 := by linarith only [Et.ha800]
  have hPtdir100 : 100 ≤ Pt_dir := Et.hPs100.trans Et.hPs_le_dir
  have hPtdir0 : 0 < Pt_dir := by linarith only [hPtdir100]
  have hCφv0 : 0 ≤ C_φv := by rw [hCφv_def]; linarith only [hKN0, hNmode0, hCh0]
  have hkW_le : k_W ≤ k_0 := by rw [hk0_def]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hk2W26_le : 2 * k_W + 26 ≤ k_0 := by rw [hk0_def]; exact le_max_right _ _
  have hk2W22_le : 2 * k_W + 22 ≤ k_0 := by omega
  have hB0_v : C_W + 2 * C_W * C_W * C_φv ≤ B_0 := by
    rw [hB0_def]; exact le_add_of_le_of_nonneg (le_max_left _ _) zero_le_one
  have hcS_bd : ‖ψS (W_col : H2 at')‖ ≤ C_W * C_W * (at' + 1) ^ (2 * k_W) := by
    calc ‖ψS (W_col : H2 at')‖ ≤ ‖ψS‖ * ‖(W_col : H2 at')‖ := ψS.le_opNorm _
      _ ≤ (C_W * (at' + 1) ^ k_W) * (C_W * (at' + 1) ^ k_W) := mul_le_mul Et.hψS_n hW_n (norm_nonneg _) (by positivity)
      _ = C_W * C_W * (at' + 1) ^ (2 * k_W) := by
          rw [two_mul, pow_add]; generalize (at' + 1) ^ k_W = PW; ring
  have hcA_bd : ‖ψA (W_col : H2 at')‖ ≤ C_W * C_W * (at' + 1) ^ (2 * k_W) := by
    calc ‖ψA (W_col : H2 at')‖ ≤ ‖ψA‖ * ‖(W_col : H2 at')‖ := ψA.le_opNorm _
      _ ≤ (C_W * (at' + 1) ^ k_W) * (C_W * (at' + 1) ^ k_W) := mul_le_mul Et.hψA_n hW_n (norm_nonneg _) (by positivity)
      _ = C_W * C_W * (at' + 1) ^ (2 * k_W) := by
          rw [two_mul, pow_add]; generalize (at' + 1) ^ k_W = PW; ring
  have hpack_v : C_W * (at' + 1) ^ k_W + 2 * (C_W * C_W * (at' + 1) ^ (2 * k_W)) * (C_φv * (at' + 1) ^ 22) ≤ N_t := by
    have hpW : (at' + 1) ^ k_W ≤ (at' + 1) ^ k_0 := pow_le_pow_right₀ hat1_ge hkW_le
    have hp22 : (at' + 1) ^ (2 * k_W + 22) ≤ (at' + 1) ^ k_0 := pow_le_pow_right₀ hat1_ge hk2W22_le
    have hrew : 2 * (C_W * C_W * (at' + 1) ^ (2 * k_W)) * (C_φv * (at' + 1) ^ 22) =
        (2 * C_W * C_W * C_φv) * (at' + 1) ^ (2 * k_W + 22) := by
      rw [pow_add]; generalize (at' + 1) ^ (2 * k_W) = P1; generalize (at' + 1) ^ 22 = P2; ring
    rw [hrew]
    have h1 := mul_le_mul_of_nonneg_left hpW hCW0
    have h2 := mul_le_mul_of_nonneg_left hp22 (show 0 ≤ 2 * C_W * C_W * C_φv by positivity)
    have h3 := mul_le_mul_of_nonneg_right hB0_v (pow_nonneg (show 0 ≤ at' + 1 by positivity) k_0)
    dsimp only [N_t]
    generalize (at' + 1) ^ k_W = PW at h1 ⊢
    generalize (at' + 1) ^ (2 * k_W + 22) = P22 at h2 ⊢
    generalize (at' + 1) ^ k_0 = P0 at h1 h2 h3 ⊢
    linarith only [h1, h2, h3]
  obtain ⟨hrepM1, hrepM2, _, _⟩ := mixedreact_mode_rep_linear ha_t W_col φS φA (ψS (W_col : H2 at')) (ψA (W_col : H2 at'))
  let x := xof Pt_dir innerC0 η
  have hx_le_xg : x ≤ xof Pt_dir innerC0 (K_g * Real.log Pt_dir) := by
    dsimp only [x, xof]
    have h1 := (abs_le.mp hη).2
    have := div_le_div_of_nonneg_right (show η - innerC0 ≤ K_g * Real.log Pt_dir - innerC0 by linarith only [h1]) hPtdir0.le
    linarith only [this]
  have hx0 : 0 ≤ x := by
    rcases le_or_gt η (-(100 * Real.log Pt_dir)) with hle | hgt
    · have hc0 := innerC0_bounds
      have h1 : xof Pt_dir innerC0 (K_g * Real.log Pt_dir) ≤ 3 / 2 := Et.hP_xh32
      unfold xof at h1
      have h2 : K_g * Real.log Pt_dir - innerC0 ≤ Pt_dir / 2 := by
        have := (div_le_iff₀ hPtdir0).mp (by linarith only [h1] : (K_g * Real.log Pt_dir - innerC0) / Pt_dir ≤ 1 / 2)
        linarith only [this]
      have hnum : -(Pt_dir) ≤ η - innerC0 := by
        have h3 : -η ≤ K_g * Real.log Pt_dir := by linarith only [(abs_le.mp hη).1]
        linarith only [h2, h3, hc0.1, hc0.2, hPtdir100]
      dsimp only [x, xof]
      have hdiv : -(1 : ℝ) ≤ (η - innerC0) / Pt_dir := by rw [le_div_iff₀ hPtdir0]; linarith only [hnum]
      linarith only [hdiv]
    · have h1 : xof Pt_dir innerC0 (-(100 * Real.log Pt_dir)) ≤ x := by
        dsimp only [x, xof]
        have := div_le_div_of_nonneg_right (show -(100 * Real.log Pt_dir) - innerC0 ≤ η - innerC0 by linarith only [hgt]) hPtdir0.le
        linarith only [this]
      linarith only [Et.hP_xc_half, h1]
  have hW_v := hW_strip η hη
  have hφ_v : ∀ (φ : (ouDomain ha_t).prod (ouDomain ha_t)),
      (∀ η' : ℝ, |η'| ≤ K_s * Real.log Pt_dir →
        ‖ouRep ha_t (φ : H2 at').1 (xof Pt_dir innerC0 η')‖ + ‖ouRep ha_t (φ : H2 at').2 (xof Pt_dir innerC0 η')‖ +
        ‖ouRepD ha_t (φ : H2 at').1 (xof Pt_dir innerC0 η') / (Pt_dir : ℂ)‖ +
        ‖ouRepD ha_t (φ : H2 at').2 (xof Pt_dir innerC0 η') / (Pt_dir : ℂ)‖ ≤ N_mode * (at' + 1) ^ 22) →
      (∀ y ≥ xof Pt_dir innerC0 (K_s * Real.log Pt_dir),
        ‖ouRep ha_t (φ : H2 at').1 y‖ ≤ C_h * (at' + 1) ^ 22 * Pt_dir ^ (-H_in) * (1 + y) ^ (1 / 2 : ℝ) ∧
        ‖ouRep ha_t (φ : H2 at').2 y‖ ≤ C_h * (at' + 1) ^ 22 * (1 + y) ^ (1 / 4 : ℝ)) →
      ‖ouRep ha_t (φ : H2 at').1 x‖ ≤ C_φv * (at' + 1) ^ 22 ∧
      ‖ouRep ha_t (φ : H2 at').2 x‖ ≤ C_φv * (at' + 1) ^ 22 := by
    intro φ hm hh
    rcases le_or_gt |η| (K_s * Real.log Pt_dir) with hηs | hηs
    · have h0 := hm η hηs
      have hN_le : N_mode * (at' + 1) ^ 22 ≤ C_φv * (at' + 1) ^ 22 :=
        mul_le_mul_of_nonneg_right (by rw [hCφv_def]; linarith only [hKN0, hCh0]) (by positivity)
      have h1 : ‖ouRep ha_t (φ : H2 at').1 x‖ ≤ N_mode * (at' + 1) ^ 22 := by
        have hn1 := norm_nonneg (ouRep ha_t (φ : H2 at').2 x)
        have hn2 := norm_nonneg (ouRepD ha_t (φ : H2 at').1 x / (Pt_dir : ℂ))
        have hn3 := norm_nonneg (ouRepD ha_t (φ : H2 at').2 x / (Pt_dir : ℂ))
        generalize N_mode * (at' + 1) ^ 22 = R at h0 ⊢
        linarith only [h0, hn1, hn2, hn3]
      have h2 : ‖ouRep ha_t (φ : H2 at').2 x‖ ≤ N_mode * (at' + 1) ^ 22 := by
        have hn1 := norm_nonneg (ouRep ha_t (φ : H2 at').1 x)
        have hn2 := norm_nonneg (ouRepD ha_t (φ : H2 at').1 x / (Pt_dir : ℂ))
        have hn3 := norm_nonneg (ouRepD ha_t (φ : H2 at').2 x / (Pt_dir : ℂ))
        generalize N_mode * (at' + 1) ^ 22 = R at h0 ⊢
        linarith only [h0, hn1, hn2, hn3]
      exact ⟨h1.trans hN_le, h2.trans hN_le⟩
    · have hη_hi : K_s * Real.log Pt_dir ≤ η := by
        rcases le_or_gt 0 η with h0 | h0
        · rw [abs_of_nonneg h0] at hηs; exact hηs.le
        · rw [abs_of_neg h0] at hηs; linarith only [hη_lo, hηs]
      have hx_s : xof Pt_dir innerC0 (K_s * Real.log Pt_dir) ≤ x := by
        dsimp only [x, xof]
        have := div_le_div_of_nonneg_right (show K_s * Real.log Pt_dir - innerC0 ≤ η - innerC0 by linarith only [hη_hi]) hPtdir0.le
        linarith only [this]
      have hhx := hh x hx_s
      have hx32 : x ≤ 3 / 2 := hx_le_xg.trans Et.hP_xh32
      have hsq : (1 + x) ^ (1 / 2 : ℝ) ≤ 2 := by
        have h1 : (1 + x) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith only [hx0]) (by linarith only [hx32]) (by norm_num)
        have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith only [h1, h4]
      have hq4 : (1 + x) ^ (1 / 4 : ℝ) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0]) (by norm_num)).trans hsq
      have hPH1 : Pt_dir ^ (-H_in) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hPtdir100]) (by linarith only [hHin6])
      have h2Ch : 2 * C_h * (at' + 1) ^ 22 ≤ C_φv * (at' + 1) ^ 22 :=
        mul_le_mul_of_nonneg_right (by rw [hCφv_def]; linarith only [hKN0, hNmode0, hCh0]) (by positivity)
      refine ⟨?_, ?_⟩
      · calc ‖ouRep ha_t (φ : H2 at').1 x‖ ≤ C_h * (at' + 1) ^ 22 * Pt_dir ^ (-H_in) * (1 + x) ^ (1 / 2 : ℝ) := hhx.1
          _ ≤ C_h * (at' + 1) ^ 22 * 1 * 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hPH1 (by positivity)) hsq (Real.rpow_nonneg (by linarith only [hx0]) _) (by positivity)
          _ = 2 * C_h * (at' + 1) ^ 22 := by rw [mul_one, mul_comm (C_h * _), ← mul_assoc]
          _ ≤ C_φv * (at' + 1) ^ 22 := h2Ch
      · calc ‖ouRep ha_t (φ : H2 at').2 x‖ ≤ C_h * (at' + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) := hhx.2
          _ ≤ C_h * (at' + 1) ^ 22 * 2 := mul_le_mul_of_nonneg_left hq4 (by positivity)
          _ = 2 * C_h * (at' + 1) ^ 22 := by rw [mul_comm (C_h * _), ← mul_assoc]
          _ ≤ C_φv * (at' + 1) ^ 22 := h2Ch
  have hS_v := hφ_v φS Et.hφS_m (fun y hy => ⟨(Et.hφS_h4 y hy).1, (Et.hφS_h4 y hy).2.1⟩)
  have hA_v := hφ_v φA Et.hφA_m (fun y hy => ⟨(Et.hφA_h4 y hy).1, (Et.hφA_h4 y hy).2.1⟩)
  refine ⟨?_, ?_⟩
  · have htri : ‖ouRep ha_t (M_col : H2 at').1 x‖ ≤ ‖ouRep ha_t (W_col : H2 at').1 x‖ +
        ‖ψS (W_col : H2 at')‖ * ‖ouRep ha_t (φS : H2 at').1 x‖ +
        ‖ψA (W_col : H2 at')‖ * ‖ouRep ha_t (φA : H2 at').1 x‖ := by
      rw [hrepM1 x hx0]
      have h1 := norm_sub_le (ouRep ha_t (W_col : H2 at').1 x - ψS (W_col : H2 at') * ouRep ha_t (φS : H2 at').1 x)
        (ψA (W_col : H2 at') * ouRep ha_t (φA : H2 at').1 x)
      have h2 := norm_sub_le (ouRep ha_t (W_col : H2 at').1 x) (ψS (W_col : H2 at') * ouRep ha_t (φS : H2 at').1 x)
      rw [norm_mul] at h1 h2; linarith only [h1, h2]
    have hS1 := mul_le_mul hcS_bd hS_v.1 (norm_nonneg _) (by positivity)
    have hA1 := mul_le_mul hcA_bd hA_v.1 (norm_nonneg _) (by positivity)
    have hn2 := norm_nonneg (ouRep ha_t (W_col : H2 at').2 x)
    generalize (at' + 1) ^ 22 = P22 at hS1 hA1 hpack_v
    generalize (at' + 1) ^ (2 * k_W) = P2W at hS1 hA1 hpack_v
    generalize (at' + 1) ^ k_W = PW at hW_v hpack_v
    generalize N_t = Nt at hpack_v ⊢
    linarith only [htri, hW_v, hn2, hS1, hA1, hpack_v]
  · have htri : ‖ouRep ha_t (M_col : H2 at').2 x‖ ≤ ‖ouRep ha_t (W_col : H2 at').2 x‖ +
        ‖ψS (W_col : H2 at')‖ * ‖ouRep ha_t (φS : H2 at').2 x‖ +
        ‖ψA (W_col : H2 at')‖ * ‖ouRep ha_t (φA : H2 at').2 x‖ := by
      rw [hrepM2 x hx0]
      have h1 := norm_sub_le (ouRep ha_t (W_col : H2 at').2 x - ψS (W_col : H2 at') * ouRep ha_t (φS : H2 at').2 x)
        (ψA (W_col : H2 at') * ouRep ha_t (φA : H2 at').2 x)
      have h2 := norm_sub_le (ouRep ha_t (W_col : H2 at').2 x) (ψS (W_col : H2 at') * ouRep ha_t (φS : H2 at').2 x)
      rw [norm_mul] at h1 h2; linarith only [h1, h2]
    have hS2 := mul_le_mul hcS_bd hS_v.2 (norm_nonneg _) (by positivity)
    have hA2 := mul_le_mul hcA_bd hA_v.2 (norm_nonneg _) (by positivity)
    have hn1 := norm_nonneg (ouRep ha_t (W_col : H2 at').1 x)
    generalize (at' + 1) ^ 22 = P22 at hS2 hA2 hpack_v
    generalize (at' + 1) ^ (2 * k_W) = P2W at hS2 hA2 hpack_v
    generalize (at' + 1) ^ k_W = PW at hW_v hpack_v
    generalize N_t = Nt at hpack_v ⊢
    linarith only [htri, hW_v, hn1, hS2, hA2, hpack_v]

set_option maxHeartbeats 600000 in
/-- Hot decay bound on `[x_g_dir, ∞)` for `M_col = W_col - ψS W_col • φS - ψA W_col • φA`. -/
private lemma mixedreact_mode_hot
    {ν N₀ K_strip_in H_in K_s K_g C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq : ℝ}
    {k_ld k_W k_H k_sp : ℕ} {βt : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν < 1}
    {ha_t : 0 < Canon.a K K' ν βt} {Pt_dir : ℝ}
    (Et : CanonCentralEnvAt K K' (ν := ν) (N₀ := N₀) (K_strip := K_strip_in) (H := H_in)
      K_s K_g C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq
      k_ld k_W k_H k_sp βt hν1 hν2 ha_t Pt_dir)
    (hKg_s : K_s + 200 * (max (H_in + 5) 9 + 7) ≤ K_g) (hHin6 : 6 ≤ H_in)
    (hCW0 : 0 ≤ C_W) (hCh0 : 0 ≤ C_h) (hCH0 : 0 ≤ C_H)
    {C_φv C_ef C_mdil C_lam B_0 : ℝ} {k_0 : ℕ}
    (hClam_def : C_lam = max (2 / (1 - ν)) (12 * N₀))
    (hB0_def : B_0 =
      max (C_W + 2 * C_W * C_W * C_φv)
        (max (4 * (C_H + 2 * C_W * C_W * (2 * C_h * (C_lam + 1))))
          (max (4 * (C_sp + 2 * C_W * C_W * C_ef + 1))
            (C_sp + 2 * C_W * C_W * C_mdil))) + 1)
    (hk0_def : k_0 = max (max k_W (max k_H k_sp)) (2 * k_W + 26))
    (W_col : (ouDomain ha_t).prod (ouDomain ha_t))
    (hW_star : star (W_col : H2 (Canon.a K K' ν βt)) = W_col)
    (hW_n : ‖(W_col : H2 (Canon.a K K' ν βt))‖ ≤ C_W * (Canon.a K K' ν βt + 1) ^ k_W)
    (hW_hot : ∀ x ≥ xof Pt_dir innerC0 (K_g * Real.log Pt_dir),
      |(ouRep ha_t (W_col : H2 (Canon.a K K' ν βt)).1 x).re| +
        |x * (ouRepD ha_t (W_col : H2 (Canon.a K K' ν βt)).1 x).re| ≤
          C_H * (Canon.a K K' ν βt + 1) ^ k_H * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) ∧
      |(ouRep ha_t (W_col : H2 (Canon.a K K' ν βt)).2 x).re| ≤
        C_H * (Canon.a K K' ν βt + 1) ^ k_H * (1 + x) ∧
      |x * (ouRepD ha_t (W_col : H2 (Canon.a K K' ν βt)).2 x).re| ≤
        C_H * (Canon.a K K' ν βt + 1) ^ k_H * Pt_dir ^ (-1 : ℝ) * (1 + x)) :
    let at' := Canon.a K K' ν βt
    let φS := Canon.phiS K K' ν βt hν1 hν2.le ha_t
    let φA := Canon.phiA K K' ν βt hν1 hν2.le ha_t
    let ψS := Canon.psiS K K' ν βt hν1 hν2.le ha_t
    let ψA := Canon.psiA K K' ν βt hν1 hν2.le ha_t
    let M_col : (ouDomain ha_t).prod (ouDomain ha_t) :=
      W_col - ψS (W_col : H2 at') • φS - ψA (W_col : H2 at') • φA
    let N_t : ℝ := B_0 * (at' + 1) ^ k_0
    ∀ x ≥ xof Pt_dir innerC0 (K_g * Real.log Pt_dir),
      ‖ouRep ha_t (M_col : H2 at').1 x‖ + ‖(x : ℂ) * ouRepD ha_t (M_col : H2 at').1 x‖ ≤
        (N_t / 4) * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖ouRep ha_t (M_col : H2 at').2 x‖ ≤ (N_t / 4) * (1 + x) ∧
      ‖(x : ℂ) * ouRepD ha_t (M_col : H2 at').2 x‖ ≤ (N_t / 4) * Pt_dir ^ (-1 : ℝ) * (1 + x) := by
  intro at' φS φA ψS ψA M_col N_t x hx
  have hat1_ge : 1 ≤ at' + 1 := by linarith only [Et.ha800]
  have hPtdir100 : 100 ≤ Pt_dir := Et.hPs100.trans Et.hPs_le_dir
  have hPtdir0 : 0 < Pt_dir := by linarith only [hPtdir100]
  have hlogPt4 : 4 ≤ Real.log Pt_dir := by
    rw [Real.le_log_iff_exp_le hPtdir0]
    have he1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
    have he4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have : Real.exp 4 ≤ 100 := by
      rw [he4]; calc Real.exp 1 ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
        _ ≤ 100 := by norm_num
    linarith only [this, hPtdir100]
  have hKs_le_Kg : K_s ≤ K_g := by
    have : (9 : ℝ) ≤ max (H_in + 5) 9 := le_max_right _ _; linarith only [hKg_s, this]
  have hClam0 : 0 ≤ C_lam := by
    rw [hClam_def]; have : 0 < 1 - ν := by linarith only [hν2]
    exact le_trans (by positivity) (le_max_left _ _)
  have hkH_le : k_H ≤ k_0 := by rw [hk0_def]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hk2W26_le : 2 * k_W + 26 ≤ k_0 := by rw [hk0_def]; exact le_max_right _ _
  have hB0_h : 4 * (C_H + 2 * C_W * C_W * (2 * C_h * (C_lam + 1))) ≤ B_0 := by
    rw [hB0_def]; exact le_add_of_le_of_nonneg (le_max_of_le_right (le_max_left _ _)) zero_le_one
  have hcS_bd : ‖ψS (W_col : H2 at')‖ ≤ C_W * C_W * (at' + 1) ^ (2 * k_W) := by
    calc ‖ψS (W_col : H2 at')‖ ≤ ‖ψS‖ * ‖(W_col : H2 at')‖ := ψS.le_opNorm _
      _ ≤ (C_W * (at' + 1) ^ k_W) * (C_W * (at' + 1) ^ k_W) := mul_le_mul Et.hψS_n hW_n (norm_nonneg _) (by positivity)
      _ = C_W * C_W * (at' + 1) ^ (2 * k_W) := by
          rw [two_mul, pow_add]; generalize (at' + 1) ^ k_W = PW; ring
  have hcA_bd : ‖ψA (W_col : H2 at')‖ ≤ C_W * C_W * (at' + 1) ^ (2 * k_W) := by
    calc ‖ψA (W_col : H2 at')‖ ≤ ‖ψA‖ * ‖(W_col : H2 at')‖ := ψA.le_opNorm _
      _ ≤ (C_W * (at' + 1) ^ k_W) * (C_W * (at' + 1) ^ k_W) := mul_le_mul Et.hψA_n hW_n (norm_nonneg _) (by positivity)
      _ = C_W * C_W * (at' + 1) ^ (2 * k_W) := by
          rw [two_mul, pow_add]; generalize (at' + 1) ^ k_W = PW; ring
  obtain ⟨hrepM1, hrepM2, hrepDM1, hrepDM2⟩ :=
    mixedreact_mode_rep_linear ha_t W_col φS φA (ψS (W_col : H2 at')) (ψA (W_col : H2 at'))
  have hx0 : 0 ≤ x := by linarith only [Et.hP_xh1, hx]
  have h1x : 1 ≤ 1 + x := by linarith only [hx0]
  have h1x0 : 0 < 1 + x := by linarith only [hx0]
  have hx_s : xof Pt_dir innerC0 (K_s * Real.log Pt_dir) ≤ x := by
    have h1 : xof Pt_dir innerC0 (K_s * Real.log Pt_dir) ≤ xof Pt_dir innerC0 (K_g * Real.log Pt_dir) := by
      unfold xof
      have := div_le_div_of_nonneg_right (show K_s * Real.log Pt_dir - innerC0 ≤ K_g * Real.log Pt_dir - innerC0 by
        linarith only [mul_le_mul_of_nonneg_right hKs_le_Kg (by linarith only [hlogPt4] : 0 ≤ Real.log Pt_dir)]) hPtdir0.le
      linarith only [this]
    exact h1.trans hx
  have hW_h := hW_hot x hx
  obtain ⟨hW1_re, hW1_dre⟩ := ouRep_re_of_star ha_t ⟨(W_col : H2 at').1, (Submodule.mem_prod.mp W_col.2).1⟩
    (congrArg Prod.fst hW_star)
  obtain ⟨hW2_re, hW2_dre⟩ := ouRep_re_of_star ha_t ⟨(W_col : H2 at').2, (Submodule.mem_prod.mp W_col.2).2⟩
    (congrArg Prod.snd hW_star)
  have hW1_n : ‖ouRep ha_t (W_col : H2 at').1 x‖ + ‖(x : ℂ) * ouRepD ha_t (W_col : H2 at').1 x‖ ≤
      C_H * (at' + 1) ^ k_H * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) := by
    rw [(hW1_re x hx0).2, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      (hW1_dre x (by linarith only [Et.hP_xh1, hx])).2.2, ← abs_mul]
    exact hW_h.1
  have hW2_n : ‖ouRep ha_t (W_col : H2 at').2 x‖ ≤ C_H * (at' + 1) ^ k_H * (1 + x) := by
    rw [(hW2_re x hx0).2]; exact hW_h.2.1
  have hW2d_n : ‖(x : ℂ) * ouRepD ha_t (W_col : H2 at').2 x‖ ≤
      C_H * (at' + 1) ^ k_H * Pt_dir ^ (-1 : ℝ) * (1 + x) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      (hW2_dre x (by linarith only [Et.hP_xh1, hx])).2.2, ← abs_mul]
    exact hW_h.2.2
  have hφ_h_pack : ∀ {lam : ℝ} {φ : (ouDomain ha_t).prod (ouDomain ha_t)},
      |lam| ≤ C_lam * (at' + 1) ^ 4 / Pt_dir →
      (‖ouRep ha_t (φ : H2 at').1 x‖ ≤ C_h * (at' + 1) ^ 22 * Pt_dir ^ (-H_in) * (1 + x) ^ (1 / 2 : ℝ) ∧
       ‖ouRep ha_t (φ : H2 at').2 x‖ ≤ C_h * (at' + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
       ‖ouRepD ha_t (φ : H2 at').1 x‖ ≤ C_h * (at' + 1) ^ 22 * Pt_dir ^ (-H_in) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
       ‖ouRepD ha_t (φ : H2 at').2 x‖ ≤ C_h * (at' + 1) ^ 22 * (|lam| + Pt_dir ^ (-H_in)) * (1 + x) ^ (-(1 / 2 : ℝ))) →
      ‖ouRep ha_t (φ : H2 at').1 x‖ + ‖(x : ℂ) * ouRepD ha_t (φ : H2 at').1 x‖ ≤
        2 * C_h * (C_lam + 1) * (at' + 1) ^ 26 * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖ouRep ha_t (φ : H2 at').2 x‖ ≤ 2 * C_h * (C_lam + 1) * (at' + 1) ^ 26 * (1 + x) ∧
      ‖(x : ℂ) * ouRepD ha_t (φ : H2 at').2 x‖ ≤
        2 * C_h * (C_lam + 1) * (at' + 1) ^ 26 * Pt_dir ^ (-1 : ℝ) * (1 + x) := by
    intro lam φ hlamP h
    have hx_rpow : x * (1 + x) ^ (-(1 / 2 : ℝ)) ≤ (1 + x) ^ (1 / 2 : ℝ) := by
      have h1 : (1 + x) * (1 + x) ^ (-(1 / 2 : ℝ)) = (1 + x) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_one_add' h1x0.le (by norm_num : (1 : ℝ) + -(1 / 2) ≠ 0)]; congr 1; norm_num
      exact (mul_le_mul_of_nonneg_right (by linarith only : x ≤ 1 + x) (Real.rpow_nonneg h1x0.le _)).trans_eq h1
    have hp22_26 : (at' + 1) ^ 22 ≤ (at' + 1) ^ 26 := pow_le_pow_right₀ hat1_ge (by norm_num)
    have h2Ch_le : 2 * C_h * (at' + 1) ^ 22 ≤ 2 * C_h * (C_lam + 1) * (at' + 1) ^ 26 := by
      calc 2 * C_h * (at' + 1) ^ 22 = 2 * C_h * 1 * (at' + 1) ^ 22 := by rw [mul_one]
        _ ≤ 2 * C_h * (C_lam + 1) * (at' + 1) ^ 26 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hClam0]) (by positivity))
              hp22_26 (by positivity) (by positivity)
    refine ⟨?_, ?_, ?_⟩
    · have hu1 : ‖ouRep ha_t (φ : H2 at').1 x‖ ≤ C_h * (at' + 1) ^ 22 * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) :=
        h.1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)) (by positivity))
      have hu2 : ‖(x : ℂ) * ouRepD ha_t (φ : H2 at').1 x‖ ≤ C_h * (at' + 1) ^ 22 * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
        calc x * ‖ouRepD ha_t (φ : H2 at').1 x‖
            ≤ x * (C_h * (at' + 1) ^ 22 * Pt_dir ^ (-H_in) * (1 + x) ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left h.2.2.1 hx0
          _ = C_h * (at' + 1) ^ 22 * Pt_dir ^ (-H_in) * (x * (1 + x) ^ (-(1 / 2 : ℝ))) := by
              generalize (at' + 1) ^ 22 = P22; ring
          _ ≤ C_h * (at' + 1) ^ 22 * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left (hx_rpow.trans (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num))) (by positivity)
      have htot := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2Ch_le (Real.rpow_nonneg hPtdir0.le (-H_in)))
        (Real.rpow_nonneg h1x0.le (5 / 4 : ℝ))
      generalize (at' + 1) ^ 22 = P22 at hu1 hu2 htot
      generalize (at' + 1) ^ 26 = P26 at htot ⊢
      linarith only [hu1, hu2, htot]
    · have hv1 : ‖ouRep ha_t (φ : H2 at').2 x‖ ≤ C_h * (at' + 1) ^ 22 * (1 + x) :=
        h.2.1.trans (by
          have := Real.rpow_le_rpow_of_exponent_le h1x (show (1 / 4 : ℝ) ≤ 1 by norm_num)
          rw [Real.rpow_one] at this; exact mul_le_mul_of_nonneg_left this (by positivity))
      have htot := mul_le_mul_of_nonneg_right h2Ch_le h1x0.le
      have hnn : 0 ≤ C_h * (at' + 1) ^ 22 * (1 + x) := by positivity
      generalize (at' + 1) ^ 22 = P22 at hv1 htot hnn
      generalize (at' + 1) ^ 26 = P26 at htot ⊢
      linarith only [hv1, htot, hnn]
    · have hPH1 : Pt_dir ^ (-H_in) ≤ Pt_dir ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hPtdir100]) (by linarith only [hHin6])
      have hlam_sum : |lam| + Pt_dir ^ (-H_in) ≤ (C_lam + 1) * (at' + 1) ^ 4 * Pt_dir ^ (-1 : ℝ) := by
        have hP_inv : Pt_dir ^ (-1 : ℝ) = Pt_dir⁻¹ := Real.rpow_neg_one Pt_dir
        have h1 : |lam| ≤ C_lam * (at' + 1) ^ 4 * Pt_dir ^ (-1 : ℝ) := by rw [hP_inv, ← div_eq_mul_inv]; exact hlamP
        have h2 : Pt_dir ^ (-H_in) ≤ 1 * (at' + 1) ^ 4 * Pt_dir ^ (-1 : ℝ) := by
          calc Pt_dir ^ (-H_in) ≤ 1 * Pt_dir ^ (-1 : ℝ) := by linarith only [hPH1]
            _ ≤ (at' + 1) ^ 4 * Pt_dir ^ (-1 : ℝ) := mul_le_mul_of_nonneg_right (one_le_pow₀ hat1_ge) (Real.rpow_nonneg hPtdir0.le _)
            _ = 1 * (at' + 1) ^ 4 * Pt_dir ^ (-1 : ℝ) := by rw [one_mul]
        generalize (at' + 1) ^ 4 = A4 at h1 h2 ⊢
        linarith only [h1, h2]
      have hxp : (1 + x) ^ (1 / 2 : ℝ) ≤ 1 + x := by
        have := Real.rpow_le_rpow_of_exponent_le h1x (show (1 / 2 : ℝ) ≤ 1 by norm_num)
        rwa [Real.rpow_one] at this
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
      calc x * ‖ouRepD ha_t (φ : H2 at').2 x‖
          ≤ x * (C_h * (at' + 1) ^ 22 * (|lam| + Pt_dir ^ (-H_in)) * (1 + x) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left h.2.2.2 hx0
        _ = C_h * (at' + 1) ^ 22 * (|lam| + Pt_dir ^ (-H_in)) * (x * (1 + x) ^ (-(1 / 2 : ℝ))) := by
            generalize (at' + 1) ^ 22 = P22; ring
        _ ≤ C_h * (at' + 1) ^ 22 * ((C_lam + 1) * (at' + 1) ^ 4 * Pt_dir ^ (-1 : ℝ)) * (1 + x) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlam_sum (by positivity))
              (hx_rpow.trans hxp) (mul_nonneg hx0 (Real.rpow_nonneg h1x0.le _)) (by positivity)
        _ = C_h * (C_lam + 1) * ((at' + 1) ^ 22 * (at' + 1) ^ 4) * Pt_dir ^ (-1 : ℝ) * (1 + x) := by
            generalize (at' + 1) ^ 22 = P22; generalize (at' + 1) ^ 4 = P4; ring
        _ ≤ 2 * C_h * (C_lam + 1) * (at' + 1) ^ 26 * Pt_dir ^ (-1 : ℝ) * (1 + x) := by
            rw [← pow_add]
            have h1 : C_h * (C_lam + 1) ≤ 2 * C_h * (C_lam + 1) := by nlinarith only [hCh0, hClam0]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (by positivity)) (Real.rpow_nonneg hPtdir0.le _)) h1x0.le
  have hS_h := hφ_h_pack (by rw [hClam_def]; exact Et.hlamS_P) (Et.hφS_h4 x hx_s)
  have hA_h := hφ_h_pack (by rw [hClam_def]; exact Et.hlamA_P) (Et.hφA_h4 x hx_s)
  have hcoef_le : C_H * (at' + 1) ^ k_H + 2 * (C_W * C_W * (at' + 1) ^ (2 * k_W)) *
      (2 * C_h * (C_lam + 1) * (at' + 1) ^ 26) ≤ N_t / 4 := by
    have hpH : (at' + 1) ^ k_H ≤ (at' + 1) ^ k_0 := pow_le_pow_right₀ hat1_ge hkH_le
    have hp26 : (at' + 1) ^ (2 * k_W + 26) ≤ (at' + 1) ^ k_0 := pow_le_pow_right₀ hat1_ge hk2W26_le
    have hrew : 2 * (C_W * C_W * (at' + 1) ^ (2 * k_W)) * (2 * C_h * (C_lam + 1) * (at' + 1) ^ 26) =
        (2 * C_W * C_W * (2 * C_h * (C_lam + 1))) * (at' + 1) ^ (2 * k_W + 26) := by
      rw [pow_add]; generalize (at' + 1) ^ (2 * k_W) = P1; generalize (at' + 1) ^ 26 = P2; ring
    rw [hrew]
    have h1 := mul_le_mul_of_nonneg_left hpH hCH0
    have h2 := mul_le_mul_of_nonneg_left hp26 (show 0 ≤ 2 * C_W * C_W * (2 * C_h * (C_lam + 1)) by positivity)
    have h3 := mul_le_mul_of_nonneg_right (show C_H + 2 * C_W * C_W * (2 * C_h * (C_lam + 1)) ≤ B_0 / 4 by linarith only [hB0_h])
      (pow_nonneg (show 0 ≤ at' + 1 by positivity) k_0)
    dsimp only [N_t]
    generalize (at' + 1) ^ k_H = PH at h1 ⊢
    generalize (at' + 1) ^ (2 * k_W + 26) = P26 at h2 ⊢
    generalize (at' + 1) ^ k_0 = P0 at h1 h2 h3 ⊢
    linarith only [h1, h2, h3]
  have htri1 : ‖ouRep ha_t (M_col : H2 at').1 x‖ ≤ ‖ouRep ha_t (W_col : H2 at').1 x‖ +
      ‖ψS (W_col : H2 at')‖ * ‖ouRep ha_t (φS : H2 at').1 x‖ +
      ‖ψA (W_col : H2 at')‖ * ‖ouRep ha_t (φA : H2 at').1 x‖ := by
    rw [hrepM1 x hx0]
    have h1 := norm_sub_le (ouRep ha_t (W_col : H2 at').1 x - ψS (W_col : H2 at') * ouRep ha_t (φS : H2 at').1 x)
      (ψA (W_col : H2 at') * ouRep ha_t (φA : H2 at').1 x)
    have h2 := norm_sub_le (ouRep ha_t (W_col : H2 at').1 x) (ψS (W_col : H2 at') * ouRep ha_t (φS : H2 at').1 x)
    rw [norm_mul] at h1 h2; linarith only [h1, h2]
  have htri1d : ‖(x : ℂ) * ouRepD ha_t (M_col : H2 at').1 x‖ ≤ ‖(x : ℂ) * ouRepD ha_t (W_col : H2 at').1 x‖ +
      ‖ψS (W_col : H2 at')‖ * ‖(x : ℂ) * ouRepD ha_t (φS : H2 at').1 x‖ +
      ‖ψA (W_col : H2 at')‖ * ‖(x : ℂ) * ouRepD ha_t (φA : H2 at').1 x‖ := by
    have hrew : (x : ℂ) * ouRepD ha_t (M_col : H2 at').1 x =
        (x : ℂ) * ouRepD ha_t (W_col : H2 at').1 x -
        ψS (W_col : H2 at') * ((x : ℂ) * ouRepD ha_t (φS : H2 at').1 x) -
        ψA (W_col : H2 at') * ((x : ℂ) * ouRepD ha_t (φA : H2 at').1 x) := by
      rw [hrepDM1 x hx0]; ring
    rw [hrew]
    calc ‖(x : ℂ) * ouRepD ha_t (W_col : H2 at').1 x -
            ψS (W_col : H2 at') * ((x : ℂ) * ouRepD ha_t (φS : H2 at').1 x) -
            ψA (W_col : H2 at') * ((x : ℂ) * ouRepD ha_t (φA : H2 at').1 x)‖
        ≤ ‖(x : ℂ) * ouRepD ha_t (W_col : H2 at').1 x -
            ψS (W_col : H2 at') * ((x : ℂ) * ouRepD ha_t (φS : H2 at').1 x)‖ +
          ‖ψA (W_col : H2 at') * ((x : ℂ) * ouRepD ha_t (φA : H2 at').1 x)‖ := norm_sub_le _ _
      _ ≤ (‖(x : ℂ) * ouRepD ha_t (W_col : H2 at').1 x‖ +
            ‖ψS (W_col : H2 at') * ((x : ℂ) * ouRepD ha_t (φS : H2 at').1 x)‖) +
          ‖ψA (W_col : H2 at') * ((x : ℂ) * ouRepD ha_t (φA : H2 at').1 x)‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖(x : ℂ) * ouRepD ha_t (W_col : H2 at').1 x‖ +
          ‖ψS (W_col : H2 at')‖ * ‖(x : ℂ) * ouRepD ha_t (φS : H2 at').1 x‖ +
          ‖ψA (W_col : H2 at')‖ * ‖(x : ℂ) * ouRepD ha_t (φA : H2 at').1 x‖ := by
        rw [norm_mul (ψS (W_col : H2 at')), norm_mul (ψA (W_col : H2 at'))]
  have htri2 : ‖ouRep ha_t (M_col : H2 at').2 x‖ ≤ ‖ouRep ha_t (W_col : H2 at').2 x‖ +
      ‖ψS (W_col : H2 at')‖ * ‖ouRep ha_t (φS : H2 at').2 x‖ +
      ‖ψA (W_col : H2 at')‖ * ‖ouRep ha_t (φA : H2 at').2 x‖ := by
    rw [hrepM2 x hx0]
    have h1 := norm_sub_le (ouRep ha_t (W_col : H2 at').2 x - ψS (W_col : H2 at') * ouRep ha_t (φS : H2 at').2 x)
      (ψA (W_col : H2 at') * ouRep ha_t (φA : H2 at').2 x)
    have h2 := norm_sub_le (ouRep ha_t (W_col : H2 at').2 x) (ψS (W_col : H2 at') * ouRep ha_t (φS : H2 at').2 x)
    rw [norm_mul] at h1 h2; linarith only [h1, h2]
  have htri2d : ‖(x : ℂ) * ouRepD ha_t (M_col : H2 at').2 x‖ ≤ ‖(x : ℂ) * ouRepD ha_t (W_col : H2 at').2 x‖ +
      ‖ψS (W_col : H2 at')‖ * ‖(x : ℂ) * ouRepD ha_t (φS : H2 at').2 x‖ +
      ‖ψA (W_col : H2 at')‖ * ‖(x : ℂ) * ouRepD ha_t (φA : H2 at').2 x‖ := by
    have hrew : (x : ℂ) * ouRepD ha_t (M_col : H2 at').2 x =
        (x : ℂ) * ouRepD ha_t (W_col : H2 at').2 x -
        ψS (W_col : H2 at') * ((x : ℂ) * ouRepD ha_t (φS : H2 at').2 x) -
        ψA (W_col : H2 at') * ((x : ℂ) * ouRepD ha_t (φA : H2 at').2 x) := by
      rw [hrepDM2 x hx0]; ring
    rw [hrew]
    calc ‖(x : ℂ) * ouRepD ha_t (W_col : H2 at').2 x -
            ψS (W_col : H2 at') * ((x : ℂ) * ouRepD ha_t (φS : H2 at').2 x) -
            ψA (W_col : H2 at') * ((x : ℂ) * ouRepD ha_t (φA : H2 at').2 x)‖
        ≤ ‖(x : ℂ) * ouRepD ha_t (W_col : H2 at').2 x -
            ψS (W_col : H2 at') * ((x : ℂ) * ouRepD ha_t (φS : H2 at').2 x)‖ +
          ‖ψA (W_col : H2 at') * ((x : ℂ) * ouRepD ha_t (φA : H2 at').2 x)‖ := norm_sub_le _ _
      _ ≤ (‖(x : ℂ) * ouRepD ha_t (W_col : H2 at').2 x‖ +
            ‖ψS (W_col : H2 at') * ((x : ℂ) * ouRepD ha_t (φS : H2 at').2 x)‖) +
          ‖ψA (W_col : H2 at') * ((x : ℂ) * ouRepD ha_t (φA : H2 at').2 x)‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖(x : ℂ) * ouRepD ha_t (W_col : H2 at').2 x‖ +
          ‖ψS (W_col : H2 at')‖ * ‖(x : ℂ) * ouRepD ha_t (φS : H2 at').2 x‖ +
          ‖ψA (W_col : H2 at')‖ * ‖(x : ℂ) * ouRepD ha_t (φA : H2 at').2 x‖ := by
        rw [norm_mul (ψS (W_col : H2 at')), norm_mul (ψA (W_col : H2 at'))]
  refine ⟨?_, ?_, ?_⟩
  · have hS1 := mul_le_mul hcS_bd hS_h.1 (by positivity) (by positivity)
    have hA1 := mul_le_mul hcA_bd hA_h.1 (by positivity) (by positivity)
    have htot := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_le (Real.rpow_nonneg hPtdir0.le (-H_in)))
      (Real.rpow_nonneg h1x0.le (5 / 4 : ℝ))
    generalize (at' + 1) ^ 26 = P26 at hS1 hA1 htot
    generalize (at' + 1) ^ (2 * k_W) = P2W at hS1 hA1 htot
    generalize (at' + 1) ^ k_H = PH at hW1_n htot
    generalize N_t = Nt at htot ⊢
    linarith only [htri1, htri1d, hW1_n, hS1, hA1, htot]
  · have hS2 := mul_le_mul hcS_bd hS_h.2.1 (by positivity) (by positivity)
    have hA2 := mul_le_mul hcA_bd hA_h.2.1 (by positivity) (by positivity)
    have htot := mul_le_mul_of_nonneg_right hcoef_le h1x0.le
    generalize (at' + 1) ^ 26 = P26 at hS2 hA2 htot
    generalize (at' + 1) ^ (2 * k_W) = P2W at hS2 hA2 htot
    generalize (at' + 1) ^ k_H = PH at hW2_n htot
    generalize N_t = Nt at htot ⊢
    linarith only [htri2, hW2_n, hS2, hA2, htot]
  · have hS2d := mul_le_mul hcS_bd hS_h.2.2 (by positivity) (by positivity)
    have hA2d := mul_le_mul hcA_bd hA_h.2.2 (by positivity) (by positivity)
    have htot := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_le (Real.rpow_nonneg hPtdir0.le (-1 : ℝ))) h1x0.le
    generalize (at' + 1) ^ 26 = P26 at hS2d hA2d htot
    generalize (at' + 1) ^ (2 * k_W) = P2W at hS2d hA2d htot
    generalize (at' + 1) ^ k_H = PH at hW2d_n htot
    generalize N_t = Nt at htot ⊢
    linarith only [htri2d, hW2d_n, hS2d, hA2d, htot]

/-- Uniform `N_t = B_0 (at' + 1)^{k_0}` envelopes (`X_t²` norm, `dilProd` norm, `formNormSq`,
strip values on `|η| ≤ K_g log Pt_dir`, and hot decay on `[x_g_dir, ∞)`) for
`M_col = W_col - ψS W_col • φS - ψA W_col • φA` at `βt`. -/
private lemma mixedreact_mode_envelopes
    {ν N₀ K_strip_in H_in K_s K_g C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq : ℝ}
    {k_ld k_W k_H k_sp : ℕ} {βt : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν < 1}
    {ha_t : 0 < Canon.a K K' ν βt} {Pt_dir : ℝ}
    (Et : CanonCentralEnvAt K K' (ν := ν) (N₀ := N₀) (K_strip := K_strip_in) (H := H_in)
      K_s K_g C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq
      k_ld k_W k_H k_sp βt hν1 hν2 ha_t Pt_dir)
    (hKs100 : 100 ≤ K_s) (hKg100 : 100 ≤ K_g) (hKg_s : K_s + 200 * (max (H_in + 5) 9 + 7) ≤ K_g)
    (hKg_50 : 50 * (max (H_in + 5) 9 + 11) ≤ K_g) (hHin6 : 6 ≤ H_in)
    (hCW0 : 0 ≤ C_W) (hCh0 : 0 ≤ C_h) (hCH0 : 0 ≤ C_H) (hCsp0 : 0 ≤ C_sp)
    (hNmode0 : 0 ≤ N_mode) (hND0 : 0 ≤ N_D) (hKN0 : 0 ≤ KN)
    {C_φv C_ef C_mdil C_lam B_0 : ℝ} {k_0 : ℕ}
    (hCφv_def : C_φv = KN + 1 + N_mode + 3 * C_h + 1)
    (hCef_def : C_ef = 500 * (K_g + 100) * C_φv)
    (hCmdil_def : C_mdil = 2 * N_D + 2 * C_h + 1)
    (hClam_def : C_lam = max (2 / (1 - ν)) (12 * N₀))
    (hB0_def : B_0 =
      max (C_W + 2 * C_W * C_W * C_φv)
        (max (4 * (C_H + 2 * C_W * C_W * (2 * C_h * (C_lam + 1))))
          (max (4 * (C_sp + 2 * C_W * C_W * C_ef + 1))
            (C_sp + 2 * C_W * C_W * C_mdil))) + 1)
    (hk0_def : k_0 = max (max k_W (max k_H k_sp)) (2 * k_W + 26))
    (W_col : (ouDomain ha_t).prod (ouDomain ha_t))
    (hW_star : star (W_col : H2 (Canon.a K K' ν βt)) = W_col)
    (hW_n : ‖(W_col : H2 (Canon.a K K' ν βt))‖ ≤ C_W * (Canon.a K K' ν βt + 1) ^ k_W)
    (hW_strip : ∀ η : ℝ, |η| ≤ K_g * Real.log Pt_dir →
      ‖ouRep ha_t (W_col : H2 (Canon.a K K' ν βt)).1 (xof Pt_dir innerC0 η)‖ +
      ‖ouRep ha_t (W_col : H2 (Canon.a K K' ν βt)).2 (xof Pt_dir innerC0 η)‖ ≤
        C_W * (Canon.a K K' ν βt + 1) ^ k_W)
    (hW_sp : √(formNormSq ha_t (W_col : H2 (Canon.a K K' ν βt)).1) +
        √(formNormSq ha_t (W_col : H2 (Canon.a K K' ν βt)).2) +
        ‖dilOp ha_t ⟨(W_col : H2 (Canon.a K K' ν βt)).1, (Submodule.mem_prod.mp W_col.2).1⟩‖ +
        ‖dilOp ha_t ⟨(W_col : H2 (Canon.a K K' ν βt)).2, (Submodule.mem_prod.mp W_col.2).2⟩‖ ≤
          C_sp * (Canon.a K K' ν βt + 1) ^ k_sp)
    (hW_hot : ∀ x ≥ xof Pt_dir innerC0 (K_g * Real.log Pt_dir),
      |(ouRep ha_t (W_col : H2 (Canon.a K K' ν βt)).1 x).re| +
        |x * (ouRepD ha_t (W_col : H2 (Canon.a K K' ν βt)).1 x).re| ≤
          C_H * (Canon.a K K' ν βt + 1) ^ k_H * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) ∧
      |(ouRep ha_t (W_col : H2 (Canon.a K K' ν βt)).2 x).re| ≤
        C_H * (Canon.a K K' ν βt + 1) ^ k_H * (1 + x) ∧
      |x * (ouRepD ha_t (W_col : H2 (Canon.a K K' ν βt)).2 x).re| ≤
        C_H * (Canon.a K K' ν βt + 1) ^ k_H * Pt_dir ^ (-1 : ℝ) * (1 + x)) :
    let at' := Canon.a K K' ν βt
    let φS := Canon.phiS K K' ν βt hν1 hν2.le ha_t
    let φA := Canon.phiA K K' ν βt hν1 hν2.le ha_t
    let ψS := Canon.psiS K K' ν βt hν1 hν2.le ha_t
    let ψA := Canon.psiA K K' ν βt hν1 hν2.le ha_t
    let M_col : (ouDomain ha_t).prod (ouDomain ha_t) :=
      W_col - ψS (W_col : H2 at') • φS - ψA (W_col : H2 at') • φA
    let N_t : ℝ := B_0 * (at' + 1) ^ k_0
    star (M_col : H2 at') = M_col ∧
    ‖(M_col : H2 at')‖ ≤ N_t ∧
    ‖dilProd ha_t M_col‖ ≤ N_t ∧
    √(formNormSq ha_t (M_col : H2 at').1 + 1) ≤ N_t ∧
    √(formNormSq ha_t (M_col : H2 at').2 + 1) ≤ N_t ∧
    (∀ η : ℝ, |η| ≤ K_g * Real.log Pt_dir → -(K_s * Real.log Pt_dir) ≤ η →
      ‖ouRep ha_t (M_col : H2 at').1 (xof Pt_dir innerC0 η)‖ ≤ N_t ∧
      ‖ouRep ha_t (M_col : H2 at').2 (xof Pt_dir innerC0 η)‖ ≤ N_t) ∧
    (∀ x ≥ xof Pt_dir innerC0 (K_g * Real.log Pt_dir),
      ‖ouRep ha_t (M_col : H2 at').1 x‖ + ‖(x : ℂ) * ouRepD ha_t (M_col : H2 at').1 x‖ ≤
        (N_t / 4) * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖ouRep ha_t (M_col : H2 at').2 x‖ ≤ (N_t / 4) * (1 + x) ∧
      ‖(x : ℂ) * ouRepD ha_t (M_col : H2 at').2 x‖ ≤ (N_t / 4) * Pt_dir ^ (-1 : ℝ) * (1 + x)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mixedreact_mode_norm_dil_form Et hKs100 hKg100 hKg_s hKg_50 hHin6
    hCW0 hCh0 hCsp0 hNmode0 hND0 hKN0 hCφv_def hCef_def hCmdil_def hB0_def hk0_def
    W_col hW_star hW_n hW_sp
  have h6 := mixedreact_mode_strip Et hHin6 hCW0 hCh0 hNmode0 hKN0 hCφv_def hB0_def hk0_def
    W_col hW_n hW_strip
  have h7 := mixedreact_mode_hot Et hKg_s hHin6 hCW0 hCh0 hCH0 hClam_def hB0_def hk0_def
    W_col hW_star hW_n hW_hot
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

set_option maxHeartbeats 600000 in
/-- Hot polynomial envelope on `[3, ∞)` for `M_col` and its shifted forcing `(FM_u, FM_v)`. -/
private lemma mixedreact_mode_embed_hot
    {ν N₀ K_strip_in H_in K_s K_g C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq : ℝ}
    {k_ld k_W k_H k_sp : ℕ} {βt N_t lam_W cS cA : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν < 1}
    {ha_t : 0 < Canon.a K K' ν βt} {Pt_dir : ℝ}
    (Et : CanonCentralEnvAt K K' (ν := ν) (N₀ := N₀) (K_strip := K_strip_in) (H := H_in)
      K_s K_g C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq
      k_ld k_W k_H k_sp βt hν1 hν2 ha_t Pt_dir)
    (hKg_s : K_s + 200 * (max (H_in + 5) 9 + 7) ≤ K_g) (hHin6 : 6 ≤ H_in)
    (hChot0 : 0 ≤ C_hot) (hCh0 : 0 ≤ C_h) (hCH0 : 0 ≤ C_H) (hNt0 : 0 ≤ N_t)
    (W_col : (ouDomain ha_t).prod (ouDomain ha_t)) (FW_u FW_v : ℝ → ℝ)
    (hlamW_le1 : |lam_W| ≤ 1)
    (hFW_hot : ∀ x ≥ xof Pt_dir innerC0 (K_s * Real.log Pt_dir),
      |FW_u x| ≤ C_hot * (Canon.a K K' ν βt + 1) ^ (max k_ld 4 + 22) * Pt_dir ^ (-(max (H_in + 5) 9 + 3)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      |FW_v x| ≤ C_hot * (Canon.a K K' ν βt + 1) ^ (max k_ld 4 + 22) * Pt_dir ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ))
    (hW_hot : ∀ x ≥ xof Pt_dir innerC0 (K_g * Real.log Pt_dir),
      |(ouRep ha_t (W_col : H2 (Canon.a K K' ν βt)).1 x).re| +
        |x * (ouRepD ha_t (W_col : H2 (Canon.a K K' ν βt)).1 x).re| ≤
          C_H * (Canon.a K K' ν βt + 1) ^ k_H * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) ∧
      |(ouRep ha_t (W_col : H2 (Canon.a K K' ν βt)).2 x).re| ≤ C_H * (Canon.a K K' ν βt + 1) ^ k_H * (1 + x))
    (M_col : (ouDomain ha_t).prod (ouDomain ha_t))
    (hM_hot_dir : ∀ x ≥ xof Pt_dir innerC0 (K_g * Real.log Pt_dir),
      ‖ouRep ha_t (M_col : H2 (Canon.a K K' ν βt)).1 x‖ +
        ‖(x : ℂ) * ouRepD ha_t (M_col : H2 (Canon.a K K' ν βt)).1 x‖ ≤
          (N_t / 4) * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖ouRep ha_t (M_col : H2 (Canon.a K K' ν βt)).2 x‖ ≤ (N_t / 4) * (1 + x) ∧
      ‖(x : ℂ) * ouRepD ha_t (M_col : H2 (Canon.a K K' ν βt)).2 x‖ ≤
        (N_t / 4) * Pt_dir ^ (-1 : ℝ) * (1 + x)) :
    let at' := Canon.a K K' ν βt
    let φS := Canon.phiS K K' ν βt hν1 hν2.le ha_t
    let φA := Canon.phiA K K' ν βt hν1 hν2.le ha_t
    let C_g : ℝ := N_t + C_hot * (at' + 1) ^ (max k_ld 4 + 22) + C_H * (at' + 1) ^ k_H +
      (|cS| + |cA|) * C_h * (at' + 1) ^ 22 + 1
    let FM_u : ℝ → ℝ := fun x => FW_u x - lam_W * (ouRep ha_t (W_col : H2 at').1 x).re +
      cS * Canon.lamS K K' ν βt * (ouRep ha_t (φS : H2 at').1 x).re +
      cA * Canon.lamA K K' ν βt * (ouRep ha_t (φA : H2 at').1 x).re
    let FM_v : ℝ → ℝ := fun x => FW_v x - lam_W * (ouRep ha_t (W_col : H2 at').2 x).re +
      cS * Canon.lamS K K' ν βt * (ouRep ha_t (φS : H2 at').2 x).re +
      cA * Canon.lamA K K' ν βt * (ouRep ha_t (φA : H2 at').2 x).re
    ∀ x ≥ 3,
      |(ouRep ha_t (M_col : H2 at').1 x).re| ≤ C_g * (1 + x) ^ 2 ∧
      |(ouRep ha_t (M_col : H2 at').2 x).re| ≤ C_g * (1 + x) ^ 2 ∧
      |(ouRepD ha_t (M_col : H2 at').1 x).re| ≤ C_g * (1 + x) ^ 2 ∧
      |(ouRepD ha_t (M_col : H2 at').2 x).re| ≤ C_g * (1 + x) ^ 2 ∧
      |FM_u x| ≤ C_g * (1 + x) ^ 2 ∧
      |FM_v x| ≤ C_g * (1 + x) ^ 2 := by
  intro at' φS φA C_g FM_u FM_v x hx3
  have hPtdir100 : 100 ≤ Pt_dir := Et.hPs100.trans Et.hPs_le_dir
  have hPtdir0 : 0 < Pt_dir := by linarith only [hPtdir100]
  have hCg0 : 0 ≤ C_g := by dsimp only [C_g]; positivity
  have hx_xg : xof Pt_dir innerC0 (K_g * Real.log Pt_dir) ≤ x := Et.hP_xh32.trans (by linarith only [hx3])
  have hx_xs : xof Pt_dir innerC0 (K_s * Real.log Pt_dir) ≤ x := by
    have hKs_le : K_s ≤ K_g := by
      have : (9 : ℝ) ≤ max (H_in + 5) 9 := le_max_right _ _; linarith only [hKg_s, this]
    have hlog0 : 0 ≤ Real.log Pt_dir := Real.log_nonneg (by linarith only [hPtdir100])
    have h1 : xof Pt_dir innerC0 (K_s * Real.log Pt_dir) ≤ xof Pt_dir innerC0 (K_g * Real.log Pt_dir) := by
      unfold xof
      have := div_le_div_of_nonneg_right (show K_s * Real.log Pt_dir - innerC0 ≤ K_g * Real.log Pt_dir - innerC0 by
        linarith only [mul_le_mul_of_nonneg_right hKs_le hlog0]) hPtdir0.le
      linarith only [this]
    exact h1.trans hx_xg
  have h1x : 1 ≤ 1 + x := by linarith only [hx3]
  have hx0 : 0 < x := by linarith only [hx3]
  have h1x_2 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [h1x]
  have h54_2 : (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ 2 := by
    rw [show (1 + x) ^ 2 = (1 + x) ^ (2 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
  have h12_2 : (1 + x) ^ (1 / 2 : ℝ) ≤ (1 + x) ^ 2 := by
    rw [show (1 + x) ^ 2 = (1 + x) ^ (2 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
  have h14_2 : (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ 2 := by
    rw [show (1 + x) ^ 2 = (1 + x) ^ (2 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
  have hPH_le1 : Pt_dir ^ (-H_in) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hPtdir100]) (by linarith only [hHin6])
  have hP1_le1 : Pt_dir ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hPtdir100]) (by norm_num)
  have hPbig_le1 : Pt_dir ^ (-(max (H_in + 5) 9 + 3)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hPtdir100]) (by
      have : (9 : ℝ) ≤ max (H_in + 5) 9 := le_max_right _ _; linarith only [this])
  have hMh := hM_hot_dir x hx_xg
  have hWh := hW_hot x hx_xg
  have hFWh := hFW_hot x hx_xs
  have hSh := Et.hφS_h4 x hx_xs
  have hAh := Et.hφA_h4 x hx_xs
  have hNt_Cg : N_t ≤ C_g := by
    dsimp only [C_g]
    have h1 : 0 ≤ C_hot * (at' + 1) ^ (max k_ld 4 + 22) := by positivity
    have h2 : 0 ≤ C_H * (at' + 1) ^ k_H := by positivity
    have h3 : 0 ≤ (|cS| + |cA|) * C_h * (at' + 1) ^ 22 := by positivity
    generalize C_hot * (at' + 1) ^ (max k_ld 4 + 22) = R1 at h1 ⊢
    generalize C_H * (at' + 1) ^ k_H = R2 at h2 ⊢
    generalize (|cS| + |cA|) * C_h * (at' + 1) ^ 22 = R3 at h3 ⊢
    linarith only [h1, h2, h3]
  have hsum_Cg : (C_hot * (at' + 1) ^ (max k_ld 4 + 22) + C_H * (at' + 1) ^ k_H +
      (|cS| + |cA|) * C_h * (at' + 1) ^ 22) * (1 + x) ^ 2 ≤ C_g * (1 + x) ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    dsimp only [C_g]
    generalize (at' + 1) ^ (max k_ld 4 + 22) = P1
    generalize (at' + 1) ^ k_H = P2
    generalize (at' + 1) ^ 22 = P3
    linarith only [hNt0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : |(ouRep ha_t (M_col : H2 at').1 x).re| ≤ ‖ouRep ha_t (M_col : H2 at').1 x‖ := Complex.abs_re_le_norm _
    have h2 : ‖ouRep ha_t (M_col : H2 at').1 x‖ ≤ (N_t / 4) * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) := by
      linarith only [hMh.1, norm_nonneg ((x : ℂ) * ouRepD ha_t (M_col : H2 at').1 x)]
    calc |(ouRep ha_t (M_col : H2 at').1 x).re| ≤ (N_t / 4) * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) := h1.trans h2
      _ ≤ N_t * 1 * (1 + x) ^ 2 := mul_le_mul (mul_le_mul (by linarith only [hNt0]) hPH_le1 (Real.rpow_nonneg hPtdir0.le _) hNt0)
          h54_2 (Real.rpow_nonneg (by linarith only [hx3]) _) (by positivity)
      _ ≤ C_g * (1 + x) ^ 2 := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hNt_Cg (sq_nonneg _)
  · exact (Complex.abs_re_le_norm _).trans (hMh.2.1.trans (mul_le_mul (by linarith only [hNt0, hNt_Cg]) h1x_2 (by linarith only [hx3]) hCg0))
  · have h1 : |(ouRepD ha_t (M_col : H2 at').1 x).re| ≤ ‖(x : ℂ) * ouRepD ha_t (M_col : H2 at').1 x‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith only [hx3])
    have h2 : ‖(x : ℂ) * ouRepD ha_t (M_col : H2 at').1 x‖ ≤ (N_t / 4) * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) := by
      linarith only [hMh.1, norm_nonneg (ouRep ha_t (M_col : H2 at').1 x)]
    calc |(ouRepD ha_t (M_col : H2 at').1 x).re| ≤ (N_t / 4) * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) := h1.trans h2
      _ ≤ N_t * 1 * (1 + x) ^ 2 := mul_le_mul (mul_le_mul (by linarith only [hNt0]) hPH_le1 (Real.rpow_nonneg hPtdir0.le _) hNt0)
          h54_2 (Real.rpow_nonneg (by linarith only [hx3]) _) (by positivity)
      _ ≤ C_g * (1 + x) ^ 2 := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hNt_Cg (sq_nonneg _)
  · have h1 : |(ouRepD ha_t (M_col : H2 at').2 x).re| ≤ ‖(x : ℂ) * ouRepD ha_t (M_col : H2 at').2 x‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith only [hx3])
    calc |(ouRepD ha_t (M_col : H2 at').2 x).re| ≤ (N_t / 4) * Pt_dir ^ (-1 : ℝ) * (1 + x) := h1.trans hMh.2.2
      _ ≤ N_t * 1 * (1 + x) ^ 2 := mul_le_mul (mul_le_mul (by linarith only [hNt0]) hP1_le1 (Real.rpow_nonneg hPtdir0.le _) hNt0)
          h1x_2 (by linarith only [hx3]) (by positivity)
      _ ≤ C_g * (1 + x) ^ 2 := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hNt_Cg (sq_nonneg _)
  · have h1 : |FW_u x| ≤ C_hot * (at' + 1) ^ (max k_ld 4 + 22) * (1 + x) ^ 2 := by
      calc |FW_u x| ≤ C_hot * (at' + 1) ^ (max k_ld 4 + 22) * Pt_dir ^ (-(max (H_in + 5) 9 + 3)) * (1 + x) ^ (1 / 2 : ℝ) := hFWh.1
        _ ≤ C_hot * (at' + 1) ^ (max k_ld 4 + 22) * 1 * (1 + x) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hPbig_le1 (by positivity)) h12_2 (Real.rpow_nonneg (by linarith only [hx3]) _) (by positivity)
        _ = C_hot * (at' + 1) ^ (max k_ld 4 + 22) * (1 + x) ^ 2 := by rw [mul_one]
    have h2 : |lam_W * (ouRep ha_t (W_col : H2 at').1 x).re| ≤ C_H * (at' + 1) ^ k_H * (1 + x) ^ 2 := by
      rw [abs_mul]
      have hWu : |(ouRep ha_t (W_col : H2 at').1 x).re| ≤ C_H * (at' + 1) ^ k_H * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) := by
        linarith only [hWh.1, abs_nonneg (x * (ouRepD ha_t (W_col : H2 at').1 x).re)]
      calc |lam_W| * |(ouRep ha_t (W_col : H2 at').1 x).re|
          ≤ 1 * (C_H * (at' + 1) ^ k_H * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ)) :=
            mul_le_mul hlamW_le1 hWu (abs_nonneg _) zero_le_one
        _ ≤ C_H * (at' + 1) ^ k_H * 1 * (1 + x) ^ 2 := by
            rw [one_mul]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hPH_le1 (by positivity)) h54_2 (Real.rpow_nonneg (by linarith only [hx3]) _) (by positivity)
        _ = C_H * (at' + 1) ^ k_H * (1 + x) ^ 2 := by rw [mul_one]
    have h3 : |cS * Canon.lamS K K' ν βt * (ouRep ha_t (φS : H2 at').1 x).re| ≤ |cS| * C_h * (at' + 1) ^ 22 * (1 + x) ^ 2 := by
      rw [abs_mul, abs_mul]
      have hSu : |(ouRep ha_t (φS : H2 at').1 x).re| ≤ C_h * (at' + 1) ^ 22 * (1 + x) ^ 2 := by
        calc |(ouRep ha_t (φS : H2 at').1 x).re| ≤ ‖ouRep ha_t (φS : H2 at').1 x‖ := Complex.abs_re_le_norm _
          _ ≤ C_h * (at' + 1) ^ 22 * Pt_dir ^ (-H_in) * (1 + x) ^ (1 / 2 : ℝ) := hSh.1
          _ ≤ C_h * (at' + 1) ^ 22 * 1 * (1 + x) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hPH_le1 (by positivity)) h12_2 (Real.rpow_nonneg (by linarith only [hx3]) _) (by positivity)
          _ = C_h * (at' + 1) ^ 22 * (1 + x) ^ 2 := by rw [mul_one]
      calc |cS| * |Canon.lamS K K' ν βt| * |(ouRep ha_t (φS : H2 at').1 x).re|
          ≤ |cS| * 1 * (C_h * (at' + 1) ^ 22 * (1 + x) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left Et.hlamS_le1 (abs_nonneg _)) hSu (abs_nonneg _) (by positivity)
        _ = |cS| * C_h * (at' + 1) ^ 22 * (1 + x) ^ 2 := by rw [mul_one, ← mul_assoc, ← mul_assoc]
    have h4 : |cA * Canon.lamA K K' ν βt * (ouRep ha_t (φA : H2 at').1 x).re| ≤ |cA| * C_h * (at' + 1) ^ 22 * (1 + x) ^ 2 := by
      rw [abs_mul, abs_mul]
      have hAu : |(ouRep ha_t (φA : H2 at').1 x).re| ≤ C_h * (at' + 1) ^ 22 * (1 + x) ^ 2 := by
        calc |(ouRep ha_t (φA : H2 at').1 x).re| ≤ ‖ouRep ha_t (φA : H2 at').1 x‖ := Complex.abs_re_le_norm _
          _ ≤ C_h * (at' + 1) ^ 22 * Pt_dir ^ (-H_in) * (1 + x) ^ (1 / 2 : ℝ) := hAh.1
          _ ≤ C_h * (at' + 1) ^ 22 * 1 * (1 + x) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hPH_le1 (by positivity)) h12_2 (Real.rpow_nonneg (by linarith only [hx3]) _) (by positivity)
          _ = C_h * (at' + 1) ^ 22 * (1 + x) ^ 2 := by rw [mul_one]
      calc |cA| * |Canon.lamA K K' ν βt| * |(ouRep ha_t (φA : H2 at').1 x).re|
          ≤ |cA| * 1 * (C_h * (at' + 1) ^ 22 * (1 + x) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left Et.hlamA_le1 (abs_nonneg _)) hAu (abs_nonneg _) (by positivity)
        _ = |cA| * C_h * (at' + 1) ^ 22 * (1 + x) ^ 2 := by rw [mul_one, ← mul_assoc, ← mul_assoc]
    dsimp only [FM_u]
    have ht1 := abs_add_le (FW_u x - lam_W * (ouRep ha_t (W_col : H2 at').1 x).re + cS * Canon.lamS K K' ν βt * (ouRep ha_t (φS : H2 at').1 x).re)
      (cA * Canon.lamA K K' ν βt * (ouRep ha_t (φA : H2 at').1 x).re)
    have ht2 := abs_add_le (FW_u x - lam_W * (ouRep ha_t (W_col : H2 at').1 x).re)
      (cS * Canon.lamS K K' ν βt * (ouRep ha_t (φS : H2 at').1 x).re)
    have ht3 := abs_sub (FW_u x) (lam_W * (ouRep ha_t (W_col : H2 at').1 x).re)
    generalize (at' + 1) ^ (max k_ld 4 + 22) = P1 at h1 hsum_Cg
    generalize (at' + 1) ^ k_H = P2 at h2 hsum_Cg
    generalize (at' + 1) ^ 22 = P3 at h3 h4 hsum_Cg
    generalize C_g = Cgv at hsum_Cg ⊢
    linarith only [ht1, ht2, ht3, h1, h2, h3, h4, hsum_Cg]
  · have h1 : |FW_v x| ≤ C_hot * (at' + 1) ^ (max k_ld 4 + 22) * (1 + x) ^ 2 := by
      calc |FW_v x| ≤ C_hot * (at' + 1) ^ (max k_ld 4 + 22) * Pt_dir ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) := hFWh.2
        _ ≤ C_hot * (at' + 1) ^ (max k_ld 4 + 22) * 1 * (1 + x) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hP1_le1 (by positivity)) h12_2 (Real.rpow_nonneg (by linarith only [hx3]) _) (by positivity)
        _ = C_hot * (at' + 1) ^ (max k_ld 4 + 22) * (1 + x) ^ 2 := by rw [mul_one]
    have h2 : |lam_W * (ouRep ha_t (W_col : H2 at').2 x).re| ≤ C_H * (at' + 1) ^ k_H * (1 + x) ^ 2 := by
      rw [abs_mul]
      calc |lam_W| * |(ouRep ha_t (W_col : H2 at').2 x).re|
          ≤ 1 * (C_H * (at' + 1) ^ k_H * (1 + x)) := mul_le_mul hlamW_le1 hWh.2 (abs_nonneg _) zero_le_one
        _ ≤ C_H * (at' + 1) ^ k_H * (1 + x) ^ 2 := by rw [one_mul]; exact mul_le_mul_of_nonneg_left h1x_2 (by positivity)
    have h3 : |cS * Canon.lamS K K' ν βt * (ouRep ha_t (φS : H2 at').2 x).re| ≤ |cS| * C_h * (at' + 1) ^ 22 * (1 + x) ^ 2 := by
      rw [abs_mul, abs_mul]
      have hSv : |(ouRep ha_t (φS : H2 at').2 x).re| ≤ C_h * (at' + 1) ^ 22 * (1 + x) ^ 2 :=
        (Complex.abs_re_le_norm _).trans (hSh.2.1.trans (mul_le_mul_of_nonneg_left h14_2 (by positivity)))
      calc |cS| * |Canon.lamS K K' ν βt| * |(ouRep ha_t (φS : H2 at').2 x).re|
          ≤ |cS| * 1 * (C_h * (at' + 1) ^ 22 * (1 + x) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left Et.hlamS_le1 (abs_nonneg _)) hSv (abs_nonneg _) (by positivity)
        _ = |cS| * C_h * (at' + 1) ^ 22 * (1 + x) ^ 2 := by rw [mul_one, ← mul_assoc, ← mul_assoc]
    have h4 : |cA * Canon.lamA K K' ν βt * (ouRep ha_t (φA : H2 at').2 x).re| ≤ |cA| * C_h * (at' + 1) ^ 22 * (1 + x) ^ 2 := by
      rw [abs_mul, abs_mul]
      have hAv : |(ouRep ha_t (φA : H2 at').2 x).re| ≤ C_h * (at' + 1) ^ 22 * (1 + x) ^ 2 :=
        (Complex.abs_re_le_norm _).trans (hAh.2.1.trans (mul_le_mul_of_nonneg_left h14_2 (by positivity)))
      calc |cA| * |Canon.lamA K K' ν βt| * |(ouRep ha_t (φA : H2 at').2 x).re|
          ≤ |cA| * 1 * (C_h * (at' + 1) ^ 22 * (1 + x) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left Et.hlamA_le1 (abs_nonneg _)) hAv (abs_nonneg _) (by positivity)
        _ = |cA| * C_h * (at' + 1) ^ 22 * (1 + x) ^ 2 := by rw [mul_one, ← mul_assoc, ← mul_assoc]
    dsimp only [FM_v]
    have ht1 := abs_add_le (FW_v x - lam_W * (ouRep ha_t (W_col : H2 at').2 x).re + cS * Canon.lamS K K' ν βt * (ouRep ha_t (φS : H2 at').2 x).re)
      (cA * Canon.lamA K K' ν βt * (ouRep ha_t (φA : H2 at').2 x).re)
    have ht2 := abs_add_le (FW_v x - lam_W * (ouRep ha_t (W_col : H2 at').2 x).re)
      (cS * Canon.lamS K K' ν βt * (ouRep ha_t (φS : H2 at').2 x).re)
    have ht3 := abs_sub (FW_v x) (lam_W * (ouRep ha_t (W_col : H2 at').2 x).re)
    generalize (at' + 1) ^ (max k_ld 4 + 22) = P1 at h1 hsum_Cg
    generalize (at' + 1) ^ k_H = P2 at h2 hsum_Cg
    generalize (at' + 1) ^ 22 = P3 at h3 h4 hsum_Cg
    generalize C_g = Cgv at hsum_Cg ⊢
    linarith only [ht1, ht2, ht3, h1, h2, h3, h4, hsum_Cg]

set_option maxHeartbeats 400000 in
/-- Embedding `M_col = W_col - ψS W_col • φS - ψA W_col • φA` into `(ouDomain ha_s)²` via
`ClassicalNeumann` and `embedDom_of_classicalNeumann`. -/
private lemma mixedreact_mode_embed
    {ν N₀ K_strip_in H_in K_s K_g C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq : ℝ}
    {k_ld k_W k_H k_sp : ℕ} {βt a_s N_t lam_W : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν < 1}
    {ha_t : 0 < Canon.a K K' ν βt} (ha_s : 0 < a_s) {Pt_dir : ℝ}
    (Et : CanonCentralEnvAt K K' (ν := ν) (N₀ := N₀) (K_strip := K_strip_in) (H := H_in)
      K_s K_g C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq
      k_ld k_W k_H k_sp βt hν1 hν2 ha_t Pt_dir)
    (hKg_s : K_s + 200 * (max (H_in + 5) 9 + 7) ≤ K_g) (hHin6 : 6 ≤ H_in)
    (hChot0 : 0 ≤ C_hot) (hCh0 : 0 ≤ C_h) (hCH0 : 0 ≤ C_H) (hNt0 : 0 ≤ N_t)
    (W_col : (ouDomain ha_t).prod (ouDomain ha_t))
    (F_W : H2 (Canon.a K K' ν βt)) (FW_u FW_v : ℝ → ℝ)
    (hW_star : star (W_col : H2 (Canon.a K K' ν βt)) = W_col)
    (hlamW_le1 : |lam_W| ≤ 1)
    (hW_eq : (lam_W : ℂ) • (W_col : H2 (Canon.a K K' ν βt)) - Canon.L K K' ν βt hν1 hν2.le ha_t W_col = F_W)
    (hFWuc : ContinuousOn FW_u (Ici 0)) (hFWvc : ContinuousOn FW_v (Ici 0))
    (hFW1_ae : (F_W.1 : ℝ → ℂ) =ᵐ[ouMeasure (Canon.a K K' ν βt)] fun x => (FW_u x : ℂ))
    (hFW2_ae : (F_W.2 : ℝ → ℂ) =ᵐ[ouMeasure (Canon.a K K' ν βt)] fun x => (FW_v x : ℂ))
    (hFW_hot : ∀ x ≥ xof Pt_dir innerC0 (K_s * Real.log Pt_dir),
      |FW_u x| ≤ C_hot * (Canon.a K K' ν βt + 1) ^ (max k_ld 4 + 22) * Pt_dir ^ (-(max (H_in + 5) 9 + 3)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      |FW_v x| ≤ C_hot * (Canon.a K K' ν βt + 1) ^ (max k_ld 4 + 22) * Pt_dir ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ))
    (hW_hot : ∀ x ≥ xof Pt_dir innerC0 (K_g * Real.log Pt_dir),
      |(ouRep ha_t (W_col : H2 (Canon.a K K' ν βt)).1 x).re| +
        |x * (ouRepD ha_t (W_col : H2 (Canon.a K K' ν βt)).1 x).re| ≤
          C_H * (Canon.a K K' ν βt + 1) ^ k_H * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) ∧
      |(ouRep ha_t (W_col : H2 (Canon.a K K' ν βt)).2 x).re| ≤ C_H * (Canon.a K K' ν βt + 1) ^ k_H * (1 + x))
    (hM_star : star ((W_col - Canon.psiS K K' ν βt hν1 hν2.le ha_t (W_col : H2 (Canon.a K K' ν βt)) •
        Canon.phiS K K' ν βt hν1 hν2.le ha_t -
        Canon.psiA K K' ν βt hν1 hν2.le ha_t (W_col : H2 (Canon.a K K' ν βt)) •
        Canon.phiA K K' ν βt hν1 hν2.le ha_t : (ouDomain ha_t).prod (ouDomain ha_t)) : H2 (Canon.a K K' ν βt)) =
      ((W_col - Canon.psiS K K' ν βt hν1 hν2.le ha_t (W_col : H2 (Canon.a K K' ν βt)) •
        Canon.phiS K K' ν βt hν1 hν2.le ha_t -
        Canon.psiA K K' ν βt hν1 hν2.le ha_t (W_col : H2 (Canon.a K K' ν βt)) •
        Canon.phiA K K' ν βt hν1 hν2.le ha_t : (ouDomain ha_t).prod (ouDomain ha_t)) : H2 (Canon.a K K' ν βt)))
    (hM_hot_dir : ∀ x ≥ xof Pt_dir innerC0 (K_g * Real.log Pt_dir),
      let M_col : (ouDomain ha_t).prod (ouDomain ha_t) :=
        W_col - Canon.psiS K K' ν βt hν1 hν2.le ha_t (W_col : H2 (Canon.a K K' ν βt)) •
          Canon.phiS K K' ν βt hν1 hν2.le ha_t -
          Canon.psiA K K' ν βt hν1 hν2.le ha_t (W_col : H2 (Canon.a K K' ν βt)) •
          Canon.phiA K K' ν βt hν1 hν2.le ha_t
      ‖ouRep ha_t (M_col : H2 (Canon.a K K' ν βt)).1 x‖ +
        ‖(x : ℂ) * ouRepD ha_t (M_col : H2 (Canon.a K K' ν βt)).1 x‖ ≤
          (N_t / 4) * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖ouRep ha_t (M_col : H2 (Canon.a K K' ν βt)).2 x‖ ≤ (N_t / 4) * (1 + x) ∧
      ‖(x : ℂ) * ouRepD ha_t (M_col : H2 (Canon.a K K' ν βt)).2 x‖ ≤
        (N_t / 4) * Pt_dir ^ (-1 : ℝ) * (1 + x)) :
    let at' := Canon.a K K' ν βt
    let M_col : (ouDomain ha_t).prod (ouDomain ha_t) :=
      W_col - Canon.psiS K K' ν βt hν1 hν2.le ha_t (W_col : H2 at') •
        Canon.phiS K K' ν βt hν1 hν2.le ha_t -
        Canon.psiA K K' ν βt hν1 hν2.le ha_t (W_col : H2 at') •
        Canon.phiA K K' ν βt hν1 hν2.le ha_t
    let M_s := embedDom ha_t ha_s (M_col : H2 at')
    ((M_s : H2 a_s).1 : ℝ → ℂ) =ᵐ[ouMeasure a_s] ouRep ha_t (M_col : H2 at').1 ∧
    ((M_s : H2 a_s).2 : ℝ → ℂ) =ᵐ[ouMeasure a_s] ouRep ha_t (M_col : H2 at').2 ∧
    ((dilProd ha_s M_s).1 : ℝ → ℂ) =ᵐ[ouMeasure a_s] (fun x => (x : ℂ) * ouRepD ha_t (M_col : H2 at').1 x) ∧
    ((dilProd ha_s M_s).2 : ℝ → ℂ) =ᵐ[ouMeasure a_s] (fun x => (x : ℂ) * ouRepD ha_t (M_col : H2 at').2 x) := by
  intro at' M_col M_s
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  let Pr_t := Canon.prof K K' ν βt
  let φS := Canon.phiS K K' ν βt hν1 hν2.le ha_t
  let φA := Canon.phiA K K' ν βt hν1 hν2.le ha_t
  let ψS := Canon.psiS K K' ν βt hν1 hν2.le ha_t
  let ψA := Canon.psiA K K' ν βt hν1 hν2.le ha_t
  let cS : ℝ := (ψS (W_col : H2 at')).re
  let cA : ℝ := (ψA (W_col : H2 at')).re
  have hcS_conj : conj (ψS (W_col : H2 at')) = ψS (W_col : H2 at') := by rw [← Et.hψS_real, hW_star]
  have hcA_conj : conj (ψA (W_col : H2 at')) = ψA (W_col : H2 at') := by rw [← Et.hψA_real, hW_star]
  have hcS_eq : ψS (W_col : H2 at') = (cS : ℂ) := by
    apply Complex.ext (by simp [cS])
    have := congrArg Complex.im hcS_conj; simp only [Complex.conj_im] at this
    simp only [Complex.ofReal_im]; linarith only [this]
  have hcA_eq : ψA (W_col : H2 at') = (cA : ℂ) := by
    apply Complex.ext (by simp [cA])
    have := congrArg Complex.im hcA_conj; simp only [Complex.conj_im] at this
    simp only [Complex.ofReal_im]; linarith only [this]
  let F_M : H2 at' := F_W - (lam_W : ℂ) • (W_col : H2 at') +
    ((cS * Canon.lamS K K' ν βt : ℝ) : ℂ) • (φS : H2 at') +
    ((cA * Canon.lamA K K' ν βt : ℝ) : ℂ) • (φA : H2 at')
  let FM_u : ℝ → ℝ := fun x => FW_u x - lam_W * (ouRep ha_t (W_col : H2 at').1 x).re +
    cS * Canon.lamS K K' ν βt * (ouRep ha_t (φS : H2 at').1 x).re +
    cA * Canon.lamA K K' ν βt * (ouRep ha_t (φA : H2 at').1 x).re
  let FM_v : ℝ → ℝ := fun x => FW_v x - lam_W * (ouRep ha_t (W_col : H2 at').2 x).re +
    cS * Canon.lamS K K' ν βt * (ouRep ha_t (φS : H2 at').2 x).re +
    cA * Canon.lamA K K' ν βt * (ouRep ha_t (φA : H2 at').2 x).re
  have heq_M : (0 : ℂ) • (M_col : H2 at') -
      coupledOp ha_t hν1 hν2.le Pr_t.Vm Pr_t.Bm (Pr_t.Cm (ν := ν) hν0) (Pr_t.Rm (ν := ν) hν0) M_col = F_M := by
    have hL_M : Canon.L K K' ν βt hν1 hν2.le ha_t M_col =
        Canon.L K K' ν βt hν1 hν2.le ha_t W_col -
          ((cS * Canon.lamS K K' ν βt : ℝ) : ℂ) • (φS : H2 at') -
          ((cA * Canon.lamA K K' ν βt : ℝ) : ℂ) • (φA : H2 at') := by
      change Canon.L K K' ν βt hν1 hν2.le ha_t (W_col - ψS (W_col : H2 at') • φS - ψA (W_col : H2 at') • φA) = _
      rw [map_sub, map_sub, map_smul, map_smul, Et.hφS_eig, Et.hφA_eig, hcS_eq, hcA_eq,
        smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hL_W : Canon.L K K' ν βt hν1 hν2.le ha_t W_col = (lam_W : ℂ) • (W_col : H2 at') - F_W :=
      eq_sub_of_add_eq (by rw [← hW_eq]; abel)
    change (0 : ℂ) • (M_col : H2 at') - Canon.L K K' ν βt hν1 hν2.le ha_t M_col = F_M
    rw [zero_smul, zero_sub, hL_M, hL_W]
    dsimp only [F_M]; abel
  have hfmW1 := mem_formDomain_of_ouDomain ha_t ⟨(W_col : H2 at').1, (Submodule.mem_prod.mp W_col.2).1⟩
  have hfmW2 := mem_formDomain_of_ouDomain ha_t ⟨(W_col : H2 at').2, (Submodule.mem_prod.mp W_col.2).2⟩
  have hfmS1 := mem_formDomain_of_ouDomain ha_t ⟨(φS : H2 at').1, (Submodule.mem_prod.mp φS.2).1⟩
  have hfmS2 := mem_formDomain_of_ouDomain ha_t ⟨(φS : H2 at').2, (Submodule.mem_prod.mp φS.2).2⟩
  have hfmA1 := mem_formDomain_of_ouDomain ha_t ⟨(φA : H2 at').1, (Submodule.mem_prod.mp φA.2).1⟩
  have hfmA2 := mem_formDomain_of_ouDomain ha_t ⟨(φA : H2 at').2, (Submodule.mem_prod.mp φA.2).2⟩
  have hFM_uc : ContinuousOn FM_u (Ici 0) :=
    ((hFWuc.sub (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (ouRep_spec ha_t hfmW1).1))).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (ouRep_spec ha_t hfmS1).1))).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (ouRep_spec ha_t hfmA1).1))
  have hFM_vc : ContinuousOn FM_v (Ici 0) :=
    ((hFWvc.sub (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (ouRep_spec ha_t hfmW2).1))).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (ouRep_spec ha_t hfmS2).1))).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (ouRep_spec ha_t hfmA2).1))
  obtain ⟨hW1_re, _⟩ := ouRep_re_of_star ha_t ⟨(W_col : H2 at').1, (Submodule.mem_prod.mp W_col.2).1⟩ (congrArg Prod.fst hW_star)
  obtain ⟨hW2_re, _⟩ := ouRep_re_of_star ha_t ⟨(W_col : H2 at').2, (Submodule.mem_prod.mp W_col.2).2⟩ (congrArg Prod.snd hW_star)
  obtain ⟨hS1_re, _⟩ := ouRep_re_of_star ha_t ⟨(φS : H2 at').1, (Submodule.mem_prod.mp φS.2).1⟩ (congrArg Prod.fst Et.hφS_star)
  obtain ⟨hS2_re, _⟩ := ouRep_re_of_star ha_t ⟨(φS : H2 at').2, (Submodule.mem_prod.mp φS.2).2⟩ (congrArg Prod.snd Et.hφS_star)
  obtain ⟨hA1_re, _⟩ := ouRep_re_of_star ha_t ⟨(φA : H2 at').1, (Submodule.mem_prod.mp φA.2).1⟩ (congrArg Prod.fst Et.hφA_star)
  obtain ⟨hA2_re, _⟩ := ouRep_re_of_star ha_t ⟨(φA : H2 at').2, (Submodule.mem_prod.mp φA.2).2⟩ (congrArg Prod.snd Et.hφA_star)
  have hFM1_ae : (F_M.1 : ℝ → ℂ) =ᵐ[ouMeasure at'] fun x => (FM_u x : ℂ) := by
    filter_upwards [
      Lp.coeFn_add (F_W.1 - (lam_W : ℂ) • (W_col : H2 at').1 + ((cS * Canon.lamS K K' ν βt : ℝ) : ℂ) • (φS : H2 at').1)
        (((cA * Canon.lamA K K' ν βt : ℝ) : ℂ) • (φA : H2 at').1),
      Lp.coeFn_add (F_W.1 - (lam_W : ℂ) • (W_col : H2 at').1)
        (((cS * Canon.lamS K K' ν βt : ℝ) : ℂ) • (φS : H2 at').1),
      Lp.coeFn_sub F_W.1 ((lam_W : ℂ) • (W_col : H2 at').1),
      Lp.coeFn_smul (lam_W : ℂ) (W_col : H2 at').1,
      Lp.coeFn_smul ((cS * Canon.lamS K K' ν βt : ℝ) : ℂ) (φS : H2 at').1,
      Lp.coeFn_smul ((cA * Canon.lamA K K' ν βt : ℝ) : ℂ) (φA : H2 at').1,
      hFW1_ae, (ouRep_spec ha_t hfmW1).2.1, (ouRep_spec ha_t hfmS1).2.1, (ouRep_spec ha_t hfmA1).2.1,
      ae_ouMeasure_of_pos (b := at') fun x hx => hx] with x ha1 ha2 hs1 hsmW hsmS hsmA hfw hw hs' ha' hx
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha1 ha2 hs1 hsmW hsmS hsmA
    change ((F_W.1 - (lam_W : ℂ) • (W_col : H2 at').1 + ((cS * Canon.lamS K K' ν βt : ℝ) : ℂ) • (φS : H2 at').1 +
      ((cA * Canon.lamA K K' ν βt : ℝ) : ℂ) • (φA : H2 at').1 : Lp ℂ 2 (ouMeasure at')) : ℝ → ℂ) x = _
    rw [ha1, ha2, hs1, hsmW, hsmS, hsmA, hfw, hw, hs', ha',
      (hW1_re x hx.le).1, (hS1_re x hx.le).1, (hA1_re x hx.le).1]
    dsimp only [FM_u]; push_cast; ring
  have hFM2_ae : (F_M.2 : ℝ → ℂ) =ᵐ[ouMeasure at'] fun x => (FM_v x : ℂ) := by
    filter_upwards [
      Lp.coeFn_add (F_W.2 - (lam_W : ℂ) • (W_col : H2 at').2 + ((cS * Canon.lamS K K' ν βt : ℝ) : ℂ) • (φS : H2 at').2)
        (((cA * Canon.lamA K K' ν βt : ℝ) : ℂ) • (φA : H2 at').2),
      Lp.coeFn_add (F_W.2 - (lam_W : ℂ) • (W_col : H2 at').2)
        (((cS * Canon.lamS K K' ν βt : ℝ) : ℂ) • (φS : H2 at').2),
      Lp.coeFn_sub F_W.2 ((lam_W : ℂ) • (W_col : H2 at').2),
      Lp.coeFn_smul (lam_W : ℂ) (W_col : H2 at').2,
      Lp.coeFn_smul ((cS * Canon.lamS K K' ν βt : ℝ) : ℂ) (φS : H2 at').2,
      Lp.coeFn_smul ((cA * Canon.lamA K K' ν βt : ℝ) : ℂ) (φA : H2 at').2,
      hFW2_ae, (ouRep_spec ha_t hfmW2).2.1, (ouRep_spec ha_t hfmS2).2.1, (ouRep_spec ha_t hfmA2).2.1,
      ae_ouMeasure_of_pos (b := at') fun x hx => hx] with x ha1 ha2 hs1 hsmW hsmS hsmA hfw hw hs' ha' hx
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha1 ha2 hs1 hsmW hsmS hsmA
    change ((F_W.2 - (lam_W : ℂ) • (W_col : H2 at').2 + ((cS * Canon.lamS K K' ν βt : ℝ) : ℂ) • (φS : H2 at').2 +
      ((cA * Canon.lamA K K' ν βt : ℝ) : ℂ) • (φA : H2 at').2 : Lp ℂ 2 (ouMeasure at')) : ℝ → ℂ) x = _
    rw [ha1, ha2, hs1, hsmW, hsmS, hsmA, hfw, hw, hs', ha',
      (hW2_re x hx.le).1, (hS2_re x hx.le).1, (hA2_re x hx.le).1]
    dsimp only [FM_v]; push_cast; ring
  let C_g : ℝ := N_t + C_hot * (at' + 1) ^ (max k_ld 4 + 22) + C_H * (at' + 1) ^ k_H +
    (|cS| + |cA|) * C_h * (at' + 1) ^ 22 + 1
  have hCg0 : 0 ≤ C_g := by dsimp only [C_g]; positivity
  obtain ⟨u'', v'', hCN_u, hCN_v⟩ :=
    classicalNeumann_of_real_forced_ode Pr_t ha_t hν1 hν2.le Et.hPEc Et.hPFc M_col hM_star
      F_M FM_u FM_v hFM_uc hFM_vc hFM1_ae hFM2_ae heq_M (X_cut := 3) (C_hot := C_g) (by norm_num) hCg0
      (mixedreact_mode_embed_hot Et hKg_s hHin6 hChot0 hCh0 hCH0 hNt0 W_col FW_u FW_v hlamW_le1
        hFW_hot hW_hot M_col hM_hot_dir)
  exact embedDom_of_classicalNeumann ha_t ha_s M_col hM_star hCN_u hCN_v

set_option maxHeartbeats 400000 in
/-- Regional strip, cold, and hot pointwise bounds on `ouRep ha_t M_col` expressed on the
target `a_s` strip `[xc, xh]`. -/
private lemma mixedreact_mode_close_regions
    {ν s t H₁ H_in K_0 K_s K_g K_h N_t N_M Pt_dir : ℝ}
    (ha_s : 0 < Canon.a K K' ν (Real.exp s)) (ha_t : 0 < Canon.a K K' ν (Real.exp t))
    (hat1 : 1 ≤ Canon.a K K' ν (Real.exp t))
    (hH1_le_Hin : H₁ ≤ H_in) (hHin6 : 6 ≤ H_in)
    (hK0_pos : 0 < K_0)
    (hKs_in : 12 * K_0 + 2 ≤ K_s) (hKs100 : 100 ≤ K_s) (hKg100 : 100 ≤ K_g) (hKs_le_Kg : K_s ≤ K_g)
    (hPtdir100 : 100 ≤ Pt_dir) (hPtb_le_2Psb : Pstar (Canon.a K K' ν (Real.exp t)) ≤ 2 * Pstar (Canon.a K K' ν (Real.exp s)))
    (hPtdir_le_6Psb : Pt_dir ≤ 6 * Pstar (Canon.a K K' ν (Real.exp s)))
    (hPsb_le_3Ptdir : Pstar (Canon.a K K' ν (Real.exp s)) ≤ 3 * Pt_dir)
    (hPsb1 : 1 ≤ Pstar (Canon.a K K' ν (Real.exp s)))
    (hlogPsb_4 : 4 ≤ Real.log (Pstar (Canon.a K K' ν (Real.exp s))))
    (hlogPtdir_4 : 4 ≤ Real.log Pt_dir)
    (hlog_s_2t : Real.log (Pstar (Canon.a K K' ν (Real.exp s))) ≤ 2 * Real.log Pt_dir)
    (hxh2 : 1 + K_h * Real.log (Pstar (Canon.a K K' ν (Real.exp s))) / Pstar (Canon.a K K' ν (Real.exp s)) ≤ 2)
    (hP_xh1 : 1 ≤ xof Pt_dir innerC0 (K_g * Real.log Pt_dir))
    (hxg_le_xh : xof Pt_dir innerC0 (K_g * Real.log Pt_dir) ≤
      1 + K_h * Real.log (Pstar (Canon.a K K' ν (Real.exp s))) / Pstar (Canon.a K K' ν (Real.exp s)))
    (hNt_pos : 0 < N_t) (hNt_le_NM : 8 * (3 : ℝ) ^ H_in * N_t ≤ N_M)
    (M_col : (ouDomain ha_t).prod (ouDomain ha_t))
    (hM_form1 : √(formNormSq ha_t (M_col : H2 (Canon.a K K' ν (Real.exp t))).1 + 1) ≤ N_t)
    (hM_form2 : √(formNormSq ha_t (M_col : H2 (Canon.a K K' ν (Real.exp t))).2 + 1) ≤ N_t)
    (hM_strip : ∀ η : ℝ, |η| ≤ K_g * Real.log Pt_dir → -(K_s * Real.log Pt_dir) ≤ η →
      ‖ouRep ha_t (M_col : H2 (Canon.a K K' ν (Real.exp t))).1 (xof Pt_dir innerC0 η)‖ ≤ N_t ∧
      ‖ouRep ha_t (M_col : H2 (Canon.a K K' ν (Real.exp t))).2 (xof Pt_dir innerC0 η)‖ ≤ N_t)
    (hM_hot_dir : ∀ x ≥ xof Pt_dir innerC0 (K_g * Real.log Pt_dir),
      ‖ouRep ha_t (M_col : H2 (Canon.a K K' ν (Real.exp t))).1 x‖ +
        ‖(x : ℂ) * ouRepD ha_t (M_col : H2 (Canon.a K K' ν (Real.exp t))).1 x‖ ≤
          (N_t / 4) * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖ouRep ha_t (M_col : H2 (Canon.a K K' ν (Real.exp t))).2 x‖ ≤ (N_t / 4) * (1 + x) ∧
      ‖(x : ℂ) * ouRepD ha_t (M_col : H2 (Canon.a K K' ν (Real.exp t))).2 x‖ ≤
        (N_t / 4) * Pt_dir ^ (-1 : ℝ) * (1 + x)) :
    let as := Canon.a K K' ν (Real.exp s)
    let at' := Canon.a K K' ν (Real.exp t)
    let Ps_b := Pstar as
    let xc := 1 - K_0 * Real.log Ps_b / Ps_b
    let xh := 1 + K_h * Real.log Ps_b / Ps_b
    (∀ x ∈ Icc xc xh,
      ‖ouRep ha_t (M_col : H2 at').1 x‖ ≤ N_M ∧ ‖ouRep ha_t (M_col : H2 at').2 x‖ ≤ N_M) ∧
    (∀ x : ℝ, 0 < x → x ≤ xc →
      ‖ouRep ha_t (M_col : H2 at').1 x‖ ≤ N_M * √Ps_b ∧
      ‖ouRep ha_t (M_col : H2 at').2 x‖ ≤ N_M * √Ps_b) ∧
    (∀ x ≥ xh,
      ‖ouRep ha_t (M_col : H2 at').1 x‖ ≤ N_M * Ps_b ^ (-H₁) * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖ouRep ha_t (M_col : H2 at').2 x‖ ≤ N_M * (1 + x)) := by
  intro as at' Ps_b xc xh
  let _ := ha_s
  let Pt_b := Pstar at'
  let x_g_dir := xof Pt_dir innerC0 (K_g * Real.log Pt_dir)
  have hPsb0 : 0 < Ps_b := by linarith only [hPsb1]
  have hPtdir0 : 0 < Pt_dir := by linarith only [hPtdir100]
  have h3H : (1 : ℝ) ≤ (3 : ℝ) ^ H_in := Real.one_le_rpow (by norm_num) (by linarith only [hHin6])
  have hNt_le_NM1 : N_t ≤ N_M := (by nlinarith only [h3H, hNt_pos] : N_t ≤ 8 * (3 : ℝ) ^ H_in * N_t).trans hNt_le_NM
  have h3Nt : 3 * N_t ≤ N_M := (by nlinarith only [h3H, hNt_pos] : 3 * N_t ≤ 8 * (3 : ℝ) ^ H_in * N_t).trans hNt_le_NM
  have hM_strip_wide : ∀ x ∈ Icc xc xh,
      ‖ouRep ha_t (M_col : H2 at').1 x‖ ≤ N_M ∧ ‖ouRep ha_t (M_col : H2 at').2 x‖ ≤ N_M := by
    intro x hx
    rcases le_or_gt x x_g_dir with hle | hgt
    · let η_t : ℝ := innerC0 + Pt_dir * (x - 1)
      have hxη : x = xof Pt_dir innerC0 η_t := by dsimp only [η_t, xof]; field_simp [hPtdir0.ne']; ring
      have hη_lo : -(K_s * Real.log Pt_dir) ≤ η_t := by
        have h1 : 1 - x ≤ K_0 * Real.log Ps_b / Ps_b := by dsimp only [xc] at hx; linarith only [hx.1]
        have hrat : Pt_dir / Ps_b ≤ 6 := (div_le_iff₀ hPsb0).mpr hPtdir_le_6Psb
        have h2 : Pt_dir * (1 - x) ≤ 12 * K_0 * Real.log Pt_dir := by
          calc Pt_dir * (1 - x) ≤ Pt_dir * (K_0 * Real.log Ps_b / Ps_b) := mul_le_mul_of_nonneg_left h1 hPtdir0.le
            _ = (Pt_dir / Ps_b) * (K_0 * Real.log Ps_b) := by ring
            _ ≤ 6 * (K_0 * (2 * Real.log Pt_dir)) :=
                mul_le_mul hrat (mul_le_mul_of_nonneg_left hlog_s_2t hK0_pos.le) (by positivity) (by norm_num)
            _ = 12 * K_0 * Real.log Pt_dir := by ring
        have hc0 := innerC0_bounds
        have h3 := mul_le_mul_of_nonneg_right hKs_in (by linarith only [hlogPtdir_4] : 0 ≤ Real.log Pt_dir)
        dsimp only [η_t]; linarith only [h2, hc0.1, hlogPtdir_4, h3]
      have hη_hi : η_t ≤ K_g * Real.log Pt_dir := by
        dsimp only [x_g_dir, xof] at hle
        have h1 := (le_div_iff₀ hPtdir0).mp (by linarith only [hle] : x - 1 ≤ (K_g * Real.log Pt_dir - innerC0) / Pt_dir)
        dsimp only [η_t]; linarith only [h1]
      have hη_lo_g : -(K_g * Real.log Pt_dir) ≤ η_t := by
        have h1' := mul_le_mul_of_nonneg_right hKs_le_Kg (by linarith only [hlogPtdir_4] : 0 ≤ Real.log Pt_dir)
        linarith only [hη_lo, h1']
      have hres := hM_strip η_t (abs_le.mpr ⟨hη_lo_g, hη_hi⟩) hη_lo
      rw [← hxη] at hres
      exact ⟨hres.1.trans hNt_le_NM1, hres.2.trans hNt_le_NM1⟩
    · have hh := hM_hot_dir x hgt.le
      have hx0 : 0 ≤ x := by linarith only [hP_xh1, hgt]
      have hx2 : x ≤ 2 := hx.2.trans hxh2
      have hPH1 : Pt_dir ^ (-H_in) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hPtdir100]) (by linarith only [hHin6])
      have h1x54 : (1 + x) ^ (5 / 4 : ℝ) ≤ 9 := by
        have h1 : (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0]) (by norm_num)
        rw [Real.rpow_two] at h1
        nlinarith only [h1, hx0, hx2]
      refine ⟨?_, ?_⟩
      · have h1 : ‖ouRep ha_t (M_col : H2 at').1 x‖ ≤ (N_t / 4) * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) := by
          linarith only [hh.1, norm_nonneg ((x : ℂ) * ouRepD ha_t (M_col : H2 at').1 x)]
        have h2 : (N_t / 4) * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) ≤ (N_t / 4) * 1 * 9 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPH1 (by positivity)) h1x54 (Real.rpow_nonneg (by linarith only [hx0]) _) (by positivity)
        have h3 : (N_t / 4) * 1 * 9 ≤ N_M := (by nlinarith only [h3H, hNt_pos] : (N_t / 4) * 1 * 9 ≤ 8 * (3 : ℝ) ^ H_in * N_t).trans hNt_le_NM
        exact (h1.trans h2).trans h3
      · exact (hh.2.1.trans (by nlinarith only [hNt_pos, hx2] : (N_t / 4) * (1 + x) ≤ N_t)).trans hNt_le_NM1
  have hM_at1 : ‖ouRep ha_t (M_col : H2 at').1 1‖ ≤ N_t ∧ ‖ouRep ha_t (M_col : H2 at').2 1‖ ≤ N_t := by
    have hx1 : (1 : ℝ) = xof Pt_dir innerC0 innerC0 := by unfold xof; simp
    have hc0 := innerC0_bounds
    have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
    have hres := hM_strip innerC0 (by nlinarith only [hc2, hKg100, hlogPtdir_4])
      (by nlinarith only [hc0.1, hKs100, hlogPtdir_4])
    rwa [← hx1] at hres
  have hM_cold_wide : ∀ x : ℝ, 0 < x → x ≤ xc →
      ‖ouRep ha_t (M_col : H2 at').1 x‖ ≤ N_M * √Ps_b ∧
      ‖ouRep ha_t (M_col : H2 at').2 x‖ ≤ N_M * √Ps_b := by
    intro x hx0 hxxc
    have hx1 : x ≤ 1 := hxxc.trans (by
      dsimp only [xc]
      have : 0 ≤ K_0 * Real.log Ps_b / Ps_b := div_nonneg (mul_nonneg hK0_pos.le (by linarith only [hlogPsb_4])) hPsb0.le
      linarith only [this])
    have hexp_le_sqrt : Real.exp (at' / 4) ≤ 2 * √Ps_b := by
      have hsq : Real.exp (at' / 4) ^ 2 ≤ (2 * √Ps_b) ^ 2 := by
        have h1 : Real.exp (at' / 4) ^ 2 = Real.exp (at' / 2) := by rw [sq, ← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (at' / 2) ≤ Pt_b := by
          have hsq1 : (1 : ℝ) ≤ √at' := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hat1
          calc Real.exp (at' / 2) = 1 * Real.exp (at' / 2) := (one_mul _).symm
            _ ≤ √at' * Real.exp (at' / 2) := mul_le_mul_of_nonneg_right hsq1 (Real.exp_pos _).le
            _ ≤ Pt_b := (Pstar_bounds hat1).1
        rw [h1, mul_pow, Real.sq_sqrt hPsb0.le]
        linarith only [h2, hPtb_le_2Psb, hPsb0]
      exact le_of_sq_le_sq hsq (by positivity)
    have h1_le_sqP : (1 : ℝ) ≤ √Ps_b := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hPsb1
    have hso1 := cold_sobolev_of_formNormSq ha_t ⟨(M_col : H2 at').1, (Submodule.mem_prod.mp M_col.2).1⟩ hx0 hx1
    have hso2 := cold_sobolev_of_formNormSq ha_t ⟨(M_col : H2 at').2, (Submodule.mem_prod.mp M_col.2).2⟩ hx0 hx1
    have hterm1 : Real.exp (at' / 4) * √(formNormSq ha_t (M_col : H2 at').1 + 1) ≤ 2 * N_t * √Ps_b := by
      calc Real.exp (at' / 4) * √(formNormSq ha_t (M_col : H2 at').1 + 1)
          ≤ (2 * √Ps_b) * N_t := mul_le_mul hexp_le_sqrt hM_form1 (Real.sqrt_nonneg _) (by positivity)
        _ = 2 * N_t * √Ps_b := by ring
    have hterm2 : Real.exp (at' / 4) * √(formNormSq ha_t (M_col : H2 at').2 + 1) ≤ 2 * N_t * √Ps_b := by
      calc Real.exp (at' / 4) * √(formNormSq ha_t (M_col : H2 at').2 + 1)
          ≤ (2 * √Ps_b) * N_t := mul_le_mul hexp_le_sqrt hM_form2 (Real.sqrt_nonneg _) (by positivity)
        _ = 2 * N_t * √Ps_b := by ring
    have h1b : N_t ≤ (N_M - 2 * N_t) * √Ps_b :=
      (le_mul_of_one_le_right hNt_pos.le h1_le_sqP).trans (mul_le_mul_of_nonneg_right (by linarith only [h3Nt]) (Real.sqrt_nonneg _))
    exact ⟨by linarith only [hso1, hM_at1.1, h1b, hterm1], by linarith only [hso2, hM_at1.2, h1b, hterm2]⟩
  have hM_hot_s : ∀ x ≥ xh,
      ‖ouRep ha_t (M_col : H2 at').1 x‖ ≤ N_M * Ps_b ^ (-H₁) * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖ouRep ha_t (M_col : H2 at').2 x‖ ≤ N_M * (1 + x) := by
    intro x hx
    have hx_xg : x_g_dir ≤ x := hxg_le_xh.trans hx
    have hh := hM_hot_dir x hx_xg
    have hx0 : 0 ≤ x := by linarith only [hP_xh1, hx_xg]
    have hP_rat : Pt_dir ^ (-H_in) ≤ (3 : ℝ) ^ H_in * Ps_b ^ (-H₁) := by
      have h1 : Pt_dir ^ (-H_in) ≤ (Ps_b / 3) ^ (-H_in) :=
        Real.rpow_le_rpow_of_nonpos (div_pos hPsb0 (by norm_num))
          ((div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr (by linarith only [hPsb_le_3Ptdir])) (by linarith only [hHin6])
      have h2 : (Ps_b / 3) ^ (-H_in) = (3 : ℝ) ^ H_in * Ps_b ^ (-H_in) := by
        rw [Real.div_rpow hPsb0.le (by norm_num : (0 : ℝ) ≤ 3),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul, mul_comm]
      have h3 : Ps_b ^ (-H_in) ≤ Ps_b ^ (-H₁) :=
        Real.rpow_le_rpow_of_exponent_le hPsb1 (by linarith only [hH1_le_Hin])
      calc Pt_dir ^ (-H_in) ≤ (3 : ℝ) ^ H_in * Ps_b ^ (-H_in) := by rw [← h2]; exact h1
        _ ≤ (3 : ℝ) ^ H_in * Ps_b ^ (-H₁) := mul_le_mul_of_nonneg_left h3 (by positivity)
    refine ⟨?_, ?_⟩
    · have h1 : ‖ouRep ha_t (M_col : H2 at').1 x‖ ≤ (N_t / 4) * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) := by
        linarith only [hh.1, norm_nonneg ((x : ℂ) * ouRepD ha_t (M_col : H2 at').1 x)]
      calc ‖ouRep ha_t (M_col : H2 at').1 x‖
          ≤ (N_t / 4) * ((3 : ℝ) ^ H_in * Ps_b ^ (-H₁)) * (1 + x) ^ (5 / 4 : ℝ) :=
            h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_rat (by positivity))
              (Real.rpow_nonneg (by linarith only [hx0]) _))
        _ = ((N_t / 4) * (3 : ℝ) ^ H_in) * Ps_b ^ (-H₁) * (1 + x) ^ (5 / 4 : ℝ) := by ring
        _ ≤ N_M * Ps_b ^ (-H₁) * (1 + x) ^ (5 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              ((show (N_t / 4) * (3 : ℝ) ^ H_in ≤ 8 * (3 : ℝ) ^ H_in * N_t by
                have hpos : 0 ≤ N_t * (3 : ℝ) ^ H_in := by positivity
                linarith only [hpos]).trans hNt_le_NM)
              (Real.rpow_nonneg hPsb0.le _)) (Real.rpow_nonneg (by linarith only [hx0]) _)
    · exact hh.2.1.trans (mul_le_mul_of_nonneg_right (by linarith only [hNt_pos, hNt_le_NM1]) (by linarith only [hx0]))
  exact ⟨hM_strip_wide, hM_cold_wide, hM_hot_s⟩

set_option maxHeartbeats 600000 in
/-- Closing step for a single embedded complementary mode `M_s = embedDom ha_t ha_s M_col`:
combines `mixedreact_mode_close_regions` + `mixedreact_h_ts_wide` + `mixedreact_op_identity` +
`norm_in_s_of_t_and_hot`. -/
private lemma mixedreact_mode_close
    {ν s t H₁ H_in K_0 K_s K_g K_h Cd G4 N_t N_M Pt_dir C_h_fac C_out C_n B_M : ℝ} {k_0 D_M : ℕ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (ha_s : 0 < Canon.a K K' ν (Real.exp s)) (ha_t : 0 < Canon.a K K' ν (Real.exp t))
    (has800 : 800 ≤ Canon.a K K' ν (Real.exp s)) (hat1 : 1 ≤ Canon.a K K' ν (Real.exp t))
    (hdiff : |Canon.a K K' ν (Real.exp t) - Canon.a K K' ν (Real.exp s)| ≤ 1)
    (hH₁ : 1 ≤ H₁) (hH1_le_Hin : H₁ ≤ H_in) (hHin6 : 6 ≤ H_in)
    (hK0_pos : 0 < K_0) (hK0_le_Kh : K_0 ≤ K_h)
    (hKs_in : 12 * K_0 + 2 ≤ K_s) (hKs100 : 100 ≤ K_s) (hKg100 : 100 ≤ K_g) (hKs_le_Kg : K_s ≤ K_g)
    (hCd0 : 0 < Cd) (hG40 : 0 < G4)
    (hPtdir100 : 100 ≤ Pt_dir) (hPtb_le_2Psb : Pstar (Canon.a K K' ν (Real.exp t)) ≤ 2 * Pstar (Canon.a K K' ν (Real.exp s)))
    (hPtdir_le_6Psb : Pt_dir ≤ 6 * Pstar (Canon.a K K' ν (Real.exp s)))
    (hPsb_le_3Ptdir : Pstar (Canon.a K K' ν (Real.exp s)) ≤ 3 * Pt_dir)
    (hPsb1 : 1 ≤ Pstar (Canon.a K K' ν (Real.exp s)))
    (hlogPsb_4 : 4 ≤ Real.log (Pstar (Canon.a K K' ν (Real.exp s))))
    (hlogPtdir_4 : 4 ≤ Real.log Pt_dir)
    (hlog_s_2t : Real.log (Pstar (Canon.a K K' ν (Real.exp s))) ≤ 2 * Real.log Pt_dir)
    (hKh_step : K_h * Real.log (Pstar (Canon.a K K' ν (Real.exp s))) / Pstar (Canon.a K K' ν (Real.exp s)) ≤
      1 / Canon.a K K' ν (Real.exp s))
    (hxh2 : 1 + K_h * Real.log (Pstar (Canon.a K K' ν (Real.exp s))) / Pstar (Canon.a K K' ν (Real.exp s)) ≤ 2)
    (hP_xh1 : 1 ≤ xof Pt_dir innerC0 (K_g * Real.log Pt_dir))
    (hP_xh32 : xof Pt_dir innerC0 (K_g * Real.log Pt_dir) ≤ 3 / 2)
    (hxg_le_xh : xof Pt_dir innerC0 (K_g * Real.log Pt_dir) ≤
      1 + K_h * Real.log (Pstar (Canon.a K K' ν (Real.exp s))) / Pstar (Canon.a K K' ν (Real.exp s)))
    (hNt_pos : 0 < N_t) (hNM_pos : 0 < N_M) (hNM_eq : N_M = B_M * (Canon.a K K' ν (Real.exp s) + 1) ^ k_0)
    (hNt_le_NM : 8 * (3 : ℝ) ^ H_in * N_t ≤ N_M)
    (hChfac0 : 0 < C_h_fac)
    (hChfac_def : C_h_fac = 2 * Cd * √(4 * G4 + 128 * Real.exp 1 * K_h + 4) + 1)
    (hCout_def : C_out = C_h_fac * B_M + 1)
    (hCn_def : C_n = 4 * (Real.exp (9 / 4) + √G4) * B_M + 1)
    (hDM_def : D_M = k_0 + 3)
    (hPr_s : IsCanonProf K K' ν (Real.exp s) (Canon.prof K K' ν (Real.exp s)))
    (hPr_t : IsCanonProf K K' ν (Real.exp t) (Canon.prof K K' ν (Real.exp t)))
    (hG4_as : IntegrableOn (fun x : ℝ => (1 + x) ^ 4 * Real.exp (-(Canon.a K K' ν (Real.exp s) * x ^ 2) / 2)) (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * Real.exp (-(Canon.a K K' ν (Real.exp s) * x ^ 2) / 2) ≤ G4)
    (hE_all_raw : ∀ x : ℝ, |(profE K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) x -
        profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x) /
        √(profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x)| ≤
      Cd * (Canon.a K K' ν (Real.exp s)) ^ 2 * Pstar (Canon.a K K' ν (Real.exp s)) * |t - s|)
    (hF_le2_raw : ∀ x : ℝ, x ≤ 2 →
      |(profE K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) x * asmF K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) (max x 0) -
        profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x * asmF K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) (max x 0)) /
        √(profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x)| ≤
      Cd * (Canon.a K K' ν (Real.exp s)) ^ 2 * Pstar (Canon.a K K' ν (Real.exp s)) * |t - s|)
    (hCold_raw : ∀ x : ℝ, 0 ≤ x →
      x ≤ 1 - K_0 * Real.log (Pstar (Canon.a K K' ν (Real.exp s))) / Pstar (Canon.a K K' ν (Real.exp s)) →
      |(profE K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) x -
        profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x) /
        √(profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x)| ≤
        Cd * Canon.a K K' ν (Real.exp s) * Pstar (Canon.a K K' ν (Real.exp s)) ^ (-(1 : ℝ)) * |t - s| ∧
      |(profE K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) x * asmF K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) (max x 0) -
        profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x * asmF K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) (max x 0)) /
        √(profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x)| ≤
        Cd * Canon.a K K' ν (Real.exp s) * Pstar (Canon.a K K' ν (Real.exp s)) ^ (-(1 : ℝ)) * |t - s|)
    (hHot_raw : ∀ x : ℝ,
      1 + K_0 * Real.log (Pstar (Canon.a K K' ν (Real.exp s))) / Pstar (Canon.a K K' ν (Real.exp s)) ≤ x →
      x ≤ 2 →
      |(profE K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) x * asmF K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) (max x 0) -
        profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x * asmF K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) (max x 0)) /
        √(profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x)| ≤
        Cd * Pstar (Canon.a K K' ν (Real.exp s)) ^ (-(1 : ℝ)) * |t - s|)
    (hRem_raw : ∀ x : ℝ, 2 < x →
      |(profE K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) x * asmF K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) (max x 0) -
        profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x * asmF K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) (max x 0)) /
        √(profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x)| ≤
        Cd * Pstar (Canon.a K K' ν (Real.exp s)) ^ (-(3 : ℝ)) * (1 + x) * |t - s|)
    (M_col : (ouDomain ha_t).prod (ouDomain ha_t))
    (hM_norm_t : ‖(M_col : H2 (Canon.a K K' ν (Real.exp t)))‖ ≤ N_t)
    (hM_dil_t : ‖dilProd ha_t M_col‖ ≤ N_t)
    (hM_form1 : √(formNormSq ha_t (M_col : H2 (Canon.a K K' ν (Real.exp t))).1 + 1) ≤ N_t)
    (hM_form2 : √(formNormSq ha_t (M_col : H2 (Canon.a K K' ν (Real.exp t))).2 + 1) ≤ N_t)
    (hM_strip : ∀ η : ℝ, |η| ≤ K_g * Real.log Pt_dir → -(K_s * Real.log Pt_dir) ≤ η →
      ‖ouRep ha_t (M_col : H2 (Canon.a K K' ν (Real.exp t))).1 (xof Pt_dir innerC0 η)‖ ≤ N_t ∧
      ‖ouRep ha_t (M_col : H2 (Canon.a K K' ν (Real.exp t))).2 (xof Pt_dir innerC0 η)‖ ≤ N_t)
    (hM_hot_dir : ∀ x ≥ xof Pt_dir innerC0 (K_g * Real.log Pt_dir),
      ‖ouRep ha_t (M_col : H2 (Canon.a K K' ν (Real.exp t))).1 x‖ +
        ‖(x : ℂ) * ouRepD ha_t (M_col : H2 (Canon.a K K' ν (Real.exp t))).1 x‖ ≤
          (N_t / 4) * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖ouRep ha_t (M_col : H2 (Canon.a K K' ν (Real.exp t))).2 x‖ ≤ (N_t / 4) * (1 + x) ∧
      ‖(x : ℂ) * ouRepD ha_t (M_col : H2 (Canon.a K K' ν (Real.exp t))).2 x‖ ≤
        (N_t / 4) * Pt_dir ^ (-1 : ℝ) * (1 + x))
    (hMs1_ae : ((embedDom ha_t ha_s (M_col : H2 (Canon.a K K' ν (Real.exp t))) : H2 (Canon.a K K' ν (Real.exp s))).1 : ℝ → ℂ)
      =ᵐ[ouMeasure (Canon.a K K' ν (Real.exp s))] ouRep ha_t (M_col : H2 (Canon.a K K' ν (Real.exp t))).1)
    (hMs2_ae : ((embedDom ha_t ha_s (M_col : H2 (Canon.a K K' ν (Real.exp t))) : H2 (Canon.a K K' ν (Real.exp s))).2 : ℝ → ℂ)
      =ᵐ[ouMeasure (Canon.a K K' ν (Real.exp s))] ouRep ha_t (M_col : H2 (Canon.a K K' ν (Real.exp t))).2)
    (hMsD1_ae : ((dilProd ha_s (embedDom ha_t ha_s (M_col : H2 (Canon.a K K' ν (Real.exp t))))).1 : ℝ → ℂ)
      =ᵐ[ouMeasure (Canon.a K K' ν (Real.exp s))] fun x => (x : ℂ) * ouRepD ha_t (M_col : H2 (Canon.a K K' ν (Real.exp t))).1 x)
    (hMsD2_ae : ((dilProd ha_s (embedDom ha_t ha_s (M_col : H2 (Canon.a K K' ν (Real.exp t))))).2 : ℝ → ℂ)
      =ᵐ[ouMeasure (Canon.a K K' ν (Real.exp s))] fun x => (x : ℂ) * ouRepD ha_t (M_col : H2 (Canon.a K K' ν (Real.exp t))).2 x) :
    let as := Canon.a K K' ν (Real.exp s)
    let at' := Canon.a K K' ν (Real.exp t)
    let Pr_s := Canon.prof K K' ν (Real.exp s)
    let Pr_t := Canon.prof K K' ν (Real.exp t)
    let M_s := embedDom ha_t ha_s (M_col : H2 at')
    let h_m := mixedReactH K K' ν s t ha_s M_s
    (∀ᵐ x ∂(ouMeasure as),
      h_m x =
        (((Pr_t.E x - Pr_s.E x) / √(Pr_s.E x) : ℝ) : ℂ) * (M_s : H2 as).1 x +
        (((Pr_t.F x - Pr_s.F x) / √(Pr_s.E x) : ℝ) : ℂ) * (M_s : H2 as).2 x) ∧
    ‖h_m‖ ≤ C_out * (as + 1) ^ D_M * |t - s| ∧
    coupledOpFixedSpace ha_s hν1 hν2.le Pr_t at' M_s - Pr_s.L ha_s hν1 hν2.le M_s =
      ((at' - as : ℝ) : ℂ) • (-dilProd ha_s M_s) +
      ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • ((M_s : H2 as).1, (0 : Lp ℂ 2 (ouMeasure as))) +
      R10.burnSource (a := as) ν Pr_s h_m ∧
    ‖(M_s : H2 as)‖ + ‖-dilProd ha_s M_s‖ ≤ C_n * (as + 1) ^ D_M := by
  intro as at' Pr_s Pr_t M_s h_m
  let Ps_b := Pstar as
  let xc := 1 - K_0 * Real.log Ps_b / Ps_b
  let xh := 1 + K_h * Real.log Ps_b / Ps_b
  let x_g_dir := xof Pt_dir innerC0 (K_g * Real.log Pt_dir)
  have hPsb0 : 0 < Ps_b := by linarith only [hPsb1]
  have hPtdir0 : 0 < Pt_dir := by linarith only [hPtdir100]
  have has1_ge : 1 ≤ as + 1 := by linarith only [has800]
  have h3H : (1 : ℝ) ≤ (3 : ℝ) ^ H_in := Real.one_le_rpow (by norm_num) (by linarith only [hHin6])
  have hNt_le_NM1 : N_t ≤ N_M := (by nlinarith only [h3H, hNt_pos] : N_t ≤ 8 * (3 : ℝ) ^ H_in * N_t).trans hNt_le_NM
  obtain ⟨hM_strip_wide, hM_cold_wide, hM_hot_s⟩ :=
    mixedreact_mode_close_regions ha_s ha_t hat1 hH1_le_Hin hHin6 hK0_pos hKs_in hKs100 hKg100 hKs_le_Kg
      hPtdir100 hPtb_le_2Psb hPtdir_le_6Psb hPsb_le_3Ptdir hPsb1 hlogPsb_4 hlogPtdir_4 hlog_s_2t hxh2
      hP_xh1 hxg_le_xh hNt_pos hNt_le_NM M_col hM_form1 hM_form2 hM_strip hM_hot_dir
  -- Apply `mixedreact_h_ts_wide` and `mixedreact_op_identity`
  have hEs_pos : ∀ x : ℝ, 0 < Pr_s.E x := fun x => by rw [hPr_s.1]; unfold profE; exact Real.exp_pos _
  let α : ℝ → ℝ := fun x => (Pr_t.E x - Pr_s.E x) / √(Pr_s.E x)
  let β_c : ℝ → ℝ := fun x => (Pr_t.F x - Pr_s.F x) / √(Pr_s.E x)
  have hα_m : Measurable α := (Pr_t.hE.sub Pr_s.hE).div (Real.continuous_sqrt.measurable.comp Pr_s.hE)
  have hβ_m : Measurable β_c := (Pr_t.hF.sub Pr_s.hF).div (Real.continuous_sqrt.measurable.comp Pr_s.hE)
  have hα_eq : ∀ x : ℝ, α x = (profE K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) x -
      profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x) /
      √(profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x) := fun x => by
    dsimp only [α]; rw [hPr_s.1, hPr_t.1]
  have hβ_eq : ∀ x : ℝ, β_c x = (profE K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) x *
      asmF K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) (max x 0) -
      profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x *
      asmF K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) (max x 0)) /
      √(profE K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) x) := fun x => by
    dsimp only [β_c]; rw [hPr_s.1, congrFun hPr_s.2.2 x, congrFun hPr_t.2.2 x]
  have hMc_ae : ∀ᵐ x ∂(ouMeasure as), 0 ≤ x → x ≤ xc →
      ‖(M_s : H2 as).1 x‖ ≤ N_M * √Ps_b ∧ ‖(M_s : H2 as).2 x‖ ≤ N_M * √Ps_b := by
    filter_upwards [hMs1_ae, hMs2_ae, ae_ouMeasure_of_pos (b := as) fun x hx => hx] with x h1 h2 hx _ hxxc
    rw [h1, h2]; exact hM_cold_wide x hx hxxc
  have hMm_ae : ∀ᵐ x ∂(ouMeasure as), xc ≤ x → x ≤ xh →
      ‖(M_s : H2 as).1 x‖ ≤ N_M ∧ ‖(M_s : H2 as).2 x‖ ≤ N_M := by
    filter_upwards [hMs1_ae, hMs2_ae] with x h1 h2 hxc hxh
    rw [h1, h2]; exact hM_strip_wide x ⟨hxc, hxh⟩
  have hMh_ae : ∀ᵐ x ∂(ouMeasure as), xh ≤ x →
      ‖(M_s : H2 as).1 x‖ ≤ N_M * Ps_b ^ (-H₁) * (1 + x) ^ ((5 : ℝ) / 4) ∧
      ‖(M_s : H2 as).2 x‖ ≤ N_M * (1 + x) := by
    filter_upwards [hMs1_ae, hMs2_ae] with x h1 h2 hxh
    rw [h1, h2]; exact hM_hot_s x hxh
  have hHot_wide : ∀ x : ℝ, xh ≤ x → x ≤ 2 → |β_c x| ≤ Cd * Ps_b ^ (-(1 : ℝ)) * |t - s| := fun x hxh hx2 => by
    rw [hβ_eq x]
    have hxh0_le : 1 + K_0 * Real.log Ps_b / Ps_b ≤ xh := by
      dsimp only [xh]
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK0_le_Kh (by linarith only [hlogPsb_4])) hPsb0.le
      linarith only [this]
    exact hHot_raw x (hxh0_le.trans hxh) hx2
  obtain ⟨hh_ae, hh_norm_raw⟩ := mixedreact_h_ts_wide (by linarith only [has800]) hPsb1 rfl hH₁ hCd0 hK0_pos hK0_le_Kh
    hKh_step hxh2 rfl rfl (abs_nonneg _) hNM_pos.le hG40 hG4_as hα_m hβ_m
    (fun x => by rw [hα_eq x]; exact hE_all_raw x)
    (fun x hx2 => by rw [hβ_eq x]; exact hF_le2_raw x hx2)
    (fun x hx0 hxxc => by rw [hα_eq x, hβ_eq x]; exact hCold_raw x hx0 hxxc)
    hHot_wide (fun x hx2 => by rw [hβ_eq x]; exact hRem_raw x hx2)
    (M_s : H2 as).1 (M_s : H2 as).2 hMc_ae hMm_ae hMh_ae
  have hh_norm : ‖h_m‖ ≤ C_out * (as + 1) ^ D_M * |t - s| := by
    have has3 : as ^ 3 ≤ (as + 1) ^ 3 := pow_le_pow_left₀ ha_s.le (by linarith only) 3
    calc ‖h_m‖ ≤ C_h_fac * as ^ 3 * N_M * |t - s| := by rw [hChfac_def]; exact hh_norm_raw
      _ ≤ C_h_fac * (as + 1) ^ 3 * (B_M * (as + 1) ^ k_0) * |t - s| := by
          rw [← hNM_eq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left has3 hChfac0.le) hNM_pos.le) (abs_nonneg _)
      _ = (C_h_fac * B_M) * (as + 1) ^ (k_0 + 3) * |t - s| := by
          rw [pow_add]; generalize (as + 1) ^ k_0 = P0; generalize (as + 1) ^ 3 = P3; ring
      _ ≤ C_out * (as + 1) ^ D_M * |t - s| := by
          rw [hCout_def, hDM_def]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only) (by positivity)) (abs_nonneg _)
  have hop_id := mixedreact_op_identity (at' := at') ha_s hν1 hν2.le Pr_s Pr_t hEs_pos M_s h_m hh_ae
  -- `X_s²` norm bounds on `M_s` and `-dilProd ha_s M_s`
  have hhot3_all : ∀ x ≥ 3,
      ‖ouRep ha_t (M_col : H2 at').1 x‖ ≤ N_M * (1 + x) ^ 2 ∧
      ‖ouRep ha_t (M_col : H2 at').2 x‖ ≤ N_M * (1 + x) ^ 2 ∧
      ‖(x : ℂ) * ouRepD ha_t (M_col : H2 at').1 x‖ ≤ N_M * (1 + x) ^ 2 ∧
      ‖(x : ℂ) * ouRepD ha_t (M_col : H2 at').2 x‖ ≤ N_M * (1 + x) ^ 2 := fun x hx3 => by
    have hx_xg : x_g_dir ≤ x := hP_xh32.trans (by linarith only [hx3])
    have hh := hM_hot_dir x hx_xg
    have h1x : 1 ≤ 1 + x := by linarith only [hx3]
    have h1x_2 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [h1x]
    have h54_2 : (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ 2 := by
      rw [show (1 + x) ^ 2 = (1 + x) ^ (2 : ℝ) by norm_cast]
      exact Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
    have hPH1 : Pt_dir ^ (-H_in) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hPtdir100]) (by linarith only [hHin6])
    have hP1 : Pt_dir ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hPtdir100]) (by norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : ‖ouRep ha_t (M_col : H2 at').1 x‖ ≤ (N_t / 4) * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) := by
        linarith only [hh.1, norm_nonneg ((x : ℂ) * ouRepD ha_t (M_col : H2 at').1 x)]
      calc ‖ouRep ha_t (M_col : H2 at').1 x‖ ≤ N_M * 1 * (1 + x) ^ 2 :=
            h1.trans (mul_le_mul (mul_le_mul (by linarith only [hNt_pos, hNt_le_NM1]) hPH1 (Real.rpow_nonneg hPtdir0.le _) hNM_pos.le)
              h54_2 (Real.rpow_nonneg (by linarith only [hx3]) _) (by positivity))
        _ = N_M * (1 + x) ^ 2 := by rw [mul_one]
    · exact hh.2.1.trans (mul_le_mul (by linarith only [hNt_pos, hNt_le_NM1]) h1x_2 (by linarith only [hx3]) hNM_pos.le)
    · have h1 : ‖(x : ℂ) * ouRepD ha_t (M_col : H2 at').1 x‖ ≤ (N_t / 4) * Pt_dir ^ (-H_in) * (1 + x) ^ (5 / 4 : ℝ) := by
        linarith only [hh.1, norm_nonneg (ouRep ha_t (M_col : H2 at').1 x)]
      calc ‖(x : ℂ) * ouRepD ha_t (M_col : H2 at').1 x‖ ≤ N_M * 1 * (1 + x) ^ 2 :=
            h1.trans (mul_le_mul (mul_le_mul (by linarith only [hNt_pos, hNt_le_NM1]) hPH1 (Real.rpow_nonneg hPtdir0.le _) hNM_pos.le)
              h54_2 (Real.rpow_nonneg (by linarith only [hx3]) _) (by positivity))
        _ = N_M * (1 + x) ^ 2 := by rw [mul_one]
    · calc ‖(x : ℂ) * ouRepD ha_t (M_col : H2 at').2 x‖ ≤ N_M * 1 * (1 + x) ^ 2 :=
          hh.2.2.trans (mul_le_mul (mul_le_mul (by linarith only [hNt_pos, hNt_le_NM1]) hP1 (Real.rpow_nonneg hPtdir0.le _) hNM_pos.le)
            h1x_2 (by linarith only [hx3]) (by positivity))
        _ = N_M * (1 + x) ^ 2 := by rw [mul_one]
  have hM_norm_s : ‖(M_s : H2 as)‖ ≤ (Real.exp (9 / 4) + √G4) * N_M := by
    have h1 := norm_in_s_of_t_and_hot ha_s ha_t hdiff hG40 hNM_pos.le hNM_pos.le hG4_as
      (M_s : H2 as).1 (M_col : H2 at').1 hMs1_ae
      (ouRep_spec ha_t (mem_formDomain_of_ouDomain ha_t ⟨(M_col : H2 at').1, (Submodule.mem_prod.mp M_col.2).1⟩)).2.1
      ((norm_fst_le (M_col : H2 at')).trans (hM_norm_t.trans hNt_le_NM1))
      (fun x hx => (hhot3_all x hx).1)
    have h2 := norm_in_s_of_t_and_hot ha_s ha_t hdiff hG40 hNM_pos.le hNM_pos.le hG4_as
      (M_s : H2 as).2 (M_col : H2 at').2 hMs2_ae
      (ouRep_spec ha_t (mem_formDomain_of_ouDomain ha_t ⟨(M_col : H2 at').2, (Submodule.mem_prod.mp M_col.2).2⟩)).2.1
      ((norm_snd_le (M_col : H2 at')).trans (hM_norm_t.trans hNt_le_NM1))
      (fun x hx => (hhot3_all x hx).2.1)
    rw [Prod.norm_def]
    exact max_le (by linarith only [h1]) (by linarith only [h2])
  have hM_dil_s : ‖-dilProd ha_s M_s‖ ≤ (Real.exp (9 / 4) + √G4) * N_M := by
    rw [norm_neg]
    have h1 := norm_in_s_of_t_and_hot ha_s ha_t hdiff hG40 hNM_pos.le hNM_pos.le hG4_as
      (dilProd ha_s M_s).1 (dilProd ha_t M_col).1 hMsD1_ae
      (dilOp_ae ha_t ⟨(M_col : H2 at').1, (Submodule.mem_prod.mp M_col.2).1⟩)
      ((norm_fst_le (dilProd ha_t M_col)).trans (hM_dil_t.trans hNt_le_NM1))
      (fun x hx => (hhot3_all x hx).2.2.1)
    have h2 := norm_in_s_of_t_and_hot ha_s ha_t hdiff hG40 hNM_pos.le hNM_pos.le hG4_as
      (dilProd ha_s M_s).2 (dilProd ha_t M_col).2 hMsD2_ae
      (dilOp_ae ha_t ⟨(M_col : H2 at').2, (Submodule.mem_prod.mp M_col.2).2⟩)
      ((norm_snd_le (dilProd ha_t M_col)).trans (hM_dil_t.trans hNt_le_NM1))
      (fun x hx => (hhot3_all x hx).2.2.2)
    rw [Prod.norm_def]
    exact max_le (by linarith only [h1]) (by linarith only [h2])
  have hnorm_tot : ‖(M_s : H2 as)‖ + ‖-dilProd ha_s M_s‖ ≤ C_n * (as + 1) ^ D_M := by
    have hp : (as + 1) ^ k_0 ≤ (as + 1) ^ D_M := pow_le_pow_right₀ has1_ge (by rw [hDM_def]; omega)
    have hBM0 : 0 ≤ B_M := by
      have := hNM_pos.le; rw [hNM_eq] at this
      exact nonneg_of_mul_nonneg_left this (pow_pos (by linarith only [has800]) k_0)
    have h1 : 2 * ((Real.exp (9 / 4) + √G4) * (B_M * (as + 1) ^ k_0)) ≤ C_n * (as + 1) ^ D_M := by
      rw [hCn_def]
      have hc : 2 * (Real.exp (9 / 4) + √G4) * B_M ≤ 4 * (Real.exp (9 / 4) + √G4) * B_M + 1 := by
        have : 0 ≤ (Real.exp (9 / 4) + √G4) * B_M := by positivity
        linarith only [this]
      calc 2 * ((Real.exp (9 / 4) + √G4) * (B_M * (as + 1) ^ k_0))
          = (2 * (Real.exp (9 / 4) + √G4) * B_M) * (as + 1) ^ k_0 := by
              generalize (as + 1) ^ k_0 = P0; ring
        _ ≤ (4 * (Real.exp (9 / 4) + √G4) * B_M + 1) * (as + 1) ^ D_M :=
            mul_le_mul hc hp (by positivity) (by positivity)
    rw [hNM_eq] at hM_norm_s hM_dil_s
    generalize (as + 1) ^ k_0 = P0 at hM_norm_s hM_dil_s h1
    generalize (as + 1) ^ D_M = PD at h1 ⊢
    linarith only [hM_norm_s, hM_dil_s, h1]
  exact ⟨hh_ae, hh_norm, hop_id, hnorm_tot⟩

end ModePack

/-! ### Section 3: Headline Theorem `mixedreactv4_theorem_canon` (Track R Item 10) -/

section Headline

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 1200000 in
/-- **Item 10 — Theorem `mixedreactv4:theorem` (Canonical Rule-5 statement, `paper.txt` lines
20064–20088)**:
instantiated directly on BOTH actual complementary modal derivatives
  `M_s(t) = Q_t φ̇_s(t)` (`Canon.MS_in_s`) and `M_amp(t) = Q_t φ̇_amp(t)` (`Canon.MA_in_s`)
embedded in `(ouDomain ha_s)²` (`X_s²`), with ZERO hypotheses on `M_t`, canonical profiles
`Canon.prof`, and named mixed reaction sources `Canon.hMixedS`, `Canon.hMixedA` in `X_s`.

Existential binders: strictly constants `(C C_n β₁ : ℝ) (D_M : ℕ)` and positivity proofs
`ha_s`, `ha_t` (zero operator, profile, vector, or density existentials). -/
theorem mixedreactv4_theorem_canon (hF : ColdFamily K K') {ν N₀ H₁ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) (hH₁ : 1 ≤ H₁) :
    ∃ (C C_n β₁ : ℝ) (D_M : ℕ), 0 < C ∧ 0 < C_n ∧ 0 < β₁ ∧
      ∀ s t : ℝ, β₁ ≤ Real.exp s → β₁ ≤ Real.exp t →
        |Canon.a K K' ν (Real.exp t) - Canon.a K K' ν (Real.exp s)| ≤ 1 →
        let βs := Real.exp s
        let βt := Real.exp t
        let as := Canon.a K K' ν βs
        let at' := Canon.a K K' ν βt
        let Pr_s := Canon.prof K K' ν βs
        let Pr_t := Canon.prof K K' ν βt
        let δ := |t - s|
        ∃ (ha_s : 0 < as) (ha_t : 0 < at'),
          let MS_s := Canon.MS_in_s K K' ν s t hν1 hν2.le ha_s ha_t
          let MA_s := Canon.MA_in_s K K' ν N₀ s t hν1 hν2.le ha_s ha_t
          let hS := Canon.hMixedS K K' ν s t hν1 hν2.le ha_s ha_t
          let hA := Canon.hMixedA K K' ν N₀ s t hν1 hν2.le ha_s ha_t
          -- 1. Weak complementary mode `M_s(t) = Q_t φ̇_s(t)`
          (((MS_s : H2 as).1 : ℝ → ℂ) =ᵐ[ouMeasure as]
              ouRep ha_t (Canon.MS K K' ν βt hν1 hν2.le ha_t : H2 at').1) ∧
          (((MS_s : H2 as).2 : ℝ → ℂ) =ᵐ[ouMeasure as]
              ouRep ha_t (Canon.MS K K' ν βt hν1 hν2.le ha_t : H2 at').2) ∧
          (∀ᵐ x ∂(ouMeasure as),
            hS x =
              (((Pr_t.E x - Pr_s.E x) / √(Pr_s.E x) : ℝ) : ℂ) * (MS_s : H2 as).1 x +
              (((Pr_t.F x - Pr_s.F x) / √(Pr_s.E x) : ℝ) : ℂ) * (MS_s : H2 as).2 x) ∧
          ‖hS‖ ≤ C * (as + 1) ^ D_M * δ ∧
          coupledOpFixedSpace ha_s hν1 hν2.le Pr_t at' MS_s - Pr_s.L ha_s hν1 hν2.le MS_s =
            ((at' - as : ℝ) : ℂ) • (-dilProd ha_s MS_s) +
            ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • ((MS_s : H2 as).1, (0 : Lp ℂ 2 (ouMeasure as))) +
            R10.burnSource (a := as) ν Pr_s hS ∧
          ‖(MS_s : H2 as)‖ + ‖-dilProd ha_s MS_s‖ ≤ C_n * (as + 1) ^ D_M ∧
          -- 2. Amplitude complementary mode `M_amp(t) = Q_t φ̇_amp(t)`
          (((MA_s : H2 as).1 : ℝ → ℂ) =ᵐ[ouMeasure as]
              ouRep ha_t (Canon.MA K K' ν N₀ βt hν1 hν2.le ha_t : H2 at').1) ∧
          (((MA_s : H2 as).2 : ℝ → ℂ) =ᵐ[ouMeasure as]
              ouRep ha_t (Canon.MA K K' ν N₀ βt hν1 hν2.le ha_t : H2 at').2) ∧
          (∀ᵐ x ∂(ouMeasure as),
            hA x =
              (((Pr_t.E x - Pr_s.E x) / √(Pr_s.E x) : ℝ) : ℂ) * (MA_s : H2 as).1 x +
              (((Pr_t.F x - Pr_s.F x) / √(Pr_s.E x) : ℝ) : ℂ) * (MA_s : H2 as).2 x) ∧
          ‖hA‖ ≤ C * (as + 1) ^ D_M * δ ∧
          coupledOpFixedSpace ha_s hν1 hν2.le Pr_t at' MA_s - Pr_s.L ha_s hν1 hν2.le MA_s =
            ((at' - as : ℝ) : ℂ) • (-dilProd ha_s MA_s) +
            ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • ((MA_s : H2 as).1, (0 : Lp ℂ 2 (ouMeasure as))) +
            R10.burnSource (a := as) ν Pr_s hA ∧
          ‖(MA_s : H2 as)‖ + ‖-dilProd ha_s MA_s‖ ≤ C_n * (as + 1) ^ D_M ∧
          -- 3. Exact pointwise factorization for all `x ∈ ℝ`
          (∀ (x : ℝ) (u v u' v' u'' v'' : ℂ),
            let hpt : ℂ :=
              (((Pr_t.E x - Pr_s.E x) / √(Pr_s.E x) : ℝ) : ℂ) * u +
              (((Pr_t.F x - Pr_s.F x) / √(Pr_s.E x) : ℝ) : ℂ) * v
            ((ν : ℂ) * u'' - (at' : ℂ) * (x : ℂ) * u' +
                ((Pr_t.μ - Pr_t.E x : ℝ) : ℂ) * u - (Pr_t.F x : ℂ) * v) -
              ((ν : ℂ) * u'' - (as : ℂ) * (x : ℂ) * u' +
                ((Pr_s.μ - Pr_s.E x : ℝ) : ℂ) * u - (Pr_s.F x : ℂ) * v) =
              ((at' - as : ℝ) : ℂ) * (-(x : ℂ) * u') +
              ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) * u +
              (-(√(Pr_s.E x) : ℂ) * hpt) ∧
            (v'' - (at' : ℂ) * (x : ℂ) * v' +
                ((Pr_t.E x / ν : ℝ) : ℂ) * u + ((Pr_t.F x / ν : ℝ) : ℂ) * v) -
              (v'' - (as : ℂ) * (x : ℂ) * v' +
                ((Pr_s.E x / ν : ℝ) : ℂ) * u + ((Pr_s.F x / ν : ℝ) : ℂ) * v) =
              ((at' - as : ℝ) : ℂ) * (-(x : ℂ) * v') +
              (((1 / ν) * √(Pr_s.E x) : ℝ) : ℂ) * hpt) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  let θ : ℝ := Real.exp (-(11 / 20)) - 1 / 2
  let K_0 : ℝ := max (24 / θ) 300
  have hK0_pos : 0 < K_0 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨Cd, hCd0, β_d, _, hDeriv⟩ := Wave2.mixedreactv4_cold_hot_deriv_bounds hF
  obtain ⟨β_r, _, hRat⟩ := Wave2.mixedsourcev4_ratio_four_family hF
  obtain ⟨G4, hG40, hG4_all⟩ := Wave2.gaussian_poly_moment_uniform 4
  let K_strip_in : ℝ := 12 * K_0 + 2
  let H_in : ℝ := max H₁ 6
  have hKstrip0 : 0 ≤ K_strip_in := by linarith only [hK0_pos]
  have hHin6 : 6 ≤ H_in := le_max_right _ _
  have hH1_le_Hin : H₁ ≤ H_in := le_max_left _ _
  obtain ⟨K_s, K_g, C_ld, C_W, C_B, C_F, C_hot, C_cold, C_str, C_h, C_H, C_sp, N_mode, N_D, KN, Cq,
      k_ld, k_W, k_H, k_sp, hKs_in, hKs100, hKg_in, hKg100, hKg_s, hKg_50,
      _, hCW0, _, _, hChot0, _, _, hCh0, hCH0, hCsp0, hNmode0, hND0, hKN0, _,
      β_bun, hbun⟩ :=
    canon_centralenv_bundle hF hν1 hν2 hN₀ hKstrip0 hHin6
  let K_h : ℝ := max K_0 (8 * K_g + 10)
  have hK0_le_Kh : K_0 ≤ K_h := le_max_left _ _
  have hKg_le_Kh : 8 * K_g + 10 ≤ K_h := le_max_right _ _
  have hKh0 : 0 < K_h := lt_of_lt_of_le hK0_pos hK0_le_Kh
  have hpoly2 := poly_exp_decay (n := 2) (c := 1 / 2) (by norm_num)
  obtain ⟨A_kh, hA_kh⟩ := eventually_atTop.mp (show ∀ᶠ a : ℝ in atTop,
      (800 ≤ a) ∧ (K_h * (a + 1) * a ≤ Real.exp (a / 2)) by
    have h1 := (hpoly2.const_mul (2 * K_h)).eventually (gt_mem_nhds (by rw [mul_zero]; exact one_pos))
    filter_upwards [eventually_ge_atTop (800 : ℝ), h1] with a ha8 hc
    have he0 : 0 < Real.exp (a / 2) := Real.exp_pos _
    have hinv : Real.exp (-(1 / 2 * a)) = (Real.exp (a / 2))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    have h2 := hc.le; rw [hinv] at h2
    have h3 : 2 * K_h * a ^ 2 / Real.exp (a / 2) ≤ 1 := by
      linarith only [h2, show 2 * K_h * a ^ 2 / Real.exp (a / 2) = 2 * K_h * (a ^ 2 * (Real.exp (a / 2))⁻¹) by ring]
    rw [div_le_one he0] at h3
    refine ⟨ha8, ?_⟩
    have ha2 : (a + 1) * a ≤ 2 * a ^ 2 := by nlinarith only [ha8]
    calc K_h * (a + 1) * a = K_h * ((a + 1) * a) := by ring
      _ ≤ K_h * (2 * a ^ 2) := mul_le_mul_of_nonneg_left ha2 hKh0.le
      _ = 2 * K_h * a ^ 2 := by ring
      _ ≤ Real.exp (a / 2) := h3)
  obtain ⟨β_kh, hβ_kh⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF hνI).eventually_ge_atTop A_kh)
  obtain ⟨C_φv, hCφv_def⟩ : ∃ x : ℝ, x = KN + 1 + N_mode + 3 * C_h + 1 := ⟨_, rfl⟩
  obtain ⟨C_ef, hCef_def⟩ : ∃ x : ℝ, x = 500 * (K_g + 100) * C_φv := ⟨_, rfl⟩
  obtain ⟨C_mdil, hCmdil_def⟩ : ∃ x : ℝ, x = 2 * N_D + 2 * C_h + 1 := ⟨_, rfl⟩
  obtain ⟨C_lam, hClam_def⟩ : ∃ x : ℝ, x = max (2 / (1 - ν)) (12 * N₀) := ⟨_, rfl⟩
  obtain ⟨B_0, hB0_def⟩ : ∃ x : ℝ, x =
      max (C_W + 2 * C_W * C_W * C_φv)
        (max (4 * (C_H + 2 * C_W * C_W * (2 * C_h * (C_lam + 1))))
          (max (4 * (C_sp + 2 * C_W * C_W * C_ef + 1))
            (C_sp + 2 * C_W * C_W * C_mdil))) + 1 := ⟨_, rfl⟩
  obtain ⟨k_0, hk0_def⟩ : ∃ k : ℕ, k = max (max k_W (max k_H k_sp)) (2 * k_W + 26) := ⟨_, rfl⟩
  obtain ⟨B_M, hBM_def⟩ : ∃ x : ℝ, x = 8 * (3 : ℝ) ^ H_in * B_0 * (2 : ℝ) ^ k_0 + 1 := ⟨_, rfl⟩
  obtain ⟨C_h_fac, hChfac_def⟩ : ∃ x : ℝ, x = 2 * Cd * √(4 * G4 + 128 * Real.exp 1 * K_h + 4) + 1 := ⟨_, rfl⟩
  obtain ⟨C_out, hCout_def⟩ : ∃ x : ℝ, x = C_h_fac * B_M + 1 := ⟨_, rfl⟩
  obtain ⟨C_n, hCn_def⟩ : ∃ x : ℝ, x = 4 * (Real.exp (9 / 4) + √G4) * B_M + 1 := ⟨_, rfl⟩
  obtain ⟨D_M, hDM_def⟩ : ∃ k : ℕ, k = k_0 + 3 := ⟨_, rfl⟩
  have hCφv0 : 0 ≤ C_φv := by rw [hCφv_def]; linarith only [hKN0, hNmode0, hCh0]
  have hB0_pos : 0 < B_0 := by
    rw [hB0_def]
    have h0 : 0 ≤ C_W + 2 * C_W * C_W * C_φv := by positivity
    have h1 := le_max_left (C_W + 2 * C_W * C_W * C_φv)
      (max (4 * (C_H + 2 * C_W * C_W * (2 * C_h * (C_lam + 1))))
        (max (4 * (C_sp + 2 * C_W * C_W * C_ef + 1)) (C_sp + 2 * C_W * C_W * C_mdil)))
    linarith only [h0, h1]
  have hBM0 : 0 < B_M := by rw [hBM_def]; positivity
  have hChfac0 : 0 < C_h_fac := by rw [hChfac_def]; positivity
  have hCout0 : 0 < C_out := by rw [hCout_def]; positivity
  have hCn0 : 0 < C_n := by rw [hCn_def]; positivity
  let β₁ : ℝ := max (max (max β_d β_r) β_bun) (max β_kh 1)
  have hβ₁0 : 0 < β₁ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C_out, C_n, β₁, D_M, hCout0, hCn0, hβ₁0, fun s t hs ht hdiff => ?_⟩
  have hβd_s : β_d ≤ Real.exp s := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hs
  have hβd_t : β_d ≤ Real.exp t := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ht
  have hβr_s : β_r ≤ Real.exp s := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hs
  have hβr_t : β_r ≤ Real.exp t := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ht
  have hβbun_s : β_bun ≤ Real.exp s := ((le_max_right _ _).trans (le_max_left _ _)).trans hs
  have hβbun_t : β_bun ≤ Real.exp t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  have hβkh_s : β_kh ≤ Real.exp s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  let βs : ℝ := Real.exp s
  let βt : ℝ := Real.exp t
  let as : ℝ := Canon.a K K' ν βs
  let at' : ℝ := Canon.a K K' ν βt
  let Ps_b : ℝ := Pstar as
  let Pt_b : ℝ := Pstar at'
  let Pt_can : ℝ := Canon.Ps K K' ν βt
  let Pr_s := Canon.prof K K' ν βs
  let Pr_t := Canon.prof K K' ν βt
  obtain ⟨_, hPsb1, _, _, hE_all_raw, hF_le2_raw, hCold_raw, hHot_raw, hRem_raw⟩ :=
    hDeriv ν hνI s t hβd_s hβd_t hdiff
  obtain ⟨has1, hat1, _, hPtb1, hPs_Pt, hPt_Ps, _, _, _, _,
    _, _, ξmt, hξmt0, _, hξmt_max,
    _, hPt_can1, _, hPt_diff, _, _, _, _, _, _⟩ := hRat ν hνI βs βt hβr_s hβr_t (by
      have := hdiff; rwa [abs_sub_comm] at this)
  change 1 ≤ as at has1
  change 1 ≤ at' at hat1
  change 1 ≤ Ps_b at hPsb1
  change 1 ≤ Pt_b at hPtb1
  change Ps_b / Pt_b ≤ 2 at hPs_Pt
  change Pt_b / Ps_b ≤ 2 at hPt_Ps
  have ha_s : 0 < as := by linarith only [has1]
  have ha_t : 0 < at' := by linarith only [hat1]
  obtain ⟨_, _, Es⟩ := hbun βs hβbun_s
  obtain ⟨_, Pt_dir, Et⟩ := hbun βt hβbun_t
  have hPr_s := Es.hPr_canon
  have hPr_t := Et.hPr_canon
  have hEs_pos : ∀ x : ℝ, 0 < Pr_s.E x := fun x => by rw [hPr_s.1]; unfold profE; exact Real.exp_pos _
  have hG4_as := hG4_all as has1
  -- Scale ratios and cut inequalities
  have hPt_eq_ξmt : Pt_can = √(2 * Real.exp (asmW K K' βt ν (mZero K K' βt ν) ξmt) / ν) :=
    Ps_eq_of_maximizer hξmt0 hξmt_max
  rw [← hPt_eq_ξmt] at hPt_can1 hPt_diff
  change |Pt_can - Pt_b| ≤ Pt_b / 12 at hPt_diff
  have hPsb0 : 0 < Ps_b := by linarith only [hPsb1]
  have hPtb0 : 0 < Pt_b := by linarith only [hPtb1]
  have hPtdir100 : 100 ≤ Pt_dir := Et.hPs100.trans Et.hPs_le_dir
  have hPtdir0 : 0 < Pt_dir := by linarith only [hPtdir100]
  have hPtb_le_2Psb : Pt_b ≤ 2 * Ps_b := (div_le_iff₀ hPsb0).mp hPt_Ps
  have hPsb_le_2Ptb : Ps_b ≤ 2 * Pt_b := (div_le_iff₀ hPtb0).mp hPs_Pt
  have hPtcan_le_3Psb : Pt_can ≤ 3 * Ps_b := by linarith only [(abs_le.mp hPt_diff).2, hPtb_le_2Psb, hPtb0]
  have hPsb_le_3Ptcan : Ps_b ≤ 3 * Pt_can := by linarith only [(abs_le.mp hPt_diff).1, hPsb_le_2Ptb, hPtb0]
  have hPtdir_le_6Psb : Pt_dir ≤ 6 * Ps_b := by linarith only [Et.hdir_le_2Ps, hPtcan_le_3Psb]
  have hPsb_le_3Ptdir : Ps_b ≤ 3 * Pt_dir := by linarith only [hPsb_le_3Ptcan, Et.hPs_le_dir]
  have hA_s := hA_kh as (hβ_kh βs hβkh_s)
  have has800 : 800 ≤ as := hA_s.1
  have hat_le_2as : at' + 1 ≤ 2 * (as + 1) := by linarith only [(abs_le.mp hdiff).2, has800]
  have hPsb_ge_exp : Real.exp (as / 2) ≤ Ps_b := by
    have h1 : (1 : ℝ) ≤ √as := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt has1
    calc Real.exp (as / 2) = 1 * Real.exp (as / 2) := (one_mul _).symm
      _ ≤ √as * Real.exp (as / 2) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ Ps_b := (Pstar_bounds has1).1
  have hlogPsb_le : Real.log Ps_b ≤ as + 1 := by
    have hP4 : Ps_b ≤ 4 * √as * Real.exp (as / 2) := (Pstar_bounds has1).2
    have h4sq : 4 * √as ≤ Real.exp (as / 2) := by
      have hsq : √as ≤ as := le_of_sq_le_sq (by rw [Real.sq_sqrt ha_s.le]; nlinarith only [has1]) ha_s.le
      have hK0_ge1 : 1 ≤ K_0 := le_trans (by norm_num) (le_max_right _ _)
      have h4 : 4 * as ≤ K_h * (as + 1) * as := by
        have hKh1 : 1 ≤ K_h := hK0_ge1.trans hK0_le_Kh
        have h4le : 4 ≤ K_h * (as + 1) := by nlinarith only [hKh1, has800]
        exact mul_le_mul_of_nonneg_right h4le ha_s.le
      linarith only [hsq, h4, hA_s.2]
    have hle_exp : Ps_b ≤ Real.exp (as + 1) := by
      calc Ps_b ≤ 4 * √as * Real.exp (as / 2) := hP4
        _ ≤ Real.exp (as / 2) * Real.exp (as / 2) := mul_le_mul_of_nonneg_right h4sq (Real.exp_pos _).le
        _ = Real.exp as := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (as + 1) := Real.exp_le_exp.mpr (by linarith only)
    exact (Real.log_le_iff_le_exp hPsb0).mpr hle_exp
  have hKh_step : K_h * Real.log Ps_b / Ps_b ≤ 1 / as := by
    rw [div_le_div_iff₀ hPsb0 ha_s, one_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogPsb_le hKh0.le) ha_s.le).trans
      (hA_s.2.trans hPsb_ge_exp)
  have hxh2 : 1 + K_h * Real.log Ps_b / Ps_b ≤ 2 := by
    have h1 : 1 / as ≤ 1 := by rw [div_le_one ha_s]; linarith only [has800]
    linarith only [hKh_step, h1]
  have hlogPtdir_4 : 4 ≤ Real.log Pt_dir := by
    rw [Real.le_log_iff_exp_le hPtdir0]
    have he1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
    have he4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have : Real.exp 4 ≤ 100 := by rw [he4]; calc Real.exp 1 ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
      _ ≤ 100 := by norm_num
    linarith only [this, hPtdir100]
  have hlogPsb_4 : 4 ≤ Real.log Ps_b := by
    rw [Real.le_log_iff_exp_le hPsb0]
    exact (Real.exp_le_exp.mpr (by linarith only [has800])).trans hPsb_ge_exp
  have hlog_t_2s : Real.log Pt_dir ≤ 2 * Real.log Ps_b := by
    have h1 := Real.log_le_log hPtdir0 hPtdir_le_6Psb
    rw [Real.log_mul (by norm_num) hPsb0.ne'] at h1
    have hlog6 : Real.log 6 ≤ 4 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1' : (6 : ℝ) ≤ Real.exp 2 := by
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [Real.exp_one_gt_d9, h2]
      exact h1'.trans (Real.exp_le_exp.mpr (by norm_num))
    linarith only [h1, hlog6, hlogPsb_4]
  have hlog_s_2t : Real.log Ps_b ≤ 2 * Real.log Pt_dir := by
    have h1 := Real.log_le_log hPsb0 hPsb_le_3Ptdir
    rw [Real.log_mul (by norm_num) hPtdir0.ne'] at h1
    have hlog3 : Real.log 3 ≤ 4 := by linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    linarith only [h1, hlog3, hlogPtdir_4]
  have hxg_le_xh : xof Pt_dir innerC0 (K_g * Real.log Pt_dir) ≤ 1 + K_h * Real.log Ps_b / Ps_b := by
    unfold xof
    have hc0 := innerC0_bounds
    have hnum : K_g * Real.log Pt_dir - innerC0 ≤ (2 * K_g + 1) * Real.log Ps_b := by
      have h1 := mul_le_mul_of_nonneg_left hlog_t_2s (by linarith only [hKg100] : 0 ≤ K_g)
      linarith only [h1, hc0.1, hlogPsb_4]
    have hdiv1 : (K_g * Real.log Pt_dir - innerC0) / Pt_dir ≤ (2 * K_g + 1) * Real.log Ps_b / Pt_dir :=
      div_le_div_of_nonneg_right hnum hPtdir0.le
    have hinv : 1 / Pt_dir ≤ 3 / Ps_b := by rw [div_le_div_iff₀ hPtdir0 hPsb0]; linarith only [hPsb_le_3Ptdir]
    have hdiv2 : (2 * K_g + 1) * Real.log Ps_b / Pt_dir ≤ (3 * (2 * K_g + 1)) * Real.log Ps_b / Ps_b := by
      calc (2 * K_g + 1) * Real.log Ps_b / Pt_dir = ((2 * K_g + 1) * Real.log Ps_b) * (1 / Pt_dir) := by ring
        _ ≤ ((2 * K_g + 1) * Real.log Ps_b) * (3 / Ps_b) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (3 * (2 * K_g + 1)) * Real.log Ps_b / Ps_b := by ring
    have hdiv3 : (3 * (2 * K_g + 1)) * Real.log Ps_b / Ps_b ≤ K_h * Real.log Ps_b / Ps_b :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hKg_le_Kh, hKg100]) (by linarith only [hlogPsb_4])) hPsb0.le
    linarith only [hdiv1, hdiv2, hdiv3]
  -- Combined envelopes `N_t` and `N_M`
  let N_t : ℝ := B_0 * (at' + 1) ^ k_0
  let N_M : ℝ := B_M * (as + 1) ^ k_0
  have hNt_pos : 0 < N_t := mul_pos hB0_pos (pow_pos (by linarith only [Et.ha800]) _)
  have hNM_pos : 0 < N_M := mul_pos hBM0 (pow_pos (by linarith only [has800]) _)
  have hNt_le_NM : 8 * (3 : ℝ) ^ H_in * N_t ≤ N_M := by
    have hp : (at' + 1) ^ k_0 ≤ (2 : ℝ) ^ k_0 * (as + 1) ^ k_0 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hat_le_2as k_0
    dsimp only [N_t, N_M]; rw [hBM_def]
    calc 8 * (3 : ℝ) ^ H_in * (B_0 * (at' + 1) ^ k_0)
        ≤ 8 * (3 : ℝ) ^ H_in * (B_0 * ((2 : ℝ) ^ k_0 * (as + 1) ^ k_0)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hB0_pos.le) (by positivity)
      _ = (8 * (3 : ℝ) ^ H_in * B_0 * (2 : ℝ) ^ k_0) * (as + 1) ^ k_0 := by
          generalize (as + 1) ^ k_0 = P0; ring
      _ ≤ (8 * (3 : ℝ) ^ H_in * B_0 * (2 : ℝ) ^ k_0 + 1) * (as + 1) ^ k_0 :=
          mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
  have hKs_le_Kg : K_s ≤ K_g := by
    have : (9 : ℝ) ≤ max (H_in + 5) 9 := le_max_right _ _; linarith only [hKg_s, this]
  -- Mode 1: Weak complementary mode `Canon.MS`
  obtain ⟨hMS_star, hMS_n, hMS_dil, hMS_f1, hMS_f2, hMS_strip, hMS_hot⟩ :=
    mixedreact_mode_envelopes Et hKs100 hKg100 hKg_s hKg_50 hHin6 hCW0 hCh0 hCH0 hCsp0 hNmode0 hND0 hKN0
      hCφv_def hCef_def hCmdil_def hClam_def hB0_def hk0_def (Canon.WS K K' ν βt hν1 hν2.le ha_t)
      Et.hWS_star Et.hWS_n Et.hWS_strip
      (by linarith only [Et.hSpS.1, norm_nonneg (Pr_t.SE.op (Canon.WS K K' ν βt hν1 hν2.le ha_t : H2 at').1)])
      (fun x hx => ⟨(Et.hSpS.2.2.2 x hx).1, (Et.hSpS.2.2.2 x hx).2.2.1, (Et.hSpS.2.2.2 x hx).2.2.2.1⟩)
  obtain ⟨hMS_ae1, hMS_ae2, hMS_D1, hMS_D2⟩ :=
    mixedreact_mode_embed ha_s Et hKg_s hHin6 hChot0 hCh0 hCH0 hNt_pos.le
      (Canon.WS K K' ν βt hν1 hν2.le ha_t) _ _ _ Et.hWS_star Et.hlamS_le1 Et.hWS_eq
      Et.hFS.1 Et.hFS.2.1 Et.hFS.2.2.1 Et.hFS.2.2.2.1
      (fun x hx => ⟨(Et.hFS.2.2.2.2.2.2.1 x hx).1, (Et.hFS.2.2.2.2.2.2.1 x hx).2.1⟩)
      (fun x hx => ⟨(Et.hSpS.2.2.2 x hx).1, (Et.hSpS.2.2.2 x hx).2.2.1⟩)
      hMS_star hMS_hot
  obtain ⟨hS_ae, hS_norm, hS_op, hS_tot⟩ :=
    mixedreact_mode_close hν1 hν2 ha_s ha_t has800 hat1 hdiff hH₁ hH1_le_Hin hHin6 hK0_pos hK0_le_Kh
      hKs_in hKs100 hKg100 hKs_le_Kg hCd0 hG40 hPtdir100 hPtb_le_2Psb hPtdir_le_6Psb hPsb_le_3Ptdir hPsb1
      hlogPsb_4 hlogPtdir_4 hlog_s_2t hKh_step hxh2 Et.hP_xh1 Et.hP_xh32 hxg_le_xh
      hNt_pos hNM_pos rfl hNt_le_NM hChfac0 hChfac_def hCout_def hCn_def hDM_def
      hPr_s hPr_t hG4_as hE_all_raw hF_le2_raw hCold_raw hHot_raw hRem_raw
      (Canon.MS K K' ν βt hν1 hν2.le ha_t) hMS_n hMS_dil hMS_f1 hMS_f2 hMS_strip hMS_hot
      hMS_ae1 hMS_ae2 hMS_D1 hMS_D2
  -- Mode 2: Amplitude complementary mode `Canon.MA`
  obtain ⟨hMA_star, hMA_n, hMA_dil, hMA_f1, hMA_f2, hMA_strip, hMA_hot⟩ :=
    mixedreact_mode_envelopes Et hKs100 hKg100 hKg_s hKg_50 hHin6 hCW0 hCh0 hCH0 hCsp0 hNmode0 hND0 hKN0
      hCφv_def hCef_def hCmdil_def hClam_def hB0_def hk0_def (Canon.WA K K' ν N₀ βt hν1 hν2.le ha_t)
      Et.hWA_star Et.hWA_n Et.hWA_strip
      (by linarith only [Et.hSpA.1, norm_nonneg (Pr_t.SE.op (Canon.WA K K' ν N₀ βt hν1 hν2.le ha_t : H2 at').1)])
      (fun x hx => ⟨(Et.hSpA.2.2.2 x hx).1, (Et.hSpA.2.2.2 x hx).2.2.1, (Et.hSpA.2.2.2 x hx).2.2.2.1⟩)
  obtain ⟨hMA_ae1, hMA_ae2, hMA_D1, hMA_D2⟩ :=
    mixedreact_mode_embed ha_s Et hKg_s hHin6 hChot0 hCh0 hCH0 hNt_pos.le
      (Canon.WA K K' ν N₀ βt hν1 hν2.le ha_t) _ _ _ Et.hWA_star Et.hlamA_le1 Et.hWA_eq
      Et.hFA.1 Et.hFA.2.1 Et.hFA.2.2.1 Et.hFA.2.2.2.1
      (fun x hx => ⟨(Et.hFA.2.2.2.2.2.2.1 x hx).1, (Et.hFA.2.2.2.2.2.2.1 x hx).2.1⟩)
      (fun x hx => ⟨(Et.hSpA.2.2.2 x hx).1, (Et.hSpA.2.2.2 x hx).2.2.1⟩)
      hMA_star hMA_hot
  obtain ⟨hA_ae, hA_norm, hA_op, hA_tot⟩ :=
    mixedreact_mode_close hν1 hν2 ha_s ha_t has800 hat1 hdiff hH₁ hH1_le_Hin hHin6 hK0_pos hK0_le_Kh
      hKs_in hKs100 hKg100 hKs_le_Kg hCd0 hG40 hPtdir100 hPtb_le_2Psb hPtdir_le_6Psb hPsb_le_3Ptdir hPsb1
      hlogPsb_4 hlogPtdir_4 hlog_s_2t hKh_step hxh2 Et.hP_xh1 Et.hP_xh32 hxg_le_xh
      hNt_pos hNM_pos rfl hNt_le_NM hChfac0 hChfac_def hCout_def hCn_def hDM_def
      hPr_s hPr_t hG4_as hE_all_raw hF_le2_raw hCold_raw hHot_raw hRem_raw
      (Canon.MA K K' ν N₀ βt hν1 hν2.le ha_t) hMA_n hMA_dil hMA_f1 hMA_f2 hMA_strip hMA_hot
      hMA_ae1 hMA_ae2 hMA_D1 hMA_D2
  exact ⟨ha_s, ha_t,
    hMS_ae1, hMS_ae2, hS_ae, hS_norm, hS_op, hS_tot,
    hMA_ae1, hMA_ae2, hA_ae, hA_norm, hA_op, hA_tot,
    fun x u v u' v' u'' v'' => mixedreact_pt_identity hν0.ne' (hEs_pos x) x u v u' v' u'' v''⟩

end Headline

end ThermoBlowup.Canon
