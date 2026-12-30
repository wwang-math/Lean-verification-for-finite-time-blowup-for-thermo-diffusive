/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track S (Part 2b): Central Row Bounds, Weighted Profile Norms, and `𝓛 F_a = 2a F_a + 2μ F_0` (`Need.fasttransferv4_contour`, Part (4))

Delivers Track S deliverable S-b Part (4) (`fasttransferv4_contour_part4_final : fasttransferv4_contour_part4 Φ.PF`)
and bundles all static parts (Parts (1), (2_final), (2_boundedM), (4)) of N4 for `Φ.PF`
(`Φ : FinalData ν wPin`).
-/
import ThermoBlowup.FinS2a
import ThermoBlowup.FinS1b
import ThermoBlowup.ExactFrameDrift
import ThermoBlowup.CentralCore
import ThermoBlowup.FimiLambda2

open Real Set Filter Topology MeasureTheory Metric Complex
open scoped Real

namespace ThermoBlowup.Dyn.Final.S

open ThermoBlowup
open ThermoBlowup.Dyn
open ThermoBlowup.Dyn.PF
open ThermoBlowup.Dyn.Final

/-- Norm bound `x2Norm a u v ≤ ‖toLpOU a u‖ + ‖toLpOU a v‖` for `MemLp` real functions. -/
private lemma x2Norm_le_add_toLpOU {a : ℝ} {u v : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    x2Norm a u v ≤ ‖R10.toLpOU a (fun x => (u x : ℂ))‖ + ‖R10.toLpOU a (fun x => (v x : ℂ))‖ := by
  have hu_eq : ‖R10.toLpOU a (fun x => (u x : ℂ))‖ ^ 2 =
      ∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x := by
    have h := Exact.norm_toLpOU_real hu
    have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
    rw [h, Real.sq_sqrt hnn]
  have hv_eq : ‖R10.toLpOU a (fun x => (v x : ℂ))‖ ^ 2 =
      ∫ x in Ioi (0 : ℝ), v x ^ 2 * gw a x := by
    have h := Exact.norm_toLpOU_real hv
    have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), v x ^ 2 * gw a x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
    rw [h, Real.sq_sqrt hnn]
  have hiu : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) := by
    obtain ⟨h1, _⟩ := EnergyDom.norm_sq_int hu
    refine h1.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hiv : IntegrableOn (fun x => v x ^ 2 * gw a x) (Ioi 0) := by
    obtain ⟨h1, _⟩ := EnergyDom.norm_sq_int hv
    refine h1.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hadd : ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x =
      (∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x) + ∫ x in Ioi (0 : ℝ), v x ^ 2 * gw a x := by
    rw [← integral_add hiu hiv]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  unfold x2Norm
  rw [hadd, ← hu_eq, ← hv_eq]
  rw [Real.sqrt_le_left (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  nlinarith [norm_nonneg (R10.toLpOU a (fun x => (u x : ℂ))),
    norm_nonneg (R10.toLpOU a (fun x => (v x : ℂ)))]

set_option maxHeartbeats 1600000 in
/-- **S-b Part (4) (`fasttransferv4_contour_part4 Φ.PF`)**:
For every `Φ : FinalData ν wPin`:
1. Central row norms `‖S.psi i‖ ≤ Npar(a)`, pin coefficients `|S.pinCoeff i| ≤ Npar(a) / P`,
   and burning rows `‖S.psi i (R10.burnSource ν D.prof h)‖ ≤ Npar(a) / P * ‖h‖`;
2. Weighted `X²` norms `x2Norm ((1+x) F_a) + x2Norm ((1+x) F_0) ≤ Npar(a) * P`;
3. Pointwise `|refF0U ν β x| ≤ Npar(a) * P² * (1 + x)²` for `x ≥ 0`;
4. `D.linOp ⟨refColAt ν β a, S.hFa_dom⟩ = (2a) • refColAt + (2μ) • (toLpOU refF0U, 0)`. -/
theorem fasttransferv4_contour_part4_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    fasttransferv4_contour_part4 Φ.PF := by
  intro _ _
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith only [hν1]
  -- (A) Central row norms (`CentralCol.central_rows_family`)
  obtain ⟨C_cr, n_cr, hC_cr1, β_cr, hcr⟩ :=
    CentralCol.central_rows_family hν1 hν2 Φ.isNamed.named.central
  -- (B) Central pin coefficients (`CentralCol.central_core_family`)
  obtain ⟨K_cc, _, hcc_K⟩ :=
    CentralCol.central_core_family hν1 hν2 Φ.isNamed.named.central
      Φ.hwPin.1.continuous Φ.hwPin.2.1 Φ.hwPin.2.2 (H := 0) le_rfl
  obtain ⟨_, _, C_cc, n_cc, _, _, hC_cc1, β_cc, hcc⟩ := hcc_K K_cc le_rfl
  -- (C) Central burning row bounds from `FinS1b.uc8_pairings_PF_final` (at a dummy `CutsData` — we only use the cut-free burn bounds!)
  -- Even simpler: build a concrete `CutsData` with `H = 6, Jsp = 4, H0 = 8` or call `uc8_pairings_PF_final` at any fixed `C₀`!
  let C₀ : CutsData := {
    H := 6, Jsp := 4, H0 := 8, Xc := 10, Jf := 6, Kf := 1,
    kL := 5, kR := 6, K0 := 5, K1 := 6, Kh := 5, Kg := 6, Kc := 1,
    Kin := 200, M := 210, Kout := 8 * (200 + |innerC0| + 1),
    K := 8 * (200 + |innerC0| + 1) + 1000, R := 1, Kminus := 1, Kplus := 2,
    hH := le_rfl, hJsp := le_rfl, hH0 := le_rfl, hXc_pos := by norm_num,
    hXc_sq := by norm_num, hJf := le_rfl, hKf := by norm_num,
    hkL := by norm_num, hkLR := by norm_num, hK0 := by norm_num, hK01 := by norm_num,
    hKh := by norm_num, hKhg := by norm_num, hKc := by norm_num,
    hKin_gt_K1 := by norm_num, hKin_gt_Kg := by norm_num, hKin_gt_kR := by norm_num,
    hKin_gt_prof := by norm_num, hM_pos := by norm_num, hM_gt_Kin := by norm_num,
    hM_gt_Kc := by norm_num, hKout_eq := rfl, hK_ge_out := by linarith,
    hK_ge_M := by have := abs_nonneg innerC0; linarith,
    hK_ge_Kf := by have := abs_nonneg innerC0; linarith,
    hR_pos := by norm_num, hKminus_pos := by norm_num, hKmp := by norm_num }
  obtain ⟨N_up, β_up, hβ_up_min, hup⟩ := uc8_pairings_PF_final Φ C₀ Φ.two_thirds_lt hν2
  -- (D) Weighted norms of `F_a` and `F_0` (`Exact.weighted_columns_family`)
  obtain ⟨C_wc, β_wc, hC_wc1, hwc⟩ := Exact.weighted_columns_family hνI
  -- (E) Pointwise `F_0` envelope (`F0_pointwise_bounds`)
  obtain ⟨β_f0, hf0⟩ := F0_pointwise_bounds canonColdFamily
  -- (F) `D.linOp F_a = 2a F_a + 2μ F_0` (`FimiTwo.linOp_refCol`)
  obtain ⟨β_lin, hlin⟩ := FimiTwo.linOp_refCol
  -- (G) Cold facts (`a ≥ 50000`, `P ≥ 10^8`, `μ * P ≤ 1` via `μ ≤ N(a) * P^(-1/ν)`)
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β_c1, hc1⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨_, _, _, _, _, _, _, hall_c1⟩ := hc1 ν hνI
  -- Build single dominating `PosPoly`
  let k_max : ℕ := max (max n_cr n_cc) 2
  let C_base : ℝ := max (max C_cr C_cc) (max (3 * C_wc) 10)
  have hC_base_pos : 0 < C_base := by
    have : (10 : ℝ) ≤ C_base := (le_max_right _ _).trans (le_max_right _ _)
    linarith only [this]
  let N_base : PosPoly := (PosPoly.const C_base hC_base_pos).mul
    ((PosPoly.linear 1 1 one_pos zero_le_one).pow k_max)
  let Npar : PosPoly := N_base.add N_up
  have hN_ge : ∀ {a c : ℝ} {k : ℕ}, 1 ≤ a → 0 ≤ c → c ≤ C_base → k ≤ k_max →
      c * a ^ k ≤ Npar.eval a := by
    intro a c k ha1 hc0 hcc hk
    have ha0 : 0 ≤ a := by linarith only [ha1]
    have h1 : c * a ^ k ≤ N_base.eval a := by
      simp only [N_base, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_linear]
      have hpow : a ^ k ≤ (1 + 1 * a) ^ k_max := by
        calc a ^ k ≤ (1 + 1 * a) ^ k := pow_le_pow_left₀ ha0 (by linarith only [ha1]) k
          _ ≤ (1 + 1 * a) ^ k_max := pow_le_pow_right₀ (by linarith only [ha1]) hk
      exact mul_le_mul hcc hpow (pow_nonneg ha0 k) hC_base_pos.le
    rw [show Npar.eval a = N_base.eval a + N_up.eval a from PosPoly.eval_add _ _ a]
    linarith only [h1, N_up.eval_nonneg ha0]
  have hN_up_le : ∀ {a : ℝ}, 0 ≤ a → N_up.eval a ≤ Npar.eval a := fun {a} ha0 => by
    rw [show Npar.eval a = N_base.eval a + N_up.eval a from PosPoly.eval_add _ _ a]
    linarith only [N_base.eval_nonneg ha0]
  -- Threshold ensuring `μ * P ≤ 1`: `μ ≤ C a^(3/2) exp(-a/(2ν))` and `P ≤ 2 √a exp(a/2)`, so
  -- `μ * P ≤ C a^2 exp(-a (ν⁻¹ - 1)/2) → 0`! Even simpler: from `hup`, `|μ| * P ≤ 1` for large `β`!
  -- Wait: `hall_c1` gives `|μ - a √(2a/(πν)) exp(-a/(2ν))| ≤ (5/a) * ...` and `P ≤ 2 √a exp(a/2)`.
  -- Since `1 < ν⁻¹`, `δ := (ν⁻¹ - 1) / 2 > 0`, so `20 * a^2 * exp(-δ a) ≤ 1` for large `a`!
  let δν : ℝ := (ν⁻¹ - 1) / 2
  have hδν_pos : 0 < δν := by have := Φ.hL1; dsimp only [δν]; linarith only [this]
  obtain ⟨a_μ, ha_μ⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_exp (20 : ℝ) δν 2 hδν_pos)
  let βstar : ℝ := max (max (max Φ.β₁ β_cr) (max β_cc β_up))
    (max (max (β_wc + 1) β_f0) (max (max β_lin β_cf) (max β_c1 (Real.exp a_μ))))
  refine ⟨Npar, βstar, ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _),
    fun β hβ hβs => ?_⟩
  have hβ_cr : β_cr ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _) |>.trans hβs
  have hβ_cc : β_cc ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans hβs
  have hβ_up : β_up ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans hβs
  have hβ_wc : β_wc < β := by
    have : β_wc + 1 ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans hβs
    linarith only [this]
  have hβ_f0 : β_f0 ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans hβs
  have hβ_lin : β_lin ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans hβs
  have hβ_cf : β_cf ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans hβs
  have hβ_c1 : β_c1 ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans hβs
  have hβ_exp : Real.exp a_μ ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans hβs
  let a := refA ν β
  let P := refP ν β
  let μ := refMu ν β
  let D := Φ.PF.coupled β hβ
  let S := Φ.PF.five β hβ
  have hcf_b := hcf β hβ_cf ν hνI
  have ha5 : (50000 : ℝ) ≤ a := hcf_b.ha
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hcf_b.hPb
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  -- Show `μ * P ≤ 1`
  have hμP_le1 : μ * P ≤ 1 := by
    have hc1_β := hall_c1 β hβ_c1
    have hμ_asymp := hc1_β.2.2.2.2.2.2.2.2.2.2.2.1
    set M₀ : ℝ := a * √(2 * a / (Real.pi * ν)) * Real.exp (-(a / (2 * ν)))
    have hM₀_pos : 0 < M₀ := by positivity
    have hμ_le : μ ≤ 2 * M₀ := by
      have hμ_asymp' : |μ - M₀| ≤ 5 / a * M₀ := hμ_asymp
      have h1 := (abs_le.mp hμ_asymp').2
      have h5a : 5 / a ≤ 1 := (div_le_one ha0).mpr (by linarith only [ha5])
      nlinarith only [h1, h5a, hM₀_pos]
    have hsqrt_le : √(2 * a / (Real.pi * ν)) ≤ 2 * √a := by
      rw [show 2 * a / (Real.pi * ν) = (2 / (Real.pi * ν)) * a by ring,
        Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg a)
      rw [Real.sqrt_le_left (by norm_num)]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hden : 3 / 2 ≤ Real.pi * ν := by nlinarith only [hpi, hν1]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hden])
    have hP_ub : P ≤ 4 * √a * Real.exp (a / 2) := (Pstar_bounds ha1).2
    have ha_ge_aμ : a_μ ≤ a := by
      have hlog : a_μ ≤ Real.log β := (Real.le_log_iff_exp_le (by linarith only [hcf_b.hβ])).mpr hβ_exp
      exact hlog.trans hcf_b.hloga
    have hexp_dom : 20 * (a + 1) ^ 2 ≤ Real.exp (δν * a) := ha_μ a ha_ge_aμ
    have hexp_prod : Real.exp (-(a / (2 * ν))) * Real.exp (a / 2) = Real.exp (-(δν * a)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [δν]; field_simp [hν0.ne']; ring
    calc μ * P
        ≤ (2 * (a * √(2 * a / (Real.pi * ν)) * Real.exp (-(a / (2 * ν))))) * (4 * √a * Real.exp (a / 2)) :=
          mul_le_mul hμ_le hP_ub hP0.le (by positivity)
      _ ≤ (2 * (a * (2 * √a) * Real.exp (-(a / (2 * ν))))) * (4 * √a * Real.exp (a / 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le ha0.le) (Real.exp_pos _).le)
            (by norm_num)) (by positivity)
      _ = 16 * a * (√a * √a) * (Real.exp (-(a / (2 * ν))) * Real.exp (a / 2)) := by ring
      _ = 16 * a ^ 2 * Real.exp (-(δν * a)) := by rw [Real.mul_self_sqrt ha0.le, hexp_prod]; ring
      _ ≤ 20 * (a + 1) ^ 2 * Real.exp (-(δν * a)) :=
          mul_le_mul_of_nonneg_right (by nlinarith only [ha1]) (Real.exp_pos _).le
      _ ≤ Real.exp (δν * a) * Real.exp (-(δν * a)) :=
          mul_le_mul_of_nonneg_right hexp_dom (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  -- (1) Central row bounds (`‖S.psi i‖`, `|S.pinCoeff i|`, `‖S.psi i (burnSource ...)‖`)
  have h1 : ∀ i ∈ centralModes, ‖S.psi i‖ ≤ Npar.eval a ∧ |S.pinCoeff i| ≤ Npar.eval a / P ∧
      ∀ h : HSpace a, ‖S.psi i (R10.burnSource ν D.prof h)‖ ≤ Npar.eval a / P * ‖h‖ := by
    -- Pair `(S.phi .weak, S.phi .amp, S.psi .weak, S.psi .amp)` is a `CentralPair`
    have hCP : CentralCol.CentralPair D (Φ.lam .weak β) (Φ.lam .amp β)
        (S.phi .weak) (S.phi .amp) (S.psi .weak) (S.psi .amp) := {
      eigS := by rw [← Φ.isNamed.eig_eq β hβ .weak]; exact S.hphi_eig .weak
      eigA := by rw [← Φ.isNamed.eig_eq β hβ .amp]; exact S.hphi_eig .amp
      normS := S.hnorm_weak
      normA := Complex.ext S.hnorm_amp (S.hphi_real .amp 0 le_rfl).1
      rowS := fun w => by
        rw [← Φ.isNamed.eig_eq β hβ .weak]
        exact Modes.psi_linOp S .weak w
      rowA := fun w => by
        rw [← Φ.isNamed.eig_eq β hβ .amp]
        exact Modes.psi_linOp S .amp w
      SS := by simpa using S.hbiorth .weak .weak
      AA := by simpa using S.hbiorth .amp .amp }
    obtain ⟨_, _, hcr_all⟩ := hcr β hβ_cr D
    obtain ⟨_, _, hψS_bd, hψA_bd, _, _⟩ := hcr_all (S.phi .weak) (S.phi .amp) (S.psi .weak) (S.psi .amp) hCP
    obtain ⟨_, _, _, _, _, hcc_D⟩ := hcc β hβ_cc
    have hup_β := hup β hβ hβ_up
    intro i hi
    simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · -- `i = .weak`
      have hψ_le : ‖S.psi .weak‖ ≤ Npar.eval a :=
        hψS_bd.trans (hN_ge ha1 (by linarith only [hC_cr1])
          ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _)))
      have hc_le : |S.pinCoeff .weak| ≤ Npar.eval a / P := by
        have hCB := (hcc_D D (S.eig .weak) (S.phi .weak) (S.hphi_eig .weak)
          (Or.inl ⟨Φ.isNamed.eig_eq β hβ .weak, S.hnorm_weak⟩) _ rfl).2.2.2
        have h1 : |S.pinCoeff .weak| ≤ C_cc * a ^ n_cc / P :=
          (Complex.abs_re_le_norm _).trans hCB.hc
        exact h1.trans (div_le_div_of_nonneg_right
          (hN_ge ha1 (by linarith only [hC_cc1])
            ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)))
          hP0.le)
      have hburn : ∀ h : HSpace a, ‖S.psi .weak (R10.burnSource ν D.prof h)‖ ≤ Npar.eval a / P * ‖h‖ := by
        intro h
        have hb := (hup_β.2.2.2.2.1 h).1
        have hN : N_up.eval a / P ≤ Npar.eval a / P := div_le_div_of_nonneg_right (hN_up_le ha0.le) hP0.le
        exact hb.trans (mul_le_mul_of_nonneg_right hN (norm_nonneg h))
      exact ⟨hψ_le, hc_le, hburn⟩
    · -- `i = .amp`
      have hψ_le : ‖S.psi .amp‖ ≤ Npar.eval a :=
        hψA_bd.trans (hN_ge ha1 (by linarith only [hC_cr1])
          ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _)))
      have hc_le : |S.pinCoeff .amp| ≤ Npar.eval a / P := by
        have hS0 : ouRep D.ha (S.phi .amp : H2Space a).1 0 = 1 :=
          Complex.ext S.hnorm_amp (S.hphi_real .amp 0 le_rfl).1
        have hCB := (hcc_D D (S.eig .amp) (S.phi .amp) (S.hphi_eig .amp)
          (Or.inr ⟨Φ.isNamed.eig_eq β hβ .amp, hS0⟩) _ rfl).2.2.2
        have h1 : |S.pinCoeff .amp| ≤ C_cc * a ^ n_cc / P :=
          (Complex.abs_re_le_norm _).trans hCB.hc
        exact h1.trans (div_le_div_of_nonneg_right
          (hN_ge ha1 (by linarith only [hC_cc1])
            ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)))
          hP0.le)
      have hburn : ∀ h : HSpace a, ‖S.psi .amp (R10.burnSource ν D.prof h)‖ ≤ Npar.eval a / P * ‖h‖ := by
        intro h
        have hb := (hup_β.2.2.2.2.1 h).2
        have hμ_inv : μ ≤ 1 / P := by
          rw [le_div_iff₀ hP0]; exact hμP_le1
        have hN : N_up.eval a * μ ≤ Npar.eval a / P := by
          calc N_up.eval a * μ ≤ N_up.eval a * (1 / P) := mul_le_mul_of_nonneg_left hμ_inv (N_up.eval_nonneg ha0.le)
            _ = N_up.eval a / P := by ring
            _ ≤ Npar.eval a / P := div_le_div_of_nonneg_right (hN_up_le ha0.le) hP0.le
        exact hb.trans (mul_le_mul_of_nonneg_right hN (norm_nonneg h))
      exact ⟨hψ_le, hc_le, hburn⟩
  -- (2) Weighted `X²` norms of `(1+x) F_a` and `(1+x) F_0`
  have h2 : x2Norm a (fun x => (1 + x) * refFaU ν β x) (fun x => (1 + x) * refFaV ν β x) +
      x2Norm a (fun x => (1 + x) * refF0U ν β x) (fun x => (1 + x) * refF0V ν β x) ≤
      Npar.eval a * P := by
    obtain ⟨_, ⟨hmFaU, hnFaU⟩, ⟨hmFaV, hnFaV⟩, ⟨hmF0, hnF0⟩, _⟩ := hwc β hβ_wc
    have hwt_eq : ∀ g : ℝ → ℝ, (fun x => (((1 + x) * g x : ℝ) : ℂ)) =
        Exact.wt (fun x => ((g x : ℝ) : ℂ)) := fun g => by
      funext x; unfold Exact.wt; push_cast; rfl
    have hmFaU' : MemLp (fun x => (((1 + x) * refFaU ν β x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      rw [hwt_eq]; exact hmFaU
    have hmFaV' : MemLp (fun x => (((1 + x) * refFaV ν β x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      rw [hwt_eq]; exact hmFaV
    have hmF0' : MemLp (fun x => (((1 + x) * refF0U ν β x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      rw [hwt_eq]; exact hmF0
    have hm0 : MemLp (fun x => (((1 + x) * refF0V ν β x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      have hzero : (fun x => (((1 + x) * refF0V ν β x : ℝ) : ℂ)) = (0 : ℝ → ℂ) := by
        funext x; unfold refF0V; simp
      rw [hzero]; exact MemLp.zero
    have hFa_x2 : x2Norm a (fun x => (1 + x) * refFaU ν β x) (fun x => (1 + x) * refFaV ν β x) ≤
        2 * C_wc * P := by
      have h := x2Norm_le_add_toLpOU hmFaU' hmFaV'
      rw [hwt_eq, hwt_eq] at h
      linarith only [h, hnFaU, hnFaV]
    have hF0_x2 : x2Norm a (fun x => (1 + x) * refF0U ν β x) (fun x => (1 + x) * refF0V ν β x) ≤
        C_wc * a * P := by
      have h := x2Norm_le_add_toLpOU hmF0' hm0
      have hzero_n : ‖R10.toLpOU a (fun x => (((1 + x) * refF0V ν β x : ℝ) : ℂ))‖ = 0 := by
        have hzero : (fun x => (((1 + x) * refF0V ν β x : ℝ) : ℂ)) = (0 : ℝ → ℂ) := by
          funext x; unfold refF0V; simp
        rw [hzero, R10.toLpOU_eq_of_memLp MemLp.zero]
        have : (MemLp.zero (p := 2) (μ := ouMeasure a) : MemLp (0 : ℝ → ℂ) 2 (ouMeasure a)).toLp
            (0 : ℝ → ℂ) = 0 :=
          Lp.ext ((MemLp.coeFn_toLp _).trans (Lp.coeFn_zero _ _ _).symm)
        rw [this, norm_zero]
      rw [hwt_eq, hzero_n, add_zero] at h
      exact h.trans hnF0
    have hsum : 2 * C_wc * P + C_wc * a * P ≤ (3 * C_wc * a ^ 1) * P := by
      rw [pow_one]
      have hCP0 : 0 ≤ C_wc * P := by positivity
      have hmul : 2 * (C_wc * P) ≤ 2 * (C_wc * P) * a := le_mul_of_one_le_right (by positivity) ha1
      linarith only [hmul]
    have hcoeff : 3 * C_wc * a ^ 1 ≤ Npar.eval a :=
      hN_ge ha1 (by positivity) ((le_max_left _ _).trans (le_max_right _ _))
        (le_trans (by norm_num : (1 : ℕ) ≤ 2) (le_max_right _ _))
    exact (add_le_add hFa_x2 hF0_x2).trans (hsum.trans (mul_le_mul_of_nonneg_right hcoeff hP0.le))
  -- (3) Pointwise `F_0` bound
  have h3 : ∀ x ≥ 0, |refF0U ν β x| ≤ Npar.eval a * P ^ 2 * (1 + x) ^ 2 := by
    intro x hx
    obtain ⟨hfpos, hfle, _, _, _⟩ := (hf0 β hβ_f0 ν hνI).2 x hx
    have heq : refF0U ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      unfold refF0U profF; rw [abs_of_nonneg hx]
    rw [heq, abs_of_pos hfpos]
    have h4_le : (4 : ℝ) ≤ Npar.eval a := by
      have := hN_ge (a := a) (c := 4) (k := 0) ha1 (by norm_num)
        ((by norm_num : (4 : ℝ) ≤ 10).trans ((le_max_right _ _).trans (le_max_right _ _))) (Nat.zero_le _)
      simpa using this
    have hP_le : P ≤ P ^ 2 := le_self_pow₀ hP1 (by norm_num)
    calc asmF canonK canonK' β ν (mZero canonK canonK' β ν) x
        ≤ 4 * P * (1 + x) ^ 2 := hfle
      _ ≤ Npar.eval a * P ^ 2 * (1 + x) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul h4_le hP_le hP0.le (Npar.eval_nonneg ha0.le)) (sq_nonneg _)
  -- (4) `D.linOp F_a = 2 a F_a + 2 μ F_0`
  have h4 : D.linOp ⟨refColAt ν β a, S.hFa_dom⟩ =
      ((2 * a : ℝ) : ℂ) • refColAt ν β a +
        ((2 * μ : ℝ) : ℂ) • (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0) := by
    obtain ⟨_, hlin_eq⟩ := hlin β hβ_lin ν hνI D
    exact hlin_eq
  exact ⟨h1, h2, h3, h4⟩

/-- Combined S-b static summary for `Φ.PF`:
Parts (1), (2_final), (2_boundedM for all `M₀ > 0`), and (4) of `Need.fasttransferv4_contour`. -/
theorem fasttransferv4_contour_static_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    fasttransferv4_contour_part1 Φ.PF ∧
    fasttransferv4_contour_part2_final Φ.PF ∧
    (∀ M₀ > 0, fasttransferv4_contour_part2_boundedM Φ.PF M₀) ∧
    fasttransferv4_contour_part4 Φ.PF :=
  ⟨fasttransferv4_contour_part1_final Φ,
   fasttransferv4_contour_part2_final_proved Φ,
   fun _ hM₀ => fasttransferv4_contour_part2_boundedM_proved Φ hM₀,
   fasttransferv4_contour_part4_final Φ⟩

end ThermoBlowup.Dyn.Final.S
