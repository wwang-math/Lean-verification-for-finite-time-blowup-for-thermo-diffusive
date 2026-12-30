/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track S (Part 7b0): Amplitude Mode Identification Helpers for `FinS7b`

Identifies `(S.eig .amp, S.phi .amp)` of `Φ.PF.five β hβ` with the actual amplitude eigenpair
`(lamA, φ)` of `ampadjv4_theorem_family` and `amp_column_family`, yielding:
- `|S.eig .amp / refMu ν β - ν⁻¹| ≤ ε` and `0 < S.eig .amp`,
- `‖(S.phi .amp : H2Space a)‖ ≤ KN * (a + 1)^2`,
- `xNorm a (fun x => S.phiU .amp x - profF ν β x / (β * ν)) ≤ K₃ (a+1)^23 μ P + K₄ (a+1)^12 / √P`.
-/
import ThermoBlowup.FinS7a
import ThermoBlowup.CentralCore
import ThermoBlowup.AmpAdjFinal
import ThermoBlowup.AmpColumn

open Real Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Dyn.Final.S

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Modes ThermoBlowup.CentralCol
open ThermoBlowup.FastCol ThermoBlowup.FrameCol ThermoBlowup.Dyn.PF

lemma tendsto_pow_mul_exp_neg_const {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun a : ℝ => a ^ k * Real.exp (-(c * a))) atTop (𝓝 0) := by
  have h1 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (Tendsto.const_mul_atTop hc tendsto_id)
  have h2 := h1.const_mul (c⁻¹ ^ k)
  rw [mul_zero] at h2
  refine h2.congr fun a => ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [← mul_assoc, ← mul_pow, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

set_option maxHeartbeats 1600000 in
/-- Identification of `(S.eig .amp, S.phi .amp)` with `ampadjv4_theorem_family` and
`amp_column_family`. -/
lemma amp_mode_ident {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hν2 : ν < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (KN K₃ K₄ : ℝ) (βa : ℝ), 0 ≤ KN ∧ 0 ≤ K₃ ∧ 0 ≤ K₄ ∧ Φ.β₁ ≤ βa ∧
      ∀ β (hβ : Φ.β₁ ≤ β), βa ≤ β →
        let a := refA ν β; let P := refP ν β; let μ := refMu ν β; let S := Φ.PF.five β hβ
        |S.eig .amp / μ - ν⁻¹| ≤ ε ∧ 0 < S.eig .amp ∧
        ‖(S.phi .amp : H2Space a)‖ ≤ KN * (a + 1) ^ 2 ∧
        xNorm a (fun x => S.phiU .amp x - profF ν β x / (β * ν)) ≤
          K₃ * (a + 1) ^ 23 * (μ * P) + K₄ * (a + 1) ^ 12 / √P := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hω : Continuous wPin := Φ.hwPin.1.continuous
  have hωs : ∀ η, 1 ≤ |η| → wPin η = 0 := Φ.hwPin.2.1
  have hd₀ : ∫ η, wPin η * deriv innerTheta η ≠ 0 := Φ.hwPin.2.2
  obtain ⟨β_id, hid⟩ := Φ.isNamed.named.central.ident
  obtain ⟨KA₁, KN₁, _, _, _, _, _, _, hamp_adj⟩ :=
    ampadjv4_theorem_family canonColdFamily (N₀ := pocketN0) hν1 hν2 le_rfl
  obtain ⟨β_adj, hadj⟩ := hamp_adj ε hε
  obtain ⟨KA₂, KN₂, _, K₃, K₄, _, hKN₂, _, hK₃, hK₄, β_col, hcol⟩ :=
    amp_column_family canonColdFamily (N₀ := pocketN0) hν1 hν2 le_rfl
  obtain ⟨K_cc, _, hcc_all⟩ :=
    CentralCol.central_core_family hν1 hν2 Φ.isNamed.named.central hω hωs hd₀ (H := 0) le_rfl
  obtain ⟨_, _, C_cc, n_cc, _, _, _, β_cc, hcc⟩ := hcc_all K_cc le_rfl
  obtain ⟨β_core, hcore⟩ := core_facts canonColdFamily
  have hδ_pos : 0 < 1 / (2 * ν) - 1 / 2 := by
    have h1 : 1 < ν⁻¹ := one_lt_inv_iff₀.mpr ⟨hν0, hν2⟩
    have h2 : 1 / (2 * ν) = ν⁻¹ / 2 := by field_simp [hν0.ne']
    linarith only [h1, h2]
  have htend1 : Tendsto (fun a : ℝ => (C_cc * a ^ n_cc) / Real.exp (a / 2)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_mul_exp_neg_const (by norm_num : (0 : ℝ) < 1 / 2) n_cc).const_mul C_cc
    rw [mul_zero] at h1
    refine h1.congr fun a => ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, mul_div_assoc]; congr 2; ring
  let K_tot : ℝ := (|KA₁| + |KA₂| + 1) * 24 * 2 ^ 23
  have htend2 : Tendsto (fun a : ℝ => K_tot * (a ^ 23 * Real.exp (-((1 / (2 * ν) - 1 / 2) * a))))
      atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_mul_exp_neg_const hδ_pos 23).const_mul K_tot
  obtain ⟨A₁, hA₁⟩ := Filter.eventually_atTop.mp (htend1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨A₂, hA₂⟩ := Filter.eventually_atTop.mp (htend2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  let Astar : ℝ := max (max A₁ A₂) 400
  let βstar : ℝ := max (max (max Φ.β₁ β_id) (max β_adj β_col)) (max (max β_cc β_core) (Real.exp Astar))
  refine ⟨max KN₁ KN₂, K₃, K₄, βstar, le_trans hKN₂ (le_max_right _ _), hK₃, hK₄,
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _), fun β hβ hβs => ?_⟩
  simp only [βstar, max_le_iff] at hβs
  obtain ⟨⟨⟨_, hβ_id⟩, hβ_adj, hβ_col⟩, ⟨hβ_cc, hβ_core⟩, hβ_A⟩ := hβs
  let a := refA ν β; let P := refP ν β; let μ := refMu ν β
  let D := Φ.PF.coupled β hβ; let S := Φ.PF.five β hβ
  obtain ⟨ha400_raw, hlogβ_a_raw, hβ_le_P_raw, hβ1, hPl_raw, _, hμ0_raw, hμu_raw, _, _, _, _⟩ :=
    hcore β hβ_core ν hνI
  have ha400 : 400 ≤ a := ha400_raw
  have hlogβ_a : Real.log β ≤ a := hlogβ_a_raw
  have hβ_le_P : β ≤ P := hβ_le_P_raw
  have hPl : √a * Real.exp (a / 2) ≤ P := hPl_raw
  have hμ0 : 0 < μ := hμ0_raw
  have hμu : μ ≤ 12 * a * √a * Real.exp (-(a / (2 * ν))) := hμu_raw
  have haA : Astar ≤ a := by
    have : Astar ≤ Real.log β := by rw [← Real.log_exp Astar]; exact Real.log_le_log (Real.exp_pos _) hβ_A
    exact this.trans hlogβ_a
  have ha0 : 0 < a := by linarith only [ha400]
  have hP0 : 0 < P := lt_of_lt_of_le (by linarith only [hβ1]) hβ_le_P
  have hsq1 : (1 : ℝ) ≤ √a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [ha400])
  have hexpP : Real.exp (a / 2) ≤ P := (le_mul_of_one_le_left (Real.exp_pos _).le hsq1).trans hPl
  obtain ⟨_, _, _, _, _, hcc₀⟩ := hcc β hβ_cc
  have hS_weak_le : |S.eig .weak| ≤ a / 32 := by
    have hnorm_w : (S.eig .weak = Φ.lam .weak β ∧ ‖(S.phi .weak : H2Space a)‖ = 1) ∨
        (S.eig .weak = Φ.lam .amp β ∧ ouRep D.ha (S.phi .weak : H2Space a).1 0 = 1) :=
      Or.inl ⟨Φ.isNamed.eig_eq β hβ .weak, S.hnorm_weak⟩
    have hcb := (hcc₀ D (S.eig .weak) (S.phi .weak) (S.hphi_eig .weak) hnorm_w _ rfl).2.2.2
    have h1 : |S.eig .weak| ≤ C_cc * a ^ n_cc / Real.exp (a / 2) :=
      hcb.lamb.trans (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hexpP)
    have h2 : C_cc * a ^ n_cc / Real.exp (a / 2) < 1 :=
      hA₁ a (((le_max_left _ _).trans (le_max_left _ _)).trans haA)
    linarith only [h1, h2, ha400]
  -- Extract `ampadjv4_theorem_family` and identify with `S.eig .amp, S.phi .amp`
  obtain ⟨ha_a, Pr_a, lamA_a, φ_a_raw, _, _, _, _, _, _, hD_a_raw, honly_a_raw, hφn_a_raw, _, hlam_a_raw,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrat_a_raw, hpos_a, _, _⟩ := hadj β hβ_adj
  let φ_a : (ouDomain D.ha).prod (ouDomain D.ha) := φ_a_raw
  have hD_a : AmpRowData canonK canonK' ν pocketN0 β hν1 hν2 D.ha Pr_a lamA_a φ_a _ _ _ := hD_a_raw
  have hφn_a : ‖(φ_a : H2Space a)‖ ≤ KN₁ * (a + 1) ^ 2 := hφn_a_raw
  have hlam_a : |lamA_a| ≤ KA₁ * (a + 1) ^ 21 * μ := hlam_a_raw
  have hrat_a : |lamA_a / μ - ν⁻¹| ≤ ε := hrat_a_raw
  have hL_a : D.linOp = coupledLin D.ha hν1 hν2.le Pr_a.Vm Pr_a.Bm (Pr_a.Cm hν0) (Pr_a.Rm hν0) :=
    linOp_eq_of_profile hν1 hν2 hν0 D.ha Pr_a hD_a.hPE hD_a.hPμ hD_a.hPF D
  have hφa_eig : D.linOp φ_a = (lamA_a : ℂ) • (φ_a : H2Space a) := by rw [hL_a]; exact hD_a.hφe
  have hφa_ne : (φ_a : H2Space a) ≠ 0 := by
    intro h0
    have h1 : ouRep D.ha (φ_a : H2Space a).1 0 = 1 := hD_a.hφ0
    have h2 : (φ_a : H2Space a).1 = 0 := congrArg Prod.fst h0
    rw [h2, CentralSp.ouRep_zero D.ha le_rfl] at h1
    exact zero_ne_one h1
  have hsmall_lam : ∀ {K l : ℝ}, 0 ≤ K → K ≤ |KA₁| + |KA₂| + 1 → |l| ≤ K * (a + 1) ^ 21 * μ →
      |l| * kumG (a / 2) < 1 := fun {K l} hK0 hK hl => by
    have ha1_le : a + 1 ≤ 2 * a := by linarith only [ha400]
    have hsq : a * √a ≤ (2 * a) ^ 2 := by
      have hsr : √a ≤ a := by rw [Real.sqrt_le_iff]; exact ⟨ha0.le, by nlinarith only [ha400]⟩
      nlinarith only [hsr, ha0]
    have hkum : kumG (a / 2) ≤ 2 * Real.exp (a / 2) := KummerFrame.kumG_le_two_exp (by positivity)
    have hexp_mul : Real.exp (-(a / (2 * ν))) * Real.exp (a / 2) =
        Real.exp (-((1 / (2 * ν) - 1 / 2) * a)) := by
      rw [← Real.exp_add]; congr 1; field_simp [hν0.ne']; ring
    have h1 : |l| * kumG (a / 2) ≤ K_tot * (a ^ 23 * Real.exp (-((1 / (2 * ν) - 1 / 2) * a))) := by
      calc |l| * kumG (a / 2)
          ≤ (K * (a + 1) ^ 21 * μ) * (2 * Real.exp (a / 2)) :=
            mul_le_mul hl hkum (kumG_pos (by positivity)).le (by positivity)
        _ ≤ ((|KA₁| + |KA₂| + 1) * (2 * a) ^ 21 * (12 * a * √a * Real.exp (-(a / (2 * ν))))) *
              (2 * Real.exp (a / 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul
              (mul_le_mul hK (pow_le_pow_left₀ (by positivity) ha1_le 21) (by positivity) (by positivity))
              hμu hμ0.le (by positivity)
        _ = (|KA₁| + |KA₂| + 1) * 24 * (2 * a) ^ 21 * (a * √a) *
              (Real.exp (-(a / (2 * ν))) * Real.exp (a / 2)) := by ring
        _ ≤ (|KA₁| + |KA₂| + 1) * 24 * (2 * a) ^ 21 * (2 * a) ^ 2 *
              Real.exp (-((1 / (2 * ν) - 1 / 2) * a)) := by
            rw [hexp_mul]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (Real.exp_pos _).le
        _ = K_tot * (a ^ 23 * Real.exp (-((1 / (2 * ν) - 1 / 2) * a))) := by
            dsimp only [K_tot]; rw [mul_pow, mul_pow]; ring
    exact h1.trans_lt (hA₂ a (((le_max_right _ _).trans (le_max_left _ _)).trans haA))
  have hkum_ge1 : (1 : ℝ) ≤ kumG (a / 2) := by
    have h := (kumG_summable (a / 2)).le_tsum 0 (fun j _ => by
      have := gCoef_pos j; positivity)
    have h0 : gCoef 0 * (a / 2) ^ (0 + 1) = a := by
      unfold gCoef; simp [pochHalf_one]; ring
    rw [h0] at h
    unfold kumG; linarith only [h, ha400]
  have hlam_a_le : |lamA_a| ≤ a / 32 := by
    have hKA1_nn : 0 ≤ |KA₁| := abs_nonneg _
    have h1 := hsmall_lam hKA1_nn (by linarith [abs_nonneg KA₂])
      (hlam_a.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self KA₁) (by positivity)) hμ0.le))
    have h2 : |lamA_a| ≤ |lamA_a| * kumG (a / 2) := le_mul_of_one_le_right (abs_nonneg _) hkum_ge1
    linarith only [h1, h2, ha400]
  have hφw_ne : (S.phi .weak : H2Space a) ≠ 0 := by
    intro h0; have := S.hnorm_weak; rw [h0, norm_zero] at this; exact zero_ne_one this
  obtain ⟨_, hlam_eq_a, _, hmult_a⟩ := hid β hβ_id D (S.eig .weak) lamA_a (S.phi .weak) φ_a
    (S.hphi_eig .weak) hφw_ne hφa_eig hφa_ne S.heig_weak_neg hS_weak_le hlam_a_le
    (by linarith only [S.heig_weak_neg, hpos_a])
  have heig_a : S.eig .amp = lamA_a := (Φ.isNamed.eig_eq β hβ .amp).trans hlam_eq_a.symm
  have hφ_eq_a : (S.phi .amp : H2Space a) = (φ_a : H2Space a) := by
    obtain ⟨c, hc⟩ := hmult_a (S.phi .amp) (by rw [← hlam_eq_a, ← heig_a]; exact S.hphi_eig .amp)
    have hfd2 := mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp φ_a.2).1⟩
    have h0_eq : ouRep D.ha (S.phi .amp : H2Space a).1 0 = c * ouRep D.ha (φ_a : H2Space a).1 0 := by
      rw [hc, Prod.smul_fst]; exact ouRep_smul_of_mem D.ha c hfd2 (CentralSp.smul_mem_formDomain D.ha c hfd2) le_rfl
    have h1_S : ouRep D.ha (S.phi .amp : H2Space a).1 0 = 1 :=
      Complex.ext S.hnorm_amp (S.hphi_real .amp 0 le_rfl).1
    have h1_a : ouRep D.ha (φ_a : H2Space a).1 0 = 1 := hD_a.hφ0
    rw [h1_S, h1_a, mul_one] at h0_eq
    rw [hc, ← h0_eq, one_smul]
  -- Extract `amp_column_family` and identify with `S.phi .amp` via `honly_a`
  obtain ⟨ha_c, Pr_c, lamA_c, φ_c_raw, _, _, _, hD_c_raw, _, _, _, _, hlam_c_raw, hSt_c, _, _, _, hcol_bd_raw⟩ :=
    hcol β hβ_col
  let φ_c : (ouDomain D.ha).prod (ouDomain D.ha) := φ_c_raw
  have hD_c : AmpRowData canonK canonK' ν pocketN0 β hν1 hν2 D.ha Pr_c lamA_c φ_c _ _ _ := hD_c_raw
  have hlam_c : |lamA_c| ≤ KA₂ * (a + 1) ^ 21 * μ := hlam_c_raw
  have hcol_bd : ‖(φ_c : H2Space a).1 - ((β * ν : ℝ) : ℂ)⁻¹ • hSt_c.cnF.toH D.ha‖ ≤
      K₃ * (a + 1) ^ 23 * (μ * P) + K₄ * (a + 1) ^ 12 / √P := hcol_bd_raw
  have hL_c : D.linOp = coupledLin D.ha hν1 hν2.le Pr_c.Vm Pr_c.Bm (Pr_c.Cm hν0) (Pr_c.Rm hν0) :=
    linOp_eq_of_profile hν1 hν2 hν0 D.ha Pr_c hD_c.hPE hD_c.hPμ hD_c.hPF D
  have hφc_eig : D.linOp φ_c = (lamA_c : ℂ) • (φ_c : H2Space a) := by rw [hL_c]; exact hD_c.hφe
  have hφc_ne : (φ_c : H2Space a) ≠ 0 := by
    intro h0
    have h1 : ouRep D.ha (φ_c : H2Space a).1 0 = 1 := hD_c.hφ0
    have h2 : (φ_c : H2Space a).1 = 0 := congrArg Prod.fst h0
    rw [h2, CentralSp.ouRep_zero D.ha le_rfl] at h1
    exact zero_ne_one h1
  have hlam_c_eq : lamA_c = lamA_a := by
    have hKA2_nn : 0 ≤ |KA₂| := abs_nonneg _
    have h1 := hsmall_lam hKA2_nn (by linarith [abs_nonneg KA₁])
      (hlam_c.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self KA₂) (by positivity)) hμ0.le))
    have hkum0 : 0 < kumG (a / 2) := kumG_pos (by positivity)
    have h2 : ‖(lamA_c : ℂ)‖ < 2 * a * pocketN0 / kumG (a / 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs, lt_div_iff₀ hkum0]
      have hN0 : 4 ≤ pocketN0 := four_le_pocketN0
      nlinarith only [h1, ha400, hN0]
    have hφc_eig_a : coupledOp D.ha hν1 hν2.le Pr_a.Vm Pr_a.Bm (Pr_a.Cm hν0) (Pr_a.Rm hν0) φ_c =
        (lamA_c : ℂ) • (φ_c : H2Space a) := by
      have h := hφc_eig; rw [hL_a] at h; exact h
    exact Complex.ofReal_injective (honly_a_raw φ_c (lamA_c : ℂ) hφc_ne hφc_eig_a h2)
  have hφ_eq_c : (S.phi .amp : H2Space a) = (φ_c : H2Space a) := by
    obtain ⟨c, hc⟩ := hmult_a φ_c (by rw [← hlam_eq_a, ← hlam_c_eq]; exact hφc_eig)
    have hfd2 := mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp φ_a.2).1⟩
    have h0_eq : ouRep D.ha (φ_c : H2Space a).1 0 = c * ouRep D.ha (φ_a : H2Space a).1 0 := by
      rw [hc, Prod.smul_fst]; exact ouRep_smul_of_mem D.ha c hfd2 (CentralSp.smul_mem_formDomain D.ha c hfd2) le_rfl
    have h1_c : ouRep D.ha (φ_c : H2Space a).1 0 = 1 := hD_c.hφ0
    have h1_a : ouRep D.ha (φ_a : H2Space a).1 0 = 1 := hD_a.hφ0
    rw [h1_c, h1_a, mul_one] at h0_eq
    rw [hφ_eq_a, hc, ← h0_eq, one_smul]
  have hxnorm_eq : xNorm a (fun x => S.phiU .amp x - profF ν β x / (β * ν)) =
      ‖(φ_c : H2Space a).1 - ((β * ν : ℝ) : ℂ)⁻¹ • hSt_c.cnF.toH D.ha‖ := by
    have hae : (((φ_c : H2Space a).1 - ((β * ν : ℝ) : ℂ)⁻¹ • hSt_c.cnF.toH D.ha : HSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a]
        fun x => ((S.phiU .amp x - profF ν β x / (β * ν) : ℝ) : ℂ) := by
      have hfd := mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi .amp).2).1⟩
      have hφ1 : (φ_c : H2Space a).1 = (S.phi .amp : H2Space a).1 := congrArg Prod.fst hφ_eq_c.symm
      rw [hφ1]
      filter_upwards [Lp.coeFn_sub (S.phi .amp : H2Space a).1 (((β * ν : ℝ) : ℂ)⁻¹ • hSt_c.cnF.toH D.ha),
        Lp.coeFn_smul (((β * ν : ℝ) : ℂ)⁻¹) (hSt_c.cnF.toH D.ha),
        (ouRep_spec D.ha hfd).2.1, MemLp.coeFn_toLp (memLp_complex (hSt_c.cnF.memLp0 D.ha)),
        PF.ae_pos_ouMeasure a] with x e1 e2 e3 e4 hxpos
      rw [e1, Pi.sub_apply, e2, Pi.smul_apply, smul_eq_mul, e3]
      change ouRep D.ha (S.phi .amp : H2Space a).1 x - ((β * ν : ℝ) : ℂ)⁻¹ *
          ((memLp_complex (hSt_c.cnF.memLp0 D.ha)).toLp _ : ℝ → ℂ) x = _
      rw [e4, (ouRep_phi S .amp hxpos.le).1]
      have hf_eq : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x = profF ν β x := by
        unfold profF; rw [abs_of_nonneg hxpos.le]
      rw [hf_eq]; push_cast; ring
    have hm : MemLp (fun x => ((S.phiU .amp x - profF ν β x / (β * ν) : ℝ) : ℂ)) 2 (ouMeasure a) :=
      (Lp.memLp _).ae_eq hae
    have hEq : (φ_c : H2Space a).1 - ((β * ν : ℝ) : ℂ)⁻¹ • hSt_c.cnF.toH D.ha = hm.toLp _ :=
      Lp.ext (hae.trans hm.coeFn_toLp.symm)
    rw [hEq, norm_toLp_real_gw]; rfl
  dsimp only
  refine ⟨by rw [heig_a]; exact hrat_a, by rw [heig_a]; exact hpos_a,
    by rw [hφ_eq_a]; exact hφn_a.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    by rw [hxnorm_eq]; exact hcol_bd⟩

end ThermoBlowup.Dyn.Final.S
