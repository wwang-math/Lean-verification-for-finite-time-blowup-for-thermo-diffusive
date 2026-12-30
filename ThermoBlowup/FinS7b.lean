/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track S (Part 7b): `TubeImpliesInputs` Part (1)

Proves **`tubeImpliesInputs_part1_final : tubeImpliesInputs_part1 Φ.PF ρ C χ`**:
1. Amplitude-column lower bound `1 / 2 ≤ P * y0FnNorm a P C.M (profEvalE ν β) (S.chiU .amp) (S.chiV .amp)`
   for large `β`, proved by combining `amp_ibp_elimination`, `amp_ratio_bound`,
   `amp_rhs_lower_bound`, and `amp_lhs_upper_bound` from `FinS7b1.lean` with `amp_mode_ident`
   from `FinS7b0.lean`.
2. Central-column `Y₀` regularity (`BddAbove` on `stripSet P C.M`, `AEStronglyMeasurable`,
   `IntegrableOn` on `Ioi 0`) for `i ∈ centralModes`.
-/
import ThermoBlowup.FinS7b0
import ThermoBlowup.FinS7b1
import ThermoBlowup.FinS1a
import ThermoBlowup.GaussCloseFamily
import ThermoBlowup.HotProfileFamily
import ThermoBlowup.FinS5a

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.S

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Modes ThermoBlowup.CentralCol
open ThermoBlowup.FastCol ThermoBlowup.FrameCol ThermoBlowup.Dyn.PF

private lemma mul_four_le_Kbig {B K_big c x₁ x₂ x₃ x₄ : ℝ} (hK : K_big = 10 ^ 12 * B ^ 4) (hB0 : 0 ≤ B)
    (hc : c ≤ 10 ^ 12) (h1 : 0 ≤ x₁) (hx1 : x₁ ≤ B)
    (h2 : 0 ≤ x₂) (hx2 : x₂ ≤ B) (h3 : 0 ≤ x₃) (hx3 : x₃ ≤ B)
    (h4 : 0 ≤ x₄) (hx4 : x₄ ≤ B) :
    c * x₁ * x₂ * x₃ * x₄ ≤ K_big := by
  rw [hK]
  have hp : x₁ * x₂ * x₃ * x₄ ≤ B ^ 4 := by
    have h12 : x₁ * x₂ ≤ B * B := mul_le_mul hx1 hx2 h2 hB0
    have h123 : x₁ * x₂ * x₃ ≤ B * B * B := mul_le_mul h12 hx3 h3 (by positivity)
    have h1234 : x₁ * x₂ * x₃ * x₄ ≤ B * B * B * B := mul_le_mul h123 hx4 h4 (by positivity)
    calc x₁ * x₂ * x₃ * x₄ ≤ B * B * B * B := h1234
      _ = B ^ 4 := by ring
  have hnn : 0 ≤ x₁ * x₂ * x₃ * x₄ := by positivity
  calc c * x₁ * x₂ * x₃ * x₄ = c * (x₁ * x₂ * x₃ * x₄) := by ring
    _ ≤ 10 ^ 12 * (x₁ * x₂ * x₃ * x₄) := mul_le_mul_of_nonneg_right hc hnn
    _ ≤ 10 ^ 12 * B ^ 4 := mul_le_mul_of_nonneg_left hp (by positivity)

private lemma gw_mid_stability {a P ν K_cut : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (ha1 : 1 ≤ a) (hP0 : 0 < P) (hKcut_ge : 6800 ≤ K_cut) (hlogP_pos : 0 < Real.log P)
    (hlogP1 : 1 ≤ Real.log P) (haK_div_P : 12 * a * (K_cut * Real.log P + 2) / P ≤ 1 / 8) :
    let xc := cutPoint (-K_cut) P; let xh := cutPoint K_cut P
    K_cut * Real.log P + 2 ≤ P / 10 ∧
    1 / 2 ≤ xc ∧ xc ≤ 1 ∧ 1 ≤ xh ∧ xh ≤ 2 ∧
    ∀ x ∈ Icc xc xh,
      gw a x ≤ 2 * gw a 1 ∧ gw a 1 ≤ 2 * gw a x ∧
      gwNu a ν x ≤ 2 * gwNu a ν 1 ∧ gwNu a ν x / gw a x ≤ 2 * (gwNu a ν 1 / gw a 1) := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have ha0 : 0 < a := by linarith only [ha1]
  set xc := cutPoint (-K_cut) P
  set xh := cutPoint K_cut P
  have hKcut_log_small : K_cut * Real.log P + 2 ≤ P / 10 := by
    have h1 := (div_le_iff₀ hP0).mp haK_div_P
    have h2 : 12 * (K_cut * Real.log P + 2) ≤ 12 * a * (K_cut * Real.log P + 2) := by
      have hpos : 0 ≤ K_cut * Real.log P + 2 := by nlinarith only [hKcut_ge, hlogP_pos]
      nlinarith only [ha1, hpos]
    linarith only [h1, h2, hP0]
  have hc1 : -2 ≤ innerC0 := by linarith only [innerC0_bounds.1]
  have hc2 : innerC0 ≤ 2 := by linarith only [innerC0_bounds.2]
  have hxc_ge_half : 1 / 2 ≤ xc := by
    dsimp only [xc]; unfold cutPoint
    have h1 : -(P / 2) ≤ -K_cut * Real.log P - innerC0 := by linarith only [hKcut_log_small, hc2, hP0]
    have h2 := div_le_div_of_nonneg_right h1 hP0.le
    have h3 : -(P / 2) / P = -(1 / 2) := by field_simp [hP0.ne']
    linarith only [h2, h3]
  have hxh_le_two : xh ≤ 2 := by
    dsimp only [xh]; unfold cutPoint
    have h1 : (K_cut * Real.log P - innerC0) / P ≤ 1 :=
      (div_le_one hP0).mpr (by linarith only [hKcut_log_small, hc1, hP0])
    linarith only [h1]
  have hxc_le_1 : xc ≤ 1 := by
    dsimp only [xc]; unfold cutPoint
    have h2 := div_nonpos_of_nonpos_of_nonneg
      (by nlinarith only [hKcut_ge, hlogP1, hc1] : -K_cut * Real.log P - innerC0 ≤ 0) hP0.le
    linarith only [h2]
  have h1_le_xh : 1 ≤ xh := by
    dsimp only [xh]; unfold cutPoint
    have h2 := div_nonneg (by nlinarith only [hKcut_ge, hlogP1, hc2] : 0 ≤ K_cut * Real.log P - innerC0) hP0.le
    linarith only [h2]
  refine ⟨hKcut_log_small, hxc_ge_half, hxc_le_1, h1_le_xh, hxh_le_two, fun x hx => ?_⟩
  have hx_sub : |x - 1| ≤ (K_cut * Real.log P + 2) / P := by
    rw [abs_le]; constructor
    · have h1 := hx.1; dsimp only [xc] at h1; unfold cutPoint at h1
      have h2 : -(K_cut * Real.log P + 2) / P ≤ (-K_cut * Real.log P - innerC0) / P :=
        div_le_div_of_nonneg_right (by linarith only [hc2]) hP0.le
      rw [neg_div] at h2
      linarith only [h1, h2, hP0]
    · have h1 := hx.2; dsimp only [xh] at h1; unfold cutPoint at h1
      have h2 : (K_cut * Real.log P - innerC0) / P ≤ (K_cut * Real.log P + 2) / P :=
        div_le_div_of_nonneg_right (by linarith only [hc1]) hP0.le
      linarith only [h1, h2, hP0]
  have hx2_sub : |x ^ 2 - 1| ≤ 3 * (K_cut * Real.log P + 2) / P := by
    have h1 : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
    rw [h1, abs_mul, abs_of_nonneg (show 0 ≤ x + 1 by linarith only [hx.1, hxc_ge_half])]
    have hx3 : x + 1 ≤ 3 := by linarith only [hx.2, hxh_le_two]
    have h2 := mul_le_mul hx_sub hx3 (by linarith only [hx.1, hxc_ge_half]) (by positivity)
    linarith only [h2, show (K_cut * Real.log P + 2) / P * 3 = 3 * (K_cut * Real.log P + 2) / P by ring]
  have ha_x2 : a / ν * |x ^ 2 - 1| / 2 ≤ 1 / 4 := by
    have han : a / ν ≤ 2 * a := by rw [div_le_iff₀ hν0]; nlinarith only [ha0, hν1]
    have hq : 3 * a * (K_cut * Real.log P + 2) / P = (12 * a * (K_cut * Real.log P + 2) / P) / 4 := by ring
    calc a / ν * |x ^ 2 - 1| / 2 ≤ 2 * a * (3 * (K_cut * Real.log P + 2) / P) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul han hx2_sub (abs_nonneg _) (by positivity)) zero_le_two
      _ = 3 * a * (K_cut * Real.log P + 2) / P := by ring
      _ ≤ 1 / 4 := by linarith only [hq, haK_div_P]
  have ha_x2_1 : a * |x ^ 2 - 1| / 2 ≤ 1 / 4 := by
    have : a ≤ a / ν := by rw [le_div_iff₀ hν0]; nlinarith only [ha0, hν2]
    have := mul_le_mul_of_nonneg_right this (abs_nonneg (x ^ 2 - 1))
    linarith only [this, ha_x2]
  have he14 : Real.exp (1 / 4) ≤ 2 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    by_contra hgt; push Not at hgt
    have h3 : (2 : ℝ) ^ 4 < Real.exp (1 / 4) ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    norm_num at h3; linarith only [h1, h2, h3]
  have hdiff_a : -(a * x ^ 2) / 2 - (-(a * 1 ^ 2) / 2) ≤ 1 / 4 := by
    have heq : -(a * x ^ 2) / 2 - (-(a * 1 ^ 2) / 2) = -(a * (x ^ 2 - 1) / 2) := by ring
    rw [heq]; have := (abs_le.mp (show |a * (x ^ 2 - 1) / 2| ≤ 1 / 4 by
      rwa [abs_div, abs_mul, abs_of_pos ha0, abs_two])).1; linarith only [this]
  have hdiff_a' : -(a * 1 ^ 2) / 2 - (-(a * x ^ 2) / 2) ≤ 1 / 4 := by
    have heq : -(a * 1 ^ 2) / 2 - (-(a * x ^ 2) / 2) = a * (x ^ 2 - 1) / 2 := by ring
    rw [heq]; have := (abs_le.mp (show |a * (x ^ 2 - 1) / 2| ≤ 1 / 4 by
      rwa [abs_div, abs_mul, abs_of_pos ha0, abs_two])).2; linarith only [this]
  have hdiff_nu : -(a / ν * x ^ 2) / 2 - (-(a / ν * 1 ^ 2) / 2) ≤ 1 / 4 := by
    have heq : -(a / ν * x ^ 2) / 2 - (-(a / ν * 1 ^ 2) / 2) = -(a / ν * (x ^ 2 - 1) / 2) := by ring
    rw [heq]; have := (abs_le.mp (show |a / ν * (x ^ 2 - 1) / 2| ≤ 1 / 4 by
      rwa [abs_div, abs_mul, abs_of_pos (div_pos ha0 hν0), abs_two])).1; linarith only [this]
  have h1 : gw a x ≤ 2 * gw a 1 := by
    unfold gw; rw [← div_le_iff₀ (Real.exp_pos _), ← Real.exp_sub]; exact (Real.exp_le_exp.mpr hdiff_a).trans he14
  have h2 : gw a 1 ≤ 2 * gw a x := by
    unfold gw; rw [← div_le_iff₀ (Real.exp_pos _), ← Real.exp_sub]; exact (Real.exp_le_exp.mpr hdiff_a').trans he14
  have h3 : gwNu a ν x ≤ 2 * gwNu a ν 1 := by
    unfold gwNu; rw [← div_le_iff₀ (Real.exp_pos _), ← Real.exp_sub]; exact (Real.exp_le_exp.mpr hdiff_nu).trans he14
  have h4 : gwNu a ν x / gw a x ≤ 2 * (gwNu a ν 1 / gw a 1) := by
    have heq : (gwNu a ν x / gw a x) / (gwNu a ν 1 / gw a 1) =
        Real.exp (-((a / ν - a) * (x ^ 2 - 1) / 2)) := by
      unfold gwNu gw; rw [← Real.exp_sub, ← Real.exp_sub, ← Real.exp_sub]; congr 1; ring
    have hpos : 0 < gwNu a ν 1 / gw a 1 := div_pos (by unfold gwNu; exact Real.exp_pos _) (gw_pos a 1)
    rw [← div_le_iff₀ hpos, heq]
    have hdiff : -((a / ν - a) * (x ^ 2 - 1) / 2) ≤ 1 / 4 := by
      have hpos_an : 0 ≤ a / ν - a := by
        have : a ≤ a / ν := by rw [le_div_iff₀ hν0]; nlinarith only [ha0, hν2]
        linarith only [this]
      have hle : (a / ν - a) * |x ^ 2 - 1| / 2 ≤ a / ν * |x ^ 2 - 1| / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [ha0]) (abs_nonneg _)) zero_le_two
      have hneg : -((a / ν - a) * (x ^ 2 - 1) / 2) ≤ (a / ν - a) * |x ^ 2 - 1| / 2 := by
        have := neg_le_abs (x ^ 2 - 1)
        have := mul_le_mul_of_nonneg_left this hpos_an; linarith only [this]
      linarith only [hneg, hle, ha_x2]
    exact (Real.exp_le_exp.mpr hdiff).trans he14
  exact ⟨h1, h2, h3, h4⟩

set_option maxHeartbeats 1600000 in
/-- **Track S Item S-g (2) (`tubeImpliesInputs_part1 Φ.PF ρ C χ`)**:
amplitude-column lower bound `1 / 2 ≤ P * y0FnNorm a P C.M (profEvalE ν β) (S.chiU .amp) (S.chiV .amp)`
and central-column `Y₀` regularity for all large `β`. -/
theorem tubeImpliesInputs_part1_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    tubeImpliesInputs_part1 Φ.PF ρ C χ := by
  intro hν23 hν2 _ _ _ _
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν_inv_gt1 : 1 < ν⁻¹ := one_lt_inv_iff₀.mpr ⟨hν0, hν2⟩
  have hν_inv_le2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν1]
  have hε_pos : 0 < (ν⁻¹ - 1) / 4 := by linarith only [hν_inv_gt1]
  have hω : Continuous wPin := Φ.hwPin.1.continuous
  have hωs : ∀ η, 1 ≤ |η| → wPin η = 0 := Φ.hwPin.2.1
  have hd₀ : ∫ η, wPin η * deriv innerTheta η ≠ 0 := Φ.hwPin.2.2
  -- Upstream families
  obtain ⟨KN, K₃, K₄, β_id, hKN0, hK₃0, hK₄0, _, hid⟩ := amp_mode_ident Φ hν2 hε_pos
  obtain ⟨K_cc, hKcc_ge, hcc_all⟩ :=
    CentralCol.central_core_family hν1 hν2 Φ.isNamed.named.central hω hωs hd₀ (H := 20) (by norm_num)
  obtain ⟨K_cut, hKcut_eq⟩ : ∃ K_cut : ℝ, K_cut = max C.K K_cc := ⟨_, rfl⟩
  have hKcut_C : C.K ≤ K_cut := by rw [hKcut_eq]; exact le_max_left _ _
  have hKcut_cc : K_cc ≤ K_cut := by rw [hKcut_eq]; exact le_max_right _ _
  have hKcut_ge : 6800 ≤ K_cut := by linarith only [hKcc_ge, hKcut_cc]
  have hKcut0 : 0 < K_cut := by linarith only [hKcut_ge]
  have hCM_gt148 : 148 < C.M := by
    have h1 := C.hH; have h2 := C.hKin_gt_prof; have h3 := C.hM_gt_Kin; linarith only [h1, h2, h3]
  have hCM_lt_Kcut : C.M < K_cut := by
    have h1 := C.hK_ge_M; have h2 := abs_nonneg innerC0; linarith only [h1, h2, hKcut_C, C.hM_pos]
  let C_aux : CutsData :=
    { C with
      K := K_cut
      hK_ge_out := C.hK_ge_out.trans hKcut_C
      hK_ge_M := C.hK_ge_M.trans hKcut_C
      hK_ge_Kf := C.hK_ge_Kf.trans hKcut_C }
  obtain ⟨_, _, C_cc, n_cc, _, _, hCcc1, β_cc, hcc⟩ := hcc_all K_cut hKcut_cc
  obtain ⟨Np₀, ch₀, Cf₀, cf₀, ηh₀, _, hCf₀, hcf₀, _, hprof_all⟩ := canon_profileHypH1_H9_uniform
  obtain ⟨β_prof, hprof⟩ := hprof_all C_aux
  obtain ⟨β_Q, _, hQ_all⟩ := qualHypQ_final Φ
  obtain ⟨β_sm, _, hphi_sm⟩ := phi_contDiff_top_final Φ
  obtain ⟨β_pf, _, hpf_sm⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨β_st, hst⟩ := steady_profile_family canonColdFamily
  obtain ⟨β_core, hcore⟩ := core_facts canonColdFamily
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  obtain ⟨β_hp, hhp⟩ := hot_profile_family canonColdFamily (B := 10) (by norm_num)
  obtain ⟨C_gc, hCgc0, β_gc, _, hgc⟩ := gauss_close_family canonColdFamily
  obtain ⟨β_mu, hmu_all⟩ := assembled_mu canonColdFamily
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β_A, hA⟩ := asm_facts canonColdFamily
  -- Constants and decay threshold in `a`
  have hδ_pos : 0 < 1 / (2 * ν) - 1 / 2 := by
    have h2 : 1 / (2 * ν) = ν⁻¹ / 2 := by field_simp [hν0.ne']
    linarith only [hν_inv_gt1, h2]
  obtain ⟨C_Np_sum, hCNp_eq⟩ : ∃ C_Np_sum : ℝ, C_Np_sum = (∑ k ∈ Finset.range (Np₀.deg + 1), Np₀.coeff k) + 1 := ⟨_, rfl⟩
  have hCNp1 : 1 ≤ C_Np_sum := by
    rw [hCNp_eq]
    have hsum := Finset.sum_nonneg fun k (_ : k ∈ Finset.range (Np₀.deg + 1)) => Np₀.nonneg k
    linarith only [hsum]
  obtain ⟨M3, hM3_eq⟩ : ∃ M3 : ℝ, M3 = ∫ x in Ioi (0 : ℝ), (1 + x) ^ 3 * gw 1 x := ⟨_, rfl⟩
  have hM3_nn : 0 ≤ M3 := by
    rw [hM3_eq]; exact setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (pow_nonneg (by have := mem_Ioi.mp hx; linarith only [this]) 3) (gw_pos 1 x).le
  obtain ⟨E_tail, hEtail_eq⟩ : ∃ E_tail : ℕ, E_tail = max (n_cc + 2 * Np₀.deg + 40) 60 := ⟨_, rfl⟩
  obtain ⟨c_strip, hcstrip_eq⟩ : ∃ c_strip : ℝ, c_strip = min (1 / 2) cf₀ := ⟨_, rfl⟩
  have hcstrip0 : 0 < c_strip := by rw [hcstrip_eq]; exact lt_min (by norm_num) hcf₀
  obtain ⟨c_decay, hcdec_eq⟩ : ∃ c_decay : ℝ, c_decay = min (min (1 / (2 * ν) - 1 / 2) (1 / 8)) (c_strip * C.M / 2) := ⟨_, rfl⟩
  have hcdec0 : 0 < c_decay := by rw [hcdec_eq]; exact lt_min (lt_min hδ_pos (by norm_num)) (by have := C.hM_pos; positivity)
  have htend_a : Tendsto (fun a : ℝ => a ^ E_tail * Real.exp (-(c_decay * a))) atTop (𝓝 0) :=
    tendsto_pow_mul_exp_neg_const hcdec0 E_tail
  obtain ⟨B, hB_eq⟩ : ∃ B : ℝ, B = 1 + KN + K₃ + K₄ + C_gc + C_cc + Cf₀ + C_Np_sum + M3 +
      (4 * (1 + K_cut)) ^ (2 * Np₀.deg + 4) + Real.exp (cf₀ * |ηh₀| + 10) := ⟨_, rfl⟩
  obtain ⟨K_big, hKbig_eq⟩ : ∃ K_big : ℝ, K_big = 10 ^ 12 * B ^ 4 := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by
    rw [hB_eq]
    have hp1 : 0 ≤ (4 * (1 + K_cut)) ^ (2 * Np₀.deg + 4) := by positivity
    have hp2 : 0 ≤ Real.exp (cf₀ * |ηh₀| + 10) := (Real.exp_pos _).le
    linarith only [hKN0, hK₃0, hK₄0, hCgc0, hCcc1, hCf₀, hCNp1, hM3_nn, hp1, hp2]
  have hKbig0 : 0 < K_big := by rw [hKbig_eq]; positivity
  obtain ⟨A_dec, hA_dec⟩ := Filter.eventually_atTop.mp
    (htend_a.eventually (Iio_mem_nhds (show (0 : ℝ) < (ν⁻¹ - 1) / (10 ^ 6 * K_big) by positivity)))
  have htend_sq : Tendsto (fun a : ℝ => a / (24 * √(K_cut * a) + 72)) atTop atTop := by
    have h1 : Tendsto (fun a : ℝ => √a / (24 * √K_cut + 72)) atTop atTop :=
      Tendsto.atTop_div_const (by positivity) (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.congr fun x => by
        rw [← Real.sqrt_eq_rpow])
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
    have ha0 : 0 < a := by linarith only [ha]
    have hs1 : 1 ≤ √a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha
    rw [Real.sqrt_mul hKcut0.le a]
    have hden : 24 * (√K_cut * √a) + 72 ≤ (24 * √K_cut + 72) * √a := by nlinarith only [hs1]
    have hdiv : a / ((24 * √K_cut + 72) * √a) = √a / (24 * √K_cut + 72) := by
      rw [mul_comm (24 * √K_cut + 72), ← div_div, Real.div_sqrt]
    rw [← hdiv]
    exact div_le_div_of_nonneg_left ha0.le (by positivity) hden
  obtain ⟨A_sq, hA_sq⟩ := Filter.eventually_atTop.mp
    (htend_sq.eventually (eventually_ge_atTop (32 / (ν⁻¹ - 1))))
  let Astar : ℝ := max (max A_dec A_sq) (max (max (10 ^ 6) (100 / (ν⁻¹ - 1))) (4 * |ηh₀| + 100))
  let βstar : ℝ := max (max (max (max Φ.β₁ β_id) (max β_cc β_prof)) (max (max β_Q β_sm) (max β_pf β_st)))
    (max (max (max β_core β_cf) (max β_hp β_gc)) (max (max β_mu β_Z) (max β_A (Real.exp Astar))))
  refine ⟨βstar,
    ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)),
    fun β hβ hβs => ?_⟩
  simp only [βstar, max_le_iff] at hβs
  obtain ⟨⟨⟨⟨_, hβ_id⟩, hβ_cc, hβ_prof⟩, ⟨hβ_Q, hβ_sm⟩, hβ_pf, hβ_st⟩,
    ⟨⟨hβ_core, hβ_cf⟩, hβ_hp, hβ_gc⟩, ⟨hβ_mu, hβ_Z⟩, hβ_A, hβ_expA⟩ := hβs
  set a := refA ν β; set P := refP ν β; set μ := refMu ν β
  set D := Φ.PF.coupled β hβ; set S := Φ.PF.five β hβ
  set f := profF ν β; set E := profEvalE ν β
  set u := S.phiU .amp; set v := S.phiV .amp
  set χu := S.chiU .amp; set χv := S.chiV .amp
  -- Core scales
  obtain ⟨_, hlogβ_a_r, hβ_le_P_r, hβ1, hPl_r, hPu_r, hμ0_r, hμu_r, _, _, _, _⟩ := hcore β hβ_core ν hνI
  have hlogβ_a : Real.log β ≤ a := hlogβ_a_r
  have hβ_le_P : β ≤ P := hβ_le_P_r
  have hPl : √a * Real.exp (a / 2) ≤ P := hPl_r
  have hPu : P ≤ 4 * √a * Real.exp (a / 2) := hPu_r
  have hμ0 : 0 < μ := hμ0_r
  have hμu : μ ≤ 12 * a * √a * Real.exp (-(a / (2 * ν))) := hμu_r
  have hCF := hcf β hβ_cf ν hνI
  have hSt := hst β hβ_st ν hνI
  obtain ⟨hμ_a_le, hhot_prof⟩ := hhp β hβ_hp ν hνI
  obtain ⟨hy, hy0⟩ := hZ β hβ_Z ν hνI
  have Fasm := hA β hβ_A ν hνI _ hy hy0
  have hmu_err : |μ - a * √(2 * a / (π * ν)) * Real.exp (-(a / (2 * ν)))| ≤
      5 / a * (a * √(2 * a / (π * ν)) * Real.exp (-(a / (2 * ν)))) := hmu_all β hβ_mu ν hνI _ hy
  have ha50 : (50000 : ℝ) ≤ a := hCF.ha
  have haA : Astar ≤ a := by
    have : Astar ≤ Real.log β := by rw [← Real.log_exp Astar]; exact Real.log_le_log (Real.exp_pos _) hβ_expA
    exact this.trans hlogβ_a
  have ha0 : 0 < a := by linarith only [ha50]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith only [hP8])
  have hlogP1 : 1 ≤ Real.log P := by
    rw [Real.le_log_iff_exp_le hP0]; have := Real.exp_one_lt_d9; linarith only [this, hP8]
  have hsq_a_ge1 : (1 : ℝ) ≤ √a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
  have hexpP : Real.exp (a / 2) ≤ P := (le_mul_of_one_le_left (Real.exp_pos _).le hsq_a_ge1).trans hPl
  have hlogP_ge_a2 : a / 2 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr hexpP
  have hlogP_le_a : Real.log P ≤ a := by
    rw [Real.log_le_iff_le_exp hP0]
    have h4sq : 4 * √a ≤ Real.exp (a / 2) := by
      have h1 : √a ≤ a := by rw [Real.sqrt_le_iff]; exact ⟨ha0.le, by nlinarith only [ha50]⟩
      have h2 : 1 + a / 2 + (a / 2) ^ 2 / 2 ≤ Real.exp (a / 2) := by
        have := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ a / 2) 3
        simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this]
      nlinarith only [h1, h2, ha50]
    calc P ≤ 4 * √a * Real.exp (a / 2) := hPu
      _ ≤ Real.exp (a / 2) * Real.exp (a / 2) := mul_le_mul_of_nonneg_right h4sq (Real.exp_pos _).le
      _ = Real.exp a := by rw [← Real.exp_add]; congr 1; ring
  have hinv_gw1 : (gw a 1)⁻¹ ≤ P / √a := by
    unfold gw; rw [one_pow, mul_one, neg_div, Real.exp_neg, inv_inv, le_div_iff₀ (Real.sqrt_pos.mpr ha0), mul_comm]; exact hPl
  have hP_rpow_exp : ∀ {r : ℝ}, 0 ≤ r → P ^ (-r) ≤ Real.exp (-(r / 2 * a)) := fun {r} hr => by
    rw [Real.rpow_neg hP0.le, Real.exp_neg, inv_le_inv₀ (Real.rpow_pos_of_pos hP0 _) (Real.exp_pos _)]
    calc Real.exp (r / 2 * a) = (Real.exp (a / 2)) ^ r := by rw [← Real.exp_mul]; congr 1; ring
      _ ≤ P ^ r := Real.rpow_le_rpow (Real.exp_pos _).le hexpP hr
  have hdec_small : a ^ E_tail * Real.exp (-(c_decay * a)) < (ν⁻¹ - 1) / (10 ^ 6 * K_big) :=
    hA_dec a (((le_max_left _ _).trans (le_max_left _ _)).trans haA)
  have hpow_exp_le : ∀ (k : ℕ) (r : ℝ), k ≤ E_tail → c_decay ≤ r →
      a ^ k * Real.exp (-(r * a)) ≤ (ν⁻¹ - 1) / (10 ^ 6 * K_big) := fun k r hk hr =>
    (mul_le_mul (pow_le_pow_right₀ ha1 hk) (Real.exp_le_exp.mpr (by nlinarith only [hr, ha0]))
      (Real.exp_pos _).le (by positivity)).trans hdec_small.le
  have hcdec_18 : c_decay ≤ 1 / 8 := by rw [hcdec_eq]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hcdec_d : c_decay ≤ 1 / (2 * ν) - 1 / 2 := by rw [hcdec_eq]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hcdec_st : c_decay ≤ c_strip * C.M / 2 := by rw [hcdec_eq]; exact min_le_right _ _
  have hcst_half : c_strip ≤ 1 / 2 := by rw [hcstrip_eq]; exact min_le_left _ _
  have hcst_cf : c_strip ≤ cf₀ := by rw [hcstrip_eq]; exact min_le_right _ _
  -- Component bounds against `B`
  have hB_le : KN ≤ B ∧ K₃ ≤ B ∧ K₄ ≤ B ∧ C_gc ≤ B ∧ C_cc ≤ B ∧ Cf₀ ≤ B ∧ C_Np_sum ≤ B ∧
      M3 ≤ B ∧ (4 * (1 + K_cut)) ^ (2 * Np₀.deg + 4) ≤ B ∧ Real.exp (cf₀ * |ηh₀| + 10) ≤ B := by
    have hp1 : 0 ≤ (4 * (1 + K_cut)) ^ (2 * Np₀.deg + 4) := by positivity
    have hp2 : 0 ≤ Real.exp (cf₀ * |ηh₀| + 10) := (Real.exp_pos _).le
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [hB_eq]; linarith only [hKN0, hK₃0, hK₄0, hCgc0, hCcc1, hCf₀, hCNp1, hM3_nn, hp1, hp2])
  have hKcut_B : 4 * (1 + K_cut) ≤ B :=
    (le_self_pow₀ (by linarith only [hKcut_ge]) (by omega : 2 * Np₀.deg + 4 ≠ 0)).trans hB_le.2.2.2.2.2.2.2.2.1
  have h4K_Np_B : (4 * K_cut) ^ Np₀.deg ≤ B :=
    ((pow_le_pow_left₀ (by positivity) (by linarith only [hKcut_ge]) _).trans
      (pow_le_pow_right₀ (by linarith only [hKcut_ge]) (by omega))).trans hB_le.2.2.2.2.2.2.2.2.1
  have hNp_le : Np₀.eval a ≤ C_Np_sum * (2 * a) ^ Np₀.deg := by
    unfold PosPoly.eval
    have h1 : ∑ k ∈ Finset.range (Np₀.deg + 1), Np₀.coeff k * a ^ k ≤
        (∑ k ∈ Finset.range (Np₀.deg + 1), Np₀.coeff k) * (2 * a) ^ Np₀.deg := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k hk => ?_
      have hk_le : k ≤ Np₀.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ ha0.le (by linarith only [ha1]) k).trans (pow_le_pow_right₀ (by linarith only [ha1]) hk_le))
        (Np₀.nonneg k)
    exact h1.trans (mul_le_mul_of_nonneg_right (by rw [hCNp_eq]; linarith only []) (by positivity))
  -- Unpack `ProfileHypH1_H9`, `CentralCore`, `amp_mode_ident`, `gauss_close_family`
  obtain ⟨hH1, hH2, hH3, hH4, _, _, _, _, hH9⟩ := hprof β hβ_prof ν hνI
  obtain ⟨xc_fr, _, xh_fr, _, F_fr, hcc₀⟩ := hcc β hβ_cc
  obtain ⟨hrat_lam, hpos_lam, hφ_norm, hxnorm_col⟩ := hid β hβ hβ_id
  obtain ⟨_, _, hgc_bd_raw⟩ := hgc β hβ_gc ν hνI
  have hgc_bd : xNorm a (fun x => f x / (β * ν) - 1) ≤ C_gc * a ^ 8 / √P := by
    have hgc' : √(∫ x in Ioi (0 : ℝ), (asmF canonK canonK' β ν (mZero canonK canonK' β ν) x / (β * ν) - 1) ^ 2 * gw a x) +
        √(∫ x in Ioi (0 : ℝ), (asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x / (β * ν)) ^ 2 * gw a x) ≤
        C_gc * a ^ 8 / √P := hgc_bd_raw
    have h1 : √(∫ x in Ioi (0 : ℝ), (asmF canonK canonK' β ν (mZero canonK canonK' β ν) x / (β * ν) - 1) ^ 2 * gw a x) ≤
        C_gc * a ^ 8 / √P := by linarith only [hgc', Real.sqrt_nonneg (∫ x in Ioi (0 : ℝ), (asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x / (β * ν)) ^ 2 * gw a x)]
    have heq : xNorm a (fun x => f x / (β * ν) - 1) =
        √(∫ x in Ioi (0 : ℝ), (asmF canonK canonK' β ν (mZero canonK canonK' β ν) x / (β * ν) - 1) ^ 2 * gw a x) := by
      unfold xNorm; congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have : f x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
        dsimp only [f]; unfold profF; rw [abs_of_nonneg hx.le]
      dsimp only; rw [this]
    rw [heq]; exact h1
  -- Cut geometry & Gaussian weight stability via `gw_mid_stability`
  have haK_div_P : 12 * a * (K_cut * Real.log P + 2) / P ≤ 1 / 8 := by
    have h1 := hpow_exp_le 2 (1 / 8) (by rw [hEtail_eq]; omega) hcdec_18
    have h2 : 12 * a * (K_cut * Real.log P + 2) ≤ (12 * (4 * (1 + K_cut))) * a ^ 2 := by
      have : K_cut * Real.log P + 2 ≤ 4 * (1 + K_cut) * a := by nlinarith only [hlogP_le_a, hKcut_ge, ha1]
      nlinarith only [this, ha0]
    have hK_le : 12 * (4 * (1 + K_cut)) ≤ K_big := by
      have := mul_four_le_Kbig hKbig_eq (by positivity : 0 ≤ B) (c := 12) (by norm_num) (by positivity) hKcut_B
        zero_le_one hB1 zero_le_one hB1 zero_le_one hB1
      simpa only [mul_one] using this
    rw [div_le_iff₀ hP0]
    have hP_ge : Real.exp (1 / 8 * a) ≤ P := (Real.exp_le_exp.mpr (by linarith only [ha0])).trans hexpP
    have h3 : 12 * (4 * (1 + K_cut)) * a ^ 2 * Real.exp (-(1 / 8 * a)) ≤ 1 / 8 := by
      calc _ ≤ K_big * (a ^ 2 * Real.exp (-(1 / 8 * a))) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ ≤ K_big * ((ν⁻¹ - 1) / (10 ^ 6 * K_big)) := mul_le_mul_of_nonneg_left h1 hKbig0.le
        _ = (ν⁻¹ - 1) / 10 ^ 6 := by field_simp [hKbig0.ne']
        _ ≤ 1 / 8 := by linarith only [hν_inv_le2]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (1 / 8 * a)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h4
    linarith only [h2, h4, hP_ge]
  set xc := cutPoint (-K_cut) P
  set xh := cutPoint K_cut P
  obtain ⟨hKcut_log_small, hxc_ge_half, hxc_le_1, h1_le_xh, hxh_le_two, hgw_mid⟩ :=
    gw_mid_stability hν1 hν2 ha1 hP0 hKcut_ge hlogP_pos hlogP1 haK_div_P
  -- Hot cut `aR + 200 log P / P ≤ xh`
  have hhot_cut_le_xh : aR β (mZero canonK canonK' β ν) + 20 * 10 * Real.log P / P ≤ xh := by
    have hlog_le : Real.log β ≤ Real.log P := Real.log_le_log (by linarith only [hβ1]) hβ_le_P
    have hηR := Fasm.hηR
    have hcutZ : cutZ β = 6 * Real.log β := rfl
    have hPst : Pstar (mZero canonK canonK' β ν).2.2.2.1 = P := rfl
    rw [hPst, hcutZ] at hηR
    have he1 : aR β (mZero canonK canonK' β ν) = 1 + (6 * Real.log β - innerC0) / P := by
      field_simp [hP0.ne']; linarith only [hηR]
    rw [he1]; dsimp only [xh]; unfold cutPoint
    have hnum : (6 * Real.log β - innerC0) + 20 * 10 * Real.log P ≤ K_cut * Real.log P - innerC0 := by
      nlinarith only [hlog_le, hKcut_ge, hlogP_pos]
    have hdiv := div_le_div_of_nonneg_right hnum hP0.le
    rw [add_div] at hdiv; linarith only [hdiv]
  have hhot_f : ∀ x ∈ Ioi xh, f x ≤ P ^ (-(10 : ℝ)) * (1 + x) := fun x hx => by
    have hx1 : 1 ≤ x := h1_le_xh.trans hx.le
    have hh := (hhot_prof x (hhot_cut_le_xh.trans hx.le)).1
    have hfeq : f x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      dsimp only [f]; unfold profF; rw [abs_of_nonneg (by linarith only [hx1])]
    have h1x : (1 + x) ^ (refMu ν β / a) ≤ 1 + x := by
      have hμa : refMu ν β / a ≤ 1 / 4 := hμ_a_le
      calc (1 + x) ^ (refMu ν β / a) ≤ (1 + x) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hx1]) (by linarith only [hμa])
        _ = 1 + x := Real.rpow_one _
    rw [hfeq]; exact hh.trans (mul_le_mul_of_nonneg_left h1x (Real.rpow_nonneg hP0.le _))
  -- Global bounds `0 ≤ E x ≤ 6 P^2`, `E x ≤ P^2` on `[xc, xh]`, `0 ≤ f x ≤ 2 P (1 + x)`
  have hH2_small : ∀ x ≥ 0, |etaCoord P x| ≤ K_cut * Real.log P →
      Np₀.eval a * P⁻¹ * (1 + |etaCoord P x|) ^ Np₀.deg ≤ 1 / 4 := fun x _ hη => by
    have h1η : 1 + |etaCoord P x| ≤ 2 * K_cut * a := by
      have : K_cut * Real.log P ≤ K_cut * a := mul_le_mul_of_nonneg_left hlogP_le_a hKcut0.le
      nlinarith only [hη, this, hKcut_ge, ha1]
    have hPinv : P⁻¹ ≤ Real.exp (-(a / 2)) := by rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) hexpP
    have h1 : Np₀.eval a * P⁻¹ * (1 + |etaCoord P x|) ^ Np₀.deg ≤
        (C_Np_sum * (4 * K_cut) ^ Np₀.deg) * (a ^ (2 * Np₀.deg) * Real.exp (-(1 / 2 * a))) := by
      calc Np₀.eval a * P⁻¹ * (1 + |etaCoord P x|) ^ Np₀.deg
          ≤ (C_Np_sum * (2 * a) ^ Np₀.deg) * Real.exp (-(a / 2)) * (2 * K_cut * a) ^ Np₀.deg :=
            mul_le_mul (mul_le_mul hNp_le hPinv (inv_nonneg.mpr hP0.le) (by positivity))
              (pow_le_pow_left₀ (by positivity) h1η _) (by positivity) (by positivity)
        _ = (C_Np_sum * (4 * K_cut) ^ Np₀.deg) * (a ^ (2 * Np₀.deg) * Real.exp (-(1 / 2 * a))) := by
            have h42 : (4 : ℝ) ^ Np₀.deg = (2 : ℝ) ^ Np₀.deg * (2 : ℝ) ^ Np₀.deg := by rw [← mul_pow]; norm_num
            rw [mul_pow, mul_pow, mul_pow, mul_pow, h42,
              show a ^ (2 * Np₀.deg) = a ^ Np₀.deg * a ^ Np₀.deg by rw [two_mul, pow_add]]; ring
    have hC_le : C_Np_sum * (4 * K_cut) ^ Np₀.deg ≤ K_big := by
      have := mul_four_le_Kbig hKbig_eq (by positivity : 0 ≤ B) (c := 1) (by norm_num) (by positivity) hB_le.2.2.2.2.2.2.1
        (by positivity) h4K_Np_B zero_le_one hB1 zero_le_one hB1
      simpa only [one_mul, mul_one] using this
    have h2 := hpow_exp_le (2 * Np₀.deg) (1 / 2) (by rw [hEtail_eq]; omega) (hcdec_18.trans (by norm_num))
    calc _ ≤ K_big * ((ν⁻¹ - 1) / (10 ^ 6 * K_big)) := h1.trans (mul_le_mul hC_le h2 (by positivity) hKbig0.le)
      _ = (ν⁻¹ - 1) / 10 ^ 6 := by field_simp [hKbig0.ne']
      _ ≤ 1 / 4 := by linarith only [hν_inv_le2]
  have hE_mid : ∀ x ∈ Icc xc xh, E x ≤ P ^ 2 := fun x hx => by
    have hη : |etaCoord P x| ≤ K_cut * Real.log P := by
      unfold etaCoord; rw [abs_le]; constructor
      · have h1 := hx.1; dsimp only [xc] at h1; unfold cutPoint at h1
        linarith only [(div_le_iff₀ hP0).mp (by linarith only [h1] : (-K_cut * Real.log P - innerC0) / P ≤ x - 1)]
      · have h1 := hx.2; dsimp only [xh] at h1; unfold cutPoint at h1
        linarith only [(le_div_iff₀ hP0).mp (by linarith only [h1] : x - 1 ≤ (K_cut * Real.log P - innerC0) / P)]
    have h2 := hH2 x (by linarith only [hx.1, hxc_ge_half]) hη
    have hsm := hH2_small x (by linarith only [hx.1, hxc_ge_half]) hη
    have hq : E x / (ν * P ^ 2) ≤ Real.exp (-(innerTheta (etaCoord P x))) / 2 + 1 / 4 := by
      have hab : |E x / (ν * P ^ 2) - Real.exp (-(innerTheta (etaCoord P x))) / 2| ≤ 1 / 4 :=
        (le_add_of_nonneg_right (abs_nonneg _)).trans (h2.trans hsm)
      linarith only [(abs_le.mp hab).2]
    have he1 : Real.exp (-(innerTheta (etaCoord P x))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith only [innerTheta_pos (etaCoord P x)])
    have hmul := (div_le_one (by positivity : 0 < ν * P ^ 2)).mp (by linarith only [hq, he1])
    nlinarith only [hmul, hν2, sq_nonneg P]
  have hCf_Pcut : Cf₀ * Real.exp (-(K_cut * Real.log P)) ≤ 1 := by
    have h1 : Real.exp (-(K_cut * Real.log P)) ≤ Real.exp (-(1 / 8 * a)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hKcut_ge, hlogP_ge_a2, ha0])
    have h2 := hpow_exp_le 0 (1 / 8) (by omega) hcdec_18; rw [pow_zero, one_mul] at h2
    have hCf_le : Cf₀ ≤ K_big := by
      have := mul_four_le_Kbig hKbig_eq (by positivity : 0 ≤ B) (c := 1) (by norm_num) hCf₀.le hB_le.2.2.2.2.2.1
        zero_le_one hB1 zero_le_one hB1 zero_le_one hB1
      simpa only [one_mul, mul_one] using this
    calc Cf₀ * Real.exp (-(K_cut * Real.log P)) ≤ K_big * Real.exp (-(1 / 8 * a)) :=
          mul_le_mul hCf_le h1 (Real.exp_pos _).le hKbig0.le
      _ ≤ K_big * ((ν⁻¹ - 1) / (10 ^ 6 * K_big)) := mul_le_mul_of_nonneg_left h2 hKbig0.le
      _ = (ν⁻¹ - 1) / 10 ^ 6 := by field_simp [hKbig0.ne']
      _ ≤ 1 := by linarith only [hν_inv_le2]
  have hE_bd : ∀ x ≥ 0, 0 ≤ E x ∧ E x ≤ 6 * P ^ 2 := fun x hx => by
    refine ⟨Real.exp_pos _ |>.le, ?_⟩
    rcases le_or_gt x xc with hxc | hxc
    · have h1 := hH4 x ⟨hx, hxc⟩
      have h2 := mul_le_mul_of_nonneg_left hCf_Pcut (sq_nonneg P)
      linarith only [h1, h2, sq_nonneg P]
    · rcases le_or_gt x xh with hxh | hxh
      · linarith only [hE_mid x ⟨hxc.le, hxh⟩, sq_nonneg P]
      · have hh := (hhot_prof x (hhot_cut_le_xh.trans hxh.le)).2.2.2
        have hEx : E x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
          dsimp only [E]; unfold profEvalE profW; rw [abs_of_nonneg hx]
        rw [hEx]; exact hh.trans (div_le_self (by positivity) (one_le_pow₀ (h1_le_xh.trans hxh.le)))
  have hf_bd : ∀ x ≥ 0, 0 ≤ f x ∧ f x ≤ 2 * P * (1 + x) := fun x hx => by
    have hf0 : 0 ≤ f x := by
      have hF0 := D.prof.hF0 x; rw [D.hF_eq] at hF0; dsimp only at hF0; rw [max_eq_left hx] at hF0
      have h1 := nonneg_of_mul_nonneg_right hF0 (by unfold profE; exact Real.exp_pos _)
      dsimp only [f]; unfold profF; rw [abs_of_nonneg hx]; exact h1
    refine ⟨hf0, ?_⟩
    rcases le_or_gt x xc with hxc | hxc
    · have h1 := hH1.2.2.2.2 x ⟨hx, hxc⟩; nlinarith only [h1.2.1, h1.2.2, hx, hP0]
    · rcases le_or_gt x xh with hxh | hxh
      · have hη : |etaCoord P x| ≤ K_cut * Real.log P := by
          unfold etaCoord; rw [abs_le]; constructor
          · have h1 := hxc.le; dsimp only [xc] at h1; unfold cutPoint at h1
            linarith only [(div_le_iff₀ hP0).mp (by linarith only [h1] : (-K_cut * Real.log P - innerC0) / P ≤ x - 1)]
          · have h1 := hxh; dsimp only [xh] at h1; unfold cutPoint at h1
            linarith only [(le_div_iff₀ hP0).mp (by linarith only [h1] : x - 1 ≤ (K_cut * Real.log P - innerC0) / P)]
        have h2 := hH2 x hx hη; have hsm := hH2_small x hx hη
        have hab : |f x - innerTheta (etaCoord P x)| ≤ 1 / 4 :=
          (le_add_of_nonneg_left (abs_nonneg _)).trans (h2.trans hsm)
        have hθ := innerTheta_le_one_add_abs (etaCoord P x)
        nlinarith only [(abs_le.mp hab).2, hθ, hη, hKcut_log_small, hx, hP8]
      · have hP10 : P ^ (-(10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by norm_num)
        calc f x ≤ P ^ (-(10 : ℝ)) * (1 + x) := hhot_f x hxh
          _ ≤ 1 * (1 + x) := mul_le_mul_of_nonneg_right hP10 (by linarith only [hx])
          _ ≤ 2 * P * (1 + x) := by nlinarith only [hx, hP1]
  -- (1) Elimination identity from `FinS7b1.amp_ibp_elimination`
  obtain ⟨hpf_ode, hpf_Fsm, hpf_Wsm⟩ := hpf_sm ν hνI β hβ_pf
  have hW'0 : profW' ν β 0 = 0 := by unfold profW'; simp [hSt.nw]
  obtain ⟨hEF_steady, hA1_pos, hA2_nn, hi_A1, hi_A2, hi_chi_nu, hi_chi_1, hIBP⟩ :=
    amp_ibp_elimination S hν1 hν2 ha1 hP1 hpf_ode hpf_Fsm hpf_Wsm hW'0
      (hphi_sm β hβ hβ_sm .amp) (hQ_all β hβ hβ_Q .amp) hE_bd hf_bd
      (fun x hx => hH9.2 x hx) (mul_nonneg (Np₀.eval_nonneg ha0.le) hP0.le)
  set A₁ := ∫ x in Ioi (0 : ℝ), (1 + a * x ^ 2) * gw a x * (E x * f x)
  set A₂ := ∫ x in Ioi (0 : ℝ), (1 + a / ν * x ^ 2) * gwNu a ν x * (E x * f x)
  set r := A₂ / A₁
  have hr_nn : 0 ≤ r := div_nonneg hA2_nn hA1_pos.le
  have hA1_ge1 : 1 ≤ A₁ := by
    have hge : ∫ x in Ioi (0 : ℝ), gw a x * (E x * f x) ≤ A₁ := by
      refine setIntegral_mono_on
        (integrableOn_of_poly_gw1 ((continuous_gw a).mul ((Real.continuous_exp.comp hpf_Wsm.continuous).mul hpf_Fsm.continuous)).aestronglyMeasurable
          (C := 12 * P ^ 3) (k := 1) fun x hx => by
            rw [pow_one, abs_of_nonneg (mul_nonneg (gw_pos a x).le (mul_nonneg (hE_bd x hx.le).1 (hf_bd x hx.le).1)), mul_comm]
            exact mul_le_mul ((mul_le_mul (hE_bd x hx.le).2 (hf_bd x hx.le).2 (hf_bd x hx.le).1 (by positivity)).trans_eq (by ring))
              (gw_le_gw1 ha1) (gw_pos a x).le (by positivity))
        hi_A1 measurableSet_Ioi fun x hx => by
          have hnn := mul_nonneg (gw_pos a x).le (mul_nonneg (hE_bd x hx.le).1 (hf_bd x hx.le).1)
          have h1 : 1 ≤ 1 + a * x ^ 2 := by nlinarith only [ha0, sq_nonneg x]
          calc gw a x * (E x * f x) = 1 * (gw a x * (E x * f x)) := (one_mul _).symm
            _ ≤ (1 + a * x ^ 2) * (gw a x * (E x * f x)) := mul_le_mul_of_nonneg_right h1 hnn
            _ = (1 + a * x ^ 2) * gw a x * (E x * f x) := by ring
    have heq : 2 * a * ν * √(π / (2 * a)) = ν * √(2 * a * π) := by
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by positivity : 0 ≤ 2 * a)]
      field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * a)).ne']
      rw [Real.sq_sqrt (by positivity)]
    have h2 : 1 ≤ 2 * a * ν * √(π / (2 * a)) := by
      rw [heq]; have : 2 ≤ √(2 * a * π) := by
        calc (2 : ℝ) = √4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ ≤ √(2 * a * π) := Real.sqrt_le_sqrt (by
            have hmul := mul_le_mul ha50 Real.pi_gt_three.le (by norm_num) (by linarith only [ha50])
            linarith only [hmul])
      nlinarith only [hν1, this]
    linarith only [hge, hEF_steady, h2]
  -- (2) Ratio bound from `FinS7b1.amp_ratio_bound`
  have hRatio : r ≤ 5 * (gwNu a ν 1 / gw a 1) := by
    refine amp_ratio_bound hν1 hν2 ha1 hP1 hxc_ge_half hxc_le_1 h1_le_xh
      (fun x hx => (hgw_mid x hx).2.2.2) hE_bd (fun x hx => (hf_bd x hx).1) ?_ hhot_f ?_ hA1_ge1 hi_A1 hi_A2
    · intro x hx
      have h1 : 1 + a / ν * x ^ 2 ≤ 3 * a := by
        have han : a / ν ≤ 2 * a := by rw [div_le_iff₀ hν0]; nlinarith only [ha0, hν1]
        have := mul_le_mul han (pow_le_one₀ hx.1.le (hx.2.trans hxc_le_1)) (sq_nonneg x) (by positivity)
        linarith only [this, ha1]
      have h2 : gwNu a ν x ≤ 1 := by
        unfold gwNu; exact Real.exp_le_one_iff.mpr (by linarith only [show 0 ≤ a / ν * x ^ 2 by positivity])
      have h3 : E x ≤ Cf₀ * P ^ 2 * Real.exp (-(K_cut * Real.log P)) := hH4 x ⟨hx.1.le, hx.2⟩
      have h4 : f x ≤ P := (hH1.2.2.2.2 x ⟨hx.1.le, hx.2⟩).2.1.trans (hH1.2.2.2.2 x ⟨hx.1.le, hx.2⟩).2.2
      have hrat_lo : Real.exp (-a) ≤ gwNu a ν 1 / gw a 1 := by
        unfold gwNu gw; rw [← Real.exp_sub]; apply Real.exp_le_exp.mpr
        have han : a / ν ≤ 2 * a := by rw [div_le_iff₀ hν0]; nlinarith only [ha0, hν1]
        linarith only [han, ha0]
      have hexp_k : P ^ 3 * Real.exp (-(K_cut * Real.log P)) ≤ Real.exp (-a) * Real.exp (-(1 / 8 * a)) := by
        have hP3 : P ^ 3 ≤ Real.exp (3 * a) := by
          calc P ^ 3 ≤ (Real.exp a) ^ 3 := pow_le_pow_left₀ hP0.le ((Real.log_le_iff_le_exp hP0).mp hlogP_le_a) 3
            _ = Real.exp (3 * a) := by rw [← Real.exp_nat_mul]; push_cast; ring
        have hk : Real.exp (-(K_cut * Real.log P)) ≤ Real.exp (-(5 * a)) :=
          Real.exp_le_exp.mpr (by nlinarith only [hKcut_ge, hlogP_ge_a2, ha0])
        calc P ^ 3 * Real.exp (-(K_cut * Real.log P))
            ≤ Real.exp (3 * a) * Real.exp (-(5 * a)) := mul_le_mul hP3 hk (Real.exp_pos _).le (by positivity)
          _ = Real.exp (-(2 * a)) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-a) * Real.exp (-(1 / 8 * a)) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [ha0])
      have hdec1 := hpow_exp_le 1 (1 / 8) (by rw [hEtail_eq]; omega) hcdec_18; rw [pow_one] at hdec1
      have h3Cf_le : 3 * Cf₀ ≤ K_big := by
        have := mul_four_le_Kbig hKbig_eq (by positivity : 0 ≤ B) (c := 3) (by norm_num) hCf₀.le hB_le.2.2.2.2.2.1
          zero_le_one hB1 zero_le_one hB1 zero_le_one hB1
        simpa only [mul_one] using this
      calc (1 + a / ν * x ^ 2) * gwNu a ν x * (E x * f x)
          ≤ (3 * a) * 1 * ((Cf₀ * P ^ 2 * Real.exp (-(K_cut * Real.log P))) * P) :=
            mul_le_mul (mul_le_mul h1 h2 (by unfold gwNu; exact (Real.exp_pos _).le) (by positivity))
              (mul_le_mul h3 h4 (hf_bd x hx.1.le).1 (by positivity))
              (mul_nonneg (hE_bd x hx.1.le).1 (hf_bd x hx.1.le).1) (by positivity)
        _ = (3 * Cf₀) * a * (P ^ 3 * Real.exp (-(K_cut * Real.log P))) := by ring
        _ ≤ K_big * a * (Real.exp (-a) * Real.exp (-(1 / 8 * a))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h3Cf_le ha0.le) hexp_k (by positivity) (by positivity)
        _ = K_big * (a * Real.exp (-(1 / 8 * a))) * Real.exp (-a) := by ring
        _ ≤ K_big * ((ν⁻¹ - 1) / (10 ^ 6 * K_big)) * (gwNu a ν 1 / gw a 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdec1 hKbig0.le) hrat_lo (Real.exp_pos _).le (by positivity)
        _ = ((ν⁻¹ - 1) / 10 ^ 6) * (gwNu a ν 1 / gw a 1) := by field_simp [hKbig0.ne']
        _ ≤ (1 / 2) * (gwNu a ν 1 / gw a 1) :=
            mul_le_mul_of_nonneg_right (by linarith only [hν_inv_le2])
              (div_nonneg (by unfold gwNu; exact (Real.exp_pos _).le) (gw_pos a 1).le)
    · rw [← hM3_eq]
      have hP8_exp : P ^ (-(8 : ℝ)) ≤ Real.exp (-(4 * a)) :=
        (hP_rpow_exp (r := 8) (by norm_num)).trans_eq (by congr 1; ring)
      have hdec := hpow_exp_le 1 4 (by rw [hEtail_eq]; omega) (hcdec_18.trans (by norm_num)); rw [pow_one] at hdec
      have hM_le : 24 * M3 ≤ K_big := by
        have := mul_four_le_Kbig hKbig_eq (by positivity : 0 ≤ B) (c := 24) (by norm_num) hM3_nn hB_le.2.2.2.2.2.2.2.1
          zero_le_one hB1 zero_le_one hB1 zero_le_one hB1
        simpa only [mul_one] using this
      calc 24 * a * P ^ (-(8 : ℝ)) * M3 = (24 * M3) * (a * P ^ (-(8 : ℝ))) := by ring
        _ ≤ K_big * (a * Real.exp (-(4 * a))) :=
            mul_le_mul hM_le (mul_le_mul_of_nonneg_left hP8_exp ha0.le) (by positivity) hKbig0.le
        _ ≤ K_big * ((ν⁻¹ - 1) / (10 ^ 6 * K_big)) := mul_le_mul_of_nonneg_left hdec hKbig0.le
        _ = (ν⁻¹ - 1) / 10 ^ 6 := by field_simp [hKbig0.ne']
        _ ≤ 1 / 2 := by linarith only [hν_inv_le2]
  -- (3) RHS lower bound from `FinS7b1.amp_rhs_lower_bound`
  have hRHS_lo : (ν⁻¹ - 1) / 16 * a * gwNu a ν 1 ≤
      |(μ - S.eig .amp) * (∫ x in Ioi (0 : ℝ), gwNu a ν x * u x) -
        r * (ν * S.eig .amp) * (∫ x in Ioi (0 : ℝ), gw a x * v x)| := by
    have hmu_lo : (1 / 2) * a * √(2 * a / (π * ν)) * gwNu a ν 1 ≤ μ := by
      have h1 := (abs_le.mp hmu_err).1
      have h5a : 5 / a ≤ 1 / 2 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith only [ha50]
      have h2 := mul_le_mul_of_nonneg_right h5a (by positivity : 0 ≤ a * √(2 * a / (π * ν)) * Real.exp (-(a / (2 * ν))))
      have hgw_eq : gwNu a ν 1 = Real.exp (-(a / (2 * ν))) := by unfold gwNu; congr 1; field_simp [hν0.ne']
      rw [hgw_eq]; linarith only [h1, h2]
    obtain ⟨Cφ, hCφ⟩ := hQ_all β hβ hβ_Q .amp
    have hCφ0 : 0 ≤ Cφ := by
      have := hCφ 0 le_rfl; linarith only [this, abs_nonneg (u 0), abs_nonneg (v 0), abs_nonneg (deriv u 0), abs_nonneg (deriv v 0)]
    have huv_bd : ∀ x ≥ 0, |u x| ≤ Cφ * (1 + x) ∧ |v x| ≤ Cφ * (1 + x) := fun x hx =>
      ⟨by have := hCφ x hx; linarith only [this, abs_nonneg (v x), abs_nonneg (deriv u x), abs_nonneg (deriv v x)],
       by have := hCφ x hx; linarith only [this, abs_nonneg (u x), abs_nonneg (deriv u x), abs_nonneg (deriv v x)]⟩
    have hxnorm_u : xNorm a (fun x => u x - f x / (β * ν)) + xNorm a (fun x => f x / (β * ν) - 1) ≤ (1 / 4) * (1 / a) := by
      have hμP : μ * P ≤ 48 * a ^ 2 * Real.exp (-((1 / (2 * ν) - 1 / 2) * a)) := by
        have hexp : Real.exp (-(a / (2 * ν))) * Real.exp (a / 2) = Real.exp (-((1 / (2 * ν) - 1 / 2) * a)) := by
          rw [← Real.exp_add]; congr 1; field_simp [hν0.ne']; ring
        calc μ * P ≤ (12 * a * √a * Real.exp (-(a / (2 * ν)))) * (4 * √a * Real.exp (a / 2)) :=
              mul_le_mul hμu hPu hP0.le (by positivity)
          _ = 48 * a * (√a * √a) * (Real.exp (-(a / (2 * ν))) * Real.exp (a / 2)) := by ring
          _ = 48 * a ^ 2 * Real.exp (-((1 / (2 * ν) - 1 / 2) * a)) := by rw [Real.mul_self_sqrt ha0.le, hexp]; ring
      have hinv_sqP : (√P)⁻¹ ≤ Real.exp (-(1 / 4 * a)) := by
        have h1 : Real.exp (1 / 4 * a) ≤ √P := by
          rw [← Real.sqrt_sq (Real.exp_pos _).le]; apply Real.sqrt_le_sqrt
          rw [sq, ← Real.exp_add]; convert hexpP using 2; ring
        rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) h1
      have ha1_2a : a + 1 ≤ 2 * a := by linarith only [ha50]
      have ht1 : K₃ * (a + 1) ^ 23 * (μ * P) ≤ (1 / 8) / a := by
        have hK3_le : 48 * 2 ^ 23 * K₃ ≤ K_big := by
          have := mul_four_le_Kbig hKbig_eq (by positivity : 0 ≤ B) (c := 48 * 2 ^ 23) (by norm_num) hK₃0 hB_le.2.1
            zero_le_one hB1 zero_le_one hB1 zero_le_one hB1
          simpa only [mul_one] using this
        have hdec1 := hpow_exp_le 26 (1 / (2 * ν) - 1 / 2) (by rw [hEtail_eq]; omega) hcdec_d
        rw [le_div_iff₀ ha0]
        calc K₃ * (a + 1) ^ 23 * (μ * P) * a
            ≤ K₃ * (2 * a) ^ 23 * (48 * a ^ 2 * Real.exp (-((1 / (2 * ν) - 1 / 2) * a))) * a :=
              mul_le_mul_of_nonneg_right (mul_le_mul
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha1_2a 23) hK₃0)
                hμP (by positivity) (by positivity)) ha0.le
          _ = (48 * 2 ^ 23 * K₃) * (a ^ 26 * Real.exp (-((1 / (2 * ν) - 1 / 2) * a))) := by rw [mul_pow]; ring
          _ ≤ K_big * ((ν⁻¹ - 1) / (10 ^ 6 * K_big)) := mul_le_mul hK3_le hdec1 (by positivity) hKbig0.le
          _ = (ν⁻¹ - 1) / 10 ^ 6 := by field_simp [hKbig0.ne']
          _ ≤ 1 / 8 := by linarith only [hν_inv_le2]
      have ht2 : (K₄ * (a + 1) ^ 12 + C_gc * a ^ 8) / √P ≤ (1 / 8) / a := by
        have hK4_le : 2 ^ 12 * K₄ + C_gc ≤ K_big := by
          have h1 : 2 ^ 12 * K₄ + C_gc ≤ 2 ^ 13 * B := by linarith only [hB_le.2.2.1, hB_le.2.2.2.1, hB1]
          have h2 := mul_four_le_Kbig hKbig_eq (by positivity : 0 ≤ B) (c := 2 ^ 13) (by norm_num) (by positivity) le_rfl
            zero_le_one hB1 zero_le_one hB1 zero_le_one hB1
          exact h1.trans (by simpa only [mul_one] using h2)
        have hdec2 := hpow_exp_le 13 (1 / 4) (by rw [hEtail_eq]; omega) (hcdec_18.trans (by norm_num))
        have hnum : K₄ * (a + 1) ^ 12 + C_gc * a ^ 8 ≤ (2 ^ 12 * K₄ + C_gc) * a ^ 12 := by
          have h1 : K₄ * (a + 1) ^ 12 ≤ 2 ^ 12 * K₄ * a ^ 12 := by
            have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha1_2a 12) hK₄0
            rw [mul_pow] at this; linarith only [this]
          have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num : 8 ≤ 12)) hCgc0
          linarith only [h1, h2, hP0]
        rw [le_div_iff₀ ha0, div_eq_mul_inv]
        calc (K₄ * (a + 1) ^ 12 + C_gc * a ^ 8) * (√P)⁻¹ * a
            ≤ ((2 ^ 12 * K₄ + C_gc) * a ^ 12) * Real.exp (-(1 / 4 * a)) * a :=
              mul_le_mul_of_nonneg_right (mul_le_mul hnum hinv_sqP (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by positivity)) ha0.le
          _ = (2 ^ 12 * K₄ + C_gc) * (a ^ 13 * Real.exp (-(1 / 4 * a))) := by ring
          _ ≤ K_big * ((ν⁻¹ - 1) / (10 ^ 6 * K_big)) := mul_le_mul hK4_le hdec2 (by positivity) hKbig0.le
          _ = (ν⁻¹ - 1) / 10 ^ 6 := by field_simp [hKbig0.ne']
          _ ≤ 1 / 8 := by linarith only [hν_inv_le2]
      linarith only [hxnorm_col, hgc_bd, ht1, ht2,
        show K₄ * (a + 1) ^ 12 / √P + C_gc * a ^ 8 / √P = (K₄ * (a + 1) ^ 12 + C_gc * a ^ 8) / √P by ring,
        show (1 / 8) / a + (1 / 8) / a = (1 / 4) * (1 / a) by ring]
    have hv_norm : xNorm a v ≤ KN * (a + 1) ^ 2 := by
      have hfd := mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi .amp).2).2⟩
      have hae : ((S.phi .amp : H2Space a).2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (v x : ℂ) := by
        filter_upwards [(ouRep_spec D.ha hfd).2.1, PF.ae_pos_ouMeasure a] with x e1 hx
        rw [e1, (ouRep_phi S .amp hx.le).2]
      have hm : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) := (Lp.memLp _).ae_eq hae
      have hEq : (S.phi .amp : H2Space a).2 = hm.toLp _ := Lp.ext (hae.trans hm.coeFn_toLp.symm)
      have h1 : xNorm a v = ‖(S.phi .amp : H2Space a).2‖ := by rw [hEq, norm_toLp_real_gw]; rfl
      rw [h1]; exact (norm_snd_le _).trans hφ_norm
    have hKN_small : 1920 * KN * (a ^ 4 * Real.exp (-((1 / (2 * ν) - 1 / 2) * a))) ≤ (ν⁻¹ - 1) / 16 * a := by
      have hKN_le : 1920 * KN ≤ K_big := by
        have := mul_four_le_Kbig hKbig_eq (by positivity : 0 ≤ B) (c := 1920) (by norm_num) hKN0 hB_le.1
          zero_le_one hB1 zero_le_one hB1 zero_le_one hB1
        simpa only [mul_one] using this
      have hdec := hpow_exp_le 4 (1 / (2 * ν) - 1 / 2) (by rw [hEtail_eq]; omega) hcdec_d
      calc 1920 * KN * (a ^ 4 * Real.exp (-((1 / (2 * ν) - 1 / 2) * a)))
          ≤ K_big * ((ν⁻¹ - 1) / (10 ^ 6 * K_big)) := mul_le_mul hKN_le hdec (by positivity) hKbig0.le
        _ = (ν⁻¹ - 1) / 10 ^ 6 := by field_simp [hKbig0.ne']
        _ ≤ (ν⁻¹ - 1) / 16 * a := by nlinarith only [hν_inv_gt1, ha50]
    exact amp_rhs_lower_bound hν1 hν2 ha50 hP0 hμ0 hβ1 hpos_lam hrat_lam hmu_lo hμu hr_nn hRatio
      (hphi_sm β hβ hβ_sm .amp).1.continuous (hphi_sm β hβ hβ_sm .amp).2.continuous hpf_Fsm.continuous
      hf_bd ⟨Cφ, hCφ0, huv_bd⟩ hxnorm_u hKN0 hv_norm hKN_small
  -- (4) Unpack `CentralBounds` and prove central-column `Y₀` regularity
  have hcb_of : ∀ i ∈ centralModes,
      CentralBounds 20 K_cut (C_cc * a ^ n_cc) a P ν μ (S.eig i) xc_fr xh_fr
        (R10.pinX D.ha wPin P (profW' ν β) (S.phi i : H2Space a))
        (ouRep D.ha (S.phi i : H2Space a).1) (ouRepD D.ha (S.phi i : H2Space a).1)
        (ouRep D.ha (S.phi i : H2Space a).2)
        (fun x => ouRep D.ha (S.phi i : H2Space a).1 x -
          R10.pinX D.ha wPin P (profW' ν β) (S.phi i : H2Space a) * (refFaU ν β x : ℂ))
        (fun x => ouRepD D.ha (S.phi i : H2Space a).1 x -
          R10.pinX D.ha wPin P (profW' ν β) (S.phi i : H2Space a) * (refFaU1 ν β x : ℂ))
        (fun x => ouRep D.ha (S.phi i : H2Space a).2 x -
          R10.pinX D.ha wPin P (profW' ν β) (S.phi i : H2Space a) * (refFaV ν β x : ℂ))
        (fun x => ouRepD D.ha (S.phi i : H2Space a).2 x -
          R10.pinX D.ha wPin P (profW' ν β) (S.phi i : H2Space a) * (refFaV1 ν β x : ℂ)) := fun i hi => by
    have hnorm : (S.eig i = Φ.lam .weak β ∧ ‖(S.phi i : H2Space a)‖ = 1) ∨
        (S.eig i = Φ.lam .amp β ∧ ouRep D.ha (S.phi i : H2Space a).1 0 = 1) := by
      have hmem : i = .weak ∨ i = .amp := by simpa [centralModes] using hi
      rcases hmem with rfl | rfl
      · exact Or.inl ⟨Φ.isNamed.eig_eq β hβ .weak, S.hnorm_weak⟩
      · exact Or.inr ⟨Φ.isNamed.eig_eq β hβ .amp, Complex.ext S.hnorm_amp (S.hphi_real .amp 0 le_rfl).1⟩
    exact (hcc₀ D (S.eig i) (S.phi i) (S.hphi_eig i) hnorm _ rfl).2.2.2
  have hchi_re_eq : ∀ (i : ModeIdx) {x : ℝ}, 0 ≤ x →
      |S.chiU i x| = ‖ouRep D.ha (S.phi i : H2Space a).1 x -
          R10.pinX D.ha wPin P (profW' ν β) (S.phi i : H2Space a) * (refFaU ν β x : ℂ)‖ ∧
      |S.chiV i x| = ‖ouRep D.ha (S.phi i : H2Space a).2 x -
          R10.pinX D.ha wPin P (profW' ν β) (S.phi i : H2Space a) * (refFaV ν β x : ℂ)‖ := fun i {x} hx => by
    have hpin : R10.pinX D.ha wPin P (profW' ν β) (S.phi i : H2Space a) = (S.pinCoeff i : ℂ) :=
      Complex.ext rfl (by simp [pinX_im_zero_of_real D.ha fun t ht => (S.hphi_real i t ht).2])
    rw [(ouRep_phi S i hx).1, (ouRep_phi S i hx).2, hpin]
    constructor <;> (rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; rfl)
  set T_cc : ℝ := C_cc * a ^ n_cc
  have hT_nn : 0 ≤ T_cc := by positivity
  have hCent_reg : ∀ i ∈ centralModes,
      BddAbove ((fun x => max |S.chiU i x| |S.chiV i x|) '' stripSet P C.M) ∧
      AEStronglyMeasurable (fun x => √(E x) * S.chiU i x) (volume.restrict (Ioi 0)) ∧
      IntegrableOn (fun x => (√(E x) * S.chiU i x) ^ 2 * gw a x) (Ioi 0) := fun i hi => by
    have hcb := hcb_of i hi
    have hchiU_c : Continuous (S.chiU i) :=
      (hphi_sm β hβ hβ_sm i).1.continuous.sub (continuous_const.mul
        ((continuous_id.mul ((hpf_Fsm.continuous_deriv (by simp)).congr fun x => (hpf_ode x).1.deriv)).neg))
    refine ⟨⟨2 * T_cc, fun y hy => ?_⟩,
      ((Real.continuous_sqrt.comp (Real.continuous_exp.comp hpf_Wsm.continuous)).mul hchiU_c).aestronglyMeasurable,
      integrableOn_of_poly_gw1 ((((Real.continuous_sqrt.comp (Real.continuous_exp.comp hpf_Wsm.continuous)).mul hchiU_c).pow 2).mul (continuous_gw a)).aestronglyMeasurable
        (C := 6 * P ^ 2 * T_cc ^ 2) (k := 1) fun x hx => ?_⟩
    · rcases hy with ⟨x, hx, rfl⟩
      have hx2 : x ≤ 2 := by
        have hη : etaCoord P x ≤ K_cut * Real.log P :=
          (abs_le.mp hx.2).2.trans (mul_le_mul_of_nonneg_right hCM_lt_Kcut.le hlogP_pos.le)
        unfold etaCoord at hη
        have h1 : x ≤ xh := by
          dsimp only [xh]; unfold cutPoint
          linarith only [(le_div_iff₀ hP0).mpr (by linarith only [hη] : (x - 1) * P ≤ K_cut * Real.log P - innerC0)]
        exact h1.trans hxh_le_two
      have hsq2 : (1 + x) ^ (1 / 2 : ℝ) ≤ 2 := by
        calc (1 + x) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by linarith only [hx.1]) (by linarith only [hx2]) (by norm_num)
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      have h1 := (hcb.chiV x hx.1).1; have h2 := (hcb.chiV x hx.1).2
      rw [← (hchi_re_eq i hx.1).1] at h1; rw [← (hchi_re_eq i hx.1).2] at h2
      exact max_le (h1.trans (by nlinarith only [hsq2, hT_nn])) (h2.trans (by nlinarith only [hsq2, hT_nn]))
    · rw [pow_one, abs_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le), mul_pow,
        Real.sq_sqrt (hE_bd x hx.le).1]
      have h1 := (hcb.chiV x hx.le).1; rw [← (hchi_re_eq i hx.le).1] at h1
      have hsq : S.chiU i x ^ 2 ≤ T_cc ^ 2 * (1 + x) := by
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, mul_pow, ← Real.rpow_natCast ((1 + x) ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul (by linarith only [hx])] at h2
        norm_num at h2; exact h2
      calc E x * S.chiU i x ^ 2 * gw a x
          ≤ (6 * P ^ 2) * (T_cc ^ 2 * (1 + x)) * gw 1 x :=
            mul_le_mul (mul_le_mul (hE_bd x hx.le).2 hsq (sq_nonneg _) (by positivity))
              (gw_le_gw1 ha1) (gw_pos a x).le (by positivity)
        _ = 6 * P ^ 2 * T_cc ^ 2 * (1 + x) * gw 1 x := by ring
  -- (5) LHS upper bound from `FinS7b1.amp_lhs_upper_bound`
  have hcb_amp := hcb_of .amp (by simp [centralModes])
  have hgw_nn : 0 ≤ gwNu a ν 1 := by unfold gwNu; exact (Real.exp_pos _).le
  have hLHS_hi : |∫ x in Ioi (0 : ℝ), (gwNu a ν x - r * gw a x) * (E x * χu x + E x * f x * χv x)| ≤
      (24 * √(K_cut * a) + 72) * gwNu a ν 1 * (P * y0FnNorm a P C.M E χu χv) + gwNu a ν 1 := by
    have hE_c : Continuous E := Real.continuous_exp.comp hpf_Wsm.continuous
    have hchiU_c : Continuous χu := (hphi_sm β hβ hβ_sm .amp).1.continuous.sub
      (continuous_const.mul ((continuous_id.mul ((hpf_Fsm.continuous_deriv (by simp)).congr fun x => (hpf_ode x).1.deriv)).neg))
    have hchiV_c : Continuous χv := (hphi_sm β hβ hβ_sm .amp).2.continuous.sub
      (continuous_const.mul ((continuous_id.mul ((hpf_Wsm.continuous_deriv (by simp)).congr fun x => (hpf_ode x).2.2.1.deriv)).neg.sub continuous_const))
    have hi_lhs : IntegrableOn (fun x => (gwNu a ν x - r * gw a x) * (E x * χu x + E x * f x * χv x)) (Ioi 0) :=
      (hi_chi_nu.sub (hi_chi_1.const_mul r)).congr_fun (fun x _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
    set C_hot := 144 * T_cc * P ^ (-(9 : ℝ))
    set C_wL := (2 * K_cut * a) * P ^ 2 * (P ^ (-(C.M / 2)) + Np₀.eval a * P⁻¹ * (2 * K_cut * a) ^ Np₀.deg) * (T_cc / P)
    set C_wR := P ^ 2 * (Cf₀ * Real.exp (cf₀ * |ηh₀|) * P ^ (-(cf₀ * C.M))) * (T_cc / P)
    refine amp_lhs_upper_bound (C_hot := C_hot) (C_wL := C_wL) (C_wR := C_wR)
      hν1 hν2 ha1 hP1 hKcut0 C.hM_pos hCM_lt_Kcut hxc_ge_half hxc_le_1 h1_le_xh
      hlogP_le_a hinv_gw1 (fun x hx => ⟨(hgw_mid x hx).1, (hgw_mid x hx).2.1, (hgw_mid x hx).2.2.1⟩)
      hr_nn hRatio hE_c hpf_Fsm.continuous hchiU_c hchiV_c hi_lhs
      (hCent_reg .amp (by simp [centralModes])).2.2 (hCent_reg .amp (by simp [centralModes])).1
      hE_bd hE_mid hf_bd hEF_steady ?_ (by positivity) ?_ ?_ (by have := Np₀.eval_nonneg ha0.le; positivity) ?_ ?_ (by positivity) ?_ ?_
    · -- Cold pointwise `≤ (1/4) gwNu a ν 1`
      intro x hx
      have h1_le_P2gw : 1 ≤ P ^ 2 * gwNu a ν 1 := by
        unfold gwNu
        have h1 : Real.exp (a / (2 * ν)) ≤ P ^ 2 := by
          have h2 : a / (2 * ν) ≤ a := by
            have : a / (2 * ν) = a * (ν⁻¹ / 2) := by field_simp [hν0.ne']
            rw [this]; nlinarith only [hν_inv_le2, ha0]
          calc Real.exp (a / (2 * ν)) ≤ Real.exp a := Real.exp_le_exp.mpr h2
            _ = Real.exp (a / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ P ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hexpP 2
        have h2 : -(a / ν * 1 ^ 2) / 2 = -(a / (2 * ν)) := by field_simp [hν0.ne']
        rw [h2, Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]; exact h1
      have hw : |gwNu a ν x - r * gw a x| ≤ 6 * P ^ 2 * gwNu a ν 1 := by
        have h1 : gwNu a ν x ≤ 1 := by
          unfold gwNu; exact Real.exp_le_one_iff.mpr (by linarith only [show 0 ≤ a / ν * x ^ 2 by positivity])
        have h2 : gw a x ≤ 1 := by
          unfold gw; exact Real.exp_le_one_iff.mpr (by linarith only [show 0 ≤ a * x ^ 2 by positivity])
        have h3 : r * gw a x ≤ 5 * P * gwNu a ν 1 := by
          have h4 : (gw a 1)⁻¹ ≤ P := hinv_gw1.trans (div_le_self hP0.le hsq_a_ge1)
          calc r * gw a x ≤ 5 * (gwNu a ν 1 / gw a 1) * 1 :=
                mul_le_mul hRatio h2 (gw_pos a x).le (by have := gw_pos a 1; positivity)
            _ = 5 * (gw a 1)⁻¹ * gwNu a ν 1 := by rw [mul_one, div_eq_mul_inv]; ring
            _ ≤ 5 * P * gwNu a ν 1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) hgw_nn
        have h5 : 5 * P ≤ 5 * P ^ 2 := by nlinarith only [hP1]
        have h6 : |gwNu a ν x - r * gw a x| ≤ gwNu a ν x + r * gw a x := by
          rw [abs_le]; constructor <;> linarith only [show 0 ≤ gwNu a ν x by unfold gwNu; exact (Real.exp_pos _).le,
            mul_nonneg hr_nn (gw_pos a x).le]
        nlinarith only [h6, h1, h1_le_P2gw, h3, h5, hgw_nn]
      have hEF : |E x * χu x + E x * f x * χv x| ≤ 8 * Cf₀ * T_cc * P ^ 3 * Real.exp (-(K_cut * Real.log P)) := by
        have hsq2 : (1 + x) ^ (1 / 2 : ℝ) ≤ 2 := by
          calc (1 + x) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (by linarith only [hx.1]) (by linarith only [hx.2, hxc_le_1]) (by norm_num)
            _ = 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
        have hcu : |χu x| ≤ 2 * T_cc := by
          have := (hcb_amp.chiV x hx.1.le).1; rw [← (hchi_re_eq .amp hx.1.le).1] at this; nlinarith only [this, hsq2, hT_nn]
        have hcv : |χv x| ≤ 2 * T_cc := by
          have := (hcb_amp.chiV x hx.1.le).2; rw [← (hchi_re_eq .amp hx.1.le).2] at this; nlinarith only [this, hsq2, hT_nn]
        have hEx := hH4 x ⟨hx.1.le, hx.2⟩
        have hfx : f x ≤ P := (hH1.2.2.2.2 x ⟨hx.1.le, hx.2⟩).2.1.trans (hH1.2.2.2.2 x ⟨hx.1.le, hx.2⟩).2.2
        have h1 : |E x * χu x| ≤ 2 * Cf₀ * T_cc * P ^ 2 * Real.exp (-(K_cut * Real.log P)) := by
          rw [abs_mul, abs_of_nonneg (hE_bd x hx.1.le).1]
          exact (mul_le_mul hEx hcu (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have h2 : |E x * f x * χv x| ≤ 2 * Cf₀ * T_cc * P ^ 3 * Real.exp (-(K_cut * Real.log P)) := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hE_bd x hx.1.le).1 (hf_bd x hx.1.le).1)]
          exact (mul_le_mul (mul_le_mul hEx hfx (hf_bd x hx.1.le).1 (by positivity)) hcv (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have h1' : 2 * Cf₀ * T_cc * P ^ 2 * Real.exp (-(K_cut * Real.log P)) ≤
            2 * Cf₀ * T_cc * P ^ 3 * Real.exp (-(K_cut * Real.log P)) := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 (by norm_num : 2 ≤ 3)) (by positivity : 0 ≤ 2 * Cf₀ * T_cc))
            (Real.exp_pos (-(K_cut * Real.log P))).le
          linarith only [this]
        have hnn : 0 ≤ Cf₀ * T_cc * P ^ 3 * Real.exp (-(K_cut * Real.log P)) := by positivity
        exact (abs_add_le _ _).trans (by linarith only [h1, h2, h1', hnn])
      have hP5_exp : P ^ 5 * Real.exp (-(K_cut * Real.log P)) ≤ Real.exp (-(1 / 8 * a)) := by
        have hP5 : P ^ 5 ≤ Real.exp (5 * a) := by
          calc P ^ 5 ≤ (Real.exp a) ^ 5 := pow_le_pow_left₀ hP0.le ((Real.log_le_iff_le_exp hP0).mp hlogP_le_a) 5
            _ = Real.exp (5 * a) := by rw [← Real.exp_nat_mul]; push_cast; ring
        have hk : Real.exp (-(K_cut * Real.log P)) ≤ Real.exp (-(6 * a)) :=
          Real.exp_le_exp.mpr (by nlinarith only [hKcut_ge, hlogP_ge_a2, ha0])
        calc P ^ 5 * Real.exp (-(K_cut * Real.log P)) ≤ Real.exp (5 * a) * Real.exp (-(6 * a)) :=
              mul_le_mul hP5 hk (Real.exp_pos _).le (by positivity)
          _ = Real.exp (-a) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-(1 / 8 * a)) := Real.exp_le_exp.mpr (by linarith only [ha0])
      have hdec := hpow_exp_le n_cc (1 / 8) (by rw [hEtail_eq]; omega) hcdec_18
      have hC_le : 48 * Cf₀ * C_cc ≤ K_big := by
        have := mul_four_le_Kbig hKbig_eq (by positivity : 0 ≤ B) (c := 48) (by norm_num) hCf₀.le hB_le.2.2.2.2.2.1
          (by linarith only [hCcc1]) hB_le.2.2.2.2.1 zero_le_one hB1 zero_le_one hB1
        simpa only [mul_one] using this
      rw [abs_mul]
      calc |gwNu a ν x - r * gw a x| * |E x * χu x + E x * f x * χv x|
          ≤ (6 * P ^ 2 * gwNu a ν 1) * (8 * Cf₀ * T_cc * P ^ 3 * Real.exp (-(K_cut * Real.log P))) :=
            mul_le_mul hw hEF (abs_nonneg _) (by positivity)
        _ = (48 * Cf₀ * C_cc) * (a ^ n_cc * (P ^ 5 * Real.exp (-(K_cut * Real.log P)))) * gwNu a ν 1 := by
            dsimp only [T_cc]; ring
        _ ≤ K_big * ((ν⁻¹ - 1) / (10 ^ 6 * K_big)) * gwNu a ν 1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul hC_le
              ((mul_le_mul_of_nonneg_left hP5_exp (by positivity)).trans hdec) (by positivity) hKbig0.le) hgw_nn
        _ = ((ν⁻¹ - 1) / 10 ^ 6) * gwNu a ν 1 := by field_simp [hKbig0.ne']
        _ ≤ (1 / 4) * gwNu a ν 1 := mul_le_mul_of_nonneg_right (by linarith only [hν_inv_le2]) hgw_nn
    · -- Hot pointwise `≤ (C_hot * gwNu a ν 1) * ((1 + x)^3 * gw 1 x)`
      intro x hx
      have hx1 : 1 ≤ x := h1_le_xh.trans hx.le
      have hx0 : 0 ≤ x := by linarith only [hx1]
      have he12 : Real.exp (1 / 2) ≤ 2 := by
        have h1 := Real.exp_one_lt_d9; have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        by_contra hgt; push Not at hgt
        have h3 : (2 : ℝ) ^ 2 < Real.exp (1 / 2) ^ 2 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
        norm_num at h3; linarith only [h1, h2, h3]
      have hgw1_h : gw a x ≤ 2 * gw a 1 * gw 1 x := by
        have heq : gw a x / gw a 1 = Real.exp (-(a * (x ^ 2 - 1) / 2)) := by unfold gw; rw [← Real.exp_sub]; congr 1; ring
        rw [show 2 * gw a 1 * gw 1 x = (2 * gw 1 x) * gw a 1 by ring, ← div_le_iff₀ (gw_pos a 1), heq]
        calc Real.exp (-(a * (x ^ 2 - 1) / 2)) ≤ Real.exp (-(1 * (x ^ 2 - 1) / 2)) :=
              Real.exp_le_exp.mpr (by nlinarith only [ha1, show 0 ≤ x ^ 2 - 1 by nlinarith only [hx1]])
          _ = Real.exp (1 / 2) * gw 1 x := by unfold gw; rw [← Real.exp_add]; congr 1; ring
          _ ≤ 2 * gw 1 x := mul_le_mul_of_nonneg_right he12 (gw_pos 1 x).le
      have hgwnu_h : gwNu a ν x ≤ 2 * gwNu a ν 1 * gw 1 x := by
        have heq : gwNu a ν x / gwNu a ν 1 = Real.exp (-(a / ν * (x ^ 2 - 1) / 2)) := by unfold gwNu; rw [← Real.exp_sub]; congr 1; ring
        have hpos : 0 < gwNu a ν 1 := by unfold gwNu; exact Real.exp_pos _
        rw [show 2 * gwNu a ν 1 * gw 1 x = (2 * gw 1 x) * gwNu a ν 1 by ring, ← div_le_iff₀ hpos, heq]
        have han1 : 1 ≤ a / ν := by rw [le_div_iff₀ hν0]; linarith only [ha1, hν2]
        calc Real.exp (-(a / ν * (x ^ 2 - 1) / 2)) ≤ Real.exp (-(1 * (x ^ 2 - 1) / 2)) :=
              Real.exp_le_exp.mpr (by nlinarith only [han1, show 0 ≤ x ^ 2 - 1 by nlinarith only [hx1]])
          _ = Real.exp (1 / 2) * gw 1 x := by unfold gw; rw [← Real.exp_add]; congr 1; ring
          _ ≤ 2 * gw 1 x := mul_le_mul_of_nonneg_right he12 (gw_pos 1 x).le
      have hw : |gwNu a ν x - r * gw a x| ≤ 12 * gwNu a ν 1 * gw 1 x := by
        have h1 : r * gw a x ≤ 10 * gwNu a ν 1 * gw 1 x := by
          calc r * gw a x ≤ (5 * (gwNu a ν 1 / gw a 1)) * (2 * gw a 1 * gw 1 x) :=
                mul_le_mul hRatio hgw1_h (gw_pos a x).le (by have := gw_pos a 1; positivity)
            _ = 10 * gwNu a ν 1 * gw 1 x := by field_simp [(gw_pos a 1).ne']; ring
        have h2 : |gwNu a ν x - r * gw a x| ≤ gwNu a ν x + r * gw a x := by
          rw [abs_le]; constructor <;> linarith only [show 0 ≤ gwNu a ν x by unfold gwNu; exact (Real.exp_pos _).le,
            mul_nonneg hr_nn (gw_pos a x).le]
        linarith only [h2, hgwnu_h, h1]
      have hch := hcb_amp.hot x hx.le
      have hcu : |χu x| ≤ T_cc * P ^ (-(22 : ℝ)) * (1 + x) := by
        have h1 := hch.1.1; rw [← (hchi_re_eq .amp hx0).1] at h1
        have hsq : (1 + x) ^ (1 / 2 : ℝ) ≤ 1 + x := by
          calc (1 + x) ^ (1 / 2 : ℝ) ≤ (1 + x) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith only [hx1]) (by norm_num)
            _ = 1 + x := Real.rpow_one _
        exact h1.trans (by rw [show -(20 + 2 : ℝ) = -(22 : ℝ) by norm_num]; exact mul_le_mul_of_nonneg_left hsq (by positivity))
      have hcv : |χv x| ≤ T_cc / P * (1 + x) := by have h1 := hch.2.1; rw [← (hchi_re_eq .amp hx0).2] at h1; exact h1
      have hEF : |E x * χu x + E x * f x * χv x| ≤ 12 * T_cc * P ^ (-(9 : ℝ)) * (1 + x) ^ 3 := by
        have h1 : |E x * χu x| ≤ 6 * T_cc * P ^ (-(9 : ℝ)) * (1 + x) ^ 3 := by
          rw [abs_mul, abs_of_nonneg (hE_bd x hx0).1]
          have hP20 : P ^ 2 * P ^ (-(22 : ℝ)) ≤ P ^ (-(9 : ℝ)) := by
            rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0]; exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
          calc E x * |χu x| ≤ (6 * P ^ 2) * (T_cc * P ^ (-(22 : ℝ)) * (1 + x)) :=
                mul_le_mul (hE_bd x hx0).2 hcu (abs_nonneg _) (by positivity)
            _ = 6 * T_cc * (P ^ 2 * P ^ (-(22 : ℝ))) * (1 + x) := by ring
            _ ≤ 6 * T_cc * P ^ (-(9 : ℝ)) * (1 + x) ^ 3 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hP20 (by positivity)) (le_self_pow₀ (by linarith only [hx1]) (by norm_num)) (by positivity) (by positivity)
        have h2 : |E x * f x * χv x| ≤ 6 * T_cc * P ^ (-(9 : ℝ)) * (1 + x) ^ 3 := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hE_bd x hx0).1 (hf_bd x hx0).1)]
          have hP9 : P ^ 2 * P ^ (-(10 : ℝ)) / P = P ^ (-(9 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one P, ← Real.rpow_natCast P 2, ← Real.rpow_add hP0, ← Real.rpow_add hP0]; norm_num
          calc E x * f x * |χv x| ≤ (6 * P ^ 2 * (P ^ (-(10 : ℝ)) * (1 + x))) * (T_cc / P * (1 + x)) :=
                mul_le_mul (mul_le_mul (hE_bd x hx0).2 (hhot_f x hx) (hf_bd x hx0).1 (by positivity)) hcv (abs_nonneg _) (by positivity)
            _ = 6 * T_cc * (P ^ 2 * P ^ (-(10 : ℝ)) / P) * (1 + x) ^ 2 := by ring
            _ ≤ 6 * T_cc * P ^ (-(9 : ℝ)) * (1 + x) ^ 3 := by
                rw [hP9]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hx1]) (by norm_num)) (by positivity)
        exact (abs_add_le _ _).trans (by linarith only [h1, h2])
      rw [abs_mul]
      exact (mul_le_mul hw hEF (abs_nonneg _) (by have := gw_pos 1 x; positivity)).trans_eq (by dsimp only [C_hot]; ring)
    · -- `C_hot * M3 ≤ 1 / 4`
      rw [← hM3_eq]
      have hP9_exp : P ^ (-(9 : ℝ)) ≤ Real.exp (-(4 * a)) :=
        (hP_rpow_exp (r := 9) (by norm_num)).trans (Real.exp_le_exp.mpr (by linarith only [ha0]))
      have hdec := hpow_exp_le n_cc 4 (by rw [hEtail_eq]; omega) (hcdec_18.trans (by norm_num))
      have hC_le : 144 * C_cc * M3 ≤ K_big := by
        have := mul_four_le_Kbig hKbig_eq (by positivity : 0 ≤ B) (c := 144) (by norm_num) (by linarith only [hCcc1]) hB_le.2.2.2.2.1
          hM3_nn hB_le.2.2.2.2.2.2.2.1 zero_le_one hB1 zero_le_one hB1
        simpa only [mul_one] using this
      calc C_hot * M3 = (144 * C_cc * M3) * (a ^ n_cc * P ^ (-(9 : ℝ))) := by dsimp only [C_hot, T_cc]; ring
        _ ≤ K_big * ((ν⁻¹ - 1) / (10 ^ 6 * K_big)) :=
            mul_le_mul hC_le ((mul_le_mul_of_nonneg_left hP9_exp (by positivity)).trans hdec) (by positivity) hKbig0.le
        _ = (ν⁻¹ - 1) / 10 ^ 6 := by field_simp [hKbig0.ne']
        _ ≤ 1 / 4 := by linarith only [hν_inv_le2]
    · -- Left wing pointwise `≤ C_wL`
      intro x hx
      have hx0 : 0 ≤ x := by linarith only [hxc_ge_half, hx.1]
      have hη_hi : etaCoord P x ≤ -(C.M * Real.log P) := by
        have h1 := hx.2; unfold cutPoint at h1; unfold etaCoord
        linarith only [(le_div_iff₀ hP0).mp (by linarith only [h1] : x - 1 ≤ (-C.M * Real.log P - innerC0) / P)]
      have hη_abs : |etaCoord P x| ≤ K_cut * Real.log P := by
        unfold etaCoord; rw [abs_le]; constructor
        · have h1 := hx.1.le; unfold cutPoint at h1
          linarith only [(div_le_iff₀ hP0).mp (by linarith only [h1] : (-K_cut * Real.log P - innerC0) / P ≤ x - 1)]
        · have h1 := hη_hi; unfold etaCoord at h1
          nlinarith only [h1, C.hM_pos, hlogP_pos, hKcut_ge]
      have h2 := hH2 x hx0 hη_abs
      have hNp0 : 0 ≤ Np₀.eval a := Np₀.eval_nonneg ha0.le
      have h2η : 2 + |etaCoord P x| ≤ 2 * K_cut * a := by
        have := mul_le_mul_of_nonneg_left hlogP_le_a hKcut0.le; nlinarith only [hη_abs, this, hKcut_ge, ha1]
      have h1η : 1 + |etaCoord P x| ≤ 2 * K_cut * a := by linarith only [h2η]
      have hE_wing : E x ≤ P ^ 2 * (P ^ (-(C.M / 2)) + Np₀.eval a * P⁻¹ * (2 * K_cut * a) ^ Np₀.deg) := by
        have hab : E x / (ν * P ^ 2) - Real.exp (-(innerTheta (etaCoord P x))) / 2 ≤
            Np₀.eval a * P⁻¹ * (2 * K_cut * a) ^ Np₀.deg :=
          ((abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans h2)).2).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1η _) (by positivity))
        have hθ_lo : C.M / 2 * Real.log P ≤ innerTheta (etaCoord P x) := by
          have := innerTheta_ge_one_add_neg_half (by nlinarith only [hη_hi, C.hM_pos, hlogP_pos] : etaCoord P x ≤ 0)
          linarith only [this, hη_hi]
        have he_bd : Real.exp (-(innerTheta (etaCoord P x))) / 2 ≤ P ^ (-(C.M / 2)) := by
          have h1 := Real.exp_le_exp.mpr (by linarith only [hθ_lo] : -(innerTheta (etaCoord P x)) ≤ -(C.M / 2 * Real.log P))
          have h2' : Real.exp (-(C.M / 2 * Real.log P)) = P ^ (-(C.M / 2)) := by rw [Real.rpow_def_of_pos hP0]; congr 1; ring
          rw [← h2']; linarith only [h1, Real.exp_pos (-(innerTheta (etaCoord P x)))]
        have hq : E x / (ν * P ^ 2) ≤ P ^ (-(C.M / 2)) + Np₀.eval a * P⁻¹ * (2 * K_cut * a) ^ Np₀.deg := by
          linarith only [hab, he_bd]
        have hmul := (div_le_iff₀ (by positivity : 0 < ν * P ^ 2)).mp hq
        have hνP : ν * P ^ 2 ≤ P ^ 2 := by nlinarith only [hν2, sq_nonneg P]
        have hbr0 : 0 ≤ P ^ (-(C.M / 2)) + Np₀.eval a * P⁻¹ * (2 * K_cut * a) ^ Np₀.deg :=
          add_nonneg (Real.rpow_nonneg hP0.le _) (by positivity)
        exact (hmul.trans (mul_le_mul_of_nonneg_left hνP hbr0)).trans_eq (mul_comm _ _)
      have hf_wing : f x ≤ 2 * K_cut * a := by
        have hab : f x - innerTheta (etaCoord P x) ≤ 1 / 4 :=
          (abs_le.mp ((le_add_of_nonneg_left (abs_nonneg _)).trans (h2.trans (hH2_small x hx0 hη_abs)))).2
        linarith only [hab, innerTheta_le_one_add_abs (etaCoord P x), h2η]
      have hcv : |χv x| ≤ T_cc / P := by
        have hx_fr : x ∈ Icc xc_fr xh_fr := ⟨F_fr.hxcK.trans hx.1.le, (hx.2.trans (cutPoint_mono hP1 (by linarith only [hCM_lt_Kcut, C.hM_pos]))).trans F_fr.hxhK⟩
        have h1 := (hcb_amp.strip x hx_fr).1.2; rw [← (hchi_re_eq .amp hx0).2] at h1; exact h1
      calc E x * f x * |χv x|
          ≤ (P ^ 2 * (P ^ (-(C.M / 2)) + Np₀.eval a * P⁻¹ * (2 * K_cut * a) ^ Np₀.deg)) * (2 * K_cut * a) * (T_cc / P) :=
            mul_le_mul (mul_le_mul hE_wing hf_wing (hf_bd x hx0).1 (by positivity)) hcv (abs_nonneg _) (by positivity)
        _ = C_wL := by dsimp only [C_wL]; ring
    · -- `(2 K_cut a / P) * C_wL ≤ 1 / 48`
      have hbr : P ^ (-(C.M / 2)) + Np₀.eval a * P⁻¹ * (2 * K_cut * a) ^ Np₀.deg ≤
          2 * C_Np_sum * (4 * K_cut) ^ Np₀.deg * (a ^ (2 * Np₀.deg) * Real.exp (-(c_decay * a))) := by
        have h1 : P ^ (-(C.M / 2)) ≤ Real.exp (-(c_decay * a)) := by
          refine (hP_rpow_exp (by have := C.hM_pos; positivity)).trans (Real.exp_le_exp.mpr ?_)
          have hcm : c_decay ≤ C.M / 4 := by nlinarith only [hcdec_st, hcst_half, C.hM_pos]
          nlinarith only [hcm, ha0]
        have h2 : Np₀.eval a * P⁻¹ * (2 * K_cut * a) ^ Np₀.deg ≤
            C_Np_sum * (4 * K_cut) ^ Np₀.deg * (a ^ (2 * Np₀.deg) * Real.exp (-(c_decay * a))) := by
          have hPinv : P⁻¹ ≤ Real.exp (-(c_decay * a)) := by
            rw [Real.exp_neg]
            exact (inv_anti₀ (Real.exp_pos _) hexpP).trans
              (inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr (by nlinarith only [hcdec_18, ha0])))
          calc Np₀.eval a * P⁻¹ * (2 * K_cut * a) ^ Np₀.deg
              ≤ (C_Np_sum * (2 * a) ^ Np₀.deg) * Real.exp (-(c_decay * a)) * (2 * K_cut * a) ^ Np₀.deg :=
                mul_le_mul (mul_le_mul hNp_le hPinv (inv_nonneg.mpr hP0.le) (by positivity)) le_rfl (by positivity) (by positivity)
            _ = C_Np_sum * (4 * K_cut) ^ Np₀.deg * (a ^ (2 * Np₀.deg) * Real.exp (-(c_decay * a))) := by
                have h42 : (4 : ℝ) ^ Np₀.deg = (2 : ℝ) ^ Np₀.deg * (2 : ℝ) ^ Np₀.deg := by rw [← mul_pow]; norm_num
                rw [mul_pow, mul_pow, mul_pow, mul_pow, h42,
                  show a ^ (2 * Np₀.deg) = a ^ Np₀.deg * a ^ Np₀.deg by rw [two_mul, pow_add]]; ring
        have h1' : Real.exp (-(c_decay * a)) ≤
            C_Np_sum * (4 * K_cut) ^ Np₀.deg * (a ^ (2 * Np₀.deg) * Real.exp (-(c_decay * a))) := by
          have hprod : 1 ≤ C_Np_sum * (4 * K_cut) ^ Np₀.deg * a ^ (2 * Np₀.deg) :=
            one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCNp1 (one_le_pow₀ (by linarith only [hKcut_ge]))) (one_le_pow₀ ha1)
          calc Real.exp (-(c_decay * a)) = 1 * Real.exp (-(c_decay * a)) := (one_mul _).symm
            _ ≤ (C_Np_sum * (4 * K_cut) ^ Np₀.deg * a ^ (2 * Np₀.deg)) * Real.exp (-(c_decay * a)) :=
                mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
            _ = _ := by ring
        linarith only [h1, h1', h2]
      have hC_le : 8 * K_cut ^ 2 * C_cc * C_Np_sum * (4 * K_cut) ^ Np₀.deg ≤ K_big := by
        have hK2 : K_cut ^ 2 * (4 * K_cut) ^ Np₀.deg ≤ B := by
          have h1 : K_cut ^ 2 * (4 * K_cut) ^ Np₀.deg ≤ (4 * K_cut) ^ (Np₀.deg + 2) := by
            rw [pow_add, mul_comm]; exact mul_le_mul_of_nonneg_left (by nlinarith only [hKcut_ge]) (by positivity)
          exact h1.trans (((pow_le_pow_left₀ (by positivity) (by linarith only [hKcut_ge]) _).trans
            (pow_le_pow_right₀ (by linarith only [hKcut_ge]) (by omega))).trans hB_le.2.2.2.2.2.2.2.2.1)
        have := mul_four_le_Kbig hKbig_eq (by positivity : 0 ≤ B) (c := 8) (by norm_num) (by positivity) hK2
          (by linarith only [hCcc1]) hB_le.2.2.2.2.1 (by positivity) hB_le.2.2.2.2.2.2.1 zero_le_one hB1
        linarith only [this, show 8 * K_cut ^ 2 * C_cc * C_Np_sum * (4 * K_cut) ^ Np₀.deg =
          8 * (K_cut ^ 2 * (4 * K_cut) ^ Np₀.deg) * C_cc * C_Np_sum * 1 by ring]
      have hdec := hpow_exp_le (n_cc + 2 * Np₀.deg + 2) c_decay (by rw [hEtail_eq]; omega) le_rfl
      calc (2 * K_cut * a / P) * C_wL
          ≤ (2 * K_cut * a / P) * ((2 * K_cut * a) * P ^ 2 *
              (2 * C_Np_sum * (4 * K_cut) ^ Np₀.deg * (a ^ (2 * Np₀.deg) * Real.exp (-(c_decay * a)))) * (T_cc / P)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbr (by positivity)) (by positivity)) (by positivity)
        _ = (8 * K_cut ^ 2 * C_cc * C_Np_sum * (4 * K_cut) ^ Np₀.deg) *
              (a ^ (n_cc + 2 * Np₀.deg + 2) * Real.exp (-(c_decay * a))) := by
            dsimp only [T_cc]; field_simp [hP0.ne']; rw [pow_add, pow_add]; ring
        _ ≤ K_big * ((ν⁻¹ - 1) / (10 ^ 6 * K_big)) := mul_le_mul hC_le hdec (by positivity) hKbig0.le
        _ = (ν⁻¹ - 1) / 10 ^ 6 := by field_simp [hKbig0.ne']
        _ ≤ 1 / 48 := by linarith only [hν_inv_le2]
    · -- Right wing pointwise `≤ C_wR`
      intro x hx
      have hxc_xp : xc ≤ cutPoint C.M P := cutPoint_mono hP1 (by linarith only [hCM_lt_Kcut, C.hM_pos])
      have hx0 : 0 ≤ x := by linarith only [hxc_ge_half, hxc_xp, hx.1]
      have hηh_le : ηh₀ ≤ C.M * Real.log P := by
        have h1 : 4 * |ηh₀| + 100 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans haA
        have h2 := le_abs_self ηh₀
        have hcm : a ≤ C.M * Real.log P := by nlinarith only [hCM_gt148, hlogP_ge_a2, ha0]
        linarith only [h1, h2, hcm, abs_nonneg ηh₀]
      have hη_lo : C.M * Real.log P ≤ etaCoord P x := by
        have h1 := hx.1.le; unfold cutPoint at h1; unfold etaCoord
        linarith only [(div_le_iff₀ hP0).mp (by linarith only [h1] : (C.M * Real.log P - innerC0) / P ≤ x - 1)]
      have hf_r : f x ≤ Cf₀ * Real.exp (cf₀ * |ηh₀|) * P ^ (-(cf₀ * C.M)) := by
        have h1 := (hH3.1 x hx0 (hηh_le.trans hη_lo) (hx.2.trans hxh_le_two)).2
        have h2 : -(cf₀ * (etaCoord P x - ηh₀)) ≤ cf₀ * |ηh₀| - cf₀ * C.M * Real.log P := by
          have h4 : C.M * Real.log P - |ηh₀| ≤ etaCoord P x - ηh₀ := by linarith only [hη_lo, le_abs_self ηh₀]
          nlinarith only [h4, hcf₀]
        have h3 : Real.exp (cf₀ * |ηh₀| - cf₀ * C.M * Real.log P) =
            Real.exp (cf₀ * |ηh₀|) * P ^ (-(cf₀ * C.M)) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos hP0]; congr 2; ring
        exact h1.trans (by rw [mul_assoc, ← h3]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hCf₀.le)
      have hcv : |χv x| ≤ T_cc / P := by
        have hx_fr : x ∈ Icc xc_fr xh_fr := ⟨F_fr.hxcK.trans (hxc_xp.trans hx.1.le), hx.2.trans F_fr.hxhK⟩
        have h1 := (hcb_amp.strip x hx_fr).1.2; rw [← (hchi_re_eq .amp hx0).2] at h1; exact h1
      exact mul_le_mul (mul_le_mul (hE_mid x ⟨hxc_xp.trans hx.1.le, hx.2⟩) hf_r (hf_bd x hx0).1 (sq_nonneg P))
        hcv (abs_nonneg _) (by positivity)
    · -- `(2 K_cut a / P) * C_wR ≤ 1 / 48`
      have hP_dec : P ^ (-(cf₀ * C.M)) ≤ Real.exp (-(c_decay * a)) := by
        refine (hP_rpow_exp (by have := C.hM_pos; positivity)).trans (Real.exp_le_exp.mpr ?_)
        have hcm : c_decay ≤ cf₀ * C.M / 2 := by nlinarith only [hcdec_st, hcst_cf, C.hM_pos]
        nlinarith only [hcm, ha0]
      have hC_le : 2 * K_cut * Cf₀ * C_cc * Real.exp (cf₀ * |ηh₀|) ≤ K_big := by
        have h1 : Real.exp (cf₀ * |ηh₀|) ≤ B :=
          (Real.exp_le_exp.mpr (by linarith only [])).trans hB_le.2.2.2.2.2.2.2.2.2
        have := mul_four_le_Kbig hKbig_eq (by positivity : 0 ≤ B) (c := 2) (by norm_num) hKcut0.le (by linarith only [hKcut_B, hKcut0])
          hCf₀.le hB_le.2.2.2.2.2.1 (by linarith only [hCcc1]) hB_le.2.2.2.2.1 (Real.exp_pos _).le h1
        exact this
      have hdec := hpow_exp_le (n_cc + 1) c_decay (by rw [hEtail_eq]; omega) le_rfl
      calc (2 * K_cut * a / P) * C_wR
          ≤ (2 * K_cut * a / P) * (P ^ 2 * (Cf₀ * Real.exp (cf₀ * |ηh₀|) * Real.exp (-(c_decay * a))) * (T_cc / P)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hP_dec (by positivity)) (sq_nonneg P)) (by positivity)) (by positivity)
        _ = (2 * K_cut * Cf₀ * C_cc * Real.exp (cf₀ * |ηh₀|)) * (a ^ (n_cc + 1) * Real.exp (-(c_decay * a))) := by
            dsimp only [T_cc]; field_simp [hP0.ne']; rw [pow_succ]; ring
        _ ≤ K_big * ((ν⁻¹ - 1) / (10 ^ 6 * K_big)) := mul_le_mul hC_le hdec (by positivity) hKbig0.le
        _ = (ν⁻¹ - 1) / 10 ^ 6 := by field_simp [hKbig0.ne']
        _ ≤ 1 / 48 := by linarith only [hν_inv_le2]
  -- (6) Conclude `1 / 2 ≤ P * y0FnNorm a P C.M E χu χv`
  have hY0_lo : 1 / 2 ≤ P * y0FnNorm a P C.M E χu χv := by
    have hgw_pos : 0 < gwNu a ν 1 := by unfold gwNu; exact Real.exp_pos _
    have hineq : (ν⁻¹ - 1) / 16 * a * gwNu a ν 1 ≤
        (24 * √(K_cut * a) + 72) * gwNu a ν 1 * (P * y0FnNorm a P C.M E χu χv) + gwNu a ν 1 := by
      rw [hIBP] at hLHS_hi; exact hRHS_lo.trans hLHS_hi
    have hdiv : (ν⁻¹ - 1) / 16 * a - 1 ≤ (24 * √(K_cut * a) + 72) * (P * y0FnNorm a P C.M E χu χv) := by
      have h1 : ((ν⁻¹ - 1) / 16 * a - 1) * gwNu a ν 1 ≤
          ((24 * √(K_cut * a) + 72) * (P * y0FnNorm a P C.M E χu χv)) * gwNu a ν 1 := by linarith only [hineq]
      exact le_of_mul_le_mul_right h1 hgw_pos
    have ha_ge_100 : 100 / (ν⁻¹ - 1) ≤ a := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans haA
    have ha_sub : (ν⁻¹ - 1) / 32 * a ≤ (ν⁻¹ - 1) / 16 * a - 1 := by
      have h1 : 100 ≤ a * (ν⁻¹ - 1) := (div_le_iff₀ (by linarith only [hν_inv_gt1])).mp ha_ge_100
      linarith only [h1]
    have hsq_ge := hA_sq a (((le_max_right _ _).trans (le_max_left _ _)).trans haA)
    have hden_pos : 0 < 24 * √(K_cut * a) + 72 := by positivity
    have h2 : (1 / 2) * (24 * √(K_cut * a) + 72) ≤ (ν⁻¹ - 1) / 32 * a := by
      have h3 := (le_div_iff₀ hden_pos).mp hsq_ge
      have h4 := mul_le_mul_of_nonneg_left h3 (by linarith only [hν_inv_gt1] : 0 ≤ (ν⁻¹ - 1) / 32)
      have h5 : (ν⁻¹ - 1) / 32 * (32 / (ν⁻¹ - 1) * (24 * √(K_cut * a) + 72)) = 24 * √(K_cut * a) + 72 := by
        field_simp [(show ν⁻¹ - 1 ≠ 0 by linarith only [hν_inv_gt1])]
      linarith only [h4, h5, hden_pos]
    have h4 : (24 * √(K_cut * a) + 72) * (1 / 2) ≤ (24 * √(K_cut * a) + 72) * (P * y0FnNorm a P C.M E χu χv) := by
      linarith only [h2.trans (ha_sub.trans hdiv)]
    exact le_of_mul_le_mul_left h4 hden_pos
  exact ⟨hY0_lo, hCent_reg⟩

end ThermoBlowup.Dyn.Final.S
