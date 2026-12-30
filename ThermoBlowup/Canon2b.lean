/-
Copyright (c) 2026. All rights reserved.

# Track R (Item 0, Part 2): Canonical Static Pinned Central Gain (`centralpinv4:theorem`)

Completes Track R Item 0 by establishing Theorem `centralpinv4:theorem` (`paper.txt` lines
17357–17528) directly for the named canonical objects `Canon.Fa`, `Canon.pin`, `Canon.phiS`,
`Canon.phiA`, `Canon.prof`, `Canon.Pb`, `Canon.Ps`, with existential binders restricted to
constants ONLY (`C_pin`, `β_min`).
-/
import ThermoBlowup.Canon2
import ThermoBlowup.CentralSp8

open Real MeasureTheory Set Filter Topology Metric
open ThermoBlowup.CentralSp ThermoBlowup.Wave2
open scoped Real ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Canon

section PinHelpersCanon

private lemma fundY1'_cold_bound_canon {Z : ℝ} (hZ : 0 ≤ Z) :
    fundY1' (-Z) ≤ (6 + |innerC0|) * exp (-innerC0) * (1 + Z) * exp (-Z) := by
  unfold fundY1'
  have hnZ : -Z ≤ 0 := by linarith only [hZ]
  have h1 := two_add_innerTheta_le hnZ
  have h2 := exp_neg_innerTheta_le hnZ
  rw [abs_neg, abs_of_nonneg hZ] at h1
  have hθ : innerTheta (-Z) ≤ (6 + |innerC0|) * (1 + Z) := by
    have : 0 ≤ (5 + |innerC0|) * Z := by positivity
    linarith only [h1, this]
  have h3 : innerTheta (-Z) * exp (-innerTheta (-Z)) ≤
      (6 + |innerC0|) * (1 + Z) * (exp (-innerC0) * exp (-Z)) :=
    mul_le_mul hθ h2 (exp_pos _).le (by positivity)
  have h4 : 0 ≤ (6 + |innerC0|) * exp (-innerC0) * (1 + Z) * exp (-Z) := by positivity
  linarith only [h3, h4]

private lemma ouW_eq_gw_canon (a x : ℝ) : ouW a x = gw a x := by
  unfold ouW gw; congr 1; ring

set_option maxHeartbeats 1600000 in
/-- Per-column assembly step for `centralpinv4_theorem_canon`, calling the public strip/pin
theorems of `CentralSp8.lean`. -/
private lemma pin_family_col_step_canon
    {a T ν Ps P_b Cq M K_h Z N_col N_mode C_h C_lam_c C_nat C_strip C_Fa C_hc C_pin_ω C_Z
      C_δb C_δFa C_Bd C_BF C_εtot C_Bu C_χ0 C_pin C_big lam : ℝ}
    {Pr : CoupledProfile} {f f' w' ω : ℝ → ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (ha1 : 1 ≤ T) (haT : a ≤ T)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hDir : DirectHyp a ν Pr.μ Ps innerC0 Cq Pr.E Pr.F f f')
    (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hμ0 : 0 < Pr.μ) (hμ1 : Pr.μ ≤ 1) (hCq0 : 0 ≤ Cq)
    (hPb_big : 160801 ≤ P_b) (hPb_le_2Ps : P_b ≤ 2 * Ps) (hPs_le_2Pb : Ps ≤ 2 * P_b)
    (hKh_3000 : 3000 ≤ K_h) (hZ_eq : Z = K_h * log P_b + 5) (hlogPb10 : 10 ≤ log P_b)
    (hlogPb_le_T : log P_b ≤ T) (hZ_le_CZ : Z + 6 ≤ C_Z * T) (hZM : M * log P_b ≤ Z)
    (hZP : Z + 3 ≤ P_b / 2) (hZa_P : a * (Z + 2) ≤ P_b)
    (hZV : (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Z / √2)) ≤ 1 / 4)
    (hPs_Pb_sm : |Ps - P_b| * (K_h * log P_b + 10) ≤ P_b / 4)
    (hP_Cq96 : 6 * Cq * Ps ^ (-(96 : ℝ)) ≤ 1)
    (hP_Big : C_big * T ^ 45 ≤ Ps)
    (hP_Kh_exp : (6 + |innerC0|) * exp (-innerC0) * (1 + (K_h * T + 10)) *
      exp (-(K_h * log Ps)) * T ^ 22 ≤ 1 / Ps)
    (hNcol0 : 0 < N_col) (hNmode0 : 0 ≤ N_mode) (hCh0 : 0 ≤ C_h) (hClamc0 : 0 ≤ C_lam_c)
    (hCnat0 : 0 ≤ C_nat) (hCstrip0 : 0 ≤ C_strip) (hCFa0 : 0 ≤ C_Fa) (hChc0 : 0 ≤ C_hc)
    (hCpin0 : 0 ≤ C_pin_ω) (hCZ_eq : C_Z = K_h + 12) (hCδb0 : 0 ≤ C_δb) (hCδFa0 : 0 ≤ C_δFa)
    (hCBd_eq : C_Bd = 2 * C_Z * ((14400 * 10 ^ 5 * C_nat + 120 * (4 * C_lam_c + 2) * N_col) +
      48 * C_Z * C_strip)) (hCBd0 : 0 ≤ C_Bd)
    (hCBF_eq : C_BF = 20 * C_strip + 4 * C_Z * C_Bd + 2 * C_Z * C_δb * C_strip) (hCBF0 : 0 ≤ C_BF)
    (hCεtot_eq : C_εtot = C_BF + 2 * (32 * C_h + 14400 * 10 ^ 5 * C_nat + 2 * C_strip + 2 * C_Z * C_BF))
    (hCεtot0 : 0 ≤ C_εtot)
    (hCBu_eq : C_Bu = 4 * C_Z * (14400 * 10 ^ 5 * C_nat + 2 * C_strip + C_Z * C_εtot) +
      32 * exp 1 * (8 * C_h) + 64 * exp 1 * C_εtot) (hCBu0 : 0 ≤ C_Bu)
    (hCχ0_eq : C_χ0 = 2 * C_Bu + C_Bd + 2 * C_strip * C_δFa) (hCχ0_0 : 0 ≤ C_χ0)
    (hCpin_eq : C_pin = max (2 * C_strip + C_pin_ω * C_χ0)
      ((1 + C_pin_ω * C_Fa + C_pin_ω * C_hc) * C_χ0 +
        2 * √Cq * (N_col + 2 * C_strip * C_Fa) +
        120 * C_Z * C_χ0 + (84 * C_h + 8 * C_strip)))
    (hCbig_eq : C_big = 20 * (14400 * 10 ^ 5 * C_nat + 120 * (4 * C_lam_c + 2) * N_col) +
      2 * C_δb + 10 ^ 5)
    (hCstrip_eq : C_strip = 2 * N_mode + 7 * C_h + 4)
    (hδb1 : C_δb * T ^ 7 / P_b ≤ 1)
    (hprof_b : ∀ η ∈ Icc (-Z) Z,
      |Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2) - innerQ η| +
        |f (xof P_b innerC0 η) - innerTheta η| ≤ C_δb * T ^ 7 / P_b)
    (hEx_hot : ∀ x ≥ xof P_b innerC0 Z, 0 ≤ x ∧ Pr.E x * (1 + x) ≤ 48 * Ps ^ 2)
    (hFa_dom : R10.pairFormDomain ha (R10.refCol a f' w'))
    (hFa_rep : ∀ x ≥ 0, ouRep ha (R10.refCol a f' w').1 x = ((-(x * f' x) : ℝ) : ℂ) ∧
      ouRep ha (R10.refCol a f' w').2 x = ((-(x * w' x) - 2 : ℝ) : ℂ))
    (hFa_X : ‖(R10.refCol a f' w').1‖ ≤ C_Fa * P_b)
    (hFa_strip : ∀ x ∈ R10.obsStrip P_b M,
      ‖ouRep ha (R10.refCol a f' w').1 x‖ ≤ C_Fa * P_b ∧
      ‖ouRep ha (R10.refCol a f' w').2 x‖ ≤ C_Fa * P_b)
    (hFa_se : a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (R10.refCol a f' w').1‖ ≤ C_hc * P_b)
    (hFa_approx : ∀ η ∈ Icc (-Z) Z,
      |(-(xof P_b innerC0 η * f' (xof P_b innerC0 η))) / P_b - (-fundY1 η)| ≤ C_δFa * T ^ 8 / P_b ∧
      |(-(xof P_b innerC0 η * w' (xof P_b innerC0 η)) - 2) / P_b - fundY1 η| ≤ C_δFa * T ^ 8 / P_b)
    (hFa_hot : ∀ x ≥ xof P_b innerC0 Z, Pr.E x * (x * f' x) ^ 2 ≤ 1)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hpin_pos : ∀ x, |innerC0 + P_b * (x - 1)| ≤ 1 → 0 < x)
    (hpin_mem : ∀ x, |innerC0 + P_b * (x - 1)| ≤ 1 → x ∈ R10.obsStrip P_b M)
    (hpin_C : |R10.pinNormDenom ω P_b w'|⁻¹ * |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|) ≤ C_pin_ω)
    (hpin_Fa : R10.pinX ha ω P_b w' (R10.refCol a f' w') = 1)
    (φ : (ouDomain ha).prod (ouDomain ha))
    (heig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
      (Pr.Rm (ν := ν) (by linarith)) φ = (lam : ℂ) • (φ : H2 a))
    (hstar : star (φ : H2 a) = φ)
    (hφn : ‖(φ : H2 a)‖ ≤ N_col * T ^ 2)
    (hlam1 : |lam| ≤ 1) (hlamP : |lam| ≤ (C_lam_c * T ^ 4) / Ps)
    (hmodes : ∀ η, |η| ≤ K_h * log Ps →
      ‖ouRep ha (φ : H2 a).1 (xof Ps innerC0 η)‖ +
      ‖ouRep ha (φ : H2 a).2 (xof Ps innerC0 η)‖ +
      ‖ouRepD ha (φ : H2 a).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
      ‖ouRepD ha (φ : H2 a).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤
        N_mode * T ^ 22)
    (hpt : ∀ x ≥ xof Ps innerC0 (K_h * log Ps),
      ‖ouRep ha (φ : H2 a).2 x‖ ≤ C_h * T ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
      ‖ouRep ha (φ : H2 a).1 x‖ ≤
        C_h * T ^ 22 * Ps ^ (-(4 : ℝ)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖ouRepD ha (φ : H2 a).1 x‖ ≤
        C_h * T ^ 22 * Ps ^ (-(4 : ℝ)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖ouRep ha (φ : H2 a).1 x‖ + ‖ouRepD ha (φ : H2 a).1 x‖ ≤
        2 * C_h * T ^ 22 * Ps ^ (-(4 : ℝ)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖ouRepD ha (φ : H2 a).2 x‖ ≤
        C_h * T ^ 22 * (|lam| + Ps ^ (-(4 : ℝ))) * (1 + x) ^ (-(1 / 2 : ℝ)))
    (hnat : ∀ x ∈ Icc (0 : ℝ) (stripX Ps (-(100 * log Ps))),
      gw (a / ν) x * ‖ouRepD ha (φ : H2 a).1 x‖ ≤ (C_nat * T ^ 35) * Pr.μ) :
    let Fa := R10.refCol a f' w'
    R10.pinX ha ω P_b w' (R10.pinProj ha ω P_b w' Fa φ.1) = 0 ∧
    ‖R10.pinX ha ω P_b w' φ.1‖ ≤ C_pin * T ^ 50 / P_b ∧
    R10.y0Norm ha Pr P_b M (R10.pinProj ha ω P_b w' Fa φ.1) ≤ C_pin * T ^ 50 / P_b := by
  have hT0 : 0 < T := by linarith only [ha1]
  have hPb0 : 0 < P_b := by linarith only [hPb_big]
  have hPb1 : 1 ≤ P_b := by linarith only [hPb_big]
  have hP_big : 160801 ≤ Ps := P_large hDir.ha hDir.hPa.1
  have hPs0 : 0 < Ps := by linarith only [hP_big]
  have hP1 : 1 ≤ Ps := by linarith only [hP_big]
  have hCZ0 : 0 ≤ C_Z := by linarith only [hCZ_eq, hKh_3000]
  have hZ100 : 100 ≤ Z := by rw [hZ_eq]; nlinarith only [hKh_3000, hlogPb10]
  have hZ0 : 0 ≤ Z := by linarith only [hZ100]
  have hδb0 : 0 ≤ C_δb * T ^ 7 / P_b := by positivity
  have hδFa0 : 0 ≤ C_δFa * T ^ 8 / P_b := by positivity
  have hbuf_sm : 10 * (14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) +
      120 * (4 * (C_lam_c * T ^ 4) + 2) * (N_col * T ^ 2)) ≤ Ps := by
    have ht1 : 14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) ≤ 14400 * 10 ^ 5 * C_nat * T ^ 45 := by
      have hp : a ^ 6 * T ^ 35 ≤ T ^ 45 := by
        calc a ^ 6 * T ^ 35 ≤ T ^ 6 * T ^ 35 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le haT 6) (by positivity)
          _ = T ^ 41 := by rw [← pow_add]
          _ ≤ T ^ 45 := pow_le_pow_right₀ ha1 (by norm_num)
      have he : 14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) = 14400 * 10 ^ 5 * C_nat * (a ^ 6 * T ^ 35) := by ring
      rw [he]; exact mul_le_mul_of_nonneg_left hp (by positivity)
    have ht2 : 120 * (4 * (C_lam_c * T ^ 4) + 2) * (N_col * T ^ 2) ≤
        120 * (4 * C_lam_c + 2) * N_col * T ^ 45 := by
      have h4 : 4 * (C_lam_c * T ^ 4) + 2 ≤ (4 * C_lam_c + 2) * T ^ 4 := by
        have := one_le_pow₀ ha1 (n := 4); nlinarith only [this, hClamc0]
      have hp6 : T ^ 4 * T ^ 2 ≤ T ^ 45 := by rw [← pow_add]; exact pow_le_pow_right₀ ha1 (by norm_num)
      calc 120 * (4 * (C_lam_c * T ^ 4) + 2) * (N_col * T ^ 2)
          ≤ 120 * ((4 * C_lam_c + 2) * T ^ 4) * (N_col * T ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) (by positivity)
        _ = 120 * (4 * C_lam_c + 2) * N_col * (T ^ 4 * T ^ 2) := by ring
        _ ≤ 120 * (4 * C_lam_c + 2) * N_col * T ^ 45 := mul_le_mul_of_nonneg_left hp6 (by positivity)
    have hCbig_lo : 10 * (14400 * 10 ^ 5 * C_nat + 120 * (4 * C_lam_c + 2) * N_col) ≤ C_big := by
      rw [hCbig_eq]
      have hnn : 0 ≤ 14400 * 10 ^ 5 * C_nat + 120 * (4 * C_lam_c + 2) * N_col := by positivity
      linarith only [hnn, hCδb0]
    calc 10 * (14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) +
          120 * (4 * (C_lam_c * T ^ 4) + 2) * (N_col * T ^ 2))
        ≤ 10 * (14400 * 10 ^ 5 * C_nat + 120 * (4 * C_lam_c + 2) * N_col) * T ^ 45 := by
          have := mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by norm_num : (0 : ℝ) ≤ 10)
          exact this.trans_eq (by ring)
      _ ≤ C_big * T ^ 45 := mul_le_mul_of_nonneg_right hCbig_lo (by positivity)
      _ ≤ Ps := hP_Big
  obtain ⟨hx_hot_le, hx_cold_le, hstrip_raw⟩ := centralpin_strip_extend_at ha ha800 hν1 hν2
    hDir rfl hPEc hPFc hCq0 hPb_big (by linarith only [hKh_3000])
    (by positivity : 0 < N_col * T ^ 2) (by positivity) (by positivity) (by positivity) (by positivity)
    hlam1 hlamP hP_Cq96 hPs_Pb_sm (by rw [hZ_eq] at hZP; linarith only [hZP]) hbuf_sm
    φ heig hstar hφn hmodes (fun x hx => let h := hpt x hx; ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.2⟩) hnat
  rw [← hZ_eq] at hx_hot_le hx_cold_le hstrip_raw
  set N_strip : ℝ := C_strip * T ^ 22
  have hstrip_bd : ∀ η ∈ Icc (-Z) Z,
      ‖ouRep ha (φ : H2 a).1 (xof P_b innerC0 η)‖ +
      ‖ouRep ha (φ : H2 a).2 (xof P_b innerC0 η)‖ +
      ‖ouRepD ha (φ : H2 a).1 (xof P_b innerC0 η) / (Ps : ℂ)‖ +
      ‖ouRepD ha (φ : H2 a).2 (xof P_b innerC0 η) / (Ps : ℂ)‖ ≤
        N_strip := fun η hη => (hstrip_raw η hη).trans (by
    have h1_22 : (1 : ℝ) ≤ T ^ 22 := one_le_pow₀ ha1
    simp only [N_strip]; rw [hCstrip_eq]; nlinarith only [h1_22, hNmode0, hCh0])
  set B_d : ℝ := C_Bd * T ^ 42 / P_b
  set B_F : ℝ := C_BF * T ^ 43 / P_b
  set B_u : ℝ := C_Bu * T ^ 46 / P_b
  set B_χ0 : ℝ := C_χ0 * T ^ 46 / P_b
  have hZ_le_CZT : Z ≤ C_Z * T := by linarith only [hZ_le_CZ]
  have hBd_le : 2 * Z * ((14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) / P_b +
      120 * (4 * (C_lam_c * T ^ 4) + 2) * (N_col * T ^ 2) / P_b) +
      2 * Z * (24 * a * N_strip / P_b)) ≤ B_d := by
    have hp1 : a ^ 6 * T ^ 35 ≤ T ^ 41 := by
      calc a ^ 6 * T ^ 35 ≤ T ^ 6 * T ^ 35 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le haT 6) (by positivity)
        _ = T ^ 41 := by rw [← pow_add]
    have ht1 : 14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) / P_b ≤ 14400 * 10 ^ 5 * C_nat * T ^ 41 / P_b := by
      rw [show 14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) = 14400 * 10 ^ 5 * C_nat * (a ^ 6 * T ^ 35) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 (by positivity)) hPb0.le
    have ht2 : 120 * (4 * (C_lam_c * T ^ 4) + 2) * (N_col * T ^ 2) / P_b ≤
        120 * (4 * C_lam_c + 2) * N_col * T ^ 41 / P_b := by
      have h4 : 4 * (C_lam_c * T ^ 4) + 2 ≤ (4 * C_lam_c + 2) * T ^ 4 := by
        have := one_le_pow₀ ha1 (n := 4); nlinarith only [this, hClamc0]
      have hp6 : T ^ 4 * T ^ 2 ≤ T ^ 41 := by rw [← pow_add]; exact pow_le_pow_right₀ ha1 (by norm_num)
      refine div_le_div_of_nonneg_right ?_ hPb0.le
      calc 120 * (4 * (C_lam_c * T ^ 4) + 2) * (N_col * T ^ 2)
          ≤ 120 * ((4 * C_lam_c + 2) * T ^ 4) * (N_col * T ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) (by positivity)
        _ = 120 * (4 * C_lam_c + 2) * N_col * (T ^ 4 * T ^ 2) := by ring
        _ ≤ 120 * (4 * C_lam_c + 2) * N_col * T ^ 41 := mul_le_mul_of_nonneg_left hp6 (by positivity)
    have ht3 : 2 * Z * (24 * a * N_strip / P_b) ≤ 48 * C_Z * C_strip * T ^ 41 / P_b := by
      have hp24 : T * (T * T ^ 22) ≤ T ^ 41 := by
        have he : T * (T * T ^ 22) = T ^ 24 := by ring
        rw [he]; exact pow_le_pow_right₀ ha1 (by norm_num)
      calc 2 * Z * (24 * a * (C_strip * T ^ 22) / P_b)
          ≤ 2 * (C_Z * T) * (24 * T * (C_strip * T ^ 22) / P_b) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hZ_le_CZT two_pos.le)
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haT (by norm_num)) (by positivity)) hPb0.le)
              (by positivity) (by positivity)
        _ = 48 * C_Z * C_strip * (T * (T * T ^ 22)) / P_b := by ring
        _ ≤ 48 * C_Z * C_strip * T ^ 41 / P_b :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp24 (by positivity)) hPb0.le
    have hinner := add_le_add (add_le_add ht1 ht2) ht3
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hZ_le_CZT two_pos.le) hinner (by positivity) (by positivity)
    refine hmul.trans_eq ?_
    simp only [B_d]; rw [hCBd_eq]
    have hT42 : T * T ^ 41 = T ^ 42 := by rw [← pow_succ']
    generalize T ^ 41 = U at hT42 ⊢
    have he : 2 * (C_Z * T) *
        (14400 * 10 ^ 5 * C_nat * U / P_b + 120 * (4 * C_lam_c + 2) * N_col * U / P_b +
          48 * C_Z * C_strip * U / P_b) =
        2 * C_Z * (14400 * 10 ^ 5 * C_nat + 120 * (4 * C_lam_c + 2) * N_col +
          48 * C_Z * C_strip) * (T * U) / P_b := by ring
    rw [he, hT42]
  have hBF_le : (16 * a * N_strip + 4 * N_strip) / P_b + 4 * (Z + 3) * B_d +
      (2 * Z + 7) * (C_δb * T ^ 7 / P_b) * N_strip ≤ B_F := by
    have ht1 : (16 * a * N_strip + 4 * N_strip) / P_b ≤ 20 * C_strip * T ^ 43 / P_b := by
      have hp23 : T * T ^ 22 ≤ T ^ 43 := by rw [← pow_succ']; exact pow_le_pow_right₀ ha1 (by norm_num)
      have h16 : 16 * a * (C_strip * T ^ 22) + 4 * (C_strip * T ^ 22) ≤ 20 * C_strip * (T * T ^ 22) := by
        have : 4 * (C_strip * T ^ 22) ≤ 4 * T * (C_strip * T ^ 22) :=
          mul_le_mul_of_nonneg_right (by linarith only [ha1]) (by positivity)
        have h2 : 16 * a * (C_strip * T ^ 22) ≤ 16 * T * (C_strip * T ^ 22) :=
          mul_le_mul_of_nonneg_right (by linarith only [haT]) (by positivity)
        linarith only [this, h2, show 16 * T * (C_strip * T ^ 22) + 4 * T * (C_strip * T ^ 22) = 20 * C_strip * (T * T ^ 22) by ring]
      exact div_le_div_of_nonneg_right (h16.trans (mul_le_mul_of_nonneg_left hp23 (by positivity))) hPb0.le
    have ht2 : 4 * (Z + 3) * B_d ≤ 4 * C_Z * C_Bd * T ^ 43 / P_b := by
      have hT43 : T * T ^ 42 = T ^ 43 := by rw [← pow_succ']
      calc 4 * (Z + 3) * (C_Bd * T ^ 42 / P_b)
          ≤ 4 * (C_Z * T) * (C_Bd * T ^ 42 / P_b) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hZ_le_CZ]) (by norm_num)) (by positivity)
        _ = 4 * C_Z * C_Bd * (T * T ^ 42) / P_b := by generalize T ^ 42 = U; ring
        _ = 4 * C_Z * C_Bd * T ^ 43 / P_b := by rw [hT43]
    have ht3 : (2 * Z + 7) * (C_δb * T ^ 7 / P_b) * N_strip ≤ 2 * C_Z * C_δb * C_strip * T ^ 43 / P_b := by
      have h2Z : 2 * Z + 7 ≤ 2 * C_Z * T := by linarith only [hZ_le_CZ]
      have hp30 : T * T ^ 7 * T ^ 22 ≤ T ^ 43 := by
        have he : T * T ^ 7 * T ^ 22 = T ^ 30 := by ring
        rw [he]; exact pow_le_pow_right₀ ha1 (by norm_num)
      calc (2 * Z + 7) * (C_δb * T ^ 7 / P_b) * (C_strip * T ^ 22)
          ≤ (2 * C_Z * T) * (C_δb * T ^ 7 / P_b) * (C_strip * T ^ 22) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2Z (by positivity)) (by positivity)
        _ = 2 * C_Z * C_δb * C_strip * (T * T ^ 7 * T ^ 22) / P_b := by ring
        _ ≤ 2 * C_Z * C_δb * C_strip * T ^ 43 / P_b :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp30 (by positivity)) hPb0.le
    exact (add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by
      simp only [B_F]; rw [hCBF_eq]; generalize T ^ 43 = U; ring)
  have hfy_cold : fundY1' (-Z) * N_strip ≤ 2 * C_strip / P_b := by
    have h1 := fundY1'_cold_bound_canon hZ0
    have hlog_close : K_h * (log Ps - log P_b) ≤ 1 := by
      rcases le_total Ps P_b with hle | hge
      · have hlb : log Ps ≤ log P_b := Real.log_le_log hPs0 hle
        nlinarith only [hlb, hKh_3000]
      · have h1' := Real.log_le_sub_one_of_pos (div_pos hPs0 hPb0)
        rw [Real.log_div hPs0.ne' hPb0.ne'] at h1'
        have h2' : Ps / P_b - 1 = (Ps - P_b) / P_b := by field_simp [hPb0.ne']
        rw [h2'] at h1'
        have h3' : K_h * (Ps - P_b) ≤ P_b / 4 := by
          have hK : K_h ≤ K_h * log P_b + 10 := by nlinarith only [hKh_3000, hlogPb10]
          calc K_h * (Ps - P_b) ≤ (K_h * log P_b + 10) * |Ps - P_b| := by
                rw [abs_of_nonneg (sub_nonneg.mpr hge)]
                exact mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr hge)
            _ = |Ps - P_b| * (K_h * log P_b + 10) := mul_comm _ _
            _ ≤ P_b / 4 := hPs_Pb_sm
        calc K_h * (log Ps - log P_b) ≤ K_h * ((Ps - P_b) / P_b) :=
              mul_le_mul_of_nonneg_left h1' (by linarith only [hKh_3000])
          _ = K_h * (Ps - P_b) / P_b := by ring
          _ ≤ (P_b / 4) / P_b := div_le_div_of_nonneg_right h3' hPb0.le
          _ ≤ 1 := by rw [div_le_one hPb0]; linarith only [hPb0]
    have hexpZ : exp (-Z) ≤ exp (-(K_h * log Ps)) := by
      apply exp_le_exp.mpr
      rw [hZ_eq]
      have he : K_h * (log Ps - log P_b) = K_h * log Ps - K_h * log P_b := by ring
      linarith only [hlog_close, he]
    have h1Z : 1 + Z ≤ 1 + (K_h * T + 10) := by rw [hZ_eq]; nlinarith only [hKh_3000, hlogPb_le_T]
    have h2 : fundY1' (-Z) * T ^ 22 ≤ 1 / Ps := by
      calc fundY1' (-Z) * T ^ 22
          ≤ (6 + |innerC0|) * exp (-innerC0) * (1 + Z) * exp (-Z) * T ^ 22 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ (6 + |innerC0|) * exp (-innerC0) * (1 + (K_h * T + 10)) * exp (-(K_h * log Ps)) * T ^ 22 :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h1Z (by positivity)) hexpZ
              (exp_pos _).le (by positivity)) (by positivity)
        _ ≤ 1 / Ps := hP_Kh_exp
    have hPs_Pb : 1 / Ps ≤ 2 / P_b := by
      rw [div_le_div_iff₀ hPs0 hPb0]; linarith only [hPb_le_2Ps]
    calc fundY1' (-Z) * (C_strip * T ^ 22) = C_strip * (fundY1' (-Z) * T ^ 22) := by ring
      _ ≤ C_strip * (2 / P_b) := mul_le_mul_of_nonneg_left (h2.trans hPs_Pb) hCstrip0
      _ = 2 * C_strip / P_b := by ring
  have hPs4_Pb : Ps ^ (-(4 : ℝ)) ≤ 2 / P_b := by
    have h1 : Ps ^ (-(4 : ℝ)) ≤ Ps⁻¹ := by
      rw [← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le hP1 (by norm_num)
    have h2 : Ps⁻¹ ≤ 2 / P_b := by rw [inv_eq_one_div, div_le_div_iff₀ hPs0 hPb0]; linarith only [hPb_le_2Ps]
    exact h1.trans h2
  set N_h_end : ℝ := 2 * C_h * T ^ 22
  have hBu_le : 4 * Z * (14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) / P_b + fundY1' (-Z) * N_strip +
      Z * (B_F + 2 * (4 * (2 * N_h_end * Ps ^ (-(4 : ℝ))) +
        14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) / P_b + fundY1' (-Z) * N_strip + 2 * Z * B_F))) +
    32 * exp 1 * (2 * N_h_end * Ps ^ (-(4 : ℝ))) +
    64 * exp 1 * (B_F + 2 * (4 * (2 * N_h_end * Ps ^ (-(4 : ℝ))) +
      14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) / P_b + fundY1' (-Z) * N_strip + 2 * Z * B_F)) ≤ B_u := by
    have he_hot : 2 * N_h_end * Ps ^ (-(4 : ℝ)) ≤ 8 * C_h * T ^ 44 / P_b := by
      calc 2 * (2 * C_h * T ^ 22) * Ps ^ (-(4 : ℝ))
          ≤ 2 * (2 * C_h * T ^ 22) * (2 / P_b) := mul_le_mul_of_nonneg_left hPs4_Pb (by positivity)
        _ = 8 * C_h * T ^ 22 / P_b := by ring
        _ ≤ 8 * C_h * T ^ 44 / P_b :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num)) (by positivity)) hPb0.le
    have he_hot_46 : 2 * N_h_end * Ps ^ (-(4 : ℝ)) ≤ 8 * C_h * T ^ 46 / P_b :=
      he_hot.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num)) (by positivity)) hPb0.le)
    have he_end41 : 14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) / P_b ≤ 14400 * 10 ^ 5 * C_nat * T ^ 44 / P_b := by
      have hp : a ^ 6 * T ^ 35 ≤ T ^ 44 := by
        calc a ^ 6 * T ^ 35 ≤ T ^ 6 * T ^ 35 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le haT 6) (by positivity)
          _ = T ^ 41 := by rw [← pow_add]
          _ ≤ T ^ 44 := pow_le_pow_right₀ ha1 (by norm_num)
      rw [show 14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) = 14400 * 10 ^ 5 * C_nat * (a ^ 6 * T ^ 35) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hPb0.le
    have he_end45 : 14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) / P_b ≤ 14400 * 10 ^ 5 * C_nat * T ^ 45 / P_b :=
      he_end41.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num)) (by positivity)) hPb0.le)
    have hfy44 : fundY1' (-Z) * N_strip ≤ 2 * C_strip * T ^ 44 / P_b :=
      hfy_cold.trans (div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha1)) hPb0.le)
    have hfy45 : fundY1' (-Z) * N_strip ≤ 2 * C_strip * T ^ 45 / P_b :=
      hfy_cold.trans (div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha1)) hPb0.le)
    have hBF44 : B_F ≤ C_BF * T ^ 44 / P_b :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num)) hCBF0) hPb0.le
    have h2ZBF : 2 * Z * B_F ≤ 2 * C_Z * C_BF * T ^ 44 / P_b := by
      have hT44 : T * T ^ 43 = T ^ 44 := by rw [← pow_succ']
      calc 2 * Z * (C_BF * T ^ 43 / P_b)
          ≤ 2 * (C_Z * T) * (C_BF * T ^ 43 / P_b) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ_le_CZT two_pos.le) (by positivity)
        _ = 2 * C_Z * C_BF * (T * T ^ 43) / P_b := by generalize T ^ 43 = U; ring
        _ = 2 * C_Z * C_BF * T ^ 44 / P_b := by rw [hT44]
    set ε_tot_expr := B_F + 2 * (4 * (2 * N_h_end * Ps ^ (-(4 : ℝ))) +
      14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) / P_b + fundY1' (-Z) * N_strip + 2 * Z * B_F)
    have hε_tot : ε_tot_expr ≤ C_εtot * T ^ 44 / P_b := by
      have h4h : 4 * (2 * N_h_end * Ps ^ (-(4 : ℝ))) ≤ 32 * C_h * T ^ 44 / P_b :=
        (mul_le_mul_of_nonneg_left he_hot (by norm_num)).trans_eq (by generalize T ^ 44 = U; ring)
      have hin := add_le_add (add_le_add (add_le_add h4h he_end41) hfy44) h2ZBF
      exact (add_le_add hBF44 (mul_le_mul_of_nonneg_left hin two_pos.le)).trans_eq (by
        rw [hCεtot_eq]; generalize T ^ 44 = U; ring)
    have hε_tot_46 : ε_tot_expr ≤ C_εtot * T ^ 46 / P_b :=
      hε_tot.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num)) hCεtot0) hPb0.le)
    have hZ_εtot : Z * ε_tot_expr ≤ C_Z * C_εtot * T ^ 45 / P_b := by
      have hT45 : T * T ^ 44 = T ^ 45 := by rw [← pow_succ']
      calc Z * ε_tot_expr ≤ (C_Z * T) * (C_εtot * T ^ 44 / P_b) :=
            mul_le_mul hZ_le_CZT hε_tot (by
              simp only [ε_tot_expr]
              have hf'0 : 0 ≤ fundY1' (-Z) := fundY1'_nonneg (-Z)
              positivity) (by positivity)
        _ = C_Z * C_εtot * (T * T ^ 44) / P_b := by generalize T ^ 44 = U; ring
        _ = C_Z * C_εtot * T ^ 45 / P_b := by rw [hT45]
    have hterm1 : 4 * Z * (14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) / P_b +
        fundY1' (-Z) * N_strip + Z * ε_tot_expr) ≤
        4 * C_Z * (14400 * 10 ^ 5 * C_nat + 2 * C_strip + C_Z * C_εtot) * T ^ 46 / P_b := by
      have hT46 : T * T ^ 45 = T ^ 46 := by rw [← pow_succ']
      have hin := add_le_add (add_le_add he_end45 hfy45) hZ_εtot
      have hnn : 0 ≤ 14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) / P_b +
          fundY1' (-Z) * N_strip + Z * ε_tot_expr := by
        have hf'0 : 0 ≤ fundY1' (-Z) := fundY1'_nonneg (-Z)
        simp only [ε_tot_expr]; positivity
      calc 4 * Z * (14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) / P_b +
            fundY1' (-Z) * N_strip + Z * ε_tot_expr)
          ≤ 4 * (C_Z * T) * (14400 * 10 ^ 5 * C_nat * T ^ 45 / P_b +
            2 * C_strip * T ^ 45 / P_b + C_Z * C_εtot * T ^ 45 / P_b) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hZ_le_CZT (by norm_num)) hin hnn (by positivity)
        _ = 4 * C_Z * (14400 * 10 ^ 5 * C_nat + 2 * C_strip + C_Z * C_εtot) * (T * T ^ 45) / P_b := by
            generalize T ^ 45 = U; ring
        _ = 4 * C_Z * (14400 * 10 ^ 5 * C_nat + 2 * C_strip + C_Z * C_εtot) * T ^ 46 / P_b := by rw [hT46]
    have hterm2 : 32 * exp 1 * (2 * N_h_end * Ps ^ (-(4 : ℝ))) ≤
        32 * exp 1 * (8 * C_h) * T ^ 46 / P_b :=
      (mul_le_mul_of_nonneg_left he_hot_46 (by positivity)).trans_eq (by generalize T ^ 46 = U; ring)
    have hterm3 : 64 * exp 1 * ε_tot_expr ≤ 64 * exp 1 * C_εtot * T ^ 46 / P_b :=
      (mul_le_mul_of_nonneg_left hε_tot_46 (by positivity)).trans_eq (by generalize T ^ 46 = U; ring)
    exact (add_le_add (add_le_add hterm1 hterm2) hterm3).trans_eq (by
      simp only [B_u]; rw [hCBu_eq]; generalize T ^ 46 = U; ring)
  have hhot_end : ‖ouRep ha (φ : H2 a).1 (xof P_b innerC0 Z)‖ ≤ N_h_end * Ps ^ (-(4 : ℝ)) ∧
      ‖ouRepD ha (φ : H2 a).1 (xof P_b innerC0 Z)‖ ≤ N_h_end * Ps ^ (-(4 : ℝ)) := by
    obtain ⟨_, hu, hu', _, _⟩ := hpt (xof P_b innerC0 Z) hx_hot_le
    have hxp_le2 : xof P_b innerC0 Z ≤ 2 := by
      have hc0 := innerC0_bounds
      have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
      have he : xof P_b innerC0 Z - 1 = (Z - innerC0) / P_b := by unfold xof; ring
      have h1 : (Z - innerC0) / P_b ≤ 1 := by
        rw [div_le_one hPb0]; linarith only [hZP, (abs_le.mp hc2).1, hPb0]
      linarith only [he, h1]
    have hxp0 : 0 ≤ xof P_b innerC0 Z := (hEx_hot _ le_rfl).1
    have h1x2 : (1 + xof P_b innerC0 Z) ^ (1 / 2 : ℝ) ≤ 2 := by
      have h1 : (1 + xof P_b innerC0 Z) ^ (1 / 2 : ℝ) ≤ 4 ^ (1 / 2 : ℝ) :=
        rpow_le_rpow (by linarith only [hxp0]) (by linarith only [hxp_le2]) (by norm_num)
      have h2 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul zero_le_two]; norm_num
      linarith only [h1, h2]
    have h1xm : (1 + xof P_b innerC0 Z) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      have := rpow_le_rpow_of_exponent_le (by linarith only [hxp0] : (1 : ℝ) ≤ 1 + xof P_b innerC0 Z)
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      rwa [rpow_zero] at this
    constructor
    · exact hu.trans ((mul_le_mul_of_nonneg_left h1x2 (by positivity)).trans_eq (by simp only [N_h_end]; ring))
    · exact hu'.trans ((mul_le_of_le_one_right (by positivity) h1xm).trans (by
        simp only [N_h_end]
        have hnn : 0 ≤ C_h * T ^ 22 * Ps ^ (-(4 : ℝ)) := by positivity
        linarith only [hnn, show 2 * C_h * T ^ 22 * Ps ^ (-(4 : ℝ)) = 2 * (C_h * T ^ 22 * Ps ^ (-(4 : ℝ))) by ring]))
  have hxm0 : 0 ≤ xof P_b innerC0 (-Z) := by
    have hc0 := innerC0_bounds
    have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
    have he : xof P_b innerC0 (-Z) - 1 = (-Z - innerC0) / P_b := by unfold xof; ring
    have h1 : -(1 : ℝ) ≤ (-Z - innerC0) / P_b := by
      rw [le_div_iff₀ hPb0]; linarith only [hZP, (abs_le.mp hc2).2, hPb0]
    linarith only [he, h1]
  obtain ⟨τ, hτ_bd, hstrip_approx⟩ := centralpin_strip_approx_at ha ha800 hν1 hν2 hDir rfl hPEc hPFc
    hμ0 hμ1 hCq0 hPb_big hPs_le_2Pb hZ100 hZP hZV hx_cold_le
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hδb0 hδb1
    hlam1 hlamP hP_Cq96 hBd_le hBF_le hBu_le φ heig hstar hφn
    (hnat _ ⟨hxm0, hx_cold_le⟩) hstrip_bd hhot_end hprof_b
  have hBχ0_v : (2 * B_u + B_d) + 2 * N_strip * (C_δFa * T ^ 8 / P_b) ≤ B_χ0 := by
    have hBd46 : B_d ≤ C_Bd * T ^ 46 / P_b :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num)) hCBd0) hPb0.le
    have hNδ : 2 * N_strip * (C_δFa * T ^ 8 / P_b) ≤ 2 * C_strip * C_δFa * T ^ 46 / P_b := by
      have hp30 : T ^ 22 * T ^ 8 ≤ T ^ 46 := by rw [← pow_add]; exact pow_le_pow_right₀ ha1 (by norm_num)
      calc 2 * (C_strip * T ^ 22) * (C_δFa * T ^ 8 / P_b)
          = 2 * C_strip * C_δFa * (T ^ 22 * T ^ 8) / P_b := by ring
        _ ≤ 2 * C_strip * C_δFa * T ^ 46 / P_b :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp30 (by positivity)) hPb0.le
    exact (add_le_add (add_le_add (le_refl (2 * B_u)) hBd46) hNδ).trans_eq (by
      simp only [B_u, B_χ0]; rw [hCχ0_eq]; generalize T ^ 46 = U; ring)
  have hBχ0_u : B_u + 2 * N_strip * (C_δFa * T ^ 8 / P_b) ≤ B_χ0 := by
    have hnn1 : 0 ≤ B_u := by positivity
    have hnn2 : 0 ≤ B_d := by positivity
    linarith only [hBχ0_v, hnn1, hnn2]
  set N_h_se : ℝ := 7 * C_h * T ^ 22
  have hhot_Eu : ∀ x ≥ xof P_b innerC0 Z,
      Pr.E x * ‖ouRep ha (φ : H2 a).1 x‖ ^ 2 ≤ N_h_se ^ 2 * Ps ^ (-(6 : ℝ)) := by
    intro x hx
    obtain ⟨hx0, hEx⟩ := hEx_hot x hx
    have hu := (hpt x (hx_hot_le.trans hx)).2.1
    have hu2 : ‖ouRep ha (φ : H2 a).1 x‖ ^ 2 ≤ (C_h * T ^ 22) ^ 2 * Ps ^ (-(8 : ℝ)) * (1 + x) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hu 2
      refine h1.trans_eq ?_
      have hp8 : (Ps ^ (-(4 : ℝ))) ^ 2 = Ps ^ (-(8 : ℝ)) := by
        rw [← rpow_natCast _ 2, ← rpow_mul hPs0.le]; congr 1; push_cast; ring
      have h1x : ((1 + x) ^ (1 / 2 : ℝ)) ^ 2 = 1 + x := by
        rw [← rpow_natCast _ 2, ← rpow_mul (by linarith only [hx0])]; norm_num
      rw [mul_pow, mul_pow, hp8, h1x]
    have hP6 : Ps ^ 2 * Ps ^ (-(8 : ℝ)) = Ps ^ (-(6 : ℝ)) := by
      rw [← rpow_natCast Ps 2, ← rpow_add hPs0]; congr 1; push_cast; ring
    calc Pr.E x * ‖ouRep ha (φ : H2 a).1 x‖ ^ 2
        ≤ Pr.E x * ((C_h * T ^ 22) ^ 2 * Ps ^ (-(8 : ℝ)) * (1 + x)) :=
          mul_le_mul_of_nonneg_left hu2 (hDir.hE x hx0).1
      _ = (Pr.E x * (1 + x)) * ((C_h * T ^ 22) ^ 2 * Ps ^ (-(8 : ℝ))) := by ring
      _ ≤ (48 * Ps ^ 2) * ((C_h * T ^ 22) ^ 2 * Ps ^ (-(8 : ℝ))) :=
          mul_le_mul_of_nonneg_right hEx (by positivity)
      _ = 48 * (C_h * T ^ 22) ^ 2 * (Ps ^ 2 * Ps ^ (-(8 : ℝ))) := by ring
      _ ≤ 49 * (C_h * T ^ 22) ^ 2 * Ps ^ (-(6 : ℝ)) := by
          rw [hP6]; have hnn : 0 ≤ (C_h * T ^ 22) ^ 2 * Ps ^ (-(6 : ℝ)) := by positivity
          linarith only [hnn, show 48 * (C_h * T ^ 22) ^ 2 * Ps ^ (-(6 : ℝ)) = 48 * ((C_h * T ^ 22) ^ 2 * Ps ^ (-(6 : ℝ))) by ring,
            show 49 * (C_h * T ^ 22) ^ 2 * Ps ^ (-(6 : ℝ)) = 49 * ((C_h * T ^ 22) ^ 2 * Ps ^ (-(6 : ℝ))) by ring]
      _ = N_h_se ^ 2 * Ps ^ (-(6 : ℝ)) := by simp only [N_h_se]; ring
  obtain ⟨hpin_z, hpin_bd, hy0_bd⟩ := centralpin_from_strip_at ha ha800 hν2 hDir hCq0
    hPb_big hPs_le_2Pb hZ100 hZM hZP hZa_P hx_cold_le
    (by positivity) (by positivity) (by positivity) hCFa0 hChc0 hCpin0 hδFa0
    (by positivity) (by positivity) hBχ0_u hBχ0_v hτ_bd φ hstar hφn hstrip_approx
    hhot_Eu hFa_dom hFa_rep hFa_X hFa_strip hFa_se hFa_approx hFa_hot
    hω hωs hpin_pos hpin_mem hpin_C hpin_Fa
  refine ⟨hpin_z, ?_, ?_⟩
  · have hBχ0_le : B_χ0 ≤ C_χ0 * T ^ 50 := by
      simp only [B_χ0]
      exact (div_le_self (by positivity) hPb1).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num)) hCχ0_0)
    have hNs50 : N_strip ≤ C_strip * T ^ 50 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num)) hCstrip0
    have hnum : 2 * N_strip + C_pin_ω * B_χ0 ≤ C_pin * T ^ 50 := by
      have h1 := add_le_add (mul_le_mul_of_nonneg_left hNs50 two_pos.le)
        (mul_le_mul_of_nonneg_left hBχ0_le hCpin0)
      exact h1.trans ((by generalize T ^ 50 = U; ring :
        2 * (C_strip * T ^ 50) + C_pin_ω * (C_χ0 * T ^ 50) = (2 * C_strip + C_pin_ω * C_χ0) * T ^ 50).trans_le
        (mul_le_mul_of_nonneg_right (by rw [hCpin_eq]; exact le_max_left _ _) (by positivity)))
    exact hpin_bd.trans (div_le_div_of_nonneg_right hnum hPb0.le)
  · have hBχ0_50 : B_χ0 ≤ C_χ0 * T ^ 50 / P_b :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num)) hCχ0_0) hPb0.le
    have ht1 : (1 + C_pin_ω * C_Fa + C_pin_ω * C_hc) * B_χ0 ≤
        (1 + C_pin_ω * C_Fa + C_pin_ω * C_hc) * C_χ0 * T ^ 50 / P_b :=
      (mul_le_mul_of_nonneg_left hBχ0_50 (by positivity)).trans_eq (by generalize T ^ 50 = U; ring)
    have ht2 : √Cq * Ps ^ (-(49 : ℝ)) * (N_col * T ^ 2 + 2 * N_strip * C_Fa) ≤
        2 * √Cq * (N_col + 2 * C_strip * C_Fa) * T ^ 50 / P_b := by
      have hP49 : Ps ^ (-(49 : ℝ)) ≤ 2 / P_b :=
        (rpow_le_rpow_of_exponent_le hP1 (by norm_num : -(49 : ℝ) ≤ -(4 : ℝ))).trans hPs4_Pb
      have hsum : N_col * T ^ 2 + 2 * N_strip * C_Fa ≤ (N_col + 2 * C_strip * C_Fa) * T ^ 50 := by
        have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num) : T ^ 2 ≤ T ^ 50) hNcol0.le
        have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num) : T ^ 22 ≤ T ^ 50)
          (show 0 ≤ 2 * C_strip * C_Fa by positivity)
        have he : 2 * N_strip * C_Fa = (2 * C_strip * C_Fa) * T ^ 22 := by simp only [N_strip]; ring
        rw [he]; exact (add_le_add h1 h2).trans_eq (by generalize T ^ 50 = U; ring)
      calc √Cq * Ps ^ (-(49 : ℝ)) * (N_col * T ^ 2 + 2 * N_strip * C_Fa)
          ≤ √Cq * (2 / P_b) * ((N_col + 2 * C_strip * C_Fa) * T ^ 50) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hP49 (Real.sqrt_nonneg _)) hsum (by positivity) (by positivity)
        _ = 2 * √Cq * (N_col + 2 * C_strip * C_Fa) * T ^ 50 / P_b := by generalize T ^ 50 = U; ring
    have ht3 : 60 * a * √(Z * 2) * B_χ0 ≤ 120 * C_Z * C_χ0 * T ^ 50 / P_b := by
      have hsq : √(Z * 2) ≤ 2 * C_Z * T := by
        rw [Real.sqrt_le_left (by positivity)]
        have h2Z : Z * 2 ≤ 2 * C_Z * T := by linarith only [hZ_le_CZT]
        have hge1 : 1 ≤ 2 * C_Z * T := by nlinarith only [hKh_3000, ha1, hCZ_eq]
        nlinarith only [h2Z, hge1]
      have hp48 : T * T * T ^ 46 ≤ T ^ 50 := by
        have he : T * T * T ^ 46 = T ^ 48 := by ring
        rw [he]; exact pow_le_pow_right₀ ha1 (by norm_num)
      calc 60 * a * √(Z * 2) * (C_χ0 * T ^ 46 / P_b)
          ≤ 60 * T * (2 * C_Z * T) * (C_χ0 * T ^ 46 / P_b) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [haT]) hsq (Real.sqrt_nonneg _) (by positivity))
              (by positivity)
        _ = 120 * C_Z * C_χ0 * (T * T * T ^ 46) / P_b := by ring
        _ ≤ 120 * C_Z * C_χ0 * T ^ 50 / P_b :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp48 (by positivity)) hPb0.le
    have ht4 : 6 * N_h_se * Ps ^ (-(3 : ℝ)) + 8 * N_strip / P_b ≤
        (84 * C_h + 8 * C_strip) * T ^ 50 / P_b := by
      have hP3 : Ps ^ (-(3 : ℝ)) ≤ 2 / P_b := by
        have h1 : Ps ^ (-(3 : ℝ)) ≤ Ps⁻¹ := by
          rw [← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le hP1 (by norm_num)
        have h2 : Ps⁻¹ ≤ 2 / P_b := by rw [inv_eq_one_div, div_le_div_iff₀ hPs0 hPb0]; linarith only [hPb_le_2Ps]
        exact h1.trans h2
      have h1 : 6 * N_h_se * Ps ^ (-(3 : ℝ)) ≤ 84 * C_h * T ^ 50 / P_b := by
        calc 6 * (7 * C_h * T ^ 22) * Ps ^ (-(3 : ℝ))
            ≤ 6 * (7 * C_h * T ^ 22) * (2 / P_b) := mul_le_mul_of_nonneg_left hP3 (by positivity)
          _ = 84 * C_h * T ^ 22 / P_b := by ring
          _ ≤ 84 * C_h * T ^ 50 / P_b :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ ha1 (by norm_num)) (by positivity)) hPb0.le
      have h2 : 8 * N_strip / P_b ≤ 8 * C_strip * T ^ 50 / P_b := by
        simp only [N_strip]
        rw [show 8 * (C_strip * T ^ 22) = 8 * C_strip * T ^ 22 by ring]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num)) (by positivity)) hPb0.le
      exact (add_le_add h1 h2).trans_eq (by generalize T ^ 50 = U; ring)
    have hsum := add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4
    refine hy0_bd.trans (hsum.trans ?_)
    have hrew : (1 + C_pin_ω * C_Fa + C_pin_ω * C_hc) * C_χ0 * T ^ 50 / P_b +
        2 * √Cq * (N_col + 2 * C_strip * C_Fa) * T ^ 50 / P_b +
        120 * C_Z * C_χ0 * T ^ 50 / P_b + (84 * C_h + 8 * C_strip) * T ^ 50 / P_b =
        ((1 + C_pin_ω * C_Fa + C_pin_ω * C_hc) * C_χ0 +
          2 * √Cq * (N_col + 2 * C_strip * C_Fa) +
          120 * C_Z * C_χ0 + (84 * C_h + 8 * C_strip)) * T ^ 50 / P_b := by
      generalize T ^ 50 = U; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hCpin_eq]; exact le_max_right _ _) (by positivity)) hPb0.le

end PinHelpersCanon

section CentralPinCanon

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 3600000 in
/-- **Theorem `centralpinv4:theorem`** (`paper.txt` lines 17357–17528) for the named canonical
central columns `Canon.phiS`, `Canon.phiA`, reference column `Canon.Fa`, pin functional
`Canon.pin`, and profile `Canon.prof`:
for any fixed `ν ∈ [1/2, 1)`, observation width `M > 0`, and admissible pin weight `ω`
(continuous, vanishing on `|η| ≥ 1`, with `∫ ω ϑ' ≠ 0`), there exist `C_pin ≥ 0` and `β_min` such
that for all `β ≥ β_min`:
* `Canon.Fa ∈ pairFormDomain ha`, `pinNormDenom ω P_b w' ≠ 0`, `Canon.pin ω ν β Fa = 1`;
* for both `φ ∈ {Canon.phiS, Canon.phiA}`, the pinned projection `χ = φ - (ℓ φ) F_a` satisfies
  `Canon.pin ω ν β χ = 0`, `‖Canon.pin ω ν β φ‖ ≤ C_pin (a + 1)^50 / P_b` (and `≤ 2 C_pin (a+1)^50 / P_s`),
  and `‖χ‖_{Y₀} ≤ C_pin (a + 1)^50 / P_b` (and `≤ 2 C_pin (a+1)^50 / P_s`). -/
theorem centralpinv4_theorem_canon (hF : ColdFamily K K') {ν M : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hM : 0 < M)
    {ω : ℝ → ℝ} (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ (C_pin β_min : ℝ), 0 ≤ C_pin ∧ ∀ β ≥ β_min,
      0 < Canon.a K K' ν β ∧
      ∀ (ha : 0 < Canon.a K K' ν β),
        let a := Canon.a K K' ν β
        let P_b := Canon.Pb K K' ν β
        let Ps := Canon.Ps K K' ν β
        let Pr := Canon.prof K K' ν β
        let Fa := Canon.Fa K K' ν β
        let ℓ := Canon.pin K K' ω ν β
        let φS := Canon.phiS K K' ν β hν1 hν2.le ha
        let φA := Canon.phiA K K' ν β hν1 hν2.le ha
        let χS := (φS : H2 a) - ℓ (φS : H2 a) • Fa
        let χA := (φA : H2 a) - ℓ (φA : H2 a) • Fa
        R10.pairFormDomain ha Fa ∧
        R10.pinNormDenom ω P_b (asmW' K K' β ν (mZero K K' β ν)) ≠ 0 ∧
        ℓ Fa = 1 ∧
        ℓ χS = 0 ∧
        ℓ χA = 0 ∧
        ‖ℓ (φS : H2 a)‖ ≤ C_pin * (a + 1) ^ 50 / P_b ∧
        ‖ℓ (φS : H2 a)‖ ≤ 2 * C_pin * (a + 1) ^ 50 / Ps ∧
        R10.y0Norm ha Pr P_b M χS ≤ C_pin * (a + 1) ^ 50 / P_b ∧
        R10.y0Norm ha Pr P_b M χS ≤ 2 * C_pin * (a + 1) ^ 50 / Ps ∧
        ‖ℓ (φA : H2 a)‖ ≤ C_pin * (a + 1) ^ 50 / P_b ∧
        ‖ℓ (φA : H2 a)‖ ≤ 2 * C_pin * (a + 1) ^ 50 / Ps ∧
        R10.y0Norm ha Pr P_b M χA ≤ C_pin * (a + 1) ^ 50 / P_b ∧
        R10.y0Norm ha Pr P_b M χA ≤ 2 * C_pin * (a + 1) ^ 50 / Ps := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith only [hν1]
  have h1mν : 0 < 1 - ν := by linarith only [hν2]
  set K_strip : ℝ := max (M + 20) 3000
  have hKstrip0 : 0 ≤ K_strip := by positivity
  obtain ⟨K_h, C_h, N_mode, N_D, KA, KN, Cq, hKh_strip, _hKh_20, hCh0, hNmode0, hND0, hKA0, _hKN0,
    hCq0, β₁, hhot⟩ := centralspacev4_hot_family hF hν1 hν2 (le_refl pocketN0) (r := 1 / 4)
    (by norm_num) le_rfl hKstrip0 (Hexp := 4) (by norm_num) (q := 0) le_rfl
  have hKh_3000 : 3000 ≤ K_h := (le_max_right (M + 20) 3000).trans hKh_strip
  have hKh_M20 : M + 20 ≤ K_h := (le_max_left (M + 20) 3000).trans hKh_strip
  obtain ⟨C_an, hCan0, β₂, hprof_an⟩ := profile_hyp_H hF (M := K_h + 20) (by linarith only [hKh_3000])
  obtain ⟨C_hc, hChc0, hhc_eps⟩ := highv4_coefficients_family hF hω hωs hd₀ hM
  obtain ⟨β₃, hhc⟩ := hhc_eps (1 / 2) (by norm_num)
  obtain ⟨C_Fa_X, hCFaX0, β₄, hFa_fam⟩ := Fa_family hF
  obtain ⟨β₅, hrel⟩ := rel_facts hF
  obtain ⟨β₆, hscales⟩ := assembled_scales hF
  obtain ⟨β₇, hZ_spec⟩ := mZero_spec hF
  obtain ⟨β₈, hcore⟩ := core_facts hF
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := canon_central_static_family hF hν1 hν2
  set N_col : ℝ := max KN 1
  have hNcol1 : 1 ≤ N_col := le_max_right _ _
  have hNcol0 : 0 < N_col := by linarith only [hNcol1]
  set C_lam_c : ℝ := 2 / (1 - ν) + 12 * max pocketN0 0
  have hClamc0 : 0 ≤ C_lam_c := by positivity
  set B_cb : ℝ := KA + 1
  have hBcb0 : 0 ≤ B_cb := by positivity
  set C_nat : ℝ := 60 * (B_cb + 24 * 10 ^ 13 * (N_mode + 1) + 1)
  have hCnat0 : 0 ≤ C_nat := by positivity
  set C_strip : ℝ := 2 * N_mode + 7 * C_h + 4
  have hCstrip0 : 0 ≤ C_strip := by positivity
  set C_Fa : ℝ := max C_Fa_X C_hc
  have hCFa0 : 0 ≤ C_Fa := le_trans hCFaX0 (le_max_left _ _)
  set C_pin_ω : ℝ := 2 * |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|)
  have hCpin0 : 0 ≤ C_pin_ω :=
    mul_nonneg (mul_nonneg two_pos.le (inv_nonneg.mpr (abs_nonneg _)))
      (integral_nonneg fun _ => abs_nonneg _)
  set C_ab : ℝ := 64 * 10 ^ 28
  set C_sc : ℝ := 9 * (Cq + C_an) + C_ab
  have hCsc0 : 0 ≤ C_sc := by positivity
  set C_Z : ℝ := K_h + 12
  have hCZ0 : 0 ≤ C_Z := by linarith only [hKh_3000]
  obtain ⟨C_δb, hCδb_eq, hCδb0⟩ : ∃ C : ℝ, C = 2 * (C_an + C_ab) * C_Z ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C_δFa, hCδFa_eq, hCδFa0⟩ : ∃ C : ℝ, C = 2 * C_δb + (800 + (3 / 2 + C_Z) * C_δb + 2 * C_Z) +
      (512 * (3 * 10 ^ 9 + 13) + C_Z * (1200 + 2 + 2 * C_Z)) + 200 * C_Z + 2 ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C_Bd, hCBd_eq, hCBd0⟩ : ∃ C : ℝ, C = 2 * C_Z * ((14400 * 10 ^ 5 * C_nat + 120 * (4 * C_lam_c + 2) * N_col) +
      48 * C_Z * C_strip) ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C_BF, hCBF_eq, hCBF0⟩ : ∃ C : ℝ, C = 20 * C_strip + 4 * C_Z * C_Bd + 2 * C_Z * C_δb * C_strip ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C_εtot, hCεtot_eq, hCεtot0⟩ : ∃ C : ℝ, C = C_BF + 2 * (32 * C_h + 14400 * 10 ^ 5 * C_nat + 2 * C_strip + 2 * C_Z * C_BF) ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C_Bu, hCBu_eq, hCBu0⟩ : ∃ C : ℝ, C = 4 * C_Z * (14400 * 10 ^ 5 * C_nat + 2 * C_strip + C_Z * C_εtot) +
      32 * exp 1 * (8 * C_h) + 64 * exp 1 * C_εtot ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C_χ0, hCχ0_eq, hCχ0_0⟩ : ∃ C : ℝ, C = 2 * C_Bu + C_Bd + 2 * C_strip * C_δFa ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C_pin, hCpin_eq, hCpin_ge0⟩ : ∃ C : ℝ, C = max (2 * C_strip + C_pin_ω * C_χ0)
      ((1 + C_pin_ω * C_Fa + C_pin_ω * C_hc) * C_χ0 +
        2 * √Cq * (N_col + 2 * C_strip * C_Fa) +
        120 * C_Z * C_χ0 + (84 * C_h + 8 * C_strip)) ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  set C₁_thr : ℝ := max (8 * 10 ^ 5 * Cq * (2 * N_col + 2 * N_D)) (4 * Cq)
  set C₂_thr : ℝ := 5 * (C_lam_c + 10 ^ 5)
  set C₃_thr : ℝ := 16 * 10 ^ 17
  obtain ⟨A₁, hA₁⟩ := variation_scale_thresholds hν1 hν2 (C₁ := C₁_thr) (C₂ := C₂_thr) (C₃ := C₃_thr)
    (by positivity) (by positivity) (by positivity)
  obtain ⟨C_big, hCbig_eq, hCbig0⟩ : ∃ C : ℝ, C = 20 * (14400 * 10 ^ 5 * C_nat + 120 * (4 * C_lam_c + 2) * N_col) +
      2 * C_δb + 10 ^ 5 ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨A₂, _hA₂_800, hA₂⟩ := pin_scale_thresholds (K_h := K_h) (C_sc := C_sc) (Cq := Cq) (C_big := C_big)
    (by linarith only [hKh_3000]) hCsc0 hCq0.le hCbig0
  set A_need : ℝ := max (max A₁ A₂) 800
  refine ⟨C_pin,
    max (max (max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) (max β₇ β₈))) (exp A_need)) β_st,
    hCpin_ge0, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨⟨⟨hβ₁, hβ₂⟩, hβ₃, hβ₄⟩, ⟨hβ₅, hβ₆⟩, hβ₇, hβ₈⟩, hβe⟩, hβ_st⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (exp_pos _) hβe
  obtain ⟨ha0, hstβ⟩ := hst β hβ_st
  refine ⟨ha0, fun ha_c => ?_⟩
  obtain ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψA, hPE, hPμ, hPF, hPEc, hPFc, ha800, hPs0, hDir, _HR,
    hlamS_neg, hlamS_le1, hlamS_asymp, hφS_eig, hφS_norm, hφS_star, _hφS_rp, hlamA_μ, hlamA_lt, hra_Ps,
    hlamA_le1, hφA_eig, hφA0, _hφA_lo, hφA_hi, hφA_star, _hψA1, _hψAP, _hψA_n, hφS_modes, hφA_modes,
    hφS_f1, hφS_f2, hφA_f1, hφA_f2, _hxh1, _hxh2, hS_pt, hA_pt, _, _, _, _, _, _, _, _⟩ :=
    hhot β hβ₁
  obtain ⟨_, hc_prof, _, _, _, _, hPs_c_pos, hPb_c_pos, _, hPb_le_2Ps_c,
    _, _, hlamA_c_pos, _, _,
    hSs, hdistS, hks, _, hSa, habsA, hka, honlyA, _, honly2,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hstβ ha_c
  obtain ⟨hy, hG⟩ := hZ_spec β hβ₇ ν hνI
  obtain ⟨hAsm, hRel⟩ := hrel β hβ₅ ν hνI _ hy hG
  obtain ⟨hFa_pt, hFa_I, hFa_L2⟩ := hFa_fam β hβ₄ ν hνI
  obtain ⟨hhc_bd, _, hhc_pin_mem, hhc_den_ne, hhc_den_eps, _, hhc_Fa_strip, _hhc_se_I, hhc_se⟩ :=
    hhc β hβ₃ ν hνI
  obtain ⟨_, _, ξm, hξm0, hξm_max, hξm_sc⟩ := hscales β hβ₆ ν hνI _ hy hG
  obtain ⟨ξm', hξm'0, hξm'_max, _hH1_an, hH2_an, _, _⟩ := hprof_an β hβ₂ ν hνI _ hy hG
  obtain ⟨-, hla, -, -, -, -, hμpos, -, -⟩ := hcore β hβ₈ ν hνI
  -- Run the exact `CentralSp8` assembly on `φS` and `φA` in natural space `a := (mZero K K' β ν).2.2.2.1`
  let a : ℝ := (mZero K K' β ν).2.2.2.1
  obtain ⟨T, hT_eq⟩ : ∃ T : ℝ, T = a + 1 := ⟨a + 1, rfl⟩
  let P_b : ℝ := Pstar a
  let f : ℝ → ℝ := asmF K K' β ν (mZero K K' β ν)
  let f' : ℝ → ℝ := asmF' K K' β ν (mZero K K' β ν)
  let w : ℝ → ℝ := asmW K K' β ν (mZero K K' β ν)
  let w' : ℝ → ℝ := asmW' K K' β ν (mZero K K' β ν)
  let Fa := R10.refCol a f' w'
  have ha_need : A_need ≤ a := ((Real.le_log_iff_exp_le hβ0).mpr hβe).trans hla
  have hA1_a : A₁ ≤ a := (le_max_left _ _).trans ((le_max_left _ _).trans ha_need)
  have hA2_a : A₂ ≤ a := (le_max_right _ _).trans ((le_max_left _ _).trans ha_need)
  have ha1 : 1 ≤ T := by rw [hT_eq]; linarith only [ha800]
  have ha_ge1 : 1 ≤ a := by linarith only [ha800]
  have haT : a ≤ T := by rw [hT_eq]; linarith only [ha800]
  have hT0 : 0 < T := by linarith only [ha1]
  have hP_big : 160801 ≤ Ps := P_large hDir.ha hDir.hPa.1
  have hP1 : 1 ≤ Ps := by linarith only [hP_big]
  have hPb8 : 10 ^ 8 ≤ P_b := hAsm.hPb
  have hPb_big : 160801 ≤ P_b := by linarith only [hPb8]
  have hPb0 : 0 < P_b := by linarith only [hPb8]
  have hPb1 : 1 ≤ P_b := by linarith only [hPb8]
  have hμ0 : 0 < Pr.μ := by rw [hPμ]; exact hμpos
  obtain ⟨hP_sc_thr, hP_Cq_thr, hP_Cq96, hP_aZ, hP_Big, _hP_exp50, hP_Kh_exp, hZV_num⟩ :=
    hA₂ a hA2_a Ps hDir.hPa.1 hDir.hPa.2
  rw [← hT_eq] at hP_sc_thr hP_aZ hP_Big hP_Kh_exp
  have hlamA_μ' : |lamA| ≤ KA * T ^ 21 * Pr.μ := by rw [hT_eq]; exact hlamA_μ
  have hφA_hi' : ‖(φA : H2 a)‖ ≤ KN * T ^ 2 := by rw [hT_eq]; exact hφA_hi
  have hφS_modes' : ∀ η, |η| ≤ K_h * log Ps →
      ‖ouRep ha (φS : H2 a).1 (xof Ps innerC0 η)‖ + ‖ouRep ha (φS : H2 a).2 (xof Ps innerC0 η)‖ +
      ‖ouRepD ha (φS : H2 a).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
      ‖ouRepD ha (φS : H2 a).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤ N_mode * T ^ 22 := by
    rw [hT_eq]; exact hφS_modes
  have hφA_modes' : ∀ η, |η| ≤ K_h * log Ps →
      ‖ouRep ha (φA : H2 a).1 (xof Ps innerC0 η)‖ + ‖ouRep ha (φA : H2 a).2 (xof Ps innerC0 η)‖ +
      ‖ouRepD ha (φA : H2 a).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
      ‖ouRepD ha (φA : H2 a).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤ N_mode * T ^ 22 := by
    rw [hT_eq]; exact hφA_modes
  have hφS_f1' : formNormSq ha (φS : H2 a).1 ≤ (N_D * T ^ 17) ^ 2 := by rw [hT_eq]; exact hφS_f1
  have hφS_f2' : formNormSq ha (φS : H2 a).2 ≤ (N_D * T ^ 17) ^ 2 := by rw [hT_eq]; exact hφS_f2
  have hφA_f1' : formNormSq ha (φA : H2 a).1 ≤ (N_D * T ^ 17) ^ 2 := by rw [hT_eq]; exact hφA_f1
  have hφA_f2' : formNormSq ha (φA : H2 a).2 ≤ (N_D * T ^ 17) ^ 2 := by rw [hT_eq]; exact hφA_f2
  have hS_pt' : ∀ x ≥ xof Ps innerC0 (K_h * log Ps),
      ‖ouRep ha (φS : H2 a).2 x‖ ≤ C_h * T ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
      ‖ouRep ha (φS : H2 a).1 x‖ ≤ C_h * T ^ 22 * Ps ^ (-(4 : ℝ)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖ouRepD ha (φS : H2 a).1 x‖ ≤ C_h * T ^ 22 * Ps ^ (-(4 : ℝ)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖ouRep ha (φS : H2 a).1 x‖ + ‖ouRepD ha (φS : H2 a).1 x‖ ≤ 2 * C_h * T ^ 22 * Ps ^ (-(4 : ℝ)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖ouRepD ha (φS : H2 a).2 x‖ ≤ C_h * T ^ 22 * (|lamS| + Ps ^ (-(4 : ℝ))) * (1 + x) ^ (-(1 / 2 : ℝ)) := by
    rw [hT_eq]; exact hS_pt
  have hA_pt' : ∀ x ≥ xof Ps innerC0 (K_h * log Ps),
      ‖ouRep ha (φA : H2 a).2 x‖ ≤ C_h * T ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
      ‖ouRep ha (φA : H2 a).1 x‖ ≤ C_h * T ^ 22 * Ps ^ (-(4 : ℝ)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖ouRepD ha (φA : H2 a).1 x‖ ≤ C_h * T ^ 22 * Ps ^ (-(4 : ℝ)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖ouRep ha (φA : H2 a).1 x‖ + ‖ouRepD ha (φA : H2 a).1 x‖ ≤ 2 * C_h * T ^ 22 * Ps ^ (-(4 : ℝ)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖ouRepD ha (φA : H2 a).2 x‖ ≤ C_h * T ^ 22 * (|lamA| + Ps ^ (-(4 : ℝ))) * (1 + x) ^ (-(1 / 2 : ℝ)) := by
    rw [hT_eq]; exact hA_pt
  have hμ1 : Pr.μ ≤ 1 := by
    have h1 := hDir.hμ.2
    have hL1 : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith only [hν2]
    have hPinv : Ps ^ (-(1 / ν)) ≤ Ps⁻¹ := by
      rw [← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le hP1 (by linarith only [hL1])
    have ha6 : a ^ 6 ≤ T ^ 45 :=
      (pow_le_pow_left₀ ha.le haT 6).trans (pow_le_pow_right₀ ha1 (by norm_num))
    have h105_le : (10 : ℝ) ^ 5 ≤ C_big := by
      rw [hCbig_eq]
      have hnn1 : 0 ≤ 20 * (14400 * 10 ^ 5 * C_nat + 120 * (4 * C_lam_c + 2) * N_col) := by positivity
      linarith only [hnn1, hCδb0]
    have h2 : 10 ^ 5 * a ^ 6 ≤ Ps := by
      calc (10 : ℝ) ^ 5 * a ^ 6 ≤ C_big * T ^ 45 :=
            mul_le_mul h105_le ha6 (pow_nonneg ha.le 6) (by positivity)
        _ ≤ Ps := hP_Big
    calc Pr.μ ≤ 10 ^ 5 * a ^ 6 * Ps ^ (-(1 / ν)) := h1
      _ ≤ 10 ^ 5 * a ^ 6 * Ps⁻¹ := mul_le_mul_of_nonneg_left hPinv (by positivity)
      _ ≤ Ps * Ps⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hPs0.le)
      _ = 1 := mul_inv_cancel₀ hPs0.ne'
  have hEw : ∀ x ≥ 0, Pr.E x = exp (w x) := fun x hx => by
    rw [hPE]; unfold profE; rw [max_eq_left hx]
  have hw_max_eq : w ξm = w ξm' :=
    le_antisymm (hξm'_max ξm hξm0) (hξm_max ξm' hξm'0)
  let P_an : ℝ := √(2 * exp (w ξm) / ν)
  have hcutZ_le_4a : cutZ β ≤ 4 * a := by
    have hlogb : 10 ^ 6 ≤ log β := hAsm.hlog
    have hlog4 : log (log β) ≤ log β / 4 + 2 := by
      have hpos : 0 < log β / 4 := by linarith only [hlogb]
      have h1 := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_div (by linarith only [hlogb]) (by norm_num)] at h1
      have h2 : log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        have hl2 : log 2 ≤ 1 := by
          rw [Real.log_le_iff_le_exp two_pos]; have := Real.exp_one_gt_d9; linarith only [this]
        push_cast; linarith only [hl2]
      linarith only [h1, h2]
    have ha_lo : 3 / 2 * log β ≤ a := by
      have h1 := (abs_le.mp hAsm.haβ).1
      change -(log (log β) + 7) ≤ a - 2 * log β at h1
      linarith only [h1, hlog4, hlogb]
    unfold cutZ; linarith only [ha_lo]
  have hPb_le_2βa : P_b ≤ 2 * β * a := by
    have h1 := (abs_le.mp hAsm.hPβ).2
    change P_b - β * a ≤ 4 * β at h1
    nlinarith only [h1, hβ0, ha800]
  have hβ_le_Pb : β ≤ P_b := by
    have h1 := (abs_le.mp hAsm.hPβ).1
    change -(4 * β) ≤ P_b - β * a at h1
    nlinarith only [h1, hβ0, ha800]
  have hPb_eps : P_b * asmEps K K' β ν ≤ 64 * a ^ 3 := by
    calc P_b * asmEps K K' β ν
        ≤ (2 * β * a) * (2 * cutZ β ^ 2 / β) :=
          mul_le_mul hPb_le_2βa hAsm.hεβ hAsm.hε0.le (by positivity)
      _ = 4 * a * cutZ β ^ 2 := by field_simp [hβ0.ne']; ring
      _ ≤ 4 * a * (4 * a) ^ 2 := by
          have hcz0 : 0 ≤ cutZ β := by unfold cutZ; linarith only [hAsm.hlog]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcz0 hcutZ_le_4a 2) (by positivity)
      _ = 64 * a ^ 3 := by ring
  have hw_diff_half : |w ξm - log (ν * P_b ^ 2 / 2)| ≤ 1 / 2 := by
    have hcz2 : 2 ≤ cutZ β := by unfold cutZ; linarith only [hAsm.hlog]
    have hcz5 : 32 ≤ cutZ β ^ 5 := by
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ cutZ β ^ 5 := pow_le_pow_left₀ zero_le_two hcz2 5
    have h1 : 10 ^ 28 * asmEps K K' β ν ≤ 2 * 10 ^ 28 * cutZ β ^ 2 / β := by
      calc 10 ^ 28 * asmEps K K' β ν ≤ 10 ^ 28 * (2 * cutZ β ^ 2 / β) :=
            mul_le_mul_of_nonneg_left hAsm.hεβ (by positivity)
        _ = 2 * 10 ^ 28 * cutZ β ^ 2 / β := by ring
    have h2 : 2 * 10 ^ 28 * cutZ β ^ 2 / β ≤ 1 / 32 := by
      rw [div_le_iff₀ hβ0]
      have h7 : 2 * 10 ^ 28 * cutZ β ^ 2 * 32 ≤ 2 * 10 ^ 28 * cutZ β ^ 7 := by
        calc 2 * 10 ^ 28 * cutZ β ^ 2 * 32
            ≤ 2 * 10 ^ 28 * cutZ β ^ 2 * cutZ β ^ 5 :=
              mul_le_mul_of_nonneg_left hcz5 (by positivity)
          _ = 2 * 10 ^ 28 * cutZ β ^ 7 := by ring
      linarith only [h7, hAsm.hbig]
    exact hξm_sc.trans (h1.trans (h2.trans (by norm_num)))
  have hPan_eq_exp : P_an = P_b * exp ((w ξm - log (ν * P_b ^ 2 / 2)) / 2) := by
    have hpos : 0 < ν * P_b ^ 2 / 2 := by positivity
    have hsq : (P_b * exp ((w ξm - log (ν * P_b ^ 2 / 2)) / 2)) ^ 2 = 2 * exp (w ξm) / ν := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have he : (2 : ℕ) * ((w ξm - log (ν * P_b ^ 2 / 2)) / 2) = w ξm - log (ν * P_b ^ 2 / 2) := by
        push_cast; ring
      rw [he, Real.exp_sub, Real.exp_log hpos]
      field_simp [hν0.ne', hPb0.ne']
    rw [← Real.sqrt_sq (by positivity : 0 ≤ P_b * exp ((w ξm - log (ν * P_b ^ 2 / 2)) / 2)), hsq]
  have hPan_diff_Pb : |P_an - P_b| ≤ C_ab * a ^ 3 := by
    let u := (w ξm - log (ν * P_b ^ 2 / 2)) / 2
    have hu14 : |u| ≤ 1 / 4 := by
      simp only [u]; rw [abs_div, abs_two]; linarith only [hw_diff_half]
    have hexp_u : |exp u - 1| ≤ 2 * |u| := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h1 := Real.add_one_le_exp u
        have h2 := neg_abs_le u
        linarith only [h1, h2, abs_nonneg u]
      · have h1m : 1 / 2 ≤ 1 - u := by linarith only [(abs_le.mp hu14).2]
        have h1mp : 0 < 1 - u := by linarith only [h1m]
        have h2 := Real.add_one_le_exp (-u)
        have h3 : exp u ≤ (1 - u)⁻¹ := by
          rw [← inv_inv (exp u), ← exp_neg]
          exact inv_anti₀ h1mp (by linarith only [h2])
        have h4 : (1 - u)⁻¹ - 1 ≤ 2 * |u| := by
          have he : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1mp.ne']; ring
          rw [he, div_le_iff₀ h1mp]
          have := le_abs_self u; nlinarith only [this, h1m, abs_nonneg u]
        linarith only [h3, h4]
    have hfac : P_an - P_b = P_b * (exp u - 1) := by rw [hPan_eq_exp]; ring
    rw [hfac, abs_mul, abs_of_pos hPb0]
    have h2u : 2 * |u| = |w ξm - log (ν * P_b ^ 2 / 2)| := by simp only [u, abs_div, abs_two]; ring
    calc P_b * |exp u - 1| ≤ P_b * (2 * |u|) := mul_le_mul_of_nonneg_left hexp_u hPb0.le
      _ = P_b * |w ξm - log (ν * P_b ^ 2 / 2)| := by rw [h2u]
      _ ≤ P_b * (10 ^ 28 * asmEps K K' β ν) := mul_le_mul_of_nonneg_left hξm_sc hPb0.le
      _ = 10 ^ 28 * (P_b * asmEps K K' β ν) := by ring
      _ ≤ 10 ^ 28 * (64 * a ^ 3) := mul_le_mul_of_nonneg_left hPb_eps (by positivity)
      _ = C_ab * a ^ 3 := by simp only [C_ab]; ring
  have hPan_half : P_b / 2 ≤ P_an ∧ P_an ≤ 2 * P_b := by
    have hu : |exp ((w ξm - log (ν * P_b ^ 2 / 2)) / 2) - 1| ≤ 1 / 2 := by
      let u := (w ξm - log (ν * P_b ^ 2 / 2)) / 2
      have hu14 : |u| ≤ 1 / 4 := by simp only [u]; rw [abs_div, abs_two]; linarith only [hw_diff_half]
      refine abs_le.mpr ⟨by linarith only [Real.add_one_le_exp u, (abs_le.mp hu14).1], ?_⟩
      have h1m : 1 / 2 ≤ 1 - u := by linarith only [(abs_le.mp hu14).2]
      have h2 := Real.add_one_le_exp (-u)
      have h3 : exp u ≤ (1 - u)⁻¹ := by
        rw [← inv_inv (exp u), ← exp_neg]; exact inv_anti₀ (by linarith only [h1m]) (by linarith only [h2])
      have h4 : (1 - u)⁻¹ ≤ 3 / 2 := by
        rw [inv_le_comm₀ (by linarith only [h1m]) (by norm_num)]; linarith only [(abs_le.mp hu14).2]
      linarith only [h3, h4]
    have hfac : P_an - P_b = P_b * (exp ((w ξm - log (ν * P_b ^ 2 / 2)) / 2) - 1) := by
      rw [hPan_eq_exp]; ring
    have hbd : |P_an - P_b| ≤ P_b / 2 := by
      rw [hfac, abs_mul, abs_of_pos hPb0]; nlinarith only [hu, hPb0]
    exact ⟨by linarith only [(abs_le.mp hbd).1], by linarith only [(abs_le.mp hbd).2, hPb0]⟩
  have hPan_big : 160801 ≤ P_an := by linarith only [hPan_half.1, hPb8]
  have hPan0 : 0 < P_an := by linarith only [hPan_big]
  have hH2_an_xof : ∀ η, |η| ≤ (K_h + 20) * log P_an →
      |Pr.E (xof P_an innerC0 η) / (ν * P_an ^ 2) - innerQ η| +
        |f (xof P_an innerC0 η) - innerTheta η| ≤ C_an * a ^ 6 / P_an * (1 + |η|) := by
    intro η hη
    have hP_eq : asmP K K' β ν (mZero K K' β ν) ξm' = P_an := by
      unfold asmP; simp only [P_an, w] at *; rw [← hw_max_eq]
    have h1 := hH2_an η (by rwa [hP_eq])
    rw [hP_eq] at h1
    have hxo0 : 0 ≤ xof P_an innerC0 η := by
      have hlog : log P_an ≤ a + 1 := by
        have hPa_hi : P_an ≤ 2 * Ps := by
          have h1 : exp (w ξm) ≤ ν * Ps ^ 2 / 2 := by rw [← hEw ξm hξm0]; exact (hDir.hE ξm hξm0).2
          have h2 : P_an ^ 2 ≤ Ps ^ 2 := by
            simp only [P_an]; rw [Real.sq_sqrt (by positivity), div_le_iff₀ hν0]; linarith only [h1]
          nlinarith only [h2, hPan0, hPs0]
        have hle : P_an ≤ exp (a + 1) := by
          calc P_an ≤ 2 * Ps := hPa_hi
            _ ≤ 2 * exp a := mul_le_mul_of_nonneg_left hDir.hPa.2 two_pos.le
            _ ≤ exp 1 * exp a := mul_le_mul_of_nonneg_right (by have := Real.exp_one_gt_d9; linarith only [this]) (exp_pos _).le
            _ = exp (a + 1) := by rw [← exp_add, add_comm]
        exact (Real.log_le_iff_le_exp hPan0).mpr hle
      have hc0 := innerC0_bounds
      have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
      have hsub : |η - innerC0| ≤ P_an / 2 := by
        have ha1' : |η - innerC0| ≤ (K_h + 20) * (a + 1) + 2 := by
          have := abs_sub η innerC0
          have hm : (K_h + 20) * log P_an ≤ (K_h + 20) * (a + 1) :=
            mul_le_mul_of_nonneg_left hlog (by linarith only [hKh_3000])
          linarith only [this, hη, hc2, hm]
        have h2 : (K_h + 20) * (a + 1) + 2 ≤ P_an / 2 := by
          have ha800' : 800 ≤ a := ha800
          have h3 : (K_h + 20) * (a + 1) + 2 ≤ a * (K_h * (a + 1) + 10) := by
            have hK1 : 2 * (K_h * (a + 1)) ≤ a * (K_h * (a + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith only [ha800']) (by nlinarith only [ha800', hKh_3000])
            have h20 : 20 * (a + 1) + 2 ≤ K_h * (a + 1) := by nlinarith only [ha800', hKh_3000]
            nlinarith only [hK1, h20, ha800']
          have hPa_lo : exp (a / 3) ≤ P_an := by rw [← hP_eq]; exact _hH1_an.1
          have hPa_hi' : P_an ≤ exp a := by rw [← hP_eq]; exact _hH1_an.2.1
          obtain ⟨_, _, _, haZ_an, _, _, _, _⟩ := hA₂ a hA2_a P_an hPa_lo hPa_hi'
          linarith only [h3, haZ_an, hPan0]
        linarith only [ha1', h2]
      unfold xof
      have hdiv : -(1 : ℝ) ≤ (η - innerC0) / P_an := by
        rw [le_div_iff₀ hPan0]; linarith only [(abs_le.mp hsub).1, hPan0]
      linarith only [hdiv]
    rw [hEw _ hxo0]; exact h1
  obtain ⟨hPan_le_Ps, _hPs_le_3Pan, hPs_diff_Pan⟩ := scale_align_Ps_Pan_at hDir hCq0.le hCan0.le
    hξm0 hξm_max hEw (by linarith only [hPan_big]) hP_Cq_thr (fun η hη => by
      have hlog0 : 0 ≤ log P_an := Real.log_nonneg (by linarith only [hPan_big])
      have h1 := hH2_an_xof η (hη.trans (mul_le_mul_of_nonneg_right (by linarith only [hKh_3000]) hlog0))
      rw [hEw _ (by
        have hP_eq : asmP K K' β ν (mZero K K' β ν) ξm' = P_an := by
          unfold asmP; simp only [P_an, w] at *; rw [← hw_max_eq]
        have hPa_lo : exp (a / 3) ≤ P_an := by rw [← hP_eq]; exact _hH1_an.1
        have hPa_hi' : P_an ≤ exp a := by rw [← hP_eq]; exact _hH1_an.2.1
        have hlog_a : log P_an ≤ a := (Real.log_le_iff_le_exp hPan0).mpr hPa_hi'
        obtain ⟨_, _, _, haZ_an, _, _, _, _⟩ := hA₂ a hA2_a P_an hPa_lo hPa_hi'
        have hc0 := innerC0_bounds
        have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
        have hsub : |η - innerC0| ≤ P_an := by
          have := abs_sub η innerC0
          have ha800' : 800 ≤ a := ha800
          have h2 : 100 * log P_an + 2 ≤ a * (K_h * (a + 1) + 10) := by
            have hKa : 101 ≤ K_h * (a + 1) + 10 := by nlinarith only [ha800', hKh_3000]
            nlinarith only [hlog_a, ha800', hKa]
          linarith only [this, hη, hc2, h2, haZ_an, hPan0]
        unfold xof
        have hdiv : -(1 : ℝ) ≤ (η - innerC0) / P_an := by
          rw [le_div_iff₀ hPan0]; linarith only [(abs_le.mp hsub).1, hPan0]
        linarith only [hdiv])] at h1
      exact h1)
  have hPs_diff_Pb : |Ps - P_b| ≤ C_sc * T ^ 6 := by
    have h1 := abs_add_le (Ps - P_an) (P_an - P_b)
    have he : (Ps - P_an) + (P_an - P_b) = Ps - P_b := by ring
    rw [he] at h1
    have ha6 : a ^ 6 ≤ T ^ 6 := pow_le_pow_left₀ ha.le haT 6
    have ha3 : a ^ 3 ≤ T ^ 6 :=
      (pow_le_pow_left₀ ha.le haT 3).trans (pow_le_pow_right₀ ha1 (by norm_num))
    calc |Ps - P_b| ≤ 9 * (Cq + C_an) * a ^ 6 + C_ab * a ^ 3 :=
          h1.trans (add_le_add hPs_diff_Pan hPan_diff_Pb)
      _ ≤ 9 * (Cq + C_an) * T ^ 6 + C_ab * T ^ 6 :=
          add_le_add (mul_le_mul_of_nonneg_left ha6 (by positivity))
            (mul_le_mul_of_nonneg_left ha3 (by positivity))
      _ = C_sc * T ^ 6 := by simp only [C_sc]; ring
  have hPb_le_2Ps : P_b ≤ 2 * Ps := by linarith only [hPan_half.1, hPan_le_Ps]
  have hlogPb_le_T : log P_b ≤ T := by
    have h1 : P_b ≤ exp T := by
      calc P_b ≤ 2 * Ps := hPb_le_2Ps
        _ ≤ 2 * exp a := mul_le_mul_of_nonneg_left hDir.hPa.2 two_pos.le
        _ ≤ exp 1 * exp a := mul_le_mul_of_nonneg_right
            (by have := Real.exp_one_gt_d9; linarith only [this]) (exp_pos _).le
        _ = exp T := by rw [hT_eq, ← exp_add, add_comm]
    exact (Real.log_le_iff_le_exp hPb0).mpr h1
  have hlogPb10 : 10 ≤ log P_b := by
    rw [Real.le_log_iff_exp_le hPb0]
    have he1 : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
    calc exp (10 : ℝ) = exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 10 := pow_le_pow_left₀ (exp_pos 1).le he1 10
      _ ≤ P_b := by norm_num; linarith only [hPb8]
  have hPs_Pb_sm : |Ps - P_b| * (K_h * log P_b + 10) ≤ P_b / 4 := by
    have h1 : |Ps - P_b| * (K_h * log P_b + 10) ≤ Ps / 10 := by
      have hK : K_h * log P_b + 10 ≤ K_h * T + 10 := by nlinarith only [hKh_3000, hlogPb_le_T]
      have h10 : 10 * (|Ps - P_b| * (K_h * log P_b + 10)) ≤ Ps := by
        calc 10 * (|Ps - P_b| * (K_h * log P_b + 10))
            ≤ 10 * (C_sc * T ^ 6 * (K_h * T + 10)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hPs_diff_Pb hK (by nlinarith only [hKh_3000, hlogPb10]) (by positivity))
                (by norm_num)
          _ = C_sc * T ^ 6 * (10 * (K_h * T + 10)) := by ring
          _ ≤ Ps := hP_sc_thr
      linarith only [h10]
    have hPs_Pb_half : |Ps - P_b| ≤ Ps / 2 := by
      have hK1 : 1 ≤ K_h * log P_b + 10 := by nlinarith only [hKh_3000, hlogPb10]
      nlinarith only [h1, hK1, abs_nonneg (Ps - P_b), hPs0]
    have hPs_le_2Pb : Ps ≤ 2 * P_b := by linarith only [(abs_le.mp hPs_Pb_half).2]
    linarith only [h1, hPs_le_2Pb, hPb0]
  have hPs_le_2Pb : Ps ≤ 2 * P_b := by
    have h1 : 1 ≤ K_h * log P_b + 10 := by nlinarith only [hKh_3000, hlogPb10]
    have h2 : |Ps - P_b| ≤ P_b / 4 := by nlinarith only [hPs_Pb_sm, h1, abs_nonneg (Ps - P_b)]
    linarith only [(abs_le.mp h2).2, hPb0]
  have hPan_Pb_sm : |P_an - P_b| * (K_h * log P_b + 10) ≤ P_b / 2 := by
    have hCab_le : C_ab ≤ C_sc := by simp only [C_sc]; linarith only [hCq0, hCan0]
    have ha3 : a ^ 3 ≤ T ^ 6 :=
      (pow_le_pow_left₀ ha.le haT 3).trans (pow_le_pow_right₀ ha1 (by norm_num))
    have hK : K_h * log P_b + 10 ≤ K_h * T + 10 := by nlinarith only [hKh_3000, hlogPb_le_T]
    have h10 : 10 * (|P_an - P_b| * (K_h * log P_b + 10)) ≤ Ps := by
      calc 10 * (|P_an - P_b| * (K_h * log P_b + 10))
          ≤ 10 * (C_sc * T ^ 6 * (K_h * T + 10)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hPan_diff_Pb.trans (mul_le_mul hCab_le ha3 (pow_nonneg ha.le 3) hCsc0))
              hK (by nlinarith only [hKh_3000, hlogPb10]) (by positivity)) (by norm_num)
        _ = C_sc * T ^ 6 * (10 * (K_h * T + 10)) := by ring
        _ ≤ Ps := hP_sc_thr
    linarith only [h10, hPs_le_2Pb, hPb0]
  let Z : ℝ := K_h * log P_b + 5
  have hZ1000 : 1000 ≤ Z := by simp only [Z]; nlinarith only [hKh_3000, hlogPb10]
  have hZ100 : 100 ≤ Z := by linarith only [hZ1000]
  have hZ0 : 0 ≤ Z := by linarith only [hZ100]
  have hZ_le_CZ : Z + 6 ≤ C_Z * T := by simp only [Z, C_Z]; nlinarith only [hKh_3000, hlogPb_le_T, ha1]
  have hZM : M * log P_b ≤ Z := by simp only [Z]; nlinarith only [hKh_M20, hlogPb10]
  have hZa_P : a * (Z + 2) ≤ P_b := by
    have h1 : Z + 2 ≤ K_h * T + 10 := by simp only [Z]; nlinarith only [hKh_3000, hlogPb_le_T]
    have h2 : a * (Z + 2) ≤ Ps / 4 := (mul_le_mul_of_nonneg_left h1 ha.le).trans hP_aZ
    linarith only [h2, hPs_le_2Pb, hPb0]
  have hZP : Z + 3 ≤ P_b / 2 := by
    have ha800' : 800 ≤ a := ha800
    nlinarith only [hZa_P, ha800', hZ0]
  have hZV : (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Z / √2)) ≤ 1 / 4 := by
    have hexp : exp (-(Z / √2)) ≤ exp (-(1000 / √2)) :=
      exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hZ1000 (Real.sqrt_pos.mpr two_pos).le))
    have hnn : 0 ≤ Cplus + 2 * (6 + |innerC0|) * exp (-innerC0) := by
      have := Cplus_pos; positivity
    exact (mul_le_mul_of_nonneg_left hexp hnn).trans hZV_num
  let δ_b : ℝ := C_δb * T ^ 7 / P_b
  have hδb0 : 0 ≤ δ_b := by positivity
  have hδb1 : δ_b ≤ 1 := by
    simp only [δ_b]; rw [div_le_one hPb0]
    have h1 : 2 * C_δb ≤ C_big := by
      rw [hCbig_eq]
      have hnn : 0 ≤ 20 * (14400 * 10 ^ 5 * C_nat + 120 * (4 * C_lam_c + 2) * N_col) := by positivity
      linarith only [hnn]
    have hT7 : T ^ 7 ≤ T ^ 45 := pow_le_pow_right₀ ha1 (by norm_num)
    have h2 : 2 * C_δb * T ^ 7 ≤ Ps := (mul_le_mul h1 hT7 (by positivity) (by positivity)).trans hP_Big
    linarith only [h2, hPs_le_2Pb]
  have hprof_b_full : ∀ η, |η| ≤ Z + 1 →
      |exp (w (xof P_b innerC0 η)) / (ν * P_b ^ 2) - innerQ η| +
        |f (xof P_b innerC0 η) - innerTheta η| ≤ δ_b := by
    intro η hη
    have hE0_an : ∀ x ≥ 0, 0 ≤ Pr.E x ∧ Pr.E x ≤ ν * P_an ^ 2 / 2 := fun x hx => by
      refine ⟨(hDir.hE x hx).1, ?_⟩
      rw [hEw x hx]
      have hsq : ν * P_an ^ 2 / 2 = exp (w ξm) := by
        simp only [P_an]; rw [Real.sq_sqrt (by positivity)]; field_simp [hν0.ne']
      rw [hsq]; exact exp_le_exp.mpr (hξm_max x hx)
    have h1 := profile_shift_to_Pb_at ha_ge1 hν0 hPan_big hPb_big hZ0 (by linarith only [hKh_3000])
      hCan0.le (by positivity) (by simp only [Z]; linarith only) hPan_diff_Pb hPan_Pb_sm hE0_an hZP
      hH2_an_xof η hη
    have hx0 : 0 ≤ xof P_b innerC0 η := by
      have hc0 := innerC0_bounds
      have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
      have := abs_sub η innerC0
      have hsub : |η - innerC0| ≤ P_b / 2 := by linarith only [this, hη, hc2, hZP]
      unfold xof; rw [show (0 : ℝ) ≤ 1 + (η - innerC0) / P_b ↔ -(1 : ℝ) ≤ (η - innerC0) / P_b by constructor <;> intro h <;> linarith only [h], le_div_iff₀ hPb0]
      linarith only [(abs_le.mp hsub).1, hPb0]
    rw [hEw _ hx0] at h1
    refine h1.trans (div_le_div_of_nonneg_right ?_ hPb0.le)
    have ha6 : a ^ 6 ≤ T ^ 6 := pow_le_pow_left₀ ha.le haT 6
    have ha3 : a ^ 3 ≤ T ^ 6 :=
      (pow_le_pow_left₀ ha.le haT 3).trans (pow_le_pow_right₀ ha1 (by norm_num))
    have hZ4 : Z + 4 ≤ C_Z * T := by linarith only [hZ_le_CZ]
    have ht1 : 2 * C_an * a ^ 6 * (Z + 4) ≤ 2 * C_an * C_Z * T ^ 7 := by
      calc 2 * C_an * a ^ 6 * (Z + 4) ≤ (2 * C_an * T ^ 6) * (C_Z * T) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha6 (by positivity)) hZ4 (by linarith only [hZ0]) (by positivity)
        _ = 2 * C_an * C_Z * T ^ 7 := by ring
    have ht2 : 2 * C_ab * a ^ 3 * (Z + 6) ≤ 2 * C_ab * C_Z * T ^ 7 := by
      calc 2 * C_ab * a ^ 3 * (Z + 6) ≤ (2 * C_ab * T ^ 6) * (C_Z * T) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha3 (by positivity)) hZ_le_CZ (by linarith only [hZ0]) (by positivity)
        _ = 2 * C_ab * C_Z * T ^ 7 := by ring
    exact (add_le_add ht1 ht2).trans_eq (by rw [hCδb_eq]; ring)
  have hEf_hc : ∀ x ≥ 0, exp (w x) * f x ≤ C_hc * P_b ^ 2 := fun x hx => by
    have h1 : |exp (w x)| + |exp (w x) * f x| + mMu K ν a (mZero K K' β ν).2.2.1 ≤ C_hc * P_b ^ 2 :=
      hhc_bd x x hx hx
    have h2 : |exp (w x) * f x| = exp (w x) * f x :=
      abs_of_nonneg (mul_nonneg (exp_pos _).le (hAsm.fpos x hx).le)
    rw [h2, ← hPμ] at h1
    linarith only [h1, abs_nonneg (exp (w x)), hμ0]
  have hf0_poly : ∀ x ≥ 0, 0 ≤ f x ∧ f x ≤ P_b * (1 + x) := fun x hx => by
    refine ⟨(hAsm.fpos x hx).le, ?_⟩
    rcases le_or_gt x (aEll β (mZero K K' β ν)) with hx1 | hx1
    · obtain ⟨hf_eq, _, hc1, hc2, _⟩ := hAsm.cold x ⟨hx, hx1⟩
      have h1 : f x ≤ 2 * β := by
        change asmF K K' β ν (mZero K K' β ν) x ≤ 2 * β
        rw [hf_eq]
        have hνc : ν * (cPiece K K' β ν (mZero K K' β ν)).1 x ≤ 2 := by nlinarith only [hc1, hc2, hν2]
        nlinarith only [hνc, hβ0]
      have h2β : 2 * β ≤ P_b := by
        have h' := (abs_le.mp hAsm.hPβ).1
        have ha800' : 800 ≤ a := ha800
        change -(4 * β) ≤ P_b - β * a at h'
        nlinarith only [h', hβ0, ha800']
      nlinarith only [h1, h2β, hPb0, hx]
    · rcases le_or_gt x (aR β (mZero K K' β ν)) with hx2 | hx2
      · have h1 := hAsm.mid_f_le hx1 hx2
        have hPZ : 4 * cutZ β + 4 ≤ P_b := hAsm.hPZ
        have hcz0 : 0 ≤ cutZ β := by unfold cutZ; linarith only [hAsm.hlog]
        have h2 : cutZ β + 2 ≤ P_b := by linarith only [hPZ, hcz0]
        change asmF K K' β ν (mZero K K' β ν) x ≤ _
        nlinarith only [h1, h2, hPb0, hx]
      · rcases le_or_gt x 2 with hx3 | hx3
        · have h1 := hAsm.hotf12 x ⟨hx2, hx3⟩
          have he1 : exp (-(P_b * (x - aR β (mZero K K' β ν)) / 20)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith only [hPb0, hx2])
          have hA1 : hotA β (mZero K K' β ν).1 (mZero K K' β ν).2.1 ≤ 1 := by
            have hβ2 : 2 ≤ β := by
              have := Real.add_one_le_exp (10 ^ 6 : ℝ)
              have hle : exp (10 ^ 6 : ℝ) ≤ β := (Real.le_log_iff_exp_le hβ0).mp hAsm.hlog
              linarith only [this, hle]
            have h3 : (6 : ℝ) / β ^ 3 ≤ 1 := by
              rw [div_le_one (pow_pos hβ0 3)]
              calc (6 : ℝ) ≤ 2 ^ 3 := by norm_num
                _ ≤ β ^ 3 := pow_le_pow_left₀ zero_le_two hβ2 3
            exact hAsm.hA.2.trans h3
          have h2 : f x ≤ 1 := h1.trans ((mul_le_of_le_one_right hAsm.hA.1.le he1).trans hA1)
          nlinarith only [h2, hPb1, hx]
        · have h1 := hAsm.hotf2 x hx3.le
          have he1 : exp (-(P_b / 25)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hPb0])
          have hA1 : hotA β (mZero K K' β ν).1 (mZero K K' β ν).2.1 ≤ 1 := by
            have hβ2 : 2 ≤ β := by
              have := Real.add_one_le_exp (10 ^ 6 : ℝ)
              have hle : exp (10 ^ 6 : ℝ) ≤ β := (Real.le_log_iff_exp_le hβ0).mp hAsm.hlog
              linarith only [this, hle]
            have h3 : (6 : ℝ) / β ^ 3 ≤ 1 := by
              rw [div_le_one (pow_pos hβ0 3)]
              calc (6 : ℝ) ≤ 2 ^ 3 := by norm_num
                _ ≤ β ^ 3 := pow_le_pow_left₀ zero_le_two hβ2 3
            exact hAsm.hA.2.trans h3
          have hxp : (x / 2) ^ (mMu K ν a (mZero K K' β ν).2.2.1 / a) ≤ x / 2 := by
            have hex : mMu K ν a (mZero K K' β ν).2.2.1 / a ≤ 1 := by
              rw [div_le_one ha]; linarith only [hAsm.hμ.2, hAsm.hμ.1]
            simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by linarith only [hx3] : 1 ≤ x / 2) hex
          have h2 : f x ≤ x / 2 := by
            calc f x ≤ hotA β (mZero K K' β ν).1 (mZero K K' β ν).2.1 * exp (-(P_b / 25)) *
                  (x / 2) ^ (mMu K ν a (mZero K K' β ν).2.2.1 / a) := h1
              _ ≤ 1 * 1 * (x / 2) := mul_le_mul (mul_le_mul hA1 he1 (exp_pos _).le zero_le_one) hxp
                  (rpow_nonneg (by linarith only [hx3]) _) (by norm_num)
              _ = x / 2 := by ring
          nlinarith only [h2, hPb1, hx]
  obtain ⟨hFa_dom, hFa_rep, hFa_pin_of⟩ := refCol_nice_and_pin_at ha hν0 hPb0 hChc0
    hAsm.ode (fun x hx => (hFa_pt x hx).1) (fun x hx => (hFa_pt x hx).2) hEf_hc hf0_poly
    hμpos.le (by rw [← hPμ]; nlinarith only [hμ1, hPb1])
  have hpin_Fa : R10.pinX ha ω P_b w' Fa = 1 := hFa_pin_of hhc_den_ne
  let δ_Fa : ℝ := C_δFa * T ^ 8 / P_b
  have hδFa0 : 0 ≤ δ_Fa := by positivity
  have hFa_approx : ∀ η ∈ Icc (-Z) Z,
      |(-(xof P_b innerC0 η * f' (xof P_b innerC0 η))) / P_b - (-fundY1 η)| ≤ δ_Fa ∧
      |(-(xof P_b innerC0 η * w' (xof P_b innerC0 η)) - 2) / P_b - fundY1 η| ≤ δ_Fa := by
    have hslope_bd : ∀ η, |η| ≤ Z + 1 →
        |f' (xof P_b innerC0 η)| ≤ 200 * P_b ∧ |w' (xof P_b innerC0 η)| ≤ 200 * P_b := by
      intro η hη
      have hc0 := innerC0_bounds
      have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
      have hx_ab : |xof P_b innerC0 η - 1| ≤ 1 / 2 := by
        have he : xof P_b innerC0 η - 1 = (η - innerC0) / P_b := by unfold xof; ring
        rw [he, abs_div, abs_of_pos hPb0, div_le_iff₀ hPb0]
        have := abs_sub η innerC0; linarith only [this, hη, hc2, hZP]
      have hx_lo : 1 / 2 ≤ xof P_b innerC0 η := by linarith only [(abs_le.mp hx_ab).1]
      have hx_hi : xof P_b innerC0 η ≤ 2 := by linarith only [(abs_le.mp hx_ab).2]
      obtain ⟨hxf1, hxw1⟩ := hFa_pt (xof P_b innerC0 η) (by linarith only [hx_lo])
      constructor
      · have h1 : (1 / 2) * |f' (xof P_b innerC0 η)| ≤ |xof P_b innerC0 η * f' (xof P_b innerC0 η)| := by
          rw [abs_mul, abs_of_pos (by linarith only [hx_lo] : 0 < xof P_b innerC0 η)]
          exact mul_le_mul_of_nonneg_right hx_lo (abs_nonneg _)
        nlinarith only [h1, hxf1, hx_hi, hPb0]
      · have h1 : (1 / 2) * |w' (xof P_b innerC0 η)| ≤ |xof P_b innerC0 η * w' (xof P_b innerC0 η)| := by
          rw [abs_mul, abs_of_pos (by linarith only [hx_lo] : 0 < xof P_b innerC0 η)]
          exact mul_le_mul_of_nonneg_right hx_lo (abs_nonneg _)
        have h2 := abs_sub (xof P_b innerC0 η * w' (xof P_b innerC0 η) + 2) 2
        simp only [add_sub_cancel_right, abs_two] at h2
        nlinarith only [h1, h2, hxw1, hx_hi, hPb1]
    let δ0 : ℝ := 512 * (3 * 10 ^ 9 + 13) * T ^ 2 / P_b
    have hsum0 : |w' (xof P_b innerC0 0) / P_b + f' (xof P_b innerC0 0) / P_b| ≤ δ0 := by
      have hx0_lo : aEll β (mZero K K' β ν) < xof P_b innerC0 0 := by
        have h1 : innerC0 + P_b * (xof P_b innerC0 0 - 1) = 0 := by unfold xof; field_simp [hPb0.ne']; ring
        have h2 : innerC0 + P_b * (aEll β (mZero K K' β ν) - 1) < innerC0 + P_b * (xof P_b innerC0 0 - 1) := by
          rw [h1, hAsm.hηℓ]; unfold cutZ; linarith only [hAsm.hlog]
        nlinarith only [h2, hPb0]
      have hx0_hi : xof P_b innerC0 0 ≤ aR β (mZero K K' β ν) := by
        have h1 : innerC0 + P_b * (xof P_b innerC0 0 - 1) = 0 := by unfold xof; field_simp [hPb0.ne']; ring
        have h2 : innerC0 + P_b * (xof P_b innerC0 0 - 1) ≤ innerC0 + P_b * (aR β (mZero K K' β ν) - 1) := by
          rw [h1, hAsm.hηR]; unfold cutZ; linarith only [hAsm.hlog]
        nlinarith only [h2, hPb0]
      have hmD := hRel.midD' (xof P_b innerC0 0) hx0_lo hx0_hi
      have hcz0 : 0 < cutZ β := by unfold cutZ; linarith only [hAsm.hlog]
      rw [← add_div, abs_div, abs_of_pos hPb0, div_le_iff₀ hPb0]
      calc |w' (xof P_b innerC0 0) + f' (xof P_b innerC0 0)|
          ≤ P_b * ((3 * 10 ^ 9 + 13) * zEps a P_b (cutZ β) / cutZ β) := hmD
        _ ≤ P_b * ((3 * 10 ^ 9 + 13) * (32 * (2 * cutZ β ^ 2 / β)) / cutZ β) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (hAsm.hzEps.trans (mul_le_mul_of_nonneg_left hAsm.hεβ (by norm_num))) (by positivity)) hcz0.le) hPb0.le
        _ = (3 * 10 ^ 9 + 13) * 64 * (P_b / β) * cutZ β := by field_simp [hcz0.ne', hβ0.ne']; ring
        _ ≤ (3 * 10 ^ 9 + 13) * 64 * (2 * a) * (4 * a) := by
            have hPβ2 : P_b / β ≤ 2 * a := (div_le_iff₀ hβ0).mpr (by linarith only [hPb_le_2βa])
            exact mul_le_mul (mul_le_mul_of_nonneg_left hPβ2 (by positivity)) hcutZ_le_4a hcz0.le (by positivity)
        _ = 512 * (3 * 10 ^ 9 + 13) * a ^ 2 := by ring
        _ ≤ 512 * (3 * 10 ^ 9 + 13) * T ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le haT 2) (by positivity)
        _ = δ0 * P_b := by simp only [δ0]; field_simp [hPb0.ne']
    have hraw := refCol_strip_approx_at ha hν1 hPb1 hZ0 hδb0 (by positivity) hZP
      hAsm.ode hμpos.le (by rw [← hPμ]; exact hμ1) hprof_b_full hslope_bd hsum0
    intro η hη
    obtain ⟨hr1, hr2⟩ := hraw η hη
    have h1P2 : (1 : ℝ) / P_b ^ 2 ≤ 1 / P_b :=
      div_le_div_of_nonneg_left zero_le_one hPb0 (by nlinarith only [hPb1])
    have hZ2d : Z + 2 + δ_b ≤ C_Z * T := by linarith only [hZ_le_CZ, hδb1]
    have hM2_le : 800 * a / P_b + (3 / 2 + Z + 2 + δ_b) * δ_b + 2 * (Z + 2 + δ_b) / P_b ^ 2 ≤
        (800 + (3 / 2 + C_Z) * C_δb + 2 * C_Z) * T ^ 8 / P_b := by
      have t1 : 800 * a / P_b ≤ 800 * T ^ 8 / P_b :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (haT.trans (le_self_pow₀ ha1 (by norm_num))) (by norm_num)) hPb0.le
      have t2 : (3 / 2 + Z + 2 + δ_b) * δ_b ≤ (3 / 2 + C_Z) * C_δb * T ^ 8 / P_b := by
        have hcoef : 3 / 2 + Z + 2 + δ_b ≤ (3 / 2 + C_Z) * T := by
          have : 3 / 2 + Z + 2 + δ_b ≤ 3 / 2 * T + C_Z * T := by nlinarith only [hZ2d, ha1]
          linarith only [this]
        calc (3 / 2 + Z + 2 + δ_b) * (C_δb * T ^ 7 / P_b)
            ≤ ((3 / 2 + C_Z) * T) * (C_δb * T ^ 7 / P_b) :=
              mul_le_mul_of_nonneg_right hcoef hδb0
          _ = (3 / 2 + C_Z) * C_δb * T ^ 8 / P_b := by ring
      have t3 : 2 * (Z + 2 + δ_b) / P_b ^ 2 ≤ 2 * C_Z * T ^ 8 / P_b := by
        have hT1 : T ≤ T ^ 8 := le_self_pow₀ ha1 (by norm_num)
        calc 2 * (Z + 2 + δ_b) / P_b ^ 2 = (2 * (Z + 2 + δ_b)) * (1 / P_b ^ 2) := by ring
          _ ≤ (2 * C_Z * T) * (1 / P_b) := mul_le_mul (by linarith only [hZ2d]) h1P2 (by positivity) (by positivity)
          _ ≤ (2 * C_Z * T ^ 8) * (1 / P_b) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT1 (by positivity)) (by positivity)
          _ = 2 * C_Z * T ^ 8 / P_b := by ring
      exact (add_le_add (add_le_add t1 t2) t3).trans_eq (by ring)
    have hMsum_le : Z * (1200 * a / P_b + 2 * a / P_b ^ 2 + 2 * (Z + 2 + δ_b) / P_b ^ 2) ≤
        C_Z * (1200 + 2 + 2 * C_Z) * T ^ 8 / P_b := by
      have hs : 1200 * a / P_b + 2 * a / P_b ^ 2 + 2 * (Z + 2 + δ_b) / P_b ^ 2 ≤
          (1200 + 2 + 2 * C_Z) * T / P_b := by
        have s1 : 1200 * a / P_b ≤ 1200 * T / P_b :=
          div_le_div_of_nonneg_right (by linarith only [haT]) hPb0.le
        have s2 : 2 * a / P_b ^ 2 ≤ 2 * T / P_b := by
          calc 2 * a / P_b ^ 2 = (2 * a) * (1 / P_b ^ 2) := by ring
            _ ≤ (2 * T) * (1 / P_b) := mul_le_mul (by linarith only [haT]) h1P2 (by positivity) (by positivity)
            _ = 2 * T / P_b := by ring
        have s3 : 2 * (Z + 2 + δ_b) / P_b ^ 2 ≤ 2 * C_Z * T / P_b := by
          calc 2 * (Z + 2 + δ_b) / P_b ^ 2 = (2 * (Z + 2 + δ_b)) * (1 / P_b ^ 2) := by ring
            _ ≤ (2 * (C_Z * T)) * (1 / P_b) := mul_le_mul (by linarith only [hZ2d]) h1P2 (by positivity) (by positivity)
            _ = 2 * C_Z * T / P_b := by ring
        exact (add_le_add (add_le_add s1 s2) s3).trans_eq (by ring)
      have hT2 : T ^ 2 ≤ T ^ 8 := pow_le_pow_right₀ ha1 (by norm_num)
      calc Z * (1200 * a / P_b + 2 * a / P_b ^ 2 + 2 * (Z + 2 + δ_b) / P_b ^ 2)
          ≤ (C_Z * T) * ((1200 + 2 + 2 * C_Z) * T / P_b) :=
            mul_le_mul (by linarith only [hZ_le_CZ]) hs (by positivity) (by positivity)
        _ = C_Z * (1200 + 2 + 2 * C_Z) * T ^ 2 / P_b := by ring
        _ ≤ C_Z * (1200 + 2 + 2 * C_Z) * T ^ 8 / P_b :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT2 (by positivity)) hPb0.le
    have htot : (2 * δ_b + (800 * a / P_b + (3 / 2 + Z + 2 + δ_b) * δ_b + 2 * (Z + 2 + δ_b) / P_b ^ 2)) +
        (δ0 + Z * (1200 * a / P_b + 2 * a / P_b ^ 2 + 2 * (Z + 2 + δ_b) / P_b ^ 2)) +
        200 * (Z + 2) / P_b + 2 / P_b ≤ δ_Fa := by
      have p1 : 2 * δ_b ≤ 2 * C_δb * T ^ 8 / P_b := by
        have hT78 : T ^ 7 ≤ T ^ 8 := pow_le_pow_right₀ ha1 (by norm_num)
        simp only [δ_b]; rw [show 2 * (C_δb * T ^ 7 / P_b) = 2 * C_δb * T ^ 7 / P_b by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT78 (by positivity)) hPb0.le
      have p2 : δ0 ≤ 512 * (3 * 10 ^ 9 + 13) * T ^ 8 / P_b := by
        simp only [δ0]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ ha1 (by norm_num)) (by positivity)) hPb0.le
      have p3 : 200 * (Z + 2) / P_b ≤ 200 * C_Z * T ^ 8 / P_b := by
        refine div_le_div_of_nonneg_right ?_ hPb0.le
        calc 200 * (Z + 2) ≤ 200 * (C_Z * T) := by linarith only [hZ_le_CZ]
          _ = 200 * C_Z * T := by ring
          _ ≤ 200 * C_Z * T ^ 8 := mul_le_mul_of_nonneg_left (le_self_pow₀ ha1 (by norm_num)) (by positivity)
      have p4 : 2 / P_b ≤ 2 * T ^ 8 / P_b :=
        div_le_div_of_nonneg_right (by have := one_le_pow₀ ha1 (n := 8); linarith only [this]) hPb0.le
      have hsum := add_le_add (add_le_add (add_le_add (add_le_add p1 hM2_le) (add_le_add p2 hMsum_le)) p3) p4
      exact hsum.trans_eq (by simp only [δ_Fa]; rw [hCδFa_eq]; ring)
    exact ⟨hr1.trans (by
      have hnn : 0 ≤ δ0 + Z * (1200 * a / P_b + 2 * a / P_b ^ 2 + 2 * (Z + 2 + δ_b) / P_b ^ 2) := by positivity
      have hnn2 : 0 ≤ 2 / P_b := by positivity
      linarith only [htot, hnn, hnn2]), hr2.trans htot⟩
  have hFa_X : ‖Fa.1‖ ≤ C_Fa * P_b := by
    have hae_g : (fun x => ‖(Fa.1 : ℝ → ℂ) x‖ ^ 2) =ᵐ[ouMeasure a] fun x => (x * f' x) ^ 2 := by
      filter_upwards [(ouRep_spec ha hFa_dom.1).2.1,
        (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)] with x hx h0
      rw [hx, (hFa_rep x (mem_Ioi.mp h0).le).1, Complex.norm_real, Real.norm_eq_abs, abs_neg, sq_abs]
    have hnorm_eq : ‖Fa.1‖ ^ 2 = ∫ x in Ioi (0 : ℝ), (x * f' x) ^ 2 * gw a x := by
      rw [norm_sq_eq_integral, integral_congr_ae hae_g, integral_ouMeasure a]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      rw [ouW_eq_gw_canon, smul_eq_mul, mul_comm]
    have hI_1 : IntegrableOn (fun x => (x * f' x) ^ 2 * gw a x) (Ioi 0) := by
      have hm := Lp.memLp Fa.1
      have hsq := ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm).congr hae_g
      unfold ouMeasure at hsq
      rw [integrable_withDensity_iff (measurable_ouDensity a)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hsq
      refine IntegrableOn.congr_fun hsq (fun x _ => ?_) measurableSet_Ioi
      rw [ENNReal.toReal_ofReal (ouW_pos a x).le, ouW_eq_gw_canon, mul_comm]
    have hmono : ∫ x in Ioi (0 : ℝ), (x * f' x) ^ 2 * gw a x ≤
        ∫ x in Ioi (0 : ℝ), ((x * f' x) ^ 2 + (x * w' x + 2) ^ 2) * gw a x :=
      setIntegral_mono_on hI_1 hFa_I measurableSet_Ioi fun x _ =>
        mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (x * w' x + 2)]) (gw_pos a x).le
    calc ‖Fa.1‖ = √(‖Fa.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(∫ x in Ioi (0 : ℝ), ((x * f' x) ^ 2 + (x * w' x + 2) ^ 2) * gw a x) := by
          rw [hnorm_eq]; exact Real.sqrt_le_sqrt hmono
      _ ≤ C_Fa_X * P_b := hFa_L2
      _ ≤ C_Fa * P_b := mul_le_mul_of_nonneg_right (le_max_left _ _) hPb0.le
  have hFa_strip : ∀ x ∈ R10.obsStrip P_b M,
      ‖ouRep ha Fa.1 x‖ ≤ C_Fa * P_b ∧ ‖ouRep ha Fa.2 x‖ ≤ C_Fa * P_b := fun x hx => by
    obtain ⟨h1, h2⟩ := hhc_Fa_strip x hx.1 hx.2
    rw [(hFa_rep x hx.1).1, (hFa_rep x hx.1).2, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hPb0.le),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hPb0.le)⟩
  have hFa_se : a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ ≤ C_hc * P_b := by
    have hae_se : (fun x => ‖((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1 : ℝ → ℂ) x‖ ^ 2)
        =ᵐ[ouMeasure a] fun x => (√(exp (w x)) * -(x * f' x)) ^ 2 := by
      filter_upwards [(Pr.SE).op_ae Fa.1, (ouRep_spec ha hFa_dom.1).2.1,
        (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)] with x h1 h2 h0
      have hx0 : 0 ≤ x := (mem_Ioi.mp h0).le
      rw [h1, h2, (hFa_rep x hx0).1, norm_mul, mul_pow]
      change ‖((√(Pr.E x) : ℝ) : ℂ)‖ ^ 2 * ‖((-(x * f' x) : ℝ) : ℂ)‖ ^ 2 = _
      rw [hEw x hx0, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, mul_pow]
    have hnorm_eq : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ ^ 2 =
        ∫ x in Ioi (0 : ℝ), (√(exp (w x)) * -(x * f' x)) ^ 2 * gw a x := by
      rw [norm_sq_eq_integral, integral_congr_ae hae_se, integral_ouMeasure a]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      rw [ouW_eq_gw_canon, smul_eq_mul, mul_comm]
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_eq]
    exact hhc_se
  have haR_lt_xp : aR β (mZero K K' β ν) < xof P_b innerC0 Z := by
    have h1 : innerC0 + P_b * (xof P_b innerC0 Z - 1) = Z := by unfold xof; field_simp [hPb0.ne']; ring
    have hcz : cutZ β < Z := by
      have hlb : log β ≤ log P_b := Real.log_le_log hβ0 hβ_le_Pb
      unfold cutZ; simp only [Z]; nlinarith only [hlb, hKh_3000, hlogPb10]
    have h2 : innerC0 + P_b * (aR β (mZero K K' β ν) - 1) < innerC0 + P_b * (xof P_b innerC0 Z - 1) := by
      rw [hAsm.hηR, h1]; exact hcz
    nlinarith only [h2, hPb0]
  have hFa_hot : ∀ x ≥ xof P_b innerC0 Z, Pr.E x * (x * f' x) ^ 2 ≤ 1 := by
    intro x hx
    have hxR : aR β (mZero K K' β ν) < x := lt_of_lt_of_le haR_lt_xp hx
    have hx1 : 1 ≤ x := hAsm.hR1.trans hxR.le
    have hx0 : 0 ≤ x := by linarith only [hx1]
    have hxf := (hAsm.hot_deriv hRel hxR).1
    have hE_hi : exp (w x) ≤ 6 * P_b ^ 2 / x ^ 2 := (hAsm.hotE x hxR.le).2
    have hA1 : hotA β (mZero K K' β ν).1 (mZero K K' β ν).2.1 ≤ 1 := by
      have hβ2 : 2 ≤ β := by
        have := Real.add_one_le_exp (10 ^ 6 : ℝ)
        have hle : exp (10 ^ 6 : ℝ) ≤ β := (Real.le_log_iff_exp_le hβ0).mp hAsm.hlog
        linarith only [this, hle]
      have h3 : (6 : ℝ) / β ^ 3 ≤ 1 := by
        rw [div_le_one (pow_pos hβ0 3)]
        calc (6 : ℝ) ≤ 2 ^ 3 := by norm_num
          _ ≤ β ^ 3 := pow_le_pow_left₀ zero_le_two hβ2 3
      exact hAsm.hA.2.trans h3
    rw [hEw x hx0]
    rcases le_or_gt x 2 with hx2 | hx2
    · have h1 := hAsm.hotf12 x ⟨hxR, hx2⟩
      have hdx : (Z - cutZ β) / P_b ≤ x - aR β (mZero K K' β ν) := by
        have hxa : xof P_b innerC0 Z - aR β (mZero K K' β ν) = (Z - cutZ β) / P_b := by
          have h1' : aR β (mZero K K' β ν) - 1 = (cutZ β - innerC0) / P_b := by
            have := hAsm.hηR; field_simp [hPb0.ne']; linarith only [this]
          have h2' : xof P_b innerC0 Z - aR β (mZero K K' β ν) =
              (Z - innerC0) / P_b - (aR β (mZero K K' β ν) - 1) := by unfold xof; ring
          rw [h2', h1']; ring
        linarith only [hxa, hx]
      have hZ_cz : 2000 * log P_b ≤ Z - cutZ β := by
        have hlb : log β ≤ log P_b := Real.log_le_log hβ0 hβ_le_Pb
        unfold cutZ; simp only [Z]; nlinarith only [hlb, hKh_3000, hlogPb10]
      have hexp : exp (-(P_b * (x - aR β (mZero K K' β ν)) / 20)) ≤ P_b ^ (-(100 : ℝ)) := by
        rw [← exp_neg_mul_log_eq_rpow hPb0]
        apply exp_le_exp.mpr
        have h2 : 2000 * log P_b ≤ P_b * (x - aR β (mZero K K' β ν)) := by
          have := mul_le_mul_of_nonneg_left hdx hPb0.le
          rw [mul_div_cancel₀ _ hPb0.ne'] at this; exact hZ_cz.trans this
        linarith only [h2]
      have hfx : f x ≤ P_b ^ (-(100 : ℝ)) :=
        h1.trans ((mul_le_mul_of_nonneg_right hA1 (exp_pos _).le).trans (by rw [one_mul]; exact hexp))
      have hxf2 : (x * f' x) ^ 2 ≤ 25 * P_b ^ 2 * P_b ^ (-(200 : ℝ)) := by
        have h2 : |x * f' x| ≤ 5 * P_b * P_b ^ (-(100 : ℝ)) :=
          hxf.trans (mul_le_mul_of_nonneg_left hfx (by positivity))
        have h3 : (x * f' x) ^ 2 ≤ (5 * P_b * P_b ^ (-(100 : ℝ))) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        refine h3.trans_eq ?_
        have hp : (P_b ^ (-(100 : ℝ))) ^ 2 = P_b ^ (-(200 : ℝ)) := by
          rw [← rpow_natCast _ 2, ← rpow_mul hPb0.le]; congr 1; push_cast; ring
        rw [mul_pow, mul_pow, hp]; ring
      have hE_hi1 : exp (w x) ≤ 6 * P_b ^ 2 :=
        hE_hi.trans (div_le_self (by positivity) (one_le_pow₀ hx1))
      have hP4 : P_b ^ 4 * P_b ^ (-(200 : ℝ)) ≤ P_b ^ (-(1 : ℝ)) := by
        rw [← rpow_natCast P_b 4, ← rpow_add hPb0]
        exact rpow_le_rpow_of_exponent_le hPb1 (by norm_num)
      calc exp (w x) * (x * f' x) ^ 2
          ≤ (6 * P_b ^ 2) * (25 * P_b ^ 2 * P_b ^ (-(200 : ℝ))) :=
            mul_le_mul hE_hi1 hxf2 (sq_nonneg _) (by positivity)
        _ = 150 * (P_b ^ 4 * P_b ^ (-(200 : ℝ))) := by ring
        _ ≤ 150 * P_b ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_left hP4 (by norm_num)
        _ ≤ 1 := by rw [rpow_neg_one, ← div_eq_mul_inv, div_le_one hPb0]; linarith only [hPb8]
    · have h1 := hAsm.hotf2 x hx2.le
      have hxp : (x / 2) ^ (mMu K ν a (mZero K K' β ν).2.2.1 / a) ≤ x / 2 := by
        have hex : mMu K ν a (mZero K K' β ν).2.2.1 / a ≤ 1 := by
          rw [div_le_one ha]; linarith only [hAsm.hμ.2, hAsm.hμ.1]
        simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by linarith only [hx2] : 1 ≤ x / 2) hex
      have hfx : f x ≤ exp (-(P_b / 25)) * (x / 2) :=
        h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hA1 (exp_pos _).le |>.trans_eq (one_mul _)) hxp
          (rpow_nonneg (by linarith only [hx2]) _) (exp_pos _).le)
      have hxf2 : (x * f' x) ^ 2 ≤ 25 * P_b ^ 2 * exp (-(2 * P_b / 25)) * (x ^ 2 / 4) := by
        have h2 : |x * f' x| ≤ 5 * P_b * (exp (-(P_b / 25)) * (x / 2)) :=
          hxf.trans (mul_le_mul_of_nonneg_left hfx (by positivity))
        have h3 : (x * f' x) ^ 2 ≤ (5 * P_b * (exp (-(P_b / 25)) * (x / 2))) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        refine h3.trans_eq ?_
        have he2 : exp (-(P_b / 25)) ^ 2 = exp (-(2 * P_b / 25)) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [mul_pow, mul_pow, mul_pow, he2]; ring
      have hexp_inv : 150 * P_b ^ 4 * exp (-(2 * P_b / 25)) ≤ 1 := by
        have h6 := Real.pow_div_factorial_le_exp (2 * P_b / 25) (by positivity) 6
        have hfac6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
        rw [hfac6] at h6
        have hge : 150 * P_b ^ 4 ≤ exp (2 * P_b / 25) := by
          refine le_trans ?_ h6
          have hP2 : (10 : ℝ) ^ 16 ≤ P_b ^ 2 := by
            calc (10 : ℝ) ^ 16 = (10 ^ 8) ^ 2 := by norm_num
              _ ≤ P_b ^ 2 := pow_le_pow_left₀ (by positivity) hPb8 2
          have hrew : (2 * P_b / 25) ^ 6 / 720 = (64 / (720 * 25 ^ 6)) * P_b ^ 2 * P_b ^ 4 := by ring
          rw [hrew]
          have hc : (150 : ℝ) ≤ (64 / (720 * 25 ^ 6)) * P_b ^ 2 := by nlinarith only [hP2]
          exact mul_le_mul_of_nonneg_right hc (pow_nonneg hPb0.le 4)
        rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]; exact hge
      calc exp (w x) * (x * f' x) ^ 2
          ≤ (6 * P_b ^ 2 / x ^ 2) * (25 * P_b ^ 2 * exp (-(2 * P_b / 25)) * (x ^ 2 / 4)) :=
            mul_le_mul hE_hi hxf2 (sq_nonneg _) (by positivity)
        _ = (150 * P_b ^ 4 * exp (-(2 * P_b / 25))) / 4 := by field_simp [show x ≠ 0 by linarith only [hx1]]; ring
        _ ≤ 1 := by linarith only [hexp_inv]
  obtain ⟨hP_xc_diff, hP_C1, hP_C2, hP_C3⟩ := hA₁ a hA1_a Ps hDir.hPa.1 hDir.hPa.2
  rw [← hT_eq] at hP_C1 hP_C2 hP_C3
  have hlamS_P : |lamS| ≤ (C_lam_c * T ^ 4) / Ps := by
    have h1 := (abs_le.mp hlamS_asymp).1
    have h2 : -(lamS * ((1 - ν) * Ps / a ^ 4)) ≤ 3 / 2 := by linarith only [h1]
    have h3 : (-lamS) * ((1 - ν) * Ps / a ^ 4) ≤ 3 / 2 := by linarith only [h2]
    rw [abs_of_neg hlamS_neg, le_div_iff₀ hPs0]
    have h4 : (-lamS) * Ps ≤ 2 / (1 - ν) * a ^ 4 := by
      have hm := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ a ^ 4 / (1 - ν))
      have he : (-lamS) * ((1 - ν) * Ps / a ^ 4) * (a ^ 4 / (1 - ν)) = (-lamS) * Ps := by
        field_simp [h1mν.ne', ha.ne']
      rw [he] at hm
      have hr : 3 / 2 * (a ^ 4 / (1 - ν)) ≤ 2 / (1 - ν) * a ^ 4 := by
        rw [show 3 / 2 * (a ^ 4 / (1 - ν)) = (3 / 2) * (a ^ 4 / (1 - ν)) by ring,
          show 2 / (1 - ν) * a ^ 4 = 2 * (a ^ 4 / (1 - ν)) by ring]
        nlinarith only [div_pos (pow_pos ha 4) h1mν]
      exact hm.trans hr
    have ha4 : a ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ ha.le haT 4
    have hC : 2 / (1 - ν) ≤ C_lam_c := by simp only [C_lam_c]; linarith only [le_max_right pocketN0 0]
    exact h4.trans (mul_le_mul hC ha4 (pow_nonneg ha.le 4) hClamc0)
  have hlamA_P : |lamA| ≤ (C_lam_c * T ^ 4) / Ps := by
    have h1 : |lamA| ≤ 12 * max pocketN0 0 * a ^ 2 / Ps :=
      hlamA_lt.le.trans (hra_Ps.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left pocketN0 0) (by norm_num)) (sq_nonneg a)) hPs0.le))
    have ha2 : a ^ 2 ≤ T ^ 4 :=
      (pow_le_pow_left₀ ha.le haT 2).trans (pow_le_pow_right₀ ha1 (by norm_num))
    have hC : 12 * max pocketN0 0 ≤ C_lam_c := by simp only [C_lam_c]; linarith only [div_pos two_pos h1mν]
    exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul hC ha2 (sq_nonneg a) hClamc0) hPs0.le)
  have hP_W_err : 8 * 14400 * Cq * ((2 * N_col + 2 * N_D) * T ^ 17) * Ps ^ (-(95 : ℝ)) ≤ 1 := by
    have hp17 : T ^ 17 ≤ T ^ 22 := pow_le_pow_right₀ ha1 (by norm_num)
    have hc : 8 * 14400 * Cq * (2 * N_col + 2 * N_D) ≤ C₁_thr := by
      have : 8 * 14400 * Cq * (2 * N_col + 2 * N_D) ≤ 8 * 10 ^ 5 * Cq * (2 * N_col + 2 * N_D) := by
        have hnn : 0 ≤ Cq * (2 * N_col + 2 * N_D) := by positivity
        linarith only [hnn]
      exact this.trans (le_max_left _ _)
    calc 8 * 14400 * Cq * ((2 * N_col + 2 * N_D) * T ^ 17) * Ps ^ (-(95 : ℝ))
        = (8 * 14400 * Cq * (2 * N_col + 2 * N_D)) * T ^ 17 * Ps ^ (-(95 : ℝ)) := by ring
      _ ≤ C₁_thr * T ^ 22 * Ps ^ (-(95 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hc hp17 (by positivity) (by positivity))
            (rpow_nonneg hPs0.le _)
      _ ≤ 1 := hP_C1
  have hP_W_nat : 8 * 10 ^ 5 * Cq * ((2 * N_col + 2 * N_D) * T ^ 17) * Ps ^ (-(95 : ℝ)) ≤ 1 := by
    have hp17 : T ^ 17 ≤ T ^ 22 := pow_le_pow_right₀ ha1 (by norm_num)
    calc 8 * 10 ^ 5 * Cq * ((2 * N_col + 2 * N_D) * T ^ 17) * Ps ^ (-(95 : ℝ))
        = (8 * 10 ^ 5 * Cq * (2 * N_col + 2 * N_D)) * T ^ 17 * Ps ^ (-(95 : ℝ)) := by ring
      _ ≤ C₁_thr * T ^ 22 * Ps ^ (-(95 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) hp17 (by positivity) (by positivity))
            (rpow_nonneg hPs0.le _)
      _ ≤ 1 := hP_C1
  have hP_b_small_aux : ∀ {lam : ℝ}, |lam| ≤ (C_lam_c * T ^ 4) / Ps →
      (|lam| + Pr.μ) / (2 * a) * (4 * a + 3) ≤ 1 / 24 := by
    intro lam hlamP
    have hμP : Pr.μ ≤ 10 ^ 5 * T ^ 6 / Ps := by
      have h1 := hDir.hμ.2
      have hL1 : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith only [hν2]
      have hP1v : Ps ^ (-(1 / ν)) ≤ Ps⁻¹ := by
        rw [← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le hP1 (by linarith only [hL1])
      have ha6 : a ^ 6 ≤ T ^ 6 := pow_le_pow_left₀ ha.le haT 6
      calc Pr.μ ≤ 10 ^ 5 * a ^ 6 * Ps⁻¹ := h1.trans (mul_le_mul_of_nonneg_left hP1v (by positivity))
        _ ≤ 10 ^ 5 * T ^ 6 / Ps := by
            rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha6 (by norm_num))
              (inv_nonneg.mpr hPs0.le)
    have h4a : (4 * a + 3) / (2 * a) ≤ 5 := by rw [div_le_iff₀ (by positivity)]; linarith only [ha800]
    have hsum : |lam| + Pr.μ ≤ (C_lam_c + 10 ^ 5) * T ^ 22 / Ps := by
      have h1 := hlamP.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num : 4 ≤ 22)) hClamc0) hPs0.le)
      have h2 := hμP.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num : 6 ≤ 22)) (by norm_num)) hPs0.le)
      exact (add_le_add h1 h2).trans_eq (by ring)
    calc (|lam| + Pr.μ) / (2 * a) * (4 * a + 3) = (|lam| + Pr.μ) * ((4 * a + 3) / (2 * a)) := by ring
      _ ≤ ((C_lam_c + 10 ^ 5) * T ^ 22 / Ps) * 5 := mul_le_mul hsum h4a (by positivity) (by positivity)
      _ = C₂_thr * T ^ 22 / Ps := by simp only [C₂_thr]; ring
      _ ≤ 1 / 24 := hP_C2
  have hmode_S : 4 ≤ |(lamS - Pr.μ) / (2 * a)| * kumG (a * stripX Ps (-(100 * log Ps)) ^ 2 / (2 * ν)) := by
    have hxc0 : 0 ≤ stripX Ps (-(100 * log Ps)) := (xi_minus_facts hDir).1
    have hxc1 : stripX Ps (-(100 * log Ps)) ≤ 1 := (xi_minus_le_one hDir).1
    have hdiff_sc : a / (2 * ν) - a * stripX Ps (-(100 * log Ps)) ^ 2 / (2 * ν) ≤ 1 := by
      have hc0 := innerC0_bounds
      have h1mx : 1 - stripX Ps (-(100 * log Ps)) ≤ (100 * log Ps + 2) / Ps := by
        have hxeq : 1 - stripX Ps (-(100 * log Ps)) = (100 * log Ps + innerC0) / Ps := by unfold stripX; ring
        rw [hxeq]; exact div_le_div_of_nonneg_right (by linarith only [hc0.2]) hPs0.le
      have h1mx2 : 1 - stripX Ps (-(100 * log Ps)) ^ 2 ≤ (200 * log Ps + 4) / Ps := by
        have : 1 - stripX Ps (-(100 * log Ps)) ^ 2 =
            (1 + stripX Ps (-(100 * log Ps))) * (1 - stripX Ps (-(100 * log Ps))) := by ring
        rw [this]
        calc (1 + stripX Ps (-(100 * log Ps))) * (1 - stripX Ps (-(100 * log Ps)))
            ≤ 2 * ((100 * log Ps + 2) / Ps) :=
              mul_le_mul (by linarith only [hxc1]) h1mx (by linarith only [hxc1]) (by norm_num)
          _ = (200 * log Ps + 4) / Ps := by ring
      have heq : a / (2 * ν) - a * stripX Ps (-(100 * log Ps)) ^ 2 / (2 * ν) =
          a * (1 - stripX Ps (-(100 * log Ps)) ^ 2) / (2 * ν) := by ring
      rw [heq, div_le_one (by positivity)]
      calc a * (1 - stripX Ps (-(100 * log Ps)) ^ 2)
          ≤ a * ((200 * log Ps + 4) / Ps) := mul_le_mul_of_nonneg_left h1mx2 ha.le
        _ = a * (200 * log Ps + 4) / Ps := by ring
        _ ≤ ν := by rw [div_le_iff₀ hPs0]; exact hP_xc_diff
        _ ≤ 2 * ν := by linarith only [hν0]
    obtain ⟨hμG_lo, _⟩ := kumG_sc_bounds ha800 hν1 hν2 hP1 hxc0 hxc1 hDir.hm1.1 hDir.hm1.2
      hDir.hμ.1 hDir.hμ.2 hdiff_sc
    have hlamS_lo : a ^ 4 / (2 * Ps) ≤ |lamS| := by
      have h1 := (abs_le.mp hlamS_asymp).2
      have h2 : (1 / 2 : ℝ) ≤ -lamS * ((1 - ν) * Ps / a ^ 4) := by linarith only [h1]
      rw [abs_of_neg hlamS_neg]
      have h4 : -lamS * ((1 - ν) * Ps / a ^ 4) ≤ (-lamS) * (Ps / a ^ 4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by nlinarith only [hν0, hPs0]) (by positivity))
          (by linarith only [hlamS_neg])
      have h5 : 1 / 2 ≤ (-lamS) * (Ps / a ^ 4) := h2.trans h4
      rw [div_le_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 2 * a ^ 4)
      have he : (-lamS) * (Ps / a ^ 4) * (2 * a ^ 4) = (-lamS) * (2 * Ps) := by field_simp [ha.ne']
      rw [he] at hm; linarith only [hm]
    have hb_lo : a ^ 3 / (4 * Ps) ≤ |(lamS - Pr.μ) / (2 * a)| := by
      rw [abs_div, abs_of_pos (by linarith only [ha] : 0 < 2 * a), abs_of_neg (by linarith only [hlamS_neg, hμ0])]
      have h1 : |lamS| ≤ -(lamS - Pr.μ) := by rw [abs_of_neg hlamS_neg]; linarith only [hμ0]
      calc a ^ 3 / (4 * Ps) = (a ^ 4 / (2 * Ps)) / (2 * a) := by field_simp [ha.ne', hPs0.ne']; ring
        _ ≤ -(lamS - Pr.μ) / (2 * a) := div_le_div_of_nonneg_right (hlamS_lo.trans h1) (by positivity)
    have hG_lo : Ps ^ (1 / ν) / (10 ^ 17 * a ^ 11) ≤ kumG (a * stripX Ps (-(100 * log Ps)) ^ 2 / (2 * ν)) := by
      have h1 : 1 / (10 ^ 12 * a ^ 5) / Pr.μ ≤ kumG (a * stripX Ps (-(100 * log Ps)) ^ 2 / (2 * ν)) := by
        rw [div_le_iff₀ hμ0, mul_comm (kumG _)]; exact hμG_lo
      have h2 : Ps ^ (1 / ν) / (10 ^ 17 * a ^ 11) ≤ 1 / (10 ^ 12 * a ^ 5) / Pr.μ := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hPinv : Ps ^ (1 / ν) * Ps ^ (-(1 / ν)) = 1 := by
          rw [rpow_neg hPs0.le, mul_inv_cancel₀ (rpow_pos_of_pos hPs0 _).ne']
        calc Ps ^ (1 / ν) * (10 ^ 12 * a ^ 5 * Pr.μ)
            ≤ Ps ^ (1 / ν) * (10 ^ 12 * a ^ 5 * (10 ^ 5 * a ^ 6 * Ps ^ (-(1 / ν)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDir.hμ.2 (by positivity))
                (rpow_nonneg hPs0.le _)
          _ = 1 * (10 ^ 17 * a ^ 11) * (Ps ^ (1 / ν) * Ps ^ (-(1 / ν))) := by ring
          _ = 1 * (10 ^ 17 * a ^ 11) := by rw [hPinv, mul_one]
      exact h2.trans h1
    have hPsub : Ps ^ (1 / ν) / Ps = Ps ^ (1 / ν - 1) := by rw [rpow_sub hPs0, rpow_one]
    have ha8 : a ^ 8 ≤ T ^ 15 := (pow_le_pow_left₀ ha.le haT 8).trans (pow_le_pow_right₀ ha1 (by norm_num))
    calc (4 : ℝ) ≤ Ps ^ (1 / ν - 1) / (4 * 10 ^ 17 * a ^ 8) := by
          rw [le_div_iff₀ (by positivity)]
          calc 4 * (4 * 10 ^ 17 * a ^ 8) = C₃_thr * a ^ 8 := by simp only [C₃_thr]; ring
            _ ≤ C₃_thr * T ^ 15 := mul_le_mul_of_nonneg_left ha8 (by positivity)
            _ ≤ Ps ^ (1 / ν - 1) := hP_C3.1
      _ = (a ^ 3 / (4 * Ps)) * (Ps ^ (1 / ν) / (10 ^ 17 * a ^ 11)) := by
          rw [← hPsub]; field_simp [ha.ne', hPs0.ne']
      _ ≤ |(lamS - Pr.μ) / (2 * a)| * kumG (a * stripX Ps (-(100 * log Ps)) ^ 2 / (2 * ν)) :=
          mul_le_mul hb_lo hG_lo (by positivity) (abs_nonneg _)
  have hmode_A : |(ouRep ha (φA : H2 a).1 0).re * ((lamA - Pr.μ) / (2 * a))| ≤ B_cb * T ^ 22 * Pr.μ := by
    rw [hφA0, Complex.one_re, one_mul, abs_div, abs_of_pos (by linarith only [ha] : 0 < 2 * a)]
    have h2a : 1 ≤ 2 * a := by linarith only [ha800]
    have hp21 : T ^ 21 ≤ T ^ 22 := pow_le_pow_right₀ ha1 (by norm_num)
    have hp0 : (1 : ℝ) ≤ T ^ 22 := one_le_pow₀ ha1
    calc |lamA - Pr.μ| / (2 * a) ≤ |lamA - Pr.μ| := div_le_self (abs_nonneg _) h2a
      _ ≤ |lamA| + Pr.μ := (abs_sub _ _).trans_eq (by rw [abs_of_pos hμ0])
      _ ≤ KA * T ^ 22 * Pr.μ + T ^ 22 * Pr.μ :=
          add_le_add (hlamA_μ'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp21 hKA0) hμ0.le))
            (le_mul_of_one_le_left hμ0.le hp0)
      _ = B_cb * T ^ 22 * Pr.μ := by simp only [B_cb]; ring
  have hφS_nle : ‖(φS : H2 a)‖ ≤ N_col * T ^ 2 := by
    rw [hφS_norm]; have h2 : (1 : ℝ) ≤ T ^ 2 := one_le_pow₀ ha1; nlinarith only [hNcol1, h2]
  have hφA_nle : ‖(φA : H2 a)‖ ≤ N_col * T ^ 2 :=
    hφA_hi'.trans (mul_le_mul_of_nonneg_right (le_max_left KN 1) (sq_nonneg _))
  have hηc_mem : |-(100 * log Ps)| ≤ K_h * log Ps := by
    have hlogP0 : 0 ≤ log Ps := Real.log_nonneg hP1
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hKh_3000]) hlogP0
  have hφS_xc : ‖ouRep ha (φS : H2 a).1 (stripX Ps (-(100 * log Ps)))‖ ≤ N_mode * T ^ 22 := by
    have h := hφS_modes' (-(100 * log Ps)) hηc_mem
    change ‖ouRep ha (φS : H2 a).1 (xof Ps innerC0 (-(100 * log Ps)))‖ ≤ _
    linarith only [h, norm_nonneg (ouRep ha (φS : H2 a).2 (xof Ps innerC0 (-(100 * log Ps)))),
      norm_nonneg (ouRepD ha (φS : H2 a).1 (xof Ps innerC0 (-(100 * log Ps))) / (Ps : ℂ)),
      norm_nonneg (ouRepD ha (φS : H2 a).2 (xof Ps innerC0 (-(100 * log Ps))) / (Ps : ℂ))]
  have hφA_xc : ‖ouRep ha (φA : H2 a).1 (stripX Ps (-(100 * log Ps)))‖ ≤ N_mode * T ^ 22 := by
    have h := hφA_modes' (-(100 * log Ps)) hηc_mem
    change ‖ouRep ha (φA : H2 a).1 (xof Ps innerC0 (-(100 * log Ps)))‖ ≤ _
    linarith only [h, norm_nonneg (ouRep ha (φA : H2 a).2 (xof Ps innerC0 (-(100 * log Ps)))),
      norm_nonneg (ouRepD ha (φA : H2 a).1 (xof Ps innerC0 (-(100 * log Ps))) / (Ps : ℂ)),
      norm_nonneg (ouRepD ha (φA : H2 a).2 (xof Ps innerC0 (-(100 * log Ps))) / (Ps : ℂ))]
  obtain ⟨hS_nat_raw, _⟩ := cold_fuel_variation_at ha ha800 hν1 hν2 hDir rfl hPEc hPFc
    hμ0 hμ1 hlamS_le1 hCq0.le hNcol0.le hND0 hNmode0 hBcb0 hP_xc_diff (hP_b_small_aux hlamS_P)
    (by rwa [← hT_eq]) (by rwa [← hT_eq]) φS hφS_eig hφS_star
    (by rwa [← hT_eq]) (by rwa [← hT_eq]) (by rwa [← hT_eq]) (by rwa [← hT_eq]) (Or.inr hmode_S)
  obtain ⟨hA_nat_raw, _⟩ := cold_fuel_variation_at ha ha800 hν1 hν2 hDir rfl hPEc hPFc
    hμ0 hμ1 hlamA_le1 hCq0.le hNcol0.le hND0 hNmode0 hBcb0 hP_xc_diff (hP_b_small_aux hlamA_P)
    (by rwa [← hT_eq]) (by rwa [← hT_eq]) φA hφA_eig hφA_star
    (by rwa [← hT_eq]) (by rwa [← hT_eq]) (by rwa [← hT_eq]) (by rwa [← hT_eq]) (Or.inl (by rwa [← hT_eq]))
  rw [← hT_eq] at hS_nat_raw hA_nat_raw
  have hnat_simp : (24 * (4 * (N_mode + 1) * 10 ^ 12 + B_cb) + 1) * T ^ 35 ≤ C_nat * T ^ 35 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp only [C_nat]; linarith only [hNmode0, hBcb0]
  have hpin_C : |R10.pinNormDenom ω P_b w'|⁻¹ * |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|) ≤ C_pin_ω := by
    have hden_lo : 1 / 2 ≤ |R10.pinNormDenom ω P_b w'| := by
      have h1 := (abs_le.mp hhc_den_eps).1
      have h2 : 1 / 2 ≤ R10.pinNormDenom ω P_b w' := by
        change 1 / 2 ≤ ThermoBlowup.pinRaw ω P_b _; linarith only [h1]
      exact h2.trans (le_abs_self _)
    have hinv : |R10.pinNormDenom ω P_b w'|⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith only [hden_lo]) two_pos]; linarith only [hden_lo]
    simp only [C_pin_ω]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv (inv_nonneg.mpr (abs_nonneg _)))
      (integral_nonneg fun _ => abs_nonneg _)
  have hprof_b_Z : ∀ η ∈ Icc (-Z) Z,
      |Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2) - innerQ η| +
        |f (xof P_b innerC0 η) - innerTheta η| ≤ C_δb * T ^ 7 / P_b := fun η hη => by
    have h1 := hprof_b_full η ((abs_le.mpr hη).trans (by linarith only))
    have hx0' : 0 ≤ xof P_b innerC0 η := by
      have hc0 := innerC0_bounds
      have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
      have := abs_sub η innerC0
      have hsub : |η - innerC0| ≤ P_b / 2 := by linarith only [this, abs_le.mpr hη, hc2, hZP]
      unfold xof
      have hdiv : -(1 : ℝ) ≤ (η - innerC0) / P_b := by
        rw [le_div_iff₀ hPb0]; linarith only [(abs_le.mp hsub).1, hPb0]
      linarith only [hdiv]
    rwa [hEw _ hx0']
  have hEx_hot : ∀ x ≥ xof P_b innerC0 Z, 0 ≤ x ∧ Pr.E x * (1 + x) ≤ 48 * Ps ^ 2 := by
    intro x hx
    have hxR : aR β (mZero K K' β ν) < x := lt_of_lt_of_le haR_lt_xp hx
    have hx1 : 1 ≤ x := hAsm.hR1.trans hxR.le
    have hx0 : 0 ≤ x := by linarith only [hx1]
    refine ⟨hx0, ?_⟩
    rw [hEw x hx0]
    have hE1 := (hAsm.hotE x hxR.le).2
    have h1x : 1 + x ≤ 2 * x ^ 2 := by nlinarith only [hx1]
    have hPb2 : P_b ^ 2 ≤ 4 * Ps ^ 2 := by nlinarith only [hPb_le_2Ps, hPb0, hPs0]
    calc exp (w x) * (1 + x) ≤ (6 * P_b ^ 2 / x ^ 2) * (2 * x ^ 2) :=
          mul_le_mul hE1 h1x (by linarith only [hx1]) (by positivity)
      _ = 12 * P_b ^ 2 := by field_simp [show x ≠ 0 by linarith only [hx1]]; ring
      _ ≤ 48 * Ps ^ 2 := by linarith only [hPb2]
  obtain ⟨hS_pz, hS_pin, hS_y0⟩ := pin_family_col_step_canon ha ha800 ha1 haT hν1 hν2 hDir hPEc hPFc
    hμ0 hμ1 hCq0.le hPb_big hPb_le_2Ps hPs_le_2Pb hKh_3000 rfl hlogPb10 hlogPb_le_T hZ_le_CZ hZM
    hZP hZa_P hZV hPs_Pb_sm hP_Cq96 hP_Big hP_Kh_exp hNcol0 hNmode0 hCh0 hClamc0 hCnat0 hCstrip0
    hCFa0 hChc0 hCpin0 rfl hCδb0 hCδFa0 hCBd_eq hCBd0 hCBF_eq hCBF0 hCεtot_eq hCεtot0 hCBu_eq hCBu0
    hCχ0_eq hCχ0_0 hCpin_eq hCbig_eq rfl hδb1 hprof_b_Z hEx_hot hFa_dom hFa_rep hFa_X hFa_strip
    hFa_se hFa_approx hFa_hot hω hωs (fun x hx => (hhc_pin_mem x hx).1)
    (fun x hx => ⟨(hhc_pin_mem x hx).1.le, (hhc_pin_mem x hx).2⟩) hpin_C hpin_Fa
    φS hφS_eig hφS_star hφS_nle hlamS_le1 hlamS_P hφS_modes' hS_pt'
    (fun x hx => (hS_nat_raw x hx).trans (mul_le_mul_of_nonneg_right hnat_simp hμ0.le))
  obtain ⟨hA_pz, hA_pin, hA_y0⟩ := pin_family_col_step_canon ha ha800 ha1 haT hν1 hν2 hDir hPEc hPFc
    hμ0 hμ1 hCq0.le hPb_big hPb_le_2Ps hPs_le_2Pb hKh_3000 rfl hlogPb10 hlogPb_le_T hZ_le_CZ hZM
    hZP hZa_P hZV hPs_Pb_sm hP_Cq96 hP_Big hP_Kh_exp hNcol0 hNmode0 hCh0 hClamc0 hCnat0 hCstrip0
    hCFa0 hChc0 hCpin0 rfl hCδb0 hCδFa0 hCBd_eq hCBd0 hCBF_eq hCBF0 hCεtot_eq hCεtot0 hCBu_eq hCBu0
    hCχ0_eq hCχ0_0 hCpin_eq hCbig_eq rfl hδb1 hprof_b_Z hEx_hot hFa_dom hFa_rep hFa_X hFa_strip
    hFa_se hFa_approx hFa_hot hω hωs (fun x hx => (hhc_pin_mem x hx).1)
    (fun x hx => ⟨(hhc_pin_mem x hx).1.le, (hhc_pin_mem x hx).2⟩) hpin_C hpin_Fa
    φA hφA_eig hφA_star hφA_nle hlamA_le1 hlamA_P hφA_modes' hA_pt'
    (fun x hx => (hA_nat_raw x hx).trans (mul_le_mul_of_nonneg_right hnat_simp hμ0.le))
  rw [hT_eq] at hS_pin hS_y0 hA_pin hA_y0
  -- Align `(Pr, φS, φA, R10.pinX)` with `(Canon.prof, Canon.phiS, Canon.phiA, Canon.pin)`
  have hL_eq : ∀ w, coupledOp ha_c hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) w =
      Canon.L K K' ν β hν1 hν2.le ha_c w :=
    coupledOp_eq_canonL hν1 hν2.le ha_c hPE hPμ hPF
  let φS_c : (ouDomain ha_c).prod (ouDomain ha_c) := φS
  let φA_c : (ouDomain ha_c).prod (ouDomain ha_c) := φA
  have hφS_ne : (φS_c : H2 (Canon.a K K' ν β)) ≠ 0 := by
    intro h0
    have hn : ‖(φS_c : H2 (Canon.a K K' ν β))‖ = 1 := hφS_norm
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have hφA_ne : (φA_c : H2 (Canon.a K K' ν β)) ≠ 0 := by
    intro h0
    have h1 : ouRep ha_c (φA_c : H2 (Canon.a K K' ν β)).1 0 = 1 := hφA0
    rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha_c le_rfl] at h1
    exact zero_ne_one h1
  have hφS_eig_c : Canon.L K K' ν β hν1 hν2.le ha_c φS_c =
      (lamS : ℂ) • (φS_c : H2 (Canon.a K K' ν β)) := by
    rw [← hL_eq]; exact hφS_eig
  have hφA_eig_c : Canon.L K K' ν β hν1 hν2.le ha_c φA_c =
      (lamA : ℂ) • (φA_c : H2 (Canon.a K K' ν β)) := by
    rw [← hL_eq]; exact hφA_eig
  have hlamA_eq : lamA = Canon.lamA K K' ν β :=
    Complex.ofReal_injective (honlyA φA_c (lamA : ℂ) hφA_ne hφA_eig_c
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hlamA_lt))
  have hlamS_eq : lamS = Canon.lamS K K' ν β := by
    have hlt : ‖(lamS : ℂ)‖ < 1 / 32 * Canon.a K K' ν β := by
      rw [Complex.norm_real, Real.norm_eq_abs]; change |lamS| < 1 / 32 * a; linarith only [hlamS_le1, ha800]
    rcases honly2 φS_c (lamS : ℂ) hφS_ne hφS_eig_c hlt with h | h
    · exact Complex.ofReal_injective h
    · exfalso; have := Complex.ofReal_injective h; linarith only [this, hlamS_neg, hlamA_c_pos]
  have hphiA_eq : Canon.phiA K K' ν β hν1 hν2.le ha_c = φA_c :=
    phiA_eq hν1 hν2 ha_c hSa hka habsA (by rw [← hlamA_eq]; exact hφA_eig_c) hφA0
  have hrs_pos : 0 < 1 / 4 * ‖pocketZ0 (Canon.a K K' ν β) ν‖ := lt_of_le_of_lt dist_nonneg hdistS
  obtain ⟨s, hs_pm, hφS_sc⟩ := real_eigen_eq_smul_canonUnitEigen hν1 hν2.le ha_c hrs_pos hSs hks
    hdistS (by rw [← hlamS_eq]; exact hφS_eig_c) hφS_star hφS_ne
  have hhilb_ge1 : 1 ≤ hilbNorm (φS_c : H2 (Canon.a K K' ν β)) :=
    hφS_norm.symm.trans_le (norm_le_hilbNorm (a := Canon.a K K' ν β) (φS_c : H2 (Canon.a K K' ν β)))
  have hhilb_pos : 0 < hilbNorm (φS_c : H2 (Canon.a K K' ν β)) := by linarith
  set cS : ℝ := (s * hilbNorm (φS_c : H2 (Canon.a K K' ν β)))⁻¹
  have hcS_le1 : ‖(cS : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    simp only [cS, abs_inv, abs_mul]
    have hs1 : |s| = 1 := by rcases hs_pm with rfl | rfl <;> norm_num
    rw [hs1, one_mul, abs_of_pos hhilb_pos]
    exact inv_le_one_of_one_le₀ hhilb_ge1
  have hphiS_eq_sc : (Canon.phiS K K' ν β hν1 hν2.le ha_c : H2 (Canon.a K K' ν β)) =
      (cS : ℂ) • (φS_c : H2 (Canon.a K K' ν β)) := by
    rw [hφS_sc, smul_smul, ← Complex.ofReal_mul]
    have hne : s * hilbNorm (φS_c : H2 (Canon.a K K' ν β)) ≠ 0 :=
      mul_ne_zero (by rcases hs_pm with rfl | rfl <;> norm_num) hhilb_pos.ne'
    rw [inv_mul_cancel₀ hne, Complex.ofReal_one, one_smul]
    rfl
  let Fa_c : H2 (Canon.a K K' ν β) := Canon.Fa K K' ν β
  have hℓ_eq : ∀ U : H2 (Canon.a K K' ν β), U.2 ∈ formDomain ha_c →
      Canon.pin K K' ω ν β U = R10.pinX ha_c ω P_b w' U := fun U hU2 =>
    pin_eq_pinX ha_c hPb0 hω hωs hU2
  have hℓ_Fa : Canon.pin K K' ω ν β Fa_c = 1 :=
    (hℓ_eq Fa_c hFa_dom.2).trans hpin_Fa
  have hℓ_φA : Canon.pin K K' ω ν β (Canon.phiA K K' ν β hν1 hν2.le ha_c : H2 (Canon.a K K' ν β)) =
      R10.pinX ha ω P_b w' φA.1 := by
    rw [hphiA_eq]; exact hℓ_eq φA_c.1 (R10.pairFormDomain.of_ouDomain φA_c.2).2
  have hℓ_φS : Canon.pin K K' ω ν β (Canon.phiS K K' ν β hν1 hν2.le ha_c : H2 (Canon.a K K' ν β)) =
      (cS : ℂ) * R10.pinX ha ω P_b w' φS.1 := by
    rw [hphiS_eq_sc, map_smul, smul_eq_mul]; exact congrArg ((cS : ℂ) * ·) (hℓ_eq φS_c.1 (R10.pairFormDomain.of_ouDomain φS_c.2).2)
  have hχA_eq : (Canon.phiA K K' ν β hν1 hν2.le ha_c : H2 (Canon.a K K' ν β)) -
      Canon.pin K K' ω ν β (Canon.phiA K K' ν β hν1 hν2.le ha_c : H2 (Canon.a K K' ν β)) • Fa_c =
      R10.pinProj ha ω P_b w' Fa φA.1 := by
    rw [hℓ_φA, hphiA_eq]; rfl
  have hχS_eq : (Canon.phiS K K' ν β hν1 hν2.le ha_c : H2 (Canon.a K K' ν β)) -
      Canon.pin K K' ω ν β (Canon.phiS K K' ν β hν1 hν2.le ha_c : H2 (Canon.a K K' ν β)) • Fa_c =
      (cS : ℂ) • R10.pinProj ha ω P_b w' Fa φS.1 := by
    rw [hℓ_φS, hphiS_eq_sc, R10.pinProj, smul_sub, smul_smul]; rfl
  have hy0_congr : ∀ U : H2 (Canon.a K K' ν β),
      R10.y0Norm ha_c (Canon.prof K K' ν β) P_b M U = R10.y0Norm ha Pr P_b M U := fun U =>
    (y0Norm_eq_canonProf ha_c hPE hPμ hPF U).symm
  have hχS_dom : R10.pairFormDomain ha (R10.pinProj ha ω P_b w' Fa φS.1) :=
    (R10.pairFormDomain.of_ouDomain φS.2).sub (hFa_dom.smul _)
  have hχS_y0_Pb : R10.y0Norm ha_c (Canon.prof K K' ν β) P_b M
      ((Canon.phiS K K' ν β hν1 hν2.le ha_c : H2 (Canon.a K K' ν β)) -
        Canon.pin K K' ω ν β (Canon.phiS K K' ν β hν1 hν2.le ha_c : H2 (Canon.a K K' ν β)) • Fa_c) ≤
      C_pin * (a + 1) ^ 50 / P_b := by
    rw [hy0_congr, hχS_eq]
    exact (R10.y0Norm_smul_le hPb0 (cS : ℂ) hχS_dom).trans
      ((mul_le_of_le_one_left (R10.y0Norm_nonneg ha Pr P_b M _) hcS_le1).trans hS_y0)
  have hχA_y0_Pb : R10.y0Norm ha_c (Canon.prof K K' ν β) P_b M
      ((Canon.phiA K K' ν β hν1 hν2.le ha_c : H2 (Canon.a K K' ν β)) -
        Canon.pin K K' ω ν β (Canon.phiA K K' ν β hν1 hν2.le ha_c : H2 (Canon.a K K' ν β)) • Fa_c) ≤
      C_pin * (a + 1) ^ 50 / P_b := by
    rw [hy0_congr, hχA_eq]; exact hA_y0
  have hℓS_Pb : ‖Canon.pin K K' ω ν β (Canon.phiS K K' ν β hν1 hν2.le ha_c : H2 (Canon.a K K' ν β))‖ ≤
      C_pin * (a + 1) ^ 50 / P_b := by
    rw [hℓ_φS, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hcS_le1).trans hS_pin
  have hℓA_Pb : ‖Canon.pin K K' ω ν β (Canon.phiA K K' ν β hν1 hν2.le ha_c : H2 (Canon.a K K' ν β))‖ ≤
      C_pin * (a + 1) ^ 50 / P_b := by
    rw [hℓ_φA]; exact hA_pin
  have hPb_Ps_c : C_pin * (a + 1) ^ 50 / P_b ≤ 2 * C_pin * (a + 1) ^ 50 / Canon.Ps K K' ν β := by
    rw [div_le_div_iff₀ hPb0 hPs_c_pos]
    have h1 : Canon.Ps K K' ν β ≤ 2 * P_b := (hstβ ha_c).2.2.2.2.2.2.2.2.1
    calc C_pin * (a + 1) ^ 50 * Canon.Ps K K' ν β
        ≤ C_pin * (a + 1) ^ 50 * (2 * P_b) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * C_pin * (a + 1) ^ 50 * P_b := by ring
  refine ⟨hFa_dom, hhc_den_ne, hℓ_Fa, ?_, ?_,
    hℓS_Pb, hℓS_Pb.trans hPb_Ps_c,
    hχS_y0_Pb, hχS_y0_Pb.trans hPb_Ps_c,
    hℓA_Pb, hℓA_Pb.trans hPb_Ps_c,
    hχA_y0_Pb, hχA_y0_Pb.trans hPb_Ps_c⟩
  · rw [map_sub, map_smul, hℓ_Fa, smul_eq_mul, mul_one, sub_self]
  · rw [map_sub, map_smul, hℓ_Fa, smul_eq_mul, mul_one, sub_self]

end CentralPinCanon

end ThermoBlowup.Canon
