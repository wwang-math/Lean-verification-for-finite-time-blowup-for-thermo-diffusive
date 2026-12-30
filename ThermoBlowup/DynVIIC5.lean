/-
Copyright (c) 2026. All rights reserved.

# Track EVIIC (File 5): Proof of `rc9:negl` (#67) and Shared Helpers

* `rc9_negl_of` (`#67`, paper line 29745): proves `rc9_negl_statement'` chaining
  `rc9_Qfree_of` (`DynVIIC3`), `rc9_frames_of` (`DynVIIC3`), `rc9_amp_of` (`DynVIIC3`),
  `rc9_fast_of` (`DynVIIC4`), `uc8_fastcol_statement'`,
  `RC9Frames.{gaussian_power_identity, gaussian_monotone_param, four_quarters}`,
  `TubeChains.tube_h_bound`, `isKappa1_kappa1Cutoff`, `isKappa2_kappa2Cutoff`, and literal
  `Need.NeglInputs`.
-/
import ThermoBlowup.DynVIIC4

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.VIIC

/-! ### Shared elementary, support, Gaussian, cutoff, and algebraic helpers -/

lemma gwNu_pos (a ν x : ℝ) : 0 < gwNu a ν x := Real.exp_pos _

lemma mul_rpow_eq {P y : ℝ} (hP : 0 < P) : P * P ^ y = P ^ (1 + y) := by
  rw [Real.rpow_add hP, Real.rpow_one]

lemma posPoly_mul_exp_neg_eventually_lt_one (p : PosPoly) {c : ℝ} (hc : 0 < c) :
    ∃ A : ℝ, ∀ t ≥ A, p.eval t * Real.exp (-(c * t)) < 1 := by
  have hlim : Tendsto (fun t : ℝ => p.eval t * Real.exp (-(c * t))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ => t ^ p.deg * Real.exp (-(c * t))) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p.deg
      have h2 : Tendsto (fun t : ℝ => (c⁻¹) ^ p.deg * ((c * t) ^ p.deg * Real.exp (-(c * t))))
          atTop (𝓝 ((c⁻¹) ^ p.deg * 0)) :=
        (h.comp (tendsto_id.const_mul_atTop hc)).const_mul _
      rw [mul_zero] at h2
      refine h2.congr' (Eventually.of_forall fun t => ?_)
      rw [mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
    have h1 : Tendsto (fun t : ℝ => p.eval 1 * (t ^ p.deg * Real.exp (-(c * t)))) atTop (𝓝 0) := by
      simpa using hpow.const_mul (p.eval 1)
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h1
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    simp only [Function.comp_apply]
    rw [abs_mul, abs_of_pos (p.eval_pos (by linarith)), abs_of_pos (Real.exp_pos _)]
    have hpe := posPoly_eval_le_pow p ht
    have hmul := mul_le_mul_of_nonneg_right hpe (Real.exp_pos (-(c * t))).le
    linarith
  exact eventually_atTop.mp (hlim.eventually (Iio_mem_nhds one_pos))

lemma rpow_neg_le_inv_of_one_le {P L : ℝ} (hP : 1 ≤ P) (hL : 1 ≤ L) :
    P ^ (-L) ≤ P⁻¹ := by
  rw [← Real.rpow_neg_one P]
  exact Real.rpow_le_rpow_of_exponent_le hP (by linarith)

lemma kp_small_of_a3 {Kcut c0 a P logP : ℝ}
    (ha50 : 50000 ≤ a) (hK : 0 ≤ Kcut) (hA : 192 * (Kcut + |c0| + 1) ≤ a)
    (hlog : logP ≤ 2 * a) (hP3 : a ^ 3 / 48 ≤ P) :
    4 * (Kcut * logP + |c0|) ≤ P := by
  have h1 : 4 * (Kcut * logP + |c0|) ≤ 8 * (Kcut + |c0| + 1) * a := by
    have := mul_le_mul_of_nonneg_left hlog hK
    nlinarith [abs_nonneg c0]
  have h2 : 8 * (Kcut + |c0| + 1) * a ≤ a ^ 3 / 48 := by
    have hsq : 384 * (Kcut + |c0| + 1) ≤ a ^ 2 := by nlinarith
    nlinarith
  linarith

lemma xc_small_of_a3 {a ν Kcut c0 P logP xc : ℝ}
    (ha50 : 50000 ≤ a) (hν1 : 2 / 3 ≤ ν) (hK : 0 ≤ Kcut) (hP0 : 0 < P)
    (hA : 192 * (Kcut + |c0| + 1) ≤ a) (hlog : logP ≤ 2 * a) (hP3 : a ^ 3 / 48 ≤ P)
    (hxc1 : xc < 1) (h1 : 1 - xc = (Kcut * logP + c0) / P) :
    a / ν * (1 - xc) ≤ 1 := by
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith
  have hnum_pos : 0 < Kcut * logP + c0 := by
    have hpos : 0 < 1 - xc := by linarith
    have := mul_pos hpos hP0
    rwa [h1, div_mul_cancel₀ _ hP0.ne'] at this
  have h2 : Kcut * logP + c0 ≤ 2 * (Kcut + |c0| + 1) * a := by
    have hmul := mul_le_mul_of_nonneg_left hlog hK
    have hc : c0 ≤ |c0| := le_abs_self c0
    have ha1 : 1 ≤ a := by linarith
    nlinarith [abs_nonneg c0]
  have h5 : a / ν ≤ 2 * a := by rw [div_le_iff₀ hν0]; nlinarith
  have h6 : 2 * a * (2 * (Kcut + |c0| + 1) * a) ≤ a ^ 3 / 48 := by
    have hsq : 192 * (Kcut + |c0| + 1) * a ^ 2 ≤ a ^ 3 := by nlinarith
    linarith
  have h7 : a / ν * (Kcut * logP + c0) ≤ 2 * a * (2 * (Kcut + |c0| + 1) * a) :=
    mul_le_mul h5 h2 hnum_pos.le (by positivity)
  rw [h1]
  have heq : a / ν * ((Kcut * logP + c0) / P) = (a / ν * (Kcut * logP + c0)) / P := by ring
  rw [heq, div_le_one hP0]; linarith

lemma frameVarpi_le_of_eig_ge {ν β lam : ℝ} {Np : PosPoly}
    (hν1 : 2 / 3 ≤ ν) (hν2 : ν < 1) (ha0 : 0 < refA ν β)
    (_hP1 : 1 < refP ν β) (hlogP : 3 ≤ Real.log (refP ν β))
    (hlam : refA ν β + refMu ν β ≤ lam) :
    frameVarpi ν β lam Np ≤ 21 * (1 + Np.eval (refA ν β)) := by
  have hν0 : 0 < ν := by linarith
  have hP0 : 0 < refP ν β := by linarith
  have hNp0 : 0 < Np.eval (refA ν β) := Np.eval_pos ha0.le
  have hdel : frameDelta ν β lam = 2 / Real.log (refP ν β) := by
    unfold frameDelta
    have h1 : 1 - (lam - refMu ν β) / refA ν β ≤ 0 := by
      have : 1 ≤ (lam - refMu ν β) / refA ν β := (one_le_div ha0).mpr (by linarith)
      linarith
    rw [max_eq_left h1, zero_add]
  set e : ℝ := ν⁻¹ * (2 / Real.log (refP ν β))
  have he_pos : 0 < e := by unfold e; positivity
  have he_le1 : e ≤ 1 := by
    unfold e
    have h1 : ν⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
    have h2 : 2 / Real.log (refP ν β) ≤ 2 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogP
    calc ν⁻¹ * (2 / Real.log (refP ν β)) ≤ (3 / 2) * (2 / 3) :=
          mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 1 := by ring
  have hPe : refP ν β ^ e ≤ 21 := by
    rw [Real.rpow_def_of_pos hP0]
    have h1 : Real.log (refP ν β) * e = 2 / ν := by
      unfold e; field_simp [(by linarith : Real.log (refP ν β) ≠ 0), hν0.ne']
    rw [h1]
    have h2 : 2 / ν ≤ 3 := by rw [div_le_iff₀ hν0]; linarith
    have h3 : Real.exp (2 / ν) ≤ Real.exp 3 := Real.exp_le_exp.mpr h2
    have h4 : Real.exp 3 ≤ 21 := by
      have he1 : Real.exp 1 < 2.75 := by linarith [Real.exp_one_lt_d9]
      have hcube : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hcube]
      have : Real.exp 1 ^ 3 < (2.75 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      norm_num at this; linarith
    exact h3.trans h4
  have hNpe : Np.eval (refA ν β) ^ e ≤ 1 + Np.eval (refA ν β) := by
    rcases le_total (Np.eval (refA ν β)) 1 with hle | hge
    · have := Real.rpow_le_one hNp0.le hle he_pos.le; linarith
    · have := Real.rpow_le_rpow_of_exponent_le hge he_le1
      rw [Real.rpow_one] at this; linarith
  unfold frameVarpi
  rw [hdel, Real.mul_rpow hNp0.le hP0.le]
  calc Np.eval (refA ν β) ^ e * refP ν β ^ e
      ≤ (1 + Np.eval (refA ν β)) * 21 :=
        mul_le_mul hNpe hPe (Real.rpow_pos_of_pos hP0 _).le (by linarith)
    _ = 21 * (1 + Np.eval (refA ν β)) := by ring

lemma colScale_eq_mul_of_eval {ν β : ℝ} {Np N1 N2 : PosPoly} {lam1 c1 c2 C : ℝ} {i : ModeIdx}
    (h : N1.eval (refA ν β) = C * N2.eval (refA ν β)) :
    colScale ν β Np N1 lam1 c1 c2 i = C * colScale ν β Np N2 lam1 c1 c2 i := by
  cases i <;> (unfold colScale; dsimp only; rw [h]; ring)

lemma colScale_nonneg {ν β : ℝ} {Np N : PosPoly} {lam1 c1 c2 : ℝ} {i : ModeIdx}
    (ha : 0 ≤ refA ν β) (hP : 0 < refP ν β) (hϖ : 0 ≤ frameVarpi ν β lam1 Np) :
    0 ≤ colScale ν β Np N lam1 c1 c2 i := by
  have hN := N.eval_nonneg ha
  cases i <;> unfold colScale <;> dsimp only
  · exact div_nonneg hN hP.le
  · exact div_nonneg hN hP.le
  · exact mul_nonneg (mul_nonneg hN hϖ) (abs_nonneg _)
  · exact mul_nonneg hN (abs_nonneg _)
  · exact mul_nonneg hN hP.le

lemma gwNu_xc_le_3mu {a ν P μ Np_a xc : ℝ}
    (ha0 : 0 < a) (hν1 : 2 / 3 ≤ ν) (hν2 : ν < 1) (hP1 : 1 < P) (hNp0 : 0 < Np_a)
    (_hxc0 : 0 ≤ xc) (hxc1 : xc ≤ 1) (hsmall : a / ν * (1 - xc) ≤ 1)
    (hH1_gw : P * gw a 1 ≤ Np_a) (hH1_mu : Np_a⁻¹ * P ^ (-ν⁻¹) ≤ μ) :
    gwNu a ν xc ≤ 3 * (1 + Np_a) ^ 3 * μ := by
  have hν0 : 0 < ν := by linarith
  have hP0 : 0 < P := by linarith
  have h1 : gwNu a ν xc ≤ Real.exp 1 * gwNu a ν 1 := by
    unfold gwNu
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 1 ^ 2 - xc ^ 2 = (1 - xc) * (1 + xc) := by ring
    have h2 : (1 - xc) * (1 + xc) ≤ 2 * (1 - xc) := by nlinarith
    have h3 : a * (1 ^ 2 - xc ^ 2) / (2 * ν) ≤ a / ν * (1 - xc) := by
      have : a * ((1 - xc) * (1 + xc)) / (2 * ν) ≤ a * (2 * (1 - xc)) / (2 * ν) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 ha0.le) (by positivity)
      rw [hsq]; convert this using 1; field_simp [hν0.ne']
    have h4 : -(a / ν * xc ^ 2) / 2 = -(a / ν * 1 ^ 2) / 2 + a * (1 ^ 2 - xc ^ 2) / (2 * ν) := by
      field_simp [hν0.ne']; ring
    linarith only [h3, h4, hsmall]
  have h2 : gwNu a ν 1 ≤ (1 + Np_a) ^ 3 * μ := by
    have hL1 : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν2.le
    have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
    have hpow : gwNu a ν 1 = (gw a 1) ^ ν⁻¹ := by
      unfold gwNu gw
      rw [← Real.exp_mul]; congr 1; field_simp [hν0.ne']
    have hgw_le : gw a 1 ≤ Np_a / P := (le_div_iff₀ hP0).mpr (by linarith)
    have h3 : gwNu a ν 1 ≤ (Np_a / P) ^ ν⁻¹ := by
      rw [hpow]; exact Real.rpow_le_rpow (gw_pos a 1).le hgw_le (inv_nonneg.mpr hν0.le)
    rw [Real.div_rpow hNp0.le hP0.le, div_eq_mul_inv, ← Real.rpow_neg hP0.le] at h3
    have h4 : Np_a ^ ν⁻¹ ≤ (1 + Np_a) ^ 2 := by
      have hle : Np_a ≤ 1 + Np_a := by linarith
      have h1' : Np_a ^ ν⁻¹ ≤ (1 + Np_a) ^ ν⁻¹ :=
        Real.rpow_le_rpow hNp0.le hle (inv_nonneg.mpr hν0.le)
      have h2' : (1 + Np_a) ^ ν⁻¹ ≤ (1 + Np_a) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hL2
      exact h1'.trans (by simpa [Real.rpow_two] using h2')
    have h5 : P ^ (-ν⁻¹) ≤ Np_a * μ := by
      have hmul := mul_le_mul_of_nonneg_left hH1_mu hNp0.le
      rwa [← mul_assoc, mul_inv_cancel₀ hNp0.ne', one_mul] at hmul
    have h6 : Np_a ^ ν⁻¹ * P ^ (-ν⁻¹) ≤ (1 + Np_a) ^ 2 * (Np_a * μ) :=
      mul_le_mul h4 h5 (Real.rpow_pos_of_pos hP0 _).le (by positivity)
    have h7 : (1 + Np_a) ^ 2 * Np_a ≤ (1 + Np_a) ^ 3 := by
      have : Np_a ≤ 1 + Np_a := by linarith
      nlinarith [sq_nonneg (1 + Np_a)]
    have hμ0 : 0 ≤ μ := le_trans (by positivity) hH1_mu
    calc gwNu a ν 1 ≤ (1 + Np_a) ^ 2 * (Np_a * μ) := h3.trans h6
      _ = ((1 + Np_a) ^ 2 * Np_a) * μ := by ring
      _ ≤ (1 + Np_a) ^ 3 * μ := mul_le_mul_of_nonneg_right h7 hμ0
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hμ0 : 0 ≤ μ := le_trans (by positivity) hH1_mu
  calc gwNu a ν xc ≤ Real.exp 1 * ((1 + Np_a) ^ 3 * μ) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le)
    _ ≤ 3 * ((1 + Np_a) ^ 3 * μ) := mul_le_mul_of_nonneg_right he3 (by positivity)
    _ = 3 * (1 + Np_a) ^ 3 * μ := by ring

lemma gw_xc_le_3Np_div_P {a ν P Np_a xc : ℝ}
    (ha0 : 0 < a) (hν0 : 0 < ν) (hν2 : ν ≤ 1) (hP0 : 0 < P) (hNp0 : 0 < Np_a)
    (_hxc0 : 0 ≤ xc) (hxc1 : xc ≤ 1) (hsmall : a / ν * (1 - xc) ≤ 1)
    (hH1_gw : P * gw a 1 ≤ Np_a) :
    gw a xc ≤ 3 * Np_a / P := by
  have h1 : gw a xc ≤ Real.exp 1 * gw a 1 := by
    unfold gw
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 1 ^ 2 - xc ^ 2 = (1 - xc) * (1 + xc) := by ring
    have h2 : (1 - xc) * (1 + xc) ≤ 2 * (1 - xc) := by nlinarith
    have ha_le : a * (1 - xc) ≤ a / ν * (1 - xc) := by
      have : a ≤ a / ν := by rw [le_div_iff₀ hν0]; nlinarith
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have h3 : a * (1 ^ 2 - xc ^ 2) / 2 ≤ 1 := by
      rw [hsq]; nlinarith
    have h4 : -(a * xc ^ 2 / 2) = -(a * 1 ^ 2 / 2) + a * (1 ^ 2 - xc ^ 2) / 2 := by ring
    linarith
  have hgw1 : gw a 1 ≤ Np_a / P := (le_div_iff₀ hP0).mpr (by linarith)
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc gw a xc ≤ Real.exp 1 * (Np_a / P) := h1.trans (mul_le_mul_of_nonneg_left hgw1 (Real.exp_pos 1).le)
    _ ≤ 3 * (Np_a / P) := mul_le_mul_of_nonneg_right he3 (div_nonneg hNp0.le hP0.le)
    _ = 3 * Np_a / P := by ring

lemma mu_div_gwNu_one_le {a ν P μ Np_a : ℝ}
    (hν1 : 2 / 3 ≤ ν) (hν2 : ν < 1) (hP0 : 0 < P) (hNp0 : 0 < Np_a)
    (hH1_gw_lo : Np_a⁻¹ ≤ P * gw a 1) (hH1_mu_hi : μ ≤ Np_a * P ^ (-ν⁻¹)) :
    μ / gwNu a ν 1 ≤ (1 + Np_a) ^ 3 := by
  have hν0 : 0 < ν := by linarith
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
  have hgw_lo : (Np_a * P)⁻¹ ≤ gw a 1 := by
    have h1 := (div_le_iff₀ hP0).mpr (by linarith : Np_a⁻¹ ≤ gw a 1 * P)
    rwa [div_eq_mul_inv, ← mul_inv] at h1
  have hpow : gwNu a ν 1 = (gw a 1) ^ ν⁻¹ := by
    unfold gwNu gw; rw [← Real.exp_mul]; congr 1; field_simp [hν0.ne']
  have hgwNu_lo : (Np_a * P) ^ (-ν⁻¹) ≤ gwNu a ν 1 := by
    rw [hpow, Real.rpow_neg (mul_nonneg hNp0.le hP0.le), ← Real.inv_rpow (mul_nonneg hNp0.le hP0.le)]
    exact Real.rpow_le_rpow (by positivity) hgw_lo (inv_nonneg.mpr hν0.le)
  have hgwNu_pos : 0 < gwNu a ν 1 := gwNu_pos a ν 1
  rw [div_le_iff₀ hgwNu_pos]
  have hsplit : (Np_a * P) ^ (-ν⁻¹) = Np_a ^ (-ν⁻¹) * P ^ (-ν⁻¹) :=
    Real.mul_rpow hNp0.le hP0.le
  have hNp_inv : Np_a ≤ (1 + Np_a) ^ 3 * Np_a ^ (-ν⁻¹) := by
    have hpos : 0 < Np_a ^ ν⁻¹ := Real.rpow_pos_of_pos hNp0 _
    rw [Real.rpow_neg hNp0.le, ← div_eq_mul_inv, le_div_iff₀ hpos]
    have h1 : Np_a ^ ν⁻¹ ≤ (1 + Np_a) ^ 2 := by
      have ha : Np_a ^ ν⁻¹ ≤ (1 + Np_a) ^ ν⁻¹ :=
        Real.rpow_le_rpow hNp0.le (by linarith) (inv_nonneg.mpr hν0.le)
      have hb : (1 + Np_a) ^ ν⁻¹ ≤ (1 + Np_a) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hL2
      exact ha.trans (by simpa [Real.rpow_two] using hb)
    have h2 : Np_a * Np_a ^ ν⁻¹ ≤ (1 + Np_a) * (1 + Np_a) ^ 2 :=
      mul_le_mul (by linarith) h1 hpos.le (by linarith)
    linarith [show (1 + Np_a) * (1 + Np_a) ^ 2 = (1 + Np_a) ^ 3 by ring]
  calc μ ≤ Np_a * P ^ (-ν⁻¹) := hH1_mu_hi
    _ ≤ ((1 + Np_a) ^ 3 * Np_a ^ (-ν⁻¹)) * P ^ (-ν⁻¹) :=
        mul_le_mul_of_nonneg_right hNp_inv (Real.rpow_pos_of_pos hP0 _).le
    _ = (1 + Np_a) ^ 3 * (Np_a * P) ^ (-ν⁻¹) := by rw [hsplit]; ring
    _ ≤ (1 + Np_a) ^ 3 * gwNu a ν 1 := mul_le_mul_of_nonneg_left hgwNu_lo (by positivity)

lemma x2Norm_weighted_compact_le {a R B : ℝ} {u v : ℝ → ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hsupp : ∀ x ≥ R, u x = 0 ∧ v x = 0)
    (hbd : ∀ x ∈ Ioc 0 R, (u x ^ 2 + v x ^ 2) * gw a x ≤ B ^ 2)
    (hint : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioc 0 R)) :
    x2Norm a u v ≤ √R * B := by
  have heq : ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x =
      ∫ x in Ioc (0 : ℝ) R, (u x ^ 2 + v x ^ 2) * gw a x := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet Ioc_subset_Ioi_self ?_
    filter_upwards with x hx
    have hge : R ≤ x := le_of_not_ge (fun h => hx.2 ⟨hx.1, h⟩)
    obtain ⟨hu, hv⟩ := hsupp x hge
    simp [hu, hv]
  have hle : ∫ x in Ioc (0 : ℝ) R, (u x ^ 2 + v x ^ 2) * gw a x ≤ R * B ^ 2 := by
    have hconst : IntegrableOn (fun _ : ℝ => B ^ 2) (Ioc 0 R) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have h1 := setIntegral_mono_on hint hconst measurableSet_Ioc hbd
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hR, sub_zero] at h1
    exact h1
  unfold x2Norm
  rw [heq]
  calc √(∫ x in Ioc (0 : ℝ) R, (u x ^ 2 + v x ^ 2) * gw a x)
      ≤ √(R * B ^ 2) := Real.sqrt_le_sqrt hle
    _ = √R * √(B ^ 2) := Real.sqrt_mul hR _
    _ = √R * B := by rw [Real.sqrt_sq hB]

/-- **Pin vanishing on distant support** (`rc9:negl` / `rc9:admissible`):
if `IsPinWeight wPin`, `2 ≤ refP ν β`, and `v` vanishes on `[0, 5]`, then `pinFnAt wPin ν β u v = 0`. -/
lemma pin_vanishes_of_support {wPin : ℝ → ℝ} {ν β : ℝ} (hw : IsPinWeight wPin)
    (hP : 2 ≤ refP ν β) (u v : ℝ → ℝ) (hv : ∀ x ∈ Icc (0 : ℝ) 5, v x = 0) :
    pinFnAt wPin ν β u v = 0 := by
  unfold pinFnAt pinRaw
  have hint : ∫ x in Ioi (0 : ℝ), wPin (innerC0 + refP ν β * (x - 1)) * v x = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hx0 : 0 < x := hx
    by_cases h5 : x ≤ 5
    · rw [hv x ⟨hx0.le, h5⟩, mul_zero]
    · push Not at h5
      have hc0 : -5 / 4 ≤ innerC0 := innerC0_bounds.1
      have hη1 : 1 ≤ |innerC0 + refP ν β * (x - 1)| := by
        have hpos : 1 ≤ innerC0 + refP ν β * (x - 1) := by
          have : 2 * 4 ≤ refP ν β * (x - 1) :=
            mul_le_mul hP (by linarith) (by norm_num) (by linarith)
          linarith
        exact hpos.trans (le_abs_self _)
      rw [hw.2.1 _ hη1, zero_mul]
  rw [hint, mul_zero, zero_div]

/-- **Gaussian weight bound at `X_c`** (`rc9:negl`, using `C.hXc_sq`,
`RC9Frames.gaussian_power_identity`, and `RC9Frames.gaussian_monotone_param`):
for `a₀ ≤ a`, `0 < P₀`, `0 < M ≤ P₀`, `P₀ * gw a₀ 1 ≤ M`,
`gw a C.Xc ≤ (M / P₀) ^ (2 * C.H0 + 2 * C.H + 14)`. -/
lemma gaussian_Xc_le {C : CutsData} {a₀ a P₀ M : ℝ}
    (haa : a₀ ≤ a) (hP0 : 0 < P₀) (hM0 : 0 < M)
    (hMP : M ≤ P₀) (hgw1 : P₀ * gw a₀ 1 ≤ M) :
    gw a C.Xc ≤ (M / P₀) ^ (2 * C.H0 + 2 * C.H + 14) := by
  have hgw_eq : ∀ b X : ℝ, gw b X = Real.exp (-(b / 2) * X ^ 2) := fun b X => by
    unfold gw; congr 1; ring
  have hmono : gw a C.Xc ≤ gw a₀ C.Xc := by
    rw [hgw_eq, hgw_eq]; exact gaussian_monotone_param haa
  have hpow : gw a₀ C.Xc = (gw a₀ 1) ^ (C.Xc ^ 2) := by
    rw [hgw_eq, gaussian_power_identity]
    congr 1; unfold gw; congr 1; ring
  have h1 : gw a₀ 1 ≤ M / P₀ := (le_div_iff₀ hP0).mpr (by linarith)
  have h2 : (gw a₀ 1) ^ (C.Xc ^ 2) ≤ (M / P₀) ^ (C.Xc ^ 2) :=
    Real.rpow_le_rpow (gw_pos a₀ 1).le h1 (sq_nonneg C.Xc)
  have h3 : (M / P₀) ^ (C.Xc ^ 2) ≤ (M / P₀) ^ (2 * C.H0 + 2 * C.H + 14) :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hM0 hP0) ((div_le_one hP0).mpr hMP) C.hXc_sq
  exact hmono.trans (hpow ▸ h2.trans h3)

/-- `x2Norm` bound under pointwise sum domination: if `|u| ≤ |u₁| + |u₂|` and `|v| ≤ |v₁| + |v₂|`
on `(0, ∞)` with both summands square-integrable against `gw a`, then
`x2Norm a u v ≤ √2 * (x2Norm a u₁ v₁ + x2Norm a u₂ v₂)`. -/
lemma x2Norm_le_sqrt2_add {a : ℝ} {u v u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hu : ∀ x > 0, |u x| ≤ |u₁ x| + |u₂ x|)
    (hv : ∀ x > 0, |v x| ≤ |v₁ x| + |v₂ x|)
    (hint1 : IntegrableOn (fun x => (u₁ x ^ 2 + v₁ x ^ 2) * gw a x) (Ioi 0))
    (hint2 : IntegrableOn (fun x => (u₂ x ^ 2 + v₂ x ^ 2) * gw a x) (Ioi 0))
    (hm : AEStronglyMeasurable (fun x => (u x ^ 2 + v x ^ 2) * gw a x)
      (volume.restrict (Ioi 0))) :
    x2Norm a u v ≤ √2 * (x2Norm a u₁ v₁ + x2Norm a u₂ v₂) := by
  set I1 := ∫ x in Ioi (0 : ℝ), (u₁ x ^ 2 + v₁ x ^ 2) * gw a x
  set I2 := ∫ x in Ioi (0 : ℝ), (u₂ x ^ 2 + v₂ x ^ 2) * gw a x
  have hI1 : 0 ≤ I1 := setIntegral_nonneg measurableSet_Ioi fun x _ =>
    mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
  have hI2 : 0 ≤ I2 := setIntegral_nonneg measurableSet_Ioi fun x _ =>
    mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
  have hmaj : ∀ x ∈ Ioi (0 : ℝ),
      (u x ^ 2 + v x ^ 2) * gw a x ≤
        2 * ((u₁ x ^ 2 + v₁ x ^ 2) * gw a x + (u₂ x ^ 2 + v₂ x ^ 2) * gw a x) := by
    intro x hx
    have h1 : u x ^ 2 ≤ 2 * (u₁ x ^ 2 + u₂ x ^ 2) := by
      have hsq : u x ^ 2 ≤ (|u₁ x| + |u₂ x|) ^ 2 := by
        rw [← sq_abs (u x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hu x hx) 2
      have h2sq : (|u₁ x| + |u₂ x|) ^ 2 ≤ 2 * (u₁ x ^ 2 + u₂ x ^ 2) := by
        nlinarith [sq_nonneg (|u₁ x| - |u₂ x|), sq_abs (u₁ x), sq_abs (u₂ x)]
      exact hsq.trans h2sq
    have h2 : v x ^ 2 ≤ 2 * (v₁ x ^ 2 + v₂ x ^ 2) := by
      have hsq : v x ^ 2 ≤ (|v₁ x| + |v₂ x|) ^ 2 := by
        rw [← sq_abs (v x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hv x hx) 2
      have h2sq : (|v₁ x| + |v₂ x|) ^ 2 ≤ 2 * (v₁ x ^ 2 + v₂ x ^ 2) := by
        nlinarith [sq_nonneg (|v₁ x| - |v₂ x|), sq_abs (v₁ x), sq_abs (v₂ x)]
      exact hsq.trans h2sq
    have h3 : u x ^ 2 + v x ^ 2 ≤ 2 * ((u₁ x ^ 2 + v₁ x ^ 2) + (u₂ x ^ 2 + v₂ x ^ 2)) := by
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (gw_pos a x).le
    linarith
  have hint_dom : IntegrableOn
      (fun x => 2 * ((u₁ x ^ 2 + v₁ x ^ 2) * gw a x + (u₂ x ^ 2 + v₂ x ^ 2) * gw a x)) (Ioi 0) :=
    (hint1.add hint2).const_mul 2
  have hint_lhs : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) :=
    hint_dom.mono' hm ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (gw_pos a x).le)]
      exact hmaj x hx))
  have hle : (∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x) ≤ 2 * (I1 + I2) := by
    calc (∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x)
        ≤ ∫ x in Ioi (0 : ℝ), 2 * ((u₁ x ^ 2 + v₁ x ^ 2) * gw a x +
            (u₂ x ^ 2 + v₂ x ^ 2) * gw a x) :=
          setIntegral_mono_on hint_lhs hint_dom measurableSet_Ioi hmaj
      _ = 2 * (I1 + I2) := by
          rw [integral_const_mul, integral_add hint1 hint2]
  unfold x2Norm
  calc √(∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x)
      ≤ √(2 * (I1 + I2)) := Real.sqrt_le_sqrt hle
    _ = √2 * √(I1 + I2) := Real.sqrt_mul (by norm_num) _
    _ ≤ √2 * (√I1 + √I2) := mul_le_mul_of_nonneg_left (sqrt_add_le_add hI1 hI2) (Real.sqrt_nonneg 2)

/-- `x2Norm` bound on compact support `(0, R]` with a pointwise bound on `(u^2 + v^2) * gw a`:
if `u x = 0 ∧ v x = 0` for `x > R` and `(u x ^ 2 + v x ^ 2) * gw a x ≤ B` on `(0, R]`, then
`x2Norm a u v ≤ √(R * B)`. -/
lemma x2Norm_compact_le {a R B : ℝ} {u v : ℝ → ℝ} (hR : 0 ≤ R) (_hB : 0 ≤ B)
    (hm : AEStronglyMeasurable (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (volume.restrict (Ioi 0)))
    (hsupp : ∀ x > R, u x = 0 ∧ v x = 0)
    (hbd : ∀ x ∈ Ioc 0 R, (u x ^ 2 + v x ^ 2) * gw a x ≤ B) :
    x2Norm a u v ≤ √(R * B) := by
  have hmaj : ∀ x ∈ Ioi (0 : ℝ),
      (u x ^ 2 + v x ^ 2) * gw a x ≤ (Ioc (0 : ℝ) R).indicator (fun _ => B) x := by
    intro x hx
    by_cases hle : x ≤ R
    · rw [Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) R from ⟨hx, hle⟩)]; exact hbd x ⟨hx, hle⟩
    · push Not at hle
      rw [Set.indicator_of_notMem (fun (h : x ∈ Ioc (0 : ℝ) R) => not_le.mpr hle h.2)]
      obtain ⟨hu0, hv0⟩ := hsupp x hle
      simp [hu0, hv0]
  have hint_ind : IntegrableOn ((Ioc (0 : ℝ) R).indicator (fun _ => B)) (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc]
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc]
    have hinter : Ioc (0 : ℝ) R ∩ Ioi (0 : ℝ) = Ioc (0 : ℝ) R :=
      inter_eq_left.mpr fun _ hx => hx.1
    rw [hinter]
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have hint_lhs : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) :=
    hint_ind.mono' hm ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (gw_pos a x).le)]
      exact hmaj x hx))
  have hval : (∫ x in Ioi (0 : ℝ), (Ioc (0 : ℝ) R).indicator (fun _ => B) x) = R * B := by
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (fun _ (hx : _ ∈ Ioc (0 : ℝ) R) => hx.1), setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le hR, sub_zero]
  have hle : (∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x) ≤ R * B := by
    calc (∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x)
        ≤ ∫ x in Ioi (0 : ℝ), (Ioc (0 : ℝ) R).indicator (fun _ => B) x :=
          setIntegral_mono_on hint_lhs hint_ind measurableSet_Ioi hmaj
      _ = R * B := hval
  exact Real.sqrt_le_sqrt hle

/-- Gaussian integral of `exp(-c x^2)` over `(0, ∞)` is at most `4` when `1/4 ≤ c`. -/
lemma integral_exp_neg_sq_Ioi_le {c : ℝ} (hc : 1 / 4 ≤ c) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-(c * x ^ 2))) ≤ 4 ∧
    IntegrableOn (fun x => Real.exp (-(c * x ^ 2))) (Ioi 0) := by
  have hc0 : 0 < c := by linarith
  have heq : (fun x : ℝ => Real.exp (-(c * x ^ 2))) = fun x => Real.exp (-c * x ^ 2) := by
    funext x; congr 1; ring
  have hint_all : Integrable (fun x : ℝ => Real.exp (-c * x ^ 2)) :=
    integrable_exp_neg_mul_sq hc0
  rw [heq]
  refine ⟨?_, hint_all.integrableOn⟩
  have hle : (∫ x in Ioi (0 : ℝ), Real.exp (-c * x ^ 2)) ≤ ∫ x : ℝ, Real.exp (-c * x ^ 2) :=
    setIntegral_le_integral hint_all (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  rw [integral_gaussian c] at hle
  have hpi : π / c ≤ 16 := by
    rw [div_le_iff₀ hc0]; linarith [Real.pi_lt_four]
  calc (∫ x in Ioi (0 : ℝ), Real.exp (-c * x ^ 2)) ≤ √(π / c) := hle
    _ ≤ √16 := Real.sqrt_le_sqrt hpi
    _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Pointwise bound `(1 + x)^6 * exp(-x^2 / 4) ≤ 16384` for all `x ≥ 0`. -/
lemma poly6_mul_exp_quarter_le {x : ℝ} (_hx : 0 ≤ x) :
    (1 + x) ^ 6 * Real.exp (-(x ^ 2 / 4)) ≤ 16384 := by
  have h4 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ x ^ 2 / 4 by positivity) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at h4
  have h0 : (1 + x) ^ 6 ≤ 32 * (1 + x ^ 6) := by
    have h1 : (1 + x) ^ 2 ≤ 2 * (1 + x ^ 2) := by nlinarith [sq_nonneg (1 - x)]
    have h2 : (1 + x) ^ 6 ≤ 8 * (1 + x ^ 2) ^ 3 := by
      calc (1 + x) ^ 6 = ((1 + x) ^ 2) ^ 3 := by ring
        _ ≤ (2 * (1 + x ^ 2)) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) h1 3
        _ = 8 * (1 + x ^ 2) ^ 3 := by ring
    have h3 : (1 + x ^ 2) ^ 3 ≤ 4 * (1 + x ^ 6) := by
      have : 0 ≤ 3 * (1 - x ^ 2) ^ 2 * (1 + x ^ 2) := by positivity
      nlinarith
    linarith
  have hnum : (1 + x) ^ 6 ≤ 16384 * Real.exp (x ^ 2 / 4) := by
    have h1 : 1 + x ^ 6 / 384 ≤ Real.exp (x ^ 2 / 4) := by
      have e : (x ^ 2 / 4) ^ 3 / (1 * 2 * 3) = x ^ 6 / 384 := by ring
      have hn1 : 0 ≤ x ^ 2 / 4 := by positivity
      have hn2 : 0 ≤ (x ^ 2 / 4) ^ 2 / (1 * 2) := by positivity
      linarith
    have h2 : 32 * (1 + x ^ 6) ≤ 16384 * (1 + x ^ 6 / 384) := by
      have : 0 ≤ x ^ 6 := by positivity
      linarith
    linarith
  calc (1 + x) ^ 6 * Real.exp (-(x ^ 2 / 4))
      ≤ (16384 * Real.exp (x ^ 2 / 4)) * Real.exp (-(x ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_right hnum (Real.exp_pos _).le
    _ = 16384 * (Real.exp (x ^ 2 / 4) * Real.exp (-(x ^ 2 / 4))) := by ring
    _ = 16384 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Tail Gaussian integral for polynomial growth `(1 + x)^6` on `[R, ∞)` when `a ≥ 1`, `R ≥ 0`:
keeps the FULL Gaussian weight `gw a R` at the cost of a constant `exp(R^2 / 2)`. -/
lemma integral_poly6_tail_le {a R : ℝ} (ha : 1 ≤ a) (hR : 0 ≤ R) :
    IntegrableOn (fun x => (1 + x) ^ 6 * gw a x) (Ioi R) ∧
    (∫ x in Ioi R, (1 + x) ^ 6 * gw a x) ≤ 65536 * Real.exp (R ^ 2 / 2) * gw a R := by
  have hdom := integral_exp_neg_sq_Ioi_le (c := 1 / 4) le_rfl
  have hpt : ∀ x ∈ Ioi R,
      (1 + x) ^ 6 * gw a x ≤
        16384 * Real.exp (R ^ 2 / 2) * gw a R * Real.exp (-(1 / 4 * x ^ 2)) := by
    intro x hx
    have hx0 : 0 ≤ x := hR.trans (le_of_lt hx)
    have hsplit : gw a x = Real.exp (-(x ^ 2 / 4)) * Real.exp (-(1 / 4 * x ^ 2)) *
        Real.exp (-((a - 1) * x ^ 2 / 2)) := by
      unfold gw; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have htail : Real.exp (-((a - 1) * x ^ 2 / 2)) ≤ Real.exp (R ^ 2 / 2) * gw a R := by
      unfold gw; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hxR : R ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hR (le_of_lt hx) 2
      have h1 : (a - 1) * R ^ 2 ≤ (a - 1) * x ^ 2 := mul_le_mul_of_nonneg_left hxR (by linarith)
      linarith
    have hp6 := poly6_mul_exp_quarter_le hx0
    rw [hsplit]
    have heq : (1 + x) ^ 6 * (Real.exp (-(x ^ 2 / 4)) * Real.exp (-(1 / 4 * x ^ 2)) *
        Real.exp (-((a - 1) * x ^ 2 / 2))) =
        ((1 + x) ^ 6 * Real.exp (-(x ^ 2 / 4))) * Real.exp (-((a - 1) * x ^ 2 / 2)) *
        Real.exp (-(1 / 4 * x ^ 2)) := by ring
    rw [heq]
    have h1 := mul_le_mul hp6 htail (Real.exp_pos (-((a - 1) * x ^ 2 / 2))).le (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(1 / 4 * x ^ 2))).le
    linarith
  have hint_dom : IntegrableOn
      (fun x => 16384 * Real.exp (R ^ 2 / 2) * gw a R * Real.exp (-(1 / 4 * x ^ 2))) (Ioi R) :=
    (hdom.2.mono_set (Ioi_subset_Ioi hR)).const_mul _
  have hm : AEStronglyMeasurable (fun x => (1 + x) ^ 6 * gw a x) (volume.restrict (Ioi R)) := by
    have hcont : Continuous (fun x => (1 + x) ^ 6 * gw a x) := by unfold gw; fun_prop
    exact hcont.aestronglyMeasurable
  have hint : IntegrableOn (fun x => (1 + x) ^ 6 * gw a x) (Ioi R) :=
    hint_dom.mono' hm ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => by
      have hx0 : 0 ≤ x := hR.trans (le_of_lt hx)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith) 6) (gw_pos a x).le)]
      exact hpt x hx))
  refine ⟨hint, ?_⟩
  have hle1 : (∫ x in Ioi R, (1 + x) ^ 6 * gw a x) ≤
      16384 * Real.exp (R ^ 2 / 2) * gw a R * ∫ x in Ioi R, Real.exp (-(1 / 4 * x ^ 2)) := by
    calc (∫ x in Ioi R, (1 + x) ^ 6 * gw a x)
        ≤ ∫ x in Ioi R, 16384 * Real.exp (R ^ 2 / 2) * gw a R * Real.exp (-(1 / 4 * x ^ 2)) :=
          setIntegral_mono_on hint hint_dom measurableSet_Ioi hpt
      _ = 16384 * Real.exp (R ^ 2 / 2) * gw a R * ∫ x in Ioi R, Real.exp (-(1 / 4 * x ^ 2)) :=
          integral_const_mul _ _
  have hle2 : (∫ x in Ioi R, Real.exp (-(1 / 4 * x ^ 2))) ≤ 4 := by
    have hsub := setIntegral_mono_set hdom.2
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall (Ioi_subset_Ioi hR))
    exact hsub.trans hdom.1
  have hnn : 0 ≤ 16384 * Real.exp (R ^ 2 / 2) * gw a R :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (gw_pos a R).le
  linarith [mul_le_mul_of_nonneg_left hle2 hnn]

/-- `x2Norm` bound for a continuous pair `(u, v)` vanishing on `(0, R]` with
`|u x| + |v x| ≤ M * (1 + x)^3` for `x ≥ R` (`a ≥ 1`, `R ≥ 0`, `M ≥ 0`):
`x2Norm a u v ≤ 256 * M * exp(R^2 / 4) * √(gw a R)` (and square-integrability holds). -/
lemma x2Norm_tail_poly3_le {a R M : ℝ} {u v : ℝ → ℝ} (ha : 1 ≤ a) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hcu : Continuous u) (hcv : Continuous v)
    (hzero : ∀ x ∈ Ioc 0 R, u x = 0 ∧ v x = 0)
    (hbd : ∀ x ≥ R, |u x| + |v x| ≤ M * (1 + x) ^ 3) :
    IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) ∧
    x2Norm a u v ≤ 256 * M * Real.exp (R ^ 2 / 4) * √(gw a R) := by
  obtain ⟨hint_tail, htail_le⟩ := integral_poly6_tail_le ha hR
  have hmaj : ∀ x ∈ Ioi (0 : ℝ),
      (u x ^ 2 + v x ^ 2) * gw a x ≤
        (Ioi R).indicator (fun t => M ^ 2 * ((1 + t) ^ 6 * gw a t)) x := by
    intro x hx
    by_cases hgt : R < x
    · rw [Set.indicator_of_mem hgt]
      have hb := hbd x hgt.le
      have hsq : u x ^ 2 + v x ^ 2 ≤ (|u x| + |v x|) ^ 2 := by
        nlinarith [abs_nonneg (u x), abs_nonneg (v x), sq_abs (u x), sq_abs (v x)]
      have hsq2 : (|u x| + |v x|) ^ 2 ≤ (M * (1 + x) ^ 3) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hb 2
      have heq : (M * (1 + x) ^ 3) ^ 2 * gw a x = M ^ 2 * ((1 + x) ^ 6 * gw a x) := by ring
      exact (mul_le_mul_of_nonneg_right (hsq.trans hsq2) (gw_pos a x).le).trans heq.le
    · push Not at hgt
      rw [Set.indicator_of_notMem (by simp [hgt])]
      obtain ⟨hu0, hv0⟩ := hzero x ⟨hx, hgt⟩
      simp [hu0, hv0]
  have hint_ind : IntegrableOn
      ((Ioi R).indicator (fun t => M ^ 2 * ((1 + t) ^ 6 * gw a t))) (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi]
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioi]
    have hinter : Ioi R ∩ Ioi (0 : ℝ) = Ioi R := inter_eq_left.mpr (Ioi_subset_Ioi hR)
    rw [hinter]
    exact hint_tail.const_mul (M ^ 2)
  have hm : AEStronglyMeasurable (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (volume.restrict (Ioi 0)) := by
    have hcont : Continuous (fun x => (u x ^ 2 + v x ^ 2) * gw a x) := by unfold gw; fun_prop
    exact hcont.aestronglyMeasurable
  have hint : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) :=
    hint_ind.mono' hm ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (gw_pos a x).le)]
      exact hmaj x hx))
  refine ⟨hint, ?_⟩
  have hint_eq : (∫ x in Ioi (0 : ℝ),
      (Ioi R).indicator (fun t => M ^ 2 * ((1 + t) ^ 6 * gw a t)) x) =
      M ^ 2 * ∫ x in Ioi R, (1 + x) ^ 6 * gw a x := by
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi hR), integral_const_mul]
  have hle : (∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x) ≤
      (256 * M * Real.exp (R ^ 2 / 4)) ^ 2 * gw a R := by
    calc (∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x)
        ≤ ∫ x in Ioi (0 : ℝ), (Ioi R).indicator (fun t => M ^ 2 * ((1 + t) ^ 6 * gw a t)) x :=
          setIntegral_mono_on hint hint_ind measurableSet_Ioi hmaj
      _ = M ^ 2 * ∫ x in Ioi R, (1 + x) ^ 6 * gw a x := hint_eq
      _ ≤ M ^ 2 * (65536 * Real.exp (R ^ 2 / 2) * gw a R) :=
          mul_le_mul_of_nonneg_left htail_le (sq_nonneg M)
      _ = (256 * M * Real.exp (R ^ 2 / 4)) ^ 2 * gw a R := by
          have hexp : Real.exp (R ^ 2 / 4) ^ 2 = Real.exp (R ^ 2 / 2) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          calc M ^ 2 * (65536 * Real.exp (R ^ 2 / 2) * gw a R)
              = 65536 * M ^ 2 * Real.exp (R ^ 2 / 4) ^ 2 * gw a R := by rw [hexp]; ring
            _ = (256 * M * Real.exp (R ^ 2 / 4)) ^ 2 * gw a R := by ring
  unfold x2Norm
  calc √(∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x)
      ≤ √((256 * M * Real.exp (R ^ 2 / 4)) ^ 2 * gw a R) := Real.sqrt_le_sqrt hle
    _ = √((256 * M * Real.exp (R ^ 2 / 4)) ^ 2) * √(gw a R) := Real.sqrt_mul (sq_nonneg _) _
    _ = 256 * M * Real.exp (R ^ 2 / 4) * √(gw a R) := by
        rw [Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) hM) (Real.exp_pos _).le)]

/-- `x2Norm` bound for a continuous pair `(u, v)` with `|u x| + |v x| ≤ M * (1 + x)^3` everywhere
on `(0, ∞)` when `a ≥ 1`, `M ≥ 0`: `x2Norm a u v ≤ 256 * M`. -/
lemma x2Norm_poly3_le {a M : ℝ} {u v : ℝ → ℝ} (ha : 1 ≤ a) (hM : 0 ≤ M)
    (hcu : Continuous u) (hcv : Continuous v)
    (hbd : ∀ x ≥ (0 : ℝ), |u x| + |v x| ≤ M * (1 + x) ^ 3) :
    IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) ∧
    x2Norm a u v ≤ 256 * M := by
  have h := x2Norm_tail_poly3_le (R := 0) ha le_rfl hM hcu hcv
    (fun x hx => absurd hx.1 (not_lt.mpr hx.2)) hbd
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  simp [gw]

/-- Exact cutoff identities for `familyZ`. -/
lemma familyZ_hot_fuel_zero {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) (β₀ : ℝ) (hβ₀ : βmin ≤ β₀) (α : Fin 4 → ℝ) {x : ℝ}
    (hη : 2 * C.Kf * Real.log (refP ν β₀) + 1 ≤ etaCoord (refP ν β₀) x) :
    (familyZ PF C β₀ hβ₀ α).1 x = 0 := by
  unfold familyZ truncOp
  dsimp only
  have h0 : kappa2Cutoff (C.Kf * Real.log (refP ν β₀)) (innerC0 + refP ν β₀ * (x - 1)) = 0 :=
    (isKappa2_kappa2Cutoff _).2.2.2 _ (by unfold etaCoord at hη; linarith)
  rw [h0, mul_zero, zero_mul]

lemma familyZ_far_temp_zero {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) (β₀ : ℝ) (hβ₀ : βmin ≤ β₀) (α : Fin 4 → ℝ) {x : ℝ}
    (hx : C.Xc + 1 ≤ x) :
    (familyZ PF C β₀ hβ₀ α).2 x = 0 := by
  unfold familyZ truncOp
  dsimp only
  have h0 : kappa1Cutoff C.Xc x = 0 := (isKappa1_kappa1Cutoff C.Xc).2.2.2 x hx
  rw [h0, zero_mul]

lemma familyZ_far_fuel_zero {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) (β₀ : ℝ) (hβ₀ : βmin ≤ β₀) (α : Fin 4 → ℝ) {x : ℝ}
    (hx : C.Xc + 1 ≤ x) :
    (familyZ PF C β₀ hβ₀ α).1 x = 0 := by
  unfold familyZ truncOp
  dsimp only
  have h0 : kappa1Cutoff C.Xc x = 0 := (isKappa1_kappa1Cutoff C.Xc).2.2.2 x hx
  rw [h0, zero_mul, zero_mul]

/-- If `g` is differentiable at `t ≥ t₀` and `g s = 0` for all `s ≥ t₀`, then `deriv g t = 0`. -/
lemma deriv_eq_zero_of_eq_zero_on_Ici {g : ℝ → ℝ} {t₀ t : ℝ}
    (hg : DifferentiableAt ℝ g t) (hzero : ∀ s ≥ t₀, g s = 0) (ht : t₀ ≤ t) :
    deriv g t = 0 := by
  have hd : HasDerivWithinAt g (deriv g t) (Ici t) t := hg.hasDerivAt.hasDerivWithinAt
  have hd0 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Ici t) t := hasDerivWithinAt_const t (Ici t) 0
  have heq : EqOn g (fun _ => 0) (Ici t) := fun s hs => hzero s (ht.trans hs)
  have hd0' : HasDerivWithinAt g 0 (Ici t) t := hd0.congr heq (hzero t ht)
  rw [← hd.derivWithin (uniqueDiffWithinAt_Ici t), hd0'.derivWithin (uniqueDiffWithinAt_Ici t)]

lemma familyZ_deriv_far_temp_zero {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) (β₀ : ℝ) (hβ₀ : βmin ≤ β₀) (α : Fin 4 → ℝ) {x : ℝ}
    (hx : C.Xc + 1 ≤ x)
    (hd : DifferentiableAt ℝ (familyZ PF C β₀ hβ₀ α).2 x) :
    deriv (familyZ PF C β₀ hβ₀ α).2 x = 0 :=
  deriv_eq_zero_of_eq_zero_on_Ici hd (fun _ hs => familyZ_far_temp_zero PF C β₀ hβ₀ α hs) hx

lemma familyZ_deriv_hot_fuel_zero {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) (β₀ : ℝ) (hβ₀ : βmin ≤ β₀) (α : Fin 4 → ℝ) {x : ℝ}
    (hP0 : 0 < refP ν β₀)
    (hη : 2 * C.Kf * Real.log (refP ν β₀) + 1 ≤ etaCoord (refP ν β₀) x)
    (hd : DifferentiableAt ℝ (familyZ PF C β₀ hβ₀ α).1 x) :
    deriv (familyZ PF C β₀ hβ₀ α).1 x = 0 := by
  refine deriv_eq_zero_of_eq_zero_on_Ici hd (fun s hs => ?_) (le_refl x)
  apply familyZ_hot_fuel_zero PF C β₀ hβ₀ α
  have hmono : etaCoord (refP ν β₀) x ≤ etaCoord (refP ν β₀) s := by
    unfold etaCoord
    linarith [mul_le_mul_of_nonneg_left (show x - 1 ≤ s - 1 by linarith) hP0.le]
  exact hη.trans hmono

/-- Uniform bound on `|deriv smoothTransition t|` on `ℝ` (compact support on `[0, 1]`). -/
lemma exists_smoothTransition_deriv_bound :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ t : ℝ, |deriv smoothTransition t| ≤ Cst := by
  have hcont : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := deriv smoothTransition) hcont.continuousOn
  refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun t => ?_⟩
  by_cases h0 : t < 0
  · have hzero : smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.Eventually.mono (Iio_mem_nhds h0) fun s hs => smoothTransition.zero_of_nonpos hs.le
    have hderiv : deriv smoothTransition t = 0 := by rw [hzero.deriv_eq, deriv_const]
    rw [hderiv, abs_zero]; exact le_trans zero_le_one (le_max_right _ _)
  · by_cases h1 : 1 < t
    · have hone : smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
        Filter.Eventually.mono (Ioi_mem_nhds h1) fun s hs => smoothTransition.one_of_one_le hs.le
      have hderiv : deriv smoothTransition t = 0 := by rw [hone.deriv_eq, deriv_const]
      rw [hderiv, abs_zero]; exact le_trans zero_le_one (le_max_right _ _)
    · push Not at h0 h1
      have hm := hM t ⟨h0, h1⟩
      rw [Real.norm_eq_abs] at hm
      exact hm.trans (le_max_left _ _)

/-- Bound on `|familyB0 PF β₀ hβ₀ α|` from `InAlphaRange` (`|c₁| = |c₂| = 1`, `|c_f| ≤ Nfc`,
`|c_amp| ≤ Namp_c / P₀`), giving `|familyB0| ≤ (2 * Namp_c * Pamp.recip a₀ + 1 / 4) * Δ₀`. -/
lemma familyB0_bound_of_alphaRange {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    {ρ : ℕ} {M₀ Pf Pamp : PosPoly} {β₀ : ℝ} (hβ₀ : βmin ≤ β₀) {α : Fin 4 → ℝ}
    (hα : InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α)
    {Nfc Namp_c : ℝ}
    (hcf : |(PF.five β₀ hβ₀).pinCoeff .fast| ≤ Nfc)
    (hcamp : |(PF.five β₀ hβ₀).pinCoeff .amp| ≤ Namp_c / refP ν β₀)
    (hP₀ : 1 < refP ν β₀) (ha₀ : 0 ≤ refA ν β₀)
    (hΔ₀ : 0 < deltaScale M₀ ρ (refA ν β₀) β₀)
    (hPf1 : 1 ≤ Pf.coeff 0) (_hNfc0 : 0 ≤ Nfc) (_hNamp0 : 0 ≤ Namp_c)
    (h4ω : 4 * (refP ν β₀) ^ (-omega0 ρ) ≤ 1 / 8)
    (h2fc : 2 * Nfc / refP ν β₀ ≤ 1 / 8) :
    |familyB0 PF β₀ hβ₀ α| ≤
      (2 * Namp_c * Pamp.recip (refA ν β₀) + 1 / 4) * deltaScale M₀ ρ (refA ν β₀) β₀ := by
  set a₀ := refA ν β₀
  set P₀ := refP ν β₀
  set Δ₀ := deltaScale M₀ ρ a₀ β₀
  set S₀ := PF.five β₀ hβ₀
  have hP₀0 : 0 < P₀ := by linarith
  have hc1 : S₀.pinCoeff .frame1 = 1 := S₀.hnorm_frame1
  have hc2 : S₀.pinCoeff .frame2 = 1 := S₀.hnorm_frame2
  have hPf_rec : Pf.recip a₀ ≤ 1 := by
    unfold PosPoly.recip
    exact inv_le_one_of_one_le₀ (hPf1.trans (PosPoly.eval_ge_const Pf ha₀))
  have hPf_nn : 0 ≤ Pf.recip a₀ := inv_nonneg.mpr (Pf.eval_nonneg ha₀)
  have hPamp_nn : 0 ≤ Pamp.recip a₀ := inv_nonneg.mpr (Pamp.eval_nonneg ha₀)
  have ht1 : |α 0 * S₀.pinCoeff .frame1| + |α 1 * S₀.pinCoeff .frame2| ≤ (1 / 8) * Δ₀ := by
    rw [hc1, hc2, mul_one, mul_one]
    have h01 : |α 0| + |α 1| ≤ 4 * deltaFlat ρ P₀ Δ₀ := by linarith [hα.1, hα.2.1]
    have hflat : 4 * deltaFlat ρ P₀ Δ₀ = (4 * P₀ ^ (-omega0 ρ)) * Δ₀ := by
      unfold deltaFlat; ring
    have hle := mul_le_mul_of_nonneg_right h4ω hΔ₀.le
    linarith
  have ht2 : |α 2 * S₀.pinCoeff .fast| ≤ (1 / 8) * Δ₀ := by
    rw [abs_mul]
    have h1 : |α 2| ≤ 2 * Δ₀ / P₀ := by
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPf_rec (by norm_num : (0 : ℝ) ≤ 2)) hΔ₀.le
      exact hα.2.2.1.trans (div_le_div_of_nonneg_right (by linarith) hP₀0.le)
    have h2 : |α 2| * |S₀.pinCoeff .fast| ≤ (2 * Δ₀ / P₀) * Nfc :=
      mul_le_mul h1 hcf (abs_nonneg _) (by positivity)
    have heq : (2 * Δ₀ / P₀) * Nfc = (2 * Nfc / P₀) * Δ₀ := by ring
    have h3 := mul_le_mul_of_nonneg_right h2fc hΔ₀.le
    linarith
  have ht3 : |α 3 * S₀.pinCoeff .amp| ≤ (2 * Namp_c * Pamp.recip a₀) * Δ₀ := by
    rw [abs_mul]
    have h1 : |α 3| * |S₀.pinCoeff .amp| ≤ (2 * Pamp.recip a₀ * P₀ * Δ₀) * (Namp_c / P₀) :=
      mul_le_mul hα.2.2.2 hcamp (abs_nonneg _) (by positivity)
    have heq : (2 * Pamp.recip a₀ * P₀ * Δ₀) * (Namp_c / P₀) = (2 * Namp_c * Pamp.recip a₀) * Δ₀ := by
      field_simp [hP₀0.ne']
    linarith
  unfold familyB0
  have htri : |α 0 * S₀.pinCoeff .frame1 + α 1 * S₀.pinCoeff .frame2 +
      α 2 * S₀.pinCoeff .fast + α 3 * S₀.pinCoeff .amp| ≤
      |α 0 * S₀.pinCoeff .frame1| + |α 1 * S₀.pinCoeff .frame2| +
      |α 2 * S₀.pinCoeff .fast| + |α 3 * S₀.pinCoeff .amp| := by
    calc _ ≤ |α 0 * S₀.pinCoeff .frame1 + α 1 * S₀.pinCoeff .frame2 + α 2 * S₀.pinCoeff .fast| +
          |α 3 * S₀.pinCoeff .amp| := abs_add_le _ _
      _ ≤ |α 0 * S₀.pinCoeff .frame1 + α 1 * S₀.pinCoeff .frame2| + |α 2 * S₀.pinCoeff .fast| +
          |α 3 * S₀.pinCoeff .amp| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
  linarith

/-- Exact algebraic identity `y.q * y.Theta ρ = ρ * y.B ρ` for `ρ ≥ 2`, `β > 0`, `K > 0`. -/
lemma q_mul_Theta_eq_rho_mul_B {ρ : ℕ} {y : ChartState}
    (hρ : 2 ≤ ρ) (hβ : 0 < y.β) (hK : 0 < y.K) :
    y.q * y.Theta ρ = (ρ : ℝ) * y.B ρ := by
  have hρR : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith
  have hρ1 : (0 : ℝ) < (ρ : ℝ) - 1 := by linarith
  have hbase : 0 < y.β / ((ρ : ℝ) * y.K) := div_pos hβ (mul_pos hρ0 hK)
  unfold ChartState.q ChartState.Theta ChartState.B chartB pExp
  have hq : y.β / y.K = (ρ : ℝ) * (y.β / ((ρ : ℝ) * y.K)) := by field_simp [hρ0.ne', hK.ne']
  rw [hq, mul_assoc]
  congr 1
  rw [← Real.rpow_one_add' hbase.le (by positivity)]
  congr 1; field_simp [hρ1.ne']; ring

/-- Exact identity between `rc9:admissible`'s `u0` (`y₀m.augU - ∑ α_i φ_i`) and `rc9:negl`'s
`u0` (`V_base - (sum - z)`) whenever `|2 * familyB0| ≤ 1/2` and `C.Xc + 1 ≤ y₀.Xi ρ C.R`. -/
lemma u0_eq_Vbase_sub_rho {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ} (hρ : 2 ≤ ρ) (hχ : IsPhysCutoff C.R χ)
    {β₀ K₀ : ℝ} (hβ₀ : βmin ≤ β₀) (hK₀ : 0 < K₀) (α : Fin 4 → ℝ)
    (hb_small : |2 * familyB0 PF β₀ hβ₀ α| ≤ 1 / 2)
    (hXi : C.Xc + 1 ≤ (initStateOfAlpha PF β₀ K₀ hβ₀ α).Xi ρ C.R)
    (k₀ : ℝ) :
    let S₀ := PF.five β₀ hβ₀
    let y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ α
    let Fconst : ℝ → ℝ → ℝ := fun _ X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X
    let Tconst : ℝ → ℝ → ℝ := fun _ X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X
    let y₀m : ChartState := ⟨β₀, K₀, familyH0 PF β₀ hβ₀ α, k₀, 0⟩
    let lam0 := y₀.lam ρ
    let VbaseU := fun x => χ (lam0 * x) * (χ (lam0 * x) - 1) * profF ν β₀ x
    let VbaseV := fun x => χ (lam0 * x) * (χ (lam0 * x) - 1) * ((ρ : ℝ) * y₀.B ρ + y₀.yh ν x)
    let sumU := fun x =>
      α 0 * S₀.chiU .frame1 x + α 1 * S₀.chiU .frame2 x +
        α 2 * S₀.chiU .fast x + α 3 * S₀.chiU .amp x
    let sumV := fun x =>
      α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x +
        α 2 * S₀.chiV .fast x + α 3 * S₀.chiV .amp x
    let z := familyZ PF C β₀ hβ₀ α
    ∀ x ≥ 0,
      y₀m.augUu ν ρ χ Fconst x -
        (α 0 * S₀.phiU .frame1 x + α 1 * S₀.phiU .frame2 x +
          α 2 * S₀.phiU .fast x + α 3 * S₀.phiU .amp x) =
        VbaseU x - (sumU x - z.1 x) ∧
      y₀m.augUv ν ρ χ Tconst x -
        (α 0 * S₀.phiV .frame1 x + α 1 * S₀.phiV .frame2 x +
          α 2 * S₀.phiV .fast x + α 3 * S₀.phiV .amp x) =
        VbaseV x - (sumV x - z.2 x) := by
  intro S₀ y₀ Fconst Tconst y₀m lam0 VbaseU VbaseV sumU sumV z x hx
  have hβ0_pos : 0 < β₀ := by linarith [PF.hβmin]
  have hν0 : 0 < ν := by linarith [PF.hν1]
  have hq0 : 0 < y₀.q := div_pos hβ0_pos hK₀
  have hlam0_pos : 0 < lam0 := Real.exp_pos _
  have hb_eq : y₀m.b = familyB0 PF β₀ hβ₀ α := by
    unfold ChartState.b; dsimp only [y₀m]; unfold familyH0
    have hpos : 0 < 1 + 2 * familyB0 PF β₀ hβ₀ α := by linarith [(abs_le.mp hb_small).1]
    have e : 2 * (Real.log (1 + 2 * familyB0 PF β₀ hβ₀ α) / 2) =
        Real.log (1 + 2 * familyB0 PF β₀ hβ₀ α) := by ring
    rw [e, Real.exp_log hpos]; ring
  have harg : |lam0 * x| / lam0 = x := by
    rw [abs_of_nonneg (mul_nonneg hlam0_pos.le hx), mul_div_cancel_left₀ _ hlam0_pos.ne']
  have hχz1 : χ (lam0 * x) ^ 2 * z.1 x = z.1 x := by
    by_cases hle : x ≤ C.Xc + 1
    · have hX : |lam0 * x| ≤ C.R := by
        rw [abs_of_nonneg (mul_nonneg hlam0_pos.le hx)]
        have h1 : lam0 * x ≤ lam0 * y₀.Xi ρ C.R :=
          mul_le_mul_of_nonneg_left (hle.trans hXi) hlam0_pos.le
        unfold ChartState.Xi at h1
        rwa [mul_div_cancel₀ _ hlam0_pos.ne'] at h1
      rw [hχ.2.2.2.1 _ hX, one_pow, one_mul]
    · push Not at hle
      rw [familyZ_far_fuel_zero PF C β₀ hβ₀ α hle.le, mul_zero]
  have hχz2 : χ (lam0 * x) ^ 2 * z.2 x = z.2 x := by
    by_cases hle : x ≤ C.Xc + 1
    · have hX : |lam0 * x| ≤ C.R := by
        rw [abs_of_nonneg (mul_nonneg hlam0_pos.le hx)]
        have h1 : lam0 * x ≤ lam0 * y₀.Xi ρ C.R :=
          mul_le_mul_of_nonneg_left (hle.trans hXi) hlam0_pos.le
        unfold ChartState.Xi at h1
        rwa [mul_div_cancel₀ _ hlam0_pos.ne'] at h1
      rw [hχ.2.2.2.1 _ hX, one_pow, one_mul]
    · push Not at hle
      rw [familyZ_far_temp_zero PF C β₀ hβ₀ α hle.le, mul_zero]
  have hphiU : ∀ i, S₀.phiU i x = S₀.chiU i x + S₀.pinCoeff i * refFaU ν β₀ x := fun i => by
    unfold FiveModeData.chiU; ring
  have hphiV : ∀ i, S₀.phiV i x = S₀.chiV i x + S₀.pinCoeff i * refFaV ν β₀ x := fun i => by
    unfold FiveModeData.chiV; ring
  constructor
  · have hcutU : y₀m.cutVu ν ρ χ Fconst x = VbaseU x + z.1 x := by
      unfold ChartState.cutVu ChartState.rawZu Fconst familyF0
      dsimp only
      change χ (lam0 * x) * (y₀.q * ν * ((ν⁻¹ / y₀.q) * χ (lam0 * x) *
          (profF ν β₀ (|lam0 * x| / lam0) + z.1 (|lam0 * x| / lam0))) - profF ν β₀ x) =
        χ (lam0 * x) * (χ (lam0 * x) - 1) * profF ν β₀ x + z.1 x
      rw [harg]
      have hcancel : y₀.q * ν * (ν⁻¹ / y₀.q) = 1 := by field_simp [hq0.ne', hν0.ne']
      calc χ (lam0 * x) * (y₀.q * ν * ((ν⁻¹ / y₀.q) * χ (lam0 * x) * (profF ν β₀ x + z.1 x)) -
            profF ν β₀ x)
          = χ (lam0 * x) * ((y₀.q * ν * (ν⁻¹ / y₀.q)) * χ (lam0 * x) * (profF ν β₀ x + z.1 x) -
            profF ν β₀ x) := by ring
        _ = χ (lam0 * x) * (1 * χ (lam0 * x) * (profF ν β₀ x + z.1 x) - profF ν β₀ x) := by rw [hcancel]
        _ = χ (lam0 * x) * (χ (lam0 * x) - 1) * profF ν β₀ x + χ (lam0 * x) ^ 2 * z.1 x := by ring
        _ = χ (lam0 * x) * (χ (lam0 * x) - 1) * profF ν β₀ x + z.1 x := by rw [hχz1]
    unfold ChartState.augUu
    rw [hcutU, hb_eq, hphiU .frame1, hphiU .frame2, hphiU .fast, hphiU .amp]
    unfold familyB0 sumU; dsimp only; ring
  · have hcutV : y₀m.cutVv ν ρ χ Tconst x = VbaseV x + z.2 x := by
      unfold ChartState.cutVv ChartState.rawZv Tconst familyT0
      dsimp only
      change χ (lam0 * x) * (y₀.q * (χ (lam0 * x) * (y₀.Theta ρ +
            (y₀.yh ν (|lam0 * x| / lam0) + z.2 (|lam0 * x| / lam0)) / y₀.q) - y₀.Theta ρ) -
            profW ν β₀ x + y₀.Wh) =
        χ (lam0 * x) * (χ (lam0 * x) - 1) * ((ρ : ℝ) * y₀.B ρ + y₀.yh ν x) + z.2 x
      rw [harg]
      have hyh_def : profW ν β₀ x - y₀.Wh = y₀.yh ν x := rfl
      have hqΘ := q_mul_Theta_eq_rho_mul_B (y := y₀) hρ hβ0_pos hK₀
      have hcancel : y₀.q * ((y₀.yh ν x + z.2 x) / y₀.q) = y₀.yh ν x + z.2 x :=
        mul_div_cancel₀ _ hq0.ne'
      calc χ (lam0 * x) * (y₀.q * (χ (lam0 * x) * (y₀.Theta ρ + (y₀.yh ν x + z.2 x) / y₀.q) -
            y₀.Theta ρ) - profW ν β₀ x + y₀.Wh)
          = χ (lam0 * x) * ((χ (lam0 * x) - 1) * (y₀.q * y₀.Theta ρ) +
            χ (lam0 * x) * (y₀.q * ((y₀.yh ν x + z.2 x) / y₀.q)) - (profW ν β₀ x - y₀.Wh)) := by ring
        _ = χ (lam0 * x) * ((χ (lam0 * x) - 1) * ((ρ : ℝ) * y₀.B ρ) +
            χ (lam0 * x) * (y₀.yh ν x + z.2 x) - y₀.yh ν x) := by rw [hqΘ, hcancel, hyh_def]
        _ = χ (lam0 * x) * (χ (lam0 * x) - 1) * ((ρ : ℝ) * y₀.B ρ + y₀.yh ν x) +
            χ (lam0 * x) ^ 2 * z.2 x := by ring
        _ = χ (lam0 * x) * (χ (lam0 * x) - 1) * ((ρ : ℝ) * y₀.B ρ + y₀.yh ν x) + z.2 x := by
            rw [hχz2]
    unfold ChartState.augUv
    rw [hcutV, hb_eq, hphiV .frame1, hphiV .frame2, hphiV .fast, hphiV .amp]
    unfold familyB0 sumV; dsimp only; ring

/-- Compact-support uniform-in-`X` continuity from joint continuity: if `G : (Fin 4 → ℝ) → ℝ → ℝ`
vanishes for `|X| ≥ R₀` (`R₀ > 0`) and `(α, X) ↦ G α X` is jointly continuous on
`box × [-R₀, R₀]`, then at every `α0 ∈ box` and `ε > 0`, `∃ δ > 0` such that
`∀ α ∈ box, (∀ i, |α i - α0 i| < δ) → ∀ X, |G α X - G α0 X| < ε`. -/
lemma uniform_cont_of_compact_support {box : Set (Fin 4 → ℝ)} {R₀ : ℝ} (hR₀ : 0 < R₀)
    {G : (Fin 4 → ℝ) → ℝ → ℝ}
    (hsupp : ∀ α ∈ box, ∀ X : ℝ, R₀ ≤ |X| → G α X = 0)
    (hcont : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => G p.1 p.2) (box ×ˢ Icc (-R₀) R₀))
    {α0 : Fin 4 → ℝ} (hα0 : α0 ∈ box) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ α ∈ box, (∀ i : Fin 4, |α i - α0 i| < δ) → ∀ X : ℝ, |G α X - G α0 X| < ε := by
  have hcomp : IsCompact (Icc (-R₀) R₀) := isCompact_Icc
  have hcov : ∀ X : Icc (-R₀) R₀, ∃ r > 0,
      ∀ α ∈ box, (∀ i : Fin 4, |α i - α0 i| < r) →
        ∀ Y ∈ Icc (-R₀) R₀, |Y - X.1| < r → |G α Y - G α0 X.1| < ε / 2 := by
    intro X
    have hc := Metric.continuousWithinAt_iff.mp (hcont (α0, X.1) ⟨hα0, X.2⟩) (ε / 2) (half_pos hε)
    obtain ⟨r, hr0, hr⟩ := hc
    refine ⟨r, hr0, fun α hα hαd Y hY hYd => ?_⟩
    have hdist : dist (α, Y) (α0, X.1) < r := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, by rwa [Real.dist_eq]⟩
      rw [dist_pi_lt_iff hr0]
      intro i; rw [Real.dist_eq]; exact hαd i
    have hres := hr ⟨hα, hY⟩ hdist
    rwa [Real.dist_eq] at hres
  choose r hr0 hr using hcov
  let U : Icc (-R₀) R₀ → Set ℝ := fun X => Metric.ball X.1 (r X)
  have hU_open : ∀ X : Icc (-R₀) R₀, IsOpen (U X) := fun _ => Metric.isOpen_ball
  have hU_cov : Icc (-R₀) R₀ ⊆ ⋃ X : Icc (-R₀) R₀, U X := fun X hX =>
    mem_iUnion.mpr ⟨⟨X, hX⟩, Metric.mem_ball_self (hr0 ⟨X, hX⟩)⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover U hU_open hU_cov
  have ht_ne : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : (0 : ℝ) ∈ Icc (-R₀) R₀ := ⟨by linarith, by linarith⟩
    have := ht h0
    simp [hemp] at this
  let δ : ℝ := t.inf' ht_ne r
  have hδ0 : 0 < δ := (Finset.lt_inf'_iff ht_ne).mpr fun X _ => hr0 X
  refine ⟨δ, hδ0, fun α hα hαd X => ?_⟩
  by_cases hX : X ∈ Icc (-R₀) R₀
  · have hmem := ht hX
    simp only [mem_iUnion] at hmem
    obtain ⟨Xk, hXk_mem, hX_ball⟩ := hmem
    have hδ_le : δ ≤ r Xk := Finset.inf'_le _ hXk_mem
    have hX_dist : |X - Xk.1| < r Xk := by
      rw [Metric.mem_ball, Real.dist_eq] at hX_ball; exact hX_ball
    have h1 := hr Xk α hα (fun i => lt_of_lt_of_le (hαd i) hδ_le) X hX hX_dist
    have h2 := hr Xk α0 hα0 (fun i => by simp [hr0 Xk]) X hX hX_dist
    calc |G α X - G α0 X| = |(G α X - G α0 Xk.1) - (G α0 X - G α0 Xk.1)| := by ring_nf
      _ ≤ |G α X - G α0 Xk.1| + |G α0 X - G α0 Xk.1| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  · have hR_le : R₀ ≤ |X| := by
      by_contra hlt; push Not at hlt
      exact hX ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
    rw [hsupp α hα X hR_le, hsupp α0 hα0 X hR_le, sub_self, abs_zero]
    exact hε

/-- If `f X = 0` for all `|X| ≥ R`, then `iteratedDeriv k f X = 0` for all `|X| ≥ R + 1`. -/
lemma iteratedDeriv_zero_outside {f : ℝ → ℝ} {R : ℝ}
    (hzero : ∀ X : ℝ, R ≤ |X| → f X = 0) (k : ℕ) {X : ℝ} (hX : R + 1 ≤ |X|) :
    iteratedDeriv k f X = 0 := by
  have hev : f =ᶠ[𝓝 X] fun _ => (0 : ℝ) := by
    have hopen : IsOpen {Y : ℝ | R < |Y|} := isOpen_lt continuous_const continuous_abs
    have hmem : {Y : ℝ | R < |Y|} ∈ 𝓝 X := hopen.mem_nhds (show R < |X| by linarith)
    exact Filter.mem_of_superset hmem fun Y hY => hzero Y (le_of_lt hY)
  rw [hev.iteratedDeriv_eq k]
  have hconst : ∀ n : ℕ, iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
    intro n; induction n with
    | zero => ext _; simp
    | succ n ih => ext y; rw [iteratedDeriv_succ, ih, deriv_const]
  exact congrFun (hconst k) X

/-! ### 67. Lemma `rc9:negl` (paper line 29745) -/

namespace Need

/-- Literal Parts III–IV operator & profile inputs for **Lemma `rc9:negl` (#67)**
(paper lines 29745–29824):
1. Standing `(H1)–(H9)` profile bounds (`ProfileHypH1_H9`) for `PF` at any fixed cut `K` once `β`
   is large, monotonicity `refA ν β₀ ≤ refA ν β` and `refP ν β₀ ≤ refP ν β` for `β₀ ≤ β`,
   the frame/pin bounds `S.eig .frame2 ≥ a + μ`, `frameVarpi (S.eig .frame1) ≤ P^{ω₀/2}`,
   `|S.pinCoeff .amp| ≤ N(a) / P`, smoothness of `profF, profW, φ_i, χ_i`, and the base annulus
   envelope on `[Ξ₀, 2 Ξ₀]`.
2. Operator-level `(λ_* - 𝒜_β)` `prepFnNorm` estimates on `u₀ = V_base - ϱ` and `Q u₀` across
   `β ≥ β₀` (plus `|ψ_i(u₀)| ≤ P₀^2 ‖u₀‖_{X²}` and central-mode transfer), while `rc9_negl_of`
   directly proves `pinFnAt = 0` (via `pin_vanishes_of_support`), `x2Norm` bounds (via
   `gaussian_Xc_le`, `x2Norm_tail_poly3_le`, `CutsK2`, `rc9_frames_of`, `rc9_fast_of`, `rc9_amp_of`),
   and combines all contributions via `RC9Frames.four_quarters`. -/
def NeglInputs {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∃ (Np : PosPoly) (ch Cf cf ηh : ℝ) (Naux : PosPoly),
    0 < ch ∧ 0 < Cf ∧ 0 < cf ∧
    (∀ Cbig : CutsData, ∃ βH : ℝ, βmin ≤ βH ∧
      ∀ β ≥ βH, ProfileHypH1_H9 ν β Cbig Np ch Cf cf ηh) ∧
    (∃ βmono : ℝ, βmin ≤ βmono ∧
      ∀ β₀ β (hβ₀ : βmin ≤ β₀) (_hβ : βmin ≤ β), βmono ≤ β₀ → β₀ ≤ β →
        let a₀ := refA ν β₀; let P₀ := refP ν β₀
        let S₀ := PF.five β₀ hβ₀
        a₀ ≤ refA ν β ∧ P₀ ≤ refP ν β ∧
        a₀ + refMu ν β₀ ≤ S₀.eig .frame2 ∧
        frameVarpi ν β₀ (S₀.eig .frame1) Np ≤ P₀ ^ (omega0 ρ / 2) ∧
        |S₀.pinCoeff .amp| ≤ Naux.eval a₀ / P₀ ∧
        (∀ i ∈ centralModes,
          ContDiff ℝ ∞ (S₀.phiU i) ∧ ContDiff ℝ ∞ (S₀.phiV i)) ∧
        (∀ i ∈ selectedModes,
          ContDiff ℝ ∞ (S₀.chiU i) ∧ ContDiff ℝ ∞ (S₀.chiV i)) ∧
        ContDiff ℝ ∞ (profF ν β₀) ∧ ContDiff ℝ ∞ (profW ν β₀) ∧
        (∀ K₀ ∈ Icc C.Kminus C.Kplus, ∀ h₀ : ℝ, |h₀| ≤ 1 →
          let y₀ : ChartState := ⟨β₀, K₀, h₀, 0, 0⟩
          C.Xc + 1 ≤ y₀.Xi ρ C.R ∧
          ∀ x ∈ Icc (y₀.Xi ρ C.R) (2 * y₀.Xi ρ C.R),
            |profF ν β₀ x| + |(ρ : ℝ) * y₀.B ρ + y₀.yh ν x| ≤
              Naux.eval a₀ * (y₀.B ρ + 1) * (1 + x))) ∧
    (∀ (M₀ Pf Pamp : PosPoly), 1 ≤ Pf.coeff 0 → 1 ≤ Pamp.coeff 0 →
      ∃ βop : ℝ, βmin ≤ βop ∧
        ∀ (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀),
          βop ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
          ∀ α : Fin 4 → ℝ, InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
            let S₀ := PF.five β₀ hβ₀
            let P₀ := refP ν β₀
            let a₀ := refA ν β₀
            let y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ α
            let lam0 := y₀.lam ρ
            let VbaseU := fun x => χ (lam0 * x) * (χ (lam0 * x) - 1) * profF ν β₀ x
            let VbaseV := fun x => χ (lam0 * x) * (χ (lam0 * x) - 1) * ((ρ : ℝ) * y₀.B ρ + y₀.yh ν x)
            let sumU := fun x =>
              α 0 * S₀.chiU .frame1 x + α 1 * S₀.chiU .frame2 x +
                α 2 * S₀.chiU .fast x + α 3 * S₀.chiU .amp x
            let sumV := fun x =>
              α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x +
                α 2 * S₀.chiV .fast x + α 3 * S₀.chiV .amp x
            let z := familyZ PF C β₀ hβ₀ α
            let u0u := fun x => VbaseU x - (sumU x - z.1 x)
            let u0v := fun x => VbaseV x - (sumV x - z.2 x)
            let Qu0u := fun x => u0u x -
              S₀.psiFn .weak u0u u0v * S₀.phiU .weak x - S₀.psiFn .amp u0u u0v * S₀.phiU .amp x
            let Qu0v := fun x => u0v x -
              S₀.psiFn .weak u0u u0v * S₀.phiV .weak x - S₀.psiFn .amp u0u u0v * S₀.phiV .amp x
            (∀ i ∈ centralModes,
              |S₀.psiFn i u0u u0v| ≤ P₀ ^ 2 * x2Norm a₀ u0u u0v) ∧
            ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
              let a := refA ν β
              let P := refP ν β
              let S := PF.five β hβ
              let u0X : H2Space a := (R10.toLpOU a (fun x => (u0u x : ℂ)), R10.toLpOU a (fun x => (u0v x : ℂ)))
              let Qu0X : H2Space a := (R10.toLpOU a (fun x => (Qu0u x : ℂ)), R10.toLpOU a (fun x => (Qu0v x : ℂ)))
              (∃ hdom : u0X ∈ (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha),
                ∀ lamStar ∈ Icc (a / 2) (3 * a),
                  let res := (lamStar : ℂ) • u0X - S.artOp ⟨u0X, hdom⟩
                  let resU := fun x => (ouRep (PF.coupled β hβ).ha res.1 |x|).re
                  let resV := fun x => (ouRep (PF.coupled β hβ).ha res.2 |x|).re
                  prepFnNorm a P C.H C.Jsp C.Kout resU resV ≤
                    (1 / 2) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4))) ∧
              (∃ hdomQ : Qu0X ∈ (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha),
                (∀ i ∈ centralModes,
                  P * |pinFnAt wPin ν β (S₀.phiU i) (S₀.phiV i)| +
                    √P * x2Norm a (S₀.phiU i) (S₀.phiV i) ≤
                    P₀ ^ 3 * (P / P₀) ^ (C.H + 4)) ∧
                ∀ lamStar ∈ Icc (a / 2) (3 * a),
                  let resQ := (lamStar : ℂ) • Qu0X - S.artOp ⟨Qu0X, hdomQ⟩
                  let resQU := fun x => (ouRep (PF.coupled β hβ).ha resQ.1 |x|).re
                  let resQV := fun x => (ouRep (PF.coupled β hβ).ha resQ.2 |x|).re
                  prepFnNorm a P C.H C.Jsp C.Kout resQU resQV ≤
                    (1 / 2) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) ∧
                  pinFnAt wPin ν β Qu0u Qu0v =
                    pinFnAt wPin ν β u0u u0v -
                      S₀.psiFn .weak u0u u0v * pinFnAt wPin ν β (S₀.phiU .weak) (S₀.phiV .weak) -
                      S₀.psiFn .amp u0u u0v * pinFnAt wPin ν β (S₀.phiU .amp) (S₀.phiV .amp) ∧
                  x2Norm a Qu0u Qu0v ≤
                    x2Norm a u0u u0v +
                      |S₀.psiFn .weak u0u u0v| * x2Norm a (S₀.phiU .weak) (S₀.phiV .weak) +
                      |S₀.psiFn .amp u0u u0v| * x2Norm a (S₀.phiU .amp) (S₀.phiV .amp)))

end Need

private lemma prod9_bounds {x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ}
    (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (h5 : 0 ≤ x5)
    (h6 : 0 ≤ x6) (h7 : 0 ≤ x7) (h8 : 0 ≤ x8) (h9 : 0 ≤ x9) :
    let P := (1 + x1) * (1 + x2) * (1 + x3) * (1 + x4) * (1 + x5) *
      (1 + x6) * (1 + x7) * (1 + x8) * (1 + x9)
    1 ≤ P ∧ x1 ≤ P ∧ x2 ≤ P ∧ x3 ≤ P ∧ x4 ≤ P ∧ x5 ≤ P ∧ x6 ≤ P ∧ x7 ≤ P ∧ x8 ≤ P ∧ x9 ≤ P := by
  intro P
  have p1 : 1 ≤ 1 + x1 := by linarith
  have p2 : 1 ≤ 1 + x2 := by linarith
  have p3 : 1 ≤ 1 + x3 := by linarith
  have p4 : 1 ≤ 1 + x4 := by linarith
  have p5 : 1 ≤ 1 + x5 := by linarith
  have p6 : 1 ≤ 1 + x6 := by linarith
  have p7 : 1 ≤ 1 + x7 := by linarith
  have p8 : 1 ≤ 1 + x8 := by linarith
  have p9 : 1 ≤ 1 + x9 := by linarith
  have q2 : 1 ≤ (1 + x1) * (1 + x2) := one_le_mul_of_one_le_of_one_le p1 p2
  have q3 : 1 ≤ (1 + x1) * (1 + x2) * (1 + x3) := one_le_mul_of_one_le_of_one_le q2 p3
  have q4 : 1 ≤ (1 + x1) * (1 + x2) * (1 + x3) * (1 + x4) := one_le_mul_of_one_le_of_one_le q3 p4
  have q5 : 1 ≤ (1 + x1) * (1 + x2) * (1 + x3) * (1 + x4) * (1 + x5) := one_le_mul_of_one_le_of_one_le q4 p5
  have q6 : 1 ≤ (1 + x1) * (1 + x2) * (1 + x3) * (1 + x4) * (1 + x5) * (1 + x6) := one_le_mul_of_one_le_of_one_le q5 p6
  have q7 : 1 ≤ (1 + x1) * (1 + x2) * (1 + x3) * (1 + x4) * (1 + x5) * (1 + x6) * (1 + x7) := one_le_mul_of_one_le_of_one_le q6 p7
  have q8 : 1 ≤ (1 + x1) * (1 + x2) * (1 + x3) * (1 + x4) * (1 + x5) * (1 + x6) * (1 + x7) * (1 + x8) := one_le_mul_of_one_le_of_one_le q7 p8
  have q9 : 1 ≤ P := one_le_mul_of_one_le_of_one_le q8 p9
  have step : ∀ a b : ℝ, 0 ≤ a → 1 ≤ b → a ≤ a * b := fun _ _ ha hb => le_mul_of_one_le_right ha hb
  have r8 : ∀ a : ℝ, 0 ≤ a → a ≤ (1 + x1) * (1 + x2) * (1 + x3) * (1 + x4) * (1 + x5) * (1 + x6) * (1 + x7) * (1 + x8) → a ≤ P :=
    fun _ _ h => h.trans (step _ _ (by positivity) p9)
  have r7 : ∀ a : ℝ, 0 ≤ a → a ≤ (1 + x1) * (1 + x2) * (1 + x3) * (1 + x4) * (1 + x5) * (1 + x6) * (1 + x7) → a ≤ P :=
    fun _ ha h => r8 _ ha (h.trans (step _ _ (by positivity) p8))
  have r6 : ∀ a : ℝ, 0 ≤ a → a ≤ (1 + x1) * (1 + x2) * (1 + x3) * (1 + x4) * (1 + x5) * (1 + x6) → a ≤ P :=
    fun _ ha h => r7 _ ha (h.trans (step _ _ (by positivity) p7))
  have r5 : ∀ a : ℝ, 0 ≤ a → a ≤ (1 + x1) * (1 + x2) * (1 + x3) * (1 + x4) * (1 + x5) → a ≤ P :=
    fun _ ha h => r6 _ ha (h.trans (step _ _ (by positivity) p6))
  have r4 : ∀ a : ℝ, 0 ≤ a → a ≤ (1 + x1) * (1 + x2) * (1 + x3) * (1 + x4) → a ≤ P :=
    fun _ ha h => r5 _ ha (h.trans (step _ _ (by positivity) p5))
  have r3 : ∀ a : ℝ, 0 ≤ a → a ≤ (1 + x1) * (1 + x2) * (1 + x3) → a ≤ P :=
    fun _ ha h => r4 _ ha (h.trans (step _ _ (by positivity) p4))
  have r2 : ∀ a : ℝ, 0 ≤ a → a ≤ (1 + x1) * (1 + x2) → a ≤ P :=
    fun _ ha h => r3 _ ha (h.trans (step _ _ (by positivity) p3))
  have r1 : ∀ a : ℝ, 0 ≤ a → a ≤ 1 + x1 → a ≤ P :=
    fun _ ha h => r2 _ ha (h.trans (step _ _ (by positivity) p2))
  exact ⟨q9,
    r1 _ h1 (by linarith),
    r2 _ h2 ((show x2 ≤ 1 + x2 by linarith).trans (le_mul_of_one_le_left (by linarith) p1)),
    r3 _ h3 ((show x3 ≤ 1 + x3 by linarith).trans (le_mul_of_one_le_left (by linarith) q2)),
    r4 _ h4 ((show x4 ≤ 1 + x4 by linarith).trans (le_mul_of_one_le_left (by linarith) q3)),
    r5 _ h5 ((show x5 ≤ 1 + x5 by linarith).trans (le_mul_of_one_le_left (by linarith) q4)),
    r6 _ h6 ((show x6 ≤ 1 + x6 by linarith).trans (le_mul_of_one_le_left (by linarith) q5)),
    r7 _ h7 ((show x7 ≤ 1 + x7 by linarith).trans (le_mul_of_one_le_left (by linarith) q6)),
    r8 _ h8 ((show x8 ≤ 1 + x8 by linarith).trans (le_mul_of_one_le_left (by linarith) q7)),
    (show x9 ≤ 1 + x9 by linarith).trans (le_mul_of_one_le_left (by linarith) q8)⟩

set_option maxHeartbeats 2400000 in
/-- Helper: **Lemma `rc9:negl` (#67)** given `rc9_Qfree_statement'`, `rc9_frames_statement'`,
`rc9_fast_statement'`, `rc9_amp_statement'`, `uc8_fastcol_statement'`, and `Need.NeglInputs`. -/
theorem rc9_negl_of_cols {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hQfree : rc9_Qfree_statement' PF)
    (hFrames : rc9_frames_statement' PF)
    (hFast : rc9_fast_statement' PF)
    (hAmp : ∀ C' : CutsData, rc9_amp_statement' PF C')
    (hFastCol : uc8_fastcol_statement' PF)
    (hIn : Need.NeglInputs PF ρ C χ) :
    rc9_negl_statement' PF ρ C χ := by
  intro hν1 hν2 hρ hpL hK2 hχ M₀ Pf Pamp hPf1 hPamp1
  have hν0 : 0 < ν := by linarith
  have hν_ge23 : 2 / 3 ≤ ν := hν1.le
  have hν_mem : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith, hν2.le⟩
  have hρR : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hp_gt1 : 1 < pExp ρ := by
    unfold pExp; rw [one_lt_div (by linarith : (0 : ℝ) < (ρ : ℝ) - 1)]; linarith
  have hω₀_pos : 0 < omega0 ρ := by unfold omega0; linarith
  -- Extract inputs
  obtain ⟨NpK2, NK2, βK2, hβK2_min, hK2_bd⟩ := hK2
  obtain ⟨Np, ch, Cf, cf, ηh, Naux, hch, hCf, hcf, hProfAll, ⟨βmono, hβmono_min, hMono⟩, hOpAll⟩ :=
    hIn hν1 hν2 hρ hpL hχ
  obtain ⟨βop, hβop_min, hOp⟩ := hOpAll M₀ Pf Pamp hPf1 hPamp1
  obtain ⟨Mstar, _hMstar, hQfM⟩ := hQfree hν_ge23 hν2 Np ch Cf cf ηh hch hCf hcf
  obtain ⟨Kstar_fr, _hKfr, hFrK⟩ := hFrames hν_ge23 hν2 Np ch Cf cf ηh 6 hch hCf hcf (by norm_num)
  obtain ⟨_c₂, _hc₂, hFast_c⟩ := hFast hν_ge23 hν2
  obtain ⟨Kstar_fa, _hKfa, hFaK⟩ := hFast_c Np ch Cf cf ηh 6 hch hCf hcf (by norm_num)
  obtain ⟨Kf_fc, Kstar_fc, _hKf_fc, _hKstar_fc, hFcC⟩ :=
    hFastCol hν_ge23 hν2 Np ch Cf cf ηh 6 hch hCf hcf (by norm_num)
  obtain ⟨βCF, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  -- Construct `Cbig` dominating `C.K`, `Kstar_fr`, `Kstar_fa`, `Kstar_fc`, `Mstar`, `Kf_fc`
  set Kin_b : ℝ := max 146 Kf_fc
  set M_b : ℝ := max (max 149 Mstar) (Kin_b + 3)
  have hMb_ge : max 149 (Kin_b + 3) ≤ M_b :=
    max_le ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)
  set Kbig : ℝ := max (max (max Kstar_fr Kstar_fa) (max Kstar_fc (C.K + 2)))
    (max (8 * (Kin_b + |innerC0| + 1) + 2) (4 * (M_b + 1) + 3 * |innerC0| + 1)) + 2
  have hKbig_K : max (8 * (Kin_b + |innerC0| + 1) + 2) (4 * (M_b + 1) + 3 * |innerC0| + 1) ≤ Kbig + 2 := by
    have h1 := le_max_right (max (max Kstar_fr Kstar_fa) (max Kstar_fc (C.K + 2)))
      (max (8 * (Kin_b + |innerC0| + 1) + 2) (4 * (M_b + 1) + 3 * |innerC0| + 1))
    unfold Kbig; linarith
  let Cbig : CutsData := cutsDataWithKKinM (Kbig + 2) Kin_b M_b (le_max_left _ _) hMb_ge hKbig_K
  have hKbig_ge_K : C.K + 2 ≤ Kbig := by
    have h1 : C.K + 2 ≤ max Kstar_fc (C.K + 2) := le_max_right _ _
    have h2 : max Kstar_fc (C.K + 2) ≤ max (max Kstar_fr Kstar_fa) (max Kstar_fc (C.K + 2)) := le_max_right _ _
    have h3 : max (max Kstar_fr Kstar_fa) (max Kstar_fc (C.K + 2)) ≤
        max (max (max Kstar_fr Kstar_fa) (max Kstar_fc (C.K + 2)))
          (max (8 * (Kin_b + |innerC0| + 1) + 2) (4 * (M_b + 1) + 3 * |innerC0| + 1)) := le_max_left _ _
    unfold Kbig; linarith only [h1, h2, h3]
  have hKbig_pos : 0 < Kbig := by linarith only [hKbig_ge_K, C.hK_ge_Kf, C.hKf]
  obtain ⟨βH, hβH_min, hProf⟩ := hProfAll Cbig
  obtain ⟨_Nqf, βqf, hβqf_min, hQf⟩ :=
    hQfM Cbig (by rw [cutsDataWithKKinM_M]; exact (le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨Nfc, βfc, hβfc_min, hFc⟩ :=
    hFcC Cbig (by rw [cutsDataWithKKinM_H]) (by rw [cutsDataWithKKinM_Kin]; exact le_max_right _ _)
      (by
        rw [cutsDataWithKKinM_K]
        have h1 : Kstar_fc ≤ max Kstar_fc (C.K + 2) := le_max_left _ _
        have h2 : max Kstar_fc (C.K + 2) ≤ max (max Kstar_fr Kstar_fa) (max Kstar_fc (C.K + 2)) := le_max_right _ _
        have h3 : max (max Kstar_fr Kstar_fa) (max Kstar_fc (C.K + 2)) ≤
            max (max (max Kstar_fr Kstar_fa) (max Kstar_fc (C.K + 2)))
              (max (8 * (Kin_b + |innerC0| + 1) + 2) (4 * (M_b + 1) + 3 * |innerC0| + 1)) := le_max_left _ _
        unfold Kbig; linarith only [h1, h2, h3])
  obtain ⟨Nfr, βfr, hβfr_min, hFr⟩ := hFrK Cbig Kbig (by rw [cutsDataWithKKinM_H])
    (by
      have h1 : Kstar_fr ≤ max Kstar_fr Kstar_fa := le_max_left _ _
      have h2 : max Kstar_fr Kstar_fa ≤ max (max Kstar_fr Kstar_fa) (max Kstar_fc (C.K + 2)) := le_max_left _ _
      have h3 : max (max Kstar_fr Kstar_fa) (max Kstar_fc (C.K + 2)) ≤
          max (max (max Kstar_fr Kstar_fa) (max Kstar_fc (C.K + 2)))
            (max (8 * (Kin_b + |innerC0| + 1) + 2) (4 * (M_b + 1) + 3 * |innerC0| + 1)) := le_max_left _ _
      unfold Kbig; linarith only [h1, h2, h3])
    (by rw [cutsDataWithKKinM_K]; linarith)
  obtain ⟨Nfa, βfa, hβfa_min, hFa⟩ := hFaK Cbig Kbig (by rw [cutsDataWithKKinM_H])
    (by
      have h1 : Kstar_fa ≤ max Kstar_fr Kstar_fa := le_max_right _ _
      have h2 : max Kstar_fr Kstar_fa ≤ max (max Kstar_fr Kstar_fa) (max Kstar_fc (C.K + 2)) := le_max_left _ _
      have h3 : max (max Kstar_fr Kstar_fa) (max Kstar_fc (C.K + 2)) ≤
          max (max (max Kstar_fr Kstar_fa) (max Kstar_fc (C.K + 2)))
            (max (8 * (Kin_b + |innerC0| + 1) + 2) (4 * (M_b + 1) + 3 * |innerC0| + 1)) := le_max_left _ _
      unfold Kbig; linarith only [h1, h2, h3])
    (by rw [cutsDataWithKKinM_K]; linarith)
  obtain ⟨Namp, βamp, hβamp_min, hAmp'⟩ := hAmp Cbig (by linarith) hν2
  -- Build opaque combined polynomials (avoiding `whnf` blowup)
  obtain ⟨Ntot, hNtot_all⟩ : ∃ Ntot : PosPoly, ∀ x,
      Ntot.eval x =
        (1 + Np.eval x) * (1 + NpK2.eval x) * (1 + NK2.eval x) * (1 + Nfr.eval x) *
          (1 + Nfa.eval x) * (1 + Namp.eval x) * (1 + Nfc.eval x) * (1 + Naux.eval x) *
          (1 + M₀.eval x) := by
    let p1 := (PosPoly.const 1 one_pos).add Np
    let p2 := (PosPoly.const 1 one_pos).add NpK2
    let p3 := (PosPoly.const 1 one_pos).add NK2
    let p4 := (PosPoly.const 1 one_pos).add Nfr
    let p5 := (PosPoly.const 1 one_pos).add Nfa
    let p6 := (PosPoly.const 1 one_pos).add Namp
    let p7 := (PosPoly.const 1 one_pos).add Nfc
    let p8 := (PosPoly.const 1 one_pos).add Naux
    let p9 := (PosPoly.const 1 one_pos).add M₀
    exact ⟨p1.mul (p2.mul (p3.mul (p4.mul (p5.mul (p6.mul (p7.mul (p8.mul p9))))))), fun x => by
      simp only [p1, p2, p3, p4, p5, p6, p7, p8, p9, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
      ring⟩
  let Npow_exp : ℕ := Nat.ceil (C.H0 + C.H + 8)
  obtain ⟨Nbig, hNbig_all⟩ : ∃ Nbig : PosPoly, ∀ x,
      Nbig.eval x = (1 + Np.eval x) ^ Npow_exp * (1 + Ntot.eval x) ^ 4 := by
    let pA := ((PosPoly.const 1 one_pos).add Np).pow Npow_exp
    let pB := ((PosPoly.const 1 one_pos).add Ntot).pow 4
    exact ⟨pA.mul pB, fun x => by
      simp only [pA, pB, PosPoly.eval_mul, PosPoly.eval_pow, PosPoly.eval_add, PosPoly.eval_const]⟩
  set C_Xc : ℝ := Real.exp (C.Xc ^ 2 / 4)
  set Cscale : ℝ := 10 ^ 7 * C_Xc * (1 + C.Xc) ^ 6 * (1 + C.Kplus) ^ 2 + 10 ^ 7
  obtain ⟨A_big, _hAbig, hA_big⟩ := exists_poly_le_exp_half Nbig Cscale
  -- Also ensure `4 * P₀^(-ω₀) ≤ 1/8` (`a₀ ≥ 2 * log 32 / ω₀ + 2`), and `(2 Naux + 1/4) * Δ₀ ≤ 1/8`
  -- Wait: `Δ₀ = M₀(a₀) β₀^{1 - p}` where `a₀ ≤ 3 log β₀` -> `M₀(a₀) * Naux(a₀) ≤ exp((p-1)/2 * log β₀)`
  -- Even simpler: `exp((p - 1) * a₀ / 6) ≤ β₀^(p - 1)` since `a₀ ≤ 3 log β₀` -> `a₀ / 3 ≤ log β₀`!
  obtain ⟨Ndel, hNdel_all⟩ : ∃ Ndel : PosPoly, ∀ x, Ndel.eval x = 16 * (2 * Naux.eval x + 1) * M₀.eval x := by
    let p1 := (PosPoly.const 16 (by norm_num)).mul (((PosPoly.const 2 (by norm_num)).mul Naux).add (PosPoly.const 1 one_pos))
    exact ⟨p1.mul M₀, fun x => by simp only [p1, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]⟩
  obtain ⟨A_del, hA_del⟩ :=
    posPoly_mul_exp_neg_eventually_lt_one Ndel (show (0 : ℝ) < (pExp ρ - 1) / 3 by linarith)
  -- Ensure `y₀.B ρ ≤ P₀` (since `B₀ = (β₀ / (ρ K₀))^p ≤ β₀^p ≤ P₀^2`? Wait: `P₀ ≥ β₀`, and `p < 3/2`,
  -- so `B₀ ≤ (β₀ / (2 K_-))^p ≤ β₀^2 ≤ P₀^2` when `1 ≤ ρ * K_-` or `K_-^(-p) ≤ β₀^(2 - p)`!)
  set βB_cut : ℝ := (1 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ + 16
  set A_cut : ℝ := max (max (max A_big A_del) (max 200 (2 * Real.log 32 / omega0 ρ + 4)))
    (192 * (Kbig + |innerC0| + 1))
  set βstar : ℝ :=
    max (max (max (max βK2 βmono) (max βop βH)) (max (max βqf βfc) (max βfr βfa)))
      (max (max βamp βCF) (max (Real.exp A_cut) βB_cut))
  have hβstar_min : βmin ≤ βstar :=
    hβK2_min.trans ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _))
  refine ⟨βstar, hβstar_min, fun β₀ K₀ hβ₀ hβ₀s hKlo hKhi α hα => ?_⟩
  have hβ_K2 : βK2 ≤ β₀ := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_mono : βmono ≤ β₀ := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_op : βop ≤ β₀ := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_H : βH ≤ β₀ := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_qf : βqf ≤ β₀ := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_fc : βfc ≤ β₀ := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_fr : βfr ≤ β₀ := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_fa : βfa ≤ β₀ := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_amp : βamp ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ₀s
  have hβ_CF : βCF ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ₀s
  have hβ_Ac : Real.exp A_cut ≤ β₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ₀s
  have hβ_B : βB_cut ≤ β₀ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ₀s
  have CF₀ := hCF β₀ hβ_CF ν hν_mem
  have hH₀ := hProf β₀ hβ_H
  have hMono₀ := hMono β₀ β₀ hβ₀ hβ₀ hβ_mono le_rfl
  have hQf₀ := hQf β₀ hβ₀ hβ_qf hH₀
  have hFc₀ := hFc β₀ hβ₀ hβ_fc hH₀ (hQf₀.1 .fast (by simp [unstableModes]))
  have hFr₀ := hFr β₀ hβ₀ hβ_fr hH₀
  have hFa₀ := hFa β₀ hβ₀ hβ_fa hH₀
  have hAmp₀ := hAmp' β₀ hβ₀ hβ_amp
  have hK2₀ := hK2_bd β₀ hβ₀ hβ_K2
  obtain ⟨hPsi_bd, hOp_β⟩ := hOp β₀ K₀ hβ₀ hβ_op hKlo hKhi α hα
  clear hQfree hFrames hFast hAmp hFastCol hIn hProfAll hOpAll hQfM hFcC hFrK hFaK hFast_c
    hCF hProf hOp hQf hFc hFr hFa hAmp' hK2_bd
  set a₀ := refA ν β₀
  set P₀ := refP ν β₀
  set S₀ := PF.five β₀ hβ₀
  set y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ α
  set lam0 := y₀.lam ρ
  set f0 := profF ν β₀
  set yh0 := y₀.yh ν
  set Δ₀ := deltaScale M₀ ρ a₀ β₀
  set Δb₀ := deltaFlat ρ P₀ Δ₀
  set VbaseU : ℝ → ℝ := fun x => χ (lam0 * x) * (χ (lam0 * x) - 1) * f0 x
  set VbaseV : ℝ → ℝ := fun x => χ (lam0 * x) * (χ (lam0 * x) - 1) * ((ρ : ℝ) * y₀.B ρ + yh0 x)
  set sumU : ℝ → ℝ := fun x =>
    α 0 * S₀.chiU .frame1 x + α 1 * S₀.chiU .frame2 x +
      α 2 * S₀.chiU .fast x + α 3 * S₀.chiU .amp x
  set sumV : ℝ → ℝ := fun x =>
    α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x +
      α 2 * S₀.chiV .fast x + α 3 * S₀.chiV .amp x
  set z := familyZ PF C β₀ hβ₀ α
  set ϱu : ℝ → ℝ := fun x => sumU x - z.1 x
  set ϱv : ℝ → ℝ := fun x => sumV x - z.2 x
  set u0u : ℝ → ℝ := fun x => VbaseU x - ϱu x
  set u0v : ℝ → ℝ := fun x => VbaseV x - ϱv x
  set Qu0u : ℝ → ℝ := fun x => u0u x -
    S₀.psiFn .weak u0u u0v * S₀.phiU .weak x - S₀.psiFn .amp u0u u0v * S₀.phiU .amp x
  set Qu0v : ℝ → ℝ := fun x => u0v x -
    S₀.psiFn .weak u0u u0v * S₀.phiV .weak x - S₀.psiFn .amp u0u u0v * S₀.phiV .amp x
  have ha₀50 : 50000 ≤ a₀ := CF₀.ha
  have ha₀0 : 0 < a₀ := by linarith
  have hP₀b : 10 ^ 8 ≤ P₀ := CF₀.hPb
  have hP₀1 : 1 < P₀ := by linarith
  have hP₀0 : 0 < P₀ := by linarith
  have hβ₀16 : 16 ≤ β₀ := by
    have : 0 ≤ (1 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ :=
      Real.rpow_nonneg (div_nonneg zero_le_one (mul_nonneg (by linarith) C.hKminus_pos.le)) _
    unfold βB_cut at hβ_B; linarith
  have hβ₀_pos : 0 < β₀ := by linarith
  have hAcut_le : A_cut ≤ a₀ := by
    have h1 : A_cut ≤ Real.log β₀ := by
      have := Real.log_le_log (Real.exp_pos A_cut) hβ_Ac; rwa [Real.log_exp] at this
    exact h1.trans CF₀.hloga
  have hP₀_pow3 : a₀ ^ 3 / 48 ≤ P₀ := by
    have h1 : a₀ ^ 3 / 48 ≤ Real.exp (a₀ / 2) := by
      have h2 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ a₀ / 2 by linarith) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at h2
      have e : (a₀ / 2) ^ 3 / (1 * 2 * 3) = a₀ ^ 3 / 48 := by ring
      have hn1 : 0 ≤ a₀ / 2 := by positivity
      have hn2 : 0 ≤ (a₀ / 2) ^ 2 / (1 * 2) := by positivity
      linarith
    exact h1.trans CF₀.hexpP
  have hlogP₀_le : Real.log P₀ ≤ 2 * a₀ := by
    have h1 : Real.log P₀ ≤ a₀ := CF₀.hlogP
    linarith only [h1, ha₀0]
  have hlogP₀_ge_half_a : a₀ / 2 ≤ Real.log P₀ := by
    have h1 := Real.log_le_log (Real.exp_pos _) CF₀.hexpP
    rwa [Real.log_exp] at h1
  have hNbig_le_P₀ : Cscale * Nbig.eval a₀ ≤ P₀ :=
    (hA_big a₀ ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hAcut_le)).trans CF₀.hexpP
  have hNp_pos : 0 < Np.eval a₀ := Np.eval_pos ha₀0.le
  have hNtot_all' := prod9_bounds (Np.eval_nonneg ha₀0.le) (NpK2.eval_nonneg ha₀0.le)
    (NK2.eval_nonneg ha₀0.le) (Nfr.eval_nonneg ha₀0.le) (Nfa.eval_nonneg ha₀0.le)
    (Namp.eval_nonneg ha₀0.le) (Nfc.eval_nonneg ha₀0.le) (Naux.eval_nonneg ha₀0.le)
    (M₀.eval_nonneg ha₀0.le)
  rw [← hNtot_all a₀] at hNtot_all'
  have hNtot_ge1 : 1 ≤ Ntot.eval a₀ := hNtot_all'.1
  have hNtot_dom : Np.eval a₀ ≤ Ntot.eval a₀ ∧ NpK2.eval a₀ ≤ Ntot.eval a₀ ∧
      NK2.eval a₀ ≤ Ntot.eval a₀ ∧ Nfr.eval a₀ ≤ Ntot.eval a₀ ∧
      Nfa.eval a₀ ≤ Ntot.eval a₀ ∧ Namp.eval a₀ ≤ Ntot.eval a₀ ∧
      Nfc.eval a₀ ≤ Ntot.eval a₀ ∧ Naux.eval a₀ ≤ Ntot.eval a₀ ∧
      M₀.eval a₀ ≤ Ntot.eval a₀ := hNtot_all'.2
  have hCscale_ge : 10 ^ 7 * C_Xc * (1 + C.Xc) ^ 6 * (1 + C.Kplus) ^ 2 ≤ Cscale ∧ 10 ^ 7 ≤ Cscale := by
    unfold Cscale
    exact ⟨by linarith, by linarith [show 0 ≤ 10 ^ 7 * C_Xc * (1 + C.Xc) ^ 6 * (1 + C.Kplus) ^ 2 by positivity]⟩
  have hNp_le_P₀ : Np.eval a₀ ≤ P₀ := by
    have h1 : 1 ≤ (1 + Np.eval a₀) ^ Npow_exp := one_le_pow₀ (by linarith)
    have h2 : 1 + Ntot.eval a₀ ≤ (1 + Ntot.eval a₀) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    have h3 : Ntot.eval a₀ ≤ Nbig.eval a₀ := by
      rw [hNbig_all a₀]
      have := le_mul_of_one_le_left (show (0 : ℝ) ≤ (1 + Ntot.eval a₀) ^ 4 by positivity) h1
      linarith
    have h4 : Nbig.eval a₀ ≤ Cscale * Nbig.eval a₀ :=
      le_mul_of_one_le_left (Nbig.eval_nonneg ha₀0.le) (by linarith [hCscale_ge.2])
    linarith [hNtot_dom.1]
  -- Prove `|2 * familyB0| ≤ 1/4` and `|y₀.h| ≤ 1` directly!
  have hΔ₀_pos : 0 < Δ₀ := mul_pos (M₀.eval_pos ha₀0.le) (Real.rpow_pos_of_pos hβ₀_pos _)
  have hΔ₀_le_M₀ : Δ₀ ≤ M₀.eval a₀ :=
    mul_le_of_le_one_right (M₀.eval_nonneg ha₀0.le)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
  have hPf_rec : Pf.recip a₀ ≤ 1 := by
    unfold PosPoly.recip; exact inv_le_one_of_one_le₀ (hPf1.trans (PosPoly.eval_ge_const Pf ha₀0.le))
  have hPamp_rec : Pamp.recip a₀ ≤ 1 := by
    unfold PosPoly.recip; exact inv_le_one_of_one_le₀ (hPamp1.trans (PosPoly.eval_ge_const Pamp ha₀0.le))
  have hΔb₀_le : Δb₀ ≤ Δ₀ :=
    mul_le_of_le_one_right hΔ₀_pos.le (Real.rpow_le_one_of_one_le_of_nonpos hP₀1.le (by linarith))
  have h4ω : 4 * P₀ ^ (-omega0 ρ) ≤ 1 / 8 := by
    have h1 : Real.log 32 ≤ omega0 ρ * Real.log P₀ := by
      have ha1 : 2 * Real.log 32 / omega0 ρ ≤ a₀ := by
        have hcut := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hAcut_le
        linarith
      have h2 : Real.log 32 / omega0 ρ ≤ Real.log P₀ := by
        have : 2 * Real.log 32 / omega0 ρ / 2 = Real.log 32 / omega0 ρ := by ring
        linarith only [ha1, hlogP₀_ge_half_a, this]
      exact (div_le_iff₀ hω₀_pos).mp h2 |>.trans (le_of_eq (mul_comm _ _))
    have h2 : Real.exp (-(omega0 ρ * Real.log P₀)) ≤ (32 : ℝ)⁻¹ := by
      rw [Real.exp_neg, ← Real.exp_log (by norm_num : (0 : ℝ) < 32)]
      exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr h1)
    have hpow : P₀ ^ (-omega0 ρ) = Real.exp (-(omega0 ρ * Real.log P₀)) := by
      rw [Real.rpow_def_of_pos hP₀0]; congr 1; ring
    rw [hpow]; linarith
  have h2fc : 2 * Nfc.eval a₀ / P₀ ≤ 1 / 8 := by
    rw [div_le_iff₀ hP₀0]
    have h1 : Ntot.eval a₀ ≤ Nbig.eval a₀ := by
      rw [hNbig_all a₀]
      have h1a : 1 ≤ (1 + Np.eval a₀) ^ Npow_exp := one_le_pow₀ (by linarith)
      have h1b : 1 + Ntot.eval a₀ ≤ (1 + Ntot.eval a₀) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      have := le_mul_of_one_le_left (show (0 : ℝ) ≤ (1 + Ntot.eval a₀) ^ 4 by positivity) h1a
      linarith
    have h2 : 10 ^ 7 * Nbig.eval a₀ ≤ P₀ :=
      (mul_le_mul_of_nonneg_right hCscale_ge.2 (Nbig.eval_nonneg ha₀0.le)).trans hNbig_le_P₀
    linarith only [h1, h2, hNtot_dom.2.2.2.2.2.2.1, Nbig.eval_nonneg ha₀0.le, Nfc.eval_nonneg ha₀0.le]
  have hb0_bd := familyB0_bound_of_alphaRange PF hβ₀ hα hFc₀.2.2.2.2.2.1 hMono₀.2.2.2.2.1
    hP₀1 ha₀0.le hΔ₀_pos hPf1 (Nfc.eval_nonneg ha₀0.le) (Naux.eval_nonneg ha₀0.le) h4ω h2fc
  have hb0_small : |familyB0 PF β₀ hβ₀ α| ≤ 1 / 8 := by
    have ha_del : A_del ≤ a₀ :=
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hAcut_le
    have hdel1 : Ndel.eval a₀ * Real.exp (-((pExp ρ - 1) / 3 * a₀)) < 1 := hA_del a₀ ha_del
    have hpow_le : β₀ ^ (1 - pExp ρ) ≤ Real.exp (-((pExp ρ - 1) / 3 * a₀)) := by
      rw [Real.rpow_def_of_pos hβ₀_pos]
      apply Real.exp_le_exp.mpr
      have ha3 : a₀ ≤ 3 * Real.log β₀ := CF₀.halog
      have h1 : (pExp ρ - 1) * (a₀ / 3) ≤ (pExp ρ - 1) * Real.log β₀ :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have hprod : 16 * (2 * Naux.eval a₀ + 1) * Δ₀ ≤ 1 := by
      unfold Δ₀ deltaScale
      have h1 : 16 * (2 * Naux.eval a₀ + 1) * (M₀.eval a₀ * β₀ ^ (1 - pExp ρ)) =
          Ndel.eval a₀ * β₀ ^ (1 - pExp ρ) := by rw [hNdel_all a₀]; ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_left hpow_le (Ndel.eval_nonneg ha₀0.le)).trans hdel1.le
    have h2 : (2 * Naux.eval a₀ * Pamp.recip a₀ + 1 / 4) * Δ₀ ≤ (2 * Naux.eval a₀ + 1) * Δ₀ := by
      have : 2 * Naux.eval a₀ * Pamp.recip a₀ ≤ 2 * Naux.eval a₀ :=
        mul_le_of_le_one_right (by linarith [Naux.eval_nonneg ha₀0.le]) hPamp_rec
      exact mul_le_mul_of_nonneg_right (by linarith) hΔ₀_pos.le
    linarith
  have h_h0_le1 : |y₀.h| ≤ 1 := by
    have h2b : |2 * familyB0 PF β₀ hβ₀ α| ≤ 1 / 4 := by
      rw [abs_mul, abs_two]; linarith
    have hh_eq : y₀.h = 1 / 2 * Real.log (1 + 2 * familyB0 PF β₀ hβ₀ α) := by
      unfold y₀ initStateOfAlpha familyH0; dsimp only; ring
    have htb := tube_h_bound hh_eq (show |familyB0 PF β₀ hβ₀ α| ≤ 3 / 2 * (1 / 12) by linarith) h2b
    linarith [htb.2]
  -- Support facts for `Vbase` and `ϱ`
  obtain ⟨hXi_ge, hBase_bd⟩ := hMono₀.2.2.2.2.2.2.2.2.2 K₀ ⟨hKlo, hKhi⟩ y₀.h h_h0_le1
  have h5_lt_Xc : 5 < C.Xc := C.five_lt_Xc
  have hKbig_P₀ : 4 * (Kbig * Real.log P₀ + |innerC0|) ≤ P₀ :=
    kp_small_of_a3 ha₀50 hKbig_pos.le
      ((le_max_right _ _).trans hAcut_le) hlogP₀_le hP₀_pow3
  have hxZbig_le2 : cutPoint Kbig P₀ ≤ 2 := by
    unfold cutPoint
    have h1 : Kbig * Real.log P₀ - innerC0 ≤ P₀ := by linarith [neg_abs_le innerC0, le_abs_self innerC0]
    linarith [(div_le_one hP₀0).mpr h1]
  have hxZbig_lt_Xc : cutPoint Kbig P₀ ≤ C.Xc := by linarith
  -- Smoothness (`ContDiff ℝ ∞`) of `u0u, u0v, Qu0u, Qu0v`
  have hcd_sumU : ContDiff ℝ ∞ sumU := by
    have h1 := (hMono₀.2.2.2.2.2.2.1 .frame1 (by simp [selectedModes])).1
    have h2 := (hMono₀.2.2.2.2.2.2.1 .frame2 (by simp [selectedModes])).1
    have h3 := (hMono₀.2.2.2.2.2.2.1 .fast (by simp [selectedModes])).1
    have h4 := (hMono₀.2.2.2.2.2.2.1 .amp (by simp [selectedModes])).1
    show ContDiff ℝ ∞ (fun x => α 0 * S₀.chiU .frame1 x + α 1 * S₀.chiU .frame2 x +
      α 2 * S₀.chiU .fast x + α 3 * S₀.chiU .amp x)
    exact (((contDiff_const.mul h1).add (contDiff_const.mul h2)).add
      (contDiff_const.mul h3)).add (contDiff_const.mul h4)
  have hcd_sumV : ContDiff ℝ ∞ sumV := by
    have h1 := (hMono₀.2.2.2.2.2.2.1 .frame1 (by simp [selectedModes])).2
    have h2 := (hMono₀.2.2.2.2.2.2.1 .frame2 (by simp [selectedModes])).2
    have h3 := (hMono₀.2.2.2.2.2.2.1 .fast (by simp [selectedModes])).2
    have h4 := (hMono₀.2.2.2.2.2.2.1 .amp (by simp [selectedModes])).2
    show ContDiff ℝ ∞ (fun x => α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x +
      α 2 * S₀.chiV .fast x + α 3 * S₀.chiV .amp x)
    exact (((contDiff_const.mul h1).add (contDiff_const.mul h2)).add
      (contDiff_const.mul h3)).add (contDiff_const.mul h4)
  have hcd_z1 : ContDiff ℝ ∞ z.1 := by
    have hz1_eq : z.1 = fun x => kappa1Cutoff C.Xc x *
        kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (x - 1)) * sumU x := rfl
    rw [hz1_eq]
    have hlin : ContDiff ℝ ∞ (fun x => innerC0 + P₀ * (x - 1)) :=
      contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
    exact ((isKappa1_kappa1Cutoff C.Xc).1.mul
      ((isKappa2_kappa2Cutoff (C.Kf * Real.log P₀)).1.comp hlin)).mul hcd_sumU
  have hcd_z2 : ContDiff ℝ ∞ z.2 := by
    have hz2_eq : z.2 = fun x => kappa1Cutoff C.Xc x * sumV x := rfl
    rw [hz2_eq]
    exact (isKappa1_kappa1Cutoff C.Xc).1.mul hcd_sumV
  have hcd_χlam : ContDiff ℝ ∞ (fun x => χ (lam0 * x)) := hχ.1.comp (contDiff_const.mul contDiff_id)
  have hcd_VbaseU : ContDiff ℝ ∞ VbaseU := by
    have h_eq : VbaseU = fun x => χ (lam0 * x) * (χ (lam0 * x) - 1) * f0 x := rfl
    rw [h_eq]
    exact (hcd_χlam.mul (hcd_χlam.sub contDiff_const)).mul hMono₀.2.2.2.2.2.2.2.1
  have hcd_yh0 : ContDiff ℝ ∞ yh0 := by
    have h_eq : yh0 = fun x => profW ν β₀ x - (calW β₀ + 2 * y₀.h) := rfl
    rw [h_eq]
    exact hMono₀.2.2.2.2.2.2.2.2.1.sub contDiff_const
  have hcd_VbaseV : ContDiff ℝ ∞ VbaseV := by
    have h_eq : VbaseV = fun x => χ (lam0 * x) * (χ (lam0 * x) - 1) * ((ρ : ℝ) * y₀.B ρ + yh0 x) := rfl
    rw [h_eq]
    exact (hcd_χlam.mul (hcd_χlam.sub contDiff_const)).mul (contDiff_const.add hcd_yh0)
  have hcd_ϱu : ContDiff ℝ ∞ ϱu := by
    have h_eq : ϱu = fun x => sumU x - z.1 x := rfl
    rw [h_eq]; exact hcd_sumU.sub hcd_z1
  have hcd_ϱv : ContDiff ℝ ∞ ϱv := by
    have h_eq : ϱv = fun x => sumV x - z.2 x := rfl
    rw [h_eq]; exact hcd_sumV.sub hcd_z2
  have hcd_u0u : ContDiff ℝ ∞ u0u := by
    have h_eq : u0u = fun x => VbaseU x - ϱu x := rfl
    rw [h_eq]; exact hcd_VbaseU.sub hcd_ϱu
  have hcd_u0v : ContDiff ℝ ∞ u0v := by
    have h_eq : u0v = fun x => VbaseV x - ϱv x := rfl
    rw [h_eq]; exact hcd_VbaseV.sub hcd_ϱv
  have hcd_Qu0u : ContDiff ℝ ∞ Qu0u := by
    have h_eq : Qu0u = fun x => u0u x - S₀.psiFn .weak u0u u0v * S₀.phiU .weak x -
        S₀.psiFn .amp u0u u0v * S₀.phiU .amp x := rfl
    rw [h_eq]
    have hw := (hMono₀.2.2.2.2.2.1 .weak (by simp [centralModes])).1
    have ha := (hMono₀.2.2.2.2.2.1 .amp (by simp [centralModes])).1
    exact (hcd_u0u.sub (contDiff_const.mul hw)).sub (contDiff_const.mul ha)
  have hcd_Qu0v : ContDiff ℝ ∞ Qu0v := by
    have h_eq : Qu0v = fun x => u0v x - S₀.psiFn .weak u0u u0v * S₀.phiV .weak x -
        S₀.psiFn .amp u0u u0v * S₀.phiV .amp x := rfl
    rw [h_eq]
    have hw := (hMono₀.2.2.2.2.2.1 .weak (by simp [centralModes])).2
    have ha := (hMono₀.2.2.2.2.2.1 .amp (by simp [centralModes])).2
    exact (hcd_u0v.sub (contDiff_const.mul hw)).sub (contDiff_const.mul ha)
  -- Pointwise bounds on `ϱ` and `Vbase` for `x2Norm` at ANY `β ≥ β₀`!
  -- First, bound `∑ |α_i| θ_i(K2)` and `∑ |α_i| (hot v scale)`:
  have hϖ1_le : frameVarpi ν β₀ (S₀.eig .frame1) Np ≤ P₀ ^ (omega0 ρ / 2) := hMono₀.2.2.2.1
  have hϖ2_le : frameVarpi ν β₀ (S₀.eig .frame2) Np ≤ 21 * (1 + Np.eval a₀) := by
    have hlog3 : 3 ≤ Real.log P₀ := by linarith only [hlogP₀_ge_half_a, ha₀50]
    exact frameVarpi_le_of_eig_ge (Np := Np) hν_ge23 hν2 ha₀0 hP₀1 hlog3 hMono₀.2.2.1
  have hϖ1_K2_le : frameVarpi ν β₀ (S₀.eig .frame1) NpK2 ≤ (1 + NpK2.eval a₀) ^ 3 * P₀ ^ 3 := by
    have hlam1_pos : 0 < S₀.eig .frame1 := S₀.heig_pos .frame1 (by simp [unstableModes])
    have hμ0_le1 : refMu ν β₀ ≤ 1 := by
      have h1 : refMu ν β₀ ≤ Np.eval a₀ * P₀ ^ (-ν⁻¹) := hH₀.1.2.2.2.1
      have hL1 : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν2.le
      have h2 : P₀ ^ (-ν⁻¹) ≤ P₀⁻¹ := rpow_neg_le_inv_of_one_le hP₀1.le hL1
      have h3 : Np.eval a₀ * P₀⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hP₀0]; exact hNp_le_P₀
      have h4 := mul_le_mul_of_nonneg_left h2 hNp_pos.le
      linarith only [h1, h3, h4]
    have hδ_le2 : frameDelta ν β₀ (S₀.eig .frame1) ≤ 2 := by
      unfold frameDelta
      have h1 : 1 - (S₀.eig .frame1 - refMu ν β₀) / a₀ ≤ 1 + 1 / a₀ := by
        have hsub : -(1 / a₀) ≤ (S₀.eig .frame1 - refMu ν β₀) / a₀ := by
          rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith only [hlam1_pos, hμ0_le1]) ha₀0.le
        linarith only [hsub]
      have h2 : 1 / a₀ ≤ 1 / 2 := by rw [div_le_div_iff₀ ha₀0 (by norm_num)]; linarith only [ha₀50]
      have h3 : 2 / Real.log P₀ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith only [hlogP₀_ge_half_a, ha₀50]) (by norm_num)]; linarith only [hlogP₀_ge_half_a, ha₀50]
      linarith only [h3, max_le (show (0 : ℝ) ≤ 3 / 2 by norm_num) (show 1 - (S₀.eig .frame1 - refMu ν β₀) / a₀ ≤ 3 / 2 by linarith only [h1, h2])]
    have hLδ_le3 : ν⁻¹ * frameDelta ν β₀ (S₀.eig .frame1) ≤ 3 := by
      have hL32 : ν⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν1]
      have hδ_nn : 0 ≤ frameDelta ν β₀ (S₀.eig .frame1) := by
        unfold frameDelta; exact add_nonneg (le_max_left _ _) (div_nonneg (by norm_num) (by linarith only [hlogP₀_ge_half_a, ha₀50]))
      nlinarith only [hL32, hδ_nn, hδ_le2]
    have hLδ_nn : 0 ≤ ν⁻¹ * frameDelta ν β₀ (S₀.eig .frame1) := by
      apply mul_nonneg (inv_nonneg.mpr hν0.le)
      unfold frameDelta; exact add_nonneg (le_max_left _ _) (div_nonneg (by norm_num) (by linarith only [hlogP₀_ge_half_a, ha₀50]))
    unfold frameVarpi
    have hbase : NpK2.eval a₀ * P₀ ≤ (1 + NpK2.eval a₀) * P₀ :=
      mul_le_mul_of_nonneg_right (by linarith only) hP₀0.le
    have hbase1 : 1 ≤ (1 + NpK2.eval a₀) * P₀ :=
      one_le_mul_of_one_le_of_one_le (by linarith only [NpK2.eval_nonneg ha₀0.le]) hP₀1.le
    calc (NpK2.eval a₀ * P₀) ^ (ν⁻¹ * frameDelta ν β₀ (S₀.eig .frame1))
        ≤ ((1 + NpK2.eval a₀) * P₀) ^ (ν⁻¹ * frameDelta ν β₀ (S₀.eig .frame1)) :=
          Real.rpow_le_rpow (mul_nonneg (NpK2.eval_nonneg ha₀0.le) hP₀0.le) hbase hLδ_nn
      _ ≤ ((1 + NpK2.eval a₀) * P₀) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase1 hLδ_le3
      _ = (1 + NpK2.eval a₀) ^ 3 * P₀ ^ 3 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
  -- Pointwise bound on `|ϱu x|` for ALL `x ≥ 0`:
  -- On `etaCoord P₀ x ≤ 2 * C.Kf * log P₀` and `x ≤ C.Xc`: `ϱu x = 0`!
  -- On `etaCoord P₀ x ≥ 2 * C.Kf * log P₀` (hence `≥ C.Kf * log P₀`): `|ϱu x| ≤ |sumU x|` bounded by `CutsK2`!
  -- Wait: what if `x > C.Xc`? Since `C.Xc > 5 > 2 ≥ cutPoint Kbig P₀ ≥ cutPoint (2 * C.Kf) P₀`,
  -- EVERY `x > C.Xc` ALREADY satisfies `etaCoord P₀ x ≥ 2 * C.Kf * log P₀`!
  have h2Kf_le_Kbig : 2 * C.Kf ≤ Kbig := by
    have h3 := C.hK_ge_Kf
    linarith only [hKbig_ge_K, h3, C.hKf]
  have hϱu_bound : ∀ x ≥ (0 : ℝ), |ϱu x| ≤ 16 * Ntot.eval a₀ ^ 4 * P₀ ^ (-(C.H0 + C.H + 8)) * (1 + x) ^ 3 := by
    intro x hx
    by_cases hη : etaCoord P₀ x ≤ 2 * C.Kf * Real.log P₀
    · -- Then `x ≤ cutPoint (2 * C.Kf) P₀ ≤ cutPoint Kbig P₀ ≤ 2 < 5 < C.Xc`, so `ϱu x = 0`!
      have hx_le : x ≤ C.Xc := by
        have h1 : x ≤ cutPoint (2 * C.Kf) P₀ := by
          unfold cutPoint etaCoord at *
          have h2 : P₀ * (x - 1) ≤ 2 * C.Kf * Real.log P₀ - innerC0 := by linarith only [hη]
          have h3 : x - 1 ≤ (2 * C.Kf * Real.log P₀ - innerC0) / P₀ := (le_div_iff₀' hP₀0).mpr h2
          linarith only [h3]
        exact h1.trans ((cutPoint_mono hP₀1.le h2Kf_le_Kbig).trans hxZbig_lt_Xc)
      have hκ1 : kappa1Cutoff C.Xc x = 1 := (isKappa1_kappa1Cutoff C.Xc).2.2.1 x hx_le
      have hκ2 : kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (x - 1)) = 1 :=
        (isKappa2_kappa2Cutoff _).2.2.1 _ (by unfold etaCoord at hη; linarith only [hη])
      have hz1 : z.1 x = sumU x := by
        unfold z familyZ truncOp; dsimp only; rw [hκ1, hκ2, one_mul, one_mul]
      have h0 : ϱu x = 0 := by unfold ϱu; rw [hz1, sub_self]
      rw [h0, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith only [hNtot_ge1]) 4))
        (Real.rpow_pos_of_pos hP₀0 _).le) (pow_nonneg (by linarith only [hx]) 3)
    · push Not at hη
      have hηKf : C.Kf * Real.log P₀ ≤ etaCoord P₀ x := by
        have hpos : 0 ≤ C.Kf * Real.log P₀ := mul_nonneg C.hKf.le (Real.log_nonneg hP₀1.le)
        linarith only [hη, hpos]
      have h1m : |1 - kappa1Cutoff C.Xc x * kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (x - 1))| ≤ 1 := by
        have h1 := (isKappa1_kappa1Cutoff C.Xc).2.1 x
        have h2 := (isKappa2_kappa2Cutoff (C.Kf * Real.log P₀)).2.1 (innerC0 + P₀ * (x - 1))
        have hp_nn : 0 ≤ kappa1Cutoff C.Xc x * kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (x - 1)) :=
          mul_nonneg h1.1 h2.1
        have hp_le : kappa1Cutoff C.Xc x * kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (x - 1)) ≤ 1 :=
          (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans (by norm_num)
        rw [abs_of_nonneg (by linarith only [hp_le])]; linarith only [hp_nn]
      have hϱ_eq : ϱu x = (1 - kappa1Cutoff C.Xc x *
          kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (x - 1))) * sumU x := by
        unfold ϱu z familyZ truncOp; dsimp only; ring
      have hϱ_le : |ϱu x| ≤ |sumU x| := by
        rw [hϱ_eq, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h1m
      -- Apply `hK2₀` to each of the 4 modes in `sumU`:
      have hK2_u : ∀ i ∈ selectedModes,
          |S₀.chiU i x| ≤ colScale ν β₀ NpK2 NK2 (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) i *
            P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := fun i hi => by
        have h := hK2₀ i hi x hx hηKf
        linarith only [h, abs_nonneg (deriv (S₀.chiU i) x), abs_nonneg (deriv (deriv (S₀.chiU i)) x),
          abs_nonneg (dilOp (S₀.chiU i) x)]
      have hM_ge1 : 1 ≤ Ntot.eval a₀ := hNtot_ge1
      have hsum_θ : |α 0| * colScale ν β₀ NpK2 NK2 (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1 +
          |α 1| * colScale ν β₀ NpK2 NK2 (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2 +
          |α 2| * colScale ν β₀ NpK2 NK2 (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast +
          |α 3| * colScale ν β₀ NpK2 NK2 (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp ≤
          16 * Ntot.eval a₀ ^ 4 * P₀ ^ 4 := by
        have hNt : 1 ≤ Ntot.eval a₀ := hNtot_ge1
        have hNt2 : Ntot.eval a₀ ≤ Ntot.eval a₀ ^ 2 := le_self_pow₀ hNt (by norm_num)
        have hNt3 : Ntot.eval a₀ ^ 2 ≤ Ntot.eval a₀ ^ 3 := pow_le_pow_right₀ hNt (by norm_num)
        have hNt4 : Ntot.eval a₀ ^ 3 ≤ Ntot.eval a₀ ^ 4 := pow_le_pow_right₀ hNt (by norm_num)
        have hP4 : 1 ≤ P₀ ^ 4 := one_le_pow₀ hP₀1.le
        have h1 : |α 0| * colScale ν β₀ NpK2 NK2 (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1 ≤
            16 * (1 / 4) * Ntot.eval a₀ ^ 4 * P₀ ^ 4 := by
          unfold colScale; dsimp only
          have hnorm1 : S₀.pinCoeff .frame1 = 1 := S₀.hnorm_frame1
          rw [hnorm1, abs_one, mul_one]
          have ha0_le : |α 0| ≤ 2 * Ntot.eval a₀ := hα.1.trans (by linarith only [hΔb₀_le, hΔ₀_le_M₀, hNtot_dom.2.2.2.2.2.2.2.2])
          have hNK : NK2.eval a₀ ≤ Ntot.eval a₀ := hNtot_dom.2.2.1
          have hNpK : 1 + NpK2.eval a₀ ≤ 2 * Ntot.eval a₀ := by linarith only [hNtot_dom.2.1, hNt]
          have hϖ : frameVarpi ν β₀ (S₀.eig .frame1) NpK2 ≤ 8 * Ntot.eval a₀ ^ 3 * P₀ ^ 3 := by
            have h3 := pow_le_pow_left₀ (by linarith only [NpK2.eval_nonneg ha₀0.le]) hNpK 3
            have e : (2 * Ntot.eval a₀) ^ 3 = 8 * Ntot.eval a₀ ^ 3 := by ring
            have h4 := mul_le_mul_of_nonneg_right (h3.trans e.le) (pow_nonneg hP₀0.le 3)
            exact hϖ1_K2_le.trans h4
          have hNt_le_P4 : 4 * Ntot.eval a₀ ≤ P₀ := by
            have h1a : 1 ≤ (1 + Np.eval a₀) ^ Npow_exp := one_le_pow₀ (by linarith only [hNp_pos])
            have h1b : 1 + Ntot.eval a₀ ≤ (1 + Ntot.eval a₀) ^ 4 := le_self_pow₀ (by linarith only [hNtot_ge1]) (by norm_num)
            have h1c : Ntot.eval a₀ ≤ Nbig.eval a₀ := by
              rw [hNbig_all a₀]; have h1m := le_mul_of_one_le_left (show (0 : ℝ) ≤ (1 + Ntot.eval a₀) ^ 4 by positivity) h1a
              linarith only [h1b, h1m]
            have h1d : 10 ^ 7 * Nbig.eval a₀ ≤ P₀ :=
              (mul_le_mul_of_nonneg_right hCscale_ge.2 (Nbig.eval_nonneg ha₀0.le)).trans hNbig_le_P₀
            linarith only [h1c, h1d, Nbig.eval_nonneg ha₀0.le]
          have h_step : |α 0| * (NK2.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame1) NpK2) ≤
              (2 * Ntot.eval a₀) * (Ntot.eval a₀ * (8 * Ntot.eval a₀ ^ 3 * P₀ ^ 3)) := by
            refine mul_le_mul ha0_le (mul_le_mul hNK hϖ (by unfold frameVarpi; exact Real.rpow_nonneg (mul_nonneg (NpK2.eval_nonneg ha₀0.le) hP₀0.le) _) (by linarith only [hNt])) ?_ (by linarith only [hNt])
            exact mul_nonneg (NK2.eval_nonneg ha₀0.le) (by unfold frameVarpi; exact Real.rpow_nonneg (mul_nonneg (NpK2.eval_nonneg ha₀0.le) hP₀0.le) _)
          have heq : (2 * Ntot.eval a₀) * (Ntot.eval a₀ * (8 * Ntot.eval a₀ ^ 3 * P₀ ^ 3)) =
              4 * Ntot.eval a₀ ^ 4 * (4 * (Ntot.eval a₀ * P₀ ^ 3)) := by ring
          have h_step3 : 4 * (Ntot.eval a₀ * P₀ ^ 3) ≤ P₀ ^ 4 := by
            have hm := mul_le_mul_of_nonneg_right hNt_le_P4 (pow_nonneg hP₀0.le 3)
            have e : P₀ * P₀ ^ 3 = P₀ ^ 4 := by ring
            linarith only [hm, e]
          have h4 := mul_le_mul_of_nonneg_left h_step3 (show (0 : ℝ) ≤ 4 * Ntot.eval a₀ ^ 4 by positivity)
          linarith only [h_step, heq, h4]
        have h2 : |α 1| * colScale ν β₀ NpK2 NK2 (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2 ≤
            4 * Ntot.eval a₀ ^ 4 * P₀ ^ 4 := by
          unfold colScale; dsimp only
          have hnorm2 : S₀.pinCoeff .frame2 = 1 := S₀.hnorm_frame2
          rw [hnorm2, abs_one, mul_one]
          have ha1_le : |α 1| ≤ 2 * Ntot.eval a₀ := hα.2.1.trans (by linarith only [hΔb₀_le, hΔ₀_le_M₀, hNtot_dom.2.2.2.2.2.2.2.2])
          have h1' : |α 1| * NK2.eval a₀ ≤ 2 * Ntot.eval a₀ * Ntot.eval a₀ :=
            mul_le_mul ha1_le hNtot_dom.2.2.1 (NK2.eval_nonneg ha₀0.le) (by linarith only [hNt])
          have h2' : 2 * Ntot.eval a₀ * Ntot.eval a₀ ≤ 4 * Ntot.eval a₀ ^ 4 := by
            have hsq : Ntot.eval a₀ * Ntot.eval a₀ = Ntot.eval a₀ ^ 2 := by ring
            have h24 : Ntot.eval a₀ ^ 2 ≤ Ntot.eval a₀ ^ 4 := hNt3.trans hNt4
            have hnn4 : 0 ≤ Ntot.eval a₀ ^ 4 := pow_nonneg (by linarith only [hNt]) 4
            linarith only [hsq, h24, hnn4]
          have h3' := le_mul_of_one_le_right (show (0 : ℝ) ≤ 4 * Ntot.eval a₀ ^ 4 by positivity) hP4
          exact (h1'.trans h2').trans h3'
        have h3 : |α 2| * colScale ν β₀ NpK2 NK2 (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast ≤
            4 * Ntot.eval a₀ ^ 4 * P₀ ^ 4 := by
          unfold colScale; dsimp only
          have ha2_le : |α 2| ≤ 2 * Ntot.eval a₀ / P₀ := by
            have h2d : |α 2| ≤ 2 * Δ₀ / P₀ := by
              have h1' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPf_rec (by norm_num : (0 : ℝ) ≤ 2)) hΔ₀_pos.le
              exact hα.2.2.1.trans (div_le_div_of_nonneg_right (by linarith only [h1']) hP₀0.le)
            exact h2d.trans (div_le_div_of_nonneg_right (by linarith only [hΔ₀_le_M₀, hNtot_dom.2.2.2.2.2.2.2.2]) hP₀0.le)
          have h1' : |α 2| * (NK2.eval a₀ * P₀) ≤ (2 * Ntot.eval a₀ / P₀) * (Ntot.eval a₀ * P₀) :=
            mul_le_mul ha2_le (mul_le_mul_of_nonneg_right hNtot_dom.2.2.1 hP₀0.le)
              (mul_nonneg (NK2.eval_nonneg ha₀0.le) hP₀0.le) (by positivity)
          have heq : (2 * Ntot.eval a₀ / P₀) * (Ntot.eval a₀ * P₀) = 2 * Ntot.eval a₀ ^ 2 := by
            field_simp [hP₀0.ne']
          have h2' : 2 * Ntot.eval a₀ ^ 2 ≤ 4 * Ntot.eval a₀ ^ 4 := by
            have h24 : Ntot.eval a₀ ^ 2 ≤ Ntot.eval a₀ ^ 4 := hNt3.trans hNt4
            have hnn4 : 0 ≤ Ntot.eval a₀ ^ 4 := pow_nonneg (by linarith only [hNt]) 4
            linarith only [h24, hnn4]
          have h3' := le_mul_of_one_le_right (show (0 : ℝ) ≤ 4 * Ntot.eval a₀ ^ 4 by positivity) hP4
          exact (h1'.trans (heq.le.trans h2')).trans h3'
        have h4 : |α 3| * colScale ν β₀ NpK2 NK2 (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp ≤
            4 * Ntot.eval a₀ ^ 4 * P₀ ^ 4 := by
          unfold colScale; dsimp only
          have ha3_le : |α 3| ≤ 2 * P₀ * Ntot.eval a₀ := by
            have h1' : 2 * Pamp.recip a₀ * P₀ * Δ₀ ≤ 2 * 1 * P₀ * Ntot.eval a₀ :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPamp_rec (by norm_num)) hP₀0.le)
                (hΔ₀_le_M₀.trans hNtot_dom.2.2.2.2.2.2.2.2) hΔ₀_pos.le (by positivity)
            linarith only [hα.2.2.2, h1']
          have h1' : |α 3| * (NK2.eval a₀ / P₀) ≤ (2 * P₀ * Ntot.eval a₀) * (Ntot.eval a₀ / P₀) :=
            mul_le_mul ha3_le (div_le_div_of_nonneg_right hNtot_dom.2.2.1 hP₀0.le)
              (div_nonneg (NK2.eval_nonneg ha₀0.le) hP₀0.le) (by positivity)
          have heq : (2 * P₀ * Ntot.eval a₀) * (Ntot.eval a₀ / P₀) = 2 * Ntot.eval a₀ ^ 2 := by
            field_simp [hP₀0.ne']
          have h2' : 2 * Ntot.eval a₀ ^ 2 ≤ 4 * Ntot.eval a₀ ^ 4 := by
            have h24 : Ntot.eval a₀ ^ 2 ≤ Ntot.eval a₀ ^ 4 := hNt3.trans hNt4
            have hnn4 : 0 ≤ Ntot.eval a₀ ^ 4 := pow_nonneg (by linarith only [hNt]) 4
            linarith only [h24, hnn4]
          have h3' := le_mul_of_one_le_right (show (0 : ℝ) ≤ 4 * Ntot.eval a₀ ^ 4 by positivity) hP4
          exact (h1'.trans (heq.le.trans h2')).trans h3'
        linarith only [h1, h2, h3, h4]
      have htri : |sumU x| ≤ |α 0| * |S₀.chiU .frame1 x| + |α 1| * |S₀.chiU .frame2 x| +
          |α 2| * |S₀.chiU .fast x| + |α 3| * |S₀.chiU .amp x| := by
        unfold sumU
        calc _ ≤ |α 0 * S₀.chiU .frame1 x + α 1 * S₀.chiU .frame2 x + α 2 * S₀.chiU .fast x| +
              |α 3 * S₀.chiU .amp x| := abs_add_le _ _
          _ ≤ |α 0 * S₀.chiU .frame1 x + α 1 * S₀.chiU .frame2 x| + |α 2 * S₀.chiU .fast x| +
              |α 3 * S₀.chiU .amp x| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ |α 0 * S₀.chiU .frame1 x| + |α 1 * S₀.chiU .frame2 x| + |α 2 * S₀.chiU .fast x| +
              |α 3 * S₀.chiU .amp x| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
          _ = _ := by simp only [abs_mul]
      have hsum_le : |sumU x| ≤ (16 * Ntot.eval a₀ ^ 4 * P₀ ^ 4) * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
        have hb0 := mul_le_mul_of_nonneg_left (hK2_u .frame1 (by simp [selectedModes])) (abs_nonneg (α 0))
        have hb1 := mul_le_mul_of_nonneg_left (hK2_u .frame2 (by simp [selectedModes])) (abs_nonneg (α 1))
        have hb2 := mul_le_mul_of_nonneg_left (hK2_u .fast (by simp [selectedModes])) (abs_nonneg (α 2))
        have hb3 := mul_le_mul_of_nonneg_left (hK2_u .amp (by simp [selectedModes])) (abs_nonneg (α 3))
        have hfac := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsum_θ (Real.rpow_pos_of_pos hP₀0 (-(C.H0 + C.H + 12))).le)
          (pow_nonneg (show 0 ≤ 1 + x by linarith only [hx]) 3)
        have hsum4 : |sumU x| ≤ (|α 0| * colScale ν β₀ NpK2 NK2 (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1 +
            |α 1| * colScale ν β₀ NpK2 NK2 (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2 +
            |α 2| * colScale ν β₀ NpK2 NK2 (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast +
            |α 3| * colScale ν β₀ NpK2 NK2 (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp) *
            P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
          have hr : |α 0| * (colScale ν β₀ NpK2 NK2 (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1 * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3) +
              |α 1| * (colScale ν β₀ NpK2 NK2 (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2 * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3) +
              |α 2| * (colScale ν β₀ NpK2 NK2 (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3) +
              |α 3| * (colScale ν β₀ NpK2 NK2 (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3) =
              (|α 0| * colScale ν β₀ NpK2 NK2 (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1 +
              |α 1| * colScale ν β₀ NpK2 NK2 (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2 +
              |α 2| * colScale ν β₀ NpK2 NK2 (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast +
              |α 3| * colScale ν β₀ NpK2 NK2 (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp) *
              P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by ring
          linarith only [htri, hb0, hb1, hb2, hb3, hr]
        exact hsum4.trans hfac
      have hpow_eq : P₀ ^ 4 * P₀ ^ (-(C.H0 + C.H + 12)) = P₀ ^ (-(C.H0 + C.H + 8)) := by
        rw [← Real.rpow_natCast P₀ 4, ← Real.rpow_add hP₀0]; congr 1; push_cast; ring
      have heq : (16 * Ntot.eval a₀ ^ 4 * P₀ ^ 4) * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 =
          16 * Ntot.eval a₀ ^ 4 * P₀ ^ (-(C.H0 + C.H + 8)) * (1 + x) ^ 3 := by
        calc _ = 16 * Ntot.eval a₀ ^ 4 * (P₀ ^ 4 * P₀ ^ (-(C.H0 + C.H + 12))) * (1 + x) ^ 3 := by ring
          _ = _ := by rw [hpow_eq]
      exact (hϱ_le.trans hsum_le).trans heq.le
  -- Pointwise bound on `|ϱv x|` for `x ≥ C.Xc` (and `ϱv x = 0` for `x ≤ C.Xc`):
  have hϱv_zero : ∀ x ≤ C.Xc, ϱv x = 0 := by
    intro x hx
    unfold ϱv z familyZ truncOp; dsimp only
    rw [(isKappa1_kappa1Cutoff C.Xc).2.2.1 x hx, one_mul, sub_self]
  have hϱv_bound : ∀ x ≥ C.Xc, |ϱv x| ≤ 100 * Ntot.eval a₀ ^ 3 * P₀ * (1 + x) ^ 3 := by
    intro x hx
    have hxZ : cutPoint Kbig P₀ ≤ x := hxZbig_lt_Xc.trans hx
    have hxZ_amp : cutPoint Cbig.K P₀ ≤ x := by
      have h1 : cutPoint Cbig.K P₀ ≤ 2 := by
        unfold cutPoint
        have hK2_eq : Cbig.K = Kbig + 2 := cutsDataWithKKinM_K _ _ _ _ _ _
        rw [hK2_eq]
        have h2 : (Kbig + 2) * Real.log P₀ - innerC0 ≤ P₀ := by
          have h2log : 2 * Real.log P₀ ≤ 4 * a₀ := by linarith only [hlogP₀_le]
          have ha3 : 16 * a₀ ≤ a₀ ^ 3 / 48 := by
            have hsq : 768 ≤ a₀ ^ 2 := by nlinarith only [ha₀50]
            nlinarith only [hsq, ha₀50]
          have h4a : 4 * a₀ ≤ P₀ / 2 := by linarith only [ha3, hP₀_pow3, ha₀0]
          have hKlog_nn : 0 ≤ Kbig * Real.log P₀ := mul_nonneg hKbig_pos.le (Real.log_nonneg hP₀1.le)
          linarith only [hKbig_P₀, h2log, h4a, hKlog_nn, abs_nonneg innerC0, neg_abs_le innerC0, le_abs_self innerC0]
        have h1div := (div_le_one hP₀0).mpr h2
        linarith only [h1div]
      linarith only [h1, h5_lt_Xc, hx]
    have h1x : 1 ≤ 1 + x := by linarith only [C.hXc_pos, hx]
    have h1x3 : 1 + x ≤ (1 + x) ^ 3 := le_self_pow₀ h1x (by norm_num)
    have h1m : |1 - kappa1Cutoff C.Xc x| ≤ 1 := by
      have h := (isKappa1_kappa1Cutoff C.Xc).2.1 x
      rw [abs_of_nonneg (by linarith only [h.2])]; linarith only [h.1]
    have hϱ_le : |ϱv x| ≤ |sumV x| := by
      have heq : ϱv x = (1 - kappa1Cutoff C.Xc x) * sumV x := by
        unfold ϱv z familyZ truncOp; dsimp only; ring
      rw [heq, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h1m
    have hFr1 := ((hFr₀ .frame1 (by simp [frameModes])).1 x hxZ).1
    have hFr2 := ((hFr₀ .frame2 (by simp [frameModes])).1 x hxZ).1
    have hFa_v := (hFa₀.2.2 x hxZ).1
    have hAmp_v := (hAmp₀.2.2 x hxZ_amp).1
    have hNt : 1 ≤ Ntot.eval a₀ := hNtot_ge1
    have hNt2 : Ntot.eval a₀ ≤ Ntot.eval a₀ ^ 2 := le_self_pow₀ hNt (by norm_num)
    have hNt3 : Ntot.eval a₀ ^ 2 ≤ Ntot.eval a₀ ^ 3 := pow_le_pow_right₀ hNt (by norm_num)
    have h1 : |α 0| * |S₀.chiV .frame1 x| ≤ 2 * Ntot.eval a₀ ^ 3 * P₀ * (1 + x) ^ 3 := by
      have hv : |S₀.chiV .frame1 x| ≤ Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame1) Np * |S₀.pinCoeff .frame1| * (1 + x) :=
        le_trans (le_add_of_nonneg_right (abs_nonneg _)) hFr1
      have hnorm1 : S₀.pinCoeff .frame1 = 1 := S₀.hnorm_frame1
      rw [hnorm1, abs_one, mul_one] at hv
      have hϖP : frameVarpi ν β₀ (S₀.eig .frame1) Np ≤ P₀ := by
        have hp2 : pExp ρ ≤ 2 := by unfold pExp; rw [div_le_iff₀ (by linarith only [hρR])]; linarith only [hρR]
        have hωle : omega0 ρ / 2 ≤ 1 := by unfold omega0; linarith only [hp2]
        calc frameVarpi ν β₀ (S₀.eig .frame1) Np
            ≤ P₀ ^ (omega0 ρ / 2) := hϖ1_le
          _ ≤ P₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP₀1.le hωle
          _ = P₀ := Real.rpow_one P₀
      have ha0_le : |α 0| ≤ 2 * Ntot.eval a₀ := hα.1.trans (by linarith only [hΔb₀_le, hΔ₀_le_M₀, hNtot_dom.2.2.2.2.2.2.2.2])
      have hv2 : |S₀.chiV .frame1 x| ≤ Ntot.eval a₀ * P₀ * (1 + x) ^ 3 :=
        hv.trans (mul_le_mul (mul_le_mul hNtot_dom.2.2.2.1 hϖP (by unfold frameVarpi; exact Real.rpow_nonneg (mul_nonneg hNp_pos.le hP₀0.le) _) (by linarith only [hNt]))
          h1x3 (by linarith only [h1x]) (mul_nonneg (by linarith only [hNt]) hP₀0.le))
      have hmul := mul_le_mul ha0_le hv2 (abs_nonneg _) (by linarith only [hNt])
      have hsq : 2 * Ntot.eval a₀ * (Ntot.eval a₀ * P₀ * (1 + x) ^ 3) =
          2 * Ntot.eval a₀ ^ 2 * P₀ * (1 + x) ^ 3 := by ring
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNt3 (by norm_num : (0 : ℝ) ≤ 2)) hP₀0.le) (pow_nonneg (show 0 ≤ 1 + x by linarith only [h1x]) 3)
      linarith only [hmul, hsq, h3]
    have h2 : |α 1| * |S₀.chiV .frame2 x| ≤ 84 * Ntot.eval a₀ ^ 3 * P₀ * (1 + x) ^ 3 := by
      have hv : |S₀.chiV .frame2 x| ≤ Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame2) Np * |S₀.pinCoeff .frame2| * (1 + x) :=
        le_trans (le_add_of_nonneg_right (abs_nonneg _)) hFr2
      have hnorm2 : S₀.pinCoeff .frame2 = 1 := S₀.hnorm_frame2
      rw [hnorm2, abs_one, mul_one] at hv
      have hϖ2 : frameVarpi ν β₀ (S₀.eig .frame2) Np ≤ 42 * Ntot.eval a₀ := by linarith only [hϖ2_le, hNtot_dom.1, hNt]
      have ha1_le : |α 1| ≤ 2 * Ntot.eval a₀ := hα.2.1.trans (by linarith only [hΔb₀_le, hΔ₀_le_M₀, hNtot_dom.2.2.2.2.2.2.2.2])
      have hv2 : |S₀.chiV .frame2 x| ≤ 42 * Ntot.eval a₀ ^ 2 * (1 + x) ^ 3 := by
        have h_1 := mul_le_mul hNtot_dom.2.2.2.1 hϖ2 (by unfold frameVarpi; exact Real.rpow_nonneg (mul_nonneg hNp_pos.le hP₀0.le) _) (by linarith only [hNt])
        have h_2 := mul_le_mul h_1 h1x3 (by linarith only [h1x]) (mul_nonneg (by linarith only [hNt]) (by linarith only [hNt]))
        have e : Ntot.eval a₀ * (42 * Ntot.eval a₀) * (1 + x) ^ 3 = 42 * Ntot.eval a₀ ^ 2 * (1 + x) ^ 3 := by ring
        linarith only [hv, h_2, e]
      have hmul := mul_le_mul ha1_le hv2 (abs_nonneg _) (by linarith only [hNt])
      have heq : 2 * Ntot.eval a₀ * (42 * Ntot.eval a₀ ^ 2 * (1 + x) ^ 3) =
          84 * Ntot.eval a₀ ^ 3 * (1 + x) ^ 3 := by ring
      have hP_mul : 84 * Ntot.eval a₀ ^ 3 * (1 + x) ^ 3 ≤ 84 * Ntot.eval a₀ ^ 3 * P₀ * (1 + x) ^ 3 := by
        have hP1m := le_mul_of_one_le_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 84) (pow_nonneg (by linarith only [hNt]) 3)) hP₀1.le
        exact mul_le_mul_of_nonneg_right hP1m (pow_nonneg (by linarith only [h1x]) 3)
      linarith only [hmul, heq, hP_mul]
    have h3 : |α 2| * |S₀.chiV .fast x| ≤ 2 * Ntot.eval a₀ ^ 3 * P₀ * (1 + x) ^ 3 := by
      have ha2_le : |α 2| ≤ 2 * Ntot.eval a₀ / P₀ := by
        have h2d : |α 2| ≤ 2 * Δ₀ / P₀ := by
          have h1' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPf_rec (by norm_num : (0 : ℝ) ≤ 2)) hΔ₀_pos.le
          exact hα.2.2.1.trans (div_le_div_of_nonneg_right (by linarith only [h1']) hP₀0.le)
        exact h2d.trans (div_le_div_of_nonneg_right (by linarith only [hΔ₀_le_M₀, hNtot_dom.2.2.2.2.2.2.2.2]) hP₀0.le)
      have hv2 : |S₀.chiV .fast x| ≤ Ntot.eval a₀ * P₀ * (1 + x) ^ 3 :=
        hFa_v.trans (mul_le_mul (mul_le_mul_of_nonneg_right hNtot_dom.2.2.2.2.1 hP₀0.le) h1x3 (by linarith only [h1x]) (mul_nonneg (by linarith only [hNt]) hP₀0.le))
      have hmul := mul_le_mul ha2_le hv2 (abs_nonneg _) (div_nonneg (by linarith only [hNt]) hP₀0.le)
      have heq : 2 * Ntot.eval a₀ / P₀ * (Ntot.eval a₀ * P₀ * (1 + x) ^ 3) =
          2 * Ntot.eval a₀ ^ 2 * (1 + x) ^ 3 := by field_simp [hP₀0.ne']
      have h_3 : 2 * Ntot.eval a₀ ^ 3 * (1 + x) ^ 3 ≤ 2 * Ntot.eval a₀ ^ 3 * P₀ * (1 + x) ^ 3 :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg (by linarith only [hNt]) 3)) hP₀1.le) (pow_nonneg (by linarith only [h1x]) 3)
      have h_2 : 2 * Ntot.eval a₀ ^ 2 * (1 + x) ^ 3 ≤ 2 * Ntot.eval a₀ ^ 3 * (1 + x) ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNt3 (by norm_num : (0 : ℝ) ≤ 2)) (pow_nonneg (by linarith only [h1x]) 3)
      exact ((hmul.trans heq.le).trans h_2).trans h_3
    have h4 : |α 3| * |S₀.chiV .amp x| ≤ 2 * Ntot.eval a₀ ^ 3 * P₀ * (1 + x) ^ 3 := by
      have ha3_le : |α 3| ≤ 2 * P₀ * Ntot.eval a₀ := by
        have h1' : 2 * Pamp.recip a₀ * P₀ * Δ₀ ≤ 2 * 1 * P₀ * Ntot.eval a₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPamp_rec (by norm_num)) hP₀0.le)
            (hΔ₀_le_M₀.trans hNtot_dom.2.2.2.2.2.2.2.2) hΔ₀_pos.le (mul_nonneg (by norm_num) hP₀0.le)
        linarith only [hα.2.2.2, h1']
      have hv2 : |S₀.chiV .amp x| ≤ Ntot.eval a₀ / P₀ * (1 + x) ^ 3 :=
        hAmp_v.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hNtot_dom.2.2.2.2.2.1 hP₀0.le) (pow_nonneg (by linarith only [h1x]) 3))
      have hmul := mul_le_mul ha3_le hv2 (abs_nonneg _) (mul_nonneg (by linarith only [hP₀0]) (by linarith only [hNt]))
      have heq : 2 * P₀ * Ntot.eval a₀ * (Ntot.eval a₀ / P₀ * (1 + x) ^ 3) =
          2 * Ntot.eval a₀ ^ 2 * (1 + x) ^ 3 := by field_simp [hP₀0.ne']
      have h_3 : 2 * Ntot.eval a₀ ^ 3 * (1 + x) ^ 3 ≤ 2 * Ntot.eval a₀ ^ 3 * P₀ * (1 + x) ^ 3 :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg (by linarith only [hNt]) 3)) hP₀1.le) (pow_nonneg (by linarith only [h1x]) 3)
      have h_2 : 2 * Ntot.eval a₀ ^ 2 * (1 + x) ^ 3 ≤ 2 * Ntot.eval a₀ ^ 3 * (1 + x) ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNt3 (by norm_num : (0 : ℝ) ≤ 2)) (pow_nonneg (by linarith only [h1x]) 3)
      exact ((hmul.trans heq.le).trans h_2).trans h_3
    have htri : |sumV x| ≤ |α 0| * |S₀.chiV .frame1 x| + |α 1| * |S₀.chiV .frame2 x| +
        |α 2| * |S₀.chiV .fast x| + |α 3| * |S₀.chiV .amp x| := by
      unfold sumV
      calc _ ≤ |α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x + α 2 * S₀.chiV .fast x| +
            |α 3 * S₀.chiV .amp x| := abs_add_le _ _
        _ ≤ |α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x| + |α 2 * S₀.chiV .fast x| +
            |α 3 * S₀.chiV .amp x| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ |α 0 * S₀.chiV .frame1 x| + |α 1 * S₀.chiV .frame2 x| + |α 2 * S₀.chiV .fast x| +
            |α 3 * S₀.chiV .amp x| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ = _ := by simp only [abs_mul]
    have hnn_term : 0 ≤ Ntot.eval a₀ ^ 3 * P₀ * (1 + x) ^ 3 :=
      mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [hNtot_ge1]) 3) hP₀0.le) (pow_nonneg (by linarith only [h1x]) 3)
    linarith only [hϱ_le, htri, h1, h2, h3, h4, hnn_term]
  clear hQf₀ hFc₀ hFr₀ hFa₀ hAmp₀ hK2₀ hMono₀
  -- Pointwise bound on `Vbase`: vanishes on `[0, C.Xc]`
  have hXi_eq : C.Xc + 1 ≤ y₀.Xi ρ C.R := hXi_ge
  have hVbase_zero : ∀ x ∈ Icc (0 : ℝ) C.Xc, VbaseU x = 0 ∧ VbaseV x = 0 := by
    intro x hx
    have hlam0 : 0 < lam0 := Real.exp_pos _
    have hX : |lam0 * x| ≤ C.R := by
      rw [abs_of_nonneg (mul_nonneg hlam0.le hx.1)]
      have h1 : lam0 * x ≤ lam0 * y₀.Xi ρ C.R :=
        mul_le_mul_of_nonneg_left (by linarith only [hx.2, hXi_eq]) hlam0.le
      unfold ChartState.Xi at h1; rwa [mul_div_cancel₀ _ hlam0.ne'] at h1
    have hχ1 : χ (lam0 * x) = 1 := hχ.2.2.2.1 _ hX
    unfold VbaseU VbaseV; simp [hχ1]
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hKlo
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρR]
  have hB0_le_P₀5 : y₀.B ρ + 1 ≤ 2 * P₀ ^ 5 := by
    have hβ_le_P2 : β₀ ≤ P₀ ^ 2 := by
      have h1 : β₀ ≤ Real.exp a₀ := by
        have := Real.exp_le_exp.mpr CF₀.hloga; rwa [Real.exp_log hβ₀_pos] at this
      have h2 : Real.exp a₀ = Real.exp (a₀ / 2) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (a₀ / 2) ^ 2 ≤ P₀ ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le CF₀.hexpP 2
      linarith only [h1, h2, h3]
    have hp_lt32 : pExp ρ < 3 / 2 := by
      have hL32 : ν⁻¹ < 3 / 2 := by rw [inv_lt_comm₀ hν0 (by norm_num)]; linarith only [hν1]
      linarith only [hpL, hL32]
    have hK_inv : (1 / ((ρ : ℝ) * K₀)) ^ pExp ρ ≤ β₀ := by
      have h1 : 1 / ((ρ : ℝ) * K₀) ≤ 1 / ((ρ : ℝ) * C.Kminus) :=
        one_div_le_one_div_of_le (mul_pos hρ0 C.hKminus_pos)
          (mul_le_mul_of_nonneg_left hKlo hρ0.le)
      have hnn_k : 0 ≤ 1 / ((ρ : ℝ) * K₀) := div_nonneg zero_le_one (mul_nonneg hρ0.le hK₀_pos.le)
      have h2 := Real.rpow_le_rpow hnn_k h1 (by linarith only [hp_gt1] : (0 : ℝ) ≤ pExp ρ)
      unfold βB_cut at hβ_B; linarith only [h2, hβ_B]
    have hB_le : y₀.B ρ ≤ β₀ ^ (5 / 2 : ℝ) := by
      unfold ChartState.B chartB; dsimp only [y₀, initStateOfAlpha]
      have heq : β₀ / ((ρ : ℝ) * K₀) = (1 / ((ρ : ℝ) * K₀)) * β₀ := by ring
      have hnn_k : 0 ≤ 1 / ((ρ : ℝ) * K₀) := div_nonneg zero_le_one (mul_nonneg hρ0.le hK₀_pos.le)
      rw [heq, Real.mul_rpow hnn_k hβ₀_pos.le]
      have h1 : β₀ ^ pExp ρ ≤ β₀ ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hβ₀16]) hp_lt32.le
      calc (1 / ((ρ : ℝ) * K₀)) ^ pExp ρ * β₀ ^ pExp ρ
          ≤ β₀ * β₀ ^ (3 / 2 : ℝ) := mul_le_mul hK_inv h1 (Real.rpow_pos_of_pos hβ₀_pos _).le hβ₀_pos.le
        _ = β₀ ^ (5 / 2 : ℝ) := by rw [mul_rpow_eq hβ₀_pos]; congr 1; norm_num
    have hP5 : β₀ ^ (5 / 2 : ℝ) ≤ P₀ ^ 5 := by
      calc β₀ ^ (5 / 2 : ℝ) ≤ (P₀ ^ 2) ^ (5 / 2 : ℝ) := Real.rpow_le_rpow hβ₀_pos.le hβ_le_P2 (by norm_num)
        _ = P₀ ^ (5 : ℝ) := by
            rw [← Real.rpow_natCast P₀ 2, ← Real.rpow_mul hP₀0.le]; congr 1; norm_num
        _ = P₀ ^ 5 := by rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1_le : 1 ≤ P₀ ^ 5 := one_le_pow₀ hP₀1.le
    linarith only [hB_le, hP5, h1_le]
  have hVbase_bound : ∀ x ≥ C.Xc, |VbaseU x| + |VbaseV x| ≤ 2 * Ntot.eval a₀ * P₀ ^ 5 * (1 + x) ^ 3 := by
    intro x hx
    have hlam0 : 0 < lam0 := Real.exp_pos _
    have hx0 : 0 ≤ x := C.hXc_pos.le.trans hx
    by_cases hmem : x ∈ Icc (y₀.Xi ρ C.R) (2 * y₀.Xi ρ C.R)
    · have hχ_bd : |χ (lam0 * x) * (χ (lam0 * x) - 1)| ≤ 1 := by
        have h := hχ.2.2.1 (lam0 * x)
        have h1 : |χ (lam0 * x)| ≤ 1 := by rw [abs_of_nonneg h.1]; exact h.2
        have h2 : |χ (lam0 * x) - 1| ≤ 1 := by rw [abs_sub_comm, abs_of_nonneg (by linarith only [h.2])]; linarith only [h.1]
        rw [abs_mul]; exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans (by norm_num)
      have h1x3 : 1 + x ≤ (1 + x) ^ 3 := le_self_pow₀ (by linarith only [hx0]) (by norm_num)
      have hbv : |f0 x| + |(ρ : ℝ) * y₀.B ρ + yh0 x| ≤ Naux.eval a₀ * (y₀.B ρ + 1) * (1 + x) := hBase_bd x hmem
      have hsum : |VbaseU x| + |VbaseV x| ≤ |f0 x| + |(ρ : ℝ) * y₀.B ρ + yh0 x| := by
        unfold VbaseU VbaseV
        rw [abs_mul (χ (lam0 * x) * (χ (lam0 * x) - 1)) (f0 x),
            abs_mul (χ (lam0 * x) * (χ (lam0 * x) - 1)) ((ρ : ℝ) * y₀.B ρ + yh0 x)]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hχ_bd)
          (mul_le_of_le_one_left (abs_nonneg _) hχ_bd)
      have hB0_nn : 0 ≤ y₀.B ρ + 1 := by
        have hBnn : 0 ≤ y₀.B ρ := Real.rpow_nonneg (div_nonneg hβ₀_pos.le (mul_nonneg hρ0.le hK₀_pos.le)) _
        linarith only [hBnn]
      have h2 := mul_le_mul (mul_le_mul hNtot_dom.2.2.2.2.2.2.2.1 hB0_le_P₀5 hB0_nn (by linarith only [hNtot_ge1]))
        h1x3 (by linarith only [hx0]) (mul_nonneg (by linarith only [hNtot_ge1]) (mul_nonneg (by norm_num) (pow_nonneg hP₀0.le 5)))
      linarith only [hsum, hbv, h2]
    · have hzero : χ (lam0 * x) * (χ (lam0 * x) - 1) = 0 := by
        rcases lt_or_ge x (y₀.Xi ρ C.R) with hlt | hge
        · have hX : |lam0 * x| ≤ C.R := by
            rw [abs_of_nonneg (mul_nonneg hlam0.le hx0)]
            have h1 := mul_le_mul_of_nonneg_left hlt.le hlam0.le
            unfold ChartState.Xi at h1; rwa [mul_div_cancel₀ _ hlam0.ne'] at h1
          rw [hχ.2.2.2.1 _ hX]; ring
        · have hgt : 2 * y₀.Xi ρ C.R < x := by
            by_contra hle; push Not at hle; exact hmem ⟨hge, hle⟩
          have hX : 2 * C.R ≤ |lam0 * x| := by
            rw [abs_of_nonneg (mul_nonneg hlam0.le hx0)]
            have h1 := mul_le_mul_of_nonneg_left hgt.le hlam0.le
            unfold ChartState.Xi at h1
            have e : lam0 * (2 * (C.R / lam0)) = 2 * C.R := by field_simp [hlam0.ne']
            linarith only [h1, e]
          rw [hχ.2.2.2.2 _ hX]; ring
      unfold VbaseU VbaseV; rw [hzero, zero_mul, zero_mul, abs_zero, add_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hNtot_ge1])) (pow_nonneg hP₀0.le 5))
        (pow_nonneg (by linarith only [hx0]) 3)
  -- Helper: bound `x2Norm a u0u u0v ≤ (1/16) * P₀ ^ (-(C.H0 + 6))` for EVERY `β ≥ β₀`!
  have hx2_u0 : ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      x2Norm (refA ν β) u0u u0v ≤ (1 / 16) * P₀ ^ (-(C.H0 + 6)) := by
    intro β hβ hβ_ge
    have hMβ := hMono β₀ β hβ₀ hβ hβ_mono hβ_ge
    let a := refA ν β
    have ha1 : 1 ≤ a := by linarith only [hMβ.1, ha₀50]
    -- Gaussian bound at `C.Xc`:
    have hgwXc : gw a C.Xc ≤ (Np.eval a₀ / P₀) ^ (2 * C.H0 + 2 * C.H + 14) :=
      gaussian_Xc_le hMβ.1 hP₀0 hNp_pos hNp_le_P₀ hH₀.1.2.1
    have hsqrt_gw : √(gw a C.Xc) ≤ (Np.eval a₀ / P₀) ^ (C.H0 + C.H + 7) := by
      rw [Real.sqrt_eq_rpow]
      calc (gw a C.Xc) ^ (1 / 2 : ℝ)
          ≤ ((Np.eval a₀ / P₀) ^ (2 * C.H0 + 2 * C.H + 14)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (gw_pos a C.Xc).le hgwXc (by norm_num)
        _ = (Np.eval a₀ / P₀) ^ (C.H0 + C.H + 7) := by
            rw [← Real.rpow_mul (div_nonneg hNp_pos.le hP₀0.le)]; congr 1; ring
    have hNp_pow : (Np.eval a₀) ^ (C.H0 + C.H + 7) ≤ (1 + Np.eval a₀) ^ Npow_exp := by
      have hceil : C.H0 + C.H + 7 ≤ (Npow_exp : ℝ) := by
        have hc := Nat.le_ceil (C.H0 + C.H + 8); linarith only [hc]
      calc (Np.eval a₀) ^ (C.H0 + C.H + 7)
          ≤ (1 + Np.eval a₀) ^ (C.H0 + C.H + 7) :=
            Real.rpow_le_rpow hNp_pos.le (by linarith only) (by linarith only [C.hH0, C.hH])
        _ ≤ (1 + Np.eval a₀) ^ (Npow_exp : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hNp_pos]) hceil
        _ = (1 + Np.eval a₀) ^ Npow_exp := Real.rpow_natCast _ _
    have hsqrt_gw2 : √(gw a C.Xc) ≤ (1 + Np.eval a₀) ^ Npow_exp * P₀ ^ (-(C.H0 + C.H + 7)) := by
      rw [Real.div_rpow hNp_pos.le hP₀0.le, div_eq_mul_inv, ← Real.rpow_neg hP₀0.le] at hsqrt_gw
      exact hsqrt_gw.trans (mul_le_mul_of_nonneg_right hNp_pow (Real.rpow_pos_of_pos hP₀0 _).le)
    -- Split `u0 = (VbaseU, VbaseV) - (ϱu, 0) - (0, ϱv)` via two `x2Norm_le_sqrt2_add` steps!
    -- Part 1: `(VbaseU, VbaseV)` via `x2Norm_tail_poly3_le` at `R = C.Xc`
    have hV_x2 := x2Norm_tail_poly3_le (a := a) (R := C.Xc)
      (M := 2 * Ntot.eval a₀ * P₀ ^ 5) ha1 C.hXc_pos.le (by positivity)
      hcd_VbaseU.continuous hcd_VbaseV.continuous
      (fun x hx => hVbase_zero x ⟨hx.1.le, hx.2⟩) hVbase_bound
    -- Part 2: `(ϱu, 0)` via `x2Norm_poly3_le`
    have hϱu_x2 := x2Norm_poly3_le (a := a)
      (M := 16 * Ntot.eval a₀ ^ 4 * P₀ ^ (-(C.H0 + C.H + 8))) (u := ϱu) (v := fun _ => 0)
      ha1 (by positivity) hcd_ϱu.continuous continuous_const
      (fun x hx => by simp only [abs_zero, add_zero]; exact hϱu_bound x hx)
    -- Part 3: `(0, ϱv)` via `x2Norm_tail_poly3_le` at `R = C.Xc`
    have hϱv_x2 := x2Norm_tail_poly3_le (a := a) (R := C.Xc)
      (M := 100 * Ntot.eval a₀ ^ 3 * P₀) (u := fun _ => 0) (v := ϱv)
      ha1 C.hXc_pos.le (by positivity) continuous_const hcd_ϱv.continuous
      (fun x hx => ⟨rfl, hϱv_zero x hx.2⟩)
      (fun x hx => by simp only [abs_zero, zero_add]; exact hϱv_bound x hx)
    -- Combine `(ϱu, ϱv)` from `(ϱu, 0)` and `(0, ϱv)`
    have hm_ϱ : AEStronglyMeasurable (fun x => (ϱu x ^ 2 + ϱv x ^ 2) * gw a x) (volume.restrict (Ioi 0)) := by
      have hc : Continuous (fun x => (ϱu x ^ 2 + ϱv x ^ 2) * gw a x) := by
        have h1 := hcd_ϱu.continuous; have h2 := hcd_ϱv.continuous; unfold gw; fun_prop
      exact hc.aestronglyMeasurable
    have hϱ_int : IntegrableOn (fun x => (ϱu x ^ 2 + ϱv x ^ 2) * gw a x) (Ioi 0) := by
      have heq : (fun x => (ϱu x ^ 2 + ϱv x ^ 2) * gw a x) =
          fun x => ((ϱu x ^ 2 + (0 : ℝ) ^ 2) * gw a x) + (((0 : ℝ) ^ 2 + ϱv x ^ 2) * gw a x) := by
        funext x; ring
      rw [heq]; exact hϱu_x2.1.add hϱv_x2.1
    have hϱ_comb := x2Norm_le_sqrt2_add (a := a) (u := ϱu) (v := ϱv)
      (u₁ := ϱu) (v₁ := fun _ => 0) (u₂ := fun _ => 0) (v₂ := ϱv)
      (fun x _ => by simp) (fun x _ => by simp) hϱu_x2.1 hϱv_x2.1 hm_ϱ
    -- Combine `u0 = Vbase - ϱ`
    have hm_u0 : AEStronglyMeasurable (fun x => (u0u x ^ 2 + u0v x ^ 2) * gw a x) (volume.restrict (Ioi 0)) := by
      have hc : Continuous (fun x => (u0u x ^ 2 + u0v x ^ 2) * gw a x) := by
        have h1 := hcd_u0u.continuous; have h2 := hcd_u0v.continuous; unfold gw; fun_prop
      exact hc.aestronglyMeasurable
    have hu0_comb := x2Norm_le_sqrt2_add (a := a) (u := u0u) (v := u0v)
      (u₁ := VbaseU) (v₁ := VbaseV) (u₂ := ϱu) (v₂ := ϱv)
      (fun x _ => abs_sub _ _) (fun x _ => abs_sub _ _) hV_x2.1 hϱ_int hm_u0
    -- Bound each of the three norms by `(1 / 64) * P₀ ^ (-(C.H0 + 6))`:
    have hCXc_nn : 0 ≤ C_Xc := (Real.exp_pos _).le
    have hP7_nn : 0 ≤ P₀ ^ (-(C.H0 + C.H + 7)) := (Real.rpow_pos_of_pos hP₀0 _).le
    have hP8_nn : 0 ≤ P₀ ^ (-(C.H0 + C.H + 8)) := (Real.rpow_pos_of_pos hP₀0 _).le
    have h1_Nbig : 10 ^ 7 * C_Xc * Nbig.eval a₀ ≤ P₀ := by
      have h1 : 10 ^ 7 * C_Xc ≤ Cscale := by
        have hXc1 : 1 ≤ (1 + C.Xc) ^ 6 := one_le_pow₀ (by linarith only [C.hXc_pos])
        have hKp1 : 1 ≤ (1 + C.Kplus) ^ 2 := one_le_pow₀ (by linarith only [C.hKminus_pos, C.hKmp])
        have hprod : 1 ≤ (1 + C.Xc) ^ 6 * (1 + C.Kplus) ^ 2 := one_le_mul_of_one_le_of_one_le hXc1 hKp1
        have hmul := le_mul_of_one_le_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 7) hCXc_nn) hprod
        have heq : 10 ^ 7 * C_Xc * ((1 + C.Xc) ^ 6 * (1 + C.Kplus) ^ 2) =
            10 ^ 7 * C_Xc * (1 + C.Xc) ^ 6 * (1 + C.Kplus) ^ 2 := by ring
        linarith only [hmul, heq, hCscale_ge.1]
      exact (mul_le_mul_of_nonneg_right h1 (Nbig.eval_nonneg ha₀0.le)).trans hNbig_le_P₀
    have hNt_nn : 0 ≤ Ntot.eval a₀ := by linarith only [hNtot_ge1]
    have hNt_pow4 : Ntot.eval a₀ ^ 4 ≤ (1 + Ntot.eval a₀) ^ 4 :=
      pow_le_pow_left₀ hNt_nn (by linarith only) 4
    have hNt_pow3 : Ntot.eval a₀ ^ 3 ≤ (1 + Ntot.eval a₀) ^ 4 :=
      (pow_le_pow_right₀ hNtot_ge1 (by norm_num : 3 ≤ 4)).trans hNt_pow4
    have hNt_pow1 : Ntot.eval a₀ ≤ (1 + Ntot.eval a₀) ^ 4 :=
      (le_self_pow₀ hNtot_ge1 (by norm_num)).trans hNt_pow3
    have h_bV : x2Norm a VbaseU VbaseV ≤ (1 / 64) * P₀ ^ (-(C.H0 + 6)) := by
      have h1 : 256 * (2 * Ntot.eval a₀ * P₀ ^ 5) * C_Xc * √(gw a C.Xc) ≤
          (512 * C_Xc * Nbig.eval a₀) * (P₀ ^ 5 * P₀ ^ (-(C.H0 + C.H + 7))) := by
        have h2 := mul_le_mul_of_nonneg_left hsqrt_gw2
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 256) (mul_nonneg (show 0 ≤ 2 * Ntot.eval a₀ by linarith only [hNt_nn]) (pow_nonneg hP₀0.le 5))) hCXc_nn)
        have h3 : Ntot.eval a₀ * (1 + Np.eval a₀) ^ Npow_exp ≤ Nbig.eval a₀ := by
          rw [hNbig_all a₀, mul_comm]
          exact mul_le_mul_of_nonneg_left hNt_pow1 (pow_nonneg (show 0 ≤ 1 + Np.eval a₀ by linarith only [hNp_pos]) Npow_exp)
        have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 512) hCXc_nn)
        have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg (pow_nonneg hP₀0.le 5) hP7_nn)
        have hr1 : 256 * (2 * Ntot.eval a₀ * P₀ ^ 5) * C_Xc * ((1 + Np.eval a₀) ^ Npow_exp * P₀ ^ (-(C.H0 + C.H + 7))) =
            512 * C_Xc * (Ntot.eval a₀ * (1 + Np.eval a₀) ^ Npow_exp) * (P₀ ^ 5 * P₀ ^ (-(C.H0 + C.H + 7))) := by ring
        linarith only [h2, h5, hr1]
      have h2 : 512 * C_Xc * Nbig.eval a₀ ≤ (1 / 64) * P₀ := by
        have hnn : 0 ≤ C_Xc * Nbig.eval a₀ := mul_nonneg hCXc_nn (Nbig.eval_nonneg ha₀0.le)
        linarith only [h1_Nbig, hnn]
      have h3 : P₀ * (P₀ ^ 5 * P₀ ^ (-(C.H0 + C.H + 7))) ≤ P₀ ^ (-(C.H0 + 6)) := by
        have heq : P₀ * (P₀ ^ 5 * P₀ ^ (-(C.H0 + C.H + 7))) = P₀ ^ (6 + -(C.H0 + C.H + 7)) := by
          have h6 : P₀ * P₀ ^ 5 = P₀ ^ (6 : ℝ) := by
            rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          rw [← mul_assoc, h6, ← Real.rpow_add hP₀0]
        rw [heq]
        exact Real.rpow_le_rpow_of_exponent_le hP₀1.le (by linarith only [C.hH])
      have h4 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (pow_nonneg hP₀0.le 5) hP7_nn)
      have h5 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 64)
      have hr : 1 / 64 * P₀ * (P₀ ^ 5 * P₀ ^ (-(C.H0 + C.H + 7))) = 1 / 64 * (P₀ * (P₀ ^ 5 * P₀ ^ (-(C.H0 + C.H + 7)))) := by ring
      exact hV_x2.2.trans (h1.trans (h4.trans (hr.le.trans h5)))
    have h_bϱu : x2Norm a ϱu (fun _ => 0) ≤ (1 / 128) * P₀ ^ (-(C.H0 + 6)) := by
      have h1 : 256 * (16 * Ntot.eval a₀ ^ 4 * P₀ ^ (-(C.H0 + C.H + 8))) ≤
          (4096 * Nbig.eval a₀) * P₀ ^ (-(C.H0 + C.H + 8)) := by
        have h_1 : Ntot.eval a₀ ^ 4 ≤ Nbig.eval a₀ := by
          rw [hNbig_all a₀]
          exact hNt_pow4.trans (le_mul_of_one_le_left (pow_nonneg (by linarith only [hNt_nn]) 4) (one_le_pow₀ (by linarith only [hNp_pos])))
        have h_2 := mul_le_mul_of_nonneg_left h_1 (by norm_num : (0 : ℝ) ≤ 4096)
        have h_3 := mul_le_mul_of_nonneg_right h_2 hP8_nn
        have hr : 256 * (16 * Ntot.eval a₀ ^ 4 * P₀ ^ (-(C.H0 + C.H + 8))) = 4096 * Ntot.eval a₀ ^ 4 * P₀ ^ (-(C.H0 + C.H + 8)) := by ring
        linarith only [h_3, hr]
      have h2 : 4096 * Nbig.eval a₀ ≤ (1 / 128) * P₀ := by
        have h1d : 10 ^ 7 * Nbig.eval a₀ ≤ P₀ :=
          (mul_le_mul_of_nonneg_right hCscale_ge.2 (Nbig.eval_nonneg ha₀0.le)).trans hNbig_le_P₀
        linarith only [h1d, Nbig.eval_nonneg ha₀0.le]
      have h3 : P₀ * P₀ ^ (-(C.H0 + C.H + 8)) ≤ P₀ ^ (-(C.H0 + 6)) := by
        rw [mul_rpow_eq hP₀0]
        exact Real.rpow_le_rpow_of_exponent_le hP₀1.le (by linarith only [C.hH])
      have h4 := mul_le_mul_of_nonneg_right h2 hP8_nn
      have h5 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 128)
      have hr : 1 / 128 * P₀ * P₀ ^ (-(C.H0 + C.H + 8)) = 1 / 128 * (P₀ * P₀ ^ (-(C.H0 + C.H + 8))) := by ring
      exact hϱu_x2.2.trans (h1.trans (h4.trans (hr.le.trans h5)))
    have h_bϱv : x2Norm a (fun _ => 0) ϱv ≤ (1 / 128) * P₀ ^ (-(C.H0 + 6)) := by
      have h1 : 256 * (100 * Ntot.eval a₀ ^ 3 * P₀) * C_Xc * √(gw a C.Xc) ≤
          (25600 * C_Xc * Nbig.eval a₀) * (P₀ * P₀ ^ (-(C.H0 + C.H + 7))) := by
        have h2 := mul_le_mul_of_nonneg_left hsqrt_gw2 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 256) (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) (pow_nonneg hNt_nn 3)) hP₀0.le)) hCXc_nn)
        have h3 : Ntot.eval a₀ ^ 3 * (1 + Np.eval a₀) ^ Npow_exp ≤ Nbig.eval a₀ := by
          rw [hNbig_all a₀, mul_comm]
          exact mul_le_mul_of_nonneg_left hNt_pow3 (pow_nonneg (show 0 ≤ 1 + Np.eval a₀ by linarith only [hNp_pos]) Npow_exp)
        have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 25600) hCXc_nn)
        have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg hP₀0.le hP7_nn)
        have hr : 256 * (100 * Ntot.eval a₀ ^ 3 * P₀) * C_Xc * ((1 + Np.eval a₀) ^ Npow_exp * P₀ ^ (-(C.H0 + C.H + 7))) =
            25600 * C_Xc * (Ntot.eval a₀ ^ 3 * (1 + Np.eval a₀) ^ Npow_exp) * (P₀ * P₀ ^ (-(C.H0 + C.H + 7))) := by ring
        linarith only [h2, h5, hr]
      have h2 : 25600 * C_Xc * Nbig.eval a₀ ≤ (1 / 128) * P₀ := by
        have hnn : 0 ≤ C_Xc * Nbig.eval a₀ := mul_nonneg hCXc_nn (Nbig.eval_nonneg ha₀0.le)
        linarith only [h1_Nbig, hnn]
      have h3 : P₀ * (P₀ * P₀ ^ (-(C.H0 + C.H + 7))) ≤ P₀ ^ (-(C.H0 + 6)) := by
        have heq : P₀ * (P₀ * P₀ ^ (-(C.H0 + C.H + 7))) = P₀ ^ (2 + -(C.H0 + C.H + 7)) := by
          rw [← mul_assoc, ← sq, ← Real.rpow_two, ← Real.rpow_add hP₀0]
        rw [heq]
        exact Real.rpow_le_rpow_of_exponent_le hP₀1.le (by linarith only [C.hH])
      have h4 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hP₀0.le hP7_nn)
      have h5 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 128)
      have hr : 1 / 128 * P₀ * (P₀ * P₀ ^ (-(C.H0 + C.H + 7))) = 1 / 128 * (P₀ * (P₀ * P₀ ^ (-(C.H0 + C.H + 7)))) := by ring
      exact hϱv_x2.2.trans (h1.trans (h4.trans (hr.le.trans h5)))
    have hsqrt2_32 : √2 ≤ 3 / 2 := by
      calc √2 ≤ √(9 / 4) := Real.sqrt_le_sqrt (by norm_num)
        _ = 3 / 2 := by rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hϱ_bd' : x2Norm a ϱu ϱv ≤ (3 / 128) * P₀ ^ (-(C.H0 + 6)) := by
      have hsum : x2Norm a ϱu (fun _ => 0) + x2Norm a (fun _ => 0) ϱv ≤ (1 / 64) * P₀ ^ (-(C.H0 + 6)) := by
        linarith only [h_bϱu, h_bϱv]
      have hm := mul_le_mul hsqrt2_32 hsum (add_nonneg (x2Norm_nonneg _ _ _) (x2Norm_nonneg _ _ _)) (by norm_num)
      linarith only [hϱ_comb, hm]
    have hu0_sum' : x2Norm a VbaseU VbaseV + x2Norm a ϱu ϱv ≤ (5 / 128) * P₀ ^ (-(C.H0 + 6)) := by
      linarith only [h_bV, hϱ_bd']
    have h_final' := mul_le_mul hsqrt2_32 hu0_sum' (add_nonneg (x2Norm_nonneg _ _ _) (x2Norm_nonneg _ _ _)) (by norm_num)
    have hpow_nn : 0 ≤ P₀ ^ (-(C.H0 + 6)) := (Real.rpow_pos_of_pos hP₀0 _).le
    linarith only [hu0_comb, h_final', hpow_nn]
  -- Assemble `IsNegligible PF C β₀ u0u u0v ∧ IsNegligible PF C β₀ Qu0u Qu0v` using `four_quarters`!
  have hu0v_zero5 : ∀ x ∈ Icc (0 : ℝ) 5, u0v x = 0 := by
    intro x hx
    have hxXc : x ≤ C.Xc := hx.2.trans h5_lt_Xc.le
    unfold u0v
    rw [(hVbase_zero x ⟨hx.1, hxXc⟩).2, hϱv_zero x hxXc, sub_self]
  have hx2_u0_0 : x2Norm a₀ u0u u0v ≤ (1 / 16) * P₀ ^ (-(C.H0 + 6)) := hx2_u0 β₀ hβ₀ le_rfl
  dsimp only
  refine ⟨⟨hcd_u0u.of_le (by simp), hcd_u0v.of_le (by simp), fun β hβ hβ_ge => ?_⟩,
          ⟨hcd_Qu0u.of_le (by simp), hcd_Qu0v.of_le (by simp), fun β hβ hβ_ge => ?_⟩⟩
  · -- `IsNegligible PF C β₀ u0u u0v`
    obtain ⟨⟨hdom, hres_bd⟩, _⟩ := hOp_β β hβ hβ_ge
    have hMβ := hMono β₀ β hβ₀ hβ hβ_mono hβ_ge
    let a := refA ν β; let P := refP ν β
    have hP_ge2 : 2 ≤ P := by linarith only [hMβ.2.1, hP₀b]
    have hpin0 : pinFnAt wPin ν β u0u u0v = 0 := pin_vanishes_of_support PF.hwPin hP_ge2 u0u u0v hu0v_zero5
    have hPrat_ge1 : 1 ≤ P / P₀ := (one_le_div hP₀0).mpr hMβ.2.1
    have hPrat_pos : 0 < P / P₀ := by linarith only [hPrat_ge1]
    have hsqrtP_le : √P ≤ P₀ * (P / P₀) ^ (C.H + 4) := by
      have h1 : √P = √P₀ * (P / P₀) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hP₀0.le, mul_div_cancel₀ _ hP₀0.ne']
      have h2 : √P₀ ≤ P₀ := by
        calc √P₀ ≤ √(P₀ ^ 2) := Real.sqrt_le_sqrt (le_self_pow₀ hP₀1.le (by norm_num))
          _ = P₀ := Real.sqrt_sq hP₀0.le
      have h3 : (P / P₀) ^ (1 / 2 : ℝ) ≤ (P / P₀) ^ (C.H + 4) :=
        Real.rpow_le_rpow_of_exponent_le hPrat_ge1 (by linarith only [C.hH])
      rw [h1]
      exact mul_le_mul h2 h3 (Real.rpow_pos_of_pos hPrat_pos _).le hP₀0.le
    have hx2_term : √P * x2Norm a u0u u0v ≤ (1 / 16) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by
      have h1 := mul_le_mul hsqrtP_le (hx2_u0 β hβ hβ_ge) (x2Norm_nonneg _ _ _)
        (mul_nonneg hP₀0.le (Real.rpow_pos_of_pos hPrat_pos (C.H + 4)).le)
      have h2 : P₀ * P₀ ^ (-(C.H0 + 6)) ≤ P₀ ^ (-C.H0) := by
        rw [mul_rpow_eq hP₀0]
        exact Real.rpow_le_rpow_of_exponent_le hP₀1.le (by linarith only)
      have heq : P₀ * (P / P₀) ^ (C.H + 4) * ((1 / 16) * P₀ ^ (-(C.H0 + 6))) =
          (1 / 16) * ((P₀ * P₀ ^ (-(C.H0 + 6))) * (P / P₀) ^ (C.H + 4)) := by ring
      have h3 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hPrat_pos (C.H + 4)).le) (by norm_num : (0 : ℝ) ≤ 1 / 16)
      linarith only [h1, heq, h3]
    refine ⟨hdom, fun lamStar hlam => ?_⟩
    have hres := hres_bd lamStar hlam
    let B := P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)
    have hB_nn : 0 ≤ B := mul_nonneg (Real.rpow_pos_of_pos hP₀0 _).le (Real.rpow_pos_of_pos hPrat_pos _).le
    rw [hpin0, abs_zero, mul_zero]
    dsimp only at hres ⊢
    generalize hpr : prepFnNorm a P C.H C.Jsp C.Kout _ _ = pr at ⊢
    have hres' : pr ≤ 1 / 2 * B := hpr ▸ hres
    have hfq := four_quarters (B := B)
      (c1 := pr / 2) (c2 := pr / 2) (c3 := 0) (c4 := √P * x2Norm a u0u u0v)
      (by linarith only [hres']) (by linarith only [hres']) (by linarith only [hB_nn]) (by linarith only [hx2_term, hB_nn])
    linarith only [hfq]
  · -- `IsNegligible PF C β₀ Qu0u Qu0v` via `RC9Frames.four_quarters`!
    obtain ⟨_, ⟨hdomQ, hCent_bd, hresQ_bd⟩⟩ := hOp_β β hβ hβ_ge
    have hMβ := hMono β₀ β hβ₀ hβ hβ_mono hβ_ge
    let a := refA ν β; let P := refP ν β
    have hP_ge2 : 2 ≤ P := by linarith only [hMβ.2.1, hP₀b]
    have hP0_pos : 0 < P := by linarith only [hP_ge2]
    have hpin0 : pinFnAt wPin ν β u0u u0v = 0 := pin_vanishes_of_support PF.hwPin hP_ge2 u0u u0v hu0v_zero5
    have hPrat_ge1 : 1 ≤ P / P₀ := (one_le_div hP₀0).mpr hMβ.2.1
    have hPrat_pos : 0 < P / P₀ := by linarith only [hPrat_ge1]
    have hsqrtP_le : √P ≤ P₀ * (P / P₀) ^ (C.H + 4) := by
      have h1 : √P = √P₀ * (P / P₀) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hP₀0.le, mul_div_cancel₀ _ hP₀0.ne']
      have h2 : √P₀ ≤ P₀ := by
        calc √P₀ ≤ √(P₀ ^ 2) := Real.sqrt_le_sqrt (le_self_pow₀ hP₀1.le (by norm_num))
          _ = P₀ := Real.sqrt_sq hP₀0.le
      have h3 : (P / P₀) ^ (1 / 2 : ℝ) ≤ (P / P₀) ^ (C.H + 4) :=
        Real.rpow_le_rpow_of_exponent_le hPrat_ge1 (by linarith only [C.hH])
      rw [h1]
      exact mul_le_mul h2 h3 (Real.rpow_pos_of_pos hPrat_pos _).le hP₀0.le
    have hpsi_le : ∀ i ∈ centralModes, |S₀.psiFn i u0u u0v| ≤ (1 / 16) * P₀ ^ (-(C.H0 + 4)) := by
      intro i hi
      have h1 := (hPsi_bd i hi).trans (mul_le_mul_of_nonneg_left hx2_u0_0 (sq_nonneg P₀))
      have h2 : P₀ ^ 2 * P₀ ^ (-(C.H0 + 6)) = P₀ ^ (-(C.H0 + 4)) := by
        rw [← Real.rpow_two, ← Real.rpow_add hP₀0]; congr 1; ring
      have hr : P₀ ^ 2 * (1 / 16 * P₀ ^ (-(C.H0 + 6))) = 1 / 16 * (P₀ ^ 2 * P₀ ^ (-(C.H0 + 6))) := by ring
      linarith only [h1, h2, hr]
    have hcent_term : ∀ i ∈ centralModes,
        |S₀.psiFn i u0u u0v| * (P * |pinFnAt wPin ν β (S₀.phiU i) (S₀.phiV i)| +
          √P * x2Norm a (S₀.phiU i) (S₀.phiV i)) ≤
        (1 / 16) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by
      intro i hi
      have h1 := mul_le_mul (hpsi_le i hi) (hCent_bd i hi)
        (add_nonneg (mul_nonneg hP0_pos.le (abs_nonneg _)) (mul_nonneg (Real.sqrt_nonneg P) (x2Norm_nonneg _ _ _)))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16) (Real.rpow_pos_of_pos hP₀0 _).le)
      have h2 : P₀ ^ (-(C.H0 + 4)) * P₀ ^ 3 ≤ P₀ ^ (-C.H0) := by
        rw [← Real.rpow_natCast P₀ 3, ← Real.rpow_add hP₀0]
        exact Real.rpow_le_rpow_of_exponent_le hP₀1.le (by push_cast; linarith only)
      have heq : (1 / 16) * P₀ ^ (-(C.H0 + 4)) * (P₀ ^ 3 * (P / P₀) ^ (C.H + 4)) =
          (1 / 16) * ((P₀ ^ (-(C.H0 + 4)) * P₀ ^ 3) * (P / P₀) ^ (C.H + 4)) := by ring
      have h3 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hPrat_pos (C.H + 4)).le) (by norm_num : (0 : ℝ) ≤ 1 / 16)
      linarith only [h1, heq, h3]
    have hx2_term : √P * x2Norm a u0u u0v ≤ (1 / 16) * (P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)) := by
      have h1 := mul_le_mul hsqrtP_le (hx2_u0 β hβ hβ_ge) (x2Norm_nonneg _ _ _)
        (mul_nonneg hP₀0.le (Real.rpow_pos_of_pos hPrat_pos (C.H + 4)).le)
      have h2 : P₀ * P₀ ^ (-(C.H0 + 6)) ≤ P₀ ^ (-C.H0) := by
        rw [mul_rpow_eq hP₀0]
        exact Real.rpow_le_rpow_of_exponent_le hP₀1.le (by linarith only)
      have heq : P₀ * (P / P₀) ^ (C.H + 4) * ((1 / 16) * P₀ ^ (-(C.H0 + 6))) =
          (1 / 16) * ((P₀ * P₀ ^ (-(C.H0 + 6))) * (P / P₀) ^ (C.H + 4)) := by ring
      have h3 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hPrat_pos (C.H + 4)).le) (by norm_num : (0 : ℝ) ≤ 1 / 16)
      linarith only [h1, heq, h3]
    refine ⟨hdomQ, fun lamStar hlam => ?_⟩
    obtain ⟨hresQ, hpinQ_eq, hx2Q_le⟩ := hresQ_bd lamStar hlam
    have hpinQ_bd : P * |pinFnAt wPin ν β Qu0u Qu0v| ≤
        |S₀.psiFn .weak u0u u0v| * (P * |pinFnAt wPin ν β (S₀.phiU .weak) (S₀.phiV .weak)|) +
        |S₀.psiFn .amp u0u u0v| * (P * |pinFnAt wPin ν β (S₀.phiU .amp) (S₀.phiV .amp)|) := by
      rw [hpinQ_eq, hpin0, zero_sub]
      have htri : |-((S₀.psiFn .weak u0u u0v * pinFnAt wPin ν β (S₀.phiU .weak) (S₀.phiV .weak))) -
          S₀.psiFn .amp u0u u0v * pinFnAt wPin ν β (S₀.phiU .amp) (S₀.phiV .amp)| ≤
          |S₀.psiFn .weak u0u u0v| * |pinFnAt wPin ν β (S₀.phiU .weak) (S₀.phiV .weak)| +
          |S₀.psiFn .amp u0u u0v| * |pinFnAt wPin ν β (S₀.phiU .amp) (S₀.phiV .amp)| := by
        calc _ ≤ |-((S₀.psiFn .weak u0u u0v * pinFnAt wPin ν β (S₀.phiU .weak) (S₀.phiV .weak)))| +
              |S₀.psiFn .amp u0u u0v * pinFnAt wPin ν β (S₀.phiU .amp) (S₀.phiV .amp)| := abs_sub _ _
          _ = _ := by rw [abs_neg, abs_mul, abs_mul]
      have hmul := mul_le_mul_of_nonneg_left htri hP0_pos.le
      have hr : P * (|S₀.psiFn .weak u0u u0v| * |pinFnAt wPin ν β (S₀.phiU .weak) (S₀.phiV .weak)| +
          |S₀.psiFn .amp u0u u0v| * |pinFnAt wPin ν β (S₀.phiU .amp) (S₀.phiV .amp)|) =
          |S₀.psiFn .weak u0u u0v| * (P * |pinFnAt wPin ν β (S₀.phiU .weak) (S₀.phiV .weak)|) +
          |S₀.psiFn .amp u0u u0v| * (P * |pinFnAt wPin ν β (S₀.phiU .amp) (S₀.phiV .amp)|) := by ring
      linarith only [hmul, hr]
    have hx2Q_bd := mul_le_mul_of_nonneg_left hx2Q_le (Real.sqrt_nonneg P)
    let B := P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)
    have hB_nn : 0 ≤ B := mul_nonneg (Real.rpow_pos_of_pos hP₀0 _).le (Real.rpow_pos_of_pos hPrat_pos _).le
    have hcw := hcent_term .weak (by simp [centralModes])
    have hca := hcent_term .amp (by simp [centralModes])
    dsimp only at hresQ ⊢
    generalize hpr : prepFnNorm a P C.H C.Jsp C.Kout _ _ = pr at ⊢
    have hresQ' : pr ≤ 1 / 2 * B := hpr ▸ hresQ
    have h4 := four_quarters (B := B)
      (c1 := pr / 2) (c2 := pr / 2)
      (c3 := √P * x2Norm a u0u u0v +
        |S₀.psiFn .weak u0u u0v| * (P * |pinFnAt wPin ν β (S₀.phiU .weak) (S₀.phiV .weak)| +
          √P * x2Norm a (S₀.phiU .weak) (S₀.phiV .weak)))
      (c4 := |S₀.psiFn .amp u0u u0v| * (P * |pinFnAt wPin ν β (S₀.phiU .amp) (S₀.phiV .amp)| +
          √P * x2Norm a (S₀.phiU .amp) (S₀.phiV .amp)))
      (by linarith only [hresQ']) (by linarith only [hresQ'])
      (by linarith only [hx2_term, hcw, hB_nn]) (by linarith only [hca, hB_nn])
    have hdist : √P * (x2Norm a u0u u0v +
          |S₀.psiFn .weak u0u u0v| * x2Norm a (S₀.phiU .weak) (S₀.phiV .weak) +
          |S₀.psiFn .amp u0u u0v| * x2Norm a (S₀.phiU .amp) (S₀.phiV .amp)) +
        (|S₀.psiFn .weak u0u u0v| * (P * |pinFnAt wPin ν β (S₀.phiU .weak) (S₀.phiV .weak)|) +
          |S₀.psiFn .amp u0u u0v| * (P * |pinFnAt wPin ν β (S₀.phiU .amp) (S₀.phiV .amp)|)) =
        (√P * x2Norm a u0u u0v +
          |S₀.psiFn .weak u0u u0v| * (P * |pinFnAt wPin ν β (S₀.phiU .weak) (S₀.phiV .weak)| +
            √P * x2Norm a (S₀.phiU .weak) (S₀.phiV .weak))) +
        |S₀.psiFn .amp u0u u0v| * (P * |pinFnAt wPin ν β (S₀.phiU .amp) (S₀.phiV .amp)| +
          √P * x2Norm a (S₀.phiU .amp) (S₀.phiV .amp)) := by ring
    linarith only [hpinQ_bd, hx2Q_bd, h4, hdist]

/-- **Lemma `rc9:negl` (#67, paper line 29745)**, chaining within-track `rc9_Qfree_of`,
`rc9_frames_of`, `rc9_fast_of`, and `rc9_amp_of` so only cross-track statements and literal
`Need.*` inputs remain. -/
theorem rc9_negl_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hPin : ∀ C' : CutsData, filteredprepv6_pinned_statement' PF C')
    (hCols : ∀ C' : CutsData, filteredprepv6_columns_statement' PF C')
    (hFastCol : uc8_fastcol_statement' PF)
    (hQIn : Need.QfreeInputs PF)
    (hFrAux : Need.FrameAuxInputs PF)
    (hFLIn : Need.FastLocInputs PF)
    (hFaIn : Need.FastFaInputs PF)
    (hAmpIn : ∀ C' : CutsData, Need.AmpColumnInputs PF C')
    (hNeglIn : Need.NeglInputs PF ρ C χ) :
    rc9_negl_statement' PF ρ C χ :=
  rc9_negl_of_cols PF ρ C χ
    (rc9_Qfree_of PF hQIn)
    (rc9_frames_of PF hQIn hFrAux)
    (rc9_fast_of PF hFastCol hQIn hFLIn hFaIn)
    (fun C' => rc9_amp_of PF C' (hPin C') (hCols C') (hAmpIn C'))
    hFastCol hNeglIn


end ThermoBlowup.Dyn.VIIC
