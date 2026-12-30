/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track S (Part 7b1): Elimination Identity and Real-Analysis Estimates for `TubeImpliesInputs`

Provides the modular real-analysis building blocks used by `FinS7b.lean` to prove
`tubeImpliesInputs_part1_final`:
1. Elementary Gaussian-weight & integral-splitting helpers (`innerTheta_ge_one_add_neg_half`,
   `integrableOn_of_poly_gw1`, `tendsto_poly_mul_gw_zero`, `hasDerivAt_gw`, `gwNu_le_gw`,
   `gw_le_gw1`, `gwNu_eq_gw`, `continuous_gwNu`, `setIntegral_Ioi_split3`, `setIntegral_Ioc_split3`).
2. `amp_ibp_elimination`: exact `c_amp`-free elimination identity combining the fuel (`gwNu a ν`)
   and temperature (`gw a`) integration-by-parts identities of `𝓛 φ_amp = λ_amp φ_amp` and `F_a`.
3. `amp_ratio_bound`: upper bound `A₂ / A₁ ≤ 5 * (gwNu a ν 1 / gw a 1)`.
4. `amp_rhs_lower_bound`: lower bound `((ν⁻¹ - 1) / 16) * a * gwNu a ν 1 ≤ |RHS|`.
5. `amp_lhs_upper_bound`: upper bound
   `|LHS| ≤ (24 * √(K_cut * a) + 72) * gwNu a ν 1 * (P * y0FnNorm a P M E χu χv) + gwNu a ν 1`.
-/
import ThermoBlowup.FinS7a
import ThermoBlowup.FinS1b0

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.S

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Modes ThermoBlowup.Dyn.PF

/-! ### 1. Elementary helpers -/

lemma innerTheta_ge_one_add_neg_half {η : ℝ} (hη : η ≤ 0) :
    1 + (-η) / 2 ≤ innerTheta η := by
  have hderiv : ∀ x ≤ (0 : ℝ), fundY1 x ≤ -(1 / 2 : ℝ) := fun x hx => by
    have hθ1 : 1 ≤ innerTheta x := by
      have := innerTheta_strictAnti.antitone hx
      rwa [innerTheta_zero] at this
    have hF1 : innerF 1 ≤ innerF (innerTheta x) :=
      innerF_monotoneOn (by norm_num : (0 : ℝ) ≤ 1) (innerTheta_pos x).le hθ1
    have hF_lo : (1 / 4 : ℝ) ≤ innerF 1 := by
      unfold innerF
      have he1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
      have hinv : Real.exp (-1) ≤ 3 / 8 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith only [he1]
      linarith only [hinv]
    have hsq : (1 / 2 : ℝ) ≤ √(innerF (innerTheta x)) := by
      calc (1 / 2 : ℝ) = √((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √(innerF (innerTheta x)) := Real.sqrt_le_sqrt (by linarith only [hF1, hF_lo])
    unfold fundY1; linarith only [hsq]
  have h := sub_le_sub_of_hasDerivAt_le (φ := innerTheta) (φ' := fundY1)
    (ψ := fun x => -(1 / 2 : ℝ) * x) (ψ' := fun _ => -(1 / 2 : ℝ)) hη
    (fun x _ => hasDerivAt_innerTheta x)
    (fun x _ => by simpa [mul_one] using (hasDerivAt_id' x).const_mul (-(1 / 2 : ℝ)))
    (fun x hx => hderiv x hx.2)
  rw [innerTheta_zero] at h
  linarith only [h]

lemma integrableOn_of_poly_gw1 {f : ℝ → ℝ} {C : ℝ} {k : ℕ}
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hbd : ∀ x > 0, |f x| ≤ C * (1 + x) ^ k * gw 1 x) :
    IntegrableOn f (Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn (fun x => C * ((1 + x) ^ k * gw 1 x)) (Ioi (0 : ℝ)) :=
    (integrableOn_one_add_pow_gw1 k).const_mul C
  refine hdom.mono' hm ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs, ← mul_assoc]
  exact hbd x hx

lemma tendsto_poly_mul_gw_zero {b C : ℝ} (hb : 0 < b) (k : ℕ) {g : ℝ → ℝ}
    (hg : ∀ x ≥ 1, |g x| ≤ C * (1 + x) ^ k * gw b x) :
    Tendsto g atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => C * (2 * x) ^ k * Real.exp (-(b / 2) * x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (b / 2 * x) ^ k * Real.exp (-(b / 2 * x))) atTop (𝓝 0) :=
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
        (Tendsto.const_mul_atTop (by positivity : 0 < b / 2) tendsto_id)
    have h2 : Tendsto (fun x : ℝ => (C * (4 / b) ^ k) * ((b / 2 * x) ^ k * Real.exp (-(b / 2 * x))))
        atTop (𝓝 0) := by simpa using h1.const_mul (C * (4 / b) ^ k)
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _
    have h4 : (4 / b) * (b / 2 * x) = 2 * x := by field_simp [hb.ne']; ring
    have h5 : (4 / b) ^ k * (b / 2 * x) ^ k = (2 * x) ^ k := by rw [← mul_pow, h4]
    have h6 : -(b / 2 * x) = -(b / 2) * x := by ring
    rw [h6]; calc C * (4 / b) ^ k * ((b / 2 * x) ^ k * Real.exp (-(b / 2) * x))
        = C * ((4 / b) ^ k * (b / 2 * x) ^ k) * Real.exp (-(b / 2) * x) := by ring
      _ = C * (2 * x) ^ k * Real.exp (-(b / 2) * x) := by rw [h5]
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs]
  refine (hg x hx).trans ?_
  have h1x : 1 + x ≤ 2 * x := by linarith only [hx]
  have hgw : gw b x ≤ Real.exp (-(b / 2) * x) := by
    unfold gw; apply Real.exp_le_exp.mpr
    have hx2 : x ≤ x ^ 2 := by nlinarith only [hx]
    nlinarith only [hb, hx2]
  have hC0 : 0 ≤ C := by
    have h0 := (abs_nonneg (g 1)).trans (hg 1 le_rfl)
    have hp : 0 < (1 + (1 : ℝ)) ^ k * gw b 1 := mul_pos (by positivity) (gw_pos b 1)
    nlinarith only [h0, hp]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hx]) h1x k) hC0)
    hgw (gw_pos b x).le (by positivity)

lemma hasDerivAt_gw (b x : ℝ) : HasDerivAt (gw b) (-(b * x) * gw b x) x := by
  unfold gw
  have h1 : HasDerivAt (fun t : ℝ => -(b * t ^ 2) / 2) (-(b * x)) x := by
    have h := (((hasDerivAt_id x).pow 2).const_mul b).neg.div_const 2
    refine h.congr_deriv ?_; simp only [id_eq]; ring
  have h2 := h1.exp
  refine h2.congr_deriv ?_; ring

lemma gwNu_le_gw {a ν x : ℝ} (ha : 0 ≤ a) (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    gwNu a ν x ≤ gw a x := by
  unfold gwNu gw
  apply Real.exp_le_exp.mpr
  have h1 : a ≤ a / ν := by rw [le_div_iff₀ hν0]; nlinarith only [ha, hν1]
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg x)
  linarith only [h2]

lemma gw_le_gw1 {a x : ℝ} (ha : 1 ≤ a) : gw a x ≤ gw 1 x := by
  unfold gw
  apply Real.exp_le_exp.mpr
  have h1 := mul_le_mul_of_nonneg_right ha (sq_nonneg x)
  linarith only [h1]

lemma gwNu_eq_gw (a ν x : ℝ) : gwNu a ν x = gw (a / ν) x := by
  unfold gwNu gw; congr 1

lemma continuous_gwNu (a ν : ℝ) : Continuous (gwNu a ν) := by
  have : gwNu a ν = gw (a / ν) := funext (gwNu_eq_gw a ν)
  rw [this]; exact continuous_gw (a / ν)

lemma setIntegral_Ioi_split3 {xc xh : ℝ} (h0 : 0 < xc) (hch : xc ≤ xh) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi (0 : ℝ))) :
    ∫ x in Ioi (0 : ℝ), g x =
      (∫ x in Ioc 0 xc, g x) + (∫ x in Ioc xc xh, g x) + (∫ x in Ioi xh, g x) := by
  have hu1 : Ioi (0 : ℝ) = Ioc 0 xc ∪ Ioi xc := (Ioc_union_Ioi_eq_Ioi h0.le).symm
  have hu2 : Ioi xc = Ioc xc xh ∪ Ioi xh := (Ioc_union_Ioi_eq_Ioi hch).symm
  have h1 : IntegrableOn g (Ioi xc) := hg.mono_set (Ioi_subset_Ioi h0.le)
  rw [hu1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hg.mono_set Ioc_subset_Ioi_self) h1]
  rw [hu2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (h1.mono_set Ioc_subset_Ioi_self) (h1.mono_set (Ioi_subset_Ioi hch)), add_assoc]

lemma setIntegral_Ioc_split3 {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc a d)) :
    ∫ x in Ioc a d, g x =
      (∫ x in Ioc a b, g x) + (∫ x in Ioc b c, g x) + (∫ x in Ioc c d, g x) := by
  have hu1 : Ioc a d = Ioc a b ∪ Ioc b d := (Ioc_union_Ioc_eq_Ioc hab (hbc.trans hcd)).symm
  have hu2 : Ioc b d = Ioc b c ∪ Ioc c d := (Ioc_union_Ioc_eq_Ioc hbc hcd).symm
  have h1 : IntegrableOn g (Ioc b d) := hg.mono_set (Ioc_subset_Ioc_left hab)
  rw [hu1, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hg.mono_set (Ioc_subset_Ioc_right (hbc.trans hcd))) h1]
  rw [hu2, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (h1.mono_set (Ioc_subset_Ioc_right hcd)) (h1.mono_set (Ioc_subset_Ioc_left hbc)), add_assoc]

/-! ### 2. Exact `c_amp`-eliminating integration-by-parts identity -/

set_option maxHeartbeats 1600000 in
lemma amp_ibp_elimination {ν β C_Fa : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β (refA ν β)} (S : FiveModeData ν β (refA ν β) wPin D)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (ha1 : 1 ≤ refA ν β) (hP1 : 1 ≤ refP ν β)
    (hode : ∀ x, PhysODE (refA ν β) (refMu ν β) ν (profF ν β) (profF' ν β) (profW ν β) (profW' ν β) x)
    (hFsm : ContDiff ℝ ∞ (profF ν β)) (hWsm : ContDiff ℝ ∞ (profW ν β))
    (hW'0 : profW' ν β 0 = 0)
    (hphi_sm : ContDiff ℝ ∞ (S.phiU .amp) ∧ ContDiff ℝ ∞ (S.phiV .amp))
    (hQ : QualHypQ S .amp)
    (hE_bd : ∀ x ≥ 0, 0 ≤ profEvalE ν β x ∧ profEvalE ν β x ≤ 6 * refP ν β ^ 2)
    (hf_bd : ∀ x ≥ 0, 0 ≤ profF ν β x ∧ profF ν β x ≤ 2 * refP ν β * (1 + x))
    (hFa_bd : ∀ x ≥ 0, |refFaU ν β x| + |refFaV ν β x| ≤ C_Fa * (1 + x))
    (hC_Fa0 : 0 ≤ C_Fa) :
    let a := refA ν β; let μ := refMu ν β; let lam := S.eig .amp
    let E := profEvalE ν β; let F := fun x => E x * profF ν β x
    let A₁ := ∫ x in Ioi (0 : ℝ), (1 + a * x ^ 2) * gw a x * F x
    let A₂ := ∫ x in Ioi (0 : ℝ), (1 + a / ν * x ^ 2) * gwNu a ν x * F x
    ∫ x in Ioi (0 : ℝ), gw a x * F x = 2 * a * ν * √(π / (2 * a)) ∧
    0 < A₁ ∧ 0 ≤ A₂ ∧
    IntegrableOn (fun x => (1 + a * x ^ 2) * gw a x * F x) (Ioi 0) ∧
    IntegrableOn (fun x => (1 + a / ν * x ^ 2) * gwNu a ν x * F x) (Ioi 0) ∧
    IntegrableOn (fun x => gwNu a ν x * (E x * S.chiU .amp x + F x * S.chiV .amp x)) (Ioi 0) ∧
    IntegrableOn (fun x => gw a x * (E x * S.chiU .amp x + F x * S.chiV .amp x)) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), (gwNu a ν x - (A₂ / A₁) * gw a x) *
        (E x * S.chiU .amp x + F x * S.chiV .amp x) =
      (μ - lam) * (∫ x in Ioi (0 : ℝ), gwNu a ν x * S.phiU .amp x) -
      (A₂ / A₁) * (ν * lam) * (∫ x in Ioi (0 : ℝ), gw a x * S.phiV .amp x) := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have ha0 : 0 < refA ν β := by linarith only [ha1]
  have hP0 : 0 < refP ν β := by linarith only [hP1]
  let a := refA ν β; let P := refP ν β; let μ := refMu ν β; let lam := S.eig .amp
  let f := profF ν β; let f' := profF' ν β; let W := profW ν β; let W' := profW' ν β
  let E := profEvalE ν β; let F := fun x => E x * f x
  let u := S.phiU .amp; let v := S.phiV .amp
  let χu := S.chiU .amp; let χv := S.chiV .amp
  obtain ⟨Cφ, hCφ⟩ := hQ
  have hCφ0 : 0 ≤ Cφ := by
    have h0 := hCφ 0 le_rfl
    have hnn : 0 ≤ |u 0| + |v 0| + |deriv u 0| + |deriv v 0| := by positivity
    linarith only [h0, hnn]
  have hf_c : Continuous f := hFsm.continuous
  have hW_c : Continuous W := hWsm.continuous
  have hE_c : Continuous E := Real.continuous_exp.comp hW_c
  have hF_c : Continuous F := hE_c.mul hf_c
  have hf'_c : Continuous f' := (hFsm.continuous_deriv (by simp)).congr fun x => (hode x).1.deriv
  have hW'_c : Continuous W' := (hWsm.continuous_deriv (by simp)).congr fun x => (hode x).2.2.1.deriv
  have hrefFaU_c : Continuous (refFaU ν β) := (continuous_id.mul hf'_c).neg
  have hrefFaV_c : Continuous (refFaV ν β) := (continuous_id.mul hW'_c).neg.sub continuous_const
  have hu_c : Continuous u := hphi_sm.1.continuous
  have hv_c : Continuous v := hphi_sm.2.continuous
  have hF_bd : ∀ x ≥ 0, 0 ≤ F x ∧ F x ≤ 12 * P ^ 3 * (1 + x) := fun x hx =>
    ⟨mul_nonneg (hE_bd x hx).1 (hf_bd x hx).1,
     (mul_le_mul (hE_bd x hx).2 (hf_bd x hx).2 (hf_bd x hx).1 (by positivity)).trans_eq (by ring)⟩
  have huv_bd : ∀ x ≥ 0, |u x| ≤ Cφ * (1 + x) ∧ |v x| ≤ Cφ * (1 + x) := fun x hx =>
    ⟨by have := hCφ x hx; linarith only [this, abs_nonneg (v x), abs_nonneg (deriv u x), abs_nonneg (deriv v x)],
     by have := hCφ x hx; linarith only [this, abs_nonneg (u x), abs_nonneg (deriv u x), abs_nonneg (deriv v x)]⟩
  have hgwNu_le1 : ∀ x, gwNu a ν x ≤ gw 1 x := fun x =>
    (gwNu_le_gw ha0.le hν0 hν2.le).trans (gw_le_gw1 ha1)
  have hi_gw : IntegrableOn (gw a) (Ioi 0) :=
    integrableOn_of_poly_gw1 (continuous_gw a).aestronglyMeasurable (C := 1) (k := 0) fun x _ => by
      rw [pow_zero, mul_one, one_mul, abs_of_pos (gw_pos a x)]; exact gw_le_gw1 ha1
  have hi_gwF : IntegrableOn (fun x => gw a x * F x) (Ioi 0) :=
    integrableOn_of_poly_gw1 ((continuous_gw a).mul hF_c).aestronglyMeasurable (C := 12 * P ^ 3) (k := 1) fun x hx => by
      rw [pow_one, abs_of_nonneg (mul_nonneg (gw_pos a x).le (hF_bd x hx.le).1), mul_comm]
      exact mul_le_mul (hF_bd x hx.le).2 (gw_le_gw1 ha1) (gw_pos a x).le (by positivity)
  have hi_A1 : IntegrableOn (fun x => (1 + a * x ^ 2) * gw a x * F x) (Ioi 0) :=
    integrableOn_of_poly_gw1 ((((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).mul
        (continuous_gw a)).mul hF_c)).aestronglyMeasurable (C := 12 * a * P ^ 3) (k := 3) fun x hx => by
      have h1ax : 1 + a * x ^ 2 ≤ a * (1 + x) ^ 2 := by nlinarith only [ha1, hx]
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (gw_pos a x).le) (hF_bd x hx.le).1)]
      calc (1 + a * x ^ 2) * gw a x * F x
          = ((1 + a * x ^ 2) * F x) * gw a x := by ring
        _ ≤ (a * (1 + x) ^ 2 * (12 * P ^ 3 * (1 + x))) * gw 1 x :=
            mul_le_mul (mul_le_mul h1ax (hF_bd x hx.le).2 (hF_bd x hx.le).1 (by positivity))
              (gw_le_gw1 ha1) (gw_pos a x).le (by positivity)
        _ = 12 * a * P ^ 3 * (1 + x) ^ 3 * gw 1 x := by ring
  have hi_A2 : IntegrableOn (fun x => (1 + a / ν * x ^ 2) * gwNu a ν x * F x) (Ioi 0) :=
    integrableOn_of_poly_gw1 ((((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).mul
        (continuous_gwNu a ν)).mul hF_c)).aestronglyMeasurable (C := 24 * a * P ^ 3) (k := 3) fun x hx => by
      have han : a / ν ≤ 2 * a := by rw [div_le_iff₀ hν0]; nlinarith only [ha0, hν1]
      have h1ax : 1 + a / ν * x ^ 2 ≤ 2 * a * (1 + x) ^ 2 := by
        have : a / ν * x ^ 2 ≤ 2 * a * x ^ 2 := mul_le_mul_of_nonneg_right han (sq_nonneg x)
        nlinarith only [this, ha1, hx]
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (by unfold gwNu; exact (Real.exp_pos _).le)) (hF_bd x hx.le).1)]
      calc (1 + a / ν * x ^ 2) * gwNu a ν x * F x
          = ((1 + a / ν * x ^ 2) * F x) * gwNu a ν x := by ring
        _ ≤ (2 * a * (1 + x) ^ 2 * (12 * P ^ 3 * (1 + x))) * gw 1 x :=
            mul_le_mul (mul_le_mul h1ax (hF_bd x hx.le).2 (hF_bd x hx.le).1 (by positivity))
              (hgwNu_le1 x) (by unfold gwNu; exact (Real.exp_pos _).le) (by positivity)
        _ = 24 * a * P ^ 3 * (1 + x) ^ 3 * gw 1 x := by ring
  have hi_Fa_b : ∀ {b : ℝ}, 1 ≤ b →
      IntegrableOn (fun x => gw b x * (E x * refFaU ν β x + F x * refFaV ν β x)) (Ioi 0) := fun {b} hb =>
    integrableOn_of_poly_gw1 ((continuous_gw b).mul ((hE_c.mul hrefFaU_c).add (hF_c.mul hrefFaV_c))).aestronglyMeasurable
      (C := 18 * P ^ 3 * C_Fa) (k := 2) fun x hx => by
      have hEF : |E x * refFaU ν β x + F x * refFaV ν β x| ≤ 18 * P ^ 3 * C_Fa * (1 + x) ^ 2 := by
        have h1 : |E x * refFaU ν β x| ≤ 6 * P ^ 2 * (C_Fa * (1 + x)) := by
          rw [abs_mul, abs_of_nonneg (hE_bd x hx.le).1]
          exact mul_le_mul (hE_bd x hx.le).2 (by linarith only [hFa_bd x hx.le, abs_nonneg (refFaV ν β x)])
            (abs_nonneg _) (by positivity)
        have h2 : |F x * refFaV ν β x| ≤ 12 * P ^ 3 * (1 + x) * (C_Fa * (1 + x)) := by
          rw [abs_mul, abs_of_nonneg (hF_bd x hx.le).1]
          exact mul_le_mul (hF_bd x hx.le).2 (by linarith only [hFa_bd x hx.le, abs_nonneg (refFaU ν β x)])
            (abs_nonneg _) (by positivity)
        have h1' : 6 * P ^ 2 * (C_Fa * (1 + x)) ≤ 6 * P ^ 3 * C_Fa * (1 + x) ^ 2 := by
          have hP23 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
          have h1x : 1 + x ≤ (1 + x) ^ 2 := le_self_pow₀ (by linarith only [hx]) (by norm_num)
          have h3 := mul_le_mul hP23 h1x (by linarith only [hx]) (by positivity)
          have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 6 * C_Fa)
          linarith only [h4]
        exact (abs_add_le _ _).trans (by linarith only [h1, h2, h1'])
      rw [abs_mul, abs_of_pos (gw_pos b x), mul_comm]
      exact mul_le_mul hEF (gw_le_gw1 hb) (gw_pos b x).le (by positivity)
  have hi_u : IntegrableOn (fun x => gwNu a ν x * u x) (Ioi 0) :=
    integrableOn_of_poly_gw1 ((continuous_gwNu a ν).mul hu_c).aestronglyMeasurable
      (C := Cφ) (k := 1) fun x hx => by
      rw [pow_one, abs_mul, abs_of_pos (by unfold gwNu; exact Real.exp_pos _), mul_comm]
      exact mul_le_mul (huv_bd x hx.le).1 (hgwNu_le1 x) (by unfold gwNu; exact (Real.exp_pos _).le) (by positivity)
  have hi_v : IntegrableOn (fun x => gw a x * v x) (Ioi 0) :=
    integrableOn_of_poly_gw1 ((continuous_gw a).mul hv_c).aestronglyMeasurable
      (C := Cφ) (k := 1) fun x hx => by
      rw [pow_one, abs_mul, abs_of_pos (gw_pos a x), mul_comm]
      exact mul_le_mul (huv_bd x hx.le).2 (gw_le_gw1 ha1) (gw_pos a x).le (by positivity)
  have hi_EFuv_b : ∀ {b : ℝ}, 1 ≤ b →
      IntegrableOn (fun x => gw b x * (E x * u x + F x * v x)) (Ioi 0) := fun {b} hb =>
    integrableOn_of_poly_gw1 ((continuous_gw b).mul ((hE_c.mul hu_c).add (hF_c.mul hv_c))).aestronglyMeasurable
      (C := 18 * P ^ 3 * Cφ) (k := 2) fun x hx => by
      have hEF : |E x * u x + F x * v x| ≤ 18 * P ^ 3 * Cφ * (1 + x) ^ 2 := by
        have h1 : |E x * u x| ≤ 6 * P ^ 2 * (Cφ * (1 + x)) := by
          rw [abs_mul, abs_of_nonneg (hE_bd x hx.le).1]
          exact mul_le_mul (hE_bd x hx.le).2 (huv_bd x hx.le).1 (abs_nonneg _) (by positivity)
        have h2 : |F x * v x| ≤ 12 * P ^ 3 * (1 + x) * (Cφ * (1 + x)) := by
          rw [abs_mul, abs_of_nonneg (hF_bd x hx.le).1]
          exact mul_le_mul (hF_bd x hx.le).2 (huv_bd x hx.le).2 (abs_nonneg _) (by positivity)
        have h1' : 6 * P ^ 2 * (Cφ * (1 + x)) ≤ 6 * P ^ 3 * Cφ * (1 + x) ^ 2 := by
          have hP23 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
          have h1x : 1 + x ≤ (1 + x) ^ 2 := le_self_pow₀ (by linarith only [hx]) (by norm_num)
          have h3 := mul_le_mul hP23 h1x (by linarith only [hx]) (by positivity)
          have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 6 * Cφ)
          linarith only [h4]
        exact (abs_add_le _ _).trans (by linarith only [h1, h2, h1'])
      rw [abs_mul, abs_of_pos (gw_pos b x), mul_comm]
      exact mul_le_mul hEF (gw_le_gw1 hb) (gw_pos b x).le (by positivity)
  have han1 : 1 ≤ a / ν := by rw [le_div_iff₀ hν0]; linarith only [ha1, hν2]
  -- (i) Steady `W` integral: `∫ gw a * F = 2 a ν √(π / (2 a))`
  have hEF_steady : ∫ x in Ioi (0 : ℝ), gw a x * F x = 2 * a * ν * √(π / (2 * a)) := by
    have h0 := integral_Ioi_eq_zero_of_hasDerivAt_zero (F := fun x => gw a x * W' x)
      (f := fun x => 2 * a * gw a x - (1 / ν) * (gw a x * F x))
      ((continuous_gw a).mul hW'_c).continuousOn (by simp [W', hW'0])
      (fun x _ => by
        have h := (hasDerivAt_gw a x).mul (hode x).2.2.2
        refine h.congr_deriv ?_; dsimp only [F, E, profEvalE, W, W', f]; ring)
      (tendsto_poly_mul_gw_zero ha0 1 (C := C_Fa + 2) fun x hx => by
        have hW'x : |W' x| ≤ (C_Fa + 2) * (1 + x) := by
          have h1 : |-(x * W' x) - 2| ≤ C_Fa * (1 + x) := by
            have := hFa_bd x (by linarith only [hx])
            unfold refFaV at this; linarith only [this, abs_nonneg (refFaU ν β x)]
          have h2 : |x * W' x| ≤ C_Fa * (1 + x) + 2 := by
            have h3 := abs_add_le (-(x * W' x) - 2) 2
            simp only [sub_add_cancel, abs_neg] at h3
            linarith only [h1, h3, show |(2 : ℝ)| = 2 by norm_num]
          rw [abs_mul, abs_of_pos (by linarith only [hx] : 0 < x)] at h2
          have h3 : |W' x| ≤ x * |W' x| := le_mul_of_one_le_left (abs_nonneg _) hx
          linarith only [h2, h3, hx]
        rw [abs_mul, abs_of_pos (gw_pos a x), mul_comm, pow_one]
        exact mul_le_mul_of_nonneg_right hW'x (gw_pos a x).le)
      ((hi_gw.const_mul (2 * a)).sub (hi_gwF.const_mul (1 / ν)))
    rw [integral_sub (hi_gw.const_mul (2 * a)) (hi_gwF.const_mul (1 / ν)),
      integral_const_mul, integral_const_mul, integral_gw_Ioi ha0] at h0
    have h1 : (1 / ν) * (∫ x in Ioi (0 : ℝ), gw a x * F x) = 2 * a * √(π / (2 * a)) := by linarith only [h0]
    have h2 := congrArg (fun t => ν * t) h1
    rw [← mul_assoc, mul_one_div_cancel hν0.ne', one_mul] at h2
    linarith only [h2]
  let A₁ := ∫ x in Ioi (0 : ℝ), (1 + a * x ^ 2) * gw a x * F x
  let A₂ := ∫ x in Ioi (0 : ℝ), (1 + a / ν * x ^ 2) * gwNu a ν x * F x
  have hA₁_pos : 0 < A₁ := by
    have hge : ∫ x in Ioi (0 : ℝ), gw a x * F x ≤ A₁ := by
      refine setIntegral_mono_on hi_gwF hi_A1 measurableSet_Ioi fun x hx => ?_
      have h1 : 1 ≤ 1 + a * x ^ 2 := by nlinarith only [ha0, sq_nonneg x]
      have hnn : 0 ≤ gw a x * F x := mul_nonneg (gw_pos a x).le (hF_bd x hx.le).1
      calc gw a x * F x = 1 * (gw a x * F x) := (one_mul _).symm
        _ ≤ (1 + a * x ^ 2) * (gw a x * F x) := mul_le_mul_of_nonneg_right h1 hnn
        _ = (1 + a * x ^ 2) * gw a x * F x := by ring
    have hpos : 0 < 2 * a * ν * √(π / (2 * a)) := by positivity
    linarith only [hge, hEF_steady, hpos]
  have hA₂_nn : 0 ≤ A₂ := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (mul_nonneg (by positivity) (by unfold gwNu; exact (Real.exp_pos _).le)) (hF_bd x hx.le).1
  -- (ii) `F_a` identity for any `b ≥ 1`
  have hFa_id : ∀ {b : ℝ}, 1 ≤ b →
      IntegrableOn (fun x => (1 + b * x ^ 2) * gw b x * F x) (Ioi 0) →
      ∫ x in Ioi (0 : ℝ), gw b x * (E x * refFaU ν β x + F x * refFaV ν β x) =
        -(∫ x in Ioi (0 : ℝ), (1 + b * x ^ 2) * gw b x * F x) := fun {b} hb hi_B => by
    have hb0 : 0 < b := by linarith only [hb]
    have h0 := integral_Ioi_eq_zero_of_hasDerivAt_zero (F := fun x => x * gw b x * F x)
      (f := fun x => -(gw b x * (E x * refFaU ν β x + F x * refFaV ν β x) + (1 + b * x ^ 2) * gw b x * F x))
      (((continuous_id.mul (continuous_gw b)).mul hF_c)).continuousOn (by simp)
      (fun x _ => by
        have hE_d : HasDerivAt E (E x * W' x) x := (hode x).2.2.1.exp
        have hF_d : HasDerivAt F (E x * W' x * f x + E x * f' x) x := hE_d.mul (hode x).1
        have h := ((hasDerivAt_id x).mul (hasDerivAt_gw b x)).mul hF_d
        refine h.congr_deriv ?_
        simp only [Pi.mul_apply, id_eq]
        dsimp only [F, E, f, f', W', refFaU, refFaV]; ring)
      (tendsto_poly_mul_gw_zero hb0 2 (C := 12 * P ^ 3) fun x hx => by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith only [hx]) (gw_pos b x).le) (hF_bd x (by linarith only [hx])).1)]
        have hx1 : x ≤ 1 + x := by linarith only [hx]
        calc x * gw b x * F x = (x * F x) * gw b x := by ring
          _ ≤ ((1 + x) * (12 * P ^ 3 * (1 + x))) * gw b x :=
              mul_le_mul_of_nonneg_right (mul_le_mul hx1 (hF_bd x (by linarith only [hx])).2
                (hF_bd x (by linarith only [hx])).1 (by linarith only [hx])) (gw_pos b x).le
          _ = 12 * P ^ 3 * (1 + x) ^ 2 * gw b x := by ring)
      ((hi_Fa_b hb).add hi_B).neg
    rw [integral_neg, neg_eq_zero, integral_add (hi_Fa_b hb) hi_B] at h0
    linarith only [h0]
  have hFa_1 : ∫ x in Ioi (0 : ℝ), gw a x * (E x * refFaU ν β x + F x * refFaV ν β x) = -A₁ :=
    hFa_id ha1 hi_A1
  have hFa_nu : ∫ x in Ioi (0 : ℝ), gwNu a ν x * (E x * refFaU ν β x + F x * refFaV ν β x) = -A₂ := by
    have h := hFa_id han1 (hi_A2.congr_fun (fun x _ => by dsimp only; rw [gwNu_eq_gw]) measurableSet_Ioi)
    have hL : (∫ x in Ioi (0 : ℝ), gwNu a ν x * (E x * refFaU ν β x + F x * refFaV ν β x)) =
        ∫ x in Ioi (0 : ℝ), gw (a / ν) x * (E x * refFaU ν β x + F x * refFaV ν β x) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [gwNu_eq_gw]
    have hR : A₂ = ∫ x in Ioi (0 : ℝ), (1 + a / ν * x ^ 2) * gw (a / ν) x * F x :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [gwNu_eq_gw]
    rw [hL, h, ← hR]
  -- (iii)-(iv) Classical eigenmode equations for `φ_amp`
  have hU0 : (lam : ℂ) • (S.phi .amp : H2Space a) -
      coupledOp D.ha hν1 hν2.le D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0) (S.phi .amp) = 0 := by
    have h := S.hphi_eig .amp
    change coupledOp D.ha hν1 hν2.le D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0) (S.phi .amp) = _ at h
    rw [h, sub_self]
  have hEc_prof : Continuous D.prof.E := by
    rw [D.hE_eq]
    exact (hE_c.comp (continuous_id.max continuous_const)).congr fun x => by
      dsimp only [Function.comp_apply, id_eq]; unfold E profEvalE profW profE
      rw [abs_of_nonneg (le_max_right x 0)]
  have hFc_prof : Continuous D.prof.F := by
    rw [D.hF_eq]
    exact (hF_c.comp (continuous_id.max continuous_const)).congr fun x => by
      dsimp only [Function.comp_apply, id_eq, F, E, f, profEvalE, profW, profF, profE]
      rw [abs_of_nonneg (le_max_right x 0)]
  obtain ⟨hd_u, hd_v, hd_u', hd_v'⟩ :=
    BurnRows.coupled_res_classical D.prof D.ha hν1 hν2 hν0 hEc_prof hFc_prof (S.phi .amp) hU0
      (gu := fun _ => 0) (gv := fun _ => 0) continuousOn_const continuousOn_const
      (Lp.coeFn_zero _ _ _) (Lp.coeFn_zero _ _ _)
  let u' : ℝ → ℝ := fun x => (ouRepD D.ha (S.phi .amp : H2Space a).1 x).re
  let v' : ℝ → ℝ := fun x => (ouRepD D.ha (S.phi .amp : H2Space a).2 x).re
  have hu'_c : ContinuousOn u' (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_domain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi .amp).2).1⟩).1
  have hv'_c : ContinuousOn v' (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_domain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi .amp).2).2⟩).1
  have hu'0 : u' 0 = 0 := by
    dsimp only [u']; rw [(ouRep_domain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi .amp).2).1⟩).2.1, Complex.zero_re]
  have hv'0 : v' 0 = 0 := by
    dsimp only [v']; rw [(ouRep_domain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi .amp).2).2⟩).2.1, Complex.zero_re]
  have hprofE_eq : ∀ x ≥ 0, D.prof.E x = E x := fun x hx => by
    rw [D.hE_eq]; unfold E profEvalE profW profE; rw [abs_of_nonneg hx, max_eq_left hx]
  have hprofF_eq : ∀ x ≥ 0, D.prof.F x = F x := fun x hx => by
    rw [D.hF_eq]; dsimp only [F, E, f, profEvalE, profW, profF, profE]; rw [abs_of_nonneg hx, max_eq_left hx]
  have hu'_eq_deriv : ∀ x > 0, u' x = deriv u x := fun x hx => by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hd_u x hx)
    have hev : (fun t => (ouRep D.ha (S.phi .amp : H2Space a).1 t).re) =ᶠ[𝓝 x] u := by
      filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Ioi (0 : ℝ) from hx)] with t ht
      rw [(ouRep_phi S .amp (mem_Ioi.mp ht).le).1, Complex.ofReal_re]
    exact (hre.congr_of_eventuallyEq hev.symm).deriv.symm
  have hv'_eq_deriv : ∀ x > 0, v' x = deriv v x := fun x hx => by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hd_v x hx)
    have hev : (fun t => (ouRep D.ha (S.phi .amp : H2Space a).2 t).re) =ᶠ[𝓝 x] v := by
      filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Ioi (0 : ℝ) from hx)] with t ht
      rw [(ouRep_phi S .amp (mem_Ioi.mp ht).le).2, Complex.ofReal_re]
    exact (hre.congr_of_eventuallyEq hev.symm).deriv.symm
  have hu_ibp : ∫ x in Ioi (0 : ℝ), gwNu a ν x * (E x * u x + F x * v x) =
      (μ - lam) * ∫ x in Ioi (0 : ℝ), gwNu a ν x * u x := by
    have hi_ef : IntegrableOn (fun x => gwNu a ν x * (E x * u x + F x * v x)) (Ioi 0) :=
      (hi_EFuv_b han1).congr_fun (fun x _ => by dsimp only; rw [gwNu_eq_gw]) measurableSet_Ioi
    have h0 := integral_Ioi_eq_zero_of_hasDerivAt_zero (F := fun x => gwNu a ν x * u' x)
      (f := fun x => ν⁻¹ * (gwNu a ν x * (E x * u x + F x * v x) + (lam - μ) * (gwNu a ν x * u x)))
      ((continuous_gwNu a ν).continuousOn.mul hu'_c) (by simp [hu'0])
      (fun x hx => by
        have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hd_u' x hx)
        have hgw_d : HasDerivAt (gwNu a ν) (-(a / ν * x) * gwNu a ν x) x := by
          have h := hasDerivAt_gw (a / ν) x
          exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => gwNu_eq_gw a ν t) |>.congr_deriv (by rw [gwNu_eq_gw])
        have h := hgw_d.mul hre
        refine h.congr_deriv ?_
        dsimp only [Function.comp_apply, Complex.reCLM_apply]
        rw [(ouRep_phi S .amp hx.le).1, (ouRep_phi S .amp hx.le).2, hprofE_eq x hx.le, hprofF_eq x hx.le, D.hμ_eq]
        simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal, zero_mul, mul_zero, sub_zero,
          neg_zero, zero_div]
        dsimp only [u', u, v, E, F, a, μ, lam]
        field_simp [hν0.ne']; ring)
      (tendsto_poly_mul_gw_zero (div_pos ha0 hν0) 1 (C := Cφ) fun x hx => by
        rw [gwNu_eq_gw, abs_mul, abs_of_pos (gw_pos _ x), hu'_eq_deriv x (by linarith only [hx]), mul_comm, pow_one]
        have hbd := hCφ x (by linarith only [hx])
        have hdu : |deriv u x| ≤ Cφ * (1 + x) := by
          linarith only [hbd, abs_nonneg (u x), abs_nonneg (v x), abs_nonneg (deriv v x)]
        exact mul_le_mul_of_nonneg_right hdu (gw_pos _ x).le)
      ((hi_ef.add (hi_u.const_mul (lam - μ))).const_mul ν⁻¹)
    rw [integral_const_mul, integral_add hi_ef (hi_u.const_mul (lam - μ)), integral_const_mul] at h0
    have h1 : (∫ x in Ioi (0 : ℝ), gwNu a ν x * (E x * u x + F x * v x)) +
        (lam - μ) * (∫ x in Ioi (0 : ℝ), gwNu a ν x * u x) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hν0.ne')
    linarith only [h1]
  have hv_ibp : ∫ x in Ioi (0 : ℝ), gw a x * (E x * u x + F x * v x) =
      ν * lam * ∫ x in Ioi (0 : ℝ), gw a x * v x := by
    have hi_ef := hi_EFuv_b ha1
    have h0 := integral_Ioi_eq_zero_of_hasDerivAt_zero (F := fun x => gw a x * v' x)
      (f := fun x => lam * (gw a x * v x) - ν⁻¹ * (gw a x * (E x * u x + F x * v x)))
      ((continuous_gw a).continuousOn.mul hv'_c) (by simp [hv'0])
      (fun x hx => by
        have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hd_v' x hx)
        have h := (hasDerivAt_gw a x).mul hre
        refine h.congr_deriv ?_
        dsimp only [Function.comp_apply, Complex.reCLM_apply]
        rw [(ouRep_phi S .amp hx.le).1, (ouRep_phi S .amp hx.le).2, hprofE_eq x hx.le, hprofF_eq x hx.le]
        simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, mul_zero, sub_zero]
        dsimp only [v', u, v, E, F, a, lam]
        field_simp [hν0.ne']; ring)
      (tendsto_poly_mul_gw_zero ha0 1 (C := Cφ) fun x hx => by
        rw [abs_mul, abs_of_pos (gw_pos a x), hv'_eq_deriv x (by linarith only [hx]), mul_comm, pow_one]
        have hbd := hCφ x (by linarith only [hx])
        have hdv : |deriv v x| ≤ Cφ * (1 + x) := by
          linarith only [hbd, abs_nonneg (u x), abs_nonneg (v x), abs_nonneg (deriv u x)]
        exact mul_le_mul_of_nonneg_right hdv (gw_pos a x).le)
      ((hi_v.const_mul lam).sub (hi_ef.const_mul ν⁻¹))
    rw [integral_sub (hi_v.const_mul lam) (hi_ef.const_mul ν⁻¹),
      integral_const_mul, integral_const_mul] at h0
    have h1 : ν⁻¹ * (∫ x in Ioi (0 : ℝ), gw a x * (E x * u x + F x * v x)) =
        lam * (∫ x in Ioi (0 : ℝ), gw a x * v x) := by linarith only [h0]
    have h2 := congrArg (fun t => ν * t) h1
    rw [← mul_assoc, mul_inv_cancel₀ hν0.ne', one_mul] at h2
    linarith only [h2]
  -- Combine into `χ = φ - c F_a` and cancel `c`
  let c := S.pinCoeff .amp
  have hchi_eq : ∀ x, E x * χu x + F x * χv x =
      (E x * u x + F x * v x) - c * (E x * refFaU ν β x + F x * refFaV ν β x) := fun x => by
    dsimp only [χu, χv, u, v, c, FiveModeData.chiU, FiveModeData.chiV]; ring
  have hi_chi_nu : IntegrableOn (fun x => gwNu a ν x * (E x * χu x + F x * χv x)) (Ioi 0) := by
    have h1 : IntegrableOn (fun x => gwNu a ν x * (E x * u x + F x * v x)) (Ioi 0) :=
      (hi_EFuv_b han1).congr_fun (fun x _ => by dsimp only; rw [gwNu_eq_gw]) measurableSet_Ioi
    have h2 : IntegrableOn (fun x => gwNu a ν x * (E x * refFaU ν β x + F x * refFaV ν β x)) (Ioi 0) :=
      (hi_Fa_b han1).congr_fun (fun x _ => by dsimp only; rw [gwNu_eq_gw]) measurableSet_Ioi
    refine (h1.sub (h2.const_mul c)).congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]; rw [hchi_eq x]; ring
  have hi_chi_1 : IntegrableOn (fun x => gw a x * (E x * χu x + F x * χv x)) (Ioi 0) := by
    have h1 := hi_EFuv_b ha1
    have h2 := hi_Fa_b ha1
    refine (h1.sub (h2.const_mul c)).congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]; rw [hchi_eq x]; ring
  have hI_nu : ∫ x in Ioi (0 : ℝ), gwNu a ν x * (E x * χu x + F x * χv x) =
      (μ - lam) * (∫ x in Ioi (0 : ℝ), gwNu a ν x * u x) + c * A₂ := by
    have h1 : IntegrableOn (fun x => gwNu a ν x * (E x * u x + F x * v x)) (Ioi 0) :=
      (hi_EFuv_b han1).congr_fun (fun x _ => by dsimp only; rw [gwNu_eq_gw]) measurableSet_Ioi
    have h2 : IntegrableOn (fun x => gwNu a ν x * (E x * refFaU ν β x + F x * refFaV ν β x)) (Ioi 0) :=
      (hi_Fa_b han1).congr_fun (fun x _ => by dsimp only; rw [gwNu_eq_gw]) measurableSet_Ioi
    have heq : ∫ x in Ioi (0 : ℝ), gwNu a ν x * (E x * χu x + F x * χv x) =
        ∫ x in Ioi (0 : ℝ), (gwNu a ν x * (E x * u x + F x * v x) -
          c * (gwNu a ν x * (E x * refFaU ν β x + F x * refFaV ν β x))) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [hchi_eq x]; ring
    rw [heq, integral_sub h1 (h2.const_mul c), integral_const_mul, hu_ibp, hFa_nu]; ring
  have hI_1 : ∫ x in Ioi (0 : ℝ), gw a x * (E x * χu x + F x * χv x) =
      ν * lam * (∫ x in Ioi (0 : ℝ), gw a x * v x) + c * A₁ := by
    have h1 := hi_EFuv_b ha1
    have h2 := hi_Fa_b ha1
    have heq : ∫ x in Ioi (0 : ℝ), gw a x * (E x * χu x + F x * χv x) =
        ∫ x in Ioi (0 : ℝ), (gw a x * (E x * u x + F x * v x) -
          c * (gw a x * (E x * refFaU ν β x + F x * refFaV ν β x))) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [hchi_eq x]; ring
    rw [heq, integral_sub h1 (h2.const_mul c), integral_const_mul, hv_ibp, hFa_1]; ring
  have hcomb : ∫ x in Ioi (0 : ℝ), (gwNu a ν x - (A₂ / A₁) * gw a x) * (E x * χu x + F x * χv x) =
      (μ - lam) * (∫ x in Ioi (0 : ℝ), gwNu a ν x * u x) -
      (A₂ / A₁) * (ν * lam) * (∫ x in Ioi (0 : ℝ), gw a x * v x) := by
    have heq : ∫ x in Ioi (0 : ℝ), (gwNu a ν x - (A₂ / A₁) * gw a x) * (E x * χu x + F x * χv x) =
        ∫ x in Ioi (0 : ℝ), (gwNu a ν x * (E x * χu x + F x * χv x) -
          (A₂ / A₁) * (gw a x * (E x * χu x + F x * χv x))) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    rw [heq, integral_sub hi_chi_nu (hi_chi_1.const_mul (A₂ / A₁)), integral_const_mul, hI_nu, hI_1]
    have hcancel : (A₂ / A₁) * (c * A₁) = c * A₂ := by field_simp [hA₁_pos.ne']
    linarith only [hcancel]
  exact ⟨hEF_steady, hA₁_pos, hA₂_nn, hi_A1, hi_A2, hi_chi_nu, hi_chi_1, hcomb⟩

/-! ### 3. Modular real-analysis estimates: ratio, RHS lower bound, LHS upper bound -/

lemma amp_ratio_bound {a P ν xc xh : ℝ} {E f : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha1 : 1 ≤ a) (hP1 : 1 ≤ P)
    (hxc_ge_half : 1 / 2 ≤ xc) (hxc_le_1 : xc ≤ 1) (h1_le_xh : 1 ≤ xh)
    (hgw_mid : ∀ x ∈ Icc xc xh, gwNu a ν x / gw a x ≤ 2 * (gwNu a ν 1 / gw a 1))
    (hE_bd : ∀ x ≥ 0, 0 ≤ E x ∧ E x ≤ 6 * P ^ 2) (hf_nn : ∀ x ≥ 0, 0 ≤ f x)
    (hF_cold : ∀ x ∈ Ioc 0 xc, (1 + a / ν * x ^ 2) * gwNu a ν x * (E x * f x) ≤ (1 / 2) * (gwNu a ν 1 / gw a 1))
    (hF_hot : ∀ x ∈ Ioi xh, f x ≤ P ^ (-(10 : ℝ)) * (1 + x))
    (hhot_small : 24 * a * P ^ (-(8 : ℝ)) * (∫ x in Ioi (0 : ℝ), (1 + x) ^ 3 * gw 1 x) ≤ 1 / 2)
    (hA1_ge1 : 1 ≤ ∫ x in Ioi (0 : ℝ), (1 + a * x ^ 2) * gw a x * (E x * f x))
    (hi_A1 : IntegrableOn (fun x => (1 + a * x ^ 2) * gw a x * (E x * f x)) (Ioi 0))
    (hi_A2 : IntegrableOn (fun x => (1 + a / ν * x ^ 2) * gwNu a ν x * (E x * f x)) (Ioi 0)) :
    (∫ x in Ioi (0 : ℝ), (1 + a / ν * x ^ 2) * gwNu a ν x * (E x * f x)) /
      (∫ x in Ioi (0 : ℝ), (1 + a * x ^ 2) * gw a x * (E x * f x)) ≤ 5 * (gwNu a ν 1 / gw a 1) := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have ha0 : 0 < a := by linarith only [ha1]
  have hP0 : 0 < P := by linarith only [hP1]
  set A₁ := ∫ x in Ioi (0 : ℝ), (1 + a * x ^ 2) * gw a x * (E x * f x)
  have hA1_pos : 0 < A₁ := by linarith only [hA1_ge1]
  have hgw_nn : 0 ≤ gwNu a ν 1 := by unfold gwNu; exact (Real.exp_pos _).le
  have hgw1_pos : 0 < gw a 1 := gw_pos a 1
  rw [div_le_iff₀ hA1_pos]
  have hsplit := setIntegral_Ioi_split3 (by linarith only [hxc_ge_half]) (hxc_le_1.trans h1_le_xh) hi_A2
  have hcold : ∫ x in Ioc 0 xc, (1 + a / ν * x ^ 2) * gwNu a ν x * (E x * f x) ≤
      (1 / 2) * (gwNu a ν 1 / gw a 1) * A₁ := by
    have hint := setIntegral_mono_on (hi_A2.mono_set Ioc_subset_Ioi_self)
      (integrableOn_const isCompact_Icc.measure_lt_top.ne |>.mono_set Ioc_subset_Icc_self) measurableSet_Ioc hF_cold
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith only [hxc_ge_half]), sub_zero] at hint
    have hlen : xc * ((1 / 2) * (gwNu a ν 1 / gw a 1)) ≤ (1 / 2) * (gwNu a ν 1 / gw a 1) :=
      mul_le_of_le_one_left (by positivity) hxc_le_1
    exact (hint.trans hlen).trans (le_mul_of_one_le_right (by positivity) hA1_ge1)
  have hmid : ∫ x in Ioc xc xh, (1 + a / ν * x ^ 2) * gwNu a ν x * (E x * f x) ≤
      4 * (gwNu a ν 1 / gw a 1) * A₁ := by
    have hpt : ∀ x ∈ Ioc xc xh, (1 + a / ν * x ^ 2) * gwNu a ν x * (E x * f x) ≤
        (4 * (gwNu a ν 1 / gw a 1)) * ((1 + a * x ^ 2) * gw a x * (E x * f x)) := fun x hx => by
      have hF0 : 0 ≤ E x * f x := mul_nonneg (hE_bd x (by linarith only [hx.1, hxc_ge_half])).1
        (hf_nn x (by linarith only [hx.1, hxc_ge_half]))
      have h1 : 1 + a / ν * x ^ 2 ≤ 2 * (1 + a * x ^ 2) := by
        have han : a / ν ≤ 2 * a := by rw [div_le_iff₀ hν0]; nlinarith only [ha0, hν1]
        have := mul_le_mul_of_nonneg_right han (sq_nonneg x); linarith only [this]
      have h2 : gwNu a ν x ≤ 2 * (gwNu a ν 1 / gw a 1) * gw a x :=
        (div_le_iff₀ (gw_pos a x)).mp (hgw_mid x ⟨hx.1.le, hx.2⟩)
      calc (1 + a / ν * x ^ 2) * gwNu a ν x * (E x * f x)
          ≤ (2 * (1 + a * x ^ 2)) * (2 * (gwNu a ν 1 / gw a 1) * gw a x) * (E x * f x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by unfold gwNu; exact (Real.exp_pos _).le) (by positivity)) hF0
        _ = (4 * (gwNu a ν 1 / gw a 1)) * ((1 + a * x ^ 2) * gw a x * (E x * f x)) := by ring
    have h1 := setIntegral_mono_on (hi_A2.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by linarith only [hxc_ge_half]))))
      ((hi_A1.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by linarith only [hxc_ge_half])))).const_mul (4 * (gwNu a ν 1 / gw a 1)))
      measurableSet_Ioc hpt
    rw [integral_const_mul] at h1
    have h2 : ∫ x in Ioc xc xh, (1 + a * x ^ 2) * gw a x * (E x * f x) ≤ A₁ := by
      refine setIntegral_mono_set hi_A1 ?_
        (Eventually.of_forall (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by linarith only [hxc_ge_half]))))
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
      exact mul_nonneg (mul_nonneg (by positivity) (gw_pos a x).le) (mul_nonneg (hE_bd x hx.le).1 (hf_nn x hx.le))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hhot : ∫ x in Ioi xh, (1 + a / ν * x ^ 2) * gwNu a ν x * (E x * f x) ≤
      (1 / 2) * (gwNu a ν 1 / gw a 1) * A₁ := by
    have he12 : Real.exp (1 / 2) ≤ 2 := by
      have h1 := Real.exp_one_lt_d9
      have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      by_contra hgt; push Not at hgt
      have h3 : (2 : ℝ) ^ 2 < Real.exp (1 / 2) ^ 2 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      norm_num at h3; linarith only [h1, h2, h3]
    have hpt : ∀ x ∈ Ioi xh, (1 + a / ν * x ^ 2) * gwNu a ν x * (E x * f x) ≤
        (24 * a * P ^ (-(8 : ℝ)) * gwNu a ν 1) * ((1 + x) ^ 3 * gw 1 x) := fun x hx => by
      have hx1 : 1 ≤ x := h1_le_xh.trans hx.le
      have hx0 : 0 ≤ x := by linarith only [hx1]
      have hgw_hot : gwNu a ν x ≤ 2 * gwNu a ν 1 * gw 1 x := by
        have heq : gwNu a ν x / gwNu a ν 1 = Real.exp (-(a / ν * (x ^ 2 - 1) / 2)) := by
          unfold gwNu; rw [← Real.exp_sub]; congr 1; ring
        have hpos : 0 < gwNu a ν 1 := by unfold gwNu; exact Real.exp_pos _
        rw [show 2 * gwNu a ν 1 * gw 1 x = (2 * gw 1 x) * gwNu a ν 1 by ring, ← div_le_iff₀ hpos, heq]
        have han1 : 1 ≤ a / ν := by rw [le_div_iff₀ hν0]; linarith only [ha1, hν2]
        have h1 : -(a / ν * (x ^ 2 - 1) / 2) ≤ -(1 * (x ^ 2 - 1) / 2) := by
          nlinarith only [han1, show 0 ≤ x ^ 2 - 1 by nlinarith only [hx1]]
        calc Real.exp (-(a / ν * (x ^ 2 - 1) / 2)) ≤ Real.exp (-(1 * (x ^ 2 - 1) / 2)) := Real.exp_le_exp.mpr h1
          _ = Real.exp (1 / 2) * gw 1 x := by unfold gw; rw [← Real.exp_add]; congr 1; ring
          _ ≤ 2 * gw 1 x := mul_le_mul_of_nonneg_right he12 (gw_pos 1 x).le
      have h1ax : 1 + a / ν * x ^ 2 ≤ 2 * a * (1 + x) ^ 2 := by
        have han : a / ν ≤ 2 * a := by rw [div_le_iff₀ hν0]; nlinarith only [ha0, hν1]
        have := mul_le_mul_of_nonneg_right han (sq_nonneg x); nlinarith only [this, ha1, hx1]
      have hF_hot : E x * f x ≤ 6 * P ^ (-(8 : ℝ)) * (1 + x) := by
        have hPmul : P ^ 2 * P ^ (-(10 : ℝ)) = P ^ (-(8 : ℝ)) := by
          rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0]; norm_num
        calc E x * f x ≤ (6 * P ^ 2) * (P ^ (-(10 : ℝ)) * (1 + x)) :=
              mul_le_mul (hE_bd x hx0).2 (hF_hot x hx) (hf_nn x hx0) (by positivity)
          _ = 6 * (P ^ 2 * P ^ (-(10 : ℝ))) * (1 + x) := by ring
          _ = 6 * P ^ (-(8 : ℝ)) * (1 + x) := by rw [hPmul]
      have hgw1_pos_x : 0 < gw 1 x := gw_pos 1 x
      calc (1 + a / ν * x ^ 2) * gwNu a ν x * (E x * f x)
          ≤ (2 * a * (1 + x) ^ 2) * (2 * gwNu a ν 1 * gw 1 x) * (6 * P ^ (-(8 : ℝ)) * (1 + x)) :=
            mul_le_mul (mul_le_mul h1ax hgw_hot (by unfold gwNu; exact (Real.exp_pos _).le) (by positivity))
              hF_hot (mul_nonneg (hE_bd x hx0).1 (hf_nn x hx0)) (by positivity)
        _ = (24 * a * P ^ (-(8 : ℝ)) * gwNu a ν 1) * ((1 + x) ^ 3 * gw 1 x) := by ring
    have h1 := setIntegral_mono_on (hi_A2.mono_set (Ioi_subset_Ioi (by linarith only [h1_le_xh])))
      (((integrableOn_one_add_pow_gw1 3).mono_set (Ioi_subset_Ioi (by linarith only [h1_le_xh]))).const_mul
        (24 * a * P ^ (-(8 : ℝ)) * gwNu a ν 1))
      measurableSet_Ioi hpt
    rw [integral_const_mul] at h1
    have hM3_le : ∫ x in Ioi xh, (1 + x) ^ 3 * gw 1 x ≤ ∫ x in Ioi (0 : ℝ), (1 + x) ^ 3 * gw 1 x := by
      refine setIntegral_mono_set (integrableOn_one_add_pow_gw1 3) ?_
        (Eventually.of_forall (Ioi_subset_Ioi (by linarith only [h1_le_xh])))
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
      exact mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 3) (gw_pos 1 x).le
    have hgw1_le1 : gw a 1 ≤ 1 := by
      unfold gw; exact Real.exp_le_one_iff.mpr (by linarith only [ha0])
    have hgw_div : gwNu a ν 1 ≤ gwNu a ν 1 / gw a 1 := by
      rw [le_div_iff₀ (gw_pos a 1)]; exact mul_le_of_le_one_right hgw_nn hgw1_le1
    calc ∫ x in Ioi xh, (1 + a / ν * x ^ 2) * gwNu a ν x * (E x * f x)
        ≤ (24 * a * P ^ (-(8 : ℝ)) * gwNu a ν 1) * (∫ x in Ioi (0 : ℝ), (1 + x) ^ 3 * gw 1 x) :=
          h1.trans (mul_le_mul_of_nonneg_left hM3_le (by positivity))
      _ = (24 * a * P ^ (-(8 : ℝ)) * (∫ x in Ioi (0 : ℝ), (1 + x) ^ 3 * gw 1 x)) * gwNu a ν 1 := by ring
      _ ≤ (1 / 2) * (gwNu a ν 1 / gw a 1) := mul_le_mul hhot_small hgw_div hgw_nn (by norm_num)
      _ ≤ (1 / 2) * (gwNu a ν 1 / gw a 1) * A₁ := le_mul_of_one_le_right (by positivity) hA1_ge1
  linarith only [hsplit, hcold, hmid, hhot]

set_option maxHeartbeats 1200000 in
lemma amp_rhs_lower_bound {a P μ β ν lam r KN : ℝ} {u v f : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha50 : 50000 ≤ a) (hP0 : 0 < P) (hμ0 : 0 < μ) (hβ1 : 1 ≤ β)
    (hlam_pos : 0 < lam) (hrat_lam : |lam / μ - ν⁻¹| ≤ (ν⁻¹ - 1) / 4)
    (hmu_lo : (1 / 2) * a * √(2 * a / (π * ν)) * gwNu a ν 1 ≤ μ)
    (hmu_hi : μ ≤ 12 * a * √a * Real.exp (-(a / (2 * ν))))
    (hr_nn : 0 ≤ r) (hRatio : r ≤ 5 * (gwNu a ν 1 / gw a 1))
    (hu_c : Continuous u) (hv_c : Continuous v) (hf_c : Continuous f)
    (hf_bd : ∀ x ≥ 0, 0 ≤ f x ∧ f x ≤ 2 * P * (1 + x))
    (huv_bd : ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ x ≥ 0, |u x| ≤ Cφ * (1 + x) ∧ |v x| ≤ Cφ * (1 + x))
    (hxnorm_u : xNorm a (fun x => u x - f x / (β * ν)) + xNorm a (fun x => f x / (β * ν) - 1) ≤ (1 / 4) * (1 / a))
    (hKN0 : 0 ≤ KN) (hv_norm : xNorm a v ≤ KN * (a + 1) ^ 2)
    (hKN_small : 1920 * KN * (a ^ 4 * Real.exp (-((1 / (2 * ν) - 1 / 2) * a))) ≤ (ν⁻¹ - 1) / 16 * a) :
    (ν⁻¹ - 1) / 16 * a * gwNu a ν 1 ≤
      |(μ - lam) * (∫ x in Ioi (0 : ℝ), gwNu a ν x * u x) -
        r * (ν * lam) * (∫ x in Ioi (0 : ℝ), gw a x * v x)| := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have ha0 : 0 < a := by linarith only [ha50]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hν_inv_gt1 : 1 < ν⁻¹ := one_lt_inv_iff₀.mpr ⟨hν0, hν2⟩
  have hν_inv_le2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν1]
  have hgw_nn : 0 ≤ gwNu a ν 1 := by unfold gwNu; exact (Real.exp_pos _).le
  have hgw1_pos : 0 < gw a 1 := gw_pos a 1
  obtain ⟨Cφ, hCφ0, hCφ⟩ := huv_bd
  have hlam_sub : (ν⁻¹ - 1) / 2 * μ ≤ lam - μ := by
    have h1 := (abs_le.mp hrat_lam).1
    have h2 := mul_le_mul_of_nonneg_right h1 hμ0.le
    rw [sub_mul, div_mul_cancel₀ _ hμ0.ne'] at h2
    nlinarith only [h2, hν_inv_gt1, hμ0]
  have hlam_hi : lam ≤ 4 * μ := by
    have h1 := (abs_le.mp hrat_lam).2
    have h2 := mul_le_mul_of_nonneg_right h1 hμ0.le
    rw [sub_mul, div_mul_cancel₀ _ hμ0.ne'] at h2
    nlinarith only [h2, hν_inv_le2, hμ0]
  have hsq_gw : √(√(π / (2 * a))) ≤ 2 := by
    have h1 : π / (2 * a) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Real.pi_le_four, ha50]
    exact (Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr h1)).trans (by norm_num)
  have hi_g2 : IntegrableOn (fun x => (√(gw a x)) ^ 2) (Ioi 0) :=
    (integrableOn_of_poly_gw1 (continuous_gw a).aestronglyMeasurable (C := 1) (k := 0) fun x _ => by
      rw [pow_zero, mul_one, one_mul, abs_of_pos (gw_pos a x)]; exact gw_le_gw1 ha1).congr_fun
      (fun x _ => (Real.sq_sqrt (gw_pos a x).le).symm) measurableSet_Ioi
  have hsimp_g : (∫ x in Ioi (0 : ℝ), (√(gw a x)) ^ 2) = ∫ x in Ioi (0 : ℝ), gw a x :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => Real.sq_sqrt (gw_pos a x).le
  -- `∫ gwNu * u ≥ (1/2) * √(π ν / (2 a))`
  have hu_int_lo : (1 / 2) * √(π * ν / (2 * a)) ≤ ∫ x in Ioi (0 : ℝ), gwNu a ν x * u x := by
    have h1_int : ∫ x in Ioi (0 : ℝ), gwNu a ν x = √(π * ν / (2 * a)) := by
      have heq : (∫ x in Ioi (0 : ℝ), gwNu a ν x) = ∫ x in Ioi (0 : ℝ), gw (a / ν) x :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ => gwNu_eq_gw a ν x
      rw [heq, integral_gw_Ioi (div_pos ha0 hν0)]
      congr 1; field_simp [hν0.ne', ha0.ne']
    have hf1_bd : ∀ x ≥ 0, |f x / (β * ν)| ≤ 2 * P / (β * ν) * (1 + x) := fun x hx => by
      rw [abs_div, abs_of_nonneg (hf_bd x hx).1, abs_of_pos (mul_pos (by linarith only [hβ1]) hν0)]
      have := div_le_div_of_nonneg_right (hf_bd x hx).2 (mul_pos (by linarith only [hβ1]) hν0).le
      linarith only [this, show 2 * P * (1 + x) / (β * ν) = 2 * P / (β * ν) * (1 + x) by ring]
    have hi_d1 : IntegrableOn (fun x => ((u x - f x / (β * ν)) * √(gw a x)) ^ 2) (Ioi 0) :=
      integrableOn_of_poly_gw1 (((hu_c.sub (hf_c.div_const _)).mul (Real.continuous_sqrt.comp (continuous_gw a))).pow 2).aestronglyMeasurable
        (C := (Cφ + 2 * P / (β * ν)) ^ 2) (k := 2) fun x hx => by
          rw [abs_of_nonneg (sq_nonneg _), mul_pow, Real.sq_sqrt (gw_pos a x).le]
          have h1 : |u x - f x / (β * ν)| ≤ (Cφ + 2 * P / (β * ν)) * (1 + x) :=
            (abs_sub _ _).trans (by linarith only [(hCφ x hx.le).1, hf1_bd x hx.le])
          have hsq : (u x - f x / (β * ν)) ^ 2 ≤ ((Cφ + 2 * P / (β * ν)) * (1 + x)) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [mul_pow] at hsq; exact mul_le_mul hsq (gw_le_gw1 ha1) (gw_pos a x).le (by positivity)
    have hi_d2 : IntegrableOn (fun x => ((f x / (β * ν) - 1) * √(gw a x)) ^ 2) (Ioi 0) :=
      integrableOn_of_poly_gw1 ((((hf_c.div_const _).sub continuous_const).mul (Real.continuous_sqrt.comp (continuous_gw a))).pow 2).aestronglyMeasurable
        (C := (2 * P / (β * ν) + 1) ^ 2) (k := 2) fun x hx => by
          rw [abs_of_nonneg (sq_nonneg _), mul_pow, Real.sq_sqrt (gw_pos a x).le]
          have h1 : |f x / (β * ν) - 1| ≤ (2 * P / (β * ν) + 1) * (1 + x) :=
            (abs_sub _ _).trans (by rw [abs_one]; nlinarith only [hf1_bd x hx.le, hx])
          have hsq : (f x / (β * ν) - 1) ^ 2 ≤ ((2 * P / (β * ν) + 1) * (1 + x)) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [mul_pow] at hsq; exact mul_le_mul hsq (gw_le_gw1 ha1) (gw_pos a x).le (by positivity)
    have hi_p1 : IntegrableOn (fun x => |√(gw a x) * ((u x - f x / (β * ν)) * √(gw a x))|) (Ioi 0) :=
      integrableOn_of_poly_gw1 (((Real.continuous_sqrt.comp (continuous_gw a)).mul
        ((hu_c.sub (hf_c.div_const _)).mul (Real.continuous_sqrt.comp (continuous_gw a)))).abs).aestronglyMeasurable
        (C := Cφ + 2 * P / (β * ν)) (k := 1) fun x hx => by
          rw [pow_one, abs_of_nonneg (abs_nonneg _), abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
            ← mul_assoc, mul_comm (√(gw a x)), mul_assoc, Real.mul_self_sqrt (gw_pos a x).le]
          have h1 : |u x - f x / (β * ν)| ≤ (Cφ + 2 * P / (β * ν)) * (1 + x) :=
            (abs_sub _ _).trans (by linarith only [(hCφ x hx.le).1, hf1_bd x hx.le])
          exact mul_le_mul h1 (gw_le_gw1 ha1) (gw_pos a x).le (by positivity)
    have hi_p2 : IntegrableOn (fun x => |√(gw a x) * ((f x / (β * ν) - 1) * √(gw a x))|) (Ioi 0) :=
      integrableOn_of_poly_gw1 (((Real.continuous_sqrt.comp (continuous_gw a)).mul
        (((hf_c.div_const _).sub continuous_const).mul (Real.continuous_sqrt.comp (continuous_gw a)))).abs).aestronglyMeasurable
        (C := 2 * P / (β * ν) + 1) (k := 1) fun x hx => by
          rw [pow_one, abs_of_nonneg (abs_nonneg _), abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
            ← mul_assoc, mul_comm (√(gw a x)), mul_assoc, Real.mul_self_sqrt (gw_pos a x).le]
          have h1 : |f x / (β * ν) - 1| ≤ (2 * P / (β * ν) + 1) * (1 + x) :=
            (abs_sub _ _).trans (by rw [abs_one]; nlinarith only [hf1_bd x hx.le, hx])
          exact mul_le_mul h1 (gw_le_gw1 ha1) (gw_pos a x).le (by positivity)
    have hcs1 := cauchy_schwarz_setIntegral hi_g2 hi_d1 hi_p1
    have hcs2 := cauchy_schwarz_setIntegral hi_g2 hi_d2 hi_p2
    have hsimp_d1 : (∫ x in Ioi (0 : ℝ), ((u x - f x / (β * ν)) * √(gw a x)) ^ 2) =
        ∫ x in Ioi (0 : ℝ), (u x - f x / (β * ν)) ^ 2 * gw a x :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [mul_pow, Real.sq_sqrt (gw_pos a x).le]
    have hsimp_d2 : (∫ x in Ioi (0 : ℝ), ((f x / (β * ν) - 1) * √(gw a x)) ^ 2) =
        ∫ x in Ioi (0 : ℝ), (f x / (β * ν) - 1) ^ 2 * gw a x :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [mul_pow, Real.sq_sqrt (gw_pos a x).le]
    rw [hsimp_g, hsimp_d1] at hcs1; rw [hsimp_g, hsimp_d2] at hcs2
    have hi_l : IntegrableOn (fun x => gwNu a ν x * |u x - 1|) (Ioi 0) :=
      integrableOn_of_poly_gw1 ((continuous_gwNu a ν).mul (hu_c.sub continuous_const).abs).aestronglyMeasurable
        (C := Cφ + 1) (k := 1) fun x hx => by
          rw [pow_one, abs_of_nonneg (mul_nonneg (by unfold gwNu; exact (Real.exp_pos _).le) (abs_nonneg _)), mul_comm]
          exact mul_le_mul ((abs_sub _ _).trans (by rw [abs_one]; nlinarith only [(hCφ x hx.le).1, hx]))
            ((gwNu_le_gw ha0.le hν0 hν2.le).trans (gw_le_gw1 ha1))
            (by unfold gwNu; exact (Real.exp_pos _).le) (by positivity)
    have hpt_le : ∀ x ∈ Ioi (0 : ℝ), gwNu a ν x * |u x - 1| ≤
        |√(gw a x) * ((u x - f x / (β * ν)) * √(gw a x))| +
        |√(gw a x) * ((f x / (β * ν) - 1) * √(gw a x))| := fun x _ => by
      have hs : ∀ y : ℝ, |√(gw a x) * (y * √(gw a x))| = gw a x * |y| := fun y => by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc, mul_comm (√(gw a x)),
          mul_assoc, Real.mul_self_sqrt (gw_pos a x).le, mul_comm]
      rw [hs, hs, ← mul_add]
      have htr : |u x - 1| ≤ |u x - f x / (β * ν)| + |f x / (β * ν) - 1| := by
        have := abs_add_le (u x - f x / (β * ν)) (f x / (β * ν) - 1); simpa using this
      exact mul_le_mul (gwNu_le_gw ha0.le hν0 hν2.le) htr (abs_nonneg _) (gw_pos a x).le
    have hmono := setIntegral_mono_on hi_l (hi_p1.add hi_p2) measurableSet_Ioi hpt_le
    simp only [Pi.add_apply] at hmono
    rw [integral_add hi_p1 hi_p2] at hmono
    have htri : ∫ x in Ioi (0 : ℝ), gwNu a ν x * |u x - 1| ≤
        √(∫ x in Ioi (0 : ℝ), gw a x) * (xNorm a (fun x => u x - f x / (β * ν)) +
          xNorm a (fun x => f x / (β * ν) - 1)) := by
      unfold xNorm; linarith only [hmono, hcs1, hcs2]
    have hsq_lo : 1 / a ≤ √(π * ν / (2 * a)) := by
      have h1 : (1 / a) ^ 2 ≤ π * ν / (2 * a) := by
        rw [div_pow, one_pow, div_le_div_iff₀ (sq_pos_of_pos ha0) (by positivity)]
        have h3 : 3 * (1 / 2) ≤ π * ν := mul_le_mul Real.pi_gt_three.le hν1 (by norm_num) Real.pi_pos.le
        nlinarith only [h3, ha50]
      calc 1 / a = √((1 / a) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ √(π * ν / (2 * a)) := Real.sqrt_le_sqrt h1
    have hdiff_le : ∫ x in Ioi (0 : ℝ), gwNu a ν x * |u x - 1| ≤ (1 / 2) * √(π * ν / (2 * a)) := by
      rw [integral_gw_Ioi ha0] at htri
      calc ∫ x in Ioi (0 : ℝ), gwNu a ν x * |u x - 1|
          ≤ √(√(π / (2 * a))) * ((1 / 4) * (1 / a)) :=
            htri.trans (mul_le_mul_of_nonneg_left hxnorm_u (Real.sqrt_nonneg _))
        _ ≤ 2 * ((1 / 4) * (1 / a)) := mul_le_mul_of_nonneg_right hsq_gw (by positivity)
        _ = (1 / 2) * (1 / a) := by ring
        _ ≤ (1 / 2) * √(π * ν / (2 * a)) := by linarith only [hsq_lo]
    have hi_1 : IntegrableOn (fun x => gwNu a ν x) (Ioi 0) :=
      integrableOn_of_poly_gw1 (continuous_gwNu a ν).aestronglyMeasurable
        (C := 1) (k := 0) fun x _ => by
          rw [pow_zero, mul_one, one_mul, abs_of_pos (by unfold gwNu; exact Real.exp_pos _)]
          exact (gwNu_le_gw ha0.le hν0 hν2.le).trans (gw_le_gw1 ha1)
    have hi_u : IntegrableOn (fun x => gwNu a ν x * u x) (Ioi 0) :=
      integrableOn_of_poly_gw1 ((continuous_gwNu a ν).mul hu_c).aestronglyMeasurable (C := Cφ) (k := 1) fun x hx => by
        rw [pow_one, abs_mul, abs_of_pos (by unfold gwNu; exact Real.exp_pos _), mul_comm]
        exact mul_le_mul (hCφ x hx.le).1 ((gwNu_le_gw ha0.le hν0 hν2.le).trans (gw_le_gw1 ha1))
          (by unfold gwNu; exact (Real.exp_pos _).le) (by positivity)
    have hsub_le : (∫ x in Ioi (0 : ℝ), gwNu a ν x) - (∫ x in Ioi (0 : ℝ), gwNu a ν x * u x) ≤
        ∫ x in Ioi (0 : ℝ), gwNu a ν x * |u x - 1| := by
      rw [← integral_sub hi_1 hi_u]
      refine setIntegral_mono_on (hi_1.sub hi_u) hi_l measurableSet_Ioi fun x _ => ?_
      have h1 : 1 - u x ≤ |u x - 1| := by rw [abs_sub_comm]; exact le_abs_self _
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ gwNu a ν x by unfold gwNu; exact (Real.exp_pos _).le)
      linarith only [h2]
    linarith only [h1_int, hdiff_le, hsub_le]
  -- First term: `(lam - μ) * ∫ gwNu * u ≥ ((ν⁻¹ - 1) / 8) * a * gwNu a ν 1`
  have hterm1 : (ν⁻¹ - 1) / 8 * a * gwNu a ν 1 ≤
      (lam - μ) * (∫ x in Ioi (0 : ℝ), gwNu a ν x * u x) := by
    have hsq_cancel : √(2 * a / (π * ν)) * √(π * ν / (2 * a)) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have : 2 * a / (π * ν) * (π * ν / (2 * a)) = 1 := by field_simp [ha0.ne', Real.pi_pos.ne', hν0.ne']
      rw [this, Real.sqrt_one]
    have h1 : (ν⁻¹ - 1) / 4 * a * √(2 * a / (π * ν)) * gwNu a ν 1 ≤ lam - μ := by
      calc (ν⁻¹ - 1) / 4 * a * √(2 * a / (π * ν)) * gwNu a ν 1
          = (ν⁻¹ - 1) / 2 * ((1 / 2) * a * √(2 * a / (π * ν)) * gwNu a ν 1) := by ring
        _ ≤ (ν⁻¹ - 1) / 2 * μ := mul_le_mul_of_nonneg_left hmu_lo (by linarith only [hν_inv_gt1])
        _ ≤ lam - μ := hlam_sub
    calc (ν⁻¹ - 1) / 8 * a * gwNu a ν 1
        = ((ν⁻¹ - 1) / 4 * a * √(2 * a / (π * ν)) * gwNu a ν 1) * ((1 / 2) * √(π * ν / (2 * a))) := by
          calc _ = (ν⁻¹ - 1) / 8 * a * gwNu a ν 1 * 1 := (mul_one _).symm
            _ = (ν⁻¹ - 1) / 8 * a * gwNu a ν 1 * (√(2 * a / (π * ν)) * √(π * ν / (2 * a))) := by rw [hsq_cancel]
            _ = _ := by ring
      _ ≤ (lam - μ) * (∫ x in Ioi (0 : ℝ), gwNu a ν x * u x) :=
          mul_le_mul h1 hu_int_lo (by positivity) (by nlinarith only [hlam_sub, hν_inv_gt1, hμ0])
  -- Second term: `|r * (ν * lam) * ∫ gw * v| ≤ ((ν⁻¹ - 1) / 16) * a * gwNu a ν 1`
  have hterm2 : |r * (ν * lam) * (∫ x in Ioi (0 : ℝ), gw a x * v x)| ≤
      (ν⁻¹ - 1) / 16 * a * gwNu a ν 1 := by
    have hv_int_bd : |∫ x in Ioi (0 : ℝ), gw a x * v x| ≤ 2 * KN * (a + 1) ^ 2 := by
      have hi_v2 : IntegrableOn (fun x => (v x * √(gw a x)) ^ 2) (Ioi 0) :=
        integrableOn_of_poly_gw1 ((hv_c.mul (Real.continuous_sqrt.comp (continuous_gw a))).pow 2).aestronglyMeasurable
          (C := Cφ ^ 2) (k := 2) fun x hx => by
            rw [abs_of_nonneg (sq_nonneg _), mul_pow, Real.sq_sqrt (gw_pos a x).le]
            have hsq : v x ^ 2 ≤ (Cφ * (1 + x)) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hCφ x hx.le).2 2
            rw [mul_pow] at hsq; exact mul_le_mul hsq (gw_le_gw1 ha1) (gw_pos a x).le (by positivity)
      have hi_pv : IntegrableOn (fun x => |√(gw a x) * (v x * √(gw a x))|) (Ioi 0) :=
        integrableOn_of_poly_gw1 (((Real.continuous_sqrt.comp (continuous_gw a)).mul
          (hv_c.mul (Real.continuous_sqrt.comp (continuous_gw a)))).abs).aestronglyMeasurable
          (C := Cφ) (k := 1) fun x hx => by
            rw [pow_one, abs_of_nonneg (abs_nonneg _), abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
              ← mul_assoc, mul_comm (√(gw a x)), mul_assoc, Real.mul_self_sqrt (gw_pos a x).le]
            exact mul_le_mul (hCφ x hx.le).2 (gw_le_gw1 ha1) (gw_pos a x).le (by positivity)
      have hcs := cauchy_schwarz_setIntegral hi_g2 hi_v2 hi_pv
      have hsimp_v : (∫ x in Ioi (0 : ℝ), (v x * √(gw a x)) ^ 2) = ∫ x in Ioi (0 : ℝ), v x ^ 2 * gw a x :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [mul_pow, Real.sq_sqrt (gw_pos a x).le]
      have hsimp_p : (∫ x in Ioi (0 : ℝ), |√(gw a x) * (v x * √(gw a x))|) =
          ∫ x in Ioi (0 : ℝ), |gw a x * v x| :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ => by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc, mul_comm (√(gw a x)),
            mul_assoc, Real.mul_self_sqrt (gw_pos a x).le, mul_comm (|v x|), abs_mul, abs_of_pos (gw_pos a x)]
      rw [hsimp_g, hsimp_v, hsimp_p, integral_gw_Ioi ha0] at hcs
      calc |∫ x in Ioi (0 : ℝ), gw a x * v x|
          ≤ ∫ x in Ioi (0 : ℝ), |gw a x * v x| := abs_integral_le_integral_abs
        _ ≤ √(√(π / (2 * a))) * xNorm a v := hcs
        _ ≤ 2 * (KN * (a + 1) ^ 2) := mul_le_mul hsq_gw hv_norm (xNorm_nonneg _ _) zero_le_two
        _ = 2 * KN * (a + 1) ^ 2 := by ring
    have hμ_div_gw : μ / gw a 1 ≤ 12 * a ^ 2 * Real.exp (-((1 / (2 * ν) - 1 / 2) * a)) := by
      have hsr : √a ≤ a := by rw [Real.sqrt_le_iff]; exact ⟨ha0.le, by nlinarith only [ha50]⟩
      have hexp : Real.exp (-(a / (2 * ν))) / gw a 1 = Real.exp (-((1 / (2 * ν) - 1 / 2) * a)) := by
        unfold gw; rw [one_pow, mul_one, ← Real.exp_sub]; congr 1; field_simp [hν0.ne']; ring
      rw [div_le_iff₀ (gw_pos a 1)]
      calc μ ≤ 12 * a * √a * Real.exp (-(a / (2 * ν))) := hmu_hi
        _ ≤ 12 * a * a * Real.exp (-(a / (2 * ν))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsr (by positivity)) (Real.exp_pos _).le
        _ = 12 * a ^ 2 * (Real.exp (-(a / (2 * ν))) / gw a 1) * gw a 1 := by field_simp [(gw_pos a 1).ne']
        _ = 12 * a ^ 2 * Real.exp (-((1 / (2 * ν) - 1 / 2) * a)) * gw a 1 := by rw [hexp]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr_nn, abs_of_pos hν0, abs_of_pos hlam_pos]
    have ha1_2 : (a + 1) ^ 2 ≤ 4 * a ^ 2 := by nlinarith only [ha50]
    calc r * (ν * lam) * |∫ x in Ioi (0 : ℝ), gw a x * v x|
        ≤ (5 * (gwNu a ν 1 / gw a 1)) * (1 * (4 * μ)) * (2 * KN * (4 * a ^ 2)) :=
          mul_le_mul (mul_le_mul hRatio (mul_le_mul hν2.le hlam_hi hlam_pos.le zero_le_one) (by positivity) (by positivity))
            (hv_int_bd.trans (mul_le_mul_of_nonneg_left ha1_2 (by positivity))) (abs_nonneg _) (by positivity)
      _ = 160 * KN * a ^ 2 * (μ / gw a 1) * gwNu a ν 1 := by ring
      _ ≤ 160 * KN * a ^ 2 * (12 * a ^ 2 * Real.exp (-((1 / (2 * ν) - 1 / 2) * a))) * gwNu a ν 1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ_div_gw (by positivity)) hgw_nn
      _ = 1920 * KN * (a ^ 4 * Real.exp (-((1 / (2 * ν) - 1 / 2) * a))) * gwNu a ν 1 := by ring
      _ ≤ (ν⁻¹ - 1) / 16 * a * gwNu a ν 1 := mul_le_mul_of_nonneg_right hKN_small hgw_nn
  have htri := abs_sub_abs_le_abs_sub ((μ - lam) * (∫ x in Ioi (0 : ℝ), gwNu a ν x * u x))
    (r * (ν * lam) * (∫ x in Ioi (0 : ℝ), gw a x * v x))
  have hab1 : |(μ - lam) * (∫ x in Ioi (0 : ℝ), gwNu a ν x * u x)| =
      (lam - μ) * (∫ x in Ioi (0 : ℝ), gwNu a ν x * u x) := by
    have hnn_term : 0 ≤ (ν⁻¹ - 1) / 8 * a * gwNu a ν 1 :=
      mul_nonneg (mul_nonneg (div_nonneg (by linarith only [hν_inv_gt1]) (by norm_num)) ha0.le) hgw_nn
    rw [show (μ - lam) * (∫ x in Ioi (0 : ℝ), gwNu a ν x * u x) =
      -((lam - μ) * (∫ x in Ioi (0 : ℝ), gwNu a ν x * u x)) by ring, abs_neg,
      abs_of_nonneg (hnn_term.trans hterm1)]
  linarith only [htri, hab1, hterm1, hterm2]

set_option maxHeartbeats 1200000 in
lemma amp_lhs_upper_bound {a P ν K_cut M r C_hot C_wL C_wR : ℝ} {E f χu χv : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha1 : 1 ≤ a) (hP1 : 1 ≤ P)
    (hKcut0 : 0 < K_cut) (hM0 : 0 < M) (hM_lt : M < K_cut)
    (hxc_ge_half : 1 / 2 ≤ cutPoint (-K_cut) P) (hxc_le_1 : cutPoint (-K_cut) P ≤ 1)
    (h1_le_xh : 1 ≤ cutPoint K_cut P)
    (hlogP_le_a : Real.log P ≤ a) (hinv_gw1 : (gw a 1)⁻¹ ≤ P / √a)
    (hgw_mid : ∀ x ∈ Icc (cutPoint (-K_cut) P) (cutPoint K_cut P),
      gw a x ≤ 2 * gw a 1 ∧ gw a 1 ≤ 2 * gw a x ∧ gwNu a ν x ≤ 2 * gwNu a ν 1)
    (hr_nn : 0 ≤ r) (hRatio : r ≤ 5 * (gwNu a ν 1 / gw a 1))
    (hE_c : Continuous E) (hf_c : Continuous f) (hchiU_c : Continuous χu) (hchiV_c : Continuous χv)
    (hi_lhs : IntegrableOn (fun x => (gwNu a ν x - r * gw a x) * (E x * χu x + E x * f x * χv x)) (Ioi 0))
    (hi_x2_chiU : IntegrableOn (fun x => (√(E x) * χu x) ^ 2 * gw a x) (Ioi 0))
    (hbdd_strip : BddAbove ((fun x => max |χu x| |χv x|) '' stripSet P M))
    (hE_bd : ∀ x ≥ 0, 0 ≤ E x ∧ E x ≤ 6 * P ^ 2)
    (hE_mid : ∀ x ∈ Icc (cutPoint (-K_cut) P) (cutPoint K_cut P), E x ≤ P ^ 2)
    (hf_bd : ∀ x ≥ 0, 0 ≤ f x ∧ f x ≤ 2 * P * (1 + x))
    (hEF_steady : ∫ x in Ioi (0 : ℝ), gw a x * (E x * f x) = 2 * a * ν * √(π / (2 * a)))
    (hcold_pt : ∀ x ∈ Ioc 0 (cutPoint (-K_cut) P),
      |(gwNu a ν x - r * gw a x) * (E x * χu x + E x * f x * χv x)| ≤ (1 / 4) * gwNu a ν 1)
    (hChot0 : 0 ≤ C_hot)
    (hhot_pt : ∀ x ∈ Ioi (cutPoint K_cut P),
      |(gwNu a ν x - r * gw a x) * (E x * χu x + E x * f x * χv x)| ≤
        (C_hot * gwNu a ν 1) * ((1 + x) ^ 3 * gw 1 x))
    (hhot_small : C_hot * (∫ x in Ioi (0 : ℝ), (1 + x) ^ 3 * gw 1 x) ≤ 1 / 4)
    (hCwL0 : 0 ≤ C_wL)
    (hwingL_pt : ∀ x ∈ Ioc (cutPoint (-K_cut) P) (cutPoint (-M) P), E x * f x * |χv x| ≤ C_wL)
    (hwingL_small : (2 * K_cut * a / P) * C_wL ≤ 1 / 48)
    (hCwR0 : 0 ≤ C_wR)
    (hwingR_pt : ∀ x ∈ Ioc (cutPoint M P) (cutPoint K_cut P), E x * f x * |χv x| ≤ C_wR)
    (hwingR_small : (2 * K_cut * a / P) * C_wR ≤ 1 / 48) :
    |∫ x in Ioi (0 : ℝ), (gwNu a ν x - r * gw a x) * (E x * χu x + E x * f x * χv x)| ≤
      (24 * √(K_cut * a) + 72) * gwNu a ν 1 * (P * y0FnNorm a P M E χu χv) + gwNu a ν 1 := by
  have ha0 : 0 < a := by linarith only [ha1]
  have hP0 : 0 < P := by linarith only [hP1]
  have hgw_nn : 0 ≤ gwNu a ν 1 := by unfold gwNu; exact (Real.exp_pos _).le
  have hgw1_pos : 0 < gw a 1 := gw_pos a 1
  set xc := cutPoint (-K_cut) P
  set xh := cutPoint K_cut P
  set xm := cutPoint (-M) P
  set xp := cutPoint M P
  have hF_c : Continuous (fun x => E x * f x) := hE_c.mul hf_c
  have hsplit := setIntegral_Ioi_split3 (by linarith only [hxc_ge_half]) (hxc_le_1.trans h1_le_xh) hi_lhs
  have habs_split : |∫ x in Ioi (0 : ℝ), (gwNu a ν x - r * gw a x) * (E x * χu x + E x * f x * χv x)| ≤
      |∫ x in Ioc 0 xc, (gwNu a ν x - r * gw a x) * (E x * χu x + E x * f x * χv x)| +
      |∫ x in Ioc xc xh, (gwNu a ν x - r * gw a x) * (E x * χu x + E x * f x * χv x)| +
      |∫ x in Ioi xh, (gwNu a ν x - r * gw a x) * (E x * χu x + E x * f x * χv x)| := by
    rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  -- (a) Cold piece `≤ (1/4) * gwNu a ν 1`
  have hLHS_cold : |∫ x in Ioc 0 xc, (gwNu a ν x - r * gw a x) * (E x * χu x + E x * f x * χv x)| ≤
      (1 / 4) * gwNu a ν 1 := by
    have hint := (abs_integral_le_integral_abs).trans
      (setIntegral_mono_on (hi_lhs.mono_set Ioc_subset_Ioi_self).abs
        (integrableOn_const isCompact_Icc.measure_lt_top.ne |>.mono_set Ioc_subset_Icc_self) measurableSet_Ioc hcold_pt)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith only [hxc_ge_half]), sub_zero] at hint
    exact hint.trans (mul_le_of_le_one_left (by positivity) hxc_le_1)
  -- (b) Hot piece `≤ (1/4) * gwNu a ν 1`
  have hLHS_hot : |∫ x in Ioi xh, (gwNu a ν x - r * gw a x) * (E x * χu x + E x * f x * χv x)| ≤
      (1 / 4) * gwNu a ν 1 := by
    have hint := (abs_integral_le_integral_abs).trans
      (setIntegral_mono_on (hi_lhs.mono_set (Ioi_subset_Ioi (by linarith only [h1_le_xh]))).abs
        (((integrableOn_one_add_pow_gw1 3).mono_set (Ioi_subset_Ioi (by linarith only [h1_le_xh]))).const_mul
          (C_hot * gwNu a ν 1)) measurableSet_Ioi hhot_pt)
    rw [integral_const_mul] at hint
    have hM3_le : ∫ x in Ioi xh, (1 + x) ^ 3 * gw 1 x ≤ ∫ x in Ioi (0 : ℝ), (1 + x) ^ 3 * gw 1 x := by
      refine setIntegral_mono_set (integrableOn_one_add_pow_gw1 3) ?_
        (Eventually.of_forall (Ioi_subset_Ioi (by linarith only [h1_le_xh])))
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
      exact mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 3) (gw_pos 1 x).le
    calc _ ≤ (C_hot * gwNu a ν 1) * (∫ x in Ioi (0 : ℝ), (1 + x) ^ 3 * gw 1 x) :=
          hint.trans (mul_le_mul_of_nonneg_left hM3_le (by positivity))
      _ = (C_hot * (∫ x in Ioi (0 : ℝ), (1 + x) ^ 3 * gw 1 x)) * gwNu a ν 1 := by ring
      _ ≤ (1 / 4) * gwNu a ν 1 := mul_le_mul_of_nonneg_right hhot_small hgw_nn
  -- (c) Mid piece `Ioc xc xh`
  have hi_Eu : IntegrableOn (fun x => E x * |χu x|) (Ioc xc xh) :=
    ((hE_c.mul hchiU_c.abs).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hi_Fv : IntegrableOn (fun x => E x * f x * |χv x|) (Ioc xc xh) :=
    ((hF_c.mul hchiV_c.abs).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hmid_step : |∫ x in Ioc xc xh, (gwNu a ν x - r * gw a x) * (E x * χu x + E x * f x * χv x)| ≤
      12 * gwNu a ν 1 * (∫ x in Ioc xc xh, E x * |χu x|) +
      12 * gwNu a ν 1 * (∫ x in Ioc xc xh, E x * f x * |χv x|) := by
    have h1 := (abs_integral_le_integral_abs).trans
      (setIntegral_mono_on (hi_lhs.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by linarith only [hxc_ge_half])))).abs
        ((hi_Eu.add hi_Fv).const_mul (12 * gwNu a ν 1)) measurableSet_Ioc fun x hx => by
          have hgm := hgw_mid x ⟨hx.1.le, hx.2⟩
          have hw : |gwNu a ν x - r * gw a x| ≤ 12 * gwNu a ν 1 := by
            have h1 : r * gw a x ≤ 10 * gwNu a ν 1 := by
              calc r * gw a x ≤ (5 * (gwNu a ν 1 / gw a 1)) * (2 * gw a 1) :=
                    mul_le_mul hRatio hgm.1 (gw_pos a x).le (by positivity)
                _ = 10 * gwNu a ν 1 := by field_simp [(gw_pos a 1).ne']; ring
            have h2 : |gwNu a ν x - r * gw a x| ≤ gwNu a ν x + r * gw a x := by
              rw [abs_le]; constructor <;> linarith only [show 0 ≤ gwNu a ν x by unfold gwNu; exact (Real.exp_pos _).le,
                mul_nonneg hr_nn (gw_pos a x).le]
            linarith only [h2, hgm.2.2, h1]
          have hEF : |E x * χu x + E x * f x * χv x| ≤ E x * |χu x| + E x * f x * |χv x| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hE_bd x (by linarith only [hx.1, hxc_ge_half])).1,
              abs_of_nonneg (mul_nonneg (hE_bd x (by linarith only [hx.1, hxc_ge_half])).1
                (hf_bd x (by linarith only [hx.1, hxc_ge_half])).1)]
          rw [abs_mul]
          exact mul_le_mul hw hEF (abs_nonneg _) (by positivity))
    rw [integral_const_mul] at h1
    simp only [Pi.add_apply] at h1
    rw [integral_add hi_Eu hi_Fv] at h1
    linarith only [h1]
  have hlen_mid : xh - xc ≤ 2 * K_cut * a / P := by
    have h1 : xh - xc = 2 * K_cut * Real.log P / P := by dsimp only [xh, xc]; unfold cutPoint; ring
    rw [h1]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogP_le_a (by positivity)) hP0.le
  -- Sub-part (c1): `12 * gwNu a ν 1 * ∫_{Ioc xc xh} E * |χu|`
  have hmid_u : 12 * gwNu a ν 1 * (∫ x in Ioc xc xh, E x * |χu x|) ≤
      24 * √(K_cut * a) * gwNu a ν 1 * (P * (a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * χu x))) := by
    have hg_c : Continuous (fun x => √(E x / gw a x)) :=
      Real.continuous_sqrt.comp (hE_c.div (continuous_gw a) fun x => (gw_pos a x).ne')
    have hh_c : Continuous (fun x => √(E x) * χu x * √(gw a x)) :=
      ((Real.continuous_sqrt.comp hE_c).mul hchiU_c).mul (Real.continuous_sqrt.comp (continuous_gw a))
    have hcs := cauchy_schwarz_setIntegral (s := Ioc xc xh)
      ((hg_c.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((hh_c.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (((hg_c.mul hh_c).abs).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    have hlhs_eq : (∫ x in Ioc xc xh, |√(E x / gw a x) * (√(E x) * χu x * √(gw a x))|) =
        ∫ x in Ioc xc xh, E x * |χu x| := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      have hE0 := (hE_bd x (by linarith only [hx.1, hxc_ge_half])).1
      rw [Real.sqrt_div hE0, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
      have hgw_sq : √(gw a x) ≠ 0 := (Real.sqrt_pos.mpr (gw_pos a x)).ne'
      field_simp [hgw_sq]; rw [Real.sq_sqrt hE0]; ring
    have hr1_bd : √(∫ x in Ioc xc xh, (√(E x / gw a x)) ^ 2) ≤ 2 * √(K_cut * a) * P * a ^ (-(1 / 4 : ℝ)) := by
      have hpt_e : ∀ x ∈ Ioc xc xh, (√(E x / gw a x)) ^ 2 ≤ 2 * P ^ 3 / √a := fun x hx => by
        have hE0 := (hE_bd x (by linarith only [hx.1, hxc_ge_half])).1
        rw [Real.sq_sqrt (div_nonneg hE0 (gw_pos a x).le), div_eq_mul_inv]
        have hinv : (gw a x)⁻¹ ≤ 2 * (gw a 1)⁻¹ := by
          have h1 := (hgw_mid x ⟨hx.1.le, hx.2⟩).2.1
          rw [inv_le_comm₀ (gw_pos a x) (by positivity)]
          have h3 : (2 * (gw a 1)⁻¹)⁻¹ = gw a 1 / 2 := by field_simp [(gw_pos a 1).ne']
          rw [h3]; linarith only [h1]
        calc E x * (gw a x)⁻¹ ≤ P ^ 2 * (2 * (P / √a)) :=
              mul_le_mul (hE_mid x ⟨hx.1.le, hx.2⟩) (hinv.trans (mul_le_mul_of_nonneg_left hinv_gw1 zero_le_two))
                (inv_nonneg.mpr (gw_pos a x).le) (sq_nonneg P)
          _ = 2 * P ^ 3 / √a := by ring
      have hint : ∫ x in Ioc xc xh, (√(E x / gw a x)) ^ 2 ≤ ∫ x in Ioc xc xh, (2 * P ^ 3 / √a) :=
        setIntegral_mono_on ((hg_c.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          ((continuousOn_const : ContinuousOn (fun _ : ℝ => 2 * P ^ 3 / √a) (Icc xc xh)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          measurableSet_Ioc hpt_e
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (hxc_le_1.trans h1_le_xh)] at hint
      have hsq_le : ∫ x in Ioc xc xh, (√(E x / gw a x)) ^ 2 ≤ (2 * √(K_cut * a) * P * a ^ (-(1 / 4 : ℝ))) ^ 2 := by
        have hrhs : (2 * √(K_cut * a) * P * a ^ (-(1 / 4 : ℝ))) ^ 2 = 4 * K_cut * a * P ^ 2 / √a := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (a ^ (-(1 / 4 : ℝ))) 2,
            ← Real.rpow_mul ha0.le, show (-(1 / 4 : ℝ)) * ((2 : ℕ) : ℝ) = -(1 / 2 : ℝ) by norm_num,
            Real.rpow_neg ha0.le, ← Real.sqrt_eq_rpow]
          field_simp [(Real.sqrt_pos.mpr ha0).ne']; ring
        rw [hrhs]
        calc ∫ x in Ioc xc xh, (√(E x / gw a x)) ^ 2
            ≤ (xh - xc) * (2 * P ^ 3 / √a) := hint
          _ ≤ (2 * K_cut * a / P) * (2 * P ^ 3 / √a) := mul_le_mul_of_nonneg_right hlen_mid (by positivity)
          _ = 4 * K_cut * a * P ^ 2 / √a := by field_simp [hP0.ne', (Real.sqrt_pos.mpr ha0).ne']; ring
      exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
    have hr2_bd : √(∫ x in Ioc xc xh, (√(E x) * χu x * √(gw a x)) ^ 2) ≤
        xNorm a (fun x => √(E x) * χu x) := by
      unfold xNorm; apply Real.sqrt_le_sqrt
      have heq : (∫ x in Ioc xc xh, (√(E x) * χu x * √(gw a x)) ^ 2) =
          ∫ x in Ioc xc xh, (√(E x) * χu x) ^ 2 * gw a x :=
        setIntegral_congr_fun measurableSet_Ioc fun x _ => by rw [mul_pow, Real.sq_sqrt (gw_pos a x).le]
      rw [heq]
      exact setIntegral_mono_set hi_x2_chiU
        (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (gw_pos a x).le)
        (Eventually.of_forall (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by linarith only [hxc_ge_half]))))
    rw [hlhs_eq] at hcs
    calc 12 * gwNu a ν 1 * (∫ x in Ioc xc xh, E x * |χu x|)
        ≤ 12 * gwNu a ν 1 * ((2 * √(K_cut * a) * P * a ^ (-(1 / 4 : ℝ))) * xNorm a (fun x => √(E x) * χu x)) :=
          mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul hr1_bd hr2_bd (Real.sqrt_nonneg _) (by positivity))) (by positivity)
      _ = 24 * √(K_cut * a) * gwNu a ν 1 * (P * (a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * χu x))) := by ring
  -- Sub-part (c2): `12 * gwNu a ν 1 * ∫_{Ioc xc xh} F * |χv|`
  have hmid_v : 12 * gwNu a ν 1 * (∫ x in Ioc xc xh, E x * f x * |χv x|) ≤
      72 * gwNu a ν 1 * (P * stripSupFn P M χu χv) + (1 / 2) * gwNu a ν 1 := by
    have hxc_xm : xc ≤ xm := cutPoint_mono hP1 (by linarith only [hM_lt])
    have hxm_xp : xm ≤ xp := cutPoint_mono hP1 (by linarith only [hM0])
    have hxp_xh : xp ≤ xh := cutPoint_mono hP1 hM_lt.le
    have hsp := setIntegral_Ioc_split3 hxc_xm hxm_xp hxp_xh hi_Fv
    have hcenter : ∫ x in Ioc xm xp, E x * f x * |χv x| ≤ 6 * P * stripSupFn P M χu χv := by
      have hpt : ∀ x ∈ Ioc xm xp, E x * f x * |χv x| ≤ E x * f x * stripSupFn P M χu χv := fun x hx => by
        have hx_strip : x ∈ stripSet P M := by
          refine ⟨by linarith only [hxc_ge_half, hxc_xm, hx.1], ?_⟩
          unfold etaCoord; rw [abs_le]; constructor
          · have h1 := hx.1.le; dsimp only [xm] at h1; unfold cutPoint at h1
            linarith only [(div_le_iff₀ hP0).mp (by linarith only [h1] : (-M * Real.log P - innerC0) / P ≤ x - 1)]
          · have h1 := hx.2; dsimp only [xp] at h1; unfold cutPoint at h1
            linarith only [(le_div_iff₀ hP0).mp (by linarith only [h1] : x - 1 ≤ (M * Real.log P - innerC0) / P)]
        have hle : |χv x| ≤ stripSupFn P M χu χv :=
          (le_max_right |χu x| |χv x|).trans (le_csSup hbdd_strip ⟨x, hx_strip, rfl⟩)
        exact mul_le_mul_of_nonneg_left hle (mul_nonneg (hE_bd x (by linarith only [hxc_ge_half, hxc_xm, hx.1])).1
          (hf_bd x (by linarith only [hxc_ge_half, hxc_xm, hx.1])).1)
      have h1 := setIntegral_mono_on (hi_Fv.mono_set (Ioc_subset_Ioc hxc_xm hxp_xh))
        ((hF_c.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mul_const (stripSupFn P M χu χv))
        measurableSet_Ioc hpt
      rw [integral_mul_const] at h1
      have hF_int : ∫ x in Ioc xm xp, E x * f x ≤ 6 * P := by
        have h2 : ∫ x in Ioc xm xp, E x * f x ≤ (2 / gw a 1) * ∫ x in Ioc xm xp, gw a x * (E x * f x) := by
          rw [← integral_const_mul]
          refine setIntegral_mono_on (hF_c.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (((continuous_gw a).mul hF_c).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.const_mul _)
            measurableSet_Ioc fun x hx => ?_
          have hF0 : 0 ≤ E x * f x := mul_nonneg (hE_bd x (by linarith only [hxc_ge_half, hxc_xm, hx.1])).1
            (hf_bd x (by linarith only [hxc_ge_half, hxc_xm, hx.1])).1
          have hgm := (hgw_mid x ⟨hxc_xm.trans hx.1.le, hx.2.trans hxp_xh⟩).2.1
          have h1' : 1 ≤ 2 / gw a 1 * gw a x := by
            rw [div_mul_eq_mul_div, one_le_div (gw_pos a 1)]; exact hgm
          calc E x * f x = 1 * (E x * f x) := (one_mul _).symm
            _ ≤ (2 / gw a 1 * gw a x) * (E x * f x) := mul_le_mul_of_nonneg_right h1' hF0
            _ = 2 / gw a 1 * (gw a x * (E x * f x)) := by ring
        have h3 : ∫ x in Ioc xm xp, gw a x * (E x * f x) ≤ ∫ x in Ioi (0 : ℝ), gw a x * (E x * f x) := by
          have hi_gwF : IntegrableOn (fun x => gw a x * (E x * f x)) (Ioi 0) :=
            integrableOn_of_poly_gw1 ((continuous_gw a).mul hF_c).aestronglyMeasurable (C := 12 * P ^ 3) (k := 1) fun x hx => by
              rw [pow_one, abs_of_nonneg (mul_nonneg (gw_pos a x).le (mul_nonneg (hE_bd x hx.le).1 (hf_bd x hx.le).1)), mul_comm]
              exact mul_le_mul ((mul_le_mul (hE_bd x hx.le).2 (hf_bd x hx.le).2 (hf_bd x hx.le).1 (by positivity)).trans_eq (by ring))
                (gw_le_gw1 ha1) (gw_pos a x).le (by positivity)
          refine setIntegral_mono_set hi_gwF ?_ (Eventually.of_forall (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by linarith only [hxc_ge_half, hxc_xm]))))
          filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
          exact mul_nonneg (gw_pos a x).le (mul_nonneg (hE_bd x hx.le).1 (hf_bd x hx.le).1)
        have h4 : (2 / gw a 1) * (2 * a * ν * √(π / (2 * a))) ≤ 6 * P := by
          have hsq : √(π / (2 * a)) = √(π / 2) / √a := by
            rw [show π / (2 * a) = (π / 2) / a by ring, Real.sqrt_div (by positivity)]
          have hsqpi : √(π / 2) ≤ 3 / 2 := by
            rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith [Real.pi_le_four]⟩
          calc (2 / gw a 1) * (2 * a * ν * √(π / (2 * a)))
              ≤ (2 * (P / √a)) * (2 * a * 1 * (√(π / 2) / √a)) := by
                rw [div_eq_mul_inv, hsq]
                exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_gw1 zero_le_two)
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hν2.le (by positivity)) (by positivity))
                  (by positivity) (by positivity)
            _ = 4 * √(π / 2) * P * (a / (√a * √a)) := by ring
            _ = 4 * √(π / 2) * P := by rw [Real.mul_self_sqrt ha0.le, div_self ha0.ne', mul_one]
            _ ≤ 6 * P := by nlinarith only [hsqpi, hP0]
        exact (h2.trans (mul_le_mul_of_nonneg_left (h3.trans_eq hEF_steady) (by positivity))).trans h4
      exact h1.trans (mul_le_mul_of_nonneg_right hF_int (stripSupFn_nonneg _ _ _ _))
    have hwing_L : ∫ x in Ioc xc xm, E x * f x * |χv x| ≤ 1 / 48 := by
      have hint := setIntegral_mono_on (hi_Fv.mono_set (Ioc_subset_Ioc le_rfl (hxm_xp.trans hxp_xh)))
        (integrableOn_const isCompact_Icc.measure_lt_top.ne |>.mono_set Ioc_subset_Icc_self) measurableSet_Ioc hwingL_pt
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hxc_xm] at hint
      exact (hint.trans (mul_le_mul_of_nonneg_right ((sub_le_sub_right (hxm_xp.trans hxp_xh) xc).trans hlen_mid) hCwL0)).trans hwingL_small
    have hwing_R : ∫ x in Ioc xp xh, E x * f x * |χv x| ≤ 1 / 48 := by
      have hint := setIntegral_mono_on (hi_Fv.mono_set (Ioc_subset_Ioc (hxc_xm.trans hxm_xp) le_rfl))
        (integrableOn_const isCompact_Icc.measure_lt_top.ne |>.mono_set Ioc_subset_Icc_self) measurableSet_Ioc hwingR_pt
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hxp_xh] at hint
      exact (hint.trans (mul_le_mul_of_nonneg_right ((sub_le_sub_left (hxc_xm.trans hxm_xp) xh).trans hlen_mid) hCwR0)).trans hwingR_small
    have htot : ∫ x in Ioc xc xh, E x * f x * |χv x| ≤ 6 * P * stripSupFn P M χu χv + 1 / 24 := by
      linarith only [hsp, hcenter, hwing_L, hwing_R]
    have hmul := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ 12 * gwNu a ν 1)
    linarith only [hmul]
  have hLHS_mid : |∫ x in Ioc xc xh, (gwNu a ν x - r * gw a x) * (E x * χu x + E x * f x * χv x)| ≤
      (24 * √(K_cut * a) + 72) * gwNu a ν 1 * (P * y0FnNorm a P M E χu χv) + (1 / 2) * gwNu a ν 1 := by
    have hy0_eq : P * y0FnNorm a P M E χu χv =
        P * stripSupFn P M χu χv + P * (a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * χu x)) := by
      unfold y0FnNorm; ring
    have h1 : 24 * √(K_cut * a) * gwNu a ν 1 * (P * (a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * χu x))) +
        72 * gwNu a ν 1 * (P * stripSupFn P M χu χv) ≤
        (24 * √(K_cut * a) + 72) * gwNu a ν 1 * (P * y0FnNorm a P M E χu χv) := by
      rw [hy0_eq]
      have hnn1 : 0 ≤ P * stripSupFn P M χu χv := mul_nonneg hP0.le (stripSupFn_nonneg _ _ _ _)
      have hnn2 : 0 ≤ P * (a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * χu x)) :=
        mul_nonneg hP0.le (mul_nonneg (Real.rpow_nonneg ha0.le _) (xNorm_nonneg _ _))
      have hsq_nn : 0 ≤ 24 * √(K_cut * a) * gwNu a ν 1 := by positivity
      nlinarith only [hnn1, hnn2, hsq_nn, hgw_nn]
    linarith only [hmid_step, hmid_u, hmid_v, h1]
  linarith only [habs_split, hLHS_cold, hLHS_hot, hLHS_mid]

end ThermoBlowup.Dyn.Final.S
