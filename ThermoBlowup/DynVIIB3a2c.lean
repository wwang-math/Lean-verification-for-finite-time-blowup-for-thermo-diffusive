/-
Copyright (c) 2026. All rights reserved.

# Track EVIIB (Part 3a2c): `#41 uc8:pinned` Helpers — Step 5b, Scales & Polynomials

`y0FnNorm` / `prepFnNorm` bounds (`pinned_y0_prep_bounds`, decomposed into focused sub-lemmas),
explicit threshold inequalities (`pinned_scale_bounds`), and constant-size dominating polynomials
(`pinned_polys_exist`).
-/
import ThermoBlowup.DynVIIB3a2a

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Dyn.VIIB.PinnedInternal

set_option maxHeartbeats 600000 in
private lemma pinned_y0_hot_helpers {a P H K ch Cf cf ηh Htarget Np_val A0 cj NX_val : ℝ}
    {E f u u1 v v1 FaU : ℝ → ℝ}
    (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P)
    (hH_le : H ≤ Htarget) (hH0 : 0 ≤ H) (hK20 : 20 ≤ K)
    (hch : 0 < ch) (hCf : 0 < Cf) (hcf : 0 < cf)
    (hA0_nn : 0 ≤ A0)
    (hlogP10 : 10 ≤ Real.log P) (hlogPa : Real.log P ≤ a) (hηh_logP : |ηh| ≤ Real.log P)
    (hxZ_1 : 1 ≤ cutPoint K P)
    (hK_cf : 2 * (Htarget + 12) / cf + 2 ≤ K)
    (hCη_P14 : 6 * Cf * Real.exp (cf * |ηh|) ≤ P ^ (1 / 4 : ℝ))
    (hch_inv_P14 : ch⁻¹ ≤ P ^ (1 / 4 : ℝ))
    (hPa3 : Real.exp (a / 3) ≤ P)
    (hexp_dom : Real.exp (-(cf * Real.exp (a / 3))) ≤ Real.exp (-(a * (Htarget + 12))))
    (hH1_hi : P * gw a 1 ≤ Np_val)
    (hEf_pos : ∀ x ≥ 0, 0 < f x ∧ 0 < E x)
    (hEf_hot : ∀ x ≥ cutPoint K P, E x * f x ≤ P ^ (-6 : ℝ))
    (hH3a_f : ∀ x ≥ 0, ηh ≤ etaCoord P x → x ≤ 2 → f x ≤ Cf * Real.exp (-(cf * (etaCoord P x - ηh))))
    (hH3b_E : ∀ x ≥ 2, ch * P ^ 2 * (1 + x) ^ (-2 : ℝ) ≤ E x ∧ E x * f x ≤ Real.exp (-(cf * P)) * (1 + x)⁻¹)
    (hhot_FaU : ∀ x ≥ cutPoint K P, |FaU x| ≤ 5 * P * f x)
    (hu_d : ∀ x, HasDerivAt u (u1 x) x) (hv_d : ∀ x, HasDerivAt v (v1 x) x)
    (pu : PolyGrowth u)
    (hx2_uv : x2Norm a u v ≤ NX_val * √P * |cj|)
    (hcold_val : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P), |u x| + |v x| ≤ 2 * A0)
    (hstrip_val : ∀ x ∈ Icc (cutPoint (-K) P) (cutPoint K P), |u x| + |v x| ≤ A0)
    (hhot_v : ∀ x ≥ cutPoint K P, |v x| ≤ 12 * A0 * (1 + x)) :
    (∀ x ≥ cutPoint K P, E x * FaU x ^ 2 ≤ 25 * P ^ (-10 : ℝ) * (1 + x) ^ 2) ∧
    (∫ x in Ioi (cutPoint K P), (1 + x) ^ 2 * gw a x ≤ 8 * Np_val / P) ∧
    (∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x ≤ (NX_val * √P * |cj|) ^ 2) := by
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hP0 : 0 < P := by linarith only [hP1]
  have hlogP0 : 0 < Real.log P := by linarith only [hlogP10]
  have hu_c : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu_d x).continuousAt
  have huc : ContinuousOn u (Ici 0) := hu_c.continuousOn
  set xc := cutPoint (-K) P
  set xZ := cutPoint K P
  have hf_hot : ∀ x ≥ xZ, f x ≤ P ^ (-6 : ℝ) * (1 + x) := by
    intro x hx
    have hx1 : 1 ≤ x := hxZ_1.trans hx
    by_cases hx2 : x ≤ 2
    · have hη_ge : K * Real.log P ≤ etaCoord P x := by
        unfold etaCoord; unfold xZ cutPoint at hx
        have := (div_le_iff₀ hP0).mp (show (K * Real.log P - innerC0) / P ≤ x - 1 by linarith only [hx])
        linarith only [this]
      have hηh_le : ηh ≤ etaCoord P x := by
        have h1 : Real.log P ≤ K * Real.log P := by nlinarith only [hK20, hlogP0]
        linarith only [(abs_le.mp hηh_logP).2, h1, hη_ge]
      have hf3 := hH3a_f x (by linarith only [hx1]) hηh_le hx2
      have hpow : Real.exp (-(cf * (etaCoord P x - ηh))) ≤ Real.exp (cf * |ηh|) * P ^ (-10 : ℝ) := by
        have h1 : 10 ≤ cf * K := by
          have hm := mul_le_mul_of_nonneg_left hK_cf hcf.le
          have e : cf * (2 * (Htarget + 12) / cf + 2) = 2 * (Htarget + 12) + 2 * cf := by field_simp [hcf.ne']
          have hHt0 : 0 ≤ Htarget := le_trans hH0 hH_le
          linarith only [hm, e, hcf, hHt0]
        have h2 : 10 * Real.log P ≤ cf * etaCoord P x :=
          (mul_le_mul_of_nonneg_right h1 hlogP0.le).trans (by
            have := mul_le_mul_of_nonneg_left hη_ge hcf.le; linarith only [this])
        have h3 : cf * ηh ≤ cf * |ηh| := mul_le_mul_of_nonneg_left (le_abs_self ηh) hcf.le
        rw [Real.rpow_def_of_pos hP0, ← Real.exp_add, Real.exp_le_exp]
        linarith only [h2, h3]
      have hCf_P14 : Cf * Real.exp (cf * |ηh|) ≤ P ^ (1 : ℝ) := by
        have h1 : P ^ (1 / 4 : ℝ) ≤ P ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
        have hnn : 0 ≤ Cf * Real.exp (cf * |ηh|) := by positivity
        linarith only [hCη_P14, h1, hnn]
      have hf_P9 : f x ≤ P ^ (-9 : ℝ) := by
        calc f x ≤ Cf * (Real.exp (cf * |ηh|) * P ^ (-10 : ℝ)) :=
              hf3.trans (mul_le_mul_of_nonneg_left hpow hCf.le)
          _ = (Cf * Real.exp (cf * |ηh|)) * P ^ (-10 : ℝ) := by ring
          _ ≤ P ^ (1 : ℝ) * P ^ (-10 : ℝ) := mul_le_mul_of_nonneg_right hCf_P14 (Real.rpow_nonneg hP0.le _)
          _ = P ^ (-9 : ℝ) := by rw [← Real.rpow_add hP0]; norm_num
      have hP96 : P ^ (-9 : ℝ) ≤ P ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
      exact (hf_P9.trans hP96).trans (le_mul_of_one_le_right (Real.rpow_nonneg hP0.le _) (by linarith only [hx1]))
    · push Not at hx2
      obtain ⟨hElo, hEf3b⟩ := hH3b_E x hx2.le
      have hEpos := (hEf_pos x (by linarith only [hx1])).2
      have h1 : f x = (E x * f x) / E x := by field_simp [hEpos.ne']
      rw [h1]
      have h2 : (E x * f x) / E x ≤ (Real.exp (-(cf * P)) * (1 + x)⁻¹) / (ch * P ^ 2 * (1 + x) ^ (-2 : ℝ)) :=
        div_le_div₀ (by positivity) hEf3b (by positivity) hElo
      have hsimp : (Real.exp (-(cf * P)) * (1 + x)⁻¹) / (ch * P ^ 2 * (1 + x) ^ (-2 : ℝ)) =
          (ch⁻¹ * Real.exp (-(cf * P)) / P ^ 2) * (1 + x) := by
        have hx10 : 0 < 1 + x := by linarith only [hx1]
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hx10.le, Real.rpow_natCast]
        field_simp [hch.ne', hP0.ne', hx10.ne']
      rw [hsimp] at h2
      have hcoef : ch⁻¹ * Real.exp (-(cf * P)) / P ^ 2 ≤ P ^ (-6 : ℝ) := by
        have he1 : Real.exp (-(cf * P)) ≤ Real.exp (-(a * (Htarget + 12))) :=
          (Real.exp_le_exp.mpr (by nlinarith only [hcf, hPa3])).trans hexp_dom
        have he2 : Real.exp (-(a * (Htarget + 12))) ≤ P ^ (-12 : ℝ) := by
          rw [Real.rpow_def_of_pos hP0, Real.exp_le_exp]
          have h12 : 12 * Real.log P ≤ 12 * a := by linarith only [hlogPa]
          have hHt0 : 0 ≤ Htarget := le_trans hH0 hH_le
          nlinarith only [h12, hHt0, ha0]
        have hch1 : ch⁻¹ ≤ P ^ (1 : ℝ) := hch_inv_P14.trans (Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num))
        have h3 : ch⁻¹ * Real.exp (-(cf * P)) ≤ P ^ (-11 : ℝ) := by
          calc ch⁻¹ * Real.exp (-(cf * P)) ≤ P ^ (1 : ℝ) * P ^ (-12 : ℝ) :=
                mul_le_mul hch1 (he1.trans he2) (Real.exp_pos _).le (Real.rpow_nonneg hP0.le _)
            _ = P ^ (-11 : ℝ) := by rw [← Real.rpow_add hP0]; norm_num
        have h4 : P ^ (-11 : ℝ) / P ^ 2 ≤ P ^ (-6 : ℝ) := by
          rw [div_le_iff₀ (show 0 < P ^ 2 by positivity), show P ^ 2 = P ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hP0]
          exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
        exact (div_le_div_of_nonneg_right h3 (sq_nonneg P)).trans h4
      exact h2.trans (mul_le_mul_of_nonneg_right hcoef (by linarith only [hx1]))
  have hEFa_hot : ∀ x ≥ xZ, E x * FaU x ^ 2 ≤ 25 * P ^ (-10 : ℝ) * (1 + x) ^ 2 := by
    intro x hx
    have hx1 : 1 ≤ x := hxZ_1.trans hx
    have hx0 : 0 ≤ x := by linarith only [hx1]
    have hFa2 : FaU x ^ 2 ≤ 25 * P ^ 2 * f x ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hhot_FaU x hx) 2
      rw [sq_abs, mul_pow, mul_pow] at this; linarith only [this]
    have hEf2 : E x * f x ^ 2 ≤ P ^ (-12 : ℝ) * (1 + x) := by
      rw [sq, ← mul_assoc]
      calc E x * f x * f x ≤ P ^ (-6 : ℝ) * (P ^ (-6 : ℝ) * (1 + x)) :=
            mul_le_mul (hEf_hot x hx) (hf_hot x hx) (hEf_pos x hx0).1.le (Real.rpow_nonneg hP0.le _)
        _ = (P ^ (-6 : ℝ) * P ^ (-6 : ℝ)) * (1 + x) := by ring
        _ = P ^ (-12 : ℝ) * (1 + x) := by rw [← Real.rpow_add hP0]; norm_num
    have h1x : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [hx1]
    calc E x * FaU x ^ 2 ≤ E x * (25 * P ^ 2 * f x ^ 2) := mul_le_mul_of_nonneg_left hFa2 (hEf_pos x hx0).2.le
      _ = 25 * P ^ 2 * (E x * f x ^ 2) := by ring
      _ ≤ 25 * P ^ 2 * (P ^ (-12 : ℝ) * (1 + x)) := mul_le_mul_of_nonneg_left hEf2 (by positivity)
      _ = 25 * (P ^ (2 : ℝ) * P ^ (-12 : ℝ)) * (1 + x) := by norm_cast; ring
      _ = 25 * P ^ (-10 : ℝ) * (1 + x) := by rw [← Real.rpow_add hP0]; norm_num
      _ ≤ 25 * P ^ (-10 : ℝ) * (1 + x) ^ 2 := mul_le_mul_of_nonneg_left h1x (by positivity)
  have htail2 : ∫ x in Ioi xZ, (1 + x) ^ 2 * gw a x ≤ 8 * Np_val / P := by
    have hsub : ∫ x in Ioi xZ, (1 + x) ^ 2 * gw a x ≤ ∫ x in Ioi (1 : ℝ), (1 + x) ^ 2 * gw a x :=
      setIntegral_mono_set
        ((((PolyGrowth.const 1 |>.add PolyGrowth.id').pow 2).integrableOn ha0
          ((continuousOn_const.add continuousOn_id).pow 2)).mono_set (Ioi_subset_Ioi zero_le_one))
        (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (gw_pos a x).le)
        (Eventually.of_forall (Ioi_subset_Ioi hxZ_1))
    have htail := gaussian_poly_tail_bound (a := a) (R := 1) (k := 2) (by norm_num; linarith only [ha5]) le_rfl
    have hgw1 : gw a 1 ≤ Np_val / P := (le_div_iff₀ hP0).mpr (by linarith only [hH1_hi])
    have h8 : (2 : ℝ) ^ (2 + 1) * (1 : ℝ) ^ 2 * gw a 1 ≤ 8 * Np_val / P := by
      have h1 := mul_le_mul_of_nonneg_left hgw1 (by norm_num : (0 : ℝ) ≤ 8)
      have e1 : (2 : ℝ) ^ (2 + 1) * (1 : ℝ) ^ 2 * gw a 1 = 8 * gw a 1 := by ring
      have e2 : 8 * (Np_val / P) = 8 * Np_val / P := by ring
      linarith only [h1, e1, e2]
    exact hsub.trans (htail.trans h8)
  have hi_u2 : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) :=
    (pu.pow 2).integrableOn ha0 (huc.pow 2)
  have hu2_int : ∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x ≤ (NX_val * √P * |cj|) ^ 2 := by
    have hv_c : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv_d x).continuousAt
    have pv : PolyGrowth v := ⟨max (2 * A0) (12 * A0), 1, fun x hx => by
      rw [pow_one]
      by_cases h1 : x ≤ xc
      · exact (le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hcold_val x ⟨hx, h1⟩)).trans
          (le_mul_of_one_le_right (by positivity) (by linarith only [hx]) |>.trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hx])))
      · push Not at h1
        by_cases h2 : x ≤ xZ
        · exact (le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hstrip_val x ⟨h1.le, h2⟩)).trans
            (by
              have : A0 ≤ max (2 * A0) (12 * A0) := le_trans (by linarith only [hA0_nn]) (le_max_left _ _)
              exact this.trans (le_mul_of_one_le_right (by positivity) (by linarith only [hx])))
        · push Not at h2
          exact (hhot_v x h2.le).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith only [hx]))⟩
    have hle : ∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x ≤ ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x :=
      setIntegral_mono_on hi_u2
        (((pu.pow 2).add (pv.pow 2)).integrableOn ha0 ((huc.pow 2).add (hv_c.continuousOn.pow 2)))
        measurableSet_Ioi fun x _ => mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (gw_pos a x).le
    have hsq := pow_le_pow_left₀ (x2Norm_nonneg a u v) hx2_uv 2
    unfold x2Norm at hsq
    rw [Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (by positivity) (gw_pos a x).le)] at hsq
    exact hle.trans hsq
  exact ⟨hEFa_hot, htail2, hu2_int⟩

set_option maxHeartbeats 600000 in
private lemma pinned_y0_chi_bound {a P M K Cf Np_val ϖj A0 cj Cstrip NX_val NY0_val : ℝ}
    {E f u u1 v FaU FaV : ℝ → ℝ}
    (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P)
    (hM0 : 0 < M) (hM_le_K : M ≤ K) (hK20 : 20 ≤ K)
    (hCf : 0 < Cf) (hNp_pos : 0 < Np_val)
    (hϖj_ge1 : 1 ≤ ϖj) (hcj_pos : 0 < |cj|) (hA0_4P : A0 ≤ 4 * P * |cj|)
    (hCstrip_nn : 0 ≤ Cstrip)
    (hlogP10 : 10 ≤ Real.log P) (hlogPa : Real.log P ≤ a)
    (hxc_pos : 0 < cutPoint (-K) P) (hxc_le1 : cutPoint (-K) P ≤ 1)
    (hxZ_1 : 1 ≤ cutPoint K P)
    (hNp_P14 : Np_val ≤ P ^ (1 / 4 : ℝ))
    (hgw_xc : gw a (cutPoint (-K) P) ≤ 3 * Np_val / P)
    (hcold_E_small : Cf * P ^ (4 - K) * (2 * NX_val ^ 2 + 2 * Np_val ^ 2 + 1) ≤ 1)
    (hNY0_ge : Cstrip + 7 * (K * a * Np_val + 1) * (Cstrip + 1) ≤ NY0_val)
    (hEc : ContinuousOn E (Ici 0)) (hFaUc : ContinuousOn FaU (Ici 0))
    (hEf_pos : ∀ x ≥ 0, 0 < f x ∧ 0 < E x)
    (hE_global : ∀ x ≥ 0, E x ≤ 6 * P ^ 2)
    (hH4 : ∀ x ∈ Icc 0 (cutPoint (-K) P), E x ≤ Cf * P ^ 2 * Real.exp (-(K * Real.log P)))
    (hH9_Fa : ∀ x ≥ 0, |FaU x| + |FaV x| ≤ Np_val * P * (1 + x))
    (hu_d : ∀ x, HasDerivAt u (u1 x) x)
    (pu : PolyGrowth u) (pE : PolyGrowth E)
    (hchi_strip : ∀ x ∈ Icc (cutPoint (-K) P) (cutPoint K P),
      |u x - cj * FaU x| ≤ Cstrip * ϖj * |cj| ∧ |v x - cj * FaV x| ≤ Cstrip * ϖj * |cj|)
    (hhot_u : ∀ x ≥ cutPoint K P, |u x| ≤ P ^ (-5 : ℝ) * A0 * (1 + x))
    (hEFa_hot : ∀ x ≥ cutPoint K P, E x * FaU x ^ 2 ≤ 25 * P ^ (-10 : ℝ) * (1 + x) ^ 2)
    (htail2 : ∫ x in Ioi (cutPoint K P), (1 + x) ^ 2 * gw a x ≤ 8 * Np_val / P)
    (hu2_int : ∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x ≤ (NX_val * √P * |cj|) ^ 2) :
    y0FnNorm a P M E (fun x => u x - cj * FaU x) (fun x => v x - cj * FaV x) ≤ NY0_val * ϖj * |cj| := by
  have ha0 : 0 < a := by linarith only [ha5]
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hP0 : 0 < P := by linarith only [hP1]
  have hlogP0 : 0 < Real.log P := by linarith only [hlogP10]
  have hu_c : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu_d x).continuousAt
  have huc : ContinuousOn u (Ici 0) := hu_c.continuousOn
  set xc := cutPoint (-K) P
  set xZ := cutPoint K P
  have hstrip_sub : ∀ x ∈ stripSet P M, x ∈ Icc xc xZ := fun x hx => by
    have hη : |etaCoord P x| ≤ K * Real.log P := hx.2.trans (mul_le_mul_of_nonneg_right hM_le_K hlogP0.le)
    rw [abs_le] at hη
    unfold xc xZ cutPoint; unfold etaCoord at hη
    constructor
    · have := (div_le_iff₀ hP0).mpr (show -K * Real.log P - innerC0 ≤ (x - 1) * P by linarith only [hη.1])
      linarith only [this]
    · have := (le_div_iff₀ hP0).mpr (show (x - 1) * P ≤ K * Real.log P - innerC0 by linarith only [hη.2])
      linarith only [this]
  have hstrip_ne : (stripSet P M).Nonempty := by
    refine ⟨cutPoint 0 P, ?_, ?_⟩
    · exact le_trans hxc_pos.le (cutPoint_mono hP1 (by linarith only [hK20]))
    · unfold etaCoord cutPoint
      have e : innerC0 + P * (1 + (0 * Real.log P - innerC0) / P - 1) = 0 := by field_simp [hP0.ne']; ring
      rw [e, abs_zero]; positivity
  have pFaU : PolyGrowth FaU := ⟨Np_val * P, 1, fun x hx => by
    rw [pow_one]; exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hH9_Fa x hx)⟩
  have ha14 : a ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
  have hlen : xZ - xc ≤ 2 * K * a / P := by
    unfold xZ xc cutPoint
    have e : 1 + (K * Real.log P - innerC0) / P - (1 + (-K * Real.log P - innerC0) / P) =
        2 * K * Real.log P / P := by ring
    rw [e]; exact div_le_div_of_nonneg_right (by nlinarith only [hK20, hlogPa]) hP0.le
  have hi_u2 : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) :=
    (pu.pow 2).integrableOn ha0 (huc.pow 2)
  have hY0_chi : y0FnNorm a P M E (fun x => u x - cj * FaU x) (fun x => v x - cj * FaV x) ≤
      NY0_val * ϖj * |cj| := by
    unfold y0FnNorm
    have hsup : stripSupFn P M (fun x => u x - cj * FaU x) (fun x => v x - cj * FaV x) ≤
        Cstrip * ϖj * |cj| := by
      unfold stripSupFn
      refine csSup_le (hstrip_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hm := hchi_strip x (hstrip_sub x hx)
      exact max_le hm.1 hm.2
    have hEchi_int : ∫ x in Ioi (0 : ℝ), (√(E x) * (u x - cj * FaU x)) ^ 2 * gw a x ≤
        ((7 * (K * a * Np_val + 1) * (Cstrip + 1)) * ϖj * |cj|) ^ 2 := by
      have hEq : ∫ x in Ioi (0 : ℝ), (√(E x) * (u x - cj * FaU x)) ^ 2 * gw a x =
          ∫ x in Ioi (0 : ℝ), E x * (u x - cj * FaU x) ^ 2 * gw a x :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx => by
          rw [mul_pow, Real.sq_sqrt (hEf_pos x (mem_Ioi.mp hx).le).2.le]
      rw [hEq]
      have hi : IntegrableOn (fun x => E x * (u x - cj * FaU x) ^ 2 * gw a x) (Ioi 0) :=
        (pE.mul ((pu.sub (pFaU.const_mul cj)).pow 2)).integrableOn ha0
          (hEc.mul ((huc.sub (continuousOn_const.mul hFaUc)).pow 2))
      have hi_xc := hi.mono_set (Ioi_subset_Ioi hxc_pos.le)
      have hi_xZ := hi.mono_set (Ioi_subset_Ioi (by linarith only [hxZ_1]))
      have hsp1 := intervalIntegral.integral_interval_add_Ioi hi hi_xc
      have hsp2 := intervalIntegral.integral_interval_add_Ioi hi_xc hi_xZ
      have hp1 : ∫ x in (0 : ℝ)..xc, E x * (u x - cj * FaU x) ^ 2 * gw a x ≤ 4 * |cj| ^ 2 := by
        have hExp : Real.exp (-(K * Real.log P)) = P ^ (-K) := by rw [Real.rpow_def_of_pos hP0]; congr 1; ring
        have hpt : ∀ x ∈ Icc (0 : ℝ) xc, E x * (u x - cj * FaU x) ^ 2 * gw a x ≤
            (Cf * P ^ (2 - K)) * (2 * u x ^ 2 * gw a x + 8 * Np_val ^ 2 * P ^ 2 * |cj| ^ 2) := fun x hx => by
          have hE4 := hH4 x hx; rw [hExp] at hE4
          have hE_p : E x ≤ Cf * P ^ (2 - K) := by
            have h1 : P ^ (2 : ℝ) * P ^ (-K) = P ^ (2 - K) := by rw [← Real.rpow_add hP0, sub_eq_add_neg]
            calc E x ≤ Cf * (P ^ (2 : ℝ) * P ^ (-K)) := by
                  rw [show P ^ (2 : ℝ) = P ^ 2 by norm_cast]; linarith only [hE4]
              _ = Cf * P ^ (2 - K) := by rw [h1]
          have hsq : (u x - cj * FaU x) ^ 2 ≤ 2 * u x ^ 2 + 2 * |cj| ^ 2 * FaU x ^ 2 := by
            rw [sq_abs]; nlinarith only [sq_nonneg (u x + cj * FaU x)]
          have hFa1 : |FaU x| ≤ 2 * Np_val * P := by
            have h1 := le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hH9_Fa x hx.1)
            have hx2 : 1 + x ≤ 2 := by linarith only [hx.2, hxc_le1]
            have := mul_le_mul_of_nonneg_left hx2 (show 0 ≤ Np_val * P by positivity)
            linarith only [h1, this]
          have hFa2 : FaU x ^ 2 ≤ 4 * Np_val ^ 2 * P ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) hFa1 2; rw [sq_abs] at this; linarith only [this]
          have hgw1 : gw a x ≤ 1 := by unfold gw; exact Real.exp_le_one_iff.mpr (by nlinarith only [ha0, sq_nonneg x])
          have hterm : (2 * u x ^ 2 + 2 * |cj| ^ 2 * FaU x ^ 2) * gw a x ≤
              2 * u x ^ 2 * gw a x + 8 * Np_val ^ 2 * P ^ 2 * |cj| ^ 2 := by
            have h1 : 2 * |cj| ^ 2 * FaU x ^ 2 * gw a x ≤ 2 * |cj| ^ 2 * (4 * Np_val ^ 2 * P ^ 2) := by
              have h1a := mul_le_of_le_one_right (show 0 ≤ 2 * |cj| ^ 2 * FaU x ^ 2 by positivity) hgw1
              have h1b := mul_le_mul_of_nonneg_left hFa2 (show 0 ≤ 2 * |cj| ^ 2 by positivity)
              linarith only [h1a, h1b]
            linarith only [h1]
          calc E x * (u x - cj * FaU x) ^ 2 * gw a x
              = E x * ((u x - cj * FaU x) ^ 2 * gw a x) := by ring
            _ ≤ (Cf * P ^ (2 - K)) * (2 * u x ^ 2 * gw a x + 8 * Np_val ^ 2 * P ^ 2 * |cj| ^ 2) :=
                mul_le_mul hE_p ((mul_le_mul_of_nonneg_right hsq (gw_pos a x).le).trans hterm)
                  (mul_nonneg (sq_nonneg _) (gw_pos a x).le) (by positivity)
        have hi_l : IntervalIntegrable (fun x => E x * (u x - cj * FaU x) ^ 2 * gw a x) volume 0 xc :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hxc_pos.le).mpr (hi.mono_set Ioc_subset_Ioi_self)
        have hi_u_xc : IntervalIntegrable (fun x => 2 * (u x ^ 2 * gw a x)) volume 0 xc :=
          (((hu_c.pow 2).mul (continuous_gw a)).const_mul 2).intervalIntegrable 0 xc
        have hi_r : IntervalIntegrable (fun x => (Cf * P ^ (2 - K)) * (2 * (u x ^ 2 * gw a x) + 8 * Np_val ^ 2 * P ^ 2 * |cj| ^ 2)) volume 0 xc :=
          (hi_u_xc.add intervalIntegrable_const).const_mul _
        have hmono := intervalIntegral.integral_mono_on hxc_pos.le hi_l hi_r fun x hx => by
          have h := hpt x hx; linarith only [h]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi_u_xc intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
        have hu_sub : ∫ x in (0 : ℝ)..xc, u x ^ 2 * gw a x ≤ (NX_val * √P * |cj|) ^ 2 := by
          rw [intervalIntegral.integral_of_le hxc_pos.le]
          exact (setIntegral_mono_set hi_u2 (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (gw_pos a x).le)
            (Eventually.of_forall Ioc_subset_Ioi_self)).trans hu2_int
        have hP2K : P ^ (2 - K) * P ^ 2 = P ^ (4 - K) := by
          rw [show P ^ 2 = P ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hP0]; congr 1; ring
        have hP12 : P ≤ P ^ 2 := by nlinarith only [hP1]
        have hsum_in : 2 * (∫ x in (0 : ℝ)..xc, u x ^ 2 * gw a x) + xc * (8 * Np_val ^ 2 * P ^ 2 * |cj| ^ 2) ≤
            4 * (2 * NX_val ^ 2 + 2 * Np_val ^ 2 + 1) * P ^ 2 * |cj| ^ 2 := by
          have h1 : (NX_val * √P * |cj|) ^ 2 ≤ NX_val ^ 2 * P ^ 2 * |cj| ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hP0.le]
            have := mul_le_mul_of_nonneg_left hP12 (sq_nonneg NX_val)
            have := mul_le_mul_of_nonneg_right this (sq_nonneg |cj|)
            linarith only [this]
          have h2 : xc * (8 * Np_val ^ 2 * P ^ 2 * |cj| ^ 2) ≤ 8 * Np_val ^ 2 * P ^ 2 * |cj| ^ 2 :=
            mul_le_of_le_one_left (by positivity) hxc_le1
          have hnn : 0 ≤ P ^ 2 * |cj| ^ 2 := by positivity
          have hnn2 : 0 ≤ NX_val ^ 2 * P ^ 2 * |cj| ^ 2 := by positivity
          linarith only [hu_sub, h1, h2, hnn, hnn2]
        have hfin : (Cf * P ^ (2 - K)) * (4 * (2 * NX_val ^ 2 + 2 * Np_val ^ 2 + 1) * P ^ 2 * |cj| ^ 2) ≤ 4 * |cj| ^ 2 := by
          have heq : (Cf * P ^ (2 - K)) * (4 * (2 * NX_val ^ 2 + 2 * Np_val ^ 2 + 1) * P ^ 2 * |cj| ^ 2) =
              4 * (Cf * (P ^ (2 - K) * P ^ 2) * (2 * NX_val ^ 2 + 2 * Np_val ^ 2 + 1)) * |cj| ^ 2 := by ring
          rw [heq, hP2K]
          have := mul_le_mul_of_nonneg_right hcold_E_small (show 0 ≤ 4 * |cj| ^ 2 by positivity)
          linarith only [this]
        exact (hmono.trans (mul_le_mul_of_nonneg_left hsum_in (by positivity))).trans hfin
      have hp2 : ∫ x in xc..xZ, E x * (u x - cj * FaU x) ^ 2 * gw a x ≤
          36 * K * a * Np_val * Cstrip ^ 2 * ϖj ^ 2 * |cj| ^ 2 := by
        have hpt : ∀ x ∈ Icc xc xZ, E x * (u x - cj * FaU x) ^ 2 * gw a x ≤
            (6 * P ^ 2) * (Cstrip * ϖj * |cj|) ^ 2 * (3 * Np_val / P) := fun x hx => by
          have hx0 : 0 ≤ x := le_trans hxc_pos.le hx.1
          have hsq : (u x - cj * FaU x) ^ 2 ≤ (Cstrip * ϖj * |cj|) ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) (hchi_strip x hx).1 2; rwa [sq_abs] at this
          have hgw_le : gw a x ≤ gw a xc := by
            unfold gw; apply Real.exp_le_exp.mpr
            have hxc2 : xc ^ 2 ≤ x ^ 2 := by nlinarith only [hxc_pos, hx.1]
            nlinarith only [ha0, hxc2]
          have hgw : gw a x ≤ 3 * Np_val / P := hgw_le.trans hgw_xc
          exact mul_le_mul (mul_le_mul (hE_global x hx0) hsq (sq_nonneg _) (by positivity)) hgw (gw_pos a x).le (by positivity)
        have hi_c : IntervalIntegrable (fun x => E x * (u x - cj * FaU x) ^ 2 * gw a x) volume xc xZ :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only [hxc_le1, hxZ_1])).mpr
            (hi.mono_set fun t ht => lt_of_le_of_lt hxc_pos.le ht.1)
        have hmono : ∫ x in xc..xZ, E x * (u x - cj * FaU x) ^ 2 * gw a x ≤
            ∫ x in xc..xZ, ((6 * P ^ 2) * (Cstrip * ϖj * |cj|) ^ 2 * (3 * Np_val / P) : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith only [hxc_le1, hxZ_1]) hi_c intervalIntegrable_const hpt
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hmul := mul_le_mul_of_nonneg_right hlen (show 0 ≤ (6 * P ^ 2) * (Cstrip * ϖj * |cj|) ^ 2 * (3 * Np_val / P) by positivity)
        have heq : (2 * K * a / P) * ((6 * P ^ 2) * (Cstrip * ϖj * |cj|) ^ 2 * (3 * Np_val / P)) =
            36 * K * a * Np_val * Cstrip ^ 2 * ϖj ^ 2 * |cj| ^ 2 := by field_simp [hP0.ne']; ring
        linarith only [hmono, hmul, heq]
      have hp3 : ∫ x in Ioi xZ, E x * (u x - cj * FaU x) ^ 2 * gw a x ≤ |cj| ^ 2 := by
        have hpt : ∀ x ∈ Ioi xZ, E x * (u x - cj * FaU x) ^ 2 * gw a x ≤
            (250 * P ^ (-6 : ℝ) * |cj| ^ 2) * ((1 + x) ^ 2 * gw a x) := fun x hx => by
          have hx' : xZ ≤ x := (mem_Ioi.mp hx).le
          have hx0 : 0 ≤ x := by linarith only [hxZ_1, hx']
          have hsq : (u x - cj * FaU x) ^ 2 ≤ 2 * u x ^ 2 + 2 * |cj| ^ 2 * FaU x ^ 2 := by
            rw [sq_abs]; nlinarith only [sq_nonneg (u x + cj * FaU x)]
          have hu2 : u x ^ 2 ≤ 16 * P ^ (-8 : ℝ) * |cj| ^ 2 * (1 + x) ^ 2 := by
            have hu1 : |u x| ≤ 4 * P ^ (-4 : ℝ) * |cj| * (1 + x) := by
              have h1 := (hhot_u x hx').trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hA0_4P (Real.rpow_nonneg hP0.le _)) (by linarith only [hx0]))
              have hP51 : P ^ (-5 : ℝ) * P = P ^ (-4 : ℝ) := by
                rw [show P ^ (-5 : ℝ) * P = P ^ (-5 : ℝ) * P ^ (1 : ℝ) by rw [Real.rpow_one], ← Real.rpow_add hP0]; norm_num
              have e : P ^ (-5 : ℝ) * (4 * P * |cj|) * (1 + x) = 4 * (P ^ (-5 : ℝ) * P) * |cj| * (1 + x) := by ring
              rw [e, hP51] at h1; exact h1
            have h2 := pow_le_pow_left₀ (abs_nonneg _) hu1 2
            rw [sq_abs] at h2
            have heq : (4 * P ^ (-4 : ℝ) * |cj| * (1 + x)) ^ 2 = 16 * P ^ (-8 : ℝ) * |cj| ^ 2 * (1 + x) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast (P ^ (-4 : ℝ)) 2, ← Real.rpow_mul hP0.le]
              norm_num
            linarith only [h2, heq]
          have hEu2 : E x * (2 * u x ^ 2) ≤ 192 * P ^ (-6 : ℝ) * |cj| ^ 2 * (1 + x) ^ 2 := by
            have h1 := mul_le_mul (hE_global x hx0) (mul_le_mul_of_nonneg_left hu2 (by norm_num : (0 : ℝ) ≤ 2))
              (by positivity) (by positivity)
            have hP28 : P ^ 2 * P ^ (-8 : ℝ) = P ^ (-6 : ℝ) := by
              rw [show P ^ 2 = P ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hP0]; norm_num
            have e : 6 * P ^ 2 * (2 * (16 * P ^ (-8 : ℝ) * |cj| ^ 2 * (1 + x) ^ 2)) =
                192 * (P ^ 2 * P ^ (-8 : ℝ)) * |cj| ^ 2 * (1 + x) ^ 2 := by ring
            rw [e, hP28] at h1; exact h1
          have hEFa2 : E x * (2 * |cj| ^ 2 * FaU x ^ 2) ≤ 50 * P ^ (-6 : ℝ) * |cj| ^ 2 * (1 + x) ^ 2 := by
            have hP106 : P ^ (-10 : ℝ) ≤ P ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
            have h1 := mul_le_mul_of_nonneg_left (hEFa_hot x hx') (show 0 ≤ 2 * |cj| ^ 2 by positivity)
            have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP106 (by norm_num : (0 : ℝ) ≤ 50))
              (show 0 ≤ |cj| ^ 2 * (1 + x) ^ 2 by positivity)
            linarith only [h1, h2]
          have hEcomb : E x * (u x - cj * FaU x) ^ 2 ≤ 250 * P ^ (-6 : ℝ) * |cj| ^ 2 * (1 + x) ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left hsq (hEf_pos x hx0).2.le
            have hnn : 0 ≤ P ^ (-6 : ℝ) * |cj| ^ 2 * (1 + x) ^ 2 := by positivity
            linarith only [h1, hEu2, hEFa2, hnn]
          have hmul := mul_le_mul_of_nonneg_right hEcomb (gw_pos a x).le
          linarith only [hmul]
        have hi2 : IntegrableOn (fun x => (250 * P ^ (-6 : ℝ) * |cj| ^ 2) * ((1 + x) ^ 2 * gw a x)) (Ioi xZ) :=
          (((PolyGrowth.const 1 |>.add PolyGrowth.id').pow 2).integrableOn ha0
            ((continuousOn_const.add continuousOn_id).pow 2)).mono_set (Ioi_subset_Ioi (by linarith only [hxZ_1])) |>.const_mul _
        have hmono := setIntegral_mono_on hi_xZ hi2 measurableSet_Ioi hpt
        rw [integral_const_mul] at hmono
        have htot := hmono.trans (mul_le_mul_of_nonneg_left htail2 (by positivity))
        have hcoef : 250 * P ^ (-6 : ℝ) * (8 * Np_val / P) ≤ 1 := by
          have hP7 : P ^ (-6 : ℝ) * Np_val / P ≤ P ^ (-6 : ℝ) := by
            have hNpP : Np_val / P ≤ 1 := (div_le_one hP0).mpr (hNp_P14.trans (Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num) |>.trans_eq (Real.rpow_one P)))
            rw [mul_div_assoc]; exact mul_le_of_le_one_right (Real.rpow_nonneg hP0.le _) hNpP
          have hP6 : 2000 * P ^ (-6 : ℝ) ≤ 1 := by
            rw [show (-6 : ℝ) = -(6 : ℕ) by norm_num, Real.rpow_neg hP0.le, Real.rpow_natCast,
              show 2000 * (P ^ 6)⁻¹ = 2000 / P ^ 6 by ring, div_le_one (pow_pos hP0 6)]
            have : P ≤ P ^ 6 := by simpa only [pow_one] using pow_le_pow_right₀ hP1 (show 1 ≤ 6 by omega)
            linarith only [hP1e8, this]
          have e : 250 * P ^ (-6 : ℝ) * (8 * Np_val / P) = 2000 * (P ^ (-6 : ℝ) * Np_val / P) := by ring
          rw [e]; linarith only [mul_le_mul_of_nonneg_left hP7 (by norm_num : (0 : ℝ) ≤ 2000), hP6]
        have hfin := mul_le_mul_of_nonneg_right hcoef (sq_nonneg |cj|)
        linarith only [htot, hfin]
      have htot : ∫ x in Ioi (0 : ℝ), E x * (u x - cj * FaU x) ^ 2 * gw a x ≤
          (36 * K * a * Np_val * Cstrip ^ 2 + 5) * ϖj ^ 2 * |cj| ^ 2 := by
        have h5 : 5 * |cj| ^ 2 ≤ 5 * ϖj ^ 2 * |cj| ^ 2 := by
          have : 1 ≤ ϖj ^ 2 := by nlinarith only [hϖj_ge1]
          nlinarith only [this, sq_nonneg |cj|]
        linarith only [hsp1, hsp2, hp1, hp2, hp3, h5]
      have hsq_le : 36 * K * a * Np_val * Cstrip ^ 2 + 5 ≤ (7 * (K * a * Np_val + 1) * (Cstrip + 1)) ^ 2 := by
        have hK0 : 0 ≤ K := by linarith only [hK20]
        have hKaNp : 0 ≤ K * a * Np_val := by positivity
        have h1 : K * a * Np_val ≤ (K * a * Np_val + 1) ^ 2 := by nlinarith only [hKaNp]
        have h2 : Cstrip ^ 2 ≤ (Cstrip + 1) ^ 2 := by nlinarith only [hCstrip_nn]
        have h3 : 1 ≤ (K * a * Np_val + 1) ^ 2 * (Cstrip + 1) ^ 2 := by
          have ha' : 1 ≤ (K * a * Np_val + 1) ^ 2 := by nlinarith only [hKaNp]
          have hb' : 1 ≤ (Cstrip + 1) ^ 2 := by nlinarith only [hCstrip_nn]
          nlinarith only [ha', hb']
        have h4 := mul_le_mul h1 h2 (sq_nonneg Cstrip) (sq_nonneg _)
        have h5 : (7 * (K * a * Np_val + 1) * (Cstrip + 1)) ^ 2 = 49 * ((K * a * Np_val + 1) ^ 2 * (Cstrip + 1) ^ 2) := by ring
        linarith only [h3, h4, h5]
      exact htot.trans (by
        have := mul_le_mul_of_nonneg_right hsq_le (show 0 ≤ ϖj ^ 2 * |cj| ^ 2 by positivity)
        have e : (7 * (K * a * Np_val + 1) * (Cstrip + 1)) ^ 2 * (ϖj ^ 2 * |cj| ^ 2) =
            (7 * (K * a * Np_val + 1) * (Cstrip + 1) * ϖj * |cj|) ^ 2 := by ring
        linarith only [this, e])
    have hx_le : a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * (u x - cj * FaU x)) ≤
        7 * (K * a * Np_val + 1) * (Cstrip + 1) * ϖj * |cj| := by
      have h1 : xNorm a (fun x => √(E x) * (u x - cj * FaU x)) ≤
          7 * (K * a * Np_val + 1) * (Cstrip + 1) * ϖj * |cj| := by
        unfold xNorm
        exact (Real.sqrt_le_sqrt hEchi_int).trans (by
          have hK0 : 0 ≤ K := by linarith only [hK20]
          rw [Real.sqrt_sq (by positivity)])
      exact (mul_le_of_le_one_left (xNorm_nonneg _ _) ha14).trans h1
    have hNY := mul_le_mul_of_nonneg_right hNY0_ge (show 0 ≤ ϖj * |cj| by positivity)
    linarith only [hsup, hx_le, hNY]
  exact hY0_chi

set_option maxHeartbeats 600000 in
private lemma pinned_y0_Fa_and_prep {a P H Jsp Kin M K Cf Htarget Np_val ϖj A0 cj
    NX_val ND_val NFa_val Np1_val Np2_val : ℝ}
    {E f u u1 v v1 FaU FaV : ℝ → ℝ}
    (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P)
    (hH_le : H ≤ Htarget) (hH0 : 0 ≤ H) (hJsp1 : 1 ≤ Jsp)
    (hM0 : 0 < M) (hM_le_K : M ≤ K) (hK20 : 20 ≤ K)
    (hCf : 0 < Cf) (hNp_pos : 0 < Np_val)
    (hϖj_le_P : ϖj ≤ P)
    (hA0_nn : 0 ≤ A0) (hcj_pos : 0 < |cj|) (hA0_4P : A0 ≤ 4 * P * |cj|)
    (hND_nn : 0 ≤ ND_val)
    (hlogP10 : 10 ≤ Real.log P) (hlogPa : Real.log P ≤ a)
    (hxc_pos : 0 < cutPoint (-K) P) (hxc_le1 : cutPoint (-K) P ≤ 1)
    (hxZ_1 : 1 ≤ cutPoint K P) (hxKin_1 : 1 ≤ cutPoint Kin P)
    (hNp_P14 : Np_val ≤ P ^ (1 / 4 : ℝ))
    (hgw_xc : gw a (cutPoint (-K) P) ≤ 3 * Np_val / P)
    (hcold_E_small : Cf * P ^ (4 - K) * (2 * NX_val ^ 2 + 2 * Np_val ^ 2 + 1) ≤ 1)
    (hNFa_ge : 2 + 13 * (K * a * Np_val + 1) ≤ NFa_val)
    (hNp1_ge : NX_val + 212 ≤ Np1_val)
    (hNp2_ge : ND_val + 1000 * a + 15000 ≤ Np2_val)
    (hEc : ContinuousOn E (Ici 0)) (hFaUc : ContinuousOn FaU (Ici 0))
    (hEf_pos : ∀ x ≥ 0, 0 < f x ∧ 0 < E x)
    (hE_global : ∀ x ≥ 0, E x ≤ 6 * P ^ 2)
    (hH4 : ∀ x ∈ Icc 0 (cutPoint (-K) P), E x ≤ Cf * P ^ 2 * Real.exp (-(K * Real.log P)))
    (hH9_Fa : ∀ x ≥ 0, |FaU x| + |FaV x| ≤ Np_val * P * (1 + x))
    (hFa_strip : ∀ x ∈ Icc (cutPoint (-K) P) (cutPoint K P), |FaU x| ≤ 2 * P ∧ |FaV x| ≤ 2 * P)
    (hu_d : ∀ x, HasDerivAt u (u1 x) x) (hv_d : ∀ x, HasDerivAt v (v1 x) x)
    (pE : PolyGrowth E)
    (hx2_uv : x2Norm a u v ≤ NX_val * √P * |cj|)
    (hx2_dil : x2Norm a (dilOp u) (dilOp v) ≤ ND_val * P * |cj|)
    (hcold_val : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P), |u x| + |v x| ≤ 2 * A0)
    (hstrip_val : ∀ x ∈ Icc (cutPoint (-K) P) (cutPoint K P), |u x| + |v x| ≤ A0)
    (hhot_u : ∀ x ≥ cutPoint K P, |u x| ≤ P ^ (-5 : ℝ) * A0 * (1 + x))
    (hhot_v : ∀ x ≥ cutPoint K P, |v x| ≤ 12 * A0 * (1 + x))
    (hcold_deriv : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P), |u1 x| + |v1 x| ≤ 20 * a * ϖj * A0)
    (hstrip_deriv : ∀ x ∈ Icc (cutPoint (-K) P) (cutPoint K P), |u1 x| + |v1 x| ≤ 1000 * P * A0)
    (hhot_xu1 : ∀ x ≥ cutPoint K P, |x * u1 x| ≤ P ^ (-(Htarget + 2)) * A0 * (1 + x))
    (hhot_v1 : ∀ x ≥ cutPoint K P, |v1 x| ≤ 50 * A0 * (1 + x))
    (hKin_u : ∀ x ≥ cutPoint Kin P, |u x| ≤ P ^ (-(Htarget + 5)) * A0 * (1 + x))
    (hKin_xu1 : ∀ x ≥ cutPoint Kin P, |x * u1 x| ≤ P ^ (-(Htarget + 2)) * A0 * (1 + x))
    (hEFa_hot : ∀ x ≥ cutPoint K P, E x * FaU x ^ 2 ≤ 25 * P ^ (-10 : ℝ) * (1 + x) ^ 2)
    (htail2 : ∫ x in Ioi (cutPoint K P), (1 + x) ^ 2 * gw a x ≤ 8 * Np_val / P) :
    y0FnNorm a P M E FaU FaV ≤ NFa_val * P ∧
    prepFnNorm a P H Jsp Kin u v ≤ Np1_val * P * |cj| ∧
    prepFnNorm a P H Jsp Kin (dilOp u) (dilOp v) ≤ Np2_val * P ^ 2 * |cj| := by
  have ha0 : 0 < a := by linarith only [ha5]
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hP0 : 0 < P := by linarith only [hP1]
  have hlogP0 : 0 < Real.log P := by linarith only [hlogP10]
  have hdu : deriv u = u1 := funext fun x => (hu_d x).deriv
  have hdv : deriv v = v1 := funext fun x => (hv_d x).deriv
  set xc := cutPoint (-K) P
  set xZ := cutPoint K P
  have hstrip_sub : ∀ x ∈ stripSet P M, x ∈ Icc xc xZ := fun x hx => by
    have hη : |etaCoord P x| ≤ K * Real.log P := hx.2.trans (mul_le_mul_of_nonneg_right hM_le_K hlogP0.le)
    rw [abs_le] at hη
    unfold xc xZ cutPoint; unfold etaCoord at hη
    constructor
    · have := (div_le_iff₀ hP0).mpr (show -K * Real.log P - innerC0 ≤ (x - 1) * P by linarith only [hη.1])
      linarith only [this]
    · have := (le_div_iff₀ hP0).mpr (show (x - 1) * P ≤ K * Real.log P - innerC0 by linarith only [hη.2])
      linarith only [this]
  have hstrip_ne : (stripSet P M).Nonempty := by
    refine ⟨cutPoint 0 P, ?_, ?_⟩
    · exact le_trans hxc_pos.le (cutPoint_mono hP1 (by linarith only [hK20]))
    · unfold etaCoord cutPoint
      have e : innerC0 + P * (1 + (0 * Real.log P - innerC0) / P - 1) = 0 := by field_simp [hP0.ne']; ring
      rw [e, abs_zero]; positivity
  have pFaU : PolyGrowth FaU := ⟨Np_val * P, 1, fun x hx => by
    rw [pow_one]; exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hH9_Fa x hx)⟩
  have ha14 : a ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
  have hlen : xZ - xc ≤ 2 * K * a / P := by
    unfold xZ xc cutPoint
    have e : 1 + (K * Real.log P - innerC0) / P - (1 + (-K * Real.log P - innerC0) / P) =
        2 * K * Real.log P / P := by ring
    rw [e]; exact div_le_div_of_nonneg_right (by nlinarith only [hK20, hlogPa]) hP0.le
  have hY0_Fa : y0FnNorm a P M E FaU FaV ≤ NFa_val * P := by
    unfold y0FnNorm
    have hsup : stripSupFn P M FaU FaV ≤ 2 * P := by
      unfold stripSupFn
      refine csSup_le (hstrip_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hm := hFa_strip x (hstrip_sub x hx)
      exact max_le hm.1 hm.2
    have hEFa_int : ∫ x in Ioi (0 : ℝ), (√(E x) * FaU x) ^ 2 * gw a x ≤ (13 * (K * a * Np_val + 1) * P) ^ 2 := by
      have hEq : ∫ x in Ioi (0 : ℝ), (√(E x) * FaU x) ^ 2 * gw a x =
          ∫ x in Ioi (0 : ℝ), E x * FaU x ^ 2 * gw a x :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx => by
          rw [mul_pow, Real.sq_sqrt (hEf_pos x (mem_Ioi.mp hx).le).2.le]
      rw [hEq]
      have hi : IntegrableOn (fun x => E x * FaU x ^ 2 * gw a x) (Ioi 0) :=
        (pE.mul (pFaU.pow 2)).integrableOn ha0 (hEc.mul (hFaUc.pow 2))
      have hi_xc := hi.mono_set (Ioi_subset_Ioi hxc_pos.le)
      have hi_xZ := hi.mono_set (Ioi_subset_Ioi (by linarith only [hxZ_1]))
      have hsp1 := intervalIntegral.integral_interval_add_Ioi hi hi_xc
      have hsp2 := intervalIntegral.integral_interval_add_Ioi hi_xc hi_xZ
      have hp1 : ∫ x in (0 : ℝ)..xc, E x * FaU x ^ 2 * gw a x ≤ 2 * P ^ 2 := by
        have hExp : Real.exp (-(K * Real.log P)) = P ^ (-K) := by rw [Real.rpow_def_of_pos hP0]; congr 1; ring
        have hpt : ∀ x ∈ Icc (0 : ℝ) xc, E x * FaU x ^ 2 * gw a x ≤ 2 * P ^ 2 := fun x hx => by
          have hE4 := hH4 x hx; rw [hExp] at hE4
          have hE_p : E x ≤ Cf * P ^ (2 - K) := by
            have h1 : P ^ (2 : ℝ) * P ^ (-K) = P ^ (2 - K) := by rw [← Real.rpow_add hP0, sub_eq_add_neg]
            calc E x ≤ Cf * (P ^ (2 : ℝ) * P ^ (-K)) := by
                  rw [show P ^ (2 : ℝ) = P ^ 2 by norm_cast]; linarith only [hE4]
              _ = Cf * P ^ (2 - K) := by rw [h1]
          have hFa1 : |FaU x| ≤ 2 * Np_val * P := by
            have h1 := le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hH9_Fa x hx.1)
            have hx2 : 1 + x ≤ 2 := by linarith only [hx.2, hxc_le1]
            have := mul_le_mul_of_nonneg_left hx2 (show 0 ≤ Np_val * P by positivity)
            linarith only [h1, this]
          have hFa2 : FaU x ^ 2 ≤ 4 * Np_val ^ 2 * P ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) hFa1 2; rw [sq_abs] at this; linarith only [this]
          have hgw1 : gw a x ≤ 1 := by unfold gw; exact Real.exp_le_one_iff.mpr (by nlinarith only [ha0, sq_nonneg x])
          have hP2K : P ^ (2 - K) * P ^ 2 = P ^ (4 - K) := by
            rw [show P ^ 2 = P ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hP0]; congr 1; ring
          have h1 : E x * FaU x ^ 2 * gw a x ≤ Cf * P ^ (4 - K) * (4 * Np_val ^ 2) := by
            have h1a := mul_le_of_le_one_right (mul_nonneg (hEf_pos x hx.1).2.le (sq_nonneg (FaU x))) hgw1
            have h1b := mul_le_mul hE_p hFa2 (sq_nonneg _) (by positivity)
            have e : Cf * P ^ (2 - K) * (4 * Np_val ^ 2 * P ^ 2) = Cf * (P ^ (2 - K) * P ^ 2) * (4 * Np_val ^ 2) := by ring
            rw [e, hP2K] at h1b; exact h1a.trans h1b
          have h2 : Cf * P ^ (4 - K) * (4 * Np_val ^ 2) ≤ 2 := by
            have h2a : 4 * Np_val ^ 2 ≤ 2 * (2 * NX_val ^ 2 + 2 * Np_val ^ 2 + 1) := by nlinarith only [sq_nonneg NX_val]
            have h2b := mul_le_mul_of_nonneg_left h2a (show 0 ≤ Cf * P ^ (4 - K) by positivity)
            linarith only [h2b, hcold_E_small]
          have h3 : (2 : ℝ) ≤ 2 * P ^ 2 := by nlinarith only [hP1]
          linarith only [h1, h2, h3]
        have hi_c : IntervalIntegrable (fun x => E x * FaU x ^ 2 * gw a x) volume 0 xc :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hxc_pos.le).mpr (hi.mono_set Ioc_subset_Ioi_self)
        have hmono : ∫ x in (0 : ℝ)..xc, E x * FaU x ^ 2 * gw a x ≤ ∫ x in (0 : ℝ)..xc, (2 * P ^ 2 : ℝ) :=
          intervalIntegral.integral_mono_on hxc_pos.le hi_c intervalIntegrable_const hpt
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
        exact hmono.trans (mul_le_of_le_one_left (by positivity) hxc_le1)
      have hp2 : ∫ x in xc..xZ, E x * FaU x ^ 2 * gw a x ≤ 144 * K * a * Np_val * P ^ 2 := by
        have hpt : ∀ x ∈ Icc xc xZ, E x * FaU x ^ 2 * gw a x ≤ (6 * P ^ 2) * (4 * P ^ 2) * (3 * Np_val / P) := fun x hx => by
          have hx0 : 0 ≤ x := le_trans hxc_pos.le hx.1
          have hFa2 : FaU x ^ 2 ≤ 4 * P ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) (hFa_strip x hx).1 2; rw [sq_abs] at this; linarith only [this]
          have hgw_le : gw a x ≤ gw a xc := by
            unfold gw; apply Real.exp_le_exp.mpr
            have hxc2 : xc ^ 2 ≤ x ^ 2 := by nlinarith only [hxc_pos, hx.1]
            nlinarith only [ha0, hxc2]
          have hgw : gw a x ≤ 3 * Np_val / P := hgw_le.trans hgw_xc
          exact mul_le_mul (mul_le_mul (hE_global x hx0) hFa2 (sq_nonneg _) (by positivity)) hgw (gw_pos a x).le (by positivity)
        have hi_c : IntervalIntegrable (fun x => E x * FaU x ^ 2 * gw a x) volume xc xZ :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only [hxc_le1, hxZ_1])).mpr
            (hi.mono_set fun t ht => lt_of_le_of_lt hxc_pos.le ht.1)
        have hmono : ∫ x in xc..xZ, E x * FaU x ^ 2 * gw a x ≤
            ∫ x in xc..xZ, ((6 * P ^ 2) * (4 * P ^ 2) * (3 * Np_val / P) : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith only [hxc_le1, hxZ_1]) hi_c intervalIntegrable_const hpt
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hmul := mul_le_mul_of_nonneg_right hlen (show 0 ≤ (6 * P ^ 2) * (4 * P ^ 2) * (3 * Np_val / P) by positivity)
        have heq : (2 * K * a / P) * ((6 * P ^ 2) * (4 * P ^ 2) * (3 * Np_val / P)) =
            144 * K * a * Np_val * P ^ 2 := by field_simp [hP0.ne']; ring
        linarith only [hmono, hmul, heq]
      have hp3 : ∫ x in Ioi xZ, E x * FaU x ^ 2 * gw a x ≤ P ^ 2 := by
        have hi2 : IntegrableOn (fun x => (25 * P ^ (-10 : ℝ)) * ((1 + x) ^ 2 * gw a x)) (Ioi xZ) :=
          (((PolyGrowth.const 1 |>.add PolyGrowth.id').pow 2).integrableOn ha0
            ((continuousOn_const.add continuousOn_id).pow 2)).mono_set (Ioi_subset_Ioi (by linarith only [hxZ_1])) |>.const_mul _
        have hmono := setIntegral_mono_on hi_xZ hi2 measurableSet_Ioi fun x hx => by
          have := mul_le_mul_of_nonneg_right (hEFa_hot x (mem_Ioi.mp hx).le) (gw_pos a x).le
          linarith only [this]
        rw [integral_const_mul] at hmono
        have htot := hmono.trans (mul_le_mul_of_nonneg_left htail2 (by positivity))
        have hcoef : 25 * P ^ (-10 : ℝ) * (8 * Np_val / P) ≤ 1 := by
          have hP10 : P ^ (-10 : ℝ) * Np_val / P ≤ P ^ (-10 : ℝ) := by
            have hNpP : Np_val / P ≤ 1 := (div_le_one hP0).mpr (hNp_P14.trans (Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num) |>.trans_eq (Real.rpow_one P)))
            rw [mul_div_assoc]; exact mul_le_of_le_one_right (Real.rpow_nonneg hP0.le _) hNpP
          have h200 : 200 * P ^ (-10 : ℝ) ≤ 1 := by
            rw [show (-10 : ℝ) = -(10 : ℕ) by norm_num, Real.rpow_neg hP0.le, Real.rpow_natCast,
              show 200 * (P ^ 10)⁻¹ = 200 / P ^ 10 by ring, div_le_one (pow_pos hP0 10)]
            have : P ≤ P ^ 10 := by simpa only [pow_one] using pow_le_pow_right₀ hP1 (show 1 ≤ 10 by omega)
            linarith only [hP1e8, this]
          have e : 25 * P ^ (-10 : ℝ) * (8 * Np_val / P) = 200 * (P ^ (-10 : ℝ) * Np_val / P) := by ring
          rw [e]; linarith only [mul_le_mul_of_nonneg_left hP10 (by norm_num : (0 : ℝ) ≤ 200), h200]
        have h1P2 : (1 : ℝ) ≤ P ^ 2 := by nlinarith only [hP1]
        linarith only [htot, hcoef, h1P2]
      have htot : ∫ x in Ioi (0 : ℝ), E x * FaU x ^ 2 * gw a x ≤ (144 * K * a * Np_val + 3) * P ^ 2 := by
        linarith only [hsp1, hsp2, hp1, hp2, hp3]
      have hsq_le : 144 * K * a * Np_val + 3 ≤ (13 * (K * a * Np_val + 1)) ^ 2 := by
        have hK0 : 0 ≤ K := by linarith only [hK20]
        have hKaNp : 0 ≤ K * a * Np_val := by positivity
        nlinarith only [hKaNp]
      exact htot.trans (by
        have := mul_le_mul_of_nonneg_right hsq_le (sq_nonneg P)
        have e : (13 * (K * a * Np_val + 1)) ^ 2 * P ^ 2 = (13 * (K * a * Np_val + 1) * P) ^ 2 := by ring
        linarith only [this, e])
    have hx_le : a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * FaU x) ≤ 13 * (K * a * Np_val + 1) * P := by
      have h1 : xNorm a (fun x => √(E x) * FaU x) ≤ 13 * (K * a * Np_val + 1) * P := by
        unfold xNorm
        exact (Real.sqrt_le_sqrt hEFa_int).trans (by
          have hK0 : 0 ≤ K := by linarith only [hK20]
          rw [Real.sqrt_sq (by positivity)])
      exact (mul_le_of_le_one_left (xNorm_nonneg _ _) ha14).trans h1
    have hNF := mul_le_mul_of_nonneg_right hNFa_ge hP0.le
    linarith only [hsup, hx_le, hNF]
  -- 3. `prepFnNorm a P H Jsp Kin u v ≤ Np1_val * P * |cj|`
  have hprep1 : prepFnNorm a P H Jsp Kin u v ≤ Np1_val * P * |cj| := by
    have hp := prepNorm_le (a := a) (P := P) (H := H) (J := Jsp) (Kc := Kin)
      (A := NX_val * √P * |cj|) (S := 208 * P * |cj|) (T := 4 * P ^ (-H) * P * |cj|)
      (gu := u) (gv := v) hP0.le hx2_uv
      (fun x hx => by
        by_cases h1 : x ≤ xc
        · exact (hcold_val x ⟨hx.1, h1⟩).trans (by nlinarith only [hA0_4P, hP0, hcj_pos])
        · push Not at h1
          by_cases h2 : x ≤ xZ
          · exact (hstrip_val x ⟨h1.le, h2⟩).trans (by nlinarith only [hA0_4P, hP0, hcj_pos])
          · push Not at h2
            have hP5 : P ^ (-5 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by norm_num)
            have hu1 : |u x| ≤ 4 * A0 := by
              have h3 := (hhot_u x h2.le).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hA0_nn hP5) (by linarith only [hx.1]))
              nlinarith only [h3, hx.2, hA0_nn]
            have hv1 : |v x| ≤ 48 * A0 := by
              have h3 := hhot_v x h2.le; nlinarith only [h3, hx.2, hA0_nn]
            linarith only [hu1, hv1, hA0_4P])
      (fun x hx => by
        have hx' : cutPoint Kin P ≤ x := hx
        have hx1 : 1 ≤ x := hxKin_1.trans hx'
        have h1x_pos : 0 < 1 + x := by linarith only [hx1]
        have h1x_ge1 : 1 ≤ 1 + x := by linarith only [hx1]
        have hpow_le : (1 + x) ^ (-Jsp) * (1 + x) ≤ 1 := by
          rw [show (1 + x) ^ (-Jsp) * (1 + x) = (1 + x) ^ (-Jsp) * (1 + x) ^ (1 : ℝ) by rw [Real.rpow_one], ← Real.rpow_add h1x_pos]
          exact Real.rpow_le_one_of_one_le_of_nonpos h1x_ge1 (by linarith only [hJsp1])
        have hPH : P ^ (-(Htarget + 5)) ≤ P ^ (-H) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH_le])
        calc (1 + x) ^ (-Jsp) * |u x|
            ≤ (1 + x) ^ (-Jsp) * (P ^ (-(Htarget + 5)) * A0 * (1 + x)) :=
              mul_le_mul_of_nonneg_left (hKin_u x hx') (Real.rpow_nonneg h1x_pos.le _)
          _ = (P ^ (-(Htarget + 5)) * A0) * ((1 + x) ^ (-Jsp) * (1 + x)) := by ring
          _ ≤ (P ^ (-H) * (4 * P * |cj|)) * 1 :=
              mul_le_mul (mul_le_mul hPH hA0_4P hA0_nn (Real.rpow_nonneg hP0.le _)) hpow_le (by positivity) (by positivity)
          _ = 4 * P ^ (-H) * P * |cj| := by ring)
    have ht1 : √P * (NX_val * √P * |cj|) = NX_val * P * |cj| := by
      rw [show √P * (NX_val * √P * |cj|) = NX_val * (√P * √P) * |cj| by ring, Real.mul_self_sqrt hP0.le]
    have ht3 : P ^ H * (4 * P ^ (-H) * P * |cj|) = 4 * P * |cj| := by
      rw [show P ^ H * (4 * P ^ (-H) * P * |cj|) = 4 * (P ^ H * P ^ (-H)) * P * |cj| by ring,
        ← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero, mul_one]
    rw [ht1, ht3] at hp
    have hNp1 := mul_le_mul_of_nonneg_right hNp1_ge (show 0 ≤ P * |cj| by positivity)
    exact hp.trans (by linarith only [hNp1])
  -- 4. `prepFnNorm a P H Jsp Kin (dilOp u) (dilOp v) ≤ Np2_val * P ^ 2 * |cj|`
  have hprep2 : prepFnNorm a P H Jsp Kin (dilOp u) (dilOp v) ≤ Np2_val * P ^ 2 * |cj| := by
    have hp := prepNorm_le (a := a) (P := P) (H := H) (J := Jsp) (Kc := Kin)
      (A := ND_val * P * |cj|) (S := (240 * a + 15000) * P ^ 2 * |cj|) (T := 4 * P ^ (-H) * P ^ 2 * |cj|)
      (gu := dilOp u) (gv := dilOp v) hP0.le hx2_dil
      (fun x hx => by
        change |-(x * deriv u x)| + |-(x * deriv v x)| ≤ (240 * a + 15000) * P ^ 2 * |cj|
        rw [abs_neg, abs_neg, hdu, hdv, abs_mul, abs_mul, abs_of_nonneg hx.1]
        have hP12 : P ≤ P ^ 2 := by nlinarith only [hP1]
        by_cases h1 : x ≤ xc
        · have hd := hcold_deriv x ⟨hx.1, h1⟩
          have h2 : x * |u1 x| + x * |v1 x| ≤ 3 * (20 * a * ϖj * A0) := by
            have := mul_le_mul hx.2 hd (by positivity) (by norm_num); linarith only [this]
          have h3 : 60 * a * ϖj * A0 ≤ 240 * a * P ^ 2 * |cj| := by
            have h3a := mul_le_mul hϖj_le_P hA0_4P hA0_nn hP0.le
            have h3b := mul_le_mul_of_nonneg_left h3a (show 0 ≤ 60 * a by positivity)
            linarith only [h3b]
          have hnn : 0 ≤ P ^ 2 * |cj| := by positivity
          linarith only [h2, h3, hnn]
        · push Not at h1
          by_cases h2 : x ≤ xZ
          · have hd := hstrip_deriv x ⟨h1.le, h2⟩
            have h3 : x * |u1 x| + x * |v1 x| ≤ 3 * (1000 * P * A0) := by
              have := mul_le_mul hx.2 hd (by positivity) (by norm_num); linarith only [this]
            have h4 : 3000 * P * A0 ≤ 12000 * P ^ 2 * |cj| := by
              have := mul_le_mul_of_nonneg_left hA0_4P (show 0 ≤ 3000 * P by positivity); linarith only [this]
            have hnn : 0 ≤ (240 * a + 3000) * P ^ 2 * |cj| := by positivity
            linarith only [h3, h4, hnn]
          · push Not at h2
            have hu1 := hhot_xu1 x h2.le
            rw [abs_mul, abs_of_nonneg hx.1] at hu1
            have hP2 : P ^ (-(Htarget + 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hH0, hH_le])
            have hu2 : x * |u1 x| ≤ 16 * P * |cj| := by
              have h3 := hu1.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hA0_nn hP2) (by linarith only [hx.1]))
              have h4 : A0 * (1 + x) ≤ 4 * A0 := by nlinarith only [hx.2, hA0_nn]
              linarith only [h3, h4, hA0_4P]
            have hv1 := hhot_v1 x h2.le
            have hv2 : x * |v1 x| ≤ 2400 * P * |cj| := by
              have h3 : x * |v1 x| ≤ 3 * (50 * A0 * 4) := by
                have h3a : |v1 x| ≤ 200 * A0 := by nlinarith only [hv1, hx.2, hA0_nn]
                have := mul_le_mul hx.2 h3a (abs_nonneg _) (by norm_num); linarith only [this]
              linarith only [h3, hA0_4P]
            have htot : 2416 * P * |cj| ≤ (240 * a + 15000) * P ^ 2 * |cj| := by
              have h3 := mul_le_mul_of_nonneg_right hP12 (show 0 ≤ 2416 * |cj| by positivity)
              have hnn : 0 ≤ (240 * a + 12584) * P ^ 2 * |cj| := by positivity
              linarith only [h3, hnn]
            linarith only [hu2, hv2, htot])
      (fun x hx => by
        change (1 + x) ^ (-Jsp) * |-(x * deriv u x)| ≤ 4 * P ^ (-H) * P ^ 2 * |cj|
        rw [abs_neg, hdu]
        have hx' : cutPoint Kin P ≤ x := hx
        have hx1 : 1 ≤ x := hxKin_1.trans hx'
        have h1x_pos : 0 < 1 + x := by linarith only [hx1]
        have h1x_ge1 : 1 ≤ 1 + x := by linarith only [hx1]
        have hpow_le : (1 + x) ^ (-Jsp) * (1 + x) ≤ 1 := by
          rw [show (1 + x) ^ (-Jsp) * (1 + x) = (1 + x) ^ (-Jsp) * (1 + x) ^ (1 : ℝ) by rw [Real.rpow_one], ← Real.rpow_add h1x_pos]
          exact Real.rpow_le_one_of_one_le_of_nonpos h1x_ge1 (by linarith only [hJsp1])
        have hPH : P ^ (-(Htarget + 2)) ≤ P ^ (-H) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH_le])
        have hP12 : P ≤ P ^ 2 := by nlinarith only [hP1]
        calc (1 + x) ^ (-Jsp) * |x * u1 x|
            ≤ (1 + x) ^ (-Jsp) * (P ^ (-(Htarget + 2)) * A0 * (1 + x)) :=
              mul_le_mul_of_nonneg_left (hKin_xu1 x hx') (Real.rpow_nonneg h1x_pos.le _)
          _ = (P ^ (-(Htarget + 2)) * A0) * ((1 + x) ^ (-Jsp) * (1 + x)) := by ring
          _ ≤ (P ^ (-H) * (4 * P ^ 2 * |cj|)) * 1 :=
              mul_le_mul (mul_le_mul hPH (hA0_4P.trans (by
                have := mul_le_mul_of_nonneg_left hP12 (show 0 ≤ 4 * |cj| by positivity); linarith only [this]))
                hA0_nn (Real.rpow_nonneg hP0.le _)) hpow_le (by positivity) (by positivity)
          _ = 4 * P ^ (-H) * P ^ 2 * |cj| := by ring)
    have ht1 : √P * (ND_val * P * |cj|) ≤ ND_val * P ^ 2 * |cj| := by
      have hsP : √P ≤ P := by rw [Real.sqrt_le_left hP0.le]; nlinarith only [hP1]
      have := mul_le_mul_of_nonneg_right hsP (show 0 ≤ ND_val * P * |cj| by positivity)
      linarith only [this]
    have ht3 : P ^ H * (4 * P ^ (-H) * P ^ 2 * |cj|) = 4 * P ^ 2 * |cj| := by
      rw [show P ^ H * (4 * P ^ (-H) * P ^ 2 * |cj|) = 4 * (P ^ H * P ^ (-H)) * P ^ 2 * |cj| by ring,
        ← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero, mul_one]
    rw [ht3] at hp
    have hcoef : ND_val + (240 * a + 15000) + 4 ≤ Np2_val := by linarith only [hNp2_ge, ha5]
    have hNp2 := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ P ^ 2 * |cj| by positivity)
    linarith only [hp, ht1, hNp2]
  exact ⟨hY0_Fa, hprep1, hprep2⟩

/-- Step 5b of `uc8:pinned`: bounds on `y0FnNorm a P M E chiU chiV`, `y0FnNorm a P M E FaU FaV`,
`prepFnNorm a P H Jsp Kin u v`, and `prepFnNorm a P H Jsp Kin (dilOp u) (dilOp v)`. -/
lemma pinned_y0_prep_bounds {a P H Jsp Kin M K ch Cf cf ηh Htarget Np_val ϖj A0 cj
    Cstrip NX_val ND_val NY0_val NFa_val Np1_val Np2_val : ℝ}
    {E f u u1 v v1 FaU FaV : ℝ → ℝ}
    (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P)
    (hH_le : H ≤ Htarget) (hH0 : 0 ≤ H) (hJsp1 : 1 ≤ Jsp)
    (hM0 : 0 < M) (hM_le_K : M ≤ K) (hK20 : 20 ≤ K) (_hKin_le_K : Kin ≤ K)
    (hch : 0 < ch) (hCf : 0 < Cf) (hcf : 0 < cf) (hNp_pos : 0 < Np_val)
    (hϖj_ge1 : 1 ≤ ϖj) (hϖj_le_P : ϖj ≤ P)
    (hA0_nn : 0 ≤ A0) (hcj_pos : 0 < |cj|) (hA0_4P : A0 ≤ 4 * P * |cj|)
    (hCstrip_nn : 0 ≤ Cstrip) (_hNX_nn : 0 ≤ NX_val) (hND_nn : 0 ≤ ND_val)
    (hlogP10 : 10 ≤ Real.log P) (hlogPa : Real.log P ≤ a) (hηh_logP : |ηh| ≤ Real.log P)
    (hxc_pos : 0 < cutPoint (-K) P) (hxc_le1 : cutPoint (-K) P ≤ 1)
    (hxZ_1 : 1 ≤ cutPoint K P) (_hxZ_2 : cutPoint K P ≤ 2)
    (hxKin_1 : 1 ≤ cutPoint Kin P)
    (hK_cf : 2 * (Htarget + 12) / cf + 2 ≤ K)
    (hCη_P14 : 6 * Cf * Real.exp (cf * |ηh|) ≤ P ^ (1 / 4 : ℝ))
    (hch_inv_P14 : ch⁻¹ ≤ P ^ (1 / 4 : ℝ))
    (hNp_P14 : Np_val ≤ P ^ (1 / 4 : ℝ))
    (hPa3 : Real.exp (a / 3) ≤ P)
    (hexp_dom : Real.exp (-(cf * Real.exp (a / 3))) ≤ Real.exp (-(a * (Htarget + 12))))
    (hH1_hi : P * gw a 1 ≤ Np_val)
    (hgw_xc : gw a (cutPoint (-K) P) ≤ 3 * Np_val / P)
    (hcold_E_small : Cf * P ^ (4 - K) * (2 * NX_val ^ 2 + 2 * Np_val ^ 2 + 1) ≤ 1)
    (hNY0_ge : Cstrip + 7 * (K * a * Np_val + 1) * (Cstrip + 1) ≤ NY0_val)
    (hNFa_ge : 2 + 13 * (K * a * Np_val + 1) ≤ NFa_val)
    (hNp1_ge : NX_val + 212 ≤ Np1_val)
    (hNp2_ge : ND_val + 1000 * a + 15000 ≤ Np2_val)
    (hEc : ContinuousOn E (Ici 0)) (hFaUc : ContinuousOn FaU (Ici 0))
    (hEf_pos : ∀ x ≥ 0, 0 < f x ∧ 0 < E x)
    (hE_global : ∀ x ≥ 0, E x ≤ 6 * P ^ 2)
    (hEf_hot : ∀ x ≥ cutPoint K P, E x * f x ≤ P ^ (-6 : ℝ))
    (hH3a_f : ∀ x ≥ 0, ηh ≤ etaCoord P x → x ≤ 2 → f x ≤ Cf * Real.exp (-(cf * (etaCoord P x - ηh))))
    (hH3b_E : ∀ x ≥ 2, ch * P ^ 2 * (1 + x) ^ (-2 : ℝ) ≤ E x ∧ E x * f x ≤ Real.exp (-(cf * P)) * (1 + x)⁻¹)
    (hH4 : ∀ x ∈ Icc 0 (cutPoint (-K) P), E x ≤ Cf * P ^ 2 * Real.exp (-(K * Real.log P)))
    (hH9_Fa : ∀ x ≥ 0, |FaU x| + |FaV x| ≤ Np_val * P * (1 + x))
    (hFa_strip : ∀ x ∈ Icc (cutPoint (-K) P) (cutPoint K P), |FaU x| ≤ 2 * P ∧ |FaV x| ≤ 2 * P)
    (hhot_FaU : ∀ x ≥ cutPoint K P, |FaU x| ≤ 5 * P * f x)
    (hu_d : ∀ x, HasDerivAt u (u1 x) x) (hv_d : ∀ x, HasDerivAt v (v1 x) x)
    (pu : PolyGrowth u) (pE : PolyGrowth E)
    (hx2_uv : x2Norm a u v ≤ NX_val * √P * |cj|)
    (hx2_dil : x2Norm a (dilOp u) (dilOp v) ≤ ND_val * P * |cj|)
    (hchi_strip : ∀ x ∈ Icc (cutPoint (-K) P) (cutPoint K P),
      |u x - cj * FaU x| ≤ Cstrip * ϖj * |cj| ∧ |v x - cj * FaV x| ≤ Cstrip * ϖj * |cj|)
    (hcold_val : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P), |u x| + |v x| ≤ 2 * A0)
    (hstrip_val : ∀ x ∈ Icc (cutPoint (-K) P) (cutPoint K P), |u x| + |v x| ≤ A0)
    (hhot_u : ∀ x ≥ cutPoint K P, |u x| ≤ P ^ (-5 : ℝ) * A0 * (1 + x))
    (hhot_v : ∀ x ≥ cutPoint K P, |v x| ≤ 12 * A0 * (1 + x))
    (hcold_deriv : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P), |u1 x| + |v1 x| ≤ 20 * a * ϖj * A0)
    (hstrip_deriv : ∀ x ∈ Icc (cutPoint (-K) P) (cutPoint K P), |u1 x| + |v1 x| ≤ 1000 * P * A0)
    (hhot_xu1 : ∀ x ≥ cutPoint K P, |x * u1 x| ≤ P ^ (-(Htarget + 2)) * A0 * (1 + x))
    (hhot_v1 : ∀ x ≥ cutPoint K P, |v1 x| ≤ 50 * A0 * (1 + x))
    (hKin_u : ∀ x ≥ cutPoint Kin P, |u x| ≤ P ^ (-(Htarget + 5)) * A0 * (1 + x))
    (hKin_xu1 : ∀ x ≥ cutPoint Kin P, |x * u1 x| ≤ P ^ (-(Htarget + 2)) * A0 * (1 + x)) :
    y0FnNorm a P M E (fun x => u x - cj * FaU x) (fun x => v x - cj * FaV x) ≤ NY0_val * ϖj * |cj| ∧
    y0FnNorm a P M E FaU FaV ≤ NFa_val * P ∧
    prepFnNorm a P H Jsp Kin u v ≤ Np1_val * P * |cj| ∧
    prepFnNorm a P H Jsp Kin (dilOp u) (dilOp v) ≤ Np2_val * P ^ 2 * |cj| := by
  obtain ⟨hEFa_hot, htail2, hu2_int⟩ := pinned_y0_hot_helpers
    ha5 hP1e8 hH_le hH0 hK20 hch hCf hcf hA0_nn hlogP10 hlogPa hηh_logP hxZ_1 hK_cf
    hCη_P14 hch_inv_P14 hPa3 hexp_dom hH1_hi hEf_pos hEf_hot hH3a_f hH3b_E hhot_FaU hu_d hv_d
    pu hx2_uv hcold_val hstrip_val hhot_v
  have hY0_chi := pinned_y0_chi_bound ha5 hP1e8 hM0 hM_le_K hK20 hCf hNp_pos hϖj_ge1 hcj_pos
    hA0_4P hCstrip_nn hlogP10 hlogPa hxc_pos hxc_le1 hxZ_1 hNp_P14 hgw_xc hcold_E_small hNY0_ge
    hEc hFaUc hEf_pos hE_global hH4 hH9_Fa hu_d pu pE hchi_strip hhot_u hEFa_hot htail2 hu2_int
  obtain ⟨hY0_Fa, hprep1, hprep2⟩ := pinned_y0_Fa_and_prep ha5 hP1e8 hH_le hH0 hJsp1 hM0 hM_le_K
    hK20 hCf hNp_pos hϖj_le_P hA0_nn hcj_pos hA0_4P hND_nn hlogP10 hlogPa hxc_pos hxc_le1 hxZ_1
    hxKin_1 hNp_P14 hgw_xc hcold_E_small hNFa_ge hNp1_ge hNp2_ge hEc hFaUc hEf_pos hE_global hH4
    hH9_Fa hFa_strip hu_d hv_d pE hx2_uv hx2_dil hcold_val hstrip_val hhot_u hhot_v hcold_deriv
    hstrip_deriv hhot_xu1 hhot_v1 hKin_u hKin_xu1 hEFa_hot htail2
  exact ⟨hY0_chi, hY0_Fa, hprep1, hprep2⟩

set_option maxHeartbeats 800000 in
/-- Pure scalar scale-dominance helper for `uc8_pinned_of` (isolated from `ProfileFamily` / `PosPoly`
bindings so all elementary inequalities close in <1s). -/
lemma pinned_scale_bounds {ν a P K Kin ch Cf cf ηh Htarget Cpin W1 d0inv F1 F2 Mconst : ℝ}
    {Ddeg : ℕ} {Np Nfive Cρ_poly NX_poly : PosPoly}
    (hν23 : 2 / 3 ≤ ν) (hν1 : ν < 1) (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P)
    (hlogP10 : 10 ≤ Real.log P) (hlogPa : Real.log P ≤ a)
    (hK20 : 20 ≤ K) (hKin10 : 10 ≤ Kin) (hKin_le_K : Kin ≤ K)
    (hch : 0 < ch) (hCf : 0 < Cf) (hcf : 0 < cf) (hHt : 0 ≤ Htarget) (hCpin : 0 < Cpin)
    (hW1 : 0 ≤ W1) (hd0inv : 0 ≤ d0inv)
    (hF1_def : F1 = 1 + K + |innerC0| + |ηh| + Cf + cf⁻¹ + ch⁻¹ + (√ch)⁻¹ + Htarget +
      Cpin + ν⁻¹ + W1 + d0inv + Real.exp (cf * |ηh|) + (1 + K) ^ Np.deg + Real.exp (-innerC0))
    (hF2_def : F2 = 1 + Nfive.eval 1 + Np.eval 1 + Cρ_poly.eval 1 + NX_poly.eval 1)
    (hM_def : Mconst = 10 ^ 6 * F1 ^ 3 * F2 ^ 2)
    (hD_def : Ddeg = 20 + Nfive.deg + 10 * Np.deg + Cρ_poly.deg + 2 * NX_poly.deg)
    (hP_qtr : Mconst * a ^ Ddeg ≤ P ^ (1 / 4 : ℝ))
    (hP14_sq : P ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ) ≤ P ^ (1 / 2 : ℝ))
    (hP12_le : P ^ (1 / 2 : ℝ) ≤ P) (hP14_le : P ^ (1 / 4 : ℝ) ≤ P) :
    Cf ≤ P ∧
    6 * Cf * Real.exp (cf * |ηh|) ≤ P ^ (1 / 4 : ℝ) ∧
    Np.eval a * (1 + K * Real.log P) ^ Np.deg ≤ P ^ (1 / 4 : ℝ) ∧
    10 + K * a + |innerC0| ≤ P ^ (1 / 4 : ℝ) ∧
    a ≤ P ^ (1 / 4 : ℝ) ∧
    Np.eval a ≤ P ^ (1 / 4 : ℝ) ∧
    ch⁻¹ ≤ P ^ (1 / 4 : ℝ) ∧
    12 * ν⁻¹ * Cf * Real.exp (cf * |ηh|) * (ch⁻¹ + 1) ≤ P ^ (1 / 4 : ℝ) ∧
    3 * a / P ≤ √ch ∧
    3 * a / P ≤ 1 ∧
    1 / 2 ≤ cutPoint (-K) P ∧ cutPoint (-K) P ≤ 1 ∧
    0 ≤ cutPoint (-K) P - 1 / P ∧
    1 ≤ cutPoint Kin P ∧ cutPoint (3 / 2 * Kin) P ≤ 2 ∧
    1 ≤ cutPoint K P ∧ cutPoint (3 / 2 * K) P ≤ 2 ∧
    20 * a * ν⁻¹ * Cf * (Np.eval a + 1) ^ 2 ≤ P ^ 10 ∧
    ν⁻¹ * Cf * P ^ (3 - K) * 8 ≤ P ^ (-4 : ℝ) ∧
    Cf * P ^ (3 - K) ≤ 1 / 10 ∧
    (6 + |innerC0| + K * Real.log P) * Real.exp (-innerC0 - K * Real.log P) ≤ 1 / P ∧
    Real.exp (-(K * Real.log P) / 4) ≤ 1 / P ∧
    Real.exp (-(K * Real.log P) / 2) ≤ 1 / 4 ∧
    (Cρ_poly.eval a * (Cpin + 1) + Np.eval a * Cpin) ≤ P ^ (1 / 4 : ℝ) ∧
    Cf * P ^ (4 - K) * (2 * NX_poly.eval a ^ 2 + 2 * Np.eval a ^ 2 + 1) ≤ 1 ∧
    4 * (|innerC0| + 1) ≤ P ∧
    4 * d0inv * Np.eval a * W1 ≤ P ∧
    Np.eval a * P ^ (-ν⁻¹) ≤ 1 ∧
    Real.exp (a * (K * Real.log P - innerC0) / P) ≤ 3 := by
  have hν0 : 0 < ν := by linarith only [hν23]
  have ha0 : 0 < a := by linarith only [ha5]
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hP0 : 0 < P := by linarith only [hP1]
  have hlogP0 : 0 < Real.log P := by linarith only [hlogP10]
  have hK0 : 0 ≤ K := by linarith only [hK20]
  have hF1_ge1 : 1 ≤ F1 := by
    rw [hF1_def]
    have hrest : 0 ≤ K + |innerC0| + |ηh| + Cf + cf⁻¹ + ch⁻¹ + (√ch)⁻¹ + Htarget +
        Cpin + ν⁻¹ + W1 + d0inv + Real.exp (cf * |ηh|) + (1 + K) ^ Np.deg + Real.exp (-innerC0) := by positivity
    linarith only [hrest]
  have hF2_ge1 : 1 ≤ F2 := by
    have h1 := Nfive.eval_pos zero_le_one; have h2 := Np.eval_pos zero_le_one
    have h3 := Cρ_poly.eval_pos zero_le_one; have h4 := NX_poly.eval_pos zero_le_one
    rw [hF2_def]; linarith only [h1, h2, h3, h4]
  have hF1sq : F1 ≤ F1 ^ 2 := by nlinarith only [hF1_ge1]
  have hF1cu : F1 ^ 2 ≤ F1 ^ 3 := by nlinarith only [hF1_ge1, sq_nonneg F1]
  have hF2sq : F2 ≤ F2 ^ 2 := by nlinarith only [hF2_ge1]
  have hM_F1 : 10 ^ 6 * F1 ≤ Mconst := by
    rw [hM_def]; have : 1 ≤ F2 ^ 2 := by nlinarith only [hF2_ge1]
    have h1 : F1 ≤ F1 ^ 3 := hF1sq.trans hF1cu
    nlinarith only [h1, this, hF1_ge1]
  have hM_F1sq : 10 ^ 6 * F1 ^ 2 ≤ Mconst := by
    rw [hM_def]; have : 1 ≤ F2 ^ 2 := by nlinarith only [hF2_ge1]
    nlinarith only [hF1cu, this, sq_nonneg F1]
  have hM_F1cu : 10 ^ 6 * F1 ^ 3 ≤ Mconst := by
    rw [hM_def]; have : 1 ≤ F2 ^ 2 := by nlinarith only [hF2_ge1]
    nlinarith only [this, pow_nonneg (by linarith only [hF1_ge1] : 0 ≤ F1) 3]
  have hM_F1F2 : 10 ^ 6 * F1 * F2 ≤ Mconst := by
    rw [hM_def]; have h1 : F1 ≤ F1 ^ 3 := hF1sq.trans hF1cu
    have := mul_le_mul h1 hF2sq (by linarith only [hF2_ge1]) (pow_nonneg (by linarith only [hF1_ge1] : 0 ≤ F1) 3)
    linarith only [this]
  have hM_F1F2sq : 10 ^ 6 * F1 * F2 ^ 2 ≤ Mconst := by
    rw [hM_def]; have h1 : F1 ≤ F1 ^ 3 := hF1sq.trans hF1cu
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg F2)
    linarith only [this]
  have hM_le_P14 : Mconst ≤ P ^ (1 / 4 : ℝ) :=
    (le_mul_of_one_le_right (by rw [hM_def]; positivity) (one_le_pow₀ ha1)).trans hP_qtr
  have hCf_F1 : Cf ≤ F1 := by
    rw [hF1_def]
    have h : 0 ≤ 1 + K + |innerC0| + |ηh| + cf⁻¹ + ch⁻¹ + (√ch)⁻¹ + Htarget + Cpin + ν⁻¹ + W1 + d0inv + Real.exp (cf * |ηh|) + (1 + K) ^ Np.deg + Real.exp (-innerC0) := by positivity
    linarith only [h]
  have hexpη_F1 : Real.exp (cf * |ηh|) ≤ F1 := by
    rw [hF1_def]
    have h : 0 ≤ 1 + K + |innerC0| + |ηh| + Cf + cf⁻¹ + ch⁻¹ + (√ch)⁻¹ + Htarget + Cpin + ν⁻¹ + W1 + d0inv + (1 + K) ^ Np.deg + Real.exp (-innerC0) := by positivity
    linarith only [h]
  have hch_F1 : ch⁻¹ ≤ F1 := by
    rw [hF1_def]
    have h : 0 ≤ 1 + K + |innerC0| + |ηh| + Cf + cf⁻¹ + (√ch)⁻¹ + Htarget + Cpin + ν⁻¹ + W1 + d0inv + Real.exp (cf * |ηh|) + (1 + K) ^ Np.deg + Real.exp (-innerC0) := by positivity
    linarith only [h]
  have hsch_F1 : (√ch)⁻¹ ≤ F1 := by
    rw [hF1_def]
    have h : 0 ≤ 1 + K + |innerC0| + |ηh| + Cf + cf⁻¹ + ch⁻¹ + Htarget + Cpin + ν⁻¹ + W1 + d0inv + Real.exp (cf * |ηh|) + (1 + K) ^ Np.deg + Real.exp (-innerC0) := by positivity
    linarith only [h]
  have hK_F1 : K ≤ F1 := by
    rw [hF1_def]
    have h : 0 ≤ 1 + |innerC0| + |ηh| + Cf + cf⁻¹ + ch⁻¹ + (√ch)⁻¹ + Htarget + Cpin + ν⁻¹ + W1 + d0inv + Real.exp (cf * |ηh|) + (1 + K) ^ Np.deg + Real.exp (-innerC0) := by positivity
    linarith only [h]
  have hc0_F1 : |innerC0| ≤ F1 := by
    rw [hF1_def]
    have h : 0 ≤ 1 + K + |ηh| + Cf + cf⁻¹ + ch⁻¹ + (√ch)⁻¹ + Htarget + Cpin + ν⁻¹ + W1 + d0inv + Real.exp (cf * |ηh|) + (1 + K) ^ Np.deg + Real.exp (-innerC0) := by positivity
    linarith only [h]
  have h1K_F1 : (1 + K) ^ Np.deg ≤ F1 := by
    rw [hF1_def]
    have h : 0 ≤ 1 + K + |innerC0| + |ηh| + Cf + cf⁻¹ + ch⁻¹ + (√ch)⁻¹ + Htarget + Cpin + ν⁻¹ + W1 + d0inv + Real.exp (cf * |ηh|) + Real.exp (-innerC0) := by positivity
    linarith only [h]
  have hCpin_F1 : Cpin ≤ F1 := by
    rw [hF1_def]
    have h : 0 ≤ 1 + K + |innerC0| + |ηh| + Cf + cf⁻¹ + ch⁻¹ + (√ch)⁻¹ + Htarget + ν⁻¹ + W1 + d0inv + Real.exp (cf * |ηh|) + (1 + K) ^ Np.deg + Real.exp (-innerC0) := by positivity
    linarith only [h]
  have hνi_F1 : ν⁻¹ ≤ F1 := by
    rw [hF1_def]
    have h : 0 ≤ 1 + K + |innerC0| + |ηh| + Cf + cf⁻¹ + ch⁻¹ + (√ch)⁻¹ + Htarget + Cpin + W1 + d0inv + Real.exp (cf * |ηh|) + (1 + K) ^ Np.deg + Real.exp (-innerC0) := by positivity
    linarith only [h]
  have hW1_F1 : W1 ≤ F1 := by
    rw [hF1_def]
    have h : 0 ≤ 1 + K + |innerC0| + |ηh| + Cf + cf⁻¹ + ch⁻¹ + (√ch)⁻¹ + Htarget + Cpin + ν⁻¹ + d0inv + Real.exp (cf * |ηh|) + (1 + K) ^ Np.deg + Real.exp (-innerC0) := by positivity
    linarith only [h]
  have hd0_F1 : d0inv ≤ F1 := by
    rw [hF1_def]
    have h : 0 ≤ 1 + K + |innerC0| + |ηh| + Cf + cf⁻¹ + ch⁻¹ + (√ch)⁻¹ + Htarget + Cpin + ν⁻¹ + W1 + Real.exp (cf * |ηh|) + (1 + K) ^ Np.deg + Real.exp (-innerC0) := by positivity
    linarith only [h]
  have hexpc0_F1 : Real.exp (-innerC0) ≤ F1 := by
    rw [hF1_def]
    have h : 0 ≤ 1 + K + |innerC0| + |ηh| + Cf + cf⁻¹ + ch⁻¹ + (√ch)⁻¹ + Htarget + Cpin + ν⁻¹ + W1 + d0inv + Real.exp (cf * |ηh|) + (1 + K) ^ Np.deg := by positivity
    linarith only [h]
  have hNp1_F2 : Np.eval 1 ≤ F2 := by have := Nfive.eval_pos zero_le_one; have := Cρ_poly.eval_pos zero_le_one; have := NX_poly.eval_pos zero_le_one; rw [hF2_def]; linarith only [‹0 < Nfive.eval 1›, ‹0 < Cρ_poly.eval 1›, ‹0 < NX_poly.eval 1›]
  have hCρ1_F2 : Cρ_poly.eval 1 ≤ F2 := by have := Nfive.eval_pos zero_le_one; have := Np.eval_pos zero_le_one; have := NX_poly.eval_pos zero_le_one; rw [hF2_def]; linarith only [‹0 < Nfive.eval 1›, ‹0 < Np.eval 1›, ‹0 < NX_poly.eval 1›]
  have hNX1_F2 : NX_poly.eval 1 ≤ F2 := by have := Nfive.eval_pos zero_le_one; have := Np.eval_pos zero_le_one; have := Cρ_poly.eval_pos zero_le_one; rw [hF2_def]; linarith only [‹0 < Nfive.eval 1›, ‹0 < Np.eval 1›, ‹0 < Cρ_poly.eval 1›]
  have hNp_P14 : Np.eval a ≤ P ^ (1 / 4 : ℝ) := by
    have h1 := PosPoly.eval_le_eval_one_mul_pow Np ha1
    have h2 : Np.eval 1 ≤ Mconst := by nlinarith only [hNp1_F2, hM_F1F2, hF1_ge1, hF2_ge1]
    have h3 : a ^ Np.deg ≤ a ^ Ddeg := pow_le_pow_right₀ ha1 (by rw [hD_def]; omega)
    exact (h1.trans (mul_le_mul h2 h3 (pow_nonneg ha0.le _) (by rw [hM_def]; positivity))).trans hP_qtr
  have hKa_P14 : (20 + 4 * K * a + 2 * |innerC0|) * a ≤ P ^ (1 / 4 : ℝ) := by
    have h1 : 20 + 4 * K * a + 2 * |innerC0| ≤ 26 * F1 * a := by
      have h1a : 20 + 2 * |innerC0| ≤ 22 * F1 * a := by nlinarith only [hc0_F1, hF1_ge1, ha1]
      have h1b : 4 * K * a ≤ 4 * F1 * a := by nlinarith only [hK_F1, ha0]
      linarith only [h1a, h1b]
    have h2 : (20 + 4 * K * a + 2 * |innerC0|) * a ≤ Mconst * a ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 ha0.le
      have h3 : 26 * F1 ≤ Mconst := by linarith only [hM_F1, hF1_ge1]
      have := mul_le_mul_of_nonneg_right h3 (sq_nonneg a)
      linarith only [‹(20 + 4 * K * a + 2 * |innerC0|) * a ≤ 26 * F1 * a * a›, this]
    have h4 : a ^ 2 ≤ a ^ Ddeg := pow_le_pow_right₀ ha1 (by rw [hD_def]; omega)
    exact (h2.trans (mul_le_mul_of_nonneg_left h4 (by rw [hM_def]; positivity))).trans hP_qtr
  have ha_P14 : a ≤ P ^ (1 / 4 : ℝ) := (by have : 0 ≤ K * a := mul_nonneg hK0 ha0.le; nlinarith only [ha1, this, abs_nonneg innerC0] : a ≤ (20 + 4 * K * a + 2 * |innerC0|) * a).trans hKa_P14
  have h10K_P14 : 10 + K * a + |innerC0| ≤ P ^ (1 / 4 : ℝ) :=
    (by have : 0 ≤ K * a := mul_nonneg hK0 ha0.le; nlinarith only [ha1, this, abs_nonneg innerC0] : 10 + K * a + |innerC0| ≤ (20 + 4 * K * a + 2 * |innerC0|) * a).trans hKa_P14
  have hCf_P : Cf ≤ P := (hCf_F1.trans (by linarith only [hM_F1, hF1_ge1] : F1 ≤ Mconst)).trans (hM_le_P14.trans hP14_le)
  have hCη_P14 : 6 * Cf * Real.exp (cf * |ηh|) ≤ P ^ (1 / 4 : ℝ) := by
    have h1 : 6 * Cf * Real.exp (cf * |ηh|) ≤ 6 * F1 ^ 2 := by
      rw [sq]; have := mul_le_mul hCf_F1 hexpη_F1 (Real.exp_pos _).le (by linarith only [hF1_ge1]); linarith only [this]
    exact (h1.trans (by linarith only [hM_F1sq, hF1sq, hF1_ge1])).trans hM_le_P14
  have hNpK_P14 : Np.eval a * (1 + K * Real.log P) ^ Np.deg ≤ P ^ (1 / 4 : ℝ) := by
    have h1 := PosPoly.eval_le_eval_one_mul_pow Np ha1
    have h2 : (1 + K * Real.log P) ^ Np.deg ≤ (1 + K) ^ Np.deg * a ^ Np.deg := by
      rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity)
      have : 1 + K * Real.log P ≤ 1 + K * a := by nlinarith only [hK0, hlogPa]
      nlinarith only [this, ha1]
    have h3 : Np.eval 1 * (1 + K) ^ Np.deg ≤ Mconst := by
      have := mul_le_mul h1K_F1 hNp1_F2 (Np.eval_nonneg zero_le_one) (by linarith only [hF1_ge1])
      nlinarith only [this, hM_F1F2, hF1_ge1, hF2_ge1]
    have h4 : a ^ Np.deg * a ^ Np.deg ≤ a ^ Ddeg := by
      rw [← pow_add]; exact pow_le_pow_right₀ ha1 (by rw [hD_def]; omega)
    calc Np.eval a * (1 + K * Real.log P) ^ Np.deg
        ≤ (Np.eval 1 * a ^ Np.deg) * ((1 + K) ^ Np.deg * a ^ Np.deg) :=
          mul_le_mul h1 h2 (by positivity) (mul_nonneg (Np.eval_nonneg zero_le_one) (pow_nonneg ha0.le _))
      _ = (Np.eval 1 * (1 + K) ^ Np.deg) * (a ^ Np.deg * a ^ Np.deg) := by ring
      _ ≤ Mconst * a ^ Ddeg := mul_le_mul h3 h4 (by positivity) (by rw [hM_def]; positivity)
      _ ≤ P ^ (1 / 4 : ℝ) := hP_qtr
  have hch_P14 : ch⁻¹ ≤ P ^ (1 / 4 : ℝ) := (hch_F1.trans (by linarith only [hM_F1, hF1_ge1])).trans hM_le_P14
  have h12Cf_P14 : 12 * ν⁻¹ * Cf * Real.exp (cf * |ηh|) * (ch⁻¹ + 1) ≤ P ^ (1 / 4 : ℝ) := by
    have hνi : ν⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν23]
    have h1 : Cf * Real.exp (cf * |ηh|) ≤ F1 ^ 2 := by
      rw [sq]; exact mul_le_mul hCf_F1 hexpη_F1 (Real.exp_pos _).le (by linarith only [hF1_ge1])
    have h2 : ch⁻¹ + 1 ≤ 2 * F1 := by linarith only [hch_F1, hF1_ge1]
    have h3 : Cf * Real.exp (cf * |ηh|) * (ch⁻¹ + 1) ≤ 2 * F1 ^ 3 := by
      have := mul_le_mul h1 h2 (by positivity) (sq_nonneg F1)
      have e : F1 ^ 2 * (2 * F1) = 2 * F1 ^ 3 := by ring
      linarith only [this, e]
    have h4 : 12 * ν⁻¹ * (Cf * Real.exp (cf * |ηh|) * (ch⁻¹ + 1)) ≤ 36 * F1 ^ 3 := by
      have h4a : 12 * ν⁻¹ ≤ 18 := by linarith only [hνi]
      have := mul_le_mul h4a h3 (by positivity) (by norm_num)
      linarith only [this]
    have h5 : 36 * F1 ^ 3 ≤ Mconst := by
      have : 0 ≤ F1 ^ 3 := pow_nonneg (by linarith only [hF1_ge1] : 0 ≤ F1) 3
      linarith only [hM_F1cu, this]
    exact (by linarith only [h4] : 12 * ν⁻¹ * Cf * Real.exp (cf * |ηh|) * (ch⁻¹ + 1) ≤ 36 * F1 ^ 3).trans (h5.trans hM_le_P14)
  have h3a_ch : 3 * a / P ≤ √ch := by
    have hsch : 0 < √ch := Real.sqrt_pos.mpr hch
    rw [div_le_iff₀ hP0]
    have h1 : 3 * (√ch)⁻¹ * a ≤ P := by
      have h1a : 3 * (√ch)⁻¹ ≤ P ^ (1 / 4 : ℝ) :=
        (by linarith only [hsch_F1, hM_F1, hF1_ge1] : 3 * (√ch)⁻¹ ≤ Mconst).trans hM_le_P14
      exact (mul_le_mul h1a ha_P14 ha0.le (by positivity)).trans (hP14_sq.trans hP12_le)
    have h2 := mul_le_mul_of_nonneg_left h1 hsch.le
    have e : √ch * (3 * (√ch)⁻¹ * a) = 3 * a := by field_simp [hsch.ne']
    linarith only [h2, e]
  have h3a_1 : 3 * a / P ≤ 1 := by
    rw [div_le_one hP0]
    have h1 : 3 * a ≤ P ^ (1 / 4 : ℝ) := (by have : 0 ≤ K * a := mul_nonneg hK0 ha0.le; nlinarith only [ha1, this, abs_nonneg innerC0] : 3 * a ≤ (20 + 4 * K * a + 2 * |innerC0|) * a).trans hKa_P14
    exact h1.trans hP14_le
  have hcut_small : (3 / 2 * K * Real.log P + |innerC0| + 1) / P ≤ 1 / 4 := by
    have h1 : 4 * (3 / 2 * K * Real.log P + |innerC0| + 1) ≤ (20 + 4 * K * a + 2 * |innerC0|) * a := by
      have h1a : K * Real.log P ≤ K * a := mul_le_mul_of_nonneg_left hlogPa hK0
      have h1b : 6 * K * a ≤ 4 * K * a * a := by
        have : 0 ≤ K * a := mul_nonneg hK0 ha0.le; nlinarith only [ha5, this]
      nlinarith only [h1a, h1b, ha5, abs_nonneg innerC0]
    have h2 : 4 * (3 / 2 * K * Real.log P + |innerC0| + 1) ≤ P := (h1.trans hKa_P14).trans hP14_le
    rw [div_le_iff₀ hP0]; linarith only [h2]
  have hxc_lo : 1 / 2 ≤ cutPoint (-K) P := by
    unfold cutPoint
    have h1 : (-K * Real.log P - innerC0) / P ≥ -(3 / 2 * K * Real.log P + |innerC0| + 1) / P := by
      rw [ge_iff_le]; apply div_le_div_of_nonneg_right _ hP0.le
      have : 0 ≤ K * Real.log P := mul_nonneg hK0 hlogP0.le
      linarith only [le_abs_self innerC0, this]
    rw [neg_div] at h1
    linarith only [h1, hcut_small]
  have hxc_le1 : cutPoint (-K) P ≤ 1 := by
    unfold cutPoint; have hc := innerC0_bounds
    have h1 : -K * Real.log P - innerC0 ≤ 0 := by nlinarith only [hK20, hlogP10, hc.1]
    linarith only [div_nonpos_of_nonpos_of_nonneg h1 hP0.le]
  have hxm1_pos : 0 ≤ cutPoint (-K) P - 1 / P := by
    have h1P : 1 / P ≤ 1 / 4 := by rw [div_le_iff₀ hP0]; linarith only [hP1e8]
    linarith only [hxc_lo, h1P]
  have hxKin_1 : 1 ≤ cutPoint Kin P := by
    unfold cutPoint; have hc := innerC0_bounds
    have h1 : 0 ≤ Kin * Real.log P - innerC0 := by nlinarith only [hKin10, hlogP10, hc.2]
    linarith only [div_nonneg h1 hP0.le]
  have hxK_1 : 1 ≤ cutPoint K P := hxKin_1.trans (cutPoint_mono hP1 hKin_le_K)
  have hxK32_2 : cutPoint (3 / 2 * K) P ≤ 2 := by
    unfold cutPoint
    have h1 : (3 / 2 * K * Real.log P - innerC0) / P ≤ (3 / 2 * K * Real.log P + |innerC0| + 1) / P := by
      apply div_le_div_of_nonneg_right _ hP0.le; linarith only [neg_le_abs innerC0]
    linarith only [h1, hcut_small]
  have hxKin32_2 : cutPoint (3 / 2 * Kin) P ≤ 2 :=
    (cutPoint_mono hP1 (by linarith only [hKin_le_K])).trans hxK32_2
  have hcold_small : 20 * a * ν⁻¹ * Cf * (Np.eval a + 1) ^ 2 ≤ P ^ 10 := by
    have hνi : ν⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν23]
    have hNp1 : Np.eval a + 1 ≤ 2 * P := by linarith only [hNp_P14.trans hP14_le, hP1]
    have h1 : (Np.eval a + 1) ^ 2 ≤ 4 * P ^ 2 := by
      have := pow_le_pow_left₀ (add_nonneg (Np.eval_nonneg ha0.le) zero_le_one) hNp1 2; linarith only [this]
    have h2 : 20 * a * ν⁻¹ * Cf ≤ 30 * P ^ 2 := by
      have h2a : 20 * a * ν⁻¹ ≤ 30 * a := by nlinarith only [hνi, ha0]
      have h2b : 30 * a * Cf ≤ 30 * P * P := by
        have := mul_le_mul (ha_P14.trans hP14_le) hCf_P hCf.le hP0.le; linarith only [this]
      have := mul_le_mul_of_nonneg_right h2a hCf.le
      linarith only [this, h2b]
    have h3 : 20 * a * ν⁻¹ * Cf * (Np.eval a + 1) ^ 2 ≤ 120 * P ^ 4 := by
      have := mul_le_mul h2 h1 (sq_nonneg _) (by positivity); linarith only [this]
    have h4 : 120 * P ^ 4 ≤ P ^ 10 := by
      have hP6 : 120 ≤ P ^ 6 := by
        have : P ≤ P ^ 6 := by simpa only [pow_one] using pow_le_pow_right₀ hP1 (show 1 ≤ 6 by omega)
        linarith only [hP1e8, this]
      have := mul_le_mul_of_nonneg_right hP6 (pow_nonneg hP0.le 4)
      have e : P ^ 6 * P ^ 4 = P ^ 10 := by ring
      linarith only [this, e]
    exact h3.trans h4
  have hcold_G_small : ν⁻¹ * Cf * P ^ (3 - K) * 8 ≤ P ^ (-4 : ℝ) := by
    have hνi : ν⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν23]
    have h1 : ν⁻¹ * Cf * 8 ≤ 12 * P := by nlinarith only [hνi, hCf_P, hCf]
    have h2 : P ^ (3 - K) ≤ P ^ (-17 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hK20])
    have h3 : 12 * P * P ^ (-17 : ℝ) ≤ P ^ (-4 : ℝ) := by
      rw [show 12 * P * P ^ (-17 : ℝ) = 12 * (P ^ (1 : ℝ) * P ^ (-17 : ℝ)) by rw [Real.rpow_one]; ring,
        ← Real.rpow_add hP0, show (1 : ℝ) + -17 = -4 + (-12 : ℝ) by norm_num, Real.rpow_add hP0]
      have h12 : 12 * P ^ (-12 : ℝ) ≤ 1 := by
        rw [show (-12 : ℝ) = -(12 : ℕ) by norm_num, Real.rpow_neg hP0.le, Real.rpow_natCast,
          show 12 * (P ^ 12)⁻¹ = 12 / P ^ 12 by ring, div_le_one (pow_pos hP0 12)]
        have : P ≤ P ^ 12 := by simpa only [pow_one] using pow_le_pow_right₀ hP1 (show 1 ≤ 12 by omega)
        linarith only [hP1e8, this]
      have hpos := Real.rpow_nonneg hP0.le (-4 : ℝ)
      nlinarith only [h12, hpos]
    have h4 := mul_le_mul h1 h2 (Real.rpow_nonneg hP0.le _) (by positivity)
    linarith only [h4, h3]
  have hEf_cold_1 : Cf * P ^ (3 - K) ≤ 1 / 10 := by
    have h1 : Cf * P ^ (3 - K) ≤ ν⁻¹ * Cf * P ^ (3 - K) * 8 := by
      have hν1_ge : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν1.le
      have hnn : 0 ≤ Cf * P ^ (3 - K) := by positivity
      have := le_mul_of_one_le_left hnn hν1_ge
      nlinarith only [this, hnn]
    have hP4 : P ^ (-4 : ℝ) ≤ 1 / 10 := by
      rw [show (-4 : ℝ) = -(4 : ℕ) by norm_num, Real.rpow_neg hP0.le, Real.rpow_natCast,
        inv_le_comm₀ (pow_pos hP0 4) (by norm_num)]
      have : P ≤ P ^ 4 := by simpa only [pow_one] using pow_le_pow_right₀ hP1 (show 1 ≤ 4 by omega)
      linarith only [hP1e8, this]
    exact (h1.trans hcold_G_small).trans hP4
  have hZ_P1 : (6 + |innerC0| + K * Real.log P) * Real.exp (-innerC0 - K * Real.log P) ≤ 1 / P := by
    rw [show -innerC0 - K * Real.log P = -innerC0 + -(K * Real.log P) by ring, Real.exp_add]
    have h1 : Real.exp (-(K * Real.log P)) = P ^ (-K) := by rw [Real.rpow_def_of_pos hP0]; congr 1; ring
    rw [h1]
    have h2 : 6 + |innerC0| + K * Real.log P ≤ P ^ (1 / 4 : ℝ) := by
      have h2a : 6 + |innerC0| + K * Real.log P ≤ 10 + K * a + |innerC0| := by
        have := mul_le_mul_of_nonneg_left hlogPa hK0
        linarith only [this]
      exact h2a.trans h10K_P14
    have h3 : Real.exp (-innerC0) ≤ P ^ (1 / 4 : ℝ) :=
      (hexpc0_F1.trans (by linarith only [hM_F1, hF1_ge1])).trans hM_le_P14
    have h4 : (6 + |innerC0| + K * Real.log P) * Real.exp (-innerC0) ≤ P :=
      (mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)).trans (hP14_sq.trans hP12_le)
    have h5 : P ^ (-K) ≤ P ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hK20])
    calc (6 + |innerC0| + K * Real.log P) * (Real.exp (-innerC0) * P ^ (-K))
        = ((6 + |innerC0| + K * Real.log P) * Real.exp (-innerC0)) * P ^ (-K) := by ring
      _ ≤ P * P ^ (-2 : ℝ) := mul_le_mul h4 h5 (Real.rpow_nonneg hP0.le _) hP0.le
      _ = P ^ (1 : ℝ) * P ^ (-2 : ℝ) := by rw [Real.rpow_one]
      _ = P ^ (-1 : ℝ) := by rw [← Real.rpow_add hP0]; norm_num
      _ = 1 / P := by rw [Real.rpow_neg_one, one_div]
  have hZ_P2 : Real.exp (-(K * Real.log P) / 4) ≤ 1 / P := by
    rw [one_div, ← Real.rpow_neg_one, Real.rpow_def_of_pos hP0, Real.exp_le_exp]
    nlinarith only [hK20, hlogP0]
  have hZ_exp_hi : Real.exp (-(K * Real.log P) / 2) ≤ 1 / 4 := by
    have h1 : -(K * Real.log P) / 2 ≤ -(K * Real.log P) / 4 := by nlinarith only [hK20, hlogP0]
    have h2 : 1 / P ≤ 1 / 4 := by rw [div_le_div_iff₀ hP0 (by norm_num)]; linarith only [hP1e8]
    exact ((Real.exp_le_exp.mpr h1).trans hZ_P2).trans h2
  have hCρ_Cpin_P14 : Cρ_poly.eval a * (Cpin + 1) + Np.eval a * Cpin ≤ P ^ (1 / 4 : ℝ) := by
    have h1 := PosPoly.eval_le_eval_one_mul_pow Cρ_poly ha1
    have h2 := PosPoly.eval_le_eval_one_mul_pow Np ha1
    have h3 : Cρ_poly.eval 1 * (Cpin + 1) + Np.eval 1 * Cpin ≤ Mconst := by
      have h3a : Cpin + 1 ≤ 2 * F1 := by linarith only [hCpin_F1, hF1_ge1]
      have h3b := mul_le_mul hCρ1_F2 h3a (by positivity) (by linarith only [hF2_ge1])
      have h3c := mul_le_mul hNp1_F2 hCpin_F1 hCpin.le (by linarith only [hF2_ge1])
      nlinarith only [h3b, h3c, hM_F1F2, hF1_ge1, hF2_ge1]
    have hd1 : a ^ Cρ_poly.deg ≤ a ^ Ddeg := pow_le_pow_right₀ ha1 (by rw [hD_def]; omega)
    have hd2 : a ^ Np.deg ≤ a ^ Ddeg := pow_le_pow_right₀ ha1 (by rw [hD_def]; omega)
    have h4 : Cρ_poly.eval a * (Cpin + 1) + Np.eval a * Cpin ≤
        (Cρ_poly.eval 1 * (Cpin + 1) + Np.eval 1 * Cpin) * a ^ Ddeg := by
      have h4a := mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left hd1 (Cρ_poly.eval_nonneg zero_le_one))) (by positivity : 0 ≤ Cpin + 1)
      have h4b := mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left hd2 (Np.eval_nonneg zero_le_one))) hCpin.le
      linarith only [h4a, h4b]
    exact (h4.trans (mul_le_mul_of_nonneg_right h3 (pow_nonneg ha0.le _))).trans hP_qtr
  have hcold_E_small : Cf * P ^ (4 - K) * (2 * NX_poly.eval a ^ 2 + 2 * Np.eval a ^ 2 + 1) ≤ 1 := by
    have h1 := PosPoly.eval_le_eval_one_mul_pow NX_poly ha1
    have h2 := PosPoly.eval_le_eval_one_mul_pow Np ha1
    have hNX2 : NX_poly.eval a ^ 2 ≤ F2 ^ 2 * a ^ Ddeg := by
      have h1a := pow_le_pow_left₀ (NX_poly.eval_nonneg ha0.le) h1 2
      rw [mul_pow, ← pow_mul] at h1a
      have h1b := pow_le_pow_left₀ (NX_poly.eval_nonneg zero_le_one) hNX1_F2 2
      have h1c : a ^ (NX_poly.deg * 2) ≤ a ^ Ddeg := pow_le_pow_right₀ ha1 (by rw [hD_def]; omega)
      exact h1a.trans (mul_le_mul h1b h1c (pow_nonneg ha0.le _) (sq_nonneg F2))
    have hNp2 : Np.eval a ^ 2 ≤ F2 ^ 2 * a ^ Ddeg := by
      have h2a := pow_le_pow_left₀ (Np.eval_nonneg ha0.le) h2 2
      rw [mul_pow, ← pow_mul] at h2a
      have h2b := pow_le_pow_left₀ (Np.eval_nonneg zero_le_one) hNp1_F2 2
      have h2c : a ^ (Np.deg * 2) ≤ a ^ Ddeg := pow_le_pow_right₀ ha1 (by rw [hD_def]; omega)
      exact h2a.trans (mul_le_mul h2b h2c (pow_nonneg ha0.le _) (sq_nonneg F2))
    have h1F2 : (1 : ℝ) ≤ F2 ^ 2 * a ^ Ddeg := by
      have h1a : 1 ≤ F2 ^ 2 := by nlinarith only [hF2_ge1]
      have h1b : 1 ≤ a ^ Ddeg := one_le_pow₀ ha1
      nlinarith only [h1a, h1b]
    have hsum : Cf * (2 * NX_poly.eval a ^ 2 + 2 * Np.eval a ^ 2 + 1) ≤ P := by
      have h3 : 2 * NX_poly.eval a ^ 2 + 2 * Np.eval a ^ 2 + 1 ≤ 5 * F2 ^ 2 * a ^ Ddeg := by linarith only [hNX2, hNp2, h1F2]
      have h4 := mul_le_mul hCf_F1 h3 (by positivity) (by linarith only [hF1_ge1])
      have h5 : 5 * F1 * F2 ^ 2 ≤ Mconst := by
        have hpos : 0 ≤ F1 * F2 ^ 2 := mul_nonneg (by linarith only [hF1_ge1]) (sq_nonneg F2)
        linarith only [hM_F1F2sq, hpos]
      have h6 : F1 * (5 * F2 ^ 2 * a ^ Ddeg) ≤ Mconst * a ^ Ddeg := by
        have := mul_le_mul_of_nonneg_right h5 (pow_nonneg ha0.le Ddeg); linarith only [this]
      exact (h4.trans h6).trans (hP_qtr.trans hP14_le)
    have hP4K : P ^ (4 - K) ≤ P ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hK20])
    calc Cf * P ^ (4 - K) * (2 * NX_poly.eval a ^ 2 + 2 * Np.eval a ^ 2 + 1)
        = (Cf * (2 * NX_poly.eval a ^ 2 + 2 * Np.eval a ^ 2 + 1)) * P ^ (4 - K) := by ring
      _ ≤ P * P ^ (-1 : ℝ) := mul_le_mul hsum hP4K (Real.rpow_nonneg hP0.le _) hP0.le
      _ = 1 := by rw [Real.rpow_neg_one, mul_inv_cancel₀ hP0.ne']
  have hPc : 4 * (|innerC0| + 1) ≤ P :=
    (by linarith only [hM_F1, hc0_F1, hF1_ge1] : 4 * (|innerC0| + 1) ≤ Mconst).trans (hM_le_P14.trans hP14_le)
  have hPpin : 4 * d0inv * Np.eval a * W1 ≤ P := by
    have hprod : d0inv * W1 ≤ F1 ^ 2 := by rw [sq]; exact mul_le_mul hd0_F1 hW1_F1 hW1 (by linarith only [hF1_ge1])
    have h1 : 4 * d0inv * W1 ≤ P ^ (1 / 4 : ℝ) := by
      have h1a : 4 * d0inv * W1 ≤ Mconst := by
        have hnn : 0 ≤ F1 ^ 2 := sq_nonneg F1
        linarith only [hM_F1sq, hprod, hnn]
      exact h1a.trans hM_le_P14
    calc 4 * d0inv * Np.eval a * W1 = (4 * d0inv * W1) * Np.eval a := by ring
      _ ≤ P ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ) := mul_le_mul h1 hNp_P14 (Np.eval_nonneg ha0.le) (by positivity)
      _ ≤ P := hP14_sq.trans hP12_le
  have hμ1_bound : Np.eval a * P ^ (-ν⁻¹) ≤ 1 := by
    have hν1_ge : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν1.le
    have hPν : P ^ (-ν⁻¹) ≤ P ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hν1_ge])
    calc Np.eval a * P ^ (-ν⁻¹) ≤ P * P ^ (-1 : ℝ) :=
          mul_le_mul (hNp_P14.trans hP14_le) hPν (Real.rpow_nonneg hP0.le _) hP0.le
      _ = 1 := by rw [Real.rpow_neg_one, mul_inv_cancel₀ hP0.ne']
  have hgw_exp : Real.exp (a * (K * Real.log P - innerC0) / P) ≤ 3 := by
    have h1 : a * (K * Real.log P - innerC0) / P ≤ 1 := by
      rw [div_le_one hP0]
      have h1a : K * Real.log P - innerC0 ≤ 20 + 4 * K * a + 2 * |innerC0| := by
        have : K * Real.log P ≤ K * a := mul_le_mul_of_nonneg_left hlogPa hK0
        have : -innerC0 ≤ |innerC0| := neg_le_abs innerC0
        have : 0 ≤ K * a := mul_nonneg hK0 ha0.le
        linarith only [‹K * Real.log P ≤ K * a›, ‹-innerC0 ≤ |innerC0|›, ‹0 ≤ K * a›, abs_nonneg innerC0]
      have h1b := mul_le_mul_of_nonneg_left h1a ha0.le
      linarith only [h1b, hKa_P14.trans hP14_le]
    exact (Real.exp_le_exp.mpr h1).trans (le_trans Real.exp_one_lt_d9.le (by norm_num))
  exact ⟨hCf_P, hCη_P14, hNpK_P14, h10K_P14, ha_P14, hNp_P14, hch_P14, h12Cf_P14, h3a_ch, h3a_1,
    hxc_lo, hxc_le1, hxm1_pos, hxKin_1, hxKin32_2, hxK_1, hxK32_2, hcold_small, hcold_G_small, hEf_cold_1,
    hZ_P1, hZ_P2, hZ_exp_hi, hCρ_Cpin_P14, hcold_E_small, hPc, hPpin, hμ1_bound, hgw_exp⟩

/-- Constant-size dominating polynomial `k ↦ C` at `k ∈ {0, d}` (avoids deep `PosPoly` DAGs). -/
private def polyDom (C : ℝ) (hC : 0 < C) (d : ℕ) : PosPoly where
  deg := d
  coeff := fun k => if k = 0 then C else if k = d then C else 0
  nonneg := fun k => by split_ifs <;> linarith only [hC]
  pos_zero := by simp [hC]
  vanish := fun k hk => by split_ifs <;> first | omega | rfl

private lemma polyDom_eval_ge (C : ℝ) (hC : 0 < C) (d : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    C * a ^ d ≤ (polyDom C hC d).eval a := by
  unfold PosPoly.eval
  have hmem : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
  have hle := Finset.single_le_sum (f := fun k => (polyDom C hC d).coeff k * a ^ k)
    (fun k _ => mul_nonneg ((polyDom C hC d).nonneg k) (pow_nonneg ha k)) hmem
  have hcd : (polyDom C hC d).coeff d = C := by simp [polyDom]
  rwa [hcd] at hle

private lemma polyDom_eval_le (C : ℝ) (hC : 0 < C) (d : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    (polyDom C hC d).eval a ≤ 2 * C * a ^ d := by
  unfold PosPoly.eval
  have ha0 : 0 ≤ a := by linarith only [ha]
  have h1 : ∀ k ∈ Finset.range (d + 1), (polyDom C hC d).coeff k * a ^ k ≤
      (if k = 0 then C * a ^ d else 0) + (if k = d then C * a ^ d else 0) := fun k _ => by
    simp only [polyDom]
    have hpow0 : (1 : ℝ) ≤ a ^ d := one_le_pow₀ ha
    by_cases h0 : k = 0
    · subst h0
      by_cases hd : (0 : ℕ) = d
      · subst hd; simp; linarith only [hC]
      · simp [hd]; nlinarith only [hC, hpow0]
    · by_cases hd : k = d
      · subst hd; simp [h0]
      · simp [h0, hd]
  calc ∑ k ∈ Finset.range (d + 1), (polyDom C hC d).coeff k * a ^ k
      ≤ ∑ k ∈ Finset.range (d + 1), ((if k = 0 then C * a ^ d else 0) + (if k = d then C * a ^ d else 0)) :=
        Finset.sum_le_sum h1
    _ = (∑ k ∈ Finset.range (d + 1), if k = 0 then C * a ^ d else 0) +
        (∑ k ∈ Finset.range (d + 1), if k = d then C * a ^ d else 0) := Finset.sum_add_distrib
    _ = C * a ^ d + C * a ^ d := by
        rw [Finset.sum_ite_eq' (Finset.range (d + 1)) 0, Finset.sum_ite_eq' (Finset.range (d + 1)) d]
        simp [Finset.mem_range]
    _ = 2 * C * a ^ d := by ring

set_option maxHeartbeats 400000 in
/-- Construct all 12 auxiliary `PosPoly` bounds needed by `uc8_pinned_of` as flat constant-size
`polyDom` polynomials (eliminating `whnf` blowup completely). -/
lemma pinned_polys_exist (Np Nfive : PosPoly) (K Cpin : ℝ)
    (hK20 : 20 ≤ K) (hCpin : 0 < Cpin) :
    ∃ (CD_poly Cρ_poly Cstrip_poly NX_poly Nlo_poly ND_poly NY0_poly NFa_poly
        Np1_poly Np2_poly NPhi_poly Ntot : PosPoly),
      ∀ a ≥ 1,
        (8 * (20 * a + 1002 + 2 * K * a * ((20 + 4 * K * a) * Np.eval a * (1 + K * a) ^ Np.deg +
            40040 * K ^ 2 * a ^ 3 + 6000 * a + 20)) + 40040 * K ^ 2 * a ^ 3 ≤ CD_poly.eval a) ∧
        ((16 * K * a + 20) * (20 * a + 2 + 2 * K * a * (CD_poly.eval a +
            (20 + 4 * K * a) * Np.eval a * (1 + K * a) ^ Np.deg +
            40040 * K ^ 2 * a ^ 3 + 6000 * a + 20)) + CD_poly.eval a + 20 ≤ Cρ_poly.eval a) ∧
        (4 * Cρ_poly.eval a + (4 * Cpin * Cρ_poly.eval a + 2 * Cpin * Np.eval a) + Np.eval a ≤
          Cstrip_poly.eval a) ∧
        (1000 * (Np.eval a + 1) ≤ NX_poly.eval a) ∧
        (200 * a * (Np.eval a + 1) ≤ Nlo_poly.eval a) ∧
        (1000 * (K * a + 1) * (Np.eval a + 1) ≤ ND_poly.eval a) ∧
        (Cstrip_poly.eval a + 7 * (K * a * Np.eval a + 1) * (Cstrip_poly.eval a + 1) ≤ NY0_poly.eval a) ∧
        (2 + 13 * (K * a * Np.eval a + 1) ≤ NFa_poly.eval a) ∧
        (NX_poly.eval a + 208 + 4 ≤ Np1_poly.eval a) ∧
        (ND_poly.eval a + 1000 * a + 15000 ≤ Np2_poly.eval a) ∧
        (NY0_poly.eval a + 3 * NFa_poly.eval a + 4 ≤ NPhi_poly.eval a) ∧
        (NY0_poly.eval a ≤ Ntot.eval a ∧
         NX_poly.eval a ≤ Ntot.eval a ∧
         Nlo_poly.eval a ≤ Ntot.eval a ∧
         ND_poly.eval a ≤ Ntot.eval a ∧
         Np1_poly.eval a ≤ Ntot.eval a ∧
         Np2_poly.eval a ≤ Ntot.eval a ∧
         16 * CD_poly.eval a + 2 ≤ Ntot.eval a ∧
         200 ≤ Ntot.eval a ∧
         NPhi_poly.eval a ≤ Ntot.eval a ∧
         2 * NPhi_poly.eval a * Nfive.eval a * Nlo_poly.eval a ≤ Ntot.eval a) := by
  have hK0 : 0 < K := by linarith only [hK20]
  obtain ⟨n1, hn1_eq⟩ : ∃ x : ℝ, x = Np.eval 1 := ⟨_, rfl⟩
  obtain ⟨f1, hf1_eq⟩ : ∃ x : ℝ, x = Nfive.eval 1 := ⟨_, rfl⟩
  set d : ℕ := Np.deg
  set df : ℕ := Nfive.deg
  have hn1 : 0 < n1 := by rw [hn1_eq]; exact Np.eval_pos zero_le_one
  have hf1 : 0 < f1 := by rw [hf1_eq]; exact Nfive.eval_pos zero_le_one
  obtain ⟨C_CF, hC_CF_eq⟩ : ∃ x : ℝ, x = (20 + 4 * K) * n1 * (1 + K) ^ d + 40040 * K ^ 2 + 6020 := ⟨_, rfl⟩
  have hCCF : 0 < C_CF := by
    have h1 : 0 < (20 + 4 * K) * n1 * (1 + K) ^ d := by positivity
    have h2 : 0 ≤ 40040 * K ^ 2 := by positivity
    rw [hC_CF_eq]; linarith only [h1, h2]
  obtain ⟨M_CD, hM_CD_eq⟩ : ∃ x : ℝ, x = 8176 + 16 * K * C_CF + 40040 * K ^ 2 := ⟨_, rfl⟩
  have hMCD : 0 < M_CD := by
    have h1 : 0 < 16 * K * C_CF := mul_pos (mul_pos (by norm_num) hK0) hCCF
    have h2 : 0 ≤ 40040 * K ^ 2 := by positivity
    rw [hM_CD_eq]; linarith only [h1, h2]
  obtain ⟨M_Cρ, hM_Cρ_eq⟩ : ∃ x : ℝ, x = (16 * K + 20) * (22 + 2 * K * (2 * M_CD + C_CF)) + 2 * M_CD + 20 := ⟨_, rfl⟩
  have hMCρ : 0 < M_Cρ := by
    have h1 : 0 < 2 * K * (2 * M_CD + C_CF) := mul_pos (mul_pos two_pos hK0) (by linarith only [hMCD, hCCF])
    have h2 : 0 < (16 * K + 20) * (22 + 2 * K * (2 * M_CD + C_CF)) := mul_pos (by linarith only [hK0]) (by linarith only [h1])
    rw [hM_Cρ_eq]; linarith only [h2, hMCD]
  obtain ⟨M_Cstrip, hM_Cstrip_eq⟩ : ∃ x : ℝ, x = (4 + 4 * Cpin) * (2 * M_Cρ) + (2 * Cpin + 1) * n1 := ⟨_, rfl⟩
  have hMCstrip : 0 < M_Cstrip := by
    have h1 : 0 < (4 + 4 * Cpin) * (2 * M_Cρ) := mul_pos (by linarith only [hCpin]) (by linarith only [hMCρ])
    have h2 : 0 < (2 * Cpin + 1) * n1 := mul_pos (by linarith only [hCpin]) hn1
    rw [hM_Cstrip_eq]; linarith only [h1, h2]
  obtain ⟨M_NX, hM_NX_eq⟩ : ∃ x : ℝ, x = 1000 * (n1 + 1) := ⟨_, rfl⟩
  have hMNX : 0 < M_NX := by rw [hM_NX_eq]; linarith only [hn1]
  obtain ⟨M_Nlo, hM_Nlo_eq⟩ : ∃ x : ℝ, x = 200 * (n1 + 1) := ⟨_, rfl⟩
  have hMNlo : 0 < M_Nlo := by rw [hM_Nlo_eq]; linarith only [hn1]
  obtain ⟨M_ND, hM_ND_eq⟩ : ∃ x : ℝ, x = 1000 * (K + 1) * (n1 + 1) := ⟨_, rfl⟩
  have hMND : 0 < M_ND := by
    rw [hM_ND_eq]; exact mul_pos (mul_pos (by norm_num) (by linarith only [hK0])) (by linarith only [hn1])
  obtain ⟨M_NY0, hM_NY0_eq⟩ : ∃ x : ℝ, x = 2 * M_Cstrip + 7 * (K * n1 + 1) * (2 * M_Cstrip + 1) := ⟨_, rfl⟩
  have hMNY0 : 0 < M_NY0 := by
    have h1 : 0 < 7 * (K * n1 + 1) * (2 * M_Cstrip + 1) :=
      mul_pos (mul_pos (by norm_num) (by have := mul_pos hK0 hn1; linarith only [this])) (by linarith only [hMCstrip])
    rw [hM_NY0_eq]; linarith only [hMCstrip, h1]
  obtain ⟨M_NFa, hM_NFa_eq⟩ : ∃ x : ℝ, x = 15 + 13 * K * n1 := ⟨_, rfl⟩
  have hMNFa : 0 < M_NFa := by have := mul_pos hK0 hn1; rw [hM_NFa_eq]; linarith only [this]
  obtain ⟨M_Np1, hM_Np1_eq⟩ : ∃ x : ℝ, x = 2 * M_NX + 212 := ⟨_, rfl⟩
  have hMNp1 : 0 < M_Np1 := by rw [hM_Np1_eq]; linarith only [hMNX]
  obtain ⟨M_Np2, hM_Np2_eq⟩ : ∃ x : ℝ, x = 2 * M_ND + 16000 := ⟨_, rfl⟩
  have hMNp2 : 0 < M_Np2 := by rw [hM_Np2_eq]; linarith only [hMND]
  obtain ⟨M_NPhi, hM_NPhi_eq⟩ : ∃ x : ℝ, x = 2 * M_NY0 + 6 * M_NFa + 4 := ⟨_, rfl⟩
  have hMNPhi : 0 < M_NPhi := by rw [hM_NPhi_eq]; linarith only [hMNY0, hMNFa]
  obtain ⟨M_Ntot, hM_Ntot_eq⟩ : ∃ x : ℝ, x = 2 * M_NY0 + 2 * M_NX + 2 * M_Nlo + 2 * M_ND + 2 * M_Np1 + 2 * M_Np2 +
    32 * M_CD + 202 + 2 * M_NPhi + 8 * M_NPhi * f1 * M_Nlo := ⟨_, rfl⟩
  have hT_pos : 0 ≤ 8 * M_NPhi * f1 * M_Nlo :=
    (mul_pos (mul_pos (mul_pos (by norm_num) hMNPhi) hf1) hMNlo).le
  have hMNtot : 0 < M_Ntot := by
    rw [hM_Ntot_eq]; linarith only [hMNY0, hMNX, hMNlo, hMND, hMNp1, hMNp2, hMCD, hMNPhi, hT_pos]
  refine ⟨polyDom M_CD hMCD (2 * d + 4), polyDom M_Cρ hMCρ (2 * d + 6),
    polyDom M_Cstrip hMCstrip (2 * d + 6), polyDom M_NX hMNX d,
    polyDom M_Nlo hMNlo (d + 1), polyDom M_ND hMND (d + 1),
    polyDom M_NY0 hMNY0 (3 * d + 7), polyDom M_NFa hMNFa (d + 1),
    polyDom M_Np1 hMNp1 d, polyDom M_Np2 hMNp2 (d + 1),
    polyDom M_NPhi hMNPhi (3 * d + 7), polyDom M_Ntot hMNtot (4 * d + df + 8),
    fun a ha1 => ?_⟩
  have ha0 : 0 ≤ a := by linarith only [ha1]
  have hNp_a : Np.eval a ≤ n1 * a ^ d := by rw [hn1_eq]; exact PosPoly.eval_le_eval_one_mul_pow Np ha1
  have hNfive_a : Nfive.eval a ≤ f1 * a ^ df := by rw [hf1_eq]; exact PosPoly.eval_le_eval_one_mul_pow Nfive ha1
  have hpow : ∀ {k m : ℕ}, k ≤ m → a ^ k ≤ a ^ m := fun h => pow_le_pow_right₀ ha1 h
  have h1ad : (1 : ℝ) ≤ a ^ d := one_le_pow₀ ha1
  have h1a3 : (1 : ℝ) ≤ a ^ 3 := one_le_pow₀ ha1
  have ha_a3 : a ≤ a ^ 3 := by simpa only [pow_one] using hpow (show 1 ≤ 3 by omega)
  have h1K_pow : (1 + K * a) ^ d ≤ (1 + K) ^ d * a ^ d := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith only [ha1, hK0]) d
  have hCF_bd : (20 + 4 * K * a) * Np.eval a * (1 + K * a) ^ d + 40040 * K ^ 2 * a ^ 3 + 6000 * a + 20 ≤
      C_CF * a ^ (2 * d + 3) := by
    have ht1 : (20 + 4 * K * a) * Np.eval a * (1 + K * a) ^ d ≤
        (20 + 4 * K) * n1 * (1 + K) ^ d * a ^ (2 * d + 1) := by
      have h1 : 20 + 4 * K * a ≤ (20 + 4 * K) * a := by nlinarith only [ha1, hK0]
      have h2 : (20 + 4 * K * a) * Np.eval a ≤ ((20 + 4 * K) * a) * (n1 * a ^ d) :=
        mul_le_mul h1 hNp_a (Np.eval_nonneg ha0) (by positivity)
      have h3 := mul_le_mul h2 h1K_pow (by positivity) (by positivity)
      have e : ((20 + 4 * K) * a) * (n1 * a ^ d) * ((1 + K) ^ d * a ^ d) =
          (20 + 4 * K) * n1 * (1 + K) ^ d * a ^ (2 * d + 1) := by
        rw [show 2 * d + 1 = d + d + 1 by omega, pow_add, pow_add, pow_one]; ring
      linarith only [h3, e]
    have ht1' := ht1.trans (mul_le_mul_of_nonneg_left (hpow (show 2 * d + 1 ≤ 2 * d + 3 by omega)) (by positivity))
    have ht2 : 40040 * K ^ 2 * a ^ 3 + 6000 * a + 20 ≤ (40040 * K ^ 2 + 6020) * a ^ (2 * d + 3) := by
      have h1 : 40040 * K ^ 2 * a ^ 3 + 6000 * a + 20 ≤ (40040 * K ^ 2 + 6020) * a ^ 3 := by
        linarith only [ha_a3, h1a3]
      exact h1.trans (mul_le_mul_of_nonneg_left (hpow (show 3 ≤ 2 * d + 3 by omega)) (by positivity))
    rw [hC_CF_eq]; linarith only [ht1', ht2]
  have hCD_ub : (polyDom M_CD hMCD (2 * d + 4)).eval a ≤ 2 * M_CD * a ^ (2 * d + 4) :=
    polyDom_eval_le M_CD hMCD (2 * d + 4) ha1
  have hCD : 8 * (20 * a + 1002 + 2 * K * a * ((20 + 4 * K * a) * Np.eval a * (1 + K * a) ^ d +
      40040 * K ^ 2 * a ^ 3 + 6000 * a + 20)) + 40040 * K ^ 2 * a ^ 3 ≤
      (polyDom M_CD hMCD (2 * d + 4)).eval a := by
    refine le_trans ?_ (polyDom_eval_ge M_CD hMCD (2 * d + 4) ha0)
    have h1 : 8 * (20 * a + 1002) ≤ 8176 * a ^ (2 * d + 4) := by
      have h1a : 1 ≤ a ^ (2 * d + 4) := one_le_pow₀ ha1
      have h1b : a ≤ a ^ (2 * d + 4) := by simpa only [pow_one] using hpow (show 1 ≤ 2 * d + 4 by omega)
      linarith only [h1a, h1b]
    have h2 : 16 * K * a * ((20 + 4 * K * a) * Np.eval a * (1 + K * a) ^ d + 40040 * K ^ 2 * a ^ 3 + 6000 * a + 20) ≤
        16 * K * C_CF * a ^ (2 * d + 4) := by
      have h2a := mul_le_mul_of_nonneg_left hCF_bd (show 0 ≤ 16 * K * a by positivity)
      have e : 16 * K * a * (C_CF * a ^ (2 * d + 3)) = 16 * K * C_CF * a ^ (2 * d + 4) := by
        rw [show 2 * d + 4 = (2 * d + 3) + 1 by omega, pow_succ]; ring
      linarith only [h2a, e]
    have h3 : 40040 * K ^ 2 * a ^ 3 ≤ 40040 * K ^ 2 * a ^ (2 * d + 4) :=
      mul_le_mul_of_nonneg_left (hpow (show 3 ≤ 2 * d + 4 by omega)) (by positivity)
    rw [hM_CD_eq]; linarith only [h1, h2, h3]
  have hCρ_ub : (polyDom M_Cρ hMCρ (2 * d + 6)).eval a ≤ 2 * M_Cρ * a ^ (2 * d + 6) :=
    polyDom_eval_le M_Cρ hMCρ (2 * d + 6) ha1
  have hCρ : (16 * K * a + 20) * (20 * a + 2 + 2 * K * a * ((polyDom M_CD hMCD (2 * d + 4)).eval a +
      (20 + 4 * K * a) * Np.eval a * (1 + K * a) ^ d + 40040 * K ^ 2 * a ^ 3 + 6000 * a + 20)) +
      (polyDom M_CD hMCD (2 * d + 4)).eval a + 20 ≤ (polyDom M_Cρ hMCρ (2 * d + 6)).eval a := by
    refine le_trans ?_ (polyDom_eval_ge M_Cρ hMCρ (2 * d + 6) ha0)
    have hCF4 : (20 + 4 * K * a) * Np.eval a * (1 + K * a) ^ d + 40040 * K ^ 2 * a ^ 3 + 6000 * a + 20 ≤
        C_CF * a ^ (2 * d + 4) :=
      hCF_bd.trans (mul_le_mul_of_nonneg_left (hpow (show 2 * d + 3 ≤ 2 * d + 4 by omega)) hCCF.le)
    have hsum1 : 20 * a + 2 + 2 * K * a * ((polyDom M_CD hMCD (2 * d + 4)).eval a +
        (20 + 4 * K * a) * Np.eval a * (1 + K * a) ^ d + 40040 * K ^ 2 * a ^ 3 + 6000 * a + 20) ≤
        (22 + 2 * K * (2 * M_CD + C_CF)) * a ^ (2 * d + 5) := by
      have ha5 : a ≤ a ^ (2 * d + 5) := by simpa only [pow_one] using hpow (show 1 ≤ 2 * d + 5 by omega)
      have h15 : (1 : ℝ) ≤ a ^ (2 * d + 5) := one_le_pow₀ ha1
      have hmul := mul_le_mul_of_nonneg_left (show (polyDom M_CD hMCD (2 * d + 4)).eval a +
          ((20 + 4 * K * a) * Np.eval a * (1 + K * a) ^ d + 40040 * K ^ 2 * a ^ 3 + 6000 * a + 20) ≤
          (2 * M_CD + C_CF) * a ^ (2 * d + 4) by linarith only [hCD_ub, hCF4]) (show 0 ≤ 2 * K * a by positivity)
      have e : 2 * K * a * ((2 * M_CD + C_CF) * a ^ (2 * d + 4)) =
          2 * K * (2 * M_CD + C_CF) * a ^ (2 * d + 5) := by
        rw [show 2 * d + 5 = (2 * d + 4) + 1 by omega, pow_succ]; ring
      linarith only [ha5, h15, hmul, e]
    have hprod1 : (16 * K * a + 20) * (20 * a + 2 + 2 * K * a * ((polyDom M_CD hMCD (2 * d + 4)).eval a +
        (20 + 4 * K * a) * Np.eval a * (1 + K * a) ^ d + 40040 * K ^ 2 * a ^ 3 + 6000 * a + 20)) ≤
        (16 * K + 20) * (22 + 2 * K * (2 * M_CD + C_CF)) * a ^ (2 * d + 6) := by
      have h1 : 16 * K * a + 20 ≤ (16 * K + 20) * a := by nlinarith only [ha1]
      have h2 := mul_le_mul h1 hsum1 (by have := (polyDom M_CD hMCD (2 * d + 4)).eval_nonneg ha0; have := Np.eval_nonneg ha0; positivity) (by positivity)
      have e : (16 * K + 20) * a * ((22 + 2 * K * (2 * M_CD + C_CF)) * a ^ (2 * d + 5)) =
          (16 * K + 20) * (22 + 2 * K * (2 * M_CD + C_CF)) * a ^ (2 * d + 6) := by
        rw [show 2 * d + 6 = (2 * d + 5) + 1 by omega, pow_succ]; ring
      linarith only [h2, e]
    have htail : (polyDom M_CD hMCD (2 * d + 4)).eval a + 20 ≤ (2 * M_CD + 20) * a ^ (2 * d + 6) := by
      have h1 := hCD_ub.trans (mul_le_mul_of_nonneg_left (hpow (show 2 * d + 4 ≤ 2 * d + 6 by omega)) (by positivity))
      have h2 : (1 : ℝ) ≤ a ^ (2 * d + 6) := one_le_pow₀ ha1
      linarith only [h1, h2]
    rw [hM_Cρ_eq]; linarith only [hprod1, htail]
  have hCstrip_ub : (polyDom M_Cstrip hMCstrip (2 * d + 6)).eval a ≤ 2 * M_Cstrip * a ^ (2 * d + 6) :=
    polyDom_eval_le M_Cstrip hMCstrip (2 * d + 6) ha1
  have hCstrip : 4 * (polyDom M_Cρ hMCρ (2 * d + 6)).eval a +
      (4 * Cpin * (polyDom M_Cρ hMCρ (2 * d + 6)).eval a + 2 * Cpin * Np.eval a) + Np.eval a ≤
      (polyDom M_Cstrip hMCstrip (2 * d + 6)).eval a := by
    refine le_trans ?_ (polyDom_eval_ge M_Cstrip hMCstrip (2 * d + 6) ha0)
    have hNp6 : Np.eval a ≤ n1 * a ^ (2 * d + 6) :=
      hNp_a.trans (mul_le_mul_of_nonneg_left (hpow (show d ≤ 2 * d + 6 by omega)) hn1.le)
    have h1 := mul_le_mul_of_nonneg_left hCρ_ub (show 0 ≤ 4 + 4 * Cpin by positivity)
    have h2 := mul_le_mul_of_nonneg_left hNp6 (show 0 ≤ 2 * Cpin + 1 by positivity)
    rw [hM_Cstrip_eq]; linarith only [h1, h2]
  have hNX_ub : (polyDom M_NX hMNX d).eval a ≤ 2 * M_NX * a ^ d := polyDom_eval_le M_NX hMNX d ha1
  have hNX : 1000 * (Np.eval a + 1) ≤ (polyDom M_NX hMNX d).eval a :=
    (by rw [hM_NX_eq]; linarith only [hNp_a, h1ad] : 1000 * (Np.eval a + 1) ≤ M_NX * a ^ d).trans
      (polyDom_eval_ge M_NX hMNX d ha0)
  have hNlo_ub : (polyDom M_Nlo hMNlo (d + 1)).eval a ≤ 2 * M_Nlo * a ^ (d + 1) :=
    polyDom_eval_le M_Nlo hMNlo (d + 1) ha1
  have hNlo : 200 * a * (Np.eval a + 1) ≤ (polyDom M_Nlo hMNlo (d + 1)).eval a := by
    refine le_trans ?_ (polyDom_eval_ge M_Nlo hMNlo (d + 1) ha0)
    have h1 := mul_le_mul_of_nonneg_left (show Np.eval a + 1 ≤ (n1 + 1) * a ^ d by linarith only [hNp_a, h1ad])
      (show 0 ≤ 200 * a by positivity)
    have e : 200 * a * ((n1 + 1) * a ^ d) = M_Nlo * a ^ (d + 1) := by rw [hM_Nlo_eq]; rw [pow_succ]; ring
    linarith only [h1, e]
  have hND_ub : (polyDom M_ND hMND (d + 1)).eval a ≤ 2 * M_ND * a ^ (d + 1) :=
    polyDom_eval_le M_ND hMND (d + 1) ha1
  have hND : 1000 * (K * a + 1) * (Np.eval a + 1) ≤ (polyDom M_ND hMND (d + 1)).eval a := by
    refine le_trans ?_ (polyDom_eval_ge M_ND hMND (d + 1) ha0)
    have h1 : K * a + 1 ≤ (K + 1) * a := by nlinarith only [ha1]
    have h2 : Np.eval a + 1 ≤ (n1 + 1) * a ^ d := by linarith only [hNp_a, h1ad]
    have h3 := mul_le_mul h1 h2 (by have := Np.eval_nonneg ha0; positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1000)
    have e : 1000 * ((K + 1) * a * ((n1 + 1) * a ^ d)) = M_ND * a ^ (d + 1) := by rw [hM_ND_eq]; rw [pow_succ]; ring
    linarith only [h4, e]
  have hKaNp : K * a * Np.eval a + 1 ≤ (K * n1 + 1) * a ^ (d + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hNp_a (show 0 ≤ K * a by positivity)
    have e : K * a * (n1 * a ^ d) = K * n1 * a ^ (d + 1) := by rw [pow_succ]; ring
    have h1d : (1 : ℝ) ≤ a ^ (d + 1) := one_le_pow₀ ha1
    linarith only [h1, e, h1d]
  have hNY0_ub : (polyDom M_NY0 hMNY0 (3 * d + 7)).eval a ≤ 2 * M_NY0 * a ^ (3 * d + 7) :=
    polyDom_eval_le M_NY0 hMNY0 (3 * d + 7) ha1
  have hNY0 : (polyDom M_Cstrip hMCstrip (2 * d + 6)).eval a +
      7 * (K * a * Np.eval a + 1) * ((polyDom M_Cstrip hMCstrip (2 * d + 6)).eval a + 1) ≤
      (polyDom M_NY0 hMNY0 (3 * d + 7)).eval a := by
    refine le_trans ?_ (polyDom_eval_ge M_NY0 hMNY0 (3 * d + 7) ha0)
    have h1 : (polyDom M_Cstrip hMCstrip (2 * d + 6)).eval a ≤ 2 * M_Cstrip * a ^ (3 * d + 7) :=
      hCstrip_ub.trans (mul_le_mul_of_nonneg_left (hpow (show 2 * d + 6 ≤ 3 * d + 7 by omega)) (by positivity))
    have h2 : (polyDom M_Cstrip hMCstrip (2 * d + 6)).eval a + 1 ≤ (2 * M_Cstrip + 1) * a ^ (2 * d + 6) := by
      have : (1 : ℝ) ≤ a ^ (2 * d + 6) := one_le_pow₀ ha1; linarith only [hCstrip_ub, this]
    have h3 := mul_le_mul hKaNp h2 (by have := (polyDom M_Cstrip hMCstrip (2 * d + 6)).eval_nonneg ha0; positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 7)
    have e : 7 * ((K * n1 + 1) * a ^ (d + 1) * ((2 * M_Cstrip + 1) * a ^ (2 * d + 6))) =
        7 * (K * n1 + 1) * (2 * M_Cstrip + 1) * a ^ (3 * d + 7) := by
      rw [show 3 * d + 7 = (d + 1) + (2 * d + 6) by omega, pow_add]; ring
    rw [hM_NY0_eq]; linarith only [h1, h4, e]
  have hNFa_ub : (polyDom M_NFa hMNFa (d + 1)).eval a ≤ 2 * M_NFa * a ^ (d + 1) :=
    polyDom_eval_le M_NFa hMNFa (d + 1) ha1
  have hNFa : 2 + 13 * (K * a * Np.eval a + 1) ≤ (polyDom M_NFa hMNFa (d + 1)).eval a := by
    refine le_trans ?_ (polyDom_eval_ge M_NFa hMNFa (d + 1) ha0)
    have h1d : (1 : ℝ) ≤ a ^ (d + 1) := one_le_pow₀ ha1
    rw [hM_NFa_eq]; linarith only [hKaNp, h1d]
  have hNp1_ub : (polyDom M_Np1 hMNp1 d).eval a ≤ 2 * M_Np1 * a ^ d := polyDom_eval_le M_Np1 hMNp1 d ha1
  have hNp1_b : (polyDom M_NX hMNX d).eval a + 208 + 4 ≤ (polyDom M_Np1 hMNp1 d).eval a :=
    (by rw [hM_Np1_eq]; linarith only [hNX_ub, h1ad] : (polyDom M_NX hMNX d).eval a + 208 + 4 ≤ M_Np1 * a ^ d).trans
      (polyDom_eval_ge M_Np1 hMNp1 d ha0)
  have hNp2_ub : (polyDom M_Np2 hMNp2 (d + 1)).eval a ≤ 2 * M_Np2 * a ^ (d + 1) :=
    polyDom_eval_le M_Np2 hMNp2 (d + 1) ha1
  have hNp2_b : (polyDom M_ND hMND (d + 1)).eval a + 1000 * a + 15000 ≤ (polyDom M_Np2 hMNp2 (d + 1)).eval a := by
    refine le_trans ?_ (polyDom_eval_ge M_Np2 hMNp2 (d + 1) ha0)
    have ha_d1 : a ≤ a ^ (d + 1) := by simpa only [pow_one] using hpow (show 1 ≤ d + 1 by omega)
    have h1_d1 : (1 : ℝ) ≤ a ^ (d + 1) := one_le_pow₀ ha1
    rw [hM_Np2_eq]; linarith only [hND_ub, ha_d1, h1_d1]
  have hNPhi_ub : (polyDom M_NPhi hMNPhi (3 * d + 7)).eval a ≤ 2 * M_NPhi * a ^ (3 * d + 7) :=
    polyDom_eval_le M_NPhi hMNPhi (3 * d + 7) ha1
  have hNPhi_b : (polyDom M_NY0 hMNY0 (3 * d + 7)).eval a + 3 * (polyDom M_NFa hMNFa (d + 1)).eval a + 4 ≤
      (polyDom M_NPhi hMNPhi (3 * d + 7)).eval a := by
    refine le_trans ?_ (polyDom_eval_ge M_NPhi hMNPhi (3 * d + 7) ha0)
    have h1 := hNFa_ub.trans (mul_le_mul_of_nonneg_left (hpow (show d + 1 ≤ 3 * d + 7 by omega)) (by positivity))
    have h2 : (1 : ℝ) ≤ a ^ (3 * d + 7) := one_le_pow₀ ha1
    rw [hM_NPhi_eq]; linarith only [hNY0_ub, h1, h2]
  have htot_lb := polyDom_eval_ge M_Ntot hMNtot (4 * d + df + 8) ha0
  have hpowT : (1 : ℝ) ≤ a ^ (4 * d + df + 8) := one_le_pow₀ ha1
  have h0T : 0 ≤ a ^ (4 * d + df + 8) := by positivity
  have hM_le : ∀ {c : ℝ}, c ≤ M_Ntot → c * a ^ (4 * d + df + 8) ≤ (polyDom M_Ntot hMNtot (4 * d + df + 8)).eval a :=
    fun hc => (mul_le_mul_of_nonneg_right hc h0T).trans htot_lb
  refine ⟨hCD, hCρ, hCstrip, hNX, hNlo, hND, hNY0, hNFa, hNp1_b, hNp2_b, hNPhi_b,
    (hNY0_ub.trans (mul_le_mul_of_nonneg_left (hpow (by omega)) (by linarith only [hMNY0]))).trans (hM_le (by rw [hM_Ntot_eq]; linarith only [hMNX, hMNlo, hMND, hMNp1, hMNp2, hMCD, hMNPhi, hT_pos])),
    (hNX_ub.trans (mul_le_mul_of_nonneg_left (hpow (by omega)) (by linarith only [hMNX]))).trans (hM_le (by rw [hM_Ntot_eq]; linarith only [hMNY0, hMNlo, hMND, hMNp1, hMNp2, hMCD, hMNPhi, hT_pos])),
    (hNlo_ub.trans (mul_le_mul_of_nonneg_left (hpow (by omega)) (by linarith only [hMNlo]))).trans (hM_le (by rw [hM_Ntot_eq]; linarith only [hMNY0, hMNX, hMND, hMNp1, hMNp2, hMCD, hMNPhi, hT_pos])),
    (hND_ub.trans (mul_le_mul_of_nonneg_left (hpow (by omega)) (by linarith only [hMND]))).trans (hM_le (by rw [hM_Ntot_eq]; linarith only [hMNY0, hMNX, hMNlo, hMNp1, hMNp2, hMCD, hMNPhi, hT_pos])),
    (hNp1_ub.trans (mul_le_mul_of_nonneg_left (hpow (by omega)) (by linarith only [hMNp1]))).trans (hM_le (by rw [hM_Ntot_eq]; linarith only [hMNY0, hMNX, hMNlo, hMND, hMNp2, hMCD, hMNPhi, hT_pos])),
    (hNp2_ub.trans (mul_le_mul_of_nonneg_left (hpow (by omega)) (by linarith only [hMNp2]))).trans (hM_le (by rw [hM_Ntot_eq]; linarith only [hMNY0, hMNX, hMNlo, hMND, hMNp1, hMCD, hMNPhi, hT_pos])),
    (by have h1 := hCD_ub.trans (mul_le_mul_of_nonneg_left (hpow (show 2 * d + 4 ≤ 4 * d + df + 8 by omega)) (by linarith only [hMCD]))
        linarith only [h1, hpowT] : 16 * (polyDom M_CD hMCD (2 * d + 4)).eval a + 2 ≤ (32 * M_CD + 202) * a ^ (4 * d + df + 8)).trans
      (hM_le (by rw [hM_Ntot_eq]; linarith only [hMNY0, hMNX, hMNlo, hMND, hMNp1, hMNp2, hMNPhi, hT_pos])),
    (by linarith only [hpowT] : (200 : ℝ) ≤ 202 * a ^ (4 * d + df + 8)).trans
      (hM_le (by rw [hM_Ntot_eq]; linarith only [hMNY0, hMNX, hMNlo, hMND, hMNp1, hMNp2, hMCD, hMNPhi, hT_pos])),
    (hNPhi_ub.trans (mul_le_mul_of_nonneg_left (hpow (by omega)) (by linarith only [hMNPhi]))).trans (hM_le (by rw [hM_Ntot_eq]; linarith only [hMNY0, hMNX, hMNlo, hMND, hMNp1, hMNp2, hMCD, hT_pos])),
    ?_⟩
  have hprod : 2 * (polyDom M_NPhi hMNPhi (3 * d + 7)).eval a * Nfive.eval a * (polyDom M_Nlo hMNlo (d + 1)).eval a ≤
      (8 * M_NPhi * f1 * M_Nlo) * a ^ (4 * d + df + 8) := by
    have h1 := mul_le_mul hNPhi_ub hNfive_a (Nfive.eval_nonneg ha0) (mul_nonneg (by linarith only [hMNPhi]) (pow_nonneg ha0 _))
    have h2 := mul_le_mul h1 hNlo_ub ((polyDom M_Nlo hMNlo (d + 1)).eval_nonneg ha0) (mul_nonneg (mul_nonneg (by linarith only [hMNPhi]) (pow_nonneg ha0 _)) (mul_nonneg hf1.le (pow_nonneg ha0 _)))
    have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)
    have e : 2 * (2 * M_NPhi * a ^ (3 * d + 7) * (f1 * a ^ df) * (2 * M_Nlo * a ^ (d + 1))) =
        8 * M_NPhi * f1 * M_Nlo * a ^ (4 * d + df + 8) := by
      rw [show 4 * d + df + 8 = (3 * d + 7) + df + (d + 1) by omega, pow_add, pow_add]; ring
    linarith only [h3, e]
  exact hprod.trans (hM_le (by rw [hM_Ntot_eq]; linarith only [hMNY0, hMNX, hMNlo, hMND, hMNp1, hMNp2, hMCD, hMNPhi]))


end ThermoBlowup.Dyn.VIIB.PinnedInternal
