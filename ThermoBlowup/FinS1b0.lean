/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track S (Part S-a2, helper): Sharp `F_a` Gaussian norm & `w₀ - (𝒲 + 2h)` bound

Proves two pure profile estimates for the canonical reference family (`DynPF3` only, low memory):
- `canon_x2Norm_refFa_le_sqrtP`: sharp Gaussian-weighted ambient bound
  `x2Norm (refA ν β) (refFaU ν β) (refFaV ν β) ≤ N_Fa.eval (refA ν β) * √(refP ν β)`.
- `canon_profW_sub_calW_bound`: global linear growth bound
  `|profW ν β x - (calW β + 2 * h)| ≤ 66 * refP ν β * (1 + x)` for `|h| ≤ 1`, `x ≥ 0`,
  together with continuity on `[0, ∞)`.
-/
import ThermoBlowup.DynPF3
import ThermoBlowup.ColdDepthFacts

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Dyn.Final.S

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.PF

/-- Integrability of `(1 + x)^k * gw 1 x` on `(0, ∞)`. -/
lemma integrableOn_one_add_pow_gw1 (k : ℕ) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ k * gw 1 x) (Ioi 0) := by
  have h := integrableOn_poly_gw' (r := (k : ℝ)) (b := 1) (by positivity) (by norm_num)
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast]

set_option maxHeartbeats 1200000 in
/-- **Sharp `X²` norm of `F_a = (-x f', -x w' - 2)`**: `‖F_a‖_{X²} ≤ N_Fa(a) √P`
(`uc8:Fanorm`), proved from `canon_profile_H1`, `canon_profile_H8`, `canon_profile_H9`,
and `Fa_family` via the exact cold-side exponent cancellation `P^{2 - 2/ν} * P^{2/ν - 1} = P`. -/
theorem canon_x2Norm_refFa_le_sqrtP :
    ∃ (N_Fa : PosPoly) (β_Fa : ℝ), 2 ≤ β_Fa ∧
      ∀ β ≥ β_Fa, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
        x2Norm (refA ν β) (refFaU ν β) (refFaV ν β) ≤ N_Fa.eval (refA ν β) * √(refP ν β) := by
  let C10 : CutsData :=
    mkCutsData 6 4 8 1 1 1 1 2 (by norm_num) (by norm_num) (by norm_num)
      one_pos one_pos one_pos one_pos (by norm_num)
  obtain ⟨N1, β1, hH1⟩ := canon_profile_H1 C10
  obtain ⟨N8, β8, hH8⟩ := canon_profile_H8 C10
  obtain ⟨N9, β9, hH9⟩ := canon_profile_H9 C10
  obtain ⟨_, _, βFa, hFa⟩ := Fa_family canonColdFamily
  obtain ⟨βB, hβB2, hB⟩ := canon_scale_bridge (Kc := C10.K) (by linarith [cutsData_K_ge_thousand C10])
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βR, hR⟩ := rel_facts canonColdFamily
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  have hCK_nn : 0 ≤ C10.K := by linarith [cutsData_K_ge_thousand C10]
  obtain ⟨A_K, hA_K⟩ := eventually_atTop.mp
    (eventually_poly_le_exp (2 * C10.K + 2 * |innerC0| + 10) (1 / 2) 1 (by norm_num))
  have hMi := integrableOn_one_add_pow_gw1 4
  let M4 : ℝ := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x
  have hM4_nn : 0 ≤ M4 := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 4) (gw_pos 1 x).le
  let N_tot : PosPoly :=
    ((N8.mul (N1.pow 4)).add (N9.mul N1)).add
      ((PosPoly.oneAddPow (200 * (C10.K + |innerC0| + 1) + 200 * (M4 + 1)) (by positivity) 2).mul N1)
  let N_Fa : PosPoly := N_tot.smulPos 200 (by norm_num)
  let β_Fa : ℝ := max (max (max β1 β8) (max β9 βFa))
    (max βB (max (max βZ βR) (max βcf (Real.exp A_K))))
  refine ⟨N_Fa, β_Fa, le_trans hβB2 (le_trans (le_max_left _ _) (le_max_right _ _)),
    fun β hβ ν hν => ?_⟩
  have hβ1 : β1 ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hβ)
  have hβ8 : β8 ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hβ)
  have hβ9 : β9 ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hβ)
  have hβFa' : βFa ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hβ)
  have hβB' : βB ≤ β := le_trans (le_max_left _ _) ((le_max_right _ _).trans hβ)
  have hβZ' : βZ ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hβ))
  have hβR' : βR ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hβ))
  have hβcf' : βcf ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hβ))
  have hβAK' : Real.exp A_K ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hβ))
  have hCF := hcf β hβcf' ν hν
  obtain ⟨hN1_lo, hN1_hi, _, hμ_hi, _⟩ := hH1 β hβ1 ν hν
  obtain ⟨hH8_cold, _⟩ := hH8 β hβ8 ν hν
  obtain ⟨hH9_cold, _⟩ := hH9 β hβ9 ν hν
  obtain ⟨hFa_pt, hFa_int, _⟩ := hFa β hβFa' ν hν
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha50, hP8, _, _, _, hlogP_le, _, _, _, _, _, hxc_le1, _⟩ :=
    hB β hβB' ν hν
  obtain ⟨hy, hy0⟩ := hZ β hβZ' ν hν
  obtain ⟨F_rel, _⟩ := hR β hβR' ν hν _ hy hy0
  let a := refA ν β
  let P := refP ν β
  let μ := refMu ν β
  let xc := cutPoint (-C10.K) P
  have ha0 : 0 < a := by linarith only [ha50]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hν1 : 1 / 2 ≤ ν := hν.1
  have hν2 : ν ≤ 1 := hν.2
  have hν0 : 0 < ν := by linarith only [hν1]
  have hL_ge1 : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν2
  have hL_le2 : ν⁻¹ ≤ 2 := (inv_le_comm₀ hν0 two_pos).mpr (by linarith only [hν1])
  have hN1_ge1 : 1 ≤ N1.eval a := by
    have h1 : (N1.eval a)⁻¹ ≤ N1.eval a := hN1_lo.trans hN1_hi
    have hpos : 0 < N1.eval a := N1.eval_pos ha0.le
    have hsq : 1 ≤ (N1.eval a) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at this; linarith only [this]
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hpos.le (by simpa using hsq)
  have hgw1_pos : 0 < gw a 1 := gw_pos a 1
  have hgw1_lo : (N1.eval a * P)⁻¹ ≤ gw a 1 := by
    rw [mul_comm (N1.eval a) P, mul_inv, inv_mul_eq_div, div_le_iff₀ hP0]
    linarith only [hN1_lo]
  have hgw1_hi : gw a 1 ≤ N1.eval a / P := (le_div_iff₀ hP0).mpr (by linarith only [hN1_hi])
  have hxc_ge0 : 0 ≤ xc := by
    unfold xc cutPoint
    have hK_le : C10.K * Real.log P + innerC0 ≤ P := by
      have hlog : Real.log P ≤ 2 * a := by linarith only [hlogP_le, ha50]
      have ha_AK : A_K ≤ a := by
        have h1 : A_K ≤ Real.log β := by
          have := Real.log_le_log (Real.exp_pos A_K) hβAK'
          rwa [Real.log_exp] at this
        exact h1.trans hCF.hloga
      have hP_big : (2 * C10.K + 2 * |innerC0| + 10) * (a + 1) ≤ P := by
        have h1 := hA_K a ha_AK
        rw [pow_one, show (1 / 2 : ℝ) * a = a / 2 by ring] at h1
        exact h1.trans hCF.hexpP
      have hci2 : innerC0 ≤ |innerC0| := le_abs_self innerC0
      nlinarith only [hlog, hCK_nn, hP_big, hci2, ha50, abs_nonneg innerC0]
    have hdiv : -1 ≤ (-C10.K * Real.log P - innerC0) / P := by
      rw [le_div_iff₀ hP0]; linarith only [hK_le]
    linarith only [hdiv]
  have hxc_le1' : xc ≤ 1 := hxc_le1
  have hreg1 : ∀ x ∈ Ioc (0 : ℝ) xc,
      ((x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2 +
        (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) ^ 2) * gw a x ≤
      (N8.eval a ^ 2 * N1.eval a ^ 6 + 4 * N9.eval a ^ 2 * N1.eval a) * P := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1.le
    have hx_mem : x ∈ Icc 0 xc := ⟨hx0, hx.2⟩
    have hx1 : x ≤ 1 := hx.2.trans hxc_le1'
    have hgw_ge : gw a 1 ≤ gw a x := by
      have hxsq : x ^ 2 ≤ 1 := by nlinarith only [hx0, hx1]
      unfold gw; exact Real.exp_le_exp.mpr (by nlinarith only [ha0, hxsq])
    have hfu : (x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2 * gw a x ≤
        N8.eval a ^ 2 * N1.eval a ^ 6 * P := by
      have h8 := hH8_cold x hx_mem
      have hdil_eq : |dilOp (profF ν β) x| = |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| := by
        have hder : HasDerivAt (profF ν β) (asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) x := by
          have hst : HasDerivAt (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
              (asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) x := (F_rel.ode x hx0).1
          refine hst.congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds hx.1] with t ht
          unfold profF; rw [abs_of_pos ht]
        unfold dilOp; rw [hder.deriv, abs_neg]
      have hgwNu_pos : 0 < gwNu a ν x := by unfold gwNu; exact Real.exp_pos _
      have hdil_le : gwNu a ν x * |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤
          N8.eval a * μ * P := by
        rw [← hdil_eq]
        have h1 : |dilOp (profF ν β) x| ≤
            |profF ν β x - refSdotU ν β x| + |dilOp (profF ν β) x| + |dilOp (refSdotU ν β) x| := by
          linarith only [abs_nonneg (profF ν β x - refSdotU ν β x), abs_nonneg (dilOp (refSdotU ν β) x)]
        exact (mul_le_mul_of_nonneg_left h1 hgwNu_pos.le).trans h8
      have hsq1 : (gwNu a ν x) ^ 2 * (x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2 ≤
          (N8.eval a * μ * P) ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) hdil_le 2
        rw [mul_pow, sq_abs] at h; exact h
      have hgwNu_sq : (gwNu a ν x) ^ 2 = (gw a x) ^ (2 * ν⁻¹) := by
        unfold gwNu gw; rw [← Real.exp_nat_mul, ← Real.exp_mul]; congr 1; push_cast; ring
      have hle_div : (x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2 * gw a x ≤
          (N8.eval a * μ * P) ^ 2 * (gw a x) ^ (1 - 2 * ν⁻¹) := by
        have hpos_gw : 0 < gw a x := gw_pos a x
        have hmul : (gw a x) ^ (2 * ν⁻¹) * (gw a x) ^ (1 - 2 * ν⁻¹) = gw a x := by
          rw [← Real.rpow_add hpos_gw, show 2 * ν⁻¹ + (1 - 2 * ν⁻¹) = 1 by ring, Real.rpow_one]
        calc (x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2 * gw a x
            = ((gwNu a ν x) ^ 2 * (x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2) *
                (gw a x) ^ (1 - 2 * ν⁻¹) := by
              rw [hgwNu_sq]; calc _ = (x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2 *
                  ((gw a x) ^ (2 * ν⁻¹) * (gw a x) ^ (1 - 2 * ν⁻¹)) := by rw [hmul]
                _ = _ := by ring
          _ ≤ (N8.eval a * μ * P) ^ 2 * (gw a x) ^ (1 - 2 * ν⁻¹) :=
              mul_le_mul_of_nonneg_right hsq1 (Real.rpow_nonneg hpos_gw.le _)
      have hgw_rpow : (gw a x) ^ (1 - 2 * ν⁻¹) ≤ N1.eval a ^ 4 * P ^ (2 * ν⁻¹ - 1) := by
        have hexp_neg : 1 - 2 * ν⁻¹ ≤ 0 := by linarith only [hL_ge1]
        have h1 : (gw a x) ^ (1 - 2 * ν⁻¹) ≤ (gw a 1) ^ (1 - 2 * ν⁻¹) :=
          Real.rpow_le_rpow_of_nonpos hgw1_pos hgw_ge hexp_neg
        have h2 : (gw a 1) ^ (1 - 2 * ν⁻¹) ≤ ((N1.eval a * P)⁻¹) ^ (1 - 2 * ν⁻¹) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hgw1_lo hexp_neg
        have h3 : ((N1.eval a * P)⁻¹) ^ (1 - 2 * ν⁻¹) = (N1.eval a * P) ^ (2 * ν⁻¹ - 1) := by
          rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]; congr 1; ring
        rw [h3, Real.mul_rpow (N1.eval_pos ha0.le).le hP0.le] at h2
        have hN_pow : (N1.eval a) ^ (2 * ν⁻¹ - 1) ≤ N1.eval a ^ 4 := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hN1_ge1 (by push_cast; linarith only [hL_le2])
        exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right hN_pow (Real.rpow_nonneg hP0.le _))
      have hμ_sq : (N8.eval a * μ * P) ^ 2 ≤ N8.eval a ^ 2 * N1.eval a ^ 2 * P ^ (2 - 2 * ν⁻¹) := by
        have hμ0 : 0 ≤ μ := le_trans (by positivity) (hH1 β hβ1 ν hν).2.2.1
        have h1 : μ ^ 2 ≤ (N1.eval a * P ^ (-ν⁻¹)) ^ 2 := pow_le_pow_left₀ hμ0 hμ_hi 2
        rw [mul_pow, ← Real.rpow_natCast (P ^ (-ν⁻¹)), ← Real.rpow_mul hP0.le] at h1
        have hP_comb : P ^ (-ν⁻¹ * (2 : ℕ)) * P ^ 2 = P ^ (2 - 2 * ν⁻¹) := by
          rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0]; congr 1; push_cast; ring
        calc (N8.eval a * μ * P) ^ 2 = N8.eval a ^ 2 * (μ ^ 2 * P ^ 2) := by ring
          _ ≤ N8.eval a ^ 2 * ((N1.eval a ^ 2 * P ^ (-ν⁻¹ * (2 : ℕ))) * P ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
          _ = N8.eval a ^ 2 * N1.eval a ^ 2 * (P ^ (-ν⁻¹ * (2 : ℕ)) * P ^ 2) := by ring
          _ = N8.eval a ^ 2 * N1.eval a ^ 2 * P ^ (2 - 2 * ν⁻¹) := by rw [hP_comb]
      have hP_cancel : P ^ (2 - 2 * ν⁻¹) * P ^ (2 * ν⁻¹ - 1) = P := by
        rw [← Real.rpow_add hP0, show (2 - 2 * ν⁻¹) + (2 * ν⁻¹ - 1) = 1 by ring, Real.rpow_one]
      calc (x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2 * gw a x
          ≤ (N8.eval a * μ * P) ^ 2 * (gw a x) ^ (1 - 2 * ν⁻¹) := hle_div
        _ ≤ (N8.eval a ^ 2 * N1.eval a ^ 2 * P ^ (2 - 2 * ν⁻¹)) *
              (N1.eval a ^ 4 * P ^ (2 * ν⁻¹ - 1)) :=
            mul_le_mul hμ_sq hgw_rpow (Real.rpow_nonneg (gw_pos a x).le _) (by positivity)
        _ = N8.eval a ^ 2 * N1.eval a ^ 6 * (P ^ (2 - 2 * ν⁻¹) * P ^ (2 * ν⁻¹ - 1)) := by ring
        _ = N8.eval a ^ 2 * N1.eval a ^ 6 * P := by rw [hP_cancel]
    have hfv : (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) ^ 2 * gw a x ≤
        4 * N9.eval a ^ 2 * N1.eval a * P := by
      have h9 := hH9_cold x hx_mem
      have hEq : |refFaV ν β x| = |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| := by
        unfold refFaV profW'; simp only [hx0, ↓reduceIte]
        rw [show -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 =
            -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) by ring, abs_neg]
      rw [hEq] at h9
      have hsq : (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) ^ 2 ≤
          (N9.eval a * (1 + x ^ 2 / gw a x)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h9 2
      have h1 : (1 + x ^ 2 / gw a x) ^ 2 * gw a x ≤ 2 * (gw a x + x ^ 4 / gw a x) := by
        have hgw0 : 0 < gw a x := gw_pos a x
        have hab : (1 + x ^ 2 / gw a x) ^ 2 ≤ 2 * (1 + (x ^ 2 / gw a x) ^ 2) := by
          nlinarith [sq_nonneg (1 - x ^ 2 / gw a x)]
        have hmul := mul_le_mul_of_nonneg_right hab hgw0.le
        refine hmul.trans_eq ?_
        field_simp [hgw0.ne']
      have hgw_le1 : gw a x ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ha0, sq_nonneg x])
      have hinv_le : x ^ 4 / gw a x ≤ N1.eval a * P := by
        have hx4 : x ^ 4 ≤ 1 := by
          have hx2 : x ^ 2 ≤ 1 := by nlinarith only [hx0, hx1]
          nlinarith only [hx2, sq_nonneg x]
        have hinv : (gw a x)⁻¹ ≤ N1.eval a * P := by
          rw [inv_le_comm₀ (gw_pos a x) (by positivity)]
          exact hgw1_lo.trans hgw_ge
        calc x ^ 4 / gw a x = x ^ 4 * (gw a x)⁻¹ := div_eq_mul_inv _ _
          _ ≤ 1 * (N1.eval a * P) := mul_le_mul hx4 hinv (inv_nonneg.mpr (gw_pos a x).le) zero_le_one
          _ = N1.eval a * P := one_mul _
      have hcomb : gw a x + x ^ 4 / gw a x ≤ 2 * (N1.eval a * P) := by
        have : 1 ≤ N1.eval a * P := by nlinarith only [hN1_ge1, hP1]
        linarith only [hgw_le1, hinv_le, this]
      calc (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) ^ 2 * gw a x
          ≤ N9.eval a ^ 2 * ((1 + x ^ 2 / gw a x) ^ 2 * gw a x) := by
            have := mul_le_mul_of_nonneg_right hsq (gw_pos a x).le; linarith only [this]
        _ ≤ N9.eval a ^ 2 * (2 * (2 * (N1.eval a * P))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hcomb zero_le_two)) (sq_nonneg _)
        _ = 4 * N9.eval a ^ 2 * N1.eval a * P := by ring
    linarith only [hfu, hfv]
  let G : ℝ → ℝ := fun x => ((x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2 +
      (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) ^ 2) * gw a x
  have hG_int : IntegrableOn G (Ioi 0) := hFa_int
  have hI1 : (∫ x in Ioc (0 : ℝ) xc, G x) ≤
      (N8.eval a ^ 2 * N1.eval a ^ 6 + 4 * N9.eval a ^ 2 * N1.eval a) * P := by
    calc (∫ x in Ioc (0 : ℝ) xc, G x)
        ≤ ∫ _ in Ioc (0 : ℝ) xc, (N8.eval a ^ 2 * N1.eval a ^ 6 + 4 * N9.eval a ^ 2 * N1.eval a) * P :=
          setIntegral_mono_on (hG_int.mono_set Ioc_subset_Ioi_self)
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioc hreg1
      _ = xc * ((N8.eval a ^ 2 * N1.eval a ^ 6 + 4 * N9.eval a ^ 2 * N1.eval a) * P) := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hxc_ge0, smul_eq_mul]
      _ ≤ 1 * ((N8.eval a ^ 2 * N1.eval a ^ 6 + 4 * N9.eval a ^ 2 * N1.eval a) * P) :=
          mul_le_mul_of_nonneg_right hxc_le1' (by positivity)
      _ = _ := one_mul _
  have hI2' : (∫ x in Ioc xc (1 : ℝ), G x) ≤ 14400 * (C10.K + |innerC0| + 1) * (1 + a) * P := by
    have hpt2 : ∀ x ∈ Ioc xc (1 : ℝ), G x ≤ 7200 * P ^ 2 := fun x hx => by
      have hx0 : 0 ≤ x := hxc_ge0.trans hx.1.le
      have hx1 : x ≤ 1 := hx.2
      have h1 : |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤ 30 * P * (1 + x) ∧
          |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| ≤ 30 * P * (1 + x) :=
        hFa_pt x hx0
      have hgw1 : gw a x ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ha0, sq_nonneg x])
      have hsq1 : (x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2 ≤ (60 * P) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1.1.trans (by nlinarith only [hx1, hP0])) 2
      have hsq2 : (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) ^ 2 ≤ (60 * P) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1.2.trans (by nlinarith only [hx1, hP0])) 2
      exact (mul_le_of_le_one_right (by positivity) hgw1).trans (by nlinarith only [hsq1, hsq2])
    have hlen : 1 - xc ≤ (C10.K + |innerC0| + 1) * (2 * (1 + a)) / P := by
      unfold xc cutPoint
      have h1 : 1 - (1 + (-C10.K * Real.log P - innerC0) / P) = (C10.K * Real.log P + innerC0) / P := by ring
      rw [h1]
      refine div_le_div_of_nonneg_right ?_ hP0.le
      have hlog : Real.log P ≤ 2 * a := by linarith only [hlogP_le, ha50]
      have hci : innerC0 ≤ |innerC0| := le_abs_self _
      nlinarith only [hlog, hCK_nn, hci, ha1, abs_nonneg innerC0]
    calc (∫ x in Ioc xc (1 : ℝ), G x)
        ≤ ∫ _ in Ioc xc (1 : ℝ), (7200 * P ^ 2) :=
          setIntegral_mono_on (hG_int.mono_set (fun x hx => lt_of_le_of_lt hxc_ge0 hx.1))
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioc hpt2
      _ = (1 - xc) * (7200 * P ^ 2) := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hxc_le1'), smul_eq_mul]
      _ ≤ ((C10.K + |innerC0| + 1) * (2 * (1 + a)) / P) * (7200 * P ^ 2) :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = 14400 * (C10.K + |innerC0| + 1) * (1 + a) * P := by field_simp [hP0.ne']; ring
  have hN1_nn : 0 ≤ N1.eval a := N1.eval_nonneg ha0.le
  have hI3 : (∫ x in Ioi (1 : ℝ), G x) ≤ 3600 * M4 * N1.eval a * P := by
    have hpt3 : ∀ x ∈ Ioi (1 : ℝ), G x ≤ 3600 * (N1.eval a * P) * ((1 + x) ^ 4 * gw 1 x) := fun x hx => by
      have hx1 : 1 < x := mem_Ioi.mp hx
      have hx0 : 0 ≤ x := by linarith only [hx1]
      have h1 : |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤ 30 * P * (1 + x) ∧
          |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| ≤ 30 * P * (1 + x) :=
        hFa_pt x hx0
      have hsq1 : (x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2 ≤ (30 * P * (1 + x)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1.1 2
      have hsq2 : (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) ^ 2 ≤ (30 * P * (1 + x)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1.2 2
      have hgw_split : gw a x ≤ 2 * (gw a 1 * gw 1 x) := by
        have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have h1e : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          have hlt4 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith only [this]
          exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) (by linarith only [h1e, hlt4])
        have hstep : gw a x ≤ Real.exp (1 / 2 : ℝ) * (gw a 1 * gw 1 x) := by
          unfold gw; rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have hxsq : 1 < x ^ 2 := by nlinarith only [hx1]
          nlinarith only [ha50, hxsq]
        exact hstep.trans (mul_le_mul_of_nonneg_right hexp_half (mul_nonneg (gw_pos a 1).le (gw_pos 1 x).le))
      have h1x2 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := by
        have : 1 ≤ 1 + x := by linarith only [hx0]
        exact pow_le_pow_right₀ this (by norm_num)
      calc G x ≤ (1800 * P ^ 2 * (1 + x) ^ 2) * (2 * (gw a 1 * gw 1 x)) :=
            mul_le_mul (by nlinarith only [hsq1, hsq2]) hgw_split (gw_pos a x).le (by positivity)
        _ ≤ (1800 * P ^ 2 * (1 + x) ^ 4) * (2 * ((N1.eval a / P) * gw 1 x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1x2 (by positivity))
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgw1_hi (gw_pos 1 x).le) zero_le_two)
              (mul_nonneg zero_le_two (mul_nonneg (gw_pos a 1).le (gw_pos 1 x).le)) (by positivity)
        _ = 3600 * (N1.eval a * P) * ((1 + x) ^ 4 * gw 1 x) := by field_simp [hP0.ne']; ring
    calc (∫ x in Ioi (1 : ℝ), G x)
        ≤ ∫ x in Ioi (1 : ℝ), (3600 * (N1.eval a * P)) * ((1 + x) ^ 4 * gw 1 x) :=
          setIntegral_mono_on (hG_int.mono_set (Ioi_subset_Ioi zero_le_one))
            ((hMi.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul _) measurableSet_Ioi hpt3
      _ = 3600 * (N1.eval a * P) * ∫ x in Ioi (1 : ℝ), (1 + x) ^ 4 * gw 1 x :=
          integral_const_mul _ _
      _ ≤ 3600 * (N1.eval a * P) * M4 :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hMi (Eventually.of_forall fun x =>
              mul_nonneg (show 0 ≤ (1 + x) ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _)
                (gw_pos 1 x).le)
              (Eventually.of_forall (Ioi_subset_Ioi zero_le_one))) (by positivity)
      _ = 3600 * M4 * N1.eval a * P := by ring
  have hI_tot : (∫ x in Ioi (0 : ℝ), G x) ≤ (N_Fa.eval a) ^ 2 * P := by
    have hunion1 : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hdisj1 : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) :=
      Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.2 (mem_Ioi.mp h2)
    have hunion2 : Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) xc ∪ Ioc xc 1 := (Set.Ioc_union_Ioc_eq_Ioc hxc_ge0 hxc_le1').symm
    have hdisj2 : Disjoint (Ioc (0 : ℝ) xc) (Ioc xc 1) :=
      Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.2 h2.1
    have hsplit_int : (∫ x in Ioi (0 : ℝ), G x) =
        (∫ x in Ioc (0 : ℝ) xc, G x) + (∫ x in Ioc xc (1 : ℝ), G x) + ∫ x in Ioi (1 : ℝ), G x := by
      rw [hunion1, setIntegral_union hdisj1 measurableSet_Ioi
        (hG_int.mono_set Ioc_subset_Ioi_self) (hG_int.mono_set (Ioi_subset_Ioi zero_le_one)),
        hunion2, setIntegral_union hdisj2 measurableSet_Ioc
        (hG_int.mono_set Ioc_subset_Ioi_self) (hG_int.mono_set fun x hx => lt_of_le_of_lt hxc_ge0 hx.1)]
    have hNFa_eval : N_Fa.eval a = 200 * (N8.eval a * N1.eval a ^ 4 + N9.eval a * N1.eval a +
        (200 * (C10.K + |innerC0| + 1) + 200 * (M4 + 1)) * (1 + a) ^ 2 * N1.eval a) := by
      dsimp only [N_Fa, N_tot]
      rw [PosPoly.eval_smulPos, PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_mul,
        PosPoly.eval_pow, PosPoly.eval_mul, PosPoly.eval_mul, PosPoly.eval_oneAddPow]
    have hN8_nn : 0 ≤ N8.eval a := N8.eval_nonneg ha0.le
    have hN9_nn : 0 ≤ N9.eval a := N9.eval_nonneg ha0.le
    have hA_le : N8.eval a ^ 2 * N1.eval a ^ 6 + 4 * N9.eval a ^ 2 * N1.eval a +
        14400 * (C10.K + |innerC0| + 1) * (1 + a) + 3600 * M4 * N1.eval a ≤ (N_Fa.eval a) ^ 2 := by
      rw [hNFa_eval]
      set X1 : ℝ := N8.eval a * N1.eval a ^ 4
      set X2 : ℝ := N9.eval a * N1.eval a
      set X3 : ℝ := (200 * (C10.K + |innerC0| + 1) + 200 * (M4 + 1)) * (1 + a) ^ 2 * N1.eval a
      have hX1 : 0 ≤ X1 := by positivity
      have hX2 : 0 ≤ X2 := by positivity
      have hX3 : 0 ≤ X3 := by positivity
      have ht1 : N8.eval a ^ 2 * N1.eval a ^ 6 ≤ X1 ^ 2 := by
        dsimp only [X1]; rw [mul_pow, ← pow_mul]
        have : N1.eval a ^ 6 ≤ N1.eval a ^ 8 := pow_le_pow_right₀ hN1_ge1 (by norm_num)
        exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
      have ht2 : 4 * N9.eval a ^ 2 * N1.eval a ≤ 4 * X2 ^ 2 := by
        dsimp only [X2]; rw [mul_pow]
        have : N1.eval a ≤ N1.eval a ^ 2 := by nlinarith only [hN1_ge1]
        nlinarith only [this, sq_nonneg (N9.eval a)]
      have h1a : 1 ≤ (1 + a) ^ 2 := one_le_pow₀ (by linarith only [ha1])
      have hX3_ge1 : 1 ≤ X3 := by
        dsimp only [X3]
        have hcoef : 1 ≤ 200 * (C10.K + |innerC0| + 1) + 200 * (M4 + 1) := by
          linarith only [hCK_nn, hM4_nn, abs_nonneg innerC0]
        have h12 : 1 ≤ (200 * (C10.K + |innerC0| + 1) + 200 * (M4 + 1)) * (1 + a) ^ 2 :=
          one_le_mul_of_one_le_of_one_le hcoef h1a
        exact one_le_mul_of_one_le_of_one_le h12 hN1_ge1
      have ht3 : 14400 * (C10.K + |innerC0| + 1) * (1 + a) ≤ 100 * X3 := by
        dsimp only [X3]
        have h1a' : 1 + a ≤ (1 + a) ^ 2 := by nlinarith only [ha1]
        have hcoef : 144 * (C10.K + |innerC0| + 1) ≤ 200 * (C10.K + |innerC0| + 1) + 200 * (M4 + 1) := by
          linarith only [hCK_nn, hM4_nn, abs_nonneg innerC0]
        have hm1 : 144 * (C10.K + |innerC0| + 1) * (1 + a) ≤
            (200 * (C10.K + |innerC0| + 1) + 200 * (M4 + 1)) * (1 + a) ^ 2 :=
          mul_le_mul hcoef h1a' (by linarith only [ha1]) (by positivity)
        have hm2 : (200 * (C10.K + |innerC0| + 1) + 200 * (M4 + 1)) * (1 + a) ^ 2 ≤
            (200 * (C10.K + |innerC0| + 1) + 200 * (M4 + 1)) * (1 + a) ^ 2 * N1.eval a :=
          le_mul_of_one_le_right (by positivity) hN1_ge1
        have hm3 := hm1.trans hm2
        nlinarith only [hm3]
      have ht4 : 3600 * M4 * N1.eval a ≤ 100 * X3 := by
        dsimp only [X3]
        have hcoef : 36 * M4 ≤ 200 * (C10.K + |innerC0| + 1) + 200 * (M4 + 1) := by
          linarith only [hCK_nn, hM4_nn, abs_nonneg innerC0]
        have hm1 : 36 * M4 ≤ (200 * (C10.K + |innerC0| + 1) + 200 * (M4 + 1)) * (1 + a) ^ 2 :=
          hcoef.trans (le_mul_of_one_le_right (by positivity) h1a)
        have hm2 := mul_le_mul_of_nonneg_right hm1 hN1_nn
        nlinarith only [hm2]
      have hX3_sq : X3 ≤ X3 ^ 2 := by nlinarith only [hX3_ge1]
      nlinarith only [ht1, ht2, ht3, ht4, hX3_sq, hX1, hX2, hX3]
    rw [hsplit_int]
    calc (∫ x in Ioc (0 : ℝ) xc, G x) + (∫ x in Ioc xc 1, G x) + ∫ x in Ioi 1, G x
        ≤ (N8.eval a ^ 2 * N1.eval a ^ 6 + 4 * N9.eval a ^ 2 * N1.eval a) * P +
            14400 * (C10.K + |innerC0| + 1) * (1 + a) * P + 3600 * M4 * N1.eval a * P :=
          add_le_add (add_le_add hI1 hI2') hI3
      _ = (N8.eval a ^ 2 * N1.eval a ^ 6 + 4 * N9.eval a ^ 2 * N1.eval a +
            14400 * (C10.K + |innerC0| + 1) * (1 + a) + 3600 * M4 * N1.eval a) * P := by ring
      _ ≤ (N_Fa.eval a) ^ 2 * P := mul_le_mul_of_nonneg_right hA_le hP0.le
  unfold x2Norm
  have heq : (∫ x in Ioi (0 : ℝ), (refFaU ν β x ^ 2 + refFaV ν β x ^ 2) * gw a x) =
      ∫ x in Ioi (0 : ℝ), G x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    dsimp only [G]
    unfold refFaU refFaV profF' profW'
    simp only [hx0, ↓reduceIte]
    ring
  rw [heq]
  calc √(∫ x in Ioi (0 : ℝ), G x)
      ≤ √((N_Fa.eval a) ^ 2 * P) := Real.sqrt_le_sqrt hI_tot
    _ = N_Fa.eval a * √P := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (N_Fa.eval_nonneg ha0.le)]

/-- Global pointwise bound `|profW ν β x - (calW β + 2 * h)| ≤ 66 * refP ν β * (1 + x)` for all
`x ≥ 0` and `|h| ≤ 1`, together with continuity on `[0, ∞)`. -/
theorem canon_profW_sub_calW_bound :
    ∃ β₀ : ℝ, 2 ≤ β₀ ∧ ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ h : ℝ, |h| ≤ 1 →
        ContinuousOn (fun x => profW ν β x - (calW β + 2 * h)) (Ici 0) ∧
        ∀ x ≥ 0, |profW ν β x - (calW β + 2 * h)| ≤ 66 * refP ν β * (1 + x) := by
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  obtain ⟨_, _, βFa, hFa⟩ := Fa_family canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βR, hR⟩ := rel_facts canonColdFamily
  refine ⟨max (max βcf βFa) (max (max βZ βR) 2),
    le_trans (le_max_right _ _) (le_max_right _ _), fun β hβ ν hν h hh => ?_⟩
  have hβcf : βcf ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have hβFa : βFa ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have hβZ : βZ ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ))
  have hβR : βR ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ))
  have hCF := hcf β hβcf ν hν
  obtain ⟨hFa_pt, _, _⟩ := hFa β hβFa ν hν
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  obtain ⟨F_rel, _⟩ := hR β hβR ν hν _ hy hy0
  set a := refA ν β
  set P := refP ν β
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
  have hP0 : 0 < P := by linarith only [hP8]
  have hcont_asmW : ContinuousOn (asmW canonK canonK' β ν (mZero canonK canonK' β ν)) (Ici 0) :=
    fun x hx => (F_rel.ode x hx).2.2.1.continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun x => profW ν β x - (calW β + 2 * h)) (Ici 0) := by
    refine ContinuousOn.sub ?_ continuousOn_const
    refine hcont_asmW.congr fun x hx => ?_
    change asmW canonK canonK' β ν (mZero canonK canonK' β ν) |x| = _
    rw [abs_of_nonneg hx]
  refine ⟨hcont, fun x hx => ?_⟩
  have hbd01 : ∀ t ∈ Icc (0 : ℝ) 1, |profW ν β t - (calW β + 2 * h)| ≤ 2 * P := by
    intro t ht
    have ht_abs : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
    have hsh := hCF.hshape t ht_abs
    have hd0 := hCF.hd0 t
    have hdep : depth a 1 t ≤ P := hCF.hdepth0 t ht
    rw [abs_of_nonneg ht.1] at hsh
    have hsh2 : refWmax canonK canonK' ν β - profW ν β t ≤ depth a 1 t + 10 := hsh.2
    have hWmax_sub : |refWmax canonK canonK' ν β - profW ν β t| ≤ P + 10 := by
      have hEq : refW canonK canonK' ν β t = profW ν β t := rfl
      rw [hEq] at hd0
      rw [abs_of_nonneg hd0]
      linarith only [hsh2, hdep]
    have hWcal := hCF.hW
    have htri : |profW ν β t - (calW β + 2 * h)| ≤
        |refWmax canonK canonK' ν β - profW ν β t| +
        |refWmax canonK canonK' ν β - calW β| + 2 * |h| := by
      have h1 : profW ν β t - (calW β + 2 * h) =
          -(refWmax canonK canonK' ν β - profW ν β t) +
          (refWmax canonK canonK' ν β - calW β) - 2 * h := by ring
      rw [h1]
      calc |-(refWmax canonK canonK' ν β - profW ν β t) +
              (refWmax canonK canonK' ν β - calW β) - 2 * h|
          ≤ |-(refWmax canonK canonK' ν β - profW ν β t) +
              (refWmax canonK canonK' ν β - calW β)| + |2 * h| := abs_sub _ _
        _ ≤ |-(refWmax canonK canonK' ν β - profW ν β t)| +
              |refWmax canonK canonK' ν β - calW β| + |2 * h| := by gcongr; exact abs_add_le _ _
        _ = |refWmax canonK canonK' ν β - profW ν β t| +
              |refWmax canonK canonK' ν β - calW β| + 2 * |h| := by
            rw [abs_neg, abs_mul, abs_two]
    linarith only [htri, hWmax_sub, hWcal, hh, hP8]
  by_cases hx1 : x ≤ 1
  · have h1 := hbd01 x ⟨hx, hx1⟩
    nlinarith only [h1, hx, hP0]
  · push Not at hx1
    have h1 := hbd01 1 ⟨zero_le_one, le_rfl⟩
    have hmvt : |asmW canonK canonK' β ν (mZero canonK canonK' β ν) x -
        asmW canonK canonK' β ν (mZero canonK canonK' β ν) 1| ≤ 64 * P * (x - 1) := by
      have hbd_deriv : ∀ t ∈ Icc (1 : ℝ) x,
          ‖asmW' canonK canonK' β ν (mZero canonK canonK' β ν) t‖ ≤ 64 * P := by
        intro t ht
        rw [Real.norm_eq_abs]
        have ht1 : 1 ≤ t := ht.1
        have ht0 : 0 < t := by linarith only [ht1]
        have hF : |t * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) t + 2| ≤ 30 * P * (1 + t) :=
          (hFa_pt t ht0.le).2
        have htw : t * |asmW' canonK canonK' β ν (mZero canonK canonK' β ν) t| ≤
            30 * P * (1 + t) + 2 := by
          have htri := abs_sub_abs_le_abs_sub (t * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) t) (-2)
          rw [sub_neg_eq_add, abs_neg, abs_two, abs_mul, abs_of_pos ht0] at htri
          linarith only [htri, hF]
        have h32 : 30 * P * (1 + t) + 2 ≤ 64 * P * t := by nlinarith only [ht1, hP8]
        exact le_of_mul_le_mul_left (by linarith only [htw, h32]) ht0
      have hconv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := asmW canonK canonK' β ν (mZero canonK canonK' β ν))
        (f' := asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
        (s := Icc (1 : ℝ) x) (C := 64 * P)
        (fun t ht => (F_rel.ode t (by linarith only [ht.1])).2.2.1.hasDerivWithinAt)
        hbd_deriv (convex_Icc 1 x) ⟨le_rfl, hx1.le⟩ ⟨hx1.le, le_rfl⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx1.le)] at hconv
      exact hconv
    have hpx : profW ν β x = asmW canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      change asmW canonK canonK' β ν (mZero canonK canonK' β ν) |x| = _
      rw [abs_of_nonneg hx]
    have hp1 : profW ν β 1 = asmW canonK canonK' β ν (mZero canonK canonK' β ν) 1 := by
      change asmW canonK canonK' β ν (mZero canonK canonK' β ν) |1| = _
      rw [abs_of_nonneg zero_le_one]
    have htri : |profW ν β x - (calW β + 2 * h)| ≤
        |profW ν β x - profW ν β 1| + |profW ν β 1 - (calW β + 2 * h)| := by
      have : profW ν β x - (calW β + 2 * h) =
          (profW ν β x - profW ν β 1) + (profW ν β 1 - (calW β + 2 * h)) := by ring
      rw [this]; exact abs_add_le _ _
    rw [hpx, hp1] at htri
    rw [hpx]
    rw [hp1] at h1
    nlinarith only [htri, hmvt, h1, hx1, hP0]

end ThermoBlowup.Dyn.Final.S
