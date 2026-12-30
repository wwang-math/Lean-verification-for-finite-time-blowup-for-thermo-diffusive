/-
Copyright (c) 2026. All rights reserved.

# Lemma `rc9:reg`(b): the scaling column as a `C¹` function of the parameter

* **`fadot_poly`**: `|β∂_βw₀'| ≤ CP³(1 + x)²`, `|xβ∂_βf'| ≤ Ca⁷P²(1 + x)³` on `[0, ∞)`;
* `scale_locally_bounded`: `a`, `μ`, `P` are `C¹` and the polynomial scales are locally bounded;
* **`scaling_column_C1`**: `|F_a| + |Ḟ_a| ≤ Ca⁷P³(1 + x)³`, and `β ↦ F_{a,β}` is `C¹` in
  `L²(e^{−bx²/2}dx)²` for every `b > 0`.
-/
import ThermoBlowup.RegProfile

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Reg

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol

set_option maxHeartbeats 1000000 in
/-- **The parameter derivatives of the gradients grow polynomially**: uniformly in `½ ≤ ν ≤ 1`, for large
`β` and all `x ≥ 0`, `|β∂_βw₀'(x)| ≤ CP³(1 + x)²` and `|xβ∂_βf'(x)| ≤ Ca⁷P²(1 + x)³`. -/
theorem fadot_poly : ∃ (C β₁ : ℝ), 0 ≤ C ∧ ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ x, 0 ≤ x →
    |β * deriv (fun t => asmW' canonK canonK' t ν (mZero canonK canonK' t ν) x) β| ≤
      C * Dyn.refP ν β ^ 3 * (1 + x) ^ 2 ∧
    |x * (β * deriv (fun t => asmF' canonK canonK' t ν (mZero canonK canonK' t ν) x) β)| ≤
      C * refA ν β ^ 7 * Dyn.refP ν β ^ 2 * (1 + x) ^ 3 := by
  obtain ⟨β₁, -, h1⟩ := flux_param_deriv_tail canonColdFamily
  obtain ⟨β₂, -, h2⟩ := fam_point canonColdFamily
  obtain ⟨CF, -, β₃, h3⟩ := Fa_family canonColdFamily
  obtain ⟨β₄, h4⟩ := react_sup_family canonColdFamily
  obtain ⟨C₅, hC₅, β₅, -, h5⟩ := fadot_pointwise canonColdFamily
  obtain ⟨β₆, h6⟩ := fadot_hot_family canonColdFamily (B := 1) one_pos
  obtain ⟨β₇, h7⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨M, hM, hflux⟩ := flux_poly_bound_unif 2
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : ℝ, E₀ = Real.exp (9 / 2) := ⟨_, rfl⟩
  have hE₀0 : 0 ≤ E₀ := by rw [hE₀]; exact (Real.exp_pos _).le
  obtain ⟨β₈, h8⟩ := mZero_spec canonColdFamily
  obtain ⟨β₉, h9⟩ := asm_facts canonColdFamily
  refine ⟨10 ^ 8 * (1 + M) + 30 * C₅ * E₀ + 2000000,
    max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) (max β₇ (max β₈ β₉))), by positivity,
    fun β hβ ν hν x hx => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨b5, b6⟩, b7, b8, b9⟩ := hβ
  obtain ⟨-, -, hform⟩ := h1 β b1 ν hν
  obtain ⟨ha5, -, hA, hA1, hA2, -, -, -, -, hRd, -, -, -, -⟩ := h2 β b2 ν hν
  obtain ⟨hFa, -, -⟩ := h3 β b3 ν hν
  have hR := h4 β b4 ν hν
  have F := h7 β b7 ν hν
  obtain ⟨hy, hy0⟩ := h8 β b8 ν hν
  have hAF := h9 β b9 ν hν _ hy hy0
  have hν0 : 0 < ν := by linarith [hν.1]
  have hβ0 : 0 < β := by linarith [F.hβ]
  obtain ⟨a, haDef⟩ : ∃ a, a = famA canonK canonK' ν β := ⟨_, rfl⟩
  obtain ⟨P, hPDef⟩ : ∃ P, P = Pstar a := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := by rw [haDef]; linarith
  have hP8 : 10 ^ 8 ≤ P := by rw [hPDef, haDef]; exact F.hPb
  have hP1 : 1 ≤ P := le_trans (by norm_num) hP8
  have hP0 : 0 < P := by linarith
  have eA : refA ν β = a := haDef.symm
  have eP : Dyn.refP ν β = P := by rw [hPDef, ← eA]; rfl
  have hx1 : (1 : ℝ) ≤ 1 + x := by linarith
  have hexpP : a ≤ P := by
    have h9 := F.hexpP
    rw [← haDef, ← hPDef] at h9
    have h10 := Real.add_one_le_exp (a / 4)
    have h11 : Real.exp (a / 2) = Real.exp (a / 4) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h12 : a ≤ Real.exp (a / 4) ^ 2 := by nlinarith [Real.exp_pos (a / 4)]
    rw [h11] at h9; linarith
  rw [eA, eP]
  obtain ⟨hwd, -⟩ := hform x hx
  obtain ⟨A', hA'⟩ : ∃ A', A' = deriv (famA canonK canonK' ν) β := ⟨_, rfl⟩
  rw [← hA'] at hA1 hA2
  constructor
  · rw [hwd.deriv, ← haDef, ← hA']
    -- the pointwise bound for the integrand
    obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun t =>
        -(A' * t ^ 2 / 2) * (2 * a - profR canonK canonK' ν β t) +
          (2 * A' - deriv (fun s => profR canonK canonK' ν s t) β) := ⟨_, rfl⟩
    have hP2 : P ≤ P ^ 2 := by nlinarith
    have hP3 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
    have hP13 : 1 ≤ P ^ 3 := one_le_pow₀ hP1
    have hr : ∀ t, 0 ≤ t → 0 ≤ profR canonK canonK' ν β t ∧ profR canonK canonK' ν β t ≤ 100 * P ^ 2 := by
      intro t ht
      have q1 := hR t ht
      have q0 : 0 ≤ Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) t) *
          asmF canonK canonK' β ν (mZero canonK canonK' β ν) t :=
        mul_nonneg (Real.exp_pos _).le ((hAF.fpos t ht).le)
      have e : profR canonK canonK' ν β t = ν⁻¹ *
          (Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) t) *
            asmF canonK canonK' β ν (mZero canonK canonK' β ν) t) := by
        unfold profR; rw [one_div]; ring
      rw [e]
      refine ⟨mul_nonneg (inv_nonneg.mpr hν0.le) q0, ?_⟩
      have q2 := mul_le_mul_of_nonneg_left q1 (inv_nonneg.mpr hν0.le)
      refine q2.trans (le_of_eq ?_)
      rw [hPDef, haDef]
      show ν⁻¹ * (100 * ν * Pstar (famA canonK canonK' ν β) ^ 2) = _
      field_simp
    have hGb : ∀ t, 0 < t → |β * G t| ≤ 10 ^ 7 * P ^ 3 * (1 + t) ^ 2 := by
      intro t ht
      obtain ⟨r0, r1⟩ := hr t ht.le
      have hd := (hRd t ht.le).2
      rw [← haDef, ← hPDef] at hd
      have hC0 := innerC0_bounds
      have ht1 : (1 : ℝ) ≤ 1 + t := by linarith
      have hsq : 1 + t ≤ (1 + t) ^ 2 := by nlinarith
      have hsq1 : 1 ≤ (1 + t) ^ 2 := one_le_pow₀ ht1
      have htt : t ^ 2 ≤ (1 + t) ^ 2 := pow_le_pow_left₀ ht.le (by linarith) 2
      have z1 : 1 + |innerC0 + P * (t - 1)| ≤ 2 * P * (1 + t) := by
        have q1 : |t - 1| ≤ 1 + t := by rw [abs_le]; constructor <;> linarith
        have q2 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hC0.1], by linarith [hC0.2]⟩
        have q3 : |innerC0 + P * (t - 1)| ≤ 5 / 4 + P * (1 + t) := by
          calc _ ≤ |innerC0| + |P * (t - 1)| := abs_add_le _ _
            _ = |innerC0| + P * |t - 1| := by rw [abs_mul, abs_of_pos hP0]
            _ ≤ 5 / 4 + P * (1 + t) := add_le_add q2 (mul_le_mul_of_nonneg_left q1 hP0.le)
        have q4 : 9 / 4 ≤ P * (1 + t) := by nlinarith
        linarith
      -- the three terms
      have t1 : |β * (-(A' * t ^ 2 / 2) * (2 * a - profR canonK canonK' ν β t))| ≤
          200 * (P ^ 3 * (1 + t) ^ 2) := by
        have e : β * (-(A' * t ^ 2 / 2) * (2 * a - profR canonK canonK' ν β t)) =
            -((β * A') / 2 * t ^ 2 * (2 * a - profR canonK canonK' ν β t)) := by ring
        rw [e, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (β * A') / 2 * t ^ 2)]
        have q1 : (β * A') / 2 * t ^ 2 ≤ 11 / 10 * (1 + t) ^ 2 :=
          mul_le_mul (by linarith) htt (by positivity) (by norm_num)
        have q2 : |2 * a - profR canonK canonK' ν β t| ≤ 102 * P ^ 2 := by
          rw [abs_le]; constructor <;> linarith
        calc (β * A') / 2 * t ^ 2 * |2 * a - profR canonK canonK' ν β t| ≤
              11 / 10 * (1 + t) ^ 2 * (102 * P ^ 2) := mul_le_mul q1 q2 (abs_nonneg _) (by positivity)
          _ ≤ 11 / 10 * (1 + t) ^ 2 * (102 * P ^ 3) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 112.2 * (P ^ 3 * (1 + t) ^ 2) := by ring
          _ ≤ 200 * (P ^ 3 * (1 + t) ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have hone : 1 ≤ P ^ 3 * (1 + t) ^ 2 := one_le_mul_of_one_le_of_one_le hP13 hsq1
      have t2 : |β * (2 * A')| ≤ 5 * (P ^ 3 * (1 + t) ^ 2) := by
        have e : β * (2 * A') = 2 * (β * A') := by ring
        rw [e, abs_of_nonneg (by linarith)]; linarith
      have t3 : |β * deriv (fun s => profR canonK canonK' ν s t) β| ≤
          2.04 * 10 ^ 6 * (P ^ 3 * (1 + t) ^ 2) := by
        refine hd.trans ?_
        calc 10200 * (1 + |innerC0 + P * (t - 1)|) * profR canonK canonK' ν β t ≤
              10200 * (2 * P * (1 + t)) * (100 * P ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left z1 (by norm_num)) r1 r0 (by positivity)
          _ = 2.04 * 10 ^ 6 * (P ^ 3 * (1 + t)) := by ring
          _ ≤ 2.04 * 10 ^ 6 * (P ^ 3 * (1 + t) ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) (by norm_num)
      have e : β * G t = β * (-(A' * t ^ 2 / 2) * (2 * a - profR canonK canonK' ν β t)) +
          β * (2 * A') - β * deriv (fun s => profR canonK canonK' ν s t) β := by rw [hG]; ring
      rw [e]
      refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3).trans ?_)
      have e2 : 200 * (P ^ 3 * (1 + t) ^ 2) + 5 * (P ^ 3 * (1 + t) ^ 2) +
          2.04 * 10 ^ 6 * (P ^ 3 * (1 + t) ^ 2) = 2040205 * (P ^ 3 * (1 + t) ^ 2) := by ring
      rw [e2, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    -- the flux integral
    have hI : |∫ t in Ioi x, ouW a t * (β * G t)| ≤ ouW a x * (10 ^ 7 * P ^ 3 * M * (1 + x) ^ 2) := by
      have q := hflux a ha1 (10 ^ 7 * P ^ 3) (fun t => ((β * G t : ℝ) : ℂ)) (by positivity)
        (fun t ht => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hGb t ht) x hx
      have e : (∫ t in Ioi x, (ouW a t : ℂ) * ((β * G t : ℝ) : ℂ)) =
          ((∫ t in Ioi x, ouW a t * (β * G t) : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs] at q
      exact q
    have hgw : ∀ t, gw a t = ouW a t := fun t => by unfold gw ouW; congr 1; ring
    have hpull : β * (Real.exp (a * x ^ 2 / 2) * ∫ t in Ioi x, gw a t * G t) =
        Real.exp (a * x ^ 2 / 2) * ∫ t in Ioi x, ouW a t * (β * G t) := by
      have e : (∫ t in Ioi x, ouW a t * (β * G t)) = β * ∫ t in Ioi x, gw a t * G t := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        show ouW a t * (β * G t) = β * (gw a t * G t)
        rw [hgw]; ring
      rw [e]; ring
    have hexp1 : Real.exp (a * x ^ 2 / 2) * ouW a x = 1 := by
      unfold ouW
      rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
    have hT2 : |Real.exp (a * x ^ 2 / 2) * ∫ t in Ioi x, ouW a t * (β * G t)| ≤
        10 ^ 7 * P ^ 3 * M * (1 + x) ^ 2 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_mul_of_nonneg_left hI (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← mul_assoc, hexp1, one_mul]
    -- the boundary term
    have hT1 : |β * (A' * x ^ 2 / 2 * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x)| ≤
        36 * (P ^ 3 * (1 + x) ^ 2) := by
      have q1 := (hFa x hx).2
      have e1 : Pstar (mZero canonK canonK' β ν).2.2.2.1 = P := by rw [hPDef, haDef]; rfl
      rw [e1] at q1
      have q2 : |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤ 32 * P * (1 + x) := by
        have q3 := abs_sub_abs_le_abs_sub (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) (-2)
        rw [abs_neg, abs_two, sub_neg_eq_add] at q3
        have q4 : 2 ≤ 2 * P * (1 + x) := by nlinarith
        linarith
      have e : β * (A' * x ^ 2 / 2 * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) =
          (β * A') / 2 * x * (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) := by ring
      rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (β * A') / 2 * x)]
      calc (β * A') / 2 * x * |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤
            11 / 10 * (1 + x) * (32 * P * (1 + x)) :=
            mul_le_mul (mul_le_mul (by linarith) (by linarith) hx (by norm_num)) q2 (abs_nonneg _)
              (by positivity)
        _ = 35.2 * (P * (1 + x) ^ 2) := by ring
        _ ≤ 36 * (P ^ 3 * (1 + x) ^ 2) := by
            have q5 : P * (1 + x) ^ 2 ≤ P ^ 3 * (1 + x) ^ 2 :=
              mul_le_mul_of_nonneg_right (hP2.trans hP3) (by positivity)
            have q6 : 0 ≤ P ^ 3 * (1 + x) ^ 2 := by positivity
            linarith
    rw [show (fun t => gw a t * (-(A' * t ^ 2 / 2) * (2 * a - profR canonK canonK' ν β t) +
      (2 * A' - deriv (fun s => profR canonK canonK' ν s t) β))) = fun t => gw a t * G t by
        funext t; rw [hG]]
    rw [mul_sub, hpull]
    refine (abs_sub _ _).trans ((add_le_add hT1 hT2).trans ?_)
    have e : (10 ^ 8 * (1 + M) + 30 * C₅ * E₀ + 2000000) * P ^ 3 * (1 + x) ^ 2 =
        (10 ^ 8 * (1 + M) + 30 * C₅ * E₀ + 2000000) * (P ^ 3 * (1 + x) ^ 2) := by ring
    have e' : 36 * (P ^ 3 * (1 + x) ^ 2) + 10 ^ 7 * P ^ 3 * M * (1 + x) ^ 2 =
        (36 + 10 ^ 7 * M) * (P ^ 3 * (1 + x) ^ 2) := by ring
    rw [e, e']
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ 30 * C₅ * E₀ := by positivity
    linarith
  · have hC1 : 0 ≤ C₅ * E₀ := by positivity
    have ha7 : 1 ≤ a ^ 7 := one_le_pow₀ ha1
    have hx3 : 0 ≤ (1 + x) ^ 3 := by positivity
    have hZ0 : 0 ≤ a ^ 7 * P ^ 2 * (1 + x) ^ 3 := by positivity
    have fin : ∀ {T c : ℝ}, T ≤ c * (a ^ 7 * P ^ 2 * (1 + x) ^ 3) →
        c ≤ 10 ^ 8 * (1 + M) + 30 * C₅ * E₀ + 2000000 →
        T ≤ (10 ^ 8 * (1 + M) + 30 * C₅ * E₀ + 2000000) * a ^ 7 * P ^ 2 * (1 + x) ^ 3 := by
      intro T c h h'
      refine h.trans ((mul_le_mul_of_nonneg_right h' hZ0).trans (le_of_eq (by ring)))
    rcases le_or_gt x 3 with hx3' | hx3'
    · have q1 := (h5 β b5 ν hν x hx).2
      rw [← haDef, ← hPDef] at q1
      have q2 : Real.exp (x ^ 2 / 2) ≤ E₀ := by
        rw [hE₀]; exact Real.exp_le_exp.mpr (by nlinarith)
      refine fin (c := C₅ * E₀) ?_ (by nlinarith)
      rw [abs_mul, abs_of_nonneg hx]
      calc x * |β * deriv (fun t => asmF' canonK canonK' t ν (mZero canonK canonK' t ν) x) β| ≤
            (1 + x) * (C₅ * a ^ 7 * P * ((1 + x) ^ 2 * E₀)) :=
            mul_le_mul (by linarith) (q1.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left q2 (by positivity)) (by positivity))) (abs_nonneg _)
              (by linarith)
        _ = C₅ * E₀ * (a ^ 7 * (1 + x) ^ 3) * P := by ring
        _ ≤ C₅ * E₀ * (a ^ 7 * (1 + x) ^ 3) * P ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = C₅ * E₀ * (a ^ 7 * P ^ 2 * (1 + x) ^ 3) := by ring
    · have q0 : aR β (mZero canonK canonK' β ν) + 20 * 1 *
          Real.log (Pstar (mZero canonK canonK' β ν).2.2.2.1) /
            Pstar (mZero canonK canonK' β ν).2.2.2.1 ≤ x := by
        have e1 : Pstar (mZero canonK canonK' β ν).2.2.2.1 = P := by rw [hPDef, haDef]; rfl
        rw [e1]
        have q2 := hAF.hR2
        have q3 : Real.log P ≤ a := by rw [hPDef, haDef]; exact F.hlogP
        have q4 : 20 * a ≤ P := by
          have h9' := F.hexpP
          rw [← haDef, ← hPDef] at h9'
          have h10 := Real.add_one_le_exp (a / 4)
          have h11 : Real.exp (a / 2) = Real.exp (a / 4) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          have h12 : 50000 ≤ a := by rw [haDef]; exact ha5
          have h13 : 20 * a ≤ Real.exp (a / 4) ^ 2 := by nlinarith [Real.exp_pos (a / 4)]
          rw [h11] at h9'; linarith
        have q5 : 20 * 1 * Real.log P / P ≤ 1 := by
          rw [div_le_one hP0]; linarith
        linarith
      have q1 := h6 β b6 ν hν x q0
      have e1 : Pstar (mZero canonK canonK' β ν).2.2.2.1 = P := by rw [hPDef, haDef]; rfl
      rw [e1] at q1
      refine fin (c := 2000000) (q1.trans ?_) (by nlinarith)
      have e2 : P ^ 3 * P ^ (-1 : ℝ) = P ^ 2 := by
        rw [Real.rpow_neg_one]; field_simp
      calc 2000000 * P ^ 3 * P ^ (-1 : ℝ) * (1 + x) ^ 3 = 2000000 * (P ^ 3 * P ^ (-1 : ℝ)) * (1 + x) ^ 3 := by
            ring
        _ = 1 * (2000000 * (P ^ 2 * (1 + x) ^ 3)) := by rw [e2]; ring
        _ ≤ a ^ 7 * (2000000 * (P ^ 2 * (1 + x) ^ 3)) := mul_le_mul_of_nonneg_right ha7 (by positivity)
        _ = 2000000 * (a ^ 7 * P ^ 2 * (1 + x) ^ 3) := by ring

/-- Local boundedness of the polynomial scales. -/
lemma scale_locally_bounded {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) : ∃ β₁ : ℝ,
    (ContDiffOn ℝ 1 (refA ν) (Ici β₁) ∧ ContDiffOn ℝ 1 (refMu ν) (Ici β₁) ∧
      ContDiffOn ℝ 1 (Dyn.refP ν) (Ici β₁)) ∧
    ∀ β₀, β₁ < β₀ → ∀ (C : ℝ) (n m : ℕ), ∃ A : ℝ, 0 ≤ A ∧
      ∀ᶠ β in 𝓝 β₀, C * refA ν β ^ n * Dyn.refP ν β ^ m ≤ A := by
  obtain ⟨β₁, h1⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨hA, hM, hP, -⟩ := h1 ν hν
  refine ⟨β₁, ⟨hA, hM, hP⟩, fun β₀ hβ₀ C n m => ?_⟩
  have cA : ContinuousAt (refA ν) β₀ := (hA.contDiffAt (Ici_mem_nhds hβ₀)).continuousAt
  have cP : ContinuousAt (Dyn.refP ν) β₀ := (hP.contDiffAt (Ici_mem_nhds hβ₀)).continuousAt
  have c : ContinuousAt (fun β => C * refA ν β ^ n * Dyn.refP ν β ^ m) β₀ :=
    (continuousAt_const.mul (cA.pow n)).mul (cP.pow m)
  refine ⟨|C * refA ν β₀ ^ n * Dyn.refP ν β₀ ^ m| + 1, by positivity, ?_⟩
  filter_upwards [c.eventually (gt_mem_nhds (show C * refA ν β₀ ^ n * Dyn.refP ν β₀ ^ m <
    |C * refA ν β₀ ^ n * Dyn.refP ν β₀ ^ m| + 1 by
      linarith [le_abs_self (C * refA ν β₀ ^ n * Dyn.refP ν β₀ ^ m)]))] with β hβ
  exact hβ.le

/-- A jointly `C¹` family with cubic envelopes for `g` and `β∂_βg` is `C¹` in the Gaussian space, with the
logarithmic parameter derivative `β∂_βg`. -/
lemma toLpOU_dot_C1 {b : ℝ} (hb : 0 < b) {B β δ A : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ → ℝ} (hg : JointC1 B g)
    (hpos : ∀ t ∈ ball β δ, B < t ∧ 1 < t)
    (hg0 : ∀ t ∈ ball β δ, ∀ x, 0 ≤ x → |g t x| ≤ A * (1 + x) ^ 3)
    (hg1 : ∀ t ∈ ball β δ, ∀ x, 0 ≤ x → |refDot (fun s => g s x) t| ≤ A * (1 + x) ^ 3) :
    HasDerivAt (fun t => R10.toLpOU b (fun x => (g t x : ℂ)))
      ((β⁻¹ : ℝ) • R10.toLpOU b (fun x => (refDot (fun s => g s x) β : ℂ))) β ∧
    ContinuousAt (fun t => R10.toLpOU b (fun x => (refDot (fun s => g s x) t : ℂ))) β := by
  have sect : ∀ t, B < t → ContinuousOn (fun x => g t x) (Ici 0) ∧
      ContinuousOn (fun x => deriv (fun s => g s x) t) (Ici 0) := by
    intro t ht
    have c0 : ContinuousOn (fun x : ℝ => (t, x)) (Ici 0) := by fun_prop
    have m0 : MapsTo (fun x : ℝ => (t, x)) (Ici 0) (Ioi B ×ˢ Ici 0) := fun x hx => ⟨ht, hx⟩
    exact ⟨hg.1.comp c0 m0, hg.2.2.comp c0 m0⟩
  have key := toLpOU_C1 hb (k := 3) (f := g) (fd := fun t x => deriv (fun s => g s x) t) (β₀ := β)
    (δ := δ) (A := A) (fun t ht => (sect t (hpos t ht).1).1) (fun t ht => (sect t (hpos t ht).1).2)
    (fun t ht x hx => hg0 t ht x hx.le) (fun t ht x hx => ?_)
    (fun t ht x hx => hg.2.1 t (hpos t ht).1 x hx.le) (fun t ht x hx => ?_) β (mem_ball_self hδ)
  · obtain ⟨k1, k2⟩ := key
    have hβ1 : β ≠ 0 := by linarith [(hpos β (mem_ball_self hδ)).2]
    -- `β ∂_βg` against `∂_βg`
    have hmem : MemLp (fun x => ((deriv (fun s => g s x) β : ℝ) : ℂ)) 2 (ouMeasure b) :=
      memLp_complex (memLp_of_poly_growth hb (aestronglyMeasurable_ouMeasure_of_continuousOn
        (sect β (hpos β (mem_ball_self hδ)).1).2) (C := A) (k := 3) fun x hx => by
          have q := hg1 β (mem_ball_self hδ) x hx.le
          unfold refDot at q
          rw [abs_mul] at q
          have q1 : 1 ≤ |β| := by rw [abs_of_pos (by linarith [(hpos β (mem_ball_self hδ)).2])]; linarith [(hpos β (mem_ball_self hδ)).2]
          refine le_trans ?_ q
          exact le_mul_of_one_le_left (abs_nonneg _) q1)
    have hsm : ∀ t, MemLp (fun x => ((deriv (fun s => g s x) t : ℝ) : ℂ)) 2 (ouMeasure b) →
        R10.toLpOU b (fun x => (refDot (fun s => g s x) t : ℂ)) =
          (t : ℂ) • R10.toLpOU b (fun x => ((deriv (fun s => g s x) t : ℝ) : ℂ)) := by
      intro t ht
      rw [← toLpOU_smul' _ ht]
      congr 1; funext x; unfold refDot; push_cast; ring
    constructor
    · refine k1.congr_deriv ?_
      rw [hsm β hmem]
      have : ((β⁻¹ : ℝ)) • ((β : ℂ) • R10.toLpOU b (fun x => ((deriv (fun s => g s x) β : ℝ) : ℂ))) =
          R10.toLpOU b (fun x => ((deriv (fun s => g s x) β : ℝ) : ℂ)) := by
        rw [← smul_assoc, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hβ1,
          Complex.ofReal_one, one_smul]
      exact this.symm
    · have k3 : ContinuousAt (fun t : ℝ => (t : ℂ) •
          R10.toLpOU b (fun x => ((deriv (fun s => g s x) t : ℝ) : ℂ))) β :=
        Complex.continuous_ofReal.continuousAt.smul k2
      refine k3.congr ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with t ht
      refine (hsm t ?_).symm
      refine memLp_complex (memLp_of_poly_growth hb (aestronglyMeasurable_ouMeasure_of_continuousOn
        (sect t (hpos t ht).1).2) (C := A) (k := 3) fun x hx => ?_)
      have q := hg1 t ht x hx.le
      unfold refDot at q
      rw [abs_mul] at q
      have q1 : 1 ≤ |t| := by rw [abs_of_pos (by linarith [(hpos t ht).2])]; linarith [(hpos t ht).2]
      exact le_trans (le_mul_of_one_le_left (abs_nonneg _) q1) q
  · have q := hg1 t ht x hx.le
    unfold refDot at q
    rw [abs_mul] at q
    have q1 : 1 ≤ |t| := by rw [abs_of_pos (by linarith [(hpos t ht).2])]; linarith [(hpos t ht).2]
    exact le_trans (le_mul_of_one_le_left (abs_nonneg _) q1) q
  · have c0 : ContinuousAt (fun s : ℝ => (s, x)) t := by fun_prop
    have h7 : Ioi B ×ˢ Ici 0 ∈ 𝓝 ((t, x) : ℝ × ℝ) :=
      prod_mem_nhds (Ioi_mem_nhds (hpos t ht).1) (Ici_mem_nhds hx)
    exact ContinuousAt.comp (f := fun s : ℝ => (s, x)) (x := t)
      (g := fun p : ℝ × ℝ => deriv (fun s => g s p.2) p.1) (hg.2.2.continuousAt h7) c0

set_option maxHeartbeats 800000 in
/-- **Lemma `rc9:reg`(b), the scaling column**: for `β` large and `x ≥ 0`,
`|F_a| + |Ḟ_a| ≤ Ca⁷P³(1 + x)³`; `F_a` is continuous in `(β, x)` with its parameter derivative; and
`β ↦ F_{a,β}` is `C¹` into `L²(e^{−bx²/2}dx)²` for every `b > 0`, with derivative `β⁻¹Ḟ_a`. -/
theorem scaling_column_C1 {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) : ∃ (C β₁ : ℝ), 0 ≤ C ∧
    (∀ β, β₁ < β → ∀ x, 0 ≤ x →
      |refFaU ν β x| + |refFaV ν β x| + |refFaDotU ν β x| + |refFaDotV ν β x| ≤
        C * refA ν β ^ 7 * Dyn.refP ν β ^ 3 * (1 + x) ^ 3) ∧
    JointC1 β₁ (refFaU ν) ∧ JointC1 β₁ (refFaV ν) ∧
    ∀ b : ℝ, 0 < b → ∀ β, β₁ < β →
      HasDerivAt (fun t => refColAt ν t b) ((β⁻¹ : ℝ) • toX2 b (refFaDotU ν β) (refFaDotV ν β)) β ∧
      ContinuousAt (fun t => toX2 b (refFaDotU ν t) (refFaDotV ν t)) β := by
  obtain ⟨β₁, -, h1, -, h2⟩ := profile_joint hν
  obtain ⟨C, β₂, hC, h3⟩ := fadot_poly
  obtain ⟨CF, -, β₃, h4⟩ := Fa_family canonColdFamily
  obtain ⟨β₄, -, h5⟩ := scale_locally_bounded hν
  obtain ⟨β₅, h6⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨B, hB⟩ : ∃ B, B = max (max (max β₁ β₂) (max β₃ β₄)) (max β₅ 1) := ⟨_, rfl⟩
  have hBs : ∀ β, B < β → (β₁ < β ∧ β₂ < β) ∧ (β₃ < β ∧ β₄ < β) ∧ β₅ < β ∧ 1 < β := by
    intro β hβ
    rw [hB] at hβ
    simp only [max_lt_iff] at hβ
    exact ⟨hβ.1.1, hβ.1.2, hβ.2.1, hβ.2.2⟩
  -- the values and the parameter derivatives
  have pU : ∀ {β x : ℝ}, 0 ≤ x → Dyn.profF' ν β x =
      asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    intro β x hx; unfold Dyn.profF'; simp only [hx, ↓reduceIte]
  have pV : ∀ {β x : ℝ}, 0 ≤ x → Dyn.profW' ν β x =
      asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    intro β x hx; unfold Dyn.profW'; simp only [hx, ↓reduceIte]
  have dU : ∀ β, B < β → ∀ x, 0 ≤ x → HasDerivAt (fun t => refFaU ν t x)
      (-(x * deriv (fun t => Dyn.profF' ν t x) β)) β := fun β hβ x hx =>
    ((h1.2.1 β (hBs β hβ).1.1 x hx).const_mul x).neg
  have dV : ∀ β, B < β → ∀ x, 0 ≤ x → HasDerivAt (fun t => refFaV ν t x)
      (-(x * deriv (fun t => Dyn.profW' ν t x) β)) β := fun β hβ x hx =>
    (((h2.2.1 β (hBs β hβ).1.1 x hx).const_mul x).neg).sub_const 2
  have hbd : ∀ β, B < β → ∀ x, 0 ≤ x →
      |refFaU ν β x| + |refFaV ν β x| + |refFaDotU ν β x| + |refFaDotV ν β x| ≤
        (60 + 2 * C) * refA ν β ^ 7 * Dyn.refP ν β ^ 3 * (1 + x) ^ 3 := by
    intro β hβ x hx
    obtain ⟨⟨-, b2⟩, ⟨b3, -⟩, b5, -⟩ := hBs β hβ
    obtain ⟨q1, q2⟩ := h3 β b2.le ν hν x hx
    obtain ⟨q3, q4⟩ := (h4 β b3.le ν hν).1 x hx
    have F := h6 β b5.le ν hν
    have ha : 1 ≤ refA ν β := le_trans (by norm_num) F.ha
    have hP : 1 ≤ Dyn.refP ν β := le_trans (by norm_num) F.hPb
    have e1 : Pstar (mZero canonK canonK' β ν).2.2.2.1 = Dyn.refP ν β := rfl
    rw [e1] at q3 q4
    have r1 : |refFaU ν β x| ≤ 30 * Dyn.refP ν β * (1 + x) := by
      unfold refFaU; rw [abs_neg, pU hx]; exact q3
    have r2 : |refFaV ν β x| ≤ 30 * Dyn.refP ν β * (1 + x) := by
      unfold refFaV
      have e : -(x * Dyn.profW' ν β x) - 2 = -(x * Dyn.profW' ν β x + 2) := by ring
      rw [e, abs_neg, pV hx]; exact q4
    have eU : deriv (fun t => Dyn.profF' ν t x) β =
        deriv (fun t => asmF' canonK canonK' t ν (mZero canonK canonK' t ν) x) β :=
      congrArg (fun g => deriv g β) (funext fun t => pU hx)
    have eV : deriv (fun t => Dyn.profW' ν t x) β =
        deriv (fun t => asmW' canonK canonK' t ν (mZero canonK canonK' t ν) x) β :=
      congrArg (fun g => deriv g β) (funext fun t => pV hx)
    have r3 : |refFaDotU ν β x| ≤ C * refA ν β ^ 7 * Dyn.refP ν β ^ 2 * (1 + x) ^ 3 := by
      unfold refFaDotU refDot
      rw [(dU β hβ x hx).deriv, eU]
      have e : β * -(x * deriv (fun t => asmF' canonK canonK' t ν (mZero canonK canonK' t ν) x) β) =
        -(x * (β * deriv (fun t => asmF' canonK canonK' t ν (mZero canonK canonK' t ν) x) β)) := by ring
      rw [e, abs_neg]; exact q2
    have r4 : |refFaDotV ν β x| ≤ C * Dyn.refP ν β ^ 3 * (1 + x) ^ 3 := by
      unfold refFaDotV refDot
      rw [(dV β hβ x hx).deriv, eV]
      have e : β * -(x * deriv (fun t => asmW' canonK canonK' t ν (mZero canonK canonK' t ν) x) β) =
        -(x * (β * deriv (fun t => asmW' canonK canonK' t ν (mZero canonK canonK' t ν) x) β)) := by ring
      rw [e, abs_neg, abs_mul, abs_of_nonneg hx]
      calc x * |β * deriv (fun t => asmW' canonK canonK' t ν (mZero canonK canonK' t ν) x) β| ≤
            (1 + x) * (C * Dyn.refP ν β ^ 3 * (1 + x) ^ 2) :=
            mul_le_mul (by linarith) q1 (abs_nonneg _) (by linarith)
        _ = C * Dyn.refP ν β ^ 3 * (1 + x) ^ 3 := by ring
    have hx1 : (1 : ℝ) ≤ 1 + x := by linarith
    have a7 : 1 ≤ refA ν β ^ 7 := one_le_pow₀ ha
    have p13 : Dyn.refP ν β ≤ Dyn.refP ν β ^ 3 := by
      calc Dyn.refP ν β = Dyn.refP ν β ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hP (by norm_num)
    have p23 : Dyn.refP ν β ^ 2 ≤ Dyn.refP ν β ^ 3 := pow_le_pow_right₀ hP (by norm_num)
    have x13 : 1 + x ≤ (1 + x) ^ 3 := by
      calc 1 + x = (1 + x) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hx1 (by norm_num)
    obtain ⟨T, hT⟩ : ∃ T, T = refA ν β ^ 7 * Dyn.refP ν β ^ 3 * (1 + x) ^ 3 := ⟨_, rfl⟩
    have s1 : Dyn.refP ν β * (1 + x) ≤ T := by
      rw [hT]
      calc Dyn.refP ν β * (1 + x) ≤ Dyn.refP ν β ^ 3 * (1 + x) ^ 3 :=
            mul_le_mul p13 x13 (by linarith) (by positivity)
        _ = 1 * (Dyn.refP ν β ^ 3 * (1 + x) ^ 3) := (one_mul _).symm
        _ ≤ refA ν β ^ 7 * (Dyn.refP ν β ^ 3 * (1 + x) ^ 3) :=
            mul_le_mul_of_nonneg_right a7 (by positivity)
        _ = _ := by ring
    have s2 : refA ν β ^ 7 * Dyn.refP ν β ^ 2 * (1 + x) ^ 3 ≤ T := by
      rw [hT]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p23 (by positivity)) (by positivity)
    have s3 : Dyn.refP ν β ^ 3 * (1 + x) ^ 3 ≤ T := by
      rw [hT]
      calc Dyn.refP ν β ^ 3 * (1 + x) ^ 3 = 1 * (Dyn.refP ν β ^ 3 * (1 + x) ^ 3) := (one_mul _).symm
        _ ≤ refA ν β ^ 7 * (Dyn.refP ν β ^ 3 * (1 + x) ^ 3) :=
            mul_le_mul_of_nonneg_right a7 (by positivity)
        _ = _ := by ring
    have s2' := mul_le_mul_of_nonneg_left s2 hC
    have s3' := mul_le_mul_of_nonneg_left s3 hC
    have e : (60 + 2 * C) * refA ν β ^ 7 * Dyn.refP ν β ^ 3 * (1 + x) ^ 3 =
        60 * T + C * T + C * T := by rw [hT]; ring
    have e3 : C * refA ν β ^ 7 * Dyn.refP ν β ^ 2 * (1 + x) ^ 3 =
        C * (refA ν β ^ 7 * Dyn.refP ν β ^ 2 * (1 + x) ^ 3) := by ring
    have e4 : C * Dyn.refP ν β ^ 3 * (1 + x) ^ 3 = C * (Dyn.refP ν β ^ 3 * (1 + x) ^ 3) := by ring
    rw [e]; rw [e3] at r3; rw [e4] at r4
    linarith
  -- joint regularity
  have cx : ∀ s : Set (ℝ × ℝ), ContinuousOn (fun p : ℝ × ℝ => p.2) s := fun s =>
    continuous_snd.continuousOn
  have hB1 : β₁ ≤ B := by
    rw [hB]
    exact (le_max_left β₁ β₂).trans ((le_max_left _ _).trans (le_max_left _ _))
  have jU : JointC1 B (refFaU ν) := by
    have h1' := h1.mono hB1
    refine ⟨((cx _).mul h1'.1).neg, fun β hβ x hx => (dU β hβ x hx).differentiableAt.hasDerivAt, ?_⟩
    refine (((cx _).mul h1'.2.2).neg).congr fun p hp => ?_
    exact (dU p.1 hp.1 p.2 hp.2).deriv
  have jV : JointC1 B (refFaV ν) := by
    have h2' := h2.mono hB1
    refine ⟨(((cx _).mul h2'.1).neg).sub continuousOn_const,
      fun β hβ x hx => (dV β hβ x hx).differentiableAt.hasDerivAt, ?_⟩
    refine (((cx _).mul h2'.2.2).neg).congr fun p hp => ?_
    exact (dV p.1 hp.1 p.2 hp.2).deriv
  refine ⟨60 + 2 * C, B, by linarith, hbd, jU, jV, fun b hb β hβ => ?_⟩
  -- the ball on which the envelopes are uniform
  obtain ⟨A, hA0, hA⟩ := h5 β (hBs β hβ).2.1.2 (60 + 2 * C) 7 3
  obtain ⟨δ, hδ, hδA⟩ := Metric.eventually_nhds_iff_ball.mp (hA.and (Ioi_mem_nhds hβ))
  have hen : ∀ t ∈ ball β δ, ∀ x, 0 ≤ x → |refFaU ν t x| ≤ A * (1 + x) ^ 3 ∧
      |refFaV ν t x| ≤ A * (1 + x) ^ 3 ∧ |refFaDotU ν t x| ≤ A * (1 + x) ^ 3 ∧
      |refFaDotV ν t x| ≤ A * (1 + x) ^ 3 := by
    intro t ht x hx
    obtain ⟨g1, g2⟩ := hδA t ht
    have g3 := (hbd t g2 x hx).trans (mul_le_mul_of_nonneg_right g1 (by positivity))
    have := abs_nonneg (refFaU ν t x)
    have := abs_nonneg (refFaV ν t x)
    have := abs_nonneg (refFaDotU ν t x)
    have := abs_nonneg (refFaDotV ν t x)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hpos : ∀ t ∈ ball β δ, B < t ∧ 1 < t := fun t ht => ⟨(hδA t ht).2, (hBs t (hδA t ht).2).2.2.2⟩
  obtain ⟨u1, u2⟩ := toLpOU_dot_C1 hb hδ jU hpos (fun t ht x hx => (hen t ht x hx).1)
    fun t ht x hx => (hen t ht x hx).2.2.1
  obtain ⟨v1, v2⟩ := toLpOU_dot_C1 hb hδ jV hpos (fun t ht x hx => (hen t ht x hx).2.1)
    fun t ht x hx => (hen t ht x hx).2.2.2
  exact ⟨u1.prodMk v1, u2.prodMk v2⟩

end ThermoBlowup.Reg
