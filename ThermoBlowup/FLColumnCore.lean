/-
Copyright (c) 2026. All rights reserved.

# The fixed-low column for the constructed family: the explicit arithmetic

On the fixed low circle the sharp cold reaction bound `E ≤ e^{-20a}` on the cold interval, the
outer bound `M ≤ a/8` of the block hypotheses and `|z - μ| ≤ a` make the cold Robin defect
`δ_D ≤ 36a²e^{6 - 11a}` and the actual-free error `T ≤ 36a²e^{9 - 7a} + 2C_re^{3 - 16a}`; with the
Kummer ratio `C_r` the column factor is `colFacR ≤ 4(C_r + 1)²`, and the fixed-low column is
`‖Φ_z√r‖ ≤ (5(W + 1)(C_r + 1) + C_f)/√P` with `W = 6(1 + Z)√C_ρ` (`fl_column_core`). This is the
first term of equation `fixedlowv4:column` (the `P^{-1/2}` of the localized column).
-/
import ThermoBlowup.FLColumnRes
import ThermoBlowup.CPColumnCore

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup

section FLArith

/-- `12a e^6 ≤ e^{11a}` for `a ≥ 2`. -/
lemma fl_exp_aux1 {a : ℝ} (ha : 2 ≤ a) : 12 * a * Real.exp 6 ≤ Real.exp (11 * a) := by
  have h6 : (12 : ℝ) ≤ Real.exp 6 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 6 by norm_num); nlinarith
  have hae : a ≤ Real.exp a := by have := Real.add_one_le_exp a; linarith
  have e : Real.exp 6 * Real.exp a * Real.exp 6 = Real.exp (a + 12) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have h1 : 12 * a * Real.exp 6 ≤ Real.exp 6 * Real.exp a * Real.exp 6 := by
    have := mul_le_mul h6 hae (by linarith) (Real.exp_pos 6).le
    nlinarith [Real.exp_pos 6]
  rw [e] at h1
  exact h1.trans (Real.exp_le_exp.mpr (by linarith))

/-- The Robin smallness on the fixed low circle:
`ν⁻¹e^{-20a}x_c e^{2(1 + 2(2a + e^{-20a}))}(1 + M + 2a)e^{ax_c²/(2ν)} ≤ 6ae^{6 - 11a} ≤ 1/2`. -/
lemma fl_robin_small {a ν M xc : ℝ} (ha : 2 ≤ a) (hν1 : 1 / 2 ≤ ν) (hM0 : 0 ≤ M)
    (haM : 8 * M ≤ a) (hxc0 : 0 ≤ xc) (hxc1 : xc ≤ 1) :
    ν⁻¹ * Real.exp (-(20 * a)) * xc *
        Real.exp (2 * (1 + 2 * (a + a + Real.exp (-(20 * a))))) * (1 + (M + 2 * a)) *
        Real.exp (a * xc ^ 2 / (2 * ν)) ≤ 6 * a * Real.exp (6 - 11 * a) ∧
      6 * a * Real.exp (6 - 11 * a) ≤ 1 / 2 := by
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < a := by linarith
  set εc := Real.exp (-(20 * a)) with hεcd
  have hεc0 : 0 ≤ εc := (Real.exp_pos _).le
  have hεc1 : εc ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
  have he1 : Real.exp (2 * (1 + 2 * (a + a + εc))) ≤ Real.exp (8 * a + 6) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hsc : a * xc ^ 2 / (2 * ν) ≤ a := by
    rw [div_le_iff₀ (by positivity)]
    have : xc ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have he2 : Real.exp (a * xc ^ 2 / (2 * ν)) ≤ Real.exp a := Real.exp_le_exp.mpr hsc
  have hM3 : 1 + (M + 2 * a) ≤ 3 * a := by linarith
  have hM' : 0 ≤ 1 + (M + 2 * a) := by linarith
  constructor
  · calc ν⁻¹ * εc * xc * Real.exp (2 * (1 + 2 * (a + a + εc))) * (1 + (M + 2 * a)) *
          Real.exp (a * xc ^ 2 / (2 * ν))
        ≤ 2 * εc * 1 * Real.exp (8 * a + 6) * (3 * a) * Real.exp a := by gcongr
      _ = 6 * a * (εc * Real.exp (8 * a + 6) * Real.exp a) := by ring
      _ = 6 * a * Real.exp (6 - 11 * a) := by
          rw [hεcd, ← Real.exp_add, ← Real.exp_add]; ring_nf
  · have h := fl_exp_aux1 ha
    have e : Real.exp (6 - 11 * a) * Real.exp (11 * a) = Real.exp 6 := by
      rw [← Real.exp_add]; ring_nf
    have hp := Real.exp_pos (11 * a)
    have hq := Real.exp_pos (6 - 11 * a)
    nlinarith

/-- `δ_D ≤ 36a²e^{6 - 11a}` for the sharp cold Robin defect on the fixed low circle. -/
lemma fl_coldDelta_le {a ν M xc : ℝ} (ha : 2 ≤ a) (hν1 : 1 / 2 ≤ ν) (hM0 : 0 ≤ M)
    (haM : 8 * M ≤ a) (hxc0 : 0 ≤ xc) (hxc1 : xc ≤ 1) :
    coldDelta a ν M a (Real.exp (-(20 * a))) xc ≤ 36 * a ^ 2 * Real.exp (6 - 11 * a) := by
  obtain ⟨h1, -⟩ := fl_robin_small ha hν1 hM0 haM hxc0 hxc1
  unfold coldDelta
  have hM3 : 1 + (M + 2 * a) ≤ 3 * a := by linarith
  have hM' : 0 ≤ 1 + (M + 2 * a) := by linarith
  have hν0 : 0 < ν := by linarith
  have h0 : 0 ≤ ν⁻¹ * Real.exp (-(20 * a)) * xc *
      Real.exp (2 * (1 + 2 * (a + a + Real.exp (-(20 * a))))) * (1 + (M + 2 * a)) *
      Real.exp (a * xc ^ 2 / (2 * ν)) := by positivity
  calc 2 * (ν⁻¹ * Real.exp (-(20 * a)) * xc *
        Real.exp (2 * (1 + 2 * (a + a + Real.exp (-(20 * a))))) * (1 + (M + 2 * a)) *
        Real.exp (a * xc ^ 2 / (2 * ν))) * (1 + (M + 2 * a))
      ≤ 2 * (6 * a * Real.exp (6 - 11 * a)) * (3 * a) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hM3 hM' (by positivity)
    _ = 36 * a ^ 2 * Real.exp (6 - 11 * a) := by ring

/-- `T ≤ 36a²e^{9 - 7a} + 2C_re^{3 - 16a}` for the actual-free error on the fixed low circle. -/
lemma fl_coldTr_le {a δD Cr : ℝ} (ha : 2 ≤ a) (hδ0 : 0 ≤ δD)
    (hδ : δD ≤ 36 * a ^ 2 * Real.exp (6 - 11 * a)) (hCr : 0 ≤ Cr) :
    coldTr a a (Real.exp (-(20 * a))) δD Cr ≤
      36 * a ^ 2 * Real.exp (9 - 7 * a) + 2 * Cr * Real.exp (3 - 16 * a) := by
  unfold coldTr
  set εc := Real.exp (-(20 * a)) with hεcd
  have hεc0 : 0 ≤ εc := (Real.exp_pos _).le
  have hεc1 : εc ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set K := 1 + 2 * (a + a + εc) with hKd
  have hK1 : 1 ≤ K := by rw [hKd]; nlinarith
  have hK2 : K ≤ 4 * a + 3 := by rw [hKd]; linarith
  have h1 : 2 * εc * Cr / K ≤ 2 * εc * Cr := div_le_self (by positivity) hK1
  have he : Real.exp K ≤ Real.exp (4 * a + 3) := Real.exp_le_exp.mpr hK2
  calc (δD + 2 * εc * Cr / K) * Real.exp K
      ≤ (36 * a ^ 2 * Real.exp (6 - 11 * a) + 2 * εc * Cr) * Real.exp (4 * a + 3) := by
        gcongr
    _ = 36 * a ^ 2 * (Real.exp (6 - 11 * a) * Real.exp (4 * a + 3)) +
          2 * Cr * (εc * Real.exp (4 * a + 3)) := by ring
    _ = 36 * a ^ 2 * Real.exp (9 - 7 * a) + 2 * Cr * Real.exp (3 - 16 * a) := by
        rw [hεcd, ← Real.exp_add, ← Real.exp_add]; ring_nf

/-- `2592a⁴e^{18 - 27a/2} ≤ 1` for `a ≥ 4`. -/
lemma fl_exp_aux2 {a : ℝ} (ha : 4 ≤ a) : 2592 * a ^ 4 * Real.exp (18 - 27 * a / 2) ≤ 1 := by
  have ha0 : 0 ≤ a := by linarith
  have h4 : a ^ 4 ≤ 24 * Real.exp a := by
    have := Real.pow_div_factorial_le_exp a ha0 4
    norm_num [Nat.factorial] at this
    linarith
  have h6 : (25 : ℝ) ≤ Real.exp 6 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 6 by norm_num); nlinarith
  have h24 : (62208 : ℝ) ≤ Real.exp 24 := by
    have e : Real.exp 24 = Real.exp 6 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    have : (25 : ℝ) ^ 4 ≤ Real.exp 6 ^ 4 := pow_le_pow_left₀ (by norm_num) h6 4
    nlinarith
  have hE := Real.exp_pos (18 - 27 * a / 2)
  calc 2592 * a ^ 4 * Real.exp (18 - 27 * a / 2)
      ≤ 2592 * (24 * Real.exp a) * Real.exp (18 - 27 * a / 2) := by gcongr
    _ = 62208 * (Real.exp a * Real.exp (18 - 27 * a / 2)) := by ring
    _ ≤ Real.exp 24 * (Real.exp a * Real.exp (18 - 27 * a / 2)) := by gcongr
    _ = Real.exp (42 - 25 * a / 2) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)

/-- **The fixed-low column factor**: `colFacR ≤ 4(C_r + 1)²`. -/
lemma fl_colFacR_le {a xc xZ Cr T : ℝ} (ha : 4 ≤ a) (hxc0 : 0 ≤ xc) (hxc1 : xc ≤ 1)
    (hxZ1 : 1 ≤ xZ) (hxZc : xZ - xc ≤ 1) (hCr : 0 ≤ Cr) (hT0 : 0 ≤ T)
    (hT : T ≤ 36 * a ^ 2 * Real.exp (9 - 7 * a) + 2 * Cr * Real.exp (3 - 16 * a)) :
    colFacR a xc xZ Cr T ≤ 4 * (Cr + 1) ^ 2 := by
  have ha0 : 0 < a := by linarith
  unfold colFacR
  have hm : 1 / ouW a xc ≤ Real.exp (a / 2) := by
    unfold ouW
    rw [one_div, ← Real.exp_neg, neg_neg]
    apply Real.exp_le_exp.mpr
    have : xc ^ 2 ≤ 1 := by nlinarith
    nlinarith
  set A := 36 * a ^ 2 * Real.exp (9 - 7 * a) with hAd
  set B := 2 * Cr * Real.exp (3 - 16 * a) with hBd
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hT2 : T ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) := by
    have := pow_le_pow_left₀ hT0 hT 2
    nlinarith [sq_nonneg (A - B)]
  have hA2 : A ^ 2 * Real.exp (a / 2) = 1296 * a ^ 4 * Real.exp (18 - 27 * a / 2) := by
    rw [hAd, mul_pow, mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; ring_nf
  have hB2 : B ^ 2 * Real.exp (a / 2) = 4 * Cr ^ 2 * Real.exp (6 - 63 * a / 2) := by
    rw [hBd, mul_pow, mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; ring_nf
  have hA2' : 2 * (A ^ 2 * Real.exp (a / 2)) ≤ 1 := by
    rw [hA2]; have := fl_exp_aux2 ha; linarith
  have hB2' : 2 * (B ^ 2 * Real.exp (a / 2)) ≤ Cr ^ 2 := by
    rw [hB2]
    have h8 : (8 : ℝ) ≤ Real.exp 6 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 6 by norm_num); nlinarith
    have he : Real.exp 6 * Real.exp (6 - 63 * a / 2) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
    have hp := Real.exp_pos (6 - 63 * a / 2)
    have : 8 * Real.exp (6 - 63 * a / 2) ≤ 1 := by nlinarith
    nlinarith [sq_nonneg Cr]
  have hTm : T ^ 2 / ouW a xc ≤ 1 + Cr ^ 2 := by
    rw [div_eq_mul_one_div]
    have hm0 : 0 ≤ 1 / ouW a xc := by have := ouW_pos a xc; positivity
    calc T ^ 2 * (1 / ouW a xc) ≤ (2 * (A ^ 2 + B ^ 2)) * Real.exp (a / 2) :=
          mul_le_mul hT2 hm (by positivity) (by positivity)
      _ = 2 * (A ^ 2 * Real.exp (a / 2)) + 2 * (B ^ 2 * Real.exp (a / 2)) := by ring
      _ ≤ 1 + Cr ^ 2 := add_le_add hA2' hB2'
  have hz : 2 / (a * xZ) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  nlinarith

/-- `Q√F ≤ 5(W + 1)(C_r + 1)/√P` from `Q ≤ e^{1/12}(W + 1)/(ν√P)` and `F ≤ 4(C_r + 1)²`. -/
lemma fl_kappa_le {Q F W ν Ps Cr : ℝ} (hν1 : 1 / 2 ≤ ν) (hPs0 : 0 < Ps) (hW : 0 ≤ W)
    (hCr : 0 ≤ Cr) (hQ : Q ≤ Real.exp (1 / 12) * (W + 1) / (ν * Real.sqrt Ps))
    (hF : F ≤ 4 * (Cr + 1) ^ 2) :
    Q * Real.sqrt F ≤ 5 * (W + 1) * (Cr + 1) / Real.sqrt Ps := by
  have hν0 : 0 < ν := by linarith
  have hsP0 : 0 < Real.sqrt Ps := Real.sqrt_pos.mpr hPs0
  have he12 := exp_one_twelfth_le
  have hW1 : 0 ≤ W + 1 := by linarith
  have h1 : Real.sqrt F ≤ 2 * (Cr + 1) := by
    have := Real.sqrt_le_sqrt hF
    rwa [show (4 : ℝ) * (Cr + 1) ^ 2 = (2 * (Cr + 1)) ^ 2 by ring,
      Real.sqrt_sq (by linarith)] at this
  calc Q * Real.sqrt F ≤ Real.exp (1 / 12) * (W + 1) / (ν * Real.sqrt Ps) * (2 * (Cr + 1)) :=
        mul_le_mul hQ h1 (Real.sqrt_nonneg _) (by positivity)
    _ = Real.exp (1 / 12) * (W + 1) * (2 * (Cr + 1)) / ν / Real.sqrt Ps := by
        field_simp
    _ ≤ 5 * (W + 1) * (Cr + 1) / Real.sqrt Ps := by
        apply div_le_div_of_nonneg_right _ hsP0.le
        rw [div_le_iff₀ hν0]
        have h2 : Real.exp (1 / 12) * (W + 1) * (2 * (Cr + 1)) ≤
            11 / 10 * (W + 1) * (2 * (Cr + 1)) := by gcongr
        nlinarith [mul_nonneg hW1 (show 0 ≤ Cr + 1 by linarith)]

end FLArith

section FLCore

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

set_option maxHeartbeats 8000000 in
/-- **The fixed-low fuel column** (first term of equation `fixedlowv4:column`): for `z` with the
block hypotheses (general outer bound `M ≤ a/8`), the cold reaction bound `E ≤ e^{-20a}` on the
cold interval, `|z - μ| ≤ a`, the compact-parameter Kummer ratio `C_r` of the cold continuation,
the profile tail mass `P^{-20}` and the adjoint point bound `C_fP⁴`,
`‖Φ_z√r‖ ≤ (5(W + 1)(C_r + 1) + C_f)/√P`, `W = 6(1 + Z)√C_ρ`. -/
theorem fl_column_core (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    {Ps Z δ M Qinf ch εE Cf0 Cr : ℝ}
    (B : BlockHyp a ν Pr.μ Ps innerC0 Z δ M Qinf ch εE z Pr.E Pr.F)
    (hPs1 : 1 ≤ Ps) (ha400 : 400 ≤ a)
    (hD1 : fuelD a Ps innerC0 Z δ M Qinf ch εE ≤ 1)
    (hEcold : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ Real.exp (-(20 * a)))
    (hzL : ‖z - (Pr.μ : ℂ)‖ ≤ a) (hCr0 : 0 ≤ Cr)
    (hCr : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), ‖freeH ν a (z - Pr.μ - a) x‖ ≤
      Cr * Real.exp (-(a * (xof Ps innerC0 (-Z) ^ 2 - x ^ 2) / (2 * ν))) *
        ‖freeH ν a (z - Pr.μ - a) (xof Ps innerC0 (-Z))‖)
    (h8 : 8 * (‖z‖ + Pr.μ) ≤ a ^ 2)
    (hTi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet Ps innerC0 (Z - 1)))
    (hT : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 (Z - 1), ν⁻¹ * Pr.F x ≤ 1 / Ps ^ 20)
    (hCf00 : 0 ≤ Cf0)
    (hΦadj : ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ≤ Cf0 * Ps ^ 4 * ‖g‖) :
    ‖(Φ z).comp ((Pr.Sr B.hν0).op : 𝓗 →L[ℂ] 𝓗)‖ ≤
      (5 * (6 * (1 + Z) * Real.sqrt Crho + 1) * (Cr + 1) + Cf0) / Real.sqrt Ps := by
  have hν0 : 0 < ν := by linarith
  have hPs0 : 0 < Ps := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hZ21 := B.hZ
  have hxc1 : xof Ps innerC0 (-Z) ≤ 1 := B.xc_le
  have hxc0 : 0 < xof Ps innerC0 (-Z) := B.xc_pos
  have hxZ1 : 1 ≤ xof Ps innerC0 Z := B.xZ_ge
  have hM0 : 0 ≤ M := by linarith [B.hM]
  have haM : 8 * M ≤ a := B.haM
  obtain ⟨hAc0, hAc1⟩ := fl_robin_small (by linarith : (2 : ℝ) ≤ a) hν1 hM0 haM hxc0.le hxc1
  have hAc := hAc0.trans hAc1
  -- the hot weight
  set θ := (‖z‖ + Pr.μ) / a with hθd
  have hμ0 := B.hμ0
  have hθ0 : 0 ≤ θ := by positivity
  have haθ : a * θ = ‖z‖ + Pr.μ := by rw [hθd]; field_simp
  have hθa : 8 * θ ≤ a := by nlinarith
  have hre : ∀ x ∈ Ici (xof Ps innerC0 Z),
      0 ≤ (z - Pr.μ).re + ((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ) := by
    intro x hx
    have hx1 : 1 ≤ x := le_trans hxZ1 hx
    have hre1 : -(a * θ) ≤ (z - Pr.μ).re := by
      have h1 := Complex.abs_re_le_norm (z - Pr.μ)
      have h2 : ‖z - Pr.μ‖ ≤ ‖z‖ + Pr.μ := by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
      have := neg_abs_le (z - Pr.μ).re
      linarith
    have hθ2 : 4 * ν * θ ^ 2 ≤ a * θ / 2 := by
      have : 4 * ν * θ ^ 2 ≤ 4 * θ ^ 2 := by nlinarith
      nlinarith
    have hx2' : 1 ≤ x ^ 2 := by nlinarith
    have hc0' : 0 ≤ 2 * a * θ - 4 * ν * θ ^ 2 := by nlinarith
    have h4 : 2 * a * θ - 4 * ν * θ ^ 2 ≤ (2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 := by nlinarith
    have h5 : 2 * ν * θ ≤ a * θ / 2 := by nlinarith
    nlinarith
  -- the column
  have hZ₁ : 0 ≤ Z - 1 := by linarith
  have hκ := column_full_fl Pr ha hν1 hν2 HΦ hzΦ B hEcold hzL hAc hCr hθ0 hθa hre hZ₁
    (by linarith) hTi hT (by positivity : (0 : ℝ) ≤ Cf0 * Ps ^ 4) hΦadj
  -- the factors
  have hδ := fl_coldDelta_le (by linarith : (2 : ℝ) ≤ a) hν1 hM0 haM hxc0.le hxc1
  have hδ0 : 0 ≤ coldDelta a ν M a (Real.exp (-(20 * a))) (xof Ps innerC0 (-Z)) := by
    unfold coldDelta; have := hxc0.le; positivity
  have hTr := fl_coldTr_le (by linarith : (2 : ℝ) ≤ a) hδ0 hδ hCr0
  have hTr0 : 0 ≤ coldTr a a (Real.exp (-(20 * a)))
      (coldDelta a ν M a (Real.exp (-(20 * a))) (xof Ps innerC0 (-Z))) Cr :=
    coldTr_nonneg ha.le ha.le (Real.exp_pos _).le hδ0 hCr0
  have hxZc : xof Ps innerC0 Z - xof Ps innerC0 (-Z) ≤ 1 := by
    rw [B.xof_sub, div_le_one hPs0]; linarith [B.hZP]
  have hcF := fl_colFacR_le (by linarith : (4 : ℝ) ≤ a) hxc0.le hxc1 hxZ1 hxZc hCr0 hTr0 hTr
  have hW0 : 0 ≤ 6 * (1 + Z) * Real.sqrt Crho :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _)
  have hQ₁ := colQ_one_le hν0 hPs0 hD1
  have hk1 := fl_kappa_le hν1 hPs0 hW0 hCr0 hQ₁ hcF
  have hk2 := core_tail_le hCf00 hPs1
  have hsq : Real.sqrt Ps ≤ Ps := by
    calc Real.sqrt Ps ≤ Real.sqrt (Ps ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = Ps := Real.sqrt_sq hPs0.le
  have hk3 : Cf0 / Ps ≤ Cf0 / Real.sqrt Ps :=
    div_le_div_of_nonneg_left hCf00 (Real.sqrt_pos.mpr hPs0) hsq
  refine hκ.trans ?_
  rw [add_div]
  exact add_le_add hk1 (hk2.trans hk3)

end FLCore

end ThermoBlowup
