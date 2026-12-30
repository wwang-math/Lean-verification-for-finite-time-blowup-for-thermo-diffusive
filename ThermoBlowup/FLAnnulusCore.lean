/-
Copyright (c) 2026. All rights reserved.

# The fixed-low fuel column on the whole annulus (Lemma `fixedlowv4:localized`)

On the annulus `|z - μ| ≤ Ba` (`B ≥ 1`) the cold reaction bound `E ≤ e^{-(6B+16)a}` keeps the
sharp cold Robin defect `δ_D ≤ 36a²e^{6 - (2B+11)a}` and the actual-free error
`T ≤ 36a²e^{9 - 9a} + 2C_re^{3 - 18a}` small, so the column factor is `≤ 4(C_r + 1)²` and the
fuel column is Hilbert–Schmidt with `‖Φ_z√r‖_HS ≤ (5(W + 1)(C_r + 1) + C_f)/√P`
(`fl_column_core_hs`).
-/
import ThermoBlowup.FLColumnHS
import ThermoBlowup.FLColumnCore

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section FLArithB

/-- The Robin smallness on the annulus `|z - μ| ≤ Ba`, `E ≤ e^{-(6B+16)a}`:
`ν⁻¹εx_c e^{2(1 + 2(a + Ba + ε))}(1 + M + 2a)e^{ax_c²/(2ν)} ≤ 6ae^{6 - (2B+11)a} ≤ 1/2`. -/
lemma fl_robin_small_B {a ν M xc Bz : ℝ} (ha : 2 ≤ a) (hBz : 1 ≤ Bz) (hν1 : 1 / 2 ≤ ν)
    (hM0 : 0 ≤ M) (haM : 8 * M ≤ a) (hxc0 : 0 ≤ xc) (hxc1 : xc ≤ 1) :
    ν⁻¹ * Real.exp (-((6 * Bz + 16) * a)) * xc *
        Real.exp (2 * (1 + 2 * (a + Bz * a + Real.exp (-((6 * Bz + 16) * a))))) *
        (1 + (M + 2 * a)) * Real.exp (a * xc ^ 2 / (2 * ν)) ≤
        6 * a * Real.exp (6 - (2 * Bz + 11) * a) ∧
      6 * a * Real.exp (6 - (2 * Bz + 11) * a) ≤ 1 / 2 := by
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < a := by linarith
  set εc := Real.exp (-((6 * Bz + 16) * a)) with hεcd
  have hεc0 : 0 ≤ εc := (Real.exp_pos _).le
  have hεc1 : εc ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
  have he1 : Real.exp (2 * (1 + 2 * (a + Bz * a + εc))) ≤ Real.exp ((4 * Bz + 4) * a + 6) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hsc : a * xc ^ 2 / (2 * ν) ≤ a := by
    rw [div_le_iff₀ (by positivity)]
    have : xc ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have he2 : Real.exp (a * xc ^ 2 / (2 * ν)) ≤ Real.exp a := Real.exp_le_exp.mpr hsc
  have hM3 : 1 + (M + 2 * a) ≤ 3 * a := by linarith
  have hM' : 0 ≤ 1 + (M + 2 * a) := by linarith
  constructor
  · calc ν⁻¹ * εc * xc * Real.exp (2 * (1 + 2 * (a + Bz * a + εc))) * (1 + (M + 2 * a)) *
          Real.exp (a * xc ^ 2 / (2 * ν))
        ≤ 2 * εc * 1 * Real.exp ((4 * Bz + 4) * a + 6) * (3 * a) * Real.exp a := by gcongr
      _ = 6 * a * (εc * Real.exp ((4 * Bz + 4) * a + 6) * Real.exp a) := by ring
      _ = 6 * a * Real.exp (6 - (2 * Bz + 11) * a) := by
          rw [hεcd, ← Real.exp_add, ← Real.exp_add]; ring_nf
  · have h := fl_exp_aux1 ha
    have e : Real.exp (6 - 11 * a) * Real.exp (11 * a) = Real.exp 6 := by
      rw [← Real.exp_add]; ring_nf
    have hp := Real.exp_pos (11 * a)
    have hq := Real.exp_pos (6 - 11 * a)
    have h11 : 6 * a * Real.exp (6 - 11 * a) ≤ 1 / 2 := by nlinarith
    have hmono : Real.exp (6 - (2 * Bz + 11) * a) ≤ Real.exp (6 - 11 * a) :=
      Real.exp_le_exp.mpr (by nlinarith)
    nlinarith

/-- `δ_D ≤ 36a²e^{6 - (2B+11)a}` for the sharp cold Robin defect on the annulus. -/
lemma fl_coldDelta_le_B {a ν M xc Bz : ℝ} (ha : 2 ≤ a) (hBz : 1 ≤ Bz) (hν1 : 1 / 2 ≤ ν)
    (hM0 : 0 ≤ M) (haM : 8 * M ≤ a) (hxc0 : 0 ≤ xc) (hxc1 : xc ≤ 1) :
    coldDelta a ν M (Bz * a) (Real.exp (-((6 * Bz + 16) * a))) xc ≤
      36 * a ^ 2 * Real.exp (6 - (2 * Bz + 11) * a) := by
  obtain ⟨h1, -⟩ := fl_robin_small_B ha hBz hν1 hM0 haM hxc0 hxc1
  unfold coldDelta
  have hM3 : 1 + (M + 2 * a) ≤ 3 * a := by linarith
  have hM' : 0 ≤ 1 + (M + 2 * a) := by linarith
  have hν0 : 0 < ν := by linarith
  have h0 : 0 ≤ ν⁻¹ * Real.exp (-((6 * Bz + 16) * a)) * xc *
      Real.exp (2 * (1 + 2 * (a + Bz * a + Real.exp (-((6 * Bz + 16) * a))))) *
      (1 + (M + 2 * a)) * Real.exp (a * xc ^ 2 / (2 * ν)) := by positivity
  calc 2 * (ν⁻¹ * Real.exp (-((6 * Bz + 16) * a)) * xc *
        Real.exp (2 * (1 + 2 * (a + Bz * a + Real.exp (-((6 * Bz + 16) * a))))) *
        (1 + (M + 2 * a)) * Real.exp (a * xc ^ 2 / (2 * ν))) * (1 + (M + 2 * a))
      ≤ 2 * (6 * a * Real.exp (6 - (2 * Bz + 11) * a)) * (3 * a) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hM3 hM' (by positivity)
    _ = 36 * a ^ 2 * Real.exp (6 - (2 * Bz + 11) * a) := by ring

/-- `T ≤ 36a²e^{9 - 9a} + 2C_re^{3 - 18a}` for the actual-free error on the annulus. -/
lemma fl_coldTr_le_B {a δD Cr Bz : ℝ} (ha : 2 ≤ a) (hBz : 1 ≤ Bz) (hδ0 : 0 ≤ δD)
    (hδ : δD ≤ 36 * a ^ 2 * Real.exp (6 - (2 * Bz + 11) * a)) (hCr : 0 ≤ Cr) :
    coldTr a (Bz * a) (Real.exp (-((6 * Bz + 16) * a))) δD Cr ≤
      36 * a ^ 2 * Real.exp (9 - 9 * a) + 2 * Cr * Real.exp (3 - 18 * a) := by
  unfold coldTr
  set εc := Real.exp (-((6 * Bz + 16) * a)) with hεcd
  have ha0 : 0 < a := by linarith
  have hεc0 : 0 ≤ εc := (Real.exp_pos _).le
  have hεc1 : εc ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  set K := 1 + 2 * (a + Bz * a + εc) with hKd
  have hK1 : 1 ≤ K := by rw [hKd]; nlinarith
  have hK2 : K ≤ (2 * Bz + 2) * a + 3 := by rw [hKd]; nlinarith
  have h1 : 2 * εc * Cr / K ≤ 2 * εc * Cr := div_le_self (by positivity) hK1
  have he : Real.exp K ≤ Real.exp ((2 * Bz + 2) * a + 3) := Real.exp_le_exp.mpr hK2
  have e1 : Real.exp (6 - (2 * Bz + 11) * a) * Real.exp ((2 * Bz + 2) * a + 3) =
      Real.exp (9 - 9 * a) := by rw [← Real.exp_add]; ring_nf
  have e2 : εc * Real.exp ((2 * Bz + 2) * a + 3) = Real.exp (3 - (4 * Bz + 14) * a) := by
    rw [hεcd, ← Real.exp_add]; ring_nf
  have h3 : Real.exp (3 - (4 * Bz + 14) * a) ≤ Real.exp (3 - 18 * a) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc (δD + 2 * εc * Cr / K) * Real.exp K
      ≤ (36 * a ^ 2 * Real.exp (6 - (2 * Bz + 11) * a) + 2 * εc * Cr) *
          Real.exp ((2 * Bz + 2) * a + 3) := by gcongr
    _ = 36 * a ^ 2 * (Real.exp (6 - (2 * Bz + 11) * a) * Real.exp ((2 * Bz + 2) * a + 3)) +
          2 * Cr * (εc * Real.exp ((2 * Bz + 2) * a + 3)) := by ring
    _ = 36 * a ^ 2 * Real.exp (9 - 9 * a) + 2 * Cr * Real.exp (3 - (4 * Bz + 14) * a) := by
        rw [e1, e2]
    _ ≤ 36 * a ^ 2 * Real.exp (9 - 9 * a) + 2 * Cr * Real.exp (3 - 18 * a) := by gcongr

/-- **The fixed-low column factor on the annulus**: `colFacR ≤ 4(C_r + 1)²`. -/
lemma fl_colFacR_le_B {a xc xZ Cr T : ℝ} (ha : 4 ≤ a) (hxc0 : 0 ≤ xc) (hxc1 : xc ≤ 1)
    (hxZ1 : 1 ≤ xZ) (hxZc : xZ - xc ≤ 1) (hCr : 0 ≤ Cr) (hT0 : 0 ≤ T)
    (hT : T ≤ 36 * a ^ 2 * Real.exp (9 - 9 * a) + 2 * Cr * Real.exp (3 - 18 * a)) :
    colFacR a xc xZ Cr T ≤ 4 * (Cr + 1) ^ 2 := by
  have h7 : 36 * a ^ 2 * Real.exp (9 - 9 * a) ≤ 36 * a ^ 2 * Real.exp (9 - 7 * a) := by
    gcongr; linarith
  have h16 : 2 * Cr * Real.exp (3 - 18 * a) ≤ 2 * Cr * Real.exp (3 - 16 * a) := by
    gcongr; linarith
  exact fl_colFacR_le ha hxc0 hxc1 hxZ1 hxZc hCr hT0 (by linarith)

end FLArithB

section FLCoreHS

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

set_option maxHeartbeats 8000000 in
/-- **The fixed-low fuel column on the annulus in Hilbert–Schmidt form** (first term of equation
`fixedlowv4:column`): for `z` with the block hypotheses, `|z - μ| ≤ Ba` (`B ≥ 1`), the cold
reaction bound `E ≤ e^{-(6B+16)a}` on the cold interval, the ratio `C_r` of the free cold
continuation, the profile tail mass `P^{-20}` and the adjoint point bound `C_fP⁴`:
`Φ_z√r` is Hilbert–Schmidt with `‖Φ_z√r‖_HS ≤ (5(W + 1)(C_r + 1) + C_f)/√P`. -/
theorem fl_column_core_hs (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    {Ps Z δ M Qinf ch εE Cf0 Cr : ℝ}
    (B : BlockHyp a ν Pr.μ Ps innerC0 Z δ M Qinf ch εE z Pr.E Pr.F)
    (hPs1 : 1 ≤ Ps) (ha400 : 400 ≤ a) {Bz : ℝ} (hBz : 1 ≤ Bz)
    (hD1 : fuelD a Ps innerC0 Z δ M Qinf ch εE ≤ 1)
    (hEcold : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ Real.exp (-((6 * Bz + 16) * a)))
    (hzL : ‖z - (Pr.μ : ℂ)‖ ≤ Bz * a) (hCr0 : 0 ≤ Cr)
    (hCr : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), ‖freeH ν a (z - Pr.μ - a) x‖ ≤
      Cr * Real.exp (-(a * (xof Ps innerC0 (-Z) ^ 2 - x ^ 2) / (2 * ν))) *
        ‖freeH ν a (z - Pr.μ - a) (xof Ps innerC0 (-Z))‖)
    (h8 : 8 * (‖z‖ + Pr.μ) ≤ a ^ 2)
    (hTi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet Ps innerC0 (Z - 1)))
    (hT : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 (Z - 1), ν⁻¹ * Pr.F x ≤ 1 / Ps ^ 20)
    (hCf00 : 0 ≤ Cf0)
    (hΦadj : ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ≤ Cf0 * Ps ^ 4 * ‖g‖) :
    BasisTrace.IsHS (hermiteBasis ha) ((Φ z).comp ((Pr.Sr B.hν0).op : 𝓗 →L[ℂ] 𝓗)) ∧
    BasisTrace.hsNorm (hermiteBasis ha) ((Φ z).comp ((Pr.Sr B.hν0).op : 𝓗 →L[ℂ] 𝓗)) ≤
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
  obtain ⟨hAc0, hAc1⟩ := fl_robin_small_B (by linarith : (2 : ℝ) ≤ a) hBz hν1 hM0 haM hxc0.le hxc1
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
  obtain ⟨hIs, hκ⟩ := column_full_fl_hs Pr ha hν1 hν2 HΦ hzΦ B hEcold hzL hAc hCr hθ0 hθa hre hZ₁
    (by linarith) hTi hT (by positivity : (0 : ℝ) ≤ Cf0 * Ps ^ 4) hΦadj
  -- the factors
  have hδ := fl_coldDelta_le_B (by linarith : (2 : ℝ) ≤ a) hBz hν1 hM0 haM hxc0.le hxc1
  have hδ0 : 0 ≤ coldDelta a ν M (Bz * a) (Real.exp (-((6 * Bz + 16) * a)))
      (xof Ps innerC0 (-Z)) := by
    unfold coldDelta; have := hxc0.le; have : 0 ≤ Bz * a := by positivity
    positivity
  have hTr := fl_coldTr_le_B (by linarith : (2 : ℝ) ≤ a) hBz hδ0 hδ hCr0
  have hTr0 : 0 ≤ coldTr a (Bz * a) (Real.exp (-((6 * Bz + 16) * a)))
      (coldDelta a ν M (Bz * a) (Real.exp (-((6 * Bz + 16) * a))) (xof Ps innerC0 (-Z))) Cr :=
    coldTr_nonneg ha.le (by positivity) (Real.exp_pos _).le hδ0 hCr0
  have hxZc : xof Ps innerC0 Z - xof Ps innerC0 (-Z) ≤ 1 := by
    rw [B.xof_sub, div_le_one hPs0]; linarith [B.hZP]
  have hcF := fl_colFacR_le_B (by linarith : (4 : ℝ) ≤ a) hxc0.le hxc1 hxZ1 hxZc hCr0 hTr0 hTr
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
  refine ⟨hIs, hκ.trans ?_⟩
  rw [add_div]
  exact add_le_add hk1 (hk2.trans hk3)

end FLCoreHS

end ThermoBlowup
