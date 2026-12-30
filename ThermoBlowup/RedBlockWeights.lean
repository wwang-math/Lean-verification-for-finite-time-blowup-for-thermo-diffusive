/-
Copyright (c) 2026. All rights reserved.

# The block estimate: gauge weights, the main term and the fuel comparison

In the inner variable `η = c₀ + P(x - 1)`, `x(η) = xof P c₀ η`, the transferred sources of
`lowv4:reduction` are `√(F/ν)·√P e^{ax²/4} f(η)` (`gaugeSrc`). With `b₀ = a(1-ν)/(4ν)` and
`t(η) = b₀(x(η)² - x_c²)` the fuel solution `W = K_n e^{-ax²/(4ν)}u` (`K_n = ν√P e^{b₀x_c²}`) obeys
the inner equation with source `B·h`, `B = e^{-t}√(F/ν)/P`, and the main term is
`ν⟨√rU⁻¹f, u⟩ = ∫_J A f̄ W`, `A = e^{t}√(F/ν)/P` (`main_cov`). Both weights are within
`s = 9aZ/(2P) + δ` of `u = √V` (`wA_bounds`, `wB_bounds`), which gives the main term estimate
(`block_main`) through the fuel comparison (`block_fuel`, from `fuel_block`).
-/
import ThermoBlowup.RedBlockMain

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup

/-- The gauge exponent `b₀ = a(1-ν)/(4ν)`. -/
noncomputable def bExp (a ν : ℝ) : ℝ := a * (1 - ν) / (4 * ν)

/-- The rescaling constant `K_n = ν√P e^{b₀x_c²}`. -/
noncomputable def Kn (a ν P c₀ Z : ℝ) : ℝ :=
  ν * Real.sqrt P * Real.exp (bExp a ν * xof P c₀ (-Z) ^ 2)

/-- The window exponent `t(η) = b₀(x(η)² - x_c²)`. -/
noncomputable def tExp (a ν P c₀ Z η : ℝ) : ℝ :=
  bExp a ν * (xof P c₀ η ^ 2 - xof P c₀ (-Z) ^ 2)

/-- The gauge root `r(η) = √(F(x(η))/ν)/P`. -/
noncomputable def rG (ν P c₀ : ℝ) (F : ℝ → ℝ) (η : ℝ) : ℝ :=
  Real.sqrt (ν⁻¹ * F (xof P c₀ η)) / P

/-- The left weight `A = e^{t}r`. -/
noncomputable def wA (a ν P c₀ Z : ℝ) (F : ℝ → ℝ) (η : ℝ) : ℝ :=
  Real.exp (tExp a ν P c₀ Z η) * rG ν P c₀ F η

/-- The right weight `B = e^{-t}r`. -/
noncomputable def wB (a ν P c₀ Z : ℝ) (F : ℝ → ℝ) (η : ℝ) : ℝ :=
  Real.exp (-tExp a ν P c₀ Z η) * rG ν P c₀ F η

/-- The transferred source `√(F/ν)·√P e^{ax²/4} f(c₀ + P(x-1))`. -/
noncomputable def gaugeSrc (a ν P c₀ : ℝ) (F : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Real.sqrt (ν⁻¹ * F x) : ℂ) * (((Real.sqrt P * Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) *
    f (c₀ + P * (x - 1)))

section Basic

variable {a ν P c₀ Z : ℝ} {F : ℝ → ℝ}

lemma continuous_xof : Continuous (xof P c₀) := by unfold xof; fun_prop

lemma continuous_tExp : Continuous fun η => tExp a ν P c₀ Z η := by
  unfold tExp; exact continuous_const.mul ((continuous_xof.pow 2).sub continuous_const)

lemma continuous_rG (hF : Continuous F) : Continuous (rG ν P c₀ F) := by
  unfold rG; exact ((continuous_const.mul (hF.comp continuous_xof)).sqrt).div_const _

lemma continuous_wA (hF : Continuous F) : Continuous (wA a ν P c₀ Z F) := by
  unfold wA; exact (Real.continuous_exp.comp continuous_tExp).mul (continuous_rG hF)

lemma continuous_wB (hF : Continuous F) : Continuous (wB a ν P c₀ Z F) := by
  unfold wB; exact (Real.continuous_exp.comp continuous_tExp.neg).mul (continuous_rG hF)

lemma continuous_gaugeSrc (hF : Continuous F) {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (gaugeSrc a ν P c₀ F f) := by
  unfold gaugeSrc
  exact (Complex.continuous_ofReal.comp (continuous_const.mul hF).sqrt).mul
    ((Complex.continuous_ofReal.comp (continuous_const.mul (by fun_prop))).mul
      (hf.comp (by fun_prop)))

lemma continuous_natW' : Continuous (natW a ν) := by unfold natW; fun_prop

lemma Kn_pos (hν : 0 < ν) (hP : 0 < P) : 0 < Kn a ν P c₀ Z := by
  unfold Kn; have := Real.sqrt_pos.mpr hP; positivity

/-- `K_n e^{-ax²/(4ν)} = ν√P e^{-ax²/4}e^{-t}`. -/
lemma Kn_natW (hν : 0 < ν) (η : ℝ) :
    Kn a ν P c₀ Z * natW a ν (xof P c₀ η) =
      ν * Real.sqrt P * Real.exp (-(a * xof P c₀ η ^ 2) / 4) * Real.exp (-tExp a ν P c₀ Z η) := by
  unfold Kn natW tExp bExp
  rw [mul_assoc (ν * Real.sqrt P), ← Real.exp_add, mul_assoc (ν * Real.sqrt P), ← Real.exp_add]
  congr 2
  field_simp
  ring

lemma gaugeSrc_xof (hP : 0 < P) {f : ℝ → ℂ} (η : ℝ) :
    gaugeSrc a ν P c₀ F f (xof P c₀ η) = (Real.sqrt (ν⁻¹ * F (xof P c₀ η)) : ℂ) *
      (((Real.sqrt P * Real.exp (a * xof P c₀ η ^ 2 / 4) : ℝ) : ℂ) * f η) := by
  unfold gaugeSrc; rw [eta_xof hP]

lemma gaugeSrc_vanish (hP : 0 < P) {f : ℝ → ℂ} (hfs : ∀ t, t ∉ Icc (-Z) Z → f t = 0) {x : ℝ}
    (hx : x ∉ Icc (xof P c₀ (-Z)) (xof P c₀ Z)) : gaugeSrc a ν P c₀ F f x = 0 := by
  unfold gaugeSrc
  rw [hfs (c₀ + P * (x - 1)) ?_, mul_zero, mul_zero]
  intro hm
  apply hx
  constructor
  · unfold xof
    have : (-Z - c₀) / P ≤ x - 1 := by rw [div_le_iff₀ hP]; linarith [hm.1]
    linarith
  · unfold xof
    have : x - 1 ≤ (Z - c₀) / P := by rw [le_div_iff₀ hP]; linarith [hm.2]
    linarith

/-- **The main term in the inner variable**: `ν⟨√rU⁻¹f, u⟩ = ∫_J A f̄ W`. -/
theorem main_cov (hν : 0 < ν) (hP : 0 < P) (hZ : 0 ≤ Z) (hxc : 0 < xof P c₀ (-Z)) {f : ℝ → ℂ}
    (hfs : ∀ t, t ∉ Icc (-Z) Z → f t = 0) (ur : ℝ → ℂ) :
    (ν : ℂ) * ∫ x in Ioi 0, (ouW a x : ℂ) * (conj (gaugeSrc a ν P c₀ F f x) * ur x) =
      ∫ η in (-Z)..Z, (wA a ν P c₀ Z F η : ℂ) * (conj (f η) * fW a ν P c₀ (Kn a ν P c₀ Z) ur η) := by
  have hvan : ∀ x, x ∉ Icc (xof P c₀ (-Z)) (xof P c₀ Z) →
      (ouW a x : ℂ) * (conj (gaugeSrc a ν P c₀ F f x) * ur x) = 0 := by
    intro x hx; rw [gaugeSrc_vanish hP hfs hx]; simp
  rw [setIntegral_Ioi_xof hP hZ hxc hvan, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun η _ => ?_
  rw [gaugeSrc_xof hP]
  set x := xof P c₀ η
  set sx := Real.sqrt (ν⁻¹ * F x)
  set t := tExp a ν P c₀ Z η
  have hm : ouW a x * Real.exp (a * x ^ 2 / 4) = Real.exp (-(a * x ^ 2) / 4) := by
    unfold ouW; rw [← Real.exp_add]; ring_nf
  have he : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have hK := Kn_natW (a := a) (P := P) (c₀ := c₀) (Z := Z) hν η
  have key : ν * (1 / P) * ouW a x * (sx * (Real.sqrt P * Real.exp (a * x ^ 2 / 4))) =
      wA a ν P c₀ Z F η * (Kn a ν P c₀ Z * natW a ν x) := by
    rw [hK]
    unfold wA rG
    linear_combination (ν * (1 / P) * sx * Real.sqrt P) * hm -
      (sx / P * ν * Real.sqrt P * Real.exp (-(a * x ^ 2) / 4)) * he
  unfold fW
  rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  calc (ν : ℂ) * ((1 / P : ℝ) : ℂ) * ((ouW a x : ℂ) * ((sx : ℂ) *
        (((Real.sqrt P * Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) * conj (f η)) * ur x))
      = ((ν * (1 / P) * ouW a x * (sx * (Real.sqrt P * Real.exp (a * x ^ 2 / 4))) : ℝ) : ℂ) *
          (conj (f η) * ur x) := by push_cast; ring
    _ = ((wA a ν P c₀ Z F η * (Kn a ν P c₀ Z * natW a ν x) : ℝ) : ℂ) * (conj (f η) * ur x) := by
        rw [key]
    _ = (wA a ν P c₀ Z F η : ℂ) * (conj (f η) * (((Kn a ν P c₀ Z * natW a ν x : ℝ) : ℂ) * ur x)) := by
        push_cast; ring

/-- **The inner fuel source**: `σ = B·h`. -/
lemma fσ_gauge (hν : 0 < ν) (hP : 0 < P) {h : ℝ → ℂ} (η : ℝ) :
    fσ a ν P c₀ (Kn a ν P c₀ Z) (gaugeSrc a ν P c₀ F h) η = (wB a ν P c₀ Z F η : ℂ) * h η := by
  unfold fσ
  rw [gaugeSrc_xof hP]
  set x := xof P c₀ η
  set sx := Real.sqrt (ν⁻¹ * F x)
  set t := tExp a ν P c₀ Z η
  have h1 := Kn_natW (a := a) (P := P) (c₀ := c₀) (Z := Z) hν η
  have hsq : Real.sqrt P * Real.sqrt P = P := Real.mul_self_sqrt hP.le
  have hE : Real.exp (-(a * x ^ 2) / 4) * Real.exp (a * x ^ 2 / 4) = 1 := by
    rw [← Real.exp_add, show -(a * x ^ 2) / 4 + a * x ^ 2 / 4 = 0 by ring, Real.exp_zero]
  have key : Kn a ν P c₀ Z / (ν * P ^ 2) * natW a ν x *
      (sx * (Real.sqrt P * Real.exp (a * x ^ 2 / 4))) = wB a ν P c₀ Z F η := by
    unfold wB rG
    rw [show Kn a ν P c₀ Z / (ν * P ^ 2) * natW a ν x = (Kn a ν P c₀ Z * natW a ν x) / (ν * P ^ 2)
      by ring, h1]
    calc ν * Real.sqrt P * Real.exp (-(a * x ^ 2) / 4) * Real.exp (-t) / (ν * P ^ 2) *
          (sx * (Real.sqrt P * Real.exp (a * x ^ 2 / 4)))
        = ν * (Real.sqrt P * Real.sqrt P) * (Real.exp (-(a * x ^ 2) / 4) *
            Real.exp (a * x ^ 2 / 4)) * Real.exp (-t) * sx / (ν * P ^ 2) := by ring
      _ = ν * P * 1 * Real.exp (-t) * sx / (ν * P ^ 2) := by rw [hsq, hE]
      _ = Real.exp (-t) * (sx / P) := by field_simp
  calc ((Kn a ν P c₀ Z / (ν * P ^ 2) * natW a ν x : ℝ) : ℂ) * ((sx : ℂ) *
        (((Real.sqrt P * Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) * h η))
      = ((Kn a ν P c₀ Z / (ν * P ^ 2) * natW a ν x *
          (sx * (Real.sqrt P * Real.exp (a * x ^ 2 / 4))) : ℝ) : ℂ) * h η := by push_cast; ring
    _ = _ := by rw [key]

end Basic

namespace BlockHyp

variable {a ν μ P c₀ Z δ M Qinf ch εE : ℝ} {z : ℂ} {E F : ℝ → ℝ}
  (B : BlockHyp a ν μ P c₀ Z δ M Qinf ch εE z E F)
include B

lemma hZ0 : 0 ≤ Z := by linarith [B.hZ]

lemma xc_ge : 1 / 2 ≤ xof P c₀ (-Z) := by
  unfold xof
  have : -(1 / 2 : ℝ) ≤ (-Z - c₀) / P := by
    rw [le_div_iff₀ B.hP0]; linarith [B.hZP, B.hc₀, le_abs_self c₀]
  linarith

lemma xc_pos : 0 < xof P c₀ (-Z) := by linarith [B.xc_ge]

lemma xc_le : xof P c₀ (-Z) ≤ 1 := by
  unfold xof
  have : (-Z - c₀) / P ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [B.hc₀, neg_abs_le c₀]) B.hP0.le
  linarith

lemma xZ_ge : 1 ≤ xof P c₀ Z := by
  unfold xof
  have : 0 ≤ (Z - c₀) / P := div_nonneg (by linarith [B.hc₀, le_abs_self c₀]) B.hP0.le
  linarith

lemma xZ_le : xof P c₀ Z ≤ 3 / 2 := by
  unfold xof
  have : (Z - c₀) / P ≤ 1 / 2 := by
    rw [div_le_iff₀ B.hP0]; linarith [B.hZP, B.hc₀, neg_abs_le c₀]
  linarith

lemma one_sub_xc : 1 - xof P c₀ (-Z) ≤ (Z + |c₀|) / P := by
  unfold xof
  have : 1 - (1 + (-Z - c₀) / P) = (Z + c₀) / P := by field_simp; ring
  rw [this]
  exact div_le_div_of_nonneg_right (by linarith [le_abs_self c₀]) B.hP0.le

lemma xof_mono {η₁ η₂ : ℝ} (h : η₁ ≤ η₂) : xof P c₀ η₁ ≤ xof P c₀ η₂ := by
  unfold xof
  have := div_le_div_of_nonneg_right (sub_le_sub_right h c₀) B.hP0.le
  linarith

lemma xof_sub (η₁ η₂ : ℝ) : xof P c₀ η₁ - xof P c₀ η₂ = (η₁ - η₂) / P := by
  have := B.hP0
  unfold xof; field_simp; ring

lemma xof_window {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    xof P c₀ (-Z) ≤ xof P c₀ η ∧ xof P c₀ η ≤ xof P c₀ Z ∧
      xof P c₀ η - xof P c₀ (-Z) ≤ 2 * Z / P := by
  refine ⟨B.xof_mono hη.1, B.xof_mono hη.2, ?_⟩
  rw [B.xof_sub]
  exact div_le_div_of_nonneg_right (by linarith [hη.2]) B.hP0.le

/-- The inner variable of a point of `[x_c, x_Z]` lies in `J`. -/
lemma eta_mem {x : ℝ} (hx : x ∈ Icc (xof P c₀ (-Z)) (xof P c₀ Z)) :
    c₀ + P * (x - 1) ∈ Icc (-Z) Z ∧ xof P c₀ (c₀ + P * (x - 1)) = x := by
  have hP := B.hP0
  have h1 := hx.1; have h2 := hx.2
  unfold xof at h1 h2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have : (-Z - c₀) / P ≤ x - 1 := by linarith
    rw [div_le_iff₀ hP] at this; linarith
  · have : x - 1 ≤ (Z - c₀) / P := by linarith
    rw [le_div_iff₀ hP] at this; linarith
  · unfold xof; field_simp; ring

lemma bExp_nonneg : 0 ≤ bExp a ν := by
  unfold bExp
  have := B.hν0; have := B.ha0
  exact div_nonneg (mul_nonneg B.ha0.le (by linarith [B.hν2])) (by linarith)

lemma bExp_le : bExp a ν ≤ a / 4 := by
  unfold bExp
  rw [div_le_iff₀ (by linarith [B.hν0])]
  have h := mul_nonneg B.ha0.le (by linarith [B.hν1] : (0 : ℝ) ≤ 2 * ν - 1)
  nlinarith

lemma tExp_bounds {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    0 ≤ tExp a ν P c₀ Z η ∧ tExp a ν P c₀ Z η ≤ 3 * a * Z / (2 * P) ∧
      tExp a ν P c₀ Z η ≤ 1 / 12 := by
  obtain ⟨h1, h2, h3⟩ := B.xof_window hη
  have hxc := B.xc_ge; have hxZ := B.xZ_le
  unfold tExp
  set x := xof P c₀ η
  set xc := xof P c₀ (-Z)
  have hd0 : 0 ≤ x ^ 2 - xc ^ 2 := by nlinarith
  have hd1 : x ^ 2 - xc ^ 2 ≤ 6 * Z / P := by
    have e : x ^ 2 - xc ^ 2 = (x - xc) * (x + xc) := by ring
    rw [e]
    calc (x - xc) * (x + xc) ≤ (2 * Z / P) * 3 :=
          mul_le_mul h3 (by linarith) (by linarith) (by have := B.hZ0; have := B.hP0; positivity)
      _ = 6 * Z / P := by ring
  have hb0 := B.bExp_nonneg; have hb1 := B.bExp_le
  have hmain : bExp a ν * (x ^ 2 - xc ^ 2) ≤ 3 * a * Z / (2 * P) :=
    calc bExp a ν * (x ^ 2 - xc ^ 2) ≤ (a / 4) * (6 * Z / P) :=
          mul_le_mul hb1 hd1 hd0 (by linarith [B.ha0])
      _ = 3 * a * Z / (2 * P) := by ring
  refine ⟨mul_nonneg hb0 hd0, hmain, hmain.trans ?_⟩
  rw [div_le_iff₀ (by linarith [B.hP0])]
  linarith [B.hτP]

lemma rG_bounds {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    0 ≤ rG ν P c₀ F η ∧ |rG ν P c₀ F η - uVec η| ≤ δ * uVec η ∧
      rG ν P c₀ F η ≤ 5 / 4 * uVec η ∧ rG ν P c₀ F η ≤ 5 / 4 := by
  have h : |rG ν P c₀ F η - uVec η| ≤ δ * uVec η := B.hw η hη
  have hu0 : 0 ≤ uVec η := Real.sqrt_nonneg _
  have hu1 := uVec_le_one η
  have hr0 : 0 ≤ rG ν P c₀ F η := div_nonneg (Real.sqrt_nonneg _) B.hP0.le
  have h2 : rG ν P c₀ F η ≤ 5 / 4 * uVec η := by
    have h3 := (abs_le.mp h).2
    have h4 : δ * uVec η ≤ 1 / 4 * uVec η := mul_le_mul_of_nonneg_right B.hδ hu0
    linarith
  exact ⟨hr0, h, h2, by linarith⟩

/-- The gauge root bounds `√(F/ν) ≤ (5/4)P` on `x(J)`. -/
lemma sr_le {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    |Real.sqrt (ν⁻¹ * F (xof P c₀ η))| ≤ 5 / 4 * P := by
  obtain ⟨-, -, -, h⟩ := B.rG_bounds hη
  unfold rG at h
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  rwa [div_le_iff₀ B.hP0] at h

lemma s_le : 9 * a * Z / (2 * P) + δ ≤ 1 / 2 := by
  have : 9 * a * Z / (2 * P) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith [B.hP0])]; linarith [B.hτP]
  linarith [B.hδ]

lemma wA_bounds {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    |wA a ν P c₀ Z F η - uVec η| ≤ (9 * a * Z / (2 * P) + δ) * uVec η ∧
      0 ≤ wA a ν P c₀ Z F η ∧ wA a ν P c₀ Z F η ≤ 2 := by
  obtain ⟨ht0, htT, ht1⟩ := B.tExp_bounds hη
  obtain ⟨hr0, hru, hr54, hr1⟩ := B.rG_bounds hη
  unfold wA
  set t := tExp a ν P c₀ Z η
  set r := rG ν P c₀ F η
  set u := uVec η
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hE1 : 1 ≤ Real.exp t := Real.one_le_exp ht0
  have hE2 : Real.exp t ≤ 1 + 2 * t := by linarith [exp_sub_one_le_two_mul ht0 (by linarith)]
  have hδ := B.hδ
  have key : |Real.exp t * r - u| ≤ Real.exp t * |r - u| + (Real.exp t - 1) * u := by
    have e : Real.exp t * r - u = Real.exp t * (r - u) + (Real.exp t - 1) * u := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos t), abs_of_nonneg (mul_nonneg (by linarith) hu0)]
  refine ⟨key.trans ?_, mul_nonneg (Real.exp_pos t).le hr0, ?_⟩
  · have h1 : Real.exp t * |r - u| ≤ (1 + 2 * t) * (δ * u) :=
      mul_le_mul hE2 hru (abs_nonneg _) (by linarith)
    have h2 : (Real.exp t - 1) * u ≤ 2 * t * u := mul_le_mul_of_nonneg_right (by linarith) hu0
    have h3 : t * δ * u ≤ t * (1 / 4) * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ ht0) hu0
    have h4 : t * u ≤ 3 * a * Z / (2 * P) * u := mul_le_mul_of_nonneg_right htT hu0
    have h5 : 0 ≤ a * Z / P * u := by
      have := B.ha0; have := B.hZ0; have := B.hP0; positivity
    have e : (9 * a * Z / (2 * P) + δ) * u - (δ * u + 5 / 2 * (3 * a * Z / (2 * P) * u)) =
        3 / 4 * (a * Z / P * u) := by ring
    have e2 : (1 + 2 * t) * (δ * u) + 2 * t * u = δ * u + 2 * (t * δ * u) + 2 * (t * u) := by ring
    nlinarith
  · calc Real.exp t * r ≤ (1 + 2 * (1 / 12)) * (5 / 4) :=
          mul_le_mul (by linarith) hr1 hr0 (by norm_num)
      _ ≤ 2 := by norm_num

lemma wB_bounds {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    |wB a ν P c₀ Z F η - uVec η| ≤ (9 * a * Z / (2 * P) + δ) * uVec η ∧
      0 ≤ wB a ν P c₀ Z F η ∧ wB a ν P c₀ Z F η ≤ 2 * uVec η := by
  obtain ⟨ht0, htT, ht1⟩ := B.tExp_bounds hη
  obtain ⟨hr0, hru, hr54, hr1⟩ := B.rG_bounds hη
  unfold wB
  set t := tExp a ν P c₀ Z η
  set r := rG ν P c₀ F η
  set u := uVec η
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hE1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hE2 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hE0 := Real.exp_pos (-t)
  have key : |Real.exp (-t) * r - u| ≤ Real.exp (-t) * |r - u| + (1 - Real.exp (-t)) * u := by
    have e : Real.exp (-t) * r - u = Real.exp (-t) * (r - u) - (1 - Real.exp (-t)) * u := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hE0, abs_of_nonneg (mul_nonneg (by linarith) hu0)]
  refine ⟨key.trans ?_, mul_nonneg hE0.le hr0, ?_⟩
  · have h1 : Real.exp (-t) * |r - u| ≤ δ * u :=
      (mul_le_of_le_one_left (abs_nonneg _) hE1).trans hru
    have h2 : (1 - Real.exp (-t)) * u ≤ t * u := mul_le_mul_of_nonneg_right (by linarith) hu0
    have h4 : t * u ≤ 3 * a * Z / (2 * P) * u := mul_le_mul_of_nonneg_right htT hu0
    have h5 : 0 ≤ a * Z / P * u := by
      have := B.ha0; have := B.hZ0; have := B.hP0; positivity
    have e : (9 * a * Z / (2 * P) + δ) * u - (δ * u + 3 * a * Z / (2 * P) * u) =
        3 * (a * Z / P * u) := by ring
    nlinarith
  · calc Real.exp (-t) * r ≤ 1 * (5 / 4 * u) := mul_le_mul hE1 hr54 hr0 zero_le_one
      _ ≤ 2 * u := by linarith

end BlockHyp

section Fuel

variable {a ν μ P c₀ Z δ M Qinf ch εE : ℝ} {z : ℂ} {E F : ℝ → ℝ}

/-- The factorization of the `fuel_block` constant. -/
lemma fuel_factor {c1 c2 W H Q1 V Q2 X X' : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (hXX : X ≤ X') (hX0 : 0 ≤ X) :
    c1 * (2 * (X * (W * H)) * c2 + Real.sqrt (Q1 * (W * H) ^ 2 + (V * H) ^ 2 * Q2)) ≤
      c1 * (2 * (X' * W) * c2 + Real.sqrt (Q1 * W ^ 2 + V ^ 2 * Q2)) * H := by
  have hs : Real.sqrt (Q1 * (W * H) ^ 2 + (V * H) ^ 2 * Q2) =
      Real.sqrt (Q1 * W ^ 2 + V ^ 2 * Q2) * H := by
    rw [show Q1 * (W * H) ^ 2 + (V * H) ^ 2 * Q2 = (Q1 * W ^ 2 + V ^ 2 * Q2) * H ^ 2 by ring,
      Real.sqrt_mul' _ (sq_nonneg H), Real.sqrt_sq hH]
  rw [hs]
  have h1 : X * (W * H) ≤ X' * W * H := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXX hW) hH
  have h2 : 2 * (X * (W * H)) * c2 ≤ 2 * (X' * W) * c2 * H := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)) hc2
    linarith
  calc c1 * (2 * (X * (W * H)) * c2 + Real.sqrt (Q1 * W ^ 2 + V ^ 2 * Q2) * H)
      ≤ c1 * (2 * (X' * W) * c2 * H + Real.sqrt (Q1 * W ^ 2 + V ^ 2 * Q2) * H) :=
        mul_le_mul_of_nonneg_left (by linarith) hc1
    _ = _ := by ring

/-- **The fuel comparison on `J`** with the block constant `fuelD`. -/
theorem block_fuel (B : BlockHyp a ν μ P c₀ Z δ M Qinf ch εE z E F)
    {u u₁ h : ℝ → ℂ} {Hc : ℂ} (hh : Continuous h) (hhs : ∀ t, t ∉ Icc (-Z) Z → h t = 0)
    (hu : ∀ x, 0 < x → HasDerivAt u (u₁ x) x)
    (hu₁ : ∀ x, 0 < x → HasDerivAt u₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * u₁ x +
      (z - μ + E x) * u x - gaugeSrc a ν P c₀ F h x)) x)
    (hu2 : IntegrableOn (fun x => ouW a x * ‖u x‖ ^ 2) (Ioi (xof P c₀ (-Z))))
    (hu12 : IntegrableOn (fun x => ouW a x * ‖u₁ x‖ ^ 2) (Ioi (xof P c₀ (-Z))))
    (hxu2 : IntegrableOn (fun x => ouW a x * ‖(x : ℂ) * u x‖ ^ 2) (Ioi (xof P c₀ (-Z))))
    (hrob : ‖u₁ (xof P c₀ (-Z)) - Hc * u (xof P c₀ (-Z))‖ ≤
      2 * Real.exp a * εE * ‖u (xof P c₀ (-Z))‖)
    (hHc : 2 * Real.exp a * εE + a * xof P c₀ (-Z) / (2 * ν) ≤ Hc.re)
    (hHcn : ‖Hc‖ ≤ M + 2 * a) :
    ∀ η ∈ Icc (-Z) Z, ‖fW a ν P c₀ (Kn a ν P c₀ Z) u η -
      idealSol (fun t => (wB a ν P c₀ Z F t : ℂ) * h t) (-Z) Z η‖ ≤
      fuelD a P c₀ Z δ M Qinf ch εE * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) := by
  intro η hη
  have hσ : fσ a ν P c₀ (Kn a ν P c₀ Z) (gaugeSrc a ν P c₀ F h) =
      fun t => (wB a ν P c₀ Z F t : ℂ) * h t :=
    funext fun t => fσ_gauge B.hν0 B.hP0 t
  have hσc : Continuous fun t => (wB a ν P c₀ Z F t : ℂ) * h t :=
    (Complex.continuous_ofReal.comp (continuous_wB B.hFc)).mul hh
  have hσs : ∀ t, t ∉ Icc (-Z) Z → (wB a ν P c₀ Z F t : ℂ) * h t = 0 :=
    fun t ht => by rw [hhs t ht, mul_zero]
  have hσb : ∀ t ∈ Icc (-Z) Z, ‖(wB a ν P c₀ Z F t : ℂ) * h t‖ ≤ 2 * uVec t * ‖h t‖ := by
    intro t ht
    obtain ⟨-, h0, h2⟩ := B.wB_bounds ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hκ : (0 : ℝ) ≤ 2 * Real.exp a * εE := by have := B.hεE; positivity
  have hfb := fuel_block (a := a) (ν := ν) (μ := μ) (P := P) (c₀ := c₀) (z := z) (E := E)
    (K := Kn a ν P c₀ Z) (Z := Z) (δ := δ) (κ₀ := 2 * Real.exp a * εE) (Qinf := Qinf) (ch := ch)
    (Hc := Hc) (u := u) (u₁ := u₁) (g := gaugeSrc a ν P c₀ F h) (h := h)
    (by linarith [B.ha]) B.hν1 B.hν2.le B.hμ0 B.hμ1 B.hzre
    (B.hz.trans (by nlinarith [B.haM, B.ha0, B.hM])) B.hP (Kn_pos B.hν0 B.hP0) B.hZ
    (by linarith [B.hc₀]) B.hZP B.hEc B.hE0 B.hQinf B.hEb B.hδ0 (by linarith [B.hδ])
    B.hq B.hch B.hmass hu hu₁ hu2 hu12 hxu2 hrob hκ hHc
    (by rw [hσ]; exact hσc) (by rw [hσ]; exact hσs) (by rw [hσ]; exact hσb) hh η hη
  rw [hσ] at hfb
  refine hfb.trans ?_
  unfold fuelD
  have hP := B.hP0
  have hX : ‖Hc‖ / P + a / P + 2 * Real.exp (-(Z / 2)) + 2 * Real.exp a * εE / P ≤
      (M + 2 * a) / P + a / P + 2 * Real.exp (-(Z / 2)) + 2 * Real.exp a * εE / P := by
    have := div_le_div_of_nonneg_right hHcn hP.le
    linarith
  have hX0 : 0 ≤ ‖Hc‖ / P + a / P + 2 * Real.exp (-(Z / 2)) + 2 * Real.exp a * εE / P := by
    have := B.ha0
    positivity
  exact fuel_factor (by positivity) (by positivity)
    (mul_nonneg (by linarith [B.hZ]) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _) hX hX0

end Fuel

section Main

variable {a ν μ P c₀ Z δ M Qinf ch εE : ℝ} {z : ℂ} {E F : ℝ → ℝ}

set_option maxHeartbeats 2000000 in
/-- **The main term**: `|ν⟨√rU⁻¹f, u⟩ - ⟨f, S₀h⟩| ≤ (2√(2Z)D + 9sC_ρ)‖f‖‖h‖`. -/
theorem block_main (B : BlockHyp a ν μ P c₀ Z δ M Qinf ch εE z E F) {ur : ℝ → ℂ}
    (hurc : ContinuousOn ur (Ici 0)) {f h : ℝ → ℂ} (hf : Continuous f)
    (hfs : ∀ t, t ∉ Icc (-Z) Z → f t = 0) (hh : Continuous h)
    (hhs : ∀ t, t ∉ Icc (-Z) Z → h t = 0)
    (hfuel : ∀ η ∈ Icc (-Z) Z, ‖fW a ν P c₀ (Kn a ν P c₀ Z) ur η -
      idealSol (fun t => (wB a ν P c₀ Z F t : ℂ) * h t) (-Z) Z η‖ ≤
      fuelD a P c₀ Z δ M Qinf ch εE * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2)) :
    ‖(ν : ℂ) * (∫ x in Ioi 0, (ouW a x : ℂ) * (conj (gaugeSrc a ν P c₀ F f x) * ur x)) -
        ∫ η in (-Z)..Z, conj (f η) * ∫ t in (-Z)..Z, S0C (η, t) * h t‖ ≤
      (2 * Real.sqrt (2 * Z) * fuelD a P c₀ Z δ M Qinf ch εE +
          9 * (9 * a * Z / (2 * P) + δ) * Crho) *
        Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) := by
  have hZ0 := B.hZ0
  have hZZ : -Z ≤ Z := by linarith
  rw [main_cov B.hν0 B.hP0 hZ0 B.xc_pos hfs ur]
  -- the clamped fuel solution
  set cl : ℝ → ℝ := fun η => max (-Z) (min η Z) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclm : ∀ η, cl η ∈ Icc (-Z) Z := fun η =>
    ⟨le_max_left _ _, max_le hZZ (min_le_right _ _)⟩
  have hcle : ∀ η ∈ Icc (-Z) Z, cl η = η := fun η hη => by
    simp only [hcl]; rw [min_eq_left hη.2, max_eq_right hη.1]
  set w : ℝ → ℂ := fun η => fW a ν P c₀ (Kn a ν P c₀ Z) ur (cl η) with hwd
  have hwc : Continuous w := by
    have h1 : Continuous fun η => xof P c₀ (cl η) := continuous_xof.comp hclc
    have h2 : Continuous fun η => ur (xof P c₀ (cl η)) :=
      hurc.comp_continuous h1 fun η => by
        have := (B.xof_window (hclm η)).1
        exact mem_Ici.mpr (by linarith [B.xc_pos])
    have h3 : Continuous fun η => natW a ν (xof P c₀ (cl η)) := continuous_natW'.comp h1
    have h4 : Continuous fun η => ((Kn a ν P c₀ Z * natW a ν (xof P c₀ (cl η)) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_const.mul h3)
    exact h4.mul h2
  have hI : ∫ η in (-Z)..Z, (wA a ν P c₀ Z F η : ℂ) * (conj (f η) *
      fW a ν P c₀ (Kn a ν P c₀ Z) ur η) =
      ∫ η in (-Z)..Z, (wA a ν P c₀ Z F η : ℂ) * (conj (f η) * w η) := by
    refine intervalIntegral.integral_congr fun η hη => ?_
    rw [uIcc_of_le hZZ] at hη
    simp only [hwd, hcle η hη]
  rw [hI]
  set s := 9 * a * Z / (2 * P) + δ with hs
  have hs0 : 0 ≤ s := by have := B.ha0; have := B.hP0; have := B.hδ0; positivity
  have hσc : Continuous fun t => (wB a ν P c₀ Z F t : ℂ) * h t :=
    (Complex.continuous_ofReal.comp (continuous_wB B.hFc)).mul hh
  have hσs : ∀ t, t ∉ Icc (-Z) Z → (wB a ν P c₀ Z F t : ℂ) * h t = 0 :=
    fun t ht => by rw [hhs t ht, mul_zero]
  have hW₀rep : ∀ η ∈ Icc (-Z) Z, idealSol (fun t => (wB a ν P c₀ Z F t : ℂ) * h t) (-Z) Z η =
      ∫ t in (-Z)..Z, (R0 η t : ℂ) * ((wB a ν P c₀ Z F t : ℂ) * h t) := by
    intro η _
    rw [idealSol_eq_integral hσs hZZ hσc η]
    exact integral_eq_interval_of_supp hZZ fun t ht => by rw [hσs t ht, mul_zero]
  have hD : ∀ t ∈ Icc (-Z) Z, ‖w t - idealSol (fun t => (wB a ν P c₀ Z F t : ℂ) * h t) (-Z) Z t‖ ≤
      fuelD a P c₀ Z δ M Qinf ch εE * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) := by
    intro t ht
    simp only [hwd, hcle t ht]
    exact hfuel t ht
  have := main_term_bound (Z := Z) (D := fuelD a P c₀ Z δ M Qinf ch εE *
      Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2)) (s := s) (f := f) (h := h) (w := w)
    (W₀ := idealSol (fun t => (wB a ν P c₀ Z F t : ℂ) * h t) (-Z) Z)
    (A := wA a ν P c₀ Z F) (B := wB a ν P c₀ Z F) hZ0 hf hh hwc (continuous_idealSol hσc)
    (continuous_wA B.hFc) (continuous_wB B.hFc) hs0 (by linarith [B.s_le])
    (fun t ht => (B.wA_bounds ht).1) (fun t ht => (B.wB_bounds ht).1)
    (fun t ht => ⟨(B.wA_bounds ht).2.1, (B.wA_bounds ht).2.2⟩) hD hW₀rep
  refine this.trans (le_of_eq ?_)
  ring

end Main

end ThermoBlowup
