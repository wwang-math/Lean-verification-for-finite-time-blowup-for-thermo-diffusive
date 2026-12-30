/-
Copyright (c) 2026. All rights reserved.

# The block estimate: the rank-one term

The rank-one part of the zone identity is `ĉ(x_c)·W(-Z)·A_f + ν m_c φ̄_c d_u` (`rank_algebra`,
`IY_cov`, `rank_W`), where `W(-Z)` is the fuel solution at the cold end, `A_f = ∫_J r(ĝ/ĝ_c) f̄`
pairs `f` with the recessive thermal solution `ĝ = e^{ax²/4}g₋`, and `d_u` is the cold Robin
defect. Telescoping against `c_out⟨v, h⟩⟨f, u⟩` (`rank_bound`) uses `|ĉ(x_c) - c_out| ≤
200M²(Z + |c₀|)/P` (`chatC_close`), `|ĉ| ≤ 1` (`chatC_le_one`), `|ĝ/ĝ_c - 1| ≤ 4(M+a)Z/P`
(`gY_ratio`) and the fuel comparison at `η = -Z` (`fW_ends`); the defect term is `kappa_bound`.
-/
import ThermoBlowup.RedBlockWeights

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup

/-- **The rank-one algebra.** -/
lemma rank_algebra {ν' m φc φdc uc udc ρ₁ Hν Vν V₁ U Yc Y₁c IY du axc : ℂ}
    (hφd : φdc = ρ₁ * φc) (hud : udc = Hν * uc + du) (hρ : ρ₁ = V₁ + axc)
    (hH : ν' * Hν = ν' * Vν + axc) (hY₁ : Y₁c = Yc * (U + axc))
    (hIY : IY = m * (Yc * φdc - φc * Y₁c)) (hY : Yc ≠ 0) (hVU : V₁ - U ≠ 0) :
    ν' * (m * (φc * udc - uc * φdc)) - (1 - ν') * axc * m * φc * uc =
      ν' * uc * ((Vν - V₁) / (V₁ - U)) * (IY / Yc) + ν' * (m * φc * du) := by
  subst hφd hud hY₁ hIY hρ
  have e : m * (Yc * ((V₁ + axc) * φc) - φc * (Yc * (U + axc))) / Yc = m * φc * (V₁ - U) := by
    field_simp; ring
  rw [e]
  have e2 : (Vν - V₁) / (V₁ - U) * (m * φc * (V₁ - U)) = (Vν - V₁) * (m * φc) := by
    field_simp
  rw [mul_assoc (ν' * uc), e2]
  linear_combination (m * φc * uc) * hH

/-- The three-term telescoping. -/
lemma telescope3 (ĉ c W V A U : ℂ) :
    ‖ĉ * W * A - c * (V * U)‖ ≤
      ‖ĉ - c‖ * ‖W‖ * ‖A‖ + ‖c‖ * ‖W - V‖ * ‖A‖ + ‖c‖ * ‖V‖ * ‖A - U‖ := by
  have e : ĉ * W * A - c * (V * U) = (ĉ - c) * W * A + c * (W - V) * A + c * V * (A - U) := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
    simp only [norm_mul, le_refl]

/-- The recessive thermal solution in the gauge `ĝ = e^{ax²/4}g₋`. -/
noncomputable def gY (a : ℝ) (gm : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) * gm x

section GY

variable {a : ℝ}

lemma hasDerivAt_gY {gm gm1 : ℝ → ℂ} (hm : ∀ x, HasDerivAt gm (gm1 x) x) (x : ℝ) :
    HasDerivAt (gY a gm) (((Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) *
      (gm1 x + ((a * x / 2 : ℝ) : ℂ) * gm x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => a * t ^ 2 / 4) (a * x / 2) x := by
    have := ((hasDerivAt_pow 2 x).const_mul a).div_const 4
    convert this using 1
    field_simp
    ring
  have h2 := (h1.exp.ofReal_comp).mul (hm x)
  unfold gY
  convert h2 using 1
  push_cast
  ring

lemma continuous_gY {gm gm1 : ℝ → ℂ} (hm : ∀ x, HasDerivAt gm (gm1 x) x) :
    Continuous (gY a gm) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_gY hm x).continuousAt

lemma gY_ne {gm : ℝ → ℂ} (hgnz : ∀ x, gm x ≠ 0) (x : ℝ) : gY a gm x ≠ 0 := by
  unfold gY
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (hgnz x)

end GY

section Integrals

variable {Z : ℝ}

lemma integral_uVec_norm_le (hZ : 0 ≤ Z) {f : ℝ → ℂ} (hf : Continuous f) :
    ∫ t in (-Z)..Z, uVec t * ‖f t‖ ≤ Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) := by
  have hZZ : -Z ≤ Z := by linarith
  refine (integral_mul_le_sqrt hZZ continuous_uVec.continuousOn (continuous_norm.comp hf).continuousOn
    (fun t _ => Real.sqrt_nonneg _) (fun t _ => norm_nonneg _)).trans ?_
  have h1 : ∫ t in (-Z)..Z, uVec t ^ 2 ≤ 1 := by
    rw [intervalIntegral.integral_of_le hZZ, ← uVec_normalized.2]
    exact setIntegral_le_integral uVec_normalized.1 (Eventually.of_forall fun t => sq_nonneg _)
  calc Real.sqrt (∫ t in (-Z)..Z, uVec t ^ 2) * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2)
      ≤ 1 * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) :=
        mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt h1).trans_eq Real.sqrt_one)
          (Real.sqrt_nonneg _)
    _ = _ := one_mul _

lemma vVec_nonneg (t : ℝ) : 0 ≤ vVec t := by
  unfold vVec; exact mul_nonneg (innerTheta_pos t).le (Real.sqrt_nonneg _)

lemma integral_vVec_norm_le (hZ : 0 ≤ Z) {f : ℝ → ℂ} (hf : Continuous f) :
    ∫ t in (-Z)..Z, vVec t * ‖f t‖ ≤ Real.sqrt Cvv * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) := by
  have hZZ : -Z ≤ Z := by linarith
  refine (integral_mul_le_sqrt hZZ continuous_vVec.continuousOn (continuous_norm.comp hf).continuousOn
    (fun t _ => vVec_nonneg t) (fun t _ => norm_nonneg _)).trans ?_
  have h1 : ∫ t in (-Z)..Z, vVec t ^ 2 ≤ Cvv := by
    rw [intervalIntegral.integral_of_le hZZ]
    exact setIntegral_le_integral integrable_vVec_sq (Eventually.of_forall fun t => sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _)

end Integrals

namespace BlockHyp

variable {a ν μ P c₀ Z δ M Qinf ch εE : ℝ} {z : ℂ} {E F : ℝ → ℝ}
  (B : BlockHyp a ν μ P c₀ Z δ M Qinf ch εE z E F)
include B

lemma xZ_sub_xc : xof P c₀ Z - xof P c₀ (-Z) = 2 * Z / P := by
  rw [B.xof_sub]; ring_nf

lemma ML_small : 4 * (M + a) * Z / P ≤ 1 / 2 := by
  rw [div_le_iff₀ B.hP0]; linarith [B.hLP]

/-- **The recessive ratio** `|ĝ(x)/ĝ(x_c) - 1| ≤ 4(M+a)Z/P` on `x(J)`. -/
lemma gY_ratio {gm gm1 : ℝ → ℂ} (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hgnz : ∀ x, gm x ≠ 0)
    (hgU : ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ M) {η : ℝ}
    (hη : η ∈ Icc (-Z) Z) :
    ‖gY a gm (xof P c₀ η) / gY a gm (xof P c₀ (-Z)) - 1‖ ≤ 4 * (M + a) * Z / P := by
  have hxc := B.xc_ge; have hxZ := B.xZ_le
  have hML : 0 ≤ M + a := by linarith [B.hM, B.ha]
  obtain ⟨h1, h2, h3⟩ := B.xof_window hη
  have hr := ratio_near_one (g := gY a gm) (g1 := fun t => ((Real.exp (a * t ^ 2 / 4) : ℝ) : ℂ) *
      (gm1 t + ((a * t / 2 : ℝ) : ℂ) * gm t)) (x₀ := xof P c₀ (-Z)) (x₁ := xof P c₀ Z)
    (L := M + a) hML (fun t _ => hasDerivAt_gY hm t) (fun t _ => gY_ne hgnz t) ?_ ?_ ⟨h1, h2⟩
  · calc _ ≤ 2 * (M + a) * (xof P c₀ η - xof P c₀ (-Z)) := hr
      _ ≤ 2 * (M + a) * (2 * Z / P) := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = 4 * (M + a) * Z / P := by ring
  · intro t ht
    have ht0 : 1 / 2 ≤ t := by linarith [ht.1]
    have hgt : gm t ≠ 0 := hgnz t
    have e : ((Real.exp (a * t ^ 2 / 4) : ℝ) : ℂ) * (gm1 t + ((a * t / 2 : ℝ) : ℂ) * gm t) /
        gY a gm t = (gm1 t / gm t + ((a * t : ℝ) : ℂ)) - ((a * t / 2 : ℝ) : ℂ) := by
      unfold gY
      have he : ((Real.exp (a * t ^ 2 / 4) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      field_simp
      push_cast
      ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h4 := hgU t ht0
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := B.ha0; positivity)]
    have : a * t / 2 ≤ a := by
      have := B.ha0
      have ht2 : t ≤ 2 := by linarith [ht.2]
      nlinarith
    linarith
  · rw [B.xZ_sub_xc]
    have := B.hLP
    rw [show (M + a) * (2 * Z / P) = 2 * (M + a) * Z / P by ring, div_le_iff₀ B.hP0]
    nlinarith [B.hZ]

/-- **The recessive pairing in the inner variable**. -/
theorem IY_cov {f : ℝ → ℂ} (hf : Continuous f) (hfs : ∀ t, t ∉ Icc (-Z) Z → f t = 0)
    (gm : ℝ → ℂ) :
    ∫ x in Ioi (xof P c₀ (-Z)), (ouW a x : ℂ) * ((Real.exp (a * x ^ 2 / 2) : ℂ) * gm x *
        conj (gaugeSrc a ν P c₀ F f x)) =
      (Real.sqrt P : ℂ) *
        ∫ η in (-Z)..Z, (rG ν P c₀ F η : ℂ) * (gY a gm (xof P c₀ η) * conj (f η)) := by
  have hP := B.hP0
  have hfv : ∀ t, t ∉ Ioo (-Z) Z → f t = 0 := fun t ht => vanish_closed hf hfs ht
  set G : ℝ → ℂ := fun x => (ouW a x : ℂ) * ((Real.exp (a * x ^ 2 / 2) : ℂ) * gm x *
    conj (gaugeSrc a ν P c₀ F f x)) with hG
  have hG0 : ∀ x, x ≤ xof P c₀ (-Z) → G x = 0 := by
    intro x hx
    have hs : gaugeSrc a ν P c₀ F f x = 0 := by
      unfold gaugeSrc
      rw [hfv _ ?_, mul_zero, mul_zero]
      intro hm
      have : c₀ + P * (x - 1) ≤ -Z := by
        unfold xof at hx
        have : x - 1 ≤ (-Z - c₀) / P := by linarith
        rw [le_div_iff₀ hP] at this; linarith
      linarith [hm.1]
    simp only [hG, hs, map_zero, mul_zero]
  have hvan : ∀ x, x ∉ Icc (xof P c₀ (-Z)) (xof P c₀ Z) → G x = 0 := by
    intro x hx; simp only [hG]; rw [gaugeSrc_vanish hP hfs hx]; simp
  have h1 : ∫ x in Ioi (xof P c₀ (-Z)), G x = ∫ x, G x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hG0 x (not_lt.mp hx)
  have h2 : ∫ x in Ioi 0, G x = ∫ x, G x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      hG0 x (by linarith [not_lt.mp (show ¬ (0 < x) from hx), B.xc_pos])
  rw [h1, ← h2, setIntegral_Ioi_xof hP B.hZ0 B.xc_pos hvan, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun η _ => ?_
  simp only [hG]
  rw [gaugeSrc_xof hP]
  set x := xof P c₀ η
  set sx := Real.sqrt (ν⁻¹ * F x)
  have hm1 : ouW a x * Real.exp (a * x ^ 2 / 2) = 1 := by
    unfold ouW
    rw [← Real.exp_add, show -(a * x ^ 2 / 2) + a * x ^ 2 / 2 = 0 by ring, Real.exp_zero]
  unfold gY rG
  rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  calc ((1 / P : ℝ) : ℂ) * ((ouW a x : ℂ) * ((Real.exp (a * x ^ 2 / 2) : ℂ) * gm x *
        ((sx : ℂ) * (((Real.sqrt P * Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) * conj (f η)))))
      = ((1 / P * (ouW a x * Real.exp (a * x ^ 2 / 2)) * sx *
          (Real.sqrt P * Real.exp (a * x ^ 2 / 4)) : ℝ) : ℂ) * (gm x * conj (f η)) := by
        push_cast; ring
    _ = ((1 / P * 1 * sx * (Real.sqrt P * Real.exp (a * x ^ 2 / 4)) : ℝ) : ℂ) *
          (gm x * conj (f η)) := by rw [hm1]
    _ = _ := by push_cast; ring

/-- The fuel solution at the cold end: `W(-Z) = ν√P e^{-ax_c²/4}u(x_c)`. -/
lemma fW_left (u : ℝ → ℂ) :
    fW a ν P c₀ (Kn a ν P c₀ Z) u (-Z) =
      ((ν * Real.sqrt P * Real.exp (-(a * xof P c₀ (-Z) ^ 2) / 4) : ℝ) : ℂ) * u (xof P c₀ (-Z)) := by
  have ht : tExp a ν P c₀ Z (-Z) = 0 := by unfold tExp; ring
  unfold fW
  rw [Kn_natW B.hν0, ht, neg_zero, Real.exp_zero, mul_one]

/-- The fuel solution in terms of `W`: `e^{-ax²/4}|u(x)| ≤ (13/6)|W(η)|/√P` on `x(J)`. -/
lemma u_by_fW (u : ℝ → ℂ) {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    Real.exp (-(a * xof P c₀ η ^ 2) / 4) * ‖u (xof P c₀ η)‖ ≤
      7 / 3 * ‖fW a ν P c₀ (Kn a ν P c₀ Z) u η‖ / Real.sqrt P := by
  have hP := B.hP0
  have hsP := Real.sqrt_pos.mpr hP
  obtain ⟨ht0, -, ht1⟩ := B.tExp_bounds hη
  have hW : ‖fW a ν P c₀ (Kn a ν P c₀ Z) u η‖ = ν * Real.sqrt P *
      Real.exp (-(a * xof P c₀ η ^ 2) / 4) * Real.exp (-tExp a ν P c₀ Z η) *
        ‖u (xof P c₀ η)‖ := by
    unfold fW
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Kn_natW B.hν0,
      abs_of_nonneg (by have := B.hν0; positivity)]
  rw [hW]
  set t := tExp a ν P c₀ Z η
  set e4 := Real.exp (-(a * xof P c₀ η ^ 2) / 4)
  set nu := ‖u (xof P c₀ η)‖
  have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hEt : Real.exp t ≤ 7 / 6 := by
    have := exp_sub_one_le_two_mul ht0 (by linarith); linarith
  have hν := B.hν0
  have hν1 := B.hν1
  rw [le_div_iff₀ hsP]
  have key : e4 * nu * Real.sqrt P = (ν * Real.sqrt P * e4 * Real.exp (-t) * nu) *
      (Real.exp t / ν) := by
    rw [show (ν * Real.sqrt P * e4 * Real.exp (-t) * nu) * (Real.exp t / ν) =
      Real.sqrt P * e4 * nu * (Real.exp (-t) * Real.exp t) * (ν / ν) by ring, he,
      div_self hν.ne']
    ring
  rw [key]
  have h0 : 0 ≤ ν * Real.sqrt P * e4 * Real.exp (-t) * nu := by positivity
  have h1 : Real.exp t / ν ≤ 7 / 3 := by
    rw [div_le_iff₀ hν]; nlinarith
  calc (ν * Real.sqrt P * e4 * Real.exp (-t) * nu) * (Real.exp t / ν)
      ≤ (ν * Real.sqrt P * e4 * Real.exp (-t) * nu) * (7 / 3) :=
        mul_le_mul_of_nonneg_left h1 h0
    _ = _ := by ring

end BlockHyp

/-- `ν u_c I_Y / Y_c = W(-Z)·(I/ĝ_c)` when `I_Y = √P I`. -/
lemma rank_W {ν P a xc : ℝ} {uc gmc IY AfI : ℂ} (hgm : gmc ≠ 0)
    (hIY : IY = (Real.sqrt P : ℂ) * AfI) :
    (ν : ℂ) * uc * (IY / ((Real.exp (a * xc ^ 2 / 2) : ℂ) * gmc)) =
      ((ν * Real.sqrt P * Real.exp (-(a * xc ^ 2) / 4) : ℝ) : ℂ) * uc *
        (AfI / (((Real.exp (a * xc ^ 2 / 4) : ℝ) : ℂ) * gmc)) := by
  subst hIY
  have e1 : Real.exp (a * xc ^ 2 / 2) = Real.exp (a * xc ^ 2 / 4) * Real.exp (a * xc ^ 2 / 4) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-(a * xc ^ 2) / 4) = (Real.exp (a * xc ^ 2 / 4))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  have hE : (Real.exp (a * xc ^ 2 / 4) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [e1, e2]
  push_cast
  field_simp

section Outer

variable {a ν μ M : ℝ} {z : ℂ}

/-- The denominator of `ĉ` on `[1/2, 1]`: `|V₁ - U| ≥ a/4`. -/
lemma chatC_den (ha : 0 ≤ a) (haM : 8 * M ≤ a) {gm gm1 : ℝ → ℂ}
    (hgU : ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ M) {x : ℝ}
    (hx : x ∈ Icc (1 / 2 : ℝ) 1) (hV1 : ‖evenV 1 a (z - a) x‖ ≤ M) :
    a / 4 ≤ ‖evenV 1 a (z - a) x - gm1 x / gm x‖ := by
  have h1 := hgU x hx.1
  have e : ((a * x : ℝ) : ℂ) = (evenV 1 a (z - a) x - gm1 x / gm x) +
      (gm1 x / gm x + ((a * x : ℝ) : ℂ)) - evenV 1 a (z - a) x := by ring
  have h2 : ‖((a * x : ℝ) : ℂ)‖ ≤ ‖evenV 1 a (z - a) x - gm1 x / gm x‖ + M + M := by
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    exact add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl h1)) hV1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha (by linarith [hx.1]))] at h2
  have : a / 2 ≤ a * x := by nlinarith [hx.1]
  linarith

/-- `|ĉ| ≤ 1` on `[1/2, 1]`. -/
lemma chatC_le_one (ha : 0 < a) (haM : 8 * M ≤ a) {gm gm1 : ℝ → ℂ}
    (hgU : ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ M) {x : ℝ}
    (hx : x ∈ Icc (1 / 2 : ℝ) 1) (hVν : ‖evenV ν a (z - a - μ) x‖ ≤ M)
    (hV1 : ‖evenV 1 a (z - a) x‖ ≤ M) :
    ‖chatC a ν μ z gm gm1 x‖ ≤ 1 := by
  have hd := chatC_den ha.le haM hgU hx hV1
  unfold chatC
  rw [norm_div, div_le_one (by linarith)]
  calc ‖evenV ν a (z - a - μ) x - evenV 1 a (z - a) x‖ ≤ M + M := (norm_sub_le _ _).trans
        (add_le_add hVν hV1)
    _ ≤ a / 4 := by linarith
    _ ≤ _ := hd

end Outer

namespace BlockHyp

variable {a ν μ P c₀ Z δ M Qinf ch εE : ℝ} {z : ℂ} {E F : ℝ → ℝ}
  (B : BlockHyp a ν μ P c₀ Z δ M Qinf ch εE z E F)
include B

/-- **`ĉ(x_c)` is close to `c_out`**. -/
lemma chatC_close
    (hVf : ∀ x ∈ Icc (1 / 2 : ℝ) 1, serSol ν a 0 (z - a - μ) x ≠ 0 ∧ serSol 1 a 0 (z - a) x ≠ 0 ∧
      ‖evenV ν a (z - a - μ) x‖ ≤ M ∧ ‖evenV 1 a (z - a) x‖ ≤ M)
    {gm gm1 gm2 : ℝ → ℂ} (hm : ∀ x, HasDerivAt gm (gm1 x) x)
    (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hgode : ∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x = (z - a) * gm x)
    (hgnz : ∀ x, gm x ≠ 0) (hgU : ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ M)
    (hrec : recU1 a (z - a) = gm1 1 / gm 1) :
    ‖chatC a ν μ z gm gm1 (xof P c₀ (-Z)) - cOut a ν μ z‖ ≤ 200 * M ^ 2 * (Z + |c₀|) / P := by
  rw [cOut_eq_chatC hrec]
  have hx : xof P c₀ (-Z) ∈ Icc (1 / 2 : ℝ) 1 := ⟨B.xc_ge, B.xc_le⟩
  have h := chatC_lipschitz (a := a) (ν := ν) (μ := μ) (M := M) B.hν0 B.hν2.le
    (by linarith [B.ha]) B.hM B.haM B.hμ0 B.hμ1 B.hz hVf hm hm1 hgode hgnz
    (fun x hx => hgU x hx.1) hx
  refine h.trans ?_
  have h1 := B.one_sub_xc
  have hM2 : 0 ≤ 100 * M ^ 2 := by positivity
  have hν := B.hν0
  have h2 : 100 * M ^ 2 / ν ≤ 200 * M ^ 2 := by
    rw [div_le_iff₀ hν]; nlinarith [B.hν1]
  have h3 : 0 ≤ 1 - xof P c₀ (-Z) := by linarith [B.xc_le]
  calc 100 * M ^ 2 / ν * (1 - xof P c₀ (-Z)) ≤ 200 * M ^ 2 * ((Z + |c₀|) / P) :=
        mul_le_mul h2 h1 h3 (by positivity)
    _ = _ := by ring

/-- **The `A_f` bounds**. -/
theorem Af_bounds {gm gm1 : ℝ → ℂ} (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hgnz : ∀ x, gm x ≠ 0)
    (hgU : ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ M) {f : ℝ → ℂ}
    (hf : Continuous f) :
    ‖(∫ η in (-Z)..Z, (rG ν P c₀ F η : ℂ) * (gY a gm (xof P c₀ η) * conj (f η))) /
        gY a gm (xof P c₀ (-Z))‖ ≤ 2 * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) ∧
      ‖(∫ η in (-Z)..Z, (rG ν P c₀ F η : ℂ) * (gY a gm (xof P c₀ η) * conj (f η))) /
          gY a gm (xof P c₀ (-Z)) - ∫ t in (-Z)..Z, conj (f t) * (uVec t : ℂ)‖ ≤
        (6 * (M + a) * Z / P + δ) * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) := by
  have hZ0 := B.hZ0
  have hZZ : -Z ≤ Z := by linarith
  set gc := gY a gm (xof P c₀ (-Z))
  set k : ℝ → ℂ := fun η => (rG ν P c₀ F η : ℂ) * (gY a gm (xof P c₀ η) / gc) with hk
  have hkc : Continuous k := (Complex.continuous_ofReal.comp (continuous_rG B.hFc)).mul
    (((continuous_gY hm).comp continuous_xof).div_const _)
  have hAf : (∫ η in (-Z)..Z, (rG ν P c₀ F η : ℂ) * (gY a gm (xof P c₀ η) * conj (f η))) / gc =
      ∫ η in (-Z)..Z, k η * conj (f η) := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun η _ => ?_
    simp only [hk]
    ring
  have hcf : Continuous fun t => conj (f t) := Complex.continuous_conj.comp hf
  have hnf : ∀ t, ‖conj (f t)‖ = ‖f t‖ := fun t => Complex.norm_conj _
  have hML := B.ML_small
  have hpt : ∀ η ∈ Icc (-Z) Z, ‖k η‖ ≤ 2 * uVec η ∧
      ‖k η - (uVec η : ℂ)‖ ≤ (6 * (M + a) * Z / P + δ) * uVec η := by
    intro η hη
    obtain ⟨hr0, hru, hr54, -⟩ := B.rG_bounds hη
    have hρ := B.gY_ratio hm hgnz hgU hη
    have hu0 : 0 ≤ uVec η := Real.sqrt_nonneg _
    set ρ := gY a gm (xof P c₀ η) / gc
    have hρn : ‖ρ‖ ≤ 3 / 2 := by
      have := norm_sub_norm_le ρ 1
      rw [norm_one] at this
      linarith
    constructor
    · simp only [hk]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
      calc rG ν P c₀ F η * ‖ρ‖ ≤ (5 / 4 * uVec η) * (3 / 2) :=
            mul_le_mul hr54 hρn (norm_nonneg _) (by positivity)
        _ ≤ 2 * uVec η := by linarith
    · have e : k η - (uVec η : ℂ) = (rG ν P c₀ F η : ℂ) * (ρ - 1) +
          ((rG ν P c₀ F η - uVec η : ℝ) : ℂ) := by simp only [hk]; push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hr0]
      have h1 : rG ν P c₀ F η * ‖ρ - 1‖ ≤ (5 / 4 * uVec η) * (4 * (M + a) * Z / P) :=
        mul_le_mul hr54 hρ (norm_nonneg _) (by positivity)
      have h2 : 0 ≤ (M + a) * Z / P * uVec η := by
        have := B.hP0; have := B.hZ0; have : 0 ≤ M + a := by linarith [B.hM, B.ha]
        positivity
      have e2 : (6 * (M + a) * Z / P + δ) * uVec η - ((5 / 4 * uVec η) * (4 * (M + a) * Z / P) +
          δ * uVec η) = (M + a) * Z / P * uVec η := by ring
      linarith
  constructor
  · rw [hAf]
    calc ‖∫ η in (-Z)..Z, k η * conj (f η)‖ ≤ ∫ η in (-Z)..Z, (2 * uVec η) * ‖conj (f η)‖ :=
          norm_integral_le_of_le hZZ (fun η hη => (hpt η hη).1) (hkc.mul hcf).continuousOn
            ((continuous_const.mul continuous_uVec).mul (continuous_norm.comp hcf)).continuousOn
      _ = 2 * ∫ η in (-Z)..Z, uVec η * ‖f η‖ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun η _ => ?_
          simp only [hnf]; ring
      _ ≤ 2 * Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (integral_uVec_norm_le hZ0 hf) (by norm_num)
  · have hI1 : IntervalIntegrable (fun η => k η * conj (f η)) volume (-Z) Z :=
      (hkc.mul hcf).intervalIntegrable _ _
    have hI2 : IntervalIntegrable (fun t => conj (f t) * (uVec t : ℂ)) volume (-Z) Z :=
      (hcf.mul (Complex.continuous_ofReal.comp continuous_uVec)).intervalIntegrable _ _
    rw [hAf, ← intervalIntegral.integral_sub hI1 hI2]
    have e : ∀ η, k η * conj (f η) - conj (f η) * (uVec η : ℂ) =
        (k η - (uVec η : ℂ)) * conj (f η) := fun η => by ring
    simp only [e]
    calc ‖∫ η in (-Z)..Z, (k η - (uVec η : ℂ)) * conj (f η)‖
        ≤ ∫ η in (-Z)..Z, ((6 * (M + a) * Z / P + δ) * uVec η) * ‖conj (f η)‖ :=
          norm_integral_le_of_le hZZ (fun η hη => (hpt η hη).2)
            ((hkc.sub (Complex.continuous_ofReal.comp continuous_uVec)).mul hcf).continuousOn
            ((continuous_const.mul continuous_uVec).mul (continuous_norm.comp hcf)).continuousOn
      _ = (6 * (M + a) * Z / P + δ) * ∫ η in (-Z)..Z, uVec η * ‖f η‖ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun η _ => ?_
          simp only [hnf]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (integral_uVec_norm_le hZ0 hf) ?_
          have := B.hP0; have := B.hZ0; have := B.hδ0; have : 0 ≤ M + a := by linarith [B.hM, B.ha]
          positivity

/-- **The fuel solution at the ends of `J`**. -/
theorem fW_ends {u h : ℝ → ℂ} (hh : Continuous h) (hhs : ∀ t, t ∉ Icc (-Z) Z → h t = 0)
    (hfuel : ∀ η ∈ Icc (-Z) Z, ‖fW a ν P c₀ (Kn a ν P c₀ Z) u η -
      idealSol (fun t => (wB a ν P c₀ Z F t : ℂ) * h t) (-Z) Z η‖ ≤
      fuelD a P c₀ Z δ M Qinf ch εE * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2)) :
    (∀ η ∈ Icc (-Z) Z, ‖fW a ν P c₀ (Kn a ν P c₀ Z) u η‖ ≤
      (6 * (1 + Z) * Real.sqrt Crho + fuelD a P c₀ Z δ M Qinf ch εE) *
        Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2)) ∧
    ‖fW a ν P c₀ (Kn a ν P c₀ Z) u (-Z) - ∫ t in (-Z)..Z, (vVec t : ℂ) * h t‖ ≤
      (fuelD a P c₀ Z δ M Qinf ch εE + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv +
        (9 * a * Z / (2 * P) + δ) * Real.sqrt Cvv) * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) ∧
    ‖fW a ν P c₀ (Kn a ν P c₀ Z) u Z‖ ≤
      (2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) +
        fuelD a P c₀ Z δ M Qinf ch εE) * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) := by
  have hZ0 := B.hZ0
  have hZZ : -Z ≤ Z := by linarith
  set Hn := Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2)
  set D := fuelD a P c₀ Z δ M Qinf ch εE
  set σ : ℝ → ℂ := fun t => (wB a ν P c₀ Z F t : ℂ) * h t with hσd
  have hσc : Continuous σ := (Complex.continuous_ofReal.comp (continuous_wB B.hFc)).mul hh
  have hσs : ∀ t, t ∉ Icc (-Z) Z → σ t = 0 := fun t ht => by simp only [hσd]; rw [hhs t ht, mul_zero]
  have hσb : ∀ t ∈ Icc (-Z) Z, ‖σ t‖ ≤ 2 * uVec t * ‖h t‖ := by
    intro t ht
    obtain ⟨-, h0, h2⟩ := B.wB_bounds ht
    simp only [hσd]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  obtain ⟨hJ, hR⟩ := idealSol_bounds hZ0 hσc hσs hh hσb
  have hmZ : -Z ∈ Icc (-Z) Z := ⟨le_rfl, hZZ⟩
  have hpZ : Z ∈ Icc (-Z) Z := ⟨hZZ, le_rfl⟩
  refine ⟨fun η hη => ?_, ?_, ?_⟩
  · calc ‖fW a ν P c₀ (Kn a ν P c₀ Z) u η‖ ≤ ‖idealSol σ (-Z) Z η‖ +
          ‖fW a ν P c₀ (Kn a ν P c₀ Z) u η - idealSol σ (-Z) Z η‖ := norm_le_insert' _ _
      _ ≤ 6 * (1 + Z) * Real.sqrt Crho * Hn + D * Hn := add_le_add (hJ η hη) (hfuel η hη)
      _ = _ := by ring
  · -- the cold end
    have hid : idealSol σ (-Z) Z (-Z) = (uMinus (-Z) : ℂ) *
        ∫ t in (-Z)..Z, (innerTheta t : ℂ) * σ t := by
      unfold idealSol zeroGreenL zeroGreenR
      rw [intervalIntegral.integral_same, mul_zero, zero_add]
    have hum := uMinus_cold (Z := Z) (by linarith [B.hZ])
    have hu1 := (uMinus_bounds (-Z)).1
    have hcI : Continuous fun t => (innerTheta t : ℂ) * σ t :=
      (Complex.continuous_ofReal.comp continuous_innerTheta).mul hσc
    have hcV : Continuous fun t => (vVec t : ℂ) * h t :=
      (Complex.continuous_ofReal.comp continuous_vVec).mul hh
    have hdiff : idealSol σ (-Z) Z (-Z) - ∫ t in (-Z)..Z, (vVec t : ℂ) * h t =
        ((uMinus (-Z) - 1 : ℝ) : ℂ) * (∫ t in (-Z)..Z, (innerTheta t : ℂ) * σ t) +
          ∫ t in (-Z)..Z, ((innerTheta t * (wB a ν P c₀ Z F t - uVec t) : ℝ) : ℂ) * h t := by
      rw [hid]
      have hI1 : IntervalIntegrable (fun t => (innerTheta t : ℂ) * σ t) volume (-Z) Z :=
        hcI.intervalIntegrable _ _
      have hI2 : IntervalIntegrable (fun t => (vVec t : ℂ) * h t) volume (-Z) Z :=
        hcV.intervalIntegrable _ _
      have e3 : (∫ t in (-Z)..Z, (innerTheta t : ℂ) * σ t) - ∫ t in (-Z)..Z, (vVec t : ℂ) * h t =
          ∫ t in (-Z)..Z, ((innerTheta t * (wB a ν P c₀ Z F t - uVec t) : ℝ) : ℂ) * h t := by
        rw [← intervalIntegral.integral_sub hI1 hI2]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp only [hσd, vVec]
        push_cast
        unfold uVec
        ring
      calc (uMinus (-Z) : ℂ) * (∫ t in (-Z)..Z, (innerTheta t : ℂ) * σ t) -
            ∫ t in (-Z)..Z, (vVec t : ℂ) * h t
          = ((uMinus (-Z) - 1 : ℝ) : ℂ) * (∫ t in (-Z)..Z, (innerTheta t : ℂ) * σ t) +
              ((∫ t in (-Z)..Z, (innerTheta t : ℂ) * σ t) - ∫ t in (-Z)..Z, (vVec t : ℂ) * h t) := by
            push_cast; ring
        _ = _ := by rw [e3]
    have hb1 : ‖∫ t in (-Z)..Z, (innerTheta t : ℂ) * σ t‖ ≤ 2 * Real.sqrt Cvv * Hn := by
      have : ‖∫ t in (-Z)..Z, ((innerTheta t * wB a ν P c₀ Z F t : ℝ) : ℂ) * h t‖ ≤
          ∫ t in (-Z)..Z, (2 * vVec t) * ‖h t‖ := by
        refine norm_integral_le_of_le hZZ (fun t ht => ?_) ?_ ?_
        · obtain ⟨-, h0, h2⟩ := B.wB_bounds ht
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
            (innerTheta_pos t).le h0)]
          unfold vVec
          calc innerTheta t * wB a ν P c₀ Z F t ≤ innerTheta t * (2 * uVec t) :=
                mul_le_mul_of_nonneg_left h2 (innerTheta_pos t).le
            _ = 2 * (innerTheta t * Real.sqrt (thV t)) := by unfold uVec; ring
        · exact ((Complex.continuous_ofReal.comp (continuous_innerTheta.mul
            (continuous_wB B.hFc))).mul hh).continuousOn
        · exact ((continuous_const.mul continuous_vVec).mul (continuous_norm.comp hh)).continuousOn
      have e : ∫ t in (-Z)..Z, (innerTheta t : ℂ) * σ t =
          ∫ t in (-Z)..Z, ((innerTheta t * wB a ν P c₀ Z F t : ℝ) : ℂ) * h t := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp only [hσd]; push_cast; ring
      rw [e]
      refine this.trans ?_
      rw [intervalIntegral.integral_congr (g := fun t => 2 * (vVec t * ‖h t‖))
        (fun t _ => by simp only []; ring), intervalIntegral.integral_const_mul]
      have := integral_vVec_norm_le hZ0 hh
      linarith
    have hb2 : ‖∫ t in (-Z)..Z, ((innerTheta t * (wB a ν P c₀ Z F t - uVec t) : ℝ) : ℂ) * h t‖ ≤
        (9 * a * Z / (2 * P) + δ) * Real.sqrt Cvv * Hn := by
      refine (norm_integral_le_of_le (g := fun t => (9 * a * Z / (2 * P) + δ) * vVec t) hZZ
        (fun t ht => ?_) ?_ ?_).trans ?_
      · obtain ⟨h1, -, -⟩ := B.wB_bounds ht
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (innerTheta_pos t)]
        unfold vVec
        calc innerTheta t * |wB a ν P c₀ Z F t - uVec t| ≤
              innerTheta t * ((9 * a * Z / (2 * P) + δ) * uVec t) :=
              mul_le_mul_of_nonneg_left h1 (innerTheta_pos t).le
          _ = _ := by unfold uVec; ring
      · exact ((Complex.continuous_ofReal.comp (continuous_innerTheta.mul
          ((continuous_wB B.hFc).sub continuous_uVec))).mul hh).continuousOn
      · exact ((continuous_const.mul continuous_vVec).mul (continuous_norm.comp hh)).continuousOn
      · rw [intervalIntegral.integral_congr (g := fun t => (9 * a * Z / (2 * P) + δ) *
          (vVec t * ‖h t‖)) (fun t _ => by simp only []; ring), intervalIntegral.integral_const_mul]
        have := integral_vVec_norm_le hZ0 hh
        have hs0 : 0 ≤ 9 * a * Z / (2 * P) + δ := by
          have := B.ha0; have := B.hP0; have := B.hδ0; positivity
        calc (9 * a * Z / (2 * P) + δ) * ∫ t in (-Z)..Z, vVec t * ‖h t‖ ≤
            (9 * a * Z / (2 * P) + δ) * (Real.sqrt Cvv * Hn) := mul_le_mul_of_nonneg_left this hs0
          _ = _ := by ring
    have hum0 : 0 ≤ uMinus (-Z) - 1 := by linarith
    have hum1 : uMinus (-Z) - 1 ≤ (2 + Z) * Real.exp (-(Z / 2)) := by linarith [hum.2.2]
    calc ‖fW a ν P c₀ (Kn a ν P c₀ Z) u (-Z) - ∫ t in (-Z)..Z, (vVec t : ℂ) * h t‖
        ≤ ‖fW a ν P c₀ (Kn a ν P c₀ Z) u (-Z) - idealSol σ (-Z) Z (-Z)‖ +
            ‖idealSol σ (-Z) Z (-Z) - ∫ t in (-Z)..Z, (vVec t : ℂ) * h t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ D * Hn + ((uMinus (-Z) - 1) * (2 * Real.sqrt Cvv * Hn) +
            (9 * a * Z / (2 * P) + δ) * Real.sqrt Cvv * Hn) := by
          refine add_le_add (hfuel (-Z) hmZ) ?_
          rw [hdiff]
          refine (norm_add_le _ _).trans (add_le_add ?_ hb2)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hum0]
          exact mul_le_mul_of_nonneg_left hb1 hum0
      _ ≤ D * Hn + ((2 + Z) * Real.exp (-(Z / 2)) * (2 * Real.sqrt Cvv * Hn) +
            (9 * a * Z / (2 * P) + δ) * Real.sqrt Cvv * Hn) := by
          have : 0 ≤ 2 * Real.sqrt Cvv * Hn := by positivity
          nlinarith
      _ = _ := by ring
  · calc ‖fW a ν P c₀ (Kn a ν P c₀ Z) u Z‖ ≤ ‖idealSol σ (-Z) Z Z‖ +
          ‖fW a ν P c₀ (Kn a ν P c₀ Z) u Z - idealSol σ (-Z) Z Z‖ := norm_le_insert' _ _
      _ ≤ 2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) * Hn + D * Hn :=
          add_le_add (hR Z le_rfl) (hfuel Z hpZ)
      _ = _ := by ring

end BlockHyp

/-- **The rank-one bound** after telescoping. -/
theorem rank_bound {ĉ c Wl Vh Af Uf : ℂ} {L1 Wd D Fn Hn T1 T2 T3 : ℝ}
    (hĉ : ‖ĉ - c‖ ≤ L1) (hc : ‖c‖ ≤ 1) (hW : ‖Wl‖ ≤ (Wd + D) * Hn)
    (hWV : ‖Wl - Vh‖ ≤ T2 * Hn) (hV : ‖Vh‖ ≤ T1 * Hn) (hA : ‖Af‖ ≤ 3 * Fn)
    (hAU : ‖Af - Uf‖ ≤ T3 * Fn) (hFn : 0 ≤ Fn) (hHn : 0 ≤ Hn) (hT1 : 0 ≤ T1) :
    ‖ĉ * Wl * Af - c * (Vh * Uf)‖ ≤
      (L1 * (Wd + D) * 3 + (T2 * 3 + T1 * T3)) * Fn * Hn := by
  refine (telescope3 ĉ c Wl Vh Af Uf).trans ?_
  have hL1 : 0 ≤ L1 := (norm_nonneg _).trans hĉ
  have h1 : ‖ĉ - c‖ * ‖Wl‖ * ‖Af‖ ≤ L1 * ((Wd + D) * Hn) * (3 * Fn) :=
    mul_le_mul (mul_le_mul hĉ hW (norm_nonneg _) hL1) hA (norm_nonneg _)
      (mul_nonneg hL1 ((norm_nonneg _).trans hW))
  have h2 : ‖c‖ * ‖Wl - Vh‖ * ‖Af‖ ≤ 1 * (T2 * Hn) * (3 * Fn) :=
    mul_le_mul (mul_le_mul hc hWV (norm_nonneg _) zero_le_one) hA (norm_nonneg _)
      (mul_nonneg zero_le_one ((norm_nonneg _).trans hWV))
  have h3 : ‖c‖ * ‖Vh‖ * ‖Af - Uf‖ ≤ 1 * (T1 * Hn) * (T3 * Fn) :=
    mul_le_mul (mul_le_mul hc hV (norm_nonneg _) zero_le_one) hAU (norm_nonneg _)
      (mul_nonneg zero_le_one (mul_nonneg hT1 hHn))
  calc ‖ĉ - c‖ * ‖Wl‖ * ‖Af‖ + ‖c‖ * ‖Wl - Vh‖ * ‖Af‖ + ‖c‖ * ‖Vh‖ * ‖Af - Uf‖
      ≤ L1 * ((Wd + D) * Hn) * (3 * Fn) + 1 * (T2 * Hn) * (3 * Fn) + 1 * (T1 * Hn) * (T3 * Fn) := by
        linarith
    _ = _ := by ring

/-- The rank-one difference with a general bound `|c| ≤ C_c`. -/
theorem rank_bound_G {ĉ c Wl Vh Af Uf : ℂ} {L1 Wd D Fn Hn T1 T2 T3 Cc : ℝ}
    (hĉ : ‖ĉ - c‖ ≤ L1) (hc : ‖c‖ ≤ Cc) (hCc : 0 ≤ Cc) (hW : ‖Wl‖ ≤ (Wd + D) * Hn)
    (hWV : ‖Wl - Vh‖ ≤ T2 * Hn) (hV : ‖Vh‖ ≤ T1 * Hn) (hA : ‖Af‖ ≤ 3 * Fn)
    (hAU : ‖Af - Uf‖ ≤ T3 * Fn) (hFn : 0 ≤ Fn) (hHn : 0 ≤ Hn) (hT1 : 0 ≤ T1) :
    ‖ĉ * Wl * Af - c * (Vh * Uf)‖ ≤
      (L1 * (Wd + D) * 3 + Cc * (T2 * 3 + T1 * T3)) * Fn * Hn := by
  refine (telescope3 ĉ c Wl Vh Af Uf).trans ?_
  have hL1 : 0 ≤ L1 := (norm_nonneg _).trans hĉ
  have h1 : ‖ĉ - c‖ * ‖Wl‖ * ‖Af‖ ≤ L1 * ((Wd + D) * Hn) * (3 * Fn) :=
    mul_le_mul (mul_le_mul hĉ hW (norm_nonneg _) hL1) hA (norm_nonneg _)
      (mul_nonneg hL1 ((norm_nonneg _).trans hW))
  have h2 : ‖c‖ * ‖Wl - Vh‖ * ‖Af‖ ≤ Cc * (T2 * Hn) * (3 * Fn) :=
    mul_le_mul (mul_le_mul hc hWV (norm_nonneg _) hCc) hA (norm_nonneg _)
      (mul_nonneg hCc ((norm_nonneg _).trans hWV))
  have h3 : ‖c‖ * ‖Vh‖ * ‖Af - Uf‖ ≤ Cc * (T1 * Hn) * (T3 * Fn) :=
    mul_le_mul (mul_le_mul hc hV (norm_nonneg _) hCc) hAU (norm_nonneg _)
      (mul_nonneg hCc (mul_nonneg hT1 hHn))
  calc ‖ĉ - c‖ * ‖Wl‖ * ‖Af‖ + ‖c‖ * ‖Wl - Vh‖ * ‖Af‖ + ‖c‖ * ‖Vh‖ * ‖Af - Uf‖
      ≤ L1 * ((Wd + D) * Hn) * (3 * Fn) + Cc * (T2 * Hn) * (3 * Fn) +
          Cc * (T1 * Hn) * (T3 * Fn) := by linarith
    _ = _ := by ring

/-- **The cold Robin defect term**. -/
theorem block_kappa_bound {a ν P xc κ₀ NF Fn Wd D Hn : ℝ} {φc du uc Wl : ℂ} (hν : 0 < ν) (hP : 0 < P)
    (hφ : Real.exp (-(a * xc ^ 2) / 4) * ‖φc‖ ≤ 3 * NF) (hNF : NF ≤ 5 / 4 * P * Fn)
    (hdu : ‖du‖ ≤ κ₀ * ‖uc‖) (hκ : 0 ≤ κ₀)
    (hWl : Wl = ((ν * Real.sqrt P * Real.exp (-(a * xc ^ 2) / 4) : ℝ) : ℂ) * uc)
    (hWb : ‖Wl‖ ≤ (Wd + D) * Hn) (hFn : 0 ≤ Fn) :
    ‖(ν : ℂ) * ((ouW a xc : ℂ) * conj φc * du)‖ ≤ 5 * Real.sqrt P * κ₀ * (Wd + D) * Fn * Hn := by
  have hsP := Real.sqrt_pos.mpr hP
  set e4 := Real.exp (-(a * xc ^ 2) / 4)
  have he4 : 0 < e4 := Real.exp_pos _
  have hm : ouW a xc = e4 * e4 := by
    unfold ouW; rw [← Real.exp_add]; ring_nf
  have hWn : ‖Wl‖ = ν * Real.sqrt P * e4 * ‖uc‖ := by
    rw [hWl, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_conj,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hν, abs_of_pos (ouW_pos a xc), hm]
  have hNF0 : 0 ≤ NF := by
    have := mul_nonneg he4.le (norm_nonneg φc); linarith
  have key : ν * (e4 * e4 * ‖φc‖ * ‖du‖) ≤ κ₀ * (e4 * ‖φc‖) * (‖Wl‖ / Real.sqrt P) := by
    rw [hWn]
    have : ν * (e4 * e4 * ‖φc‖ * (κ₀ * ‖uc‖)) = κ₀ * (e4 * ‖φc‖) *
        (ν * Real.sqrt P * e4 * ‖uc‖ / Real.sqrt P) := by field_simp
    rw [← this]
    have h0 : 0 ≤ ν * (e4 * e4 * ‖φc‖) := by positivity
    calc ν * (e4 * e4 * ‖φc‖ * ‖du‖) = ν * (e4 * e4 * ‖φc‖) * ‖du‖ := by ring
      _ ≤ ν * (e4 * e4 * ‖φc‖) * (κ₀ * ‖uc‖) := mul_le_mul_of_nonneg_left hdu h0
      _ = _ := by ring
  refine key.trans ?_
  have h1 : κ₀ * (e4 * ‖φc‖) ≤ κ₀ * (3 * (5 / 4 * P * Fn)) :=
    mul_le_mul_of_nonneg_left (hφ.trans (by linarith)) hκ
  have h2 : ‖Wl‖ / Real.sqrt P ≤ (Wd + D) * Hn / Real.sqrt P :=
    div_le_div_of_nonneg_right hWb hsP.le
  have hWD : 0 ≤ (Wd + D) * Hn := (norm_nonneg _).trans hWb
  calc κ₀ * (e4 * ‖φc‖) * (‖Wl‖ / Real.sqrt P) ≤ κ₀ * (3 * (5 / 4 * P * Fn)) *
        ((Wd + D) * Hn / Real.sqrt P) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 15 / 4 * (P / Real.sqrt P) * κ₀ * Fn * ((Wd + D) * Hn) := by ring
    _ = 15 / 4 * Real.sqrt P * κ₀ * Fn * ((Wd + D) * Hn) := by
        rw [Real.div_sqrt]
    _ ≤ 5 * Real.sqrt P * κ₀ * Fn * ((Wd + D) * Hn) := by
        have : 0 ≤ Real.sqrt P * κ₀ * Fn * ((Wd + D) * Hn) := by positivity
        nlinarith
    _ = _ := by ring

end ThermoBlowup
