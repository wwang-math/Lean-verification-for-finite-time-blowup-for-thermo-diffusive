/-
Copyright (c) 2026. All rights reserved.

# The far field of the fuel solution for `Re z ≥ -a/16` (the far Gaussian gauge)

For `νy'' = axy' + c y` on `[X, ∞)`, `X ≥ 1`, with `Re c ≥ -γ` (no sign), the gauge
`v = e^{-x²/8}y` solves `νv'' = (a - ν/2)xv' + c'v` with `c' = c - ν/4 + (a/4 - ν/16)x²`
(`gauge_far_eq`), and `Re c' ≥ 0` once `γ ≤ a/4 - 5/16`; so `|v|` is nonincreasing
(`far_norm_antitone`), i.e. `e^{-x²/8}|y(x)| ≤ e^{-X²/8}|y(X)|` (`far_norm_gauge`). The
weighted square integrability of `c'v` uses `ν < 1`: `x²e^{-a(1/ν - 1)x²/2} ≤ 2ν/(a(1 - ν))`.
-/
import ThermoBlowup.RedThermal

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace ThermoBlowup

section FarGauge

variable {a : ℝ}

/-- The Gaussian gauge `e^{-x²/8}` and its derivative. -/
lemma hasDerivAt_gauge8 (x : ℝ) :
    HasDerivAt (fun t => (Real.exp (-(t ^ 2 / 8)) : ℂ)) ((Real.exp (-(x ^ 2 / 8)) * (-(x / 4)) : ℝ) : ℂ) x := by
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 8)) (-(x / 4)) x := by
    have := ((hasDerivAt_pow 2 x).div_const 8).neg
    convert this using 1
    push_cast; ring
  exact h1.exp.ofReal_comp

/-- The gauged function `v = e^{-x²/8}y`. -/
noncomputable def gaugeV (y : ℝ → ℂ) (t : ℝ) : ℂ := (Real.exp (-(t ^ 2 / 8)) : ℂ) * y t

/-- Its derivative `v₁ = e^{-x²/8}(y₁ - (x/4)y)`. -/
noncomputable def gaugeV1 (y y₁ : ℝ → ℂ) (t : ℝ) : ℂ :=
  (Real.exp (-(t ^ 2 / 8)) : ℂ) * (y₁ t - ((t / 4 : ℝ) : ℂ) * y t)

/-- The gauged potential `c' = c - ν/4 + (a/4 - ν/16)x²`. -/
noncomputable def gaugeC (ν a : ℝ) (c : ℝ → ℂ) (t : ℝ) : ℂ :=
  c t - ((ν / 4 : ℝ) : ℂ) + (((a / 4 - ν / 16) * t ^ 2 : ℝ) : ℂ)

/-- **The gauged equation**: `v' = v₁`, `νv₁' = (a - ν/2)xv₁ + c'v`. -/
lemma gauge_far_eq {ν : ℝ} (hν : 0 < ν) {y y₁ : ℝ → ℂ} {c : ℝ → ℂ} {x : ℝ}
    (hy : HasDerivAt y (y₁ x) x)
    (hy₁ : HasDerivAt y₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * y₁ x + c x * y x)) x) :
    HasDerivAt (gaugeV y) (gaugeV1 y y₁ x) x ∧
      HasDerivAt (gaugeV1 y y₁)
        ((ν : ℂ)⁻¹ * ((((a - ν / 2) * x : ℝ) : ℂ) * gaugeV1 y y₁ x +
          gaugeC ν a c x * gaugeV y x)) x := by
  have hg := hasDerivAt_gauge8 x
  constructor
  · refine (hg.mul hy).congr_deriv ?_
    simp only [gaugeV1]
    push_cast; ring
  · have hq : HasDerivAt (fun t => ((t / 4 : ℝ) : ℂ)) ((1 / 4 : ℝ) : ℂ) x := by
      have := ((hasDerivAt_id x).div_const 4).ofReal_comp
      simpa using this
    have h := hg.mul (hy₁.sub (hq.mul hy))
    have e : gaugeV1 y y₁ = (fun t => (Real.exp (-(t ^ 2 / 8)) : ℂ)) *
        (y₁ - (fun t => ((t / 4 : ℝ) : ℂ)) * y) := by
      funext t; simp [gaugeV1]
    rw [e]
    refine h.congr_deriv ?_
    have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
    simp only [gaugeC, gaugeV, Pi.mul_apply, Pi.sub_apply]
    push_cast
    field_simp
    ring

lemma sq_mul_exp_neg_mul_le {κ x : ℝ} (hκ : 0 < κ) : x ^ 2 * Real.exp (-(κ * x ^ 2)) ≤ 1 / κ := by
  have h := Real.add_one_le_exp (κ * x ^ 2)
  have he := Real.exp_pos (κ * x ^ 2)
  rw [Real.exp_neg, le_div_iff₀ hκ]
  rw [mul_comm, ← mul_assoc, ← div_eq_mul_inv]
  rw [div_le_one he]
  nlinarith [sq_nonneg x]

set_option maxHeartbeats 2000000 in
/-- **The far field in the Gaussian gauge**: for `νy'' = axy' + cy` on `[X, ∞)`, `X ≥ 1`,
`1/2 ≤ ν < 1`, with `Re c ≥ -γ`, `γ ≤ a/4 - 5/16`, `|c| ≤ C_c`, and `y, y', xy ∈ L²(m)` on
`(X, ∞)`: `e^{-x²/8}|y(x)| ≤ e^{-X²/8}|y(X)|` for `x ≥ X`. -/
theorem far_norm_gauge {ν X γ Cc : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha1 : 1 ≤ a) (hX : 1 ≤ X)
    {y y₁ : ℝ → ℂ} {c : ℝ → ℂ}
    (hy : ∀ x ∈ Ici X, HasDerivAt y (y₁ x) x)
    (hy₁ : ∀ x ∈ Ici X, HasDerivAt y₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * y₁ x + c x * y x)) x)
    (hcre : ∀ x ∈ Ici X, -γ ≤ (c x).re) (hγ : γ ≤ a / 4 - 5 / 16)
    (hcb : ∀ x ∈ Ici X, ‖c x‖ ≤ Cc) (hcc : ContinuousOn c (Ici X))
    (hy2 : IntegrableOn (fun x => ouW a x * ‖y x‖ ^ 2) (Ioi X))
    (hy12 : IntegrableOn (fun x => ouW a x * ‖y₁ x‖ ^ 2) (Ioi X))
    (hxy2 : IntegrableOn (fun x => ouW a x * ‖(x : ℂ) * y x‖ ^ 2) (Ioi X)) :
    ∀ x ∈ Ici X, Real.exp (-(x ^ 2 / 8)) * ‖y x‖ ≤ Real.exp (-(X ^ 2 / 8)) * ‖y X‖ := by
  have hν : 0 < ν := by linarith
  have ha : 0 < a := by linarith
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a' = a - ν / 2 := ⟨_, rfl⟩
  obtain ⟨v, hvd⟩ : ∃ v : ℝ → ℂ, v = gaugeV y := ⟨_, rfl⟩
  obtain ⟨v₁, hv₁d⟩ : ∃ v₁ : ℝ → ℂ, v₁ = gaugeV1 y y₁ := ⟨_, rfl⟩
  obtain ⟨c', hc'd⟩ : ∃ c' : ℝ → ℂ, c' = gaugeC ν a c := ⟨_, rfl⟩
  have hsub : Ioi X ⊆ Ici X := Ioi_subset_Ici_self
  have hyc : ContinuousOn y (Ici X) := fun x hx => (hy x hx).continuousAt.continuousWithinAt
  have hy₁c : ContinuousOn y₁ (Ici X) := fun x hx => (hy₁ x hx).continuousAt.continuousWithinAt
  -- the weight comparison `e^{-a'x²/(2ν)}e^{-x²/4} = e^{-ax²/(2ν)} ≤ ouW a x`
  have hwt : ∀ x, Real.exp (-(a' * x ^ 2 / (2 * ν))) * Real.exp (-(x ^ 2 / 8)) ^ 2 =
      Real.exp (-(a * x ^ 2 / (2 * ν))) := by
    intro x
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [ha']; push_cast; field_simp; ring
  have hwm : ∀ x, Real.exp (-(a * x ^ 2 / (2 * ν))) ≤ ouW a x := by
    intro x; unfold ouW
    apply Real.exp_le_exp.mpr
    have : a * x ^ 2 / 2 ≤ a * x ^ 2 / (2 * ν) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith
  -- `x²e^{-ax²/(2ν)} ≤ (1/κ)ouW a x`, `κ = a(1/ν - 1)/2`
  set κ := a * (1 / ν - 1) / 2 with hκ
  have hκ0 : 0 < κ := by
    have : 1 < 1 / ν := by rw [lt_div_iff₀ hν]; linarith
    rw [hκ]; have : 0 < 1 / ν - 1 := by linarith
    positivity
  have hx2w : ∀ x, x ^ 2 * Real.exp (-(a * x ^ 2 / (2 * ν))) ≤ 1 / κ * ouW a x := by
    intro x
    have e : Real.exp (-(a * x ^ 2 / (2 * ν))) = Real.exp (-(κ * x ^ 2)) * ouW a x := by
      unfold ouW; rw [← Real.exp_add]; congr 1; rw [hκ]; field_simp; ring
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (sq_mul_exp_neg_mul_le hκ0) (ouW_pos a x).le
  -- the equation for `v`
  have hvd' : ∀ x ∈ Ici X, HasDerivAt v (v₁ x) x := fun x hx => by
    rw [hvd, hv₁d]; exact (gauge_far_eq hν (hy x hx) (hy₁ x hx)).1
  have hv₁d' : ∀ x ∈ Ici X, HasDerivAt v₁ ((ν : ℂ)⁻¹ * (((a' * x : ℝ) : ℂ) * v₁ x + c' x * v x)) x :=
    fun x hx => by
      rw [hvd, hv₁d, hc'd, ha']; exact (gauge_far_eq hν (hy x hx) (hy₁ x hx)).2
  -- the real part of `c'`
  have hc're : ∀ x ∈ Ici X, 0 ≤ (c' x).re := by
    intro x hx
    simp only [hc'd, gaugeC, Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    have h1 := hcre x hx
    have hx1 : 1 ≤ x ^ 2 := by have : 1 ≤ x := le_trans hX hx; nlinarith
    have h2 : (a / 4 - ν / 16) * 1 ≤ (a / 4 - ν / 16) * x ^ 2 :=
      mul_le_mul_of_nonneg_left hx1 (by linarith)
    nlinarith
  have hc'c : ContinuousOn c' (Ici X) := by
    rw [hc'd]
    show ContinuousOn (fun t => c t - ((ν / 4 : ℝ) : ℂ) + (((a / 4 - ν / 16) * t ^ 2 : ℝ) : ℂ)) (Ici X)
    refine (hcc.sub continuousOn_const).add ?_
    exact (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn
  have hexpc : Continuous fun x : ℝ => Real.exp (-(a' * x ^ 2 / (2 * ν))) := by fun_prop
  have hgc : Continuous fun x : ℝ => (Real.exp (-(x ^ 2 / 8)) : ℂ) := by fun_prop
  have hvc : ContinuousOn v (Ioi X) := by
    rw [hvd]; exact (hgc.continuousOn.mul hyc).mono hsub
  have hv₁c : ContinuousOn v₁ (Ioi X) := by
    rw [hv₁d]
    show ContinuousOn (fun t => (Real.exp (-(t ^ 2 / 8)) : ℂ) * (y₁ t - ((t / 4 : ℝ) : ℂ) * y t)) (Ioi X)
    refine (hgc.continuousOn.mul (hy₁c.sub ?_)).mono hsub
    exact (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn.mul hyc
  -- the integrability of the gauged quantities
  have hnv : ∀ x, Real.exp (-(a' * x ^ 2 / (2 * ν))) * ‖v x‖ ^ 2 =
      Real.exp (-(a * x ^ 2 / (2 * ν))) * ‖y x‖ ^ 2 := by
    intro x
    simp only [hvd, gaugeV, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_pow]
    rw [← hwt x]; ring
  have hv2 : IntegrableOn (fun x => Real.exp (-(a' * x ^ 2 / (2 * ν))) * ‖v x‖ ^ 2) (Ioi X) := by
    simp only [hnv]
    refine hy2.mono' ?_ ?_
    · exact ((by fun_prop : Continuous fun x : ℝ => Real.exp (-(a * x ^ 2 / (2 * ν)))).continuousOn.mul
        ((continuous_norm.comp_continuousOn (hyc.mono hsub)).pow 2)).aestronglyMeasurable
        measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (hwm x) (sq_nonneg _)
  have hv12 : IntegrableOn (fun x => Real.exp (-(a' * x ^ 2 / (2 * ν))) * ‖v₁ x‖ ^ 2) (Ioi X) := by
    refine ((hy12.const_mul 2).add (hxy2.const_mul 2)).mono' ?_ ?_
    · exact (hexpc.continuousOn.mul ((continuous_norm.comp_continuousOn hv₁c).pow 2)).aestronglyMeasurable
        measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hn : ‖v₁ x‖ ^ 2 = Real.exp (-(x ^ 2 / 8)) ^ 2 * ‖y₁ x - ((x / 4 : ℝ) : ℂ) * y x‖ ^ 2 := by
        simp only [hv₁d, gaugeV1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), mul_pow]
      have hb : ‖y₁ x - ((x / 4 : ℝ) : ℂ) * y x‖ ^ 2 ≤ 2 * ‖y₁ x‖ ^ 2 + 2 * ‖(x : ℂ) * y x‖ ^ 2 := by
        have k := norm_sub_le (y₁ x) (((x / 4 : ℝ) : ℂ) * y x)
        have k2 : ‖((x / 4 : ℝ) : ℂ) * y x‖ ≤ ‖(x : ℂ) * y x‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_div]
          have : |x| / |(4 : ℝ)| ≤ |x| := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
            linarith [abs_nonneg x]
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
        have k3 : ‖y₁ x - ((x / 4 : ℝ) : ℂ) * y x‖ ≤ ‖y₁ x‖ + ‖(x : ℂ) * y x‖ := by linarith
        have k4 := mul_le_mul k3 k3 (norm_nonneg _) (by positivity)
        nlinarith [sq_nonneg (‖y₁ x‖ - ‖(x : ℂ) * y x‖)]
      rw [hn, ← mul_assoc, hwt x]
      simp only [Pi.add_apply]
      have hw := hwm x
      have h0 : 0 ≤ Real.exp (-(a * x ^ 2 / (2 * ν))) := (Real.exp_pos _).le
      calc Real.exp (-(a * x ^ 2 / (2 * ν))) * ‖y₁ x - ((x / 4 : ℝ) : ℂ) * y x‖ ^ 2
          ≤ ouW a x * (2 * ‖y₁ x‖ ^ 2 + 2 * ‖(x : ℂ) * y x‖ ^ 2) :=
            mul_le_mul hw hb (sq_nonneg _) (ouW_pos a x).le
        _ = 2 * (ouW a x * ‖y₁ x‖ ^ 2) + 2 * (ouW a x * ‖(x : ℂ) * y x‖ ^ 2) := by ring
  have hcv2 : IntegrableOn (fun x => Real.exp (-(a' * x ^ 2 / (2 * ν))) * ‖c' x * v x‖ ^ 2)
      (Ioi X) := by
    set C1 := 2 * (Cc + 1) ^ 2 with hC1
    set C2 := 2 * (a / 4 + 1) ^ 2 / κ with hC2
    refine ((hy2.const_mul C1).add (hxy2.const_mul C2)).mono' ?_ ?_
    · exact (hexpc.continuousOn.mul ((continuous_norm.comp_continuousOn
        ((hc'c.mono hsub).mul hvc)).pow 2)).aestronglyMeasurable measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hxX : x ∈ Ici X := hsub hx
      have hc'b : ‖c' x‖ ≤ (Cc + 1) + (a / 4 + 1) * x ^ 2 := by
        simp only [hc'd, gaugeC]
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          linarith [hcb x hxX]
        · rw [Complex.norm_real, Real.norm_eq_abs]
          have : |(a / 4 - ν / 16) * x ^ 2| ≤ (a / 4 + 1) * x ^ 2 := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg x)
            rw [abs_le]; constructor <;> linarith
          exact this
      have hc'2 : ‖c' x‖ ^ 2 ≤ C1 + 2 * (a / 4 + 1) ^ 2 * x ^ 4 := by
        have h0 : 0 ≤ ‖c' x‖ := norm_nonneg _
        have := pow_le_pow_left₀ h0 hc'b 2
        rw [hC1]
        nlinarith [sq_nonneg ((Cc + 1) - (a / 4 + 1) * x ^ 2), sq_nonneg x]
      have hnvx : Real.exp (-(a' * x ^ 2 / (2 * ν))) * ‖c' x * v x‖ ^ 2 =
          ‖c' x‖ ^ 2 * (Real.exp (-(a * x ^ 2 / (2 * ν))) * ‖y x‖ ^ 2) := by
        rw [norm_mul, mul_pow, ← hnv x]; ring
      rw [hnvx]
      have hxy : ‖(x : ℂ) * y x‖ ^ 2 = x ^ 2 * ‖y x‖ ^ 2 := by
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp only [Pi.add_apply]
      rw [hxy]
      have hy0 := sq_nonneg ‖y x‖
      have he := (Real.exp_pos (-(a * x ^ 2 / (2 * ν)))).le
      have hk1 := hx2w x
      have hk2 := hwm x
      have hA0 : 0 ≤ 2 * (a / 4 + 1) ^ 2 := by positivity
      calc ‖c' x‖ ^ 2 * (Real.exp (-(a * x ^ 2 / (2 * ν))) * ‖y x‖ ^ 2)
          ≤ (C1 + 2 * (a / 4 + 1) ^ 2 * x ^ 4) *
              (Real.exp (-(a * x ^ 2 / (2 * ν))) * ‖y x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hc'2 (by positivity)
        _ = C1 * (Real.exp (-(a * x ^ 2 / (2 * ν))) * ‖y x‖ ^ 2) +
            2 * (a / 4 + 1) ^ 2 * x ^ 2 * (x ^ 2 * Real.exp (-(a * x ^ 2 / (2 * ν)))) *
              ‖y x‖ ^ 2 := by ring
        _ ≤ C1 * (ouW a x * ‖y x‖ ^ 2) +
            2 * (a / 4 + 1) ^ 2 * x ^ 2 * (1 / κ * ouW a x) * ‖y x‖ ^ 2 := by
            have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
            have t1 : C1 * (Real.exp (-(a * x ^ 2 / (2 * ν))) * ‖y x‖ ^ 2) ≤
                C1 * (ouW a x * ‖y x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk2 hy0) hC10
            have t2 : 2 * (a / 4 + 1) ^ 2 * x ^ 2 * (x ^ 2 * Real.exp (-(a * x ^ 2 / (2 * ν)))) *
                ‖y x‖ ^ 2 ≤ 2 * (a / 4 + 1) ^ 2 * x ^ 2 * (1 / κ * ouW a x) * ‖y x‖ ^ 2 := by
              apply mul_le_mul_of_nonneg_right _ hy0
              exact mul_le_mul_of_nonneg_left hk1 (by positivity)
            linarith
        _ = C1 * (ouW a x * ‖y x‖ ^ 2) + C2 * (ouW a x * (x ^ 2 * ‖y x‖ ^ 2)) := by
            rw [hC2]; ring
  have hmono := far_norm_antitone (a := a') (y := v) (y₁ := v₁) (c := c') (d := ν) (X := X) hν
    hvd' hv₁d' hc're hc'c hv2 hv12 hcv2
  intro x hx
  have h := hmono (mem_Ici.mpr le_rfl) hx hx
  simp only [hvd, gaugeV, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at h
  exact h

end FarGauge

end ThermoBlowup
