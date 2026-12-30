/-
Copyright (c) 2026. All rights reserved.

# The thermal bounds on the low annulus `Re w ≥ -a/8`, `|w| ≥ ρa`

For the thermal solution `wφ - Aφ = F` with `Re w ≥ -a/8`, `w ≠ 0`, no sign of `Re w` is used:
`|w|‖φ‖ ≤ 2‖F‖` (the free resolvent, `therm_norm_gen`), the form bound
`‖φ'‖²_m ≤ ‖φ‖‖F‖ + (a/8)‖φ‖²` (`therm_form_gen`), the point bound `√m|φ| ≤ (3/ρ)‖F‖` for
`|w| ≥ ρa` (`therm_sup_rep_gen`), and the derivative bound `√m|φ'| ≤ 9‖F‖` on `x ≥ 1/2`
(`therm_sup_deriv_gen`).
-/
import ThermoBlowup.RedColdGen
import ThermoBlowup.RedThermBlock

open Real Set Filter Topology MeasureTheory Complex
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup

section ThermAnnulus

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The thermal norm bound on the annulus** `|w|‖φ‖ ≤ 2‖F‖` for `Re w ≥ -a/8`, `w ≠ 0`. -/
theorem therm_norm_gen (ha : 0 < a) (φ : ouDomain ha) {w : ℂ} {F : 𝓗}
    (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hw : -(a / 8) ≤ w.re) (hw0 : w ≠ 0) :
    ‖w‖ * ‖(φ : 𝓗)‖ ≤ 2 * ‖F‖ := by
  have hA : ouGenLin ha φ = ouGen ha φ := rfl
  have h1 := resolvent_left_inverse ha hw hw0 φ
  rw [← hA, hφ] at h1
  calc ‖w‖ * ‖(φ : 𝓗)‖ = ‖w‖ * ‖freeResolvent ha hw hw0 F‖ := by rw [h1]
    _ ≤ ‖w‖ * (‖freeResolvent ha hw hw0‖ * ‖F‖) :=
        mul_le_mul_of_nonneg_left ((freeResolvent ha hw hw0).le_opNorm F) (norm_nonneg _)
    _ = (‖w‖ * ‖freeResolvent ha hw hw0‖) * ‖F‖ := by ring
    _ ≤ 2 * ‖F‖ := mul_le_mul_of_nonneg_right (norm_freeResolvent_le ha hw hw0) (norm_nonneg _)

/-- **The thermal form bound** `‖φ'‖²_m ≤ ‖φ‖‖F‖ + (a/8)‖φ‖²` for `Re w ≥ -a/8`. -/
theorem therm_form_gen (ha : 0 < a) (φ : ouDomain ha) {w : ℂ} {F : 𝓗}
    (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hw : -(a / 8) ≤ w.re) :
    formNormSq ha (φ : 𝓗) ≤ ‖(φ : 𝓗)‖ * ‖F‖ + a / 8 * ‖(φ : 𝓗)‖ ^ 2 := by
  have hA : ouGenLin ha φ = ouGen ha φ := rfl
  have hfs : formNormSq ha (φ : 𝓗) =
      ∑' n : ℕ, 2 * a * n * ‖((hermiteBasis ha).repr (φ : 𝓗) : ℕ → ℂ) n‖ ^ 2 := rfl
  have hre : -(⟪(φ : 𝓗), ouGen ha φ⟫_ℂ).re = formNormSq ha (φ : 𝓗) := by
    rw [re_inner_ouGen ha φ, hfs]
  have hinner : ⟪(φ : 𝓗), F⟫_ℂ = w * ⟪(φ : 𝓗), (φ : 𝓗)⟫_ℂ - ⟪(φ : 𝓗), ouGen ha φ⟫_ℂ := by
    rw [← hφ, hA, inner_sub_right, inner_smul_right]
  have hself : ⟪(φ : 𝓗), (φ : 𝓗)⟫_ℂ = ((‖(φ : 𝓗)‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hkey : w.re * ‖(φ : 𝓗)‖ ^ 2 + formNormSq ha (φ : 𝓗) = (⟪(φ : 𝓗), F⟫_ℂ).re := by
    rw [hinner, hself, Complex.sub_re, Complex.re_mul_ofReal, ← hre]; ring
  have hcs : (⟪(φ : 𝓗), F⟫_ℂ).re ≤ ‖(φ : 𝓗)‖ * ‖F‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h2 : -(a / 8) * ‖(φ : 𝓗)‖ ^ 2 ≤ w.re * ‖(φ : 𝓗)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  linarith

/-- **The thermal point bound on the annulus** `√m|φ| ≤ (3/ρ)‖F‖` for `Re w ≥ -a/8`, `|w| ≥ ρa`,
`0 < ρ ≤ 1`, `a ≥ 1`. -/
theorem therm_sup_rep_gen (ha : 0 < a) (ha1 : 1 ≤ a) (φ : ouDomain ha) {w : ℂ} {F : 𝓗}
    (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hw : -(a / 8) ≤ w.re) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hwρ : ρ * a ≤ ‖w‖) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) x‖ ≤ 3 / ρ * ‖F‖ := by
  have hw0 : w ≠ 0 := fun h => by
    rw [h, norm_zero] at hwρ; have := mul_pos hρ ha; linarith
  have hn := therm_norm_gen ha φ hφ hw hw0
  have hfm := therm_form_gen ha φ hφ hw
  have hconj : ‖conjRep ha (φ : 𝓗) x‖ =
      Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) x‖ := by
    unfold conjRep
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [← hconj]
  have h4 := conjRep_pow_four_le_form ha (mem_formDomain_of_ouDomain ha φ) hx
  set N := ‖(φ : 𝓗)‖ with hN
  set F0 := ‖F‖ with hF0
  have hN0 : 0 ≤ N := norm_nonneg _
  have hF00 : 0 ≤ F0 := norm_nonneg _
  have hρa : 0 < ρ * a := mul_pos hρ ha
  -- `N ≤ 2F/(ρa)`
  have hNb : N ≤ 2 * F0 / (ρ * a) := by
    rw [le_div_iff₀ hρa]
    calc N * (ρ * a) ≤ N * ‖w‖ := mul_le_mul_of_nonneg_left hwρ hN0
      _ = ‖w‖ * N := by ring
      _ ≤ 2 * F0 := hn
  have hNb' : N ≤ 2 * F0 / ρ := by
    refine hNb.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    nlinarith
  -- `|√mφ|⁴ ≤ 4N²(NF + (5a/8)N²) ≤ 72F⁴/ρ⁴`
  have hb : ‖conjRep ha (φ : 𝓗) x‖ ^ 4 ≤ (3 / ρ * F0) ^ 4 := by
    refine h4.trans ?_
    have h1 : formNormSq ha (φ : 𝓗) + a / 2 * N ^ 2 ≤ N * F0 + 5 * a / 8 * N ^ 2 := by
      linarith
    have h2 : 4 * N ^ 2 * (formNormSq ha (φ : 𝓗) + a / 2 * N ^ 2) ≤
        4 * N ^ 2 * (N * F0 + 5 * a / 8 * N ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h2.trans ?_
    -- use `N ≤ 2F/(ρa)` for the powers and `a ≥ 1`
    have hNa : a * N ≤ 2 * F0 / ρ := by
      have := mul_le_mul_of_nonneg_left hNb ha.le
      calc a * N ≤ a * (2 * F0 / (ρ * a)) := this
        _ = 2 * F0 / ρ := by field_simp
    have k1 : 4 * N ^ 2 * (N * F0) ≤ 32 * F0 ^ 4 / ρ ^ 3 := by
      have : N ^ 3 ≤ (2 * F0 / ρ) ^ 3 := pow_le_pow_left₀ hN0 hNb' 3
      calc 4 * N ^ 2 * (N * F0) = 4 * N ^ 3 * F0 := by ring
        _ ≤ 4 * (2 * F0 / ρ) ^ 3 * F0 := by gcongr
        _ = 32 * F0 ^ 4 / ρ ^ 3 := by field_simp; ring
    have k2 : 4 * N ^ 2 * (5 * a / 8 * N ^ 2) ≤ 40 * F0 ^ 4 / ρ ^ 4 := by
      have hN3 : N ^ 3 ≤ (2 * F0 / ρ) ^ 3 := pow_le_pow_left₀ hN0 hNb' 3
      calc 4 * N ^ 2 * (5 * a / 8 * N ^ 2) = 5 / 2 * (a * N) * N ^ 3 := by ring
        _ ≤ 5 / 2 * (2 * F0 / ρ) * (2 * F0 / ρ) ^ 3 := by gcongr
        _ = 40 * F0 ^ 4 / ρ ^ 4 := by field_simp; ring
    have k3 : 32 * F0 ^ 4 / ρ ^ 3 ≤ 32 * F0 ^ 4 / ρ ^ 4 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      calc ρ ^ 4 = ρ ^ 3 * ρ := by ring
        _ ≤ ρ ^ 3 * 1 := by gcongr
        _ = ρ ^ 3 := by ring
    calc 4 * N ^ 2 * (N * F0 + 5 * a / 8 * N ^ 2)
        = 4 * N ^ 2 * (N * F0) + 4 * N ^ 2 * (5 * a / 8 * N ^ 2) := by ring
      _ ≤ 32 * F0 ^ 4 / ρ ^ 4 + 40 * F0 ^ 4 / ρ ^ 4 := by linarith
      _ ≤ (3 / ρ * F0) ^ 4 := by
          have e : (3 / ρ * F0) ^ 4 = 81 * F0 ^ 4 / ρ ^ 4 := by field_simp; ring
          rw [e, ← add_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [pow_nonneg hF00 4]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).mp hb

theorem therm_sup_deriv_gen (ha : 0 < a) (ha2 : 2 ≤ a) (φ : ouDomain ha) {w : ℂ} {F : 𝓗}
    {f : ℝ → ℂ} (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hFf : (F : ℝ → ℂ) =ᵐ[ouMeasure a] f)
    (hfc : ContinuousOn f (Ioi 0)) (hwφ : ‖w‖ * ‖(φ : 𝓗)‖ ≤ 6 * ‖F‖) {x : ℝ}
    (hx : 1 / 2 ≤ x) :
    Real.exp (-(a * x ^ 2) / 4) * ‖ouRepD ha φ x‖ ≤ 9 * ‖F‖ := by
  have hx0 : 0 < x := by linarith
  have hflux := therm_flux ha φ hφ hFf hx0.le
  have hform := mem_formDomain_of_ouDomain ha φ
  have hrep := ouRep_spec ha hform
  set ph := ouRep ha (φ : 𝓗) with hph
  -- integrability on `(x, ∞)`
  have hsub : Ioi x ⊆ Ioi 0 := Ioi_subset_Ioi hx0.le
  have hφ2 : IntegrableOn (fun t => ouW a t * ‖ph t‖ ^ 2) (Ioi 0) :=
    memLp_ouW_sq ((Lp.memLp (φ : 𝓗)).ae_eq hrep.2.1)
  have hf2 : IntegrableOn (fun t => ouW a t * ‖f t‖ ^ 2) (Ioi 0) :=
    memLp_ouW_sq ((Lp.memLp F).ae_eq hFf)
  have hφc : ContinuousOn ph (Ioi 0) := hrep.1.mono Ioi_subset_Ici_self
  set g : ℝ → ℂ := fun t => w * ph t - f t with hg
  have hgc : ContinuousOn g (Ioi 0) := (continuousOn_const.mul hφc).sub hfc
  have hg2 : IntegrableOn (fun t => ouW a t * ‖g t‖ ^ 2) (Ioi 0) := by
    refine Integrable.mono' ((hφ2.const_mul (2 * ‖w‖ ^ 2)).add (hf2.const_mul 2)) ?_ ?_
    · exact ((continuous_ouW a).continuousOn.mul
        ((continuous_norm.comp_continuousOn hgc).pow 2)).aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t _ => ?_)
      have hm := ouW_pos a t
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : ‖g t‖ ^ 2 ≤ 2 * (‖w‖ ^ 2 * ‖ph t‖ ^ 2) + 2 * ‖f t‖ ^ 2 := by
        have k := norm_sub_le (w * ph t) (f t)
        rw [norm_mul] at k
        nlinarith [norm_nonneg (g t), norm_nonneg (f t), mul_nonneg (norm_nonneg w) (norm_nonneg (ph t)),
          sq_nonneg (‖w‖ * ‖ph t‖ - ‖f t‖)]
      simp only [Pi.add_apply]
      nlinarith
  -- `∫_x^∞ m|g|² ≤ 74‖F‖²`
  have hnF := norm_sq_eq_setIntegral F hFf
  have hnφ := norm_sq_eq_setIntegral (φ : 𝓗) hrep.2.1
  have hgint : ∫ t in Ioi x, ouW a t * ‖g t‖ ^ 2 ≤ 74 * ‖F‖ ^ 2 := by
    calc ∫ t in Ioi x, ouW a t * ‖g t‖ ^ 2 ≤ ∫ t in Ioi 0, ouW a t * ‖g t‖ ^ 2 :=
          setIntegral_mono_set hg2 (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ =>
            mul_nonneg (ouW_pos a t).le (sq_nonneg _)) (Eventually.of_forall hsub)
      _ ≤ ∫ t in Ioi 0, (2 * ‖w‖ ^ 2 * (ouW a t * ‖ph t‖ ^ 2) + 2 * (ouW a t * ‖f t‖ ^ 2)) := by
          refine setIntegral_mono_on hg2 ((hφ2.const_mul _).add (hf2.const_mul _)) measurableSet_Ioi
            fun t _ => ?_
          have hm := ouW_pos a t
          have k := norm_sub_le (w * ph t) (f t)
          rw [norm_mul] at k
          have h1 : ‖g t‖ ^ 2 ≤ 2 * (‖w‖ ^ 2 * ‖ph t‖ ^ 2) + 2 * ‖f t‖ ^ 2 := by
            nlinarith [norm_nonneg (g t), norm_nonneg (f t),
              mul_nonneg (norm_nonneg w) (norm_nonneg (ph t)), sq_nonneg (‖w‖ * ‖ph t‖ - ‖f t‖)]
          nlinarith
      _ = 2 * ‖w‖ ^ 2 * ‖(φ : 𝓗)‖ ^ 2 + 2 * ‖F‖ ^ 2 := by
          rw [integral_add (hφ2.const_mul _) (hf2.const_mul _), integral_const_mul,
            integral_const_mul, ← hnφ, ← hnF]
      _ ≤ 74 * ‖F‖ ^ 2 := by
          have h1 : ‖w‖ * ‖(φ : 𝓗)‖ ≤ 6 * ‖F‖ := hwφ
          have h2 : (‖w‖ * ‖(φ : 𝓗)‖) ^ 2 ≤ (6 * ‖F‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          nlinarith [sq_nonneg ‖F‖]
  -- `∫_x^∞ m ≤ m(x)/(ax)`
  have hmills : ∫ t in Ioi x, ouW a t ≤ ouW a x / (a * x) := by
    have h := mills_ratio (c := a / 2) (by positivity) hx0
    have e1 : ∫ t in Ioi x, ouW a t = ∫ t in Ioi x, Real.exp (-(a / 2) * t ^ 2) := by
      congr 1; funext t; unfold ouW; ring_nf
    have e2 : Real.exp (-(a / 2) * x ^ 2) / (2 * (a / 2) * x) = ouW a x / (a * x) := by
      unfold ouW; ring_nf
    rw [e1, ← e2]; exact h
  -- the flux and Cauchy–Schwarz
  have hmint : IntegrableOn (fun t => ouW a t) (Ioi x) := by
    have := (integrable_exp_neg_mul_sq (b := a / 2) (by positivity)).integrableOn (s := Ioi x)
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    unfold ouW; ring_nf
  have hCS : ∫ t in Ioi x, Real.sqrt (ouW a t) * (Real.sqrt (ouW a t) * ‖g t‖) ≤
      Real.sqrt (∫ t in Ioi x, Real.sqrt (ouW a t) ^ 2) *
        Real.sqrt (∫ t in Ioi x, (Real.sqrt (ouW a t) * ‖g t‖) ^ 2) := by
    have hsq : ∀ t, Real.sqrt (ouW a t) ^ 2 = ouW a t := fun t => Real.sq_sqrt (ouW_pos a t).le
    refine integral_mul_le_sqrt_measure (ae_of_all _ fun t => Real.sqrt_nonneg _)
      (ae_of_all _ fun t => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_ ?_ ?_
    · simp only [hsq]; exact hmint
    · simp only [mul_pow, hsq]; exact hg2.mono_set hsub
    · simp only [← mul_assoc, ← sq, hsq]
      refine Integrable.mono' ((hmint.add (hg2.mono_set hsub)).div_const 1) ?_ ?_
      · exact ((continuous_ouW a).continuousOn.mul (continuous_norm.comp_continuousOn
          (hgc.mono hsub))).aestronglyMeasurable measurableSet_Ioi
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t _ => ?_)
        have hm := ouW_pos a t
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        simp only [Pi.add_apply, div_one]
        nlinarith [sq_nonneg (‖g t‖ - 1), norm_nonneg (g t)]
  have hsq : ∀ t, Real.sqrt (ouW a t) ^ 2 = ouW a t := fun t => Real.sq_sqrt (ouW_pos a t).le
  simp only [hsq, mul_pow, ← mul_assoc, ← sq] at hCS
  have hnorm : ‖(ouW a x : ℂ) * ouRepD ha φ x‖ ≤ ∫ t in Ioi x, ouW a t * ‖g t‖ := by
    rw [hflux, norm_neg]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ouW_pos a t)]
  have hmx := ouW_pos a x
  have hlhs : ‖(ouW a x : ℂ) * ouRepD ha φ x‖ = ouW a x * ‖ouRepD ha φ x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmx]
  rw [hlhs] at hnorm
  have hkey : ouW a x * ‖ouRepD ha φ x‖ ≤
      Real.sqrt (ouW a x / (a * x)) * Real.sqrt (74 * ‖F‖ ^ 2) := by
    refine hnorm.trans (hCS.trans ?_)
    exact mul_le_mul (Real.sqrt_le_sqrt hmills) (Real.sqrt_le_sqrt hgint) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  -- conclude: `√m|φ'| ≤ √(74)/√(ax)·‖F‖ ≤ 9‖F‖`
  have hsqm : Real.exp (-(a * x ^ 2) / 4) = Real.sqrt (ouW a x) := by
    rw [show ouW a x = Real.exp (-(a * x ^ 2) / 4) ^ 2 by
      unfold ouW; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring,
      Real.sqrt_sq (Real.exp_pos _).le]
  rw [hsqm]
  set s := Real.sqrt (ouW a x) with hs
  have hsm : 0 < s := Real.sqrt_pos.mpr hmx
  have hax : 1 ≤ a * x := by nlinarith
  have hss : s * s = ouW a x := Real.mul_self_sqrt hmx.le
  have hr1 : Real.sqrt (ouW a x / (a * x)) = s / Real.sqrt (a * x) :=
    Real.sqrt_div' _ (by positivity)
  have hr2 : Real.sqrt (74 * ‖F‖ ^ 2) = Real.sqrt 74 * ‖F‖ := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]
  rw [hr1, hr2, ← hss] at hkey
  have h74 : Real.sqrt 74 ≤ 9 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsax : 1 ≤ Real.sqrt (a * x) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hax
  have hsax0 : 0 < Real.sqrt (a * x) := by linarith
  have hk2 : s * ‖ouRepD ha φ x‖ ≤ Real.sqrt 74 * ‖F‖ / Real.sqrt (a * x) := by
    have h3 : s * (s * ‖ouRepD ha φ x‖) ≤ s * (Real.sqrt 74 * ‖F‖ / Real.sqrt (a * x)) := by
      calc s * (s * ‖ouRepD ha φ x‖) = s * s * ‖ouRepD ha φ x‖ := by ring
        _ ≤ s / Real.sqrt (a * x) * (Real.sqrt 74 * ‖F‖) := hkey
        _ = s * (Real.sqrt 74 * ‖F‖ / Real.sqrt (a * x)) := by ring
    exact le_of_mul_le_mul_left h3 hsm
  calc s * ‖ouRepD ha φ x‖ ≤ Real.sqrt 74 * ‖F‖ / Real.sqrt (a * x) := hk2
    _ ≤ Real.sqrt 74 * ‖F‖ / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hsax
    _ ≤ 9 * ‖F‖ := by rw [div_one]; exact mul_le_mul_of_nonneg_right h74 (norm_nonneg _)


end ThermAnnulus

end ThermoBlowup
