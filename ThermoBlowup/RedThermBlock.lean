/-
Copyright (c) 2026. All rights reserved.

# Thermal and fuel bounds for the block estimate (low-annulus reduction `lowv4:reduction`)

For `Re w ≥ a/2`, `|w| ≤ 3a`, the thermal solution `φ = (w - 𝒜₁)⁻¹F` obeys the crude sup bounds
`√m|φ| ≤ 3‖F‖` (from the form bound `|√mφ|⁴ ≤ 64‖F‖⁴/a³`, `therm_sup_rep`) and
`√m|φ'| ≤ 9‖F‖` on `x ≥ 1/2` (from the backward flux, Cauchy–Schwarz and the Mills ratio,
`therm_sup_deriv`). The common-weight fuel solution satisfies `‖u‖ ≤ ‖G‖/c` when
`Re z ≥ (1 - ν)a/2 + μ + c` (`fuel_norm_le`, from the real form identity). Finally the
recessive thermal solution `Y = e^{ax²/2}g₋` with `|g₋'/g₋ + ax| ≤ M` grows at most like
`e^{M(x - x₀)}`, so `Y, Y'` are square integrable against `m` (`recY_facts`).
-/
import ThermoBlowup.RedZone
import ThermoBlowup.RedOuterLocal
import ThermoBlowup.GeomCentral

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup

/-- **Cauchy–Schwarz** for nonnegative functions against any measure. -/
theorem integral_mul_le_sqrt_measure {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {k F : α → ℝ} (hk0 : ∀ᵐ x ∂μ, 0 ≤ k x) (hF0 : ∀ᵐ x ∂μ, 0 ≤ F x)
    (hk2 : Integrable (fun x => k x ^ 2) μ) (hF2 : Integrable (fun x => F x ^ 2) μ)
    (hkF : Integrable (fun x => k x * F x) μ) :
    ∫ x, k x * F x ∂μ ≤ Real.sqrt (∫ x, k x ^ 2 ∂μ) * Real.sqrt (∫ x, F x ^ 2 ∂μ) := by
  set A := ∫ x, k x ^ 2 ∂μ with hA
  set B := ∫ x, F x ^ 2 ∂μ with hB
  set I := ∫ x, k x * F x ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg_of_ae (by filter_upwards [hk0, hF0] with x h1 h2 using mul_nonneg h1 h2)
  have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A * (t * t) + (-2 * I) * t + B := by
    intro t
    have h0 : 0 ≤ ∫ x, (t * k x - F x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have e : ∫ x, (t * k x - F x) ^ 2 ∂μ = t ^ 2 * A - 2 * t * I + B := by
      have e1 : (fun x => (t * k x - F x) ^ 2) =
          fun x => t ^ 2 * k x ^ 2 - 2 * t * (k x * F x) + F x ^ 2 := by funext x; ring
      rw [e1, integral_add (f := fun x => t ^ 2 * k x ^ 2 - 2 * t * (k x * F x))
        (g := fun x => F x ^ 2) ((hk2.const_mul _).sub (hkF.const_mul _)) hF2,
        integral_sub (f := fun x => t ^ 2 * k x ^ 2) (g := fun x => 2 * t * (k x * F x))
          (hk2.const_mul _) (hkF.const_mul _), integral_const_mul, integral_const_mul]
    rw [e] at h0
    nlinarith
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  have hI2 : I ^ 2 ≤ A * B := by nlinarith
  rw [← Real.sqrt_mul hA0]
  calc I = Real.sqrt (I ^ 2) := (Real.sqrt_sq hI0).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hI2

section Bounds

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- `‖p‖² = ∫_0^∞ m|p|²` through a representative. -/
lemma norm_sq_eq_setIntegral (p : 𝓗) {pr : ℝ → ℂ} (hp : (p : ℝ → ℂ) =ᵐ[ouMeasure a] pr) :
    ‖p‖ ^ 2 = ∫ x in Ioi 0, ouW a x * ‖pr x‖ ^ 2 := by
  have h := inner_eq_setIntegral p p hp hp
  have h2 : ‖p‖ ^ 2 = (⟪p, p⟫_ℂ).re := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h2, h]
  have e : (fun x => (ouW a x : ℂ) * (conj (pr x) * pr x)) =
      fun x => ((ouW a x * ‖pr x‖ ^ 2 : ℝ) : ℂ) := by
    funext x
    rw [mul_comm (conj (pr x)), Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  rw [e, integral_complex_ofReal, Complex.ofReal_re]

/-- **The crude sup bound of the thermal solution**: `√m|φ| ≤ 3‖F‖` for `Re w ≥ a/2 ≥ 1/2`. -/
theorem therm_sup_rep (ha : 0 < a) (ha1 : 1 ≤ a) (φ : ouDomain ha) {w : ℂ} {F : 𝓗}
    (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hw : a / 2 ≤ w.re) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) x‖ ≤ 3 * ‖F‖ := by
  have hw0 : 0 < w.re := by linarith
  have h := therm_conjRep_bound ha φ hφ hw0 hx
  have hconj : ‖conjRep ha (φ : 𝓗) x‖ = Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) x‖ := by
    unfold conjRep
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [← hconj]
  set F0 := ‖F‖ with hF0
  have hF0n : 0 ≤ F0 := norm_nonneg _
  have hq : F0 / w.re ≤ 2 * F0 / a := by
    rw [div_le_div_iff₀ hw0 ha]; nlinarith
  have hq0 : 0 ≤ F0 / w.re := div_nonneg hF0n hw0.le
  have hq2 : F0 ^ 2 / w.re ≤ 2 * F0 ^ 2 / a := by
    rw [div_le_div_iff₀ hw0 ha]; nlinarith [sq_nonneg F0]
  have hbound : 4 * (F0 / w.re) ^ 2 * (F0 ^ 2 / w.re + a / 2 * (F0 / w.re) ^ 2) ≤ 81 * F0 ^ 4 := by
    have h1 : (F0 / w.re) ^ 2 ≤ (2 * F0 / a) ^ 2 := pow_le_pow_left₀ hq0 hq 2
    have h2 : a / 2 * (F0 / w.re) ^ 2 ≤ a / 2 * (2 * F0 / a) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e1 : a / 2 * (2 * F0 / a) ^ 2 = 2 * F0 ^ 2 / a := by field_simp
    have h3 : F0 ^ 2 / w.re + a / 2 * (F0 / w.re) ^ 2 ≤ 4 * F0 ^ 2 / a := by
      have : 2 * F0 ^ 2 / a + 2 * F0 ^ 2 / a = 4 * F0 ^ 2 / a := by ring
      linarith
    have h4 : 4 * (F0 / w.re) ^ 2 * (F0 ^ 2 / w.re + a / 2 * (F0 / w.re) ^ 2) ≤
        4 * (2 * F0 / a) ^ 2 * (4 * F0 ^ 2 / a) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h3 (by positivity) (by positivity)
    have e2 : 4 * (2 * F0 / a) ^ 2 * (4 * F0 ^ 2 / a) = 64 * F0 ^ 4 / a ^ 3 := by field_simp; ring
    have h5 : 64 * F0 ^ 4 / a ^ 3 ≤ 81 * F0 ^ 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ a ^ 3 := one_le_pow₀ ha1
      nlinarith [pow_nonneg hF0n 4]
    linarith
  have h4 : ‖conjRep ha (φ : 𝓗) x‖ ^ 4 ≤ (3 * F0) ^ 4 := by
    calc _ ≤ _ := h
      _ ≤ 81 * F0 ^ 4 := hbound
      _ = (3 * F0) ^ 4 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).mp h4

/-- **The crude sup bound of the thermal derivative**: `√m|φ'| ≤ 9‖F‖` on `x ≥ 1/2` for
`a ≥ 2`, `Re w ≥ a/2`, `|w| ≤ 3a`. -/
theorem therm_sup_deriv (ha : 0 < a) (ha2 : 2 ≤ a) (φ : ouDomain ha) {w : ℂ} {F : 𝓗}
    {f : ℝ → ℂ} (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hFf : (F : ℝ → ℂ) =ᵐ[ouMeasure a] f)
    (hfc : ContinuousOn f (Ioi 0))
    (hw : a / 2 ≤ w.re) (hw3 : ‖w‖ ≤ 3 * a) {x : ℝ} (hx : 1 / 2 ≤ x) :
    Real.exp (-(a * x ^ 2) / 4) * ‖ouRepD ha φ x‖ ≤ 9 * ‖F‖ := by
  have hw0 : 0 < w.re := by linarith
  have hx0 : 0 < x := by linarith
  have hflux := therm_flux ha φ hφ hFf hx0.le
  have hφn := (therm_resolvent_norm ha φ hφ hw0).1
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
          have h1 : ‖w‖ * ‖(φ : 𝓗)‖ ≤ 6 * ‖F‖ := by
            have hq' : ‖F‖ / w.re ≤ 2 * ‖F‖ / a := by
              rw [div_le_div_iff₀ hw0 ha]; nlinarith [norm_nonneg F]
            calc ‖w‖ * ‖(φ : 𝓗)‖ ≤ (3 * a) * (‖F‖ / w.re) :=
                  mul_le_mul hw3 hφn (norm_nonneg _) (by positivity)
              _ ≤ (3 * a) * (2 * ‖F‖ / a) := mul_le_mul_of_nonneg_left hq' (by positivity)
              _ = 6 * ‖F‖ := by field_simp; ring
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

/-- **The fuel resolvent bound** `‖u‖ ≤ ‖G‖/c` when `Re z ≥ (1 - ν)a/2 + μ + c`, `V ≤ μ`. -/
theorem fuel_norm_le (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {Vm : Mult} {μ c : ℝ}
    (hVμ : ∀ x, Vm.f x ≤ μ) (hc : 0 < c) (u : ouDomain ha) {z : ℂ} {G : 𝓗}
    (hu : z • (u : 𝓗) - commonLin ha hν1 hν2 Vm u = G) (hz : (1 - ν) * a / 2 + μ + c ≤ z.re) :
    ‖(u : 𝓗)‖ ≤ ‖G‖ / c := by
  have hT : commonLin ha hν1 hν2 Vm u = commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u := rfl
  have hreal := commonOp_realform (hν1 := hν1) (hν2 := hν2) (V := Vm.f) (hV := Vm.meas)
    (hK0 := Vm.K0) (hK := Vm.bound) ha (μ := μ) u
  have hE := re_inner_mulOp_le Vm.f Vm.meas Vm.K0 Vm.bound hVμ (u : 𝓗)
  have hD := formD2_nonneg u
  have hB : 0 ≤ (1 - ν) * a ^ 2 / 2 * (‖seqB u‖ ^ 2 / a) := by
    have : 0 ≤ 1 - ν := by linarith
    positivity
  set Tu := commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u with hTu
  have hlow : -((1 - ν) * a / 2 + μ) * ‖(u : 𝓗)‖ ^ 2 ≤ (inner ℂ (u : 𝓗) (-Tu)).re := by
    rw [hreal]
    have : 0 ≤ ν * formD2 u := mul_nonneg (by linarith) hD
    nlinarith
  have hinner : inner ℂ (u : 𝓗) G = z * inner ℂ (u : 𝓗) (u : 𝓗) + inner ℂ (u : 𝓗) (-Tu) := by
    rw [← hu, hT, inner_sub_right, inner_smul_right, inner_neg_right]; ring
  have hself : inner ℂ (u : 𝓗) (u : 𝓗) = ((‖(u : 𝓗)‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hre : (inner ℂ (u : 𝓗) G).re = z.re * ‖(u : 𝓗)‖ ^ 2 + (inner ℂ (u : 𝓗) (-Tu)).re := by
    rw [hinner, hself, Complex.add_re, Complex.re_mul_ofReal]
  have hcs : (inner ℂ (u : 𝓗) G).re ≤ ‖(u : 𝓗)‖ * ‖G‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have key : c * ‖(u : 𝓗)‖ ^ 2 ≤ ‖(u : 𝓗)‖ * ‖G‖ := by
    have : c * ‖(u : 𝓗)‖ ^ 2 ≤ z.re * ‖(u : 𝓗)‖ ^ 2 + (inner ℂ (u : 𝓗) (-Tu)).re := by
      nlinarith [sq_nonneg ‖(u : 𝓗)‖]
    linarith
  rw [le_div_iff₀ hc]
  rcases eq_or_lt_of_le (norm_nonneg (u : 𝓗)) with h0 | h0
  · rw [← h0, zero_mul]; exact norm_nonneg _
  · nlinarith

end Bounds

section RecY

/-- **The recessive thermal solution in the `H`-form**: `Y = e^{ax²/2}g₋`, `Y' = e^{ax²/2}(g₋' + axg₋)`,
`Y'' = axY' + zY` on `x ≥ 1/2`, `|Y(x)| ≤ |Y(x₀)|e^{M(x - x₀)}`, and `mY²`, `mY'²` integrable. -/
theorem recY_facts {a M : ℝ} {z : ℂ} {gm gm1 gm2 : ℝ → ℂ} (ha : 0 < a) (hM : 0 ≤ M)
    (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hode : ∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x = (z - a) * gm x)
    (hnz : ∀ x, gm x ≠ 0) (hU : ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ M)
    {x₀ : ℝ} (hx₀ : 1 / 2 ≤ x₀) :
    let Y : ℝ → ℂ := fun x => (Real.exp (a * x ^ 2 / 2) : ℂ) * gm x
    let Y₁ : ℝ → ℂ := fun x => (Real.exp (a * x ^ 2 / 2) : ℂ) * (gm1 x + ((a * x : ℝ) : ℂ) * gm x)
    (∀ x, HasDerivAt Y (Y₁ x) x) ∧
      (∀ x, 1 / 2 ≤ x → HasDerivAt Y₁ (((a * x : ℝ) : ℂ) * Y₁ x + z * Y x) x) ∧
      (∀ x, Y x ≠ 0) ∧ (∀ x, Y₁ x = Y x * (gm1 x / gm x + ((a * x : ℝ) : ℂ))) ∧
      (∀ x, x₀ ≤ x → ‖Y x‖ ≤ ‖Y x₀‖ * Real.exp (M * (x - x₀))) ∧
      IntegrableOn (fun x => ouW a x * ‖Y x‖ ^ 2) (Ioi x₀) ∧
      IntegrableOn (fun x => ouW a x * ‖Y₁ x‖ ^ 2) (Ioi x₀) := by
  intro Y Y₁
  have hE : ∀ x, HasDerivAt (fun t => (Real.exp (a * t ^ 2 / 2) : ℂ))
      ((Real.exp (a * x ^ 2 / 2) * (a * x) : ℝ) : ℂ) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => a * t ^ 2 / 2) (a * x) x := by
      have := ((hasDerivAt_pow 2 x).const_mul a).div_const 2
      convert this using 1; push_cast; ring
    exact h1.exp.ofReal_comp
  have hY : ∀ x, HasDerivAt Y (Y₁ x) x := by
    intro x
    refine ((hE x).mul (hm x)).congr_deriv ?_
    simp only [Y₁]; push_cast; ring
  have hY₁ : ∀ x, 1 / 2 ≤ x → HasDerivAt Y₁ (((a * x : ℝ) : ℂ) * Y₁ x + z * Y x) x := by
    intro x hx
    have hlin : HasDerivAt (fun t => ((a * t : ℝ) : ℂ) * gm t)
        ((a : ℂ) * gm x + ((a * x : ℝ) : ℂ) * gm1 x) x := by
      have h1 : HasDerivAt (fun t : ℝ => ((a * t : ℝ) : ℂ)) (a : ℂ) x := by
        have := ((hasDerivAt_id x).const_mul a).ofReal_comp
        simpa using this
      exact (h1.mul (hm x)).congr_deriv (by ring)
    refine ((hE x).mul ((hm1 x).add hlin)).congr_deriv ?_
    have e : gm2 x = (z - a) * gm x - ((a * x : ℝ) : ℂ) * gm1 x := by
      linear_combination hode x hx
    simp only [Y, Y₁, Pi.add_apply]
    rw [e]; push_cast; ring
  have hYnz : ∀ x, Y x ≠ 0 := fun x =>
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (hnz x)
  have hY₁Y : ∀ x, Y₁ x = Y x * (gm1 x / gm x + ((a * x : ℝ) : ℂ)) := by
    intro x
    simp only [Y, Y₁]
    field_simp [hnz x]
  -- Grönwall: `|Y(x)| ≤ |Y(x₀)|e^{M(x - x₀)}`
  have hgrow : ∀ x, x₀ ≤ x → ‖Y x‖ ≤ ‖Y x₀‖ * Real.exp (M * (x - x₀)) := by
    intro x hx
    have hcont : ContinuousOn Y (Icc x₀ x) := fun t _ => (hY t).continuousAt.continuousWithinAt
    have hb : ∀ t ∈ Ico x₀ x, ‖Y₁ t‖ ≤ M * ‖Y t‖ + 0 := by
      intro t ht
      rw [hY₁Y t, norm_mul, add_zero, mul_comm]
      exact mul_le_mul_of_nonneg_right (hU t (hx₀.trans ht.1)) (norm_nonneg _)
    have h := norm_le_gronwallBound_of_norm_deriv_right_le hcont
      (fun t _ => (hY t).hasDerivWithinAt) le_rfl hb x ⟨hx, le_rfl⟩
    rwa [gronwallBound_ε0] at h
  -- integrability
  set C0 := ‖Y x₀‖ with hC0
  have hmY : ∀ x, x₀ ≤ x → ouW a x * ‖Y x‖ ^ 2 ≤
      C0 ^ 2 * Real.exp (4 * M ^ 2 / a + 2 * M * |x₀|) * Real.exp (-(a / 4) * x ^ 2) := by
    intro x hx
    have h1 := hgrow x hx
    have h2 : ‖Y x‖ ^ 2 ≤ C0 ^ 2 * Real.exp (2 * M * (x - x₀)) := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow, ← Real.exp_nat_mul] at this
      convert this using 3; push_cast; ring
    have h3 : -(a * x ^ 2 / 2) + 2 * M * (x - x₀) ≤
        4 * M ^ 2 / a + 2 * M * |x₀| + -(a / 4) * x ^ 2 := by
      have hsq : 0 ≤ (a * x / 2 - 2 * M) ^ 2 / a := by positivity
      have e : (a * x / 2 - 2 * M) ^ 2 / a = a * x ^ 2 / 4 - 2 * M * x + 4 * M ^ 2 / a := by
        field_simp; ring
      have h4 : -(2 * M * x₀) ≤ 2 * M * |x₀| := by
        have := neg_abs_le x₀
        nlinarith
      nlinarith
    unfold ouW
    calc Real.exp (-(a * x ^ 2 / 2)) * ‖Y x‖ ^ 2 ≤
          Real.exp (-(a * x ^ 2 / 2)) * (C0 ^ 2 * Real.exp (2 * M * (x - x₀))) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = C0 ^ 2 * Real.exp (-(a * x ^ 2 / 2) + 2 * M * (x - x₀)) := by
          rw [Real.exp_add]; ring
      _ ≤ C0 ^ 2 * Real.exp (4 * M ^ 2 / a + 2 * M * |x₀| + -(a / 4) * x ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) (sq_nonneg _)
      _ = _ := by rw [Real.exp_add]; ring
  have hgauss : IntegrableOn (fun x => C0 ^ 2 * Real.exp (4 * M ^ 2 / a + 2 * M * |x₀|) *
      Real.exp (-(a / 4) * x ^ 2)) (Ioi x₀) :=
    ((integrable_exp_neg_mul_sq (b := a / 4) (by positivity)).const_mul _).integrableOn
  have hYc : Continuous Y := continuous_iff_continuousAt.mpr fun x => (hY x).continuousAt
  have hY₁c : Continuous Y₁ := by
    simp only [Y₁]
    have h1 : Continuous gm1 := continuous_iff_continuousAt.mpr fun x => (hm1 x).continuousAt
    have h2 : Continuous gm := continuous_iff_continuousAt.mpr fun x => (hm x).continuousAt
    fun_prop
  refine ⟨hY, hY₁, hYnz, hY₁Y, hgrow, ?_, ?_⟩
  · refine Integrable.mono' hgauss
      (((continuous_ouW a).mul ((continuous_norm.comp hYc).pow 2)).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ouW_pos a x).le (sq_nonneg _))]
    exact hmY x (le_of_lt hx)
  · refine Integrable.mono' (hgauss.const_mul (M ^ 2))
      (((continuous_ouW a).mul ((continuous_norm.comp hY₁c).pow 2)).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ouW_pos a x).le (sq_nonneg _))]
    have hx' : 1 / 2 ≤ x := hx₀.trans (le_of_lt hx)
    rw [hY₁Y x, norm_mul, mul_pow]
    have h1 : ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hU x hx') 2
    have h2 := hmY x (le_of_lt hx)
    have hm0 := ouW_pos a x
    calc ouW a x * (‖Y x‖ ^ 2 * ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ^ 2)
        ≤ ouW a x * (‖Y x‖ ^ 2 * M ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) hm0.le
      _ = M ^ 2 * (ouW a x * ‖Y x‖ ^ 2) := by ring
      _ ≤ M ^ 2 * (C0 ^ 2 * Real.exp (4 * M ^ 2 / a + 2 * M * |x₀|) *
            Real.exp (-(a / 4) * x ^ 2)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

end RecY

end ThermoBlowup
