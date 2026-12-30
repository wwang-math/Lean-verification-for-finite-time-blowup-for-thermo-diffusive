/-
Copyright (c) 2026. All rights reserved.

# Rows `√r·R` through conjugated point bounds (proof of Proposition `centralprojv4:resolvent`)

For `u` with conjugated representative bounded by `C(x)`, `‖√r u‖² = ∫ r(√m|û|)² ≤ ∫ rC²`
(`mult_norm_sq_le`); with a constant bound this is `K√(∫r)` (`mult_norm_le_const`). Applications:

* the thermal row `‖√rΓ_wF‖² ≤ (72∫r + 2∫rm/(C₀²|w|²))‖F‖²` from the pointwise pole split
  `√m|Γ_wF| ≤ 6‖F‖ + |⟨h₀, F⟩|e^{-ax²/4}/(C₀|w|)` (`row_thermal`), which keeps the exact reaction mass
  `∫rm` at the pole (equation `centralprojv4:rows`, thermal part);
* the form-domain rows: `|√m v̂|⁴ ≤ 4‖v‖²(D(v) + (a/2)‖v‖²)` gives `‖√r v‖ ≤ K√(∫r)`
  (`row_form`), used for `B_z^{reg}R_f(z)g` and `B_z^{reg}(F - k)` (equation
  `centralprojv4:regularrow`).
-/
import ThermoBlowup.RedPocketTherm
import ThermoBlowup.FrameSplit
import ThermoBlowup.CPColumn

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup

section Rows

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **Rows through a pointwise bound**: if `r(x)(√m|û(x)|)² ≤ G(x)` with `G` integrable,
`‖√r u‖² ≤ ∫G`. -/
theorem mult_norm_sq_le (Sr : Mult) (u : 𝓗) {ur : ℝ → ℂ}
    (hur : (u : ℝ → ℂ) =ᵐ[ouMeasure a] ur) {G : ℝ → ℝ}
    (hG : ∀ x, 0 < x → Sr.f x ^ 2 * (Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖) ^ 2 ≤ G x)
    (hint : IntegrableOn G (Ioi 0)) :
    ‖(Sr.op u : 𝓗)‖ ^ 2 ≤ ∫ x in Ioi 0, G x := by
  have hae : ((Sr.op u : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (Sr.f x : ℂ) * ur x := by
    filter_upwards [Sr.op_ae u, hur] with x h1 h2; rw [h1, h2]
  rw [norm_sq_eq_setIntegral _ hae]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
    mul_nonneg (ouW_pos a x).le (sq_nonneg _)) hint ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  have h := hG x hx
  have e : ouW a x * ‖(Sr.f x : ℂ) * ur x‖ ^ 2 =
      Sr.f x ^ 2 * (Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, sqrt_ouW]
    ring
  show ouW a x * ‖(Sr.f x : ℂ) * ur x‖ ^ 2 ≤ G x
  rw [e]; exact h

/-- **Rows through a constant pointwise bound**: `‖√r u‖ ≤ K√R` if `√m|û| ≤ K` and `∫r ≤ R`. -/
theorem mult_norm_le_const (Sr : Mult) (u : 𝓗) {ur : ℝ → ℂ}
    (hur : (u : ℝ → ℂ) =ᵐ[ouMeasure a] ur) {K Rint : ℝ}
    (hK : ∀ x, 0 < x → Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖ ≤ K)
    (hSi : IntegrableOn (fun x => Sr.f x ^ 2) (Ioi 0)) (hS : ∫ x in Ioi 0, Sr.f x ^ 2 ≤ Rint) :
    ‖(Sr.op u : 𝓗)‖ ≤ K * Real.sqrt Rint := by
  have hK0 : 0 ≤ K := (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans (hK 1 one_pos)
  have h := mult_norm_sq_le Sr u hur (G := fun x => K ^ 2 * Sr.f x ^ 2) (fun x hx => by
    have h1 := hK x hx
    have h0 : 0 ≤ Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖ := by positivity
    have h2 := pow_le_pow_left₀ h0 h1 2
    nlinarith [sq_nonneg (Sr.f x)]) (hSi.const_mul (K ^ 2))
  rw [integral_const_mul] at h
  have hR0 : 0 ≤ Rint := (setIntegral_nonneg measurableSet_Ioi fun x _ => sq_nonneg _).trans hS
  have h3 : ‖(Sr.op u : 𝓗)‖ ^ 2 ≤ (K * Real.sqrt Rint) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hR0]
    exact h.trans (mul_le_mul_of_nonneg_left hS (sq_nonneg _))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3

/-- **The form-domain row**: for `v` in the form domain with `‖v‖ ≤ N` and `D(v) ≤ D`,
`‖√r v‖ ≤ (4N²(D + (a/2)N²))^{1/4}√R`. -/
theorem row_form (ha : 0 < a) (Sr : Mult) {v : 𝓗} (hv : v ∈ formDomain ha) {N D Rint : ℝ}
    (hN : ‖v‖ ≤ N) (hD : formNormSq ha v ≤ D)
    (hSi : IntegrableOn (fun x => Sr.f x ^ 2) (Ioi 0)) (hS : ∫ x in Ioi 0, Sr.f x ^ 2 ≤ Rint) :
    ‖(Sr.op v : 𝓗)‖ ≤
      Real.sqrt (Real.sqrt (4 * N ^ 2 * (D + a / 2 * N ^ 2))) * Real.sqrt Rint := by
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN
  have hD0 : 0 ≤ D := (formNormSq_nonneg' ha v).trans hD
  refine mult_norm_le_const Sr v (ouRep_spec ha hv).2.1 (fun x hx => ?_) hSi hS
  have h4 := conjRep_pow_four_le_form ha hv hx.le
  have hc : conjRep ha v x = (Real.exp (-(a * x ^ 2) / 4) : ℂ) * ouRep ha v x := rfl
  have hn : ‖conjRep ha v x‖ = Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha v x‖ := by
    rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [← hn]
  have hb : 4 * ‖v‖ ^ 2 * (formNormSq ha v + a / 2 * ‖v‖ ^ 2) ≤
      4 * N ^ 2 * (D + a / 2 * N ^ 2) := by
    have h1 : ‖v‖ ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hN 2
    have h2 : formNormSq ha v + a / 2 * ‖v‖ ^ 2 ≤ D + a / 2 * N ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ a / 2)
      linarith
    have h3 : 0 ≤ formNormSq ha v + a / 2 * ‖v‖ ^ 2 := by
      have := formNormSq_nonneg' ha v; have := ha.le; positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 h3 (by positivity)
  have h5 := h4.trans hb
  set c := ‖conjRep ha v x‖ with hcd
  have hc0 : 0 ≤ c := norm_nonneg _
  have e : c = Real.sqrt (Real.sqrt (c ^ 4)) := by
    rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), Real.sqrt_sq hc0]
  rw [e]
  exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h5)

/-- **The thermal row** (equation `centralprojv4:rows`, thermal part): for a thermal resolvent value
`φ = Γ_wF`, `Re w ≥ -a/8`, `0 < |w| ≤ a/2`, `a ≥ 1`,
`‖√rφ‖² ≤ (72∫r + 2∫rm/(C₀²|w|²))‖F‖²`. -/
theorem row_thermal (ha : 0 < a) (ha1 : 1 ≤ a) (Sr : Mult) (φ : ouDomain ha) {w : ℂ} {F : 𝓗}
    (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hw : -(a / 8) ≤ w.re) (hw0 : w ≠ 0)
    (hws : ‖w‖ ≤ a / 2) {Rint Rm : ℝ}
    (hSi : IntegrableOn (fun x => Sr.f x ^ 2) (Ioi 0)) (hS : ∫ x in Ioi 0, Sr.f x ^ 2 ≤ Rint)
    (hmi : IntegrableOn (fun x => Sr.f x ^ 2 * ouW a x) (Ioi 0))
    (hm : ∫ x in Ioi 0, Sr.f x ^ 2 * ouW a x ≤ Rm) :
    ‖(Sr.op (φ : 𝓗) : 𝓗)‖ ^ 2 ≤
      (72 * Rint + 2 * Rm / (hermC a 0 ^ 2 * ‖w‖ ^ 2)) * ‖F‖ ^ 2 := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hC0 := hermC_pos ha 0
  set c : ℂ := ⟪hermiteBasis ha 0, F⟫_ℂ with hcd
  have hcn : ‖c‖ ≤ ‖F‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (hermiteBasis ha 0) F
    rwa [(hermiteBasis ha).orthonormal.1 0, one_mul] at h
  set k := 2 * ‖F‖ ^ 2 / (hermC a 0 ^ 2 * ‖w‖ ^ 2) with hkd
  have hk0 : 0 ≤ k := by positivity
  have hrep := ouRep_spec ha (mem_formDomain_of_ouDomain ha φ)
  have hGi : IntegrableOn (fun x => 72 * ‖F‖ ^ 2 * Sr.f x ^ 2 + k * (Sr.f x ^ 2 * ouW a x))
      (Ioi 0) := (hSi.const_mul (72 * ‖F‖ ^ 2)).add (hmi.const_mul k)
  have h := mult_norm_sq_le Sr (φ : 𝓗) hrep.2.1
    (G := fun x => 72 * ‖F‖ ^ 2 * Sr.f x ^ 2 + k * (Sr.f x ^ 2 * ouW a x)) (fun x hx => ?_)
    hGi
  · rw [integral_add (hSi.const_mul _) (hmi.const_mul _), integral_const_mul,
      integral_const_mul] at h
    refine h.trans ?_
    have hR0 : 0 ≤ Rint :=
      (setIntegral_nonneg measurableSet_Ioi fun x _ => sq_nonneg _).trans hS
    have e : (72 * Rint + 2 * Rm / (hermC a 0 ^ 2 * ‖w‖ ^ 2)) * ‖F‖ ^ 2 =
        72 * ‖F‖ ^ 2 * Rint + k * Rm := by rw [hkd]; field_simp
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_left hS (by positivity))
      (mul_le_mul_of_nonneg_left hm hk0)
  · have hp := therm_pole_split_point ha ha1 φ hφ hw hw0 hws hx.le
    rw [← hcd] at hp
    set t := Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) x‖ with htd
    have ht0 : 0 ≤ t := by positivity
    have hrw : resWeight a x ^ 2 = ouW a x / hermC a 0 ^ 2 := by
      unfold resWeight; rw [mul_pow, sqrt_ouW, inv_pow, div_eq_mul_inv]
    have hb : t ^ 2 ≤ 72 * ‖F‖ ^ 2 + k * ouW a x := by
      have h1 : t ^ 2 ≤ (6 * ‖F‖ + ‖c‖ * resWeight a x / ‖w‖) ^ 2 := pow_le_pow_left₀ ht0 hp 2
      have h2 : (6 * ‖F‖ + ‖c‖ * resWeight a x / ‖w‖) ^ 2 ≤
          2 * (6 * ‖F‖) ^ 2 + 2 * (‖c‖ * resWeight a x / ‖w‖) ^ 2 := by
        nlinarith [sq_nonneg (6 * ‖F‖ - ‖c‖ * resWeight a x / ‖w‖)]
      have h3 : (‖c‖ * resWeight a x / ‖w‖) ^ 2 ≤ ‖F‖ ^ 2 * (ouW a x / hermC a 0 ^ 2) / ‖w‖ ^ 2 := by
        rw [div_pow, mul_pow, hrw]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hcn 2)
          (div_nonneg (ouW_pos a x).le (by positivity))
      have e2 : k / 2 * ouW a x = ‖F‖ ^ 2 * (ouW a x / hermC a 0 ^ 2) / ‖w‖ ^ 2 := by
        rw [hkd]; field_simp
      have e3 : k * ouW a x = 2 * (‖F‖ ^ 2 * (ouW a x / hermC a 0 ^ 2) / ‖w‖ ^ 2) := by
        rw [← e2]; ring
      rw [e3]
      nlinarith
    calc Sr.f x ^ 2 * t ^ 2 ≤ Sr.f x ^ 2 * (72 * ‖F‖ ^ 2 + k * ouW a x) :=
          mul_le_mul_of_nonneg_left hb (sq_nonneg _)
      _ = 72 * ‖F‖ ^ 2 * Sr.f x ^ 2 + k * (Sr.f x ^ 2 * ouW a x) := by ring

end Rows

end ThermoBlowup
