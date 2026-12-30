/-
  FinC6b.lean — Track C (C5 Helper: Initial Phase Uniqueness `y.h s₀ = familyH0`)

  Proves `init_h_eq_familyH0_of_tube`: at the initial slice `s₀` of a trajectory inside the tube
  in `rc9:tubeimplies`, the initial-pin condition
    `y.k = pinFnAt wPin ν y.β (y.remRu ...) (y.remRv ...)`,
  the exact gauge condition `y.gaugeG = 0`, the smallness `|y.h| ≤ 2 Δ₀` and strip bound
  `∀ x ∈ stripSet P₀ C.M, |y.cutVv x| ≤ 2 Δ₀`, together with `F 0 = familyF0`, `T 0 = familyT0`
  and Track F's `rc9_admissible_statement'`, uniquely force
    `y.h = familyH0 Φ.PF β₀ hβ₀ α`.

  Proof structure (2 elementary steps, zero differentiation under the integral sign):
  - Step 0 (`pinRaw` vanishing): From `FinC1.finalData_filteredprepv6_compatibility` part (4) and
    `rc9_admissible_statement'` part (f), both `pinRaw wPin P₀ (y.cutVv)` and `pinRaw wPin P₀ z.2`
    vanish, where for `x ∈ [0, 4]` and `δ := y.h - h₀`,
      `y.cutVv x = (profW ν β₀ (e^δ x) - profW ν β₀ x) + 2 δ + z.2 (e^δ x)`.
  - Step A (Coarse localization `P₀ |δ| < η_small`): Evaluating `y.cutVv` at `x₀ = 1 - c₀ / P₀`
    (`η(x₀) = 0`) rules out `ξ := e^δ x₀ ≤ aEll` (via `ColdFacts.hshape` + `depth_anti` +
    `tendsto_innerTheta_atBot`), rules out `aR < ξ` (via `AsmFacts.hotw'` + `hwR` + `innerTheta 0 = 1`),
    and in `(aEll, aR]` forces `|innerTheta(η(ξ)) - innerTheta 0| → 0`, hence `P₀ |δ| < η_small`
    by `innerTheta_strictAnti`.
  - Step B (Strict monotonicity / MVT contradiction): If `δ ≠ 0`, then `V_δ(x) := -(y.cutVv x - z.2 x) / δ`
    satisfies `∫ x in Ioi 0, wPin (η(x)) * V_δ(x) = 0`. On the pin `|η(x)| ≤ 1`, one-variable MVT
    on `profW(e^t x) + 2t` and `z.2(e^t x)` plus `pin_slopes_abs_le_two`, global 1-Lipschitzness of
    `deriv innerTheta`, and `rc9_admissible_statement'` (c) shows
    `|V_δ(x) - P₀ deriv innerTheta (η(x))| ≤ (4 η_small + o(1)) P₀`, whence
    `HighCoeffStated.pin_raw_close` gives `|0 - d₀| ≤ |d₀| / 2`, contradicting `d₀ ≠ 0`.
-/

import ThermoBlowup.FinC1
import ThermoBlowup.FinC3
import ThermoBlowup.EnergyDomain
import ThermoBlowup.HighCoeffFamily

namespace ThermoBlowup.Dyn.Final.C

open Real Set Filter Topology MeasureTheory
open scoped ContDiff
open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final

/-! ### 1. Elementary helper lemmas -/

/-- Global 1-Lipschitzness of `deriv innerTheta`: `|ϑ'(η₁) - ϑ'(η₂)| ≤ |η₁ - η₂|`. -/
private lemma deriv_innerTheta_lip (η₁ η₂ : ℝ) :
    |deriv innerTheta η₁ - deriv innerTheta η₂| ≤ |η₁ - η₂| := by
  have hd : ∀ t : ℝ, HasDerivWithinAt (deriv innerTheta)
      (innerTheta t * Real.exp (-innerTheta t) / 2) univ t := by
    intro t
    have h1 : HasDerivAt (fun x => -√(innerF (innerTheta x)))
        (innerTheta t * Real.exp (-innerTheta t) / 2) t :=
      hasDerivAt_innerTheta_deriv t
    have heq : (fun x => -√(innerF (innerTheta x))) = deriv innerTheta := by
      funext x; exact (hasDerivAt_innerTheta x).deriv.symm
    rw [heq] at h1
    exact h1.hasDerivWithinAt
  have hbd : ∀ t ∈ (univ : Set ℝ), ‖innerTheta t * Real.exp (-innerTheta t) / 2‖ ≤ (1 : ℝ) := by
    intro t _
    obtain ⟨hpos, hle⟩ := innerTheta_dd_bounds t
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    have hf1 : |-√(innerF (innerTheta t))| ≤ 1 := by
      have := abs_fundY1_le_one t
      rwa [← deriv_innerTheta_eq, (hasDerivAt_innerTheta t).deriv] at this
    have hsq2 : (1 : ℝ) ≤ √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hdiv : |-√(innerF (innerTheta t))| / √2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hf1.trans hsq2
    exact hle.trans hdiv
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t _ => hd t) hbd convex_univ
    (mem_univ η₂) (mem_univ η₁)
  simpa only [Real.norm_eq_abs, one_mul] using h

/-- `|e^δ - 1| ≥ |δ| / 2` for `|δ| ≤ 1/2`. -/
private lemma half_abs_le_abs_exp_sub_one {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    |δ| / 2 ≤ |Real.exp δ - 1| := by
  rcases le_or_gt 0 δ with h0 | h0
  · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith only [Real.add_one_le_exp δ, h0])]
    linarith only [Real.add_one_le_exp δ, h0]
  · have hneg : Real.exp δ - 1 ≤ 0 := by
      have := Real.exp_le_one_iff.mpr h0.le; linarith only [this]
    rw [abs_of_neg h0, abs_of_nonpos hneg]
    have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
    have hmul : (1 - δ) * Real.exp δ ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos δ).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    have hle12 : -δ ≤ 1 / 2 := by linarith only [(abs_le.mp hδ).1]
    have hprod : 1 ≤ (1 - δ) * (1 + δ / 2) := by nlinarith only [h0, hle12]
    have h1mδ : 0 < 1 - δ := by linarith only [h0]
    nlinarith only [hmul, hprod, h1mδ]

/-- Compactly supported continuous real function on `ℝ` (vanishing for `x ≥ M`) is in
`L²(ouMeasure a)`. -/
private lemma memLp_ouMeasure_of_cont_zero_ge {a M : ℝ} (ha : 0 < a) (_hM : 0 ≤ M) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_zero : ∀ x ≥ M, f x = 0) :
    MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) := by
  have hcomp : IsCompact (Icc 0 M) := isCompact_Icc
  obtain ⟨B, hB⟩ := (hcomp.image hf_cont.abs).bddAbove
  set C : ℝ := max B 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hbd : ∀ x ≥ 0, |f x| ≤ C := fun x hx => by
    by_cases hxM : x ≤ M
    · exact (hB ⟨x, ⟨hx, hxM⟩, rfl⟩).trans (le_max_left _ _)
    · rw [hf_zero x (le_of_not_ge hxM), abs_zero]; exact hC0
  have hsq_int : IntegrableOn (fun x : ℝ => C ^ 2 * gw a x) (Ioi 0) := by
    have h := integrableOn_poly_gw' (r := 0) (b := a) le_rfl ha
    have heq : (fun x : ℝ => C ^ 2 * gw a x) = fun x => C ^ 2 * ((1 + x) ^ (0 : ℝ) * gw a x) := by
      funext x; simp
    rw [heq]; exact h.const_mul (C ^ 2)
  have h_aesm : AEStronglyMeasurable (fun x => (f x : ℂ)) (ouMeasure a) :=
    (Complex.continuous_ofReal.comp hf_cont).measurable.aestronglyMeasurable
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 2) (by norm_num)
    ENNReal.ofNat_ne_top h_aesm]
  simp only [ENNReal.toReal_ofNat]
  have hle : (∫⁻ x, ‖(f x : ℂ)‖ₑ ^ (2 : ℝ) ∂ouMeasure a) ≤
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (C ^ 2 * gw a x) := by
    have hm_w : AEMeasurable (fun x => ENNReal.ofReal (ouW a x)) (volume.restrict (Ioi (0 : ℝ))) :=
      (ENNReal.measurable_ofReal.comp (continuous_ouW a).measurable).aemeasurable
    have hm_f : AEMeasurable (fun x => ‖(f x : ℂ)‖ₑ ^ (2 : ℝ)) (volume.restrict (Ioi (0 : ℝ))) :=
      (((Complex.continuous_ofReal.comp hf_cont).measurable).eNorm.pow_const _).aemeasurable
    rw [ouMeasure, lintegral_withDensity_eq_lintegral_mul₀ hm_w hm_f]
    refine setLIntegral_mono_ae' measurableSet_Ioi ?_
    filter_upwards with x hx
    have hx_nn : 0 ≤ x := (mem_Ioi.mp hx).le
    have hgw : ouW a x = gw a x := by unfold ouW gw; ring_nf
    dsimp only [Pi.mul_apply]
    rw [hgw, ENNReal.ofReal_mul (sq_nonneg _), mul_comm (ENNReal.ofReal (C ^ 2))]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (sq_le_sq' (by linarith only [abs_nonneg (f x), hbd x hx_nn]) (hbd x hx_nn))
  exact lt_of_le_of_lt hle (by
    rw [← ofReal_integral_eq_lintegral_ofReal hsq_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
    exact ENNReal.ofReal_lt_top)

/-- Middle-region comparison of `asmW` against `L - innerTheta η` on `(aEll, aR]`. -/
private lemma asmW_mid_close {K K' : ℝ → ℝ → ℝ} {β ν : ℝ} {y : V5}
    (F : AsmFacts K K' β ν y) {ξ : ℝ} (h1 : aEll β y < ξ) (h2 : ξ ≤ aR β y) :
    |asmW K K' β ν y ξ - (Real.log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
        innerTheta (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)))| ≤
      10 ^ 31 * asmEps K K' β ν * cutZ β := by
  have hPb := F.Pb_pos
  have hε0 := F.hε0
  have hZ := F.Z_ge
  have hZ1 : 1 ≤ cutZ β := by linarith
  have hεεZ : asmEps K K' β ν ≤ asmEps K K' β ν * cutZ β := le_mul_of_one_le_right hε0.le hZ1
  obtain ⟨_, _, _, hd⟩ := F.mid ξ h1 h2
  have hzE := F.hzEps
  have hρ : |Pstar y.2.2.2.1 / Pstar y.2.2.2.1 - 1| ≤ 10 ^ 28 * asmEps K K' β ν := by
    rw [div_self hPb.ne', sub_self, abs_zero]; positivity
  obtain ⟨hfθ, -⟩ := F.mid_compare hPb hρ h1 h2
  have hl := F.hlam1
  have hlam : |y.1 - 1| ≤ 40 * (10 ^ 25 * asmEps K K' β ν) := F.hlam
  have hlog : |Real.log y.1| ≤ 2 * |y.1 - 1| := by
    have hl0 : 0 < y.1 := by linarith [hl.1]
    have a1 := Real.log_le_sub_one_of_pos hl0
    have a2 := Real.one_sub_inv_le_log_of_pos hl0
    have a3 : |1 - y.1⁻¹| ≤ 2 * |y.1 - 1| := by
      have e : 1 - y.1⁻¹ = (y.1 - 1) / y.1 := by field_simp
      rw [e, abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
      have := abs_nonneg (y.1 - 1)
      nlinarith [hl.1]
    rw [abs_le]; constructor
    · have := neg_abs_le (1 - y.1⁻¹); linarith
    · have := le_abs_self (y.1 - 1); have := abs_nonneg (y.1 - 1); linarith
  set L := Real.log (ν * Pstar y.2.2.2.1 ^ 2 / 2)
  set η := innerC0 + Pstar y.2.2.2.1 * (ξ - 1)
  have e : asmW K K' β ν y ξ - (L - innerTheta η) =
      (asmW K K' β ν y ξ - (L - asmF K K' β ν y ξ) - 2 * Real.log y.1) +
        2 * Real.log y.1 - (asmF K K' β ν y ξ - innerTheta η) := by ring
  rw [e]
  have b1 := abs_sub ((asmW K K' β ν y ξ - (L - asmF K K' β ν y ξ) - 2 * Real.log y.1) +
    2 * Real.log y.1) (asmF K K' β ν y ξ - innerTheta η)
  have b2 := abs_add_le (asmW K K' β ν y ξ - (L - asmF K K' β ν y ξ) - 2 * Real.log y.1)
    (2 * Real.log y.1)
  have b3 : |2 * Real.log y.1| = 2 * |Real.log y.1| := by rw [abs_mul]; norm_num
  linarith

/-- `pin_slopes` extended from `|ζ| ≤ 1` to `|ζ| ≤ 2`: exact adaptation of
`HighCoeffFamily.AsmFacts.pin_slopes` replacing `1/12 ≤ √(innerF (innerTheta ζ))` by
`c2 := √(innerF (innerTheta 2)) ≤ √(innerF (innerTheta ζ))`. -/
private lemma pin_slopes_abs_le_two {K K' : ℝ → ℝ → ℝ} {β ν : ℝ} {y : V5}
    (F : AsmFacts K K' β ν y) (G : RelFacts K K' β ν y) {ξ : ℝ}
    (h1 : aEll β y < ξ) (h2 : ξ ≤ aR β y)
    (hη : |innerC0 + Pstar y.2.2.2.1 * (ξ - 1)| ≤ 2) :
    let c2 : ℝ := √(innerF (innerTheta 2))
    |asmW' K K' β ν y ξ / Pstar y.2.2.2.1 +
        deriv innerTheta (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))| ≤
      (c2⁻¹ * 10 ^ 32 + 32 * (3 * 10 ^ 9 + 13)) * asmEps K K' β ν * cutZ β := by
  have hPb := F.Pb_pos
  obtain ⟨_, -, -, hd⟩ := F.mid ξ h1 h2
  have hEn := G.midEn ξ h1 h2
  have hD := G.midD' ξ h1 h2
  have hneg := G.midF' ξ h1 h2
  obtain ⟨hεZ, hε1⟩ := F.eps_tiny
  have hzE := F.hzEps
  have hε0 := F.hε0
  have hZ := F.Z_ge
  have hZ1 : 1 ≤ cutZ β := by linarith
  have hεεZ : asmEps K K' β ν ≤ asmEps K K' β ν * cutZ β := le_mul_of_one_le_right hε0.le hZ1
  have hl := F.hlam1
  have hlam : |y.1 - 1| ≤ 40 * (10 ^ 25 * asmEps K K' β ν) := F.hlam
  have hρ : |Pstar y.2.2.2.1 / Pstar y.2.2.2.1 - 1| ≤ 10 ^ 28 * asmEps K K' β ν := by
    rw [div_self hPb.ne', sub_self, abs_zero]; positivity
  obtain ⟨hfθ, -⟩ := F.mid_compare hPb hρ h1 h2
  have hlog : |Real.log y.1| ≤ 2 * |y.1 - 1| := by
    have hl0 : 0 < y.1 := by linarith [hl.1]
    have a1 := Real.log_le_sub_one_of_pos hl0
    have a2 := Real.one_sub_inv_le_log_of_pos hl0
    have a3 : |1 - y.1⁻¹| ≤ 2 * |y.1 - 1| := by
      have e : 1 - y.1⁻¹ = (y.1 - 1) / y.1 := by field_simp
      rw [e, abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
      have := abs_nonneg (y.1 - 1)
      nlinarith [hl.1]
    rw [abs_le]; constructor
    · have := neg_abs_le (1 - y.1⁻¹); linarith
    · have := le_abs_self (y.1 - 1); have := abs_nonneg (y.1 - 1); linarith
  set ζ := innerC0 + Pstar y.2.2.2.1 * (ξ - 1) with hζ
  set f := asmF K K' β ν y ξ with hfdef
  set L := Real.log (ν * Pstar y.2.2.2.1 ^ 2 / 2) with hL
  set t := asmF' K K' β ν y ξ / Pstar y.2.2.2.1 with ht
  set s := √(innerF (innerTheta ζ)) with hs
  set c2 : ℝ := √(innerF (innerTheta 2))
  have hc2_pos : 0 < c2 := Real.sqrt_pos.mpr (innerF_pos (innerTheta_pos 2))
  have hf0 : 0 < f := F.fpos ξ (by linarith [F.hℓ0])
  have hθ0 := innerTheta_pos ζ
  have hc2_le : c2 ≤ s := by
    apply Real.sqrt_le_sqrt
    exact innerF_monotoneOn (innerTheta_pos 2).le hθ0.le
      (innerTheta_strictAnti.antitone (abs_le.mp hη).2)
  have ht0 : t < 0 := div_neg_of_neg_of_pos hneg hPb
  set u := asmW K K' β ν y ξ - L + f with hu
  have hu1 : |u| ≤ 10 ^ 28 * asmEps K K' β ν * cutZ β := by
    have h := abs_le.mp hd
    have e : u = (asmW K K' β ν y ξ - (L - f) - 2 * Real.log y.1) + 2 * Real.log y.1 := by
      rw [hu]; ring
    rw [e]
    have b1 := abs_add_le (asmW K K' β ν y ξ - (L - f) - 2 * Real.log y.1) (2 * Real.log y.1)
    have e2 : |2 * Real.log y.1| = 2 * |Real.log y.1| := by rw [abs_mul]; norm_num
    linarith
  have hu2 : |u| ≤ 1 := by linarith
  have hexp1 : |Real.exp u - 1| ≤ 2 * |u| := Real.abs_exp_sub_one_le hu2
  have hF1 : innerF f ≤ 1 := by
    unfold innerF
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + f) (Real.exp_pos (-f)).le
    linarith
  have hF0 : 0 ≤ innerF f := (innerF_pos hf0).le
  have hFθ0 : 0 ≤ innerF (innerTheta ζ) := (innerF_pos hθ0).le
  have hss : s ^ 2 = innerF (innerTheta ζ) := Real.sq_sqrt hFθ0
  have hX : |Real.exp u * innerF f - innerF f| ≤ 2 * |u| := by
    have e : Real.exp u * innerF f - innerF f = (Real.exp u - 1) * innerF f := by ring
    rw [e, abs_mul, abs_of_nonneg hF0]
    calc |Real.exp u - 1| * innerF f ≤ (2 * |u|) * 1 := mul_le_mul hexp1 hF1 hF0 (by positivity)
      _ = 2 * |u| := by ring
  have hexpu : Real.exp u ≤ 2 := by
    have := (abs_le.mp hexp1).2; have := abs_nonneg u; linarith
  have hXle : Real.exp u * innerF f ≤ 2 := by
    have := mul_le_mul hexpu hF1 hF0 (by norm_num); linarith
  have hlip : |innerF f - innerF (innerTheta ζ)| ≤ 10 ^ 30 * asmEps K K' β ν * cutZ β :=
    (innerF_lip hf0.le hθ0.le).trans hfθ
  have hts : |t ^ 2 - s ^ 2| ≤ 10 ^ 32 * asmEps K K' β ν * cutZ β := by
    rw [hss]
    have e : t ^ 2 - innerF (innerTheta ζ) = (t ^ 2 - Real.exp u * innerF f) +
        (Real.exp u * innerF f - innerF f) + (innerF f - innerF (innerTheta ζ)) := by ring
    rw [e]
    have b1 := abs_add_le ((t ^ 2 - Real.exp u * innerF f) + (Real.exp u * innerF f - innerF f))
      (innerF f - innerF (innerTheta ζ))
    have b2 := abs_add_le (t ^ 2 - Real.exp u * innerF f) (Real.exp u * innerF f - innerF f)
    have b3 : 25 * (3 * 10 ^ 9 + 4) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) *
        (Real.exp u * innerF f) ≤ 25 * (3 * 10 ^ 9 + 4) * (32 * asmEps K K' β ν) * 2 :=
      mul_le_mul (by linarith) hXle (mul_nonneg (Real.exp_pos u).le hF0) (by positivity)
    linarith
  have hpos : c2 ≤ s - t := by linarith
  have hts' : |t + s| ≤ c2⁻¹ * (10 ^ 32 * asmEps K K' β ν * cutZ β) := by
    rw [inv_mul_eq_div, le_div_iff₀ hc2_pos]
    have e : (t + s) * (t - s) = t ^ 2 - s ^ 2 := by ring
    have h3 : |t + s| * (s - t) = |t ^ 2 - s ^ 2| := by
      rw [← e, abs_mul, abs_sub_comm t s, abs_of_pos (by linarith : (0 : ℝ) < s - t)]
    have h4 : |t + s| * c2 ≤ |t + s| * (s - t) := mul_le_mul_of_nonneg_left hpos (abs_nonneg _)
    linarith
  have hsmall : (3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) / cutZ β ≤
      32 * (3 * 10 ^ 9 + 13) * asmEps K K' β ν := by
    rw [div_le_iff₀ (by linarith)]
    have h4 : (3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) ≤
        (3 * 10 ^ 9 + 13) * (32 * asmEps K K' β ν) :=
      mul_le_mul_of_nonneg_left hzE (by norm_num)
    have h5 : (3 * 10 ^ 9 + 13) * (32 * asmEps K K' β ν) ≤
        32 * (3 * 10 ^ 9 + 13) * asmEps K K' β ν * cutZ β := by nlinarith
    linarith
  have hwt : |asmW' K K' β ν y ξ / Pstar y.2.2.2.1 + t| ≤ 32 * (3 * 10 ^ 9 + 13) * asmEps K K' β ν := by
    have e : asmW' K K' β ν y ξ / Pstar y.2.2.2.1 + t =
        (asmW' K K' β ν y ξ + asmF' K K' β ν y ξ) / Pstar y.2.2.2.1 := by
      rw [ht, ← add_div]
    rw [e, abs_div, abs_of_pos hPb, div_le_iff₀ hPb]
    have := mul_le_mul_of_nonneg_left hsmall hPb.le
    linarith
  rw [(hasDerivAt_innerTheta ζ).deriv]
  change |asmW' K K' β ν y ξ / Pstar y.2.2.2.1 + -s| ≤ _
  have e : asmW' K K' β ν y ξ / Pstar y.2.2.2.1 + -s =
      (asmW' K K' β ν y ξ / Pstar y.2.2.2.1 + t) - (t + s) := by ring
  rw [e]
  have b := abs_sub (asmW' K K' β ν y ξ / Pstar y.2.2.2.1 + t) (t + s)
  have hwt' : 32 * (3 * 10 ^ 9 + 13) * asmEps K K' β ν ≤
      32 * (3 * 10 ^ 9 + 13) * asmEps K K' β ν * cutZ β := by nlinarith only [hεεZ]
  linarith

/-- Continuity on `ℝ` and differentiability on `(0, ∞)` of `(familyZ PF C β₀ hβ₀ α).2`. -/
private lemma familyZ_snd_cont_diff_pos {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    {β₀ : ℝ} (hβ₀ : βmin ≤ β₀) (α : Fin 4 → ℝ)
    (hSteady : SteadyProfile (refA ν β₀) (refMu ν β₀) ν
      (asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν))
      (asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν))
      (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν))
      (asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν)))
    (hprofW_cd : ContDiff ℝ ∞ (profW ν β₀)) :
    let z2 := (familyZ PF C β₀ hβ₀ α).2
    Continuous z2 ∧ ∀ x > 0, DifferentiableAt ℝ z2 x := by
  have hν0 : 0 < ν := by linarith only [PF.hν1]
  set D := PF.coupled β₀ hβ₀
  set S := PF.five β₀ hβ₀
  have hw'_eq : profW' ν β₀ = deriv (profW ν β₀) :=
    funext fun x => ((steady_even hSteady hν0 x).2.2.1.deriv).symm
  have hrefFaV_cont : Continuous (refFaV ν β₀) := by
    have hcw' : Continuous (profW' ν β₀) := by rw [hw'_eq]; exact hprofW_cd.continuous_deriv (by simp)
    exact (continuous_id.mul hcw').neg.sub continuous_const
  have hrefFaV_diff : ∀ x, DifferentiableAt ℝ (refFaV ν β₀) x := fun x => by
    have hW2 : ContDiff ℝ 2 (profW ν β₀) := hprofW_cd.of_le (by simp)
    have hW'_cd1 : ContDiff ℝ 1 (profW' ν β₀) := by
      rw [hw'_eq]; exact ((contDiff_succ_iff_deriv (n := 1)).mp hW2).2.2
    exact ((differentiableAt_id.mul (hW'_cd1.differentiable (by simp) x)).neg).sub (differentiableAt_const 2)
  have hchi_cont : ∀ i : ModeIdx, Continuous (S.chiV i) := fun i => by
    have hmem := Submodule.mem_prod.mp (S.phi i).2
    let w2 : ouDomain D.ha := ⟨((S.phi i : H2Space (refA ν β₀))).2, hmem.2⟩
    have hc2 : ContinuousOn (fun t => (ouRep D.ha w2 t).re) (Ici 0) :=
      Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha w2)).1
    have hp : Continuous (S.phiV i) := hc2.comp_continuous continuous_abs (fun x => abs_nonneg x)
    exact hp.sub (continuous_const.mul hrefFaV_cont)
  have hchi_diff : ∀ i : ModeIdx, ∀ x > 0, DifferentiableAt ℝ (S.chiV i) x := fun i x hx => by
    have hmem := Submodule.mem_prod.mp (S.phi i).2
    let w2 : ouDomain D.ha := ⟨((S.phi i : H2Space (refA ν β₀))).2, hmem.2⟩
    have hd1 : HasDerivAt (fun t => (ouRep D.ha w2 t).re) (ouRepD D.ha w2 x).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((ouRep_domain D.ha w2).2.2.1 x hx)
    have hev : S.phiV i =ᶠ[𝓝 x] fun t => (ouRep D.ha w2 t).re := by
      filter_upwards [Ioi_mem_nhds hx] with t ht using by unfold FiveModeData.phiV; rw [abs_of_pos ht]
    have hp : DifferentiableAt ℝ (S.phiV i) x := (hd1.congr_of_eventuallyEq hev).differentiableAt
    exact hp.sub ((hrefFaV_diff x).const_mul _)
  have hk1 : ContDiff ℝ ∞ (kappa1Cutoff C.Xc) := (isKappa1_kappa1Cutoff C.Xc).1
  have hz2_eq : (familyZ PF C β₀ hβ₀ α).2 = fun x => kappa1Cutoff C.Xc x *
      (α 0 * S.chiV .frame1 x + α 1 * S.chiV .frame2 x +
        α 2 * S.chiV .fast x + α 3 * S.chiV .amp x) := rfl
  rw [hz2_eq]
  refine ⟨hk1.continuous.mul
      ((((continuous_const.mul (hchi_cont .frame1)).add
          (continuous_const.mul (hchi_cont .frame2))).add
        (continuous_const.mul (hchi_cont .fast))).add
      (continuous_const.mul (hchi_cont .amp))),
    fun x hx => (hk1.differentiable (by simp) x).mul
      (((((hchi_diff .frame1 x hx).const_mul _).add
          ((hchi_diff .frame2 x hx).const_mul _)).add
        ((hchi_diff .fast x hx).const_mul _)).add
      ((hchi_diff .amp x hx).const_mul _))⟩

/-! ### 2. Main theorem: `init_h_eq_familyH0_of_tube` -/

set_option maxHeartbeats 1600000 in
/-- **Initial phase uniqueness (`y.h s₀ = familyH0`)**: at the initial slice `s₀` of any trajectory
in `rc9:tubeimplies`, the initial-pin identity `y.k = pinFnAt wPin ν y.β (remRu) (remRv)`,
exact gauge `y.gaugeG = 0`, smallness `|y.h| ≤ 2 Δ₀`, strip bound `|y.cutVv| ≤ 2 Δ₀`, and
initial data `F 0 = familyF0`, `T 0 = familyT0` uniquely force `y.h = familyH0 Φ.PF β₀ hβ₀ α`. -/
theorem init_h_eq_familyH0_of_tube {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹)
    (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 Φ.PF C)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ)
    (M₀ Pf Pamp : PosPoly) (hPf1 : 1 ≤ Pf.coeff 0) (hPamp1 : 1 ≤ Pamp.coeff 0) :
    ∃ β_h0 : ℝ, Φ.β₁ ≤ β_h0 ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : Φ.β₁ ≤ β₀) (α : Fin 4 → ℝ),
        β_h0 ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
        ∀ (F T : ℝ → ℝ → ℝ) (y : ChartState) (hβ : Φ.β₁ ≤ y.β),
          y.β = β₀ → y.K = K₀ → y.τ = 0 →
          (∀ X, F 0 X = familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) →
          (∀ X, T 0 X = familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) →
          |y.h| ≤ 2 * deltaScale M₀ ρ (refA ν β₀) β₀ →
          (∀ x ∈ stripSet (refP ν β₀) C.M,
            |y.cutVv ν ρ χ T x| ≤ 2 * deltaScale M₀ ρ (refA ν β₀) β₀) →
          y.gaugeG Φ.PF ρ χ F T hβ = 0 →
          y.k = pinFnAt wPin ν y.β (y.remRu Φ.PF ρ χ F T hβ) (y.remRv Φ.PF ρ χ F T hβ) →
          y.h = familyH0 Φ.PF β₀ hβ₀ α := by
  have hν_half : 1 / 2 ≤ ν := by linarith only [hν1]
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν_half, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  have hKp0 : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  have hCK0 : 0 < C.K := by linarith only [C.hKf, C.hK_ge_Kf]
  -- 1. Upstream packages
  obtain ⟨_, Nadm, _, Np, βadm, _, hβadm, hAdm_all⟩ :=
    hAdm hν1 hν2 hρ hpL hχ hK2 M₀ Pf Pamp hPf1 hPamp1
  obtain ⟨βeps, _, hEps_all⟩ := finalData_alphaEpsStar_le Φ hρ M₀ Pf Pamp Np Nadm hPf1 hPamp1
  obtain ⟨_, βcomp, _, hComp_all⟩ := finalData_filteredprepv6_compatibility Φ ρ C χ hχ
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βst, hst⟩ := steady_profile_family canonColdFamily
  obtain ⟨βode, _, hode_all⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βR, hR⟩ := rel_facts canonColdFamily
  obtain ⟨βhi, hhi⟩ := high_coefficients_family canonColdFamily
  -- 2. Fixed pin & innerTheta constants (independent of `β₀, K₀, α, F, T, y`)
  set d₀ : ℝ := ∫ η, wPin η * deriv innerTheta η
  have hd₀_ne : d₀ ≠ 0 := Φ.hwPin.2.2
  have hd₀_pos : 0 < |d₀| := abs_pos.mpr hd₀_ne
  set W1 : ℝ := ∫ η, |wPin η|
  have hW1_nn : 0 ≤ W1 := integral_nonneg fun _ => abs_nonneg _
  set η_small : ℝ := min (1 / 16) (|d₀| / (16 * (W1 + 1)))
  have hη_pos : 0 < η_small := lt_min (by norm_num) (div_pos hd₀_pos (by linarith only [hW1_nn]))
  have hη_le16 : η_small ≤ 1 / 16 := min_le_left _ _
  have hη_pin : |d₀|⁻¹ * W1 * (4 * η_small) ≤ 1 / 4 := by
    have h1 : η_small ≤ |d₀| / (16 * (W1 + 1)) := min_le_right _ _
    have hW1_le : W1 ≤ W1 + 1 := by linarith only
    have h2 : |d₀|⁻¹ * W1 * (4 * η_small) ≤ |d₀|⁻¹ * (W1 + 1) * (4 * (|d₀| / (16 * (W1 + 1)))) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hW1_le (inv_nonneg.mpr hd₀_pos.le)
      · exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      · positivity
      · positivity
    have h3 : |d₀|⁻¹ * (W1 + 1) * (4 * (|d₀| / (16 * (W1 + 1)))) = 1 / 4 := by
      have hWpos : (W1 + 1) ≠ 0 := by linarith only [hW1_nn]
      field_simp [hd₀_pos.ne', hWpos]; ring
    linarith only [h2, h3]
  set m_θ : ℝ := min (innerTheta (-η_small / 4) - innerTheta 0)
    (innerTheta 0 - innerTheta (η_small / 4))
  have hmθ_pos : 0 < m_θ := by
    refine lt_min ?_ ?_
    · have := innerTheta_strictAnti (show -η_small / 4 < 0 by linarith only [hη_pos])
      linarith only [this]
    · have := innerTheta_strictAnti (show 0 < η_small / 4 by linarith only [hη_pos])
      linarith only [this]
  set c2 : ℝ := √(innerF (innerTheta 2))
  have hc2_pos : 0 < c2 := Real.sqrt_pos.mpr (innerF_pos (innerTheta_pos 2))
  set C2 : ℝ := c2⁻¹ * 10 ^ 32 + 32 * (3 * 10 ^ 9 + 13)
  have hC2_pos : 0 < C2 := by positivity
  set ε_t : ℝ := min (1 / 100) (min (m_θ / 32) (|d₀| / (16 * (W1 + 1))))
  have hεt_pos : 0 < ε_t :=
    lt_min (by norm_num) (lt_min (by positivity) (div_pos hd₀_pos (by linarith only [hW1_nn])))
  -- 3. Asymptotic thresholds via `eventually_atTop`
  -- (a) `Δ₀` / `Nadm` smallness: `Ntot(3 log β) * β^(1 - pExp ρ) ≤ ε_t / 64`
  set N1 : PosPoly := Nadm.add (PosPoly.const 1 one_pos)
  set Ntot : PosPoly := N1.mul (N1.mul M₀)
  obtain ⟨β_Δ, hΔ_ev⟩ := Filter.eventually_atTop.mp
    ((Ntot.tendsto_eval_three_log_mul_rpow_neg (show 0 < pExp ρ - 1 by linarith only [hp1])).eventually
      (Iic_mem_nhds (show 0 < ε_t / 64 by positivity)))
  -- (b) Slope & `1/P₀` smallness: `Nsl(3 log β) * β^(-1) ≤ ε_t / 32`
  set C_big : ℝ := max (C2 + 1) (2 * 10 ^ 34 + 1)
  have hCbig_pos : 0 < C_big := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set Nsl : PosPoly := PosPoly.oneAddPow (32 * C_big + 10 + |innerC0|) (by positivity) 3
  obtain ⟨β_sl, hsl_ev⟩ := Filter.eventually_atTop.mp
    ((Nsl.tendsto_eval_three_log_mul_rpow_neg one_pos).eventually
      (Iic_mem_nhds (show 0 < ε_t / 32 by positivity)))
  -- (c) `innerTheta(-cutZ β + 1) ≥ 200`
  obtain ⟨η_bot, hη_bot⟩ := Filter.eventually_atBot.mp
    ((tendsto_atTop.mp tendsto_innerTheta_atBot) (200 : ℝ))
  set β_th : ℝ := Real.exp (max 20 ((|η_bot| + 10) / 6))
  -- (d) `lam ≤ C.R / 4` (from `chartB ≥ cB * β` beating `2 * calW β` and `8 + 4 * |log (C.R / 4)|`)
  set cB : ℝ := (1 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ
  have hcB0 : 0 < cB := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨β_log, hlog_ev⟩ := Filter.eventually_atTop.mp
    (((PosPoly.oneAddPow 4 (by norm_num) 1).tendsto_eval_three_log_mul_rpow_neg one_pos).eventually
      (Iic_mem_nhds hcB0))
  set β_lam : ℝ := max (max β_log (Real.exp 20))
    (max ((16 + 4 * |Real.log (C.R / 4)|) / cB) (Real.exp (2 / C.K + 2)))
  set β_h0 : ℝ := max (max (max Φ.β₁ βadm) (max βeps βcomp))
    (max (max (max βcf βst) (max βode βZ)) (max (max βR βhi) (max (max β_Δ β_sl) (max β_th β_lam))))
  refine ⟨β_h0, le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro β₀ K₀ hβ₀ α hβ_ge hKlo hKhi hα F T y hβ hyβ hyK hyτ hF_init hT_init hh_bd hV_strip hG0 hpin0
  -- Eliminate `y.β, y.K, y.τ` uniformly so dependent `hβ` coincides with `hβ₀`
  rcases y with ⟨yβ, yK, yh, yk, yτ⟩
  dsimp only at hyβ hyK hyτ hβ hG0 hpin0 hh_bd hV_strip ⊢
  subst yβ yK yτ
  set y : ChartState := ⟨β₀, K₀, yh, yk, 0⟩
  -- Unpack all thresholds
  have hL := le_trans (le_max_left _ _) hβ_ge
  have hR' := le_trans (le_max_right _ _) hβ_ge
  have hb_adm : βadm ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hb_eps : βeps ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hb_comp : βcomp ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hRL := le_trans (le_max_left _ _) hR'
  have hRR := le_trans (le_max_right _ _) hR'
  have hb_cf : βcf ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRL
  have hb_st : βst ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRL
  have hb_ode : βode ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hRL
  have hb_Z : βZ ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hRL
  have hb_R : βR ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRR
  have hb_hi : βhi ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRR
  have hRRR := le_trans (le_max_right _ _) hRR
  have hb_Δ : β_Δ ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRRR
  have hb_sl : β_sl ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRRR
  have hb_th : β_th ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hRRR
  have hb_lam : β_lam ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hRRR
  have hb_log : β_log ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb_lam
  have hb_e20 : Real.exp 20 ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb_lam
  have hb_cB : (16 + 4 * |Real.log (C.R / 4)|) / cB ≤ β₀ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb_lam
  have hb_CK : Real.exp (2 / C.K + 2) ≤ β₀ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hb_lam
  -- Basic scales & profile facts at `β₀`
  set a₀ := refA ν β₀
  set P₀ := refP ν β₀
  set Δ₀ := deltaScale M₀ ρ a₀ β₀
  set h₀ := familyH0 Φ.PF β₀ hβ₀ α
  set z := familyZ Φ.PF C β₀ hβ₀ α
  set y₀ := initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α
  set δ := yh - h₀
  have hCF := hcf β₀ hb_cf ν hνI
  have hSteady := hst β₀ hb_st ν hνI
  have hode := hode_all ν hνI β₀ hb_ode
  obtain ⟨hyZ, hyG⟩ := hZ β₀ hb_Z ν hνI
  obtain ⟨Fasm, Grel⟩ := hR β₀ hb_R ν hνI _ hyZ hyG
  have hHi := hhi β₀ hb_hi ν hνI
  have ha50 : 50000 ≤ a₀ := hCF.ha
  have ha1 : 1 ≤ a₀ := by linarith only [ha50]
  have ha0 : 0 < a₀ := by linarith only [ha1]
  have hP8 : (10 : ℝ) ^ 8 ≤ P₀ := hCF.hPb
  have hP1 : 1 ≤ P₀ := by linarith only [hP8]
  have hP0 : 0 < P₀ := by linarith only [hP1]
  have hPβ : β₀ ≤ P₀ := hCF.hPβ
  have halog : a₀ ≤ 3 * Real.log β₀ := hCF.halog
  have hlogβ_ge20 : 20 ≤ Real.log β₀ := by
    have hl := Real.log_le_log (Real.exp_pos 20) hb_e20; rwa [Real.log_exp] at hl
  have hβ_gt1 : 1 < β₀ := by linarith only [Real.add_one_le_exp (20 : ℝ), hb_e20]
  have hβ0 : 0 < β₀ := by linarith only [hβ_gt1]
  have hK0 : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hKlo
  have hlogP_pos : 0 < Real.log P₀ := Real.log_pos (by linarith only [hP8])
  have hΔ0_pos : 0 < Δ₀ := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβ0 _)
  have hc0_bd := innerC0_bounds
  have habs_c0 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0_bd.1], by linarith only [hc0_bd.2]⟩
  -- Unpack `rc9_admissible_statement'` and `alphaEpsStar` bound
  have hAdm_β := (hAdm_all β₀ K₀ hβ₀ hb_adm hKlo hKhi).2 α hα
  obtain ⟨hF0_adm, hT0_adm, _, _, _, hAdm_cold, hAdm_strip, _, hAdm_hotT, _, _,
    hAdm_pin0, _, hAdm_b0, _, _, _, _, _, _⟩ := hAdm_β
  set epsStar := alphaEpsStar ν β₀ ρ M₀ Np Nadm
    ((Φ.PF.five β₀ hβ₀).eig .frame1) ((Φ.PF.five β₀ hβ₀).pinCoeff .frame1)
    ((Φ.PF.five β₀ hβ₀).pinCoeff .frame2) α
  have heps_le : epsStar ≤ 8 * Nadm.eval a₀ := hEps_all β₀ hβ₀ hb_eps α hα
  -- Smallness of `Δ₀`, `Nadm * Δ₀`, `epsStar * Δ₀`, `|h₀|`, `|δ|`
  have hNtot_bd : Ntot.eval a₀ * β₀ ^ (1 - pExp ρ) ≤ ε_t / 64 := by
    have h1 : Ntot.eval (3 * Real.log β₀) * β₀ ^ (-(pExp ρ - 1)) ≤ ε_t / 64 := hΔ_ev β₀ hb_Δ
    have h2 : Ntot.eval a₀ ≤ Ntot.eval (3 * Real.log β₀) := Ntot.eval_mono ha0.le halog
    have heq : -(pExp ρ - 1) = 1 - pExp ρ := by ring
    rw [heq] at h1
    exact (mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hβ0 _).le).trans h1
  have hN1_ge1 : 1 ≤ N1.eval a₀ := by
    simp only [N1, PosPoly.eval_add, PosPoly.eval_const]
    linarith only [Nadm.eval_nonneg ha0.le]
  have hNadm_le_N1 : Nadm.eval a₀ ≤ N1.eval a₀ := by
    simp only [N1, PosPoly.eval_add, PosPoly.eval_const]; linarith only
  have hN1_sq_Δ : N1.eval a₀ ^ 2 * Δ₀ ≤ ε_t / 64 := by
    have heq : N1.eval a₀ ^ 2 * Δ₀ = Ntot.eval a₀ * β₀ ^ (1 - pExp ρ) := by
      simp only [Ntot, PosPoly.eval_mul, Δ₀, deltaScale]; ring
    linarith only [heq, hNtot_bd]
  have hΔ_tiny : Δ₀ ≤ ε_t / 64 := by
    have h1 : 1 ≤ N1.eval a₀ ^ 2 := by nlinarith only [hN1_ge1]
    have h2 := mul_le_mul_of_nonneg_right h1 hΔ0_pos.le
    linarith only [h2, hN1_sq_Δ]
  have hN1_Δ_tiny : N1.eval a₀ * Δ₀ ≤ ε_t / 64 := by
    have h1 : N1.eval a₀ ≤ N1.eval a₀ ^ 2 := by nlinarith only [hN1_ge1]
    have h2 := mul_le_mul_of_nonneg_right h1 hΔ0_pos.le
    linarith only [h2, hN1_sq_Δ]
  have heps_Δ_tiny : epsStar * Δ₀ ≤ ε_t / 8 := by
    have h1 : epsStar ≤ 8 * N1.eval a₀ := by linarith only [heps_le, hNadm_le_N1]
    have h2 := mul_le_mul_of_nonneg_right h1 hΔ0_pos.le
    linarith only [h2, hN1_Δ_tiny]
  have hN1_eps_Δ : N1.eval a₀ * epsStar * Δ₀ ≤ ε_t / 8 := by
    have h1 : N1.eval a₀ * epsStar ≤ 8 * N1.eval a₀ ^ 2 := by
      have := mul_le_mul_of_nonneg_left (show epsStar ≤ 8 * N1.eval a₀ by linarith only [heps_le, hNadm_le_N1])
        (by linarith only [hN1_ge1] : 0 ≤ N1.eval a₀)
      linarith only [this]
    have h2 := mul_le_mul_of_nonneg_right h1 hΔ0_pos.le
    linarith only [h2, hN1_sq_Δ]
  have hNadm_eps_Δ : Nadm.eval a₀ * epsStar * Δ₀ ≤ ε_t / 8 := by
    have heps0 : 0 ≤ epsStar := by
      have h0 := (hAdm_strip (1 - innerC0 / P₀) (by
        have h1 : |innerC0| / P₀ ≤ 1 / 2 := by
          rw [div_le_iff₀ hP0]; linarith only [habs_c0, hP8]
        have h2 : innerC0 / P₀ ≤ |innerC0| / P₀ := div_le_div_of_nonneg_right (le_abs_self innerC0) hP0.le
        linarith only [h1, h2]) (by
        unfold etaCoord
        have e : innerC0 + P₀ * (1 - innerC0 / P₀ - 1) = 0 := by field_simp [hP0.ne']; ring
        rw [e, abs_zero]; exact mul_nonneg hCK0.le hlogP_pos.le)).1
      have hnn : 0 ≤ epsStar * Δ₀ := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans h0
      exact nonneg_of_mul_nonneg_left hnn hΔ0_pos
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNadm_le_N1 heps0) hΔ0_pos.le
    linarith only [h1, hN1_eps_Δ]
  have hb0_bd : |familyB0 Φ.PF β₀ hβ₀ α| ≤ ε_t / 32 := by
    have hPrec : Pamp.recip a₀ ≤ 1 := by
      unfold PosPoly.recip
      have hge1 : 1 ≤ Pamp.eval a₀ := by
        have h0 : Pamp.coeff 0 ≤ Pamp.eval 0 := by
          unfold PosPoly.eval
          have hmem : 0 ∈ Finset.range (Pamp.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
          have h1 := Finset.single_le_sum (f := fun k => Pamp.coeff k * (0 : ℝ) ^ k)
            (fun k _ => mul_nonneg (Pamp.nonneg k) (pow_nonneg le_rfl k)) hmem
          simpa only [pow_zero, mul_one] using h1
        exact hPamp1.trans (h0.trans (Pamp.eval_mono le_rfl ha0.le))
      exact inv_le_one_of_one_le₀ hge1
    have h1 : Nadm.eval a₀ * Pamp.recip a₀ + 1 / 4 ≤ N1.eval a₀ := by
      have hm := mul_le_mul_of_nonneg_left hPrec (Nadm.eval_nonneg ha0.le)
      simp only [N1, PosPoly.eval_add, PosPoly.eval_const]; linarith only [hm]
    have h2 := mul_le_mul_of_nonneg_right h1 hΔ0_pos.le
    change |familyB0 Φ.PF β₀ hβ₀ α| ≤ (Nadm.eval a₀ * Pamp.recip a₀ + 1 / 4) * Δ₀ at hAdm_b0
    linarith only [hAdm_b0, h2, hN1_Δ_tiny, hεt_pos]
  have hh0_bd : |h₀| ≤ ε_t / 16 := by
    have hε100 : ε_t ≤ 1 / 100 := min_le_left _ _
    have h := abs_familyH0_le_two_abs_b (b := familyB0 Φ.PF β₀ hβ₀ α)
      (hb := by linarith only [hb0_bd, hε100, hεt_pos])
    change |h₀| ≤ 2 * |familyB0 Φ.PF β₀ hβ₀ α| at h
    linarith only [h, hb0_bd]
  have hδ_bd : |δ| ≤ ε_t / 8 := by
    have h1 : |yh - h₀| ≤ |yh| + |h₀| := abs_sub yh h₀
    change |yh| ≤ 2 * Δ₀ at hh_bd
    linarith only [h1, hh_bd, hh0_bd, hΔ_tiny, hεt_pos]
  have hδ_le16 : |δ| ≤ 1 / 16 := by linarith only [hδ_bd, show ε_t ≤ 1 / 100 from min_le_left _ _]
  -- Slope & `1/P₀` bounds from `hsl_ev`
  have hNsl_bd : Nsl.eval (3 * Real.log β₀) * β₀ ^ (-1 : ℝ) ≤ ε_t / 32 := hsl_ev β₀ hb_sl
  have hNsl_eq : Nsl.eval (3 * Real.log β₀) =
      (32 * C_big + 10 + |innerC0|) * (1 + 3 * Real.log β₀) ^ 3 := by
    simp only [Nsl, PosPoly.eval_oneAddPow]
  have hlog3_le : (6 * Real.log β₀) ^ 3 ≤ 8 * (1 + 3 * Real.log β₀) ^ 3 := by
    have h1 : 6 * Real.log β₀ ≤ 2 * (1 + 3 * Real.log β₀) := by linarith only [hlogβ_ge20]
    have h2 := pow_le_pow_left₀ (by linarith only [hlogβ_ge20]) h1 3
    linarith only [h2, show (2 * (1 + 3 * Real.log β₀)) ^ 3 = 8 * (1 + 3 * Real.log β₀) ^ 3 by ring]
  have hCbig_epsZ : C_big * (asmEps canonK canonK' β₀ ν * cutZ β₀) ≤ ε_t / 32 := by
    have hεZ : asmEps canonK canonK' β₀ ν * cutZ β₀ ≤ 2 * (6 * Real.log β₀) ^ 3 / β₀ := by
      simpa only [cutZ] using hHi.2.1
    have h1 : C_big * (asmEps canonK canonK' β₀ ν * cutZ β₀) ≤
        16 * C_big * (1 + 3 * Real.log β₀) ^ 3 * β₀ ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv]
      have h2 := mul_le_mul_of_nonneg_left (hεZ.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog3_le zero_le_two) hβ0.le)) hCbig_pos.le
      linarith only [h2, show C_big * (2 * (8 * (1 + 3 * Real.log β₀) ^ 3) / β₀) =
        16 * C_big * (1 + 3 * Real.log β₀) ^ 3 / β₀ by ring]
    have h2 : 16 * C_big ≤ 32 * C_big + 10 + |innerC0| := by linarith only [hCbig_pos, abs_nonneg innerC0]
    have h3 : 16 * C_big * (1 + 3 * Real.log β₀) ^ 3 * β₀ ^ (-1 : ℝ) ≤
        (32 * C_big + 10 + |innerC0|) * (1 + 3 * Real.log β₀) ^ 3 * β₀ ^ (-1 : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2 (pow_nonneg (by linarith only [hlogβ_ge20]) 3))
        (Real.rpow_pos_of_pos hβ0 (-1 : ℝ)).le
    rw [hNsl_eq] at hNsl_bd
    linarith only [h1, h3, hNsl_bd]
  have hC2_epsZ : C2 * asmEps canonK canonK' β₀ ν * cutZ β₀ ≤ ε_t / 32 := by
    have h1 : C2 ≤ C_big := le_trans (by linarith only) (le_max_left _ _)
    have hεZ0 : 0 ≤ asmEps canonK canonK' β₀ ν * cutZ β₀ :=
      mul_nonneg Fasm.hε0.le (by linarith only [Fasm.Z_ge])
    have h2 := mul_le_mul_of_nonneg_right h1 hεZ0
    linarith only [h2, hCbig_epsZ]
  have h1031_epsZ : 10 ^ 31 * asmEps canonK canonK' β₀ ν * cutZ β₀ ≤ ε_t / 32 := by
    have h1 : (10 : ℝ) ^ 31 ≤ C_big := le_trans (by norm_num) (le_max_right _ _)
    have hεZ0 : 0 ≤ asmEps canonK canonK' β₀ ν * cutZ β₀ :=
      mul_nonneg Fasm.hε0.le (by linarith only [Fasm.Z_ge])
    have h2 := mul_le_mul_of_nonneg_right h1 hεZ0
    linarith only [h2, hCbig_epsZ]
  have hinvP_bd : (10 + |innerC0|) / P₀ ≤ ε_t / 32 := by
    have h1 : (10 + |innerC0|) / P₀ ≤ (10 + |innerC0|) / β₀ :=
      div_le_div_of_nonneg_left (by positivity) hβ0 hPβ
    have h2 : (10 + |innerC0|) / β₀ ≤ Nsl.eval (3 * Real.log β₀) * β₀ ^ (-1 : ℝ) := by
      rw [hNsl_eq, Real.rpow_neg_one, ← div_eq_mul_inv]
      apply div_le_div_of_nonneg_right _ hβ0.le
      have hpow : (1 : ℝ) ≤ (1 + 3 * Real.log β₀) ^ 3 := one_le_pow₀ (by linarith only [hlogβ_ge20])
      have hcoef : 10 + |innerC0| ≤ 32 * C_big + 10 + |innerC0| := by linarith only [hCbig_pos]
      nlinarith only [hpow, hcoef, abs_nonneg innerC0]
    exact h1.trans (h2.trans hNsl_bd)
  -- `y.lam ρ ≤ C.R / 4` and `y₀.lam ρ ≤ C.R / 4`
  have hlam_le : ∀ h : ℝ, |h| ≤ 1 →
      Real.exp ((calW β₀ - chartB ρ β₀ K₀) / 2 + h) ≤ C.R / 4 := by
    intro h hh
    have hB_lo : cB * β₀ ≤ chartB ρ β₀ K₀ := by
      unfold chartB
      have h1 : 1 / ((ρ : ℝ) * C.Kplus) ≤ 1 / ((ρ : ℝ) * K₀) :=
        one_div_le_one_div_of_le (mul_pos hρ0 hK0) (mul_le_mul_of_nonneg_left hKhi hρ0.le)
      have h2 : cB * β₀ ^ pExp ρ ≤ (β₀ / ((ρ : ℝ) * K₀)) ^ pExp ρ := by
        dsimp only [cB]
        rw [← Real.mul_rpow (by positivity) hβ0.le]
        apply Real.rpow_le_rpow (by positivity) _ hp0.le
        rw [one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left hβ0.le (mul_pos hρ0 hK0) (mul_le_mul_of_nonneg_left hKhi hρ0.le)
      have h3 : β₀ ≤ β₀ ^ pExp ρ := by
        have := Real.rpow_le_rpow_of_exponent_le hβ_gt1.le hp1.le
        rwa [Real.rpow_one] at this
      exact (mul_le_mul_of_nonneg_left h3 hcB0.le).trans h2
    have hcalW_le : calW β₀ ≤ 4 * Real.log β₀ := by
      unfold calW
      have hll : Real.log (Real.log β₀) ≤ Real.log β₀ :=
        (Real.log_le_sub_one_of_pos (by linarith only [hlogβ_ge20])).trans (by linarith only)
      linarith only [hll]
    have h2calW : 2 * calW β₀ ≤ chartB ρ β₀ K₀ := by
      have h1 := hlog_ev β₀ hb_log
      simp only [PosPoly.eval_oneAddPow, pow_one, Real.rpow_neg_one] at h1
      have h2 : 8 * Real.log β₀ * β₀⁻¹ ≤ cB := by
        have h3 : 8 * Real.log β₀ ≤ 4 * (1 + 3 * Real.log β₀) := by linarith only [hlogβ_ge20]
        exact (mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hβ0.le)).trans h1
      have h3 : 8 * Real.log β₀ ≤ cB * β₀ := (mul_inv_le_iff₀ hβ0).mp h2
      linarith only [hcalW_le, h3, hB_lo]
    have hB_big : 16 + 4 * |Real.log (C.R / 4)| ≤ chartB ρ β₀ K₀ := by
      have h1 : 16 + 4 * |Real.log (C.R / 4)| ≤ cB * β₀ := (div_le_iff₀ hcB0).mp hb_cB |>.trans_eq (mul_comm _ _)
      linarith only [h1, hB_lo]
    have hexp_le : (calW β₀ - chartB ρ β₀ K₀) / 2 + h ≤ Real.log (C.R / 4) := by
      have h1 : h ≤ 1 := (abs_le.mp hh).2
      have h2 : -|Real.log (C.R / 4)| ≤ Real.log (C.R / 4) := neg_abs_le _
      linarith only [h2calW, hB_big, h1, h2]
    exact (Real.exp_le_exp.mpr hexp_le).trans_eq (Real.exp_log (div_pos C.hR_pos (by norm_num)))
  have hy_lam_le : y.lam ρ ≤ C.R / 4 := by
    apply hlam_le yh
    have hε100 : ε_t ≤ 1 / 100 := min_le_left _ _
    linarith only [hh_bd, hΔ_tiny, hε100]
  have hy0_lam_le : y₀.lam ρ ≤ C.R / 4 := by
    apply hlam_le h₀
    have hε100 : ε_t ≤ 1 / 100 := min_le_left _ _
    linarith only [hh0_bd, hε100]
  -- Step 0: Exact formula for `y.cutVv ν ρ χ T x` on `x ∈ Icc 0 4`, and `pinRaw` vanishing!
  have hcutVv_eq : ∀ x ∈ Icc (0 : ℝ) 4,
      y.cutVv ν ρ χ T x = (profW ν β₀ (Real.exp δ * x) - profW ν β₀ x) + 2 * δ + z.2 (Real.exp δ * x) := by
    intro x hx
    have hlam_pos : 0 < y.lam ρ := Real.exp_pos _
    have hlam0_pos : 0 < y₀.lam ρ := Real.exp_pos _
    have hX_nn : 0 ≤ y.lam ρ * x := mul_nonneg hlam_pos.le hx.1
    have hX_le : |y.lam ρ * x| ≤ C.R := by
      rw [abs_of_nonneg hX_nn]
      have h1 := mul_le_mul hy_lam_le hx.2 hx.1 (div_pos C.hR_pos (by norm_num)).le
      linarith only [h1]
    have hχ1 : χ (y.lam ρ * x) = 1 := hχ.2.2.2.1 _ hX_le
    have hratio : |y.lam ρ * x| / y₀.lam ρ = Real.exp δ * x := by
      rw [abs_of_nonneg hX_nn]
      unfold ChartState.lam y y₀ initStateOfAlpha
      dsimp only
      have he : Real.exp ((calW β₀ - chartB ρ β₀ K₀) / 2 + yh) /
          Real.exp ((calW β₀ - chartB ρ β₀ K₀) / 2 + h₀) = Real.exp δ := by
        rw [← Real.exp_sub]; congr 1; dsimp only [δ]; ring
      calc Real.exp ((calW β₀ - chartB ρ β₀ K₀) / 2 + yh) * x /
            Real.exp ((calW β₀ - chartB ρ β₀ K₀) / 2 + h₀)
          = (Real.exp ((calW β₀ - chartB ρ β₀ K₀) / 2 + yh) /
              Real.exp ((calW β₀ - chartB ρ β₀ K₀) / 2 + h₀)) * x := by ring
        _ = Real.exp δ * x := by rw [he]
    have hq_pos : 0 < y.q := div_pos hβ0 hK0
    unfold ChartState.cutVv ChartState.rawZv ChartState.Wh
    rw [hχ1, one_mul]
    have hT_y : T y.τ (y.lam ρ * x) = familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α (y.lam ρ * x) := hT_init _
    rw [hT_y]
    unfold familyT0
    dsimp only [y]
    rw [hχ1, one_mul]
    change y.q * (y₀.Theta ρ + (y₀.yh ν (|y.lam ρ * x| / y₀.lam ρ) +
      z.2 (|y.lam ρ * x| / y₀.lam ρ)) / y₀.q - y.Theta ρ) - profW ν β₀ x + (calW β₀ + 2 * yh) = _
    have hq_eq : y₀.q = y.q := rfl
    have hTh_eq : y₀.Theta ρ = y.Theta ρ := rfl
    rw [hq_eq, hTh_eq, hratio]
    unfold ChartState.yh ChartState.Wh
    dsimp only [y₀, initStateOfAlpha, δ]
    field_simp [hq_pos.ne']; ring
  -- Pin interval `|η(x)| ≤ 1` lies in `[1/2, 2]`
  have hpin_in : ∀ x, |innerC0 + P₀ * (x - 1)| ≤ 1 → 1 / 2 ≤ x ∧ x ≤ 2 := fun x hx => by
    have h1 : |P₀ * (x - 1)| ≤ 1 + |innerC0| := by
      have e : P₀ * (x - 1) = (innerC0 + P₀ * (x - 1)) - innerC0 := by ring
      rw [e]; exact (abs_sub _ _).trans (by linarith only [hx])
    rw [abs_mul, abs_of_pos hP0] at h1
    have h2 : |x - 1| ≤ 1 / 2 := by
      have : P₀ * |x - 1| ≤ P₀ * (1 / 2) := h1.trans (by linarith only [habs_c0, hP8])
      exact le_of_mul_le_mul_left this hP0
    exact ⟨by linarith only [(abs_le.mp h2).1], by linarith only [(abs_le.mp h2).2]⟩
  -- `R10.pinNormDenom wPin P₀ (profW' ν β₀) ≠ 0` via `pin_normalisation`
  have hdenom_ne : R10.pinNormDenom wPin P₀ (profW' ν β₀) ≠ 0 := by
    have hw'_eq : profW' ν β₀ = deriv (profW ν β₀) :=
      funext fun x => ((steady_even hSteady hν0 x).2.2.1.deriv).symm
    have hcw' : Continuous (profW' ν β₀) := by rw [hw'_eq]; exact hode.2.2.continuous_deriv (by simp)
    have hnorm := @pin_normalisation wPin (profW' ν β₀) P₀
      (2 * 10 ^ 34 * asmEps canonK canonK' β₀ ν * cutZ β₀)
      hP0 Φ.hwPin.1.continuous Φ.hwPin.2.1 Φ.hwPin.2.2
      (fun x hx => ⟨by linarith only [(hpin_in x hx).1], (hpin_in x hx).2⟩)
      (fun x _ => hcw'.continuousAt)
      (fun x hx => by
        have hx0 : 0 ≤ x := by linarith only [(hpin_in x hx).1]
        have hEq : profW' ν β₀ x = asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x := by
          unfold profW'; simp only [hx0, ↓reduceIte]
        rw [hEq]
        exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hHi.2.2 x hx).2.2)
    have hsmall_n : |d₀|⁻¹ * W1 * (2 * (2 * 10 ^ 34 * asmEps canonK canonK' β₀ ν * cutZ β₀) +
        (3 + |innerC0|) / P₀) ≤ 1 / 2 := by
      have h1 : 2 * 10 ^ 34 * asmEps canonK canonK' β₀ ν * cutZ β₀ ≤ ε_t / 32 := by
        have hle : 2 * 10 ^ 34 ≤ C_big := le_trans (by norm_num) (le_max_right _ _)
        have hεZ0 : 0 ≤ asmEps canonK canonK' β₀ ν * cutZ β₀ :=
          mul_nonneg Fasm.hε0.le (by linarith only [Fasm.Z_ge])
        have hm := mul_le_mul_of_nonneg_right hle hεZ0
        linarith only [hm, hCbig_epsZ]
      have h2 : (3 + |innerC0|) / P₀ ≤ ε_t / 32 :=
        (div_le_div_of_nonneg_right (by linarith only) hP0.le).trans hinvP_bd
      have h3 : 2 * (2 * 10 ^ 34 * asmEps canonK canonK' β₀ ν * cutZ β₀) + (3 + |innerC0|) / P₀ ≤
          ε_t := by linarith only [h1, h2, hεt_pos]
      have h4 : ε_t ≤ |d₀| / (16 * (W1 + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
      have h5 : |d₀|⁻¹ * W1 * ε_t ≤ |d₀|⁻¹ * (W1 + 1) * (|d₀| / (16 * (W1 + 1))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only) (inv_nonneg.mpr hd₀_pos.le))
          h4 hεt_pos.le (by positivity)
      have h6 : |d₀|⁻¹ * (W1 + 1) * (|d₀| / (16 * (W1 + 1))) = 1 / 16 := by
        have hWpos : (W1 + 1) ≠ 0 := by linarith only [hW1_nn]
        field_simp [hd₀_pos.ne', hWpos]
      calc |d₀|⁻¹ * W1 * (2 * (2 * 10 ^ 34 * asmEps canonK canonK' β₀ ν * cutZ β₀) +
              (3 + |innerC0|) / P₀)
          ≤ |d₀|⁻¹ * W1 * ε_t := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ 1 / 16 := by linarith only [h5, h6]
        _ ≤ 1 / 2 := by norm_num
    have hclose : |R10.pinNormDenom wPin P₀ (profW' ν β₀) - 1| ≤ 1 / 2 := hnorm.trans hsmall_n
    intro h0; rw [h0, zero_sub, abs_neg, abs_one] at hclose; norm_num at hclose
  -- `∫ x in Ioi 0, wPin (η(x)) * y.cutVv x = 0` via `filteredprepv6:compatibility`
  have hI_y : ∫ x in Ioi (0 : ℝ), wPin (innerC0 + P₀ * (x - 1)) * y.cutVv ν ρ χ T x = 0 := by
    have hF0_cont : Continuous (F 0) := by
      have : F 0 = familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α := funext hF_init
      rw [this]; exact hF0_adm.1.continuous
    have hT0_cont : Continuous (T 0) := by
      have : T 0 = familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α := funext hT_init
      rw [this]; exact hT0_adm.1.continuous
    have hχ_cont : Continuous (fun x => χ (y.lam ρ * x)) :=
      hχ.1.continuous.comp (continuous_const.mul continuous_id)
    have hcu_cont : Continuous (y.cutVu ν ρ χ F) :=
      hχ_cont.mul ((continuous_const.mul (hF0_cont.comp (continuous_const.mul continuous_id))).sub
        hode.2.1.continuous)
    have hcv_cont : Continuous (y.cutVv ν ρ χ T) :=
      hχ_cont.mul (((continuous_const.mul ((hT0_cont.comp (continuous_const.mul continuous_id)).sub
        continuous_const)).sub hode.2.2.continuous).add continuous_const)
    have hXi_pos : 0 < y.Xi ρ C.R := div_pos C.hR_pos (Real.exp_pos _)
    have hcu_zero : ∀ x ≥ 2 * y.Xi ρ C.R, y.cutVu ν ρ χ F x = 0 := fun x hx => by
      have hlam0 : 0 < y.lam ρ := Real.exp_pos _
      have hge : 2 * C.R ≤ |y.lam ρ * x| := by
        rw [abs_of_pos (mul_pos hlam0 (by linarith only [hx, hXi_pos]))]
        have h1 : y.lam ρ * (2 * y.Xi ρ C.R) = 2 * C.R := by unfold ChartState.Xi; field_simp [hlam0.ne']
        nlinarith only [hx, h1, hlam0]
      unfold ChartState.cutVu; rw [hχ.2.2.2.2 _ hge, zero_mul]
    have hcv_zero : ∀ x ≥ 2 * y.Xi ρ C.R, y.cutVv ν ρ χ T x = 0 := fun x hx => by
      have hlam0 : 0 < y.lam ρ := Real.exp_pos _
      have hge : 2 * C.R ≤ |y.lam ρ * x| := by
        rw [abs_of_pos (mul_pos hlam0 (by linarith only [hx, hXi_pos]))]
        have h1 : y.lam ρ * (2 * y.Xi ρ C.R) = 2 * C.R := by unfold ChartState.Xi; field_simp [hlam0.ne']
        nlinarith only [hx, h1, hlam0]
      unfold ChartState.cutVv; rw [hχ.2.2.2.2 _ hge, zero_mul]
    have hmu : MemLp (fun x => (y.cutVu ν ρ χ F x : ℂ)) 2 (ouMeasure a₀) :=
      memLp_ouMeasure_of_cont_zero_ge ha0 (by positivity) hcu_cont hcu_zero
    have hmv : MemLp (fun x => (y.cutVv ν ρ χ T x : ℂ)) 2 (ouMeasure a₀) :=
      memLp_ouMeasure_of_cont_zero_ge ha0 (by positivity) hcv_cont hcv_zero
    have hComp_y := (hComp_all β₀ hβ₀ hb_comp).2.2 y F T hβ rfl hmu hmv
    have hpinV0 : pinFnAt wPin ν β₀ (y.cutVu ν ρ χ F) (y.cutVv ν ρ χ T) = 0 :=
      (hComp_y.2.2.2 hG0).2.2.2.mp hpin0
    unfold pinFnAt pinRaw at hpinV0
    rw [div_eq_zero_iff] at hpinV0
    rcases hpinV0 with hraw0 | hden0
    · rw [mul_eq_zero] at hraw0
      exact hraw0.resolve_left (inv_ne_zero hd₀_ne)
    · exact absurd hden0 hdenom_ne
  -- `∫ x in Ioi 0, wPin (η(x)) * z.2 x = 0` via `rc9_admissible` part (f)
  have hI_z : ∫ x in Ioi (0 : ℝ), wPin (innerC0 + P₀ * (x - 1)) * z.2 x = 0 := by
    set Fconst := fun (_ : ℝ) X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X
    set Tconst := fun (_ : ℝ) X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X
    set k₀ := pinFnAt wPin ν β₀
      (y₀.remRu Φ.PF ρ χ Fconst Tconst hβ₀) (y₀.remRv Φ.PF ρ χ Fconst Tconst hβ₀)
    set y₀m : ChartState := ⟨β₀, K₀, h₀, k₀, 0⟩
    have hpin0_m : pinFnAt wPin ν β₀ (y₀m.cutVu ν ρ χ Fconst) (y₀m.cutVv ν ρ χ Tconst) = 0 := hAdm_pin0
    unfold pinFnAt pinRaw at hpin0_m
    rw [div_eq_zero_iff] at hpin0_m
    have hraw_m : ∫ x in Ioi (0 : ℝ), wPin (innerC0 + P₀ * (x - 1)) * y₀m.cutVv ν ρ χ Tconst x = 0 := by
      rcases hpin0_m with hraw0 | hden0
      · rw [mul_eq_zero] at hraw0; exact hraw0.resolve_left (inv_ne_zero hd₀_ne)
      · exact absurd hden0 hdenom_ne
    have hcongr : ∫ x in Ioi (0 : ℝ), wPin (innerC0 + P₀ * (x - 1)) * z.2 x =
        ∫ x in Ioi (0 : ℝ), wPin (innerC0 + P₀ * (x - 1)) * y₀m.cutVv ν ρ χ Tconst x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      by_cases hη : |innerC0 + P₀ * (x - 1)| ≤ 1
      · obtain ⟨hx_lo, hx_hi⟩ := hpin_in x hη
        have hlam0_pos : 0 < y₀m.lam ρ := Real.exp_pos _
        have hlam0_eq : y₀m.lam ρ = y₀.lam ρ := rfl
        have hX_nn : 0 ≤ y₀m.lam ρ * x := mul_nonneg hlam0_pos.le (by linarith only [hx_lo])
        have hX_le : |y₀m.lam ρ * x| ≤ C.R := by
          rw [abs_of_nonneg hX_nn, hlam0_eq]
          have := mul_le_mul hy0_lam_le (show x ≤ 4 by linarith only [hx_hi]) (by linarith only [hx_lo])
            (div_pos C.hR_pos (by norm_num)).le
          linarith only [this]
        have hχ1 : χ (y₀m.lam ρ * x) = 1 := hχ.2.2.2.1 _ hX_le
        have hratio : |y₀m.lam ρ * x| / y₀.lam ρ = x := by
          rw [abs_of_nonneg hX_nn, hlam0_eq,
            mul_div_cancel_left₀ x (show y₀.lam ρ ≠ 0 from (Real.exp_pos _).ne')]
        have hq0_pos : 0 < y₀m.q := div_pos hβ0 hK0
        have heq_v : y₀m.cutVv ν ρ χ Tconst x = z.2 x := by
          unfold ChartState.cutVv ChartState.rawZv Tconst familyT0
          dsimp only [y₀m]
          rw [hχ1, one_mul, hratio]
          unfold ChartState.yh ChartState.Wh initStateOfAlpha
          dsimp only [ChartState.q, ChartState.Theta]
          field_simp [hq0_pos.ne']; ring
        rw [heq_v]
      · push Not at hη
        rw [Φ.hwPin.2.1 _ hη.le, zero_mul, zero_mul]
    rw [hcongr, hraw_m]
  -- Step A: Coarse localization `P₀ * |δ| < η_small` by evaluating `y.cutVv` at `x₀ = 1 - innerC0 / P₀`
  have hPδ_small : P₀ * |δ| < η_small := by
    set x₀ : ℝ := 1 - innerC0 / P₀
    have hη_x0 : etaCoord P₀ x₀ = 0 := by
      unfold etaCoord x₀; field_simp [hP0.ne']; ring
    have hx0_in : 1 / 2 ≤ x₀ ∧ x₀ ≤ 2 := hpin_in x₀ (by rw [show innerC0 + P₀ * (x₀ - 1) = etaCoord P₀ x₀ from rfl, hη_x0, abs_zero]; norm_num)
    have hx0_strip : x₀ ∈ stripSet P₀ C.M :=
      ⟨by linarith only [hx0_in.1], by rw [hη_x0, abs_zero]; exact mul_nonneg (by linarith only [C.hKf, C.hKh, C.hKhg, C.hKin_gt_Kg, C.hM_gt_Kin]) hlogP_pos.le⟩
    have hv_x0_bd : |y.cutVv ν ρ χ T x₀| ≤ 2 * Δ₀ := hV_strip x₀ hx0_strip
    have hx0_mid : aEll β₀ (mZero canonK canonK' β₀ ν) < x₀ ∧ x₀ ≤ aR β₀ (mZero canonK canonK' β₀ ν) := by
      have h0 : innerC0 + Pstar (mZero canonK canonK' β₀ ν).2.2.2.1 * (x₀ - 1) = 0 := hη_x0
      have h1 := hHi.2.2 x₀ (by rw [h0, abs_zero]; norm_num)
      exact ⟨h1.1, h1.2.1⟩
    set L := Real.log (ν * P₀ ^ 2 / 2)
    have hW_x0 : |profW ν β₀ x₀ - (L - innerTheta 0)| ≤ ε_t / 32 := by
      have h1 : profW ν β₀ x₀ = asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x₀ := by
        unfold profW; rw [abs_of_nonneg (by linarith only [hx0_in.1])]
      have h2 := asmW_mid_close Fasm hx0_mid.1 hx0_mid.2
      rw [show innerC0 + Pstar (mZero canonK canonK' β₀ ν).2.2.2.1 * (x₀ - 1) = etaCoord P₀ x₀ from rfl, hη_x0] at h2
      rw [h1]; exact h2.trans h1031_epsZ
    have hrefWmax_hi : refWmax canonK canonK' ν β₀ - L ≤ 3 := by
      have hE : refWmax canonK canonK' ν β₀ ≤ Real.log (2 * P₀ ^ 2) := by
        have h1 := Real.log_le_log (Real.exp_pos _) hCF.hEmax
        rwa [Real.log_exp] at h1
      have hdiff : Real.log (2 * P₀ ^ 2) - L = Real.log (4 / ν) := by
        dsimp only [L]
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; field_simp [hν0.ne', hP0.ne']; ring
      have hlog4 : Real.log (4 / ν) ≤ 3 := by
        have h1 : 4 / ν ≤ 8 := by rw [div_le_iff₀ hν0]; linarith only [hν_half]
        have h2 : (8 : ℝ) ≤ Real.exp 3 := by
          have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num) 4
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith only [this]
        calc Real.log (4 / ν) ≤ Real.log (Real.exp 3) := Real.log_le_log (by positivity) (h1.trans h2)
          _ = 3 := Real.log_exp 3
      linarith only [hE, hdiff, hlog4]
    have hrefWmax_lo : L - 2 ≤ refWmax canonK canonK' ν β₀ := by
      have h0 : profW ν β₀ x₀ ≤ refWmax canonK canonK' ν β₀ := by
        have := hCF.hd0 x₀; change 0 ≤ refWmax canonK canonK' ν β₀ - profW ν β₀ x₀ at this; linarith only [this]
      have h1 := (abs_le.mp hW_x0).1
      have hε100 : ε_t ≤ 1 / 100 := min_le_left _ _
      rw [innerTheta_zero] at h1
      linarith only [h0, h1, hε100]
    set ξ : ℝ := Real.exp δ * x₀
    have hξ_pos : 0 < ξ := mul_pos (Real.exp_pos δ) (by linarith only [hx0_in.1])
    have hξ_le4 : ξ ≤ 4 := by
      have hexp : Real.exp δ ≤ 2 := by
        have h1 := Real.abs_exp_sub_one_le (show |δ| ≤ 1 by linarith only [hδ_le16])
        linarith only [(abs_le.mp h1).2, hδ_le16]
      nlinarith only [hexp, hx0_in.2, Real.exp_pos δ]
    have hv_eq_x0 : y.cutVv ν ρ χ T x₀ = (profW ν β₀ ξ - profW ν β₀ x₀) + 2 * δ + z.2 ξ :=
      hcutVv_eq x₀ ⟨by linarith only [hx0_in.1], by linarith only [hx0_in.2]⟩
    -- `0 ≤ refDepth ν β₀ t ≤ refWmax - profW ν β₀ t` for all `t ≥ 0`
    have hW_bdd : BddAbove (profW ν β₀ '' Ici 0) := ⟨refWmax canonK canonK' ν β₀, by
      rintro _ ⟨t, _, rfl⟩; have := hCF.hd0 t
      change 0 ≤ refWmax canonK canonK' ν β₀ - profW ν β₀ t at this; linarith only [this]⟩
    have hsSup_le : sSup (profW ν β₀ '' Ici 0) ≤ refWmax canonK canonK' ν β₀ :=
      csSup_le (Set.Nonempty.image _ ⟨0, mem_Ici.mpr le_rfl⟩) (by
        rintro _ ⟨t, _, rfl⟩; have := hCF.hd0 t
        change 0 ≤ refWmax canonK canonK' ν β₀ - profW ν β₀ t at this; linarith only [this])
    have hrefDepth_nn : ∀ t ≥ 0, 0 ≤ refDepth ν β₀ t := fun t ht => by
      unfold refDepth; linarith only [le_csSup hW_bdd ⟨t, ht, rfl⟩]
    have hrefDepth_le : ∀ t ≥ 0, refDepth ν β₀ t ≤ refWmax canonK canonK' ν β₀ - profW ν β₀ t := fun t _ => by
      unfold refDepth; linarith only [hsSup_le]
    -- Helper: `|z.2 ξ|` bound in all regions
    have hz2_cold_or_strip : ∀ t ≥ 0, t ≤ cutPoint C.K P₀ →
        |z.2 t| ≤ epsStar * Δ₀ * (1 + refDepth ν β₀ t) := fun t ht0 ht_hi => by
      by_cases htc : t ≤ cutPoint (-C.K) P₀
      · exact (hAdm_cold t ⟨ht0, htc⟩).1
      · have hη_lo : -(C.K * Real.log P₀) ≤ etaCoord P₀ t := by
          have hlt : cutPoint (-C.K) P₀ < t := lt_of_not_ge htc
          unfold cutPoint at hlt; unfold etaCoord
          have h1 := (div_lt_iff₀ hP0).mp (show (-C.K * Real.log P₀ - innerC0) / P₀ < t - 1 by linarith only [hlt])
          linarith only [h1]
        have hη_hi : etaCoord P₀ t ≤ C.K * Real.log P₀ := by
          unfold cutPoint at ht_hi; unfold etaCoord
          have h1 := (le_div_iff₀ hP0).mp (show t - 1 ≤ (C.K * Real.log P₀ - innerC0) / P₀ by linarith only [ht_hi])
          linarith only [h1]
        have h1 : |z.2 t| ≤ epsStar * Δ₀ :=
          (le_add_of_nonneg_left (abs_nonneg _)).trans (hAdm_strip t ht0 (abs_le.mpr ⟨hη_lo, hη_hi⟩)).1
        have hd_nn : 0 ≤ refDepth ν β₀ t := hrefDepth_nn t ht0
        have heps0 : 0 ≤ epsStar * Δ₀ := (abs_nonneg _).trans h1
        nlinarith only [h1, hd_nn, heps0]
    -- Rule out Case 1: `ξ ≤ aEll`
    have hξ_gt_aEll : aEll β₀ (mZero canonK canonK' β₀ ν) < ξ := by
      by_contra hle
      push Not at hle
      set aE := aEll β₀ (mZero canonK canonK' β₀ ν)
      set t := aE + 1 / P₀
      have hZ_ge100 : 100 ≤ cutZ β₀ := by unfold cutZ; linarith only [hlogβ_ge20]
      have ht_gt : aE < t := by dsimp only [t]; linarith only [div_pos one_pos hP0]
      have hη_t : innerC0 + P₀ * (t - 1) = -cutZ β₀ + 1 := by
        have hηE : innerC0 + P₀ * (aE - 1) = -cutZ β₀ := Fasm.hηℓ
        dsimp only [t]
        have e : P₀ * (aE + 1 / P₀ - 1) = P₀ * (aE - 1) + 1 := by field_simp [hP0.ne']; ring
        linarith only [hηE, e]
      have ht_le_aR : t ≤ aR β₀ (mZero canonK canonK' β₀ ν) := by
        by_contra hgt; push Not at hgt
        have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hgt.le 1) hP0.le
        have hηR := Fasm.hηR
        change innerC0 + P₀ * (aR β₀ (mZero canonK canonK' β₀ ν) - 1) = cutZ β₀ at hηR
        linarith only [h1, hηR, hη_t, hZ_ge100]
      have ht_lt1 : t < 1 := by
        by_contra hge; push Not at hge
        have h1 : 0 ≤ P₀ * (t - 1) := mul_nonneg hP0.le (by linarith only [hge])
        linarith only [h1, hη_t, hc0_bd.1, hZ_ge100]
      have ht_pos : 0 < t := by linarith only [Fasm.hℓ0, ht_gt]
      have hθ_big : 200 ≤ innerTheta (-cutZ β₀ + 1) := by
        apply hη_bot
        have hl := Real.log_le_log (Real.exp_pos _) hb_th
        rw [Real.log_exp] at hl
        have h1 : (|η_bot| + 10) / 6 ≤ Real.log β₀ := (le_max_right _ _).trans hl
        unfold cutZ
        linarith only [h1, neg_abs_le η_bot]
      have hWt := asmW_mid_close Fasm ht_gt ht_le_aR
      change |asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) t -
          (L - innerTheta (innerC0 + P₀ * (t - 1)))| ≤ _ at hWt
      rw [hη_t] at hWt
      have hWt_le : profW ν β₀ t ≤ L - 199 := by
        have h1 : profW ν β₀ t = asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) t := by
          unfold profW; rw [abs_of_nonneg ht_pos.le]
        have h2 := (abs_le.mp (hWt.trans h1031_epsZ)).2
        have hε100 : ε_t ≤ 1 / 100 := min_le_left _ _
        linarith only [h1, h2, hθ_big, hε100]
      have hdt_ge : 197 ≤ refWmax canonK canonK' ν β₀ - profW ν β₀ t := by
        linarith only [hrefWmax_lo, hWt_le]
      have hsh_t := hCF.hshape t (abs_le.mpr ⟨by linarith only [ht_pos], ht_lt1.le⟩)
      rw [abs_of_nonneg ht_pos.le] at hsh_t
      have hdep_t : 187 ≤ depth a₀ 1 t := by
        have h2 : refWmax canonK canonK' ν β₀ - profW ν β₀ t ≤ depth a₀ 1 t + 10 := hsh_t.2
        linarith only [hdt_ge, h2]
      have hdep_ξ : 187 ≤ depth a₀ 1 ξ :=
        hdep_t.trans (depth_anti ha0.le hξ_pos.le (hle.trans ht_gt.le))
      have hξ_lt1 : ξ < 1 := lt_of_le_of_lt hle Fasm.hℓ1
      have hsh_ξ := hCF.hshape ξ (abs_le.mpr ⟨by linarith only [hξ_pos], hξ_lt1.le⟩)
      rw [abs_of_nonneg hξ_pos.le] at hsh_ξ
      have hdξ_ge : 174 ≤ refWmax canonK canonK' ν β₀ - profW ν β₀ ξ := by
        have h1 : depth a₀ 1 ξ - 13 ≤ refWmax canonK canonK' ν β₀ - profW ν β₀ ξ := hsh_ξ.1
        linarith only [hdep_ξ, h1]
      have hdx0_le : refWmax canonK canonK' ν β₀ - profW ν β₀ x₀ ≤ 5 := by
        have h1 := (abs_le.mp hW_x0).1
        rw [innerTheta_zero] at h1
        have hε100 : ε_t ≤ 1 / 100 := min_le_left _ _
        linarith only [hrefWmax_hi, h1, hε100]
      have hξ_le_xZ : ξ ≤ cutPoint C.K P₀ := by
        have h1 : (1 : ℝ) ≤ cutPoint C.K P₀ := by
          unfold cutPoint
          have hlogCK : 2 / C.K + 2 ≤ Real.log P₀ := by
            have h1 := Real.log_le_log (Real.exp_pos _) hb_CK; rw [Real.log_exp] at h1
            exact h1.trans (Real.log_le_log hβ0 hPβ)
          have hnum : 0 ≤ C.K * Real.log P₀ - innerC0 := by
            have hm := mul_le_mul_of_nonneg_left hlogCK hCK0.le
            have e : C.K * (2 / C.K + 2) = 2 + 2 * C.K := by field_simp [hCK0.ne']
            linarith only [hm, e, hc0_bd.2, hCK0]
          linarith only [div_nonneg hnum hP0.le]
        linarith only [hξ_lt1, h1]
      have hz2_bd : |z.2 ξ| ≤ (1 / 4) * (1 + (refWmax canonK canonK' ν β₀ - profW ν β₀ ξ)) := by
        have h1 := hz2_cold_or_strip ξ hξ_pos.le hξ_le_xZ
        have hε100 : ε_t ≤ 1 / 100 := min_le_left _ _
        have hd_le := hrefDepth_le ξ hξ_pos.le
        have hd_nn := hrefDepth_nn ξ hξ_pos.le
        have h1' : epsStar * Δ₀ * (1 + refDepth ν β₀ ξ) ≤
            (1 / 4) * (1 + (refWmax canonK canonK' ν β₀ - profW ν β₀ ξ)) :=
          mul_le_mul (by linarith only [heps_Δ_tiny, hε100]) (by linarith only [hd_le])
            (by linarith only [hd_nn]) (by norm_num)
        exact h1.trans h1'
      have hdiff_W : profW ν β₀ ξ - profW ν β₀ x₀ =
          (refWmax canonK canonK' ν β₀ - profW ν β₀ x₀) -
            (refWmax canonK canonK' ν β₀ - profW ν β₀ ξ) := by ring
      have hneg_v : -(y.cutVv ν ρ χ T x₀) ≥ 100 := by
        rw [hv_eq_x0, hdiff_W]
        have h1 := (abs_le.mp hz2_bd).2
        have h2 := (abs_le.mp hδ_le16).2
        linarith only [hdξ_ge, hdx0_le, h1, h2]
      have hε100 : ε_t ≤ 1 / 100 := min_le_left _ _
      linarith only [hneg_v, (abs_le.mp hv_x0_bd).1, hΔ_tiny, hε100]
    -- Rule out Case 2: `aR < ξ`
    have hξ_le_aR : ξ ≤ aR β₀ (mZero canonK canonK' β₀ ν) := by
      by_contra hgt
      push Not at hgt
      set aR0 := aR β₀ (mZero canonK canonK' β₀ ν)
      have haR_ge1 : 1 ≤ aR0 := Fasm.hR1
      -- MVT on `[aR0, ξ]` using `Fasm.hotw'` (`w'(t) ≥ -2 / t ≥ -2`)
      have hw'_eq : profW' ν β₀ = deriv (profW ν β₀) :=
        funext fun x => ((steady_even hSteady hν0 x).2.2.1.deriv).symm
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (profW ν β₀) hgt
        hode.2.2.continuous.continuousOn
        (fun x _ => (hode.2.2.differentiable (by simp) x).differentiableWithinAt)
      have hc_gt : aR0 < c := hc_mem.1
      have hc_gt1 : 1 < c := lt_of_le_of_lt haR_ge1 hc_gt
      have hderiv_lo : -2 ≤ deriv (profW ν β₀) c := by
        have h1 : deriv (profW ν β₀) c = asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) c := by
          rw [← hw'_eq]; unfold profW'; simp only [show 0 ≤ c by linarith only [hc_gt1], ↓reduceIte]
        rw [h1]
        have h2 : -(2 / c) ≤ asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) c := Fasm.hotw' c hc_gt
        have h3 : 2 / c ≤ 2 := by rw [div_le_iff₀ (by linarith only [hc_gt1])]; linarith only [hc_gt1]
        linarith only [h2, h3]
      have hξ_sub_aR : ξ - aR0 ≤ 1 / 8 := by
        have hexp_sub : Real.exp δ - 1 ≤ 2 * |δ| := by
          have := (abs_le.mp (Real.abs_exp_sub_one_le (show |δ| ≤ 1 by linarith only [hδ_le16]))).2
          linarith only [this]
        have hξ_sub1 : ξ - 1 = (Real.exp δ - 1) * x₀ - innerC0 / P₀ := by
          dsimp only [ξ, x₀]; ring
        have h1 : (Real.exp δ - 1) * x₀ ≤ 2 * |δ| * 2 := by
          by_cases h0 : 0 ≤ Real.exp δ - 1
          · exact mul_le_mul hexp_sub hx0_in.2 (by linarith only [hx0_in.1]) (by positivity)
          · push Not at h0
            have : (Real.exp δ - 1) * x₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0.le (by linarith only [hx0_in.1])
            linarith only [this, abs_nonneg δ]
        have h2 : |innerC0 / P₀| ≤ 1 / 16 := by
          rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0]; linarith only [habs_c0, hP8]
        have hε100 : ε_t ≤ 1 / 100 := min_le_left _ _
        linarith only [haR_ge1, hξ_sub1, h1, (abs_le.mp h2).1, hδ_bd, hε100]
      have hW_drop : -1 / 4 ≤ profW ν β₀ ξ - profW ν β₀ aR0 := by
        have h1 : (profW ν β₀ ξ - profW ν β₀ aR0) = deriv (profW ν β₀) c * (ξ - aR0) := by
          rw [hc_eq]; field_simp [(sub_pos.mpr hgt).ne']
        nlinarith only [h1, hderiv_lo, hξ_sub_aR, hgt]
      have hWaR_lo : L - 1 / 5 ≤ profW ν β₀ aR0 := by
        have h1 : profW ν β₀ aR0 = asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) aR0 := by
          unfold profW; rw [abs_of_nonneg (by linarith only [haR_ge1])]
        rw [h1, Fasm.hwR]
        have hA_le : hotA β₀ (mZero canonK canonK' β₀ ν).1 (mZero canonK canonK' β₀ ν).2.1 ≤ 1 / 100 := by
          have h1 := Fasm.hA.2
          have hβ3 : (600 : ℝ) ≤ β₀ ^ 3 := by
            have h10 : (10 : ℝ) ≤ β₀ := by linarith only [Real.add_one_le_exp (20 : ℝ), hb_e20]
            have hsq : (100 : ℝ) ≤ β₀ ^ 2 := by nlinarith only [h10]
            nlinarith only [h10, hsq]
          have h2 : 6 / β₀ ^ 3 ≤ 1 / 100 := by rw [div_le_div_iff₀ (pow_pos hβ0 3) (by norm_num)]; linarith only [hβ3]
          linarith only [h1, h2]
        have hlog_y1 : |Real.log (mZero canonK canonK' β₀ ν).1| ≤ 8 / 100 := by
          have hl := Fasm.hlam1
          have hl0 : 0 < (mZero canonK canonK' β₀ ν).1 := by linarith only [hl.1]
          have hlam := Fasm.hlam
          have hZ1 : 1 ≤ cutZ β₀ := by linarith only [Fasm.Z_ge]
          have h1 : |1 - (mZero canonK canonK' β₀ ν).1⁻¹| ≤ 2 * |(mZero canonK canonK' β₀ ν).1 - 1| := by
            have e : 1 - (mZero canonK canonK' β₀ ν).1⁻¹ = ((mZero canonK canonK' β₀ ν).1 - 1) / (mZero canonK canonK' β₀ ν).1 := by field_simp
            rw [e, abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
            nlinarith only [hl.1, abs_nonneg ((mZero canonK canonK' β₀ ν).1 - 1)]
          have h2 : |Real.log (mZero canonK canonK' β₀ ν).1| ≤ 2 * |(mZero canonK canonK' β₀ ν).1 - 1| := by
            rw [abs_le]; constructor
            · linarith only [Real.one_sub_inv_le_log_of_pos hl0, neg_abs_le (1 - (mZero canonK canonK' β₀ ν).1⁻¹), h1]
            · linarith only [Real.log_le_sub_one_of_pos hl0, le_abs_self ((mZero canonK canonK' β₀ ν).1 - 1), abs_nonneg ((mZero canonK canonK' β₀ ν).1 - 1)]
          have hε_le : 10 ^ 25 * asmEps canonK canonK' β₀ ν ≤ 1 / 1000 := by
            have h3 := Fasm.hsmall
            have h4 : (1 : ℝ) ≤ cutZ β₀ ^ 5 := one_le_pow₀ hZ1
            have h5 : 0 ≤ 10 ^ 25 * asmEps canonK canonK' β₀ ν := by linarith only [Fasm.hε0]
            nlinarith only [h3, h4, h5]
          linarith only [h2, hlam, hε_le]
        have hLeq : Real.log (ν * Pstar (mZero canonK canonK' β₀ ν).2.2.2.1 ^ 2 / 2) = L := rfl
        rw [hLeq]
        linarith only [hA_le, (abs_le.mp hlog_y1).1]
      have hz2_hot : |z.2 ξ| ≤ 1 / 16 := by
        have hε100 : ε_t ≤ 1 / 100 := min_le_left _ _
        by_cases hleZ : ξ ≤ cutPoint C.K P₀
        · have hη_lo : -(C.K * Real.log P₀) ≤ etaCoord P₀ ξ := by
            have h1 : 0 ≤ P₀ * (ξ - 1) := mul_nonneg hP0.le (by linarith only [haR_ge1, hgt])
            unfold etaCoord
            have hlogCK : 2 / C.K + 2 ≤ Real.log P₀ := by
              have hl := Real.log_le_log (Real.exp_pos _) hb_CK; rw [Real.log_exp] at hl
              exact hl.trans (Real.log_le_log hβ0 hPβ)
            have hm := mul_le_mul_of_nonneg_left hlogCK hCK0.le
            have e : C.K * (2 / C.K + 2) = 2 + 2 * C.K := by field_simp [hCK0.ne']
            linarith only [h1, hc0_bd.1, hm, e, hCK0]
          have hη_hi : etaCoord P₀ ξ ≤ C.K * Real.log P₀ := by
            unfold cutPoint at hleZ; unfold etaCoord
            have h1 := (le_div_iff₀ hP0).mp (show ξ - 1 ≤ (C.K * Real.log P₀ - innerC0) / P₀ by linarith only [hleZ])
            linarith only [h1]
          have h1 := (le_add_of_nonneg_left (abs_nonneg _)).trans
            (hAdm_strip ξ hξ_pos.le (abs_le.mpr ⟨hη_lo, hη_hi⟩)).1
          linarith only [h1, heps_Δ_tiny, hε100]
        · have h1 := (hAdm_hotT ξ (le_of_not_ge hleZ)).1
          linarith only [h1, hNadm_eps_Δ, hε100]
      have hWx0_hi : profW ν β₀ x₀ ≤ L - 1 + 1 / 100 := by
        have h1 := (abs_le.mp hW_x0).2
        rw [innerTheta_zero] at h1
        have hε100 : ε_t ≤ 1 / 100 := min_le_left _ _
        linarith only [h1, hε100]
      have hpos_v : 1 / 10 ≤ y.cutVv ν ρ χ T x₀ := by
        rw [hv_eq_x0]
        have h1 := (abs_le.mp hz2_hot).1
        have h2 := (abs_le.mp hδ_le16).1
        linarith only [hW_drop, hWaR_lo, hWx0_hi, h1, h2]
      have hε100 : ε_t ≤ 1 / 100 := min_le_left _ _
      linarith only [hpos_v, (abs_le.mp hv_x0_bd).2, hΔ_tiny, hε100]
    -- Case 3: `aEll < ξ ≤ aR` ⇒ `|innerTheta (etaCoord P₀ ξ) - innerTheta 0| < m_θ` ⇒ `P₀ |δ| < η_small`
    have hW_ξ : |profW ν β₀ ξ - (L - innerTheta (etaCoord P₀ ξ))| ≤ ε_t / 32 := by
      have h1 : profW ν β₀ ξ = asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) ξ := by
        unfold profW; rw [abs_of_nonneg hξ_pos.le]
      have h2 := asmW_mid_close Fasm hξ_gt_aEll hξ_le_aR
      rw [h1]; exact h2.trans h1031_epsZ
    have hθ_diff_W : |(profW ν β₀ ξ - profW ν β₀ x₀) -
        (innerTheta 0 - innerTheta (etaCoord P₀ ξ))| ≤ ε_t / 16 := by
      have e : (profW ν β₀ ξ - profW ν β₀ x₀) - (innerTheta 0 - innerTheta (etaCoord P₀ ξ)) =
          (profW ν β₀ ξ - (L - innerTheta (etaCoord P₀ ξ))) -
            (profW ν β₀ x₀ - (L - innerTheta 0)) := by ring
      rw [e]; linarith only [abs_sub (profW ν β₀ ξ - (L - innerTheta (etaCoord P₀ ξ)))
        (profW ν β₀ x₀ - (L - innerTheta 0)), hW_ξ, hW_x0]
    have hz2_mid : |z.2 ξ| ≤ (ε_t / 8) * (7 + |innerTheta 0 - innerTheta (etaCoord P₀ ξ)|) := by
      by_cases hleZ : ξ ≤ cutPoint C.K P₀
      · have h1 := hz2_cold_or_strip ξ hξ_pos.le hleZ
        have hd_le : refDepth ν β₀ ξ ≤ 5 + |innerTheta 0 - innerTheta (etaCoord P₀ ξ)| := by
          have h0 := hrefDepth_le ξ hξ_pos.le
          have h2 := (abs_le.mp hW_ξ).1
          have hε100 : ε_t ≤ 1 / 100 := min_le_left _ _
          have h3 : innerTheta (etaCoord P₀ ξ) ≤ 1 + |innerTheta 0 - innerTheta (etaCoord P₀ ξ)| := by
            rw [← innerTheta_zero]
            linarith only [neg_abs_le (innerTheta 0 - innerTheta (etaCoord P₀ ξ))]
          linarith only [h0, hrefWmax_hi, h2, hε100, h3]
        have hd_nn := hrefDepth_nn ξ hξ_pos.le
        calc |z.2 ξ| ≤ epsStar * Δ₀ * (1 + refDepth ν β₀ ξ) := h1
          _ ≤ (ε_t / 8) * (7 + |innerTheta 0 - innerTheta (etaCoord P₀ ξ)|) :=
            mul_le_mul heps_Δ_tiny (by linarith only [hd_le])
              (by linarith only [hd_nn]) (by positivity)
      · have h1 := (hAdm_hotT ξ (le_of_not_ge hleZ)).1
        have h2 : (1 : ℝ) ≤ 7 + |innerTheta 0 - innerTheta (etaCoord P₀ ξ)| := by
          linarith only [abs_nonneg (innerTheta 0 - innerTheta (etaCoord P₀ ξ))]
        nlinarith only [h1, hNadm_eps_Δ, h2, hεt_pos]
    have hθ_small : |innerTheta 0 - innerTheta (etaCoord P₀ ξ)| < m_θ := by
      have htri : |innerTheta 0 - innerTheta (etaCoord P₀ ξ)| ≤
          |y.cutVv ν ρ χ T x₀| + |(profW ν β₀ ξ - profW ν β₀ x₀) -
            (innerTheta 0 - innerTheta (etaCoord P₀ ξ))| + 2 * |δ| + |z.2 ξ| := by
        set A := y.cutVv ν ρ χ T x₀
        set B := (profW ν β₀ ξ - profW ν β₀ x₀) - (innerTheta 0 - innerTheta (etaCoord P₀ ξ))
        have e : innerTheta 0 - innerTheta (etaCoord P₀ ξ) = A - B - 2 * δ - z.2 ξ := by
          rw [hv_eq_x0]; dsimp only [B]; ring
        rw [e]
        calc |A - B - 2 * δ - z.2 ξ|
            ≤ |A - B - 2 * δ| + |z.2 ξ| := abs_sub _ _
          _ ≤ (|A - B| + |2 * δ|) + |z.2 ξ| := add_le_add (abs_sub _ _) le_rfl
          _ ≤ ((|A| + |B|) + 2 * |δ|) + |z.2 ξ| := by
              rw [abs_mul, abs_two]; exact add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
          _ = |A| + |B| + 2 * |δ| + |z.2 ξ| := by ring
      have hε_mθ : ε_t ≤ m_θ / 32 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hε100 : ε_t ≤ 1 / 100 := min_le_left _ _
      have hcoef : (1 / 2 : ℝ) * |innerTheta 0 - innerTheta (etaCoord P₀ ξ)| ≤ 2 * ε_t := by
        have h1 : (ε_t / 8) * |innerTheta 0 - innerTheta (etaCoord P₀ ξ)| ≤
            (1 / 2) * |innerTheta 0 - innerTheta (etaCoord P₀ ξ)| :=
          mul_le_mul_of_nonneg_right (by linarith only [hε100]) (abs_nonneg _)
        have hdist : (ε_t / 8) * (7 + |innerTheta 0 - innerTheta (etaCoord P₀ ξ)|) =
            7 * ε_t / 8 + (ε_t / 8) * |innerTheta 0 - innerTheta (etaCoord P₀ ξ)| := by ring
        linarith only [htri, hv_x0_bd, hΔ_tiny, hθ_diff_W, hδ_bd, hz2_mid, hdist, h1, hεt_pos]
      linarith only [hcoef, hε_mθ, hmθ_pos]
    have hηξ_lt : |etaCoord P₀ ξ| < η_small / 4 := by
      rw [abs_lt]; constructor
      · by_contra hle; push Not at hle
        have h1 : innerTheta (-η_small / 4) ≤ innerTheta (etaCoord P₀ ξ) :=
          innerTheta_strictAnti.antitone (by linarith only [hle] : etaCoord P₀ ξ ≤ -η_small / 4)
        have h2 : m_θ ≤ innerTheta (-η_small / 4) - innerTheta 0 := min_le_left _ _
        have h3 : innerTheta (etaCoord P₀ ξ) - innerTheta 0 ≤ |innerTheta 0 - innerTheta (etaCoord P₀ ξ)| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith only [h1, h2, h3, hθ_small]
      · by_contra hge; push Not at hge
        have h1 : innerTheta (etaCoord P₀ ξ) ≤ innerTheta (η_small / 4) :=
          innerTheta_strictAnti.antitone hge
        have h2 : m_θ ≤ innerTheta 0 - innerTheta (η_small / 4) := min_le_right _ _
        have h3 : innerTheta 0 - innerTheta (etaCoord P₀ ξ) ≤ |innerTheta 0 - innerTheta (etaCoord P₀ ξ)| :=
          le_abs_self _
        linarith only [h1, h2, h3, hθ_small]
    have hηξ_eq : etaCoord P₀ ξ = P₀ * (Real.exp δ - 1) * x₀ := by
      unfold etaCoord; dsimp only [ξ]
      have e : innerC0 + P₀ * (Real.exp δ * x₀ - 1) =
          (innerC0 + P₀ * (x₀ - 1)) + P₀ * (Real.exp δ - 1) * x₀ := by ring
      rw [e, show innerC0 + P₀ * (x₀ - 1) = etaCoord P₀ x₀ from rfl, hη_x0, zero_add]
    have hlo : P₀ * |δ| / 4 ≤ |etaCoord P₀ ξ| := by
      rw [hηξ_eq, abs_mul, abs_mul, abs_of_pos hP0, abs_of_pos (show 0 < x₀ by linarith only [hx0_in.1])]
      have h1 := half_abs_le_abs_exp_sub_one (by linarith only [hδ_le16] : |δ| ≤ 1 / 2)
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hP0.le) hx0_in.1 (by norm_num) (by positivity)
      linarith only [h2]
    linarith only [hlo, hηξ_lt]
  -- Step B: Contradict `δ ≠ 0` using MVT + `pin_slopes_abs_le_two` + `HighCoeffStated.pin_raw_close`
  by_contra hne
  have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hne
  set Vδ : ℝ → ℝ := fun x => -(y.cutVv ν ρ χ T x - z.2 x) / δ
  obtain ⟨hz2_cont, hz2_diff⟩ := familyZ_snd_cont_diff_pos Φ.PF C hβ₀ α hSteady hode.2.2
  have hT0_cont : Continuous (T 0) := by
    have : T 0 = familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α := funext hT_init
    rw [this]; exact hT0_adm.1.continuous
  have hcv_cont : Continuous (y.cutVv ν ρ χ T) :=
    (hχ.1.continuous.comp (continuous_const.mul continuous_id)).mul
      (((continuous_const.mul ((hT0_cont.comp (continuous_const.mul continuous_id)).sub
        continuous_const)).sub hode.2.2.continuous).add continuous_const)
  have hVδ_cont : Continuous Vδ := ((hcv_cont.sub hz2_cont).neg).div_const δ
  -- `∫ x in Ioi 0, wPin (η(x)) * Vδ x = 0`
  have hI_Vδ : ∫ x in Ioi (0 : ℝ), wPin (innerC0 + P₀ * (x - 1)) * Vδ x = 0 := by
    have hpos : ∀ x, |innerC0 + P₀ * (x - 1)| ≤ 1 → 0 < x := fun x hx => by
      linarith only [(hpin_in x hx).1]
    have hi_y : Integrable (fun x => wPin (innerC0 + P₀ * (x - 1)) * y.cutVv ν ρ χ T x) :=
      pin_prod_integrable hP0 Φ.hwPin.1.continuous Φ.hwPin.2.1 (fun x _ => hcv_cont.continuousAt)
    have hi_z : Integrable (fun x => wPin (innerC0 + P₀ * (x - 1)) * z.2 x) :=
      pin_prod_integrable hP0 Φ.hwPin.1.continuous Φ.hwPin.2.1 (fun x _ => hz2_cont.continuousAt)
    have hrew : (fun x => wPin (innerC0 + P₀ * (x - 1)) * Vδ x) =
        fun x => (-δ⁻¹) * (wPin (innerC0 + P₀ * (x - 1)) * y.cutVv ν ρ χ T x -
          wPin (innerC0 + P₀ * (x - 1)) * z.2 x) := by
      funext x; dsimp only [Vδ]; ring
    rw [pin_setIntegral_eq Φ.hwPin.2.1 hpos, hrew, integral_const_mul, integral_sub hi_y hi_z,
      ← pin_setIntegral_eq Φ.hwPin.2.1 hpos, ← pin_setIntegral_eq Φ.hwPin.2.1 hpos,
      hI_y, hI_z, sub_self, mul_zero]
  -- Pointwise approximation of `Vδ x` against `P₀ * deriv innerTheta (η(x))` on `|η(x)| ≤ 1`
  have hw'_eq : profW' ν β₀ = deriv (profW ν β₀) :=
    funext fun x => ((steady_even hSteady hν0 x).2.2.1.deriv).symm
  have hVδ_close : ∀ x, |innerC0 + P₀ * (x - 1)| ≤ 1 →
      |Vδ x - P₀ * deriv innerTheta (innerC0 + P₀ * (x - 1))| ≤
        (4 * η_small + 4 * ε_t) * P₀ := by
    intro x hη
    obtain ⟨hx_lo, hx_hi⟩ := hpin_in x hη
    have hx_pos : 0 < x := by linarith only [hx_lo]
    have hVδ_eq : Vδ x = -((profW ν β₀ (Real.exp δ * x) + 2 * δ - profW ν β₀ x) / δ) -
        (z.2 (Real.exp δ * x) - z.2 x) / δ := by
      dsimp only [Vδ]
      rw [hcutVv_eq x ⟨hx_pos.le, by linarith only [hx_hi]⟩]; ring
    -- Apply MVT to `g(t) = profW ν β₀ (e^t * x) + 2 t` and `h(t) = z.2 (e^t * x)` between `0` and `δ`
    have hmvt_between : ∀ {f f' : ℝ → ℝ},
        (∀ t, HasDerivAt f (f' t) t) →
        ∃ t : ℝ, |t| ≤ |δ| ∧ (f δ - f 0) / δ = f' t := by
      intro f f' hfd
      rcases lt_or_gt_of_ne hδ_ne with hneg | hpos
      · obtain ⟨t, ht_mem, ht_eq⟩ := exists_hasDerivAt_eq_slope f f' hneg
          (fun s _ => (hfd s).continuousAt.continuousWithinAt)
          (fun s _ => hfd s)
        refine ⟨t, abs_le.mpr ⟨by linarith only [ht_mem.1, abs_of_neg hneg],
          by linarith only [ht_mem.2, abs_of_neg hneg, hneg]⟩, ?_⟩
        have h1 : (f δ - f 0) / δ = (f 0 - f δ) / (0 - δ) := by field_simp [hδ_ne]; ring
        rw [h1, ht_eq]
      · obtain ⟨t, ht_mem, ht_eq⟩ := exists_hasDerivAt_eq_slope f f' hpos
          (fun s _ => (hfd s).continuousAt.continuousWithinAt)
          (fun s _ => hfd s)
        refine ⟨t, abs_le.mpr ⟨by linarith only [ht_mem.1, abs_of_pos hpos, hpos],
          by linarith only [ht_mem.2, abs_of_pos hpos]⟩, ?_⟩
        simpa only [sub_zero] using ht_eq.symm
    obtain ⟨t₁, ht₁_bd, ht₁_eq⟩ := hmvt_between
      (f := fun t => profW ν β₀ (Real.exp t * x) + 2 * t)
      (f' := fun t => Real.exp t * x * profW' ν β₀ (Real.exp t * x) + 2)
      (fun t => by
        have h1 : HasDerivAt (fun s => Real.exp s * x) (Real.exp t * x) t :=
          (Real.hasDerivAt_exp t).mul_const x
        have h2 : HasDerivAt (profW ν β₀) (profW' ν β₀ (Real.exp t * x)) (Real.exp t * x) := by
          rw [hw'_eq]; exact (hode.2.2.differentiable (by simp) _).hasDerivAt
        have h3 : HasDerivAt (fun s => 2 * s) 2 t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 : ℝ)
        refine ((h2.comp t h1).add h3).congr_deriv ?_; ring)
    obtain ⟨t₂, ht₂_bd, ht₂_eq⟩ := hmvt_between
      (f := fun t => z.2 (Real.exp t * x))
      (f' := fun t => Real.exp t * x * deriv z.2 (Real.exp t * x))
      (fun t => by
        have h1 : HasDerivAt (fun s => Real.exp s * x) (Real.exp t * x) t :=
          (Real.hasDerivAt_exp t).mul_const x
        have h2 : HasDerivAt z.2 (deriv z.2 (Real.exp t * x)) (Real.exp t * x) :=
          (hz2_diff (Real.exp t * x) (mul_pos (Real.exp_pos t) hx_pos)).hasDerivAt
        refine (h2.comp t h1).congr_deriv ?_; ring)
    simp only [Real.exp_zero, one_mul, mul_zero, add_zero] at ht₁_eq ht₂_eq
    -- Helper for any `t` with `|t| ≤ |δ|`: `η(e^t x)` is within `4 η_small` of `η(x)`, hence `|η(e^t x)| ≤ 2`
    have hmove : ∀ t : ℝ, |t| ≤ |δ| →
        let ξt := Real.exp t * x
        0 < ξt ∧ ξt ≤ 2 + 1 / 2 ∧
        |etaCoord P₀ ξt - etaCoord P₀ x| ≤ 4 * η_small ∧
        |etaCoord P₀ ξt| ≤ 2 ∧
        aEll β₀ (mZero canonK canonK' β₀ ν) < ξt ∧
        ξt ≤ aR β₀ (mZero canonK canonK' β₀ ν) ∧
        |ξt - 1| * P₀ ≤ 2 + |innerC0| := by
      intro t ht
      have hPt : P₀ * |t| ≤ η_small := (mul_le_mul_of_nonneg_left ht hP0.le).trans hPδ_small.le
      have ht1 : |t| ≤ 1 := ht.trans (by linarith only [hδ_le16])
      have hexp_t : |Real.exp t - 1| ≤ 2 * |t| := Real.abs_exp_sub_one_le ht1
      have hξt_pos : 0 < Real.exp t * x := mul_pos (Real.exp_pos t) hx_pos
      have hdiff_η : |etaCoord P₀ (Real.exp t * x) - etaCoord P₀ x| ≤ 4 * η_small := by
        have e : etaCoord P₀ (Real.exp t * x) - etaCoord P₀ x = P₀ * (Real.exp t - 1) * x := by
          unfold etaCoord; ring
        rw [e, abs_mul, abs_mul, abs_of_pos hP0, abs_of_pos hx_pos]
        have h1 : P₀ * |Real.exp t - 1| * x ≤ P₀ * (2 * |t|) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_t hP0.le) hx_hi hx_pos.le (by positivity)
        linarith only [h1, hPt]
      have hηt_le2 : |etaCoord P₀ (Real.exp t * x)| ≤ 2 := by
        have h1 := abs_add_le (etaCoord P₀ (Real.exp t * x) - etaCoord P₀ x) (etaCoord P₀ x)
        have e : (etaCoord P₀ (Real.exp t * x) - etaCoord P₀ x) + etaCoord P₀ x =
            etaCoord P₀ (Real.exp t * x) := by ring
        rw [e] at h1
        change |etaCoord P₀ x| ≤ 1 at hη
        linarith only [h1, hdiff_η, hη, hη_le16]
      have hξt_sub1 : |Real.exp t * x - 1| * P₀ ≤ 2 + |innerC0| := by
        have e : (Real.exp t * x - 1) * P₀ = etaCoord P₀ (Real.exp t * x) - innerC0 := by
          unfold etaCoord; ring
        rw [← abs_of_pos hP0, ← abs_mul, e]
        exact (abs_sub _ _).trans (by linarith only [hηt_le2])
      have hξt_le : Real.exp t * x ≤ 2 + 1 / 2 := by
        have h1 : |Real.exp t * x - 1| ≤ 1 := by
          have : |Real.exp t * x - 1| * P₀ ≤ 1 * P₀ := hξt_sub1.trans (by linarith only [habs_c0, hP8])
          exact le_of_mul_le_mul_right this hP0
        linarith only [(abs_le.mp h1).2]
      have hZ_gt2 : 2 < cutZ β₀ := by unfold cutZ; linarith only [hlogβ_ge20]
      have hgt_aEll : aEll β₀ (mZero canonK canonK' β₀ ν) < Real.exp t * x := by
        by_contra hle; push Not at hle
        have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hle 1) hP0.le
        have hηE := Fasm.hηℓ
        change innerC0 + P₀ * (aEll β₀ (mZero canonK canonK' β₀ ν) - 1) = -cutZ β₀ at hηE
        have h2 := (abs_le.mp hηt_le2).1
        unfold etaCoord at h2
        linarith only [h1, hηE, h2, hZ_gt2]
      have hle_aR : Real.exp t * x ≤ aR β₀ (mZero canonK canonK' β₀ ν) := by
        by_contra hgt; push Not at hgt
        have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hgt.le 1) hP0.le
        have hηR := Fasm.hηR
        change innerC0 + P₀ * (aR β₀ (mZero canonK canonK' β₀ ν) - 1) = cutZ β₀ at hηR
        have h2 := (abs_le.mp hηt_le2).2
        unfold etaCoord at h2
        linarith only [h1, hηR, h2, hZ_gt2]
      exact ⟨hξt_pos, hξt_le, hdiff_η, hηt_le2, hgt_aEll, hle_aR, hξt_sub1⟩
    obtain ⟨hξ1_pos, hξ1_le, hdiff_η1, hη1_le2, hξ1_gt, hξ1_leR, hξ1_sub1⟩ := hmove t₁ ht₁_bd
    obtain ⟨hξ2_pos, hξ2_le, _, hη2_le2, _, _, _⟩ := hmove t₂ ht₂_bd
    set ξ₁ := Real.exp t₁ * x
    set ξ₂ := Real.exp t₂ * x
    -- Piece 1: `|-(ξ₁ * profW'(ξ₁) + 2) - P₀ * deriv innerTheta (η(x))|`
    have hsl1 : |profW' ν β₀ ξ₁ / P₀ + deriv innerTheta (etaCoord P₀ ξ₁)| ≤ ε_t / 32 := by
      have hEq : profW' ν β₀ ξ₁ = asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) ξ₁ := by
        unfold profW'; simp only [hξ1_pos.le, ↓reduceIte]
      rw [hEq]
      exact (pin_slopes_abs_le_two Fasm Grel hξ1_gt hξ1_leR hη1_le2).trans hC2_epsZ
    have hpiece1 : |-(ξ₁ * profW' ν β₀ ξ₁ + 2) - P₀ * deriv innerTheta (etaCoord P₀ x)| ≤
        (4 * η_small + 2 * ε_t) * P₀ := by
      have h1 : |profW' ν β₀ ξ₁ + P₀ * deriv innerTheta (etaCoord P₀ ξ₁)| ≤ (ε_t / 32) * P₀ := by
        have e : profW' ν β₀ ξ₁ + P₀ * deriv innerTheta (etaCoord P₀ ξ₁) =
            P₀ * (profW' ν β₀ ξ₁ / P₀ + deriv innerTheta (etaCoord P₀ ξ₁)) := by field_simp [hP0.ne']
        rw [e, abs_mul, abs_of_pos hP0]
        linarith only [mul_le_mul_of_nonneg_left hsl1 hP0.le]
      have h2 : |deriv innerTheta (etaCoord P₀ ξ₁)| ≤ 1 := by
        rw [deriv_innerTheta_eq]; exact abs_fundY1_le_one _
      have h3 : |deriv innerTheta (etaCoord P₀ ξ₁) - deriv innerTheta (etaCoord P₀ x)| ≤ 4 * η_small :=
        (deriv_innerTheta_lip _ _).trans hdiff_η1
      have e : -(ξ₁ * profW' ν β₀ ξ₁ + 2) - P₀ * deriv innerTheta (etaCoord P₀ x) =
          -(ξ₁ * (profW' ν β₀ ξ₁ + P₀ * deriv innerTheta (etaCoord P₀ ξ₁))) +
            (ξ₁ - 1) * P₀ * deriv innerTheta (etaCoord P₀ ξ₁) +
            P₀ * (deriv innerTheta (etaCoord P₀ ξ₁) - deriv innerTheta (etaCoord P₀ x)) - 2 := by ring
      rw [e]
      have t1 : |-(ξ₁ * (profW' ν β₀ ξ₁ + P₀ * deriv innerTheta (etaCoord P₀ ξ₁)))| ≤
          3 * (ε_t / 32) * P₀ := by
        rw [abs_neg, abs_mul, abs_of_pos hξ1_pos]
        have hm := mul_le_mul (show ξ₁ ≤ 3 by linarith only [hξ1_le]) h1 (abs_nonneg _) (by norm_num)
        linarith only [hm]
      have t2 : |(ξ₁ - 1) * P₀ * deriv innerTheta (etaCoord P₀ ξ₁)| ≤ 2 + |innerC0| := by
        rw [abs_mul, abs_mul, abs_of_pos hP0]
        calc |ξ₁ - 1| * P₀ * |deriv innerTheta (etaCoord P₀ ξ₁)|
            ≤ (2 + |innerC0|) * 1 := mul_le_mul hξ1_sub1 h2 (abs_nonneg _) (by positivity)
          _ = 2 + |innerC0| := mul_one _
      have t3 : |P₀ * (deriv innerTheta (etaCoord P₀ ξ₁) - deriv innerTheta (etaCoord P₀ x))| ≤
          4 * η_small * P₀ := by
        rw [abs_mul, abs_of_pos hP0]
        linarith only [mul_le_mul_of_nonneg_left h3 hP0.le]
      have t4 : 4 + |innerC0| ≤ (ε_t / 32) * P₀ := by
        have := (div_le_iff₀ hP0).mp hinvP_bd
        linarith only [this]
      have b1 := abs_sub (-(ξ₁ * (profW' ν β₀ ξ₁ + P₀ * deriv innerTheta (etaCoord P₀ ξ₁))) +
          (ξ₁ - 1) * P₀ * deriv innerTheta (etaCoord P₀ ξ₁) +
          P₀ * (deriv innerTheta (etaCoord P₀ ξ₁) - deriv innerTheta (etaCoord P₀ x))) 2
      have b2 := abs_add_le (-(ξ₁ * (profW' ν β₀ ξ₁ + P₀ * deriv innerTheta (etaCoord P₀ ξ₁))) +
          (ξ₁ - 1) * P₀ * deriv innerTheta (etaCoord P₀ ξ₁))
          (P₀ * (deriv innerTheta (etaCoord P₀ ξ₁) - deriv innerTheta (etaCoord P₀ x)))
      have b3 := abs_add_le (-(ξ₁ * (profW' ν β₀ ξ₁ + P₀ * deriv innerTheta (etaCoord P₀ ξ₁))))
          ((ξ₁ - 1) * P₀ * deriv innerTheta (etaCoord P₀ ξ₁))
      rw [abs_two] at b1
      have hεP0 : 0 < ε_t * P₀ := mul_pos hεt_pos hP0
      linarith only [b1, b2, b3, t1, t2, t3, t4, hεP0]
    -- Piece 2: `|ξ₂ * deriv z.2 ξ₂| ≤ ε_t * P₀` via `rc9_admissible` (c)
    have hpiece2 : |ξ₂ * deriv z.2 ξ₂| ≤ ε_t * P₀ := by
      have hZ0_ge2 : 2 ≤ C.K * Real.log P₀ := by
        have hl := Real.log_le_log (Real.exp_pos _) hb_CK; rw [Real.log_exp] at hl
        have h1 : 2 / C.K + 2 ≤ Real.log P₀ := hl.trans (Real.log_le_log hβ0 hPβ)
        have hm := mul_le_mul_of_nonneg_left h1 hCK0.le
        have e : C.K * (2 / C.K + 2) = 2 + 2 * C.K := by field_simp [hCK0.ne']
        linarith only [hm, e, hCK0]
      have hdz2 : |deriv z.2 ξ₂| ≤ Nadm.eval a₀ * epsStar * P₀ * Δ₀ :=
        (le_add_of_nonneg_left (abs_nonneg _)).trans
          (hAdm_strip ξ₂ hξ2_pos.le (hη2_le2.trans hZ0_ge2)).2
      rw [abs_mul, abs_of_pos hξ2_pos]
      have h1 : ξ₂ * |deriv z.2 ξ₂| ≤ 3 * (Nadm.eval a₀ * epsStar * Δ₀ * P₀) := by
        have hm := mul_le_mul (show ξ₂ ≤ 3 by linarith only [hξ2_le]) hdz2 (abs_nonneg _) (by norm_num)
        linarith only [hm]
      have h2 := mul_le_mul_of_nonneg_right hNadm_eps_Δ hP0.le
      have hεP0 : 0 < ε_t * P₀ := mul_pos hεt_pos hP0
      linarith only [h1, h2, hεP0]
    -- Combine pieces 1 and 2
    rw [hVδ_eq, ht₁_eq, ht₂_eq]
    have e : -(ξ₁ * profW' ν β₀ ξ₁ + 2) - ξ₂ * deriv z.2 ξ₂ -
        P₀ * deriv innerTheta (innerC0 + P₀ * (x - 1)) =
        (-(ξ₁ * profW' ν β₀ ξ₁ + 2) - P₀ * deriv innerTheta (etaCoord P₀ x)) -
          ξ₂ * deriv z.2 ξ₂ := by unfold etaCoord; ring
    rw [e]
    have hεP0 : 0 < ε_t * P₀ := mul_pos hεt_pos hP0
    linarith only [abs_sub (-(ξ₁ * profW' ν β₀ ξ₁ + 2) - P₀ * deriv innerTheta (etaCoord P₀ x))
      (ξ₂ * deriv z.2 ξ₂), hpiece1, hpiece2, hεP0]
  -- Apply `HighCoeffStated.pin_raw_close` to `Vδ` and contradict `hI_Vδ = 0` vs `d₀ ≠ 0`!
  have hclose := @pin_raw_close wPin Vδ innerC0 P₀ ((4 * η_small + 4 * ε_t) * P₀)
    hP0 Φ.hwPin.1.continuous Φ.hwPin.2.1
    (fun x hx => by linarith only [(hpin_in x hx).1])
    (fun x _ => hVδ_cont.continuousAt)
    hVδ_close
  rw [hI_Vδ, zero_sub, abs_neg] at hclose
  have hrhs_le : (4 * η_small + 4 * ε_t) * P₀ * W1 / P₀ ≤ |d₀| / 2 := by
    have hsimp : (4 * η_small + 4 * ε_t) * P₀ * W1 / P₀ = W1 * (4 * η_small) + W1 * (4 * ε_t) := by
      field_simp [hP0.ne']
    rw [hsimp]
    have h1 : W1 * (4 * η_small) ≤ |d₀| / 4 := by
      have hm := mul_le_mul_of_nonneg_left hη_pin hd₀_pos.le
      have e : |d₀| * (|d₀|⁻¹ * W1 * (4 * η_small)) = W1 * (4 * η_small) := by
        field_simp [hd₀_pos.ne']
      linarith only [hm, e]
    have h2 : W1 * (4 * ε_t) ≤ |d₀| / 4 := by
      have hε_d : ε_t ≤ |d₀| / (16 * (W1 + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
      have hWpos : 0 < W1 + 1 := by linarith only [hW1_nn]
      have hm := mul_le_mul (show W1 ≤ W1 + 1 by linarith only) (mul_le_mul_of_nonneg_left hε_d (by norm_num : (0 : ℝ) ≤ 4))
        (by positivity) hWpos.le
      have e : (W1 + 1) * (4 * (|d₀| / (16 * (W1 + 1)))) = |d₀| / 4 := by
        field_simp [hWpos.ne']; ring
      linarith only [hm, e]
    linarith only [h1, h2]
  linarith only [hclose, hrhs_le, hd₀_pos]

end ThermoBlowup.Dyn.Final.C
