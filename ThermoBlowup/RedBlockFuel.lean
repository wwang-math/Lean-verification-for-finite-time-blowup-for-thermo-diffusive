/-
Copyright (c) 2026. All rights reserved.

# The fuel block of the low-annulus reduction (`lowv4:reduction`, Steps 2–3)

Limiting-profile facts: `ϑ(η) ≥ -η/2` on the cold side, `ϑ(η) ≤ ϑ(t)e^{-(η-t)/3}` on the hot
side, `u₋'(-Z) ≤ 2e^{-Z/2}`, `u₋(-Z) ≤ 1 + (2 + Z)e^{-Z/2}`, `R₀(η,t)w(t) ≤ (3√C₊ + 2)e^{-η/3}`
for `t ≤ η`, `η ≥ 0`. For a source `σ` supported in `J = [-Z, Z]` with `|σ| ≤ 2w|h|` the limiting
solution `W₀ = R₀σ` obeys `|W₀| ≤ 6(1 + Z)√C_ρ‖h‖` on `J` (`C_ρ = ∫V(1 + η₋)²`) and
`|W₀(η)| ≤ 2(3√C₊ + 2)e^{-η/3}√(2Z)‖h‖` beyond `Z` (`idealSol_bounds`).

Then the actual fuel solution in the inner variable is compared with `W₀` (`fuel_block`): the
inner potential `Q` satisfies `|Q - q|² ≤ ρRe Q` with `ρ = 4δ² + 576a²/P²` on `J` and
`ρ = 3Q_∞ + 6P²/a² + 54a²x²/P²` beyond, and `energy_compare_sup` gives an explicit pointwise
bound on `J`.
-/
import ThermoBlowup.RedFuelEta
import ThermoBlowup.RedBlockTools

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate

namespace ThermoBlowup

section Profile

/-- **The cold side** `ϑ(η) ≥ -η/2` for `η ≤ 0`. -/
lemma theta_cold_lower {η : ℝ} (hη : η ≤ 0) : -η / 2 ≤ innerTheta η := by
  have hanti : AntitoneOn (fun t => innerTheta t + t / 2) (Iic 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -absD t + 1 / 2) (convex_Iic 0)
      ?_ ?_ ?_
    · exact (continuous_innerTheta.add (continuous_id.div_const 2)).continuousOn
    · intro t _
      refine ((hasDerivAt_theta_absD t).add ((hasDerivAt_id t).div_const 2)).hasDerivWithinAt.congr_deriv ?_
      simp
    · intro t ht
      rw [interior_Iic] at ht
      linarith [half_le_absD (le_of_lt ht)]
  have := hanti (mem_Iic.mpr hη) (mem_Iic.mpr (le_refl (0:ℝ))) hη
  simp only at this
  linarith [innerTheta_pos 0]

/-- `(1 + t)e^{-t}` is nonincreasing on `[0, ∞)`. -/
lemma one_add_mul_exp_neg_anti {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (1 + t) * Real.exp (-t) ≤ (1 + s) * Real.exp (-s) := by
  have h1 : 1 + (t - s) ≤ Real.exp (t - s) := by linarith [Real.add_one_le_exp (t - s)]
  have h2 : 1 + t ≤ (1 + s) * Real.exp (t - s) := by
    have : 1 + t ≤ (1 + s) * (1 + (t - s)) := by nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  have e : Real.exp (-s) = Real.exp (t - s) * Real.exp (-t) := by rw [← Real.exp_add]; ring_nf
  rw [e]
  nlinarith [Real.exp_pos (-t), Real.exp_pos (t - s)]

/-- **The left Robin data of `u₋`**: `0 ≤ u₋'(-Z) ≤ 2e^{-Z/2}`, `u₋(-Z) ≤ 1 + (2 + Z)e^{-Z/2}`. -/
lemma uMinus_cold {Z : ℝ} (hZ : 2 ≤ Z) :
    0 ≤ uMinus' (-Z) ∧ uMinus' (-Z) ≤ 2 * Real.exp (-(Z / 2)) ∧
      uMinus (-Z) ≤ 1 + (2 + Z) * Real.exp (-(Z / 2)) := by
  have hθ := theta_cold_lower (η := -Z) (by linarith)
  set θ := innerTheta (-Z) with hθd
  have hθ1 : 1 ≤ θ := by linarith
  have hD := absD_le_one (-Z)
  have hD0 := absD_pos (-Z)
  have hDh := half_le_absD (x := -Z) (by linarith)
  have hsq : absD (-Z) ^ 2 = 1 - (1 + θ) * Real.exp (-θ) := by rw [absD_sq]; rfl
  have h1D : 1 - absD (-Z) ≤ (1 + θ) * Real.exp (-θ) := by nlinarith
  have hmono := one_add_mul_exp_neg_anti (s := Z / 2) (t := θ) (by linarith) (by linarith)
  have hw := uMinus_wronskian (-Z)
  obtain ⟨hu1, hu2⟩ := uMinus_bounds (-Z)
  refine ⟨uMinus'_nonneg _, ?_, ?_⟩
  · -- `u₋' = (1 - u₋|ϑ'|)/ϑ ≤ (1 - |ϑ'|)/ϑ ≤ (1 + ϑ)e^{-ϑ}/ϑ ≤ 2e^{-ϑ}`
    have hθ0 : 0 < θ := by linarith
    have e : uMinus' (-Z) * θ = 1 - uMinus (-Z) * absD (-Z) := by rw [hθd]; linarith
    have h2 : uMinus' (-Z) * θ ≤ 1 - absD (-Z) := by
      rw [e]; nlinarith
    have h3 : uMinus' (-Z) * θ ≤ (1 + θ) * Real.exp (-θ) := h2.trans h1D
    have h4 : (1 + θ) * Real.exp (-θ) ≤ 2 * θ * Real.exp (-θ) := by
      nlinarith [Real.exp_pos (-θ)]
    have h5 : uMinus' (-Z) ≤ 2 * Real.exp (-θ) := by
      have := h3.trans h4
      nlinarith [Real.exp_pos (-θ)]
    have h6 : Real.exp (-θ) ≤ Real.exp (-(Z / 2)) := Real.exp_le_exp.mpr (by linarith)
    linarith
  · -- `u₋ ≤ 1/|ϑ'| ≤ 1 + 2(1 - |ϑ'|)`
    have h2 : uMinus (-Z) * absD (-Z) ≤ 1 := hu2
    have h3 : uMinus (-Z) ≤ 1 + 2 * (1 - absD (-Z)) := by
      have h4 : uMinus (-Z) * absD (-Z) ≤ 1 := h2
      nlinarith
    have h5 : 2 * (1 - absD (-Z)) ≤ 2 * ((1 + Z / 2) * Real.exp (-(Z / 2))) := by linarith
    nlinarith

/-- **The hot decay** `ϑ(η) ≤ ϑ(t)e^{-(η - t)/3}` for `0 ≤ t ≤ η`. -/
lemma theta_hot_ratio {t η : ℝ} (ht : 0 ≤ t) (htη : t ≤ η) :
    innerTheta η ≤ innerTheta t * Real.exp (-((η - t) / 3)) := by
  have hanti : AntitoneOn (fun s => Real.log (innerTheta s) + s / 3) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => -absD s / innerTheta s + 1 / 3)
      (convex_Ici 0) ?_ ?_ ?_
    · exact ((continuous_innerTheta.continuousOn.log fun s _ => (innerTheta_pos s).ne').add
        (continuous_id.div_const 3).continuousOn)
    · intro s _
      refine (((hasDerivAt_theta_absD s).log (innerTheta_pos s).ne').add
        ((hasDerivAt_id s).div_const 3)).hasDerivWithinAt.congr_deriv ?_
      simp
    · intro s hs
      rw [interior_Ici] at hs
      have h1 := theta_le_absD (le_of_lt hs)
      have h2 := sqrt_two_mul_exp_half_le
      have hp := innerTheta_pos s
      have h3 : innerTheta s ≤ 3 * absD s := by
        calc innerTheta s ≤ √2 * Real.exp (1 / 2) * absD s := h1
          _ ≤ 3 * absD s := mul_le_mul_of_nonneg_right h2 (absD_pos s).le
      rw [div_add' _ _ _ hp.ne', div_nonpos_iff]
      right; constructor
      · linarith
      · exact hp.le
  have := hanti ht (le_trans ht htη) htη
  simp only at this
  have h1 : Real.log (innerTheta η) ≤ Real.log (innerTheta t) - (η - t) / 3 := by linarith
  calc innerTheta η = Real.exp (Real.log (innerTheta η)) := (Real.exp_log (innerTheta_pos η)).symm
    _ ≤ Real.exp (Real.log (innerTheta t) - (η - t) / 3) := Real.exp_le_exp.mpr h1
    _ = innerTheta t * Real.exp (-((η - t) / 3)) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (innerTheta_pos t)]

lemma uVec_le_one (t : ℝ) : uVec t ≤ 1 := by
  unfold uVec
  rw [Real.sqrt_le_one]
  have := thV_le t
  have : 1 / (2 * Real.exp 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Real.add_one_le_exp (1 : ℝ)]
  linarith

lemma uVec_le_hot {t : ℝ} (ht : 0 ≤ t) : uVec t ≤ Real.sqrt Cplus * Real.exp (-(t / 3)) := by
  unfold uVec
  have h1 : thV t ≤ Cplus * Real.exp (-(t / √2)) := by
    have := innerTheta_le_exp ht
    have hq := innerQ_le_half t
    have hq0 := innerQ_pos' t
    unfold thV
    have hθ := innerTheta_pos t
    nlinarith
  have h2 : Real.exp (-(t / √2)) ≤ Real.exp (-(t / 3)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hs : √2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have : t / (3 / 2) ≤ t / √2 := div_le_div_of_nonneg_left ht (by positivity) hs
    push_cast; linarith
  calc Real.sqrt (thV t) ≤ Real.sqrt (Cplus * Real.exp (-(t / 3)) ^ 2) :=
        Real.sqrt_le_sqrt (h1.trans (mul_le_mul_of_nonneg_left h2 Cplus_pos.le))
    _ = Real.sqrt Cplus * Real.exp (-(t / 3)) := by
        rw [Real.sqrt_mul Cplus_pos.le, Real.sqrt_sq (Real.exp_pos _).le]

/-- **The hot kernel bound** `R₀(η,t)w(t) ≤ (3√C₊ + 2)e^{-η/3}` for `t ≤ η`, `0 ≤ η`. -/
lemma R0_uVec_hot {η t : ℝ} (hη : 0 ≤ η) (ht : t ≤ η) :
    R0 η t * uVec t ≤ (3 * Real.sqrt Cplus + 2) * Real.exp (-(η / 3)) := by
  rw [R0_of_ge ht]
  have hC := Real.sqrt_nonneg Cplus
  rcases le_or_gt 0 t with ht0 | ht0
  · -- `u₋(t)ϑ(t) = R₀(t,t) ≤ 3`
    have h1 : uMinus t * innerTheta t ≤ 3 := by
      have := R0_le_rho t t
      rw [R0_of_le le_rfl, max_eq_right (by linarith)] at this
      linarith
    have h2 := theta_hot_ratio ht0 ht
    have h3 := uVec_le_hot ht0
    have hu := uMinus_pos t
    have hθt := innerTheta_pos t
    have e1 : Real.exp (-((η - t) / 3)) * Real.exp (-(t / 3)) = Real.exp (-(η / 3)) := by
      rw [← Real.exp_add]; ring_nf
    calc uMinus t * innerTheta η * uVec t
        ≤ uMinus t * (innerTheta t * Real.exp (-((η - t) / 3))) *
            (Real.sqrt Cplus * Real.exp (-(t / 3))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hu.le) h3 (by unfold uVec; positivity)
            (by positivity)
      _ = (uMinus t * innerTheta t) * Real.sqrt Cplus *
            (Real.exp (-((η - t) / 3)) * Real.exp (-(t / 3))) := by ring
      _ ≤ 3 * Real.sqrt Cplus * Real.exp (-(η / 3)) := by
          rw [e1]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hC) (Real.exp_pos _).le
      _ ≤ (3 * Real.sqrt Cplus + 2) * Real.exp (-(η / 3)) := by
          nlinarith [Real.exp_pos (-(η / 3))]
  · have hu : uMinus t ≤ 2 := by
      have h1 := uMinus_le t
      have h2 := half_le_absD (x := t) (le_of_lt ht0)
      have h3 : (absD t)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (absD_pos t) (by norm_num)]; linarith
      linarith
    have h2 := theta_hot_ratio (t := 0) le_rfl hη
    have h0 := innerTheta_le_one (le_refl (0 : ℝ))
    have hθη : innerTheta η ≤ Real.exp (-(η / 3)) := by
      have : innerTheta η ≤ innerTheta 0 * Real.exp (-((η - 0) / 3)) := h2
      simp only [sub_zero] at this
      nlinarith [Real.exp_pos (-(η / 3)), innerTheta_pos 0]
    have hw := uVec_le_one t
    have hw0 : 0 ≤ uVec t := by unfold uVec; positivity
    calc uMinus t * innerTheta η * uVec t ≤ 2 * Real.exp (-(η / 3)) * 1 :=
          mul_le_mul (mul_le_mul hu hθη (innerTheta_pos η).le (by norm_num)) hw hw0 (by positivity)
      _ ≤ (3 * Real.sqrt Cplus + 2) * Real.exp (-(η / 3)) := by
          nlinarith [Real.exp_pos (-(η / 3))]

/-- The fixed constant `C_ρ = ∫V(1 + η₋)²`. -/
noncomputable def Crho : ℝ := ∫ x, thV x * (1 + max (-x) 0) ^ 2

lemma Crho_nonneg : 0 ≤ Crho :=
  integral_nonneg fun x => mul_nonneg (thV_pos x).le (sq_nonneg _)

/-- **The limiting solution on a source supported in `J`**: on `J` and beyond `Z`. -/
theorem idealSol_bounds {Z : ℝ} {σ h : ℝ → ℂ} (hZ : 0 ≤ Z) (hσ : Continuous σ)
    (hsupp : ∀ t, t ∉ Icc (-Z) Z → σ t = 0) (hh : Continuous h)
    (hb : ∀ t ∈ Icc (-Z) Z, ‖σ t‖ ≤ 2 * uVec t * ‖h t‖) :
    (∀ η ∈ Icc (-Z) Z, ‖idealSol σ (-Z) Z η‖ ≤
      6 * (1 + Z) * Real.sqrt Crho * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2)) ∧
    (∀ η, Z ≤ η → ‖idealSol σ (-Z) Z η‖ ≤ 2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(η / 3)) *
      Real.sqrt (2 * Z) * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2)) := by
  have hZZ : -Z ≤ Z := by linarith
  have hrep : ∀ η, idealSol σ (-Z) Z η = ∫ t in (-Z)..Z, (R0 η t : ℂ) * σ t := by
    intro η
    rw [idealSol_eq_integral hsupp hZZ hσ]
    exact integral_eq_interval_of_supp hZZ fun t ht => by rw [hsupp t ht, mul_zero]
  have hR0c : ∀ η, Continuous fun t => R0 η t := continuous_R0_right
  have hwc : Continuous uVec := continuous_uVec
  set H := Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) with hH
  have hHc : ContinuousOn (fun t => ‖h t‖) (Icc (-Z) Z) := (continuous_norm.comp hh).continuousOn
  have hR0n : ∀ η t, ‖(R0 η t : ℂ)‖ = R0 η t := fun η t => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (R0_pos η t)]
  -- the basic estimate `|W₀(η)| ≤ 2∫R₀(η,t)w(t)|h(t)|`
  have hbasic : ∀ η, ‖idealSol σ (-Z) Z η‖ ≤ ∫ t in (-Z)..Z, 2 * (R0 η t * uVec t) * ‖h t‖ := by
    intro η
    rw [hrep]
    refine (norm_integral_le_of_le (f := σ) (k := fun t => (R0 η t : ℂ)) (g := fun t => R0 η t)
      hZZ ?_ ?_ ?_).trans ?_
    · intro t _; rw [hR0n]
    · exact ((Complex.continuous_ofReal.comp (hR0c η)).mul hσ).continuousOn
    · exact ((hR0c η).mul (continuous_norm.comp hσ)).continuousOn
    · refine intervalIntegral.integral_mono_on hZZ
        (((hR0c η).mul (continuous_norm.comp hσ)).continuousOn.intervalIntegrable_of_Icc hZZ)
        ((((continuous_const.mul ((hR0c η).mul hwc)).mul (continuous_norm.comp hh))).continuousOn.intervalIntegrable_of_Icc hZZ)
        fun t ht => ?_
      have := hb t ht
      have hR := R0_pos η t
      calc R0 η t * ‖σ t‖ ≤ R0 η t * (2 * uVec t * ‖h t‖) := mul_le_mul_of_nonneg_left this hR.le
        _ = 2 * (R0 η t * uVec t) * ‖h t‖ := by ring
  constructor
  · intro η hη
    have hρη : 1 + max (-η) 0 ≤ 1 + Z := by
      have : max (-η) 0 ≤ Z := max_le (by linarith [hη.1]) hZ
      linarith
    refine (hbasic η).trans ?_
    have hle : ∀ t ∈ Icc (-Z) Z, 2 * (R0 η t * uVec t) * ‖h t‖ ≤
        6 * (1 + Z) * ((uVec t * (1 + max (-t) 0)) * ‖h t‖) := by
      intro t _
      have h1 := R0_le_rho η t
      have hw0 : 0 ≤ uVec t := by unfold uVec; positivity
      have h2 : R0 η t * uVec t ≤ 3 * (1 + Z) * (1 + max (-t) 0) * uVec t := by
        apply mul_le_mul_of_nonneg_right _ hw0
        calc R0 η t ≤ 3 * (1 + max (-η) 0) * (1 + max (-t) 0) := h1
          _ ≤ 3 * (1 + Z) * (1 + max (-t) 0) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              linarith
      nlinarith [norm_nonneg (h t)]
    have hk : ContinuousOn (fun t => uVec t * (1 + max (-t) 0)) (Icc (-Z) Z) :=
      (hwc.mul (continuous_const.add (continuous_neg.max continuous_const))).continuousOn
    calc ∫ t in (-Z)..Z, 2 * (R0 η t * uVec t) * ‖h t‖
        ≤ ∫ t in (-Z)..Z, 6 * (1 + Z) * ((uVec t * (1 + max (-t) 0)) * ‖h t‖) :=
          intervalIntegral.integral_mono_on hZZ
            ((((continuous_const.mul ((hR0c η).mul hwc)).mul (continuous_norm.comp hh))).continuousOn.intervalIntegrable_of_Icc hZZ)
            ((continuousOn_const.mul (hk.mul hHc)).intervalIntegrable_of_Icc hZZ) hle
      _ = 6 * (1 + Z) * ∫ t in (-Z)..Z, (uVec t * (1 + max (-t) 0)) * ‖h t‖ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ 6 * (1 + Z) * (Real.sqrt (∫ t in (-Z)..Z, (uVec t * (1 + max (-t) 0)) ^ 2) * H) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := integral_mul_le_sqrt hZZ hk hHc
            (fun t _ => by unfold uVec; positivity) (fun t _ => norm_nonneg _)
          simpa [hH] using this
      _ ≤ 6 * (1 + Z) * (Real.sqrt Crho * H) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          apply Real.sqrt_le_sqrt
          have e : ∀ t, (uVec t * (1 + max (-t) 0)) ^ 2 = thV t * (1 + max (-t) 0) ^ 2 := by
            intro t; unfold uVec; rw [mul_pow, Real.sq_sqrt (thV_pos t).le]
          simp only [e]
          rw [intervalIntegral.integral_of_le hZZ]
          exact setIntegral_le_integral integrable_thV_rho
            (Eventually.of_forall fun t => mul_nonneg (thV_pos t).le (sq_nonneg _))
      _ = 6 * (1 + Z) * Real.sqrt Crho * H := by ring
  · intro η hη
    have hη0 : 0 ≤ η := le_trans hZ hη
    refine (hbasic η).trans ?_
    set Ch := 3 * Real.sqrt Cplus + 2 with hCh
    have hle : ∀ t ∈ Icc (-Z) Z, 2 * (R0 η t * uVec t) * ‖h t‖ ≤
        2 * Ch * Real.exp (-(η / 3)) * ‖h t‖ := by
      intro t ht
      have := R0_uVec_hot hη0 (le_trans ht.2 hη)
      nlinarith [norm_nonneg (h t)]
    calc ∫ t in (-Z)..Z, 2 * (R0 η t * uVec t) * ‖h t‖
        ≤ ∫ t in (-Z)..Z, 2 * Ch * Real.exp (-(η / 3)) * ‖h t‖ :=
          intervalIntegral.integral_mono_on hZZ
            ((((continuous_const.mul ((hR0c η).mul hwc)).mul (continuous_norm.comp hh))).continuousOn.intervalIntegrable_of_Icc hZZ)
            ((continuousOn_const.mul hHc).intervalIntegrable_of_Icc hZZ) hle
      _ = 2 * Ch * Real.exp (-(η / 3)) * ∫ t in (-Z)..Z, 1 * ‖h t‖ := by
          rw [← intervalIntegral.integral_const_mul]; simp
      _ ≤ 2 * Ch * Real.exp (-(η / 3)) * (Real.sqrt (∫ t in (-Z)..Z, (1 : ℝ) ^ 2) * H) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := integral_mul_le_sqrt hZZ continuousOn_const hHc (fun _ _ => zero_le_one)
            (fun t _ => norm_nonneg _)
          simpa [hH] using this
      _ = 2 * Ch * Real.exp (-(η / 3)) * Real.sqrt (2 * Z) * H := by
          simp only [one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one]
          ring_nf

end Profile

end ThermoBlowup

namespace ThermoBlowup

section FuelBlock

/-- `(1 + t)² ≤ 18e^{t/3}` for `t ≥ 0`. -/
lemma one_add_sq_le_exp {t : ℝ} (ht : 0 ≤ t) : (1 + t) ^ 2 ≤ 18 * Real.exp (t / 3) := by
  have := Real.quadratic_le_exp_of_nonneg (x := t / 3) (by positivity)
  nlinarith

/-- `x(η) ≤ (1 + |c₀|)(1 + η)` for `η ≥ 0`, `P ≥ 1`. -/
lemma xof_le_lin {P c₀ η : ℝ} (hP : 1 ≤ P) (hη : 0 ≤ η) : xof P c₀ η ≤ (1 + |c₀|) * (1 + η) := by
  unfold xof
  have hP0 : 0 < P := by linarith
  have h1 : (η - c₀) / P ≤ η + |c₀| := by
    rw [div_le_iff₀ hP0]
    have : η - c₀ ≤ η + |c₀| := by linarith [neg_abs_le c₀]
    nlinarith [abs_nonneg c₀]
  nlinarith [abs_nonneg c₀]

variable {a ν μ P c₀ : ℝ} {z : ℂ} {E : ℝ → ℝ}

/-- `Re Q = E/(νP²) + ((Re z - μ - a/2)/ν + a²x²/(4ν²))/P²`. -/
lemma fQ_re (η : ℝ) : (fQ a ν μ P c₀ z E η).re = E (xof P c₀ η) / (ν * P ^ 2) +
    ((z.re - μ - a / 2) / ν + a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2)) / P ^ 2 := by
  unfold fQ natQ
  rw [Complex.div_ofReal_re, Complex.add_re, Complex.div_ofReal_re, Complex.ofReal_re]
  have e : ((a : ℂ) / 2).re = a / 2 := by
    rw [show (a : ℂ) / 2 = ((a / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, e]
  ring

/-- `Q - q` split: `Q = E/(νP²) + A'`. -/
lemma fQ_sub_eq (η : ℝ) : fQ a ν μ P c₀ z E η - (innerQ η : ℂ) =
    ((E (xof P c₀ η) / (ν * P ^ 2) - innerQ η : ℝ) : ℂ) +
      ((z - μ - a / 2) / ν + ((a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2) : ℝ) : ℂ)) /
        ((P ^ 2 : ℝ) : ℂ) := by
  unfold fQ natQ
  push_cast
  ring

/-- `‖((z - μ - a/2)/ν + B)/P²‖ ≤ ((‖z‖ + μ + a/2)/ν + B)/P²`. -/
lemma norm_Aprime_le (hν : 0 < ν) (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hP : 0 < P) {B : ℝ} (hB : 0 ≤ B) :
    ‖((z - μ - a / 2) / ν + (B : ℂ)) / ((P ^ 2 : ℝ) : ℂ)‖ ≤ ((‖z‖ + μ + a / 2) / ν + B) / P ^ 2 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hν]
  gcongr
  calc ‖z - μ - a / 2‖ ≤ ‖z‖ + ‖(μ : ℂ)‖ + ‖((a / 2 : ℝ) : ℂ)‖ := by
        rw [show z - μ - (a : ℂ) / 2 = z - μ - ((a / 2 : ℝ) : ℂ) by push_cast; ring]
        have h1 := norm_sub_le (z - μ) ((a / 2 : ℝ) : ℂ)
        have h2 := norm_sub_le z (μ : ℂ)
        linarith
    _ = ‖z‖ + μ + a / 2 := by
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hμ, abs_of_nonneg (by linarith)]

/-- The source weight on `J`: `|(q_β - q) + A'|² ≤ (4δ² + 576t)(q_β + Re A')` when
`|q_β - q| ≤ δq`, `‖A'‖ ≤ 3t`, `Re A' ≥ t/32`. -/
lemma rho_J_bound {q δ qb t : ℝ} {A : ℂ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 2) (hqb : |qb - q| ≤ δ * q) (ht : 0 ≤ t) (hA : ‖A‖ ≤ 3 * t)
    (hAre : t / 32 ≤ A.re) :
    ‖((qb - q : ℝ) : ℂ) + A‖ ^ 2 ≤ (4 * δ ^ 2 + 576 * t) * (qb + A.re) := by
  have h1 : ‖((qb - q : ℝ) : ℂ) + A‖ ≤ δ * q + 3 * t := by
    refine (norm_add_le _ _).trans (add_le_add ?_ hA)
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hqb
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (δ * q + 3 * t) ^ 2 ≤ 2 * δ ^ 2 * q ^ 2 + 18 * t ^ 2 := by
    nlinarith [sq_nonneg (δ * q - 3 * t)]
  have h4 : (1 - δ) * q ≤ qb := by have := (abs_le.mp hqb).1; nlinarith
  have hδq : δ * q ≤ q / 2 := by nlinarith
  have h5 : q / 2 + t / 32 ≤ qb + A.re := by nlinarith
  have hqq : q ^ 2 ≤ q := by nlinarith
  have h6 : 2 * δ ^ 2 * q ^ 2 + 18 * t ^ 2 ≤ (4 * δ ^ 2 + 576 * t) * (q / 2 + t / 32) := by
    have k1 : 2 * δ ^ 2 * q ^ 2 ≤ 2 * δ ^ 2 * q := mul_le_mul_of_nonneg_left hqq (by positivity)
    have k2 : 0 ≤ δ ^ 2 * t := by positivity
    have k3 : 0 ≤ t * q := by positivity
    nlinarith
  have h7 : (4 * δ ^ 2 + 576 * t) * (q / 2 + t / 32) ≤ (4 * δ ^ 2 + 576 * t) * (qb + A.re) :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  linarith

/-- The source weight beyond `J`: `|(q_β - q) + A'|² ≤ (3Q_∞ + 6/v + 54w)(q_β + Re A')` when
`0 ≤ q_β ≤ Q_∞`, `‖A'‖ ≤ 3u`, `Re A' ≥ u/2`, `v/4 ≤ u ≤ w`. -/
lemma rho_out_bound {q qb Qinf u v w : ℝ} {A : ℂ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (hqb0 : 0 ≤ qb) (hqbQ : qb ≤ Qinf) (hv : 0 < v) (huv : v / 4 ≤ u) (huw : u ≤ w)
    (hA : ‖A‖ ≤ 3 * u) (hAre : u / 2 ≤ A.re) :
    ‖((qb - q : ℝ) : ℂ) + A‖ ^ 2 ≤ (3 * Qinf + 6 / v + 54 * w) * (qb + A.re) := by
  have hu0 : 0 ≤ u := by linarith
  have h1 : ‖((qb - q : ℝ) : ℂ) + A‖ ≤ qb + q + 3 * u := by
    refine (norm_add_le _ _).trans (add_le_add ?_ hA)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (qb + q + 3 * u) ^ 2 ≤ 3 * qb ^ 2 + 3 * q ^ 2 + 27 * u ^ 2 := by
    nlinarith [sq_nonneg (qb - q), sq_nonneg (qb - 3 * u), sq_nonneg (q - 3 * u)]
  set R := qb + A.re with hR
  have hR1 : qb + u / 2 ≤ R := by linarith
  have t1 : 3 * qb ^ 2 ≤ 3 * Qinf * R := by
    have : qb ^ 2 ≤ Qinf * qb := by nlinarith
    have : Qinf * qb ≤ Qinf * R := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have t2 : 3 * q ^ 2 ≤ 6 / v * R := by
    have k1 : 3 * q ^ 2 ≤ 3 / 4 := by nlinarith
    have k2 : 6 / v * (v / 8) = 3 / 4 := by field_simp; ring
    have k3 : v / 8 ≤ R := by linarith
    have k4 : 6 / v * (v / 8) ≤ 6 / v * R := mul_le_mul_of_nonneg_left k3 (by positivity)
    linarith
  have t3 : 27 * u ^ 2 ≤ 54 * w * R := by
    have k1 : 27 * u ^ 2 = 54 * u * (u / 2) := by ring
    have k2 : 54 * u * (u / 2) ≤ 54 * w * (u / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have k3 : 54 * w * (u / 2) ≤ 54 * w * R :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  calc _ ≤ 3 * qb ^ 2 + 3 * q ^ 2 + 27 * u ^ 2 := h2.trans h3
    _ ≤ 3 * Qinf * R + 6 / v * R + 54 * w * R := by linarith
    _ = _ := by ring

/-- The piecewise source weight `ρ` of the fuel comparison. -/
noncomputable def rhoF (a P c₀ Z δ Qinf : ℝ) (η : ℝ) : ℝ :=
  if η ≤ Z then 4 * δ ^ 2 + 576 * a ^ 2 / P ^ 2
  else 3 * Qinf + 6 * P ^ 2 / a ^ 2 + 54 * a ^ 2 * xof P c₀ η ^ 2 / P ^ 2

set_option maxHeartbeats 4000000 in
/-- **The fuel block** (Steps 2–3 of the transition reduction by energy): the actual fuel solution
in the inner variable, `W = Ke^{-ax²/(4ν)}u(x(η))`, stays close to the limiting solution
`W₀ = R₀σ` on `J = [-Z, Z]`, with an explicit bound. -/
theorem fuel_block {K Z δ κ₀ Qinf ch : ℝ} {Hc : ℂ} {u u₁ g h : ℝ → ℂ}
    (ha : 64 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hzre : -(a / 16) ≤ z.re) (hz : ‖z‖ ≤ a ^ 2 / 8) (hP : 1 ≤ P) (hK : 0 < K) (hZ : 21 ≤ Z)
    (hc₀ : |c₀| ≤ Z) (hZP : 4 * Z ≤ P)
    (hEc : Continuous E) (hE0 : ∀ x, 0 ≤ E x) (hQinf : 0 ≤ Qinf)
    (hEb : ∀ x, E x ≤ ν * P ^ 2 * Qinf) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hq : ∀ η ∈ Icc (-Z) Z, |E (xof P c₀ η) / (ν * P ^ 2) - innerQ η| ≤ δ * innerQ η)
    (hch : 0 < ch) (hmass : ∀ η ∈ Icc 20 (Z + 1), ch ≤ E (xof P c₀ η) / (ν * P ^ 2))
    (hu : ∀ x, 0 < x → HasDerivAt u (u₁ x) x)
    (hu₁ : ∀ x, 0 < x → HasDerivAt u₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * u₁ x +
      (z - μ + E x) * u x - g x)) x)
    (hu2 : IntegrableOn (fun x => ouW a x * ‖u x‖ ^ 2) (Ioi (xof P c₀ (-Z))))
    (hu12 : IntegrableOn (fun x => ouW a x * ‖u₁ x‖ ^ 2) (Ioi (xof P c₀ (-Z))))
    (hxu2 : IntegrableOn (fun x => ouW a x * ‖(x : ℂ) * u x‖ ^ 2) (Ioi (xof P c₀ (-Z))))
    (hrob : ‖u₁ (xof P c₀ (-Z)) - Hc * u (xof P c₀ (-Z))‖ ≤ κ₀ * ‖u (xof P c₀ (-Z))‖)
    (hκ₀ : 0 ≤ κ₀) (hHc : κ₀ + a * xof P c₀ (-Z) / (2 * ν) ≤ Hc.re)
    (hσc : Continuous (fσ a ν P c₀ K g))
    (hσs : ∀ t, t ∉ Icc (-Z) Z → fσ a ν P c₀ K g t = 0)
    (hσb : ∀ t ∈ Icc (-Z) Z, ‖fσ a ν P c₀ K g t‖ ≤ 2 * uVec t * ‖h t‖) (hhc : Continuous h) :
    ∀ η ∈ Icc (-Z) Z, ‖fW a ν P c₀ K u η - idealSol (fσ a ν P c₀ K g) (-Z) Z η‖ ≤
      ((Real.sqrt ch)⁻¹ + Real.sqrt (2 * Z + 1)) *
        (2 * ((‖Hc‖ / P + a / P + 2 * Real.exp (-(Z / 2)) + κ₀ / P) *
            (6 * (1 + Z) * Real.sqrt Crho * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2))) *
            ((Real.sqrt ch)⁻¹ + Real.sqrt (21 + Z)) +
          Real.sqrt ((4 * δ ^ 2 + 576 * a ^ 2 / P ^ 2) * (2 * Z) *
              (6 * (1 + Z) * Real.sqrt Crho * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2)) ^ 2 +
            (2 * (3 * Real.sqrt Cplus + 2) * Real.sqrt (2 * Z) *
                Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2)) ^ 2 *
              ((3 * Qinf + 6 * P ^ 2 / a ^ 2) * (3 / 2) * Real.exp (-(2 * Z / 3)) +
                2916 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(Z / 3))))) := by
  have ha0 : 0 < a := by linarith
  have hν : 0 < ν := by linarith
  have hP0 : 0 < P := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  set H := Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) with hHd
  set σ := fσ a ν P c₀ K g with hσd
  set W := fW a ν P c₀ K u with hWd
  set W₁ := fW₁ a ν P c₀ K u u₁ with hW₁d
  set Q := fQ a ν μ P c₀ z E with hQd
  set xc := xof P c₀ (-Z) with hxcd
  -- the position of `x(η)`
  have hxlow : ∀ η, -Z ≤ η → 1 / 2 ≤ xof P c₀ η := by
    intro η hη
    unfold xof
    have : -(P / 2) ≤ η - c₀ := by linarith [neg_abs_le c₀, le_abs_self c₀]
    have h2 : -(1 / 2 : ℝ) ≤ (η - c₀) / P := by rw [le_div_iff₀ hP0]; linarith
    linarith
  have hxJ : ∀ η, η ≤ Z → xof P c₀ η ≤ 3 / 2 := by
    intro η hη
    unfold xof
    have h2 : (η - c₀) / P ≤ 1 / 2 := by
      rw [div_le_iff₀ hP0]; linarith [neg_abs_le c₀, le_abs_self c₀]
    linarith
  have hxhot : ∀ η, Z ≤ η → 1 ≤ xof P c₀ η := by
    intro η hη
    unfold xof
    have : 0 ≤ (η - c₀) / P := div_nonneg (by linarith [le_abs_self c₀]) hP0.le
    linarith
  have hxc1 : xc ≤ 1 := by
    rw [hxcd]; unfold xof
    have : (-Z - c₀) / P ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [neg_abs_le c₀]) hP0.le
    linarith
  have hxc0 : 1 / 2 ≤ xc := hxlow (-Z) le_rfl
  -- the derivatives
  have hode : ∀ η ∈ Ici (-Z), HasDerivAt W (W₁ η) η ∧
      HasDerivAt W₁ (Q η * W η - σ η) η := by
    intro η hη
    have hx0 : 0 < xof P c₀ η := by linarith [hxlow η hη]
    exact fuel_eta_ode (K := K) (E := E) (g := g) hν hP0 (hu _ hx0) (hu₁ _ hx0)
  -- continuity of `Q`
  have hQcont : Continuous Q := by
    rw [hQd]; unfold fQ natQ xof
    have := hEc
    fun_prop
  -- `‖Q‖ ≤ Qinf + a² + a²x²`
  have hQn : ∀ η, ‖Q η‖ ≤ Qinf + a ^ 2 + a ^ 2 * xof P c₀ η ^ 2 := by
    intro η
    have e : Q η = ((E (xof P c₀ η) / (ν * P ^ 2) : ℝ) : ℂ) +
        ((z - μ - a / 2) / ν + ((a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2) : ℝ) : ℂ)) /
          ((P ^ 2 : ℝ) : ℂ) := by
      rw [hQd]; unfold fQ natQ; push_cast; ring
    rw [e]
    have hB0 : 0 ≤ a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2) := by positivity
    have h1 := norm_Aprime_le (z := z) hν hμ0 ha0.le hP0 hB0
    have hq0 : E (xof P c₀ η) / (ν * P ^ 2) ≤ Qinf := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [hEb (xof P c₀ η)]
    have hqn : ‖((E (xof P c₀ η) / (ν * P ^ 2) : ℝ) : ℂ)‖ ≤ Qinf := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := hE0 (xof P c₀ η); positivity)]
      exact hq0
    have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP
    have h2 : ((‖z‖ + μ + a / 2) / ν + a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2)) / P ^ 2 ≤
        a ^ 2 + a ^ 2 * xof P c₀ η ^ 2 := by
      have k1 : (‖z‖ + μ + a / 2) / ν ≤ a ^ 2 := by
        rw [div_le_iff₀ hν]; nlinarith
      have k2 : a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2) ≤ a ^ 2 * xof P c₀ η ^ 2 := by
        apply div_le_self (by positivity)
        nlinarith
      have k3 : 0 ≤ (‖z‖ + μ + a / 2) / ν + a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2) := by positivity
      calc _ ≤ ((‖z‖ + μ + a / 2) / ν + a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2)) / 1 :=
            div_le_div_of_nonneg_left k3 one_pos hP2
        _ ≤ a ^ 2 + a ^ 2 * xof P c₀ η ^ 2 := by rw [div_one]; linarith
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ Qinf + (a ^ 2 + a ^ 2 * xof P c₀ η ^ 2) := add_le_add hqn (h1.trans h2)
      _ = _ := by ring
  -- the real part
  have hQre : ∀ η, -Z ≤ η → E (xof P c₀ η) / (ν * P ^ 2) +
      (a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2) - (9 * a / 8 + 2)) / P ^ 2 ≤ (Q η).re := by
    intro η _
    rw [hQd, fQ_re]
    have h1 : -(9 * a / 8 + 2) ≤ (z.re - μ - a / 2) / ν := by
      rw [le_div_iff₀ hν]; nlinarith
    have : ((z.re - μ - a / 2) / ν + a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2)) / P ^ 2 ≥
        (a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2) - (9 * a / 8 + 2)) / P ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hBlow : ∀ η, -Z ≤ η → a ^ 2 / 16 ≤ a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2) := by
    intro η hη
    have hx := hxlow η hη
    rw [le_div_iff₀ (by positivity)]
    have k1 : 1 / 4 ≤ xof P c₀ η ^ 2 := by nlinarith
    have k2 : ν ^ 2 ≤ 1 := by nlinarith
    have k3 : a ^ 2 / 16 * (4 * ν ^ 2) ≤ a ^ 2 / 16 * 4 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have k4 : a ^ 2 * (1 / 4) ≤ a ^ 2 * xof P c₀ η ^ 2 := mul_le_mul_of_nonneg_left k1 (sq_nonneg a)
    linarith
  have hQpos : ∀ η ∈ Ioi (-Z), 0 < (Q η).re := by
    intro η hη
    have h1 := hQre η (le_of_lt hη)
    have h2 := hBlow η (le_of_lt hη)
    have h3 : 0 ≤ E (xof P c₀ η) / (ν * P ^ 2) := by have := hE0 (xof P c₀ η); positivity
    have h4 : 0 < (a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2) - (9 * a / 8 + 2)) / P ^ 2 := by
      apply div_pos _ (by positivity); nlinarith
    linarith
  have hQmass : ∀ η ∈ Icc 20 (Z + 1), ch ≤ (Q η).re := by
    intro η hη
    have hηZ : -Z ≤ η := by linarith [hη.1]
    have h1 := hQre η hηZ
    have h2 := hBlow η hηZ
    have h4 : 0 ≤ (a ^ 2 * xof P c₀ η ^ 2 / (4 * ν ^ 2) - (9 * a / 8 + 2)) / P ^ 2 := by
      apply div_nonneg _ (by positivity); nlinarith
    linarith [hmass η hη]
  -- the source weight
  set ρJ := 4 * δ ^ 2 + 576 * a ^ 2 / P ^ 2 with hρJ
  have hρ : ∀ η ∈ Ioi (-Z), ‖Q η - innerQ η‖ ^ 2 ≤ rhoF a P c₀ Z δ Qinf η * (Q η).re := by
    intro η hη
    have hηZ : -Z ≤ η := le_of_lt hη
    set x := xof P c₀ η with hx
    set qb := E x / (ν * P ^ 2) with hqb
    set B := a ^ 2 * x ^ 2 / (4 * ν ^ 2) with hB
    have hqb0 : 0 ≤ qb := by have := hE0 x; positivity
    have hqbQ : qb ≤ Qinf := by rw [div_le_iff₀ (by positivity)]; nlinarith [hEb x]
    have hq0 := innerQ_pos' η
    have hq1 := innerQ_le_half η
    have hsplit := fQ_sub_eq (a := a) (ν := ν) (μ := μ) (P := P) (c₀ := c₀) (z := z) (E := E) η
    rw [← hQd] at hsplit
    have hB0 : 0 ≤ B := by positivity
    have hA := norm_Aprime_le (z := z) hν hμ0 ha0.le hP0 hB0
    have hre := hQre η hηZ
    have hBl := hBlow η hηZ
    have hn0 : (‖z‖ + μ + a / 2) / ν ≤ a ^ 2 / 4 + a + 2 := by
      rw [div_le_iff₀ hν]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ a ^ 2 / 4 + a + 2)
        (by linarith : (0 : ℝ) ≤ ν - 1 / 2)]
    rw [hsplit]
    have hRe_eq : (Q η).re = qb + (((z - μ - a / 2) / ν + (B : ℂ)) / ((P ^ 2 : ℝ) : ℂ)).re := by
      have := congrArg Complex.re hsplit
      rw [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at this
      linarith
    have hAre : (B - (9 * a / 8 + 2)) / P ^ 2 ≤
        (((z - μ - a / 2) / ν + (B : ℂ)) / ((P ^ 2 : ℝ) : ℂ)).re := by
      have := hQre η hηZ
      rw [hRe_eq] at this
      linarith
    rw [hRe_eq]
    unfold rhoF
    split_ifs with hJ
    · -- on `J`
      have hxJ' := hxJ η hJ
      have hx0 := hxlow η hηZ
      have hB2 : B ≤ 9 * a ^ 2 / 4 := by
        rw [hB, div_le_iff₀ (by positivity)]
        have k1 : x ^ 2 ≤ 9 / 4 := by nlinarith
        have k2 : 1 / 4 ≤ ν ^ 2 := by nlinarith
        have k3 : a ^ 2 * x ^ 2 ≤ a ^ 2 * (9 / 4) := mul_le_mul_of_nonneg_left k1 (sq_nonneg a)
        have k4 : 9 * a ^ 2 / 4 * (1 / 4 * 4) ≤ 9 * a ^ 2 / 4 * (4 * ν ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      set t := a ^ 2 / P ^ 2 with ht
      have ht0 : 0 ≤ t := by positivity
      have hAn : ‖((z - μ - a / 2) / ν + (B : ℂ)) / ((P ^ 2 : ℝ) : ℂ)‖ ≤ 3 * t := by
        refine hA.trans ?_
        rw [ht, mul_div_assoc']
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : a ^ 2 / 4 + a + 2 ≤ 3 * a ^ 2 / 4 := by nlinarith
        linarith
      have hAre' : t / 32 ≤ (((z - μ - a / 2) / ν + (B : ℂ)) / ((P ^ 2 : ℝ) : ℂ)).re := by
        refine le_trans ?_ hAre
        rw [ht, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : a ^ 2 ≤ (B - (9 * a / 8 + 2)) * 32 := by nlinarith
        nlinarith [sq_nonneg P]
      have key := rho_J_bound hq0 hq1 hδ0 hδ (hq η ⟨hηZ, hJ⟩) ht0 hAn hAre'
      have e : 576 * t = 576 * a ^ 2 / P ^ 2 := by rw [ht]; ring
      rw [← e]
      exact key
    · -- beyond `J`
      push Not at hJ
      have hx1 := hxhot η (le_of_lt hJ)
      have hBa : a ^ 2 / 4 ≤ B := by
        rw [hB, le_div_iff₀ (by positivity)]
        have k1 : 1 ≤ x ^ 2 := by nlinarith
        have k2 : ν ^ 2 ≤ 1 := by nlinarith
        have k3 : a ^ 2 / 4 * (4 * ν ^ 2) ≤ a ^ 2 / 4 * 4 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have k4 : a ^ 2 * 1 ≤ a ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_left k1 (sq_nonneg a)
        linarith
      have hBw : B ≤ a ^ 2 * x ^ 2 := by
        rw [hB, div_le_iff₀ (by positivity)]
        have k2 : 1 ≤ 4 * ν ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left k2 (show 0 ≤ a ^ 2 * x ^ 2 by positivity)
        linarith
      set uu := B / P ^ 2 with huu
      have hAn : ‖((z - μ - a / 2) / ν + (B : ℂ)) / ((P ^ 2 : ℝ) : ℂ)‖ ≤ 3 * uu := by
        refine hA.trans ?_
        rw [huu, mul_div_assoc']
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : a ^ 2 / 4 + a + 2 ≤ 2 * B := by nlinarith
        linarith
      have hAre' : uu / 2 ≤ (((z - μ - a / 2) / ν + (B : ℂ)) / ((P ^ 2 : ℝ) : ℂ)).re := by
        refine le_trans ?_ hAre
        rw [huu, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hB4 : 0 ≤ B - (9 * a / 4 + 4) := by nlinarith
        have : 0 ≤ (B - (9 * a / 4 + 4)) * P ^ 2 := mul_nonneg hB4 (sq_nonneg P)
        nlinarith
      have hv : 0 < a ^ 2 / P ^ 2 := by positivity
      have huv : a ^ 2 / P ^ 2 / 4 ≤ uu := by
        rw [huu, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg P]
      have huw : uu ≤ a ^ 2 * x ^ 2 / P ^ 2 := div_le_div_of_nonneg_right hBw (by positivity)
      have key := rho_out_bound hq0 hq1 hqb0 hqbQ hv huv huw hAn hAre'
      have e1 : 6 / (a ^ 2 / P ^ 2) = 6 * P ^ 2 / a ^ 2 := by field_simp
      have e2 : 54 * (a ^ 2 * x ^ 2 / P ^ 2) = 54 * a ^ 2 * xof P c₀ η ^ 2 / P ^ 2 := by
        rw [hx]; ring
      rw [e1, e2] at key
      exact key
  -- the `L²` facts of `W`
  have hxc0' : 0 < xc := by linarith
  have huc : ContinuousOn u (Ioi xc) := fun x hx =>
    (hu x (lt_trans hxc0' hx)).continuousAt.continuousWithinAt
  have hu₁c : ContinuousOn u₁ (Ioi xc) := fun x hx =>
    (hu₁ x (lt_trans hxc0' hx)).continuousAt.continuousWithinAt
  obtain ⟨hW2, hW12, hxW2⟩ := fuel_eta_L2 (K := K) ha0.le hν hν2 hP0 huc hu₁c hu2 hu12 hxu2
  have hWc : ContinuousOn W (Ioi (-Z)) := fun η hη =>
    (hode η (mem_Ici.mpr (le_of_lt (mem_Ioi.mp hη)))).1.continuousAt.continuousWithinAt
  have hQW : IntegrableOn (fun η => ‖Q η‖ * ‖W η‖ ^ 2) (Ioi (-Z)) := by
    refine Integrable.mono' (hxW2.const_mul (Qinf + a ^ 2 + a ^ 2)) ?_ ?_
    · exact ((continuous_norm.comp hQcont).continuousOn.mul
        ((continuous_norm.comp_continuousOn hWc).pow 2)).aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun η _ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 := hQn η
      have h2 : Qinf + a ^ 2 + a ^ 2 * xof P c₀ η ^ 2 ≤
          (Qinf + a ^ 2 + a ^ 2) * (1 + xof P c₀ η ^ 2) := by
        have : 0 ≤ (Qinf + a ^ 2) * xof P c₀ η ^ 2 := by positivity
        nlinarith [sq_nonneg (xof P c₀ η)]
      have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg ‖W η‖)
      linarith
  -- the `L²` facts of `W₀`
  have hθ2s : ∀ η, Z ≤ η → innerTheta η ^ 2 ≤ Cplus ^ 2 * Real.exp (-(√2 * η)) := by
    intro η hη
    have hη0 : 0 ≤ η := le_trans hZ0 hη
    have h1 := innerTheta_le_exp hη0
    have h2 : innerTheta η ^ 2 ≤ (Cplus * Real.exp (-(η / √2))) ^ 2 :=
      pow_le_pow_left₀ (innerTheta_pos η).le h1 2
    have h3 : Real.exp (-(η / √2)) ^ 2 = Real.exp (-(√2 * η)) := by
      rw [← Real.exp_nat_mul]; congr 1
      have hs : (0 : ℝ) < √2 := by positivity
      field_simp
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      push_cast; nlinarith
    rw [mul_pow, h3] at h2
    exact h2
  have he1 : ∀ η, 0 ≤ η → Real.exp (-(√2 * η)) ≤ Real.exp (-η) := by
    intro η hη; apply Real.exp_le_exp.mpr
    have : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
    nlinarith
  have he2 : ∀ η, 0 ≤ η → Real.exp (η / 3) * Real.exp (-(√2 * η)) ≤ Real.exp (-η) := by
    intro η hη
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have : 4 / 3 ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith
  have hθ2 : ∀ η, Z ≤ η → (1 : ℝ) * innerTheta η ^ 2 ≤ Cplus ^ 2 * Real.exp (-η) := by
    intro η hη
    rw [one_mul]
    exact (hθ2s η hη).trans (mul_le_mul_of_nonneg_left (he1 η (le_trans hZ0 hη)) (sq_nonneg _))
  obtain ⟨hW02, hW012, -⟩ := idealSol_tail (ω := fun _ => (1 : ℝ)) (K₀ := Cplus ^ 2) hZ0 hσc hσs
    continuous_const (fun _ => zero_le_one) hθ2
  simp only [one_mul] at hW02 hW012
  have hxpoly : ∀ η, Z ≤ η → xof P c₀ η ^ 2 ≤ 18 * (1 + |c₀|) ^ 2 * Real.exp (η / 3) := by
    intro η hη
    have hη0 : 0 ≤ η := le_trans hZ0 hη
    have h1 := xof_le_lin (c₀ := c₀) hP hη0
    have h0 : 0 ≤ xof P c₀ η := by linarith [hxhot η hη]
    have h2 : xof P c₀ η ^ 2 ≤ ((1 + |c₀|) * (1 + η)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    have h3 := one_add_sq_le_exp hη0
    have h4 : ((1 + |c₀|) * (1 + η)) ^ 2 = (1 + |c₀|) ^ 2 * (1 + η) ^ 2 := by ring
    rw [h4] at h2
    have := mul_le_mul_of_nonneg_left h3 (sq_nonneg (1 + |c₀|))
    linarith
  obtain ⟨hQW0, -, -⟩ := idealSol_tail (ω := fun η => ‖Q η‖)
    (K₀ := Cplus ^ 2 * (Qinf + a ^ 2 + 18 * a ^ 2 * (1 + |c₀|) ^ 2)) hZ0 hσc hσs
    (continuous_norm.comp hQcont) (fun _ => norm_nonneg _) (by
      intro η hη
      have hη0 : 0 ≤ η := le_trans hZ0 hη
      have h1 := hQn η
      have h2 := hθ2s η hη
      have h3 := hxpoly η hη
      have h4 : ‖Q η‖ ≤ (Qinf + a ^ 2) + 18 * a ^ 2 * (1 + |c₀|) ^ 2 * Real.exp (η / 3) := by
        have := mul_le_mul_of_nonneg_left h3 (sq_nonneg a)
        linarith
      have h5 : ‖Q η‖ * innerTheta η ^ 2 ≤
          ((Qinf + a ^ 2) + 18 * a ^ 2 * (1 + |c₀|) ^ 2 * Real.exp (η / 3)) *
            (Cplus ^ 2 * Real.exp (-(√2 * η))) :=
        mul_le_mul h4 h2 (sq_nonneg _) (by positivity)
      have k1 := mul_le_mul_of_nonneg_left (he1 η hη0) (show 0 ≤ (Qinf + a ^ 2) * Cplus ^ 2 by positivity)
      have k2 := mul_le_mul_of_nonneg_left (he2 η hη0)
        (show 0 ≤ 18 * a ^ 2 * (1 + |c₀|) ^ 2 * Cplus ^ 2 by positivity)
      calc ‖Q η‖ * innerTheta η ^ 2 ≤ _ := h5
        _ = (Qinf + a ^ 2) * Cplus ^ 2 * Real.exp (-(√2 * η)) +
              18 * a ^ 2 * (1 + |c₀|) ^ 2 * Cplus ^ 2 * (Real.exp (η / 3) * Real.exp (-(√2 * η))) := by
            ring
        _ ≤ (Qinf + a ^ 2) * Cplus ^ 2 * Real.exp (-η) +
              18 * a ^ 2 * (1 + |c₀|) ^ 2 * Cplus ^ 2 * Real.exp (-η) := add_le_add k1 k2
        _ = _ := by ring)
  -- the bounds of `W₀`
  obtain ⟨hWJ, hWhot⟩ := idealSol_bounds (h := h) hZ0 hσc hσs hhc hσb
  set Wsup := 6 * (1 + Z) * Real.sqrt Crho * H with hWsup
  set Bh := 2 * (3 * Real.sqrt Cplus + 2) * Real.sqrt (2 * Z) * H with hBh
  have hBh0 : 0 ≤ Bh := by positivity
  -- the source energy `∫ρ|W₀|²`
  set ρo : ℝ → ℝ := fun η => 3 * Qinf + 6 * P ^ 2 / a ^ 2 + 54 * a ^ 2 * xof P c₀ η ^ 2 / P ^ 2
    with hρo
  have hρoc : Continuous ρo := by rw [hρo]; unfold xof; fun_prop
  have hW₀c : Continuous (idealSol σ (-Z) Z) := continuous_idealSol hσc
  set gtail : ℝ → ℝ := fun η => Bh ^ 2 * ((3 * Qinf + 6 * P ^ 2 / a ^ 2) * Real.exp (-(2 / 3) * η) +
    972 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(1 / 3) * η)) with hgtail
  have hgtail_int : IntegrableOn gtail (Ioi Z) := by
    rw [hgtail]
    exact (((integrableOn_exp_mul_Ioi (by norm_num : -(2 / 3 : ℝ) < 0) Z).const_mul _).add
      ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 3 : ℝ) < 0) Z).const_mul _)).const_mul _
  have hgtail_val : ∫ η in Ioi Z, gtail η = Bh ^ 2 *
      ((3 * Qinf + 6 * P ^ 2 / a ^ 2) * (3 / 2) * Real.exp (-(2 * Z / 3)) +
        2916 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(Z / 3))) := by
    rw [hgtail, integral_const_mul, integral_add
      ((integrableOn_exp_mul_Ioi (by norm_num : -(2 / 3 : ℝ) < 0) Z).const_mul _)
      ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 3 : ℝ) < 0) Z).const_mul _),
      integral_const_mul, integral_const_mul, integral_exp_mul_Ioi (by norm_num),
      integral_exp_mul_Ioi (by norm_num)]
    congr 1
    have e1 : -Real.exp (-(2 / 3) * Z) / -(2 / 3) = 3 / 2 * Real.exp (-(2 * Z / 3)) := by
      rw [show -(2 / 3) * Z = -(2 * Z / 3) by ring]; field_simp
    have e2 : -Real.exp (-(1 / 3) * Z) / -(1 / 3) = 3 * Real.exp (-(Z / 3)) := by
      rw [show -(1 / 3) * Z = -(Z / 3) by ring]; field_simp
    rw [e1, e2]; ring
  have htailpt : ∀ η ∈ Ioi Z, ρo η * ‖idealSol σ (-Z) Z η‖ ^ 2 ≤ gtail η := by
    intro η hη
    have hη' : Z ≤ η := le_of_lt hη
    have hη0 : 0 ≤ η := le_trans hZ0 hη'
    have h1 := hWhot η hη'
    have hW2b : ‖idealSol σ (-Z) Z η‖ ^ 2 ≤ Bh ^ 2 * Real.exp (-(2 / 3) * η) := by
      have h2 : ‖idealSol σ (-Z) Z η‖ ≤ Bh * Real.exp (-(η / 3)) := by
        rw [hBh]; linarith
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      rw [mul_pow, ← Real.exp_nat_mul] at h3
      have e : ((2 : ℕ) : ℝ) * -(η / 3) = -(2 / 3) * η := by push_cast; ring
      rw [e] at h3; exact h3
    have hρ0 : 0 ≤ ρo η := by rw [hρo]; positivity
    have hx2 := hxpoly η hη'
    have hρb : ρo η * Real.exp (-(2 / 3) * η) ≤ (3 * Qinf + 6 * P ^ 2 / a ^ 2) * Real.exp (-(2 / 3) * η) +
        972 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(1 / 3) * η) := by
      rw [hρo]
      have k1 : 54 * a ^ 2 * xof P c₀ η ^ 2 / P ^ 2 ≤
          54 * a ^ 2 * (18 * (1 + |c₀|) ^ 2 * Real.exp (η / 3)) / P ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hx2 (by positivity)
      have k2 : Real.exp (η / 3) * Real.exp (-(2 / 3) * η) = Real.exp (-(1 / 3) * η) := by
        rw [← Real.exp_add]; ring_nf
      have k3 := mul_le_mul_of_nonneg_right k1 (Real.exp_pos (-(2 / 3) * η)).le
      calc (3 * Qinf + 6 * P ^ 2 / a ^ 2 + 54 * a ^ 2 * xof P c₀ η ^ 2 / P ^ 2) *
            Real.exp (-(2 / 3) * η)
          = (3 * Qinf + 6 * P ^ 2 / a ^ 2) * Real.exp (-(2 / 3) * η) +
              54 * a ^ 2 * xof P c₀ η ^ 2 / P ^ 2 * Real.exp (-(2 / 3) * η) := by ring
        _ ≤ (3 * Qinf + 6 * P ^ 2 / a ^ 2) * Real.exp (-(2 / 3) * η) +
              54 * a ^ 2 * (18 * (1 + |c₀|) ^ 2 * Real.exp (η / 3)) / P ^ 2 *
                Real.exp (-(2 / 3) * η) := by linarith
        _ = (3 * Qinf + 6 * P ^ 2 / a ^ 2) * Real.exp (-(2 / 3) * η) +
              972 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) *
                (Real.exp (η / 3) * Real.exp (-(2 / 3) * η)) := by ring
        _ = _ := by rw [k2]
    calc ρo η * ‖idealSol σ (-Z) Z η‖ ^ 2 ≤ ρo η * (Bh ^ 2 * Real.exp (-(2 / 3) * η)) :=
          mul_le_mul_of_nonneg_left hW2b hρ0
      _ = Bh ^ 2 * (ρo η * Real.exp (-(2 / 3) * η)) := by ring
      _ ≤ gtail η := by rw [hgtail]; exact mul_le_mul_of_nonneg_left hρb (sq_nonneg _)
  have hsplit : Ioi (-Z) = Ioc (-Z) Z ∪ Ioi Z := by
    ext η; simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro h0; by_cases hz : η ≤ Z
      · exact Or.inl ⟨h0, hz⟩
      · exact Or.inr (not_le.mp hz)
    · rintro (h0 | h0)
      · exact h0.1
      · linarith
  have hdisj : Disjoint (Ioc (-Z) Z) (Ioi Z) := Set.disjoint_left.mpr fun η h1 h2 => by
    simp only [mem_Ioc, mem_Ioi] at h1 h2; linarith [h1.2]
  have hIoc : IntegrableOn (fun η => rhoF a P c₀ Z δ Qinf η * ‖idealSol σ (-Z) Z η‖ ^ 2) (Ioc (-Z) Z) := by
    have h0 : IntegrableOn (fun η => ρJ * ‖idealSol σ (-Z) Z η‖ ^ 2) (Ioc (-Z) Z) :=
      ((continuous_const.mul ((continuous_norm.comp hW₀c).pow 2)).continuousOn.integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    refine h0.congr_fun (fun η hη => ?_) measurableSet_Ioc
    unfold rhoF; rw [if_pos hη.2]
  have hIoi : IntegrableOn (fun η => rhoF a P c₀ Z δ Qinf η * ‖idealSol σ (-Z) Z η‖ ^ 2) (Ioi Z) := by
    have h0 : IntegrableOn (fun η => ρo η * ‖idealSol σ (-Z) Z η‖ ^ 2) (Ioi Z) := by
      refine Integrable.mono' hgtail_int ((hρoc.mul ((continuous_norm.comp hW₀c).pow 2)).aestronglyMeasurable) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun η hη => ?_)
      have hρ0 : 0 ≤ ρo η := by rw [hρo]; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hρ0 (sq_nonneg _))]
      exact htailpt η hη
    refine h0.congr_fun (fun η hη => ?_) measurableSet_Ioi
    unfold rhoF; rw [if_neg (not_le.mpr hη)]
  have hρW0 : IntegrableOn (fun η => rhoF a P c₀ Z δ Qinf η * ‖idealSol σ (-Z) Z η‖ ^ 2) (Ioi (-Z)) := by
    rw [hsplit]; exact hIoc.union hIoi
  have hρint : ∫ η in Ioi (-Z), rhoF a P c₀ Z δ Qinf η * ‖idealSol σ (-Z) Z η‖ ^ 2 ≤
      ρJ * (2 * Z) * Wsup ^ 2 + Bh ^ 2 *
        ((3 * Qinf + 6 * P ^ 2 / a ^ 2) * (3 / 2) * Real.exp (-(2 * Z / 3)) +
          2916 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(Z / 3))) := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hIoc hIoi]
    have hρJ0 : 0 ≤ ρJ := by rw [hρJ]; positivity
    have h1 : ∫ η in Ioc (-Z) Z, rhoF a P c₀ Z δ Qinf η * ‖idealSol σ (-Z) Z η‖ ^ 2 ≤
        ρJ * (2 * Z) * Wsup ^ 2 := by
      calc ∫ η in Ioc (-Z) Z, rhoF a P c₀ Z δ Qinf η * ‖idealSol σ (-Z) Z η‖ ^ 2
          ≤ ∫ η in Ioc (-Z) Z, ρJ * Wsup ^ 2 := by
            refine setIntegral_mono_on hIoc (integrableOn_const (by simp)) measurableSet_Ioc
              fun η hη => ?_
            unfold rhoF; rw [if_pos hη.2]
            have := hWJ η ⟨le_of_lt hη.1, hη.2⟩
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) this 2) hρJ0
        _ = ρJ * (2 * Z) * Wsup ^ 2 := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]; ring
    have h2 : ∫ η in Ioi Z, rhoF a P c₀ Z δ Qinf η * ‖idealSol σ (-Z) Z η‖ ^ 2 ≤
        ∫ η in Ioi Z, gtail η :=
      setIntegral_mono_on hIoi hgtail_int measurableSet_Ioi fun η hη => by
        unfold rhoF; rw [if_neg (not_le.mpr hη)]; exact htailpt η hη
    rw [hgtail_val] at h2
    linarith
  -- the Robin end
  have hnat0 := natW_pos a ν xc
  set θ : ℂ := (Hc - ((a * xc / (2 * ν) : ℝ) : ℂ)) / ((P : ℝ) : ℂ) with hθd
  set κ : ℂ := ((K / P * natW a ν xc : ℝ) : ℂ) * (u₁ xc - Hc * u xc) with hκd
  have hrobW : W₁ (-Z) = θ * W (-Z) + κ := by
    rw [hW₁d, hWd, hθd, hκd]
    unfold fW₁ fW
    rw [← hxcd]
    have hPC : ((P : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hP0.ne'
    push_cast
    field_simp
    ring
  have hκb : ‖κ‖ ≤ κ₀ / P * ‖W (-Z)‖ := by
    rw [hκd, hWd]
    unfold fW
    rw [← hxcd, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    calc K / P * natW a ν xc * ‖u₁ xc - Hc * u xc‖ ≤ K / P * natW a ν xc * (κ₀ * ‖u xc‖) :=
          mul_le_mul_of_nonneg_left hrob (by positivity)
      _ = κ₀ / P * (K * natW a ν xc * ‖u xc‖) := by ring
  have hθre : κ₀ / P ≤ θ.re := by
    rw [hθd, Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
    exact div_le_div_of_nonneg_right (by linarith) hP0.le
  -- the comparison
  have hcmp := energy_compare_sup (Q := Q) (σ := σ) (W := W) (W₁ := W₁) (ρ := rhoF a P c₀ Z δ Qinf)
    (h := 20) (ℓ := 1) (c := ch) (ε := κ₀ / P) (θ := θ) (κ := κ) hZ0 (by linarith) (by linarith)
    one_pos hch (by positivity) (fun η hη => (hode η hη).1) (fun η hη => (hode η hη).2) hσc hσs
    hQcont.continuousOn hW2 hW12 hQW hW02 hW012 hQW0 hQpos hQmass hρ hρW0 hrobW hκb hθre
  intro η hη
  refine (hcmp η hη).trans ?_
  -- the constants
  have hθn : ‖θ‖ ≤ ‖Hc‖ / P + a / P := by
    rw [hθd, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0, ← add_div]
    apply div_le_div_of_nonneg_right _ hP0.le
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨hu'0, hu'1, -⟩ := uMinus_cold (Z := Z) (by linarith)
  have hθ0 : |uMinus' (-Z) / uMinus (-Z)| ≤ 2 * Real.exp (-(Z / 2)) := by
    have hum := (uMinus_bounds (-Z)).1
    rw [abs_of_nonneg (div_nonneg hu'0 (by linarith)), div_le_iff₀ (by linarith)]
    nlinarith [Real.exp_pos (-(Z / 2))]
  have hW0m : ‖idealSol σ (-Z) Z (-Z)‖ ≤ Wsup := hWJ (-Z) ⟨le_rfl, by linarith⟩
  have hsq1 : Real.sqrt (1 * ch) = Real.sqrt ch := by rw [one_mul]
  have he21 : (20 : ℝ) + 1 - -Z = 21 + Z := by ring
  rw [hsq1, he21]
  have hT1 : 0 ≤ (Real.sqrt ch)⁻¹ + Real.sqrt (2 * Z + 1) := by positivity
  have hT2 : 0 ≤ (Real.sqrt ch)⁻¹ + Real.sqrt (21 + Z) := by positivity
  apply mul_le_mul_of_nonneg_left _ hT1
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ hT2
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul (by linarith) hW0m (norm_nonneg _) (by positivity)
  · exact Real.sqrt_le_sqrt hρint

end FuelBlock

end ThermoBlowup
