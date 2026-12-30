/-
# `Dẇ`: the spatial derivative of the parameter derivative of the temperature

For the constructed family, `∂_βw(x) = ∂_βw(0) + ∫_0^x ∂_βw'` (differentiation under the integral
in `w(x) = w(0) + ∫_0^x w'`, with the bounds of `∂_βw'` on a parameter ball from its formula
`flux_w_param_deriv`), and `x ↦ ẇ(x) = β∂_βw(x)` is differentiable on `(0, ∞)` with
`∂_xẇ = β∂_βw'`. Together with `fuel_dot_xderiv` this identifies `DṠ = x∂_xṠ` with the parameter
derivative of `DS = (xf', xw')` at fixed `x`, i.e. `Ḟ_a = -DṠ` for `F_a = (-xf', -xw' - 2)`.
-/
import ThermoBlowup.FuelDotX

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 16000000 in
/-- **`∂_βw(x) = ∂_βw(0) + ∫_0^x ∂_βw'`** for the constructed family. -/
theorem thermal_value_param (hF : ColdFamily K K') :
    ∃ β₁ > 0, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ x, 0 ≤ x →
      HasDerivAt (fun β => asmW K K' β ν (mZero K K' β ν) x)
        (deriv (fun β => asmW K K' β ν (mZero K K' β ν) 0) β₀ +
          ∫ s in (0 : ℝ)..x, deriv (fun β => asmW' K K' β ν (mZero K K' β ν) s) β₀) β₀ := by
  obtain ⟨βb, hβb, hB⟩ := fam_ball hF
  obtain ⟨βd, hβd, hD⟩ := flux_w_param_deriv hF
  obtain ⟨βp, hβp, hP⟩ := fam_point hF
  obtain ⟨β0, h0⟩ := param_functions hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  set β₁ := max (max (max βb βd) (max βp β0)) (max (max βZ βA) 1) with hβ₁def
  have hm1 := le_max_left (max (max βb βd) (max βp β0)) (max (max βZ βA) 1)
  have hm2 := le_max_right (max (max βb βd) (max βp β0)) (max (max βZ βA) 1)
  have h1b : βb ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1
  have h1d : βd ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1
  have h1p : βp ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1
  have h10 : β0 ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1
  have h1Z : βZ ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm2
  have h1A : βA ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm2
  have h11 : 1 ≤ β₁ := le_trans (le_max_right _ _) hm2
  refine ⟨2 * β₁, by linarith, fun β₀ hβ₀ ν hν x hx => ?_⟩
  have hβ₀0 : 0 < β₀ := by linarith
  have hδ : 0 < β₀ / 2 := by positivity
  have hball : ∀ β ∈ ball β₀ (β₀ / 2), β₁ ≤ β := by
    intro β hβ
    rw [mem_ball, Real.dist_eq, abs_lt] at hβ
    linarith
  obtain ⟨Amax, Rmax, Fmax, Mmax, KA', KM', KR', KF', hA0, hR0, hF0, hM0, hKA, hKM, hKR, hKF, hU⟩ :=
    hB β₀ (by linarith) ν hν x hx
  set KH := 2 * Amax + Rmax with hKH
  set KG := KA' * (x ^ 2 / 2) * KH + (2 * KA' + KR') with hKG
  set Ex := exp (Amax * x ^ 2) with hEx
  have hKH0 : 0 ≤ KH := by positivity
  have hKG0 : 0 ≤ KG := by positivity
  have hpt : ∀ β ∈ ball β₀ (β₀ / 2), ∀ s ∈ Icc 0 x,
      HasDerivAt (fun β => asmW' K K' β ν (mZero K K' β ν) s)
        (deriv (fun β => asmW' K K' β ν (mZero K K' β ν) s) β) β ∧
      |asmW' K K' β ν (mZero K K' β ν) s| ≤ Ex * x * KH ∧
      |deriv (fun β => asmW' K K' β ν (mZero K K' β ν) s) β| ≤
        KA' * (x ^ 2 / 2) * (Ex * x * KH) + Ex * x * KG := by
    intro β hβ s hs
    have hβ1 := hball β hβ
    obtain ⟨hA', hAn, hAle, hA'b, -, -, -, -, hR, -, -, -⟩ := hU β hβ
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrw, -⟩ := hP β (by linarith) ν hν
    have hDs := hD β (by linarith) ν hν s hs.1
    have hs2 : s ^ 2 / 2 ≤ x ^ 2 / 2 := by
      have := pow_le_pow_left₀ hs.1 hs.2 2; linarith
    have hE : exp (famA K K' ν β * s ^ 2 / 2) ≤ Ex := by
      rw [hEx]; apply exp_le_exp.mpr
      have h1 := mul_le_mul hAle hs2 (by positivity) hA0
      have h2 : 0 ≤ Amax * (x ^ 2 / 2) := by positivity
      have e : famA K K' ν β * s ^ 2 / 2 = famA K K' ν β * (s ^ 2 / 2) := by ring
      rw [e]; nlinarith
    have hwb : |asmW' K K' β ν (mZero K K' β ν) s| ≤ Ex * x * KH := by
      have hrep := hrw s hs.1
      have hw' : asmW' K K' β ν (mZero K K' β ν) s = exp (famA K K' ν β * s ^ 2 / 2) *
          ∫ t in (0 : ℝ)..s, gw (famA K K' ν β) t * (2 * famA K K' ν β - profR K K' ν β t) := by
        rw [← hrep, ← mul_assoc, mul_comm (exp _) (gw _ _), gw_mul_exp, one_mul]
      have hI : |∫ t in (0 : ℝ)..s, gw (famA K K' ν β) t *
          (2 * famA K K' ν β - profR K K' ν β t)| ≤ KH * x := by
        have h1 : ∀ t ∈ uIoc 0 s, ‖gw (famA K K' ν β) t *
            (2 * famA K K' ν β - profR K K' ν β t)‖ ≤ KH := by
          intro t ht
          rw [uIoc_of_le hs.1] at ht
          have htI : t ∈ Icc 0 x := ⟨ht.1.le, ht.2.trans hs.2⟩
          obtain ⟨-, hRn, hRle, -⟩ := hR t htI
          have hg0 := gw_pos (famA K K' ν β) t
          have hg1 : gw (famA K K' ν β) t ≤ 1 := by
            unfold gw; rw [Real.exp_le_one_iff]
            have : 0 ≤ famA K K' ν β * t ^ 2 := by positivity
            linarith
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg0]
          have h2 : |2 * famA K K' ν β - profR K K' ν β t| ≤ KH := by
            rw [hKH, abs_le]; constructor <;> linarith
          calc _ ≤ 1 * KH := mul_le_mul hg1 h2 (abs_nonneg _) zero_le_one
            _ = KH := one_mul _
        have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at h2
        exact h2.trans (mul_le_mul_of_nonneg_left hs.2 hKH0)
      rw [hw', abs_mul, abs_of_pos (exp_pos _)]
      calc _ ≤ Ex * (KH * x) := mul_le_mul hE hI (abs_nonneg _) (exp_pos _).le
        _ = Ex * x * KH := by ring
    refine ⟨hDs.differentiableAt.hasDerivAt, hwb, ?_⟩
    rw [hDs.deriv]
    have hI : |∫ t in (0 : ℝ)..s, gw (famA K K' ν β) t *
        (-(deriv (famA K K' ν) β * t ^ 2 / 2) * (2 * famA K K' ν β - profR K K' ν β t) +
          (2 * deriv (famA K K' ν) β - deriv (fun β => profR K K' ν β t) β))| ≤ KG * x := by
      have h1 : ∀ t ∈ uIoc 0 s, ‖gw (famA K K' ν β) t *
          (-(deriv (famA K K' ν) β * t ^ 2 / 2) * (2 * famA K K' ν β - profR K K' ν β t) +
            (2 * deriv (famA K K' ν) β - deriv (fun β => profR K K' ν β t) β))‖ ≤ KG := by
        intro t ht
        rw [uIoc_of_le hs.1] at ht
        have htI : t ∈ Icc 0 x := ⟨ht.1.le, ht.2.trans hs.2⟩
        obtain ⟨-, hRn, hRle, hR'b⟩ := hR t htI
        have hg0 := gw_pos (famA K K' ν β) t
        have hg1 : gw (famA K K' ν β) t ≤ 1 := by
          unfold gw; rw [Real.exp_le_one_iff]
          have : 0 ≤ famA K K' ν β * t ^ 2 := by positivity
          linarith
        have ht2 : t ^ 2 / 2 ≤ x ^ 2 / 2 := by
          have := pow_le_pow_left₀ ht.1.le (ht.2.trans hs.2) 2; linarith
        have hH : |2 * famA K K' ν β - profR K K' ν β t| ≤ KH := by
          rw [hKH, abs_le]; constructor <;> linarith
        have hT1 : |-(deriv (famA K K' ν) β * t ^ 2 / 2) * (2 * famA K K' ν β - profR K K' ν β t)| ≤
            KA' * (x ^ 2 / 2) * KH := by
          rw [abs_mul, abs_neg, show deriv (famA K K' ν) β * t ^ 2 / 2 =
            deriv (famA K K' ν) β * (t ^ 2 / 2) by ring, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2 / 2)]
          exact mul_le_mul (mul_le_mul hA'b ht2 (by positivity) hKA) hH
            (abs_nonneg _) (by positivity)
        have hT2 : |2 * deriv (famA K K' ν) β - deriv (fun β => profR K K' ν β t) β| ≤
            2 * KA' + KR' := by
          calc _ ≤ |2 * deriv (famA K K' ν) β| + |deriv (fun β => profR K K' ν β t) β| :=
                abs_sub _ _
            _ ≤ 2 * KA' + KR' := by
                rw [abs_mul, abs_two]; linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg0]
        have hsum : |-(deriv (famA K K' ν) β * t ^ 2 / 2) * (2 * famA K K' ν β - profR K K' ν β t) +
            (2 * deriv (famA K K' ν) β - deriv (fun β => profR K K' ν β t) β)| ≤ KG := by
          rw [hKG]; exact (abs_add_le _ _).trans (add_le_add hT1 hT2)
        calc _ ≤ 1 * KG := mul_le_mul hg1 hsum (abs_nonneg _) zero_le_one
          _ = KG := one_mul _
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left hs.2 hKG0)
    have hb1 : |deriv (famA K K' ν) β * s ^ 2 / 2 * asmW' K K' β ν (mZero K K' β ν) s| ≤
        KA' * (x ^ 2 / 2) * (Ex * x * KH) := by
      rw [show deriv (famA K K' ν) β * s ^ 2 / 2 * asmW' K K' β ν (mZero K K' β ν) s =
          deriv (famA K K' ν) β * (s ^ 2 / 2) * asmW' K K' β ν (mZero K K' β ν) s by ring,
        abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s ^ 2 / 2)]
      exact mul_le_mul (mul_le_mul hA'b hs2 (by positivity) hKA) hwb (abs_nonneg _)
        (by positivity)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (exp _), abs_of_pos (exp_pos _)]
    have h3 := mul_le_mul hE hI (abs_nonneg _) (exp_pos _).le
    have h4 : Ex * (KG * x) = Ex * x * KG := by ring
    linarith
  -- differentiation under the integral sign
  have hcont : ∀ β ∈ ball β₀ (β₀ / 2),
      ContinuousOn (fun s => asmW' K K' β ν (mZero K K' β ν) s) (Icc 0 x) := by
    intro β hβ
    have hβ1 := hball β hβ
    obtain ⟨hy, hy0⟩ := hZ β (by linarith) ν hν
    have F := hA β (by linarith) ν hν _ hy hy0
    exact fun s hs => (F.ode s hs.1).2.2.2.continuousAt.continuousWithinAt
  have hInt := gw_param_integral_deriv (B := fun _ => (0 : ℝ)) (B' := fun _ => (0 : ℝ))
    (H := fun β s => asmW' K K' β ν (mZero K K' β ν) s)
    (H' := fun β s => deriv (fun β => asmW' K K' β ν (mZero K K' β ν) s) β)
    (KB' := 0) (KH := Ex * x * KH) (KH' := KA' * (x ^ 2 / 2) * (Ex * x * KH) + Ex * x * KG)
    hδ hx (fun β _ => hasDerivAt_const β 0) (fun _ _ => le_rfl) (fun _ _ => by simp)
    (fun β hβ s hs => (hpt β hβ s hs).1) hcont
    (fun β hβ s hs => (hpt β hβ s hs).2.1) (fun β hβ s hs => (hpt β hβ s hs).2.2)
  have hg0 : ∀ s : ℝ, gw 0 s = 1 := fun s => by simp [gw]
  simp only [hg0, one_mul, zero_mul, zero_div, neg_zero, zero_add] at hInt
  -- the value from its gradient
  have hev : (fun β => asmW K K' β ν (mZero K K' β ν) x) =ᶠ[𝓝 β₀]
      fun β => asmW K K' β ν (mZero K K' β ν) 0 +
        ∫ s in (0 : ℝ)..x, asmW' K K' β ν (mZero K K' β ν) s := by
    filter_upwards [ball_mem_nhds β₀ hδ] with β hβ
    have hβ1 := hball β hβ
    obtain ⟨hy, hy0⟩ := hZ β (by linarith) ν hν
    have F := hA β (by linarith) ν hν _ hy hy0
    have hd : ∀ s ∈ uIcc 0 x, HasDerivAt (asmW K K' β ν (mZero K K' β ν))
        (asmW' K K' β ν (mZero K K' β ν) s) s := by
      intro s hs; rw [uIcc_of_le hx] at hs; exact (F.ode s hs.1).2.2.1
    have hc : ContinuousOn (asmW' K K' β ν (mZero K K' β ν)) (uIcc 0 x) := by
      rw [uIcc_of_le hx]; exact hcont β hβ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    ring
  obtain ⟨wd, -, -, hwd, -, -, -, -, -⟩ := h0 β₀ (by linarith) ν hν 0 le_rfl
  rw [hwd.deriv]
  exact (hwd.add hInt).congr_of_eventuallyEq hev

set_option maxHeartbeats 40000000 in
/-- **`∂_xẇ = β∂_βw'`** for the constructed family. -/
theorem thermal_dot_xderiv (hF : ColdFamily K K') :
    ∃ β₁ > 0, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ x, 0 < x →
      HasDerivAt (fun x => deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀)
        (deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀) x := by
  obtain ⟨βv, hβv, hV⟩ := thermal_value_param hF
  obtain ⟨βd, hβd, hD⟩ := flux_w_param_deriv hF
  obtain ⟨βb, hβb, hB⟩ := fam_ball hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  set β₁ := max (max (max βv βd) (max βb βZ)) (max βA 1) with hβ₁def
  have hm1 := le_max_left (max (max βv βd) (max βb βZ)) (max βA 1)
  have hm2 := le_max_right (max (max βv βd) (max βb βZ)) (max βA 1)
  have h1v : βv ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1
  have h1d : βd ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1
  have h1b : βb ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1
  have h1Z : βZ ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1
  have h1A : βA ≤ β₁ := le_trans (le_max_left _ _) hm2
  have h11 : 1 ≤ β₁ := le_trans (le_max_right _ _) hm2
  refine ⟨β₁, by linarith, fun β₀ hβ₀ ν hν x hx => ?_⟩
  have hβ₀0 : 0 < β₀ := by linarith
  have hδ : 0 < β₀ / 2 := by positivity
  obtain ⟨hy, hy0⟩ := hZ β₀ (by linarith) ν hν
  have F := hA β₀ (by linarith) ν hν _ hy hy0
  set X := x + 1 with hX
  have hX0 : 0 ≤ X := by linarith
  obtain ⟨Amax, Rmax, Fmax, Mmax, KA', KM', KR', KF', hA0, hR0, hF0, hM0, hKA, hKM, hKR, hKF, hU⟩ :=
    hB β₀ (by linarith) ν hν X hX0
  obtain ⟨hA', hAn, hAle, hA'b, hM', hMn, hMle, hM'b, hR, hFf, hRc, hFc⟩ := hU β₀ (mem_ball_self hδ)
  set g := fun t => gw (famA K K' ν β₀) t *
      (-(deriv (famA K K' ν) β₀ * t ^ 2 / 2) * (2 * famA K K' ν β₀ - profR K K' ν β₀ t) +
        (2 * deriv (famA K K' ν) β₀ - deriv (fun β => profR K K' ν β t) β₀)) with hgdef
  set KH := 2 * Amax + Rmax with hKH
  set KG := KA' * (X ^ 2 / 2) * KH + (2 * KA' + KR') with hKG
  have hgI : IntegrableOn g (uIcc 0 X) := by
    rw [uIcc_of_le hX0]
    have hR'm : AEStronglyMeasurable (fun t => deriv (fun β => profR K K' ν β t) β₀)
        (volume.restrict (Icc 0 X)) :=
      aesm_param_deriv (H := fun β t => profR K K' ν β t)
        (H' := fun β t => deriv (fun β => profR K K' ν β t) β) measurableSet_Icc hδ
        (fun t ht => (hR t ht).1) (fun β hβ => (hU β hβ).2.2.2.2.2.2.2.2.2.2.1)
    have hc1 : ContinuousOn (fun t => gw (famA K K' ν β₀) t) (Icc 0 X) :=
      (continuous_gw _).continuousOn
    have hc2 : ContinuousOn (fun t => -(deriv (famA K K' ν) β₀ * t ^ 2 / 2) *
        (2 * famA K K' ν β₀ - profR K K' ν β₀ t)) (Icc 0 X) := by
      have := hRc; fun_prop
    have hmeas : AEStronglyMeasurable g (volume.restrict (Icc 0 X)) :=
      (hc1.aestronglyMeasurable measurableSet_Icc).mul
        ((hc2.aestronglyMeasurable measurableSet_Icc).add
          (aestronglyMeasurable_const.sub hR'm))
    refine Integrable.mono' (integrableOn_const (C := KG) (by simp)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    obtain ⟨-, hRn, hRle, hR'b⟩ := hR t ht
    have hg0 := gw_pos (famA K K' ν β₀) t
    have hg1 : gw (famA K K' ν β₀) t ≤ 1 := by
      unfold gw; rw [Real.exp_le_one_iff]
      have : 0 ≤ famA K K' ν β₀ * t ^ 2 := by positivity
      linarith
    have ht2 : t ^ 2 / 2 ≤ X ^ 2 / 2 := by
      have := pow_le_pow_left₀ ht.1 ht.2 2; linarith
    have hH : |2 * famA K K' ν β₀ - profR K K' ν β₀ t| ≤ KH := by
      rw [hKH, abs_le]; constructor <;> linarith
    have hT1 : |-(deriv (famA K K' ν) β₀ * t ^ 2 / 2) * (2 * famA K K' ν β₀ - profR K K' ν β₀ t)| ≤
        KA' * (X ^ 2 / 2) * KH := by
      rw [abs_mul, abs_neg, show deriv (famA K K' ν) β₀ * t ^ 2 / 2 =
        deriv (famA K K' ν) β₀ * (t ^ 2 / 2) by ring, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2 / 2)]
      exact mul_le_mul (mul_le_mul hA'b ht2 (by positivity) hKA) hH
        (abs_nonneg _) (by positivity)
    have hT2 : |2 * deriv (famA K K' ν) β₀ - deriv (fun β => profR K K' ν β t) β₀| ≤
        2 * KA' + KR' := by
      calc _ ≤ |2 * deriv (famA K K' ν) β₀| + |deriv (fun β => profR K K' ν β t) β₀| :=
            abs_sub _ _
        _ ≤ 2 * KA' + KR' := by rw [abs_mul, abs_two]; linarith
    rw [hgdef, Real.norm_eq_abs, abs_mul, abs_of_pos hg0]
    have hsum : |-(deriv (famA K K' ν) β₀ * t ^ 2 / 2) * (2 * famA K K' ν β₀ - profR K K' ν β₀ t) +
        (2 * deriv (famA K K' ν) β₀ - deriv (fun β => profR K K' ν β t) β₀)| ≤ KG := by
      rw [hKG]; exact (abs_add_le _ _).trans (add_le_add hT1 hT2)
    calc _ ≤ 1 * KG := mul_le_mul hg1 hsum (abs_nonneg _) (by positivity)
      _ = KG := one_mul _
  -- the primitive and the formula
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℝ, G = fun s => ∫ t in (0 : ℝ)..s, g t := ⟨_, rfl⟩
  have hGc : ContinuousOn G (Icc 0 X) := by
    rw [hGdef, ← uIcc_of_le hX0]; exact intervalIntegral.continuousOn_primitive_interval hgI
  have hform : ∀ s, 0 ≤ s → deriv (fun β => asmW' K K' β ν (mZero K K' β ν) s) β₀ =
      deriv (famA K K' ν) β₀ * s ^ 2 / 2 * asmW' K K' β₀ ν (mZero K K' β₀ ν) s +
        exp (famA K K' ν β₀ * s ^ 2 / 2) * G s := by
    intro s hs
    rw [(hD β₀ (by linarith) ν hν s hs).deriv, hGdef]
  have hw'c : ContinuousOn (asmW' K K' β₀ ν (mZero K K' β₀ ν)) (Icc 0 X) := fun s hs =>
    (F.ode s hs.1).2.2.2.continuousAt.continuousWithinAt
  have hφc : ContinuousOn (fun s => deriv (fun β => asmW' K K' β ν (mZero K K' β ν) s) β₀)
      (Icc 0 X) := by
    have hc : ContinuousOn (fun s => deriv (famA K K' ν) β₀ * s ^ 2 / 2 *
        asmW' K K' β₀ ν (mZero K K' β₀ ν) s + exp (famA K K' ν β₀ * s ^ 2 / 2) * G s)
        (Icc 0 X) := by fun_prop
    exact hc.congr fun s hs => hform s hs.1
  -- the value of `∂_βw` near `x`
  have hval : (fun x => deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀) =ᶠ[𝓝 x]
      fun x => deriv (fun β => asmW K K' β ν (mZero K K' β ν) 0) β₀ +
        ∫ s in (0 : ℝ)..x, deriv (fun β => asmW' K K' β ν (mZero K K' β ν) s) β₀ := by
    filter_upwards [Ioi_mem_nhds hx] with u hu
    exact (hV β₀ (by linarith) ν hν u (le_of_lt hu)).deriv
  have hxI : x ∈ Ioo 0 X := ⟨hx, by linarith⟩
  have hφat : ∀ u ∈ Ioo 0 X, ContinuousAt
      (fun s => deriv (fun β => asmW' K K' β ν (mZero K K' β ν) s) β₀) u := fun u hu =>
    hφc.continuousAt (Icc_mem_nhds hu.1 hu.2)
  have hFTC := intervalIntegral.integral_hasDerivAt_right
    ((hφc.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hx.le)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hφat x hxI) (hφat x hxI)
  exact (hFTC.const_add _).congr_of_eventuallyEq hval

end ThermoBlowup
