/-
# `Dḟ`: the spatial derivative of the parameter derivative of the fuel

For the constructed family, `x ↦ ḟ(x) = β∂_βf(x)` is differentiable on `(0, ∞)` with
`∂_xḟ = β∂_βf'`; so the paper's `Dḟ = x∂_xḟ` (in (H8)) is the parameter derivative of
`Df = xf'` at fixed `x`. From `∂_βf(x) = ν + ∫_0^x ∂_βf'` (`fuel_value_param`) and the
continuity of `s ↦ ∂_βf'(s)`, which follows from its formula (`flux_f_param_deriv`): the
integrand there is bounded and measurable, so its primitive is continuous.
-/
import ThermoBlowup.FuelValueDeriv

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 40000000 in
/-- **`∂_xḟ = β∂_βf'`** for the constructed family. -/
theorem fuel_dot_xderiv (hF : ColdFamily K K') :
    ∃ β₁ > 0, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ x, 0 < x →
      HasDerivAt (fun x => deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀)
        (deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀) x := by
  obtain ⟨βv, hβv, hV⟩ := fuel_value_param hF
  obtain ⟨βd, hβd, hD⟩ := flux_f_param_deriv hF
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
  have hν0 : 0 < ν := by linarith [hν.1]
  have hν2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith [hν.1]
  obtain ⟨hy, hy0⟩ := hZ β₀ (by linarith) ν hν
  have F := hA β₀ (by linarith) ν hν _ hy hy0
  set X := x + 1 with hX
  have hX0 : 0 ≤ X := by linarith
  obtain ⟨Amax, Rmax, Fmax, Mmax, KA', KM', KR', KF', hA0, hR0, hF0, hM0, hKA, hKM, hKR, hKF, hU⟩ :=
    hB β₀ (by linarith) ν hν X hX0
  obtain ⟨hA', hAn, hAle, hA'b, hM', hMn, hMle, hM'b, hR, hFf, hRc, hFc⟩ := hU β₀ (mem_ball_self hδ)
  -- the integrand of the derivative formula
  set g := fun t => gw (famA K K' ν β₀ / ν) t *
      (-(deriv (famA K K' ν) β₀ / ν * t ^ 2 / 2) *
          (profR K K' ν β₀ t - famMu K K' ν β₀ * profF K K' ν β₀ t / ν) +
        (deriv (fun β => profR K K' ν β t) β₀ -
          (deriv (famMu K K' ν) β₀ * profF K K' ν β₀ t +
            famMu K K' ν β₀ * deriv (fun β => profF K K' ν β t) β₀) / ν)) with hgdef
  set KH := Rmax + 2 * (Mmax * Fmax) with hKH
  set KG := 2 * KA' * (X ^ 2 / 2) * KH + (KR' + 2 * (KM' * Fmax + Mmax * KF')) with hKG
  have hgI : IntegrableOn g (uIcc 0 X) := by
    rw [uIcc_of_le hX0]
    have hR'm : AEStronglyMeasurable (fun t => deriv (fun β => profR K K' ν β t) β₀)
        (volume.restrict (Icc 0 X)) :=
      aesm_param_deriv (H := fun β t => profR K K' ν β t)
        (H' := fun β t => deriv (fun β => profR K K' ν β t) β) measurableSet_Icc hδ
        (fun t ht => (hR t ht).1) (fun β hβ => (hU β hβ).2.2.2.2.2.2.2.2.2.2.1)
    have hF'm : AEStronglyMeasurable (fun t => deriv (fun β => profF K K' ν β t) β₀)
        (volume.restrict (Icc 0 X)) :=
      aesm_param_deriv (H := fun β t => profF K K' ν β t)
        (H' := fun β t => deriv (fun β => profF K K' ν β t) β) measurableSet_Icc hδ
        (fun t ht => (hFf t ht).1) (fun β hβ => (hU β hβ).2.2.2.2.2.2.2.2.2.2.2)
    have hc1 : ContinuousOn (fun t => gw (famA K K' ν β₀ / ν) t) (Icc 0 X) :=
      (continuous_gw _).continuousOn
    have hc2 : ContinuousOn (fun t => -(deriv (famA K K' ν) β₀ / ν * t ^ 2 / 2) *
        (profR K K' ν β₀ t - famMu K K' ν β₀ * profF K K' ν β₀ t / ν)) (Icc 0 X) := by
      have := hRc; have := hFc; fun_prop
    have hc3 : ContinuousOn (fun t => deriv (famMu K K' ν) β₀ * profF K K' ν β₀ t) (Icc 0 X) :=
      continuousOn_const.mul hFc
    have hmeas : AEStronglyMeasurable g (volume.restrict (Icc 0 X)) :=
      (hc1.aestronglyMeasurable measurableSet_Icc).mul
        ((hc2.aestronglyMeasurable measurableSet_Icc).add
          (hR'm.sub (((hc3.aestronglyMeasurable measurableSet_Icc).add
            (aestronglyMeasurable_const.mul hF'm)).mul_const ν⁻¹)))
    refine Integrable.mono' (integrableOn_const (C := KG) (by simp)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    obtain ⟨-, hRn, hRle, hR'b⟩ := hR t ht
    obtain ⟨-, hFn, hFle, hF'b⟩ := hFf t ht
    have hk : 0 < 1 / ν := by positivity
    have hg0 := gw_pos (famA K K' ν β₀ / ν) t
    have hg1 : gw (famA K K' ν β₀ / ν) t ≤ 1 := by
      unfold gw; rw [Real.exp_le_one_iff]
      have : 0 ≤ famA K K' ν β₀ / ν * t ^ 2 := by positivity
      linarith
    have ht2 : t ^ 2 / 2 ≤ X ^ 2 / 2 := by
      have := pow_le_pow_left₀ ht.1 ht.2 2; linarith
    have hA'ν : |deriv (famA K K' ν) β₀ / ν| ≤ 2 * KA' := by
      rw [abs_div, abs_of_pos hν0, div_eq_mul_one_div]
      calc |deriv (famA K K' ν) β₀| * (1 / ν) ≤ KA' * 2 := mul_le_mul hA'b hν2 hk.le hKA
        _ = 2 * KA' := by ring
    have hμF : famMu K K' ν β₀ * profF K K' ν β₀ t / ν ≤ 2 * (Mmax * Fmax) := by
      rw [div_eq_mul_one_div]
      have := mul_le_mul hMle hFle hFn hM0
      calc famMu K K' ν β₀ * profF K K' ν β₀ t * (1 / ν) ≤ Mmax * Fmax * 2 :=
            mul_le_mul this hν2 (by positivity) (by positivity)
        _ = 2 * (Mmax * Fmax) := by ring
    have hμF0 : 0 ≤ famMu K K' ν β₀ * profF K K' ν β₀ t / ν := by positivity
    have hH : |profR K K' ν β₀ t - famMu K K' ν β₀ * profF K K' ν β₀ t / ν| ≤ KH := by
      rw [hKH, abs_le]; constructor <;> linarith
    have hT1 : |-(deriv (famA K K' ν) β₀ / ν * t ^ 2 / 2) *
        (profR K K' ν β₀ t - famMu K K' ν β₀ * profF K K' ν β₀ t / ν)| ≤
        2 * KA' * (X ^ 2 / 2) * KH := by
      rw [abs_mul, abs_neg, show deriv (famA K K' ν) β₀ / ν * t ^ 2 / 2 =
        deriv (famA K K' ν) β₀ / ν * (t ^ 2 / 2) by ring, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2 / 2)]
      exact mul_le_mul (mul_le_mul hA'ν ht2 (by positivity) (by positivity)) hH
        (abs_nonneg _) (by positivity)
    have hT2 : |(deriv (famMu K K' ν) β₀ * profF K K' ν β₀ t +
        famMu K K' ν β₀ * deriv (fun β => profF K K' ν β t) β₀) / ν| ≤
        2 * (KM' * Fmax + Mmax * KF') := by
      rw [abs_div, abs_of_pos hν0, div_eq_mul_one_div]
      have h1 : |deriv (famMu K K' ν) β₀ * profF K K' ν β₀ t +
          famMu K K' ν β₀ * deriv (fun β => profF K K' ν β t) β₀| ≤ KM' * Fmax + Mmax * KF' := by
        calc _ ≤ |deriv (famMu K K' ν) β₀ * profF K K' ν β₀ t| +
              |famMu K K' ν β₀ * deriv (fun β => profF K K' ν β t) β₀| := abs_add_le _ _
          _ = |deriv (famMu K K' ν) β₀| * profF K K' ν β₀ t +
              famMu K K' ν β₀ * |deriv (fun β => profF K K' ν β t) β₀| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hFn, abs_of_nonneg hMn]
          _ ≤ _ := add_le_add (mul_le_mul hM'b hFle hFn hKM)
              (mul_le_mul hMle hF'b (abs_nonneg _) hM0)
      calc _ ≤ (KM' * Fmax + Mmax * KF') * 2 := mul_le_mul h1 hν2 hk.le (by positivity)
        _ = _ := by ring
    rw [hgdef, Real.norm_eq_abs, abs_mul, abs_of_pos hg0]
    have hsum : |-(deriv (famA K K' ν) β₀ / ν * t ^ 2 / 2) *
          (profR K K' ν β₀ t - famMu K K' ν β₀ * profF K K' ν β₀ t / ν) +
        (deriv (fun β => profR K K' ν β t) β₀ -
          (deriv (famMu K K' ν) β₀ * profF K K' ν β₀ t +
            famMu K K' ν β₀ * deriv (fun β => profF K K' ν β t) β₀) / ν)| ≤ KG := by
      rw [hKG]
      exact (abs_add_le _ _).trans (add_le_add hT1 ((abs_sub _ _).trans (add_le_add hR'b hT2)))
    calc _ ≤ 1 * KG := mul_le_mul hg1 hsum (abs_nonneg _) (by positivity)
      _ = KG := one_mul _
  -- the primitive and the formula
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℝ, G = fun s => ∫ t in (0 : ℝ)..s, g t := ⟨_, rfl⟩
  have hGc : ContinuousOn G (Icc 0 X) := by
    rw [hGdef, ← uIcc_of_le hX0]; exact intervalIntegral.continuousOn_primitive_interval hgI
  have hform : ∀ s, 0 ≤ s → deriv (fun β => asmF' K K' β ν (mZero K K' β ν) s) β₀ =
      deriv (famA K K' ν) β₀ / ν * s ^ 2 / 2 * asmF' K K' β₀ ν (mZero K K' β₀ ν) s +
        exp (famA K K' ν β₀ / ν * s ^ 2 / 2) * G s := by
    intro s hs
    rw [(hD β₀ (by linarith) ν hν s hs).deriv, hGdef]
  have hf'c : ContinuousOn (asmF' K K' β₀ ν (mZero K K' β₀ ν)) (Icc 0 X) := fun s hs =>
    (F.ode s hs.1).2.1.continuousAt.continuousWithinAt
  have hφc : ContinuousOn (fun s => deriv (fun β => asmF' K K' β ν (mZero K K' β ν) s) β₀)
      (Icc 0 X) := by
    have hc : ContinuousOn (fun s => deriv (famA K K' ν) β₀ / ν * s ^ 2 / 2 *
        asmF' K K' β₀ ν (mZero K K' β₀ ν) s + exp (famA K K' ν β₀ / ν * s ^ 2 / 2) * G s)
        (Icc 0 X) := by fun_prop
    exact hc.congr fun s hs => hform s hs.1
  -- the value of `∂_βf` near `x`
  have hval : (fun x => deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀) =ᶠ[𝓝 x]
      fun x => ν + ∫ s in (0 : ℝ)..x, deriv (fun β => asmF' K K' β ν (mZero K K' β ν) s) β₀ := by
    filter_upwards [Ioi_mem_nhds hx] with u hu
    exact (hV β₀ (by linarith) ν hν u (le_of_lt hu)).deriv
  have hxI : x ∈ Ioo 0 X := ⟨hx, by linarith⟩
  have hφat : ∀ u ∈ Ioo 0 X, ContinuousAt
      (fun s => deriv (fun β => asmF' K K' β ν (mZero K K' β ν) s) β₀) u := fun u hu =>
    hφc.continuousAt (Icc_mem_nhds hu.1 hu.2)
  have hFTC := intervalIntegral.integral_hasDerivAt_right
    ((hφc.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hx.le)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hφat x hxI) (hφat x hxI)
  exact (hFTC.const_add ν).congr_of_eventuallyEq hval

end ThermoBlowup
