/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track A (Part 2a): A2b (`fimiv7:projected`) and A2c (`fimiv7:unstableODE`)

Namespace: `ThermoBlowup.Dyn.Final.A`

This module proves unconditionally for any `Φ : FinalData ν wPin`:
1. **`fimiv7_projected_final`** (`#28 fimiv7:projected`, paper line 25966): adapts `DynVIIA2.fimiv7_projected_of`
   to `FinM3.mode_classical_C1_final_proved Φ` (using `FinA1.strict_memLp_half_of_final Φ`) and
   `Dyn.VI.cutresv6_identity_proved`.
2. **`fimiv7_unstableODE_final`** (`#39 fimiv7:unstableODE`, paper line 26881): adapts
   `DynVIIA2.fimiv7_unstableODE_of` to `FinM3.mode_classical_C1_final_proved Φ` (using
   `FinA1.strict_memLp_half_of_final Φ`) and `FinD5.aug_classical_duhamel_proved Φ`.
-/
import ThermoBlowup.FinA1
import ThermoBlowup.FinM3
import ThermoBlowup.FinD5
import ThermoBlowup.DynVIIA2

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real

namespace ThermoBlowup.Dyn.Final.A

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA ThermoBlowup.Dyn.Final

/-! ### Section 1: A2b — `#28 fimiv7:projected` (`fimiv7_projected_final`) -/

set_option maxHeartbeats 1200000 in
/-- **Headline A2b (`#28 fimiv7:projected`, paper line 25966) for `PF`**:
adapts `DynVIIA2.fimiv7_projected_of` to `FinM3.mode_classical_C1_final_proved Φ` (using the
strict `b = a / 2 < a` Gaussian slack from `strict_memLp_half_of_final Φ`) and
`Dyn.VI.cutresv6_identity_proved`. Completely unconditional for `Φ : FinalData ν wPin`! -/
theorem fimiv7_projected_of_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (R : ℝ) (χ : ℝ → ℝ)
    (hcut : cutresv6_identity_statement' ν ρ R χ)
    (hC1 : M.mode_classical_C1_final PF)
    (hStrict : StrictMemLpHalf PF) :
    fimiv7_projected_statement' PF ρ R χ := by
  intro hρ hR hχ
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨βcut, _hβcut1, hcut_eq⟩ := hcut PF.hν1 PF.hν2 hρ hR hχ
  obtain ⟨βm, hβm_ge, hm⟩ := hC1
  obtain ⟨βhalf, _, hhalf⟩ := hStrict
  obtain ⟨βFa, _hβFa1, hFa_ell⟩ := refColAt_ouRep_and_ell_eq_one PF.hwPin
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  obtain ⟨βraw, _hβraw1, hraw⟩ := coldtraj_raw_of_chartCtx
  obtain ⟨βst, hst⟩ := steady_profile_family canonColdFamily
  obtain ⟨βF, _hβF1, hF⟩ := refA_facts_eventually
  set βstar : ℝ := max (max (max (max βm βhalf) βcut) (max βFa βC))
    (max (max βraw βst) (max βF (2 * (1 + |innerC0|) + 2)))
  have hβstar_ge_min : βmin ≤ βstar :=
    le_trans hβm_ge (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))
  refine ⟨βstar, hβstar_ge_min, fun F₀ T₀ F T τmax y s₀ S hctx hβ_ge hH3 s hs hβ => ?_⟩
  have hs_cc : s ∈ Icc s₀ S := Ioo_subset_Icc_self hs
  have hβs_star : βstar ≤ y.β s := hβ_ge s hs_cc
  have hβ_cut : ∀ t ∈ Icc s₀ S, βcut ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) (hβ_ge t ht)
  have hβ_m : ∀ t ∈ Icc s₀ S, βm ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) (hβ_ge t ht)
  have hβ_half : βhalf ≤ y.β s :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hβs_star
  have hβ_C : ∀ t ∈ Icc s₀ S, βC ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) (hβ_ge t ht)
  have hβ_Fa : βFa ≤ y.β s :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβs_star
  have hβ_raw : βraw ≤ y.β s :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβs_star
  have hβ_st : βst ≤ y.β s :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβs_star
  have hβ_F : βF ≤ y.β s :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβs_star
  have hβ_c0 : 2 * (1 + |innerC0|) + 2 ≤ y.β s :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβs_star
  set ys := y.state s
  set P := ys.P ν
  set ε := ys.eps ν ρ
  set J := y.factorJ ν ρ s₀ s
  set Ss := PF.five (y.β s) hβ
  set Ru := ys.remRu PF ρ χ F T hβ
  set Rv := ys.remRv PF ρ χ F T hβ
  set Wu := ys.filtWu PF ρ χ F T hβ
  set Wv := ys.filtWv PF ρ χ F T hβ
  have hJ_pos : 0 < J := Real.exp_pos _
  have hC_cont : ∀ β ≥ βC, ContinuousAt (refA ν) β ∧ ContinuousAt (refMu ν) β := fun β hβ' => by
    obtain ⟨_, _, _, _, da, _, _, _, _, dμ, _, _, _⟩ := hC β hβ' ν hν
    exact ⟨da.continuousAt, dμ.continuousAt⟩
  have hceps : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) :=
    chartPathCtx_continuousOn_eps hctx.toChartPathCtx hC_cont hβ_C
  have hdJ : HasDerivAt (fun t => y.factorJ ν ρ s₀ t) (ε * J) s :=
    (chartPathCtx_hasDerivWithinAt_factorJ hctx.s₀_lt_s₁ hceps hs_cc).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  have hdβ : HasDerivAt y.β (y.β s * ys.speedE ν ρ) s :=
    (hctx.deriv_β s hs_cc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hdk : HasDerivAt y.k (P * (pinFnAt wPin ν (y.β s) Ru Rv - y.k s)) s :=
    (hH3.2.2.1 s hs_cc hβ).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hSt := hst (y.β s) hβ_st ν hν
  have hν_pos : 0 < ν := by linarith [PF.hν1]
  have hsteady_ev : ∀ z : ℝ,
      HasDerivAt (profF ν (y.β s)) (profF' ν (y.β s) z) z ∧
      HasDerivAt (profF' ν (y.β s)) (steadyF2 (refA ν (y.β s)) (refMu ν (y.β s)) ν
        (asmF canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
        (asmF' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
        (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν)) |z|) z ∧
      HasDerivAt (profW ν (y.β s)) (profW' ν (y.β s) z) z ∧
      HasDerivAt (profW' ν (y.β s)) (steadyW2 (refA ν (y.β s)) ν
        (asmF canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
        (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
        (asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν)) |z|) z := fun z => by
    have h1 := steady_even hSt hν_pos z
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1⟩
  have hFaU_C2 : (∀ z, DifferentiableAt ℝ (refFaU ν (y.β s)) z) ∧
      (∀ z, DifferentiableAt ℝ (deriv (refFaU ν (y.β s))) z) := by
    let f2 : ℝ → ℝ := fun z => (refA ν (y.β s) * z * profF' ν (y.β s) z -
        (refMu ν (y.β s) - Real.exp (profW ν (y.β s) z)) * profF ν (y.β s) z) / ν
    have hf2_eq : ∀ z, steadyF2 (refA ν (y.β s)) (refMu ν (y.β s)) ν
        (asmF canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
        (asmF' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
        (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν)) |z| = f2 z := fun z => by
      unfold steadyF2; dsimp only [f2]
      have h1 : |z| * asmF' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) |z| =
          z * profF' ν (y.β s) z := (mul_oddExt _ z).symm
      rw [mul_assoc, h1, ← mul_assoc]; rfl
    have hFaU1 : ∀ z, HasDerivAt (refFaU ν (y.β s)) (-(profF' ν (y.β s) z + z * f2 z)) z := fun z => by
      have h1 := ((hasDerivAt_id z).mul ((hsteady_ev z).2.1.congr_deriv (hf2_eq z))).neg
      exact h1.congr_deriv (by dsimp only [id]; ring)
    have hderiv_eq : deriv (refFaU ν (y.β s)) = fun z => -(profF' ν (y.β s) z + z * f2 z) :=
      funext fun z => (hFaU1 z).deriv
    refine ⟨fun z => (hFaU1 z).differentiableAt, fun z => ?_⟩
    rw [hderiv_eq]
    have hf2_diff : DifferentiableAt ℝ f2 z := by
      dsimp only [f2]
      refine (((differentiableAt_const _).mul differentiableAt_id).mul
        (hsteady_ev z).2.1.differentiableAt |>.sub
        (((differentiableAt_const _).sub ((hsteady_ev z).2.2.1.differentiableAt.exp)).mul
          (hsteady_ev z).1.differentiableAt)).div_const ν
    exact ((hsteady_ev z).2.1.differentiableAt.add (differentiableAt_id.mul hf2_diff)).neg
  have hFaV_C2 : (∀ z, DifferentiableAt ℝ (refFaV ν (y.β s)) z) ∧
      (∀ z, DifferentiableAt ℝ (deriv (refFaV ν (y.β s))) z) := by
    let w2 : ℝ → ℝ := fun z => refA ν (y.β s) * z * profW' ν (y.β s) z -
        1 / ν * Real.exp (profW ν (y.β s) z) * profF ν (y.β s) z + 2 * refA ν (y.β s)
    have hw2_eq : ∀ z, steadyW2 (refA ν (y.β s)) ν
        (asmF canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
        (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
        (asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν)) |z| = w2 z := fun z => by
      unfold steadyW2; dsimp only [w2]
      have h1 : |z| * asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) |z| =
          z * profW' ν (y.β s) z := (mul_oddExt _ z).symm
      rw [mul_assoc, h1, ← mul_assoc]; rfl
    have hFaV1 : ∀ z, HasDerivAt (refFaV ν (y.β s)) (-(profW' ν (y.β s) z + z * w2 z)) z := fun z => by
      have h1 := ((hasDerivAt_id z).mul ((hsteady_ev z).2.2.2.congr_deriv (hw2_eq z))).neg.sub_const 2
      exact h1.congr_deriv (by dsimp only [id]; ring)
    have hderiv_eq : deriv (refFaV ν (y.β s)) = fun z => -(profW' ν (y.β s) z + z * w2 z) :=
      funext fun z => (hFaV1 z).deriv
    refine ⟨fun z => (hFaV1 z).differentiableAt, fun z => ?_⟩
    rw [hderiv_eq]
    have hw2_diff : DifferentiableAt ℝ w2 z := by
      dsimp only [w2]
      refine ((((differentiableAt_const _).mul differentiableAt_id).mul
        (hsteady_ev z).2.2.2.differentiableAt).sub
        (((differentiableAt_const _).mul ((hsteady_ev z).2.2.1.differentiableAt.exp)).mul
          (hsteady_ev z).1.differentiableAt)).add (differentiableAt_const _)
    exact ((hsteady_ev z).2.2.2.differentiableAt.add (differentiableAt_id.mul hw2_diff)).neg
  have haug_C2 :
      (∀ z, DifferentiableAt ℝ (ys.augUu ν ρ χ F) z) ∧
      (∀ z, DifferentiableAt ℝ (deriv (ys.augUu ν ρ χ F)) z) ∧
      (∀ z, DifferentiableAt ℝ (ys.augUv ν ρ χ T) z) ∧
      (∀ z, DifferentiableAt ℝ (deriv (ys.augUv ν ρ χ T)) z) := by
    have hχ_c : ContDiff ℝ ∞ (fun z => χ (ys.lam ρ * z)) :=
      hχ.1.comp (contDiff_const.mul contDiff_id)
    have hχ_d1 : ∀ z, DifferentiableAt ℝ (fun z => χ (ys.lam ρ * z)) z :=
      fun z => (hχ_c.differentiable (by simp) z)
    have hχ_d2 : ∀ z, DifferentiableAt ℝ (deriv (fun z => χ (ys.lam ρ * z))) z :=
      fun z => ((contDiff_infty_deriv hχ_c).differentiable (by simp) z)
    have hraw_d : ∀ z, DifferentiableAt ℝ (ys.rawZu ν ρ F) z ∧
        DifferentiableAt ℝ (deriv (ys.rawZu ν ρ F)) z ∧
        DifferentiableAt ℝ (ys.rawZv ν ρ T) z ∧
        DifferentiableAt ℝ (deriv (ys.rawZv ν ρ T)) z := fun z => by
      obtain ⟨_, ⟨hu1, hu2, _⟩, ⟨hv1, hv2, _⟩, _⟩ := hraw hν hρ hctx s hs hβ_raw z
      exact ⟨hu1.differentiableAt, hu2.differentiableAt, hv1.differentiableAt, hv2.differentiableAt⟩
    have hUu_d1 : ∀ z, DifferentiableAt ℝ (ys.augUu ν ρ χ F) z := fun z => by
      unfold ChartState.augUu ChartState.cutVu
      exact ((hχ_d1 z).mul (hraw_d z).1).add ((differentiableAt_const _).mul (hFaU_C2.1 z))
    have hUv_d1 : ∀ z, DifferentiableAt ℝ (ys.augUv ν ρ χ T) z := fun z => by
      unfold ChartState.augUv ChartState.cutVv
      exact ((hχ_d1 z).mul (hraw_d z).2.2.1).add ((differentiableAt_const _).mul (hFaV_C2.1 z))
    have hUu_d2 : ∀ z, DifferentiableAt ℝ (deriv (ys.augUu ν ρ χ F)) z := fun z => by
      have heq : deriv (ys.augUu ν ρ χ F) = fun w =>
          deriv (fun t => χ (ys.lam ρ * t)) w * ys.rawZu ν ρ F w +
            χ (ys.lam ρ * w) * deriv (ys.rawZu ν ρ F) w +
            ys.b * deriv (refFaU ν (y.β s)) w := funext fun w => by
        unfold ChartState.augUu ChartState.cutVu
        exact ((((hχ_d1 w).hasDerivAt.mul (hraw_d w).1.hasDerivAt).add
          ((hFaU_C2.1 w).hasDerivAt.const_mul ys.b))).deriv
      rw [heq]
      exact (((hχ_d2 z).mul (hraw_d z).1).add ((hχ_d1 z).mul (hraw_d z).2.1)).add
        ((differentiableAt_const _).mul (hFaU_C2.2 z))
    have hUv_d2 : ∀ z, DifferentiableAt ℝ (deriv (ys.augUv ν ρ χ T)) z := fun z => by
      have heq : deriv (ys.augUv ν ρ χ T) = fun w =>
          deriv (fun t => χ (ys.lam ρ * t)) w * ys.rawZv ν ρ T w +
            χ (ys.lam ρ * w) * deriv (ys.rawZv ν ρ T) w +
            ys.b * deriv (refFaV ν (y.β s)) w := funext fun w => by
        unfold ChartState.augUv ChartState.cutVv
        exact ((((hχ_d1 w).hasDerivAt.mul (hraw_d w).2.2.1.hasDerivAt).add
          ((hFaV_C2.1 w).hasDerivAt.const_mul ys.b))).deriv
      rw [heq]
      exact (((hχ_d2 z).mul (hraw_d z).2.2.1).add ((hχ_d1 z).mul (hraw_d z).2.2.2)).add
        ((differentiableAt_const _).mul (hFaV_C2.2 z))
    exact ⟨hUu_d1, hUu_d2, hUv_d1, hUv_d2⟩
  obtain ⟨hphi_cl, hpsi_cl, htraj⟩ := hm (y.β s) hβ (hβ_m s hs_cc)
  have hden_ne : R10.pinNormDenom wPin P (profW' ν (y.β s)) ≠ 0 := (hFa_ell Ss hβ_Fa).2.1
  have hpin_Fa : pinFnAt wPin ν (y.β s) (refFaU ν (y.β s)) (refFaV ν (y.β s)) = 1 := by
    unfold pinFnAt R10.pinNormDenom; exact div_self hden_ne
  have hP_big : 2 * (1 + |innerC0|) < P := by
    have F_s := hF (y.β s) hβ_F ν hν
    have hP_eq' : P = refP ν (y.β s) := rfl
    rw [hP_eq']; linarith [F_s.2.2.2.2.1]
  have hP_pos : 0 < P := by linarith [abs_nonneg innerC0]
  have hcont_Rv : Continuous Rv := by
    unfold Rv ChartState.remRv
    exact ((continuous_iff_continuousAt.mpr fun z => (haug_C2.2.2.1 z).continuousAt).sub
      (continuous_const.mul (continuous_iff_continuousAt.mpr fun z => ((hphi_cl .weak).1 z).2.2.1.continuousAt))).sub
      (continuous_const.mul (continuous_iff_continuousAt.mpr fun z => ((hphi_cl .amp).1 z).2.2.1.continuousAt))
  have hcont_FaV : Continuous (refFaV ν (y.β s)) :=
    continuous_iff_continuousAt.mpr fun z => (hFaV_C2.1 z).continuousAt
  have hint_pin : ∀ g : ℝ → ℝ, Continuous g →
      IntegrableOn (fun x => wPin (innerC0 + P * (x - 1)) * g x) (Ioi 0) := fun g hg => by
    let xL := 1 + (-1 - innerC0) / P
    let xR := 1 + (1 - innerC0) / P
    have h1 : IntegrableOn (fun x => wPin (innerC0 + P * (x - 1)) * g x) (Icc xL xR) :=
      ((PF.hwPin.1.continuous.comp (continuous_const.add (continuous_const.mul
        (continuous_id.sub continuous_const)))).mul hg).continuousOn.integrableOn_Icc
    have h2 : IntegrableOn (fun x => (Icc xL xR).indicator
        (fun y => wPin (innerC0 + P * (y - 1)) * g y) x) (Ioi 0) :=
      (h1.integrable_indicator measurableSet_Icc).integrableOn
    refine h2.congr_fun (fun x _ => ?_) measurableSet_Ioi
    by_cases hx : x ∈ Icc xL xR
    · simp [hx]
    · simp only [Set.indicator, hx, ↓reduceIte]
      have hge : 1 ≤ |innerC0 + P * (x - 1)| := by
        by_contra hlt; push Not at hlt; apply hx
        have ⟨ha1, ha2⟩ := abs_lt.mp hlt
        constructor
        · dsimp only [xL]; have := (div_le_iff₀' hP_pos).mpr (show -1 - innerC0 ≤ P * (x - 1) by linarith); linarith
        · dsimp only [xR]; have := (le_div_iff₀' hP_pos).mpr (show P * (x - 1) ≤ 1 - innerC0 by linarith); linarith
      rw [PF.hwPin.2.1 _ hge, zero_mul]
  have hkeq_W : P * (pinFnAt wPin ν (y.β s) Ru Rv - y.k s) = P * pinFnAt wPin ν (y.β s) Wu Wv := by
    have hsub : pinFnAt wPin ν (y.β s) Wu Wv = pinFnAt wPin ν (y.β s) Ru Rv - y.k s := by
      have hpin_sub : pinFnAt wPin ν (y.β s) Wu Wv =
          pinFnAt wPin ν (y.β s) Ru Rv - y.k s * pinFnAt wPin ν (y.β s) (refFaU ν (y.β s)) (refFaV ν (y.β s)) := by
        unfold pinFnAt pinRaw
        have hP_eq : refP ν (y.β s) = P := rfl
        have hrew : (fun x => wPin (innerC0 + refP ν (y.β s) * (x - 1)) * Wv x) =
            (fun x => wPin (innerC0 + refP ν (y.β s) * (x - 1)) * Rv x -
              y.k s * (wPin (innerC0 + refP ν (y.β s) * (x - 1)) * refFaV ν (y.β s) x)) :=
          funext fun x => by dsimp only [Wv, Rv, ys, ChartTraj.state]; unfold ChartState.filtWv; ring
        rw [hrew, hP_eq, integral_sub (hint_pin Rv hcont_Rv) ((hint_pin (refFaV ν (y.β s)) hcont_FaV).const_mul (y.k s)),
          integral_const_mul]
        ring
      rw [hpin_sub, hpin_Fa, mul_one]
    rw [hsub]
  have hdkbar : HasDerivAt (fun t => y.k t / y.factorJ ν ρ s₀ t)
      (P * pinFnAt wPin ν (y.β s) (fun x => Wu x / J) (fun x => Wv x / J) - ε * (y.k s / J)) s := by
    have h1 := projected_kbar hdk hdJ hJ_pos.ne'
    refine h1.congr_deriv ?_
    rw [hkeq_W]
    have hpin_div : pinFnAt wPin ν (y.β s) (fun x => Wu x / J) (fun x => Wv x / J) =
        pinFnAt wPin ν (y.β s) Wu Wv / J := by
      unfold pinFnAt pinRaw
      have : (fun x => wPin (innerC0 + refP ν (y.β s) * (x - 1)) * (Wv x / J)) =
          (fun x => J⁻¹ * (wPin (innerC0 + refP ν (y.β s) * (x - 1)) * Wv x)) :=
        funext fun x => by ring
      rw [this, integral_const_mul]; ring
    rw [hpin_div]; ring
  obtain ⟨_, _, _, _, hq_deriv, _⟩ := htraj hρ hR hχ hctx hβ_m hs rfl
  have hcut_s := hcut_eq F₀ T₀ F T τmax y s₀ S hctx hβ_cut s hs
  refine ⟨hdk, hkeq_W, hdkbar, fun x => ?_⟩
  have hU_deriv := hcut_s x
  have hφu_d : ∀ i ∈ centralModes,
      HasDerivAt (fun t => if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiU i x else 0)
        (ys.speedE ν ρ * phiDotU PF (y.β s) i x) s := fun i _ => by
    have hd_β := ((hphi_cl i).1 x).2.2.2.2.2.2.1.hasDerivAt
    exact (hd_β.comp s hdβ).congr_deriv (by unfold phiDotU refDot; ring)
  have hφv_d : ∀ i ∈ centralModes,
      HasDerivAt (fun t => if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiV i x else 0)
        (ys.speedE ν ρ * phiDotV PF (y.β s) i x) s := fun i _ => by
    have hd_β := ((hphi_cl i).1 x).2.2.2.2.2.2.2.hasDerivAt
    exact (hd_β.comp s hdβ).congr_deriv (by unfold phiDotV refDot; ring)
  have hRu_ev : (fun t => if ht : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T ht x else 0) =ᶠ[𝓝 s]
      (fun t => (y.state t).augUu ν ρ χ F x -
        (if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .weak else 0) *
          (if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiU .weak x else 0) -
        (if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .amp else 0) *
          (if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiU .amp x else 0)) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    have hβt : βmin ≤ y.β t := le_trans hβstar_ge_min (hβ_ge t (Ioo_subset_Icc_self ht))
    simp only [hβt, ↓reduceDIte, ChartState.remRu]; rfl
  have hRv_ev : (fun t => if ht : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T ht x else 0) =ᶠ[𝓝 s]
      (fun t => (y.state t).augUv ν ρ χ T x -
        (if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .weak else 0) *
          (if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiV .weak x else 0) -
        (if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .amp else 0) *
          (if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiV .amp x else 0)) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    have hβt : βmin ≤ y.β t := le_trans hβstar_ge_min (hβ_ge t (Ioo_subset_Icc_self ht))
    simp only [hβt, ↓reduceDIte, ChartState.remRv]; rfl
  obtain ⟨ha_pos, hphi_half, _, htraj_half⟩ := hhalf (y.β s) hβ hβ_half
  obtain ⟨_, _, _, _, hRu_half, hRv_half, _, _⟩ := htraj_half hR hχ hctx hs_cc rfl
  have hphi_mem : ∀ i : ModeIdx,
      MemLp (fun z => (Ss.phiU i z : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
      MemLp (fun z => (Ss.phiV i z : ℂ)) 2 (ouMeasure (refA ν (y.β s))) := fun i =>
    ⟨memLp_ouMeasure_mono (half_lt_self ha_pos).le (hphi_half i).1,
     memLp_ouMeasure_mono (half_lt_self ha_pos).le (hphi_half i).2⟩
  have hpsiDot_U : ∀ i ∈ centralModes,
      psiDotFn PF (y.β s) i (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T) =
        psiDotFn PF (y.β s) i Ru Rv -
          ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn i (phiDotU PF (y.β s) .weak) (phiDotV PF (y.β s) .weak) -
          ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn i (phiDotU PF (y.β s) .amp) (phiDotV PF (y.β s) .amp) := by
    intro i _
    have hU_eq_u : ys.augUu ν ρ χ F = fun z => (Ru z + ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak z) +
        ys.modeQ PF ρ χ F T hβ .amp * Ss.phiU .amp z :=
      funext fun z => by dsimp only [Ru, Ss, ys, ChartTraj.state]; unfold ChartState.remRu; ring
    have hU_eq_v : ys.augUv ν ρ χ T = fun z => (Rv z + ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak z) +
        ys.modeQ PF ρ χ F T hβ .amp * Ss.phiV .amp z :=
      funext fun z => by dsimp only [Rv, Ss, ys, ChartTraj.state]; unfold ChartState.remRv; ring
    have hadd := (hpsi_cl i).1
    have hsmul := (hpsi_cl i).2.1
    have hbi := (hpsi_cl i).2.2.1
    have hm1u : MemLp (fun z => (((ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak z : ℝ) : ℂ))) 2
        (ouMeasure (refA ν (y.β s) / 2)) := by
      convert (hphi_half .weak).1.const_mul (ys.modeQ PF ρ χ F T hβ .weak : ℂ) using 1
      funext z; push_cast; ring
    have hm1v : MemLp (fun z => (((ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak z : ℝ) : ℂ))) 2
        (ouMeasure (refA ν (y.β s) / 2)) := by
      convert (hphi_half .weak).2.const_mul (ys.modeQ PF ρ χ F T hβ .weak : ℂ) using 1
      funext z; push_cast; ring
    have hm2u : MemLp (fun z => (((ys.modeQ PF ρ χ F T hβ .amp * Ss.phiU .amp z : ℝ) : ℂ))) 2
        (ouMeasure (refA ν (y.β s) / 2)) := by
      convert (hphi_half .amp).1.const_mul (ys.modeQ PF ρ χ F T hβ .amp : ℂ) using 1
      funext z; push_cast; ring
    have hm2v : MemLp (fun z => (((ys.modeQ PF ρ χ F T hβ .amp * Ss.phiV .amp z : ℝ) : ℂ))) 2
        (ouMeasure (refA ν (y.β s) / 2)) := by
      convert (hphi_half .amp).2.const_mul (ys.modeQ PF ρ χ F T hβ .amp : ℂ) using 1
      funext z; push_cast; ring
    have hmR1u : MemLp (fun z => (((Ru z + ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak z : ℝ) : ℂ))) 2
        (ouMeasure (refA ν (y.β s) / 2)) := by
      convert hRu_half.add hm1u using 1
      funext z; simp only [Pi.add_apply]; push_cast; ring
    have hmR1v : MemLp (fun z => (((Rv z + ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak z : ℝ) : ℂ))) 2
        (ouMeasure (refA ν (y.β s) / 2)) := by
      convert hRv_half.add hm1v using 1
      funext z; simp only [Pi.add_apply]; push_cast; ring
    have hadd1 := hadd
      (fun z => Ru z + ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak z)
      (fun z => Rv z + ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak z)
      (fun z => ys.modeQ PF ρ χ F T hβ .amp * Ss.phiU .amp z)
      (fun z => ys.modeQ PF ρ χ F T hβ .amp * Ss.phiV .amp z)
      ⟨refA ν (y.β s) / 2, half_pos ha_pos, half_lt_self ha_pos, hmR1u, hmR1v⟩
      ⟨refA ν (y.β s) / 2, half_pos ha_pos, half_lt_self ha_pos, hm2u, hm2v⟩
    have hadd2 := hadd Ru Rv
      (fun z => ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak z)
      (fun z => ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak z)
      ⟨refA ν (y.β s) / 2, half_pos ha_pos, half_lt_self ha_pos, hRu_half, hRv_half⟩
      ⟨refA ν (y.β s) / 2, half_pos ha_pos, half_lt_self ha_pos, hm1u, hm1v⟩
    have hsm1 := hsmul (ys.modeQ PF ρ χ F T hβ .weak) (Ss.phiU .weak) (Ss.phiV .weak)
      (hphi_mem .weak).1 (hphi_mem .weak).2
    have hsm2 := hsmul (ys.modeQ PF ρ χ F T hβ .amp) (Ss.phiU .amp) (Ss.phiV .amp)
      (hphi_mem .amp).1 (hphi_mem .amp).2
    rw [hU_eq_u, hU_eq_v, hadd1, hadd2, hsm1, hsm2, hbi .weak, hbi .amp]
    ring
  have hlin_diff :
      linOpPtU ν (y.β s) Ru Rv x =
        linOpPtU ν (y.β s) (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T) x -
          ys.modeQ PF ρ χ F T hβ .weak * (Ss.eig .weak * Ss.phiU .weak x) -
          ys.modeQ PF ρ χ F T hβ .amp * (Ss.eig .amp * Ss.phiU .amp x) ∧
      linOpPtV ν (y.β s) Ru Rv x =
        linOpPtV ν (y.β s) (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T) x -
          ys.modeQ PF ρ χ F T hβ .weak * (Ss.eig .weak * Ss.phiV .weak x) -
          ys.modeQ PF ρ χ F T hβ .amp * (Ss.eig .amp * Ss.phiV .amp x) := by
    set qw := ys.modeQ PF ρ χ F T hβ .weak
    set qa := ys.modeQ PF ρ χ F T hβ .amp
    have hφw_u1 : ∀ z, DifferentiableAt ℝ (fun t => qw * Ss.phiU .weak t) z :=
      fun z => (differentiableAt_const _).mul ((hphi_cl .weak).1 z).1
    have hφa_u1 : ∀ z, DifferentiableAt ℝ (fun t => qa * Ss.phiU .amp t) z :=
      fun z => (differentiableAt_const _).mul ((hphi_cl .amp).1 z).1
    have hφw_v1 : ∀ z, DifferentiableAt ℝ (fun t => qw * Ss.phiV .weak t) z :=
      fun z => (differentiableAt_const _).mul ((hphi_cl .weak).1 z).2.2.1
    have hφa_v1 : ∀ z, DifferentiableAt ℝ (fun t => qa * Ss.phiV .amp t) z :=
      fun z => (differentiableAt_const _).mul ((hphi_cl .amp).1 z).2.2.1
    have hφw_u2 : DifferentiableAt ℝ (deriv (fun t => qw * Ss.phiU .weak t)) x := by
      have : deriv (fun t => qw * Ss.phiU .weak t) = fun t => qw * deriv (Ss.phiU .weak) t :=
        funext fun t => deriv_const_mul_field qw
      rw [this]; exact (differentiableAt_const _).mul ((hphi_cl .weak).1 x).2.1
    have hφa_u2 : DifferentiableAt ℝ (deriv (fun t => qa * Ss.phiU .amp t)) x := by
      have : deriv (fun t => qa * Ss.phiU .amp t) = fun t => qa * deriv (Ss.phiU .amp) t :=
        funext fun t => deriv_const_mul_field qa
      rw [this]; exact (differentiableAt_const _).mul ((hphi_cl .amp).1 x).2.1
    have hφw_v2 : DifferentiableAt ℝ (deriv (fun t => qw * Ss.phiV .weak t)) x := by
      have : deriv (fun t => qw * Ss.phiV .weak t) = fun t => qw * deriv (Ss.phiV .weak) t :=
        funext fun t => deriv_const_mul_field qw
      rw [this]; exact (differentiableAt_const _).mul ((hphi_cl .weak).1 x).2.2.2.1
    have hφa_v2 : DifferentiableAt ℝ (deriv (fun t => qa * Ss.phiV .amp t)) x := by
      have : deriv (fun t => qa * Ss.phiV .amp t) = fun t => qa * deriv (Ss.phiV .amp) t :=
        funext fun t => deriv_const_mul_field qa
      rw [this]; exact (differentiableAt_const _).mul ((hphi_cl .amp).1 x).2.2.2.1
    have hsub1_u1 : ∀ z, DifferentiableAt ℝ (fun t => ys.augUu ν ρ χ F t - qw * Ss.phiU .weak t) z :=
      fun z => (haug_C2.1 z).sub (hφw_u1 z)
    have hsub1_u2 : DifferentiableAt ℝ (deriv (fun t => ys.augUu ν ρ χ F t - qw * Ss.phiU .weak t)) x := by
      have : deriv (fun t => ys.augUu ν ρ χ F t - qw * Ss.phiU .weak t) =
          fun t => deriv (ys.augUu ν ρ χ F) t - deriv (fun w => qw * Ss.phiU .weak w) t :=
        funext fun t => ((haug_C2.1 t).hasDerivAt.sub (hφw_u1 t).hasDerivAt).deriv
      rw [this]; exact (haug_C2.2.1 x).sub hφw_u2
    have hsub1_v1 : ∀ z, DifferentiableAt ℝ (fun t => ys.augUv ν ρ χ T t - qw * Ss.phiV .weak t) z :=
      fun z => (haug_C2.2.2.1 z).sub (hφw_v1 z)
    have hsub1_v2 : DifferentiableAt ℝ (deriv (fun t => ys.augUv ν ρ χ T t - qw * Ss.phiV .weak t)) x := by
      have : deriv (fun t => ys.augUv ν ρ χ T t - qw * Ss.phiV .weak t) =
          fun t => deriv (ys.augUv ν ρ χ T) t - deriv (fun w => qw * Ss.phiV .weak w) t :=
        funext fun t => ((haug_C2.2.2.1 t).hasDerivAt.sub (hφw_v1 t).hasDerivAt).deriv
      rw [this]; exact (haug_C2.2.2.2 x).sub hφw_v2
    constructor
    · change linOpPtU ν (y.β s)
        (fun z => (ys.augUu ν ρ χ F z - qw * Ss.phiU .weak z) - qa * Ss.phiU .amp z)
        (fun z => (ys.augUv ν ρ χ T z - qw * Ss.phiV .weak z) - qa * Ss.phiV .amp z) x = _
      rw [linOpPtU_sub_global hsub1_u1 hφa_u1 hsub1_u2 hφa_u2,
        linOpPtU_sub_global haug_C2.1 hφw_u1 (haug_C2.2.1 x) hφw_u2,
        linOpPtU_const_mul, linOpPtU_const_mul,
        ((hphi_cl .weak).1 x).2.2.2.2.1, ((hphi_cl .amp).1 x).2.2.2.2.1]
    · change linOpPtV ν (y.β s)
        (fun z => (ys.augUu ν ρ χ F z - qw * Ss.phiU .weak z) - qa * Ss.phiU .amp z)
        (fun z => (ys.augUv ν ρ χ T z - qw * Ss.phiV .weak z) - qa * Ss.phiV .amp z) x = _
      rw [linOpPtV_sub_global hsub1_v1 hφa_v1 hsub1_v2 hφa_v2,
        linOpPtV_sub_global haug_C2.2.2.1 hφw_v1 (haug_C2.2.2.2 x) hφw_v2,
        linOpPtV_const_mul, linOpPtV_const_mul,
        ((hphi_cl .weak).1 x).2.2.2.2.2.1, ((hphi_cl .amp).1 x).2.2.2.2.2.1]
  have hRu_d : HasDerivAt (fun t => if ht : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T ht x else 0)
      (linOpPtU ν (y.β s) Ru Rv x + ε * Ru x + J * dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ s hβ x) s := by
    have hq_w := hq_deriv .weak (by simp [centralModes])
    have hq_a := hq_deriv .amp (by simp [centralModes])
    have hφ_w := hφu_d .weak (by simp [centralModes])
    have hφ_a := hφu_d .amp (by simp [centralModes])
    have hraw := (hU_deriv.1.sub (hq_w.mul hφ_w)).sub (hq_a.mul hφ_a)
    refine (hraw.congr_of_eventuallyEq hRu_ev).congr_deriv ?_
    simp only [hβ, ↓reduceDIte]
    unfold dividedH_u' projPhiDotU
    simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
    rw [hpsiDot_U .weak (by simp [centralModes]), hpsiDot_U .amp (by simp [centralModes]), hlin_diff.1]
    have hRu_at : Ru x = ys.augUu ν ρ χ F x - ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak x -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.phiU .amp x := rfl
    rw [hRu_at]
    dsimp only [ys, ε, J, Ss]
    have hJne' : y.factorJ ν ρ s₀ s ≠ 0 := hJ_pos.ne'
    field_simp [hJne']; ring
  have hRv_d : HasDerivAt (fun t => if ht : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T ht x else 0)
      (linOpPtV ν (y.β s) Ru Rv x + ε * Rv x + J * dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ s hβ x) s := by
    have hq_w := hq_deriv .weak (by simp [centralModes])
    have hq_a := hq_deriv .amp (by simp [centralModes])
    have hφ_w := hφv_d .weak (by simp [centralModes])
    have hφ_a := hφv_d .amp (by simp [centralModes])
    have hraw := (hU_deriv.2.sub (hq_w.mul hφ_w)).sub (hq_a.mul hφ_a)
    refine (hraw.congr_of_eventuallyEq hRv_ev).congr_deriv ?_
    simp only [hβ, ↓reduceDIte]
    unfold dividedH_v' projPhiDotV
    simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
    rw [hpsiDot_U .weak (by simp [centralModes]), hpsiDot_U .amp (by simp [centralModes]), hlin_diff.2]
    have hRv_at : Rv x = ys.augUv ν ρ χ T x - ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak x -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.phiV .amp x := rfl
    rw [hRv_at]
    dsimp only [ys, ε, J, Ss]
    have hJne' : y.factorJ ν ρ s₀ s ≠ 0 := hJ_pos.ne'
    field_simp [hJne']; ring
  have hRu_div_ev : (fun t => if ht : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T ht x / y.factorJ ν ρ s₀ t else 0) =ᶠ[𝓝 s]
      (fun t => (if ht : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T ht x else 0) / y.factorJ ν ρ s₀ t) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    have hβt : βmin ≤ y.β t := le_trans hβstar_ge_min (hβ_ge t (Ioo_subset_Icc_self ht))
    simp [hβt]
  have hRv_div_ev : (fun t => if ht : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T ht x / y.factorJ ν ρ s₀ t else 0) =ᶠ[𝓝 s]
      (fun t => (if ht : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T ht x else 0) / y.factorJ ν ρ s₀ t) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    have hβt : βmin ≤ y.β t := le_trans hβstar_ge_min (hβ_ge t (Ioo_subset_Icc_self ht))
    simp [hβt]
  refine ⟨hRu_d, hRv_d, ?_, ?_⟩
  · refine ((hRu_d.div hdJ hJ_pos.ne').congr_of_eventuallyEq hRu_div_ev).congr_deriv ?_
    simp only [hβ, ↓reduceDIte]
    rw [linOpPtU_div_const]
    dsimp only [Ru, Rv, J, ε, ys]
    have hJne' : y.factorJ ν ρ s₀ s ≠ 0 := hJ_pos.ne'
    field_simp [hJne']; ring
  · refine ((hRv_d.div hdJ hJ_pos.ne').congr_of_eventuallyEq hRv_div_ev).congr_deriv ?_
    simp only [hβ, ↓reduceDIte]
    rw [linOpPtV_div_const]
    dsimp only [Ru, Rv, J, ε, ys]
    have hJne' : y.factorJ ν ρ s₀ s ≠ 0 := hJ_pos.ne'
    field_simp [hJne']; ring

/-! ### Section 2: A2c — `#39 fimiv7:unstableODE` (`fimiv7_unstableODE_final`) -/

set_option maxHeartbeats 1200000 in
/-- **Headline A2c (`#39 fimiv7:unstableODE`, paper line 26881) for `PF`**:
adapts `DynVIIA2.fimiv7_unstableODE_of` to `FinM3.mode_classical_C1_final_proved Φ` (using the
strict `b = a / 2 < a` Gaussian slack from `strict_memLp_half_of_final Φ`) and
`FinD5.aug_classical_duhamel_proved Φ`. Completely unconditional for `Φ : FinalData ν wPin`! -/
theorem fimiv7_unstableODE_of_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (R : ℝ) (χ : ℝ → ℝ)
    (hC1 : M.mode_classical_C1_final PF)
    (hStrict : StrictMemLpHalf PF)
    (hDuh : Need.aug_classical_duhamel PF ρ R χ) :
    fimiv7_unstableODE_statement' PF ρ R χ := by
  intro hρ hR hχ
  obtain ⟨βspec, hβspec_ge, hspec⟩ := fimiv7_spectral_proved PF
  obtain ⟨βFa, _hβFa1, hFa_ell⟩ := refColAt_ouRep_and_ell_eq_one PF.hwPin
  obtain ⟨βm, hβm_ge, hm⟩ := hC1
  obtain ⟨βhalf, _, hhalf⟩ := hStrict
  obtain ⟨βd, hβd_ge, hd⟩ := hDuh hρ hR hχ
  set βstar : ℝ := max (max βspec βFa) (max (max βm βhalf) βd)
  have hβstar_ge : βmin ≤ βstar := le_trans hβd_ge (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨βstar, hβstar_ge, fun F₀ T₀ F T τmax y s₀ S hctx hβ_ge hH3 s hs hβs => ?_⟩
  have hs_cc : s ∈ Icc s₀ S := Ioo_subset_Icc_self hs
  have hβ_spec : βspec ≤ y.β s :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hβ_ge s hs_cc)
  have hβ_Fa : βFa ≤ y.β s :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hβ_ge s hs_cc)
  have hβ_m : ∀ t ∈ Icc s₀ S, βm ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) (hβ_ge t ht)
  have hβ_half : βhalf ≤ y.β s :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) (hβ_ge s hs_cc)
  have hβ_d : ∀ t ∈ Icc s₀ S, βd ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hβ_ge t ht)
  set ys := y.state s
  set as := refA ν (y.β s)
  set Ds := PF.coupled (y.β s) hβs
  set Ss := PF.five (y.β s) hβs
  set Js := y.factorJ ν ρ s₀ s
  set barRu := fun x => ys.remRu PF ρ χ F T hβs x / Js
  set barRv := fun x => ys.remRv PF ρ χ F T hβs x / Js
  obtain ⟨_, hpsi_cl, htraj⟩ := hm (y.β s) hβs (hβ_m s hs_cc)
  obtain ⟨_, _, _, _, _, hzeta_d⟩ := htraj hρ hR hχ hctx hβ_m hs rfl
  obtain ⟨has_pos, hphi_half, _, htraj_half⟩ := hhalf (y.β s) hβs hβ_half
  obtain ⟨_, _, _, _, _, _, hbarRu_half0, hbarRv_half0⟩ := htraj_half hR hχ hctx hs_cc rfl
  have hbarRu_half : MemLp (fun x => (barRu x : ℂ)) 2 (ouMeasure (as / 2)) := by
    convert hbarRu_half0 using 1; funext x; dsimp only [barRu, Js, ys]; push_cast; rfl
  have hbarRv_half : MemLp (fun x => (barRv x : ℂ)) 2 (ouMeasure (as / 2)) := by
    convert hbarRv_half0 using 1; funext x; dsimp only [barRv, Js, ys]; push_cast; rfl
  have hphi_mem : ∀ i : ModeIdx,
      MemLp (fun z => (Ss.phiU i z : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun z => (Ss.phiV i z : ℂ)) 2 (ouMeasure as) := fun i =>
    ⟨memLp_ouMeasure_mono (half_lt_self has_pos).le (hphi_half i).1,
     memLp_ouMeasure_mono (half_lt_self has_pos).le (hphi_half i).2⟩
  have hbarR_mem : MemLp (fun z => (barRu z : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun z => (barRv z : ℂ)) 2 (ouMeasure as) :=
    ⟨memLp_ouMeasure_mono (half_lt_self has_pos).le hbarRu_half,
     memLp_ouMeasure_mono (half_lt_self has_pos).le hbarRv_half⟩
  have hpart1 : ∀ j ∈ unstableModes,
      psiDotFn PF (y.β s) j barRu barRv =
        -(modeGamma PF (y.β s) j *
          (if ht : βmin ≤ y.β s then (PF.five (y.β s) ht).psiFn j barRu barRv else 0)) +
          modeLdotSjR PF (y.β s) hβs j barRu barRv ∧
      HasDerivAt (fun t => if ht : βmin ≤ y.β t then
          (PF.five (y.β t) ht).psiFn j
            (fun x => (y.state t).remRu PF ρ χ F T ht x / y.factorJ ν ρ s₀ t)
            (fun x => (y.state t).remRv PF ρ χ F T ht x / y.factorJ ν ρ s₀ t)
          else 0)
        (Ss.eig j * (if ht : βmin ≤ y.β s then (PF.five (y.β s) ht).psiFn j barRu barRv else 0) +
          Ss.psiFn j (dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ s hβs)
            (dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ s hβs) +
          ys.speedE ν ρ * psiDotFn PF (y.β s) j barRu barRv) s := by
    intro j hj
    simp only [hβs, ↓reduceDIte]
    refine ⟨?_, hzeta_d j hj⟩
    have hadd := (hpsi_cl j).1
    have hsmul := (hpsi_cl j).2.1
    have hbi := (hpsi_cl j).2.2.1 j
    have heig_d := (hpsi_cl j).2.2.2 barRu barRv
      ⟨as / 2, half_pos has_pos, half_lt_self has_pos, hbarRu_half, hbarRv_half⟩
    set ζj := Ss.psiFn j barRu barRv
    have hneg_eq_u : (fun x => -(barRu x - ζj * Ss.phiU j x)) =
        (fun x => (-1 : ℝ) * barRu x + ζj * Ss.phiU j x) := funext fun x => by ring
    have hneg_eq_v : (fun x => -(barRv x - ζj * Ss.phiV j x)) =
        (fun x => (-1 : ℝ) * barRv x + ζj * Ss.phiV j x) := funext fun x => by ring
    rw [hneg_eq_u, hneg_eq_v] at heig_d
    have hm_neg_u : MemLp (fun x => (((-1 : ℝ) * barRu x : ℝ) : ℂ)) 2 (ouMeasure (as / 2)) := by
      convert hbarRu_half.const_mul (-1 : ℂ) using 1; funext x; push_cast; ring
    have hm_neg_v : MemLp (fun x => (((-1 : ℝ) * barRv x : ℝ) : ℂ)) 2 (ouMeasure (as / 2)) := by
      convert hbarRv_half.const_mul (-1 : ℂ) using 1; funext x; push_cast; ring
    have hm_φ_u : MemLp (fun x => (((ζj * Ss.phiU j x : ℝ) : ℂ))) 2 (ouMeasure (as / 2)) := by
      convert (hphi_half j).1.const_mul (ζj : ℂ) using 1; funext x; push_cast; ring
    have hm_φ_v : MemLp (fun x => (((ζj * Ss.phiV j x : ℝ) : ℂ))) 2 (ouMeasure (as / 2)) := by
      convert (hphi_half j).2.const_mul (ζj : ℂ) using 1; funext x; push_cast; ring
    have hadd_eq := hadd (fun x => (-1 : ℝ) * barRu x) (fun x => (-1 : ℝ) * barRv x)
      (fun x => ζj * Ss.phiU j x) (fun x => ζj * Ss.phiV j x)
      ⟨as / 2, half_pos has_pos, half_lt_self has_pos, hm_neg_u, hm_neg_v⟩
      ⟨as / 2, half_pos has_pos, half_lt_self has_pos, hm_φ_u, hm_φ_v⟩
    have hsm1_eq := hsmul (-1 : ℝ) barRu barRv hbarR_mem.1 hbarR_mem.2
    have hsm2_eq := hsmul ζj (Ss.phiU j) (Ss.phiV j) (hphi_mem j).1 (hphi_mem j).2
    rw [hadd_eq, hsm1_eq, hsm2_eq, hbi] at heig_d
    unfold modeGamma modeLdotSjR
    simp only [hβs, ↓reduceDIte]
    linarith
  obtain ⟨⟨hxD, hx_deriv⟩, hG_cont, hbar_cont0, hf_int⟩ :=
    hd F₀ T₀ F T τmax y s₀ S hctx hβ_d hH3 s hs hβs
  set barState : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then
      let Jt := y.factorJ ν ρ s₀ t
      ((R10.toLpOU as (fun x => ((y.state t).filtWu PF ρ χ F T ht x / Jt : ℂ)),
        R10.toLpOU as (fun x => ((y.state t).filtWv PF ρ χ F T ht x / Jt : ℂ))),
       ((y.k t / Jt : ℝ) : ℂ))
    else (0, 0)
  set G : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht else 0
  set fCausal : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then
      Ss.causalKernel (s - t) (frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht)
    else 0
  have hf_eq_G : ∀ t, fCausal t = Ss.causalKernel (s - t) (G t) := fun t => by
    dsimp only [fCausal, G]
    split_ifs with ht
    · rfl
    · unfold FiveModeData.causalKernel; split_ifs <;> simp
  have hf_int' : IntegrableOn fCausal (Icc s₀ s) :=
    hf_int.congr_fun (fun t _ => (hf_eq_G t).symm) measurableSet_Icc
  refine ⟨hpart1, hf_int', ?_⟩
  obtain ⟨_, _, _, hspec_unst⟩ := hspec (y.β s) hβs hβ_spec
  let ι := {j : ModeIdx // j ∈ unstableModes}
  let Φu : ι → SemigroupReal.augDom Ds.ha := fun j =>
    ⟨Ss.PhiAug j.1, (hspec_unst j.1 j.2).1.choose⟩
  let Ψu : ι → AugSpace as →L[ℝ] ℝ := fun j =>
    Complex.reCLM.comp ((Ss.PsiAug j.1).restrictScalars ℝ)
  let lam : ι → ℝ := fun j => Ss.eig j.1
  have hΦ_eig : ∀ j : ι, Ss.augLinOp (Φu j) = (lam j : ℂ) • (Φu j : AugSpace as) :=
    fun j => (hspec_unst j.1 j.2).1.choose_spec
  have hΨ_eig : ∀ (j : ι) (u : SemigroupReal.augDom Ds.ha),
      Ψu j (Ss.augLinOp u) = lam j * Ψu j (u : AugSpace as) := fun j u => by
    change (Ss.PsiAug j.1 (Ss.augLinOp u)).re = Ss.eig j.1 * (Ss.PsiAug j.1 (u : AugSpace as)).re
    rw [(hspec_unst j.1 j.2).2.1 u, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hPsi_real : ∀ (j : ModeIdx) (hj : j ∈ unstableModes) (u v : ℝ → ℝ) (r : ℝ),
      Ss.PsiAug j ((R10.toLpOU as (fun x => (u x : ℂ)), R10.toLpOU as (fun x => (v x : ℂ))), (r : ℂ)) =
        (((Ss.PsiAug j ((R10.toLpOU as (fun x => (u x : ℂ)), R10.toLpOU as (fun x => (v x : ℂ))), (r : ℂ))).re : ℝ) : ℂ) := by
    intro j hj u v r
    rw [(hspec_unst j hj).2.2.2.1]
    have h1 := fiveMode_psi_ofReal_eq Ss j u v
    have h2 := fiveMode_psi_ofReal_eq Ss j (refFaU ν (y.β s)) (refFaV ν (y.β s))
    have hFa_eq : refColAt ν (y.β s) as =
        (R10.toLpOU as (fun x => (refFaU ν (y.β s) x : ℂ)),
         R10.toLpOU as (fun x => (refFaV ν (y.β s) x : ℂ))) := rfl
    rw [hFa_eq, h1, h2, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
  have hreal_smul : ∀ (r : ℝ) (v : AugSpace as), (r : ℂ) • v = r • v := fun r v => by
    rw [← Complex.coe_algebraMap, algebraMap_smul]
  have hproj_bar : ∀ t ∈ Icc s₀ S,
      Ss.projStable (barState t) = barState t - ∑ j : ι, Ψu j (barState t) • (Φu j : AugSpace as) := by
    intro t ht
    have hβt : βmin ≤ y.β t := le_trans hβstar_ge (hβ_ge t ht)
    unfold FiveModeData.projStable FiveModeData.projUnstable
    simp only [sub_apply, ContinuousLinearMap.id_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply]
    congr 1
    rw [← Finset.sum_coe_sort unstableModes]
    refine Finset.sum_congr rfl fun j _ => ?_
    change Ss.PsiAug j.1 (barState t) • Ss.PhiAug j.1 =
      (Ss.PsiAug j.1 (barState t)).re • Ss.PhiAug j.1
    dsimp only [barState]
    simp only [hβt, ↓reduceDIte]
    rw [← hreal_smul]
    congr 1
    have hr := hPsi_real j.1 j.2
      (fun x => (y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t)
      (fun x => (y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t)
      (y.k t / y.factorJ ν ρ s₀ t)
    simpa only [Complex.ofReal_div] using hr
  have hproj_G : ∀ t ∈ Icc s₀ S,
      Ss.projStable (G t) = G t - ∑ j : ι, Ψu j (G t) • (Φu j : AugSpace as) := by
    intro t ht
    have hβt : βmin ≤ y.β t := le_trans hβstar_ge (hβ_ge t ht)
    unfold FiveModeData.projStable FiveModeData.projUnstable
    simp only [sub_apply, ContinuousLinearMap.id_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply]
    congr 1
    rw [← Finset.sum_coe_sort unstableModes]
    refine Finset.sum_congr rfl fun j _ => ?_
    change Ss.PsiAug j.1 (G t) • Ss.PhiAug j.1 =
      (Ss.PsiAug j.1 (G t)).re • Ss.PhiAug j.1
    dsimp only [G]
    simp only [hβt, ↓reduceDIte]
    unfold frozenForcingF'
    rw [← hreal_smul]
    congr 1
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im]
      rw [(hspec_unst j.1 j.2).2.2.2.1, map_sub, map_smul, smul_eq_mul, sub_add_cancel,
        fiveMode_psi_ofReal_eq Ss j.1]
      simp
  have hPsi_bar_s : ∀ j : ι,
      Ψu j (barState s) = Ss.psiFn j.1 barRu barRv := fun j => by
    change (Ss.PsiAug j.1 (barState s)).re = Ss.psiFn j.1 barRu barRv
    dsimp only [barState]
    simp only [hβs, ↓reduceDIte]
    rw [(hspec_unst j.1 j.2).2.2.2.1]
    have hW_eq : (R10.toLpOU as (fun x => (ys.filtWu PF ρ χ F T hβs x / Js : ℂ)),
        R10.toLpOU as (fun x => (ys.filtWv PF ρ χ F T hβs x / Js : ℂ))) +
        ((y.k s / Js : ℝ) : ℂ) • refColAt ν (y.β s) as =
        (R10.toLpOU as (fun x => (barRu x : ℂ)), R10.toLpOU as (fun x => (barRv x : ℂ))) := by
      have hdomFa : R10.pairFormDomain Ds.ha (refColAt ν (y.β s) as) :=
        R10.pairFormDomain.of_ouDomain Ss.hFa_dom
      have hrepFa := (hFa_ell Ss hβ_Fa).1
      have hFa_ae1 : (fun x => (refFaU ν (y.β s) x : ℂ)) =ᵐ[ouMeasure as] (refColAt ν (y.β s) as).1 := by
        filter_upwards [(ouRep_spec Ds.ha hdomFa.1).2.1, ouMeasure_ae_pos as] with x hrep hx
        rw [hrep, (hrepFa x hx.le).1]
      have hFa_ae2 : (fun x => (refFaV ν (y.β s) x : ℂ)) =ᵐ[ouMeasure as] (refColAt ν (y.β s) as).2 := by
        filter_upwards [(ouRep_spec Ds.ha hdomFa.2).2.1, ouMeasure_ae_pos as] with x hrep hx
        rw [hrep, (hrepFa x hx.le).2]
      have hFa_m1 : MemLp (fun x => (refFaU ν (y.β s) x : ℂ)) 2 (ouMeasure as) :=
        (Lp.memLp _).ae_eq hFa_ae1.symm
      have hFa_m2 : MemLp (fun x => (refFaV ν (y.β s) x : ℂ)) 2 (ouMeasure as) :=
        (Lp.memLp _).ae_eq hFa_ae2.symm
      have hW_m1 : MemLp (fun x => (ys.filtWu PF ρ χ F T hβs x / Js : ℂ)) 2 (ouMeasure as) := by
        have heq : (fun x => (ys.filtWu PF ρ χ F T hβs x / Js : ℂ)) =
            (fun x => (barRu x : ℂ) - ((y.k s / Js : ℝ) : ℂ) * (refFaU ν (y.β s) x : ℂ)) :=
          funext fun x => by
            dsimp only [barRu, ys, ChartTraj.state]; unfold ChartState.filtWu; push_cast; ring
        rw [heq]; exact hbarR_mem.1.sub (hFa_m1.const_mul _)
      have hW_m2 : MemLp (fun x => (ys.filtWv PF ρ χ F T hβs x / Js : ℂ)) 2 (ouMeasure as) := by
        have heq : (fun x => (ys.filtWv PF ρ χ F T hβs x / Js : ℂ)) =
            (fun x => (barRv x : ℂ) - ((y.k s / Js : ℝ) : ℂ) * (refFaV ν (y.β s) x : ℂ)) :=
          funext fun x => by
            dsimp only [barRv, ys, ChartTraj.state]; unfold ChartState.filtWv; push_cast; ring
        rw [heq]; exact hbarR_mem.2.sub (hFa_m2.const_mul _)
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst]
        refine Lp.ext ?_
        filter_upwards [
          Lp.coeFn_add (R10.toLpOU as (fun x => (ys.filtWu PF ρ χ F T hβs x / Js : ℂ)))
            (((y.k s / Js : ℝ) : ℂ) • (refColAt ν (y.β s) as).1),
          Lp.coeFn_smul ((y.k s / Js : ℝ) : ℂ) (refColAt ν (y.β s) as).1,
          R10.toLpOU_coeFn_of_memLp hW_m1, R10.toLpOU_coeFn_of_memLp hbarR_mem.1, hFa_ae1]
          with x hadd hsmul hW hR hFa
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hW, hR, ← hFa]
        dsimp only [barRu, ys, ChartTraj.state]; unfold ChartState.filtWu; push_cast; ring
      · simp only [Prod.snd_add, Prod.smul_snd]
        refine Lp.ext ?_
        filter_upwards [
          Lp.coeFn_add (R10.toLpOU as (fun x => (ys.filtWv PF ρ χ F T hβs x / Js : ℂ)))
            (((y.k s / Js : ℝ) : ℂ) • (refColAt ν (y.β s) as).2),
          Lp.coeFn_smul ((y.k s / Js : ℝ) : ℂ) (refColAt ν (y.β s) as).2,
          R10.toLpOU_coeFn_of_memLp hW_m2, R10.toLpOU_coeFn_of_memLp hbarR_mem.2, hFa_ae2]
          with x hadd hsmul hW hR hFa
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hW, hR, ← hFa]
        dsimp only [barRv, ys, ChartTraj.state]; unfold ChartState.filtWv; push_cast; ring
    have hpsi_comb : Ss.psi j.1 (R10.toLpOU as (fun x => (ys.filtWu PF ρ χ F T hβs x / Js : ℂ)),
          R10.toLpOU as (fun x => (ys.filtWv PF ρ χ F T hβs x / Js : ℂ))) +
        ((y.k s / Js : ℝ) : ℂ) * Ss.psi j.1 (refColAt ν (y.β s) as) =
        Ss.psi j.1 (R10.toLpOU as (fun x => (barRu x : ℂ)), R10.toLpOU as (fun x => (barRv x : ℂ))) := by
      rw [← smul_eq_mul, ← map_smul, ← map_add, hW_eq]
    have hpsi_comb' : ((PF.five (y.β s) hβs).psi j.1)
          (R10.toLpOU as (fun x => ((y.state s).filtWu PF ρ χ F T hβs x : ℂ) / (y.factorJ ν ρ s₀ s : ℂ)),
           R10.toLpOU as (fun x => ((y.state s).filtWv PF ρ χ F T hβs x : ℂ) / (y.factorJ ν ρ s₀ s : ℂ))) +
        ((y.k s / y.factorJ ν ρ s₀ s : ℝ) : ℂ) * ((PF.five (y.β s) hβs).psi j.1) (refColAt ν (y.β s) as) =
        Ss.psi j.1 (R10.toLpOU as (fun x => (barRu x : ℂ)), R10.toLpOU as (fun x => (barRv x : ℂ))) := by
      simpa only [Complex.ofReal_div] using hpsi_comb
    rw [hpsi_comb']; rfl
  have hDense : Dense ((SemigroupReal.augDom Ds.ha : Submodule ℂ (AugSpace as)) : Set (AugSpace as)) :=
    SemigroupReal.dense_prod_submodule (SemigroupReal.coupledDomain_dense Ds.ha) dense_univ
  have hrep_delta : ∀ δ : ℝ, 0 < δ → δ < s - s₀ →
      barState s =
        Ss.augSemigroup (s - (s₀ + δ)) (Ss.projStable (barState (s₀ + δ))) +
        (∫ t in Icc (s₀ + δ) s, fCausal t) +
        ∑ j ∈ unstableModes, ((Ss.psiFn j barRu barRv : ℝ) : ℂ) • Ss.PhiAug j := by
    intro δ hδ0 hδ_lt
    have hsub_oo : Icc (s₀ + δ) s ⊆ Ioo s₀ S := fun t ht => ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hs.2⟩
    have hsub_cc : Icc (s₀ + δ) s ⊆ Icc s₀ S := fun t ht => Ioo_subset_Icc_self (hsub_oo ht)
    have hrep := SemigroupReal.representation_full_of_sectorial Ss.2.2.2.hresB hDense
      (Φ := Φu) (Ψ := Ψu) (lam := lam) (x := barState) (F := G)
      (s₀ := s₀ + δ) (s := s) (S := s) (by linarith) le_rfl
      hΦ_eig (fun t ht => hxD t (hsub_oo ht))
      (fun t ht => hx_deriv t (hsub_oo ht))
      (fun j t ht => hΨ_eig j ⟨barState t, hxD t (hsub_oo ht)⟩)
      (hG_cont.mono hsub_oo)
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, sub_zero] at hrep
    rw [hrep]
    have h1 : Ss.augSemigroup (s - (s₀ + δ)) (barState (s₀ + δ) - ∑ j : ι, Ψu j (barState (s₀ + δ)) • (Φu j : AugSpace as)) =
        Ss.augSemigroup (s - (s₀ + δ)) (Ss.projStable (barState (s₀ + δ))) := by
      rw [← hproj_bar (s₀ + δ) (hsub_cc ⟨le_rfl, by linarith⟩)]
    have h2 : (∫ t in (s₀ + δ)..s, Ss.augSemigroup (s - t) (G t - ∑ j : ι, Ψu j (G t) • (Φu j : AugSpace as))) =
        ∫ t in Icc (s₀ + δ) s, fCausal t := by
      rw [intervalIntegral.integral_of_le (by linarith),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      have hae : (fun t => Ss.augSemigroup (s - t) (G t - ∑ j : ι, Ψu j (G t) • (Φu j : AugSpace as))) =ᵐ[volume.restrict (Icc (s₀ + δ) s)]
          fCausal := by
        have hmem_ne : ∀ᵐ t ∂(volume.restrict (Icc (s₀ + δ) s)), t ∈ Icc (s₀ + δ) s ∧ t ≠ s := by
          filter_upwards [ae_restrict_mem measurableSet_Icc,
            (ae_iff.mpr (by simp) : ∀ᵐ t ∂volume.restrict (Icc (s₀ + δ) s), t ≠ s)]
            with t ht hne using ⟨ht, hne⟩
        filter_upwards [hmem_ne] with t ⟨ht, hne⟩
        rw [← hproj_G t (hsub_cc ht), hf_eq_G t]
        unfold FiveModeData.causalKernel
        have hpos : 0 < s - t := sub_pos.mpr (lt_of_le_of_ne ht.2 hne)
        simp [hpos]
      exact MeasureTheory.integral_congr_ae hae
    have h3 : (∑ j : ι, Ψu j (barState s) • (Φu j : AugSpace as)) =
        ∑ j ∈ unstableModes, ((Ss.psiFn j barRu barRv : ℝ) : ℂ) • Ss.PhiAug j := by
      rw [← Finset.sum_coe_sort unstableModes]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hPsi_bar_s j, ← hreal_smul]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3
  let δn : ℕ → ℝ := fun n => (s - s₀) / ((n : ℝ) + 2)
  have hδn_pos : ∀ n, 0 < δn n := fun n => div_pos (sub_pos.mpr hs.1) (by positivity)
  have hδn_lt : ∀ n, δn n < s - s₀ := fun n => by
    dsimp only [δn]
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [sub_pos.mpr hs.1]
  have hδn_tend : Tendsto δn atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h0.congr fun n => ?_
      simp only [Function.comp_apply, one_div, Nat.cast_add, Nat.cast_one]
      ring_nf
    simpa [δn, div_eq_mul_inv] using h1.const_mul (s - s₀)
  have hterm1 : Tendsto (fun n => Ss.augSemigroup (s - (s₀ + δn n)) (Ss.projStable (barState (s₀ + δn n))))
      atTop (𝓝 (Ss.augSemigroup (s - s₀) (Ss.projStable (barState s₀)))) := by
    have hbar_tend : Tendsto (fun n => Ss.projStable (barState (s₀ + δn n))) atTop
        (𝓝 (Ss.projStable (barState s₀))) := by
      have harg : Tendsto (fun n => s₀ + δn n) atTop (𝓝[≥] s₀) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using tendsto_const_nhds.add hδn_tend,
          Eventually.of_forall fun n => by simp [(hδn_pos n).le]⟩
      exact (Ss.projStable.continuous.continuousAt.tendsto).comp (hbar_cont0.tendsto.comp harg)
    have hsemi_tend : Tendsto (fun n => Ss.augSemigroup (s - (s₀ + δn n)) (Ss.projStable (barState s₀)))
        atTop (𝓝 (Ss.augSemigroup (s - s₀) (Ss.projStable (barState s₀)))) := by
      have hcont_s := Sectorial.semigroup_continuousOn Ss.2.2.2.hresB hDense (Ss.projStable (barState s₀))
      have hca : ContinuousAt (fun τ => Ss.augSemigroup τ (Ss.projStable (barState s₀))) (s - s₀) :=
        hcont_s.continuousAt (Ici_mem_nhds (sub_pos.mpr hs.1))
      have harg' : Tendsto (fun n => s - (s₀ + δn n)) atTop (𝓝 (s - s₀)) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.add hδn_tend)
      exact hca.tendsto.comp harg'
    rw [Metric.tendsto_nhds]
    intro ε hε
    set K := Sectorial.semigroupBound Ss.θB Ss.MB * Real.exp (max (Ss.ωB * (s - s₀)) 0)
    have hK_pos : 0 < K := mul_pos (Sectorial.semigroupBound_pos _ _) (Real.exp_pos _)
    have hev1 := (Metric.tendsto_nhds.mp hbar_tend) (ε / (2 * K)) (by positivity)
    have hev2 := (Metric.tendsto_nhds.mp hsemi_tend) (ε / 2) (half_pos hε)
    filter_upwards [hev1, hev2] with n h1 h2
    rw [dist_eq_norm] at h1 h2 ⊢
    have hsplit : Ss.augSemigroup (s - (s₀ + δn n)) (Ss.projStable (barState (s₀ + δn n))) -
        Ss.augSemigroup (s - s₀) (Ss.projStable (barState s₀)) =
        Ss.augSemigroup (s - (s₀ + δn n)) (Ss.projStable (barState (s₀ + δn n)) - Ss.projStable (barState s₀)) +
        (Ss.augSemigroup (s - (s₀ + δn n)) (Ss.projStable (barState s₀)) -
          Ss.augSemigroup (s - s₀) (Ss.projStable (barState s₀))) := by
      rw [map_sub]; abel
    rw [hsplit]
    have hτ_nn : 0 ≤ s - (s₀ + δn n) := by linarith [hδn_lt n]
    have hτ_le : s - (s₀ + δn n) ≤ s - s₀ := by linarith [hδn_pos n]
    have hnorm_S : ‖Ss.augSemigroup (s - (s₀ + δn n))‖ ≤ K := by
      refine (Sectorial.norm_semigroup_le Ss.2.2.2.hresB hτ_nn).trans ?_
      dsimp only [K]
      have hC := (Sectorial.semigroupBound_pos Ss.θB Ss.MB).le
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
      change Ss.ωB * (s - (s₀ + δn n)) ≤ max (Ss.ωB * (s - s₀)) 0
      rcases le_or_gt 0 Ss.ωB with hω0 | hω0
      · exact (mul_le_mul_of_nonneg_left hτ_le hω0).trans (le_max_left _ _)
      · exact (mul_nonpos_of_nonpos_of_nonneg hω0.le hτ_nn).trans (le_max_right _ _)
    have hb1 : ‖Ss.augSemigroup (s - (s₀ + δn n)) (Ss.projStable (barState (s₀ + δn n)) -
        Ss.projStable (barState s₀))‖ < ε / 2 := by
      calc ‖Ss.augSemigroup (s - (s₀ + δn n)) (Ss.projStable (barState (s₀ + δn n)) -
              Ss.projStable (barState s₀))‖
          ≤ ‖Ss.augSemigroup (s - (s₀ + δn n))‖ *
              ‖Ss.projStable (barState (s₀ + δn n)) - Ss.projStable (barState s₀)‖ :=
            (Ss.augSemigroup _).le_opNorm _
        _ ≤ K * ‖Ss.projStable (barState (s₀ + δn n)) - Ss.projStable (barState s₀)‖ :=
            mul_le_mul_of_nonneg_right hnorm_S (norm_nonneg _)
        _ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left h1 hK_pos
        _ = ε / 2 := by field_simp [hK_pos.ne']
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hterm2 : Tendsto (fun n => ∫ t in Icc (s₀ + δn n) s, fCausal t)
      atTop (𝓝 (∫ t in Icc s₀ s, fCausal t)) := by
    have heq_ind : ∀ n, (∫ t in Icc (s₀ + δn n) s, fCausal t) =
        ∫ t in Icc s₀ s, (Icc (s₀ + δn n) s).indicator fCausal t := fun n => by
      rw [setIntegral_indicator measurableSet_Icc,
        inter_eq_right.mpr (Icc_subset_Icc (by linarith [hδn_pos n]) le_rfl)]
    simp_rw [heq_ind]
    refine tendsto_integral_of_dominated_convergence (fun t => ‖fCausal t‖)
      (fun n => hf_int'.aestronglyMeasurable.indicator measurableSet_Icc)
      hf_int'.norm
      (fun n => Eventually.of_forall fun t => by
        by_cases ht : t ∈ Icc (s₀ + δn n) s <;> simp [ht])
      ?_
    have hae_gt : ∀ᵐ t ∂(volume.restrict (Icc s₀ s)), s₀ < t ∧ t ≤ s := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        (ae_iff.mpr (by simp) : ∀ᵐ t ∂volume.restrict (Icc s₀ s), t ≠ s₀)]
        with t ht hne using ⟨lt_of_le_of_ne ht.1 hne.symm, ht.2⟩
    filter_upwards [hae_gt] with t ⟨ht1, ht2⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_order.1 hδn_tend).2 (t - s₀) (sub_pos.mpr ht1)] with n hn
    have hmem : t ∈ Icc (s₀ + δn n) s := ⟨by linarith, ht2⟩
    simp [hmem]
  have hlim := (hterm1.add hterm2).add
    (tendsto_const_nhds (x := ∑ j ∈ unstableModes, ((Ss.psiFn j barRu barRv : ℝ) : ℂ) • Ss.PhiAug j))
  have hconst : (fun n => Ss.augSemigroup (s - (s₀ + δn n)) (Ss.projStable (barState (s₀ + δn n))) +
      (∫ t in Icc (s₀ + δn n) s, fCausal t) +
      ∑ j ∈ unstableModes, ((Ss.psiFn j barRu barRv : ℝ) : ℂ) • Ss.PhiAug j) =
      fun _ => barState s := funext fun n => (hrep_delta (δn n) (hδn_pos n) (hδn_lt n)).symm
  rw [hconst] at hlim
  have heq := tendsto_nhds_unique tendsto_const_nhds hlim
  simpa only [barState, fCausal, barRu, barRv, ys, Js, as, Ss, hβs, ↓reduceDIte,
    Complex.ofReal_div] using heq

/-- **Headline A2b (`#28 fimiv7:projected`, paper line 25966) for `Φ.PF`**:
fully unconditional for any `Φ : FinalData ν wPin`, `ρ : ℕ`, `R : ℝ`, `χ : ℝ → ℝ`. -/
theorem fimiv7_projected_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (R : ℝ) (χ : ℝ → ℝ) :
    fimiv7_projected_statement' Φ.PF ρ R χ :=
  fimiv7_projected_of_final Φ.PF ρ R χ
    (Dyn.VI.cutresv6_identity_proved ν ρ R χ)
    (M.mode_classical_C1_final_proved Φ)
    (strict_memLp_half_of_final Φ)

/-- **Headline A2c (`#39 fimiv7:unstableODE`, paper line 26881) for `Φ.PF`**:
fully unconditional for any `Φ : FinalData ν wPin`, `ρ : ℕ`, `R : ℝ`, `χ : ℝ → ℝ`. -/
theorem fimiv7_unstableODE_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (R : ℝ) (χ : ℝ → ℝ) :
    fimiv7_unstableODE_statement' Φ.PF ρ R χ :=
  fimiv7_unstableODE_of_final Φ.PF ρ R χ
    (M.mode_classical_C1_final_proved Φ)
    (strict_memLp_half_of_final Φ)
    (D.aug_classical_duhamel_proved Φ ρ R χ)

end ThermoBlowup.Dyn.Final.A
