/-
Copyright (c) 2026. All rights reserved.

# Lemma `fimiv7:initial`: comparison of the initial and moving scales along the chart

* `chart_eps_facts`: `ε = e + Aμ` is continuous along a chart interval of a large profile, `pe + Aμ ≤ η`
  for every prescribed `η > 0`, and `a` is increasing;
* `factorJ_spec`: `J(s₀) = 1`, `J' = εJ`;
* **`fimiv7_initial_chart`**: `Δ(s₀)J(s)e^{−ba_s(s−s₀)} ≤ Δ(s)` (paper lines 26917–26945).
-/
import ThermoBlowup.DynCutSmall
import ThermoBlowup.FluxFamily
import ThermoBlowup.FimiSpectralFamily

open Real Set Filter Topology
open ThermoBlowup.Dyn

namespace ThermoBlowup.DynCold

set_option maxHeartbeats 1000000 in
/-- **The growth rate `ε = e + Aμ` along the chart**: for large initial profiles it is continuous on the
chart interval, `0 ≤ ε`, `pe + Aμ ≤ η` for any prescribed `η > 0`, and `a` is nondecreasing. -/
theorem chart_eps_facts {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng : PosPoly) {η : ℝ} (hη : 0 < η) :
    ∃ βstar : ℝ, 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        ContinuousOn (fun s => (y.state s).eps ν ρ) (Icc s₀ s₁) ∧
        ∀ s ∈ Icc s₀ s₁, 1 ≤ refA ν (y.β s) ∧ 1 < y.β s ∧
          0 ≤ (y.state s).speedE ν ρ ∧ 0 ≤ (y.state s).A * (y.state s).mu ν ∧
          pExp ρ * (y.state s).speedE ν ρ + (y.state s).A * (y.state s).mu ν ≤ η ∧
          ∃ a' : ℝ, HasDerivAt (refA ν) a' (y.β s) ∧ 0 < a' := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hp0 : 0 < pExp ρ := by linarith
  obtain ⟨β₁, hβ₁, h1⟩ := chart_scalar_facts hν1 hν2 hρ hKm hKmp M₀ Ng 1
  obtain ⟨β₂, h2⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₃, hβ₃, h3⟩ := fam_point canonColdFamily
  obtain ⟨β₄, hβ₄, h4⟩ := posPoly_prod_small Ng (PosPoly.const 1 one_pos) 0 (pExp ρ) hp0.le
    (κ := pExp ρ) (η := η / 2) hp0 (by linarith)
  obtain ⟨β₅, h5⟩ := eventually_atTop.mp ((tendsto_order.1 (FimiSpec.pow_div_scale hνI 3)).2
    (η / (2 * (Real.exp 2 * (16 * Real.exp 7)))) (by positivity))
  refine ⟨max β₁ (max (max β₂ β₃) (max β₄ β₅)), lt_of_lt_of_le hβ₁ (le_max_left _ _), ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hβ hctx hH1
  simp only [max_le_iff] at hβ
  obtain ⟨b1, ⟨b2, b3⟩, b4, b5⟩ := hβ
  have hsc := h1 F₀ T₀ F T τmax y s₀ s₁ b1 hctx hH1
  have hmono := beta_mono hctx (by linarith) (fun t ht => (hH1 t ht).2.2.1)
  have hpt : ∀ s ∈ Icc s₀ s₁, 1 ≤ refA ν (y.β s) ∧ 1 < y.β s ∧ 0 < refMu ν (y.β s) ∧
      ContinuousAt (refA ν) (y.β s) ∧ ContinuousAt (refMu ν) (y.β s) ∧
      (∃ a' : ℝ, HasDerivAt (refA ν) a' (y.β s) ∧ 0 < a') ∧
      pExp ρ * (y.state s).speedE ν ρ + (y.state s).A * (y.state s).mu ν ≤ η := by
    intro s hs
    have hβs := hmono s hs
    have F0 := h2 (y.β s) (b2.trans hβs) ν hνI
    obtain ⟨-, -, d1, -, -, d2, -, d3, -⟩ := h3 (y.β s) (b3.trans hβs) ν hνI
    have ha : (50000 : ℝ) ≤ refA ν (y.β s) := F0.ha
    have hβ1 : 1 < y.β s := F0.hβ
    have hβ0 : 0 < y.β s := by linarith
    obtain ⟨a', e1, e2, -⟩ := F0.hda
    refine ⟨by linarith, hβ1, d3, d1.continuousAt, d2.continuousAt, ⟨a', e1, ?_⟩, ?_⟩
    · by_contra hneg
      have : y.β s * a' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ0.le (not_lt.mp hneg)
      linarith
    · -- the size of `e` and of `Aμ`
      obtain ⟨-, -, -, hh, -⟩ := hsc s hs
      obtain ⟨-, -, he0, he1, -⟩ := hH1 s hs
      have halog : refA ν (y.β s) ≤ 3 * Real.log (y.β s) := F0.halog
      have q1 := h4 (y.β s) (b4.trans hβs) _ (by linarith : 1 ≤ refA ν (y.β s)) halog
      rw [PosPoly.eval_const, mul_one, pow_zero, mul_one] at q1
      have q2 : pExp ρ * (y.state s).speedE ν ρ ≤ η / 2 := by
        have : pExp ρ * (y.state s).speedE ν ρ ≤
            pExp ρ * (Ng.eval (refA ν (y.β s)) * y.β s ^ (-pExp ρ)) :=
          mul_le_mul_of_nonneg_left he1 hp0.le
        linarith
      have hP0 : 0 < Dyn.refP ν (y.β s) := by
        have : (10 : ℝ) ^ 8 ≤ Dyn.refP ν (y.β s) := F0.hPb
        linarith [(by norm_num : (0 : ℝ) < 10 ^ 8)]
      have q3 := h5 (y.β s) (b5.trans hβs)
      have hmuP : refMu ν (y.β s) * Dyn.refP ν (y.β s) ≤
          16 * Real.exp 7 * refA ν (y.β s) ^ 3 * y.β s ^ (1 - 1 / ν) := F0.hmuP
      have hpow : y.β s ^ (1 - 1 / ν) ≤ 1 := by
        refine Real.rpow_le_one_of_one_le_of_nonpos hβ1.le ?_
        have : 1 ≤ 1 / ν := by rw [le_div_iff₀ (by linarith)]; linarith
        linarith
      have q4 : refMu ν (y.β s) ≤ 16 * Real.exp 7 * (refA ν (y.β s) ^ 3 / Dyn.refP ν (y.β s)) := by
        rw [← mul_div_assoc, le_div_iff₀ hP0]
        refine hmuP.trans ?_
        exact mul_le_of_le_one_right (by positivity) hpow
      have hA : (y.state s).A ≤ Real.exp 2 := by
        show Real.exp (2 * y.h s) ≤ Real.exp 2
        exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hh).2])
      have hA0 : 0 < (y.state s).A := Real.exp_pos _
      have q5 : (y.state s).A * (y.state s).mu ν ≤ η / 2 := by
        have r1 : (y.state s).A * (y.state s).mu ν ≤ Real.exp 2 *
            (16 * Real.exp 7 * (refA ν (y.β s) ^ 3 / Dyn.refP ν (y.β s))) :=
          mul_le_mul hA q4 d3.le (Real.exp_pos _).le
        have hc : 0 < Real.exp 2 * (16 * Real.exp 7) := by positivity
        rw [lt_div_iff₀ (by positivity)] at q3
        linarith
      linarith
  refine ⟨?_, fun s hs => ?_⟩
  · -- continuity of `ε`
    have cA : ContinuousOn (fun s => (y.state s).A) (Icc s₀ s₁) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hctx.cont_h)
    have ca : ContinuousOn (fun s => refA ν (y.β s)) (Icc s₀ s₁) := fun s hs =>
      ((hpt s hs).2.2.2.1).comp_continuousWithinAt (hctx.cont_β s hs)
    have cμ : ContinuousOn (fun s => refMu ν (y.β s)) (Icc s₀ s₁) := fun s hs =>
      ((hpt s hs).2.2.2.2.1).comp_continuousWithinAt (hctx.cont_β s hs)
    have cB : ContinuousOn (fun s => (y.state s).B ρ) (Icc s₀ s₁) := by
      intro s hs
      have hK : 0 < y.K s := by have := (hH1 s hs).1; linarith
      have hβ0 : 0 < y.β s := by linarith [(hpt s hs).2.1]
      show ContinuousWithinAt (fun s => (y.β s / (ρ * y.K s)) ^ pExp ρ) (Icc s₀ s₁) s
      have hρ0 : (0 : ℝ) < ρ := by linarith
      have hρK : 0 < (ρ : ℝ) * y.K s := mul_pos hρ0 hK
      exact ((hctx.cont_β s hs).div (continuousWithinAt_const.mul (hctx.cont_K s hs)) hρK.ne').rpow_const
        (Or.inl (div_pos hβ0 hρK).ne')
    have cW : ContinuousOn (fun s => calWdot (y.β s)) (Icc s₀ s₁) := by
      intro s hs
      have hβ1 := (hpt s hs).2.1
      refine continuousWithinAt_const.add (continuousWithinAt_const.div
        ((hctx.cont_β s hs).log (by linarith)) (Real.log_pos hβ1).ne')
    have hden : ∀ s ∈ Icc s₀ s₁, pExp ρ * (y.state s).B ρ - calWdot (y.β s) ≠ 0 := by
      intro s hs
      obtain ⟨-, k1, k2, -, -, -, -, k3, -⟩ := hsc s hs
      have k4 : calWdot (y.β s) ≤ 4 := by
        unfold calWdot
        have : 2 / Real.log (y.β s) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        linarith
      have k5 : (y.state s).B ρ ≤ pExp ρ * (y.state s).B ρ := by
        have k6 : 0 ≤ (y.state s).B ρ := by
          refine le_trans ?_ k3; positivity
        exact le_mul_of_one_le_left k6 hp1.le
      have k7 : 7 * 18 * 1 ≤ 7 * y.β s * Real.log (y.β s) :=
        mul_le_mul (mul_le_mul_of_nonneg_left k1 (by norm_num)) k2 (by norm_num) (by positivity)
      exact ne_of_gt (by linarith)
    exact ((cA.mul ((continuousOn_const.mul ca).sub ((continuousOn_const.mul cB).mul cμ))).div
      ((continuousOn_const.mul cB).sub cW) hden).add (cA.mul cμ)
  · obtain ⟨p1, p2, p3, -, -, p4, p5⟩ := hpt s hs
    exact ⟨p1, p2, (hH1 s hs).2.2.1, mul_nonneg (Real.exp_pos _).le p3.le, p5, p4⟩

/-- `J(s₀) = 1` and `J' = εJ` on the chart interval. -/
theorem factorJ_spec {ν : ℝ} {ρ : ℕ} {y : ChartTraj} {s₀ s₁ : ℝ}
    (hc : ContinuousOn (fun s => (y.state s).eps ν ρ) (Icc s₀ s₁)) :
    y.factorJ ν ρ s₀ s₀ = 1 ∧ (∀ s, 0 < y.factorJ ν ρ s₀ s) ∧
      ContinuousOn (fun s => ∫ t in s₀..s, (y.state t).eps ν ρ) (Icc s₀ s₁) ∧
      ∀ s ∈ Ioo s₀ s₁,
        HasDerivAt (fun s => ∫ t in s₀..s, (y.state t).eps ν ρ) ((y.state s).eps ν ρ) s ∧
        HasDerivAt (y.factorJ ν ρ s₀) ((y.state s).eps ν ρ * y.factorJ ν ρ s₀ s) s := by
  refine ⟨?_, fun s => Real.exp_pos _, ?_, fun s hs => ?_⟩
  · unfold ChartTraj.factorJ
    rw [intervalIntegral.integral_same, Real.exp_zero]
  · rcases le_or_gt s₀ s₁ with h | h
    · have := intervalIntegral.continuousOn_primitive_interval
        (f := fun t => (y.state t).eps ν ρ) (a := s₀) (b := s₁)
        (by rw [uIcc_of_le h]; exact hc.integrableOn_compact (μ := MeasureTheory.volume) isCompact_Icc)
      rwa [uIcc_of_le h] at this
    · rw [Icc_eq_empty (not_le.mpr h)]; exact continuousOn_empty _
  · have h1 : HasDerivAt (fun s => ∫ t in s₀..s, (y.state t).eps ν ρ) ((y.state s).eps ν ρ) s := by
      have hi : IntervalIntegrable (fun t => (y.state t).eps ν ρ) MeasureTheory.volume s₀ s :=
        (hc.mono (by rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le)).intervalIntegrable
      have hcs : ContinuousAt (fun t => (y.state t).eps ν ρ) s :=
        (hc s ⟨hs.1.le, hs.2.le⟩).continuousAt (Icc_mem_nhds hs.1 hs.2)
      refine intervalIntegral.integral_hasDerivAt_right hi ?_ hcs
      exact ContinuousOn.stronglyMeasurableAtFilter (μ := MeasureTheory.volume) isOpen_Ioo
        (hc.mono Ioo_subset_Icc_self) s hs
    refine ⟨h1, ?_⟩
    have h2 := h1.exp
    rw [mul_comm] at h2
    exact h2

set_option maxHeartbeats 1000000 in
/-- **Lemma `fimiv7:initial` (Comparison of the initial and moving scales)** along the chart of the
physical solution, for the constructed family. Under the chart bounds (H1), for each fixed `b > 0` there is
a threshold such that if `β(s₀)` is beyond it, then
`Δ(s₀)J(s)e^{−ba_s(s−s₀)} ≤ Δ(s)` for all `s ≥ s₀` in the chart interval, where `J(s₀) = 1` and
`J'/J = ε = e + Aμ`. The threshold does not depend on the interval, the solution or the trajectory. -/
theorem fimiv7_initial_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng : PosPoly) {b : ℝ} (hb : 0 < b) :
    ∃ βstar : ℝ, 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (y.factorJ ν ρ s₀ s₀ = 1 ∧ ContinuousOn (y.factorJ ν ρ s₀) (Icc s₀ s₁) ∧
          ∀ s ∈ Ioo s₀ s₁, HasDerivAt (y.factorJ ν ρ s₀)
            ((y.state s).eps ν ρ * y.factorJ ν ρ s₀ s) s) ∧
        ∀ s ∈ Icc s₀ s₁,
          deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀) * y.factorJ ν ρ s₀ s *
              Real.exp (-(b * refA ν (y.β s) * (s - s₀))) ≤
            deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) := by
  obtain ⟨βstar, hβstar, h1⟩ := chart_eps_facts hν1 hν2 hρ hKm hKmp M₀ Ng hb
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  refine ⟨βstar, hβstar, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hβ hctx hH1
  obtain ⟨hc, hpt⟩ := h1 F₀ T₀ F T τmax y s₀ s₁ hβ hctx hH1
  obtain ⟨j1, j2, j3, j4⟩ := factorJ_spec hc
  refine ⟨⟨j1, Real.continuous_exp.comp_continuousOn j3, fun s hs => (j4 s hs).2⟩, ?_⟩
  have hΔ0 : ∀ s ∈ Icc s₀ s₁, 0 < deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) := by
    intro s hs
    obtain ⟨p1, p2, -⟩ := hpt s hs
    exact mul_pos (M₀.eval_pos (by linarith)) (Real.rpow_pos_of_pos (by linarith) _)
  have hMβ := beta_mono hctx (by linarith) (fun t ht => (hH1 t ht).2.2.1)
  -- `a` is nondecreasing along the chart
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = refA ν (y.β s₀) := ⟨_, rfl⟩
  have hca : ContinuousOn (fun s => refA ν (y.β s)) (Icc s₀ s₁) := fun s hs => by
    obtain ⟨-, -, -, -, -, a', e1, -⟩ := hpt s hs
    exact e1.continuousAt.comp_continuousWithinAt (hctx.cont_β s hs)
  have hda : ∀ s ∈ Ioo s₀ s₁, ∃ d : ℝ, HasDerivAt (fun s => refA ν (y.β s)) d s ∧ 0 ≤ d := by
    intro s hs
    obtain ⟨-, p2, p3, -, -, a', e1, e2⟩ := hpt s ⟨hs.1.le, hs.2.le⟩
    have hβ0 : 0 < y.β s := by linarith
    have h3 : 0 ≤ (y.state s).phiBeta ν ρ := mul_nonneg hβ0.le p3
    exact ⟨_, e1.comp s (hctx.dβ s hs), mul_nonneg e2.le h3⟩
  have hamono : MonotoneOn (fun s => refA ν (y.β s)) (Icc s₀ s₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hca ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨d, h, -⟩ := hda s hs
      exact h.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨d, h, h0⟩ := hda s hs
      rw [h.deriv]; exact h0
  -- `G = log Δ − ∫ε + ba₀(s − s₀)` is nondecreasing
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun s => Real.log (M₀.eval (refA ν (y.β s))) +
      (1 - pExp ρ) * Real.log (y.β s) - (∫ t in s₀..s, (y.state t).eps ν ρ) + b * a₀ * (s - s₀) :=
    ⟨_, rfl⟩
  have hM0 : ∀ s ∈ Icc s₀ s₁, 0 < M₀.eval (refA ν (y.β s)) := fun s hs =>
    M₀.eval_pos (by linarith [(hpt s hs).1])
  have hcG : ContinuousOn G (Icc s₀ s₁) := by
    rw [hG]
    refine (((ContinuousOn.log (M₀.continuous_eval.comp_continuousOn hca)
      fun s hs => (hM0 s hs).ne').add (continuousOn_const.mul (hctx.cont_β.log fun s hs => ?_))).sub
      j3).add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    linarith [(hpt s hs).2.1]
  have hdG : ∀ s ∈ Ioo s₀ s₁, ∃ d : ℝ, HasDerivAt G d s ∧ 0 ≤ d := by
    intro s hs
    have hsI : s ∈ Icc s₀ s₁ := ⟨hs.1.le, hs.2.le⟩
    obtain ⟨p1, p2, p3, p4, p5, -⟩ := hpt s hsI
    obtain ⟨d, h, h0⟩ := hda s hs
    have hβ0 : 0 < y.β s := by linarith
    have q1 := HasDerivAt.log ((M₀.hasDerivAt_eval (refA ν (y.β s))).comp s h)
      (show (M₀.eval ∘ fun s => refA ν (y.β s)) s ≠ 0 from (hM0 s hsI).ne')
    have q2 := (((hctx.dβ s hs).log hβ0.ne').const_mul (1 - pExp ρ))
    have q3 := (j4 s hs).1
    have q4 := ((hasDerivAt_id s).sub_const s₀).const_mul (b * a₀)
    have q5 := ((q1.add q2).sub q3).add q4
    refine ⟨_, by rw [hG]; exact q5, ?_⟩
    have r1 : 0 ≤ M₀.derivEval (refA ν (y.β s)) * d / M₀.eval (refA ν (y.β s)) :=
      div_nonneg (mul_nonneg (M₀.derivEval_nonneg (by linarith)) h0) (hM0 s hsI).le
    have r2 : (y.state s).phiBeta ν ρ / y.β s = (y.state s).speedE ν ρ := by
      show y.β s * (y.state s).speedE ν ρ / y.β s = _
      field_simp
    have r3 : (y.state s).eps ν ρ = (y.state s).speedE ν ρ + (y.state s).A * (y.state s).mu ν := rfl
    have r4 : b ≤ b * a₀ := by
      refine le_mul_of_one_le_right hb.le ?_
      rw [ha₀]; exact (hpt s₀ ⟨le_rfl, hs.1.le.trans hs.2.le⟩).1
    simp only [Function.comp_apply] at r1 ⊢
    rw [r2, r3]
    linarith
  have hGmono : MonotoneOn G (Icc s₀ s₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcG ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨d, h, -⟩ := hdG s hs
      exact h.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨d, h, h0⟩ := hdG s hs
      rw [h.deriv]; exact h0
  -- the conclusion
  intro s hs
  have hs0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hs.1.trans hs.2⟩
  have hlogΔ : ∀ t ∈ Icc s₀ s₁, Real.log (deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) =
      Real.log (M₀.eval (refA ν (y.β t))) + (1 - pExp ρ) * Real.log (y.β t) := by
    intro t ht
    have hβ0 : 0 < y.β t := by linarith [(hpt t ht).2.1]
    unfold deltaScale
    rw [Real.log_mul (hM0 t ht).ne' (Real.rpow_pos_of_pos hβ0 _).ne', Real.log_rpow hβ0]
  have h2 := hGmono hs0 hs hs.1
  rw [hG] at h2
  simp only [intervalIntegral.integral_same, sub_self, mul_zero, add_zero, sub_zero] at h2
  rw [← hlogΔ s₀ hs0, ← hlogΔ s hs] at h2
  have h3 : a₀ ≤ refA ν (y.β s) := by rw [ha₀]; exact hamono hs0 hs hs.1
  have h4 : b * a₀ * (s - s₀) ≤ b * refA ν (y.β s) * (s - s₀) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hb.le) (by linarith [hs.1])
  rw [← Real.log_le_log_iff (mul_pos (mul_pos (hΔ0 s₀ hs0) (j2 s)) (Real.exp_pos _)) (hΔ0 s hs),
    Real.log_mul (mul_pos (hΔ0 s₀ hs0) (j2 s)).ne' (Real.exp_pos _).ne',
    Real.log_mul (hΔ0 s₀ hs0).ne' (j2 s).ne', Real.log_exp]
  have h5 : Real.log (y.factorJ ν ρ s₀ s) = ∫ t in s₀..s, (y.state t).eps ν ρ := Real.log_exp _
  rw [h5]
  linarith

end ThermoBlowup.DynCold
