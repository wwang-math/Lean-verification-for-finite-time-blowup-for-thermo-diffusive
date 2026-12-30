/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Theorem `hottempgradv5:theorem` along the chart of the physical solution

The chart-level form of Theorem `hottempgradv5:theorem` ("hot dilation gradients with explicit
initial data"): for an even nonnegative classical solution `(F, T)` and a chart trajectory of it
(`DynCold.ChartCtx`) satisfying the gauge `(H1)`, the value conclusions `(hottempv5:bounds)`
of the hot comparison on `b_h ≤ x ≤ 4Ξ` (`Ξ = R/λ`, `δ = N_δ(a)Δ`), the initialized fuel input
`(hottempv5:fuelinput)` and the initial Lipschitz bounds `(hottempgradv5:initialnear)`,
`(hottempgradv5:initialfar)` give the dilation gradient bounds `(hottempgradv5:near)`,
`(hottempgradv5:far)` and the Gaussian estimate `(hottempgradv5:gaussian)` for the raw temperature
perturbation `v = rawZv`, uniformly down to the initial time, for every hot cut
`K_h ≥ 66 + 20p` and every `K_g > K_h` (`hottempgradv5_chart`).

It is `hot_temp_gradient_raw_weak` (`HotTempGradientWeak.lean`) applied to the chart:

* `chart_scalar_continuousOn`, `raw_continuousOn_all`: `𝒲_h`, `B`, `λ` are continuous on
  `[s₀, s₁]`, and the raw temperature perturbation, the full scaled fuel and the reference
  thermal profile are jointly continuous on `[s₀, s₁] × ℝ`;
* `chart_slowO`: the slow chart bounds `(hottempv5:slow)` (`SlowChartO`) for `a`, `P_b`,
  `δ = N_δ(a)Δ`, `Ξ = R/λ`, `a_eff` and the chart speed `e`;
* the raw equation is `raw_v_equation` (`DynColdDepth.lean`), the hot shape and tail shape are
  `hot_forcing_family` (`HotForcingFamily.lean`) with `A_* = p`, the scalar range `y_h ≥ −B`
  follows from the hot shape, and `1 + (y_h + v)/(ρB) = qT/(ρB) ≥ 0` is the physical
  nonnegativity;
* the phase envelope `|c| ≤ N_g(a)Δ` is absorbed by enlarging the polynomial of `δ`
  (`posPoly_sum_le`, `posPoly_dominate`), which only weakens the hypotheses.
-/
import ThermoBlowup.DynColdStrip
import ThermoBlowup.DynHotFlat
import ThermoBlowup.HotTempGradientWeak
import ThermoBlowup.HotForcingFamily

open Real Set Filter Topology MeasureTheory
open ThermoBlowup ThermoBlowup.Dyn

namespace ThermoBlowup.DynCold

/-! ### Continuity of the chart quantities up to the end points -/

/-- Continuity of `𝒲_h`, `B` and `λ` on `[s₀, s₁]` along a chart trajectory. -/
lemma chart_scalar_continuousOn {ν : ℝ} {ρ : ℕ} (hρ : 2 ≤ ρ) {F₀ T₀ : ℝ → ℝ} {τmax : ℝ}
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ} (hctx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁)
    (hβ1 : ∀ s ∈ Icc s₀ s₁, 1 < y.β s) (hK0 : ∀ s ∈ Icc s₀ s₁, 0 < y.K s) :
    ContinuousOn (fun t => (y.state t).Wh) (Icc s₀ s₁) ∧
    ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ s₁) ∧
    ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ s₁) := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hratio0 : ∀ t ∈ Icc s₀ s₁, 0 < y.β t / ((ρ : ℝ) * y.K t) := fun t ht => by
    have h1 := hK0 t ht
    have h2 := hβ1 t ht
    have h3 : (0 : ℝ) < ρ := by linarith
    have h4 : 0 < y.β t := by linarith
    positivity
  have cratio : ContinuousOn (fun t => y.β t / ((ρ : ℝ) * y.K t)) (Icc s₀ s₁) :=
    hctx.cont_β.div (continuousOn_const.mul hctx.cont_K) fun t ht => by
      have h1 := hK0 t ht
      have h3 : (0 : ℝ) < ρ := by linarith
      positivity
  have cB : ContinuousOn (fun t => chartB ρ (y.β t) (y.K t)) (Icc s₀ s₁) := by
    unfold chartB
    exact cratio.rpow_const fun t ht => Or.inl (hratio0 t ht).ne'
  have clog : ContinuousOn (fun t => Real.log (y.β t)) (Icc s₀ s₁) :=
    hctx.cont_β.log fun t ht => by
      have := hβ1 t ht
      linarith
  have cW : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ s₁) := by
    unfold calW
    exact (continuousOn_const.mul clog).add (continuousOn_const.mul (clog.log fun t ht =>
      (Real.log_pos (hβ1 t ht)).ne'))
  have cWh : ContinuousOn (fun t => calW (y.β t) + 2 * y.h t) (Icc s₀ s₁) :=
    cW.add (continuousOn_const.mul hctx.cont_h)
  have clam : ContinuousOn
      (fun t => Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t))
      (Icc s₀ s₁) := (((cW.sub cB).div_const 2).add hctx.cont_h).rexp
  exact ⟨cWh, cB, clam⟩

/-- **Joint continuity of the raw temperature perturbation, of the full scaled fuel and of the
reference thermal profile** of a chart trajectory on `[s₀, s₁] × ℝ`. -/
lemma raw_continuousOn_all {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₂ : ℝ, 1 < β₂ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
      (∀ s ∈ Icc s₀ s₁, β₂ ≤ y.β s) → (∀ s ∈ Icc s₀ s₁, 0 < y.K s) →
      ContinuousOn (Function.uncurry fun s x => (y.state s).rawZv ν ρ T x)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁} ∧
      ContinuousOn (Function.uncurry fun s x => (y.state s).fullFuel ν ρ F x)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁} ∧
      ContinuousOn (fun q : ℝ × ℝ => refW canonK canonK' ν (y.β q.1) q.2)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁} := by
  obtain ⟨βL, hβL1, hLipW⟩ := refW_lipschitz_param_all
  obtain ⟨βS, hS⟩ := steady_profile_family canonColdFamily
  refine ⟨max βL βS, lt_of_lt_of_le hβL1 (le_max_left _ _),
    fun ν hν F₀ T₀ τmax F T y s₀ s₁ hctx hβge hK0 => ?_⟩
  have hν0 : 0 < ν := by linarith [hν.1]
  set R : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁} with hR
  have hfst : MapsTo (fun q : ℝ × ℝ => q.1) R (Icc s₀ s₁) := fun q hq => hq
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hβ1 : ∀ s ∈ Icc s₀ s₁, 1 < y.β s := fun s hs =>
    lt_of_lt_of_le hβL1 (le_trans (le_max_left _ _) (hβge s hs))
  -- the reference profile
  have hcW : ∀ b, max βL βS ≤ b → Continuous (refW canonK canonK' ν b) := fun b hb =>
    continuous_iff_continuousAt.mpr fun z =>
      ((steady_even (hS b (le_trans (le_max_right _ _) hb) ν hν) hν0 z).2.2.1).continuousAt
  have cprof : ContinuousOn (fun q : ℝ × ℝ => refW canonK canonK' ν (y.β q.1) q.2) R := by
    have h := joint_continuousOn_of_param_lipschitz (g := fun b x => refW canonK canonK' ν b x)
      (S := (univ : Set ℝ)) (Lc := fun βhi => 3900 * Real.log βhi) hctx.cont_β hβge hcW
      (fun βhi b₁ hb₁ b₂ hb₂ x _ => hLipW ν hν βhi b₁ ⟨le_trans (le_max_left _ _) hb₁.1, hb₁.2⟩
        b₂ ⟨le_trans (le_max_left _ _) hb₂.1, hb₂.2⟩ x)
    exact h.mono fun q hq => ⟨hq, mem_univ _⟩
  have cβ : ContinuousOn (fun q : ℝ × ℝ => y.β q.1) R :=
    hctx.cont_β.comp continuous_fst.continuousOn hfst
  have cK : ContinuousOn (fun q : ℝ × ℝ => y.K q.1) R :=
    hctx.cont_K.comp continuous_fst.continuousOn hfst
  have ch : ContinuousOn (fun q : ℝ × ℝ => y.h q.1) R :=
    hctx.cont_h.comp continuous_fst.continuousOn hfst
  have cτ : ContinuousOn (fun q : ℝ × ℝ => y.τ q.1) R :=
    hctx.cont_τ.comp continuous_fst.continuousOn hfst
  have hratio0 : ∀ q ∈ R, 0 < y.β q.1 / ((ρ : ℝ) * y.K q.1) := fun q hq => by
    have h1 := hK0 q.1 hq
    have h2 := hβ1 q.1 hq
    have h3 : (0 : ℝ) < ρ := by linarith
    have h4 : 0 < y.β q.1 := by linarith
    positivity
  have cq : ContinuousOn (fun q : ℝ × ℝ => y.β q.1 / y.K q.1) R :=
    cβ.div cK fun q hq => (hK0 q.1 hq).ne'
  have cratio : ContinuousOn (fun q : ℝ × ℝ => y.β q.1 / ((ρ : ℝ) * y.K q.1)) R :=
    cβ.div (continuousOn_const.mul cK) fun q hq => by
      have h1 := hK0 q.1 hq
      have h3 : (0 : ℝ) < ρ := by linarith
      positivity
  have cΘ : ContinuousOn
      (fun q : ℝ × ℝ => (y.β q.1 / ((ρ : ℝ) * y.K q.1)) ^ (1 / ((ρ : ℝ) - 1))) R :=
    cratio.rpow_const fun q hq => Or.inl (hratio0 q hq).ne'
  have cB : ContinuousOn (fun q : ℝ × ℝ => chartB ρ (y.β q.1) (y.K q.1)) R := by
    unfold chartB
    exact cratio.rpow_const fun q hq => Or.inl (hratio0 q hq).ne'
  have clog : ContinuousOn (fun q : ℝ × ℝ => Real.log (y.β q.1)) R :=
    cβ.log fun q hq => by
      have := hβ1 q.1 hq
      linarith
  have cW : ContinuousOn (fun q : ℝ × ℝ => calW (y.β q.1)) R := by
    unfold calW
    exact (continuousOn_const.mul clog).add (continuousOn_const.mul (clog.log fun q hq =>
      (Real.log_pos (hβ1 q.1 hq)).ne'))
  have clam : ContinuousOn (fun q : ℝ × ℝ =>
      Real.exp ((calW (y.β q.1) - chartB ρ (y.β q.1) (y.K q.1)) / 2 + y.h q.1)) R :=
    (((cW.sub cB).div_const 2).add ch).rexp
  have hpair : ContinuousOn (fun q : ℝ × ℝ => (y.τ q.1,
      Real.exp ((calW (y.β q.1) - chartB ρ (y.β q.1) (y.K q.1)) / 2 + y.h q.1) * q.2)) R :=
    cτ.prodMk (clam.mul continuous_snd.continuousOn)
  have cT : ContinuousOn (fun q : ℝ × ℝ => T (y.τ q.1)
      (Real.exp ((calW (y.β q.1) - chartB ρ (y.β q.1) (y.K q.1)) / 2 + y.h q.1) * q.2)) R :=
    hctx.sol.cont_T.comp hpair fun q hq => ⟨hctx.τ_mem q.1 hq, mem_univ _⟩
  have cF : ContinuousOn (fun q : ℝ × ℝ => F (y.τ q.1)
      (Real.exp ((calW (y.β q.1) - chartB ρ (y.β q.1) (y.K q.1)) / 2 + y.h q.1) * q.2)) R :=
    hctx.sol.cont_F.comp hpair fun q hq => ⟨hctx.τ_mem q.1 hq, mem_univ _⟩
  have c2h : ContinuousOn (fun q : ℝ × ℝ => 2 * y.h q.1) R := continuousOn_const.mul ch
  refine ⟨?_, ?_, cprof⟩
  · have hall := ((cq.mul (cT.sub cΘ)).sub cprof).add (cW.add c2h)
    refine hall.congr fun q _ => ?_
    show (y.state q.1).rawZv ν ρ T q.2 = _
    rfl
  · have cν : ContinuousOn (fun _ : ℝ × ℝ => ν) R := continuousOn_const
    have hall : ContinuousOn (fun q : ℝ × ℝ => y.β q.1 / y.K q.1 * ν * F (y.τ q.1)
        (Real.exp ((calW (y.β q.1) - chartB ρ (y.β q.1) (y.K q.1)) / 2 + y.h q.1) * q.2)) R :=
      (cq.mul cν).mul cF
    refine hall.congr fun q _ => ?_
    show (y.state q.1).fullFuel ν ρ F q.2 = _
    rfl

/-! ### The slow chart of a chart trajectory -/

set_option maxHeartbeats 1600000 in
/-- **The slow chart bounds `(hottempv5:slow)` along a chart trajectory**: for
`a = a(β(s))`, `P = P_b`, `δ = N_δ(a)Δ`, `Ξ = R/λ`, `a_eff = a + c` and the chart speed `e`,
the structure `SlowChartO` holds with `C_l = 3 + 3 deg N_δ + 3 deg M₀ + p`, once `β(s₀)` is
large. -/
lemma chart_slowO {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nδ : PosPoly) {R : ℝ} (hR : 0 < R) :
    ∃ βstar : ℝ, 1 < βstar ∧
      ∀ {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
        βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        SlowChartO s₀ s₁ (3 + 3 * (Nδ.deg : ℝ) + 3 * (M₀.deg : ℝ) + pExp ρ)
          (fun t => refA ν (y.β t)) (fun t => Dyn.refP ν (y.β t))
          (fun t => Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t))
          (fun t => R / (y.state t).lam ρ) (fun t => y.aEff ν t)
          (fun t => (y.state t).speedE ν ρ) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hKp : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  have hdegδ : (0 : ℝ) ≤ (Nδ.deg : ℝ) := Nat.cast_nonneg _
  have hdegM : (0 : ℝ) ≤ (M₀.deg : ℝ) := Nat.cast_nonneg _
  obtain ⟨βC, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β5, hβ5, h5⟩ := posPoly_prod_small Ng M₀ 0 1 (by norm_num)
    (κ := pExp ρ - 1) (η := 1) (by linarith) (by norm_num)
  obtain ⟨β7, hβ7, h7⟩ := posPoly_prod_small Ng (PosPoly.const 1 one_pos) 0 1 (by norm_num)
    (κ := pExp ρ) (η := 1) (by linarith) (by norm_num)
  obtain ⟨βstar, hβstar⟩ : ∃ b : ℝ, b = max (max βC 2) (max (max β5 β7)
      (max (Real.exp 1) (8 * (ρ : ℝ) * Kplus))) := ⟨_, rfl⟩
  have hsC : βC ≤ βstar := by
    rw [hβstar]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hs2 : (2 : ℝ) ≤ βstar := by
    rw [hβstar]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hs5 : β5 ≤ βstar := by
    rw [hβstar]
    exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hs7 : β7 ≤ βstar := by
    rw [hβstar]
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hsE : Real.exp 1 ≤ βstar := by
    rw [hβstar]
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hs8 : 8 * (ρ : ℝ) * Kplus ≤ βstar := by
    rw [hβstar]
    exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  refine ⟨βstar, by linarith, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hβs₀ hctx hH1
  have hH : ∀ s ∈ Icc s₀ s₁,
      Kminus / 2 ≤ y.K s ∧ y.K s ≤ Kplus ∧ 0 ≤ (y.state s).speedE ν ρ ∧
      (y.state s).speedE ν ρ ≤ Ng.eval (refA ν (y.β s)) * (y.β s) ^ (-pExp ρ) ∧
      |(y.state s).b| + |y.h s| + |y.cVel ν s| ≤
        Ng.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) :=
    fun s hs => hH1 s hs
  have hβ₀pos : 0 < y.β s₀ := by linarith
  have hmono := beta_mono hctx hβ₀pos (fun s hs => (hH s hs).2.2.1)
  have hβge : ∀ s ∈ Icc s₀ s₁, βstar ≤ y.β s := fun s hs => hβs₀.trans (hmono s hs)
  -- the facts at each time
  have hfacts : ∀ s ∈ Icc s₀ s₁, ColdFacts canonK canonK' ν 7 (y.β s) ∧ 1 < y.β s ∧
      0 < y.K s ∧ 2 * calWdot (y.β s) ≤ pExp ρ * chartB ρ (y.β s) (y.K s) ∧
      Ng.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) ≤ 1 ∧
      (y.state s).speedE ν ρ ≤ 1 := by
    intro s hs
    have hβs := hβge s hs
    have Fc := hCF (y.β s) (hsC.trans hβs) ν hνI
    have hK0 : 0 < y.K s := by
      have := (hH s hs).1
      linarith
    have ha1 : (1 : ℝ) ≤ refA ν (y.β s) := by
      have : (50000 : ℝ) ≤ refA ν (y.β s) := Fc.ha
      linarith
    have halog : refA ν (y.β s) ≤ 3 * Real.log (y.β s) := Fc.halog
    have hβ0 : 0 < y.β s := by linarith
    refine ⟨Fc, by linarith, hK0,
      two_calWdot_le hρ (hsE.trans hβs) hK0 (hH s hs).2.1 (hs8.trans hβs), ?_, ?_⟩
    · have h := h5 (y.β s) (hs5.trans hβs) _ ha1 halog
      have hexp : (y.β s) ^ (1 - pExp ρ) = (y.β s) ^ (-(pExp ρ - 1)) := by
        congr 1; ring
      rw [hexp]
      rw [pow_zero] at h
      linarith
    · have h := h7 (y.β s) (hs7.trans hβs) _ ha1 halog
      rw [PosPoly.eval_const, pow_zero] at h
      have := (hH s hs).2.2.2.1
      linarith
  have hac : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ s₁) := fun t ht => by
    obtain ⟨a', ha', -, -⟩ := (hfacts t ht).1.hda
    have h1 : ContinuousAt (fun b => refA ν b) (y.β t) := ha'.continuousAt
    exact h1.comp_continuousWithinAt (hctx.cont_β t ht)
  have hPc : ContinuousOn (fun t => Dyn.refP ν (y.β t)) (Icc s₀ s₁) := fun t ht => by
    obtain ⟨P', hP', -⟩ := (hfacts t ht).1.hdP
    have h1 : ContinuousAt (fun b => Dyn.refP ν b) (y.β t) := hP'.continuousAt
    exact h1.comp_continuousWithinAt (hctx.cont_β t ht)
  have hδc : ContinuousOn
      (fun t => Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t))
      (Icc s₀ s₁) := by
    have h1 : ContinuousOn (fun t => Nδ.eval (refA ν (y.β t))) (Icc s₀ s₁) :=
      Nδ.continuous_eval.comp_continuousOn hac
    have h2 : ContinuousOn (fun t => M₀.eval (refA ν (y.β t))) (Icc s₀ s₁) :=
      M₀.continuous_eval.comp_continuousOn hac
    have h3 : ContinuousOn (fun t => (y.β t) ^ (1 - pExp ρ)) (Icc s₀ s₁) :=
      hctx.cont_β.rpow_const fun t ht => Or.inl (by
        have := (hfacts t ht).2.1
        linarith)
    exact h1.mul (h2.mul h3)
  obtain ⟨-, -, clam⟩ := chart_scalar_continuousOn hρ hctx (fun s hs => (hfacts s hs).2.1)
    (fun s hs => (hfacts s hs).2.2.1)
  have hΞc : ContinuousOn (fun t => R / (y.state t).lam ρ) (Icc s₀ s₁) :=
    continuousOn_const.div clam fun t _ => (Real.exp_pos _).ne'
  -- the derivative data at interior times
  have hint : ∀ t ∈ Ioo s₀ s₁,
      (∃ p, HasDerivAt (fun t => Dyn.refP ν (y.β t)) p t ∧
        |p / Dyn.refP ν (y.β t)| ≤
          (3 + 3 * (Nδ.deg : ℝ) + 3 * (M₀.deg : ℝ) + pExp ρ) * (y.state t).speedE ν ρ) ∧
      (∃ p, HasDerivAt (fun t => refA ν (y.β t)) p t ∧
        |p| ≤ (3 + 3 * (Nδ.deg : ℝ) + 3 * (M₀.deg : ℝ) + pExp ρ) * (y.state t).speedE ν ρ) ∧
      (∃ p, HasDerivAt
          (fun t => Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) p t ∧
        |p| ≤ (3 + 3 * (Nδ.deg : ℝ) + 3 * (M₀.deg : ℝ) + pExp ρ) * (y.state t).speedE ν ρ *
          (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t))) ∧
      HasDerivAt (fun t => R / (y.state t).lam ρ) (y.aEff ν t * (R / (y.state t).lam ρ)) t := by
    intro t ht
    have htI : t ∈ Icc s₀ s₁ := Ioo_subset_Icc_self ht
    obtain ⟨Fc, hβ1, hK0, hBW, -, -⟩ := hfacts t htI
    have he0 : 0 ≤ (y.state t).speedE ν ρ := (hH t htI).2.2.1
    obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = (y.state t).speedE ν ρ := ⟨_, rfl⟩
    rw [← hedef] at he0 ⊢
    have hβ0 : 0 < y.β t := by linarith
    have ha50 : (50000 : ℝ) ≤ refA ν (y.β t) := Fc.ha
    have ha1 : (1 : ℝ) ≤ refA ν (y.β t) := by linarith
    have ha0 : (0 : ℝ) < refA ν (y.β t) := by linarith
    have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν (y.β t) := Fc.hPb
    have hP0 : 0 < Dyn.refP ν (y.β t) := by
      have : (0 : ℝ) < 10 ^ 8 := by norm_num
      linarith
    have hdβ' : HasDerivAt y.β (y.β t * e) t := by
      rw [hedef]; exact hctx.dβ t ht
    obtain ⟨a', ha', ha'1, ha'2⟩ := Fc.hda
    have ha'' : HasDerivAt (fun b => refA ν b) a' (y.β t) := ha'
    have hat : HasDerivAt (fun t => refA ν (y.β t)) (a' * (y.β t * e)) t :=
      HasDerivAt.comp (h₂ := fun b => refA ν b) t ha'' hdβ'
    obtain ⟨P', hP', hP'b⟩ := Fc.hdP
    have hP'' : HasDerivAt (fun b => Dyn.refP ν b) P' (y.β t) := hP'
    have hP'b' : |y.β t * P'| ≤ 3 * Dyn.refP ν (y.β t) := hP'b
    have hPt : HasDerivAt (fun t => Dyn.refP ν (y.β t)) (P' * (y.β t * e)) t :=
      HasDerivAt.comp (h₂ := fun b => Dyn.refP ν b) t hP'' hdβ'
    obtain ⟨Cl, hCl⟩ : ∃ Cl : ℝ, Cl = 3 + 3 * (Nδ.deg : ℝ) + 3 * (M₀.deg : ℝ) + pExp ρ :=
      ⟨_, rfl⟩
    rw [← hCl]
    have hCl3 : 3 ≤ Cl := by rw [hCl]; linarith
    have hβa : |y.β t * a'| ≤ 11 / 5 := by
      rw [abs_le]; constructor <;> linarith
    refine ⟨⟨_, hPt, ?_⟩, ⟨_, hat, ?_⟩, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0]
      have e1 : P' * (y.β t * e) = (y.β t * P') * e := by ring
      rw [e1, abs_mul, abs_of_nonneg he0]
      have h1 : |y.β t * P'| * e ≤ 3 * Dyn.refP ν (y.β t) * e :=
        mul_le_mul_of_nonneg_right hP'b' he0
      have h2 : 0 ≤ (Cl - 3) * (e * Dyn.refP ν (y.β t)) :=
        mul_nonneg (by linarith) (mul_nonneg he0 hP0.le)
      nlinarith
    · have e1 : a' * (y.β t * e) = (y.β t * a') * e := by ring
      rw [e1, abs_mul, abs_of_nonneg he0]
      have h1 : |y.β t * a'| * e ≤ 11 / 5 * e := mul_le_mul_of_nonneg_right hβa he0
      have h2 : 11 / 5 * e ≤ Cl * e := mul_le_mul_of_nonneg_right (by linarith) he0
      linarith
    · -- `δ = N_δ(a)·M₀(a)β^{1−p}`
      obtain ⟨hΔdiff, hΔb⟩ := delta_deriv_bound M₀ (af := fun b => refA ν b) (βf := y.β) hp1
        hβ0 ha1 he0 hdβ' ha'' (by linarith) (by linarith)
      have hN : HasDerivAt (fun t => Nδ.eval (refA ν (y.β t)))
          (Nδ.derivEval (refA ν (y.β t)) * (a' * (y.β t * e))) t :=
        HasDerivAt.comp (h₂ := Nδ.eval) t (Nδ.hasDerivAt_eval _) hat
      have hδd := hN.mul hΔdiff.hasDerivAt
      refine ⟨_, hδd, ?_⟩
      obtain ⟨Na, hNa⟩ : ∃ Na : ℝ, Na = Nδ.eval (refA ν (y.β t)) := ⟨_, rfl⟩
      obtain ⟨Nd, hNd⟩ : ∃ Nd : ℝ, Nd = Nδ.derivEval (refA ν (y.β t)) := ⟨_, rfl⟩
      obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = M₀.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ) :=
        ⟨_, rfl⟩
      obtain ⟨D, hD⟩ : ∃ D : ℝ, D = deriv (fun t => M₀.eval (refA ν (y.β t)) *
        (y.β t) ^ (1 - pExp ρ)) t := ⟨_, rfl⟩
      have hNa0 : 0 < Na := by rw [hNa]; exact Nδ.eval_pos ha0.le
      have hNd0 : 0 ≤ Nd := by rw [hNd]; exact Nδ.derivEval_nonneg ha0.le
      have hNdle : Nd ≤ (Nδ.deg : ℝ) * Na := by
        have h := Nδ.derivEval_div_eval_le ha0
        rw [← hNd, ← hNa, div_le_iff₀ hNa0] at h
        have h2 : (Nδ.deg : ℝ) / refA ν (y.β t) ≤ (Nδ.deg : ℝ) := div_le_self hdegδ ha1
        exact h.trans (mul_le_mul_of_nonneg_right h2 hNa0.le)
      have hΔ0 : 0 ≤ Δ := by
        rw [hΔ]
        exact mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβ0.le _)
      have hDb : |D| ≤ (3 * (M₀.deg : ℝ) + pExp ρ) * e * Δ := by rw [hD, hΔ]; exact hΔb
      show |Nδ.derivEval (refA ν (y.β t)) * (a' * (y.β t * e)) *
            (M₀.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ)) +
          Nδ.eval (refA ν (y.β t)) *
            deriv (fun t => M₀.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ)) t| ≤
        Cl * e * (Nδ.eval (refA ν (y.β t)) *
          (M₀.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ)))
      rw [← hNa, ← hNd, ← hΔ, ← hD]
      have hβa0 : 0 ≤ y.β t * a' := by linarith
      have t1 : |Nd * (a' * (y.β t * e)) * Δ| ≤ (Nδ.deg : ℝ) * Na * 3 * (e * Δ) := by
        have e1 : Nd * (a' * (y.β t * e)) * Δ = Nd * (y.β t * a') * (e * Δ) := by ring
        rw [e1, abs_of_nonneg (mul_nonneg (mul_nonneg hNd0 hβa0) (mul_nonneg he0 hΔ0))]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hNdle (by linarith) hβa0 (mul_nonneg hdegδ hNa0.le))
          (mul_nonneg he0 hΔ0)
      have t2 : |Na * D| ≤ Na * ((3 * (M₀.deg : ℝ) + pExp ρ) * e * Δ) := by
        rw [abs_mul, abs_of_pos hNa0]
        exact mul_le_mul_of_nonneg_left hDb hNa0.le
      have t3 := abs_add_le (Nd * (a' * (y.β t * e)) * Δ) (Na * D)
      have t4 : 0 ≤ 3 * (Na * (e * Δ)) :=
        mul_nonneg (by norm_num) (mul_nonneg hNa0.le (mul_nonneg he0 hΔ0))
      have e2 : Cl * e * (Na * Δ) = (Nδ.deg : ℝ) * Na * 3 * (e * Δ) +
          Na * ((3 * (M₀.deg : ℝ) + pExp ρ) * e * Δ) + 3 * (Na * (e * Δ)) := by
        rw [hCl]; ring
      linarith
    · -- `Ξ = R/λ`
      have hdh := (hctx.dh t ht).hasDerivAt
      obtain ⟨-, hlam, -, -⟩ := chart_derivs (ν := ν) hρ y hβ1 hK0 hBW (hctx.dβ t ht)
        (hctx.dK t ht) hdh
      have hlam' : HasDerivAt (fun σ => (y.state σ).lam ρ)
          (-((refA ν (y.β t) + y.cVel ν t) * (y.state t).lam ρ)) t := hlam
      have hlam0 : 0 < (y.state t).lam ρ := Real.exp_pos _
      have h := (hasDerivAt_const t R).div hlam' hlam0.ne'
      convert h using 1
      show (refA ν (y.β t) + y.cVel ν t) * (R / (y.state t).lam ρ) = _
      field_simp
      ring
  refine ⟨hPc, fun t ht => (hint t ht).1, hac, fun t ht => (hint t ht).2.1, hδc,
    fun t ht => (hint t ht).2.2.1, hΞc, fun t ht => (hint t ht).2.2.2, ?_⟩
  intro t ht
  obtain ⟨Fc, hβ1, hK0, hBW, hσ1, he1⟩ := hfacts t ht
  have ha50 : (50000 : ℝ) ≤ refA ν (y.β t) := Fc.ha
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν (y.β t) := Fc.hPb
  have h18 : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
  refine ⟨by linarith, by linarith, ?_, div_pos hR (Real.exp_pos _), (hH t ht).2.2.1, he1, ?_⟩
  · exact mul_pos (Nδ.eval_pos (by linarith)) (mul_pos (M₀.eval_pos (by linarith))
      (Real.rpow_pos_of_pos (by linarith) _))
  · have hc : |y.cVel ν t| ≤ 1 := by
      have := (hH t ht).2.2.2.2
      linarith [abs_nonneg (y.state t).b, abs_nonneg (y.h t)]
    show |refA ν (y.β t) + y.cVel ν t| ≤ 2 * refA ν (y.β t)
    obtain ⟨h1, h2⟩ := abs_le.mp hc
    rw [abs_le]; constructor <;> linarith


/-! ### Positive polynomials: sums and domination -/

/-- The sum of two positive polynomials is dominated by a positive polynomial on `a ≥ 1`. -/
lemma posPoly_sum_le (p q : PosPoly) :
    ∃ N : PosPoly, ∀ a : ℝ, 1 ≤ a → p.eval a + q.eval a ≤ N.eval a := by
  obtain ⟨N, hN⟩ := exists_posPoly_ge ((∑ k ∈ Finset.range (p.deg + 1), p.coeff k) +
    (∑ k ∈ Finset.range (q.deg + 1), q.coeff k)) (p.deg + q.deg)
  refine ⟨N, fun a ha => ?_⟩
  have h1 := posPoly_eval_le p ha
  have h2 := posPoly_eval_le q ha
  have h3 := hN a (by linarith)
  have hp : a ^ p.deg ≤ a ^ (p.deg + q.deg) := pow_le_pow_right₀ ha (Nat.le_add_right _ _)
  have hq : a ^ q.deg ≤ a ^ (p.deg + q.deg) := pow_le_pow_right₀ ha (Nat.le_add_left _ _)
  have h4 := mul_le_mul_of_nonneg_left hp (posPoly_sum_nonneg p)
  have h5 := mul_le_mul_of_nonneg_left hq (posPoly_sum_nonneg q)
  rw [add_mul] at h3
  linarith

/-- `C a^k p(a) ≤ N(a) q(a)` on `a ≥ 1` for a suitable positive polynomial `N`. -/
lemma posPoly_dominate (C : ℝ) (hC : 0 ≤ C) (k : ℕ) (p q : PosPoly) :
    ∃ N : PosPoly, ∀ a : ℝ, 1 ≤ a → C * a ^ k * p.eval a ≤ N.eval a * q.eval a := by
  obtain ⟨N, hN⟩ := exists_posPoly_ge
    (C * (∑ j ∈ Finset.range (p.deg + 1), p.coeff j) / q.coeff 0) (k + p.deg)
  refine ⟨N, fun a ha => ?_⟩
  have ha0 : 0 ≤ a := by linarith
  have h1 := posPoly_eval_le p ha
  have h2 := q.eval_ge_const ha0
  have h3 := hN a ha0
  have hq0 := q.pos_zero
  have hak : 0 ≤ C * a ^ k := mul_nonneg hC (pow_nonneg ha0 _)
  calc C * a ^ k * p.eval a
      ≤ C * a ^ k * ((∑ j ∈ Finset.range (p.deg + 1), p.coeff j) * a ^ p.deg) :=
        mul_le_mul_of_nonneg_left h1 hak
    _ = C * (∑ j ∈ Finset.range (p.deg + 1), p.coeff j) / q.coeff 0 * a ^ (k + p.deg) *
          q.coeff 0 := by
        rw [pow_add]; field_simp
    _ ≤ N.eval a * q.coeff 0 := mul_le_mul_of_nonneg_right h3 hq0.le
    _ ≤ N.eval a * q.eval a := mul_le_mul_of_nonneg_left h2 (N.eval_nonneg ha0)

lemma exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos 1
  rw [h1]; nlinarith

/-! ### Theorem `hottempgradv5:theorem` along the chart -/

set_option maxHeartbeats 6400000 in
/-- **Theorem `hottempgradv5:theorem` for the chart of the physical solution.** Let
`1/2 ≤ ν < 1`, `ρ ≥ 2` an integer, `0 < K₋ ≤ K₊`, `M₀, N_g, N_δ, N_in` polynomials, `R > 0`, a hot
cut `K_h ≥ 66 + 20p`, a gradient cut `K_g > K_h`, constants `C_− ≥ 0`, `C_F' ≥ 0`, `J ≥ 0` and
`q ≥ 0`. There are polynomials `N`, `N_q` and a threshold such that for every even nonnegative
classical solution `(F, T)` and every chart trajectory of it on `[s₀, s₁]` (`ChartCtx`) with
`β(s₀)` large which satisfies the gauge `(H1)`: if, with `δ = N_δ(a)Δ`, `b_h = x(K_h)`,
`Ξ = R/λ`,

* `(hottempv5:bounds)` `−C_−δ(x/b_h)^{1/2} ≤ v ≤ δ{2 − (b_h/x)^{1/2}}` on `b_h ≤ x ≤ 4Ξ`,
* `(hottempv5:fuelinput)` `0 ≤ 𝓕 ≤ C_F'aδ²P_b^{−J}E₀^{−1}(b_h/x)^{1/2}` on `b_h ≤ x ≤ 4Ξ`,
  `E₀ = Ee^{Q_B(y_h)}`,
* `(hottempgradv5:initialnear)` `|v_x(s₀, x)| ≤ N_in(a₀)P₀δ₀` on `(b_h, b_h + 3/a₀)` and
  `(hottempgradv5:initialfar)` `|v_x(s₀, x)| ≤ N_in(a₀)δ₀(1 + x)^{3/2}` on `(b_h + 1/a₀, 4Ξ₀)`,

then for every `s ∈ [s₀, s₁]`:

* `(hottempgradv5:near)` `|Dv| ≤ N(a)P_bδ` on `b_g ≤ x ≤ b_h + 2/a`,
* `(hottempgradv5:far)` `|Dv| ≤ N(a)δ(1 + x)^{5/2}` on `b_h + 2/a ≤ x ≤ 2Ξ`,
* `(hottempgradv5:gaussian)` `‖1_{[b_g, 2Ξ]}(1 + x)^qDv‖_{X_s} ≤ N_q(a)√P_b δ`.

Here `v = rawZv`, `𝓕 = fullFuel`, `D = −x∂_x` and `X_s = L²(e^{−a(s)x²/2}dx)`. -/
theorem hottempgradv5_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nδ Nin : PosPoly) {R Kh Kg Cm CF J q : ℝ} (hR : 0 < R)
    (hKh : 66 + 20 * pExp ρ ≤ Kh) (hKg : Kh < Kg) (hCm : 0 ≤ Cm) (hCF : 0 ≤ CF) (hJ : 0 ≤ J)
    (hq : 0 ≤ q) :
    ∃ (N Nq : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R),
          -(Cm * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) *
              √(x / cutPoint Kh ((y.state s).P ν))) ≤ (y.state s).rawZv ν ρ T x ∧
            (y.state s).rawZv ν ρ T x ≤
              Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) *
                (2 - √(cutPoint Kh ((y.state s).P ν) / x))) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R),
          0 ≤ (y.state s).fullFuel ν ρ F x ∧
            (y.state s).fullFuel ν ρ F x ≤
              CF * (y.state s).a ν *
                (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 *
                (y.state s).P ν ^ (-J) /
                (profEvalE ν (y.β s) x *
                  Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) *
                √(cutPoint Kh ((y.state s).P ν) / x)) →
        (∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν))
            (cutPoint Kh ((y.state s₀).P ν) + 3 / (y.state s₀).a ν),
          DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
          |deriv ((y.state s₀).rawZv ν ρ T) x| ≤ Nin.eval ((y.state s₀).a ν) * (y.state s₀).P ν *
            (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀))) →
        (∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν) + 1 / (y.state s₀).a ν)
            (4 * (y.state s₀).Xi ρ R),
          DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
          |deriv ((y.state s₀).rawZv ν ρ T) x| ≤ Nin.eval ((y.state s₀).a ν) *
            (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) *
              (1 + x) ^ (3 / 2 : ℝ)) →
        ∀ s ∈ Icc s₀ s₁,
          (∀ x ∈ Icc (cutPoint Kg ((y.state s).P ν))
              (cutPoint Kh ((y.state s).P ν) + 2 / (y.state s).a ν),
            |Dyn.dilOp ((y.state s).rawZv ν ρ T) x| ≤ N.eval ((y.state s).a ν) * (y.state s).P ν *
              (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) ∧
          (∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν) + 2 / (y.state s).a ν)
              (2 * (y.state s).Xi ρ R),
            |Dyn.dilOp ((y.state s).rawZv ν ρ T) x| ≤ N.eval ((y.state s).a ν) *
              (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) *
                (1 + x) ^ (5 / 2 : ℝ)) ∧
          √(∫ x in Icc (cutPoint Kg ((y.state s).P ν)) (2 * (y.state s).Xi ρ R),
              ((1 + x) ^ q * Dyn.dilOp ((y.state s).rawZv ν ρ T) x) ^ 2 *
                gw ((y.state s).a ν) x) ≤
            Nq.eval ((y.state s).a ν) * √((y.state s).P ν) *
              (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hp2 : pExp ρ ≤ 2 := by
    unfold pExp
    rw [div_le_iff₀ (by linarith)]; linarith
  have hKp : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  have hKh0 : 0 < Kh := by linarith
  have hL1 : 1 < ν⁻¹ := (one_lt_inv₀ hν0).2 hν2
  obtain ⟨Nδ', hNδ'⟩ := posPoly_sum_le Nδ Ng
  obtain ⟨CNin, hCNin⟩ : ∃ c : ℝ, c = ∑ k ∈ Finset.range (Nin.deg + 1), Nin.coeff k := ⟨_, rfl⟩
  have hCNin0 : 0 ≤ CNin := by rw [hCNin]; exact posPoly_sum_nonneg Nin
  obtain ⟨β₁, C₀, hC₀, hforce⟩ := hot_forcing_family canonColdFamily (Astar := pExp ρ) hp1.le
  have hCl0 : (0 : ℝ) ≤ 3 + 3 * (Nδ'.deg : ℝ) + 3 * (M₀.deg : ℝ) + pExp ρ := by
    have h1 : (0 : ℝ) ≤ (Nδ'.deg : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (M₀.deg : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨P₀, Nabs, Nqabs, hN0, hNq0, habs⟩ := hot_temp_gradient_raw_weak (Kh := Kh) (Kg := Kg)
    (c₀ := innerC0) (Cl := 3 + 3 * (Nδ'.deg : ℝ) + 3 * (M₀.deg : ℝ) + pExp ρ) (Cm := Cm)
    (Kin := CNin) (m := (Nin.deg : ℝ)) (cP := 4) (q := q) (ρ := (ρ : ℝ)) (C₀ := C₀) (CF := CF)
    (L := ν⁻¹) (Nc := 1) (A := pExp ρ) (J := J) hKh0 hKg hCl0 hCm hCNin0 (Nat.cast_nonneg _)
    (by norm_num) hq hρ2 hC₀ hCF (inv_nonneg.mpr hν0.le) (by norm_num) hJ
  obtain ⟨Nout, hNout⟩ := posPoly_dominate Nabs hN0 (Nin.deg + 1) Nδ' Nδ
  obtain ⟨Nqout, hNqout⟩ := posPoly_dominate (2 * Nqabs) (by positivity) (Nin.deg + 2) Nδ' Nδ
  obtain ⟨βslow, hβslow1, hslow⟩ := chart_slowO hν1 hν2 hρ hKm hKmp M₀ Ng Nδ' hR
  obtain ⟨βeq, hβeq1, hveq⟩ := raw_v_equation hρ
  obtain ⟨βcont, hβcont1, hcont⟩ := raw_continuousOn_all hρ
  obtain ⟨βC, hCFacts⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βS, hS⟩ := steady_profile_family canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨βB, hβB1, hBB⟩ := chartB_ge_seven hρ hKp
  obtain ⟨β5, hβ5, h5⟩ := posPoly_prod_small Ng M₀ 0 1 (by norm_num)
    (κ := pExp ρ - 1) (η := 1) (by linarith) (by norm_num)
  obtain ⟨β6, hβ6, h6⟩ := posPoly_prod_small Nδ' M₀ 0 1 (by norm_num)
    (κ := pExp ρ - 1) (η := 1) (by linarith) (by norm_num)
  obtain ⟨cδM, hcδM⟩ : ∃ c : ℝ, c = Nδ'.coeff 0 * M₀.coeff 0 := ⟨_, rfl⟩
  have hcδM0 : 0 < cδM := by rw [hcδM]; exact mul_pos Nδ'.pos_zero M₀.pos_zero
  have hcM0 : 0 < M₀.coeff 0 := M₀.pos_zero
  obtain ⟨β7, hβ7, h7⟩ := poly_rpow_small (128 * Real.exp 7) 3 (κ := ν⁻¹ + 1 - pExp ρ)
    (η := cδM / 2) (by linarith) (by positivity)
  obtain ⟨βstar, hβstar⟩ : ∃ b : ℝ, b = |βslow| + |βeq| + |βcont| + |βC| + |βS| + |βZ| + |βA| + |βB| + |β5| + |β6| + |β7| + |β₁| + |Real.exp 1| + |8 * (ρ : ℝ) * Kplus| + |2 / M₀.coeff 0| + |1 / cδM| + |C₀ + 2| + |Real.exp (384 * |P₀| + 1)| + |Real.log (R / 4)| + |Real.exp (C₀ + |Real.log (4 * R)| + 1)| + 5 := ⟨_, rfl⟩
  have hs_slow : βslow ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βslow), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_eq : βeq ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βeq), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_cont : βcont ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βcont), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_C : βC ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βC), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_S : βS ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βS), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_Z : βZ ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βZ), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_A : βA ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βA), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_B : βB ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βB), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_5 : β5 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (β5), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_6 : β6 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (β6), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_7 : β7 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (β7), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_force : β₁ ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (β₁), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_E : Real.exp 1 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (Real.exp 1), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_8 : 8 * (ρ : ℝ) * Kplus ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (8 * (ρ : ℝ) * Kplus), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_cM : 2 / M₀.coeff 0 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (2 / M₀.coeff 0), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_cδM : 1 / cδM ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (1 / cδM), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_C0 : C₀ + 2 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (C₀ + 2), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_P0 : Real.exp (384 * |P₀| + 1) ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (Real.exp (384 * |P₀| + 1)), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_R : Real.log (R / 4) ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (Real.log (R / 4)), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_W : Real.exp (C₀ + |Real.log (4 * R)| + 1) ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (Real.exp (C₀ + |Real.log (4 * R)| + 1)), abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_five : (5 : ℝ) ≤ βstar := by
    rw [hβstar]; linarith [abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  have hs_Rabs : |Real.log (R / 4)| ≤ βstar := by
    rw [hβstar]; linarith [abs_nonneg (βslow), abs_nonneg (βeq), abs_nonneg (βcont), abs_nonneg (βC), abs_nonneg (βS), abs_nonneg (βZ), abs_nonneg (βA), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (β₁), abs_nonneg (Real.exp 1), abs_nonneg (8 * (ρ : ℝ) * Kplus), abs_nonneg (2 / M₀.coeff 0), abs_nonneg (1 / cδM), abs_nonneg (C₀ + 2), abs_nonneg (Real.exp (384 * |P₀| + 1)), abs_nonneg (Real.log (R / 4)), abs_nonneg (Real.exp (C₀ + |Real.log (4 * R)| + 1))]
  refine ⟨Nout, Nqout, βstar, by linarith, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hβs₀ hctx hH1 hvalue hfuel hinit1 hinit2
  have hH : ∀ s ∈ Icc s₀ s₁,
      Kminus / 2 ≤ y.K s ∧ y.K s ≤ Kplus ∧ 0 ≤ (y.state s).speedE ν ρ ∧
      (y.state s).speedE ν ρ ≤ Ng.eval (refA ν (y.β s)) * (y.β s) ^ (-pExp ρ) ∧
      |(y.state s).b| + |y.h s| + |y.cVel ν s| ≤
        Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) :=
    fun s hs => hH1 s hs
  have hβ₀pos : 0 < y.β s₀ := by linarith
  have hmono := beta_mono hctx hβ₀pos (fun s hs => (hH s hs).2.2.1)
  have hβge : ∀ s ∈ Icc s₀ s₁, βstar ≤ y.β s := fun s hs => hβs₀.trans (hmono s hs)
  have hΔdef : ∀ b : ℝ, deltaScale M₀ ρ (refA ν b) b = M₀.eval (refA ν b) * b ^ (1 - pExp ρ) :=
    fun b => rfl
  -- profile facts at a large parameter
  have hprofb : ∀ b : ℝ, βstar ≤ b →
      ColdFacts canonK canonK' ν 7 b ∧
      Nδ.eval (refA ν b) ≤ Nδ'.eval (refA ν b) ∧ Ng.eval (refA ν b) ≤ Nδ'.eval (refA ν b) ∧
      Ng.eval (refA ν b) * deltaScale M₀ ρ (refA ν b) b ≤ 1 ∧
      Nδ'.eval (refA ν b) * deltaScale M₀ ρ (refA ν b) b ≤ 1 ∧
      8 * refMu ν b ≤ cδM / 2 * b ^ (1 - pExp ρ) ∧
      b ^ (-pExp ρ) ≤ M₀.coeff 0 / 2 * b ^ (1 - pExp ρ) ∧
      Dyn.refP ν b ^ (-pExp ρ) ≤ cδM * b ^ (1 - pExp ρ) ∧
      P₀ * refA ν b ^ 2 ≤ Dyn.refP ν b ∧
      cδM * b ^ (1 - pExp ρ) ≤ Nδ'.eval (refA ν b) * deltaScale M₀ ρ (refA ν b) b := by
    intro b hb
    have Fc := hCFacts b (hs_C.trans hb) ν hνI
    have ha50 : (50000 : ℝ) ≤ refA ν b := Fc.ha
    have ha1 : (1 : ℝ) ≤ refA ν b := by linarith
    have ha0 : (0 : ℝ) < refA ν b := by linarith
    have halog : refA ν b ≤ 3 * Real.log b := Fc.halog
    have hloga : Real.log b ≤ refA ν b := Fc.hloga
    have hb5 : (5 : ℝ) ≤ b := hs_five.trans hb
    have hb0 : 0 < b := by linarith
    have hexp : b ^ (1 - pExp ρ) = b ^ (-(pExp ρ - 1)) := by congr 1; ring
    have hr0 : 0 < b ^ (1 - pExp ρ) := Real.rpow_pos_of_pos hb0 _
    have hsum := hNδ' (refA ν b) ha1
    have hNg0 := Ng.eval_nonneg ha0.le
    have hNδ0 := Nδ.eval_nonneg ha0.le
    have hsplit : b ^ (-pExp ρ) = b ^ (1 - pExp ρ) * b⁻¹ := by
      rw [show -pExp ρ = (1 - pExp ρ) + (-1) by ring, Real.rpow_add hb0, Real.rpow_neg_one]
    have hPb : b ≤ Dyn.refP ν b := Fc.hPβ
    refine ⟨Fc, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := h5 b (hs_5.trans hb) _ ha1 halog
      rw [pow_zero] at h
      rw [hΔdef, hexp]; linarith
    · have h := h6 b (hs_6.trans hb) _ ha1 halog
      rw [pow_zero] at h
      rw [hΔdef, hexp]; linarith
    · have hμP : refMu ν b * Dyn.refP ν b ≤ 16 * Real.exp 7 * refA ν b ^ 3 * b ^ (1 - 1 / ν) :=
        Fc.hmuP
      have hμ0 : 0 < refMu ν b := Fc.hmu
      have h1 : refMu ν b * b ≤ 16 * Real.exp 7 * refA ν b ^ 3 * b ^ (1 - 1 / ν) :=
        le_trans (mul_le_mul_of_nonneg_left hPb hμ0.le) hμP
      have hsplit2 : b ^ (1 - 1 / ν) = b * b ^ (-(ν⁻¹)) := by
        rw [show (1 : ℝ) - 1 / ν = 1 + (-(ν⁻¹)) by rw [one_div]; ring, Real.rpow_add hb0,
          Real.rpow_one]
      rw [hsplit2] at h1
      have h2 : refMu ν b ≤ 16 * Real.exp 7 * refA ν b ^ 3 * b ^ (-(ν⁻¹)) := by
        have : refMu ν b * b ≤ (16 * Real.exp 7 * refA ν b ^ 3 * b ^ (-(ν⁻¹))) * b := by
          linarith
        exact le_of_mul_le_mul_right this hb0
      have h3 := h7 b (hs_7.trans hb) _ ha0.le halog
      have hsplit3 : b ^ (-(ν⁻¹)) = b ^ (-(ν⁻¹ + 1 - pExp ρ)) * b ^ (1 - pExp ρ) := by
        rw [← Real.rpow_add hb0]; congr 1; ring
      rw [hsplit3] at h2
      have h4 := mul_le_mul_of_nonneg_right h3 hr0.le
      calc 8 * refMu ν b
          ≤ 8 * (16 * Real.exp 7 * refA ν b ^ 3 *
              (b ^ (-(ν⁻¹ + 1 - pExp ρ)) * b ^ (1 - pExp ρ))) := by linarith
        _ = 128 * Real.exp 7 * refA ν b ^ 3 * b ^ (-(ν⁻¹ + 1 - pExp ρ)) *
              b ^ (1 - pExp ρ) := by ring
        _ ≤ cδM / 2 * b ^ (1 - pExp ρ) := h4
    · rw [hsplit]
      have h1 : b⁻¹ ≤ (2 / M₀.coeff 0)⁻¹ := inv_anti₀ (by positivity) (hs_cM.trans hb)
      rw [inv_div] at h1
      have := mul_le_mul_of_nonneg_left h1 hr0.le
      linarith
    · have h0 : Dyn.refP ν b ^ (-pExp ρ) ≤ b ^ (-pExp ρ) :=
        Real.rpow_le_rpow_of_nonpos hb0 hPb (by linarith)
      rw [hsplit] at h0
      have h1 : b⁻¹ ≤ (1 / cδM)⁻¹ := inv_anti₀ (by positivity) (hs_cδM.trans hb)
      rw [one_div, inv_inv] at h1
      have := mul_le_mul_of_nonneg_left h1 hr0.le
      linarith
    · have hlogb : 384 * |P₀| + 1 ≤ Real.log b := by
        have := Real.log_le_log (Real.exp_pos _) (hs_P0.trans hb)
        rwa [Real.log_exp] at this
      have h1 : P₀ ≤ |P₀| := le_abs_self _
      have h2 : 384 * |P₀| ≤ refA ν b := by linarith
      have ha2 : 0 ≤ refA ν b ^ 2 := sq_nonneg _
      have h3 : 384 * (P₀ * refA ν b ^ 2) ≤ refA ν b * refA ν b ^ 2 := by
        have e1 := mul_le_mul_of_nonneg_right h1 ha2
        have e2 := mul_le_mul_of_nonneg_right h2 ha2
        linarith
      have h4 : refA ν b * refA ν b ^ 2 ≤ refA ν b ^ 4 := by
        have := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ refA ν b ^ 3) ha1
        calc refA ν b * refA ν b ^ 2 = refA ν b ^ 3 := by ring
          _ ≤ refA ν b * refA ν b ^ 3 := this
          _ = refA ν b ^ 4 := by ring
      have h5 : refA ν b ^ 4 / 384 ≤ Dyn.refP ν b := Pstar_ge_pow4 ha1
      linarith
    · rw [hΔdef, hcδM]
      have h1 : Nδ'.coeff 0 ≤ Nδ'.eval (refA ν b) := Nδ'.eval_ge_const ha0.le
      have h2 : M₀.coeff 0 ≤ M₀.eval (refA ν b) := M₀.eval_ge_const ha0.le
      have h3 : Nδ'.coeff 0 * M₀.coeff 0 ≤ Nδ'.eval (refA ν b) * M₀.eval (refA ν b) :=
        mul_le_mul h1 h2 hcM0.le (Nδ'.eval_nonneg ha0.le)
      have := mul_le_mul_of_nonneg_right h3 hr0.le
      linarith
  -- chart facts at each time
  have hchart : ∀ t ∈ Icc s₀ s₁, 0 < y.K t ∧ |y.h t| ≤ 1 ∧
      2 * calWdot (y.β t) ≤ pExp ρ * chartB ρ (y.β t) (y.K t) ∧
      7 * y.β t * Real.log (y.β t) ≤ chartB ρ (y.β t) (y.K t) ∧
      (y.state t).lam ρ ≤ R / 4 ∧ 1 ≤ Real.log (y.β t) ∧
      |y.cVel ν t| ≤ Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := by
    intro t ht
    obtain ⟨hK1, hK2, he0, he1, hbhc⟩ := hH t ht
    have hβt := hβge t ht
    obtain ⟨Fc, -, -, hσ1, -, -, -, -, -, -⟩ := hprofb (y.β t) hβt
    have hK0 : 0 < y.K t := by linarith
    have hβ5 : (5 : ℝ) ≤ y.β t := hs_five.trans hβt
    have hβ0 : 0 < y.β t := by linarith
    have hlog6 : (10 : ℝ) ^ 6 ≤ Real.log (y.β t) := Fc.hlogβ
    have hlog1 : 1 ≤ Real.log (y.β t) := by
      have : (1 : ℝ) ≤ 10 ^ 6 := by norm_num
      linarith
    have hh1 : |y.h t| ≤ 1 := by
      linarith [abs_nonneg (y.state t).b, abs_nonneg (y.cVel ν t)]
    have hc : |y.cVel ν t| ≤ Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := by
      linarith [abs_nonneg (y.state t).b, abs_nonneg (y.h t)]
    have hB7 : 7 * y.β t * Real.log (y.β t) ≤ chartB ρ (y.β t) (y.K t) :=
      hBB (y.β t) (hs_B.trans hβt) (y.K t) hK0 hK2
    obtain ⟨hhl, hhu⟩ := abs_le.mp hh1
    have hW4 : calW (y.β t) ≤ 4 * Real.log (y.β t) := by
      unfold calW
      have : Real.log (Real.log (y.β t)) ≤ Real.log (y.β t) :=
        Real.log_le_log (by linarith) (Real.log_le_self hβ0.le)
      linarith
    have hexpo : (calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t ≤ Real.log (R / 4) := by
      have h1 : -(y.β t) ≤ Real.log (R / 4) := by
        have := neg_abs_le (Real.log (R / 4))
        linarith [hs_Rabs.trans hβt]
      have h2 : y.β t ≤ y.β t * Real.log (y.β t) := le_mul_of_one_le_right hβ0.le hlog1
      have h3 : 5 * Real.log (y.β t) ≤ y.β t * Real.log (y.β t) :=
        mul_le_mul_of_nonneg_right hβ5 (by linarith)
      linarith
    have hlam : (y.state t).lam ρ ≤ R / 4 := by
      have := Real.exp_le_exp.mpr hexpo
      rw [Real.exp_log (by positivity)] at this
      exact this
    exact ⟨hK0, hh1, two_calWdot_le hρ (hs_E.trans hβt) hK0 hK2 (hs_8.trans hβt), hB7, hlam,
      hlog1, hc⟩
  -- the hypotheses in explicit form
  have hvalue' : ∀ t ∈ Icc s₀ s₁, ∀ x, stripCut Kh innerC0 (Dyn.refP ν (y.β t)) ≤ x → x ≤ 4 * (R / (y.state t).lam ρ) →
      -(Cm * (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) * √(x / stripCut Kh innerC0 (Dyn.refP ν (y.β t)))) ≤ (y.state t).rawZv ν ρ T x ∧
        (y.state t).rawZv ν ρ T x ≤ (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) * (2 - √(stripCut Kh innerC0 (Dyn.refP ν (y.β t)) / x)) :=
    fun t ht x hx1 hx2 => hvalue t ht x ⟨hx1, hx2⟩
  have hfuel' : ∀ t ∈ Icc s₀ s₁, ∀ x, stripCut Kh innerC0 (Dyn.refP ν (y.β t)) ≤ x → x ≤ 4 * (R / (y.state t).lam ρ) →
      0 ≤ (y.state t).fullFuel ν ρ F x ∧ (y.state t).fullFuel ν ρ F x ≤ CF * refA ν (y.β t) * (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ^ 2 * Dyn.refP ν (y.β t) ^ (-J) /
        (profEvalE ν (y.β t) x * Real.exp (lawQB ρ (chartB ρ (y.β t) (y.K t)) ((y.state t).yh ν x))) *
        √(stripCut Kh innerC0 (Dyn.refP ν (y.β t)) / x) :=
    fun t ht x hx1 hx2 => hfuel t ht x ⟨hx1, hx2⟩
  have hinit1' : ∀ x ∈ Ioo (stripCut Kh innerC0 (Dyn.refP ν (y.β s₀))) (stripCut Kh innerC0 (Dyn.refP ν (y.β s₀)) + 3 / refA ν (y.β s₀)),
      DifferentiableAt ℝ (fun x => (y.state s₀).rawZv ν ρ T x) x ∧
      |deriv (fun x => (y.state s₀).rawZv ν ρ T x) x| ≤ Nin.eval (refA ν (y.β s₀)) * Dyn.refP ν (y.β s₀) * (Nδ.eval (refA ν (y.β s₀)) * deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀)) :=
    fun x hx => hinit1 x hx
  have hinit2' : ∀ x ∈ Ioo (stripCut Kh innerC0 (Dyn.refP ν (y.β s₀)) + 1 / refA ν (y.β s₀)) (4 * (R / (y.state s₀).lam ρ)),
      DifferentiableAt ℝ (fun x => (y.state s₀).rawZv ν ρ T x) x ∧
      |deriv (fun x => (y.state s₀).rawZv ν ρ T x) x| ≤ Nin.eval (refA ν (y.β s₀)) * (Nδ.eval (refA ν (y.β s₀)) * deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀)) *
        (1 + x) ^ (3 / 2 : ℝ) :=
    fun x hx => hinit2 x hx
  have hlaw : ∀ Bq z : ℝ, lawQB ρ Bq z = QBf (ρ : ℝ) Bq z := fun Bq z => by
    unfold lawQB QBf
    rw [Real.rpow_natCast]
  -- comparison of the two scales
  have hδδ' : ∀ b : ℝ, βstar ≤ b → 0 ≤ deltaScale M₀ ρ (refA ν b) b ∧
      0 ≤ Nδ.eval (refA ν b) * deltaScale M₀ ρ (refA ν b) b ∧
      Nδ.eval (refA ν b) * deltaScale M₀ ρ (refA ν b) b ≤
        Nδ'.eval (refA ν b) * deltaScale M₀ ρ (refA ν b) b := by
    intro b hb
    obtain ⟨Fc, hNδle, -, -, -, -, -, -, -, -⟩ := hprofb b hb
    have ha50 : (50000 : ℝ) ≤ refA ν b := Fc.ha
    have ha0 : (0 : ℝ) ≤ refA ν b := by linarith
    have hb0 : 0 < b := by linarith [hs_five.trans hb]
    have hΔ0 : 0 ≤ deltaScale M₀ ρ (refA ν b) b := by
      rw [hΔdef]
      exact mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_nonneg hb0.le _)
    exact ⟨hΔ0, mul_nonneg (Nδ.eval_nonneg ha0) hΔ0, mul_le_mul_of_nonneg_right hNδle hΔ0⟩
  -- the slow chart
  have hslowO := hslow (hs_slow.trans hβs₀) hctx hH1
  -- the abstract theorem
  have hmain := habs (s₀ := s₀) (s₁ := s₁) (a := fun t => refA ν (y.β t)) (P := fun t => Dyn.refP ν (y.β t))
    (δ := fun t => (Nδ'.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t))) (Ξ := fun t => (R / (y.state t).lam ρ)) (aeff := fun t => y.aEff ν t)
    (e := fun t => (y.state t).speedE ν ρ) (ε := fun t => (y.state t).eps ν ρ) (c := fun t => y.cVel ν t)
    (B := fun t => chartB ρ (y.β t) (y.K t)) (v := fun t x => (y.state t).rawZv ν ρ T x)
    (H := fun t x => (y.state t).eps ν ρ * (y.state t).rawZv ν ρ T x + ν⁻¹ * (Real.exp (refW canonK canonK' ν (y.β t) x) * Real.exp (QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t))) *
        Real.exp ((y.state t).rawZv ν ρ T x + QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) ((refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) + (y.state t).rawZv ν ρ T x) -
          QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t)) * (y.state t).fullFuel ν ρ F x +
      (-(ν⁻¹ * (Real.exp (refW canonK canonK' ν (y.β t) x) * refF canonK canonK' ν (y.β t) x)) - (y.state t).speedE ν ρ * (y.β t * deriv (fun β' => refW canonK canonK' ν β' x) (y.β t)) + (y.state t).eps ν ρ * (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) + y.cVel ν t * (-(x * refW' canonK canonK' ν (y.β t) x) - 2)))
    (E₀ := fun t x => (Real.exp (refW canonK canonK' ν (y.β t) x) * Real.exp (QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t)))) (yh := fun t x => (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t))
    (w0dot := fun t x => (y.β t * deriv (fun β' => refW canonK canonK' ν β' x) (y.β t))) (r := fun t x => (ν⁻¹ * (Real.exp (refW canonK canonK' ν (y.β t) x) * refF canonK canonK' ν (y.β t) x)))
    (Fav := fun t x => (-(x * refW' canonK canonK' ν (y.β t) x) - 2)) (F := fun t x => (y.state t).fullFuel ν ρ F x)
    hslowO ?hbig ?hvc ?hdx ?hpde ?hval ?hslowf ?hprof ?hin1 ?hin2 ?hPup
  case hbig =>
    intro t ht
    obtain ⟨-, -, -, -, hlam, -, -⟩ := hchart t ht
    obtain ⟨-, -, -, -, -, -, -, -, hP₀a, -⟩ := hprofb (y.β t) (hβge t ht)
    refine ⟨hP₀a, ?_⟩
    have hlam0 : 0 < (y.state t).lam ρ := Real.exp_pos _
    show 4 ≤ R / (y.state t).lam ρ
    rw [le_div_iff₀ hlam0]; linarith
  case hvc =>
    have h := (hcont ν hνI hctx (fun s hs => hs_cont.trans (hβge s hs))
      (fun s hs => (hchart s hs).1)).1
    exact h.mono fun p hp => hp.1
  case hdx =>
    intro t ht x _
    have htI : t ∈ Icc s₀ s₁ := ⟨ht.1.le, ht.2⟩
    have hτ0 : 0 < y.τ t := tau_pos hctx t ht
    have hτ : y.τ t ∈ Ioo 0 τmax := ⟨hτ0, (hctx.τ_mem t htI).2⟩
    have hSP := hS (y.β t) (hs_S.trans (hβge t htI)) ν hνI
    have hT2 : Differentiable ℝ (T (y.τ t)) :=
      (hctx.sol.contDiffSpace_T _ hτ).differentiable (by norm_num)
    have hlin : DifferentiableAt ℝ (fun z : ℝ => (y.state t).lam ρ * z) x :=
      differentiableAt_id.const_mul _
    have h1 : DifferentiableAt ℝ
        (fun z => (y.state t).q * (T (y.τ t) ((y.state t).lam ρ * z) - (y.state t).Theta ρ))
        x := (((hT2 _).comp x hlin).sub_const _).const_mul _
    have h2 : DifferentiableAt ℝ (fun z => profW ν (y.β t) z) x :=
      (steady_even hSP hν0 x).2.2.1.differentiableAt
    exact (h1.sub h2).add_const _
  case hpde =>
    intro t ht x _
    have htI : t ∈ Icc s₀ s₁ := Ioo_subset_Icc_self ht
    have hτ0 : 0 < y.τ t := tau_pos hctx t ⟨ht.1, ht.2.le⟩
    obtain ⟨hK0, -, hBW, -, -, -, -⟩ := hchart t htI
    obtain ⟨vx, vxx, hvx, hvxx, hvs⟩ := hveq ν hνI hctx t ht (hs_eq.trans (hβge t htI)) hK0
      hτ0 hBW x
    have hd1 : deriv (fun x => (y.state t).rawZv ν ρ T x) =ᶠ[𝓝 x] vx := hvx.mono fun z hz => hz.deriv
    have hd2 : HasDerivAt (deriv (fun x => (y.state t).rawZv ν ρ T x)) vxx x :=
      hvxx.congr_of_eventuallyEq hd1
    have hd3 : deriv (fun x => (y.state t).rawZv ν ρ T x) x = vx x := hvx.self_of_nhds.deriv
    refine ⟨vxx, _, hd2, hvs, ?_⟩
    have hΦ := fullFuel_eq ν ρ F y t x
    have hG : Real.exp (QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t)) *
        Real.exp ((y.state t).rawZv ν ρ T x + QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) ((refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) + (y.state t).rawZv ν ρ T x) -
          QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t)) =
        rawExp ρ (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) ((y.state t).rawZv ν ρ T x) := by
      rw [← Real.exp_add]
      show _ = Real.exp ((y.state t).rawZv ν ρ T x + QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) ((refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) + (y.state t).rawZv ν ρ T x))
      congr 1; ring
    have haeff : y.aEff ν t = refA ν (y.β t) + y.cVel ν t := rfl
    show _ = vxx - y.aEff ν t * x * deriv (fun x => (y.state t).rawZv ν ρ T x) x + ((y.state t).eps ν ρ * (y.state t).rawZv ν ρ T x + ν⁻¹ * (Real.exp (refW canonK canonK' ν (y.β t) x) * Real.exp (QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t))) *
        Real.exp ((y.state t).rawZv ν ρ T x + QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) ((refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) + (y.state t).rawZv ν ρ T x) -
          QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t)) * (y.state t).fullFuel ν ρ F x +
      (-(ν⁻¹ * (Real.exp (refW canonK canonK' ν (y.β t) x) * refF canonK canonK' ν (y.β t) x)) - (y.state t).speedE ν ρ * (y.β t * deriv (fun β' => refW canonK canonK' ν β' x) (y.β t)) + (y.state t).eps ν ρ * (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) + y.cVel ν t * (-(x * refW' canonK canonK' ν (y.β t) x) - 2)))
    rw [hd3, haeff, ← hG, hΦ]
    ring
  case hval =>
    intro t ht x hx1 hx2
    obtain ⟨h1, h2⟩ := hvalue' t ht x hx1 hx2
    obtain ⟨hΔ0, hδ0, hle⟩ := hδδ' (y.β t) (hβge t ht)
    obtain ⟨Fc, -, -, -, -, -, -, -, -, -⟩ := hprofb (y.β t) (hβge t ht)
    have hcut1 : 1 ≤ stripCut Kh innerC0 (Dyn.refP ν (y.β t)) := by
      have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν (y.β t) := Fc.hPb
      have hP0 : 0 < Dyn.refP ν (y.β t) := by
        have : (0 : ℝ) < 10 ^ 8 := by norm_num
        linarith
      have hlogP : 0 ≤ Real.log (Dyn.refP ν (y.β t)) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
        linarith)
      have hl1 : 1 ≤ Real.log (Dyn.refP ν (y.β t)) := by
        have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ Dyn.refP ν (y.β t) by
          have := Real.exp_one_lt_d9
          have h8 : (3 : ℝ) ≤ 10 ^ 8 := by norm_num
          linarith)
        rwa [Real.log_exp] at h
      have hc0 := innerC0_bounds
      have : 0 ≤ (Kh * Real.log (Dyn.refP ν (y.β t)) - innerC0) / Dyn.refP ν (y.β t) := by
        apply div_nonneg _ hP0.le
        have : 66 * 1 ≤ Kh * Real.log (Dyn.refP ν (y.β t)) :=
          mul_le_mul (by linarith) hl1 (by norm_num) hKh0.le
        linarith [hc0.2]
      show 1 ≤ 1 + (Kh * Real.log (Dyn.refP ν (y.β t)) - innerC0) / Dyn.refP ν (y.β t)
      linarith
    have hx0 : 0 < x := by linarith
    have hsq1 : √(stripCut Kh innerC0 (Dyn.refP ν (y.β t)) / x) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by
        rw [one_pow]; exact (div_le_one hx0).mpr hx1⟩
    constructor
    · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hCm)
        (Real.sqrt_nonneg (x / stripCut Kh innerC0 (Dyn.refP ν (y.β t))))
      linarith
    · have := mul_le_mul_of_nonneg_right hle
        (by linarith : (0 : ℝ) ≤ 2 - √(stripCut Kh innerC0 (Dyn.refP ν (y.β t)) / x))
      linarith
  case hslowf =>
    intro t ht
    have htI : t ∈ Icc s₀ s₁ := Ioo_subset_Icc_self ht
    have hβt := hβge t htI
    obtain ⟨hK0, hh1, hBW, hB7, hlam, hlog1, hc⟩ := hchart t htI
    obtain ⟨hK1, hK2, he0, he1, -⟩ := hH t htI
    obtain ⟨Fc, hNδle, hNgle, hσ1, hδ'1, hμ8, hbp, hPp, hP₀a, hcδle⟩ := hprofb (y.β t) hβt
    obtain ⟨hΔ0, -, -⟩ := hδδ' (y.β t) hβt
    have ha50 : (50000 : ℝ) ≤ refA ν (y.β t) := Fc.ha
    have ha1 : (1 : ℝ) ≤ refA ν (y.β t) := by linarith
    have ha0 : (0 : ℝ) < refA ν (y.β t) := by linarith
    have hβ5 : (5 : ℝ) ≤ y.β t := hs_five.trans hβt
    have hβ0 : 0 < y.β t := by linarith
    have hμ0 : 0 < refMu ν (y.β t) := Fc.hmu
    have hr0 : 0 < (y.β t) ^ (1 - pExp ρ) := Real.rpow_pos_of_pos hβ0 _
    have hδ'0 : 0 ≤ (Nδ'.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) := mul_nonneg (Nδ'.eval_nonneg ha0.le) hΔ0
    have hA8 : Real.exp (2 * y.h t) ≤ 8 := by
      have : Real.exp (2 * y.h t) ≤ Real.exp 2 :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp hh1).2])
      exact this.trans exp_two_le_eight
    have heps : (y.state t).eps ν ρ = (y.state t).speedE ν ρ + Real.exp (2 * y.h t) * refMu ν (y.β t) := rfl
    have hAμ : Real.exp (2 * y.h t) * refMu ν (y.β t) ≤ cδM / 2 * (y.β t) ^ (1 - pExp ρ) :=
      le_trans (mul_le_mul_of_nonneg_right hA8 hμ0.le) hμ8
    have hehalf : (y.state t).speedE ν ρ ≤ (Nδ'.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) / 2 := by
      have h1 : Ng.eval (refA ν (y.β t)) * (y.β t) ^ (-pExp ρ) ≤
          Ng.eval (refA ν (y.β t)) * (M₀.coeff 0 / 2 * (y.β t) ^ (1 - pExp ρ)) :=
        mul_le_mul_of_nonneg_left hbp (Ng.eval_nonneg ha0.le)
      have h2 : M₀.coeff 0 ≤ M₀.eval (refA ν (y.β t)) := M₀.eval_ge_const ha0.le
      have h3 : Ng.eval (refA ν (y.β t)) * (M₀.coeff 0 * (y.β t) ^ (1 - pExp ρ)) ≤
          Nδ'.eval (refA ν (y.β t)) * (M₀.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ)) :=
        mul_le_mul hNgle (mul_le_mul_of_nonneg_right h2 hr0.le)
          (mul_nonneg hcM0.le hr0.le) (Nδ'.eval_nonneg ha0.le)
      rw [← hΔdef] at h3
      linarith
    refine ⟨?_, ?_, hδ'1, ?_, ?_, ?_⟩
    · rw [heps]
      linarith [mul_nonneg (Real.exp_pos (2 * y.h t)).le hμ0.le]
    · rw [heps]
      have h1 : (Nδ'.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ≤ refA ν (y.β t) * (Nδ'.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) := le_mul_of_one_le_left hδ'0 ha1
      linarith
    · rw [one_mul]
      exact hc.trans (mul_le_mul_of_nonneg_right hNgle hΔ0)
    · have h1 : (Nδ'.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ≤ refA ν (y.β t) * (Nδ'.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) := le_mul_of_one_le_left hδ'0 ha1
      linarith
    · have h2 : y.β t ≤ y.β t * Real.log (y.β t) := le_mul_of_one_le_right hβ0.le hlog1
      have := hs_C0.trans hβt
      linarith
  case hprof =>
    intro t ht x hx
    obtain ⟨hx1, hx2⟩ := hx
    have htI : t ∈ Icc s₀ s₁ := Ioo_subset_Icc_self ht
    have hβt := hβge t htI
    obtain ⟨hK0, hh1, hBW, hB7, hlam, hlog1, hc⟩ := hchart t htI
    obtain ⟨Fc, hNδle, hNgle, hσ1, hδ'1, hμ8, hbp, hPp, hP₀a, hcδle⟩ := hprofb (y.β t) hβt
    obtain ⟨hΔ0, hδ0, hle⟩ := hδδ' (y.β t) hβt
    have ha50 : (50000 : ℝ) ≤ refA ν (y.β t) := Fc.ha
    have ha0 : (0 : ℝ) < refA ν (y.β t) := by linarith
    have hβ5 : (5 : ℝ) ≤ y.β t := hs_five.trans hβt
    have hβ0 : 0 < y.β t := by linarith
    have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν (y.β t) := Fc.hPb
    have hP0 : 0 < Dyn.refP ν (y.β t) := by
      have : (0 : ℝ) < 10 ^ 8 := by norm_num
      linarith
    have hPβ : y.β t ≤ Dyn.refP ν (y.β t) := Fc.hPβ
    have hlogP0 : 0 ≤ Real.log (Dyn.refP ν (y.β t)) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
      linarith)
    have hlogβP : Real.log (y.β t) ≤ Real.log (Dyn.refP ν (y.β t)) := Real.log_le_log hβ0 hPβ
    have hlam0 : 0 < (y.state t).lam ρ := Real.exp_pos _
    obtain ⟨hhl, hhu⟩ := abs_le.mp hh1
    -- the hot cut lies beyond the cut of the forcing lemma
    obtain ⟨hy, hy0⟩ := hZ (y.β t) (hs_Z.trans hβt) ν hνI
    have Fa := hA (y.β t) (hs_A.trans hβt) ν hνI _ hy hy0
    have hηR : innerC0 + Dyn.refP ν (y.β t) * (aR (y.β t) (mZero canonK canonK' (y.β t) ν) - 1) =
        cutZ (y.β t) := Fa.hηR
    have haR : aR (y.β t) (mZero canonK canonK' (y.β t) ν) =
        1 + (cutZ (y.β t) - innerC0) / Dyn.refP ν (y.β t) := by
      have : Dyn.refP ν (y.β t) * (aR (y.β t) (mZero canonK canonK' (y.β t) ν) - 1) =
          cutZ (y.β t) - innerC0 := by linarith
      field_simp
      linarith
    have hcut : aR (y.β t) (mZero canonK canonK' (y.β t) ν) +
        20 * (pExp ρ + 3) * Real.log (Dyn.refP ν (y.β t)) / Dyn.refP ν (y.β t) ≤ stripCut Kh innerC0 (Dyn.refP ν (y.β t)) := by
      rw [haR]
      show _ ≤ 1 + (Kh * Real.log (Dyn.refP ν (y.β t)) - innerC0) / Dyn.refP ν (y.β t)
      have hcutZ : cutZ (y.β t) = 6 * Real.log (y.β t) := rfl
      rw [hcutZ]
      have h1 : (66 + 20 * pExp ρ) * Real.log (Dyn.refP ν (y.β t)) ≤ Kh * Real.log (Dyn.refP ν (y.β t)) :=
        mul_le_mul_of_nonneg_right hKh hlogP0
      have h2 : 6 * Real.log (y.β t) - innerC0 + 20 * (pExp ρ + 3) * Real.log (Dyn.refP ν (y.β t)) ≤
          Kh * Real.log (Dyn.refP ν (y.β t)) - innerC0 := by linarith
      have e : 1 + (6 * Real.log (y.β t) - innerC0) / Dyn.refP ν (y.β t) +
          20 * (pExp ρ + 3) * Real.log (Dyn.refP ν (y.β t)) / Dyn.refP ν (y.β t) =
          1 + (6 * Real.log (y.β t) - innerC0 + 20 * (pExp ρ + 3) * Real.log (Dyn.refP ν (y.β t))) /
            Dyn.refP ν (y.β t) := by ring
      rw [e]
      have := div_le_div_of_nonneg_right h2 hP0.le
      linarith
    have hR1 : 1 ≤ aR (y.β t) (mZero canonK canonK' (y.β t) ν) := Fa.hR1
    have hx_ge : x ≥ aR (y.β t) (mZero canonK canonK' (y.β t) ν) +
        20 * (pExp ρ + 3) * Real.log (Dyn.refP ν (y.β t)) / Dyn.refP ν (y.β t) := le_trans hcut hx1.le
    have hx1' : 1 ≤ x := by
      have : 0 ≤ 20 * (pExp ρ + 3) * Real.log (Dyn.refP ν (y.β t)) / Dyn.refP ν (y.β t) := by
        apply div_nonneg _ hP0.le
        exact mul_nonneg (by linarith) hlogP0
      linarith
    have hx0 : 0 < x := by linarith
    obtain ⟨⟨hyh, hwdot, hr0, hr1, hFav⟩, -, -, -⟩ := hforce (y.β t) (hs_force.trans hβt) ν hνI
      (y.h t) 0 0 0 hh1 le_rfl le_rfl x hx_ge
    have hW : refW canonK canonK' ν (y.β t) x = asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x := by
      rw [refW_eq_abs, abs_of_pos hx0]
    have hWd : (fun β' => refW canonK canonK' ν β' x) =
        fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
      funext β'
      rw [refW_eq_abs, abs_of_pos hx0]
    have hF : refF canonK canonK' ν (y.β t) x =
        asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x := by
      show asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) |x| = _
      rw [abs_of_pos hx0]
    have hW' : refW' canonK canonK' ν (y.β t) x =
        asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x :=
      oddExt_of_nonneg hx0.le
    have hRR : (ν⁻¹ * (Real.exp (refW canonK canonK' ν (y.β t) x) * refF canonK canonK' ν (y.β t) x)) = profR canonK canonK' ν (y.β t) x := by
      rw [hW, hF]; unfold profR; ring
    have hB0 : 0 < chartB ρ (y.β t) (y.K t) := by
      have : 0 < 7 * y.β t * Real.log (y.β t) := by positivity
      linarith
    have hE0pos : 0 < (Real.exp (refW canonK canonK' ν (y.β t) x) * Real.exp (QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t))) := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have hyh' : |(refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) + 2 * Real.log x| ≤ C₀ := by rw [hW]; exact hyh
    have hfu := hfuel' t htI x hx1.le hx2.le
    have hyhdef : (y.state t).yh ν x = (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) := by
      show profW ν (y.β t) x - (calW (y.β t) + 2 * y.h t) = _
      rw [profW_eq]; ring
    have hE0eq : profEvalE ν (y.β t) x * Real.exp (lawQB ρ (chartB ρ (y.β t) (y.K t)) ((y.state t).yh ν x)) =
        (Real.exp (refW canonK canonK' ν (y.β t) x) * Real.exp (QBf (ρ : ℝ) (chartB ρ (y.β t) (y.K t)) (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t))) := by
      rw [hyhdef, hlaw]; rfl
    rw [hE0eq] at hfu
    refine ⟨hE0pos, hyh', ?_, ?_, ?_, ?_, ?_, ?_, hfu.1, ?_, rfl⟩
    · rw [hWd]; exact hwdot
    · rw [hRR]; exact hr0
    · rw [hRR]; exact hr1
    · rw [hW']; exact hFav
    · -- `y_h ≥ −B`
      have hyl : -C₀ - 2 * Real.log x ≤ (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) := by linarith [(abs_le.mp hyh').1]
      have hlogx : Real.log x ≤ Real.log (4 * R) -
          ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t) := by
        have h1 := Real.log_le_log hx0 hx2.le
        have h2 : Real.log (4 * (R / (y.state t).lam ρ)) =
            Real.log (4 * R) - Real.log ((y.state t).lam ρ) := by
          rw [show 4 * (R / (y.state t).lam ρ) = 4 * R / (y.state t).lam ρ by ring,
            Real.log_div (by positivity) hlam0.ne']
        have h3 : Real.log ((y.state t).lam ρ) = (calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t :=
          Real.log_exp _
        linarith
      have hWlow : 2 * Real.log (y.β t) ≤ calW (y.β t) := by
        unfold calW
        linarith [Real.log_nonneg hlog1]
      have hlogβ : C₀ + |Real.log (4 * R)| + 1 ≤ Real.log (y.β t) := by
        have := Real.log_le_log (Real.exp_pos _) (hs_W.trans hβt)
        rwa [Real.log_exp] at this
      have := le_abs_self (Real.log (4 * R))
      linarith
    · -- physical nonnegativity
      obtain ⟨hΘ0, hqΘ', hΘB⟩ := theta_facts hρ hβ0 hK0
      have hq0 : 0 < (y.state t).q := div_pos hβ0 hK0
      have hqΘ : (y.state t).q * (y.state t).Theta ρ = ρ * chartB ρ (y.β t) (y.K t) := by
        show y.β t / y.K t * (y.β t / ((ρ : ℝ) * y.K t)) ^ (1 / ((ρ : ℝ) - 1)) = _
        rw [hqΘ', ← hΘB, mul_assoc, Real.rpow_sub_one hΘ0.ne']
        field_simp
      have hYV : (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) + (y.state t).rawZv ν ρ T x = (y.state t).q *
          (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) := by
        show (refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t) + ((y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) -
          (y.state t).Theta ρ) - profW ν (y.β t) x + (calW (y.β t) + 2 * y.h t)) = _
        rw [profW_eq]; ring
      rw [hYV]
      have hT0 : 0 ≤ T (y.τ t) ((y.state t).lam ρ * x) :=
        hctx.nonneg_T _ (hctx.τ_mem t htI) _
      have hρB : 0 < (ρ : ℝ) * chartB ρ (y.β t) (y.K t) := mul_pos hρ0 hB0
      have e1 : 1 + (y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) -
            (y.state t).Theta ρ) / ((ρ : ℝ) * chartB ρ (y.β t) (y.K t)) =
          (y.state t).q * T (y.τ t) ((y.state t).lam ρ * x) / ((ρ : ℝ) * chartB ρ (y.β t) (y.K t)) := by
        rw [mul_sub, hqΘ]
        field_simp
        ring
      rw [e1]
      exact div_nonneg (mul_nonneg hq0.le hT0) hρB.le
    · -- the fuel barrier with the larger scale
      refine hfu.2.trans ?_
      have hδ2 : (Nδ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ^ 2 ≤ (Nδ'.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ^ 2 := pow_le_pow_left₀ hδ0 hle 2
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ2 (mul_nonneg hCF ha0.le))
          (Real.rpow_nonneg hP0.le _)) hE0pos.le) (Real.sqrt_nonneg _)
  case hin1 =>
    intro x hx
    obtain ⟨hd, hb⟩ := hinit1' x hx
    obtain ⟨Fc, -, -, -, -, -, -, -, -, -⟩ := hprofb (y.β s₀) hβs₀
    obtain ⟨hΔ0, hδ0, hle⟩ := hδδ' (y.β s₀) hβs₀
    have ha50 : (50000 : ℝ) ≤ refA ν (y.β s₀) := Fc.ha
    have ha1 : (1 : ℝ) ≤ refA ν (y.β s₀) := by linarith
    have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν (y.β s₀) := Fc.hPb
    have hP0 : 0 < Dyn.refP ν (y.β s₀) := by
      have : (0 : ℝ) < 10 ^ 8 := by norm_num
      linarith
    have h1 : Nin.eval (refA ν (y.β s₀)) ≤ CNin * (refA ν (y.β s₀)) ^ (Nin.deg : ℝ) := by
      rw [Real.rpow_natCast, hCNin]; exact posPoly_eval_le Nin ha1
    refine ⟨hd.hasDerivAt, hb.trans ?_⟩
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hP0.le) hle hδ0
      (mul_nonneg (mul_nonneg hCNin0 (Real.rpow_nonneg (by linarith) _)) hP0.le)
  case hin2 =>
    intro x hx
    obtain ⟨hd, hb⟩ := hinit2' x hx
    obtain ⟨Fc, -, -, -, -, -, -, -, -, -⟩ := hprofb (y.β s₀) hβs₀
    obtain ⟨hΔ0, hδ0, hle⟩ := hδδ' (y.β s₀) hβs₀
    have ha50 : (50000 : ℝ) ≤ refA ν (y.β s₀) := Fc.ha
    have ha1 : (1 : ℝ) ≤ refA ν (y.β s₀) := by linarith
    have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν (y.β s₀) := Fc.hPb
    have hP0 : 0 < Dyn.refP ν (y.β s₀) := by
      have : (0 : ℝ) < 10 ^ 8 := by norm_num
      linarith
    have hc0 := innerC0_bounds
    have hx0 : 0 ≤ 1 + x := by
      have h3 : 0 ≤ 1 / refA ν (y.β s₀) := by positivity
      have hlogP : 0 ≤ Real.log (Dyn.refP ν (y.β s₀)) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
        linarith)
      have hcut : -1 ≤ stripCut Kh innerC0 (Dyn.refP ν (y.β s₀)) := by
        show -1 ≤ 1 + (Kh * Real.log (Dyn.refP ν (y.β s₀)) - innerC0) / Dyn.refP ν (y.β s₀)
        have : -1 ≤ (Kh * Real.log (Dyn.refP ν (y.β s₀)) - innerC0) / Dyn.refP ν (y.β s₀) := by
          rw [le_div_iff₀ hP0]
          have := mul_nonneg hKh0.le hlogP
          have h18 : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
          linarith [hc0.2]
        linarith
      linarith [hx.1]
    have h1 : Nin.eval (refA ν (y.β s₀)) ≤ CNin * (refA ν (y.β s₀)) ^ (Nin.deg : ℝ) := by
      rw [Real.rpow_natCast, hCNin]; exact posPoly_eval_le Nin ha1
    refine ⟨hd.hasDerivAt, hb.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul h1 hle hδ0
      (mul_nonneg hCNin0 (Real.rpow_nonneg (by linarith) _))) (Real.rpow_nonneg hx0 _)
  case hPup =>
    intro t ht
    obtain ⟨Fc, -, -, -, -, -, -, -, -, -⟩ := hprofb (y.β t) (hβge t ht)
    have ha50 : (50000 : ℝ) ≤ refA ν (y.β t) := Fc.ha
    exact (Pstar_bounds (by linarith)).2
  -- the conclusions
  obtain ⟨hnear, hfar, hgauss⟩ := hmain
  intro s hs
  obtain ⟨Fc, hNδle, hNgle, -, -, -, -, -, -, -⟩ := hprofb (y.β s) (hβge s hs)
  obtain ⟨hΔ0, hδ0, hle⟩ := hδδ' (y.β s) (hβge s hs)
  have ha50 : (50000 : ℝ) ≤ refA ν (y.β s) := Fc.ha
  have ha1 : (1 : ℝ) ≤ refA ν (y.β s) := by linarith
  have ha0 : (0 : ℝ) < refA ν (y.β s) := by linarith
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν (y.β s) := Fc.hPb
  have hP0 : 0 < Dyn.refP ν (y.β s) := by
    have : (0 : ℝ) < 10 ^ 8 := by norm_num
    linarith
  have hdeg0 : (0 : ℝ) ≤ (Nin.deg : ℝ) := Nat.cast_nonneg _
  have hmaxle : (refA ν (y.β s)) ^ (max 1 (Nin.deg : ℝ)) ≤ (refA ν (y.β s)) ^ (Nin.deg + 1) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le ha1
    push_cast
    exact max_le (by linarith) (by linarith)
  have hmax0 : 0 ≤ (refA ν (y.β s)) ^ (max 1 (Nin.deg : ℝ)) := Real.rpow_nonneg ha0.le _
  have hN1 := hNout (refA ν (y.β s)) ha1
  have hN2 : Nabs * (refA ν (y.β s)) ^ (max 1 (Nin.deg : ℝ)) * Nδ'.eval (refA ν (y.β s)) ≤
      Nout.eval (refA ν (y.β s)) * Nδ.eval (refA ν (y.β s)) :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmaxle hN0)
      (Nδ'.eval_nonneg ha0.le)) hN1
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have h := hnear s hs x hx
    show |-(x * deriv (fun x => (y.state s).rawZv ν ρ T x) x)| ≤ Nout.eval (refA ν (y.β s)) * Dyn.refP ν (y.β s) * (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))
    rw [abs_neg]
    refine h.trans ?_
    calc Nabs * (refA ν (y.β s)) ^ (max 1 (Nin.deg : ℝ)) * Dyn.refP ν (y.β s) * (Nδ'.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))
        = (Nabs * (refA ν (y.β s)) ^ (max 1 (Nin.deg : ℝ)) * Nδ'.eval (refA ν (y.β s))) *
            (Dyn.refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) := by ring
      _ ≤ (Nout.eval (refA ν (y.β s)) * Nδ.eval (refA ν (y.β s))) * (Dyn.refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) :=
          mul_le_mul_of_nonneg_right hN2 (mul_nonneg hP0.le hΔ0)
      _ = Nout.eval (refA ν (y.β s)) * Dyn.refP ν (y.β s) * (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) := by ring
  · have h := hfar s hs x hx
    have hx0 : 0 ≤ 1 + x := by
      have hc0 := innerC0_bounds
      have hlogP : 0 ≤ Real.log (Dyn.refP ν (y.β s)) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
        linarith)
      have hcut : -1 ≤ stripCut Kh innerC0 (Dyn.refP ν (y.β s)) := by
        show -1 ≤ 1 + (Kh * Real.log (Dyn.refP ν (y.β s)) - innerC0) / Dyn.refP ν (y.β s)
        have : -1 ≤ (Kh * Real.log (Dyn.refP ν (y.β s)) - innerC0) / Dyn.refP ν (y.β s) := by
          rw [le_div_iff₀ hP0]
          have := mul_nonneg hKh0.le hlogP
          have h18 : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
          linarith [hc0.2]
        linarith
      have h3 : 0 ≤ 2 / refA ν (y.β s) := by positivity
      have hx1 : stripCut Kh innerC0 (Dyn.refP ν (y.β s)) + 2 / refA ν (y.β s) ≤ x := hx.1
      linarith
    show |-(x * deriv (fun x => (y.state s).rawZv ν ρ T x) x)| ≤
      Nout.eval (refA ν (y.β s)) * (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) * (1 + x) ^ (5 / 2 : ℝ)
    rw [abs_neg]
    refine h.trans ?_
    have hpw : 0 ≤ (1 + x) ^ (5 / 2 : ℝ) := Real.rpow_nonneg hx0 _
    calc Nabs * (refA ν (y.β s)) ^ (max 1 (Nin.deg : ℝ)) * (Nδ'.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) * (1 + x) ^ (5 / 2 : ℝ)
        = (Nabs * (refA ν (y.β s)) ^ (max 1 (Nin.deg : ℝ)) * Nδ'.eval (refA ν (y.β s))) *
            (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) * (1 + x) ^ (5 / 2 : ℝ)) := by ring
      _ ≤ (Nout.eval (refA ν (y.β s)) * Nδ.eval (refA ν (y.β s))) *
            (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) * (1 + x) ^ (5 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hN2 (mul_nonneg hΔ0 hpw)
      _ = Nout.eval (refA ν (y.β s)) * (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) * (1 + x) ^ (5 / 2 : ℝ) := by ring
  · have h := hgauss s hs
    have hfun : (fun x => ((1 + x) ^ q * Dyn.dilOp (fun x => (y.state s).rawZv ν ρ T x) x) ^ 2 *
          gw (refA ν (y.β s)) x) =
        fun x => ((1 + x) ^ q * (x * deriv (fun x => (y.state s).rawZv ν ρ T x) x)) ^ 2 *
          gw (refA ν (y.β s)) x := by
      funext x
      unfold Dyn.dilOp
      ring
    show √(∫ x in Icc (stripCut Kg innerC0 (Dyn.refP ν (y.β s))) (2 * (R / (y.state s).lam ρ)),
        ((1 + x) ^ q * Dyn.dilOp (fun x => (y.state s).rawZv ν ρ T x) x) ^ 2 * gw (refA ν (y.β s)) x) ≤
      Nqout.eval (refA ν (y.β s)) * √(Dyn.refP ν (y.β s)) * (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))
    rw [hfun]
    refine h.trans ?_
    have h14 : (1 + refA ν (y.β s)) ^ (1 / 4 : ℝ) ≤ 2 * refA ν (y.β s) := by
      have h1 : (1 + refA ν (y.β s)) ^ (1 / 4 : ℝ) ≤ (1 + refA ν (y.β s)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at h1
      linarith
    have h140 : 0 ≤ (1 + refA ν (y.β s)) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hq1 := hNqout (refA ν (y.β s)) ha1
    have h3 : (refA ν (y.β s)) ^ (max 1 (Nin.deg : ℝ)) * (1 + refA ν (y.β s)) ^ (1 / 4 : ℝ) ≤
        (refA ν (y.β s)) ^ (Nin.deg + 1) * (2 * refA ν (y.β s)) :=
      mul_le_mul hmaxle h14 h140 (pow_nonneg ha0.le _)
    have h4 : (refA ν (y.β s)) ^ (Nin.deg + 1) * (2 * refA ν (y.β s)) = 2 * (refA ν (y.β s)) ^ (Nin.deg + 2) := by
      ring
    have hq2 : Nqabs * (refA ν (y.β s)) ^ (max 1 (Nin.deg : ℝ)) * (1 + refA ν (y.β s)) ^ (1 / 4 : ℝ) *
        Nδ'.eval (refA ν (y.β s)) ≤ Nqout.eval (refA ν (y.β s)) * Nδ.eval (refA ν (y.β s)) := by
      calc Nqabs * (refA ν (y.β s)) ^ (max 1 (Nin.deg : ℝ)) * (1 + refA ν (y.β s)) ^ (1 / 4 : ℝ) *
            Nδ'.eval (refA ν (y.β s))
          = Nqabs * ((refA ν (y.β s)) ^ (max 1 (Nin.deg : ℝ)) * (1 + refA ν (y.β s)) ^ (1 / 4 : ℝ)) *
              Nδ'.eval (refA ν (y.β s)) := by ring
        _ ≤ Nqabs * ((refA ν (y.β s)) ^ (Nin.deg + 1) * (2 * refA ν (y.β s))) * Nδ'.eval (refA ν (y.β s)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hNq0)
              (Nδ'.eval_nonneg ha0.le)
        _ = 2 * Nqabs * (refA ν (y.β s)) ^ (Nin.deg + 2) * Nδ'.eval (refA ν (y.β s)) := by rw [h4]; ring
        _ ≤ Nqout.eval (refA ν (y.β s)) * Nδ.eval (refA ν (y.β s)) := hq1
    calc Nqabs * (refA ν (y.β s)) ^ (max 1 (Nin.deg : ℝ)) * (1 + refA ν (y.β s)) ^ (1 / 4 : ℝ) *
          √(Dyn.refP ν (y.β s)) * (Nδ'.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))
        = (Nqabs * (refA ν (y.β s)) ^ (max 1 (Nin.deg : ℝ)) * (1 + refA ν (y.β s)) ^ (1 / 4 : ℝ) *
            Nδ'.eval (refA ν (y.β s))) * (√(Dyn.refP ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) := by ring
      _ ≤ (Nqout.eval (refA ν (y.β s)) * Nδ.eval (refA ν (y.β s))) * (√(Dyn.refP ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) :=
          mul_le_mul_of_nonneg_right hq2 (mul_nonneg (Real.sqrt_nonneg _) hΔ0)
      _ = Nqout.eval (refA ν (y.β s)) * √(Dyn.refP ν (y.β s)) * (Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) := by ring

end ThermoBlowup.DynCold
