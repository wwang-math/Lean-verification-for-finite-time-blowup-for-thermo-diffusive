/-
Copyright (c) 2026. All rights reserved.

# Track EVIIA (Part 1): Reference/Chart Helpers and Unconditional Proofs of
# `fimiv7:initial` (#40), `fimiv7:rawvector` (#24), and `fimiv7:spectral` (#29)

This file establishes foundational helpers for `ThermoBlowup.Dyn.VIIA` and proves the first three
unconditional Track EVIIA targets (zero cross-track hypotheses, zero `Need.*` hypotheses):

* **#40 `fimiv7:initial`** (`fimiv7_initial_proved : fimiv7_initial_statement' ν ρ Kminus Kplus`)
* **#24 `fimiv7:rawvector`** (`fimiv7_rawvector_proved : fimiv7_rawvector_statement' PF ρ`)
* **#29 `fimiv7:spectral`** (`fimiv7_spectral_proved : fimiv7_spectral_statement' PF`)
-/
import ThermoBlowup.DynStmtR4
import ThermoBlowup.ColdDepthFacts
import ThermoBlowup.ChartIdentities
import ThermoBlowup.BootstrapTools

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.VIIA

/-! ### 1. Reference family asymptotics and chart-path helpers -/

/-- Canonical cold-facts bundle (`Kc = 7`) for the constructed reference family. -/
lemma canon_cold_facts :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ColdFacts canonK canonK' ν 7 β :=
  cold_facts canonColdFamily (le_refl 7)

/-- For large `β`, `refA ν β` is differentiable with `9/5 ≤ β * a'(β) ≤ 11/5` and `50000 ≤ a ≤ 3 log β`. -/
lemma refA_facts_eventually :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      50000 ≤ refA ν β ∧ refA ν β ≤ 3 * Real.log β ∧ Real.log β ≤ refA ν β ∧
      10 ^ 8 ≤ refP ν β ∧ β ≤ refP ν β ∧ refP ν β ≤ 2 * β * refA ν β ∧
      Real.exp (refA ν β / 2) ≤ refP ν β ∧
      0 < refMu ν β ∧
      refMu ν β * refP ν β ≤ 16 * Real.exp 7 * refA ν β ^ 3 * β ^ (1 - 1 / ν) ∧
      (∃ a' : ℝ, HasDerivAt (refA ν) a' β ∧ 9 / 5 ≤ β * a' ∧ β * a' ≤ 11 / 5) ∧
      (∃ P' : ℝ, HasDerivAt (refP ν) P' β ∧ |β * P'| ≤ 3 * refP ν β) := by
  obtain ⟨β₁, hF⟩ := canon_cold_facts
  refine ⟨max β₁ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun β hβ ν hν => ?_⟩
  have F := hF β (le_trans (le_max_left _ _) hβ) ν hν
  exact ⟨F.ha, F.halog, F.hloga, F.hPb, F.hPβ, F.hPβa, F.hexpP, F.hmu, F.hmuP, F.hda, F.hdP⟩

/-- For `a ≥ 1`, `a < exp (a / 2)` (so `refA ν β < refP ν β` for large `β`). -/
lemma lt_exp_half_of_ge {a : ℝ} (ha : 10 ≤ a) : a < Real.exp (a / 2) := by
  have h1 : 1 + a / 2 + (a / 2) ^ 2 / 2 ≤ Real.exp (a / 2) := by
    have h0 : 0 ≤ a / 2 := by linarith
    have := Real.sum_le_exp_of_nonneg h0 3
    simp [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  nlinarith

/-- Any `ChartPathCtx` on `[s₀, s₁]` automatically forces `2 ≤ ρ` (since `denom_pos` requires
`0 < calWdot (y.β s₀) < pExp ρ * B`, which fails at `ρ = 0, 1` where `pExp ρ = 0`). -/
lemma chartPathCtx_two_le_rho {ν : ℝ} {ρ : ℕ} {y : ChartTraj} {s₀ s₁ : ℝ}
    (h : ChartPathCtx ν ρ y s₀ s₁) : 2 ≤ ρ := by
  by_contra hlt
  have h0 : pExp ρ = 0 := by
    have hcases : ρ = 0 ∨ ρ = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [pExp]
  have hs₀ : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, h.s₀_lt_s₁.le⟩
  have hW : 0 < calWdot (y.β s₀) := calWdot_pos (h.β_gt_one s₀ hs₀)
  have hd := h.denom_pos s₀ hs₀
  rw [h0, zero_mul] at hd
  linarith

/-- Any `ChartCtx` automatically forces `2 ≤ ρ`. -/
lemma chartCtx_two_le_rho {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {s₀ s₁ : ℝ} (h : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) : 2 ≤ ρ :=
  chartPathCtx_two_le_rho h.toChartPathCtx

/-- Along `ChartPathCtx` + `ChartGaugeH1'`, `y.β` is monotone nondecreasing on `[s₀, s₁]`. -/
lemma chartPathCtx_monotoneOn_beta {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ} {M₀ Ng : PosPoly}
    {y : ChartTraj} {s₀ s₁ : ℝ}
    (h : ChartPathCtx ν ρ y s₀ s₁) (hH1 : ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁) :
    MonotoneOn y.β (Icc s₀ s₁) := by
  have hcont : ContinuousOn y.β (Icc s₀ s₁) := fun s hs => (h.deriv_β s hs).continuousWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ s₁) hcont ?_ ?_
  · intro s hs
    have hs_cc := interior_subset hs
    exact (h.deriv_β s hs_cc).differentiableWithinAt.mono interior_subset
  · intro s hs
    rw [interior_Icc] at hs
    have hs_cc := Ioo_subset_Icc_self hs
    have hd : HasDerivAt y.β ((y.state s).phiBeta ν ρ) s :=
      (h.deriv_β s hs_cc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    rw [hd.deriv]
    unfold ChartState.phiBeta
    have hβ0 : 0 < y.β s := lt_trans zero_lt_one (h.β_gt_one s hs_cc)
    have he0 : 0 ≤ (y.state s).speedE ν ρ := (hH1 s hs_cc).2.2.1
    exact mul_nonneg hβ0.le he0

/-- Along `ChartPathCtx` + `ChartGaugeH1'` starting above `β₁`, `y.β s ≥ y.β s₀` on `[s₀, s₁]`. -/
lemma chartPathCtx_beta_ge_init {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ} {M₀ Ng : PosPoly}
    {y : ChartTraj} {s₀ s₁ : ℝ}
    (h : ChartPathCtx ν ρ y s₀ s₁) (hH1 : ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁)
    {s : ℝ} (hs : s ∈ Icc s₀ s₁) : y.β s₀ ≤ y.β s :=
  chartPathCtx_monotoneOn_beta h hH1 ⟨le_rfl, h.s₀_lt_s₁.le⟩ hs hs.1

/-- `refA ν` is monotone nondecreasing on `[β₁, ∞)` for large `β₁`. -/
lemma monotoneOn_refA_of_deriv {ν β₁ : ℝ}
    (hd : ∀ β ≥ β₁, ∃ a' : ℝ, HasDerivAt (refA ν) a' β ∧ 0 ≤ a') :
    MonotoneOn (refA ν) (Ici β₁) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici β₁) ?_ ?_ ?_
  · intro β hβ
    obtain ⟨a', ha', _⟩ := hd β hβ
    exact ha'.continuousAt.continuousWithinAt
  · intro β hβ
    obtain ⟨a', ha', _⟩ := hd β (interior_subset hβ)
    exact ha'.differentiableAt.differentiableWithinAt
  · intro β hβ
    obtain ⟨a', ha', ha0⟩ := hd β (interior_subset hβ)
    rwa [ha'.deriv]

/-- Continuity of `s ↦ (y.state s).eps ν ρ` on `Icc s₀ s₁` along `ChartPathCtx` above the
`C¹`-regularity threshold of `refA` and `refMu`. -/
lemma chartPathCtx_continuousOn_eps {ν : ℝ} {ρ : ℕ} {y : ChartTraj} {s₀ s₁ : ℝ}
    (h : ChartPathCtx ν ρ y s₀ s₁)
    {βC : ℝ} (hC : ∀ β ≥ βC, ContinuousAt (refA ν) β ∧ ContinuousAt (refMu ν) β)
    (hβ : ∀ s ∈ Icc s₀ s₁, βC ≤ y.β s) :
    ContinuousOn (fun s => (y.state s).eps ν ρ) (Icc s₀ s₁) := by
  have hρ : 2 ≤ ρ := chartPathCtx_two_le_rho h
  have hρpos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
  have hcβ : ContinuousOn y.β (Icc s₀ s₁) := fun s hs => (h.deriv_β s hs).continuousWithinAt
  have hcK : ContinuousOn y.K (Icc s₀ s₁) := fun s hs => (h.deriv_K s hs).continuousWithinAt
  have hch : ContinuousOn y.h (Icc s₀ s₁) := h.contDiff_h.continuousOn
  have hcA : ContinuousOn (fun s => (y.state s).A) (Icc s₀ s₁) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hch)
  have hca : ContinuousOn (fun s => refA ν (y.β s)) (Icc s₀ s₁) := fun s hs =>
    (hC (y.β s) (hβ s hs)).1.comp_continuousWithinAt (hcβ s hs)
  have hcμ : ContinuousOn (fun s => refMu ν (y.β s)) (Icc s₀ s₁) := fun s hs =>
    (hC (y.β s) (hβ s hs)).2.comp_continuousWithinAt (hcβ s hs)
  have hcB : ContinuousOn (fun s => (y.state s).B ρ) (Icc s₀ s₁) := by
    intro s hs
    have hqpos : 0 < y.β s / ((ρ : ℝ) * y.K s) :=
      div_pos (lt_trans zero_lt_one (h.β_gt_one s hs)) (mul_pos hρpos (h.K_pos s hs))
    have hc_div : ContinuousWithinAt (fun t => y.β t / ((ρ : ℝ) * y.K t)) (Icc s₀ s₁) s :=
      (hcβ s hs).div (continuousWithinAt_const.mul (hcK s hs)) (mul_pos hρpos (h.K_pos s hs)).ne'
    exact hc_div.rpow continuousWithinAt_const (Or.inl hqpos.ne')
  have hcWdot : ContinuousOn (fun s => calWdot (y.β s)) (Icc s₀ s₁) := by
    intro s hs
    have hβ1 := h.β_gt_one s hs
    have hlogpos : 0 < Real.log (y.β s) := Real.log_pos hβ1
    have hc_log : ContinuousWithinAt (fun t => Real.log (y.β t)) (Icc s₀ s₁) s :=
      (Real.continuousAt_log (by linarith)).comp_continuousWithinAt (hcβ s hs)
    exact continuousWithinAt_const.add (continuousWithinAt_const.div hc_log hlogpos.ne')
  have hce : ContinuousOn (fun s => (y.state s).speedE ν ρ) (Icc s₀ s₁) := by
    have hnum : ContinuousOn (fun s => 2 * refA ν (y.β s) - pExp ρ * (y.state s).B ρ * refMu ν (y.β s))
        (Icc s₀ s₁) :=
      (continuousOn_const.mul hca).sub ((continuousOn_const.mul hcB).mul hcμ)
    have hden : ContinuousOn (fun s => pExp ρ * (y.state s).B ρ - calWdot (y.β s)) (Icc s₀ s₁) :=
      (continuousOn_const.mul hcB).sub hcWdot
    exact (hcA.mul hnum).div hden fun s hs => sub_ne_zero.mpr (h.denom_pos s hs).ne'
  exact hce.add (hcA.mul hcμ)

/-- `factorJ` satisfies `HasDerivWithinAt` with derivative `ε(s) * factorJ(s)` on `Icc s₀ s₁`
whenever `ε` is continuous on `Icc s₀ s₁`. -/
lemma chartPathCtx_hasDerivWithinAt_factorJ {ν : ℝ} {ρ : ℕ} {y : ChartTraj} {s₀ s₁ : ℝ}
    (hs : s₀ < s₁) (hceps : ContinuousOn (fun s => (y.state s).eps ν ρ) (Icc s₀ s₁))
    {s : ℝ} (hs_mem : s ∈ Icc s₀ s₁) :
    HasDerivWithinAt (fun t => y.factorJ ν ρ s₀ t)
      ((y.state s).eps ν ρ * y.factorJ ν ρ s₀ s) (Icc s₀ s₁) s := by
  have hint : IntervalIntegrable (fun r => (y.state r).eps ν ρ) volume s₀ s :=
    (hceps.mono (Icc_subset_Icc le_rfl hs_mem.2)).intervalIntegrable_of_Icc hs_mem.1
  have hsm : StronglyMeasurableAtFilter (fun r => (y.state r).eps ν ρ) (𝓝[Icc s₀ s₁] s) volume :=
    hceps.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s
  have hcw : ContinuousWithinAt (fun r => (y.state r).eps ν ρ) (Icc s₀ s₁) s := hceps s hs_mem
  have hd_int : HasDerivWithinAt (fun t => ∫ r in s₀..t, (y.state r).eps ν ρ)
      ((y.state s).eps ν ρ) (Icc s₀ s₁) s := by
    by_cases h1 : s = s₀
    · subst h1
      have hnhds : 𝓝[Icc s s₁] s = 𝓝[Ici s] s := nhdsWithin_Icc_eq_nhdsGE hs
      have hsm' : StronglyMeasurableAtFilter (fun r => (y.state r).eps ν ρ) (𝓝[Ici s] s) volume := by
        rwa [← hnhds]
      have hcw' : ContinuousWithinAt (fun r => (y.state r).eps ν ρ) (Ici s) s := by
        unfold ContinuousWithinAt; rwa [← hnhds]
      have hsm'' : StronglyMeasurableAtFilter (fun r => (y.state r).eps ν ρ) (𝓝[>] s) volume :=
        let ⟨u, hu, hm⟩ := hsm'
        ⟨u, nhdsWithin_mono s Ioi_subset_Ici_self hu, hm⟩
      have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Ici s) (t := Ioi s)
        hint hsm'' (hcw'.mono Ioi_subset_Ici_self)
      exact hd.mono Icc_subset_Ici_self
    · by_cases h2 : s = s₁
      · subst h2
        have hnhds : 𝓝[Icc s₀ s] s = 𝓝[Iic s] s := nhdsWithin_Icc_eq_nhdsLE hs
        have hsm' : StronglyMeasurableAtFilter (fun r => (y.state r).eps ν ρ) (𝓝[Iic s] s) volume := by
          rwa [← hnhds]
        have hcw' : ContinuousWithinAt (fun r => (y.state r).eps ν ρ) (Iic s) s := by
          unfold ContinuousWithinAt; rwa [← hnhds]
        have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Iic s) (t := Iic s)
          hint hsm' hcw'
        exact hd.mono Icc_subset_Iic_self
      · have hs_oo : s ∈ Ioo s₀ s₁ := ⟨lt_of_le_of_ne hs_mem.1 (Ne.symm h1), lt_of_le_of_ne hs_mem.2 h2⟩
        have hnhds : 𝓝[Icc s₀ s₁] s = 𝓝 s := nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hs_oo.1 hs_oo.2)
        have hsm' : StronglyMeasurableAtFilter (fun r => (y.state r).eps ν ρ) (𝓝 s) volume := by
          rwa [← hnhds]
        have hca : ContinuousAt (fun r => (y.state r).eps ν ρ) s := by
          unfold ContinuousAt; unfold ContinuousWithinAt at hcw; rwa [← hnhds]
        exact (intervalIntegral.integral_hasDerivAt_right hint hsm' hca).hasDerivWithinAt
  have hexp := hd_int.exp
  refine hexp.congr_deriv ?_
  unfold ChartTraj.factorJ
  ring

/-- Helper: `c₁ * (1 + 3 log β)^k * β^(-r) → 0` as `β → ∞` for any `r > 0` (`PosPoly` version). -/
lemma posPoly_refA_mul_rpow_neg_tendsto_zero (p : PosPoly) {ν r : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    (hr : 0 < r) :
    Tendsto (fun β => p.eval (refA ν β) * β ^ (-r)) atTop (𝓝 0) := by
  have htop := PosPoly.tendsto_eval_three_log_mul_rpow_neg p hr
  obtain ⟨β₁, hβ₁, hF⟩ := refA_facts_eventually
  refine squeeze_zero' ?_ ?_ htop
  · filter_upwards [eventually_ge_atTop β₁] with β hβ
    have F := hF β hβ ν hν
    have hβ0 : 0 < β := lt_trans zero_lt_one (lt_of_lt_of_le hβ₁ hβ)
    exact mul_nonneg (p.eval_nonneg (by linarith [F.1])) (Real.rpow_nonneg hβ0.le _)
  · filter_upwards [eventually_ge_atTop β₁] with β hβ
    have F := hF β hβ ν hν
    have hβ0 : 0 < β := lt_trans zero_lt_one (lt_of_lt_of_le hβ₁ hβ)
    exact mul_le_mul_of_nonneg_right (p.eval_mono (by linarith [F.1]) F.2.1)
      (Real.rpow_nonneg hβ0.le _)

/-! ### 2. #40 Lemma `fimiv7:initial` (`fimiv7_initial_statement'`) -/

/-- **#40 Lemma `fimiv7:initial` (Comparison of the initial and moving scales, paper line 26920).**
Unconditional proof of `fimiv7_initial_statement'` from `ColdDepthFacts.cold_facts` and
`FixedCutVelocity.fixedCut_C1` (zero cross-track hypotheses, zero `Need.*`). -/
theorem fimiv7_initial_proved (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) :
    fimiv7_initial_statement' ν ρ Kminus Kplus := by
  intro hν1 hν2 hρ hpL _hKm _hKmp M₀ Ng b hb
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ1 : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 1 < ρ)
  have hp_gt1 : 1 < pExp ρ := one_lt_pExp hρ1
  have hp_pos : 0 < pExp ρ := lt_trans zero_lt_one hp_gt1
  have hp_sub : 0 < pExp ρ - 1 := sub_pos.mpr hp_gt1
  have hL_gt1 : 1 < 1 / ν := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hL_pos : 0 < 1 / ν := lt_trans zero_lt_one hL_gt1
  obtain ⟨βF, hβF1, hF⟩ := refA_facts_eventually
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  -- Asymptotic decay of `Ng(a) β^{-p}`, `Ng(a) M₀(a) β^{1-p}`, and `refMu ν β`
  have h_e : Tendsto (fun β => Ng.eval (refA ν β) * β ^ (-pExp ρ)) atTop (𝓝 0) :=
    posPoly_refA_mul_rpow_neg_tendsto_zero Ng hν hp_pos
  have h_b : Tendsto (fun β => (Ng.mul M₀).eval (refA ν β) * β ^ (-(pExp ρ - 1))) atTop (𝓝 0) :=
    posPoly_refA_mul_rpow_neg_tendsto_zero (Ng.mul M₀) hν hp_sub
  have h_mu_top : Tendsto (fun β => (PosPoly.oneAddPow (16 * Real.exp 7) (by positivity) 3).eval
      (refA ν β) * β ^ (-(1 / ν))) atTop (𝓝 0) :=
    posPoly_refA_mul_rpow_neg_tendsto_zero _ hν hL_pos
  obtain ⟨βe, hβe⟩ := eventually_atTop.mp ((tendsto_order.1 h_e).2 (b / (2 * pExp ρ)) (by positivity))
  obtain ⟨βb, hβb⟩ := eventually_atTop.mp ((tendsto_order.1 h_b).2 (1 / 2) (by norm_num))
  obtain ⟨βm, hβm⟩ := eventually_atTop.mp ((tendsto_order.1 h_mu_top).2 (b / 4) (by positivity))
  set βstar : ℝ := max (max βF (max βC 2)) (max βe (max βb βm))
  have hβstar_gt1 : 1 < βstar :=
    lt_of_lt_of_le one_lt_two (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  refine ⟨βstar, hβstar_gt1, fun y s₀ S hctx hβ₀ hH1 => ?_⟩
  have hβ_ge : ∀ s ∈ Icc s₀ S, βstar ≤ y.β s := fun s hs =>
    le_trans hβ₀ (chartPathCtx_beta_ge_init hctx hH1 hs)
  have hβ_ge_F : ∀ s ∈ Icc s₀ S, βF ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hβ_ge s hs)
  have hβ_ge_C : ∀ s ∈ Icc s₀ S, βC ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (hβ_ge s hs)
  have hβ_ge_e : ∀ s ∈ Icc s₀ S, βe ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hβ_ge s hs)
  have hβ_ge_b : ∀ s ∈ Icc s₀ S, βb ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (hβ_ge s hs)
  have hβ_ge_m : ∀ s ∈ Icc s₀ S, βm ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (hβ_ge s hs)
  have hC_cont : ∀ β ≥ βC, ContinuousAt (refA ν) β ∧ ContinuousAt (refMu ν) β := fun β hβ => by
    obtain ⟨_, _, _, _, da, _, _, _, _, dμ, _, _, _⟩ := hC β hβ ν hν
    exact ⟨da.continuousAt, dμ.continuousAt⟩
  have hceps : ContinuousOn (fun s => (y.state s).eps ν ρ) (Icc s₀ S) :=
    chartPathCtx_continuousOn_eps hctx hC_cont hβ_ge_C
  -- Define `J`, `Δ`, and `g(s) = log (J s) - log (Δ s) - κ (s - s₀)` with `κ = b * refA ν (y.β s₀)`
  let J : ℝ → ℝ := fun s => y.factorJ ν ρ s₀ s
  let Δ : ℝ → ℝ := fun s => deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)
  let κ : ℝ := b * refA ν (y.β s₀)
  let g : ℝ → ℝ := fun s => Real.log (J s) - Real.log (Δ s) - κ * (s - s₀)
  have hJ_pos : ∀ s ∈ Icc s₀ S, 0 < J s := fun s _ => Real.exp_pos _
  have hΔ_pos : ∀ s ∈ Icc s₀ S, 0 < Δ s := fun s hs => by
    have F := hF (y.β s) (hβ_ge_F s hs) ν hν
    have hβ0 : 0 < y.β s := lt_trans zero_lt_one (hctx.β_gt_one s hs)
    exact mul_pos (M₀.eval_pos (by linarith [F.1])) (Real.rpow_pos_of_pos hβ0 _)
  have hΔ_deriv : ∀ s ∈ Icc s₀ S,
      ∃ a' : ℝ, 9 / 5 ≤ y.β s * a' ∧
        HasDerivWithinAt Δ
          ((M₀.derivEval (refA ν (y.β s)) * (a' * (y.β s * (y.state s).speedE ν ρ)) *
              (y.β s) ^ (1 - pExp ρ) +
            M₀.eval (refA ν (y.β s)) *
              ((1 - pExp ρ) * (y.β s) ^ (1 - pExp ρ - 1) * (y.β s * (y.state s).speedE ν ρ))))
          (Icc s₀ S) s := by
    intro s hs
    have F := hF (y.β s) (hβ_ge_F s hs) ν hν
    obtain ⟨a', ha', ha1, _⟩ := F.2.2.2.2.2.2.2.2.2.1
    have hβ0 : 0 < y.β s := lt_trans zero_lt_one (hctx.β_gt_one s hs)
    have hdβ : HasDerivWithinAt y.β (y.β s * (y.state s).speedE ν ρ) (Icc s₀ S) s :=
      hctx.deriv_β s hs
    have hda : HasDerivWithinAt (fun t => refA ν (y.β t))
        (a' * (y.β s * (y.state s).speedE ν ρ)) (Icc s₀ S) s :=
      ha'.comp_hasDerivWithinAt s hdβ
    have hdM : HasDerivWithinAt (fun t => M₀.eval (refA ν (y.β t)))
        (M₀.derivEval (refA ν (y.β s)) * (a' * (y.β s * (y.state s).speedE ν ρ))) (Icc s₀ S) s := by
      have h1 := (M₀.hasDerivAt_eval (refA ν (y.β s))).comp_hasDerivWithinAt s hda
      exact h1
    have hdp : HasDerivWithinAt (fun t => (y.β t) ^ (1 - pExp ρ))
        ((1 - pExp ρ) * (y.β s) ^ (1 - pExp ρ - 1) * (y.β s * (y.state s).speedE ν ρ))
        (Icc s₀ S) s :=
      (hdβ.rpow_const (Or.inl hβ0.ne')).congr_deriv (by ring)
    refine ⟨a', ha1, ?_⟩
    exact hdM.mul hdp
  have hg_deriv : ∀ s ∈ Icc s₀ S,
      ∃ g' : ℝ, g' ≤ 0 ∧ HasDerivWithinAt g g' (Icc s₀ S) s := by
    intro s hs
    have F := hF (y.β s) (hβ_ge_F s hs) ν hν
    have hH1s := hH1 s hs
    have hβ0 : 0 < y.β s := lt_trans zero_lt_one (hctx.β_gt_one s hs)
    have ha0 : 0 < refA ν (y.β s) := by linarith [F.1]
    have ha_ge1 : 1 ≤ refA ν (y.β s₀) := by
      have F₀ := hF (y.β s₀) (hβ_ge_F s₀ ⟨le_rfl, hctx.s₀_lt_s₁.le⟩) ν hν
      linarith [F₀.1]
    have hdJ := chartPathCtx_hasDerivWithinAt_factorJ hctx.s₀_lt_s₁ hceps hs
    obtain ⟨a', ha1, hdΔ⟩ := hΔ_deriv s hs
    have hlogJ : HasDerivWithinAt (fun t => Real.log (J t)) ((y.state s).eps ν ρ) (Icc s₀ S) s := by
      have h1 := hdJ.log (hJ_pos s hs).ne'
      refine h1.congr_deriv ?_
      have hJne : J s ≠ 0 := (hJ_pos s hs).ne'
      field_simp [J]
    have hlogΔ : HasDerivWithinAt (fun t => Real.log (Δ t))
        ((M₀.derivEval (refA ν (y.β s)) / M₀.eval (refA ν (y.β s))) *
            (y.β s * a') * (y.state s).speedE ν ρ +
          (1 - pExp ρ) * (y.state s).speedE ν ρ) (Icc s₀ S) s := by
      have h1 := hdΔ.log (hΔ_pos s hs).ne'
      refine h1.congr_deriv ?_
      have hMne : M₀.eval (refA ν (y.β s)) ≠ 0 := (M₀.eval_pos ha0.le).ne'
      have hrp : (y.β s) ^ (1 - pExp ρ - 1) * y.β s = (y.β s) ^ (1 - pExp ρ) := by
        rw [Real.rpow_sub_one hβ0.ne']; field_simp
      have hrp_ne : (y.β s) ^ (1 - pExp ρ) ≠ 0 := (Real.rpow_pos_of_pos hβ0 _).ne'
      show (M₀.derivEval (refA ν (y.β s)) * (a' * (y.β s * (y.state s).speedE ν ρ)) *
              (y.β s) ^ (1 - pExp ρ) +
            M₀.eval (refA ν (y.β s)) *
              ((1 - pExp ρ) * (y.β s) ^ (1 - pExp ρ - 1) * (y.β s * (y.state s).speedE ν ρ))) /
          (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) = _
      have hterm : (1 - pExp ρ) * (y.β s) ^ (1 - pExp ρ - 1) * (y.β s * (y.state s).speedE ν ρ) =
          (1 - pExp ρ) * (y.β s) ^ (1 - pExp ρ) * (y.state s).speedE ν ρ := by
        linear_combination (1 - pExp ρ) * (y.state s).speedE ν ρ * hrp
      rw [hterm]
      field_simp [hMne, hrp_ne]
    have hdk : HasDerivWithinAt (fun t => κ * (t - s₀)) κ (Icc s₀ S) s := by
      simpa using ((hasDerivWithinAt_id s (Icc s₀ S)).sub_const s₀).const_mul κ
    have hdg := (hlogJ.sub hlogΔ).sub hdk
    refine ⟨_, ?_, hdg⟩
    -- Bound `(y.state s).eps ν ρ - ((M₀'/M₀)(β a') e + (1 - p) e) - κ ≤ 0`
    have he0 : 0 ≤ (y.state s).speedE ν ρ := hH1s.2.2.1
    have hM'nn : 0 ≤ (M₀.derivEval (refA ν (y.β s)) / M₀.eval (refA ν (y.β s))) *
        (y.β s * a') * (y.state s).speedE ν ρ :=
      mul_nonneg (mul_nonneg (div_nonneg (M₀.derivEval_nonneg ha0.le) (M₀.eval_pos ha0.le).le)
        (by linarith)) he0
    -- Bound `A = 1 + 2 b ≤ 2`
    have hb_le : |(y.state s).b| ≤ 1 / 2 := by
      have h1 : |(y.state s).b| ≤ Ng.eval (refA ν (y.β s)) *
          deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) := by
        have hsum : |(y.state s).b| + |y.h s| + |ChartTraj.cVelOn ν y (Icc s₀ S) s| ≤
            Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) := hH1s.2.2.2.2
        linarith [abs_nonneg (y.h s), abs_nonneg (ChartTraj.cVelOn ν y (Icc s₀ S) s)]
      have h2 : Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) =
          (Ng.mul M₀).eval (refA ν (y.β s)) * (y.β s) ^ (-(pExp ρ - 1)) := by
        unfold deltaScale
        rw [PosPoly.eval_mul, show -(pExp ρ - 1) = 1 - pExp ρ by ring]
        ring
      have h3 := hβb (y.β s) (hβ_ge_b s hs)
      linarith
    have hA_le : (y.state s).A ≤ 2 := by
      rw [ChartCtx.A_eq_one_add_two_b]
      linarith [(abs_le.mp hb_le).2]
    -- Bound `p * e ≤ b / 2`
    have hpe : pExp ρ * (y.state s).speedE ν ρ ≤ b / 2 := by
      have h1 := hH1s.2.2.2.1
      have h2 := hβe (y.β s) (hβ_ge_e s hs)
      have h3 : (y.state s).speedE ν ρ ≤ b / (2 * pExp ρ) := le_trans h1 h2.le
      have h4 := mul_le_mul_of_nonneg_left h3 hp_pos.le
      calc pExp ρ * (y.state s).speedE ν ρ ≤ pExp ρ * (b / (2 * pExp ρ)) := h4
        _ = b / 2 := by field_simp
    -- Bound `A * μ ≤ b / 2`
    have hAμ : (y.state s).A * refMu ν (y.β s) ≤ b / 2 := by
      have hμ_le : refMu ν (y.β s) ≤
          (PosPoly.oneAddPow (16 * Real.exp 7) (by positivity) 3).eval (refA ν (y.β s)) *
            (y.β s) ^ (-(1 / ν)) := by
        have hPβ := F.2.2.2.2.1
        have hmuP := F.2.2.2.2.2.2.2.2.1
        have hβpos : 0 < y.β s := hβ0
        have hmuβ : refMu ν (y.β s) * y.β s ≤
            16 * Real.exp 7 * refA ν (y.β s) ^ 3 * (y.β s) ^ (1 - 1 / ν) :=
          le_trans (mul_le_mul_of_nonneg_left hPβ F.2.2.2.2.2.2.2.1.le) hmuP
        have hrp_div : (y.β s) ^ (1 - 1 / ν) / y.β s = (y.β s) ^ (-(1 / ν)) := by
          rw [show (1 - 1 / ν : ℝ) = -(1 / ν) + 1 by ring,
            Real.rpow_add hβpos, Real.rpow_one, mul_div_cancel_right₀ _ hβpos.ne']
        have hdiv := (le_div_iff₀ hβpos).mpr hmuβ
        rw [mul_div_assoc, hrp_div] at hdiv
        refine hdiv.trans ?_
        rw [PosPoly.eval_oneAddPow]
        have ha_cube : refA ν (y.β s) ^ 3 ≤ (1 + refA ν (y.β s)) ^ 3 :=
          pow_le_pow_left₀ ha0.le (by linarith) 3
        have hC0 : 0 ≤ 16 * Real.exp 7 := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_cube hC0)
          (Real.rpow_nonneg hβpos.le _)
      have hμ_lt := hβm (y.β s) (hβ_ge_m s hs)
      have hμ_b4 : refMu ν (y.β s) ≤ b / 4 := le_trans hμ_le hμ_lt.le
      nlinarith [F.2.2.2.2.2.2.2.1]
    have hκ_ge : b ≤ κ := by
      dsimp only [κ]
      nlinarith
    have heps_eq : (y.state s).eps ν ρ = (y.state s).speedE ν ρ + (y.state s).A * refMu ν (y.β s) := rfl
    rw [heps_eq]
    linarith
  -- `g` is antitone on `Icc s₀ S`
  have hanti : AntitoneOn g (Icc s₀ S) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s₀ S)
      (fun s hs => let ⟨_, _, hd⟩ := hg_deriv s hs; hd.continuousWithinAt)
      (fun s hs => let ⟨_, _, hd⟩ := hg_deriv s (interior_subset hs)
        hd.differentiableWithinAt.mono interior_subset) ?_
    intro s hs
    rw [interior_Icc] at hs
    obtain ⟨g', hg'0, hd⟩ := hg_deriv s (Ioo_subset_Icc_self hs)
    rwa [(hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv]
  -- Conclude the scale inequality for every `s ∈ Icc s₀ S`
  intro s hs
  have hs₀ : s₀ ∈ Icc s₀ S := ⟨le_rfl, hctx.s₀_lt_s₁.le⟩
  have hgs : g s ≤ g s₀ := hanti hs₀ hs hs.1
  have hJ0 : J s₀ = 1 := by simp [J, ChartTraj.factorJ]
  have hgs₀ : g s₀ = -Real.log (Δ s₀) := by simp [g, hJ0]
  rw [hgs₀] at hgs
  have hlog_le : Real.log (Δ s₀) + Real.log (J s) + (-(κ * (s - s₀))) ≤ Real.log (Δ s) := by
    dsimp only [g] at hgs; linarith
  have hexp_le := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_add, Real.exp_add, Real.exp_log (hΔ_pos s₀ hs₀), Real.exp_log (hJ_pos s hs),
    Real.exp_log (hΔ_pos s hs)] at hexp_le
  -- Monotonicity of `refA ν` gives `refA ν (y.β s₀) ≤ refA ν (y.β s)`
  have ha_mono : refA ν (y.β s₀) ≤ refA ν (y.β s) := by
    have hmonA : MonotoneOn (refA ν) (Ici βF) := monotoneOn_refA_of_deriv fun β hβ => by
      have F := hF β hβ ν hν
      obtain ⟨a', ha', ha1, _⟩ := F.2.2.2.2.2.2.2.2.2.1
      have hβ0 : 0 < β := lt_trans zero_lt_one (lt_of_lt_of_le hβF1 hβ)
      exact ⟨a', ha', by nlinarith⟩
    exact hmonA (hβ_ge_F s₀ hs₀) (hβ_ge_F s hs) (chartPathCtx_beta_ge_init hctx hH1 hs)
  have hexp_mon : Real.exp (-(b * refA ν (y.β s) * (s - s₀))) ≤ Real.exp (-(κ * (s - s₀))) := by
    apply Real.exp_le_exp.mpr
    dsimp only [κ]
    have hs0 : 0 ≤ s - s₀ := sub_nonneg.mpr hs.1
    have hmul : b * refA ν (y.β s₀) * (s - s₀) ≤ b * refA ν (y.β s) * (s - s₀) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_mono hb.le) hs0
    linarith
  have hΔJ_nn : 0 ≤ Δ s₀ * J s := mul_nonneg (hΔ_pos s₀ hs₀).le (hJ_pos s hs).le
  exact le_trans (mul_le_mul_of_nonneg_left hexp_mon hΔJ_nn) hexp_le

/-! ### 3. #24 Lemma `fimiv7:rawvector` (`fimiv7_rawvector_statement'`) -/

/-- **#24 Lemma `fimiv7:rawvector` (Exact raw vector equation, paper line 25547).**
Unconditional proof of `fimiv7_rawvector_statement'` from `DynStmtR1.coldtraj_raw_of_chartCtx`
and `ChartIdentities.rawvector_modal` (zero cross-track hypotheses, zero `Need.*`). -/
theorem fimiv7_rawvector_proved {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) :
    fimiv7_rawvector_statement' PF ρ := by
  intro hρ
  obtain ⟨β₁, _hβ₁, hraw⟩ := coldtraj_raw_of_chartCtx
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  refine ⟨max βmin β₁, le_max_left _ _, fun F₀ T₀ F T τmax y s₀ S hctx hβ_ge s hs => ?_⟩
  have hβ₁_le : β₁ ≤ y.β s := le_trans (le_max_right _ _) (hβ_ge s (Ioo_subset_Icc_self hs))
  have heps : (y.state s).eps ν ρ =
      (y.state s).speedE ν ρ + (1 + 2 * (y.state s).b) * (y.state s).mu ν := by
    unfold ChartState.eps ChartState.A ChartState.b
    ring
  refine ⟨fun x => ?_, ⟨by linarith, by linarith⟩, ?_⟩
  · -- Pointwise raw vector PDE `(fimiv7:rawvec)` from `coldtraj_raw_of_chartCtx`
    obtain ⟨_, ⟨_, _, hu_s⟩, ⟨_, _, hv_s⟩, _⟩ := hraw hν hρ hctx s hs hβ₁_le x
    constructor
    · refine hu_s.congr_deriv ?_
      have hadd := nonlinExpOnlyU_add_lawRemLhU ν ρ (y.state s)
        (fun z => ChartState.rawZu ν ρ F (y.state s) z)
        (fun z => ChartState.rawZv ν ρ T (y.state s) z) x
      change _ = _ + (nonlinExpOnlyU ν (y.state s).β
        (fun z => ChartState.rawZu ν ρ F (y.state s) z)
        (fun z => ChartState.rawZv ν ρ T (y.state s) z) x +
        lawRemLhU ν ρ (y.state s)
        (fun z => ChartState.rawZu ν ρ F (y.state s) z)
        (fun z => ChartState.rawZv ν ρ T (y.state s) z) x)
      rw [hadd]
      unfold linOpPtU dilOp refF0U rawReactRem ChartTraj.aEffWithin ChartTraj.aEffOn
        ChartTraj.cVelWithin ChartState.mu
      simp only [ChartTraj.state]
      ring
    · refine hv_s.congr_deriv ?_
      have hadd := nonlinExpOnlyV_add_lawRemLhV ν ρ (y.state s)
        (fun z => ChartState.rawZu ν ρ F (y.state s) z)
        (fun z => ChartState.rawZv ν ρ T (y.state s) z) x
      change _ = _ + (nonlinExpOnlyV ν (y.state s).β
        (fun z => ChartState.rawZu ν ρ F (y.state s) z)
        (fun z => ChartState.rawZv ν ρ T (y.state s) z) x +
        lawRemLhV ν ρ (y.state s)
        (fun z => ChartState.rawZu ν ρ F (y.state s) z)
        (fun z => ChartState.rawZv ν ρ T (y.state s) z) x)
      rw [hadd]
      unfold linOpPtV dilOp rawReactRem ChartTraj.aEffWithin ChartTraj.aEffOn
        ChartTraj.cVelWithin
      simp only [ChartTraj.state]
      ring
  · -- Modal pairing `(fimiv7:modal)` for any differentiable family of eigenrows `ψ`
    intro M _ _ ψ ψdot Z L D Gc Nvec lam hψ hLeig hZ
    have hclm := hψ.clm_apply hZ
    refine hclm.congr_deriv ?_
    have hmodal := rawvector_modal (c := y.cVelWithin ν s₀ S s) (ψ s).toLinearMap L.toLinearMap
      D.toLinearMap hLeig heps (Z s).1 (Z s).2 Gc Nvec
    simp only [ContinuousLinearMap.coe_coe, smul_apply, smul_eq_mul] at hmodal ⊢
    rw [hmodal]
    ring

/-! ### 4. #29 Lemma `fimiv7:spectral` (`fimiv7_spectral_statement'`) -/

/-- The realized coupled operator `D.linOp` of a `ProfileCoupledData` is sectorial on `nonEig D.linOp`. -/
lemma coupled_isSectorial {ν β a : ℝ} (D : ProfileCoupledData ν β a) :
    Sectorial.IsSectorial D.linOp (nonEig D.linOp) D.res
      (SemigroupReal.coupledShift a D.prof.Vm D.prof.Bm
        (D.prof.Cm (ν := ν) (by linarith [D.hν1]))
        (D.prof.Rm (ν := ν) (by linarith [D.hν1])))
      (3 * Real.pi / 4) 36 :=
  SemigroupReal.coupledLin_isSectorial_of_resolvent D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm
    (D.prof.Cm (ν := ν) (by linarith [D.hν1]))
    (D.prof.Rm (ν := ν) (by linarith [D.hν1])) D.hres_open D.hres

/-- Every mode eigenvector `S.phi i` is nonzero in `H2Space a`. -/
lemma fiveMode_phi_ne_zero {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) : (S.phi i : H2Space a) ≠ 0 := by
  intro h0
  have h1 := S.hbiorth i i
  simp [h0] at h1

/-- Every biorthogonal row `S.psi i` is an exact left eigenrow of `D.linOp` on its domain. -/
lemma fiveMode_psi_linOp {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx)
    (u : (ouDomain D.ha).prod (ouDomain D.ha)) :
    S.psi i (D.linOp u) = (S.eig i : ℂ) * S.psi i (u : H2Space a) := by
  have hRc : ContinuousOn D.res (Metric.sphere (S.eig i : ℂ) (S.rad i)) :=
    (D.hres_diff.continuousOn).mono (S.hcirc i)
  obtain ⟨hPD, hPT⟩ := rieszP_T_comm D.hres (S.hrad_pos i).le (S.hcirc i) hRc u
  have hP_u : rieszP D.res (S.eig i : ℂ) (S.rad i) (u : H2Space a) =
      S.psi i (u : H2Space a) • (S.phi i : H2Space a) := S.hpsi_riesz i u
  have hP_Tu : rieszP D.res (S.eig i : ℂ) (S.rad i) (D.linOp u) =
      S.psi i (D.linOp u) • (S.phi i : H2Space a) := S.hpsi_riesz i (D.linOp u)
  have hsub : (⟨rieszP D.res (S.eig i : ℂ) (S.rad i) (u : H2Space a), hPD⟩ :
      (ouDomain D.ha).prod (ouDomain D.ha)) = S.psi i (u : H2Space a) • S.phi i := by
    ext1; exact hP_u
  rw [hsub, map_smul, S.hphi_eig i, smul_smul, hP_Tu] at hPT
  have hne : (S.phi i : H2Space a) ≠ 0 := fiveMode_phi_ne_zero S i
  have hsc : S.psi i (u : H2Space a) * (S.eig i : ℂ) = S.psi i (D.linOp u) :=
    smul_left_injective ℂ hne hPT
  rw [← hsc, mul_comm]

/-- Central Riesz projection `S.projCentral` applied to any vector `U` expands as
`ψ_s(U) • φ_s + ψ_amp(U) • φ_amp`. -/
lemma fiveMode_projCentral_apply {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (U : H2Space a) :
    S.projCentral U =
      S.psi .weak U • (S.phi .weak : H2Space a) +
      S.psi .amp U • (S.phi .amp : H2Space a) := by
  unfold FiveModeData.projCentral
  rw [S.hcentral_split, add_apply, S.hpsi_riesz .weak U, S.hpsi_riesz .amp U]

/-- `S.projCentral` fixes the two central eigenvectors `φ_s, φ_amp` and annihilates the three
unstable eigenvectors `φ_1, φ_2, φ_f`. -/
lemma fiveMode_projCentral_phi_central {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {i : ModeIdx} (hi : i ∈ centralModes) :
    S.projCentral (S.phi i : H2Space a) = (S.phi i : H2Space a) := by
  rw [fiveMode_projCentral_apply]
  fin_cases hi <;> simp [S.hbiorth]

lemma fiveMode_projCentral_phi_unstable {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {j : ModeIdx} (hj : j ∈ unstableModes) :
    S.projCentral (S.phi j : H2Space a) = 0 := by
  rw [fiveMode_projCentral_apply]
  fin_cases hj <;> simp [S.hbiorth]

/-- Artificial operator `S.artOp` applied to a central eigenvector gives `-a • φ_i`. -/
lemma fiveMode_artOp_phi_central {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {i : ModeIdx} (hi : i ∈ centralModes) :
    S.artOp (S.phi i) = (-(a : ℂ)) • (S.phi i : H2Space a) := by
  obtain ⟨hQ, hEq⟩ := SemigroupReal.artificialLin_apply (coupled_isSectorial D)
    S.hcentralRad_pos S.hcentralCirc (a : ℂ) (S.phi i)
  have hPc : rieszP D.res 0 S.centralRad (S.phi i : H2Space a) = (S.phi i : H2Space a) :=
    fiveMode_projCentral_phi_central S hi
  have hQ0 : (⟨(1 - rieszP D.res 0 S.centralRad) (S.phi i : H2Space a), hQ⟩ :
      (ouDomain D.ha).prod (ouDomain D.ha)) = 0 := by
    ext1; simp [hPc]
  show S.artOp (S.phi i) = _
  rw [show S.artOp = SemigroupReal.artificialLin D.linOp D.res 0 S.centralRad (a : ℂ) from rfl,
    hEq, hQ0, map_zero, zero_sub, hPc, neg_smul]

/-- Artificial operator `S.artOp` applied to an unstable eigenvector gives `λ_j • φ_j`. -/
lemma fiveMode_artOp_phi_unstable {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {j : ModeIdx} (hj : j ∈ unstableModes) :
    S.artOp (S.phi j) = (S.eig j : ℂ) • (S.phi j : H2Space a) := by
  obtain ⟨hQ, hEq⟩ := SemigroupReal.artificialLin_apply (coupled_isSectorial D)
    S.hcentralRad_pos S.hcentralCirc (a : ℂ) (S.phi j)
  have hPc : rieszP D.res 0 S.centralRad (S.phi j : H2Space a) = 0 :=
    fiveMode_projCentral_phi_unstable S hj
  have hQeq : (⟨(1 - rieszP D.res 0 S.centralRad) (S.phi j : H2Space a), hQ⟩ :
      (ouDomain D.ha).prod (ouDomain D.ha)) = S.phi j := by
    ext1; simp [hPc]
  rw [show S.artOp = SemigroupReal.artificialLin D.linOp D.res 0 S.centralRad (a : ℂ) from rfl,
    hEq, hQeq, S.hphi_eig j, hPc, smul_zero, sub_zero]

/-- For every unstable mode `j`, `S.psi j (S.artOp u) = λ_j * S.psi j u` on the domain. -/
lemma fiveMode_psi_artOp_unstable {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {j : ModeIdx} (hj : j ∈ unstableModes)
    (u : (ouDomain D.ha).prod (ouDomain D.ha)) :
    S.psi j (S.artOp u) = (S.eig j : ℂ) * S.psi j (u : H2Space a) := by
  obtain ⟨hQ, hEq⟩ := SemigroupReal.artificialLin_apply (coupled_isSectorial D)
    S.hcentralRad_pos S.hcentralCirc (a : ℂ) u
  have hpsi_Pc : ∀ U : H2Space a, S.psi j (S.projCentral U) = 0 := fun U => by
    rw [fiveMode_projCentral_apply, map_add, map_smul, map_smul]
    fin_cases hj <;> simp [S.hbiorth]
  have hPc_val : S.psi j (rieszP D.res 0 S.centralRad (u : H2Space a)) = 0 := hpsi_Pc u
  rw [show S.artOp = SemigroupReal.artificialLin D.linOp D.res 0 S.centralRad (a : ℂ) from rfl,
    hEq, map_sub, map_smul, hPc_val, smul_zero, sub_zero, fiveMode_psi_linOp S j]
  simp only [sub_apply, one_apply_eq_self, map_sub, hPc_val, sub_zero]

/-- Two functions continuous on `Ici 0` that agree a.e. on `Ioi 0` (with respect to `ouMeasure a`)
agree at every `x ≥ 0`. -/
lemma eqOn_Ici_of_ae_ouMeasure {a : ℝ} {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hae : f =ᵐ[ouMeasure a] g) : ∀ x ≥ 0, f x = g x := by
  have hmeas_d : Measurable (fun x : ℝ => ENNReal.ofReal (ouW a x)) :=
    ENNReal.measurable_ofReal.comp (continuous_ouW a).measurable
  have hae_vol : f =ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
    unfold ouMeasure at hae
    have h1 := (ae_withDensity_iff hmeas_d).mp hae
    filter_upwards [h1] with x hx
    exact hx (ENNReal.ofReal_pos.mpr (ouW_pos a x)).ne'
  intro x hx
  by_contra hne
  have hcont_sub : ContinuousOn (fun t => f t - g t) (Ici 0) := hf.sub hg
  have hpos_dist : 0 < ‖f x - g x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont_sub x hx) (‖f x - g x‖ / 2)
    (half_pos hpos_dist)
  have hsub : Ioo x (x + δ) ⊆ {t | f t ≠ g t} := by
    intro t ht
    have ht_mem : t ∈ Ici (0 : ℝ) := le_trans hx ht.1.le
    have hdist : dist t x < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      linarith [ht.2]
    have hfn := hball ht_mem hdist
    rw [dist_eq_norm] at hfn
    intro heq
    rw [heq, sub_self, zero_sub, norm_neg] at hfn
    linarith
  have hzero : volume.restrict (Ioi (0 : ℝ)) {t | f t ≠ g t} = 0 := hae_vol
  have hpos_meas : 0 < volume.restrict (Ioi (0 : ℝ)) (Ioo x (x + δ)) := by
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (fun t (ht : t ∈ Ioo x (x + δ)) => lt_of_le_of_lt hx ht.1), Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hle := measure_mono (μ := volume.restrict (Ioi (0 : ℝ))) hsub
  rw [hzero] at hle
  exact (not_le_of_gt hpos_meas) hle

/-- Pointwise `ouRep` of `refColAt ν β a` and normalization `S.ellCLM (refColAt ν β a) = 1`
for all sufficiently large `β`. -/
lemma refColAt_ouRep_and_ell_eq_one {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ {ν β a : ℝ} {D : ProfileCoupledData ν β a}
      (S : FiveModeData ν β a wPin D), β₁ ≤ β →
      (∀ x ≥ 0, ouRep D.ha (refColAt ν β a).1 x = (refFaU ν β x : ℂ) ∧
        ouRep D.ha (refColAt ν β a).2 x = (refFaV ν β x : ℂ)) ∧
      R10.pinNormDenom wPin (refP ν β) (profW' ν β) ≠ 0 ∧
      R10.pinX D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β a) = 1 ∧
      S.ellCLM (refColAt ν β a) = 1 := by
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨_, _, βFa, hFa⟩ := Fa_family canonColdFamily
  obtain ⟨_, _, hHC_ex⟩ := highv4_coefficients_family canonColdFamily hwPin.1.continuous
    hwPin.2.1 hwPin.2.2 (M := 1) one_pos
  obtain ⟨βHC, hHC⟩ := hHC_ex (1 / 2) (by norm_num)
  refine ⟨max (max βZ βA) (max (max βFa βHC) 2),
    lt_of_lt_of_le one_lt_two (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
  intro ν β a D S hβ
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨D.hν1, D.hν2⟩
  have hβZ : βZ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβA : βA ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβFa : βFa ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβ
  have hβHC : βHC ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  have F := hA β hβA ν hν _ hy hy0
  obtain ⟨hxf, _, _⟩ := hFa β hβFa ν hν
  obtain ⟨_, _, _, hden_ne_asm, _, _, _, _, _⟩ := hHC β hβHC ν hν
  have ha_eq : a = (mZero canonK canonK' β ν).2.2.2.1 := D.ha_eq
  have ha0 : 0 < a := D.ha
  have hP0 : 0 < refP ν β := S.hP_pos
  -- Both components of `refColAt` are continuous on `Ici 0` and in `MemLp 2 (ouMeasure a)`
  have hcf' : ContinuousOn (profF' ν β) (Ici 0) := by
    have h1 : ContinuousOn (asmF' canonK canonK' β ν (mZero canonK canonK' β ν)) (Ici 0) :=
      fun x hx => (F.ode x hx).2.1.continuousAt.continuousWithinAt
    exact h1.congr fun x hx => by
      have hx0 : 0 ≤ x := hx
      simp [profF', hx0]
  have hcw' : ContinuousOn (profW' ν β) (Ici 0) := by
    have h1 : ContinuousOn (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) (Ici 0) :=
      fun x hx => (F.ode x hx).2.2.2.continuousAt.continuousWithinAt
    exact h1.congr fun x hx => by
      have hx0 : 0 ≤ x := hx
      simp [profW', hx0]
  have hc1 : ContinuousOn (fun x => (refFaU ν β x : ℂ)) (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id.mul hcf').neg)
  have hc2 : ContinuousOn (fun x => (refFaV ν β x : ℂ)) (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn (((continuousOn_id.mul hcw').neg).sub continuousOn_const)
  have hmem_poly : ∀ g : ℝ → ℂ, ContinuousOn g (Ici 0) →
      (∀ x ≥ 0, ‖g x‖ ≤ 30 * refP ν β * (1 + x)) → MemLp g 2 (ouMeasure a) := by
    intro g hgc hgb
    have haesm : AEStronglyMeasurable g (ouMeasure a) := by
      have h1 := hgc.aestronglyMeasurable (μ := volume) measurableSet_Ici
      have h2 := h1.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
      exact h2.mono_ac (withDensity_absolutelyContinuous _ _)
    rw [memLp_two_iff_integrable_sq_norm haesm]
    unfold ouMeasure
    have hmeas_d : Measurable (fun x : ℝ => ENNReal.ofReal (ouW a x)) :=
      ENNReal.measurable_ofReal.comp (continuous_ouW a).measurable
    rw [integrable_withDensity_iff hmeas_d (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hdom : IntegrableOn (fun x : ℝ => (30 * refP ν β) ^ 2 * (1 + x) ^ 2 * ouW a x) (Ioi 0) := by
      have hi0 : IntegrableOn (fun x : ℝ => Real.exp (-(a / 2) * x ^ 2)) (Ioi 0) :=
        (integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).integrableOn
      have hi1 : IntegrableOn (fun x : ℝ => x * Real.exp (-(a / 2) * x ^ 2)) (Ioi 0) :=
        (integrable_mul_exp_neg_mul_sq (by linarith : 0 < a / 2)).integrableOn
      have hi2 : IntegrableOn (fun x : ℝ => x ^ 2 * Real.exp (-(a / 2) * x ^ 2)) (Ioi 0) := by
        have := (integrable_rpow_mul_exp_neg_mul_sq (by linarith : 0 < a / 2)
          (s := (2 : ℝ)) (by norm_num)).integrableOn (s := Ioi 0)
        refine IntegrableOn.congr_fun this (fun x _ => ?_) measurableSet_Ioi
        simp
      have hcomb : IntegrableOn (fun x : ℝ => (30 * refP ν β) ^ 2 *
          ((Real.exp (-(a / 2) * x ^ 2) + 2 * (x * Real.exp (-(a / 2) * x ^ 2))) +
            x ^ 2 * Real.exp (-(a / 2) * x ^ 2))) (Ioi 0) :=
        ((hi0.add (hi1.const_mul 2)).add hi2).const_mul ((30 * refP ν β) ^ 2)
      refine IntegrableOn.congr_fun hcomb (fun x _ => ?_) measurableSet_Ioi
      unfold ouW
      have hexp : Real.exp (-(a * x ^ 2 / 2)) = Real.exp (-(a / 2) * x ^ 2) := by congr 1; ring
      rw [hexp]; ring
    have haesm_prod : AEStronglyMeasurable
        (fun x => ‖g x‖ ^ 2 * (ENNReal.ofReal (ouW a x)).toReal) (volume.restrict (Ioi 0)) := by
      have heq : (fun x => ‖g x‖ ^ 2 * (ENNReal.ofReal (ouW a x)).toReal) =
          (fun x => ‖g x‖ ^ 2 * ouW a x) := by
        funext x; rw [ENNReal.toReal_ofReal (ouW_pos a x).le]
      rw [heq]
      exact (((hgc.mono Ioi_subset_Ici_self).norm.pow 2).mul
        (continuous_ouW a).continuousOn).aestronglyMeasurable measurableSet_Ioi
    refine hdom.mono' haesm_prod ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    rw [ENNReal.toReal_ofReal (ouW_pos a x).le,
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (ouW_pos a x).le)]
    have hsq := pow_le_pow_left₀ (norm_nonneg (g x)) (hgb x hx0) 2
    rw [mul_pow] at hsq
    exact mul_le_mul_of_nonneg_right hsq (ouW_pos a x).le
  have hmem1 : MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure a) :=
    hmem_poly _ hc1 fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      unfold refFaU profF'
      simp only [hx, ↓reduceIte, abs_neg]
      exact (hxf x hx).1
  have hmem2 : MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure a) :=
    hmem_poly _ hc2 fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      unfold refFaV profW'
      simp only [hx, ↓reduceIte]
      have : |-(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2| =
          |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| := by
        rw [← abs_neg]; congr 1; ring
      rw [this]
      exact (hxf x hx).2
  have hdomFa : R10.pairFormDomain D.ha (refColAt ν β a) := R10.pairFormDomain.of_ouDomain S.hFa_dom
  have hrep1 : ∀ x ≥ 0, ouRep D.ha (refColAt ν β a).1 x = (refFaU ν β x : ℂ) := by
    refine eqOn_Ici_of_ae_ouMeasure (a := a) (ouRep_spec D.ha hdomFa.1).1 hc1 ?_
    exact (ouRep_spec D.ha hdomFa.1).2.1.symm.trans (R10.toLpOU_coeFn_of_memLp hmem1)
  have hrep2 : ∀ x ≥ 0, ouRep D.ha (refColAt ν β a).2 x = (refFaV ν β x : ℂ) := by
    refine eqOn_Ici_of_ae_ouMeasure (a := a) (ouRep_spec D.ha hdomFa.2).1 hc2 ?_
    exact (ouRep_spec D.ha hdomFa.2).2.1.symm.trans (R10.toLpOU_coeFn_of_memLp hmem2)
  have hden_eq : R10.pinNormDenom wPin (refP ν β) (profW' ν β) =
      pinRaw wPin (Pstar (mZero canonK canonK' β ν).2.2.2.1)
        (fun x => -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2) := by
    unfold R10.pinNormDenom pinRaw refP refA famA
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    simp [profW', hx0]
  have hden_ne : R10.pinNormDenom wPin (refP ν β) (profW' ν β) ≠ 0 := by
    rw [hden_eq]; exact hden_ne_asm
  have hpinX1 : R10.pinX D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β a) = 1 := by
    unfold R10.pinX R10.pinRawX R10.pinRawC R10.pinNormDenom
    have hcongr : ∫ x in Ioi (0 : ℝ),
        (wPin (innerC0 + refP ν β * (x - 1)) : ℂ) * ouRep D.ha (refColAt ν β a).2 x =
        ∫ x in Ioi (0 : ℝ),
        (wPin (innerC0 + refP ν β * (x - 1)) : ℂ) * (refFaV ν β x : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [hrep2 x (mem_Ioi.mp hx).le]
    rw [hcongr]
    have hreal := R10.pinRawC_ofReal wPin (refP ν β) (refFaV ν β)
    unfold R10.pinRawC at hreal
    rw [hreal]
    exact div_self (Complex.ofReal_ne_zero.mpr hden_ne)
  have hell1 : S.ellCLM (refColAt ν β a) = 1 := by
    unfold FiveModeData.ellCLM
    rw [← R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hdomFa.2]
    exact hpinX1
  exact ⟨fun x hx => ⟨hrep1 x hx, hrep2 x hx⟩, hden_ne, hpinX1, hell1⟩

/-- Because every eigenvector `S.phi i` is real-valued on `[0, ∞)` (`S.hphi_real`), its pin
evaluation `S.ellCLM (S.phi i)` is real and equals `((S.pinCoeff i : ℝ) : ℂ)`. -/
lemma fiveMode_ellCLM_phi_eq_pinCoeff {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (i : ModeIdx) :
    S.ellCLM (S.phi i : H2Space a) = ((S.pinCoeff i : ℝ) : ℂ) := by
  have hdom : R10.pairFormDomain D.ha (S.phi i : H2Space a) :=
    R10.pairFormDomain.of_ouDomain (S.phi i).2
  unfold FiveModeData.ellCLM FiveModeData.pinCoeff
  rw [← R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hdom.2]
  -- Show `R10.pinX ... (S.phi i)` is real (`im = 0`)
  have hreal : R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi i : H2Space a) =
      (((pinRaw wPin (refP ν β) (fun x => (ouRep D.ha (S.phi i : H2Space a).2 x).re) /
        R10.pinNormDenom wPin (refP ν β) (profW' ν β)) : ℝ) : ℂ) := by
    unfold R10.pinX R10.pinRawX
    rw [Complex.ofReal_div]
    congr 1
    rw [← R10.pinRawC_ofReal]
    unfold R10.pinRawC
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have him := (S.hphi_real i x (mem_Ioi.mp hx).le).2
    have hre : ((ouRep D.ha (S.phi i : H2Space a).2 x).re : ℂ) =
        ouRep D.ha (S.phi i : H2Space a).2 x := by
      apply Complex.ext <;> simp [him]
    dsimp only
    rw [hre]
  rw [hreal, Complex.ofReal_re]

/-- **#29 Lemma `fimiv7:spectral` (Spectral data of `B_s`, paper line 26026).**
Unconditional proof of `fimiv7_spectral_statement'` directly from `FiveModeData`, `RieszProj`,
`SemigroupReal2`, and `refColAt_ouRep_and_ell_eq_one` (zero cross-track hypotheses, zero `Need.*`). -/
theorem fimiv7_spectral_proved {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) :
    fimiv7_spectral_statement' PF := by
  obtain ⟨βF, _hβF1, hF⟩ := refA_facts_eventually
  obtain ⟨βFa, _hβFa1, hFa_ell⟩ := refColAt_ouRep_and_ell_eq_one PF.hwPin
  refine ⟨max βmin (max βF βFa), le_max_left _ _, fun β hβ hβs => ?_⟩
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  have F := hF β (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβs) ν hν
  set a := refA ν β
  set P := refP ν β
  set D := PF.coupled β hβ
  set S := PF.five β hβ
  have ha0 : 0 < a := D.ha
  have hP0 : 0 < P := S.hP_pos
  have ha_lt_P : a < P := lt_of_lt_of_le (lt_exp_half_of_ge (by linarith [F.1])) F.2.2.2.2.2.2.1
  obtain ⟨_, _, _, hell1⟩ := hFa_ell S
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβs)
  have hS_L := coupled_isSectorial D
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Every eigenvalue `z` of `S.augLinOp` with `Re z ≥ -a/32` is one of `λ_1, λ_2, λ_f`
    intro u z hu_ne hBu hz_re
    -- Extract `(W, k)` and `R = W + k • F_a ∈ dom(D.linOp)`
    let W : (ouDomain D.ha).prod (ouDomain D.ha) :=
      ⟨(u : AugSpace a).1, (Submodule.mem_prod.mp u.2).1⟩
    let k : ℂ := (u : AugSpace a).2
    let Fa : (ouDomain D.ha).prod (ouDomain D.ha) := ⟨refColAt ν β a, S.hFa_dom⟩
    let R : (ouDomain D.ha).prod (ouDomain D.ha) := W + k • Fa
    have hBu_apply := SemigroupReal.frozenBComplex_apply S.artOp S.ellCLM Fa (P : ℂ) u
    change SemigroupReal.frozenBComplex S.artOp S.ellCLM Fa (P : ℂ) u = z • (u : AugSpace a) at hBu
    rw [hBu_apply] at hBu
    have hfst : S.artOp R - ((P : ℂ) * S.ellCLM (W : H2Space a)) • (Fa : H2Space a) =
        z • (W : H2Space a) := congrArg Prod.fst hBu
    have hsnd : (P : ℂ) * S.ellCLM (W : H2Space a) = z * k := congrArg Prod.snd hBu
    have hartR : S.artOp R = z • (R : H2Space a) := by
      have h1 : S.artOp R = z • (W : H2Space a) + (z * k) • (Fa : H2Space a) := by
        rw [← hsnd]; exact eq_add_of_sub_eq hfst
      rw [h1]
      change _ = z • ((W : H2Space a) + k • (Fa : H2Space a))
      rw [smul_add, smul_smul]
    by_cases hR0 : (R : H2Space a) = 0
    · -- Case `R = 0`: then `W = -k • F_a`, `k ≠ 0`, so `z = -P`, impossible since `-P < -a/32`
      have hW_eq : (W : H2Space a) = -(k • (Fa : H2Space a)) := by
        have : (W : H2Space a) + k • (Fa : H2Space a) = 0 := hR0
        exact eq_neg_of_add_eq_zero_left this
      have hk_ne : k ≠ 0 := by
        intro hk0
        apply hu_ne
        ext1
        · change (W : H2Space a) = 0; rw [hW_eq, hk0, zero_smul, neg_zero]
        · exact hk0
      rw [hW_eq, map_neg, map_smul, smul_eq_mul, hell1, mul_one] at hsnd
      have hzP : z = -(P : ℂ) := by
        have h1 : (z + (P : ℂ)) * k = 0 := by linear_combination -hsnd
        have h2 := (mul_eq_zero.mp h1).resolve_right hk_ne
        exact eq_neg_of_add_eq_zero_left h2
      rw [hzP, Complex.neg_re, Complex.ofReal_re] at hz_re
      linarith
    · -- Case `R ≠ 0`: show `Π R = 0`, so `D.linOp R = z • R`, and exclude `centralModes`
      obtain ⟨hQ, hArtEq⟩ := SemigroupReal.artificialLin_apply hS_L
        S.hcentralRad_pos S.hcentralCirc (a : ℂ) R
      have hArtEq' : S.artOp R =
          D.linOp ⟨(1 - rieszP D.res 0 S.centralRad) (R : H2Space a), hQ⟩ -
            (a : ℂ) • S.projCentral (R : H2Space a) :=
        hArtEq
      have hRc_cent : ContinuousOn D.res (Metric.sphere (0 : ℂ) S.centralRad) :=
        D.hres_diff.continuousOn.mono S.hcentralCirc
      have hidem : S.projCentral * S.projCentral = S.projCentral :=
        rieszP_idem D.hres D.hres_open D.hres_diff S.hcentralRad_pos S.hcentralCirc
      have hPc_Q : S.projCentral ((1 - S.projCentral) (R : H2Space a)) = 0 := by
        have h1 := congrArg (fun L : H2Space a →L[ℂ] H2Space a => L (R : H2Space a))
          (show S.projCentral * (1 - S.projCentral) = 0 by rw [mul_sub, mul_one, hidem, sub_self])
        simpa using h1
      have hPc_DQ : S.projCentral (D.linOp ⟨(1 - rieszP D.res 0 S.centralRad) (R : H2Space a), hQ⟩) = 0 := by
        obtain ⟨hPD, hPT⟩ := rieszP_T_comm D.hres S.hcentralRad_pos.le S.hcentralCirc hRc_cent
          ⟨(1 - rieszP D.res 0 S.centralRad) (R : H2Space a), hQ⟩
        change rieszP D.res 0 S.centralRad (D.linOp ⟨(1 - rieszP D.res 0 S.centralRad) (R : H2Space a), hQ⟩) = 0
        rw [← hPT]
        have hsub0 : (⟨rieszP D.res 0 S.centralRad ((1 - rieszP D.res 0 S.centralRad) (R : H2Space a)), hPD⟩ :
            (ouDomain D.ha).prod (ouDomain D.ha)) = 0 := by ext1; exact hPc_Q
        exact (congrArg D.linOp hsub0).trans (map_zero D.linOp)
      have hPc_R : S.projCentral (R : H2Space a) = 0 := by
        have h1 := congrArg S.projCentral hartR
        rw [hArtEq', map_sub, map_smul, hPc_DQ, zero_sub, map_smul] at h1
        have hidemR : S.projCentral (S.projCentral (R : H2Space a)) = S.projCentral (R : H2Space a) := by
          have := congrArg (fun L : H2Space a →L[ℂ] H2Space a => L (R : H2Space a)) hidem
          simpa using this
        rw [hidemR] at h1
        have h2 : (z + (a : ℂ)) • S.projCentral (R : H2Space a) = 0 := by
          rw [add_smul]; exact add_eq_zero_iff_eq_neg.mpr h1.symm
        have hza : z + (a : ℂ) ≠ 0 := by
          intro h0
          have hre := congrArg Complex.re h0
          simp at hre
          linarith
        exact (smul_eq_zero.mp h2).resolve_left hza
      have hQR_eq : (⟨(1 - rieszP D.res 0 S.centralRad) (R : H2Space a), hQ⟩ :
          (ouDomain D.ha).prod (ouDomain D.ha)) = R := by
        ext1; simp [show rieszP D.res 0 S.centralRad (R : H2Space a) = 0 from hPc_R]
      have hLR : D.linOp R = z • (R : H2Space a) := by
        rw [hArtEq', hQR_eq, hPc_R, smul_zero, sub_zero] at hartR
        exact hartR
      obtain ⟨i, rfl⟩ := S.hspec_only R z hR0 hLR hz_re
      -- Exclude `i ∈ centralModes` since `Π R = 0` whereas `Π_i R = R`
      cases i with
      | weak =>
        exfalso
        have hRc_i := D.hres_diff.continuousOn.mono (S.hcirc .weak)
        have hPiR : rieszP D.res (S.eig .weak : ℂ) (S.rad .weak) (R : H2Space a) = (R : H2Space a) :=
          rieszP_eigen_in D.hres (S.hrad_pos .weak).le (S.hcirc .weak) hRc_i R hLR
            (by simpa using S.hrad_pos .weak)
        have hpsi0 : S.psi .weak (R : H2Space a) = 0 := by
          have h1 := congrArg (S.psi .weak) hPc_R
          rw [fiveMode_projCentral_apply, map_add, map_smul, map_smul, map_zero,
            S.hbiorth .weak .weak, S.hbiorth .weak .amp] at h1
          simpa using h1
        rw [S.hpsi_riesz .weak, hpsi0, zero_smul] at hPiR
        exact hR0 hPiR.symm
      | amp =>
        exfalso
        have hRc_i := D.hres_diff.continuousOn.mono (S.hcirc .amp)
        have hPiR : rieszP D.res (S.eig .amp : ℂ) (S.rad .amp) (R : H2Space a) = (R : H2Space a) :=
          rieszP_eigen_in D.hres (S.hrad_pos .amp).le (S.hcirc .amp) hRc_i R hLR
            (by simpa using S.hrad_pos .amp)
        have hpsi0 : S.psi .amp (R : H2Space a) = 0 := by
          have h1 := congrArg (S.psi .amp) hPc_R
          rw [fiveMode_projCentral_apply, map_add, map_smul, map_smul, map_zero,
            S.hbiorth .amp .weak, S.hbiorth .amp .amp] at h1
          simpa using h1
        rw [S.hpsi_riesz .amp, hpsi0, zero_smul] at hPiR
        exact hR0 hPiR.symm
      | frame1 => exact ⟨.frame1, by simp [unstableModes], rfl⟩
      | frame2 => exact ⟨.frame2, by simp [unstableModes], rfl⟩
      | fast => exact ⟨.fast, by simp [unstableModes], rfl⟩
  · -- (2) Eigenvalue `-P` with eigenvector `(-F_a, 1)`
    have hdomF : (-(refColAt ν β a), (1 : ℂ)) ∈ SemigroupReal.augDom D.ha :=
      Submodule.mem_prod.mpr ⟨Submodule.neg_mem _ S.hFa_dom, trivial⟩
    refine ⟨hdomF, ?_⟩
    show SemigroupReal.frozenBComplex S.artOp S.ellCLM ⟨refColAt ν β a, S.hFa_dom⟩ (P : ℂ)
        ⟨(-(refColAt ν β a), 1), hdomF⟩ = (-(P : ℂ)) • (-(refColAt ν β a), 1)
    rw [SemigroupReal.frozenBComplex_apply]
    have hzero : (⟨-(refColAt ν β a), (Submodule.mem_prod.mp hdomF).1⟩ +
        (1 : ℂ) • (⟨refColAt ν β a, S.hFa_dom⟩ : (ouDomain D.ha).prod (ouDomain D.ha))) = 0 := by
      ext1; simp
    rw [hzero, map_zero, map_neg, hell1, mul_neg, mul_one, zero_sub, neg_smul, neg_neg]
    simp [Prod.smul_mk]
  · -- (3) Artificial eigenvalue `-a` on the central eigenvectors `(φ_i - k_i F_a, k_i)`
    intro i hi
    let ki : ℂ := ((P * S.pinCoeff i / (P - a) : ℝ) : ℂ)
    let vec : AugSpace a := ((S.phi i : H2Space a) - ki • refColAt ν β a, ki)
    have hdom : vec ∈ SemigroupReal.augDom D.ha :=
      Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ (S.phi i).2 (Submodule.smul_mem _ ki S.hFa_dom), trivial⟩
    refine ⟨hdom, ?_⟩
    show SemigroupReal.frozenBComplex S.artOp S.ellCLM ⟨refColAt ν β a, S.hFa_dom⟩ (P : ℂ)
        ⟨vec, hdom⟩ = (-(a : ℂ)) • vec
    rw [SemigroupReal.frozenBComplex_apply]
    have hsum : (⟨vec.1, (Submodule.mem_prod.mp hdom).1⟩ +
        vec.2 • (⟨refColAt ν β a, S.hFa_dom⟩ : (ouDomain D.ha).prod (ouDomain D.ha))) = S.phi i := by
      ext1; simp [vec]
    rw [hsum, fiveMode_artOp_phi_central S hi]
    have hPa_ne : (P : ℂ) - (a : ℂ) ≠ 0 := by
      have : P - a ≠ 0 := sub_ne_zero.mpr ha_lt_P.ne'
      exact_mod_cast this
    have hell_vec : (P : ℂ) * S.ellCLM vec.1 = -(a : ℂ) * ki := by
      show (P : ℂ) * S.ellCLM ((S.phi i : H2Space a) - ki • refColAt ν β a) = _
      rw [map_sub, map_smul, fiveMode_ellCLM_phi_eq_pinCoeff S i, hell1, smul_eq_mul, mul_one]
      simp only [ki, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub]
      field_simp [hPa_ne]
      ring
    rw [hell_vec]
    refine Prod.ext ?_ rfl
    show -(a : ℂ) • (S.phi i : H2Space a) - (-(a : ℂ) * ki) • refColAt ν β a =
      -(a : ℂ) • ((S.phi i : H2Space a) - ki • refColAt ν β a)
    rw [smul_sub, smul_smul]
  · -- (4) Unstable eigenpairs `(Φ_j, Ψ_j)` and coordinate identities
    intro j hj
    have hlam_pos : 0 < S.eig j := S.heig_pos j hj
    have hlamP_pos : 0 < S.eig j + P := add_pos hlam_pos hP0
    have hlamP_ne : (S.eig j : ℂ) + (P : ℂ) ≠ 0 := by
      have : S.eig j + P ≠ 0 := hlamP_pos.ne'
      exact_mod_cast this
    have hdom : S.PhiAug j ∈ SemigroupReal.augDom D.ha :=
      Submodule.mem_prod.mpr
        ⟨Submodule.sub_mem _ (S.phi j).2 (Submodule.smul_mem _ _ S.hFa_dom), trivial⟩
    have hell_Phi : (P : ℂ) * S.ellCLM (S.PhiAug j).1 = ((S.eig j * S.kMode j : ℝ) : ℂ) := by
      show (P : ℂ) * S.ellCLM ((S.phi j : H2Space a) - (S.kMode j : ℂ) • refColAt ν β a) = _
      rw [map_sub, map_smul, fiveMode_ellCLM_phi_eq_pinCoeff S j, hell1, smul_eq_mul, mul_one]
      unfold FiveModeData.kMode
      change (P : ℂ) * ((S.pinCoeff j : ℂ) - ((P * S.pinCoeff j / (S.eig j + P) : ℝ) : ℂ)) =
        ((S.eig j * (P * S.pinCoeff j / (S.eig j + P)) : ℝ) : ℂ)
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add]
      field_simp [hlamP_ne]
      ring
    have hPsi_apply : ∀ u : AugSpace a, S.PsiAug j u = S.psi j (u.1 + u.2 • refColAt ν β a) := fun u => rfl
    refine ⟨⟨hdom, ?_⟩, ?_, ?_, ?_, ?_, hell_Phi⟩
    · -- `S.augLinOp Φ_j = λ_j • Φ_j`
      show SemigroupReal.frozenBComplex S.artOp S.ellCLM ⟨refColAt ν β a, S.hFa_dom⟩ (P : ℂ)
          ⟨S.PhiAug j, hdom⟩ = (S.eig j : ℂ) • S.PhiAug j
      rw [SemigroupReal.frozenBComplex_apply]
      have hsum : (⟨(S.PhiAug j).1, (Submodule.mem_prod.mp hdom).1⟩ +
          (S.PhiAug j).2 • (⟨refColAt ν β a, S.hFa_dom⟩ : (ouDomain D.ha).prod (ouDomain D.ha))) =
          S.phi j := by
        ext1
        show (S.phi j : H2Space a) - (S.kMode j : ℂ) • refColAt ν β a +
            (S.kMode j : ℂ) • refColAt ν β a = (S.phi j : H2Space a)
        exact sub_add_cancel _ _
      rw [hsum, fiveMode_artOp_phi_unstable S hj, hell_Phi]
      refine Prod.ext ?_ ?_
      · show (S.eig j : ℂ) • (S.phi j : H2Space a) - ((S.eig j * S.kMode j : ℝ) : ℂ) • refColAt ν β a =
          (S.eig j : ℂ) • ((S.phi j : H2Space a) - (S.kMode j : ℂ) • refColAt ν β a)
        rw [smul_sub, smul_smul, Complex.ofReal_mul]
      · show ((S.eig j * S.kMode j : ℝ) : ℂ) = (S.eig j : ℂ) * (S.kMode j : ℂ)
        exact Complex.ofReal_mul _ _
    · -- `S.PsiAug j (S.augLinOp u) = λ_j * S.PsiAug j u`
      intro u
      show S.PsiAug j (SemigroupReal.frozenBComplex S.artOp S.ellCLM
          ⟨refColAt ν β a, S.hFa_dom⟩ (P : ℂ) u) = _
      rw [SemigroupReal.frozenBComplex_apply, hPsi_apply, sub_add_cancel]
      exact fiveMode_psi_artOp_unstable S hj _
    · -- `S.PsiAug j (S.PhiAug j) = 1`
      rw [hPsi_apply]
      show S.psi j ((S.phi j : H2Space a) - (S.kMode j : ℂ) • refColAt ν β a +
          (S.kMode j : ℂ) • refColAt ν β a) = 1
      rw [sub_add_cancel, S.hbiorth j j]
      simp
    · -- `S.PsiAug j (W, k) = S.psi j W + k * S.psi j F_a`
      intro W k
      rw [hPsi_apply, map_add, map_smul, smul_eq_mul]
    · -- `(S.PhiAug j).1 = S.chiX2 j + (λ_j / (λ_j + P) * c_j) • F_a`
      show (S.phi j : H2Space a) - (S.kMode j : ℂ) • refColAt ν β a =
        ((S.phi j : H2Space a) - R10.pinX D.ha wPin P (profW' ν β) (S.phi j : H2Space a) • refColAt ν β a) +
          ((S.eig j / (S.eig j + P) * S.pinCoeff j : ℝ) : ℂ) • refColAt ν β a
      have hdomj : R10.pairFormDomain D.ha (S.phi j : H2Space a) :=
        R10.pairFormDomain.of_ouDomain (S.phi j).2
      have hpin_eq : R10.pinX D.ha wPin P (profW' ν β) (S.phi j : H2Space a) = ((S.pinCoeff j : ℝ) : ℂ) := by
        rw [R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hdomj.2]
        exact fiveMode_ellCLM_phi_eq_pinCoeff S j
      rw [hpin_eq]
      have hcoeff : (S.kMode j : ℂ) =
          ((S.pinCoeff j : ℝ) : ℂ) - ((S.eig j / (S.eig j + P) * S.pinCoeff j : ℝ) : ℂ) := by
        unfold FiveModeData.kMode
        change ((P * S.pinCoeff j / (S.eig j + P) : ℝ) : ℂ) = _
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add]
        field_simp [hlamP_ne]
        ring
      rw [hcoeff, sub_smul]
      abel

end ThermoBlowup.Dyn.VIIA
