/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track C (File 4a): Dynamic Hot Regional Comparisons `(R4)–(R7)`

Self-contained chart-trajectory proofs of the four dynamic hot barriers on `[s₀, s₁]` (handling
both `s₀ = s₁` and `s₀ < s₁` without requiring two-sided `HasDerivAt` at `s₀` or `s₁ = s_ext`):
1. `hasFDerivAt_profW_chart`: joint Fréchet differentiability of `(σ, x) ↦ profW ν (y.β σ) x`
   from `Dyn.V.refProfile_joint_continuous` and `Dyn.V.prof_physODE_and_smooth`.
2. `chart_temperature_comparison_actual`: moving half-line comparison with the actual fuel
   `F (τc s) X` and `HasDerivAt τc` only on `Ioc s₀ s₁`.
3. `hot_strip_trace_chart` (`(R4)`): `fullFuel s (cutPoint C.Kh P) ≤ P ^ (-(C.Jf + 5))` on `[s₀, s₁]`
   under explicit cut bounds `200 * (C.Jf + 7) + 1 ≤ C.Kh` and `C.Kh + 200 * (C.Jf + 7) ≤ C.M`.
4. `hot_fuel_reaction_chart` (`(R5)`): `0 ≤ fullFuel ≤ Fbar` and crossing reaction bound on
   `[bh(s), 8 Ξ(s)]`.
5. `hot_upper_barrier_chart` (`(R6)`): `T (y.τ s) X ≤ flatBar C.R ... s X` for `X ≥ λ bh` and
   `rawZv ≤ δ (2 - √(bh / x)) ≤ 2 δ` on `[bh(s), 4 Ξ(s)]`.
6. `hot_lower_barrier_chart` (`(R7)`): `-(Cminus * δ * √(x / bh)) ≤ rawZv` on `[bh(s), 4 Ξ(s)]`.
-/
import ThermoBlowup.DynV3
import ThermoBlowup.DynHotFlat
import ThermoBlowup.HotStripTrace
import ThermoBlowup.HotBarrier
import ThermoBlowup.HotFuelFamily
import ThermoBlowup.HotFlatComparison
import ThermoBlowup.HotForcingFamily
import ThermoBlowup.HotValueResiduals
import ThermoBlowup.RC9Closure

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final.C

open ThermoBlowup
open ThermoBlowup.Dyn

/-! ### 1. General chart-restriction, endpoint-continuity, and calculus helpers -/

lemma le_at_right_endpoint_Icc' {s₀ s₁ : ℝ} (hs : s₀ < s₁) {L U : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    (hLc : ContinuousOn L (Icc s₀ s₁)) (hUc : ContinuousOn U (Icc s₀ s₁))
    (hLU : ∀ t ∈ Icc s₀ s₁, L t ≤ U t) (hLU1 : L s₁ < U s₁)
    (hfc : ContinuousOn (Function.uncurry f) {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ L p.1 ≤ p.2 ∧ p.2 ≤ U p.1})
    (hgc : ContinuousOn (Function.uncurry g) {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ L p.1 ≤ p.2 ∧ p.2 ≤ U p.1})
    (hle : ∀ t ∈ Ico s₀ s₁, ∀ x ∈ Icc (L t) (U t), f t x ≤ g t x) :
    ∀ x ∈ Icc (L s₁) (U s₁), f s₁ x ≤ g s₁ x := by
  intro x hx
  set θ : ℝ := (x - L s₁) / (U s₁ - L s₁) with hθ_def
  have hden : 0 < U s₁ - L s₁ := sub_pos.mpr hLU1
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx.1) hden.le
  have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith only [hx.2])
  let γ : ℝ → ℝ × ℝ := fun t => (t, L t + θ * (U t - L t))
  have hγ_s1 : γ s₁ = (s₁, x) := by
    refine Prod.ext rfl ?_
    dsimp only [γ, hθ_def]
    rw [div_mul_cancel₀ _ hden.ne']; ring
  have hγ_mem : ∀ t ∈ Icc s₀ s₁, γ t ∈ {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ L p.1 ≤ p.2 ∧ p.2 ≤ U p.1} := by
    intro t ht
    have hdiff : 0 ≤ U t - L t := sub_nonneg.mpr (hLU t ht)
    refine ⟨ht, ?_, ?_⟩
    · dsimp only [γ]; nlinarith only [hθ0, hdiff]
    · dsimp only [γ]; nlinarith only [hθ1, hdiff]
  have hγ_cont : ContinuousOn γ (Icc s₀ s₁) :=
    continuousOn_id.prodMk (hLc.add (continuousOn_const.mul (hUc.sub hLc)))
  have hft : Tendsto (fun t => f t (γ t).2) (𝓝[Ico s₀ s₁] s₁) (𝓝 (f s₁ x)) := by
    have h1 := (hfc.comp hγ_cont hγ_mem s₁ (right_mem_Icc.mpr hs.le)).tendsto.mono_left
      (nhdsWithin_mono s₁ Ico_subset_Icc_self)
    have hval : (Function.uncurry f ∘ γ) s₁ = f s₁ x := by
      show f (γ s₁).1 (γ s₁).2 = f s₁ x; rw [hγ_s1]
    rw [hval] at h1; exact h1
  have hgt : Tendsto (fun t => g t (γ t).2) (𝓝[Ico s₀ s₁] s₁) (𝓝 (g s₁ x)) := by
    have h1 := (hgc.comp hγ_cont hγ_mem s₁ (right_mem_Icc.mpr hs.le)).tendsto.mono_left
      (nhdsWithin_mono s₁ Ico_subset_Icc_self)
    have hval : (Function.uncurry g ∘ γ) s₁ = g s₁ x := by
      show g (γ s₁).1 (γ s₁).2 = g s₁ x; rw [hγ_s1]
    rw [hval] at h1; exact h1
  have hne : (𝓝[Ico s₀ s₁] s₁).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hs.ne]; exact right_mem_Icc.mpr hs.le
  exact le_of_tendsto_of_tendsto hft hgt
    (eventually_nhdsWithin_of_forall fun t ht =>
      hle t ht (γ t).2 ⟨(hγ_mem t (Ico_subset_Icc_self ht)).2.1, (hγ_mem t (Ico_subset_Icc_self ht)).2.2⟩)

lemma le_at_right_endpoint_Ici' {s₀ s₁ : ℝ} (hs : s₀ < s₁) {L : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    (hLc : ContinuousOn L (Icc s₀ s₁))
    (hfc : ContinuousOn (Function.uncurry f) {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ L p.1 ≤ p.2})
    (hgc : ContinuousOn (Function.uncurry g) {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ L p.1 ≤ p.2})
    (hle : ∀ t ∈ Ico s₀ s₁, ∀ x ≥ L t, f t x ≤ g t x) :
    ∀ x ≥ L s₁, f s₁ x ≤ g s₁ x := by
  intro x hx
  let γ : ℝ → ℝ × ℝ := fun t => (t, L t + (x - L s₁))
  have hγ_s1 : γ s₁ = (s₁, x) := Prod.ext rfl (by dsimp only [γ]; ring)
  have hγ_mem : ∀ t ∈ Icc s₀ s₁, γ t ∈ {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ L p.1 ≤ p.2} :=
    fun t ht => ⟨ht, by dsimp only [γ]; linarith only [hx]⟩
  have hγ_cont : ContinuousOn γ (Icc s₀ s₁) :=
    continuousOn_id.prodMk (hLc.add continuousOn_const)
  have hft : Tendsto (fun t => f t (γ t).2) (𝓝[Ico s₀ s₁] s₁) (𝓝 (f s₁ x)) := by
    have h1 := (hfc.comp hγ_cont hγ_mem s₁ (right_mem_Icc.mpr hs.le)).tendsto.mono_left
      (nhdsWithin_mono s₁ Ico_subset_Icc_self)
    have hval : (Function.uncurry f ∘ γ) s₁ = f s₁ x := by
      show f (γ s₁).1 (γ s₁).2 = f s₁ x; rw [hγ_s1]
    rw [hval] at h1; exact h1
  have hgt : Tendsto (fun t => g t (γ t).2) (𝓝[Ico s₀ s₁] s₁) (𝓝 (g s₁ x)) := by
    have h1 := (hgc.comp hγ_cont hγ_mem s₁ (right_mem_Icc.mpr hs.le)).tendsto.mono_left
      (nhdsWithin_mono s₁ Ico_subset_Icc_self)
    have hval : (Function.uncurry g ∘ γ) s₁ = g s₁ x := by
      show g (γ s₁).1 (γ s₁).2 = g s₁ x; rw [hγ_s1]
    rw [hval] at h1; exact h1
  have hne : (𝓝[Ico s₀ s₁] s₁).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hs.ne]; exact right_mem_Icc.mpr hs.le
  exact le_of_tendsto_of_tendsto hft hgt
    (eventually_nhdsWithin_of_forall fun t ht =>
      hle t ht (γ t).2 (hγ_mem t (Ico_subset_Icc_self ht)).2)

/-- Restrict a `Dyn.ChartCtx` from `[s₀, s_ext]` to `[s₀, s₁]` when `s₀ < s₁ ≤ s_ext`. -/
lemma chartCtx_restrict {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {s₀ s₁ s_ext : ℝ}
    (hctx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s_ext) (hs01 : s₀ < s₁) (hs1e : s₁ ≤ s_ext) :
    ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ :=
  { s₀_lt_s₁ := hs01
    sol := hctx.sol
    even_F := hctx.even_F
    even_T := hctx.even_T
    nonneg_F := hctx.nonneg_F
    nonneg_T := hctx.nonneg_T
    τ_mem := fun s hs => hctx.τ_mem s (Icc_subset_Icc_right hs1e hs)
    β_gt_one := fun s hs => hctx.β_gt_one s (Icc_subset_Icc_right hs1e hs)
    K_pos := fun s hs => hctx.K_pos s (Icc_subset_Icc_right hs1e hs)
    denom_pos := fun s hs => hctx.denom_pos s (Icc_subset_Icc_right hs1e hs)
    deriv_β := fun s hs => (hctx.deriv_β s (Icc_subset_Icc_right hs1e hs)).mono (Icc_subset_Icc_right hs1e)
    deriv_K := fun s hs => (hctx.deriv_K s (Icc_subset_Icc_right hs1e hs)).mono (Icc_subset_Icc_right hs1e)
    deriv_τ := fun s hs => (hctx.deriv_τ s (Icc_subset_Icc_right hs1e hs)).mono (Icc_subset_Icc_right hs1e)
    contDiff_h := hctx.contDiff_h.mono (Icc_subset_Icc_right hs1e) }

/-- Convert a `Dyn.ChartCtx` on `[s₀, s_ext]` to a `DynCold.ChartCtx` on `[s₀, s₁]` for `s₀ < s₁ ≤ s_ext`. -/
lemma chartCtx_toDynCold_sub {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {s₀ s₁ s_ext : ℝ}
    (hctx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s_ext) (_hs01 : s₀ < s₁) (hs1e : s₁ ≤ s_ext) :
    DynCold.ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ :=
  { sol := hctx.sol
    even_F := hctx.even_F
    even_T := hctx.even_T
    nonneg_T := hctx.nonneg_T
    τ_mem := fun s hs => hctx.τ_mem s (Icc_subset_Icc_right hs1e hs)
    cont_β := hctx.cont_β.mono (Icc_subset_Icc_right hs1e)
    cont_K := hctx.cont_K.mono (Icc_subset_Icc_right hs1e)
    cont_h := hctx.cont_h.mono (Icc_subset_Icc_right hs1e)
    cont_τ := hctx.cont_τ.mono (Icc_subset_Icc_right hs1e)
    dβ := fun s hs => (hctx.deriv_β s ⟨hs.1.le, hs.2.le.trans hs1e⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 hs1e))
    dK := fun s hs => (hctx.deriv_K s ⟨hs.1.le, hs.2.le.trans hs1e⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 hs1e))
    dτ := fun s hs => (hctx.deriv_τ s ⟨hs.1.le, hs.2.le.trans hs1e⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 hs1e))
    dh := fun s hs => ((hctx.contDiff_h.differentiableOn one_ne_zero) s
      ⟨hs.1.le, hs.2.le.trans hs1e⟩).differentiableAt
      (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 hs1e)) }

/-- On `s₀ < s₁ ≤ s_ext`, `ChartGaugeH1On` with ambient `I = Icc s₀ s_ext` restricts to `ChartGaugeH1'`
on `[s₀, s₁]`, and agrees with `y.cVel ν s` on `Ioo s₀ s₁`. -/
lemma chartGaugeH1On_restrict {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ} {M₀ Ng : PosPoly}
    {y : ChartTraj} {s₀ s₁ s_ext : ℝ}
    (hh : ContDiffOn ℝ 1 y.h (Icc s₀ s_ext))
    (hs01 : s₀ < s₁) (hs1e : s₁ ≤ s_ext)
    (hH1 : ChartGaugeH1On ν ρ Kminus Kplus M₀ Ng y (Icc s₀ s_ext) s₀ s₁) :
    ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁ ∧
    (∀ s ∈ Ioo s₀ s₁, y.cVelOn ν (Icc s₀ s_ext) s = y.cVel ν s) := by
  have hsub : Icc s₀ s₁ ⊆ Icc s₀ s_ext := Icc_subset_Icc_right hs1e
  have hdw_eq : ∀ s ∈ Icc s₀ s₁, derivWithin y.h (Icc s₀ s₁) s = derivWithin y.h (Icc s₀ s_ext) s := by
    intro s hs
    have hd : HasDerivWithinAt y.h (derivWithin y.h (Icc s₀ s_ext) s) (Icc s₀ s_ext) s :=
      (hh.differentiableOn one_ne_zero s (hsub hs)).hasDerivWithinAt
    exact (hd.mono hsub).derivWithin (uniqueDiffOn_Icc hs01 s hs)
  have hdv_eq : ∀ s ∈ Ioo s₀ s₁, derivWithin y.h (Icc s₀ s_ext) s = deriv y.h s := by
    intro s hs
    have hmem : Icc s₀ s_ext ∈ 𝓝 s := Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 hs1e)
    exact derivWithin_of_mem_nhds hmem
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have h := hH1 s hs
    have hc : y.cVelOn ν (Icc s₀ s₁) s = y.cVelOn ν (Icc s₀ s_ext) s := by
      unfold ChartTraj.cVelOn; rw [hdw_eq s hs]
    rw [hc]; exact h
  · unfold ChartTraj.cVelOn ChartTraj.cVel; rw [hdv_eq s hs]

/-- On `s₀ < s₁ ≤ s_ext` with `y.τ s₀ = 0`, `y.τ s ∈ Ioo 0 τmax` for all `s ∈ Ioc s₀ s₁`. -/
lemma chartCtx_tau_pos_Ioc {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {s₀ s₁ s_ext : ℝ}
    (hctx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s_ext) (hs01 : s₀ < s₁) (hs1e : s₁ ≤ s_ext)
    (hτ0 : y.τ s₀ = 0) :
    ∀ s ∈ Ioc s₀ s₁, 0 < y.τ s ∧ y.τ s < τmax := by
  have hsub := chartCtx_toDynCold_sub hctx hs01 hs1e
  have hmono : StrictMonoOn y.τ (Icc s₀ s₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hsub.cont_τ fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hsub.dτ s hs).deriv]
    show 0 < (y.state s).lam ρ ^ 2
    exact pow_pos (Real.exp_pos _) 2
  intro s hs
  have hpos : 0 < y.τ s := by
    have := hmono (left_mem_Icc.mpr hs01.le) ⟨hs.1.le, hs.2⟩ hs.1
    linarith only [hτ0, this]
  exact ⟨hpos, (hctx.τ_mem s ⟨hs.1.le, hs.2.trans hs1e⟩).2⟩

/-- For `6 + 20 * (Astar + 3) ≤ Kh` and large `β`, `1 ≤ cutPoint Kh P ≤ 2` and
`aR β + 20 * (Astar + 3) * log P / P ≤ cutPoint Kh P`. -/
lemma cutPoint_ge_hotCut {Astar Kh : ℝ} (hA : 1 ≤ Astar) (hKh : 6 + 20 * (Astar + 3) ≤ Kh) :
    ∃ β₁ : ℝ, 2 ≤ β₁ ∧ ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let P := refP ν β
      1 ≤ cutPoint Kh P ∧ cutPoint Kh P ≤ 2 ∧
      aR β (mZero canonK canonK' β ν) + 20 * (Astar + 3) * Real.log P / P ≤ cutPoint Kh P := by
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA'⟩ := asm_facts canonColdFamily
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨A_big, hAbig⟩ := eventually_atTop.mp
    (eventually_poly_le_exp (Kh + |innerC0| + 1) (1 / 2) 1 (by norm_num))
  obtain ⟨β_A, hβ_A⟩ := Filter.eventually_atTop.mp
    (tendsto_atTop.mp (by
      -- use `cold_facts`: `log β ≤ a`, so `β ≥ exp A_big` suffices!
      exact Real.tendsto_log_atTop) (max A_big 100))
  have h2e2 : (2 : ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
  refine ⟨max (max βZ βA) (max βcf (max β_A (Real.exp 2))),
    le_trans h2e2 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
    fun β hβ ν hν => ?_⟩
  have hbZ : βZ ≤ β := le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hβ
  have hbA : βA ≤ β := le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hβ
  have hbcf : βcf ≤ β := le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hβ
  have hb_A : β_A ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) |>.trans hβ
  have hbe2 : Real.exp 2 ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) |>.trans hβ
  obtain ⟨hy, hG⟩ := hZ β hbZ ν hν
  have Fa := hA' β hbA ν hν _ hy hG
  have Fc := hcf β hbcf ν hν
  set P := refP ν β
  set a := refA ν β
  have hP8 : (10 : ℝ) ^ 8 ≤ P := Fc.hPb
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 < P := by linarith only [hP8]
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos 2) hbe2
  have hlogβ_ge2 : 2 ≤ Real.log β := by
    have := Real.log_le_log (Real.exp_pos 2) hbe2; rwa [Real.log_exp] at this
  have hlogP_ge : Real.log β ≤ Real.log P := Real.log_le_log hβ0 Fc.hPβ
  have hlogP_pos : 0 < Real.log P := by linarith only [hlogβ_ge2, hlogP_ge]
  have ha_ge : max A_big 100 ≤ a := (hβ_A β hb_A).trans Fc.hloga
  have ha1 : 1 ≤ a := by linarith only [le_trans (le_max_right _ _) ha_ge]
  have hKh_pos : 0 < Kh := by linarith only [hA, hKh]
  have hc0 := innerC0_bounds
  refine ⟨?_, ?_, ?_⟩
  · unfold cutPoint
    have hnum : 0 ≤ Kh * Real.log P - innerC0 := by nlinarith only [hKh_pos, hKh, hA, hlogβ_ge2, hlogP_ge, hc0.2]
    linarith only [div_nonneg hnum hP0.le]
  · unfold cutPoint
    have hlogP_le : Real.log P ≤ a := Fc.hlogP
    have hexp_le : Real.exp (1 / 2 * a) ≤ P := by rw [show (1 / 2 : ℝ) * a = a / 2 by ring]; exact Fc.hexpP
    have hbig := hAbig a ((le_max_left _ _).trans ha_ge)
    have h1 : Kh * Real.log P - innerC0 ≤ (Kh + |innerC0| + 1) * (a + 1) ^ 1 := by
      rw [pow_one]
      have h2 : Kh * Real.log P ≤ Kh * a := mul_le_mul_of_nonneg_left hlogP_le hKh_pos.le
      nlinarith only [h2, neg_le_abs innerC0, abs_nonneg innerC0, ha1, hKh_pos]
    have hdiv : (Kh * Real.log P - innerC0) / P ≤ 1 := by
      rw [div_le_one hP0]; exact h1.trans (hbig.trans hexp_le)
    linarith only [hdiv]
  · have hηR : innerC0 + P * (aR β (mZero canonK canonK' β ν) - 1) = cutZ β := Fa.hηR
    have haR : aR β (mZero canonK canonK' β ν) = 1 + (6 * Real.log β - innerC0) / P := by
      unfold cutZ at hηR
      have h1 : P * (aR β (mZero canonK canonK' β ν) - 1) = 6 * Real.log β - innerC0 := by linarith only [hηR]
      rw [← h1, mul_div_cancel_left₀ _ hP0.ne']; ring
    rw [haR]; unfold cutPoint
    have hsum : 6 * Real.log β - innerC0 + 20 * (Astar + 3) * Real.log P ≤ Kh * Real.log P - innerC0 := by
      nlinarith only [hKh, hlogP_ge, hlogP_pos]
    have hdiv := div_le_div_of_nonneg_right hsum hP0.le
    have he : 1 + (6 * Real.log β - innerC0) / P + 20 * (Astar + 3) * Real.log P / P =
        1 + (6 * Real.log β - innerC0 + 20 * (Astar + 3) * Real.log P) / P := by ring
    linarith only [hdiv, he]

/-- Joint Fréchet differentiability of `(σ, z) ↦ profW ν (y.β σ) z` at `(s, z₀)` for `z₀ > 0`
and `β(s) > β₁`, deduced from `Dyn.V.refProfile_joint_continuous` and `Dyn.V.prof_physODE_and_smooth`. -/
lemma hasFDerivAt_profW_chart :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ {y : ChartTraj} {s e z₀ : ℝ},
        β₁ < y.β s → 0 < z₀ →
        HasDerivAt y.β (e * y.β s) s →
        HasFDerivAt (fun p : ℝ × ℝ => profW ν (y.β p.1) p.2)
          ((e * refSdotV ν (y.β s) z₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            profW' ν (y.β s) z₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, z₀) := by
  obtain ⟨βj, hβj1, hjoint⟩ := Dyn.V.refProfile_joint_continuous
  obtain ⟨βs, hβs1, hsm⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨βc, hc1⟩ := ProfileC1.cutv3_global_C1 canonColdFamily
  refine ⟨max (max βj βs) βc, lt_of_lt_of_le hβj1 (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun ν hν y s e z₀ hβs hz₀ hdβ => ?_⟩
  have hβ_gt_j : βj < y.β s := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hβs
  have hβ_gt_s : βs < y.β s := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hβs
  have hβ_gt_c : βc < y.β s := lt_of_le_of_lt (le_max_right _ _) hβs
  have hβ0 : 0 < y.β s := by linarith only [hβj1, hβ_gt_j]
  set X : ℝ := z₀ + 1
  have hX0 : 0 ≤ X := by linarith only [hz₀]
  have hW'_cont := (hjoint ν hν X hX0).2.2.2.1
  -- Time partial at `(s, z₀)`
  have hW_β_diff : HasDerivAt (fun β' => profW ν β' z₀)
      (deriv (fun β' => profW ν β' z₀) (y.β s)) (y.β s) := by
    have hcd := ((hc1 ν hν).2.2.2.2.2.2.2.1 z₀ hz₀.le).2
    have hdw : HasDerivWithinAt (fun β' => ProfileC1.refW canonK canonK' ν β' z₀)
        (derivWithin (fun β' => ProfileC1.refW canonK canonK' ν β' z₀) (Ici βc) (y.β s))
        (Ici βc) (y.β s) := (hcd.differentiableOn one_ne_zero (y.β s) hβ_gt_c.le).hasDerivWithinAt
    have hd1 : HasDerivAt (fun β' => ProfileC1.refW canonK canonK' ν β' z₀) _ (y.β s) :=
      hdw.hasDerivAt (Filter.mem_of_superset (Ioi_mem_nhds hβ_gt_c) Ioi_subset_Ici_self)
    have heq : (fun β' => profW ν β' z₀) = fun β' => ProfileC1.refW canonK canonK' ν β' z₀ :=
      funext fun β' => Dyn.V.profW_eq_pc1 hz₀.le
    rw [heq]; exact hd1.differentiableAt.hasDerivAt
  have htime : HasDerivAt (fun σ => profW ν (y.β σ) z₀) (e * refSdotV ν (y.β s) z₀) s :=
    (hW_β_diff.comp s hdβ).congr_deriv (by unfold refSdotV refDot; ring)
  -- Verify `HasFDerivAt` via `isLittleO_iff` + MVT on `t ↦ profW ν (y.β σ) t`
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h1 : ∀ᶠ h : ℝ in 𝓝 0,
      ‖profW ν (y.β (s + h)) z₀ - profW ν (y.β s) z₀ - h * (e * refSdotV ν (y.β s) z₀)‖ ≤
        (c / 2) * ‖h‖ := by
    have ht := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp htime)) (half_pos hc)
    filter_upwards [ht] with h hh
    simpa [smul_eq_mul] using hh
  -- Continuity of `(σ, t) ↦ profW' ν (y.β σ) t` at `(s, z₀)`
  have hβ_contAt : ContinuousAt y.β s := hdβ.continuousAt
  have hβ_ev : ∀ᶠ σ in 𝓝 s, βj ≤ y.β σ ∧ βs ≤ y.β σ :=
    (hβ_contAt.eventually (Ioi_mem_nhds hβ_gt_j)).and (hβ_contAt.eventually (Ioi_mem_nhds hβ_gt_s)) |>.mono
      fun _ h => ⟨h.1.le, h.2.le⟩
  have hW'_contAt : ContinuousAt (fun q : ℝ × ℝ => profW' ν (y.β q.1) q.2) (s, z₀) := by
    have hmap : ContinuousAt (fun q : ℝ × ℝ => (y.β q.1, q.2)) (s, z₀) :=
      (hβ_contAt.comp continuousAt_fst).prodMk continuousAt_snd
    have hmem : Ici βj ×ˢ Icc 0 X ∈ 𝓝 (y.β s, z₀) :=
      prod_mem_nhds (Filter.mem_of_superset (Ioi_mem_nhds hβ_gt_j) Ioi_subset_Ici_self)
        (Icc_mem_nhds hz₀ (by linarith only : z₀ < X))
    exact ContinuousAt.comp (g := fun p : ℝ × ℝ => profW' ν p.1 p.2)
      (f := fun q : ℝ × ℝ => (y.β q.1, q.2)) (hW'_cont.continuousAt hmem) hmap
  have hW'_ball : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, z₀),
      |profW' ν (y.β q.1) q.2 - profW' ν (y.β s) z₀| ≤ c / 2 := by
    have := hW'_contAt.eventually (Metric.closedBall_mem_nhds _ (half_pos hc))
    filter_upwards [this] with q hq
    simpa [Metric.mem_closedBall, Real.dist_eq] using hq
  -- Choose `δ > 0` so that `|h₁| < δ` and `|h₂| < δ` give all local conditions
  obtain ⟨δ₁, hδ₁, hB1⟩ := Metric.eventually_nhds_iff.mp h1
  obtain ⟨δ₂, hδ₂, hB2⟩ := Metric.eventually_nhds_iff.mp hβ_ev
  obtain ⟨δ₃, hδ₃, hB3⟩ := Metric.eventually_nhds_iff.mp hW'_ball
  set δ := min (min δ₁ δ₂) (min δ₃ (z₀ / 2))
  have hδ0 : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ (half_pos hz₀))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ0, fun h hh => ?_⟩
  have hh1 : |h.1| < δ := by
    have : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
    rw [Real.norm_eq_abs] at this
    rw [dist_zero_right] at hh; linarith only [this, hh]
  have hh2 : |h.2| < δ := by
    have : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
    rw [Real.norm_eq_abs] at this
    rw [dist_zero_right] at hh; linarith only [this, hh]
  have hδ_1 : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_2 : δ ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_3 : δ ≤ δ₃ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_z : δ ≤ z₀ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have ht_bd : |profW ν (y.β (s + h.1)) z₀ - profW ν (y.β s) z₀ -
      h.1 * (e * refSdotV ν (y.β s) z₀)| ≤ (c / 2) * |h.1| := by
    have := hB1 (y := h.1) (by rw [dist_zero_right, Real.norm_eq_abs]; linarith only [hh1, hδ_1])
    simpa [Real.norm_eq_abs] using this
  have hβ_s1 : βs ≤ y.β (s + h.1) :=
    (hB2 (y := s + h.1) (by rw [Real.dist_eq, add_sub_cancel_left]; linarith only [hh1, hδ_2])).2
  -- Spatial MVT on `g(t) = profW ν (y.β (s + h.1)) t - profW' ν (y.β s) z₀ * t`
  have hsp_bd : |profW ν (y.β (s + h.1)) (z₀ + h.2) - profW ν (y.β (s + h.1)) z₀ -
      h.2 * profW' ν (y.β s) z₀| ≤ (c / 2) * |h.2| := by
    let g : ℝ → ℝ := fun t => profW ν (y.β (s + h.1)) t - profW' ν (y.β s) z₀ * t
    have hdg : ∀ t ∈ uIcc z₀ (z₀ + h.2),
        HasDerivAt g (profW' ν (y.β (s + h.1)) t - profW' ν (y.β s) z₀) t := fun t _ =>
      ((hsm ν hν (y.β (s + h.1)) hβ_s1).1 t).2.2.1.sub
        (((hasDerivAt_id t).const_mul (profW' ν (y.β s) z₀)).congr_deriv (mul_one _))
    have hg_bd : ∀ t ∈ uIcc z₀ (z₀ + h.2), ‖profW' ν (y.β (s + h.1)) t - profW' ν (y.β s) z₀‖ ≤ c / 2 := by
      intro t ht
      have htz : |t - z₀| ≤ |h.2| := by
        rw [mem_uIcc] at ht
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
          constructor <;> linarith only [h1, h2, le_abs_self h.2, neg_abs_le h.2]
      have hdist : dist (s + h.1, t) (s, z₀) < δ₃ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
        exact max_lt (lt_of_lt_of_le hh1 hδ_3) (lt_of_le_of_lt htz (lt_of_lt_of_le hh2 hδ_3))
      rw [Real.norm_eq_abs]; exact hB3 hdist
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
      (f' := fun t => profW' ν (y.β (s + h.1)) t - profW' ν (y.β s) z₀)
      (s := uIcc z₀ (z₀ + h.2)) (C := c / 2)
      (fun t ht => (hdg t ht).hasDerivWithinAt) hg_bd (convex_uIcc _ _)
      left_mem_uIcc right_mem_uIcc
    have heq : g (z₀ + h.2) - g z₀ = profW ν (y.β (s + h.1)) (z₀ + h.2) -
        profW ν (y.β (s + h.1)) z₀ - h.2 * profW' ν (y.β s) z₀ := by dsimp only [g]; ring
    rw [heq, Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hmvt
    exact hmvt
  have hlin : ((e * refSdotV ν (y.β s) z₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      profW' ν (y.β s) z₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) h =
      h.1 * (e * refSdotV ν (y.β s) z₀) + h.2 * profW' ν (y.β s) z₀ := by
    simp [mul_comm]
  rw [hlin, Real.norm_eq_abs]
  change |profW ν (y.β (s + h.1)) (z₀ + h.2) - profW ν (y.β s) z₀ -
      (h.1 * (e * refSdotV ν (y.β s) z₀) + h.2 * profW' ν (y.β s) z₀)| ≤ c * ‖h‖
  have hsplit : profW ν (y.β (s + h.1)) (z₀ + h.2) - profW ν (y.β s) z₀ -
      (h.1 * (e * refSdotV ν (y.β s) z₀) + h.2 * profW' ν (y.β s) z₀) =
      (profW ν (y.β (s + h.1)) z₀ - profW ν (y.β s) z₀ - h.1 * (e * refSdotV ν (y.β s) z₀)) +
      (profW ν (y.β (s + h.1)) (z₀ + h.2) - profW ν (y.β (s + h.1)) z₀ - h.2 * profW' ν (y.β s) z₀) := by ring
  rw [hsplit]
  have hn1 : |h.1| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_fst_le h
  have hn2 : |h.2| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_snd_le h
  calc |_ + _| ≤ |profW ν (y.β (s + h.1)) z₀ - profW ν (y.β s) z₀ - h.1 * (e * refSdotV ν (y.β s) z₀)| +
          |profW ν (y.β (s + h.1)) (z₀ + h.2) - profW ν (y.β (s + h.1)) z₀ - h.2 * profW' ν (y.β s) z₀| :=
        abs_add_le _ _
    _ ≤ (c / 2) * |h.1| + (c / 2) * |h.2| := add_le_add ht_bd hsp_bd
    _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hn1 (half_pos hc).le)
          (mul_le_mul_of_nonneg_left hn2 (half_pos hc).le)
    _ = c * ‖h‖ := by ring

/-- **Physical temperature comparison in chart time with the ACTUAL fuel `F (τc s) X`** and
`HasDerivAt τc` required only on `Ioc s₀ s₁` (so `s₀` does not need a two-sided derivative). -/
theorem chart_temperature_comparison_actual
    {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T) {s₀ s₁ Fs : ℝ}
    {τc lam ℓ : ℝ → ℝ} {Tb : ℝ → ℝ → ℝ}
    (hτc : ContinuousOn τc (Icc s₀ s₁))
    (hτd : ∀ s ∈ Ioc s₀ s₁, HasDerivAt τc (lam s ^ 2) s)
    (hlampos : ∀ s ∈ Icc s₀ s₁, 0 < lam s) (hlamc : ContinuousOn lam (Icc s₀ s₁))
    (hτ0 : 0 ≤ τc s₀) (hτm : τc s₁ < τmax)
    (hℓ : Continuous ℓ)
    (hF : ∀ s ∈ Icc s₀ s₁, ∀ X, ℓ s ≤ X → 0 ≤ F (τc s) X ∧ F (τc s) X ≤ Fs)
    (hcb : ContinuousOn (Function.uncurry Tb) {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ ℓ p.1 ≤ p.2})
    (hbb : ∃ M, ∀ s ∈ Icc s₀ s₁, ∀ X, ℓ s ≤ X → |Tb s X| ≤ M)
    (hbt : ∀ s ∈ Ioc s₀ s₁, ∀ X, ℓ s < X → DifferentiableAt ℝ (fun σ => Tb σ X) s)
    (hbx : ∀ s ∈ Ioc s₀ s₁, ∀ X, ℓ s < X → DifferentiableAt ℝ (Tb s) X)
    (hbxx : ∀ s ∈ Ioc s₀ s₁, ∀ X, ℓ s < X → DifferentiableAt ℝ (deriv (Tb s)) X)
    (hsuper : ∀ s ∈ Ioc s₀ s₁, ∀ X, ℓ s < X →
      lam s ^ 2 * (deriv (deriv (Tb s)) X + F (τc s) X * expPow ρ (Tb s X)) ≤
        deriv (fun σ => Tb σ X) s)
    (hinit : ∀ X, ℓ s₀ ≤ X → T (τc s₀) X ≤ Tb s₀ X)
    (hbdry : ∀ s ∈ Icc s₀ s₁, T (τc s) (ℓ s) ≤ Tb s (ℓ s)) :
    ∀ s ∈ Icc s₀ s₁, ∀ X, ℓ s ≤ X → T (τc s) X ≤ Tb s X := by
  rcases lt_or_ge s₁ s₀ with h01 | h01
  · intro s hs; exact absurd (le_trans hs.1 hs.2) (not_le.mpr h01)
  have hmono : StrictMonoOn τc (Icc s₀ s₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hτc fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hτd s ⟨hs.1, hs.2.le⟩).deriv]
    exact pow_pos (hlampos s ⟨hs.1.le, hs.2.le⟩) 2
  have hrange : ∀ s ∈ Icc s₀ s₁, τc s ∈ Icc 0 (τc s₁) := fun s hs =>
    ⟨le_trans hτ0 (hmono.monotoneOn ⟨le_rfl, h01⟩ hs hs.1),
      hmono.monotoneOn hs ⟨h01, le_rfl⟩ hs.2⟩
  have hpos : ∀ s ∈ Ioc s₀ s₁, τc s ∈ Ioo 0 τmax := fun s hs =>
    ⟨lt_of_le_of_lt hτ0 (hmono ⟨le_rfl, h01⟩ ⟨hs.1.le, hs.2⟩ hs.1),
      lt_of_le_of_lt (hrange s ⟨hs.1.le, hs.2⟩).2 hτm⟩
  have hτ1 : τc s₁ ∈ Ico 0 τmax := ⟨(hrange s₁ ⟨h01, le_rfl⟩).1, hτm⟩
  obtain ⟨MT, hMT⟩ := hsol.bounded (τc s₁) hτ1
  obtain ⟨Mb, hMb⟩ := hbb
  set M : ℝ := max MT Mb
  obtain ⟨Λ, hΛ⟩ := (isCompact_Icc (a := s₀) (b := s₁)).exists_bound_of_continuousOn hlamc
  have hΛ0 : 0 ≤ Λ := le_trans (norm_nonneg _) (hΛ s₀ ⟨le_rfl, h01⟩)
  have hlam2 : ∀ s ∈ Icc s₀ s₁, lam s ^ 2 ≤ Λ ^ 2 := fun s hs => by
    have h := hΛ s hs; rw [Real.norm_eq_abs] at h
    have := sq_abs (lam s); nlinarith [abs_nonneg (lam s)]
  have hFs0 : 0 ≤ Fs := le_trans (hF s₀ ⟨le_rfl, h01⟩ (ℓ s₀) le_rfl).1
    (hF s₀ ⟨le_rfl, h01⟩ (ℓ s₀) le_rfl).2
  set K : ℝ := ρ * M ^ (ρ - 1) * Real.exp (M ^ ρ)
  have hcT : ContinuousOn (Function.uncurry fun s X => T (τc s) X)
      {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ ℓ p.1 ≤ p.2} := by
    have hmap : ContinuousOn (fun p : ℝ × ℝ => (τc p.1, p.2))
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ ℓ p.1 ≤ p.2} :=
      (hτc.comp continuous_fst.continuousOn (fun (p : ℝ × ℝ) (hp : p ∈ {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ ℓ p.1 ≤ p.2}) => hp.1)).prodMk
        continuous_snd.continuousOn
    exact hsol.cont_T.comp hmap fun p hp =>
      ⟨⟨(hrange p.1 hp.1).1, lt_of_le_of_lt (hrange p.1 hp.1).2 hτm⟩, mem_univ _⟩
  refine semilinear_comparison_halfline (t₀ := s₀) (t₁ := s₁)
    (L := Λ ^ 2 * Fs * K) (D := Λ ^ 2) (B := 0) hℓ
    (w₁ := fun s X => T (τc s) X) (w₂ := Tb) (d := fun s _ => lam s ^ 2) (b := fun _ _ => 0)
    (f := fun s X y => lam s ^ 2 * F (τc s) X * expPow ρ y) hcT hcb ?_ ?_ ?_ hbt ?_ hbx ?_ hbxx
    ?_ ?_ ?_ ?_ ?_ hinit hbdry
  · exact ⟨MT, fun s hs X _ => le_trans (le_abs_self _) (hMT (τc s) (hrange s hs) X).2⟩
  · exact ⟨-Mb, fun s hs X hX => by have := hMb s hs X hX; rw [abs_le] at this; linarith⟩
  · intro s hs X _; exact (chart_time_deriv hsol (hτd s hs) (hpos s hs)).differentiableAt
  · intro s hs X _; exact (differentiable_and_deriv_of_contDiff_two (hsol.contDiffSpace_T (τc s) (hpos s hs))).1 X
  · intro s hs X _; exact (differentiable_and_deriv_of_contDiff_two (hsol.contDiffSpace_T (τc s) (hpos s hs))).2 X
  · intro s hs X _; exact ⟨sq_nonneg _, hlam2 s ⟨hs.1.le, hs.2⟩⟩
  · intro s _ X _; simp
  · intro s hs X _
    have hd := (chart_time_deriv (X := X) hsol (hτd s hs) (hpos s hs)).deriv
    have h := hsol.pde_T (τc s) (hpos s hs) X
    unfold dTime dSpace2 at h; simp only [zero_mul, add_zero]; rw [hd, h]; nlinarith
  · intro s hs X hX
    have h := hsuper s hs X hX
    simp only [zero_mul, add_zero]; nlinarith
  · intro s hs X hX _
    have hs' : s ∈ Icc s₀ s₁ := ⟨hs.1.le, hs.2⟩
    have hTM : |T (τc s) X| ≤ M := le_trans (hMT (τc s) (hrange s hs') X).2 (le_max_left _ _)
    have hTbM : |Tb s X| ≤ M := le_trans (hMb s hs' X hX.le) (le_max_right _ _)
    have hlip := expPow_lipschitz ρ hTM hTbM
    have hF' := hF s hs' X hX.le
    have hK : 0 ≤ K := by have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hTM; positivity
    have hcoef : lam s ^ 2 * F (τc s) X ≤ Λ ^ 2 * Fs :=
      mul_le_mul (hlam2 s hs') hF'.2 hF'.1 (sq_nonneg _)
    have hcoef0 : 0 ≤ lam s ^ 2 * F (τc s) X := mul_nonneg (sq_nonneg _) hF'.1
    have e : lam s ^ 2 * F (τc s) X * expPow ρ (T (τc s) X) -
        lam s ^ 2 * F (τc s) X * expPow ρ (Tb s X) =
        lam s ^ 2 * F (τc s) X * (expPow ρ (T (τc s) X) - expPow ρ (Tb s X)) := by ring
    show lam s ^ 2 * F (τc s) X * expPow ρ (T (τc s) X) -
        lam s ^ 2 * F (τc s) X * expPow ρ (Tb s X) ≤ Λ ^ 2 * Fs * K * (T (τc s) X - Tb s X)
    rw [e]
    have h1 : lam s ^ 2 * F (τc s) X * (expPow ρ (T (τc s) X) - expPow ρ (Tb s X)) ≤
        lam s ^ 2 * F (τc s) X * |expPow ρ (T (τc s) X) - expPow ρ (Tb s X)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hcoef0
    have h2 : lam s ^ 2 * F (τc s) X * |expPow ρ (T (τc s) X) - expPow ρ (Tb s X)| ≤
        Λ ^ 2 * Fs * (K * |T (τc s) X - Tb s X|) :=
      mul_le_mul hcoef hlip (abs_nonneg _) (by positivity)
    have h3 : |T (τc s) X - Tb s X| = T (τc s) X - Tb s X := abs_of_nonneg (by linarith)
    rw [h3] at h2; nlinarith

/-! ### 2. `(R4)` Absorbing-strip fuel trace `hot_strip_trace_chart` -/

/-- Precompiled wrapper around `HotStripTrace.hot_strip_smalltrace` + `HotStrip.reference_initial_ratio`
for `Nin = 2` (equivalent to `HotStripRefInitStated.hotstripv5_referenceinitial_stated` for `m = 0`). -/
private lemma hotstrip_refinit_helper {ν CF cE σ kL kR c0 Cl ρ J k1 k2 : ℝ} (hν0 : 0 < ν)
    (hν1 : ν ≤ 1) (hCF : 0 < CF) (hcE : 0 < cE) (hσ : 0 < σ)
    (hνσ : ν * σ ^ 2 ≤ Real.exp (-1) * cE / 8) (hσc : σ ≤ 1 / 100)
    (hkL : 0 < kL) (hkLR : kL < kR) (hCl : 0 ≤ Cl) (hρ : 1 ≤ ρ) (hJ : 0 < J)
    (hk1 : kL < k1) (hk12 : k1 ≤ k2) (hk2 : k2 < kR)
    (hσd : J + 2 ≤ σ * min (k1 - kL) (kR - k2)) :
    ∃ P₀ β₁ : ℝ, 2 ≤ P₀ ∧ ∀ {s0 s1 : ℝ} {P Pd β e aeff ε I δs Bf f : ℝ → ℝ}
      {F E v yh : ℝ → ℝ → ℝ},
      s0 ≤ s1 →
      ContinuousOn P (Icc s0 s1) → (∀ t ∈ Icc s0 s1, P₀ ≤ P t) →
      (∀ t ∈ Ioc s0 s1, HasDerivAt P (Pd t) t ∧ |Pd t / P t| ≤ Cl * e t) →
      ContinuousOn β (Icc s0 s1) → (∀ t ∈ Icc s0 s1, 0 < β t) →
      (∀ t ∈ Ioc s0 s1, HasDerivAt β (e t * β t) t) →
      ContinuousOn I (Icc s0 s1) → I s0 = 0 → (∀ t ∈ Ioc s0 s1, HasDerivAt I (P t ^ 2) t) →
      (∀ t ∈ Ioc s0 s1, 0 ≤ e t ∧ e t ≤ 1 ∧ |aeff t| ≤ 2 * √(P t) ∧ |ε t| ≤ 1 ∧
        0 ≤ δs t ∧ δs t ≤ 1 ∧ 0 < Bf t) →
      ContinuousOn (Function.uncurry F)
        {p : ℝ × ℝ | p.1 ∈ Icc s0 s1 ∧ stripCut kL c0 (P p.1) ≤ p.2 ∧
          p.2 ≤ stripCut kR c0 (P p.1)} →
      (∀ t ∈ Ioc s0 s1, ∀ x, stripCut kL c0 (P t) < x → x < stripCut kR c0 (P t) →
        DifferentiableAt ℝ (fun s => F s x) t ∧ DifferentiableAt ℝ (F t) x ∧
        DifferentiableAt ℝ (deriv (F t)) x ∧
        deriv (fun s => F s x) t = ν * deriv (deriv (F t)) x - aeff t * x * deriv (F t) x +
          (ε t - E t x * Real.exp (v t x + QBf ρ (Bf t) (yh t x + v t x))) * F t x ∧
        cE * P t ^ 2 ≤ E t x ∧ -δs t ≤ v t x ∧ 0 ≤ 1 + (yh t x + v t x) / (ρ * Bf t)) →
      (∀ t ∈ Icc s0 s1, ∀ x, stripCut kL c0 (P t) ≤ x → x ≤ stripCut kR c0 (P t) →
        0 ≤ F t x ∧ F t x ≤ CF * β t) →
      (∀ x, stripCut kL c0 (P s0) ≤ x → x ≤ stripCut kR c0 (P s0) →
        0 ≤ F s0 x ∧ F s0 x ≤ 2 * f x) →
      (∀ x, 22 ≤ P s0 * (x - 1) → x ≤ 2 → f x ≤ 46 * Real.exp (-(1 / 100 * (P s0 * (x - 1))))) →
      β₁ ≤ β s0 →
      (∀ t ∈ Icc s0 s1, 4 * (CF * β t) ≤ P t ^ 2) →
      (∀ t ∈ Ioc s0 s1, J * |Pd t / P t| ≤ Real.exp (-1) * cE / 4 * P t ^ 2) →
      ∀ t ∈ Icc s0 s1, ∀ x, stripCut k1 c0 (P t) ≤ x → x ≤ stripCut k2 c0 (P t) →
        F t x ≤ P t ^ (-J) := by
  obtain ⟨P₁, hP₁, htrace⟩ := hot_strip_smalltrace hν0 hν1 hCF.le hcE hσ hνσ hkL hkLR hCl hρ hJ
    hk1 hk12 hk2 hσd
  set P₂ : ℝ := max (Real.exp ((22 + |c0|) / kL)) ((2 * kR + |c0| + 1) ^ 2 + 1)
  set β₁ : ℝ := 92 * Real.exp (1 / 100 * c0) / CF
  refine ⟨max P₁ P₂, β₁, le_trans hP₁ (le_max_left _ _), ?_⟩
  intro s0 s1 P Pd β e aeff ε I δs Bf f F E v yh hs01 hPc hPbig hPd hβc hβ0 hβd hIc hI0 hId
    hslow hFc hFpde hFcap hFin hf hβ₁ hβP hJP
  have hPbig1 : ∀ t ∈ Icc s0 s1, P₁ ≤ P t := fun t ht => le_trans (le_max_left _ _) (hPbig t ht)
  have hs0 : s0 ∈ Icc s0 s1 := ⟨le_rfl, hs01⟩
  have hP0big : P₂ ≤ P s0 := le_trans (le_max_right _ _) (hPbig s0 hs0)
  have hPs0 : 0 < P s0 := by linarith only [hP₁, hPbig1 s0 hs0]
  have hP1s0 : 1 ≤ P s0 := by linarith only [hP₁, hPbig1 s0 hs0]
  have hβs0_pos : 0 < β s0 := hβ0 s0 hs0
  have hcutL : 22 + c0 ≤ kL * Real.log (P s0) := by
    have h1 := Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hP0big)
    rw [Real.log_exp, div_le_iff₀ hkL] at h1
    linarith only [h1, le_abs_self c0]
  have hcutR : kR * Real.log (P s0) - c0 ≤ P s0 := by
    have h2 : (2 * kR + |c0| + 1) ^ 2 + 1 ≤ P s0 := (le_max_right _ _).trans hP0big
    have hls : Real.log (P s0) ≤ 2 * √(P s0) := by
      have h1 : Real.log (P s0) = 2 * Real.log (√(P s0)) := by rw [Real.log_sqrt hPs0.le]; ring
      have h2' := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hPs0)
      linarith only [h1, h2']
    have hsP : 2 * kR + |c0| + 1 ≤ √(P s0) := by
      have hnn : 0 ≤ 2 * kR + |c0| + 1 := by linarith only [hkL, hkLR, abs_nonneg c0]
      rw [← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt (by linarith only [h2])
    have hPP : √(P s0) * √(P s0) = P s0 := Real.mul_self_sqrt hPs0.le
    have hsq1 : 1 ≤ √(P s0) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hP1s0
    nlinarith only [hls, hsP, hPP, hsq1, hkL, hkLR, neg_le_abs c0, abs_nonneg c0, Real.sqrt_nonneg (P s0)]
  have hinit : ∀ x, stripCut kL c0 (P s0) ≤ x → x ≤ stripCut kR c0 (P s0) →
      F s0 x ≤ CF * β s0 * (Real.exp (-(σ * stripDL kL c0 (P s0) x)) +
        Real.exp (-(σ * stripDR kR c0 (P s0) x))) + 0 := by
    intro x hx1 hx2
    rw [add_zero]
    obtain ⟨_, hFN⟩ := hFin x hx1 hx2
    have hdL : 0 ≤ stripDL kL c0 (P s0) x := by
      unfold stripDL; unfold stripCut at hx1
      have := (div_le_iff₀ hPs0).mp (show (kL * Real.log (P s0) - c0) / P s0 ≤ x - 1 by linarith only [hx1])
      linarith only [this]
    have hd : P s0 * (x - 1) = stripDL kL c0 (P s0) x + kL * Real.log (P s0) - c0 := by unfold stripDL; ring
    have h22 : 22 ≤ P s0 * (x - 1) := by rw [hd]; linarith only [hdL, hcutL]
    have hx2' : x ≤ 2 := by
      unfold stripCut at hx2
      have : (kR * Real.log (P s0) - c0) / P s0 ≤ 1 := (div_le_one hPs0).mpr hcutR
      linarith only [hx2, this]
    have hratio := reference_initial_ratio (C := 46) (cs := 1 / 100) (N := 2) (K := CF) (β := β s0)
      hPs0 (hf x h22 hx2') hd hσc hdL zero_le_two (mul_pos hCF (hβ0 s0 hs0)) (by norm_num)
    have hPpow : P s0 ^ (-(1 / 100 * kL)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1s0 (by linarith only [hkL])
    have hCFβ : 92 * Real.exp (1 / 100 * c0) ≤ CF * β s0 := by
      have := mul_le_mul_of_nonneg_left hβ₁ hCF.le
      dsimp only [β₁] at this; rwa [mul_div_cancel₀ _ hCF.ne'] at this
    have hR : 46 * 2 * Real.exp (1 / 100 * c0) / (CF * β s0) * P s0 ^ (-(1 / 100 * kL)) ≤ 1 := by
      have h1 : 46 * 2 * Real.exp (1 / 100 * c0) / (CF * β s0) ≤ 1 :=
        (div_le_one (mul_pos hCF (hβ0 s0 hs0))).mpr (by linarith only [hCFβ])
      exact (mul_le_of_le_one_right (by positivity) hPpow).trans h1
    have h1 : 2 * f x ≤ CF * β s0 * Real.exp (-(σ * stripDL kL c0 (P s0) x)) := by
      have := hratio.trans hR
      rwa [div_le_one (by positivity)] at this
    have h3 : CF * β s0 * Real.exp (-(σ * stripDL kL c0 (P s0) x)) ≤
        CF * β s0 * (Real.exp (-(σ * stripDL kL c0 (P s0) x)) +
          Real.exp (-(σ * stripDR kR c0 (P s0) x))) :=
      mul_le_mul_of_nonneg_left (by linarith only [Real.exp_pos (-(σ * stripDR kR c0 (P s0) x))])
        (mul_pos hCF (hβ0 s0 hs0)).le
    linarith only [hFN, h1, h3]
  obtain ⟨-, hprep, -⟩ := htrace hs01 le_rfl hPc hPbig1 hPd hβc hβ0 hβd hIc hI0 hId hslow hFc hFpde
    hFcap hinit hβP
  exact hprep (by positivity) hJP

set_option maxHeartbeats 4000000 in
/-- **Dynamic `(R4)` (Corollary `hotstripv5:referenceinitial` on a chart trajectory)**:
under `200 * (C.Jf + 7) + 1 ≤ C.Kh` and `C.Kh + 200 * (C.Jf + 7) ≤ C.M`, proves
`fullFuel s (cutPoint C.Kh P) ≤ P ^ (-(C.Jf + 5))` on `[s₀, s₁]` (for both `s₀ = s₁` and `s₀ < s₁`). -/
theorem hot_strip_trace_chart {ν : ℝ} {ρ : ℕ} {C : CutsData}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹)
    (hKh : 200 * (C.Jf + 7) + 1 ≤ C.Kh) (hM : C.Kh + 200 * (C.Jf + 7) ≤ C.M)
    (M₀ Ng : PosPoly) {Cbd : ℝ} (hCbd : 0 < Cbd) :
    ∃ βstar : ℝ, 2 ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ s_ext : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s_ext →
        s₀ ≤ s₁ → s₁ ≤ s_ext → y.τ s₀ = 0 → βstar ≤ y.β s₀ →
        ChartGaugeH1On ν ρ C.Kminus C.Kplus M₀ Ng y (Icc s₀ s_ext) s₀ s₁ →
        (∀ τ ∈ Ico 0 τmax, ∀ X : ℝ, 0 ≤ F τ X ∧ F τ X ≤ Cbd) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ stripSet ((y.state s).P ν) C.M,
          |(y.state s).rawZv ν ρ T x| ≤ 1) →
        (∀ x ∈ Ico 0 ((y.state s₀).Xi ρ C.R),
          0 ≤ (y.state s₀).fullFuel ν ρ F x ∧ (y.state s₀).fullFuel ν ρ F x ≤ 2 * profF ν (y.β s₀) x) →
        ∀ s ∈ Icc s₀ s₁,
          (y.state s).fullFuel ν ρ F (cutPoint C.Kh ((y.state s).P ν)) ≤
            ((y.state s).P ν) ^ (-(C.Jf + 5)) := by
  have _ := hpL; have _ := hCbd
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  have hJf0 : 0 ≤ C.Jf := by linarith only [C.hH, C.hJf]
  have hKp : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  set CF : ℝ := max (2 * Cbd / C.Kminus) 1
  have hCF0 : 0 < CF := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hνσ : ν * (1 / 200 : ℝ) ^ 2 ≤ Real.exp (-1) * (1 / 1000) / 8 := by
    have he1 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
    have hinv : (1 / 3 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) he1
    nlinarith only [hν2, hinv]
  have hσd : C.Jf + 5 + 2 ≤ (1 / 200 : ℝ) * min (C.Kh - 1) (C.M - C.Kh) := by
    rw [mul_min_of_nonneg _ _ (by norm_num), le_min_iff]; constructor <;> linarith only [hKh, hM]
  obtain ⟨P₀, β₁, hP₀2, hstrip⟩ := hotstrip_refinit_helper
    (ν := ν) (CF := CF) (cE := 1 / 1000) (σ := 1 / 200) (kL := 1) (kR := C.M)
    (c0 := innerC0) (Cl := 10) (ρ := (ρ : ℝ)) (J := C.Jf + 5) (k1 := C.Kh) (k2 := C.Kh)
    hν0 hν2.le hCF0 (by norm_num) (by norm_num) hνσ (by norm_num) one_pos
    (by linarith only [hKh, hM, hJf0]) (by norm_num) (by linarith only [hρ2]) (by linarith only [hJf0])
    (by linarith only [hKh, hJf0]) le_rfl (by linarith only [hM, hJf0]) hσd
  obtain ⟨βraw, hβraw1, hraw⟩ := DynCold.raw_equations_full hρ
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βAH, hAH⟩ := assembled_hot_hyp canonColdFamily
  obtain ⟨βRB, hRB⟩ := assembled_reference_bound canonColdFamily
  obtain ⟨βFu, _, hFu⟩ := Dyn.V.profF_global_upper
  obtain ⟨βB7, _, hB7⟩ := DynCold.chartB_ge_seven hρ hKp
  obtain ⟨βsm_e, _, hsm_e⟩ := DynCold.posPoly_prod_small Ng (PosPoly.const 1 one_pos) 0 1 zero_le_one
    (κ := pExp ρ) (η := 1 / 4) hp0 (by norm_num)
  obtain ⟨βsm_g, _, hsm_g⟩ := DynCold.posPoly_prod_small Ng M₀ 0 1 zero_le_one
    (κ := pExp ρ - 1) (η := 1 / 4) (by linarith only [hp1]) (by norm_num)
  obtain ⟨β_Xi, hXi_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow ((6 + 2 * |Real.log (C.R / 3)|) / ((1 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ)) 1 hp0)
  obtain ⟨A_M, hA_M⟩ := eventually_atTop.mp
    (eventually_poly_le_exp (C.M + |innerC0| + 1) (1 / 2) 1 (by norm_num))
  set β_Pbig : ℝ := max (max P₀ (4 * CF)) (max (Real.exp 25) (max (Real.exp A_M) (max (8 * (ρ : ℝ) * C.Kplus) (max βFu (Real.exp (30 * (C.Jf + 5)))))))
  set βstar : ℝ := max (max (max β₁ βraw) (max βcf βZ))
    (max (max (max βAH βRB) (max βB7 βsm_e)) (max (max βsm_g β_Xi) β_Pbig))
  have hβstar2 : 2 ≤ βstar := by
    have h1 : P₀ ≤ β_Pbig := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : β_Pbig ≤ βstar := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    exact hP₀2.trans (h1.trans h2)
  refine ⟨βstar, hβstar2, fun F₀ T₀ F T τmax y s₀ s₁ s_ext hctx hs01 hs1e hτ0 hβs₀ hH1 hFcap hv1 hinit => ?_⟩
  -- Helper: `β` lower bounds along `[s₀, s₁]`
  have hβ_mono : ∀ s ∈ Icc s₀ s₁, y.β s₀ ≤ y.β s := by
    rcases hs01.eq_or_lt with rfl | hlt
    · intro s hs; rw [le_antisymm hs.2 hs.1]
    · exact DynCold.beta_mono (chartCtx_toDynCold_sub hctx hlt hs1e) (by linarith only [hβstar2, hβs₀])
        (fun s hs => (hH1 s hs).2.2.1)
  have hβge : ∀ s ∈ Icc s₀ s₁, βstar ≤ y.β s := fun s hs => hβs₀.trans (hβ_mono s hs)
  -- Core argument on any subinterval `[s₀, s_end]` where either `s_end = s₀` or `s₀ < s_end < s₁`
  have hcore : ∀ s_end ∈ Icc s₀ s₁, (s_end = s₀ ∨ s_end < s₁) →
      ∀ s ∈ Icc s₀ s_end,
        (y.state s).fullFuel ν ρ F (cutPoint C.Kh ((y.state s).P ν)) ≤
          ((y.state s).P ν) ^ (-(C.Jf + 5)) := by
    intro s_end hs_end hcase
    have hs_sub : Icc s₀ s_end ⊆ Icc s₀ s₁ := Icc_subset_Icc_right hs_end.2
    have hCF_on : ∀ t ∈ Icc s₀ s_end, ColdFacts canonK canonK' ν 7 (y.β t) := fun t ht =>
      hcf (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans
        (hβge t (hs_sub ht))) ν hνI
    have hβ_Pbig_on : ∀ t ∈ Icc s₀ s_end, β_Pbig ≤ y.β t := fun t ht =>
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans (hβge t (hs_sub ht))
    have hP_ge_P0 : ∀ t ∈ Icc s₀ s_end, P₀ ≤ (y.state t).P ν := fun t ht =>
      (le_trans (le_max_left _ _) (le_max_left _ _)).trans ((hβ_Pbig_on t ht).trans (hCF_on t ht).hPβ)
    have hPc : ContinuousOn (fun t => (y.state t).P ν) (Icc s₀ s_end) := fun t ht => by
      obtain ⟨_, hdP, _⟩ := (hCF_on t ht).hdP
      exact ContinuousAt.comp_continuousWithinAt (g := fun b => Pstar (famA canonK canonK' ν b))
        hdP.continuousAt (hctx.cont_β.mono (Icc_subset_Icc_right (hs_end.2.trans hs1e)) t ht)
    have hβc : ContinuousOn y.β (Icc s₀ s_end) := hctx.cont_β.mono (Icc_subset_Icc_right (hs_end.2.trans hs1e))
    have hβ0_on : ∀ t ∈ Icc s₀ s_end, 0 < y.β t := fun t ht =>
      lt_of_lt_of_le (by norm_num) (hβstar2.trans (hβge t (hs_sub ht)))
    -- Derivative helper on `Ioc s₀ s_end` (vacuous if `s_end = s₀`, inside `Ioo s₀ s₁` if `s_end < s₁`)
    have hIoc_sub : Ioc s₀ s_end ⊆ Ioo s₀ s₁ := by
      intro t ht
      rcases hcase with rfl | hlt
      · exact absurd (lt_of_lt_of_le ht.1 ht.2) (lt_irrefl _)
      · exact ⟨ht.1, lt_of_le_of_lt ht.2 hlt⟩
    have hIoc_ext : Ioc s₀ s_end ⊆ Ioo s₀ s_ext := fun t ht =>
      ⟨(hIoc_sub ht).1, lt_of_lt_of_le (hIoc_sub ht).2 hs1e⟩
    have hIc : ContinuousOn (fun t => ∫ σ in s₀..t, (y.state σ).P ν ^ 2) (Icc s₀ s_end) := by
      have hsq : ContinuousOn (fun σ => (y.state σ).P ν ^ 2) (Icc s₀ s_end) := hPc.pow 2
      have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := s₀) (b := s_end)
        (by rw [uIcc_of_le hs_end.1]; exact hsq.integrableOn_Icc)
      rwa [uIcc_of_le hs_end.1] at h1
    have hPd : ∀ t ∈ Ioc s₀ s_end,
        HasDerivAt (fun σ => (y.state σ).P ν) (deriv (fun b => refP ν b) (y.β t) * ((y.state t).speedE ν ρ * y.β t)) t ∧
        |(deriv (fun b => refP ν b) (y.β t) * ((y.state t).speedE ν ρ * y.β t)) / (y.state t).P ν| ≤
          10 * (y.state t).speedE ν ρ := by
      intro t ht
      have htI := Ioc_subset_Icc_self ht
      have hFc := hCF_on t htI
      obtain ⟨P', hP', hP'b⟩ := hFc.hdP
      have hdβ : HasDerivAt y.β ((y.state t).speedE ν ρ * y.β t) t := by
        have h := (hctx.deriv_β t (Ioo_subset_Icc_self (hIoc_ext ht))).hasDerivAt
          (Icc_mem_nhds (hIoc_ext ht).1 (hIoc_ext ht).2)
        rwa [show (y.state t).phiBeta ν ρ = (y.state t).speedE ν ρ * y.β t from mul_comm _ _] at h
      have hP'eq : deriv (fun b => refP ν b) (y.β t) = P' := hP'.deriv
      have hcomp : HasDerivAt (fun σ => (y.state σ).P ν) (P' * ((y.state t).speedE ν ρ * y.β t)) t :=
        HasDerivAt.comp (h₂ := fun b => refP ν b) t hP' hdβ
      rw [hP'eq]
      refine ⟨hcomp, ?_⟩
      have hP0 : 0 < (y.state t).P ν := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) hFc.hPb
      have he0 : 0 ≤ (y.state t).speedE ν ρ := (hH1 t (hs_sub htI)).2.2.1
      have h1 : |P' * ((y.state t).speedE ν ρ * y.β t)| = |y.β t * P'| * (y.state t).speedE ν ρ := by
        rw [show P' * ((y.state t).speedE ν ρ * y.β t) = (y.β t * P') * (y.state t).speedE ν ρ by ring,
          abs_mul, abs_of_nonneg he0]
      rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0, h1]
      have hP'b' : |y.β t * P'| ≤ 3 * (y.state t).P ν := hP'b
      have h2 := mul_le_mul_of_nonneg_right hP'b' he0
      nlinarith only [h2, hP0, he0]
    have hβd : ∀ t ∈ Ioc s₀ s_end, HasDerivAt y.β ((y.state t).speedE ν ρ * y.β t) t := fun t ht => by
      have h := (hctx.deriv_β t (Ioo_subset_Icc_self (hIoc_ext ht))).hasDerivAt
        (Icc_mem_nhds (hIoc_ext ht).1 (hIoc_ext ht).2)
      rwa [show (y.state t).phiBeta ν ρ = (y.state t).speedE ν ρ * y.β t from mul_comm _ _] at h
    have hId : ∀ t ∈ Ioc s₀ s_end,
        HasDerivAt (fun σ => ∫ u in s₀..σ, (y.state u).P ν ^ 2) ((y.state t).P ν ^ 2) t := by
      intro t ht
      have hts := hIoc_sub ht
      have hlt : s₀ < s₁ := lt_trans hts.1 hts.2
      have hP_cont_all : ContinuousOn (fun σ => (y.state σ).P ν ^ 2) (Icc s₀ s₁) := by
        refine (ContinuousOn.pow (n := 2) fun σ hσ => ?_)
        have hFc := hcf (y.β σ) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans
          (hβge σ hσ)) ν hνI
        obtain ⟨_, hdP, _⟩ := hFc.hdP
        exact ContinuousAt.comp_continuousWithinAt (g := fun b => Pstar (famA canonK canonK' ν b))
          hdP.continuousAt (hctx.cont_β.mono (Icc_subset_Icc_right hs1e) σ hσ)
      have hint : IntervalIntegrable (fun u => (y.state u).P ν ^ 2) volume s₀ t :=
        (hP_cont_all.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right (ht.2.trans hs_end.2))).intervalIntegrable
      have hmeas : StronglyMeasurableAtFilter (fun u => (y.state u).P ν ^ 2) (𝓝 t) volume :=
        ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo (hP_cont_all.mono Ioo_subset_Icc_self) t hts
      exact intervalIntegral.integral_hasDerivAt_right hint hmeas
        (hP_cont_all.continuousAt (Icc_mem_nhds hts.1 hts.2))
    -- Smallness on `Ioc s₀ s_end`
    have hslow : ∀ t ∈ Ioc s₀ s_end,
        0 ≤ (y.state t).speedE ν ρ ∧ (y.state t).speedE ν ρ ≤ 1 ∧
        |y.aEff ν t| ≤ 2 * √((y.state t).P ν) ∧ |(y.state t).eps ν ρ| ≤ 1 ∧
        0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧ 0 < (y.state t).B ρ := by
      intro t ht
      have htI := Ioc_subset_Icc_self ht
      have hts := hIoc_sub ht
      have hlt : s₀ < s₁ := lt_trans hts.1 hts.2
      have hH := hH1 t (hs_sub htI)
      have hFc := hCF_on t htI
      have hβt := hβge t (hs_sub htI)
      have ha50 : (50000 : ℝ) ≤ refA ν (y.β t) := hFc.ha
      have ha1 : 1 ≤ refA ν (y.β t) := by linarith only [ha50]
      have hP0 : 0 < (y.state t).P ν := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) hFc.hPb
      have he_le : (y.state t).speedE ν ρ ≤ 1 / 4 := by
        have h1 := hsm_e (y.β t) ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hβt) (refA ν (y.β t)) ha1 hFc.halog
        simp only [PosPoly.eval_const, mul_one, pow_zero] at h1
        exact hH.2.2.2.1.trans h1
      have hbg_le : |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ s_ext) t| ≤ 1 / 4 := by
        have h1 := hsm_g (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hβt) (refA ν (y.β t)) ha1 hFc.halog
        simp only [pow_zero, mul_one] at h1
        have heq : Ng.eval (refA ν (y.β t)) * M₀.eval (refA ν (y.β t)) * (y.β t) ^ (-(pExp ρ - 1)) =
            Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := by
          unfold deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
        rw [heq] at h1; exact hH.2.2.2.2.trans h1
      have hc_eq := (chartGaugeH1On_restrict hctx.contDiff_h hlt hs1e hH1).2 t hts
      have hc_le : |y.cVel ν t| ≤ 1 / 4 := by
        rw [← hc_eq]; linarith only [hbg_le, abs_nonneg (y.state t).b, abs_nonneg (y.h t)]
      have hmu_pos : 0 < refMu ν (y.β t) := hFc.hmu
      have hμ_le : refMu ν (y.β t) ≤ 1 / 4 := by
        have h1 : refMu ν (y.β t) * (y.state t).P ν ≤
            16 * Real.exp 7 * (refA ν (y.β t)) ^ 3 * (y.β t) ^ (1 - 1 / ν) := hFc.hmuP
        have hβ1 : 1 ≤ y.β t := by linarith only [hFc.hβ]
        have hbr : (y.β t) ^ (1 - 1 / ν) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by have : 1 ≤ 1 / ν := (one_le_div hν0).mpr hν2.le; linarith only [this])
        have ha3 : 16 * Real.exp 7 * (refA ν (y.β t)) ^ 3 ≤ (1 / 4) * (y.state t).P ν := by
          have hexpP : Real.exp (refA ν (y.β t) / 2) ≤ (y.state t).P ν := hFc.hexpP
          have hP5 : (refA ν (y.β t) / 2) ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp (refA ν (y.β t) / 2) :=
            Real.pow_div_factorial_le_exp _ (by linarith only [ha1]) 5
          norm_num [Nat.factorial] at hP5
          have he7 : Real.exp 7 < 3 ^ 7 := by
            have h3 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
            rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            exact pow_lt_pow_left₀ h3 (Real.exp_pos 1).le (by norm_num)
          have ha3nn : 0 ≤ (refA ν (y.β t)) ^ 3 := pow_nonneg (by linarith only [ha1]) 3
          have hpow5 : (refA ν (y.β t) / 2) ^ 5 = (refA ν (y.β t)) ^ 2 / 32 * (refA ν (y.β t)) ^ 3 := by ring
          have ha2ge : (50000 : ℝ) ^ 2 ≤ (refA ν (y.β t)) ^ 2 := by nlinarith only [ha50]
          nlinarith only [ha2ge, hexpP, hP5, he7, ha3nn, hpow5]
        have h2 : refMu ν (y.β t) * (y.state t).P ν ≤ 16 * Real.exp 7 * (refA ν (y.β t)) ^ 3 :=
          h1.trans (mul_le_of_le_one_right (by positivity) hbr)
        nlinarith only [h2, ha3, hP0]
      have hε_le : |(y.state t).eps ν ρ| ≤ 1 := by
        have hb1 : |y.h t| ≤ 1 / 4 := by linarith only [hbg_le, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)]
        have hexp2 : Real.exp (2 * y.h t) ≤ 2 := by
          have h1 : 2 * y.h t ≤ 1 / 2 := by linarith only [(abs_le.mp hb1).2]
          exact (Real.exp_le_exp.mpr h1).trans exp_half_lt_two.le
        have hnn : 0 ≤ (y.state t).eps ν ρ := add_nonneg hH.2.2.1 (mul_nonneg (Real.exp_pos _).le hmu_pos.le)
        rw [abs_of_nonneg hnn]
        show (y.state t).speedE ν ρ + Real.exp (2 * y.h t) * refMu ν (y.β t) ≤ 1
        nlinarith only [he_le, hexp2, hμ_le, hmu_pos]
      have haeff_le : |y.aEff ν t| ≤ 2 * √((y.state t).P ν) := by
        have hP4 : (refA ν (y.β t)) ^ 4 / 384 ≤ (y.state t).P ν := Pstar_ge_pow4 ha1
        have ha2P : (refA ν (y.β t)) ^ 2 ≤ (y.state t).P ν := by
          have hpow4 : (refA ν (y.β t)) ^ 4 = (refA ν (y.β t)) ^ 2 * (refA ν (y.β t)) ^ 2 := by ring
          have ha2ge : 384 ≤ (refA ν (y.β t)) ^ 2 := by nlinarith only [ha50]
          nlinarith only [hP4, hpow4, ha2ge, sq_nonneg (refA ν (y.β t))]
        have ha_le_sq : refA ν (y.β t) ≤ √((y.state t).P ν) :=
          (Real.le_sqrt (by linarith only [ha1]) hP0.le).mpr ha2P
        have h1 : |refA ν (y.β t) + y.cVel ν t| ≤ refA ν (y.β t) + 1 / 4 :=
          (abs_add_le _ _).trans (by rw [abs_of_pos (by linarith only [ha1])]; linarith only [hc_le])
        show |refA ν (y.β t) + y.cVel ν t| ≤ 2 * √((y.state t).P ν)
        linarith only [h1, ha_le_sq, ha1]
      have hB0 : 0 < (y.state t).B ρ := Real.rpow_pos_of_pos
        (div_pos (hβ0_on t htI) (mul_pos hρ0 (hctx.K_pos t ⟨htI.1, htI.2.trans (hs_end.2.trans hs1e)⟩))) _
      exact ⟨hH.2.2.1, by linarith only [he_le], haeff_le, hε_le, zero_le_one, le_rfl, hB0⟩
    -- Continuity of `(t, x) ↦ fullFuel t x` on `[s₀, s_end] × ℝ`
    have hFc_cont : ContinuousOn (Function.uncurry fun t x => (y.state t).fullFuel ν ρ F x)
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s_end ∧ stripCut 1 innerC0 ((y.state p.1).P ν) ≤ p.2 ∧
          p.2 ≤ stripCut C.M innerC0 ((y.state p.1).P ν)} := by
      have hsubI : Icc s₀ s_end ⊆ Icc s₀ s_ext := Icc_subset_Icc_right (hs_end.2.trans hs1e)
      have hq_c : ContinuousOn (fun t => (y.state t).q * ν) (Icc s₀ s_end) :=
        ((hctx.cont_β.mono hsubI).div (hctx.cont_K.mono hsubI)
          (fun t ht => (hctx.K_pos t (hsubI ht)).ne')).mul continuousOn_const
      have hlam_c : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ s_end) := by
        have hW_c : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ s_end) := by
          unfold calW
          have hlog1 : ContinuousOn (fun t => Real.log (y.β t)) (Icc s₀ s_end) :=
            (hctx.cont_β.mono hsubI).log (fun t ht => (hβ0_on t ht).ne')
          refine (continuousOn_const.mul hlog1).add (continuousOn_const.mul (hlog1.log fun t ht => ?_))
          exact (Real.log_pos (hctx.β_gt_one t (hsubI ht))).ne'
        have hB_c : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ s_end) := by
          unfold ChartState.B chartB
          exact ((hctx.cont_β.mono hsubI).div (continuousOn_const.mul (hctx.cont_K.mono hsubI))
            (fun t ht => (mul_pos hρ0 (hctx.K_pos t (hsubI ht))).ne')).rpow_const
            (fun t ht => Or.inl (div_pos (hβ0_on t ht) (mul_pos hρ0 (hctx.K_pos t (hsubI ht)))).ne')
        exact Real.continuous_exp.comp_continuousOn (((hW_c.sub hB_c).div_const 2).add (hctx.cont_h.mono hsubI))
      set D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Icc s₀ s_end ∧ stripCut 1 innerC0 ((y.state p.1).P ν) ≤ p.2 ∧
        p.2 ≤ stripCut C.M innerC0 ((y.state p.1).P ν)}
      have hmap : ContinuousOn (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2)) D :=
        ((hctx.cont_τ.mono hsubI).comp (continuousOn_fst (s := D)) (fun _ hp => hp.1)).prodMk
          ((hlam_c.comp (continuousOn_fst (s := D)) (fun _ hp => hp.1)).mul continuousOn_snd)
      have hF_comp : ContinuousOn (fun p : ℝ × ℝ => F (y.τ p.1) ((y.state p.1).lam ρ * p.2)) D :=
        hctx.sol.cont_F.comp hmap fun p hp => ⟨hctx.τ_mem p.1 (hsubI hp.1), mem_univ _⟩
      exact (hq_c.comp (continuousOn_fst (s := D)) (fun _ hp => hp.1)).mul hF_comp
    -- Apply `hotstrip_refinit_helper`
    have hJP : ∀ t ∈ Ioc s₀ s_end,
        (C.Jf + 5) * |(deriv (fun b => refP ν b) (y.β t) * ((y.state t).speedE ν ρ * y.β t)) / (y.state t).P ν| ≤
          Real.exp (-1) * (1 / 1000) / 4 * (y.state t).P ν ^ 2 := by
      intro t ht
      have h1 := (hPd t ht).2
      have he1 : (y.state t).speedE ν ρ ≤ 1 := (hslow t ht).2.1
      have hFc := hCF_on t (Ioc_subset_Icc_self ht)
      have hP_big : Real.exp (30 * (C.Jf + 5)) ≤ (y.state t).P ν :=
        ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))).trans
          (hβ_Pbig_on t (Ioc_subset_Icc_self ht))).trans hFc.hPβ
      have hP_ge : 30 * (C.Jf + 5) ≤ (y.state t).P ν :=
        (by linarith only [Real.add_one_le_exp (30 * (C.Jf + 5))] : 30 * (C.Jf + 5) ≤ Real.exp (30 * (C.Jf + 5))).trans hP_big
      have hP8 : (10 : ℝ) ^ 8 ≤ (y.state t).P ν := hFc.hPb
      have heinv : (1 / 3 : ℝ) < Real.exp (-1) := by
        rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9])
      have h2 : (C.Jf + 5) * |(deriv (fun b => refP ν b) (y.β t) * ((y.state t).speedE ν ρ * y.β t)) / (y.state t).P ν| ≤
          10 * (C.Jf + 5) := by
        have h1' : |(deriv (fun b => refP ν b) (y.β t) * ((y.state t).speedE ν ρ * y.β t)) / (y.state t).P ν| ≤ 10 :=
          h1.trans (by linarith only [he1])
        have := mul_le_mul_of_nonneg_left h1' (by linarith only [hJf0] : 0 ≤ C.Jf + 5)
        linarith only [this]
      nlinarith only [h2, hP_ge, hP8, heinv, hJf0]
    have hres := hstrip (s0 := s₀) (s1 := s_end)
      (P := fun t => (y.state t).P ν)
      (Pd := fun t => deriv (fun b => refP ν b) (y.β t) * ((y.state t).speedE ν ρ * y.β t))
      (β := y.β) (e := fun t => (y.state t).speedE ν ρ)
      (aeff := y.aEff ν) (ε := fun t => (y.state t).eps ν ρ)
      (I := fun t => ∫ σ in s₀..t, (y.state σ).P ν ^ 2)
      (δs := fun _ => 1) (Bf := fun t => (y.state t).B ρ)
      (f := profF ν (y.β s₀))
      (F := fun t x => (y.state t).fullFuel ν ρ F x)
      (E := fun t x => profEvalE ν (y.β t) x)
      (v := fun t x => (y.state t).rawZv ν ρ T x)
      (yh := fun t x => (y.state t).yh ν x)
      hs_end.1 hPc hP_ge_P0 hPd hβc hβ0_on hβd hIc intervalIntegral.integral_same hId hslow hFc_cont
      -- PDE + lower bound on `E` + `-1 ≤ v` + `0 ≤ 1 + (yh + v)/(ρ B)` on `Ioc s₀ s_end`
      (fun t ht x hx1 hx2 => by
        have htI := Ioc_subset_Icc_self ht
        have hts := hIoc_sub ht
        have hlt : s₀ < s₁ := lt_trans hts.1 hts.2
        have hFc := hCF_on t htI
        have hβt := hβge t (hs_sub htI)
        have hK0 := hctx.K_pos t (Ioo_subset_Icc_self (hIoc_ext ht))
        have hτpos := (chartCtx_tau_pos_Ioc hctx hlt hs1e hτ0 t ⟨hts.1, hts.2.le⟩).1
        have hBW : 2 * calWdot (y.β t) ≤ pExp ρ * chartB ρ (y.β t) (y.K t) := by
          have h8 : 8 * (ρ : ℝ) * C.Kplus ≤ y.β t :=
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))).trans
              (hβ_Pbig_on t htI)
          have he1 : Real.exp 1 ≤ y.β t :=
            (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 25)).trans
              ((le_trans (le_max_left _ _) (le_max_right _ _)).trans (hβ_Pbig_on t htI))
          exact DynCold.two_calWdot_le hρ he1 hK0 (hH1 t (hs_sub htI)).2.1 h8
        obtain ⟨Φx, Φxx, hΦx, hΦxx, hΦs⟩ := (hraw ν hνI (chartCtx_toDynCold_sub hctx hlt hs1e) t hts
          ((le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hβt)
          hK0 hτpos hBW x).1
        have hd1 : deriv ((y.state t).fullFuel ν ρ F) =ᶠ[𝓝 x] Φx := hΦx.mono fun z hz => hz.deriv
        have hΦxx' := hΦxx.congr_of_eventuallyEq hd1
        have hΦx0 := hΦx.self_of_nhds
        -- `x ∈ stripSet P C.M` and `1 ≤ x ≤ 2`
        have hP0 : 0 < (y.state t).P ν := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) hFc.hPb
        have hlogP_ge25 : 25 ≤ Real.log ((y.state t).P ν) := by
          have h1 : Real.exp 25 ≤ y.β t := (le_trans (le_max_left _ _) (le_max_right _ _)).trans (hβ_Pbig_on t htI)
          have hl := Real.log_le_log (Real.exp_pos 25) (h1.trans hFc.hPβ)
          rwa [Real.log_exp] at hl
        have hx_strip : x ∈ stripSet ((y.state t).P ν) C.M := by
          have h1 : stripCut 1 innerC0 ((y.state t).P ν) = cutPoint 1 ((y.state t).P ν) := rfl
          have h2 : stripCut C.M innerC0 ((y.state t).P ν) = cutPoint C.M ((y.state t).P ν) := rfl
          rw [h1] at hx1; rw [h2] at hx2
          have hx1_ge1 : 1 ≤ x := by
            unfold cutPoint at hx1
            have hnum : 0 ≤ 1 * Real.log ((y.state t).P ν) - innerC0 := by linarith only [hlogP_ge25, innerC0_bounds.2]
            linarith only [hx1, div_nonneg hnum hP0.le]
          refine ⟨by linarith only [hx1_ge1], ?_⟩
          rw [abs_le]
          have heta1 : 1 * Real.log ((y.state t).P ν) ≤ etaCoord ((y.state t).P ν) x := by
            unfold etaCoord; unfold cutPoint at hx1
            have := (div_le_iff₀ hP0).mp (show (1 * Real.log ((y.state t).P ν) - innerC0) / (y.state t).P ν ≤ x - 1 by linarith only [hx1])
            linarith only [this]
          have heta2 : etaCoord ((y.state t).P ν) x ≤ C.M * Real.log ((y.state t).P ν) := by
            unfold etaCoord; unfold cutPoint at hx2
            have := (le_div_iff₀ hP0).mp (show x - 1 ≤ (C.M * Real.log ((y.state t).P ν) - innerC0) / (y.state t).P ν by linarith only [hx2])
            linarith only [this]
          exact ⟨by nlinarith only [heta1, hlogP_ge25, C.hM_pos], heta2⟩
        have hx_le2 : x ≤ 2 := by
          unfold stripCut at hx2
          have ha_ge : A_M ≤ refA ν (y.β t) := by
            have h1 : Real.exp A_M ≤ y.β t :=
              (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans (hβ_Pbig_on t htI)
            have hl := Real.log_le_log (Real.exp_pos A_M) h1; rw [Real.log_exp] at hl
            exact hl.trans hFc.hloga
          have hbig := hA_M (refA ν (y.β t)) ha_ge
          have hexpP : Real.exp (1 / 2 * refA ν (y.β t)) ≤ (y.state t).P ν := by
            rw [show (1 / 2 : ℝ) * refA ν (y.β t) = refA ν (y.β t) / 2 by ring]; exact hFc.hexpP
          have hnum : C.M * Real.log ((y.state t).P ν) - innerC0 ≤ (y.state t).P ν := by
            have h1 : C.M * Real.log ((y.state t).P ν) ≤ C.M * refA ν (y.β t) :=
              mul_le_mul_of_nonneg_left hFc.hlogP C.hM_pos.le
            have ha50 : (50000 : ℝ) ≤ refA ν (y.β t) := hFc.ha
            have ha1 : 1 ≤ refA ν (y.β t) := by linarith only [ha50]
            have h2 : C.M * Real.log ((y.state t).P ν) - innerC0 ≤
                (C.M + |innerC0| + 1) * (refA ν (y.β t) + 1) ^ 1 := by
              rw [pow_one]; nlinarith only [h1, neg_le_abs innerC0, abs_nonneg innerC0, ha1, C.hM_pos]
            exact h2.trans (hbig.trans hexpP)
          have hdiv : (C.M * Real.log ((y.state t).P ν) - innerC0) / (y.state t).P ν ≤ 1 := by
            rw [div_le_one hP0]; exact hnum
          linarith only [hx2, hdiv]
        -- `E t x ≥ (1/1000) * P^2` from `assembled_hot_hyp` `(H3a)`
        have hE_low : (1 / 1000 : ℝ) * (y.state t).P ν ^ 2 ≤ profEvalE ν (y.β t) x := by
          obtain ⟨hy, hG⟩ := hZ (y.β t)
            ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβt) ν hνI
          obtain ⟨ξm, _, _, ⟨_, hPm_lo, _⟩, hH3a, _, _, _⟩ := hAH (y.β t)
            ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hβt)
            ν hνI _ hy hG
          set Pm := asmP canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) ξm
          have hPm_lo' : 99 / 100 * (y.state t).P ν ≤ Pm := hPm_lo
          have hx1_ge1 : 1 ≤ x := by
            unfold stripCut at hx1
            have hnum : 0 ≤ 1 * Real.log ((y.state t).P ν) - innerC0 := by linarith only [hlogP_ge25, innerC0_bounds.2]
            linarith only [hx1, div_nonneg hnum hP0.le]
          have h20 : 20 ≤ innerC0 + Pm * (x - 1) := by
            unfold stripCut at hx1
            have hPx : Real.log ((y.state t).P ν) - innerC0 ≤ (y.state t).P ν * (x - 1) := by
              have := (div_le_iff₀ hP0).mp (show (1 * Real.log ((y.state t).P ν) - innerC0) / (y.state t).P ν ≤ x - 1 by linarith only [hx1])
              linarith only [this]
            have hPm_x : 99 / 100 * ((y.state t).P ν * (x - 1)) ≤ Pm * (x - 1) := by
              have := mul_le_mul_of_nonneg_right hPm_lo' (by linarith only [hx1_ge1] : 0 ≤ x - 1); linarith only [this]
            linarith only [hPx, hPm_x, hlogP_ge25, innerC0_bounds.1, innerC0_bounds.2]
          have h3a := hH3a x h20 hx_le2
          have hf_nn : 0 ≤ asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x := by
            have hβFu : βFu ≤ y.β t :=
              (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
                (le_trans (le_max_right _ _) (le_max_right _ _))))).trans (hβ_Pbig_on t htI)
            have h1 := ((hFu ν hνI (y.β t) hβFu).1 x (by linarith only [hx1_ge1])).1.le
            have hfeq : profF ν (y.β t) x = asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x := by
              show asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) |x| = _
              rw [abs_of_nonneg (by linarith only [hx1_ge1])]
            rwa [hfeq] at h1
          have hPm_pos : 0 < Pm := by linarith only [hPm_lo', hP0]
          have h1mf : 1 - asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x ≤ 1 := by
            linarith only [hf_nn]
          have hE_eq : Real.exp (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x) =
              profEvalE ν (y.β t) x := by
            unfold profEvalE profW; congr 2; rw [abs_of_nonneg (by linarith only [hx1_ge1])]
          rw [hE_eq] at h3a
          have hE_ge : (1 / 400 : ℝ) * (ν * Pm ^ 2) ≤ profEvalE ν (y.β t) x := by
            have h1 : (1 / 400 : ℝ) ≤ profEvalE ν (y.β t) x / (ν * Pm ^ 2) :=
              h3a.trans (mul_le_of_le_one_right (div_nonneg (Real.exp_pos _).le (by positivity)) h1mf)
            rwa [le_div_iff₀ (by positivity)] at h1
          have hsq : (99 / 100 : ℝ) ^ 2 * (y.state t).P ν ^ 2 ≤ Pm ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hPm_lo' 2; linarith only [this]
          nlinarith only [hE_ge, hsq, hν1, sq_nonneg ((y.state t).P ν)]
        -- Physical positivity `0 ≤ 1 + (yh + v) / (ρ B)` from `T ≥ 0`
        have hphys : 0 ≤ 1 + ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x) / ((ρ : ℝ) * (y.state t).B ρ) := by
          have hTnn : 0 ≤ T (y.τ t) ((y.state t).lam ρ * x) :=
            hctx.nonneg_T _ (hctx.τ_mem t (Ioo_subset_Icc_self (hIoc_ext ht))) _
          have hq0 : 0 < (y.state t).q := div_pos (hβ0_on t htI) hK0
          have hqΘ : (y.state t).q * (y.state t).Theta ρ = (ρ : ℝ) * (y.state t).B ρ := by
            obtain ⟨hTh0, h2, h3⟩ := DynCold.theta_facts hρ (hβ0_on t htI) hK0
            show (y.β t / y.K t) * ((y.β t / ((ρ : ℝ) * y.K t)) ^ (1 / ((ρ : ℝ) - 1))) =
              (ρ : ℝ) * chartB ρ (y.β t) (y.K t)
            rw [h2, mul_assoc, ← Real.rpow_add_one hTh0.ne', sub_add_cancel, h3]
          have hsum : (ρ : ℝ) * (y.state t).B ρ + ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x) =
              (y.state t).q * T (y.τ t) ((y.state t).lam ρ * x) := by
            have hvdef : (y.state t).rawZv ν ρ T x =
                (y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) - (y.state t).yh ν x := by
              unfold ChartState.rawZv ChartState.yh ChartState.Wh; dsimp only [ChartTraj.state]; ring
            linarith only [hvdef, hqΘ]
          have hρB0 : 0 < (ρ : ℝ) * (y.state t).B ρ := mul_pos hρ0 (hslow t ht).2.2.2.2.2.2
          have hfrac : 1 + ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x) / ((ρ : ℝ) * (y.state t).B ρ) =
              ((ρ : ℝ) * (y.state t).B ρ + ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) /
                ((ρ : ℝ) * (y.state t).B ρ) := one_add_div hρB0.ne'
          rw [hfrac, hsum]
          exact div_nonneg (mul_nonneg hq0.le hTnn) hρB0.le
        refine ⟨hΦs.differentiableAt, hΦx0.differentiableAt, hΦxx'.differentiableAt, ?_, hE_low,
          by linarith only [(abs_le.mp (hv1 t (hs_sub htI) x hx_strip)).1], hphys⟩
        rw [hΦs.deriv, hΦxx'.deriv, hΦx0.deriv]
        have hEeq : Real.exp (refW canonK canonK' ν (y.β t) x) = profEvalE ν (y.β t) x := rfl
        have hyheq : refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t = (y.state t).yh ν x := by
          show profW ν (y.β t) x - calW (y.β t) - 2 * y.h t = profW ν (y.β t) x - (calW (y.β t) + 2 * y.h t); ring
        have hrexp : rawExp ρ (chartB ρ (y.β t) (y.K t)) ((y.state t).yh ν x) ((y.state t).rawZv ν ρ T x) =
            Real.exp ((y.state t).rawZv ν ρ T x + QBf (ρ : ℝ) ((y.state t).B ρ)
              ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) := rfl
        rw [hEeq, hyheq, hrexp]; rfl)
      -- Fuel cap `0 ≤ fullFuel ≤ CF * β`
      (fun t ht x _ _ => by
        have hH := hH1 t (hs_sub ht)
        have hF := hFcap (y.τ t) (hctx.τ_mem t ⟨ht.1, ht.2.trans (hs_end.2.trans hs1e)⟩) ((y.state t).lam ρ * x)
        have hq0 : 0 < (y.state t).q := div_pos (hβ0_on t ht) (hctx.K_pos t ⟨ht.1, ht.2.trans (hs_end.2.trans hs1e)⟩)
        refine ⟨mul_nonneg (mul_nonneg hq0.le hν0.le) hF.1, ?_⟩
        show (y.β t / y.K t) * ν * F (y.τ t) ((y.state t).lam ρ * x) ≤ CF * y.β t
        have hKm2 : 0 < C.Kminus / 2 := by linarith only [C.hKminus_pos]
        have h1 : y.β t / y.K t ≤ y.β t / (C.Kminus / 2) :=
          div_le_div_of_nonneg_left (hβ0_on t ht).le hKm2 hH.1
        have h2 : (y.β t / y.K t) * ν * F (y.τ t) ((y.state t).lam ρ * x) ≤ (y.β t / (C.Kminus / 2)) * 1 * Cbd :=
          mul_le_mul (mul_le_mul h1 hν2.le hν0.le (div_nonneg (hβ0_on t ht).le hKm2.le)) hF.2 hF.1
            (mul_nonneg (div_nonneg (hβ0_on t ht).le hKm2.le) zero_le_one)
        have h3 : (y.β t / (C.Kminus / 2)) * 1 * Cbd = (2 * Cbd / C.Kminus) * y.β t := by ring
        have h4 : 2 * Cbd / C.Kminus ≤ CF := le_max_left _ _
        nlinarith only [h2, h3, h4, hβ0_on t ht])
      -- Initial fuel domination `0 ≤ fullFuel s₀ ≤ 2 * profF` on `[stripCut 1, stripCut M]`
      (fun x hx1 hx2 => by
        have hs0I : s₀ ∈ Icc s₀ s_end := left_mem_Icc.mpr hs_end.1
        have hFc := hCF_on s₀ hs0I
        have hP0 : 0 < (y.state s₀).P ν := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) hFc.hPb
        have hlogP_ge25 : 25 ≤ Real.log ((y.state s₀).P ν) := by
          have h1 : Real.exp 25 ≤ y.β s₀ := (le_trans (le_max_left _ _) (le_max_right _ _)).trans (hβ_Pbig_on s₀ hs0I)
          have hl := Real.log_le_log (Real.exp_pos 25) (h1.trans hFc.hPβ); rwa [Real.log_exp] at hl
        have hx0 : 0 ≤ x := by
          unfold stripCut at hx1
          have hnum : 0 ≤ 1 * Real.log ((y.state s₀).P ν) - innerC0 := by linarith only [hlogP_ge25, innerC0_bounds.2]
          linarith only [hx1, div_nonneg hnum hP0.le]
        have ha50 : (50000 : ℝ) ≤ refA ν (y.β s₀) := hFc.ha
        have ha1 : 1 ≤ refA ν (y.β s₀) := by linarith only [ha50]
        have hx_le2 : x ≤ 2 := by
          unfold stripCut at hx2
          have ha_ge : A_M ≤ refA ν (y.β s₀) := by
            have h1 : Real.exp A_M ≤ y.β s₀ :=
              (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans (hβ_Pbig_on s₀ hs0I)
            have hl := Real.log_le_log (Real.exp_pos A_M) h1; rw [Real.log_exp] at hl
            exact hl.trans hFc.hloga
          have hbig := hA_M (refA ν (y.β s₀)) ha_ge
          have hexpP : Real.exp (1 / 2 * refA ν (y.β s₀)) ≤ (y.state s₀).P ν := by
            rw [show (1 / 2 : ℝ) * refA ν (y.β s₀) = refA ν (y.β s₀) / 2 by ring]; exact hFc.hexpP
          have hnum : C.M * Real.log ((y.state s₀).P ν) - innerC0 ≤ (y.state s₀).P ν := by
            have h1 : C.M * Real.log ((y.state s₀).P ν) ≤ C.M * refA ν (y.β s₀) :=
              mul_le_mul_of_nonneg_left hFc.hlogP C.hM_pos.le
            exact (by rw [pow_one]; nlinarith only [h1, neg_le_abs innerC0, abs_nonneg innerC0, ha1, C.hM_pos] :
              C.M * Real.log ((y.state s₀).P ν) - innerC0 ≤ (C.M + |innerC0| + 1) * (refA ν (y.β s₀) + 1) ^ 1).trans
              (hbig.trans hexpP)
          have hdiv : (C.M * Real.log ((y.state s₀).P ν) - innerC0) / (y.state s₀).P ν ≤ 1 := by
            rw [div_le_one hP0]; exact hnum
          linarith only [hx2, hdiv]
        -- `3 ≤ Ξ(s₀)`, so `x < Ξ(s₀)`
        have hXi3 : 3 ≤ (y.state s₀).Xi ρ C.R := by
          have hβs := hβge s₀ (hs_sub hs0I)
          have hc₁0 : 0 < (1 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ := Real.rpow_pos_of_pos (by positivity) _
          have hBlow : (1 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ * y.β s₀ ^ pExp ρ ≤ (y.state s₀).B ρ := by
            unfold ChartState.B chartB
            rw [← Real.mul_rpow (by positivity) (hβ0_on s₀ hs0I).le]
            apply Real.rpow_le_rpow (mul_nonneg (by positivity) (hβ0_on s₀ hs0I).le) _ hp0.le
            rw [one_div, inv_mul_eq_div]
            exact div_le_div_of_nonneg_left (hβ0_on s₀ hs0I).le (mul_pos hρ0 (hctx.K_pos s₀ (Icc_subset_Icc_right (hs_end.2.trans hs1e) hs0I)))
              (mul_le_mul_of_nonneg_left (hH1 s₀ (hs_sub hs0I)).2.1 hρ0.le)
          have hlogβ : 25 ≤ Real.log (y.β s₀) := by
            have h1 : Real.exp 25 ≤ y.β s₀ := (le_trans (le_max_left _ _) (le_max_right _ _)).trans (hβ_Pbig_on s₀ hs0I)
            have hl := Real.log_le_log (Real.exp_pos 25) h1; rwa [Real.log_exp] at hl
          have hloga : Real.log (y.β s₀) ≤ refA ν (y.β s₀) := hFc.hloga
          have hW4 : calW (y.β s₀) ≤ 4 * refA ν (y.β s₀) := by
            unfold calW
            have hll : Real.log (Real.log (y.β s₀)) ≤ Real.log (y.β s₀) := by
              linarith only [Real.log_le_sub_one_of_pos (by linarith only [hlogβ] : 0 < Real.log (y.β s₀))]
            linarith only [hll, hloga]
          have hh1 : |y.h s₀| ≤ 1 := by
            have h1 := hsm_g (y.β s₀) ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hβs) (refA ν (y.β s₀)) ha1 hFc.halog
            simp only [pow_zero, mul_one] at h1
            have heq : Ng.eval (refA ν (y.β s₀)) * M₀.eval (refA ν (y.β s₀)) * (y.β s₀) ^ (-(pExp ρ - 1)) =
                Ng.eval (refA ν (y.β s₀)) * deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀) := by
              unfold deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
            rw [heq] at h1
            have hH := (hH1 s₀ (hs_sub hs0I)).2.2.2.2.trans h1
            linarith only [hH, abs_nonneg (y.state s₀).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) s₀)]
          have h := hXi_ev (y.β s₀) ((le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hβs) (refA ν (y.β s₀)) (by linarith only [ha1]) hFc.halog
          rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hc₁0] at h
          have h1 : 4 * refA ν (y.β s₀) + 2 + 2 * |Real.log (C.R / 3)| ≤
              (6 + 2 * |Real.log (C.R / 3)|) * refA ν (y.β s₀) := by
            nlinarith only [ha1, abs_nonneg (Real.log (C.R / 3))]
          have h2 : (calW (y.β s₀) - (y.state s₀).B ρ) / 2 + y.h s₀ ≤ Real.log (C.R / 3) := by
            linarith only [h, h1, hW4, hBlow, (abs_le.mp hh1).2, neg_abs_le (Real.log (C.R / 3))]
          have hlam_le : (y.state s₀).lam ρ ≤ C.R / 3 := by
            have he := Real.exp_le_exp.mpr h2; rwa [Real.exp_log (div_pos C.hR_pos (by norm_num))] at he
          show 3 ≤ C.R / (y.state s₀).lam ρ
          have hlam0 : 0 < (y.state s₀).lam ρ := Real.exp_pos _
          rw [le_div_iff₀ hlam0]
          linarith only [hlam_le]
        exact hinit x ⟨hx0, by linarith only [hx_le2, hXi3]⟩)
      -- Reference bound `assembled_reference_bound` at `s₀`
      (fun x hx22 hx2 => by
        have hs0I : s₀ ∈ Icc s₀ s_end := left_mem_Icc.mpr hs_end.1
        have hβs := hβge s₀ (hs_sub hs0I)
        obtain ⟨hy, hG⟩ := hZ (y.β s₀) ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβs) ν hνI
        have hrb := (hRB (y.β s₀) ((le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
          (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hβs) ν hνI _ hy hG).2 x hx22 hx2
        have hx1 : 0 ≤ x := by
          have hP0 : 0 < (y.state s₀).P ν := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_on s₀ hs0I).hPb
          have : 0 ≤ x - 1 := by by_contra hlt; push Not at hlt; nlinarith only [hx22, hP0, hlt]
          linarith only [this]
        have hf_eq : profF ν (y.β s₀) x = asmF canonK canonK' (y.β s₀) ν (mZero canonK canonK' (y.β s₀) ν) x := by
          show asmF canonK canonK' (y.β s₀) ν (mZero canonK canonK' (y.β s₀) ν) |x| = _; rw [abs_of_nonneg hx1]
        rw [hf_eq]; exact hrb)
      ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans (hβge s₀ (left_mem_Icc.mpr hs01)))
      -- `4 * (CF * β) ≤ P^2`
      (fun t ht => by
        have hFc := hCF_on t ht
        have h4CF : 4 * CF ≤ y.β t := (le_trans (le_max_right _ _) (le_max_left _ _)).trans (hβ_Pbig_on t ht)
        have hPβ : y.β t ≤ (y.state t).P ν := hFc.hPβ
        nlinarith only [h4CF, hPβ, hβ0_on t ht])
      hJP
    intro s hs
    exact hres s hs (cutPoint C.Kh ((y.state s).P ν)) le_rfl le_rfl
  -- Now cover all `s ∈ Icc s₀ s₁` (including `s = s₁` when `s₀ < s₁` by continuity)
  rcases hs01.eq_or_lt with rfl | hlt
  · intro s hs
    exact hcore s₀ ⟨le_rfl, le_rfl⟩ (Or.inl rfl) s hs
  · intro s hs
    rcases hs.2.eq_or_lt with hs_eq | hs_lt
    · -- Transfer from `Ico s₀ s₁` to `s₁` by continuity
      rw [hs_eq]
      have hF_on : ∀ t ∈ Ico s₀ s₁,
          (y.state t).fullFuel ν ρ F (cutPoint C.Kh ((y.state t).P ν)) ≤
            ((y.state t).P ν) ^ (-(C.Jf + 5)) := fun t ht =>
        hcore t ⟨ht.1, ht.2.le⟩ (Or.inr ht.2) t ⟨ht.1, le_rfl⟩
      have hCF_all : ∀ t ∈ Icc s₀ s₁, ColdFacts canonK canonK' ν 7 (y.β t) := fun t ht =>
        hcf (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans
          (hβge t ht)) ν hνI
      have hP_cont : ContinuousOn (fun t => (y.state t).P ν) (Icc s₀ s₁) := fun t ht => by
        obtain ⟨_, hdP, _⟩ := (hCF_all t ht).hdP
        exact ContinuousAt.comp_continuousWithinAt (g := fun b => Pstar (famA canonK canonK' ν b))
          hdP.continuousAt (hctx.cont_β.mono (Icc_subset_Icc_right hs1e) t ht)
      have hbh_cont : ContinuousOn (fun t => cutPoint C.Kh ((y.state t).P ν)) (Icc s₀ s₁) :=
        continuousOn_const.add (((continuousOn_const.mul (hP_cont.log fun t ht =>
          (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t ht).hPb).ne')).sub continuousOn_const).div
          hP_cont fun t ht => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t ht).hPb).ne')
      have hq_cont : ContinuousOn (fun t => (y.state t).q * ν) (Icc s₀ s₁) :=
        ((hctx.cont_β.mono (Icc_subset_Icc_right hs1e)).div (hctx.cont_K.mono (Icc_subset_Icc_right hs1e))
          (fun t ht => (hctx.K_pos t (Icc_subset_Icc_right hs1e ht)).ne')).mul continuousOn_const
      have hlam_cont : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ s₁) := by
        have hsubI : Icc s₀ s₁ ⊆ Icc s₀ s_ext := Icc_subset_Icc_right hs1e
        have hW_c : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ s₁) := by
          unfold calW
          have hlog1 : ContinuousOn (fun t => Real.log (y.β t)) (Icc s₀ s₁) :=
            (hctx.cont_β.mono hsubI).log (fun t ht => (lt_trans zero_lt_one (hctx.β_gt_one t (hsubI ht))).ne')
          exact (continuousOn_const.mul hlog1).add (continuousOn_const.mul (hlog1.log fun t ht =>
            (Real.log_pos (hctx.β_gt_one t (hsubI ht))).ne'))
        have hB_c : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ s₁) := by
          unfold ChartState.B chartB
          exact ((hctx.cont_β.mono hsubI).div (continuousOn_const.mul (hctx.cont_K.mono hsubI))
            (fun t ht => (mul_pos hρ0 (hctx.K_pos t (hsubI ht))).ne')).rpow_const
            (fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hctx.β_gt_one t (hsubI ht)))
              (mul_pos hρ0 (hctx.K_pos t (hsubI ht)))).ne')
        exact Real.continuous_exp.comp_continuousOn (((hW_c.sub hB_c).div_const 2).add (hctx.cont_h.mono hsubI))
      have hlhs_cont : ContinuousOn (fun t => (y.state t).fullFuel ν ρ F (cutPoint C.Kh ((y.state t).P ν))) (Icc s₀ s₁) := by
        have hmap : ContinuousOn (fun t => (y.τ t, (y.state t).lam ρ * cutPoint C.Kh ((y.state t).P ν))) (Icc s₀ s₁) :=
          (hctx.cont_τ.mono (Icc_subset_Icc_right hs1e)).prodMk (hlam_cont.mul hbh_cont)
        exact hq_cont.mul (hctx.sol.cont_F.comp hmap fun t ht => ⟨hctx.τ_mem t (Icc_subset_Icc_right hs1e ht), mem_univ _⟩)
      have hrhs_cont : ContinuousOn (fun t => ((y.state t).P ν) ^ (-(C.Jf + 5))) (Icc s₀ s₁) :=
        hP_cont.rpow_const fun t ht => Or.inl (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t ht).hPb).ne'
      have hne : (𝓝[Ico s₀ s₁] s₁).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hlt.ne]; exact right_mem_Icc.mpr hlt.le
      exact le_of_tendsto_of_tendsto
        ((hlhs_cont s₁ (right_mem_Icc.mpr hlt.le)).tendsto.mono_left (nhdsWithin_mono s₁ Ico_subset_Icc_self))
        ((hrhs_cont s₁ (right_mem_Icc.mpr hlt.le)).tendsto.mono_left (nhdsWithin_mono s₁ Ico_subset_Icc_self))
        (eventually_nhdsWithin_of_forall hF_on)
    · exact hcore s ⟨hs.1, hs.2⟩ (Or.inr hs_lt) s ⟨hs.1, le_rfl⟩

/-! ### 3. `(R5)` Exterior hot fuel decay & crossing reaction `hot_fuel_reaction_chart` -/

/-- Self-contained crossing reaction bound in terms of `lawQB`:
if `E * exp(lawQB ρ B y) * F ≤ X` with `E, F ≥ 0`, `1 ≤ B`, `-B ≤ y ≤ B`, `0 ≤ δ ≤ 1`,
`v ≤ 2 δ`, and `0 ≤ 1 + (y + v)/(ρ B)`, then
`E * exp(v + lawQB ρ B (y + v)) * F ≤ exp(2 * 3^(ρ - 1)) * X`. -/
private lemma crossing_reaction_lawQB {ρ : ℕ} (hρ : 2 ≤ ρ) {B y v δ E F X : ℝ}
    (hB : 1 ≤ B) (hy1 : -B ≤ y) (hy2 : y ≤ B) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hv : v ≤ 2 * δ) (hphys : 0 ≤ 1 + (y + v) / ((ρ : ℝ) * B))
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hE0F : E * Real.exp (lawQB ρ B y) * F ≤ X) :
    E * Real.exp (v + lawQB ρ B (y + v)) * F ≤ Real.exp (2 * 3 ^ (ρ - 1)) * X := by
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hB0 : 0 < B := by linarith only [hB]
  have hρB0 : 0 < (ρ : ℝ) * B := by positivity
  set s := 1 + (y + v) / ((ρ : ℝ) * B)
  set t := 1 + (y + 2 * δ) / ((ρ : ℝ) * B)
  set h := 1 + y / ((ρ : ℝ) * B)
  have hH : 0 ≤ h := by
    have : -1 / 2 ≤ y / ((ρ : ℝ) * B) := by rw [div_le_div_iff₀ (by norm_num) hρB0]; nlinarith only [hy1, hρ2, hB]
    linarith only [this]
  have hst : s ≤ t := add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [hv]) hρB0.le)
  have hht : h ≤ t := add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [hδ0]) hρB0.le)
  have ht3 : t ≤ 3 := by
    have : (y + 2 * δ) / ((ρ : ℝ) * B) ≤ 2 := (div_le_iff₀ hρB0).mpr (by nlinarith only [hy2, hδ1, hρ2, hB])
    linarith only [this]
  have hdiff_id : v + lawQB ρ B (y + v) - lawQB ρ B y = B * (s ^ ρ - h ^ ρ) := by
    unfold lawQB; dsimp only [s, h]; ring
  have hD : v + lawQB ρ B (y + v) - lawQB ρ B y ≤ 2 * 3 ^ (ρ - 1) := by
    rw [hdiff_id]
    have h1 : s ^ ρ ≤ t ^ ρ := pow_le_pow_left₀ hphys hst ρ
    obtain ⟨n, rfl⟩ : ∃ n, ρ = n + 1 := ⟨ρ - 1, by omega⟩
    have hgeom : t ^ (n + 1) - h ^ (n + 1) = (t - h) * ∑ j ∈ Finset.range (n + 1), t ^ j * h ^ (n - j) := by
      have h0 := geom_sum₂_mul t h (n + 1)
      simp only [Nat.add_sub_cancel] at h0
      linarith only [h0]
    have hsum : ∑ j ∈ Finset.range (n + 1), t ^ j * h ^ (n - j) ≤ ((n + 1 : ℕ) : ℝ) * t ^ n := by
      have ht0 : 0 ≤ t := hH.trans hht
      calc ∑ j ∈ Finset.range (n + 1), t ^ j * h ^ (n - j)
          ≤ ∑ j ∈ Finset.range (n + 1), t ^ n := Finset.sum_le_sum fun j hj => by
            simp only [Finset.mem_range] at hj
            have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH hht (n - j)) (pow_nonneg ht0 j)
            rw [← pow_add, show j + (n - j) = n by omega] at h2; exact h2
        _ = ((n + 1 : ℕ) : ℝ) * t ^ n := by simp [Finset.sum_const, Finset.card_range]
    have htmh : t - h = 2 * δ / (((n + 1 : ℕ) : ℝ) * B) := by dsimp only [t, h]; ring
    have h2 : B * (t ^ (n + 1) - h ^ (n + 1)) ≤ 2 * δ * t ^ n := by
      rw [hgeom]
      have h3 : B * ((t - h) * ∑ j ∈ Finset.range (n + 1), t ^ j * h ^ (n - j)) ≤
          B * ((t - h) * (((n + 1 : ℕ) : ℝ) * t ^ n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hht)) hB0.le
      have h4 : B * ((t - h) * (((n + 1 : ℕ) : ℝ) * t ^ n)) = 2 * δ * t ^ n := by
        rw [htmh]; field_simp [hB0.ne', (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
      linarith only [h3, h4]
    have h3 : 2 * δ * t ^ n ≤ 2 * 3 ^ n := by
      have htn : t ^ n ≤ 3 ^ n := pow_le_pow_left₀ (hH.trans hht) ht3 n
      have h2δ : 2 * δ ≤ 2 := by linarith only [hδ1]
      exact mul_le_mul h2δ htn (pow_nonneg (hH.trans hht) n) zero_le_two
    have h4 : B * (s ^ (n + 1) - h ^ (n + 1)) ≤ B * (t ^ (n + 1) - h ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1]) hB0.le
    simpa [Nat.add_sub_cancel] using h4.trans (h2.trans h3)
  have hX0 : 0 ≤ X := le_trans (mul_nonneg (mul_nonneg hE (Real.exp_pos _).le) hF) hE0F
  have he : E * Real.exp (v + lawQB ρ B (y + v)) * F =
      (E * Real.exp (lawQB ρ B y) * F) * Real.exp (v + lawQB ρ B (y + v) - lawQB ρ B y) := by
    have hexp : Real.exp (lawQB ρ B y) * Real.exp (v + lawQB ρ B (y + v) - lawQB ρ B y) =
        Real.exp (v + lawQB ρ B (y + v)) := by rw [← Real.exp_add]; congr 1; ring
    calc E * Real.exp (v + lawQB ρ B (y + v)) * F
        = E * (Real.exp (lawQB ρ B y) * Real.exp (v + lawQB ρ B (y + v) - lawQB ρ B y)) * F := by rw [hexp]
      _ = (E * Real.exp (lawQB ρ B y) * F) * Real.exp (v + lawQB ρ B (y + v) - lawQB ρ B y) := by ring
  rw [he]
  calc (E * Real.exp (lawQB ρ B y) * F) * Real.exp (v + lawQB ρ B (y + v) - lawQB ρ B y)
      ≤ X * Real.exp (v + lawQB ρ B (y + v) - lawQB ρ B y) :=
        mul_le_mul_of_nonneg_right hE0F (Real.exp_pos _).le
    _ ≤ X * Real.exp (2 * 3 ^ (ρ - 1)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hD) hX0
    _ = Real.exp (2 * 3 ^ (ρ - 1)) * X := by ring

set_option maxHeartbeats 3000000 in
/-- **Dynamic `(R5)` (Corollary `hotfuelv5:reaction` on a chart trajectory)**:
on `[bh(s), 8 Ξ(s)]`, proves `0 ≤ fullFuel ≤ Fbar` AND the crossing reaction bound for every
`v ≤ 2 δ` with `0 ≤ 1 + (yh + v)/(ρ B)`. -/
theorem hot_fuel_reaction_chart {ν : ℝ} {ρ : ℕ} {C : CutsData}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹)
    (hKh : 20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh)
    (M₀ Ng Nδ : PosPoly) {Cstar Cbd : ℝ} (hCstar : 0 < Cstar) (hCbd : 0 < Cbd) :
    ∃ βstar : ℝ, 2 ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ s_ext : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s_ext →
        s₀ ≤ s₁ → s₁ ≤ s_ext → y.τ s₀ = 0 → βstar ≤ y.β s₀ →
        ChartGaugeH1On ν ρ C.Kminus C.Kplus M₀ Ng y (Icc s₀ s_ext) s₀ s₁ →
        (∀ τ ∈ Ico 0 τmax, ∀ X : ℝ, 0 ≤ F τ X ∧ F τ X ≤ Cbd) →
        (∀ s ∈ Icc s₀ s₁,
          (y.state s).fullFuel ν ρ F (cutPoint C.Kh ((y.state s).P ν)) ≤
            ((y.state s).P ν) ^ (-(C.Jf + 5))) →
        (∀ x ∈ Icc (cutPoint C.Kh ((y.state s₀).P ν)) (8 * (y.state s₀).Xi ρ C.R),
          let ys₀ := y.state s₀
          let a₀ := ys₀.a ν; let P₀ := ys₀.P ν; let B₀ := ys₀.B ρ
          let δ₀ := Nδ.eval a₀ * deltaScale M₀ ρ a₀ (y.β s₀)
          let bh₀ := cutPoint C.Kh P₀
          let E0 := profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ B₀ (ys₀.yh ν x))
          ys₀.fullFuel ν ρ F x ≤ Cstar * a₀ * δ₀ ^ 2 * P₀ ^ (-C.Jf) * E0⁻¹ * √(bh₀ / x)) →
        ∀ s ∈ Icc s₀ s₁,
          let ys := y.state s
          let a := ys.a ν; let P := ys.P ν; let B := ys.B ρ
          let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s)
          let bh := cutPoint C.Kh P
          ∀ x ∈ Icc bh (8 * ys.Xi ρ C.R),
            let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
            0 ≤ ys.fullFuel ν ρ F x ∧
            ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x) ∧
            ∀ v : ℝ, v ≤ 2 * δ → 0 ≤ 1 + (ys.yh ν x + v) / ((ρ : ℝ) * B) →
              profEvalE ν (y.β s) x * Real.exp (v + lawQB ρ B (ys.yh ν x + v)) * ys.fullFuel ν ρ F x ≤
                Cstar * Real.exp (2 * 3 ^ (ρ - 1)) * a * δ ^ 2 * P ^ (-C.Jf) * √(bh / x) := by
  have _ := hpL; have _ := hCbd
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  have hp_le2 : pExp ρ ≤ 2 := by
    unfold pExp; rw [div_le_iff₀ (by linarith only [hρ2])]; linarith only [hρ2]
  have hJf0 : 0 ≤ C.Jf := by linarith only [C.hH, C.hJf]
  have hKp : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  have hKh_pos : 0 < C.Kh := lt_trans (by linarith only [C.hKf]) C.hKh
  set CF : ℝ := max (2 * Cbd / C.Kminus) 1
  have hCF0 : 0 < CF := lt_of_lt_of_le one_pos (le_max_right _ _)
  set cδ : ℝ := Nδ.coeff 0 * M₀.coeff 0
  have hcδ0 : 0 < cδ := mul_pos Nδ.pos_zero M₀.pos_zero
  set CPi : ℝ := C.Jf + 2 * pExp ρ + 10
  set Cβ : ℝ := |Real.log CF| + 4
  set Cy : ℝ := 2 * |Real.log (8 * C.R)| + 20
  obtain ⟨η, a₀_r, KB, hη0, hreact⟩ := hot_fuel_comparison (ρ := (ρ : ℝ)) (ν := ν)
    (C₁ := 3) (C₂ := 3) (Cy := Cy) (CW := 6) (CPi := CPi) (Cβ := Cβ) (Re := 8 * C.R)
    hρ2 hν0 hν2.le (by norm_num) (by norm_num) (by positivity) (by norm_num)
    (by positivity) (by positivity) (by linarith only [C.hR_pos])
  obtain ⟨βprof, hprof⟩ := hot_fuel_profile_family canonColdFamily (Astar := 1) le_rfl
  obtain ⟨βcut, _, hcut⟩ := cutPoint_ge_hotCut (Astar := 1) (Kh := C.Kh) le_rfl (by linarith only [hKh, hJf0, hp0])
  obtain ⟨βraw, _, hraw⟩ := DynCold.raw_equations_full hρ
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βB7, _, hB7⟩ := DynCold.chartB_ge_seven hρ hKp
  obtain ⟨βj, _, hjoint⟩ := Dyn.V.refProfile_joint_continuous
  obtain ⟨βrd, _, hrd⟩ := Dyn.V.refDepth_bounds
  obtain ⟨βode, _, hode_all⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨_, βsc, _, hsc_main, _⟩ := Dyn.V.coldtrajv5_scalarcut_of ν ρ (C.Kminus / 2) C.Kplus
    hν1 hν2 hρ hpL (by linarith only [C.hKminus_pos]) (by linarith only [C.hKminus_pos, C.hKmp])
    M₀ Ng C.R 8 C.hR_pos (by norm_num)
  -- Polynomial / exponential thresholds for all `η`-smallness conditions
  set NδM : PosPoly := Nδ.mul M₀
  set Cder : ℝ := 3 + 2 * (3 * (NδM.deg : ℝ) + pExp ρ) + 3 * C.Jf + (6 * C.Kh + 8) + 20
  obtain ⟨βsm_e, _, hsm_e⟩ := DynCold.posPoly_prod_small Ng (PosPoly.const 1 one_pos) 0 1 zero_le_one
    (κ := pExp ρ) (η := min (η / (2 * max Cder 450 + 1)) (1 / 8)) hp0 (by positivity)
  obtain ⟨βsm_g, _, hsm_g⟩ := DynCold.posPoly_prod_small Ng M₀ 0 1 zero_le_one
    (κ := pExp ρ - 1) (η := min (η / 16) (1 / 8)) (by linarith only [hp1]) (by positivity)
  obtain ⟨βsm_δ, _, hsm_δ⟩ := DynCold.posPoly_prod_small Nδ M₀ 0 1 zero_le_one
    (κ := pExp ρ - 1) (η := 1 / 2) (by linarith only [hp1]) (by norm_num)
  obtain ⟨β_Bbig, hBbig_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow ((max (max KB Cy) 20 + 2 * |Real.log (8 * C.R)| + 100) /
      ((1 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ)) 1 hp0)
  -- Threshold for `100 * a / (Cstar * cδ^2) ≤ P` (for `P^{-(Jf+5)} ≤ hotBar` at `x = bh`)
  obtain ⟨A_bar, hAbar⟩ := eventually_atTop.mp
    (eventually_poly_le_exp (100 * Real.exp 2 / (Cstar * cδ ^ 2) + 1) (1 / 2) 1 (by norm_num))
  set β_misc : ℝ := max (max (Real.exp (max (max a₀_r A_bar) (max (10 / η) (max (|Real.log (Cstar * cδ ^ 2)| + 20) (4 * |Real.log (8 * C.R)| + 100)))))
    (max (8 * (ρ : ℝ) * C.Kplus) (max ((2 : ℝ) ^ ρ * 3600 + 100) (max βrd βode)))) (max (2 * (ρ : ℝ) * C.Kplus) (Real.exp 25))
  set βstar : ℝ := max (max (max (max βprof βcut) (max βraw βcf)) (max (max βB7 βj) (max βsc β_Bbig)))
    (max (max βsm_e βsm_g) (max βsm_δ β_misc))
  have hβstar2 : 2 ≤ βstar := by
    have h1 : Real.exp 25 ≤ β_misc := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : β_misc ≤ βstar := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h3 : (2 : ℝ) ≤ Real.exp 25 := by linarith only [Real.add_one_le_exp (25 : ℝ)]
    exact h3.trans (h1.trans h2)
  refine ⟨βstar, hβstar2, fun F₀ T₀ F T τmax y s₀ s₁ s_ext hctx hs01 hs1e hτ0 hβs₀ hH1 hFcap htrace hinit => ?_⟩
  have hβ_mono : ∀ s ∈ Icc s₀ s₁, y.β s₀ ≤ y.β s := by
    rcases hs01.eq_or_lt with rfl | hlt
    · intro s hs; rw [le_antisymm hs.2 hs.1]
    · exact DynCold.beta_mono (chartCtx_toDynCold_sub hctx hlt hs1e) (by linarith only [hβstar2, hβs₀])
        (fun s hs => (hH1 s hs).2.2.1)
  have hβge : ∀ s ∈ Icc s₀ s₁, βstar ≤ y.β s := fun s hs => hβs₀.trans (hβ_mono s hs)
  -- Common pointwise bounds along `Icc s₀ s₁`
  have hCF_all : ∀ s ∈ Icc s₀ s₁, ColdFacts canonK canonK' ν 7 (y.β s) := fun s hs =>
    hcf (y.β s) ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))).trans
      (hβge s hs)) ν hνI
  have hmisc_all : ∀ s ∈ Icc s₀ s₁, β_misc ≤ y.β s := fun s hs =>
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans (hβge s hs)
  have hlogβ_all : ∀ s ∈ Icc s₀ s₁,
      max (max a₀_r A_bar) (max (10 / η) (max (|Real.log (Cstar * cδ ^ 2)| + 20)
        (4 * |Real.log (8 * C.R)| + 100))) ≤ Real.log (y.β s) := fun s hs => by
    have h1 := (le_trans (le_max_left _ _) (le_max_left _ _)).trans (hmisc_all s hs)
    have hl := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at hl
  have hcut_all : ∀ s ∈ Icc s₀ s₁,
      1 ≤ cutPoint C.Kh ((y.state s).P ν) ∧ cutPoint C.Kh ((y.state s).P ν) ≤ 2 ∧
      aR (y.β s) (mZero canonK canonK' (y.β s) ν) + 20 * (1 + 3) * Real.log ((y.state s).P ν) / (y.state s).P ν ≤
        cutPoint C.Kh ((y.state s).P ν) := fun s hs =>
    hcut (y.β s) ((le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))).trans
      (hβge s hs)) ν hνI
  have hprof_all : ∀ s ∈ Icc s₀ s₁, ∀ x ≥ cutPoint C.Kh ((y.state s).P ν),
      (y.state s).P ν ^ 2 / (50 * x ^ 2) ≤ profEvalE ν (y.β s) x ∧
      profEvalE ν (y.β s) x ≤ 6 * (y.state s).P ν ^ 2 / x ^ 2 ∧
      |profW ν (y.β s) x - (2 * Real.log ((y.state s).P ν) - 2 * Real.log x)| ≤ Real.log 50 ∧
      (∃ wd, HasDerivAt (fun β => profW ν β x) wd (y.β s) ∧ |y.β s * wd| ≤ 450) ∧
      |profW' ν (y.β s) x| ≤ 3 / x ∧
      |x * profW' ν (y.β s) x + 2| ≤ 2 / ((y.state s).a ν * x ^ 2) + ((y.state s).P ν) ^ (-1 : ℝ) * x ^ (-(7 / 4 : ℝ)) ∧
      ∃ w'', HasDerivAt (profW' ν (y.β s)) w'' x ∧ |w''| ≤ 3 / x ^ 2 := by
    intro s hs x hx
    have hβs := hβge s hs
    have hFc := hCF_all s hs
    have hx1 : 1 ≤ x := (hcut_all s hs).1.trans hx
    have hx0 : 0 < x := by linarith only [hx1]
    have hpt := (hprof (y.β s) ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))).trans hβs)
      ν hνI).2.2 x ((hcut_all s hs).2.2.trans hx)
    obtain ⟨hE1, hE2, hwlog, ⟨wd, hwd, hwd450⟩, _, _, _, hw'2, _, hxw2, ⟨w'', hw'', hw''3⟩⟩ := hpt
    have hweq : ∀ b, profW ν b x = asmW canonK canonK' b ν (mZero canonK canonK' b ν) x := fun b => by
      show asmW canonK canonK' b ν (mZero canonK canonK' b ν) |x| = _; rw [abs_of_pos hx0]
    have hw'eq : profW' ν (y.β s) x = asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x :=
      ite_eq_left hx0.le
    have hev_w' : profW' ν (y.β s) =ᶠ[𝓝 x] asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx0) fun t ht => ite_eq_left (le_of_lt ht)
    have hw'_le : |profW' ν (y.β s) x| ≤ 3 / x := by
      rw [hw'eq]
      have h1 : |asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x| ≤
          2 / x + (2 / ((y.state s).a ν * x ^ 3) +
            ((y.state s).P ν) ^ (-1 : ℝ) * x ^ (-3 + refMu ν (y.β s) / (y.state s).a ν) / (y.state s).a ν) := by
        have htri := abs_sub_abs_le_abs_sub (asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x) (-(2 / x))
        rw [sub_neg_eq_add, abs_neg, abs_div, abs_two, abs_of_pos hx0] at htri
        have hw'2' : |asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x + 2 / x| ≤
            2 / ((y.state s).a ν * x ^ 3) +
              ((y.state s).P ν) ^ (-1 : ℝ) * x ^ (-3 + refMu ν (y.β s) / (y.state s).a ν) / (y.state s).a ν := hw'2
        linarith only [htri, hw'2']
      have ha50 : (50000 : ℝ) ≤ (y.state s).a ν := hFc.ha
      have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s).P ν := hFc.hPb
      have hαq : refMu ν (y.β s) / (y.state s).a ν ≤ 1 / 4 :=
        (hprof (y.β s) ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))).trans hβs)
          ν hνI).2.1
      have hxpow : x ^ (-3 + refMu ν (y.β s) / (y.state s).a ν) ≤ x ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hαq])
      rw [Real.rpow_neg_one] at hxpow
      have hPinv : ((y.state s).P ν) ^ (-1 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ (le_trans (by norm_num : (1 : ℝ) ≤ 10 ^ 8) hP8)
      have hterm1 : 2 / ((y.state s).a ν * x ^ 3) ≤ 1 / (2 * x) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hx2 : 1 ≤ x ^ 2 := by nlinarith only [hx1]
        have h3 : x ^ 3 = x * x ^ 2 := by ring
        have hax : 4 * x ≤ (y.state s).a ν * x * x ^ 2 := by
          have hax1 : 4 * x ≤ (y.state s).a ν * x := by nlinarith only [ha50, hx0]
          exact hax1.trans (le_mul_of_one_le_right (by positivity) hx2)
        nlinarith only [h3, hax]
      have hterm2 : ((y.state s).P ν) ^ (-1 : ℝ) * x ^ (-3 + refMu ν (y.β s) / (y.state s).a ν) / (y.state s).a ν ≤ 1 / (2 * x) := by
        have hP0 : 0 < ((y.state s).P ν) ^ (-1 : ℝ) := Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) hP8) _
        have hmul : ((y.state s).P ν) ^ (-1 : ℝ) * x ^ (-3 + refMu ν (y.β s) / (y.state s).a ν) ≤ 1 / x := by
          have h := mul_le_mul hPinv hxpow (Real.rpow_nonneg hx0.le _) zero_le_one
          simpa only [one_mul, one_div] using h
        have h2a : 2 * x ≤ x * (y.state s).a ν := by nlinarith only [ha50, hx0]
        exact (div_le_div_of_nonneg_right hmul (by linarith only [ha50])).trans
          (by rw [div_div]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) h2a)
      have hsum : 2 / x + (1 / (2 * x) + 1 / (2 * x)) = 3 / x := by ring
      linarith only [h1, hterm1, hterm2, hsum]
    have hEeq : profEvalE ν (y.β s) x = Real.exp (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x) := by
      unfold profEvalE; rw [hweq]
    refine ⟨by rw [hEeq]; exact hE1, by rw [hEeq]; exact hE2, by rw [hweq]; exact hwlog,
      ⟨wd, by simpa only [← hweq] using hwd, hwd450⟩, hw'_le, by rw [hw'eq]; exact hxw2,
      ⟨w'', hw''.congr_of_eventuallyEq hev_w', hw''3⟩⟩
  -- Handle `s₀ = s₁` directly from `hinit` + `crossing_reaction`!
  have hcross_of_Fbar : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint C.Kh ((y.state s).P ν)) (8 * (y.state s).Xi ρ C.R),
      let ys := y.state s; let a := ys.a ν; let P := ys.P ν; let B := ys.B ρ
      let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint C.Kh P
      let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
      0 ≤ ys.fullFuel ν ρ F x →
      ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x) →
      ∀ v : ℝ, v ≤ 2 * δ → 0 ≤ 1 + (ys.yh ν x + v) / ((ρ : ℝ) * B) →
        profEvalE ν (y.β s) x * Real.exp (v + lawQB ρ B (ys.yh ν x + v)) * ys.fullFuel ν ρ F x ≤
          Cstar * Real.exp (2 * 3 ^ (ρ - 1)) * a * δ ^ 2 * P ^ (-C.Jf) * √(bh / x) := by
    intro s hs x hx ys a P B δ bh E0 hF0 hFbar v hv hphys
    have hFc := hCF_all s hs
    have hβs := hβge s hs
    have hK0 := hctx.K_pos s (Icc_subset_Icc_right hs1e hs)
    have hβ0 : 0 < y.β s := lt_of_lt_of_le (by norm_num) (hβstar2.trans hβs)
    have ha50 : (50000 : ℝ) ≤ a := hFc.ha
    have ha1 : 1 ≤ a := by linarith only [ha50]
    have hB1 : 1 ≤ B := by
      have h1 : 2 * (ρ : ℝ) * C.Kplus ≤ y.β s :=
        (le_trans (le_max_left _ _) (le_max_right _ _)).trans (hmisc_all s hs)
      have h2 : 2 ≤ y.β s / ((ρ : ℝ) * y.K s) := by
        rw [le_div_iff₀ (mul_pos hρ0 hK0)]
        have := mul_le_mul_of_nonneg_left (hH1 s hs).2.1 hρ0.le; linarith only [h1, this]
      exact le_trans (by norm_num) (h2.trans (Real.self_le_rpow_of_one_le (by linarith only [h2]) hp1.le))
    have hδ0 : 0 ≤ δ := mul_nonneg (Nδ.eval_nonneg (by linarith only [ha1]))
      (mul_nonneg (M₀.eval_nonneg (by linarith only [ha1])) (Real.rpow_nonneg hβ0.le _))
    have hδ1 : δ ≤ 1 := by
      have h1 := hsm_δ (y.β s) ((le_trans (le_max_left _ _) (le_max_right _ _)).trans (le_trans (le_max_right _ _) hβs)) a ha1 hFc.halog
      simp only [pow_zero, mul_one] at h1
      have heq : Nδ.eval a * M₀.eval a * (y.β s) ^ (-(pExp ρ - 1)) = δ := by
        unfold δ deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
      rw [heq] at h1; linarith only [h1]
    have hsc := hsc_main (y.state s) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_left _ _)))).trans hβs) (hH1 s hs).1 (hH1 s hs).2.1
      (le_trans (by linarith only [abs_nonneg (y.state s).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) s)] :
        |y.h s| ≤ |(y.state s).b| + |y.h s| + |y.cVelOn ν (Icc s₀ s_ext) s|) (hH1 s hs).2.2.2.2)
    have hy1 : -B ≤ ys.yh ν x := hsc.1 x ⟨(by linarith only [(hcut_all s hs).1, hx.1]), hx.2⟩
    have hy2 : ys.yh ν x ≤ B := by
      have hd0 : 0 ≤ refDepth ν (y.β s) x := hsc.2.1 x (by linarith only [(hcut_all s hs).1, hx.1])
      have hh1 : |y.h s| ≤ 1 / 8 := by
        have h1 := hsm_g (y.β s) ((le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβs) a ha1 hFc.halog
        simp only [pow_zero, mul_one] at h1
        have heq : Ng.eval a * M₀.eval a * (y.β s) ^ (-(pExp ρ - 1)) = Ng.eval a * deltaScale M₀ ρ a (y.β s) := by
          unfold deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
        rw [heq] at h1
        have hH := (hH1 s hs).2.2.2.2.trans (h1.trans (min_le_right _ _))
        linarith only [hH, abs_nonneg (y.state s).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) s)]
      have hA : |sSup (profW ν (y.β s) '' Ici 0) - ys.Wh| ≤ 16 := by
        have h14 := (hrd ν hνI (y.β s) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))).trans (hmisc_all s hs))).2.2.2.1
        have hsp : sSup (profW ν (y.β s) '' Ici 0) - ys.Wh =
            (sSup (profW ν (y.β s) '' Ici 0) - calW (y.β s)) - 2 * y.h s := by
          unfold ys ChartState.Wh; dsimp only [ChartTraj.state]; ring
        rw [hsp]
        have htri := abs_sub (sSup (profW ν (y.β s) '' Ici 0) - calW (y.β s)) (2 * y.h s)
        rw [abs_mul, abs_two] at htri; linarith only [htri, h14, hh1]
      have hyh_eq : ys.yh ν x = (sSup (profW ν (y.β s) '' Ici 0) - ys.Wh) - refDepth ν (y.β s) x := by
        unfold ChartState.yh refDepth; dsimp only [ys, ChartTraj.state]; ring
      have hB16 : 16 ≤ B := by
        have h7 : 7 * y.β s * Real.log (y.β s) ≤ B := hB7 (y.β s) ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_max_left _ _)))).trans hβs) (y.K s) hK0 (hH1 s hs).2.1
        have hlog25 : 25 ≤ Real.log (y.β s) := by
          have h1 : Real.exp 25 ≤ y.β s := (le_trans (le_max_right _ _) (le_max_right _ _)).trans (hmisc_all s hs)
          have hl := Real.log_le_log (Real.exp_pos 25) h1; rwa [Real.log_exp] at hl
        nlinarith only [h7, hlog25, hβ0, hβstar2, hβs]
      linarith only [hyh_eq, (abs_le.mp hA).2, hd0, hB16]
    have hE0_pos : 0 < E0 := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have hE0F : profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x)) * ys.fullFuel ν ρ F x ≤
        Cstar * a * δ ^ 2 * P ^ (-C.Jf) * √(bh / x) := by
      have h1 := mul_le_mul_of_nonneg_left hFbar hE0_pos.le
      have heq : E0 * (Cstar * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x)) =
          Cstar * a * δ ^ 2 * P ^ (-C.Jf) * √(bh / x) := by field_simp [hE0_pos.ne']
      rw [heq] at h1; exact h1
    have hcr := crossing_reaction_lawQB hρ hB1 hy1 hy2 hδ0 hδ1 hv hphys (Real.exp_pos _).le hF0 hE0F
    exact hcr.trans_eq (by ring)
  rcases hs01.eq_or_lt with hs01_eq | hlt
  · intro s hs; dsimp only; intro x hx
    have hs_eq : s = s₀ := le_antisymm (hs.2.trans hs01_eq.ge) hs.1
    rw [hs_eq] at hx ⊢
    have hs0_cc : s₀ ∈ Icc s₀ s₁ := left_mem_Icc.mpr hs01
    have hF0 : 0 ≤ (y.state s₀).fullFuel ν ρ F x :=
      mul_nonneg (mul_nonneg (div_pos (lt_of_lt_of_le (by norm_num) (hβstar2.trans (hβge s₀ hs0_cc)))
        (hctx.K_pos s₀ (Icc_subset_Icc_right hs1e hs0_cc))).le hν0.le)
        (hFcap _ (hctx.τ_mem s₀ (Icc_subset_Icc_right hs1e hs0_cc)) _).1
    have hFb := hinit x hx
    exact ⟨hF0, hFb, hcross_of_Fbar s₀ hs0_cc x hx hF0 hFb⟩
  -- For `s₀ < s₁`: apply `hotfuelv5_reaction_stated` on `[s₀, s_end]` for every `s_end ∈ Ioo s₀ s₁`
  have hsub_bar : ∀ s_end ∈ Ioo s₀ s₁, ∀ s ∈ Icc s₀ s_end,
      let ys := y.state s; let a := ys.a ν; let P := ys.P ν; let B := ys.B ρ
      let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint C.Kh P
      ∀ x ∈ Icc bh (8 * ys.Xi ρ C.R),
        let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
        ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x) := by
    intro s_end hs_end
    have hsub1 : Icc s₀ s_end ⊆ Icc s₀ s₁ := Icc_subset_Icc_right hs_end.2.le
    have hsubE : Icc s₀ s_end ⊆ Icc s₀ s_ext := Icc_subset_Icc_right (hs_end.2.le.trans hs1e)
    have hIoc_sub : Ioc s₀ s_end ⊆ Ioo s₀ s₁ := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hs_end.2⟩
    have hIoc_ext : Ioc s₀ s_end ⊆ Ioo s₀ s_ext := fun t ht => ⟨ht.1, lt_of_lt_of_le (lt_of_le_of_lt ht.2 hs_end.2) hs1e⟩
    have hδ_f : ∀ t, Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) =
        NδM.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ) := fun t => by
      dsimp only [NδM, ChartState.a, ChartTraj.state]; unfold deltaScale; rw [PosPoly.eval_mul]; ring
    -- Define scalar functions on `[s₀, s_end]`
    let af : ℝ → ℝ := fun t => (y.state t).a ν
    let Pf : ℝ → ℝ := fun t => (y.state t).P ν
    let δf : ℝ → ℝ := fun t => Nδ.eval (af t) * deltaScale M₀ ρ (af t) (y.β t)
    let Pif : ℝ → ℝ := fun t => Cstar * af t * δf t ^ 2 * Pf t ^ (-C.Jf)
    let Wf : ℝ → ℝ := fun t => (y.state t).Wh
    let Bf : ℝ → ℝ := fun t => (y.state t).B ρ
    let bhf : ℝ → ℝ := fun t => cutPoint C.Kh (Pf t)
    let lamf : ℝ → ℝ := fun t => (y.state t).lam ρ
    let aeff_f : ℝ → ℝ := fun t => refA ν (y.β t) + y.cVelOn ν (Icc s₀ s_ext) t
    let εf : ℝ → ℝ := fun t => (y.state t).eps ν ρ
    -- Continuity on `Icc s₀ s_end`
    have ha_c : ContinuousOn af (Icc s₀ s_end) := fun t ht => by
      obtain ⟨_, hda, _, _⟩ := (hCF_all t (hsub1 ht)).hda
      exact hda.continuousAt.comp_continuousWithinAt (hctx.cont_β.mono hsubE t ht)
    have hP_c : ContinuousOn Pf (Icc s₀ s_end) := fun t ht => by
      obtain ⟨_, hdP, _⟩ := (hCF_all t (hsub1 ht)).hdP
      exact ContinuousAt.comp_continuousWithinAt (g := fun b => Pstar (famA canonK canonK' ν b))
        hdP.continuousAt (hctx.cont_β.mono hsubE t ht)
    have hβ0_on : ∀ t ∈ Icc s₀ s_end, 0 < y.β t := fun t ht =>
      lt_of_lt_of_le (by norm_num) (hβstar2.trans (hβge t (hsub1 ht)))
    have hδ_c : ContinuousOn δf (Icc s₀ s_end) := by
      have h1 : ContinuousOn (fun t => NδM.eval (af t) * (y.β t) ^ (1 - pExp ρ)) (Icc s₀ s_end) :=
        ((NδM.continuous_eval.continuousOn).comp ha_c (fun _ _ => mem_univ _)).mul
          ((hctx.cont_β.mono hsubE).rpow_const fun t ht => Or.inl (hβ0_on t ht).ne')
      exact h1.congr fun t _ => hδ_f t
    have hPi_c : ContinuousOn Pif (Icc s₀ s_end) :=
      ((continuousOn_const.mul ha_c).mul (hδ_c.pow 2)).mul
        (hP_c.rpow_const fun t ht => Or.inl (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t (hsub1 ht)).hPb).ne')
    have hW_c : ContinuousOn Wf (Icc s₀ s_end) := by
      have hcalW_c : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ s_end) := by
        unfold calW
        have hlog1 := (hctx.cont_β.mono hsubE).log (fun t ht => (hβ0_on t ht).ne')
        exact (continuousOn_const.mul hlog1).add (continuousOn_const.mul (hlog1.log fun t ht =>
          (Real.log_pos (hctx.β_gt_one t (hsubE ht))).ne'))
      exact hcalW_c.add (continuousOn_const.mul (hctx.cont_h.mono hsubE))
    have hB_c : ContinuousOn Bf (Icc s₀ s_end) := by
      unfold Bf ChartState.B chartB
      exact ((hctx.cont_β.mono hsubE).div (continuousOn_const.mul (hctx.cont_K.mono hsubE))
        (fun t ht => (mul_pos hρ0 (hctx.K_pos t (hsubE ht))).ne')).rpow_const
        (fun t ht => Or.inl (div_pos (hβ0_on t ht) (mul_pos hρ0 (hctx.K_pos t (hsubE ht)))).ne')
    have hbh_c : ContinuousOn bhf (Icc s₀ s_end) :=
      continuousOn_const.add (((continuousOn_const.mul (hP_c.log fun t ht =>
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t (hsub1 ht)).hPb).ne')).sub continuousOn_const).div
        hP_c fun t ht => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t (hsub1 ht)).hPb).ne')
    have hlam_c : ContinuousOn lamf (Icc s₀ s_end) := by
      have h1 : ∀ t, lamf t = Real.exp ((Wf t - Bf t) / 2) := fun t => by
        show Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t) =
          Real.exp ((calW (y.β t) + 2 * y.h t - chartB ρ (y.β t) (y.K t)) / 2); congr 1; ring
      exact (Real.continuous_exp.comp_continuousOn ((hW_c.sub hB_c).div_const 2)).congr fun t _ => h1 t
    have haeff_c : ContinuousOn aeff_f (Icc s₀ s_end) := by
      have hdh_c : ContinuousOn (derivWithin y.h (Icc s₀ s_ext)) (Icc s₀ s_end) :=
        (hctx.contDiff_h.continuousOn_derivWithin (uniqueDiffOn_Icc hctx.s₀_lt_s₁) le_rfl).mono hsubE
      have hb_c : ContinuousOn (fun t => (y.state t).b) (Icc s₀ s_end) :=
        ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hctx.cont_h.mono hsubE))).sub continuousOn_const).div_const 2
      have hc_c : ContinuousOn (y.cVelOn ν (Icc s₀ s_ext)) (Icc s₀ s_end) :=
        ((continuousOn_const.mul ha_c).mul hb_c).sub hdh_c
      exact ha_c.add hc_c
    have haeff_eq : ∀ t ∈ Ioc s₀ s_end, aeff_f t = y.aEff ν t := fun t ht => by
      dsimp only [aeff_f, ChartTraj.aEff]
      rw [(chartGaugeH1On_restrict hctx.contDiff_h hlt hs1e hH1).2 t (hIoc_sub ht)]
    -- Helper bounds on `Icc s₀ s_end`
    have hsmall_on : ∀ t ∈ Icc s₀ s_end,
        (y.state t).speedE ν ρ ≤ min (η / (2 * max Cder 450 + 1)) (1 / 8) ∧
        |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ s_ext) t| ≤ min (η / 16) (1 / 8) ∧
        δf t ≤ 1 / 2 ∧ 0 < δf t ∧ a₀_r ≤ af t ∧ 10 / η ≤ af t ∧ 1 ≤ Bf t ∧
        2 * calWdot (y.β t) ≤ pExp ρ * Bf t ∧
        εf t ≤ 1 := by
      intro t ht
      have ht1 := hsub1 ht
      have hFc := hCF_all t ht1
      have hβt := hβge t ht1
      have hH := hH1 t ht1
      have ha50 : (50000 : ℝ) ≤ af t := hFc.ha
      have ha1 : 1 ≤ af t := by linarith only [ha50]
      have ha_log : Real.log (y.β t) ≤ af t := hFc.hloga
      have hlog := hlogβ_all t ht1
      have he_bd : (y.state t).speedE ν ρ ≤ min (η / (2 * max Cder 450 + 1)) (1 / 8) := by
        have h1 := hsm_e (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβt)
          (af t) ha1 hFc.halog
        simp only [PosPoly.eval_const, mul_one, pow_zero] at h1
        exact hH.2.2.2.1.trans h1
      have hbg_bd : |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ s_ext) t| ≤ min (η / 16) (1 / 8) := by
        have h1 := hsm_g (y.β t) ((le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβt)
          (af t) ha1 hFc.halog
        simp only [pow_zero, mul_one] at h1
        have heq : Ng.eval (af t) * M₀.eval (af t) * (y.β t) ^ (-(pExp ρ - 1)) =
            Ng.eval (af t) * deltaScale M₀ ρ (af t) (y.β t) := by
          unfold deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
        rw [heq] at h1; exact hH.2.2.2.2.trans h1
      have hδ_le : δf t ≤ 1 / 2 := by
        have h1 := hsm_δ (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hβt)
          (af t) ha1 hFc.halog
        simp only [pow_zero, mul_one] at h1
        have heq : Nδ.eval (af t) * M₀.eval (af t) * (y.β t) ^ (-(pExp ρ - 1)) = δf t := by
          unfold δf deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
        rw [heq] at h1; exact h1
      have hδ_pos : 0 < δf t := mul_pos (Nδ.eval_pos (by linarith only [ha1]))
        (mul_pos (M₀.eval_pos (by linarith only [ha1])) (Real.rpow_pos_of_pos (hβ0_on t ht) _))
      have hK0 := hctx.K_pos t (hsubE ht)
      have h8 : 8 * (ρ : ℝ) * C.Kplus ≤ y.β t :=
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans (hmisc_all t ht1)
      have he1 : Real.exp 1 ≤ y.β t :=
        (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 25)).trans
          ((le_trans (le_max_right _ _) (le_max_right _ _)).trans (hmisc_all t ht1))
      have hBW : 2 * calWdot (y.β t) ≤ pExp ρ * Bf t := DynCold.two_calWdot_le hρ he1 hK0 hH.2.1 h8
      have hB1 : 1 ≤ Bf t := by
        have h2 : 8 ≤ y.β t / ((ρ : ℝ) * y.K t) := by
          rw [le_div_iff₀ (mul_pos hρ0 hK0)]
          have := mul_le_mul_of_nonneg_left hH.2.1 hρ0.le; linarith only [h8, this]
        exact (by norm_num : (1 : ℝ) ≤ 8).trans (h2.trans (Real.self_le_rpow_of_one_le (by linarith only [h2]) hp1.le))
      have hmu_pos : 0 < refMu ν (y.β t) := hFc.hmu
      have hμ_le : refMu ν (y.β t) ≤ 1 / 4 := by
        have hP0 : 0 < Pf t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) hFc.hPb
        have hbr : (y.β t) ^ (1 - 1 / ν) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hFc.hβ])
            (by have : 1 ≤ 1 / ν := (one_le_div hν0).mpr hν2.le; linarith only [this])
        have h1 : refMu ν (y.β t) * Pf t ≤ 16 * Real.exp 7 * (af t) ^ 3 * (y.β t) ^ (1 - 1 / ν) := hFc.hmuP
        have h2 : refMu ν (y.β t) * Pf t ≤ 16 * Real.exp 7 * (af t) ^ 3 :=
          h1.trans (mul_le_of_le_one_right (by positivity) hbr)
        have hexpP : Real.exp (af t / 2) ≤ Pf t := hFc.hexpP
        have hP5 : (af t / 2) ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp (af t / 2) :=
          Real.pow_div_factorial_le_exp _ (by linarith only [ha1]) 5
        norm_num [Nat.factorial] at hP5
        have he7 : Real.exp 7 < 3 ^ 7 := by
          rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ (by linarith only [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
        have ha3nn : 0 ≤ (af t) ^ 3 := pow_nonneg (by linarith only [ha1]) 3
        have hpow5 : (af t / 2) ^ 5 = (af t) ^ 2 / 32 * (af t) ^ 3 := by ring
        have ha2ge : (50000 : ℝ) ^ 2 ≤ (af t) ^ 2 := by nlinarith only [ha50]
        nlinarith only [h2, ha2ge, hexpP, hP5, he7, hP0, ha3nn, hpow5]
      have hε1 : εf t ≤ 1 := by
        have hh1 : |y.h t| ≤ 1 / 8 :=
          (by linarith only [hbg_bd, min_le_right (η / 16) (1 / 8), abs_nonneg (y.state t).b,
            abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)])
        have hexp2 : Real.exp (2 * y.h t) ≤ 2 :=
          (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hh1).2] : 2 * y.h t ≤ 1 / 2)).trans exp_half_lt_two.le
        have he_18 : (y.state t).speedE ν ρ ≤ 1 / 8 := he_bd.trans (min_le_right _ _)
        show (y.state t).speedE ν ρ + Real.exp (2 * y.h t) * refMu ν (y.β t) ≤ 1
        nlinarith only [he_18, hexp2, hμ_le, hmu_pos]
      exact ⟨he_bd, hbg_bd, hδ_le, hδ_pos,
        (le_trans (le_max_left _ _) (le_max_left _ _)).trans (hlog.trans ha_log),
        (le_trans (le_max_left _ _) (le_max_right _ _)).trans (hlog.trans ha_log),
        hB1, hBW, hε1⟩
    -- Derivatives on `Ioc s₀ s_end`
    have hder_on : ∀ t ∈ Ioc s₀ s_end,
        HasDerivAt Pif (deriv Pif t) t ∧ HasDerivAt Wf (deriv Wf t) t ∧
        HasDerivAt Bf (deriv Bf t) t ∧ HasDerivAt bhf (deriv bhf t) t ∧
        deriv Bf t = deriv Wf t + 2 * aeff_f t ∧
        |deriv Pif t / Pif t| ≤ η * af t ∧ |deriv bhf t / bhf t| ≤ η * af t ∧
        |deriv Wf t| ≤ η * af t ∧ |aeff_f t - af t| ≤ η * af t ∧ εf t ≤ η * af t := by
      intro t ht
      have htI := Ioc_subset_Icc_self ht
      have ht1 := hsub1 htI
      have hte := hIoc_ext ht
      have hFc := hCF_all t ht1
      have hsm := hsmall_on t htI
      have hH := hH1 t ht1
      have ha50 : (50000 : ℝ) ≤ af t := hFc.ha
      have ha1 : 1 ≤ af t := by linarith only [ha50]
      have ha0 : 0 < af t := by linarith only [ha1]
      have hP0 : 0 < Pf t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) hFc.hPb
      have hP2 : 2 ≤ Pf t := le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 8) hFc.hPb
      have he0 : 0 ≤ (y.state t).speedE ν ρ := hH.2.2.1
      have hdβ : HasDerivAt y.β ((y.state t).phiBeta ν ρ) t :=
        (hctx.deriv_β t (Ioo_subset_Icc_self hte)).hasDerivAt (Icc_mem_nhds hte.1 hte.2)
      have hdβ' : HasDerivAt y.β (y.β t * (y.state t).speedE ν ρ) t := hdβ
      have hdK : HasDerivAt y.K ((y.state t).phiK ν) t :=
        (hctx.deriv_K t (Ioo_subset_Icc_self hte)).hasDerivAt (Icc_mem_nhds hte.1 hte.2)
      have hdh : DifferentiableAt ℝ y.h t :=
        (hctx.contDiff_h.differentiableOn one_ne_zero t (Ioo_subset_Icc_self hte)).differentiableAt
          (Icc_mem_nhds hte.1 hte.2)
      obtain ⟨hWh_d, hB_d⟩ := DynCold.clock_derivs hρ y (hctx.β_gt_one t (Ioo_subset_Icc_self hte))
        (hctx.K_pos t (Ioo_subset_Icc_self hte)) hsm.2.2.2.2.2.2.2.1 hdβ hdK hdh
      obtain ⟨a', ha', ha'1, ha'2⟩ := hFc.hda
      obtain ⟨P', hP', hP'b⟩ := hFc.hdP
      have ha_d : HasDerivAt af (a' * (y.β t * (y.state t).speedE ν ρ)) t :=
        HasDerivAt.comp (h₂ := fun b => refA ν b) t ha' hdβ'
      have hP_d : HasDerivAt Pf (P' * (y.β t * (y.state t).speedE ν ρ)) t :=
        HasDerivAt.comp (h₂ := fun b => refP ν b) t hP' hdβ'
      obtain ⟨hδ_diff, hδ_b⟩ := DynCold.delta_deriv_bound NδM (af := fun b => refA ν b) (βf := y.β)
        hp1 (hβ0_on t htI) ha1 he0 hdβ' ha' (by linarith only [ha'1]) (by linarith only [ha'2])
      have hδ_eq : δf = fun σ => NδM.eval (refA ν (y.β σ)) * (y.β σ) ^ (1 - pExp ρ) := funext hδ_f
      have hδ_d : HasDerivAt δf (deriv δf t) t := by rw [hδ_eq]; exact hδ_diff.hasDerivAt
      have hδ_b' : |deriv δf t| ≤ (3 * (NδM.deg : ℝ) + pExp ρ) * (y.state t).speedE ν ρ * δf t := by
        rw [hδ_eq]; exact hδ_b
      have hPpow_d : HasDerivAt (fun σ => Pf σ ^ (-C.Jf))
          (P' * (y.β t * (y.state t).speedE ν ρ) * (-C.Jf) * Pf t ^ (-C.Jf - 1)) t :=
        hP_d.rpow_const (Or.inl hP0.ne')
      have hPi_d : HasDerivAt Pif
          (((Cstar * (a' * (y.β t * (y.state t).speedE ν ρ))) * δf t ^ 2 +
            Cstar * af t * (2 * δf t * deriv δf t)) * Pf t ^ (-C.Jf) +
            Cstar * af t * δf t ^ 2 * (P' * (y.β t * (y.state t).speedE ν ρ) * (-C.Jf) * Pf t ^ (-C.Jf - 1))) t := by
        have hδ2 : HasDerivAt (fun σ => δf σ ^ 2) (2 * δf t * deriv δf t) t := by
          have := hδ_d.pow 2
          exact this.congr_deriv (by ring)
        exact ((ha_d.const_mul Cstar).mul hδ2).mul hPpow_d
      obtain ⟨hbh_diff, hbh_b⟩ := DynCold.cut_deriv_bound (Pf := fun b => refP ν b) (βf := y.β)
        hKh_pos he0 hP2 hdβ' hP' hP'b
      have hPi0 : 0 < Pif t := mul_pos (mul_pos (mul_pos hCstar ha0) (pow_pos hsm.2.2.2.1 2))
        (Real.rpow_pos_of_pos hP0 _)
      have hPi_ratio : |deriv Pif t / Pif t| ≤ Cder * (y.state t).speedE ν ρ := by
        rw [hPi_d.deriv]
        have hPpow_ne : Pf t ^ (-C.Jf) ≠ 0 := (Real.rpow_pos_of_pos hP0 _).ne'
        have hPsplit : Pf t ^ (-C.Jf - 1) = Pf t ^ (-C.Jf) / Pf t := Real.rpow_sub_one hP0.ne' (-C.Jf)
        have hsplit : (((Cstar * (a' * (y.β t * (y.state t).speedE ν ρ))) * δf t ^ 2 +
            Cstar * af t * (2 * δf t * deriv δf t)) * Pf t ^ (-C.Jf) +
            Cstar * af t * δf t ^ 2 * (P' * (y.β t * (y.state t).speedE ν ρ) * (-C.Jf) * Pf t ^ (-C.Jf - 1))) /
            Pif t =
            (a' * y.β t / af t) * (y.state t).speedE ν ρ + 2 * (deriv δf t / δf t) -
              C.Jf * (y.β t * P' / Pf t) * (y.state t).speedE ν ρ := by
          dsimp only [Pif]; rw [hPsplit]
          have hδne : δf t ≠ 0 := hsm.2.2.2.1.ne'
          field_simp [hCstar.ne', ha0.ne', hδne, hP0.ne', hPpow_ne]; ring
        rw [hsplit]
        have t1 : |(a' * y.β t / af t) * (y.state t).speedE ν ρ| ≤ 3 * (y.state t).speedE ν ρ := by
          rw [abs_mul, abs_of_nonneg he0, abs_div, abs_of_pos ha0]
          have h1 : |a' * y.β t| ≤ 3 := abs_le.mpr ⟨by linarith only [ha'1], by linarith only [ha'2]⟩
          exact mul_le_mul_of_nonneg_right ((div_le_self (abs_nonneg _) ha1).trans h1) he0
        have t2 : |2 * (deriv δf t / δf t)| ≤ 2 * (3 * (NδM.deg : ℝ) + pExp ρ) * (y.state t).speedE ν ρ := by
          rw [abs_mul, abs_two, abs_div, abs_of_pos hsm.2.2.2.1, mul_div_assoc', div_le_iff₀ hsm.2.2.2.1]
          nlinarith only [hδ_b']
        have t3 : |C.Jf * (y.β t * P' / Pf t) * (y.state t).speedE ν ρ| ≤ 3 * C.Jf * (y.state t).speedE ν ρ := by
          rw [abs_mul, abs_mul, abs_of_nonneg hJf0, abs_of_nonneg he0, abs_div, abs_of_pos hP0]
          have hP'b' : |y.β t * P'| ≤ 3 * Pf t := hP'b
          have h1 : |y.β t * P'| / Pf t ≤ 3 := (div_le_iff₀ hP0).mpr hP'b'
          have h2 := mul_le_mul_of_nonneg_left h1 hJf0
          have h3 := mul_le_mul_of_nonneg_right h2 he0
          linarith only [h3]
        have htri := abs_sub ((a' * y.β t / af t) * (y.state t).speedE ν ρ + 2 * (deriv δf t / δf t))
          (C.Jf * (y.β t * P' / Pf t) * (y.state t).speedE ν ρ)
        have htri2 := abs_add_le ((a' * y.β t / af t) * (y.state t).speedE ν ρ) (2 * (deriv δf t / δf t))
        have hCder : 3 + 2 * (3 * (NδM.deg : ℝ) + pExp ρ) + 3 * C.Jf ≤ Cder := by
          dsimp only [Cder]; linarith only [hKh_pos]
        nlinarith only [htri, htri2, t1, t2, t3, hCder, he0]
      have hCder_e : Cder * (y.state t).speedE ν ρ ≤ η / 2 := by
        have h1 : (y.state t).speedE ν ρ ≤ η / (2 * max Cder 450 + 1) := hsm.1.trans (min_le_left _ _)
        have hCder_pos : 0 < Cder := by dsimp only [Cder]; positivity
        have hden : 0 < 2 * max Cder 450 + 1 := by positivity
        have h2 := mul_le_mul_of_nonneg_left h1 hCder_pos.le
        have h3 : Cder * (η / (2 * max Cder 450 + 1)) ≤ η / 2 := by
          rw [← mul_div_assoc, div_le_div_iff₀ hden two_pos]
          nlinarith only [hη0, le_max_left Cder 450, hCder_pos]
        exact h2.trans h3
      have hη_le_ηa : η / 2 ≤ η * af t := by nlinarith only [hη0, ha1]
      have hWd_bd : |deriv Wf t| ≤ η * af t := by
        rw [hWh_d.deriv]
        have hcalW4 : |calWdot (y.β t)| ≤ 4 := by
          have hlog1 : 1 ≤ Real.log (y.β t) := by
            have h1 : Real.exp 25 ≤ y.β t := (le_trans (le_max_right _ _) (le_max_right _ _)).trans (hmisc_all t ht1)
            have hl := Real.log_le_log (Real.exp_pos 25) h1; rw [Real.log_exp] at hl; linarith only [hl]
          unfold calWdot
          have h2 : 0 ≤ 2 / Real.log (y.β t) := by positivity
          have h3 : 2 / Real.log (y.β t) ≤ 2 := by rw [div_le_iff₀ (by linarith only [hlog1])]; linarith only [hlog1]
          rw [abs_of_nonneg (by linarith only [h2])]; linarith only [h3]
        have hdh_eq : deriv y.h t = 2 * af t * (y.state t).b - y.cVel ν t := by
          show deriv y.h t = 2 * refA ν (y.β t) * (y.state t).b - (2 * refA ν (y.β t) * (y.state t).b - deriv y.h t); ring
        rw [hdh_eq]
        have hc_eq := (chartGaugeH1On_restrict hctx.contDiff_h hlt hs1e hH1).2 t (hIoc_sub ht)
        have hbg := hsm.2.1.trans (min_le_left _ _)
        have hb_le : |(y.state t).b| ≤ η / 16 := by
          linarith only [hbg, abs_nonneg (y.h t), abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)]
        have hc_le : |y.cVel ν t| ≤ η / 16 := by
          rw [← hc_eq]; linarith only [hbg, abs_nonneg (y.state t).b, abs_nonneg (y.h t)]
        have t1 : |calWdot (y.β t) * (y.state t).speedE ν ρ| ≤ 4 * (y.state t).speedE ν ρ := by
          rw [abs_mul, abs_of_nonneg he0]; exact mul_le_mul_of_nonneg_right hcalW4 he0
        have t2 : |2 * (2 * af t * (y.state t).b - y.cVel ν t)| ≤ 4 * af t * (η / 16) + 2 * (η / 16) := by
          rw [abs_mul, abs_two]
          have htri := abs_sub (2 * af t * (y.state t).b) (y.cVel ν t)
          have hmul : |2 * af t * (y.state t).b| = 2 * af t * |(y.state t).b| := by
            rw [abs_mul, abs_of_pos (by positivity)]
          nlinarith only [htri, hmul, hb_le, hc_le, ha0]
        have h4e : 4 * (y.state t).speedE ν ρ ≤ Cder * (y.state t).speedE ν ρ := by
          have : 4 ≤ Cder := by dsimp only [Cder]; linarith only [hKh_pos, hJf0, hp0]
          exact mul_le_mul_of_nonneg_right this he0
        have htri := abs_add_le (calWdot (y.β t) * (y.state t).speedE ν ρ) (2 * (2 * af t * (y.state t).b - y.cVel ν t))
        nlinarith only [htri, t1, t2, h4e, hCder_e, ha1, hη0]
      have hbh_bd : |deriv bhf t / bhf t| ≤ η * af t := by
        have h1 : (6 * C.Kh + 8) * (y.state t).speedE ν ρ ≤ Cder * (y.state t).speedE ν ρ := by
          have : 6 * C.Kh + 8 ≤ Cder := by dsimp only [Cder]; linarith only [hJf0, hp0]
          exact mul_le_mul_of_nonneg_right this he0
        exact hbh_b.trans (h1.trans (hCder_e.trans hη_le_ηa))
      have haeff_bd : |aeff_f t - af t| ≤ η * af t := by
        rw [show aeff_f t - af t = y.cVelOn ν (Icc s₀ s_ext) t by dsimp only [aeff_f, af, ChartState.a, ChartTraj.state]; ring]
        have hbg := hsm.2.1.trans (min_le_left _ _)
        have hc : |y.cVelOn ν (Icc s₀ s_ext) t| ≤ η / 16 := by
          linarith only [hbg, abs_nonneg (y.state t).b, abs_nonneg (y.h t)]
        nlinarith only [hc, ha1, hη0]
      have hε_bd : εf t ≤ η * af t := by
        have h10 : 10 ≤ η * af t := by
          have := mul_le_mul_of_nonneg_left hsm.2.2.2.2.2.1 hη0.le
          rwa [mul_div_cancel₀ _ hη0.ne'] at this
        linarith only [hsm.2.2.2.2.2.2.2.2, h10]
      refine ⟨hPi_d.differentiableAt.hasDerivAt, hWh_d.differentiableAt.hasDerivAt,
        hB_d.differentiableAt.hasDerivAt, hbh_diff.hasDerivAt, ?_,
        hPi_ratio.trans (hCder_e.trans hη_le_ηa), hbh_bd, hWd_bd, haeff_bd, hε_bd⟩
      rw [hB_d.deriv, hWh_d.deriv, haeff_eq t ht]; rfl
    -- Continuity of `w₀` and `F` on the moving region
    set D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Icc s₀ s_end ∧ bhf p.1 ≤ p.2 ∧ p.2 ≤ 8 * C.R / lamf p.1}
    have hw₀_c : ContinuousOn (Function.uncurry fun t x => profW ν (y.β t) x) D := by
      have hU_c : ContinuousOn (fun t => 8 * C.R / lamf t) (Icc s₀ s_end) :=
        continuousOn_const.div hlam_c fun t _ => (Real.exp_pos _).ne'
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_c
      set Xmax := max M 0
      have hWc := (hjoint ν hνI Xmax (le_max_right _ _)).2.2.1
      have hmap : ContinuousOn (fun p : ℝ × ℝ => (y.β p.1, p.2)) D :=
        ((hctx.cont_β.mono hsubE).comp (continuousOn_fst (s := D)) fun _ hp => hp.1).prodMk continuousOn_snd
      have hcomp := ContinuousOn.comp (g := fun q : ℝ × ℝ => profW ν q.1 q.2) (f := fun p : ℝ × ℝ => (y.β p.1, p.2))
        hWc hmap fun p hp => ⟨
          (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))).trans
            (hβge p.1 (hsub1 hp.1)),
          ⟨by linarith only [(hcut_all p.1 (hsub1 hp.1)).1, hp.2.1],
           hp.2.2.trans (((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM p.1 hp.1)).trans (le_max_left _ _))⟩⟩
      exact hcomp
    have hF_c : ContinuousOn (Function.uncurry fun t x => (y.state t).fullFuel ν ρ F x) D := by
      have hq_c : ContinuousOn (fun t => (y.state t).q * ν) (Icc s₀ s_end) :=
        ((hctx.cont_β.mono hsubE).div (hctx.cont_K.mono hsubE)
          (fun t ht => (hctx.K_pos t (hsubE ht)).ne')).mul continuousOn_const
      have hmap : ContinuousOn (fun p : ℝ × ℝ => (y.τ p.1, lamf p.1 * p.2)) D :=
        ((hctx.cont_τ.mono hsubE).comp (continuousOn_fst (s := D)) fun _ hp => hp.1).prodMk
          ((hlam_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).mul continuousOn_snd)
      have hcomp : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).fullFuel ν ρ F p.2) D :=
        (hq_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).mul
          (hctx.sol.cont_F.comp hmap fun p hp => ⟨hctx.τ_mem p.1 (hsubE hp.1), mem_univ _⟩)
      exact hcomp
    -- Apply `HotBarrier.hot_fuel_comparison` directly!
    have hmain := hreact (s₀ := s₀) (s₁ := s_end)
      (a := af) (Pi := Pif) (W := Wf) (B := Bf) (bh := bhf) (lam := lamf)
      (aeff := aeff_f) (ε := εf) (CFβ := fun t => CF * y.β t)
      (Pid := deriv Pif) (Wd := deriv Wf) (Bd := deriv Bf) (bhd := deriv bhf)
      (w₀ := fun t x => profW ν (y.β t) x)
      (wt := fun t x => (y.state t).speedE ν ρ * refSdotV ν (y.β t) x)
      (w1 := fun t x => profW' ν (y.β t) x)
      (w2 := fun t x => deriv (profW' ν (y.β t)) x)
      (F := fun t x => (y.state t).fullFuel ν ρ F x)
      (Ab := fun t x => profEvalE ν (y.β t) x * rawExp ρ (Bf t) ((y.state t).yh ν x) ((y.state t).rawZv ν ρ T x))
      hPi_c hW_c hB_c hbh_c hlam_c haeff_c
      (fun t ht => let d := hder_on t ht; ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1⟩)
      (fun t ht => by
        have hsm := hsmall_on t ht
        have hP0 : 0 < Pf t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t (hsub1 ht)).hPb
        have ha50 : (50000 : ℝ) ≤ af t := (hCF_all t (hsub1 ht)).ha
        have ha0 : 0 < af t := by linarith only [ha50]
        have hPi0 : 0 < Pif t := mul_pos (mul_pos (mul_pos hCstar ha0) (pow_pos hsm.2.2.2.1 2))
          (Real.rpow_pos_of_pos hP0 _)
        have hlam_sq : lamf t ^ 2 = Real.exp (Wf t - Bf t) := by
          show Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t) ^ 2 =
            Real.exp (calW (y.β t) + 2 * y.h t - chartB ρ (y.β t) (y.K t))
          rw [sq, ← Real.exp_add]; congr 1; ring
        exact ⟨hsm.2.2.2.2.1, hPi0, hsm.2.2.2.2.2.2.1, (hcut_all t (hsub1 ht)).1, Real.exp_pos _,
          hlam_sq, hsm.2.2.2.2.2.2.2.2⟩)
      (fun t ht => let d := hder_on t ht; ⟨d.2.2.2.2.2.1, d.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.2.2⟩)
      hw₀_c
      -- Profile estimates on `bhf t < x < 8 * C.R / lamf t`
      (fun t ht x hx1 hx2 => by
        have htI := Ioc_subset_Icc_self ht
        have ht1 := hsub1 htI
        have hte := hIoc_ext ht
        have hsm := hsmall_on t htI
        have hFc := hCF_all t ht1
        have hpt := hprof_all t ht1 x hx1.le
        obtain ⟨_, _, _, ⟨wd, hwd, hwd450⟩, hw'3, hxw, ⟨w'', hw'', hw''3⟩⟩ := hpt
        have hx_pos : 0 < x := lt_of_lt_of_le (by linarith only [(hcut_all t ht1).1]) hx1.le
        have hx_ge1 : 1 ≤ x := (hcut_all t ht1).1.trans hx1.le
        have hdβ : HasDerivAt y.β ((y.state t).speedE ν ρ * y.β t) t := by
          have h := (hctx.deriv_β t (Ioo_subset_Icc_self hte)).hasDerivAt (Icc_mem_nhds hte.1 hte.2)
          rwa [show (y.state t).phiBeta ν ρ = (y.state t).speedE ν ρ * y.β t from mul_comm _ _] at h
        have hwt_d : HasDerivAt (fun σ => profW ν (y.β σ) x) ((y.state t).speedE ν ρ * refSdotV ν (y.β t) x) t := by
          have h1 := hwd.comp t hdβ
          have hsd : refSdotV ν (y.β t) x = y.β t * wd := by unfold refSdotV refDot; rw [hwd.deriv]
          rw [hsd]; exact h1.congr_deriv (by ring)
        have hw1_d : HasDerivAt (profW ν (y.β t)) (profW' ν (y.β t) x) x := by
          have hβode : βode ≤ y.β t :=
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))).trans (hmisc_all t ht1)
          exact ((hode_all ν hνI (y.β t) hβode).1 x).2.2.1
        have hw2_d : HasDerivAt (profW' ν (y.β t)) (deriv (profW' ν (y.β t)) x) x := by
          rw [hw''.deriv]; exact hw''
        have hsc := hsc_main (y.state t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_left _ _)))).trans (hβge t ht1))
          (hH1 t ht1).1 (hH1 t ht1).2.1
          (le_trans (by linarith only [abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)] :
            |y.h t| ≤ |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ s_ext) t|) (hH1 t ht1).2.2.2.2)
        have hy_lo : -Bf t ≤ profW ν (y.β t) x - Wf t := hsc.1 x ⟨hx_pos.le, by
          show x ≤ 8 * (C.R / lamf t); linarith only [hx2, show 8 * (C.R / lamf t) = 8 * C.R / lamf t by ring]⟩
        have hy_hi : profW ν (y.β t) x - Wf t ≤ Bf t := by
          have hd0 : 0 ≤ refDepth ν (y.β t) x := hsc.2.1 x hx_pos.le
          have hh1 : |y.h t| ≤ 1 / 8 := by
            have := hsm.2.1.trans (min_le_right _ _)
            linarith only [this, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)]
          have hA : |sSup (profW ν (y.β t) '' Ici 0) - Wf t| ≤ 16 := by
            have h14 := (hrd ν hνI (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))).trans (hmisc_all t ht1))).2.2.2.1
            have hsp : sSup (profW ν (y.β t) '' Ici 0) - Wf t =
                (sSup (profW ν (y.β t) '' Ici 0) - calW (y.β t)) - 2 * y.h t := by
              unfold Wf ChartState.Wh; dsimp only [ChartTraj.state]; ring
            rw [hsp]
            have htri := abs_sub (sSup (profW ν (y.β t) '' Ici 0) - calW (y.β t)) (2 * y.h t)
            rw [abs_mul, abs_two] at htri; linarith only [htri, h14, hh1]
          have hB16 : 16 ≤ Bf t := by
            have h7 : 7 * y.β t * Real.log (y.β t) ≤ Bf t := hB7 (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
              (le_trans (le_max_right _ _) (le_max_left _ _)))).trans (hβge t ht1))
              (y.K t) (hctx.K_pos t (Ioo_subset_Icc_self hte)) (hH1 t ht1).2.1
            have hlog25 : 25 ≤ Real.log (y.β t) := by
              have h1 : Real.exp 25 ≤ y.β t := (le_trans (le_max_right _ _) (le_max_right _ _)).trans (hmisc_all t ht1)
              have hl := Real.log_le_log (Real.exp_pos 25) h1; rwa [Real.log_exp] at hl
            nlinarith only [h7, hlog25, hβ0_on t htI, hβstar2, hβge t ht1]
          have hyh_eq : profW ν (y.β t) x - Wf t = (sSup (profW ν (y.β t) '' Ici 0) - Wf t) - refDepth ν (y.β t) x := by
            unfold refDepth; ring
          linarith only [hyh_eq, (abs_le.mp hA).2, hd0, hB16]
        have hrem_bd : |(y.state t).speedE ν ρ * refSdotV ν (y.β t) x + aeff_f t * (x * profW' ν (y.β t) x + 2)| ≤
            η * af t := by
          have ha50 : (50000 : ℝ) ≤ af t := hFc.ha
          have ha1 : 1 ≤ af t := by linarith only [ha50]
          have ha0 : 0 < af t := by linarith only [ha1]
          have he0 : 0 ≤ (y.state t).speedE ν ρ := (hH1 t ht1).2.2.1
          have hwt_le : |(y.state t).speedE ν ρ * refSdotV ν (y.β t) x| ≤ η * af t / 4 := by
            have hsd : |refSdotV ν (y.β t) x| ≤ 450 := by unfold refSdotV refDot; rw [hwd.deriv]; exact hwd450
            have he1 : (y.state t).speedE ν ρ ≤ η / (2 * max Cder 450 + 1) := hsm.1.trans (min_le_left _ _)
            rw [abs_mul, abs_of_nonneg he0]
            have h1 : (y.state t).speedE ν ρ * |refSdotV ν (y.β t) x| ≤ η / (2 * max Cder 450 + 1) * 450 :=
              mul_le_mul he1 hsd (abs_nonneg _) (by positivity)
            have h2 : η / (2 * max Cder 450 + 1) * 450 ≤ η / 2 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
              nlinarith only [hη0, le_max_right Cder 450]
            have h3 : η / 2 ≤ η * af t / 4 := by nlinarith only [hη0, ha50]
            exact h1.trans (h2.trans h3)
          have haeff_le : |aeff_f t| ≤ 2 * af t := by
            have h1 := (hder_on t ht).2.2.2.2.2.2.2.2.1
            have hc : |y.cVelOn ν (Icc s₀ s_ext) t| ≤ 1 / 8 := by
              have := hsm.2.1.trans (min_le_right _ _)
              linarith only [this, abs_nonneg (y.state t).b, abs_nonneg (y.h t)]
            have htri := abs_add_le (af t) (y.cVelOn ν (Icc s₀ s_ext) t)
            rw [abs_of_pos ha0] at htri; dsimp only [aeff_f, af, ChartState.a, ChartTraj.state] at htri ha1 ⊢
            linarith only [htri, hc, ha1]
          have hxw_le : |x * profW' ν (y.β t) x + 2| ≤ 3 / af t := by
            have hx2 : 1 ≤ x ^ 2 := by nlinarith only [hx_ge1]
            have h1 : 2 / (af t * x ^ 2) ≤ 2 / af t := div_le_div_of_nonneg_left (by norm_num) ha0 (by nlinarith only [ha0, hx2])
            have hx74 : x ^ (-(7 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx_ge1 (by norm_num)
            have hPa : af t ≤ Pf t := by
              have hP4 : af t ^ 4 / 384 ≤ Pf t := Pstar_ge_pow4 ha1
              have h4 : af t ^ 4 = af t * af t ^ 3 := by ring
              have ha2 : 50000 ^ 2 ≤ af t ^ 2 := by nlinarith only [ha50]
              have ha3 : 50000 ^ 3 ≤ af t ^ 3 := by nlinarith only [ha50, ha2]
              nlinarith only [hP4, h4, ha3, ha50]
            have hPinv : Pf t ^ (-1 : ℝ) ≤ 1 / af t := by
              rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ ha0 hPa
            have h2 : Pf t ^ (-1 : ℝ) * x ^ (-(7 / 4 : ℝ)) ≤ 1 / af t :=
              (mul_le_of_le_one_right (Real.rpow_nonneg (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) hFc.hPb).le _) hx74).trans hPinv
            have hxw' : |x * profW' ν (y.β t) x + 2| ≤ 2 / (af t * x ^ 2) + Pf t ^ (-1 : ℝ) * x ^ (-(7 / 4 : ℝ)) := hxw
            have h3 : 2 / af t + 1 / af t = 3 / af t := by ring
            linarith only [hxw', h1, h2, h3]
          have hterm2 : |aeff_f t * (x * profW' ν (y.β t) x + 2)| ≤ 6 := by
            rw [abs_mul]
            have h1 := mul_le_mul haeff_le hxw_le (abs_nonneg _) (by positivity)
            have heq : 2 * af t * (3 / af t) = 6 := by field_simp [ha0.ne']; ring
            linarith only [h1, heq]
          have h6_le : (6 : ℝ) ≤ 3 * η * af t / 4 := by
            have h10 : 10 ≤ η * af t := by
              have := mul_le_mul_of_nonneg_left hsm.2.2.2.2.2.1 hη0.le
              rwa [mul_div_cancel₀ _ hη0.ne'] at this
            linarith only [h10]
          exact (abs_add_le _ _).trans (by linarith only [hwt_le, hterm2, h6_le])
        exact ⟨hwt_d, hw1_d, hw2_d, hy_lo, hy_hi, hw'3, by rw [hw''.deriv]; exact hw''3, hrem_bd⟩)
      -- Asymptotic / scalar bounds `hasym` on `Icc s₀ s_end`
      (fun t ht => by
        have ht1 := hsub1 ht
        have hFc := hCF_all t ht1
        have hβt := hβge t ht1
        have hsm := hsmall_on t ht
        have hH := hH1 t ht1
        have ha50 : (50000 : ℝ) ≤ af t := hFc.ha
        have ha1 : 1 ≤ af t := by linarith only [ha50]
        have ha0 : 0 < af t := by linarith only [ha1]
        have hP0 : 0 < Pf t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) hFc.hPb
        have hK0 := hctx.K_pos t (hsubE ht)
        have hc₁0 : 0 < (1 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ := Real.rpow_pos_of_pos (by positivity) _
        have hBlow : (1 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ * (y.β t) ^ pExp ρ ≤ Bf t := by
          unfold Bf ChartState.B chartB
          rw [← Real.mul_rpow (by positivity) (hβ0_on t ht).le]
          apply Real.rpow_le_rpow (mul_nonneg (by positivity) (hβ0_on t ht).le) _ hp0.le
          rw [one_div, inv_mul_eq_div]
          exact div_le_div_of_nonneg_left (hβ0_on t ht).le (mul_pos hρ0 hK0) (mul_le_mul_of_nonneg_left hH.2.1 hρ0.le)
        have hBbig : (max (max KB Cy) 20 + 2 * |Real.log (8 * C.R)| + 100) * af t ≤ Bf t := by
          have h := hBbig_ev (y.β t) ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_left _ _)))).trans hβt) (af t) ha0.le hFc.halog
          rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hc₁0] at h
          exact h.trans (by rw [mul_comm]; exact hBlow)
        have h8Xi_ge : bhf t ≤ 8 * C.R / lamf t := by
          have hbh2 := (hcut_all t ht1).2.1
          have hlogβ : 25 ≤ Real.log (y.β t) := by
            have h1 : Real.exp 25 ≤ y.β t := (le_trans (le_max_right _ _) (le_max_right _ _)).trans (hmisc_all t ht1)
            have hl := Real.log_le_log (Real.exp_pos 25) h1; rwa [Real.log_exp] at hl
          have hloga : Real.log (y.β t) ≤ af t := hFc.hloga
          have hW4 : |Wf t| ≤ 6 * af t := by
            have hll : Real.log (Real.log (y.β t)) ≤ Real.log (y.β t) := by
              linarith only [Real.log_le_sub_one_of_pos (by linarith only [hlogβ] : 0 < Real.log (y.β t))]
            have hh1 : |y.h t| ≤ 1 / 8 := by
              have := hsm.2.1.trans (min_le_right _ _)
              linarith only [this, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)]
            have hll0 : 0 ≤ Real.log (Real.log (y.β t)) := Real.log_nonneg (by linarith only [hlogβ])
            rw [abs_le]; constructor <;> (unfold Wf ChartState.Wh calW; dsimp only [ChartTraj.state]) <;>
              linarith only [hlogβ, hll, hll0, hloga, (abs_le.mp hh1).1, (abs_le.mp hh1).2, ha1]
          have hlam_le : lamf t ≤ 4 * C.R := by
            have h1 : (Wf t - Bf t) / 2 ≤ Real.log (4 * C.R) := by
              have hl : Real.log (8 * C.R) = Real.log 2 + Real.log (4 * C.R) := by
                rw [show 8 * C.R = 2 * (4 * C.R) by ring, Real.log_mul two_ne_zero (by linarith only [C.hR_pos])]
              have hl2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
              have hKB_nn : 0 ≤ max (max KB Cy) 20 := le_trans (by norm_num) (le_max_right _ _)
              nlinarith only [hBbig, (abs_le.mp hW4).2, hl, hl2, neg_abs_le (Real.log (8 * C.R)), abs_nonneg (Real.log (8 * C.R)), hKB_nn, ha1]
            have he := Real.exp_le_exp.mpr h1
            rwa [Real.exp_log (by linarith only [C.hR_pos]), show Real.exp ((Wf t - Bf t) / 2) = lamf t by
              show _ = Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t)
              unfold Wf Bf ChartState.Wh ChartState.B; dsimp only [ChartTraj.state]; congr 1; ring] at he
          have hlam0 : 0 < lamf t := Real.exp_pos _
          have h2le : 2 ≤ 8 * C.R / lamf t := by
            rw [le_div_iff₀ hlam0]; linarith only [hlam_le]
          exact hbh2.trans h2le
        have hsc := hsc_main (y.state t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_left _ _)))).trans hβt) hH.1 hH.2.1
          (le_trans (by linarith only [abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)] :
            |y.h t| ≤ |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ s_ext) t|) hH.2.2.2.2)
        have hlam0 : 0 < lamf t := Real.exp_pos _
        have hy_end_lo : -Bf t ≤ profW ν (y.β t) (8 * C.R / lamf t) - Wf t :=
          hsc.1 (8 * C.R / lamf t) ⟨div_nonneg (by linarith only [C.hR_pos]) hlam0.le,
            by show 8 * C.R / lamf t ≤ 8 * (C.R / lamf t); rw [mul_div_assoc]⟩
        have hy_end_hi : profW ν (y.β t) (8 * C.R / lamf t) - Wf t ≤ -Bf t + Cy * af t := by
          have hwlog := (hprof_all t ht1 (8 * C.R / lamf t) h8Xi_ge).2.2.1
          have hloglam : Real.log (lamf t) = (Wf t - Bf t) / 2 := by
            show Real.log (Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t)) = _
            rw [Real.log_exp]; unfold Wf Bf ChartState.Wh ChartState.B; dsimp only [ChartTraj.state]; ring
          have hlogdiv : Real.log (8 * C.R / lamf t) = Real.log (8 * C.R) - (Wf t - Bf t) / 2 := by
            rw [Real.log_div (by linarith only [C.hR_pos]) hlam0.ne', hloglam]
          have h2logP : 2 * Real.log (Pf t) - Wf t ≤ 2 * af t + 2 := by
            have hlogP_le : Real.log (Pf t) ≤ af t := hFc.hlogP
            have hlogβ : 25 ≤ Real.log (y.β t) := by
              have h1 : Real.exp 25 ≤ y.β t := (le_trans (le_max_right _ _) (le_max_right _ _)).trans (hmisc_all t ht1)
              have hl := Real.log_le_log (Real.exp_pos 25) h1; rwa [Real.log_exp] at hl
            have hW_nn : -1 ≤ Wf t := by
              have hh1 : |y.h t| ≤ 1 / 8 := by
                have := hsm.2.1.trans (min_le_right _ _)
                linarith only [this, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)]
              have hll0 : 0 ≤ Real.log (Real.log (y.β t)) := Real.log_nonneg (by linarith only [hlogβ])
              unfold Wf ChartState.Wh calW; dsimp only [ChartTraj.state]; linarith only [hlogβ, hll0, (abs_le.mp hh1).1]
            linarith only [hlogP_le, hW_nn]
          have hl50 : Real.log 50 ≤ 4 := by
            have h1 : (50 : ℝ) < Real.exp 4 := by
              have he : (2.7 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
              have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
              have he2 : (2.7 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith only [he]
              have he4 : (2.7 : ℝ) ^ 4 < Real.exp 1 ^ 4 := by nlinarith only [he2]
              rw [h4]; linarith only [he4]
            have hl := Real.log_lt_log (by norm_num) h1; rw [Real.log_exp] at hl; exact hl.le
          rw [hlogdiv] at hwlog
          have h1 : profW ν (y.β t) (8 * C.R / lamf t) -
              (2 * Real.log (Pf t) - 2 * (Real.log (8 * C.R) - (Wf t - Bf t) / 2)) ≤ Real.log 50 :=
            (abs_le.mp hwlog).2
          have hlogP_le : Real.log (Pf t) ≤ af t := hFc.hlogP
          dsimp only [Cy]; nlinarith only [h1, hlogP_le, hl50, neg_le_abs (Real.log (8 * C.R)), abs_nonneg (Real.log (8 * C.R)), ha1]
        have hW_bd : |Wf t| ≤ 6 * af t := by
          have hlogβ : 25 ≤ Real.log (y.β t) := by
            have h1 : Real.exp 25 ≤ y.β t := (le_trans (le_max_right _ _) (le_max_right _ _)).trans (hmisc_all t ht1)
            have hl := Real.log_le_log (Real.exp_pos 25) h1; rwa [Real.log_exp] at hl
          have hll : Real.log (Real.log (y.β t)) ≤ Real.log (y.β t) := by
            linarith only [Real.log_le_sub_one_of_pos (by linarith only [hlogβ] : 0 < Real.log (y.β t))]
          have hh1 : |y.h t| ≤ 1 / 8 := by
            have := hsm.2.1.trans (min_le_right _ _)
            linarith only [this, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)]
          have hll0 : 0 ≤ Real.log (Real.log (y.β t)) := Real.log_nonneg (by linarith only [hlogβ])
          have hloga : Real.log (y.β t) ≤ af t := hFc.hloga
          rw [abs_le]; constructor <;> (unfold Wf ChartState.Wh calW; dsimp only [ChartTraj.state]) <;>
            linarith only [hlogβ, hll, hll0, hloga, (abs_le.mp hh1).1, (abs_le.mp hh1).2, ha1]
        have hPi_lo : -(CPi * af t) ≤ Real.log (Pif t) := by
          have hβp0 : 0 < (y.β t) ^ (1 - pExp ρ) := Real.rpow_pos_of_pos (hβ0_on t ht) _
          have hδ_lo : cδ * (y.β t) ^ (1 - pExp ρ) ≤ δf t := by
            unfold δf deltaScale cδ
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul (Nδ.eval_ge_const ha0.le) (M₀.eval_ge_const ha0.le)
              M₀.pos_zero.le (Nδ.eval_nonneg ha0.le)) hβp0.le
          have hPi_ge : (Cstar * cδ ^ 2) * (y.β t) ^ (2 * (1 - pExp ρ)) * (Pf t) ^ (-C.Jf) ≤ Pif t := by
            have h1 : cδ ^ 2 * (y.β t) ^ (2 * (1 - pExp ρ)) ≤ δf t ^ 2 := by
              have hsq := pow_le_pow_left₀ (mul_nonneg hcδ0.le hβp0.le) hδ_lo 2
              rw [mul_pow, ← Real.rpow_natCast ((y.β t) ^ (1 - pExp ρ)) 2, ← Real.rpow_mul (hβ0_on t ht).le] at hsq
              simpa [mul_comm] using hsq
            have h2 : Cstar * (cδ ^ 2 * (y.β t) ^ (2 * (1 - pExp ρ))) ≤ Cstar * af t * δf t ^ 2 := by
              have h3 : cδ ^ 2 * (y.β t) ^ (2 * (1 - pExp ρ)) ≤ af t * δf t ^ 2 :=
                h1.trans (le_mul_of_one_le_left (sq_nonneg _) ha1)
              have := mul_le_mul_of_nonneg_left h3 hCstar.le; linarith only [this]
            have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hP0 (-C.Jf)).le
            linarith only [h3]
          have hCc0 : 0 < Cstar * cδ ^ 2 := mul_pos hCstar (pow_pos hcδ0 2)
          have hβ2p0 : 0 < (y.β t) ^ (2 * (1 - pExp ρ)) := Real.rpow_pos_of_pos (hβ0_on t ht) _
          have hPJ0 : 0 < (Pf t) ^ (-C.Jf) := Real.rpow_pos_of_pos hP0 _
          have hl := Real.log_le_log (mul_pos (mul_pos hCc0 hβ2p0) hPJ0) hPi_ge
          rw [Real.log_mul (mul_pos hCc0 hβ2p0).ne' hPJ0.ne',
            Real.log_mul hCc0.ne' hβ2p0.ne',
            Real.log_rpow (hβ0_on t ht), Real.log_rpow hP0] at hl
          have hlogC : |Real.log (Cstar * cδ ^ 2)| + 20 ≤ af t :=
            ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans (hlogβ_all t ht1)).trans hFc.hloga
          have hlogβ0 : 0 ≤ Real.log (y.β t) := Real.log_nonneg (by linarith only [hFc.hβ])
          have hlogβ_le : Real.log (y.β t) ≤ af t := hFc.hloga
          have hlogP_le : Real.log (Pf t) ≤ af t := hFc.hlogP
          have h1 : -(2 * pExp ρ * af t) ≤ 2 * (1 - pExp ρ) * Real.log (y.β t) := by
            nlinarith only [hp1, hlogβ0, hlogβ_le]
          have h2 : -(C.Jf * af t) ≤ -C.Jf * Real.log (Pf t) := by nlinarith only [hJf0, hlogP_le]
          have h3 : -(af t) ≤ Real.log (Cstar * cδ ^ 2) := by linarith only [neg_abs_le (Real.log (Cstar * cδ ^ 2)), hlogC]
          dsimp only [CPi]; linarith only [hl, h1, h2, h3, ha1]
        have hCFβ_hi : Real.log (CF * y.β t) ≤ Cβ * af t := by
          rw [Real.log_mul hCF0.ne' (hβ0_on t ht).ne']
          have hloga : Real.log (y.β t) ≤ af t := hFc.hloga
          dsimp only [Cβ]; nlinarith only [le_abs_self (Real.log CF), abs_nonneg (Real.log CF), hloga, ha1]
        have hCyB : Cy * af t ≤ Bf t := by
          have : Cy ≤ max (max KB Cy) 20 + 2 * |Real.log (8 * C.R)| + 100 := by
            have h1 : Cy ≤ max (max KB Cy) 20 := le_trans (le_max_right KB Cy) (le_max_left _ _)
            linarith only [h1, abs_nonneg (Real.log (8 * C.R))]
          nlinarith only [this, hBbig, ha0]
        have hKBB : KB * af t ≤ Bf t := by
          have : KB ≤ max (max KB Cy) 20 + 2 * |Real.log (8 * C.R)| + 100 := by
            have h1 : KB ≤ max (max KB Cy) 20 := le_trans (le_max_left KB Cy) (le_max_left _ _)
            linarith only [h1, abs_nonneg (Real.log (8 * C.R))]
          nlinarith only [this, hBbig, ha0]
        exact ⟨hy_end_lo, hy_end_hi, hCyB, hW_bd, hPi_lo, mul_pos hCF0 (hβ0_on t ht), hCFβ_hi, hKBB⟩)
      hF_c
      -- PDE for `fullFuel` on `Ioc s₀ s_end`
      (fun t ht x hx1 hx2 => by
        have htI := Ioc_subset_Icc_self ht
        have ht1 := hsub1 htI
        have hsm := hsmall_on t htI
        have hτpos := (chartCtx_tau_pos_Ioc hctx hlt hs1e hτ0 t ⟨(hIoc_sub ht).1, (hIoc_sub ht).2.le⟩).1
        obtain ⟨Φx, Φxx, hΦx, hΦxx, hΦs⟩ := (hraw ν hνI (chartCtx_toDynCold_sub hctx hlt hs1e) t (hIoc_sub ht)
          ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))).trans
            (hβge t ht1))
          (hctx.K_pos t (Ioo_subset_Icc_self (hIoc_ext ht))) hτpos hsm.2.2.2.2.2.2.2.1 x).1
        have hd1 : deriv ((y.state t).fullFuel ν ρ F) =ᶠ[𝓝 x] Φx := hΦx.mono fun z hz => hz.deriv
        have hΦxx' := hΦxx.congr_of_eventuallyEq hd1
        have hΦx0 := hΦx.self_of_nhds
        refine ⟨hΦs.differentiableAt, hΦx0.differentiableAt, hΦxx'.differentiableAt, ?_, ?_⟩
        · rw [hΦs.deriv, hΦxx'.deriv, hΦx0.deriv, haeff_eq t ht]
          have hEeq : Real.exp (refW canonK canonK' ν (y.β t) x) = profEvalE ν (y.β t) x := rfl
          have hyheq : refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t = (y.state t).yh ν x := by
            show profW ν (y.β t) x - calW (y.β t) - 2 * y.h t = profW ν (y.β t) x - (calW (y.β t) + 2 * y.h t); ring
          rw [hEeq, hyheq]; rfl
        · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      -- Fuel cap `0 ≤ fullFuel ≤ CF * β`
      (fun t ht x _ _ => by
        have hH := hH1 t (hsub1 ht)
        have hF := hFcap (y.τ t) (hctx.τ_mem t (hsubE ht)) (lamf t * x)
        have hq0 : 0 < (y.state t).q := div_pos (hβ0_on t ht) (hctx.K_pos t (hsubE ht))
        refine ⟨mul_nonneg (mul_nonneg hq0.le hν0.le) hF.1, ?_⟩
        show (y.β t / y.K t) * ν * F (y.τ t) (lamf t * x) ≤ CF * y.β t
        have hKm2 : 0 < C.Kminus / 2 := by linarith only [C.hKminus_pos]
        have h1 : y.β t / y.K t ≤ y.β t / (C.Kminus / 2) :=
          div_le_div_of_nonneg_left (hβ0_on t ht).le hKm2 hH.1
        have h2 : (y.β t / y.K t) * ν * F (y.τ t) (lamf t * x) ≤ (y.β t / (C.Kminus / 2)) * 1 * Cbd :=
          mul_le_mul (mul_le_mul h1 hν2.le hν0.le (div_nonneg (hβ0_on t ht).le hKm2.le)) hF.2 hF.1
            (mul_nonneg (div_nonneg (hβ0_on t ht).le hKm2.le) zero_le_one)
        have h3 : (y.β t / (C.Kminus / 2)) * 1 * Cbd = (2 * Cbd / C.Kminus) * y.β t := by ring
        nlinarith only [h2, h3, le_max_left (2 * Cbd / C.Kminus) 1, hβ0_on t ht])
      -- Inner boundary `fullFuel t (bh t) ≤ hotBar ... t (bh t)` from `(R4)` `htrace`!
      (fun t ht => by
        have ht1 := hsub1 ht
        have hFc := hCF_all t ht1
        have hβt := hβge t ht1
        have hbh1 : 1 ≤ bhf t := (hcut_all t ht1).1
        have hbh2 : bhf t ≤ 2 := (hcut_all t ht1).2.1
        have hbh0 : 0 < bhf t := by linarith only [hbh1]
        have hP0 : 0 < Pf t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) hFc.hPb
        have hP1 : 1 ≤ Pf t := le_trans (by norm_num : (1 : ℝ) ≤ 10 ^ 8) hFc.hPb
        have ha50 : (50000 : ℝ) ≤ af t := hFc.ha
        have ha1 : 1 ≤ af t := by linarith only [ha50]
        have ha0 : 0 < af t := by linarith only [ha1]
        have htr := htrace t ht1
        -- `hotBar = Pif t * (E0(bh))⁻¹`
        rw [hotBar_eq hbh0 hbh0, div_self hbh0.ne', Real.one_rpow, mul_one, hbL_eq_QBf, Real.exp_add]
        have hQeq : QBf (ρ : ℝ) (Bf t) (profW ν (y.β t) (bhf t) - Wf t) =
            lawQB ρ (Bf t) ((y.state t).yh ν (bhf t)) := by
          unfold QBf lawQB ChartState.yh; dsimp only [Wf, ChartTraj.state]; rw [Real.rpow_natCast]
        rw [hQeq]
        -- Upper bound `E(bh) ≤ 6 P^2` and `lawQB ρ B (yh(bh)) ≤ 1`
        have hE_hi : Real.exp (profW ν (y.β t) (bhf t)) ≤ 6 * Pf t ^ 2 := by
          have h1 := (hprof_all t ht1 (bhf t) le_rfl).2.1
          have hsq : 1 ≤ bhf t ^ 2 := by nlinarith only [hbh1]
          exact h1.trans (div_le_self (by positivity) hsq)
        have hQ_le1 : lawQB ρ (Bf t) ((y.state t).yh ν (bhf t)) ≤ 1 := by
          have hB_ge : (2 : ℝ) ^ ρ * 3600 + 100 ≤ Bf t := by
            have h1 : (2 : ℝ) ^ ρ * 3600 + 100 ≤ y.β t :=
              (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))).trans (hmisc_all t ht1)
            have h7 : 7 * y.β t * Real.log (y.β t) ≤ Bf t := hB7 (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
              (le_trans (le_max_right _ _) (le_max_left _ _)))).trans hβt)
              (y.K t) (hctx.K_pos t (hsubE ht)) (hH1 t ht1).2.1
            have hlog1 : 1 ≤ Real.log (y.β t) := by
              have h2 : Real.exp 25 ≤ y.β t := (le_trans (le_max_right _ _) (le_max_right _ _)).trans (hmisc_all t ht1)
              have hl := Real.log_le_log (Real.exp_pos 25) h2; rw [Real.log_exp] at hl; linarith only [hl]
            nlinarith only [h1, h7, hlog1, hβ0_on t ht]
          have hB0 : 0 < Bf t := lt_of_lt_of_le (by positivity) hB_ge
          have hyh_le60 : |(y.state t).yh ν (bhf t)| ≤ 60 := by
            have hsc := hsc_main (y.state t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_max_left _ _)))).trans hβt) (hH1 t ht1).1 (hH1 t ht1).2.1
              (le_trans (by linarith only [abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)] :
                |y.h t| ≤ |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ s_ext) t|) (hH1 t ht1).2.2.2.2)
            have hh1 : |y.h t| ≤ 1 / 8 := by
              have := (hsmall_on t ht).2.1.trans (min_le_right _ _)
              linarith only [this, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)]
            have hA : |sSup (profW ν (y.β t) '' Ici 0) - Wf t| ≤ 16 := by
              have h14 := (hrd ν hνI (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
                (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))).trans (hmisc_all t ht1))).2.2.2.1
              have hsp : sSup (profW ν (y.β t) '' Ici 0) - Wf t =
                  (sSup (profW ν (y.β t) '' Ici 0) - calW (y.β t)) - 2 * y.h t := by
                unfold Wf ChartState.Wh; dsimp only [ChartTraj.state]; ring
              rw [hsp]
              have htri := abs_sub (sSup (profW ν (y.β t) '' Ici 0) - calW (y.β t)) (2 * y.h t)
              rw [abs_mul, abs_two] at htri; linarith only [htri, h14, hh1]
            have hd_hi : refDepth ν (y.β t) (bhf t) ≤ 40 := by
              have hwlog := (hprof_all t ht1 (bhf t) le_rfl).2.2.1
              have hwf_hi : sSup (profW ν (y.β t) '' Ici 0) ≤ 2 * Real.log (Pf t) + 10 := by
                have h1 : |sSup (profW ν (y.β t) '' Ici 0) - 2 * Real.log (Pf t)| ≤ 10 :=
                  (hrd ν hνI (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
                    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))).trans (hmisc_all t ht1))).2.2.1
                linarith only [(abs_le.mp h1).2]
              have hlogbh : Real.log (bhf t) ≤ 1 := by
                linarith only [Real.log_le_sub_one_of_pos hbh0, hbh2]
              have hlog50 : Real.log 50 ≤ 4 := by
                have he : (2.7 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
                have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
                have he2 : (2.7 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith only [he]
                have he4 : (2.7 : ℝ) ^ 4 < Real.exp 1 ^ 4 := by nlinarith only [he2]
                have h50 : (50 : ℝ) < Real.exp 4 := by rw [h4]; linarith only [he4]
                have hl := Real.log_lt_log (by norm_num) h50; rw [Real.log_exp] at hl; exact hl.le
              have hw_lo : -Real.log 50 ≤ profW ν (y.β t) (bhf t) - (2 * Real.log (Pf t) - 2 * Real.log (bhf t)) :=
                (abs_le.mp hwlog).1
              unfold refDepth; linarith only [hwf_hi, hw_lo, hlogbh, hlog50]
            have hd0 : 0 ≤ refDepth ν (y.β t) (bhf t) := hsc.2.1 (bhf t) hbh0.le
            have hyh_eq : (y.state t).yh ν (bhf t) = (sSup (profW ν (y.β t) '' Ici 0) - Wf t) - refDepth ν (y.β t) (bhf t) := by
              unfold ChartState.yh refDepth; dsimp only [Wf, ChartTraj.state]; ring
            rw [hyh_eq, abs_le]; constructor <;> linarith only [(abs_le.mp hA).1, (abs_le.mp hA).2, hd0, hd_hi]
          -- `lawQB ρ B z ≤ 2^ρ * z^2 / B ≤ 1`
          have hQsq : lawQB ρ (Bf t) ((y.state t).yh ν (bhf t)) ≤
              (2 : ℝ) ^ ρ * ((y.state t).yh ν (bhf t)) ^ 2 / Bf t := by
            have hρ1 : 1 ≤ ρ := by omega
            have hz_le : |(y.state t).yh ν (bhf t)| ≤ (ρ : ℝ) * Bf t := by
              have h2ρ : (2 : ℝ) ≤ (2 : ℝ) ^ ρ := by
                have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hρ1; simpa using this
              nlinarith only [hyh_le60, hB_ge, h2ρ, hρ2]
            -- Elementary geometric expansion identical to `DynV2.lawQB_le_sq`
            set u := (y.state t).yh ν (bhf t) / ((ρ : ℝ) * Bf t)
            have hρB0 : 0 < (ρ : ℝ) * Bf t := mul_pos hρ0 hB0
            have hu : |u| ≤ 1 := by
              rw [abs_div, abs_of_pos hρB0, div_le_one hρB0]; exact hz_le
            have hgeom : ∀ k : ℕ, (1 + u) ^ k - 1 = u * ∑ j ∈ Finset.range k, (1 + u) ^ j := fun k => by
              rw [← geom_sum_mul (1 + u) k]; ring
            have e : (1 + u) ^ ρ - 1 - ρ * u = u ^ 2 * ∑ k ∈ Finset.range ρ, ∑ j ∈ Finset.range k, (1 + u) ^ j := by
              have e1 : (1 + u) ^ ρ - 1 - ρ * u = u * ∑ k ∈ Finset.range ρ, ((1 + u) ^ k - 1) := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, hgeom ρ]; ring
              rw [e1]; simp_rw [hgeom]; rw [← Finset.mul_sum]; ring
            have hsum : ∑ k ∈ Finset.range ρ, ∑ j ∈ Finset.range k, (1 + u) ^ j ≤ (ρ : ℝ) ^ 2 * 2 ^ ρ := by
              calc ∑ k ∈ Finset.range ρ, ∑ j ∈ Finset.range k, (1 + u) ^ j
                  ≤ ∑ k ∈ Finset.range ρ, ∑ j ∈ Finset.range k, (2 : ℝ) ^ ρ :=
                    Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun j hj => by
                      simp only [Finset.mem_range] at hk hj
                      exact (pow_le_pow_left₀ (by linarith only [neg_abs_le u, hu])
                        (by linarith only [le_abs_self u, hu]) j).trans
                        (pow_le_pow_right₀ (by norm_num) (by omega))
                _ = ∑ k ∈ Finset.range ρ, (k : ℝ) * 2 ^ ρ := by simp [Finset.sum_const, Finset.card_range]
                _ ≤ ∑ k ∈ Finset.range ρ, (ρ : ℝ) * 2 ^ ρ :=
                    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
                      (by exact_mod_cast (Finset.mem_range.mp hk).le) (by positivity)
                _ = (ρ : ℝ) ^ 2 * 2 ^ ρ := by simp [Finset.sum_const, Finset.card_range]; ring
            have h1 : (1 + u) ^ ρ - 1 - ρ * u ≤ (ρ : ℝ) ^ 2 * 2 ^ ρ * u ^ 2 := by
              rw [e]; exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg u)).trans_eq (by ring)
            have hBt : Bf t * (ρ * u) = (y.state t).yh ν (bhf t) := by dsimp only [u]; field_simp [hρ0.ne', hB0.ne']
            calc lawQB ρ (Bf t) ((y.state t).yh ν (bhf t))
                = Bf t * ((1 + u) ^ ρ - 1 - ρ * u) := by unfold lawQB; dsimp only [u]; linear_combination hBt
              _ ≤ Bf t * ((ρ : ℝ) ^ 2 * 2 ^ ρ * u ^ 2) := mul_le_mul_of_nonneg_left h1 hB0.le
              _ = 2 ^ ρ * ((y.state t).yh ν (bhf t)) ^ 2 / Bf t := by dsimp only [u]; field_simp [hρ0.ne', hB0.ne']
          have hsq60 : ((y.state t).yh ν (bhf t)) ^ 2 ≤ 3600 := by
            rw [← sq_abs]; nlinarith only [hyh_le60, abs_nonneg ((y.state t).yh ν (bhf t))]
          exact hQsq.trans ((div_le_one hB0).mpr (by
            have := mul_le_mul_of_nonneg_left hsq60 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ρ)
            linarith only [this, hB_ge]))
        have hE0_hi : Real.exp (profW ν (y.β t) (bhf t)) * Real.exp (lawQB ρ (Bf t) ((y.state t).yh ν (bhf t))) ≤
            6 * Real.exp 1 * Pf t ^ 2 := by
          have := mul_le_mul hE_hi (Real.exp_le_exp.mpr hQ_le1) (Real.exp_pos _).le (by positivity)
          linarith only [this]
        have hβp0 : 0 < (y.β t) ^ (1 - pExp ρ) := Real.rpow_pos_of_pos (hβ0_on t ht) _
        have hδ_lo : cδ * (y.β t) ^ (1 - pExp ρ) ≤ δf t := by
          unfold δf deltaScale cδ; rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (Nδ.eval_ge_const ha0.le) (M₀.eval_ge_const ha0.le)
            M₀.pos_zero.le (Nδ.eval_nonneg ha0.le)) hβp0.le
        have hδ2_lo : cδ ^ 2 * (y.β t) ^ 2 * (Pf t) ^ (-(2 * pExp ρ)) ≤ δf t ^ 2 := by
          have hsq := pow_le_pow_left₀ (mul_nonneg hcδ0.le hβp0.le) hδ_lo 2
          have hsplit : ((y.β t) ^ (1 - pExp ρ)) ^ 2 = (y.β t) ^ 2 * (y.β t) ^ (-(2 * pExp ρ)) := by
            rw [← Real.rpow_natCast ((y.β t) ^ (1 - pExp ρ)) 2, ← Real.rpow_mul (hβ0_on t ht).le,
              ← Real.rpow_natCast (y.β t) 2, ← Real.rpow_add (hβ0_on t ht)]
            congr 1; push_cast; ring
          rw [mul_pow, hsplit, ← mul_assoc] at hsq
          have hPβ : (Pf t) ^ (-(2 * pExp ρ)) ≤ (y.β t) ^ (-(2 * pExp ρ)) :=
            Real.rpow_le_rpow_of_nonpos (hβ0_on t ht) hFc.hPβ (by linarith only [hp0])
          exact (mul_le_mul_of_nonneg_left hPβ (by positivity)).trans hsq
        have hP2_le : Pf t ^ 2 ≤ 4 * (y.β t) ^ 2 * af t ^ 2 := by
          have h1 : Pf t ≤ 2 * y.β t * af t := hFc.hPβa
          have hsq := pow_le_pow_left₀ hP0.le h1 2; linarith only [hsq]
        have hAbar_le : 100 * Real.exp 2 / (Cstar * cδ ^ 2) * af t ≤ Pf t := by
          have ha_ge : A_bar ≤ af t :=
            ((le_trans (le_max_right _ _) (le_max_left _ _)).trans (hlogβ_all t ht1)).trans hFc.hloga
          have hbig := hAbar (af t) ha_ge
          have hexpP : Real.exp (1 / 2 * af t) ≤ Pf t := by
            rw [show (1 / 2 : ℝ) * af t = af t / 2 by ring]; exact hFc.hexpP
          have h1 : 100 * Real.exp 2 / (Cstar * cδ ^ 2) * af t ≤
              (100 * Real.exp 2 / (Cstar * cδ ^ 2) + 1) * (af t + 1) ^ 1 := by
            have hc_nn : 0 ≤ 100 * Real.exp 2 / (Cstar * cδ ^ 2) := by positivity
            rw [pow_one]; nlinarith only [ha1, hc_nn]
          exact h1.trans (hbig.trans hexpP)
        have hPpow_step : Pf t ^ (-(C.Jf + 5)) ≤ Pf t ^ (-C.Jf) * Pf t ^ (-(2 * pExp ρ)) * (Pf t)⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hP0, ← Real.rpow_add hP0]
          exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hp_le2])
        -- Combine: `P^{-(Jf+5)} * E0(bh) ≤ Pif t`
        have hE0_pos : 0 < Real.exp (profW ν (y.β t) (bhf t)) *
            Real.exp (lawQB ρ (Bf t) ((y.state t).yh ν (bhf t))) := mul_pos (Real.exp_pos _) (Real.exp_pos _)
        refine htr.trans ?_
        rw [← div_eq_mul_inv, le_div_iff₀ hE0_pos]
        have h1 : Pf t ^ (-(C.Jf + 5)) * (Real.exp (profW ν (y.β t) (bhf t)) *
              Real.exp (lawQB ρ (Bf t) ((y.state t).yh ν (bhf t)))) ≤
            Pf t ^ (-C.Jf) * Pf t ^ (-(2 * pExp ρ)) * (Pf t)⁻¹ * (6 * Real.exp 1 * Pf t ^ 2) :=
          mul_le_mul hPpow_step hE0_hi hE0_pos.le (by positivity)
        have h2 : Pf t ^ (-C.Jf) * Pf t ^ (-(2 * pExp ρ)) * (Pf t)⁻¹ * (6 * Real.exp 1 * Pf t ^ 2) =
            (6 * Real.exp 1 / Pf t) * (Pf t ^ 2 * Pf t ^ (-(2 * pExp ρ)) * Pf t ^ (-C.Jf)) := by
          field_simp [hP0.ne']
        have h3 : 6 * Real.exp 1 / Pf t ≤ Cstar * cδ ^ 2 / (4 * af t) := by
          rw [div_le_div_iff₀ hP0 (by positivity)]
          have h4 := mul_le_mul_of_nonneg_left hAbar_le (by positivity : (0 : ℝ) ≤ Cstar * cδ ^ 2)
          have h4eq : Cstar * cδ ^ 2 * (100 * Real.exp 2 / (Cstar * cδ ^ 2) * af t) = 100 * Real.exp 2 * af t := by
            field_simp [hCstar.ne', hcδ0.ne']
          rw [h4eq] at h4
          have he12 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
          nlinarith only [h4, he12, ha0, Real.exp_pos 2]
        have h4 : (Cstar * cδ ^ 2 / (4 * af t)) * (4 * (y.β t) ^ 2 * af t ^ 2 * Pf t ^ (-(2 * pExp ρ)) * Pf t ^ (-C.Jf)) =
            Cstar * af t * (cδ ^ 2 * (y.β t) ^ 2 * Pf t ^ (-(2 * pExp ρ))) * Pf t ^ (-C.Jf) := by
          field_simp [ha0.ne']
        have h5 : (6 * Real.exp 1 / Pf t) * (Pf t ^ 2 * Pf t ^ (-(2 * pExp ρ)) * Pf t ^ (-C.Jf)) ≤
            (Cstar * cδ ^ 2 / (4 * af t)) * (4 * (y.β t) ^ 2 * af t ^ 2 * Pf t ^ (-(2 * pExp ρ)) * Pf t ^ (-C.Jf)) :=
          mul_le_mul h3 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP2_le (by positivity)) (by positivity))
            (by positivity) (by positivity)
        have h6 : Cstar * af t * (cδ ^ 2 * (y.β t) ^ 2 * Pf t ^ (-(2 * pExp ρ))) * Pf t ^ (-C.Jf) ≤ Pif t := by
          dsimp only [Pif]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ2_lo (by positivity)) (by positivity)
        linarith only [h1, h2, h4, h5, h6])
      -- Initial domination at `s₀` from `hinit`!
      (fun x hx1 hx2 => by
        have hxI : x ∈ Icc (cutPoint C.Kh ((y.state s₀).P ν)) (8 * (y.state s₀).Xi ρ C.R) :=
          ⟨hx1, by show x ≤ 8 * (C.R / lamf s₀); linarith only [hx2, show 8 * (C.R / lamf s₀) = 8 * C.R / lamf s₀ by ring]⟩
        have h0 := hinit x hxI
        have hbh0 : 0 < bhf s₀ := by linarith only [(hcut_all s₀ (left_mem_Icc.mpr hs01)).1]
        have hx0 : 0 < x := lt_of_lt_of_le hbh0 hx1
        rw [hotBar_eq hx0 hbh0, hbL_eq_QBf, Real.exp_add, ← Real.sqrt_eq_rpow]
        have hQeq : QBf (ρ : ℝ) (Bf s₀) (profW ν (y.β s₀) x - Wf s₀) =
            lawQB ρ (Bf s₀) ((y.state s₀).yh ν x) := by
          unfold QBf lawQB ChartState.yh; dsimp only [Wf, ChartTraj.state]; rw [Real.rpow_natCast]
        rw [hQeq]; exact h0)
    -- Extract `fullFuel ≤ Fbar` from `hmain`
    intro s hs; dsimp only; intro x hx
    have hx_le : x ≤ 8 * C.R / lamf s := by
      show x ≤ 8 * C.R / (y.state s).lam ρ
      linarith only [hx.2, show 8 * (y.state s).Xi ρ C.R = 8 * C.R / (y.state s).lam ρ by
        show 8 * (C.R / (y.state s).lam ρ) = _; ring]
    have hbh0 : 0 < bhf s := by linarith only [(hcut_all s (hsub1 hs)).1]
    have hx0 : 0 < x := lt_of_lt_of_le hbh0 hx.1
    have hFb := (hmain s hs x hx.1 hx_le).2
    rw [hotBar_eq hx0 hbh0, hbL_eq_QBf, Real.exp_add, ← Real.sqrt_eq_rpow] at hFb
    have hQeq : QBf (ρ : ℝ) (Bf s) (profW ν (y.β s) x - Wf s) = lawQB ρ (Bf s) ((y.state s).yh ν x) := by
      unfold QBf lawQB ChartState.yh; dsimp only [Wf, ChartTraj.state]; rw [Real.rpow_natCast]
    rw [hQeq] at hFb
    exact hFb
  -- Transfer from `Ico s₀ s₁` to `s₁` via `le_at_right_endpoint_Icc'`!
  have hbar_all : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint C.Kh ((y.state s).P ν)) (8 * (y.state s).Xi ρ C.R),
      let ys := y.state s; let a := ys.a ν; let P := ys.P ν; let B := ys.B ρ
      let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint C.Kh P
      let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
      ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x) := by
    intro s hs; dsimp only; intro x hx
    rcases hs.2.eq_or_lt with hs_eq | hslt
    · -- Right endpoint `s = s₁`
      rw [hs_eq] at hx ⊢
      have hβ0_all : ∀ t ∈ Icc s₀ s₁, 0 < y.β t := fun t ht =>
        lt_of_lt_of_le (by norm_num) (hβstar2.trans (hβge t ht))
      have hsubE : Icc s₀ s₁ ⊆ Icc s₀ s_ext := Icc_subset_Icc_right hs1e
      have ha_c : ContinuousOn (fun t => (y.state t).a ν) (Icc s₀ s₁) := fun t ht => by
        obtain ⟨_, hda, _, _⟩ := (hCF_all t ht).hda
        exact hda.continuousAt.comp_continuousWithinAt (hctx.cont_β.mono hsubE t ht)
      have hP_c : ContinuousOn (fun t => (y.state t).P ν) (Icc s₀ s₁) := fun t ht => by
        obtain ⟨_, hdP, _⟩ := (hCF_all t ht).hdP
        exact ContinuousAt.comp_continuousWithinAt (g := fun b => Pstar (famA canonK canonK' ν b))
          hdP.continuousAt (hctx.cont_β.mono hsubE t ht)
      have hbh_c : ContinuousOn (fun t => cutPoint C.Kh ((y.state t).P ν)) (Icc s₀ s₁) :=
        continuousOn_const.add (((continuousOn_const.mul (hP_c.log fun t ht =>
          (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t ht).hPb).ne')).sub continuousOn_const).div
          hP_c fun t ht => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t ht).hPb).ne')
      have hW_c : ContinuousOn (fun t => (y.state t).Wh) (Icc s₀ s₁) := by
        have hcalW_c : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ s₁) := by
          unfold calW
          have hlog1 := (hctx.cont_β.mono hsubE).log (fun t ht => (hβ0_all t ht).ne')
          exact (continuousOn_const.mul hlog1).add (continuousOn_const.mul (hlog1.log fun t ht =>
            (Real.log_pos (hctx.β_gt_one t (hsubE ht))).ne'))
        exact hcalW_c.add (continuousOn_const.mul (hctx.cont_h.mono hsubE))
      have hB_c : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ s₁) := by
        unfold ChartState.B chartB
        exact ((hctx.cont_β.mono hsubE).div (continuousOn_const.mul (hctx.cont_K.mono hsubE))
          (fun t ht => (mul_pos hρ0 (hctx.K_pos t (hsubE ht))).ne')).rpow_const
          (fun t ht => Or.inl (div_pos (hβ0_all t ht) (mul_pos hρ0 (hctx.K_pos t (hsubE ht)))).ne')
      have hlam_c : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ s₁) :=
        (Real.continuous_exp.comp_continuousOn ((hW_c.sub hB_c).div_const 2)).congr fun t _ => by
          show Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t) =
            Real.exp ((calW (y.β t) + 2 * y.h t - chartB ρ (y.β t) (y.K t)) / 2); congr 1; ring
      have hU_c : ContinuousOn (fun t => 8 * (y.state t).Xi ρ C.R) (Icc s₀ s₁) :=
        continuousOn_const.mul (continuousOn_const.div hlam_c fun t _ => (Real.exp_pos _).ne')
      have hLU_all : ∀ t ∈ Icc s₀ s₁, cutPoint C.Kh ((y.state t).P ν) < 8 * (y.state t).Xi ρ C.R := by
        intro t ht
        have hbh2 := (hcut_all t ht).2.1
        have hFc := hCF_all t ht
        have hβt := hβge t ht
        have hc₁0 : 0 < (1 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ := Real.rpow_pos_of_pos (by positivity) _
        have hBlow : (1 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ * (y.β t) ^ pExp ρ ≤ (y.state t).B ρ := by
          unfold ChartState.B chartB
          rw [← Real.mul_rpow (by positivity) (hβ0_all t ht).le]
          apply Real.rpow_le_rpow (mul_nonneg (by positivity) (hβ0_all t ht).le) _ hp0.le
          rw [one_div, inv_mul_eq_div]
          exact div_le_div_of_nonneg_left (hβ0_all t ht).le (mul_pos hρ0 (hctx.K_pos t (hsubE ht)))
            (mul_le_mul_of_nonneg_left (hH1 t ht).2.1 hρ0.le)
        have ha50 : (50000 : ℝ) ≤ (y.state t).a ν := hFc.ha
        have ha1 : (1 : ℝ) ≤ (y.state t).a ν := by linarith only [ha50]
        have hloga : Real.log (y.β t) ≤ (y.state t).a ν := hFc.hloga
        have hBbig : (max (max KB Cy) 20 + 2 * |Real.log (8 * C.R)| + 100) * (y.state t).a ν ≤ (y.state t).B ρ := by
          have h := hBbig_ev (y.β t) ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_left _ _)))).trans hβt) ((y.state t).a ν)
            (by linarith only [ha50]) hFc.halog
          rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hc₁0] at h
          exact h.trans (by rw [mul_comm]; exact hBlow)
        have hlogβ : 25 ≤ Real.log (y.β t) := by
          have h1 : Real.exp 25 ≤ y.β t := (le_trans (le_max_right _ _) (le_max_right _ _)).trans (hmisc_all t ht)
          have hl := Real.log_le_log (Real.exp_pos 25) h1; rwa [Real.log_exp] at hl
        have hWh_hi : (y.state t).Wh ≤ 6 * (y.state t).a ν := by
          have hll : Real.log (Real.log (y.β t)) ≤ Real.log (y.β t) := by
            linarith only [Real.log_le_sub_one_of_pos (by linarith only [hlogβ] : 0 < Real.log (y.β t))]
          have hh1 : |y.h t| ≤ 1 / 8 := by
            have h1 := hsm_g (y.β t) ((le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβt)
              ((y.state t).a ν) ha1 hFc.halog
            simp only [pow_zero, mul_one] at h1
            have heq : Ng.eval ((y.state t).a ν) * M₀.eval ((y.state t).a ν) * (y.β t) ^ (-(pExp ρ - 1)) =
                Ng.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) := by
              unfold deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
            rw [heq] at h1
            have hH := (hH1 t ht).2.2.2.2.trans (h1.trans (min_le_right _ _))
            linarith only [hH, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)]
          have hWh_eq : (y.state t).Wh = 2 * Real.log (y.β t) + 2 * Real.log (Real.log (y.β t)) + 2 * y.h t := rfl
          rw [hWh_eq]; linarith only [hll, hloga, (abs_le.mp hh1).2, ha50]
        have hlam_le : (y.state t).lam ρ ≤ 2 * C.R := by
          have h1 : ((y.state t).Wh - (y.state t).B ρ) / 2 ≤ Real.log (2 * C.R) := by
            have hl : Real.log (8 * C.R) = Real.log 4 + Real.log (2 * C.R) := by
              rw [show 8 * C.R = 4 * (2 * C.R) by ring, Real.log_mul (by norm_num) (by linarith only [C.hR_pos])]
            have hl4 : Real.log 4 ≤ 3 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
            have hKB_nn : 0 ≤ max (max KB Cy) 20 := le_trans (by norm_num) (le_max_right _ _)
            nlinarith only [hBbig, hWh_hi, hl, hl4, neg_abs_le (Real.log (8 * C.R)), abs_nonneg (Real.log (8 * C.R)), hKB_nn, ha50]
          have he := Real.exp_le_exp.mpr h1
          rwa [Real.exp_log (by linarith only [C.hR_pos]), show Real.exp (((y.state t).Wh - (y.state t).B ρ) / 2) = (y.state t).lam ρ by
            show _ = Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t)
            unfold ChartState.Wh ChartState.B; dsimp only [ChartTraj.state]; congr 1; ring] at he
        have hlam0 : 0 < (y.state t).lam ρ := Real.exp_pos _
        have h4 : 4 ≤ 8 * (y.state t).Xi ρ C.R := by
          show 4 ≤ 8 * (C.R / (y.state t).lam ρ)
          rw [← mul_div_assoc, le_div_iff₀ hlam0]; linarith only [hlam_le]
        linarith only [hbh2, h4]
      -- Continuity of LHS and RHS on the moving interval
      set D := {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ cutPoint C.Kh ((y.state p.1).P ν) ≤ p.2 ∧ p.2 ≤ 8 * (y.state p.1).Xi ρ C.R}
      have hF_c : ContinuousOn (Function.uncurry fun t z => (y.state t).fullFuel ν ρ F z) D := by
        have hq_c : ContinuousOn (fun t => (y.state t).q * ν) (Icc s₀ s₁) :=
          ((hctx.cont_β.mono hsubE).div (hctx.cont_K.mono hsubE)
            (fun t ht => (hctx.K_pos t (hsubE ht)).ne')).mul continuousOn_const
        have hmap : ContinuousOn (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2)) D :=
          ((hctx.cont_τ.mono hsubE).comp (continuousOn_fst (s := D)) fun _ hp => hp.1).prodMk
            ((hlam_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).mul continuousOn_snd)
        have hcomp : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).fullFuel ν ρ F p.2) D :=
          (hq_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).mul
            (hctx.sol.cont_F.comp hmap fun p hp => ⟨hctx.τ_mem p.1 (hsubE hp.1), mem_univ _⟩)
        exact hcomp
      have hR_c : ContinuousOn (Function.uncurry fun t z =>
          Cstar * (y.state t).a ν * (Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t)) ^ 2 *
            ((y.state t).P ν) ^ (-C.Jf) *
            (profEvalE ν (y.β t) z * Real.exp (lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν z)))⁻¹ *
            √(cutPoint C.Kh ((y.state t).P ν) / z)) D := by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_c
        set Xmax := max M 0
        have hWc := (hjoint ν hνI Xmax (le_max_right _ _)).2.2.1
        have hw_c : ContinuousOn (fun p : ℝ × ℝ => profW ν (y.β p.1) p.2) D := by
          have h1 := ContinuousOn.comp (g := fun q : ℝ × ℝ => profW ν q.1 q.2) (f := fun p : ℝ × ℝ => (y.β p.1, p.2))
            hWc (((hctx.cont_β.mono hsubE).comp (continuousOn_fst (s := D)) fun _ hp => hp.1).prodMk continuousOn_snd)
            fun p hp => ⟨(le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
              (le_trans (le_max_right _ _) (le_max_left _ _)))).trans (hβge p.1 hp.1),
              ⟨by linarith only [(hcut_all p.1 hp.1).1, hp.2.1],
               hp.2.2.trans (((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM p.1 hp.1)).trans (le_max_left _ _))⟩⟩
          exact h1
        have hδ_c : ContinuousOn (fun t => Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t)) (Icc s₀ s₁) :=
          ((((Nδ.continuous_eval.continuousOn).comp ha_c fun _ _ => mem_univ _).mul
            ((M₀.continuous_eval.continuousOn).comp ha_c fun _ _ => mem_univ _)).mul
            ((hctx.cont_β.mono hsubE).rpow_const (p := 1 - pExp ρ) fun t ht => Or.inl (hβ0_all t ht).ne')).congr fun t _ => by
              dsimp only [Function.comp_apply, Pi.mul_apply]; unfold deltaScale; ring
        have hpref_c : ContinuousOn (fun p : ℝ × ℝ =>
            Cstar * (y.state p.1).a ν * (Nδ.eval ((y.state p.1).a ν) * deltaScale M₀ ρ ((y.state p.1).a ν) (y.β p.1)) ^ 2 *
              ((y.state p.1).P ν) ^ (-C.Jf)) D :=
          ((((continuousOn_const.mul (ha_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1)).mul
            ((hδ_c.pow 2).comp (continuousOn_fst (s := D)) fun _ hp => hp.1)).mul
            ((hP_c.rpow_const fun t ht => Or.inl (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t ht).hPb).ne').comp
              (continuousOn_fst (s := D)) fun _ hp => hp.1)))
        have hyh_c : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).yh ν p.2) D :=
          hw_c.sub (hW_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1)
        have hB_cD : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).B ρ) D :=
          hB_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1
        have hlaw_c : ContinuousOn (fun p : ℝ × ℝ => lawQB ρ ((y.state p.1).B ρ) ((y.state p.1).yh ν p.2)) D := by
          unfold lawQB
          have hBpos : ∀ p ∈ D, (y.state p.1).B ρ ≠ 0 := fun p hp =>
            (Real.rpow_pos_of_pos (div_pos (hβ0_all p.1 hp.1) (mul_pos hρ0 (hctx.K_pos p.1 (hsubE hp.1)))) _).ne'
          exact (hB_cD.mul ((((continuousOn_const.add (hyh_c.div (continuousOn_const.mul hB_cD)
            fun p hp => (mul_pos hρ0 (Real.rpow_pos_of_pos (div_pos (hβ0_all p.1 hp.1)
              (mul_pos hρ0 (hctx.K_pos p.1 (hsubE hp.1)))) _)).ne')).pow ρ).sub continuousOn_const))).sub hyh_c
        have hE0_c : ContinuousOn (fun p : ℝ × ℝ =>
            (profEvalE ν (y.β p.1) p.2 * Real.exp (lawQB ρ ((y.state p.1).B ρ) ((y.state p.1).yh ν p.2)))⁻¹) D :=
          ((Real.continuous_exp.comp_continuousOn hw_c).mul (Real.continuous_exp.comp_continuousOn hlaw_c)).inv₀
            fun p _ => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
        have hsq_c : ContinuousOn (fun p : ℝ × ℝ => √(cutPoint C.Kh ((y.state p.1).P ν) / p.2)) D :=
          ((hbh_c.comp (continuousOn_fst (s := D)) fun _ hp => hp.1).div continuousOn_snd fun p hp =>
            (by linarith only [(hcut_all p.1 hp.1).1, hp.2.1] : (0 : ℝ) < p.2).ne').sqrt
        exact (hpref_c.mul hE0_c).mul hsq_c
      exact le_at_right_endpoint_Icc' hlt hbh_c hU_c (fun t ht => (hLU_all t ht).le)
        (hLU_all s₁ (right_mem_Icc.mpr hlt.le)) hF_c hR_c
        (fun t ht z hz => by
          rcases ht.1.eq_or_lt with rfl | htgt
          · exact hinit z hz
          · exact hsub_bar t ⟨htgt, ht.2⟩ t ⟨htgt.le, le_rfl⟩ z hz) x hx
    · rcases hs.1.eq_or_lt with rfl | hsgt
      · exact hinit x hx
      · exact hsub_bar s ⟨hsgt, hslt⟩ s ⟨hsgt.le, le_rfl⟩ x hx
  intro s hs; dsimp only; intro x hx
  have hF0 : 0 ≤ (y.state s).fullFuel ν ρ F x :=
    mul_nonneg (mul_nonneg (div_pos (lt_of_lt_of_le (by norm_num) (hβstar2.trans (hβge s hs)))
      (hctx.K_pos s (Icc_subset_Icc_right hs1e hs))).le hν0.le)
      (hFcap _ (hctx.τ_mem s (Icc_subset_Icc_right hs1e hs)) _).1
  have hFb := hbar_all s hs x hx
  exact ⟨hF0, hFb, hcross_of_Fbar s hs x hx hF0 hFb⟩

end ThermoBlowup.Dyn.Final.C
