/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track G (Part 2): Exact PDE Chain-Rule Identity (`Need.ChartInputs` (2c) & `chart_phase_eq_of_ChartOK`)

For `Φ : FinalData ν wPin` (`PF := Φ.PF`), this module proves:
1. **`bulkPhaseU` / `bulkPhaseV`** and exact pointwise algebraic identities relating
   `sourceGUc_u` / `sourceGUc_v` (`DynCutIdentity`) to the `h'`-free bulk source in
   `chartPhaseRhsH0` (`DynStmtR6`).
2. **`sigmaDotFn_eq_of_memLp_lt`**: exact product-rule expansion of `sigmaDotFn` via
   `FinM1.pinCoeff_contDiffOn` and `FinM1.psiDotFn_eq_of_memLp_lt`.
3. **`chart_phase_eq_of_ChartOK`**: for ANY `ChartOK` trajectory with `gaugeG = 0` and
   `k' = phik` on `Ioo s₀ s₁` (NO `IsFullPhysicalSol` needed — also reused by Track G3!),
   `deriv y.h s * (y.state s).dPhaseG = chartPhaseRhsH0 ... I s hβ` for all `s ∈ Ioo s₀ s₁`.
4. **`chart_part2c_pde_final`**: `Need.ChartInputs` part (2c) above a threshold `βM ≥ max Φ.β₁ 1`
   under `2 * calWdot ≤ pExp ρ * chartB`: for every `s ∈ [0, smax)` (including `s = 0` via
   right-limit continuity from `IsParamPhysicalFlow` + `FinM1.curve_lemma` + `FinM4`),
   `-(fderiv ℝ Gext p (Φval, 0)) = chartPhaseRhsH0 ... (Ici 0) s hβ`.
-/
import ThermoBlowup.FinM2
import ThermoBlowup.FinM4
import ThermoBlowup.ExactModal
import ThermoBlowup.DynVIIA8
import ThermoBlowup.DynStmtR3
import ThermoBlowup.DynV1

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.G

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final ThermoBlowup.Dyn.Final.M
open ThermoBlowup.Dyn.VIIA ThermoBlowup.Exact ThermoBlowup.Reg ThermoBlowup.Modes
open ThermoBlowup.DynCold ThermoBlowup.CentralCol

/-! ### 1. Exact Pointwise Decomposition of `sourceGUc` vs `chartPhaseRhsH0` -/

/-- The `h'`-free bulk fuel source inside `chartPhaseRhsH0`. -/
noncomputable def bulkPhaseU (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s x : ℝ) : ℝ :=
  let ys := y.state s
  let Vu := ys.cutVu ν ρ χ F
  let Vv := ys.cutVv ν ρ χ T
  nonlinExpOnlyU ν (y.β s) Vu Vv x +
    χ (ys.lam ρ * x) * lawRemLhU ν ρ ys Vu Vv x +
    ys.speedE ν ρ * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x) -
    ys.mu ν * Vu x + y.cutRes0U' ν ρ χ F T I s x

/-- The `h'`-free bulk temperature source inside `chartPhaseRhsH0`. -/
noncomputable def bulkPhaseV (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s x : ℝ) : ℝ :=
  let ys := y.state s
  let Vu := ys.cutVu ν ρ χ F
  let Vv := ys.cutVv ν ρ χ T
  nonlinExpOnlyV ν (y.β s) Vu Vv x +
    χ (ys.lam ρ * x) * lawRemLhV ν ρ ys Vu Vv x +
    ys.eps ν ρ * ys.yh ν x - ys.speedE ν ρ * refSdotV ν (y.β s) x +
    y.cutRes0V' ν ρ χ F T I s x

/-- Expanded (`I`-independent) form of `bulkPhaseU` using `cutRes0U'_eq` and `chi_mul_nonlin_eq_nonlinExpU`. -/
lemma bulkPhaseU_eq_expanded (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s x : ℝ) :
    let ys := y.state s
    let lam := ys.lam ρ
    bulkPhaseU ν ρ χ F T y I s x =
      nonlinExpU ν ρ χ F T ys x +
      ys.speedE ν ρ * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x) -
      ys.mu ν * ys.cutVu ν ρ χ F x -
      ν * (lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZu ν ρ F x +
        2 * lam * deriv χ (lam * x) * deriv (ys.rawZu ν ρ F) x) -
      (1 - χ (lam * x)) * (2 * ys.mu ν * ys.b * refF0U ν (y.β s) x +
        ys.speedE ν ρ * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x)) := by
  dsimp only
  unfold bulkPhaseU
  rw [ChartTraj.cutRes0U'_eq]
  dsimp only
  rw [← chi_mul_nonlin_eq_nonlinExpU]
  dsimp only [ChartTraj.state]
  ring

/-- Expanded (`I`-independent) form of `bulkPhaseV` using `cutRes0V'_eq` and `chi_mul_nonlin_eq_nonlinExpV`. -/
lemma bulkPhaseV_eq_expanded (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s x : ℝ) :
    let ys := y.state s
    let lam := ys.lam ρ
    bulkPhaseV ν ρ χ F T y I s x =
      nonlinExpV ν ρ χ F T ys x +
      ys.eps ν ρ * ys.yh ν x - ys.speedE ν ρ * refSdotV ν (y.β s) x -
      (lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZv ν ρ T x +
        2 * lam * deriv χ (lam * x) * deriv (ys.rawZv ν ρ T) x) -
      (1 - χ (lam * x)) * (ys.eps ν ρ * ys.yh ν x - ys.speedE ν ρ * refSdotV ν (y.β s) x) := by
  dsimp only
  unfold bulkPhaseV
  rw [ChartTraj.cutRes0V'_eq]
  dsimp only
  rw [← chi_mul_nonlin_eq_nonlinExpV]
  dsimp only [ChartTraj.state]
  ring

/-- Exact pointwise decomposition of `sourceGUc_u` separating the `h'`-terms from `bulkPhaseU`. -/
lemma sourceGUc_u_eq_bulkPhase (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s x : ℝ) :
    let ys := y.state s
    let a := ys.a ν
    let c := 2 * a * ys.b - deriv y.h s
    sourceGUc_u ν ρ χ F T y s x =
      c * dilOp (ys.cutVu ν ρ χ F) x -
      c * ((1 - χ (ys.lam ρ * x)) * refFaU ν (y.β s) x) +
      bulkPhaseU ν ρ χ F T y I s x +
      ys.b * ys.speedE ν ρ * refFaDotU ν (y.β s) x +
      ys.b * (2 * deriv y.h s - ys.eps ν ρ) * refFaU ν (y.β s) x := by
  dsimp only
  rw [bulkPhaseU_eq_expanded]
  unfold sourceGUc_u cutResUc ChartTraj.cVel ChartState.a ChartState.mu
  dsimp only [ChartTraj.state]
  ring

/-- Exact pointwise decomposition of `sourceGUc_v` separating the `h'`-terms from `bulkPhaseV`. -/
lemma sourceGUc_v_eq_bulkPhase (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (I : Set ℝ) (s x : ℝ) :
    let ys := y.state s
    let a := ys.a ν
    let c := 2 * a * ys.b - deriv y.h s
    sourceGUc_v ν ρ χ F T y s x =
      c * dilOp (ys.cutVv ν ρ χ T) x -
      c * ((1 - χ (ys.lam ρ * x)) * refFaV ν (y.β s) x) +
      bulkPhaseV ν ρ χ F T y I s x +
      ys.b * ys.speedE ν ρ * refFaDotV ν (y.β s) x +
      ys.b * (2 * deriv y.h s - ys.eps ν ρ) * refFaV ν (y.β s) x := by
  dsimp only
  rw [bulkPhaseV_eq_expanded]
  unfold sourceGUc_v cutResVc ChartTraj.cVel ChartState.a refF0V
  dsimp only [ChartTraj.state]
  ring

/-! ### 2. Product Rule for `sigmaDotFn` -/

/-- Exact product-rule identity for `sigmaDotFn` when `(u, v)` belongs to `L²(ouMeasure b)` for some
`0 < b < refA ν β`. -/
theorem sigmaDotFn_eq_of_memLp_lt_pack {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin) :
    ∃ β₁ : ℝ, Φ.modes.βs ≤ β₁ ∧
      ∀ β (hβ : βmin ≤ β), β₁ < β → ∀ (u v : ℝ → ℝ),
        (∃ b : ℝ, 0 < b ∧ b < refA ν β ∧
          MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b) ∧
          MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)) →
        let cFn : ModeIdx → ℝ → ℝ := fun i β' =>
          if h : βmin ≤ β' then (Φ.PF.five β' h).pinCoeff i else 0
        sigmaDotFn Φ.PF β u v =
          refDot (cFn .weak) β * (Φ.PF.five β hβ).psiFn .weak u v +
          (Φ.PF.five β hβ).pinCoeff .weak * psiDotFn Φ.PF β .weak u v +
          refDot (cFn .amp) β * (Φ.PF.five β hβ).psiFn .amp u v +
          (Φ.PF.five β hβ).pinCoeff .amp * psiDotFn Φ.PF β .amp u v := by
  obtain ⟨β₁, hβ₁, hpc⟩ := pinCoeff_contDiffOn Φ
  obtain ⟨β₂, hβ₂, hpd⟩ := psiDotFn_eq_of_memLp_lt Φ
  refine ⟨max β₁ β₂, hβ₁.trans (le_max_left _ _), fun β hβ hgt u v hmem => ?_⟩
  have hb1 : β₁ < β := (le_max_left _ _).trans_lt hgt
  have hb2 : β₂ < β := (le_max_right _ _).trans_lt hgt
  let cFn : ModeIdx → ℝ → ℝ := fun i β' =>
    if h : βmin ≤ β' then (Φ.PF.five β' h).pinCoeff i else 0
  let pFn : ModeIdx → ℝ → ℝ := fun i β' =>
    if h : βmin ≤ β' then (Φ.PF.five β' h).psiFn i u v else 0
  have hdc : ∀ i : ModeIdx, HasDerivAt (cFn i) (deriv (cFn i) β) β := fun i =>
    ((hpc i β hb1).contDiffAt (Ioi_mem_nhds hb1)).differentiableAt one_ne_zero |>.hasDerivAt
  have hdp : ∀ i : ModeIdx, HasDerivAt (pFn i) (deriv (pFn i) β) β := fun i =>
    (hpd β hβ hb2 i u v hmem).1.differentiableAt.hasDerivAt
  have hmul : ∀ i : ModeIdx, HasDerivAt (fun β' => cFn i β' * pFn i β')
      (deriv (cFn i) β * pFn i β + cFn i β * deriv (pFn i) β) β := fun i =>
    (hdc i).mul (hdp i)
  have hsum := (hmul .weak).add (hmul .amp)
  have hev : (fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).sigmaFn u v else 0) =ᶠ[𝓝 β]
      fun β' => cFn .weak β' * pFn .weak β' + cFn .amp β' * pFn .amp β' := by
    filter_upwards [Ioi_mem_nhds (Φ.modes.hβs.trans_lt (hβ₁.trans_lt hb1))] with β' hβ'
    have hge : βmin ≤ β' := le_of_lt hβ'
    simp only [cFn, pFn, dite_eq_left hge, FiveModeData.sigmaFn]
  have hd_sig := hsum.congr_of_eventuallyEq hev
  unfold sigmaDotFn psiDotFn refDot
  rw [hd_sig.deriv]
  simp only [cFn, pFn, dite_eq_left hβ]
  ring

theorem sigmaDotFn_eq_of_memLp_lt {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ β₁ : ℝ, Φ.modes.βs ≤ β₁ ∧
      ∀ β (hβ : Φ.β₁ ≤ β), β₁ < β → ∀ (u v : ℝ → ℝ),
        (∃ b : ℝ, 0 < b ∧ b < refA ν β ∧
          MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b) ∧
          MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)) →
        let cFn : ModeIdx → ℝ → ℝ := fun i β' =>
          if h : Φ.β₁ ≤ β' then (Φ.PF.five β' h).pinCoeff i else 0
        sigmaDotFn Φ.PF β u v =
          refDot (cFn .weak) β * (Φ.PF.five β hβ).psiFn .weak u v +
          (Φ.PF.five β hβ).pinCoeff .weak * psiDotFn Φ.PF β .weak u v +
          refDot (cFn .amp) β * (Φ.PF.five β hβ).psiFn .amp u v +
          (Φ.PF.five β hβ).pinCoeff .amp * psiDotFn Φ.PF β .amp u v :=
  sigmaDotFn_eq_of_memLp_lt_pack (SmoothPack.ofFinal Φ)

/-! ### 3. `chart_phase_eq_of_ChartOK` (Reusable for G1 AND G3!) -/

/-- Helper: `rv (Φ.modes.psi i hβ) u v = (Φ.PF.five β hβ).psiFn i u v` when `Φ.modes.βs < β`. -/
private lemma rv_smoothModes_psi_eq {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin)
    {β : ℝ} (hβ : βmin ≤ β) (hgt : Φ.modes.βs < β) (i : ModeIdx) (u v : ℝ → ℝ) :
    rv (Φ.modes.psi i hβ) u v = (Φ.PF.five β hβ).psiFn i u v := by
  have hrep := (Φ.modes.Ψ_rep i β hβ hgt).self_of_nhds hβ (toX2 (refA ν β) u v)
    (toX2 (refA ν β) u v) ⟨Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩
  rw [Φ.modes_g i β, Complex.ofReal_one, inv_one, one_mul] at hrep
  unfold rv FiveModeData.psiFn
  change (Φ.modes.Ψ i β hβ β (toX2 (refA ν β) u v)).re = _
  rw [hrep]
  rfl

/-- Helper: measurability of `refSdotU ν β` and `refSdotV ν β` for `β > β_prof`. -/
lemma measurable_refSdot {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    ∃ β₁ : ℝ, ∀ β > β₁, Measurable (refSdotU ν β) ∧ Measurable (refSdotV ν β) := by
  obtain ⟨β₁, hF, _, hW, _⟩ := profile_joint hν
  refine ⟨β₁, fun β hβ => ?_⟩
  have hc_of : ∀ {g : ℝ → ℝ → ℝ}, JointC1 β₁ g →
      (∀ β' x, g β' (-x) = g β' x) → Continuous (fun x => refDot (fun β' => g β' x) β) := by
    intro g hg heven
    have hc_pos : ContinuousOn (fun x => deriv (fun t => g t x) β) (Ici 0) :=
      hg.2.2.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hβ, hx⟩
    have hev_d : ∀ x : ℝ, deriv (fun t => g t x) β = deriv (fun t => g t |x|) β := by
      intro x
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx]
        have heq : (fun t => g t (-x)) = fun t => g t x := funext fun t => heven t x
        rw [heq]
    have hc_all : Continuous (fun x => deriv (fun t => g t x) β) := by
      have h1 : Continuous (fun x => deriv (fun t => g t |x|) β) :=
        hc_pos.comp_continuous continuous_abs fun x => abs_nonneg x
      exact h1.congr fun x => (hev_d x).symm
    exact continuous_const.mul hc_all
  refine ⟨(hc_of hF fun β' x => by unfold profF; rw [abs_neg]).measurable,
    (hc_of hW fun β' x => by unfold profW; rw [abs_neg]).measurable⟩

set_option maxHeartbeats 1600000 in
/-- **Exact chart phase equation along any `ChartOK` trajectory** (NO `IsFullPhysicalSol` needed!):
if `H : ChartOK ν ρ βM R χ F₀ T₀ τmax F T y s₀ s₁`, `gaugeG = 0`, and `k' = phik` on `Ioo s₀ s₁`,
then for every `s ∈ Ioo s₀ s₁` and any `I : Set ℝ`,
`deriv y.h s * (y.state s).dPhaseG = chartPhaseRhsH0 ... I s hβ`. -/
theorem chart_phase_eq_of_ChartOK_pack {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin)
    {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ βM : ℝ, max βmin 1 ≤ βM ∧
      ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
        {y : ChartTraj} {s₀ s₁ : ℝ} (I : Set ℝ),
        ChartOK ν ρ βM R χ F₀ T₀ τmax F T y s₀ s₁ →
        (∀ s ∈ Ioo s₀ s₁, ∀ hβ : βmin ≤ y.β s, (y.state s).gaugeG Φ.PF ρ χ F T hβ = 0) →
        (∀ s ∈ Ioo s₀ s₁, ∀ hβ : βmin ≤ y.β s,
          HasDerivAt y.k ((y.state s).phik Φ.PF ρ χ F T hβ) s) →
        ∀ s ∈ Ioo s₀ s₁, ∀ hβ : βmin ≤ y.β s,
          deriv y.h s * (y.state s).dPhaseG Φ.PF ρ χ F T hβ =
            chartPhaseRhsH0 Φ.PF ρ χ F T y I s hβ := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := hνI Φ
  obtain ⟨β₁, hβ₁s, hcoef⟩ := Φ.modes.coef_deriv hρ
  obtain ⟨β₂, hβ₂s, hpc⟩ := pinCoeff_contDiffOn Φ
  obtain ⟨β₃, hβ₃s, hpd⟩ := psiDotFn_eq_of_memLp_lt Φ
  obtain ⟨β₄, hβ₄s, hsigDot⟩ := sigmaDotFn_eq_of_memLp_lt_pack Φ
  obtain ⟨β₅, _, hevol⟩ := aug_field_evolution hνI hρ
  obtain ⟨β₆, _, hcut_c⟩ := cut_space_cont hνI hρ
  obtain ⟨β₇, hFa_e⟩ := Fa_env hνI
  obtain ⟨β₈, haug_m⟩ := aug_memLp
  obtain ⟨_, β₉, _, hsc_c1⟩ := scaling_column_C1 hνI
  let βM : ℝ := max (max (max βmin 1) (max β₁ β₂))
    (max (max (max β₃ β₄) (max β₅ β₆)) (max (max β₇ β₈) β₉))
  refine ⟨βM, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro R χ F₀ T₀ τmax F T y s₀ s₁ I H hGauge hk_deriv s hs hβ
  have hL : max (max βmin 1) (max β₁ β₂) ≤ βM := le_max_left _ _
  have hR : max (max (max β₃ β₄) (max β₅ β₆)) (max (max β₇ β₈) β₉) ≤ βM := le_max_right _ _
  have hβ_lt : βM < y.β s := (H.large s hs).1
  have hβ_gt1 : β₁ < y.β s := lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans hL)) hβ_lt
  have hβ_gt2 : β₂ < y.β s := lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans hL)) hβ_lt
  have hβ_gt3 : β₃ < y.β s := lt_of_le_of_lt (((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hR)) hβ_lt
  have hβ_gt4 : β₄ < y.β s := lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hR)) hβ_lt
  have hβ_gt7 : β₇ < y.β s := lt_of_le_of_lt (((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hR)) hβ_lt
  have hβ_gt8 : β₈ < y.β s := lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hR)) hβ_lt
  have hβ_gt9 : β₉ < y.β s := lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans hR)) hβ_lt
  have hβ_modes : Φ.modes.βs < y.β s := hβ₁s.trans_lt hβ_gt1
  have H1 : ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ :=
    H.mono ((le_max_left _ _).trans ((le_max_right _ _).trans hL))
  have H5 : ChartOK ν ρ β₅ R χ F₀ T₀ τmax F T y s₀ s₁ :=
    H.mono (((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hR))
  have H6 : ChartOK ν ρ β₆ R χ F₀ T₀ τmax F T y s₀ s₁ :=
    H.mono (((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hR))
  let ys := y.state s
  let a := refA ν (y.β s)
  let e := ys.speedE ν ρ
  let Ss := Φ.PF.five (y.β s) hβ
  have ha0 : 0 < a := (Φ.PF.coupled (y.β s) hβ).ha
  have hK0 : 0 < y.K s := (H.large s hs).2.1
  -- (1) Differentiate `b(t) = (exp(2 h(t)) - 1) / 2` at `s`
  have hd_b : HasDerivAt (fun t => (y.state t).b) (ys.A * deriv y.h s) s := by
    have hdh : HasDerivAt y.h (deriv y.h s) s := (H.ctx.dh s hs).hasDerivAt
    have h1 : HasDerivAt (fun t => Real.exp (2 * y.h t)) (Real.exp (2 * y.h s) * (2 * deriv y.h s)) s :=
      (hdh.const_mul 2).exp
    have h2 : HasDerivAt (fun t => (Real.exp (2 * y.h t) - 1) / 2)
        ((Real.exp (2 * y.h s) * (2 * deriv y.h s)) / 2) s :=
      (h1.sub_const 1).div_const 2
    exact h2.congr_deriv (by unfold ys ChartState.A; dsimp only [ChartTraj.state]; ring)
  -- (2) Differentiate `k(t)` at `s`
  have hd_k : HasDerivAt y.k (ys.phik Φ.PF ρ χ F T hβ) s := hk_deriv s hs hβ
  -- (3) Differentiate `c_i(β(t)) * q_i(t)` for `i ∈ {.weak, .amp}`
  let cFn : ModeIdx → ℝ → ℝ := fun i β' =>
    if h : βmin ≤ β' then (Φ.PF.five β' h).pinCoeff i else 0
  have hd_β : HasDerivAt y.β (y.β s * e) s := H.ctx.dβ s hs
  have hd_c : ∀ i : ModeIdx, HasDerivAt (fun t => cFn i (y.β t)) (e * refDot (cFn i) (y.β s)) s := by
    intro i
    have h1 : HasDerivAt (cFn i) (deriv (cFn i) (y.β s)) (y.β s) :=
      ((hpc i (y.β s) hβ_gt2).contDiffAt (Ioi_mem_nhds hβ_gt2)).differentiableAt one_ne_zero |>.hasDerivAt
    exact (h1.comp s hd_β).congr_deriv (by unfold refDot; ring)
  -- `augU` is in `L²(ouMeasure (a / 2))` with `0 < a / 2 < a`
  have haug_lt : ∃ b : ℝ, 0 < b ∧ b < a ∧
      MemLp (fun x => (ys.augUu ν ρ χ F x : ℂ)) 2 (ouMeasure b) ∧
      MemLp (fun x => (ys.augUv ν ρ χ T x : ℂ)) 2 (ouMeasure b) :=
    ⟨a / 2, by linarith, by linarith, haug_m ν hνI H.cut H.ctx s hs hβ_gt8.le (a / 2) (by linarith)⟩
  have hd_q : ∀ i : ModeIdx,
      HasDerivAt (Φ.modes.coef ρ χ F T y i)
        ((Ss.eig i + ys.eps ν ρ) * ys.modeQ Φ.PF ρ χ F T hβ i +
          Ss.psiFn i (sourceGUc_u ν ρ χ F T y s) (sourceGUc_v ν ρ χ F T y s) +
          e * psiDotFn Φ.PF (y.β s) i (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T)) s := by
    intro i
    obtain ⟨hq_eq, _, _, hdq⟩ := hcoef H1 s hs hβ i
    have hcoef_val : Φ.modes.coef ρ χ F T y i s = ys.modeQ Φ.PF ρ χ F T hβ i := by
      unfold SmoothModes.coef
      rw [dite_eq_left hβ, Φ.modes_g i (y.β s), inv_one, one_mul]
    have heig_eq : Φ.lam i (y.β s) = Ss.eig i := (Φ.isNamed.eig_eq (y.β s) hβ i).symm
    have hpsi_src : rv (Φ.modes.psi i hβ) (sourceGUc_u ν ρ χ F T y s) (sourceGUc_v ν ρ χ F T y s) =
        Ss.psiFn i (sourceGUc_u ν ρ χ F T y s) (sourceGUc_v ν ρ χ F T y s) :=
      rv_smoothModes_psi_eq Φ hβ hβ_modes i _ _
    have hpsi_dot : rv (Φ.modes.psiDot i hβ) (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T) =
        psiDotFn Φ.PF (y.β s) i (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T) :=
      (hpd (y.β s) hβ hβ_gt3 i _ _ haug_lt).2.symm
    refine hdq.congr_deriv ?_
    rw [heig_eq, hcoef_val, hpsi_src, hpsi_dot]
  have hd_cq : ∀ i : ModeIdx,
      HasDerivAt (fun t => cFn i (y.β t) * Φ.modes.coef ρ χ F T y i t)
        (e * refDot (cFn i) (y.β s) * ys.modeQ Φ.PF ρ χ F T hβ i +
          Ss.pinCoeff i * ((Ss.eig i + ys.eps ν ρ) * ys.modeQ Φ.PF ρ χ F T hβ i +
            Ss.psiFn i (sourceGUc_u ν ρ χ F T y s) (sourceGUc_v ν ρ χ F T y s) +
            e * psiDotFn Φ.PF (y.β s) i (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T))) s := by
    intro i
    have hmul := (hd_c i).mul (hd_q i)
    have hc_val : cFn i (y.β s) = Ss.pinCoeff i := by simp only [cFn, dite_eq_left hβ]; rfl
    have hq_val : Φ.modes.coef ρ χ F T y i s = ys.modeQ Φ.PF ρ χ F T hβ i := by
      unfold SmoothModes.coef
      rw [dite_eq_left hβ, Φ.modes_g i (y.β s), inv_one, one_mul]
    exact hmul.congr_deriv (by rw [hc_val, hq_val])
  -- Differentiate `G(t) = b(t) - k(t) - σ(U(t)) = 0` at `s`
  have hd_zero : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const s 0
  have hev_G : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 s]
      fun t => (y.state t).b - y.k t -
        (cFn .weak (y.β t) * Φ.modes.coef ρ χ F T y .weak t +
         cFn .amp (y.β t) * Φ.modes.coef ρ χ F T y .amp t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    have htβ : βmin ≤ y.β t :=
      ((le_max_left βmin 1).trans ((le_max_left _ _).trans hL)).trans (H.large t ht).1.le
    have hgt0 := hGauge t ht htβ
    unfold ChartState.gaugeG FiveModeData.sigmaFn at hgt0
    simp only [cFn, SmoothModes.coef, dite_eq_left htβ, Φ.modes_g, inv_one, one_mul]
    exact hgt0.symm
  have hd_G := ((hd_b.sub hd_k).sub ((hd_cq .weak).add (hd_cq .amp))).congr_of_eventuallyEq hev_G
  have hderiv_eq : ys.A * deriv y.h s - ys.phik Φ.PF ρ χ F T hβ -
      ((e * refDot (cFn .weak) (y.β s) * ys.modeQ Φ.PF ρ χ F T hβ .weak +
        Ss.pinCoeff .weak * ((Ss.eig .weak + ys.eps ν ρ) * ys.modeQ Φ.PF ρ χ F T hβ .weak +
          Ss.psiFn .weak (sourceGUc_u ν ρ χ F T y s) (sourceGUc_v ν ρ χ F T y s) +
          e * psiDotFn Φ.PF (y.β s) .weak (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T))) +
       (e * refDot (cFn .amp) (y.β s) * ys.modeQ Φ.PF ρ χ F T hβ .amp +
        Ss.pinCoeff .amp * ((Ss.eig .amp + ys.eps ν ρ) * ys.modeQ Φ.PF ρ χ F T hβ .amp +
          Ss.psiFn .amp (sourceGUc_u ν ρ χ F T y s) (sourceGUc_v ν ρ χ F T y s) +
          e * psiDotFn Φ.PF (y.β s) .amp (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T)))) = 0 :=
    hd_G.unique hd_zero
  -- (4) Identify `sigmaDotFn` and expand `Ss.sigmaFn (sourceGUc_u) (sourceGUc_v)`
  have hsigDot_eq := hsigDot (y.β s) hβ hβ_gt4 (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T) haug_lt
  -- Obtain `MemLp` of `sourceGUc`, `dilOp V`, `(1 - χ) F_a`, `F_a`, `Ḟ_a`, hence `bulkPhase`
  obtain ⟨hsrc_u, hsrc_v, _⟩ := hevol H5.cut H5.ctx H5.dh H5.large s hs (Φ.PF.coupled (y.β s) hβ)
  have hFa_mem : MemLp (fun x => (refFaU ν (y.β s) x : ℂ)) 2 (ouMeasure a) ∧
      MemLp (fun x => (refFaV ν (y.β s) x : ℂ)) 2 (ouMeasure a) ∧
      MemLp (fun x => (refFaDotU ν (y.β s) x : ℂ)) 2 (ouMeasure a) ∧
      MemLp (fun x => (refFaDotV ν (y.β s) x : ℂ)) 2 (ouMeasure a) := by
    obtain ⟨CFa, _, hCFa⟩ := hFa_e (y.β s) hβ_gt7
    obtain ⟨_, _, _, _, hCNu, hCNv, hbd⟩ := hCFa.self_of_nhds
    have hsc_bd := hsc_c1.1 (y.β s) hβ_gt9
    have hc_faU : Continuous (refFaU ν (y.β s)) := by
      have h1 : ContinuousOn (refFaU ν (y.β s)) (Ici 0) :=
        hsc_c1.2.1.1.comp (f := fun x : ℝ => (y.β s, x))
          (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hβ_gt9, hx⟩
      have h2 : Continuous (fun x => refFaU ν (y.β s) |x|) := h1.comp_continuous continuous_abs fun x => abs_nonneg x
      refine h2.congr fun x => ?_
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx]; unfold refFaU
        have hodd : profF' ν (y.β s) (-x) = -profF' ν (y.β s) x := by
          unfold profF'; simp [show ¬(0 ≤ x) by linarith, show 0 ≤ -x by linarith]
        rw [hodd]; ring
    have hc_faV : Continuous (refFaV ν (y.β s)) := by
      have h1 : ContinuousOn (refFaV ν (y.β s)) (Ici 0) :=
        hsc_c1.2.2.1.1.comp (f := fun x : ℝ => (y.β s, x))
          (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hβ_gt9, hx⟩
      have h2 : Continuous (fun x => refFaV ν (y.β s) |x|) := h1.comp_continuous continuous_abs fun x => abs_nonneg x
      refine h2.congr fun x => ?_
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx]; unfold refFaV
        have hodd : profW' ν (y.β s) (-x) = -profW' ν (y.β s) x := by
          unfold profW'; simp [show ¬(0 ≤ x) by linarith, show 0 ≤ -x by linarith]
        rw [hodd]; ring
    have hc_fadU : Continuous (refFaDotU ν (y.β s)) := by
      have h1 : ContinuousOn (fun x => deriv (fun t => refFaU ν t x) (y.β s)) (Ici 0) :=
        hsc_c1.2.1.2.2.comp (f := fun x : ℝ => (y.β s, x))
          (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hβ_gt9, hx⟩
      have h2 : Continuous (fun x => y.β s * deriv (fun t => refFaU ν t |x|) (y.β s)) :=
        continuous_const.mul (h1.comp_continuous continuous_abs fun x => abs_nonneg x)
      refine h2.congr fun x => ?_
      unfold refFaDotU refDot
      congr 1
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx]
        have heq : (fun t => refFaU ν t (-x)) = fun t => refFaU ν t x := funext fun t => by
          unfold refFaU profF'; simp [show ¬(0 ≤ x) by linarith, show 0 ≤ -x by linarith]
        rw [heq]
    have hc_fadV : Continuous (refFaDotV ν (y.β s)) := by
      have h1 : ContinuousOn (fun x => deriv (fun t => refFaV ν t x) (y.β s)) (Ici 0) :=
        hsc_c1.2.2.1.2.2.comp (f := fun x : ℝ => (y.β s, x))
          (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hβ_gt9, hx⟩
      have h2 : Continuous (fun x => y.β s * deriv (fun t => refFaV ν t |x|) (y.β s)) :=
        continuous_const.mul (h1.comp_continuous continuous_abs fun x => abs_nonneg x)
      refine h2.congr fun x => ?_
      unfold refFaDotV refDot
      congr 1
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx]
        have heq : (fun t => refFaV ν t (-x)) = fun t => refFaV ν t x := funext fun t => by
          unfold refFaV profW'; simp [show ¬(0 ≤ x) by linarith, show 0 ≤ -x by linarith]
        rw [heq]
    exact ⟨memLp_of_poly_meas ha0 4 hc_faU.measurable fun x hx => (hbd x hx).1.1,
      memLp_of_poly_meas ha0 4 hc_faV.measurable fun x hx => (hbd x hx).2.1.1,
      memLp_of_poly_meas ha0 4 hc_fadU.measurable fun x hx => (hbd x hx).2.2.1.1,
      memLp_of_poly_meas ha0 4 hc_fadV.measurable fun x hx => (hbd x hx).2.2.1.2⟩
  have h1χ_Fa_mem : MemLp (fun x => (((1 - χ (ys.lam ρ * x)) * refFaU ν (y.β s) x : ℝ) : ℂ)) 2 (ouMeasure a) ∧
      MemLp (fun x => (((1 - χ (ys.lam ρ * x)) * refFaV ν (y.β s) x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    have hχc : Continuous (fun x => 1 - χ (ys.lam ρ * x)) :=
      continuous_const.sub (H.cut.1.continuous.comp (continuous_const.mul continuous_id))
    have hbd1 : ∀ x : ℝ, |1 - χ (ys.lam ρ * x)| ≤ 1 := fun x => by
      have hb := H.cut.2.2.1 (ys.lam ρ * x); rw [abs_le]; constructor <;> linarith
    refine ⟨?_, ?_⟩
    · refine hFa_mem.1.norm.mono' (((Complex.continuous_ofReal.comp hχc).aestronglyMeasurable).mul
        hFa_mem.1.aestronglyMeasurable |>.congr (Filter.Eventually.of_forall fun x => by simp [Complex.ofReal_mul])) ?_
      filter_upwards with x
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hbd1 x)
    · refine hFa_mem.2.1.norm.mono' (((Complex.continuous_ofReal.comp hχc).aestronglyMeasurable).mul
        hFa_mem.2.1.aestronglyMeasurable |>.congr (Filter.Eventually.of_forall fun x => by simp [Complex.ofReal_mul])) ?_
      filter_upwards with x
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hbd1 x)
  have hDV_mem : MemLp (fun x => (dilOp (ys.cutVu ν ρ χ F) x : ℂ)) 2 (ouMeasure a) ∧
      MemLp (fun x => (dilOp (ys.cutVv ν ρ χ T) x : ℂ)) 2 (ouMeasure a) := by
    obtain ⟨⟨cU1, _⟩, ⟨cV1, _⟩⟩ := hcut_c H6.cut H6.ctx H6.dh H6.large
    have hc1 : ContinuousOn (fun x => deriv ((y.state s).cutVu ν ρ χ F) x) (Ici 0) :=
      cU1.comp (f := fun x : ℝ => (s, x)) (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hs, hx⟩
    have hc2 : ContinuousOn (fun x => deriv ((y.state s).cutVv ν ρ χ T) x) (Ici 0) :=
      cV1.comp (f := fun x : ℝ => (s, x)) (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hs, hx⟩
    have hlam0 : 0 < ys.lam ρ := Real.exp_pos _
    set X₀ : ℝ := max (2 * R) 1 / ys.lam ρ
    have hX₀ : 0 < X₀ := div_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) hlam0
    have hvan : ∀ x > X₀, dilOp (ys.cutVu ν ρ χ F) x = 0 ∧ dilOp (ys.cutVv ν ρ χ T) x = 0 := by
      intro x hx
      have hopen : {t : ℝ | 2 * R < ys.lam ρ * t} ∈ 𝓝 x :=
        (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds
          (lt_of_le_of_lt (le_max_left _ _) ((div_lt_iff₀' hlam0).mp hx))
      have hpos : Ioi (0 : ℝ) ∈ 𝓝 x := isOpen_Ioi.mem_nhds (lt_trans hX₀ hx)
      have hevU : ys.cutVu ν ρ χ F =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hopen, hpos] with t ht1 ht2
        unfold ChartState.cutVu
        rw [H.cut.2.2.2.2 (ys.lam ρ * t) (by rw [abs_of_nonneg (mul_nonneg hlam0.le (mem_Ioi.mp ht2).le)]; exact ht1.le),
          zero_mul]
      have hevV : ys.cutVv ν ρ χ T =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hopen, hpos] with t ht1 ht2
        unfold ChartState.cutVv
        rw [H.cut.2.2.2.2 (ys.lam ρ * t) (by rw [abs_of_nonneg (mul_nonneg hlam0.le (mem_Ioi.mp ht2).le)]; exact ht1.le),
          zero_mul]
      exact ⟨by unfold dilOp; rw [hevU.deriv_eq, deriv_const, mul_zero, neg_zero],
        by unfold dilOp; rw [hevV.deriv_eq, deriv_const, mul_zero, neg_zero]⟩
    have hd_mem_of : ∀ {g : ℝ → ℝ}, ContinuousOn (deriv g) (Ici 0) →
        (∀ x > X₀, dilOp g x = 0) → MemLp (fun x => (dilOp g x : ℂ)) 2 (ouMeasure a) := by
      intro g hcg hvg
      have hcd : ContinuousOn (dilOp g) (Ici 0) := (continuousOn_id.mul hcg).neg
      have hne : (Icc (0 : ℝ) X₀).Nonempty := ⟨0, le_rfl, hX₀.le⟩
      obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn hne (hcd.mono fun x (hx : x ∈ Icc 0 X₀) => hx.1).abs
      have hM : 0 ≤ |dilOp g x₀| := abs_nonneg _
      have hbd : ∀ x ≥ 0, |dilOp g x| ≤ |dilOp g x₀| := fun x hx => by
        rcases le_or_gt x X₀ with hle | hgt
        · exact hx₀ ⟨hx, hle⟩
        · rw [hvg x hgt, abs_zero]; exact hM
      have hcont_abs : Continuous (fun x => dilOp g |x|) :=
        hcd.comp_continuous continuous_abs fun x => abs_nonneg x
      have hmem_abs : MemLp (fun x => (dilOp g |x| : ℂ)) 2 (ouMeasure a) :=
        memLp_of_poly_meas ha0 0 hcont_abs.measurable fun x hx => by
          rw [pow_zero, mul_one, abs_of_nonneg hx]; exact hbd x hx
      refine hmem_abs.ae_eq ?_
      filter_upwards [ouMeasure_ae_pos a] with x hx
      rw [abs_of_nonneg hx.le]
    exact ⟨hd_mem_of hc1 fun x hx => (hvan x hx).1, hd_mem_of hc2 fun x hx => (hvan x hx).2⟩
  -- Hence `bulkPhaseU/V` are automatically `MemLp 2 (ouMeasure a)`!
  let c_s : ℝ := 2 * a * ys.b - deriv y.h s
  have hbulk_mem : MemLp (fun x => (bulkPhaseU ν ρ χ F T y I s x : ℂ)) 2 (ouMeasure a) ∧
      MemLp (fun x => (bulkPhaseV ν ρ χ F T y I s x : ℂ)) 2 (ouMeasure a) := by
    have hsub_u : ∀ x, bulkPhaseU ν ρ χ F T y I s x =
        sourceGUc_u ν ρ χ F T y s x - c_s * dilOp (ys.cutVu ν ρ χ F) x +
          c_s * ((1 - χ (ys.lam ρ * x)) * refFaU ν (y.β s) x) -
          ys.b * e * refFaDotU ν (y.β s) x -
          ys.b * (2 * deriv y.h s - ys.eps ν ρ) * refFaU ν (y.β s) x := fun x => by
      have h1 := sourceGUc_u_eq_bulkPhase ν ρ χ F T y I s x
      dsimp only [ys, a, e, c_s, ChartState.a, ChartTraj.state] at h1 ⊢; linarith
    have hsub_v : ∀ x, bulkPhaseV ν ρ χ F T y I s x =
        sourceGUc_v ν ρ χ F T y s x - c_s * dilOp (ys.cutVv ν ρ χ T) x +
          c_s * ((1 - χ (ys.lam ρ * x)) * refFaV ν (y.β s) x) -
          ys.b * e * refFaDotV ν (y.β s) x -
          ys.b * (2 * deriv y.h s - ys.eps ν ρ) * refFaV ν (y.β s) x := fun x => by
      have h1 := sourceGUc_v_eq_bulkPhase ν ρ χ F T y I s x
      dsimp only [ys, a, e, c_s, ChartState.a, ChartTraj.state] at h1 ⊢; linarith
    refine ⟨?_, ?_⟩
    · have h1 := ((((hsrc_u.sub (hDV_mem.1.const_mul (c_s : ℂ))).add
        (h1χ_Fa_mem.1.const_mul (c_s : ℂ))).sub
        (hFa_mem.2.2.1.const_mul ((ys.b * e : ℝ) : ℂ))).sub
        (hFa_mem.1.const_mul ((ys.b * (2 * deriv y.h s - ys.eps ν ρ) : ℝ) : ℂ)))
      exact h1.ae_eq (Filter.Eventually.of_forall fun x => by
        simp only [Pi.sub_apply, Pi.add_apply, hsub_u x]; push_cast; ring)
    · have h1 := ((((hsrc_v.sub (hDV_mem.2.const_mul (c_s : ℂ))).add
        (h1χ_Fa_mem.2.const_mul (c_s : ℂ))).sub
        (hFa_mem.2.2.2.const_mul ((ys.b * e : ℝ) : ℂ))).sub
        (hFa_mem.2.1.const_mul ((ys.b * (2 * deriv y.h s - ys.eps ν ρ) : ℝ) : ℂ)))
      exact h1.ae_eq (Filter.Eventually.of_forall fun x => by
        simp only [Pi.sub_apply, Pi.add_apply, hsub_v x]; push_cast; ring)
  -- Expand `Ss.sigmaFn (sourceGUc_u) (sourceGUc_v)` linearly
  have hsig_src : Ss.sigmaFn (sourceGUc_u ν ρ χ F T y s) (sourceGUc_v ν ρ χ F T y s) =
      c_s * Ss.sigmaFn (dilOp (ys.cutVu ν ρ χ F)) (dilOp (ys.cutVv ν ρ χ T)) -
      c_s * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν (y.β s) x)
        (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν (y.β s) x) +
      Ss.sigmaFn (bulkPhaseU ν ρ χ F T y I s) (bulkPhaseV ν ρ χ F T y I s) +
      ys.b * e * Ss.sigmaFn (refFaDotU ν (y.β s)) (refFaDotV ν (y.β s)) +
      ys.b * (2 * deriv y.h s - ys.eps ν ρ) * Ss.sigmaFn (refFaU ν (y.β s)) (refFaV ν (y.β s)) := by
    have hm1u : MemLp (fun x => (((c_s * dilOp (ys.cutVu ν ρ χ F) x) : ℝ) : ℂ)) 2 (ouMeasure a) :=
      (hDV_mem.1.const_mul (c_s : ℂ)).ae_eq (Filter.Eventually.of_forall fun x => by push_cast; rfl)
    have hm1v : MemLp (fun x => (((c_s * dilOp (ys.cutVv ν ρ χ T) x) : ℝ) : ℂ)) 2 (ouMeasure a) :=
      (hDV_mem.2.const_mul (c_s : ℂ)).ae_eq (Filter.Eventually.of_forall fun x => by push_cast; rfl)
    have hm2u : MemLp (fun x => (((c_s * ((1 - χ (ys.lam ρ * x)) * refFaU ν (y.β s) x)) : ℝ) : ℂ)) 2 (ouMeasure a) :=
      (h1χ_Fa_mem.1.const_mul (c_s : ℂ)).ae_eq (Filter.Eventually.of_forall fun x => by push_cast; rfl)
    have hm2v : MemLp (fun x => (((c_s * ((1 - χ (ys.lam ρ * x)) * refFaV ν (y.β s) x)) : ℝ) : ℂ)) 2 (ouMeasure a) :=
      (h1χ_Fa_mem.2.const_mul (c_s : ℂ)).ae_eq (Filter.Eventually.of_forall fun x => by push_cast; rfl)
    have hm12u : MemLp (fun x => (((c_s * dilOp (ys.cutVu ν ρ χ F) x -
        c_s * ((1 - χ (ys.lam ρ * x)) * refFaU ν (y.β s) x)) : ℝ) : ℂ)) 2 (ouMeasure a) :=
      (hm1u.sub hm2u).ae_eq (Filter.Eventually.of_forall fun x => by push_cast; rfl)
    have hm12v : MemLp (fun x => (((c_s * dilOp (ys.cutVv ν ρ χ T) x -
        c_s * ((1 - χ (ys.lam ρ * x)) * refFaV ν (y.β s) x)) : ℝ) : ℂ)) 2 (ouMeasure a) :=
      (hm1v.sub hm2v).ae_eq (Filter.Eventually.of_forall fun x => by push_cast; rfl)
    have hm123u : MemLp (fun x => (((c_s * dilOp (ys.cutVu ν ρ χ F) x -
        c_s * ((1 - χ (ys.lam ρ * x)) * refFaU ν (y.β s) x) +
        bulkPhaseU ν ρ χ F T y I s x) : ℝ) : ℂ)) 2 (ouMeasure a) :=
      (hm12u.add hbulk_mem.1).ae_eq (Filter.Eventually.of_forall fun x => by push_cast; rfl)
    have hm123v : MemLp (fun x => (((c_s * dilOp (ys.cutVv ν ρ χ T) x -
        c_s * ((1 - χ (ys.lam ρ * x)) * refFaV ν (y.β s) x) +
        bulkPhaseV ν ρ χ F T y I s x) : ℝ) : ℂ)) 2 (ouMeasure a) :=
      (hm12v.add hbulk_mem.2).ae_eq (Filter.Eventually.of_forall fun x => by push_cast; rfl)
    have hm4u : MemLp (fun x => (((ys.b * e * refFaDotU ν (y.β s) x) : ℝ) : ℂ)) 2 (ouMeasure a) :=
      (hFa_mem.2.2.1.const_mul ((ys.b * e : ℝ) : ℂ)).ae_eq (Filter.Eventually.of_forall fun x => by push_cast; rfl)
    have hm4v : MemLp (fun x => (((ys.b * e * refFaDotV ν (y.β s) x) : ℝ) : ℂ)) 2 (ouMeasure a) :=
      (hFa_mem.2.2.2.const_mul ((ys.b * e : ℝ) : ℂ)).ae_eq (Filter.Eventually.of_forall fun x => by push_cast; rfl)
    have hm1234u : MemLp (fun x => (((c_s * dilOp (ys.cutVu ν ρ χ F) x -
        c_s * ((1 - χ (ys.lam ρ * x)) * refFaU ν (y.β s) x) +
        bulkPhaseU ν ρ χ F T y I s x +
        ys.b * e * refFaDotU ν (y.β s) x) : ℝ) : ℂ)) 2 (ouMeasure a) :=
      (hm123u.add hm4u).ae_eq (Filter.Eventually.of_forall fun x => by push_cast; rfl)
    have hm1234v : MemLp (fun x => (((c_s * dilOp (ys.cutVv ν ρ χ T) x -
        c_s * ((1 - χ (ys.lam ρ * x)) * refFaV ν (y.β s) x) +
        bulkPhaseV ν ρ χ F T y I s x +
        ys.b * e * refFaDotV ν (y.β s) x) : ℝ) : ℂ)) 2 (ouMeasure a) :=
      (hm123v.add hm4v).ae_eq (Filter.Eventually.of_forall fun x => by push_cast; rfl)
    have hm5u : MemLp (fun x => (((ys.b * (2 * deriv y.h s - ys.eps ν ρ) * refFaU ν (y.β s) x) : ℝ) : ℂ)) 2 (ouMeasure a) :=
      (hFa_mem.1.const_mul ((ys.b * (2 * deriv y.h s - ys.eps ν ρ) : ℝ) : ℂ)).ae_eq
        (Filter.Eventually.of_forall fun x => by push_cast; rfl)
    have hm5v : MemLp (fun x => (((ys.b * (2 * deriv y.h s - ys.eps ν ρ) * refFaV ν (y.β s) x) : ℝ) : ℂ)) 2 (ouMeasure a) :=
      (hFa_mem.2.1.const_mul ((ys.b * (2 * deriv y.h s - ys.eps ν ρ) : ℝ) : ℂ)).ae_eq
        (Filter.Eventually.of_forall fun x => by push_cast; rfl)
    have hcongr := sigmaFn_congr_Ioi Ss hsrc_u hsrc_v
      (u₂ := fun x => (c_s * dilOp (ys.cutVu ν ρ χ F) x -
        c_s * ((1 - χ (ys.lam ρ * x)) * refFaU ν (y.β s) x) +
        bulkPhaseU ν ρ χ F T y I s x +
        ys.b * e * refFaDotU ν (y.β s) x) +
        ys.b * (2 * deriv y.h s - ys.eps ν ρ) * refFaU ν (y.β s) x)
      (v₂ := fun x => (c_s * dilOp (ys.cutVv ν ρ χ T) x -
        c_s * ((1 - χ (ys.lam ρ * x)) * refFaV ν (y.β s) x) +
        bulkPhaseV ν ρ χ F T y I s x +
        ys.b * e * refFaDotV ν (y.β s) x) +
        ys.b * (2 * deriv y.h s - ys.eps ν ρ) * refFaV ν (y.β s) x)
      (fun x _ => sourceGUc_u_eq_bulkPhase ν ρ χ F T y I s x)
      (fun x _ => sourceGUc_v_eq_bulkPhase ν ρ χ F T y I s x)
    rw [hcongr,
      sigmaFn_add_of_memLp Ss hm1234u hm1234v hm5u hm5v,
      sigmaFn_add_of_memLp Ss hm123u hm123v hm4u hm4v,
      sigmaFn_add_of_memLp Ss hm12u hm12v hbulk_mem.1 hbulk_mem.2,
      sigmaFn_sub_of_memLp Ss hm1u hm1v hm2u hm2v,
      sigmaFn_smul_of_memLp Ss c_s hDV_mem.1 hDV_mem.2,
      sigmaFn_smul_of_memLp Ss c_s h1χ_Fa_mem.1 h1χ_Fa_mem.2,
      sigmaFn_smul_of_memLp Ss (ys.b * e) hFa_mem.2.2.1 hFa_mem.2.2.2,
      sigmaFn_smul_of_memLp Ss (ys.b * (2 * deriv y.h s - ys.eps ν ρ)) hFa_mem.1 hFa_mem.2.1]
  -- (5) Assemble into `deriv y.h s * dPhaseG = chartPhaseRhsH0`
  have hsig_comb : Ss.pinCoeff .weak * Ss.psiFn .weak (sourceGUc_u ν ρ χ F T y s) (sourceGUc_v ν ρ χ F T y s) +
      Ss.pinCoeff .amp * Ss.psiFn .amp (sourceGUc_u ν ρ χ F T y s) (sourceGUc_v ν ρ χ F T y s) =
      Ss.sigmaFn (sourceGUc_u ν ρ χ F T y s) (sourceGUc_v ν ρ χ F T y s) := rfl
  have hq_def_w : ys.modeQ Φ.PF ρ χ F T hβ .weak = Ss.psiFn .weak (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T) := rfl
  have hq_def_a : ys.modeQ Φ.PF ρ χ F T hβ .amp = Ss.psiFn .amp (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T) := rfl
  unfold ChartState.dPhaseG chartPhaseRhsH0 FiveModeData.deltaG
  change deriv y.h s * (ys.A + Ss.sigmaFn (dilOp (ys.cutVu ν ρ χ F)) (dilOp (ys.cutVv ν ρ χ T)) -
      2 * ys.b * Ss.sigmaFn (refFaU ν (y.β s)) (refFaV ν (y.β s)) -
      Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν (y.β s) x)
        (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν (y.β s) x)) =
    ys.phik Φ.PF ρ χ F T hβ +
      Ss.pinCoeff .weak * (Ss.eig .weak + ys.eps ν ρ) * ys.modeQ Φ.PF ρ χ F T hβ .weak +
      Ss.pinCoeff .amp * (Ss.eig .amp + ys.eps ν ρ) * ys.modeQ Φ.PF ρ χ F T hβ .amp +
      2 * a * ys.b * (Ss.sigmaFn (dilOp (ys.cutVu ν ρ χ F)) (dilOp (ys.cutVv ν ρ χ T)) -
        Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν (y.β s) x)
          (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν (y.β s) x)) +
      Ss.sigmaFn (bulkPhaseU ν ρ χ F T y I s) (bulkPhaseV ν ρ χ F T y I s) +
      ys.b * e * Ss.sigmaFn (refFaDotU ν (y.β s)) (refFaDotV ν (y.β s)) -
      ys.b * ys.eps ν ρ * (1 - (1 - Ss.sigmaFn (refFaU ν (y.β s)) (refFaV ν (y.β s)))) +
      e * sigmaDotFn Φ.PF (y.β s) (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T)
  rw [hsigDot_eq, ← hq_def_w, ← hq_def_a]
  dsimp only [c_s] at hsig_src
  linarith [hderiv_eq, hsig_comb, hsig_src]

theorem chart_phase_eq_of_ChartOK {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ βM : ℝ, max Φ.β₁ 1 ≤ βM ∧
      ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
        {y : ChartTraj} {s₀ s₁ : ℝ} (I : Set ℝ),
        ChartOK ν ρ βM R χ F₀ T₀ τmax F T y s₀ s₁ →
        (∀ s ∈ Ioo s₀ s₁, ∀ hβ : Φ.β₁ ≤ y.β s, (y.state s).gaugeG Φ.PF ρ χ F T hβ = 0) →
        (∀ s ∈ Ioo s₀ s₁, ∀ hβ : Φ.β₁ ≤ y.β s,
          HasDerivAt y.k ((y.state s).phik Φ.PF ρ χ F T hβ) s) →
        ∀ s ∈ Ioo s₀ s₁, ∀ hβ : Φ.β₁ ≤ y.β s,
          deriv y.h s * (y.state s).dPhaseG Φ.PF ρ χ F T hβ =
            chartPhaseRhsH0 Φ.PF ρ χ F T y I s hβ :=
  chart_phase_eq_of_ChartOK_pack (SmoothPack.ofFinal Φ) hρ

/-! ### 4. G1 Part (2c): Exact PDE Chain-Rule Identity on `[0, smax)` Including `s = 0` -/

/-- Helper: right-continuity of `Ss(t).sigmaFn (gu t) (gv t)` at `0` from `FinM1.curve_lemma` (3)
and `FinM1.pinCoeff_contDiffOn`. -/
private lemma tendsto_sigmaFn_right {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin)
    {s₁ : ℝ} (hs₁ : 0 < s₁) {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Icc 0 s₁))
    {β_pc : ℝ} (hβ_pc : ∀ t ∈ Icc 0 s₁, β_pc < β t)
    (hβ_min : ∀ t ∈ Icc 0 s₁, βmin ≤ β t)
    (hcl : ∀ (gu gv : ℝ → ℝ → ℝ),
      (∀ t ∈ Icc 0 s₁, Measurable (gu t) ∧ Measurable (gv t)) →
      (∀ x ≥ 0, Tendsto (fun t => gu t x) (𝓝[>] 0) (𝓝 (gu 0 x)) ∧
        Tendsto (fun t => gv t x) (𝓝[>] 0) (𝓝 (gv 0 x))) →
      (∃ (δ M : ℝ) (k : ℕ), 0 < δ ∧ 0 + δ ≤ s₁ ∧
        ∀ t ∈ Icc 0 (0 + δ), ∀ x ≥ 0, |gu t x| + |gv t x| ≤ M * (1 + x) ^ k) →
      ∀ (hβ₀ : βmin ≤ β 0) (i : ModeIdx),
        Tendsto (fun t => if ht : βmin ≤ β t then (Φ.PF.five (β t) ht).psiFn i (gu t) (gv t) else 0)
          (𝓝[>] 0) (𝓝 ((Φ.PF.five (β 0) hβ₀).psiFn i (gu 0) (gv 0))))
    (hpc : ∀ i : ModeIdx, ContDiffOn ℝ 1 (fun b => if h : βmin ≤ b then (Φ.PF.five b h).pinCoeff i else 0) (Ioi β_pc))
    {gu gv : ℝ → ℝ → ℝ}
    (hm : ∀ t ∈ Icc 0 s₁, Measurable (gu t) ∧ Measurable (gv t))
    (hpt : ∀ x ≥ 0, Tendsto (fun t => gu t x) (𝓝[>] 0) (𝓝 (gu 0 x)) ∧
      Tendsto (fun t => gv t x) (𝓝[>] 0) (𝓝 (gv 0 x)))
    (henv : ∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc 0 s₁, ∀ x ≥ 0, |gu t x| + |gv t x| ≤ M * (1 + x) ^ k)
    (hβ₀ : βmin ≤ β 0) :
    Tendsto (fun t => if ht : βmin ≤ β t then (Φ.PF.five (β t) ht).sigmaFn (gu t) (gv t) else 0)
      (𝓝[>] 0) (𝓝 ((Φ.PF.five (β 0) hβ₀).sigmaFn (gu 0) (gv 0))) := by
  obtain ⟨M, k, hMk⟩ := henv
  have hpsi_w := hcl gu gv hm hpt ⟨s₁, M, k, hs₁, by linarith, by simpa using hMk⟩ hβ₀ .weak
  have hpsi_a := hcl gu gv hm hpt ⟨s₁, M, k, hs₁, by linarith, by simpa using hMk⟩ hβ₀ .amp
  have hIoo_mem : Ioo (0 : ℝ) s₁ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hs₁
  have hβ_right : Tendsto β (𝓝[>] 0) (𝓝 (β 0)) := by
    have hc0 : Tendsto β (𝓝[Icc 0 s₁] 0) (𝓝 (β 0)) := hβ_cont 0 ⟨le_rfl, hs₁.le⟩
    exact hc0.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (Filter.mem_of_superset hIoo_mem fun t ht => ⟨ht.1.le, ht.2.le⟩)))
  have hc_right : ∀ i : ModeIdx,
      Tendsto (fun t => if ht : βmin ≤ β t then (Φ.PF.five (β t) ht).pinCoeff i else 0)
        (𝓝[>] 0) (𝓝 ((Φ.PF.five (β 0) hβ₀).pinCoeff i)) := by
    intro i
    have hcont_c : ContinuousAt (fun b => if h : βmin ≤ b then (Φ.PF.five b h).pinCoeff i else 0) (β 0) :=
      ((hpc i (β 0) (hβ_pc 0 ⟨le_rfl, hs₁.le⟩)).contDiffAt
        (Ioi_mem_nhds (hβ_pc 0 ⟨le_rfl, hs₁.le⟩))).continuousAt
    have hval : (if h : βmin ≤ β 0 then (Φ.PF.five (β 0) h).pinCoeff i else 0) =
        (Φ.PF.five (β 0) hβ₀).pinCoeff i := dite_eq_left hβ₀
    rw [← hval]
    exact hcont_c.tendsto.comp hβ_right
  have hcomb := ((hc_right .weak).mul hpsi_w).add ((hc_right .amp).mul hpsi_a)
  refine hcomb.congr' ?_
  filter_upwards [hIoo_mem] with t ht
  have htβ : βmin ≤ β t := hβ_min t ⟨ht.1.le, ht.2.le⟩
  simp only [dite_eq_left htβ, FiveModeData.sigmaFn]

set_option maxHeartbeats 500000 in
private lemma chart_part2c_T3a {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin)
    {ρ : ℕ} {R : ℝ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj}
    {s_hi X₀ : ℝ} (hχ : IsPhysCutoff R χ) (hs_hi_pos : 0 < s_hi) (hX₀_pos : 0 < X₀)
    (hlam_cont : ContinuousOn (fun t => (y.state t).lam ρ) (Icc 0 s_hi))
    (hq_cont : ContinuousOn (fun t => (y.state t).q) (Icc 0 s_hi))
    (hTh_cont : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc 0 s_hi))
    (hWh_cont : ContinuousOn (fun t => (y.state t).Wh) (Icc 0 s_hi))
    (hF_jcont : ContinuousOn (fun p : ℝ × ℝ => F (y.τ p.1) ((y.state p.1).lam ρ * p.2)) (Icc 0 s_hi ×ˢ Ici 0))
    (hT_jcont : ContinuousOn (fun p : ℝ × ℝ => T (y.τ p.1) ((y.state p.1).lam ρ * p.2)) (Icc 0 s_hi ×ˢ Ici 0))
    (hdF_jcont : ContinuousOn (fun p : ℝ × ℝ => dSpace F (y.τ p.1) ((y.state p.1).lam ρ * p.2)) (Icc 0 s_hi ×ˢ Ici 0))
    (hdT_jcont : ContinuousOn (fun p : ℝ × ℝ => dSpace T (y.τ p.1) ((y.state p.1).lam ρ * p.2)) (Icc 0 s_hi ×ˢ Ici 0))
    (hprofF_jcont : ContinuousOn (fun p : ℝ × ℝ => profF ν (y.β p.1) p.2) (Icc 0 s_hi ×ˢ Ici 0))
    (hprofF'_jcont : ContinuousOn (fun p : ℝ × ℝ => profF' ν (y.β p.1) p.2) (Icc 0 s_hi ×ˢ Ici 0))
    (hprofW_jcont : ContinuousOn (fun p : ℝ × ℝ => profW ν (y.β p.1) p.2) (Icc 0 s_hi ×ˢ Ici 0))
    (hprofW'_jcont : ContinuousOn (fun p : ℝ × ℝ => profW' ν (y.β p.1) p.2) (Icc 0 s_hi ×ˢ Ici 0))
    (hZu_deriv : ∀ t ∈ Icc 0 s_hi, ∀ x : ℝ,
      deriv ((y.state t).rawZu ν ρ F) x =
        (y.state t).q * ν * (y.state t).lam ρ * dSpace F (y.τ t) ((y.state t).lam ρ * x) -
          profF' ν (y.β t) x)
    (hZv_deriv : ∀ t ∈ Icc 0 s_hi, ∀ x : ℝ,
      deriv ((y.state t).rawZv ν ρ T) x =
        (y.state t).q * (y.state t).lam ρ * dSpace T (y.τ t) ((y.state t).lam ρ * x) -
          profW' ν (y.β t) x)
    (hVu_deriv : ∀ t ∈ Icc 0 s_hi, ∀ x : ℝ,
      deriv ((y.state t).cutVu ν ρ χ F) x =
        (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x +
          χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x)
    (hVv_deriv : ∀ t ∈ Icc 0 s_hi, ∀ x : ℝ,
      deriv ((y.state t).cutVv ν ρ χ T) x =
        (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ T x +
          χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x)
    (hχ_van_X₀ : ∀ t ∈ Icc 0 s_hi, ∀ x > X₀,
      χ ((y.state t).lam ρ * x) = 0 ∧ deriv χ ((y.state t).lam ρ * x) = 0 ∧
      deriv (deriv χ) ((y.state t).lam ρ * x) = 0)
    (hFT_meas : ∀ t ∈ Icc 0 s_hi,
      Measurable (fun x => F (y.τ t) ((y.state t).lam ρ * x)) ∧
      Measurable (fun x => T (y.τ t) ((y.state t).lam ρ * x)) ∧
      Measurable (fun x => dSpace F (y.τ t) ((y.state t).lam ρ * x)) ∧
      Measurable (fun x => dSpace T (y.τ t) ((y.state t).lam ρ * x)))
    (hprof_meas : ∀ t ∈ Icc 0 s_hi,
      Measurable (profF ν (y.β t)) ∧ Measurable (profW ν (y.β t)) ∧
      Measurable (profF' ν (y.β t)) ∧ Measurable (profW' ν (y.β t)))
    (hβ : βmin ≤ y.β 0)
    (hsig_right : ∀ {gu gv : ℝ → ℝ → ℝ},
      (∀ t ∈ Icc 0 s_hi, Measurable (gu t) ∧ Measurable (gv t)) →
      (∀ x ≥ 0, Tendsto (fun t => gu t x) (𝓝[>] 0) (𝓝 (gu 0 x)) ∧
        Tendsto (fun t => gv t x) (𝓝[>] 0) (𝓝 (gv 0 x))) →
      (∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc 0 s_hi, ∀ x ≥ 0, |gu t x| + |gv t x| ≤ M * (1 + x) ^ k) →
      Tendsto (fun t => if ht : βmin ≤ y.β t then (Φ.PF.five (y.β t) ht).sigmaFn (gu t) (gv t) else 0)
        (𝓝[>] 0) (𝓝 ((Φ.PF.five (y.β 0) hβ).sigmaFn (gu 0) (gv 0)))) :
    Tendsto (fun t => if htβ : βmin ≤ y.β t then
      (Φ.PF.five (y.β t) htβ).sigmaFn (dilOp ((y.state t).cutVu ν ρ χ F))
        (dilOp ((y.state t).cutVv ν ρ χ T)) else 0)
      (𝓝[>] 0)
      (𝓝 ((Φ.PF.five (y.β 0) hβ).sigmaFn (dilOp ((y.state 0).cutVu ν ρ χ F))
        (dilOp ((y.state 0).cutVv ν ρ χ T)))) := by
  have hIoo_mem : Ioo (0 : ℝ) s_hi ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hs_hi_pos
  have to_right : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 s_hi) → Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := fun hf =>
    (hf 0 ⟨le_rfl, hs_hi_pos.le⟩).mono_left
      (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (Filter.mem_of_superset hIoo_mem fun t ht => ⟨ht.1.le, ht.2.le⟩)))
  have on_fst : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 s_hi) →
      ContinuousOn (fun p : ℝ × ℝ => f p.1) (Icc 0 s_hi ×ˢ Ici 0) :=
    fun hf => hf.comp continuousOn_fst fun p hp => hp.1
  have slice_fst : ∀ {g : ℝ → ℝ → ℝ},
      ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc 0 s_hi ×ˢ Ici 0) →
      ∀ x ≥ 0, ContinuousOn (fun t => g t x) (Icc 0 s_hi) := fun hg x hx =>
    hg.comp (f := fun t : ℝ => (t, x)) (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨ht, hx⟩
  have hbd_cpt_supp : ∀ {g : ℝ → ℝ → ℝ},
      ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc 0 s_hi ×ˢ Ici 0) →
      (∀ t ∈ Icc 0 s_hi, ∀ x > X₀, g t x = 0) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 s_hi, ∀ x ≥ 0, |g t x| ≤ M := by
    intro g hcg hvg
    have hK : IsCompact (Icc (0 : ℝ) s_hi ×ˢ Icc (0 : ℝ) X₀) := isCompact_Icc.prod isCompact_Icc
    have hne : (Icc (0 : ℝ) s_hi ×ˢ Icc (0 : ℝ) X₀).Nonempty := ⟨(0, 0), ⟨le_rfl, hs_hi_pos.le⟩, ⟨le_rfl, hX₀_pos.le⟩⟩
    obtain ⟨p₀, _, hp₀⟩ := hK.exists_isMaxOn hne (hcg.mono (Set.prod_mono Subset.rfl fun x (hx : x ∈ Icc (0 : ℝ) X₀) => hx.1)).abs
    refine ⟨|g p₀.1 p₀.2|, abs_nonneg _, fun t ht x hx => ?_⟩
    rcases le_or_gt x X₀ with hle | hgt
    · exact hp₀ (show (t, x) ∈ Icc 0 s_hi ×ˢ Icc 0 X₀ from ⟨ht, hx, hle⟩)
    · rw [hvg t ht x hgt, abs_zero]; exact abs_nonneg _
  have hχc : ContinuousOn (fun p : ℝ × ℝ => χ ((y.state p.1).lam ρ * p.2)) (Icc 0 s_hi ×ˢ Ici 0) :=
    hχ.1.continuous.comp_continuousOn ((on_fst hlam_cont).mul continuousOn_snd)
  have hdχc : ContinuousOn (fun p : ℝ × ℝ => deriv χ ((y.state p.1).lam ρ * p.2)) (Icc 0 s_hi ×ˢ Ici 0) :=
    (hχ.1.continuous_deriv (by norm_num)).comp_continuousOn ((on_fst hlam_cont).mul continuousOn_snd)
  have hZu_jc : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).rawZu ν ρ F p.2) (Icc 0 s_hi ×ˢ Ici 0) :=
    (((on_fst hq_cont).mul continuousOn_const).mul hF_jcont).sub hprofF_jcont
  have hZv_jc : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).rawZv ν ρ T p.2) (Icc 0 s_hi ×ˢ Ici 0) :=
    (((on_fst hq_cont).mul (hT_jcont.sub (on_fst hTh_cont))).sub hprofW_jcont).add (on_fst hWh_cont)
  have hDVu_jc : ContinuousOn (fun p : ℝ × ℝ => dilOp ((y.state p.1).cutVu ν ρ χ F) p.2)
      (Icc 0 s_hi ×ˢ Ici 0) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => -(p.2 * ((y.state p.1).lam ρ * deriv χ ((y.state p.1).lam ρ * p.2) *
        (y.state p.1).rawZu ν ρ F p.2 + χ ((y.state p.1).lam ρ * p.2) *
        ((y.state p.1).q * ν * (y.state p.1).lam ρ * dSpace F (y.τ p.1) ((y.state p.1).lam ρ * p.2) -
          profF' ν (y.β p.1) p.2)))) (Icc 0 s_hi ×ˢ Ici 0) :=
      (continuousOn_snd.mul
        ((((on_fst hlam_cont).mul hdχc).mul hZu_jc).add
          (hχc.mul (((((on_fst hq_cont).mul continuousOn_const).mul
            (on_fst hlam_cont)).mul hdF_jcont).sub hprofF'_jcont)))).neg
    refine hc.congr fun p hp => ?_
    unfold dilOp; rw [hVu_deriv p.1 hp.1 p.2, hZu_deriv p.1 hp.1 p.2]
  have hDVv_jc : ContinuousOn (fun p : ℝ × ℝ => dilOp ((y.state p.1).cutVv ν ρ χ T) p.2)
      (Icc 0 s_hi ×ˢ Ici 0) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => -(p.2 * ((y.state p.1).lam ρ * deriv χ ((y.state p.1).lam ρ * p.2) *
        (y.state p.1).rawZv ν ρ T p.2 + χ ((y.state p.1).lam ρ * p.2) *
        ((y.state p.1).q * (y.state p.1).lam ρ * dSpace T (y.τ p.1) ((y.state p.1).lam ρ * p.2) -
          profW' ν (y.β p.1) p.2)))) (Icc 0 s_hi ×ˢ Ici 0) :=
      (continuousOn_snd.mul
        ((((on_fst hlam_cont).mul hdχc).mul hZv_jc).add
          (hχc.mul ((((on_fst hq_cont).mul (on_fst hlam_cont)).mul hdT_jcont).sub hprofW'_jcont)))).neg
    refine hc.congr fun p hp => ?_
    unfold dilOp; rw [hVv_deriv p.1 hp.1 p.2, hZv_deriv p.1 hp.1 p.2]
  obtain ⟨M1, _, hM1⟩ := hbd_cpt_supp (g := fun t x => dilOp ((y.state t).cutVu ν ρ χ F) x) hDVu_jc fun t ht x hx => by
    obtain ⟨h0, h1, _⟩ := hχ_van_X₀ t ht x hx
    unfold dilOp; rw [hVu_deriv t ht x, h0, h1]; ring
  obtain ⟨M2, _, hM2⟩ := hbd_cpt_supp (g := fun t x => dilOp ((y.state t).cutVv ν ρ χ T) x) hDVv_jc fun t ht x hx => by
    obtain ⟨h0, h1, _⟩ := hχ_van_X₀ t ht x hx
    unfold dilOp; rw [hVv_deriv t ht x, h0, h1]; ring
  refine hsig_right (fun t ht => ?_) (fun x hx => ?_) ⟨M1 + M2, 0, fun t ht x hx => by
    rw [pow_zero, mul_one]; exact add_le_add (hM1 t ht x hx) (hM2 t ht x hx)⟩
  · obtain ⟨hmF, hmT, hmdF, hmdT⟩ := hFT_meas t ht
    obtain ⟨hmf, hmw, hmf', hmw'⟩ := hprof_meas t ht
    have hmχ : Measurable (fun x => χ ((y.state t).lam ρ * x)) :=
      (hχ.1.continuous.comp (continuous_const.mul continuous_id)).measurable
    have hmdχ : Measurable (fun x => deriv χ ((y.state t).lam ρ * x)) :=
      ((hχ.1.continuous_deriv (by norm_num)).comp (continuous_const.mul continuous_id)).measurable
    have hmZu : Measurable ((y.state t).rawZu ν ρ F) := (measurable_const.mul hmF).sub hmf
    have hmZv : Measurable ((y.state t).rawZv ν ρ T) :=
      ((measurable_const.mul (hmT.sub measurable_const)).sub hmw).add measurable_const
    constructor
    · have heq : dilOp ((y.state t).cutVu ν ρ χ F) = fun x =>
          -(x * ((y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) *
            (y.state t).rawZu ν ρ F x +
            χ ((y.state t).lam ρ * x) * ((y.state t).q * ν * (y.state t).lam ρ *
              dSpace F (y.τ t) ((y.state t).lam ρ * x) - profF' ν (y.β t) x))) :=
        funext fun x => by unfold dilOp; rw [hVu_deriv t ht x, hZu_deriv t ht x]
      rw [heq]
      exact (measurable_id.mul (((measurable_const.mul hmdχ).mul hmZu).add
        (hmχ.mul ((measurable_const.mul hmdF).sub hmf')))).neg
    · have heq : dilOp ((y.state t).cutVv ν ρ χ T) = fun x =>
          -(x * ((y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) *
            (y.state t).rawZv ν ρ T x +
            χ ((y.state t).lam ρ * x) * ((y.state t).q * (y.state t).lam ρ *
              dSpace T (y.τ t) ((y.state t).lam ρ * x) - profW' ν (y.β t) x))) :=
        funext fun x => by unfold dilOp; rw [hVv_deriv t ht x, hZv_deriv t ht x]
      rw [heq]
      exact (measurable_id.mul (((measurable_const.mul hmdχ).mul hmZv).add
        (hmχ.mul ((measurable_const.mul hmdT).sub hmw')))).neg
  · exact ⟨to_right (slice_fst (g := fun t x => dilOp ((y.state t).cutVu ν ρ χ F) x) hDVu_jc x hx),
      to_right (slice_fst (g := fun t x => dilOp ((y.state t).cutVv ν ρ χ T) x) hDVv_jc x hx)⟩

set_option maxHeartbeats 1200000 in
private lemma chart_part2c_T4 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin)
    {ρ : ℕ} {R : ℝ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj}
    {s_hi X₀ β_lo β_hi M_prof Cs : ℝ}
    (hρ0 : (0 : ℝ) < ρ) (hχ : IsPhysCutoff R χ) (hs_hi_pos : 0 < s_hi) (hX₀_pos : 0 < X₀)
    (hM_prof_nn : 0 ≤ M_prof) (hCs1 : 1 ≤ Cs)
    (hβ_cont : ContinuousOn y.β (Icc 0 s_hi))
    (hβ_in_Icc : ∀ t ∈ Icc 0 s_hi, y.β t ∈ Icc β_lo β_hi)
    (hβ_pos_all : ∀ t ∈ Icc 0 s_hi, 0 < y.β t)
    (hK_pos_all : ∀ t ∈ Icc 0 s_hi, 0 < y.K t)
    (hB_t_cont : ContinuousOn (fun t => (y.state t).B ρ) (Icc 0 s_hi))
    (hμ_cont : ContinuousOn (fun t => refMu ν (y.β t)) (Icc 0 s_hi))
    (hb_t_cont : ContinuousOn (fun t => (y.state t).b) (Icc 0 s_hi))
    (he_cont : ContinuousOn (fun t => (y.state t).speedE ν ρ) (Icc 0 s_hi))
    (hε_cont : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc 0 s_hi))
    (hlam_cont : ContinuousOn (fun t => (y.state t).lam ρ) (Icc 0 s_hi))
    (hq_cont : ContinuousOn (fun t => (y.state t).q) (Icc 0 s_hi))
    (hTh_cont : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc 0 s_hi))
    (hWh_cont : ContinuousOn (fun t => (y.state t).Wh) (Icc 0 s_hi))
    (hCs : ∀ t ∈ Icc 0 s_hi,
      |((y.state t).speedE ν ρ)| ≤ Cs ∧ |((y.state t).eps ν ρ)| ≤ Cs ∧
      |((y.state t).mu ν)| ≤ Cs ∧ |((y.state t).b)| ≤ Cs ∧ |((y.state t).Wh)| ≤ Cs)
    (hF_jcont : ContinuousOn (fun p : ℝ × ℝ => F (y.τ p.1) ((y.state p.1).lam ρ * p.2)) (Icc 0 s_hi ×ˢ Ici 0))
    (hT_jcont : ContinuousOn (fun p : ℝ × ℝ => T (y.τ p.1) ((y.state p.1).lam ρ * p.2)) (Icc 0 s_hi ×ˢ Ici 0))
    (hdF_jcont : ContinuousOn (fun p : ℝ × ℝ => dSpace F (y.τ p.1) ((y.state p.1).lam ρ * p.2)) (Icc 0 s_hi ×ˢ Ici 0))
    (hdT_jcont : ContinuousOn (fun p : ℝ × ℝ => dSpace T (y.τ p.1) ((y.state p.1).lam ρ * p.2)) (Icc 0 s_hi ×ˢ Ici 0))
    (hprofF_jcont : ContinuousOn (fun p : ℝ × ℝ => profF ν (y.β p.1) p.2) (Icc 0 s_hi ×ˢ Ici 0))
    (hprofF'_jcont : ContinuousOn (fun p : ℝ × ℝ => profF' ν (y.β p.1) p.2) (Icc 0 s_hi ×ˢ Ici 0))
    (hprofW_jcont : ContinuousOn (fun p : ℝ × ℝ => profW ν (y.β p.1) p.2) (Icc 0 s_hi ×ˢ Ici 0))
    (hprofW'_jcont : ContinuousOn (fun p : ℝ × ℝ => profW' ν (y.β p.1) p.2) (Icc 0 s_hi ×ˢ Ici 0))
    (hZu_deriv : ∀ t ∈ Icc 0 s_hi, ∀ x : ℝ,
      deriv ((y.state t).rawZu ν ρ F) x =
        (y.state t).q * ν * (y.state t).lam ρ * dSpace F (y.τ t) ((y.state t).lam ρ * x) -
          profF' ν (y.β t) x)
    (hZv_deriv : ∀ t ∈ Icc 0 s_hi, ∀ x : ℝ,
      deriv ((y.state t).rawZv ν ρ T) x =
        (y.state t).q * (y.state t).lam ρ * dSpace T (y.τ t) ((y.state t).lam ρ * x) -
          profW' ν (y.β t) x)
    (hχ_van_X₀ : ∀ t ∈ Icc 0 s_hi, ∀ x > X₀,
      χ ((y.state t).lam ρ * x) = 0 ∧ deriv χ ((y.state t).lam ρ * x) = 0 ∧
      deriv (deriv χ) ((y.state t).lam ρ * x) = 0)
    (hFT_meas : ∀ t ∈ Icc 0 s_hi,
      Measurable (fun x => F (y.τ t) ((y.state t).lam ρ * x)) ∧
      Measurable (fun x => T (y.τ t) ((y.state t).lam ρ * x)) ∧
      Measurable (fun x => dSpace F (y.τ t) ((y.state t).lam ρ * x)) ∧
      Measurable (fun x => dSpace T (y.τ t) ((y.state t).lam ρ * x)))
    (hprof_meas : ∀ t ∈ Icc 0 s_hi,
      Measurable (refSdotU ν (y.β t)) ∧ Measurable (refSdotV ν (y.β t)) ∧
      Measurable (profF ν (y.β t)) ∧ Measurable (profW ν (y.β t)) ∧
      Measurable (profF' ν (y.β t)) ∧ Measurable (profW' ν (y.β t)))
    (hM4_cont : ∀ x ≥ 0,
      ContinuousOn (fun b => profF ν b x) (Icc β_lo β_hi) ∧
      ContinuousOn (fun b => profW ν b x) (Icc β_lo β_hi) ∧
      ContinuousOn (fun b => refSdotU ν b x) (Icc β_lo β_hi) ∧
      ContinuousOn (fun b => refSdotV ν b x) (Icc β_lo β_hi))
    (hM_prof : ∀ b ∈ Icc β_lo β_hi, ∀ x ≥ 0,
      |profF ν b x| ≤ M_prof * (1 + x) ^ 4 ∧ |profW ν b x| ≤ M_prof * (1 + x) ^ 4 ∧
      |refSdotU ν b x| ≤ M_prof * (1 + x) ^ 4 ∧ |refSdotV ν b x| ≤ M_prof * (1 + x) ^ 4)
    (hβ : βmin ≤ y.β 0)
    (hsig_right : ∀ {gu gv : ℝ → ℝ → ℝ},
      (∀ t ∈ Icc 0 s_hi, Measurable (gu t) ∧ Measurable (gv t)) →
      (∀ x ≥ 0, Tendsto (fun t => gu t x) (𝓝[>] 0) (𝓝 (gu 0 x)) ∧
        Tendsto (fun t => gv t x) (𝓝[>] 0) (𝓝 (gv 0 x))) →
      (∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc 0 s_hi, ∀ x ≥ 0, |gu t x| + |gv t x| ≤ M * (1 + x) ^ k) →
      Tendsto (fun t => if ht : βmin ≤ y.β t then (Φ.PF.five (y.β t) ht).sigmaFn (gu t) (gv t) else 0)
        (𝓝[>] 0) (𝓝 ((Φ.PF.five (y.β 0) hβ).sigmaFn (gu 0) (gv 0)))) :
    Tendsto (fun t => if htβ : βmin ≤ y.β t then
      (Φ.PF.five (y.β t) htβ).sigmaFn (bulkPhaseU ν ρ χ F T y (Ici 0) t)
        (bulkPhaseV ν ρ χ F T y (Ici 0) t) else 0)
      (𝓝[>] 0)
      (𝓝 ((Φ.PF.five (y.β 0) hβ).sigmaFn (bulkPhaseU ν ρ χ F T y (Ici 0) 0)
        (bulkPhaseV ν ρ χ F T y (Ici 0) 0))) := by
  have hIoo_mem : Ioo (0 : ℝ) s_hi ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hs_hi_pos
  have to_right : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 s_hi) → Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := fun hf =>
    (hf 0 ⟨le_rfl, hs_hi_pos.le⟩).mono_left
      (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (Filter.mem_of_superset hIoo_mem fun t ht => ⟨ht.1.le, ht.2.le⟩)))
  have on_fst : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 s_hi) →
      ContinuousOn (fun p : ℝ × ℝ => f p.1) (Icc 0 s_hi ×ˢ Ici 0) :=
    fun hf => hf.comp continuousOn_fst fun p hp => hp.1
  have slice_fst : ∀ {g : ℝ → ℝ → ℝ},
      ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc 0 s_hi ×ˢ Ici 0) →
      ∀ x ≥ 0, ContinuousOn (fun t => g t x) (Icc 0 s_hi) := fun hg x hx =>
    hg.comp (f := fun t : ℝ => (t, x)) (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨ht, hx⟩
  have hbd_cpt_supp : ∀ {g : ℝ → ℝ → ℝ},
      ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc 0 s_hi ×ˢ Ici 0) →
      (∀ t ∈ Icc 0 s_hi, ∀ x > X₀, g t x = 0) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 s_hi, ∀ x ≥ 0, |g t x| ≤ M := by
    intro g hcg hvg
    have hK : IsCompact (Icc (0 : ℝ) s_hi ×ˢ Icc (0 : ℝ) X₀) := isCompact_Icc.prod isCompact_Icc
    have hne : (Icc (0 : ℝ) s_hi ×ˢ Icc (0 : ℝ) X₀).Nonempty := ⟨(0, 0), ⟨le_rfl, hs_hi_pos.le⟩, ⟨le_rfl, hX₀_pos.le⟩⟩
    obtain ⟨p₀, _, hp₀⟩ := hK.exists_isMaxOn hne (hcg.mono (Set.prod_mono Subset.rfl fun x (hx : x ∈ Icc (0 : ℝ) X₀) => hx.1)).abs
    refine ⟨|g p₀.1 p₀.2|, abs_nonneg _, fun t ht x hx => ?_⟩
    rcases le_or_gt x X₀ with hle | hgt
    · exact hp₀ (show (t, x) ∈ Icc 0 s_hi ×ˢ Icc 0 X₀ from ⟨ht, hx, hle⟩)
    · rw [hvg t ht x hgt, abs_zero]; exact abs_nonneg _
  let Ku : ℝ → ℝ → ℝ := fun t x =>
    let ys := y.state t
    let lam := ys.lam ρ
    nonlinExpU ν ρ χ F T ys x - ys.mu ν * ys.cutVu ν ρ χ F x -
      ν * (lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZu ν ρ F x +
        2 * lam * deriv χ (lam * x) * deriv (ys.rawZu ν ρ F) x)
  let Kv : ℝ → ℝ → ℝ := fun t x =>
    let ys := y.state t
    let lam := ys.lam ρ
    nonlinExpV ν ρ χ F T ys x -
      (lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZv ν ρ T x +
        2 * lam * deriv χ (lam * x) * deriv (ys.rawZv ν ρ T) x)
  let Pu : ℝ → ℝ → ℝ := fun t x =>
    let ys := y.state t
    ys.speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x) -
      (1 - χ (ys.lam ρ * x)) * (2 * ys.mu ν * ys.b * refF0U ν (y.β t) x +
        ys.speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x))
  let Pv : ℝ → ℝ → ℝ := fun t x =>
    let ys := y.state t
    ys.eps ν ρ * ys.yh ν x - ys.speedE ν ρ * refSdotV ν (y.β t) x -
      (1 - χ (ys.lam ρ * x)) * (ys.eps ν ρ * ys.yh ν x - ys.speedE ν ρ * refSdotV ν (y.β t) x)
  have hsplit_u : ∀ t x, bulkPhaseU ν ρ χ F T y (Ici 0) t x = Ku t x + Pu t x := fun t x => by
    rw [bulkPhaseU_eq_expanded]; dsimp only [Ku, Pu]; ring
  have hsplit_v : ∀ t x, bulkPhaseV ν ρ χ F T y (Ici 0) t x = Kv t x + Pv t x := fun t x => by
    rw [bulkPhaseV_eq_expanded]; dsimp only [Kv, Pv]; ring
  have hχc : ContinuousOn (fun p : ℝ × ℝ => χ ((y.state p.1).lam ρ * p.2)) (Icc 0 s_hi ×ˢ Ici 0) :=
    hχ.1.continuous.comp_continuousOn ((on_fst hlam_cont).mul continuousOn_snd)
  have hdχc : ContinuousOn (fun p : ℝ × ℝ => deriv χ ((y.state p.1).lam ρ * p.2)) (Icc 0 s_hi ×ˢ Ici 0) :=
    (hχ.1.continuous_deriv (by norm_num)).comp_continuousOn ((on_fst hlam_cont).mul continuousOn_snd)
  have hddχ_cont : Continuous (deriv (deriv χ)) := by
    have h2 : ContDiff ℝ 2 χ := hχ.1.of_le (by simp)
    exact ((contDiff_succ_iff_deriv (n := 1)).mp h2).2.2.continuous_deriv (by norm_num)
  have hddχc : ContinuousOn (fun p : ℝ × ℝ => deriv (deriv χ) ((y.state p.1).lam ρ * p.2)) (Icc 0 s_hi ×ˢ Ici 0) :=
    hddχ_cont.comp_continuousOn ((on_fst hlam_cont).mul continuousOn_snd)
  have hZu_jc : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).rawZu ν ρ F p.2) (Icc 0 s_hi ×ˢ Ici 0) :=
    (((on_fst hq_cont).mul continuousOn_const).mul hF_jcont).sub hprofF_jcont
  have hZv_jc : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).rawZv ν ρ T p.2) (Icc 0 s_hi ×ˢ Ici 0) :=
    (((on_fst hq_cont).mul (hT_jcont.sub (on_fst hTh_cont))).sub hprofW_jcont).add (on_fst hWh_cont)
  have hsqrtE_jc : ContinuousOn (fun p : ℝ × ℝ => √(Real.exp (profW ν (y.β p.1) p.2))) (Icc 0 s_hi ×ˢ Ici 0) :=
    Real.continuous_sqrt.comp_continuousOn (Real.continuous_exp.comp_continuousOn hprofW_jcont)
  have hburn_jc : ContinuousOn (fun p : ℝ × ℝ => burnDensity ν ρ χ F T (y.state p.1) p.2)
      (Icc 0 s_hi ×ˢ Ici 0) := by
    unfold burnDensity lawQB ChartState.yh profEvalE
    have hB_jc := on_fst hB_t_cont
    have hWh_jc := on_fst hWh_cont
    have hz_jc := (hprofW_jcont.sub hWh_jc).add hZv_jc
    have hlaw_jc : ContinuousOn (fun p : ℝ × ℝ =>
        (y.state p.1).B ρ * ((1 + (profW ν (y.β p.1) p.2 - (y.state p.1).Wh +
          (y.state p.1).rawZv ν ρ T p.2) / ((ρ : ℝ) * (y.state p.1).B ρ)) ^ ρ - 1) -
        (profW ν (y.β p.1) p.2 - (y.state p.1).Wh + (y.state p.1).rawZv ν ρ T p.2))
        (Icc 0 s_hi ×ˢ Ici 0) :=
      (hB_jc.mul (((continuousOn_const.add (hz_jc.div (continuousOn_const.mul hB_jc) fun p hp =>
        (mul_pos hρ0 (rpow_pos_of_pos (div_pos (hβ_pos_all p.1 hp.1)
          (mul_pos hρ0 (hK_pos_all p.1 hp.1))) _)).ne')).pow ρ).sub continuousOn_const)).sub hz_jc
    exact (hχc.mul hsqrtE_jc).mul
      (((((hprofF_jcont.add hZu_jc).mul (Real.continuous_exp.comp_continuousOn (hZv_jc.add hlaw_jc))).sub hprofF_jcont).sub hZu_jc).sub
        (hprofF_jcont.mul hZv_jc))
  have hKu_jc : ContinuousOn (fun p : ℝ × ℝ => Ku p.1 p.2) (Icc 0 s_hi ×ˢ Ici 0) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ =>
        -(√(Real.exp (profW ν (y.β p.1) p.2)) * burnDensity ν ρ χ F T (y.state p.1) p.2) -
        (y.state p.1).mu ν * (χ ((y.state p.1).lam ρ * p.2) * (y.state p.1).rawZu ν ρ F p.2) -
        ν * ((y.state p.1).lam ρ ^ 2 * deriv (deriv χ) ((y.state p.1).lam ρ * p.2) *
          (y.state p.1).rawZu ν ρ F p.2 +
          2 * (y.state p.1).lam ρ * deriv χ ((y.state p.1).lam ρ * p.2) *
          ((y.state p.1).q * ν * (y.state p.1).lam ρ * dSpace F (y.τ p.1) ((y.state p.1).lam ρ * p.2) -
            profF' ν (y.β p.1) p.2))) (Icc 0 s_hi ×ˢ Ici 0) :=
      ((hsqrtE_jc.mul hburn_jc).neg.sub
        ((on_fst hμ_cont).mul (hχc.mul hZu_jc))).sub
        (continuousOn_const.mul
          ((((((on_fst hlam_cont).pow 2).mul hddχc).mul hZu_jc)).add
            (((continuousOn_const.mul (on_fst hlam_cont)).mul hdχc).mul
              (((((on_fst hq_cont).mul continuousOn_const).mul
                (on_fst hlam_cont)).mul hdF_jcont).sub hprofF'_jcont))))
    refine hc.congr fun p hp => ?_
    dsimp only [Ku]; unfold nonlinExpU profEvalE ChartState.cutVu; rw [hZu_deriv p.1 hp.1 p.2]; rfl
  have hKv_jc : ContinuousOn (fun p : ℝ × ℝ => Kv p.1 p.2) (Icc 0 s_hi ×ˢ Ici 0) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ =>
        ν⁻¹ * √(Real.exp (profW ν (y.β p.1) p.2)) * burnDensity ν ρ χ F T (y.state p.1) p.2 -
        ((y.state p.1).lam ρ ^ 2 * deriv (deriv χ) ((y.state p.1).lam ρ * p.2) *
          (y.state p.1).rawZv ν ρ T p.2 +
          2 * (y.state p.1).lam ρ * deriv χ ((y.state p.1).lam ρ * p.2) *
          ((y.state p.1).q * (y.state p.1).lam ρ * dSpace T (y.τ p.1) ((y.state p.1).lam ρ * p.2) -
            profW' ν (y.β p.1) p.2))) (Icc 0 s_hi ×ˢ Ici 0) :=
      (((continuousOn_const.mul hsqrtE_jc).mul hburn_jc).sub
        ((((((on_fst hlam_cont).pow 2).mul hddχc).mul hZv_jc)).add
          (((continuousOn_const.mul (on_fst hlam_cont)).mul hdχc).mul
            ((((on_fst hq_cont).mul (on_fst hlam_cont)).mul hdT_jcont).sub hprofW'_jcont))))
    refine hc.congr fun p hp => ?_
    dsimp only [Kv]; unfold nonlinExpV profEvalE; rw [hZv_deriv p.1 hp.1 p.2]; rfl
  obtain ⟨MKu, _, hMKu⟩ := hbd_cpt_supp hKu_jc fun t ht x hx => by
    obtain ⟨h0, h1, h2⟩ := hχ_van_X₀ t ht x hx
    dsimp only [Ku]; unfold nonlinExpU burnDensity ChartState.cutVu; rw [h0, h1, h2]; ring
  obtain ⟨MKv, _, hMKv⟩ := hbd_cpt_supp hKv_jc fun t ht x hx => by
    obtain ⟨h0, h1, h2⟩ := hχ_van_X₀ t ht x hx
    dsimp only [Kv]; unfold nonlinExpV burnDensity; rw [h0, h1, h2]; ring
  refine hsig_right (fun t ht => ?_) (fun x hx => ?_)
    ⟨MKu + MKv + 12 * Cs ^ 2 * (M_prof + Cs), 4, fun t ht x hx => ?_⟩
  · obtain ⟨hmF, hmT, hmdF, hmdT⟩ := hFT_meas t ht
    obtain ⟨hmSdu, hmSdv, hmf, hmw, hmf', hmw'⟩ := hprof_meas t ht
    have hmχ : Measurable (fun x => χ ((y.state t).lam ρ * x)) :=
      (hχ.1.continuous.comp (continuous_const.mul continuous_id)).measurable
    have hmdχ : Measurable (fun x => deriv χ ((y.state t).lam ρ * x)) :=
      ((hχ.1.continuous_deriv (by norm_num)).comp (continuous_const.mul continuous_id)).measurable
    have hmddχ : Measurable (fun x => deriv (deriv χ) ((y.state t).lam ρ * x)) :=
      (hddχ_cont.comp (continuous_const.mul continuous_id)).measurable
    have hmZu : Measurable ((y.state t).rawZu ν ρ F) := (measurable_const.mul hmF).sub hmf
    have hmZv : Measurable ((y.state t).rawZv ν ρ T) :=
      ((measurable_const.mul (hmT.sub measurable_const)).sub hmw).add measurable_const
    have hmdZu : Measurable (deriv ((y.state t).rawZu ν ρ F)) := by
      have heq : deriv ((y.state t).rawZu ν ρ F) = fun x =>
          (y.state t).q * ν * (y.state t).lam ρ * dSpace F (y.τ t) ((y.state t).lam ρ * x) -
            profF' ν (y.β t) x := funext fun x => hZu_deriv t ht x
      rw [heq]; exact (measurable_const.mul hmdF).sub hmf'
    have hmdZv : Measurable (deriv ((y.state t).rawZv ν ρ T)) := by
      have heq : deriv ((y.state t).rawZv ν ρ T) = fun x =>
          (y.state t).q * (y.state t).lam ρ * dSpace T (y.τ t) ((y.state t).lam ρ * x) -
            profW' ν (y.β t) x := funext fun x => hZv_deriv t ht x
      rw [heq]; exact (measurable_const.mul hmdT).sub hmw'
    have hmSqrtE : Measurable (fun x => √(Real.exp (profW ν (y.β t) x))) :=
      Real.continuous_sqrt.measurable.comp (Real.continuous_exp.measurable.comp hmw)
    have hmYh : Measurable ((y.state t).yh ν) := hmw.sub measurable_const
    have hmLaw : Measurable (fun x => lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) := by
      unfold lawQB
      exact (measurable_const.mul (((measurable_const.add ((hmYh.add hmZv).div_const _)).pow_const ρ).sub measurable_const)).sub
        (hmYh.add hmZv)
    have hmBurn : Measurable (burnDensity ν ρ χ F T (y.state t)) := by
      unfold burnDensity profEvalE
      exact (hmχ.mul hmSqrtE).mul
        (((((hmf.add hmZu).mul (Real.continuous_exp.measurable.comp (hmZv.add hmLaw))).sub hmf).sub hmZu).sub
          (hmf.mul hmZv))
    have hmKu : Measurable (Ku t) := by
      dsimp only [Ku]; unfold nonlinExpU profEvalE ChartState.cutVu
      exact (((hmSqrtE.mul hmBurn).neg.sub (measurable_const.mul (hmχ.mul hmZu))).sub
        (measurable_const.mul (((measurable_const.mul hmddχ).mul hmZu).add ((measurable_const.mul hmdχ).mul hmdZu))))
    have hmKv : Measurable (Kv t) := by
      dsimp only [Kv]; unfold nonlinExpV profEvalE
      exact (((measurable_const.mul hmSqrtE).mul hmBurn).sub
        (((measurable_const.mul hmddχ).mul hmZv).add ((measurable_const.mul hmdχ).mul hmdZv)))
    have hmPu : Measurable (Pu t) := by
      dsimp only [Pu]; unfold refF0U
      exact (measurable_const.mul (hmf.sub hmSdu)).sub
        ((measurable_const.sub hmχ).mul ((measurable_const.mul hmf).add (measurable_const.mul (hmf.sub hmSdu))))
    have hmPv : Measurable (Pv t) := by
      dsimp only [Pv]
      exact ((measurable_const.mul hmYh).sub (measurable_const.mul hmSdv)).sub
        ((measurable_const.sub hmχ).mul ((measurable_const.mul hmYh).sub (measurable_const.mul hmSdv)))
    exact ⟨by rw [show bulkPhaseU ν ρ χ F T y (Ici 0) t = fun x => Ku t x + Pu t x from
          funext fun x => hsplit_u t x]; exact hmKu.add hmPu,
      by rw [show bulkPhaseV ν ρ χ F T y (Ici 0) t = fun x => Kv t x + Pv t x from
          funext fun x => hsplit_v t x]; exact hmKv.add hmPv⟩
  · have h1χc : ContinuousOn (fun t => 1 - χ ((y.state t).lam ρ * x)) (Icc 0 s_hi) :=
      (continuousOn_const (c := (1 : ℝ))).sub
        (hχ.1.continuous.comp_continuousOn (hlam_cont.mul (continuousOn_const (c := x))))
    have hFc := (hM4_cont x hx).1.comp hβ_cont hβ_in_Icc
    have hWc := (hM4_cont x hx).2.1.comp hβ_cont hβ_in_Icc
    have hSduc := (hM4_cont x hx).2.2.1.comp hβ_cont hβ_in_Icc
    have hSdvc := (hM4_cont x hx).2.2.2.comp hβ_cont hβ_in_Icc
    have hPu_c : ContinuousOn (fun t => Pu t x) (Icc 0 s_hi) :=
      (he_cont.mul (hFc.sub hSduc)).sub
        (h1χc.mul (((((continuousOn_const (c := (2 : ℝ))).mul hμ_cont).mul hb_t_cont).mul hFc).add
          (he_cont.mul (hFc.sub hSduc))))
    have hPv_c : ContinuousOn (fun t => Pv t x) (Icc 0 s_hi) :=
      ((hε_cont.mul (hWc.sub hWh_cont)).sub (he_cont.mul hSdvc)).sub
        (h1χc.mul ((hε_cont.mul (hWc.sub hWh_cont)).sub (he_cont.mul hSdvc)))
    have hKu_c : ContinuousOn (fun t => Ku t x) (Icc 0 s_hi) := slice_fst (g := Ku) hKu_jc x hx
    have hKv_c : ContinuousOn (fun t => Kv t x) (Icc 0 s_hi) := slice_fst (g := Kv) hKv_jc x hx
    exact ⟨by simpa only [hsplit_u] using (to_right hKu_c).add (to_right hPu_c),
      by simpa only [hsplit_v] using (to_right hKv_c).add (to_right hPv_c)⟩
  · rw [hsplit_u t x, hsplit_v t x]
    obtain ⟨he_b, hε_b, hμ_b, hb_b, hWh_b⟩ := hCs t ht
    obtain ⟨hf_b, hw_b, hsdu_b, hsdv_b⟩ := hM_prof (y.β t) (hβ_in_Icc t ht) x hx
    have h1x4 : (1 : ℝ) ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith)
    have h1χ : |1 - χ ((y.state t).lam ρ * x)| ≤ 1 := by
      have hb := hχ.2.2.1 ((y.state t).lam ρ * x); rw [abs_le]; constructor <;> linarith
    have hPu_b : |Pu t x| ≤ 6 * Cs ^ 2 * M_prof * (1 + x) ^ 4 := by
      dsimp only [Pu]; unfold refF0U
      have h1 : |(y.state t).speedE ν ρ * (profF ν (y.β t) x - refSdotU ν (y.β t) x)| ≤
          2 * Cs * M_prof * (1 + x) ^ 4 := by
        rw [abs_mul]
        have hsub := (abs_sub _ _).trans (add_le_add hf_b hsdu_b)
        exact (mul_le_mul he_b hsub (abs_nonneg _) (by linarith)).trans_eq (by ring)
      have h2 : |2 * (y.state t).mu ν * (y.state t).b * profF ν (y.β t) x| ≤
          2 * Cs ^ 2 * M_prof * (1 + x) ^ 4 := by
        rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        have hmb : |(y.state t).mu ν| * |(y.state t).b| ≤ Cs * Cs :=
          mul_le_mul hμ_b hb_b (abs_nonneg _) (by linarith)
        have h3 : 2 * (|(y.state t).mu ν| * |(y.state t).b|) * |profF ν (y.β t) x| ≤
            2 * (Cs * Cs) * (M_prof * (1 + x) ^ 4) :=
          mul_le_mul (by linarith) hf_b (abs_nonneg _) (by positivity)
        linarith only [h3]
      have h2' : |(1 - χ ((y.state t).lam ρ * x)) * (2 * (y.state t).mu ν * (y.state t).b * profF ν (y.β t) x +
            (y.state t).speedE ν ρ * (profF ν (y.β t) x - refSdotU ν (y.β t) x))| ≤
          2 * Cs ^ 2 * M_prof * (1 + x) ^ 4 + 2 * Cs * M_prof * (1 + x) ^ 4 := by
        rw [abs_mul]
        exact (mul_le_mul h1χ ((abs_add_le _ _).trans (add_le_add h2 h1))
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h3 := (abs_sub _ _).trans (add_le_add h1 h2')
      have hCs_sq : Cs ≤ Cs ^ 2 := by nlinarith only [hCs1]
      have hM4 : 0 ≤ M_prof * (1 + x) ^ 4 := by positivity
      nlinarith only [h3, hCs_sq, hM4]
    have hPv_b : |Pv t x| ≤ 6 * Cs ^ 2 * (M_prof + Cs) * (1 + x) ^ 4 := by
      dsimp only [Pv]; unfold ChartState.yh
      have hyh_b : |profW ν (y.β t) x - (y.state t).Wh| ≤ (M_prof + Cs) * (1 + x) ^ 4 := by
        have h1 := (abs_sub _ _).trans (add_le_add hw_b hWh_b)
        have h2 : Cs ≤ Cs * (1 + x) ^ 4 := le_mul_of_one_le_right (by linarith) h1x4
        linarith only [h1, h2]
      have h1 : |(y.state t).eps ν ρ * (profW ν (y.β t) x - (y.state t).Wh) -
          (y.state t).speedE ν ρ * refSdotV ν (y.β t) x| ≤
          Cs * (2 * M_prof + Cs) * (1 + x) ^ 4 := by
        have ha := (abs_mul _ _).trans_le (mul_le_mul hε_b hyh_b (abs_nonneg _) (by linarith))
        have hb := (abs_mul _ _).trans_le (mul_le_mul he_b hsdv_b (abs_nonneg _) (by linarith))
        have hsub := (abs_sub _ _).trans (add_le_add ha hb)
        linarith only [hsub]
      have h2' : |(1 - χ ((y.state t).lam ρ * x)) * ((y.state t).eps ν ρ * (profW ν (y.β t) x - (y.state t).Wh) -
            (y.state t).speedE ν ρ * refSdotV ν (y.β t) x)| ≤
          Cs * (2 * M_prof + Cs) * (1 + x) ^ 4 := by
        rw [abs_mul]
        exact (mul_le_mul h1χ h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h2 := (abs_sub _ _).trans (add_le_add h1 h2')
      have hCs_sq : Cs ≤ Cs ^ 2 := by nlinarith only [hCs1]
      have hpos : 0 ≤ (1 + x) ^ 4 := by positivity
      have hβeq : (y.state t).β = y.β t := rfl
      rw [hβeq]
      have hcoef : 2 * Cs * (2 * M_prof + Cs) ≤ 6 * Cs ^ 2 * (M_prof + Cs) := by
        have ha1 : Cs * M_prof ≤ Cs ^ 2 * M_prof := mul_le_mul_of_nonneg_right hCs_sq hM_prof_nn
        have ha2 : Cs ^ 2 ≤ Cs ^ 2 * Cs := le_mul_of_one_le_right (sq_nonneg Cs) hCs1
        have ha3 : 0 ≤ Cs ^ 2 * M_prof := mul_nonneg (sq_nonneg Cs) hM_prof_nn
        have ha4 : 0 ≤ Cs ^ 2 * Cs := mul_nonneg (sq_nonneg Cs) (by linarith only [hCs1])
        linarith only [ha1, ha2, ha3, ha4]
      have hmul := mul_le_mul_of_nonneg_right hcoef hpos
      linarith only [h2, hmul]
    have hK_le : |Ku t x| + |Kv t x| ≤ (MKu + MKv) * (1 + x) ^ 4 := by
      have h1 := add_le_add (hMKu t ht x hx) (hMKv t ht x hx)
      have h2 : 0 ≤ MKu + MKv := by linarith [abs_nonneg (Ku t x), abs_nonneg (Kv t x), hMKu t ht x hx, hMKv t ht x hx]
      exact h1.trans (le_mul_of_one_le_right h2 h1x4)
    have htri := add_le_add (abs_add_le (Ku t x) (Pu t x)) (abs_add_le (Kv t x) (Pv t x))
    have hpos : 0 ≤ (1 + x) ^ 4 := by positivity
    have h6 : 6 * Cs ^ 2 * M_prof + 6 * Cs ^ 2 * (M_prof + Cs) ≤ 12 * Cs ^ 2 * (M_prof + Cs) := by
      have hCs3 : 0 ≤ Cs ^ 2 * Cs := by positivity
      linarith only [hCs3]
    have h6' := mul_le_mul_of_nonneg_right h6 hpos
    linarith only [htri, hK_le, hPu_b, hPv_b, h6']

set_option maxHeartbeats 1200000 in
private lemma chart_part2c_T7 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin)
    {ρ : ℕ} {R : ℝ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj}
    {s_hi X₀ β_lo β_hi β₄ β₅ β₆ M_prof Cs : ℝ}
    (hχ : IsPhysCutoff R χ) (hs_hi_pos : 0 < s_hi) (hX₀_pos : 0 < X₀) (hCs1 : 1 ≤ Cs)
    (hβ_cont : ContinuousOn y.β (Icc 0 s_hi))
    (hβ_in_Icc : ∀ t ∈ Icc 0 s_hi, y.β t ∈ Icc β_lo β_hi)
    (hβ_min_all : ∀ t ∈ Icc 0 s_hi, βmin ≤ y.β t)
    (hβ_gt4 : ∀ t ∈ Icc 0 s_hi, β₄ < y.β t)
    (hβ_gt5 : ∀ t ∈ Icc 0 s_hi, β₅ < y.β t)
    (hβ_gt6 : ∀ t ∈ Icc 0 s_hi, β₆ < y.β t)
    (hb_t_cont : ContinuousOn (fun t => (y.state t).b) (Icc 0 s_hi))
    (hlam_cont : ContinuousOn (fun t => (y.state t).lam ρ) (Icc 0 s_hi))
    (hq_cont : ContinuousOn (fun t => (y.state t).q) (Icc 0 s_hi))
    (hTh_cont : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc 0 s_hi))
    (hWh_cont : ContinuousOn (fun t => (y.state t).Wh) (Icc 0 s_hi))
    (hb_bdd : ∀ t ∈ Icc 0 s_hi, |(y.state t).b| ≤ Cs)
    (hF_jcont : ContinuousOn (fun p : ℝ × ℝ => F (y.τ p.1) ((y.state p.1).lam ρ * p.2)) (Icc 0 s_hi ×ˢ Ici 0))
    (hT_jcont : ContinuousOn (fun p : ℝ × ℝ => T (y.τ p.1) ((y.state p.1).lam ρ * p.2)) (Icc 0 s_hi ×ˢ Ici 0))
    (hprofF_jcont : ContinuousOn (fun p : ℝ × ℝ => profF ν (y.β p.1) p.2) (Icc 0 s_hi ×ˢ Ici 0))
    (hprofW_jcont : ContinuousOn (fun p : ℝ × ℝ => profW ν (y.β p.1) p.2) (Icc 0 s_hi ×ˢ Ici 0))
    (hχ_van_X₀ : ∀ t ∈ Icc 0 s_hi, ∀ x > X₀, χ ((y.state t).lam ρ * x) = 0)
    (hFT_meas : ∀ t ∈ Icc 0 s_hi,
      Measurable (fun x => F (y.τ t) ((y.state t).lam ρ * x)) ∧
      Measurable (fun x => T (y.τ t) ((y.state t).lam ρ * x)))
    (hprof_meas : ∀ t ∈ Icc 0 s_hi,
      Measurable (refFaU ν (y.β t)) ∧ Measurable (refFaV ν (y.β t)) ∧
      Measurable (profF ν (y.β t)) ∧ Measurable (profW ν (y.β t)))
    (hM4_cont : ∀ x ≥ 0,
      ContinuousOn (fun b => profF ν b x) (Icc β_lo β_hi) ∧
      ContinuousOn (fun b => profW ν b x) (Icc β_lo β_hi) ∧
      ContinuousOn (fun b => refFaU ν b x) (Icc β_lo β_hi) ∧
      ContinuousOn (fun b => refFaV ν b x) (Icc β_lo β_hi))
    (hM_fa : ∀ b ∈ Icc β_lo β_hi, ∀ x ≥ 0,
      |refFaU ν b x| + |refFaV ν b x| ≤ M_prof * (1 + x) ^ 4)
    (hpc : ∀ i : ModeIdx, ContDiffOn ℝ 1
      (fun β => if hβ : βmin ≤ β then (Φ.PF.five β hβ).pinCoeff i else 0) (Ioi β₅))
    (hcl3 : ∀ (s₀ s₁ : ℝ) (β : ℝ → ℝ), s₀ < s₁ → ContinuousOn β (Icc s₀ s₁) →
      (∀ t ∈ Icc s₀ s₁, β₄ < β t) →
      ∀ (gu gv : ℝ → ℝ → ℝ),
        (∀ t ∈ Icc s₀ s₁, Measurable (gu t) ∧ Measurable (gv t)) →
        (∀ x ≥ 0, Tendsto (fun t => gu t x) (𝓝[>] s₀) (𝓝 (gu s₀ x)) ∧
          Tendsto (fun t => gv t x) (𝓝[>] s₀) (𝓝 (gv s₀ x))) →
        (∃ δ M : ℝ, ∃ k : ℕ, 0 < δ ∧ s₀ + δ ≤ s₁ ∧
          ∀ t ∈ Icc s₀ (s₀ + δ), ∀ x ≥ 0, |gu t x| + |gv t x| ≤ M * (1 + x) ^ k) →
        ∀ hβ₀ : βmin ≤ β s₀, ∀ i : ModeIdx,
          Tendsto (fun t => if ht : βmin ≤ β t then (Φ.PF.five (β t) ht).psiFn i (gu t) (gv t) else 0)
            (𝓝[>] s₀) (𝓝 ((Φ.PF.five (β s₀) hβ₀).psiFn i (gu s₀) (gv s₀))) ∧
          Tendsto (fun t => psiDotFn Φ.PF (β t) i (gu t) (gv t))
            (𝓝[>] s₀) (𝓝 (psiDotFn Φ.PF (β s₀) i (gu s₀) (gv s₀))))
    (hsigDot : ∀ (β : ℝ) (hβ : βmin ≤ β), β₆ < β → ∀ (u v : ℝ → ℝ),
      (∃ b : ℝ, 0 < b ∧ b < refA ν β ∧
        MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b) ∧
        MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)) →
      let cFn : ModeIdx → ℝ → ℝ := fun i β' =>
        if h : βmin ≤ β' then (Φ.PF.five β' h).pinCoeff i else 0
      sigmaDotFn Φ.PF β u v =
        refDot (cFn .weak) β * (Φ.PF.five β hβ).psiFn .weak u v +
        (Φ.PF.five β hβ).pinCoeff .weak * psiDotFn Φ.PF β .weak u v +
        refDot (cFn .amp) β * (Φ.PF.five β hβ).psiFn .amp u v +
        (Φ.PF.five β hβ).pinCoeff .amp * psiDotFn Φ.PF β .amp u v)
    (hβ : βmin ≤ y.β 0) :
    Tendsto (fun t => sigmaDotFn Φ.PF (y.β t)
      ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T))
      (𝓝[>] 0)
      (𝓝 (sigmaDotFn Φ.PF (y.β 0)
        ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T))) := by
  have hIoo_mem : Ioo (0 : ℝ) s_hi ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hs_hi_pos
  have to_right : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 s_hi) → Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := fun hf =>
    (hf 0 ⟨le_rfl, hs_hi_pos.le⟩).mono_left
      (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (Filter.mem_of_superset hIoo_mem fun t ht => ⟨ht.1.le, ht.2.le⟩)))
  have on_fst : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 s_hi) →
      ContinuousOn (fun p : ℝ × ℝ => f p.1) (Icc 0 s_hi ×ˢ Ici 0) :=
    fun hf => hf.comp continuousOn_fst fun p hp => hp.1
  have slice_fst : ∀ {g : ℝ → ℝ → ℝ},
      ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc 0 s_hi ×ˢ Ici 0) →
      ∀ x ≥ 0, ContinuousOn (fun t => g t x) (Icc 0 s_hi) := fun hg x hx =>
    hg.comp (f := fun t : ℝ => (t, x)) (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨ht, hx⟩
  have hbd_cpt_supp : ∀ {g : ℝ → ℝ → ℝ},
      ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc 0 s_hi ×ˢ Ici 0) →
      (∀ t ∈ Icc 0 s_hi, ∀ x > X₀, g t x = 0) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 s_hi, ∀ x ≥ 0, |g t x| ≤ M := by
    intro g hcg hvg
    have hK : IsCompact (Icc (0 : ℝ) s_hi ×ˢ Icc (0 : ℝ) X₀) := isCompact_Icc.prod isCompact_Icc
    have hne : (Icc (0 : ℝ) s_hi ×ˢ Icc (0 : ℝ) X₀).Nonempty := ⟨(0, 0), ⟨le_rfl, hs_hi_pos.le⟩, ⟨le_rfl, hX₀_pos.le⟩⟩
    obtain ⟨p₀, _, hp₀⟩ := hK.exists_isMaxOn hne (hcg.mono (Set.prod_mono Subset.rfl fun x (hx : x ∈ Icc (0 : ℝ) X₀) => hx.1)).abs
    refine ⟨|g p₀.1 p₀.2|, abs_nonneg _, fun t ht x hx => ?_⟩
    rcases le_or_gt x X₀ with hle | hgt
    · exact hp₀ (show (t, x) ∈ Icc 0 s_hi ×ˢ Icc 0 X₀ from ⟨ht, hx, hle⟩)
    · rw [hvg t ht x hgt, abs_zero]; exact abs_nonneg _
  have haug_meas : ∀ t ∈ Icc 0 s_hi,
      Measurable ((y.state t).augUu ν ρ χ F) ∧ Measurable ((y.state t).augUv ν ρ χ T) := by
    intro t ht
    obtain ⟨hmF, hmT⟩ := hFT_meas t ht
    obtain ⟨hmfau, hmfav, hmf, hmw⟩ := hprof_meas t ht
    have hmχ : Measurable (fun x => χ ((y.state t).lam ρ * x)) :=
      (hχ.1.continuous.comp (continuous_const.mul continuous_id)).measurable
    unfold ChartState.augUu ChartState.augUv ChartState.cutVu ChartState.cutVv ChartState.rawZu ChartState.rawZv
    exact ⟨(hmχ.mul ((measurable_const.mul hmF).sub hmf)).add (measurable_const.mul hmfau),
      (hmχ.mul (((measurable_const.mul (hmT.sub measurable_const)).sub hmw).add measurable_const)).add
        (measurable_const.mul hmfav)⟩
  have haug_pt : ∀ x ≥ 0,
      Tendsto (fun t => (y.state t).augUu ν ρ χ F x) (𝓝[>] 0) (𝓝 ((y.state 0).augUu ν ρ χ F x)) ∧
      Tendsto (fun t => (y.state t).augUv ν ρ χ T x) (𝓝[>] 0) (𝓝 ((y.state 0).augUv ν ρ χ T x)) := by
    intro x hx
    have hχc : ContinuousOn (fun t => χ ((y.state t).lam ρ * x)) (Icc 0 s_hi) :=
      hχ.1.continuous.comp_continuousOn (hlam_cont.mul (continuousOn_const (c := x)))
    have hFc : ContinuousOn (fun t => F (y.τ t) ((y.state t).lam ρ * x)) (Icc 0 s_hi) :=
      hF_jcont.comp (continuousOn_id.prodMk (continuousOn_const (c := x))) fun t ht => ⟨ht, hx⟩
    have hTc : ContinuousOn (fun t => T (y.τ t) ((y.state t).lam ρ * x)) (Icc 0 s_hi) :=
      hT_jcont.comp (continuousOn_id.prodMk (continuousOn_const (c := x))) fun t ht => ⟨ht, hx⟩
    have hpf := (hM4_cont x hx).1.comp hβ_cont hβ_in_Icc
    have hpw := (hM4_cont x hx).2.1.comp hβ_cont hβ_in_Icc
    have hfaU := (hM4_cont x hx).2.2.1.comp hβ_cont hβ_in_Icc
    have hfaV := (hM4_cont x hx).2.2.2.comp hβ_cont hβ_in_Icc
    unfold ChartState.augUu ChartState.augUv ChartState.cutVu ChartState.cutVv ChartState.rawZu ChartState.rawZv
    exact ⟨to_right ((hχc.mul (((hq_cont.mul (continuousOn_const (c := ν))).mul hFc).sub hpf)).add (hb_t_cont.mul hfaU)),
      to_right ((hχc.mul (((hq_cont.mul (hTc.sub hTh_cont)).sub hpw).add hWh_cont)).add (hb_t_cont.mul hfaV))⟩
  have haug_env : ∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc 0 s_hi, ∀ x ≥ 0,
      |(y.state t).augUu ν ρ χ F x| + |(y.state t).augUv ν ρ χ T x| ≤ M * (1 + x) ^ k := by
    have hχc : ContinuousOn (fun p : ℝ × ℝ => χ ((y.state p.1).lam ρ * p.2)) (Icc 0 s_hi ×ˢ Ici 0) :=
      hχ.1.continuous.comp_continuousOn ((on_fst hlam_cont).mul continuousOn_snd)
    have hVu_jc : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).cutVu ν ρ χ F p.2) (Icc 0 s_hi ×ˢ Ici 0) :=
      hχc.mul ((((on_fst hq_cont).mul continuousOn_const).mul hF_jcont).sub hprofF_jcont)
    have hVv_jc : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).cutVv ν ρ χ T p.2) (Icc 0 s_hi ×ˢ Ici 0) :=
      hχc.mul ((((on_fst hq_cont).mul (hT_jcont.sub (on_fst hTh_cont))).sub hprofW_jcont).add (on_fst hWh_cont))
    obtain ⟨MVu, _, hMVu⟩ := hbd_cpt_supp (g := fun t x => (y.state t).cutVu ν ρ χ F x) hVu_jc fun t ht x hx => by
      unfold ChartState.cutVu; rw [hχ_van_X₀ t ht x hx, zero_mul]
    obtain ⟨MVv, _, hMVv⟩ := hbd_cpt_supp (g := fun t x => (y.state t).cutVv ν ρ χ T x) hVv_jc fun t ht x hx => by
      unfold ChartState.cutVv; rw [hχ_van_X₀ t ht x hx, zero_mul]
    refine ⟨MVu + MVv + Cs * M_prof, 4, fun t ht x hx => ?_⟩
    have h1x4 : (1 : ℝ) ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith)
    have hfa := hM_fa (y.β t) (hβ_in_Icc t ht) x hx
    have hb_b := hb_bdd t ht
    have h1 := abs_add_le ((y.state t).cutVu ν ρ χ F x) ((y.state t).b * refFaU ν (y.β t) x)
    have h2 := abs_add_le ((y.state t).cutVv ν ρ χ T x) ((y.state t).b * refFaV ν (y.β t) x)
    rw [abs_mul] at h1 h2
    have h3 : |(y.state t).b| * |refFaU ν (y.β t) x| + |(y.state t).b| * |refFaV ν (y.β t) x| ≤
        Cs * M_prof * (1 + x) ^ 4 := by
      have := mul_le_mul hb_b hfa (by positivity) (by linarith)
      linarith only [this]
    have h4 : MVu + MVv ≤ (MVu + MVv) * (1 + x) ^ 4 := by
      have hnn : 0 ≤ MVu + MVv := by
        have h1' := hMVu t ht x hx
        have h2' := hMVv t ht x hx
        linarith [abs_nonneg ((y.state t).cutVu ν ρ χ F x),
          abs_nonneg ((y.state t).cutVv ν ρ χ T x)]
      exact le_mul_of_one_le_right hnn h1x4
    have h1' := hMVu t ht x hx
    have h2' := hMVv t ht x hx
    have hβeq : (y.state t).β = y.β t := rfl
    unfold ChartState.augUu ChartState.augUv
    rw [hβeq]
    linarith only [h1, h2, h1', h2', h3, h4]
  obtain ⟨Ma, ka, hMa⟩ := haug_env
  let cFn : ModeIdx → ℝ → ℝ := fun i b => if h : βmin ≤ b then (Φ.PF.five b h).pinCoeff i else 0
  have hterm_i : ∀ i : ModeIdx,
      Tendsto (fun t => refDot (cFn i) (y.β t) *
        (if htβ : βmin ≤ y.β t then (Φ.PF.five (y.β t) htβ).psiFn i
          ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) else 0) +
        cFn i (y.β t) * psiDotFn Φ.PF (y.β t) i
          ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T))
      (𝓝[>] 0)
      (𝓝 (refDot (cFn i) (y.β 0) * (Φ.PF.five (y.β 0) hβ).psiFn i
          ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T) +
        (Φ.PF.five (y.β 0) hβ).pinCoeff i * psiDotFn Φ.PF (y.β 0) i
          ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T))) := by
    intro i
    have hcl_i := hcl3 0 s_hi y.β hs_hi_pos hβ_cont hβ_gt4
      (fun t => (y.state t).augUu ν ρ χ F) (fun t => (y.state t).augUv ν ρ χ T)
      haug_meas haug_pt ⟨s_hi, Ma, ka, hs_hi_pos, by linarith, by simpa using hMa⟩ hβ i
    have hc_c : ContinuousOn (fun t => cFn i (y.β t)) (Icc 0 s_hi) :=
      (hpc i).continuousOn.comp hβ_cont hβ_gt5
    have hdc_c : ContinuousOn (fun t => refDot (cFn i) (y.β t)) (Icc 0 s_hi) := by
      unfold refDot
      have h1 : ContinuousOn (deriv (cFn i)) (Ioi β₅) := by
        have h2 := ((contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mp (hpc i)).2
        refine h2.congr fun b hb => (derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hb)).symm
      exact hβ_cont.mul (h1.comp hβ_cont hβ_gt5)
    have hc0 := to_right hc_c
    have hval0 : cFn i (y.β 0) = (Φ.PF.five (y.β 0) hβ).pinCoeff i := dite_eq_left hβ
    rw [hval0] at hc0
    exact ((to_right hdc_c).mul hcl_i.1).add (hc0.mul hcl_i.2)
  have haug_lt_all : ∀ t ∈ Icc 0 s_hi, ∀ htβ : βmin ≤ y.β t,
      ∃ b : ℝ, 0 < b ∧ b < refA ν (y.β t) ∧
        MemLp (fun x => ((y.state t).augUu ν ρ χ F x : ℂ)) 2 (ouMeasure b) ∧
        MemLp (fun x => ((y.state t).augUv ν ρ χ T x : ℂ)) 2 (ouMeasure b) := by
    intro t ht htβ
    have hat : 0 < refA ν (y.β t) := (Φ.PF.coupled (y.β t) htβ).ha
    refine ⟨refA ν (y.β t) / 2, by linarith, by linarith,
      memLp_of_poly_meas (by linarith) ka (haug_meas t ht).1
        fun x hx => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hMa t ht x hx),
      memLp_of_poly_meas (by linarith) ka (haug_meas t ht).2
        fun x hx => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hMa t ht x hx)⟩
  have hsum := (hterm_i .weak).add (hterm_i .amp)
  have heq0 := hsigDot (y.β 0) hβ (hβ_gt6 0 ⟨le_rfl, hs_hi_pos.le⟩)
    ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T)
    (haug_lt_all 0 ⟨le_rfl, hs_hi_pos.le⟩ hβ)
  rw [show refDot (cFn .weak) (y.β 0) * (Φ.PF.five (y.β 0) hβ).psiFn .weak
      ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T) +
    (Φ.PF.five (y.β 0) hβ).pinCoeff .weak * psiDotFn Φ.PF (y.β 0) .weak
      ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T) +
    (refDot (cFn .amp) (y.β 0) * (Φ.PF.five (y.β 0) hβ).psiFn .amp
      ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T) +
    (Φ.PF.five (y.β 0) hβ).pinCoeff .amp * psiDotFn Φ.PF (y.β 0) .amp
      ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T)) =
    sigmaDotFn Φ.PF (y.β 0) ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T) by
      rw [heq0]; ring] at hsum
  refine hsum.congr' ?_
  filter_upwards [hIoo_mem] with t ht
  have htβ := hβ_min_all t (Ioo_subset_Icc_self ht)
  have heqt := hsigDot (y.β t) htβ (hβ_gt6 t (Ioo_subset_Icc_self ht))
    ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T)
    (haug_lt_all t (Ioo_subset_Icc_self ht) htβ)
  simp only [dite_eq_left htβ, cFn]
  rw [heqt]; ring

private lemma tendsto_chartPhaseRhsH0_comb {f1 f2w f2a f2ab f3a f3b f4 fb fe fε f5 f6 f7 : ℝ → ℝ}
    {l1 l2w l2a l2ab l3a l3b l4 lb le lε l5 l6 l7 : ℝ}
    (h1 : Tendsto f1 (𝓝[>] 0) (𝓝 l1)) (h2w : Tendsto f2w (𝓝[>] 0) (𝓝 l2w))
    (h2a : Tendsto f2a (𝓝[>] 0) (𝓝 l2a)) (h2ab : Tendsto f2ab (𝓝[>] 0) (𝓝 l2ab))
    (h3a : Tendsto f3a (𝓝[>] 0) (𝓝 l3a)) (h3b : Tendsto f3b (𝓝[>] 0) (𝓝 l3b))
    (h4 : Tendsto f4 (𝓝[>] 0) (𝓝 l4)) (hb : Tendsto fb (𝓝[>] 0) (𝓝 lb))
    (he : Tendsto fe (𝓝[>] 0) (𝓝 le)) (hε : Tendsto fε (𝓝[>] 0) (𝓝 lε))
    (h5 : Tendsto f5 (𝓝[>] 0) (𝓝 l5)) (h6 : Tendsto f6 (𝓝[>] 0) (𝓝 l6))
    (h7 : Tendsto f7 (𝓝[>] 0) (𝓝 l7))
    {g : ℝ → ℝ} {L : ℝ}
    (hL : l1 + l2w + l2a + l2ab * (l3a - l3b) + l4 + lb * le * l5 - lb * lε * l6 + le * l7 = L)
    (hg : ∀ᶠ t in 𝓝[>] 0,
      f1 t + f2w t + f2a t + f2ab t * (f3a t - f3b t) + f4 t + fb t * fe t * f5 t -
        fb t * fε t * f6 t + fe t * f7 t = g t) :
    Tendsto g (𝓝[>] 0) (𝓝 L) := by
  rw [← hL]
  exact (((((((h1.add h2w).add h2a).add (h2ab.mul (h3a.sub h3b))).add h4).add
    ((hb.mul he).mul h5)).sub ((hb.mul hε).mul h6)).add (he.mul h7)).congr' hg

set_option maxHeartbeats 1200000 in
/-- Core `SmoothPack` proof of G1 Part (2c) (`Need.ChartInputs` (2c)). -/
theorem chart_part2c_pde_pack {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin)
    {ρ : ℕ} (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) :
    ∃ βM : ℝ, max βmin 1 ≤ βM ∧
      ∀ {R : ℝ} {χ : ℝ → ℝ} {βch K₀ : ℝ}
        {F₀ T₀ : (Fin 4 → ℝ) → ℝ → ℝ} {τmax : (Fin 4 → ℝ) → EReal}
        {F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ},
        IsPhysCutoff R χ → βM < βch → 0 < K₀ →
        IsParamPhysicalFlow ν ρ F₀ T₀ τmax F T →
        (∀ β > βch, ∀ K ∈ Ioo (K₀ / 4) (2 * K₀), 2 * calWdot β ≤ pExp ρ * chartB ρ β K) →
        let _Ω₀ : Set (ParamTheta × ChartP) :=
          {q | βch < q.2.1.1 ∧ K₀ / 4 < q.2.1.2.1 ∧ q.2.1.2.1 < 2 * K₀ ∧
               (-1 / 4 : ℝ) < q.2.2 ∧ q.2.2 < (1 / 4 : ℝ) ∧ ((|q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1.1}
        let sigmaRaw : ParamTheta → ChartP → ℝ := fun θ p =>
          if hβ : βmin ≤ p.1.1 then
            (Φ.PF.five p.1.1 hβ).sigmaFn
              ((chartStOf p).augUu ν ρ χ (F θ.1)) ((chartStOf p).augUv ν ρ χ (T θ.1))
          else 0
        let sigmaExt := chartReflOf sigmaRaw
        ∀ (θ : ParamTheta) (y : ChartTraj) (smax : EReal),
          y.IsChartTrajOn' Φ.PF ρ χ βch K₀ (τmax θ.1) (F θ.1) (T θ.1) 0
            {s | 0 ≤ s ∧ (s : EReal) < smax} →
          ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax → ∀ hβ : βmin ≤ y.β s,
            let ys := y.state s
            let p : ChartP := ((y.β s, y.K s, y.k s, y.τ s), y.h s)
            let Gext : ChartP → ℝ := fun q => (chartStOf q).b - q.1.2.2.1 - sigmaExt θ q
            let Φval : ChartE := (ys.phiBeta ν ρ, ys.phiK ν,
              ys.phik Φ.PF ρ χ (F θ.1) (T θ.1) hβ, ys.phiTau ρ);
            -(fderiv ℝ Gext p (Φval, (0 : ℝ))) =
              chartPhaseRhsH0 Φ.PF ρ χ (F θ.1) (T θ.1) y (Ici 0) s hβ := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := hνI Φ
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  obtain ⟨β₁, hβ₁, hC1_all⟩ := chart_fields_C1_pack Φ
  obtain ⟨β₂, hβ₂, hdh_all⟩ := chart_sigma_dPhase_pack Φ
  obtain ⟨β₃, hβ₃, hphase_ok⟩ := chart_phase_eq_of_ChartOK_pack Φ hρ
  obtain ⟨β₄, hβ₄s, hcl1, _, hcl3⟩ := curve_lemma Φ
  obtain ⟨β₅, hβ₅s, hpc⟩ := pinCoeff_contDiffOn Φ
  obtain ⟨β₆, hβ₆s, hsigDot⟩ := sigmaDotFn_eq_of_memLp_lt_pack Φ
  obtain ⟨β₇, hA_c1, hM_c1, hP_c1, -⟩ := scalars_C1 hνI
  obtain ⟨_, β₈, _, _, _, _, hM4_env⟩ := centralgraphv4_rows_final_pack Φ hν1 hν2
  obtain ⟨β₉, hSdot_m⟩ := measurable_refSdot hνI
  obtain ⟨β₁₀, hF_jc1, hF'_jc1, hW_jc1, hW'_jc1⟩ := profile_joint hνI
  obtain ⟨_, β₁₁, _, hsc_c1⟩ := scaling_column_C1 hνI
  obtain ⟨β₁₂, haug_m⟩ := aug_memLp
  obtain ⟨β₁₃, _, hode⟩ := Dyn.V.prof_physODE_and_smooth
  let βM : ℝ := max (max (max (max βmin 1) (max β₁ β₂)) (max (max β₃ β₄) (max β₅ β₆)))
    (max (max (max β₇ β₈) (max β₉ β₁₀)) (max (max β₁₁ β₁₂) (max β₁₃ (Φ.modes.βs + 1))))
  refine ⟨βM, ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _), ?_⟩
  intro R χ βch K₀ F₀ T₀ τmax F T hχ hβch hK₀ hflow h2W Ω₀ sigmaRaw sigmaExt θ y smax htraj s hs0 hsm hβ
  have hML : max (max (max βmin 1) (max β₁ β₂)) (max (max β₃ β₄) (max β₅ β₆)) ≤ βM := le_max_left _ _
  have hMR : max (max (max β₇ β₈) (max β₉ β₁₀)) (max (max β₁₁ β₁₂) (max β₁₃ (Φ.modes.βs + 1))) ≤ βM :=
    le_max_right _ _
  have hβch_1 : 1 < βch := lt_of_le_of_lt
    (((le_max_right βmin 1).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hML) hβch
  have hβch_β1 : β₁ < βch := lt_of_le_of_lt
    (((le_max_left β₁ β₂).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hML) hβch
  have hβch_β2 : β₂ < βch := lt_of_le_of_lt
    (((le_max_right β₁ β₂).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hML) hβch
  have hβch_β3 : β₃ < βch := lt_of_le_of_lt
    (((le_max_left β₃ β₄).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hML) hβch
  have hβch_β4 : β₄ < βch := lt_of_le_of_lt
    (((le_max_right β₃ β₄).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hML) hβch
  have hβch_β5 : β₅ < βch := lt_of_le_of_lt
    (((le_max_left β₅ β₆).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hML) hβch
  have hβch_β6 : β₆ < βch := lt_of_le_of_lt
    (((le_max_right β₅ β₆).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hML) hβch
  have hβch_β7 : β₇ < βch := lt_of_le_of_lt
    (((le_max_left β₇ β₈).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hMR) hβch
  have hβch_β8 : β₈ < βch := lt_of_le_of_lt
    (((le_max_right β₇ β₈).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hMR) hβch
  have hβch_β9 : β₉ < βch := lt_of_le_of_lt
    (((le_max_left β₉ β₁₀).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hMR) hβch
  have hβch_β10 : β₁₀ < βch := lt_of_le_of_lt
    (((le_max_right β₉ β₁₀).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hMR) hβch
  have hβch_β11 : β₁₁ < βch := lt_of_le_of_lt
    (((le_max_left β₁₁ β₁₂).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hMR) hβch
  have hβch_β12 : β₁₂ < βch := lt_of_le_of_lt
    (((le_max_right β₁₁ β₁₂).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hMR) hβch
  have hβch_β13 : β₁₃ < βch := lt_of_le_of_lt
    (((le_max_left β₁₃ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hMR) hβch
  have hβch_modes : Φ.modes.βs < βch := by
    have : Φ.modes.βs + 1 ≤ βM :=
      ((le_max_right β₁₃ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hMR
    linarith
  have hC1 := hC1_all hρ hχ hβch_β1 hK₀ hflow
  have hdh := hdh_all hρ hχ hβch_β2 hK₀ hflow
  let J : Set ℝ := {t | 0 ≤ t ∧ (t : EReal) < smax}
  -- Choose `s_hi > s` with `Icc 0 s_hi ⊆ J`
  obtain ⟨s_hi, hs_lt, hs_hi_sm⟩ : ∃ s_hi : ℝ, s < s_hi ∧ (s_hi : EReal) < smax := by
    cases hsm_eq : smax with
    | bot => rw [hsm_eq] at hsm; exact absurd hsm (not_lt_bot)
    | top => exact ⟨s + 1, lt_add_one s, EReal.coe_lt_top _⟩
    | coe r =>
      rw [hsm_eq, EReal.coe_lt_coe_iff] at hsm
      exact ⟨(s + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  have hs_hi_pos : 0 < s_hi := lt_of_le_of_lt hs0 hs_lt
  have hIcc_sub : Icc 0 s_hi ⊆ J := fun t ht =>
    ⟨ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) hs_hi_sm⟩
  have hIoo_sub : Ioo 0 s_hi ⊆ J := Ioo_subset_Icc_self.trans hIcc_sub
  -- Choose a finite `τ_hi ∈ (0, τmax θ.1)` strictly dominating `y.τ` on `Icc 0 s_hi`
  have hτ_cont : ContinuousOn y.τ (Icc 0 s_hi) := htraj.1.2.2.2.2.2.2.1.mono hIcc_sub
  obtain ⟨t_max, ht_max_mem, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hs_hi_pos.le⟩ hτ_cont
  have hτ_max_lt : ((max 0 (y.τ t_max) : ℝ) : EReal) < τmax θ.1 := by
    have h1 := (htraj.1.1 t_max (hIcc_sub ht_max_mem)).2.2.2.2.2.2
    have h2 := (hflow.1 θ.1 θ.2).1
    rcases le_total 0 (y.τ t_max) with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  obtain ⟨τ_hi, hτ_hi_gt, hτ_hi_lt⟩ : ∃ τ_hi : ℝ, max 0 (y.τ t_max) < τ_hi ∧ (τ_hi : EReal) < τmax θ.1 := by
    cases hτ_eq : τmax θ.1 with
    | bot => rw [hτ_eq] at hτ_max_lt; exact absurd hτ_max_lt not_lt_bot
    | top => exact ⟨max 0 (y.τ t_max) + 1, lt_add_one _, EReal.coe_lt_top _⟩
    | coe r =>
      rw [hτ_eq, EReal.coe_lt_coe_iff] at hτ_max_lt
      exact ⟨(max 0 (y.τ t_max) + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  have hτ_hi_pos : 0 < τ_hi := lt_of_le_of_lt (le_max_left _ _) hτ_hi_gt
  have hfull := hflow.1 θ.1 θ.2
  have hsol : IsClassicalSolution ν (expPow ρ) (F₀ θ.1) (T₀ θ.1) τ_hi (F θ.1) (T θ.1) :=
    hfull.2.1 τ_hi hτ_hi_pos hτ_hi_lt
  -- Build `ChartOK` on `[0, s_hi]`
  have hChartOK : ChartOK ν ρ β₃ R χ (F₀ θ.1) (T₀ θ.1) τ_hi (F θ.1) (T θ.1) y 0 s_hi := by
    refine ⟨hχ, ?_, ?_, ?_⟩
    · refine ⟨hsol,
        fun τ hτ X => (hfull.2.2.2.2.2.2.2.2.1 τ hτ.1 (lt_trans (EReal.coe_lt_coe_iff.mpr hτ.2) hτ_hi_lt) X).1,
        fun τ hτ X => (hfull.2.2.2.2.2.2.2.2.1 τ hτ.1 (lt_trans (EReal.coe_lt_coe_iff.mpr hτ.2) hτ_hi_lt) X).2.1,
        fun τ hτ X => (hfull.2.2.2.2.2.2.2.2.1 τ hτ.1 (lt_trans (EReal.coe_lt_coe_iff.mpr hτ.2) hτ_hi_lt) X).2.2.2.2,
        fun t ht => ⟨(htraj.1.1 t (hIcc_sub ht)).2.2.2.2.2.1,
          lt_of_le_of_lt ((ht_max ht).trans (le_max_right _ _)) hτ_hi_gt⟩,
        htraj.1.2.2.1.mono hIcc_sub,
        htraj.1.2.2.2.1.mono hIcc_sub,
        htraj.1.2.2.2.2.1.mono hIcc_sub,
        hτ_cont,
        fun t ht => ((htraj.1.2.2.2.2.2.2.2.1 t (hIoo_sub ht)).mono hIoo_sub).hasDerivAt (isOpen_Ioo.mem_nhds ht),
        fun t ht => ((htraj.1.2.2.2.2.2.2.2.2.1 t (hIoo_sub ht)).mono hIoo_sub).hasDerivAt (isOpen_Ioo.mem_nhds ht),
        fun t ht => ((htraj.1.2.2.2.2.2.2.2.2.2.2.2.1 t (hIoo_sub ht)).mono hIoo_sub).hasDerivAt (isOpen_Ioo.mem_nhds ht),
        fun t ht => ((htraj.2.mono hIoo_sub).differentiableOn one_ne_zero t ht).differentiableAt
          (isOpen_Ioo.mem_nhds ht)⟩
    · have hc := (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mp (htraj.2.mono hIoo_sub)
      refine hc.2.congr fun t ht => (derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)).symm
    · intro t ht
      have hdom := htraj.1.1 t (hIcc_sub ht)
      exact ⟨hβch_β3.trans hdom.1, lt_trans (by positivity) hdom.2.1,
        h2W (y.β t) hdom.1 (y.K t) ⟨hdom.2.1, hdom.2.2.1⟩⟩
  -- Trajectory curve `γ(t) = ((β, K, k, τ), h)` lies in `Ω₀` on `Icc 0 s_hi`
  let γ : ℝ → ChartP := fun t => ((y.β t, y.K t, y.k t, y.τ t), y.h t)
  have hγ_mem : ∀ t ∈ Icc 0 s_hi, (θ, γ t) ∈ Ω₀ := by
    intro t ht
    have hdom := htraj.1.1 t (hIcc_sub ht)
    refine ⟨hdom.1, hdom.2.1, hdom.2.2.1, hdom.2.2.2.1, hdom.2.2.2.2.1, ?_⟩
    dsimp only [γ]
    rw [abs_of_nonneg (show 0 ≤ y.τ t from hdom.2.2.2.2.2.1)]
    exact hdom.2.2.2.2.2.2
  have hγ_cont : ContinuousOn γ (Icc 0 s_hi) :=
    ((htraj.1.2.2.1.mono hIcc_sub).prodMk
      ((htraj.1.2.2.2.1.mono hIcc_sub).prodMk
        ((htraj.1.2.2.2.2.2.1.mono hIcc_sub).prodMk hτ_cont))).prodMk
      (htraj.1.2.2.2.2.1.mono hIcc_sub)
  let Gext : ChartP → ℝ := fun q => (chartStOf q).b - q.1.2.2.1 - sigmaExt θ q
  -- `Gext` is `C¹` on the open slice `{p | (θ, p) ∈ Ω₀}`
  have hslice_open : IsOpen {p : ChartP | (θ, p) ∈ Ω₀} := by
    have h1 : {p : ChartP | (θ, p) ∈ Ω₀} =
        {p : ChartP | βch < p.1.1} ∩ ({p : ChartP | K₀ / 4 < p.1.2.1} ∩
          ({p : ChartP | p.1.2.1 < 2 * K₀} ∩ ({p : ChartP | -1 / 4 < p.2} ∩
            ({p : ChartP | p.2 < 1 / 4} ∩ {p : ChartP | ((|p.1.2.2.2| : ℝ) : EReal) < τmax θ.1})))) := by
      ext p; simp [Ω₀]
    rw [h1]
    have hcβ : Continuous (fun p : ChartP => p.1.1) := continuous_fst.comp continuous_fst
    have hcK : Continuous (fun p : ChartP => p.1.2.1) := continuous_fst.comp (continuous_snd.comp continuous_fst)
    have hcτ : Continuous (fun p : ChartP => |p.1.2.2.2|) :=
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).abs
    have hτ_open : IsOpen {p : ChartP | ((|p.1.2.2.2| : ℝ) : EReal) < τmax θ.1} := by
      cases hτ_eq : τmax θ.1 with
      | bot => simp
      | top => simp [EReal.coe_lt_top]
      | coe r =>
        simpa [EReal.coe_lt_coe_iff] using isOpen_lt hcτ continuous_const
    exact (isOpen_lt continuous_const hcβ).inter
      ((isOpen_lt continuous_const hcK).inter
        ((isOpen_lt hcK continuous_const).inter
          ((isOpen_lt continuous_const continuous_snd).inter
            ((isOpen_lt continuous_snd continuous_const).inter hτ_open))))
  have hbk_C1 : ContDiff ℝ 1 (fun p : ChartP => (chartStOf p).b - p.1.2.2.1) := by
    unfold ChartState.b chartStOf
    exact (((((contDiff_const.mul contDiff_snd).exp).sub contDiff_const).div_const 2).sub
      (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))
  have hG_C1 : ContDiffOn ℝ 1 Gext {p | (θ, p) ∈ Ω₀} :=
    hbk_C1.contDiffOn.sub (hC1.2.2.1 θ)
  -- Step A: Exact identity at EVERY interior time `t ∈ Ioo 0 s_hi`
  have hinterior : ∀ t ∈ Ioo 0 s_hi, ∀ htβ : βmin ≤ y.β t,
      let yt := y.state t
      let Φt : ChartE := (yt.phiBeta ν ρ, yt.phiK ν,
        yt.phik Φ.PF ρ χ (F θ.1) (T θ.1) htβ, yt.phiTau ρ);
      -(fderiv ℝ Gext (γ t) (Φt, (0 : ℝ))) =
        chartPhaseRhsH0 Φ.PF ρ χ (F θ.1) (T θ.1) y (Ici 0) t htβ := by
    intro t ht htβ yt Φt
    have ht_dom := htraj.1.1 t (hIoo_sub ht)
    have hγt_mem : (θ, γ t) ∈ Ω₀ := hγ_mem t (Ioo_subset_Icc_self ht)
    -- Chain rule along `γ` at `t`
    have hd_γ : HasDerivAt γ (Φt, deriv y.h t) t := by
      have hdβ := hChartOK.ctx.dβ t ht
      have hdK := hChartOK.ctx.dK t ht
      have hdk : HasDerivAt y.k (yt.phik Φ.PF ρ χ (F θ.1) (T θ.1) htβ) t :=
        ((htraj.1.2.2.2.2.2.2.2.2.2.2.1 t (hIoo_sub ht) htβ).mono hIoo_sub).hasDerivAt
          (isOpen_Ioo.mem_nhds ht)
      have hdτ := hChartOK.ctx.dτ t ht
      have hdh_t : HasDerivAt y.h (deriv y.h t) t := (hChartOK.ctx.dh t ht).hasDerivAt
      exact (hdβ.prodMk (hdK.prodMk (hdk.prodMk hdτ))).prodMk hdh_t
    have hd_Gext : HasFDerivAt Gext (fderiv ℝ Gext (γ t)) (γ t) :=
      (((hG_C1 (γ t) hγt_mem).contDiffAt (hslice_open.mem_nhds hγt_mem)).differentiableAt one_ne_zero).hasFDerivAt
    have hd_comp : HasDerivAt (fun r => Gext (γ r)) (fderiv ℝ Gext (γ t) (Φt, deriv y.h t)) t :=
      hd_Gext.comp_hasDerivAt t hd_γ
    have hev_zero : (fun r => Gext (γ r)) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      have hrβ := htraj.1.2.1 r (hIoo_sub hr)
      have hrτ : 0 ≤ y.τ r := (htraj.1.1 r (hIoo_sub hr)).2.2.2.2.2.1
      have hgr := htraj.1.2.2.2.2.2.2.2.2.2.2.2.2.1 r (hIoo_sub hr) hrβ
      dsimp only [Gext, γ]
      unfold sigmaExt chartReflOf sigmaRaw
      dsimp only
      rw [ite_eq_left hrτ, dite_eq_left hrβ]
      exact hgr
    have hzero_eq : fderiv ℝ Gext (γ t) (Φt, deriv y.h t) = 0 :=
      (hd_comp.congr_of_eventuallyEq hev_zero.symm).unique (hasDerivAt_const t 0)
    -- Split `(Φt, deriv y.h t) = (Φt, 0) + (deriv y.h t) • (0, 1)`
    have hsplit : (Φt, deriv y.h t) = (Φt, (0 : ℝ)) + deriv y.h t • ((0 : ChartE), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul] at hzero_eq
    -- Identify `fderiv ℝ Gext (γ t) (0, 1) = dPhase Gext (γ t) = yt.dPhaseG`
    have hdPhase_eq : fderiv ℝ Gext (γ t) ((0 : ChartE), (1 : ℝ)) =
        yt.dPhaseG Φ.PF ρ χ (F θ.1) (T θ.1) htβ := by
      have h1 : DifferentiableAt ℝ (fun q : ChartP => (chartStOf q).b - q.1.2.2.1) (γ t) :=
        (hbk_C1.differentiable one_ne_zero) (γ t)
      have h2 : DifferentiableAt ℝ (sigmaExt θ) (γ t) :=
        (((hC1.2.2.1 θ (γ t) hγt_mem).contDiffAt (hslice_open.mem_nhds hγt_mem)).differentiableAt one_ne_zero)
      have hsub : fderiv ℝ Gext (γ t) ((0 : ChartE), (1 : ℝ)) =
          dPhase (fun q : ChartP => (chartStOf q).b - q.1.2.2.1) (γ t) - dPhase (sigmaExt θ) (γ t) := by
        unfold dPhase Gext
        rw [fderiv_fun_sub h1 h2, sub_apply]
      have hdbk : dPhase (fun q : ChartP => (chartStOf q).b - q.1.2.2.1) (γ t) = yt.A := by
        have hda : HasDerivAt (fun h : ℝ => (Real.exp (2 * h) - 1) / 2 - y.k t) (Real.exp (2 * y.h t)) (y.h t) := by
          have he : HasDerivAt (fun h : ℝ => Real.exp (2 * h)) (Real.exp (2 * y.h t) * (2 * 1)) (y.h t) :=
            ((hasDerivAt_id (y.h t)).const_mul 2).exp
          exact (((he.sub_const 1).div_const 2).sub_const (y.k t)).congr_deriv (by ring)
        have hdb : HasDerivAt (fun h : ℝ => (chartStOf ((γ t).1, h)).b - (γ t).1.2.2.1)
            (dPhase (fun q : ChartP => (chartStOf q).b - q.1.2.2.1) (γ t)) (y.h t) :=
          h1.hasFDerivAt.comp_hasDerivAt (y.h t) ((hasDerivAt_const (y.h t) (γ t).1).prodMk (hasDerivAt_id (y.h t)))
        exact hdb.unique hda
      obtain ⟨hsd1, hsd2⟩ := hdh (θ, γ t) hγt_mem ht_dom.2.2.2.2.2.1 htβ
      rw [hsub, hdbk, hsd1, hsd2]
      unfold ChartState.dPhaseG yt
      dsimp only [chartStOf, γ, ChartTraj.state]
      ring
    -- Compare with `chart_phase_eq_of_ChartOK`!
    have hpde := hphase_ok (Ici 0) hChartOK
      (fun r hr hrβ => htraj.1.2.2.2.2.2.2.2.2.2.2.2.2.1 r (hIoo_sub hr) hrβ)
      (fun r hr hrβ => ((htraj.1.2.2.2.2.2.2.2.2.2.2.1 r (hIoo_sub hr) hrβ).mono hIoo_sub).hasDerivAt
        (isOpen_Ioo.mem_nhds hr))
      t ht htβ
    rw [hdPhase_eq] at hzero_eq
    linarith [hzero_eq, hpde]
  -- If `0 < s`, we are ALREADY DONE!
  rcases lt_or_eq_of_le hs0 with hs_pos | rfl
  · exact hinterior s ⟨hs_pos, hs_lt⟩ hβ
  -- Step B: Endpoint `s = 0` by `tendsto_nhds_unique` along `𝓝[>] 0`!
  have hIoo_mem : Ioo (0 : ℝ) s_hi ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hs_hi_pos
  have hβ_cont : ContinuousOn y.β (Icc 0 s_hi) := htraj.1.2.2.1.mono hIcc_sub
  have hK_cont : ContinuousOn y.K (Icc 0 s_hi) := htraj.1.2.2.2.1.mono hIcc_sub
  have hh_cont : ContinuousOn y.h (Icc 0 s_hi) := htraj.1.2.2.2.2.1.mono hIcc_sub
  have hk_cont : ContinuousOn y.k (Icc 0 s_hi) := htraj.1.2.2.2.2.2.1.mono hIcc_sub
  -- Continuity of scalar chart quantities on `Icc 0 s_hi`
  have hβ_gt_all : ∀ t ∈ Icc 0 s_hi, βch < y.β t := fun t ht => (htraj.1.1 t (hIcc_sub ht)).1
  have hK_oo_all : ∀ t ∈ Icc 0 s_hi, K₀ / 4 < y.K t ∧ y.K t < 2 * K₀ :=
    fun t ht => ⟨(htraj.1.1 t (hIcc_sub ht)).2.1, (htraj.1.1 t (hIcc_sub ht)).2.2.1⟩
  have ha_cont : ContinuousOn (fun t => refA ν (y.β t)) (Icc 0 s_hi) :=
    hA_c1.continuousOn.comp hβ_cont fun t ht => hβch_β7.trans (hβ_gt_all t ht)
  have hμ_cont : ContinuousOn (fun t => refMu ν (y.β t)) (Icc 0 s_hi) :=
    hM_c1.continuousOn.comp hβ_cont fun t ht => hβch_β7.trans (hβ_gt_all t ht)
  have hP_cont : ContinuousOn (fun t => refP ν (y.β t)) (Icc 0 s_hi) :=
    hP_c1.continuousOn.comp hβ_cont fun t ht => hβch_β7.trans (hβ_gt_all t ht)
  have hA_t_cont : ContinuousOn (fun t => (y.state t).A) (Icc 0 s_hi) :=
    Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := (2 : ℝ))).mul hh_cont)
  have hb_t_cont : ContinuousOn (fun t => (y.state t).b) (Icc 0 s_hi) :=
    (hA_t_cont.sub (continuousOn_const (c := (1 : ℝ)))).div_const 2
  have hB_t_cont : ContinuousOn (fun t => (y.state t).B ρ) (Icc 0 s_hi) := by
    have hdiv : ContinuousOn (fun t => y.β t / ((ρ : ℝ) * y.K t)) (Icc 0 s_hi) :=
      hβ_cont.div ((continuousOn_const (c := (ρ : ℝ))).mul hK_cont) fun t ht =>
        (mul_pos hρ0 (lt_trans (by positivity) (hK_oo_all t ht).1)).ne'
    exact hdiv.rpow_const fun t ht => Or.inl (div_pos (lt_trans (by linarith) (hβ_gt_all t ht))
      (mul_pos hρ0 (lt_trans (by positivity) (hK_oo_all t ht).1))).ne'
  have hlogβ_cont : ContinuousOn (fun t => Real.log (y.β t)) (Icc 0 s_hi) :=
    hβ_cont.log fun t ht => (lt_trans (by linarith) (hβ_gt_all t ht)).ne'
  have hW_cont : ContinuousOn (fun t => calW (y.β t)) (Icc 0 s_hi) :=
    ((continuousOn_const (c := (2 : ℝ))).mul hlogβ_cont).add
      ((continuousOn_const (c := (2 : ℝ))).mul (hlogβ_cont.log fun t ht =>
        (Real.log_pos (hβch_1.trans (hβ_gt_all t ht))).ne'))
  have hWdot_cont : ContinuousOn (fun t => calWdot (y.β t)) (Icc 0 s_hi) :=
    (continuousOn_const (c := (2 : ℝ))).add
      ((continuousOn_const (c := (2 : ℝ))).div hlogβ_cont fun t ht =>
        (Real.log_pos (hβch_1.trans (hβ_gt_all t ht))).ne')
  have he_cont : ContinuousOn (fun t => (y.state t).speedE ν ρ) (Icc 0 s_hi) := by
    have hnum : ContinuousOn (fun t => (y.state t).A * (2 * refA ν (y.β t) -
        pExp ρ * (y.state t).B ρ * refMu ν (y.β t))) (Icc 0 s_hi) :=
      hA_t_cont.mul (((continuousOn_const (c := (2 : ℝ))).mul ha_cont).sub
        (((continuousOn_const (c := pExp ρ)).mul hB_t_cont).mul hμ_cont))
    have hden : ContinuousOn (fun t => pExp ρ * (y.state t).B ρ - calWdot (y.β t)) (Icc 0 s_hi) :=
      ((continuousOn_const (c := pExp ρ)).mul hB_t_cont).sub hWdot_cont
    exact hnum.div hden fun t ht => by
      have h2 := h2W (y.β t) (hβ_gt_all t ht) (y.K t) (hK_oo_all t ht)
      have hWpos : 0 < calWdot (y.β t) := by
        unfold calWdot
        have hlogpos : 0 < Real.log (y.β t) := Real.log_pos (hβch_1.trans (hβ_gt_all t ht))
        positivity
      change pExp ρ * chartB ρ (y.β t) (y.K t) - calWdot (y.β t) ≠ 0
      exact (sub_pos.mpr (by linarith [h2, hWpos])).ne'
  have hε_cont : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc 0 s_hi) :=
    he_cont.add (hA_t_cont.mul hμ_cont)
  have hlam_cont : ContinuousOn (fun t => (y.state t).lam ρ) (Icc 0 s_hi) :=
    Real.continuous_exp.comp_continuousOn (((hW_cont.sub hB_t_cont).div_const 2).add hh_cont)
  have hq_cont : ContinuousOn (fun t => (y.state t).q) (Icc 0 s_hi) :=
    hβ_cont.div hK_cont fun t ht => (lt_trans (by positivity) (hK_oo_all t ht).1).ne'
  have hTh_cont : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc 0 s_hi) := by
    have hdiv : ContinuousOn (fun t => y.β t / ((ρ : ℝ) * y.K t)) (Icc 0 s_hi) :=
      hβ_cont.div ((continuousOn_const (c := (ρ : ℝ))).mul hK_cont) fun t ht =>
        (mul_pos hρ0 (lt_trans (by positivity) (hK_oo_all t ht).1)).ne'
    exact hdiv.rpow_const fun t ht => Or.inl (div_pos (lt_trans (by linarith) (hβ_gt_all t ht))
      (mul_pos hρ0 (lt_trans (by positivity) (hK_oo_all t ht).1))).ne'
  have hWh_cont : ContinuousOn (fun t => (y.state t).Wh) (Icc 0 s_hi) :=
    hW_cont.add ((continuousOn_const (c := (2 : ℝ))).mul hh_cont)
  have hθγ_cont : ContinuousOn (fun t => (θ, γ t)) (Icc 0 s_hi) :=
    continuousOn_const.prodMk hγ_cont
  have hphik_cont : ContinuousOn (fun t =>
      if htβ : βmin ≤ y.β t then (y.state t).phik Φ.PF ρ χ (F θ.1) (T θ.1) htβ else 0) (Icc 0 s_hi) := by
    let pinExtFn : ParamTheta × ChartP → ℝ := fun q =>
      chartReflOf (fun θ' p => if hβ' : βmin ≤ p.1.1 then
        pinFnAt wPin ν p.1.1 ((chartStOf p).remRu Φ.PF ρ χ (F θ'.1) (T θ'.1) hβ')
          ((chartStOf p).remRv Φ.PF ρ χ (F θ'.1) (T θ'.1) hβ') else 0) q.1 q.2
    have hpin_c : ContinuousOn (fun t => pinExtFn (θ, γ t)) (Icc 0 s_hi) :=
      ContinuousOn.comp (g := pinExtFn) (f := fun t => (θ, γ t)) hC1.2.2.2.1 hθγ_cont fun t ht => hγ_mem t ht
    refine (hP_cont.mul (hpin_c.sub hk_cont)).congr fun t ht => ?_
    have htβ := htraj.1.2.1 t (hIcc_sub ht)
    have htτ : 0 ≤ y.τ t := (htraj.1.1 t (hIcc_sub ht)).2.2.2.2.2.1
    rw [dite_eq_left htβ]
    change (y.state t).P ν * (pinFnAt wPin ν (y.β t) _ _ - y.k t) =
      refP ν (y.β t) * (pinExtFn (θ, γ t) - y.k t)
    dsimp only [pinExtFn, chartReflOf, γ, chartStOf, ChartState.P, ChartTraj.state]
    rw [ite_eq_left htτ, dite_eq_left htβ]
  -- Right-limit of LHS `-(fderiv ℝ Gext (γ t) (Φt, 0))`
  have hLHS_tend : Tendsto (fun t =>
      let htβ_val : ℝ := if htβ : βmin ≤ y.β t then (y.state t).phik Φ.PF ρ χ (F θ.1) (T θ.1) htβ else 0;
      -(fderiv ℝ Gext (γ t)
        (((y.state t).phiBeta ν ρ, (y.state t).phiK ν, htβ_val, (y.state t).phiTau ρ), (0 : ℝ))))
      (𝓝[>] 0)
      (𝓝 (-(fderiv ℝ Gext (γ 0)
        (((y.state 0).phiBeta ν ρ, (y.state 0).phiK ν,
          (y.state 0).phik Φ.PF ρ χ (F θ.1) (T θ.1) hβ, (y.state 0).phiTau ρ), (0 : ℝ))))) := by
    have hdG_cont : ContinuousOn (fun t => fderiv ℝ Gext (γ t)) (Icc 0 s_hi) := by
      have heq : EqOn (fun t => fderiv ℝ Gext (γ t))
          (fun t => fderiv ℝ (fun q : ChartP => (chartStOf q).b - q.1.2.2.1) (γ t) -
            fderiv ℝ (sigmaExt θ) (γ t)) (Icc 0 s_hi) := fun t ht => by
        have h1 := (hbk_C1.differentiable one_ne_zero) (γ t)
        have h2 := ((hC1.2.2.1 θ (γ t) (hγ_mem t ht)).contDiffAt
          (hslice_open.mem_nhds (hγ_mem t ht))).differentiableAt one_ne_zero
        exact fderiv_fun_sub h1 h2
      have h1c : ContinuousOn (fun t => fderiv ℝ (fun q : ChartP => (chartStOf q).b - q.1.2.2.1) (γ t)) (Icc 0 s_hi) :=
        ContinuousOn.comp (g := fderiv ℝ (fun q : ChartP => (chartStOf q).b - q.1.2.2.1)) (f := γ)
          (hbk_C1.contDiffOn.continuousOn_fderiv_of_isOpen isOpen_univ le_rfl) hγ_cont fun _ _ => trivial
      have h2c : ContinuousOn (fun t => fderiv ℝ (sigmaExt θ) (γ t)) (Icc 0 s_hi) :=
        ContinuousOn.comp (g := fun q : ParamTheta × ChartP => fderiv ℝ (sigmaExt q.1) q.2)
          (f := fun t => (θ, γ t)) hC1.2.1 hθγ_cont fun t ht => hγ_mem t ht
      exact (h1c.sub h2c).congr heq
    have hΦ_cont : ContinuousOn (fun t =>
        (((y.state t).phiBeta ν ρ, (y.state t).phiK ν,
          (if htβ : βmin ≤ y.β t then (y.state t).phik Φ.PF ρ χ (F θ.1) (T θ.1) htβ else 0),
          (y.state t).phiTau ρ), (0 : ℝ))) (Icc 0 s_hi) := by
      have h1 : ContinuousOn (fun t => (y.state t).phiBeta ν ρ) (Icc 0 s_hi) := hβ_cont.mul he_cont
      have h2 : ContinuousOn (fun t => (y.state t).phiK ν) (Icc 0 s_hi) :=
        ((hA_t_cont.mul hμ_cont).mul hK_cont).neg
      have h4 : ContinuousOn (fun t => (y.state t).phiTau ρ) (Icc 0 s_hi) := hlam_cont.pow 2
      exact (h1.prodMk (h2.prodMk (hphik_cont.prodMk h4))).prodMk continuousOn_const
    have happ_cont : ContinuousOn (fun t => -(fderiv ℝ Gext (γ t)
        (((y.state t).phiBeta ν ρ, (y.state t).phiK ν,
          (if htβ : βmin ≤ y.β t then (y.state t).phik Φ.PF ρ χ (F θ.1) (T θ.1) htβ else 0),
          (y.state t).phiTau ρ), (0 : ℝ)))) (Icc 0 s_hi) :=
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ChartP) (F := ℝ)).continuous.comp_continuousOn
        (hdG_cont.prodMk hΦ_cont)).neg
    have hval0 : (if htβ : βmin ≤ y.β 0 then (y.state 0).phik Φ.PF ρ χ (F θ.1) (T θ.1) htβ else 0) =
        (y.state 0).phik Φ.PF ρ χ (F θ.1) (T θ.1) hβ := dite_eq_left hβ
    have hc0 : Tendsto (fun t => -(fderiv ℝ Gext (γ t)
        (((y.state t).phiBeta ν ρ, (y.state t).phiK ν,
          (if htβ : βmin ≤ y.β t then (y.state t).phik Φ.PF ρ χ (F θ.1) (T θ.1) htβ else 0),
          (y.state t).phiTau ρ), (0 : ℝ)))) (𝓝[Icc 0 s_hi] 0)
        (𝓝 (-(fderiv ℝ Gext (γ 0)
          (((y.state 0).phiBeta ν ρ, (y.state 0).phiK ν,
            (if htβ : βmin ≤ y.β 0 then (y.state 0).phik Φ.PF ρ χ (F θ.1) (T θ.1) htβ else 0),
            (y.state 0).phiTau ρ), (0 : ℝ))))) := happ_cont 0 ⟨le_rfl, hs_hi_pos.le⟩
    rw [hval0] at hc0
    exact hc0.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (Filter.mem_of_superset hIoo_mem fun t ht => ⟨ht.1.le, ht.2.le⟩)))
  -- Helper: convert `ContinuousOn f (Icc 0 s_hi)` into `Tendsto f (𝓝[>] 0) (𝓝 (f 0))`
  have to_right : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 s_hi) → Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := fun hf =>
    (hf 0 ⟨le_rfl, hs_hi_pos.le⟩).mono_left
      (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (Filter.mem_of_superset hIoo_mem fun t ht => ⟨ht.1.le, ht.2.le⟩)))
  -- Common compact range `[β_lo, β_hi]` for `y.β` on `Icc 0 s_hi`, and common cutoff support `X₀`
  obtain ⟨t_blo, ht_blo_mem, ht_blo⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hs_hi_pos.le⟩ hβ_cont
  obtain ⟨t_bhi, ht_bhi_mem, ht_bhi⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hs_hi_pos.le⟩ hβ_cont
  let β_lo := y.β t_blo
  let β_hi := y.β t_bhi
  have hβ_lo_gt : βch < β_lo := hβ_gt_all t_blo ht_blo_mem
  have hβ_lo_hi : β_lo ≤ β_hi := ht_blo ht_bhi_mem
  have hβ_in_Icc : ∀ t ∈ Icc 0 s_hi, y.β t ∈ Icc β_lo β_hi := fun t ht => ⟨ht_blo ht, ht_bhi ht⟩
  obtain ⟨hM4_cont, M_prof, hM_prof_nn, hM_prof⟩ :=
    hM4_env β_lo β_hi (hβch_β8.trans hβ_lo_gt).le hβ_lo_hi
  obtain ⟨t_lmin, ht_lmin_mem, ht_lmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hs_hi_pos.le⟩ hlam_cont
  have hlam_min_pos : 0 < (y.state t_lmin).lam ρ := Real.exp_pos _
  set X₀ : ℝ := max (2 * R) 1 / (y.state t_lmin).lam ρ
  have hX₀_pos : 0 < X₀ := div_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) hlam_min_pos
  have hχ_van_X₀ : ∀ t ∈ Icc 0 s_hi, ∀ x > X₀,
      χ ((y.state t).lam ρ * x) = 0 ∧ deriv χ ((y.state t).lam ρ * x) = 0 ∧
      deriv (deriv χ) ((y.state t).lam ρ * x) = 0 := by
    intro t ht x hx
    have hlt : 2 * R < (y.state t).lam ρ * x := by
      have h1 : 2 * R < (y.state t_lmin).lam ρ * x :=
        lt_of_le_of_lt (le_max_left _ _) ((div_lt_iff₀' hlam_min_pos).mp hx)
      have h2 : (y.state t_lmin).lam ρ ≤ (y.state t).lam ρ := ht_lmin ht
      nlinarith only [h1, h2, hX₀_pos, hx]
    have hlam_pos : 0 < (y.state t).lam ρ := Real.exp_pos _
    have hopen : {u : ℝ | 2 * R < |u|} ∈ 𝓝 ((y.state t).lam ρ * x) :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds
        (show 2 * R < |(y.state t).lam ρ * x| by
          rw [abs_of_nonneg (mul_nonneg hlam_pos.le (lt_trans hX₀_pos hx).le)]; exact hlt)
    have hev0 : χ =ᶠ[𝓝 ((y.state t).lam ρ * x)] fun _ => (0 : ℝ) := by
      filter_upwards [hopen] with u hu
      exact hχ.2.2.2.2 u (le_of_lt hu)
    have hd1 : deriv χ =ᶠ[𝓝 ((y.state t).lam ρ * x)] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_eventually_nhds.mpr hev0] with u hu
      exact (Filter.EventuallyEq.deriv_eq (show χ =ᶠ[𝓝 u] fun _ => (0 : ℝ) from hu)).trans (deriv_const _ _)
    exact ⟨hev0.self_of_nhds, hev0.deriv_eq.trans (deriv_const _ _),
      hd1.deriv_eq.trans (deriv_const _ _)⟩
  have on_fst : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 s_hi) →
      ContinuousOn (fun p : ℝ × ℝ => f p.1) (Icc 0 s_hi ×ˢ Ici 0) :=
    fun hf => hf.comp continuousOn_fst fun p hp => hp.1
  -- Joint continuity of `(F, T, ∂_X F, ∂_X T)` composed with `(y.τ t, lam t * x)` on `Icc 0 s_hi ×ˢ Ici 0`
  let domTXθ : Set (ℝ × ℝ × (Fin 4 → ℝ)) :=
    {q | q.2.2 ∈ cube 4 ∧ 0 ≤ q.1 ∧ (q.1 : EReal) < τmax q.2.2}
  have hmap_dom : MapsTo (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2, θ.1))
      (Icc 0 s_hi ×ˢ Ici 0) domTXθ := fun p hp =>
    ⟨θ.2, (htraj.1.1 p.1 (hIcc_sub hp.1)).2.2.2.2.2.1, (htraj.1.1 p.1 (hIcc_sub hp.1)).2.2.2.2.2.2⟩
  have hmap_cont : ContinuousOn (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2, θ.1))
      (Icc 0 s_hi ×ˢ Ici 0) :=
    (on_fst hτ_cont).prodMk (((on_fst hlam_cont).mul continuousOn_snd).prodMk continuousOn_const)
  have hF_jcont : ContinuousOn (fun p : ℝ × ℝ => F θ.1 (y.τ p.1) ((y.state p.1).lam ρ * p.2))
      (Icc 0 s_hi ×ˢ Ici 0) := by
    have h := hflow.2.2.1.comp hmap_cont hmap_dom; exact h
  have hT_jcont : ContinuousOn (fun p : ℝ × ℝ => T θ.1 (y.τ p.1) ((y.state p.1).lam ρ * p.2))
      (Icc 0 s_hi ×ˢ Ici 0) := by
    have h := hflow.2.2.2.1.comp hmap_cont hmap_dom; exact h
  have hdF_jcont : ContinuousOn (fun p : ℝ × ℝ => dSpace (F θ.1) (y.τ p.1) ((y.state p.1).lam ρ * p.2))
      (Icc 0 s_hi ×ˢ Ici 0) := by
    have h := hflow.2.2.2.2.1.comp hmap_cont hmap_dom; exact h
  have hdT_jcont : ContinuousOn (fun p : ℝ × ℝ => dSpace (T θ.1) (y.τ p.1) ((y.state p.1).lam ρ * p.2))
      (Icc 0 s_hi ×ˢ Ici 0) := by
    have h := hflow.2.2.2.2.2.1.comp hmap_cont hmap_dom; exact h
  have hβx_cont : ContinuousOn (fun p : ℝ × ℝ => (y.β p.1, p.2)) (Icc 0 s_hi ×ˢ Ici 0) :=
    (on_fst hβ_cont).prodMk continuousOn_snd
  have hβx_map : MapsTo (fun p : ℝ × ℝ => (y.β p.1, p.2)) (Icc 0 s_hi ×ˢ Ici 0) (Ioi β₁₀ ×ˢ Ici 0) :=
    fun p hp => ⟨hβch_β10.trans (hβ_gt_all p.1 hp.1), hp.2⟩
  have hprofF_jcont : ContinuousOn (fun p : ℝ × ℝ => profF ν (y.β p.1) p.2) (Icc 0 s_hi ×ˢ Ici 0) := by
    have h := hF_jc1.1.comp hβx_cont hβx_map; exact h
  have hprofF'_jcont : ContinuousOn (fun p : ℝ × ℝ => profF' ν (y.β p.1) p.2) (Icc 0 s_hi ×ˢ Ici 0) := by
    have h := hF'_jc1.1.comp hβx_cont hβx_map; exact h
  have hprofW_jcont : ContinuousOn (fun p : ℝ × ℝ => profW ν (y.β p.1) p.2) (Icc 0 s_hi ×ˢ Ici 0) := by
    have h := hW_jc1.1.comp hβx_cont hβx_map; exact h
  have hprofW'_jcont : ContinuousOn (fun p : ℝ × ℝ => profW' ν (y.β p.1) p.2) (Icc 0 s_hi ×ˢ Ici 0) := by
    have h := hW'_jc1.1.comp hβx_cont hβx_map; exact h
  -- Smoothness in `X` of `F θ.1 (y.τ t)` and `T θ.1 (y.τ t)` for every `t ∈ Icc 0 s_hi` (including `t = 0`!)
  have hFT_diffX : ∀ t ∈ Icc 0 s_hi,
      (∀ X : ℝ, HasDerivAt (fun Y => F θ.1 (y.τ t) Y) (dSpace (F θ.1) (y.τ t) X) X) ∧
      (∀ X : ℝ, HasDerivAt (fun Y => T θ.1 (y.τ t) Y) (dSpace (T θ.1) (y.τ t) X) X) := by
    intro t ht
    have hτ_t : 0 ≤ y.τ t ∧ (y.τ t : EReal) < τmax θ.1 :=
      ⟨(htraj.1.1 t (hIcc_sub ht)).2.2.2.2.2.1, (htraj.1.1 t (hIcc_sub ht)).2.2.2.2.2.2⟩
    have hcdF : ContDiff ℝ 1 (fun Y => F θ.1 (y.τ t) Y) := by
      have h1 : ContDiffOn ℝ 1 (fun Y : ℝ => Function.uncurry (F θ.1) (y.τ t, Y)) univ :=
        (hfull.2.2.2.1.of_le (by exact_mod_cast le_top)).comp
          (contDiffOn_const.prodMk contDiffOn_id) fun Y _ => hτ_t
      exact contDiffOn_univ.mp h1
    have hcdT : ContDiff ℝ 1 (fun Y => T θ.1 (y.τ t) Y) := by
      have h1 : ContDiffOn ℝ 1 (fun Y : ℝ => Function.uncurry (T θ.1) (y.τ t, Y)) univ :=
        (hfull.2.2.2.2.1.of_le (by exact_mod_cast le_top)).comp
          (contDiffOn_const.prodMk contDiffOn_id) fun Y _ => hτ_t
      exact contDiffOn_univ.mp h1
    exact ⟨fun X => ((hcdF.differentiable one_ne_zero) X).hasDerivAt,
      fun X => ((hcdT.differentiable one_ne_zero) X).hasDerivAt⟩
  -- Explicit derivatives of `rawZu/v` and `cutVu/v` on `Icc 0 s_hi × ℝ`
  have hZu_deriv : ∀ t ∈ Icc 0 s_hi, ∀ x : ℝ,
      deriv ((y.state t).rawZu ν ρ (F θ.1)) x =
        (y.state t).q * ν * (y.state t).lam ρ * dSpace (F θ.1) (y.τ t) ((y.state t).lam ρ * x) -
          profF' ν (y.β t) x := by
    intro t ht x
    have hode_t := (hode ν hνI (y.β t) (hβch_β13.trans (hβ_gt_all t ht)).le).1 x
    have h1 : HasDerivAt (fun r => (y.state t).q * ν * F θ.1 (y.τ t) ((y.state t).lam ρ * r))
        ((y.state t).q * ν * (dSpace (F θ.1) (y.τ t) ((y.state t).lam ρ * x) * (y.state t).lam ρ)) x :=
      (((hFT_diffX t ht).1 ((y.state t).lam ρ * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul ((y.state t).lam ρ))).const_mul _
    exact ((h1.sub hode_t.1).congr_deriv (by ring)).deriv
  have hZv_deriv : ∀ t ∈ Icc 0 s_hi, ∀ x : ℝ,
      deriv ((y.state t).rawZv ν ρ (T θ.1)) x =
        (y.state t).q * (y.state t).lam ρ * dSpace (T θ.1) (y.τ t) ((y.state t).lam ρ * x) -
          profW' ν (y.β t) x := by
    intro t ht x
    have hode_t := (hode ν hνI (y.β t) (hβch_β13.trans (hβ_gt_all t ht)).le).1 x
    have h1 : HasDerivAt (fun r => (y.state t).q * (T θ.1 (y.τ t) ((y.state t).lam ρ * r) - (y.state t).Theta ρ))
        ((y.state t).q * (dSpace (T θ.1) (y.τ t) ((y.state t).lam ρ * x) * (y.state t).lam ρ)) x :=
      ((((hFT_diffX t ht).2 ((y.state t).lam ρ * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul ((y.state t).lam ρ))).sub_const _).const_mul _
    exact (((h1.sub hode_t.2.2.1).add_const _).congr_deriv (by ring)).deriv
  have hVu_deriv : ∀ t ∈ Icc 0 s_hi, ∀ x : ℝ,
      deriv ((y.state t).cutVu ν ρ χ (F θ.1)) x =
        (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ (F θ.1) x +
          χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ (F θ.1)) x := by
    intro t ht x
    have hχd : HasDerivAt (fun r => χ ((y.state t).lam ρ * r))
        (deriv χ ((y.state t).lam ρ * x) * (y.state t).lam ρ) x :=
      ((hχ.1.differentiable (by norm_num) _).hasDerivAt).comp x
        (by simpa using (hasDerivAt_id x).const_mul ((y.state t).lam ρ))
    have hode_t := (hode ν hνI (y.β t) (hβch_β13.trans (hβ_gt_all t ht)).le).1 x
    have hZd : HasDerivAt ((y.state t).rawZu ν ρ (F θ.1)) (deriv ((y.state t).rawZu ν ρ (F θ.1)) x) x := by
      have h1 : HasDerivAt (fun r => (y.state t).q * ν * F θ.1 (y.τ t) ((y.state t).lam ρ * r))
          ((y.state t).q * ν * (dSpace (F θ.1) (y.τ t) ((y.state t).lam ρ * x) * (y.state t).lam ρ)) x :=
        (((hFT_diffX t ht).1 ((y.state t).lam ρ * x)).comp x
          (by simpa using (hasDerivAt_id x).const_mul ((y.state t).lam ρ))).const_mul _
      exact (h1.sub hode_t.1).differentiableAt.hasDerivAt
    exact ((hχd.mul hZd).congr_deriv (by ring)).deriv
  have hVv_deriv : ∀ t ∈ Icc 0 s_hi, ∀ x : ℝ,
      deriv ((y.state t).cutVv ν ρ χ (T θ.1)) x =
        (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ (T θ.1) x +
          χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ (T θ.1)) x := by
    intro t ht x
    have hχd : HasDerivAt (fun r => χ ((y.state t).lam ρ * r))
        (deriv χ ((y.state t).lam ρ * x) * (y.state t).lam ρ) x :=
      ((hχ.1.differentiable (by norm_num) _).hasDerivAt).comp x
        (by simpa using (hasDerivAt_id x).const_mul ((y.state t).lam ρ))
    have hode_t := (hode ν hνI (y.β t) (hβch_β13.trans (hβ_gt_all t ht)).le).1 x
    have hZd : HasDerivAt ((y.state t).rawZv ν ρ (T θ.1)) (deriv ((y.state t).rawZv ν ρ (T θ.1)) x) x := by
      have h1 : HasDerivAt (fun r => (y.state t).q * (T θ.1 (y.τ t) ((y.state t).lam ρ * r) - (y.state t).Theta ρ))
          ((y.state t).q * (dSpace (T θ.1) (y.τ t) ((y.state t).lam ρ * x) * (y.state t).lam ρ)) x :=
        ((((hFT_diffX t ht).2 ((y.state t).lam ρ * x)).comp x
          (by simpa using (hasDerivAt_id x).const_mul ((y.state t).lam ρ))).sub_const _).const_mul _
      exact ((h1.sub hode_t.2.2.1).add_const _).differentiableAt.hasDerivAt
    exact ((hχd.mul hZd).congr_deriv (by ring)).deriv
  -- Helper: measurability of `F, T, dSpace F, dSpace T` composed with `(y.τ t, lam * x)`
  have hFT_meas : ∀ t ∈ Icc 0 s_hi,
      Measurable (fun x => F θ.1 (y.τ t) ((y.state t).lam ρ * x)) ∧
      Measurable (fun x => T θ.1 (y.τ t) ((y.state t).lam ρ * x)) ∧
      Measurable (fun x => dSpace (F θ.1) (y.τ t) ((y.state t).lam ρ * x)) ∧
      Measurable (fun x => dSpace (T θ.1) (y.τ t) ((y.state t).lam ρ * x)) := by
    intro t ht
    have hτ_t : 0 ≤ y.τ t ∧ (y.τ t : EReal) < τmax θ.1 :=
      ⟨(htraj.1.1 t (hIcc_sub ht)).2.2.2.2.2.1, (htraj.1.1 t (hIcc_sub ht)).2.2.2.2.2.2⟩
    have hm_arg : ContinuousOn (fun x : ℝ => (y.τ t, (y.state t).lam ρ * x, θ.1)) univ :=
      continuousOn_const.prodMk ((continuousOn_const.mul continuousOn_id).prodMk continuousOn_const)
    exact ⟨(continuousOn_univ.mp (hflow.2.2.1.comp hm_arg fun _ _ => ⟨θ.2, hτ_t.1, hτ_t.2⟩)).measurable,
      (continuousOn_univ.mp (hflow.2.2.2.1.comp hm_arg fun _ _ => ⟨θ.2, hτ_t.1, hτ_t.2⟩)).measurable,
      (continuousOn_univ.mp (hflow.2.2.2.2.1.comp hm_arg fun _ _ => ⟨θ.2, hτ_t.1, hτ_t.2⟩)).measurable,
      (continuousOn_univ.mp (hflow.2.2.2.2.2.1.comp hm_arg fun _ _ => ⟨θ.2, hτ_t.1, hτ_t.2⟩)).measurable⟩
  -- Helper: invoke `tendsto_sigmaFn_right` with fixed `y.β`
  have hsig_right : ∀ {gu gv : ℝ → ℝ → ℝ},
      (∀ t ∈ Icc 0 s_hi, Measurable (gu t) ∧ Measurable (gv t)) →
      (∀ x ≥ 0, Tendsto (fun t => gu t x) (𝓝[>] 0) (𝓝 (gu 0 x)) ∧
        Tendsto (fun t => gv t x) (𝓝[>] 0) (𝓝 (gv 0 x))) →
      (∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc 0 s_hi, ∀ x ≥ 0, |gu t x| + |gv t x| ≤ M * (1 + x) ^ k) →
      Tendsto (fun t => if ht : βmin ≤ y.β t then (Φ.PF.five (y.β t) ht).sigmaFn (gu t) (gv t) else 0)
        (𝓝[>] 0) (𝓝 ((Φ.PF.five (y.β 0) hβ).sigmaFn (gu 0) (gv 0))) := by
    intro gu gv hm hpt henv
    exact tendsto_sigmaFn_right Φ hs_hi_pos hβ_cont
      (fun t ht => hβch_β5.trans (hβ_gt_all t ht))
      (fun t ht => htraj.1.2.1 t (hIcc_sub ht))
      (fun gu' gv' hm' hpt' henv' hβ₀ i =>
        (hcl3 0 s_hi y.β hs_hi_pos hβ_cont (fun t ht => hβch_β4.trans (hβ_gt_all t ht))
          gu' gv' hm' hpt' henv' hβ₀ i).1)
      hpc hm hpt henv hβ
  -- Helper: measurability of continuous profile functions on `ℝ` for every `t ∈ Icc 0 s_hi`
  have hprof_meas : ∀ t ∈ Icc 0 s_hi,
      Measurable (refFaU ν (y.β t)) ∧ Measurable (refFaV ν (y.β t)) ∧
      Measurable (refFaDotU ν (y.β t)) ∧ Measurable (refFaDotV ν (y.β t)) ∧
      Measurable (refSdotU ν (y.β t)) ∧ Measurable (refSdotV ν (y.β t)) ∧
      Measurable (profF ν (y.β t)) ∧ Measurable (profW ν (y.β t)) ∧
      Measurable (profF' ν (y.β t)) ∧ Measurable (profW' ν (y.β t)) := by
    intro t ht
    have hgt11 : β₁₁ < y.β t := hβch_β11.trans (hβ_gt_all t ht)
    have hgt9 : β₉ < y.β t := hβch_β9.trans (hβ_gt_all t ht)
    have hgt13 : β₁₃ ≤ y.β t := (hβch_β13.trans (hβ_gt_all t ht)).le
    have hode_t := hode ν hνI (y.β t) hgt13
    have hf'c : Continuous (profF' ν (y.β t)) := by
      have : profF' ν (y.β t) = deriv (profF ν (y.β t)) := funext fun x => (hode_t.1 x).1.deriv.symm
      rw [this]; exact hode_t.2.1.continuous_deriv (by norm_num)
    have hw'c : Continuous (profW' ν (y.β t)) := by
      have : profW' ν (y.β t) = deriv (profW ν (y.β t)) := funext fun x => (hode_t.1 x).2.2.1.deriv.symm
      rw [this]; exact hode_t.2.2.continuous_deriv (by norm_num)
    have hfaU_c : Continuous (refFaU ν (y.β t)) := (continuous_id.mul hf'c).neg
    have hfaV_c : Continuous (refFaV ν (y.β t)) := (continuous_id.mul hw'c).neg.sub continuous_const
    have hfadU_c : Continuous (refFaDotU ν (y.β t)) := by
      have h1 : ContinuousOn (fun x => deriv (fun b => refFaU ν b x) (y.β t)) (Ici 0) :=
        hsc_c1.2.1.2.2.comp (f := fun x : ℝ => (y.β t, x))
          (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hgt11, hx⟩
      have h2 : Continuous (fun x => y.β t * deriv (fun b => refFaU ν b |x|) (y.β t)) :=
        continuous_const.mul (h1.comp_continuous continuous_abs fun x => abs_nonneg x)
      refine h2.congr fun x => ?_
      unfold refFaDotU refDot; congr 1
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx]
        have heq : (fun b => refFaU ν b (-x)) = fun b => refFaU ν b x := funext fun b => by
          unfold refFaU profF'; simp [show ¬(0 ≤ x) by linarith, show 0 ≤ -x by linarith]
        rw [heq]
    have hfadV_c : Continuous (refFaDotV ν (y.β t)) := by
      have h1 : ContinuousOn (fun x => deriv (fun b => refFaV ν b x) (y.β t)) (Ici 0) :=
        hsc_c1.2.2.1.2.2.comp (f := fun x : ℝ => (y.β t, x))
          (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hgt11, hx⟩
      have h2 : Continuous (fun x => y.β t * deriv (fun b => refFaV ν b |x|) (y.β t)) :=
        continuous_const.mul (h1.comp_continuous continuous_abs fun x => abs_nonneg x)
      refine h2.congr fun x => ?_
      unfold refFaDotV refDot; congr 1
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx]
        have heq : (fun b => refFaV ν b (-x)) = fun b => refFaV ν b x := funext fun b => by
          unfold refFaV profW'; simp [show ¬(0 ≤ x) by linarith, show 0 ≤ -x by linarith]
        rw [heq]
    exact ⟨hfaU_c.measurable, hfaV_c.measurable, hfadU_c.measurable, hfadV_c.measurable,
      (hSdot_m (y.β t) hgt9).1, (hSdot_m (y.β t) hgt9).2,
      hode_t.2.1.continuous.measurable, hode_t.2.2.continuous.measurable,
      hf'c.measurable, hw'c.measurable⟩
  -- Compact scalar bounds on `Icc 0 s_hi`
  have hsc_bdd : ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ t ∈ Icc 0 s_hi,
      |((y.state t).speedE ν ρ)| ≤ Cs ∧ |((y.state t).eps ν ρ)| ≤ Cs ∧
      |((y.state t).mu ν)| ≤ Cs ∧ |((y.state t).b)| ≤ Cs ∧ |((y.state t).Wh)| ≤ Cs := by
    have hne : (Icc (0 : ℝ) s_hi).Nonempty := ⟨0, le_rfl, hs_hi_pos.le⟩
    obtain ⟨t1, _, ht1⟩ := isCompact_Icc.exists_isMaxOn hne he_cont.abs
    obtain ⟨t2, _, ht2⟩ := isCompact_Icc.exists_isMaxOn hne hε_cont.abs
    obtain ⟨t3, _, ht3⟩ := isCompact_Icc.exists_isMaxOn hne hμ_cont.abs
    obtain ⟨t4, _, ht4⟩ := isCompact_Icc.exists_isMaxOn hne hb_t_cont.abs
    obtain ⟨t5, _, ht5⟩ := isCompact_Icc.exists_isMaxOn hne hWh_cont.abs
    refine ⟨max 1 (max (max |(y.state t1).speedE ν ρ| |(y.state t2).eps ν ρ|)
      (max |(y.state t3).mu ν| (max |(y.state t4).b| |(y.state t5).Wh|))), le_max_left _ _,
      fun t ht => ⟨(ht1 ht).trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)),
        (ht2 ht).trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)),
        (ht3 ht).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
        (ht4 ht).trans ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)),
        (ht5 ht).trans ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))⟩⟩
  obtain ⟨Cs, hCs1, hCs⟩ := hsc_bdd
  -- Right-limits of every term in `chartPhaseRhsH0`:
  -- (T1) `ys.phik`
  have hT1 : Tendsto (fun t => if htβ : βmin ≤ y.β t then (y.state t).phik Φ.PF ρ χ (F θ.1) (T θ.1) htβ else 0)
      (𝓝[>] 0) (𝓝 ((y.state 0).phik Φ.PF ρ χ (F θ.1) (T θ.1) hβ)) := by
    have h1 := to_right hphik_cont
    rwa [dite_eq_left hβ] at h1
  -- (T2) `c_i * (λ_i + ε) * q_i` for `i ∈ {.weak, .amp}`
  have hT2 : ∀ i : ModeIdx,
      Tendsto (fun t => if htβ : βmin ≤ y.β t then
        (Φ.PF.five (y.β t) htβ).pinCoeff i * ((Φ.PF.five (y.β t) htβ).eig i + (y.state t).eps ν ρ) *
          (y.state t).modeQ Φ.PF ρ χ (F θ.1) (T θ.1) htβ i else 0)
      (𝓝[>] 0)
      (𝓝 ((Φ.PF.five (y.β 0) hβ).pinCoeff i * ((Φ.PF.five (y.β 0) hβ).eig i + (y.state 0).eps ν ρ) *
        (y.state 0).modeQ Φ.PF ρ χ (F θ.1) (T θ.1) hβ i)) := by
    intro i
    have hc_c : ContinuousOn (fun t => if htβ : βmin ≤ y.β t then (Φ.PF.five (y.β t) htβ).pinCoeff i else 0)
        (Icc 0 s_hi) := (hpc i).continuousOn.comp hβ_cont fun t ht => hβch_β5.trans (hβ_gt_all t ht)
    have hl_c : ContinuousOn (fun t => Φ.lam i (y.β t)) (Icc 0 s_hi) := by
      have hl1 : ContinuousOn (Φ.lam i) (Ioi Φ.modes.βs) := fun b hb =>
        (Φ.modes.lam_C1 i b hb).continuousAt.continuousWithinAt
      exact hl1.comp hβ_cont fun t ht => hβch_modes.trans (hβ_gt_all t ht)
    have hq_c : ContinuousOn (fun t => if htβ : βmin ≤ y.β t then
        (y.state t).modeQ Φ.PF ρ χ (F θ.1) (T θ.1) htβ i else 0) (Icc 0 s_hi) := by
      let mExtFn : ParamTheta × ChartP → ℝ := fun q =>
        chartReflOf (fun θ' p => if hβ' : βmin ≤ p.1.1 then
          (chartStOf p).modeQ Φ.PF ρ χ (F θ'.1) (T θ'.1) hβ' i else 0) q.1 q.2
      have hm_c : ContinuousOn (fun t => mExtFn (θ, γ t)) (Icc 0 s_hi) :=
        ContinuousOn.comp (g := mExtFn) (f := fun t => (θ, γ t)) (hC1.2.2.2.2.2.2.1 i).1 hθγ_cont
          fun t ht => hγ_mem t ht
      refine hm_c.congr fun t ht => ?_
      have htβ := htraj.1.2.1 t (hIcc_sub ht)
      have htτ : 0 ≤ y.τ t := (htraj.1.1 t (hIcc_sub ht)).2.2.2.2.2.1
      dsimp only [mExtFn, chartReflOf, γ, chartStOf]
      rw [ite_eq_left htτ, dite_eq_left htβ, dite_eq_left htβ]
      rfl
    have hprod := ((to_right hc_c).mul ((to_right hl_c).add (to_right hε_cont))).mul (to_right hq_c)
    have hval0 : (if htβ : βmin ≤ y.β 0 then (Φ.PF.five (y.β 0) htβ).pinCoeff i else 0) *
        (Φ.lam i (y.β 0) + (y.state 0).eps ν ρ) *
        (if htβ : βmin ≤ y.β 0 then (y.state 0).modeQ Φ.PF ρ χ (F θ.1) (T θ.1) htβ i else 0) =
        (Φ.PF.five (y.β 0) hβ).pinCoeff i * ((Φ.PF.five (y.β 0) hβ).eig i + (y.state 0).eps ν ρ) *
          (y.state 0).modeQ Φ.PF ρ χ (F θ.1) (T θ.1) hβ i := by
      simp only [dite_eq_left hβ, Φ.isNamed.eig_eq (y.β 0) hβ i]
    rw [hval0] at hprod
    refine hprod.congr' ?_
    filter_upwards [hIoo_mem] with t ht
    have htβ := htraj.1.2.1 t (hIoo_sub ht)
    simp only [dite_eq_left htβ, Φ.isNamed.eig_eq (y.β t) htβ i]
  -- (T3a) `σ(D V)`
  have hT3a := chart_part2c_T3a Φ hχ hs_hi_pos hX₀_pos hlam_cont hq_cont hTh_cont hWh_cont
    hF_jcont hT_jcont hdF_jcont hdT_jcont hprofF_jcont hprofF'_jcont hprofW_jcont hprofW'_jcont
    hZu_deriv hZv_deriv hVu_deriv hVv_deriv hχ_van_X₀ hFT_meas
    (fun t ht => let pm := hprof_meas t ht; ⟨pm.2.2.2.2.2.2.1, pm.2.2.2.2.2.2.2.1, pm.2.2.2.2.2.2.2.2.1, pm.2.2.2.2.2.2.2.2.2⟩)
    hβ hsig_right
  -- (T3b) `σ((1 - χ) F_a)`
  have hT3b : Tendsto (fun t => if htβ : βmin ≤ y.β t then
      (Φ.PF.five (y.β t) htβ).sigmaFn
        (fun x => (1 - χ ((y.state t).lam ρ * x)) * refFaU ν (y.β t) x)
        (fun x => (1 - χ ((y.state t).lam ρ * x)) * refFaV ν (y.β t) x) else 0)
      (𝓝[>] 0)
      (𝓝 ((Φ.PF.five (y.β 0) hβ).sigmaFn
        (fun x => (1 - χ ((y.state 0).lam ρ * x)) * refFaU ν (y.β 0) x)
        (fun x => (1 - χ ((y.state 0).lam ρ * x)) * refFaV ν (y.β 0) x))) := by
    refine hsig_right (fun t ht => ?_) (fun x hx => ?_) ⟨M_prof, 4, fun t ht x hx => ?_⟩
    · have hmχ : Measurable (fun x => 1 - χ ((y.state t).lam ρ * x)) :=
        measurable_const.sub (hχ.1.continuous.comp (continuous_const.mul continuous_id)).measurable
      exact ⟨hmχ.mul (hprof_meas t ht).1, hmχ.mul (hprof_meas t ht).2.1⟩
    · have h1χc : ContinuousOn (fun t => 1 - χ ((y.state t).lam ρ * x)) (Icc 0 s_hi) :=
        continuousOn_const.sub (hχ.1.continuous.comp_continuousOn (hlam_cont.mul continuousOn_const))
      exact ⟨to_right (h1χc.mul ((hM4_cont x hx).2.2.1.comp hβ_cont hβ_in_Icc)),
        to_right (h1χc.mul ((hM4_cont x hx).2.2.2.1.comp hβ_cont hβ_in_Icc))⟩
    · have h1χ : |1 - χ ((y.state t).lam ρ * x)| ≤ 1 := by
        have hb := hχ.2.2.1 ((y.state t).lam ρ * x); rw [abs_le]; constructor <;> linarith
      have hm := (hM_prof (y.β t) (hβ_in_Icc t ht) x hx).1
      rw [abs_mul, abs_mul]
      calc |1 - χ ((y.state t).lam ρ * x)| * |refFaU ν (y.β t) x| +
            |1 - χ ((y.state t).lam ρ * x)| * |refFaV ν (y.β t) x|
          ≤ 1 * |refFaU ν (y.β t) x| + 1 * |refFaV ν (y.β t) x| :=
            add_le_add (mul_le_mul_of_nonneg_right h1χ (abs_nonneg _))
              (mul_le_mul_of_nonneg_right h1χ (abs_nonneg _))
        _ ≤ M_prof * (1 + x) ^ 4 := by
            linarith only [hm, abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x),
              abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x),
              abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x),
              abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
  -- (T4) `σ(bulkPhaseU, bulkPhaseV)`
  have hT4 := chart_part2c_T4 Φ hρ0 hχ hs_hi_pos hX₀_pos hM_prof_nn hCs1
    hβ_cont hβ_in_Icc (fun t ht => lt_trans (by linarith) (hβ_gt_all t ht))
    (fun t ht => lt_trans (by positivity) (hK_oo_all t ht).1)
    hB_t_cont hμ_cont hb_t_cont he_cont hε_cont hlam_cont hq_cont hTh_cont hWh_cont hCs
    hF_jcont hT_jcont hdF_jcont hdT_jcont hprofF_jcont hprofF'_jcont hprofW_jcont hprofW'_jcont
    hZu_deriv hZv_deriv hχ_van_X₀ hFT_meas
    (fun t ht => let pm := hprof_meas t ht; ⟨pm.2.2.2.2.1, pm.2.2.2.2.2.1, pm.2.2.2.2.2.2.1,
      pm.2.2.2.2.2.2.2.1, pm.2.2.2.2.2.2.2.2.1, pm.2.2.2.2.2.2.2.2.2⟩)
    (fun x hx => let mc := hM4_cont x hx; ⟨mc.1, mc.2.1, mc.2.2.2.2.1, mc.2.2.2.2.2.1⟩)
    (fun b hb x hx => by
      have hm := (hM_prof b hb x hx).1
      exact ⟨by linarith only [hm, abs_nonneg (profW ν b x), abs_nonneg (profF' ν b x),
          abs_nonneg (profW' ν b x), abs_nonneg (refFaU ν b x), abs_nonneg (refFaV ν b x),
          abs_nonneg (refSdotU ν b x), abs_nonneg (refSdotV ν b x),
          abs_nonneg (refFaDotU ν b x), abs_nonneg (refFaDotV ν b x)],
        by linarith only [hm, abs_nonneg (profF ν b x), abs_nonneg (profF' ν b x),
          abs_nonneg (profW' ν b x), abs_nonneg (refFaU ν b x), abs_nonneg (refFaV ν b x),
          abs_nonneg (refSdotU ν b x), abs_nonneg (refSdotV ν b x),
          abs_nonneg (refFaDotU ν b x), abs_nonneg (refFaDotV ν b x)],
        by linarith only [hm, abs_nonneg (profF ν b x), abs_nonneg (profW ν b x),
          abs_nonneg (profF' ν b x), abs_nonneg (profW' ν b x), abs_nonneg (refFaU ν b x),
          abs_nonneg (refFaV ν b x), abs_nonneg (refSdotV ν b x),
          abs_nonneg (refFaDotU ν b x), abs_nonneg (refFaDotV ν b x)],
        by linarith only [hm, abs_nonneg (profF ν b x), abs_nonneg (profW ν b x),
          abs_nonneg (profF' ν b x), abs_nonneg (profW' ν b x), abs_nonneg (refFaU ν b x),
          abs_nonneg (refFaV ν b x), abs_nonneg (refSdotU ν b x),
          abs_nonneg (refFaDotU ν b x), abs_nonneg (refFaDotV ν b x)]⟩)
    hβ hsig_right
  -- (T5) `σ(Ḟ_a)` and (T6) `1 - δ_G = σ(F_a)`
  have hT5 : Tendsto (fun t => if htβ : βmin ≤ y.β t then
      (Φ.PF.five (y.β t) htβ).sigmaFn (refFaDotU ν (y.β t)) (refFaDotV ν (y.β t)) else 0)
      (𝓝[>] 0)
      (𝓝 ((Φ.PF.five (y.β 0) hβ).sigmaFn (refFaDotU ν (y.β 0)) (refFaDotV ν (y.β 0)))) :=
    hsig_right (fun t ht => ⟨(hprof_meas t ht).2.2.1, (hprof_meas t ht).2.2.2.1⟩)
      (fun x hx => ⟨to_right ((hM4_cont x hx).2.2.2.2.2.2.1.comp hβ_cont hβ_in_Icc),
        to_right ((hM4_cont x hx).2.2.2.2.2.2.2.1.comp hβ_cont hβ_in_Icc)⟩)
      ⟨M_prof, 4, fun t ht x hx => by
        have hm := (hM_prof (y.β t) (hβ_in_Icc t ht) x hx).1
        linarith only [hm, abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x),
          abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x),
          abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x),
          abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x)]⟩
  have hT6 : Tendsto (fun t => if htβ : βmin ≤ y.β t then
      1 - (Φ.PF.five (y.β t) htβ).deltaG else 0)
      (𝓝[>] 0) (𝓝 (1 - (Φ.PF.five (y.β 0) hβ).deltaG)) := by
    have h1 := hsig_right (fun t ht => ⟨(hprof_meas t ht).1, (hprof_meas t ht).2.1⟩)
      (fun x hx => ⟨to_right ((hM4_cont x hx).2.2.1.comp hβ_cont hβ_in_Icc),
        to_right ((hM4_cont x hx).2.2.2.1.comp hβ_cont hβ_in_Icc)⟩)
      ⟨M_prof, 4, fun t ht x hx => by
        have hm := (hM_prof (y.β t) (hβ_in_Icc t ht) x hx).1
        linarith only [hm, abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x),
          abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x),
          abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x),
          abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]⟩
    have hdg : ∀ (t : ℝ) (htβ : βmin ≤ y.β t),
        1 - (Φ.PF.five (y.β t) htβ).deltaG =
          (Φ.PF.five (y.β t) htβ).sigmaFn (refFaU ν (y.β t)) (refFaV ν (y.β t)) := fun t htβ => by
      unfold FiveModeData.deltaG; ring
    rw [hdg 0 hβ]
    refine h1.congr' ?_
    filter_upwards [hIoo_mem] with t ht
    have htβ := htraj.1.2.1 t (hIoo_sub ht)
    simp only [dite_eq_left htβ, hdg t htβ]
  -- (T7) `sigmaDotFn Φ.PF (y.β t) (augUu t) (augUv t)`
  have hT7 := chart_part2c_T7 Φ hχ hs_hi_pos hX₀_pos hCs1
    hβ_cont hβ_in_Icc (fun t ht => htraj.1.2.1 t (hIcc_sub ht))
    (fun t ht => hβch_β4.trans (hβ_gt_all t ht))
    (fun t ht => hβch_β5.trans (hβ_gt_all t ht))
    (fun t ht => hβch_β6.trans (hβ_gt_all t ht))
    hb_t_cont hlam_cont hq_cont hTh_cont hWh_cont (fun t ht => (hCs t ht).2.2.2.1)
    hF_jcont hT_jcont hprofF_jcont hprofW_jcont (fun t ht x hx => (hχ_van_X₀ t ht x hx).1)
    (fun t ht => let fm := hFT_meas t ht; ⟨fm.1, fm.2.1⟩)
    (fun t ht => let pm := hprof_meas t ht; ⟨pm.1, pm.2.1, pm.2.2.2.2.2.2.1, pm.2.2.2.2.2.2.2.1⟩)
    (fun x hx => let mc := hM4_cont x hx; ⟨mc.1, mc.2.1, mc.2.2.1, mc.2.2.2.1⟩)
    (fun b hb x hx => by
      have hm := (hM_prof b hb x hx).1
      linarith only [hm, abs_nonneg (profF ν b x), abs_nonneg (profW ν b x),
        abs_nonneg (profF' ν b x), abs_nonneg (profW' ν b x),
        abs_nonneg (refSdotU ν b x), abs_nonneg (refSdotV ν b x),
        abs_nonneg (refFaDotU ν b x), abs_nonneg (refFaDotV ν b x)])
    hpc (fun s₀ s₁ β hs hbc hbg gu gv hm hpt henv hβ₀ i =>
      let h := hcl3 s₀ s₁ β hs hbc hbg gu gv hm hpt henv hβ₀ i
      ⟨h.1, h.2.1⟩) hsigDot hβ
  -- Combine all 7 terms into right-limit of `chartPhaseRhsH0`
  have hRHS_tend : Tendsto (fun t => if htβ : βmin ≤ y.β t then
      chartPhaseRhsH0 Φ.PF ρ χ (F θ.1) (T θ.1) y (Ici 0) t htβ else 0)
      (𝓝[>] 0) (𝓝 (chartPhaseRhsH0 Φ.PF ρ χ (F θ.1) (T θ.1) y (Ici 0) 0 hβ)) := by
    have h2ab_cont : ContinuousOn (fun t => 2 * refA ν (y.β t) * (y.state t).b) (Icc 0 s_hi) :=
      ((continuousOn_const (c := (2 : ℝ))).mul ha_cont).mul hb_t_cont
    refine tendsto_chartPhaseRhsH0_comb hT1 (hT2 .weak) (hT2 .amp) (to_right h2ab_cont)
      hT3a hT3b hT4 (to_right hb_t_cont) (to_right he_cont) (to_right hε_cont) hT5 hT6 hT7 ?_ ?_
    · unfold chartPhaseRhsH0 bulkPhaseU bulkPhaseV ChartState.a; rfl
    · filter_upwards [hIoo_mem] with t ht
      have htβ := htraj.1.2.1 t (hIoo_sub ht)
      rw [dite_eq_left htβ, dite_eq_left htβ, dite_eq_left htβ, dite_eq_left htβ,
        dite_eq_left htβ, dite_eq_left htβ, dite_eq_left htβ, dite_eq_left htβ, dite_eq_left htβ]
      unfold chartPhaseRhsH0 bulkPhaseU bulkPhaseV ChartState.a; rfl
  -- Both LHS and RHS agree on `Ioo 0 s_hi ∈ 𝓝[>] 0`!
  have heq_on_Ioo : (fun t =>
      let htβ_val : ℝ := if htβ : βmin ≤ y.β t then (y.state t).phik Φ.PF ρ χ (F θ.1) (T θ.1) htβ else 0;
      -(fderiv ℝ Gext (γ t)
        (((y.state t).phiBeta ν ρ, (y.state t).phiK ν, htβ_val, (y.state t).phiTau ρ), (0 : ℝ))))
      =ᶠ[𝓝[>] 0]
      fun t => if htβ : βmin ≤ y.β t then
        chartPhaseRhsH0 Φ.PF ρ χ (F θ.1) (T θ.1) y (Ici 0) t htβ else 0 := by
    filter_upwards [hIoo_mem] with t ht
    have htβ := htraj.1.2.1 t (hIoo_sub ht)
    simp only [dite_eq_left htβ]
    exact hinterior t ht htβ
  exact tendsto_nhds_unique (hLHS_tend.congr' heq_on_Ioo) hRHS_tend

/-- **G1 Part (2c) (`Need.ChartInputs` (2c))**: exact PDE chain-rule identity
`-(fderiv ℝ Gext p (Φval, 0)) = chartPhaseRhsH0 ... (Ici 0) s hβ` along every chart trajectory
on `[0, smax)` (including the endpoint `s = 0`), for `βM < βch`, `0 < K₀`, `IsParamPhysicalFlow`,
and `2 * calWdot ≤ pExp ρ * chartB`. -/
theorem chart_part2c_pde_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) :
    ∃ βM : ℝ, max Φ.β₁ 1 ≤ βM ∧
      ∀ {R : ℝ} {χ : ℝ → ℝ} {βch K₀ : ℝ}
        {F₀ T₀ : (Fin 4 → ℝ) → ℝ → ℝ} {τmax : (Fin 4 → ℝ) → EReal}
        {F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ},
        IsPhysCutoff R χ → βM < βch → 0 < K₀ →
        IsParamPhysicalFlow ν ρ F₀ T₀ τmax F T →
        (∀ β > βch, ∀ K ∈ Ioo (K₀ / 4) (2 * K₀), 2 * calWdot β ≤ pExp ρ * chartB ρ β K) →
        let _Ω₀ : Set (ParamTheta × ChartP) :=
          {q | βch < q.2.1.1 ∧ K₀ / 4 < q.2.1.2.1 ∧ q.2.1.2.1 < 2 * K₀ ∧
               (-1 / 4 : ℝ) < q.2.2 ∧ q.2.2 < (1 / 4 : ℝ) ∧ ((|q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1.1}
        let sigmaRaw : ParamTheta → ChartP → ℝ := fun θ p =>
          if hβ : Φ.β₁ ≤ p.1.1 then
            (Φ.PF.five p.1.1 hβ).sigmaFn
              ((chartStOf p).augUu ν ρ χ (F θ.1)) ((chartStOf p).augUv ν ρ χ (T θ.1))
          else 0
        let sigmaExt := chartReflOf sigmaRaw
        ∀ (θ : ParamTheta) (y : ChartTraj) (smax : EReal),
          y.IsChartTrajOn' Φ.PF ρ χ βch K₀ (τmax θ.1) (F θ.1) (T θ.1) 0
            {s | 0 ≤ s ∧ (s : EReal) < smax} →
          ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax → ∀ hβ : Φ.β₁ ≤ y.β s,
            let ys := y.state s
            let p : ChartP := ((y.β s, y.K s, y.k s, y.τ s), y.h s)
            let Gext : ChartP → ℝ := fun q => (chartStOf q).b - q.1.2.2.1 - sigmaExt θ q
            let Φval : ChartE := (ys.phiBeta ν ρ, ys.phiK ν,
              ys.phik Φ.PF ρ χ (F θ.1) (T θ.1) hβ, ys.phiTau ρ);
            -(fderiv ℝ Gext p (Φval, (0 : ℝ))) =
              chartPhaseRhsH0 Φ.PF ρ χ (F θ.1) (T θ.1) y (Ici 0) s hβ :=
  chart_part2c_pde_pack (SmoothPack.ofFinal Φ) hν1 hν2 hρ

end ThermoBlowup.Dyn.Final.G

