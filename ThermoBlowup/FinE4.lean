/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Round 12 Track E — File 4: Lag bound, matching time `s_r`, profile scalings, and local fuel mass budget

Provides the geometric and conservation-law infrastructure for the terminal expansion of
Corollary `evo:terminal` (`Need.TerminalInputs`):

1. `lag_bound_of_chart`: proves `∃ s₁ ≥ 0, ∀ s ≥ s₁, τinf - y.τ s ≤ (y.state s).lam ρ ^ 2 / refA ν (y.β s)`
   via the antitone barrier `t ↦ y.τ t + λ(t)^2 / a(s)` using `refA_monotoneOn` (`FinE1`).
2. `matching_time_exists`: for any `D > 4`, constructs `s_r : ℝ → ℝ` with `s_r X → +∞` as `X → 0`,
   `|X| = D * (y.state (s_r X)).lam ρ`, and `B_r = log(1 / |X|^2) + 2 log D + 𝒲_h(s_r)` eventually
   on `𝓝[≠] 0`.
3. `profile_scalings_along_sr`: proves the four asymptotic profile-scaling clauses of
   `Need.TerminalInputs` along `s_r`: bracket boundedness `|2 log P_r - 𝒲_h(s_r)| ≤ 6`,
   `B_r / log(1/|X|^2) → 1`, `P_r / (β_r a_r) → 1`, and `a_r / ((2/p) log B_r) → 1`.
4. `local_fuel_mass_budget`: tests the fuel PDE `F_τ = ν F_{XX} - S` against the scaled smooth
   cutoff `φ(Y) = physCutoff 1 ((Y - X) / d)` on `[X - 3d, X + 3d]` (IBP twice) to prove
   `∫_{Ioo τ_r τinf ×ˢ Icc (X - d) (X + d)} S ≤ 6 * Fs * (d + C_φ * ν * (τinf - τ_r) / d)`.
-/
import ThermoBlowup.FinE3

open Real Set Filter Topology MeasureTheory
open scoped ContDiff
open ThermoBlowup ThermoBlowup.Dyn

namespace ThermoBlowup.Dyn.Final.E

/-! ### 1. Lag bound `τinf - y.τ s ≤ λ(s)^2 / a(s)` -/

/-- **Lag bound**: for all sufficiently large `s`, the remaining physical time to blowup satisfies
`τinf - y.τ s ≤ (y.state s).lam ρ ^ 2 / refA ν (y.β s)` (and `lam` is strictly antitone on `[s₁, ∞)`
with `lam(s) → 0`). -/
theorem lag_bound_of_chart {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ)
    (sc : ShootingConstants) (hsc_cuts : sc.cuts = C)
    (Ncent : PosPoly) (β_cp : ℝ)
    (hpin_cent : ∀ β (hβ : βmin ≤ β), β_cp ≤ β → ∀ i ∈ centralModes,
      |(PF.five β hβ).pinCoeff i| ≤ Ncent.eval (refA ν β) / refP ν β) :
    ∃ β_lag : ℝ, βmin ≤ β_lag ∧
      ∀ (F T : ℝ → ℝ → ℝ) (τinf : ℝ) (y : ChartTraj),
        β_lag ≤ y.β 0 → C.Kminus ≤ y.K 0 → y.K 0 ≤ C.Kplus →
        y.IsChartTrajOn' PF ρ χ βmin (y.K 0) (τinf : EReal) F T 0 (Ici 0) →
        (∀ s ≥ 0, ∃ hβ : βmin ≤ y.β s, TubeP1_P5On PF ρ χ sc F T y (Ici 0) s hβ) →
        ChartTrajectory ρ 0 y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν)
          (fun s => (y.state s).mu ν) y.τ (y.K 0) 1 →
        Tendsto y.τ atTop (𝓝 τinf) →
        ∃ s₁ ≥ (1 : ℝ),
          StrictAntiOn (fun s => (y.state s).lam ρ) (Ici s₁) ∧
          ContinuousOn (fun s => (y.state s).lam ρ) (Ici 0) ∧
          Tendsto (fun s => (y.state s).lam ρ) atTop (𝓝 0) ∧
          (∀ s ≥ s₁, refA ν (y.β s) / 2 ≤ y.aEff ν s ∧ y.aEff ν s ≤ 2 * refA ν (y.β s)) ∧
          (∀ s ≥ s₁, τinf - y.τ s ≤ ((y.state s).lam ρ) ^ 2 / refA ν (y.β s)) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hKm : 0 < C.Kminus := C.hKminus_pos
  have hKp : 0 < C.Kplus := lt_of_lt_of_le hKm C.hKmp
  have hR : 0 < C.R := C.hR_pos
  have hKh0 : 0 < C.Kh := by linarith [C.hKf, C.hKh]
  obtain ⟨Ng, β_g, _, hGauge⟩ := chart_gauge_of_centralPin PF hν1 hν2 hρ sc hsc_cuts
    Ncent β_cp hpin_cent
  obtain ⟨_, _, _, _, _, hRef⟩ := DynCold.hotflatv5_reference_chart
    (by linarith : 1 / 2 ≤ ν) hν2 hρ hKm C.hKmp sc.M0 Ng sc.M0 hR hKh0
  obtain ⟨β_ref, _, hRef_half⟩ := hRef (1 / 2) (by norm_num)
  obtain ⟨β_monoA, _, hMonoA⟩ := refA_monotoneOn
  obtain ⟨_, β_st, _, _, hSt⟩ := static_profile_scales
  refine ⟨max (max β_g β_ref) (max β_monoA (max β_st (max βmin 100))),
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))), ?_⟩
  intro F T τinf y hβ_ge hKlo hKhi hTraj hTube hChart hτlim
  have hβg : β_g ≤ y.β 0 := (le_max_left _ _).trans ((le_max_left _ _).trans hβ_ge)
  have hβref : β_ref ≤ y.β 0 := (le_max_right _ _).trans ((le_max_left _ _).trans hβ_ge)
  have hβmA : β_monoA ≤ y.β 0 := (le_max_left _ _).trans ((le_max_right _ _).trans hβ_ge)
  have hβst : β_st ≤ y.β 0 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ_ge))
  obtain ⟨hβ_mono, hK_bd, hspd_bd, hgauge_bd⟩ := hGauge F T τinf y hβg hKlo hKhi hTraj hTube hChart
  -- Continuity of `lam` on `Ici 0`
  have hlam_cont : ContinuousOn (fun s => (y.state s).lam ρ) (Ici 0) := by
    have hcβ : ContinuousOn y.β (Ici 0) := hTraj.1.2.2.1
    have hcK : ContinuousOn y.K (Ici 0) := hTraj.1.2.2.2.1
    have hch : ContinuousOn y.h (Ici 0) := hTraj.1.2.2.2.2.1
    have hcW : ContinuousOn (fun s => calW (y.β s)) (Ici 0) := fun s hs => by
      have hβ1 : 1 < y.β s := hChart.β_gt_one s hs
      have hlog0 : 0 < Real.log (y.β s) := Real.log_pos hβ1
      exact (((Real.continuousAt_log (by linarith)).const_mul 2).add
        (((Real.continuousAt_log hlog0.ne').comp (Real.continuousAt_log (by linarith))).const_mul 2)).comp_continuousWithinAt
        (hcβ s hs)
    have hcB : ContinuousOn (fun s => (y.state s).B ρ) (Ici 0) := fun s hs => by
      have hβ0 : 0 < y.β s := by linarith [hChart.β_gt_one s hs]
      have hK0 : 0 < y.K s := hChart.K_pos hs
      exact ((hcβ s hs).div (continuousWithinAt_const.mul (hcK s hs)) (mul_pos hρ0 hK0).ne').rpow_const
        (Or.inl (div_pos hβ0 (mul_pos hρ0 hK0)).ne')
    exact Real.continuous_exp.comp_continuousOn (((hcW.sub hcB).div_const 2).add hch)
  -- `a_eff` bounds and `lam` derivative for all `t > 0`
  have haeff_all : ∀ t > 0,
      HasDerivAt (fun r => (y.state r).lam ρ) (-(y.aEff ν t * (y.state t).lam ρ)) t ∧
      refA ν (y.β t) / 2 ≤ y.aEff ν t ∧ y.aEff ν t ≤ 2 * refA ν (y.β t) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.le
    have hIci_mem : Ici (0 : ℝ) ∈ 𝓝 t := Filter.mem_of_superset (Ioi_mem_nhds ht) Ioi_subset_Ici_self
    have hdβ : HasDerivAt y.β ((y.state t).phiBeta ν ρ) t :=
      (hTraj.1.2.2.2.2.2.2.2.1 t ht0).hasDerivAt hIci_mem
    have hdK : HasDerivAt y.K ((y.state t).phiK ν) t :=
      (hTraj.1.2.2.2.2.2.2.2.2.1 t ht0).hasDerivAt hIci_mem
    obtain ⟨hs', hdh'⟩ := hTraj.1.2.2.2.2.2.2.2.2.2.1 t ht0
    have hdh : HasDerivAt y.h hs' t := hdh'.hasDerivAt hIci_mem
    have hgauge_t : |(y.state t).b| + |y.h t| + |y.cVel ν t| ≤
        Ng.eval (refA ν (y.β t)) * (sc.M0.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ)) := by
      rw [← ChartTraj.cVelOn_eq_cVel_of_mem_nhds hIci_mem]; exact hgauge_bd t ht0
    have href := hRef_half y t (hβref.trans (hβ_mono t ht0)) (hK_bd t ht0).1 (hK_bd t ht0).2
      (hspd_bd t ht0).1 (hspd_bd t ht0).2 hgauge_t hdβ hdK hdh.differentiableAt
    obtain ⟨-, hlam_d, -, -⟩ :=
      DynCold.chart_derivs hρ y (hChart.β_gt_one t ht0) (hChart.K_pos ht0) (hChart.small_W t ht0) hdβ hdK hdh
    have hlam_d' : HasDerivAt (fun r => (y.state r).lam ρ) (-(y.aEff ν t * (y.state t).lam ρ)) t := by
      refine hlam_d.congr_deriv ?_
      dsimp only [ChartTraj.aEff, ChartTraj.cVel, ChartState.a, ChartState.lam, ChartState.B, ChartTraj.state]
      rw [hdh.deriv]
    have hst := hSt (y.β t) (hβst.trans (hβ_mono t ht0)) ν hν
    have ha0 : 0 < refA ν (y.β t) := by linarith only [hst.1]
    have habs := abs_le.mp href.2.1
    have hlo : refA ν (y.β t) / 2 ≤ y.aEff ν t := by
      have h1 : 1 / 2 ≤ y.aEff ν t / refA ν (y.β t) := by linarith only [habs.1]
      have h2 := (le_div_iff₀ ha0).mp h1
      linarith only [h2]
    have hhi : y.aEff ν t ≤ 2 * refA ν (y.β t) := by
      have h1 : y.aEff ν t / refA ν (y.β t) ≤ 2 := by linarith only [habs.2]
      exact (div_le_iff₀ ha0).mp h1
    exact ⟨hlam_d', hlo, hhi⟩
  -- `lam` tends to `0` as `s → ∞` (since `lam'(s) = -a_eff lam ≤ -lam` on `[1, ∞)`!)
  have hlam_tendsto : Tendsto (fun s => (y.state s).lam ρ) atTop (𝓝 0) := by
    have hanti : AntitoneOn (fun s => Real.exp s * (y.state s).lam ρ) (Ici 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
      · exact Real.continuous_exp.continuousOn.mul (hlam_cont.mono fun s hs => mem_Ici.mpr (by linarith [mem_Ici.mp hs]))
      · intro s hs; rw [interior_Ici] at hs
        have hs1 : 1 < s := mem_Ioi.mp hs
        exact ((Real.hasDerivAt_exp s).fun_mul (haeff_all s (by linarith)).1).differentiableAt.differentiableWithinAt
      · intro s hs; rw [interior_Ici] at hs
        have hs1 : 1 < s := mem_Ioi.mp hs
        have hd := (Real.hasDerivAt_exp s).fun_mul (haeff_all s (by linarith)).1
        rw [hd.deriv]
        have hst := hSt (y.β s) (hβst.trans (hβ_mono s (by linarith))) ν hν
        have haeff_ge : 1 ≤ y.aEff ν s := by linarith only [(haeff_all s (by linarith)).2.1, hst.1]
        have he0 : 0 < Real.exp s := Real.exp_pos s
        have hl0 : 0 < (y.state s).lam ρ := Real.exp_pos _
        have hprod : 0 < Real.exp s * (y.state s).lam ρ := mul_pos he0 hl0
        nlinarith only [haeff_ge, hprod]
    have htop : Tendsto (fun s : ℝ => (Real.exp 1 * (y.state 1).lam ρ) * Real.exp (-s)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (Real.exp 1 * (y.state 1).lam ρ)
    refine squeeze_zero' (Eventually.of_forall fun _ => (Real.exp_pos _).le) ?_ htop
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hle := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
    have h1 := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-s)).le
    have hlhs : Real.exp s * (y.state s).lam ρ * Real.exp (-s) = (y.state s).lam ρ := by
      rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rwa [hlhs] at h1
  refine ⟨1, le_rfl, ?_, hlam_cont, hlam_tendsto, fun s hs => (haeff_all s (by linarith)).2, fun s hs => ?_⟩
  · -- Strict antitonicity of `lam` on `Ici 1`
    refine strictAntiOn_of_deriv_neg (convex_Ici 1) (hlam_cont.mono fun t ht => mem_Ici.mpr (by linarith [mem_Ici.mp ht])) ?_
    intro t ht; rw [interior_Ici] at ht
    have ht1 : 1 < t := mem_Ioi.mp ht
    obtain ⟨hd, hlo, _⟩ := haeff_all t (by linarith)
    rw [hd.deriv]
    have hst := hSt (y.β t) (hβst.trans (hβ_mono t (by linarith))) ν hν
    have haeff_pos : 0 < y.aEff ν t := by linarith only [hlo, hst.1]
    have hl0 : 0 < (y.state t).lam ρ := Real.exp_pos _
    nlinarith only [haeff_pos, hl0]
  · -- Antitone barrier `g(t) := y.τ t + λ(t)^2 / a(s)` for `t ≥ s`
    set a_s := refA ν (y.β s)
    have hst_s := hSt (y.β s) (hβst.trans (hβ_mono s (by linarith))) ν hν
    have ha_s_pos : 0 < a_s := by dsimp only [a_s]; linarith only [hst_s.1]
    let g : ℝ → ℝ := fun t => y.τ t + ((y.state t).lam ρ) ^ 2 / a_s
    have hg_anti : AntitoneOn g (Ici s) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici s) ?_ ?_ ?_
      · exact (hChart.cont_τ.mono fun t ht => mem_Ici.mpr (by linarith [mem_Ici.mp ht])).add
          (((hlam_cont.mono fun t ht => mem_Ici.mpr (by linarith [mem_Ici.mp ht])).pow 2).div_const a_s)
      · intro t ht; rw [interior_Ici] at ht
        have hts : s < t := mem_Ioi.mp ht
        have hdτ := (hChart.deriv_τ t (by linarith)).congr_deriv (chartState_lam_sq ρ (y.state t)).symm
        have hdl := ((haeff_all t (by linarith)).1.pow 2).div_const a_s
        exact (hdτ.fun_add hdl).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ici] at ht
        have hts : s < t := mem_Ioi.mp ht
        have hdτ := (hChart.deriv_τ t (by linarith)).congr_deriv (chartState_lam_sq ρ (y.state t)).symm
        have hdl := ((haeff_all t (by linarith)).1.pow 2).div_const a_s
        have hdg : HasDerivAt g (((y.state t).lam ρ) ^ 2 +
            2 * ((y.state t).lam ρ) ^ (2 - 1) * (-(y.aEff ν t * (y.state t).lam ρ)) / a_s) t :=
          hdτ.fun_add hdl
        rw [hdg.deriv]
        have hβ_st : y.β s ≤ y.β t :=
          hChart.strictMonoOn_beta.monotoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hts.le
        have ha_mono : a_s ≤ refA ν (y.β t) :=
          hMonoA ν hν (hβmA.trans (hβ_mono s (by linarith))) (hβmA.trans (hβ_mono t (by linarith))) hβ_st
        have haeff_ge : a_s / 2 ≤ y.aEff ν t := by
          linarith only [(haeff_all t (by linarith)).2.1, ha_mono]
        have hlam2 : 0 ≤ ((y.state t).lam ρ) ^ 2 := sq_nonneg _
        have hsimp : ((y.state t).lam ρ) ^ 2 +
            2 * ((y.state t).lam ρ) ^ (2 - 1) * (-(y.aEff ν t * (y.state t).lam ρ)) / a_s =
            ((y.state t).lam ρ) ^ 2 * (a_s - 2 * y.aEff ν t) / a_s := by
          norm_num; field_simp [ha_s_pos.ne']; ring
        rw [hsimp]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hlam2 (by linarith only [haeff_ge]))
          ha_s_pos.le
    have hτ_le_gs : ∀ t ≥ s, y.τ t ≤ g s := fun t ht => by
      have h1 : y.τ t ≤ g t := by dsimp only [g]; linarith [div_nonneg (sq_nonneg ((y.state t).lam ρ)) ha_s_pos.le]
      exact h1.trans (hg_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht)
    have hinf_le : τinf ≤ g s :=
      le_of_tendsto hτlim (eventually_atTop.mpr ⟨s, hτ_le_gs⟩)
    dsimp only [g, a_s] at hinf_le
    linarith only [hinf_le]

/-! ### 2. Matching time `s_r(X)` and Part III profile scalings -/

/-- **Matching time `s_r(X)`** for any fixed `D > 0`: constructs `s_r : ℝ → ℝ` tending to `+∞`
as `X → 0, X ≠ 0`, with `|X| = D * (y.state (s_r X)).lam ρ` and
`B(s_r X) = log(1 / |X|^2) + 2 log D + 𝒲_h(s_r X)` eventually on `𝓝[≠] 0`. -/
theorem matching_time_exists {ρ : ℕ} {y : ChartTraj} {D s₁ : ℝ}
    (hD : 0 < D) (hs₁ : 1 ≤ s₁)
    (hlam_anti : StrictAntiOn (fun s => (y.state s).lam ρ) (Ici s₁))
    (hlam_cont : ContinuousOn (fun s => (y.state s).lam ρ) (Ici 0))
    (hlam_lim : Tendsto (fun s => (y.state s).lam ρ) atTop (𝓝 0)) :
    ∃ s_r : ℝ → ℝ,
      Tendsto s_r (𝓝[≠] 0) atTop ∧
      (∀ᶠ X in 𝓝[≠] 0, s₁ < s_r X) ∧
      (∀ᶠ X in 𝓝[≠] 0, |X| = D * (y.state (s_r X)).lam ρ) ∧
      (∀ᶠ X in 𝓝[≠] 0, (y.state (s_r X)).B ρ =
        Real.log (1 / |X| ^ 2) + 2 * Real.log D + (y.state (s_r X)).Wh) := by
  set r₀ : ℝ := D * (y.state s₁).lam ρ
  have hr₀ : 0 < r₀ := mul_pos hD (Real.exp_pos _)
  have hex : ∀ X : ℝ, 0 < |X| → |X| < r₀ → ∃ s > s₁, |X| = D * (y.state s).lam ρ := by
    intro X hX0 hXr
    have htarget : 0 < |X| / D := div_pos hX0 hD
    obtain ⟨S, hS⟩ := eventually_atTop.mp (hlam_lim.eventually (gt_mem_nhds htarget))
    set s₂ : ℝ := max S (s₁ + 1)
    have hs₁₂ : s₁ < s₂ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hlam2 : (y.state s₂).lam ρ < |X| / D := hS s₂ (le_max_left _ _)
    have hlam1 : |X| / D < (y.state s₁).lam ρ := (div_lt_iff₀' hD).mpr hXr
    have hcont_seg : ContinuousOn (fun s => (y.state s).lam ρ) (Icc s₁ s₂) :=
      hlam_cont.mono fun t ht => mem_Ici.mpr (by linarith [ht.1])
    obtain ⟨s, hs, hval⟩ := intermediate_value_Ioo' hs₁₂.le hcont_seg ⟨hlam2, hlam1⟩
    refine ⟨s, hs.1, ?_⟩
    dsimp only at hval
    rw [hval, mul_div_cancel₀ _ hD.ne']
  let s_r : ℝ → ℝ := fun X =>
    if h : 0 < |X| ∧ |X| < r₀ then Classical.choose (hex X h.1 h.2) else s₁
  have hsr_spec : ∀ X, 0 < |X| → |X| < r₀ → s₁ < s_r X ∧ |X| = D * (y.state (s_r X)).lam ρ := by
    intro X h1 h2
    have heq : s_r X = Classical.choose (hex X h1 h2) := by
      dsimp only [s_r]; split_ifs with h
      · rfl
      · exact absurd ⟨h1, h2⟩ h
    rw [heq]
    exact Classical.choose_spec (hex X h1 h2)
  have hnhds_r0 : ∀ᶠ X in 𝓝[≠] (0 : ℝ), 0 < |X| ∧ |X| < r₀ := by
    have h1 : ∀ᶠ X in 𝓝[≠] (0 : ℝ), |X| < r₀ := by
      have hball : Metric.ball (0 : ℝ) r₀ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hr₀
      filter_upwards [nhdsWithin_le_nhds hball] with X hX
      simpa [Metric.mem_ball, Real.dist_eq] using hX
    filter_upwards [self_mem_nhdsWithin, h1] with X hne hlt
    exact ⟨abs_pos.mpr hne, hlt⟩
  have hsr_tendsto : Tendsto s_r (𝓝[≠] 0) atTop := by
    rw [tendsto_atTop]
    intro M
    set M' : ℝ := max M s₁
    have hM'_ge : s₁ ≤ M' := le_max_right _ _
    set rM : ℝ := D * (y.state M').lam ρ
    have hrM : 0 < rM := mul_pos hD (Real.exp_pos _)
    have hball : Metric.ball (0 : ℝ) (min rM r₀) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (lt_min hrM hr₀)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hball] with X hne hX
    have hXabs : |X| < min rM r₀ := by simpa [Metric.mem_ball, Real.dist_eq] using hX
    obtain ⟨hsr_gt, hsr_eq⟩ := hsr_spec X (abs_pos.mpr hne) (hXabs.trans_le (min_le_right _ _))
    have hlam_lt : (y.state (s_r X)).lam ρ < (y.state M').lam ρ := by
      have h1 : D * (y.state (s_r X)).lam ρ < D * (y.state M').lam ρ := by
        rw [← hsr_eq]; exact hXabs.trans_le (min_le_left _ _)
      exact lt_of_mul_lt_mul_left h1 hD.le
    by_contra hlt
    push Not at hlt
    have hle_M' : s_r X ≤ M' := hlt.le.trans (le_max_left _ _)
    have hge := hlam_anti.antitoneOn (mem_Ici.mpr hsr_gt.le) (mem_Ici.mpr hM'_ge) hle_M'
    linarith only [hlam_lt, hge]
  refine ⟨s_r, hsr_tendsto, ?_, ?_, ?_⟩
  · filter_upwards [hnhds_r0] with X hX; exact (hsr_spec X hX.1 hX.2).1
  · filter_upwards [hnhds_r0] with X hX; exact (hsr_spec X hX.1 hX.2).2
  · filter_upwards [hnhds_r0] with X hX
    obtain ⟨_, hXeq⟩ := hsr_spec X hX.1 hX.2
    have hsq : |X| ^ 2 = D ^ 2 * Real.exp ((y.state (s_r X)).Wh - (y.state (s_r X)).B ρ) := by
      rw [hXeq, mul_pow, chartState_lam_sq]
      unfold ChartState.A ChartState.Wh
      rw [← Real.exp_add]; congr 2; ring
    have hlog := congr_arg Real.log hsq
    simp only [Real.log_mul (pow_ne_zero 2 hD.ne') (Real.exp_pos _).ne', Real.log_exp,
      Real.log_pow, Nat.cast_ofNat] at hlog
    have hinv : Real.log (1 / |X| ^ 2) = -(2 * Real.log |X|) := by
      rw [one_div, Real.log_inv, Real.log_pow]; push_cast; rfl
    linarith only [hlog, hinv]

/-- **Part III profile scalings along `s_r`**: proves bracket boundedness, `B_r / U → 1`,
`P_r / (β_r a_r) → 1`, and `a_r / ((2/p) log B_r) → 1`. -/
theorem profile_scalings_along_sr {ν : ℝ} {ρ : ℕ} {Kinf D : ℝ} {y : ChartTraj} {s_r : ℝ → ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hρ : 2 ≤ ρ)
    (hKinf : 0 < Kinf) (hKlim : Tendsto y.K atTop (𝓝 Kinf))
    (hChart : ChartTrajectory ρ 0 y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν)
      (fun s => (y.state s).mu ν) y.τ (y.K 0) 1)
    (hh_bd : ∀ s ≥ 0, |y.h s| ≤ 1 / 4)
    (hsr_lim : Tendsto s_r (𝓝[≠] 0) atTop)
    (hB_eq : ∀ᶠ X in 𝓝[≠] 0, (y.state (s_r X)).B ρ =
      Real.log (1 / |X| ^ 2) + 2 * Real.log D + (y.state (s_r X)).Wh) :
    (∃ Cbr : ℝ, ∀ᶠ X in 𝓝[≠] 0, |2 * Real.log (refP ν (y.β (s_r X))) - (y.state (s_r X)).Wh| ≤ Cbr) ∧
    Tendsto (fun X => (y.state (s_r X)).B ρ / Real.log (1 / |X| ^ 2)) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun X => refP ν (y.β (s_r X)) / (y.β (s_r X) * refA ν (y.β (s_r X)))) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun X => refA ν (y.β (s_r X)) / (2 / pExp ρ * Real.log ((y.state (s_r X)).B ρ)))
      (𝓝[≠] 0) (𝓝 1) := by
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hp0 : 0 < pExp ρ := by linarith
  have hβ_lim : Tendsto (fun X => y.β (s_r X)) (𝓝[≠] 0) atTop := hChart.tendsto_beta.comp hsr_lim
  have hK_lim : Tendsto (fun X => y.K (s_r X)) (𝓝[≠] 0) (𝓝 Kinf) := hKlim.comp hsr_lim
  obtain ⟨_, β_st, _, _, hSt⟩ := static_profile_scales
  -- (1) Bracket boundedness `|2 log P - Wh| ≤ 6`
  have hbr : ∃ Cbr : ℝ, ∀ᶠ X in 𝓝[≠] 0,
      |2 * Real.log (refP ν (y.β (s_r X))) - (y.state (s_r X)).Wh| ≤ Cbr := by
    refine ⟨6, ?_⟩
    filter_upwards [hβ_lim.eventually (eventually_ge_atTop β_st),
      hsr_lim.eventually (eventually_ge_atTop (0 : ℝ))] with X hβ hs0
    have h1 := (hSt (y.β (s_r X)) hβ ν hν).2.2.2.2.2.2.2.2.1
    have h2 := hh_bd (s_r X) hs0
    unfold ChartState.Wh
    dsimp only [ChartTraj.state]
    have htri := abs_sub (2 * Real.log (refP ν (y.β (s_r X))) - calW (y.β (s_r X))) (2 * y.h (s_r X))
    have hrew : 2 * Real.log (refP ν (y.β (s_r X))) - (calW (y.β (s_r X)) + 2 * y.h (s_r X)) =
        (2 * Real.log (refP ν (y.β (s_r X))) - calW (y.β (s_r X))) - 2 * y.h (s_r X) := by ring
    rw [abs_mul, abs_two] at htri
    rw [hrew]
    linarith only [htri, h1, h2]
  -- (2) `B_r / U → 1` (since `B_r → ∞` and `Wh / B_r → 0` ⇒ `U / B_r → 1` ⇒ `B_r / U → 1`)
  have hB_lim : Tendsto (fun X => (y.state (s_r X)).B ρ) (𝓝[≠] 0) atTop := by
    have hratio : Tendsto (fun X => y.β (s_r X) / ((ρ : ℝ) * y.K (s_r X))) (𝓝[≠] 0) atTop := by
      have hK_bd : ∀ᶠ X in 𝓝[≠] 0, y.K (s_r X) ≤ 2 * Kinf :=
        hK_lim.eventually (Iic_mem_nhds (by linarith))
      have hK_pos : ∀ᶠ X in 𝓝[≠] 0, 0 < y.K (s_r X) :=
        hK_lim.eventually (Ioi_mem_nhds hKinf)
      refine tendsto_atTop_mono' (𝓝[≠] 0) ?_ (hβ_lim.atTop_div_const (by positivity : (0 : ℝ) < (ρ : ℝ) * (2 * Kinf)))
      filter_upwards [hK_bd, hK_pos, hβ_lim.eventually (eventually_gt_atTop (0 : ℝ))] with X hKu hKp hβp
      exact div_le_div_of_nonneg_left hβp.le (mul_pos hρ0 hKp) (mul_le_mul_of_nonneg_left hKu hρ0.le)
    exact (tendsto_rpow_atTop hp0).comp hratio
  have hWh_over_B : Tendsto (fun X => (y.state (s_r X)).Wh / (y.state (s_r X)).B ρ) (𝓝[≠] 0) (𝓝 0) := by
    have hK_bd : ∀ᶠ X in 𝓝[≠] 0, y.K (s_r X) ≤ 2 * Kinf := hK_lim.eventually (Iic_mem_nhds (by linarith))
    have hK_pos : ∀ᶠ X in 𝓝[≠] 0, 0 < y.K (s_r X) := hK_lim.eventually (Ioi_mem_nhds hKinf)
    have hdom : Tendsto (fun β : ℝ =>
        (5 + 4 * Real.log β) / (β / ((ρ : ℝ) * (2 * Kinf))) ^ pExp ρ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun β : ℝ => 5 / (β / ((ρ : ℝ) * (2 * Kinf))) ^ pExp ρ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hp0).comp
          (tendsto_id.atTop_div_const (by positivity)))
      have h2 : Tendsto (fun β : ℝ => 4 * Real.log β / (β / ((ρ : ℝ) * (2 * Kinf))) ^ pExp ρ) atTop (𝓝 0) := by
        have hlin := ((PosPoly.linear 1 4 one_pos (by norm_num)).tendsto_eval_three_log_mul_rpow_neg hp0).const_mul
          (((ρ : ℝ) * (2 * Kinf)) ^ pExp ρ)
        rw [mul_zero] at hlin
        refine squeeze_zero' ?_ ?_ hlin
        · filter_upwards [eventually_gt_atTop (1 : ℝ)] with β hβ
          exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hβ.le))
            (Real.rpow_nonneg (div_nonneg (by linarith) (by positivity)) _)
        · filter_upwards [eventually_gt_atTop (1 : ℝ)] with β hβ
          have hβ0 : 0 < β := by linarith
          have hlog0 : 0 ≤ Real.log β := Real.log_nonneg hβ.le
          rw [Real.div_rpow hβ0.le (by positivity), div_div_eq_mul_div, PosPoly.eval_linear,
            Real.rpow_neg hβ0.le, ← div_eq_mul_inv]
          have hle : 4 * Real.log β ≤ 1 + 4 * (3 * Real.log β) := by linarith
          have hmul : 4 * Real.log β * ((ρ : ℝ) * (2 * Kinf)) ^ pExp ρ ≤
              ((ρ : ℝ) * (2 * Kinf)) ^ pExp ρ * (1 + 4 * (3 * Real.log β)) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by positivity) _)
          have hdiv := div_le_div_of_nonneg_right hmul (Real.rpow_nonneg hβ0.le (pExp ρ))
          simpa [mul_div_assoc] using hdiv
      simpa only [add_zero] using (h1.add h2).congr fun β => by ring
    refine squeeze_zero_norm' ?_ (hdom.comp hβ_lim)
    filter_upwards [hK_bd, hK_pos, hβ_lim.eventually (eventually_ge_atTop (10 : ℝ)),
      hsr_lim.eventually (eventually_ge_atTop (0 : ℝ))] with X hKu hKp hβ10 hs0
    have hβ0 : 0 < y.β (s_r X) := by linarith
    have hB0 : 0 < (y.state (s_r X)).B ρ := hChart.B_pos hs0
    have hB_ge : (y.β (s_r X) / ((ρ : ℝ) * (2 * Kinf))) ^ pExp ρ ≤ (y.state (s_r X)).B ρ := by
      unfold ChartState.B chartB
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left hβ0.le (mul_pos hρ0 hKp) (mul_le_mul_of_nonneg_left hKu hρ0.le))
        hp0.le
    have hWh_abs : |(y.state (s_r X)).Wh| ≤ 5 + 4 * Real.log (y.β (s_r X)) := by
      change |2 * Real.log (y.β (s_r X)) + 2 * Real.log (Real.log (y.β (s_r X))) + 2 * y.h (s_r X)| ≤
        5 + 4 * Real.log (y.β (s_r X))
      have hlog1 : 1 ≤ Real.log (y.β (s_r X)) := by
        have := Real.log_le_log (Real.exp_pos 1)
          (Real.exp_one_lt_d9.le.trans (by linarith : (2.7182818286 : ℝ) ≤ y.β (s_r X)))
        rwa [Real.log_exp] at this
      have hll_nn : 0 ≤ Real.log (Real.log (y.β (s_r X))) := Real.log_nonneg hlog1
      have hll_le : Real.log (Real.log (y.β (s_r X))) ≤ Real.log (y.β (s_r X)) :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hh := hh_bd (s_r X) hs0
      rw [abs_le]; constructor <;> linarith only [(abs_le.mp hh).1, (abs_le.mp hh).2, hlog1, hll_nn, hll_le]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hB0]
    exact (div_le_div_of_nonneg_right hWh_abs hB0.le).trans
      (div_le_div_of_nonneg_left (by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ y.β (s_r X)); linarith)
        (Real.rpow_pos_of_pos (by positivity) _) hB_ge)
  have hUB : Tendsto (fun X => Real.log (1 / |X| ^ 2) / (y.state (s_r X)).B ρ) (𝓝[≠] 0) (𝓝 1) := by
    have h1 : Tendsto (fun X => 1 - (2 * Real.log D) / (y.state (s_r X)).B ρ -
        (y.state (s_r X)).Wh / (y.state (s_r X)).B ρ) (𝓝[≠] 0) (𝓝 (1 - 0 - 0)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hB_lim)).sub hWh_over_B
    rw [sub_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hB_eq, hB_lim.eventually (eventually_gt_atTop (0 : ℝ))] with X hBeq hB0
    have hU : Real.log (1 / |X| ^ 2) = (y.state (s_r X)).B ρ - 2 * Real.log D - (y.state (s_r X)).Wh := by
      linarith only [hBeq]
    rw [hU]; field_simp [hB0.ne']
  have hBU : Tendsto (fun X => (y.state (s_r X)).B ρ / Real.log (1 / |X| ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
    have hinv := hUB.inv₀ one_ne_zero
    rw [inv_one] at hinv
    exact hinv.congr fun X => by rw [inv_div]
  -- (3) `P_r / (β_r a_r) → 1`
  have hP_lim : Tendsto (fun X => refP ν (y.β (s_r X)) / (y.β (s_r X) * refA ν (y.β (s_r X)))) (𝓝[≠] 0) (𝓝 1) :=
    (tendsto_refP_div_beta_a hν).comp hβ_lim
  -- (4) `a_r / ((2/p) log B_r) → 1`
  have ha_lim : Tendsto (fun X => refA ν (y.β (s_r X)) / (2 / pExp ρ * Real.log ((y.state (s_r X)).B ρ)))
      (𝓝[≠] 0) (𝓝 1) := by
    have ha_2log : Tendsto (fun X => refA ν (y.β (s_r X)) / (2 * Real.log (y.β (s_r X)))) (𝓝[≠] 0) (𝓝 1) :=
      (tendsto_refA_div_two_log hν).comp hβ_lim
    have hlogB_over_logβ : Tendsto (fun X => (2 / pExp ρ * Real.log ((y.state (s_r X)).B ρ)) /
        (2 * Real.log (y.β (s_r X)))) (𝓝[≠] 0) (𝓝 1) := by
      have hKlog : Tendsto (fun X => Real.log ((ρ : ℝ) * y.K (s_r X)) / Real.log (y.β (s_r X))) (𝓝[≠] 0) (𝓝 0) := by
        have h1 : Tendsto (fun X => Real.log ((ρ : ℝ) * y.K (s_r X))) (𝓝[≠] 0) (𝓝 (Real.log ((ρ : ℝ) * Kinf))) :=
          (Real.continuousAt_log (mul_pos hρ0 hKinf).ne').tendsto.comp (hK_lim.const_mul (ρ : ℝ))
        exact h1.div_atTop (Real.tendsto_log_atTop.comp hβ_lim)
      have h2 : Tendsto (fun X => 1 - Real.log ((ρ : ℝ) * y.K (s_r X)) / Real.log (y.β (s_r X))) (𝓝[≠] 0) (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hKlog
      rw [sub_zero] at h2
      refine h2.congr' ?_
      filter_upwards [hβ_lim.eventually (eventually_gt_atTop (1 : ℝ)),
        hK_lim.eventually (Ioi_mem_nhds hKinf)] with X hβ1 hKp
      have hβ0 : 0 < y.β (s_r X) := by linarith
      have hlogβ0 : 0 < Real.log (y.β (s_r X)) := Real.log_pos hβ1
      have hlogB : Real.log ((y.state (s_r X)).B ρ) =
          pExp ρ * (Real.log (y.β (s_r X)) - Real.log ((ρ : ℝ) * y.K (s_r X))) := by
        unfold ChartState.B chartB
        dsimp only [ChartTraj.state]
        rw [Real.log_rpow (div_pos hβ0 (mul_pos hρ0 hKp)), Real.log_div hβ0.ne' (mul_pos hρ0 hKp).ne']
      rw [hlogB]
      field_simp [hp0.ne', hlogβ0.ne']
    have hdiv := ha_2log.div hlogB_over_logβ one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hβ_lim.eventually (eventually_gt_atTop (1 : ℝ)),
      hB_lim.eventually (eventually_gt_atTop (1 : ℝ))] with X hβ1 hB1
    have hlogβ0 : Real.log (y.β (s_r X)) ≠ 0 := (Real.log_pos hβ1).ne'
    have hlogB0 : Real.log ((y.state (s_r X)).B ρ) ≠ 0 := (Real.log_pos hB1).ne'
    dsimp only [Pi.div_apply]
    field_simp [hlogβ0, hlogB0, hp0.ne']
  exact ⟨hbr, hBU, hP_lim, ha_lim⟩

/-! ### 3. Local fuel mass budget via twice-integrated-by-parts smooth cutoff -/

/-- Universal second-derivative bound for `physCutoff 1`. -/
lemma physCutoff_one_second_deriv_bound :
    ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ z : ℝ, |deriv (deriv (physCutoff 1)) z| ≤ Cφ := by
  have hsm : ContDiff ℝ ∞ (physCutoff 1) := (isPhysCutoff_physCutoff one_pos).1
  have hc2 : Continuous (deriv (deriv (physCutoff 1))) :=
    (contDiff_infty_iff_deriv.mp hsm).2.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc (a := (-2 : ℝ)) (b := 2) |>.exists_bound_of_continuousOn hc2.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : |z| ≤ 2
  · have h1 : |deriv (deriv (physCutoff 1)) z| ≤ M := by
      simpa [Real.norm_eq_abs] using hM z (abs_le.mp hz)
    exact h1.trans (le_max_left _ _)
  · push Not at hz
    have hev : physCutoff 1 =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {w : ℝ | 2 < |w|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact (isPhysCutoff_physCutoff one_pos).2.2.2.2 w (by linarith)
    have hd1 : deriv (physCutoff 1) =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      (hev.eventuallyEq_nhds).mono fun w hw => by rw [hw.deriv_eq, deriv_const]
    rw [hd1.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _

/-- Helper: if `g : ℝ × ℝ → ℝ` is continuous on the compact rectangle `Icc s₀ s₁ ×ˢ Icc a b`
(`a ≤ b`), then `σ ↦ ∫ Y in a..b, g (σ, Y)` is continuous on `Icc s₀ s₁`. -/
lemma continuousOn_intervalIntegral_of_continuousOn {s₀ s₁ a b : ℝ} {g : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (_hs : s₀ ≤ s₁)
    (hg : ContinuousOn (Function.uncurry g) (Icc s₀ s₁ ×ˢ Icc a b)) :
    ContinuousOn (fun σ => ∫ Y in a..b, g σ Y) (Icc s₀ s₁) := by
  have heq : (fun σ => ∫ Y in a..b, g σ Y) = fun σ => ∫ Y in Ioc a b, g σ Y :=
    funext fun σ => intervalIntegral.integral_of_le hab
  rw [heq]
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  refine continuousOn_of_dominated (bound := fun _ => M) ?_ ?_
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
  · intro σ hσ
    have hslice : ContinuousOn (g σ) (Icc a b) :=
      hg.comp (continuous_const.prodMk continuous_id).continuousOn fun Y hY => ⟨hσ, hY⟩
    exact (hslice.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro σ hσ
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with Y hY
    exact hM (σ, Y) ⟨hσ, Ioc_subset_Icc_self hY⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with Y hY
    exact hg.comp (continuous_id.prodMk continuous_const).continuousOn fun σ hσ =>
      ⟨hσ, Ioc_subset_Icc_self hY⟩

set_option maxHeartbeats 1200000 in
/-- **Local fuel mass budget** (testing `F_τ = ν F_{XX} - S` against `φ(Y) = physCutoff 1 ((Y - X)/d)`
on `[X - 3d, X + 3d]` and integrating by parts twice):
for all `0 < τ_r < τinf`, `X : ℝ`, `d > 0`, and global fuel cap `0 ≤ F ≤ Fs`:
`∫ p in Ioo τ_r τinf ×ˢ Icc (X - d) (X + d), S p.1 p.2 ≤ 6 * Fs * (d + Cφ * ν * (τinf - τ_r) / d)`. -/
theorem local_fuel_mass_budget :
    ∃ Cφ : ℝ, 0 ≤ Cφ ∧
      ∀ {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τinf Fs : ℝ} {y : ChartTraj},
        0 < ν → IsAdmissibleDatum F₀ → 0 < τinf → 0 ≤ Fs → Tendsto y.τ atTop (𝓝 τinf) →
        (∀ s > 0, ChartCtx ν ρ F₀ T₀ (y.τ (s + 1)) F T y 0 s) →
        (∀ τ ∈ Ico 0 τinf, ∀ Z, 0 ≤ F τ Z ∧ F τ Z ≤ Fs) →
        ∀ {τ_r : ℝ}, 0 < τ_r → τ_r < τinf → ∀ (X d : ℝ), 0 < d →
          ∫ p in Ioo τ_r τinf ×ˢ Icc (X - d) (X + d), F p.1 p.2 * expPow ρ (T p.1 p.2) ≤
            6 * Fs * (d + Cφ * ν * (τinf - τ_r) / d) := by
  obtain ⟨Cφ, hCφ_nn, hCφ_bd⟩ := physCutoff_one_second_deriv_bound
  refine ⟨Cφ, hCφ_nn, ?_⟩
  intro ν ρ F₀ T₀ F T τinf Fs y hν0 hF₀ hτinf_pos hFs_nn hτlim hCtx hF_cap τ_r hτr_pos hτr_lt X d hd
  let src : ℝ → ℝ → ℝ := fun σ Y => F σ Y * expPow ρ (T σ Y)
  have hsrc_int : IntegrableOn (fun p : ℝ × ℝ => src p.1 p.2) (Ioo 0 τinf ×ˢ univ) :=
    source_integrableOn hν0 hF₀ hτinf_pos hτlim hCtx
  have hsrc_cont := source_continuousOn hτlim hCtx
  have hsrc_nn : ∀ σ ∈ Ioo 0 τinf, ∀ Y, 0 ≤ src σ Y := fun σ hσ Y =>
    mul_nonneg (hF_cap σ ⟨hσ.1.le, hσ.2⟩ Y).1 (expPow_pos ρ _).le
  -- Scaled smooth cutoff `φ(Y) = physCutoff 1 ((Y - X) / d)` supported in `[X - 2d, X + 2d]`
  let ψ := physCutoff 1
  have hψ_sm : ContDiff ℝ ∞ ψ := (isPhysCutoff_physCutoff one_pos).1
  let φ : ℝ → ℝ := fun Y => ψ ((Y - X) / d)
  let φ' : ℝ → ℝ := fun Y => deriv ψ ((Y - X) / d) / d
  let φ'' : ℝ → ℝ := fun Y => deriv (deriv ψ) ((Y - X) / d) / d ^ 2
  have hφ_d1 : ∀ Y, HasDerivAt φ (φ' Y) Y := fun Y => by
    have hlin : HasDerivAt (fun Z => (Z - X) / d) (1 / d) Y := by
      simpa using ((hasDerivAt_id' Y).sub_const X).div_const d
    have hcomp := ((hψ_sm.differentiable (by simp) _).hasDerivAt).comp Y hlin
    exact hcomp.congr_deriv (by dsimp only [φ']; ring)
  have hφ_d2 : ∀ Y, HasDerivAt φ' (φ'' Y) Y := fun Y => by
    have hlin : HasDerivAt (fun Z => (Z - X) / d) (1 / d) Y := by
      simpa using ((hasDerivAt_id' Y).sub_const X).div_const d
    have hdψ_sm : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ_sm).2
    have hcomp := (((hdψ_sm.differentiable (by simp) _).hasDerivAt).comp Y hlin).div_const d
    exact hcomp.congr_deriv (by dsimp only [φ'']; ring)
  have hφ_cont : Continuous φ := hψ_sm.continuous.comp ((continuous_id.sub continuous_const).div_const d)
  have hφ'_cont : Continuous φ' :=
    ((hψ_sm.continuous_deriv (by simp)).comp ((continuous_id.sub continuous_const).div_const d)).div_const d
  have hφ''_cont : Continuous φ'' :=
    (((contDiff_infty_iff_deriv.mp hψ_sm).2.continuous_deriv (by simp)).comp
      ((continuous_id.sub continuous_const).div_const d)).div_const (d ^ 2)
  have hφ_bounds : ∀ Y, 0 ≤ φ Y ∧ φ Y ≤ 1 := fun Y => (isPhysCutoff_physCutoff one_pos).2.2.1 _
  have hφ_one : ∀ Y ∈ Icc (X - d) (X + d), φ Y = 1 := fun Y hY => by
    apply (isPhysCutoff_physCutoff one_pos).2.2.2.1
    rw [abs_div, abs_of_pos hd, div_le_one hd, abs_le]
    exact ⟨by linarith [hY.1], by linarith [hY.2]⟩
  have hφ_zero_bdry : φ (X - 3 * d) = 0 ∧ φ (X + 3 * d) = 0 ∧
      φ' (X - 3 * d) = 0 ∧ φ' (X + 3 * d) = 0 := by
    have hz : ∀ z : ℝ, 2 < |z| → ψ z = 0 ∧ deriv ψ z = 0 := fun z hz => by
      have hopen : IsOpen {w : ℝ | 2 < |w|} := isOpen_lt continuous_const continuous_abs
      have hev : ψ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        exact (isPhysCutoff_physCutoff one_pos).2.2.2.2 w (by linarith)
      exact ⟨hev.self_of_nhds, by rw [hev.deriv_eq, deriv_const]⟩
    have hm : ((X - 3 * d) - X) / d = -3 := by field_simp [hd.ne']; ring
    have hp : ((X + 3 * d) - X) / d = 3 := by field_simp [hd.ne']; ring
    have hzm := hz (-3) (by norm_num)
    have hzp := hz 3 (by norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [φ, φ', hm, hp, hzm.1, hzm.2, hzp.1, hzp.2, zero_div]
  have hφ''_bd : ∀ Y, |φ'' Y| ≤ Cφ / d ^ 2 := fun Y => by
    dsimp only [φ'']
    rw [abs_div, abs_of_pos (pow_pos hd 2)]
    exact div_le_div_of_nonneg_right (hCφ_bd _) (sq_nonneg d)
  -- Step 1: For ANY `t ∈ Ioo τ_r τinf`, prove the bound on `Ioo τ_r t ×ˢ Icc (X - d) (X + d)`!
  have hsub_t : ∀ t ∈ Ioo τ_r τinf,
      ∫ p in Ioo τ_r t ×ˢ Icc (X - d) (X + d), src p.1 p.2 ≤
        6 * Fs * (d + Cφ * ν * (τinf - τ_r) / d) := by
    intro t ht
    obtain ⟨St, hSt⟩ := eventually_atTop.mp (hτlim.eventually (lt_mem_nhds ht.2))
    have hctx := hCtx (max St 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
    have ht_lt : t < y.τ (max St 1 + 1) := hSt _ (le_trans (le_max_left _ _) (by linarith))
    have hsol := hctx.sol
    set a_X : ℝ := X - 3 * d
    set b_X : ℝ := X + 3 * d
    have hab : a_X ≤ b_X := by dsimp only [a_X, b_X]; linarith
    -- Define `M(σ) := ∫ Y in a_X..b_X, φ Y * F σ Y`
    let M : ℝ → ℝ := fun σ => ∫ Y in a_X..b_X, φ Y * F σ Y
    -- Derivative `M'(σ) = ∫ Y in a_X..b_X, φ Y * dTime F σ Y` on `Icc τ_r t` via Leibniz rule!
    have hM_deriv : ∀ σ ∈ Icc τ_r t,
        HasDerivAt M (∫ Y in a_X..b_X, φ Y * dTime F σ Y) σ := by
      intro σ hσ
      have hσ_open : σ ∈ Ioo 0 (y.τ (max St 1 + 1)) := ⟨hτr_pos.trans_le hσ.1, hσ.2.trans_lt ht_lt⟩
      -- Choose `ε > 0` so `[σ - ε, σ + ε] ⊆ Ioo 0 (y.τ (max St 1 + 1))`
      set ε : ℝ := min (σ / 2) ((y.τ (max St 1 + 1) - σ) / 2)
      have hε : 0 < ε := lt_min (by linarith [hσ_open.1]) (by linarith [hσ_open.2])
      have hcomp_rect : IsCompact (Icc (σ - ε) (σ + ε) ×ˢ Icc a_X b_X) := isCompact_Icc.prod isCompact_Icc
      have hrect_sub : Icc (σ - ε) (σ + ε) ×ˢ Icc a_X b_X ⊆ Ioo 0 (y.τ (max St 1 + 1)) ×ˢ univ :=
        prod_mono (fun r hr => ⟨by linarith [hr.1, min_le_left (σ / 2) ((y.τ (max St 1 + 1) - σ) / 2)],
          by linarith [hr.2, min_le_right (σ / 2) ((y.τ (max St 1 + 1) - σ) / 2)]⟩) (subset_univ _)
      obtain ⟨Md, hMd⟩ := hcomp_rect.exists_bound_of_continuousOn (hsol.contDeriv_F.1.mono hrect_sub)
      have hMd0 : 0 ≤ Md := le_trans (norm_nonneg _) (hMd (σ, a_X) ⟨⟨by linarith, by linarith⟩, left_mem_Icc.mpr hab⟩)
      have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume) (Metric.ball_mem_nhds σ hε)
        (F := fun r Y => φ Y * F r Y) (F' := fun r Y => φ Y * dTime F r Y)
        (a := a_X) (b := b_X) (x₀ := σ) (bound := fun _ => Md)
        (by
          filter_upwards [Metric.ball_mem_nhds σ hε] with r hr
          have hr_mem : r ∈ Icc (σ - ε) (σ + ε) := by
            have := abs_le.mp (le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hr))
            exact ⟨by linarith, by linarith⟩
          have hr_open : r ∈ Ioo 0 (y.τ (max St 1 + 1)) :=
            (hrect_sub (⟨hr_mem, left_mem_Icc.mpr hab⟩ : (r, a_X) ∈ Icc (σ - ε) (σ + ε) ×ˢ Icc a_X b_X)).1
          have hFr : Continuous (F r) := hsol.cont_F.comp_continuous (continuous_const.prodMk continuous_id)
            fun Y => ⟨⟨hr_open.1.le, hr_open.2⟩, mem_univ Y⟩
          exact (hφ_cont.mul hFr).aestronglyMeasurable)
        (by
          have hFσ : Continuous (F σ) := hsol.cont_F.comp_continuous (continuous_const.prodMk continuous_id)
            fun Y => ⟨⟨hσ_open.1.le, hσ_open.2⟩, mem_univ Y⟩
          exact (hφ_cont.mul hFσ).intervalIntegrable a_X b_X)
        (by
          have hdσ : Continuous (dTime F σ) :=
            hsol.contDeriv_F.1.comp_continuous (continuous_const.prodMk continuous_id)
              fun Y => ⟨hσ_open, mem_univ Y⟩
          exact (hφ_cont.mul hdσ).aestronglyMeasurable)
        (Eventually.of_forall fun Y hY r hr => by
          have hr_mem : r ∈ Icc (σ - ε) (σ + ε) := by
            have := abs_le.mp (le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hr))
            exact ⟨by linarith, by linarith⟩
          have hY_mem : Y ∈ Icc a_X b_X := by
            rw [uIoc_of_le hab] at hY; exact Ioc_subset_Icc_self hY
          have h1 : ‖dTime F r Y‖ ≤ Md := hMd (r, Y) ⟨hr_mem, hY_mem⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_bounds Y).1]
          rw [Real.norm_eq_abs] at h1
          have hφ1 := (hφ_bounds Y).2
          nlinarith only [h1, hφ1, abs_nonneg (dTime F r Y)])
        intervalIntegrable_const
        (Eventually.of_forall fun Y _ r hr => by
          have hr_mem : r ∈ Icc (σ - ε) (σ + ε) := by
            have := abs_le.mp (le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hr))
            exact ⟨by linarith, by linarith⟩
          have hr_open : r ∈ Ioo 0 (y.τ (max St 1 + 1)) :=
            (hrect_sub (⟨hr_mem, left_mem_Icc.mpr hab⟩ : (r, a_X) ∈ Icc (σ - ε) (σ + ε) ×ˢ Icc a_X b_X)).1
          exact (hsol.diffTime_F r hr_open Y).hasDerivAt.const_mul (φ Y))
      exact hleib.2
    -- Wait: let's write the 5 Leibniz conditions cleanly right here using `filter_upwards`!
    -- Identity via fuel PDE + IBP twice for every `σ ∈ Icc τ_r t`:
    have hIBP : ∀ σ ∈ Icc τ_r t,
        (∫ Y in a_X..b_X, φ Y * dTime F σ Y) =
          ν * (∫ Y in a_X..b_X, φ'' Y * F σ Y) - ∫ Y in a_X..b_X, φ Y * src σ Y := by
      intro σ hσ
      have hσ_open : σ ∈ Ioo 0 (y.τ (max St 1 + 1)) := ⟨hτr_pos.trans_le hσ.1, hσ.2.trans_lt ht_lt⟩
      have hFsp := hsol.contDiffSpace_F σ hσ_open
      have hF_c : Continuous (F σ) := hFsp.continuous
      have hF'_cd : ContDiff ℝ 1 (deriv (F σ)) := ((contDiff_succ_iff_deriv (n := 1)).mp hFsp).2.2
      have hF'_c : Continuous (deriv (F σ)) := hF'_cd.continuous
      have hF''_c : Continuous (deriv (deriv (F σ))) := hF'_cd.continuous_deriv (by simp)
      have hsrc_c : Continuous (src σ) := by
        have hTσ : Continuous (T σ) := hsol.cont_T.comp_continuous (continuous_const.prodMk continuous_id)
          fun Y => ⟨⟨hσ_open.1.le, hσ_open.2⟩, mem_univ Y⟩
        exact hF_c.mul ((Real.continuous_exp.comp (continuous_pow ρ)).comp hTσ)
      have hpde : ∀ Y ∈ uIcc a_X b_X, φ Y * dTime F σ Y = ν * (φ Y * deriv (deriv (F σ)) Y) - φ Y * src σ Y := by
        intro Y _
        have h1 := hsol.pde_F σ hσ_open Y
        unfold dSpace2 at h1; dsimp only [src]; rw [h1]; ring
      have hi1 : IntervalIntegrable (fun Y => ν * (φ Y * deriv (deriv (F σ)) Y)) volume a_X b_X :=
        (continuous_const.mul (hφ_cont.mul hF''_c)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun Y => φ Y * src σ Y) volume a_X b_X :=
        (hφ_cont.mul hsrc_c).intervalIntegrable _ _
      rw [intervalIntegral.integral_congr hpde, intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul]
      congr 2
      -- First IBP: `∫ φ * F'' = [φ * F'] - ∫ φ' * F' = -∫ φ' * F'`
      have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := φ) (v := deriv (F σ)) (u' := φ') (v' := deriv (deriv (F σ))) (a := a_X) (b := b_X)
        (fun Y _ => hφ_d1 Y)
        (fun Y _ => (hF'_cd.differentiable (by simp) Y).hasDerivAt)
        (hφ'_cont.intervalIntegrable _ _) (hF''_c.intervalIntegrable _ _)
      rw [hφ_zero_bdry.1, hφ_zero_bdry.2.1, zero_mul, zero_mul, sub_self, zero_sub] at hibp1
      -- Second IBP: `∫ φ' * F' = [φ' * F] - ∫ φ'' * F = -∫ φ'' * F`
      have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := φ') (v := F σ) (u' := φ'') (v' := deriv (F σ)) (a := a_X) (b := b_X)
        (fun Y _ => hφ_d2 Y)
        (fun Y _ => (hFsp.differentiable (by simp) Y).hasDerivAt)
        (hφ''_cont.intervalIntegrable _ _) (hF'_c.intervalIntegrable _ _)
      rw [hφ_zero_bdry.2.2.1, hφ_zero_bdry.2.2.2, zero_mul, zero_mul, sub_self, zero_sub] at hibp2
      linarith only [hibp1, hibp2]
    -- Integrate `M'(σ)` from `τ_r` to `t` via FTC!
    have hM'_cont : ContinuousOn (fun σ => ∫ Y in a_X..b_X, φ Y * dTime F σ Y) (Icc τ_r t) := by
      have hsub_o : Icc τ_r t ×ˢ Icc a_X b_X ⊆ Ioo 0 (y.τ (max St 1 + 1)) ×ˢ univ :=
        prod_mono (fun σ hσ => ⟨hτr_pos.trans_le hσ.1, hσ.2.trans_lt ht_lt⟩) (subset_univ _)
      have hc : ContinuousOn (fun p : ℝ × ℝ => φ p.2 * dTime F p.1 p.2) (Icc τ_r t ×ˢ Icc a_X b_X) :=
        (hφ_cont.comp continuous_snd).continuousOn.mul (hsol.contDeriv_F.1.mono hsub_o)
      exact continuousOn_intervalIntegral_of_continuousOn hab ht.1.le hc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := M) (f' := fun σ => ∫ Y in a_X..b_X, φ Y * dTime F σ Y) (a := τ_r) (b := t)
      (fun σ hσ => hM_deriv σ (by rwa [uIcc_of_le ht.1.le] at hσ))
      (hM'_cont.intervalIntegrable_of_Icc ht.1.le)
    -- Rewrite LHS of `hftc` via `hIBP`
    have hcont_F2 : ContinuousOn (fun σ => ν * ∫ Y in a_X..b_X, φ'' Y * F σ Y) (Icc τ_r t) := by
      have hsub_c : Icc τ_r t ×ˢ Icc a_X b_X ⊆ Ico 0 (y.τ (max St 1 + 1)) ×ˢ univ :=
        prod_mono (fun σ hσ => ⟨hτr_pos.le.trans hσ.1, hσ.2.trans_lt ht_lt⟩) (subset_univ _)
      have hc : ContinuousOn (fun p : ℝ × ℝ => φ'' p.2 * F p.1 p.2) (Icc τ_r t ×ˢ Icc a_X b_X) :=
        (hφ''_cont.comp continuous_snd).continuousOn.mul (hsol.cont_F.mono hsub_c)
      exact continuousOn_const.mul (continuousOn_intervalIntegral_of_continuousOn hab ht.1.le hc)
    have hcont_S : ContinuousOn (fun σ => ∫ Y in a_X..b_X, φ Y * src σ Y) (Icc τ_r t) := by
      have hsub_o : Icc τ_r t ×ˢ Icc a_X b_X ⊆ Ioo 0 τinf ×ˢ univ :=
        prod_mono (fun σ hσ => ⟨hτr_pos.trans_le hσ.1, hσ.2.trans_lt ht.2⟩) (subset_univ _)
      have hc : ContinuousOn (fun p : ℝ × ℝ => φ p.2 * src p.1 p.2) (Icc τ_r t ×ˢ Icc a_X b_X) :=
        (hφ_cont.comp continuous_snd).continuousOn.mul (hsrc_cont.mono hsub_o)
      exact continuousOn_intervalIntegral_of_continuousOn hab ht.1.le hc
    have hLHS_eq : (∫ σ in τ_r..t, ∫ Y in a_X..b_X, φ Y * dTime F σ Y) =
        (∫ σ in τ_r..t, ν * ∫ Y in a_X..b_X, φ'' Y * F σ Y) -
        (∫ σ in τ_r..t, ∫ Y in a_X..b_X, φ Y * src σ Y) := by
      rw [intervalIntegral.integral_congr (fun σ hσ => hIBP σ (by rwa [uIcc_of_le ht.1.le] at hσ)),
        intervalIntegral.integral_sub (hcont_F2.intervalIntegrable_of_Icc ht.1.le)
          (hcont_S.intervalIntegrable_of_Icc ht.1.le)]
    have hbal : (∫ σ in τ_r..t, ∫ Y in a_X..b_X, φ Y * src σ Y) =
        M τ_r - M t + ∫ σ in τ_r..t, ν * ∫ Y in a_X..b_X, φ'' Y * F σ Y := by
      linarith only [hftc, hLHS_eq]
    -- Bound each term on the RHS: `M t ≥ 0`, `M τ_r ≤ 6 * d * Fs`, diffusion term `≤ 6 * Fs * Cφ * ν * (τinf - τ_r) / d`!
    have hMt_nn : 0 ≤ M t := intervalIntegral.integral_nonneg hab fun Y _ =>
      mul_nonneg (hφ_bounds Y).1 (hF_cap t ⟨(hτr_pos.trans ht.1).le, ht.2⟩ Y).1
    have hMτr_le : M τ_r ≤ 6 * Fs * d := by
      have hFτr_c : Continuous (F τ_r) := hsol.cont_F.comp_continuous (continuous_const.prodMk continuous_id)
        fun Y => ⟨⟨hτr_pos.le, ht.1.trans ht_lt⟩, mem_univ Y⟩
      have h1 : M τ_r ≤ ∫ _ in a_X..b_X, Fs :=
        intervalIntegral.integral_mono_on hab ((hφ_cont.mul hFτr_c).intervalIntegrable _ _)
          intervalIntegrable_const fun Y _ => by
            have hF := hF_cap τ_r ⟨hτr_pos.le, hτr_lt⟩ Y
            have hφ := hφ_bounds Y
            nlinarith only [hF.1, hF.2, hφ.1, hφ.2]
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hlen : b_X - a_X = 6 * d := by dsimp only [a_X, b_X]; ring
      rw [hlen] at h1; linarith only [h1]
    have hdiff_le : (∫ σ in τ_r..t, ν * ∫ Y in a_X..b_X, φ'' Y * F σ Y) ≤
        6 * Fs * (Cφ * ν * (τinf - τ_r) / d) := by
      have hpt : ∀ σ ∈ Icc τ_r t, ν * (∫ Y in a_X..b_X, φ'' Y * F σ Y) ≤ 6 * Fs * Cφ * ν / d := by
        intro σ hσ
        have hFσ_c : Continuous (F σ) := hsol.cont_F.comp_continuous (continuous_const.prodMk continuous_id)
          fun Y => ⟨⟨hτr_pos.le.trans hσ.1, hσ.2.trans_lt ht_lt⟩, mem_univ Y⟩
        have h1 : (∫ Y in a_X..b_X, φ'' Y * F σ Y) ≤ ∫ _ in a_X..b_X, (Cφ / d ^ 2) * Fs :=
          intervalIntegral.integral_mono_on hab ((hφ''_cont.mul hFσ_c).intervalIntegrable _ _)
            intervalIntegrable_const fun Y _ => by
              have hF := hF_cap σ ⟨hτr_pos.le.trans hσ.1, hσ.2.trans_lt ht.2⟩ Y
              have hle : φ'' Y ≤ Cφ / d ^ 2 := (le_abs_self _).trans (hφ''_bd Y)
              exact mul_le_mul hle hF.2 hF.1 (div_nonneg hCφ_nn (sq_nonneg d))
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        have hlen : b_X - a_X = 6 * d := by dsimp only [a_X, b_X]; ring
        rw [hlen] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hν0.le
        refine h2.trans_eq ?_; field_simp [hd.ne']
      have h1 := intervalIntegral.integral_mono_on ht.1.le (hcont_F2.intervalIntegrable_of_Icc ht.1.le)
        (intervalIntegrable_const (μ := volume)) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hlen : t - τ_r ≤ τinf - τ_r := by linarith only [ht.2]
      have h2 : (t - τ_r) * (6 * Fs * Cφ * ν / d) ≤ (τinf - τ_r) * (6 * Fs * Cφ * ν / d) :=
        mul_le_mul_of_nonneg_right hlen (by positivity)
      refine (h1.trans h2).trans_eq ?_; ring
    -- Lower bound the LHS by `∫ p in Ioo τ_r t ×ˢ Icc (X - d) (X + d), src p.1 p.2`!
    have hprod_le : (∫ p in Ioo τ_r t ×ˢ Icc (X - d) (X + d), src p.1 p.2) ≤
        ∫ σ in τ_r..t, ∫ Y in a_X..b_X, φ Y * src σ Y := by
      have hm_eq : (volume.restrict (Ioo τ_r t ×ˢ Icc (X - d) (X + d)) : Measure (ℝ × ℝ)) =
          (volume.restrict (Ioo τ_r t)).prod (volume.restrict (Icc (X - d) (X + d))) := by
        rw [Measure.prod_restrict]; rfl
      have hint_sub : IntegrableOn (fun p : ℝ × ℝ => src p.1 p.2) (Ioo τ_r t ×ˢ Icc (X - d) (X + d)) :=
        hsrc_int.mono_set (prod_mono (fun σ hσ => ⟨hτr_pos.trans hσ.1, hσ.2.trans ht.2⟩) (subset_univ _))
      rw [IntegrableOn, hm_eq] at hint_sub
      rw [hm_eq, integral_prod _ hint_sub, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on hint_sub.integral_prod_left
        ((hcont_S.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self)
        measurableSet_Ioo fun σ hσ => ?_
      -- Compare `∫ Y in Icc (X - d) (X + d), src σ Y` with `∫ Y in a_X..b_X, φ Y * src σ Y`
      have hsrc_σ_c : Continuous (src σ) := by
        have hFσ := hsol.cont_F.comp_continuous (continuous_const.prodMk continuous_id)
          fun Y => ⟨⟨hτr_pos.le.trans hσ.1.le, hσ.2.trans ht_lt⟩, mem_univ Y⟩
        have hTσ := hsol.cont_T.comp_continuous (continuous_const.prodMk continuous_id)
          fun Y => ⟨⟨hτr_pos.le.trans hσ.1.le, hσ.2.trans ht_lt⟩, mem_univ Y⟩
        exact hFσ.mul ((Real.continuous_exp.comp (continuous_pow ρ)).comp hTσ)
      rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
      have hsub_Y : Icc (X - d) (X + d) ⊆ Icc a_X b_X := fun Y hY => ⟨by dsimp only [a_X]; linarith [hY.1],
        by dsimp only [b_X]; linarith [hY.2]⟩
      calc (∫ Y in Icc (X - d) (X + d), src σ Y)
          = ∫ Y in Icc (X - d) (X + d), φ Y * src σ Y :=
            setIntegral_congr_fun measurableSet_Icc fun Y hY => by rw [hφ_one Y hY, one_mul]
        _ ≤ ∫ Y in Icc a_X b_X, φ Y * src σ Y :=
            setIntegral_mono_set ((hφ_cont.mul hsrc_σ_c).integrableOn_Icc)
              (Eventually.of_forall fun Y => mul_nonneg (hφ_bounds Y).1
                (hsrc_nn σ ⟨hτr_pos.trans hσ.1, hσ.2.trans ht.2⟩ Y))
              (Eventually.of_forall hsub_Y)
    linarith only [hprod_le, hbal, hMt_nn, hMτr_le, hdiff_le]
  -- Step 2: Pass `t ↑ τinf` via dominated convergence against `source_integrableOn`!
  have hint_full : IntegrableOn (fun p : ℝ × ℝ => src p.1 p.2) (Ioo τ_r τinf ×ˢ Icc (X - d) (X + d)) :=
    hsrc_int.mono_set (prod_mono (fun σ hσ => ⟨hτr_pos.trans hσ.1, hσ.2⟩) (subset_univ _))
  have hlim : Tendsto (fun t => ∫ p in Ioo τ_r t ×ˢ Icc (X - d) (X + d), src p.1 p.2)
      (𝓝[<] τinf) (𝓝 (∫ p in Ioo τ_r τinf ×ˢ Icc (X - d) (X + d), src p.1 p.2)) := by
    have h1 : Tendsto (fun t => ∫ p in Ioo τ_r τinf ×ˢ Icc (X - d) (X + d),
        (Ioo τ_r t ×ˢ Icc (X - d) (X + d)).indicator (fun p => src p.1 p.2) p)
        (𝓝[<] τinf) (𝓝 (∫ p in Ioo τ_r τinf ×ˢ Icc (X - d) (X + d), src p.1 p.2)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun p => src p.1 p.2) ?_ ?_ hint_full ?_
      · exact Eventually.of_forall fun t =>
          hint_full.aestronglyMeasurable.indicator (measurableSet_Ioo.prod measurableSet_Icc)
      · refine Eventually.of_forall fun t => ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
        by_cases hpt : p ∈ Ioo τ_r t ×ˢ Icc (X - d) (X + d)
        · rw [indicator_of_mem hpt, Real.norm_eq_abs, abs_of_nonneg (hsrc_nn p.1 ⟨hτr_pos.trans hp.1.1, hp.1.2⟩ p.2)]
        · rw [indicator_of_notMem hpt, norm_zero]; exact hsrc_nn p.1 ⟨hτr_pos.trans hp.1.1, hp.1.2⟩ p.2
      · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hp.1.2] with t ht
        rw [indicator_of_mem (show p ∈ Ioo τ_r t ×ˢ Icc (X - d) (X + d) from ⟨⟨hp.1.1, ht.1⟩, hp.2⟩)]
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hτr_lt] with t ht
    rw [integral_indicator (measurableSet_Ioo.prod measurableSet_Icc),
      Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_Icc),
      inter_eq_self_of_subset_left (prod_mono (Ioo_subset_Ioo_right ht.2.le) Subset.rfl)]
  exact le_of_tendsto hlim (Eventually.mono (Ioo_mem_nhdsLT hτr_lt) hsub_t)

end ThermoBlowup.Dyn.Final.E
