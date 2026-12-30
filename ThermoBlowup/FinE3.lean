/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Round 12 Track E — File 3: Chart gauge, flattened exterior comparison, exterior source majorant,
uniform exterior boundedness, and exact terminal Duhamel representation

Provides the core exterior analysis for Corollary `evo:terminal` (`Need.TerminalInputs`):

1. `chart_gauge_of_centralPin`: derives the full chart gauge `(H1)` (`|b| + |h| + |c| ≤ Ng(a) Δ`
   and `0 ≤ e ≤ Ng(a) β^{-p}`) from `IsChartTrajOn'`, `TubeP1_P5On`, `ChartTrajectory`, and the
   central `pinCoeff` bound `|c_i| ≤ Ncent(a)/P` (`i ∈ {.weak, .amp}`).
2. `exterior_flat_upper_bound`: applies `hot_flat_theorem` + `chart_temperature_comparison` on
   the fixed exterior half-line `|X| ≥ 2 R` (`R' = R / 2`, `δ' = 2 δ`, `Fs = 8 K_+`) to prove
   `T(τ(s), X) ≤ (1 - 1 / (2 ρ)) Θ(s)` for all `s ≥ 0` and `|X| ≥ 2 R`.
3. `exterior_source_majorant`: combines `exterior_flat_upper_bound` (`|Y| ≥ 2 R`) with `(N3)` +
   `hot_flat_static` (`r/2 ≤ |Y| ≤ 2 R`) and `RC9Closure.terminal_kappa_bound` to construct an
   integrable physical-time majorant `g_ext ∈ L¹(0, τinf)` dominating `S(σ, Y)` on `|Y| ≥ r/2`.
4. `uniform_exterior_boundedness`: deduces `∀ r > 0, ∃ M, ∀ τ ∈ [0, τinf), ∀ |X| ≥ r, |T τ X| ≤ M`.
5. `terminalTemp` and `terminal_limit_and_duhamel`: proves pointwise convergence
   `T τ X → terminalTemp T₀ F T ρ τinf X` as `τ ↑ τinf` for every `X ≠ 0`, AND the exact terminal
   Duhamel formula from ANY intermediate time `a ∈ [0, τinf)`.
-/
import ThermoBlowup.FinE2
import ThermoBlowup.HotFlatComparison
import ThermoBlowup.DynHotFlat
import ThermoBlowup.RC9Closure

open Real Set Filter Topology MeasureTheory
open ThermoBlowup ThermoBlowup.Dyn

namespace ThermoBlowup.Dyn.Final.E

/-! ### 0. Heat-kernel continuity helpers -/

private lemma heatKernel_sub_continuousAt {t X : ℝ} {p : ℝ × ℝ} (hpt : p.1 < t) :
    ContinuousAt (fun q : ℝ × ℝ => heatKernel (t - q.1) (X - q.2)) p := by
  have hpos : 0 < t - p.1 := sub_pos.mpr hpt
  have h4pos : 0 < 4 * (t - p.1) := mul_pos (by norm_num) hpos
  have h4pipos : 0 < 4 * π * (t - p.1) := mul_pos (mul_pos (by norm_num) Real.pi_pos) hpos
  have h1 : ContinuousAt (fun q : ℝ × ℝ => (√(4 * π * (t - q.1)))⁻¹) p :=
    ((continuousAt_const.mul (continuousAt_const.sub continuousAt_fst)).sqrt).inv₀
      (Real.sqrt_pos.mpr h4pipos).ne'
  have h2 : ContinuousAt (fun q : ℝ × ℝ => Real.exp (-(X - q.2) ^ 2 / (4 * (t - q.1)))) p :=
    Real.continuous_exp.continuousAt.comp
      ((((continuousAt_const.sub continuousAt_snd).pow 2).neg).div
        (continuousAt_const.mul (continuousAt_const.sub continuousAt_fst)) h4pos.ne')
  exact h1.mul h2

private lemma heatKernel_time_continuousAt {σ X Y τ : ℝ} (hστ : σ < τ) :
    ContinuousAt (fun t => heatKernel (t - σ) (X - Y)) τ := by
  have hpos : 0 < τ - σ := sub_pos.mpr hστ
  have h4pos : 0 < 4 * (τ - σ) := mul_pos (by norm_num) hpos
  have h4pipos : 0 < 4 * π * (τ - σ) := mul_pos (mul_pos (by norm_num) Real.pi_pos) hpos
  have h1 : ContinuousAt (fun t => (√(4 * π * (t - σ)))⁻¹) τ :=
    ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).sqrt).inv₀
      (Real.sqrt_pos.mpr h4pipos).ne'
  have h2 : ContinuousAt (fun t => Real.exp (-(X - Y) ^ 2 / (4 * (t - σ)))) τ :=
    Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)) h4pos.ne')
  exact h1.mul h2

private lemma continuousOn_bin_comp {F : ℝ → ℝ → ℝ} {β_jc Zmax : ℝ} {S : Set (ℝ × ℝ)}
    {bf zf : ℝ × ℝ → ℝ}
    (hF : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Ici β_jc ×ˢ Icc 0 Zmax))
    (hbf : ContinuousOn bf S) (hzf : ContinuousOn zf S)
    (hmaps : ∀ p ∈ S, β_jc ≤ bf p ∧ 0 ≤ zf p ∧ zf p ≤ Zmax) :
    ContinuousOn (fun p : ℝ × ℝ => F (bf p) (zf p)) S :=
  hF.comp (hbf.prodMk hzf) fun p hp => ⟨(hmaps p hp).1, (hmaps p hp).2.1, (hmaps p hp).2.2⟩

/-! ### 1. Chart gauge `(H1)` from central `pinCoeff` bound + `TubeP1_P5On` -/

/-- Exact identity `(y.state s).lam ρ ^ 2 = (y.state s).A * exp (calW (y.β s) - (y.state s).B ρ)`. -/
lemma chartState_lam_sq (ρ : ℕ) (ys : ChartState) :
    ys.lam ρ ^ 2 = ys.A * Real.exp (calW ys.β - ys.B ρ) := by
  unfold ChartState.lam ChartState.A ChartState.B
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

/-- Strict monotonicity of `y.τ` on `Ici 0` and image `y.τ '' Ioi s₁ = Ioo (y.τ s₁) τinf`. -/
lemma chartTraj_tau_strictMono_and_image {ν : ℝ} {ρ : ℕ} {τinf : ℝ} {y : ChartTraj}
    (hChart : ChartTrajectory ρ 0 y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν)
      (fun s => (y.state s).mu ν) y.τ (y.K 0) 1)
    (hτlim : Tendsto y.τ atTop (𝓝 τinf)) :
    StrictMonoOn y.τ (Ici 0) ∧
    (∀ s ≥ 0, y.τ s < τinf) ∧
    (∀ s₁ ≥ 0, y.τ '' Ioi s₁ = Ioo (y.τ s₁) τinf) := by
  have hmono : StrictMonoOn y.τ (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hChart.cont_τ fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(hChart.deriv_τ s hs).deriv]
    exact mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hlt : ∀ s ≥ 0, y.τ s < τinf := fun s hs => by
    have h1 : y.τ s < y.τ (s + 1) := hmono (mem_Ici.mpr hs) (mem_Ici.mpr (by linarith)) (by linarith)
    have h2 : y.τ (s + 1) ≤ τinf :=
      ge_of_tendsto hτlim (eventually_atTop.mpr ⟨s + 1, fun t ht =>
        hmono.monotoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) ht⟩)
    exact lt_of_lt_of_le h1 h2
  refine ⟨hmono, hlt, fun s₁ hs₁ => ?_⟩
  ext σ
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨hmono hs₁ (hs₁.trans hs.le) hs, hlt s (hs₁.trans hs.le)⟩
  · rintro ⟨hlo, hhi⟩
    obtain ⟨S, hS⟩ := eventually_atTop.mp (hτlim.eventually (lt_mem_nhds hhi))
    set s₂ : ℝ := max S (s₁ + 1)
    have hs₁₂ : s₁ < s₂ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hσ_lt : σ < y.τ s₂ := hS s₂ (le_max_left _ _)
    have hcont_seg : ContinuousOn y.τ (Icc s₁ s₂) :=
      hChart.cont_τ.mono fun t ht => hs₁.trans ht.1
    have hmem : σ ∈ Ioo (y.τ s₁) (y.τ s₂) := ⟨hlo, hσ_lt⟩
    obtain ⟨s, hs, hτs⟩ := intermediate_value_Ioo hs₁₂.le hcont_seg hmem
    exact ⟨s, hs.1, hτs⟩

/-- Derives full chart gauge bounds (`β` increasing, `K ∈ [K_- / 2, K_+]`, `0 ≤ e ≤ Ng(a) β^{-p}`,
`|b| + |h| + |c| ≤ Ng(a) Δ`) from `IsChartTrajOn'`, `TubeP1_P5On`, `ChartTrajectory`, and
central `pinCoeff` bounds. -/
theorem chart_gauge_of_centralPin {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ)
    (sc : ShootingConstants) (_hsc_cuts : sc.cuts = C)
    (Ncent : PosPoly) (β_cp : ℝ)
    (hpin_cent : ∀ β (hβ : βmin ≤ β), β_cp ≤ β → ∀ i ∈ centralModes,
      |(PF.five β hβ).pinCoeff i| ≤ Ncent.eval (refA ν β) / refP ν β) :
    ∃ (Ng : PosPoly) (β_g : ℝ), βmin ≤ β_g ∧
      ∀ (F T : ℝ → ℝ → ℝ) (τinf : ℝ) (y : ChartTraj),
        β_g ≤ y.β 0 → C.Kminus ≤ y.K 0 → y.K 0 ≤ C.Kplus →
        y.IsChartTrajOn' PF ρ χ βmin (y.K 0) (τinf : EReal) F T 0 (Ici 0) →
        (∀ s ≥ 0, ∃ hβ : βmin ≤ y.β s, TubeP1_P5On PF ρ χ sc F T y (Ici 0) s hβ) →
        ChartTrajectory ρ 0 y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν)
          (fun s => (y.state s).mu ν) y.τ (y.K 0) 1 →
        (∀ s ≥ 0, y.β 0 ≤ y.β s) ∧
        (∀ s ≥ 0, C.Kminus / 2 ≤ y.K s ∧ y.K s ≤ C.Kplus) ∧
        (∀ s ≥ 0, 0 ≤ (y.state s).speedE ν ρ ∧
          (y.state s).speedE ν ρ ≤ Ng.eval ((y.state s).a ν) * (y.β s) ^ (-pExp ρ)) ∧
        (∀ s ≥ 0, |(y.state s).b| + |y.h s| + |y.cVelOn ν (Ici 0) s| ≤
          Ng.eval ((y.state s).a ν) * deltaScale sc.M0 ρ ((y.state s).a ν) (y.β s)) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hKm : 0 < C.Kminus := C.hKminus_pos
  have hKp : 0 < C.Kplus := lt_of_lt_of_le hKm C.hKmp
  obtain ⟨_, β_st, _, _, hSt⟩ := static_profile_scales
  let Nb_poly : PosPoly := (PosPoly.const 1 one_pos).add (Ncent.smulPos 2 two_pos)
  let Nspd_poly : PosPoly := PosPoly.linear 1 (8 * ((ρ : ℝ) * C.Kplus) ^ pExp ρ) one_pos (by positivity)
  let Ng : PosPoly := (Nb_poly.smulPos 3 (by norm_num)).add (sc.Nc.add Nspd_poly)
  -- Threshold so `(1 + 2 Ncent(a)) * Δ ≤ 1 / 4` (giving `|2 b| ≤ 1 / 2` so `|h| ≤ 2 |b|`)
  let Nsm : PosPoly := Nb_poly.mul sc.M0
  have hNsm_lim : Tendsto (fun β => Nsm.eval (3 * Real.log β) * β ^ (-(pExp ρ - 1))) atTop (𝓝 0) :=
    Nsm.tendsto_eval_three_log_mul_rpow_neg (sub_pos.mpr hp1)
  obtain ⟨β_sm, hβ_sm⟩ := eventually_atTop.mp
    (hNsm_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  refine ⟨Ng, max (max β_cp β_st) (max β_sm (max βmin 10)),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro F T τinf y hβ_ge hKlo hKhi hTraj hTube hChart
  have hβ_mono : ∀ s ≥ 0, y.β 0 ≤ y.β s := fun s hs =>
    hChart.strictMonoOn_beta.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  have hK_bd : ∀ s ≥ 0, C.Kminus / 2 ≤ y.K s ∧ y.K s ≤ C.Kplus := fun s hs =>
    ⟨by linarith [(hChart.K_bounds s hs).1, hKlo], (hChart.K_bounds s hs).2.trans hKhi⟩
  refine ⟨hβ_mono, hK_bd, fun s hs => ?_, fun s hs => ?_⟩
  · -- Speed bound `0 ≤ speedE ≤ Ng(a) β^{-p}`
    have hβs_ge : max (max β_cp β_st) (max β_sm (max βmin 10)) ≤ y.β s := hβ_ge.trans (hβ_mono s hs)
    have hb_st : β_st ≤ y.β s := (le_max_right _ _).trans ((le_max_left _ _).trans hβs_ge)
    have hst := hSt (y.β s) hb_st ν hν
    have hβ0 : 0 < y.β s := by linarith [hChart.β_gt_one s hs]
    have ha0 : 0 < (y.state s).a ν := by change 0 < refA ν (y.β s); linarith only [hst.1]
    have hB0 : 0 < (y.state s).B ρ := hChart.B_pos hs
    have hspd_pos : 0 < (y.state s).speedE ν ρ := hChart.speed_pos hs
    refine ⟨hspd_pos.le, ?_⟩
    have hA_le2 : (y.state s).A ≤ 2 := (hChart.A_bounds s hs).2
    have hμ_nn : 0 ≤ (y.state s).mu ν := hChart.μ_nonneg s hs
    have hW_le : 2 * calWdot (y.β s) ≤ pExp ρ * (y.state s).B ρ := hChart.small_W s hs
    have hnum_le : (y.state s).A * (2 * (y.state s).a ν - pExp ρ * (y.state s).B ρ * (y.state s).mu ν) ≤
        4 * (y.state s).a ν := by
      have hterm_nn : 0 ≤ pExp ρ * (y.state s).B ρ * (y.state s).mu ν :=
        mul_nonneg (mul_nonneg (by linarith only [hp1]) hB0.le) hμ_nn
      have h1 : 2 * (y.state s).a ν - pExp ρ * (y.state s).B ρ * (y.state s).mu ν ≤
          2 * (y.state s).a ν := by linarith only [hterm_nn]
      have hA_nn : 0 ≤ (y.state s).A := (Real.exp_pos _).le
      nlinarith only [hA_le2, hA_nn, h1, ha0]
    have hden_ge : pExp ρ * (y.state s).B ρ / 2 ≤ pExp ρ * (y.state s).B ρ - calWdot (y.β s) := by
      linarith only [hW_le]
    have hden_pos : 0 < pExp ρ * (y.state s).B ρ / 2 := by positivity
    have hB_ge : (y.β s / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ ≤ (y.state s).B ρ := by
      unfold ChartState.B chartB
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left hβ0.le (mul_pos hρ0 (hChart.K_pos hs))
          (mul_le_mul_of_nonneg_left (hK_bd s hs).2 hρ0.le))
        (by linarith)
    have hspd_le : (y.state s).speedE ν ρ ≤
        8 * ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.state s).a ν * (y.β s) ^ (-pExp ρ) := by
      have h1 : (y.state s).speedE ν ρ ≤ 4 * (y.state s).a ν / (pExp ρ * (y.state s).B ρ / 2) := by
        unfold ChartState.speedE chartSpeed
        exact (div_le_div_of_nonneg_right hnum_le (lt_of_lt_of_le hden_pos hden_ge).le).trans
          (div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge)
      have h2 : 4 * (y.state s).a ν / (pExp ρ * (y.state s).B ρ / 2) ≤
          8 * (y.state s).a ν / (y.state s).B ρ := by
        rw [div_le_div_iff₀ hden_pos hB0]
        have haB_nn : 0 ≤ (y.state s).a ν * (y.state s).B ρ := mul_nonneg ha0.le hB0.le
        nlinarith only [hp1, haB_nn]
      have h3 : 8 * (y.state s).a ν / (y.state s).B ρ ≤
          8 * (y.state s).a ν / (y.β s / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by positivity) _) hB_ge
      have h4 : 8 * (y.state s).a ν / (y.β s / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ =
          8 * ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.state s).a ν * (y.β s) ^ (-pExp ρ) := by
        rw [Real.div_rpow hβ0.le (by positivity), Real.rpow_neg hβ0.le]
        have hβp : (y.β s) ^ pExp ρ ≠ 0 := (Real.rpow_pos_of_pos hβ0 _).ne'
        have hKp' : ((ρ : ℝ) * C.Kplus) ^ pExp ρ ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
        field_simp [hβp, hKp']
      linarith only [h1, h2, h3, h4]
    refine hspd_le.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hβ0.le _)
    simp only [Ng, Nspd_poly, PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_linear]
    have hnn1 : 0 ≤ Nb_poly.eval ((y.state s).a ν) := Nb_poly.eval_nonneg ha0.le
    have hnn2 : 0 ≤ sc.Nc.eval ((y.state s).a ν) := sc.Nc.eval_nonneg ha0.le
    linarith only [hnn1, hnn2]
  · -- Gauge bound `|b| + |h| + |c| ≤ Ng(a) Δ`
    have hβs_ge : max (max β_cp β_st) (max β_sm (max βmin 10)) ≤ y.β s := hβ_ge.trans (hβ_mono s hs)
    have hb_cp : β_cp ≤ y.β s := (le_max_left _ _).trans ((le_max_left _ _).trans hβs_ge)
    have hb_st : β_st ≤ y.β s := (le_max_right _ _).trans ((le_max_left _ _).trans hβs_ge)
    have hb_sm : β_sm ≤ y.β s := (le_max_left _ _).trans ((le_max_right _ _).trans hβs_ge)
    have hst := hSt (y.β s) hb_st ν hν
    obtain ⟨hβs, hY_cube, hphi_le⟩ := hTube s hs
    set ys := y.state s
    set a := ys.a ν
    set P := ys.P ν
    set Δ := deltaScale sc.M0 ρ a (y.β s)
    have hβ0 : 0 < y.β s := by linarith [hChart.β_gt_one s hs]
    have ha0 : 0 < a := by change 0 < refA ν (y.β s); linarith only [hst.1]
    have hP0 : 0 < P := by change 0 < refP ν (y.β s); linarith only [hst.2.2.2.2.2.2.2.1]
    have hΔ0 : 0 < Δ := mul_pos (sc.M0.eval_pos ha0.le) (Real.rpow_pos_of_pos hβ0 _)
    have hP14 := (shootingPhiOn_le_one_iff PF hβs ha0.le hP0 hΔ0).mp hphi_le
    have hc_bd : |y.cVelOn ν (Ici 0) s| ≤ sc.Nc.eval a * Δ := hP14.1
    have hk_bd : |y.k s| ≤ Δ := hP14.2.2.1
    have hqs_bd : |ys.modeQ PF ρ χ F T hβs .weak| ≤ P * Δ := by
      have h1 := hP14.2.2.2.2.2
      have hrec : sc.Ps.recip a ≤ 1 := sc.Ps.recip_le_one sc.hPs1 ha0.le
      have hPΔ : 0 ≤ P * Δ := mul_nonneg hP0.le hΔ0.le
      nlinarith only [h1, hrec, hPΔ]
    have hqamp_bd : |ys.modeQ PF ρ χ F T hβs .amp| ≤ P * Δ := by
      have h3 : |shootingY PF ρ χ sc F T (y.state s) hβs ⟨3, by norm_num⟩| ≤ 1 := by
        have hnorm : ‖shootingY PF ρ χ sc F T (y.state s) hβs‖ ≤ 1 :=
          mem_closedBall_zero_iff.mp hY_cube
        simpa only [Real.norm_eq_abs] using
          (norm_le_pi_norm (shootingY PF ρ χ sc F T (y.state s) hβs) ⟨3, by norm_num⟩).trans hnorm
      change |sc.Pamp.eval a * (ys.modeQ PF ρ χ F T hβs .amp / (P * Δ))| ≤ 1 at h3
      rw [abs_mul, abs_div, abs_of_pos (sc.Pamp.eval_pos ha0.le), abs_of_pos (mul_pos hP0 hΔ0)] at h3
      have h1 : |ys.modeQ PF ρ χ F T hβs .amp| / (P * Δ) ≤ (sc.Pamp.eval a)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀' (sc.Pamp.eval_pos ha0.le)]
        exact h3
      have h2 : |ys.modeQ PF ρ χ F T hβs .amp| ≤ sc.Pamp.recip a * (P * Δ) :=
        (div_le_iff₀ (mul_pos hP0 hΔ0)).mp h1
      have hrec : sc.Pamp.recip a ≤ 1 := sc.Pamp.recip_le_one sc.hPamp1 ha0.le
      have hPΔ : 0 ≤ P * Δ := mul_nonneg hP0.le hΔ0.le
      nlinarith only [h2, hrec, hPΔ]
    -- Use `gaugeG = 0`: `ys.b = y.k s + c_s * q_s + c_amp * q_amp`
    have hg0 : ys.gaugeG PF ρ χ F T hβs = 0 := hTraj.1.2.2.2.2.2.2.2.2.2.2.2.2.1 s hs hβs
    have hb_eq : ys.b = y.k s +
        (PF.five (y.β s) hβs).pinCoeff .weak * ys.modeQ PF ρ χ F T hβs .weak +
        (PF.five (y.β s) hβs).pinCoeff .amp * ys.modeQ PF ρ χ F T hβs .amp := by
      unfold ChartState.gaugeG FiveModeData.sigmaFn at hg0
      change ys.b - y.k s -
        ((PF.five (y.β s) hβs).pinCoeff .weak * ys.modeQ PF ρ χ F T hβs .weak +
          (PF.five (y.β s) hβs).pinCoeff .amp * ys.modeQ PF ρ χ F T hβs .amp) = 0 at hg0
      linarith only [hg0]
    have hcs := hpin_cent (y.β s) hβs hb_cp .weak (by simp [centralModes])
    have hcamp := hpin_cent (y.β s) hβs hb_cp .amp (by simp [centralModes])
    have ht1 : |(PF.five (y.β s) hβs).pinCoeff .weak * ys.modeQ PF ρ χ F T hβs .weak| ≤
        Ncent.eval a * Δ := by
      rw [abs_mul]
      calc |(PF.five (y.β s) hβs).pinCoeff .weak| * |ys.modeQ PF ρ χ F T hβs .weak|
          ≤ (Ncent.eval a / P) * (P * Δ) :=
            mul_le_mul hcs hqs_bd (abs_nonneg _) (div_nonneg (Ncent.eval_nonneg ha0.le) hP0.le)
        _ = Ncent.eval a * Δ := by field_simp [hP0.ne']
    have ht2 : |(PF.five (y.β s) hβs).pinCoeff .amp * ys.modeQ PF ρ χ F T hβs .amp| ≤
        Ncent.eval a * Δ := by
      rw [abs_mul]
      calc |(PF.five (y.β s) hβs).pinCoeff .amp| * |ys.modeQ PF ρ χ F T hβs .amp|
          ≤ (Ncent.eval a / P) * (P * Δ) :=
            mul_le_mul hcamp hqamp_bd (abs_nonneg _) (div_nonneg (Ncent.eval_nonneg ha0.le) hP0.le)
        _ = Ncent.eval a * Δ := by field_simp [hP0.ne']
    have hb_bd : |ys.b| ≤ Nb_poly.eval a * Δ := by
      rw [hb_eq]
      have tri1 := abs_add_le (y.k s + (PF.five (y.β s) hβs).pinCoeff .weak * ys.modeQ PF ρ χ F T hβs .weak)
        ((PF.five (y.β s) hβs).pinCoeff .amp * ys.modeQ PF ρ χ F T hβs .amp)
      have tri2 := abs_add_le (y.k s) ((PF.five (y.β s) hβs).pinCoeff .weak * ys.modeQ PF ρ χ F T hβs .weak)
      have heq : Δ + Ncent.eval a * Δ + Ncent.eval a * Δ = Nb_poly.eval a * Δ := by
        simp only [Nb_poly, PosPoly.eval_add, PosPoly.eval_const, PosPoly.eval_smulPos]; ring
      linarith only [tri1, tri2, hk_bd, ht1, ht2, heq]
    have hb_le14 : |ys.b| ≤ 1 / 4 := by
      have h1 : Nb_poly.eval a * Δ ≤ Nsm.eval (3 * Real.log (y.β s)) * (y.β s) ^ (-(pExp ρ - 1)) := by
        have heq : Nb_poly.eval a * Δ = Nsm.eval a * (y.β s) ^ (-(pExp ρ - 1)) := by
          simp only [Nsm, Δ, deltaScale, PosPoly.eval_mul]
          rw [show (1 : ℝ) - pExp ρ = -(pExp ρ - 1) by ring]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right (Nsm.eval_mono ha0.le hst.2.2.1) (Real.rpow_nonneg hβ0.le _)
      exact hb_bd.trans (h1.trans (hβ_sm (y.β s) hb_sm))
    have hh_bd : |y.h s| ≤ 2 * |ys.b| := by
      have h2h : 2 * y.h s = Real.log (1 + 2 * ys.b) := by
        unfold ys ChartState.b
        dsimp only [ChartTraj.state]
        rw [show 1 + 2 * ((Real.exp (2 * y.h s) - 1) / 2) = Real.exp (2 * y.h s) by ring, Real.log_exp]
      have h2b : |(1 + 2 * ys.b) - 1| ≤ 1 / 2 := by
        rw [add_sub_cancel_left, abs_mul, abs_two]; linarith only [hb_le14]
      have hlog := abs_log_le_two_mul h2b
      rw [← h2h, add_sub_cancel_left, abs_mul, abs_two, abs_mul, abs_two] at hlog
      linarith only [hlog]
    have hNg_eq : Ng.eval a = 3 * Nb_poly.eval a + sc.Nc.eval a + Nspd_poly.eval a := by
      simp only [Ng, PosPoly.eval_add, PosPoly.eval_smulPos]; ring
    have hNspd_nn : 0 ≤ Nspd_poly.eval a := Nspd_poly.eval_nonneg ha0.le
    rw [hNg_eq]
    nlinarith only [hb_bd, hh_bd, hc_bd, hNspd_nn, hΔ0]

/-! ### 2. Flattened exterior temperature comparison on `|X| ≥ 2 R` -/

set_option maxHeartbeats 2400000 in
/-- **Exterior flattened comparison**: for all large `β₀`, `T (y.τ s) X ≤ (1 - 1/(2ρ)) Θ(s)`
uniformly for all `s ≥ 0` and all `|X| ≥ 2 C.R`. -/
theorem exterior_flat_upper_bound {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (sc : ShootingConstants) (Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ)
    (hsc_cuts : sc.cuts = C) (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0)
    (Ncent : PosPoly) (β_cp : ℝ)
    (hpin_cent : ∀ β (hβ : βmin ≤ β), β_cp ≤ β → ∀ i ∈ centralModes,
      |(PF.five β hβ).pinCoeff i| ≤ Ncent.eval (refA ν β) / refP ν β) :
    ∃ β_fl : ℝ, βmin ≤ β_fl ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τinf : ℝ) (y : ChartTraj) (hβ₀ : βmin ≤ y.β 0),
        IsAdmissibleDatum F₀ → IsAdmissibleDatum T₀ →
        β_fl ≤ y.β 0 → C.Kminus ≤ y.K 0 → y.K 0 ≤ C.Kplus → y.τ 0 = 0 →
        (∃ α : Fin 4 → ℝ,
          InAlphaRange ρ sc.M0 sc.Pf sc.Pamp (refA ν (y.β 0)) (refP ν (y.β 0)) (y.β 0) α ∧
          ∀ X, F₀ X = familyF0 PF ρ C χ (y.β 0) (y.K 0) hβ₀ α X ∧
               T₀ X = familyT0 PF ρ C χ (y.β 0) (y.K 0) hβ₀ α X) →
        (∀ s > 0, ChartCtx ν ρ F₀ T₀ (y.τ (s + 1)) F T y 0 s) →
        y.IsChartTrajOn' PF ρ χ βmin (y.K 0) (τinf : EReal) F T 0 (Ici 0) →
        (∀ s ≥ 0, ∃ hβ : βmin ≤ y.β s, TubeP1_P5On PF ρ χ sc F T y (Ici 0) s hβ) →
        (∀ s ≥ 0, RegionalHypH2 ν ρ C χ sc.M0 Nδ Nn Cstar S0 Ccap F T y 0 s) →
        ChartTrajectory ρ 0 y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν)
          (fun s => (y.state s).mu ν) y.τ (y.K 0) 1 →
        Tendsto y.τ atTop (𝓝 τinf) →
        ∀ s ≥ 0, ∀ X : ℝ, 2 * C.R ≤ |X| →
          T (y.τ s) X ≤ (1 - 1 / (2 * (ρ : ℝ))) * (y.state s).Theta ρ := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hKm : 0 < C.Kminus := C.hKminus_pos
  have hKp : 0 < C.Kplus := lt_of_lt_of_le hKm C.hKmp
  have hR : 0 < C.R := C.hR_pos
  have hKh0 : 0 < C.Kh := by linarith [C.hKf, C.hKh]
  set R' : ℝ := C.R / 2
  have hR' : 0 < R' := by positivity
  set Fs : ℝ := 8 * C.Kplus
  have hFs_nn : 0 ≤ Fs := by positivity
  -- Gauge polynomial `Ng` and initial fuel cap threshold `β_F`
  obtain ⟨Ng, β_g, hβg_min, hGauge⟩ := chart_gauge_of_centralPin PF hν1 hν2 hρ sc hsc_cuts
    Ncent β_cp hpin_cent
  obtain ⟨β_F, hβF_min, hF_init_bd⟩ := initial_fuel_uniform_bound PF hν1 hν2 hρ hpL hχ
    sc.M0 Nδ Nn sc.Pf sc.Pamp Ncent Cstar S0 β_cp sc.hPf1 sc.hPamp1 hCstar hS0
    (fun β hβ hb => hpin_cent β hβ hb .amp (by simp [centralModes]))
  -- Reference bounds for `R' = C.R / 2` and `Nδ' = 2 * Nδ * sc.M0`
  let Nδ' : PosPoly := (Nδ.mul sc.M0).smulPos 2 two_pos
  obtain ⟨Cconst, Nref, βref, hCconst_pos, _, hRef⟩ := DynCold.hotflatv5_reference_chart
    (by linarith : 1 / 2 ≤ ν) hν2 hρ hKm C.hKmp sc.M0 Ng Nδ' hR' hKh0
  -- Flattened barrier theorem with `R' = C.R / 2`, `Fs = 8 * C.Kplus`, `Cd = Cw = Cconst`
  obtain ⟨η, Cflat, hη0, _, _, _, _, _, _, hflat⟩ :=
    hot_flat_theorem (Cd := Cconst) (Cw := Cconst) hρ2 hR' hFs_nn hCconst_pos.le
  -- Choose `ε > 0` for `hotflatv5_reference_chart` small enough for `FlatHyp`
  let ε : ℝ := min (min (η / 4) (1 / 2)) (1 / 2)
  have hε0 : 0 < ε := lt_min (lt_min (by positivity) (by norm_num)) (by norm_num)
  obtain ⟨βε, _, hRef_ε⟩ := hRef ε hε0
  obtain ⟨_, β_st, _, _, hSt⟩ := static_profile_scales
  obtain ⟨β_sm, _, hSm⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨β_jc, _, hJC⟩ := Dyn.V.refProfile_joint_continuous
  obtain ⟨β_fd, _, hFD⟩ := profW_comp_hasFDerivAt
  obtain ⟨β_hfs, hHFS⟩ := DynCold.hot_flat_static
  -- Decay rate `c_κ := 1 - (1 - 1 / (2 ρ))^ρ > 0`
  set cκ : ℝ := 1 - (1 - 1 / (2 * (ρ : ℝ))) ^ (ρ : ℝ)
  have hcκ_pos : 0 < cκ := by
    have h1 : 1 - 1 / (2 * (ρ : ℝ)) < 1 := by
      have : 0 < 1 / (2 * (ρ : ℝ)) := by positivity
      linarith
    have h2 : 0 ≤ 1 - 1 / (2 * (ρ : ℝ)) := by
      have : 1 / (2 * (ρ : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have h3 : (1 - 1 / (2 * (ρ : ℝ))) ^ (ρ : ℝ) < 1 :=
      Real.rpow_lt_one h2 h1 hρ0
    linarith
  -- Asymptotic thresholds for `FlatHyp` (all beaten by `B ≥ (β / (ρ K_+))^p`)
  have hB_lim : Tendsto (fun β : ℝ => (β / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < pExp ρ)).comp
      (tendsto_id.atTop_div_const (mul_pos hρ0 hKp))
  have hpoly_small : ∀ (P_p : PosPoly) (c : ℝ), 0 < c →
      ∀ᶠ β in atTop, P_p.eval (3 * Real.log β) * β ^ (-pExp ρ) ≤ c := fun P_p c hc => by
    have hlim := P_p.tendsto_eval_three_log_mul_rpow_neg (show 0 < pExp ρ by linarith)
    exact hlim.eventually (Iic_mem_nhds hc)
  have hlog_over_B : ∀ (A0 A1 : ℝ),
      ∀ᶠ β in atTop, A0 + A1 * Real.log β ≤ (β / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ := fun A0 A1 => by
    have hlin := ((PosPoly.linear (|A0| + 1) (|A1| + 1) (by positivity) (by positivity)).tendsto_eval_three_log_mul_rpow_neg
      (show 0 < pExp ρ by linarith)).const_mul (((ρ : ℝ) * C.Kplus) ^ pExp ρ)
    rw [mul_zero] at hlin
    filter_upwards [hlin.eventually (Iic_mem_nhds one_pos), eventually_ge_atTop (2 : ℝ)] with β h1 hβ2
    have hβ0 : 0 < β := by linarith
    have hlog0 : 0 ≤ Real.log β := Real.log_nonneg (by linarith)
    have hle : A0 + A1 * Real.log β ≤ (|A0| + 1 + (|A1| + 1) * (3 * Real.log β)) := by
      have ha0 : A0 ≤ |A0| := le_abs_self A0
      have ha1 : A1 * Real.log β ≤ |A1| * Real.log β := mul_le_mul_of_nonneg_right (le_abs_self A1) hlog0
      have ha1nn : 0 ≤ |A1| := abs_nonneg A1
      nlinarith only [ha0, ha1, ha1nn, hlog0]
    have h2 : ((ρ : ℝ) * C.Kplus) ^ pExp ρ * ((|A0| + 1 + (|A1| + 1) * (3 * Real.log β)) * β ^ (-pExp ρ)) ≤ 1 := by
      simpa only [PosPoly.eval_linear] using h1
    rw [Real.div_rpow hβ0.le (by positivity), le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
    have hmul : (A0 + A1 * Real.log β) * ((ρ : ℝ) * C.Kplus) ^ pExp ρ * β ^ (-pExp ρ) ≤ 1 := by
      have h3 : (A0 + A1 * Real.log β) * β ^ (-pExp ρ) ≤
          (|A0| + 1 + (|A1| + 1) * (3 * Real.log β)) * β ^ (-pExp ρ) :=
        mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hβ0.le _)
      have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (mul_nonneg hρ0.le hKp.le) (pExp ρ))
      have heq : (A0 + A1 * Real.log β) * ((ρ : ℝ) * C.Kplus) ^ pExp ρ * β ^ (-pExp ρ) =
          ((ρ : ℝ) * C.Kplus) ^ pExp ρ * ((A0 + A1 * Real.log β) * β ^ (-pExp ρ)) := by ring
      linarith only [heq, h2, h4]
    have hβp_pos : 0 < β ^ pExp ρ := Real.rpow_pos_of_pos hβ0 _
    have h5 := mul_le_mul_of_nonneg_right hmul hβp_pos.le
    rw [one_mul, mul_assoc, ← Real.rpow_add hβ0, neg_add_cancel, Real.rpow_zero, mul_one] at h5
    exact h5
  -- Threshold `β_fl` combining everything
  have hev : ∀ᶠ β in atTop,
      (β_g ≤ β ∧ β_F ≤ β ∧ βε ≤ β ∧ β_st ≤ β ∧ β_sm ≤ β ∧ max β_jc β_fd + 1 ≤ β ∧ β_hfs ≤ β ∧
        βmin ≤ β ∧ 8 * (ρ : ℝ) * C.Kplus ≤ β ∧ (1000 : ℝ) ≤ β) ∧
      -- `Ng(a) * β^{-p}` small enough for `hew`, `hδs`, `hbs`
      (Ng.eval (3 * Real.log β) * β ^ (-pExp ρ) ≤ η / (2 * (450 + Cconst + 1))) ∧
      ((Nref.mul Ng).eval (3 * Real.log β) * β ^ (-pExp ρ) ≤ η) ∧
      -- `B` large enough for `hlarge`, `hlam2`, `hexp`, `hlb`, `bh ≤ 2`, initial `flatBar ≥ 0`
      ((4 + 2 * |Real.log R'| + 4 + Cconst + 2) / η + (4 / η) * Real.log β ≤
          (β / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ) ∧
      ((10 + 2 * |Real.log (min (η * R' ^ 2) (R' / 4))| + 2 * |Real.log (2 * C.R / 8)|) + 6 * Real.log β ≤
          (β / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ) ∧
      ((20 + 2 * |Real.log (η / (ρ : ℝ))| + 2 * |Real.log C.Kminus|) / cκ + (10 / cκ) * Real.log β ≤
          (β / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ) ∧
      ((C.Kh + 2) * (2 * Real.log β) / β ≤ 1 / 2) ∧
      ((20 + 4 * |Real.log (3 * C.R)| + 2 * Real.log 50) + 8 * Real.log β ≤
          (β / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ) := by
    have hbase : ∀ᶠ β in atTop,
        β_g ≤ β ∧ β_F ≤ β ∧ βε ≤ β ∧ β_st ≤ β ∧ β_sm ≤ β ∧ max β_jc β_fd + 1 ≤ β ∧ β_hfs ≤ β ∧
        βmin ≤ β ∧ 8 * (ρ : ℝ) * C.Kplus ≤ β ∧ (1000 : ℝ) ≤ β := by
      filter_upwards [eventually_ge_atTop (max (max (max β_g β_F) (max βε β_st))
        (max (max (max β_sm (max β_jc β_fd + 1)) (max β_hfs βmin)) (max (8 * (ρ : ℝ) * C.Kplus) 1000)))] with β hb
      have h1 := (le_max_left _ _).trans hb
      have h2 := (le_max_right _ _).trans hb
      have h21 := (le_max_left _ _).trans h2
      have h22 := (le_max_right _ _).trans h2
      exact ⟨(le_max_left _ _).trans ((le_max_left _ _).trans h1),
        (le_max_right _ _).trans ((le_max_left _ _).trans h1),
        (le_max_left _ _).trans ((le_max_right _ _).trans h1),
        (le_max_right _ _).trans ((le_max_right _ _).trans h1),
        (le_max_left _ _).trans ((le_max_left _ _).trans h21),
        (le_max_right _ _).trans ((le_max_left _ _).trans h21),
        (le_max_left _ _).trans ((le_max_right _ _).trans h21),
        (le_max_right _ _).trans ((le_max_right _ _).trans h21),
        (le_max_left _ _).trans h22, (le_max_right _ _).trans h22⟩
    have hbh_lim : Tendsto (fun β : ℝ => (C.Kh + 2) * (2 * Real.log β) / β) atTop (𝓝 0) := by
      have h1 : Tendsto (fun β : ℝ => Real.log β / β) atTop (𝓝 0) := by
        simpa only [pow_one, id_eq] using (isLittleO_pow_log_id_atTop (n := 1)).tendsto_div_nhds_zero
      simpa only [mul_zero] using (h1.const_mul (2 * (C.Kh + 2))).congr fun β => by ring
    filter_upwards [hbase,
      hpoly_small Ng (η / (2 * (450 + Cconst + 1))) (by positivity),
      hpoly_small (Nref.mul Ng) η hη0,
      hlog_over_B ((4 + 2 * |Real.log R'| + 4 + Cconst + 2) / η) (4 / η),
      hlog_over_B (10 + 2 * |Real.log (min (η * R' ^ 2) (R' / 4))| + 2 * |Real.log (2 * C.R / 8)|) 6,
      hlog_over_B ((20 + 2 * |Real.log (η / (ρ : ℝ))| + 2 * |Real.log C.Kminus|) / cκ) (10 / cκ),
      hbh_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hlog_over_B (20 + 4 * |Real.log (3 * C.R)| + 2 * Real.log 50) 8]
      with β h0 h1 h2 h3 h4 h5 h6 h7
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨β_fl, hβ_fl⟩ := eventually_atTop.mp hev
  refine ⟨max β_fl βmin, le_max_right _ _, ?_⟩
  intro F₀ T₀ F T τinf y hβ₀ hF₀ hT₀ hβ_ge hKlo hKhi hτ0 hα hCtx hTraj hTube hH2 hChart hτlim s hs X hX
  have hβfl0 : β_fl ≤ y.β 0 := (le_max_left _ _).trans hβ_ge
  have h0_all := hβ_fl (y.β 0) hβfl0
  -- Gauge bounds on `Ici 0`
  obtain ⟨hβ_mono, hK_bd, hspd_bd, hgauge_bd⟩ :=
    hGauge F T τinf y h0_all.1.1 hKlo hKhi hTraj hTube hChart
  -- Global fuel cap `0 ≤ F τ Z ≤ Fs = 8 C.Kplus`
  have hF0_bd : ∀ Z, 0 ≤ F₀ Z ∧ F₀ Z ≤ Fs := by
    have hctx1 := hCtx 1 one_pos
    have hh0 : |y.h 0| ≤ 1 / 4 := by
      have hm := (hTraj.1.1 0 (mem_Ici.mpr le_rfl)).2.2.2
      dsimp only [ChartTraj.state] at hm
      exact abs_le.mpr ⟨by linarith only [hm.1], by linarith only [hm.2.1]⟩
    obtain ⟨α, hα_rng, hα_eq⟩ := hα
    exact hF_init_bd F₀ F T y hβ₀ hF₀ h0_all.1.2.1 hKlo hKhi hτ0 hh0
      (fun Z => hctx1.sol.initial_F Z) ⟨α, hα_rng, fun Z => (hα_eq Z).1⟩ (hH2 0 le_rfl 0 ⟨le_rfl, le_rfl⟩).1
  have hF_glob : ∀ τ ∈ Ico 0 τinf, ∀ Z, 0 ≤ F τ Z ∧ F τ Z ≤ Fs :=
    global_fuel_bound_of_chart hν0 hτlim hF0_bd hCtx
  -- Reduce to `X ≥ 2 * C.R` by evenness of `T`
  have hT_even : T (y.τ s) X = T (y.τ s) |X| := by
    have hctx := hCtx (s + 1) (by linarith)
    have hτ_mem : y.τ s ∈ Ico 0 (y.τ ((s + 1) + 1)) := by
      have h1 := hctx.τ_mem s ⟨hs, by linarith⟩
      exact ⟨h1.1, h1.2⟩
    rcases le_total 0 X with hXnn | hXnp
    · rw [abs_of_nonneg hXnn]
    · rw [abs_of_nonpos hXnp, hctx.even_T (y.τ s) hτ_mem X]
  rw [hT_even]
  set Xp := |X|
  have hXp : 4 * R' ≤ Xp := by dsimp only [R']; linarith
  -- At `s = 0`, `T 0 Xp = T₀ Xp = 0 ≤ (1 - 1/(2ρ)) Θ 0`
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have hctx1 := hCtx 1 one_pos
    rw [hτ0, hctx1.sol.initial_T Xp]
    obtain ⟨α, _, hα_eq⟩ := hα
    rw [(hα_eq Xp).2]; unfold familyT0
    rw [hχ.2.2.2.2 Xp (by rwa [abs_of_nonneg (abs_nonneg X)]), zero_mul]
    have hΘ0 : 0 < (y.state 0).Theta ρ := (DynCold.theta_facts hρ
      (by change (0 : ℝ) < y.β 0; linarith [hChart.β_gt_one 0 le_rfl]) (hChart.K_pos le_rfl)).1
    have hfac : 0 ≤ 1 - 1 / (2 * (ρ : ℝ)) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    exact mul_nonneg hfac hΘ0.le
  -- Now `s > 0`: define the flattened barrier `Tb` with `R' = C.R / 2` and `δ' = 2 δ`
  let Θf : ℝ → ℝ := fun t => (y.state t).Theta ρ
  let Wf : ℝ → ℝ := fun t => calW (y.β t)
  let hf : ℝ → ℝ := y.h
  let lamf : ℝ → ℝ := fun t => (y.state t).lam ρ
  let δf : ℝ → ℝ := fun t => Nδ'.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ)
  let bhf : ℝ → ℝ := fun t => cutPoint C.Kh (refP ν (y.β t))
  let af : ℝ → ℝ := fun t => refA ν (y.β t)
  let aeff_f : ℝ → ℝ := fun t => y.aEff ν t
  let ef : ℝ → ℝ := fun t => (y.state t).speedE ν ρ
  let Pbf : ℝ → ℝ := fun t => refP ν (y.β t)
  let w0f : ℝ → ℝ → ℝ := fun t z => profW ν (y.β t) z
  let w1f : ℝ → ℝ → ℝ := fun t z => profW' ν (y.β t) z
  let w2f : ℝ → ℝ → ℝ := fun t z => deriv (profW' ν (y.β t)) z
  let w0dotf : ℝ → ℝ → ℝ := fun t z => refSdotV ν (y.β t) z
  let Tb : ℝ → ℝ → ℝ := flatBar R' (ρ : ℝ) Θf Wf hf lamf δf bhf w0f
  -- Useful facts at ANY `t ≥ 0`
  have hlogP_le_2logβ : ∀ t ≥ 0, Real.log (Pbf t) ≤ 2 * Real.log (y.β t) := fun t ht => by
    have hall := hβ_fl (y.β t) (hβfl0.trans (hβ_mono t ht))
    have hst := hSt (y.β t) hall.1.2.2.2.1 ν hν
    have hβ0 : 0 < y.β t := by linarith only [hall.1.2.2.2.2.2.2.2.2.2]
    have hP0 : 0 < Pbf t := by change 0 < refP ν (y.β t); linarith only [hst.2.2.2.2.2.2.2.1]
    have hP_le : Pbf t ≤ 6 * y.β t * Real.log (y.β t) := by
      change refP ν (y.β t) ≤ _; nlinarith only [hst.2.2.2.2.2.2.1, hst.2.2.1, hβ0]
    have h6l : 6 * Real.log (y.β t) ≤ y.β t := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < y.β t / 12)
      have h2 : Real.log (y.β t / 12) = Real.log (y.β t) - Real.log 12 := Real.log_div hβ0.ne' (by norm_num)
      have h3 : Real.log 12 ≤ 3 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have : Real.exp (3 : ℝ) = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        have h27 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
        exact (by norm_num : (12 : ℝ) ≤ (2.7 : ℝ) ^ 3).trans h27
      linarith only [h1, h2, h3, hall.1.2.2.2.2.2.2.2.2.2]
    have hP_sq : Pbf t ≤ (y.β t) ^ 2 := by nlinarith only [hP_le, h6l, hβ0]
    have h := Real.log_le_log hP0 hP_sq
    rw [Real.log_pow] at h; push_cast at h; exact h
  have hbh_bounds : ∀ t ≥ 0, 1 / 2 ≤ bhf t ∧ bhf t ≤ 2 := fun t ht => by
    have hall := hβ_fl (y.β t) (hβfl0.trans (hβ_mono t ht))
    have hst := hSt (y.β t) hall.1.2.2.2.1 ν hν
    have hβ0 : 0 < y.β t := by linarith only [hall.1.2.2.2.2.2.2.2.2.2]
    have hP0 : 0 < Pbf t := by change 0 < refP ν (y.β t); linarith only [hst.2.2.2.2.2.2.2.1]
    have hPβ : y.β t ≤ Pbf t := hst.2.2.2.2.2.1
    have hc0 := innerC0_bounds
    have hlog1 : 1 ≤ Real.log (y.β t) := by
      have := Real.log_le_log (Real.exp_pos 1)
        (Real.exp_one_lt_d9.le.trans (by linarith only [hall.1.2.2.2.2.2.2.2.2.2] : (2.7182818286 : ℝ) ≤ y.β t))
      rwa [Real.log_exp] at this
    have hlogP0 : 0 ≤ Real.log (Pbf t) := Real.log_nonneg (by linarith only [hPβ, hall.1.2.2.2.2.2.2.2.2.2])
    have hlogP2 := hlogP_le_2logβ t ht
    have hdiv : |C.Kh * Real.log (Pbf t) - innerC0| / Pbf t ≤ 1 / 2 := by
      have hnum : |C.Kh * Real.log (Pbf t) - innerC0| ≤ (C.Kh + 2) * (2 * Real.log (y.β t)) := by
        have ht1 := abs_sub (C.Kh * Real.log (Pbf t)) innerC0
        have ha : |C.Kh * Real.log (Pbf t)| ≤ C.Kh * (2 * Real.log (y.β t)) := by
          rw [abs_mul, abs_of_pos hKh0, abs_of_nonneg hlogP0]
          exact mul_le_mul_of_nonneg_left hlogP2 hKh0.le
        have hb : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
        nlinarith only [ht1, ha, hb, hlog1]
      calc |C.Kh * Real.log (Pbf t) - innerC0| / Pbf t
          ≤ (C.Kh + 2) * (2 * Real.log (y.β t)) / y.β t :=
            (div_le_div_of_nonneg_right hnum hP0.le).trans
              (div_le_div_of_nonneg_left (by nlinarith only [hKh0, hlog1]) hβ0 hPβ)
        _ ≤ 1 / 2 := hall.2.2.2.2.2.2.1
    have h2' : |(C.Kh * Real.log (Pbf t) - innerC0) / Pbf t| ≤ 1 / 2 := by rwa [abs_div, abs_of_pos hP0]
    unfold bhf cutPoint
    constructor <;> linarith only [(abs_le.mp h2').1, (abs_le.mp h2').2]
  have hlam_small : ∀ t ≥ 0, lamf t ^ 2 ≤ min (η * R' ^ 2) (R' / 4) ∧
      lamf t ≤ 2 * C.R / 8 ∧ lamf t ^ 2 ≤ η * af t * R' ^ 2 := fun t ht => by
    have hall := hβ_fl (y.β t) (hβfl0.trans (hβ_mono t ht))
    have hst := hSt (y.β t) hall.1.2.2.2.1 ν hν
    have hβ0 : 0 < y.β t := by linarith only [hall.1.2.2.2.2.2.2.2.2.2]
    have hB_ge : (y.β t / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ ≤ (y.state t).B ρ := by
      unfold ChartState.B chartB
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left hβ0.le (mul_pos hρ0 (hChart.K_pos ht))
          (mul_le_mul_of_nonneg_left (hK_bd t ht).2 hρ0.le))
        (by linarith)
    have hcalW_le : calW (y.β t) ≤ 4 * Real.log (y.β t) := by
      unfold calW
      have hlog0 : 0 < Real.log (y.β t) := Real.log_pos (by linarith only [hall.1.2.2.2.2.2.2.2.2.2])
      have := Real.log_le_sub_one_of_pos hlog0
      linarith only [this]
    have hA_le2 : (y.state t).A ≤ 2 := (hChart.A_bounds t ht).2
    have hh_le : 2 * y.h t ≤ 1 := by
      have hm := (hTraj.1.1 t (mem_Ici.mpr ht)).2.2.2
      dsimp only [ChartTraj.state] at hm
      linarith only [hm.2.1]
    have hlam_sq_eq : lamf t ^ 2 = Real.exp (calW (y.β t) - (y.state t).B ρ + 2 * y.h t) := by
      dsimp only [lamf]; rw [chartState_lam_sq]; unfold ChartState.A
      dsimp only [ChartTraj.state]; rw [← Real.exp_add]; congr 1; ring
    have hm_pos : 0 < min (η * R' ^ 2) (R' / 4) := lt_min (by positivity) (by positivity)
    have h1 : lamf t ^ 2 ≤ min (η * R' ^ 2) (R' / 4) := by
      rw [hlam_sq_eq, ← Real.exp_log hm_pos]
      apply Real.exp_le_exp.mpr
      have hB_big := hall.2.2.2.2.1.trans hB_ge
      have habs : -Real.log (min (η * R' ^ 2) (R' / 4)) ≤ |Real.log (min (η * R' ^ 2) (R' / 4))| :=
        neg_le_abs _
      have habs1nn : 0 ≤ |Real.log (min (η * R' ^ 2) (R' / 4))| := abs_nonneg _
      have habs2 : 0 ≤ |Real.log (2 * C.R / 8)| := abs_nonneg _
      have hlog0 : 0 ≤ Real.log (y.β t) := Real.log_nonneg (by linarith only [hall.1.2.2.2.2.2.2.2.2.2])
      linarith only [hcalW_le, hh_le, hB_big, habs, habs1nn, habs2, hlog0]
    have h2 : lamf t ≤ 2 * C.R / 8 := by
      have hlam_pos : 0 < lamf t := Real.exp_pos _
      have hlog_lam : Real.log (lamf t) = (calW (y.β t) - (y.state t).B ρ) / 2 + y.h t := Real.log_exp _
      rw [← Real.exp_log hlam_pos, ← Real.exp_log (by positivity : (0 : ℝ) < 2 * C.R / 8)]
      apply Real.exp_le_exp.mpr
      rw [hlog_lam]
      have hB_big := hall.2.2.2.2.1.trans hB_ge
      have habs : -Real.log (2 * C.R / 8) ≤ |Real.log (2 * C.R / 8)| := neg_le_abs _
      have habs1 : 0 ≤ |Real.log (min (η * R' ^ 2) (R' / 4))| := abs_nonneg _
      have hlog0 : 0 ≤ Real.log (y.β t) := Real.log_nonneg (by linarith only [hall.1.2.2.2.2.2.2.2.2.2])
      linarith only [hcalW_le, hh_le, hB_big, habs, habs1, hlog0]
    have h3 : lamf t ^ 2 ≤ η * af t * R' ^ 2 := by
      have ha1 : 1 ≤ af t := by change 1 ≤ refA ν (y.β t); linarith only [hst.1]
      have hηR : 0 ≤ η * R' ^ 2 := by positivity
      calc lamf t ^ 2 ≤ η * R' ^ 2 := h1.trans (min_le_left _ _)
        _ ≤ η * af t * R' ^ 2 := by nlinarith only [ha1, hηR]
    exact ⟨h1, h2, h3⟩
  -- Check `hot_flat_theorem` hypotheses at EVERY interior time `t > 0`
  have hflat_at : ∀ t > 0,
      ∀ Z ≥ 4 * R',
        (1 - 1 / (ρ : ℝ)) / 2 * Θf t ≤ Tb t Z ∧
        Tb t Z ≤ (1 - 1 / (2 * (ρ : ℝ))) * Θf t ∧
        ∃ Ts : ℝ, ∃ TX : ℝ → ℝ, ∃ TXX : ℝ,
          HasDerivAt (fun σ => Tb σ Z) Ts t ∧
          (∀ᶠ Z' in 𝓝 Z, HasDerivAt (Tb t) (TX Z') Z') ∧
          HasDerivAt TX TXX Z ∧
          0 < Ts / lamf t ^ 2 - TXX - Fs * Real.exp (Tb t Z ^ (ρ : ℝ)) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.le
    have hall := hβ_fl (y.β t) (hβfl0.trans (hβ_mono t ht0))
    have hst := hSt (y.β t) hall.1.2.2.2.1 ν hν
    have hβ0 : 0 < y.β t := by linarith only [hall.1.2.2.2.2.2.2.2.2.2]
    have hβ1 : 1 < y.β t := by linarith only [hall.1.2.2.2.2.2.2.2.2.2]
    have hK0 : 0 < y.K t := hChart.K_pos ht0
    have ha0 : 0 < af t := by change 0 < refA ν (y.β t); linarith only [hst.1]
    have ha1 : 1 ≤ af t := by change 1 ≤ refA ν (y.β t); linarith only [hst.1]
    have hIci_mem : Ici (0 : ℝ) ∈ 𝓝 t := Filter.mem_of_superset (Ioi_mem_nhds ht) Ioi_subset_Ici_self
    have hdβ : HasDerivAt y.β ((y.state t).phiBeta ν ρ) t :=
      (hTraj.1.2.2.2.2.2.2.2.1 t ht0).hasDerivAt hIci_mem
    have hdK : HasDerivAt y.K ((y.state t).phiK ν) t :=
      (hTraj.1.2.2.2.2.2.2.2.2.1 t ht0).hasDerivAt hIci_mem
    obtain ⟨hs', hdh'⟩ := hTraj.1.2.2.2.2.2.2.2.2.2.1 t ht0
    have hdh : HasDerivAt y.h hs' t := hdh'.hasDerivAt hIci_mem
    have hcvel_eq : y.cVelOn ν (Ici 0) t = y.cVel ν t := ChartTraj.cVelOn_eq_cVel_of_mem_nhds hIci_mem
    have hgauge_t : |(y.state t).b| + |y.h t| + |y.cVel ν t| ≤
        Ng.eval (af t) * (sc.M0.eval (af t) * (y.β t) ^ (1 - pExp ρ)) := by
      rw [← hcvel_eq]; exact hgauge_bd t ht0
    have href_t := hRef_ε y t hall.1.2.2.1 (hK_bd t ht0).1 (hK_bd t ht0).2
      (hspd_bd t ht0).1 (hspd_bd t ht0).2 hgauge_t hdβ hdK hdh.differentiableAt
    obtain ⟨hΘ0, hq_eq, hΘB⟩ := DynCold.theta_facts hρ hβ0 hK0
    obtain ⟨-, hlam_d, ⟨Θs, hΘ_d⟩, ⟨Ws, hW_d⟩⟩ :=
      DynCold.chart_derivs hρ y hβ1 hK0 (hChart.small_W t ht0) hdβ hdK hdh
    have hlam_d' : HasDerivAt lamf (-(aeff_f t * lamf t)) t := by
      refine hlam_d.congr_deriv ?_
      dsimp only [aeff_f, lamf, ChartTraj.aEff, ChartTraj.cVel, ChartState.a, ChartState.lam, ChartState.B,
        ChartTraj.state]
      rw [hdh.deriv]
    have hchart_t : ∀ᶠ σ in 𝓝 t, lamf σ ^ 2 = Real.exp (Wf σ - Θf σ ^ (ρ : ℝ) + 2 * hf σ) := by
      filter_upwards [hIci_mem] with σ hσ
      have hβσ : 0 < y.β σ := by linarith [hChart.β_gt_one σ hσ]
      have hKσ : 0 < y.K σ := hChart.K_pos hσ
      have hBσ := (DynCold.theta_facts hρ hβσ hKσ).2.2
      dsimp only [lamf, Wf, Θf, hf]
      rw [chartState_lam_sq]; unfold ChartState.A ChartState.B ChartState.Theta
      dsimp only [ChartTraj.state]
      rw [← Real.exp_add, ← hBσ]; congr 1; ring
    have hWh_d : HasDerivAt (fun σ => Wf σ + 2 * hf σ) (Ws + 2 * hs') t := hW_d.add (hdh.const_mul 2)
    have hWh_eq : Ws + 2 * hs' = deriv (fun σ => (y.state σ).Wh) t := hWh_d.deriv.symm
    have hδ_d : HasDerivAt δf (deriv δf t) t := href_t.2.2.2.2.2.2.2.1.2.2.1.hasDerivAt
    have hbh_d : HasDerivAt bhf (deriv bhf t) t := href_t.2.2.2.2.2.2.2.1.2.2.2.hasDerivAt
    have hbh_t := hbh_bounds t ht0
    have hlam_t := hlam_small t ht0
    have hlb : lamf t * bhf t ≤ 2 * R' := by
      have h2R : 2 * C.R / 8 = R' / 2 := by dsimp only [R']; ring
      have h1 : lamf t ≤ R' / 2 := by linarith only [hlam_t.2.1, h2R]
      have hlam_nn : 0 ≤ lamf t := (Real.exp_pos _).le
      nlinarith only [h1, hbh_t.2, hR', hlam_nn]
    have hw_t : ∀ z, bhf t < z → HasDerivAt (w0f t) (w1f t z) z ∧ HasDerivAt (w1f t) (w2f t z) z := by
      intro z _
      have hsm_t := hSm ν hν (y.β t) hall.1.2.2.2.2.1
      have hd1 : HasDerivAt (profW ν (y.β t)) (profW' ν (y.β t) z) z := (hsm_t.1 z).2.2.1
      have hw'_eq : profW' ν (y.β t) = deriv (profW ν (y.β t)) := funext fun r => (hsm_t.1 r).2.2.1.deriv.symm
      have hw'_diff : DifferentiableAt ℝ (profW' ν (y.β t)) z := by
        rw [hw'_eq]; exact ((contDiff_infty_iff_deriv.mp hsm_t.2.2).2.differentiable (by simp) z)
      exact ⟨hd1, hw'_diff.hasDerivAt⟩
    have href_ann : ∀ z, 4 * R' / lamf t ≤ z → z ≤ 6 * R' / lamf t →
        HasFDerivAt (fun p : ℝ × ℝ => w0f p.1 p.2)
          ((ef t * w0dotf t z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            w1f t z • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, z) ∧
        |w0f t z - Wf t - 2 * hf t + Θf t ^ (ρ : ℝ) - 2 * Real.log (Pbf t) +
          2 * Real.log (lamf t * z)| ≤ Cconst ∧
        |w1f t z| + z * |w2f t z| ≤ Cconst / z ∧ |z * w1f t z + 2| ≤ η / 4 ∧
        |ef t * w0dotf t z| ≤ η * af t / 2 := by
      intro z hz1 hz2
      have hrt := href_t.1 z ⟨hz1, hz2⟩
      have hz_ge3 : 3 ≤ z := by
        have h2R : 4 * R' = 2 * C.R := by dsimp only [R']; ring
        have hlam_pos : 0 < lamf t := Real.exp_pos _
        have h1 : 8 ≤ 4 * R' / lamf t := by
          rw [h2R, le_div_iff₀ hlam_pos]; linarith only [hlam_t.2.1]
        linarith only [h1, hz1]
      have hfd := hFD ν hν y.β t (ef t) z
        (by have := hall.1.2.2.2.2.2.1; linarith [le_max_right β_jc β_fd])
        (by linarith only [hz_ge3] : (0 : ℝ) < z) hdβ
      have hdep : |w0f t z - Wf t - 2 * hf t + Θf t ^ (ρ : ℝ) - 2 * Real.log (Pbf t) +
          2 * Real.log (lamf t * z)| ≤ Cconst := by
        have h1 := hrt.1
        unfold ChartState.yh ChartState.Wh ChartState.P ChartState.B at h1
        dsimp only [w0f, Wf, hf, Θf, Pbf, lamf, ChartState.Theta, ChartTraj.state] at h1 ⊢
        rw [hΘB]
        convert h1 using 2; ring
      have hε_le : ε ≤ η / 4 := (min_le_left _ _).trans (min_le_left _ _)
      have hew : |ef t * w0dotf t z| ≤ η * af t / 2 := by
        have hspd_le : ef t ≤ Ng.eval (3 * Real.log (y.β t)) * (y.β t) ^ (-pExp ρ) :=
          (hspd_bd t ht0).2.trans (mul_le_mul_of_nonneg_right (Ng.eval_mono ha0.le hst.2.2.1)
            (Real.rpow_nonneg hβ0.le _))
        have hspd_sm : ef t ≤ η / (2 * (450 + Cconst + 1)) := hspd_le.trans hall.2.1
        rw [abs_mul, abs_of_nonneg (hspd_bd t ht0).1]
        have h1 : ef t * |w0dotf t z| ≤ (η / (2 * (450 + Cconst + 1))) * Cconst :=
          mul_le_mul hspd_sm hrt.2.2.2 (abs_nonneg _) (by positivity)
        have h2 : (η / (2 * (450 + Cconst + 1))) * Cconst ≤ η / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
          nlinarith only [hη0, hCconst_pos]
        nlinarith only [h1, h2, ha1, hη0]
      exact ⟨hfd, hdep, hrt.2.1, hrt.2.2.1.trans hε_le, hew⟩
    have haeff_t : |aeff_f t - af t| ≤ η * af t := by
      have h1 : |aeff_f t / af t - 1| ≤ η := href_t.2.1.trans ((min_le_left _ _).trans (min_le_left _ _) |>.trans (by linarith only [hη0]))
      have heq : aeff_f t - af t = af t * (aeff_f t / af t - 1) := by field_simp [ha0.ne']
      rw [heq, abs_mul, abs_of_pos ha0, mul_comm]
      exact mul_le_mul_of_nonneg_right h1 ha0.le
    have hWh_t : |Ws + 2 * hs'| ≤ η * af t := by
      rw [hWh_eq]
      exact href_t.2.2.1.trans (mul_le_mul_of_nonneg_right
        ((min_le_left _ _).trans (min_le_left _ _) |>.trans (by linarith only [hη0])) ha0.le)
    have hδ0_t : 0 ≤ δf t := mul_nonneg (Nδ'.eval_nonneg ha0.le) (Real.rpow_nonneg hβ0.le _)
    have hδ1_t : δf t ≤ 1 := href_t.2.2.2.2.1.trans ((min_le_right _ _).trans (by norm_num))
    have hδs_t : |deriv δf t| ≤ η * af t / 2 := by
      have h1 := href_t.2.2.2.2.2.1
      have hspd_sm : ef t ≤ η / (2 * (450 + Cconst + 1)) :=
        ((hspd_bd t ht0).2.trans (mul_le_mul_of_nonneg_right (Ng.eval_mono ha0.le hst.2.2.1)
          (Real.rpow_nonneg hβ0.le _))).trans hall.2.1
      have h2 : Cconst * ef t * δf t ≤ Cconst * (η / (2 * (450 + Cconst + 1))) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hspd_sm hCconst_pos.le) hδ1_t hδ0_t (by positivity)
      have h3 : Cconst * (η / (2 * (450 + Cconst + 1))) * 1 ≤ η / 2 := by
        rw [mul_one, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
        nlinarith only [hη0, hCconst_pos]
      nlinarith only [h1, h2, h3, ha1, hη0]
    have hbs_t : |deriv bhf t / bhf t| ≤ η * af t := by
      have h1 := href_t.2.2.2.2.2.2.1
      have h2 : Nref.eval (af t) * ef t ≤ (Nref.mul Ng).eval (3 * Real.log (y.β t)) * (y.β t) ^ (-pExp ρ) := by
        calc Nref.eval (af t) * ef t
            ≤ Nref.eval (af t) * (Ng.eval (af t) * (y.β t) ^ (-pExp ρ)) :=
              mul_le_mul_of_nonneg_left (hspd_bd t ht0).2 (Nref.eval_nonneg ha0.le)
          _ = (Nref.mul Ng).eval (af t) * (y.β t) ^ (-pExp ρ) := by rw [PosPoly.eval_mul]; ring
          _ ≤ (Nref.mul Ng).eval (3 * Real.log (y.β t)) * (y.β t) ^ (-pExp ρ) :=
              mul_le_mul_of_nonneg_right ((Nref.mul Ng).eval_mono ha0.le hst.2.2.1) (Real.rpow_nonneg hβ0.le _)
      have h3 := h1.trans (h2.trans hall.2.2.1)
      nlinarith only [h3, ha1, hη0]
    have hB_ge : (y.β t / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ ≤ Θf t ^ (ρ : ℝ) := by
      dsimp only [Θf, ChartState.Theta, ChartTraj.state]
      rw [hΘB]; unfold chartB
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left hβ0.le (mul_pos hρ0 hK0)
          (mul_le_mul_of_nonneg_left (hK_bd t ht0).2 hρ0.le))
        (by linarith)
    have hlarge_t : 2 * |Real.log (Pbf t)| + 2 * |Real.log R'| + 4 + Cconst + 2 ≤ η * Θf t ^ (ρ : ℝ) := by
      have hlogP_nn : 0 ≤ Real.log (Pbf t) :=
        Real.log_nonneg (by linarith only [hst.2.2.2.2.2.1, hall.1.2.2.2.2.2.2.2.2.2])
      have hlogP_abs : |Real.log (Pbf t)| ≤ 2 * Real.log (y.β t) := by
        rw [abs_of_nonneg hlogP_nn]; exact hlogP_le_2logβ t ht0
      have hB_big := hall.2.2.2.1.trans hB_ge
      have hmul := mul_le_mul_of_nonneg_left hB_big hη0.le
      rw [mul_add, mul_div_cancel₀ _ hη0.ne', ← mul_assoc, mul_div_cancel₀ _ hη0.ne'] at hmul
      linarith only [hlogP_abs, hmul]
    have hexp_t : (ρ : ℝ) * Θf t ^ ((ρ : ℝ) - 1) *
        Real.exp (Wf t + 2 * hf t - (1 - (1 - 1 / (2 * (ρ : ℝ))) ^ (ρ : ℝ)) * Θf t ^ (ρ : ℝ)) ≤ η * af t := by
      have hq_le : (ρ : ℝ) * Θf t ^ ((ρ : ℝ) - 1) ≤ y.β t / (C.Kminus / 2) := by
        dsimp only [Θf, ChartState.Theta, ChartTraj.state]
        rw [← hq_eq]
        exact div_le_div_of_nonneg_left hβ0.le (by positivity) (hK_bd t ht0).1
      have hcalW_le : Wf t ≤ 4 * Real.log (y.β t) := by
        unfold Wf calW
        have hlog0 : 0 < Real.log (y.β t) := Real.log_pos hβ1
        linarith only [Real.log_le_sub_one_of_pos hlog0]
      have hh_le : 2 * hf t ≤ 1 := by
        have hm := (hTraj.1.1 t (mem_Ici.mpr ht0)).2.2.2
        dsimp only [ChartTraj.state] at hm
        linarith only [hm.2.1]
      have hlog1 : 1 ≤ Real.log (y.β t) := by
        have := Real.log_le_log (Real.exp_pos 1)
          (Real.exp_one_lt_d9.le.trans (by linarith only [hall.1.2.2.2.2.2.2.2.2.2] : (2.7182818286 : ℝ) ≤ y.β t))
        rwa [Real.log_exp] at this
      have h1 : (ρ : ℝ) * Θf t ^ ((ρ : ℝ) - 1) * Real.exp (Wf t + 2 * hf t - cκ * Θf t ^ (ρ : ℝ)) ≤
          Real.exp (Real.log (y.β t) - Real.log (C.Kminus / 2) + Wf t + 2 * hf t - cκ * Θf t ^ (ρ : ℝ)) := by
        have he : y.β t / (C.Kminus / 2) = Real.exp (Real.log (y.β t) - Real.log (C.Kminus / 2)) := by
          rw [Real.exp_sub, Real.exp_log hβ0, Real.exp_log (by positivity)]
        calc (ρ : ℝ) * Θf t ^ ((ρ : ℝ) - 1) * Real.exp (Wf t + 2 * hf t - cκ * Θf t ^ (ρ : ℝ))
            ≤ Real.exp (Real.log (y.β t) - Real.log (C.Kminus / 2)) *
                Real.exp (Wf t + 2 * hf t - cκ * Θf t ^ (ρ : ℝ)) := by
              rw [← he]; exact mul_le_mul_of_nonneg_right hq_le (Real.exp_pos _).le
          _ = Real.exp (Real.log (y.β t) - Real.log (C.Kminus / 2) + Wf t + 2 * hf t - cκ * Θf t ^ (ρ : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
      refine h1.trans ?_
      have htarget : Real.exp (Real.log (η / (ρ : ℝ))) ≤ η * af t := by
        rw [Real.exp_log (by positivity)]
        have h2 : η / (ρ : ℝ) ≤ η := div_le_self hη0.le (by linarith only [hρ2])
        nlinarith only [h2, ha1, hη0]
      refine (Real.exp_le_exp.mpr ?_).trans htarget
      have hB_big := hall.2.2.2.2.2.1.trans hB_ge
      have hmul := mul_le_mul_of_nonneg_left hB_big hcκ_pos.le
      rw [mul_add, mul_div_cancel₀ _ hcκ_pos.ne', ← mul_assoc, mul_div_cancel₀ _ hcκ_pos.ne'] at hmul
      have hlogK : -Real.log (C.Kminus / 2) ≤ |Real.log C.Kminus| + 1 := by
        rw [Real.log_div hKm.ne' two_ne_zero]
        have h2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
        linarith only [neg_le_abs (Real.log C.Kminus), h2]
      have hlogη : -Real.log (η / (ρ : ℝ)) ≤ |Real.log (η / (ρ : ℝ))| := neg_le_abs _
      linarith only [hcalW_le, hh_le, hmul, hlogK, hlogη, hlog1, abs_nonneg (Real.log (η / (ρ : ℝ))),
        abs_nonneg (Real.log C.Kminus)]
    obtain ⟨_, hX_res⟩ := @hflat t Θs Ws hs' (deriv δf t) (deriv bhf t)
      Θf Wf hf lamf δf bhf af aeff_f ef Pbf w0f w1f w2f w0dotf
      hΘ0 hΘ_d (Real.exp_pos _) hlam_d' hchart_t hW_d hdh hδ_d hbh_d
      (by linarith only [hbh_t.1]) hlb hw_t href_ann ha1 haeff_t hWh_t
      hδ0_t hδ1_t hδs_t hbs_t hlarge_t hlam_t.2.2 hexp_t
    intro Z hZ
    obtain ⟨hF1, hF2, Ts, TX, TXX, hTs, hTX, hTXX, _, _, hsup⟩ := hX_res Z hZ
    exact ⟨hF1, hF2, Ts, TX, TXX, hTs, hTX, hTXX, hsup⟩
  -- Apply `chart_temperature_comparison` on `[0, s]` with fixed half-line `ℓ(t) ≡ 4 * R' = 2 * C.R`!
  have hctx := hCtx s hs_pos
  -- Linear extension of `y.τ` for `t < 0` so `HasDerivAt τc (lamf t ^ 2) t` holds at `t = 0` too
  let τc : ℝ → ℝ := fun t => if 0 ≤ t then y.τ t else y.τ 0 + lamf 0 ^ 2 * t
  have hτc_eq : ∀ t ≥ 0, τc t = y.τ t := fun t ht => by dsimp only [τc]; split_ifs <;> [rfl; contradiction]
  have hτc_deriv : ∀ t ∈ Icc (0 : ℝ) s, HasDerivAt τc (lamf t ^ 2) t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have hdR : HasDerivWithinAt τc (lamf 0 ^ 2) (Ici 0) 0 := by
        have h1 : HasDerivWithinAt y.τ (lamf 0 ^ 2) (Ici 0) 0 := hTraj.1.2.2.2.2.2.2.2.2.2.2.2.1 0 (mem_Ici.mpr le_rfl)
        exact h1.congr (fun r hr => hτc_eq r hr) (hτc_eq 0 le_rfl)
      have hdL : HasDerivWithinAt τc (lamf 0 ^ 2) (Iic 0) 0 := by
        have hlin : HasDerivAt (fun r => y.τ 0 + lamf 0 ^ 2 * r) (lamf 0 ^ 2) 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (lamf 0 ^ 2)).const_add (y.τ 0)
        refine hlin.hasDerivWithinAt.congr (fun r hr => ?_) (by simp [τc])
        rcases eq_or_lt_of_le (mem_Iic.mp hr) with rfl | hrlt
        · simp [τc]
        · dsimp only [τc]; split_ifs with h
          · exact absurd hrlt (not_lt.mpr h)
          · rfl
      have hunion := hdL.union hdR
      rw [Iic_union_Ici] at hunion
      exact hunion.hasDerivAt Filter.univ_mem
    · have hmem : Ici (0 : ℝ) ∈ 𝓝 t := Filter.mem_of_superset (Ioi_mem_nhds ht_pos) Ioi_subset_Ici_self
      have h1 : HasDerivAt y.τ (lamf t ^ 2) t :=
        (hTraj.1.2.2.2.2.2.2.2.2.2.2.2.1 t ht.1).hasDerivAt hmem
      exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun r hr => hτc_eq r hr)
  -- Continuity and boundedness of `Tb` on `Icc 0 s ×ˢ Ici (4 * R')`
  have hcβ_s : ContinuousOn y.β (Icc 0 s) := hTraj.1.2.2.1.mono fun t (ht : t ∈ Icc 0 s) => mem_Ici.mpr ht.1
  have hcK_s : ContinuousOn y.K (Icc 0 s) := hTraj.1.2.2.2.1.mono fun t (ht : t ∈ Icc 0 s) => mem_Ici.mpr ht.1
  have hch_s : ContinuousOn hf (Icc 0 s) := hTraj.1.2.2.2.2.1.mono fun t (ht : t ∈ Icc 0 s) => mem_Ici.mpr ht.1
  have hcW_s : ContinuousOn Wf (Icc 0 s) := fun t ht => by
    have hβ1 : 1 < y.β t := hChart.β_gt_one t ht.1
    have hlog0 : 0 < Real.log (y.β t) := Real.log_pos hβ1
    exact (((Real.continuousAt_log (by linarith)).const_mul 2).add
      (((Real.continuousAt_log hlog0.ne').comp (Real.continuousAt_log (by linarith))).const_mul 2)).comp_continuousWithinAt
      (hcβ_s t ht)
  have hlam_cont : ContinuousOn lamf (Icc 0 s) := by
    have hcB : ContinuousOn (fun t => (y.state t).B ρ) (Icc 0 s) := fun t ht => by
      have hβ0 : 0 < y.β t := by linarith [hChart.β_gt_one t ht.1]
      have hK0 : 0 < y.K t := hChart.K_pos ht.1
      have hq : ContinuousWithinAt (fun r => y.β r / ((ρ : ℝ) * y.K r)) (Icc 0 s) t :=
        (hcβ_s t ht).div (continuousWithinAt_const.mul (hcK_s t ht)) (mul_pos hρ0 hK0).ne'
      exact hq.rpow_const (Or.inl (div_pos hβ0 (mul_pos hρ0 hK0)).ne')
    exact Real.continuous_exp.comp_continuousOn (((hcW_s.sub hcB).div_const 2).add hch_s)
  -- Positive lower bound `λ_min` on compact `Icc 0 s`, so `flatEll R' Z / lamf t ∈ [0, Z_max]`
  obtain ⟨t_min, ht_min, hlam_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs_pos.le) hlam_cont
  have hlam_min_pos : 0 < lamf t_min := Real.exp_pos _
  set Zmax : ℝ := 6 * R' / lamf t_min
  have hZmax_nn : 0 ≤ Zmax := by positivity
  have hw0_cont : ContinuousOn (fun p : ℝ × ℝ => profW ν (y.β p.1) (flatEll R' p.2 / lamf p.1))
      {p : ℝ × ℝ | p.1 ∈ Icc 0 s ∧ 4 * R' ≤ p.2} := by
    refine continuousOn_bin_comp (F := profW ν) (hJC ν hν Zmax hZmax_nn).2.2.1
      (hcβ_s.comp continuous_fst.continuousOn fun p hp => hp.1)
      ((flatEll_contDiff.continuous.comp continuous_snd).continuousOn.div
        (hlam_cont.comp continuous_fst.continuousOn fun p hp => hp.1)
        fun p _ => (Real.exp_pos _).ne') ?_
    intro p hp
    have hall := hβ_fl (y.β p.1) (hβfl0.trans (hβ_mono p.1 hp.1.1))
    obtain ⟨hℓ1, hℓ2⟩ := flatEll_range hR' hp.2
    refine ⟨by linarith only [hall.1.2.2.2.2.2.1, le_max_left β_jc β_fd],
      div_nonneg (by linarith only [hR', hℓ1]) (Real.exp_pos _).le, ?_⟩
    exact (div_le_div_of_nonneg_right hℓ2 (Real.exp_pos _).le).trans
      (div_le_div_of_nonneg_left (by positivity) hlam_min_pos (hlam_min hp.1))
  -- Continuity of `Θf, δf, bhf` on `Icc 0 s`
  have hcΘ_s : ContinuousOn Θf (Icc 0 s) := fun t ht => by
    have hβ0 : 0 < y.β t := by linarith only [hChart.β_gt_one t ht.1]
    have hK0 : 0 < y.K t := hChart.K_pos ht.1
    exact ((hcβ_s t ht).div (continuousWithinAt_const.mul (hcK_s t ht)) (mul_pos hρ0 hK0).ne').rpow_const
      (Or.inl (div_pos hβ0 (mul_pos hρ0 hK0)).ne')
  have hca_s : ContinuousOn af (Icc 0 s) := fun t ht => by
    have hall := hβ_fl (y.β t) (hβfl0.trans (hβ_mono t ht.1))
    obtain ⟨a', ha', _, _⟩ := (hSt (y.β t) hall.1.2.2.2.1 ν hν).2.2.2.2.2.2.2.2.2.2.2.2.1
    exact ha'.continuousAt.comp_continuousWithinAt (hcβ_s t ht)
  have hcP_s : ContinuousOn Pbf (Icc 0 s) := fun t ht => by
    have hall := hβ_fl (y.β t) (hβfl0.trans (hβ_mono t ht.1))
    obtain ⟨P', hP', _⟩ := (hSt (y.β t) hall.1.2.2.2.1 ν hν).2.2.2.2.2.2.2.2.2.2.2.2.2
    exact hP'.continuousAt.comp_continuousWithinAt (hcβ_s t ht)
  have hcδ_s : ContinuousOn δf (Icc 0 s) :=
    (Nδ'.continuous_eval.comp_continuousOn hca_s).mul
      (hcβ_s.rpow_const fun t ht => Or.inl (by linarith only [hChart.β_gt_one t ht.1]))
  have hcbh_s : ContinuousOn bhf (Icc 0 s) := fun t ht => by
    have hall := hβ_fl (y.β t) (hβfl0.trans (hβ_mono t ht.1))
    have hP0 : 0 < Pbf t := by
      change 0 < refP ν (y.β t); linarith only [(hSt (y.β t) hall.1.2.2.2.1 ν hν).2.2.2.2.2.2.2.1]
    exact continuousWithinAt_const.add
      (((continuousWithinAt_const.mul ((Real.continuousAt_log hP0.ne').comp_continuousWithinAt (hcP_s t ht))).sub
        continuousWithinAt_const).div (hcP_s t ht) hP0.ne')
  have hcb : ContinuousOn (Function.uncurry Tb) {p : ℝ × ℝ | p.1 ∈ Icc 0 s ∧ 4 * R' ≤ p.2} := by
    let S := {p : ℝ × ℝ | p.1 ∈ Icc 0 s ∧ 4 * R' ≤ p.2}
    have hΘc : ContinuousOn (fun p : ℝ × ℝ => Θf p.1) S := hcΘ_s.comp continuous_fst.continuousOn fun p hp => hp.1
    have hWc : ContinuousOn (fun p : ℝ × ℝ => Wf p.1) S := hcW_s.comp continuous_fst.continuousOn fun p hp => hp.1
    have hhc : ContinuousOn (fun p : ℝ × ℝ => hf p.1) S := hch_s.comp continuous_fst.continuousOn fun p hp => hp.1
    have hδc : ContinuousOn (fun p : ℝ × ℝ => δf p.1) S := hcδ_s.comp continuous_fst.continuousOn fun p hp => hp.1
    have hbhc : ContinuousOn (fun p : ℝ × ℝ => bhf p.1) S := hcbh_s.comp continuous_fst.continuousOn fun p hp => hp.1
    have hzc : ContinuousOn (fun p : ℝ × ℝ => flatEll R' p.2 / lamf p.1) S :=
      (flatEll_contDiff.continuous.comp continuous_snd).continuousOn.div
        (hlam_cont.comp continuous_fst.continuousOn fun p hp => hp.1) fun p _ => (Real.exp_pos _).ne'
    have hrad : ContinuousOn (fun p : ℝ × ℝ => (bhf p.1 / (flatEll R' p.2 / lamf p.1)) ^ (1 / 2 : ℝ)) S :=
      (hbhc.div hzc fun p hp => by
        obtain ⟨hℓ1, _⟩ := flatEll_range hR' hp.2
        exact (div_pos (by linarith only [hR', hℓ1]) (Real.exp_pos _)).ne').rpow_const fun _ _ => Or.inr (by norm_num)
    have hden : ContinuousOn (fun p : ℝ × ℝ => (ρ : ℝ) * Θf p.1 ^ ((ρ : ℝ) - 1)) S :=
      continuousOn_const.mul (hΘc.rpow_const fun p hp => by
        have hβ0 : 0 < y.β p.1 := by linarith only [hChart.β_gt_one p.1 hp.1.1]
        exact Or.inl ((DynCold.theta_facts hρ hβ0 (hChart.K_pos hp.1.1)).1).ne')
    have hcomb : ContinuousOn (fun p : ℝ × ℝ =>
        Θf p.1 + ((profW ν (y.β p.1) (flatEll R' p.2 / lamf p.1) - Wf p.1 - 2 * hf p.1) +
          δf p.1 * (2 - (bhf p.1 / (flatEll R' p.2 / lamf p.1)) ^ (1 / 2 : ℝ))) /
          ((ρ : ℝ) * Θf p.1 ^ ((ρ : ℝ) - 1))) S :=
      hΘc.add ((((hw0_cont.sub hWc).sub (continuousOn_const.mul hhc)).add
        (hδc.mul (continuousOn_const.sub hrad))).div hden fun p hp => by
        have hβ0 : 0 < y.β p.1 := by linarith only [hChart.β_gt_one p.1 hp.1.1]
        have hΘ0 := (DynCold.theta_facts hρ hβ0 (hChart.K_pos hp.1.1)).1
        exact (mul_pos hρ0 (Real.rpow_pos_of_pos hΘ0 _)).ne')
    exact hcomb
  -- Boundedness of `Tb` on `Icc 0 s ×ˢ Ici (4 * R')`: `Tb t Z = Tb t (min Z (8 * R'))` since `flatEll R' Z = 6 * R'` on `Z ≥ 8 * R'`!
  have hbb : ∃ M, ∀ t ∈ Icc 0 s, ∀ Z, 4 * R' ≤ Z → |Tb t Z| ≤ M := by
    have hcomp : IsCompact (Icc (0 : ℝ) s ×ˢ Icc (4 * R') (8 * R')) := isCompact_Icc.prod isCompact_Icc
    have hsub : Icc (0 : ℝ) s ×ˢ Icc (4 * R') (8 * R') ⊆ {p : ℝ × ℝ | p.1 ∈ Icc 0 s ∧ 4 * R' ≤ p.2} :=
      fun p hp => ⟨hp.1, hp.2.1⟩
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (hcb.mono hsub)
    refine ⟨M, fun t ht Z hZ => ?_⟩
    rcases le_or_gt Z (8 * R') with hle | hgt
    · simpa [Real.norm_eq_abs] using hM (t, Z) ⟨ht, hZ, hle⟩
    · have heq : Tb t Z = Tb t (8 * R') := by
        unfold Tb flatBar
        rw [flatEll_of_ge hR' hgt.le, flatEll_of_ge hR' le_rfl]
      rw [heq]
      simpa [Real.norm_eq_abs] using hM (t, 8 * R') ⟨ht, by linarith only [hR'], le_rfl⟩
  -- Initial bound at `t = 0`: `T 0 Z = 0 ≤ Tb 0 Z` for `Z ≥ 4 * R' = 2 * C.R`
  have hinit : ∀ Z, 4 * R' ≤ Z → T (τc 0) Z ≤ Tb 0 Z := by
    intro Z hZ
    rw [hτc_eq 0 le_rfl, hτ0, hctx.sol.initial_T Z]
    obtain ⟨α, _, hα_eq⟩ := hα
    rw [(hα_eq Z).2]; unfold familyT0
    have hZ2R : 2 * C.R ≤ |Z| := by
      rw [abs_of_nonneg (by linarith only [hR', hZ])]; dsimp only [R'] at hZ; linarith
    rw [hχ.2.2.2.2 Z hZ2R, zero_mul]
    -- Show `0 ≤ Tb 0 Z` using `hot_flat_static`
    obtain ⟨hℓ1, hℓ2⟩ := flatEll_range hR' hZ
    set z := flatEll R' Z / lamf 0
    have hlam0_t := hlam_small 0 le_rfl
    have hz_ge3 : 3 ≤ z := by
      have hlam0_pos : 0 < lamf 0 := Real.exp_pos _
      have h2R : 4 * R' = 2 * C.R := by dsimp only [R']; ring
      have h1 : 8 ≤ 4 * R' / lamf 0 := by rw [h2R, le_div_iff₀ hlam0_pos]; linarith only [hlam0_t.2.1]
      exact (by linarith only [h1] : (3 : ℝ) ≤ 4 * R' / lamf 0).trans (div_le_div_of_nonneg_right hℓ1 hlam0_pos.le)
    have hstatic := (hHFS (y.β 0) h0_all.1.2.2.2.2.2.2.1 ν hν z hz_ge3).1
    have hst0 := hSt (y.β 0) h0_all.1.2.2.2.1 ν hν
    have hβ0 : 0 < y.β 0 := by linarith only [h0_all.1.2.2.2.2.2.2.2.2.2]
    have hK0 : 0 < y.K 0 := hChart.K_pos le_rfl
    obtain ⟨hΘ0, hq_eq, hΘB⟩ := DynCold.theta_facts hρ hβ0 hK0
    have hbh0 := hbh_bounds 0 le_rfl
    have hbhz : bhf 0 / z ≤ 1 := by rw [div_le_one (by linarith only [hz_ge3])]; linarith only [hbh0.2, hz_ge3]
    have hV_nn : 0 ≤ δf 0 * (2 - (bhf 0 / z) ^ (1 / 2 : ℝ)) := by
      have hδ0 : 0 ≤ δf 0 := mul_nonneg (Nδ'.eval_nonneg (by linarith only [hst0.1]))
        (Real.rpow_nonneg hβ0.le _)
      have hr1 : (bhf 0 / z) ^ (1 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one (div_nonneg (by linarith only [hbh0.1]) (by linarith only [hz_ge3])) hbhz (by norm_num)
      exact mul_nonneg hδ0 (by linarith only [hr1])
    have hw_lo : 2 * Real.log (Pbf 0) - 2 * Real.log z - Real.log 50 ≤ w0f 0 z := by
      have := (abs_le.mp hstatic).1; linarith only [this]
    have hlogz : Real.log z = Real.log (flatEll R' Z) - Real.log (lamf 0) :=
      Real.log_div (by linarith only [hR', hℓ1]) (Real.exp_pos _).ne'
    have hloglam : Real.log (lamf 0) = (Wf 0 - (y.state 0).B ρ) / 2 + hf 0 := Real.log_exp _
    have hlogℓ : Real.log (flatEll R' Z) ≤ Real.log (3 * C.R) :=
      Real.log_le_log (by linarith only [hR', hℓ1]) (by dsimp only [R'] at hℓ2; linarith)
    have h2logP_ge : Wf 0 - 5 ≤ 2 * Real.log (Pbf 0) := by
      have := (abs_le.mp hst0.2.2.2.2.2.2.2.2.1).1; linarith only [this]
    have hB0_ge : (y.β 0 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ ≤ (y.state 0).B ρ := by
      unfold ChartState.B chartB
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left hβ0.le (mul_pos hρ0 hK0)
          (mul_le_mul_of_nonneg_left hKhi hρ0.le))
        (by linarith)
    have hB0_big := h0_all.2.2.2.2.2.2.2.trans hB0_ge
    have hlog0 : 0 ≤ Real.log (y.β 0) := Real.log_nonneg (by linarith only [h0_all.1.2.2.2.2.2.2.2.2.2])
    have hcalW0_nn : 0 ≤ Wf 0 := by
      unfold Wf calW
      have hlog1 : 1 ≤ Real.log (y.β 0) := by
        have := Real.log_le_log (Real.exp_pos 1)
          (Real.exp_one_lt_d9.le.trans (by linarith only [h0_all.1.2.2.2.2.2.2.2.2.2] : (2.7182818286 : ℝ) ≤ y.β 0))
        rwa [Real.log_exp] at this
      have hll0 : 0 ≤ Real.log (Real.log (y.β 0)) := Real.log_nonneg hlog1
      linarith only [hlog1, hll0]
    have hyh_ge : -((y.state 0).B ρ) - (y.state 0).B ρ / 2 ≤ w0f 0 z - Wf 0 - 2 * hf 0 := by
      have h1 : -(y.state 0).B ρ - 5 - 2 * Real.log (3 * C.R) - Real.log 50 ≤ w0f 0 z - Wf 0 - 2 * hf 0 := by
        linarith only [hw_lo, hlogz, hloglam, hlogℓ, h2logP_ge, hcalW0_nn]
      have h2 : 5 + 2 * Real.log (3 * C.R) + Real.log 50 ≤ (y.state 0).B ρ / 2 := by
        have h3 : 0 ≤ |Real.log (3 * C.R)| := abs_nonneg _
        linarith only [hB0_big, le_abs_self (Real.log (3 * C.R)), h3, hlog0]
      linarith only [h1, h2]
    change 0 ≤ Θf 0 + ((w0f 0 z - Wf 0 - 2 * hf 0) + δf 0 * (2 - (bhf 0 / z) ^ (1 / 2 : ℝ))) /
      ((ρ : ℝ) * Θf 0 ^ ((ρ : ℝ) - 1))
    have hΘ0' : 0 < Θf 0 := hΘ0
    have hΘB' : Θf 0 ^ (ρ : ℝ) = (y.state 0).B ρ := hΘB
    have hq_pos : 0 < (ρ : ℝ) * Θf 0 ^ ((ρ : ℝ) - 1) := mul_pos hρ0 (Real.rpow_pos_of_pos hΘ0' _)
    have hB_eq_qΘ : (y.state 0).B ρ / ((ρ : ℝ) * Θf 0 ^ ((ρ : ℝ) - 1)) = Θf 0 / (ρ : ℝ) := by
      rw [← hΘB', div_eq_div_iff hq_pos.ne' hρ0.ne']
      have hpow : Θf 0 ^ ((ρ : ℝ) - 1) * Θf 0 = Θf 0 ^ (ρ : ℝ) := by
        rw [Real.rpow_sub_one hΘ0'.ne']; field_simp [hΘ0'.ne']
      calc Θf 0 ^ (ρ : ℝ) * (ρ : ℝ) = (ρ : ℝ) * (Θf 0 ^ ((ρ : ℝ) - 1) * Θf 0) := by rw [hpow]; ring
        _ = Θf 0 * ((ρ : ℝ) * Θf 0 ^ ((ρ : ℝ) - 1)) := by ring
    have hnum_ge : -((3 / 2 : ℝ) * (y.state 0).B ρ) ≤
        (w0f 0 z - Wf 0 - 2 * hf 0) + δf 0 * (2 - (bhf 0 / z) ^ (1 / 2 : ℝ)) := by
      linarith only [hyh_ge, hV_nn]
    have hdiv_ge : -((3 / 2 : ℝ) * (Θf 0 / (ρ : ℝ))) ≤
        ((w0f 0 z - Wf 0 - 2 * hf 0) + δf 0 * (2 - (bhf 0 / z) ^ (1 / 2 : ℝ))) /
          ((ρ : ℝ) * Θf 0 ^ ((ρ : ℝ) - 1)) := by
      have h1 := div_le_div_of_nonneg_right hnum_ge hq_pos.le
      have h2 : -((3 / 2 : ℝ) * (y.state 0).B ρ) / ((ρ : ℝ) * Θf 0 ^ ((ρ : ℝ) - 1)) =
          -((3 / 2 : ℝ) * (Θf 0 / (ρ : ℝ))) := by
        rw [neg_div, mul_div_assoc, hB_eq_qΘ]
      linarith only [h1, h2]
    have hΘ_ge : (3 / 2 : ℝ) * (Θf 0 / (ρ : ℝ)) ≤ Θf 0 := by
      rw [mul_div_assoc', div_le_iff₀ hρ0]; nlinarith only [hρ2, hΘ0']
    linarith only [hdiv_ge, hΘ_ge]
  -- Boundary bound at `Z = 4 * R' = 2 * C.R` for all `t ∈ Icc 0 s`
  have hbdry : ∀ t ∈ Icc (0 : ℝ) s, T (τc t) (4 * R') ≤ Tb t (4 * R') := by
    intro t ht
    rw [hτc_eq t ht.1]
    set x := 4 * R' / lamf t
    have hlam_t := hlam_small t ht.1
    have hbh_t := hbh_bounds t ht.1
    have hlam_pos : 0 < lamf t := Real.exp_pos _
    have h4R_eq : 4 * R' = 2 * C.R := by dsimp only [R']; ring
    have hx_eq : x = 2 * (y.state t).Xi ρ C.R := by
      unfold ChartState.Xi; dsimp only [x]; rw [h4R_eq]; ring
    have hx_ge8 : 8 ≤ x := by
      dsimp only [x]; rw [h4R_eq, le_div_iff₀ hlam_pos]; linarith only [hlam_t.2.1]
    have hN3 := (hH2 s hs_pos.le t ht).1.2.2.1 x ⟨by
      change cutPoint C.Kh (refP ν (y.β t)) ≤ x; linarith only [hbh_t.2, hx_ge8], hx_eq.le⟩
    have hv_le : (y.state t).rawZv ν ρ T x ≤ 2 * (Nδ.eval (af t) * deltaScale sc.M0 ρ (af t) (y.β t)) :=
      hN3.2.2.2.2.1
    have hβ0 : 0 < y.β t := by linarith only [hChart.β_gt_one t ht.1]
    have hK0 : 0 < y.K t := hChart.K_pos ht.1
    obtain ⟨hΘ0, hq_eq, _⟩ := DynCold.theta_facts hρ hβ0 hK0
    have hΘ0' : 0 < Θf t := hΘ0
    have hq_eq' : (y.state t).q = (ρ : ℝ) * Θf t ^ ((ρ : ℝ) - 1) := hq_eq
    have hT_eq : T (y.τ t) (4 * R') =
        Θf t + ((w0f t x - Wf t - 2 * hf t) + (y.state t).rawZv ν ρ T x) / ((ρ : ℝ) * Θf t ^ ((ρ : ℝ) - 1)) := by
      have hq_pos : 0 < (y.state t).q := div_pos hβ0 hK0
      have hmul : (y.state t).lam ρ * x = 4 * R' := mul_div_cancel₀ _ hlam_pos.ne'
      rw [← hq_eq']
      unfold ChartState.rawZv
      rw [hmul]
      change T (y.τ t) (4 * R') = (y.state t).Theta ρ +
        ((profW ν (y.β t) x - calW (y.β t) - 2 * y.h t) +
          ((y.state t).q * (T (y.τ t) (4 * R') - (y.state t).Theta ρ) -
            profW ν (y.β t) x + (calW (y.β t) + 2 * y.h t))) / (y.state t).q
      field_simp [hq_pos.ne']; ring
    have hTb_eq : Tb t (4 * R') =
        Θf t + ((w0f t x - Wf t - 2 * hf t) + δf t * (2 - (bhf t / x) ^ (1 / 2 : ℝ))) /
          ((ρ : ℝ) * Θf t ^ ((ρ : ℝ) - 1)) := by
      unfold Tb flatBar; rw [flatEll_of_le hR' le_rfl]
    rw [hT_eq, hTb_eq]
    have hq_pos : 0 < (ρ : ℝ) * Θf t ^ ((ρ : ℝ) - 1) := mul_pos hρ0 (Real.rpow_pos_of_pos hΘ0' _)
    have hδ_eq : δf t = 2 * (Nδ.eval (af t) * deltaScale sc.M0 ρ (af t) (y.β t)) := by
      simp only [δf, Nδ', deltaScale, PosPoly.eval_smulPos, PosPoly.eval_mul]; ring
    have hrad_le : (bhf t / x) ^ (1 / 2 : ℝ) ≤ 1 := by
      have h1 : bhf t / x ≤ 1 := by rw [div_le_one (by linarith only [hx_ge8])]; linarith only [hbh_t.2, hx_ge8]
      exact Real.rpow_le_one (div_nonneg (by linarith only [hbh_t.1]) (by linarith only [hx_ge8])) h1 (by norm_num)
    have hδ_nn : 0 ≤ δf t := mul_nonneg (Nδ'.eval_nonneg (by
      have hall := hβ_fl (y.β t) (hβfl0.trans (hβ_mono t ht.1))
      change 0 ≤ refA ν (y.β t); linarith [(hSt (y.β t) hall.1.2.2.2.1 ν hν).1]))
      (Real.rpow_nonneg hβ0.le _)
    have hV_ge : 2 * (Nδ.eval (af t) * deltaScale sc.M0 ρ (af t) (y.β t)) ≤
        δf t * (2 - (bhf t / x) ^ (1 / 2 : ℝ)) := by
      rw [← hδ_eq]; nlinarith only [hδ_nn, hrad_le]
    linarith [div_le_div_of_nonneg_right (by linarith only [hv_le, hV_ge] :
      (w0f t x - Wf t - 2 * hf t) + (y.state t).rawZv ν ρ T x ≤
      (w0f t x - Wf t - 2 * hf t) + δf t * (2 - (bhf t / x) ^ (1 / 2 : ℝ))) hq_pos.le]
  -- Run `chart_temperature_comparison` on `[0, s]`!
  have hcomp := chart_temperature_comparison hctx.sol (s₀ := 0) (s₁ := s) (Fs := Fs)
    (τc := τc) (lam := lamf) (ℓ := fun _ => 4 * R') (Tb := Tb)
    hτc_deriv (fun _ _ => Real.exp_pos _) hlam_cont (by rw [hτc_eq 0 le_rfl, hτ0])
    (by rw [hτc_eq s hs_pos.le]; exact (hctx.τ_mem s ⟨hs_pos.le, le_rfl⟩).2)
    continuous_const
    (fun t ht Z _ => by
      rw [hτc_eq t ht.1]
      exact hF_glob (y.τ t) ⟨(hctx.τ_mem t ht).1,
        (chartTraj_tau_strictMono_and_image hChart hτlim).2.1 t ht.1⟩ Z)
    hcb hbb
    (fun t ht Z hZ => by
      obtain ⟨_, _, Ts, _, _, hTs, _, _, _⟩ := hflat_at t ht.1 Z hZ.le
      exact hTs.differentiableAt)
    (fun t ht Z hZ => by
      obtain ⟨_, _, _, TX, _, _, hTX, _, _⟩ := hflat_at t ht.1 Z hZ.le
      exact hTX.self_of_nhds.differentiableAt)
    (fun t ht Z hZ => by
      obtain ⟨_, _, _, TX, TXX, _, hTX, hTXX, _⟩ := hflat_at t ht.1 Z hZ.le
      exact (hTXX.congr_of_eventuallyEq (hTX.mono fun Z' h => h.deriv)).differentiableAt)
    (fun t ht Z hZ => by
      obtain ⟨_, _, Ts, TX, TXX, hTs, hTX, hTXX, hsup⟩ := hflat_at t ht.1 Z hZ.le
      have hTXX' : HasDerivAt (deriv (Tb t)) TXX Z :=
        hTXX.congr_of_eventuallyEq (hTX.mono fun Z' h => h.deriv)
      rw [hTs.deriv, hTXX'.deriv]
      have hl2 : 0 < lamf t ^ 2 := pow_pos (Real.exp_pos _) 2
      have hE : expPow ρ (Tb t Z) = Real.exp (Tb t Z ^ (ρ : ℝ)) := by rw [Real.rpow_natCast]; rfl
      rw [hE]
      have key := mul_pos hl2 hsup
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ hl2.ne'] at key
      linarith only [key])
    hinit hbdry
  have hle_Tb : T (y.τ s) Xp ≤ Tb s Xp := by
    have := hcomp s ⟨hs_pos.le, le_rfl⟩ Xp hXp
    rwa [hτc_eq s hs_pos.le] at this
  exact hle_Tb.trans (hflat_at s hs_pos Xp hXp).2.1

/-! ### 3. Integrable exterior source majorant `g_ext ∈ L¹(0, τinf)` -/

/-- **Exterior source majorant**: for every `r > 0`, there is `g_ext ≥ 0` integrable on `(0, τinf)`
such that `F σ Y * expPow ρ (T σ Y) ≤ g_ext σ` for all `σ ∈ (0, τinf)` and `|Y| ≥ r / 2`. -/
theorem exterior_source_majorant {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (sc : ShootingConstants) (Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ)
    (hsc_cuts : sc.cuts = C) (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0)
    (Ncent : PosPoly) (β_cp : ℝ)
    (hpin_cent : ∀ β (hβ : βmin ≤ β), β_cp ≤ β → ∀ i ∈ centralModes,
      |(PF.five β hβ).pinCoeff i| ≤ Ncent.eval (refA ν β) / refP ν β) :
    ∃ β_ext : ℝ, βmin ≤ β_ext ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τinf : ℝ) (y : ChartTraj) (hβ₀ : βmin ≤ y.β 0),
        IsAdmissibleDatum F₀ → IsAdmissibleDatum T₀ →
        β_ext ≤ y.β 0 → C.Kminus ≤ y.K 0 → y.K 0 ≤ C.Kplus → y.τ 0 = 0 →
        (∃ α : Fin 4 → ℝ,
          InAlphaRange ρ sc.M0 sc.Pf sc.Pamp (refA ν (y.β 0)) (refP ν (y.β 0)) (y.β 0) α ∧
          ∀ X, F₀ X = familyF0 PF ρ C χ (y.β 0) (y.K 0) hβ₀ α X ∧
               T₀ X = familyT0 PF ρ C χ (y.β 0) (y.K 0) hβ₀ α X) →
        (∀ s > 0, ChartCtx ν ρ F₀ T₀ (y.τ (s + 1)) F T y 0 s) →
        y.IsChartTrajOn' PF ρ χ βmin (y.K 0) (τinf : EReal) F T 0 (Ici 0) →
        (∀ s ≥ 0, ∃ hβ : βmin ≤ y.β s, TubeP1_P5On PF ρ χ sc F T y (Ici 0) s hβ) →
        (∀ s ≥ 0, RegionalHypH2 ν ρ C χ sc.M0 Nδ Nn Cstar S0 Ccap F T y 0 s) →
        ChartTrajectory ρ 0 y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν)
          (fun s => (y.state s).mu ν) y.τ (y.K 0) 1 →
        Tendsto y.τ atTop (𝓝 τinf) →
        ∀ r > 0, ∃ g_ext : ℝ → ℝ,
          IntegrableOn g_ext (Ioo 0 τinf) ∧
          (∀ σ ∈ Ioo 0 τinf, 0 ≤ g_ext σ) ∧
          ∀ σ ∈ Ioo 0 τinf, ∀ Y : ℝ, r / 2 ≤ |Y| →
            F σ Y * expPow ρ (T σ Y) ≤ g_ext σ := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hKm : 0 < C.Kminus := C.hKminus_pos
  have hKp : 0 < C.Kplus := lt_of_lt_of_le hKm C.hKmp
  have hR : 0 < C.R := C.hR_pos
  have hKh0 : 0 < C.Kh := by linarith [C.hKf, C.hKh]
  obtain ⟨β_fl, hβfl_min, hFlat⟩ := exterior_flat_upper_bound PF hν1 hν2 hρ hpL hχ sc Nδ Nn
    Cstar S0 Ccap hsc_cuts hCstar hS0 Ncent β_cp hpin_cent
  obtain ⟨Ng, β_g, _, hGauge⟩ := chart_gauge_of_centralPin PF hν1 hν2 hρ sc hsc_cuts
    Ncent β_cp hpin_cent
  obtain ⟨β_F, _, hF_init_bd⟩ := initial_fuel_uniform_bound PF hν1 hν2 hρ hpL hχ
    sc.M0 Nδ Nn sc.Pf sc.Pamp Ncent Cstar S0 β_cp sc.hPf1 sc.hPamp1 hCstar hS0
    (fun β hβ hb => hpin_cent β hβ hb .amp (by simp [centralModes]))
  obtain ⟨_, _, _, _, _, hRef⟩ := DynCold.hotflatv5_reference_chart
    (by linarith : 1 / 2 ≤ ν) hν2 hρ hKm C.hKmp sc.M0 Ng (Nδ.mul sc.M0) hR hKh0
  obtain ⟨β_ref, _, hRef_half⟩ := hRef (1 / 2) (by norm_num)
  obtain ⟨_, β_st, _, _, hSt⟩ := static_profile_scales
  obtain ⟨β_hfs, hHFS⟩ := DynCold.hot_flat_static
  refine ⟨max (max β_fl β_g) (max (max β_F β_ref) (max β_st (max β_hfs (max βmin 1000)))),
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))), ?_⟩
  intro F₀ T₀ F T τinf y hβ₀ hF₀ hT₀ hβ_ge hKlo hKhi hτ0 hα hCtx hTraj hTube hH2 hChart hτlim r hr
  have hβfl : β_fl ≤ y.β 0 := (le_max_left _ _).trans ((le_max_left _ _).trans hβ_ge)
  have hβg : β_g ≤ y.β 0 := (le_max_right _ _).trans ((le_max_left _ _).trans hβ_ge)
  have hβF : β_F ≤ y.β 0 := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ_ge))
  have hβref : β_ref ≤ y.β 0 := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ_ge))
  have hβst : β_st ≤ y.β 0 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ_ge))
  have hβhfs : β_hfs ≤ y.β 0 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ_ge)))
  have hβ1000 : (1000 : ℝ) ≤ y.β 0 := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ_ge))))
  obtain ⟨hβ_mono, hK_bd, hspd_bd, hgauge_bd⟩ := hGauge F T τinf y hβg hKlo hKhi hTraj hTube hChart
  have hExtFlat := hFlat F₀ T₀ F T τinf y hβ₀ hF₀ hT₀ hβfl hKlo hKhi hτ0 hα hCtx hTraj hTube hH2 hChart hτlim
  set Fs : ℝ := 8 * C.Kplus
  have hFs_pos : 0 < Fs := by positivity
  have hF0_bd : ∀ Z, 0 ≤ F₀ Z ∧ F₀ Z ≤ Fs := by
    have hctx1 := hCtx 1 one_pos
    have hh0 : |y.h 0| ≤ 1 / 4 := by
      have hm := (hTraj.1.1 0 (mem_Ici.mpr le_rfl)).2.2.2
      dsimp only [ChartTraj.state] at hm
      exact abs_le.mpr ⟨by linarith only [hm.1], by linarith only [hm.2.1]⟩
    obtain ⟨α, hα_rng, hα_eq⟩ := hα
    exact hF_init_bd F₀ F T y hβ₀ hF₀ hβF hKlo hKhi hτ0 hh0
      (fun Z => hctx1.sol.initial_F Z) ⟨α, hα_rng, fun Z => (hα_eq Z).1⟩ (hH2 0 le_rfl 0 ⟨le_rfl, le_rfl⟩).1
  have hF_glob := global_fuel_bound_of_chart hν0 hτlim hF0_bd hCtx
  obtain ⟨hτ_mono, hτ_lt, hτ_img⟩ := chartTraj_tau_strictMono_and_image hChart hτlim
  -- `κ = (1 - 1/(2ρ))^ρ ∈ (0, 1)`
  set κ : ℝ := (1 - 1 / (2 * (ρ : ℝ))) ^ (ρ : ℝ)
  have h1m_pos : 0 < 1 - 1 / (2 * (ρ : ℝ)) := by
    have : 1 / (2 * (ρ : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have h1m_lt1 : 1 - 1 / (2 * (ρ : ℝ)) < 1 := by
    have : 0 < 1 / (2 * (ρ : ℝ)) := by positivity
    linarith
  have hκ_lt1 : κ < 1 := Real.rpow_lt_one h1m_pos.le h1m_lt1 hρ0
  have h1mκ_pos : 0 < 1 - κ := sub_pos.mpr hκ_lt1
  -- Since `y.β s → ∞`, pick `s₁ ≥ 1` so for all `s ≥ s₁`:
  -- (a) `lam s ≤ r / 6` and `cutPoint C.Kh (refP ν (y.β s)) ≤ 2`,
  -- (b) `2 * log P - 2 * log (r/2) + log 50 + 6 + 2 * δ ≤ (1/2) * B(s)` (so `T ≤ (1 - 1/(2ρ)) Θ` on `r/2 ≤ |Y| ≤ 2 R`),
  -- (c) `calW(β(s)) + 2 h(s) ≤ ((1 - κ) / 2) * B(s)`.
  have hβ_lim : Tendsto y.β atTop atTop := hChart.tendsto_beta
  have hB_lim : Tendsto (fun s => (y.state s).B ρ) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (((tendsto_rpow_atTop (by linarith : 0 < pExp ρ)).comp
      (tendsto_id.atTop_div_const (mul_pos hρ0 hKp))).comp hβ_lim)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have hβ0' : 0 < y.β s := by linarith [hChart.β_gt_one s hs]
    unfold ChartState.B chartB
    exact Real.rpow_le_rpow (div_nonneg hβ0'.le (by positivity))
      (div_le_div_of_nonneg_left hβ0'.le (mul_pos hρ0 (hChart.K_pos hs))
        (mul_le_mul_of_nonneg_left (hK_bd s hs).2 hρ0.le))
      (by linarith)
  have hlogβ_over_B : Tendsto (fun s => Real.log (y.β s) / (y.state s).B ρ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun β : ℝ => Real.log β / (β / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ) atTop (𝓝 0) := by
      have hlin := ((PosPoly.linear 1 1 one_pos zero_le_one).tendsto_eval_three_log_mul_rpow_neg
        (show 0 < pExp ρ by linarith)).const_mul (((ρ : ℝ) * C.Kplus) ^ pExp ρ)
      rw [mul_zero] at hlin
      refine squeeze_zero' ?_ ?_ hlin
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with β hβ
        have hβ0' : 0 < β := by linarith
        exact div_nonneg (Real.log_nonneg hβ.le) (Real.rpow_nonneg (by positivity) _)
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with β hβ
        have hβ0' : 0 < β := by linarith
        have hlog0 : 0 ≤ Real.log β := Real.log_nonneg hβ.le
        rw [Real.div_rpow hβ0'.le (by positivity), div_div_eq_mul_div, ← div_mul_eq_mul_div,
          PosPoly.eval_linear, Real.rpow_neg hβ0'.le]
        have hle : Real.log β ≤ 1 + 1 * (3 * Real.log β) := by linarith
        calc Real.log β / β ^ pExp ρ * ((ρ : ℝ) * C.Kplus) ^ pExp ρ
            = ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (Real.log β * (β ^ pExp ρ)⁻¹) := by rw [div_eq_mul_inv]; ring
          _ ≤ ((ρ : ℝ) * C.Kplus) ^ pExp ρ * ((1 + 1 * (3 * Real.log β)) * (β ^ pExp ρ)⁻¹) := by
              apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
              exact mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (Real.rpow_nonneg hβ0'.le _))
    refine squeeze_zero' ?_ ?_ (h1.comp hβ_lim)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      exact div_nonneg (Real.log_nonneg (hChart.β_gt_one s hs).le) (hChart.B_pos hs).le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      have hβ0' : 0 < y.β s := by linarith [hChart.β_gt_one s hs]
      have hB_ge : (y.β s / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ ≤ (y.state s).B ρ := by
        unfold ChartState.B chartB
        exact Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left hβ0'.le (mul_pos hρ0 (hChart.K_pos hs))
            (mul_le_mul_of_nonneg_left (hK_bd s hs).2 hρ0.le))
          (by linarith)
      exact div_le_div_of_nonneg_left (Real.log_nonneg (hChart.β_gt_one s hs).le)
        (Real.rpow_pos_of_pos (by positivity) _) hB_ge
  have hbh_lim : Tendsto (fun s => (C.Kh + 2) * (2 * Real.log (y.β s)) / y.β s) atTop (𝓝 0) := by
    have h1 : Tendsto (fun β : ℝ => (C.Kh + 2) * (2 * Real.log β) / β) atTop (𝓝 0) := by
      have h0 : Tendsto (fun β : ℝ => Real.log β / β) atTop (𝓝 0) := by
        simpa only [pow_one, id_eq] using (isLittleO_pow_log_id_atTop (n := 1)).tendsto_div_nhds_zero
      simpa only [mul_zero] using (h0.const_mul (2 * (C.Kh + 2))).congr fun β => by ring
    exact h1.comp hβ_lim
  have hev_s : ∀ᶠ s in atTop,
      (1 : ℝ) ≤ s ∧
      Real.log (y.β s) / (y.state s).B ρ ≤ min (1 / 32) ((1 - κ) / 16) ∧
      (20 + 2 * |Real.log (r / 6)| + 2 * |Real.log (r / 2)| + Real.log 50) / (y.state s).B ρ ≤
        min (1 / 4) ((1 - κ) / 4) ∧
      (C.Kh + 2) * (2 * Real.log (y.β s)) / y.β s ≤ 1 / 2 ∧
      (Nδ.mul sc.M0).eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ) ≤ 1 := by
    have hδ_lim : Tendsto (fun s => (Nδ.mul sc.M0).eval (3 * Real.log (y.β s)) * (y.β s) ^ (-(pExp ρ - 1)))
        atTop (𝓝 0) :=
      ((Nδ.mul sc.M0).tendsto_eval_three_log_mul_rpow_neg (sub_pos.mpr hp1)).comp hβ_lim
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      hlogβ_over_B.eventually (Iic_mem_nhds (lt_min (by norm_num) (by positivity) : (0 : ℝ) < min (1 / 32) ((1 - κ) / 16))),
      (tendsto_const_nhds.div_atTop hB_lim).eventually
        (Iic_mem_nhds (lt_min (by norm_num) (by positivity) : (0 : ℝ) < min (1 / 4) ((1 - κ) / 4))),
      hbh_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hδ_lim.eventually (Iic_mem_nhds one_pos)] with s hs1 h1 h2 h3 h4
    have hst := hSt (y.β s) (hβst.trans (hβ_mono s (by linarith))) ν hν
    have ha0 : 0 ≤ refA ν (y.β s) := by linarith only [hst.1]
    have hβ0' : 0 < y.β s := by linarith [hChart.β_gt_one s (by linarith)]
    have hδ_le : (Nδ.mul sc.M0).eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ) ≤ 1 := by
      rw [show (1 : ℝ) - pExp ρ = -(pExp ρ - 1) by ring]
      exact (mul_le_mul_of_nonneg_right ((Nδ.mul sc.M0).eval_mono ha0 hst.2.2.1)
        (Real.rpow_nonneg hβ0'.le _)).trans h4
    exact ⟨hs1, h1, h2, h3, hδ_le⟩
  obtain ⟨s₁, hs₁_all⟩ := eventually_atTop.mp hev_s
  have hs₁_ge1 : 1 ≤ s₁ := (hs₁_all s₁ le_rfl).1
  have hs₁_pos : 0 < s₁ := by linarith
  -- Verify `T (y.τ s) Y ≤ (1 - 1/(2ρ)) Θ(s)` for ALL `s ≥ s₁` and ALL `|Y| ≥ r / 2`, AND `B'(s) ≥ 1`!
  have hlate_T : ∀ s ≥ s₁, ∀ Y : ℝ, r / 2 ≤ |Y| →
      T (y.τ s) Y ≤ (1 - 1 / (2 * (ρ : ℝ))) * (y.state s).Theta ρ := by
    intro s hs Y hY
    by_cases hY2R : 2 * C.R ≤ |Y|
    · exact hExtFlat s (by linarith) Y hY2R
    push Not at hY2R
    have hs0 : 0 ≤ s := by linarith
    obtain ⟨_, hlogB, hconstB, hbh_s, hδ_s⟩ := hs₁_all s hs
    have hst := hSt (y.β s) (hβst.trans (hβ_mono s hs0)) ν hν
    have hβ0' : 0 < y.β s := by linarith [hChart.β_gt_one s hs0]
    have hK0' : 0 < y.K s := hChart.K_pos hs0
    have hB0' : 0 < (y.state s).B ρ := hChart.B_pos hs0
    have hlam0 : 0 < (y.state s).lam ρ := Real.exp_pos _
    -- `lam s ≤ r / 6` so `x := |Y| / lam s ≥ 3 ≥ bh s`
    have hcalW_le : calW (y.β s) ≤ 4 * Real.log (y.β s) := by
      unfold calW
      have hlog0 : 0 < Real.log (y.β s) := Real.log_pos (hChart.β_gt_one s hs0)
      linarith only [Real.log_le_sub_one_of_pos hlog0]
    have hh_le : 2 * y.h s ≤ 1 := by
      have hm := (hTraj.1.1 s (mem_Ici.mpr hs0)).2.2.2
      dsimp only [ChartTraj.state] at hm
      linarith only [hm.2.1]
    have hlogB1 : Real.log (y.β s) ≤ (y.state s).B ρ / 32 := by
      have h1 := hlogB.trans (min_le_left _ _)
      have h2 := (div_le_iff₀ hB0').mp h1
      linarith only [h2]
    have hconstB1 : 20 + 2 * |Real.log (r / 6)| + 2 * |Real.log (r / 2)| + Real.log 50 ≤
        (y.state s).B ρ / 4 := by
      have h1 := hconstB.trans (min_le_left _ _)
      have h2 := (div_le_iff₀ hB0').mp h1
      linarith only [h2]
    have hlam_le : (y.state s).lam ρ ≤ r / 6 := by
      rw [← Real.exp_log hlam0, ← Real.exp_log (by positivity : (0 : ℝ) < r / 6)]
      apply Real.exp_le_exp.mpr
      have hlog_lam : Real.log ((y.state s).lam ρ) = (calW (y.β s) - (y.state s).B ρ) / 2 + y.h s :=
        Real.log_exp _
      rw [hlog_lam]
      have h1 : -Real.log (r / 6) ≤ |Real.log (r / 6)| := neg_le_abs _
      have h1nn : 0 ≤ |Real.log (r / 6)| := abs_nonneg _
      have h2 : 0 ≤ |Real.log (r / 2)| := abs_nonneg _
      have h3 : 0 ≤ Real.log 50 := Real.log_nonneg (by norm_num)
      linarith only [hcalW_le, hh_le, hlogB1, hconstB1, h1, h1nn, h2, h3]
    set x := |Y| / (y.state s).lam ρ
    have hx_ge3 : 3 ≤ x := by
      dsimp only [x]; rw [le_div_iff₀ hlam0]; linarith only [hlam_le, hY]
    have hx_le_2Xi : x ≤ 2 * (y.state s).Xi ρ C.R := by
      unfold ChartState.Xi; dsimp only [x]
      rw [show 2 * (C.R / (y.state s).lam ρ) = (2 * C.R) / (y.state s).lam ρ by ring]
      exact div_le_div_of_nonneg_right hY2R.le hlam0.le
    -- `cutPoint C.Kh P ≤ 2 ≤ x`
    have hbh_le2 : cutPoint C.Kh (refP ν (y.β s)) ≤ 2 := by
      have hP0 : 0 < refP ν (y.β s) := by linarith only [hst.2.2.2.2.2.2.2.1]
      have hPβ : y.β s ≤ refP ν (y.β s) := hst.2.2.2.2.2.1
      have hP_le6 : refP ν (y.β s) ≤ 6 * y.β s * Real.log (y.β s) := by
        nlinarith only [hst.2.2.2.2.2.2.1, hst.2.2.1, hβ0']
      have h6l : 6 * Real.log (y.β s) ≤ y.β s := by
        have hβ1000' : (1000 : ℝ) ≤ y.β s := hβ1000.trans (hβ_mono s hs0)
        have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < y.β s / 12)
        have h2 : Real.log (y.β s / 12) = Real.log (y.β s) - Real.log 12 := Real.log_div hβ0'.ne' (by norm_num)
        have h3 : Real.log 12 ≤ 3 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have : Real.exp (3 : ℝ) = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          rw [this]
          exact (by norm_num : (12 : ℝ) ≤ (2.7 : ℝ) ^ 3).trans
            (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3)
        linarith only [h1, h2, h3, hβ1000']
      have hlogP2 : Real.log (refP ν (y.β s)) ≤ 2 * Real.log (y.β s) := by
        have h := Real.log_le_log hP0 (by nlinarith only [hP_le6, h6l, hβ0'] : refP ν (y.β s) ≤ (y.β s) ^ 2)
        rw [Real.log_pow] at h; push_cast at h; exact h
      have hlog1 : 1 ≤ Real.log (y.β s) := by
        have := Real.log_le_log (Real.exp_pos 1)
          (Real.exp_one_lt_d9.le.trans (by linarith only [hβ1000, hβ_mono s hs0] : (2.7182818286 : ℝ) ≤ y.β s))
        rwa [Real.log_exp] at this
      have hc0 := innerC0_bounds
      unfold cutPoint
      have hnum : C.Kh * Real.log (refP ν (y.β s)) - innerC0 ≤ (C.Kh + 2) * (2 * Real.log (y.β s)) := by
        nlinarith only [hlogP2, hKh0, hc0.1, hlog1]
      have hdiv : (C.Kh * Real.log (refP ν (y.β s)) - innerC0) / refP ν (y.β s) ≤ 1 / 2 :=
        ((div_le_div_of_nonneg_right hnum hP0.le).trans
          (div_le_div_of_nonneg_left (by nlinarith only [hKh0, hlog1]) hβ0' hPβ)).trans hbh_s
      linarith only [hdiv]
    -- Use `(N3)` + `hot_flat_static`!
    have hN3 := (hH2 s hs0 s ⟨hs0, le_rfl⟩).1.2.2.1 x ⟨by
      change cutPoint C.Kh (refP ν (y.β s)) ≤ x; linarith only [hbh_le2, hx_ge3], hx_le_2Xi⟩
    have hv_le : (y.state s).rawZv ν ρ T x ≤ 2 := by
      have h1 : (y.state s).rawZv ν ρ T x ≤
          2 * (Nδ.eval (refA ν (y.β s)) * deltaScale sc.M0 ρ (refA ν (y.β s)) (y.β s)) := by
        simpa only [ChartTraj.state, ChartState.a] using hN3.2.2.2.2.1
      have h2 : Nδ.eval (refA ν (y.β s)) * deltaScale sc.M0 ρ (refA ν (y.β s)) (y.β s) ≤ 1 := by
        simpa only [deltaScale, PosPoly.eval_mul, mul_assoc] using hδ_s
      linarith only [h1, h2]
    have hstatic := (hHFS (y.β s) (hβhfs.trans (hβ_mono s hs0)) ν hν x hx_ge3).1
    have hw_hi : profW ν (y.β s) x ≤ 2 * Real.log (refP ν (y.β s)) - 2 * Real.log x + Real.log 50 := by
      linarith only [(abs_le.mp hstatic).2]
    have h2logP_le : 2 * Real.log (refP ν (y.β s)) ≤ calW (y.β s) + 5 := by
      linarith only [(abs_le.mp hst.2.2.2.2.2.2.2.2.1).2]
    have hlogx : Real.log x = Real.log |Y| - Real.log ((y.state s).lam ρ) :=
      Real.log_div (by linarith only [hr, hY]) hlam0.ne'
    have hloglam : Real.log ((y.state s).lam ρ) = (calW (y.β s) - (y.state s).B ρ) / 2 + y.h s :=
      Real.log_exp _
    have hlogY : Real.log (r / 2) ≤ Real.log |Y| := Real.log_le_log (by positivity) hY
    have hyh_le : (y.state s).yh ν x + (y.state s).rawZv ν ρ T x ≤ -((y.state s).B ρ / 2) := by
      have h1 : profW ν (y.β s) x - (calW (y.β s) + 2 * y.h s) ≤
          -(y.state s).B ρ + calW (y.β s) + 5 - 2 * Real.log (r / 2) + Real.log 50 := by
        linarith only [hw_hi, h2logP_le, hlogx, hloglam, hlogY]
      have h2 : -Real.log (r / 2) ≤ |Real.log (r / 2)| := neg_le_abs _
      have h3 : 0 ≤ |Real.log (r / 6)| := abs_nonneg _
      have h4 : 0 ≤ |Real.log (r / 2)| := abs_nonneg _
      change profW ν (y.β s) x - (calW (y.β s) + 2 * y.h s) + (y.state s).rawZv ν ρ T x ≤ -((y.state s).B ρ / 2)
      linarith only [h1, hcalW_le, hlogB1, hv_le, hconstB1, h2, h3, h4, hB0']
    -- Convert back to `T (y.τ s) Y = T (y.τ s) |Y|`
    have hctx := hCtx (s + 1) (by linarith)
    have hτ_mem : y.τ s ∈ Ico 0 (y.τ ((s + 1) + 1)) := hctx.τ_mem s ⟨hs0, by linarith⟩
    have hT_even : T (y.τ s) Y = T (y.τ s) |Y| := by
      rcases le_total 0 Y with hYnn | hYnp
      · rw [abs_of_nonneg hYnn]
      · rw [abs_of_nonpos hYnp, hctx.even_T (y.τ s) hτ_mem Y]
    rw [hT_even]
    obtain ⟨hΘ0, hq_eq, hΘB⟩ := DynCold.theta_facts hρ hβ0' hK0'
    have hq_pos : 0 < (y.state s).q := div_pos hβ0' hK0'
    have hT_eq : T (y.τ s) |Y| =
        (y.state s).Theta ρ + ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x) / (y.state s).q := by
      have hmul : (y.state s).lam ρ * x = |Y| := mul_div_cancel₀ _ hlam0.ne'
      have hτs : (y.state s).τ = y.τ s := rfl
      unfold ChartState.rawZv ChartState.yh
      rw [hmul, hτs]
      field_simp [hq_pos.ne']; ring
    have hBq : (y.state s).B ρ / (y.state s).q = (y.state s).Theta ρ / (ρ : ℝ) := by
      set θ : ℝ := (y.state s).Theta ρ
      have hθ_pos : 0 < θ := hΘ0
      have hθ_q : (y.state s).q = (ρ : ℝ) * θ ^ ((ρ : ℝ) - 1) := hq_eq
      have hθ_B : θ ^ (ρ : ℝ) = (y.state s).B ρ := hΘB
      rw [hθ_q, ← hθ_B, div_eq_div_iff (by positivity) hρ0.ne']
      have hpow : θ ^ ((ρ : ℝ) - 1) * θ = θ ^ (ρ : ℝ) := by
        rw [Real.rpow_sub_one hθ_pos.ne']; field_simp [hθ_pos.ne']
      calc θ ^ (ρ : ℝ) * (ρ : ℝ) = (ρ : ℝ) * (θ ^ ((ρ : ℝ) - 1) * θ) := by rw [hpow]; ring
        _ = θ * ((ρ : ℝ) * θ ^ ((ρ : ℝ) - 1)) := by ring
    rw [hT_eq]
    have hdiv_le : ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x) / (y.state s).q ≤
        -((y.state s).Theta ρ / (2 * (ρ : ℝ))) := by
      have h1 := div_le_div_of_nonneg_right hyh_le hq_pos.le
      have h2 : -((y.state s).B ρ / 2) / (y.state s).q = -((y.state s).Theta ρ / (2 * (ρ : ℝ))) := by
        rw [neg_div, div_div, mul_comm 2, ← div_div, hBq, div_div, mul_comm (ρ : ℝ) 2]
      linarith only [h1, h2]
    have hgoal : (y.state s).Theta ρ - (y.state s).Theta ρ / (2 * (ρ : ℝ)) =
        (1 - 1 / (2 * (ρ : ℝ))) * (y.state s).Theta ρ := by ring
    linarith only [hdiv_le, hgoal]
  -- Lower bound `B(s) ≥ s - s₁` for `s ≥ s₁` via `B'(s) ≥ 1`
  have hB_deriv_ge1 : ∀ s ≥ s₁, HasDerivAt (fun t => (y.state t).B ρ) (deriv (fun t => (y.state t).B ρ) s) s ∧
      1 ≤ deriv (fun t => (y.state t).B ρ) s := by
    intro s hs
    have hs0 : 0 ≤ s := by linarith
    have hs_pos : 0 < s := by linarith
    have hIci_mem : Ici (0 : ℝ) ∈ 𝓝 s := Filter.mem_of_superset (Ioi_mem_nhds hs_pos) Ioi_subset_Ici_self
    have hdβ : HasDerivAt y.β ((y.state s).phiBeta ν ρ) s :=
      (hTraj.1.2.2.2.2.2.2.2.1 s hs0).hasDerivAt hIci_mem
    have hdK : HasDerivAt y.K ((y.state s).phiK ν) s :=
      (hTraj.1.2.2.2.2.2.2.2.2.1 s hs0).hasDerivAt hIci_mem
    obtain ⟨hs', hdh'⟩ := hTraj.1.2.2.2.2.2.2.2.2.2.1 s hs0
    have hdh : HasDerivAt y.h hs' s := hdh'.hasDerivAt hIci_mem
    have hgauge_s : |(y.state s).b| + |y.h s| + |y.cVel ν s| ≤
        Ng.eval (refA ν (y.β s)) * (sc.M0.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) := by
      rw [← ChartTraj.cVelOn_eq_cVel_of_mem_nhds hIci_mem]; exact hgauge_bd s hs0
    have href := hRef_half y s (hβref.trans (hβ_mono s hs0)) (hK_bd s hs0).1 (hK_bd s hs0).2
      (hspd_bd s hs0).1 (hspd_bd s hs0).2 hgauge_s hdβ hdK hdh.differentiableAt
    have hst := hSt (y.β s) (hβst.trans (hβ_mono s hs0)) ν hν
    have ha0 : 0 < refA ν (y.β s) := by linarith only [hst.1]
    have hdiffB := href.2.2.2.2.2.2.2.1.2.1
    have hB2 := (abs_le.mp href.2.2.2.1).1
    have hge : 3 / 2 * refA ν (y.β s) ≤ deriv (fun t => (y.state t).B ρ) s := by
      have h1 : 3 / 2 ≤ deriv (fun t => (y.state t).B ρ) s / refA ν (y.β s) := by linarith only [hB2]
      exact (le_div_iff₀ ha0).mp h1
    exact ⟨hdiffB.hasDerivAt, by linarith only [hge, hst.1]⟩
  have hB_lin : ∀ s ≥ s₁, s - s₁ ≤ (y.state s).B ρ := by
    intro s hs
    have hmono : MonotoneOn (fun t => (y.state t).B ρ - t) (Ici s₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici s₁) ?_ ?_ ?_
      · intro t ht; exact ((hB_deriv_ge1 t ht).1.sub (hasDerivAt_id' t)).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Ici] at ht
        exact ((hB_deriv_ge1 t ht.le).1.sub (hasDerivAt_id' t)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ici] at ht
        have h1 := (hB_deriv_ge1 t ht.le).1.fun_sub (hasDerivAt_id' t)
        rw [h1.deriv]; linarith only [(hB_deriv_ge1 t ht.le).2]
    have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
    have hB1_nn : 0 ≤ (y.state s₁).B ρ := (hChart.B_pos (by linarith)).le
    linarith only [hle, hB1_nn]
  -- Define `g_ext` piecewise on `(0, y.τ s₁]` (constant bound `M₀`) and `(y.τ s₁, τinf)` (change of variables)
  have hctx1 := hCtx s₁ hs₁_pos
  have hτ1_lt : y.τ s₁ < y.τ (s₁ + 1) := (hctx1.τ_mem s₁ ⟨hs₁_pos.le, le_rfl⟩).2
  have hτ1_pos : 0 < y.τ s₁ := by
    have h1 := hτ_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs₁_pos.le) hs₁_pos; linarith only [hτ0, h1]
  have hτ1_lt_inf : y.τ s₁ < τinf := hτ_lt s₁ hs₁_pos.le
  obtain ⟨Mb, hMb⟩ := hctx1.sol.bounded (y.τ s₁) ⟨hτ1_pos.le, hτ1_lt⟩
  obtain ⟨Gb, hGb0, hGb⟩ := exists_bound_on_Icc (Real.continuous_exp.comp (continuous_pow ρ)) Mb
  have hMb0 : 0 ≤ Mb := le_trans (abs_nonneg _) (hMb 0 ⟨le_rfl, hτ1_pos.le⟩ 0).1
  -- On `(y.τ s₁, τinf)`, define `sInv σ` as the unique `s > s₁` with `y.τ s = σ`
  let sInv : ℝ → ℝ := fun σ =>
    if h : σ ∈ Ioo (y.τ s₁) τinf then
      Classical.choose (by
        have hmem : σ ∈ y.τ '' Ioi s₁ := (hτ_img s₁ hs₁_pos.le).symm ▸ h
        exact hmem)
    else s₁
  have hsInv_spec : ∀ σ ∈ Ioo (y.τ s₁) τinf, s₁ < sInv σ ∧ y.τ (sInv σ) = σ := fun σ hσ => by
    have heq : sInv σ = Classical.choose ((hτ_img s₁ hs₁_pos.le).symm ▸ hσ) := by
      dsimp only [sInv]
      split_ifs
      rfl
    rw [heq]
    exact Classical.choose_spec ((hτ_img s₁ hs₁_pos.le).symm ▸ hσ)
  have hsInv_τ : ∀ s ∈ Ioi s₁, sInv (y.τ s) = s := fun s hs => by
    have hmem : y.τ s ∈ Ioo (y.τ s₁) τinf := (hτ_img s₁ hs₁_pos.le) ▸ ⟨s, hs, rfl⟩
    obtain ⟨hgt, heq⟩ := hsInv_spec (y.τ s) hmem
    exact hτ_mono.injOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith [mem_Ioi.mp hs])) heq
  let g_ext : ℝ → ℝ := fun σ =>
    if σ ≤ y.τ s₁ then Mb * Gb else Fs * Real.exp (κ * (y.state (sInv σ)).B ρ)
  refine ⟨g_ext, ?_, ?_, ?_⟩
  · -- `IntegrableOn g_ext (Ioo 0 τinf)`: split into `Ioc 0 (y.τ s₁)` and `Ioo (y.τ s₁) τinf`
    have hsplit : Ioo 0 τinf = Ioc 0 (y.τ s₁) ∪ Ioo (y.τ s₁) τinf := by
      ext σ; simp only [mem_Ioo, mem_union, mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        rcases le_or_gt σ (y.τ s₁) with hle | hgt
        · exact Or.inl ⟨h1, hle⟩
        · exact Or.inr ⟨hgt, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans_lt hτ1_lt_inf⟩
        · exact ⟨hτ1_pos.trans h1, h2⟩
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · -- On `Ioc 0 (y.τ s₁)`, `g_ext σ = Mb * Gb`
      refine (integrableOn_const (C := Mb * Gb) (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun σ hσ => ?_) measurableSet_Ioc
      dsimp only [g_ext]; split_ifs with h
      · rfl
      · exact absurd hσ.2 h
    · -- On `Ioo (y.τ s₁) τinf = y.τ '' Ioi s₁`, use `integrableOn_image_iff_integrableOn_abs_deriv_smul`!
      rw [← hτ_img s₁ hs₁_pos.le, integrableOn_image_iff_integrableOn_abs_deriv_smul
        measurableSet_Ioi
        (fun s hs => ((hChart.deriv_τ s (by linarith [mem_Ioi.mp hs])).congr_deriv
          (chartState_lam_sq ρ (y.state s)).symm).hasDerivWithinAt)
        (hτ_mono.injOn.mono fun s hs => mem_Ici.mpr (by linarith [mem_Ioi.mp hs]))]
      -- Rewrite the pullback on `Ioi s₁` as `λ(s)^2 * Fs * exp(κ * B(s))`
      have hpb_eq : EqOn (fun s => |(y.state s).lam ρ ^ 2| • g_ext (y.τ s))
          (fun s => Fs * Real.exp (calW (y.β s) + 2 * y.h s - (1 - κ) * (y.state s).B ρ)) (Ioi s₁) := by
        intro s hs
        have hgt : y.τ s₁ < y.τ s :=
          hτ_mono (mem_Ici.mpr hs₁_pos.le) (mem_Ici.mpr (by linarith [mem_Ioi.mp hs])) (mem_Ioi.mp hs)
        have hg_val : g_ext (y.τ s) = Fs * Real.exp (κ * (y.state s).B ρ) := by
          dsimp only [g_ext]; split_ifs with h
          · exact absurd hgt (not_lt.mpr h)
          · rw [hsInv_τ s hs]
        dsimp only
        rw [hg_val, smul_eq_mul, abs_of_nonneg (sq_nonneg _), chartState_lam_sq]
        unfold ChartState.A
        dsimp only [ChartTraj.state]
        rw [mul_left_comm, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
      refine IntegrableOn.congr_fun ?_ hpb_eq.symm measurableSet_Ioi
      -- Dominate by `Fs * exp (-((1 - κ) / 2) * (s - s₁))` on `Ioi s₁`!
      have hexp_int : IntegrableOn (fun s => Fs * Real.exp (-((1 - κ) / 2) * (s - s₁))) (Ioi s₁) := by
        have hrew : (fun s => Fs * Real.exp (-((1 - κ) / 2) * (s - s₁))) =
            fun s => (Fs * Real.exp (((1 - κ) / 2) * s₁)) * Real.exp (-((1 - κ) / 2) * s) := by
          funext s; symm; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [hrew]
        exact (integrableOn_exp_mul_Ioi (by linarith : -((1 - κ) / 2) < 0) s₁).const_mul _
      have hcont_pb : ContinuousOn
          (fun s => Fs * Real.exp (calW (y.β s) + 2 * y.h s - (1 - κ) * (y.state s).B ρ)) (Ioi s₁) := by
        have hcβ : ContinuousOn y.β (Ioi s₁) := hTraj.1.2.2.1.mono fun s hs => mem_Ici.mpr (by linarith [mem_Ioi.mp hs])
        have hcK : ContinuousOn y.K (Ioi s₁) := hTraj.1.2.2.2.1.mono fun s hs => mem_Ici.mpr (by linarith [mem_Ioi.mp hs])
        have hch : ContinuousOn y.h (Ioi s₁) := hTraj.1.2.2.2.2.1.mono fun s hs => mem_Ici.mpr (by linarith [mem_Ioi.mp hs])
        have hcW : ContinuousOn (fun s => calW (y.β s)) (Ioi s₁) := fun s hs => by
          have hβ1 : 1 < y.β s := hChart.β_gt_one s (by linarith [mem_Ioi.mp hs])
          have hlog0 : 0 < Real.log (y.β s) := Real.log_pos hβ1
          exact (((Real.continuousAt_log (by linarith)).const_mul 2).add
            (((Real.continuousAt_log hlog0.ne').comp (Real.continuousAt_log (by linarith))).const_mul 2)).comp_continuousWithinAt
            (hcβ s hs)
        have hcB : ContinuousOn (fun s => (y.state s).B ρ) (Ioi s₁) := fun s hs => by
          have hs0 : 0 ≤ s := by linarith [mem_Ioi.mp hs]
          have hβ0' : 0 < y.β s := by linarith [hChart.β_gt_one s hs0]
          have hK0' : 0 < y.K s := hChart.K_pos hs0
          exact ((hcβ s hs).div (continuousWithinAt_const.mul (hcK s hs)) (mul_pos hρ0 hK0').ne').rpow_const
            (Or.inl (div_pos hβ0' (mul_pos hρ0 hK0')).ne')
        exact continuousOn_const.mul
          (Real.continuous_exp.comp_continuousOn ((hcW.add (continuousOn_const.mul hch)).sub
            (continuousOn_const.mul hcB)))
      refine hexp_int.mono' (hcont_pb.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs_ge : s₁ ≤ s := le_of_lt (mem_Ioi.mp hs)
      have hs0 : 0 ≤ s := by linarith
      obtain ⟨_, hlogB, hconstB, _, _⟩ := hs₁_all s hs_ge
      have hB0' : 0 < (y.state s).B ρ := hChart.B_pos hs0
      have hcalW_le : calW (y.β s) ≤ 4 * Real.log (y.β s) := by
        unfold calW
        have hlog0 : 0 < Real.log (y.β s) := Real.log_pos (hChart.β_gt_one s hs0)
        linarith only [Real.log_le_sub_one_of_pos hlog0]
      have hh_le : 2 * y.h s ≤ 1 := by
        have hm := (hTraj.1.1 s (mem_Ici.mpr hs0)).2.2.2
        dsimp only [ChartTraj.state] at hm
        linarith only [hm.2.1]
      have hlogB2 : 4 * Real.log (y.β s) ≤ (1 - κ) / 4 * (y.state s).B ρ := by
        have h1 := (div_le_iff₀ hB0').mp (hlogB.trans (min_le_right _ _))
        linarith only [h1]
      have h1_le : (1 : ℝ) ≤ (1 - κ) / 4 * (y.state s).B ρ := by
        have h1 := (div_le_iff₀ hB0').mp (hconstB.trans (min_le_right _ _))
        have h2 : 0 ≤ Real.log 50 := Real.log_nonneg (by norm_num)
        have h3 : 0 ≤ |Real.log (r / 6)| := abs_nonneg _
        have h4 : 0 ≤ |Real.log (r / 2)| := abs_nonneg _
        linarith only [h1, h2, h3, h4]
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos hFs_pos (Real.exp_pos _))]
      apply mul_le_mul_of_nonneg_left _ hFs_pos.le
      apply Real.exp_le_exp.mpr
      have hB_ge_s := hB_lin s hs_ge
      nlinarith only [hcalW_le, hh_le, hlogB2, h1_le, hB_ge_s, h1mκ_pos]
  · -- Nonnegativity of `g_ext`
    intro σ _
    dsimp only [g_ext]
    split_ifs <;> positivity
  · -- Pointwise domination `F σ Y * expPow ρ (T σ Y) ≤ g_ext σ` on `|Y| ≥ r / 2`
    intro σ hσ Y hY
    dsimp only [g_ext]
    split_ifs with hle
    · have hb := hMb σ ⟨hσ.1.le, hle⟩ Y
      have hF_nn : 0 ≤ F σ Y := hctx1.nonneg_F σ ⟨hσ.1.le, hle.trans_lt hτ1_lt⟩ Y
      have hE_nn : 0 ≤ expPow ρ (T σ Y) := (expPow_pos ρ _).le
      calc F σ Y * expPow ρ (T σ Y) ≤ |F σ Y| * |expPow ρ (T σ Y)| :=
            mul_le_mul (le_abs_self _) (le_abs_self _) hE_nn (abs_nonneg _)
        _ ≤ Mb * Gb := mul_le_mul hb.1 (hGb _ hb.2) (abs_nonneg _) hMb0
    · push Not at hle
      obtain ⟨hs_gt, hτ_eq⟩ := hsInv_spec σ ⟨hle, hσ.2⟩
      set s := sInv σ
      rw [← hτ_eq]
      have hF_le := (hF_glob (y.τ s) ⟨hτ_eq.symm ▸ hσ.1.le, hτ_eq.symm ▸ hσ.2⟩ Y).2
      have hT_nn : 0 ≤ T (y.τ s) Y := (hH2 s (by linarith) s ⟨by linarith, le_rfl⟩).2.1 Y |>.1
      have hT_le := hlate_T s hs_gt.le Y hY
      have hs0 : 0 ≤ s := by linarith
      have hβ0' : 0 < y.β s := by linarith [hChart.β_gt_one s hs0]
      obtain ⟨hΘ0, _, hΘB⟩ := DynCold.theta_facts hρ hβ0' (hChart.K_pos hs0)
      have h1m_eq : 1 - 1 / (ρ : ℝ) + 1 / (2 * (ρ : ℝ)) = 1 - 1 / (2 * (ρ : ℝ)) := by
        field_simp [hρ0.ne']; ring
      have hpow_le : T (y.τ s) Y ^ (ρ : ℝ) ≤ κ * (y.state s).B ρ :=
        terminal_kappa_bound (ε := 1 / (2 * (ρ : ℝ))) hρ0 hT_nn hΘ0.le hΘB
          (by rw [h1m_eq]; exact h1m_pos.le)
          (by rw [h1m_eq, mul_comm]; exact hT_le)
          (by rw [h1m_eq])
      have hexp_le : expPow ρ (T (y.τ s) Y) ≤ Real.exp (κ * (y.state s).B ρ) := by
        unfold expPow; rw [← Real.rpow_natCast]; exact Real.exp_le_exp.mpr hpow_le
      exact mul_le_mul hF_le hexp_le (expPow_pos ρ _).le hFs_pos.le

/-! ### 4. Uniform exterior boundedness and exact terminal Duhamel representation -/

/-- The candidate terminal temperature profile `T_*(X)` defined by the terminal Duhamel integral
from `τ = 0` to `τ = τinf` (for `X ≠ 0`). -/
noncomputable def terminalTemp (T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (ρ : ℕ) (τinf X : ℝ) : ℝ :=
  (∫ Y, heatKernel τinf (X - Y) * T₀ Y) +
  ∫ p in Ioo 0 τinf ×ˢ univ, heatKernel (τinf - p.1) (X - p.2) * (F p.1 p.2 * expPow ρ (T p.1 p.2))

/-- **Uniform exterior boundedness**: from `source_integrableOn` and `exterior_source_majorant`,
`T` is uniformly bounded on `[0, τinf) × {|X| ≥ r}` for every `r > 0`. -/
theorem uniform_exterior_boundedness {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {τinf : ℝ} {y : ChartTraj}
    (hν0 : 0 < ν) (hF₀ : IsAdmissibleDatum F₀) (hT₀ : IsAdmissibleDatum T₀)
    (hτinf_pos : 0 < τinf) (hτlim : Tendsto y.τ atTop (𝓝 τinf))
    (hCtx : ∀ s > 0, ChartCtx ν ρ F₀ T₀ (y.τ (s + 1)) F T y 0 s)
    (hExt : ∀ r > 0, ∃ g_ext : ℝ → ℝ, IntegrableOn g_ext (Ioo 0 τinf) ∧
      (∀ σ ∈ Ioo 0 τinf, 0 ≤ g_ext σ) ∧
      ∀ σ ∈ Ioo 0 τinf, ∀ Y : ℝ, r / 2 ≤ |Y| → F σ Y * expPow ρ (T σ Y) ≤ g_ext σ) :
    ∀ r > 0, ∃ M : ℝ, ∀ τ ∈ Ico 0 τinf, ∀ X : ℝ, r ≤ |X| → |T τ X| ≤ M := by
  intro r hr
  have hg_cont : Continuous (expPow ρ) := Real.continuous_exp.comp (continuous_pow ρ)
  obtain ⟨MT, hMT⟩ := hT₀.compactSupport.exists_bound_of_continuous hT₀.smooth.continuous
  have hMT_nn : 0 ≤ MT := le_trans (norm_nonneg _) (hMT 0)
  obtain ⟨g_ext, hg_int, hg_nn, hg_dom⟩ := hExt r hr
  have hsrc_int := source_integrableOn hν0 hF₀ hτinf_pos hτlim hCtx
  set S_tot : ℝ := ∫ p in Ioo 0 τinf ×ˢ univ, F p.1 p.2 * expPow ρ (T p.1 p.2)
  set G_tot : ℝ := ∫ σ in Ioo 0 τinf, g_ext σ
  refine ⟨MT + (2 / r) * S_tot + G_tot, fun τ hτ X hX => ?_⟩
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hτlim.eventually (lt_mem_nhds hτ.2))
  set s : ℝ := max S 1
  have hctx := hCtx s (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hτ_lt : τ < y.τ (s + 1) := hS (s + 1) (le_trans (le_max_left _ _) (by linarith))
  have hT_nn : 0 ≤ T τ X := hctx.nonneg_T τ ⟨hτ.1, hτ_lt⟩ X
  rw [abs_of_nonneg hT_nn]
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
  · rw [hctx.sol.initial_T X]
    have h1 : T₀ X ≤ MT := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMT X)
    have hS_nn : 0 ≤ S_tot := setIntegral_nonneg (measurableSet_Ioo.prod MeasurableSet.univ) fun p hp => by
      obtain ⟨S', hS'⟩ := eventually_atTop.mp (hτlim.eventually (lt_mem_nhds hp.1.2))
      have hctx' := hCtx (max S' 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
      exact mul_nonneg (hctx'.nonneg_F p.1 ⟨hp.1.1.le, hS' _ (le_trans (le_max_left _ _) (by linarith))⟩ p.2)
        (expPow_pos ρ _).le
    have hG_nn : 0 ≤ G_tot := setIntegral_nonneg measurableSet_Ioo fun σ hσ => hg_nn σ hσ
    have : 0 ≤ (2 / r) * S_tot := mul_nonneg (by positivity) hS_nn
    linarith only [h1, this, hG_nn]
  -- For `0 < τ < τinf`, apply `temperature_duhamel_from` from `a = 0` to `t = τ`!
  have hduh := hctx.sol.temperature_duhamel_from hg_cont le_rfl hτ_pos hτ_lt X
  rw [sub_zero] at hduh
  have hT0_eq : T 0 = T₀ := funext hctx.sol.initial_T
  rw [hT0_eq] at hduh
  have hterm1 : (∫ Y, heatKernel τ (X - Y) * T₀ Y) ≤ MT :=
    (le_abs_self _).trans (abs_heatConv_le hτ_pos hT₀.smooth.continuous.aestronglyMeasurable
      (fun Y => by simpa [Real.norm_eq_abs] using hMT Y) X)
  -- Split the Duhamel source integral on `σ ∈ (0, τ)` into `Y ∈ Ioo (-r/2) (r/2)` and its complement!
  obtain ⟨M, hM⟩ := hctx.sol.bounded τ ⟨hτ_pos.le, hτ_lt⟩
  obtain ⟨G, hG0, hG⟩ := exists_bound_on_Icc hg_cont M
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 ⟨le_rfl, hτ_pos.le⟩ 0).1
  let src : ℝ → ℝ → ℝ := fun σ Y => F σ Y * expPow ρ (T σ Y)
  have hsrc_nn : ∀ σ ∈ Ioo 0 τ, ∀ Y, 0 ≤ src σ Y := fun σ hσ Y =>
    mul_nonneg (hctx.nonneg_F σ ⟨hσ.1.le, hσ.2.trans hτ_lt⟩ Y) (expPow_pos ρ _).le
  have hsrc_bdd : ∀ σ ∈ Ioo 0 τ, ∀ Y, |src σ Y| ≤ M * G := fun σ hσ Y => by
    have hb := hM σ ⟨hσ.1.le, hσ.2.le⟩ Y
    rw [abs_mul]; exact mul_le_mul hb.1 (hG _ hb.2) (abs_nonneg _) hM0
  have hslice : ∀ σ ∈ Ioo 0 τ, Continuous (src σ) := fun σ hσ => by
    have hFσ : Continuous (F σ) := hctx.sol.cont_F.comp_continuous (continuous_const.prodMk continuous_id)
      fun Y => ⟨⟨hσ.1.le, hσ.2.trans hτ_lt⟩, mem_univ Y⟩
    have hTσ : Continuous (T σ) := hctx.sol.cont_T.comp_continuous (continuous_const.prodMk continuous_id)
      fun Y => ⟨⟨hσ.1.le, hσ.2.trans hτ_lt⟩, mem_univ Y⟩
    exact hFσ.mul (hg_cont.comp hTσ)
  set U : Set ℝ := Ioo (-(r / 2)) (r / 2)
  have hU_meas : MeasurableSet U := measurableSet_Ioo
  -- For each `σ ∈ Ioo 0 τ`, bound `∫ Y, G(τ - σ, X - Y) * src σ Y ≤ (2 / r) * (∫ Y, src σ Y) + g_ext σ`
  -- Using `Integrable` of `src` on `Ioo 0 τinf ×ˢ univ` via Tonelli!
  have hsrc_int_prod : Integrable (fun p : ℝ × ℝ => src p.1 p.2)
      ((volume.restrict (Ioo 0 τinf)).prod volume) := by
    have hprod_meas : (volume.restrict (Ioo 0 τinf ×ˢ (univ : Set ℝ)) : Measure (ℝ × ℝ)) =
        (volume.restrict (Ioo 0 τinf)).prod volume := by
      rw [Measure.restrict_prod_eq_prod_univ]; rfl
    rwa [IntegrableOn, hprod_meas] at hsrc_int
  have hae_src_int : ∀ᵐ σ ∂(volume.restrict (Ioo 0 τ)), Integrable (src σ) := by
    have h1 := hsrc_int_prod.prod_right_ae
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hτ.2.le) h1
  have hpt_bd : ∀ᵐ σ ∂(volume.restrict (Ioo 0 τ)),
      (∫ Y, heatKernel (τ - σ) (X - Y) * src σ Y) ≤ (2 / r) * (∫ Y, src σ Y) + g_ext σ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_src_int] with σ hσ hσ_int
    have hint_k : Integrable (fun Y => heatKernel (τ - σ) (X - Y) * src σ Y) :=
      integrable_heatConv (sub_pos.mpr hσ.2) (hslice σ hσ).aestronglyMeasurable (hsrc_bdd σ hσ) X
    rw [← integral_add_compl hU_meas hint_k]
    have hnear : (∫ Y in U, heatKernel (τ - σ) (X - Y) * src σ Y) ≤ (2 / r) * (∫ Y, src σ Y) := by
      have h1 : (∫ Y in U, heatKernel (τ - σ) (X - Y) * src σ Y) ≤ ∫ Y in U, (2 / r) * src σ Y := by
        refine setIntegral_mono_on hint_k.integrableOn (hσ_int.const_mul (2 / r)).integrableOn hU_meas fun Y hY => ?_
        have hYabs : |Y| < r / 2 := abs_lt.mpr hY
        have hXY : r / 2 ≤ |X - Y| := by
          have htri := abs_sub_abs_le_abs_sub X Y
          linarith only [htri, hX, hYabs]
        have hk_le : heatKernel (τ - σ) (X - Y) ≤ 2 / r := by
          have hk1 := heatKernel_le_inv_abs (sub_pos.mpr hσ.2) (abs_pos.mp (by linarith only [hr, hXY]))
          have hk2 : 1 / |X - Y| ≤ 2 / r := by
            rw [div_le_div_iff₀ (by linarith only [hr, hXY]) hr]; linarith only [hXY]
          exact hk1.trans hk2
        exact mul_le_mul_of_nonneg_right hk_le (hsrc_nn σ hσ Y)
      have h2 : (∫ Y in U, (2 / r) * src σ Y) ≤ ∫ Y, (2 / r) * src σ Y :=
        setIntegral_le_integral (hσ_int.const_mul (2 / r))
          (Eventually.of_forall fun Y => mul_nonneg (by positivity) (hsrc_nn σ hσ Y))
      have h3 : (∫ Y, (2 / r) * src σ Y) = (2 / r) * ∫ Y, src σ Y := integral_const_mul _ _
      linarith only [h1, h2, h3]
    have hfar : (∫ Y in Uᶜ, heatKernel (τ - σ) (X - Y) * src σ Y) ≤ g_ext σ := by
      have hk_int : Integrable (fun Y => heatKernel (τ - σ) (X - Y) * g_ext σ) :=
        ((integrable_heatKernel (sub_pos.mpr hσ.2)).comp_sub_left X).mul_const (g_ext σ)
      have h1 : (∫ Y in Uᶜ, heatKernel (τ - σ) (X - Y) * src σ Y) ≤
          ∫ Y in Uᶜ, heatKernel (τ - σ) (X - Y) * g_ext σ := by
        refine setIntegral_mono_on hint_k.integrableOn hk_int.integrableOn hU_meas.compl fun Y hY => ?_
        have hYabs : r / 2 ≤ |Y| := by
          by_contra hlt; push Not at hlt; exact hY (abs_lt.mp hlt)
        exact mul_le_mul_of_nonneg_left (hg_dom σ ⟨hσ.1, hσ.2.trans hτ.2⟩ Y hYabs) (heatKernel_nonneg _ _)
      have h2 : (∫ Y in Uᶜ, heatKernel (τ - σ) (X - Y) * g_ext σ) ≤
          ∫ Y, heatKernel (τ - σ) (X - Y) * g_ext σ :=
        setIntegral_le_integral hk_int (Eventually.of_forall fun Y =>
          mul_nonneg (heatKernel_nonneg _ _) (hg_nn σ ⟨hσ.1, hσ.2.trans hτ.2⟩))
      have h3 : (∫ Y, heatKernel (τ - σ) (X - Y) * g_ext σ) = g_ext σ := by
        rw [integral_mul_const, integral_sub_left_eq_self (heatKernel (τ - σ)) volume X,
          integral_heatKernel (sub_pos.mpr hσ.2), one_mul]
      linarith only [h1, h2, h3]
    linarith only [hnear, hfar]
  -- Integrate `hpt_bd` over `σ ∈ Ioo 0 τ`
  have hlhs_int : IntegrableOn (fun σ => ∫ Y, heatKernel (τ - σ) (X - Y) * src σ Y) (Ioo 0 τ) := by
    have hcont_k : ContinuousOn (fun p : ℝ × ℝ => heatKernel (τ - p.1) (X - p.2)) (Ioo 0 τ ×ˢ univ) :=
      fun _ hp => (heatKernel_sub_continuousAt hp.1.2).continuousWithinAt
    have hsrc_cont_τ : ContinuousOn (fun p : ℝ × ℝ => src p.1 p.2) (Ioo 0 τ ×ˢ univ) :=
      (source_continuousOn hτlim hCtx).mono (prod_mono (Ioo_subset_Ioo_right hτ.2.le) Subset.rfl)
    have hm := (hcont_k.mul hsrc_cont_τ).aestronglyMeasurable (μ := volume.prod volume)
      (measurableSet_Ioo.prod MeasurableSet.univ)
    rw [← Measure.restrict_prod_eq_prod_univ] at hm
    refine (integrableOn_const (C := M * G) (hs := measure_Ioo_lt_top.ne)).mono' hm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
    rw [Real.norm_eq_abs]
    exact abs_heatConv_le (sub_pos.mpr hσ.2) (hslice σ hσ).aestronglyMeasurable (hsrc_bdd σ hσ) X
  have hint_left : IntegrableOn (fun σ => ∫ Y, src σ Y) (Ioo 0 τinf) := hsrc_int_prod.integral_prod_left
  have hrhs1_int : IntegrableOn (fun σ => (2 / r) * ∫ Y, src σ Y) (Ioo 0 τ) :=
    (hint_left.mono_set (Ioo_subset_Ioo_right hτ.2.le)).const_mul (2 / r)
  have hrhs2_int : IntegrableOn g_ext (Ioo 0 τ) := hg_int.mono_set (Ioo_subset_Ioo_right hτ.2.le)
  have hterm2 : (∫ σ in (0 : ℝ)..τ, ∫ Y, heatKernel (τ - σ) (X - Y) * src σ Y) ≤
      (2 / r) * S_tot + G_tot := by
    rw [intervalIntegral.integral_of_le hτ_pos.le, integral_Ioc_eq_integral_Ioo]
    have h1 := integral_mono_ae hlhs_int (hrhs1_int.add hrhs2_int) hpt_bd
    have h1_rhs : (∫ σ in Ioo 0 τ, ((fun σ => (2 / r) * ∫ Y, src σ Y) + g_ext) σ) =
        (2 / r) * (∫ σ in Ioo 0 τ, ∫ Y, src σ Y) + ∫ σ in Ioo 0 τ, g_ext σ := by
      change (∫ σ in Ioo 0 τ, (2 / r) * (∫ Y, src σ Y) + g_ext σ) = _
      rw [integral_add hrhs1_int hrhs2_int, integral_const_mul]
    rw [h1_rhs] at h1
    have h2 : (∫ σ in Ioo 0 τ, ∫ Y, src σ Y) ≤ S_tot := by
      have hS_eq : S_tot = ∫ σ in Ioo 0 τinf, ∫ Y, src σ Y := by
        dsimp only [S_tot]
        have hprod_meas : (volume.restrict (Ioo 0 τinf ×ˢ (univ : Set ℝ)) : Measure (ℝ × ℝ)) =
            (volume.restrict (Ioo 0 τinf)).prod volume := by
          rw [Measure.restrict_prod_eq_prod_univ]; rfl
        rw [hprod_meas, integral_prod _ hsrc_int_prod]
      rw [hS_eq]
      exact setIntegral_mono_set hsrc_int_prod.integral_prod_left
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
          refine integral_nonneg fun Y => ?_
          obtain ⟨S', hS'⟩ := eventually_atTop.mp (hτlim.eventually (lt_mem_nhds hσ.2))
          have hctx' := hCtx (max S' 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
          exact mul_nonneg (hctx'.nonneg_F σ ⟨hσ.1.le, hS' _ (le_trans (le_max_left _ _) (by linarith))⟩ Y)
            (expPow_pos ρ _).le)
        (Eventually.of_forall (Ioo_subset_Ioo_right hτ.2.le))
    have h3 : (∫ σ in Ioo 0 τ, g_ext σ) ≤ G_tot :=
      setIntegral_mono_set hg_int
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ; exact hg_nn σ hσ)
        (Eventually.of_forall (Ioo_subset_Ioo_right hτ.2.le))
    have h2' : (2 / r) * (∫ σ in Ioo 0 τ, ∫ Y, src σ Y) ≤ (2 / r) * S_tot :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith only [h1, h2', h3]
  linarith only [hduh, hterm1, hterm2]

set_option maxHeartbeats 1600000 in
/-- **Terminal limit and exact terminal Duhamel formula from any `a ∈ [0, τinf)`**:
for every `X ≠ 0` and every `a ∈ [0, τinf)`:
1. `(σ, Y) ↦ heatKernel (τinf - σ) (X - Y) * (F σ Y * expPow ρ (T σ Y))` is integrable on
   `Ioo a τinf ×ˢ univ`.
2. `T τ X → (∫ Y, heatKernel (τinf - a) (X - Y) * T a Y) + ∫ p in Ioo a τinf ×ˢ univ, heatKernel (τinf - p.1) (X - p.2) * S p.1 p.2` as `τ ↑ τinf`.
3. Taking `a = 0` yields `T τ X → terminalTemp T₀ F T ρ τinf X`, and by uniqueness of limits,
   the exact terminal Duhamel identity holds for every `a ∈ [0, τinf)`! -/
theorem terminal_limit_and_duhamel {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {τinf : ℝ} {y : ChartTraj}
    (hν0 : 0 < ν) (hF₀ : IsAdmissibleDatum F₀) (_hT₀ : IsAdmissibleDatum T₀)
    (hτinf_pos : 0 < τinf) (hτlim : Tendsto y.τ atTop (𝓝 τinf))
    (hCtx : ∀ s > 0, ChartCtx ν ρ F₀ T₀ (y.τ (s + 1)) F T y 0 s)
    (hExt : ∀ r > 0, ∃ g_ext : ℝ → ℝ, IntegrableOn g_ext (Ioo 0 τinf) ∧
      (∀ σ ∈ Ioo 0 τinf, 0 ≤ g_ext σ) ∧
      ∀ σ ∈ Ioo 0 τinf, ∀ Y : ℝ, r / 2 ≤ |Y| → F σ Y * expPow ρ (T σ Y) ≤ g_ext σ) :
    (∀ X : ℝ, X ≠ 0 →
      Tendsto (fun τ => T τ X) (𝓝[<] τinf) (𝓝 (terminalTemp T₀ F T ρ τinf X))) ∧
    (∀ X : ℝ, X ≠ 0 → ∀ a ∈ Ico 0 τinf,
      IntegrableOn (fun p : ℝ × ℝ => heatKernel (τinf - p.1) (X - p.2) *
          (F p.1 p.2 * expPow ρ (T p.1 p.2))) (Ioo a τinf ×ˢ univ) ∧
      terminalTemp T₀ F T ρ τinf X =
        (∫ Y, heatKernel (τinf - a) (X - Y) * T a Y) +
        ∫ p in Ioo a τinf ×ˢ univ, heatKernel (τinf - p.1) (X - p.2) *
          (F p.1 p.2 * expPow ρ (T p.1 p.2))) := by
  have hg_cont : Continuous (expPow ρ) := Real.continuous_exp.comp (continuous_pow ρ)
  have hsrc_int := source_integrableOn hν0 hF₀ hτinf_pos hτlim hCtx
  have hsrc_cont := source_continuousOn hτlim hCtx
  let src : ℝ → ℝ → ℝ := fun σ Y => F σ Y * expPow ρ (T σ Y)
  have hsrc_nn : ∀ σ ∈ Ioo 0 τinf, ∀ Y, 0 ≤ src σ Y := fun σ hσ Y => by
    obtain ⟨S', hS'⟩ := eventually_atTop.mp (hτlim.eventually (lt_mem_nhds hσ.2))
    have hctx' := hCtx (max S' 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
    exact mul_nonneg (hctx'.nonneg_F σ ⟨hσ.1.le, hS' _ (le_trans (le_max_left _ _) (by linarith))⟩ Y)
      (expPow_pos ρ _).le
  have hslice_all : ∀ σ ∈ Ioo 0 τinf, Continuous (src σ) := fun σ hσ => by
    obtain ⟨S', hS'⟩ := eventually_atTop.mp (hτlim.eventually (lt_mem_nhds hσ.2))
    have hctx' := hCtx (max S' 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
    have hlt := hS' (max S' 1 + 1) (le_trans (le_max_left _ _) (by linarith))
    have hFσ : Continuous (F σ) := hctx'.sol.cont_F.comp_continuous (continuous_const.prodMk continuous_id)
      fun Y => ⟨⟨hσ.1.le, hlt⟩, mem_univ Y⟩
    have hTσ : Continuous (T σ) := hctx'.sol.cont_T.comp_continuous (continuous_const.prodMk continuous_id)
      fun Y => ⟨⟨hσ.1.le, hlt⟩, mem_univ Y⟩
    exact hFσ.mul (hg_cont.comp hTσ)
  -- Core lemma: for any `X ≠ 0` and any `a ∈ Ico 0 τinf`, prove integrability AND `T t X → RHS(a)`
  have hcore : ∀ X : ℝ, X ≠ 0 → ∀ a ∈ Ico 0 τinf,
      IntegrableOn (fun p : ℝ × ℝ => heatKernel (τinf - p.1) (X - p.2) * src p.1 p.2) (Ioo a τinf ×ˢ univ) ∧
      Tendsto (fun t => T t X) (𝓝[<] τinf)
        (𝓝 ((∫ Y, heatKernel (τinf - a) (X - Y) * T a Y) +
          ∫ p in Ioo a τinf ×ˢ univ, heatKernel (τinf - p.1) (X - p.2) * src p.1 p.2)) := by
    intro X hX a ha
    set r : ℝ := |X|
    have hr : 0 < r := abs_pos.mpr hX
    obtain ⟨g_ext, hg_int, hg_nn, hg_dom⟩ := hExt r hr
    set U : Set ℝ := Ioo (-(r / 2)) (r / 2)
    have hU_meas : MeasurableSet U := measurableSet_Ioo
    have hsub_a : Ioo a τinf ⊆ Ioo 0 τinf := fun σ hσ => ⟨ha.1.trans_lt hσ.1, hσ.2⟩
    -- Joint continuity and integrability of `K(τinf - p.1, X - p.2) * src p.1 p.2` on `Ioo a τinf ×ˢ univ`
    have hcont_k : ContinuousOn (fun p : ℝ × ℝ => heatKernel (τinf - p.1) (X - p.2)) (Ioo a τinf ×ˢ univ) :=
      fun _ hp => (heatKernel_sub_continuousAt hp.1.2).continuousWithinAt
    have hprod_cont : ContinuousOn (fun p : ℝ × ℝ => heatKernel (τinf - p.1) (X - p.2) * src p.1 p.2)
        (Ioo a τinf ×ˢ univ) :=
      hcont_k.mul (hsrc_cont.mono (prod_mono hsub_a Subset.rfl))
    have hprod_meas : (volume.restrict (Ioo a τinf ×ˢ (univ : Set ℝ)) : Measure (ℝ × ℝ)) =
        (volume.restrict (Ioo a τinf)).prod volume := by
      rw [Measure.restrict_prod_eq_prod_univ]; rfl
    have hint_lim : IntegrableOn (fun p : ℝ × ℝ => heatKernel (τinf - p.1) (X - p.2) * src p.1 p.2)
        (Ioo a τinf ×ˢ univ) := by
      have haes := hprod_cont.aestronglyMeasurable (μ := volume.prod volume)
        (measurableSet_Ioo.prod MeasurableSet.univ)
      refine ⟨haes, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (∫⁻ p in Ioo a τinf ×ˢ univ, ‖heatKernel (τinf - p.1) (X - p.2) * src p.1 p.2‖ₑ) =
          ∫⁻ p in Ioo a τinf ×ˢ univ, ENNReal.ofReal (heatKernel (τinf - p.1) (X - p.2) * src p.1 p.2) := by
        refine setLIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun p hp => ?_
        rw [Real.eNorm_eq_ofReal (mul_nonneg (heatKernel_nonneg _ _) (hsrc_nn p.1 (hsub_a hp.1) p.2))]
      rw [heq, hprod_meas]
      have haem : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (heatKernel (τinf - p.1) (X - p.2) * src p.1 p.2))
          ((volume.restrict (Ioo a τinf)).prod volume) := by
        rw [← hprod_meas]
        exact (ENNReal.continuous_ofReal.comp_continuousOn hprod_cont).aemeasurable
          (measurableSet_Ioo.prod MeasurableSet.univ)
      rw [lintegral_prod _ haem]
      -- Bound inner `lintegral` by `ofReal ((2 / r) * ∫ Y, src σ Y) + ofReal (g_ext σ)` (actually via `ofReal` split!)
      have hbd_σ : ∀ σ ∈ Ioo a τinf,
          (∫⁻ Y, ENNReal.ofReal (heatKernel (τinf - σ) (X - Y) * src σ Y)) ≤
            ENNReal.ofReal (2 / r) * (∫⁻ Y, ENNReal.ofReal (src σ Y)) + ENNReal.ofReal (g_ext σ) := by
        intro σ hσ
        have hsplit_Y : (∫⁻ Y, ENNReal.ofReal (heatKernel (τinf - σ) (X - Y) * src σ Y)) =
            (∫⁻ Y in U, ENNReal.ofReal (heatKernel (τinf - σ) (X - Y) * src σ Y)) +
            (∫⁻ Y in Uᶜ, ENNReal.ofReal (heatKernel (τinf - σ) (X - Y) * src σ Y)) :=
          (lintegral_add_compl _ hU_meas).symm
        rw [hsplit_Y]
        refine add_le_add ?_ ?_
        · calc (∫⁻ Y in U, ENNReal.ofReal (heatKernel (τinf - σ) (X - Y) * src σ Y))
              ≤ ∫⁻ Y in U, ENNReal.ofReal (2 / r) * ENNReal.ofReal (src σ Y) := by
                refine setLIntegral_mono' hU_meas fun Y hY => ?_
                rw [← ENNReal.ofReal_mul (by positivity)]
                apply ENNReal.ofReal_le_ofReal
                have hYabs : |Y| < r / 2 := abs_lt.mpr hY
                have hXY : r / 2 ≤ |X - Y| := by linarith only [abs_sub_abs_le_abs_sub X Y, hYabs]
                have hk_le : heatKernel (τinf - σ) (X - Y) ≤ 2 / r :=
                  (heatKernel_le_inv_abs (sub_pos.mpr hσ.2) (abs_pos.mp (by linarith only [hr, hXY]))).trans
                    (by rw [div_le_div_iff₀ (by linarith only [hr, hXY]) hr]; linarith only [hXY])
                exact mul_le_mul_of_nonneg_right hk_le (hsrc_nn σ (hsub_a hσ) Y)
            _ ≤ ∫⁻ Y, ENNReal.ofReal (2 / r) * ENNReal.ofReal (src σ Y) :=
                setLIntegral_le_lintegral U _
            _ = ENNReal.ofReal (2 / r) * ∫⁻ Y, ENNReal.ofReal (src σ Y) :=
                lintegral_const_mul _ (ENNReal.continuous_ofReal.comp (hslice_all σ (hsub_a hσ))).measurable
        · calc (∫⁻ Y in Uᶜ, ENNReal.ofReal (heatKernel (τinf - σ) (X - Y) * src σ Y))
              ≤ ∫⁻ Y in Uᶜ, ENNReal.ofReal (heatKernel (τinf - σ) (X - Y)) * ENNReal.ofReal (g_ext σ) := by
                refine setLIntegral_mono' hU_meas.compl fun Y hY => ?_
                rw [← ENNReal.ofReal_mul (heatKernel_nonneg _ _)]
                apply ENNReal.ofReal_le_ofReal
                have hYabs : r / 2 ≤ |Y| := by by_contra hlt; push Not at hlt; exact hY (abs_lt.mp hlt)
                exact mul_le_mul_of_nonneg_left (hg_dom σ (hsub_a hσ) Y hYabs) (heatKernel_nonneg _ _)
            _ ≤ ∫⁻ Y, ENNReal.ofReal (heatKernel (τinf - σ) (X - Y)) * ENNReal.ofReal (g_ext σ) :=
                setLIntegral_le_lintegral Uᶜ _
            _ = (∫⁻ Y, ENNReal.ofReal (heatKernel (τinf - σ) (X - Y))) * ENNReal.ofReal (g_ext σ) :=
                lintegral_mul_const _ (by
                  have hk : Continuous (fun Y => heatKernel (τinf - σ) (X - Y)) := by unfold heatKernel; fun_prop
                  exact (ENNReal.continuous_ofReal.comp hk).measurable)
            _ = ENNReal.ofReal (g_ext σ) := by
                have hi : Integrable (fun Y => heatKernel (τinf - σ) (X - Y)) :=
                  (integrable_heatKernel (sub_pos.mpr hσ.2)).comp_sub_left X
                rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => heatKernel_nonneg _ _),
                  integral_sub_left_eq_self (heatKernel (τinf - σ)) volume X, integral_heatKernel (sub_pos.mpr hσ.2),
                  ENNReal.ofReal_one, one_mul]
      have hlt_top : (∫⁻ σ in Ioo a τinf, ∫⁻ Y, ENNReal.ofReal (heatKernel (τinf - σ) (X - Y) * src σ Y)) < ⊤ := by
        calc (∫⁻ σ in Ioo a τinf, ∫⁻ Y, ENNReal.ofReal (heatKernel (τinf - σ) (X - Y) * src σ Y))
            ≤ ∫⁻ σ in Ioo a τinf, (ENNReal.ofReal (2 / r) * (∫⁻ Y, ENNReal.ofReal (src σ Y)) + ENNReal.ofReal (g_ext σ)) :=
              setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hbd_σ)
          _ = (∫⁻ σ in Ioo a τinf, ENNReal.ofReal (2 / r) * (∫⁻ Y, ENNReal.ofReal (src σ Y))) +
                ∫⁻ σ in Ioo a τinf, ENNReal.ofReal (g_ext σ) := by
              refine lintegral_add_left' ?_ _
              have hm_src : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (src p.1 p.2))
                  ((volume.restrict (Ioo a τinf)).prod volume) := by
                rw [← hprod_meas]
                exact (ENNReal.continuous_ofReal.comp_continuousOn
                  (hsrc_cont.mono (prod_mono hsub_a Subset.rfl))).aemeasurable
                  (measurableSet_Ioo.prod MeasurableSet.univ)
              exact hm_src.lintegral_prod_right'.const_mul _
          _ < ⊤ := by
              refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
              · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
                exact (lintegral_mono_set hsub_a).trans_lt
                  ((source_budget_lintegral hν0 hF₀ hτinf_pos hτlim hCtx).trans_lt ENNReal.ofReal_lt_top)
              · have hg_a := hg_int.mono_set hsub_a
                rw [← ofReal_integral_eq_lintegral_ofReal hg_a
                  (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ; exact hg_nn σ (hsub_a hσ))]
                exact ENNReal.ofReal_lt_top
      exact hlt_top
    refine ⟨hint_lim, ?_⟩
    -- Prove convergence of `H_a(t)` and `J_a(t) = J_a^{near}(t) + J_a^{far}(t)` as `t ↑ τinf`!
    -- Part A: `H_a(t) = ∫ Y, heatKernel (t - a) (X - Y) * T a Y → ∫ Y, heatKernel (τinf - a) (X - Y) * T a Y`
    have hH_lim : Tendsto (fun t => ∫ Y, heatKernel (t - a) (X - Y) * T a Y)
        (𝓝[<] τinf) (𝓝 (∫ Y, heatKernel (τinf - a) (X - Y) * T a Y)) := by
      obtain ⟨Sa, hSa⟩ := eventually_atTop.mp (hτlim.eventually (lt_mem_nhds ha.2))
      have hctxa := hCtx (max Sa 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
      have ha_lt : a < y.τ (max Sa 1 + 1) := hSa _ (le_trans (le_max_left _ _) (by linarith))
      obtain ⟨Ma, hMa⟩ := hctxa.sol.bounded a ⟨ha.1, ha_lt⟩
      have hMa0 : 0 ≤ Ma := le_trans (abs_nonneg _) (hMa a ⟨ha.1, le_rfl⟩ 0).2
      have hTa_cont : Continuous (T a) :=
        hctxa.sol.cont_T.comp_continuous (continuous_const.prodMk continuous_id) fun Y => ⟨⟨ha.1, ha_lt⟩, mem_univ Y⟩
      set δa : ℝ := (τinf - a) / 2
      have hδa_pos : 0 < δa := by have := sub_pos.mpr ha.2; positivity
      let domH : ℝ → ℝ := fun Y => (√(4 * π * δa))⁻¹ * Real.exp (-(X - Y) ^ 2 / (4 * (τinf - a))) * Ma
      have hdomH_int : Integrable domH := by
        have h1 : Integrable (fun Y => Real.exp (-(X - Y) ^ 2 / (4 * (τinf - a)))) := by
          have hg := (integrable_heatKernel (sub_pos.mpr ha.2)).comp_sub_left X
          have hrew : (fun Y => Real.exp (-(X - Y) ^ 2 / (4 * (τinf - a)))) =
              fun Y => √(4 * π * (τinf - a)) * heatKernel (τinf - a) (X - Y) := by
            funext Y; unfold heatKernel
            have hne : √(4 * π * (τinf - a)) ≠ 0 :=
              (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr ha.2))).ne'
            rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
          rw [hrew]; exact hg.const_mul _
        exact (h1.const_mul _).mul_const Ma
      refine tendsto_integral_filter_of_dominated_convergence domH ?_ ?_ hdomH_int ?_
      · filter_upwards [Ioo_mem_nhdsLT (show a + δa < τinf by dsimp only [δa]; linarith only [ha.2])] with t ht
        have hk : Continuous (fun Y => heatKernel (t - a) (X - Y)) := by unfold heatKernel; fun_prop
        exact (hk.mul hTa_cont).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsLT (show a + δa < τinf by dsimp only [δa]; linarith only [ha.2])] with t ht
        refine Eventually.of_forall fun Y => ?_
        have hta_ge : δa ≤ t - a := by linarith only [ht.1]
        have hta_le : t - a ≤ τinf - a := by linarith only [ht.2]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
        have hk_bd : heatKernel (t - a) (X - Y) ≤
            (√(4 * π * δa))⁻¹ * Real.exp (-(X - Y) ^ 2 / (4 * (τinf - a))) := by
          unfold heatKernel
          have hfac : (√(4 * π * (t - a)))⁻¹ ≤ (√(4 * π * δa))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
              (Real.sqrt_le_sqrt (by nlinarith only [hta_ge, Real.pi_pos]))
          have hexp : Real.exp (-(X - Y) ^ 2 / (4 * (t - a))) ≤
              Real.exp (-(X - Y) ^ 2 / (4 * (τinf - a))) := by
            apply Real.exp_le_exp.mpr
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by norm_num) (lt_of_lt_of_le hδa_pos hta_ge))
              (by linarith only [hta_le])
          exact mul_le_mul hfac hexp (Real.exp_pos _).le (by positivity)
        exact mul_le_mul hk_bd (hMa a ⟨ha.1, le_rfl⟩ Y).2 (abs_nonneg _) (by positivity)
      · refine Eventually.of_forall fun Y => ?_
        have hcont_t : ContinuousAt (fun t => heatKernel (t - a) (X - Y) * T a Y) τinf :=
          (heatKernel_time_continuousAt ha.2).mul continuousAt_const
        exact hcont_t.tendsto.mono_left nhdsWithin_le_nhds
    -- Part B: Source integral splits into near (`Y ∈ U`) and far (`Y ∈ Uᶜ`)
    have hJ_near_lim : Tendsto
        (fun t => ∫ p in Ioo a τinf ×ˢ U, if p.1 < t then heatKernel (t - p.1) (X - p.2) * src p.1 p.2 else 0)
        (𝓝[<] τinf) (𝓝 (∫ p in Ioo a τinf ×ˢ U, heatKernel (τinf - p.1) (X - p.2) * src p.1 p.2)) := by
      have hdom_near : IntegrableOn (fun p : ℝ × ℝ => (2 / r) * src p.1 p.2) (Ioo a τinf ×ˢ U) :=
        ((hsrc_int.mono_set (prod_mono hsub_a (subset_univ U))).const_mul (2 / r))
      refine tendsto_integral_filter_of_dominated_convergence (fun p => (2 / r) * src p.1 p.2) ?_ ?_ hdom_near ?_
      · filter_upwards [Ioo_mem_nhdsLT ha.2] with t ht
        have hmeas_lt : MeasurableSet ({p : ℝ × ℝ | p.1 < t}) :=
          measurableSet_lt measurable_fst measurable_const
        have hcont_lt : ContinuousOn (fun p : ℝ × ℝ => heatKernel (t - p.1) (X - p.2) * src p.1 p.2)
            ((Ioo a τinf ×ˢ U) ∩ {p : ℝ × ℝ | p.1 < t}) :=
          ContinuousOn.mul (fun _ hp => (heatKernel_sub_continuousAt hp.2).continuousWithinAt)
            (hsrc_cont.mono fun p hp => ⟨hsub_a hp.1.1, mem_univ _⟩)
        have hInd : (fun p : ℝ × ℝ => if p.1 < t then heatKernel (t - p.1) (X - p.2) * src p.1 p.2 else 0) =
            ({p : ℝ × ℝ | p.1 < t}).indicator (fun p => heatKernel (t - p.1) (X - p.2) * src p.1 p.2) := by
          funext p; by_cases h : p.1 < t <;> simp [h]
        rw [hInd]
        have hm := hcont_lt.aestronglyMeasurable (μ := volume.prod volume)
          ((measurableSet_Ioo.prod hU_meas).inter hmeas_lt)
        have hm' : AEStronglyMeasurable (fun p : ℝ × ℝ => heatKernel (t - p.1) (X - p.2) * src p.1 p.2)
            ((volume.restrict (Ioo a τinf ×ˢ U)).restrict {p : ℝ × ℝ | p.1 < t}) := by
          rw [Measure.restrict_restrict hmeas_lt, inter_comm]
          exact hm
        exact (aestronglyMeasurable_indicator_iff hmeas_lt).mpr hm'
      · filter_upwards [Ioo_mem_nhdsLT ha.2] with t _
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hU_meas)] with p hp
        split_ifs with hlt
        · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (hsrc_nn p.1 (hsub_a hp.1) p.2))]
          have hYabs : |p.2| < r / 2 := abs_lt.mpr hp.2
          have hXY : r / 2 ≤ |X - p.2| := by linarith only [abs_sub_abs_le_abs_sub X p.2, hYabs]
          have hk_le : heatKernel (t - p.1) (X - p.2) ≤ 2 / r :=
            (heatKernel_le_inv_abs (sub_pos.mpr hlt) (abs_pos.mp (by linarith only [hr, hXY]))).trans
              (by rw [div_le_div_iff₀ (by linarith only [hr, hXY]) hr]; linarith only [hXY])
          exact mul_le_mul_of_nonneg_right hk_le (hsrc_nn p.1 (hsub_a hp.1) p.2)
        · rw [norm_zero]; exact mul_nonneg (by positivity) (hsrc_nn p.1 (hsub_a hp.1) p.2)
      · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hU_meas)] with p hp
        have hcont_t : ContinuousAt (fun t => heatKernel (t - p.1) (X - p.2) * src p.1 p.2) τinf :=
          (heatKernel_time_continuousAt hp.1.2).mul continuousAt_const
        refine (hcont_t.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hp.1.2] with t ht
        split_ifs with h
        · rfl
        · exact absurd ht.1 h
    have hJ_far_lim : Tendsto
        (fun t => ∫ σ in Ioo a τinf, if σ < t then ∫ Y in Uᶜ, heatKernel (t - σ) (X - Y) * src σ Y else 0)
        (𝓝[<] τinf) (𝓝 (∫ σ in Ioo a τinf, ∫ Y in Uᶜ, heatKernel (τinf - σ) (X - Y) * src σ Y)) := by
      have hg_a : IntegrableOn g_ext (Ioo a τinf) := hg_int.mono_set hsub_a
      refine tendsto_integral_filter_of_dominated_convergence g_ext ?_ ?_ hg_a ?_
      · filter_upwards [Ioo_mem_nhdsLT ha.2] with t ht
        have hmeas_lt : MeasurableSet (Iio t) := measurableSet_Iio
        have hInd : (fun σ => if σ < t then ∫ Y in Uᶜ, heatKernel (t - σ) (X - Y) * src σ Y else 0) =
            (Iio t).indicator (fun σ => ∫ Y in Uᶜ, heatKernel (t - σ) (X - Y) * src σ Y) := by
          funext σ; by_cases h : σ < t <;> simp [h]
        rw [hInd]
        have hcont_far : ContinuousOn (fun p : ℝ × ℝ => heatKernel (t - p.1) (X - p.2) * src p.1 p.2)
            ((Ioo a τinf ∩ Iio t) ×ˢ Uᶜ) :=
          ContinuousOn.mul (fun _ hp => (heatKernel_sub_continuousAt hp.1.2).continuousWithinAt)
            (hsrc_cont.mono fun p hp => ⟨hsub_a hp.1.1, mem_univ _⟩)
        have hm := hcont_far.aestronglyMeasurable (μ := volume.prod volume)
          ((measurableSet_Ioo.inter hmeas_lt).prod hU_meas.compl)
        rw [← Measure.prod_restrict] at hm
        have hm' : AEStronglyMeasurable (fun x => ∫ y in Uᶜ, heatKernel (t - x) (X - y) * src x y)
            ((volume.restrict (Ioo a τinf)).restrict (Iio t)) := by
          rw [Measure.restrict_restrict hmeas_lt, inter_comm]
          exact hm.integral_prod_right'
        exact (aestronglyMeasurable_indicator_iff hmeas_lt).mpr hm'
      · filter_upwards [Ioo_mem_nhdsLT ha.2] with t _
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
        split_ifs with hlt
        · have hnn_i : 0 ≤ ∫ Y in Uᶜ, heatKernel (t - σ) (X - Y) * src σ Y :=
            setIntegral_nonneg hU_meas.compl fun Y _ =>
              mul_nonneg (heatKernel_nonneg _ _) (hsrc_nn σ (hsub_a hσ) Y)
          rw [Real.norm_eq_abs, abs_of_nonneg hnn_i]
          have hk_int : Integrable (fun Y => heatKernel (t - σ) (X - Y) * g_ext σ) :=
            ((integrable_heatKernel (sub_pos.mpr hlt)).comp_sub_left X).mul_const (g_ext σ)
          have hcont_Y : Continuous (fun Y => heatKernel (t - σ) (X - Y) * src σ Y) := by
            have hk : Continuous (fun Y => heatKernel (t - σ) (X - Y)) := by unfold heatKernel; fun_prop
            exact hk.mul (hslice_all σ (hsub_a hσ))
          have hint_Y : IntegrableOn (fun Y => heatKernel (t - σ) (X - Y) * src σ Y) Uᶜ :=
            hk_int.integrableOn.mono' (hcont_Y.aestronglyMeasurable) (by
              filter_upwards [ae_restrict_mem hU_meas.compl] with Y hY
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (hsrc_nn σ (hsub_a hσ) Y))]
              have hYabs : r / 2 ≤ |Y| := by by_contra h; push Not at h; exact hY (abs_lt.mp h)
              exact mul_le_mul_of_nonneg_left (hg_dom σ (hsub_a hσ) Y hYabs) (heatKernel_nonneg _ _))
          calc (∫ Y in Uᶜ, heatKernel (t - σ) (X - Y) * src σ Y)
              ≤ ∫ Y in Uᶜ, heatKernel (t - σ) (X - Y) * g_ext σ :=
                setIntegral_mono_on hint_Y hk_int.integrableOn hU_meas.compl fun Y hY => by
                  have hYabs : r / 2 ≤ |Y| := by by_contra h; push Not at h; exact hY (abs_lt.mp h)
                  exact mul_le_mul_of_nonneg_left (hg_dom σ (hsub_a hσ) Y hYabs) (heatKernel_nonneg _ _)
            _ ≤ ∫ Y, heatKernel (t - σ) (X - Y) * g_ext σ :=
                setIntegral_le_integral hk_int (Eventually.of_forall fun Y =>
                  mul_nonneg (heatKernel_nonneg _ _) (hg_nn σ (hsub_a hσ)))
            _ = g_ext σ := by
                rw [integral_mul_const, integral_sub_left_eq_self (heatKernel (t - σ)) volume X,
                  integral_heatKernel (sub_pos.mpr hlt), one_mul]
        · rw [norm_zero]; exact hg_nn σ (hsub_a hσ)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
        -- Inner dominated convergence on `Uᶜ` for fixed `σ ∈ Ioo a τinf`!
        set δσ : ℝ := (τinf - σ) / 2
        have hδσ_pos : 0 < δσ := by have := sub_pos.mpr hσ.2; positivity
        let domF : ℝ → ℝ := fun Y =>
          (√(4 * π * δσ))⁻¹ * Real.exp (-(X - Y) ^ 2 / (4 * (τinf - σ))) * g_ext σ
        have hdomF_int : IntegrableOn domF Uᶜ := by
          have h1 : Integrable (fun Y => Real.exp (-(X - Y) ^ 2 / (4 * (τinf - σ)))) := by
            have hg := (integrable_heatKernel (sub_pos.mpr hσ.2)).comp_sub_left X
            have hrew : (fun Y => Real.exp (-(X - Y) ^ 2 / (4 * (τinf - σ)))) =
                fun Y => √(4 * π * (τinf - σ)) * heatKernel (τinf - σ) (X - Y) := by
              funext Y; unfold heatKernel
              have hne : √(4 * π * (τinf - σ)) ≠ 0 :=
                (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hσ.2))).ne'
              rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
            rw [hrew]; exact hg.const_mul _
          exact ((h1.const_mul _).mul_const (g_ext σ)).integrableOn
        have hinner : Tendsto (fun t => ∫ Y in Uᶜ, heatKernel (t - σ) (X - Y) * src σ Y)
            (𝓝[<] τinf) (𝓝 (∫ Y in Uᶜ, heatKernel (τinf - σ) (X - Y) * src σ Y)) := by
          refine tendsto_integral_filter_of_dominated_convergence domF ?_ ?_ hdomF_int ?_
          · filter_upwards [Ioo_mem_nhdsLT (show σ + δσ < τinf by dsimp only [δσ]; linarith only [hσ.2])] with t _
            have hk : Continuous (fun Y => heatKernel (t - σ) (X - Y)) := by unfold heatKernel; fun_prop
            exact (hk.mul (hslice_all σ (hsub_a hσ))).aestronglyMeasurable
          · filter_upwards [Ioo_mem_nhdsLT (show σ + δσ < τinf by dsimp only [δσ]; linarith only [hσ.2])] with t ht
            filter_upwards [ae_restrict_mem hU_meas.compl] with Y hY
            have htσ_ge : δσ ≤ t - σ := by linarith only [ht.1]
            have htσ_le : t - σ ≤ τinf - σ := by linarith only [ht.2]
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (hsrc_nn σ (hsub_a hσ) Y))]
            have hk_bd : heatKernel (t - σ) (X - Y) ≤
                (√(4 * π * δσ))⁻¹ * Real.exp (-(X - Y) ^ 2 / (4 * (τinf - σ))) := by
              unfold heatKernel
              have hfac : (√(4 * π * (t - σ)))⁻¹ ≤ (√(4 * π * δσ))⁻¹ :=
                inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
                  (Real.sqrt_le_sqrt (by nlinarith only [htσ_ge, Real.pi_pos]))
              have hexp : Real.exp (-(X - Y) ^ 2 / (4 * (t - σ))) ≤
                  Real.exp (-(X - Y) ^ 2 / (4 * (τinf - σ))) := by
                apply Real.exp_le_exp.mpr
                rw [neg_div, neg_div, neg_le_neg_iff]
                exact div_le_div_of_nonneg_left (sq_nonneg _)
                  (mul_pos (by norm_num) (lt_of_lt_of_le hδσ_pos htσ_ge)) (by linarith only [htσ_le])
              exact mul_le_mul hfac hexp (Real.exp_pos _).le (by positivity)
            have hYabs : r / 2 ≤ |Y| := by by_contra h; push Not at h; exact hY (abs_lt.mp h)
            exact mul_le_mul hk_bd (hg_dom σ (hsub_a hσ) Y hYabs) (hsrc_nn σ (hsub_a hσ) Y) (by positivity)
          · refine Eventually.of_forall fun Y => ?_
            have hcont_t : ContinuousAt (fun t => heatKernel (t - σ) (X - Y) * src σ Y) τinf :=
              (heatKernel_time_continuousAt hσ.2).mul continuousAt_const
            exact hcont_t.tendsto.mono_left nhdsWithin_le_nhds
        refine hinner.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hσ.2] with t ht
        split_ifs with h
        · rfl
        · exact absurd ht.1 h
    -- Combine `H_a(t) + J_a^{near}(t) + J_a^{far}(t) = T t X` for `t ∈ Ioo a τinf`, and sum the limits!
    have hsum_lim :
        (∫ p in Ioo a τinf ×ˢ U, heatKernel (τinf - p.1) (X - p.2) * src p.1 p.2) +
        (∫ σ in Ioo a τinf, ∫ Y in Uᶜ, heatKernel (τinf - σ) (X - Y) * src σ Y) =
        ∫ p in Ioo a τinf ×ˢ univ, heatKernel (τinf - p.1) (X - p.2) * src p.1 p.2 := by
      have hint_prod : Integrable (fun p : ℝ × ℝ => heatKernel (τinf - p.1) (X - p.2) * src p.1 p.2)
          ((volume.restrict (Ioo a τinf)).prod volume) := by rwa [IntegrableOn, hprod_meas] at hint_lim
      have hfar_eq : (∫ σ in Ioo a τinf, ∫ Y in Uᶜ, heatKernel (τinf - σ) (X - Y) * src σ Y) =
          ∫ p in Ioo a τinf ×ˢ Uᶜ, heatKernel (τinf - p.1) (X - p.2) * src p.1 p.2 := by
        have hm_far : (volume.restrict (Ioo a τinf ×ˢ Uᶜ) : Measure (ℝ × ℝ)) =
            (volume.restrict (Ioo a τinf)).prod (volume.restrict Uᶜ) := by
          rw [Measure.prod_restrict]; rfl
        have hint_far : Integrable (fun p : ℝ × ℝ => heatKernel (τinf - p.1) (X - p.2) * src p.1 p.2)
            ((volume.restrict (Ioo a τinf)).prod (volume.restrict Uᶜ)) := by
          rw [← hm_far]; exact hint_lim.mono_set (prod_mono Subset.rfl (subset_univ Uᶜ))
        rw [hm_far, integral_prod _ hint_far]
      rw [hfar_eq, ← setIntegral_union
        (disjoint_left.mpr fun p (h1 : p ∈ Ioo a τinf ×ˢ U) (h2 : p ∈ Ioo a τinf ×ˢ Uᶜ) => h2.2 h1.2)
        (measurableSet_Ioo.prod hU_meas.compl)
        (hint_lim.mono_set (prod_mono Subset.rfl (subset_univ U)))
        (hint_lim.mono_set (prod_mono Subset.rfl (subset_univ Uᶜ)))]
      have hset : Ioo a τinf ×ˢ U ∪ Ioo a τinf ×ˢ Uᶜ = Ioo a τinf ×ˢ univ := by
        ext p; simp only [mem_union, mem_prod, mem_univ, and_true, mem_compl_iff]; tauto
      rw [hset]
    have hcomb := hH_lim.add (hJ_near_lim.add hJ_far_lim)
    rw [hsum_lim] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ha.2] with t ht
    obtain ⟨St, hSt'⟩ := eventually_atTop.mp (hτlim.eventually (lt_mem_nhds ht.2))
    have hctxt := hCtx (max St 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
    have ht_lt : t < y.τ (max St 1 + 1) := hSt' _ (le_trans (le_max_left _ _) (by linarith))
    have hduh := hctxt.sol.temperature_duhamel_from hg_cont ha.1 ht.1 ht_lt X
    rw [hduh, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
    congr 1
    -- Show `(∫ p in Ioo a τinf ×ˢ U, if p.1 < t ...) + (∫ σ in Ioo a τinf, if σ < t ...) = ∫ σ in Ioo a t, ∫ Y, ...`
    obtain ⟨Mt, hMt⟩ := hctxt.sol.bounded t ⟨ha.1.trans ht.1.le, ht_lt⟩
    obtain ⟨Gt, _, hGt⟩ := exists_bound_on_Icc hg_cont Mt
    have hMt0 : 0 ≤ Mt := le_trans (abs_nonneg _) (hMt 0 ⟨le_rfl, ha.1.trans ht.1.le⟩ 0).1
    have hnear_eq : (∫ p in Ioo a τinf ×ˢ U, if p.1 < t then heatKernel (t - p.1) (X - p.2) * src p.1 p.2 else 0) =
        ∫ σ in Ioo a t, ∫ Y in U, heatKernel (t - σ) (X - Y) * src σ Y := by
      have h1 : (∫ p in Ioo a τinf ×ˢ U, if p.1 < t then heatKernel (t - p.1) (X - p.2) * src p.1 p.2 else 0) =
          ∫ p in Ioo a τinf ×ˢ U, (Ioo a t ×ˢ U).indicator (fun p => heatKernel (t - p.1) (X - p.2) * src p.1 p.2) p := by
        refine setIntegral_congr_fun (measurableSet_Ioo.prod hU_meas) fun p hp => ?_
        by_cases hlt : p.1 < t
        · simp [hlt, show p ∈ Ioo a t ×ˢ U from ⟨⟨hp.1.1, hlt⟩, hp.2⟩]
        · simp [hlt, show p ∉ Ioo a t ×ˢ U from fun h => hlt h.1.2]
      have hsub_t : Ioo a t ×ˢ U ⊆ Ioo a τinf ×ˢ U :=
        prod_mono (Ioo_subset_Ioo_right ht.2.le) Subset.rfl
      rw [h1, setIntegral_indicator (measurableSet_Ioo.prod hU_meas),
        inter_eq_self_of_subset_right hsub_t]
      have hcont_at : ContinuousOn (fun p : ℝ × ℝ => heatKernel (t - p.1) (X - p.2) * src p.1 p.2) (Ioo a t ×ˢ U) :=
        ContinuousOn.mul (fun _ hp => (heatKernel_sub_continuousAt hp.1.2).continuousWithinAt)
          (hsrc_cont.mono fun p hp => ⟨⟨ha.1.trans_lt hp.1.1, hp.1.2.trans ht.2⟩, mem_univ _⟩)
      have hint_at : IntegrableOn (fun p : ℝ × ℝ => heatKernel (t - p.1) (X - p.2) * src p.1 p.2) (Ioo a t ×ˢ U) := by
        have hdom : IntegrableOn (fun p : ℝ × ℝ => (2 / r) * src p.1 p.2) (Ioo a t ×ˢ U) :=
          (hsrc_int.mono_set (prod_mono (fun (σ : ℝ) (hσ : σ ∈ Ioo a t) =>
            ⟨ha.1.trans_lt hσ.1, hσ.2.trans ht.2⟩) (subset_univ U))).const_mul (2 / r)
        refine hdom.mono' (hcont_at.aestronglyMeasurable (measurableSet_Ioo.prod hU_meas)) ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hU_meas)] with p hp
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg _ _)
          (hsrc_nn p.1 ⟨ha.1.trans_lt hp.1.1, hp.1.2.trans ht.2⟩ p.2))]
        have hYabs : |p.2| < r / 2 := abs_lt.mpr hp.2
        have hXY : r / 2 ≤ |X - p.2| := by linarith only [abs_sub_abs_le_abs_sub X p.2, hYabs]
        have hk_le : heatKernel (t - p.1) (X - p.2) ≤ 2 / r :=
          (heatKernel_le_inv_abs (sub_pos.mpr hp.1.2) (abs_pos.mp (by linarith only [hr, hXY]))).trans
            (by rw [div_le_div_iff₀ (by linarith only [hr, hXY]) hr]; linarith only [hXY])
        exact mul_le_mul_of_nonneg_right hk_le (hsrc_nn p.1 ⟨ha.1.trans_lt hp.1.1, hp.1.2.trans ht.2⟩ p.2)
      have hm_eq : (volume.restrict (Ioo a t ×ˢ U) : Measure (ℝ × ℝ)) =
          (volume.restrict (Ioo a t)).prod (volume.restrict U) := by
        rw [Measure.prod_restrict]; rfl
      rw [IntegrableOn, hm_eq] at hint_at
      rw [hm_eq, integral_prod _ hint_at]
    have hfar_eq : (∫ σ in Ioo a τinf, if σ < t then ∫ Y in Uᶜ, heatKernel (t - σ) (X - Y) * src σ Y else 0) =
        ∫ σ in Ioo a t, ∫ Y in Uᶜ, heatKernel (t - σ) (X - Y) * src σ Y := by
      have h1 : (∫ σ in Ioo a τinf, if σ < t then ∫ Y in Uᶜ, heatKernel (t - σ) (X - Y) * src σ Y else 0) =
          ∫ σ in Ioo a τinf, (Ioo a t).indicator (fun σ => ∫ Y in Uᶜ, heatKernel (t - σ) (X - Y) * src σ Y) σ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun σ hσ => ?_
        by_cases hlt : σ < t
        · simp [hlt, show σ ∈ Ioo a t from ⟨hσ.1, hlt⟩]
        · simp [hlt, show σ ∉ Ioo a t from fun h => hlt h.2]
      rw [h1, setIntegral_indicator measurableSet_Ioo,
        inter_eq_self_of_subset_right (Ioo_subset_Ioo_right ht.2.le)]
    rw [hnear_eq, hfar_eq]
    have hcomb_t : ∀ σ ∈ Ioo a t,
        (∫ Y in U, heatKernel (t - σ) (X - Y) * src σ Y) +
        (∫ Y in Uᶜ, heatKernel (t - σ) (X - Y) * src σ Y) =
        ∫ Y, heatKernel (t - σ) (X - Y) * src σ Y := fun σ hσ => by
      have hint_Y := integrable_heatConv (sub_pos.mpr hσ.2) (hslice_all σ ⟨ha.1.trans_lt hσ.1, hσ.2.trans ht.2⟩).aestronglyMeasurable
        (fun Y => by
          have hb := hMt σ ⟨ha.1.trans hσ.1.le, hσ.2.le⟩ Y
          rw [abs_mul]; exact mul_le_mul hb.1 (hGt _ hb.2) (abs_nonneg _) hMt0) X
      exact integral_add_compl hU_meas hint_Y
    -- Need `IntegrableOn` of near and far parts on `Ioo a t` to merge via `integral_add`
    have hint_near_t : IntegrableOn (fun σ => ∫ Y in U, heatKernel (t - σ) (X - Y) * src σ Y) (Ioo a t) := by
      have hcont_at : ContinuousOn (fun p : ℝ × ℝ => heatKernel (t - p.1) (X - p.2) * src p.1 p.2) (Ioo a t ×ˢ U) :=
        ContinuousOn.mul (fun _ hp => (heatKernel_sub_continuousAt hp.1.2).continuousWithinAt)
          (hsrc_cont.mono fun p hp => ⟨⟨ha.1.trans_lt hp.1.1, hp.1.2.trans ht.2⟩, mem_univ _⟩)
      have hm := hcont_at.aestronglyMeasurable (μ := volume.prod volume) (measurableSet_Ioo.prod hU_meas)
      rw [← Measure.prod_restrict] at hm
      refine (integrableOn_const (C := Mt * Gt) (hs := measure_Ioo_lt_top.ne)).mono' hm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
      have hint_Y := integrable_heatConv (sub_pos.mpr hσ.2) (hslice_all σ ⟨ha.1.trans_lt hσ.1, hσ.2.trans ht.2⟩).aestronglyMeasurable
        (fun Y => by
          have hb := hMt σ ⟨ha.1.trans hσ.1.le, hσ.2.le⟩ Y
          rw [abs_mul]; exact mul_le_mul hb.1 (hGt _ hb.2) (abs_nonneg _) hMt0) X
      have hnn : 0 ≤ ∫ Y in U, heatKernel (t - σ) (X - Y) * src σ Y :=
        setIntegral_nonneg hU_meas fun Y _ =>
          mul_nonneg (heatKernel_nonneg _ _) (hsrc_nn σ ⟨ha.1.trans_lt hσ.1, hσ.2.trans ht.2⟩ Y)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc (∫ Y in U, heatKernel (t - σ) (X - Y) * src σ Y)
          ≤ ∫ Y, heatKernel (t - σ) (X - Y) * src σ Y :=
            setIntegral_le_integral hint_Y (Eventually.of_forall fun Y =>
              mul_nonneg (heatKernel_nonneg _ _) (hsrc_nn σ ⟨ha.1.trans_lt hσ.1, hσ.2.trans ht.2⟩ Y))
        _ ≤ Mt * Gt := (le_abs_self _).trans (abs_heatConv_le (sub_pos.mpr hσ.2)
            (hslice_all σ ⟨ha.1.trans_lt hσ.1, hσ.2.trans ht.2⟩).aestronglyMeasurable
            (fun Y => by
              have hb := hMt σ ⟨ha.1.trans hσ.1.le, hσ.2.le⟩ Y
              rw [abs_mul]; exact mul_le_mul hb.1 (hGt _ hb.2) (abs_nonneg _) hMt0) X)
    have hint_far_t : IntegrableOn (fun σ => ∫ Y in Uᶜ, heatKernel (t - σ) (X - Y) * src σ Y) (Ioo a t) := by
      have hcont_at : ContinuousOn (fun p : ℝ × ℝ => heatKernel (t - p.1) (X - p.2) * src p.1 p.2) (Ioo a t ×ˢ Uᶜ) :=
        ContinuousOn.mul (fun _ hp => (heatKernel_sub_continuousAt hp.1.2).continuousWithinAt)
          (hsrc_cont.mono fun p hp => ⟨⟨ha.1.trans_lt hp.1.1, hp.1.2.trans ht.2⟩, mem_univ _⟩)
      have hm := hcont_at.aestronglyMeasurable (μ := volume.prod volume) (measurableSet_Ioo.prod hU_meas.compl)
      rw [← Measure.prod_restrict] at hm
      refine (integrableOn_const (C := Mt * Gt) (hs := measure_Ioo_lt_top.ne)).mono' hm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
      have hint_Y := integrable_heatConv (sub_pos.mpr hσ.2) (hslice_all σ ⟨ha.1.trans_lt hσ.1, hσ.2.trans ht.2⟩).aestronglyMeasurable
        (fun Y => by
          have hb := hMt σ ⟨ha.1.trans hσ.1.le, hσ.2.le⟩ Y
          rw [abs_mul]; exact mul_le_mul hb.1 (hGt _ hb.2) (abs_nonneg _) hMt0) X
      have hnn : 0 ≤ ∫ Y in Uᶜ, heatKernel (t - σ) (X - Y) * src σ Y :=
        setIntegral_nonneg hU_meas.compl fun Y _ =>
          mul_nonneg (heatKernel_nonneg _ _) (hsrc_nn σ ⟨ha.1.trans_lt hσ.1, hσ.2.trans ht.2⟩ Y)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc (∫ Y in Uᶜ, heatKernel (t - σ) (X - Y) * src σ Y)
          ≤ ∫ Y, heatKernel (t - σ) (X - Y) * src σ Y :=
            setIntegral_le_integral hint_Y (Eventually.of_forall fun Y =>
              mul_nonneg (heatKernel_nonneg _ _) (hsrc_nn σ ⟨ha.1.trans_lt hσ.1, hσ.2.trans ht.2⟩ Y))
        _ ≤ Mt * Gt := (le_abs_self _).trans (abs_heatConv_le (sub_pos.mpr hσ.2)
            (hslice_all σ ⟨ha.1.trans_lt hσ.1, hσ.2.trans ht.2⟩).aestronglyMeasurable
            (fun Y => by
              have hb := hMt σ ⟨ha.1.trans hσ.1.le, hσ.2.le⟩ Y
              rw [abs_mul]; exact mul_le_mul hb.1 (hGt _ hb.2) (abs_nonneg _) hMt0) X)
    rw [← integral_add hint_near_t hint_far_t]
    exact setIntegral_congr_fun measurableSet_Ioo hcomb_t
  -- Deduce BOTH conclusions from `hcore`!
  have hlim0 : ∀ X : ℝ, X ≠ 0 →
      Tendsto (fun τ => T τ X) (𝓝[<] τinf) (𝓝 (terminalTemp T₀ F T ρ τinf X)) := fun X hX => by
    have h0 := (hcore X hX 0 ⟨le_rfl, hτinf_pos⟩).2
    have hctx1 := hCtx 1 one_pos
    have hT0_eq : T 0 = T₀ := funext hctx1.sol.initial_T
    rw [sub_zero, hT0_eq] at h0
    exact h0
  refine ⟨hlim0, fun X hX a ha => ?_⟩
  obtain ⟨hint_a, hlim_a⟩ := hcore X hX a ha
  exact ⟨hint_a, tendsto_nhds_unique (hlim0 X hX) hlim_a⟩

end ThermoBlowup.Dyn.Final.E
