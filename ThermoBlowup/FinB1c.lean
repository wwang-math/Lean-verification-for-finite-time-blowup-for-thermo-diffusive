/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track B (Part 1c): `uc8:weak` (`uc8_weak_final`, Theorem A target) & `sourceGU_cont_env_final`

Adapts `DynVIIB2e.uc8_weak_of` and `DynVIIB2e.sourceGU_cont_env_of_admissible` to Track M's
`FinM4.centralgraphv4_rows_final` and instantiates `uc8_weak_statement' Φ.PF ρ C χ`
unconditionally for every `Φ : FinalData ν wPin` (using `FinK5.frozenallv4_five_final`,
`FinM4.centralgraphv4_rows_final_proved`, `FinS1b.uc8_pairings_PF_final`, and
`DynVI_1.cutresv6_identity_proved`).
-/
import ThermoBlowup.FinB1b
import ThermoBlowup.FinK5
import ThermoBlowup.FinS1b

open Real Set Filter Topology MeasureTheory Complex Metric
open ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIB ThermoBlowup.Dyn.Final
open ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.Final.B

section WeakModeFinal

set_option maxHeartbeats 1200000 in
/-- **#52 Proposition `uc8:weak` (`DynStmtR5.uc8_weak_statement'`) [D4 PRIORITY].**
Chains `#51 uc8_centralODE_of`, `central_forcing_terms_bound`, `weak_trap_Ioo`, and
`moving_barrier_Ioo` from `Need.frozenallv4_five`, `Need.centralgraphv4_rows`, and
`Need.uc8_pairings_PF`. The polynomial `Ns` depends ONLY on `(PF, ρ, C)` (independent of
`M₀, Ng, Nδ, Nn, Cstar, S0, Ccap, H', sp`). -/
theorem uc8_weak_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hCutId : cutresv6_identity_statement' ν ρ C.R χ)
    (hfive : Need.frozenallv4_five PF)
    (hrows : M.centralgraphv4_rows_final PF)
    (hpair : Need.uc8_pairings_PF PF C) :
    uc8_weak_statement' PF ρ C χ := by
  intro hν23 hν1 hρ hpν hχ
  have hν12 : 1 / 2 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  have hp1 : 1 < pExp ρ := pExp_gt_one hρ
  have hp2 : pExp ρ ≤ 2 := pExp_le_two hρ
  obtain ⟨hα0, Ns, _, hcf⟩ := central_forcing_terms_bound_final PF ρ C χ hν23 hν1 hρ hpν hχ hrows hpair
  set α : ℝ := min (pExp ρ - 1) (min (ν⁻¹ - pExp ρ) (1 / 2)) / 2
  obtain ⟨_, β_ode, hβ_ode_min, h_ode⟩ := uc8_centralODE_final_of PF ρ C.R χ hCutId hrows hν23 hν1 hρ hpν C.hR_pos hχ
  obtain ⟨_, _, _, β_five, _, _, _, hfive_all⟩ := hfive
  obtain ⟨βsc, hβsc1, hsc⟩ := ref_profile_scales hν12 hν1
  refine ⟨Ns, fun M₀ Ng Nδ Nn Cstar S0 Ccap H' sp hCs hS0 hCc hH' => ?_⟩
  obtain ⟨β_cf, hβ_cf_min, hβ_cf2, hcf_all⟩ := hcf M₀ Ng Nδ Nn Cstar S0 Ccap H' sp hCs hS0 hCc hH'
  obtain ⟨_, _, _, βsp, _, hsp⟩ := chart_speed_bounds_explicit hν12 hν1 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  let c_e : ℝ := (1 / 2) * (pExp ρ)⁻¹ * ((ρ : ℝ) * (C.Kminus / 2)) ^ pExp ρ
  have hc_e : 0 < c_e := by
    have hKm : 0 < C.Kminus := C.hKminus_pos
    have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
    have hp0 : 0 < pExp ρ := by linarith
    positivity
  let C_eP : ℝ := 16 * (pExp ρ)⁻¹ * ((ρ : ℝ) * C.Kplus) ^ pExp ρ
  have hC_eP : 0 < C_eP := by
    have hKp : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
    have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
    have hp0 : 0 < pExp ρ := by linarith
    positivity
  let Kμ : ℝ := 16 * Real.exp 7
  let Cerr : ℝ := 4 * 10 ^ 4 + 3 * (M₀.deg : ℝ)
  have hCerr0 : 0 ≤ Cerr := by positivity
  -- Thresholds so that:
  -- (a) `(4 + Cerr) * e * P + 2 * μ * P ≤ a^4 / 4` (giving `λ_s + ε - e(2 - p + err) ≤ -a^4 / (4 P)`)
  -- (b) `48 * sp.Ps.eval a * sp.frakC a * β^(-α) ≤ 1` (giving `4 ϑc ℭ / a^4 ≤ 1/12 * ϑ_s`)
  -- (c) `54 * (sp.Ps.deg + 1) * e * P < a^5` (giving `-r' < (a^4 / (18 P)) * r`)
  let A2 : PosPoly := (PosPoly.linear 1 1 one_pos zero_le_one).pow 2
  let A3 : PosPoly := (PosPoly.linear 1 1 one_pos zero_le_one).pow 3
  obtain ⟨β_ep1, hβ_ep1⟩ := eventually_poly_rpow_neg_le hν12 hν1 (sub_pos.mpr hp1)
    (show 0 < 1 / (8 * (4 + Cerr) * C_eP) by positivity) A2
  obtain ⟨β_μp1, hβ_μp1⟩ := eventually_poly_rpow_neg_le hν12 hν1
    (show 0 < 1 / ν - 1 by rw [one_div]; linarith [hp1, hpν])
    (show 0 < 1 / (16 * Kμ) by positivity) A3
  obtain ⟨β_ps1, hβ_ps1⟩ := eventually_poly_rpow_neg_le hν12 hν1 hα0
    (by norm_num : (0 : ℝ) < 1 / 48) (sp.Ps.mul (frakCPoly sp))
  obtain ⟨β_ep2, hβ_ep2⟩ := eventually_poly_rpow_neg_le hν12 hν1 (sub_pos.mpr hp1)
    (show 0 < 1 / (60 * ((sp.Ps.deg : ℝ) + 1) * C_eP) by positivity) A2
  obtain ⟨βq, _, hq_cont_thm⟩ := modeQ_continuousOn_final PF hν23 hν1 hρ hχ hrows
  let ϑc : ℝ → ℝ := fun β => β ^ (-α)
  let βstar : ℝ := max (max (max β_cf β_ode) (max β_five (max βq 2)))
    (max (max βsc βsp) (max (max β_ep1 β_μp1) (max β_ps1 β_ep2)))
  have hβstar_min : βmin ≤ βstar :=
    le_trans hβ_cf_min (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hβstar2 : 2 ≤ βstar :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  refine ⟨ϑc, βstar, ?_, ?_, tendsto_rpow_neg_mul_frakC hν12 hν1 hα0 sp, hβstar_min,
    fun F₀ T₀ F T τmax y s₀ s₁ hCtx hF₀ hT₀ hβ₀ hH1 hH2 hCut hH3 hTube hβall => ?_⟩
  · exact continuousOn_id.rpow_const fun β hβ =>
      Or.inl (ne_of_gt (lt_of_lt_of_le (by norm_num) (le_trans hβstar2 (mem_Ici.mp hβ))))
  · intro β hβ; exact Real.rpow_nonneg (by linarith) _
  -- Monotonicity of `y.β` on `[s₀, s₁]` gives `βstar ≤ y.β t` everywhere on `[s₀, s₁]`
  have hβ_mono : MonotoneOn y.β (Icc s₀ s₁) := beta_monoOn_of_chartGaugeH1 hCtx le_rfl hH1
  have hβ_ge : ∀ t ∈ Icc s₀ s₁, βstar ≤ y.β t := fun t ht =>
    le_trans hβ₀ (hβ_mono ⟨le_rfl, hCtx.s₀_lt_s₁.le⟩ ht ht.1)
  have hβ_cf_all : ∀ t ∈ Icc s₀ s₁, β_cf ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) (hβ_ge t ht)
  have hβ_ode_all : ∀ t ∈ Icc s₀ s₁, β_ode ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) (hβ_ge t ht)
  have hβ_five_all : ∀ t ∈ Icc s₀ s₁, β_five ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) (hβ_ge t ht)
  have hβ_q_all : ∀ t ∈ Icc s₀ s₁, βq ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) (hβ_ge t ht)
  have hβ_sc_all : ∀ t ∈ Icc s₀ s₁, βsc ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) (hβ_ge t ht)
  have hβ_sp_all : ∀ t ∈ Icc s₀ s₁, βsp ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) (hβ_ge t ht)
  have hβ_ep1_all : ∀ t ∈ Icc s₀ s₁, β_ep1 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (hβ_ge t ht)
  have hβ_μp1_all : ∀ t ∈ Icc s₀ s₁, β_μp1 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (hβ_ge t ht)
  have hβ_ps1_all : ∀ t ∈ Icc s₀ s₁, β_ps1 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (hβ_ge t ht)
  have hβ_ep2_all : ∀ t ∈ Icc s₀ s₁, β_ep2 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (hβ_ge t ht)
  -- Forcing bound at every `t ∈ Icc s₀ s₁`
  have hFs_all : ∀ t ∈ Icc s₀ s₁, ∀ hβt : βmin ≤ y.β t,
      |uc8ForcingCentral PF ρ χ F T y (Icc s₀ s₁) t hβt .weak| ≤
        (Ns.eval ((y.state t).a ν) * (y.state t).a ν ^ 2 / M₀.eval ((y.state t).a ν) +
          ϑc (y.β t) * sp.frakC ((y.state t).a ν)) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) := by
    intro t ht hβt
    exact (hcf_all F₀ T₀ F T τmax y s₀ t s₁ hCtx hF₀ hT₀ ht (hβ_cf_all t ht)
      (fun u hu => hH1 u (by have : u = t := le_antisymm hu.2 hu.1; rwa [this]))
      (fun u hu => hH2 u (by have : u = t := le_antisymm hu.2 hu.1; rwa [this]))
      (fun u hu => hCut u (by have : u = t := le_antisymm hu.2 hu.1; rwa [this]))
      (fun u hu => hTube u (by have : u = t := le_antisymm hu.2 hu.1; rwa [this])) hβt).1
  -- Continuity of `Y(t) = q_s(t) / (P(t) * Δ(t))` on `Icc s₀ s₁`
  let qw : ℝ → ℝ := fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .weak else 0
  let PΔ : ℝ → ℝ := fun t => (y.state t).P ν * deltaScale M₀ ρ ((y.state t).a ν) (y.β t)
  let Y : ℝ → ℝ := fun t => qw t / PΔ t
  have hqw_cont : ContinuousOn qw (Icc s₀ s₁) :=
    hq_cont_thm hCtx hβ_q_all .weak (by simp [centralModes])
  have ha_cont : ContinuousOn (fun t => (y.state t).a ν) (Icc s₀ s₁) := by
    have hdiff : ∀ t ∈ Icc s₀ s₁, ContinuousAt (refA ν) (y.β t) := fun t ht => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨a', ha', _, _, _⟩, _⟩ := hsc (y.β t) (hβ_sc_all t ht)
      exact ha'.continuousAt
    intro t ht
    exact (hdiff t ht).comp_continuousWithinAt (hCtx.cont_β t ht)
  have hP_cont : ContinuousOn (fun t => (y.state t).P ν) (Icc s₀ s₁) := by
    have hdiff : ∀ t ∈ Icc s₀ s₁, ContinuousAt (refP ν) (y.β t) := fun t ht => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨P', hP', _, _⟩⟩ := hsc (y.β t) (hβ_sc_all t ht)
      exact hP'.continuousAt
    intro t ht
    exact (hdiff t ht).comp_continuousWithinAt (hCtx.cont_β t ht)
  have hPΔ_pos : ∀ t ∈ Icc s₀ s₁, 0 < PΔ t := fun t ht => by
    obtain ⟨ha50, _, _, _, hP8, _, _, _, _, _, _, _, _, _, _⟩ := hsc (y.β t) (hβ_sc_all t ht)
    have hβ0 : 0 < y.β t := lt_trans zero_lt_one (hCtx.β_gt_one t ht)
    exact mul_pos (by change 0 < refP ν (y.β t); linarith)
      (mul_pos (M₀.eval_pos (by change 0 ≤ refA ν (y.β t); linarith)) (Real.rpow_pos_of_pos hβ0 _))
  have hPΔ_cont : ContinuousOn PΔ (Icc s₀ s₁) := by
    refine hP_cont.mul ?_
    have hM : ContinuousOn (fun t => M₀.eval ((y.state t).a ν)) (Icc s₀ s₁) := fun t ht =>
      (M₀.hasDerivAt_eval _).continuousAt.comp_continuousWithinAt (ha_cont t ht)
    have hrp : ContinuousOn (fun t => (y.β t) ^ (1 - pExp ρ)) (Icc s₀ s₁) :=
      hCtx.cont_β.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one (hCtx.β_gt_one t ht)).ne'
    exact hM.mul hrp
  have hY_cont : ContinuousOn Y (Icc s₀ s₁) := hqw_cont.div hPΔ_cont fun t ht => (hPΔ_pos t ht).ne'
  -- Interior ODE `Y' = cY * Y + gY` on `Ioo s₀ s₁` with `cY ≤ -κ`, `κ = a^4 / (4 P)`, `gY = 𝔉_s / (P Δ)`
  have hY_ode : ∀ t (ht : t ∈ Ioo s₀ s₁),
      let yt := y.state t
      let at_ := yt.a ν
      let Pt := yt.P ν
      let Δt := deltaScale M₀ ρ at_ (y.β t)
      let hβt : βmin ≤ y.β t := hβall t (Ioo_subset_Icc_self ht)
      ∃ cY : ℝ,
        cY ≤ -(at_ ^ 4 / (4 * Pt)) ∧
        HasDerivAt Y (cY * Y t + uc8ForcingCentral PF ρ χ F T y (Icc s₀ s₁) t hβt .weak / PΔ t) t := by
    intro t ht
    have ht_cc : t ∈ Icc s₀ s₁ := Ioo_subset_Icc_self ht
    have hβt : βmin ≤ y.β t := hβall t ht_cc
    set yt := y.state t
    set at_ := refA ν (y.β t)
    set Pt := refP ν (y.β t)
    set μt := refMu ν (y.β t)
    set et := yt.speedE ν ρ
    set εt := yt.eps ν ρ
    set Δt := deltaScale M₀ ρ at_ (y.β t)
    have h_ode_t := (h_ode F₀ T₀ F T τmax y s₀ s₁ hCtx hβ_ode_all hH3 t ht hβt).2.2.2.2 .weak (by simp [centralModes])
    obtain ⟨ha50, _, _, _, hP8, _, _, _, _, _, hμ0, hμP, _, ⟨a', ha', ha1', ha2', _⟩, ⟨P', hP', _, hPerr⟩⟩ :=
      hsc (y.β t) (hβ_sc_all t ht_cc)
    have ha0 : 0 < at_ := by linarith
    have hP0 : 0 < Pt := by linarith
    have hβpos : 0 < y.β t := lt_trans zero_lt_one (hCtx.β_gt_one t ht_cc)
    have hM0pos : 0 < M₀.eval at_ := M₀.eval_pos ha0.le
    have hΔpos : 0 < Δt := mul_pos hM0pos (Real.rpow_pos_of_pos hβpos _)
    have hPΔ0 : 0 < PΔ t := hPΔ_pos t ht_cc
    -- Compute `HasDerivAt PΔ (et * (2 - p + err) * PΔ t) t` directly from `ha', hP'`
    have hβ_at : HasDerivAt y.β (yt.phiBeta ν ρ) t :=
      (hCtx.deriv_β t ht_cc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hM0_d : HasDerivAt (fun β => M₀.eval (refA ν β)) (M₀.derivEval at_ * a') (y.β t) :=
      (M₀.hasDerivAt_eval (refA ν (y.β t))).comp (y.β t) ha'
    have hrpow_d : HasDerivAt (fun β => β ^ (1 - pExp ρ)) ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1)) (y.β t) :=
      ((hasDerivAt_id (y.β t)).rpow_const (Or.inl hβpos.ne')).congr_deriv (by simp only [id_eq]; ring)
    have hPΔ_d_β : HasDerivAt (fun β => refP ν β * deltaScale M₀ ρ (refA ν β) β)
        (P' * Δt + Pt * ((M₀.derivEval at_ * a') * (y.β t) ^ (1 - pExp ρ) +
          M₀.eval at_ * ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1)))) (y.β t) :=
      hP'.mul (hM0_d.mul hrpow_d)
    set err : ℝ := (y.β t * P' / Pt - 1) + (y.β t * a') * (M₀.derivEval at_ / M₀.eval at_)
    have herr_bd : |err| ≤ Cerr / at_ := by
      have hMlog : M₀.derivEval at_ / M₀.eval at_ ≤ (M₀.deg : ℝ) / at_ := M₀.derivEval_div_eval_le ha0
      have hMnn : 0 ≤ M₀.derivEval at_ / M₀.eval at_ := div_nonneg (M₀.derivEval_nonneg ha0.le) hM0pos.le
      have h2 : |(y.β t * a') * (M₀.derivEval at_ / M₀.eval at_)| ≤ 3 * (M₀.deg : ℝ) / at_ := by
        rw [abs_of_nonneg (mul_nonneg (by linarith) hMnn)]
        calc y.β t * a' * (M₀.derivEval at_ / M₀.eval at_)
            ≤ (11 / 5) * ((M₀.deg : ℝ) / at_) := mul_le_mul ha2' hMlog hMnn (by norm_num)
          _ ≤ 3 * (M₀.deg : ℝ) / at_ := by
              rw [show (11 / 5 : ℝ) * ((M₀.deg : ℝ) / at_) = ((11 / 5 : ℝ) * (M₀.deg : ℝ)) / at_ by ring]
              exact div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ M₀.deg by positivity]) ha0.le
      calc |err| ≤ |y.β t * P' / Pt - 1| + |(y.β t * a') * (M₀.derivEval at_ / M₀.eval at_)| := abs_add_le _ _
        _ ≤ 4 * 10 ^ 4 / at_ + 3 * (M₀.deg : ℝ) / at_ := add_le_add hPerr h2
        _ = Cerr / at_ := by simp only [Cerr]; rw [← add_div]
    have hPΔ_at : HasDerivAt PΔ (et * (2 - pExp ρ + err) * PΔ t) t := by
      refine (hPΔ_d_β.comp t hβ_at).congr_deriv ?_
      have hphi : yt.phiBeta ν ρ = y.β t * et := rfl
      have hrpow_mul : y.β t * (y.β t) ^ (1 - pExp ρ - 1) = (y.β t) ^ (1 - pExp ρ) := by
        conv_lhs => arg 1; rw [show y.β t = (y.β t) ^ (1 : ℝ) from (Real.rpow_one _).symm]
        rw [← Real.rpow_add hβpos]; congr 1; ring
      have hPΔ_eq : PΔ t = Pt * (M₀.eval at_ * (y.β t) ^ (1 - pExp ρ)) := rfl
      rw [hphi, hPΔ_eq]
      simp only [err, Δt, deltaScale]
      have hmul : Pt * (M₀.eval at_ * ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1))) * (y.β t * et) =
          Pt * M₀.eval at_ * (1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ) * et := by rw [← hrpow_mul]; ring
      have hLHS : (P' * (M₀.eval at_ * (y.β t) ^ (1 - pExp ρ)) +
            Pt * (M₀.derivEval at_ * a' * (y.β t) ^ (1 - pExp ρ) +
              M₀.eval at_ * ((1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ - 1)))) * (y.β t * et) =
          P' * (M₀.eval at_ * (y.β t) ^ (1 - pExp ρ)) * (y.β t * et) +
          Pt * (M₀.derivEval at_ * a' * (y.β t) ^ (1 - pExp ρ)) * (y.β t * et) +
          Pt * M₀.eval at_ * (1 - pExp ρ) * (y.β t) ^ (1 - pExp ρ) * et := by rw [← hmul]; ring
      rw [hLHS]; field_simp [hP0.ne', hM0pos.ne']; ring
    -- Quotient rule gives `HasDerivAt Y (cY * Y t + 𝔉_s / PΔ t) t`
    let cY : ℝ := (PF.five (y.β t) hβt).eig .weak + εt - et * (2 - pExp ρ + err)
    refine ⟨cY, ?_, ?_⟩
    · -- Bound `cY ≤ -a^4 / (4 P)`
      have hlams : (PF.five (y.β t) hβt).eig .weak ≤ -(at_ ^ 4 / (2 * Pt)) := by
        have h1 := (hfive_all (y.β t) hβt (hβ_five_all t ht_cc)).1
        have h2 : at_ ^ 4 / (2 * Pt) ≤ at_ ^ 4 / (2 * (1 - ν) * Pt) :=
          div_le_div_of_nonneg_left (by positivity) (by nlinarith) (by nlinarith)
        linarith
      obtain ⟨_, hAlo, hAhi, _, _, he_lo, _, heP_le⟩ := hsp y (Icc s₀ s₁) s₀ s₁ hH1 t ht_cc (hβ_sp_all t ht_cc)
      have he0 : 0 ≤ et :=
        le_trans (mul_nonneg (mul_nonneg hc_e.le ha0.le) (Real.rpow_nonneg hβpos.le _)) he_lo
      have hε_bd : εt ≤ et + 2 * μt := by
        show et + yt.A * μt ≤ et + 2 * μt
        linarith [mul_le_mul_of_nonneg_right hAhi hμ0.le]
      have h2p_err : |2 - pExp ρ + err| ≤ 3 + Cerr := by
        have h1 : |2 - pExp ρ| ≤ 2 := by rw [abs_le]; constructor <;> linarith
        have h2 : |err| ≤ Cerr := herr_bd.trans (div_le_self hCerr0 (by linarith))
        linarith [abs_add_le (2 - pExp ρ) err]
      have hdrift : εt - et * (2 - pExp ρ + err) ≤ (4 + Cerr) * et + 2 * μt := by
        have h1 : -(et * (2 - pExp ρ + err)) ≤ (3 + Cerr) * et := by
          have : |et * (2 - pExp ρ + err)| ≤ et * (3 + Cerr) := by
            rw [abs_mul, abs_of_nonneg he0]; exact mul_le_mul_of_nonneg_left h2p_err he0
          linarith [(abs_le.mp this).1]
        linarith
      have hEP_sm : (4 + Cerr) * et * Pt ≤ at_ ^ 4 / 8 := by
        have h1 := hβ_ep1 (y.β t) (hβ_ep1_all t ht_cc)
        have hΔ_div : Δt / M₀.eval at_ = (y.β t) ^ (-(pExp ρ - 1)) := by
          unfold Δt deltaScale; rw [mul_div_cancel_left₀ _ hM0pos.ne', show 1 - pExp ρ = -(pExp ρ - 1) by ring]
        have ha2A : at_ ^ 2 ≤ A2.eval at_ := by
          simp only [A2, PosPoly.eval_pow, PosPoly.eval_linear, one_mul]
          exact pow_le_pow_left₀ ha0.le (by linarith) 2
        have heP' : et * Pt ≤ C_eP * (A2.eval at_ * (y.β t) ^ (-(pExp ρ - 1))) := by
          have h2 : et * Pt ≤ C_eP * at_ ^ 2 * (Δt / M₀.eval at_) := by rw [← mul_div_assoc]; exact heP_le
          rw [hΔ_div, mul_assoc] at h2
          exact h2.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ha2A (Real.rpow_nonneg hβpos.le _)) hC_eP.le)
        have hmul : (4 + Cerr) * (et * Pt) ≤ (4 + Cerr) * (C_eP * (1 / (8 * (4 + Cerr) * C_eP))) :=
          mul_le_mul_of_nonneg_left (heP'.trans (mul_le_mul_of_nonneg_left h1 hC_eP.le)) (by linarith)
        have hval : (4 + Cerr) * (C_eP * (1 / (8 * (4 + Cerr) * C_eP))) = 1 / 8 := by
          field_simp [(show 0 < 4 + Cerr by linarith).ne', hC_eP.ne']
        have ha4 : (1 : ℝ) ≤ at_ ^ 4 := one_le_pow₀ (by linarith)
        linarith
      have hμP_sm : 2 * μt * Pt ≤ at_ ^ 4 / 8 := by
        have h1 := hβ_μp1 (y.β t) (hβ_μp1_all t ht_cc)
        have ha3A : at_ ^ 3 ≤ A3.eval at_ := by
          simp only [A3, PosPoly.eval_pow, PosPoly.eval_linear, one_mul]
          exact pow_le_pow_left₀ ha0.le (by linarith) 3
        have h2 : μt * Pt ≤ Kμ * (A3.eval at_ * (y.β t) ^ (-(1 / ν - 1))) := by
          have hrp : (y.β t) ^ (1 - 1 / ν) = (y.β t) ^ (-(1 / ν - 1)) := by congr 1; ring
          rw [hrp, mul_assoc] at hμP
          exact hμP.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ha3A (Real.rpow_nonneg hβpos.le _)) (by positivity))
        have hmul : 2 * (μt * Pt) ≤ 2 * (Kμ * (1 / (16 * Kμ))) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))) two_pos.le
        have hval : 2 * (Kμ * (1 / (16 * Kμ))) = 1 / 8 := by
          have : 0 < Kμ := by positivity
          field_simp [this.ne']; norm_num
        have ha4 : (1 : ℝ) ≤ at_ ^ 4 := one_le_pow₀ (by linarith)
        linarith
      have htot_P : (εt - et * (2 - pExp ρ + err)) * Pt ≤ at_ ^ 4 / 4 := by
        have := mul_le_mul_of_nonneg_right hdrift hP0.le; linarith
      have htot : εt - et * (2 - pExp ρ + err) ≤ at_ ^ 4 / (4 * Pt) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have : -(at_ ^ 4 / (2 * Pt)) + at_ ^ 4 / (4 * Pt) = -(at_ ^ 4 / (4 * Pt)) := by field_simp [hP0.ne']; ring
      show (PF.five (y.β t) hβt).eig .weak + εt - et * (2 - pExp ρ + err) ≤ -(at_ ^ 4 / (4 * Pt))
      linarith
    · refine (h_ode_t.div hPΔ_at hPΔ0.ne').congr_deriv ?_
      simp only [Y, cY]
      field_simp [hPΔ0.ne']
      ring
  -- Use `Classical.choose` to extract `cY : ℝ → ℝ` on `Ioo s₀ s₁`
  let cYfn : ℝ → ℝ := fun t => if ht : t ∈ Ioo s₀ s₁ then (hY_ode t ht).choose else 0
  let gYfn : ℝ → ℝ := fun t =>
    if ht : βmin ≤ y.β t then uc8ForcingCentral PF ρ χ F T y (Icc s₀ s₁) t ht .weak / PΔ t else 0
  let κfn : ℝ → ℝ := fun t => (y.state t).a ν ^ 4 / (4 * (y.state t).P ν)
  have hY_hasDeriv : ∀ t ∈ Ioo s₀ s₁, HasDerivAt Y (cYfn t * Y t + gYfn t) t := fun t ht => by
    have hβt : βmin ≤ y.β t := hβall t (Ioo_subset_Icc_self ht)
    simp only [cYfn, gYfn, ht, hβt, ↓reduceDIte]
    exact (hY_ode t ht).choose_spec.2
  have hcY_le : ∀ t ∈ Ioo s₀ s₁, cYfn t ≤ -κfn t := fun t ht => by
    simp only [cYfn, ht, ↓reduceDIte]
    exact (hY_ode t ht).choose_spec.1
  have hκ_pos : ∀ t ∈ Ioo s₀ s₁, 0 < κfn t := fun t ht => by
    obtain ⟨ha50, _, _, _, hP8, _, _, _, _, _, _, _, _, _, _⟩ := hsc (y.β t) (hβ_sc_all t (Ioo_subset_Icc_self ht))
    show 0 < refA ν (y.β t) ^ 4 / (4 * refP ν (y.β t))
    positivity
  have hgY_bd : ∀ t ∈ Ioo s₀ s₁,
      |gYfn t| ≤ κfn t * (4 * Ns.eval ((y.state t).a ν) / ((y.state t).a ν ^ 2 * M₀.eval ((y.state t).a ν)) +
        4 * ϑc (y.β t) * sp.frakC ((y.state t).a ν) / (y.state t).a ν ^ 4) := by
    intro t ht
    have ht_cc := Ioo_subset_Icc_self ht
    have hβt : βmin ≤ y.β t := hβall t ht_cc
    simp only [gYfn, hβt, ↓reduceDIte]
    obtain ⟨ha50, _, _, _, hP8, _, _, _, _, _, _, _, _, _, _⟩ := hsc (y.β t) (hβ_sc_all t ht_cc)
    have ha0 : 0 < (y.state t).a ν := by change 0 < refA ν (y.β t); linarith
    have hP0 : 0 < (y.state t).P ν := by change 0 < refP ν (y.β t); linarith
    have hM0pos : 0 < M₀.eval ((y.state t).a ν) := M₀.eval_pos ha0.le
    have hΔpos : 0 < deltaScale M₀ ρ ((y.state t).a ν) (y.β t) :=
      mul_pos hM0pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one (hCtx.β_gt_one t ht_cc)) _)
    rw [abs_div, abs_of_pos (hPΔ_pos t ht_cc), div_le_iff₀ (hPΔ_pos t ht_cc)]
    refine (hFs_all t ht_cc hβt).trans_eq ?_
    simp only [κfn, PΔ]
    field_simp [ha0.ne', hP0.ne', hM0pos.ne']
  -- Continuity & boundedness of the supremum integrand `ϑs0`
  let Bfn : ℝ → ℝ := fun t =>
    4 * Ns.eval ((y.state t).a ν) / ((y.state t).a ν ^ 2 * M₀.eval ((y.state t).a ν)) +
    4 * ϑc (y.β t) * sp.frakC ((y.state t).a ν) / (y.state t).a ν ^ 4
  have hBfn_cont : ContinuousOn Bfn (Icc s₀ s₁) := by
    have ha_ne : ∀ t ∈ Icc s₀ s₁, (y.state t).a ν ≠ 0 := fun t ht => by
      obtain ⟨ha50, _⟩ := hsc (y.β t) (hβ_sc_all t ht); change refA ν (y.β t) ≠ 0; linarith
    have hNs_c : ContinuousOn (fun t => Ns.eval ((y.state t).a ν)) (Icc s₀ s₁) := fun t ht =>
      (Ns.hasDerivAt_eval _).continuousAt.comp_continuousWithinAt (ha_cont t ht)
    have hM0_c : ContinuousOn (fun t => M₀.eval ((y.state t).a ν)) (Icc s₀ s₁) := fun t ht =>
      (M₀.hasDerivAt_eval _).continuousAt.comp_continuousWithinAt (ha_cont t ht)
    have hfrak_c : ContinuousOn (fun t => sp.frakC ((y.state t).a ν)) (Icc s₀ s₁) := fun t ht => by
      have heq : (fun u => sp.frakC ((y.state u).a ν)) = fun u => (frakCPoly sp).eval ((y.state u).a ν) :=
        funext fun u => (frakCPoly_eval sp _).symm
      rw [heq]; exact ((frakCPoly sp).hasDerivAt_eval _).continuousAt.comp_continuousWithinAt (ha_cont t ht)
    have hϑ_c : ContinuousOn (fun t => ϑc (y.β t)) (Icc s₀ s₁) :=
      hCtx.cont_β.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one (hCtx.β_gt_one t ht)).ne'
    refine ((hNs_c.const_mul 4).div ((ha_cont.pow 2).mul hM0_c) fun t ht =>
      mul_ne_zero (pow_ne_zero 2 (ha_ne t ht)) (M₀.eval_pos (by obtain ⟨ha50, _⟩ := hsc (y.β t) (hβ_sc_all t ht); change 0 ≤ refA ν (y.β t); linarith)).ne').add ?_
    exact (((hϑ_c.const_mul 4).mul hfrak_c).div (ha_cont.pow 4) fun t ht => pow_ne_zero 4 (ha_ne t ht))
  have hBfn_bdd : BddAbove (Bfn '' Icc s₀ s₁) := (isCompact_Icc.image_of_continuousOn hBfn_cont).bddAbove
  -- =========================================================================
  -- ASSERTION 1 & ASSERTION 2 of `uc8_weak_statement'`
  -- =========================================================================
  constructor
  · intro s hs hβs
    refine ⟨hFs_all s hs hβs, ?_⟩
    have htrap := weak_trap_Ioo (B := sSup (Bfn '' Icc s₀ s₁)) hY_cont hY_hasDeriv hκ_pos hcY_le
      (fun t ht => (hgY_bd t ht).trans
        (mul_le_mul_of_nonneg_left (le_csSup hBfn_bdd ⟨t, Ioo_subset_Icc_self ht, rfl⟩) (hκ_pos t ht).le))
      s hs
    have hY_s : |Y s| = |(y.state s).modeQ PF ρ χ F T hβs .weak| / PΔ s := by
      simp only [Y, qw, hβs, ↓reduceDIte, abs_div, abs_of_pos (hPΔ_pos s hs)]
    have hβ₀' : βmin ≤ y.β s₀ := hβall s₀ ⟨le_rfl, hCtx.s₀_lt_s₁.le⟩
    have hY_0 : |Y s₀| = |(y.state s₀).modeQ PF ρ χ F T hβ₀' .weak| / PΔ s₀ := by
      simp only [Y, qw, hβ₀', ↓reduceDIte, abs_div, abs_of_pos (hPΔ_pos s₀ ⟨le_rfl, hCtx.s₀_lt_s₁.le⟩)]
    rwa [hY_s, hY_0] at htrap
  · intro hNs_hyp hβ₀' hq0 s hs hβs
    let r : ℝ → ℝ := fun t => (3 / 4) * sp.Ps.recip ((y.state t).a ν)
    have hr_pos : ∀ t ∈ Icc s₀ s₁, 0 < r t := fun t ht => by
      obtain ⟨ha50, _⟩ := hsc (y.β t) (hβ_sc_all t ht)
      have ha0 : 0 ≤ (y.state t).a ν := by dsimp [ChartState.a, ChartTraj.state]; linarith
      have hPs := sp.Ps.eval_pos ha0
      unfold r PosPoly.recip; exact mul_pos (by norm_num) (inv_pos.mpr hPs)
    have hr_cont : ContinuousOn r (Icc s₀ s₁) := by
      refine continuousOn_const.mul ?_
      have hPs_c : ContinuousOn (fun t => sp.Ps.eval ((y.state t).a ν)) (Icc s₀ s₁) := fun t ht =>
        (sp.Ps.hasDerivAt_eval _).continuousAt.comp_continuousWithinAt (ha_cont t ht)
      exact hPs_c.inv₀ fun t ht => by
        obtain ⟨ha50, _⟩ := hsc (y.β t) (hβ_sc_all t ht)
        exact (sp.Ps.eval_pos (by change 0 ≤ refA ν (y.β t); linarith)).ne'
    have hr_ode : ∀ t ∈ Ioo s₀ s₁,
        ∃ r' : ℝ, r' ≤ 0 ∧ HasDerivAt r r' t ∧ |gYfn t| - κfn t * r t < r' := by
      intro t ht
      have ht_cc := Ioo_subset_Icc_self ht
      obtain ⟨ha50, _, _, _, hP8, _, _, _, _, _, _, _, _, ⟨a', ha', ha1', ha2', _⟩, _⟩ :=
        hsc (y.β t) (hβ_sc_all t ht_cc)
      obtain ⟨_, _, _, _, _, he_lo, _, heP_le⟩ := hsp y (Icc s₀ s₁) s₀ s₁ hH1 t ht_cc (hβ_sp_all t ht_cc)
      set at_ := refA ν (y.β t)
      set Pt := refP ν (y.β t)
      set et := (y.state t).speedE ν ρ
      have ha0 : 0 < at_ := by linarith
      have hP0 : 0 < Pt := by linarith
      have hβpos : 0 < y.β t := lt_trans zero_lt_one (hCtx.β_gt_one t ht_cc)
      have he0 : 0 ≤ et :=
        le_trans (mul_nonneg (mul_nonneg hc_e.le ha0.le) (Real.rpow_nonneg hβpos.le _)) he_lo
      have hPs0 : 0 < sp.Ps.eval at_ := sp.Ps.eval_pos ha0.le
      have hβ_at : HasDerivAt y.β ((y.state t).phiBeta ν ρ) t :=
        (hCtx.deriv_β t ht_cc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have ha_at : HasDerivAt (fun u => (y.state u).a ν) (et * (y.β t * a')) t := by
        refine (ha'.comp t hβ_at).congr_deriv ?_
        have hphi : (y.state t).phiBeta ν ρ = y.β t * et := rfl
        rw [hphi]; ring
      have hPs_at : HasDerivAt (fun u => sp.Ps.eval ((y.state u).a ν))
          (sp.Ps.derivEval at_ * (et * (y.β t * a'))) t := by
        have h1 : HasDerivAt sp.Ps.eval (sp.Ps.derivEval at_) ((y.state t).a ν) :=
          sp.Ps.hasDerivAt_eval at_
        exact h1.comp t ha_at
      let r' : ℝ := -(r t * (sp.Ps.derivEval at_ / sp.Ps.eval at_) * (et * (y.β t * a')))
      have hr'_nonpos : r' ≤ 0 := by
        have h1 : 0 ≤ r t := (hr_pos t ht_cc).le
        have h2 : 0 ≤ sp.Ps.derivEval at_ / sp.Ps.eval at_ := div_nonneg (sp.Ps.derivEval_nonneg ha0.le) hPs0.le
        have h3 : 0 ≤ et * (y.β t * a') := mul_nonneg he0 (by linarith)
        simp only [r']; nlinarith [mul_nonneg (mul_nonneg h1 h2) h3]
      have hr_at : HasDerivAt r r' t := by
        refine ((hPs_at.inv hPs0.ne').const_mul (3 / 4)).congr_deriv ?_
        change (3 / 4) * (-(sp.Ps.derivEval at_ * (et * (y.β t * a'))) / sp.Ps.eval at_ ^ 2) =
          -(((3 / 4) * (sp.Ps.eval at_)⁻¹) * (sp.Ps.derivEval at_ / sp.Ps.eval at_) * (et * (y.β t * a')))
        field_simp [hPs0.ne']
      -- Check `|gYfn t| - κfn t * r t < r'`!
      have hB_le : Bfn t ≤ (7 / 9) * r t := by
        have h1 : 4 * Ns.eval at_ / (at_ ^ 2 * M₀.eval at_) ≤ (1 / 2) * sp.Ps.recip at_ := by
          have hM0pos : 0 < M₀.eval at_ := M₀.eval_pos ha0.le
          rw [div_le_iff₀ (by positivity)]
          linarith [hNs_hyp at_ (by linarith)]
        have h2 : 4 * ϑc (y.β t) * sp.frakC at_ / at_ ^ 4 ≤ (1 / 12) * sp.Ps.recip at_ := by
          have hps := hβ_ps1 (y.β t) (hβ_ps1_all t ht_cc)
          rw [PosPoly.eval_mul, frakCPoly_eval] at hps
          have h48 : 4 * ϑc (y.β t) * sp.frakC at_ ≤ (1 / 12) * sp.Ps.recip at_ := by
            unfold PosPoly.recip ϑc
            rw [← div_eq_mul_inv, le_div_iff₀ hPs0]
            have : sp.Ps.eval at_ * sp.frakC at_ * (y.β t) ^ (-α) ≤ 1 / 48 := hps
            linarith
          have ha4 : (1 : ℝ) ≤ at_ ^ 4 := one_le_pow₀ (by linarith)
          exact (div_le_self (by positivity [one_le_frakC sp ha0.le]) ha4).trans h48
        show 4 * Ns.eval at_ / (at_ ^ 2 * M₀.eval at_) + 4 * ϑc (y.β t) * sp.frakC at_ / at_ ^ 4 ≤ (7 / 9) * ((3 / 4) * sp.Ps.recip at_)
        have : 0 < sp.Ps.recip at_ := inv_pos.mpr hPs0
        linarith
      have hneg_r' : -r' < (2 / 9) * κfn t * r t := by
        have hMlog : sp.Ps.derivEval at_ / sp.Ps.eval at_ ≤ (sp.Ps.deg : ℝ) / at_ := sp.Ps.derivEval_div_eval_le ha0
        have h1 : -r' ≤ r t * ((3 * ((sp.Ps.deg : ℝ) + 1) / at_) * et) := by
          have hnn : 0 ≤ sp.Ps.derivEval at_ / sp.Ps.eval at_ := div_nonneg (sp.Ps.derivEval_nonneg ha0.le) hPs0.le
          have hstep1 : (sp.Ps.derivEval at_ / sp.Ps.eval at_) * (et * (y.β t * a')) ≤
              ((sp.Ps.deg : ℝ) / at_) * (et * (11 / 5)) :=
            mul_le_mul hMlog (mul_le_mul_of_nonneg_left ha2' he0) (mul_nonneg he0 (by linarith)) (by positivity)
          have hstep2 : ((sp.Ps.deg : ℝ) / at_) * (et * (11 / 5)) ≤ (3 * ((sp.Ps.deg : ℝ) + 1) / at_) * et := by
            have hd0 : (0 : ℝ) ≤ sp.Ps.deg := by positivity
            have : (11 / 5 : ℝ) * (sp.Ps.deg : ℝ) ≤ 3 * ((sp.Ps.deg : ℝ) + 1) := by linarith
            calc ((sp.Ps.deg : ℝ) / at_) * (et * (11 / 5)) = ((11 / 5 : ℝ) * (sp.Ps.deg : ℝ) / at_) * et := by ring
              _ ≤ (3 * ((sp.Ps.deg : ℝ) + 1) / at_) * et :=
                  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right this ha0.le) he0
          simp only [r', neg_neg]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (hr_pos t ht_cc).le
        have h2 : (3 * ((sp.Ps.deg : ℝ) + 1) / at_) * et < (2 / 9) * (at_ ^ 4 / (4 * Pt)) := by
          have hep2 := hβ_ep2 (y.β t) (hβ_ep2_all t ht_cc)
          have hM0pos : 0 < M₀.eval at_ := M₀.eval_pos ha0.le
          have hΔ_div : deltaScale M₀ ρ at_ (y.β t) / M₀.eval at_ = (y.β t) ^ (-(pExp ρ - 1)) := by
            unfold deltaScale; rw [mul_div_cancel_left₀ _ hM0pos.ne', show 1 - pExp ρ = -(pExp ρ - 1) by ring]
          have ha2A : at_ ^ 2 ≤ A2.eval at_ := by
            simp only [A2, PosPoly.eval_pow, PosPoly.eval_linear, one_mul]
            exact pow_le_pow_left₀ ha0.le (by linarith) 2
          have heP' : et * Pt ≤ C_eP * (A2.eval at_ * (y.β t) ^ (-(pExp ρ - 1))) := by
            have h3 : et * Pt ≤ C_eP * at_ ^ 2 * (deltaScale M₀ ρ at_ (y.β t) / M₀.eval at_) := by
              rw [← mul_div_assoc]; exact heP_le
            rw [hΔ_div, mul_assoc] at h3
            exact h3.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right ha2A (Real.rpow_nonneg hβpos.le _)) hC_eP.le)
          have hprod : 54 * ((sp.Ps.deg : ℝ) + 1) * (et * Pt) < at_ ^ 5 := by
            have hle : 54 * ((sp.Ps.deg : ℝ) + 1) * (et * Pt) ≤
                54 * ((sp.Ps.deg : ℝ) + 1) * (C_eP * (1 / (60 * ((sp.Ps.deg : ℝ) + 1) * C_eP))) :=
              mul_le_mul_of_nonneg_left (heP'.trans (mul_le_mul_of_nonneg_left hep2 hC_eP.le)) (by positivity)
            have hval : 54 * ((sp.Ps.deg : ℝ) + 1) * (C_eP * (1 / (60 * ((sp.Ps.deg : ℝ) + 1) * C_eP))) = 9 / 10 := by
              field_simp [(show (0 : ℝ) < (sp.Ps.deg : ℝ) + 1 by positivity).ne', hC_eP.ne']; norm_num
            have ha5 : (1 : ℝ) ≤ at_ ^ 5 := one_le_pow₀ (by linarith)
            linarith
          have hdiv : (3 * ((sp.Ps.deg : ℝ) + 1) / at_) * et < at_ ^ 4 / (18 * Pt) := by
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ ha0 (by positivity)]
            have e1 : 3 * ((sp.Ps.deg : ℝ) + 1) * et * (18 * Pt) = 54 * ((sp.Ps.deg : ℝ) + 1) * (et * Pt) := by ring
            have e2 : at_ ^ 4 * at_ = at_ ^ 5 := by ring
            linarith
          exact hdiv.trans_eq (by field_simp [hP0.ne']; ring)
        exact h1.trans_lt ((mul_lt_mul_of_pos_left h2 (hr_pos t ht_cc)).trans_eq
          (by change r t * ((2 / 9) * (at_ ^ 4 / (4 * Pt))) = (2 / 9) * (at_ ^ 4 / (4 * Pt)) * r t; ring))
      refine ⟨r', hr'_nonpos, hr_at, ?_⟩
      have h1 : |gYfn t| ≤ κfn t * ((7 / 9) * r t) :=
        (hgY_bd t ht).trans (mul_le_mul_of_nonneg_left hB_le (hκ_pos t ht).le)
      linarith
    let r'fn : ℝ → ℝ := fun t => if ht : t ∈ Ioo s₀ s₁ then (hr_ode t ht).choose else 0
    have hmb := moving_barrier_Ioo (y := Y) (c := cYfn) (g := gYfn) (κ := κfn) (r := r) (r' := r'fn)
      hY_cont hr_cont hY_hasDeriv
      (fun t ht => by simp only [r'fn, ht, ↓reduceDIte]; exact (hr_ode t ht).choose_spec.2.1)
      hr_pos (fun t ht => (hκ_pos t ht).le)
      (fun t ht => by simp only [r'fn, ht, ↓reduceDIte]; exact (hr_ode t ht).choose_spec.1)
      hcY_le
      (fun t ht => by simp only [r'fn, ht, ↓reduceDIte]; exact (hr_ode t ht).choose_spec.2.2)
      (by
        have hY0 : |Y s₀| = |(y.state s₀).modeQ PF ρ χ F T hβ₀' .weak| / PΔ s₀ := by
          simp only [Y, qw, hβ₀', ↓reduceDIte, abs_div, abs_of_pos (hPΔ_pos s₀ ⟨le_rfl, hCtx.s₀_lt_s₁.le⟩)]
        rw [hY0, div_le_iff₀ (hPΔ_pos s₀ ⟨le_rfl, hCtx.s₀_lt_s₁.le⟩)]
        exact hq0.trans_eq (by simp only [r, PΔ]; ring))
      s hs
    have hYs : |Y s| = |(y.state s).modeQ PF ρ χ F T hβs .weak| / PΔ s := by
      simp only [Y, qw, hβs, ↓reduceDIte, abs_div, abs_of_pos (hPΔ_pos s hs)]
    rw [hYs, div_le_iff₀ (hPΔ_pos s hs)] at hmb
    exact hmb.trans_eq (by simp only [r, PΔ]; ring)

set_option maxHeartbeats 600000 in
private lemma sourceGU_meas_helper {ν : ℝ} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ S t hβst : ℝ}
    (hν12 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hχ : IsPhysCutoff C.R χ)
    (hCtx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S)
    (hF₀_c1 : ContDiff ℝ 1 F₀) (hT₀_c1 : ContDiff ℝ 1 T₀) (ht : t ∈ Icc s₀ S)
    (hβ_st_t : hβst ≤ y.β t)
    (hst : ∀ β ≥ hβst, ∀ ν' ∈ Icc (1 / 2 : ℝ) 1,
      SteadyProfile (refA ν' β) (refMu ν' β) ν'
        (asmF canonK canonK' β ν' (mZero canonK canonK' β ν'))
        (asmF' canonK canonK' β ν' (mZero canonK canonK' β ν'))
        (asmW canonK canonK' β ν' (mZero canonK canonK' β ν'))
        (asmW' canonK canonK' β ν' (mZero canonK canonK' β ν')))
    (ha0 : 0 < refA ν (y.β t))
    (hfd_t : ∀ x : ℝ, ∃ fd, HasDerivAt (fun β => profF ν β x) fd (y.β t))
    (hwd_t : ∀ x : ℝ, ∃ wd, HasDerivAt (fun β => profW ν β x) wd (y.β t))
    (hff_t : ∀ x : ℝ, ∃ fd, HasDerivAt (fun β => asmF' canonK canonK' β ν (mZero canonK canonK' β ν) |x|) fd (y.β t))
    (hfw_t : ∀ x : ℝ, ∃ wd, HasDerivAt (fun β => asmW' canonK canonK' β ν (mZero canonK canonK' β ν) |x|) wd (y.β t)) :
    Measurable (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t) ∧
    Measurable (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) := by
  have hν0 : 0 < ν := by linarith
  have hχ_c2 : ContDiff ℝ 2 χ := hχ.1.of_le (by simp)
  have hχ'_cont : Continuous (deriv χ) := hχ.1.continuous_deriv (by simp)
  have hχ''_cont : Continuous (deriv (deriv χ)) :=
    (((contDiff_succ_iff_deriv (n := 1)).mp hχ_c2).2.2).continuous_deriv le_rfl
  have hSP := hst (y.β t) hβ_st_t ν ⟨hν12, hν1.le⟩
  obtain ⟨hZu_c1, hZv_c1, hdilVu_m, hdilVv_m, _⟩ := cut_fields_c1_memLp hν0 hχ hCtx hF₀_c1 hT₀_c1 ht hSP ha0
  have hχ_m : Measurable (fun x => χ ((y.state t).lam ρ * x)) :=
    (hχ.1.continuous.comp (continuous_const.mul continuous_id)).measurable
  have hχ'_m : Measurable (fun x => deriv χ ((y.state t).lam ρ * x)) :=
    (hχ'_cont.comp (continuous_const.mul continuous_id)).measurable
  have hχ''_m : Measurable (fun x => deriv (deriv χ) ((y.state t).lam ρ * x)) :=
    (hχ''_cont.comp (continuous_const.mul continuous_id)).measurable
  have hZu_m : Measurable ((y.state t).rawZu ν ρ F) := hZu_c1.continuous.measurable
  have hZv_m : Measurable ((y.state t).rawZv ν ρ T) := hZv_c1.continuous.measurable
  have hdZu_m : Measurable (deriv ((y.state t).rawZu ν ρ F)) := (hZu_c1.continuous_deriv le_rfl).measurable
  have hdZv_m : Measurable (deriv ((y.state t).rawZv ν ρ T)) := (hZv_c1.continuous_deriv le_rfl).measurable
  have hVu_m : Measurable ((y.state t).cutVu ν ρ χ F) := hχ_m.mul hZu_m
  have hVv_m : Measurable ((y.state t).cutVv ν ρ χ T) := hχ_m.mul hZv_m
  have hf_m : Measurable (profF ν (y.β t)) :=
    (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).1.continuousAt).measurable
  have hw_m : Measurable (profW ν (y.β t)) :=
    (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.1.continuousAt).measurable
  have hf'_m : Measurable (profF' ν (y.β t)) :=
    (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.1.continuousAt).measurable
  have hw'_m : Measurable (profW' ν (y.β t)) :=
    (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.2.1.continuousAt).measurable
  have hFaU_m : Measurable (refFaU ν (y.β t)) := (measurable_id.mul hf'_m).neg
  have hFaV_m : Measurable (refFaV ν (y.β t)) := ((measurable_id.mul hw'_m).neg).sub_const 2
  have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by simp only [mem_compl_iff, mem_singleton_iff]; positivity⟩
  have hprof_m_ge : ∀ β ≥ hβst, Measurable (profF ν β) ∧ Measurable (profW ν β) ∧
      Measurable (refFaU ν β) ∧ Measurable (refFaV ν β) := fun β hβ => by
    have hSP' := hst β hβ ν ⟨hν12, hν1.le⟩
    refine ⟨(continuous_iff_continuousAt.mpr fun x => (steady_even hSP' hν0 x).1.continuousAt).measurable,
      (continuous_iff_continuousAt.mpr fun x => (steady_even hSP' hν0 x).2.2.1.continuousAt).measurable,
      (measurable_id.mul (continuous_iff_continuousAt.mpr fun x => (steady_even hSP' hν0 x).2.1.continuousAt).measurable).neg,
      ((measurable_id.mul (continuous_iff_continuousAt.mpr fun x => (steady_even hSP' hν0 x).2.2.2.1.continuousAt).measurable).neg).sub_const 2⟩
  have hrefFaU_eq : ∀ β x, refFaU ν β x = -(|x| * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) |x|) := by
    intro β x; unfold refFaU profF'
    by_cases hx : 0 ≤ x
    · simp [hx, abs_of_nonneg hx]
    · simp [hx, abs_of_neg (not_le.mp hx)]
  have hrefFaV_eq : ∀ β x, refFaV ν β x = -(|x| * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) |x|) - 2 := by
    intro β x; unfold refFaV profW'
    by_cases hx : 0 ≤ x
    · simp [hx, abs_of_nonneg hx]
    · simp [hx, abs_of_neg (not_le.mp hx)]
  have hSdU_m : Measurable (refSdotU ν (y.β t)) := by
    refine measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) x => y.β t * ((1 / ((n : ℝ) + 1))⁻¹ * (profF ν (y.β t + 1 / ((n : ℝ) + 1)) x - profF ν (y.β t) x)))
      (fun n => (((hprof_m_ge _ (by linarith [hβ_st_t, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])).1.sub hf_m).const_mul _).const_mul _)
      (tendsto_pi_nhds.mpr fun x => ?_)
    obtain ⟨fd, hfd'⟩ := hfd_t x
    have h1 := (hfd'.tendsto_slope_zero.comp hseq).const_mul (y.β t)
    have hval : refSdotU ν (y.β t) x = y.β t * fd := by unfold refSdotU refDot; rw [hfd'.deriv]
    rw [hval]
    exact h1.congr fun n => by simp only [Function.comp_apply, smul_eq_mul]
  have hSdV_m : Measurable (refSdotV ν (y.β t)) := by
    refine measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) x => y.β t * ((1 / ((n : ℝ) + 1))⁻¹ * (profW ν (y.β t + 1 / ((n : ℝ) + 1)) x - profW ν (y.β t) x)))
      (fun n => (((hprof_m_ge _ (by linarith [hβ_st_t, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])).2.1.sub hw_m).const_mul _).const_mul _)
      (tendsto_pi_nhds.mpr fun x => ?_)
    obtain ⟨wd, hwd'⟩ := hwd_t x
    have h1 := (hwd'.tendsto_slope_zero.comp hseq).const_mul (y.β t)
    have hval : refSdotV ν (y.β t) x = y.β t * wd := by unfold refSdotV refDot; rw [hwd'.deriv]
    rw [hval]
    exact h1.congr fun n => by simp only [Function.comp_apply, smul_eq_mul]
  have hFaDotU_m : Measurable (refFaDotU ν (y.β t)) := by
    refine measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) x => y.β t * ((1 / ((n : ℝ) + 1))⁻¹ * (refFaU ν (y.β t + 1 / ((n : ℝ) + 1)) x - refFaU ν (y.β t) x)))
      (fun n => (((hprof_m_ge _ (by linarith [hβ_st_t, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])).2.2.1.sub hFaU_m).const_mul _).const_mul _)
      (tendsto_pi_nhds.mpr fun x => ?_)
    obtain ⟨_, hff0⟩ := hff_t x
    have hhd := (hff0.const_mul |x|).neg
    obtain ⟨fd, hhd'⟩ : ∃ fd : ℝ, HasDerivAt (fun β => refFaU ν β x) fd (y.β t) :=
      ⟨_, by convert hhd using 1; ext β; exact hrefFaU_eq β x⟩
    have h1 := (hhd'.tendsto_slope_zero.comp hseq).const_mul (y.β t)
    have hval : refFaDotU ν (y.β t) x = y.β t * fd := by unfold refFaDotU refDot; rw [hhd'.deriv]
    rw [hval]
    exact h1.congr fun n => by simp only [Function.comp_apply, smul_eq_mul]
  have hFaDotV_m : Measurable (refFaDotV ν (y.β t)) := by
    refine measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) x => y.β t * ((1 / ((n : ℝ) + 1))⁻¹ * (refFaV ν (y.β t + 1 / ((n : ℝ) + 1)) x - refFaV ν (y.β t) x)))
      (fun n => (((hprof_m_ge _ (by linarith [hβ_st_t, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])).2.2.2.sub hFaV_m).const_mul _).const_mul _)
      (tendsto_pi_nhds.mpr fun x => ?_)
    obtain ⟨_, hfw0⟩ := hfw_t x
    have hhd := ((hfw0.const_mul |x|).neg).sub_const 2
    obtain ⟨fd, hhd'⟩ : ∃ fd : ℝ, HasDerivAt (fun β => refFaV ν β x) fd (y.β t) :=
      ⟨_, by convert hhd using 1; ext β; exact hrefFaV_eq β x⟩
    have h1 := (hhd'.tendsto_slope_zero.comp hseq).const_mul (y.β t)
    have hval : refFaDotV ν (y.β t) x = y.β t * fd := by unfold refFaDotV refDot; rw [hhd'.deriv]
    rw [hval]
    exact h1.congr fun n => by simp only [Function.comp_apply, smul_eq_mul]
  have hyh_m : Measurable ((y.state t).yh ν) := hw_m.sub_const _
  have hE_m : Measurable (profEvalE ν (y.β t)) := Real.continuous_exp.measurable.comp hw_m
  have hQB_m : Measurable (fun x => lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) := by
    unfold lawQB
    exact (((((hyh_m.add hZv_m).div_const _).const_add 1).pow_const ρ).sub_const 1 |>.const_mul _).sub (hyh_m.add hZv_m)
  have hbd_m : Measurable (burnDensity ν ρ χ F T (y.state t)) := by
    unfold burnDensity
    exact (hχ_m.mul (Real.continuous_sqrt.measurable.comp hE_m)).mul
      (((((hf_m.add hZu_m).mul (Real.continuous_exp.measurable.comp (hZv_m.add hQB_m))).sub hf_m).sub hZu_m).sub
        (hf_m.mul hZv_m))
  have hneU_m : Measurable (nonlinExpU ν ρ χ F T (y.state t)) :=
    ((Real.continuous_sqrt.measurable.comp hE_m).mul hbd_m).neg
  have hneV_m : Measurable (nonlinExpV ν ρ χ F T (y.state t)) :=
    ((Real.continuous_sqrt.measurable.comp hE_m).const_mul ν⁻¹).mul hbd_m
  constructor
  · have heq : y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t = fun x =>
        y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x +
          nonlinExpU ν ρ χ F T (y.state t) x +
          (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x) -
          (y.state t).mu ν * (y.state t).cutVu ν ρ χ F x +
          (y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x +
          (y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaU ν (y.β t) x -
          ν * (((y.state t).lam ρ) ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x +
            2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x) -
          (1 - χ ((y.state t).lam ρ * x)) * (y.cVelOn ν (Icc s₀ S) t * refFaU ν (y.β t) x +
            2 * (y.state t).mu ν * (y.state t).b * refF0U ν (y.β t) x +
            (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x)) :=
      funext fun x => ChartTraj.sourceGU_u'_eq_nonlinExpU ν ρ χ F T y (Icc s₀ S) t x
    rw [heq]
    exact (((((((hdilVu_m.const_mul _).add hneU_m).add ((hf_m.sub hSdU_m).const_mul _)).sub (hVu_m.const_mul _)).add
      (hFaDotU_m.const_mul _)).add (hFaU_m.const_mul _)).sub
      ((((hχ''_m.const_mul _).mul hZu_m).add ((hχ'_m.const_mul _).mul hdZu_m)).const_mul _)).sub
      ((hχ_m.const_sub 1).mul (((hFaU_m.const_mul _).add (hf_m.const_mul _)).add ((hf_m.sub hSdU_m).const_mul _)))
  · have heq : y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t = fun x =>
        y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x +
          nonlinExpV ν ρ χ F T (y.state t) x +
          (y.state t).eps ν ρ * (y.state t).yh ν x - (y.state t).speedE ν ρ * refSdotV ν (y.β t) x +
          (y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x +
          (y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaV ν (y.β t) x -
          (((y.state t).lam ρ) ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ T x +
            2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x) -
          (1 - χ ((y.state t).lam ρ * x)) * (y.cVelOn ν (Icc s₀ S) t * refFaV ν (y.β t) x +
            (y.state t).eps ν ρ * (y.state t).yh ν x - (y.state t).speedE ν ρ * refSdotV ν (y.β t) x) :=
      funext fun x => ChartTraj.sourceGU_v'_eq_nonlinExpV ν ρ χ F T y (Icc s₀ S) t x
    rw [heq]
    exact (((((((hdilVv_m.const_mul _).add hneV_m).add (hyh_m.const_mul _)).sub (hSdV_m.const_mul _)).add
      (hFaDotV_m.const_mul _)).add (hFaV_m.const_mul _)).sub
      (((hχ''_m.const_mul _).mul hZv_m).add ((hχ'_m.const_mul _).mul hdZv_m))).sub
      ((hχ_m.const_sub 1).mul (((hFaV_m.const_mul _).add (hyh_m.const_mul _)).sub (hSdV_m.const_mul _)))

set_option maxHeartbeats 800000 in
private lemma sourceGU_env_helper {ν : ℝ} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ S τ' Mb Mprof : ℝ}
    (hν0 : 0 < ν) (hρ0 : (0 : ℝ) < ρ) (hχ : IsPhysCutoff C.R χ)
    (hCtx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S)
    (hne : (Icc s₀ S).Nonempty)
    (hτ_le_τ' : ∀ t ∈ Icc s₀ S, y.τ t ∈ Icc 0 τ')
    (hdF_cont : ContinuousOn (fun p : ℝ × ℝ => dSpace F p.1 p.2) (Icc 0 τ' ×ˢ univ))
    (hdT_cont : ContinuousOn (fun p : ℝ × ℝ => dSpace T p.1 p.2) (Icc 0 τ' ×ˢ univ))
    (hMb0 : 0 ≤ Mb)
    (hMb : ∀ τ ∈ Icc 0 τ', ∀ X : ℝ, |F τ X| ≤ Mb ∧ |T τ X| ≤ Mb)
    (hMprof0 : 0 ≤ Mprof)
    (hMprof_t : ∀ t ∈ Icc s₀ S, ∀ x ≥ 0,
      |profF ν (y.β t) x| + |profW ν (y.β t) x| + |profF' ν (y.β t) x| + |profW' ν (y.β t) x| +
        |refFaU ν (y.β t) x| + |refFaV ν (y.β t) x| + |refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x| +
        |refFaDotU ν (y.β t) x| + |refFaDotV ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4)
    (hc_lam : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ S))
    (hc_B : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ S))
    (hc_q : ContinuousOn (fun t => (y.state t).q) (Icc s₀ S))
    (hc_b : ContinuousOn (fun t => (y.state t).b) (Icc s₀ S))
    (hc_Wh : ContinuousOn (fun t => (y.state t).Wh) (Icc s₀ S))
    (hc_Θ : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc s₀ S))
    (hc_e : ContinuousOn (fun t => (y.state t).speedE ν ρ) (Icc s₀ S))
    (hc_ε : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S))
    (hc_c : ContinuousOn (fun t => y.cVelOn ν (Icc s₀ S) t) (Icc s₀ S))
    (hc_μ : ContinuousOn (fun t => (y.state t).mu ν) (Icc s₀ S))
    (hd_rawZ : ∀ t ∈ Icc s₀ S, ∀ x : ℝ,
      deriv ((y.state t).rawZu ν ρ F) x =
        (y.state t).q * ν * (y.state t).lam ρ * dSpace F (y.τ t) ((y.state t).lam ρ * x) - profF' ν (y.β t) x ∧
      deriv ((y.state t).rawZv ν ρ T) x =
        (y.state t).q * (y.state t).lam ρ * dSpace T (y.τ t) ((y.state t).lam ρ * x) - profW' ν (y.β t) x)
    (hd_cutV : ∀ t ∈ Icc s₀ S, ∀ x : ℝ,
      dilOp ((y.state t).cutVu ν ρ χ F) x =
        -(x * ((y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x +
          χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x)) ∧
      dilOp ((y.state t).cutVv ν ρ χ T) x =
        -(x * ((y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ T x +
          χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x))) :
    ∃ M : ℝ, ∀ t ∈ Icc s₀ S, ∀ x ≥ 0,
      |y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x| + |y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x| ≤
        M * (1 + x) ^ 4 := by
  have hχ_c2 : ContDiff ℝ 2 χ := hχ.1.of_le (by simp)
  have hχ'_cont : Continuous (deriv χ) := hχ.1.continuous_deriv (by simp)
  have hχ''_cont : Continuous (deriv (deriv χ)) :=
    (((contDiff_succ_iff_deriv (n := 1)).mp hχ_c2).2.2).continuous_deriv le_rfl
  have hbd_t : ∀ f : ℝ → ℝ, ContinuousOn f (Icc s₀ S) →
      ∃ K ≥ 0, ∀ t ∈ Icc s₀ S, |f t| ≤ K := fun f hf => by
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn hne hf.abs
    exact ⟨max |f t₀| 0, le_max_right _ _, fun t ht => le_trans (ht₀ ht) (le_max_left _ _)⟩
  obtain ⟨t_lmin, ht_lmin, hlam_min⟩ := isCompact_Icc.exists_isMinOn hne hc_lam
  obtain ⟨t_Bmin, ht_Bmin, hB_min⟩ := isCompact_Icc.exists_isMinOn hne hc_B
  set lamMin : ℝ := (y.state t_lmin).lam ρ
  set Bmin : ℝ := (y.state t_Bmin).B ρ
  have hlamMin0 : 0 < lamMin := Real.exp_pos _
  have hB_pos : ∀ t ∈ Icc s₀ S, 0 < (y.state t).B ρ := fun t ht =>
    Real.rpow_pos_of_pos (div_pos (lt_trans zero_lt_one (hCtx.β_gt_one t ht)) (mul_pos hρ0 (hCtx.K_pos t ht))) _
  have hBmin0 : 0 < Bmin := hB_pos t_Bmin ht_Bmin
  obtain ⟨Mlam, hMlam0, hMlam⟩ := hbd_t _ hc_lam
  obtain ⟨MB, hMB0, hMB⟩ := hbd_t _ hc_B
  obtain ⟨Mq, hMq0, hMq⟩ := hbd_t _ hc_q
  obtain ⟨Mb_sc, hMb_sc0, hMb_sc⟩ := hbd_t _ hc_b
  obtain ⟨MWh, hMWh0, hMWh⟩ := hbd_t _ hc_Wh
  obtain ⟨MΘ, hMΘ0, hMΘ⟩ := hbd_t _ hc_Θ
  obtain ⟨Me, hMe0, hMe⟩ := hbd_t _ hc_e
  obtain ⟨Mε, hMε0, hMε⟩ := hbd_t _ hc_ε
  obtain ⟨Mc, hMc0, hMc⟩ := hbd_t _ hc_c
  obtain ⟨Mμ, hMμ0, hMμ⟩ := hbd_t _ hc_μ
  obtain ⟨Mh'_b, hMh'_b0, hMh'_b⟩ := hbd_t _ hCtx.continuousOn_hDeriv
  set XM : ℝ := 2 * C.R / lamMin + 1
  have hXM0 : 0 < XM := by have := C.hR_pos; positivity
  have hK_cpt : IsCompact (Icc s₀ S ×ˢ Icc 0 XM) := isCompact_Icc.prod isCompact_Icc
  have hK_ne : (Icc s₀ S ×ˢ Icc 0 XM).Nonempty := ⟨(s₀, 0), ⟨le_rfl, hCtx.s₀_lt_s₁.le⟩, ⟨le_rfl, hXM0.le⟩⟩
  have hbd_on : ∀ f : ℝ × ℝ → ℝ, ContinuousOn f (Icc s₀ S ×ˢ Icc 0 XM) →
      ∃ K ≥ 0, ∀ t ∈ Icc s₀ S, ∀ x ∈ Icc 0 XM, |f (t, x)| ≤ K := fun f hf => by
    obtain ⟨p, _, hp⟩ := hK_cpt.exists_isMaxOn hK_ne hf.abs
    exact ⟨max |f p| 0, le_max_right _ _, fun t ht x hx => le_trans (hp ⟨ht, hx⟩) (le_max_left _ _)⟩
  have hmap_τX : ContinuousOn (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2)) (Icc s₀ S ×ˢ Icc 0 XM) :=
    (hCtx.cont_τ.comp (continuousOn_fst (s := Icc s₀ S ×ˢ Icc 0 XM)) (fun p hp => hp.1)).prodMk
      ((hc_lam.comp (continuousOn_fst (s := Icc s₀ S ×ˢ Icc 0 XM)) (fun p hp => hp.1)).mul continuousOn_snd)
  have hmap_in : MapsTo (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2))
      (Icc s₀ S ×ˢ Icc 0 XM) (Icc 0 τ' ×ˢ univ) := fun p hp => ⟨hτ_le_τ' p.1 hp.1, mem_univ _⟩
  obtain ⟨MdF, hMdF0, hMdF⟩ := hbd_on _ (hdF_cont.comp hmap_τX hmap_in)
  obtain ⟨MdT, hMdT0, hMdT⟩ := hbd_on _ (hdT_cont.comp hmap_τX hmap_in)
  have hlamX_cont : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).lam ρ * p.2) (Icc s₀ S ×ˢ Icc 0 XM) :=
    (hc_lam.comp (continuousOn_fst (s := Icc s₀ S ×ˢ Icc 0 XM)) (fun p hp => hp.1)).mul continuousOn_snd
  obtain ⟨Mχ1, hMχ10, hMχ1⟩ := hbd_on _ (hχ'_cont.comp_continuousOn hlamX_cont)
  obtain ⟨Mχ2, hMχ20, hMχ2⟩ := hbd_on _ (hχ''_cont.comp_continuousOn hlamX_cont)
  -- Uniform constants on `Icc 0 XM`
  set P4 : ℝ := Mprof * (1 + XM) ^ 4
  have hP40 : 0 ≤ P4 := by positivity
  set MZu : ℝ := Mq * ν * Mb + P4
  set MZv : ℝ := Mq * (Mb + MΘ) + P4 + MWh
  set MdZu : ℝ := Mq * ν * Mlam * MdF + P4
  set MdZv : ℝ := Mq * Mlam * MdT + P4
  set MdilVu : ℝ := XM * (Mlam * Mχ1 * MZu + MdZu)
  set MdilVv : ℝ := XM * (Mlam * Mχ1 * MZv + MdZv)
  set MQB : ℝ := MB * ((1 + (P4 + MWh + MZv) / ((ρ : ℝ) * Bmin)) ^ ρ + 1) + (P4 + MWh + MZv)
  set Mnl : ℝ := Real.exp P4 * ((P4 + MZu) * Real.exp (MZv + MQB) + P4 + MZu + P4 * MZv)
  set MnearU : ℝ := Mc * MdilVu + Mnl + Me * (2 * P4) + Mμ * MZu + Mb_sc * Me * P4 +
    Mb_sc * (2 * Mh'_b + Mε) * P4 + ν * (Mlam ^ 2 * Mχ2 * MZu + 2 * Mlam * Mχ1 * MdZu) +
    (Mc * P4 + 2 * Mμ * Mb_sc * P4 + Me * (2 * P4))
  set MnearV : ℝ := Mc * MdilVv + ν⁻¹ * Mnl + Mε * (P4 + MWh) + Me * P4 + Mb_sc * Me * P4 +
    Mb_sc * (2 * Mh'_b + Mε) * P4 + (Mlam ^ 2 * Mχ2 * MZv + 2 * Mlam * Mχ1 * MdZv) +
    (Mc * P4 + Mε * (P4 + MWh) + Me * P4)
  set Mfar : ℝ := (Mb_sc * Me + Mb_sc * (2 * Mh'_b + Mε) + Mc + 2 * Mμ * Mb_sc) * Mprof +
    (Mb_sc * Me + Mb_sc * (2 * Mh'_b + Mε) + Mc) * Mprof
  refine ⟨max (MnearU + MnearV) Mfar, fun t ht x hx => ?_⟩
  have h1x : 1 ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith)
  have hpr := hMprof_t t ht x hx
  have hpr_each : |profF ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 ∧
      |profW ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 ∧
      |profF' ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 ∧
      |profW' ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 ∧
      |refFaU ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 ∧
      |refFaV ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 ∧
      |refSdotU ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 ∧
      |refSdotV ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 ∧
      |refFaDotU ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 ∧
      |refFaDotV ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x),
        abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x),
        abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x),
        abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x),
        abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
  have hsu := ChartTraj.sourceGU_u'_eq_nonlinExpU ν ρ χ F T y (Icc s₀ S) t x
  have hsv := ChartTraj.sourceGU_v'_eq_nonlinExpV ν ρ χ F T y (Icc s₀ S) t x
  by_cases hxle : x ≤ XM
  · -- Near region `x ∈ Icc 0 XM`
    have h1x_le : (1 + x) ^ 4 ≤ (1 + XM) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have hp4 : ∀ v : ℝ, |v| ≤ Mprof * (1 + x) ^ 4 → |v| ≤ P4 := fun v hv =>
      hv.trans (mul_le_mul_of_nonneg_left h1x_le hMprof0)
    have hFT := hMb (y.τ t) (hτ_le_τ' t ht) ((y.state t).lam ρ * x)
    have hχ01 := hχ.2.2.1 ((y.state t).lam ρ * x)
    have hχ1 : |χ ((y.state t).lam ρ * x)| ≤ 1 := by rw [abs_of_nonneg hχ01.1]; exact hχ01.2
    have h1mχ1 : |1 - χ ((y.state t).lam ρ * x)| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hZu : |(y.state t).rawZu ν ρ F x| ≤ MZu := by
      change |(y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x) - profF ν (y.β t) x| ≤ Mq * ν * Mb + P4
      have h1 : |(y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x) - profF ν (y.β t) x| ≤
          |(y.state t).q| * |ν| * |F (y.τ t) ((y.state t).lam ρ * x)| + |profF ν (y.β t) x| := by
        have := abs_sub ((y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x)) (profF ν (y.β t) x)
        rw [abs_mul, abs_mul] at this; exact this
      rw [abs_of_pos hν0] at h1
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_right (hMq t ht) hν0.le) hFT.1 (abs_nonneg _) (by positivity)
      linarith [hp4 _ hpr_each.1]
    have hZv : |(y.state t).rawZv ν ρ T x| ≤ MZv := by
      change |(y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) - profW ν (y.β t) x + (y.state t).Wh| ≤ Mq * (Mb + MΘ) + P4 + MWh
      have h1 : |(y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) - profW ν (y.β t) x + (y.state t).Wh| ≤
          |(y.state t).q| * |T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ| + |profW ν (y.β t) x| + |(y.state t).Wh| := by
        have s1 := abs_add_le ((y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) - profW ν (y.β t) x) (y.state t).Wh
        have s2 := abs_sub ((y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ)) (profW ν (y.β t) x)
        rw [abs_mul] at s2; linarith
      have h2 : |(y.state t).q| * |T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ| ≤ Mq * (Mb + MΘ) :=
        mul_le_mul (hMq t ht) ((abs_sub _ _).trans (add_le_add hFT.2 (hMΘ t ht))) (abs_nonneg _) hMq0
      linarith [hp4 _ hpr_each.2.1, hMWh t ht]
    have hdZu : |deriv ((y.state t).rawZu ν ρ F) x| ≤ MdZu := by
      rw [(hd_rawZ t ht x).1]
      have h1 := abs_sub ((y.state t).q * ν * (y.state t).lam ρ * dSpace F (y.τ t) ((y.state t).lam ρ * x))
        (profF' ν (y.β t) x)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hν0] at h1
      have h2 : |(y.state t).q| * ν * |(y.state t).lam ρ| * |dSpace F (y.τ t) ((y.state t).lam ρ * x)| ≤
          Mq * ν * Mlam * MdF :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (hMq t ht) hν0.le) (hMlam t ht) (abs_nonneg _) (by positivity))
          (hMdF t ht x ⟨hx, hxle⟩) (abs_nonneg _) (by positivity)
      change _ ≤ Mq * ν * Mlam * MdF + P4; linarith [hp4 _ hpr_each.2.2.1]
    have hdZv : |deriv ((y.state t).rawZv ν ρ T) x| ≤ MdZv := by
      rw [(hd_rawZ t ht x).2]
      have h1 := abs_sub ((y.state t).q * (y.state t).lam ρ * dSpace T (y.τ t) ((y.state t).lam ρ * x))
        (profW' ν (y.β t) x)
      rw [abs_mul, abs_mul] at h1
      have h2 : |(y.state t).q| * |(y.state t).lam ρ| * |dSpace T (y.τ t) ((y.state t).lam ρ * x)| ≤
          Mq * Mlam * MdT :=
        mul_le_mul (mul_le_mul (hMq t ht) (hMlam t ht) (abs_nonneg _) hMq0)
          (hMdT t ht x ⟨hx, hxle⟩) (abs_nonneg _) (by positivity)
      change _ ≤ Mq * Mlam * MdT + P4; linarith [hp4 _ hpr_each.2.2.2.1]
    have hdilVu : |dilOp ((y.state t).cutVu ν ρ χ F) x| ≤ MdilVu := by
      rw [(hd_cutV t ht x).1, abs_neg, abs_mul, abs_of_nonneg hx]
      have ha1 : |(y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x| ≤ Mlam * Mχ1 * MZu := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hMlam t ht) (hMχ1 t ht x ⟨hx, hxle⟩) (abs_nonneg _) hMlam0) hZu (abs_nonneg _) (by positivity)
      have ha2 : |χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x| ≤ MdZu := by
        rw [abs_mul]; exact (mul_le_mul hχ1 hdZu (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      exact mul_le_mul hxle ((abs_add_le _ _).trans (add_le_add ha1 ha2)) (abs_nonneg _) hXM0.le
    have hdilVv : |dilOp ((y.state t).cutVv ν ρ χ T) x| ≤ MdilVv := by
      rw [(hd_cutV t ht x).2, abs_neg, abs_mul, abs_of_nonneg hx]
      have ha1 : |(y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ T x| ≤ Mlam * Mχ1 * MZv := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hMlam t ht) (hMχ1 t ht x ⟨hx, hxle⟩) (abs_nonneg _) hMlam0) hZv (abs_nonneg _) (by positivity)
      have ha2 : |χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x| ≤ MdZv := by
        rw [abs_mul]; exact (mul_le_mul hχ1 hdZv (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      exact mul_le_mul hxle ((abs_add_le _ _).trans (add_le_add ha1 ha2)) (abs_nonneg _) hXM0.le
    have hyh_bd : |(y.state t).yh ν x| ≤ P4 + MWh := by
      unfold ChartState.yh
      exact (abs_sub _ _).trans (add_le_add (hp4 _ hpr_each.2.1) (hMWh t ht))
    have hQB_bd : |lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)| ≤ MQB := by
      unfold lawQB
      set z := (y.state t).yh ν x + (y.state t).rawZv ν ρ T x
      have hz : |z| ≤ P4 + MWh + MZv := (abs_add_le _ _).trans (add_le_add hyh_bd hZv)
      have hBpos : 0 < (y.state t).B ρ := hB_pos t ht
      have hBge : Bmin ≤ (y.state t).B ρ := hB_min ht
      have hdiv : |z / ((ρ : ℝ) * (y.state t).B ρ)| ≤ (P4 + MWh + MZv) / ((ρ : ℝ) * Bmin) := by
        rw [abs_div, abs_of_pos (mul_pos hρ0 hBpos)]
        exact div_le_div₀ (by positivity) hz (mul_pos hρ0 hBmin0) (mul_le_mul_of_nonneg_left hBge hρ0.le)
      have hpow : |(1 + z / ((ρ : ℝ) * (y.state t).B ρ)) ^ ρ - 1| ≤
          (1 + (P4 + MWh + MZv) / ((ρ : ℝ) * Bmin)) ^ ρ + 1 := by
        have h1 : |1 + z / ((ρ : ℝ) * (y.state t).B ρ)| ≤ 1 + (P4 + MWh + MZv) / ((ρ : ℝ) * Bmin) :=
          (abs_add_le _ _).trans (by rw [abs_one]; linarith)
        exact (abs_sub _ _).trans (by rw [abs_pow, abs_one]; exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) h1 ρ) le_rfl)
      exact (abs_sub _ _).trans (add_le_add (by rw [abs_mul]; exact mul_le_mul (hMB t ht) hpow (abs_nonneg _) hMB0) hz)
    have hne_bd : |nonlinExpU ν ρ χ F T (y.state t) x| ≤ Mnl ∧
        |nonlinExpV ν ρ χ F T (y.state t) x| ≤ ν⁻¹ * Mnl := by
      have hE_le : profEvalE ν (y.β t) x ≤ Real.exp P4 :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (hp4 _ hpr_each.2.1))
      have hsqrt : √(profEvalE ν (y.β t) x) * √(profEvalE ν (y.β t) x) = profEvalE ν (y.β t) x :=
        Real.mul_self_sqrt (Real.exp_pos _).le
      have hexp_le : Real.exp ((y.state t).rawZv ν ρ T x +
          lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) ≤ Real.exp (MZv + MQB) := by
        have ha1 := le_abs_self ((y.state t).rawZv ν ρ T x)
        have ha2 := le_abs_self (lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x))
        exact Real.exp_le_exp.mpr (by linarith)
      have hbr : |(profF ν (y.β t) x + (y.state t).rawZu ν ρ F x) *
          Real.exp ((y.state t).rawZv ν ρ T x + lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) -
          profF ν (y.β t) x - (y.state t).rawZu ν ρ F x - profF ν (y.β t) x * (y.state t).rawZv ν ρ T x| ≤
          (P4 + MZu) * Real.exp (MZv + MQB) + P4 + MZu + P4 * MZv := by
        have t1 := abs_sub ((profF ν (y.β t) x + (y.state t).rawZu ν ρ F x) *
          Real.exp ((y.state t).rawZv ν ρ T x + lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) -
          profF ν (y.β t) x - (y.state t).rawZu ν ρ F x) (profF ν (y.β t) x * (y.state t).rawZv ν ρ T x)
        have t2 := abs_sub ((profF ν (y.β t) x + (y.state t).rawZu ν ρ F x) *
          Real.exp ((y.state t).rawZv ν ρ T x + lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) -
          profF ν (y.β t) x) ((y.state t).rawZu ν ρ F x)
        have t3 := abs_sub ((profF ν (y.β t) x + (y.state t).rawZu ν ρ F x) *
          Real.exp ((y.state t).rawZv ν ρ T x + lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)))
          (profF ν (y.β t) x)
        rw [abs_mul, abs_of_pos (Real.exp_pos _)] at t3
        rw [abs_mul] at t1
        have h1 := mul_le_mul ((abs_add_le _ _).trans (add_le_add (hp4 _ hpr_each.1) hZu)) hexp_le
          (Real.exp_pos _).le (by positivity)
        have h2 := mul_le_mul (hp4 _ hpr_each.1) hZv (abs_nonneg _) hP40
        linarith [hp4 _ hpr_each.1]
      have hcore : |√(profEvalE ν (y.β t) x) * burnDensity ν ρ χ F T (y.state t) x| ≤ Mnl := by
        set E := profEvalE ν (y.β t) x
        set br := (profF ν (y.β t) x + (y.state t).rawZu ν ρ F x) *
              Real.exp ((y.state t).rawZv ν ρ T x + lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) -
              profF ν (y.β t) x - (y.state t).rawZu ν ρ F x - profF ν (y.β t) x * (y.state t).rawZv ν ρ T x
        have heq : √E * burnDensity ν ρ χ F T (y.state t) x = χ ((y.state t).lam ρ * x) * E * br := by
          change √E * (χ ((y.state t).lam ρ * x) * √E * br) = χ ((y.state t).lam ρ * x) * E * br
          linear_combination χ ((y.state t).lam ρ * x) * br * hsqrt
        have hE0 : 0 < E := Real.exp_pos _
        rw [heq, abs_mul, abs_mul, abs_of_pos hE0]
        exact mul_le_mul ((mul_le_mul hχ1 hE_le hE0.le zero_le_one).trans (by rw [one_mul]))
          hbr (abs_nonneg _) (Real.exp_pos _).le
      refine ⟨by unfold nonlinExpU; rw [abs_neg]; exact hcore, ?_⟩
      change |(ν⁻¹ * √(profEvalE ν (y.β t) x)) * burnDensity ν ρ χ F T (y.state t) x| ≤ ν⁻¹ * Mnl
      rw [mul_assoc, abs_mul, abs_of_pos (inv_pos.mpr hν0)]
      exact mul_le_mul_of_nonneg_left hcore (inv_nonneg.mpr hν0.le)
    have hVu : |(y.state t).cutVu ν ρ χ F x| ≤ MZu := by
      unfold ChartState.cutVu; rw [abs_mul]
      exact (mul_le_mul hχ1 hZu (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hU_bd : |y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x| ≤ MnearU := by
      rw [hsu]
      have htri : ∀ a1 a2 a3 a4 a5 a6 a7 a8 : ℝ,
          |a1 + a2 + a3 - a4 + a5 + a6 - a7 - a8| ≤
            |a1| + |a2| + |a3| + |a4| + |a5| + |a6| + |a7| + |a8| := fun a1 a2 a3 a4 a5 a6 a7 a8 => by
        have := abs_sub (a1 + a2 + a3 - a4 + a5 + a6 - a7) a8
        have := abs_sub (a1 + a2 + a3 - a4 + a5 + a6) a7
        have := abs_add_le (a1 + a2 + a3 - a4 + a5) a6
        have := abs_add_le (a1 + a2 + a3 - a4) a5
        have := abs_sub (a1 + a2 + a3) a4
        have := abs_add_le (a1 + a2) a3
        have := abs_add_le a1 a2
        linarith
      refine (htri _ _ _ _ _ _ _ _).trans ?_
      have b1 : |y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x| ≤ Mc * MdilVu := by
        rw [abs_mul]; exact mul_le_mul (hMc t ht) hdilVu (abs_nonneg _) hMc0
      have b3 : |(y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x)| ≤ Me * (2 * P4) := by
        unfold refF0U
        rw [abs_mul]; exact mul_le_mul (hMe t ht) ((abs_sub _ _).trans (by linarith [hp4 _ hpr_each.1, hp4 _ hpr_each.2.2.2.2.2.2.1])) (abs_nonneg _) hMe0
      have b4 : |(y.state t).mu ν * (y.state t).cutVu ν ρ χ F x| ≤ Mμ * MZu := by
        rw [abs_mul]; exact mul_le_mul (hMμ t ht) hVu (abs_nonneg _) hMμ0
      have b5 : |(y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x| ≤ Mb_sc * Me * P4 := by
        rw [abs_mul, abs_mul]; exact mul_le_mul (mul_le_mul (hMb_sc t ht) (hMe t ht) (abs_nonneg _) hMb_sc0) (hp4 _ hpr_each.2.2.2.2.2.2.2.2.1) (abs_nonneg _) (by positivity)
      have b6 : |(y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaU ν (y.β t) x| ≤
          Mb_sc * (2 * Mh'_b + Mε) * P4 := by
        rw [abs_mul, abs_mul]
        have h2 : |2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ| ≤ 2 * Mh'_b + Mε := by
          have := abs_sub (2 * derivWithin y.h (Icc s₀ S) t) ((y.state t).eps ν ρ)
          rw [abs_mul, abs_two] at this; linarith [hMh'_b t ht, hMε t ht]
        exact mul_le_mul (mul_le_mul (hMb_sc t ht) h2 (abs_nonneg _) hMb_sc0) (hp4 _ hpr_each.2.2.2.2.1) (abs_nonneg _) (by positivity)
      have b7 : |ν * (((y.state t).lam ρ) ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x +
          2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x)| ≤
          ν * (Mlam ^ 2 * Mχ2 * MZu + 2 * Mlam * Mχ1 * MdZu) := by
        rw [abs_mul, abs_of_pos hν0]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hν0.le
        · rw [abs_mul, abs_mul, abs_pow]
          exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hMlam t ht) 2) (hMχ2 t ht x ⟨hx, hxle⟩) (abs_nonneg _) (by positivity)) hZu (abs_nonneg _) (by positivity)
        · rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hMlam t ht) two_pos.le) (hMχ1 t ht x ⟨hx, hxle⟩) (abs_nonneg _) (by positivity)) hdZu (abs_nonneg _) (by positivity)
      have b8 : |(1 - χ ((y.state t).lam ρ * x)) * (y.cVelOn ν (Icc s₀ S) t * refFaU ν (y.β t) x +
          2 * (y.state t).mu ν * (y.state t).b * refF0U ν (y.β t) x +
          (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x))| ≤
          Mc * P4 + 2 * Mμ * Mb_sc * P4 + Me * (2 * P4) := by
        rw [abs_mul]
        refine (mul_le_mul h1mχ1 ?_ (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
        have s2 : |y.cVelOn ν (Icc s₀ S) t * refFaU ν (y.β t) x| ≤ Mc * P4 := by
          rw [abs_mul]; exact mul_le_mul (hMc t ht) (hp4 _ hpr_each.2.2.2.2.1) (abs_nonneg _) hMc0
        have s3 : |2 * (y.state t).mu ν * (y.state t).b * refF0U ν (y.β t) x| ≤ 2 * Mμ * Mb_sc * P4 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hMμ t ht) two_pos.le) (hMb_sc t ht) (abs_nonneg _) (by positivity)) (hp4 _ hpr_each.1) (abs_nonneg _) (by positivity)
        exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add s2 s3)) b3)
      linarith [hne_bd.1]
    have hV_bd : |y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x| ≤ MnearV := by
      rw [hsv]
      have htri : ∀ a1 a2 a3 a4 a5 a6 a7 a8 : ℝ,
          |a1 + a2 + a3 - a4 + a5 + a6 - a7 - a8| ≤
            |a1| + |a2| + |a3| + |a4| + |a5| + |a6| + |a7| + |a8| := fun a1 a2 a3 a4 a5 a6 a7 a8 => by
        have := abs_sub (a1 + a2 + a3 - a4 + a5 + a6 - a7) a8
        have := abs_sub (a1 + a2 + a3 - a4 + a5 + a6) a7
        have := abs_add_le (a1 + a2 + a3 - a4 + a5) a6
        have := abs_add_le (a1 + a2 + a3 - a4) a5
        have := abs_sub (a1 + a2 + a3) a4
        have := abs_add_le (a1 + a2) a3
        have := abs_add_le a1 a2
        linarith
      refine (htri _ _ _ _ _ _ _ _).trans ?_
      have b1 : |y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x| ≤ Mc * MdilVv := by
        rw [abs_mul]; exact mul_le_mul (hMc t ht) hdilVv (abs_nonneg _) hMc0
      have b3 : |(y.state t).eps ν ρ * (y.state t).yh ν x| ≤ Mε * (P4 + MWh) := by
        rw [abs_mul]; exact mul_le_mul (hMε t ht) hyh_bd (abs_nonneg _) hMε0
      have b4 : |(y.state t).speedE ν ρ * refSdotV ν (y.β t) x| ≤ Me * P4 := by
        rw [abs_mul]; exact mul_le_mul (hMe t ht) (hp4 _ hpr_each.2.2.2.2.2.2.2.1) (abs_nonneg _) hMe0
      have b5 : |(y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x| ≤ Mb_sc * Me * P4 := by
        rw [abs_mul, abs_mul]; exact mul_le_mul (mul_le_mul (hMb_sc t ht) (hMe t ht) (abs_nonneg _) hMb_sc0) (hp4 _ hpr_each.2.2.2.2.2.2.2.2.2) (abs_nonneg _) (by positivity)
      have b6 : |(y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaV ν (y.β t) x| ≤
          Mb_sc * (2 * Mh'_b + Mε) * P4 := by
        rw [abs_mul, abs_mul]
        have h2 : |2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ| ≤ 2 * Mh'_b + Mε := by
          have := abs_sub (2 * derivWithin y.h (Icc s₀ S) t) ((y.state t).eps ν ρ)
          rw [abs_mul, abs_two] at this; linarith [hMh'_b t ht, hMε t ht]
        exact mul_le_mul (mul_le_mul (hMb_sc t ht) h2 (abs_nonneg _) hMb_sc0) (hp4 _ hpr_each.2.2.2.2.2.1) (abs_nonneg _) (by positivity)
      have b7 : |((y.state t).lam ρ) ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ T x +
          2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x| ≤
          Mlam ^ 2 * Mχ2 * MZv + 2 * Mlam * Mχ1 * MdZv := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_pow]
          exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hMlam t ht) 2) (hMχ2 t ht x ⟨hx, hxle⟩) (abs_nonneg _) (by positivity)) hZv (abs_nonneg _) (by positivity)
        · rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hMlam t ht) two_pos.le) (hMχ1 t ht x ⟨hx, hxle⟩) (abs_nonneg _) (by positivity)) hdZv (abs_nonneg _) (by positivity)
      have b8 : |(1 - χ ((y.state t).lam ρ * x)) * (y.cVelOn ν (Icc s₀ S) t * refFaV ν (y.β t) x +
          (y.state t).eps ν ρ * (y.state t).yh ν x - (y.state t).speedE ν ρ * refSdotV ν (y.β t) x)| ≤
          Mc * P4 + Mε * (P4 + MWh) + Me * P4 := by
        rw [abs_mul]
        refine (mul_le_mul h1mχ1 ?_ (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
        have s2 : |y.cVelOn ν (Icc s₀ S) t * refFaV ν (y.β t) x| ≤ Mc * P4 := by
          rw [abs_mul]; exact mul_le_mul (hMc t ht) (hp4 _ hpr_each.2.2.2.2.2.1) (abs_nonneg _) hMc0
        exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add s2 b3)) b4)
      linarith [hne_bd.2]
    have hnn : 0 ≤ MnearU + MnearV := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) (add_le_add hU_bd hV_bd)
    exact (add_le_add hU_bd hV_bd).trans
      ((le_mul_of_one_le_right hnn h1x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · -- Far region `x > XM`: `lam * x > 2 * C.R`, so `χ = χ' = χ'' = 0`!
    have hxgt : XM < x := not_le.mp hxle
    have hlam_ge : lamMin ≤ (y.state t).lam ρ := hlam_min ht
    have hgt2R : 2 * C.R < (y.state t).lam ρ * x := by
      have h1 : 2 * C.R < lamMin * XM := by
        have : lamMin * XM = 2 * C.R + lamMin := by simp only [XM]; field_simp [hlamMin0.ne']
        linarith
      exact h1.trans_le (mul_le_mul hlam_ge hxgt.le hXM0.le (Real.exp_pos _).le)
    have hχ0 : χ ((y.state t).lam ρ * x) = 0 := hχ.2.2.2.2 _ (by rw [abs_of_pos (by linarith [C.hR_pos])]; exact hgt2R.le)
    have hχ_ev : χ =ᶠ[𝓝 ((y.state t).lam ρ * x)] (fun _ => (0 : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt2R] with z hz
      have hz' : 2 * C.R < z := hz
      exact hχ.2.2.2.2 z (by rw [abs_of_pos (by linarith [C.hR_pos])]; exact hz'.le)
    have hχ'0 : deriv χ ((y.state t).lam ρ * x) = 0 := by
      rw [hχ_ev.deriv_eq]; exact deriv_const _ _
    have hχ'_ev : deriv χ =ᶠ[𝓝 ((y.state t).lam ρ * x)] (fun _ => (0 : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt2R] with z hz
      have hz' : 2 * C.R < z := hz
      have hev : χ =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hz'] with w hw
        have hw' : 2 * C.R < w := hw
        exact hχ.2.2.2.2 w (by rw [abs_of_pos (by linarith [C.hR_pos])]; exact hw'.le)
      rw [hev.deriv_eq]; exact deriv_const _ _
    have hχ''0 : deriv (deriv χ) ((y.state t).lam ρ * x) = 0 := by
      rw [hχ'_ev.deriv_eq]; exact deriv_const _ _
    have hdilVu0 : dilOp ((y.state t).cutVu ν ρ χ F) x = 0 := by
      rw [(hd_cutV t ht x).1, hχ0, hχ'0]; ring
    have hdilVv0 : dilOp ((y.state t).cutVv ν ρ χ T) x = 0 := by
      rw [(hd_cutV t ht x).2, hχ0, hχ'0]; ring
    have hVu0 : (y.state t).cutVu ν ρ χ F x = 0 := by unfold ChartState.cutVu; rw [hχ0, zero_mul]
    have hneU0 : nonlinExpU ν ρ χ F T (y.state t) x = 0 := by unfold nonlinExpU burnDensity; rw [hχ0]; ring
    have hneV0 : nonlinExpV ν ρ χ F T (y.state t) x = 0 := by unfold nonlinExpV burnDensity; rw [hχ0]; ring
    have hsu_far : y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x =
        (y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x +
        (y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaU ν (y.β t) x -
        y.cVelOn ν (Icc s₀ S) t * refFaU ν (y.β t) x -
        2 * (y.state t).mu ν * (y.state t).b * refF0U ν (y.β t) x := by
      rw [hsu, hdilVu0, hneU0, hVu0, hχ0, hχ'0, hχ''0]; ring
    have hsv_far : y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x =
        (y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x +
        (y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaV ν (y.β t) x -
        y.cVelOn ν (Icc s₀ S) t * refFaV ν (y.β t) x := by
      rw [hsv, hdilVv0, hneV0, hχ0, hχ'0, hχ''0]; ring
    have h2he : |2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ| ≤ 2 * Mh'_b + Mε := by
      have := abs_sub (2 * derivWithin y.h (Icc s₀ S) t) ((y.state t).eps ν ρ)
      rw [abs_mul, abs_two] at this; linarith [hMh'_b t ht, hMε t ht]
    have hU_far : |y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x| ≤
        (Mb_sc * Me + Mb_sc * (2 * Mh'_b + Mε) + Mc + 2 * Mμ * Mb_sc) * (Mprof * (1 + x) ^ 4) := by
      rw [hsu_far]
      have htri4 : ∀ a1 a2 a3 a4 : ℝ, |a1 + a2 - a3 - a4| ≤ |a1| + |a2| + |a3| + |a4| := fun a1 a2 a3 a4 => by
        have := abs_sub (a1 + a2 - a3) a4; have := abs_sub (a1 + a2) a3; have := abs_add_le a1 a2; linarith
      refine (htri4 _ _ _ _).trans ?_
      have b1 : |(y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x| ≤ Mb_sc * Me * (Mprof * (1 + x) ^ 4) := by
        rw [abs_mul, abs_mul]; exact mul_le_mul (mul_le_mul (hMb_sc t ht) (hMe t ht) (abs_nonneg _) hMb_sc0) hpr_each.2.2.2.2.2.2.2.2.1 (abs_nonneg _) (by positivity)
      have b2 : |(y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaU ν (y.β t) x| ≤
          Mb_sc * (2 * Mh'_b + Mε) * (Mprof * (1 + x) ^ 4) := by
        rw [abs_mul, abs_mul]; exact mul_le_mul (mul_le_mul (hMb_sc t ht) h2he (abs_nonneg _) hMb_sc0) hpr_each.2.2.2.2.1 (abs_nonneg _) (by positivity)
      have b3 : |y.cVelOn ν (Icc s₀ S) t * refFaU ν (y.β t) x| ≤ Mc * (Mprof * (1 + x) ^ 4) := by
        rw [abs_mul]; exact mul_le_mul (hMc t ht) hpr_each.2.2.2.2.1 (abs_nonneg _) hMc0
      have b4 : |2 * (y.state t).mu ν * (y.state t).b * refF0U ν (y.β t) x| ≤ 2 * Mμ * Mb_sc * (Mprof * (1 + x) ^ 4) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hMμ t ht) two_pos.le) (hMb_sc t ht) (abs_nonneg _) (by positivity)) hpr_each.1 (abs_nonneg _) (by positivity)
      linarith
    have hV_far : |y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x| ≤
        (Mb_sc * Me + Mb_sc * (2 * Mh'_b + Mε) + Mc) * (Mprof * (1 + x) ^ 4) := by
      rw [hsv_far]
      have htri3 : ∀ a1 a2 a3 : ℝ, |a1 + a2 - a3| ≤ |a1| + |a2| + |a3| := fun a1 a2 a3 => by
        have := abs_sub (a1 + a2) a3; have := abs_add_le a1 a2; linarith
      refine (htri3 _ _ _).trans ?_
      have b1 : |(y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x| ≤ Mb_sc * Me * (Mprof * (1 + x) ^ 4) := by
        rw [abs_mul, abs_mul]; exact mul_le_mul (mul_le_mul (hMb_sc t ht) (hMe t ht) (abs_nonneg _) hMb_sc0) hpr_each.2.2.2.2.2.2.2.2.2 (abs_nonneg _) (by positivity)
      have b2 : |(y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaV ν (y.β t) x| ≤
          Mb_sc * (2 * Mh'_b + Mε) * (Mprof * (1 + x) ^ 4) := by
        rw [abs_mul, abs_mul]; exact mul_le_mul (mul_le_mul (hMb_sc t ht) h2he (abs_nonneg _) hMb_sc0) hpr_each.2.2.2.2.2.1 (abs_nonneg _) (by positivity)
      have b3 : |y.cVelOn ν (Icc s₀ S) t * refFaV ν (y.β t) x| ≤ Mc * (Mprof * (1 + x) ^ 4) := by
        rw [abs_mul]; exact mul_le_mul (hMc t ht) hpr_each.2.2.2.2.2.1 (abs_nonneg _) hMc0
      linarith
    have hsum : |y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x| + |y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x| ≤
        Mfar * (1 + x) ^ 4 := by simp only [Mfar]; linarith
    exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

set_option maxHeartbeats 800000 in
/-- **Continuity, measurability, and uniform polynomial envelope for `sourceGU_u'/v'` up to `τ = 0`**
under `ChartCtx` and `IsAdmissibleDatum F₀, T₀` (reused for right-limits at `s = s₀` in `#53 uc8:amp`
and `#50 uc8:outgoing`). -/
lemma sourceGU_cont_env_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hν23 : 2 / 3 < ν) (hν1 : ν < 1) (hρ : 2 ≤ ρ) (hχ : IsPhysCutoff C.R χ)
    (hrows : M.centralgraphv4_rows_final PF) :
    ∃ β₁ : ℝ, βmin ≤ β₁ ∧
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ S : ℝ},
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        IsAdmissibleDatum F₀ → IsAdmissibleDatum T₀ →
        (∀ t ∈ Icc s₀ S, β₁ ≤ y.β t) →
        (∀ t ∈ Icc s₀ S,
          Measurable (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t) ∧
          Measurable (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t)) ∧
        (∀ x ≥ 0,
          ContinuousOn (fun t => y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x) (Icc s₀ S) ∧
          ContinuousOn (fun t => y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x) (Icc s₀ S)) ∧
        (∃ M : ℝ, ∀ t ∈ Icc s₀ S, ∀ x ≥ 0,
          |y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x| + |y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x| ≤
            M * (1 + x) ^ 4) := by
  have hν12 : 1 / 2 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hp0 : 0 < pExp ρ := by linarith [pExp_gt_one hρ]
  obtain ⟨_, βrow, hβrow_min, _, _, _, hprof_reg⟩ := hrows hν23 hν1
  obtain ⟨βsc, _, hsc⟩ := ref_profile_scales hν12 hν1
  obtain ⟨βst, hst⟩ := steady_profile_family canonColdFamily
  obtain ⟨βsh, hsharp⟩ := fixedCut_sharp canonColdFamily
  obtain ⟨βP, hP⟩ := param_functions canonColdFamily
  obtain ⟨βfw, _, hfw⟩ := flux_w_param_deriv canonColdFamily
  obtain ⟨βff, _, hff⟩ := flux_f_param_deriv canonColdFamily
  refine ⟨max (max βrow βsc) (max (max βst βsh) (max (max βP (max βfw βff)) 2)),
    le_trans hβrow_min (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun {F₀ T₀ τmax F T y s₀ S} hCtx hF₀ hT₀ hβall => ?_⟩
  have hβ_row_all : ∀ t ∈ Icc s₀ S, βrow ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hβall t ht)
  have hβ_sc_all : ∀ t ∈ Icc s₀ S, βsc ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hβall t ht)
  have hβ_st_all : ∀ t ∈ Icc s₀ S, βst ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) (hβall t ht)
  have hβ_sh_all : ∀ t ∈ Icc s₀ S, βsh ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) (hβall t ht)
  have hβ_P_all : ∀ t ∈ Icc s₀ S, βP ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (hβall t ht)
  have hβ_fw_all : ∀ t ∈ Icc s₀ S, βfw ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) (hβall t ht)
  have hβ_ff_all : ∀ t ∈ Icc s₀ S, βff ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) (hβall t ht)
  have hβ_2_all : ∀ t ∈ Icc s₀ S, 2 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (hβall t ht)
  -- Compact bounds & regularity up to `τ = 0`
  have hne : (Icc s₀ S).Nonempty := nonempty_Icc.mpr hCtx.s₀_lt_s₁.le
  obtain ⟨t_βmin, ht_βmin, hβmin_is⟩ := isCompact_Icc.exists_isMinOn hne hCtx.cont_β
  obtain ⟨t_βmax, ht_βmax, hβmax_is⟩ := isCompact_Icc.exists_isMaxOn hne hCtx.cont_β
  obtain ⟨t_Kmin, ht_Kmin, hKmin_is⟩ := isCompact_Icc.exists_isMinOn hne hCtx.cont_K
  obtain ⟨t_Kmax, ht_Kmax, hKmax_is⟩ := isCompact_Icc.exists_isMaxOn hne hCtx.cont_K
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn hCtx.cont_h
  obtain ⟨Mh', hMh'⟩ := isCompact_Icc.exists_bound_of_continuousOn hCtx.continuousOn_hDeriv
  set β₁ := y.β t_βmin
  set β₂ := y.β t_βmax
  have hβ_sub : ∀ t ∈ Icc s₀ S, y.β t ∈ Icc β₁ β₂ := fun t ht => ⟨hβmin_is ht, hβmax_is ht⟩
  obtain ⟨hprof_cont, Mprof, hMprof0, hMprof⟩ := hprof_reg β₁ β₂ (hβ_row_all t_βmin ht_βmin) (hβmax_is ht_βmin)
  set τ' : ℝ := y.τ S
  have hτ'_pos : 0 < τ' := lt_of_le_of_lt (hCtx.τ_mem s₀ ⟨le_rfl, hCtx.s₀_lt_s₁.le⟩).1
    (hCtx.strictMonoOn_τ ⟨le_rfl, hCtx.s₀_lt_s₁.le⟩ ⟨hCtx.s₀_lt_s₁.le, le_rfl⟩ hCtx.s₀_lt_s₁)
  have hτ'_lt : τ' < τmax := (hCtx.τ_mem S ⟨hCtx.s₀_lt_s₁.le, le_rfl⟩).2
  have hτ_le_τ' : ∀ t ∈ Icc s₀ S, y.τ t ∈ Icc 0 τ' := fun t ht =>
    ⟨(hCtx.τ_mem t ht).1, hCtx.strictMonoOn_τ.monotoneOn ht ⟨hCtx.s₀_lt_s₁.le, le_rfl⟩ ht.2⟩
  obtain ⟨hdF_cont, hdT_cont⟩ := dSpace_cont_zero_of_admissible hν0 hCtx.sol hF₀ hT₀ hτ'_pos hτ'_lt
  obtain ⟨Mb, hMb⟩ := hCtx.sol.bounded τ' ⟨hτ'_pos.le, hτ'_lt⟩
  have hMb0 : 0 ≤ Mb := le_trans (abs_nonneg _) (hMb τ' ⟨hτ'_pos.le, le_rfl⟩ 0).1
  have hKmin0 : 0 < y.K t_Kmin := hCtx.K_pos t_Kmin ht_Kmin
  have hβ₂0 : 0 < β₂ := lt_trans zero_lt_one (hCtx.β_gt_one t_βmax ht_βmax)
  have hF₀_c1 : ContDiff ℝ 1 F₀ := hF₀.smooth.of_le (by simp)
  have hT₀_c1 : ContDiff ℝ 1 T₀ := hT₀.smooth.of_le (by simp)
  -- Continuity of all chart scalars on `Icc s₀ S`
  have hc_a : ContinuousOn (fun t => (y.state t).a ν) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨a', ha', _, _, _⟩, _⟩ := hsc (y.β t) (hβ_sc_all t ht)
    exact ha'.continuousAt.comp_continuousWithinAt (hCtx.cont_β t ht)
  have hc_μ : ContinuousOn (fun t => (y.state t).mu ν) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, _, μ', _, _, hμ', _, _, _, _, _⟩ := hsharp (y.β t) (hβ_sh_all t ht) ν ⟨hν12, hν1.le⟩
    exact hμ'.continuousAt.comp_continuousWithinAt (hCtx.cont_β t ht)
  have hc_A : ContinuousOn (fun t => (y.state t).A) (Icc s₀ S) :=
    Real.continuous_exp.comp_continuousOn (hCtx.cont_h.const_mul 2)
  have hc_b : ContinuousOn (fun t => (y.state t).b) (Icc s₀ S) :=
    (hc_A.sub continuousOn_const).div_const 2
  have hc_q : ContinuousOn (fun t => (y.state t).q) (Icc s₀ S) :=
    hCtx.cont_β.div hCtx.cont_K fun t ht => (hCtx.K_pos t ht).ne'
  have hc_B : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ S) := by
    unfold ChartState.B chartB
    exact (hCtx.cont_β.div (hCtx.cont_K.const_mul (ρ : ℝ)) fun t ht => (mul_pos hρ0 (hCtx.K_pos t ht)).ne').rpow_const
      fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hCtx.β_gt_one t ht)) (mul_pos hρ0 (hCtx.K_pos t ht))).ne'
  have hc_Wh : ContinuousOn (fun t => (y.state t).Wh) (Icc s₀ S) := by
    unfold ChartState.Wh calW
    have hlogβ : ContinuousOn (fun t => Real.log (y.β t)) (Icc s₀ S) :=
      hCtx.cont_β.log fun t ht => (lt_trans zero_lt_one (hCtx.β_gt_one t ht)).ne'
    have hloglog : ContinuousOn (fun t => Real.log (Real.log (y.β t))) (Icc s₀ S) :=
      hlogβ.log fun t ht => (Real.log_pos (hCtx.β_gt_one t ht)).ne'
    exact ((hlogβ.const_mul 2).add (hloglog.const_mul 2)).add (hCtx.cont_h.const_mul 2)
  have hc_Θ : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc s₀ S) := by
    unfold ChartState.Theta
    exact (hCtx.cont_β.div (hCtx.cont_K.const_mul (ρ : ℝ)) fun t ht => (mul_pos hρ0 (hCtx.K_pos t ht)).ne').rpow_const
      fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hCtx.β_gt_one t ht)) (mul_pos hρ0 (hCtx.K_pos t ht))).ne'
  have hc_lam : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ S) := by
    unfold ChartState.lam calW
    have hlogβ : ContinuousOn (fun t => Real.log (y.β t)) (Icc s₀ S) :=
      hCtx.cont_β.log fun t ht => (lt_trans zero_lt_one (hCtx.β_gt_one t ht)).ne'
    have hloglog : ContinuousOn (fun t => Real.log (Real.log (y.β t))) (Icc s₀ S) :=
      hlogβ.log fun t ht => (Real.log_pos (hCtx.β_gt_one t ht)).ne'
    exact Real.continuous_exp.comp_continuousOn
      ((((((hlogβ.const_mul 2).add (hloglog.const_mul 2)).sub hc_B).div_const 2).add hCtx.cont_h))
  have hc_e : ContinuousOn (fun t => (y.state t).speedE ν ρ) (Icc s₀ S) := by
    unfold ChartState.speedE chartSpeed
    have hc_Wd : ContinuousOn (fun t => calWdot (y.β t)) (Icc s₀ S) := by
      unfold calWdot
      have hlogβ : ContinuousOn (fun t => Real.log (y.β t)) (Icc s₀ S) :=
        hCtx.cont_β.log fun t ht => (lt_trans zero_lt_one (hCtx.β_gt_one t ht)).ne'
      exact continuousOn_const.add (continuousOn_const.div hlogβ fun t ht => (Real.log_pos (hCtx.β_gt_one t ht)).ne')
    refine (hc_A.mul ((hc_a.const_mul 2).sub ((hc_B.const_mul (pExp ρ)).mul hc_μ))).div
      ((hc_B.const_mul (pExp ρ)).sub hc_Wd) fun t ht => ?_
    exact (sub_pos.mpr (hCtx.denom_pos t ht)).ne'
  have hc_ε : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) := hc_e.add (hc_A.mul hc_μ)
  have hc_c : ContinuousOn (fun t => y.cVelOn ν (Icc s₀ S) t) (Icc s₀ S) :=
    ((hc_a.const_mul 2).mul hc_b).sub hCtx.continuousOn_hDeriv
  -- Smoothness of `χ', χ''`
  have hχ_c2 : ContDiff ℝ 2 χ := hχ.1.of_le (by simp)
  have hχ'_cont : Continuous (deriv χ) := hχ.1.continuous_deriv (by simp)
  have hχ''_cont : Continuous (deriv (deriv χ)) :=
    (((contDiff_succ_iff_deriv (n := 1)).mp hχ_c2).2.2).continuous_deriv le_rfl
  -- Derivatives of `rawZu, rawZv, cutVu, cutVv` at any `t ∈ Icc s₀ S` and `x ∈ ℝ`
  have hd_rawZ : ∀ t ∈ Icc s₀ S, ∀ x : ℝ,
      deriv ((y.state t).rawZu ν ρ F) x =
        (y.state t).q * ν * (y.state t).lam ρ * dSpace F (y.τ t) ((y.state t).lam ρ * x) - profF' ν (y.β t) x ∧
      deriv ((y.state t).rawZv ν ρ T) x =
        (y.state t).q * (y.state t).lam ρ * dSpace T (y.τ t) ((y.state t).lam ρ * x) - profW' ν (y.β t) x := by
    intro t ht x
    have hSP := hst (y.β t) (hβ_st_all t ht) ν ⟨hν12, hν1.le⟩
    have hF_c1 : ContDiff ℝ 1 (F (y.τ t)) := by
      rcases eq_or_lt_of_le (hCtx.τ_mem t ht).1 with h0 | hpos
      · have heq : F (y.τ t) = F₀ := funext fun z => by rw [← h0]; exact hCtx.sol.initial_F z
        rwa [heq]
      · exact (hCtx.sol.contDiffSpace_F (y.τ t) ⟨hpos, (hCtx.τ_mem t ht).2⟩).of_le (by norm_num)
    have hT_c1 : ContDiff ℝ 1 (T (y.τ t)) := by
      rcases eq_or_lt_of_le (hCtx.τ_mem t ht).1 with h0 | hpos
      · have heq : T (y.τ t) = T₀ := funext fun z => by rw [← h0]; exact hCtx.sol.initial_T z
        rwa [heq]
      · exact (hCtx.sol.contDiffSpace_T (y.τ t) ⟨hpos, (hCtx.τ_mem t ht).2⟩).of_le (by norm_num)
    have h1 : HasDerivAt ((y.state t).rawZu ν ρ F)
        ((y.state t).q * ν * (y.state t).lam ρ * dSpace F (y.τ t) ((y.state t).lam ρ * x) - profF' ν (y.β t) x) x := by
      unfold ChartState.rawZu
      have hc := ((hF_c1.differentiable one_ne_zero _).hasDerivAt.comp x
        ((hasDerivAt_id x).const_mul ((y.state t).lam ρ))).const_mul ((y.state t).q * ν)
      have hf' : HasDerivAt (profF ν (y.β t)) (profF' ν (y.β t) x) x := (steady_even hSP hν0 x).1
      exact (hc.sub hf').congr_deriv (by unfold dSpace; simp only [id_eq]; ring)
    have h2 : HasDerivAt ((y.state t).rawZv ν ρ T)
        ((y.state t).q * (y.state t).lam ρ * dSpace T (y.τ t) ((y.state t).lam ρ * x) - profW' ν (y.β t) x) x := by
      unfold ChartState.rawZv
      have hc := ((((hT_c1.differentiable one_ne_zero _).hasDerivAt.comp x
        ((hasDerivAt_id x).const_mul ((y.state t).lam ρ))).sub_const ((y.state t).Theta ρ)).const_mul ((y.state t).q))
      have hw' : HasDerivAt (profW ν (y.β t)) (profW' ν (y.β t) x) x := (steady_even hSP hν0 x).2.2.1
      exact ((hc.sub hw').add_const ((y.state t).Wh)).congr_deriv
        (by unfold dSpace; simp only [id_eq]; ring)
    exact ⟨h1.deriv, h2.deriv⟩
  have hd_cutV : ∀ t ∈ Icc s₀ S, ∀ x : ℝ,
      dilOp ((y.state t).cutVu ν ρ χ F) x =
        -(x * ((y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x +
          χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x)) ∧
      dilOp ((y.state t).cutVv ν ρ χ T) x =
        -(x * ((y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ T x +
          χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x)) := by
    intro t ht x
    have hSP := hst (y.β t) (hβ_st_all t ht) ν ⟨hν12, hν1.le⟩
    have ha0 : 0 < refA ν (y.β t) := by linarith [(hsc (y.β t) (hβ_sc_all t ht)).1]
    obtain ⟨hZu_c1, hZv_c1, _⟩ := cut_fields_c1_memLp hν0 hχ hCtx hF₀_c1 hT₀_c1 ht hSP ha0
    have hdχ : HasDerivAt (fun z => χ ((y.state t).lam ρ * z))
        ((y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x)) x :=
      ((hχ.1.differentiable (by simp) _).hasDerivAt.comp x
        ((hasDerivAt_id x).const_mul ((y.state t).lam ρ))).congr_deriv (by simp only [id_eq]; ring)
    have h1 := hdχ.mul (hZu_c1.differentiable one_ne_zero x).hasDerivAt
    have h2 := hdχ.mul (hZv_c1.differentiable one_ne_zero x).hasDerivAt
    have h1d : deriv ((y.state t).cutVu ν ρ χ F) x =
        (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x +
          χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x := h1.deriv
    have h2d : deriv ((y.state t).cutVv ν ρ χ T) x =
        (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ T x +
          χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x := h2.deriv
    unfold dilOp; rw [h1d, h2d]; exact ⟨rfl, rfl⟩
  have hmeas : ∀ t ∈ Icc s₀ S,
      Measurable (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t) ∧
      Measurable (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) := fun t ht =>
    sourceGU_meas_helper hν12 hν1 hχ hCtx hF₀_c1 hT₀_c1 ht (hβ_st_all t ht) hst
      (by linarith [(hsc (y.β t) (hβ_sc_all t ht)).1])
      (fun x => by
        obtain ⟨_, fd, _, _, hfd, _, _, _, _⟩ := hP (y.β t) (hβ_P_all t ht) ν ⟨hν12, hν1.le⟩ |x| (abs_nonneg x)
        exact ⟨fd, hfd⟩)
      (fun x => by
        obtain ⟨wd, _, _, hwd, _, _, _, _, _⟩ := hP (y.β t) (hβ_P_all t ht) ν ⟨hν12, hν1.le⟩ |x| (abs_nonneg x)
        exact ⟨wd, hwd⟩)
      (fun x => ⟨_, hff (y.β t) (hβ_ff_all t ht) ν ⟨hν12, hν1.le⟩ |x| (abs_nonneg x)⟩)
      (fun x => ⟨_, hfw (y.β t) (hβ_fw_all t ht) ν ⟨hν12, hν1.le⟩ |x| (abs_nonneg x)⟩)
  -- Part 2: Continuity in `t ∈ Icc s₀ S` at fixed `x ≥ 0`
  have hprof'_zero : ∀ β ≥ βst, profF' ν β 0 = 0 ∧ profW' ν β 0 = 0 := by
    intro β hβ
    have hSP := hst β hβ ν ⟨hν12, hν1.le⟩
    have hf0 : HasDerivAt (profF ν β) (profF' ν β 0) 0 := (steady_even hSP hν0 0).1
    have hw0 : HasDerivAt (profW ν β) (profW' ν β 0) 0 := (steady_even hSP hν0 0).2.2.1
    have hfe : (fun z => profF ν β (-z)) = profF ν β := funext fun z => by unfold profF; rw [abs_neg]
    have hwe : (fun z => profW ν β (-z)) = profW ν β := funext fun z => by unfold profW; rw [abs_neg]
    have hf0' : HasDerivAt (profF ν β) (-(profF' ν β 0)) 0 := by
      have h1 := hf0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      simp only [mul_neg_one] at h1
      rwa [show (profF ν β ∘ Neg.neg) = profF ν β from hfe] at h1
    have hw0' : HasDerivAt (profW ν β) (-(profW' ν β 0)) 0 := by
      have h1 := hw0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      simp only [mul_neg_one] at h1
      rwa [show (profW ν β ∘ Neg.neg) = profW ν β from hwe] at h1
    exact ⟨by linarith [hf0.unique hf0'], by linarith [hw0.unique hw0']⟩
  have hcont : ∀ x ≥ 0,
      ContinuousOn (fun t => y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x) (Icc s₀ S) ∧
      ContinuousOn (fun t => y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x) (Icc s₀ S) := by
    intro x hx
    have hp := hprof_cont x hx
    have hc_f : ContinuousOn (fun t => profF ν (y.β t) x) (Icc s₀ S) := hp.1.comp hCtx.cont_β hβ_sub
    have hc_w : ContinuousOn (fun t => profW ν (y.β t) x) (Icc s₀ S) := hp.2.1.comp hCtx.cont_β hβ_sub
    have hc_FaU : ContinuousOn (fun t => refFaU ν (y.β t) x) (Icc s₀ S) := hp.2.2.1.comp hCtx.cont_β hβ_sub
    have hc_FaV : ContinuousOn (fun t => refFaV ν (y.β t) x) (Icc s₀ S) := hp.2.2.2.1.comp hCtx.cont_β hβ_sub
    have hc_SdU : ContinuousOn (fun t => refSdotU ν (y.β t) x) (Icc s₀ S) := hp.2.2.2.2.1.comp hCtx.cont_β hβ_sub
    have hc_SdV : ContinuousOn (fun t => refSdotV ν (y.β t) x) (Icc s₀ S) := hp.2.2.2.2.2.1.comp hCtx.cont_β hβ_sub
    have hc_FaDotU : ContinuousOn (fun t => refFaDotU ν (y.β t) x) (Icc s₀ S) := hp.2.2.2.2.2.2.1.comp hCtx.cont_β hβ_sub
    have hc_FaDotV : ContinuousOn (fun t => refFaDotV ν (y.β t) x) (Icc s₀ S) := hp.2.2.2.2.2.2.2.1.comp hCtx.cont_β hβ_sub
    have hc_f' : ContinuousOn (fun t => profF' ν (y.β t) x) (Icc s₀ S) := by
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · exact continuousOn_const.congr fun t ht => (hprof'_zero (y.β t) (hβ_st_all t ht)).1
      · exact (hc_FaU.neg.div_const x).congr fun t _ => by
          change profF' ν (y.β t) x = -(refFaU ν (y.β t) x) / x
          unfold refFaU; field_simp [hxpos.ne']
    have hc_w' : ContinuousOn (fun t => profW' ν (y.β t) x) (Icc s₀ S) := by
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · exact continuousOn_const.congr fun t ht => (hprof'_zero (y.β t) (hβ_st_all t ht)).2
      · exact ((hc_FaV.add (continuousOn_const (c := (2 : ℝ)))).neg.div_const x).congr fun t _ => by
          change profW' ν (y.β t) x = -(refFaV ν (y.β t) x + 2) / x
          unfold refFaV; field_simp [hxpos.ne']; ring
    have hc_χ : ContinuousOn (fun t => χ ((y.state t).lam ρ * x)) (Icc s₀ S) :=
      hχ.1.continuous.comp_continuousOn (hc_lam.mul (continuousOn_const (c := x)))
    have hc_χ' : ContinuousOn (fun t => deriv χ ((y.state t).lam ρ * x)) (Icc s₀ S) :=
      hχ'_cont.comp_continuousOn (hc_lam.mul (continuousOn_const (c := x)))
    have hc_χ'' : ContinuousOn (fun t => deriv (deriv χ) ((y.state t).lam ρ * x)) (Icc s₀ S) :=
      hχ''_cont.comp_continuousOn (hc_lam.mul (continuousOn_const (c := x)))
    have hc_F : ContinuousOn (fun t => F (y.τ t) ((y.state t).lam ρ * x)) (Icc s₀ S) :=
      hCtx.sol.cont_F.comp (hCtx.cont_τ.prodMk (hc_lam.mul (continuousOn_const (c := x))))
        fun t ht => ⟨hCtx.τ_mem t ht, mem_univ _⟩
    have hc_T : ContinuousOn (fun t => T (y.τ t) ((y.state t).lam ρ * x)) (Icc s₀ S) :=
      hCtx.sol.cont_T.comp (hCtx.cont_τ.prodMk (hc_lam.mul (continuousOn_const (c := x))))
        fun t ht => ⟨hCtx.τ_mem t ht, mem_univ _⟩
    have hc_dF : ContinuousOn (fun t => dSpace F (y.τ t) ((y.state t).lam ρ * x)) (Icc s₀ S) :=
      hdF_cont.comp (hCtx.cont_τ.prodMk (hc_lam.mul (continuousOn_const (c := x))))
        fun t ht => ⟨hτ_le_τ' t ht, mem_univ _⟩
    have hc_dT : ContinuousOn (fun t => dSpace T (y.τ t) ((y.state t).lam ρ * x)) (Icc s₀ S) :=
      hdT_cont.comp (hCtx.cont_τ.prodMk (hc_lam.mul (continuousOn_const (c := x))))
        fun t ht => ⟨hτ_le_τ' t ht, mem_univ _⟩
    have hc_Zu : ContinuousOn (fun t => (y.state t).rawZu ν ρ F x) (Icc s₀ S) :=
      ((hc_q.mul (continuousOn_const (c := ν))).mul hc_F).sub hc_f
    have hc_Zv : ContinuousOn (fun t => (y.state t).rawZv ν ρ T x) (Icc s₀ S) :=
      ((hc_q.mul (hc_T.sub hc_Θ)).sub hc_w).add hc_Wh
    have hc_Vu : ContinuousOn (fun t => (y.state t).cutVu ν ρ χ F x) (Icc s₀ S) := hc_χ.mul hc_Zu
    have hc_dZu : ContinuousOn (fun t => deriv ((y.state t).rawZu ν ρ F) x) (Icc s₀ S) :=
      ((((hc_q.mul (continuousOn_const (c := ν))).mul hc_lam).mul hc_dF).sub hc_f').congr fun t ht => (hd_rawZ t ht x).1
    have hc_dZv : ContinuousOn (fun t => deriv ((y.state t).rawZv ν ρ T) x) (Icc s₀ S) :=
      (((hc_q.mul hc_lam).mul hc_dT).sub hc_w').congr fun t ht => (hd_rawZ t ht x).2
    have hc_dilVu : ContinuousOn (fun t => dilOp ((y.state t).cutVu ν ρ χ F) x) (Icc s₀ S) :=
      ((continuousOn_const (c := x)).mul (((hc_lam.mul hc_χ').mul hc_Zu).add (hc_χ.mul hc_dZu))).neg.congr fun t ht => (hd_cutV t ht x).1
    have hc_dilVv : ContinuousOn (fun t => dilOp ((y.state t).cutVv ν ρ χ T) x) (Icc s₀ S) :=
      ((continuousOn_const (c := x)).mul (((hc_lam.mul hc_χ').mul hc_Zv).add (hc_χ.mul hc_dZv))).neg.congr fun t ht => (hd_cutV t ht x).2
    have hc_yh : ContinuousOn (fun t => (y.state t).yh ν x) (Icc s₀ S) := hc_w.sub hc_Wh
    have hc_E : ContinuousOn (fun t => profEvalE ν (y.β t) x) (Icc s₀ S) :=
      Real.continuous_exp.comp_continuousOn hc_w
    have hc_sE : ContinuousOn (fun t => √(profEvalE ν (y.β t) x)) (Icc s₀ S) := hc_E.sqrt
    have hB_pos : ∀ t ∈ Icc s₀ S, 0 < (y.state t).B ρ := fun t ht =>
      Real.rpow_pos_of_pos (div_pos (lt_trans zero_lt_one (hCtx.β_gt_one t ht)) (mul_pos hρ0 (hCtx.K_pos t ht))) _
    have hc_QB : ContinuousOn (fun t => lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) (Icc s₀ S) := by
      unfold lawQB
      have hc_div : ContinuousOn (fun t => ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x) / ((ρ : ℝ) * (y.state t).B ρ)) (Icc s₀ S) :=
        (hc_yh.add hc_Zv).div (continuousOn_const.mul hc_B) fun t ht =>
          (mul_pos hρ0 (hB_pos t ht)).ne'
      exact (hc_B.mul (((continuousOn_const.add hc_div).pow ρ).sub continuousOn_const)).sub (hc_yh.add hc_Zv)
    have hc_bd : ContinuousOn (fun t => burnDensity ν ρ χ F T (y.state t) x) (Icc s₀ S) := by
      unfold burnDensity
      exact (hc_χ.mul hc_sE).mul
        (((((hc_f.add hc_Zu).mul (Real.continuous_exp.comp_continuousOn (hc_Zv.add hc_QB))).sub hc_f).sub hc_Zu).sub
          (hc_f.mul hc_Zv))
    have hc_neU : ContinuousOn (fun t => nonlinExpU ν ρ χ F T (y.state t) x) (Icc s₀ S) := (hc_sE.mul hc_bd).neg
    have hc_neV : ContinuousOn (fun t => nonlinExpV ν ρ χ F T (y.state t) x) (Icc s₀ S) :=
      (continuousOn_const.mul hc_sE).mul hc_bd
    constructor
    · refine (((((((hc_c.mul hc_dilVu).add hc_neU).add (hc_e.mul (hc_f.sub hc_SdU))).sub (hc_μ.mul hc_Vu)).add
          ((hc_b.mul hc_e).mul hc_FaDotU)).add ((hc_b.mul (((continuousOn_const (c := (2 : ℝ))).mul hCtx.continuousOn_hDeriv).sub hc_ε)).mul hc_FaU)).sub
          ((continuousOn_const (c := ν)).mul ((((hc_lam.pow 2).mul hc_χ'').mul hc_Zu).add ((((continuousOn_const (c := (2 : ℝ))).mul hc_lam).mul hc_χ').mul hc_dZu)))).sub
          (((continuousOn_const (c := (1 : ℝ))).sub hc_χ).mul (((hc_c.mul hc_FaU).add ((((continuousOn_const (c := (2 : ℝ))).mul hc_μ).mul hc_b).mul hc_f)).add
            (hc_e.mul (hc_f.sub hc_SdU)))) |>.congr fun t _ => ChartTraj.sourceGU_u'_eq_nonlinExpU ν ρ χ F T y (Icc s₀ S) t x
    · refine (((((((hc_c.mul hc_dilVv).add hc_neV).add (hc_ε.mul hc_yh)).sub (hc_e.mul hc_SdV)).add
          ((hc_b.mul hc_e).mul hc_FaDotV)).add ((hc_b.mul (((continuousOn_const (c := (2 : ℝ))).mul hCtx.continuousOn_hDeriv).sub hc_ε)).mul hc_FaV)).sub
          ((((hc_lam.pow 2).mul hc_χ'').mul hc_Zv).add ((((continuousOn_const (c := (2 : ℝ))).mul hc_lam).mul hc_χ').mul hc_dZv))).sub
          (((continuousOn_const (c := (1 : ℝ))).sub hc_χ).mul (((hc_c.mul hc_FaV).add (hc_ε.mul hc_yh)).sub (hc_e.mul hc_SdV))) |>.congr
          fun t _ => ChartTraj.sourceGU_v'_eq_nonlinExpV ν ρ χ F T y (Icc s₀ S) t x
  have henv : ∃ M : ℝ, ∀ t ∈ Icc s₀ S, ∀ x ≥ 0,
      |y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x| + |y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x| ≤
        M * (1 + x) ^ 4 :=
    sourceGU_env_helper hν0 hρ0 hχ hCtx hne hτ_le_τ' hdF_cont hdT_cont hMb0 hMb hMprof0
      (fun t ht x hx => (hMprof (y.β t) (hβ_sub t ht) x hx).1)
      hc_lam hc_B hc_q hc_b hc_Wh hc_Θ hc_e hc_ε hc_c hc_μ hd_rawZ hd_cutV
  exact ⟨hmeas, hcont, henv⟩


/-- **B1 Headline (Theorem A target): Proposition `uc8:weak` (`uc8_weak_statement' Φ.PF ρ C χ`,
paper line 28003)**, unconditional for every `Φ : FinalData ν wPin` (zero `Need.*` hypotheses). -/
theorem uc8_weak_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    uc8_weak_statement' Φ.PF ρ C χ :=
  uc8_weak_final_of Φ.PF ρ C χ
    (ThermoBlowup.Dyn.VI.cutresv6_identity_proved ν ρ C.R χ)
    (K.frozenallv4_five_final Φ)
    (M.centralgraphv4_rows_final_proved Φ)
    (S.uc8_pairings_PF_final Φ C)

end WeakModeFinal

end ThermoBlowup.Dyn.Final.B
