/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track A (Part 5a): A4 Group A Rows (Part 1: `A1`, `A2a`, `A2b`, `A3`, `A4`)

Namespace: `ThermoBlowup.Dyn.Final.A`
-/
import ThermoBlowup.FinA4
import ThermoBlowup.DynVIIA10

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real

namespace ThermoBlowup.Dyn.Final.A

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA ThermoBlowup.Dyn.Final

set_option maxHeartbeats 1200000 in
/-- **Row A1 (`Q_t(c_t * D V_t)`)**: `≤ N(as) * thetaCore * tp.frakC as * Δs` in `𝒴` (and `× Ps` in `X²`). -/
theorem interior_row_A1_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : trajsourcev6_theorem_final_statement PF ρ C)
    (hpinned : filteredprepv6_pinned_statement' PF C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hphase_stmt : fimiv7_phase_statement' PF ρ C χ)
    (hcr : M.central_row_bounds_static PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (_hH' : 0 < H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let f := projRowKernel PF ρ y s₀ s hβs
            (fun t x => y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x)
            (fun t x => y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x)
          IntegrableOn f (Icc s₀ S) ∧
          IntegrableOn (fun t => Ss.augYNorm C.M (f t)) (Icc s₀ S) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ S) ∧
          (∫ t in Icc s₀ S, Ss.augYNorm C.M (f t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
          (∫ t in Icc s₀ S, ‖(f t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨_, Nb, _, Nς, hphase⟩ := hphase_stmt hχ
  obtain ⟨_, βph, _, hβph_min, hph⟩ := hphase M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨Npin, βpin, _, hpin_q⟩ := hpinned
  obtain ⟨_, hpin⟩ := hpin_q 0
  obtain ⟨βreg, hβreg_min, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsc, _, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨NrpP, βrpP, _, hrpP⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 1
  obtain ⟨NrpΔ, βrpΔ, _, hrpΔ⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (2 - 2 * pExp ρ)
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  -- Combine `c_t * dilOp V_t` prepared & envelope bounds:
  -- `|c_t| ≤ N_c(a) * (1 + CD + CZ + K + Qstar) * Δt`, `prepFnNorm(D V_t) ≤ N_dv(a) * (CD + Qstar) * Pt * Δt`
  -- Total exponent `c_A1 := 1 / 2 + (1 - pExp ρ)` (since `Pt * Δt^2 ~ exp((1/2 + 1 - p) * at')`)!
  set c_A1 : ℝ := 1 / 2 + (1 - pExp ρ)
  let Nc_core : PosPoly := Nς.mul ((((PosPoly.const 1 one_pos).add Nb).add
    ((Ng.add (PosPoly.const 2 two_pos)).mul (PosPoly.const (M₀.coeff 0)⁻¹ (inv_pos.mpr M₀.pos_zero)))))
  let Ndv_core : PosPoly := (PosPoly.const 8 (by norm_num)).mul ((PosPoly.const 1 one_pos).add Npin)
  let Nfrak : PosPoly := ((((PosPoly.const 1 one_pos).add tp.CD).add tp.CZ).add (tp.K.add tp.Qstar))
  let N_in : PosPoly := (Nc_core.mul Ndv_core).mul ((Nfrak.mul Nfrak).mul ((NrpP.mul NrpΔ).mul (M₀.mul M₀)))
  obtain ⟨Nout, βpr, hβpr_min, hpr⟩ := prepared_row_with_proj_bound_final_le4 PF C hThm hcr hFaRows hP34 hρ hpν M₀ Ng N_in
    c_A1 0 1 4 le_rfl one_pos (by norm_num)
  -- At `s`: `Nout(as) * exp(c_A1 * as) / Ps ≤ N(as) * Δs * tp.frakC as * Δs`
  let Nfin : PosPoly := (Nout.mul (NrpP.mul NrpΔ)).mul (PosPoly.const ((M₀.coeff 0)⁻¹ ^ 2) (by have := M₀.pos_zero; positivity))
  set βstar : ℝ := max (max (max βph βpin) (max βreg βsc)) (max (max βrpP βrpΔ) (max βF (max βpr 16)))
  have hβstar_min : βmin ≤ βstar := hβph_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ (fun t ht => (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))) hH1 hH2 hH3 hTube
  have hph_all := (hph F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hβ_min hH1 hH2 hH3 hTube).2
  have hsc_all := hsc y s₀ S hctx.toChartPathCtx ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀))) hH1
  let Gu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S ∧ 0 < x then y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x else 0
  let Gv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S ∧ 0 < x then y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x else 0
  have hGu_m : Measurable (Function.uncurry Gu) := by
    have heq : Function.uncurry Gu = fun p : ℝ × ℝ => (if p.1 ∈ Icc s₀ S then y.cVelOn ν (Icc s₀ S) p.1 else 0) *
        (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then dilOp ((y.state p.1).cutVu ν ρ χ F) p.2 else 0) := by
      ext ⟨t, x⟩; by_cases htx : t ∈ Icc s₀ S ∧ 0 < x
      · simp only [Function.uncurry, Gu, ite_eq_left htx, ite_eq_left htx.1]
      · simp only [Function.uncurry, Gu, ite_eq_right htx, mul_zero]
    rw [heq]; exact (hreg_all.hm_cVel.comp measurable_fst).mul hreg_all.hm_DVu
  have hGv_m : Measurable (Function.uncurry Gv) := by
    have heq : Function.uncurry Gv = fun p : ℝ × ℝ => (if p.1 ∈ Icc s₀ S then y.cVelOn ν (Icc s₀ S) p.1 else 0) *
        (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then dilOp ((y.state p.1).cutVv ν ρ χ T) p.2 else 0) := by
      ext ⟨t, x⟩; by_cases htx : t ∈ Icc s₀ S ∧ 0 < x
      · simp only [Function.uncurry, Gv, ite_eq_left htx, ite_eq_left htx.1]
      · simp only [Function.uncurry, Gv, ite_eq_right htx, mul_zero]
    rw [heq]; exact (hreg_all.hm_cVel.comp measurable_fst).mul hreg_all.hm_DVv
  have hG_bds : ∀ t ∈ Icc s₀ S,
      let at' := refA ν (y.β t)
      let Pt := refP ν (y.β t)
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_in.eval at' * Real.exp (c_A1 * at') ∧
      ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_in.eval at' * Real.exp (c_A1 * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 4 := by
    intro t ht
    have hβt := hβ_min t ht
    set at' := refA ν (y.β t)
    set Pt := refP ν (y.β t)
    set Δt := deltaScale M₀ ρ at' (y.β t)
    set St := PF.five (y.β t) hβt
    have hFt := hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
    have hPt0 : 0 < Pt := by linarith only [hPt8]
    have hβ0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))]
    have hΔ0 : 0 < Δt := mul_pos (PosPoly.eval_pos M₀ hat0.le) (Real.rpow_pos_of_pos hβ0 _)
    have hcut_nn : 0 ≤ cutPoint C.Kin Pt := by
      unfold cutPoint
      have hlogP8 : 8 ≤ Real.log Pt := by
        have h1' : Real.exp 8 ≤ Pt := by
          have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
          have := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num : 8 ≠ 0)
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hPt8]
        have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
      have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
      linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] : 0 ≤ C.Kin * Real.log Pt - innerC0) hPt0.le]
    have hph_t := hph_all t ht hβt
    have hsc_t := hsc_all t ht
    have hT := hTube t ht hβt
    have hpin_t := hpin (y.β t) hβt ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    have hDV_eq := (hreg_all.reg_W t ht hβt).2.2
    -- 1. Bound `|c_t| ≤ Nc_core(at') * Nfrak(at') * Δt`
    have hc_bd : |y.cVelOn ν (Icc s₀ S) t| ≤ Nc_core.eval at' * Nfrak.eval at' * Δt := by
      have h1 : |y.cVelOn ν (Icc s₀ S) t| ≤ Nς.eval at' *
          ((tp.CZ.eval at' + (tp.K.eval at' + Nb.eval at' * tp.Qstar.eval at') + tp.CD.eval at') * Δt +
            (y.state t).eps ν ρ) :=
        (le_add_of_nonneg_right (abs_nonneg _)).trans hph_t.2.2.2
      have hε_Δ : (y.state t).eps ν ρ ≤ (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹ * Δt :=
        hsc_t.2.2.2.2.2.1.trans ((mul_le_mul_of_nonneg_left hsc_t.2.1 (by have := Ng.eval_nonneg hat0.le; positivity)).trans_eq (by ring))
      have hNς := Nς.eval_nonneg hat0.le
      have hNb := Nb.eval_nonneg hat0.le
      have hNg := Ng.eval_nonneg hat0.le
      have hCD := tp.CD.eval_nonneg hat0.le; have hCZ := tp.CZ.eval_nonneg hat0.le
      have hK := tp.K.eval_nonneg hat0.le; have hQ := tp.Qstar.eval_nonneg hat0.le
      have h1_Nfrak : 1 ≤ Nfrak.eval at' := by
        dsimp only [Nfrak]; simp only [PosPoly.eval_add, PosPoly.eval_const]; linarith only [hCD, hCZ, hK, hQ]
      have hcore_le : (tp.CZ.eval at' + (tp.K.eval at' + Nb.eval at' * tp.Qstar.eval at') + tp.CD.eval at') +
          (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹ ≤
          (1 + Nb.eval at' + (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹) * Nfrak.eval at' := by
        have hNfeq : Nfrak.eval at' = 1 + tp.CD.eval at' + tp.CZ.eval at' + tp.K.eval at' + tp.Qstar.eval at' := by
          dsimp only [Nfrak]; simp only [PosPoly.eval_add, PosPoly.eval_const]; ring
        rw [hNfeq]
        have h1' : 0 ≤ (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹ := mul_nonneg (by positivity) (inv_nonneg.mpr M₀.pos_zero.le)
        nlinarith only [hNb, hCD, hCZ, hK, hQ, h1']
      have hNc_eq : Nc_core.eval at' = Nς.eval at' * (1 + Nb.eval at' + (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹) := by
        dsimp only [Nc_core]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
      rw [hNc_eq]
      have hε' := mul_le_mul_of_nonneg_left hε_Δ hNς
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcore_le hΔ0.le) hNς
      linarith only [h1, hε', hmul]
    -- 2. Bound `prepFnNorm` and pointwise envelope of `dilOp (cutVu/v)` via `dilOp V = dilOp W + q_w dilOp χ_w + q_a dilOp χ_a`!
    set qw := (y.state t).modeQ PF ρ χ F T hβt .weak
    set qa := (y.state t).modeQ PF ρ χ F T hβt .amp
    have hw_mem : ModeIdx.weak ∈ centralModes := by simp [centralModes]
    have ha_mem : ModeIdx.amp ∈ centralModes := by simp [centralModes]
    have hq_bd : |qw| + |qa| ≤ tp.Qstar.eval at' * Pt * Δt := hT.2.2.2.2.2.2.1
    have hDW_pt : ∀ x ≥ 0, |dilOp ((y.state t).filtWu PF ρ χ F T hβt) x| + |dilOp ((y.state t).filtWv PF ρ χ F T hβt) x| ≤
        tp.CD.eval at' * Pt * Δt * (1 + x) ^ 4 := hT.2.1
    have hDchi_pt : ∀ i ∈ centralModes, ∀ x ≥ 0, |dilOp (St.chiU i) x| + |dilOp (St.chiV i) x| ≤
        Npin.eval at' * (1 + x) ^ 4 := fun i hi x hx =>
      (hpin_t i hi).2.2.1 x hx |>.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num : 3 ≤ 4))
        (Npin.eval_nonneg hat0.le))
    have hDV_pt : ∀ x ≥ 0, |dilOp ((y.state t).cutVu ν ρ χ F) x| + |dilOp ((y.state t).cutVv ν ρ χ T) x| ≤
        (1 + Npin.eval at') * Nfrak.eval at' * Pt * Δt * (1 + x) ^ 4 := fun x hx => by
      rw [(hDV_eq x hx).1, (hDV_eq x hx).2]
      have htu := (abs_add_le (dilOp ((y.state t).filtWu PF ρ χ F T hβt) x + qw * dilOp (St.chiU .weak) x)
        (qa * dilOp (St.chiU .amp) x)).trans (add_le_add (abs_add_le _ _) le_rfl)
      have htv := (abs_add_le (dilOp ((y.state t).filtWv PF ρ χ F T hβt) x + qw * dilOp (St.chiV .weak) x)
        (qa * dilOp (St.chiV .amp) x)).trans (add_le_add (abs_add_le _ _) le_rfl)
      rw [abs_mul, abs_mul] at htu htv
      have hw1 := mul_le_mul_of_nonneg_left (hDchi_pt .weak hw_mem x hx) (abs_nonneg qw)
      have ha1 := mul_le_mul_of_nonneg_left (hDchi_pt .amp ha_mem x hx) (abs_nonneg qa)
      have hq1 := mul_le_mul_of_nonneg_right hq_bd (mul_nonneg (Npin.eval_nonneg hat0.le) (pow_nonneg (show 0 ≤ 1 + x by linarith only [hx]) 4))
      have hDW1 := hDW_pt x hx
      have hNfeq : Nfrak.eval at' = 1 + tp.CD.eval at' + tp.CZ.eval at' + tp.K.eval at' + tp.Qstar.eval at' := by
        dsimp only [Nfrak]; simp only [PosPoly.eval_add, PosPoly.eval_const]; ring
      have hNpin_nn := Npin.eval_nonneg hat0.le
      have hCD_nn := tp.CD.eval_nonneg hat0.le; have hCZ_nn := tp.CZ.eval_nonneg hat0.le
      have hK_nn := tp.K.eval_nonneg hat0.le; have hQ_nn := tp.Qstar.eval_nonneg hat0.le
      have hfac : (tp.CD.eval at' + tp.Qstar.eval at' * Npin.eval at') ≤ (1 + Npin.eval at') * Nfrak.eval at' := by
        rw [hNfeq]; nlinarith only [hNpin_nn, hCD_nn, hCZ_nn, hK_nn, hQ_nn]
      have hmul := mul_le_mul_of_nonneg_right hfac (mul_nonneg (mul_nonneg hPt0.le hΔ0.le) (pow_nonneg (show 0 ≤ 1 + x by linarith only [hx]) 4))
      linarith only [htu, htv, hw1, ha1, hq1, hDW1, hmul]
    have hDV_prep : prepFnNorm at' Pt C.H C.Jsp C.Kin
        (dilOp ((y.state t).cutVu ν ρ χ F)) (dilOp ((y.state t).cutVv ν ρ χ T)) ≤
        Ndv_core.eval at' * Nfrak.eval at' * Pt * Δt := by
      -- Since `prepFnNorm` only evaluates on `x ≥ 0`, replace `dilOp V` with `dilOp W + qw * dilOp χ_w + qa * dilOp χ_a`!
      let fWu := dilOp ((y.state t).filtWu PF ρ χ F T hβt)
      let fWv := dilOp ((y.state t).filtWv PF ρ χ F T hβt)
      let fCu := fun x => qw * dilOp (St.chiU .weak) x + qa * dilOp (St.chiU .amp) x
      let fCv := fun x => qw * dilOp (St.chiV .weak) x + qa * dilOp (St.chiV .amp) x
      have heq_prep : prepFnNorm at' Pt C.H C.Jsp C.Kin (dilOp ((y.state t).cutVu ν ρ χ F)) (dilOp ((y.state t).cutVv ν ρ χ T)) =
          prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => fWu x + fCu x) (fun x => fWv x + fCv x) := by
        unfold prepFnNorm prepNorm
        have h1 : (∫ x in Ioi (0 : ℝ), (dilOp ((y.state t).cutVu ν ρ χ F) x ^ 2 + dilOp ((y.state t).cutVv ν ρ χ T) x ^ 2) * gw at' x) =
            ∫ x in Ioi (0 : ℝ), ((fWu x + fCu x) ^ 2 + (fWv x + fCv x) ^ 2) * gw at' x :=
          setIntegral_congr_fun measurableSet_Ioi fun x hx => by
            dsimp only [fWu, fWv, fCu, fCv]; rw [(hDV_eq x (le_of_lt hx)).1, (hDV_eq x (le_of_lt hx)).2]; ring
        have h2 : (fun x => |dilOp ((y.state t).cutVu ν ρ χ F) x| + |dilOp ((y.state t).cutVv ν ρ χ T) x|) '' Icc (0 : ℝ) 3 =
            (fun x => |fWu x + fCu x| + |fWv x + fCv x|) '' Icc (0 : ℝ) 3 := by
          ext z; simp only [mem_image, mem_Icc]; constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
            dsimp only [fWu, fWv, fCu, fCv] <;> rw [(hDV_eq x hx.1).1, (hDV_eq x hx.1).2, add_assoc, add_assoc]
        have h3 : (fun x => (1 + x) ^ (-C.Jsp) * |dilOp ((y.state t).cutVu ν ρ χ F) x|) '' Ici (1 + (C.Kin * Real.log Pt - innerC0) / Pt) =
            (fun x => (1 + x) ^ (-C.Jsp) * |fWu x + fCu x|) '' Ici (1 + (C.Kin * Real.log Pt - innerC0) / Pt) := by
          ext z; simp only [mem_image, mem_Ici]; constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
            dsimp only [fWu, fCu] <;> rw [(hDV_eq x (hcut_nn.trans hx)).1, add_assoc]
        rw [h1, h2, h3]
      rw [heq_prep]
      -- `MemLp` and `IsPrepFinite` for `fW` and `fC`
      have hm_fWu : Measurable fWu := (measurable_id.mul (measurable_deriv _)).neg
      have hm_fWv : Measurable fWv := (measurable_id.mul (measurable_deriv _)).neg
      have hmem_fWu : MemLp (fun x => (fWu x : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := tp.CD.eval at' * Pt * Δt) hat0 4 hm_fWu fun x hx =>
          by linarith only [hDW_pt x hx, abs_nonneg (fWv x)]
      have hmem_fWv : MemLp (fun x => (fWv x : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := tp.CD.eval at' * Pt * Δt) hat0 4 hm_fWv fun x hx =>
          by linarith only [hDW_pt x hx, abs_nonneg (fWu x)]
      have hm_dchi : ∀ i ∈ centralModes, Measurable (dilOp (St.chiU i)) ∧ Measurable (dilOp (St.chiV i)) := fun i _ =>
        ⟨(measurable_id.mul (measurable_deriv _)).neg, (measurable_id.mul (measurable_deriv _)).neg⟩
      have hmem_dchi : ∀ i ∈ centralModes,
          MemLp (fun x => (dilOp (St.chiU i) x : ℂ)) 2 (ouMeasure at') ∧
          MemLp (fun x => (dilOp (St.chiV i) x : ℂ)) 2 (ouMeasure at') := fun i hi =>
        ⟨memLp_ouMeasure_of_poly_bound (M := Npin.eval at') hat0 4 (hm_dchi i hi).1 fun x hx =>
            by linarith only [hDchi_pt i hi x hx, abs_nonneg (dilOp (St.chiV i) x)],
         memLp_ouMeasure_of_poly_bound (M := Npin.eval at') hat0 4 (hm_dchi i hi).2 fun x hx =>
            by linarith only [hDchi_pt i hi x hx, abs_nonneg (dilOp (St.chiU i) x)]⟩
      have hmem_fCu : MemLp (fun x => (fCu x : ℂ)) 2 (ouMeasure at') := by
        have heq : (fun x => (fCu x : ℂ)) = fun x => (qw : ℂ) * (dilOp (St.chiU .weak) x : ℂ) + (qa : ℂ) * (dilOp (St.chiU .amp) x : ℂ) := by
          funext x; dsimp only [fCu]; push_cast; ring
        rw [heq]; exact ((hmem_dchi .weak hw_mem).1.const_mul (qw : ℂ)).add ((hmem_dchi .amp ha_mem).1.const_mul (qa : ℂ))
      have hmem_fCv : MemLp (fun x => (fCv x : ℂ)) 2 (ouMeasure at') := by
        have heq : (fun x => (fCv x : ℂ)) = fun x => (qw : ℂ) * (dilOp (St.chiV .weak) x : ℂ) + (qa : ℂ) * (dilOp (St.chiV .amp) x : ℂ) := by
          funext x; dsimp only [fCv]; push_cast; ring
        rw [heq]; exact ((hmem_dchi .weak hw_mem).2.const_mul (qw : ℂ)).add ((hmem_dchi .amp ha_mem).2.const_mul (qa : ℂ))
      have hfin_W : IsPrepFinite Pt C.Jsp C.Kin fWu fWv :=
        isPrepFinite_of_poly_bound (k := 4) (by have := tp.CD.eval_nonneg hat0.le; positivity)
          (by norm_num; linarith only [C.hJsp]) hcut_nn hDW_pt
      have hfin_chi : ∀ i ∈ centralModes, IsPrepFinite Pt C.Jsp C.Kin (dilOp (St.chiU i)) (dilOp (St.chiV i)) := fun i hi =>
        isPrepFinite_of_poly_bound (k := 4) (Npin.eval_nonneg hat0.le) (by norm_num; linarith only [C.hJsp]) hcut_nn (hDchi_pt i hi)
      have hfin_qw : IsPrepFinite Pt C.Jsp C.Kin (fun x => qw * dilOp (St.chiU .weak) x) (fun x => qw * dilOp (St.chiV .weak) x) :=
        isPrepFinite_of_poly_bound (M := |qw| * Npin.eval at') (k := 4) (by have := Npin.eval_nonneg hat0.le; positivity)
          (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
            rw [abs_mul, abs_mul, ← mul_add]; exact (mul_le_mul_of_nonneg_left (hDchi_pt .weak hw_mem x hx) (abs_nonneg qw)).trans_eq (by ring)
      have hfin_qa : IsPrepFinite Pt C.Jsp C.Kin (fun x => qa * dilOp (St.chiU .amp) x) (fun x => qa * dilOp (St.chiV .amp) x) :=
        isPrepFinite_of_poly_bound (M := |qa| * Npin.eval at') (k := 4) (by have := Npin.eval_nonneg hat0.le; positivity)
          (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
            rw [abs_mul, abs_mul, ← mul_add]; exact (mul_le_mul_of_nonneg_left (hDchi_pt .amp ha_mem x hx) (abs_nonneg qa)).trans_eq (by ring)
      have hfin_C : IsPrepFinite Pt C.Jsp C.Kin fCu fCv :=
        isPrepFinite_of_poly_bound (M := (|qw| + |qa|) * Npin.eval at') (k := 4) (by have := Npin.eval_nonneg hat0.le; positivity)
          (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
            have h1 := add_le_add (abs_add_le (qw * dilOp (St.chiU .weak) x) (qa * dilOp (St.chiU .amp) x))
              (abs_add_le (qw * dilOp (St.chiV .weak) x) (qa * dilOp (St.chiV .amp) x))
            rw [abs_mul, abs_mul, abs_mul, abs_mul] at h1
            have hw1 := mul_le_mul_of_nonneg_left (hDchi_pt .weak hw_mem x hx) (abs_nonneg qw)
            have ha1 := mul_le_mul_of_nonneg_left (hDchi_pt .amp ha_mem x hx) (abs_nonneg qa)
            linarith only [h1, hw1, ha1]
      have hprep_W : prepFnNorm at' Pt C.H C.Jsp C.Kin fWu fWv ≤ tp.CD.eval at' * Pt * Δt := by
        have h1 : fWu = fun x => (Pt * Δt) * (fWu x / (Pt * Δt)) := by funext x; field_simp [hPt0.ne', hΔ0.ne']
        have h2 : fWv = fun x => (Pt * Δt) * (fWv x / (Pt * Δt)) := by funext x; field_simp [hPt0.ne', hΔ0.ne']
        have hfin_Wdiv : IsPrepFinite Pt C.Jsp C.Kin (fun x => fWu x / (Pt * Δt)) (fun x => fWv x / (Pt * Δt)) :=
          isPrepFinite_of_poly_bound (k := 4) (tp.CD.eval_nonneg hat0.le) (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
            rw [abs_div, abs_div, abs_of_pos (mul_pos hPt0 hΔ0), ← add_div]
            exact (div_le_div_of_nonneg_right (hDW_pt x hx) (mul_pos hPt0 hΔ0).le).trans_eq (by field_simp [hPt0.ne', hΔ0.ne'])
        rw [h1, h2]
        have hsm := prepFnNorm_smul_le (a := at') (H := C.H) (c := Pt * Δt) hPt0.le hcut_nn hfin_Wdiv
        rw [abs_of_pos (mul_pos hPt0 hΔ0)] at hsm
        have hT1 := hT.1; simp only [state_a_eq, state_P_eq] at hT1
        exact hsm.trans ((mul_le_mul_of_nonneg_left hT1 (mul_pos hPt0 hΔ0).le).trans_eq (by ring))
      have hprep_C : prepFnNorm at' Pt C.H C.Jsp C.Kin fCu fCv ≤ 2 * Npin.eval at' * tp.Qstar.eval at' * Pt * Δt := by
        have hmem_qwU : MemLp (fun x => ((qw * dilOp (St.chiU .weak) x : ℝ) : ℂ)) 2 (ouMeasure at') := by
          have heq : (fun x => ((qw * dilOp (St.chiU .weak) x : ℝ) : ℂ)) = fun x => (qw : ℂ) * (dilOp (St.chiU .weak) x : ℂ) := by funext x; push_cast; rfl
          rw [heq]; exact (hmem_dchi .weak hw_mem).1.const_mul (qw : ℂ)
        have hmem_qwV : MemLp (fun x => ((qw * dilOp (St.chiV .weak) x : ℝ) : ℂ)) 2 (ouMeasure at') := by
          have heq : (fun x => ((qw * dilOp (St.chiV .weak) x : ℝ) : ℂ)) = fun x => (qw : ℂ) * (dilOp (St.chiV .weak) x : ℂ) := by funext x; push_cast; rfl
          rw [heq]; exact (hmem_dchi .weak hw_mem).2.const_mul (qw : ℂ)
        have hmem_qaU : MemLp (fun x => ((qa * dilOp (St.chiU .amp) x : ℝ) : ℂ)) 2 (ouMeasure at') := by
          have heq : (fun x => ((qa * dilOp (St.chiU .amp) x : ℝ) : ℂ)) = fun x => (qa : ℂ) * (dilOp (St.chiU .amp) x : ℂ) := by funext x; push_cast; rfl
          rw [heq]; exact (hmem_dchi .amp ha_mem).1.const_mul (qa : ℂ)
        have hmem_qaV : MemLp (fun x => ((qa * dilOp (St.chiV .amp) x : ℝ) : ℂ)) 2 (ouMeasure at') := by
          have heq : (fun x => ((qa * dilOp (St.chiV .amp) x : ℝ) : ℂ)) = fun x => (qa : ℂ) * (dilOp (St.chiV .amp) x : ℂ) := by funext x; push_cast; rfl
          rw [heq]; exact (hmem_dchi .amp ha_mem).2.const_mul (qa : ℂ)
        have hadd := prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le hcut_nn hmem_qwU hmem_qwV hmem_qaU hmem_qaV hfin_qw hfin_qa
        have hsmw := (prepFnNorm_smul_le (a := at') (H := C.H) (c := qw) hPt0.le hcut_nn (hfin_chi .weak hw_mem)).trans
          (mul_le_mul_of_nonneg_left (hpin_t .weak hw_mem).1 (abs_nonneg qw))
        have hsma := (prepFnNorm_smul_le (a := at') (H := C.H) (c := qa) hPt0.le hcut_nn (hfin_chi .amp ha_mem)).trans
          (mul_le_mul_of_nonneg_left (hpin_t .amp ha_mem).1 (abs_nonneg qa))
        have hqmul := mul_le_mul_of_nonneg_right hq_bd (Npin.eval_nonneg hat0.le)
        linarith only [hadd, hsmw, hsma, hqmul]
      have htot := prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le hcut_nn hmem_fWu hmem_fWv hmem_fCu hmem_fCv hfin_W hfin_C
      have hNdv_eq : Ndv_core.eval at' = 8 * (1 + Npin.eval at') := by
        dsimp only [Ndv_core]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
      have hNfeq : Nfrak.eval at' = 1 + tp.CD.eval at' + tp.CZ.eval at' + tp.K.eval at' + tp.Qstar.eval at' := by
        dsimp only [Nfrak]; simp only [PosPoly.eval_add, PosPoly.eval_const]; ring
      rw [hNdv_eq]
      have hCD_nn := tp.CD.eval_nonneg hat0.le; have hCZ_nn := tp.CZ.eval_nonneg hat0.le
      have hK_nn := tp.K.eval_nonneg hat0.le; have hQ_nn := tp.Qstar.eval_nonneg hat0.le
      have hNpin_nn := Npin.eval_nonneg hat0.le
      have hcoeff : 2 * tp.CD.eval at' + 4 * Npin.eval at' * tp.Qstar.eval at' ≤ 8 * (1 + Npin.eval at') * Nfrak.eval at' := by
        rw [hNfeq]; nlinarith only [hCD_nn, hCZ_nn, hK_nn, hQ_nn, hNpin_nn]
      have hmul := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hPt0.le hΔ0.le)
      linarith only [htot, hprep_W, hprep_C, hmul]
    -- 3. Combine `|c_t|` and `dilOp V_t`, converting `Pt * Δt^2` to `exp (c_A1 * at')`!
    have hPΔ2_exp : Pt * Δt ^ 2 ≤ NrpP.eval at' * NrpΔ.eval at' * M₀.eval at' ^ 2 * Real.exp (c_A1 * at') := by
      have h1P := (hrpP (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))).2.2.1
      rw [Real.rpow_one] at h1P
      have h1Δ := (hrpΔ (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))).1
      have hΔsq : Δt ^ 2 = M₀.eval at' ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) := by
        unfold Δt deltaScale; rw [mul_pow, sq ((y.β t) ^ (1 - pExp ρ)), ← Real.rpow_add hβ0]; congr 2; ring
      rw [hΔsq]
      have hmul := mul_le_mul h1P h1Δ (Real.rpow_nonneg hβ0.le _) (mul_nonneg (NrpP.eval_nonneg hat0.le) (Real.exp_pos _).le)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (sq_nonneg (M₀.eval at'))
      have hexp : Real.exp ((1 / 2 : ℝ) * at') * Real.exp (((2 - 2 * pExp ρ) / 2) * at') = Real.exp (c_A1 * at') := by
        rw [← Real.exp_add]; congr 1; dsimp only [c_A1]; ring
      refine (le_of_eq (by ring : Pt * (M₀.eval at' ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ)) = M₀.eval at' ^ 2 * (Pt * (y.β t) ^ (2 - 2 * pExp ρ)))).trans
        (hmul2.trans_eq (by rw [← hexp]; ring))
    have hNin_eq : N_in.eval at' = Nc_core.eval at' * Ndv_core.eval at' * (Nfrak.eval at' * Nfrak.eval at') *
        (NrpP.eval at' * NrpΔ.eval at' * (M₀.eval at' * M₀.eval at')) := by
      dsimp only [N_in]; simp only [PosPoly.eval_mul]; ring
    have hG_eq_nn : ∀ x ≥ 0,
        Gu t x = y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x ∧
        Gv t x = y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x := fun x hx => by
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · exact ⟨by simp [Gu, dilOp], by simp [Gv, dilOp]⟩
      · exact ⟨by simp only [Gu, ite_eq_left (And.intro ht hxpos)], by simp only [Gv, ite_eq_left (And.intro ht hxpos)]⟩
    have hfin_DV : IsPrepFinite Pt C.Jsp C.Kin (dilOp ((y.state t).cutVu ν ρ χ F)) (dilOp ((y.state t).cutVv ν ρ χ T)) :=
      isPrepFinite_of_poly_bound (k := 4) (by have := Npin.eval_nonneg hat0.le; have := Nfrak.eval_nonneg hat0.le; positivity)
        (by norm_num; linarith only [C.hJsp]) hcut_nn hDV_pt
    have hNc_nn := Nc_core.eval_nonneg hat0.le
    have hNdv_nn := Ndv_core.eval_nonneg hat0.le
    have hNf_nn := Nfrak.eval_nonneg hat0.le
    constructor
    · rw [prepFnNorm_congr_nonneg hcut_nn hG_eq_nn]
      have hsm := prepFnNorm_smul_le (a := at') (H := C.H) (c := y.cVelOn ν (Icc s₀ S) t) hPt0.le hcut_nn hfin_DV
      have h1 := hsm.trans (mul_le_mul hc_bd hDV_prep (prepFnNorm_nonneg hPt0.le hcut_nn _ _) (by positivity))
      have h2 := mul_le_mul_of_nonneg_left hPΔ2_exp (by positivity : 0 ≤ Nc_core.eval at' * Ndv_core.eval at' * (Nfrak.eval at' * Nfrak.eval at'))
      rw [hNin_eq]; linarith only [h1, h2]
    · intro x hx
      rw [(hG_eq_nn x hx).1, (hG_eq_nn x hx).2, Real.rpow_zero, mul_one, abs_mul, abs_mul, ← mul_add]
      have h1 := mul_le_mul hc_bd (hDV_pt x hx) (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      have h18 : (1 + Npin.eval at') ≤ Ndv_core.eval at' := by
        dsimp only [Ndv_core]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
        have := Npin.eval_nonneg hat0.le; linarith only [this]
      have h2 := mul_le_mul_of_nonneg_left hPΔ2_exp (by positivity : 0 ≤ Nc_core.eval at' * Ndv_core.eval at' * (Nfrak.eval at' * Nfrak.eval at') * (1 + x) ^ 4)
      have h3 : (Nc_core.eval at' * Nfrak.eval at' * Δt) * ((1 + Npin.eval at') * Nfrak.eval at' * Pt * Δt * (1 + x) ^ 4) ≤
          (Nc_core.eval at' * Ndv_core.eval at' * (Nfrak.eval at' * Nfrak.eval at') * (1 + x) ^ 4) * (Pt * Δt ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left h18 (by positivity : 0 ≤ Nc_core.eval at' * Nfrak.eval at' * Nfrak.eval at' * (Pt * Δt ^ 2) * (1 + x) ^ 4)
        linarith only [hm]
      rw [hNin_eq]; linarith only [h1, h2, h3]
  have hres := (hpr y s₀ S Gu Gv hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀))))
    hH1 hGu_m hGv_m hG_bds s hs hβs).2
  -- Transfer `Gu, Gv` to un-indicated `cVel * dilOp V` on `Icc s₀ S` and convert `exp(c_A1 * as)` to `thetaCore * frakC * Δs`!
  set as := refA ν (y.β s)
  set Ps := refP ν (y.β s)
  set Δs := deltaScale M₀ ρ as (y.β s)
  set Ss := PF.five (y.β s) hβs
  have hFs := hF (y.β s) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have hPs0 : 0 < Ps := by linarith only [hFs.2.2.2.1]
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hBs0 : 0 < (y.state s).B ρ := Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (hctx.K_pos s hs))) _
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hΔ_tc : Δs ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_delta (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hexp_s : Real.exp (c_A1 * as) ≤ NrpP.eval as * NrpΔ.eval as * (M₀.coeff 0)⁻¹ ^ 2 * Ps * Δs ^ 2 := by
    have h1P := (hrpP (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))).2.2.2
    rw [Real.rpow_one] at h1P
    have h1Δ := (hrpΔ (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))).2.1
    have hM0_le : M₀.coeff 0 ≤ M₀.eval as := by
      have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      simpa [PosPoly.eval] using Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg has0.le j)) h0
    have hβΔ : (y.β s) ^ (2 - 2 * pExp ρ) ≤ (M₀.coeff 0)⁻¹ ^ 2 * Δs ^ 2 := by
      have hsq : (y.β s) ^ (2 - 2 * pExp ρ) = ((y.β s) ^ (1 - pExp ρ)) ^ 2 := by
        rw [sq, ← Real.rpow_add hβs0]; congr 1; ring
      have h1 : (y.β s) ^ (1 - pExp ρ) ≤ (M₀.coeff 0)⁻¹ * Δs := by
        have hΔlo : M₀.coeff 0 * (y.β s) ^ (1 - pExp ρ) ≤ Δs := mul_le_mul_of_nonneg_right hM0_le (Real.rpow_nonneg hβs0.le _)
        have := mul_le_mul_of_nonneg_left hΔlo (inv_nonneg.mpr M₀.pos_zero.le)
        rwa [← mul_assoc, inv_mul_cancel₀ M₀.pos_zero.ne', one_mul] at this
      rw [hsq, ← mul_pow]; exact pow_le_pow_left₀ (Real.rpow_nonneg hβs0.le _) h1 2
    have hexp : Real.exp (c_A1 * as) = Real.exp ((1 / 2 : ℝ) * as) * Real.exp (((2 - 2 * pExp ρ) / 2) * as) := by
      rw [← Real.exp_add]; congr 1; dsimp only [c_A1]; ring
    rw [hexp]
    have hm1 := mul_le_mul h1P (h1Δ.trans (mul_le_mul_of_nonneg_left hβΔ (NrpΔ.eval_nonneg has0.le)))
      (Real.exp_pos _).le (mul_nonneg (NrpP.eval_nonneg has0.le) hPs0.le)
    linarith only [hm1]
  have hNfin_eq : Nfin.eval as = Nout.eval as * NrpP.eval as * NrpΔ.eval as * (M₀.coeff 0)⁻¹ ^ 2 := by
    dsimp only [Nfin]; simp only [PosPoly.eval_mul, PosPoly.eval_const]; ring
  have hfr1 := (frakC_bounds tp has0.le).1
  have hcongr : Set.EqOn
      (projRowKernel PF ρ y s₀ s hβs Gu Gv)
      (projRowKernel PF ρ y s₀ s hβs
        (fun t x => y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x)
        (fun t x => y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x)) (Icc s₀ S) := fun t ht => by
    unfold projRowKernel
    have hpsi_eq : ∀ (h : βmin ≤ y.β t) (i : ModeIdx),
        (PF.five (y.β t) h).psiFn i (Gu t) (Gv t) =
        (PF.five (y.β t) h).psiFn i (fun x => y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x)
          (fun x => y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x) := fun h i => by
        unfold FiveModeData.psiFn
        refine congrArg (fun v : H2Space (refA ν (y.β t)) => ((PF.five (y.β t) h).psi i v).re) (Prod.ext ?_ ?_)
        · exact toLpOU_congr_pos fun x hx => by simp only [Gu, ite_eq_left (And.intro ht hx)]
        · exact toLpOU_congr_pos fun x hx => by simp only [Gv, ite_eq_left (And.intro ht hx)]
    refine congrArg (fun v : H2Space as =>
      ((y.factorJ ν ρ s₀ s / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t) (v, 0)) (Prod.ext ?_ ?_)
    · exact toLpOU_congr_pos fun x hx => by simp only [Gu, ite_eq_left (And.intro ht hx), hpsi_eq]
    · exact toLpOU_congr_pos fun x hx => by simp only [Gv, ite_eq_left (And.intro ht hx), hpsi_eq]
  refine ⟨hres.1.congr_fun hcongr measurableSet_Icc,
    hres.2.1.congr_fun (fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)) measurableSet_Icc,
    hres.2.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc, ?_, ?_⟩
  · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)]
    refine hres.2.2.2.1.trans ?_
    have h1 : Nout.eval as * Real.exp (c_A1 * as) / Ps ≤ Nfin.eval as * Δs ^ 2 := by
      have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_s (Nout.eval_nonneg has0.le)) hPs0.le
      refine hm.trans_eq ?_; rw [hNfin_eq]; field_simp [hPs0.ne']
    have h2 : Nfin.eval as * Δs ^ 2 ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs := by
      have hA := mul_le_mul_of_nonneg_right hΔ_tc hΔs0.le
      have hB := le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 hΔs0.le) hfr1
      have hC := mul_le_mul_of_nonneg_left (hA.trans hB) (Nfin.eval_nonneg has0.le)
      linarith only [hC]
    exact h1.trans h2
  · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)]
    refine hres.2.2.2.2.1.trans ?_
    have h1 : Nout.eval as * Real.exp (c_A1 * as) ≤ Nfin.eval as * Ps * Δs ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hexp_s (Nout.eval_nonneg has0.le)
      rw [hNfin_eq]; linarith only [hm]
    have h2 : Nfin.eval as * Ps * Δs ^ 2 ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs := by
      have hA := mul_le_mul_of_nonneg_right hΔ_tc (mul_pos hPs0 hΔs0).le
      have hB := le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 (mul_pos hPs0 hΔs0).le) hfr1
      have hC := mul_le_mul_of_nonneg_left (hA.trans hB) (Nfin.eval_nonneg has0.le)
      linarith only [hC]
    exact h1.trans h2

set_option maxHeartbeats 2400000 in
/-- **Row A2a (`Q_t(nonlinExp_t)`)**: splits into `nonlinExp_t` (bounded via `fimiv7_allpairinterface_of`)
minus `∑_{i ∈ centralModes} ψ_{i,t}(nonlinExp_t) * φ_{i,t}` (bounded via `prepared_row_with_proj_bound`
raw part + `psiFn_nonlinExp_eq_burnSource` + `Need.central_row_bounds`). -/
theorem interior_row_A2a_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : trajsourcev6_theorem_final_statement PF ρ C)
    (hBurn : fimiv7_allpairinterface_final_statement PF ρ C χ)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcr : M.central_row_bounds_static PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (_hH' : 0 < H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let f := projRowKernel PF ρ y s₀ s hβs
            (fun t x => nonlinExpU ν ρ χ F T (y.state t) x)
            (fun t x => nonlinExpV ν ρ χ F T (y.state t) x)
          IntegrableOn f (Icc s₀ S) ∧
          IntegrableOn (fun t => Ss.augYNorm C.M (f t)) (Icc s₀ S) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ S) ∧
          (∫ t in Icc s₀ S, Ss.augYNorm C.M (f t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
          (∫ t in Icc s₀ S, ‖(f t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨_, σap, Nburn, βap, hσap_pos, hβap_min, _, hap_q⟩ :=
    hBurn hχ M₀ Ng Nδ Nn Cstar S0 Ccap hCstar hS0 hCcap
  obtain ⟨Nap0, hap0⟩ := hap_q 0
  obtain ⟨βJ, _, hJ⟩ := factorJ_ratio_bounds PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng hσap_pos
  have hcr' := hcr; obtain ⟨Ncr, βcr, _, hcr_bd⟩ := hcr'
  have hFaRows' := hFaRows; obtain ⟨Nfa, βfa, _, hfa_bd, _⟩ := hFaRows'
  have hP34' := hP34; obtain ⟨N34, _, β34, _, _, _, _, _, _, h34_m, _, h34_meas⟩ := hP34'
  obtain ⟨βreg, _, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsc, _, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨NrpΔ, βrpΔ, _, hrpΔ⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (2 - 2 * pExp ρ)
  obtain ⟨NrpPh, βrpPh, _, hrpPh⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (-(1 / 2 : ℝ))
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  obtain ⟨βD, _, hD⟩ := Dyn.V.refDepth_bounds
  set C_A : ℝ := 1 + ((ρ : ℝ) * C.Kplus) ^ pExp ρ / (M₀.coeff 0) ^ 2
  have hCA_pos : 0 < C_A := by
    have hKp0 : 0 < (ρ : ℝ) * C.Kplus := mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (lt_of_lt_of_le C.hKminus_pos C.hKmp)
    have := M₀.pos_zero; positivity
  set c_m : ℝ := -(1 / 4 : ℝ) + (1 - pExp ρ)
  let N_m : PosPoly := (PosPoly.const (4 * C_A) (by positivity)).mul
    ((Ncr.mul Nburn).mul ((Nfa.add N34).mul ((M₀.mul M₀).mul (NrpΔ.mul NrpPh))))
  obtain ⟨Nout_m, βpr_m, _, hpr_m⟩ := prepared_row_with_proj_bound_final_le4 PF C hThm hcr hFaRows hP34 hρ hpν M₀ Ng N_m
    c_m 0 1 2 le_rfl one_pos (by norm_num)
  let Nfin : PosPoly := Nap0.add ((Nout_m.mul (NrpΔ.mul NrpPh)).mul (PosPoly.const ((M₀.coeff 0)⁻¹ ^ 2) (by have := M₀.pos_zero; positivity)))
  set βstar : ℝ := max (max (max βap βJ) (max βcr βfa))
    (max (max (max β34 βreg) (max βsc βrpΔ)) (max (max βrpPh βF) (max βpr_m (max (max βC βD) 16))))
  have hβstar_min : βmin ≤ βstar := hβap_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  set as := refA ν (y.β s)
  set Ps := refP ν (y.β s)
  set Ds := PF.coupled (y.β s) hβs
  set Ss := PF.five (y.β s) hβs
  set Δs := deltaScale M₀ ρ as (y.β s)
  set Bs := (y.state s).B ρ
  set Js := y.factorJ ν ρ s₀ s
  have hFs := hF (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hβs0 : 0 < y.β s := by
    linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hBs0 : 0 < Bs := Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (hctx.K_pos s hs))) _
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀
    (fun t ht => (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))
    hH1 hH2 hH3 hTube
  have hsc_all := hsc y s₀ S hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1
  have hap_all := hap0 F₀ T₀ F T τmax y s₀ S hctx
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hβ_min hH1 hH2
  have hJ_s := hJ y s₀ S hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 s hs
  have hDs_depth := hD ν hν (y.β s)
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))))
  -- Split `f t = fBurn t - fMod t` on `Icc s₀ S`
  let fBurn : ℝ → AugSpace as := rawRowKernel PF ρ y s₀ s hβs
    (fun t x => nonlinExpU ν ρ χ F T (y.state t) x) (fun t x => nonlinExpV ν ρ χ F T (y.state t) x)
  let Mu : ℝ → ℝ → ℝ := fun t x =>
    if t ∈ Icc s₀ S then if ht : βmin ≤ y.β t then
      ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (nonlinExpU ν ρ χ F T (y.state t))
        (nonlinExpV ν ρ χ F T (y.state t)) * (PF.five (y.β t) ht).phiU i x
    else 0 else 0
  let Mv : ℝ → ℝ → ℝ := fun t x =>
    if t ∈ Icc s₀ S then if ht : βmin ≤ y.β t then
      ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (nonlinExpU ν ρ χ F T (y.state t))
        (nonlinExpV ν ρ χ F T (y.state t)) * (PF.five (y.β t) ht).phiV i x
    else 0 else 0
  let fMod : ℝ → AugSpace as := fun t =>
    let rJ := Js / y.factorJ ν ρ s₀ t
    let src : H2Space as := (R10.toLpOU as (fun x => (Mu t x : ℂ)), R10.toLpOU as (fun x => (Mv t x : ℂ)))
    ((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t) (src, 0)
  -- 1. Uniform upper bound `√(profEvalE ν (y.β t) x) ≤ exp 5 * Pt` and lower bound on `√(Es x)` for `MemLp`
  have hsqrtE_hi : ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, √(profEvalE ν (y.β t) x) ≤ Real.exp 5 * refP ν (y.β t) := fun t ht x hx => by
    have hDt := hD ν hν (y.β t)
      ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))))
    have hPt0 : 0 < refP ν (y.β t) := by
      linarith only [(hF (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν).2.2.2.1]
    have hw_le : profW ν (y.β t) x ≤ 2 * Real.log (refP ν (y.β t)) + 10 :=
      (le_csSup hDt.1 ⟨x, hx, rfl⟩).trans (by linarith only [(abs_le.mp hDt.2.2.1).2])
    have hE_le : profEvalE ν (y.β t) x ≤ (Real.exp 5 * refP ν (y.β t)) ^ 2 := by
      unfold profEvalE
      refine (Real.exp_le_exp.mpr hw_le).trans_eq ?_
      rw [Real.exp_add, mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (5 : ℝ) = 10 by norm_num,
        mul_comm (2 : ℝ) (Real.log (refP ν (y.β t))), Real.exp_mul, Real.exp_log hPt0, Real.rpow_two, mul_comm]
    exact (Real.sqrt_le_sqrt hE_le).trans_eq (Real.sqrt_sq (by positivity))
  have hsqrtEs_lo : ∀ x ≥ 0, (√(profEvalE ν (y.β s) x))⁻¹ ≤ Real.exp ((Ps + 30) / 2) * (1 + x) := fun x hx => by
    have hlogPs_nn : 0 ≤ Real.log Ps := Real.log_nonneg hPs1
    have hw_lo : -(Ps + 30) - 2 * Real.log (1 + x) ≤ profW ν (y.β s) x := by
      rcases le_or_gt x 1 with hx1 | hx1
      · have hd := hDs_depth.2.2.2.2.1 x ⟨hx, hx1⟩
        unfold refDepth at hd
        have hs_lo := (abs_le.mp hDs_depth.2.2.1).1
        have hlog1x_nn : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith only [hx])
        linarith only [hd, hs_lo, hlogPs_nn, hlog1x_nn]
      · have hh := (abs_le.mp (hDs_depth.2.2.2.2.2 x hx1.le)).1
        linarith only [hh, hlogPs_nn, hPs0]
    have hE_ge : Real.exp (-(Ps + 30)) / (1 + x) ^ 2 ≤ profEvalE ν (y.β s) x := by
      unfold profEvalE
      refine le_trans (le_of_eq ?_) (Real.exp_le_exp.mpr hw_lo)
      symm
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (2 * Real.log (1 + x)), ← div_eq_mul_inv,
        mul_comm (2 : ℝ) (Real.log (1 + x)), Real.exp_mul,
        Real.exp_log (by linarith only [hx]), Real.rpow_two]
    have hsq_ge : Real.exp (-((Ps + 30) / 2)) / (1 + x) ≤ √(profEvalE ν (y.β s) x) := by
      have h1 : (Real.exp (-((Ps + 30) / 2)) / (1 + x)) ^ 2 = Real.exp (-(Ps + 30)) / (1 + x) ^ 2 := by
        rw [div_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      rw [← h1] at hE_ge
      exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hE_ge)
    have hinv := inv_anti₀ (by positivity : 0 < Real.exp (-((Ps + 30) / 2)) / (1 + x)) hsq_ge
    refine hinv.trans_eq ?_
    rw [inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm]
  -- Pointwise polynomial bound for `nonlinExpU/V` (and uniform bound over `Icc s₀ S`)
  have hburn_pt : ∀ t ∈ Icc s₀ S, ∀ x ≥ 0,
      |nonlinExpU ν ρ χ F T (y.state t) x| + |nonlinExpV ν ρ χ F T (y.state t) x| ≤
        (1 + ν⁻¹) * Real.exp 5 * Nburn.eval (refA ν (y.β t)) *
          (M₀.eval (refA ν (y.β t)) ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) +
            ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β t) ^ (-pExp ρ)) * refP ν (y.β t) ^ 3 * (1 + x) := fun t ht x hx => by
    have hapt := hap_all t ht (hβ_min t ht)
    have h1 := hapt.2.2.1 x hx
    simp only [state_a_eq, state_P_eq] at h1
    have hE := hsqrtE_hi t ht x hx
    have hnu : |nonlinExpU ν ρ χ F T (y.state t) x| = √(profEvalE ν (y.β t) x) * |burnDensity ν ρ χ F T (y.state t) x| := by
      unfold nonlinExpU; simp only [state_β_eq]; rw [abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hnv : |nonlinExpV ν ρ χ F T (y.state t) x| = ν⁻¹ * (√(profEvalE ν (y.β t) x) * |burnDensity ν ρ χ F T (y.state t) x|) := by
      unfold nonlinExpV; simp only [state_β_eq]; rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (by linarith only [PF.hν1])), abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    rw [hnu, hnv]
    have hmul := mul_le_mul hE h1 (abs_nonneg _) (by
      have := (hF (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν).2.2.2.1
      positivity)
    have hν0 : 0 < ν := by linarith only [PF.hν1]
    have hmul2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 1 + ν⁻¹ by positivity)
    refine le_trans (le_of_eq (by ring)) (hmul2.trans_eq (by ring))
  -- Continuity of `refA, refP, factorJ` on `Icc s₀ S`
  have hca : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, _, _, _, da, _, _, _, _, _, _, _, _⟩ :=
      hC (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))))) ν hν
    exact da.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hcP : ContinuousOn (fun t => refP ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, hPd, _⟩ := (hF (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν).2.2.2.2.2.2.2.2.2.2
    exact hPd.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hceps : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) := by
    refine chartPathCtx_continuousOn_eps hctx.toChartPathCtx (fun β hβ' => ?_) (fun t ht =>
      (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))))
    obtain ⟨_, _, _, _, da, _, _, _, _, dμ, _, _, _⟩ := hC β hβ' ν hν
    exact ⟨da.continuousAt, dμ.continuousAt⟩
  have hcJ : ContinuousOn (fun t => y.factorJ ν ρ s₀ t) (Icc s₀ S) := fun t ht =>
    (chartPathCtx_hasDerivWithinAt_factorJ hctx.s₀_lt_s₁ hceps ht).continuousWithinAt
  have hrJ_aesm : AEStronglyMeasurable (fun t => ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ)) (volume.restrict (Icc s₀ S)) :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.div hcJ fun t _ => (Real.exp_pos _).ne')).aestronglyMeasurable
      measurableSet_Icc
  have hcont_bp : ContinuousOn (fun t => (1 + ν⁻¹) * Real.exp 5 * Nburn.eval (refA ν (y.β t)) *
      (M₀.eval (refA ν (y.β t)) ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) +
        ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β t) ^ (-pExp ρ)) * refP ν (y.β t) ^ 3) (Icc s₀ S) :=
    (((continuousOn_const.mul (Nburn.continuous_eval.comp_continuousOn hca)).mul
      ((((M₀.continuous_eval.comp_continuousOn hca).pow 2).mul
          (hctx.cont_β.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne')).add
        (continuousOn_const.mul (hctx.cont_β.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne')))).mul
      (hcP.pow 3))
  obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_bp
  have hburn_unif : ∀ t ∈ Icc s₀ S, ∀ x ≥ 0,
      |nonlinExpU ν ρ χ F T (y.state t) x| + |nonlinExpV ν ρ χ F T (y.state t) x| ≤ max 0 Mb * (1 + x) := fun t ht x hx =>
    (hburn_pt t ht x hx).trans (mul_le_mul_of_nonneg_right
      (((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMb t ht)).trans (le_max_right 0 Mb)) (by linarith only [hx]))
  -- 2. Bound `fBurn` via `fimiv7_allpairinterface_of` + `factorJ_ratio_bounds`!
  have hm_NexpU := hreg_all.hm_NexpU
  have hm_NexpV := hreg_all.hm_NexpV
  have hm_yh := hreg_all.hm_yh
  have hm_modes := hreg_all.hm_modes
  have hprofW_m : ∀ t ∈ Icc s₀ S, Measurable (profW ν (y.β t)) := fun t ht => by
    have h1 := hm_yh.comp ((measurable_const (a := t)).prodMk measurable_id)
    have h2 : Measurable (fun x => (y.state t).yh ν x) := by simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using h1
    have heq : profW ν (y.β t) = fun x => (y.state t).yh ν x + (y.state t).Wh := by
      funext x; unfold ChartState.yh; simp only [state_β_eq]; ring
    rw [heq]; exact h2.add measurable_const
  have hburn_id : ∀ t ∈ Icc s₀ S,
      ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)),
        R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ))) : H2Space as) =
      R10.burnSource ν Ds.prof (R10.toLpOU as (fun x =>
        (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * burnDensity ν ρ χ F T (y.state t) x : ℂ))) := by
    intro t ht
    have hnu_m : Measurable (nonlinExpU ν ρ χ F T (y.state t)) := by
      simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hm_NexpU.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hnv_m : Measurable (nonlinExpV ν ρ χ F T (y.state t)) := by
      simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hm_NexpV.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hEs_m : Measurable (fun x => √(profEvalE ν (y.β s) x)) :=
      Real.continuous_sqrt.measurable.comp (Real.continuous_exp.measurable.comp (hprofW_m s hs))
    have hEp : ∀ β z, 0 < profEvalE ν β z := fun β z => Real.exp_pos _
    have hratio_eq : ∀ x : ℝ, √(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * burnDensity ν ρ χ F T (y.state t) x =
        -(nonlinExpU ν ρ χ F T (y.state t) x) / √(profEvalE ν (y.β s) x) := fun x => by
      unfold nonlinExpU; simp only [state_β_eq]
      rw [neg_neg, Real.sqrt_div (hEp _ _).le, div_mul_eq_mul_div]
    let rfn : ℝ → ℝ := fun x => √(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * burnDensity ν ρ χ F T (y.state t) x
    have hratio_m : Measurable rfn := by
      have h1 : rfn = fun x => -(nonlinExpU ν ρ χ F T (y.state t) x) / √(profEvalE ν (y.β s) x) := funext hratio_eq
      rw [h1]; exact hnu_m.neg.div hEs_m
    have hhu_mem : MemLp (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := max 0 Mb) has0 1 hnu_m fun x hx => by
        linarith only [hburn_unif t ht x hx, abs_nonneg (nonlinExpV ν ρ χ F T (y.state t) x)]
    have hhv_mem : MemLp (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := max 0 Mb) has0 1 hnv_m fun x hx => by
        linarith only [hburn_unif t ht x hx, abs_nonneg (nonlinExpU ν ρ χ F T (y.state t) x)]
    have hhr_mem0 : MemLp (fun x => (rfn x : ℂ)) 2 (ouMeasure as) := by
      refine memLp_ouMeasure_of_poly_bound (M := Real.exp ((Ps + 30) / 2) * max 0 Mb) has0 2 hratio_m fun x hx => ?_
      dsimp only [rfn]
      rw [hratio_eq, abs_div, abs_neg, abs_of_pos (Real.sqrt_pos.mpr (hEp _ _)), div_eq_mul_inv, mul_comm]
      have h1 := hsqrtEs_lo x hx
      have h2 : |nonlinExpU ν ρ χ F T (y.state t) x| ≤ max 0 Mb * (1 + x) := by
        linarith only [hburn_unif t ht x hx, abs_nonneg (nonlinExpV ν ρ χ F T (y.state t) x)]
      calc (√(profEvalE ν (y.β s) x))⁻¹ * |nonlinExpU ν ρ χ F T (y.state t) x|
          ≤ (Real.exp ((Ps + 30) / 2) * (1 + x)) * (max 0 Mb * (1 + x)) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = Real.exp ((Ps + 30) / 2) * max 0 Mb * (1 + x) ^ 2 := by ring
    have hrfn_eq : (fun x => (rfn x : ℂ)) =
        fun x => (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * burnDensity ν ρ χ F T (y.state t) x : ℂ) := by
      funext x; dsimp only [rfn]; push_cast; rfl
    have hhr_mem : MemLp (fun x => (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * burnDensity ν ρ χ F T (y.state t) x : ℂ)) 2 (ouMeasure as) :=
      hrfn_eq ▸ hhr_mem0
    set hLp : HSpace as := R10.toLpOU as (fun x => (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * burnDensity ν ρ χ F T (y.state t) x : ℂ))
    have hh_ae : (hLp : ℝ → ℂ) =ᵐ[ouMeasure as] fun x => (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * burnDensity ν ρ χ F T (y.state t) x : ℂ) := by
      dsimp only [hLp]; rw [R10.toLpOU_eq_of_memLp hhr_mem]; exact hhr_mem.coeFn_toLp
    have hu_ae : (R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure as]
        fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ) := by
      rw [R10.toLpOU_eq_of_memLp hhu_mem]; exact hhu_mem.coeFn_toLp
    have hv_ae : (R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure as]
        fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ) := by
      rw [R10.toLpOU_eq_of_memLp hhv_mem]; exact hhv_mem.coeFn_toLp
    have hSE_ae : ((Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) hLp : ℝ → ℂ) =ᵐ[ouMeasure as]
        fun x => ((√(Ds.prof.E x) : ℝ) : ℂ) * (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * burnDensity ν ρ χ F T (y.state t) x : ℂ) := by
      filter_upwards [Ds.prof.SE.op_ae (μ := ouMeasure as) hLp, hh_ae] with x h1 h2
      rw [h1, h2]; rfl
    have hsq_mul : ∀ x : ℝ, √(profEvalE ν (y.β s) x) * √(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) =
        √(profEvalE ν (y.β t) x) := fun x => by
      rw [← Real.sqrt_mul (hEp _ _).le, mul_div_cancel₀ _ (hEp _ _).ne']
    have h1 : R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)) = (R10.burnSource ν Ds.prof hLp).1 := by
      apply Lp.ext; unfold R10.burnSource
      filter_upwards [hu_ae, Lp.coeFn_neg (Ds.prof.SE.op hLp), hSE_ae, ouMeasure_ae_pos as] with x hux hneg hse hxpos
      rw [hux]; change (nonlinExpU ν ρ χ F T (y.state t) x : ℂ) = (-(Ds.prof.SE.op hLp) : HSpace as) x
      rw [hneg, Pi.neg_apply, hse, Ds.hE_eq, ← profEvalE_eq_profE hxpos.le,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
      refine congrArg Complex.ofReal ?_
      unfold nonlinExpU; simp only [state_β_eq]; rw [← mul_assoc, hsq_mul]
    have h2 : R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ)) = (R10.burnSource ν Ds.prof hLp).2 := by
      apply Lp.ext; unfold R10.burnSource
      filter_upwards [hv_ae, Lp.coeFn_smul ((ν : ℂ)⁻¹) (Ds.prof.SE.op hLp), hSE_ae, ouMeasure_ae_pos as] with x hvx hsm hse hxpos
      rw [hvx]; change (nonlinExpV ν ρ χ F T (y.state t) x : ℂ) = (((ν : ℂ)⁻¹ • Ds.prof.SE.op hLp : HSpace as)) x
      rw [hsm, Pi.smul_apply, smul_eq_mul, hse, Ds.hE_eq, ← profEvalE_eq_profE hxpos.le,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      refine congrArg Complex.ofReal ?_
      unfold nonlinExpV; simp only [state_β_eq]; rw [← mul_assoc (√(profEvalE ν (y.β s) x)), hsq_mul]; ring
    exact Prod.ext h1 h2
  have hPhi_dom : ∀ j ∈ unstableModes, Ss.PhiAug j ∈ SemigroupReal.augDom Ds.ha := fun j _ =>
    Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ (Ss.phi j).2 (Submodule.smul_mem _ _ Ss.hFa_dom), Submodule.mem_top⟩
  have hne_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), s - t ≠ 0 := by
    have hsing : volume ({s} : Set ℝ) = 0 := Real.volume_singleton
    have h1 : ∀ᵐ t ∂volume, t ∉ ({s} : Set ℝ) := by rw [ae_iff]; simp [hsing]
    filter_upwards [ae_restrict_of_ae h1] with t ht hst; exact ht (by simp [sub_eq_zero.mp hst])
  have hfBurn_m : AEStronglyMeasurable fBurn (volume.restrict (Icc s₀ S)) := by
    have hsrc_m := aestronglyMeasurable_toLpOU_pair_of_joint (s₀ := s₀) (S := S) (M := max 0 Mb) has0 1 hm_NexpU hm_NexpV fun t ht x hx => by
      simp only [ite_eq_left ht, pow_one]; exact hburn_unif t ht x hx
    have hsrc_c : AEStronglyMeasurable (fun t =>
        ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)),
          R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ))) : H2Space as))
        (volume.restrict (Icc s₀ S)) := by
      refine hsrc_m.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simp only [ite_eq_left ht]
    exact hrJ_aesm.smul (aestronglyMeasurable_splitKernel_of Ss s measurableSet_Icc (hsrc_c.prodMk aestronglyMeasurable_const))
  have hfBurn_dom : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), R10.pairFormDomain Ds.ha (fBurn t).1 := by
    filter_upwards [hne_ae] with t hne
    exact (splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _
  have hfBurn_Ym := aestronglyMeasurable_augYNorm_of_aestronglyMeasurable Ss C
    (by linarith only [hPs8]) (by linarith only [hPs8, innerC0_bounds.2]) hfBurn_m hfBurn_dom
  have hfBurn_Xm : AEStronglyMeasurable (fun t => ‖(fBurn t).1‖) (volume.restrict (Icc s₀ S)) :=
    (continuous_fst.comp_aestronglyMeasurable hfBurn_m).norm
  have hap_s := (hap_all s hs hβs).2.2.2.1
  have hap_s_bd : (∫ t in Icc s₀ S,
      |s - t| ^ 0 * Real.exp (σap * (y.state s).a ν * |s - t|) *
        (let ht := fun x => burnDensity ν ρ χ F T (y.state t) x
         let src : H2Space ((y.state s).a ν) := R10.burnSource ν (PF.coupled (y.β s) hβs).prof
           (R10.toLpOU ((y.state s).a ν) (fun x => (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * ht x : ℂ)))
         let out := Ss.splitKernel (s - t) (src, 0)
         Ss.augYNorm C.M out + ‖out.1‖)) ≤ Nap0.eval as * (Δs ^ 2 + Bs⁻¹) := by
    refine hap_s.2.trans_eq ?_
    simp only [state_a_eq, pow_zero, div_one]; rfl
  have hfBurn_pt : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)),
      Ss.augYNorm C.M (fBurn t) + ‖(fBurn t).1‖ ≤
        |s - t| ^ 0 * Real.exp (σap * (y.state s).a ν * |s - t|) *
          (let ht := fun x => burnDensity ν ρ χ F T (y.state t) x
           let src : H2Space ((y.state s).a ν) := R10.burnSource ν (PF.coupled (y.β s) hβs).prof
             (R10.toLpOU ((y.state s).a ν) (fun x => (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * ht x : ℂ)))
           let out := Ss.splitKernel (s - t) (src, 0)
           Ss.augYNorm C.M out + ‖out.1‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne_ae] with t ht hne
    rw [pow_zero, one_mul]
    have hr := hJ_s t ht
    have hid := hburn_id t ht
    have hhd := splitKernel_mem_pairFormDomain Ss hPhi_dom hne
      ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)),
        R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ))), 0)
    have hY := augYNorm_smul_le_of Ss C.M ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) hhd
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1] at hY
    change Ss.augYNorm C.M (fBurn t) ≤ (Js / y.factorJ ν ρ s₀ t) * Ss.augYNorm C.M (Ss.splitKernel (s - t)
        ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)),
          R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ))), 0)) at hY
    have hX : ‖(fBurn t).1‖ = (Js / y.factorJ ν ρ s₀ t) * ‖(Ss.splitKernel (s - t)
        ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)),
          R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ))), 0)).1‖ := by
      dsimp only [fBurn, rawRowKernel]
      rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    have hsum : Ss.augYNorm C.M (fBurn t) + ‖(fBurn t).1‖ ≤
        (Js / y.factorJ ν ρ s₀ t) * (Ss.augYNorm C.M (Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)),
            R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ))), 0)) +
          ‖(Ss.splitKernel (s - t)
            ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)),
              R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ))), 0)).1‖) := by
      linarith only [hY, hX]
    refine hsum.trans ?_
    rw [hid]
    have hto : R10.toLpOU as (fun x => (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * burnDensity ν ρ χ F T (y.state t) x : ℂ)) =
        R10.toLpOU ((y.state s).a ν) (fun x => (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * burnDensity ν ρ χ F T (y.state t) x : ℂ)) := rfl
    rw [hto]
    have hr' : Js / y.factorJ ν ρ s₀ t ≤ Real.exp (σap * (y.state s).a ν * |s - t|) := by
      simpa only [state_a_eq] using hr.2.1
    refine mul_le_mul hr' (le_of_eq rfl) (add_nonneg (augYNorm_nonneg_of Ss C.M _) (norm_nonneg _)) (Real.exp_pos _).le
  have hfBurn_Yint : IntegrableOn (fun t => Ss.augYNorm C.M (fBurn t)) (Icc s₀ S) :=
    hap_s.1.mono' hfBurn_Ym (hfBurn_pt.mono fun t ht => by
      rw [Real.norm_of_nonneg (augYNorm_nonneg_of Ss C.M _)]; linarith only [ht, norm_nonneg (fBurn t).1])
  have hfBurn_Xint : IntegrableOn (fun t => ‖(fBurn t).1‖) (Icc s₀ S) :=
    hap_s.1.mono' hfBurn_Xm (hfBurn_pt.mono fun t ht => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; linarith only [ht, augYNorm_nonneg_of Ss C.M (fBurn t)])
  have hfBurn_int := integrableOn_augSpace_of_augYNorm_and_fst Ss C.M hfBurn_m hfBurn_Yint hfBurn_Xint
  have hburn_IY : (∫ t in Icc s₀ S, Ss.augYNorm C.M (fBurn t)) ≤ Nap0.eval as * (Δs ^ 2 + Bs⁻¹) :=
    (integral_mono_ae hfBurn_Yint hap_s.1 (hfBurn_pt.mono fun t ht => by linarith only [ht, norm_nonneg (fBurn t).1])).trans hap_s_bd
  have hburn_IX : (∫ t in Icc s₀ S, ‖(fBurn t).1‖) ≤ Nap0.eval as * (Δs ^ 2 + Bs⁻¹) :=
    (integral_mono_ae hfBurn_Xint hap_s.1 (hfBurn_pt.mono fun t ht => by linarith only [ht, augYNorm_nonneg_of Ss C.M (fBurn t)])).trans hap_s_bd
  -- 3. Bound `fMod` via `prepared_row_with_proj_bound` (raw part `.1`)!
  have hpsi_m : ∀ i ∈ centralModes,
      Measurable (fun t => if t ∈ Icc s₀ S then if ht : βmin ≤ y.β t then
        (PF.five (y.β t) ht).psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) else 0 else 0) := by
    intro i hi
    have h1 := ((h34_meas.2.2.2.2.2.2.2 i hi).2.2.2.2 s₀ S y.β
      (fun t x => if t ∈ Icc s₀ S then nonlinExpU ν ρ χ F T (y.state t) x else 0)
      (fun t x => if t ∈ Icc s₀ S then nonlinExpV ν ρ χ F T (y.state t) x else 0)
      (max 0 Mb) 1 hctx.s₀_lt_s₁ hctx.cont_β
      (fun t ht => (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))
      hm_NexpU hm_NexpV fun t ht x hx => by
        simp only [ite_eq_left ht, pow_one]; exact hburn_unif t ht x hx).1
    have heq : (Icc s₀ S).indicator (fun t => if ht : βmin ≤ y.β t then
          (PF.five (y.β t) ht).psiFn i (fun x => if t ∈ Icc s₀ S then nonlinExpU ν ρ χ F T (y.state t) x else 0)
            (fun x => if t ∈ Icc s₀ S then nonlinExpV ν ρ χ F T (y.state t) x else 0) else 0) =
        fun t => if t ∈ Icc s₀ S then if ht : βmin ≤ y.β t then
          (PF.five (y.β t) ht).psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) else 0 else 0 := by
      ext t; by_cases ht : t ∈ Icc s₀ S
      · simp only [Set.indicator_of_mem ht, ite_eq_left ht]
      · simp only [Set.indicator_of_notMem ht, ite_eq_right ht]
    rwa [← heq]
  have hMu_m : Measurable (Function.uncurry Mu) := by
    have heq : Function.uncurry Mu = fun p : ℝ × ℝ => ∑ i ∈ centralModes,
        (if p.1 ∈ Icc s₀ S then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).psiFn i (nonlinExpU ν ρ χ F T (y.state p.1))
          (nonlinExpV ν ρ χ F T (y.state p.1)) else 0 else 0) *
        (if p.1 ∈ Icc s₀ S then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).phiU i p.2 else 0 else 0) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, Mu, ite_eq_left ht, dite_eq_left (hβ_min t ht)]
      · simp only [Function.uncurry, Mu, ite_eq_right ht, zero_mul, Finset.sum_const_zero]
    rw [heq]; exact Finset.measurable_sum centralModes fun i hi => ((hpsi_m i hi).comp measurable_fst).mul (hm_modes i hi).1
  have hMv_m : Measurable (Function.uncurry Mv) := by
    have heq : Function.uncurry Mv = fun p : ℝ × ℝ => ∑ i ∈ centralModes,
        (if p.1 ∈ Icc s₀ S then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).psiFn i (nonlinExpU ν ρ χ F T (y.state p.1))
          (nonlinExpV ν ρ χ F T (y.state p.1)) else 0 else 0) *
        (if p.1 ∈ Icc s₀ S then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).phiV i p.2 else 0 else 0) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, Mv, ite_eq_left ht, dite_eq_left (hβ_min t ht)]
      · simp only [Function.uncurry, Mv, ite_eq_right ht, zero_mul, Finset.sum_const_zero]
    rw [heq]; exact Finset.measurable_sum centralModes fun i hi => ((hpsi_m i hi).comp measurable_fst).mul (hm_modes i hi).2.1
  have hM_bds : ∀ t ∈ Icc s₀ S,
      let at' := refA ν (y.β t)
      let Pt := refP ν (y.β t)
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Mu t) (Mv t) ≤ N_m.eval at' * Real.exp (c_m * at') ∧
      ∀ x ≥ 0, |Mu t x| + |Mv t x| ≤ N_m.eval at' * Real.exp (c_m * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 2 := by
    intro t ht
    have hβt := hβ_min t ht
    set at' := refA ν (y.β t); set Pt := refP ν (y.β t); set Dt := PF.coupled (y.β t) hβt; set St := PF.five (y.β t) hβt
    have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
    have hPt0 : 0 < Pt := by linarith only [hPt8]
    have hsqPt0 : 0 < √Pt := Real.sqrt_pos.mpr hPt0
    have hβt0 : 0 < y.β t := by
      linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))]
    have hcut_nn : 0 ≤ cutPoint C.Kin Pt := by
      unfold cutPoint
      have hlogP8 : 8 ≤ Real.log Pt := by
        have h1' : Real.exp 8 ≤ Pt := by
          have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
          have := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num : 8 ≠ 0)
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hPt8]
        have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
      have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
      linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] : 0 ≤ C.Kin * Real.log Pt - innerC0) hPt0.le]
    have hapt := hap_all t ht hβt
    have hsct := hsc_all t ht
    have hcr_t := (hcr_bd (y.β t) hβt ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))).1
    have hfa_t := hfa_bd (y.β t) hβt ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    have h34_t := h34_m (y.β t) hβt ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))
    -- Bound `A_t ≤ C_A * M₀(at')^2 * β_t^(2 - 2p)`
    have hAt_le : M₀.eval at' ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) + ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β t) ^ (-pExp ρ) ≤
        C_A * M₀.eval at' ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) := by
      have hbp := hsct.2.2.1
      have hΔsq : deltaScale M₀ ρ at' (y.β t) ^ 2 = M₀.eval at' ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) := by
        unfold deltaScale; rw [mul_pow, sq ((y.β t) ^ (1 - pExp ρ)), ← Real.rpow_add hβt0]; congr 2; ring
      change (y.β t) ^ (-pExp ρ) ≤ (M₀.coeff 0)⁻¹ ^ 2 * deltaScale M₀ ρ at' (y.β t) ^ 2 at hbp
      rw [hΔsq] at hbp
      have hKp0 : 0 < (ρ : ℝ) * C.Kplus := mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (lt_of_lt_of_le C.hKminus_pos C.hKmp)
      have h1 := mul_le_mul_of_nonneg_left hbp (Real.rpow_pos_of_pos hKp0 (pExp ρ)).le
      dsimp only [C_A]; rw [div_eq_mul_inv, ← inv_pow]; linarith only [h1]
    -- Bound `|St.psiFn i (nonlinExpU t) (nonlinExpV t)| ≤ Ncr(at') / Pt * Nburn(at') * C_A * M₀(at')^2 * β_t^(2 - 2p)`
    have hnu_m : Measurable (nonlinExpU ν ρ χ F T (y.state t)) := by
      simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hm_NexpU.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hnv_m : Measurable (nonlinExpV ν ρ χ F T (y.state t)) := by
      simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hm_NexpV.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hht_m : Measurable (burnDensity ν ρ χ F T (y.state t)) := by
      have heq : burnDensity ν ρ χ F T (y.state t) = fun x => -(nonlinExpU ν ρ χ F T (y.state t) x) / √(profEvalE ν (y.β t) x) := by
        funext x; unfold nonlinExpU; simp only [state_β_eq]
        have hsq_pos : 0 < √(profEvalE ν (y.β t) x) := Real.sqrt_pos.mpr (Real.exp_pos _)
        rw [neg_neg, mul_div_cancel_left₀ _ hsq_pos.ne']
      rw [heq]; exact hnu_m.neg.div (Real.continuous_sqrt.measurable.comp (Real.continuous_exp.measurable.comp (hprofW_m t ht)))
    have hht_mem : MemLp (fun x => (burnDensity ν ρ χ F T (y.state t) x : ℂ)) 2 (ouMeasure at') :=
      memLp_ouMeasure_of_poly_bound
        (M := Nburn.eval at' * (M₀.eval at' ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) + ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β t) ^ (-pExp ρ)) * Pt ^ 2)
        hat0 1 hht_m fun x hx => by simpa only [state_a_eq, state_P_eq, pow_one] using hapt.2.2.1 x hx
    have hnu_mem : MemLp (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)) 2 (ouMeasure at') :=
      memLp_ouMeasure_of_poly_bound (M := max 0 Mb) hat0 1 hnu_m fun x hx => by
        linarith only [hburn_unif t ht x hx, abs_nonneg (nonlinExpV ν ρ χ F T (y.state t) x)]
    have hnv_mem : MemLp (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ)) 2 (ouMeasure at') :=
      memLp_ouMeasure_of_poly_bound (M := max 0 Mb) hat0 1 hnv_m fun x hx => by
        linarith only [hburn_unif t ht x hx, abs_nonneg (nonlinExpU ν ρ χ F T (y.state t) x)]
    have hpsi_bd : ∀ i ∈ centralModes,
        |St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t))| ≤
          (Ncr.eval at' / Pt) * (Nburn.eval at' * (C_A * M₀.eval at' ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ))) := fun i hi => by
      rw [psiFn_nonlinExp_eq_burnSource St i rfl hht_mem hnu_mem hnv_mem]
      calc |(St.psi i (R10.burnSource ν Dt.prof (R10.toLpOU at' (fun x => (burnDensity ν ρ χ F T (y.state t) x : ℂ))))).re|
          ≤ ‖St.psi i (R10.burnSource ν Dt.prof (R10.toLpOU at' (fun x => (burnDensity ν ρ χ F T (y.state t) x : ℂ))))‖ :=
            Complex.abs_re_le_norm _
        _ ≤ (Ncr.eval at' / Pt) * ‖R10.toLpOU at' (fun x => (burnDensity ν ρ χ F T (y.state t) x : ℂ))‖ :=
            (hcr_t i hi).2.2.2.1 _
        _ = (Ncr.eval at' / Pt) * xNorm at' (burnDensity ν ρ χ F T (y.state t)) := by rw [norm_toLpOU_eq_xNorm hht_mem]
        _ ≤ (Ncr.eval at' / Pt) * (Nburn.eval at' * (C_A * M₀.eval at' ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ))) :=
            mul_le_mul_of_nonneg_left (hapt.2.1.trans (mul_le_mul_of_nonneg_left hAt_le (Nburn.eval_nonneg hat0.le)))
              (div_nonneg (Ncr.eval_nonneg hat0.le) hPt0.le)
    -- Convert `Pt^(-1/2) * β_t^(2 - 2p)` to `NrpPh * NrpΔ * exp(c_m * at')`
    have hpow_exp : Pt ^ (-(1 / 2 : ℝ)) * (y.β t) ^ (2 - 2 * pExp ρ) ≤
        NrpΔ.eval at' * NrpPh.eval at' * Real.exp (c_m * at') := by
      have h1 := (hrpΔ (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))).1
      have h2 := (hrpPh (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))).2.2.1
      have hexp : Real.exp ((-(1 / 2 : ℝ) / 2) * at') * Real.exp (((2 - 2 * pExp ρ) / 2) * at') = Real.exp (c_m * at') := by
        rw [← Real.exp_add]; congr 1; dsimp only [c_m]; ring
      have hmul := mul_le_mul h2 h1 (Real.rpow_nonneg hβt0.le _) (mul_nonneg (NrpPh.eval_nonneg hat0.le) (Real.exp_pos _).le)
      refine hmul.trans_eq ?_; rw [← hexp]; ring
    have hinv_sq : √Pt / Pt = Pt ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hPt0.le, ← one_div, div_eq_div_iff hPt0.ne' (Real.rpow_pos_of_pos hPt0 _).ne',
        one_mul, ← Real.rpow_add hPt0]; norm_num
    set S_b : ℝ := C_A * Ncr.eval at' * Nburn.eval at' * M₀.eval at' ^ 2 * (NrpΔ.eval at' * NrpPh.eval at') * Real.exp (c_m * at')
    have hSb_nn : 0 ≤ S_b := by
      have hCA_nn : 0 ≤ C_A := by
        dsimp only [C_A]; have := M₀.pos_zero
        have hKp0 : 0 < (ρ : ℝ) * C.Kplus := mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (lt_of_lt_of_le C.hKminus_pos C.hKmp)
        positivity
      have := Ncr.eval_nonneg hat0.le; have := Nburn.eval_nonneg hat0.le
      have := NrpΔ.eval_nonneg hat0.le; have := NrpPh.eval_nonneg hat0.le; positivity
    have hpsi_sqP : ∀ i ∈ centralModes,
        |St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * √Pt| ≤ S_b := fun i hi => by
      rw [abs_mul, abs_of_pos hsqPt0]
      have h1 := mul_le_mul_of_nonneg_right (hpsi_bd i hi) hsqPt0.le
      have hrew : Ncr.eval at' / Pt * (Nburn.eval at' * (C_A * M₀.eval at' ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ))) * √Pt =
          (C_A * Ncr.eval at' * Nburn.eval at' * M₀.eval at' ^ 2) * ((√Pt / Pt) * (y.β t) ^ (2 - 2 * pExp ρ)) := by ring
      rw [hrew, hinv_sq] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hpow_exp (by
        have := Ncr.eval_nonneg hat0.le; have := Nburn.eval_nonneg hat0.le; positivity)).trans_eq (by dsimp only [S_b]; ring))
    have hNm_eval : N_m.eval at' = 4 * (Nfa.eval at' + N34.eval at') * S_b / Real.exp (c_m * at') := by
      dsimp only [N_m, S_b]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
      field_simp [(Real.exp_pos (c_m * at')).ne']
    have hNm_exp : N_m.eval at' * Real.exp (c_m * at') = 4 * (Nfa.eval at' + N34.eval at') * S_b := by
      rw [hNm_eval, div_mul_cancel₀ _ (Real.exp_pos _).ne']
    have hw_mem : ModeIdx.weak ∈ centralModes := by simp [centralModes]
    have ha_mem : ModeIdx.amp ∈ centralModes := by simp [centralModes]
    have hMu_eq : Mu t = fun x =>
        St.psiFn .weak (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU .weak x +
        St.psiFn .amp (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU .amp x := by
      funext x; dsimp only [Mu, St]; rw [ite_eq_left ht, dite_eq_left hβt]; simp [centralModes]
    have hMv_eq : Mv t = fun x =>
        St.psiFn .weak (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV .weak x +
        St.psiFn .amp (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV .amp x := by
      funext x; dsimp only [Mv, St]; rw [ite_eq_left ht, dite_eq_left hβt]; simp [centralModes]
    have hmode_pt : ∀ i ∈ centralModes, ∀ x ≥ 0,
        |St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU i x| +
        |St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV i x| ≤
          S_b * N34.eval at' * (1 + x) ^ 2 := fun i hi x hx => by
      rw [abs_mul, abs_mul, ← mul_add]
      have h1 := mul_le_mul_of_nonneg_left ((h34_t i hi).1 x hx) (abs_nonneg (St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t))))
      have hrew : |St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t))| * (N34.eval at' * √Pt * (1 + x) ^ 2) =
          |St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * √Pt| * (N34.eval at' * (1 + x) ^ 2) := by
        rw [abs_mul, abs_of_pos hsqPt0]; ring
      rw [hrew] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_right (hpsi_sqP i hi) (mul_nonneg (N34.eval_nonneg hat0.le) (sq_nonneg (1 + x)))).trans_eq (by ring))
    have hfin_phi : ∀ i ∈ centralModes, IsPrepFinite Pt C.Jsp C.Kin (fun x => St.phiU i x / √Pt) (fun x => St.phiV i x / √Pt) := fun i hi => by
      refine isPrepFinite_of_poly_bound (k := 2) (N34.eval_nonneg hat0.le) (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => ?_
      rw [abs_div, abs_div, abs_of_pos hsqPt0, ← add_div]
      exact (div_le_div_of_nonneg_right ((h34_t i hi).1 x hx) hsqPt0.le).trans_eq (by field_simp [hsqPt0.ne']; ring)
    have hprep_mode : ∀ i ∈ centralModes,
        prepFnNorm at' Pt C.H C.Jsp C.Kin
          (fun x => St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU i x)
          (fun x => St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV i x) ≤
          S_b * Nfa.eval at' := fun i hi => by
      set sc := St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * √Pt
      have hU : (fun x => St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU i x) =
          fun x => sc * (St.phiU i x / √Pt) := by funext x; dsimp only [sc]; field_simp [hsqPt0.ne']
      have hV : (fun x => St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV i x) =
          fun x => sc * (St.phiV i x / √Pt) := by funext x; dsimp only [sc]; field_simp [hsqPt0.ne']
      rw [hU, hV]
      exact (prepFnNorm_smul_le (a := at') (H := C.H) (c := sc) hPt0.le hcut_nn (hfin_phi i hi)).trans
        (mul_le_mul (hpsi_sqP i hi) (hfa_t i hi).2.2 (prepFnNorm_nonneg hPt0.le hcut_nn _ _) hSb_nn)
    have hphi_mem : ∀ i ∈ centralModes,
        MemLp (fun x => ((St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU i x : ℝ) : ℂ)) 2 (ouMeasure at') ∧
        MemLp (fun x => ((St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV i x : ℝ) : ℂ)) 2 (ouMeasure at') := fun i hi => by
      have hmU : Measurable (St.phiU i) := by
        simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht, dite_eq_left hβt] using (hm_modes i hi).1.comp ((measurable_const (a := t)).prodMk measurable_id)
      have hmV : Measurable (St.phiV i) := by
        simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht, dite_eq_left hβt] using (hm_modes i hi).2.1.comp ((measurable_const (a := t)).prodMk measurable_id)
      exact ⟨memLp_ouMeasure_of_poly_bound (M := S_b * N34.eval at') hat0 2 (measurable_const.mul hmU) fun x hx => by
          linarith only [hmode_pt i hi x hx, abs_nonneg (St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV i x)],
        memLp_ouMeasure_of_poly_bound (M := S_b * N34.eval at') hat0 2 (measurable_const.mul hmV) fun x hx => by
          linarith only [hmode_pt i hi x hx, abs_nonneg (St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU i x)]⟩
    have hfin_mode : ∀ i ∈ centralModes,
        IsPrepFinite Pt C.Jsp C.Kin
          (fun x => St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU i x)
          (fun x => St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV i x) := fun i hi =>
      isPrepFinite_of_poly_bound (k := 2) (mul_nonneg hSb_nn (N34.eval_nonneg hat0.le)) (by norm_num; linarith only [C.hJsp]) hcut_nn (hmode_pt i hi)
    change prepFnNorm at' Pt C.H C.Jsp C.Kin (Mu t) (Mv t) ≤ N_m.eval at' * Real.exp (c_m * at') ∧
      ∀ x ≥ 0, |Mu t x| + |Mv t x| ≤ N_m.eval at' * Real.exp (c_m * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 2
    rw [hMu_eq, hMv_eq, hNm_exp]
    constructor
    · have hadd := prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le hcut_nn
        (hphi_mem .weak hw_mem).1 (hphi_mem .weak hw_mem).2 (hphi_mem .amp ha_mem).1 (hphi_mem .amp ha_mem).2
        (hfin_mode .weak hw_mem) (hfin_mode .amp ha_mem)
      have hnn := mul_nonneg hSb_nn (N34.eval_nonneg hat0.le)
      linarith only [hadd, hprep_mode .weak hw_mem, hprep_mode .amp ha_mem, hnn]
    · intro x hx
      rw [Real.rpow_zero, mul_one]
      have htri := add_le_add
        (abs_add_le (St.psiFn .weak (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU .weak x)
          (St.psiFn .amp (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU .amp x))
        (abs_add_le (St.psiFn .weak (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV .weak x)
          (St.psiFn .amp (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV .amp x))
      have hnn := mul_nonneg (mul_nonneg hSb_nn (Nfa.eval_nonneg hat0.le)) (sq_nonneg (1 + x))
      have hnn2 := mul_nonneg (mul_nonneg hSb_nn (N34.eval_nonneg hat0.le)) (sq_nonneg (1 + x))
      linarith only [htri, hmode_pt .weak hw_mem x hx, hmode_pt .amp ha_mem x hx, hnn, hnn2]
  have hmod_res := (hpr_m y s₀ S Mu Mv hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀))))
    hH1 hMu_m hMv_m hM_bds s hs hβs).1
  -- 4. Combine `f t = fBurn t - fMod t` on `Icc s₀ S`!
  have hf_eq : Set.EqOn
      (projRowKernel PF ρ y s₀ s hβs (fun t x => nonlinExpU ν ρ χ F T (y.state t) x) (fun t x => nonlinExpV ν ρ χ F T (y.state t) x))
      (fun t => fBurn t - fMod t) (Icc s₀ S) := fun t ht => by
    have hβt := hβ_min t ht
    have hnu_m : Measurable (nonlinExpU ν ρ χ F T (y.state t)) := by
      simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hm_NexpU.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hnv_m : Measurable (nonlinExpV ν ρ χ F T (y.state t)) := by
      simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hm_NexpV.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hnu_mem : MemLp (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := max 0 Mb) has0 1 hnu_m fun x hx => by
        linarith only [hburn_unif t ht x hx, abs_nonneg (nonlinExpV ν ρ χ F T (y.state t) x)]
    have hnv_mem : MemLp (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := max 0 Mb) has0 1 hnv_m fun x hx => by
        linarith only [hburn_unif t ht x hx, abs_nonneg (nonlinExpU ν ρ χ F T (y.state t) x)]
    have hMu_mem : MemLp (fun x => (Mu t x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := N_m.eval (refA ν (y.β t)) * Real.exp (c_m * refA ν (y.β t))) has0 2 (hMu_m.comp ((measurable_const (a := t)).prodMk measurable_id)) fun x hx => by
        have h1 := (hM_bds t ht).2 x hx; simp only [Real.rpow_zero, mul_one] at h1
        linarith only [h1, abs_nonneg (Mv t x)]
    have hMv_mem : MemLp (fun x => (Mv t x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := N_m.eval (refA ν (y.β t)) * Real.exp (c_m * refA ν (y.β t))) has0 2 (hMv_m.comp ((measurable_const (a := t)).prodMk measurable_id)) fun x hx => by
        have h1 := (hM_bds t ht).2 x hx; simp only [Real.rpow_zero, mul_one] at h1
        linarith only [h1, abs_nonneg (Mu t x)]
    have hsubU : R10.toLpOU as (fun x => (((if h : βmin ≤ y.β t then nonlinExpU ν ρ χ F T (y.state t) x -
        ∑ i ∈ centralModes, (PF.five (y.β t) h).psiFn i (nonlinExpU ν ρ χ F T (y.state t))
          (nonlinExpV ν ρ χ F T (y.state t)) * (PF.five (y.β t) h).phiU i x else 0) : ℝ) : ℂ)) =
        R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)) - R10.toLpOU as (fun x => (Mu t x : ℂ)) := by
      have h1 : (fun x => (((if h : βmin ≤ y.β t then nonlinExpU ν ρ χ F T (y.state t) x -
          ∑ i ∈ centralModes, (PF.five (y.β t) h).psiFn i (nonlinExpU ν ρ χ F T (y.state t))
            (nonlinExpV ν ρ χ F T (y.state t)) * (PF.five (y.β t) h).phiU i x else 0) : ℝ) : ℂ)) =
          fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ) + (-1 : ℂ) * (Mu t x : ℂ) := by
        funext x; dsimp only [Mu]; rw [dite_eq_left hβt, ite_eq_left ht, dite_eq_left hβt]; push_cast; ring
      rw [h1, toLpOU_add_of_memLp hnu_mem (hMu_mem.const_mul (-1)), toLpOU_smul_of_memLp (-1) hMu_mem, neg_one_smul, sub_eq_add_neg]
    have hsubV : R10.toLpOU as (fun x => (((if h : βmin ≤ y.β t then nonlinExpV ν ρ χ F T (y.state t) x -
        ∑ i ∈ centralModes, (PF.five (y.β t) h).psiFn i (nonlinExpU ν ρ χ F T (y.state t))
          (nonlinExpV ν ρ χ F T (y.state t)) * (PF.five (y.β t) h).phiV i x else 0) : ℝ) : ℂ)) =
        R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ)) - R10.toLpOU as (fun x => (Mv t x : ℂ)) := by
      have h1 : (fun x => (((if h : βmin ≤ y.β t then nonlinExpV ν ρ χ F T (y.state t) x -
          ∑ i ∈ centralModes, (PF.five (y.β t) h).psiFn i (nonlinExpU ν ρ χ F T (y.state t))
            (nonlinExpV ν ρ χ F T (y.state t)) * (PF.five (y.β t) h).phiV i x else 0) : ℝ) : ℂ)) =
          fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ) + (-1 : ℂ) * (Mv t x : ℂ) := by
        funext x; dsimp only [Mv]; rw [dite_eq_left hβt, ite_eq_left ht, dite_eq_left hβt]; push_cast; ring
      rw [h1, toLpOU_add_of_memLp hnv_mem (hMv_mem.const_mul (-1)), toLpOU_smul_of_memLp (-1) hMv_mem, neg_one_smul, sub_eq_add_neg]
    dsimp only [projRowKernel, fBurn, fMod, rawRowKernel]
    rw [hsubU, hsubV]
    have hpair : ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)) - R10.toLpOU as (fun x => (Mu t x : ℂ)),
        R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ)) - R10.toLpOU as (fun x => (Mv t x : ℂ))), (0 : ℂ)) =
        ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)),
          R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ))), (0 : ℂ)) -
        ((R10.toLpOU as (fun x => (Mu t x : ℂ)), R10.toLpOU as (fun x => (Mv t x : ℂ))), (0 : ℂ)) := by
      ext <;> simp
    rw [hpair, splitKernel_sub, smul_sub]
  have hf_int : IntegrableOn (projRowKernel PF ρ y s₀ s hβs
      (fun t x => nonlinExpU ν ρ χ F T (y.state t) x) (fun t x => nonlinExpV ν ρ χ F T (y.state t) x)) (Icc s₀ S) :=
    (hfBurn_int.sub hmod_res.1).congr_fun (fun t ht => (hf_eq ht).symm) measurableSet_Icc
  have hfMod_dom : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), R10.pairFormDomain Ds.ha (fMod t).1 := by
    filter_upwards [hne_ae] with t hne
    exact (splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _
  have hf_dom : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), R10.pairFormDomain Ds.ha (fBurn t - fMod t).1 := by
    filter_upwards [hfBurn_dom, hfMod_dom] with t h1 h2
    exact h1.sub h2
  have hf_Ym : AEStronglyMeasurable (fun t => Ss.augYNorm C.M (fBurn t - fMod t)) (volume.restrict (Icc s₀ S)) :=
    aestronglyMeasurable_augYNorm_of_aestronglyMeasurable Ss C
      (by linarith only [hPs8]) (by linarith only [hPs8, innerC0_bounds.2]) (hfBurn_int.sub hmod_res.1).aestronglyMeasurable hf_dom
  have hY_tri : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)),
      Ss.augYNorm C.M (fBurn t - fMod t) ≤ Ss.augYNorm C.M (fBurn t) + Ss.augYNorm C.M (fMod t) := by
    filter_upwards [hfBurn_dom, hfMod_dom] with t h1 h2
    set u : AugSpace as := fBurn t; set v : AugSpace as := fMod t
    have h2neg : R10.pairFormDomain Ds.ha (-v).1 := h2.neg
    have hneg : Ss.augYNorm C.M (-v) = Ss.augYNorm C.M v := by
      have hsc1 := augYNorm_smul_le_of Ss C.M (-1 : ℂ) h2
      have hsc2 := augYNorm_smul_le_of Ss C.M (-1 : ℂ) h2neg
      simp only [neg_one_smul, norm_neg, norm_one, one_mul, neg_neg] at hsc1 hsc2
      exact le_antisymm hsc1 hsc2
    rw [sub_eq_add_neg]; exact (augYNorm_add_le Ss C.M h1 h2neg).trans_eq (by rw [hneg])
  have hf_Yint_sub : IntegrableOn (fun t => Ss.augYNorm C.M (fBurn t - fMod t)) (Icc s₀ S) :=
    (hfBurn_Yint.add hmod_res.2.1).mono' hf_Ym (hY_tri.mono fun t ht => by
      rw [Real.norm_of_nonneg (augYNorm_nonneg_of Ss C.M _)]; exact ht)
  have hf_Xint_sub : IntegrableOn (fun t => ‖(fBurn t - fMod t).1‖) (Icc s₀ S) :=
    (hfBurn_Xint.add hmod_res.2.2.1).mono' (continuous_fst.comp_aestronglyMeasurable (hfBurn_int.sub hmod_res.1).aestronglyMeasurable).norm
      (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sub_le (fBurn t).1 (fMod t).1)
  -- Final `thetaCore` comparison at `s`
  have hexp_s : Real.exp (c_m * as) ≤ NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2 * Ps ^ (-(1 / 2 : ℝ)) * Δs ^ 2 := by
    have h1 := (hrpΔ (y.β s) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))).2.1
    have h2 := (hrpPh (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))).2.2.2
    have hM0_le : M₀.coeff 0 ≤ M₀.eval as := by
      have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      simpa [PosPoly.eval] using Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg has0.le j)) h0
    have hβΔ : (y.β s) ^ (2 - 2 * pExp ρ) ≤ (M₀.coeff 0)⁻¹ ^ 2 * Δs ^ 2 := by
      have hsq : (y.β s) ^ (2 - 2 * pExp ρ) = ((y.β s) ^ (1 - pExp ρ)) ^ 2 := by
        rw [sq, ← Real.rpow_add hβs0]; congr 1; ring
      have h1' : (y.β s) ^ (1 - pExp ρ) ≤ (M₀.coeff 0)⁻¹ * Δs := by
        have hΔlo : M₀.coeff 0 * (y.β s) ^ (1 - pExp ρ) ≤ Δs := mul_le_mul_of_nonneg_right hM0_le (Real.rpow_nonneg hβs0.le _)
        have := mul_le_mul_of_nonneg_left hΔlo (inv_nonneg.mpr M₀.pos_zero.le)
        rwa [← mul_assoc, inv_mul_cancel₀ M₀.pos_zero.ne', one_mul] at this
      rw [hsq, ← mul_pow]; exact pow_le_pow_left₀ (Real.rpow_nonneg hβs0.le _) h1' 2
    have hexp : Real.exp (c_m * as) = Real.exp ((-(1 / 2 : ℝ) / 2) * as) * Real.exp (((2 - 2 * pExp ρ) / 2) * as) := by
      rw [← Real.exp_add]; congr 1; dsimp only [c_m]; ring
    rw [hexp]
    have hm := mul_le_mul h2 (h1.trans (mul_le_mul_of_nonneg_left hβΔ (NrpΔ.eval_nonneg has0.le)))
      (Real.exp_pos _).le (mul_nonneg (NrpPh.eval_nonneg has0.le) (Real.rpow_nonneg hPs0.le _))
    linarith only [hm]
  have hΔB_tc : Δs ^ 2 + Bs⁻¹ ≤ thetaCore ν ρ M₀ H' (y.state s) * Δs := by
    have h1 : Δs + (Bs * Δs)⁻¹ ≤ thetaCore ν ρ M₀ H' (y.state s) :=
      thetaCore_ge_delta_add_B_delta_inv (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
    have hrew : (Δs + (Bs * Δs)⁻¹) * Δs = Δs ^ 2 + Bs⁻¹ := by field_simp [hBs0.ne', hΔs0.ne']
    rw [← hrew]; exact mul_le_mul_of_nonneg_right h1 hΔs0.le
  have hΔ_tc : Δs ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_delta (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hfr1 := (frakC_bounds tp has0.le).1
  have hNfin_eq : Nfin.eval as = Nap0.eval as + Nout_m.eval as * NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2 := by
    dsimp only [Nfin]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]; ring
  have hPnh_le1 : Ps ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
  refine ⟨hf_int,
    hf_Yint_sub.congr_fun (fun t ht => congrArg (Ss.augYNorm C.M) (hf_eq ht).symm) measurableSet_Icc,
    hf_Xint_sub.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hf_eq ht).symm) measurableSet_Icc, ?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (Ss.augYNorm C.M) (hf_eq ht)]
    have h1 := (integral_mono_ae hf_Yint_sub (hfBurn_Yint.add hmod_res.2.1) hY_tri).trans_eq (integral_add hfBurn_Yint hmod_res.2.1)
    have h1' : (∫ t in Icc s₀ S, Ss.augYNorm C.M (fBurn t - fMod t)) ≤
        Nap0.eval as * (Δs ^ 2 + Bs⁻¹) + Nout_m.eval as * Real.exp (c_m * as) / Ps :=
      h1.trans (add_le_add hburn_IY hmod_res.2.2.2.1)
    have h2 : Nout_m.eval as * Real.exp (c_m * as) / Ps ≤
        (Nout_m.eval as * NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2) * (thetaCore ν ρ M₀ H' (y.state s) * Δs) := by
      have hA := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_s (Nout_m.eval_nonneg has0.le)) hPs0.le
      have hPdiv : Ps ^ (-(1 / 2 : ℝ)) / Ps ≤ 1 := (div_le_self (Real.rpow_nonneg hPs0.le _) hPs1).trans hPnh_le1
      have hB : Nout_m.eval as * (NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2 * Ps ^ (-(1 / 2 : ℝ)) * Δs ^ 2) / Ps ≤
          (Nout_m.eval as * NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2) * Δs ^ 2 := by
        have hrew : Nout_m.eval as * (NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2 * Ps ^ (-(1 / 2 : ℝ)) * Δs ^ 2) / Ps =
            (Nout_m.eval as * NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2 * Δs ^ 2) * (Ps ^ (-(1 / 2 : ℝ)) / Ps) := by ring
        rw [hrew]
        exact mul_le_of_le_one_right (by have := Nout_m.eval_nonneg has0.le; have := NrpΔ.eval_nonneg has0.le; have := NrpPh.eval_nonneg has0.le; positivity) hPdiv
      have hC : Δs ^ 2 ≤ thetaCore ν ρ M₀ H' (y.state s) * Δs := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hΔ_tc hΔs0.le
      exact hA.trans (hB.trans (mul_le_mul_of_nonneg_left hC (by have := Nout_m.eval_nonneg has0.le; have := NrpΔ.eval_nonneg has0.le; have := NrpPh.eval_nonneg has0.le; positivity)))
    have h3 : Nap0.eval as * (Δs ^ 2 + Bs⁻¹) ≤ Nap0.eval as * (thetaCore ν ρ M₀ H' (y.state s) * Δs) :=
      mul_le_mul_of_nonneg_left hΔB_tc (Nap0.eval_nonneg has0.le)
    have h4 : Nfin.eval as * (thetaCore ν ρ M₀ H' (y.state s) * Δs) ≤
        Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs := by
      have := le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) (mul_nonneg htc.2.2.2.2.2.2.2.2 hΔs0.le)) hfr1
      linarith only [this]
    refine h1'.trans ?_
    rw [hNfin_eq] at h4
    change _ ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs
    rw [hNfin_eq]
    linarith only [h2, h3, h4]
  · rw [setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hf_eq ht)]
    have h1 := (integral_mono_ae hf_Xint_sub (hfBurn_Xint.add hmod_res.2.2.1)
      (ae_of_all _ fun t => norm_sub_le (fBurn t).1 (fMod t).1)).trans_eq (integral_add hfBurn_Xint hmod_res.2.2.1)
    have h1' : (∫ t in Icc s₀ S, ‖(fBurn t - fMod t).1‖) ≤
        Nap0.eval as * (Δs ^ 2 + Bs⁻¹) + Nout_m.eval as * Real.exp (c_m * as) :=
      h1.trans (add_le_add hburn_IX hmod_res.2.2.2.2.1)
    have h2 : Nout_m.eval as * Real.exp (c_m * as) ≤
        (Nout_m.eval as * NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2) * (thetaCore ν ρ M₀ H' (y.state s) * Δs) := by
      have hA := mul_le_mul_of_nonneg_left hexp_s (Nout_m.eval_nonneg has0.le)
      have hB : Nout_m.eval as * (NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2 * Ps ^ (-(1 / 2 : ℝ)) * Δs ^ 2) ≤
          (Nout_m.eval as * NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2) * Δs ^ 2 := by
        have hrew : Nout_m.eval as * (NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2 * Ps ^ (-(1 / 2 : ℝ)) * Δs ^ 2) =
            (Nout_m.eval as * NrpΔ.eval as * NrpPh.eval as * (M₀.coeff 0)⁻¹ ^ 2 * Δs ^ 2) * Ps ^ (-(1 / 2 : ℝ)) := by ring
        rw [hrew]
        exact mul_le_of_le_one_right (by have := Nout_m.eval_nonneg has0.le; have := NrpΔ.eval_nonneg has0.le; have := NrpPh.eval_nonneg has0.le; positivity) hPnh_le1
      have hC : Δs ^ 2 ≤ thetaCore ν ρ M₀ H' (y.state s) * Δs := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hΔ_tc hΔs0.le
      exact hA.trans (hB.trans (mul_le_mul_of_nonneg_left hC (by have := Nout_m.eval_nonneg has0.le; have := NrpΔ.eval_nonneg has0.le; have := NrpPh.eval_nonneg has0.le; positivity)))
    have h3 : Nap0.eval as * (Δs ^ 2 + Bs⁻¹) ≤ Nap0.eval as * (thetaCore ν ρ M₀ H' (y.state s) * Δs) :=
      mul_le_mul_of_nonneg_left hΔB_tc (Nap0.eval_nonneg has0.le)
    have h4 : Nfin.eval as * (thetaCore ν ρ M₀ H' (y.state s) * Δs) ≤
        Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs := by
      have hPfr : 1 ≤ tp.frakC as * Ps := by nlinarith only [hfr1, hPs1]
      have := le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) (mul_nonneg htc.2.2.2.2.2.2.2.2 hΔs0.le)) hPfr
      linarith only [this]
    refine h1'.trans ?_
    rw [hNfin_eq] at h4
    change _ ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs
    rw [hNfin_eq]
    linarith only [h2, h3, h4]

set_option maxHeartbeats 1200000 in
/-- **Row A2b (`Q_t(annDiff_t)`)**: `≤ N(as) * thetaCore * tp.frakC as * Δs` in `𝒴` (and `× Ps` in `X²`),
with ZERO shift in `H'` via `Ps⁻¹ ≤ (M₀.coeff 0)⁻¹ * Δs`! -/
theorem interior_row_A2b_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : trajsourcev6_theorem_final_statement PF ρ C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcr : M.central_row_bounds_static PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (hH' : 0 < H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let f := projRowKernel PF ρ y s₀ s hβs
            (fun t x => annDiffU ν ρ χ F T (y.state t) x)
            (fun t x => annDiffV ν ρ χ F T (y.state t) x)
          IntegrableOn f (Icc s₀ S) ∧
          IntegrableOn (fun t => Ss.augYNorm C.M (f t)) (Icc s₀ S) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ S) ∧
          (∫ t in Icc s₀ S, Ss.augYNorm C.M (f t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
          (∫ t in Icc s₀ S, ‖(f t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨βann, _, hann⟩ := annDiff_prep_and_env PF.hν1 PF.hν2 hρ C hχ M₀ Ng Nδ Nn hCstar hS0 hCcap hH'
  obtain ⟨βreg, hβreg_min, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsc, _, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨NrpH, βrpH, _, hrpH⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (-H')
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨Nout, βpr, _, hpr⟩ := prepared_row_with_proj_bound_final_le4 PF C hThm hcr hFaRows hP34 hρ hpν M₀ Ng NrpH
    ((-H') / 2) 0 1 0 le_rfl one_pos (by norm_num)
  let Nfin : PosPoly := (Nout.mul NrpH).mul (PosPoly.const (M₀.coeff 0)⁻¹ (inv_pos.mpr M₀.pos_zero))
  set βstar : ℝ := max (max (max βann βreg) (max βsc βrpH)) (max (max βF βpr) 16)
  have hβstar_min : βmin ≤ βstar := hβreg_min.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀
    (fun t ht => (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    hH1 hH2 hH3 hTube
  have hm_annU := hreg_all.hm_annU
  have hm_annV := hreg_all.hm_annV
  have hann_all := hann F₀ T₀ F T τmax y s₀ S hctx
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 hH2
  have hsc_s := hsc y s₀ S hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 s hs
  let Gu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then annDiffU ν ρ χ F T (y.state t) x else 0
  let Gv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then annDiffV ν ρ χ F T (y.state t) x else 0
  have hG_bds : ∀ t ∈ Icc s₀ S,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ NrpH.eval at' * Real.exp (((-H') / 2) * at') ∧
      ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ NrpH.eval at' * Real.exp (((-H') / 2) * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 0 := fun t ht => by
    have h1 := hann_all t ht
    have h2 := (hrpH (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))).2.2.1
    have hGu_eq : Gu t = annDiffU ν ρ χ F T (y.state t) := by funext x; simp only [Gu, ite_eq_left ht]
    have hGv_eq : Gv t = annDiffV ν ρ χ F T (y.state t) := by funext x; simp only [Gv, ite_eq_left ht]
    rw [hGu_eq, hGv_eq]
    exact ⟨h1.1.trans h2, fun x hx => by rw [Real.rpow_zero, pow_zero, mul_one, mul_one]; exact (h1.2 x hx).trans h2⟩
  have hres := (hpr y s₀ S Gu Gv hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))
    hH1 hm_annU hm_annV hG_bds s hs hβs).2
  set as := refA ν (y.β s); set Ps := refP ν (y.β s); set Δs := deltaScale M₀ ρ as (y.β s); set Ss := PF.five (y.β s) hβs
  have hFs := hF (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have hPs0 : 0 < Ps := by linarith only [hFs.2.2.2.1]
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hBs0 : 0 < (y.state s).B ρ := Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (hctx.K_pos s hs))) _
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hPH_tc : Ps ^ (-H') ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_P_neg_H' (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hrp_s := (hrpH (y.β s) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge s hs))))).2.2.2
  have hNfin_eq : Nfin.eval as = Nout.eval as * NrpH.eval as * (M₀.coeff 0)⁻¹ := by
    dsimp only [Nfin]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
  have hfr1 := (frakC_bounds tp has0.le).1
  have hcongr : Set.EqOn (projRowKernel PF ρ y s₀ s hβs Gu Gv)
      (projRowKernel PF ρ y s₀ s hβs (fun t x => annDiffU ν ρ χ F T (y.state t) x) (fun t x => annDiffV ν ρ χ F T (y.state t) x)) (Icc s₀ S) :=
    fun t ht => by
      unfold projRowKernel
      have h1 : Gu t = annDiffU ν ρ χ F T (y.state t) := by funext x; simp only [Gu, ite_eq_left ht]
      have h2 : Gv t = annDiffV ν ρ χ F T (y.state t) := by funext x; simp only [Gv, ite_eq_left ht]
      simp only [h1, h2]
  refine ⟨hres.1.congr_fun hcongr measurableSet_Icc,
    hres.2.1.congr_fun (fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)) measurableSet_Icc,
    hres.2.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc, ?_, ?_⟩
  · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)]
    refine hres.2.2.2.1.trans ?_
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrp_s (Nout.eval_nonneg has0.le)) hPs0.le
    simp only [div_eq_mul_inv] at h1 ⊢
    change Nout.eval as * Real.exp (((-H') / 2) * as) * Ps⁻¹ ≤ Nout.eval as * (NrpH.eval as * Ps ^ (-H')) * Ps⁻¹ at h1
    have h2 := mul_le_mul_of_nonneg_left hsc_s.1 (mul_nonneg (mul_nonneg (Nout.eval_nonneg has0.le) (NrpH.eval_nonneg has0.le)) (Real.rpow_nonneg hPs0.le (-H')))
    change Nout.eval as * NrpH.eval as * Ps ^ (-H') * Ps⁻¹ ≤ Nout.eval as * NrpH.eval as * Ps ^ (-H') * ((M₀.coeff 0)⁻¹ * Δs) at h2
    have h3 : Nfin.eval as * (Ps ^ (-H') * Δs) ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs := by
      have hA := mul_le_mul_of_nonneg_right hPH_tc hΔs0.le
      have hB := le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 hΔs0.le) hfr1
      have hC := mul_le_mul_of_nonneg_left (hA.trans hB) (Nfin.eval_nonneg has0.le)
      linarith only [hC]
    rw [hNfin_eq] at h3
    change Nout.eval as * Real.exp (((-H') / 2) * as) * Ps⁻¹ ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs
    rw [hNfin_eq]
    linarith only [h1, h2, h3]
  · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)]
    refine hres.2.2.2.2.1.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hrp_s (Nout.eval_nonneg has0.le)
    change Nout.eval as * Real.exp (((-H') / 2) * as) ≤ Nout.eval as * (NrpH.eval as * Ps ^ (-H')) at h1
    have h1P : (1 : ℝ) ≤ (M₀.coeff 0)⁻¹ * Ps * Δs := by
      have := mul_le_mul_of_nonneg_left hsc_s.1 hPs0.le
      rw [mul_inv_cancel₀ hPs0.ne'] at this; linarith only [this]
    have h2 := le_mul_of_one_le_right (mul_nonneg (mul_nonneg (Nout.eval_nonneg has0.le) (NrpH.eval_nonneg has0.le)) (Real.rpow_nonneg hPs0.le (-H'))) h1P
    have h3 : Nfin.eval as * (Ps ^ (-H') * Ps * Δs) ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs := by
      have hA := mul_le_mul_of_nonneg_right hPH_tc (mul_pos hPs0 hΔs0).le
      have hB := le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 (mul_pos hPs0 hΔs0).le) hfr1
      have hC := mul_le_mul_of_nonneg_left (hA.trans hB) (Nfin.eval_nonneg has0.le)
      linarith only [hC]
    rw [hNfin_eq] at h3
    change Nout.eval as * Real.exp (((-H') / 2) * as) ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs
    rw [hNfin_eq]
    linarith only [h1, h2, h3]

set_option maxHeartbeats 1200000 in
/-- **Row A3 (`Q_t(e_t * (F_0 - Ṡ))`)**: `≤ N(as) * thetaCore * tp.frakC as * Δs` in `𝒴` (and `× Ps` in `X²`),
via `fimiv7_P32_profiles_proved` + `β^(-p) ≤ C_e * e` (using `(e + μ) * √P / Δ` in `thetaCore`)! -/
theorem interior_row_A3_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : trajsourcev6_theorem_final_statement PF ρ C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcr : M.central_row_bounds_static PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (_hH' : 0 < H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let f := projRowKernel PF ρ y s₀ s hβs
            (fun t x => (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x))
            (fun t x => -((y.state t).speedE ν ρ * refSdotV ν (y.β t) x))
          IntegrableOn f (Icc s₀ S) ∧
          IntegrableOn (fun t => Ss.augYNorm C.M (f t)) (Icc s₀ S) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ S) ∧
          (∫ t in Icc s₀ S, Ss.augYNorm C.M (f t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
          (∫ t in Icc s₀ S, ‖(f t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨Nprof, βp32, _, hp32⟩ := fimiv7_P32_profiles_proved PF.hν1 PF.hν2 C
  obtain ⟨βreg, hβreg_min, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨C_e, βsc, hCe_pos, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨NrpP32, βrpP32, _, hrpP32⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (3 / 2 : ℝ)
  obtain ⟨NrpBp, βrpBp, _, hrpBp⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (-pExp ρ)
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  set c_A3 : ℝ := 3 / 4 - pExp ρ / 2
  let N_in : PosPoly := (PosPoly.const 2 two_pos).mul ((Ng.mul Nprof).mul (NrpP32.mul NrpBp))
  obtain ⟨Nout, βpr, _, hpr⟩ := prepared_row_with_proj_bound_final_le4 PF C hThm hcr hFaRows hP34 hρ hpν M₀ Ng N_in
    c_A3 (1 / 2) 1 2 (by norm_num) one_pos (by norm_num)
  let Nfin : PosPoly := (PosPoly.const C_e hCe_pos).mul (Nout.mul (NrpP32.mul NrpBp))
  set βstar : ℝ := max (max (max βp32 βreg) (max βsc βrpP32)) (max (max βrpBp βF) (max βpr 16))
  have hβstar_min : βmin ≤ βstar := hβreg_min.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀
    (fun t ht => (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    hH1 hH2 hH3 hTube
  have hm_F0U := hreg_all.hm_F0U
  have hm_SdotU := hreg_all.hm_SdotU
  have hm_SdotV := hreg_all.hm_SdotV
  have hm_e := hreg_all.hm_e
  have hsc_s := hsc y s₀ S hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 s hs
  let Gu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x) else 0
  let Gv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then -((y.state t).speedE ν ρ * refSdotV ν (y.β t) x) else 0
  have hGu_m : Measurable (Function.uncurry Gu) := by
    have heq : Function.uncurry Gu = fun p => (if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0) *
        ((if p.1 ∈ Icc s₀ S then refF0U ν (y.β p.1) p.2 else 0) - (if p.1 ∈ Icc s₀ S then refSdotU ν (y.β p.1) p.2 else 0)) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, Gu, ite_eq_left ht]
      · simp only [Function.uncurry, Gu, ite_eq_right ht, sub_self, mul_zero]
    rw [heq]; exact (hm_e.comp measurable_fst).mul (hm_F0U.sub hm_SdotU)
  have hGv_m : Measurable (Function.uncurry Gv) := by
    have heq : Function.uncurry Gv = fun p => -((if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0) *
        (if p.1 ∈ Icc s₀ S then refSdotV ν (y.β p.1) p.2 else 0)) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, Gv, ite_eq_left ht]
      · simp only [Function.uncurry, Gv, ite_eq_right ht, mul_zero, neg_zero]
    rw [heq]; exact ((hm_e.comp measurable_fst).mul hm_SdotV).neg
  have hG_bds : ∀ t ∈ Icc s₀ S,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_in.eval at' * Real.exp (c_A3 * at') ∧
      ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_in.eval at' * Real.exp (c_A3 * at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 := fun t ht => by
    set at' := refA ν (y.β t); set Pt := refP ν (y.β t)
    have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
    have hPt0 : 0 < Pt := by linarith only [hPt8]
    have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))]
    have hcut_nn : 0 ≤ cutPoint C.Kin Pt := by
      unfold cutPoint
      have hlogP8 : 8 ≤ Real.log Pt := by
        have h1' : Real.exp 8 ≤ Pt := by
          have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
          have := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num : 8 ≠ 0)
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hPt8]
        have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
      have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
      linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] : 0 ≤ C.Kin * Real.log Pt - innerC0) hPt0.le]
    have hp_t := hp32 (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))) 0 (by norm_num)
    have he_nn : 0 ≤ (y.state t).speedE ν ρ := (hH1 t ht).2.2.1
    have he_hi : (y.state t).speedE ν ρ ≤ Ng.eval at' * (y.β t) ^ (-pExp ρ) := (hH1 t ht).2.2.2.1
    have hpow_exp : Pt ^ (3 / 2 : ℝ) * (y.β t) ^ (-pExp ρ) ≤ NrpP32.eval at' * NrpBp.eval at' * Real.exp (c_A3 * at') := by
      have h1 := (hrpP32 (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))).2.2.1
      have h2 := (hrpBp (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))).1
      have hexp : Real.exp ((3 / 2 / 2 : ℝ) * at') * Real.exp ((-pExp ρ / 2) * at') = Real.exp (c_A3 * at') := by
        rw [← Real.exp_add]; congr 1; dsimp only [c_A3]; ring
      exact (mul_le_mul h1 h2 (Real.rpow_nonneg hβt0.le _) (mul_nonneg (NrpP32.eval_nonneg hat0.le) (Real.exp_pos _).le)).trans_eq
        (by rw [← hexp]; ring)
    have hNin_eq : N_in.eval at' = 2 * (Ng.eval at' * Nprof.eval at' * (NrpP32.eval at' * NrpBp.eval at')) := by
      dsimp only [N_in]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
    have hP32_pos : 0 < Pt ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hPt0 _
    have hF0_m : Measurable (refF0U ν (y.β t)) := by simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hm_F0U.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hSu_m : Measurable (refSdotU ν (y.β t)) := by simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hm_SdotU.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hSv_m : Measurable (refSdotV ν (y.β t)) := by simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hm_SdotV.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hfin_F0 : IsPrepFinite Pt C.Jsp C.Kin (fun x => refF0U ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) (fun _ => 0) :=
      isPrepFinite_of_poly_bound (M := Nprof.eval at' * Pt ^ (1 / 2 : ℝ)) (k := 2) (by have := Nprof.eval_nonneg hat0.le; positivity)
        (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
          rw [abs_zero, add_zero, abs_div, abs_of_pos hP32_pos, div_le_iff₀ hP32_pos]
          have hP2 : Pt ^ (1 / 2 : ℝ) * Pt ^ (3 / 2 : ℝ) = Pt ^ 2 := by
            rw [← Real.rpow_add hPt0]; norm_num
          have h1 := hp_t.2 x hx
          have hle : |refF0U ν (y.β t) x| ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 := by linarith only [h1, abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * 0))]
          rw [← hP2] at hle; linarith only [hle]
    have hfin_S : IsPrepFinite Pt C.Jsp C.Kin (fun x => -(refSdotU ν (y.β t) x / Pt ^ (3 / 2 : ℝ))) (fun x => -(refSdotV ν (y.β t) x / Pt ^ (3 / 2 : ℝ))) :=
      isPrepFinite_of_poly_bound (M := Nprof.eval at' * Pt ^ (1 / 2 : ℝ)) (k := 2) (by have := Nprof.eval_nonneg hat0.le; positivity)
        (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
          rw [abs_neg, abs_neg, abs_div, abs_div, abs_of_pos hP32_pos, ← add_div, div_le_iff₀ hP32_pos]
          have hP2 : Pt ^ (1 / 2 : ℝ) * Pt ^ (3 / 2 : ℝ) = Pt ^ 2 := by rw [← Real.rpow_add hPt0]; norm_num
          have h1 := hp_t.2 x hx
          have hle : |refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x| ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 := by
            linarith only [h1, abs_nonneg (refF0U ν (y.β t) x), abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * 0))]
          rw [← hP2] at hle; linarith only [hle]
    have hmem_F0 : MemLp (fun x => ((refF0U ν (y.β t) x / Pt ^ (3 / 2 : ℝ) : ℝ) : ℂ)) 2 (ouMeasure at') :=
      memLp_ouMeasure_of_poly_bound (M := Nprof.eval at' * Pt ^ 2 / Pt ^ (3 / 2 : ℝ)) hat0 2 (hF0_m.div_const _) fun x hx => by
        rw [abs_div, abs_of_pos hP32_pos, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith only [hp_t.2 x hx, abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * 0))]) hP32_pos.le
    have hmem_Su : MemLp (fun x => ((-(refSdotU ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) : ℝ) : ℂ)) 2 (ouMeasure at') :=
      memLp_ouMeasure_of_poly_bound (M := Nprof.eval at' * Pt ^ 2 / Pt ^ (3 / 2 : ℝ)) hat0 2 (hSu_m.div_const _).neg fun x hx => by
        rw [abs_neg, abs_div, abs_of_pos hP32_pos, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith only [hp_t.2 x hx, abs_nonneg (refF0U ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * 0))]) hP32_pos.le
    have hmem_Sv : MemLp (fun x => ((-(refSdotV ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) : ℝ) : ℂ)) 2 (ouMeasure at') :=
      memLp_ouMeasure_of_poly_bound (M := Nprof.eval at' * Pt ^ 2 / Pt ^ (3 / 2 : ℝ)) hat0 2 (hSv_m.div_const _).neg fun x hx => by
        rw [abs_neg, abs_div, abs_of_pos hP32_pos, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith only [hp_t.2 x hx, abs_nonneg (refF0U ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * 0))]) hP32_pos.le
    have hfin_diff : IsPrepFinite Pt C.Jsp C.Kin
        (fun x => refF0U ν (y.β t) x / Pt ^ (3 / 2 : ℝ) + -(refSdotU ν (y.β t) x / Pt ^ (3 / 2 : ℝ)))
        (fun x => 0 + -(refSdotV ν (y.β t) x / Pt ^ (3 / 2 : ℝ))) :=
      isPrepFinite_of_poly_bound (M := Nprof.eval at' * Pt ^ (1 / 2 : ℝ)) (k := 2) (by have := Nprof.eval_nonneg hat0.le; positivity)
        (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
          have htri := abs_add_le (refF0U ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) (-(refSdotU ν (y.β t) x / Pt ^ (3 / 2 : ℝ)))
          rw [abs_neg, abs_div, abs_div, abs_of_pos hP32_pos] at htri
          rw [zero_add, abs_neg, abs_div, abs_of_pos hP32_pos]
          have hP2 : Pt ^ (1 / 2 : ℝ) * Pt ^ (3 / 2 : ℝ) = Pt ^ 2 := by rw [← Real.rpow_add hPt0]; norm_num
          have h1 := hp_t.2 x hx
          have hle : (|refF0U ν (y.β t) x| + |refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x|) / Pt ^ (3 / 2 : ℝ) ≤
              Nprof.eval at' * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 := by
            rw [div_le_iff₀ hP32_pos]
            have hle' : |refF0U ν (y.β t) x| + |refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x| ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 := by
              linarith only [h1, abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * 0))]
            rw [← hP2] at hle'; linarith only [hle']
          have hrew : |refF0U ν (y.β t) x| / Pt ^ (3 / 2 : ℝ) + |refSdotU ν (y.β t) x| / Pt ^ (3 / 2 : ℝ) + |refSdotV ν (y.β t) x| / Pt ^ (3 / 2 : ℝ) =
              (|refF0U ν (y.β t) x| + |refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x|) / Pt ^ (3 / 2 : ℝ) := by ring
          linarith only [htri, hrew, hle]
    have hprep_diff : prepFnNorm at' Pt C.H C.Jsp C.Kin
        (fun x => refF0U ν (y.β t) x / Pt ^ (3 / 2 : ℝ) + -(refSdotU ν (y.β t) x / Pt ^ (3 / 2 : ℝ)))
        (fun x => 0 + -(refSdotV ν (y.β t) x / Pt ^ (3 / 2 : ℝ))) ≤ 2 * Nprof.eval at' := by
      have hmem_zero : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure at') := by
        convert (MeasureTheory.MemLp.zero (p := 2) (μ := ouMeasure at') : MemLp (fun _ : ℝ => (0 : ℂ)) 2 (ouMeasure at')) using 1
      have hadd := prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le hcut_nn hmem_F0 hmem_zero hmem_Su hmem_Sv hfin_F0 hfin_S
      rw [prepFnNorm_neg_eq] at hadd
      have hnn := prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) (K := C.Kin) hPt0.le hcut_nn (fun _ => 0)
        (fun x => (profW ν (y.β t) x - (calW (y.β t) + 2 * 0)) / Pt ^ (3 / 2 : ℝ))
      linarith only [hadd, hp_t.1, hnn]
    set sc := (y.state t).speedE ν ρ * Pt ^ (3 / 2 : ℝ)
    have hGu_eq : Gu t = fun x => sc * (refF0U ν (y.β t) x / Pt ^ (3 / 2 : ℝ) + -(refSdotU ν (y.β t) x / Pt ^ (3 / 2 : ℝ))) := by
      funext x; simp only [Gu, ite_eq_left ht, sc]; field_simp [hP32_pos.ne']; ring
    have hGv_eq : Gv t = fun x => sc * (0 + -(refSdotV ν (y.β t) x / Pt ^ (3 / 2 : ℝ))) := by
      funext x; simp only [Gv, ite_eq_left ht, sc]; field_simp [hP32_pos.ne']; ring
    have hsc_bd : |sc| ≤ Ng.eval at' * (NrpP32.eval at' * NrpBp.eval at') * Real.exp (c_A3 * at') := by
      dsimp only [sc]; rw [abs_of_nonneg (mul_nonneg he_nn hP32_pos.le)]
      have h1 := mul_le_mul_of_nonneg_right he_hi hP32_pos.le
      have h2 := mul_le_mul_of_nonneg_left hpow_exp (Ng.eval_nonneg hat0.le)
      linarith only [h1, h2]
    constructor
    · rw [hGu_eq, hGv_eq]
      have hsm := (prepFnNorm_smul_le (a := at') (H := C.H) (c := sc) hPt0.le hcut_nn hfin_diff).trans
        (mul_le_mul hsc_bd hprep_diff (prepFnNorm_nonneg hPt0.le hcut_nn _ _) (by have := Ng.eval_nonneg hat0.le; have := NrpP32.eval_nonneg hat0.le; have := NrpBp.eval_nonneg hat0.le; positivity))
      rw [hNin_eq]; linarith only [hsm]
    · intro x hx
      simp only [Gu, Gv, ite_eq_left ht, abs_neg, abs_mul, abs_of_nonneg he_nn, ← mul_add]
      have htri := abs_sub (refF0U ν (y.β t) x) (refSdotU ν (y.β t) x)
      have hle : |refF0U ν (y.β t) x| + |refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x| ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 := by
        linarith only [hp_t.2 x hx, abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * 0))]
      have hP2 : Pt ^ 2 = Pt ^ (3 / 2 : ℝ) * Pt ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hPt0]; norm_num
      have h1 : (y.state t).speedE ν ρ * (|refF0U ν (y.β t) x - refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x|) ≤
          (y.state t).speedE ν ρ * (Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [htri, hle]) he_nn
      have h2 := mul_le_mul_of_nonneg_right he_hi (show 0 ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 by have := Nprof.eval_nonneg hat0.le; positivity)
      rw [hP2] at h1 h2
      have hrew2 : Ng.eval at' * (y.β t) ^ (-pExp ρ) * (Nprof.eval at' * (Pt ^ (3 / 2 : ℝ) * Pt ^ (1 / 2 : ℝ)) * (1 + x) ^ 2) =
          (Ng.eval at' * Nprof.eval at' * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2) * (Pt ^ (3 / 2 : ℝ) * (y.β t) ^ (-pExp ρ)) := by ring
      rw [hrew2] at h2
      have h3 := mul_le_mul_of_nonneg_left hpow_exp (show 0 ≤ Ng.eval at' * Nprof.eval at' * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 by have := Ng.eval_nonneg hat0.le; have := Nprof.eval_nonneg hat0.le; positivity)
      have hnn : 0 ≤ Ng.eval at' * Nprof.eval at' * (NrpP32.eval at' * NrpBp.eval at') * Real.exp (c_A3 * at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 := by
        have := Ng.eval_nonneg hat0.le; have := Nprof.eval_nonneg hat0.le; have := NrpP32.eval_nonneg hat0.le; have := NrpBp.eval_nonneg hat0.le; positivity
      have hrew3 : (Ng.eval at' * Nprof.eval at' * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2) * (NrpP32.eval at' * NrpBp.eval at' * Real.exp (c_A3 * at')) =
          Ng.eval at' * Nprof.eval at' * (NrpP32.eval at' * NrpBp.eval at') * Real.exp (c_A3 * at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 := by ring
      rw [hrew3] at h3
      rw [hNin_eq]; linarith only [h1, h2, h3, hnn]
  have hres := (hpr y s₀ S Gu Gv hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))
    hH1 hGu_m hGv_m hG_bds s hs hβs).2
  set as := refA ν (y.β s); set Ps := refP ν (y.β s); set Δs := deltaScale M₀ ρ as (y.β s); set Ss := PF.five (y.β s) hβs
  have hFs := hF (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have hPs0 : 0 < Ps := by linarith only [hFs.2.2.2.1]
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hBs0 : 0 < (y.state s).B ρ := Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (hctx.K_pos s hs))) _
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hesq_tc : (y.state s).speedE ν ρ * √Ps / Δs ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_e_sqrtP_div_delta (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hexp_s : Real.exp (c_A3 * as) ≤ C_e * NrpP32.eval as * NrpBp.eval as * ((y.state s).speedE ν ρ * √Ps / Δs) * Ps * Δs := by
    have h1 := (hrpP32 (y.β s) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge s hs))))).2.2.2
    have h2 := (hrpBp (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))).2.1
    have hbp_e := hsc_s.2.2.2.2.2.2.2.1
    have hexp : Real.exp (c_A3 * as) = Real.exp ((3 / 2 / 2 : ℝ) * as) * Real.exp ((-pExp ρ / 2) * as) := by
      rw [← Real.exp_add]; congr 1; dsimp only [c_A3]; ring
    rw [hexp]
    have hm := mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_left hbp_e (NrpBp.eval_nonneg has0.le)))
      (Real.exp_pos _).le (mul_nonneg (NrpP32.eval_nonneg has0.le) (Real.rpow_nonneg hPs0.le _))
    refine hm.trans_eq ?_
    have hP32 : Ps ^ (3 / 2 : ℝ) = √Ps * Ps := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hPs0.ne']; norm_num
    rw [hP32]; field_simp [hΔs0.ne']; ring
  have hNfin_eq : Nfin.eval as = C_e * (Nout.eval as * NrpP32.eval as * NrpBp.eval as) := by
    dsimp only [Nfin]; simp only [PosPoly.eval_mul, PosPoly.eval_const]; ring
  have hfr1 := (frakC_bounds tp has0.le).1
  have hcongr : Set.EqOn (projRowKernel PF ρ y s₀ s hβs Gu Gv)
      (projRowKernel PF ρ y s₀ s hβs (fun t x => (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x))
        (fun t x => -((y.state t).speedE ν ρ * refSdotV ν (y.β t) x))) (Icc s₀ S) := fun t ht => by
    unfold projRowKernel
    have h1 : Gu t = fun x => (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x) := by funext x; simp only [Gu, ite_eq_left ht]
    have h2 : Gv t = fun x => -((y.state t).speedE ν ρ * refSdotV ν (y.β t) x) := by funext x; simp only [Gv, ite_eq_left ht]
    simp only [h1, h2]
  refine ⟨hres.1.congr_fun hcongr measurableSet_Icc,
    hres.2.1.congr_fun (fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)) measurableSet_Icc,
    hres.2.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc, ?_, ?_⟩
  · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)]
    refine hres.2.2.2.1.trans ?_
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_s (Nout.eval_nonneg has0.le)) hPs0.le
    have hrew : Nout.eval as * (C_e * NrpP32.eval as * NrpBp.eval as * ((y.state s).speedE ν ρ * √Ps / Δs) * Ps * Δs) / Ps =
        Nfin.eval as * ((y.state s).speedE ν ρ * √Ps / Δs * Δs) := by rw [hNfin_eq]; field_simp [hPs0.ne']
    rw [hrew] at h1
    have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hesq_tc hΔs0.le).trans
      (le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 hΔs0.le) hfr1)) (Nfin.eval_nonneg has0.le)
    change _ ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs
    linarith only [h1, h2]
  · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)]
    refine hres.2.2.2.2.1.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hexp_s (Nout.eval_nonneg has0.le)
    have hrew : Nout.eval as * (C_e * NrpP32.eval as * NrpBp.eval as * ((y.state s).speedE ν ρ * √Ps / Δs) * Ps * Δs) =
        Nfin.eval as * ((y.state s).speedE ν ρ * √Ps / Δs * (Ps * Δs)) := by rw [hNfin_eq]; ring
    rw [hrew] at h1
    have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hesq_tc (mul_pos hPs0 hΔs0).le).trans
      (le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 (mul_pos hPs0 hΔs0).le) hfr1)) (Nfin.eval_nonneg has0.le)
    change _ ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs
    linarith only [h1, h2]

set_option maxHeartbeats 1200000 in
/-- **Row A4 (`Q_t(-(μ_t * V_{u,t}), 0)`)**: `≤ N(as) * thetaCore * tp.frakC as * Δs` in `𝒴` (and `× Ps` in `X²`),
via `fimiv7_P32_of` + `exp_a_comparable_beta_P_mu` (using `μ * √P` in `thetaCore`)! -/
theorem interior_row_A4_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : trajsourcev6_theorem_final_statement PF ρ C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hchi_hot : Need.centralspacev4_hot PF C)
    (hcr : M.central_row_bounds_static PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (_hH' : 0 < H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let f := projRowKernel PF ρ y s₀ s hβs
            (fun t x => -((y.state t).mu ν * (y.state t).cutVu ν ρ χ F x))
            (fun _ _ => 0)
          IntegrableOn f (Icc s₀ S) ∧
          IntegrableOn (fun t => Ss.augYNorm C.M (f t)) (Icc s₀ S) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ S) ∧
          (∫ t in Icc s₀ S, Ss.augYNorm C.M (f t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
          (∫ t in Icc s₀ S, ‖(f t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨_, _, hβ0_min, _, hp32_q⟩ := fimiv7_P32_of PF ρ C χ hraw hcols hchi_hot hχ
  obtain ⟨N32, β32, hβ32_0, hp32⟩ := hp32_q M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨βreg, _, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨βexp, _, hexp_cmp⟩ := exp_a_comparable_beta_P_mu PF.hν1 PF.hν2
  obtain ⟨NrpP32, βrpP32, _, hrpP32⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (3 / 2 : ℝ)
  obtain ⟨NrpΔ, βrpΔ, _, hrpΔ⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (1 - pExp ρ)
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  set c_A4 : ℝ := -(1 / (2 * ν)) + 3 / 4 + (1 - pExp ρ) / 2
  let N_tp : PosPoly := ((PosPoly.const 1 one_pos).add tp.Qstar).add tp.K
  let N_in : PosPoly := (PosPoly.const 4 (by norm_num)).mul
    (((posOneAdd.pow 2).mul (N32.mul N_tp)).mul (M₀.mul (NrpP32.mul NrpΔ)))
  obtain ⟨Nout, βpr, _, hpr⟩ := prepared_row_with_proj_bound_final_le4 PF C hThm hcr hFaRows hP34 hρ hpν M₀ Ng N_in
    c_A4 (1 / 2) 1 2 (by norm_num) one_pos (by norm_num)
  let Nfin : PosPoly := (PosPoly.const (4 * (M₀.coeff 0)⁻¹) (by have := M₀.pos_zero; positivity)).mul
    (Nout.mul (NrpP32.mul NrpΔ))
  set βstar : ℝ := max (max (max β32 βreg) (max βexp βrpP32)) (max (max βrpΔ βF) (max βpr 16))
  have hβstar_min : βmin ≤ βstar := (hβ0_min.trans hβ32_0).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀
    (fun t ht => (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    hH1 hH2 hH3 hTube
  have hm_Vu := hreg_all.hm_Vu
  have hm_μ := hreg_all.hm_μ
  have hp32_all := hp32 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hβ_min hH1 hH2 hH3 hTube
  let Gu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then -((y.state t).mu ν * (y.state t).cutVu ν ρ χ F x) else 0
  let Gv : ℝ → ℝ → ℝ := fun _ _ => 0
  have hGu_m : Measurable (Function.uncurry Gu) := by
    have heq : Function.uncurry Gu = fun p => -((if p.1 ∈ Icc s₀ S then (y.state p.1).mu ν else 0) *
        (if p.1 ∈ Icc s₀ S then (y.state p.1).cutVu ν ρ χ F p.2 else 0)) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · simp only [Function.uncurry, Gu, ite_eq_left ht]
      · simp only [Function.uncurry, Gu, ite_eq_right ht, mul_zero, neg_zero]
    rw [heq]; exact ((hm_μ.comp measurable_fst).mul hm_Vu).neg
  have hGv_m : Measurable (Function.uncurry Gv) := measurable_const
  have hG_bds : ∀ t ∈ Icc s₀ S,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_in.eval at' * Real.exp (c_A4 * at') ∧
      ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_in.eval at' * Real.exp (c_A4 * at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 := fun t ht => by
    have hβt := hβ_min t ht
    set at' := refA ν (y.β t); set Pt := refP ν (y.β t); set Δt := deltaScale M₀ ρ at' (y.β t)
    have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
    have hPt0 : 0 < Pt := by linarith only [hPt8]
    have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))]
    have hΔt0 : 0 < Δt := mul_pos (PosPoly.eval_pos M₀ hat0.le) (Real.rpow_pos_of_pos hβt0 _)
    have hcut_nn : 0 ≤ cutPoint C.Kin Pt := by
      unfold cutPoint
      have hlogP8 : 8 ≤ Real.log Pt := by
        have h1' : Real.exp 8 ≤ Pt := by
          have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
          have := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num : 8 ≠ 0)
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hPt8]
        have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
      have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
      linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] : 0 ≤ C.Kin * Real.log Pt - innerC0) hPt0.le]
    have hp_t := hp32_all t ht hβt
    simp only [state_a_eq, state_P_eq] at hp_t
    have hex_t := hexp_cmp (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    have hμ0 : 0 ≤ (y.state t).mu ν := hFt.2.2.2.2.2.2.2.1.le
    have hpow_exp : (y.state t).mu ν * (Pt ^ (3 / 2 : ℝ) * Δt) ≤
        4 * (1 + at') ^ 2 * M₀.eval at' * (NrpP32.eval at' * NrpΔ.eval at') * Real.exp (c_A4 * at') := by
      have h1 := (hrpP32 (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))).2.2.1
      have h2 := (hrpΔ (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))).1
      have hμ_le : (y.state t).mu ν ≤ 4 * (1 + at') ^ 2 * Real.exp (-(at' / (2 * ν))) :=
        hex_t.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hat0.le (by linarith) 2) (by norm_num)) (Real.exp_pos _).le)
      have hPΔ : Pt ^ (3 / 2 : ℝ) * Δt ≤ M₀.eval at' * (NrpP32.eval at' * NrpΔ.eval at') *
          (Real.exp ((3 / 2 / 2 : ℝ) * at') * Real.exp (((1 - pExp ρ) / 2) * at')) := by
        unfold Δt deltaScale
        have hm := mul_le_mul h1 h2 (Real.rpow_nonneg hβt0.le _) (mul_nonneg (NrpP32.eval_nonneg hat0.le) (Real.exp_pos _).le)
        have hm2 := mul_le_mul_of_nonneg_left hm (M₀.eval_nonneg hat0.le)
        linarith only [hm2, show Pt ^ (3 / 2 : ℝ) * (M₀.eval at' * (y.β t) ^ (1 - pExp ρ)) = M₀.eval at' * (Pt ^ (3 / 2 : ℝ) * (y.β t) ^ (1 - pExp ρ)) by ring,
          show M₀.eval at' * (NrpP32.eval at' * Real.exp ((3 / 2 / 2 : ℝ) * at') * (NrpΔ.eval at' * Real.exp (((1 - pExp ρ) / 2) * at'))) =
            M₀.eval at' * (NrpP32.eval at' * NrpΔ.eval at') * (Real.exp ((3 / 2 / 2 : ℝ) * at') * Real.exp (((1 - pExp ρ) / 2) * at')) by ring]
      have hexp : Real.exp (-(at' / (2 * ν))) * (Real.exp ((3 / 2 / 2 : ℝ) * at') * Real.exp (((1 - pExp ρ) / 2) * at')) = Real.exp (c_A4 * at') := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [c_A4]; ring
      exact (mul_le_mul hμ_le hPΔ (by positivity) (by positivity)).trans_eq (by rw [← hexp]; ring)
    have hNin_eq : N_in.eval at' = 4 * ((1 + at') ^ 2 * (N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at'))) *
        (M₀.eval at' * (NrpP32.eval at' * NrpΔ.eval at')) := by
      dsimp only [N_in, N_tp]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, PosPoly.eval_pow, eval_posOneAdd]; ring
    set sc0 := Pt ^ (3 / 2 : ℝ) * Δt
    have hsc0_pos : 0 < sc0 := mul_pos (Real.rpow_pos_of_pos hPt0 _) hΔt0
    have hfin_Vu : IsPrepFinite Pt C.Jsp C.Kin (fun x => (y.state t).cutVu ν ρ χ F x / sc0) (fun _ => 0) :=
      isPrepFinite_of_poly_bound (M := N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') * Pt ^ (1 / 2 : ℝ)) (k := 2)
        (by have := N32.eval_nonneg hat0.le; have := tp.Qstar.eval_nonneg hat0.le; have := tp.K.eval_nonneg hat0.le; positivity)
        (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
          rw [abs_zero, add_zero, abs_div, abs_of_pos hsc0_pos, div_le_iff₀ hsc0_pos]
          have h1 : |(y.state t).cutVu ν ρ χ F x| ≤ N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') * Pt ^ 2 * Δt * (1 + x) ^ 2 := by
            linarith only [hp_t.2 x hx, abs_nonneg ((y.state t).cutVv ν ρ χ T x), abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt x),
              abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt x), abs_nonneg ((y.state t).remRu PF ρ χ F T hβt x), abs_nonneg ((y.state t).remRv PF ρ χ F T hβt x)]
          have hP2 : Pt ^ (1 / 2 : ℝ) * Pt ^ (3 / 2 : ℝ) = Pt ^ 2 := by rw [← Real.rpow_add hPt0]; norm_num
          refine h1.trans_eq ?_; dsimp only [sc0]; rw [← hP2]; ring
    have hprep_Vu : prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => (y.state t).cutVu ν ρ χ F x / sc0) (fun _ => 0) ≤
        N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') := by
      have hnn1 := prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) (K := C.Kin) hPt0.le hcut_nn
        (fun x => (y.state t).cutVu ν ρ χ F x / sc0) (fun x => (y.state t).cutVv ν ρ χ T x / sc0)
      have hnn3 := prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) (K := C.Kin) hPt0.le hcut_nn
        (fun x => (y.state t).filtWu PF ρ χ F T hβt x / sc0) (fun x => (y.state t).filtWv PF ρ χ F T hβt x / sc0)
      have hnn4 := prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) (K := C.Kin) hPt0.le hcut_nn
        (fun x => (y.state t).remRu PF ρ χ F T hβt x / sc0) (fun x => (y.state t).remRv PF ρ χ F T hβt x / sc0)
      linarith only [hp_t.1, hnn1, hnn3, hnn4]
    constructor
    · have hGu_eq : Gu t = fun x => -((y.state t).mu ν * sc0) * ((y.state t).cutVu ν ρ χ F x / sc0) := by
        funext x; simp only [Gu, ite_eq_left ht]; field_simp [hsc0_pos.ne']
      have hGv_eq : Gv t = fun x => -((y.state t).mu ν * sc0) * (0 : ℝ) := by funext x; simp [Gv]
      rw [hGu_eq, hGv_eq]
      have hsc_bd : |-((y.state t).mu ν * sc0)| ≤
          4 * (1 + at') ^ 2 * M₀.eval at' * (NrpP32.eval at' * NrpΔ.eval at') * Real.exp (c_A4 * at') := by
        rw [abs_neg, abs_of_nonneg (mul_nonneg hμ0 hsc0_pos.le)]; exact hpow_exp
      have hsm := (prepFnNorm_smul_le (a := at') (H := C.H) (c := -((y.state t).mu ν * sc0)) hPt0.le hcut_nn hfin_Vu).trans
        (mul_le_mul hsc_bd hprep_Vu
          (prepFnNorm_nonneg hPt0.le hcut_nn _ _) (by have := M₀.eval_nonneg hat0.le; have := NrpP32.eval_nonneg hat0.le; have := NrpΔ.eval_nonneg hat0.le; positivity))
      exact hsm.trans_eq (by rw [hNin_eq]; ring)
    · intro x hx
      simp only [Gu, Gv, ite_eq_left ht, abs_zero, add_zero, abs_neg, abs_mul, abs_of_nonneg hμ0]
      have h1 : |(y.state t).cutVu ν ρ χ F x| ≤ N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') * Pt ^ 2 * Δt * (1 + x) ^ 2 := by
        linarith only [hp_t.2 x hx, abs_nonneg ((y.state t).cutVv ν ρ χ T x), abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt x),
          abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt x), abs_nonneg ((y.state t).remRu PF ρ χ F T hβt x), abs_nonneg ((y.state t).remRv PF ρ χ F T hβt x)]
      have hP2 : Pt ^ 2 = Pt ^ (3 / 2 : ℝ) * Pt ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hPt0]; norm_num
      have h2 := mul_le_mul_of_nonneg_left h1 hμ0
      rw [hP2] at h2
      have hrew2 : (y.state t).mu ν * (N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') * (Pt ^ (3 / 2 : ℝ) * Pt ^ (1 / 2 : ℝ)) * Δt * (1 + x) ^ 2) =
          (N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2) * ((y.state t).mu ν * (Pt ^ (3 / 2 : ℝ) * Δt)) := by ring
      rw [hrew2] at h2
      have h3 := mul_le_mul_of_nonneg_left hpow_exp
        (show 0 ≤ N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 by
          have := N32.eval_nonneg hat0.le; have := tp.Qstar.eval_nonneg hat0.le; have := tp.K.eval_nonneg hat0.le; positivity)
      exact h2.trans (h3.trans_eq (by rw [hNin_eq]; ring))
  have hres := (hpr y s₀ S Gu Gv hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))
    hH1 hGu_m hGv_m hG_bds s hs hβs).2
  set as := refA ν (y.β s); set Ps := refP ν (y.β s); set Δs := deltaScale M₀ ρ as (y.β s); set Ss := PF.five (y.β s) hβs
  have hFs := hF (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have has1 : 1 ≤ as := by linarith only [hFs.1]
  have hPs0 : 0 < Ps := by linarith only [hFs.2.2.2.1]
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hBs0 : 0 < (y.state s).B ρ := Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (hctx.K_pos s hs))) _
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hμsq_tc : (y.state s).mu ν * √Ps ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_mu_sqrtP (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hexp_s : Real.exp (c_A4 * as) ≤ 4 * (M₀.coeff 0)⁻¹ * NrpP32.eval as * NrpΔ.eval as * ((y.state s).mu ν * √Ps) * Ps * Δs := by
    have hex_s := hexp_cmp (y.β s) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge s hs))))
    have h1 := (hrpP32 (y.β s) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge s hs))))).2.2.2
    have h2 := (hrpΔ (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))).2.1
    have hμ_ge : Real.exp (-(as / (2 * ν))) ≤ 4 * (y.state s).mu ν := by
      simp only [state_mu_eq]
      have hA : (1 / 4) * Real.exp (-(as / (2 * ν))) ≤ (1 / 4) * as * Real.exp (-(as / (2 * ν))) := by
        have := le_mul_of_one_le_right (Real.exp_pos (-(as / (2 * ν)))).le has1; linarith only [this]
      linarith only [hA, hex_s.2.2.2.2.1]
    have hM0_le : M₀.coeff 0 ≤ M₀.eval as := by
      have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      simpa [PosPoly.eval] using Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg has0.le j)) h0
    have hβΔ : (y.β s) ^ (1 - pExp ρ) ≤ (M₀.coeff 0)⁻¹ * Δs := by
      have hΔlo : M₀.coeff 0 * (y.β s) ^ (1 - pExp ρ) ≤ Δs := mul_le_mul_of_nonneg_right hM0_le (Real.rpow_nonneg hβs0.le _)
      have := mul_le_mul_of_nonneg_left hΔlo (inv_nonneg.mpr M₀.pos_zero.le)
      rwa [← mul_assoc, inv_mul_cancel₀ M₀.pos_zero.ne', one_mul] at this
    have hexp : Real.exp (c_A4 * as) = Real.exp (-(as / (2 * ν))) * (Real.exp ((3 / 2 / 2 : ℝ) * as) * Real.exp (((1 - pExp ρ) / 2) * as)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [c_A4]; ring
    rw [hexp]
    have hm1 := mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_left hβΔ (NrpΔ.eval_nonneg has0.le)))
      (Real.exp_pos _).le (mul_nonneg (NrpP32.eval_nonneg has0.le) (Real.rpow_nonneg hPs0.le _))
    have hm2 := mul_le_mul hμ_ge hm1 (by positivity) (by simp only [state_mu_eq]; linarith only [hFs.2.2.2.2.2.2.2.1])
    refine hm2.trans_eq ?_
    have hP32 : Ps ^ (3 / 2 : ℝ) = √Ps * Ps := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hPs0.ne']; norm_num
    rw [hP32]; ring
  have hNfin_eq : Nfin.eval as = 4 * (M₀.coeff 0)⁻¹ * (Nout.eval as * NrpP32.eval as * NrpΔ.eval as) := by
    dsimp only [Nfin]; simp only [PosPoly.eval_mul, PosPoly.eval_const]; ring
  have hfr1 := (frakC_bounds tp has0.le).1
  have hcongr : Set.EqOn (projRowKernel PF ρ y s₀ s hβs Gu Gv)
      (projRowKernel PF ρ y s₀ s hβs (fun t x => -((y.state t).mu ν * (y.state t).cutVu ν ρ χ F x)) (fun _ _ => 0)) (Icc s₀ S) :=
    fun t ht => by
      unfold projRowKernel
      have h1 : Gu t = fun x => -((y.state t).mu ν * (y.state t).cutVu ν ρ χ F x) := by funext x; simp only [Gu, ite_eq_left ht]
      simp only [h1, Gv]
  refine ⟨hres.1.congr_fun hcongr measurableSet_Icc,
    hres.2.1.congr_fun (fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)) measurableSet_Icc,
    hres.2.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc, ?_, ?_⟩
  · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)]
    refine hres.2.2.2.1.trans ?_
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_s (Nout.eval_nonneg has0.le)) hPs0.le
    have hrew : Nout.eval as * (4 * (M₀.coeff 0)⁻¹ * NrpP32.eval as * NrpΔ.eval as * ((y.state s).mu ν * √Ps) * Ps * Δs) / Ps =
        Nfin.eval as * ((y.state s).mu ν * √Ps * Δs) := by rw [hNfin_eq]; field_simp [hPs0.ne']
    rw [hrew] at h1
    have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hμsq_tc hΔs0.le).trans
      (le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 hΔs0.le) hfr1)) (Nfin.eval_nonneg has0.le)
    change _ ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs
    linarith only [h1, h2]
  · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)]
    refine hres.2.2.2.2.1.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hexp_s (Nout.eval_nonneg has0.le)
    have hrew : Nout.eval as * (4 * (M₀.coeff 0)⁻¹ * NrpP32.eval as * NrpΔ.eval as * ((y.state s).mu ν * √Ps) * Ps * Δs) =
        Nfin.eval as * ((y.state s).mu ν * √Ps * (Ps * Δs)) := by rw [hNfin_eq]; ring
    rw [hrew] at h1
    have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hμsq_tc (mul_pos hPs0 hΔs0).le).trans
      (le_mul_of_one_le_right (mul_nonneg htc.2.2.2.2.2.2.2.2 (mul_pos hPs0 hΔs0).le) hfr1)) (Nfin.eval_nonneg has0.le)
    change _ ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs
    linarith only [h1, h2]

end ThermoBlowup.Dyn.Final.A
