/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track D (Part 8a): D2 Part 1 Sharp-`X²` Causal Rows A1, A2a, A2b, A3, A4

Proves sharp `X²` causal integral bounds on `Icc s₀ s` at scale `calS = ambientS Ps Δs`
for the first 5 Group A rows (`A1, A2a, A2b, A3, A4`) using `FinD7.prepared_row_sharpX_bound`,
`FinD7.sharp_scale_dominance`, and ONLY true literal hypotheses (ZERO false `Need.*` from `SEAMS.md`):
- `sharpX_row_A1` (`Q_t(c_t D V_t)`) via `hphase : fimiv7_phase_statement'` + `hpinned`,
- `sharpX_row_A2a` (`Q_t(nonlinExp_t)`) via `hBurn : fimiv7_allpairinterface_final_statement`,
- `sharpX_row_A2b` (`Q_t(annDiff_t)`) via `annDiff_prep_and_env`,
- `sharpX_row_A3` (`Q_t(e_t (F₀ - Ṡ))`) via `fimiv7_P32_profiles_proved`,
- `sharpX_row_A4` (`Q_t(-μ_t (V_u, 0))`) via `hP32 : fimiv7_P32_statement'`.
-/
import ThermoBlowup.FinD7

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real InnerProductSpace ComplexConjugate

namespace ThermoBlowup.Dyn.Final.D

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA ThermoBlowup.Dyn.Final

/-! ### 0. Shared tiny helper for `0 ≤ cutPoint C.Kin Pt` -/

lemma cutPoint_Kin_nonneg_of_P8 (C : CutsData) {Pt : ℝ} (hPt8 : 10 ^ 8 ≤ Pt) :
    0 ≤ cutPoint C.Kin Pt := by
  have hPt0 : 0 < Pt := by linarith only [hPt8]
  unfold cutPoint
  have hlogP8 : 8 ≤ Real.log Pt := by
    have h1' : Real.exp 8 ≤ Pt := by
      have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
      have hpow := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num : 8 ≠ 0)
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith only [hpow, hPt8]
    have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
  have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
  linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] : 0 ≤ C.Kin * Real.log Pt - innerC0) hPt0.le]

lemma setIntegral_fst_norm_le_of_eqOn {a s₀ s B : ℝ} {f g : ℝ → AugSpace a}
    (h : Set.EqOn f g (Icc s₀ s)) (hB : (∫ t in Icc s₀ s, ‖(f t).1‖) ≤ B) :
    (∫ t in Icc s₀ s, ‖(g t).1‖) ≤ B := by
  have heq : (∫ t in Icc s₀ s, ‖(g t).1‖) = ∫ t in Icc s₀ s, ‖(f t).1‖ :=
    setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (fun v : AugSpace a => ‖v.1‖) (h ht).symm
  exact heq.le.trans hB

/-! ### 1. Sharp `X²` Row A1 (`Q_t(c_t * dilOp V_t)`) -/

set_option maxHeartbeats 1600000 in
theorem sharpX_row_A1 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : trajsourcev6_theorem_final_statement PF ρ C)
    (hOp : Need.artificialv4_opnorm_kernel PF C)
    (hphase : fimiv7_phase_statement' PF ρ C χ)
    (hpinned : filteredprepv6_pinned_statement' PF C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcr : Need.central_row_bounds PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (sp : SharpTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (_hH' : 2 ≤ H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
        ExactGaugeH3On PF ρ χ F T y (Icc s₀ s₁) s₀ s₁ →
        SharpTube' PF ρ C χ M₀ sp F T y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let calS := ambientS Ps Δs
          let f := projRowKernel PF ρ y s₀ s hβs
            (fun t x => y.cVelOn ν (Icc s₀ s₁) t * dilOp ((y.state t).cutVu ν ρ χ F) x)
            (fun t x => y.cVelOn ν (Icc s₀ s₁) t * dilOp ((y.state t).cutVv ν ρ χ T) x)
          IntegrableOn f (Icc s₀ s) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ s) ∧
          (∫ t in Icc s₀ s, ‖(f t).1‖) ≤ N.eval as * sharpCore ν ρ M₀ H' ys * sp.frakC as * calS := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith only [hν1], hν2.le⟩
  set tp := sharpTubeToCoarseParams sp
  obtain ⟨βct, _, _, hct⟩ := sharpTube_to_coarseTube PF C χ hρ hpν M₀ Ng sp
  obtain ⟨_, Nb, _, Nς, hph_fam⟩ := hphase hχ
  obtain ⟨_, βph, _, hβph_min, hph⟩ := hph_fam M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨Npin, βpin, _, hpin_q⟩ := hpinned
  obtain ⟨_, hpin⟩ := hpin_q 0
  obtain ⟨βreg, _, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsc, _, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨_, βsh, _, _, hsh⟩ := sharp_scale_dominance hν1 hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨NrpP, βrpP, _, hrpP⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 1
  obtain ⟨NrpΔ, βrpΔ, _, hrpΔ⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (2 - 2 * pExp ρ)
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  set c_A1 : ℝ := 1 / 2 + (1 - pExp ρ)
  let Nc_core : PosPoly := Nς.mul ((((PosPoly.const 1 one_pos).add Nb).add
    ((Ng.add (PosPoly.const 2 two_pos)).mul (PosPoly.const (M₀.coeff 0)⁻¹ (inv_pos.mpr M₀.pos_zero)))))
  let Ndv_core : PosPoly := (PosPoly.const 8 (by norm_num)).mul ((PosPoly.const 1 one_pos).add Npin)
  let Nfrak : PosPoly := ((((PosPoly.const 1 one_pos).add tp.CD).add tp.CZ).add (tp.K.add tp.Qstar))
  let N_in : PosPoly := (Nc_core.mul Ndv_core).mul ((Nfrak.mul Nfrak).mul ((NrpP.mul NrpΔ).mul (M₀.mul M₀)))
  obtain ⟨Nout, βpr, _, hpr⟩ := prepared_row_sharpX_bound PF C hThm hOp hcr hFaRows hP34 hρ hpν M₀ Ng
    c_A1 0 4 N_in 1 le_rfl one_pos
  let Nfin : PosPoly := (Nout.mul (NrpP.mul NrpΔ)).mul (PosPoly.const ((M₀.coeff 0)⁻¹ ^ 2) (by have := M₀.pos_zero; positivity))
  set βstar : ℝ := max (max (max βct βph) (max βpin βreg)) (max (max βsc βsh) (max (max βrpP βrpΔ) (max βF (max βpr 16))))
  have hβstar_min : βmin ≤ βstar := hβph_min.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hST s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ s₁, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ s₁, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  have hTube : CoarseTube' PF ρ C χ M₀ tp F T y s₀ s₁ :=
    hct y F T s₀ s₁ hctx.toChartPathCtx ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 hST
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀
    (fun t ht => (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))) hH1 hH2 hH3 hTube
  have hph_all := (hph F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hβ_min hH1 hH2 hH3 hTube).2
  have hsc_all := hsc y s₀ s₁ hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀))) hH1
  have hsh_s := hsh y s₀ s₁ hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀))) hH1 s hs
  let Gu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ s₁ ∧ 0 < x then y.cVelOn ν (Icc s₀ s₁) t * dilOp ((y.state t).cutVu ν ρ χ F) x else 0
  let Gv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ s₁ ∧ 0 < x then y.cVelOn ν (Icc s₀ s₁) t * dilOp ((y.state t).cutVv ν ρ χ T) x else 0
  have hGu_m : Measurable (Function.uncurry Gu) := by
    have heq : Function.uncurry Gu = fun p : ℝ × ℝ => (if p.1 ∈ Icc s₀ s₁ then y.cVelOn ν (Icc s₀ s₁) p.1 else 0) *
        (if p.1 ∈ Icc s₀ s₁ ∧ 0 < p.2 then dilOp ((y.state p.1).cutVu ν ρ χ F) p.2 else 0) := by
      ext ⟨t, x⟩; by_cases htx : t ∈ Icc s₀ s₁ ∧ 0 < x
      · simp only [Function.uncurry, Gu, ite_eq_left htx, ite_eq_left htx.1]
      · simp only [Function.uncurry, Gu, ite_eq_right htx, mul_zero]
    rw [heq]; exact (hreg_all.hm_cVel.comp measurable_fst).mul hreg_all.hm_DVu
  have hGv_m : Measurable (Function.uncurry Gv) := by
    have heq : Function.uncurry Gv = fun p : ℝ × ℝ => (if p.1 ∈ Icc s₀ s₁ then y.cVelOn ν (Icc s₀ s₁) p.1 else 0) *
        (if p.1 ∈ Icc s₀ s₁ ∧ 0 < p.2 then dilOp ((y.state p.1).cutVv ν ρ χ T) p.2 else 0) := by
      ext ⟨t, x⟩; by_cases htx : t ∈ Icc s₀ s₁ ∧ 0 < x
      · simp only [Function.uncurry, Gv, ite_eq_left htx, ite_eq_left htx.1]
      · simp only [Function.uncurry, Gv, ite_eq_right htx, mul_zero]
    rw [heq]; exact (hreg_all.hm_cVel.comp measurable_fst).mul hreg_all.hm_DVv
  have hG_bds : ∀ t ∈ Icc s₀ s₁,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
      IsPrepFinite Pt C.Jsp C.Kin (Gu t) (Gv t) ∧
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_in.eval at' * Real.exp (c_A1 * at') ∧
      ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_in.eval at' * Real.exp (c_A1 * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 4 := by
    intro t ht
    have hβt := hβ_min t ht
    let at' := refA ν (y.β t); let Pt := refP ν (y.β t); let Δt := deltaScale M₀ ρ at' (y.β t); let St := PF.five (y.β t) hβt
    have hFt := hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
    have hPt0 : 0 < Pt := by linarith only [hPt8]
    have hβ0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))]
    have hΔ0 : 0 < Δt := mul_pos (PosPoly.eval_pos M₀ hat0.le) (Real.rpow_pos_of_pos hβ0 _)
    have hcut_nn : 0 ≤ cutPoint C.Kin Pt := cutPoint_Kin_nonneg_of_P8 C hPt8
    have hph_t := hph_all t ht hβt
    have hsc_t := hsc_all t ht
    have hT := hTube t ht hβt
    simp only [state_a_eq, state_P_eq] at hT
    have hpin_t := hpin (y.β t) hβt ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    have hDV_eq := (hreg_all.reg_W t ht hβt).2.2
    have hc_bd : |y.cVelOn ν (Icc s₀ s₁) t| ≤ Nc_core.eval at' * Nfrak.eval at' * Δt := by
      have h1 : |y.cVelOn ν (Icc s₀ s₁) t| ≤ Nς.eval at' *
          ((tp.CZ.eval at' + (tp.K.eval at' + Nb.eval at' * tp.Qstar.eval at') + tp.CD.eval at') * Δt + (y.state t).eps ν ρ) :=
        (le_add_of_nonneg_right (abs_nonneg _)).trans hph_t.2.2.2
      have hε_Δ : (y.state t).eps ν ρ ≤ (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹ * Δt :=
        hsc_t.2.2.2.2.2.1.trans ((mul_le_mul_of_nonneg_left hsc_t.2.1 (by have := Ng.eval_nonneg hat0.le; positivity)).trans_eq (by ring))
      have hNς := Nς.eval_nonneg hat0.le; have hNb := Nb.eval_nonneg hat0.le; have hNg := Ng.eval_nonneg hat0.le
      have hCD := tp.CD.eval_nonneg hat0.le; have hCZ := tp.CZ.eval_nonneg hat0.le
      have hK := tp.K.eval_nonneg hat0.le; have hQ := tp.Qstar.eval_nonneg hat0.le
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
    let qw := (y.state t).modeQ PF ρ χ F T hβt .weak
    let qa := (y.state t).modeQ PF ρ χ F T hβt .amp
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
      have hNfeq : Nfrak.eval at' = 1 + tp.CD.eval at' + tp.CZ.eval at' + tp.K.eval at' + tp.Qstar.eval at' := by
        dsimp only [Nfrak]; simp only [PosPoly.eval_add, PosPoly.eval_const]; ring
      have hNpin_nn := Npin.eval_nonneg hat0.le; have hCD_nn := tp.CD.eval_nonneg hat0.le
      have hCZ_nn := tp.CZ.eval_nonneg hat0.le; have hK_nn := tp.K.eval_nonneg hat0.le; have hQ_nn := tp.Qstar.eval_nonneg hat0.le
      have hfac : tp.CD.eval at' + tp.Qstar.eval at' * Npin.eval at' ≤ (1 + Npin.eval at') * Nfrak.eval at' := by
        rw [hNfeq]; nlinarith only [hNpin_nn, hCD_nn, hCZ_nn, hK_nn, hQ_nn]
      have hmul := mul_le_mul_of_nonneg_right hfac (mul_nonneg (mul_nonneg hPt0.le hΔ0.le) (pow_nonneg (show 0 ≤ 1 + x by linarith only [hx]) 4))
      linarith only [htu, htv, hw1, ha1, hq1, hDW_pt x hx, hmul]
    have hDV_prep : prepFnNorm at' Pt C.H C.Jsp C.Kin
        (dilOp ((y.state t).cutVu ν ρ χ F)) (dilOp ((y.state t).cutVv ν ρ χ T)) ≤
        Ndv_core.eval at' * Nfrak.eval at' * Pt * Δt := by
      let fWu := dilOp ((y.state t).filtWu PF ρ χ F T hβt)
      let fWv := dilOp ((y.state t).filtWv PF ρ χ F T hβt)
      let fCu := fun x => qw * dilOp (St.chiU .weak) x + qa * dilOp (St.chiU .amp) x
      let fCv := fun x => qw * dilOp (St.chiV .weak) x + qa * dilOp (St.chiV .amp) x
      have hcong := prepFnNorm_congr_nonneg (a := at') (P := Pt) (H := C.H) (J := C.Jsp) (Kc := C.Kin)
        (gu₁ := dilOp ((y.state t).cutVu ν ρ χ F)) (gv₁ := dilOp ((y.state t).cutVv ν ρ χ T))
        (gu₂ := fun x => fWu x + fCu x) (gv₂ := fun x => fWv x + fCv x) hcut_nn fun x hx =>
          ⟨by dsimp only [fWu, fCu]; rw [(hDV_eq x hx).1]; ring,
           by dsimp only [fWv, fCv]; rw [(hDV_eq x hx).2]; ring⟩
      rw [hcong]
      have hm_fWu : Measurable fWu := (measurable_id.mul (measurable_deriv _)).neg
      have hm_fWv : Measurable fWv := (measurable_id.mul (measurable_deriv _)).neg
      have hmem_fWu : MemLp (fun x => (fWu x : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := tp.CD.eval at' * Pt * Δt) hat0 4 hm_fWu fun x hx =>
          by linarith only [hDW_pt x hx, abs_nonneg (fWv x)]
      have hmem_fWv : MemLp (fun x => (fWv x : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := tp.CD.eval at' * Pt * Δt) hat0 4 hm_fWv fun x hx =>
          by linarith only [hDW_pt x hx, abs_nonneg (fWu x)]
      have hmem_dchi : ∀ i ∈ centralModes,
          MemLp (fun x => (dilOp (St.chiU i) x : ℂ)) 2 (ouMeasure at') ∧
          MemLp (fun x => (dilOp (St.chiV i) x : ℂ)) 2 (ouMeasure at') := fun i hi =>
        ⟨memLp_ouMeasure_of_poly_bound (M := Npin.eval at') hat0 4 ((measurable_id.mul (measurable_deriv _)).neg) fun x hx =>
            by linarith only [hDchi_pt i hi x hx, abs_nonneg (dilOp (St.chiV i) x)],
         memLp_ouMeasure_of_poly_bound (M := Npin.eval at') hat0 4 ((measurable_id.mul (measurable_deriv _)).neg) fun x hx =>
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
        isPrepFinite_of_poly_bound (M := tp.CD.eval at' * Pt * Δt) (k := 4)
          (by have := tp.CD.eval_nonneg hat0.le; positivity) (by norm_num; linarith only [C.hJsp]) hcut_nn hDW_pt
      have hfin_dchi : ∀ i ∈ centralModes, IsPrepFinite Pt C.Jsp C.Kin (dilOp (St.chiU i)) (dilOp (St.chiV i)) := fun i hi =>
        isPrepFinite_of_poly_bound (M := Npin.eval at') (k := 4) (Npin.eval_nonneg hat0.le) (by norm_num; linarith only [C.hJsp]) hcut_nn (hDchi_pt i hi)
      have hfin_Cw : IsPrepFinite Pt C.Jsp C.Kin (fun x => qw * dilOp (St.chiU .weak) x) (fun x => qw * dilOp (St.chiV .weak) x) :=
        isPrepFinite_smul hcut_nn qw (hfin_dchi .weak hw_mem)
      have hfin_Ca : IsPrepFinite Pt C.Jsp C.Kin (fun x => qa * dilOp (St.chiU .amp) x) (fun x => qa * dilOp (St.chiV .amp) x) :=
        isPrepFinite_smul hcut_nn qa (hfin_dchi .amp ha_mem)
      have hfin_C : IsPrepFinite Pt C.Jsp C.Kin fCu fCv := isPrepFinite_add hcut_nn hfin_Cw hfin_Ca
      have hprep_W : prepFnNorm at' Pt C.H C.Jsp C.Kin fWu fWv ≤ tp.CD.eval at' * Pt * Δt := by
        have hPΔ0 : 0 < Pt * Δt := mul_pos hPt0 hΔ0
        have heqU : fWu = fun x => (Pt * Δt) * (fWu x / (Pt * Δt)) := by funext x; field_simp [hPΔ0.ne']
        have heqV : fWv = fun x => (Pt * Δt) * (fWv x / (Pt * Δt)) := by funext x; field_simp [hPΔ0.ne']
        have hfin_Wdiv : IsPrepFinite Pt C.Jsp C.Kin (fun x => fWu x / (Pt * Δt)) (fun x => fWv x / (Pt * Δt)) := by
          have := isPrepFinite_smul hcut_nn (Pt * Δt)⁻¹ hfin_W
          exact isPrepFinite_congr_nonneg hcut_nn (fun x _ => ⟨by ring, by ring⟩) this
        rw [heqU, heqV]
        have hsm := prepFnNorm_smul_le (a := at') (H := C.H) (c := Pt * Δt) hPt0.le hcut_nn hfin_Wdiv
        rw [abs_of_pos hPΔ0] at hsm
        exact hsm.trans ((mul_le_mul_of_nonneg_left hT.1 hPΔ0.le).trans_eq (by ring))
      have hprep_C : prepFnNorm at' Pt C.H C.Jsp C.Kin fCu fCv ≤ 2 * (tp.Qstar.eval at' * Npin.eval at' * Pt * Δt) := by
        have hadd := prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le hcut_nn
          (MemLp.ae_eq (ae_of_all _ fun x => by push_cast; rfl) ((hmem_dchi .weak hw_mem).1.const_mul (qw : ℂ)))
          (MemLp.ae_eq (ae_of_all _ fun x => by push_cast; rfl) ((hmem_dchi .weak hw_mem).2.const_mul (qw : ℂ)))
          (MemLp.ae_eq (ae_of_all _ fun x => by push_cast; rfl) ((hmem_dchi .amp ha_mem).1.const_mul (qa : ℂ)))
          (MemLp.ae_eq (ae_of_all _ fun x => by push_cast; rfl) ((hmem_dchi .amp ha_mem).2.const_mul (qa : ℂ)))
          hfin_Cw hfin_Ca
        have hw1 := (prepFnNorm_smul_le (a := at') (H := C.H) (c := qw) hPt0.le hcut_nn (hfin_dchi .weak hw_mem)).trans
          (mul_le_mul_of_nonneg_left (hpin_t .weak hw_mem).1 (abs_nonneg qw))
        have ha1 := (prepFnNorm_smul_le (a := at') (H := C.H) (c := qa) hPt0.le hcut_nn (hfin_dchi .amp ha_mem)).trans
          (mul_le_mul_of_nonneg_left (hpin_t .amp ha_mem).1 (abs_nonneg qa))
        have hqmul := mul_le_mul_of_nonneg_right hq_bd (Npin.eval_nonneg hat0.le)
        linarith only [hadd, hw1, ha1, hqmul]
      have hadd := prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le hcut_nn hmem_fWu hmem_fWv hmem_fCu hmem_fCv hfin_W hfin_C
      have hNdv_eq : Ndv_core.eval at' = 8 * (1 + Npin.eval at') := by
        dsimp only [Ndv_core]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
      have hNfeq : Nfrak.eval at' = 1 + tp.CD.eval at' + tp.CZ.eval at' + tp.K.eval at' + tp.Qstar.eval at' := by
        dsimp only [Nfrak]; simp only [PosPoly.eval_add, PosPoly.eval_const]; ring
      have hNpin_nn := Npin.eval_nonneg hat0.le; have hCD_nn := tp.CD.eval_nonneg hat0.le
      have hCZ_nn := tp.CZ.eval_nonneg hat0.le; have hK_nn := tp.K.eval_nonneg hat0.le; have hQ_nn := tp.Qstar.eval_nonneg hat0.le
      have hfac : 2 * tp.CD.eval at' + 4 * tp.Qstar.eval at' * Npin.eval at' ≤ 8 * (1 + Npin.eval at') * Nfrak.eval at' := by
        rw [hNfeq]; nlinarith only [hNpin_nn, hCD_nn, hCZ_nn, hK_nn, hQ_nn]
      have hmul := mul_le_mul_of_nonneg_right hfac (mul_nonneg hPt0.le hΔ0.le)
      rw [hNdv_eq]; linarith only [hadd, hprep_W, hprep_C, hmul]
    -- Combine `c_t * dilOp V_t` with `Pt * Δt^2 ≤ NrpP * NrpΔ * M₀^2 * exp(c_A1 * at')`
    have hPΔ2_exp : Pt * Δt ^ 2 ≤ (NrpP.eval at' * NrpΔ.eval at') * (M₀.eval at' * M₀.eval at') * Real.exp (c_A1 * at') := by
      have h1 := (hrpP (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))).2.2.1
      rw [Real.rpow_one] at h1
      have h2 := (hrpΔ (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))).1
      have hΔ2 : Δt ^ 2 = M₀.eval at' * M₀.eval at' * (y.β t) ^ (2 - 2 * pExp ρ) := by
        unfold Δt deltaScale
        rw [mul_pow, sq (M₀.eval at'), sq ((y.β t) ^ (1 - pExp ρ)), ← Real.rpow_add hβ0]; congr 2; ring
      have hexp : Real.exp ((1 / 2 : ℝ) * at') * Real.exp (((2 - 2 * pExp ρ) / 2) * at') = Real.exp (c_A1 * at') := by
        rw [← Real.exp_add]; congr 1; dsimp only [c_A1]; ring
      rw [hΔ2]
      have hm := mul_le_mul h1 h2 (Real.rpow_nonneg hβ0.le _) (mul_nonneg (NrpP.eval_nonneg hat0.le) (Real.exp_pos _).le)
      have hm2 := mul_le_mul_of_nonneg_right hm (mul_nonneg (M₀.eval_nonneg hat0.le) (M₀.eval_nonneg hat0.le))
      refine (le_of_eq (by ring)).trans (hm2.trans_eq ?_); rw [← hexp]; ring
    have hNin_eq : N_in.eval at' = (Nc_core.eval at' * Ndv_core.eval at') *
        ((Nfrak.eval at' * Nfrak.eval at') * ((NrpP.eval at' * NrpΔ.eval at') * (M₀.eval at' * M₀.eval at'))) := by
      dsimp only [N_in]; simp only [PosPoly.eval_mul]
    have hG_pt : ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_in.eval at' * Real.exp (c_A1 * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 4 := fun x hx => by
      rw [Real.rpow_zero, mul_one]
      by_cases hx0 : 0 < x
      · have htx : t ∈ Icc s₀ s₁ ∧ 0 < x := ⟨ht, hx0⟩
        dsimp only [Gu, Gv]; rw [ite_eq_left htx, ite_eq_left htx, abs_mul, abs_mul, ← mul_add]
        have h1 := mul_le_mul hc_bd (hDV_pt x hx) (add_nonneg (abs_nonneg _) (abs_nonneg _))
          (by have := Nc_core.eval_nonneg hat0.le; have := Nfrak.eval_nonneg hat0.le; positivity)
        have hNdv_ge : 1 + Npin.eval at' ≤ Ndv_core.eval at' := by
          dsimp only [Ndv_core]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
          linarith only [Npin.eval_nonneg hat0.le]
        have h2 : Nc_core.eval at' * Nfrak.eval at' * Δt * ((1 + Npin.eval at') * Nfrak.eval at' * Pt * Δt * (1 + x) ^ 4) ≤
            (Nc_core.eval at' * Ndv_core.eval at') * (Nfrak.eval at' * Nfrak.eval at') * (Pt * Δt ^ 2) * (1 + x) ^ 4 := by
          have hnn : 0 ≤ Nc_core.eval at' * (Nfrak.eval at' * Nfrak.eval at') * (Pt * Δt ^ 2) * (1 + x) ^ 4 := by
            have := Nc_core.eval_nonneg hat0.le; have := Nfrak.eval_nonneg hat0.le; positivity
          have hm := mul_le_mul_of_nonneg_right hNdv_ge hnn
          linarith only [hm]
        have h3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPΔ2_exp
            (show 0 ≤ (Nc_core.eval at' * Ndv_core.eval at') * (Nfrak.eval at' * Nfrak.eval at') by
              have := Nc_core.eval_nonneg hat0.le; have := Ndv_core.eval_nonneg hat0.le; have := Nfrak.eval_nonneg hat0.le; positivity))
          (pow_nonneg (show 0 ≤ 1 + x by linarith only [hx]) 4)
        rw [hNin_eq]; linarith only [h1, h2, h3]
      · have hnot : ¬ (t ∈ Icc s₀ s₁ ∧ 0 < x) := fun h => hx0 h.2
        dsimp only [Gu, Gv]; rw [ite_eq_right hnot, ite_eq_right hnot, abs_zero, add_zero]
        have := N_in.eval_nonneg hat0.le; positivity
    have hG_fin : IsPrepFinite Pt C.Jsp C.Kin (Gu t) (Gv t) :=
      isPrepFinite_of_poly_bound (M := N_in.eval at' * Real.exp (c_A1 * at')) (k := 4)
        (mul_nonneg (N_in.eval_nonneg hat0.le) (Real.exp_pos _).le) (by norm_num; linarith only [C.hJsp]) hcut_nn
        fun x hx => by simpa only [Real.rpow_zero, mul_one] using hG_pt x hx
    have hG_prep : prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_in.eval at' * Real.exp (c_A1 * at') := by
      have hfin_DV : IsPrepFinite Pt C.Jsp C.Kin (dilOp ((y.state t).cutVu ν ρ χ F)) (dilOp ((y.state t).cutVv ν ρ χ T)) :=
        isPrepFinite_of_poly_bound (k := 4) (by have := Npin.eval_nonneg hat0.le; have := Nfrak.eval_nonneg hat0.le; positivity)
          (by norm_num; linarith only [C.hJsp]) hcut_nn hDV_pt
      -- `Gu t, Gv t` agree with `c * dilOp V` on `Ioi 0`, and are `0` at `x = 0` (`|0| ≤ |c * dilOp V 0|`)
      have hcut_pos : 0 < cutPoint C.Kin Pt := by
        unfold cutPoint
        have hlogP8 : 8 ≤ Real.log Pt := by
          have h1' : Real.exp 8 ≤ Pt := by
            have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
            have hpow := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num : 8 ≠ 0)
            rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith only [hpow, hPt8]
          have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
        have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
        linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] : 0 ≤ C.Kin * Real.log Pt - innerC0) hPt0.le]
      have hle_full : prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤
          prepFnNorm at' Pt C.H C.Jsp C.Kin
            (fun x => y.cVelOn ν (Icc s₀ s₁) t * dilOp ((y.state t).cutVu ν ρ χ F) x)
            (fun x => y.cVelOn ν (Icc s₀ s₁) t * dilOp ((y.state t).cutVv ν ρ χ T) x) := by
        unfold prepFnNorm prepNorm
        have h1 : (∫ x in Ioi (0 : ℝ), (Gu t x ^ 2 + Gv t x ^ 2) * gw at' x) =
            ∫ x in Ioi (0 : ℝ), ((y.cVelOn ν (Icc s₀ s₁) t * dilOp ((y.state t).cutVu ν ρ χ F) x) ^ 2 +
              (y.cVelOn ν (Icc s₀ s₁) t * dilOp ((y.state t).cutVv ν ρ χ T) x) ^ 2) * gw at' x :=
          setIntegral_congr_fun measurableSet_Ioi fun x hx => by
            dsimp only [Gu, Gv]; rw [ite_eq_left ⟨ht, hx⟩, ite_eq_left ⟨ht, hx⟩]
        have hfin_cDV := isPrepFinite_smul hcut_nn (y.cVelOn ν (Icc s₀ s₁) t) hfin_DV
        have h2 : sSup ((fun x => |Gu t x| + |Gv t x|) '' Icc (0 : ℝ) 3) ≤
            sSup ((fun x => |y.cVelOn ν (Icc s₀ s₁) t * dilOp ((y.state t).cutVu ν ρ χ F) x| +
              |y.cVelOn ν (Icc s₀ s₁) t * dilOp ((y.state t).cutVv ν ρ χ T) x|) '' Icc (0 : ℝ) 3) := by
          obtain ⟨M1, hM1⟩ := hfin_cDV.1
          have hbdd : BddAbove ((fun x => |y.cVelOn ν (Icc s₀ s₁) t * dilOp ((y.state t).cutVu ν ρ χ F) x| +
              |y.cVelOn ν (Icc s₀ s₁) t * dilOp ((y.state t).cutVv ν ρ χ T) x|) '' Icc (0 : ℝ) 3) :=
            ⟨M1, by rintro _ ⟨x, hx, rfl⟩; exact hM1 x hx⟩
          refine csSup_le ⟨_, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩ ?_
          rintro _ ⟨x, hx, rfl⟩
          by_cases hx0 : 0 < x
          · dsimp only [Gu, Gv]; rw [ite_eq_left ⟨ht, hx0⟩, ite_eq_left ⟨ht, hx0⟩]
            exact le_csSup hbdd ⟨x, hx, rfl⟩
          · dsimp only [Gu, Gv]; rw [ite_eq_right (fun h => hx0 h.2), ite_eq_right (fun h => hx0 h.2), abs_zero, add_zero]
            exact (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (le_csSup hbdd ⟨x, hx, rfl⟩)
        have h3 : (fun x => (1 + x) ^ (-C.Jsp) * |Gu t x|) '' Ici (1 + (C.Kin * Real.log Pt - innerC0) / Pt) =
            (fun x => (1 + x) ^ (-C.Jsp) * |y.cVelOn ν (Icc s₀ s₁) t * dilOp ((y.state t).cutVu ν ρ χ F) x|) ''
              Ici (1 + (C.Kin * Real.log Pt - innerC0) / Pt) := by
          ext z; simp only [mem_image, mem_Ici]; constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
            dsimp only [Gu] <;> rw [ite_eq_left ⟨ht, lt_of_lt_of_le hcut_pos hx⟩]
        rw [h1, h3]; linarith only [h2]
      have hsm := prepFnNorm_smul_le (a := at') (H := C.H) (c := y.cVelOn ν (Icc s₀ s₁) t) hPt0.le hcut_nn hfin_DV
      have hm1 := mul_le_mul hc_bd hDV_prep (prepFnNorm_nonneg hPt0.le hcut_nn _ _)
        (by have := Nc_core.eval_nonneg hat0.le; have := Nfrak.eval_nonneg hat0.le; positivity)
      have hm2 := mul_le_mul_of_nonneg_left hPΔ2_exp
        (show 0 ≤ (Nc_core.eval at' * Ndv_core.eval at') * (Nfrak.eval at' * Nfrak.eval at') by
          have := Nc_core.eval_nonneg hat0.le; have := Ndv_core.eval_nonneg hat0.le; have := Nfrak.eval_nonneg hat0.le; positivity)
      rw [hNin_eq]; linarith only [hle_full, hsm, hm1, hm2]
    exact ⟨hG_fin, hG_prep, hG_pt⟩
  have hres := (hpr y s₀ s₁ Gu Gv hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))))
    hH1 hGu_m hGv_m hG_bds s hs hβs).2
  let as := refA ν (y.β s); let Ps := refP ν (y.β s); let Δs := deltaScale M₀ ρ as (y.β s); let calS := ambientS Ps Δs
  have hFs := hF (y.β s) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hsqPs0 : 0 < √Ps := Real.sqrt_pos.mpr hPs0
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))]
  have hsc_core := sharpCore_ge_P_neg_half (M₀ := M₀) (H' := H') (ys := y.state s)
    has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le
  have hfc1 : 1 ≤ sp.frakC as := (sharpFrakC_bounds sp has0.le).1
  have hcongr : Set.EqOn (projRowKernel PF ρ y s₀ s hβs Gu Gv)
      (projRowKernel PF ρ y s₀ s hβs
        (fun t x => y.cVelOn ν (Icc s₀ s₁) t * dilOp ((y.state t).cutVu ν ρ χ F) x)
        (fun t x => y.cVelOn ν (Icc s₀ s₁) t * dilOp ((y.state t).cutVv ν ρ χ T) x)) (Icc s₀ s) := fun t ht => by
    have ht1 : t ∈ Icc s₀ s₁ := Icc_subset_Icc_right hs.2 ht
    unfold projRowKernel
    have hpsi_eq : ∀ (hβt : βmin ≤ y.β t) (i : ModeIdx),
        (PF.five (y.β t) hβt).psiFn i (Gu t) (Gv t) =
        (PF.five (y.β t) hβt).psiFn i
          (fun x => y.cVelOn ν (Icc s₀ s₁) t * dilOp ((y.state t).cutVu ν ρ χ F) x)
          (fun x => y.cVelOn ν (Icc s₀ s₁) t * dilOp ((y.state t).cutVv ν ρ χ T) x) := fun hβt i => by
      unfold FiveModeData.psiFn
      refine congrArg (fun v : H2Space (refA ν (y.β t)) => ((PF.five (y.β t) hβt).psi i v).re) (Prod.ext ?_ ?_)
      · exact toLpOU_congr_pos fun x hx => by dsimp only [Gu]; rw [ite_eq_left ⟨ht1, hx⟩]
      · exact toLpOU_congr_pos fun x hx => by dsimp only [Gv]; rw [ite_eq_left ⟨ht1, hx⟩]
    refine congrArg (fun v : H2Space as =>
      ((y.factorJ ν ρ s₀ s / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • (PF.five (y.β s) hβs).splitKernel (s - t) (v, 0))
      (Prod.ext
        (toLpOU_congr_pos fun x hx => by
          dsimp only; rw [dite_eq_left (hβ_min t ht1), dite_eq_left (hβ_min t ht1)]
          dsimp only [Gu]; rw [ite_eq_left ⟨ht1, hx⟩]
          congr 1; congr 1; exact Finset.sum_congr rfl fun i _ => by rw [hpsi_eq (hβ_min t ht1) i])
        (toLpOU_congr_pos fun x hx => by
          dsimp only; rw [dite_eq_left (hβ_min t ht1), dite_eq_left (hβ_min t ht1)]
          dsimp only [Gv]; rw [ite_eq_left ⟨ht1, hx⟩]
          congr 1; congr 1; exact Finset.sum_congr rfl fun i _ => by rw [hpsi_eq (hβ_min t ht1) i]))
  refine ⟨hres.1.congr_fun hcongr measurableSet_Icc,
    hres.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc, ?_⟩
  refine setIntegral_fst_norm_le_of_eqOn hcongr (hres.2.2.1.trans ?_)
  have hrp1 := (hrpP (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))).2.2.2
  have hrp2 := (hrpΔ (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))).2.1
  have hexp_split : Real.exp (c_A1 * as) = Real.exp ((1 / 2 : ℝ) * as) * Real.exp (((2 - 2 * pExp ρ) / 2) * as) := by
    rw [← Real.exp_add]; congr 1; dsimp only [c_A1]; ring
  have hβ2p_le : (y.β s) ^ (2 - 2 * pExp ρ) ≤ (M₀.coeff 0)⁻¹ ^ 2 * Δs ^ 2 := by
    have hM0_le : M₀.coeff 0 ≤ M₀.eval as := by
      have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      simpa [PosPoly.eval] using Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg has0.le j)) h0
    have hΔ2 : Δs ^ 2 = M₀.eval as ^ 2 * (y.β s) ^ (2 - 2 * pExp ρ) := by
      unfold Δs deltaScale; rw [mul_pow, sq ((y.β s) ^ (1 - pExp ρ)), ← Real.rpow_add hβs0]; congr 2; ring
    rw [hΔ2]
    have hM0_pos := M₀.pos_zero
    have hsq : (M₀.coeff 0) ^ 2 ≤ M₀.eval as ^ 2 := pow_le_pow_left₀ hM0_pos.le hM0_le 2
    have hinv : 1 ≤ (M₀.coeff 0)⁻¹ ^ 2 * M₀.eval as ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (M₀.coeff 0)⁻¹ ^ 2 by positivity)
      rw [← mul_pow, inv_mul_cancel₀ hM0_pos.ne', one_pow] at h; exact h
    calc (y.β s) ^ (2 - 2 * pExp ρ) = 1 * (y.β s) ^ (2 - 2 * pExp ρ) := (one_mul _).symm
      _ ≤ ((M₀.coeff 0)⁻¹ ^ 2 * M₀.eval as ^ 2) * (y.β s) ^ (2 - 2 * pExp ρ) :=
          mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hβs0.le _)
      _ = (M₀.coeff 0)⁻¹ ^ 2 * (M₀.eval as ^ 2 * (y.β s) ^ (2 - 2 * pExp ρ)) := by ring
  have hNfin_eq : Nfin.eval as = Nout.eval as * (NrpP.eval as * NrpΔ.eval as) * (M₀.coeff 0)⁻¹ ^ 2 := by
    dsimp only [Nfin]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
  have hPs_div : Ps / √Ps = √Ps := by rw [div_eq_iff hsqPs0.ne', Real.mul_self_sqrt hPs0.le]
  calc Nout.eval as * Real.exp (c_A1 * as) / √Ps
      = Nout.eval as * (Real.exp ((1 / 2 : ℝ) * as) * Real.exp (((2 - 2 * pExp ρ) / 2) * as)) / √Ps := by rw [hexp_split]
    _ ≤ Nout.eval as * ((NrpP.eval as * Ps ^ (1 : ℝ)) * (NrpΔ.eval as * (y.β s) ^ (2 - 2 * pExp ρ))) / √Ps := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul hrp1 hrp2 (Real.exp_pos _).le (mul_nonneg (NrpP.eval_nonneg has0.le) (Real.rpow_nonneg hPs0.le _)))
          (Nout.eval_nonneg has0.le)) hsqPs0.le
    _ = Nout.eval as * (NrpP.eval as * NrpΔ.eval as) * (Ps / √Ps) * (y.β s) ^ (2 - 2 * pExp ρ) := by
        rw [Real.rpow_one]; ring
    _ = Nout.eval as * (NrpP.eval as * NrpΔ.eval as) * √Ps * (y.β s) ^ (2 - 2 * pExp ρ) := by rw [hPs_div]
    _ ≤ Nout.eval as * (NrpP.eval as * NrpΔ.eval as) * √Ps * ((M₀.coeff 0)⁻¹ ^ 2 * Δs ^ 2) := by
        refine mul_le_mul_of_nonneg_left hβ2p_le ?_
        have := Nout.eval_nonneg has0.le; have := NrpP.eval_nonneg has0.le; have := NrpΔ.eval_nonneg has0.le; positivity
    _ = Nfin.eval as * (√Ps * Δs ^ 2) := by rw [hNfin_eq]; ring
    _ ≤ Nfin.eval as * (Ps ^ (-(1 / 2 : ℝ)) * calS) :=
        mul_le_mul_of_nonneg_left hsh_s.2.2.2.2.2.1 (Nfin.eval_nonneg has0.le)
    _ ≤ Nfin.eval as * (sharpCore ν ρ M₀ H' (y.state s) * calS) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsc_core hsh_s.1.le) (Nfin.eval_nonneg has0.le)
    _ ≤ Nfin.eval as * sharpCore ν ρ M₀ H' (y.state s) * sp.frakC as * calS := by
        have hnn : 0 ≤ Nfin.eval as * sharpCore ν ρ M₀ H' (y.state s) :=
          mul_nonneg (Nfin.eval_nonneg has0.le) ((sharpCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s)
            has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le).2.2.2.2.2.2)
        have h1 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hnn hfc1) hsh_s.1.le
        linarith only [h1]

/-! ### 2. Sharp `X²` Row A2a (`Q_t(nonlinExp_t)`) -/

set_option maxHeartbeats 1600000 in
theorem sharpX_row_A2a {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : trajsourcev6_theorem_final_statement PF ρ C)
    (hBurn : fimiv7_allpairinterface_final_statement PF ρ C χ)
    (hOp : Need.artificialv4_opnorm_kernel PF C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcr : Need.central_row_bounds PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (sp : SharpTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (_hH' : 2 ≤ H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
        ExactGaugeH3On PF ρ χ F T y (Icc s₀ s₁) s₀ s₁ →
        SharpTube' PF ρ C χ M₀ sp F T y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let calS := ambientS Ps Δs
          let f := projRowKernel PF ρ y s₀ s hβs
            (fun t x => nonlinExpU ν ρ χ F T (y.state t) x)
            (fun t x => nonlinExpV ν ρ χ F T (y.state t) x)
          IntegrableOn f (Icc s₀ s) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ s) ∧
          (∫ t in Icc s₀ s, ‖(f t).1‖) ≤ N.eval as * sharpCore ν ρ M₀ H' ys * sp.frakC as * calS := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith only [hν1], hν2.le⟩
  set tp := sharpTubeToCoarseParams sp
  obtain ⟨βct, _, _, hct⟩ := sharpTube_to_coarseTube PF C χ hρ hpν M₀ Ng sp
  obtain ⟨_, σap, Nburn, βap, hσap_pos, hβap_min, _, hap_q⟩ :=
    hBurn hχ M₀ Ng Nδ Nn Cstar S0 Ccap hCstar hS0 hCcap
  obtain ⟨Nap0, hap0⟩ := hap_q 0
  obtain ⟨βJ, _, hJ⟩ := factorJ_ratio_bounds PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng hσap_pos
  have hcr' := hcr; obtain ⟨Ncr, βcr, _, hcr_bd⟩ := hcr'
  have hFaRows' := hFaRows; obtain ⟨Nfa, βfa, _, hfa_bd, _⟩ := hFaRows'
  have hP34' := hP34; obtain ⟨N34, _, β34, _, _, _, _, _, _, h34_m, _, h34_meas⟩ := hP34'
  obtain ⟨βreg, _, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsc, _, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨C_B, βsh, hCB_pos, _, hsh⟩ := sharp_scale_dominance hν1 hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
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
  obtain ⟨Nout_m, βpr_m, _, hpr_m⟩ := prepared_row_sharpX_bound PF C hThm hOp hcr hFaRows hP34 hρ hpν M₀ Ng
    c_m 0 2 N_m 1 le_rfl one_pos
  let Nfin : PosPoly := ((PosPoly.const (1 + C_B) (by positivity)).mul Nap0).add
    ((Nout_m.mul (NrpΔ.mul NrpPh)).mul (PosPoly.const ((M₀.coeff 0)⁻¹ ^ 2) (by have := M₀.pos_zero; positivity)))
  set βstar : ℝ := max (max (max βct βap) (max βJ (max βcr βfa)))
    (max (max (max β34 βreg) (max βsc βsh)) (max (max βrpΔ βrpPh) (max (max βF βpr_m) (max (max βC βD) 16))))
  have hβstar_min : βmin ≤ βstar := hβap_min.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hST s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ s₁, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ s₁, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  have hsub_s : Icc s₀ s ⊆ Icc s₀ s₁ := Icc_subset_Icc_right hs.2
  have hTube : CoarseTube' PF ρ C χ M₀ tp F T y s₀ s₁ :=
    hct y F T s₀ s₁ hctx.toChartPathCtx ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 hST
  let as := refA ν (y.β s); let Ps := refP ν (y.β s); let Ds := PF.coupled (y.β s) hβs
  let Ss := PF.five (y.β s) hβs; let Δs := deltaScale M₀ ρ as (y.β s)
  let calS := ambientS Ps Δs; let Bs := (y.state s).B ρ; let Js := y.factorJ ν ρ s₀ s
  have hβF_le : ∀ t ∈ Icc s₀ s₁, βF ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))
  have hβC_le : ∀ t ∈ Icc s₀ s₁, βC ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))))
  have hβD_le : ∀ t ∈ Icc s₀ s₁, βD ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))))
  have hFs := hF (y.β s) (hβF_le s hs) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hsqPs0 : 0 < √Ps := Real.sqrt_pos.mpr hPs0
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))]
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀
    (fun t ht => (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))
    hH1 hH2 hH3 hTube
  have hsc_all := hsc y s₀ s₁ hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1
  have hsh_s := hsh y s₀ s₁ hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 s hs
  have hap_all := hap0 F₀ T₀ F T τmax y s₀ s₁ hctx
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hβ_min hH1 hH2
  have hJ_s := hJ y s₀ s₁ hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 s hs
  have hDs_depth := hD ν hν (y.β s) (hβD_le s hs)
  -- Split `f t = fBurn t - fMod t` on `Icc s₀ s`
  let fBurn : ℝ → AugSpace as := rawRowKernel PF ρ y s₀ s hβs
    (fun t x => nonlinExpU ν ρ χ F T (y.state t) x) (fun t x => nonlinExpV ν ρ χ F T (y.state t) x)
  let Mu : ℝ → ℝ → ℝ := fun t x =>
    if t ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β t then
      ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (nonlinExpU ν ρ χ F T (y.state t))
        (nonlinExpV ν ρ χ F T (y.state t)) * (PF.five (y.β t) ht).phiU i x
    else 0 else 0
  let Mv : ℝ → ℝ → ℝ := fun t x =>
    if t ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β t then
      ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (nonlinExpU ν ρ χ F T (y.state t))
        (nonlinExpV ν ρ χ F T (y.state t)) * (PF.five (y.β t) ht).phiV i x
    else 0 else 0
  let fMod : ℝ → AugSpace as := fun t =>
    let rJ := Js / y.factorJ ν ρ s₀ t
    let src : H2Space as := (R10.toLpOU as (fun x => (Mu t x : ℂ)), R10.toLpOU as (fun x => (Mv t x : ℂ)))
    ((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t) (src, 0)
  have hsqrtE_hi : ∀ t ∈ Icc s₀ s₁, ∀ x ≥ 0, √(profEvalE ν (y.β t) x) ≤ Real.exp 5 * refP ν (y.β t) := fun t ht x hx => by
    have hDt := hD ν hν (y.β t) (hβD_le t ht)
    have hPt0 : 0 < refP ν (y.β t) := by linarith only [(hF (y.β t) (hβF_le t ht) ν hν).2.2.2.1]
    have hw_le : profW ν (y.β t) x ≤ 2 * Real.log (refP ν (y.β t)) + 10 :=
      (le_csSup hDt.1 ⟨x, hx, rfl⟩).trans (by linarith only [(abs_le.mp hDt.2.2.1).2])
    have hE_le : profEvalE ν (y.β t) x ≤ (Real.exp 5 * refP ν (y.β t)) ^ 2 := by
      unfold profEvalE; refine (Real.exp_le_exp.mpr hw_le).trans_eq ?_
      rw [Real.exp_add, mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (5 : ℝ) = 10 by norm_num,
        mul_comm (2 : ℝ) (Real.log (refP ν (y.β t))), Real.exp_mul, Real.exp_log hPt0, Real.rpow_two, mul_comm]
    exact (Real.sqrt_le_sqrt hE_le).trans_eq (Real.sqrt_sq (by positivity))
  have hsqrtEs_lo : ∀ x ≥ 0, (√(profEvalE ν (y.β s) x))⁻¹ ≤ Real.exp ((Ps + 30) / 2) * (1 + x) := fun x hx => by
    have hlogPs_nn : 0 ≤ Real.log Ps := Real.log_nonneg hPs1
    have hw_lo : -(Ps + 30) - 2 * Real.log (1 + x) ≤ profW ν (y.β s) x := by
      rcases le_or_gt x 1 with hx1 | hx1
      · have hd := hDs_depth.2.2.2.2.1 x ⟨hx, hx1⟩; unfold refDepth at hd
        have hs_lo := (abs_le.mp hDs_depth.2.2.1).1
        have hlog1x_nn : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith only [hx])
        linarith only [hd, hs_lo, hlogPs_nn, hlog1x_nn]
      · have hh := (abs_le.mp (hDs_depth.2.2.2.2.2 x hx1.le)).1; linarith only [hh, hlogPs_nn, hPs0]
    have hE_ge : Real.exp (-(Ps + 30)) / (1 + x) ^ 2 ≤ profEvalE ν (y.β s) x := by
      unfold profEvalE; refine le_trans (le_of_eq ?_) (Real.exp_le_exp.mpr hw_lo)
      symm; rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (2 * Real.log (1 + x)), ← div_eq_mul_inv,
        mul_comm (2 : ℝ) (Real.log (1 + x)), Real.exp_mul, Real.exp_log (by linarith only [hx]), Real.rpow_two]
    have hsq_ge : Real.exp (-((Ps + 30) / 2)) / (1 + x) ≤ √(profEvalE ν (y.β s) x) := by
      have h1 : (Real.exp (-((Ps + 30) / 2)) / (1 + x)) ^ 2 = Real.exp (-(Ps + 30)) / (1 + x) ^ 2 := by
        rw [div_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      rw [← h1] at hE_ge; exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hE_ge)
    exact (inv_anti₀ (by positivity : 0 < Real.exp (-((Ps + 30) / 2)) / (1 + x)) hsq_ge).trans_eq
      (by rw [inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm])
  have hburn_pt : ∀ t ∈ Icc s₀ s₁, ∀ x ≥ 0,
      |nonlinExpU ν ρ χ F T (y.state t) x| + |nonlinExpV ν ρ χ F T (y.state t) x| ≤
        (1 + ν⁻¹) * Real.exp 5 * Nburn.eval (refA ν (y.β t)) *
          (M₀.eval (refA ν (y.β t)) ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) +
            ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β t) ^ (-pExp ρ)) * refP ν (y.β t) ^ 3 * (1 + x) := fun t ht x hx => by
    have h1 := (hap_all t ht (hβ_min t ht)).2.2.1 x hx; simp only [state_a_eq, state_P_eq] at h1
    have hnu : |nonlinExpU ν ρ χ F T (y.state t) x| = √(profEvalE ν (y.β t) x) * |burnDensity ν ρ χ F T (y.state t) x| := by
      unfold nonlinExpU; simp only [state_β_eq]; rw [abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hnv : |nonlinExpV ν ρ χ F T (y.state t) x| = ν⁻¹ * (√(profEvalE ν (y.β t) x) * |burnDensity ν ρ χ F T (y.state t) x|) := by
      unfold nonlinExpV; simp only [state_β_eq]; rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (by linarith only [hν1])), abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    rw [hnu, hnv]
    have hmul := mul_le_mul (hsqrtE_hi t ht x hx) h1 (abs_nonneg _) (by
      have := (hF (y.β t) (hβF_le t ht) ν hν).2.2.2.1; positivity)
    have hν0 : 0 < ν := by linarith only [hν1]
    have hmul2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 1 + ν⁻¹ by positivity)
    refine le_trans (le_of_eq (by ring)) (hmul2.trans_eq (by ring))
  have hca : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ s₁) := fun t ht => by
    obtain ⟨_, _, _, _, da, _, _, _, _, _, _, _, _⟩ := hC (y.β t) (hβC_le t ht) ν hν
    exact da.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hcP : ContinuousOn (fun t => refP ν (y.β t)) (Icc s₀ s₁) := fun t ht => by
    obtain ⟨_, hPd, _⟩ := (hF (y.β t) (hβF_le t ht) ν hν).2.2.2.2.2.2.2.2.2.2
    exact hPd.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hceps : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ s₁) :=
    chartPathCtx_continuousOn_eps hctx.toChartPathCtx (fun β hβ' => by
      obtain ⟨_, _, _, _, da, _, _, _, _, dμ, _, _, _⟩ := hC β hβ' ν hν
      exact ⟨da.continuousAt, dμ.continuousAt⟩) hβC_le
  have hcJ : ContinuousOn (fun t => y.factorJ ν ρ s₀ t) (Icc s₀ s₁) := fun t ht =>
    (chartPathCtx_hasDerivWithinAt_factorJ hctx.s₀_lt_s₁ hceps ht).continuousWithinAt
  have hrJ_aesm : AEStronglyMeasurable (fun t => ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ)) (volume.restrict (Icc s₀ s)) :=
    (Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_const.div hcJ fun t _ => (Real.exp_pos _).ne').mono hsub_s)).aestronglyMeasurable measurableSet_Icc
  have hcont_bp : ContinuousOn (fun t => (1 + ν⁻¹) * Real.exp 5 * Nburn.eval (refA ν (y.β t)) *
      (M₀.eval (refA ν (y.β t)) ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) +
        ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β t) ^ (-pExp ρ)) * refP ν (y.β t) ^ 3) (Icc s₀ s₁) :=
    (((continuousOn_const.mul (Nburn.continuous_eval.comp_continuousOn hca)).mul
      ((((M₀.continuous_eval.comp_continuousOn hca).pow 2).mul
          (hctx.cont_β.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne')).add
        (continuousOn_const.mul (hctx.cont_β.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne')))).mul
      (hcP.pow 3))
  obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_bp
  have hburn_unif : ∀ t ∈ Icc s₀ s₁, ∀ x ≥ 0,
      |nonlinExpU ν ρ χ F T (y.state t) x| + |nonlinExpV ν ρ χ F T (y.state t) x| ≤ max 0 Mb * (1 + x) := fun t ht x hx =>
    (hburn_pt t ht x hx).trans (mul_le_mul_of_nonneg_right
      (((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMb t ht)).trans (le_max_right 0 Mb)) (by linarith only [hx]))
  have hm_NexpU := hreg_all.hm_NexpU; have hm_NexpV := hreg_all.hm_NexpV
  have hm_yh := hreg_all.hm_yh; have hm_modes := hreg_all.hm_modes
  have hprofW_m : ∀ t ∈ Icc s₀ s₁, Measurable (profW ν (y.β t)) := fun t ht => by
    have h2 : Measurable (fun x => (y.state t).yh ν x) := by
      simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hm_yh.comp ((measurable_const (a := t)).prodMk measurable_id)
    have heq : profW ν (y.β t) = fun x => (y.state t).yh ν x + (y.state t).Wh := by
      funext x; unfold ChartState.yh; simp only [state_β_eq]; ring
    rw [heq]; exact h2.add measurable_const
  have hburn_id : ∀ t ∈ Icc s₀ s₁,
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
      unfold nonlinExpU; simp only [state_β_eq]; rw [neg_neg, Real.sqrt_div (hEp _ _).le, div_mul_eq_mul_div]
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
      have h2 : |nonlinExpU ν ρ χ F T (y.state t) x| ≤ max 0 Mb * (1 + x) := by
        linarith only [hburn_unif t ht x hx, abs_nonneg (nonlinExpV ν ρ χ F T (y.state t) x)]
      calc (√(profEvalE ν (y.β s) x))⁻¹ * |nonlinExpU ν ρ χ F T (y.state t) x|
          ≤ (Real.exp ((Ps + 30) / 2) * (1 + x)) * (max 0 Mb * (1 + x)) :=
            mul_le_mul (hsqrtEs_lo x hx) h2 (abs_nonneg _) (by positivity)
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
      filter_upwards [Ds.prof.SE.op_ae (μ := ouMeasure as) hLp, hh_ae] with x h1 h2; rw [h1, h2]; rfl
    have hsq_mul : ∀ x : ℝ, √(profEvalE ν (y.β s) x) * √(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) = √(profEvalE ν (y.β t) x) := fun x => by
      rw [← Real.sqrt_mul (hEp _ _).le, mul_div_cancel₀ _ (hEp _ _).ne']
    refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
    · unfold R10.burnSource
      filter_upwards [hu_ae, Lp.coeFn_neg (Ds.prof.SE.op hLp), hSE_ae, ouMeasure_ae_pos as] with x hux hneg hse hxpos
      rw [hux]; change (nonlinExpU ν ρ χ F T (y.state t) x : ℂ) = (-(Ds.prof.SE.op hLp) : HSpace as) x
      rw [hneg, Pi.neg_apply, hse, Ds.hE_eq, ← profEvalE_eq_profE hxpos.le,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
      refine congrArg Complex.ofReal ?_; unfold nonlinExpU; simp only [state_β_eq]; rw [← mul_assoc, hsq_mul]
    · unfold R10.burnSource
      filter_upwards [hv_ae, Lp.coeFn_smul ((ν : ℂ)⁻¹) (Ds.prof.SE.op hLp), hSE_ae, ouMeasure_ae_pos as] with x hvx hsm hse hxpos
      rw [hvx]; change (nonlinExpV ν ρ χ F T (y.state t) x : ℂ) = (((ν : ℂ)⁻¹ • Ds.prof.SE.op hLp : HSpace as)) x
      rw [hsm, Pi.smul_apply, smul_eq_mul, hse, Ds.hE_eq, ← profEvalE_eq_profE hxpos.le,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      refine congrArg Complex.ofReal ?_; unfold nonlinExpV; simp only [state_β_eq]; rw [← mul_assoc (√(profEvalE ν (y.β s) x)), hsq_mul]; ring
  have hPhi_dom : ∀ j ∈ unstableModes, Ss.PhiAug j ∈ SemigroupReal.augDom Ds.ha := fun j _ =>
    Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ (Ss.phi j).2 (Submodule.smul_mem _ _ Ss.hFa_dom), Submodule.mem_top⟩
  have hne_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ s)), s - t ≠ 0 := by
    have hsing : volume ({s} : Set ℝ) = 0 := Real.volume_singleton
    have h1 : ∀ᵐ t ∂volume, t ∉ ({s} : Set ℝ) := by rw [ae_iff]; simp [hsing]
    filter_upwards [ae_restrict_of_ae h1] with t ht hst; exact ht (by simp [sub_eq_zero.mp hst])
  have hfBurn_m : AEStronglyMeasurable fBurn (volume.restrict (Icc s₀ s)) := by
    have hsrc_m := (aestronglyMeasurable_toLpOU_pair_of_joint (s₀ := s₀) (S := s₁) (M := max 0 Mb) has0 1 hm_NexpU hm_NexpV fun t ht x hx => by
      simp only [ite_eq_left ht, pow_one]; exact hburn_unif t ht x hx).mono_measure (Measure.restrict_mono hsub_s le_rfl)
    have hsrc_c : AEStronglyMeasurable (fun t =>
        ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)),
          R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ))) : H2Space as))
        (volume.restrict (Icc s₀ s)) := by
      refine hsrc_m.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; simp only [ite_eq_left (hsub_s ht)]
    exact hrJ_aesm.smul (aestronglyMeasurable_splitKernel_of Ss s measurableSet_Icc (hsrc_c.prodMk aestronglyMeasurable_const))
  have hfBurn_dom : ∀ᵐ t ∂(volume.restrict (Icc s₀ s)), R10.pairFormDomain Ds.ha (fBurn t).1 := by
    filter_upwards [hne_ae] with t hne; exact (splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _
  have hfBurn_Ym := aestronglyMeasurable_augYNorm_of_aestronglyMeasurable Ss C
    (by linarith only [hPs8]) (by linarith only [hPs8, innerC0_bounds.2]) hfBurn_m hfBurn_dom
  have hfBurn_Xm : AEStronglyMeasurable (fun t => ‖(fBurn t).1‖) (volume.restrict (Icc s₀ s)) :=
    (continuous_fst.comp_aestronglyMeasurable hfBurn_m).norm
  have hap_s := (hap_all s hs hβs).2.2.2.1
  have hap_s_sub : IntegrableOn (fun t =>
      |s - t| ^ 0 * Real.exp (σap * (y.state s).a ν * |s - t|) *
        (let ht := fun x => burnDensity ν ρ χ F T (y.state t) x
         let src : H2Space ((y.state s).a ν) := R10.burnSource ν (PF.coupled (y.β s) hβs).prof
           (R10.toLpOU ((y.state s).a ν) (fun x => (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * ht x : ℂ)))
         let out := Ss.splitKernel (s - t) (src, 0)
         Ss.augYNorm C.M out + ‖out.1‖)) (Icc s₀ s) :=
    hap_s.1.mono_set hsub_s
  have hap_s_bd : (∫ t in Icc s₀ s,
      |s - t| ^ 0 * Real.exp (σap * (y.state s).a ν * |s - t|) *
        (let ht := fun x => burnDensity ν ρ χ F T (y.state t) x
         let src : H2Space ((y.state s).a ν) := R10.burnSource ν (PF.coupled (y.β s) hβs).prof
           (R10.toLpOU ((y.state s).a ν) (fun x => (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * ht x : ℂ)))
         let out := Ss.splitKernel (s - t) (src, 0)
         Ss.augYNorm C.M out + ‖out.1‖)) ≤ Nap0.eval as * (Δs ^ 2 + Bs⁻¹) := by
    have hnn : ∀ t ∈ Icc s₀ s₁, 0 ≤ |s - t| ^ 0 * Real.exp (σap * (y.state s).a ν * |s - t|) *
        (let ht := fun x => burnDensity ν ρ χ F T (y.state t) x
         let src : H2Space ((y.state s).a ν) := R10.burnSource ν (PF.coupled (y.β s) hβs).prof
           (R10.toLpOU ((y.state s).a ν) (fun x => (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * ht x : ℂ)))
         let out := Ss.splitKernel (s - t) (src, 0)
         Ss.augYNorm C.M out + ‖out.1‖) := fun t _ =>
      mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (add_nonneg (augYNorm_nonneg_of Ss C.M _) (norm_nonneg _))
    refine (setIntegral_mono_set hap_s.1 (ae_restrict_of_forall_mem measurableSet_Icc hnn)
      (Eventually.of_forall hsub_s)).trans (hap_s.2.trans_eq ?_)
    simp only [state_a_eq, pow_zero, div_one]; rfl
  have hfBurn_pt : ∀ᵐ t ∂(volume.restrict (Icc s₀ s)),
      Ss.augYNorm C.M (fBurn t) + ‖(fBurn t).1‖ ≤
        |s - t| ^ 0 * Real.exp (σap * (y.state s).a ν * |s - t|) *
          (let ht := fun x => burnDensity ν ρ χ F T (y.state t) x
           let src : H2Space ((y.state s).a ν) := R10.burnSource ν (PF.coupled (y.β s) hβs).prof
             (R10.toLpOU ((y.state s).a ν) (fun x => (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * ht x : ℂ)))
           let out := Ss.splitKernel (s - t) (src, 0)
           Ss.augYNorm C.M out + ‖out.1‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne_ae] with t ht hne
    have ht1 := hsub_s ht
    rw [pow_zero, one_mul]
    have hr := hJ_s t ht1
    have hhd := splitKernel_mem_pairFormDomain Ss hPhi_dom hne
      ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)),
        R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ))), 0)
    have hY := augYNorm_smul_le_of Ss C.M ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) hhd
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1] at hY
    have hX : ‖(fBurn t).1‖ = (Js / y.factorJ ν ρ s₀ t) * ‖(Ss.splitKernel (s - t)
        ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)),
          R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ))), 0)).1‖ := by
      dsimp only [fBurn, rawRowKernel]; rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    have hsum : Ss.augYNorm C.M (fBurn t) + ‖(fBurn t).1‖ ≤
        (Js / y.factorJ ν ρ s₀ t) * (Ss.augYNorm C.M (Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)),
            R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ))), 0)) +
          ‖(Ss.splitKernel (s - t)
            ((R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)),
              R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ))), 0)).1‖) := by
      change Ss.augYNorm C.M (fBurn t) ≤ _ at hY; linarith only [hY, hX]
    refine hsum.trans ?_
    rw [hburn_id t ht1]
    have hr' : Js / y.factorJ ν ρ s₀ t ≤ Real.exp (σap * (y.state s).a ν * |s - t|) := by simpa only [state_a_eq] using hr.2.1
    exact mul_le_mul hr' le_rfl (add_nonneg (augYNorm_nonneg_of Ss C.M _) (norm_nonneg _)) (Real.exp_pos _).le
  have hfBurn_Yint : IntegrableOn (fun t => Ss.augYNorm C.M (fBurn t)) (Icc s₀ s) :=
    hap_s_sub.mono' hfBurn_Ym (hfBurn_pt.mono fun t ht => by
      rw [Real.norm_of_nonneg (augYNorm_nonneg_of Ss C.M _)]; linarith only [ht, norm_nonneg (fBurn t).1])
  have hfBurn_Xint : IntegrableOn (fun t => ‖(fBurn t).1‖) (Icc s₀ s) :=
    hap_s_sub.mono' hfBurn_Xm (hfBurn_pt.mono fun t ht => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; linarith only [ht, augYNorm_nonneg_of Ss C.M (fBurn t)])
  have hfBurn_int := integrableOn_augSpace_of_augYNorm_and_fst Ss C.M hfBurn_m hfBurn_Yint hfBurn_Xint
  have hburn_IX : (∫ t in Icc s₀ s, ‖(fBurn t).1‖) ≤ Nap0.eval as * (Δs ^ 2 + Bs⁻¹) :=
    (integral_mono_ae hfBurn_Xint hap_s_sub (hfBurn_pt.mono fun t ht => by linarith only [ht, augYNorm_nonneg_of Ss C.M (fBurn t)])).trans hap_s_bd
  -- Bound `fMod` via `prepared_row_sharpX_bound` (raw part `.1`)
  have hβ34_le : ∀ t ∈ Icc s₀ s₁, β34 ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
  have hpsi_m : ∀ i ∈ centralModes,
      Measurable (fun t => if t ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β t then
        (PF.five (y.β t) ht).psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) else 0 else 0) := by
    intro i hi
    have h1 := ((h34_meas.2.2.2.2.2.2.2 i hi).2.2.2.2 s₀ s₁ y.β
      (fun t x => if t ∈ Icc s₀ s₁ then nonlinExpU ν ρ χ F T (y.state t) x else 0)
      (fun t x => if t ∈ Icc s₀ s₁ then nonlinExpV ν ρ χ F T (y.state t) x else 0)
      (max 0 Mb) 1 hctx.s₀_lt_s₁ hctx.cont_β hβ34_le hm_NexpU hm_NexpV fun t ht x hx => by
        simp only [ite_eq_left ht, pow_one]; exact hburn_unif t ht x hx).1
    have heq : (Icc s₀ s₁).indicator (fun t => if ht : βmin ≤ y.β t then
          (PF.five (y.β t) ht).psiFn i (fun x => if t ∈ Icc s₀ s₁ then nonlinExpU ν ρ χ F T (y.state t) x else 0)
            (fun x => if t ∈ Icc s₀ s₁ then nonlinExpV ν ρ χ F T (y.state t) x else 0) else 0) =
        fun t => if t ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β t then
          (PF.five (y.β t) ht).psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) else 0 else 0 := by
      ext t; by_cases ht : t ∈ Icc s₀ s₁
      · simp only [Set.indicator_of_mem ht, ite_eq_left ht]
      · simp only [Set.indicator_of_notMem ht, ite_eq_right ht]
    rwa [← heq]
  have hMu_m : Measurable (Function.uncurry Mu) := by
    have heq : Function.uncurry Mu = fun p : ℝ × ℝ => ∑ i ∈ centralModes,
        (if p.1 ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).psiFn i (nonlinExpU ν ρ χ F T (y.state p.1))
          (nonlinExpV ν ρ χ F T (y.state p.1)) else 0 else 0) *
        (if p.1 ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).phiU i p.2 else 0 else 0) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ s₁
      · simp only [Function.uncurry, Mu, ite_eq_left ht, dite_eq_left (hβ_min t ht)]
      · simp only [Function.uncurry, Mu, ite_eq_right ht, zero_mul, Finset.sum_const_zero]
    rw [heq]; exact Finset.measurable_sum centralModes fun i hi => ((hpsi_m i hi).comp measurable_fst).mul (hm_modes i hi).1
  have hMv_m : Measurable (Function.uncurry Mv) := by
    have heq : Function.uncurry Mv = fun p : ℝ × ℝ => ∑ i ∈ centralModes,
        (if p.1 ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).psiFn i (nonlinExpU ν ρ χ F T (y.state p.1))
          (nonlinExpV ν ρ χ F T (y.state p.1)) else 0 else 0) *
        (if p.1 ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).phiV i p.2 else 0 else 0) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ s₁
      · simp only [Function.uncurry, Mv, ite_eq_left ht, dite_eq_left (hβ_min t ht)]
      · simp only [Function.uncurry, Mv, ite_eq_right ht, zero_mul, Finset.sum_const_zero]
    rw [heq]; exact Finset.measurable_sum centralModes fun i hi => ((hpsi_m i hi).comp measurable_fst).mul (hm_modes i hi).2.1
  have hM_bds : ∀ t ∈ Icc s₀ s₁,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
      IsPrepFinite Pt C.Jsp C.Kin (Mu t) (Mv t) ∧
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Mu t) (Mv t) ≤ N_m.eval at' * Real.exp (c_m * at') ∧
      ∀ x ≥ 0, |Mu t x| + |Mv t x| ≤ N_m.eval at' * Real.exp (c_m * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 2 := by
    intro t ht
    have hβt := hβ_min t ht
    set at' := refA ν (y.β t); set Pt := refP ν (y.β t); set Dt := PF.coupled (y.β t) hβt; set St := PF.five (y.β t) hβt
    have hFt := hF (y.β t) (hβF_le t ht) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
    have hPt0 : 0 < Pt := by linarith only [hPt8]
    have hsqPt0 : 0 < √Pt := Real.sqrt_pos.mpr hPt0
    have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))]
    have hcut_nn : 0 ≤ cutPoint C.Kin Pt := cutPoint_Kin_nonneg_of_P8 C hPt8
    have hapt := hap_all t ht hβt
    have hsct := hsc_all t ht
    have hcr_t := (hcr_bd (y.β t) hβt ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))).1
    have hfa_t := hfa_bd (y.β t) hβt ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))
    have h34_t := h34_m (y.β t) hβt (hβ34_le t ht)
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
    have hnu_m : Measurable (nonlinExpU ν ρ χ F T (y.state t)) := by
      simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hm_NexpU.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hnv_m : Measurable (nonlinExpV ν ρ χ F T (y.state t)) := by
      simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hm_NexpV.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hht_m : Measurable (burnDensity ν ρ χ F T (y.state t)) := by
      have heq : burnDensity ν ρ χ F T (y.state t) = fun x => -(nonlinExpU ν ρ χ F T (y.state t) x) / √(profEvalE ν (y.β t) x) := by
        funext x; unfold nonlinExpU; simp only [state_β_eq]
        rw [neg_neg, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (by unfold profEvalE; exact Real.exp_pos _)).ne']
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
          ≤ ‖St.psi i (R10.burnSource ν Dt.prof (R10.toLpOU at' (fun x => (burnDensity ν ρ χ F T (y.state t) x : ℂ))))‖ := Complex.abs_re_le_norm _
        _ ≤ (Ncr.eval at' / Pt) * ‖R10.toLpOU at' (fun x => (burnDensity ν ρ χ F T (y.state t) x : ℂ))‖ := (hcr_t i hi).2.2.2.2.2.1 _
        _ = (Ncr.eval at' / Pt) * xNorm at' (burnDensity ν ρ χ F T (y.state t)) := by rw [norm_toLpOU_eq_xNorm hht_mem]
        _ ≤ (Ncr.eval at' / Pt) * (Nburn.eval at' * (C_A * M₀.eval at' ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ))) :=
            mul_le_mul_of_nonneg_left ((hapt.2.1).trans (mul_le_mul_of_nonneg_left hAt_le (Nburn.eval_nonneg hat0.le)))
              (div_nonneg (Ncr.eval_nonneg hat0.le) hPt0.le)
    have hβP_exp : (y.β t) ^ (2 - 2 * pExp ρ) * Pt ^ (-(1 / 2 : ℝ)) ≤
        NrpΔ.eval at' * NrpPh.eval at' * Real.exp (c_m * at') := by
      have h1 := (hrpΔ (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))).1
      have h2 := (hrpPh (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))).2.2.1
      have hexp : Real.exp (((2 - 2 * pExp ρ) / 2) * at') * Real.exp (((-(1 / 2 : ℝ)) / 2) * at') = Real.exp (c_m * at') := by
        rw [← Real.exp_add]; congr 1; dsimp only [c_m]; ring
      exact (mul_le_mul h1 h2 (Real.rpow_nonneg hPt0.le _) (mul_nonneg (NrpΔ.eval_nonneg hat0.le) (Real.exp_pos _).le)).trans_eq
        (by rw [← hexp]; ring)
    have hsc_bd : ∀ i ∈ centralModes,
        |St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * √Pt| ≤
          C_A * Ncr.eval at' * Nburn.eval at' * (M₀.eval at' * M₀.eval at') *
            (NrpΔ.eval at' * NrpPh.eval at') * Real.exp (c_m * at') := fun i hi => by
      rw [abs_mul, abs_of_pos hsqPt0]
      have hdiv : √Pt / Pt = Pt ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one Pt, ← Real.rpow_add hPt0]; congr 1; norm_num
      have h1 := mul_le_mul_of_nonneg_right (hpsi_bd i hi) hsqPt0.le
      have h2 : (Ncr.eval at' / Pt) * (Nburn.eval at' * (C_A * M₀.eval at' ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ))) * √Pt =
          C_A * Ncr.eval at' * Nburn.eval at' * (M₀.eval at' * M₀.eval at') * ((y.β t) ^ (2 - 2 * pExp ρ) * Pt ^ (-(1 / 2 : ℝ))) := by
        rw [← hdiv]; ring
      have h3 := mul_le_mul_of_nonneg_left hβP_exp (show 0 ≤ C_A * Ncr.eval at' * Nburn.eval at' * (M₀.eval at' * M₀.eval at') by
        have := Ncr.eval_nonneg hat0.le; have := Nburn.eval_nonneg hat0.le; have := M₀.eval_nonneg hat0.le; positivity)
      linarith only [h1, h2, h3]
    set Bm : ℝ := C_A * Ncr.eval at' * Nburn.eval at' * (M₀.eval at' * M₀.eval at') * (NrpΔ.eval at' * NrpPh.eval at') * Real.exp (c_m * at')
    have hBm_nn : 0 ≤ Bm := by
      have := Ncr.eval_nonneg hat0.le; have := Nburn.eval_nonneg hat0.le; have := M₀.eval_nonneg hat0.le
      have := NrpΔ.eval_nonneg hat0.le; have := NrpPh.eval_nonneg hat0.le; positivity
    have hNm_eq : N_m.eval at' * Real.exp (c_m * at') = 4 * (Nfa.eval at' + N34.eval at') * Bm := by
      dsimp only [N_m, Bm]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]; ring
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
          Bm * N34.eval at' * (1 + x) ^ 2 := fun i hi x hx => by
      rw [abs_mul, abs_mul, ← mul_add]
      have h1 := mul_le_mul (hsc_bd i hi) ((h34_t i hi).1 x hx) (add_nonneg (abs_nonneg _) (abs_nonneg _)) hBm_nn
      rw [abs_mul, abs_of_pos hsqPt0] at h1
      have h2 := mul_le_mul_of_nonneg_right
        (h1.trans_eq (show Bm * (N34.eval at' * √Pt * (1 + x) ^ 2) = Bm * N34.eval at' * (1 + x) ^ 2 * √Pt by ring))
        (inv_nonneg.mpr hsqPt0.le)
      have h3 : |St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t))| * √Pt * (|St.phiU i x| + |St.phiV i x|) * (√Pt)⁻¹ =
          |St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t))| * (|St.phiU i x| + |St.phiV i x|) := by
        field_simp [hsqPt0.ne']
      have h4 : Bm * N34.eval at' * (1 + x) ^ 2 * √Pt * (√Pt)⁻¹ = Bm * N34.eval at' * (1 + x) ^ 2 := by field_simp [hsqPt0.ne']
      linarith only [h2, h3, h4]
    have hM_pt : ∀ x ≥ 0, |Mu t x| + |Mv t x| ≤ N_m.eval at' * Real.exp (c_m * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 2 := fun x hx => by
      rw [Real.rpow_zero, mul_one, hMu_eq, hMv_eq, hNm_eq]
      have htri := add_le_add
        (abs_add_le (St.psiFn .weak (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU .weak x)
          (St.psiFn .amp (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU .amp x))
        (abs_add_le (St.psiFn .weak (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV .weak x)
          (St.psiFn .amp (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV .amp x))
      have hnn : 0 ≤ (4 * Nfa.eval at' + 2 * N34.eval at') * Bm * (1 + x) ^ 2 := by
        have := Nfa.eval_nonneg hat0.le; have := N34.eval_nonneg hat0.le; positivity
      linarith only [htri, hmode_pt .weak hw_mem x hx, hmode_pt .amp ha_mem x hx, hnn]
    have hM_fin : IsPrepFinite Pt C.Jsp C.Kin (Mu t) (Mv t) :=
      isPrepFinite_of_poly_bound (M := N_m.eval at' * Real.exp (c_m * at')) (k := 2)
        (mul_nonneg (N_m.eval_nonneg hat0.le) (Real.exp_pos _).le) (by norm_num; linarith only [C.hJsp]) hcut_nn
        fun x hx => by simpa only [Real.rpow_zero, mul_one] using hM_pt x hx
    have hM_prep : prepFnNorm at' Pt C.H C.Jsp C.Kin (Mu t) (Mv t) ≤ N_m.eval at' * Real.exp (c_m * at') := by
      have hfin_phi : ∀ i ∈ centralModes, IsPrepFinite Pt C.Jsp C.Kin (fun x => St.phiU i x / √Pt) (fun x => St.phiV i x / √Pt) := fun i hi =>
        isPrepFinite_of_poly_bound (k := 2) (N34.eval_nonneg hat0.le) (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
          rw [abs_div, abs_div, abs_of_pos hsqPt0, ← add_div]
          exact (div_le_div_of_nonneg_right ((h34_t i hi).1 x hx) hsqPt0.le).trans_eq (by field_simp [hsqPt0.ne']; ring)
      have hfin_mode : ∀ i ∈ centralModes,
          IsPrepFinite Pt C.Jsp C.Kin
            (fun x => St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU i x)
            (fun x => St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV i x) := fun i hi =>
        isPrepFinite_of_poly_bound (k := 2) (mul_nonneg hBm_nn (N34.eval_nonneg hat0.le)) (by norm_num; linarith only [C.hJsp]) hcut_nn (hmode_pt i hi)
      have hprep_mode : ∀ i ∈ centralModes,
          prepFnNorm at' Pt C.H C.Jsp C.Kin
            (fun x => St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU i x)
            (fun x => St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV i x) ≤
            Bm * Nfa.eval at' := fun i hi => by
        set sc : ℝ := St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * √Pt
        have hU : (fun x => St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU i x) =
            fun x => sc * (St.phiU i x / √Pt) := by funext x; dsimp only [sc]; field_simp [hsqPt0.ne']
        have hV : (fun x => St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV i x) =
            fun x => sc * (St.phiV i x / √Pt) := by funext x; dsimp only [sc]; field_simp [hsqPt0.ne']
        rw [hU, hV]
        exact (prepFnNorm_smul_le (a := at') (H := C.H) (c := sc) hPt0.le hcut_nn (hfin_phi i hi)).trans
          (mul_le_mul (hsc_bd i hi) (hfa_t i hi).2.2 (prepFnNorm_nonneg hPt0.le hcut_nn _ _) hBm_nn)
      have hphi_mem : ∀ i ∈ centralModes,
          MemLp (fun x => ((St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU i x : ℝ) : ℂ)) 2 (ouMeasure at') ∧
          MemLp (fun x => ((St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV i x : ℝ) : ℂ)) 2 (ouMeasure at') := fun i hi => by
        have hcU : Continuous (St.phiU i) := by
          unfold FiveModeData.phiU
          exact Complex.continuous_re.comp (continuousOn_univ.mp
            ((ouRep_spec Dt.ha (R10.pairFormDomain.of_ouDomain (St.phi i).2).1).1.comp continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _)))
        have hcV : Continuous (St.phiV i) := by
          unfold FiveModeData.phiV
          exact Complex.continuous_re.comp (continuousOn_univ.mp
            ((ouRep_spec Dt.ha (R10.pairFormDomain.of_ouDomain (St.phi i).2).2).1.comp continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _)))
        exact ⟨memLp_ouMeasure_of_poly_bound (M := Bm * N34.eval at') hat0 2 (continuous_const.mul hcU).measurable fun x hx =>
            by linarith only [hmode_pt i hi x hx, abs_nonneg (St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiV i x)],
          memLp_ouMeasure_of_poly_bound (M := Bm * N34.eval at') hat0 2 (continuous_const.mul hcV).measurable fun x hx =>
            by linarith only [hmode_pt i hi x hx, abs_nonneg (St.psiFn i (nonlinExpU ν ρ χ F T (y.state t)) (nonlinExpV ν ρ χ F T (y.state t)) * St.phiU i x)]⟩
      rw [hMu_eq, hMv_eq, hNm_eq]
      have hadd := prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le hcut_nn
        (hphi_mem .weak hw_mem).1 (hphi_mem .weak hw_mem).2
        (hphi_mem .amp ha_mem).1 (hphi_mem .amp ha_mem).2
        (hfin_mode .weak hw_mem) (hfin_mode .amp ha_mem)
      have hnn : 0 ≤ 4 * N34.eval at' * Bm := by have := N34.eval_nonneg hat0.le; positivity
      linarith only [hadd, hprep_mode .weak hw_mem, hprep_mode .amp ha_mem, hnn]
    exact ⟨hM_fin, hM_prep, hM_pt⟩
  have hMod_res := (hpr_m y s₀ s₁ Mu Mv hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))))
    hH1 hMu_m hMv_m hM_bds s hs hβs).1
  -- Exact identity `f t = fBurn t - fMod t` on `Icc s₀ s`
  have hf_eq : Set.EqOn (fun t => fBurn t - fMod t)
      (projRowKernel PF ρ y s₀ s hβs (fun t x => nonlinExpU ν ρ χ F T (y.state t) x) (fun t x => nonlinExpV ν ρ χ F T (y.state t) x))
      (Icc s₀ s) := fun t ht => by
    have ht1 := hsub_s ht; have hβt := hβ_min t ht1
    dsimp only [fBurn, fMod, rawRowKernel, projRowKernel]
    rw [← smul_sub, ← splitKernel_sub]; congr 2
    have hnu_m : Measurable (nonlinExpU ν ρ χ F T (y.state t)) := by
      simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht1] using hm_NexpU.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hnv_m : Measurable (nonlinExpV ν ρ χ F T (y.state t)) := by
      simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht1] using hm_NexpV.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hnu_mem : MemLp (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := max 0 Mb) has0 1 hnu_m fun x hx => by
        linarith only [hburn_unif t ht1 x hx, abs_nonneg (nonlinExpV ν ρ χ F T (y.state t) x)]
    have hnv_mem : MemLp (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := max 0 Mb) has0 1 hnv_m fun x hx => by
        linarith only [hburn_unif t ht1 x hx, abs_nonneg (nonlinExpU ν ρ χ F T (y.state t) x)]
    have hMu_mem : MemLp (fun x => (Mu t x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := N_m.eval (refA ν (y.β t)) * Real.exp (c_m * refA ν (y.β t)) * (refP ν (y.β t)) ^ (0 : ℝ))
        has0 2 (hMu_m.comp (measurable_const.prodMk measurable_id)) fun x hx => by
          linarith only [(hM_bds t ht1).2.2 x hx, abs_nonneg (Mv t x)]
    have hMv_mem : MemLp (fun x => (Mv t x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := N_m.eval (refA ν (y.β t)) * Real.exp (c_m * refA ν (y.β t)) * (refP ν (y.β t)) ^ (0 : ℝ))
        has0 2 (hMv_m.comp (measurable_const.prodMk measurable_id)) fun x hx => by
          linarith only [(hM_bds t ht1).2.2 x hx, abs_nonneg (Mu t x)]
    have h1 : R10.toLpOU as (fun x => (nonlinExpU ν ρ χ F T (y.state t) x : ℂ)) - R10.toLpOU as (fun x => (Mu t x : ℂ)) =
        R10.toLpOU as (fun x => ((if ht' : βmin ≤ y.β t then nonlinExpU ν ρ χ F T (y.state t) x -
          ∑ i ∈ centralModes, (PF.five (y.β t) ht').psiFn i (nonlinExpU ν ρ χ F T (y.state t))
            (nonlinExpV ν ρ χ F T (y.state t)) * (PF.five (y.β t) ht').phiU i x else 0 : ℝ) : ℂ)) := by
      rw [R10.toLpOU_eq_of_memLp hnu_mem, R10.toLpOU_eq_of_memLp hMu_mem, ← MemLp.toLp_sub hnu_mem hMu_mem, ← R10.toLpOU_eq_of_memLp (hnu_mem.sub hMu_mem)]
      refine toLpOU_congr_pos fun x _ => ?_
      simp only [Pi.sub_apply, Mu, ite_eq_left ht1, dite_eq_left hβt]; push_cast; rfl
    have h2 : R10.toLpOU as (fun x => (nonlinExpV ν ρ χ F T (y.state t) x : ℂ)) - R10.toLpOU as (fun x => (Mv t x : ℂ)) =
        R10.toLpOU as (fun x => ((if ht' : βmin ≤ y.β t then nonlinExpV ν ρ χ F T (y.state t) x -
          ∑ i ∈ centralModes, (PF.five (y.β t) ht').psiFn i (nonlinExpU ν ρ χ F T (y.state t))
            (nonlinExpV ν ρ χ F T (y.state t)) * (PF.five (y.β t) ht').phiV i x else 0 : ℝ) : ℂ)) := by
      rw [R10.toLpOU_eq_of_memLp hnv_mem, R10.toLpOU_eq_of_memLp hMv_mem, ← MemLp.toLp_sub hnv_mem hMv_mem, ← R10.toLpOU_eq_of_memLp (hnv_mem.sub hMv_mem)]
      refine toLpOU_congr_pos fun x _ => ?_
      simp only [Pi.sub_apply, Mv, ite_eq_left ht1, dite_eq_left hβt]; push_cast; rfl
    exact Prod.ext (Prod.ext h1 h2) (sub_self 0)
  have hf_int : IntegrableOn (projRowKernel PF ρ y s₀ s hβs
      (fun t x => nonlinExpU ν ρ χ F T (y.state t) x) (fun t x => nonlinExpV ν ρ χ F T (y.state t) x)) (Icc s₀ s) :=
    (hfBurn_int.sub hMod_res.1).congr_fun hf_eq measurableSet_Icc
  have hf_Xint : IntegrableOn (fun t => ‖(projRowKernel PF ρ y s₀ s hβs
      (fun t x => nonlinExpU ν ρ χ F T (y.state t) x) (fun t x => nonlinExpV ν ρ χ F T (y.state t) x) t).1‖) (Icc s₀ s) :=
    hf_int.norm.mono' (continuous_fst.comp_aestronglyMeasurable hf_int.aestronglyMeasurable).norm
      (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_fst_le _)
  -- Final sharp `X²` combination
  have hsc_half := sharpCore_ge_P_neg_half (M₀ := M₀) (H' := H') (ys := y.state s)
    has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le
  have hsc_p2 := sharpCore_ge_P_p_sub_two (M₀ := M₀) (H' := H') (ys := y.state s)
    has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le
  have hsc_nn := (sharpCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s)
    has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le).2.2.2.2.2.2
  have hfc1 : 1 ≤ sp.frakC as := (sharpFrakC_bounds sp has0.le).1
  refine ⟨hf_int, hf_Xint, ?_⟩
  have htri_int : (∫ t in Icc s₀ s, ‖(projRowKernel PF ρ y s₀ s hβs
        (fun t x => nonlinExpU ν ρ χ F T (y.state t) x) (fun t x => nonlinExpV ν ρ χ F T (y.state t) x) t).1‖) ≤
      (∫ t in Icc s₀ s, ‖(fBurn t).1‖) + (∫ t in Icc s₀ s, ‖(fMod t).1‖) := by
    refine setIntegral_fst_norm_le_of_eqOn hf_eq ?_
    rw [← integral_add hfBurn_Xint hMod_res.2.1]
    exact setIntegral_mono_on (hf_Xint.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hf_eq ht).symm) measurableSet_Icc)
      (hfBurn_Xint.add hMod_res.2.1) measurableSet_Icc fun t _ => norm_sub_le (fBurn t).1 (fMod t).1
  have hΔ2_le : Δs ^ 2 ≤ Ps ^ (-(1 / 2 : ℝ)) * calS := by
    have h1 : Δs ^ 2 ≤ √Ps * Δs ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_sqrt.mpr hPs1)
    exact h1.trans hsh_s.2.2.2.2.2.1
  have hB1 : Nap0.eval as * (Δs ^ 2 + Bs⁻¹) ≤ (1 + C_B) * Nap0.eval as * sharpCore ν ρ M₀ H' (y.state s) * calS := by
    have h1 : Δs ^ 2 + Bs⁻¹ ≤ (1 + C_B) * sharpCore ν ρ M₀ H' (y.state s) * calS := by
      have hA : Δs ^ 2 ≤ sharpCore ν ρ M₀ H' (y.state s) * calS :=
        hΔ2_le.trans (mul_le_mul_of_nonneg_right hsc_half hsh_s.1.le)
      have hB : Bs⁻¹ ≤ C_B * (sharpCore ν ρ M₀ H' (y.state s) * calS) :=
        hsh_s.2.2.2.2.2.2.1.trans (by
          calc C_B * Ps ^ (pExp ρ - 2) * calS = C_B * (Ps ^ (pExp ρ - 2) * calS) := by ring
            _ ≤ C_B * (sharpCore ν ρ M₀ H' (y.state s) * calS) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsc_p2 hsh_s.1.le) hCB_pos.le)
      linarith only [hA, hB]
    exact (mul_le_mul_of_nonneg_left h1 (Nap0.eval_nonneg has0.le)).trans_eq (by ring)
  have hB2 : Nout_m.eval as * Real.exp (c_m * as) / √Ps ≤
      Nout_m.eval as * (NrpΔ.eval as * NrpPh.eval as) * (M₀.coeff 0)⁻¹ ^ 2 * sharpCore ν ρ M₀ H' (y.state s) * calS := by
    have hrp1 := (hrpΔ (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))).2.1
    have hrp2 := (hrpPh (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))).2.2.2
    have hexp_s : Real.exp (c_m * as) = Real.exp (((2 - 2 * pExp ρ) / 2) * as) * Real.exp (((-(1 / 2 : ℝ)) / 2) * as) := by
      rw [← Real.exp_add]; congr 1; dsimp only [c_m]; ring
    have hP_le1 : Ps ^ (-(1 / 2 : ℝ)) / √Ps ≤ 1 := by
      have h1 : Ps ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
      exact (div_le_one hsqPs0).mpr (h1.trans (Real.one_le_sqrt.mpr hPs1))
    have hβ2p_le : (y.β s) ^ (2 - 2 * pExp ρ) ≤ (M₀.coeff 0)⁻¹ ^ 2 * Δs ^ 2 := by
      have hM0_le : M₀.coeff 0 ≤ M₀.eval as := by
        have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
        simpa [PosPoly.eval] using Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg has0.le j)) h0
      have hΔ2 : Δs ^ 2 = M₀.eval as ^ 2 * (y.β s) ^ (2 - 2 * pExp ρ) := by
        unfold Δs deltaScale; rw [mul_pow, sq ((y.β s) ^ (1 - pExp ρ)), ← Real.rpow_add hβs0]; congr 2; ring
      rw [hΔ2]
      have hinv : 1 ≤ (M₀.coeff 0)⁻¹ ^ 2 * M₀.eval as ^ 2 := by
        have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ M₀.pos_zero.le hM0_le 2) (show 0 ≤ (M₀.coeff 0)⁻¹ ^ 2 by positivity)
        rw [← mul_pow, inv_mul_cancel₀ M₀.pos_zero.ne', one_pow] at h; exact h
      calc (y.β s) ^ (2 - 2 * pExp ρ) = 1 * (y.β s) ^ (2 - 2 * pExp ρ) := (one_mul _).symm
        _ ≤ ((M₀.coeff 0)⁻¹ ^ 2 * M₀.eval as ^ 2) * (y.β s) ^ (2 - 2 * pExp ρ) :=
            mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hβs0.le _)
        _ = (M₀.coeff 0)⁻¹ ^ 2 * (M₀.eval as ^ 2 * (y.β s) ^ (2 - 2 * pExp ρ)) := by ring
    calc Nout_m.eval as * Real.exp (c_m * as) / √Ps
        = Nout_m.eval as * (Real.exp (((2 - 2 * pExp ρ) / 2) * as) * Real.exp (((-(1 / 2 : ℝ)) / 2) * as)) / √Ps := by rw [hexp_s]
      _ ≤ Nout_m.eval as * ((NrpΔ.eval as * (y.β s) ^ (2 - 2 * pExp ρ)) * (NrpPh.eval as * Ps ^ (-(1 / 2 : ℝ)))) / √Ps :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul hrp1 hrp2 (Real.exp_pos _).le (mul_nonneg (NrpΔ.eval_nonneg has0.le) (Real.rpow_nonneg hβs0.le _)))
            (Nout_m.eval_nonneg has0.le)) hsqPs0.le
      _ = Nout_m.eval as * (NrpΔ.eval as * NrpPh.eval as) * (y.β s) ^ (2 - 2 * pExp ρ) * (Ps ^ (-(1 / 2 : ℝ)) / √Ps) := by ring
      _ ≤ Nout_m.eval as * (NrpΔ.eval as * NrpPh.eval as) * (y.β s) ^ (2 - 2 * pExp ρ) :=
          mul_le_of_le_one_right (by have := Nout_m.eval_nonneg has0.le; have := NrpΔ.eval_nonneg has0.le; have := NrpPh.eval_nonneg has0.le; positivity) hP_le1
      _ ≤ Nout_m.eval as * (NrpΔ.eval as * NrpPh.eval as) * ((M₀.coeff 0)⁻¹ ^ 2 * Δs ^ 2) :=
          mul_le_mul_of_nonneg_left hβ2p_le (by have := Nout_m.eval_nonneg has0.le; have := NrpΔ.eval_nonneg has0.le; have := NrpPh.eval_nonneg has0.le; positivity)
      _ = Nout_m.eval as * (NrpΔ.eval as * NrpPh.eval as) * (M₀.coeff 0)⁻¹ ^ 2 * Δs ^ 2 := by ring
      _ ≤ Nout_m.eval as * (NrpΔ.eval as * NrpPh.eval as) * (M₀.coeff 0)⁻¹ ^ 2 * (sharpCore ν ρ M₀ H' (y.state s) * calS) :=
          mul_le_mul_of_nonneg_left (hΔ2_le.trans (mul_le_mul_of_nonneg_right hsc_half hsh_s.1.le))
            (by have := Nout_m.eval_nonneg has0.le; have := NrpΔ.eval_nonneg has0.le; have := NrpPh.eval_nonneg has0.le; positivity)
      _ = _ := by ring
  have hNfin_eq : Nfin.eval as = (1 + C_B) * Nap0.eval as + Nout_m.eval as * (NrpΔ.eval as * NrpPh.eval as) * (M₀.coeff 0)⁻¹ ^ 2 := by
    dsimp only [Nfin]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
  have hsum_le : (∫ t in Icc s₀ s, ‖(fBurn t).1‖) + (∫ t in Icc s₀ s, ‖(fMod t).1‖) ≤
      Nfin.eval as * sharpCore ν ρ M₀ H' (y.state s) * calS := by
    rw [hNfin_eq]; linarith only [hburn_IX, hMod_res.2.2.1, hB1, hB2]
  have hfc := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) hsc_nn) hfc1) hsh_s.1.le
  exact htri_int.trans (hsum_le.trans hfc)

/-! ### 3. Sharp `X²` Row A2b (`Q_t(annDiff_t)`) -/

set_option maxHeartbeats 1200000 in
theorem sharpX_row_A2b {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : trajsourcev6_theorem_final_statement PF ρ C)
    (hOp : Need.artificialv4_opnorm_kernel PF C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcr : Need.central_row_bounds PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (sp : SharpTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (hH' : 2 ≤ H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
        ExactGaugeH3On PF ρ χ F T y (Icc s₀ s₁) s₀ s₁ →
        SharpTube' PF ρ C χ M₀ sp F T y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let calS := ambientS Ps Δs
          let f := projRowKernel PF ρ y s₀ s hβs
            (fun t x => annDiffU ν ρ χ F T (y.state t) x)
            (fun t x => annDiffV ν ρ χ F T (y.state t) x)
          IntegrableOn f (Icc s₀ s) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ s) ∧
          (∫ t in Icc s₀ s, ‖(f t).1‖) ≤ N.eval as * sharpCore ν ρ M₀ H' ys * sp.frakC as * calS := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith only [hν1], hν2.le⟩
  set tp := sharpTubeToCoarseParams sp
  obtain ⟨βct, _, _, hct⟩ := sharpTube_to_coarseTube PF C χ hρ hpν M₀ Ng sp
  obtain ⟨βann, _, hann⟩ := annDiff_prep_and_env PF.hν1 PF.hν2 hρ C hχ M₀ Ng Nδ Nn hCstar hS0 hCcap (by linarith only [hH'])
  obtain ⟨βreg, hβreg_min, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsh, _, _, hsh⟩ := sharp_scale_dominance hν1 hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨NrpH, βrpH, _, hrpH⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (-H')
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨Nout, βpr, _, hpr⟩ := prepared_row_sharpX_bound PF C hThm hOp hcr hFaRows hP34 hρ hpν M₀ Ng
    ((-H') / 2) 0 0 NrpH 1 le_rfl one_pos
  let Nfin : PosPoly := Nout.mul NrpH
  set βstar : ℝ := max (max (max βct βann) (max βreg βsh)) (max (max βrpH βF) (max βpr 16))
  have hβstar_min : βmin ≤ βstar := hβreg_min.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hST s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ s₁, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hsub_s : Icc s₀ s ⊆ Icc s₀ s₁ := Icc_subset_Icc_right hs.2
  have hTube := hct y F T s₀ s₁ hctx.toChartPathCtx ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 hST
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀
    (fun t ht => (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))) hH1 hH2 hH3 hTube
  have hann_all := hann F₀ T₀ F T τmax y s₀ s₁ hctx
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 hH2
  have hsh_s := hsh y s₀ s₁ hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 s hs
  let Gu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ s₁ then annDiffU ν ρ χ F T (y.state t) x else 0
  let Gv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ s₁ then annDiffV ν ρ χ F T (y.state t) x else 0
  have hG_bds : ∀ t ∈ Icc s₀ s₁,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
      IsPrepFinite Pt C.Jsp C.Kin (Gu t) (Gv t) ∧
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ NrpH.eval at' * Real.exp (((-H') / 2) * at') ∧
      ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ NrpH.eval at' * Real.exp (((-H') / 2) * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 0 := fun t ht => by
    have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν
    have h1 := hann_all t ht
    have h2 := (hrpH (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))).2.2.1
    have hGu_eq : Gu t = annDiffU ν ρ χ F T (y.state t) := by funext x; simp only [Gu, ite_eq_left ht]
    have hGv_eq : Gv t = annDiffV ν ρ χ F T (y.state t) := by funext x; simp only [Gv, ite_eq_left ht]
    rw [hGu_eq, hGv_eq]
    have hpt : ∀ x ≥ 0, |annDiffU ν ρ χ F T (y.state t) x| + |annDiffV ν ρ χ F T (y.state t) x| ≤
        NrpH.eval (refA ν (y.β t)) * Real.exp (((-H') / 2) * refA ν (y.β t)) * (refP ν (y.β t)) ^ (0 : ℝ) * (1 + x) ^ 0 :=
      fun x hx => by rw [Real.rpow_zero, pow_zero, mul_one, mul_one]; exact (h1.2 x hx).trans h2
    have hfin : IsPrepFinite (refP ν (y.β t)) C.Jsp C.Kin (annDiffU ν ρ χ F T (y.state t)) (annDiffV ν ρ χ F T (y.state t)) :=
      isPrepFinite_of_poly_bound (M := NrpH.eval (refA ν (y.β t)) * Real.exp (((-H') / 2) * refA ν (y.β t))) (k := 0)
        (mul_nonneg (NrpH.eval_nonneg (by linarith only [hFt.1])) (Real.exp_pos _).le) (by norm_num; linarith only [C.hJsp])
        (cutPoint_Kin_nonneg_of_P8 C hFt.2.2.2.1) (fun x hx => by simpa only [Real.rpow_zero, mul_one] using hpt x hx)
    exact ⟨hfin, h1.1.trans h2, hpt⟩
  have hres := (hpr y s₀ s₁ Gu Gv hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))
    hH1 hreg_all.hm_annU hreg_all.hm_annV hG_bds s hs hβs).2
  let as := refA ν (y.β s); let Ps := refP ν (y.β s); let Δs := deltaScale M₀ ρ as (y.β s); let calS := ambientS Ps Δs
  have hFs := hF (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))]
  have hsc_PH := sharpCore_ge_P_neg_H'_div_calS (M₀ := M₀) (H' := H') (ys := y.state s)
    has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le
  have hsc_nn := (sharpCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s)
    has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le).2.2.2.2.2.2
  have hrp_s := (hrpH (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))).2.2.2
  have hcongr : Set.EqOn (projRowKernel PF ρ y s₀ s hβs Gu Gv)
      (projRowKernel PF ρ y s₀ s hβs (fun t x => annDiffU ν ρ χ F T (y.state t) x) (fun t x => annDiffV ν ρ χ F T (y.state t) x)) (Icc s₀ s) :=
    fun t ht => by
      unfold projRowKernel
      have h1 : Gu t = annDiffU ν ρ χ F T (y.state t) := by funext x; simp only [Gu, ite_eq_left (hsub_s ht)]
      have h2 : Gv t = annDiffV ν ρ χ F T (y.state t) := by funext x; simp only [Gv, ite_eq_left (hsub_s ht)]
      simp only [h1, h2]
  refine ⟨hres.1.congr_fun hcongr measurableSet_Icc,
    hres.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc, ?_⟩
  refine setIntegral_fst_norm_le_of_eqOn hcongr (hres.2.2.1.trans ?_)
  have hdiv_le : Nout.eval as * Real.exp (((-H') / 2) * as) / √Ps ≤ Nfin.eval as * Ps ^ (-H') := by
    have h1 : Nout.eval as * Real.exp (((-H') / 2) * as) / √Ps ≤ Nout.eval as * Real.exp (((-H') / 2) * as) :=
      div_le_self (mul_nonneg (Nout.eval_nonneg has0.le) (Real.exp_pos _).le) (Real.one_le_sqrt.mpr hPs1)
    have h2 := mul_le_mul_of_nonneg_left hrp_s (Nout.eval_nonneg has0.le)
    have hNfin_eq : Nfin.eval as = Nout.eval as * NrpH.eval as := by dsimp only [Nfin]; simp only [PosPoly.eval_mul]
    rw [hNfin_eq]; linarith only [h1, h2]
  have hPH_eq : Ps ^ (-H') = (Ps ^ (-H') / calS) * calS := (div_mul_cancel₀ _ hsh_s.1.ne').symm
  calc Nout.eval as * Real.exp (((-H') / 2) * as) / √Ps
      ≤ Nfin.eval as * ((Ps ^ (-H') / calS) * calS) := by rw [← hPH_eq]; exact hdiv_le
    _ ≤ Nfin.eval as * (sharpCore ν ρ M₀ H' (y.state s) * calS) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsc_PH hsh_s.1.le) (Nfin.eval_nonneg has0.le)
    _ ≤ Nfin.eval as * sharpCore ν ρ M₀ H' (y.state s) * sp.frakC as * calS := by
        have h1 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) hsc_nn) (sharpFrakC_bounds sp has0.le).1) hsh_s.1.le
        linarith only [h1]

/-! ### 4. Sharp `X²` Row A3 (`Q_t(e_t * (F_0 - Ṡ))`) -/

set_option maxHeartbeats 1200000 in
theorem sharpX_row_A3 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : trajsourcev6_theorem_final_statement PF ρ C)
    (hOp : Need.artificialv4_opnorm_kernel PF C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcr : Need.central_row_bounds PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (sp : SharpTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (_hH' : 2 ≤ H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
        ExactGaugeH3On PF ρ χ F T y (Icc s₀ s₁) s₀ s₁ →
        SharpTube' PF ρ C χ M₀ sp F T y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let calS := ambientS Ps Δs
          let f := projRowKernel PF ρ y s₀ s hβs
            (fun t x => (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x))
            (fun t x => -((y.state t).speedE ν ρ * refSdotV ν (y.β t) x))
          IntegrableOn f (Icc s₀ s) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ s) ∧
          (∫ t in Icc s₀ s, ‖(f t).1‖) ≤ N.eval as * sharpCore ν ρ M₀ H' ys * sp.frakC as * calS := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith only [hν1], hν2.le⟩
  set tp := sharpTubeToCoarseParams sp
  obtain ⟨βct, _, _, hct⟩ := sharpTube_to_coarseTube PF C χ hρ hpν M₀ Ng sp
  obtain ⟨Nprof, βp32, _, hp32⟩ := fimiv7_P32_profiles_proved PF.hν1 PF.hν2 C
  obtain ⟨βreg, hβreg_min, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsh, _, _, hsh⟩ := sharp_scale_dominance hν1 hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨NrpP32, βrpP32, _, hrpP32⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (3 / 2 : ℝ)
  obtain ⟨NrpBp, βrpBp, _, hrpBp⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (-pExp ρ)
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  set c_A3 : ℝ := 3 / 4 - pExp ρ / 2
  let N_in : PosPoly := (PosPoly.const 2 two_pos).mul ((Ng.mul Nprof).mul (NrpP32.mul NrpBp))
  obtain ⟨Nout, βpr, _, hpr⟩ := prepared_row_sharpX_bound PF C hThm hOp hcr hFaRows hP34 hρ hpν M₀ Ng
    c_A3 (1 / 2) 2 N_in 1 (by norm_num) one_pos
  let Nfin : PosPoly := (PosPoly.const (2 * (M₀.coeff 0)⁻¹ ^ 2) (by have := M₀.pos_zero; positivity)).mul
    (posOneAdd.mul (Nout.mul (NrpP32.mul NrpBp)))
  set βstar : ℝ := max (max (max βct βp32) (max βreg βsh)) (max (max βrpP32 βrpBp) (max βF (max βpr 16)))
  have hβstar_min : βmin ≤ βstar := hβreg_min.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hST s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ s₁, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hsub_s : Icc s₀ s ⊆ Icc s₀ s₁ := Icc_subset_Icc_right hs.2
  have hTube := hct y F T s₀ s₁ hctx.toChartPathCtx ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 hST
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀
    (fun t ht => (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))) hH1 hH2 hH3 hTube
  have hsh_s := hsh y s₀ s₁ hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 s hs
  let Gu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ s₁ then (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x) else 0
  let Gv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ s₁ then -((y.state t).speedE ν ρ * refSdotV ν (y.β t) x) else 0
  have hGu_m : Measurable (Function.uncurry Gu) := by
    have heq : Function.uncurry Gu = fun p => (if p.1 ∈ Icc s₀ s₁ then (y.state p.1).speedE ν ρ else 0) *
        ((if p.1 ∈ Icc s₀ s₁ then refF0U ν (y.β p.1) p.2 else 0) - (if p.1 ∈ Icc s₀ s₁ then refSdotU ν (y.β p.1) p.2 else 0)) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ s₁
      · simp only [Function.uncurry, Gu, ite_eq_left ht]
      · simp only [Function.uncurry, Gu, ite_eq_right ht, sub_self, mul_zero]
    rw [heq]; exact (hreg_all.hm_e.comp measurable_fst).mul (hreg_all.hm_F0U.sub hreg_all.hm_SdotU)
  have hGv_m : Measurable (Function.uncurry Gv) := by
    have heq : Function.uncurry Gv = fun p => -((if p.1 ∈ Icc s₀ s₁ then (y.state p.1).speedE ν ρ else 0) *
        (if p.1 ∈ Icc s₀ s₁ then refSdotV ν (y.β p.1) p.2 else 0)) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ s₁
      · simp only [Function.uncurry, Gv, ite_eq_left ht]
      · simp only [Function.uncurry, Gv, ite_eq_right ht, mul_zero, neg_zero]
    rw [heq]; exact ((hreg_all.hm_e.comp measurable_fst).mul hreg_all.hm_SdotV).neg
  have hG_bds : ∀ t ∈ Icc s₀ s₁,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
      IsPrepFinite Pt C.Jsp C.Kin (Gu t) (Gv t) ∧
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_in.eval at' * Real.exp (c_A3 * at') ∧
      ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_in.eval at' * Real.exp (c_A3 * at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 := fun t ht => by
    set at' := refA ν (y.β t); set Pt := refP ν (y.β t)
    have hFt := hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
    have hPt0 : 0 < Pt := by linarith only [hPt8]
    have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))]
    have hcut_nn : 0 ≤ cutPoint C.Kin Pt := cutPoint_Kin_nonneg_of_P8 C hPt8
    have hp_t := hp32 (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))) 0 (by norm_num)
    have he_nn : 0 ≤ (y.state t).speedE ν ρ := (hH1 t ht).2.2.1
    have he_hi : (y.state t).speedE ν ρ ≤ Ng.eval at' * (y.β t) ^ (-pExp ρ) := (hH1 t ht).2.2.2.1
    have hpow_exp : Pt ^ (3 / 2 : ℝ) * (y.β t) ^ (-pExp ρ) ≤ NrpP32.eval at' * NrpBp.eval at' * Real.exp (c_A3 * at') := by
      have h1 := (hrpP32 (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))).2.2.1
      have h2 := (hrpBp (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))).1
      have hexp : Real.exp ((3 / 2 / 2 : ℝ) * at') * Real.exp ((-pExp ρ / 2) * at') = Real.exp (c_A3 * at') := by
        rw [← Real.exp_add]; congr 1; dsimp only [c_A3]; ring
      exact (mul_le_mul h1 h2 (Real.rpow_nonneg hβt0.le _) (mul_nonneg (NrpP32.eval_nonneg hat0.le) (Real.exp_pos _).le)).trans_eq
        (by rw [← hexp]; ring)
    have hNin_eq : N_in.eval at' = 2 * (Ng.eval at' * Nprof.eval at' * (NrpP32.eval at' * NrpBp.eval at')) := by
      dsimp only [N_in]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
    have hGu_eq : Gu t = fun x => ((y.state t).speedE ν ρ * Pt ^ (3 / 2 : ℝ)) * (refF0U ν (y.β t) x / Pt ^ (3 / 2 : ℝ) + -(refSdotU ν (y.β t) x / Pt ^ (3 / 2 : ℝ))) := by
      funext x; dsimp only [Gu]; rw [ite_eq_left ht]; field_simp [(Real.rpow_pos_of_pos hPt0 _).ne']; ring
    have hGv_eq : Gv t = fun x => ((y.state t).speedE ν ρ * Pt ^ (3 / 2 : ℝ)) * (0 + -(refSdotV ν (y.β t) x / Pt ^ (3 / 2 : ℝ))) := by
      funext x; dsimp only [Gv]; rw [ite_eq_left ht]; field_simp [(Real.rpow_pos_of_pos hPt0 _).ne']; ring
    have hG_pt : ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_in.eval at' * Real.exp (c_A3 * at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 := fun x hx => by
      dsimp only [Gu, Gv]; rw [ite_eq_left ht, ite_eq_left ht, abs_neg, abs_mul, abs_mul, abs_of_nonneg he_nn, ← mul_add]
      have htri : |refF0U ν (y.β t) x - refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x| ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 := by
        have h1 := hp_t.2 x hx; have h2 := abs_sub (refF0U ν (y.β t) x) (refSdotU ν (y.β t) x)
        linarith only [h1, h2, abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * 0))]
      have hP2_eq : Pt ^ 2 = Pt ^ (3 / 2 : ℝ) * Pt ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hPt0, show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num, Real.rpow_two]
      have hm1 := mul_le_mul he_hi htri (add_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (Ng.eval_nonneg hat0.le) (Real.rpow_nonneg hβt0.le _))
      rw [hP2_eq] at hm1
      have hm2 := mul_le_mul_of_nonneg_left hpow_exp (mul_nonneg (Ng.eval_nonneg hat0.le) (Nprof.eval_nonneg hat0.le))
      have hm3 := mul_le_mul_of_nonneg_right hm2 (mul_nonneg (Real.rpow_nonneg hPt0.le (1 / 2 : ℝ)) (pow_nonneg (show 0 ≤ 1 + x by linarith only [hx]) 2))
      have hnn : 0 ≤ Ng.eval at' * Nprof.eval at' * (NrpP32.eval at' * NrpBp.eval at') * Real.exp (c_A3 * at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 := by
        have := Ng.eval_nonneg hat0.le; have := Nprof.eval_nonneg hat0.le; have := NrpP32.eval_nonneg hat0.le; have := NrpBp.eval_nonneg hat0.le; positivity
      calc (y.state t).speedE ν ρ * (|refF0U ν (y.β t) x - refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x|)
          ≤ Ng.eval at' * (y.β t) ^ (-pExp ρ) * (Nprof.eval at' * (Pt ^ (3 / 2 : ℝ) * Pt ^ (1 / 2 : ℝ)) * (1 + x) ^ 2) := hm1
        _ = (Ng.eval at' * Nprof.eval at' * (Pt ^ (3 / 2 : ℝ) * (y.β t) ^ (-pExp ρ))) * (Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2) := by ring
        _ ≤ (Ng.eval at' * Nprof.eval at' * (NrpP32.eval at' * NrpBp.eval at' * Real.exp (c_A3 * at'))) * (Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2) := hm3
        _ ≤ N_in.eval at' * Real.exp (c_A3 * at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 := by rw [hNin_eq]; linarith only [hnn]
    have hG_fin : IsPrepFinite Pt C.Jsp C.Kin (Gu t) (Gv t) :=
      isPrepFinite_of_poly_bound (M := N_in.eval at' * Real.exp (c_A3 * at') * Pt ^ (1 / 2 : ℝ)) (k := 2)
        (by have := N_in.eval_nonneg hat0.le; positivity) (by norm_num; linarith only [C.hJsp]) hcut_nn hG_pt
    have hG_prep : prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_in.eval at' * Real.exp (c_A3 * at') := by
      have hP32_pos : 0 < Pt ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hPt0 _
      have hP2_div : Pt ^ 2 / Pt ^ (3 / 2 : ℝ) = Pt ^ (1 / 2 : ℝ) := by
        rw [div_eq_iff hP32_pos.ne', ← Real.rpow_add hPt0, show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, Real.rpow_two]
      have hfin_F0 : IsPrepFinite Pt C.Jsp C.Kin (fun x => refF0U ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) (fun _ => 0) :=
        isPrepFinite_of_poly_bound (M := Nprof.eval at' * Pt ^ (1 / 2 : ℝ)) (k := 2) (by have := Nprof.eval_nonneg hat0.le; positivity)
          (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
            rw [abs_zero, add_zero, abs_div, abs_of_pos hP32_pos]
            have h1 : |refF0U ν (y.β t) x| ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 := by
              linarith only [hp_t.2 x hx, abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * 0))]
            exact (div_le_div_of_nonneg_right h1 hP32_pos.le).trans_eq (by rw [← hP2_div]; ring)
      have hfin_Sd : IsPrepFinite Pt C.Jsp C.Kin (fun x => -(refSdotU ν (y.β t) x / Pt ^ (3 / 2 : ℝ))) (fun x => -(refSdotV ν (y.β t) x / Pt ^ (3 / 2 : ℝ))) :=
        isPrepFinite_neg (isPrepFinite_of_poly_bound (M := Nprof.eval at' * Pt ^ (1 / 2 : ℝ)) (k := 2)
          (by have := Nprof.eval_nonneg hat0.le; positivity) (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
            rw [abs_div, abs_div, abs_of_pos hP32_pos, ← add_div]
            have h1 : |refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x| ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 := by
              linarith only [hp_t.2 x hx, abs_nonneg (refF0U ν (y.β t) x), abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * 0))]
            exact (div_le_div_of_nonneg_right h1 hP32_pos.le).trans_eq (by rw [← hP2_div]; ring))
      have hm_F0 : Measurable (refF0U ν (y.β t)) := by
        simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hreg_all.hm_F0U.comp ((measurable_const (a := t)).prodMk measurable_id)
      have hm_SU : Measurable (refSdotU ν (y.β t)) := by
        simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hreg_all.hm_SdotU.comp ((measurable_const (a := t)).prodMk measurable_id)
      have hm_SV : Measurable (refSdotV ν (y.β t)) := by
        simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht] using hreg_all.hm_SdotV.comp ((measurable_const (a := t)).prodMk measurable_id)
      have hmem_F0 : MemLp (fun x => ((refF0U ν (y.β t) x / Pt ^ (3 / 2 : ℝ) : ℝ) : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := Nprof.eval at' * Pt ^ (1 / 2 : ℝ)) hat0 2 (hm_F0.div_const _) fun x hx => by
          rw [abs_div, abs_of_pos hP32_pos]
          have h1 : |refF0U ν (y.β t) x| ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 := by
            linarith only [hp_t.2 x hx, abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * 0))]
          exact (div_le_div_of_nonneg_right h1 hP32_pos.le).trans_eq (by rw [← hP2_div]; ring)
      have hmem_SU : MemLp (fun x => ((-(refSdotU ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) : ℝ) : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := Nprof.eval at' * Pt ^ (1 / 2 : ℝ)) hat0 2 (hm_SU.div_const _).neg fun x hx => by
          rw [abs_neg, abs_div, abs_of_pos hP32_pos]
          have h1 : |refSdotU ν (y.β t) x| ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 := by
            linarith only [hp_t.2 x hx, abs_nonneg (refF0U ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * 0))]
          exact (div_le_div_of_nonneg_right h1 hP32_pos.le).trans_eq (by rw [← hP2_div]; ring)
      have hmem_SV : MemLp (fun x => ((-(refSdotV ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) : ℝ) : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := Nprof.eval at' * Pt ^ (1 / 2 : ℝ)) hat0 2 (hm_SV.div_const _).neg fun x hx => by
          rw [abs_neg, abs_div, abs_of_pos hP32_pos]
          have h1 : |refSdotV ν (y.β t) x| ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 := by
            linarith only [hp_t.2 x hx, abs_nonneg (refF0U ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * 0))]
          exact (div_le_div_of_nonneg_right h1 hP32_pos.le).trans_eq (by rw [← hP2_div]; ring)
      rw [hGu_eq, hGv_eq]
      have hsm := prepFnNorm_smul_le (a := at') (H := C.H) (c := (y.state t).speedE ν ρ * Pt ^ (3 / 2 : ℝ))
        hPt0.le hcut_nn (isPrepFinite_add hcut_nn hfin_F0 hfin_Sd)
      rw [abs_of_nonneg (mul_nonneg he_nn hP32_pos.le)] at hsm
      have hmem_zero : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := 0) hat0 0 measurable_const fun _ _ => by simp
      have hadd := prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le hcut_nn hmem_F0 hmem_zero hmem_SU hmem_SV hfin_F0 hfin_Sd
      have hneg := prepFnNorm_neg_eq (a := at') (P := Pt) (H := C.H) (J := C.Jsp) (K := C.Kin)
        (gu := fun x => refSdotU ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) (gv := fun x => refSdotV ν (y.β t) x / Pt ^ (3 / 2 : ℝ))
      rw [hneg] at hadd
      have hsum_p : prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => refF0U ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) (fun _ => 0) +
          prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => refSdotU ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) (fun x => refSdotV ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) ≤
          Nprof.eval at' := by
        linarith only [hp_t.1, prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) hPt0.le hcut_nn (fun _ => 0) (fun x => (profW ν (y.β t) x - (calW (y.β t) + 2 * 0)) / Pt ^ (3 / 2 : ℝ))]
      have hadd2 : prepFnNorm at' Pt C.H C.Jsp C.Kin
          (fun x => refF0U ν (y.β t) x / Pt ^ (3 / 2 : ℝ) + -(refSdotU ν (y.β t) x / Pt ^ (3 / 2 : ℝ)))
          (fun x => 0 + -(refSdotV ν (y.β t) x / Pt ^ (3 / 2 : ℝ))) ≤ 2 * Nprof.eval at' := by
        linarith only [hadd, hsum_p]
      have h1 : (y.state t).speedE ν ρ * Pt ^ (3 / 2 : ℝ) ≤ Ng.eval at' * (NrpP32.eval at' * NrpBp.eval at' * Real.exp (c_A3 * at')) := by
        calc (y.state t).speedE ν ρ * Pt ^ (3 / 2 : ℝ)
            ≤ (Ng.eval at' * (y.β t) ^ (-pExp ρ)) * Pt ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right he_hi hP32_pos.le
          _ = Ng.eval at' * (Pt ^ (3 / 2 : ℝ) * (y.β t) ^ (-pExp ρ)) := by ring
          _ ≤ Ng.eval at' * (NrpP32.eval at' * NrpBp.eval at' * Real.exp (c_A3 * at')) :=
              mul_le_mul_of_nonneg_left hpow_exp (Ng.eval_nonneg hat0.le)
      have h2 := mul_le_mul h1 hadd2 (prepFnNorm_nonneg hPt0.le hcut_nn _ _)
        (by have := Ng.eval_nonneg hat0.le; have := NrpP32.eval_nonneg hat0.le; have := NrpBp.eval_nonneg hat0.le; positivity)
      rw [hNin_eq]; linarith only [hsm, h2]
    exact ⟨hG_fin, hG_prep, hG_pt⟩
  have hres := (hpr y s₀ s₁ Gu Gv hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀))))
    hH1 hGu_m hGv_m hG_bds s hs hβs).2
  let as := refA ν (y.β s); let Ps := refP ν (y.β s); let Δs := deltaScale M₀ ρ as (y.β s); let calS := ambientS Ps Δs
  have hFs := hF (y.β s) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hsqPs0 : 0 < √Ps := Real.sqrt_pos.mpr hPs0
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))]
  have hsc_p2 := sharpCore_ge_P_p_sub_two (M₀ := M₀) (H' := H') (ys := y.state s)
    has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le
  have hsc_nn := (sharpCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s)
    has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le).2.2.2.2.2.2
  have hcongr : Set.EqOn (projRowKernel PF ρ y s₀ s hβs Gu Gv)
      (projRowKernel PF ρ y s₀ s hβs
        (fun t x => (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x))
        (fun t x => -((y.state t).speedE ν ρ * refSdotV ν (y.β t) x))) (Icc s₀ s) := fun t ht => by
    unfold projRowKernel
    have h1 : Gu t = fun x => (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x) := by funext x; simp only [Gu, ite_eq_left (hsub_s ht)]
    have h2 : Gv t = fun x => -((y.state t).speedE ν ρ * refSdotV ν (y.β t) x) := by funext x; simp only [Gv, ite_eq_left (hsub_s ht)]
    simp only [h1, h2]
  refine ⟨hres.1.congr_fun hcongr measurableSet_Icc,
    hres.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc, ?_⟩
  refine setIntegral_fst_norm_le_of_eqOn hcongr (hres.2.2.1.trans ?_)
  have hrp1 := (hrpP32 (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))).2.2.2
  have hrp2 := (hrpBp (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))).2.1
  have hexp_s : Real.exp (c_A3 * as) = Real.exp ((3 / 2 / 2 : ℝ) * as) * Real.exp ((-pExp ρ / 2) * as) := by
    rw [← Real.exp_add]; congr 1; dsimp only [c_A3]; ring
  have hP32_div : Ps ^ (3 / 2 : ℝ) / √Ps = Ps := by
    rw [Real.sqrt_eq_rpow, div_eq_iff (Real.rpow_pos_of_pos hPs0 _).ne', mul_comm Ps _, ← Real.rpow_add_one hPs0.ne']; congr 1; ring
  have hNfin_eq : Nfin.eval as = 2 * (M₀.coeff 0)⁻¹ ^ 2 * ((1 + as) * (Nout.eval as * (NrpP32.eval as * NrpBp.eval as))) := by
    dsimp only [Nfin]; simp only [PosPoly.eval_mul, PosPoly.eval_const, eval_posOneAdd]
  have has_le : as ≤ 1 + as := by linarith
  calc Nout.eval as * Real.exp (c_A3 * as) / √Ps
      = Nout.eval as * (Real.exp ((3 / 2 / 2 : ℝ) * as) * Real.exp ((-pExp ρ / 2) * as)) / √Ps := by rw [hexp_s]
    _ ≤ Nout.eval as * ((NrpP32.eval as * Ps ^ (3 / 2 : ℝ)) * (NrpBp.eval as * (y.β s) ^ (-pExp ρ))) / √Ps :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul hrp1 hrp2 (Real.exp_pos _).le (mul_nonneg (NrpP32.eval_nonneg has0.le) (Real.rpow_nonneg hPs0.le _)))
          (Nout.eval_nonneg has0.le)) hsqPs0.le
    _ = Nout.eval as * (NrpP32.eval as * NrpBp.eval as) * (Ps ^ (3 / 2 : ℝ) / √Ps) * (y.β s) ^ (-pExp ρ) := by ring
    _ = Nout.eval as * (NrpP32.eval as * NrpBp.eval as) * (Ps * (y.β s) ^ (-pExp ρ)) := by rw [hP32_div]; ring
    _ ≤ Nout.eval as * (NrpP32.eval as * NrpBp.eval as) * (2 * as * (M₀.coeff 0)⁻¹ ^ 2 * Ps ^ (pExp ρ - 2) * calS) :=
        mul_le_mul_of_nonneg_left hsh_s.2.2.2.2.2.2.2.1 (by have := Nout.eval_nonneg has0.le; have := NrpP32.eval_nonneg has0.le; have := NrpBp.eval_nonneg has0.le; positivity)
    _ ≤ Nfin.eval as * (Ps ^ (pExp ρ - 2) * calS) := by
        rw [hNfin_eq]
        have hnn : 0 ≤ 2 * (M₀.coeff 0)⁻¹ ^ 2 * (Nout.eval as * (NrpP32.eval as * NrpBp.eval as)) * (Ps ^ (pExp ρ - 2) * calS) := by
          have := Nout.eval_nonneg has0.le; have := NrpP32.eval_nonneg has0.le; have := NrpBp.eval_nonneg has0.le; have := hsh_s.1; positivity
        have hm := mul_le_mul_of_nonneg_right has_le hnn
        linarith only [hm]
    _ ≤ Nfin.eval as * (sharpCore ν ρ M₀ H' (y.state s) * calS) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsc_p2 hsh_s.1.le) (Nfin.eval_nonneg has0.le)
    _ ≤ Nfin.eval as * sharpCore ν ρ M₀ H' (y.state s) * sp.frakC as * calS := by
        have h1 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) hsc_nn) (sharpFrakC_bounds sp has0.le).1) hsh_s.1.le
        linarith only [h1]

/-! ### 5. Sharp `X²` Row A4 (`Q_t(-μ_t * (V_u, 0))`) -/

set_option maxHeartbeats 1200000 in
theorem sharpX_row_A4 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : trajsourcev6_theorem_final_statement PF ρ C)
    (hOp : Need.artificialv4_opnorm_kernel PF C)
    (hP32 : fimiv7_P32_statement' PF ρ C χ)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcr : Need.central_row_bounds PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (sp : SharpTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (_hH' : 2 ≤ H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
        ExactGaugeH3On PF ρ χ F T y (Icc s₀ s₁) s₀ s₁ →
        SharpTube' PF ρ C χ M₀ sp F T y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let calS := ambientS Ps Δs
          let f := projRowKernel PF ρ y s₀ s hβs
            (fun t x => -((y.state t).mu ν * (y.state t).cutVu ν ρ χ F x))
            (fun _ _ => 0)
          IntegrableOn f (Icc s₀ s) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ s) ∧
          (∫ t in Icc s₀ s, ‖(f t).1‖) ≤ N.eval as * sharpCore ν ρ M₀ H' ys * sp.frakC as * calS := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith only [hν1], hν2.le⟩
  set tp := sharpTubeToCoarseParams sp
  obtain ⟨βct, _, _, hct⟩ := sharpTube_to_coarseTube PF C χ hρ hpν M₀ Ng sp
  obtain ⟨_, _, hβ0_min, _, hp32_q⟩ := hP32 hχ
  obtain ⟨N32, β32, hβ32_0, hp32⟩ := hp32_q M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨βreg, _, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsh, _, _, hsh⟩ := sharp_scale_dominance hν1 hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨βexp, _, hexp_cmp⟩ := exp_a_comparable_beta_P_mu PF.hν1 PF.hν2
  obtain ⟨NrpP32, βrpP32, _, hrpP32⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (3 / 2 : ℝ)
  obtain ⟨NrpΔ, βrpΔ, _, hrpΔ⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (1 - pExp ρ)
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  set c_A4 : ℝ := -(1 / (2 * ν)) + 3 / 4 + (1 - pExp ρ) / 2
  let N_tp : PosPoly := ((PosPoly.const 1 one_pos).add tp.Qstar).add tp.K
  let N_in : PosPoly := (PosPoly.const 4 (by norm_num)).mul
    (((posOneAdd.pow 2).mul (N32.mul N_tp)).mul (M₀.mul (NrpP32.mul NrpΔ)))
  obtain ⟨Nout, βpr, _, hpr⟩ := prepared_row_sharpX_bound PF C hThm hOp hcr hFaRows hP34 hρ hpν M₀ Ng
    c_A4 (1 / 2) 2 N_in 1 (by norm_num) one_pos
  let Nfin : PosPoly := (PosPoly.const (4 * (M₀.coeff 0)⁻¹) (by have := M₀.pos_zero; positivity)).mul
    (Nout.mul (NrpP32.mul NrpΔ))
  set βstar : ℝ := max (max (max βct β32) (max βreg βsh)) (max (max βexp βrpP32) (max (max βrpΔ βF) (max βpr 16)))
  have hβstar_min : βmin ≤ βstar := (hβ0_min.trans hβ32_0).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hST s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ s₁, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ s₁, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  have hsub_s : Icc s₀ s ⊆ Icc s₀ s₁ := Icc_subset_Icc_right hs.2
  have hTube := hct y F T s₀ s₁ hctx.toChartPathCtx ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 hST
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀
    (fun t ht => (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))) hH1 hH2 hH3 hTube
  have hp32_all := hp32 F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hβ_min hH1 hH2 hH3 hTube
  have hsh_s := hsh y s₀ s₁ hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 s hs
  let Gu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ s₁ then -((y.state t).mu ν * (y.state t).cutVu ν ρ χ F x) else 0
  let Gv : ℝ → ℝ → ℝ := fun _ _ => 0
  have hGu_m : Measurable (Function.uncurry Gu) := by
    have heq : Function.uncurry Gu = fun p => -((if p.1 ∈ Icc s₀ s₁ then (y.state p.1).mu ν else 0) *
        (if p.1 ∈ Icc s₀ s₁ then (y.state p.1).cutVu ν ρ χ F p.2 else 0)) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ s₁
      · simp only [Function.uncurry, Gu, ite_eq_left ht]
      · simp only [Function.uncurry, Gu, ite_eq_right ht, mul_zero, neg_zero]
    rw [heq]; exact ((hreg_all.hm_μ.comp measurable_fst).mul hreg_all.hm_Vu).neg
  have hGv_m : Measurable (Function.uncurry Gv) := measurable_const
  have hG_bds : ∀ t ∈ Icc s₀ s₁,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
      IsPrepFinite Pt C.Jsp C.Kin (Gu t) (Gv t) ∧
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_in.eval at' * Real.exp (c_A4 * at') ∧
      ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_in.eval at' * Real.exp (c_A4 * at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 := fun t ht => by
    have hβt := hβ_min t ht
    set at' := refA ν (y.β t); set Pt := refP ν (y.β t); set Δt := deltaScale M₀ ρ at' (y.β t)
    have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
    have hPt0 : 0 < Pt := by linarith only [hPt8]
    have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))]
    have hΔt0 : 0 < Δt := mul_pos (PosPoly.eval_pos M₀ hat0.le) (Real.rpow_pos_of_pos hβt0 _)
    have hcut_nn : 0 ≤ cutPoint C.Kin Pt := cutPoint_Kin_nonneg_of_P8 C hPt8
    have hp_t := hp32_all t ht hβt; simp only [state_a_eq, state_P_eq] at hp_t
    have hex_t := hexp_cmp (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
    have hμ0 : 0 ≤ (y.state t).mu ν := hFt.2.2.2.2.2.2.2.1.le
    have hpow_exp : (y.state t).mu ν * (Pt ^ (3 / 2 : ℝ) * Δt) ≤
        4 * (1 + at') ^ 2 * M₀.eval at' * (NrpP32.eval at' * NrpΔ.eval at') * Real.exp (c_A4 * at') := by
      have h1 := (hrpP32 (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))).2.2.1
      have h2 := (hrpΔ (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))).1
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
    have hVu_pt : ∀ x ≥ 0, |(y.state t).cutVu ν ρ χ F x| ≤
        N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') * (sc0 * Pt ^ (1 / 2 : ℝ)) * (1 + x) ^ 2 := fun x hx => by
      have h1 : |(y.state t).cutVu ν ρ χ F x| ≤ N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') * Pt ^ 2 * Δt * (1 + x) ^ 2 := by
        have := hp_t.2 x hx
        linarith only [this, abs_nonneg ((y.state t).cutVv ν ρ χ T x),
          abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt x), abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt x),
          abs_nonneg ((y.state t).remRu PF ρ χ F T hβt x), abs_nonneg ((y.state t).remRv PF ρ χ F T hβt x)]
      have hP2_eq : Pt ^ 2 * Δt = sc0 * Pt ^ (1 / 2 : ℝ) := by
        dsimp only [sc0]
        have : Pt ^ 2 = Pt ^ (3 / 2 : ℝ) * Pt ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hPt0, show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num, Real.rpow_two]
        rw [this]; ring
      refine h1.trans_eq ?_
      have hrew : N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') * Pt ^ 2 * Δt * (1 + x) ^ 2 =
          N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') * (Pt ^ 2 * Δt) * (1 + x) ^ 2 := by ring
      rw [hrew, hP2_eq]
    have hG_pt : ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_in.eval at' * Real.exp (c_A4 * at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 := fun x hx => by
      dsimp only [Gu, Gv]; rw [ite_eq_left ht, abs_zero, add_zero, abs_neg, abs_mul, abs_of_nonneg hμ0]
      have h1 := mul_le_mul_of_nonneg_left (hVu_pt x hx) hμ0
      have h2 := mul_le_mul_of_nonneg_left hpow_exp (show 0 ≤ N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') by
        have := N32.eval_nonneg hat0.le; have := tp.Qstar.eval_nonneg hat0.le; have := tp.K.eval_nonneg hat0.le; positivity)
      have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (Real.rpow_nonneg hPt0.le (1 / 2 : ℝ)) (pow_nonneg (show 0 ≤ 1 + x by linarith only [hx]) 2))
      calc (y.state t).mu ν * |(y.state t).cutVu ν ρ χ F x|
          ≤ (y.state t).mu ν * (N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') * (sc0 * Pt ^ (1 / 2 : ℝ)) * (1 + x) ^ 2) := h1
        _ = (N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') * ((y.state t).mu ν * sc0)) * (Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2) := by ring
        _ ≤ (N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') * (4 * (1 + at') ^ 2 * M₀.eval at' * (NrpP32.eval at' * NrpΔ.eval at') * Real.exp (c_A4 * at'))) * (Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2) := h3
        _ = N_in.eval at' * Real.exp (c_A4 * at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 := by rw [hNin_eq]; ring
    have hG_fin : IsPrepFinite Pt C.Jsp C.Kin (Gu t) (Gv t) :=
      isPrepFinite_of_poly_bound (M := N_in.eval at' * Real.exp (c_A4 * at') * Pt ^ (1 / 2 : ℝ)) (k := 2)
        (by have := N_in.eval_nonneg hat0.le; positivity) (by norm_num; linarith only [C.hJsp]) hcut_nn hG_pt
    have hG_prep : prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_in.eval at' * Real.exp (c_A4 * at') := by
      have hfin_Vu : IsPrepFinite Pt C.Jsp C.Kin (fun x => (y.state t).cutVu ν ρ χ F x / sc0) (fun _ => 0) :=
        isPrepFinite_of_poly_bound (M := N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') * Pt ^ (1 / 2 : ℝ)) (k := 2)
          (by have := N32.eval_nonneg hat0.le; have := tp.Qstar.eval_nonneg hat0.le; have := tp.K.eval_nonneg hat0.le; positivity)
          (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
            rw [abs_zero, add_zero, abs_div, abs_of_pos hsc0_pos]
            exact (div_le_div_of_nonneg_right (hVu_pt x hx) hsc0_pos.le).trans_eq (by field_simp [hsc0_pos.ne'])
      have hGu_eq : Gu t = fun x => -((y.state t).mu ν * sc0) * ((y.state t).cutVu ν ρ χ F x / sc0) := by
        funext x; dsimp only [Gu]; rw [ite_eq_left ht]; field_simp [hsc0_pos.ne']
      have hGv_eq : Gv t = fun x => -((y.state t).mu ν * sc0) * (0 : ℝ) := by funext x; dsimp only [Gv]; ring
      rw [hGu_eq, hGv_eq]
      have hsm := prepFnNorm_smul_le (a := at') (H := C.H) (c := -((y.state t).mu ν * sc0)) hPt0.le hcut_nn hfin_Vu
      rw [abs_neg, abs_of_nonneg (mul_nonneg hμ0 hsc0_pos.le)] at hsm
      have h1 : prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => (y.state t).cutVu ν ρ χ F x / sc0) (fun _ => 0) ≤
          N32.eval at' * (1 + tp.Qstar.eval at' + tp.K.eval at') := by
        linarith only [hp_t.1,
          prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) hPt0.le hcut_nn (fun x => (y.state t).cutVu ν ρ χ F x / sc0) (fun x => (y.state t).cutVv ν ρ χ T x / sc0),
          prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) hPt0.le hcut_nn (fun x => (y.state t).filtWu PF ρ χ F T hβt x / sc0) (fun x => (y.state t).filtWv PF ρ χ F T hβt x / sc0),
          prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) hPt0.le hcut_nn (fun x => (y.state t).remRu PF ρ χ F T hβt x / sc0) (fun x => (y.state t).remRv PF ρ χ F T hβt x / sc0)]
      have h2 := mul_le_mul hpow_exp h1 (prepFnNorm_nonneg hPt0.le hcut_nn _ _)
        (by have := M₀.eval_nonneg hat0.le; have := NrpP32.eval_nonneg hat0.le; have := NrpΔ.eval_nonneg hat0.le; positivity)
      rw [hNin_eq]; linarith only [hsm, h2]
    exact ⟨hG_fin, hG_prep, hG_pt⟩
  have hres := (hpr y s₀ s₁ Gu Gv hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀))))
    hH1 hGu_m hGv_m hG_bds s hs hβs).2
  let as := refA ν (y.β s); let Ps := refP ν (y.β s); let Δs := deltaScale M₀ ρ as (y.β s); let calS := ambientS Ps Δs
  have hFs := hF (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hsqPs0 : 0 < √Ps := Real.sqrt_pos.mpr hPs0
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))]
  have hsc_μsq := sharpCore_ge_mu_sqrtP (M₀ := M₀) (H' := H') (ys := y.state s)
    has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le
  have hsc_nn := (sharpCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s)
    has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le).2.2.2.2.2.2
  have hcongr : Set.EqOn (projRowKernel PF ρ y s₀ s hβs Gu Gv)
      (projRowKernel PF ρ y s₀ s hβs (fun t x => -((y.state t).mu ν * (y.state t).cutVu ν ρ χ F x)) (fun _ _ => 0)) (Icc s₀ s) :=
    fun t ht => by
      unfold projRowKernel
      have h1 : Gu t = fun x => -((y.state t).mu ν * (y.state t).cutVu ν ρ χ F x) := by funext x; simp only [Gu, ite_eq_left (hsub_s ht)]
      simp only [h1]; rfl
  refine ⟨hres.1.congr_fun hcongr measurableSet_Icc,
    hres.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc, ?_⟩
  refine setIntegral_fst_norm_le_of_eqOn hcongr (hres.2.2.1.trans ?_)
  have hex_s := hexp_cmp (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))
  have hrp1 := (hrpP32 (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))).2.2.2
  have hrp2 := (hrpΔ (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))).2.1
  have hexp_s : Real.exp (c_A4 * as) =
      Real.exp (-(as / (2 * ν))) * Real.exp ((3 / 2 / 2 : ℝ) * as) * Real.exp (((1 - pExp ρ) / 2) * as) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [c_A4]; ring
  have hμs0 : 0 ≤ (y.state s).mu ν := hFs.2.2.2.2.2.2.2.1.le
  have hμ_exp : Real.exp (-(as / (2 * ν))) ≤ 4 * (y.state s).mu ν := by
    have has1 : 1 ≤ as := by linarith only [hFs.1]
    have h1 := hex_s.2.2.2.2.1
    change (1 / 4 : ℝ) * as * Real.exp (-(as / (2 * ν))) ≤ (y.state s).mu ν at h1
    nlinarith only [h1, has1, Real.exp_pos (-(as / (2 * ν)))]
  have hβ1p_le : (y.β s) ^ (1 - pExp ρ) ≤ (M₀.coeff 0)⁻¹ * Δs := by
    have hM0_le : M₀.coeff 0 ≤ M₀.eval as := by
      have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      simpa [PosPoly.eval] using Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg has0.le j)) h0
    rw [← div_eq_inv_mul, le_div_iff₀' M₀.pos_zero]
    exact mul_le_mul_of_nonneg_right hM0_le (Real.rpow_nonneg hβs0.le _)
  have hP32_div : Ps ^ (3 / 2 : ℝ) / √Ps = Ps := by
    rw [Real.sqrt_eq_rpow, div_eq_iff (Real.rpow_pos_of_pos hPs0 _).ne', mul_comm Ps _, ← Real.rpow_add_one hPs0.ne']; congr 1; ring
  have hNfin_eq : Nfin.eval as = 4 * (M₀.coeff 0)⁻¹ * (Nout.eval as * (NrpP32.eval as * NrpΔ.eval as)) := by
    dsimp only [Nfin]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
  calc Nout.eval as * Real.exp (c_A4 * as) / √Ps
      = Nout.eval as * (Real.exp (-(as / (2 * ν))) * Real.exp ((3 / 2 / 2 : ℝ) * as) * Real.exp (((1 - pExp ρ) / 2) * as)) / √Ps := by rw [hexp_s]
    _ ≤ Nout.eval as * ((4 * (y.state s).mu ν) * (NrpP32.eval as * Ps ^ (3 / 2 : ℝ)) * (NrpΔ.eval as * (y.β s) ^ (1 - pExp ρ))) / √Ps := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nout.eval_nonneg has0.le)) hsqPs0.le
        exact mul_le_mul (mul_le_mul hμ_exp hrp1 (Real.exp_pos _).le (by positivity)) hrp2 (Real.exp_pos _).le
          (by have := NrpP32.eval_nonneg has0.le; positivity)
    _ = 4 * (Nout.eval as * (NrpP32.eval as * NrpΔ.eval as)) * ((y.state s).mu ν * (Ps ^ (3 / 2 : ℝ) / √Ps) * (y.β s) ^ (1 - pExp ρ)) := by ring
    _ = 4 * (Nout.eval as * (NrpP32.eval as * NrpΔ.eval as)) * ((y.state s).mu ν * Ps * (y.β s) ^ (1 - pExp ρ)) := by rw [hP32_div]
    _ ≤ 4 * (Nout.eval as * (NrpP32.eval as * NrpΔ.eval as)) * ((y.state s).mu ν * Ps * ((M₀.coeff 0)⁻¹ * Δs)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβ1p_le ?_) ?_
        · exact mul_nonneg hFs.2.2.2.2.2.2.2.1.le hPs0.le
        · have := Nout.eval_nonneg has0.le; have := NrpP32.eval_nonneg has0.le; have := NrpΔ.eval_nonneg has0.le; positivity
    _ = Nfin.eval as * ((y.state s).mu ν * Ps * Δs) := by rw [hNfin_eq]; ring
    _ ≤ Nfin.eval as * (((y.state s).mu ν * √Ps) * calS) :=
        mul_le_mul_of_nonneg_left hsh_s.2.2.2.2.2.2.2.2.1 (Nfin.eval_nonneg has0.le)
    _ ≤ Nfin.eval as * (sharpCore ν ρ M₀ H' (y.state s) * calS) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsc_μsq hsh_s.1.le) (Nfin.eval_nonneg has0.le)
    _ ≤ Nfin.eval as * sharpCore ν ρ M₀ H' (y.state s) * sp.frakC as * calS := by
        have h1 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) hsc_nn) (sharpFrakC_bounds sp has0.le).1) hsh_s.1.le
        linarith only [h1]

end ThermoBlowup.Dyn.Final.D
