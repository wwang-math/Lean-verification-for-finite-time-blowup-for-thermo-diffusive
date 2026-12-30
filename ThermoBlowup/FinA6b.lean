/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track A (Part 6b): A4 Group C Rows (Part 2: `C4`, `C5`) and Group D (`D`)

Namespace: `ThermoBlowup.Dyn.Final.A`
-/
import ThermoBlowup.FinA4
import ThermoBlowup.DynVIIA11

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real InnerProductSpace ComplexConjugate Pointwise

namespace ThermoBlowup.Dyn.Final.A

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA ThermoBlowup.Dyn.Final


/-! ### 5. Rows C4 (`-k̄_t e_t Ḟ_{a,t}`) and C5 (`-(F_{a,t} - F_{a,s}) k̄_t'`) -/

set_option maxHeartbeats 1600000 in
/-- **Rows C4 (`-k̄_t e_t Ḟ_{a,t}`) and C5 (`-(F_{a,t} - F_{a,s}) k̄_t'`)**:
- C4 via `prepared_row_with_proj_bound` raw `.1` (`c = 3/2 - p`) + `(T4a)` + `interior_scale_dominance`,
- C5 via `Need.artificialv4_opnorm_kernel` (`q = 1`) + `Need.geomprepv4_Fa_diff` on `nearSet`,
  and split `t`-part (`prepared_row_with_proj_bound` raw `.1`, `c = 1, J' = 6`) + `s`-part
  (`Need.artificialv4_opnorm_kernel` `q = 0` + `slowPath_far_absorption_const`) on `farSet`. -/
theorem interior_rows_C4_C5_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : trajsourcev6_theorem_final_statement PF ρ C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hOp : Need.artificialv4_opnorm_kernel PF C)
    (hcr : M.central_row_bounds_static PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hFaDiff : Need.geomprepv4_Fa_diff ν C)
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
          let fC4 := rawRowKernel PF ρ y s₀ s hβs
            (fun t x => -(y.k t * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x))
            (fun t x => -(y.k t * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x))
          let fC5 := rawRowKernel PF ρ y s₀ s hβs
            (fun t x => -((derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t) *
              (refFaU ν (y.β t) x - refFaU ν (y.β s) x)))
            (fun t x => -((derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t) *
              (refFaV ν (y.β t) x - refFaV ν (y.β s) x)))
          (IntegrableOn fC4 (Icc s₀ S) ∧
            IntegrableOn (fun t => Ss.augYNorm C.M (fC4 t)) (Icc s₀ S) ∧
            IntegrableOn (fun t => ‖(fC4 t).1‖) (Icc s₀ S) ∧
            (∫ t in Icc s₀ S, Ss.augYNorm C.M (fC4 t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
            (∫ t in Icc s₀ S, ‖(fC4 t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs) ∧
          (IntegrableOn fC5 (Icc s₀ S) ∧
            IntegrableOn (fun t => Ss.augYNorm C.M (fC5 t)) (Icc s₀ S) ∧
            IntegrableOn (fun t => ‖(fC5 t).1‖) (Icc s₀ S) ∧
            (∫ t in Icc s₀ S, Ss.augYNorm C.M (fC5 t)) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
            (∫ t in Icc s₀ S, ‖(fC5 t).1‖) ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  obtain ⟨σop, βop, NqOp, hσop_pos, hβop_min, hop⟩ := hOp
  have hcols' := hcols; obtain ⟨Ncol, βcol, _, hcol⟩ := hcols'
  obtain ⟨NFaD, βFaD, _, hFaD⟩ := hFaDiff
  have hP34' := hP34; obtain ⟨N34, _, β34, _, _, _, _, h34_g, _, _, _, _⟩ := hP34'
  obtain ⟨βreg, _, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨C_e, βsc, hCe_pos, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨Cnear, _, βsp0, hCnear1, _, _, hsp0⟩ := chart_speed_two_sided_of_gauge (ρ := ρ) PF.hν1 PF.hν2 C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨Cv, βsp, hCv_pos, _, hsp⟩ := isSlowPathOnPow_exp PF.hν1 PF.hν2 hρ C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨βJ, _, hJ⟩ := factorJ_ratio_bounds PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng (show 0 < σop / 2 by positivity)
  obtain ⟨NrpP2, βrpP2, _, hrpP2⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 2
  obtain ⟨NrpB, βrpB, _, hrpB⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (1 - 2 * pExp ρ)
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  -- C4 master call (`c_C4 = 3/2 - p`)
  set c_C4 : ℝ := 3 / 2 - pExp ρ
  let N_C4in : PosPoly := ((tp.K.mul Ng).mul (M₀.mul N34)).mul (NrpP2.mul NrpB)
  obtain ⟨Nout4, βpr4, _, hpr4⟩ := prepared_row_with_proj_bound_final_le4 PF C hThm hcr hFaRows hP34 hρ hpν M₀ Ng N_C4in
    c_C4 0 1 2 le_rfl one_pos (by norm_num)
  let NC4 : PosPoly := (PosPoly.const (C_e * (M₀.coeff 0)⁻¹) (by have := M₀.pos_zero; positivity)).mul
    (Nout4.mul (NrpP2.mul NrpB))
  -- C5 master call (`t`-part `c = 1, J' = 6`) & far absorption for `s`-part (`d = deg (tp.K1 + tp.K)`)
  let NKtot : PosPoly := tp.K1.add tp.K
  let N_C5t : PosPoly := (NKtot.mul (N34.add Ncol)).mul NrpP2
  obtain ⟨Nout5, βpr5, _, hpr5⟩ := prepared_row_with_proj_bound_final_le4 PF C hThm hcr hFaRows hP34 hρ hpν M₀ Ng N_C5t
    1 0 6 1 le_rfl (by norm_num) (by norm_num)
  obtain ⟨C_J, hCJ_pos, hAbs_J⟩ := Dyn.V.slowPath_far_absorption_const (p := pExp ρ)
    (k := (Ng.deg : ℝ) + 4) (Cv := Cv) (η := σop / 2) (D := 0) (d := (NKtot.deg : ℝ)) (J' := 6)
    (by linarith only [hp1]) (by positivity) hCv_pos (by positivity) le_rfl (Nat.cast_nonneg _) (by norm_num)
  set CKtot : ℝ := (∑ j ∈ Finset.range (NKtot.deg + 1), NKtot.coeff j) + 1
  have hCKtot_pos : 0 < CKtot := by
    have hnn : 0 ≤ ∑ j ∈ Finset.range (NKtot.deg + 1), NKtot.coeff j := Finset.sum_nonneg fun j _ => NKtot.nonneg j
    linarith only [hnn]
  let NKtot_near : PosPoly := (PosPoly.const (Cnear * (2 : ℝ) ^ NKtot.deg) (by positivity)).mul NKtot
  let NC5_near : PosPoly := ((PosPoly.const (8 * Cnear) (by positivity)).mul (NKtot_near.mul NFaD)).mul (NqOp 1)
  let NC5_fart : PosPoly := (Nout5.mul NrpP2).mul (PosPoly.const (M₀.coeff 0)⁻¹ (inv_pos.mpr M₀.pos_zero))
  let NC5_fars : PosPoly := (PosPoly.const (CKtot * C_J * (M₀.coeff 0)⁻¹) (by have := M₀.pos_zero; positivity)).mul (N34.mul (NqOp 0))
  let NC5 : PosPoly := NC5_near.add (NC5_fart.add NC5_fars)
  let Nfin : PosPoly := NC4.add NC5
  set βstar : ℝ := max (max (max (max βop βcol) (max βFaD β34)) (max (max βreg βsc) (max βsp0 βsp)))
    (max (max (max βJ βrpP2) (max βrpB βF)) (max (max βC (max βpr4 βpr5)) 16))
  have hβstar_min : βmin ≤ βstar :=
    hβop_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  set as := refA ν (y.β s); set Ps := refP ν (y.β s)
  set Δs := deltaScale M₀ ρ as (y.β s); set Js := y.factorJ ν ρ s₀ s
  set Ds := PF.coupled (y.β s) hβs; set Ss := PF.five (y.β s) hβs
  have hFs := hF (y.β s) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))) ν hν
  have has50 : 50000 ≤ as := hFs.1
  have has1 : 1 ≤ as := by linarith only [has50]
  have has0 : 0 < as := by linarith only [has50]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hBs0 : 0 < (y.state s).B ρ := Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (hctx.K_pos s hs))) _
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀
    (fun t ht => (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))
    hH1 hH2 hH3 hTube
  have hsc_all := hsc y s₀ S hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1
  have hsp0_all := hsp0 y s₀ S hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1
  have hpath1 := hsp 0 y s₀ S hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1
  have hJ_s := hJ y s₀ S hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 s hs
  obtain ⟨kY, kX, hk_nn, hk_mom, hk_op⟩ := hop (y.β s) hβs
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
  have hcut_nn : ∀ t ∈ Icc s₀ S, 0 ≤ cutPoint C.Kin (refP ν (y.β t)) ∧ 0 ≤ cutPoint C.Kout (refP ν (y.β t)) := fun t ht => by
    have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
    have hPt8 : 10 ^ 8 ≤ refP ν (y.β t) := hFt.2.2.2.1
    have hPt0 : 0 < refP ν (y.β t) := by linarith only [hPt8]
    have hlogP8 : 8 ≤ Real.log (refP ν (y.β t)) := by
      have h1' : Real.exp 8 ≤ refP ν (y.β t) := by
        have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
        have := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num : 8 ≠ 0)
        rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hPt8]
      have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
    have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
    have hKout1 : 1 ≤ C.Kout := hKin1.trans C.Kin_le_Kout
    constructor
    · unfold cutPoint
      linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] : 0 ≤ C.Kin * Real.log (refP ν (y.β t)) - innerC0) hPt0.le]
    · unfold cutPoint
      linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKout1, hlogP8] : 0 ≤ C.Kout * Real.log (refP ν (y.β t)) - innerC0) hPt0.le]
  have hθ_eP : (y.state s).speedE ν ρ * Ps ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_e_P (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hθ_Pp : Ps ^ (-pExp ρ) ≤ thetaCore ν ρ M₀ H' (y.state s) :=
    thetaCore_ge_P_neg_p (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hfc1 : 1 ≤ tp.frakC as := (frakC_bounds tp has0.le).1
  have hNC4_le : NC4.eval as ≤ Nfin.eval as :=
    (le_add_of_nonneg_right (NC5.eval_nonneg has0.le)).trans_eq (PosPoly.eval_add NC4 NC5 as).symm
  have hNC5_le : NC5.eval as ≤ Nfin.eval as :=
    (le_add_of_nonneg_left (NC4.eval_nonneg has0.le)).trans_eq (PosPoly.eval_add NC4 NC5 as).symm
  constructor
  · -- **Row C4 (`-k̄_t e_t Ḟ_{a,t}`)**: clone of A7 using `(T4a)` and `prepared_row_with_proj_bound` raw `.1`
    let Gu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then -(y.k t * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x) else 0
    let Gv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then -(y.k t * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x) else 0
    have hGu_m : Measurable (Function.uncurry Gu) := by
      have heq : Function.uncurry Gu = fun p => -(((if p.1 ∈ Icc s₀ S then y.k p.1 else 0) *
          (if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0)) * (if p.1 ∈ Icc s₀ S then refFaDotU ν (y.β p.1) p.2 else 0)) := by
        ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
        · simp only [Function.uncurry, Gu, ite_eq_left ht]
        · simp only [Function.uncurry, Gu, ite_eq_right ht, mul_zero, neg_zero]
      rw [heq]; exact (((hreg_all.hm_k.comp measurable_fst).mul (hreg_all.hm_e.comp measurable_fst)).mul hreg_all.hm_FaDotU).neg
    have hGv_m : Measurable (Function.uncurry Gv) := by
      have heq : Function.uncurry Gv = fun p => -(((if p.1 ∈ Icc s₀ S then y.k p.1 else 0) *
          (if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0)) * (if p.1 ∈ Icc s₀ S then refFaDotV ν (y.β p.1) p.2 else 0)) := by
        ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
        · simp only [Function.uncurry, Gv, ite_eq_left ht]
        · simp only [Function.uncurry, Gv, ite_eq_right ht, mul_zero, neg_zero]
      rw [heq]; exact (((hreg_all.hm_k.comp measurable_fst).mul (hreg_all.hm_e.comp measurable_fst)).mul hreg_all.hm_FaDotV).neg
    have hG_bds : ∀ t ∈ Icc s₀ S,
        let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
        prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_C4in.eval at' * Real.exp (c_C4 * at') ∧
        ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_C4in.eval at' * Real.exp (c_C4 * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 2 := fun t ht => by
      have hβt := hβ_min t ht
      set at' := refA ν (y.β t); set Pt := refP ν (y.β t)
      have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
      have hat0 : 0 < at' := by linarith only [hFt.1]
      have hPt0 : 0 < Pt := by linarith only [hFt.2.2.2.1]
      have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))]
      have hg_t := h34_g (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))
      have hk_hi : |y.k t| ≤ tp.K.eval at' * deltaScale M₀ ρ at' (y.β t) := (hTube t ht hβt).2.2.2.2.1
      have he_nn : 0 ≤ (y.state t).speedE ν ρ := (hH1 t ht).2.2.1
      have he_hi : (y.state t).speedE ν ρ ≤ Ng.eval at' * (y.β t) ^ (-pExp ρ) := (hH1 t ht).2.2.2.1
      have hpow_exp : Pt ^ 2 * (y.β t) ^ (1 - 2 * pExp ρ) ≤ NrpP2.eval at' * NrpB.eval at' * Real.exp (c_C4 * at') := by
        have h1 := (hrpP2 (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))).2.2.1
        rw [show Pt ^ (2 : ℝ) = Pt ^ 2 by norm_cast] at h1
        have h2 := (hrpB (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))).1
        have hexp : Real.exp ((2 / 2 : ℝ) * at') * Real.exp (((1 - 2 * pExp ρ) / 2) * at') = Real.exp (c_C4 * at') := by
          rw [← Real.exp_add]; congr 1; dsimp only [c_C4]; ring
        exact (mul_le_mul h1 h2 (Real.rpow_nonneg hβt0.le _) (mul_nonneg (NrpP2.eval_nonneg hat0.le) (Real.exp_pos _).le)).trans_eq
          (by rw [← hexp]; ring)
      have hke_bd : |-(y.k t * (y.state t).speedE ν ρ * Pt ^ 2)| ≤
          (tp.K.eval at' * Ng.eval at' * M₀.eval at') * (NrpP2.eval at' * NrpB.eval at') * Real.exp (c_C4 * at') := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg he_nn, abs_of_pos (sq_pos_of_pos hPt0)]
        have hΔ_nn : 0 ≤ deltaScale M₀ ρ at' (y.β t) := by unfold deltaScale; have := M₀.eval_nonneg hat0.le; positivity
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hk_hi he_hi he_nn (mul_nonneg (tp.K.eval_nonneg hat0.le) hΔ_nn)) (sq_nonneg Pt)
        have hrew : tp.K.eval at' * deltaScale M₀ ρ at' (y.β t) * (Ng.eval at' * (y.β t) ^ (-pExp ρ)) * Pt ^ 2 =
            (tp.K.eval at' * Ng.eval at' * M₀.eval at') * (Pt ^ 2 * (y.β t) ^ (1 - 2 * pExp ρ)) := by
          unfold deltaScale
          have hp : (y.β t) ^ (1 - pExp ρ) * (y.β t) ^ (-pExp ρ) = (y.β t) ^ (1 - 2 * pExp ρ) := by
            rw [← Real.rpow_add hβt0]; congr 1; ring
          calc tp.K.eval at' * (M₀.eval at' * (y.β t) ^ (1 - pExp ρ)) * (Ng.eval at' * (y.β t) ^ (-pExp ρ)) * Pt ^ 2
              = (tp.K.eval at' * Ng.eval at' * M₀.eval at') * (Pt ^ 2 * ((y.β t) ^ (1 - pExp ρ) * (y.β t) ^ (-pExp ρ))) := by ring
            _ = _ := by rw [hp]
        rw [hrew] at h1
        exact h1.trans (by
          have hA := mul_le_mul_of_nonneg_left hpow_exp (show 0 ≤ tp.K.eval at' * Ng.eval at' * M₀.eval at' by
            have := tp.K.eval_nonneg hat0.le; have := Ng.eval_nonneg hat0.le; have := M₀.eval_nonneg hat0.le; positivity)
          linarith only [hA])
      have hNin_eq : N_C4in.eval at' = tp.K.eval at' * Ng.eval at' * (M₀.eval at' * N34.eval at') * (NrpP2.eval at' * NrpB.eval at') := by
        dsimp only [N_C4in]; simp only [PosPoly.eval_mul]
      have hGu_eq : Gu t = fun x => -(y.k t * (y.state t).speedE ν ρ * Pt ^ 2) * (refFaDotU ν (y.β t) x / Pt ^ 2) := by
        funext x; dsimp only [Gu]; rw [ite_eq_left ht]; field_simp [hPt0.ne']
      have hGv_eq : Gv t = fun x => -(y.k t * (y.state t).speedE ν ρ * Pt ^ 2) * (refFaDotV ν (y.β t) x / Pt ^ 2) := by
        funext x; dsimp only [Gv]; rw [ite_eq_left ht]; field_simp [hPt0.ne']
      have hfin : IsPrepFinite Pt C.Jsp C.Kin (fun x => refFaDotU ν (y.β t) x / Pt ^ 2) (fun x => refFaDotV ν (y.β t) x / Pt ^ 2) :=
        isPrepFinite_of_poly_bound (k := 2) (N34.eval_nonneg hat0.le) (by norm_num; linarith only [C.hJsp]) (hcut_nn t ht).1
          fun x hx => by
            rw [abs_div, abs_div, abs_of_pos (sq_pos_of_pos hPt0), ← add_div]
            exact (div_le_div_of_nonneg_right (hg_t.2.2 x hx) (sq_nonneg Pt)).trans_eq (by field_simp [hPt0.ne']; ring)
      constructor
      · rw [hGu_eq, hGv_eq]
        have hsm := prepFnNorm_smul_le (a := at') (H := C.H) (c := -(y.k t * (y.state t).speedE ν ρ * Pt ^ 2)) hPt0.le (hcut_nn t ht).1 hfin
        have h1 := hsm.trans (mul_le_mul hke_bd hg_t.2.1 (prepFnNorm_nonneg hPt0.le (hcut_nn t ht).1 _ _)
          (by have := tp.K.eval_nonneg hat0.le; have := Ng.eval_nonneg hat0.le; have := M₀.eval_nonneg hat0.le
              have := NrpP2.eval_nonneg hat0.le; have := NrpB.eval_nonneg hat0.le; positivity))
        rw [hNin_eq]; linarith only [h1]
      · intro x hx
        rw [hGu_eq, hGv_eq, Real.rpow_zero, mul_one, abs_mul, abs_mul, ← mul_add, abs_div, abs_div,
          abs_of_pos (sq_pos_of_pos hPt0), ← add_div]
        have hpt : (|refFaDotU ν (y.β t) x| + |refFaDotV ν (y.β t) x|) / Pt ^ 2 ≤ N34.eval at' * (1 + x) ^ 2 :=
          (div_le_div_of_nonneg_right (hg_t.2.2 x hx) (sq_nonneg Pt)).trans_eq (by field_simp [hPt0.ne']; ring)
        have h1 := mul_le_mul hke_bd hpt (by positivity)
          (by have := tp.K.eval_nonneg hat0.le; have := Ng.eval_nonneg hat0.le; have := M₀.eval_nonneg hat0.le
              have := NrpP2.eval_nonneg hat0.le; have := NrpB.eval_nonneg hat0.le; positivity)
        rw [hNin_eq]; linarith only [h1]
    have hpr_res := (hpr4 y s₀ S Gu Gv hctx.toChartPathCtx
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))))
      hH1 hGu_m hGv_m hG_bds s hs hβs).1
    let fC4 := rawRowKernel PF ρ y s₀ s hβs
      (fun t x => -(y.k t * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x))
      (fun t x => -(y.k t * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x))
    have hcongr : Set.EqOn (fun t =>
        ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ))), 0)) fC4 (Icc s₀ S) := fun t ht => by
      have h1 : Gu t = fun x => -(y.k t * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x) := by
        funext x; dsimp only [Gu]; rw [ite_eq_left ht]
      have h2 : Gv t = fun x => -(y.k t * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x) := by
        funext x; dsimp only [Gv]; rw [ite_eq_left ht]
      dsimp only [fC4, rawRowKernel]; rw [h1, h2]
    have hexp_s : Real.exp (c_C4 * as) ≤ NrpP2.eval as * NrpB.eval as * (Ps ^ 2 * (y.β s) ^ (1 - 2 * pExp ρ)) := by
      have h1 := (hrpP2 (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))).2.2.2
      rw [show Ps ^ (2 : ℝ) = Ps ^ 2 by norm_cast] at h1
      have h2 := (hrpB (y.β s) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))).2.1
      have hmul := mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg (NrpP2.eval_nonneg has0.le) (sq_nonneg Ps))
      rw [← Real.exp_add] at hmul
      have hexp_eq : (2 / 2 : ℝ) * as + ((1 - 2 * pExp ρ) / 2) * as = c_C4 * as := by dsimp only [c_C4]; ring
      rw [hexp_eq] at hmul; linarith only [hmul]
    have hM0_lo : M₀.coeff 0 ≤ M₀.eval as := by
      have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      simpa [PosPoly.eval] using Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg has0.le j)) h0
    have hscale_s : Ps * (y.β s) ^ (1 - 2 * pExp ρ) ≤ C_e * (M₀.coeff 0)⁻¹ * ((y.state s).speedE ν ρ * Ps) * Δs := by
      have hsp : (y.β s) ^ (1 - 2 * pExp ρ) = (y.β s) ^ (-pExp ρ) * (y.β s) ^ (1 - pExp ρ) := by
        rw [← Real.rpow_add hβs0]; congr 1; ring
      have hbp_e : (y.β s) ^ (-pExp ρ) ≤ C_e * (y.state s).speedE ν ρ := (hsc_all s hs).2.2.2.2.2.2.2.1
      have hβ_Δ : (y.β s) ^ (1 - pExp ρ) ≤ (M₀.coeff 0)⁻¹ * Δs := by
        unfold Δs deltaScale; rw [← mul_assoc]
        refine le_mul_of_one_le_left (Real.rpow_nonneg hβs0.le _) ?_
        rw [← div_eq_inv_mul, one_le_div M₀.pos_zero]; exact hM0_lo
      rw [hsp]
      have h1 := mul_le_mul hbp_e hβ_Δ (Real.rpow_nonneg hβs0.le _) (mul_nonneg hCe_pos.le (hH1 s hs).2.2.1)
      have h2 := mul_le_mul_of_nonneg_left h1 hPs0.le
      linarith only [h2]
    have hNC4_eq : NC4.eval as = C_e * (M₀.coeff 0)⁻¹ * (Nout4.eval as * (NrpP2.eval as * NrpB.eval as)) := by
      dsimp only [NC4]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
    have hbound_Y : Nout4.eval as * Real.exp (c_C4 * as) / Ps ≤ NC4.eval as * ((y.state s).speedE ν ρ * Ps) * Δs := by
      have h1 : Nout4.eval as * Real.exp (c_C4 * as) / Ps ≤
          Nout4.eval as * (NrpP2.eval as * NrpB.eval as) * (Ps * (y.β s) ^ (1 - 2 * pExp ρ)) := by
        have hA := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_s (Nout4.eval_nonneg has0.le)) hPs0.le
        refine hA.trans_eq ?_; field_simp [hPs0.ne']
      have h2 := mul_le_mul_of_nonneg_left hscale_s
        (show 0 ≤ Nout4.eval as * (NrpP2.eval as * NrpB.eval as) by
          have := Nout4.eval_nonneg has0.le; have := NrpP2.eval_nonneg has0.le; have := NrpB.eval_nonneg has0.le; positivity)
      rw [hNC4_eq]; linarith only [h1, h2]
    have hbound_X : Nout4.eval as * Real.exp (c_C4 * as) ≤ NC4.eval as * ((y.state s).speedE ν ρ * Ps) * Ps * Δs := by
      have h1 := mul_le_mul_of_nonneg_right hbound_Y hPs0.le
      rw [div_mul_cancel₀ _ hPs0.ne'] at h1; linarith only [h1]
    refine ⟨hpr_res.1.congr_fun hcongr measurableSet_Icc,
      hpr_res.2.1.congr_fun (fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)) measurableSet_Icc,
      hpr_res.2.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc,
      ?_, ?_⟩
    · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (Ss.augYNorm C.M) (hcongr ht)]
      refine (hpr_res.2.2.2.1.trans hbound_Y).trans ?_
      have h1 := mul_le_mul hNC4_le hθ_eP (mul_nonneg (hH1 s hs).2.2.1 hPs0.le) (Nfin.eval_nonneg has0.le)
      have h2 := le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) htc.2.2.2.2.2.2.2.2) hfc1
      exact mul_le_mul_of_nonneg_right (h1.trans h2) hΔs0.le
    · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)]
      refine (hpr_res.2.2.2.2.1.trans hbound_X).trans ?_
      have h1 := mul_le_mul hNC4_le hθ_eP (mul_nonneg (hH1 s hs).2.2.1 hPs0.le) (Nfin.eval_nonneg has0.le)
      have h2 := le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) htc.2.2.2.2.2.2.2.2) hfc1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h1.trans h2) hPs0.le) hΔs0.le
  · -- **Row C5 (`-(F_{a,t} - F_{a,s}) k̄_t'`)**: `nearSet` via `Need.geomprepv4_Fa_diff`, `farSet` split `t`-part / `s`-part
    let κ' : ℝ → ℝ := fun t => derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t
    have hκ'_m : Measurable (fun t => if t ∈ Icc s₀ S then κ' t else 0) := by
      have heq : (fun t => if t ∈ Icc s₀ S then κ' t else 0) = fun t =>
          (if t ∈ Icc s₀ S then derivWithin y.k (Icc s₀ S) t else 0) -
          (if t ∈ Icc s₀ S then (y.state t).eps ν ρ else 0) * (if t ∈ Icc s₀ S then y.k t else 0) := by
        ext t; by_cases ht : t ∈ Icc s₀ S
        · simp only [κ', ite_eq_left ht]
        · simp only [κ', ite_eq_right ht, mul_zero, sub_self]
      rw [heq]; exact hreg_all.hm_k'.sub (hreg_all.hm_ε.mul hreg_all.hm_k)
    have hκ'_bd : ∀ t ∈ Icc s₀ S, |κ' t| ≤ NKtot.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := fun t ht => by
      have hβt := hβ_min t ht
      set at' := refA ν (y.β t); set Δt := deltaScale M₀ ρ at' (y.β t)
      have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
      have hε_nn : 0 ≤ (y.state t).eps ν ρ := add_nonneg (hH1 t ht).2.2.1 (mul_nonneg (Real.exp_pos _).le hFt.2.2.2.2.2.2.2.1.le)
      have hε_1 : (y.state t).eps ν ρ ≤ 1 := (hsc_all t ht).2.2.2.2.2.2.1
      have hk1 : |derivWithin y.k (Icc s₀ S) t| ≤ tp.K1.eval at' * Δt := (hTube t ht hβt).2.2.2.2.2.1
      have hk0 : |y.k t| ≤ tp.K.eval at' * Δt := (hTube t ht hβt).2.2.2.2.1
      have htri := abs_sub (derivWithin y.k (Icc s₀ S) t) ((y.state t).eps ν ρ * y.k t)
      rw [abs_mul, abs_of_nonneg hε_nn] at htri
      have h2 := (mul_le_of_le_one_left (abs_nonneg (y.k t)) hε_1).trans hk0
      dsimp only [κ', NKtot]; rw [PosPoly.eval_add]; linarith only [htri, hk1, h2]
    have hca : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ S) := fun t ht => by
      obtain ⟨_, _, _, _, da, _, _, _, _, _, _, _, _⟩ :=
        hC (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
      exact da.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
    have hceps : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) := by
      refine chartPathCtx_continuousOn_eps hctx.toChartPathCtx (fun β hβ' => ?_) (fun t ht =>
        (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))
      obtain ⟨_, _, _, _, da, _, _, _, _, dμ, _, _, _⟩ := hC β hβ' ν hν
      exact ⟨da.continuousAt, dμ.continuousAt⟩
    have hcJ : ContinuousOn (fun t => y.factorJ ν ρ s₀ t) (Icc s₀ S) := fun t ht =>
      (chartPathCtx_hasDerivWithinAt_factorJ hctx.s₀_lt_s₁ hceps ht).continuousWithinAt
    -- 1. `t`-part `f_t` (`-(κ' t * Fa_t)`) via `prepared_row_with_proj_bound` raw `.1`
    let Gu_t : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then -(κ' t * refFaU ν (y.β t) x) else 0
    let Gv_t : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ S then -(κ' t * refFaV ν (y.β t) x) else 0
    have hGu_t_m : Measurable (Function.uncurry Gu_t) := by
      have heq : Function.uncurry Gu_t = fun p => -((if p.1 ∈ Icc s₀ S then κ' p.1 else 0) *
          (if p.1 ∈ Icc s₀ S then refFaU ν (y.β p.1) p.2 else 0)) := by
        ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
        · simp only [Function.uncurry, Gu_t, ite_eq_left ht]
        · simp only [Function.uncurry, Gu_t, ite_eq_right ht, zero_mul, neg_zero]
      rw [heq]; exact ((hκ'_m.comp measurable_fst).mul hreg_all.hm_FaU).neg
    have hGv_t_m : Measurable (Function.uncurry Gv_t) := by
      have heq : Function.uncurry Gv_t = fun p => -((if p.1 ∈ Icc s₀ S then κ' p.1 else 0) *
          (if p.1 ∈ Icc s₀ S then refFaV ν (y.β p.1) p.2 else 0)) := by
        ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
        · simp only [Function.uncurry, Gv_t, ite_eq_left ht]
        · simp only [Function.uncurry, Gv_t, ite_eq_right ht, zero_mul, neg_zero]
      rw [heq]; exact ((hκ'_m.comp measurable_fst).mul hreg_all.hm_FaV).neg
    have hGt_bds : ∀ t ∈ Icc s₀ S,
        let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
        prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu_t t) (Gv_t t) ≤ N_C5t.eval at' * Real.exp (1 * at') ∧
        ∀ x ≥ 0, |Gu_t t x| + |Gv_t t x| ≤ N_C5t.eval at' * Real.exp (1 * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 1 := fun t ht => by
      have hβt := hβ_min t ht
      set at' := refA ν (y.β t); set Pt := refP ν (y.β t)
      have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
      have hat0 : 0 < at' := by linarith only [hFt.1]
      have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
      have hPt1 : 1 ≤ Pt := by linarith only [hPt8]
      have hPt0 : 0 < Pt := by linarith only [hPt8]
      have hκ_le : |κ' t| ≤ NKtot.eval at' := (hκ'_bd t ht).trans (mul_le_of_le_one_right (NKtot.eval_nonneg hat0.le) (hsc_all t ht).2.2.2.2.1)
      have hP2_exp : Pt ^ 2 ≤ NrpP2.eval at' * Real.exp (1 * at') := by
        have h1 := (hrpP2 (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))).2.2.1
        rw [show Pt ^ (2 : ℝ) = Pt ^ 2 by norm_cast, show (2 / 2 : ℝ) = 1 by norm_num] at h1; exact h1
      have hcol_t := (hcol (y.β t) hβt ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))).2.1
      have hg_t := h34_g (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))
      have hfin_Fa : IsPrepFinite Pt C.Jsp C.Kin (fun x => refFaU ν (y.β t) x / Pt ^ 2) (fun x => refFaV ν (y.β t) x / Pt ^ 2) :=
        isPrepFinite_of_poly_bound (k := 1) (Ncol.eval_nonneg hat0.le) (by norm_num; linarith only [C.hJsp]) (hcut_nn t ht).1
          fun x hx => by
            rw [abs_div, abs_div, abs_of_pos (sq_pos_of_pos hPt0), ← add_div, pow_one]
            refine (div_le_div_of_nonneg_right (hcol_t x hx) (sq_nonneg Pt)).trans ?_
            have hP12 : Pt ≤ Pt ^ 2 := by nlinarith only [hPt1]
            rw [div_le_iff₀ (sq_pos_of_pos hPt0)]
            have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP12 (Ncol.eval_nonneg hat0.le)) (by linarith only [hx] : 0 ≤ 1 + x)
            linarith only [hA]
      have hGu_eq : Gu_t t = fun x => (-(κ' t * Pt ^ 2)) * (refFaU ν (y.β t) x / Pt ^ 2) := by
        funext x; dsimp only [Gu_t]; rw [ite_eq_left ht]; field_simp [hPt0.ne']
      have hGv_eq : Gv_t t = fun x => (-(κ' t * Pt ^ 2)) * (refFaV ν (y.β t) x / Pt ^ 2) := by
        funext x; dsimp only [Gv_t]; rw [ite_eq_left ht]; field_simp [hPt0.ne']
      have hN5_eq : N_C5t.eval at' = NKtot.eval at' * (N34.eval at' + Ncol.eval at') * NrpP2.eval at' := by
        dsimp only [N_C5t]; simp only [PosPoly.eval_mul, PosPoly.eval_add]
      have hN34_nn := N34.eval_nonneg hat0.le; have hNc_nn := Ncol.eval_nonneg hat0.le
      have hNK_nn := NKtot.eval_nonneg hat0.le; have hNrp_nn := NrpP2.eval_nonneg hat0.le
      constructor
      · rw [hGu_eq, hGv_eq]
        have hsm := prepFnNorm_smul_le (a := at') (H := C.H) (c := -(κ' t * Pt ^ 2)) hPt0.le (hcut_nn t ht).1 hfin_Fa
        rw [abs_neg, abs_mul, abs_of_pos (sq_pos_of_pos hPt0)] at hsm
        have h1 := mul_le_mul hκ_le hP2_exp (sq_nonneg Pt) hNK_nn
        have h2 := hsm.trans (mul_le_mul h1 hg_t.1 (prepFnNorm_nonneg hPt0.le (hcut_nn t ht).1 _ _) (by positivity))
        rw [hN5_eq]
        have hnn : 0 ≤ NKtot.eval at' * Ncol.eval at' * NrpP2.eval at' * Real.exp (1 * at') := by positivity
        linarith only [h2, hnn]
      · intro x hx
        rw [Real.rpow_zero, mul_one, pow_one]
        dsimp only [Gu_t, Gv_t]; rw [ite_eq_left ht, ite_eq_left ht, abs_neg, abs_neg, abs_mul, abs_mul, ← mul_add]
        have hP12 : Pt ≤ Pt ^ 2 := by nlinarith only [hPt1]
        have h1 := mul_le_mul hκ_le ((hcol_t x hx).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hP12.trans hP2_exp) hNc_nn) (by linarith only [hx])))
          (add_nonneg (abs_nonneg _) (abs_nonneg _)) hNK_nn
        rw [hN5_eq]
        have hnn : 0 ≤ NKtot.eval at' * N34.eval at' * NrpP2.eval at' * Real.exp (1 * at') * (1 + x) := by positivity
        linarith only [h1, hnn]
    have hpr_t := (hpr5 y s₀ S Gu_t Gv_t hctx.toChartPathCtx
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))))
      hH1 hGu_t_m hGv_t_m hGt_bds s hs hβs).1
    -- 2. `s`-part `f_s` (`κ' t * Fa_s`) via `Need.artificialv4_opnorm_kernel` (`q = 0`)
    have hFaUs_m : Measurable (refFaU ν (y.β s)) := by
      have heq : (fun x => if s ∈ Icc s₀ S then refFaU ν (y.β s) x else 0) = refFaU ν (y.β s) := by funext x; rw [ite_eq_left hs]
      exact heq ▸ (hreg_all.hm_FaU.comp (measurable_const.prodMk measurable_id))
    have hFaVs_m : Measurable (refFaV ν (y.β s)) := by
      have heq : (fun x => if s ∈ Icc s₀ S then refFaV ν (y.β s) x else 0) = refFaV ν (y.β s) := by funext x; rw [ite_eq_left hs]
      exact heq ▸ (hreg_all.hm_FaV.comp (measurable_const.prodMk measurable_id))
    have hcol_s := (hcol (y.β s) hβs ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))).2.1
    have hg_s := h34_g (y.β s) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
    have hFas_memU : MemLp (fun x => (refFaU ν (y.β s) x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := Ncol.eval as * Ps) has0 1 hFaUs_m
        fun x hx => by rw [pow_one]; linarith only [hcol_s x hx, abs_nonneg (refFaV ν (y.β s) x)]
    have hFas_memV : MemLp (fun x => (refFaV ν (y.β s) x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := Ncol.eval as * Ps) has0 1 hFaVs_m
        fun x hx => by rw [pow_one]; linarith only [hcol_s x hx, abs_nonneg (refFaU ν (y.β s) x)]
    have hFas_fin_in : IsPrepFinite Ps C.Jsp C.Kin (refFaU ν (y.β s)) (refFaV ν (y.β s)) :=
      isPrepFinite_of_poly_bound (k := 1) (mul_nonneg (Ncol.eval_nonneg has0.le) hPs0.le)
        (by norm_num; linarith only [C.hJsp]) (hcut_nn s hs).1 fun x hx => by rw [pow_one]; exact hcol_s x hx
    have hFas_fin_out : IsPrepFinite Ps C.Jsp C.Kout (refFaU ν (y.β s)) (refFaV ν (y.β s)) :=
      isPrepFinite_of_poly_bound (k := 1) (mul_nonneg (Ncol.eval_nonneg has0.le) hPs0.le)
        (by norm_num; linarith only [C.hJsp]) (hcut_nn s hs).2 fun x hx => by rw [pow_one]; exact hcol_s x hx
    have hFas_prep_out : prepFnNorm as Ps C.H C.Jsp C.Kout (refFaU ν (y.β s)) (refFaV ν (y.β s)) ≤ N34.eval as * Ps ^ 2 := by
      have hfin_d : IsPrepFinite Ps C.Jsp C.Kin (fun x => refFaU ν (y.β s) x / Ps ^ 2) (fun x => refFaV ν (y.β s) x / Ps ^ 2) :=
        isPrepFinite_of_poly_bound (k := 1) (Ncol.eval_nonneg has0.le) (by norm_num; linarith only [C.hJsp]) (hcut_nn s hs).1
          fun x hx => by
            rw [abs_div, abs_div, abs_of_pos (sq_pos_of_pos hPs0), ← add_div, pow_one]
            refine (div_le_div_of_nonneg_right (hcol_s x hx) (sq_nonneg Ps)).trans ?_
            have hP12 : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
            rw [div_le_iff₀ (sq_pos_of_pos hPs0)]
            have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP12 (Ncol.eval_nonneg has0.le)) (by linarith only [hx] : 0 ≤ 1 + x)
            linarith only [hA]
      have hrewU : refFaU ν (y.β s) = fun x => Ps ^ 2 * (refFaU ν (y.β s) x / Ps ^ 2) := by funext x; field_simp [hPs0.ne']
      have hrewV : refFaV ν (y.β s) = fun x => Ps ^ 2 * (refFaV ν (y.β s) x / Ps ^ 2) := by funext x; field_simp [hPs0.ne']
      have hin : prepFnNorm as Ps C.H C.Jsp C.Kin (refFaU ν (y.β s)) (refFaV ν (y.β s)) ≤ N34.eval as * Ps ^ 2 := by
        conv_lhs => rw [hrewU, hrewV]
        have hsm := prepFnNorm_smul_le (a := as) (H := C.H) (c := Ps ^ 2) hPs0.le (hcut_nn s hs).1 hfin_d
        rw [abs_of_pos (sq_pos_of_pos hPs0)] at hsm
        exact hsm.trans ((mul_le_mul_of_nonneg_left hg_s.1 (sq_nonneg Ps)).trans_eq (by ring))
      exact (prepFnNorm_mono_cut hPs1 C.Kin_le_Kout (isPrepFinite_bddAbove_2 hFas_fin_in)).trans hin
    set FaH : H2Space as := (R10.toLpOU as (fun x => (refFaU ν (y.β s) x : ℂ)), R10.toLpOU as (fun x => (refFaV ν (y.β s) x : ℂ)))
    have hFas_op : ∀ τ : ℝ, Ss.augYNorm C.M (Ss.splitKernel τ (FaH, 0)) ≤ kY τ * (N34.eval as * Ps ^ 2) ∧
        ‖(Ss.splitKernel τ (FaH, 0)).1‖ ≤ kX τ * (N34.eval as * Ps ^ 2) := fun τ => by
      have h1 := hk_op τ FaH (refFaU ν (y.β s)) (refFaV ν (y.β s)) hFaUs_m hFaVs_m hFas_fin_out
        (by dsimp only [FaH]; rw [R10.toLpOU_eq_of_memLp hFas_memU]; exact hFas_memU.coeFn_toLp)
        (by dsimp only [FaH]; rw [R10.toLpOU_eq_of_memLp hFas_memV]; exact hFas_memV.coeFn_toLp)
      exact ⟨h1.1.trans (mul_le_mul_of_nonneg_left hFas_prep_out (hk_nn τ).1),
        h1.2.trans (mul_le_mul_of_nonneg_left hFas_prep_out (hk_nn τ).2)⟩
    let f_s : ℝ → AugSpace as := fun t => (((Js / y.factorJ ν ρ s₀ t * κ' t : ℝ)) : ℂ) • Ss.splitKernel (s - t) (FaH, 0)
    have hPhi_dom : ∀ j ∈ unstableModes, Ss.PhiAug j ∈ SemigroupReal.augDom Ds.ha := fun j _ =>
      Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ (Ss.phi j).2 (Submodule.smul_mem _ _ Ss.hFa_dom), Submodule.mem_top⟩
    have hne_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), s - t ≠ 0 := by
      have hsing : volume ({s} : Set ℝ) = 0 := Real.volume_singleton
      have h1 : ∀ᵐ t ∂volume, t ∉ ({s} : Set ℝ) := by rw [ae_iff]; simp [hsing]
      filter_upwards [ae_restrict_of_ae h1] with t ht hst; exact ht (by simp [sub_eq_zero.mp hst])
    have hfs_m : AEStronglyMeasurable f_s (volume.restrict (Icc s₀ S)) := by
      have hsc : AEStronglyMeasurable (fun t => (((Js / y.factorJ ν ρ s₀ t * κ' t : ℝ)) : ℂ)) (volume.restrict (Icc s₀ S)) := by
        have hkm : AEStronglyMeasurable κ' (volume.restrict (Icc s₀ S)) :=
          hκ'_m.aestronglyMeasurable.congr (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; rw [ite_eq_left ht])
        exact Complex.continuous_ofReal.comp_aestronglyMeasurable
          (((continuousOn_const.div hcJ fun t _ => (Real.exp_pos _).ne').aestronglyMeasurable measurableSet_Icc).mul hkm)
      exact hsc.smul (aestronglyMeasurable_splitKernel_of Ss s measurableSet_Icc aestronglyMeasurable_const)
    have hfs_dom_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), R10.pairFormDomain Ds.ha (f_s t).1 := by
      filter_upwards [hne_ae] with t hne; exact (splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _
    have hfs_Y_m := aestronglyMeasurable_augYNorm_of_aestronglyMeasurable Ss C
      (by linarith only [hPs8]) (by linarith only [hPs8, innerC0_bounds.2]) hfs_m hfs_dom_ae
    have hfs_X_m : AEStronglyMeasurable (fun t => ‖(f_s t).1‖) (volume.restrict (Icc s₀ S)) :=
      (continuous_fst.comp_aestronglyMeasurable hfs_m).norm
    have hκ'_near : ∀ t ∈ Icc s₀ S, |refA ν (y.β t) - as| ≤ 1 → |κ' t| ≤ NKtot_near.eval as * Δs := fun t ht hnear => by
      set at' := refA ν (y.β t); set Δt := deltaScale M₀ ρ at' (y.β t)
      have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
      have hat0 : 0 < at' := by linarith only [hFt.1]
      have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))]
      have hΔt0 : 0 < Δt := mul_pos (PosPoly.eval_pos M₀ hat0.le) (Real.rpow_pos_of_pos hβt0 _)
      have h1 : NKtot.eval at' ≤ (2 : ℝ) ^ NKtot.deg * NKtot.eval as :=
        (NKtot.eval_mono hat0.le (by linarith only [(abs_le.mp hnear).2])).trans (posPoly_eval_add_one_le NKtot has1)
      have h2 : Δt ≤ Cnear * Δs := (hsp0_all.2.2.2.2.1 s hs t ht hnear).2.2.2.1
      have hN_eq : NKtot_near.eval as = Cnear * (2 : ℝ) ^ NKtot.deg * NKtot.eval as := by
        dsimp only [NKtot_near]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
      rw [hN_eq]
      have hmul := mul_le_mul h1 h2 hΔt0.le (by have := NKtot.eval_nonneg has0.le; positivity)
      exact (hκ'_bd t ht).trans (by linarith only [hmul])
    have hκ'_far_sc : ∀ t ∈ Icc s₀ S, 1 < |refA ν (y.β t) - as| →
        Js / y.factorJ ν ρ s₀ t * |κ' t| ≤ (CKtot * C_J * Ps ^ (-6 : ℝ)) * Real.exp (σop * as * |s - t|) := fun t ht hfar => by
      set at' := refA ν (y.β t)
      have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
      have hat50 : 50000 ≤ at' := hFt.1
      have hat0 : 0 < at' := by linarith only [hat50]
      have hκ_le : |κ' t| ≤ CKtot * (1 + max as at') ^ NKtot.deg := by
        have h1 : |κ' t| ≤ NKtot.eval at' := (hκ'_bd t ht).trans (mul_le_of_le_one_right (NKtot.eval_nonneg hat0.le) (hsc_all t ht).2.2.2.2.1)
        have h2 : NKtot.eval at' ≤ (∑ j ∈ Finset.range (NKtot.deg + 1), NKtot.coeff j) * (1 + at') ^ NKtot.deg := by
          unfold PosPoly.eval; rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j hj => ?_
          have hjd : j ≤ NKtot.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hpow : at' ^ j ≤ (1 + at') ^ NKtot.deg :=
            (pow_le_pow_left₀ hat0.le (by linarith only [hat0]) j).trans (pow_le_pow_right₀ (by linarith only [hat0]) hjd)
          exact mul_le_mul_of_nonneg_left hpow (NKtot.nonneg j)
        have h3 : (1 + at') ^ NKtot.deg ≤ (1 + max as at') ^ NKtot.deg :=
          pow_le_pow_left₀ (by linarith only [hat0]) (by linarith only [le_max_right as at']) _
        have hsum_le : ∑ j ∈ Finset.range (NKtot.deg + 1), NKtot.coeff j ≤ CKtot := by dsimp only [CKtot]; linarith
        exact h1.trans (h2.trans (mul_le_mul hsum_le h3 (pow_nonneg (by linarith only [hat0]) _) hCKtot_pos.le))
      have habs := hAbs_J hρ rfl hpath1 hs ht (by linarith only [has50]) (by linarith only [hat50]) hfar
      rw [Real.rpow_natCast, zero_mul, Real.exp_zero, mul_one] at habs
      have hexp_sp : Real.exp (σop / 2 * as * |s - t|) = Real.exp (σop * as * |s - t|) * Real.exp (-(σop / 2 * as * |s - t|)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h1 := mul_le_mul (hJ_s t ht).2.1 hκ_le (abs_nonneg _) (Real.exp_pos _).le
      rw [hexp_sp] at h1
      calc Js / y.factorJ ν ρ s₀ t * |κ' t|
          ≤ CKtot * (Real.exp (-(σop / 2 * as * |s - t|)) * (1 + max as at') ^ NKtot.deg) * Real.exp (σop * as * |s - t|) := by
            linarith only [h1]
        _ ≤ CKtot * (C_J * Ps ^ (-6 : ℝ)) * Real.exp (σop * as * |s - t|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hCKtot_pos.le) (Real.exp_pos _).le
        _ = (CKtot * C_J * Ps ^ (-6 : ℝ)) * Real.exp (σop * as * |s - t|) := by ring
    have hκ'_glob_sc : ∀ t ∈ Icc s₀ S,
        Js / y.factorJ ν ρ s₀ t * |κ' t| ≤ (8 * NKtot_near.eval as * Δs + CKtot * C_J * Ps ^ (-6 : ℝ)) * Real.exp (σop * as * |s - t|) := fun t ht => by
      rcases le_or_gt |refA ν (y.β t) - as| 1 with hnear | hfar
      · have h1 := mul_le_mul ((hJ_s t ht).2.2.1 hnear) (hκ'_near t ht hnear) (abs_nonneg _) (by norm_num)
        have h2 := le_mul_of_one_le_right (show 0 ≤ 8 * NKtot_near.eval as * Δs by have := NKtot_near.eval_nonneg has0.le; positivity)
          (Real.one_le_exp (show 0 ≤ σop * as * |s - t| by positivity))
        have hnn : 0 ≤ CKtot * C_J * Ps ^ (-6 : ℝ) * Real.exp (σop * as * |s - t|) := by positivity
        linarith only [h1, h2, hnn]
      · have h1 := hκ'_far_sc t ht hfar
        have hnn : 0 ≤ 8 * NKtot_near.eval as * Δs * Real.exp (σop * as * |s - t|) := by have := NKtot_near.eval_nonneg has0.le; positivity
        linarith only [h1, hnn]
    have hk0_Y : Integrable (fun τ => Real.exp (σop * as * |τ|) * kY τ) := by simpa [pow_zero, one_mul] using (hk_mom 0).1
    have hk0_X : Integrable (fun τ => Real.exp (σop * as * |τ|) * kX τ) := by simpa [pow_zero, one_mul] using (hk_mom 0).2.1
    have hfs_Y_int : IntegrableOn (fun t => Ss.augYNorm C.M (f_s t)) (Icc s₀ S) := by
      refine (((hk0_Y.comp_sub_left s).integrableOn (s := Icc s₀ S)).const_mul
        ((8 * NKtot_near.eval as * Δs + CKtot * C_J * Ps ^ (-6 : ℝ)) * (N34.eval as * Ps ^ 2))).mono' hfs_Y_m ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne_ae] with t ht hne
      rw [Real.norm_of_nonneg (augYNorm_nonneg_of Ss C.M _)]
      have hsc := augYNorm_smul_le_of Ss C.M (((Js / y.factorJ ν ρ s₀ t * κ' t : ℝ)) : ℂ)
        (splitKernel_mem_pairFormDomain Ss hPhi_dom hne (FaH, 0))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (hJ_s t ht).1] at hsc
      have h1 := hsc.trans (mul_le_mul (hκ'_glob_sc t ht) (hFas_op (s - t)).1 (augYNorm_nonneg_of Ss C.M _) (by have := NKtot_near.eval_nonneg has0.le; positivity))
      linarith only [h1]
    have hfs_X_int : IntegrableOn (fun t => ‖(f_s t).1‖) (Icc s₀ S) := by
      refine (((hk0_X.comp_sub_left s).integrableOn (s := Icc s₀ S)).const_mul
        ((8 * NKtot_near.eval as * Δs + CKtot * C_J * Ps ^ (-6 : ℝ)) * (N34.eval as * Ps ^ 2))).mono' hfs_X_m ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _), Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos (hJ_s t ht).1]
      have h1 := mul_le_mul (hκ'_glob_sc t ht) (hFas_op (s - t)).2 (norm_nonneg _) (by have := NKtot_near.eval_nonneg has0.le; positivity)
      linarith only [h1]
    have hfs_int := integrableOn_augSpace_of_augYNorm_and_fst Ss C.M hfs_m hfs_Y_int hfs_X_int
    -- 3. Combine `fC5 = f_t + f_s` on `Icc s₀ S`
    let fC5 := rawRowKernel PF ρ y s₀ s hβs
      (fun t x => -(κ' t * (refFaU ν (y.β t) x - refFaU ν (y.β s) x)))
      (fun t x => -(κ' t * (refFaV ν (y.β t) x - refFaV ν (y.β s) x)))
    let f_t : ℝ → AugSpace as := fun t =>
      ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
        ((R10.toLpOU as (fun x => (Gu_t t x : ℂ)), R10.toLpOU as (fun x => (Gv_t t x : ℂ))), 0)
    have hfC5_eq_add : ∀ t ∈ Icc s₀ S, fC5 t = f_t t + f_s t := fun t ht => by
      have hGu_mem : MemLp (fun x => (Gu_t t x : ℂ)) 2 (ouMeasure as) :=
        memLp_ouMeasure_of_poly_bound (M := N_C5t.eval (refA ν (y.β t)) * Real.exp (1 * refA ν (y.β t))) has0 1
          (hGu_t_m.comp (measurable_const.prodMk measurable_id))
          fun x hx => by have := (hGt_bds t ht).2 x hx; rw [Real.rpow_zero, mul_one] at this; linarith only [this, abs_nonneg (Gv_t t x)]
      have hGv_mem : MemLp (fun x => (Gv_t t x : ℂ)) 2 (ouMeasure as) :=
        memLp_ouMeasure_of_poly_bound (M := N_C5t.eval (refA ν (y.β t)) * Real.exp (1 * refA ν (y.β t))) has0 1
          (hGv_t_m.comp (measurable_const.prodMk measurable_id))
          fun x hx => by have := (hGt_bds t ht).2 x hx; rw [Real.rpow_zero, mul_one] at this; linarith only [this, abs_nonneg (Gu_t t x)]
      have hU_add : (fun x => ((-(κ' t * (refFaU ν (y.β t) x - refFaU ν (y.β s) x)) : ℝ) : ℂ)) =
          fun x => (Gu_t t x : ℂ) + ((κ' t : ℝ) : ℂ) * (refFaU ν (y.β s) x : ℂ) := by
        funext x; dsimp only [Gu_t]; rw [ite_eq_left ht]; push_cast; ring
      have hV_add : (fun x => ((-(κ' t * (refFaV ν (y.β t) x - refFaV ν (y.β s) x)) : ℝ) : ℂ)) =
          fun x => (Gv_t t x : ℂ) + ((κ' t : ℝ) : ℂ) * (refFaV ν (y.β s) x : ℂ) := by
        funext x; dsimp only [Gv_t]; rw [ite_eq_left ht]; push_cast; ring
      set src_t : H2Space as := (R10.toLpOU as (fun x => (Gu_t t x : ℂ)), R10.toLpOU as (fun x => (Gv_t t x : ℂ)))
      have hsrc : ((R10.toLpOU as (fun x => ((-(κ' t * (refFaU ν (y.β t) x - refFaU ν (y.β s) x)) : ℝ) : ℂ)),
          R10.toLpOU as (fun x => ((-(κ' t * (refFaV ν (y.β t) x - refFaV ν (y.β s) x)) : ℝ) : ℂ))) : H2Space as) =
          src_t + ((κ' t : ℝ) : ℂ) • FaH := by
        refine Prod.ext ?_ ?_
        · show R10.toLpOU as _ = src_t.1 + ((κ' t : ℝ) : ℂ) • FaH.1
          rw [hU_add, toLpOU_add_of_memLp hGu_mem (hFas_memU.const_mul _), toLpOU_smul_of_memLp _ hFas_memU]
        · show R10.toLpOU as _ = src_t.2 + ((κ' t : ℝ) : ℂ) • FaH.2
          rw [hV_add, toLpOU_add_of_memLp hGv_mem (hFas_memV.const_mul _), toLpOU_smul_of_memLp _ hFas_memV]
      have hpair : (src_t + ((κ' t : ℝ) : ℂ) • FaH, (0 : ℂ)) = (src_t, (0 : ℂ)) + ((κ' t : ℝ) : ℂ) • (FaH, (0 : ℂ)) := by
        ext <;> simp
      dsimp only [fC5, rawRowKernel, f_t, f_s]
      change ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t) (_, (0 : ℂ)) =
        ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t) (src_t, (0 : ℂ)) +
        (((Js / y.factorJ ν ρ s₀ t * κ' t : ℝ)) : ℂ) • Ss.splitKernel (s - t) (FaH, (0 : ℂ))
      rw [hsrc, hpair, splitKernel_add, splitKernel_smul, smul_add, smul_smul, ← Complex.ofReal_mul]
    have hfC5_int : IntegrableOn fC5 (Icc s₀ S) :=
      (hpr_t.1.add hfs_int).congr_fun (fun t ht => (hfC5_eq_add t ht).symm) measurableSet_Icc
    have hfC5_dom_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), R10.pairFormDomain Ds.ha (fC5 t).1 := by
      filter_upwards [hne_ae] with t hne; exact (splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _
    have hfC5_Y_m := aestronglyMeasurable_augYNorm_of_aestronglyMeasurable Ss C
      (by linarith only [hPs8]) (by linarith only [hPs8, innerC0_bounds.2]) hfC5_int.aestronglyMeasurable hfC5_dom_ae
    have hfC5_X_m : AEStronglyMeasurable (fun t => ‖(fC5 t).1‖) (volume.restrict (Icc s₀ S)) :=
      (continuous_fst.comp_aestronglyMeasurable hfC5_int.aestronglyMeasurable).norm
    have htri_Y_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), Ss.augYNorm C.M (fC5 t) ≤ Ss.augYNorm C.M (f_t t) + Ss.augYNorm C.M (f_s t) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne_ae] with t ht hne
      rw [hfC5_eq_add t ht]
      set ut : AugSpace as := f_t t; set vt : AugSpace as := f_s t
      exact augYNorm_add_le Ss C.M (x := ut) (y := vt)
        ((splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _)
        ((splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _)
    have htri_X_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), ‖(fC5 t).1‖ ≤ ‖(f_t t).1‖ + ‖(f_s t).1‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [hfC5_eq_add t ht]; exact norm_add_le (f_t t).1 (f_s t).1
    have hfC5_Y_int : IntegrableOn (fun t => Ss.augYNorm C.M (fC5 t)) (Icc s₀ S) :=
      (hpr_t.2.1.add hfs_Y_int).mono' hfC5_Y_m (htri_Y_ae.mono fun t ht => by rw [Real.norm_of_nonneg (augYNorm_nonneg_of Ss C.M _)]; exact ht)
    have hfC5_X_int : IntegrableOn (fun t => ‖(fC5 t).1‖) (Icc s₀ S) :=
      (hpr_t.2.2.1.add hfs_X_int).mono' hfC5_X_m (htri_X_ae.mono fun t ht => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact ht)
    -- 4. Split `Icc s₀ S = nearSet ∪ farSet`
    set nearSet : Set ℝ := Icc s₀ S ∩ {t | |refA ν (y.β t) - as| ≤ 1}
    set farSet : Set ℝ := Icc s₀ S ∩ {t | 1 < |refA ν (y.β t) - as|}
    have hnear_m : MeasurableSet nearSet := by
      let g : ℝ → ℝ := (Icc s₀ S).piecewise (fun t => |refA ν (y.β t) - as|) (fun _ => 2)
      have hg_m : Measurable g := ((hca.sub continuousOn_const).abs).measurable_piecewise continuousOn_const measurableSet_Icc
      have heq : nearSet = Icc s₀ S ∩ g ⁻¹' Iic 1 := by
        ext t; simp only [nearSet, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic, g]
        exact ⟨fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, ht] using h1⟩, fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, ht] using h1⟩⟩
      rw [heq]; exact measurableSet_Icc.inter (hg_m measurableSet_Iic)
    have hfar_m : MeasurableSet farSet := by
      let g : ℝ → ℝ := (Icc s₀ S).piecewise (fun t => |refA ν (y.β t) - as|) (fun _ => 0)
      have hg_m : Measurable g := ((hca.sub continuousOn_const).abs).measurable_piecewise continuousOn_const measurableSet_Icc
      have heq : farSet = Icc s₀ S ∩ g ⁻¹' Ioi 1 := by
        ext t; simp only [farSet, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi, g]
        exact ⟨fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, ht] using h1⟩, fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, ht] using h1⟩⟩
      rw [heq]; exact measurableSet_Icc.inter (hg_m measurableSet_Ioi)
    have hunion : Icc s₀ S = nearSet ∪ farSet := by
      ext t; simp only [nearSet, farSet, mem_union, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ht => (le_or_gt _ 1).imp (And.intro ht) (And.intro ht), fun h => h.elim And.left And.left⟩
    have hdisj : Disjoint nearSet farSet := Set.disjoint_left.mpr fun t h1 h2 =>
      not_lt_of_ge (show |refA ν (y.β t) - as| ≤ 1 from h1.2) h2.2
    -- 4a. `nearSet` via `Need.geomprepv4_Fa_diff` + `Need.artificialv4_opnorm_kernel` (`q = 1`)
    have hnear_pt : ∀ᵐ t ∂(volume.restrict nearSet),
        Ss.augYNorm C.M (fC5 t) ≤ (8 * NKtot_near.eval as * NFaD.eval as * Cnear * (y.state s).speedE ν ρ * Ps ^ 2 * Δs) *
          (|s - t| * Real.exp (σop * as * |s - t|) * kY (s - t)) ∧
        ‖(fC5 t).1‖ ≤ (8 * NKtot_near.eval as * NFaD.eval as * Cnear * (y.state s).speedE ν ρ * Ps ^ 2 * Δs) *
          (|s - t| * Real.exp (σop * as * |s - t|) * kX (s - t)) := by
      filter_upwards [ae_restrict_mem hnear_m, ae_restrict_of_ae_restrict_of_subset inter_subset_left hne_ae] with t ht hne
      have hβt := hβ_min t ht.1
      set at' := refA ν (y.β t); set Pt := refP ν (y.β t)
      have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht.1))))) ν hν
      have hat0 : 0 < at' := by linarith only [hFt.1]
      have hPt0 : 0 < Pt := by linarith only [hFt.2.2.2.1]
      have hlog_le : |Real.log (y.β t) - Real.log (y.β s)| ≤ Cnear * (y.state s).speedE ν ρ * |s - t| := by
        have h1 := (hsp0_all.2.2.2.2.1 s hs t ht.1 ht.2).2.2.2.2; rwa [abs_sub_comm t s] at h1
      have hFaUt_m : Measurable (refFaU ν (y.β t)) := by
        have heq : (fun x => if t ∈ Icc s₀ S then refFaU ν (y.β t) x else 0) = refFaU ν (y.β t) := by funext x; rw [ite_eq_left ht.1]
        exact heq ▸ (hreg_all.hm_FaU.comp (measurable_const.prodMk measurable_id))
      have hFaVt_m : Measurable (refFaV ν (y.β t)) := by
        have heq : (fun x => if t ∈ Icc s₀ S then refFaV ν (y.β t) x else 0) = refFaV ν (y.β t) := by funext x; rw [ite_eq_left ht.1]
        exact heq ▸ (hreg_all.hm_FaV.comp (measurable_const.prodMk measurable_id))
      have hcol_t := (hcol (y.β t) hβt ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht.1)))))).2.1
      let dU : ℝ → ℝ := fun x => refFaU ν (y.β t) x - refFaU ν (y.β s) x
      let dV : ℝ → ℝ := fun x => refFaV ν (y.β t) x - refFaV ν (y.β s) x
      have hd_pt : ∀ x ≥ 0, |dU x| + |dV x| ≤ (Ncol.eval at' * Pt + Ncol.eval as * Ps) * (1 + x) ^ 1 := fun x hx => by
        rw [pow_one]
        have h1 := abs_sub (refFaU ν (y.β t) x) (refFaU ν (y.β s) x)
        have h2 := abs_sub (refFaV ν (y.β t) x) (refFaV ν (y.β s) x)
        linarith only [h1, h2, hcol_t x hx, hcol_s x hx]
      have hd_fin : IsPrepFinite Ps C.Jsp C.Kout dU dV :=
        isPrepFinite_of_poly_bound (k := 1) (add_nonneg (mul_nonneg (Ncol.eval_nonneg hat0.le) hPt0.le) (mul_nonneg (Ncol.eval_nonneg has0.le) hPs0.le))
          (by norm_num; linarith only [C.hJsp]) (hcut_nn s hs).2 hd_pt
      have hkd_pt : ∀ x ≥ 0, |(-(κ' t)) * dU x| + |(-(κ' t)) * dV x| ≤
          (|κ' t| * (Ncol.eval at' * Pt + Ncol.eval as * Ps)) * (1 + x) ^ 1 := fun x hx => by
        rw [abs_mul, abs_mul, abs_neg, ← mul_add]
        have := mul_le_mul_of_nonneg_left (hd_pt x hx) (abs_nonneg (κ' t)); linarith only [this]
      have hkd_fin : IsPrepFinite Ps C.Jsp C.Kout (fun x => (-(κ' t)) * dU x) (fun x => (-(κ' t)) * dV x) :=
        isPrepFinite_of_poly_bound (k := 1) (mul_nonneg (abs_nonneg _)
          (add_nonneg (mul_nonneg (Ncol.eval_nonneg hat0.le) hPt0.le) (mul_nonneg (Ncol.eval_nonneg has0.le) hPs0.le)))
          (by norm_num; linarith only [C.hJsp]) (hcut_nn s hs).2 hkd_pt
      have hU_m : Measurable (fun x => (-(κ' t)) * dU x) := measurable_const.mul (hFaUt_m.sub hFaUs_m)
      have hV_m : Measurable (fun x => (-(κ' t)) * dV x) := measurable_const.mul (hFaVt_m.sub hFaVs_m)
      have hmemU : MemLp (fun x => (((-(κ' t)) * dU x : ℝ) : ℂ)) 2 (ouMeasure as) :=
        memLp_ouMeasure_of_poly_bound (M := |κ' t| * (Ncol.eval at' * Pt + Ncol.eval as * Ps)) has0 1 hU_m
          fun x hx => by linarith only [hkd_pt x hx, abs_nonneg ((-(κ' t)) * dV x)]
      have hmemV : MemLp (fun x => (((-(κ' t)) * dV x : ℝ) : ℂ)) 2 (ouMeasure as) :=
        memLp_ouMeasure_of_poly_bound (M := |κ' t| * (Ncol.eval at' * Pt + Ncol.eval as * Ps)) has0 1 hV_m
          fun x hx => by linarith only [hkd_pt x hx, abs_nonneg ((-(κ' t)) * dU x)]
      have hFaD_t := hFaD (y.β s) (y.β s) (y.β t)
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht.1)))))
        (by simp) (by rw [abs_sub_comm]; exact ht.2)
      have hprep_kd : prepFnNorm as Ps C.H C.Jsp C.Kout (fun x => (-(κ' t)) * dU x) (fun x => (-(κ' t)) * dV x) ≤
          NKtot_near.eval as * NFaD.eval as * Cnear * (y.state s).speedE ν ρ * Ps ^ 2 * Δs * |s - t| := by
        have hsm := prepFnNorm_smul_le (a := as) (H := C.H) (c := -(κ' t)) hPs0.le (hcut_nn s hs).2 hd_fin
        rw [abs_neg] at hsm
        have h1 : NFaD.eval as * |Real.log (y.β t) - Real.log (y.β s)| * Ps ^ 2 ≤
            NFaD.eval as * (Cnear * (y.state s).speedE ν ρ * |s - t|) * Ps ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (NFaD.eval_nonneg has0.le)) (sq_nonneg Ps)
        have h2 := mul_le_mul (hκ'_near t ht.1 ht.2) (hFaD_t.trans h1) (prepFnNorm_nonneg hPs0.le (hcut_nn s hs).2 _ _)
          (mul_nonneg (NKtot_near.eval_nonneg has0.le) hΔs0.le)
        exact (hsm.trans h2).trans_eq (by ring)
      set src_t : H2Space as := (R10.toLpOU as (fun x => (((-(κ' t)) * dU x : ℝ) : ℂ)), R10.toLpOU as (fun x => (((-(κ' t)) * dV x : ℝ) : ℂ)))
      have hop_t := hk_op (s - t) src_t (fun x => (-(κ' t)) * dU x) (fun x => (-(κ' t)) * dV x) hU_m hV_m hkd_fin
        (by dsimp only [src_t]; rw [R10.toLpOU_eq_of_memLp hmemU]; exact hmemU.coeFn_toLp)
        (by dsimp only [src_t]; rw [R10.toLpOU_eq_of_memLp hmemV]; exact hmemV.coeFn_toLp)
      have hfC5_t : fC5 t = ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t) (src_t, 0) := by
        have hU_e : (fun x => ((-(κ' t * (refFaU ν (y.β t) x - refFaU ν (y.β s) x)) : ℝ) : ℂ)) =
            fun x => (((-(κ' t)) * dU x : ℝ) : ℂ) := by funext x; dsimp only [dU]; push_cast; ring
        have hV_e : (fun x => ((-(κ' t * (refFaV ν (y.β t) x - refFaV ν (y.β s) x)) : ℝ) : ℂ)) =
            fun x => (((-(κ' t)) * dV x : ℝ) : ℂ) := by funext x; dsimp only [dV]; push_cast; ring
        dsimp only [fC5, rawRowKernel, src_t]; rw [hU_e, hV_e]
      have hexp1 : 1 ≤ Real.exp (σop * as * |s - t|) := Real.one_le_exp (by positivity)
      have hJ8 := (hJ_s t ht.1).2.2.1 ht.2
      rw [hfC5_t]
      constructor
      · have hsc := augYNorm_smul_le_of Ss C.M ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ)
          (splitKernel_mem_pairFormDomain Ss hPhi_dom hne (src_t, 0))
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hJ_s t ht.1).1] at hsc
        have h1 := hsc.trans (mul_le_mul hJ8 (hop_t.1.trans (mul_le_mul_of_nonneg_left hprep_kd (hk_nn (s - t)).1))
          (augYNorm_nonneg_of Ss C.M _) (by norm_num))
        have h2 := le_mul_of_one_le_right (show 0 ≤ 8 * NKtot_near.eval as * NFaD.eval as * Cnear * (y.state s).speedE ν ρ *
            Ps ^ 2 * Δs * |s - t| * kY (s - t) by
          have := NKtot_near.eval_nonneg has0.le; have := NFaD.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; have := (hk_nn (s - t)).1; positivity) hexp1
        linarith only [h1, h2]
      · rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hJ_s t ht.1).1]
        have h1 := mul_le_mul hJ8 (hop_t.2.trans (mul_le_mul_of_nonneg_left hprep_kd (hk_nn (s - t)).2))
          (norm_nonneg _) (by norm_num)
        have h2 := le_mul_of_one_le_right (show 0 ≤ 8 * NKtot_near.eval as * NFaD.eval as * Cnear * (y.state s).speedE ν ρ *
            Ps ^ 2 * Δs * |s - t| * kX (s - t) by
          have := NKtot_near.eval_nonneg has0.le; have := NFaD.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; have := (hk_nn (s - t)).2; positivity) hexp1
        linarith only [h1, h2]
    have hk1_Y : Integrable (fun τ => |τ| * Real.exp (σop * as * |τ|) * kY τ) := by simpa [pow_one] using (hk_mom 1).1
    have hk1_X : Integrable (fun τ => |τ| * Real.exp (σop * as * |τ|) * kX τ) := by simpa [pow_one] using (hk_mom 1).2.1
    have hnear_Y_le : (∫ t in nearSet, Ss.augYNorm C.M (fC5 t)) ≤
        NC5_near.eval as * ((y.state s).speedE ν ρ * Ps) * Δs := by
      have hdom_int : IntegrableOn (fun t => (8 * NKtot_near.eval as * NFaD.eval as * Cnear * (y.state s).speedE ν ρ * Ps ^ 2 * Δs) *
          (|s - t| * Real.exp (σop * as * |s - t|) * kY (s - t))) nearSet :=
        ((hk1_Y.comp_sub_left s).integrableOn (s := nearSet)).const_mul _
      have h1 := integral_mono_ae (hfC5_Y_int.mono_set inter_subset_left) hdom_int (hnear_pt.mono fun _ h => h.1)
      rw [integral_const_mul] at h1
      have h2 : (∫ t in nearSet, |s - t| * Real.exp (σop * as * |s - t|) * kY (s - t)) ≤ (NqOp 1).eval as / (Ps * as) := by
        have hle1 := setIntegral_le_integral (hk1_Y.comp_sub_left s) (Eventually.of_forall fun t => by have := (hk_nn (s - t)).1; positivity) (s := nearSet)
        rw [MeasureTheory.integral_sub_left_eq_self (f := fun τ => |τ| * Real.exp (σop * as * |τ|) * kY τ) volume s] at hle1
        have hm1 := (hk_mom 1).2.2.1; simp only [pow_one] at hm1; exact hle1.trans hm1
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by have := NKtot_near.eval_nonneg has0.le; have := NFaD.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity))
      have hP_div : Ps ^ 2 * ((NqOp 1).eval as / (Ps * as)) ≤ (NqOp 1).eval as * Ps := by
        have hEq : Ps ^ 2 * ((NqOp 1).eval as / (Ps * as)) = (NqOp 1).eval as * Ps / as := by field_simp [hPs0.ne', has0.ne']
        rw [hEq]; exact div_le_self (mul_nonneg ((NqOp 1).eval_nonneg has0.le) hPs0.le) has1
      have hNn_eq : NC5_near.eval as = 8 * Cnear * (NKtot_near.eval as * NFaD.eval as) * (NqOp 1).eval as := by
        dsimp only [NC5_near]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
      rw [hNn_eq]
      have h4 := mul_le_mul_of_nonneg_left hP_div (show 0 ≤ 8 * NKtot_near.eval as * NFaD.eval as * Cnear * (y.state s).speedE ν ρ * Δs by
        have := NKtot_near.eval_nonneg has0.le; have := NFaD.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity)
      linarith only [h3, h4]
    have hnear_X_le : (∫ t in nearSet, ‖(fC5 t).1‖) ≤
        NC5_near.eval as * ((y.state s).speedE ν ρ * Ps) * Ps * Δs := by
      have hdom_int : IntegrableOn (fun t => (8 * NKtot_near.eval as * NFaD.eval as * Cnear * (y.state s).speedE ν ρ * Ps ^ 2 * Δs) *
          (|s - t| * Real.exp (σop * as * |s - t|) * kX (s - t))) nearSet :=
        ((hk1_X.comp_sub_left s).integrableOn (s := nearSet)).const_mul _
      have h1 := integral_mono_ae (hfC5_X_int.mono_set inter_subset_left) hdom_int (hnear_pt.mono fun _ h => h.2)
      rw [integral_const_mul] at h1
      have h2 : (∫ t in nearSet, |s - t| * Real.exp (σop * as * |s - t|) * kX (s - t)) ≤ (NqOp 1).eval as / (√Ps * as) := by
        have hle1 := setIntegral_le_integral (hk1_X.comp_sub_left s) (Eventually.of_forall fun t => by have := (hk_nn (s - t)).2; positivity) (s := nearSet)
        rw [MeasureTheory.integral_sub_left_eq_self (f := fun τ => |τ| * Real.exp (σop * as * |τ|) * kX τ) volume s] at hle1
        have hm1 := (hk_mom 1).2.2.2; simp only [pow_one] at hm1; exact hle1.trans hm1
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by have := NKtot_near.eval_nonneg has0.le; have := NFaD.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity))
      have hP_div : Ps ^ 2 * ((NqOp 1).eval as / (√Ps * as)) ≤ (NqOp 1).eval as * Ps ^ 2 := by
        have h1_le : 1 ≤ √Ps * as := one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hPs1) has1
        have hEq : Ps ^ 2 * ((NqOp 1).eval as / (√Ps * as)) = (NqOp 1).eval as * Ps ^ 2 / (√Ps * as) := by ring
        rw [hEq]; exact div_le_self (mul_nonneg ((NqOp 1).eval_nonneg has0.le) (sq_nonneg Ps)) h1_le
      have hNn_eq : NC5_near.eval as = 8 * Cnear * (NKtot_near.eval as * NFaD.eval as) * (NqOp 1).eval as := by
        dsimp only [NC5_near]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
      rw [hNn_eq]
      have h4 := mul_le_mul_of_nonneg_left hP_div (show 0 ≤ 8 * NKtot_near.eval as * NFaD.eval as * Cnear * (y.state s).speedE ν ρ * Δs by
        have := NKtot_near.eval_nonneg has0.le; have := NFaD.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity)
      linarith only [h3, h4]
    -- 4b. `farSet` bounds
    have hP4_le : Ps ^ (-4 : ℝ) ≤ (M₀.coeff 0)⁻¹ * Ps ^ (-pExp ρ) * Δs := (hsc_all s hs).2.2.2.2.2.2.2.2
    have hfar_t_le : (∫ t in farSet, Ss.augYNorm C.M (f_t t) + ‖(f_t t).1‖) ≤ NC5_fart.eval as * Ps ^ (-pExp ρ) * Δs := by
      have hexp_le : Real.exp (1 * as) ≤ NrpP2.eval as * Ps ^ 2 := by
        have h' := (hrpP2 (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))).2.2.2
        rw [show Ps ^ (2 : ℝ) = Ps ^ 2 by norm_cast, show (2 / 2 : ℝ) = 1 by norm_num] at h'; exact h'
      have h2 : Nout5.eval as * Real.exp (1 * as) / Ps ^ (6 : ℝ) ≤ Nout5.eval as * NrpP2.eval as * Ps ^ (-4 : ℝ) := by
        have hA := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (Nout5.eval_nonneg has0.le)) (Real.rpow_nonneg hPs0.le (6 : ℝ))
        refine hA.trans_eq ?_
        have hpow : Ps ^ 2 / Ps ^ (6 : ℝ) = Ps ^ (-4 : ℝ) := by rw [show Ps ^ 2 = Ps ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hPs0]; norm_num
        rw [← hpow]; ring
      have hNt_eq : NC5_fart.eval as = Nout5.eval as * NrpP2.eval as * (M₀.coeff 0)⁻¹ := by
        dsimp only [NC5_fart]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
      have h3 : Nout5.eval as * NrpP2.eval as * Ps ^ (-4 : ℝ) ≤ NC5_fart.eval as * Ps ^ (-pExp ρ) * Δs := by
        rw [hNt_eq]
        have hA := mul_le_mul_of_nonneg_left hP4_le (mul_nonneg (Nout5.eval_nonneg has0.le) (NrpP2.eval_nonneg has0.le))
        linarith only [hA]
      exact hpr_t.2.2.2.2.2.trans (h2.trans h3)
    have hfar_s_Y_le : (∫ t in farSet, Ss.augYNorm C.M (f_s t)) ≤ NC5_fars.eval as * Ps ^ (-pExp ρ) * Δs := by
      have hpt : ∀ᵐ t ∂(volume.restrict farSet), Ss.augYNorm C.M (f_s t) ≤
          (CKtot * C_J * Ps ^ (-6 : ℝ) * (N34.eval as * Ps ^ 2)) * (Real.exp (σop * as * |s - t|) * kY (s - t)) := by
        filter_upwards [ae_restrict_mem hfar_m, ae_restrict_of_ae_restrict_of_subset inter_subset_left hne_ae] with t ht hne
        have hsc := augYNorm_smul_le_of Ss C.M (((Js / y.factorJ ν ρ s₀ t * κ' t : ℝ)) : ℂ)
          (splitKernel_mem_pairFormDomain Ss hPhi_dom hne (FaH, 0))
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (hJ_s t ht.1).1] at hsc
        have h1 := hsc.trans (mul_le_mul (hκ'_far_sc t ht.1 ht.2) (hFas_op (s - t)).1 (augYNorm_nonneg_of Ss C.M _) (by positivity))
        linarith only [h1]
      have hdom_int : IntegrableOn (fun t => (CKtot * C_J * Ps ^ (-6 : ℝ) * (N34.eval as * Ps ^ 2)) *
          (Real.exp (σop * as * |s - t|) * kY (s - t))) farSet := ((hk0_Y.comp_sub_left s).integrableOn (s := farSet)).const_mul _
      have h1 := integral_mono_ae (hfs_Y_int.mono_set inter_subset_left) hdom_int hpt
      rw [integral_const_mul] at h1
      have h2 : (∫ t in farSet, Real.exp (σop * as * |s - t|) * kY (s - t)) ≤ (NqOp 0).eval as / Ps := by
        have hle1 := setIntegral_le_integral (hk0_Y.comp_sub_left s) (Eventually.of_forall fun t => by have := (hk_nn (s - t)).1; positivity) (s := farSet)
        rw [MeasureTheory.integral_sub_left_eq_self (f := fun τ => Real.exp (σop * as * |τ|) * kY τ) volume s] at hle1
        have hm0 := (hk_mom 0).2.2.1; simp only [pow_zero, one_mul, mul_one] at hm0; exact hle1.trans hm0
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by have := N34.eval_nonneg has0.le; positivity))
      have hP_comb : Ps ^ (-6 : ℝ) * Ps ^ 2 * Ps⁻¹ ≤ Ps ^ (-4 : ℝ) := by
        have h1' : Ps ^ (-6 : ℝ) * Ps ^ 2 = Ps ^ (-4 : ℝ) := by rw [show Ps ^ 2 = Ps ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hPs0]; norm_num
        rw [h1']; exact mul_le_of_le_one_right (Real.rpow_nonneg hPs0.le _) (inv_le_one_of_one_le₀ hPs1)
      have hNs_eq : NC5_fars.eval as = CKtot * C_J * (M₀.coeff 0)⁻¹ * (N34.eval as * (NqOp 0).eval as) := by
        dsimp only [NC5_fars]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
      rw [hNs_eq]
      have h4 : CKtot * C_J * Ps ^ (-6 : ℝ) * (N34.eval as * Ps ^ 2) * ((NqOp 0).eval as / Ps) ≤
          CKtot * C_J * (N34.eval as * (NqOp 0).eval as) * Ps ^ (-4 : ℝ) := by
        rw [div_eq_mul_inv]
        have hA := mul_le_mul_of_nonneg_left hP_comb (show 0 ≤ CKtot * C_J * (N34.eval as * (NqOp 0).eval as) by
          have := N34.eval_nonneg has0.le; have := (NqOp 0).eval_nonneg has0.le; positivity)
        linarith only [hA]
      have h5 := mul_le_mul_of_nonneg_left hP4_le (show 0 ≤ CKtot * C_J * (N34.eval as * (NqOp 0).eval as) by
        have := N34.eval_nonneg has0.le; have := (NqOp 0).eval_nonneg has0.le; positivity)
      linarith only [h3, h4, h5]
    have hfar_s_X_le : (∫ t in farSet, ‖(f_s t).1‖) ≤ NC5_fars.eval as * Ps ^ (-pExp ρ) * Δs := by
      have hpt : ∀ᵐ t ∂(volume.restrict farSet), ‖(f_s t).1‖ ≤
          (CKtot * C_J * Ps ^ (-6 : ℝ) * (N34.eval as * Ps ^ 2)) * (Real.exp (σop * as * |s - t|) * kX (s - t)) := by
        filter_upwards [ae_restrict_mem hfar_m] with t ht
        rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (hJ_s t ht.1).1]
        have h1 := mul_le_mul (hκ'_far_sc t ht.1 ht.2) (hFas_op (s - t)).2 (norm_nonneg _) (by positivity)
        linarith only [h1]
      have hdom_int : IntegrableOn (fun t => (CKtot * C_J * Ps ^ (-6 : ℝ) * (N34.eval as * Ps ^ 2)) *
          (Real.exp (σop * as * |s - t|) * kX (s - t))) farSet := ((hk0_X.comp_sub_left s).integrableOn (s := farSet)).const_mul _
      have h1 := integral_mono_ae (hfs_X_int.mono_set inter_subset_left) hdom_int hpt
      rw [integral_const_mul] at h1
      have h2 : (∫ t in farSet, Real.exp (σop * as * |s - t|) * kX (s - t)) ≤ (NqOp 0).eval as / √Ps := by
        have hle1 := setIntegral_le_integral (hk0_X.comp_sub_left s) (Eventually.of_forall fun t => by have := (hk_nn (s - t)).2; positivity) (s := farSet)
        rw [MeasureTheory.integral_sub_left_eq_self (f := fun τ => Real.exp (σop * as * |τ|) * kX τ) volume s] at hle1
        have hm0 := (hk_mom 0).2.2.2; simp only [pow_zero, one_mul, mul_one] at hm0; exact hle1.trans hm0
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by have := N34.eval_nonneg has0.le; positivity))
      have hP_comb : Ps ^ (-6 : ℝ) * Ps ^ 2 * (√Ps)⁻¹ ≤ Ps ^ (-4 : ℝ) := by
        have h1' : Ps ^ (-6 : ℝ) * Ps ^ 2 = Ps ^ (-4 : ℝ) := by rw [show Ps ^ 2 = Ps ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hPs0]; norm_num
        rw [h1']; exact mul_le_of_le_one_right (Real.rpow_nonneg hPs0.le _) (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hPs1))
      have hNs_eq : NC5_fars.eval as = CKtot * C_J * (M₀.coeff 0)⁻¹ * (N34.eval as * (NqOp 0).eval as) := by
        dsimp only [NC5_fars]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
      rw [hNs_eq]
      have h4 : CKtot * C_J * Ps ^ (-6 : ℝ) * (N34.eval as * Ps ^ 2) * ((NqOp 0).eval as / √Ps) ≤
          CKtot * C_J * (N34.eval as * (NqOp 0).eval as) * Ps ^ (-4 : ℝ) := by
        rw [div_eq_mul_inv]
        have hA := mul_le_mul_of_nonneg_left hP_comb (show 0 ≤ CKtot * C_J * (N34.eval as * (NqOp 0).eval as) by
          have := N34.eval_nonneg has0.le; have := (NqOp 0).eval_nonneg has0.le; positivity)
        linarith only [hA]
      have h5 := mul_le_mul_of_nonneg_left hP4_le (show 0 ≤ CKtot * C_J * (N34.eval as * (NqOp 0).eval as) by
        have := N34.eval_nonneg has0.le; have := (NqOp 0).eval_nonneg has0.le; positivity)
      linarith only [h3, h4, h5]
    -- 5. Assemble C5 total
    have hNC5_eq : NC5.eval as = NC5_near.eval as + (NC5_fart.eval as + NC5_fars.eval as) := by
      dsimp only [NC5]; simp only [PosPoly.eval_add]
    have hfar_sub : farSet ⊆ Icc s₀ S := inter_subset_left
    refine ⟨hfC5_int, hfC5_Y_int, hfC5_X_int, ?_, ?_⟩
    · have hsp_int : (∫ t in Icc s₀ S, Ss.augYNorm C.M (fC5 t)) =
          (∫ t in nearSet, Ss.augYNorm C.M (fC5 t)) + (∫ t in farSet, Ss.augYNorm C.M (fC5 t)) := by
        rw [hunion]; exact setIntegral_union hdisj hfar_m (hfC5_Y_int.mono_set inter_subset_left) (hfC5_Y_int.mono_set hfar_sub)
      have hfar_Y : (∫ t in farSet, Ss.augYNorm C.M (fC5 t)) ≤ (NC5_fart.eval as + NC5_fars.eval as) * Ps ^ (-pExp ρ) * Δs := by
        have h1 := integral_mono_ae (hfC5_Y_int.mono_set hfar_sub)
          ((hpr_t.2.1.mono_set hfar_sub).add (hfs_Y_int.mono_set hfar_sub))
          (ae_restrict_of_ae_restrict_of_subset hfar_sub htri_Y_ae)
        have h2 : (∫ t in farSet, Ss.augYNorm C.M (f_t t) + Ss.augYNorm C.M (f_s t)) =
            (∫ t in farSet, Ss.augYNorm C.M (f_t t)) + (∫ t in farSet, Ss.augYNorm C.M (f_s t)) :=
          integral_add (hpr_t.2.1.mono_set hfar_sub) (hfs_Y_int.mono_set hfar_sub)
        have h3 : (∫ t in farSet, Ss.augYNorm C.M (f_t t)) ≤ ∫ t in farSet, Ss.augYNorm C.M (f_t t) + ‖(f_t t).1‖ :=
          integral_mono_ae (hpr_t.2.1.mono_set hfar_sub)
            ((hpr_t.2.1.mono_set hfar_sub).add (hpr_t.2.2.1.mono_set hfar_sub))
            (Eventually.of_forall fun _ => le_add_of_nonneg_right (norm_nonneg _))
        exact (h1.trans (h2.le.trans (add_le_add (h3.trans hfar_t_le) hfar_s_Y_le))).trans_eq (by ring)
      have htot := hsp_int.le.trans (add_le_add hnear_Y_le hfar_Y)
      have hA : NC5_near.eval as * ((y.state s).speedE ν ρ * Ps) * Δs + (NC5_fart.eval as + NC5_fars.eval as) * Ps ^ (-pExp ρ) * Δs ≤
          NC5.eval as * thetaCore ν ρ M₀ H' (y.state s) * Δs := by
        rw [hNC5_eq]
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_eP (NC5_near.eval_nonneg has0.le)) hΔs0.le
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_Pp
          (add_nonneg (NC5_fart.eval_nonneg has0.le) (NC5_fars.eval_nonneg has0.le))) hΔs0.le
        linarith only [h1, h2]
      have hB : NC5.eval as * thetaCore ν ρ M₀ H' (y.state s) * Δs ≤ Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs := by
        have h1 := mul_le_mul_of_nonneg_right hNC5_le htc.2.2.2.2.2.2.2.2
        exact mul_le_mul_of_nonneg_right (h1.trans (le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) htc.2.2.2.2.2.2.2.2) hfc1)) hΔs0.le
      exact htot.trans (hA.trans hB)
    · have hsp_int : (∫ t in Icc s₀ S, ‖(fC5 t).1‖) =
          (∫ t in nearSet, ‖(fC5 t).1‖) + (∫ t in farSet, ‖(fC5 t).1‖) := by
        rw [hunion]; exact setIntegral_union hdisj hfar_m (hfC5_X_int.mono_set inter_subset_left) (hfC5_X_int.mono_set hfar_sub)
      have hfar_X : (∫ t in farSet, ‖(fC5 t).1‖) ≤ (NC5_fart.eval as + NC5_fars.eval as) * Ps ^ (-pExp ρ) * Ps * Δs := by
        have h1 := integral_mono_ae (hfC5_X_int.mono_set hfar_sub)
          ((hpr_t.2.2.1.mono_set hfar_sub).add (hfs_X_int.mono_set hfar_sub))
          (ae_restrict_of_ae_restrict_of_subset hfar_sub htri_X_ae)
        have h2 : (∫ t in farSet, ‖(f_t t).1‖ + ‖(f_s t).1‖) =
            (∫ t in farSet, ‖(f_t t).1‖) + (∫ t in farSet, ‖(f_s t).1‖) :=
          integral_add (hpr_t.2.2.1.mono_set hfar_sub) (hfs_X_int.mono_set hfar_sub)
        have h3 : (∫ t in farSet, ‖(f_t t).1‖) ≤ ∫ t in farSet, Ss.augYNorm C.M (f_t t) + ‖(f_t t).1‖ :=
          integral_mono_ae (hpr_t.2.2.1.mono_set hfar_sub)
            ((hpr_t.2.1.mono_set hfar_sub).add (hpr_t.2.2.1.mono_set hfar_sub))
            (Eventually.of_forall fun _ => le_add_of_nonneg_left (augYNorm_nonneg_of Ss C.M _))
        have h4 : (NC5_fart.eval as + NC5_fars.eval as) * Ps ^ (-pExp ρ) * Δs ≤
            (NC5_fart.eval as + NC5_fars.eval as) * Ps ^ (-pExp ρ) * Ps * Δs :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
            (mul_nonneg (add_nonneg (NC5_fart.eval_nonneg has0.le) (NC5_fars.eval_nonneg has0.le)) (Real.rpow_nonneg hPs0.le _)) hPs1) hΔs0.le
        have h12 : (∫ t in farSet, ‖(fC5 t).1‖) ≤
            NC5_fart.eval as * Ps ^ (-pExp ρ) * Δs + NC5_fars.eval as * Ps ^ (-pExp ρ) * Δs :=
          h1.trans (h2.le.trans (add_le_add (h3.trans hfar_t_le) hfar_s_X_le))
        exact (h12.trans_eq (by ring)).trans h4
      have htot := hsp_int.le.trans (add_le_add hnear_X_le hfar_X)
      have hA : NC5_near.eval as * ((y.state s).speedE ν ρ * Ps) * Ps * Δs +
          (NC5_fart.eval as + NC5_fars.eval as) * Ps ^ (-pExp ρ) * Ps * Δs ≤
          NC5.eval as * thetaCore ν ρ M₀ H' (y.state s) * Ps * Δs := by
        rw [hNC5_eq]
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_eP (NC5_near.eval_nonneg has0.le)) hPs0.le) hΔs0.le
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_Pp
          (add_nonneg (NC5_fart.eval_nonneg has0.le) (NC5_fars.eval_nonneg has0.le))) hPs0.le) hΔs0.le
        linarith only [h1, h2]
      have hB : NC5.eval as * thetaCore ν ρ M₀ H' (y.state s) * Ps * Δs ≤
          Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs := by
        have h1 := mul_le_mul_of_nonneg_right hNC5_le htc.2.2.2.2.2.2.2.2
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (h1.trans (le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) htc.2.2.2.2.2.2.2.2) hfc1)) hPs0.le) hΔs0.le
      exact htot.trans (hA.trans hB)

/-! ### 6. Group D: Pair-defect row `fD` + `kDeriv` atom `Est s` -/

set_option maxHeartbeats 1600000 in
/-- **Row D (`Ss.splitKernel (s - t) (-E_{st} F_{a,s}, E_{st})` + `kDeriv` atom `E_{ss}`)**:
uses `splitKernel_pairVec_eq`, `refColAt_ouRep_and_ell_eq_one`, `fimiv7_pair_of` (both on `[s₀, S]`
for integrability/atom and restricted to `[r, S]` for unscaled `nearSet` bounds!), `factorJ_ratio_bounds`
part (4), `pinFnAt_differentiableAt_and_bound`, `slowPath_far_absorption_const`, and
`setIntegral_exp_neg_mul_le` / `setIntegral_sub_mul_exp_neg_le`. -/
theorem interior_row_D_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hcols : filteredprepv6_columns_statement' PF C)
    (hpair : Dyn.VIIA.fimiv7_pair_statement'' PF ρ C χ)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng : PosPoly) (H' : ℝ) (tp : CoarseTubeParams) (_hH' : 0 < H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let Js := y.factorJ ν ρ s₀ s
          let fD : ℝ → AugSpace as := fun t =>
            if ht : βmin ≤ y.β t then
              let Est := pairDefectE PF ρ χ F T y s₀ s t ht
              Ss.splitKernel (s - t) (-((Est : ℝ) : ℂ) • refColAt ν (y.β s) as, (Est : ℂ))
            else 0
          let intD : AugSpace as := ∫ t in Icc s₀ S, fD t
          let atomK' : ℂ := ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ)
          let kDerivD : ℂ := (Ps : ℂ) * Ss.ellCLM intD.1 + atomK'
          IntegrableOn fD (Icc s₀ S) ∧
          R10.pairFormDomain (PF.coupled (y.β s) hβs).ha intD.1 ∧
          Js * Ss.augYNormWithDeriv C.M intD kDerivD ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Δs ∧
          Js * ‖intD.1‖ ≤ N.eval as * thetaCore ν ρ M₀ H' ys * tp.frakC as * Ps * Δs := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  have hcols' := hcols; obtain ⟨Ncol, βcol, hβcol_min, hcol⟩ := hcols'
  obtain ⟨Npair, _, βpair, _, hβpair_min, _, hpair_dyn⟩ := hpair hχ 0 M₀ Ng tp 6 (Or.inl rfl) (by norm_num)
  obtain ⟨βpv, _, hpv⟩ := splitKernel_pairVec_eq PF
  obtain ⟨βFa_rep, _, hFa_rep⟩ := refColAt_ouRep_and_ell_eq_one PF.hwPin
  obtain ⟨βFa_m, _, hFa_meas⟩ := refFa_measurable_eventually PF.hν1 PF.hν2
  obtain ⟨Cpin, βpin, hCpin_pos, _, hpin⟩ := pinFnAt_differentiableAt_and_bound PF.hν1 PF.hν2 PF.hwPin
  obtain ⟨βfw, _, hfw⟩ := filtWv_continuousOn_x PF
  obtain ⟨C_e, βsc, hCe_pos, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨Cnear, _, βsp0, hCnear1, _, _, hsp0⟩ := chart_speed_two_sided_of_gauge (ρ := ρ) PF.hν1 PF.hν2 C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨Cv, βsp, hCv_pos, _, hsp⟩ := isSlowPathOnPow_exp PF.hν1 PF.hν2 hρ C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨βJ, _, hJ⟩ := factorJ_ratio_bounds PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng one_pos
  obtain ⟨βexp, _, hexp_cmp⟩ := exp_a_comparable_beta_P_mu PF.hν1 PF.hν2
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  -- Far absorption constant for `|E_unscaled r| ≤ Cfar_E * (1 + M)^d_E * exp (1 * M)`
  let polySum : PosPoly → ℝ := fun P => (∑ j ∈ Finset.range (P.deg + 1), P.coeff j) + 1
  have hps_pos : ∀ P : PosPoly, 0 < polySum P := fun P => by
    have hnn : 0 ≤ ∑ j ∈ Finset.range (P.deg + 1), P.coeff j := Finset.sum_nonneg fun j _ => P.nonneg j
    dsimp only [polySum]; linarith only [hnn]
  have hps_bd : ∀ (P : PosPoly) {a M : ℝ}, 0 ≤ a → a ≤ M → P.eval a ≤ polySum P * (1 + M) ^ P.deg := fun P {a M} ha haM => by
    have h1 : P.eval a ≤ (∑ j ∈ Finset.range (P.deg + 1), P.coeff j) * (1 + M) ^ P.deg := by
      unfold PosPoly.eval; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjd : j ≤ P.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : a ^ j ≤ (1 + M) ^ P.deg :=
        (pow_le_pow_left₀ ha (by linarith only [haM]) j).trans (pow_le_pow_right₀ (by linarith only [ha, haM]) hjd)
      exact mul_le_mul_of_nonneg_left hpow (P.nonneg j)
    have hle : ∑ j ∈ Finset.range (P.deg + 1), P.coeff j ≤ polySum P := by dsimp only [polySum]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hle (pow_nonneg (by linarith only [ha, haM]) _))
  set d_E : ℕ := max (tp.CP.deg + 2) tp.K.deg
  set Cfar_E : ℝ := 36 * Cpin * polySum tp.CP * Real.exp 7 + polySum tp.K
  have hCfar_pos : 0 < Cfar_E := by have := hps_pos tp.CP; have := hps_pos tp.K; positivity
  obtain ⟨C_J, hCJ_pos, hAbs_J⟩ := Dyn.V.slowPath_far_absorption_const (p := pExp ρ)
    (k := (Ng.deg : ℝ) + 4) (Cv := Cv) (η := 1) (D := 1) (d := (d_E : ℝ)) (J' := 6)
    (by linarith only [hp1]) (by positivity) hCv_pos one_pos zero_le_one (Nat.cast_nonneg _) (by norm_num)
  -- Final polynomial `Nfin`
  let N_near_D : PosPoly := ((PosPoly.const 16 (by norm_num)).mul (Npair.mul tp.CZ)).add
    ((PosPoly.const (2 * Cnear ^ 2 * (2 : ℝ) ^ (Ng.deg + tp.K.deg) * C_e) (by positivity)).mul
      ((Ng.add (PosPoly.const 2 two_pos)).mul tp.K))
  let N_far_D : PosPoly := PosPoly.const (4 * Cfar_E * C_J * (M₀.coeff 0)⁻¹) (by have := M₀.pos_zero; positivity)
  let N_atom : PosPoly := (PosPoly.const C_e hCe_pos).mul ((Ng.add (PosPoly.const 2 two_pos)).mul tp.K)
  let Nfin : PosPoly := ((Ncol.add (PosPoly.const 2 two_pos)).mul (N_near_D.add N_far_D)).add N_atom
  set βstar : ℝ := max (max (max (max βcol βpair) (max βpv βFa_rep)) (max (max βFa_m βpin) (max βfw βsc)))
    (max (max (max βsp0 βsp) (max βJ βexp)) (max βF 16))
  have hβstar_min : βmin ≤ βstar :=
    hβcol_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hβ₀ hH1 hH3 hTube s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  set as := refA ν (y.β s); set Ps := refP ν (y.β s)
  set Δs := deltaScale M₀ ρ as (y.β s); set Js := y.factorJ ν ρ s₀ s
  set Ds := PF.coupled (y.β s) hβs; set Ss := PF.five (y.β s) hβs
  set Fa := refColAt ν (y.β s) as
  have hFs := hF (y.β s) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))) ν hν
  have has50 : 50000 ≤ as := hFs.1
  have has1 : 1 ≤ as := by linarith only [has50]
  have has0 : 0 < as := by linarith only [has50]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hBs0 : 0 < (y.state s).B ρ := Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos (by exact_mod_cast (by omega : 0 < ρ)) (hctx.K_pos s hs))) _
  have hJs0 : 0 < Js := Real.exp_pos _
  have htc := thetaCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
  have hk_cont : ContinuousOn y.k (Icc s₀ S) := fun t ht => (hH3.2.2.1 t ht (hβ_min t ht)).continuousWithinAt
  have hpair_s := hpair_dyn F₀ T₀ F T τmax y s₀ S hctx hk_cont
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))))
    hβ_min hH1 hTube s hs hβs
  have hsc_all := hsc y s₀ S hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1
  have hsp0_all := hsp0 y s₀ S hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1
  have hpath1 := hsp 0 y s₀ S hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1
  have hJ_s := hJ y s₀ S hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 s hs
  have hpv_s := hpv (y.β s) hβs ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
  have hFa_ell_s := hFa_rep Ss ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
  -- 1. Exact evaluation of `fD t` and `intD = (kpair : ℂ) • (-Fa, 1)`
  let Est : ℝ → ℝ := fun t => if ht : βmin ≤ y.β t then pairDefectE PF ρ χ F T y s₀ s t ht else 0
  let fD : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then
      Ss.splitKernel (s - t) (-((pairDefectE PF ρ χ F T y s₀ s t ht : ℝ) : ℂ) • Fa, (pairDefectE PF ρ χ F T y s₀ s t ht : ℂ))
    else 0
  set kpair : ℝ := ∫ r in Icc s₀ s, Real.exp (-(Ps * (s - r))) * Est r
  have hfD_eq : ∀ t ∈ Icc s₀ S, fD t =
      if t < s then (((Real.exp (-(Ps * (s - t))) * Est t : ℝ)) : ℂ) • (-Fa, (1 : ℂ)) else 0 := fun t ht => by
    have hβt := hβ_min t ht
    dsimp only [fD, Est]; rw [dite_eq_left hβt, dite_eq_left hβt]
    have hpair : (-((pairDefectE PF ρ χ F T y s₀ s t hβt : ℝ) : ℂ) • Fa, (pairDefectE PF ρ χ F T y s₀ s t hβt : ℂ)) =
        ((pairDefectE PF ρ χ F T y s₀ s t hβt : ℝ) : ℂ) • (-Fa, (1 : ℂ)) := by
      ext <;> simp [smul_neg]
    rw [hpair, splitKernel_smul, hpv_s (s - t)]
    by_cases hlt : t < s
    · have hpos : 0 < s - t := sub_pos.mpr hlt
      rw [ite_eq_left hlt, ite_eq_left hpos]
      change ((pairDefectE PF ρ χ F T y s₀ s t hβt : ℝ) : ℂ) • (Real.exp (-(Ps * (s - t))) • (-Fa, (1 : ℂ))) = _
      have hsm : Real.exp (-(Ps * (s - t))) • (-Fa, (1 : ℂ)) =
          ((Real.exp (-(Ps * (s - t))) : ℝ) : ℂ) • (-Fa, (1 : ℂ)) :=
        (algebraMap_smul ℂ (Real.exp (-(Ps * (s - t)))) (-Fa, (1 : ℂ))).symm
      rw [hsm, smul_smul, ← Complex.ofReal_mul, mul_comm]
    · have hnpos : ¬ (0 < s - t) := fun h => hlt (sub_pos.mp h)
      rw [ite_eq_right hlt, ite_eq_right hnpos, smul_zero]
  have hsc_int_Icc : IntegrableOn (fun r => Real.exp (-(Ps * (s - r))) * Est r) (Icc s₀ s) := hpair_s.1
  have hind_int : IntegrableOn (fun r => if r < s then Real.exp (-(Ps * (s - r))) * Est r else 0) (Icc s₀ S) := by
    have h1 : IntegrableOn (fun r => Real.exp (-(Ps * (s - r))) * Est r) (Ico s₀ s) := hsc_int_Icc.mono_set Ico_subset_Icc_self
    have heq : (Ico s₀ s).indicator (fun r => Real.exp (-(Ps * (s - r))) * Est r) =
        (Icc s₀ S).indicator (fun r => if r < s then Real.exp (-(Ps * (s - r))) * Est r else 0) := by
      ext r; by_cases hr : r ∈ Icc s₀ S
      · by_cases hlt : r < s
        · have hco : r ∈ Ico s₀ s := ⟨hr.1, hlt⟩
          simp only [Set.indicator_of_mem hco, Set.indicator_of_mem hr, ite_eq_left hlt]
        · have hnco : r ∉ Ico s₀ s := fun h => hlt h.2
          simp only [Set.indicator_of_notMem hnco, Set.indicator_of_mem hr, ite_eq_right hlt]
      · have hnco : r ∉ Ico s₀ s := fun h => hr ⟨h.1, h.2.le.trans hs.2⟩
        simp only [Set.indicator_of_notMem hnco, Set.indicator_of_notMem hr]
    rw [← integrable_indicator_iff measurableSet_Icc, ← heq, integrable_indicator_iff measurableSet_Ico]
    exact h1
  have hfD_int : IntegrableOn fD (Icc s₀ S) := by
    have h1 : IntegrableOn (fun t => (((if t < s then Real.exp (-(Ps * (s - t))) * Est t else 0 : ℝ)) : ℂ) • (-Fa, (1 : ℂ))) (Icc s₀ S) :=
      (Complex.ofRealCLM.integrable_comp hind_int).smul_const (-Fa, (1 : ℂ))
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Icc
    rw [hfD_eq t ht]; by_cases hlt : t < s <;> simp [hlt]
  have hintD_eq : (∫ t in Icc s₀ S, fD t) = ((kpair : ℝ) : ℂ) • (-Fa, (1 : ℂ)) := by
    have h1 : (∫ t in Icc s₀ S, fD t) =
        ∫ t in Icc s₀ S, (((if t < s then Real.exp (-(Ps * (s - t))) * Est t else 0 : ℝ)) : ℂ) • (-Fa, (1 : ℂ)) :=
      setIntegral_congr_fun measurableSet_Icc fun t ht => by rw [hfD_eq t ht]; by_cases hlt : t < s <;> simp [hlt]
    rw [h1, integral_smul_const]
    have h2 : (∫ t in Icc s₀ S, (((if t < s then Real.exp (-(Ps * (s - t))) * Est t else 0 : ℝ)) : ℂ)) =
        (((∫ t in Icc s₀ S, if t < s then Real.exp (-(Ps * (s - t))) * Est t else 0 : ℝ)) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hind_int
    rw [h2]; congr 2
    have heq : (Ico s₀ s).indicator (fun r => Real.exp (-(Ps * (s - r))) * Est r) =
        (Icc s₀ S).indicator (fun r => if r < s then Real.exp (-(Ps * (s - r))) * Est r else 0) := by
      ext r; by_cases hr : r ∈ Icc s₀ S
      · by_cases hlt : r < s
        · have hco : r ∈ Ico s₀ s := ⟨hr.1, hlt⟩
          simp only [Set.indicator_of_mem hco, Set.indicator_of_mem hr, ite_eq_left hlt]
        · have hnco : r ∉ Ico s₀ s := fun h => hlt h.2
          simp only [Set.indicator_of_notMem hnco, Set.indicator_of_mem hr, ite_eq_right hlt]
      · have hnco : r ∉ Ico s₀ s := fun h => hr ⟨h.1, h.2.le.trans hs.2⟩
        simp only [Set.indicator_of_notMem hnco, Set.indicator_of_notMem hr]
    rw [← integral_indicator measurableSet_Icc, ← heq, integral_indicator measurableSet_Ico,
      setIntegral_congr_set Ico_ae_eq_Icc]
  have hintD_dom : R10.pairFormDomain Ds.ha (∫ t in Icc s₀ S, fD t).1 := by
    rw [hintD_eq]; exact ((R10.pairFormDomain.of_ouDomain Ss.hFa_dom).neg).smul _
  -- 2. Norms of `(-Fa, 1)` (`y0Norm`, `‖Fa‖`)
  obtain ⟨_, hFa_pt, hFa_xt, hFa_y0fn⟩ := hcol (y.β s) hβs
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
  have hFa_y0 : R10.y0Norm Ds.ha Ds.prof Ps C.M (-Fa) ≤ Ncol.eval as * Ps := by
    have hsm := R10.y0Norm_smul_le (ha := Ds.ha) (Pr := Ds.prof) (P := Ps) (M := C.M) hPs0 (-1 : ℂ)
      (R10.pairFormDomain.of_ouDomain Ss.hFa_dom)
    rw [neg_one_smul, norm_neg, norm_one, one_mul] at hsm
    exact hsm.trans (refColAt_y0Norm_le_of Ss C hFa_y0fn hFa_ell_s.1)
  have hFa_X2 : ‖Fa‖ ≤ Ncol.eval as * Ps := by
    have hmu := hFa_meas (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
    have hmem1 := memLp_ouMeasure_of_poly_bound (M := Ncol.eval as * Ps) has0 1 hmu.1 fun x hx => by rw [pow_one]; linarith only [hFa_pt x hx, abs_nonneg (refFaV ν (y.β s) x)]
    have hmem2 := memLp_ouMeasure_of_poly_bound (M := Ncol.eval as * Ps) has0 1 hmu.2 fun x hx => by rw [pow_one]; linarith only [hFa_pt x hx, abs_nonneg (refFaU ν (y.β s) x)]
    have hmem1h := memLp_ouMeasure_of_poly_bound (M := Ncol.eval as * Ps) (half_pos has0) 1 hmu.1 fun x hx => by rw [pow_one]; linarith only [hFa_pt x hx, abs_nonneg (refFaV ν (y.β s) x)]
    have hmem2h := memLp_ouMeasure_of_poly_bound (M := Ncol.eval as * Ps) (half_pos has0) 1 hmu.2 fun x hx => by rw [pow_one]; linarith only [hFa_pt x hx, abs_nonneg (refFaU ν (y.β s) x)]
    have hle_x2 : ‖Fa‖ ≤ x2Norm as (refFaU ν (y.β s)) (refFaV ν (y.β s)) := by
      rw [Prod.norm_def, max_le_iff]
      have hsq : ∀ (f : ℝ → ℝ) (hm : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure as)),
          ‖R10.toLpOU as (fun x => (f x : ℂ))‖ ^ 2 = ∫ x in Ioi (0 : ℝ), f x ^ 2 * gw as x := fun f hm => by
        rw [norm_sq_eq_integral, integral_ouMeasure as]
        have hae : (R10.toLpOU as (fun x => (f x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure as] (fun x => (f x : ℂ)) := by
          rw [R10.toLpOU_eq_of_memLp hm]; exact hm.coeFn_toLp
        refine setIntegral_congr_ae measurableSet_Ioi ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (ouMeasure_ac as hae)] with x hx hxi
        have hgw : ouW as x = gw as x := by unfold ouW gw; ring_nf
        rw [smul_eq_mul, hx hxi, Complex.norm_real, Real.norm_eq_abs, sq_abs, hgw, mul_comm]
      have h1i := integrableOn_sq_mul_gw_of_memLp hmem1; have h2i := integrableOn_sq_mul_gw_of_memLp hmem2
      unfold x2Norm; refine ⟨?_, ?_⟩
      · change ‖R10.toLpOU as (fun x => (refFaU ν (y.β s) x : ℂ))‖ ≤ _
        rw [← Real.sqrt_sq (norm_nonneg _), hsq _ hmem1]
        exact Real.sqrt_le_sqrt (setIntegral_mono_on h1i (by
          have hadd : (fun x => (refFaU ν (y.β s) x ^ 2 + refFaV ν (y.β s) x ^ 2) * gw as x) =
              fun x => refFaU ν (y.β s) x ^ 2 * gw as x + refFaV ν (y.β s) x ^ 2 * gw as x := by funext x; ring
          rw [hadd]; exact h1i.add h2i) measurableSet_Ioi fun x _ => by have := gw_pos as x; nlinarith only [sq_nonneg (refFaV ν (y.β s) x), this])
      · change ‖R10.toLpOU as (fun x => (refFaV ν (y.β s) x : ℂ))‖ ≤ _
        rw [← Real.sqrt_sq (norm_nonneg _), hsq _ hmem2]
        exact Real.sqrt_le_sqrt (setIntegral_mono_on h2i (by
          have hadd : (fun x => (refFaU ν (y.β s) x ^ 2 + refFaV ν (y.β s) x ^ 2) * gw as x) =
              fun x => refFaU ν (y.β s) x ^ 2 * gw as x + refFaV ν (y.β s) x ^ 2 * gw as x := by funext x; ring
          rw [hadd]; exact h1i.add h2i) measurableSet_Ioi fun x _ => by have := gw_pos as x; nlinarith only [sq_nonneg (refFaU ν (y.β s) x), this])
    exact hle_x2.trans ((x2Norm_le_xTildeNorm_pair has0 (integrableOn_sq_mul_gwHalf_of_memLp hmem1h)
      (integrableOn_sq_mul_gwHalf_of_memLp hmem2h)).trans hFa_xt)
  -- 3. Bound `Js * |kpair| * Ps ≤ (N_near_D(as) + N_far_D(as)) * thetaCore * Δs`!
  -- Key identity: `Js * Est r = (Js / Jr) * E_unscaled r`, where `E_unscaled r = pairDefectE ... y r s r`!
  have hE_scale : ∀ r ∈ Icc s₀ s, ∀ hβr : βmin ≤ y.β r,
      Js * Est r = (Js / y.factorJ ν ρ s₀ r) * pairDefectE PF ρ χ F T y r s r hβr := fun r hr hβr => by
    dsimp only [Est]; rw [dite_eq_left hβr]
    have hJr0 : 0 < y.factorJ ν ρ s₀ r := Real.exp_pos _
    have hJrr : y.factorJ ν ρ r r = 1 := by unfold ChartTraj.factorJ; simp
    have hdiv : pairDefectE PF ρ χ F T y s₀ s r hβr = pairDefectE PF ρ χ F T y r s r hβr / y.factorJ ν ρ s₀ r := by
      unfold pairDefectE
      rw [hJrr]
      simp only [div_one]
      rw [pinFnAt_div, pinFnAt_div]
      ring
    rw [hdiv]; ring
  have hE_pt : ∀ r ∈ Ico s₀ s,
      Real.exp (-(Ps * (s - r))) * |Js * Est r| ≤
        (Npair.eval as * (y.state s).speedE ν ρ * tp.CZ.eval as * Δs) * ((s - r) * Real.exp (-((Ps / 2) * (s - r)))) +
        (Cnear ^ 2 * (2 : ℝ) ^ (Ng.deg + tp.K.deg) * C_e * (Ng.eval as + 2) * tp.K.eval as * (y.state s).speedE ν ρ * Δs) *
          Real.exp (-((Ps / 2) * (s - r))) +
        (Cfar_E * C_J * Ps ^ (-6 : ℝ)) * Real.exp (-((Ps / 4) * (s - r))) := fun r hr => by
    have hrS : r ∈ Icc s₀ S := ⟨hr.1, hr.2.le.trans hs.2⟩
    have hβr := hβ_min r hrS
    set ar := refA ν (y.β r); set Pr := refP ν (y.β r); set Δr := deltaScale M₀ ρ ar (y.β r)
    have hFr := hF (y.β r) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge r hrS)))) ν hν
    have har50 : 50000 ≤ ar := hFr.1
    have har0 : 0 < ar := by linarith only [har50]
    have hPr0 : 0 < Pr := by linarith only [hFr.2.2.2.1]
    have hβr0 : 0 < y.β r := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge r hrS)))]
    have hΔr0 : 0 < Δr := mul_pos (PosPoly.eval_pos M₀ har0.le) (Real.rpow_pos_of_pos hβr0 _)
    rw [hE_scale r ⟨hr.1, hr.2.le⟩ hβr, abs_mul, abs_of_pos (hJ_s r hrS).1, ← mul_assoc]
    have hexp_J : Real.exp (-(Ps * (s - r))) * (Js / y.factorJ ν ρ s₀ r) ≤ Real.exp (-((Ps / 2) * (s - r))) := by
      have h1 := (hJ_s r hrS).2.2.2 hr.2.le
      have hrew : -(Ps / 2) * (s - r) = -((Ps / 2) * (s - r)) := by ring
      change Real.exp (-(Ps * (s - r))) * (Js / y.factorJ ν ρ s₀ r) ≤ Real.exp (-(Ps / 2) * (s - r)) at h1
      rwa [hrew] at h1
    rcases le_or_gt |ar - as| 1 with hnear | hfar
    · -- `nearSet`: apply `fimiv7_pair_of` on the restricted subinterval `[r, S]`!
      have hrS_lt : r < S := lt_of_lt_of_le hr.2 hs.2
      have hctx_r := hctx.mono hr.1 hrS_lt le_rfl
      have hsub_r : Icc r S ⊆ Icc s₀ S := Icc_subset_Icc hr.1 le_rfl
      have hH1_r : ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y r S := fun t ht => by
        have h1 := hH1 t (hsub_r ht)
        have hcvel : y.cVelOn ν (Icc r S) t = y.cVelOn ν (Icc s₀ S) t := hctx.cVelWithin_eq_of_subset hr.1 hrS_lt le_rfl ht
        exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, by rw [hcvel]; exact h1.2.2.2.2⟩
      have hTube_r : CoarseTube' PF ρ C χ M₀ tp F T y r S := fun t ht hβt => by
        have h1 := hTube t (hsub_r ht) hβt
        have hk'_eq : derivWithin y.k (Icc r S) t = derivWithin y.k (Icc s₀ S) t :=
          ChartTraj.derivWithin_eq_of_subset (hH3.2.2.1 t (hsub_r ht) hβt) hsub_r
            (uniqueDiffOn_Icc hrS_lt t ht) (hctx.uniqueDiffOn t (hsub_r ht))
        exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, by rw [hk'_eq]; exact h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2⟩
      have hpair_r := hpair_dyn F₀ T₀ F T τmax y r S hctx_r (hk_cont.mono hsub_r)
        ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge r hrS)))))
        (fun t ht => hβ_min t (hsub_r ht)) hH1_r hTube_r s ⟨hr.2.le, hs.2⟩ hβs
      have hbd_r := hpair_r.2.2.1 r ⟨le_rfl, hrS_lt.le⟩ hnear
      dsimp only at hbd_r
      simp only [state_a_eq] at hbd_r
      rw [dite_eq_left hβr, pow_zero, mul_one, abs_sub_comm r s, abs_of_pos (sub_pos.mpr hr.2)] at hbd_r
      change |pairDefectE PF ρ χ F T y r s r hβr| ≤
          Npair.eval as * (y.state s).speedE ν ρ * (s - r) * tp.CZ.eval as * Δs +
          (y.state r).eps ν ρ * tp.K.eval ar * Δr at hbd_r
      -- Bound `(y.state r).eps * tp.K ar * Δr` in terms of `as, es, Δs`
      have hεr_le : (y.state r).eps ν ρ ≤ (Ng.eval ar + 2) * (y.β r) ^ (-pExp ρ) := (hsc_all r hrS).2.2.2.2.2.1
      have hbp_er : (y.β r) ^ (-pExp ρ) ≤ C_e * (y.state r).speedE ν ρ := (hsc_all r hrS).2.2.2.2.2.2.2.1
      have hsp_r := hsp0_all.2.2.2.2.1 s hs r hrS hnear
      have her_le : (y.state r).speedE ν ρ ≤ Cnear * (y.state s).speedE ν ρ := hsp_r.2.2.1
      have hΔr_le : Δr ≤ Cnear * Δs := hsp_r.2.2.2.1
      have har_le : ar ≤ as + 1 := by linarith only [(abs_le.mp hnear).2]
      have hNg_le : Ng.eval ar + 2 ≤ (2 : ℝ) ^ Ng.deg * (Ng.eval as + 2) := by
        have h1 := (Ng.eval_mono har0.le har_le).trans (posPoly_eval_add_one_le Ng has1)
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ Ng.deg := one_le_pow₀ one_le_two
        linarith only [h1, h2]
      have hK_le : tp.K.eval ar ≤ (2 : ℝ) ^ tp.K.deg * tp.K.eval as :=
        (tp.K.eval_mono har0.le har_le).trans (posPoly_eval_add_one_le tp.K has1)
      have hε_term : (y.state r).eps ν ρ * tp.K.eval ar * Δr ≤
          Cnear ^ 2 * (2 : ℝ) ^ (Ng.deg + tp.K.deg) * C_e * (Ng.eval as + 2) * tp.K.eval as * (y.state s).speedE ν ρ * Δs := by
        have hε_es : (y.state r).eps ν ρ ≤ (2 : ℝ) ^ Ng.deg * (Ng.eval as + 2) * (C_e * (Cnear * (y.state s).speedE ν ρ)) :=
          hεr_le.trans (mul_le_mul hNg_le (hbp_er.trans (mul_le_mul_of_nonneg_left her_le hCe_pos.le))
            (Real.rpow_nonneg hβr0.le _) (by have := Ng.eval_nonneg has0.le; positivity))
        have hε_nn : 0 ≤ (y.state r).eps ν ρ := add_nonneg (hH1 r hrS).2.2.1 (mul_nonneg (Real.exp_pos _).le hFr.2.2.2.2.2.2.2.1.le)
        have h1 := mul_le_mul (mul_le_mul hε_es hK_le (tp.K.eval_nonneg har0.le) (by have := Ng.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity))
          hΔr_le hΔr0.le (by have := Ng.eval_nonneg has0.le; have := tp.K.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity)
        rw [pow_add]; linarith only [h1]
      have hmul := mul_le_mul hexp_J (hbd_r.trans (add_le_add le_rfl hε_term)) (abs_nonneg _) (Real.exp_pos _).le
      have hnn : 0 ≤ Cfar_E * C_J * Ps ^ (-6 : ℝ) * Real.exp (-((Ps / 4) * (s - r))) := by positivity
      change Real.exp (-(Ps * (s - r))) * (Js / y.factorJ ν ρ s₀ r) * |pairDefectE PF ρ χ F T y r s r hβr| ≤ _
      linarith only [hmul, hnn]
    · -- `farSet`: bound `|pairDefectE ... y r s r|` globally via `pinFnAt_differentiableAt_and_bound` + `hAbs_J`!
      set M : ℝ := max as ar
      have hM0 : 0 < M := lt_of_lt_of_le has0 (le_max_left as ar)
      have h1M : 1 ≤ 1 + M := by linarith only [hM0]
      have hWv_cont : ContinuousOn ((y.state r).filtWv PF ρ χ F T hβr) (Icc (1 / 4 : ℝ) 2) :=
        (hfw hχ hctx r hrS hβr ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge r hrS)))))).mono
          fun x hx => ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
      have hWv_bd : ∀ x ∈ Icc (1 / 4 : ℝ) 2, |(y.state r).filtWv PF ρ χ F T hβr x| ≤ 9 * tp.CP.eval ar * Pr := fun x hx => by
        have hT3 := (hTube r hrS hβr).2.2.2.1 x (by linarith only [hx.1])
        simp only [state_a_eq, state_P_eq] at hT3
        have h1x : (1 + x) ^ 2 ≤ 9 := by nlinarith only [hx.1, hx.2]
        have hΔ1 : Δr ≤ 1 := (hsc_all r hrS).2.2.2.2.1
        have h1 : tp.CP.eval ar * Pr * Δr * (1 + x) ^ 2 ≤ 9 * tp.CP.eval ar * Pr := by
          have hA := mul_le_of_le_one_right (mul_nonneg (tp.CP.eval_nonneg har0.le) hPr0.le) hΔ1
          have hB := mul_le_mul hA h1x (sq_nonneg (1 + x)) (mul_nonneg (tp.CP.eval_nonneg har0.le) hPr0.le)
          linarith only [hB]
        linarith only [hT3, h1, abs_nonneg ((y.state r).filtWu PF ρ χ F T hβr x),
          abs_nonneg ((y.state r).remRu PF ρ χ F T hβr x), abs_nonneg ((y.state r).remRv PF ρ χ F T hβr x)]
      have hpin_r := ((hpin (y.β r) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge r hrS)))))).2.2.2
        ((y.state r).filtWu PF ρ χ F T hβr) ((y.state r).filtWv PF ρ χ F T hβr) (9 * tp.CP.eval ar * Pr) hWv_cont hWv_bd).2
      have hpin_s := ((hpin (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))).2.2.2
        ((y.state r).filtWu PF ρ χ F T hβr) ((y.state r).filtWv PF ρ χ F T hβr) (9 * tp.CP.eval ar * Pr) hWv_cont hWv_bd).2
      have hεk_le : |(y.state r).eps ν ρ * y.k r| ≤ tp.K.eval ar := by
        rw [abs_mul]
        have hε_nn : 0 ≤ (y.state r).eps ν ρ := add_nonneg (hH1 r hrS).2.2.1 (mul_nonneg (Real.exp_pos _).le hFr.2.2.2.2.2.2.2.1.le)
        rw [abs_of_nonneg hε_nn]
        have hk1 : |y.k r| ≤ tp.K.eval ar :=
          ((hTube r hrS hβr).2.2.2.2.1).trans (mul_le_of_le_one_right (tp.K.eval_nonneg har0.le) (hsc_all r hrS).2.2.2.2.1)
        exact (mul_le_of_le_one_left (abs_nonneg (y.k r)) (hsc_all r hrS).2.2.2.2.2.2.1).trans hk1
      have hE_unsc : |pairDefectE PF ρ χ F T y r s r hβr| ≤ Cfar_E * (1 + M) ^ d_E * Real.exp (1 * M) := by
        have hJrr : y.factorJ ν ρ r r = 1 := by unfold ChartTraj.factorJ; simp
        have htri : |pairDefectE PF ρ χ F T y r s r hβr| ≤
            |Pr * pinFnAt wPin ν (y.β r) ((y.state r).filtWu PF ρ χ F T hβr) ((y.state r).filtWv PF ρ χ F T hβr)| +
            |Ps * pinFnAt wPin ν (y.β s) ((y.state r).filtWu PF ρ χ F T hβr) ((y.state r).filtWv PF ρ χ F T hβr)| +
            |(y.state r).eps ν ρ * y.k r| := by
          unfold pairDefectE; rw [hJrr]; simp only [div_one, state_P_eq]
          have h1 := abs_sub (Pr * pinFnAt wPin ν (y.β r) ((y.state r).filtWu PF ρ χ F T hβr) ((y.state r).filtWv PF ρ χ F T hβr) -
              Ps * pinFnAt wPin ν (y.β s) ((y.state r).filtWu PF ρ χ F T hβr) ((y.state r).filtWv PF ρ χ F T hβr))
            ((y.state r).eps ν ρ * y.k r)
          have h2 := abs_sub (Pr * pinFnAt wPin ν (y.β r) ((y.state r).filtWu PF ρ χ F T hβr) ((y.state r).filtWv PF ρ χ F T hβr))
            (Ps * pinFnAt wPin ν (y.β s) ((y.state r).filtWu PF ρ χ F T hβr) ((y.state r).filtWv PF ρ χ F T hβr))
          linarith only [h1, h2]
        have hPr_exp : Pr ≤ 2 * Real.exp 7 * (1 + M) ^ 2 * Real.exp (1 * M) := by
          have h1 := (hexp_cmp (y.β r) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge r hrS)))))).2.2.2.1
          exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ har0.le (by linarith only [le_max_right as ar]) 2) (by positivity))
            (Real.exp_le_exp.mpr (by linarith only [har0, le_max_right as ar])) (Real.exp_pos _).le (by positivity))
        have hCP_M : tp.CP.eval ar * Pr ≤ polySum tp.CP * (2 * Real.exp 7) * (1 + M) ^ d_E * Real.exp (1 * M) := by
          have h1 := mul_le_mul (hps_bd tp.CP har0.le (le_max_right as ar)) hPr_exp hPr0.le (by have := hps_pos tp.CP; positivity)
          have hpow : (1 + M) ^ tp.CP.deg * (1 + M) ^ 2 ≤ (1 + M) ^ d_E := by rw [← pow_add]; exact pow_le_pow_right₀ h1M (le_max_left _ _)
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
            (show 0 ≤ polySum tp.CP * (2 * Real.exp 7) by have := hps_pos tp.CP; positivity)) (Real.exp_pos (1 * M)).le
          linarith only [h1, h2]
        have hK_M : tp.K.eval ar ≤ polySum tp.K * (1 + M) ^ d_E * Real.exp (1 * M) := by
          have h1 : tp.K.eval ar ≤ polySum tp.K * (1 + M) ^ d_E :=
            (hps_bd tp.K har0.le (le_max_right as ar)).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1M (le_max_right (tp.CP.deg + 2) tp.K.deg)) (hps_pos tp.K).le)
          exact h1.trans (le_mul_of_one_le_right (by have := hps_pos tp.K; positivity) (Real.one_le_exp (by positivity)))
        have hA := mul_le_mul_of_nonneg_left hCP_M (show 0 ≤ 18 * Cpin by positivity)
        dsimp only [Cfar_E]; linarith only [htri, hpin_r, hpin_s, hεk_le, hA, hK_M]
      -- Split `exp (-(Ps/2) * (s - r)) = exp (-(Ps/4) * (s - r)) * exp (-(Ps/4) * (s - r))` with `as ≤ Ps/4`!
      have has_le_P4 : as ≤ Ps / 4 := by
        have hP_exp : Real.exp (as / 2) ≤ Ps := hFs.2.2.2.2.2.2.1
        have h1 : (as / 2 + 1) ^ 2 ≤ Real.exp (as / 2) ^ 2 := pow_le_pow_left₀ (by linarith only [has0]) (Real.add_one_le_exp (as / 2)) 2
        have h2 : 4 * as ≤ Real.exp (as / 2) := by
          have := Real.add_one_le_exp (as / 4)
          have hsq : (as / 4 + 1) ^ 2 ≤ Real.exp (as / 4) ^ 2 := pow_le_pow_left₀ (by linarith only [has0]) this 2
          rw [← Real.exp_nat_mul] at hsq
          have heq : (2 : ℕ) * (as / 4) = as / 2 := by push_cast; ring
          rw [heq] at hsq; nlinarith only [hsq, has50]
        linarith only [h2, hP_exp]
      have hexp_sp : Real.exp (-((Ps / 2) * (s - r))) ≤ Real.exp (-(1 * as * |s - r|)) * Real.exp (-((Ps / 4) * (s - r))) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        rw [abs_of_pos (sub_pos.mpr hr.2)]; nlinarith only [has_le_P4, hr.2]
      have habs := hAbs_J hρ rfl hpath1 hs hrS (by linarith only [has50]) (by linarith only [har50]) hfar
      rw [Real.rpow_natCast] at habs
      have h1 := mul_le_mul (hexp_J.trans hexp_sp) hE_unsc (abs_nonneg _) (by positivity)
      have h2 : Real.exp (-(1 * as * |s - r|)) * Real.exp (-((Ps / 4) * (s - r))) * (Cfar_E * (1 + M) ^ d_E * Real.exp (1 * M)) ≤
          Cfar_E * C_J * Ps ^ (-6 : ℝ) * Real.exp (-((Ps / 4) * (s - r))) := by
        have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hCfar_pos.le) (Real.exp_pos (-((Ps / 4) * (s - r)))).le
        linarith only [hA]
      have hnn1 : 0 ≤ Npair.eval as * (y.state s).speedE ν ρ * tp.CZ.eval as * Δs * ((s - r) * Real.exp (-((Ps / 2) * (s - r)))) := by
        have := Npair.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; have := tp.CZ.eval_nonneg has0.le
        have := sub_pos.mpr hr.2; positivity
      have hnn2 : 0 ≤ Cnear ^ 2 * (2 : ℝ) ^ (Ng.deg + tp.K.deg) * C_e * (Ng.eval as + 2) * tp.K.eval as *
          (y.state s).speedE ν ρ * Δs * Real.exp (-((Ps / 2) * (s - r))) := by
        have := Ng.eval_nonneg has0.le; have := tp.K.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity
      linarith only [h1, h2, hnn1, hnn2]
  have hJkpair_bd : |Js * kpair| * Ps ≤ (N_near_D.eval as + N_far_D.eval as) * thetaCore ν ρ M₀ H' (y.state s) * Δs := by
    have heq_J : Js * kpair = ∫ r in Icc s₀ s, Real.exp (-(Ps * (s - r))) * (Js * Est r) := by
      dsimp only [kpair]; rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun r _ => by ring
    have hint_J : IntegrableOn (fun r => Real.exp (-(Ps * (s - r))) * (Js * Est r)) (Icc s₀ s) := by
      have h1 : IntegrableOn (fun r => Js * (Real.exp (-(Ps * (s - r))) * Est r)) (Icc s₀ s) := hsc_int_Icc.const_mul Js
      refine h1.congr_fun (fun r _ => by ring) measurableSet_Icc
    set A1 : ℝ := Npair.eval as * (y.state s).speedE ν ρ * tp.CZ.eval as * Δs
    set A2 : ℝ := Cnear ^ 2 * (2 : ℝ) ^ (Ng.deg + tp.K.deg) * C_e * (Ng.eval as + 2) * tp.K.eval as * (y.state s).speedE ν ρ * Δs
    set A3 : ℝ := Cfar_E * C_J * Ps ^ (-6 : ℝ)
    have hA1_nn : 0 ≤ A1 := by have := Npair.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; have := tp.CZ.eval_nonneg has0.le; positivity
    have hA2_nn : 0 ≤ A2 := by have := Ng.eval_nonneg has0.le; have := tp.K.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity
    have hA3_nn : 0 ≤ A3 := by positivity
    have hint1 : IntegrableOn (fun r => A1 * ((s - r) * Real.exp (-((Ps / 2) * (s - r))))) (Icc s₀ s) :=
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).mul
        (Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).neg)))).integrableOn_Icc
    have hint2 : IntegrableOn (fun r => A2 * Real.exp (-((Ps / 2) * (s - r)))) (Icc s₀ s) :=
      (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).neg))).integrableOn_Icc
    have hint3 : IntegrableOn (fun r => A3 * Real.exp (-((Ps / 4) * (s - r)))) (Icc s₀ s) :=
      (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).neg))).integrableOn_Icc
    have hint12 : IntegrableOn (fun r => A1 * ((s - r) * Real.exp (-((Ps / 2) * (s - r)))) + A2 * Real.exp (-((Ps / 2) * (s - r)))) (Icc s₀ s) :=
      hint1.add hint2
    have hdom_int : IntegrableOn (fun r => A1 * ((s - r) * Real.exp (-((Ps / 2) * (s - r)))) +
        A2 * Real.exp (-((Ps / 2) * (s - r))) + A3 * Real.exp (-((Ps / 4) * (s - r)))) (Icc s₀ s) :=
      hint12.add hint3
    have hae_lt : ∀ᵐ r ∂(volume.restrict (Icc s₀ s)), r ∈ Ico s₀ s := by
      have hsing : volume ({s} : Set ℝ) = 0 := Real.volume_singleton
      have h1 : ∀ᵐ r ∂volume, r ∉ ({s} : Set ℝ) := by rw [ae_iff]; simp [hsing]
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae h1] with r hr hne
      exact ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
    have hnorm_le : |Js * kpair| ≤ ∫ r in Icc s₀ s, (A1 * ((s - r) * Real.exp (-((Ps / 2) * (s - r)))) +
        A2 * Real.exp (-((Ps / 2) * (s - r))) + A3 * Real.exp (-((Ps / 4) * (s - r)))) := by
      rw [heq_J, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hint_J.norm hdom_int ?_)
      filter_upwards [hae_lt] with r hr
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact hE_pt r hr
    have hsp_dom : (∫ r in Icc s₀ s, (A1 * ((s - r) * Real.exp (-((Ps / 2) * (s - r)))) +
        A2 * Real.exp (-((Ps / 2) * (s - r))) + A3 * Real.exp (-((Ps / 4) * (s - r))))) =
        A1 * (∫ r in Icc s₀ s, (s - r) * Real.exp (-((Ps / 2) * (s - r)))) +
        A2 * (∫ r in Icc s₀ s, Real.exp (-((Ps / 2) * (s - r)))) +
        A3 * (∫ r in Icc s₀ s, Real.exp (-((Ps / 4) * (s - r)))) := by
      rw [integral_add hint12 hint3, integral_add hint1 hint2, integral_const_mul, integral_const_mul, integral_const_mul]
    have hI1 := setIntegral_sub_mul_exp_neg_le hs.1 (half_pos hPs0)
    have hI2 := setIntegral_exp_neg_mul_le hs.1 (half_pos hPs0)
    have hI3 := setIntegral_exp_neg_mul_le hs.1 (show 0 < Ps / 4 by positivity)
    rw [hsp_dom] at hnorm_le
    have hcomb : |Js * kpair| * Ps ≤ A1 * (16 / Ps) + A2 * 2 + A3 * 4 := by
      have h1 := mul_le_mul_of_nonneg_left hI1 hA1_nn
      have h2 := mul_le_mul_of_nonneg_left hI2 hA2_nn
      have h3 := mul_le_mul_of_nonneg_left hI3 hA3_nn
      have hsum : |Js * kpair| ≤ A1 * (16 / Ps ^ 2) + A2 * (2 / Ps) + A3 * (4 / Ps) := by
        have e1 : 4 / (Ps / 2) ^ 2 = 16 / Ps ^ 2 := by field_simp [hPs0.ne']; ring
        have e2 : (Ps / 2)⁻¹ = 2 / Ps := by field_simp [hPs0.ne']
        have e3 : (Ps / 4)⁻¹ = 4 / Ps := by field_simp [hPs0.ne']
        rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; linarith only [hnorm_le, h1, h2, h3]
      have hmul := mul_le_mul_of_nonneg_right hsum hPs0.le
      refine hmul.trans_eq ?_; field_simp [hPs0.ne']
    have hθ_eP : (y.state s).speedE ν ρ * Ps ≤ thetaCore ν ρ M₀ H' (y.state s) :=
      thetaCore_ge_e_P (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
    have hθ_Pp : Ps ^ (-pExp ρ) ≤ thetaCore ν ρ M₀ H' (y.state s) :=
      thetaCore_ge_P_neg_p (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
    have hT1 : A1 * (16 / Ps) ≤ 16 * Npair.eval as * tp.CZ.eval as * ((y.state s).speedE ν ρ * Ps) * Δs := by
      dsimp only [A1]
      have hPinv : 16 / Ps ≤ 16 * Ps := by
        rw [div_le_iff₀ hPs0]; nlinarith only [hPs1]
      have h1 := mul_le_mul_of_nonneg_left hPinv (show 0 ≤ Npair.eval as * (y.state s).speedE ν ρ * tp.CZ.eval as * Δs by
        have := Npair.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; have := tp.CZ.eval_nonneg has0.le; positivity)
      linarith only [h1]
    have hT2 : A2 * 2 ≤ 2 * Cnear ^ 2 * (2 : ℝ) ^ (Ng.deg + tp.K.deg) * C_e * (Ng.eval as + 2) * tp.K.eval as *
        ((y.state s).speedE ν ρ * Ps) * Δs := by
      dsimp only [A2]
      have h1 := le_mul_of_one_le_right (show 0 ≤ 2 * Cnear ^ 2 * (2 : ℝ) ^ (Ng.deg + tp.K.deg) * C_e *
        (Ng.eval as + 2) * tp.K.eval as * (y.state s).speedE ν ρ * Δs by
        have := Ng.eval_nonneg has0.le; have := tp.K.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity) hPs1
      linarith only [h1]
    have hT3 : A3 * 4 ≤ N_far_D.eval as * Ps ^ (-pExp ρ) * Δs := by
      dsimp only [A3, N_far_D]; rw [PosPoly.eval_const]
      have hP4 := (hsc_all s hs).2.2.2.2.2.2.2.2
      have h64 : Ps ^ (-6 : ℝ) ≤ Ps ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
      have h1 := mul_le_mul_of_nonneg_left (h64.trans hP4) (show 0 ≤ 4 * Cfar_E * C_J by positivity)
      linarith only [h1]
    have hNn_eq : N_near_D.eval as = 16 * (Npair.eval as * tp.CZ.eval as) +
        2 * Cnear ^ 2 * (2 : ℝ) ^ (Ng.deg + tp.K.deg) * C_e * ((Ng.eval as + 2) * tp.K.eval as) := by
      dsimp only [N_near_D]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_eP (N_near_D.eval_nonneg has0.le)) hΔs0.le
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_Pp (N_far_D.eval_nonneg has0.le)) hΔs0.le
    rw [hNn_eq] at h1 ⊢
    linarith only [hcomb, hT1, hT2, hT3, h1, h2]
  -- 4. Atom bound `|Js * Est s| ≤ N_atom(as) * thetaCore * Δs`
  have hAtom_bd : |Js * pairDefectE PF ρ χ F T y s₀ s s hβs| ≤ N_atom.eval as * thetaCore ν ρ M₀ H' (y.state s) * Δs := by
    have hEs : pairDefectE PF ρ χ F T y s₀ s s hβs = -((y.state s).eps ν ρ * (y.k s / Js)) := by
      have := hpair_s.2.1; dsimp only at this; rwa [dite_eq_left hβs] at this
    rw [hEs, show Js * -((y.state s).eps ν ρ * (y.k s / Js)) = -((y.state s).eps ν ρ * y.k s) by field_simp [hJs0.ne'],
      abs_neg, abs_mul]
    have hε_nn : 0 ≤ (y.state s).eps ν ρ := add_nonneg (hH1 s hs).2.2.1 (mul_nonneg (Real.exp_pos _).le hFs.2.2.2.2.2.2.2.1.le)
    rw [abs_of_nonneg hε_nn]
    have hε_le : (y.state s).eps ν ρ ≤ (Ng.eval as + 2) * (C_e * (y.state s).speedE ν ρ) :=
      (hsc_all s hs).2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left (hsc_all s hs).2.2.2.2.2.2.2.1 (by have := Ng.eval_nonneg has0.le; positivity))
    have hk_le : |y.k s| ≤ tp.K.eval as * Δs := (hTube s hs hβs).2.2.2.2.1
    have h1 := mul_le_mul hε_le hk_le (abs_nonneg _) (by have := Ng.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity)
    have h2 := le_mul_of_one_le_right (show 0 ≤ C_e * ((Ng.eval as + 2) * tp.K.eval as) * (y.state s).speedE ν ρ * Δs by
      have := Ng.eval_nonneg has0.le; have := tp.K.eval_nonneg has0.le; have := (hH1 s hs).2.2.1; positivity) hPs1
    have hθ_eP : (y.state s).speedE ν ρ * Ps ≤ thetaCore ν ρ M₀ H' (y.state s) :=
      thetaCore_ge_e_P (M₀ := M₀) (H' := H') (ys := y.state s) has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le hBs0
    have hNa_eq : N_atom.eval as = C_e * ((Ng.eval as + 2) * tp.K.eval as) := by
      dsimp only [N_atom]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_eP (N_atom.eval_nonneg has0.le)) hΔs0.le
    rw [hNa_eq] at h3 ⊢; linarith only [h1, h2, h3]
  -- 5. Combine `augYNormWithDeriv` and `X²` bounds!
  have hfc1 : 1 ≤ tp.frakC as := (frakC_bounds tp has0.le).1
  have hNfin_eq : Nfin.eval as = (Ncol.eval as + 2) * (N_near_D.eval as + N_far_D.eval as) + N_atom.eval as := by
    dsimp only [Nfin]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
  refine ⟨hfD_int, hintD_dom, ?_, ?_⟩
  · set intD : AugSpace as := ∫ t in Icc s₀ S, fD t
    have hintD1 : intD.1 = ((kpair : ℝ) : ℂ) • (-Fa) := congrArg Prod.fst hintD_eq
    have hintD2 : intD.2 = (kpair : ℂ) := by simpa using congrArg Prod.snd hintD_eq
    have hell_eq : Ss.ellCLM intD.1 = -(kpair : ℂ) := by
      rw [hintD1, map_smul, map_neg, hFa_ell_s.2.2.2]; simp
    have hkD_eq : ((Js : ℝ) : ℂ) * ((Ps : ℂ) * Ss.ellCLM intD.1 + ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ)) =
        (((Js * pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ)) : ℂ) - (((Js * kpair * Ps : ℝ)) : ℂ) := by
      rw [hell_eq]; push_cast; ring
    have hy0_D : R10.y0Norm Ds.ha Ds.prof Ps C.M intD.1 ≤ |kpair| * (Ncol.eval as * Ps) := by
      rw [hintD1]
      have hsm := R10.y0Norm_smul_le (ha := Ds.ha) (Pr := Ds.prof) (P := Ps) (M := C.M) hPs0 ((kpair : ℝ) : ℂ)
        ((R10.pairFormDomain.of_ouDomain Ss.hFa_dom).neg)
      rw [Complex.norm_real, Real.norm_eq_abs] at hsm
      exact hsm.trans (mul_le_mul_of_nonneg_left hFa_y0 (abs_nonneg kpair))
    have hY_exp : Js * Ss.augYNormWithDeriv C.M intD ((Ps : ℂ) * Ss.ellCLM intD.1 + ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ)) ≤
        (Ncol.eval as + 2) * (|Js * kpair| * Ps) + |Js * pairDefectE PF ρ χ F T y s₀ s s hβs| := by
      unfold FiveModeData.augYNormWithDeriv R10.y0C2Norm
      rw [hintD2, Complex.norm_real, Real.norm_eq_abs]
      have h1 : Js * ‖(Ps : ℂ) * Ss.ellCLM intD.1 + ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ)‖ =
          ‖((Js : ℝ) : ℂ) * ((Ps : ℂ) * Ss.ellCLM intD.1 + ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ))‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hJs0]
      have h2 : ‖((Js : ℝ) : ℂ) * ((Ps : ℂ) * Ss.ellCLM intD.1 + ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ))‖ ≤
          |Js * pairDefectE PF ρ χ F T y s₀ s s hβs| + |Js * kpair| * Ps := by
        rw [hkD_eq]
        have htri := norm_sub_le (((Js * pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ)) : ℂ) (((Js * kpair * Ps : ℝ)) : ℂ)
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul (Js * kpair) Ps, abs_of_pos hPs0] at htri
        exact htri
      have h3 : Js * R10.y0Norm Ds.ha Ds.prof Ps C.M intD.1 ≤ Ncol.eval as * (|Js * kpair| * Ps) := by
        have hA := mul_le_mul_of_nonneg_left hy0_D hJs0.le
        have hB : Js * (|kpair| * (Ncol.eval as * Ps)) = Ncol.eval as * (|Js * kpair| * Ps) := by
          rw [abs_mul, abs_of_pos hJs0]; ring
        linarith only [hA, hB]
      have h4 : Js * |kpair| ≤ |Js * kpair| * Ps := by
        rw [show Js * |kpair| = |Js * kpair| by rw [abs_mul, abs_of_pos hJs0]]
        exact le_mul_of_one_le_right (abs_nonneg _) hPs1
      linarith only [h1, h2, h3, h4]
    have htot : (Ncol.eval as + 2) * (|Js * kpair| * Ps) + |Js * pairDefectE PF ρ χ F T y s₀ s s hβs| ≤
        Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * Δs := by
      have h1 := mul_le_mul_of_nonneg_left hJkpair_bd (show 0 ≤ Ncol.eval as + 2 by have := Ncol.eval_nonneg has0.le; positivity)
      rw [hNfin_eq]; linarith only [h1, hAtom_bd]
    exact (hY_exp.trans htot).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) htc.2.2.2.2.2.2.2.2) hfc1) hΔs0.le)
  · set intD : AugSpace as := ∫ t in Icc s₀ S, fD t
    have hintD1 : intD.1 = ((kpair : ℝ) : ℂ) • (-Fa) := congrArg Prod.fst hintD_eq
    have hX_le : Js * ‖intD.1‖ ≤ Ncol.eval as * (|Js * kpair| * Ps) := by
      rw [hintD1, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFa_X2 (abs_nonneg kpair)) hJs0.le
      have h2 : Js * (|kpair| * (Ncol.eval as * Ps)) = Ncol.eval as * (|Js * kpair| * Ps) := by
        rw [abs_mul, abs_of_pos hJs0]; ring
      linarith only [h1, h2]
    have h1 := hX_le.trans (mul_le_mul_of_nonneg_left hJkpair_bd (Ncol.eval_nonneg has0.le))
    have h2 : Ncol.eval as * ((N_near_D.eval as + N_far_D.eval as) * thetaCore ν ρ M₀ H' (y.state s) * Δs) ≤
        Nfin.eval as * thetaCore ν ρ M₀ H' (y.state s) * Ps * Δs := by
      have hN_le : Ncol.eval as * (N_near_D.eval as + N_far_D.eval as) ≤ Nfin.eval as := by
        rw [hNfin_eq]
        have hnn1 : 0 ≤ 2 * (N_near_D.eval as + N_far_D.eval as) := by
          have := N_near_D.eval_nonneg has0.le; have := N_far_D.eval_nonneg has0.le; positivity
        have hnn2 := N_atom.eval_nonneg has0.le
        linarith only [hnn1, hnn2]
      have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN_le htc.2.2.2.2.2.2.2.2) hΔs0.le
      have hB := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) htc.2.2.2.2.2.2.2.2) hPs1) hΔs0.le
      linarith only [hA, hB]
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) htc.2.2.2.2.2.2.2.2) hfc1) hPs0.le) hΔs0.le)


end ThermoBlowup.Dyn.Final.A
