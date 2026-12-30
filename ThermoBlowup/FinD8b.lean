/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track D (Part 8b): D2 Part 1 Sharp-`X²` Causal Rows A6, A7, A8, A9, B1, B2

Proves sharp `X²` causal integral bounds on `Icc s₀ s` at scale `calS = ambientS Ps Δs`
for the remaining Group A rows (`A6, A7, A8, A9`) and Group B rows (`B1, B2`) using
`FinD7.prepared_row_sharpX_bound`, `FinD7.sharp_scale_dominance`, and ONLY true literal
hypotheses (ZERO false `Need.*` from `SEAMS.md`):
- `sharpX_row_A6` (`Q_t(0, ε_t y_h)`) via `fimiv7_P32_profiles_proved`,
- `sharpX_row_A7` (`Q_t(b_t e_t Ḟ_a)`) via `hP34` part (1),
- `sharpX_row_A8` (`Q_t(b_t (2 h'_t - ε_t) F_{a,t})`) via `hphase`, `fimiv7_Farow_of`
  (with unconditional `Dyn.VI.filteredprepv6_nearby_proved`), `hKer`, and `hnorms`,
- `sharpX_row_A9` (`Q_t(cutRes'_t)`) via `CutResSmallOn'`,
- `sharpX_rows_B` (`B1 = -e_t ∑_i ψ̇_i(R_t) φ_{i,t}` and `B2 = -e_t ∑_i q_{i,t} M_{i,t}`).
-/
import ThermoBlowup.FinD7

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real InnerProductSpace ComplexConjugate

namespace ThermoBlowup.Dyn.Final.D

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA ThermoBlowup.Dyn.Final

/-! ### 0. Local helpers (mirroring `FinD8a` without importing it) -/

private lemma cutPoint_Kin_nonneg_of_P8' (C : CutsData) {Pt : ℝ} (hPt8 : 10 ^ 8 ≤ Pt) :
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

private lemma setIntegral_fst_norm_le_of_eqOn' {a s₀ s B : ℝ} {f g : ℝ → AugSpace a}
    (h : Set.EqOn f g (Icc s₀ s)) (hB : (∫ t in Icc s₀ s, ‖(f t).1‖) ≤ B) :
    (∫ t in Icc s₀ s, ‖(g t).1‖) ≤ B := by
  have heq : (∫ t in Icc s₀ s, ‖(g t).1‖) = ∫ t in Icc s₀ s, ‖(f t).1‖ :=
    setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (fun v : AugSpace a => ‖v.1‖) (h ht).symm
  exact heq.le.trans hB

private lemma norm_snd_le_augYNorm {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (M : ℝ) (v : AugSpace a) :
    ‖v.2‖ ≤ S.augYNorm M v := by
  unfold FiveModeData.augYNorm R10.y0C2Norm
  linarith only [R10.y0Norm_nonneg D.ha D.prof (refP ν β) M v.1,
    norm_nonneg ((refP ν β : ℂ) * S.ellCLM v.1)]

/-! ### 1. Sharp `X²` Row A6 (`Q_t(0, ε_t * y_h)`) -/

set_option maxHeartbeats 1200000 in
theorem sharpX_row_A6 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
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
            (fun _ _ => 0)
            (fun t x => (y.state t).eps ν ρ * (y.state t).yh ν x)
          IntegrableOn f (Icc s₀ s) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ s) ∧
          (∫ t in Icc s₀ s, ‖(f t).1‖) ≤ N.eval as * sharpCore ν ρ M₀ H' ys * sp.frakC as * calS := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith only [hν1], hν2.le⟩
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  set tp := sharpTubeToCoarseParams sp
  obtain ⟨βct, _, _, hct⟩ := sharpTube_to_coarseTube PF C χ hρ hpν M₀ Ng sp
  obtain ⟨Nprof, βp32, _, hp32⟩ := fimiv7_P32_profiles_proved PF.hν1 PF.hν2 C
  obtain ⟨βreg, hβreg_min, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsc, _, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨_, βsh, _, _, hsh⟩ := sharp_scale_dominance hν1 hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨NrpP32, βrpP32, _, hrpP32⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (3 / 2 : ℝ)
  obtain ⟨NrpBp, βrpBp, _, hrpBp⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (-pExp ρ)
  obtain ⟨βh1, _, hh1⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le (Ng.mul M₀) (sub_pos.mpr hp1) one_pos
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  set c_A6 : ℝ := 3 / 4 - pExp ρ / 2
  let N_in : PosPoly := ((Ng.add (PosPoly.const 2 two_pos)).mul Nprof).mul (NrpP32.mul NrpBp)
  obtain ⟨Nout, βpr, _, hpr⟩ := prepared_row_sharpX_bound PF C hThm hOp hcr hFaRows hP34 hρ hpν M₀ Ng
    c_A6 (1 / 2) 2 N_in 1 (by norm_num) one_pos
  let Nfin : PosPoly := (PosPoly.const (2 * (M₀.coeff 0)⁻¹ ^ 2) (by have := M₀.pos_zero; positivity)).mul
    (posOneAdd.mul (Nout.mul (NrpP32.mul NrpBp)))
  set βstar : ℝ := max (max (max βct βp32) (max βreg (max βsc βsh)))
    (max (max βrpP32 βrpBp) (max (max βh1 βF) (max βpr 16)))
  have hβstar_min : βmin ≤ βstar :=
    hβreg_min.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hST s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ s₁, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hsub_s : Icc s₀ s ⊆ Icc s₀ s₁ := Icc_subset_Icc_right hs.2
  have hTube := hct y F T s₀ s₁ hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 hST
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀
    (fun t ht => (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    hH1 hH2 hH3 hTube
  have hsc_all := hsc y s₀ s₁ hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1
  have hsh_s := hsh y s₀ s₁ hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 s hs
  let Gu : ℝ → ℝ → ℝ := fun _ _ => 0
  let Gv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ s₁ then (y.state t).eps ν ρ * (y.state t).yh ν x else 0
  have hGv_m : Measurable (Function.uncurry Gv) := by
    have heq : Function.uncurry Gv = fun p => (if p.1 ∈ Icc s₀ s₁ then (y.state p.1).eps ν ρ else 0) *
        (if p.1 ∈ Icc s₀ s₁ then (y.state p.1).yh ν p.2 else 0) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ s₁
      · simp only [Function.uncurry, Gv, ite_eq_left ht]
      · simp only [Function.uncurry, Gv, ite_eq_right ht, mul_zero]
    rw [heq]; exact (hreg_all.hm_ε.comp measurable_fst).mul hreg_all.hm_yh
  have hG_bds : ∀ t ∈ Icc s₀ s₁,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
      IsPrepFinite Pt C.Jsp C.Kin (Gu t) (Gv t) ∧
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_in.eval at' * Real.exp (c_A6 * at') ∧
      ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_in.eval at' * Real.exp (c_A6 * at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 := fun t ht => by
    let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
    have hFt := hF (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
    have hPt0 : 0 < Pt := by linarith only [hPt8]
    have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))]
    have hcut_nn : 0 ≤ cutPoint C.Kin Pt := cutPoint_Kin_nonneg_of_P8' C hPt8
    have hh_le1 : |y.h t| ≤ 1 := by
      have h1 := hh1 ν hν (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))
      rw [PosPoly.eval_mul, show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h1
      have h2 := (hH1 t ht).2.2.2.2
      change |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ s₁) t| ≤ Ng.eval at' * (M₀.eval at' * (y.β t) ^ (1 - pExp ρ)) at h2
      linarith only [h1, h2, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s₁) t)]
    have hp_t := hp32 (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))) (y.h t) hh_le1
    have hε_nn : 0 ≤ (y.state t).eps ν ρ := add_nonneg (hH1 t ht).2.2.1 (mul_nonneg (Real.exp_pos _).le hFt.2.2.2.2.2.2.2.1.le)
    have hε_hi : (y.state t).eps ν ρ ≤ (Ng.eval at' + 2) * (y.β t) ^ (-pExp ρ) := (hsc_all t ht).2.2.2.2.2.1
    have hpow_exp : Pt ^ (3 / 2 : ℝ) * (y.β t) ^ (-pExp ρ) ≤ NrpP32.eval at' * NrpBp.eval at' * Real.exp (c_A6 * at') := by
      have h1 := (hrpP32 (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))).2.2.1
      have h2 := (hrpBp (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))).1
      have hexp : Real.exp ((3 / 2 / 2 : ℝ) * at') * Real.exp ((-pExp ρ / 2) * at') = Real.exp (c_A6 * at') := by
        rw [← Real.exp_add]; congr 1; dsimp only [c_A6]; ring
      exact (mul_le_mul h1 h2 (Real.rpow_nonneg hβt0.le _) (mul_nonneg (NrpP32.eval_nonneg hat0.le) (Real.exp_pos _).le)).trans_eq
        (by rw [← hexp]; ring)
    have hNin_eq : N_in.eval at' = (Ng.eval at' + 2) * Nprof.eval at' * (NrpP32.eval at' * NrpBp.eval at') := by
      dsimp only [N_in]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
    have hP32_pos : 0 < Pt ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hPt0 _
    have hyh_eq : (y.state t).yh ν = fun x => profW ν (y.β t) x - (calW (y.β t) + 2 * y.h t) := rfl
    have hG_pt : ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_in.eval at' * Real.exp (c_A6 * at') * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 := fun x hx => by
      simp only [Gu, Gv, ite_eq_left ht, abs_zero, zero_add, abs_mul, abs_of_nonneg hε_nn, hyh_eq]
      have hle : |profW ν (y.β t) x - (calW (y.β t) + 2 * y.h t)| ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 := by
        linarith only [hp_t.2 x hx, abs_nonneg (refF0U ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x)]
      have hP2 : Pt ^ 2 = Pt ^ (3 / 2 : ℝ) * Pt ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hPt0, show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num, Real.rpow_two]
      have h1 := mul_le_mul_of_nonneg_left hle hε_nn
      have h2 := mul_le_mul_of_nonneg_right hε_hi (show 0 ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 by have := Nprof.eval_nonneg hat0.le; positivity)
      rw [hP2] at h1 h2
      have hrew2 : (Ng.eval at' + 2) * (y.β t) ^ (-pExp ρ) * (Nprof.eval at' * (Pt ^ (3 / 2 : ℝ) * Pt ^ (1 / 2 : ℝ)) * (1 + x) ^ 2) =
          ((Ng.eval at' + 2) * Nprof.eval at' * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2) * (Pt ^ (3 / 2 : ℝ) * (y.β t) ^ (-pExp ρ)) := by ring
      rw [hrew2] at h2
      have h3 := mul_le_mul_of_nonneg_left hpow_exp (show 0 ≤ (Ng.eval at' + 2) * Nprof.eval at' * Pt ^ (1 / 2 : ℝ) * (1 + x) ^ 2 by
        have := Ng.eval_nonneg hat0.le; have := Nprof.eval_nonneg hat0.le; positivity)
      exact h1.trans (h2.trans (h3.trans_eq (by rw [hNin_eq]; ring)))
    have hG_fin : IsPrepFinite Pt C.Jsp C.Kin (Gu t) (Gv t) :=
      isPrepFinite_of_poly_bound (M := N_in.eval at' * Real.exp (c_A6 * at') * Pt ^ (1 / 2 : ℝ)) (k := 2)
        (by have := N_in.eval_nonneg hat0.le; positivity) (by norm_num; linarith only [C.hJsp]) hcut_nn hG_pt
    have hfin_yh : IsPrepFinite Pt C.Jsp C.Kin (fun _ => 0) (fun x => (y.state t).yh ν x / Pt ^ (3 / 2 : ℝ)) :=
      isPrepFinite_of_poly_bound (M := Nprof.eval at' * Pt ^ (1 / 2 : ℝ)) (k := 2) (by have := Nprof.eval_nonneg hat0.le; positivity)
        (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
          rw [abs_zero, zero_add, abs_div, abs_of_pos hP32_pos, div_le_iff₀ hP32_pos, hyh_eq]
          have hP2 : Pt ^ (1 / 2 : ℝ) * Pt ^ (3 / 2 : ℝ) = Pt ^ 2 := by
            rw [← Real.rpow_add hPt0, show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, Real.rpow_two]
          have hle : |profW ν (y.β t) x - (calW (y.β t) + 2 * y.h t)| ≤ Nprof.eval at' * Pt ^ 2 * (1 + x) ^ 2 := by
            linarith only [hp_t.2 x hx, abs_nonneg (refF0U ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x)]
          rw [← hP2] at hle; linarith only [hle]
    have hprep_yh : prepFnNorm at' Pt C.H C.Jsp C.Kin (fun _ => 0) (fun x => (y.state t).yh ν x / Pt ^ (3 / 2 : ℝ)) ≤ Nprof.eval at' := by
      have hnn1 := prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) (K := C.Kin) hPt0.le hcut_nn
        (fun x => refF0U ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) (fun _ => 0)
      have hnn2 := prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) (K := C.Kin) hPt0.le hcut_nn
        (fun x => refSdotU ν (y.β t) x / Pt ^ (3 / 2 : ℝ)) (fun x => refSdotV ν (y.β t) x / Pt ^ (3 / 2 : ℝ))
      rw [hyh_eq]; linarith only [hp_t.1, hnn1, hnn2]
    have hG_prep : prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_in.eval at' * Real.exp (c_A6 * at') := by
      let sc := (y.state t).eps ν ρ * Pt ^ (3 / 2 : ℝ)
      have hGu_eq : Gu t = fun _ => sc * (0 : ℝ) := by funext x; simp [Gu]
      have hGv_eq : Gv t = fun x => sc * ((y.state t).yh ν x / Pt ^ (3 / 2 : ℝ)) := by
        funext x; simp only [Gv, ite_eq_left ht, sc]; field_simp [hP32_pos.ne']
      rw [hGu_eq, hGv_eq]
      have hsc_bd : |sc| ≤ (Ng.eval at' + 2) * (NrpP32.eval at' * NrpBp.eval at') * Real.exp (c_A6 * at') := by
        dsimp only [sc]; rw [abs_of_nonneg (mul_nonneg hε_nn hP32_pos.le)]
        have h1 := mul_le_mul_of_nonneg_right hε_hi hP32_pos.le
        have hrew1 : (Ng.eval at' + 2) * (y.β t) ^ (-pExp ρ) * Pt ^ (3 / 2 : ℝ) =
            (Ng.eval at' + 2) * (Pt ^ (3 / 2 : ℝ) * (y.β t) ^ (-pExp ρ)) := by ring
        rw [hrew1] at h1
        have h2 := mul_le_mul_of_nonneg_left hpow_exp (show 0 ≤ Ng.eval at' + 2 by have := Ng.eval_nonneg hat0.le; positivity)
        exact h1.trans (h2.trans_eq (by ring))
      have hsm := (prepFnNorm_smul_le (a := at') (H := C.H) (c := sc) hPt0.le hcut_nn hfin_yh).trans
        (mul_le_mul hsc_bd hprep_yh (prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) hPt0.le hcut_nn _ _)
          (by have := Ng.eval_nonneg hat0.le; have := NrpP32.eval_nonneg hat0.le; have := NrpBp.eval_nonneg hat0.le; positivity))
      exact hsm.trans_eq (by rw [hNin_eq]; ring)
    exact ⟨hG_fin, hG_prep, hG_pt⟩
  have hres := (hpr y s₀ s₁ Gu Gv hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀))))
    hH1 measurable_const hGv_m hG_bds s hs hβs).2
  let as := refA ν (y.β s); let Ps := refP ν (y.β s); let Δs := deltaScale M₀ ρ as (y.β s); let calS := ambientS Ps Δs
  have hFs := hF (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))) ν hν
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
      (projRowKernel PF ρ y s₀ s hβs (fun _ _ => 0) (fun t x => (y.state t).eps ν ρ * (y.state t).yh ν x)) (Icc s₀ s) :=
    fun t ht => by
      unfold projRowKernel
      have h2 : Gv t = fun x => (y.state t).eps ν ρ * (y.state t).yh ν x := by funext x; simp only [Gv, ite_eq_left (hsub_s ht)]
      simp only [Gu, h2]
  refine ⟨hres.1.congr_fun hcongr measurableSet_Icc,
    hres.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc, ?_⟩
  refine setIntegral_fst_norm_le_of_eqOn' hcongr (hres.2.2.1.trans ?_)
  have hrp1 := (hrpP32 (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))).2.2.2
  have hrp2 := (hrpBp (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))).2.1
  have hexp_s : Real.exp (c_A6 * as) = Real.exp ((3 / 2 / 2 : ℝ) * as) * Real.exp ((-pExp ρ / 2) * as) := by
    rw [← Real.exp_add]; congr 1; dsimp only [c_A6]; ring
  have hP32_div : Ps ^ (3 / 2 : ℝ) / √Ps = Ps := by
    rw [Real.sqrt_eq_rpow, div_eq_iff (Real.rpow_pos_of_pos hPs0 _).ne', mul_comm Ps _, ← Real.rpow_add_one hPs0.ne']; congr 1; ring
  have hNfin_eq : Nfin.eval as = 2 * (M₀.coeff 0)⁻¹ ^ 2 * ((1 + as) * (Nout.eval as * (NrpP32.eval as * NrpBp.eval as))) := by
    dsimp only [Nfin]; simp only [PosPoly.eval_mul, PosPoly.eval_const, eval_posOneAdd]
  have has_le : as ≤ 1 + as := by linarith
  calc Nout.eval as * Real.exp (c_A6 * as) / √Ps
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

/-! ### 2. Sharp `X²` Row A7 (`Q_t(b_t * e_t * Ḟ_{a,t})`) -/

set_option maxHeartbeats 1200000 in
theorem sharpX_row_A7 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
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
            (fun t x => (y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x)
            (fun t x => (y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x)
          IntegrableOn f (Icc s₀ s) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ s) ∧
          (∫ t in Icc s₀ s, ‖(f t).1‖) ≤ N.eval as * sharpCore ν ρ M₀ H' ys * sp.frakC as * calS := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith only [hν1], hν2.le⟩
  set tp := sharpTubeToCoarseParams sp
  obtain ⟨βct, _, _, hct⟩ := sharpTube_to_coarseTube PF C χ hρ hpν M₀ Ng sp
  have hP34' := hP34; obtain ⟨N34, _, β34, _, _, hβ34_min, _, h34_g, _, _, _, _⟩ := hP34'
  obtain ⟨βreg, _, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsh, _, _, hsh⟩ := sharp_scale_dominance hν1 hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨NrpP2, βrpP2, _, hrpP2⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 2
  obtain ⟨NrpB, βrpB, _, hrpB⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (1 - 2 * pExp ρ)
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  set c_A7 : ℝ := 3 / 2 - pExp ρ
  let N_in : PosPoly := ((Ng.mul Ng).mul (M₀.mul N34)).mul (NrpP2.mul NrpB)
  obtain ⟨Nout, βpr, _, hpr⟩ := prepared_row_sharpX_bound PF C hThm hOp hcr hFaRows hP34 hρ hpν M₀ Ng
    c_A7 0 2 N_in 1 le_rfl one_pos
  let Nfin : PosPoly := (PosPoly.const (2 * (M₀.coeff 0)⁻¹ ^ 2) (by have := M₀.pos_zero; positivity)).mul
    (posOneAdd.mul (Nout.mul (NrpP2.mul NrpB)))
  set βstar : ℝ := max (max (max βct β34) (max βreg βsh)) (max (max βrpP2 βrpB) (max βF (max βpr 16)))
  have hβstar_min : βmin ≤ βstar :=
    hβ34_min.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hST s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ s₁, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hsub_s : Icc s₀ s ⊆ Icc s₀ s₁ := Icc_subset_Icc_right hs.2
  have hTube := hct y F T s₀ s₁ hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 hST
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀
    (fun t ht => (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    hH1 hH2 hH3 hTube
  have hsh_s := hsh y s₀ s₁ hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 s hs
  let Gu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ s₁ then (y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x else 0
  let Gv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ s₁ then (y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x else 0
  have hGu_m : Measurable (Function.uncurry Gu) := by
    have heq : Function.uncurry Gu = fun p => ((if p.1 ∈ Icc s₀ s₁ then (y.state p.1).b else 0) *
        (if p.1 ∈ Icc s₀ s₁ then (y.state p.1).speedE ν ρ else 0)) * (if p.1 ∈ Icc s₀ s₁ then refFaDotU ν (y.β p.1) p.2 else 0) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ s₁
      · simp only [Function.uncurry, Gu, ite_eq_left ht]
      · simp only [Function.uncurry, Gu, ite_eq_right ht, mul_zero]
    rw [heq]; exact (((hreg_all.hm_b.comp measurable_fst).mul (hreg_all.hm_e.comp measurable_fst)).mul hreg_all.hm_FaDotU)
  have hGv_m : Measurable (Function.uncurry Gv) := by
    have heq : Function.uncurry Gv = fun p => ((if p.1 ∈ Icc s₀ s₁ then (y.state p.1).b else 0) *
        (if p.1 ∈ Icc s₀ s₁ then (y.state p.1).speedE ν ρ else 0)) * (if p.1 ∈ Icc s₀ s₁ then refFaDotV ν (y.β p.1) p.2 else 0) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ s₁
      · simp only [Function.uncurry, Gv, ite_eq_left ht]
      · simp only [Function.uncurry, Gv, ite_eq_right ht, mul_zero]
    rw [heq]; exact (((hreg_all.hm_b.comp measurable_fst).mul (hreg_all.hm_e.comp measurable_fst)).mul hreg_all.hm_FaDotV)
  have hG_bds : ∀ t ∈ Icc s₀ s₁,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
      IsPrepFinite Pt C.Jsp C.Kin (Gu t) (Gv t) ∧
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_in.eval at' * Real.exp (c_A7 * at') ∧
      ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_in.eval at' * Real.exp (c_A7 * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 2 := fun t ht => by
    let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
    have hFt := hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
    have hPt0 : 0 < Pt := by linarith only [hPt8]
    have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))]
    have hcut_nn : 0 ≤ cutPoint C.Kin Pt := cutPoint_Kin_nonneg_of_P8' C hPt8
    have hg_t := h34_g (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    have hb_hi : |(y.state t).b| ≤ Ng.eval at' * deltaScale M₀ ρ at' (y.β t) := by
      have h1 := (hH1 t ht).2.2.2.2
      change |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ s₁) t| ≤ Ng.eval at' * deltaScale M₀ ρ at' (y.β t) at h1
      linarith only [h1, abs_nonneg (y.h t), abs_nonneg (y.cVelOn ν (Icc s₀ s₁) t)]
    have he_nn : 0 ≤ (y.state t).speedE ν ρ := (hH1 t ht).2.2.1
    have he_hi : (y.state t).speedE ν ρ ≤ Ng.eval at' * (y.β t) ^ (-pExp ρ) := (hH1 t ht).2.2.2.1
    have hpow_exp : Pt ^ 2 * (y.β t) ^ (1 - 2 * pExp ρ) ≤ NrpP2.eval at' * NrpB.eval at' * Real.exp (c_A7 * at') := by
      have h1 := (hrpP2 (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))).2.2.1
      rw [show Pt ^ (2 : ℝ) = Pt ^ 2 by norm_cast] at h1
      have h2 := (hrpB (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))).1
      have hexp : Real.exp ((2 / 2 : ℝ) * at') * Real.exp (((1 - 2 * pExp ρ) / 2) * at') = Real.exp (c_A7 * at') := by
        rw [← Real.exp_add]; congr 1; dsimp only [c_A7]; ring
      exact (mul_le_mul h1 h2 (Real.rpow_nonneg hβt0.le _) (mul_nonneg (NrpP2.eval_nonneg hat0.le) (Real.exp_pos _).le)).trans_eq
        (by rw [← hexp]; ring)
    have hbe_bd : |(y.state t).b * (y.state t).speedE ν ρ * Pt ^ 2| ≤
        (Ng.eval at' * Ng.eval at' * M₀.eval at') * (NrpP2.eval at' * NrpB.eval at') * Real.exp (c_A7 * at') := by
      rw [abs_mul, abs_mul, abs_of_nonneg he_nn, abs_of_pos (sq_pos_of_pos hPt0)]
      have hΔ_nn : 0 ≤ deltaScale M₀ ρ at' (y.β t) := by unfold deltaScale; have := M₀.eval_nonneg hat0.le; positivity
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hb_hi he_hi he_nn (mul_nonneg (Ng.eval_nonneg hat0.le) hΔ_nn)) (sq_nonneg Pt)
      have hrew : Ng.eval at' * deltaScale M₀ ρ at' (y.β t) * (Ng.eval at' * (y.β t) ^ (-pExp ρ)) * Pt ^ 2 =
          (Ng.eval at' * Ng.eval at' * M₀.eval at') * (Pt ^ 2 * (y.β t) ^ (1 - 2 * pExp ρ)) := by
        unfold deltaScale
        have hp : (y.β t) ^ (1 - pExp ρ) * (y.β t) ^ (-pExp ρ) = (y.β t) ^ (1 - 2 * pExp ρ) := by
          rw [← Real.rpow_add hβt0]; congr 1; ring
        rw [← hp]; ring
      rw [hrew] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hpow_exp (by have := Ng.eval_nonneg hat0.le; have := M₀.eval_nonneg hat0.le; positivity)).trans_eq (by ring))
    have hNin_eq : N_in.eval at' = (Ng.eval at' * Ng.eval at' * M₀.eval at') * (NrpP2.eval at' * NrpB.eval at') * N34.eval at' := by
      dsimp only [N_in]; simp only [PosPoly.eval_mul]; ring
    let sc := (y.state t).b * (y.state t).speedE ν ρ * Pt ^ 2
    have hG_pt : ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_in.eval at' * Real.exp (c_A7 * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 2 := fun x hx => by
      simp only [Gu, Gv, ite_eq_left ht, Real.rpow_zero, mul_one, abs_mul, ← mul_add]
      have h1 := mul_le_mul_of_nonneg_left (hg_t.2.2 x hx) (mul_nonneg (abs_nonneg (y.state t).b) (abs_nonneg ((y.state t).speedE ν ρ)))
      have hrew : |(y.state t).b| * |(y.state t).speedE ν ρ| * (N34.eval at' * Pt ^ 2 * (1 + x) ^ 2) =
          |sc| * (N34.eval at' * (1 + x) ^ 2) := by dsimp only [sc]; rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hPt0)]; ring
      rw [hrew] at h1
      have h2 := mul_le_mul_of_nonneg_right hbe_bd (show 0 ≤ N34.eval at' * (1 + x) ^ 2 by have := N34.eval_nonneg hat0.le; positivity)
      exact h1.trans (h2.trans_eq (by rw [hNin_eq]; ring))
    have hG_fin : IsPrepFinite Pt C.Jsp C.Kin (Gu t) (Gv t) :=
      isPrepFinite_of_poly_bound (M := N_in.eval at' * Real.exp (c_A7 * at')) (k := 2)
        (by have := N_in.eval_nonneg hat0.le; positivity) (by norm_num; linarith only [C.hJsp]) hcut_nn
        fun x hx => by simpa only [Real.rpow_zero, mul_one] using hG_pt x hx
    have hfin_Fd : IsPrepFinite Pt C.Jsp C.Kin (fun x => refFaDotU ν (y.β t) x / Pt ^ 2) (fun x => refFaDotV ν (y.β t) x / Pt ^ 2) :=
      isPrepFinite_of_poly_bound (M := N34.eval at') (k := 2) (N34.eval_nonneg hat0.le)
        (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
          rw [abs_div, abs_div, abs_of_pos (sq_pos_of_pos hPt0), ← add_div, div_le_iff₀ (sq_pos_of_pos hPt0)]
          exact (hg_t.2.2 x hx).trans_eq (by ring)
    have hG_prep : prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_in.eval at' * Real.exp (c_A7 * at') := by
      have hGu_eq : Gu t = fun x => sc * (refFaDotU ν (y.β t) x / Pt ^ 2) := by
        funext x; simp only [Gu, ite_eq_left ht, sc]; field_simp [(sq_pos_of_pos hPt0).ne']
      have hGv_eq : Gv t = fun x => sc * (refFaDotV ν (y.β t) x / Pt ^ 2) := by
        funext x; simp only [Gv, ite_eq_left ht, sc]; field_simp [(sq_pos_of_pos hPt0).ne']
      rw [hGu_eq, hGv_eq]
      have hsm := (prepFnNorm_smul_le (a := at') (H := C.H) (c := sc) hPt0.le hcut_nn hfin_Fd).trans
        (mul_le_mul hbe_bd hg_t.2.1 (prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) hPt0.le hcut_nn _ _)
          (by have := Ng.eval_nonneg hat0.le; have := M₀.eval_nonneg hat0.le; have := NrpP2.eval_nonneg hat0.le; have := NrpB.eval_nonneg hat0.le; positivity))
      exact hsm.trans_eq (by rw [hNin_eq]; ring)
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
  have hsc_half := sharpCore_ge_P_neg_half (M₀ := M₀) (H' := H') (ys := y.state s)
    has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le
  have hsc_nn := (sharpCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s)
    has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le).2.2.2.2.2.2
  have hcongr : Set.EqOn (projRowKernel PF ρ y s₀ s hβs Gu Gv)
      (projRowKernel PF ρ y s₀ s hβs
        (fun t x => (y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x)
        (fun t x => (y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x)) (Icc s₀ s) := fun t ht => by
    unfold projRowKernel
    have h1 : Gu t = fun x => (y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x := by funext x; simp only [Gu, ite_eq_left (hsub_s ht)]
    have h2 : Gv t = fun x => (y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x := by funext x; simp only [Gv, ite_eq_left (hsub_s ht)]
    simp only [h1, h2]
  refine ⟨hres.1.congr_fun hcongr measurableSet_Icc,
    hres.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc, ?_⟩
  refine setIntegral_fst_norm_le_of_eqOn' hcongr (hres.2.2.1.trans ?_)
  have hrp1 := (hrpP2 (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))).2.2.2
  rw [show Ps ^ (2 : ℝ) = Ps ^ 2 by norm_cast] at hrp1
  have hrp2 := (hrpB (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))).2.1
  have hexp_s : Real.exp (c_A7 * as) = Real.exp ((2 / 2 : ℝ) * as) * Real.exp (((1 - 2 * pExp ρ) / 2) * as) := by
    rw [← Real.exp_add]; congr 1; dsimp only [c_A7]; ring
  have hP2_div : Ps ^ 2 / √Ps = Ps ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, div_eq_iff (Real.rpow_pos_of_pos hPs0 _).ne', ← Real.rpow_add hPs0,
      show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num, Real.rpow_two]
  have hNfin_eq : Nfin.eval as = 2 * (M₀.coeff 0)⁻¹ ^ 2 * ((1 + as) * (Nout.eval as * (NrpP2.eval as * NrpB.eval as))) := by
    dsimp only [Nfin]; simp only [PosPoly.eval_mul, PosPoly.eval_const, eval_posOneAdd]
  have has_le : as ≤ 1 + as := by linarith
  calc Nout.eval as * Real.exp (c_A7 * as) / √Ps
      = Nout.eval as * (Real.exp ((2 / 2 : ℝ) * as) * Real.exp (((1 - 2 * pExp ρ) / 2) * as)) / √Ps := by rw [hexp_s]
    _ ≤ Nout.eval as * ((NrpP2.eval as * Ps ^ 2) * (NrpB.eval as * (y.β s) ^ (1 - 2 * pExp ρ))) / √Ps :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul hrp1 hrp2 (Real.exp_pos _).le (mul_nonneg (NrpP2.eval_nonneg has0.le) (sq_nonneg Ps)))
          (Nout.eval_nonneg has0.le)) hsqPs0.le
    _ = Nout.eval as * (NrpP2.eval as * NrpB.eval as) * (Ps ^ 2 / √Ps) * (y.β s) ^ (1 - 2 * pExp ρ) := by ring
    _ = Nout.eval as * (NrpP2.eval as * NrpB.eval as) * (Ps ^ (3 / 2 : ℝ) * (y.β s) ^ (1 - 2 * pExp ρ)) := by rw [hP2_div]; ring
    _ ≤ Nout.eval as * (NrpP2.eval as * NrpB.eval as) * (2 * as * (M₀.coeff 0)⁻¹ ^ 2 * Ps ^ (-(1 / 2 : ℝ)) * calS) :=
        mul_le_mul_of_nonneg_left hsh_s.2.2.2.2.2.2.2.2.2.1
          (by have := Nout.eval_nonneg has0.le; have := NrpP2.eval_nonneg has0.le; have := NrpB.eval_nonneg has0.le; positivity)
    _ ≤ Nfin.eval as * (Ps ^ (-(1 / 2 : ℝ)) * calS) := by
        rw [hNfin_eq]
        have hnn : 0 ≤ 2 * (M₀.coeff 0)⁻¹ ^ 2 * (Nout.eval as * (NrpP2.eval as * NrpB.eval as)) * (Ps ^ (-(1 / 2 : ℝ)) * calS) := by
          have := Nout.eval_nonneg has0.le; have := NrpP2.eval_nonneg has0.le; have := NrpB.eval_nonneg has0.le; have := hsh_s.1; positivity
        have hm := mul_le_mul_of_nonneg_right has_le hnn
        linarith only [hm]
    _ ≤ Nfin.eval as * (sharpCore ν ρ M₀ H' (y.state s) * calS) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsc_half hsh_s.1.le) (Nfin.eval_nonneg has0.le)
    _ ≤ Nfin.eval as * sharpCore ν ρ M₀ H' (y.state s) * sp.frakC as * calS := by
        have h1 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) hsc_nn) (sharpFrakC_bounds sp has0.le).1) hsh_s.1.le
        linarith only [h1]

/-! ### 3. Sharp `X²` Row A8 (`Q_t(b_t * (2 h'_t - ε_t) * F_{a,t})`) -/

set_option maxHeartbeats 1800000 in
theorem sharpX_row_A8 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : trajsourcev6_theorem_final_statement PF ρ C)
    (hOp : Need.artificialv4_opnorm_kernel PF C)
    (hEig : Need.frozenallv4_eig_loc PF)
    (hKer : Dyn.VIIB.Need.frozenallv4_kernel PF)
    (hnorms : ct17_norms PF C)
    (hphase : fimiv7_phase_statement' PF ρ C χ)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcr : Need.central_row_bounds PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hFaDiff : Need.geomprepv4_Fa_diff ν C)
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
            (fun t x => (y.state t).b * (2 * derivWithin y.h (Icc s₀ s₁) t - (y.state t).eps ν ρ) * refFaU ν (y.β t) x)
            (fun t x => (y.state t).b * (2 * derivWithin y.h (Icc s₀ s₁) t - (y.state t).eps ν ρ) * refFaV ν (y.β t) x)
          IntegrableOn f (Icc s₀ s) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ s) ∧
          (∫ t in Icc s₀ s, ‖(f t).1‖) ≤ N.eval as * sharpCore ν ρ M₀ H' ys * sp.frakC as * calS := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith only [hν1], hν2.le⟩
  set tp := sharpTubeToCoarseParams sp
  obtain ⟨βct, _, _, hct⟩ := sharpTube_to_coarseTube PF C χ hρ hpν M₀ Ng sp
  obtain ⟨_, Nb, _, Nς, hph_fam⟩ := hphase hχ
  obtain ⟨_, βph, _, hβph_min, hph⟩ := hph_fam M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨σFa, βFa0, hσFa_pos, _, _, hFa_q, hFa_near_q⟩ :=
    fimiv7_Farow_of PF ρ C hcols (Dyn.VI.filteredprepv6_nearby_proved ν C) hEig hOp hFaRows hFaDiff
  obtain ⟨NFa0, hFa0⟩ := hFa_q 0
  obtain ⟨NFaN, βFa1, hβFa1_ge, hFaN⟩ := hFa_near_q M₀ Ng
  obtain ⟨Nker, βker, _, hker_bd⟩ := hKer
  obtain ⟨NFa_n, βFa_n, _, hFa_nbd⟩ := hnorms
  have hcols' := hcols; obtain ⟨Ncol, βcol, _, hcol⟩ := hcols'
  have hFaRows' := hFaRows; obtain ⟨Nfa, βfa, _, hfa_bd, _⟩ := hFaRows'
  have hP34' := hP34; obtain ⟨N34, σimp, β34, Nimp, hσi_pos, _, _, h34_g, _, h34_m, _, _⟩ := hP34'
  obtain ⟨βreg, _, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsc, _, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨_, βsh, _, _, hsh⟩ := sharp_scale_dominance hν1 hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨βJ, _, hJ⟩ := factorJ_ratio_bounds PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng one_pos
  obtain ⟨NrpP2, βrpP2, _, hrpP2⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 2
  obtain ⟨NrpΔ, βrpΔ, _, hrpΔ⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (1 - pExp ρ)
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  let Nfrak : PosPoly := ((((PosPoly.const 1 one_pos).add tp.CD).add tp.CZ).add (tp.K.add tp.Qstar))
  let Nh_core : PosPoly := ((PosPoly.const 2 two_pos).mul Nς).mul ((((PosPoly.const 1 one_pos).add Nb).add
    ((Ng.add (PosPoly.const 2 two_pos)).mul (PosPoly.const (M₀.coeff 0)⁻¹ (inv_pos.mpr M₀.pos_zero))))) |>.add
    ((Ng.add (PosPoly.const 2 two_pos)).mul (PosPoly.const (M₀.coeff 0)⁻¹ (inv_pos.mpr M₀.pos_zero)))
  let Nγ : PosPoly := (Ng.mul Nh_core).mul Nfrak
  let N_far : PosPoly := (Nγ.mul (N34.add Ncol)).mul NrpP2
  obtain ⟨Nout, βpr, _, hpr⟩ := prepared_row_sharpX_bound PF C hThm hOp hcr hFaRows hP34 hρ hpν M₀ Ng
    1 0 1 N_far 6 le_rfl (by norm_num)
  set CΔ : ℝ := Real.exp (|1 - pExp ρ| / 2) * (M₀.coeff 0)⁻¹
  have hCΔ_pos : 0 < CΔ := by have := M₀.pos_zero; positivity
  let NΔ_near : PosPoly := ((PosPoly.const (CΔ * (2 : ℝ) ^ (M₀.deg + NrpΔ.deg)) (by positivity)).mul (M₀.mul (NrpΔ.mul NrpΔ)))
  let Nγ_near : PosPoly := ((PosPoly.const (8 * (2 : ℝ) ^ Nγ.deg) (by positivity)).mul Nγ).mul (NΔ_near.mul NΔ_near)
  let Nnear_tot : PosPoly := Nγ_near.mul
    (NFaN.add (((Nker.add NFa0).mul NFa_n).add ((PosPoly.const 2 two_pos).mul (Nfa.mul (Nimp 0)))))
  let Nfar_tot : PosPoly := (Nout.mul NrpP2).mul (PosPoly.const (M₀.coeff 0)⁻¹ (inv_pos.mpr M₀.pos_zero))
  let Nfin : PosPoly := Nnear_tot.add Nfar_tot
  set βstar : ℝ := max (max (max (max βct βph) (max βFa1 (max βker βFa_n))) (max (max βcol βfa) (max β34 βreg)))
    (max (max (max βsc βsh) (max βJ βrpP2)) (max (max βrpΔ βF) (max βC (max βpr 16))))
  have hβstar_min : βmin ≤ βstar :=
    hβph_min.trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hST s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ s₁, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ s₁, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  have hsub_s : Icc s₀ s ⊆ Icc s₀ s₁ := Icc_subset_Icc_right hs.2
  have hTube := hct y F T s₀ s₁ hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hST
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀
    (fun t ht => (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))
    hH1 hH2 hH3 hTube
  have hph_all := (hph F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))))
    hβ_min hH1 hH2 hH3 hTube).2
  have hsc_all := hsc y s₀ s₁ hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1
  have hsh_s := hsh y s₀ s₁ hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 s hs
  have hJ_s := hJ y s₀ s₁ hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 s hs
  let Ds := PF.coupled (y.β s) hβs; let Ss := PF.five (y.β s) hβs
  let as := refA ν (y.β s); let Ps := refP ν (y.β s); let Δs := deltaScale M₀ ρ as (y.β s)
  let calS := ambientS Ps Δs; let Js := y.factorJ ν ρ s₀ s
  have hβF_le : ∀ t ∈ Icc s₀ s₁, βF ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
  have hβC_le : ∀ t ∈ Icc s₀ s₁, βC ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
  have hβcol_le : ∀ t ∈ Icc s₀ s₁, βcol ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ34_le : ∀ t ∈ Icc s₀ s₁, β34 ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβrpP2_le : ∀ t ∈ Icc s₀ s₁, βrpP2 ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
  have hβrpΔ_le : ∀ t ∈ Icc s₀ s₁, βrpΔ ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
  have hβ16_le : ∀ t ∈ Icc s₀ s₁, (16 : ℝ) ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))
  have hFs := hF (y.β s) (hβF_le s hs) ν hν
  have has50 : 50000 ≤ as := hFs.1
  have has0 : 0 < as := by linarith only [has50]
  have has1 : 1 ≤ as := by linarith only [has50]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hβs0 : 0 < y.β s := by linarith only [hβ16_le s hs]
  have hΔs0 : 0 < Δs := mul_pos (PosPoly.eval_pos M₀ has0.le) (Real.rpow_pos_of_pos hβs0 _)
  -- Scalar coefficient `γraw t = b_t * (2 h_t' - ε_t)` satisfies `|γraw t| ≤ Nγ(at') * Δt ^ 2`
  let γraw : ℝ → ℝ := fun t => (y.state t).b * (2 * derivWithin y.h (Icc s₀ s₁) t - (y.state t).eps ν ρ)
  have hγraw_bd : ∀ t ∈ Icc s₀ s₁, |γraw t| ≤ Nγ.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ^ 2 := fun t ht => by
    have hβt := hβ_min t ht
    let at' := refA ν (y.β t); let Δt := deltaScale M₀ ρ at' (y.β t)
    have hFt := hF (y.β t) (hβF_le t ht) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hβt0 : 0 < y.β t := by linarith only [hβ16_le t ht]
    have hΔt0 : 0 < Δt := mul_pos (PosPoly.eval_pos M₀ hat0.le) (Real.rpow_pos_of_pos hβt0 _)
    have hph_t := hph_all t ht hβt
    have hsc_t := hsc_all t ht
    have hb_bd : |(y.state t).b| ≤ Ng.eval at' * Δt := by
      have h1 := (hH1 t ht).2.2.2.2
      change |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ s₁) t| ≤ Ng.eval at' * Δt at h1
      linarith only [h1, abs_nonneg (y.h t), abs_nonneg (y.cVelOn ν (Icc s₀ s₁) t)]
    have hε_nn : 0 ≤ (y.state t).eps ν ρ := add_nonneg (hH1 t ht).2.2.1 (mul_nonneg (Real.exp_pos _).le hFt.2.2.2.2.2.2.2.1.le)
    have hε_Δ : (y.state t).eps ν ρ ≤ (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹ * Δt :=
      hsc_t.2.2.2.2.2.1.trans ((mul_le_mul_of_nonneg_left hsc_t.2.1 (by have := Ng.eval_nonneg hat0.le; positivity)).trans_eq (by ring))
    have hh'_bd : |derivWithin y.h (Icc s₀ s₁) t| ≤ Nς.eval at' *
        ((tp.CZ.eval at' + (tp.K.eval at' + Nb.eval at' * tp.Qstar.eval at') + tp.CD.eval at') * Δt + (y.state t).eps ν ρ) :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans hph_t.2.2.2
    have hCD := tp.CD.eval_nonneg hat0.le; have hCZ := tp.CZ.eval_nonneg hat0.le
    have hK := tp.K.eval_nonneg hat0.le; have hQ := tp.Qstar.eval_nonneg hat0.le
    have hNb := Nb.eval_nonneg hat0.le; have hNς := Nς.eval_nonneg hat0.le
    have hNf_eq : Nfrak.eval at' = 1 + tp.CD.eval at' + tp.CZ.eval at' + tp.K.eval at' + tp.Qstar.eval at' := by
      dsimp only [Nfrak]; simp only [PosPoly.eval_add, PosPoly.eval_const]; ring
    have h1_Nf : 1 ≤ Nfrak.eval at' := by rw [hNf_eq]; linarith only [hCD, hCZ, hK, hQ]
    have hNh_eq : Nh_core.eval at' = 2 * Nς.eval at' * (1 + Nb.eval at' + (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹) +
        (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹ := by
      dsimp only [Nh_core]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
    have h2h_ε : |2 * derivWithin y.h (Icc s₀ s₁) t - (y.state t).eps ν ρ| ≤ Nh_core.eval at' * Nfrak.eval at' * Δt := by
      have htri : |2 * derivWithin y.h (Icc s₀ s₁) t - (y.state t).eps ν ρ| ≤ 2 * |derivWithin y.h (Icc s₀ s₁) t| + (y.state t).eps ν ρ := by
        have := abs_sub (2 * derivWithin y.h (Icc s₀ s₁) t) ((y.state t).eps ν ρ)
        conv_rhs at this => rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg hε_nn]
        exact this
      have hcore : tp.CZ.eval at' + (tp.K.eval at' + Nb.eval at' * tp.Qstar.eval at') + tp.CD.eval at' +
          (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹ ≤ (1 + Nb.eval at' + (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹) * Nfrak.eval at' := by
        rw [hNf_eq]
        have h1' : 0 ≤ (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹ := by have := Ng.eval_nonneg hat0.le; have := M₀.pos_zero; positivity
        nlinarith only [hNb, hCD, hCZ, hK, hQ, h1']
      have h1' : 2 * |derivWithin y.h (Icc s₀ s₁) t| ≤ 2 * Nς.eval at' * (1 + Nb.eval at' + (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹) * Nfrak.eval at' * Δt := by
        have hε' := mul_le_mul_of_nonneg_left hε_Δ (show 0 ≤ 2 * Nς.eval at' by positivity)
        have hA := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcore hΔt0.le) (show 0 ≤ 2 * Nς.eval at' by positivity)
        linarith only [hh'_bd, hε', hA]
      have h2' : (y.state t).eps ν ρ ≤ (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹ * Nfrak.eval at' * Δt := by
        have hA := le_mul_of_one_le_right (show 0 ≤ (Ng.eval at' + 2) * (M₀.coeff 0)⁻¹ * Δt by have := Ng.eval_nonneg hat0.le; have := M₀.pos_zero; positivity) h1_Nf
        linarith only [hε_Δ, hA]
      rw [hNh_eq]; linarith only [htri, h1', h2']
    dsimp only [γraw]; rw [abs_mul]
    have hmul := mul_le_mul hb_bd h2h_ε (abs_nonneg _) (mul_nonneg (Ng.eval_nonneg hat0.le) hΔt0.le)
    have hNγ_eq : Nγ.eval at' = Ng.eval at' * Nh_core.eval at' * Nfrak.eval at' := by dsimp only [Nγ]; simp [PosPoly.eval_mul]
    rw [hNγ_eq]; linarith only [hmul]
  -- 1. Global causal integrability + `farSet` bound via `prepared_row_sharpX_bound` (`c = 1, J' = 6`)
  let Gu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ s₁ then γraw t * refFaU ν (y.β t) x else 0
  let Gv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ s₁ then γraw t * refFaV ν (y.β t) x else 0
  have hγ_m : Measurable (fun t => if t ∈ Icc s₀ s₁ then γraw t else 0) := by
    have heq : (fun t => if t ∈ Icc s₀ s₁ then γraw t else 0) = fun t =>
        (if t ∈ Icc s₀ s₁ then (y.state t).b else 0) *
          (2 * (if t ∈ Icc s₀ s₁ then derivWithin y.h (Icc s₀ s₁) t else 0) - (if t ∈ Icc s₀ s₁ then (y.state t).eps ν ρ else 0)) := by
      ext t; by_cases ht : t ∈ Icc s₀ s₁
      · simp only [γraw, ite_eq_left ht]
      · simp only [γraw, ite_eq_right ht, mul_zero, sub_self]
    rw [heq]; exact hreg_all.hm_b.mul ((measurable_const.mul hreg_all.hm_h').sub hreg_all.hm_ε)
  have hGu_m : Measurable (Function.uncurry Gu) := by
    have heq : Function.uncurry Gu = fun p => (if p.1 ∈ Icc s₀ s₁ then γraw p.1 else 0) *
        (if p.1 ∈ Icc s₀ s₁ then refFaU ν (y.β p.1) p.2 else 0) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ s₁
      · simp only [Function.uncurry, Gu, ite_eq_left ht]
      · simp only [Function.uncurry, Gu, ite_eq_right ht, mul_zero]
    rw [heq]; exact (hγ_m.comp measurable_fst).mul hreg_all.hm_FaU
  have hGv_m : Measurable (Function.uncurry Gv) := by
    have heq : Function.uncurry Gv = fun p => (if p.1 ∈ Icc s₀ s₁ then γraw p.1 else 0) *
        (if p.1 ∈ Icc s₀ s₁ then refFaV ν (y.β p.1) p.2 else 0) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ s₁
      · simp only [Function.uncurry, Gv, ite_eq_left ht]
      · simp only [Function.uncurry, Gv, ite_eq_right ht, mul_zero]
    rw [heq]; exact (hγ_m.comp measurable_fst).mul hreg_all.hm_FaV
  have hG_bds : ∀ t ∈ Icc s₀ s₁,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
      IsPrepFinite Pt C.Jsp C.Kin (Gu t) (Gv t) ∧
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_far.eval at' * Real.exp (1 * at') ∧
      ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_far.eval at' * Real.exp (1 * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 1 := fun t ht => by
    have hβt := hβ_min t ht
    let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
    have hFt := hF (y.β t) (hβF_le t ht) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
    have hPt1 : 1 ≤ Pt := by linarith only [hPt8]
    have hPt0 : 0 < Pt := by linarith only [hPt8]
    have hβt0 : 0 < y.β t := by linarith only [hβ16_le t ht]
    have hcut_nn : 0 ≤ cutPoint C.Kin Pt := cutPoint_Kin_nonneg_of_P8' C hPt8
    have hΔ1 : deltaScale M₀ ρ at' (y.β t) ≤ 1 := (hsc_all t ht).2.2.2.2.1
    have hΔ0 : 0 ≤ deltaScale M₀ ρ at' (y.β t) := by unfold deltaScale; have := M₀.eval_nonneg hat0.le; positivity
    have hγ1 : |γraw t| ≤ Nγ.eval at' := (hγraw_bd t ht).trans
      (mul_le_of_le_one_right (Nγ.eval_nonneg hat0.le) (by nlinarith only [hΔ0, hΔ1]))
    have hP2_exp : Pt ^ 2 ≤ NrpP2.eval at' * Real.exp (1 * at') := by
      have h1 := (hrpP2 (y.β t) (hβrpP2_le t ht)).2.2.1
      change Pt ^ (2 : ℝ) ≤ NrpP2.eval at' * Real.exp (2 / 2 * at') at h1
      simpa only [show Pt ^ (2 : ℝ) = Pt ^ 2 by norm_cast, show (2 / 2 : ℝ) = 1 by norm_num] using h1
    have hg_t := h34_g (y.β t) (hβ34_le t ht)
    have hcol_t := (hcol (y.β t) hβt (hβcol_le t ht)).2.1
    change ∀ x ≥ 0, |refFaU ν (y.β t) x| + |refFaV ν (y.β t) x| ≤ Ncol.eval at' * Pt * (1 + x) at hcol_t
    have hNf_eval : N_far.eval at' = Nγ.eval at' * (N34.eval at' + Ncol.eval at') * NrpP2.eval at' := by
      dsimp only [N_far]; simp only [PosPoly.eval_mul, PosPoly.eval_add]
    have hG_pt : ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_far.eval at' * Real.exp (1 * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 1 := fun x hx => by
      simp only [Gu, Gv, ite_eq_left ht, Real.rpow_zero, mul_one, pow_one, abs_mul, ← mul_add]
      have h1 := mul_le_mul hγ1 (hcol_t x hx) (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Nγ.eval_nonneg hat0.le)
      have hP_le : Pt ≤ Pt ^ 2 := by nlinarith only [hPt1]
      have h2 : Nγ.eval at' * (Ncol.eval at' * Pt * (1 + x)) ≤
          Nγ.eval at' * Ncol.eval at' * (NrpP2.eval at' * Real.exp (1 * at')) * (1 + x) := by
        have hA := mul_le_mul_of_nonneg_left (hP_le.trans hP2_exp) (mul_nonneg (Nγ.eval_nonneg hat0.le) (Ncol.eval_nonneg hat0.le))
        have hB := mul_le_mul_of_nonneg_right hA (show 0 ≤ 1 + x by linarith only [hx])
        linarith only [hB]
      rw [hNf_eval]
      have hnn : 0 ≤ Nγ.eval at' * N34.eval at' * NrpP2.eval at' * Real.exp (1 * at') * (1 + x) := by
        have := Nγ.eval_nonneg hat0.le; have := N34.eval_nonneg hat0.le; have := NrpP2.eval_nonneg hat0.le; positivity
      linarith only [h1, h2, hnn]
    have hG_fin : IsPrepFinite Pt C.Jsp C.Kin (Gu t) (Gv t) :=
      isPrepFinite_of_poly_bound (M := N_far.eval at' * Real.exp (1 * at')) (k := 1)
        (by have := N_far.eval_nonneg hat0.le; positivity) (by norm_num; linarith only [C.hJsp]) hcut_nn
        fun x hx => by simpa only [Real.rpow_zero, mul_one] using hG_pt x hx
    have hfin_Fa : IsPrepFinite Pt C.Jsp C.Kin (fun x => refFaU ν (y.β t) x / Pt ^ 2) (fun x => refFaV ν (y.β t) x / Pt ^ 2) :=
      isPrepFinite_of_poly_bound (M := Ncol.eval at') (k := 1) (Ncol.eval_nonneg hat0.le)
        (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => by
          rw [abs_div, abs_div, abs_of_pos (sq_pos_of_pos hPt0), ← add_div, div_le_iff₀ (sq_pos_of_pos hPt0), pow_one]
          have h1 := hcol_t x hx
          have hP_le : Pt ≤ Pt ^ 2 := by nlinarith only [hPt1]
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_le (Ncol.eval_nonneg hat0.le)) (show 0 ≤ 1 + x by linarith only [hx])
          linarith only [h1, h2]
    have hG_prep : prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_far.eval at' * Real.exp (1 * at') := by
      let sc := γraw t * Pt ^ 2
      have hGu_eq : Gu t = fun x => sc * (refFaU ν (y.β t) x / Pt ^ 2) := by
        funext x; simp only [Gu, ite_eq_left ht, sc]; field_simp [(sq_pos_of_pos hPt0).ne']
      have hGv_eq : Gv t = fun x => sc * (refFaV ν (y.β t) x / Pt ^ 2) := by
        funext x; simp only [Gv, ite_eq_left ht, sc]; field_simp [(sq_pos_of_pos hPt0).ne']
      rw [hGu_eq, hGv_eq]
      have hsc_bd : |sc| ≤ Nγ.eval at' * NrpP2.eval at' * Real.exp (1 * at') := by
        dsimp only [sc]; rw [abs_mul, abs_of_pos (sq_pos_of_pos hPt0)]
        exact (mul_le_mul hγ1 hP2_exp (sq_nonneg Pt) (Nγ.eval_nonneg hat0.le)).trans_eq (by ring)
      have hsm := (prepFnNorm_smul_le (a := at') (H := C.H) (c := sc) hPt0.le hcut_nn hfin_Fa).trans
        (mul_le_mul hsc_bd hg_t.1 (prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) hPt0.le hcut_nn _ _)
          (by have := Nγ.eval_nonneg hat0.le; have := NrpP2.eval_nonneg hat0.le; positivity))
      rw [hNf_eval]
      have hnn := mul_nonneg (mul_nonneg (Nγ.eval_nonneg hat0.le) (Ncol.eval_nonneg hat0.le))
        (mul_nonneg (NrpP2.eval_nonneg hat0.le) (Real.exp_pos (1 * at')).le)
      linarith only [hsm, hnn]
    exact ⟨hG_fin, hG_prep, hG_pt⟩
  have hpr_res := (hpr y s₀ s₁ Gu Gv hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))))
    hH1 hGu_m hGv_m hG_bds s hs hβs).2
  let f := projRowKernel PF ρ y s₀ s hβs
    (fun t x => γraw t * refFaU ν (y.β t) x) (fun t x => γraw t * refFaV ν (y.β t) x)
  have hcongr : Set.EqOn (projRowKernel PF ρ y s₀ s hβs Gu Gv) f (Icc s₀ s) := fun t ht => by
    dsimp only [f]; unfold projRowKernel
    have h1 : Gu t = fun x => γraw t * refFaU ν (y.β t) x := by funext x; simp only [Gu, ite_eq_left (hsub_s ht)]
    have h2 : Gv t = fun x => γraw t * refFaV ν (y.β t) x := by funext x; simp only [Gv, ite_eq_left (hsub_s ht)]
    simp only [h1, h2]
  have hf_int : IntegrableOn f (Icc s₀ s) := hpr_res.1.congr_fun hcongr measurableSet_Icc
  have hf_Xint : IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ s) :=
    hpr_res.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc
  -- Split `Icc s₀ s = nearSet ∪ farSet`
  let nearAll : Set ℝ := {t ∈ Icc s₀ s₁ | |refA ν (y.β t) - as| ≤ 1}
  let nearSet : Set ℝ := {t ∈ Icc s₀ s | |refA ν (y.β t) - as| ≤ 1}
  let farSet : Set ℝ := Icc s₀ s ∩ {t | 1 < |refA ν (y.β t) - as|}
  have hca : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ s₁) := fun t ht => by
    obtain ⟨_, _, _, _, da, _, _, _, _, _, _, _, _⟩ := hC (y.β t) (hβC_le t ht) ν hν
    exact da.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hfar_m : MeasurableSet farSet := by
    let g : ℝ → ℝ := (Icc s₀ s₁).piecewise (fun t => |refA ν (y.β t) - as|) (fun _ => 0)
    have hg_m : Measurable g := ((hca.sub continuousOn_const).abs).measurable_piecewise continuousOn_const measurableSet_Icc
    have heq : farSet = Icc s₀ s ∩ g ⁻¹' Ioi 1 := by
      ext t; simp only [farSet, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi, g]
      exact ⟨fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, hsub_s ht] using h1⟩,
        fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, hsub_s ht] using h1⟩⟩
    rw [heq]; exact measurableSet_Icc.inter (hg_m measurableSet_Ioi)
  have hnear_m : MeasurableSet nearSet := by
    let g : ℝ → ℝ := (Icc s₀ s₁).piecewise (fun t => |refA ν (y.β t) - as|) (fun _ => 2)
    have hg_m : Measurable g := ((hca.sub continuousOn_const).abs).measurable_piecewise continuousOn_const measurableSet_Icc
    have heq : nearSet = Icc s₀ s ∩ g ⁻¹' Iic 1 := by
      ext t; simp only [nearSet, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic, g]
      exact ⟨fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, hsub_s ht] using h1⟩,
        fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, hsub_s ht] using h1⟩⟩
    rw [heq]; exact measurableSet_Icc.inter (hg_m measurableSet_Iic)
  have hnearAll_m : MeasurableSet nearAll := by
    let g : ℝ → ℝ := (Icc s₀ s₁).piecewise (fun t => |refA ν (y.β t) - as|) (fun _ => 2)
    have hg_m : Measurable g := ((hca.sub continuousOn_const).abs).measurable_piecewise continuousOn_const measurableSet_Icc
    have heq : nearAll = Icc s₀ s₁ ∩ g ⁻¹' Iic 1 := by
      ext t; simp only [nearAll, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic, g]
      exact ⟨fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, ht] using h1⟩,
        fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, ht] using h1⟩⟩
    rw [heq]; exact measurableSet_Icc.inter (hg_m measurableSet_Iic)
  have hnear_sub_all : nearSet ⊆ nearAll := fun _ ht => ⟨hsub_s ht.1, ht.2⟩
  have hunion : Icc s₀ s = nearSet ∪ farSet := by
    ext t; simp only [nearSet, farSet, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro ht; rcases le_or_gt |refA ν (y.β t) - as| 1 with h | h; exact Or.inl ⟨ht, h⟩; exact Or.inr ⟨ht, h⟩
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hdisj : Disjoint nearSet farSet := Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1.2 h2.2
  -- 2. `farSet` bound: `∫_{farSet} ‖(f t).1‖ ≤ Nfar_tot(as) * Ps ^ (-1/2) * calS`
  have hfar_bd : (∫ t in farSet, ‖(f t).1‖) ≤ Nfar_tot.eval as * (Ps ^ (-(1 / 2 : ℝ)) * calS) := by
    have heq : (∫ t in farSet, ‖(f t).1‖) = ∫ t in farSet, ‖(projRowKernel PF ρ y s₀ s hβs Gu Gv t).1‖ :=
      setIntegral_congr_fun hfar_m fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht.1).symm
    refine heq.le.trans (hpr_res.2.2.2.trans ?_)
    have h1 := (hrpP2 (y.β s) (hβrpP2_le s hs)).2.2.2
    rw [show Ps ^ (2 : ℝ) = Ps ^ 2 by norm_cast, show (2 / 2 : ℝ) = 1 by norm_num] at h1
    have h2 : Nout.eval as * Real.exp (1 * as) / Ps ^ (6 : ℝ) ≤ Nout.eval as * NrpP2.eval as * Ps ^ (-4 : ℝ) := by
      have hA := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nout.eval_nonneg has0.le))
        (Real.rpow_pos_of_pos hPs0 (6 : ℝ)).le
      refine hA.trans_eq ?_
      have hP4 : Ps ^ 2 / Ps ^ (6 : ℝ) = Ps ^ (-4 : ℝ) := by
        rw [← Real.rpow_natCast Ps 2, ← Real.rpow_sub hPs0]; norm_num
      rw [mul_assoc, mul_div_assoc, mul_div_assoc, hP4, ← mul_assoc]
    have h3 : Ps ^ (-4 : ℝ) ≤ (M₀.coeff 0)⁻¹ * Ps ^ (-(1 / 2 : ℝ)) * calS := hsh_s.2.2.2.2.2.2.2.2.2.2.1
    have hNf_eq : Nfar_tot.eval as = Nout.eval as * NrpP2.eval as * (M₀.coeff 0)⁻¹ := by
      dsimp only [Nfar_tot]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (Nout.eval_nonneg has0.le) (NrpP2.eval_nonneg has0.le))
    rw [hNf_eq]; linarith only [h2, h4]
  -- 3. `nearSet` bound via `fimiv7_Farow_of` + `hKer` + `hnorms` + `h34_m`
  have hceps : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ s₁) := by
    refine chartPathCtx_continuousOn_eps hctx.toChartPathCtx (fun β hβ' => ?_) (fun t ht => hβC_le t ht)
    obtain ⟨_, _, _, _, da, _, _, _, _, dμ, _, _, _⟩ := hC β hβ' ν hν
    exact ⟨da.continuousAt, dμ.continuousAt⟩
  have hcJ : ContinuousOn (fun t => y.factorJ ν ρ s₀ t) (Icc s₀ s₁) := fun t ht =>
    (chartPathCtx_hasDerivWithinAt_factorJ hctx.s₀_lt_s₁ hceps ht).continuousWithinAt
  let γeff : ℝ → ℝ := nearAll.indicator fun t => (Js / y.factorJ ν ρ s₀ t) * γraw t
  have hγeff_m : Measurable γeff := by
    let rJ_ext : ℝ → ℝ := (Icc s₀ s₁).piecewise (fun t => Js / y.factorJ ν ρ s₀ t) (fun _ => 0)
    have hrJ_m : Measurable rJ_ext :=
      (continuousOn_const.div hcJ fun t _ => (Real.exp_pos _).ne').measurable_piecewise continuousOn_const measurableSet_Icc
    have heq : γeff = nearAll.indicator (fun t => rJ_ext t * (if t ∈ Icc s₀ s₁ then γraw t else 0)) := by
      ext t; by_cases ht : t ∈ nearAll
      · simp only [γeff, Set.indicator_of_mem ht, rJ_ext, Set.piecewise_eq_of_mem _ _ _ ht.1, ite_eq_left ht.1]
      · simp only [γeff, Set.indicator_of_notMem ht]
    rw [heq]; exact (hrJ_m.mul hγ_m).indicator hnearAll_m
  let γstar : ℝ := Nγ_near.eval as * Δs ^ 2
  have hγstar_nn : 0 ≤ γstar := mul_nonneg (Nγ_near.eval_nonneg has0.le) (sq_nonneg Δs)
  have hγeff_bd : ∀ t ∈ Icc s₀ s₁, βmin ≤ y.β t ∧ |γeff t| ≤ γstar := fun t ht => by
    refine ⟨hβ_min t ht, ?_⟩
    by_cases hnt : t ∈ nearAll
    · simp only [γeff, Set.indicator_of_mem hnt, abs_mul]
      let at' := refA ν (y.β t); let Δt := deltaScale M₀ ρ at' (y.β t)
      have hat_le : at' ≤ as + 1 := by linarith only [(abs_le.mp hnt.2).2]
      have hFt := hF (y.β t) (hβF_le t ht) ν hν
      have hat0 : 0 < at' := by linarith only [hFt.1]
      have hJ8 : Js / y.factorJ ν ρ s₀ t ≤ 8 := (hJ_s t ht).2.2.1 hnt.2
      have hJ0 : 0 < Js / y.factorJ ν ρ s₀ t := (hJ_s t ht).1
      have hΔt_le : Δt ≤ NΔ_near.eval as * Δs := by
        have h1 := (hrpΔ (y.β t) (hβrpΔ_le t ht)).1
        have h2 := (hrpΔ (y.β s) (hβrpΔ_le s hs)).2.1
        have hexp_diff : Real.exp (((1 - pExp ρ) / 2) * at') ≤ Real.exp (|1 - pExp ρ| / 2) * Real.exp (((1 - pExp ρ) / 2) * as) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have h1' : ((1 - pExp ρ) / 2) * (at' - as) ≤ |((1 - pExp ρ) / 2) * (at' - as)| := le_abs_self _
          simp only [abs_mul, abs_div, abs_two] at h1'
          have h2' := mul_le_of_le_one_right (div_nonneg (abs_nonneg (1 - pExp ρ)) zero_le_two) hnt.2
          linarith only [h1', h2']
        have hM0_le : M₀.coeff 0 ≤ M₀.eval as := by
          have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
          simpa [PosPoly.eval] using Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg has0.le j)) h0
        have hβΔ : (y.β s) ^ (1 - pExp ρ) ≤ (M₀.coeff 0)⁻¹ * Δs := by
          have hΔlo : M₀.coeff 0 * (y.β s) ^ (1 - pExp ρ) ≤ Δs := mul_le_mul_of_nonneg_right hM0_le (Real.rpow_nonneg hβs0.le _)
          have := mul_le_mul_of_nonneg_left hΔlo (inv_nonneg.mpr M₀.pos_zero.le)
          rwa [← mul_assoc, inv_mul_cancel₀ M₀.pos_zero.ne', one_mul] at this
        have hM0_at : M₀.eval at' ≤ (2 : ℝ) ^ M₀.deg * M₀.eval as :=
          (M₀.eval_mono hat0.le hat_le).trans (posPoly_eval_add_one_le M₀ has1)
        have hNrp_at : NrpΔ.eval at' ≤ (2 : ℝ) ^ NrpΔ.deg * NrpΔ.eval as :=
          (NrpΔ.eval_mono hat0.le hat_le).trans (posPoly_eval_add_one_le NrpΔ has1)
        have hbt_le : (y.β t) ^ (1 - pExp ρ) ≤ (2 : ℝ) ^ NrpΔ.deg * NrpΔ.eval as * (CΔ * NrpΔ.eval as * Δs) := by
          have hA : NrpΔ.eval at' * Real.exp (((1 - pExp ρ) / 2) * at') ≤
              ((2 : ℝ) ^ NrpΔ.deg * NrpΔ.eval as) * (Real.exp (|1 - pExp ρ| / 2) * (NrpΔ.eval as * ((M₀.coeff 0)⁻¹ * Δs))) :=
            mul_le_mul hNrp_at (hexp_diff.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hβΔ (NrpΔ.eval_nonneg has0.le))) (Real.exp_pos _).le))
              (Real.exp_pos _).le (by have := NrpΔ.eval_nonneg has0.le; positivity)
          exact h1.trans (hA.trans_eq (by dsimp only [CΔ]; ring))
        have hND_eq : NΔ_near.eval as = CΔ * (2 : ℝ) ^ (M₀.deg + NrpΔ.deg) * (M₀.eval as * (NrpΔ.eval as * NrpΔ.eval as)) := by
          dsimp only [NΔ_near]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
        unfold Δt deltaScale
        have hmul := mul_le_mul hM0_at hbt_le (Real.rpow_nonneg (by linarith only [hβ16_le t ht]) _)
          (by have := M₀.eval_nonneg has0.le; positivity)
        refine hmul.trans_eq ?_; rw [hND_eq, pow_add]; ring
      have hNγ_at : Nγ.eval at' ≤ (2 : ℝ) ^ Nγ.deg * Nγ.eval as :=
        (Nγ.eval_mono hat0.le hat_le).trans (posPoly_eval_add_one_le Nγ has1)
      have hβt0 : 0 < y.β t := by linarith only [hβ16_le t ht]
      have hΔt_nn : 0 ≤ Δt := by unfold Δt deltaScale; have := M₀.eval_nonneg hat0.le; positivity
      have hγt := (hγraw_bd t ht).trans (mul_le_mul hNγ_at (pow_le_pow_left₀ hΔt_nn hΔt_le 2) (sq_nonneg Δt) (by have := Nγ.eval_nonneg has0.le; positivity))
      rw [abs_of_pos hJ0]
      have htot := mul_le_mul hJ8 hγt (abs_nonneg _) (by norm_num)
      refine htot.trans_eq ?_
      dsimp only [γstar, Nγ_near]; simp only [PosPoly.eval_mul, PosPoly.eval_const]; ring
    · simp only [γeff, Set.indicator_of_notMem hnt, abs_zero]; exact hγstar_nn
  have hFa_near := hFaN y s₀ s₁ γeff γstar hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))))
    hγeff_m hγeff_bd hH1 s hs hβs
  have hFa_stat := hFa0 (y.β s) hβs
    (hβFa1_ge.trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs))))))
  have hker_s := hker_bd (y.β s) hβs
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs))))))
    (refColAt ν (y.β s) as)
  have hFa_ns := (hFa_nbd (y.β s) hβs
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs))))))).2.1
  have hfa_s := hfa_bd (y.β s) hβs
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))))
  -- Pointwise decomposition on `nearSet`
  let diffQF : ℝ → H2Space as := fun t =>
    if ht : βmin ≤ y.β t then
      let St := PF.five (y.β t) ht
      let QFt : H2Space as :=
        (R10.toLpOU as (fun x => ((refFaU ν (y.β t) x -
          St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .weak x -
          St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .amp x) : ℂ)),
         R10.toLpOU as (fun x => ((refFaV ν (y.β t) x -
          St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .weak x -
          St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .amp x) : ℂ)))
      ((γeff t : ℝ) : ℂ) • (QFt - Ss.projComp (refColAt ν (y.β s) as))
    else 0
  have hf_decomp : ∀ t ∈ nearSet,
      f t = Ss.splitKernel (s - t) (diffQF t, 0) +
        ((γeff t : ℝ) : ℂ) • Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0) +
        (-(((γeff t : ℝ) : ℂ) * Ss.psi .weak (refColAt ν (y.β s) as))) • Ss.splitKernel (s - t) ((Ss.phi .weak : H2Space as), 0) +
        (-(((γeff t : ℝ) : ℂ) * Ss.psi .amp (refColAt ν (y.β s) as))) • Ss.splitKernel (s - t) ((Ss.phi .amp : H2Space as), 0) := by
    intro t ht
    have ht1 : t ∈ Icc s₀ s₁ := hsub_s ht.1
    have htA : t ∈ nearAll := hnear_sub_all ht
    have hβt := hβ_min t ht1
    let at' := refA ν (y.β t); let Pt := refP ν (y.β t); let St := PF.five (y.β t) hβt
    have hFt := hF (y.β t) (hβF_le t ht1) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hFaU_m : Measurable (refFaU ν (y.β t)) := by
      simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht1] using hreg_all.hm_FaU.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hFaV_m : Measurable (refFaV ν (y.β t)) := by
      simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht1] using hreg_all.hm_FaV.comp ((measurable_const (a := t)).prodMk measurable_id)
    have hcol_t := (hcol (y.β t) hβt (hβcol_le t ht1)).2.1
    change ∀ x ≥ 0, |refFaU ν (y.β t) x| + |refFaV ν (y.β t) x| ≤ Ncol.eval at' * Pt * (1 + x) at hcol_t
    have hFaU_mem_t : MemLp (fun x => (refFaU ν (y.β t) x : ℂ)) 2 (ouMeasure at') :=
      memLp_ouMeasure_of_poly_bound (M := Ncol.eval at' * Pt) hat0 1 hFaU_m fun x hx => by linarith only [hcol_t x hx, abs_nonneg (refFaV ν (y.β t) x)]
    have hFaV_mem_t : MemLp (fun x => (refFaV ν (y.β t) x : ℂ)) 2 (ouMeasure at') :=
      memLp_ouMeasure_of_poly_bound (M := Ncol.eval at' * Pt) hat0 1 hFaV_m fun x hx => by linarith only [hcol_t x hx, abs_nonneg (refFaU ν (y.β t) x)]
    have hFaU_mem_s : MemLp (fun x => (refFaU ν (y.β t) x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := Ncol.eval at' * Pt) has0 1 hFaU_m fun x hx => by linarith only [hcol_t x hx, abs_nonneg (refFaV ν (y.β t) x)]
    have hFaV_mem_s : MemLp (fun x => (refFaV ν (y.β t) x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_poly_bound (M := Ncol.eval at' * Pt) has0 1 hFaV_m fun x hx => by linarith only [hcol_t x hx, abs_nonneg (refFaU ν (y.β t) x)]
    have hphi_mem_s : ∀ i ∈ centralModes, MemLp (fun x => (St.phiU i x : ℂ)) 2 (ouMeasure as) ∧ MemLp (fun x => (St.phiV i x : ℂ)) 2 (ouMeasure as) := fun i hi => by
      have hDt := PF.coupled (y.β t) hβt
      have hcU : Continuous (St.phiU i) := by
        unfold FiveModeData.phiU
        have h1 := (ouRep_spec hDt.ha (R10.pairFormDomain.of_ouDomain (St.phi i).2).1).1
        exact Complex.continuous_re.comp (continuousOn_univ.mp (h1.comp continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _)))
      have hcV : Continuous (St.phiV i) := by
        unfold FiveModeData.phiV
        have h1 := (ouRep_spec hDt.ha (R10.pairFormDomain.of_ouDomain (St.phi i).2).2).1
        exact Complex.continuous_re.comp (continuousOn_univ.mp (h1.comp continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _)))
      have h34_t := (h34_m (y.β t) hβt (hβ34_le t ht1) i hi).1
      change ∀ x ≥ 0, |St.phiU i x| + |St.phiV i x| ≤ N34.eval at' * √Pt * (1 + x) ^ 2 at h34_t
      exact ⟨memLp_ouMeasure_of_poly_bound (M := N34.eval at' * √Pt) has0 2 hcU.measurable fun x hx => by linarith only [h34_t x hx, abs_nonneg (St.phiV i x)],
        memLp_ouMeasure_of_poly_bound (M := N34.eval at' * √Pt) has0 2 hcV.measurable fun x hx => by linarith only [h34_t x hx, abs_nonneg (St.phiU i x)]⟩
    have hw_mem : ModeIdx.weak ∈ centralModes := by simp [centralModes]
    have ha_mem : ModeIdx.amp ∈ centralModes := by simp [centralModes]
    let QFt : H2Space as :=
      (R10.toLpOU as (fun x => ((refFaU ν (y.β t) x - St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .weak x -
          St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .amp x) : ℂ)),
       R10.toLpOU as (fun x => ((refFaV ν (y.β t) x - St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .weak x -
          St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .amp x) : ℂ)))
    have hQF_memU : MemLp (fun x => ((refFaU ν (y.β t) x - St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .weak x -
        St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .amp x) : ℂ)) 2 (ouMeasure as) := by
      have h1 : (fun x => ((refFaU ν (y.β t) x - St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .weak x -
          St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .amp x) : ℂ)) =
          fun x => (refFaU ν (y.β t) x : ℂ) - ((St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) : ℝ) : ℂ) * (St.phiU .weak x : ℂ) -
            ((St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) : ℝ) : ℂ) * (St.phiU .amp x : ℂ) := by funext x; ring
      rw [h1]; exact (hFaU_mem_s.sub ((hphi_mem_s .weak hw_mem).1.const_mul _)).sub ((hphi_mem_s .amp ha_mem).1.const_mul _)
    have hQF_memV : MemLp (fun x => ((refFaV ν (y.β t) x - St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .weak x -
        St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .amp x) : ℂ)) 2 (ouMeasure as) := by
      have h1 : (fun x => ((refFaV ν (y.β t) x - St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .weak x -
          St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .amp x) : ℂ)) =
          fun x => (refFaV ν (y.β t) x : ℂ) - ((St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) : ℝ) : ℂ) * (St.phiV .weak x : ℂ) -
            ((St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) : ℝ) : ℂ) * (St.phiV .amp x : ℂ) := by funext x; ring
      rw [h1]; exact (hFaV_mem_s.sub ((hphi_mem_s .weak hw_mem).2.const_mul _)).sub ((hphi_mem_s .amp ha_mem).2.const_mul _)
    have hsrc_eq : ((R10.toLpOU as (fun x => (((if h : βmin ≤ y.β t then γraw t * refFaU ν (y.β t) x -
          ∑ i ∈ centralModes, (PF.five (y.β t) h).psiFn i (fun x => γraw t * refFaU ν (y.β t) x) (fun x => γraw t * refFaV ν (y.β t) x) *
            (PF.five (y.β t) h).phiU i x else 0) : ℝ) : ℂ)),
        R10.toLpOU as (fun x => (((if h : βmin ≤ y.β t then γraw t * refFaV ν (y.β t) x -
          ∑ i ∈ centralModes, (PF.five (y.β t) h).psiFn i (fun x => γraw t * refFaU ν (y.β t) x) (fun x => γraw t * refFaV ν (y.β t) x) *
            (PF.five (y.β t) h).phiV i x else 0) : ℝ) : ℂ))) : H2Space as) = ((γraw t : ℝ) : ℂ) • QFt := by
      have hU : (fun x => (((if h : βmin ≤ y.β t then γraw t * refFaU ν (y.β t) x -
          ∑ i ∈ centralModes, (PF.five (y.β t) h).psiFn i (fun x => γraw t * refFaU ν (y.β t) x) (fun x => γraw t * refFaV ν (y.β t) x) *
            (PF.five (y.β t) h).phiU i x else 0) : ℝ) : ℂ)) =
          fun x => ((γraw t : ℝ) : ℂ) * ((refFaU ν (y.β t) x - St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .weak x -
            St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .amp x) : ℂ) := by
        funext x; rw [dite_eq_left hβt]; simp only [centralModes, Finset.sum_insert, Finset.mem_singleton, reduceCtorEq, not_false_eq_true, Finset.sum_singleton]
        rw [psiFn_smul_of_memLp St .weak (γraw t) hFaU_mem_t hFaV_mem_t, psiFn_smul_of_memLp St .amp (γraw t) hFaU_mem_t hFaV_mem_t]
        push_cast; ring
      have hV : (fun x => (((if h : βmin ≤ y.β t then γraw t * refFaV ν (y.β t) x -
          ∑ i ∈ centralModes, (PF.five (y.β t) h).psiFn i (fun x => γraw t * refFaU ν (y.β t) x) (fun x => γraw t * refFaV ν (y.β t) x) *
            (PF.five (y.β t) h).phiV i x else 0) : ℝ) : ℂ)) =
          fun x => ((γraw t : ℝ) : ℂ) * ((refFaV ν (y.β t) x - St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .weak x -
            St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .amp x) : ℂ) := by
        funext x; rw [dite_eq_left hβt]; simp only [centralModes, Finset.sum_insert, Finset.mem_singleton, reduceCtorEq, not_false_eq_true, Finset.sum_singleton]
        rw [psiFn_smul_of_memLp St .weak (γraw t) hFaU_mem_t hFaV_mem_t, psiFn_smul_of_memLp St .amp (γraw t) hFaU_mem_t hFaV_mem_t]
        push_cast; ring
      rw [hU, hV, toLpOU_smul_of_memLp _ hQF_memU, toLpOU_smul_of_memLp _ hQF_memV]; rfl
    dsimp only [f, projRowKernel]; rw [hsrc_eq]
    have hsm : ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t) (((γraw t : ℝ) : ℂ) • QFt, 0) =
        Ss.splitKernel (s - t) (((γeff t : ℝ) : ℂ) • QFt, 0) := by
      rw [← splitKernel_smul, Prod.smul_mk, smul_zero, smul_smul]
      congr 2; dsimp only [γeff]; rw [Set.indicator_of_mem htA]; push_cast; rfl
    rw [hsm]
    have hQFt_sp : ((γeff t : ℝ) : ℂ) • QFt = diffQF t + ((γeff t : ℝ) : ℂ) • refColAt ν (y.β s) as +
        (-(((γeff t : ℝ) : ℂ) * Ss.psi .weak (refColAt ν (y.β s) as))) • (Ss.phi .weak : H2Space as) +
        (-(((γeff t : ℝ) : ℂ) * Ss.psi .amp (refColAt ν (y.β s) as))) • (Ss.phi .amp : H2Space as) := by
      dsimp only [diffQF]; rw [dite_eq_left hβt]
      have hpc : Ss.projComp (refColAt ν (y.β s) as) = refColAt ν (y.β s) as -
          (Ss.psi .weak (refColAt ν (y.β s) as) • (Ss.phi .weak : H2Space as) +
           Ss.psi .amp (refColAt ν (y.β s) as) • (Ss.phi .amp : H2Space as)) := by
        unfold FiveModeData.projComp; rw [sub_apply, ContinuousLinearMap.id_apply, projCentral_eq_sum]
        simp [centralModes]
      rw [hpc, smul_sub, smul_sub, smul_add, smul_smul, smul_smul, neg_smul, neg_smul]
      abel
    rw [hQFt_sp]
    have hpair : (diffQF t + ((γeff t : ℝ) : ℂ) • refColAt ν (y.β s) as +
        (-(((γeff t : ℝ) : ℂ) * Ss.psi .weak (refColAt ν (y.β s) as))) • (Ss.phi .weak : H2Space as) +
        (-(((γeff t : ℝ) : ℂ) * Ss.psi .amp (refColAt ν (y.β s) as))) • (Ss.phi .amp : H2Space as), (0 : ℂ)) =
        (diffQF t, (0 : ℂ)) + ((γeff t : ℝ) : ℂ) • (refColAt ν (y.β s) as, (0 : ℂ)) +
        (-(((γeff t : ℝ) : ℂ) * Ss.psi .weak (refColAt ν (y.β s) as))) • ((Ss.phi .weak : H2Space as), (0 : ℂ)) +
        (-(((γeff t : ℝ) : ℂ) * Ss.psi .amp (refColAt ν (y.β s) as))) • ((Ss.phi .amp : H2Space as), (0 : ℂ)) := by
      ext <;> simp
    rw [hpair, splitKernel_add, splitKernel_add, splitKernel_add, splitKernel_smul, splitKernel_smul, splitKernel_smul]
  have hnear_Xpt : ∀ᵐ t ∂(volume.restrict nearSet),
      ‖(f t).1‖ ≤
        ‖(Ss.splitKernel (s - t) (diffQF t, 0)).1‖ +
        γstar * ‖(Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1‖ +
        (γstar * ‖Ss.psi .weak (refColAt ν (y.β s) as)‖) * ‖(Ss.splitKernel (s - t) ((Ss.phi .weak : H2Space as), 0)).1‖ +
        (γstar * ‖Ss.psi .amp (refColAt ν (y.β s) as)‖) * ‖(Ss.splitKernel (s - t) ((Ss.phi .amp : H2Space as), 0)).1‖ := by
    filter_upwards [ae_restrict_mem hnear_m] with t ht
    rw [hf_decomp t ht]
    have hγt : |γeff t| ≤ γstar := (hγeff_bd t (hsub_s ht.1)).2
    let v1 : H2Space as := (Ss.splitKernel (s - t) (diffQF t, 0)).1
    let v2 : H2Space as := (((γeff t : ℝ) : ℂ) • Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1
    let v3 : H2Space as := ((-(((γeff t : ℝ) : ℂ) * Ss.psi .weak (refColAt ν (y.β s) as))) • Ss.splitKernel (s - t) ((Ss.phi .weak : H2Space as), 0)).1
    let v4 : H2Space as := ((-(((γeff t : ℝ) : ℂ) * Ss.psi .amp (refColAt ν (y.β s) as))) • Ss.splitKernel (s - t) ((Ss.phi .amp : H2Space as), 0)).1
    have htri : ‖(v1 + v2 + v3 + v4)‖ ≤ ‖v1‖ + ‖v2‖ + ‖v3‖ + ‖v4‖ :=
      (norm_add_le (v1 + v2 + v3) v4).trans (add_le_add ((norm_add_le (v1 + v2) v3).trans (add_le_add (norm_add_le v1 v2) le_rfl)) le_rfl)
    have htri' : ‖(Ss.splitKernel (s - t) (diffQF t, 0) +
        ((γeff t : ℝ) : ℂ) • Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0) +
        (-(((γeff t : ℝ) : ℂ) * Ss.psi .weak (refColAt ν (y.β s) as))) • Ss.splitKernel (s - t) ((Ss.phi .weak : H2Space as), 0) +
        (-(((γeff t : ℝ) : ℂ) * Ss.psi .amp (refColAt ν (y.β s) as))) • Ss.splitKernel (s - t) ((Ss.phi .amp : H2Space as), 0)).1‖ ≤
        ‖v1‖ + ‖v2‖ + ‖v3‖ + ‖v4‖ := by
      simpa only [Prod.fst_add] using htri
    simp only [v1, v2, v3, v4, Prod.smul_fst, norm_smul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri'
    have hsc2 := mul_le_mul_of_nonneg_right hγt (norm_nonneg (Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1)
    have hsc3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγt (norm_nonneg (Ss.psi .weak (refColAt ν (y.β s) as))))
      (norm_nonneg (Ss.splitKernel (s - t) ((Ss.phi .weak : H2Space as), 0)).1)
    have hsc4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγt (norm_nonneg (Ss.psi .amp (refColAt ν (y.β s) as))))
      (norm_nonneg (Ss.splitKernel (s - t) ((Ss.phi .amp : H2Space as), 0)).1)
    linarith only [htri', hsc2, hsc3, hsc4]
  -- Sharp causal `Ioi 0` bound for `‖(Ss.splitKernel τ (Fa, 0)).1‖`: `≤ (Nker + NFa0) * NFa_n * √Ps`!
  have hFa_unw : Integrable (fun τ => Ss.augYNorm C.M (Ss.splitKernel τ (refColAt ν (y.β s) as, 0))) ∧
      Integrable (fun τ => ‖(Ss.splitKernel τ (refColAt ν (y.β s) as, 0)).1‖) ∧
      (∫ τ, Ss.augYNorm C.M (Ss.splitKernel τ (refColAt ν (y.β s) as, 0))) ≤ NFa0.eval as := by
    have h1 := hFa_stat.1; have h2 := hFa_stat.2.1; have h3 := hFa_stat.2.2.1
    simp only [pow_zero, one_mul, div_one] at h1 h2 h3
    have hle1 : ∀ τ : ℝ, 1 ≤ Real.exp (σFa * as * |τ|) := fun τ => Real.one_le_exp (by positivity)
    have hm1 : AEStronglyMeasurable (fun τ => Ss.augYNorm C.M (Ss.splitKernel τ (refColAt ν (y.β s) as, 0))) volume := by
      have hrew : (fun τ => Ss.augYNorm C.M (Ss.splitKernel τ (refColAt ν (y.β s) as, 0))) =
          fun τ => Real.exp (-(σFa * as * |τ|)) * (Real.exp (σFa * as * |τ|) * Ss.augYNorm C.M (Ss.splitKernel τ (refColAt ν (y.β s) as, 0))) := by
        funext τ; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [hrew]; exact (Real.continuous_exp.comp ((continuous_const.mul continuous_abs).neg)).aestronglyMeasurable.mul h1.aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun τ => ‖(Ss.splitKernel τ (refColAt ν (y.β s) as, 0)).1‖) volume := by
      have hrew : (fun τ => ‖(Ss.splitKernel τ (refColAt ν (y.β s) as, 0)).1‖) =
          fun τ => Real.exp (-(σFa * as * |τ|)) * (Real.exp (σFa * as * |τ|) * ‖(Ss.splitKernel τ (refColAt ν (y.β s) as, 0)).1‖) := by
        funext τ; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [hrew]; exact (Real.continuous_exp.comp ((continuous_const.mul continuous_abs).neg)).aestronglyMeasurable.mul h2.aestronglyMeasurable
    have hi1 : Integrable (fun τ => Ss.augYNorm C.M (Ss.splitKernel τ (refColAt ν (y.β s) as, 0))) :=
      h1.mono' hm1 (ae_of_all _ fun τ => by
        rw [Real.norm_of_nonneg (augYNorm_nonneg_of Ss C.M _)]; exact le_mul_of_one_le_left (augYNorm_nonneg_of Ss C.M _) (hle1 τ))
    have hi2 : Integrable (fun τ => ‖(Ss.splitKernel τ (refColAt ν (y.β s) as, 0)).1‖) :=
      h2.mono' hm2 (ae_of_all _ fun τ => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact le_mul_of_one_le_left (norm_nonneg _) (hle1 τ))
    exact ⟨hi1, hi2, (integral_mono hi1 h1 fun τ => le_mul_of_one_le_left (augYNorm_nonneg_of Ss C.M _) (hle1 τ)).trans h3⟩
  have hFa_Ioi_bd : (∫ τ in Ioi (0 : ℝ), ‖(Ss.splitKernel τ (refColAt ν (y.β s) as, 0)).1‖) ≤
      (Nker.eval as + NFa0.eval as) * NFa_n.eval as * √Ps := by
    let Fa := refColAt ν (y.β s) as
    have hpt : ∀ τ : ℝ, ‖(Ss.splitKernel τ (Fa, 0)).1‖ ≤
        ‖Ss.fieldKernelA τ Fa‖ + Ss.augYNorm C.M (Ss.splitKernel τ (Fa, 0)) * ‖Fa‖ := fun τ => by
      have heq : (Ss.splitKernel τ (Fa, 0)).1 = Ss.fieldKernelA τ Fa - (Ss.splitKernel τ (Fa, 0)).2 • Fa := by
        change (Ss.splitKernel τ (Fa, 0)).1 = ((Ss.splitKernel τ (Fa, 0)).1 + (Ss.splitKernel τ (Fa, 0)).2 • Fa) - (Ss.splitKernel τ (Fa, 0)).2 • Fa
        abel
      rw [heq]
      have h1 := norm_sub_le (Ss.fieldKernelA τ Fa) ((Ss.splitKernel τ (Fa, 0)).2 • Fa)
      rw [norm_smul] at h1
      have h2 := mul_le_mul_of_nonneg_right (norm_snd_le_augYNorm Ss C.M (Ss.splitKernel τ (Fa, 0))) (norm_nonneg Fa)
      linarith only [h1, h2]
    have hi_rhs : IntegrableOn (fun τ => ‖Ss.fieldKernelA τ Fa‖ + Ss.augYNorm C.M (Ss.splitKernel τ (Fa, 0)) * ‖Fa‖) (Ioi 0) :=
      hker_s.1.add ((hFa_unw.1.integrableOn (s := Ioi 0)).mul_const ‖Fa‖)
    have hmono := setIntegral_mono_on (hFa_unw.2.1.integrableOn (s := Ioi 0)) hi_rhs measurableSet_Ioi fun τ _ => hpt τ
    rw [integral_add hker_s.1 ((hFa_unw.1.integrableOn (s := Ioi 0)).mul_const ‖Fa‖), integral_mul_const] at hmono
    have hY_Ioi : (∫ τ in Ioi (0 : ℝ), Ss.augYNorm C.M (Ss.splitKernel τ (Fa, 0))) ≤ NFa0.eval as :=
      (setIntegral_le_integral hFa_unw.1 (ae_of_all _ fun _ => augYNorm_nonneg_of Ss C.M _)).trans hFa_unw.2.2
    have h1 := hker_s.2.trans (mul_le_mul_of_nonneg_left hFa_ns (Nker.eval_nonneg has0.le))
    have h2 := mul_le_mul hY_Ioi hFa_ns (norm_nonneg Fa) (NFa0.eval_nonneg has0.le)
    linarith only [hmono, h1, h2]
  have hFa_near_int : (∫ t in nearSet, ‖(Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1‖) ≤
      (Nker.eval as + NFa0.eval as) * NFa_n.eval as * √Ps := by
    have hsub_Iio : nearSet ⊆ Iic s := fun _ ht => ht.1.2
    have h1 : (∫ t in nearSet, ‖(Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1‖) ≤
        ∫ t in Iic s, ‖(Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1‖ :=
      setIntegral_mono_set (hFa_unw.2.1.comp_sub_left s).integrableOn
        (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ ht => hsub_Iio ht)
    have h2 : (∫ t in Iic s, ‖(Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1‖) =
        ∫ t in Iio s, ‖(Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1‖ :=
      setIntegral_congr_set Iio_ae_eq_Iic.symm
    rw [h2] at h1
    have h3' : (∫ t in Iio s, ‖(Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1‖) =
        ∫ τ in Ioi (0 : ℝ), ‖(Ss.splitKernel τ (refColAt ν (y.β s) as, 0)).1‖ := by
      have heq : (Iio s).indicator (fun t => ‖(Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1‖) =
          fun t => (Ioi (0 : ℝ)).indicator (fun τ => ‖(Ss.splitKernel τ (refColAt ν (y.β s) as, 0)).1‖) (s - t) := by
        ext t; by_cases ht : t < s
        · have h1' : t ∈ Iio s := ht; have h2' : s - t ∈ Ioi (0 : ℝ) := sub_pos.mpr ht
          simp only [Set.indicator_of_mem h1', Set.indicator_of_mem h2']
        · have h1' : t ∉ Iio s := ht; have h2' : s - t ∉ Ioi (0 : ℝ) := fun h => ht (sub_pos.mp h)
          simp only [Set.indicator_of_notMem h1', Set.indicator_of_notMem h2']
      rw [← integral_indicator measurableSet_Iio, heq,
        MeasureTheory.integral_sub_left_eq_self ((Ioi (0 : ℝ)).indicator fun τ => ‖(Ss.splitKernel τ (refColAt ν (y.β s) as, 0)).1‖) volume s,
        integral_indicator measurableSet_Ioi]
    exact (h1.trans_eq h3').trans hFa_Ioi_bd
  have himp_unw : ∀ i ∈ centralModes,
      Integrable (fun τ => ‖(Ss.splitKernel τ ((Ss.phi i : H2Space as), 0)).1‖) ∧
      (∫ τ, ‖(Ss.splitKernel τ ((Ss.phi i : H2Space as), 0)).1‖) ≤ (Nimp 0).eval as := fun i hi => by
    have h0 := (h34_m (y.β s) hβs (hβ34_le s hs) i hi).2.2.2.2 0
    have h2 := h0.2.1; have h4 := h0.2.2.2
    simp only [pow_zero, one_mul, div_one] at h2 h4
    have hle1 : ∀ τ : ℝ, 1 ≤ Real.exp (σimp * as * |τ|) := fun τ => Real.one_le_exp (by positivity)
    have hm2 : AEStronglyMeasurable (fun τ => ‖(Ss.splitKernel τ ((Ss.phi i : H2Space as), 0)).1‖) volume := by
      have hrew : (fun τ => ‖(Ss.splitKernel τ ((Ss.phi i : H2Space as), 0)).1‖) =
          fun τ => Real.exp (-(σimp * as * |τ|)) * (Real.exp (σimp * as * |τ|) * ‖(Ss.splitKernel τ ((Ss.phi i : H2Space as), 0)).1‖) := by
        funext τ; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [hrew]; exact (Real.continuous_exp.comp ((continuous_const.mul continuous_abs).neg)).aestronglyMeasurable.mul h2.aestronglyMeasurable
    have hi2 : Integrable (fun τ => ‖(Ss.splitKernel τ ((Ss.phi i : H2Space as), 0)).1‖) :=
      h2.mono' hm2 (ae_of_all _ fun τ => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact le_mul_of_one_le_left (norm_nonneg _) (hle1 τ))
    exact ⟨hi2, (integral_mono hi2 h2 fun τ => le_mul_of_one_le_left (norm_nonneg _) (hle1 τ)).trans h4⟩
  have hw_mem : ModeIdx.weak ∈ centralModes := by simp [centralModes]
  have ha_mem : ModeIdx.amp ∈ centralModes := by simp [centralModes]
  have hsc_half := sharpCore_ge_P_neg_half (M₀ := M₀) (H' := H') (ys := y.state s)
    has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le
  have hsc_μ := sharpCore_ge_mu (M₀ := M₀) (H' := H') (ys := y.state s)
    has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le
  have hsc_nn := (sharpCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s)
    has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le).2.2.2.2.2.2
  have hsc_sum : (y.state s).speedE ν ρ * √Ps + (y.state s).mu ν ≤ sharpCore ν ρ M₀ H' (y.state s) := by
    have h1 := sharpCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s)
      has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le
    unfold sharpCore; simp only [state_P_eq, state_a_eq, state_mu_eq] at h1 ⊢
    have hμ_sq : 0 ≤ refMu ν (y.β s) * √Ps := mul_nonneg hFs.2.2.2.2.2.2.2.1.le (Real.sqrt_nonneg _)
    have hdist : ((y.state s).speedE ν ρ + refMu ν (y.β s)) * √Ps = (y.state s).speedE ν ρ * √Ps + refMu ν (y.β s) * √Ps := by ring
    linarith only [h1.2.1, h1.2.2.1, h1.2.2.2.2.2.1, hμ_sq, hdist]
  have hfr1 := (sharpFrakC_bounds sp has0.le).1
  have hNnear_eq : Nnear_tot.eval as =
      Nγ_near.eval as * (NFaN.eval as + ((Nker.eval as + NFa0.eval as) * NFa_n.eval as + 2 * (Nfa.eval as * (Nimp 0).eval as))) := by
    dsimp only [Nnear_tot]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
  have hNfin_eq : Nfin.eval as = Nnear_tot.eval as + Nfar_tot.eval as := PosPoly.eval_add _ _ _
  refine ⟨hf_int, hf_Xint, ?_⟩
  have hsplitX : (∫ t in Icc s₀ s, ‖(f t).1‖) =
      (∫ t in nearSet, ‖(f t).1‖) + (∫ t in farSet, ‖(f t).1‖) := by
    have h := setIntegral_union hdisj hfar_m (hf_Xint.mono_set fun _ ht => ht.1) (hf_Xint.mono_set inter_subset_left)
    rwa [← hunion] at h
  change (∫ t in Icc s₀ s, ‖(f t).1‖) ≤ _
  rw [hsplitX]
  have hfar_X : (∫ t in farSet, ‖(f t).1‖) ≤ Nfar_tot.eval as * sharpCore ν ρ M₀ H' (y.state s) * calS :=
    hfar_bd.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsc_half hsh_s.1.le)
      (Nfar_tot.eval_nonneg has0.le)).trans_eq (by ring))
  have hnear_X : (∫ t in nearSet, ‖(f t).1‖) ≤ Nnear_tot.eval as * sharpCore ν ρ M₀ H' (y.state s) * calS := by
    have hi1 : Integrable (fun t => ‖(Ss.splitKernel (s - t) (diffQF t, 0)).1‖) (volume.restrict nearSet) :=
      hFa_near.2.2.2.1.mono_set hnear_sub_all
    have hi2 : Integrable (fun t => γstar * ‖(Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1‖) (volume.restrict nearSet) :=
      ((hFa_unw.2.1.comp_sub_left s).integrableOn (s := nearSet)).const_mul γstar
    have hi3 : Integrable (fun t => (γstar * ‖Ss.psi .weak (refColAt ν (y.β s) as)‖) * ‖(Ss.splitKernel (s - t) ((Ss.phi .weak : H2Space as), 0)).1‖) (volume.restrict nearSet) :=
      (((himp_unw .weak hw_mem).1.comp_sub_left s).integrableOn (s := nearSet)).const_mul (γstar * ‖Ss.psi .weak (refColAt ν (y.β s) as)‖)
    have hi4 : Integrable (fun t => (γstar * ‖Ss.psi .amp (refColAt ν (y.β s) as)‖) * ‖(Ss.splitKernel (s - t) ((Ss.phi .amp : H2Space as), 0)).1‖) (volume.restrict nearSet) :=
      (((himp_unw .amp ha_mem).1.comp_sub_left s).integrableOn (s := nearSet)).const_mul (γstar * ‖Ss.psi .amp (refColAt ν (y.β s) as)‖)
    have h12 : Integrable (fun t => ‖(Ss.splitKernel (s - t) (diffQF t, 0)).1‖ +
        γstar * ‖(Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1‖) (volume.restrict nearSet) := hi1.add hi2
    have h123 : Integrable (fun t => (‖(Ss.splitKernel (s - t) (diffQF t, 0)).1‖ +
        γstar * ‖(Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1‖) +
        (γstar * ‖Ss.psi .weak (refColAt ν (y.β s) as)‖) * ‖(Ss.splitKernel (s - t) ((Ss.phi .weak : H2Space as), 0)).1‖) (volume.restrict nearSet) := h12.add hi3
    have h1234 : Integrable (fun t => ((‖(Ss.splitKernel (s - t) (diffQF t, 0)).1‖ +
        γstar * ‖(Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1‖) +
        (γstar * ‖Ss.psi .weak (refColAt ν (y.β s) as)‖) * ‖(Ss.splitKernel (s - t) ((Ss.phi .weak : H2Space as), 0)).1‖) +
        (γstar * ‖Ss.psi .amp (refColAt ν (y.β s) as)‖) * ‖(Ss.splitKernel (s - t) ((Ss.phi .amp : H2Space as), 0)).1‖) (volume.restrict nearSet) := h123.add hi4
    have hmono := integral_mono_ae (hf_Xint.mono_set (show nearSet ⊆ Icc s₀ s from fun _ ht => ht.1)) h1234 hnear_Xpt
    rw [integral_add h123 hi4, integral_add h12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul] at hmono
    have hA : (∫ t in nearSet, ‖(Ss.splitKernel (s - t) (diffQF t, 0)).1‖) ≤
        NFaN.eval as * Nγ_near.eval as * sharpCore ν ρ M₀ H' (y.state s) * calS := by
      have hsub_int : (∫ t in nearSet, ‖(Ss.splitKernel (s - t) (diffQF t, 0)).1‖) ≤
          ∫ t in nearAll, ‖(Ss.splitKernel (s - t) (diffQF t, 0)).1‖ :=
        setIntegral_mono_set hFa_near.2.2.2.1 (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ ht => hnear_sub_all ht)
      refine (hsub_int.trans hFa_near.2.2.2.2.2.2.2.2.2.1).trans ?_
      have hP32 : Ps ^ (3 / 2 : ℝ) = Ps * √Ps := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hPs0.le (by norm_num)]; norm_num
      have hrew : NFaN.eval as * ((y.state s).speedE ν ρ * Ps ^ (3 / 2 : ℝ) + refMu ν (y.β s) * Ps) * (Nγ_near.eval as * Δs ^ 2) =
          NFaN.eval as * Nγ_near.eval as * ((y.state s).speedE ν ρ * √Ps + (y.state s).mu ν) * (Ps * Δs ^ 2) := by
        rw [hP32]; simp only [state_mu_eq]; ring
      change NFaN.eval as * ((y.state s).speedE ν ρ * Ps ^ (3 / 2 : ℝ) + refMu ν (y.β s) * Ps) * (Nγ_near.eval as * Δs ^ 2) ≤ _
      rw [hrew]
      have hPΔ2 : Ps * Δs ^ 2 ≤ calS := hsh_s.2.2.1
      have hprod := mul_le_mul hsc_sum hPΔ2 (by positivity) hsc_nn
      calc NFaN.eval as * Nγ_near.eval as * ((y.state s).speedE ν ρ * √Ps + (y.state s).mu ν) * (Ps * Δs ^ 2)
          = (NFaN.eval as * Nγ_near.eval as) * (((y.state s).speedE ν ρ * √Ps + (y.state s).mu ν) * (Ps * Δs ^ 2)) := by ring
        _ ≤ (NFaN.eval as * Nγ_near.eval as) * (sharpCore ν ρ M₀ H' (y.state s) * calS) :=
            mul_le_mul_of_nonneg_left hprod (mul_nonneg (NFaN.eval_nonneg has0.le) (Nγ_near.eval_nonneg has0.le))
        _ = NFaN.eval as * Nγ_near.eval as * sharpCore ν ρ M₀ H' (y.state s) * calS := by ring
    have hB : γstar * (∫ t in nearSet, ‖(Ss.splitKernel (s - t) (refColAt ν (y.β s) as, 0)).1‖) ≤
        Nγ_near.eval as * ((Nker.eval as + NFa0.eval as) * NFa_n.eval as) * sharpCore ν ρ M₀ H' (y.state s) * calS := by
      have h1 := mul_le_mul_of_nonneg_left hFa_near_int hγstar_nn
      have h2 : √Ps * Δs ^ 2 ≤ sharpCore ν ρ M₀ H' (y.state s) * calS :=
        hsh_s.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hsc_half hsh_s.1.le)
      have h3 := mul_le_mul_of_nonneg_left h2
        (show 0 ≤ Nγ_near.eval as * ((Nker.eval as + NFa0.eval as) * NFa_n.eval as) by
          have := Nγ_near.eval_nonneg has0.le; have := Nker.eval_nonneg has0.le; have := NFa0.eval_nonneg has0.le; have := NFa_n.eval_nonneg has0.le; positivity)
      dsimp only [γstar] at h1 ⊢; linarith only [h1, h3]
    have hC_i : ∀ i ∈ centralModes,
        (γstar * ‖Ss.psi i (refColAt ν (y.β s) as)‖) * (∫ t in nearSet, ‖(Ss.splitKernel (s - t) ((Ss.phi i : H2Space as), 0)).1‖) ≤
        Nfa.eval as * (Nimp 0).eval as * Nγ_near.eval as * sharpCore ν ρ M₀ H' (y.state s) * calS := fun i hi => by
      have hle := (setIntegral_le_integral (s := nearSet) ((himp_unw i hi).1.comp_sub_left s) (ae_of_all _ fun _ => norm_nonneg _)).trans_eq
        (MeasureTheory.integral_sub_left_eq_self (fun τ => ‖(Ss.splitKernel τ ((Ss.phi i : H2Space as), 0)).1‖) volume s) |>.trans (himp_unw i hi).2
      have hm1 := mul_le_mul_of_nonneg_left hle (mul_nonneg hγstar_nn (norm_nonneg (Ss.psi i (refColAt ν (y.β s) as))))
      have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hfa_s i hi).1 hγstar_nn) ((Nimp 0).eval_nonneg has0.le)
      have hPΔ2 : Ps * Δs ^ 2 ≤ calS := hsh_s.2.2.1
      have hprod := mul_le_mul hsc_μ hPΔ2 (by positivity) hsc_nn
      have hm3 := mul_le_mul_of_nonneg_left hprod
        (mul_nonneg (mul_nonneg (Nfa.eval_nonneg has0.le) ((Nimp 0).eval_nonneg has0.le)) (Nγ_near.eval_nonneg has0.le))
      simp only [state_mu_eq] at hm3 ⊢; dsimp only [γstar] at hm1 hm2 ⊢; linarith only [hm1, hm2, hm3]
    have htot := hmono.trans (add_le_add (add_le_add (add_le_add hA hB) (hC_i .weak hw_mem)) (hC_i .amp ha_mem))
    refine htot.trans_eq ?_; rw [hNnear_eq]; ring
  have hsum := add_le_add hnear_X hfar_X
  have hfr := le_mul_of_one_le_right (mul_nonneg (mul_nonneg (Nfin.eval_nonneg has0.le) hsc_nn) hsh_s.1.le) hfr1
  rw [hNfin_eq] at hfr
  change _ ≤ Nfin.eval as * sharpCore ν ρ M₀ H' (y.state s) * sp.frakC as * calS
  rw [hNfin_eq]
  linarith only [hsum, hfr]

/-! ### 4. Sharp `X²` Row A9 (`Q_t(cutRes'_t)`) -/

set_option maxHeartbeats 1200000 in
theorem sharpX_row_A9 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : trajsourcev6_theorem_final_statement PF ρ C)
    (hOp : Need.artificialv4_opnorm_kernel PF C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcr : Need.central_row_bounds PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn Ncut : PosPoly) (Cstar S0 Ccap H' : ℝ) (sp : SharpTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (hH' : 2 ≤ H') :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
        CutResSmallOn' ν ρ C χ H' Ncut F T y (Icc s₀ s₁) s₀ s₁ →
        ExactGaugeH3On PF ρ χ F T y (Icc s₀ s₁) s₀ s₁ →
        SharpTube' PF ρ C χ M₀ sp F T y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let calS := ambientS Ps Δs
          let f := projRowKernel PF ρ y s₀ s hβs
            (fun t x => y.cutResU' ν ρ χ F T (Icc s₀ s₁) t x)
            (fun t x => y.cutResV' ν ρ χ F T (Icc s₀ s₁) t x)
          IntegrableOn f (Icc s₀ s) ∧
          IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ s) ∧
          (∫ t in Icc s₀ s, ‖(f t).1‖) ≤ N.eval as * sharpCore ν ρ M₀ H' ys * sp.frakC as * calS := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith only [hν1], hν2.le⟩
  set tp := sharpTubeToCoarseParams sp
  obtain ⟨βct, _, _, hct⟩ := sharpTube_to_coarseTube PF C χ hρ hpν M₀ Ng sp
  obtain ⟨βreg, hβreg_min, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsh, _, _, hsh⟩ := sharp_scale_dominance hν1 hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨NrpH, βrpH, _, hrpH⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (-H')
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  let N_in : PosPoly := NrpH.add (Ncut.mul NrpH)
  obtain ⟨Nout, βpr, _, hpr⟩ := prepared_row_sharpX_bound PF C hThm hOp hcr hFaRows hP34 hρ hpν M₀ Ng
    ((-H') / 2) (H' + 4) 4 N_in 1 (by linarith only [hH']) one_pos
  let Nfin : PosPoly := Nout.mul NrpH
  set βstar : ℝ := max (max (max βct βreg) (max βsh βrpH)) (max βF (max βpr 16))
  have hβstar_min : βmin ≤ βstar := hβreg_min.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβ₀ hH1 hH2 hcut hH3 hST s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ s₁, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hsub_s : Icc s₀ s ⊆ Icc s₀ s₁ := Icc_subset_Icc_right hs.2
  have hTube := hct y F T s₀ s₁ hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 hST
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀
    (fun t ht => (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
    hH1 hH2 hH3 hTube
  have hsh_s := hsh y s₀ s₁ hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 s hs
  let Gu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ s₁ ∧ 0 < x then y.cutResU' ν ρ χ F T (Icc s₀ s₁) t x else 0
  let Gv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ s₁ ∧ 0 < x then y.cutResV' ν ρ χ F T (Icc s₀ s₁) t x else 0
  have hG_bds : ∀ t ∈ Icc s₀ s₁,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
      IsPrepFinite Pt C.Jsp C.Kin (Gu t) (Gv t) ∧
      prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N_in.eval at' * Real.exp (((-H') / 2) * at') ∧
      ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ N_in.eval at' * Real.exp (((-H') / 2) * at') * Pt ^ (H' + 4) * (1 + x) ^ 4 := fun t ht => by
    let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
    have hFt := hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
    have hPt0 : 0 < Pt := by linarith only [hPt8]
    have hcut_nn : 0 ≤ cutPoint C.Kin Pt := cutPoint_Kin_nonneg_of_P8' C hPt8
    have h1a := hcut.1 t ht
    have h1b := hcut.2 t ht
    simp only [state_a_eq, state_P_eq] at h1a h1b
    have h2 := (hrpH (y.β t) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))).2.2.1
    have hG_eq_nn : ∀ x ≥ 0, Gu t x = y.cutResU' ν ρ χ F T (Icc s₀ s₁) t x ∧ Gv t x = y.cutResV' ν ρ χ F T (Icc s₀ s₁) t x := fun x hx => by
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · exact ⟨by simp [Gu, cutResU'_zero C.hR_pos hχ], by simp [Gv, cutResV'_zero C.hR_pos hχ]⟩
      · exact ⟨by simp only [Gu, ite_eq_left (And.intro ht hxpos)], by simp only [Gv, ite_eq_left (And.intro ht hxpos)]⟩
    have hNin_eq : N_in.eval at' = NrpH.eval at' + Ncut.eval at' * NrpH.eval at' := by
      dsimp only [N_in]; simp only [PosPoly.eval_add, PosPoly.eval_mul]
    have hG_fin : IsPrepFinite Pt C.Jsp C.Kin (Gu t) (Gv t) :=
      isPrepFinite_congr_nonneg hcut_nn (fun x hx => ⟨(hG_eq_nn x hx).1.symm, (hG_eq_nn x hx).2.symm⟩) h1b.1
    refine ⟨hG_fin, ?_, ?_⟩
    · rw [prepFnNorm_congr_nonneg hcut_nn hG_eq_nn, hNin_eq]
      have hnn : 0 ≤ Ncut.eval at' * NrpH.eval at' * Real.exp (((-H') / 2) * at') := by
        have := Ncut.eval_nonneg hat0.le; have := NrpH.eval_nonneg hat0.le; positivity
      linarith only [h1a, h2, hnn]
    · intro x hx
      rw [(hG_eq_nn x hx).1, (hG_eq_nn x hx).2, hNin_eq]
      have hP4 : Pt ^ 4 = Pt ^ (-H') * Pt ^ (H' + 4) := by
        rw [← Real.rpow_add hPt0, show -H' + (H' + 4) = (4 : ℕ) by push_cast; ring, Real.rpow_natCast]
      have hA := h1b.2 x hx
      change |y.cutResU' ν ρ χ F T (Icc s₀ s₁) t x| + |y.cutResV' ν ρ χ F T (Icc s₀ s₁) t x| ≤ Ncut.eval at' * Pt ^ 4 * (1 + x) ^ 4 at hA
      rw [hP4] at hA
      have hB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Ncut.eval_nonneg hat0.le))
        (show 0 ≤ Pt ^ (H' + 4) * (1 + x) ^ 4 by positivity)
      have hnn : 0 ≤ NrpH.eval at' * Real.exp (((-H') / 2) * at') * Pt ^ (H' + 4) * (1 + x) ^ 4 := by
        have := NrpH.eval_nonneg hat0.le; positivity
      linarith only [hA, hB, hnn]
  have hres := (hpr y s₀ s₁ Gu Gv hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))
    hH1 hreg_all.hm_cutU hreg_all.hm_cutV hG_bds s hs hβs).2
  let as := refA ν (y.β s); let Ps := refP ν (y.β s); let Δs := deltaScale M₀ ρ as (y.β s); let calS := ambientS Ps Δs
  have hFs := hF (y.β s) ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))]
  have hsc_PH := sharpCore_ge_P_neg_H'_div_calS (M₀ := M₀) (H' := H') (ys := y.state s)
    has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le
  have hsc_nn := (sharpCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s)
    has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le).2.2.2.2.2.2
  have hrp_s := (hrpH (y.β s) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge s hs))))).2.2.2
  have hcongr : Set.EqOn (projRowKernel PF ρ y s₀ s hβs Gu Gv)
      (projRowKernel PF ρ y s₀ s hβs (fun t x => y.cutResU' ν ρ χ F T (Icc s₀ s₁) t x) (fun t x => y.cutResV' ν ρ χ F T (Icc s₀ s₁) t x)) (Icc s₀ s) :=
    fun t ht => by
      have ht1 := hsub_s ht
      unfold projRowKernel
      have hpsi_eq : ∀ (h : βmin ≤ y.β t) (i : ModeIdx),
          (PF.five (y.β t) h).psiFn i (Gu t) (Gv t) =
          (PF.five (y.β t) h).psiFn i (y.cutResU' ν ρ χ F T (Icc s₀ s₁) t) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) t) := fun h i => by
        unfold FiveModeData.psiFn
        refine congrArg (fun v : H2Space (refA ν (y.β t)) => ((PF.five (y.β t) h).psi i v).re) (Prod.ext ?_ ?_)
        · exact toLpOU_congr_pos fun x hx => by simp only [Gu, ite_eq_left (And.intro ht1 hx)]
        · exact toLpOU_congr_pos fun x hx => by simp only [Gv, ite_eq_left (And.intro ht1 hx)]
      refine congrArg (fun v : H2Space as =>
        ((y.factorJ ν ρ s₀ s / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • (PF.five (y.β s) hβs).splitKernel (s - t) (v, 0)) (Prod.ext ?_ ?_)
      · exact toLpOU_congr_pos fun x hx => by simp only [Gu, ite_eq_left (And.intro ht1 hx), hpsi_eq]
      · exact toLpOU_congr_pos fun x hx => by simp only [Gv, ite_eq_left (And.intro ht1 hx), hpsi_eq]
  refine ⟨hres.1.congr_fun hcongr measurableSet_Icc,
    hres.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc, ?_⟩
  refine setIntegral_fst_norm_le_of_eqOn' hcongr (hres.2.2.1.trans ?_)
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

/-! ### 5. Sharp `X²` Group B Rows (`B1 = -e_t ∑_i ψ̇_i(R_t) φ_{i,t}` and `B2 = -e_t ∑_i q_{i,t} M_{i,t}`) -/

set_option maxHeartbeats 1600000 in
theorem sharpX_rows_B {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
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
          let fB1 := rawRowKernel PF ρ y s₀ s hβs
            (fun t x => if ht : βmin ≤ y.β t then
              -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
                psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) *
                (PF.five (y.β t) ht).phiU i x) else 0)
            (fun t x => if ht : βmin ≤ y.β t then
              -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
                psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) *
                (PF.five (y.β t) ht).phiV i x) else 0)
          let fB2 := rawRowKernel PF ρ y s₀ s hβs
            (fun t x => if ht : βmin ≤ y.β t then
              -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
                (y.state t).modeQ PF ρ χ F T ht i * projPhiDotU PF (y.β t) ht i x) else 0)
            (fun t x => if ht : βmin ≤ y.β t then
              -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
                (y.state t).modeQ PF ρ χ F T ht i * projPhiDotV PF (y.β t) ht i x) else 0)
          (IntegrableOn fB1 (Icc s₀ s) ∧
            IntegrableOn (fun t => ‖(fB1 t).1‖) (Icc s₀ s) ∧
            (∫ t in Icc s₀ s, ‖(fB1 t).1‖) ≤ N.eval as * sharpCore ν ρ M₀ H' ys * sp.frakC as * calS) ∧
          (IntegrableOn fB2 (Icc s₀ s) ∧
            IntegrableOn (fun t => ‖(fB2 t).1‖) (Icc s₀ s) ∧
            (∫ t in Icc s₀ s, ‖(fB2 t).1‖) ≤ N.eval as * sharpCore ν ρ M₀ H' ys * sp.frakC as * calS) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith only [hν1], hν2.le⟩
  set tp := sharpTubeToCoarseParams sp
  obtain ⟨βct, _, _, hct⟩ := sharpTube_to_coarseTube PF C χ hρ hpν M₀ Ng sp
  have hFaRows' := hFaRows; obtain ⟨Nfa, βfa, hβfa_min, hfa_bd, _⟩ := hFaRows'
  have hP34' := hP34; obtain ⟨N34, _, β34, _, _, _, _, _, _, h34_m, _, _⟩ := hP34'
  obtain ⟨βreg, _, _, hreg⟩ := interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsh, _, _, hsh⟩ := sharp_scale_dominance hν1 hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨NrpP32, βrpP32, _, hrpP32⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (3 / 2 : ℝ)
  obtain ⟨NrpB, βrpB, _, hrpB⟩ := rpow_comparable_exp_a PF.hν1 PF.hν2 (1 - 2 * pExp ρ)
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  set c_B : ℝ := 3 / 4 + (1 - 2 * pExp ρ) / 2
  let N_in : PosPoly := (PosPoly.const 4 (by norm_num)).mul
    ((Ng.mul (M₀.mul (NrpP32.mul NrpB))).mul (((N34.mul tp.Xstar).mul (Nfa.add N34)).add (tp.Qstar.mul N34)))
  obtain ⟨Nout, βpr, _, hpr⟩ := prepared_row_sharpX_bound PF C hThm hOp hcr hFaRows hP34 hρ hpν M₀ Ng
    c_B 0 2 N_in 1 le_rfl one_pos
  let Nfin : PosPoly := (PosPoly.const (2 * (M₀.coeff 0)⁻¹ ^ 2) (by have := M₀.pos_zero; positivity)).mul
    (posOneAdd.mul (Nout.mul (NrpP32.mul NrpB)))
  set βstar : ℝ := max (max (max βct βfa) (max β34 (max βreg βsh)))
    (max (max βrpP32 βrpB) (max βF (max βpr 16)))
  have hβstar_min : βmin ≤ βstar :=
    hβfa_min.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nfin, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hST s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ s₁, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ s₁, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  have hsub_s : Icc s₀ s ⊆ Icc s₀ s₁ := Icc_subset_Icc_right hs.2
  have hTube := hct y F T s₀ s₁ hctx.toChartPathCtx
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))) hH1 hST
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀
    (fun t ht => (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))))
    hH1 hH2 hH3 hTube
  have hsh_s := hsh y s₀ s₁ hctx.toChartPathCtx
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 s hs
  let as := refA ν (y.β s); let Ps := refP ν (y.β s); let Δs := deltaScale M₀ ρ as (y.β s); let calS := ambientS Ps Δs
  have hFs := hF (y.β s) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hsqPs0 : 0 < √Ps := Real.sqrt_pos.mpr hPs0
  have hβs0 : 0 < y.β s := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))]
  have hsc_half := sharpCore_ge_P_neg_half (M₀ := M₀) (H' := H') (ys := y.state s)
    has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le
  have hsc_nn := (sharpCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := y.state s)
    has0.le hPs0 hβs0 (hH1 s hs).2.2.1 hFs.2.2.2.2.2.2.2.1.le).2.2.2.2.2.2
  have hNfin_eq : Nfin.eval as = 2 * (M₀.coeff 0)⁻¹ ^ 2 * ((1 + as) * (Nout.eval as * (NrpP32.eval as * NrpB.eval as))) := by
    dsimp only [Nfin]; simp only [PosPoly.eval_mul, PosPoly.eval_const, eval_posOneAdd]
  have hclose : ∀ (Hu Hv : ℝ → ℝ → ℝ),
      Measurable (Function.uncurry Hu) → Measurable (Function.uncurry Hv) →
      (∀ t ∈ Icc s₀ s₁,
        let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
        IsPrepFinite Pt C.Jsp C.Kin (Hu t) (Hv t) ∧
        prepFnNorm at' Pt C.H C.Jsp C.Kin (Hu t) (Hv t) ≤ N_in.eval at' * Real.exp (c_B * at') ∧
        ∀ x ≥ 0, |Hu t x| + |Hv t x| ≤ N_in.eval at' * Real.exp (c_B * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 2) →
      let f := rawRowKernel PF ρ y s₀ s hβs Hu Hv
      IntegrableOn f (Icc s₀ s) ∧
      IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ s) ∧
      (∫ t in Icc s₀ s, ‖(f t).1‖) ≤ Nfin.eval as * sharpCore ν ρ M₀ H' (y.state s) * sp.frakC as * calS := by
    intro Hu Hv hHum hHvm hHbds
    have hres := (hpr y s₀ s₁ Hu Hv hctx.toChartPathCtx
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀))))
      hH1 hHum hHvm hHbds s hs hβs).1
    refine ⟨hres.1, hres.2.1, hres.2.2.1.trans ?_⟩
    have hrp1 := (hrpP32 (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))).2.2.2
    have hrp2 := (hrpB (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs))))).2.1
    have hexp_s : Real.exp (c_B * as) = Real.exp ((3 / 2 / 2 : ℝ) * as) * Real.exp (((1 - 2 * pExp ρ) / 2) * as) := by
      rw [← Real.exp_add]; congr 1; dsimp only [c_B]; ring
    have hP32_div : Ps ^ (3 / 2 : ℝ) / √Ps = Ps := by
      rw [Real.sqrt_eq_rpow, div_eq_iff (Real.rpow_pos_of_pos hPs0 _).ne', mul_comm Ps _, ← Real.rpow_add_one hPs0.ne']; congr 1; ring
    have hPs_le32 : Ps ≤ Ps ^ (3 / 2 : ℝ) := by
      have h1 : Ps = Ps ^ (1 : ℝ) := (Real.rpow_one Ps).symm
      conv_lhs => rw [h1]
      exact Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
    have has_le : as ≤ 1 + as := by linarith
    calc Nout.eval as * Real.exp (c_B * as) / √Ps
        = Nout.eval as * (Real.exp ((3 / 2 / 2 : ℝ) * as) * Real.exp (((1 - 2 * pExp ρ) / 2) * as)) / √Ps := by rw [hexp_s]
      _ ≤ Nout.eval as * ((NrpP32.eval as * Ps ^ (3 / 2 : ℝ)) * (NrpB.eval as * (y.β s) ^ (1 - 2 * pExp ρ))) / √Ps :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul hrp1 hrp2 (Real.exp_pos _).le (mul_nonneg (NrpP32.eval_nonneg has0.le) (Real.rpow_nonneg hPs0.le _)))
            (Nout.eval_nonneg has0.le)) hsqPs0.le
      _ = Nout.eval as * (NrpP32.eval as * NrpB.eval as) * (Ps ^ (3 / 2 : ℝ) / √Ps) * (y.β s) ^ (1 - 2 * pExp ρ) := by ring
      _ = Nout.eval as * (NrpP32.eval as * NrpB.eval as) * (Ps * (y.β s) ^ (1 - 2 * pExp ρ)) := by rw [hP32_div]; ring
      _ ≤ Nout.eval as * (NrpP32.eval as * NrpB.eval as) * (Ps ^ (3 / 2 : ℝ) * (y.β s) ^ (1 - 2 * pExp ρ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPs_le32 (Real.rpow_nonneg hβs0.le _))
            (by have := Nout.eval_nonneg has0.le; have := NrpP32.eval_nonneg has0.le; have := NrpB.eval_nonneg has0.le; positivity)
      _ ≤ Nout.eval as * (NrpP32.eval as * NrpB.eval as) * (2 * as * (M₀.coeff 0)⁻¹ ^ 2 * Ps ^ (-(1 / 2 : ℝ)) * calS) :=
          mul_le_mul_of_nonneg_left hsh_s.2.2.2.2.2.2.2.2.2.1
            (by have := Nout.eval_nonneg has0.le; have := NrpP32.eval_nonneg has0.le; have := NrpB.eval_nonneg has0.le; positivity)
      _ ≤ Nfin.eval as * (Ps ^ (-(1 / 2 : ℝ)) * calS) := by
          rw [hNfin_eq]
          have hnn : 0 ≤ 2 * (M₀.coeff 0)⁻¹ ^ 2 * (Nout.eval as * (NrpP32.eval as * NrpB.eval as)) * (Ps ^ (-(1 / 2 : ℝ)) * calS) := by
            have := Nout.eval_nonneg has0.le; have := NrpP32.eval_nonneg has0.le; have := NrpB.eval_nonneg has0.le; have := hsh_s.1; positivity
          have hm := mul_le_mul_of_nonneg_right has_le hnn
          linarith only [hm]
      _ ≤ Nfin.eval as * (sharpCore ν ρ M₀ H' (y.state s) * calS) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsc_half hsh_s.1.le) (Nfin.eval_nonneg has0.le)
      _ ≤ Nfin.eval as * sharpCore ν ρ M₀ H' (y.state s) * sp.frakC as * calS := by
          have h1 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg (Nfin.eval_nonneg has0.le) hsc_nn) (sharpFrakC_bounds sp has0.le).1) hsh_s.1.le
          linarith only [h1]
  have hw_mem : ModeIdx.weak ∈ centralModes := by simp [centralModes]
  have ha_mem : ModeIdx.amp ∈ centralModes := by simp [centralModes]
  have hscB_t : ∀ t ∈ Icc s₀ s₁,
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t); let Δt := deltaScale M₀ ρ at' (y.β t)
      (y.state t).speedE ν ρ * (Pt ^ (3 / 2 : ℝ) * Δt) ≤
        Ng.eval at' * M₀.eval at' * (NrpP32.eval at' * NrpB.eval at') * Real.exp (c_B * at') := fun t ht => by
    let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
    have hFt := hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν
    have hat0 : 0 < at' := by linarith only [hFt.1]
    have hPt0 : 0 < Pt := by linarith only [hFt.2.2.2.1]
    have hβt0 : 0 < y.β t := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))]
    have h1 := (hrpP32 (y.β t) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))).2.2.1
    have h2 := (hrpB (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))).1
    have hexp : Real.exp ((3 / 2 / 2 : ℝ) * at') * Real.exp (((1 - 2 * pExp ρ) / 2) * at') = Real.exp (c_B * at') := by
      rw [← Real.exp_add]; congr 1; dsimp only [c_B]; ring
    have he_hi := (hH1 t ht).2.2.2.1
    simp only [state_a_eq] at he_hi
    have hrew : Ng.eval at' * (y.β t) ^ (-pExp ρ) * (Pt ^ (3 / 2 : ℝ) * (M₀.eval at' * (y.β t) ^ (1 - pExp ρ))) =
        Ng.eval at' * M₀.eval at' * (Pt ^ (3 / 2 : ℝ) * (y.β t) ^ (1 - 2 * pExp ρ)) := by
      have hp : (y.β t) ^ (-pExp ρ) * (y.β t) ^ (1 - pExp ρ) = (y.β t) ^ (1 - 2 * pExp ρ) := by rw [← Real.rpow_add hβt0]; congr 1; ring
      rw [← hp]; ring
    have hA := mul_le_mul_of_nonneg_right he_hi (mul_nonneg (Real.rpow_nonneg hPt0.le (3 / 2 : ℝ)) (mul_nonneg (M₀.eval_nonneg hat0.le) (Real.rpow_nonneg hβt0.le (1 - pExp ρ))))
    have hB := mul_le_mul h1 h2 (Real.rpow_nonneg hβt0.le _) (mul_nonneg (NrpP32.eval_nonneg hat0.le) (Real.exp_pos _).le)
    have hC := mul_le_mul_of_nonneg_left hB (mul_nonneg (Ng.eval_nonneg hat0.le) (M₀.eval_nonneg hat0.le))
    unfold deltaScale at hA ⊢; rw [hrew] at hA
    exact hA.trans (hC.trans_eq (by rw [← hexp]; ring))
  constructor
  · -- **Row B1**
    let Hu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β t then
      -((y.state t).speedE ν ρ * ∑ i ∈ centralModes, psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) * (PF.five (y.β t) ht).phiU i x) else 0 else 0
    let Hv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β t then
      -((y.state t).speedE ν ρ * ∑ i ∈ centralModes, psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) * (PF.five (y.β t) ht).phiV i x) else 0 else 0
    have hHum : Measurable (Function.uncurry Hu) := by
      have heq : Function.uncurry Hu = fun p : ℝ × ℝ => -((if p.1 ∈ Icc s₀ s₁ then (y.state p.1).speedE ν ρ else 0) *
          ∑ i ∈ centralModes, (if p.1 ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β p.1 then psiDotFn PF (y.β p.1) i ((y.state p.1).remRu PF ρ χ F T ht) ((y.state p.1).remRv PF ρ χ F T ht) else 0 else 0) *
            (if p.1 ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).phiU i p.2 else 0 else 0)) := by
        ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ s₁
        · simp only [Function.uncurry, Hu, ite_eq_left ht, dite_eq_left (hβ_min t ht)]
        · simp only [Function.uncurry, Hu, ite_eq_right ht, zero_mul, neg_zero]
      rw [heq]; exact ((hreg_all.hm_e.comp measurable_fst).mul (Finset.measurable_sum centralModes fun i hi => ((hreg_all.hm_qpsi i hi).2.comp measurable_fst).mul (hreg_all.hm_modes i hi).1)).neg
    have hHvm : Measurable (Function.uncurry Hv) := by
      have heq : Function.uncurry Hv = fun p : ℝ × ℝ => -((if p.1 ∈ Icc s₀ s₁ then (y.state p.1).speedE ν ρ else 0) *
          ∑ i ∈ centralModes, (if p.1 ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β p.1 then psiDotFn PF (y.β p.1) i ((y.state p.1).remRu PF ρ χ F T ht) ((y.state p.1).remRv PF ρ χ F T ht) else 0 else 0) *
            (if p.1 ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).phiV i p.2 else 0 else 0)) := by
        ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ s₁
        · simp only [Function.uncurry, Hv, ite_eq_left ht, dite_eq_left (hβ_min t ht)]
        · simp only [Function.uncurry, Hv, ite_eq_right ht, zero_mul, neg_zero]
      rw [heq]; exact ((hreg_all.hm_e.comp measurable_fst).mul (Finset.measurable_sum centralModes fun i hi => ((hreg_all.hm_qpsi i hi).2.comp measurable_fst).mul (hreg_all.hm_modes i hi).2.1)).neg
    have hHbds : ∀ t ∈ Icc s₀ s₁,
        let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
        IsPrepFinite Pt C.Jsp C.Kin (Hu t) (Hv t) ∧
        prepFnNorm at' Pt C.H C.Jsp C.Kin (Hu t) (Hv t) ≤ N_in.eval at' * Real.exp (c_B * at') ∧
        ∀ x ≥ 0, |Hu t x| + |Hv t x| ≤ N_in.eval at' * Real.exp (c_B * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 2 := fun t ht => by
      have hβt := hβ_min t ht
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t); let Δt := deltaScale M₀ ρ at' (y.β t); let St := PF.five (y.β t) hβt
      have hFt := hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν
      have hat0 : 0 < at' := by linarith only [hFt.1]
      have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
      have hPt0 : 0 < Pt := by linarith only [hPt8]
      have hsqPt0 : 0 < √Pt := Real.sqrt_pos.mpr hPt0
      have hcut_nn : 0 ≤ cutPoint C.Kin Pt := cutPoint_Kin_nonneg_of_P8' C hPt8
      have hT := hTube t ht hβt
      simp only [state_a_eq, state_P_eq] at hT
      have hRu_m : Measurable ((y.state t).remRu PF ρ χ F T hβt) := by
        simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht, dite_eq_left hβt] using hreg_all.hm_Ru.comp ((measurable_const (a := t)).prodMk measurable_id)
      have hRv_m : Measurable ((y.state t).remRv PF ρ χ F T hβt) := by
        simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht, dite_eq_left hβt] using hreg_all.hm_Rv.comp ((measurable_const (a := t)).prodMk measurable_id)
      have hRu_mem : MemLp (fun x => ((y.state t).remRu PF ρ χ F T hβt x : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := tp.CP.eval at' * Pt * Δt) hat0 2 hRu_m fun x hx => by
          linarith only [hT.2.2.2.1 x hx, abs_nonneg ((y.state t).remRv PF ρ χ F T hβt x),
            abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt x), abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt x)]
      have hRv_mem : MemLp (fun x => ((y.state t).remRv PF ρ χ F T hβt x : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := tp.CP.eval at' * Pt * Δt) hat0 2 hRv_m fun x hx => by
          linarith only [hT.2.2.2.1 x hx, abs_nonneg ((y.state t).remRu PF ρ χ F T hβt x),
            abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt x), abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt x)]
      have hfa_t := hfa_bd (y.β t) hβt ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
      have h34_t := h34_m (y.β t) hβt ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
      have he_nn : 0 ≤ (y.state t).speedE ν ρ := (hH1 t ht).2.2.1
      let c_i : ModeIdx → ℝ := fun i => -((y.state t).speedE ν ρ * psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T hβt) ((y.state t).remRv PF ρ χ F T hβt))
      let S_b : ℝ := (Ng.eval at' * M₀.eval at' * (NrpP32.eval at' * NrpB.eval at')) * (N34.eval at' * tp.Xstar.eval at') * Real.exp (c_B * at')
      have hSb_nn : 0 ≤ S_b := by
        have := Ng.eval_nonneg hat0.le; have := M₀.eval_nonneg hat0.le; have := NrpP32.eval_nonneg hat0.le
        have := NrpB.eval_nonneg hat0.le; have := N34.eval_nonneg hat0.le; have := tp.Xstar.eval_nonneg hat0.le; positivity
      have hc_bd : ∀ i ∈ centralModes, |c_i i * √Pt| ≤ S_b := fun i hi => by
        dsimp only [c_i]; rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg he_nn, abs_of_pos hsqPt0]
        have hpd := ((h34_t i hi).2.2.2.1 _ _ hRu_mem hRv_mem).trans
          (mul_le_mul_of_nonneg_left (hT.2.2.2.2.2.2.2) (N34.eval_nonneg hat0.le))
        have hP32 : Pt * √Pt = Pt ^ (3 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hPt0.le (by norm_num)]; norm_num
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpd he_nn) hsqPt0.le
        have hrew : (y.state t).speedE ν ρ * (N34.eval at' * (tp.Xstar.eval at' * Pt * Δt)) * √Pt =
            (N34.eval at' * tp.Xstar.eval at') * ((y.state t).speedE ν ρ * (Pt ^ (3 / 2 : ℝ) * Δt)) := by rw [← hP32]; ring
        rw [hrew] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left (hscB_t t ht) (mul_nonneg (N34.eval_nonneg hat0.le) (tp.Xstar.eval_nonneg hat0.le))).trans_eq (by dsimp only [S_b]; ring))
      have hfin_phi : ∀ i ∈ centralModes, IsPrepFinite Pt C.Jsp C.Kin (fun x => St.phiU i x / √Pt) (fun x => St.phiV i x / √Pt) := fun i hi => by
        refine isPrepFinite_of_poly_bound (k := 2) (N34.eval_nonneg hat0.le) (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => ?_
        rw [abs_div, abs_div, abs_of_pos hsqPt0, ← add_div]
        exact (div_le_div_of_nonneg_right ((h34_t i hi).1 x hx) hsqPt0.le).trans_eq (by field_simp [hsqPt0.ne']; ring)
      have hmode_pt : ∀ i ∈ centralModes, ∀ x ≥ 0, |c_i i * St.phiU i x| + |c_i i * St.phiV i x| ≤ S_b * N34.eval at' * (1 + x) ^ 2 := fun i hi x hx => by
        rw [abs_mul, abs_mul, ← mul_add]
        have h1 := mul_le_mul_of_nonneg_left ((h34_t i hi).1 x hx) (abs_nonneg (c_i i))
        have hrew : |c_i i| * (N34.eval at' * √Pt * (1 + x) ^ 2) = |c_i i * √Pt| * (N34.eval at' * (1 + x) ^ 2) := by
          rw [abs_mul, abs_of_pos hsqPt0]; ring
        rw [hrew] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_right (hc_bd i hi) (mul_nonneg (N34.eval_nonneg hat0.le) (sq_nonneg (1 + x)))).trans_eq (by ring))
      have hprep_mode : ∀ i ∈ centralModes, prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => c_i i * St.phiU i x) (fun x => c_i i * St.phiV i x) ≤ S_b * Nfa.eval at' := fun i hi => by
        have hU : (fun x => c_i i * St.phiU i x) = fun x => (c_i i * √Pt) * (St.phiU i x / √Pt) := by funext x; field_simp [hsqPt0.ne']
        have hV : (fun x => c_i i * St.phiV i x) = fun x => (c_i i * √Pt) * (St.phiV i x / √Pt) := by funext x; field_simp [hsqPt0.ne']
        rw [hU, hV]
        exact (prepFnNorm_smul_le (a := at') (H := C.H) (c := c_i i * √Pt) hPt0.le hcut_nn (hfin_phi i hi)).trans
          (mul_le_mul (hc_bd i hi) (hfa_t i hi).2.2 (prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) hPt0.le hcut_nn _ _) hSb_nn)
      have hHu_eq : Hu t = fun x => c_i .weak * St.phiU .weak x + c_i .amp * St.phiU .amp x := by
        funext x; dsimp only [Hu, c_i, St]; rw [ite_eq_left ht, dite_eq_left hβt]; simp [centralModes]; ring
      have hHv_eq : Hv t = fun x => c_i .weak * St.phiV .weak x + c_i .amp * St.phiV .amp x := by
        funext x; dsimp only [Hv, c_i, St]; rw [ite_eq_left ht, dite_eq_left hβt]; simp [centralModes]; ring
      have hNin_ge : 4 * S_b * (Nfa.eval at' + N34.eval at') ≤ N_in.eval at' * Real.exp (c_B * at') := by
        dsimp only [N_in, S_b]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
        have hnn : 0 ≤ 4 * (Ng.eval at' * (M₀.eval at' * (NrpP32.eval at' * NrpB.eval at')) * (tp.Qstar.eval at' * N34.eval at')) * Real.exp (c_B * at') := by
          have := Ng.eval_nonneg hat0.le; have := M₀.eval_nonneg hat0.le; have := NrpP32.eval_nonneg hat0.le
          have := NrpB.eval_nonneg hat0.le; have := tp.Qstar.eval_nonneg hat0.le; have := N34.eval_nonneg hat0.le; positivity
        linarith only [hnn]
      have hH_pt : ∀ x ≥ 0, |Hu t x| + |Hv t x| ≤ N_in.eval at' * Real.exp (c_B * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 2 := fun x hx => by
        rw [hHu_eq, hHv_eq, Real.rpow_zero, mul_one]
        have htri := add_le_add
          (abs_add_le (c_i .weak * St.phiU .weak x) (c_i .amp * St.phiU .amp x))
          (abs_add_le (c_i .weak * St.phiV .weak x) (c_i .amp * St.phiV .amp x))
        have h1 : 4 * S_b * (Nfa.eval at' + N34.eval at') * (1 + x) ^ 2 ≤ N_in.eval at' * Real.exp (c_B * at') * (1 + x) ^ 2 :=
          mul_le_mul_of_nonneg_right hNin_ge (sq_nonneg _)
        have hnn1 := mul_nonneg (mul_nonneg hSb_nn (Nfa.eval_nonneg hat0.le)) (sq_nonneg (1 + x))
        have hnn2 := mul_nonneg (mul_nonneg hSb_nn (N34.eval_nonneg hat0.le)) (sq_nonneg (1 + x))
        linarith only [htri, hmode_pt .weak hw_mem x hx, hmode_pt .amp ha_mem x hx, h1, hnn1, hnn2]
      have hH_fin : IsPrepFinite Pt C.Jsp C.Kin (Hu t) (Hv t) :=
        isPrepFinite_of_poly_bound (M := N_in.eval at' * Real.exp (c_B * at')) (k := 2)
          (by have := N_in.eval_nonneg hat0.le; positivity) (by norm_num; linarith only [C.hJsp]) hcut_nn
          fun x hx => by simpa only [Real.rpow_zero, mul_one] using hH_pt x hx
      refine ⟨hH_fin, ?_, hH_pt⟩
      rw [hHu_eq, hHv_eq]
      have hmem_m : ∀ i ∈ centralModes, MemLp (fun x => ((c_i i * St.phiU i x : ℝ) : ℂ)) 2 (ouMeasure at') ∧
          MemLp (fun x => ((c_i i * St.phiV i x : ℝ) : ℂ)) 2 (ouMeasure at') := fun i hi => by
        have hmU : Measurable (St.phiU i) := by simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht, dite_eq_left hβt] using (hreg_all.hm_modes i hi).1.comp ((measurable_const (a := t)).prodMk measurable_id)
        have hmV : Measurable (St.phiV i) := by simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht, dite_eq_left hβt] using (hreg_all.hm_modes i hi).2.1.comp ((measurable_const (a := t)).prodMk measurable_id)
        exact ⟨memLp_ouMeasure_of_poly_bound (M := S_b * N34.eval at') hat0 2 (measurable_const.mul hmU) fun x hx => by linarith only [hmode_pt i hi x hx, abs_nonneg (c_i i * St.phiV i x)],
          memLp_ouMeasure_of_poly_bound (M := S_b * N34.eval at') hat0 2 (measurable_const.mul hmV) fun x hx => by linarith only [hmode_pt i hi x hx, abs_nonneg (c_i i * St.phiU i x)]⟩
      have hfin_m : ∀ i ∈ centralModes, IsPrepFinite Pt C.Jsp C.Kin (fun x => c_i i * St.phiU i x) (fun x => c_i i * St.phiV i x) := fun i hi =>
        isPrepFinite_of_poly_bound (k := 2) (mul_nonneg hSb_nn (N34.eval_nonneg hat0.le)) (by norm_num; linarith only [C.hJsp]) hcut_nn (hmode_pt i hi)
      have hadd := prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le hcut_nn
        (hmem_m .weak hw_mem).1 (hmem_m .weak hw_mem).2 (hmem_m .amp ha_mem).1 (hmem_m .amp ha_mem).2
        (hfin_m .weak hw_mem) (hfin_m .amp ha_mem)
      have hnn := mul_nonneg hSb_nn (N34.eval_nonneg hat0.le)
      linarith only [hadd, hprep_mode .weak hw_mem, hprep_mode .amp ha_mem, hNin_ge, hnn]
    have hres := hclose Hu Hv hHum hHvm hHbds
    have hcongr : Set.EqOn (rawRowKernel PF ρ y s₀ s hβs Hu Hv)
        (rawRowKernel PF ρ y s₀ s hβs
          (fun t x => if ht : βmin ≤ y.β t then -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
            psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) * (PF.five (y.β t) ht).phiU i x) else 0)
          (fun t x => if ht : βmin ≤ y.β t then -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
            psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) * (PF.five (y.β t) ht).phiV i x) else 0)) (Icc s₀ s) :=
      fun t ht => by
        unfold rawRowKernel
        have h1 : Hu t = fun x => if h : βmin ≤ y.β t then -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
            psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T h) ((y.state t).remRv PF ρ χ F T h) * (PF.five (y.β t) h).phiU i x) else 0 := by
          funext x; simp only [Hu, ite_eq_left (hsub_s ht)]
        have h2 : Hv t = fun x => if h : βmin ≤ y.β t then -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
            psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T h) ((y.state t).remRv PF ρ χ F T h) * (PF.five (y.β t) h).phiV i x) else 0 := by
          funext x; simp only [Hv, ite_eq_left (hsub_s ht)]
        simp only [h1, h2]
    exact ⟨hres.1.congr_fun hcongr measurableSet_Icc,
      hres.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc,
      setIntegral_fst_norm_le_of_eqOn' hcongr hres.2.2⟩
  · -- **Row B2**
    let Hu : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β t then
      -((y.state t).speedE ν ρ * ∑ i ∈ centralModes, (y.state t).modeQ PF ρ χ F T ht i * projPhiDotU PF (y.β t) ht i x) else 0 else 0
    let Hv : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β t then
      -((y.state t).speedE ν ρ * ∑ i ∈ centralModes, (y.state t).modeQ PF ρ χ F T ht i * projPhiDotV PF (y.β t) ht i x) else 0 else 0
    have hHum : Measurable (Function.uncurry Hu) := by
      have heq : Function.uncurry Hu = fun p : ℝ × ℝ => -((if p.1 ∈ Icc s₀ s₁ then (y.state p.1).speedE ν ρ else 0) *
          ∑ i ∈ centralModes, (if p.1 ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β p.1 then (y.state p.1).modeQ PF ρ χ F T ht i else 0 else 0) *
            (if p.1 ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β p.1 then projPhiDotU PF (y.β p.1) ht i p.2 else 0 else 0)) := by
        ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ s₁
        · simp only [Function.uncurry, Hu, ite_eq_left ht, dite_eq_left (hβ_min t ht)]
        · simp only [Function.uncurry, Hu, ite_eq_right ht, zero_mul, neg_zero]
      rw [heq]; exact ((hreg_all.hm_e.comp measurable_fst).mul (Finset.measurable_sum centralModes fun i hi => ((hreg_all.hm_qpsi i hi).1.comp measurable_fst).mul (hreg_all.hm_modes i hi).2.2.1)).neg
    have hHvm : Measurable (Function.uncurry Hv) := by
      have heq : Function.uncurry Hv = fun p : ℝ × ℝ => -((if p.1 ∈ Icc s₀ s₁ then (y.state p.1).speedE ν ρ else 0) *
          ∑ i ∈ centralModes, (if p.1 ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β p.1 then (y.state p.1).modeQ PF ρ χ F T ht i else 0 else 0) *
            (if p.1 ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β p.1 then projPhiDotV PF (y.β p.1) ht i p.2 else 0 else 0)) := by
        ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ s₁
        · simp only [Function.uncurry, Hv, ite_eq_left ht, dite_eq_left (hβ_min t ht)]
        · simp only [Function.uncurry, Hv, ite_eq_right ht, zero_mul, neg_zero]
      rw [heq]; exact ((hreg_all.hm_e.comp measurable_fst).mul (Finset.measurable_sum centralModes fun i hi => ((hreg_all.hm_qpsi i hi).1.comp measurable_fst).mul (hreg_all.hm_modes i hi).2.2.2)).neg
    have hHbds : ∀ t ∈ Icc s₀ s₁,
        let at' := refA ν (y.β t); let Pt := refP ν (y.β t)
        IsPrepFinite Pt C.Jsp C.Kin (Hu t) (Hv t) ∧
        prepFnNorm at' Pt C.H C.Jsp C.Kin (Hu t) (Hv t) ≤ N_in.eval at' * Real.exp (c_B * at') ∧
        ∀ x ≥ 0, |Hu t x| + |Hv t x| ≤ N_in.eval at' * Real.exp (c_B * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 2 := fun t ht => by
      have hβt := hβ_min t ht
      let at' := refA ν (y.β t); let Pt := refP ν (y.β t); let Δt := deltaScale M₀ ρ at' (y.β t)
      have hFt := hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν
      have hat0 : 0 < at' := by linarith only [hFt.1]
      have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
      have hPt0 : 0 < Pt := by linarith only [hPt8]
      have hsqPt0 : 0 < √Pt := Real.sqrt_pos.mpr hPt0
      have hcut_nn : 0 ≤ cutPoint C.Kin Pt := cutPoint_Kin_nonneg_of_P8' C hPt8
      have hT := hTube t ht hβt
      simp only [state_a_eq, state_P_eq] at hT
      have h34_t := h34_m (y.β t) hβt ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
      have he_nn : 0 ≤ (y.state t).speedE ν ρ := (hH1 t ht).2.2.1
      let c_i : ModeIdx → ℝ := fun i => -((y.state t).speedE ν ρ * (y.state t).modeQ PF ρ χ F T hβt i)
      let S_b : ℝ := (Ng.eval at' * M₀.eval at' * (NrpP32.eval at' * NrpB.eval at')) * tp.Qstar.eval at' * Real.exp (c_B * at')
      have hSb_nn : 0 ≤ S_b := by
        have := Ng.eval_nonneg hat0.le; have := M₀.eval_nonneg hat0.le; have := NrpP32.eval_nonneg hat0.le
        have := NrpB.eval_nonneg hat0.le; have := tp.Qstar.eval_nonneg hat0.le; positivity
      have hc_bd : ∀ i ∈ centralModes, |c_i i * √Pt| ≤ S_b := fun i hi => by
        dsimp only [c_i]; rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg he_nn, abs_of_pos hsqPt0]
        have hq_i : |(y.state t).modeQ PF ρ χ F T hβt i| ≤ tp.Qstar.eval at' * Pt * Δt := by
          simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · linarith only [hT.2.2.2.2.2.2.1, abs_nonneg ((y.state t).modeQ PF ρ χ F T hβt .amp)]
          · linarith only [hT.2.2.2.2.2.2.1, abs_nonneg ((y.state t).modeQ PF ρ χ F T hβt .weak)]
        have hP32 : Pt * √Pt = Pt ^ (3 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hPt0.le (by norm_num)]; norm_num
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_i he_nn) hsqPt0.le
        have hrew : (y.state t).speedE ν ρ * (tp.Qstar.eval at' * Pt * Δt) * √Pt =
            tp.Qstar.eval at' * ((y.state t).speedE ν ρ * (Pt ^ (3 / 2 : ℝ) * Δt)) := by rw [← hP32]; ring
        rw [hrew] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left (hscB_t t ht) (tp.Qstar.eval_nonneg hat0.le)).trans_eq (by dsimp only [S_b]; ring))
      have hfin_M : ∀ i ∈ centralModes, IsPrepFinite Pt C.Jsp C.Kin (fun x => projPhiDotU PF (y.β t) hβt i x / √Pt)
          (fun x => projPhiDotV PF (y.β t) hβt i x / √Pt) := fun i hi => by
        refine isPrepFinite_of_poly_bound (k := 2) (N34.eval_nonneg hat0.le) (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => ?_
        rw [abs_div, abs_div, abs_of_pos hsqPt0, ← add_div]
        exact (div_le_div_of_nonneg_right ((h34_t i hi).2.2.1 x hx) hsqPt0.le).trans_eq (by field_simp [hsqPt0.ne']; ring)
      have hmode_pt : ∀ i ∈ centralModes, ∀ x ≥ 0, |c_i i * projPhiDotU PF (y.β t) hβt i x| + |c_i i * projPhiDotV PF (y.β t) hβt i x| ≤
          S_b * N34.eval at' * (1 + x) ^ 2 := fun i hi x hx => by
        rw [abs_mul, abs_mul, ← mul_add]
        have h1 := mul_le_mul_of_nonneg_left ((h34_t i hi).2.2.1 x hx) (abs_nonneg (c_i i))
        have hrew : |c_i i| * (N34.eval at' * √Pt * (1 + x) ^ 2) = |c_i i * √Pt| * (N34.eval at' * (1 + x) ^ 2) := by
          rw [abs_mul, abs_of_pos hsqPt0]; ring
        rw [hrew] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_right (hc_bd i hi) (mul_nonneg (N34.eval_nonneg hat0.le) (sq_nonneg (1 + x)))).trans_eq (by ring))
      have hprep_mode : ∀ i ∈ centralModes, prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => c_i i * projPhiDotU PF (y.β t) hβt i x)
          (fun x => c_i i * projPhiDotV PF (y.β t) hβt i x) ≤ S_b * N34.eval at' := fun i hi => by
        have hU : (fun x => c_i i * projPhiDotU PF (y.β t) hβt i x) = fun x => (c_i i * √Pt) * (projPhiDotU PF (y.β t) hβt i x / √Pt) := by
          funext x; field_simp [hsqPt0.ne']
        have hV : (fun x => c_i i * projPhiDotV PF (y.β t) hβt i x) = fun x => (c_i i * √Pt) * (projPhiDotV PF (y.β t) hβt i x / √Pt) := by
          funext x; field_simp [hsqPt0.ne']
        rw [hU, hV]
        exact (prepFnNorm_smul_le (a := at') (H := C.H) (c := c_i i * √Pt) hPt0.le hcut_nn (hfin_M i hi)).trans
          (mul_le_mul (hc_bd i hi) (h34_t i hi).2.1 (prepFnNorm_nonneg (a := at') (H := C.H) (J := C.Jsp) hPt0.le hcut_nn _ _) hSb_nn)
      have hHu_eq : Hu t = fun x => c_i .weak * projPhiDotU PF (y.β t) hβt .weak x + c_i .amp * projPhiDotU PF (y.β t) hβt .amp x := by
        funext x; dsimp only [Hu, c_i]; rw [ite_eq_left ht, dite_eq_left hβt]; simp [centralModes]; ring
      have hHv_eq : Hv t = fun x => c_i .weak * projPhiDotV PF (y.β t) hβt .weak x + c_i .amp * projPhiDotV PF (y.β t) hβt .amp x := by
        funext x; dsimp only [Hv, c_i]; rw [ite_eq_left ht, dite_eq_left hβt]; simp [centralModes]; ring
      have hNin_ge : 4 * S_b * N34.eval at' ≤ N_in.eval at' * Real.exp (c_B * at') := by
        dsimp only [N_in, S_b]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
        have hnn : 0 ≤ 4 * (Ng.eval at' * (M₀.eval at' * (NrpP32.eval at' * NrpB.eval at')) *
            (N34.eval at' * tp.Xstar.eval at' * (Nfa.eval at' + N34.eval at'))) * Real.exp (c_B * at') := by
          have := Ng.eval_nonneg hat0.le; have := M₀.eval_nonneg hat0.le; have := NrpP32.eval_nonneg hat0.le
          have := NrpB.eval_nonneg hat0.le; have := N34.eval_nonneg hat0.le; have := tp.Xstar.eval_nonneg hat0.le
          have := Nfa.eval_nonneg hat0.le; positivity
        linarith only [hnn]
      have hH_pt : ∀ x ≥ 0, |Hu t x| + |Hv t x| ≤ N_in.eval at' * Real.exp (c_B * at') * Pt ^ (0 : ℝ) * (1 + x) ^ 2 := fun x hx => by
        rw [hHu_eq, hHv_eq, Real.rpow_zero, mul_one]
        have htri := add_le_add
          (abs_add_le (c_i .weak * projPhiDotU PF (y.β t) hβt .weak x) (c_i .amp * projPhiDotU PF (y.β t) hβt .amp x))
          (abs_add_le (c_i .weak * projPhiDotV PF (y.β t) hβt .weak x) (c_i .amp * projPhiDotV PF (y.β t) hβt .amp x))
        have h1 : 4 * S_b * N34.eval at' * (1 + x) ^ 2 ≤ N_in.eval at' * Real.exp (c_B * at') * (1 + x) ^ 2 :=
          mul_le_mul_of_nonneg_right hNin_ge (sq_nonneg _)
        have hnn := mul_nonneg (mul_nonneg hSb_nn (N34.eval_nonneg hat0.le)) (sq_nonneg (1 + x))
        linarith only [htri, hmode_pt .weak hw_mem x hx, hmode_pt .amp ha_mem x hx, h1, hnn]
      have hH_fin : IsPrepFinite Pt C.Jsp C.Kin (Hu t) (Hv t) :=
        isPrepFinite_of_poly_bound (M := N_in.eval at' * Real.exp (c_B * at')) (k := 2)
          (by have := N_in.eval_nonneg hat0.le; positivity) (by norm_num; linarith only [C.hJsp]) hcut_nn
          fun x hx => by simpa only [Real.rpow_zero, mul_one] using hH_pt x hx
      refine ⟨hH_fin, ?_, hH_pt⟩
      rw [hHu_eq, hHv_eq]
      have hmem_m : ∀ i ∈ centralModes, MemLp (fun x => ((c_i i * projPhiDotU PF (y.β t) hβt i x : ℝ) : ℂ)) 2 (ouMeasure at') ∧
          MemLp (fun x => ((c_i i * projPhiDotV PF (y.β t) hβt i x : ℝ) : ℂ)) 2 (ouMeasure at') := fun i hi => by
        have hmU : Measurable (projPhiDotU PF (y.β t) hβt i) := by
          simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht, dite_eq_left hβt] using (hreg_all.hm_modes i hi).2.2.1.comp ((measurable_const (a := t)).prodMk measurable_id)
        have hmV : Measurable (projPhiDotV PF (y.β t) hβt i) := by
          simpa only [Function.comp_def, Function.uncurry, id_eq, ite_eq_left ht, dite_eq_left hβt] using (hreg_all.hm_modes i hi).2.2.2.comp ((measurable_const (a := t)).prodMk measurable_id)
        exact ⟨memLp_ouMeasure_of_poly_bound (M := S_b * N34.eval at') hat0 2 (measurable_const.mul hmU) fun x hx => by linarith only [hmode_pt i hi x hx, abs_nonneg (c_i i * projPhiDotV PF (y.β t) hβt i x)],
          memLp_ouMeasure_of_poly_bound (M := S_b * N34.eval at') hat0 2 (measurable_const.mul hmV) fun x hx => by linarith only [hmode_pt i hi x hx, abs_nonneg (c_i i * projPhiDotU PF (y.β t) hβt i x)]⟩
      have hfin_m : ∀ i ∈ centralModes, IsPrepFinite Pt C.Jsp C.Kin (fun x => c_i i * projPhiDotU PF (y.β t) hβt i x)
          (fun x => c_i i * projPhiDotV PF (y.β t) hβt i x) := fun i hi =>
        isPrepFinite_of_poly_bound (k := 2) (mul_nonneg hSb_nn (N34.eval_nonneg hat0.le)) (by norm_num; linarith only [C.hJsp]) hcut_nn (hmode_pt i hi)
      have hadd := prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le hcut_nn
        (hmem_m .weak hw_mem).1 (hmem_m .weak hw_mem).2 (hmem_m .amp ha_mem).1 (hmem_m .amp ha_mem).2
        (hfin_m .weak hw_mem) (hfin_m .amp ha_mem)
      linarith only [hadd, hprep_mode .weak hw_mem, hprep_mode .amp ha_mem, hNin_ge]
    have hres := hclose Hu Hv hHum hHvm hHbds
    have hcongr : Set.EqOn (rawRowKernel PF ρ y s₀ s hβs Hu Hv)
        (rawRowKernel PF ρ y s₀ s hβs
          (fun t x => if ht : βmin ≤ y.β t then -((y.state t).speedE ν ρ * ∑ i ∈ centralModes, (y.state t).modeQ PF ρ χ F T ht i * projPhiDotU PF (y.β t) ht i x) else 0)
          (fun t x => if ht : βmin ≤ y.β t then -((y.state t).speedE ν ρ * ∑ i ∈ centralModes, (y.state t).modeQ PF ρ χ F T ht i * projPhiDotV PF (y.β t) ht i x) else 0)) (Icc s₀ s) :=
      fun t ht => by
        unfold rawRowKernel
        have h1 : Hu t = fun x => if h : βmin ≤ y.β t then -((y.state t).speedE ν ρ * ∑ i ∈ centralModes, (y.state t).modeQ PF ρ χ F T h i * projPhiDotU PF (y.β t) h i x) else 0 := by
          funext x; simp only [Hu, ite_eq_left (hsub_s ht)]
        have h2 : Hv t = fun x => if h : βmin ≤ y.β t then -((y.state t).speedE ν ρ * ∑ i ∈ centralModes, (y.state t).modeQ PF ρ χ F T h i * projPhiDotV PF (y.β t) h i x) else 0 := by
          funext x; simp only [Hv, ite_eq_left (hsub_s ht)]
        simp only [h1, h2]
    exact ⟨hres.1.congr_fun hcongr measurableSet_Icc,
      hres.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr ht)) measurableSet_Icc,
      setIntegral_fst_norm_le_of_eqOn' hcongr hres.2.2⟩

end ThermoBlowup.Dyn.Final.D
