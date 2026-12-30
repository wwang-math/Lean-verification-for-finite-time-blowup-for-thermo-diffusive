/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track B (Part 4a): `unstableparamv4_rows_at_final` & B2 Headline `uc8:exactODE''`

Assembles N3 (`S.unstableparamv4_rows_at Φ.PF C`) from Tracks M (`FinM5`) & S (`FinS5b`) in
exact paper cut order (`6 ≤ H → ∃ K₀, ∀ C, C.H = H → K₀ ≤ C.Kin → ...`), adapts
`DynVIIB3c1.uc8_exactODE_of`, and exports `uc8_exactODE_final_at` and `uc8_exactODE_final`
(taking Track A/D's `fimiv7_unstableODE_statement' Φ.PF ρ C.R χ` as explicit literal hypothesis).
-/
import ThermoBlowup.FinB3a
import ThermoBlowup.FinM5
import ThermoBlowup.FinS1a
import ThermoBlowup.FinS1b
import ThermoBlowup.FinS5b
import ThermoBlowup.DynVIIB3c1

open Real Set Filter Topology MeasureTheory Complex Metric
open ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIB ThermoBlowup.Dyn.Final
open ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.Final.B

/-! ### 1. N3 Assembly (`S.unstableparamv4_rows_at Φ.PF C`) in exact paper cut order -/

/-- Combines Track M's parts (1), (3) (`FinM5`) with Track S's fixed-`C` part (2) (`FinS5b`)
in the paper's exact cut order (`ROUND12_OVERVIEW.md` §3). -/
theorem unstableparamv4_rows_at_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {H : ℝ} (hH : 6 ≤ H) :
    ∃ K₀ : ℝ, ∀ (C : CutsData), C.H = H → K₀ ≤ C.Kin →
      S.unstableparamv4_rows_at Φ.PF C := by
  obtain ⟨K₀, hK₀⟩ := S.unstableparamv4_rows_part2_at_final Φ hH
  exact ⟨K₀, fun C hCH hKin =>
    S.unstableparamv4_rows_at_of_parts
      (fun _ _ => M.unstableparamv4_rows_part1_final Φ)
      (hK₀ C hCH hKin)
      (fun _ _ => M.unstableparamv4_rows_part3_final Φ)⟩

/-! ### 2. B2 Headline: `uc8:exactODE''` (`uc8_exactODE_final`) -/

section ExactODEFinal

/-- **#47 Lemma `uc8:exactODE` (`uc8_exactODE_statement''`, paper line 27681)** chaining
`fimiv7_unstableODE_statement'`, `uc8_pinned_of`, `uc8_fast_of`, `UnstableForcing.exactODE_fast`,
and the literal Parts III–IV `Need.*` predicates. -/
theorem uc8_exactODE_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hunstable : fimiv7_unstableODE_statement' PF ρ C.R χ)
    (hfive : Need.frozenallv4_five PF)
    (hfast : fasttransferv4_contour_boundedM_final PF 1)
    (hpair : Need.uc8_pairings_PF PF C)
    (hprof : Need.profile_H1_H9_Q PF)
    (hrows : S.unstableparamv4_rows_at PF C) :
    uc8_exactODE_statement'' PF ρ C χ := by
  intro hν23 hν1 hρ hpν hχ Np
  have hν23le : 2 / 3 ≤ ν := hν23.le
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  have hν0 : 0 < ν := by linarith only [hν23]
  obtain ⟨βunst, hβunst_min, hunst_all⟩ := hunstable hρ C.hR_pos hχ
  obtain ⟨Np₀, ch₀, Cf₀, cf₀, ηh₀, hch₀, hCf₀, hcf₀, hNp₀_c0, hprof_C⟩ := hprof hν23le hν1
  obtain ⟨Kpin, _, hpin_K⟩ := uc8_pinned_of PF hfive hν23le hν1 Np₀ ch₀ Cf₀ cf₀ ηh₀ C.H hch₀ hCf₀ hcf₀ (by linarith [C.hH])
  let C' : CutsData := enlargeCuts C Kpin
  obtain ⟨Npin, βpin, _, hpin_all⟩ := hpin_K C' le_rfl (enlargeCuts_Kin_ge_star C Kpin)
  obtain ⟨_, Nfast, βfast_u, _, _, hfast_u_all⟩ := uc8_fast_final_of PF C hfive hfast hν23le hν1 Np₀ ch₀ Cf₀ cf₀ ηh₀ hch₀ hCf₀ hcf₀
  obtain ⟨βprofC, _, hprofC_all⟩ := hprof_C C
  obtain ⟨βprofC', _, hprofC'_all⟩ := hprof_C C'
  obtain ⟨βrows, _, hrows_id, _, ⟨NrowsC, βrowsC, _, hrowsC_all⟩, _⟩ := hrows hν23 hν1
  obtain ⟨Npair, βpair, _, hpair_all⟩ := hpair hν23 hν1
  obtain ⟨_, _, _, βfive, _, _, _, hfive_all⟩ := hfive
  obtain ⟨_, _, _, βfast, _, _, _, hfast_all⟩ := hfast hν23le hν1
  obtain ⟨βreg, _, hreg_all⟩ := profile_baseline_large hν12 hν1
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  obtain ⟨βst, hst⟩ := steady_profile_family canonColdFamily
  obtain ⟨_, βyh, _, _, hyh_all⟩ := yh_xNorm_le hν12 hν1
  obtain ⟨βsh, hsharp⟩ := fixedCut_sharp canonColdFamily
  -- Dominating polynomial `N` for `(uc8:Pplus)` column/Riesz norms
  let Dmax : ℕ := max (Npin.deg + 2 * Np₀.deg) Nfast.deg
  let K_coef : ℝ := 2 * (Npin.eval 1 * (Np₀.eval 1) ^ 2 + Nfast.eval 1 + 1)
  have hK_pos : 0 < K_coef := by
    have := Npin.eval_pos zero_le_one; have := Np₀.eval_pos zero_le_one; have := Nfast.eval_pos zero_le_one
    positivity
  let N : PosPoly := polyDom K_coef hK_pos Dmax
  let βstar : ℝ := max (max (max (max βmin βunst) (max βpin βfast_u))
    (max (max βprofC βprofC') (max βrows βrowsC)))
    (max (max (max βpair βfive) (max βfast βreg)) (max (max βsc βst) (max βyh (max βsh (Real.exp 10)))))
  have hβstar_min : βmin ≤ βstar :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨N, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hCtx hβall hH3 s hs hβ => ?_⟩
  -- Unpack threshold inequalities for all `t ∈ Icc s₀ S` and specifically at `s`
  have hβt : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht => (hβall t ht).1
  have hs_cc : s ∈ Icc s₀ S := Ioo_subset_Icc_self hs
  have hβs_star : βstar ≤ y.β s := hβt s hs_cc
  have hβ_unst_all : ∀ t ∈ Icc s₀ S, βunst ≤ y.β t := fun t ht =>
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans (hβt t ht)
  have hβ_sc_all : ∀ t ∈ Icc s₀ S, max βsc βsh ≤ y.β t := fun t ht =>
    max_le
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans (hβt t ht))
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) |>.trans (hβt t ht))
  have hβs_pin : βpin ≤ y.β s :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hβs_star
  have hβs_fu : βfast_u ≤ y.β s :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hβs_star
  have hβs_pC : βprofC ≤ y.β s :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hβs_star
  have hβs_pC' : βprofC' ≤ y.β s :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hβs_star
  have hβs_rows : βrows ≤ y.β s :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hβs_star
  have hβs_rowsC : βrowsC ≤ y.β s :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hβs_star
  have hβs_pair : βpair ≤ y.β s :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) |>.trans hβs_star
  have hβs_five : βfive ≤ y.β s :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) |>.trans hβs_star
  have hβs_fast : βfast ≤ y.β s :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) |>.trans hβs_star
  have hβs_reg : βreg ≤ y.β s :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) |>.trans hβs_star
  have hβs_sc : βsc ≤ y.β s := le_trans (le_max_left _ _) (hβ_sc_all s hs_cc)
  have hβs_st : βst ≤ y.β s :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans hβs_star
  have hβs_yh : βyh ≤ y.β s :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans hβs_star
  have hβs_e10 : Real.exp 10 ≤ y.β s :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) |>.trans hβs_star
  set ys := y.state s
  set as := refA ν (y.β s)
  set Ps := refP ν (y.β s)
  set μs := refMu ν (y.β s)
  set es := ys.speedE ν ρ
  set εs := ys.eps ν ρ
  set Ds := PF.coupled (y.β s) hβ
  set Ss := PF.five (y.β s) hβ
  set Js := y.factorJ ν ρ s₀ s
  set Ru := ys.remRu PF ρ χ F T hβ
  set Rv := ys.remRv PF ρ χ F T hβ
  set Wu := ys.filtWu PF ρ χ F T hβ
  set Wv := ys.filtWv PF ρ χ F T hβ
  set RX : H2Space as := (R10.toLpOU as (fun x => (Ru x : ℂ)), R10.toLpOU as (fun x => (Rv x : ℂ)))
  set WX : H2Space as := (R10.toLpOU as (fun x => (Wu x : ℂ)), R10.toLpOU as (fun x => (Wv x : ℂ)))
  have hreg_b := hreg_all (y.β s) hβs_reg
  have hsc_b := hsc_all (y.β s) hβs_sc
  have ha5 : 50000 ≤ as := hreg_b.1
  have ha1 : 1 ≤ as := by linarith only [ha5]
  have ha0 : 0 < as := by linarith only [ha5]
  have hP8 : 10 ^ 8 ≤ Ps := hreg_b.2.1
  have hP1 : 1 ≤ Ps := by linarith only [hP8]
  have hP0 : 0 < Ps := by linarith only [hP8]
  have hμ1 : μs ≤ as / 4 := hreg_b.2.2.2.2.2.2.2.1
  have hlogP10 : 10 ≤ Real.log Ps := by
    have h1 : 10 ≤ Real.log (y.β s) := by rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos _) hβs_e10
    have h2 : Real.log (y.β s) ≤ Real.log Ps := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 10) hβs_e10) hreg_b.2.2.1
    linarith only [h1, h2]
  -- Derivative of `J(t) = y.factorJ ν ρ s₀ t` at `s`
  have hJ_deriv_at : 0 < Js ∧ HasDerivAt (y.factorJ ν ρ s₀) (εs * Js) s := by
    have hρ0 : (0 : ℝ) < ρ := by positivity
    have hc_a : ContinuousOn (fun t => (y.state t).a ν) (Icc s₀ S) := fun t ht => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨a', ha', _, _, _⟩, _⟩ :=
        hsc_all (y.β t) (le_trans (le_max_left _ _) (hβ_sc_all t ht))
      exact ha'.continuousAt.comp_continuousWithinAt (hCtx.cont_β t ht)
    have hc_μ : ContinuousOn (fun t => (y.state t).mu ν) (Icc s₀ S) := fun t ht => by
      obtain ⟨_, _, μ', _, _, hμ', _, _, _, _, _⟩ :=
        hsharp (y.β t) (le_trans (le_max_right _ _) (hβ_sc_all t ht)) ν ⟨hν12, hν1.le⟩
      exact hμ'.continuousAt.comp_continuousWithinAt (hCtx.cont_β t ht)
    have hc_A : ContinuousOn (fun t => (y.state t).A) (Icc s₀ S) :=
      Real.continuous_exp.comp_continuousOn (hCtx.cont_h.const_mul 2)
    have hc_B : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ S) := by
      unfold ChartState.B chartB
      exact (hCtx.cont_β.div (hCtx.cont_K.const_mul (ρ : ℝ)) fun t ht => (mul_pos hρ0 (hCtx.K_pos t ht)).ne').rpow_const
        fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hCtx.β_gt_one t ht)) (mul_pos hρ0 (hCtx.K_pos t ht))).ne'
    have hc_e : ContinuousOn (fun t => (y.state t).speedE ν ρ) (Icc s₀ S) := by
      unfold ChartState.speedE chartSpeed
      have hc_Wd : ContinuousOn (fun t => calWdot (y.β t)) (Icc s₀ S) := by
        unfold calWdot
        have hlogβ := hCtx.cont_β.log fun t ht => (lt_trans zero_lt_one (hCtx.β_gt_one t ht)).ne'
        exact continuousOn_const.add (continuousOn_const.div hlogβ fun t ht => (Real.log_pos (hCtx.β_gt_one t ht)).ne')
      exact (hc_A.mul ((hc_a.const_mul 2).sub ((hc_B.const_mul (pExp ρ)).mul hc_μ))).div
        ((hc_B.const_mul (pExp ρ)).sub hc_Wd) fun t ht => (sub_pos.mpr (hCtx.denom_pos t ht)).ne'
    have hc_ε : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) := hc_e.add (hc_A.mul hc_μ)
    refine ⟨Real.exp_pos _, ?_⟩
    have hint : IntervalIntegrable (fun t => (y.state t).eps ν ρ) volume s₀ s :=
      (hc_ε.mono (by rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable
    have hcont_at : ContinuousAt (fun t => (y.state t).eps ν ρ) s := hc_ε.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hd_int : HasDerivAt (fun t => ∫ r in s₀..t, (y.state r).eps ν ρ) εs s :=
      intervalIntegral.integral_hasDerivAt_right hint
        ((hc_ε.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs) hcont_at
    exact hd_int.exp.congr_deriv (by unfold Js ChartTraj.factorJ; ring)
  have hJs_pos : 0 < Js := hJ_deriv_at.1
  have hJs_ne : Js ≠ 0 := hJs_pos.ne'
  -- Obtain `fimiv7:unstableODE` at `s`
  have hunst_s := (hunst_all F₀ T₀ F T τmax y s₀ S hCtx hβ_unst_all hH3 s hs hβ).1
  -- `MemLp` of `sourceGU_u'/v'`, `S.phiU/V i`, `phiDotU/V i`, `refFaU/V`, `Ru/Rv` at `s`
  have hSP := hst (y.β s) hβs_st ν ⟨hν12, hν1.le⟩
  obtain ⟨_, _, hVu_m, hVv_m, hdVu_m, hdVv_m, hnlV_u_m, hnlV_v_m, hdiffU_m, hdiffV_m, hcommU_m, hcommV_m⟩ :=
    cut_fields_interior_memLp (C := C) hν0 hχ hCtx hs hSP ha0
  have hpair_s := hpair_all (y.β s) hβ hβs_pair
  have hprof_m := hpair_s.2.2.2.2.2
  have hyh_m : MemLp (fun x => (ys.yh ν x : ℂ)) 2 (ouMeasure as) := by
    have h0 := (hyh_all (y.β s) hβs_yh 0 (by simp)).2.2.1
    have hconst : MemLp (fun _ : ℝ => ((-(2 * y.h s) : ℝ) : ℂ)) 2 (ouMeasure as) :=
      memLp_of_poly_bound (M := |2 * y.h s|) (k := 0) ha0 (abs_nonneg _) measurable_const
        (fun _ _ => by rw [pow_zero, mul_one, abs_neg])
    have heq : (fun x => (ys.yh ν x : ℂ)) =
        fun x => ((profW ν (y.β s) x - (calW (y.β s) + 2 * 0) : ℝ) : ℂ) + ((-(2 * y.h s) : ℝ) : ℂ) := by
      funext x; unfold ChartState.yh ChartState.Wh; dsimp only [ys, ChartTraj.state]; push_cast; ring
    rw [heq]; exact h0.add hconst
  have hmul1χ : ∀ f : ℝ → ℝ, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure as) →
      MemLp (fun x => (((1 - χ (ys.lam ρ * x)) * f x : ℝ) : ℂ)) 2 (ouMeasure as) := fun f hf => by
    have hc1χ : Continuous (fun x => (1 - χ (ys.lam ρ * x) : ℝ)) :=
      continuous_const.sub (hχ.1.continuous.comp (continuous_const.mul continuous_id))
    have hmeas : AEStronglyMeasurable (fun x => (((1 - χ (ys.lam ρ * x)) * f x : ℝ) : ℂ)) (ouMeasure as) :=
      ((Complex.continuous_ofReal.comp hc1χ).measurable.aestronglyMeasurable).mul
        hf.aestronglyMeasurable |>.congr (Eventually.of_forall fun x => by simp [Complex.ofReal_mul])
    refine hf.mono hmeas (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hχb := hχ.2.2.1 (ys.lam ρ * x)
    have h1χ : |1 - χ (ys.lam ρ * x)| ≤ 1 := by rw [abs_of_nonneg (by linarith only [hχb.2])]; linarith only [hχb.1]
    exact mul_le_of_le_one_left (abs_nonneg _) h1χ
  have hadd_m : ∀ {f g : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure as) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure as) →
      MemLp (fun x => ((f x + g x : ℝ) : ℂ)) 2 (ouMeasure as) := fun hf hg => by
    convert hf.add hg using 1; ext x; simp [Pi.add_apply]
  have hsub_m : ∀ {f g : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure as) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure as) →
      MemLp (fun x => ((f x - g x : ℝ) : ℂ)) 2 (ouMeasure as) := fun hf hg => by
    convert hf.sub hg using 1; ext x; simp [Pi.sub_apply]
  have hsmul_m : ∀ (c : ℝ) {f : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure as) →
      MemLp (fun x => ((c * f x : ℝ) : ℂ)) 2 (ouMeasure as) := fun c _ hf => by
    simpa only [Complex.ofReal_mul] using hf.const_mul (c : ℂ)
  have hcutResU_m : MemLp (fun x => (y.cutResU' ν ρ χ F T (Icc s₀ S) s x : ℂ)) 2 (ouMeasure as) := by
    set c := y.cVelOn ν (Icc s₀ S) s
    have heq : y.cutResU' ν ρ χ F T (Icc s₀ S) s = fun x =>
        (((-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))) +
          nonlinCommU ν ρ χ F T ys x) -
          (1 - χ (ys.lam ρ * x)) * (c * refFaU ν (y.β s) x)) -
          (1 - χ (ys.lam ρ * x)) * (2 * μs * ys.b * refF0U ν (y.β s) x) -
          (1 - χ (ys.lam ρ * x)) * (es * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x)) := by
      funext x; unfold ChartTraj.cutResU' nonlinCommU; dsimp only [ys, es, c]
      have hμ_eq : (y.state s).mu ν = μs := rfl
      have hβ_eq : (y.state s).β = y.β s := rfl
      rw [hμ_eq, hβ_eq]; ring
    rw [heq]
    exact hsub_m (hsub_m (hsub_m (hadd_m hdiffU_m hcommU_m) (hmul1χ _ (hsmul_m _ hprof_m.2.2.2.2.1)))
      (hmul1χ _ (hsmul_m _ hprof_m.2.2.2.2.2.2.1))) (hmul1χ _ (hsmul_m _ hprof_m.1))
  have hcutResV_m : MemLp (fun x => (y.cutResV' ν ρ χ F T (Icc s₀ S) s x : ℂ)) 2 (ouMeasure as) := by
    set c := y.cVelOn ν (Icc s₀ S) s
    have heq : y.cutResV' ν ρ χ F T (Icc s₀ S) s = fun x =>
        (((-(ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x)) +
          nonlinCommV ν ρ χ F T ys x) -
          (1 - χ (ys.lam ρ * x)) * (c * refFaV ν (y.β s) x)) -
          (1 - χ (ys.lam ρ * x)) * (εs * ys.yh ν x) -
          (1 - χ (ys.lam ρ * x)) * (es * (-(refSdotV ν (y.β s) x))) := by
      funext x; unfold ChartTraj.cutResV' nonlinCommV; dsimp only [ys, es, εs, c]
      have hβ_eq : (y.state s).β = y.β s := rfl
      rw [hβ_eq]; ring
    rw [heq]
    exact hsub_m (hsub_m (hsub_m (hadd_m hdiffV_m hcommV_m) (hmul1χ _ (hsmul_m _ hprof_m.2.2.2.2.2.1)))
      (hmul1χ _ (hsmul_m _ hyh_m))) (hmul1χ _ (hsmul_m _ hprof_m.2.1))
  have hgu_m : MemLp (fun x => (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) s x : ℂ)) 2 (ouMeasure as) := by
    have heq : y.sourceGU_u' ν ρ χ F T (Icc s₀ S) s = fun x =>
        ((((((y.cVelOn ν (Icc s₀ S) s * dilOp (ys.cutVu ν ρ χ F) x +
            (nonlinExpOnlyU ν (y.β s) (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x +
              χ (ys.lam ρ * x) * lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x)) +
            es * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x)) -
            μs * ys.cutVu ν ρ χ F x) +
            (ys.b * es) * refFaDotU ν (y.β s) x) +
            (ys.b * (2 * derivWithin y.h (Icc s₀ S) s - εs)) * refFaU ν (y.β s) x) +
            y.cutResU' ν ρ χ F T (Icc s₀ S) s x) := by
      funext x; unfold ChartTraj.sourceGU_u'; dsimp only [ys, es, εs]
      have hμ_eq : (y.state s).mu ν = μs := rfl
      rw [hμ_eq]
    rw [heq]
    exact hadd_m (hadd_m (hadd_m (hsub_m (hadd_m (hadd_m (hsmul_m _ hdVu_m) hnlV_u_m)
      (hsmul_m _ hprof_m.1)) (hsmul_m _ hVu_m)) (hsmul_m _ hprof_m.2.2.1))
      (hsmul_m _ hprof_m.2.2.2.2.1)) hcutResU_m
  have hgv_m : MemLp (fun x => (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) s x : ℂ)) 2 (ouMeasure as) := by
    have heq : y.sourceGU_v' ν ρ χ F T (Icc s₀ S) s = fun x =>
        (((((y.cVelOn ν (Icc s₀ S) s * dilOp (ys.cutVv ν ρ χ T) x +
            (nonlinExpOnlyV ν (y.β s) (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x +
              χ (ys.lam ρ * x) * lawRemLhV ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x)) +
            εs * ys.yh ν x) +
            es * (-(refSdotV ν (y.β s) x))) +
            (ys.b * es) * refFaDotV ν (y.β s) x) +
            (ys.b * (2 * derivWithin y.h (Icc s₀ S) s - εs)) * refFaV ν (y.β s) x) +
            y.cutResV' ν ρ χ F T (Icc s₀ S) s x := by
      funext x; unfold ChartTraj.sourceGU_v'; dsimp only [ys, es, εs]; ring
    rw [heq]
    exact hadd_m (hadd_m (hadd_m (hadd_m (hadd_m (hadd_m (hsmul_m _ hdVv_m) hnlV_v_m)
      (hsmul_m _ hyh_m)) (hsmul_m _ hprof_m.2.1)) (hsmul_m _ hprof_m.2.2.2.1))
      (hsmul_m _ hprof_m.2.2.2.2.2.1)) hcutResV_m
  have hphi_w := phi_memLp_of_five Ss .weak
  have hphi_a := phi_memLp_of_five Ss .amp
  have hrowsC_s := hrowsC_all (y.β s) hβ hβs_rowsC
  have hpd_w := hrowsC_s.1 .weak (by simp [centralModes])
  have hpd_a := hrowsC_s.1 .amp (by simp [centralModes])
  -- Helper: `Ss.psiFn j (S.phiU i) (S.phiV i) = 0` for `j ∈ unstableModes`, `i ∈ centralModes`
  have hpsi_phi_zero : ∀ j ∈ unstableModes, ∀ i ∈ centralModes,
      Ss.psiFn j (Ss.phiU i) (Ss.phiV i) = 0 := fun j hj i hi => by
    have hne : j ≠ i := by
      simp only [unstableModes, centralModes, Finset.mem_insert, Finset.mem_singleton] at hj hi
      rcases hj with rfl | rfl | rfl <;> rcases hi with rfl | rfl <;> decide
    have htoLp : (R10.toLpOU as (fun x => (Ss.phiU i x : ℂ)),
        R10.toLpOU as (fun x => (Ss.phiV i x : ℂ))) = (Ss.phi i : H2Space as) :=
      (pair_eq_toLpOU_of_real Ds.ha (R10.pairFormDomain.of_ouDomain (Ss.phi i).2) (Ss.hphi_real i)).symm
    unfold FiveModeData.psiFn
    rw [htoLp, Ss.hbiorth j i, ite_eq_right_iff.mpr fun h => (hne h).elim, Complex.zero_re]
  -- Helper: `Ss.psiFn j (dividedH_u') (dividedH_v') = Js⁻¹ * uc8PsiHNat ... j` for `j ∈ unstableModes`
  have hpsi_divH : ∀ j ∈ unstableModes,
      Ss.psiFn j (dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ s hβ)
        (dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ s hβ) =
      Js⁻¹ * uc8PsiHNat PF ρ χ F T y (Icc s₀ S) s hβ j := fun j hj => by
    set gu := y.sourceGU_u' ν ρ χ F T (Icc s₀ S) s
    set gv := y.sourceGU_v' ν ρ χ F T (Icc s₀ S) s
    have hdiv_u : dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ s hβ =
        fun x => Js⁻¹ *
          (((((gu x - Ss.psiFn .weak gu gv * Ss.phiU .weak x) -
              Ss.psiFn .amp gu gv * Ss.phiU .amp x) -
              (es * psiDotFn PF (y.β s) .weak Ru Rv) * Ss.phiU .weak x) -
              (es * psiDotFn PF (y.β s) .amp Ru Rv) * Ss.phiU .amp x) -
              ((es * ys.modeQ PF ρ χ F T hβ .weak) * projPhiDotU PF (y.β s) hβ .weak x +
               (es * ys.modeQ PF ρ χ F T hβ .amp) * projPhiDotU PF (y.β s) hβ .amp x)) := by
      funext x; unfold dividedH_u' centralModes; dsimp only [ys, es, Js, Ss, gu, gv, Ru, Rv]
      rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; ring
    have hdiv_v : dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ s hβ =
        fun x => Js⁻¹ *
          (((((gv x - Ss.psiFn .weak gu gv * Ss.phiV .weak x) -
              Ss.psiFn .amp gu gv * Ss.phiV .amp x) -
              (es * psiDotFn PF (y.β s) .weak Ru Rv) * Ss.phiV .weak x) -
              (es * psiDotFn PF (y.β s) .amp Ru Rv) * Ss.phiV .amp x) -
              ((es * ys.modeQ PF ρ χ F T hβ .weak) * projPhiDotV PF (y.β s) hβ .weak x +
               (es * ys.modeQ PF ρ χ F T hβ .amp) * projPhiDotV PF (y.β s) hβ .amp x)) := by
      funext x; unfold dividedH_v' centralModes; dsimp only [ys, es, Js, Ss, gu, gv, Ru, Rv]
      rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; ring
    have hproj_m : ∀ i ∈ centralModes,
        MemLp (fun x => (projPhiDotU PF (y.β s) hβ i x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (projPhiDotV PF (y.β s) hβ i x : ℂ)) 2 (ouMeasure as) ∧
        Ss.psiFn j (projPhiDotU PF (y.β s) hβ i) (projPhiDotV PF (y.β s) hβ i) =
          Ss.psiFn j (phiDotU PF (y.β s) i) (phiDotV PF (y.β s) i) := fun i hi => by
      have hi_m := hrowsC_s.1 i hi
      have hequ : projPhiDotU PF (y.β s) hβ i = fun x =>
          (phiDotU PF (y.β s) i x - Ss.psiFn .weak (phiDotU PF (y.β s) i) (phiDotV PF (y.β s) i) * Ss.phiU .weak x) -
            Ss.psiFn .amp (phiDotU PF (y.β s) i) (phiDotV PF (y.β s) i) * Ss.phiU .amp x := by
        funext x; unfold projPhiDotU centralModes; dsimp only [Ss]; rw [Finset.sum_pair (by decide)]; ring
      have heqv : projPhiDotV PF (y.β s) hβ i = fun x =>
          (phiDotV PF (y.β s) i x - Ss.psiFn .weak (phiDotU PF (y.β s) i) (phiDotV PF (y.β s) i) * Ss.phiV .weak x) -
            Ss.psiFn .amp (phiDotU PF (y.β s) i) (phiDotV PF (y.β s) i) * Ss.phiV .amp x := by
        funext x; unfold projPhiDotV centralModes; dsimp only [Ss]; rw [Finset.sum_pair (by decide)]; ring
      have mu1 := hsub_m hi_m.1 (hsmul_m (Ss.psiFn .weak (phiDotU PF (y.β s) i) (phiDotV PF (y.β s) i)) hphi_w.1)
      have mv1 := hsub_m hi_m.2.1 (hsmul_m (Ss.psiFn .weak (phiDotU PF (y.β s) i) (phiDotV PF (y.β s) i)) hphi_w.2)
      have mu2 := hsub_m mu1 (hsmul_m (Ss.psiFn .amp (phiDotU PF (y.β s) i) (phiDotV PF (y.β s) i)) hphi_a.1)
      have mv2 := hsub_m mv1 (hsmul_m (Ss.psiFn .amp (phiDotU PF (y.β s) i) (phiDotV PF (y.β s) i)) hphi_a.2)
      refine ⟨hequ ▸ mu2, heqv ▸ mv2, ?_⟩
      rw [hequ, heqv, psiFn_sub Ss j mu1 mv1 (hsmul_m _ hphi_a.1) (hsmul_m _ hphi_a.2),
        psiFn_sub Ss j hi_m.1 hi_m.2.1 (hsmul_m _ hphi_w.1) (hsmul_m _ hphi_w.2),
        psiFn_smul Ss j _ hphi_w.1 hphi_w.2, psiFn_smul Ss j _ hphi_a.1 hphi_a.2,
        hpsi_phi_zero j hj .weak (by simp [centralModes]),
        hpsi_phi_zero j hj .amp (by simp [centralModes])]
      ring
    have hmw := hproj_m .weak (by simp [centralModes])
    have hma := hproj_m .amp (by simp [centralModes])
    have mu1 := hsub_m hgu_m (hsmul_m (Ss.psiFn .weak gu gv) hphi_w.1)
    have mv1 := hsub_m hgv_m (hsmul_m (Ss.psiFn .weak gu gv) hphi_w.2)
    have mu2 := hsub_m mu1 (hsmul_m (Ss.psiFn .amp gu gv) hphi_a.1)
    have mv2 := hsub_m mv1 (hsmul_m (Ss.psiFn .amp gu gv) hphi_a.2)
    have mu3 := hsub_m mu2 (hsmul_m (es * psiDotFn PF (y.β s) .weak Ru Rv) hphi_w.1)
    have mv3 := hsub_m mv2 (hsmul_m (es * psiDotFn PF (y.β s) .weak Ru Rv) hphi_w.2)
    have mu4 := hsub_m mu3 (hsmul_m (es * psiDotFn PF (y.β s) .amp Ru Rv) hphi_a.1)
    have mv4 := hsub_m mv3 (hsmul_m (es * psiDotFn PF (y.β s) .amp Ru Rv) hphi_a.2)
    have mu5 := hadd_m (hsmul_m (es * ys.modeQ PF ρ χ F T hβ .weak) hmw.1)
      (hsmul_m (es * ys.modeQ PF ρ χ F T hβ .amp) hma.1)
    have mv5 := hadd_m (hsmul_m (es * ys.modeQ PF ρ χ F T hβ .weak) hmw.2.1)
      (hsmul_m (es * ys.modeQ PF ρ χ F T hβ .amp) hma.2.1)
    rw [hdiv_u, hdiv_v, psiFn_smul_ne_zero Ss j (inv_ne_zero hJs_ne)]
    congr 1
    rw [psiFn_sub Ss j mu4 mv4 mu5 mv5,
      psiFn_sub Ss j mu3 mv3 (hsmul_m _ hphi_a.1) (hsmul_m _ hphi_a.2),
      psiFn_sub Ss j mu2 mv2 (hsmul_m _ hphi_w.1) (hsmul_m _ hphi_w.2),
      psiFn_sub Ss j mu1 mv1 (hsmul_m _ hphi_a.1) (hsmul_m _ hphi_a.2),
      psiFn_sub Ss j hgu_m hgv_m (hsmul_m _ hphi_w.1) (hsmul_m _ hphi_w.2),
      psiFn_add Ss j (hsmul_m _ hmw.1) (hsmul_m _ hmw.2.1) (hsmul_m _ hma.1) (hsmul_m _ hma.2.1),
      psiFn_smul Ss j _ hphi_w.1 hphi_w.2, psiFn_smul Ss j _ hphi_a.1 hphi_a.2,
      psiFn_smul Ss j _ hphi_w.1 hphi_w.2, psiFn_smul Ss j _ hphi_a.1 hphi_a.2,
      psiFn_smul Ss j _ hmw.1 hmw.2.1, psiFn_smul Ss j _ hma.1 hma.2.1,
      hpsi_phi_zero j hj .weak (by simp [centralModes]),
      hpsi_phi_zero j hj .amp (by simp [centralModes]),
      hmw.2.2, hma.2.2]
    unfold uc8PsiHNat centralModes
    dsimp only [ys, Ss, es, gu, gv]
    rw [Finset.sum_pair (by decide)]
    ring
  -- Helper: `modeLdotSjR PF (y.β s) hβ j barRu barRv = Js⁻¹ * modeLdotSjR PF (y.β s) hβ j Ru Rv`
  have hLdot_scale : ∀ j ∈ unstableModes,
      modeLdotSjR PF (y.β s) hβ j (fun x => Ru x / Js) (fun x => Rv x / Js) =
        Js⁻¹ * modeLdotSjR PF (y.β s) hβ j Ru Rv := fun j _ => by
    unfold modeLdotSjR
    dsimp only
    have hbarX : (R10.toLpOU as (fun x => ((Ru x / Js : ℝ) : ℂ)),
        R10.toLpOU as (fun x => ((Rv x / Js : ℝ) : ℂ))) = ((Js⁻¹ : ℝ) : ℂ) • RX := by
      have hu : (fun x => ((Ru x / Js : ℝ) : ℂ)) = fun x => ((Js⁻¹ * Ru x : ℝ) : ℂ) := by
        funext x; rw [div_eq_inv_mul]
      have hv : (fun x => ((Rv x / Js : ℝ) : ℂ)) = fun x => ((Js⁻¹ * Rv x : ℝ) : ℂ) := by
        funext x; rw [div_eq_inv_mul]
      rw [hu, hv, toLpOU_smul_ne_zero (inv_ne_zero hJs_ne), toLpOU_smul_ne_zero (inv_ne_zero hJs_ne)]; rfl
    change Ss.psiFn j (linOpDotPtU ν (y.β s)
        (fun x => (ouRep Ds.ha (Ss.reducedRes j (R10.toLpOU as (fun x => ((Ru x / Js : ℝ) : ℂ)),
          R10.toLpOU as (fun x => ((Rv x / Js : ℝ) : ℂ)))).1 |x|).re)
        (fun x => (ouRep Ds.ha (Ss.reducedRes j (R10.toLpOU as (fun x => ((Ru x / Js : ℝ) : ℂ)),
          R10.toLpOU as (fun x => ((Rv x / Js : ℝ) : ℂ)))).2 |x|).re))
      (linOpDotPtV ν (y.β s)
        (fun x => (ouRep Ds.ha (Ss.reducedRes j (R10.toLpOU as (fun x => ((Ru x / Js : ℝ) : ℂ)),
          R10.toLpOU as (fun x => ((Rv x / Js : ℝ) : ℂ)))).1 |x|).re)
        (fun x => (ouRep Ds.ha (Ss.reducedRes j (R10.toLpOU as (fun x => ((Ru x / Js : ℝ) : ℂ)),
          R10.toLpOU as (fun x => ((Rv x / Js : ℝ) : ℂ)))).2 |x|).re)) = _
    rw [hbarX, map_smul]
    obtain ⟨hYdom, _⟩ := reducedRes_dom_and_eq Ss j RX
    have hfd := R10.pairFormDomain.of_ouDomain hYdom
    have hfd_s : R10.pairFormDomain Ds.ha (((Js⁻¹ : ℝ) : ℂ) • Ss.reducedRes j RX) :=
      ⟨smul_mem_formDomain Ds.ha _ hfd.1, smul_mem_formDomain Ds.ha _ hfd.2⟩
    have hrep1 : (fun x => (ouRep Ds.ha (((Js⁻¹ : ℝ) : ℂ) • Ss.reducedRes j RX).1 |x|).re) =
        fun x => Js⁻¹ * (ouRep Ds.ha (Ss.reducedRes j RX).1 |x|).re := by
      funext x
      rw [show (((Js⁻¹ : ℝ) : ℂ) • Ss.reducedRes j RX).1 = ((Js⁻¹ : ℝ) : ℂ) • (Ss.reducedRes j RX).1 from rfl,
        ouRep_smul_of_mem Ds.ha _ hfd.1 hfd_s.1 (abs_nonneg x), Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hrep2 : (fun x => (ouRep Ds.ha (((Js⁻¹ : ℝ) : ℂ) • Ss.reducedRes j RX).2 |x|).re) =
        fun x => Js⁻¹ * (ouRep Ds.ha (Ss.reducedRes j RX).2 |x|).re := by
      funext x
      rw [show (((Js⁻¹ : ℝ) : ℂ) • Ss.reducedRes j RX).2 = ((Js⁻¹ : ℝ) : ℂ) • (Ss.reducedRes j RX).2 from rfl,
        ouRep_smul_of_mem Ds.ha _ hfd.2 hfd_s.2 (abs_nonneg x), Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hrep1, hrep2]
    have hLu : linOpDotPtU ν (y.β s)
          (fun x => Js⁻¹ * (ouRep Ds.ha (Ss.reducedRes j RX).1 |x|).re)
          (fun x => Js⁻¹ * (ouRep Ds.ha (Ss.reducedRes j RX).2 |x|).re) =
        fun x => Js⁻¹ * linOpDotPtU ν (y.β s)
          (fun x => (ouRep Ds.ha (Ss.reducedRes j RX).1 |x|).re)
          (fun x => (ouRep Ds.ha (Ss.reducedRes j RX).2 |x|).re) x := by
      funext x; unfold linOpDotPtU dilOp; rw [deriv_const_mul_field]; ring
    have hLv : linOpDotPtV ν (y.β s)
          (fun x => Js⁻¹ * (ouRep Ds.ha (Ss.reducedRes j RX).1 |x|).re)
          (fun x => Js⁻¹ * (ouRep Ds.ha (Ss.reducedRes j RX).2 |x|).re) =
        fun x => Js⁻¹ * linOpDotPtV ν (y.β s)
          (fun x => (ouRep Ds.ha (Ss.reducedRes j RX).1 |x|).re)
          (fun x => (ouRep Ds.ha (Ss.reducedRes j RX).2 |x|).re) x := by
      funext x; unfold linOpDotPtV dilOp; rw [deriv_const_mul_field]; ring
    rw [hLu, hLv, psiFn_smul_ne_zero Ss j (inv_ne_zero hJs_ne)]
  -- Unified product-rule ODE for `t ↦ J(t) * zeta j t = if ht then ψ_j(R(t)) else 0`
  have hprod_ode : ∀ j ∈ unstableModes,
      HasDerivAt (fun t =>
          if ht : βmin ≤ y.β t then
            (PF.five (y.β t) ht).psiFn j ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht)
          else 0)
        ((Ss.eig j + εs - es * modeGamma PF (y.β s) j) * Ss.psiFn j Ru Rv +
          (uc8PsiHNat PF ρ χ F T y (Icc s₀ S) s hβ j + es * modeLdotSjR PF (y.β s) hβ j Ru Rv)) s := by
    intro j hj
    obtain ⟨hrow, hzeta_d⟩ := hunst_s j hj
    have hmul := hJ_deriv_at.2.mul hzeta_d
    have hcongr : (fun t =>
        if ht : βmin ≤ y.β t then
          (PF.five (y.β t) ht).psiFn j ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht)
        else 0) =
      fun t => y.factorJ ν ρ s₀ t *
        (if ht : βmin ≤ y.β t then
          (PF.five (y.β t) ht).psiFn j
            (fun x => (y.state t).remRu PF ρ χ F T ht x / y.factorJ ν ρ s₀ t)
            (fun x => (y.state t).remRv PF ρ χ F T ht x / y.factorJ ν ρ s₀ t)
        else 0) := by
      funext t
      by_cases ht : βmin ≤ y.β t
      · simp only [ht, ↓reduceDIte]
        have hJt_ne : y.factorJ ν ρ s₀ t ≠ 0 := (Real.exp_pos _).ne'
        have hu : (fun x => (y.state t).remRu PF ρ χ F T ht x / y.factorJ ν ρ s₀ t) =
            fun x => (y.factorJ ν ρ s₀ t)⁻¹ * (y.state t).remRu PF ρ χ F T ht x := by
          funext x; rw [div_eq_inv_mul]
        have hv : (fun x => (y.state t).remRv PF ρ χ F T ht x / y.factorJ ν ρ s₀ t) =
            fun x => (y.factorJ ν ρ s₀ t)⁻¹ * (y.state t).remRv PF ρ χ F T ht x := by
          funext x; rw [div_eq_inv_mul]
        rw [hu, hv, psiFn_smul_ne_zero _ j (inv_ne_zero hJt_ne), ← mul_assoc, mul_inv_cancel₀ hJt_ne, one_mul]
      · simp only [ht, ↓reduceDIte, mul_zero]
    rw [hcongr]
    refine hmul.congr_deriv ?_
    have hzeta_s : (if ht : βmin ≤ y.β s then
          (PF.five (y.β s) ht).psiFn j (fun x => (y.state s).remRu PF ρ χ F T ht x / Js)
            (fun x => (y.state s).remRv PF ρ χ F T ht x / Js) else 0) =
        Js⁻¹ * Ss.psiFn j Ru Rv := by
      simp only [hβ, ↓reduceDIte]
      have hu : (fun x => Ru x / Js) = fun x => Js⁻¹ * Ru x := by funext x; rw [div_eq_inv_mul]
      have hv : (fun x => Rv x / Js) = fun x => Js⁻¹ * Rv x := by funext x; rw [div_eq_inv_mul]
      rw [show (y.state s).remRu PF ρ χ F T hβ = Ru from rfl,
          show (y.state s).remRv PF ρ χ F T hβ = Rv from rfl, hu, hv,
          psiFn_smul_ne_zero Ss j (inv_ne_zero hJs_ne)]
    rw [hrow]
    dsimp only
    change εs * Js * _ + Js * (Ss.eig j * _ +
        Ss.psiFn j (dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ s hβ)
          (dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ s hβ) +
        es * (-(modeGamma PF (y.β s) j * _) +
          modeLdotSjR PF (y.β s) hβ j (fun x => Ru x / Js) (fun x => Rv x / Js))) = _
    rw [hzeta_s, hpsi_divH j hj, hLdot_scale j hj]
    field_simp [hJs_ne]; ring
  -- Part 1: `(uc8:aODE)` for `j ∈ frameModes` (using `S.pinCoeff j = 1` and `uc8Kappa = -modeGamma`)
  have haODE : ∀ j ∈ frameModes,
      HasDerivAt (fun t => if ht : βmin ≤ y.β t then (y.state t).frameA PF ρ χ F T ht j else 0)
        ((Ss.eig j + εs + es * uc8Kappa PF (y.β s) hβ j) * ys.frameA PF ρ χ F T hβ j +
          uc8ForcingFrame PF ρ χ F T y (Icc s₀ S) s hβ j) s := fun j hj => by
    have hj_unst : j ∈ unstableModes := by
      simp only [frameModes, unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
      rcases hj with rfl | rfl <;> simp
    have hfun : (fun t => if ht : βmin ≤ y.β t then (y.state t).frameA PF ρ χ F T ht j else 0) =
        fun t => if ht : βmin ≤ y.β t then
          (PF.five (y.β t) ht).psiFn j ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht)
        else 0 := by
      funext t
      by_cases ht : βmin ≤ y.β t
      · simp only [ht, ↓reduceDIte]; unfold ChartState.frameA; dsimp only [ChartTraj.state]
        rw [pinCoeff_frame_eq_one (PF.five (y.β t) ht) hj, one_mul]
      · simp only [ht, ↓reduceDIte]
    rw [hfun]
    refine (hprod_ode j hj_unst).congr_deriv ?_
    have hcj : Ss.pinCoeff j = 1 := pinCoeff_frame_eq_one Ss hj
    have hκ : uc8Kappa PF (y.β s) hβ j = -modeGamma PF (y.β s) j := (hrows_id (y.β s) hβ hβs_rows).1 j hj
    unfold ChartState.frameA uc8ForcingFrame
    dsimp only [ys, Ss, Ru, Rv, ChartTraj.state]
    change (Ss.eig j + εs - es * modeGamma PF (y.β s) j) * Ss.psiFn j Ru Rv +
        (uc8PsiHNat PF ρ χ F T y (Icc s₀ S) s hβ j + es * modeLdotSjR PF (y.β s) hβ j Ru Rv) =
      (Ss.eig j + εs + es * uc8Kappa PF (y.β s) hβ j) * (Ss.pinCoeff j * Ss.psiFn j Ru Rv) +
        Ss.pinCoeff j * (uc8PsiHNat PF ρ χ F T y (Icc s₀ S) s hβ j + es * modeLdotSjR PF (y.β s) hβ j Ru Rv)
    rw [hcj, hκ]; ring
  -- Part 2: `(uc8:zODE)` for `.fast`
  have hzODE : HasDerivAt (fun t => if ht : βmin ≤ y.β t then (y.state t).fastZf PF ρ χ F T ht else 0)
      ((Ss.eig .fast + εs - es * modeGamma PF (y.β s) .fast) * ys.fastZf PF ρ χ F T hβ +
        uc8ForcingFast PF ρ χ F T y (Icc s₀ S) s hβ) s :=
    hprod_ode .fast (by simp [unstableModes])
  -- Part 3: `(uc8:Pplus)`
  have hRu_m : MemLp (fun x => (Ru x : ℂ)) 2 (ouMeasure as) := by
    have heq : Ru = fun x => ((ys.cutVu ν ρ χ F x + ys.b * refFaU ν (y.β s) x) -
        ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak x) -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.phiU .amp x := by
      funext x; unfold Ru ChartState.remRu ChartState.augUu; dsimp only [ys, Ss, ChartTraj.state]
    rw [heq]
    exact hsub_m (hsub_m (hadd_m hVu_m (hsmul_m _ hprof_m.2.2.2.2.1)) (hsmul_m _ hphi_w.1)) (hsmul_m _ hphi_a.1)
  have hRv_m : MemLp (fun x => (Rv x : ℂ)) 2 (ouMeasure as) := by
    have heq : Rv = fun x => ((ys.cutVv ν ρ χ T x + ys.b * refFaV ν (y.β s) x) -
        ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak x) -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.phiV .amp x := by
      funext x; unfold Rv ChartState.remRv ChartState.augUv; dsimp only [ys, Ss, ChartTraj.state]
    rw [heq]
    exact hsub_m (hsub_m (hadd_m hVv_m (hsmul_m _ hprof_m.2.2.2.2.2.1)) (hsmul_m _ hphi_w.2)) (hsmul_m _ hphi_a.2)
  have hWX_eq : WX + (y.k s : ℂ) • refColAt ν (y.β s) as = RX := by
    have hWu_eq : Wu = fun x => Ru x - y.k s * refFaU ν (y.β s) x := rfl
    have hWv_eq : Wv = fun x => Rv x - y.k s * refFaV ν (y.β s) x := rfl
    have hWX_sub : WX = RX - (y.k s : ℂ) • refColAt ν (y.β s) as := by
      unfold WX RX refColAt
      rw [hWu_eq, hWv_eq, toLpOU_sub hRu_m (hsmul_m _ hprof_m.2.2.2.2.1),
        toLpOU_sub hRv_m (hsmul_m _ hprof_m.2.2.2.2.2.1),
        toLpOU_smul _ hprof_m.2.2.2.2.1, toLpOU_smul _ hprof_m.2.2.2.2.2.1]
      rfl
    rw [hWX_sub, sub_add_cancel]
  have hfast_s := hfast_all (y.β s) hβ hβs_fast
  have hPsi_real : ∀ j ∈ unstableModes, Ss.PsiAug j (WX, (y.k s : ℂ)) = ((Ss.psiFn j Ru Rv : ℝ) : ℂ) := fun j hj => by
    unfold FiveModeData.PsiAug
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd']
    rw [hWX_eq]
    exact Complex.ext rfl (hfast_s.2.2.1.2.2.2.2.1 j hj Ru Rv)
  have hPplus : Ss.projUnstable (WX, (y.k s : ℂ)) =
      ∑ j ∈ frameModes, (((ys.frameA PF ρ χ F T hβ j / Ss.pinCoeff j : ℝ) : ℂ)) • Ss.PhiAug j +
      ((ys.fastZf PF ρ χ F T hβ : ℝ) : ℂ) • Ss.PhiAug .fast := by
    unfold FiveModeData.projUnstable unstableModes frameModes
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_pair (by decide),
      hPsi_real .frame1 (by simp [unstableModes]),
      hPsi_real .frame2 (by simp [unstableModes]),
      hPsi_real .fast (by simp [unstableModes])]
    have h1 : ys.frameA PF ρ χ F T hβ .frame1 / Ss.pinCoeff .frame1 = Ss.psiFn .frame1 Ru Rv := by
      unfold ChartState.frameA; dsimp only [ys, Ss, Ru, Rv, ChartTraj.state]
      change Ss.pinCoeff .frame1 * Ss.psiFn .frame1 Ru Rv / Ss.pinCoeff .frame1 = Ss.psiFn .frame1 Ru Rv
      rw [pinCoeff_frame_eq_one Ss (by simp [frameModes])]; ring
    have h2 : ys.frameA PF ρ χ F T hβ .frame2 / Ss.pinCoeff .frame2 = Ss.psiFn .frame2 Ru Rv := by
      unfold ChartState.frameA; dsimp only [ys, Ss, Ru, Rv, ChartTraj.state]
      change Ss.pinCoeff .frame2 * Ss.psiFn .frame2 Ru Rv / Ss.pinCoeff .frame2 = Ss.psiFn .frame2 Ru Rv
      rw [pinCoeff_frame_eq_one Ss (by simp [frameModes])]; ring
    rw [h1, h2]; abel
  -- Part 4: Frame & fast column/Riesz norms
  have hprofC_s := hprofC_all (y.β s) hβ hβs_pC
  have hprofC'_s := hprofC'_all (y.β s) hβ hβs_pC'
  have hfive_s := hfive_all (y.β s) hβ hβs_five
  have hpin_eval : Npin.eval as * (Np₀.eval as) ^ 2 ≤ N.eval as := by
    have h1 : Npin.eval as ≤ Npin.eval 1 * as ^ Npin.deg := PosPoly.eval_le_eval_one_mul_pow Npin ha1
    have h2 : Np₀.eval as ≤ Np₀.eval 1 * as ^ Np₀.deg := PosPoly.eval_le_eval_one_mul_pow Np₀ ha1
    have h3 : (Np₀.eval as) ^ 2 ≤ (Np₀.eval 1) ^ 2 * as ^ (2 * Np₀.deg) := by
      calc (Np₀.eval as) ^ 2 ≤ (Np₀.eval 1 * as ^ Np₀.deg) ^ 2 := pow_le_pow_left₀ (Np₀.eval_nonneg ha0.le) h2 2
        _ = (Np₀.eval 1) ^ 2 * as ^ (2 * Np₀.deg) := by rw [mul_pow, ← pow_mul]; ring
    have h4 : Npin.eval as * (Np₀.eval as) ^ 2 ≤ Npin.eval 1 * (Np₀.eval 1) ^ 2 * as ^ (Npin.deg + 2 * Np₀.deg) := by
      have hm := mul_le_mul h1 h3 (sq_nonneg _) (by have := Npin.eval_pos zero_le_one; positivity)
      rw [pow_add]; linarith only [hm, show Npin.eval 1 * as ^ Npin.deg * ((Np₀.eval 1) ^ 2 * as ^ (2 * Np₀.deg)) =
        Npin.eval 1 * (Np₀.eval 1) ^ 2 * (as ^ Npin.deg * as ^ (2 * Np₀.deg)) by ring]
    have h5 : Npin.eval 1 * (Np₀.eval 1) ^ 2 ≤ K_coef := by
      have := Npin.eval_pos zero_le_one; have := Np₀.eval_pos zero_le_one; have := Nfast.eval_pos zero_le_one
      unfold K_coef; nlinarith only [this, ‹0 < Npin.eval 1›, ‹0 < Np₀.eval 1›]
    have h6 : as ^ (Npin.deg + 2 * Np₀.deg) ≤ as ^ Dmax := pow_le_pow_right₀ ha1 (le_max_left _ _)
    exact h4.trans ((mul_le_mul h5 h6 (by positivity) hK_pos.le).trans (polyDom_eval_ge hK_pos Dmax ha1))
  have hNp0_ge1 : 1 ≤ Np₀.eval as := by
    have h0 : 0 ∈ Finset.range (Np₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have hle : Np₀.coeff 0 ≤ Np₀.eval as := by
      unfold PosPoly.eval
      simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => Np₀.coeff k * as ^ k)
        (fun k _ => mul_nonneg (Np₀.nonneg k) (pow_nonneg ha0.le k)) h0
    exact hNp₀_c0.trans hle
  have hNpin_le_N : Npin.eval as ≤ N.eval as := by
    have hsq : 1 ≤ (Np₀.eval as) ^ 2 := by nlinarith only [hNp0_ge1]
    exact (le_mul_of_one_le_right (Npin.eval_nonneg ha0.le) hsq).trans hpin_eval
  have hNfast_le_N : Nfast.eval as ≤ N.eval as := by
    have h1 : Nfast.eval as ≤ Nfast.eval 1 * as ^ Nfast.deg := PosPoly.eval_le_eval_one_mul_pow Nfast ha1
    have h2 : Nfast.eval 1 ≤ K_coef := by
      have := Npin.eval_pos zero_le_one; have := Np₀.eval_pos zero_le_one; have := Nfast.eval_pos zero_le_one
      unfold K_coef; nlinarith only [this, ‹0 < Npin.eval 1›, ‹0 < Np₀.eval 1›]
    exact h1.trans ((mul_le_mul h2 (pow_le_pow_right₀ ha1 (le_max_right _ _)) (by positivity) hK_pos.le).trans
      (polyDom_eval_ge hK_pos Dmax ha1))
  have hstrip_ne_C : (R10.obsStrip Ps C.M).Nonempty := by
    have hCM10 : 10 ≤ C.M := by have := C.hH; have := C.hKin_gt_prof; have := C.hM_gt_Kin; linarith
    refine ⟨1, zero_le_one, ?_⟩
    simp only [sub_self, mul_zero, add_zero]
    have hc0 := abs_innerC0_le
    nlinarith only [hc0, hCM10, hlogP10]
  have hframe_norms : ∀ j ∈ frameModes,
      Ss.augYNormWithDeriv C.M
          ((((ys.frameA PF ρ χ F T hβ j / Ss.pinCoeff j : ℝ) : ℂ)) • Ss.PhiAug j)
          (((Ss.eig j * ys.frameA PF ρ χ F T hβ j / Ss.pinCoeff j * Ss.kMode j : ℝ) : ℂ)) ≤
        N.eval as * frameVarpi ν (y.β s) (Ss.eig j) Np * as * |ys.frameA PF ρ χ F T hβ j| ∧
      ‖rieszP Ds.res (Ss.eig j : ℂ) (Ss.rad j) RX‖ ≤
        N.eval as * √Ps * |ys.frameA PF ρ χ F T hβ j| := fun j hj => by
    have hj_unst : j ∈ unstableModes := by
      simp only [frameModes, unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
      rcases hj with rfl | rfl <;> simp
    have hpin_j := hpin_all (y.β s) hβ hβs_pin hprofC'_s.1 j hj (hprofC'_s.2.2 j hj_unst)
    have hcj : Ss.pinCoeff j = 1 := pinCoeff_frame_eq_one Ss hj
    have hlam_lo : (9 / 10) * as ≤ Ss.eig j := by
      simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hfive_s.2.2.2.2.2.2.1
      · linarith only [hfive_s.2.2.2.2.2.2.2.2.1, ha0]
    have hϖ_cmp : frameVarpi ν (y.β s) (Ss.eig j) Np₀ ≤
        (Np₀.eval as) ^ 2 * frameVarpi ν (y.β s) (Ss.eig j) Np :=
      frameVarpi_le_of_H1 hν23le ha5 hP8 hμ1 hlam_lo hlogP10 hNp₀_c0
        hprofC'_s.1.1.2.1 (hβall s hs_cc).2
    have hfd_Phi : R10.pairFormDomain Ds.ha (Ss.PhiAug j).1 :=
      R10.pairFormDomain.of_ouDomain (Submodule.sub_mem _ (Ss.phi j).2 (Submodule.smul_mem _ _ Ss.hFa_dom))
    refine ⟨?_, ?_⟩
    · have hk_eq : (((Ss.eig j * ys.frameA PF ρ χ F T hβ j / Ss.pinCoeff j * Ss.kMode j : ℝ) : ℂ)) =
          (((ys.frameA PF ρ χ F T hβ j / Ss.pinCoeff j : ℝ) : ℂ)) * (((Ss.eig j * Ss.kMode j : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hk_eq, augYNormWithDeriv_smul Ss hP0 hstrip_ne_C _ _ _ hfd_Phi,
        Complex.norm_real, Real.norm_eq_abs, hcj, div_one]
      have hmono := augYNormWithDeriv_mono_M Ss hP1 (enlargeCuts_M_ge_self C Kpin) hstrip_ne_C
        (Ss.PhiAug j) (((Ss.eig j * Ss.kMode j : ℝ) : ℂ)) hfd_Phi
      have hrj := hpin_j.2.2.2.2.2.2.2.2.2.2.1
      rw [hcj, abs_one, mul_one] at hrj
      calc |ys.frameA PF ρ χ F T hβ j| * Ss.augYNormWithDeriv C.M (Ss.PhiAug j) (((Ss.eig j * Ss.kMode j : ℝ) : ℂ))
          ≤ |ys.frameA PF ρ χ F T hβ j| * (Npin.eval as * frameVarpi ν (y.β s) (Ss.eig j) Np₀ * as) :=
            mul_le_mul_of_nonneg_left (hmono.trans hrj) (abs_nonneg _)
        _ ≤ |ys.frameA PF ρ χ F T hβ j| *
              (Npin.eval as * ((Np₀.eval as) ^ 2 * frameVarpi ν (y.β s) (Ss.eig j) Np) * as) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hϖ_cmp (Npin.eval_nonneg ha0.le)) ha0.le) (abs_nonneg _)
        _ = (Npin.eval as * (Np₀.eval as) ^ 2) * (frameVarpi ν (y.β s) (Ss.eig j) Np * as * |ys.frameA PF ρ χ F T hβ j|) := by ring
        _ ≤ N.eval as * (frameVarpi ν (y.β s) (Ss.eig j) Np * as * |ys.frameA PF ρ χ F T hβ j|) :=
            mul_le_mul_of_nonneg_right hpin_eval (mul_nonneg (mul_nonneg
              (Real.rpow_nonneg (mul_nonneg (Np.eval_nonneg ha0.le) hP0.le) _) ha0.le) (abs_nonneg _))
        _ = N.eval as * frameVarpi ν (y.β s) (Ss.eig j) Np * as * |ys.frameA PF ρ χ F T hβ j| := by ring
    · rw [Ss.hpsi_riesz j RX, norm_smul]
      have hpsi_eq : Ss.psi j RX = ((Ss.psiFn j Ru Rv : ℝ) : ℂ) :=
        Complex.ext rfl (hfast_s.2.2.1.2.2.2.2.1 j hj_unst Ru Rv)
      have hphi_norm : ‖(Ss.phi j : H2Space as)‖ ≤ Npin.eval as * √Ps := by
        have htoLp := (pair_eq_toLpOU_of_real Ds.ha (R10.pairFormDomain.of_ouDomain (Ss.phi j).2) (Ss.hphi_real j)).symm
        have hpm := phi_memLp_of_five Ss j
        have h1 : ‖(Ss.phi j : H2Space as)‖ ≤ x2Norm as (Ss.phiU j) (Ss.phiV j) := by
          rw [← htoLp]; exact norm_pair_toLpOU_le_x2Norm hpm.1 hpm.2
        have h2 := hpin_j.2.2.2.2.1
        rw [hcj, abs_one, mul_one] at h2
        exact h1.trans h2
      rw [hpsi_eq, Complex.norm_real, Real.norm_eq_abs]
      have ha_eq : ys.frameA PF ρ χ F T hβ j = Ss.psiFn j Ru Rv := by
        unfold ChartState.frameA; dsimp only [ys, Ss, Ru, Rv, ChartTraj.state]
        change Ss.pinCoeff j * Ss.psiFn j Ru Rv = Ss.psiFn j Ru Rv
        rw [hcj, one_mul]
      rw [← ha_eq]
      calc |ys.frameA PF ρ χ F T hβ j| * ‖(Ss.phi j : H2Space as)‖
          ≤ |ys.frameA PF ρ χ F T hβ j| * (Npin.eval as * √Ps) :=
            mul_le_mul_of_nonneg_left hphi_norm (abs_nonneg _)
        _ ≤ |ys.frameA PF ρ χ F T hβ j| * (N.eval as * √Ps) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNpin_le_N (Real.sqrt_nonneg _)) (abs_nonneg _)
        _ = N.eval as * √Ps * |ys.frameA PF ρ χ F T hβ j| := by ring
  have hfast_aug : Ss.augYNormWithDeriv C.M
      (((ys.fastZf PF ρ χ F T hβ : ℝ) : ℂ) • Ss.PhiAug .fast)
      (((Ss.eig .fast * ys.fastZf PF ρ χ F T hβ * Ss.kMode .fast : ℝ) : ℂ)) ≤
      N.eval as * Ps * |ys.fastZf PF ρ χ F T hβ| := by
    have hfu := hfast_u_all (y.β s) hβ hβs_fu hprofC_s.1 hprofC_s.2.1.toQualHypQ'
    have hfd_Phi : R10.pairFormDomain Ds.ha (Ss.PhiAug .fast).1 :=
      R10.pairFormDomain.of_ouDomain (Submodule.sub_mem _ (Ss.phi .fast).2 (Submodule.smul_mem _ _ Ss.hFa_dom))
    have hk_eq : (((Ss.eig .fast * ys.fastZf PF ρ χ F T hβ * Ss.kMode .fast : ℝ) : ℂ)) =
        ((ys.fastZf PF ρ χ F T hβ : ℝ) : ℂ) * (((Ss.eig .fast * Ss.kMode .fast : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hk_eq, augYNormWithDeriv_smul Ss hP0 hstrip_ne_C _ _ _ hfd_Phi, Complex.norm_real, Real.norm_eq_abs]
    calc |ys.fastZf PF ρ χ F T hβ| * Ss.augYNormWithDeriv C.M (Ss.PhiAug .fast) (((Ss.eig .fast * Ss.kMode .fast : ℝ) : ℂ))
        ≤ |ys.fastZf PF ρ χ F T hβ| * (Nfast.eval as * Ps) :=
          mul_le_mul_of_nonneg_left hfu.2.2.1 (abs_nonneg _)
      _ ≤ |ys.fastZf PF ρ χ F T hβ| * (N.eval as * Ps) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNfast_le_N hP0.le) (abs_nonneg _)
      _ = N.eval as * Ps * |ys.fastZf PF ρ χ F T hβ| := by ring
  have hfast_riesz : ‖rieszP Ds.res (Ss.eig .fast : ℂ) (Ss.rad .fast) RX‖ =
      |ys.fastZf PF ρ χ F T hβ| := by
    rw [Ss.hpsi_riesz .fast RX, norm_smul, Ss.hnorm_fast, mul_one]
    have hpsi_eq : Ss.psi .fast RX = ((ys.fastZf PF ρ χ F T hβ : ℝ) : ℂ) :=
      Complex.ext rfl (hfast_s.2.2.1.2.2.2.2.1 .fast (by simp [unstableModes]) Ru Rv)
    rw [hpsi_eq, Complex.norm_real, Real.norm_eq_abs]
  exact ⟨haODE, hzODE, hPplus, hframe_norms, hfast_aug, hfast_riesz⟩

/-- Fixed-`C` instantiation of `uc8:exactODE''` given `hrows : S.unstableparamv4_rows_at Φ.PF C`
and Track A/D's `hUnst : fimiv7_unstableODE_statement' Φ.PF ρ C.R χ`. -/
theorem uc8_exactODE_final_at {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hUnst : fimiv7_unstableODE_statement' Φ.PF ρ C.R χ)
    (hrows : S.unstableparamv4_rows_at Φ.PF C) :
    uc8_exactODE_statement'' Φ.PF ρ C χ :=
  uc8_exactODE_final_of Φ.PF ρ C χ hUnst
    (K.frozenallv4_five_final Φ)
    (fasttransferv4_contour_boundedM_final_proved Φ one_pos)
    (S.uc8_pairings_PF_final Φ C)
    (S.profile_H1_H9_Q_final Φ)
    hrows

/-- **B2 Headline: Proposition `uc8:exactODE` (`Dyn.VIIB.uc8_exactODE_statement'' Φ.PF ρ C χ`,
paper line 27710)** in exact paper cut order (`6 ≤ H → ∃ K₀, ∀ ρ C χ, C.H = H → K₀ ≤ C.Kin → ...`),
conditional only on Track A/D's `fimiv7_unstableODE_statement' Φ.PF ρ C.R χ`. -/
theorem uc8_exactODE_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {H : ℝ} (hH : 6 ≤ H) :
    ∃ K₀ : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
      C.H = H → K₀ ≤ C.Kin →
      fimiv7_unstableODE_statement' Φ.PF ρ C.R χ →
      uc8_exactODE_statement'' Φ.PF ρ C χ := by
  obtain ⟨K₀, hK₀⟩ := unstableparamv4_rows_at_final Φ hH
  exact ⟨K₀, fun ρ C χ hCH hKin hUnst => uc8_exactODE_final_at Φ ρ C χ hUnst (hK₀ C hCH hKin)⟩

end ExactODEFinal

end ThermoBlowup.Dyn.Final.B
