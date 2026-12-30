/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track T (Part 2b): Nearby Regime for Columns `(F)` and `(fast r₁)`

Proves:
1. `ct17_transfer_near_F`: nearby regime (`as - a₀ ≤ 1`) for column `(F)` (unconditional in `C : CutsData`).
2. `ct17_transfer_near_fast`: nearby regime (`as - a₀ ≤ 1`) for column `(fast r₁)` (with threshold
   `K_fast` depending ONLY on `(Φ, Htarget)`).
-/
import ThermoBlowup.FinT2a

open Real Set Filter Topology MeasureTheory Metric Complex
open scoped Real NNReal ENNReal ContDiff
open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.PF ThermoBlowup.Dyn.Final
open ThermoBlowup.Modes ThermoBlowup.Exact ThermoBlowup.CentralCol ThermoBlowup.FastCol
open ThermoBlowup.FrameCol ThermoBlowup.Reg

namespace ThermoBlowup.Dyn.Final.T

/-! ### Section 3: Nearby regime for column `(F)` (`r = (Fs - F0, 0)`, `lamStar = as`) -/

set_option maxHeartbeats 2800000 in
/-- **Nearby regime (`as - a₀ ≤ 1`) for column `(F)`** of `ct17_transfer_diff`:
unconditional in `C : CutsData` (no `Kstar ≤ C.Kin` needed!). -/
theorem ct17_transfer_near_F {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (C : CutsData) :
    ∃ (Ntr : PosPoly) (βtr : ℝ), Φ.β₁ ≤ βtr ∧
      ∀ (β₀ β : ℝ) (hβ₀ : Φ.β₁ ≤ β₀) (hβ : Φ.β₁ ≤ β), βtr ≤ β₀ → β₀ ≤ β →
        refA ν β - refA ν β₀ ≤ 1 →
        let a₀ := refA ν β₀
        let P₀ := refP ν β₀
        let as := refA ν β
        let Ps := refP ν β
        let Ds := Φ.PF.coupled β hβ
        let Ss := Φ.PF.five β hβ
        let δ := Real.log (β / β₀)
        let Fs : H2Space as := refColAt ν β as
        let F0 : H2Space as := toX2 as (refFaU ν β₀) (refFaV ν β₀)
        ∃ hdom : Fs - F0 ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha),
          ∃ (gP : H2Space as) (gPu gPv : ℝ → ℝ) (hB : HSpace as) (θ : ModeIdx → ℂ),
            (as : ℂ) • (Fs - F0) - Ss.artOp ⟨Fs - F0, hdom⟩ =
              gP + R10.burnSource ν Ds.prof hB +
                ∑ i ∈ centralModes, θ i • (((Ss.eig i + as : ℝ) : ℂ) • (Ss.phi i : H2Space as)) ∧
            Measurable gPu ∧ Measurable gPv ∧
            IsPrepFinite Ps C.Jsp C.Kout gPu gPv ∧
            (gP.1 : ℝ → ℂ) =ᵐ[ouMeasure as] (fun x => (gPu x : ℂ)) ∧
            (gP.2 : ℝ → ℂ) =ᵐ[ouMeasure as] (fun x => (gPv x : ℂ)) ∧
            prepFnNorm as Ps C.H C.Jsp C.Kout gPu gPv ≤ Ntr.eval a₀ * δ * P₀ ^ 2 ∧
            ‖hB‖ ≤ Ntr.eval a₀ * δ * P₀ * Real.exp ((PosPoly.const 2000 (by norm_num)).eval a₀ * Ps * δ) ∧
            (∀ i ∈ centralModes, ‖θ i‖ ≤ Ntr.eval a₀ * δ * P₀) ∧
            ‖-((Ps : ℂ) * Ss.ellCLM (Fs - F0))‖ ≤ Ntr.eval a₀ * δ * P₀ ^ 2 := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩
  obtain ⟨C_Fa, βFaP, hC_Fa1, -, hFaP⟩ := Fa_and_F0_prep_near hνI C
  obtain ⟨C_R, βR, hC_R0, -, hRB⟩ := hReact_bound_of_near
  obtain ⟨N_y0, hNy0_1, βy0, hFy0⟩ := FrameCol.frame_norms_family
    Φ.hwPin.1.continuous Φ.hwPin.2.1 Φ.hwPin.2.2 (H := 0) (J := 1) (Mo := 0) (K := 3000)
    le_rfl le_rfl (by norm_num) (by norm_num)
  obtain ⟨C_pin, βpin, hCpin0, -, hPinDiff⟩ := pin_diff_transfer_family Φ.hwPin
  obtain ⟨βPsub, -, hPsub⟩ := abs_refP_sub_le
  obtain ⟨βsc, -, hsc⟩ := scale_monotone_and_near
  obtain ⟨βlin, hlinF⟩ := FimiTwo.linOp_refCol
  obtain ⟨βcl, hclF⟩ := refFa_classical
  obtain ⟨βmem, _, hMemAll⟩ := ct17_memLp_domain_final Φ
  obtain ⟨βf0m, hf0m⟩ := Exact.F0_memLp_family hνI
  obtain ⟨C_cen, n_cen, hC_cen1, βcen, hCen⟩ := Exact.central_common Φ.isNamed
  obtain ⟨_, -, hHC⟩ := highv4_coefficients_family canonColdFamily
    Φ.hwPin.1.continuous Φ.hwPin.2.1 Φ.hwPin.2.2 (M := 1) one_pos
  obtain ⟨βhc, hhc⟩ := hHC (1 / 2) (by norm_num)
  obtain ⟨_, -, βFa0, hFa0⟩ := Fa_family canonColdFamily
  obtain ⟨βcont, hCont⟩ := near_continuousOn canonColdFamily
  obtain ⟨_, βscC1, -, _, hJcU, hJcV, _⟩ := scaling_column_C1 hνI
  have hKout_nn : 0 ≤ C.Kout := by
    have h1 := C.hKin_gt_prof; have h2 := C.hKout_eq; have h3 := C.hH; have h4 := abs_nonneg innerC0
    linarith only [h1, h2, h3, h4]
  let C_gw : ℝ := √(2 * polyGwConst 1 ^ 2)
  have hCgw0 : 0 ≤ C_gw := Real.sqrt_nonneg _
  let K_tot : ℝ := 100 * C_Fa + 100 * C_R * (90 + N_y0 + 30 * C_gw + 1) +
      100 * (C_cen * (2 : ℝ) ^ n_cen) * C_Fa + 200 * C_pin + 100
  have hKtot : 0 < K_tot := by dsimp only [K_tot]; positivity
  let deg_tot : ℕ := max (n_cen + 7) 16
  let Ntr : PosPoly := (PosPoly.const K_tot hKtot).mul
    ((PosPoly.linear 1 1 one_pos zero_le_one).pow deg_tot)
  let B1 : ℝ := max (max (max βFaP βR) (max βy0 βpin)) (max (max βPsub βsc) (max βlin βcl))
  let B2 : ℝ := max (max (max βmem (βf0m + 1)) (max βcen βhc)) (max (max βFa0 βcont) (βscC1 + 1))
  let βtr : ℝ := max (max B1 B2) Φ.β₁
  refine ⟨Ntr, βtr, le_max_right _ _, fun β₀ β hβ₀ hβ hβ₀_ge hβ0s hnear => ?_⟩
  have hB1 : B1 ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ₀_ge
  have hB2 : B2 ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ₀_ge
  have bFaP : βFaP ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB1
  have bR : βR ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB1
  have by0 : βy0 ≤ β₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB1
  have bpin : βpin ≤ β₀ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB1
  have bPsub : βPsub ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB1
  have bsc : βsc ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB1
  have blin : βlin ≤ β₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB1
  have bcl : βcl ≤ β₀ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB1
  have bmem : βmem ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB2
  have bf0m : βf0m < β₀ := by
    have h := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB2
    linarith only [h]
  have bcen : βcen ≤ β₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB2
  have bhc : βhc ≤ β₀ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB2
  have bFa0 : βFa0 ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB2
  have bcont : βcont ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB2
  have bscC1 : βscC1 < β₀ := by
    have h := ((le_max_right _ _).trans (le_max_right _ _)).trans hB2
    linarith only [h]
  set a₀ := refA ν β₀
  set P₀ := refP ν β₀
  set μ₀ := refMu ν β₀
  set as := refA ν β
  set Ps := refP ν β
  set μs := refMu ν β
  set D₀ := Φ.PF.coupled β₀ hβ₀
  set Ds := Φ.PF.coupled β hβ
  set Ss := Φ.PF.five β hβ
  set δ := Real.log (β / β₀)
  set Fs : H2Space as := refColAt ν β as
  set F0 : H2Space as := toX2 as (refFaU ν β₀) (refFaV ν β₀)
  have hsc0s := hsc ν hνI β₀ β bsc hβ0s
  have ha0_le_as : a₀ ≤ as := hsc0s.2.1.2.1
  have hP0_le_Ps : P₀ ≤ Ps := hsc0s.2.1.2.2.1
  have hda : as - a₀ ≤ 11 / 5 * δ := hsc0s.2.1.2.2.2.1
  have hδ0 : 0 ≤ δ := hsc0s.2.1.1
  have hda_abs : |as - a₀| ≤ 3 * δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr ha0_le_as)]; linarith only [hda, hδ0]
  have ha₀5 : 50000 ≤ a₀ := hsc0s.1.1
  have ha₀1 : 1 ≤ a₀ := by linarith only [ha₀5]
  have ha₀0 : 0 < a₀ := by linarith only [ha₀5]
  have has5 : 50000 ≤ as := hsc0s.1.2.2.2.2.1
  have has0 : 0 < as := by linarith only [has5]
  have has_le_2a0 : as ≤ 2 * a₀ := by linarith only [hnear, ha₀5]
  have hP₀8 : 10 ^ 8 ≤ P₀ := hsc0s.1.2.1
  have hP₀1 : 1 ≤ P₀ := by linarith only [hP₀8]
  have hP₀0 : 0 < P₀ := by linarith only [hP₀8]
  have hPs8 : 10 ^ 8 ≤ Ps := hsc0s.1.2.2.2.2.2.1
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hμ₀_pos : 0 < μ₀ := hsc0s.1.2.2.1
  have hμ₀_le1 : μ₀ ≤ 1 := hsc0s.1.2.2.2.1
  have hμ_sub : |μs - μ₀| ≤ 5 * δ := hsc0s.2.1.2.2.2.2.1
  have hP_sub : |Ps - P₀| ≤ 6 * P₀ * δ := hPsub ν hνI β₀ β bPsub hβ0s hnear
  have hcut_s : -1 ≤ cutPoint C.Kout Ps := by
    have := cutPoint_pos_of_large hKout_nn hPs8; linarith only [this]
  have hNtr_ge : ∀ k : ℕ, k ≤ deg_tot → K_tot * a₀ ^ k ≤ Ntr.eval a₀ := fun k hk => by
    have h1 : a₀ ^ k ≤ (1 + a₀) ^ deg_tot :=
      (pow_le_pow_right₀ ha₀1 hk).trans (pow_le_pow_left₀ ha₀0.le (by linarith only [ha₀0]) _)
    have hev : Ntr.eval a₀ = K_tot * (1 + a₀) ^ deg_tot := by
      dsimp only [Ntr]
      rw [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_linear]; ring
    rw [hev]; exact mul_le_mul_of_nonneg_left h1 hKtot.le
  -- MemLp and domain membership
  obtain ⟨hm_F0u, hm_F0v, hdom_F0, _⟩ := hMemAll β₀ β hβ₀ hβ bmem
  have hdom_Fs : Fs ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) := Ss.hFa_dom
  have hdom_diff : Fs - F0 ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) :=
    Submodule.sub_mem _ hdom_Fs hdom_F0
  -- Classical Neumann for `F0` and operator equations
  obtain ⟨⟨u₁, u₂, hcnU⟩, ⟨v₁, v₂, hcnV⟩⟩ := hclF β₀ bcl ν hνI
  obtain ⟨hdom_F0_0, hlin_F0_0⟩ := hlinF β₀ blin ν hνI D₀
  obtain ⟨_, hlin_Fs_s⟩ := hlinF β (blin.trans hβ0s) ν hνI Ds
  have hlin_Fs : Ds.linOp ⟨Fs, hdom_Fs⟩ =
      ((2 * as : ℝ) : ℂ) • Fs + ((2 * μs : ℝ) : ℂ) • FimiTwo.refF0At ν β as := by
    convert hlin_Fs_s using 1
  -- Prepared bounds for the 6 building blocks
  obtain ⟨⟨hf_F0, hp_F0⟩, ⟨hf_E11, hp_E11⟩, ⟨hf_DF0, hp_DF0⟩,
    ⟨hf_F0s, hp_F0s⟩, ⟨hf_F0d, hp_F0d⟩, ⟨hn_Fad, hf_Fad, hp_Fad⟩⟩ := hFaP β₀ β bFaP hβ0s hnear
  -- Measurability of `refFaU/V` and `profF`
  have hcu0 : ContinuousOn (refFaU ν β₀) (Ici 0) := (JointC1.slices hJcU bscC1).1
  have hcv0 : ContinuousOn (refFaV ν β₀) (Ici 0) := (JointC1.slices hJcV bscC1).1
  have hcus : ContinuousOn (refFaU ν β) (Ici 0) := (JointC1.slices hJcU (lt_of_lt_of_le bscC1 hβ0s)).1
  have hcvs : ContinuousOn (refFaV ν β) (Ici 0) := (JointC1.slices hJcV (lt_of_lt_of_le bscC1 hβ0s)).1
  have hm_F0u_meas : Measurable (refFaU ν β₀) := by
    have e : refFaU ν β₀ = fun x => refFaU ν β₀ |x| := funext fun x => by
      unfold refFaU Dyn.profF'
      by_cases hx : 0 ≤ x
      · simp [hx, abs_of_nonneg hx]
      · have hxn : x < 0 := lt_of_not_ge hx
        have hpos : 0 ≤ -x := neg_nonneg.mpr hxn.le
        simp [hx, abs_of_neg hxn, hpos]
    rw [e]; exact measurable_abs_comp_of_continuousOn hcu0
  have hm_F0v_meas : Measurable (refFaV ν β₀) := by
    have e : refFaV ν β₀ = fun x => refFaV ν β₀ |x| := funext fun x => by
      unfold refFaV Dyn.profW'
      by_cases hx : 0 ≤ x
      · simp [hx, abs_of_nonneg hx]
      · have hxn : x < 0 := lt_of_not_ge hx
        have hpos : 0 ≤ -x := neg_nonneg.mpr hxn.le
        simp [hx, abs_of_neg hxn, hpos]
    rw [e]; exact measurable_abs_comp_of_continuousOn hcv0
  have hm_Fsu_meas : Measurable (refFaU ν β) := by
    have e : refFaU ν β = fun x => refFaU ν β |x| := funext fun x => by
      unfold refFaU Dyn.profF'
      by_cases hx : 0 ≤ x
      · simp [hx, abs_of_nonneg hx]
      · have hxn : x < 0 := lt_of_not_ge hx
        have hpos : 0 ≤ -x := neg_nonneg.mpr hxn.le
        simp [hx, abs_of_neg hxn, hpos]
    rw [e]; exact measurable_abs_comp_of_continuousOn hcus
  have hm_Fsv_meas : Measurable (refFaV ν β) := by
    have e : refFaV ν β = fun x => refFaV ν β |x| := funext fun x => by
      unfold refFaV Dyn.profW'
      by_cases hx : 0 ≤ x
      · simp [hx, abs_of_nonneg hx]
      · have hxn : x < 0 := lt_of_not_ge hx
        have hpos : 0 ≤ -x := neg_nonneg.mpr hxn.le
        simp [hx, abs_of_neg hxn, hpos]
    rw [e]; exact measurable_abs_comp_of_continuousOn hcvs
  have hm_f0_meas := measurable_profF_of_contOn (hCont β₀ bcont ν hνI).2
  have hm_fs_meas := measurable_profF_of_contOn (hCont β (bcont.trans hβ0s) ν hνI).2
  -- Reaction term `hB0`
  have hF0_pt_all := (hFa0 β₀ bFa0 ν hνI).1
  have hF0u_poly : ∀ x ≥ (0 : ℝ), |refFaU ν β₀ x| ≤ 30 * P₀ * (1 + x) ^ 1 := fun x hx => by
    rw [pow_one]; unfold refFaU Dyn.profF'; simp only [hx, ↓reduceIte, abs_neg]
    exact (hF0_pt_all x hx).1
  have hF0v_poly : ∀ x ≥ (0 : ℝ), |refFaV ν β₀ x| ≤ 30 * P₀ * (1 + x) ^ 1 := fun x hx => by
    rw [pow_one]; unfold refFaV Dyn.profW'; simp only [hx, ↓reduceIte]
    rw [show -(x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) - 2 =
      -(x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x + 2) by ring, abs_neg]
    exact (hF0_pt_all x hx).2
  have hIu_half := integrableOn_gw_half_of_poly (a := a₀) (k := 1) (A := 30 * P₀) (by linarith only [ha₀5]) (by positivity)
    hm_F0u_meas.aestronglyMeasurable (fun x hx => hF0u_poly x hx.le)
  have hIv_half := integrableOn_gw_half_of_poly (a := a₀) (k := 1) (A := 30 * P₀) (by linarith only [ha₀5]) (by positivity)
    hm_F0v_meas.aestronglyMeasurable (fun x hx => hF0v_poly x hx.le)
  have hS_F0 : ∀ x ∈ Icc (0 : ℝ) 2, |refFaV ν β₀ x| ≤ 90 * P₀ := fun x hx => by
    have h1 := hF0v_poly x hx.1; rw [pow_one] at h1; nlinarith only [h1, hx.2, hP₀0]
  obtain ⟨hm_hB0, hhB0_bd⟩ := hRB ν hνI β₀ β bR hβ0s hnear (refFaU ν β₀) (refFaV ν β₀)
    hm_F0u_meas hm_F0v_meas hIu_half.1 hIv_half.1 (90 * P₀) (by positivity) hS_F0
  let hB0 : HSpace as := R10.toLpOU as (fun x => (hReactFn ν β₀ β (refFaU ν β₀) (refFaV ν β₀) x : ℂ))
  have hSE_F0_bd : √(∫ x in Ioi (0 : ℝ), Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) *
      refFaU ν β₀ x ^ 2 * gw a₀ x) ≤ N_y0 * a₀ ^ 12 * P₀ := by
    have hm_F0u_0 : MemLp (fun x => (refFaU ν β₀ x : ℂ)) 2 (ouMeasure a₀) :=
      (hMemAll β₀ β₀ hβ₀ hβ₀ bmem).1
    rw [← norm_SE_op_eq_sqrt_int D₀ hm_F0u_0]
    have hy0 := (hFy0 β₀ by0 ν Φ.hν1 Φ.hν2 D₀).1
    have hstrip0 : 0 ≤ R10.stripSup D₀.ha P₀ 0 (refColAt ν β₀ a₀) := R10.stripSup_nonneg _ _ _ _
    have hSE_le : a₀ ^ (-(1 / 4 : ℝ)) * ‖D₀.prof.SE.op (refColAt ν β₀ a₀).1‖ ≤ N_y0 * a₀ ^ 11 * P₀ := by
      unfold R10.y0Norm at hy0; linarith only [hy0, hstrip0]
    have ha14 : 0 < a₀ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ha₀0 _
    have hmul := mul_le_mul_of_nonneg_left hSE_le ha14.le
    have hcan : a₀ ^ (1 / 4 : ℝ) * (a₀ ^ (-(1 / 4 : ℝ)) * ‖D₀.prof.SE.op (refColAt ν β₀ a₀).1‖) =
        ‖D₀.prof.SE.op (refColAt ν β₀ a₀).1‖ := by
      rw [← mul_assoc, ← Real.rpow_add ha₀0, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [hcan] at hmul
    have ha14_le : a₀ ^ (1 / 4 : ℝ) ≤ a₀ :=
      (Real.rpow_le_rpow_of_exponent_le ha₀1 (by norm_num)).trans_eq (Real.rpow_one a₀)
    calc ‖D₀.prof.SE.op (R10.toLpOU a₀ (fun x => (refFaU ν β₀ x : ℂ)))‖
        ≤ a₀ ^ (1 / 4 : ℝ) * (N_y0 * a₀ ^ 11 * P₀) := hmul
      _ ≤ a₀ * (N_y0 * a₀ ^ 11 * P₀) := mul_le_mul_of_nonneg_right ha14_le (by positivity)
      _ = N_y0 * a₀ ^ 12 * P₀ := by ring
  have hB0_norm : ‖-hB0‖ ≤ Ntr.eval a₀ * δ * P₀ *
      Real.exp ((PosPoly.const 2000 (by norm_num)).eval a₀ * Ps * δ) := by
    rw [norm_neg]
    refine hhB0_bd.trans ?_
    rw [PosPoly.eval_const]
    have hres_le : P₀⁻¹ * √((∫ x in Ioi (0 : ℝ), refFaU ν β₀ x ^ 2 * gw (a₀ / 2) x) +
        ∫ x in Ioi (0 : ℝ), refFaV ν β₀ x ^ 2 * gw (a₀ / 2) x) ≤ 30 * C_gw := by
      have hsum : (∫ x in Ioi (0 : ℝ), refFaU ν β₀ x ^ 2 * gw (a₀ / 2) x) +
          (∫ x in Ioi (0 : ℝ), refFaV ν β₀ x ^ 2 * gw (a₀ / 2) x) ≤
          (30 * P₀) ^ 2 * (2 * polyGwConst 1 ^ 2) := by
        have h1 := add_le_add hIu_half.2 hIv_half.2
        have heq : (polyGwConst 1 * (30 * P₀)) ^ 2 + (polyGwConst 1 * (30 * P₀)) ^ 2 =
            (30 * P₀) ^ 2 * (2 * polyGwConst 1 ^ 2) := by ring
        linarith only [h1, heq]
      have hsq : √((∫ x in Ioi (0 : ℝ), refFaU ν β₀ x ^ 2 * gw (a₀ / 2) x) +
          ∫ x in Ioi (0 : ℝ), refFaV ν β₀ x ^ 2 * gw (a₀ / 2) x) ≤ 30 * P₀ * C_gw := by
        calc _ ≤ √((30 * P₀) ^ 2 * (2 * polyGwConst 1 ^ 2)) := Real.sqrt_le_sqrt hsum
          _ = 30 * P₀ * C_gw := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      calc P₀⁻¹ * _ ≤ P₀⁻¹ * (30 * P₀ * C_gw) := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hP₀0.le)
        _ = 30 * C_gw := by field_simp [hP₀0.ne']
    have hinner : 90 * P₀ + √(∫ x in Ioi (0 : ℝ),
          Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) *
          refFaU ν β₀ x ^ 2 * gw a₀ x) +
        P₀⁻¹ * √((∫ x in Ioi (0 : ℝ), refFaU ν β₀ x ^ 2 * gw (a₀ / 2) x) +
          ∫ x in Ioi (0 : ℝ), refFaV ν β₀ x ^ 2 * gw (a₀ / 2) x) ≤
        (90 + N_y0 + 30 * C_gw) * a₀ ^ 12 * P₀ := by
      have ha12 : 1 ≤ a₀ ^ 12 := one_le_pow₀ ha₀1
      have h1 : 90 * P₀ ≤ 90 * a₀ ^ 12 * P₀ := by nlinarith only [ha12, hP₀0]
      have h2 : 30 * C_gw ≤ 30 * C_gw * a₀ ^ 12 * P₀ := by
        have h12P : 1 ≤ a₀ ^ 12 * P₀ := by nlinarith only [ha12, hP₀1]
        nlinarith only [h12P, hCgw0]
      linarith only [hSE_F0_bd, hres_le, h1, h2]
    have has3 : as ^ 3 ≤ 8 * a₀ ^ 3 := by
      calc as ^ 3 ≤ (2 * a₀) ^ 3 := pow_le_pow_left₀ has0.le has_le_2a0 3
        _ = 8 * a₀ ^ 3 := by ring
    have hcoef : C_R * as ^ 3 * ((90 + N_y0 + 30 * C_gw) * a₀ ^ 12) ≤ Ntr.eval a₀ := by
      have hle := hNtr_ge 15 (by dsimp only [deg_tot]; omega)
      have h1 : 8 * C_R * (90 + N_y0 + 30 * C_gw) ≤ K_tot := by
        dsimp only [K_tot]
        have hc1 : 0 ≤ C_cen * (2 : ℝ) ^ n_cen * C_Fa := by positivity
        nlinarith only [hC_Fa1, hC_R0, hNy0_1, hCgw0, hc1, hCpin0]
      calc C_R * as ^ 3 * ((90 + N_y0 + 30 * C_gw) * a₀ ^ 12)
          ≤ C_R * (8 * a₀ ^ 3) * ((90 + N_y0 + 30 * C_gw) * a₀ ^ 12) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left has3 hC_R0) (by positivity)
        _ = (8 * C_R * (90 + N_y0 + 30 * C_gw)) * a₀ ^ 15 := by ring
        _ ≤ K_tot * a₀ ^ 15 := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ Ntr.eval a₀ := hle
    calc C_R * as ^ 3 * δ * Real.exp (2000 * Ps * δ) * _
        ≤ C_R * as ^ 3 * δ * Real.exp (2000 * Ps * δ) * ((90 + N_y0 + 30 * C_gw) * a₀ ^ 12 * P₀) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (C_R * as ^ 3 * ((90 + N_y0 + 30 * C_gw) * a₀ ^ 12)) * (δ * P₀ * Real.exp (2000 * Ps * δ)) := by ring
      _ ≤ Ntr.eval a₀ * (δ * P₀ * Real.exp (2000 * Ps * δ)) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = Ntr.eval a₀ * δ * P₀ * Real.exp (2000 * Ps * δ) := by ring
  -- Define `gPu, gPv` and `gP := toX2 as gPu gPv`
  let gPu : ℝ → ℝ := fun x =>
    -as * (refFaU ν β x - refFaU ν β₀ x) + (-(2 * (as - a₀))) * refFaU ν β₀ x +
      (-(2 * (μs - μ₀))) * Dyn.profF ν β x + (-(2 * μ₀)) * (Dyn.profF ν β x - Dyn.profF ν β₀ x) +
      (as - a₀) * dilOp (refFaU ν β₀) x + (μs - μ₀) * refFaU ν β₀ x
  let gPv : ℝ → ℝ := fun x =>
    -as * (refFaV ν β x - refFaV ν β₀ x) + (-(2 * (as - a₀))) * refFaV ν β₀ x +
      (-(2 * (μs - μ₀))) * (0 : ℝ) + (-(2 * μ₀)) * (0 : ℝ) +
      (as - a₀) * dilOp (refFaV ν β₀) x + (μs - μ₀) * (0 : ℝ)
  have hgPu_meas : Measurable gPu := by
    dsimp only [gPu]
    exact (((((measurable_const.mul (hm_Fsu_meas.sub hm_F0u_meas)).add
      (measurable_const.mul hm_F0u_meas)).add
      (measurable_const.mul hm_fs_meas)).add
      (measurable_const.mul (hm_fs_meas.sub hm_f0_meas))).add
      (measurable_const.mul (measurable_dilOp _))).add
      (measurable_const.mul hm_F0u_meas)
  have hgPv_meas : Measurable gPv := by
    dsimp only [gPv]
    exact (((((measurable_const.mul (hm_Fsv_meas.sub hm_F0v_meas)).add
      (measurable_const.mul hm_F0v_meas)).add
      measurable_const).add measurable_const).add
      (measurable_const.mul (measurable_dilOp _))).add measurable_const
  -- `MemLp` of each of the 6 pieces in `ouMeasure as`
  have hm_Fsu : MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure as) :=
    (hMemAll β β hβ hβ (bmem.trans hβ0s)).1
  have hm_Fsv : MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure as) :=
    (hMemAll β β hβ hβ (bmem.trans hβ0s)).2.1
  have hm_Fadu : MemLp (fun x => ((refFaU ν β x - refFaU ν β₀ x : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert hm_Fsu.sub hm_F0u using 1; ext x; simp
  have hm_Fadv : MemLp (fun x => ((refFaV ν β x - refFaV ν β₀ x : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert hm_Fsv.sub hm_F0v using 1; ext x; simp
  have hm_fs : MemLp (fun x => (Dyn.profF ν β x : ℂ)) 2 (ouMeasure as) :=
    (hf0m β (lt_of_lt_of_le bf0m hβ0s) as has0).1
  have hm_f0 : MemLp (fun x => (Dyn.profF ν β₀ x : ℂ)) 2 (ouMeasure as) :=
    (hf0m β₀ bf0m as has0).1
  have hm_fd : MemLp (fun x => ((Dyn.profF ν β x - Dyn.profF ν β₀ x : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert hm_fs.sub hm_f0 using 1; ext x; simp
  have hm_zero : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure as) := by
    simpa only [Complex.ofReal_zero, Pi.zero_def] using (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure as))
  have hm_dilU : MemLp (fun x => (dilOp (refFaU ν β₀) x : ℂ)) 2 (ouMeasure as) :=
    dilOp_memLp_of_classical has0 hcnU
  have hm_dilV : MemLp (fun x => (dilOp (refFaV ν β₀) x : ℂ)) 2 (ouMeasure as) :=
    dilOp_memLp_of_classical has0 hcnV
  have hsm : ∀ (c : ℝ) {u v : ℝ → ℝ},
      MemLp (fun x => (u x : ℂ)) 2 (ouMeasure as) →
      MemLp (fun x => (v x : ℂ)) 2 (ouMeasure as) →
      IsPrepFinite Ps C.Jsp C.Kout u v →
      MemLp (fun x => ((c * u x : ℝ) : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun x => ((c * v x : ℝ) : ℂ)) 2 (ouMeasure as) ∧
      IsPrepFinite Ps C.Jsp C.Kout (fun x => c * u x) (fun x => c * v x) ∧
      prepFnNorm as Ps C.H C.Jsp C.Kout (fun x => c * u x) (fun x => c * v x) ≤
        |c| * prepFnNorm as Ps C.H C.Jsp C.Kout u v := fun c u v hmu hmv hf => by
    have h1 := prepFnNorm_smul_le (a := as) (H := C.H) hPs0.le hcut_s c hf
    refine ⟨?_, ?_, h1.1, h1.2⟩
    · convert hmu.const_smul (c : ℂ) using 1; ext x; simp
    · convert hmv.const_smul (c : ℂ) using 1; ext x; simp
  have t1 := hsm (-as) hm_Fadu hm_Fadv hf_Fad
  have t2 := hsm (-(2 * (as - a₀))) hm_F0u hm_F0v hf_F0
  have t3 := hsm (-(2 * (μs - μ₀))) hm_fs hm_zero hf_F0s
  have t4 := hsm (-(2 * μ₀)) hm_fd hm_zero hf_F0d
  have t5 := hsm (as - a₀) hm_dilU hm_dilV hf_DF0
  have t6 := hsm (μs - μ₀) hm_F0u hm_zero hf_E11
  have s12 := prepFnNorm_add_le (a := as) (H := C.H) hPs0.le hcut_s t1.1 t1.2.1 t2.1 t2.2.1 t1.2.2.1 t2.2.2.1
  have hm12u : MemLp (fun x => ((-as * (refFaU ν β x - refFaU ν β₀ x) + -(2 * (as - a₀)) * refFaU ν β₀ x : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert t1.1.add t2.1 using 1; ext x; simp
  have hm12v : MemLp (fun x => ((-as * (refFaV ν β x - refFaV ν β₀ x) + -(2 * (as - a₀)) * refFaV ν β₀ x : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert t1.2.1.add t2.2.1 using 1; ext x; simp
  have s123 := prepFnNorm_add_le (a := as) (H := C.H) hPs0.le hcut_s hm12u hm12v t3.1 t3.2.1 s12.1 t3.2.2.1
  have hm123u : MemLp (fun x => (((-as * (refFaU ν β x - refFaU ν β₀ x) + -(2 * (as - a₀)) * refFaU ν β₀ x) + -(2 * (μs - μ₀)) * Dyn.profF ν β x : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert hm12u.add t3.1 using 1; ext x; simp
  have hm123v : MemLp (fun x => (((-as * (refFaV ν β x - refFaV ν β₀ x) + -(2 * (as - a₀)) * refFaV ν β₀ x) + -(2 * (μs - μ₀)) * 0 : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert hm12v.add t3.2.1 using 1; ext x; simp
  have s1234 := prepFnNorm_add_le (a := as) (H := C.H) hPs0.le hcut_s hm123u hm123v t4.1 t4.2.1 s123.1 t4.2.2.1
  have hm1234u : MemLp (fun x => ((((-as * (refFaU ν β x - refFaU ν β₀ x) + -(2 * (as - a₀)) * refFaU ν β₀ x) + -(2 * (μs - μ₀)) * Dyn.profF ν β x) + -(2 * μ₀) * (Dyn.profF ν β x - Dyn.profF ν β₀ x) : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert hm123u.add t4.1 using 1; ext x; simp
  have hm1234v : MemLp (fun x => ((((-as * (refFaV ν β x - refFaV ν β₀ x) + -(2 * (as - a₀)) * refFaV ν β₀ x) + -(2 * (μs - μ₀)) * 0) + -(2 * μ₀) * 0 : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert hm123v.add t4.2.1 using 1; ext x; simp
  have s12345 := prepFnNorm_add_le (a := as) (H := C.H) hPs0.le hcut_s hm1234u hm1234v t5.1 t5.2.1 s1234.1 t5.2.2.1
  have hm12345u : MemLp (fun x => (((((-as * (refFaU ν β x - refFaU ν β₀ x) + -(2 * (as - a₀)) * refFaU ν β₀ x) + -(2 * (μs - μ₀)) * Dyn.profF ν β x) + -(2 * μ₀) * (Dyn.profF ν β x - Dyn.profF ν β₀ x)) + (as - a₀) * dilOp (refFaU ν β₀) x : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert hm1234u.add t5.1 using 1; ext x; simp
  have hm12345v : MemLp (fun x => (((((-as * (refFaV ν β x - refFaV ν β₀ x) + -(2 * (as - a₀)) * refFaV ν β₀ x) + -(2 * (μs - μ₀)) * 0) + -(2 * μ₀) * 0) + (as - a₀) * dilOp (refFaV ν β₀) x : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert hm1234v.add t5.2.1 using 1; ext x; simp
  have sAll := prepFnNorm_add_le (a := as) (H := C.H) hPs0.le hcut_s hm12345u hm12345v t6.1 t6.2.1 s12345.1 t6.2.2.1
  have hm_gPu : MemLp (fun x => (gPu x : ℂ)) 2 (ouMeasure as) := by
    convert hm12345u.add t6.1 using 1; ext x; simp [gPu]
  have hm_gPv : MemLp (fun x => (gPv x : ℂ)) 2 (ouMeasure as) := by
    convert hm12345v.add t6.2.1 using 1; ext x; simp [gPv]
  have hgP_prep_bd : prepFnNorm as Ps C.H C.Jsp C.Kout gPu gPv ≤ Ntr.eval a₀ * δ * P₀ ^ 2 := by
    have hsum : prepFnNorm as Ps C.H C.Jsp C.Kout gPu gPv ≤
        |-as| * (C_Fa * a₀ ^ 7 * δ * P₀ ^ 2) + |-(2 * (as - a₀))| * (C_Fa * P₀ ^ 2) +
        |-(2 * (μs - μ₀))| * (C_Fa * a₀ * P₀ ^ 2) + |-(2 * μ₀)| * (C_Fa * a₀ * δ * P₀ ^ 2) +
        |as - a₀| * (C_Fa * a₀ ^ 8 * P₀ ^ 2) + |μs - μ₀| * (C_Fa * P₀ ^ 2) := by
      have p1 := t1.2.2.2.trans (mul_le_mul_of_nonneg_left hp_Fad (abs_nonneg _))
      have p2 := t2.2.2.2.trans (mul_le_mul_of_nonneg_left hp_F0 (abs_nonneg _))
      have p3 := t3.2.2.2.trans (mul_le_mul_of_nonneg_left hp_F0s (abs_nonneg _))
      have p4 := t4.2.2.2.trans (mul_le_mul_of_nonneg_left hp_F0d (abs_nonneg _))
      have p5 := t5.2.2.2.trans (mul_le_mul_of_nonneg_left hp_DF0 (abs_nonneg _))
      have p6 := t6.2.2.2.trans (mul_le_mul_of_nonneg_left hp_E11 (abs_nonneg _))
      have hsAll2 : prepFnNorm as Ps C.H C.Jsp C.Kout gPu gPv ≤ _ := sAll.2
      linarith only [hsAll2, s12345.2, s1234.2, s123.2, s12.2, p1, p2, p3, p4, p5, p6]
    refine hsum.trans ?_
    have ha8 : 1 ≤ a₀ ^ 8 := one_le_pow₀ ha₀1
    have ha18 : a₀ ≤ a₀ ^ 8 := le_self_pow₀ ha₀1 (by norm_num)
    have h1 : |-as| ≤ 2 * a₀ := by rw [abs_neg, abs_of_pos has0]; exact has_le_2a0
    have h2 : |-(2 * (as - a₀))| ≤ 6 * δ := by
      rw [abs_neg, abs_mul, abs_of_pos two_pos]; linarith only [hda_abs]
    have h3 : |-(2 * (μs - μ₀))| ≤ 10 * δ := by
      rw [abs_neg, abs_mul, abs_of_pos two_pos]; linarith only [hμ_sub]
    have h4 : |-(2 * μ₀)| ≤ 2 := by rw [abs_neg, abs_of_pos (by positivity)]; linarith only [hμ₀_le1]
    have htot : |-as| * (C_Fa * a₀ ^ 7 * δ * P₀ ^ 2) + |-(2 * (as - a₀))| * (C_Fa * P₀ ^ 2) +
        |-(2 * (μs - μ₀))| * (C_Fa * a₀ * P₀ ^ 2) + |-(2 * μ₀)| * (C_Fa * a₀ * δ * P₀ ^ 2) +
        |as - a₀| * (C_Fa * a₀ ^ 8 * P₀ ^ 2) + |μs - μ₀| * (C_Fa * P₀ ^ 2) ≤
        28 * C_Fa * a₀ ^ 8 * δ * P₀ ^ 2 := by
      have q1 : |-as| * (C_Fa * a₀ ^ 7 * δ * P₀ ^ 2) ≤ 2 * C_Fa * a₀ ^ 8 * δ * P₀ ^ 2 := by
        calc _ ≤ (2 * a₀) * (C_Fa * a₀ ^ 7 * δ * P₀ ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 2 * C_Fa * a₀ ^ 8 * δ * P₀ ^ 2 := by ring
      have hCδP : 0 ≤ C_Fa * δ * P₀ ^ 2 := by positivity
      have q2 : |-(2 * (as - a₀))| * (C_Fa * P₀ ^ 2) ≤ 6 * C_Fa * a₀ ^ 8 * δ * P₀ ^ 2 := by
        calc _ ≤ (6 * δ) * (C_Fa * P₀ ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = 6 * C_Fa * δ * P₀ ^ 2 := by ring
          _ ≤ 6 * C_Fa * a₀ ^ 8 * δ * P₀ ^ 2 := by nlinarith only [ha8, hCδP]
      have q3 : |-(2 * (μs - μ₀))| * (C_Fa * a₀ * P₀ ^ 2) ≤ 10 * C_Fa * a₀ ^ 8 * δ * P₀ ^ 2 := by
        calc _ ≤ (10 * δ) * (C_Fa * a₀ * P₀ ^ 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = 10 * C_Fa * a₀ * δ * P₀ ^ 2 := by ring
          _ ≤ 10 * C_Fa * a₀ ^ 8 * δ * P₀ ^ 2 := by nlinarith only [ha18, hCδP]
      have q4 : |-(2 * μ₀)| * (C_Fa * a₀ * δ * P₀ ^ 2) ≤ 2 * C_Fa * a₀ ^ 8 * δ * P₀ ^ 2 := by
        calc _ ≤ 2 * (C_Fa * a₀ * δ * P₀ ^ 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
          _ ≤ 2 * C_Fa * a₀ ^ 8 * δ * P₀ ^ 2 := by nlinarith only [ha18, hCδP]
      have q5 : |as - a₀| * (C_Fa * a₀ ^ 8 * P₀ ^ 2) ≤ 3 * C_Fa * a₀ ^ 8 * δ * P₀ ^ 2 := by
        calc _ ≤ (3 * δ) * (C_Fa * a₀ ^ 8 * P₀ ^ 2) := mul_le_mul_of_nonneg_right hda_abs (by positivity)
          _ = 3 * C_Fa * a₀ ^ 8 * δ * P₀ ^ 2 := by ring
      have q6 : |μs - μ₀| * (C_Fa * P₀ ^ 2) ≤ 5 * C_Fa * a₀ ^ 8 * δ * P₀ ^ 2 := by
        calc _ ≤ (5 * δ) * (C_Fa * P₀ ^ 2) := mul_le_mul_of_nonneg_right hμ_sub (by positivity)
          _ = 5 * C_Fa * δ * P₀ ^ 2 := by ring
          _ ≤ 5 * C_Fa * a₀ ^ 8 * δ * P₀ ^ 2 := by nlinarith only [ha8, hCδP]
      linarith only [q1, q2, q3, q4, q5, q6]
    refine htot.trans ?_
    have h28 : 28 * C_Fa ≤ K_tot := by
      dsimp only [K_tot]
      have hc1 : 0 ≤ C_R * (90 + N_y0 + 30 * C_gw + 1) := by positivity
      have hc2 : 0 ≤ C_cen * (2 : ℝ) ^ n_cen * C_Fa := by positivity
      linarith only [hC_Fa1, hc1, hc2, hCpin0]
    have hle := hNtr_ge 8 (by dsimp only [deg_tot]; omega)
    have ha8δP : 0 ≤ a₀ ^ 8 * (δ * P₀ ^ 2) := by positivity
    calc 28 * C_Fa * a₀ ^ 8 * δ * P₀ ^ 2
        ≤ (K_tot * a₀ ^ 8) * (δ * P₀ ^ 2) := by nlinarith only [h28, ha8δP]
      _ ≤ Ntr.eval a₀ * (δ * P₀ ^ 2) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = Ntr.eval a₀ * δ * P₀ ^ 2 := by ring
  -- Algebraic operator identity for `(as) • (Fs - F0) - Ss.artOp (Fs - F0)`
  let gP : H2Space as := toX2 as gPu gPv
  have hlin_F0_tr :
      MemLp (fun x => (linOpPtU ν β₀ (refFaU ν β₀) (refFaV ν β₀) x : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun x => (linOpPtV ν β₀ (refFaU ν β₀) (refFaV ν β₀) x : ℂ)) 2 (ouMeasure as) ∧
      toX2 as (linOpPtU ν β₀ (refFaU ν β₀) (refFaV ν β₀))
        (linOpPtV ν β₀ (refFaU ν β₀) (refFaV ν β₀)) =
      ((2 * a₀ : ℝ) : ℂ) • F0 + ((2 * μ₀ : ℝ) : ℂ) • FimiTwo.refF0At ν β₀ as := by
    have hm_F0u_0 : MemLp (fun x => (refFaU ν β₀ x : ℂ)) 2 (ouMeasure a₀) :=
      (hMemAll β₀ β₀ hβ₀ hβ₀ bmem).1
    have hm_F0v_0 : MemLp (fun x => (refFaV ν β₀ x : ℂ)) 2 (ouMeasure a₀) :=
      (hMemAll β₀ β₀ hβ₀ hβ₀ bmem).2.1
    have hm_f0_0 : MemLp (fun x => (Dyn.profF ν β₀ x : ℂ)) 2 (ouMeasure a₀) :=
      (hf0m β₀ bf0m a₀ ha₀0).1
    have hm_wu0 : MemLp (fun x => ((2 * a₀ * refFaU ν β₀ x + 2 * μ₀ * Dyn.profF ν β₀ x : ℝ) : ℂ)) 2 (ouMeasure a₀) := by
      convert (hm_F0u_0.const_smul ((2 * a₀ : ℝ) : ℂ)).add (hm_f0_0.const_smul ((2 * μ₀ : ℝ) : ℂ)) using 1
      ext x; simp
    have hm_wv0 : MemLp (fun x => ((2 * a₀ * refFaV ν β₀ x : ℝ) : ℂ)) 2 (ouMeasure a₀) := by
      convert hm_F0v_0.const_smul ((2 * a₀ : ℝ) : ℂ) using 1; ext x; simp
    have hrc_F0_0 : toX2 a₀ (refFaU ν β₀) (refFaV ν β₀) = refColAt ν β₀ a₀ := by
      refine Prod.ext (congrArg (R10.toLpOU a₀) (funext fun x => ?_))
        (congrArg (R10.toLpOU a₀) (funext fun x => ?_))
      · unfold refFaU; push_cast; ring
      · unfold refFaV; push_cast; ring
    have hdom_F0_0' : toX2 a₀ (refFaU ν β₀) (refFaV ν β₀) ∈ (ouDomain D₀.ha).prod (ouDomain D₀.ha) := by
      rw [hrc_F0_0]; exact hdom_F0_0
    have heq0 : D₀.linOp ⟨toX2 a₀ (refFaU ν β₀) (refFaV ν β₀), hdom_F0_0'⟩ =
        toX2 a₀ (fun x => 2 * a₀ * refFaU ν β₀ x + 2 * μ₀ * Dyn.profF ν β₀ x)
          (fun x => 2 * a₀ * refFaV ν β₀ x) := by
      have hsub : (⟨toX2 a₀ (refFaU ν β₀) (refFaV ν β₀), hdom_F0_0'⟩ :
          (ouDomain D₀.ha).prod (ouDomain D₀.ha)) = ⟨refColAt ν β₀ a₀, hdom_F0_0⟩ := Subtype.ext hrc_F0_0
      rw [hsub, hlin_F0_0, ← hrc_F0_0]
      have hz0 : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a₀) := by
        convert (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure a₀)) using 1
      have h1 := toX2_add_smul (a := a₀) (2 * a₀) (2 * μ₀) hm_F0u_0 hm_F0v_0 hm_f0_0 hz0
      have hz : toX2 a₀ (Dyn.profF ν β₀) (fun _ => 0) = FimiTwo.refF0At ν β₀ a₀ := by
        refine Prod.ext rfl (Lp.ext ?_)
        dsimp only [toX2, FimiTwo.refF0At]
        filter_upwards [R10.toLpOU_coeFn_of_memLp hz0,
          Lp.coeFn_zero ℂ 2 (ouMeasure a₀)] with x q1 q2; rw [q1, q2]; rfl
      rw [hz] at h1
      have ev : (fun x => 2 * a₀ * refFaV ν β₀ x + 2 * μ₀ * (0 : ℝ)) = fun x => 2 * a₀ * refFaV ν β₀ x :=
        funext fun _ => by ring
      rw [ev] at h1; exact h1.symm
    obtain ⟨m1, m2, htrans⟩ := linOpPt_toX2_eq_of_linOp (D₀ := D₀) ha0_le_as hcnU hcnV hm_wu0 hm_wv0 hdom_F0_0' heq0
    refine ⟨m1, m2, htrans.trans ?_⟩
    have h2 := toX2_add_smul (a := as) (2 * a₀) (2 * μ₀) hm_F0u hm_F0v hm_f0 hm_zero
    have hz : toX2 as (Dyn.profF ν β₀) (fun _ => 0) = FimiTwo.refF0At ν β₀ as := by
      refine Prod.ext rfl (Lp.ext ?_)
      dsimp only [toX2, FimiTwo.refF0At]
      filter_upwards [R10.toLpOU_coeFn_of_memLp hm_zero, Lp.coeFn_zero ℂ 2 (ouMeasure as)] with x q1 q2
      rw [q1, q2]; rfl
    rw [hz] at h2
    have ev : (fun x => 2 * a₀ * refFaV ν β₀ x + 2 * μ₀ * (0 : ℝ)) = fun x => 2 * a₀ * refFaV ν β₀ x :=
      funext fun _ => by ring
    rw [ev] at h2; exact h2
  obtain ⟨hdom_F0', hdiff_F0, _, _⟩ := linOp_diff_classical Ds hcnU hcnV hlin_F0_tr.1 hlin_F0_tr.2.1
    hm_dilU hm_dilV hm_hB0
  rw [hlin_F0_tr.2.2] at hdiff_F0
  have hF_op_eq : (as : ℂ) • (Fs - F0) - Ss.artOp ⟨Fs - F0, hdom_diff⟩ =
      gP + R10.burnSource ν Ds.prof (-hB0) +
        ∑ i ∈ centralModes, Ss.psi i (Fs - F0) • (((Ss.eig i + as : ℝ) : ℂ) • (Ss.phi i : H2Space as)) := by
    rw [artOp_eq_linOp_sub_central Ss ⟨Fs - F0, hdom_diff⟩]
    have hlin_sub : Ds.linOp ⟨Fs - F0, hdom_diff⟩ = Ds.linOp ⟨Fs, hdom_Fs⟩ - Ds.linOp ⟨F0, hdom_F0'⟩ := by
      have e : (⟨Fs - F0, hdom_diff⟩ : (ouDomain Ds.ha).prod (ouDomain Ds.ha)) =
          ⟨Fs, hdom_Fs⟩ - ⟨F0, hdom_F0'⟩ := rfl
      rw [e, map_sub]
    rw [hlin_sub, hlin_Fs]
    have hDs_F0 : Ds.linOp ⟨F0, hdom_F0'⟩ =
        ((2 * a₀ : ℝ) : ℂ) • F0 + ((2 * μ₀ : ℝ) : ℂ) • FimiTwo.refF0At ν β₀ as -
          (toX2 as (fun x => -(as - a₀) * dilOp (refFaU ν β₀) x - (μs - μ₀) * refFaU ν β₀ x)
            (fun x => -(as - a₀) * dilOp (refFaV ν β₀) x) + R10.burnSource ν Ds.prof hB0) :=
      eq_sub_of_add_eq (by rw [← hdiff_F0]; abel)
    rw [hDs_F0, map_neg]
    suffices hgP_eq :
        (as : ℂ) • (Fs - F0) - (((2 * as : ℝ) : ℂ) • Fs + ((2 * μs : ℝ) : ℂ) • FimiTwo.refF0At ν β as) +
          (((2 * a₀ : ℝ) : ℂ) • F0 + ((2 * μ₀ : ℝ) : ℂ) • FimiTwo.refF0At ν β₀ as) -
          toX2 as (fun x => -(as - a₀) * dilOp (refFaU ν β₀) x - (μs - μ₀) * refFaU ν β₀ x)
            (fun x => -(as - a₀) * dilOp (refFaV ν β₀) x) = gP by
      rw [← hgP_eq]; abel
    have hrc_Fs : toX2 as (refFaU ν β) (refFaV ν β) = Fs := by
      refine Prod.ext (congrArg (R10.toLpOU as) (funext fun x => ?_))
        (congrArg (R10.toLpOU as) (funext fun x => ?_))
      · unfold refFaU; push_cast; ring
      · unfold refFaV; push_cast; ring
    have hF0_eq_s : toX2 as (Dyn.profF ν β) (fun _ => 0) = FimiTwo.refF0At ν β as := by
      refine Prod.ext rfl (Lp.ext ?_)
      dsimp only [toX2, FimiTwo.refF0At]
      filter_upwards [R10.toLpOU_coeFn_of_memLp hm_zero, Lp.coeFn_zero ℂ 2 (ouMeasure as)] with x q1 q2
      rw [q1, q2]; rfl
    have hF0_eq_0 : toX2 as (Dyn.profF ν β₀) (fun _ => 0) = FimiTwo.refF0At ν β₀ as := by
      refine Prod.ext rfl (Lp.ext ?_)
      dsimp only [toX2, FimiTwo.refF0At]
      filter_upwards [R10.toLpOU_coeFn_of_memLp hm_zero, Lp.coeFn_zero ℂ 2 (ouMeasure as)] with x q1 q2
      rw [q1, q2]; rfl
    have hFad_eq : Fs - F0 = toX2 as (fun x => refFaU ν β x - refFaU ν β₀ x) (fun x => refFaV ν β x - refFaV ν β₀ x) := by
      have h := toX2_add_smul (a := as) 1 (-1) hm_Fsu hm_Fsv hm_F0u hm_F0v
      have e1 : (fun x => 1 * refFaU ν β x + -1 * refFaU ν β₀ x) = fun x => refFaU ν β x - refFaU ν β₀ x := funext fun _ => by ring
      have e2 : (fun x => 1 * refFaV ν β x + -1 * refFaV ν β₀ x) = fun x => refFaV ν β x - refFaV ν β₀ x := funext fun _ => by ring
      rw [e1, e2, hrc_Fs] at h; rw [h]; simp only [Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_one_smul, sub_eq_add_neg]; rfl
    have hfd_eq : FimiTwo.refF0At ν β as - FimiTwo.refF0At ν β₀ as =
        toX2 as (fun x => Dyn.profF ν β x - Dyn.profF ν β₀ x) (fun _ => 0) := by
      have h := toX2_add_smul (a := as) 1 (-1) hm_fs hm_zero hm_f0 hm_zero
      have e1 : (fun x => 1 * Dyn.profF ν β x + -1 * Dyn.profF ν β₀ x) = fun x => Dyn.profF ν β x - Dyn.profF ν β₀ x := funext fun _ => by ring
      have e2 : (fun _ : ℝ => 1 * (0 : ℝ) + -1 * (0 : ℝ)) = fun _ => 0 := funext fun _ => by ring
      rw [e1, e2, hF0_eq_s, hF0_eq_0] at h; rw [h]; simp [sub_eq_add_neg]
    have hd_split : toX2 as (fun x => -(as - a₀) * dilOp (refFaU ν β₀) x - (μs - μ₀) * refFaU ν β₀ x)
        (fun x => -(as - a₀) * dilOp (refFaV ν β₀) x) =
        ((-(as - a₀) : ℝ) : ℂ) • toX2 as (dilOp (refFaU ν β₀)) (dilOp (refFaV ν β₀)) +
        ((-(μs - μ₀) : ℝ) : ℂ) • toX2 as (refFaU ν β₀) (fun _ => 0) := by
      have h := toX2_add_smul (a := as) (-(as - a₀)) (-(μs - μ₀)) hm_dilU hm_dilV hm_F0u hm_zero
      have e1 : (fun x => -(as - a₀) * dilOp (refFaU ν β₀) x + -(μs - μ₀) * refFaU ν β₀ x) =
          fun x => -(as - a₀) * dilOp (refFaU ν β₀) x - (μs - μ₀) * refFaU ν β₀ x := funext fun _ => by ring
      have e2 : (fun x => -(as - a₀) * dilOp (refFaV ν β₀) x + -(μs - μ₀) * (0 : ℝ)) =
          fun x => -(as - a₀) * dilOp (refFaV ν β₀) x := funext fun _ => by ring
      rw [e1, e2] at h; exact h
    have hsmX : ∀ (c : ℝ) {u v : ℝ → ℝ}, MemLp (fun x => (u x : ℂ)) 2 (ouMeasure as) →
        MemLp (fun x => (v x : ℂ)) 2 (ouMeasure as) →
        toX2 as (fun x => c * u x) (fun x => c * v x) = (c : ℂ) • toX2 as u v := fun c u v hmu hmv => by
      have h := toX2_add_smul (a := as) c 0 hmu hmv hm_zero hm_zero
      have e1 : (fun x => c * u x + 0 * (0 : ℝ)) = fun x => c * u x := funext fun _ => by ring
      have e2 : (fun x => c * v x + 0 * (0 : ℝ)) = fun x => c * v x := funext fun _ => by ring
      rw [e1, e2, Complex.ofReal_zero, zero_smul, add_zero] at h; exact h
    have hgP_decomp : gP =
        ((-as : ℝ) : ℂ) • (Fs - F0) + ((-(2 * (as - a₀)) : ℝ) : ℂ) • F0 +
        ((-(2 * (μs - μ₀)) : ℝ) : ℂ) • FimiTwo.refF0At ν β as +
        ((-(2 * μ₀) : ℝ) : ℂ) • (FimiTwo.refF0At ν β as - FimiTwo.refF0At ν β₀ as) +
        ((as - a₀ : ℝ) : ℂ) • toX2 as (dilOp (refFaU ν β₀)) (dilOp (refFaV ν β₀)) +
        ((μs - μ₀ : ℝ) : ℂ) • toX2 as (refFaU ν β₀) (fun _ => 0) := by
      have a12 := toX2_add_smul (a := as) 1 1 t1.1 t1.2.1 t2.1 t2.2.1
      have a123 := toX2_add_smul (a := as) 1 1 hm12u hm12v t3.1 t3.2.1
      have a1234 := toX2_add_smul (a := as) 1 1 hm123u hm123v t4.1 t4.2.1
      have a12345 := toX2_add_smul (a := as) 1 1 hm1234u hm1234v t5.1 t5.2.1
      have aAll := toX2_add_smul (a := as) 1 1 hm12345u hm12345v t6.1 t6.2.1
      simp only [one_mul, Complex.ofReal_one, one_smul] at a12 a123 a1234 a12345 aAll
      change gP = _ + _ at aAll
      rw [aAll, a12345, a1234, a123, a12,
        hsmX (-as) hm_Fadu hm_Fadv, hsmX (-(2 * (as - a₀))) hm_F0u hm_F0v,
        hsmX (-(2 * (μs - μ₀))) hm_fs hm_zero, hsmX (-(2 * μ₀)) hm_fd hm_zero,
        hsmX (as - a₀) hm_dilU hm_dilV, hsmX (μs - μ₀) hm_F0u hm_zero,
        ← hFad_eq, hF0_eq_s, ← hfd_eq]
    rw [hd_split, hgP_decomp]
    push_cast; module
  -- Central projection bound `‖Ss.psi i (Fs - F0)‖ ≤ Ntr.eval a₀ * δ * P₀`
  have hθ_bd : ∀ i ∈ centralModes, ‖Ss.psi i (Fs - F0)‖ ≤ Ntr.eval a₀ * δ * P₀ := by
    intro i hi
    obtain ⟨_, _, hcbW, hcbA, _⟩ := hCen β hβ (bcen.trans hβ0s) (C_cen * as ^ n_cen) rfl
    have hpsi_le : ‖Ss.psi i‖ ≤ C_cen * as ^ n_cen := by
      simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hcbW.psi_le
      · exact hcbA.psi_le
    refine ((Ss.psi i).le_opNorm _).trans ?_
    have has_n : as ^ n_cen ≤ (2 : ℝ) ^ n_cen * a₀ ^ n_cen := by
      calc as ^ n_cen ≤ (2 * a₀) ^ n_cen := pow_le_pow_left₀ has0.le has_le_2a0 n_cen
        _ = (2 : ℝ) ^ n_cen * a₀ ^ n_cen := mul_pow 2 a₀ n_cen
    have hcoef : C_cen * (2 : ℝ) ^ n_cen * C_Fa * a₀ ^ (n_cen + 7) ≤ Ntr.eval a₀ := by
      have h1 : C_cen * (2 : ℝ) ^ n_cen * C_Fa ≤ K_tot := by
        dsimp only [K_tot]
        have hc1 : 0 ≤ C_R * (90 + N_y0 + 30 * C_gw + 1) := by positivity
        have hc2 : 0 ≤ C_cen * (2 : ℝ) ^ n_cen * C_Fa := by positivity
        linarith only [hC_Fa1, hc1, hc2, hCpin0]
      calc C_cen * (2 : ℝ) ^ n_cen * C_Fa * a₀ ^ (n_cen + 7)
          ≤ K_tot * a₀ ^ (n_cen + 7) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ Ntr.eval a₀ := hNtr_ge (n_cen + 7) (by dsimp only [deg_tot]; omega)
    calc ‖Ss.psi i‖ * ‖Fs - F0‖
        ≤ (C_cen * ((2 : ℝ) ^ n_cen * a₀ ^ n_cen)) * (C_Fa * a₀ ^ 7 * δ * P₀) :=
          mul_le_mul (hpsi_le.trans (mul_le_mul_of_nonneg_left has_n (by linarith only [hC_cen1]))) hn_Fad
            (norm_nonneg _) (by positivity)
      _ = (C_cen * (2 : ℝ) ^ n_cen * C_Fa * a₀ ^ (n_cen + 7)) * (δ * P₀) := by rw [pow_add]; ring
      _ ≤ Ntr.eval a₀ * (δ * P₀) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = Ntr.eval a₀ * δ * P₀ := by ring
  -- Pin bound `‖-(Ps * Ss.ellCLM (Fs - F0))‖ ≤ Ntr.eval a₀ * δ * P₀ ^ 2`
  have hpin_bd : ‖-((Ps : ℂ) * Ss.ellCLM (Fs - F0))‖ ≤ Ntr.eval a₀ * δ * P₀ ^ 2 := by
    have hden_ne : ∀ r, βhc ≤ r → R10.pinNormDenom wPin (refP ν r) (profW' ν r) ≠ 0 := fun r hr => by
      have h1 := (hhc r hr ν hνI).2.2.2.2.1
      have e : R10.pinNormDenom wPin (refP ν r) (profW' ν r) =
          R10.pinNormDenom wPin (Pstar (mZero canonK canonK' r ν).2.2.2.1)
            (asmW' canonK canonK' r ν (mZero canonK canonK' r ν)) := by
        unfold R10.pinNormDenom pinRaw; congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hx0 : 0 ≤ x := le_of_lt hx
        show wPin (innerC0 + refP ν r * (x - 1)) * (-(x * profW' ν r x) - 2) = _
        unfold profW'; simp only [hx0, ↓reduceIte]; rfl
      rw [e]; unfold R10.pinNormDenom; linarith only [(abs_le.mp h1).1]
    have hell_Fs : Ss.ellCLM Fs = 1 := by
      have hrc : Fs = toX2 as (refFaU ν β) (refFaV ν β) := by
        refine (Prod.ext (congrArg (R10.toLpOU as) (funext fun x => ?_))
          (congrArg (R10.toLpOU as) (funext fun x => ?_))).symm
        · unfold refFaU; push_cast; ring
        · unfold refFaV; push_cast; ring
      rw [hrc, ellCLM_toX2_eq_pinFnAt Ss hm_Fsv, pinFnAt_refFa_eq_one_of_ne_zero (hden_ne β (bhc.trans hβ0s)),
        Complex.ofReal_one]
    have hell_F0 : Ss.ellCLM F0 = (pinFnAt wPin ν β (refFaU ν β₀) (refFaV ν β₀) : ℂ) :=
      ellCLM_toX2_eq_pinFnAt Ss hm_F0v
    have hpin0 : pinFnAt wPin ν β₀ (refFaU ν β₀) (refFaV ν β₀) = 1 :=
      pinFnAt_refFa_eq_one_of_ne_zero (hden_ne β₀ bhc)
    have hrew : -((Ps : ℂ) * Ss.ellCLM (Fs - F0)) =
        ((Ps * pinFnAt wPin ν β (refFaU ν β₀) (refFaV ν β₀) -
            P₀ * pinFnAt wPin ν β₀ (refFaU ν β₀) (refFaV ν β₀) - (Ps - P₀) : ℝ) : ℂ) := by
      rw [map_sub, hell_Fs, hell_F0, hpin0]; push_cast; ring
    rw [hrew, Complex.norm_real, Real.norm_eq_abs]
    have hpin_r : ∀ r ∈ Icc β₀ β, ∀ x, |innerC0 + refP ν r * (x - 1)| ≤ 1 → |refFaV ν β₀ x| ≤ 120 * P₀ := by
      intro r hr x hx
      have hPr_ge : P₀ ≤ refP ν r := (hsc0s.2.1.2.2.2.2.2.2 r hr).2.2.1
      have hx3 : x ∈ Icc (0 : ℝ) 3 := (pin_point_near_bounds hP₀8 hPr_ge hx).1
      have h1 := hF0v_poly x hx3.1; rw [pow_one] at h1
      nlinarith only [h1, hx3.2, hP₀0]
    have hdiff := hPinDiff ν hνI β₀ β bpin hβ0s (refFaU ν β₀) (refFaV ν β₀) (hcv0.mono fun _ hx => hx.1) (120 * P₀)
      (by positivity) hpin_r
    have habs : |Ps * pinFnAt wPin ν β (refFaU ν β₀) (refFaV ν β₀) -
        P₀ * pinFnAt wPin ν β₀ (refFaU ν β₀) (refFaV ν β₀) - (Ps - P₀)| ≤
        (120 * C_pin + 6) * P₀ * δ := by
      have := abs_sub (Ps * pinFnAt wPin ν β (refFaU ν β₀) (refFaV ν β₀) -
        P₀ * pinFnAt wPin ν β₀ (refFaU ν β₀) (refFaV ν β₀)) (Ps - P₀)
      linarith only [this, hdiff, hP_sub]
    refine habs.trans ?_
    have hcoef : 120 * C_pin + 6 ≤ Ntr.eval a₀ := by
      have h1 : 120 * C_pin + 6 ≤ K_tot := by
        dsimp only [K_tot]
        have hc1 : 0 ≤ C_R * (90 + N_y0 + 30 * C_gw + 1) := by positivity
        have hc2 : 0 ≤ C_cen * (2 : ℝ) ^ n_cen * C_Fa := by positivity
        linarith only [hC_Fa1, hc1, hc2, hCpin0]
      have hle := hNtr_ge 0 (Nat.zero_le _); rw [pow_zero, mul_one] at hle
      exact h1.trans hle
    have hPP2 : P₀ ≤ P₀ ^ 2 := by nlinarith only [hP₀1]
    calc (120 * C_pin + 6) * P₀ * δ ≤ Ntr.eval a₀ * P₀ * δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hP₀0.le) hδ0
      _ ≤ Ntr.eval a₀ * P₀ ^ 2 * δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPP2 (Ntr.eval_pos ha₀0.le).le) hδ0
      _ = Ntr.eval a₀ * δ * P₀ ^ 2 := by ring
  refine ⟨hdom_diff, gP, gPu, gPv, -hB0, fun i => Ss.psi i (Fs - F0),
    hF_op_eq, hgPu_meas, hgPv_meas, sAll.1,
    R10.toLpOU_coeFn_of_memLp hm_gPu, R10.toLpOU_coeFn_of_memLp hm_gPv,
    hgP_prep_bd, hB0_norm, hθ_bd, hpin_bd⟩

/-! ### Section 4: Nearby regime for column `(fast r₁)` (`r₁ = (phif - k_f Fs, k_f)`) -/

set_option maxHeartbeats 2800000 in
/-- **Nearby regime (`as - a₀ ≤ 1`) for column `(fast r₁)`** of `ct17_transfer_diff`:
with threshold `K_fast > 0` depending ONLY on `(Φ, Htarget)` (NOT on `C`, `Np`, `ch`, `Cf`, `cf`, `ηh`). -/
theorem ct17_transfer_near_fast {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (Htarget : ℝ) (hHt : 0 ≤ Htarget) :
    ∃ K_fast : ℝ, 4000 ≤ K_fast ∧
      ∀ C : CutsData, C.H ≤ Htarget → 2 * K_fast + 2 ≤ C.Kout →
        ∃ (Ntr : PosPoly) (βtr : ℝ), Φ.β₁ ≤ βtr ∧
          ∀ (β₀ β : ℝ) (hβ₀ : Φ.β₁ ≤ β₀) (hβ : Φ.β₁ ≤ β), βtr ≤ β₀ → β₀ ≤ β →
            refA ν β - refA ν β₀ ≤ 1 →
            let a₀ := refA ν β₀
            let P₀ := refP ν β₀
            let as := refA ν β
            let Ps := refP ν β
            let S₀ := Φ.PF.five β₀ hβ₀
            let Ds := Φ.PF.coupled β hβ
            let Ss := Φ.PF.five β hβ
            let δ := Real.log (β / β₀)
            let Fs : H2Space as := refColAt ν β as
            let phif : H2Space as := toX2 as (S₀.phiU .fast) (S₀.phiV .fast)
            let kf := S₀.kMode .fast
            ∃ hdom : phif ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha),
              ∃ (gP : H2Space as) (gPu gPv : ℝ → ℝ) (hB : HSpace as) (θ : ModeIdx → ℂ),
                (S₀.eig .fast : ℂ) • phif - Ss.artOp ⟨phif, hdom⟩ =
                  gP + R10.burnSource ν Ds.prof hB +
                    ∑ i ∈ centralModes, θ i • (((Ss.eig i + as : ℝ) : ℂ) • (Ss.phi i : H2Space as)) ∧
                Measurable gPu ∧ Measurable gPv ∧
                IsPrepFinite Ps C.Jsp C.Kout gPu gPv ∧
                (gP.1 : ℝ → ℂ) =ᵐ[ouMeasure as] (fun x => (gPu x : ℂ)) ∧
                (gP.2 : ℝ → ℂ) =ᵐ[ouMeasure as] (fun x => (gPv x : ℂ)) ∧
                prepFnNorm as Ps C.H C.Jsp C.Kout gPu gPv ≤ Ntr.eval a₀ * δ * P₀ ^ 2 ∧
                ‖hB‖ ≤ Ntr.eval a₀ * δ * P₀ *
                  Real.exp ((PosPoly.const 2000 (by norm_num)).eval a₀ * Ps * δ) ∧
                (∀ i ∈ centralModes, ‖θ i‖ ≤ Ntr.eval a₀ * δ) ∧
                ‖(S₀.eig .fast : ℂ) * (kf : ℂ) - (Ps : ℂ) * Ss.ellCLM (phif - (kf : ℂ) • Fs)‖ ≤
                  Ntr.eval a₀ * δ * P₀ ^ 2 := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩
  obtain ⟨Ω₁, hFastEig⟩ := Φ.isNamed.named.fast
  have hΩ₁ : 0 < Ω₁ := hFastEig.pos
  let cL : ℝ := min (Ω₁ / 2) 1
  let CΛ : ℝ := max (2 * Ω₁) 100
  have hcL0 : 0 < cL := lt_min (by positivity) one_pos
  have hcL1 : cL ≤ 1 := min_le_right _ _
  have hCΛ : 100 ≤ CΛ := le_max_right _ _
  obtain ⟨Cf_b, hCf_b1, hFb_all⟩ := fastcol_bounds_family hcL0 hcL1 hCΛ
  obtain ⟨K_fb, _, hFb_H⟩ := hFb_all Htarget hHt
  obtain ⟨Cf_n, hCf_n1, hFn_all⟩ := fastcol_norms_family hcL0 hcL1 hCΛ
    Φ.hwPin.1.continuous Φ.hwPin.2.1 Φ.hwPin.2.2
  obtain ⟨K_fn, _, hFn_H⟩ := hFn_all Htarget 2 0 hHt le_rfl le_rfl
  let K_fast : ℝ := max 4000 (max K_fb K_fn)
  have hKfast_ge : 4000 ≤ K_fast := le_max_left _ _
  refine ⟨K_fast, hKfast_ge, fun C hCH hKout_ge => ?_⟩
  obtain ⟨β_fb, hFb⟩ := hFb_H K_fast ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨β_fn, hFn⟩ := hFn_H K_fast ((le_max_right _ _).trans (le_max_right _ _))
  have hev_lo : ∀ᶠ β in atTop, cL < Φ.lam .fast β / refP ν β ^ 2 :=
    hFastEig.asymp.eventually (Ioi_mem_nhds (lt_of_le_of_lt (min_le_left _ _) (by linarith only [hΩ₁])))
  have hev_hi : ∀ᶠ β in atTop, Φ.lam .fast β / refP ν β ^ 2 < CΛ :=
    hFastEig.asymp.eventually (Iio_mem_nhds (lt_of_lt_of_le (by linarith only [hΩ₁]) (le_max_left _ _)))
  obtain ⟨β_eig, hEig_bnd⟩ := eventually_atTop.mp (hev_lo.and hev_hi)
  obtain ⟨C_R, βR, hC_R0, -, hRB⟩ := hReact_bound_of_near
  obtain ⟨βE, hEle⟩ := near_E_le canonColdFamily
  obtain ⟨N_ct, βct, _, hCent⟩ := central_proj_transfer_family Φ
  obtain ⟨C_pin, βpin, hCpin0, -, hPinDiff⟩ := pin_diff_transfer_family Φ.hwPin
  obtain ⟨βPsub, -, hPsub⟩ := abs_refP_sub_le
  obtain ⟨βsc, -, hsc⟩ := scale_monotone_and_near
  obtain ⟨βmem, -, hMemAll⟩ := ct17_memLp_domain_final Φ
  obtain ⟨βcl, hclCol⟩ := Φ.isNamed.columns_classical
  obtain ⟨_, -, hHC⟩ := highv4_coefficients_family canonColdFamily
    Φ.hwPin.1.continuous Φ.hwPin.2.1 Φ.hwPin.2.2 (M := 1) one_pos
  obtain ⟨βhc, hhc⟩ := hHC (1 / 2) (by norm_num)
  obtain ⟨βcont, hCont⟩ := near_continuousOn canonColdFamily
  have hKout_nn : 0 ≤ C.Kout := by
    have h1 := C.hKin_gt_prof; have h2 := C.hKout_eq; have h3 := C.hH; have h4 := abs_nonneg innerC0
    linarith only [h1, h2, h3, h4]
  let C4H : ℝ := (4 : ℝ) ^ C.H
  have hC4H1 : 1 ≤ C4H := Real.one_le_rpow (by norm_num) (by linarith only [C.hH])
  let C_gw : ℝ := √(2 * polyGwConst 1 ^ 2)
  have hCgw0 : 0 ≤ C_gw := Real.sqrt_nonneg _
  let K_tot : ℝ := 500 * C4H * (Cf_n + Cf_b + 1) +
      100 * C_R * (3 * Cf_b + 100 + Cf_b * C_gw + 1) +
      100 * C_pin * Cf_b + 100 * Cf_n + 100
  have hKtot : 0 < K_tot := by dsimp only [K_tot]; positivity
  let N_base : PosPoly := (PosPoly.const K_tot hKtot).mul
    ((PosPoly.linear 1 1 one_pos zero_le_one).pow 4)
  let Ntr : PosPoly := N_base.add N_ct
  let B1 : ℝ := max (max (max β_fb β_fn) (max β_eig βR)) (max (max βE βct) (max βpin βPsub))
  let B2 : ℝ := max (max (max βsc βmem) (max βcl βhc)) βcont
  let βtr : ℝ := max (max B1 B2) Φ.β₁
  refine ⟨Ntr, βtr, le_max_right _ _, fun β₀ β hβ₀ hβ hβ₀_ge hβ0s hnear => ?_⟩
  have hB1 : B1 ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ₀_ge
  have hB2 : B2 ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ₀_ge
  have b_fb : β_fb ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB1
  have b_fn : β_fn ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB1
  have b_eig : β_eig ≤ β₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB1
  have bR : βR ≤ β₀ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB1
  have bE : βE ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB1
  have bct : βct ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB1
  have bpin : βpin ≤ β₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB1
  have bPsub : βPsub ≤ β₀ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB1
  have bsc : βsc ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB2
  have bmem : βmem ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB2
  have bcl : βcl ≤ β₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB2
  have bhc : βhc ≤ β₀ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB2
  have bcont : βcont ≤ β₀ := (le_max_right _ _).trans hB2
  set a₀ := refA ν β₀
  set P₀ := refP ν β₀
  set μ₀ := refMu ν β₀
  set as := refA ν β
  set Ps := refP ν β
  set μs := refMu ν β
  set D₀ := Φ.PF.coupled β₀ hβ₀
  set S₀ := Φ.PF.five β₀ hβ₀
  set Ds := Φ.PF.coupled β hβ
  set Ss := Φ.PF.five β hβ
  set δ := Real.log (β / β₀)
  set Fs : H2Space as := refColAt ν β as
  set phif : H2Space as := toX2 as (S₀.phiU .fast) (S₀.phiV .fast)
  set kf := S₀.kMode .fast
  have hsc0s := hsc ν hνI β₀ β bsc hβ0s
  have ha0_le_as : a₀ ≤ as := hsc0s.2.1.2.1
  have hP0_le_Ps : P₀ ≤ Ps := hsc0s.2.1.2.2.1
  have hPs_le_2P0 : Ps ≤ 2 * P₀ := (hsc0s.2.2 hnear).2.1
  have hPs_le_4P0 : Ps ≤ 4 * P₀ := by linarith only [hPs_le_2P0, hsc0s.1.2.1]
  have hda : as - a₀ ≤ 11 / 5 * δ := hsc0s.2.1.2.2.2.1
  have ha₀5 : 50000 ≤ a₀ := hsc0s.1.1
  have ha₀1 : 1 ≤ a₀ := by linarith only [ha₀5]
  have ha₀0 : 0 < a₀ := by linarith only [ha₀5]
  have has0 : 0 < as := by linarith only [hsc0s.1.2.2.2.2.1]
  have has_le_2a0 : as ≤ 2 * a₀ := by linarith only [hnear, ha₀5]
  have hP₀8 : 10 ^ 8 ≤ P₀ := hsc0s.1.2.1
  have hP₀1 : 1 ≤ P₀ := by linarith only [hP₀8]
  have hP₀0 : 0 < P₀ := by linarith only [hP₀8]
  have hPs8 : 10 ^ 8 ≤ Ps := hsc0s.1.2.2.2.2.2.1
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hδ0 : 0 ≤ δ := hsc0s.2.1.1
  have hda_abs : |as - a₀| ≤ 3 * δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr ha0_le_as)]; linarith only [hda, hδ0]
  have hμ_sub : |μs - μ₀| ≤ 5 * δ := hsc0s.2.1.2.2.2.2.1
  have hP_sub : |Ps - P₀| ≤ 6 * P₀ * δ := hPsub ν hνI β₀ β bPsub hβ0s hnear
  have hcut_f0 : 0 ≤ cutPoint K_fast P₀ := (cutPoint_pos_of_large (by linarith only [hKfast_ge]) hP₀8).le
  have hcut_le : cutPoint K_fast P₀ ≤ cutPoint C.Kout Ps :=
    cutPoint_mono_of_near hP₀8 hP0_le_Ps hPs_le_2P0 (by linarith only [hKfast_ge]) hKout_ge
  have hcut_s : -1 ≤ cutPoint C.Kout Ps := by
    have := cutPoint_pos_of_large hKout_nn hPs8; linarith only [this]
  have hNtr_ge : ∀ k : ℕ, k ≤ 4 → K_tot * a₀ ^ k ≤ Ntr.eval a₀ := fun k hk => by
    have h1 : a₀ ^ k ≤ (1 + a₀) ^ 4 :=
      (pow_le_pow_right₀ ha₀1 hk).trans (pow_le_pow_left₀ ha₀0.le (by linarith only [ha₀0]) 4)
    have hnb : K_tot * a₀ ^ k ≤ N_base.eval a₀ := by
      dsimp only [N_base]
      rw [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_linear]
      exact (mul_le_mul_of_nonneg_left h1 hKtot.le).trans_eq (by ring)
    have : Ntr.eval a₀ = N_base.eval a₀ + N_ct.eval a₀ := PosPoly.eval_add _ _ _
    linarith only [this, hnb, N_ct.eval_nonneg ha₀0.le]
  -- Fast eigenvalue bounds `cL * P₀^2 ≤ S₀.eig .fast ≤ CΛ * P₀^2`
  have hlam_eq : S₀.eig .fast = Φ.lam .fast β₀ := Φ.isNamed.eig_eq β₀ hβ₀ .fast
  have hlam_lo : cL * P₀ ^ 2 ≤ S₀.eig .fast := by
    rw [hlam_eq]; exact ((lt_div_iff₀ (sq_pos_of_pos hP₀0)).mp (hEig_bnd β₀ b_eig).1).le
  have hlam_hi : S₀.eig .fast ≤ CΛ * P₀ ^ 2 := by
    rw [hlam_eq]; exact ((div_lt_iff₀ (sq_pos_of_pos hP₀0)).mp (hEig_bnd β₀ b_eig).2).le
  have hlam_pos : 0 < S₀.eig .fast := lt_of_lt_of_le (by positivity) hlam_lo
  -- Fast norm bounds `‖(S₀.phi .fast).1‖ ≤ 1`, `‖(S₀.phi .fast).2‖ ≤ 1`
  have hnorm_f : ‖(S₀.phi .fast : H2Space a₀)‖ = 1 := S₀.hnorm_fast
  have hn1 : ‖(S₀.phi .fast : H2Space a₀).1‖ ≤ 1 := by
    rw [Prod.norm_def] at hnorm_f; exact (le_max_left _ _).trans hnorm_f.le
  have hn2 : ‖(S₀.phi .fast : H2Space a₀).2‖ ≤ 1 := by
    rw [Prod.norm_def] at hnorm_f; exact (le_max_right _ _).trans hnorm_f.le
  obtain ⟨hf_pt, _, _, hf_tail, _, _⟩ := hFb β₀ b_fb ν Φ.hν1 Φ.hν2 D₀ (S₀.phi .fast) (S₀.eig .fast)
    (S₀.hphi_eig .fast) hlam_lo hlam_hi hn1 hn2 P₀ _ _ _ _ rfl rfl rfl rfl rfl
  let Du : ℝ → ℂ := fun x => -((x : ℂ) * ouRepD D₀.ha (S₀.phi .fast : H2Space a₀).1 x)
  let Dv : ℝ → ℂ := fun x => -((x : ℂ) * ouRepD D₀.ha (S₀.phi .fast : H2Space a₀).2 x)
  obtain ⟨hm_Du, hm_Dv, hPL_D, _, _, hkf_bd⟩ := hFn β₀ b_fn ν Φ.hν1 Φ.hν2 D₀ (S₀.phi .fast) (S₀.eig .fast)
    (S₀.hphi_eig .fast) hlam_lo hlam_hi hn1 hn2 P₀ Du Dv rfl rfl rfl
  obtain ⟨_, _, _, hMemUnst⟩ := hMemAll β₀ β hβ₀ hβ bmem
  obtain ⟨hm_fu, hm_fv, hdom_f⟩ := hMemUnst .fast (by simp [unstableModes])
  obtain ⟨hcnU, hcnV⟩ := hclCol β₀ hβ₀ bcl .fast
  obtain ⟨hdil_eq, hcdilU, hcdilV⟩ := dilOp_phi_eq_ouRepD S₀ .fast
  have hm_dilU0 : MemLp (fun x => (dilOp (S₀.phiU .fast) x : ℂ)) 2 (ouMeasure a₀) := by
    refine (memLp_congr_ae ?_).mpr hm_Du
    filter_upwards [CentralCol.ae_pos_ouMeasure a₀] with x hx; exact (hdil_eq x hx.le).1
  have hm_dilV0 : MemLp (fun x => (dilOp (S₀.phiV .fast) x : ℂ)) 2 (ouMeasure a₀) := by
    refine (memLp_congr_ae ?_).mpr hm_Dv
    filter_upwards [CentralCol.ae_pos_ouMeasure a₀] with x hx; exact (hdil_eq x hx.le).2
  have htoX2_D : toX2 a₀ (dilOp (S₀.phiU .fast)) (dilOp (S₀.phiV .fast)) =
      (R10.toLpOU a₀ Du, R10.toLpOU a₀ Dv) := by
    refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
    · dsimp only [toX2]
      filter_upwards [R10.toLpOU_coeFn_of_memLp hm_dilU0, R10.toLpOU_coeFn_of_memLp hm_Du,
        CentralCol.ae_pos_ouMeasure a₀] with x q1 q2 hx
      rw [q1, q2, (hdil_eq x hx.le).1]
    · dsimp only [toX2]
      filter_upwards [R10.toLpOU_coeFn_of_memLp hm_dilV0, R10.toLpOU_coeFn_of_memLp hm_Dv,
        CentralCol.ae_pos_ouMeasure a₀] with x q1 q2 hx
      rw [q1, q2, (hdil_eq x hx.le).2]
  rw [← htoX2_D] at hPL_D
  have hprep_Df := isPrepFinite_and_prepFnNorm_of_preparedLow (H := C.H) (J := C.Jsp)
    ha₀0 ha0_le_as hP₀1 hP0_le_Ps hPs_le_4P0
    (by linarith only [C.hH]) hCH (by linarith only [C.hJsp]) hcut_f0 hcut_le hcdilU hcdilV
    hm_dilU0 hm_dilV0 hPL_D
  have hm_fu0 : MemLp (fun x => (S₀.phiU .fast x : ℂ)) 2 (ouMeasure a₀) :=
    (hMemAll β₀ β₀ hβ₀ hβ₀ bmem).2.2.2 .fast (by simp [unstableModes]) |>.1
  have hE11_X : √(∫ x in Ioi (0 : ℝ), (S₀.phiU .fast x ^ 2 + (0 : ℝ) ^ 2) * gw as x) ≤ 1 := by
    have hzero : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure as) := by
      simpa only [Complex.ofReal_zero, Pi.zero_def] using (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure as))
    rw [sqrt_int_sq_add_eq hm_fu hzero]
    have hz : R10.toLpOU as (fun _ : ℝ => ((0 : ℝ) : ℂ)) = 0 := by
      refine Lp.ext ?_
      filter_upwards [R10.toLpOU_coeFn_of_memLp hzero, Lp.coeFn_zero ℂ 2 (ouMeasure as)] with x q1 q2
      rw [q1, q2]; rfl
    rw [hz, norm_zero, sq (0 : ℝ), mul_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
    have hle := (norm_toLpOU_mono ha₀0 ha0_le_as hm_fu0).2
    have heq : R10.toLpOU a₀ (fun x => (S₀.phiU .fast x : ℂ)) = (S₀.phi .fast : H2Space a₀).1 :=
      (congrArg Prod.fst (phi_eq_toX2 S₀ .fast)).symm
    rw [heq] at hle
    exact hle.trans hn1
  have hfu_pt : ∀ x ≥ (0 : ℝ), |S₀.phiU .fast x| + |S₀.phiV .fast x| ≤ Cf_b * P₀ * (1 + x) := fun x hx => by
    have h1 := hf_pt x hx
    rw [(ouRep_phi S₀ .fast hx).1, (ouRep_phi S₀ .fast hx).2, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs] at h1
    exact h1
  have hE11_S : ∀ x ∈ Icc (0 : ℝ) 3, |S₀.phiU .fast x| + |(0 : ℝ)| ≤ 4 * Cf_b * P₀ := fun x hx => by
    rw [abs_zero, add_zero]
    have h1 := hfu_pt x hx.1
    have hCP : 0 ≤ Cf_b * P₀ := by positivity
    nlinarith only [h1, abs_nonneg (S₀.phiV .fast x), hx.2, hCP]
  have hE11_T : ∀ x ≥ cutPoint C.Kout Ps, (1 + x) ^ (-C.Jsp) * |S₀.phiU .fast x| ≤ P₀ ^ (-C.H) := by
    intro x hx
    have hx_f : cutPoint K_fast P₀ ≤ x := hcut_le.trans hx
    have hx_nn : 0 ≤ x := hcut_f0.trans hx_f
    have h1 := hf_tail x hx_f
    rw [(ouRep_phi S₀ .fast hx_nn).1, Complex.norm_real, Real.norm_eq_abs] at h1
    have hu_le : |S₀.phiU .fast x| ≤ P₀ ^ (-Htarget) * (1 + x) :=
      le_trans (le_add_of_nonneg_right (norm_nonneg _)) h1
    have hPH : P₀ ^ (-Htarget) ≤ P₀ ^ (-C.H) := Real.rpow_le_rpow_of_exponent_le hP₀1 (by linarith only [hCH])
    have hpow : (1 + x) ^ (-C.Jsp) * (1 + x) ≤ 1 := by
      calc (1 + x) ^ (-C.Jsp) * (1 + x) = (1 + x) ^ (-C.Jsp) * (1 + x) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (1 + x) ^ (-C.Jsp + 1) := (Real.rpow_add (by linarith only [hx_nn]) _ _).symm
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hx_nn]) (by linarith only [C.hJsp])
    calc (1 + x) ^ (-C.Jsp) * |S₀.phiU .fast x|
        ≤ (1 + x) ^ (-C.Jsp) * (P₀ ^ (-C.H) * (1 + x)) :=
          mul_le_mul_of_nonneg_left (hu_le.trans (mul_le_mul_of_nonneg_right hPH (by linarith only [hx_nn])))
            (Real.rpow_nonneg (by linarith only [hx_nn]) _)
      _ = P₀ ^ (-C.H) * ((1 + x) ^ (-C.Jsp) * (1 + x)) := by ring
      _ ≤ P₀ ^ (-C.H) * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = P₀ ^ (-C.H) := mul_one _
  have hprep_E11 := prepFnNorm_and_finite_of_parts (H := C.H) hPs0.le hE11_X hE11_S hE11_T
  let gPu : ℝ → ℝ := fun x => -(as - a₀) * dilOp (S₀.phiU .fast) x + (-(μs - μ₀)) * S₀.phiU .fast x
  let gPv : ℝ → ℝ := fun x => -(as - a₀) * dilOp (S₀.phiV .fast) x + (-(μs - μ₀)) * (0 : ℝ)
  have hm_fu_meas := (measurable_phi S₀ .fast).1
  have hm_fv_meas := (measurable_phi S₀ .fast).2
  have hgPu_meas : Measurable gPu :=
    (measurable_const.mul (measurable_dilOp _)).add (measurable_const.mul hm_fu_meas)
  have hgPv_meas : Measurable gPv :=
    (measurable_const.mul (measurable_dilOp _)).add measurable_const
  have hm_dilUs : MemLp (fun x => (dilOp (S₀.phiU .fast) x : ℂ)) 2 (ouMeasure as) :=
    (norm_toLpOU_mono ha₀0 ha0_le_as hm_dilU0).1
  have hm_dilVs : MemLp (fun x => (dilOp (S₀.phiV .fast) x : ℂ)) 2 (ouMeasure as) :=
    (norm_toLpOU_mono ha₀0 ha0_le_as hm_dilV0).1
  have hm_t1u : MemLp (fun x => ((-(as - a₀) * dilOp (S₀.phiU .fast) x : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert hm_dilUs.const_smul ((-(as - a₀) : ℝ) : ℂ) using 1; ext x; simp
  have hm_t1v : MemLp (fun x => ((-(as - a₀) * dilOp (S₀.phiV .fast) x : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert hm_dilVs.const_smul ((-(as - a₀) : ℝ) : ℂ) using 1; ext x; simp
  have hm_t2u : MemLp (fun x => ((-(μs - μ₀) * S₀.phiU .fast x : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert hm_fu.const_smul ((-(μs - μ₀) : ℝ) : ℂ) using 1
    ext x; dsimp only [Pi.smul_apply, smul_eq_mul]; push_cast; rfl
  have hm_t2v : MemLp (fun _ : ℝ => ((-(μs - μ₀) * (0 : ℝ) : ℝ) : ℂ)) 2 (ouMeasure as) := by
    simpa only [mul_zero, Complex.ofReal_zero, Pi.zero_def] using (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure as))
  have hs1 := prepFnNorm_smul_le (a := as) (H := C.H) hPs0.le hcut_s (-(as - a₀)) hprep_Df.1
  have hs2 := prepFnNorm_smul_le (a := as) (H := C.H) hPs0.le hcut_s (-(μs - μ₀)) hprep_E11.1
  have hsAll := prepFnNorm_add_le (a := as) (H := C.H) hPs0.le hcut_s hm_t1u hm_t1v hm_t2u hm_t2v hs1.1 hs2.1
  have hm_gPu : MemLp (fun x => (gPu x : ℂ)) 2 (ouMeasure as) := by
    convert hm_t1u.add hm_t2u using 1; ext x; simp [gPu]
  have hm_gPv : MemLp (fun x => (gPv x : ℂ)) 2 (ouMeasure as) := by
    convert hm_t1v.add hm_t2v using 1; ext x; simp [gPv]
  have hgP_bd : prepFnNorm as Ps C.H C.Jsp C.Kout gPu gPv ≤ Ntr.eval a₀ * δ * P₀ ^ 2 := by
    have hPsH_P₀ : Ps ^ C.H * P₀ ^ (-C.H) ≤ C4H := by
      have h1 : Ps ^ C.H ≤ C4H * P₀ ^ C.H := by
        calc Ps ^ C.H ≤ (4 * P₀) ^ C.H := Real.rpow_le_rpow hPs0.le hPs_le_4P0 (by linarith only [C.hH])
          _ = C4H * P₀ ^ C.H := Real.mul_rpow (by norm_num) hP₀0.le
      calc Ps ^ C.H * P₀ ^ (-C.H) ≤ (C4H * P₀ ^ C.H) * P₀ ^ (-C.H) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hP₀0.le _)
        _ = C4H * (P₀ ^ C.H * P₀ ^ (-C.H)) := by ring
        _ = C4H := by rw [← Real.rpow_add hP₀0, add_neg_cancel, Real.rpow_zero, mul_one]
    have hE11_le : prepFnNorm as Ps C.H C.Jsp C.Kout (S₀.phiU .fast) (fun _ => 0) ≤
        (2 + 4 * Cf_b + C4H) * P₀ ^ 2 := by
      refine hprep_E11.2.trans ?_
      have hsq : √Ps ≤ 2 * P₀ ^ 2 := by
        have h1 : √Ps ≤ 2 * √P₀ := by
          calc √Ps ≤ √(4 * P₀) := Real.sqrt_le_sqrt hPs_le_4P0
            _ = 2 * √P₀ := by rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        have h2 : √P₀ ≤ P₀ := by rw [Real.sqrt_le_left hP₀0.le]; nlinarith only [hP₀1]
        nlinarith only [h1, h2, hP₀1]
      have hP2 : 1 ≤ P₀ ^ 2 := one_le_pow₀ hP₀1
      have hPP2 : P₀ ≤ P₀ ^ 2 := by nlinarith only [hP₀1]
      nlinarith only [hsq, hP2, hPP2, hPsH_P₀, hCf_b1, hC4H1]
    have hp1 : prepFnNorm as Ps C.H C.Jsp C.Kout (fun x => -(as - a₀) * dilOp (S₀.phiU .fast) x)
        (fun x => -(as - a₀) * dilOp (S₀.phiV .fast) x) ≤ 30 * C4H * Cf_n * a₀ * δ * P₀ ^ 2 := by
      refine hs1.2.trans ?_
      rw [abs_neg]
      calc |as - a₀| * prepFnNorm as Ps C.H C.Jsp C.Kout (dilOp (S₀.phiU .fast)) (dilOp (S₀.phiV .fast))
          ≤ (3 * δ) * (10 * C4H * (Cf_n * a₀ * P₀ ^ 2)) :=
            mul_le_mul hda_abs hprep_Df.2 (ThermoBlowup.Dyn.VIIB.prepFnNorm_nonneg hPs0.le hcut_s _ _) (by positivity)
        _ = 30 * C4H * Cf_n * a₀ * δ * P₀ ^ 2 := by ring
    have hp2 : prepFnNorm as Ps C.H C.Jsp C.Kout (fun x => -(μs - μ₀) * S₀.phiU .fast x)
        (fun x => -(μs - μ₀) * (0 : ℝ)) ≤ 5 * (2 + 4 * Cf_b + C4H) * a₀ * δ * P₀ ^ 2 := by
      refine hs2.2.trans ?_
      rw [abs_neg]
      calc |μs - μ₀| * prepFnNorm as Ps C.H C.Jsp C.Kout (S₀.phiU .fast) (fun _ => 0)
          ≤ (5 * δ) * ((2 + 4 * Cf_b + C4H) * P₀ ^ 2) :=
            mul_le_mul hμ_sub hE11_le (ThermoBlowup.Dyn.VIIB.prepFnNorm_nonneg hPs0.le hcut_s _ _) (by positivity)
        _ = 5 * (2 + 4 * Cf_b + C4H) * δ * P₀ ^ 2 := by ring
        _ ≤ 5 * (2 + 4 * Cf_b + C4H) * a₀ * δ * P₀ ^ 2 := by
            have h0 : 0 ≤ (2 + 4 * Cf_b + C4H) * δ * P₀ ^ 2 := by positivity
            nlinarith only [ha₀1, h0]
    have hsum : prepFnNorm as Ps C.H C.Jsp C.Kout gPu gPv ≤
        (30 * C4H * Cf_n + 5 * (2 + 4 * Cf_b + C4H)) * a₀ * δ * P₀ ^ 2 := by
      have hsAll2 : prepFnNorm as Ps C.H C.Jsp C.Kout gPu gPv ≤ _ := hsAll.2
      linarith only [hsAll2, hp1, hp2]
    refine hsum.trans ?_
    have hcoef : 30 * C4H * Cf_n + 5 * (2 + 4 * Cf_b + C4H) ≤ K_tot := by
      dsimp only [K_tot]
      have hc1 : 0 ≤ C_R * (3 * Cf_b + 100 + Cf_b * C_gw + 1) := by positivity
      have hc2 : 0 ≤ C_pin * Cf_b := by positivity
      nlinarith only [hC4H1, hCf_n1, hCf_b1, hc1, hc2]
    have hle := hNtr_ge 1 (by norm_num); rw [pow_one] at hle
    have haδP : 0 ≤ a₀ * (δ * P₀ ^ 2) := by positivity
    calc _ ≤ (K_tot * a₀) * (δ * P₀ ^ 2) := by nlinarith only [hcoef, haδP]
      _ ≤ Ntr.eval a₀ * (δ * P₀ ^ 2) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = Ntr.eval a₀ * δ * P₀ ^ 2 := by ring
  -- Reaction term `hB` via `hReact_bound_of_near`
  have hIu_half := integrableOn_gw_half_of_poly (a := a₀) (k := 1) (A := Cf_b * P₀) (by linarith only [ha₀5]) (by positivity)
    hm_fu_meas.aestronglyMeasurable (fun x hx => by rw [pow_one]; linarith only [hfu_pt x hx.le, abs_nonneg (S₀.phiV .fast x)])
  have hIv_half := integrableOn_gw_half_of_poly (a := a₀) (k := 1) (A := Cf_b * P₀) (by linarith only [ha₀5]) (by positivity)
    hm_fv_meas.aestronglyMeasurable (fun x hx => by rw [pow_one]; linarith only [hfu_pt x hx.le, abs_nonneg (S₀.phiU .fast x)])
  have hSv : ∀ x ∈ Icc (0 : ℝ) 2, |S₀.phiV .fast x| ≤ 3 * Cf_b * P₀ := fun x hx => by
    have h1 := hfu_pt x hx.1; have hCP : 0 ≤ Cf_b * P₀ := by positivity
    nlinarith only [h1, abs_nonneg (S₀.phiU .fast x), hx.2, hCP]
  obtain ⟨hm_hB, hhB_bd⟩ := hRB ν hνI β₀ β bR hβ0s hnear (S₀.phiU .fast) (S₀.phiV .fast)
    hm_fu_meas hm_fv_meas hIu_half.1 hIv_half.1 (3 * Cf_b * P₀) (by positivity) hSv
  let hB : HSpace as := R10.toLpOU as (fun x => (hReactFn ν β₀ β (S₀.phiU .fast) (S₀.phiV .fast) x : ℂ))
  have hSE_bd : √(∫ x in Ioi (0 : ℝ),
      Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) *
      S₀.phiU .fast x ^ 2 * gw a₀ x) ≤ 100 * P₀ := by
    have hE_le := hEle β₀ bE ν hνI
    have hint_u : IntegrableOn (fun x => S₀.phiU .fast x ^ 2 * gw a₀ x) (Ioi 0) :=
      (integrableOn_gw_mono (a₁ := a₀ / 2) (a₂ := a₀) (by linarith only [ha₀0]) (fun _ _ => sq_nonneg _) hIu_half.1).1
    have hint_Eu : IntegrableOn (fun x => Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) *
        S₀.phiU .fast x ^ 2 * gw a₀ x) (Ioi 0) := by
      refine Integrable.mono' (hint_u.const_mul (10 ^ 4 * P₀ ^ 2)) ?_ ?_
      · have hcW0 := (hCont β₀ bcont ν hνI).1
        exact (((Real.continuous_exp.measurable.comp (measurable_abs_comp_of_continuousOn hcW0)).mul
          (hm_fu_meas.pow_const 2)).mul (continuous_gw a₀).measurable).aestronglyMeasurable.congr
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
              dsimp only [Pi.mul_apply, Function.comp_apply]; rw [abs_of_pos hx.out])
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (gw_pos _ _).le)]
        calc Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) * S₀.phiU .fast x ^ 2 * gw a₀ x
            ≤ (10 ^ 4 * P₀ ^ 2) * S₀.phiU .fast x ^ 2 * gw a₀ x :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hE_le x hx.le) (sq_nonneg _)) (gw_pos _ _).le
          _ = 10 ^ 4 * P₀ ^ 2 * (S₀.phiU .fast x ^ 2 * gw a₀ x) := by ring
    have hmono : ∫ x in Ioi (0 : ℝ),
        Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) *
        S₀.phiU .fast x ^ 2 * gw a₀ x ≤
        (10 ^ 4 * P₀ ^ 2) * ∫ x in Ioi (0 : ℝ), S₀.phiU .fast x ^ 2 * gw a₀ x := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_Eu (hint_u.const_mul _) measurableSet_Ioi fun x hx => ?_
      calc _ ≤ (10 ^ 4 * P₀ ^ 2) * S₀.phiU .fast x ^ 2 * gw a₀ x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hE_le x hx.le) (sq_nonneg _)) (gw_pos _ _).le
        _ = _ := by ring
    have hnorm_u : ∫ x in Ioi (0 : ℝ), S₀.phiU .fast x ^ 2 * gw a₀ x ≤ 1 := by
      have h1 := Exact.norm_toLpOU_real hm_fu0
      have heq : R10.toLpOU a₀ (fun x => (S₀.phiU .fast x : ℂ)) = (S₀.phi .fast : H2Space a₀).1 :=
        (congrArg Prod.fst (phi_eq_toX2 S₀ .fast)).symm
      rw [heq] at h1
      have hsq : √(∫ x in Ioi (0 : ℝ), S₀.phiU .fast x ^ 2 * gw a₀ x) ≤ 1 := by rw [← h1]; exact hn1
      have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), S₀.phiU .fast x ^ 2 * gw a₀ x :=
        setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_nonneg (sq_nonneg _) (gw_pos _ _).le
      rw [← Real.sq_sqrt hnn]; nlinarith only [hsq, Real.sqrt_nonneg (∫ x in Ioi (0 : ℝ), S₀.phiU .fast x ^ 2 * gw a₀ x)]
    calc √(∫ x in Ioi (0 : ℝ), Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) *
            S₀.phiU .fast x ^ 2 * gw a₀ x)
        ≤ √((10 ^ 4 * P₀ ^ 2) * 1) := Real.sqrt_le_sqrt (hmono.trans (mul_le_mul_of_nonneg_left hnorm_u (by positivity)))
      _ = 100 * P₀ := by
          rw [mul_one, show (10 : ℝ) ^ 4 * P₀ ^ 2 = (100 * P₀) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hhB_norm : ‖hB‖ ≤ Ntr.eval a₀ * δ * P₀ *
      Real.exp ((PosPoly.const 2000 (by norm_num)).eval a₀ * Ps * δ) := by
    refine hhB_bd.trans ?_
    rw [PosPoly.eval_const]
    have hres_le : P₀⁻¹ * √((∫ x in Ioi (0 : ℝ), S₀.phiU .fast x ^ 2 * gw (a₀ / 2) x) +
        ∫ x in Ioi (0 : ℝ), S₀.phiV .fast x ^ 2 * gw (a₀ / 2) x) ≤ Cf_b * C_gw := by
      have hsum : (∫ x in Ioi (0 : ℝ), S₀.phiU .fast x ^ 2 * gw (a₀ / 2) x) +
          (∫ x in Ioi (0 : ℝ), S₀.phiV .fast x ^ 2 * gw (a₀ / 2) x) ≤
          (Cf_b * P₀) ^ 2 * (2 * polyGwConst 1 ^ 2) := by
        have h1 := add_le_add hIu_half.2 hIv_half.2
        have heq : (polyGwConst 1 * (Cf_b * P₀)) ^ 2 + (polyGwConst 1 * (Cf_b * P₀)) ^ 2 =
            (Cf_b * P₀) ^ 2 * (2 * polyGwConst 1 ^ 2) := by ring
        linarith only [h1, heq]
      have hsq : √((∫ x in Ioi (0 : ℝ), S₀.phiU .fast x ^ 2 * gw (a₀ / 2) x) +
          ∫ x in Ioi (0 : ℝ), S₀.phiV .fast x ^ 2 * gw (a₀ / 2) x) ≤ Cf_b * P₀ * C_gw := by
        calc _ ≤ √((Cf_b * P₀) ^ 2 * (2 * polyGwConst 1 ^ 2)) := Real.sqrt_le_sqrt hsum
          _ = Cf_b * P₀ * C_gw := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      calc P₀⁻¹ * _ ≤ P₀⁻¹ * (Cf_b * P₀ * C_gw) := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hP₀0.le)
        _ = Cf_b * C_gw := by field_simp [hP₀0.ne']
    have hinner : 3 * Cf_b * P₀ + √(∫ x in Ioi (0 : ℝ),
          Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) *
          S₀.phiU .fast x ^ 2 * gw a₀ x) +
        P₀⁻¹ * √((∫ x in Ioi (0 : ℝ), S₀.phiU .fast x ^ 2 * gw (a₀ / 2) x) +
          ∫ x in Ioi (0 : ℝ), S₀.phiV .fast x ^ 2 * gw (a₀ / 2) x) ≤
        (3 * Cf_b + 100 + Cf_b * C_gw) * P₀ := by
      have : Cf_b * C_gw ≤ Cf_b * C_gw * P₀ := le_mul_of_one_le_right (by positivity) hP₀1
      linarith only [hSE_bd, hres_le, this]
    have has3 : as ^ 3 ≤ 8 * a₀ ^ 3 := by
      calc as ^ 3 ≤ (2 * a₀) ^ 3 := pow_le_pow_left₀ has0.le has_le_2a0 3
        _ = 8 * a₀ ^ 3 := by ring
    have hcoef : C_R * as ^ 3 * (3 * Cf_b + 100 + Cf_b * C_gw) ≤ Ntr.eval a₀ := by
      have h1 : 8 * C_R * (3 * Cf_b + 100 + Cf_b * C_gw) ≤ K_tot := by
        dsimp only [K_tot]
        have hc1 : 0 ≤ C4H * (Cf_n + Cf_b + 1) := by positivity
        have hc2 : 0 ≤ C_pin * Cf_b := by positivity
        have hc3 : 0 ≤ 3 * Cf_b + 100 + Cf_b * C_gw := by positivity
        nlinarith only [hC_R0, hc1, hc2, hc3, hCf_n1]
      calc C_R * as ^ 3 * (3 * Cf_b + 100 + Cf_b * C_gw)
          ≤ C_R * (8 * a₀ ^ 3) * (3 * Cf_b + 100 + Cf_b * C_gw) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left has3 hC_R0) (by positivity)
        _ = (8 * C_R * (3 * Cf_b + 100 + Cf_b * C_gw)) * a₀ ^ 3 := by ring
        _ ≤ K_tot * a₀ ^ 3 := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ Ntr.eval a₀ := hNtr_ge 3 (by norm_num)
    calc C_R * as ^ 3 * δ * Real.exp (2000 * Ps * δ) * _
        ≤ C_R * as ^ 3 * δ * Real.exp (2000 * Ps * δ) * ((3 * Cf_b + 100 + Cf_b * C_gw) * P₀) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (C_R * as ^ 3 * (3 * Cf_b + 100 + Cf_b * C_gw)) * (δ * P₀ * Real.exp (2000 * Ps * δ)) := by ring
      _ ≤ Ntr.eval a₀ * (δ * P₀ * Real.exp (2000 * Ps * δ)) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = Ntr.eval a₀ * δ * P₀ * Real.exp (2000 * Ps * δ) := by ring
  -- Operator equation
  let gP : H2Space as := toX2 as gPu gPv
  have hlin_f_tr :
      MemLp (fun x => (linOpPtU ν β₀ (S₀.phiU .fast) (S₀.phiV .fast) x : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun x => (linOpPtV ν β₀ (S₀.phiU .fast) (S₀.phiV .fast) x : ℂ)) 2 (ouMeasure as) ∧
      toX2 as (linOpPtU ν β₀ (S₀.phiU .fast) (S₀.phiV .fast))
        (linOpPtV ν β₀ (S₀.phiU .fast) (S₀.phiV .fast)) = (S₀.eig .fast : ℂ) • phif := by
    have hm_fv0 : MemLp (fun x => (S₀.phiV .fast x : ℂ)) 2 (ouMeasure a₀) :=
      (hMemAll β₀ β₀ hβ₀ hβ₀ bmem).2.2.2 .fast (by simp [unstableModes]) |>.2.1
    have hdom0 : toX2 a₀ (S₀.phiU .fast) (S₀.phiV .fast) ∈ (ouDomain D₀.ha).prod (ouDomain D₀.ha) := by
      rw [← phi_eq_toX2 S₀ .fast]; exact (S₀.phi .fast).2
    have hm_wu0 : MemLp (fun x => ((S₀.eig .fast * S₀.phiU .fast x : ℝ) : ℂ)) 2 (ouMeasure a₀) := by
      convert hm_fu0.const_smul (S₀.eig .fast : ℂ) using 1; ext x; simp
    have hm_wv0 : MemLp (fun x => ((S₀.eig .fast * S₀.phiV .fast x : ℝ) : ℂ)) 2 (ouMeasure a₀) := by
      convert hm_fv0.const_smul (S₀.eig .fast : ℂ) using 1; ext x; simp
    have heq0 : D₀.linOp ⟨toX2 a₀ (S₀.phiU .fast) (S₀.phiV .fast), hdom0⟩ =
        toX2 a₀ (fun x => S₀.eig .fast * S₀.phiU .fast x) (fun x => S₀.eig .fast * S₀.phiV .fast x) := by
      have hsub : (⟨toX2 a₀ (S₀.phiU .fast) (S₀.phiV .fast), hdom0⟩ :
          (ouDomain D₀.ha).prod (ouDomain D₀.ha)) = S₀.phi .fast :=
        Subtype.ext (phi_eq_toX2 S₀ .fast).symm
      rw [hsub, S₀.hphi_eig .fast, phi_eq_toX2 S₀ .fast]
      have hzero0 : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a₀) := by
        simpa only [Complex.ofReal_zero, Pi.zero_def] using (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure a₀))
      have h1 := toX2_add_smul (a := a₀) (S₀.eig .fast) 0 hm_fu0 hm_fv0 hzero0 hzero0
      have e1 : (fun x => S₀.eig .fast * S₀.phiU .fast x + 0 * (0 : ℝ)) =
          fun x => S₀.eig .fast * S₀.phiU .fast x := funext fun _ => by ring
      have e2 : (fun x => S₀.eig .fast * S₀.phiV .fast x + 0 * (0 : ℝ)) =
          fun x => S₀.eig .fast * S₀.phiV .fast x := funext fun _ => by ring
      rw [e1, e2, Complex.ofReal_zero, zero_smul, add_zero] at h1
      exact h1.symm
    obtain ⟨m1, m2, htr⟩ := linOpPt_toX2_eq_of_linOp (D₀ := D₀) ha0_le_as hcnU hcnV hm_wu0 hm_wv0 hdom0 heq0
    refine ⟨m1, m2, htr.trans ?_⟩
    have hzeros : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure as) := by
      simpa only [Complex.ofReal_zero, Pi.zero_def] using (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure as))
    have h2 := toX2_add_smul (a := as) (S₀.eig .fast) 0 hm_fu hm_fv hzeros hzeros
    have e1 : (fun x => S₀.eig .fast * S₀.phiU .fast x + 0 * (0 : ℝ)) =
        fun x => S₀.eig .fast * S₀.phiU .fast x := funext fun _ => by ring
    have e2 : (fun x => S₀.eig .fast * S₀.phiV .fast x + 0 * (0 : ℝ)) =
        fun x => S₀.eig .fast * S₀.phiV .fast x := funext fun _ => by ring
    rw [e1, e2, Complex.ofReal_zero, zero_smul, add_zero] at h2
    exact h2
  obtain ⟨hdom_f', hdiff_f, _, _⟩ := linOp_diff_classical Ds hcnU hcnV hlin_f_tr.1 hlin_f_tr.2.1
    hm_dilUs hm_dilVs hm_hB
  rw [hlin_f_tr.2.2] at hdiff_f
  have hfast_op_eq : (S₀.eig .fast : ℂ) • phif - Ss.artOp ⟨phif, hdom_f'⟩ =
      gP + R10.burnSource ν Ds.prof hB +
        ∑ i ∈ centralModes, Ss.psi i phif • (((Ss.eig i + as : ℝ) : ℂ) • (Ss.phi i : H2Space as)) := by
    rw [artOp_eq_linOp_sub_central Ss ⟨phif, hdom_f'⟩, sub_sub_eq_add_sub, add_sub_right_comm]
    have heq_g : toX2 as (fun x => -(as - a₀) * dilOp (S₀.phiU .fast) x - (μs - μ₀) * S₀.phiU .fast x)
        (fun x => -(as - a₀) * dilOp (S₀.phiV .fast) x) = gP := by
      have e1 : (fun x => -(as - a₀) * dilOp (S₀.phiU .fast) x - (μs - μ₀) * S₀.phiU .fast x) = gPu :=
        funext fun _ => by dsimp only [gPu]; ring
      have e2 : (fun x => -(as - a₀) * dilOp (S₀.phiV .fast) x) = gPv :=
        funext fun _ => by dsimp only [gPv]; ring
      rw [e1, e2]
    rw [hdiff_f, heq_g]
  -- Central projection bound `‖Ss.psi i phif‖ ≤ Ntr.eval a₀ * δ`
  have hθ_bd : ∀ i ∈ centralModes, ‖Ss.psi i phif‖ ≤ Ntr.eval a₀ * δ := fun i hi => by
    have h1 := hCent β₀ β hβ₀ hβ bct hβ0s hnear .fast (by simp [unstableModes]) i hi
    rw [hnorm_f, mul_one] at h1
    have hN : N_ct.eval a₀ ≤ Ntr.eval a₀ := by
      have : Ntr.eval a₀ = N_base.eval a₀ + N_ct.eval a₀ := PosPoly.eval_add _ _ _
      linarith only [this, N_base.eval_nonneg ha₀0.le]
    exact h1.trans (mul_le_mul_of_nonneg_right hN hδ0)
  -- Pin bound
  have hpin_bd : ‖(S₀.eig .fast : ℂ) * (kf : ℂ) - (Ps : ℂ) * Ss.ellCLM (phif - (kf : ℂ) • Fs)‖ ≤
      Ntr.eval a₀ * δ * P₀ ^ 2 := by
    have hden_ne : R10.pinNormDenom wPin Ps (profW' ν β) ≠ 0 := by
      have h1 := (hhc β (bhc.trans hβ0s) ν hνI).2.2.2.2.1
      have e : R10.pinNormDenom wPin Ps (profW' ν β) =
          R10.pinNormDenom wPin (Pstar (mZero canonK canonK' β ν).2.2.2.1)
            (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) := by
        unfold R10.pinNormDenom pinRaw; congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hx0 : 0 ≤ x := le_of_lt hx
        show wPin (innerC0 + Ps * (x - 1)) * (-(x * profW' ν β x) - 2) = _
        unfold profW'; simp only [hx0, ↓reduceIte]; rfl
      rw [e]; unfold R10.pinNormDenom; linarith only [(abs_le.mp h1).1]
    have hm_Fsv : MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure as) :=
      (hMemAll β β hβ hβ (bmem.trans hβ0s)).2.1
    have hell_Fs : Ss.ellCLM Fs = 1 := by
      have hrc : Fs = toX2 as (refFaU ν β) (refFaV ν β) := by
        refine (Prod.ext (congrArg (R10.toLpOU as) (funext fun x => ?_))
          (congrArg (R10.toLpOU as) (funext fun x => ?_))).symm
        · unfold refFaU; push_cast; ring
        · unfold refFaV; push_cast; ring
      rw [hrc, ellCLM_toX2_eq_pinFnAt Ss hm_Fsv, pinFnAt_refFa_eq_one_of_ne_zero hden_ne, Complex.ofReal_one]
    have hell_f : Ss.ellCLM phif = (pinFnAt wPin ν β (S₀.phiU .fast) (S₀.phiV .fast) : ℂ) :=
      ellCLM_toX2_eq_pinFnAt Ss hm_fv
    have hpin0 : pinFnAt wPin ν β₀ (S₀.phiU .fast) (S₀.phiV .fast) = S₀.pinCoeff .fast :=
      (pinX_and_ellCLM_phi_eq S₀ .fast).2.2
    have hlamk : S₀.eig .fast * kf = P₀ * S₀.pinCoeff .fast - P₀ * kf := by
      have hden : S₀.eig .fast + P₀ ≠ 0 := (add_pos hlam_pos hP₀0).ne'
      dsimp only [kf, P₀] at hden ⊢; unfold FiveModeData.kMode; field_simp [hden]; ring
    have hrew : (S₀.eig .fast : ℂ) * (kf : ℂ) - (Ps : ℂ) * Ss.ellCLM (phif - (kf : ℂ) • Fs) =
        ((P₀ * pinFnAt wPin ν β₀ (S₀.phiU .fast) (S₀.phiV .fast) -
            Ps * pinFnAt wPin ν β (S₀.phiU .fast) (S₀.phiV .fast) + (Ps - P₀) * kf : ℝ) : ℂ) := by
      rw [map_sub, map_smul, hell_f, hell_Fs, smul_eq_mul, mul_one, hpin0]
      exact_mod_cast (by linarith only [hlamk] : S₀.eig .fast * kf - Ps * (pinFnAt wPin ν β (S₀.phiU .fast) (S₀.phiV .fast) - kf) =
        P₀ * S₀.pinCoeff .fast - Ps * pinFnAt wPin ν β (S₀.phiU .fast) (S₀.phiV .fast) + (Ps - P₀) * kf)
    rw [hrew, Complex.norm_real, Real.norm_eq_abs]
    have hpin_r : ∀ r ∈ Icc β₀ β, ∀ x, |innerC0 + refP ν r * (x - 1)| ≤ 1 → |S₀.phiV .fast x| ≤ 4 * Cf_b * P₀ := by
      intro r hr x hx
      have hPr_ge : P₀ ≤ refP ν r := (hsc0s.2.1.2.2.2.2.2.2 r hr).2.2.1
      have hx3 : x ∈ Icc (0 : ℝ) 3 := (pin_point_near_bounds hP₀8 hPr_ge hx).1
      have h1 := hfu_pt x hx3.1; have hCP : 0 ≤ Cf_b * P₀ := by positivity
      nlinarith only [h1, abs_nonneg (S₀.phiU .fast x), hx3.2, hCP]
    have hdiff := hPinDiff ν hνI β₀ β bpin hβ0s (S₀.phiU .fast) (S₀.phiV .fast)
      ((continuousOn_phi S₀ .fast).2.mono fun _ hx => hx.1) (4 * Cf_b * P₀) (by positivity) hpin_r
    rw [abs_sub_comm] at hdiff
    have hkf_abs : |kf| ≤ Cf_n / P₀ := by
      have hpx := (pinX_and_ellCLM_phi_eq S₀ .fast).1
      rw [hpx] at hkf_bd
      have e : (P₀ : ℂ) / ((S₀.eig .fast : ℂ) + (P₀ : ℂ)) * (S₀.pinCoeff .fast : ℂ) = (kf : ℂ) := by
        dsimp only [kf]; unfold FiveModeData.kMode; push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs] at hkf_bd
      exact hkf_bd
    have hterm2 : |(Ps - P₀) * kf| ≤ 6 * Cf_n * δ := by
      rw [abs_mul]
      calc |Ps - P₀| * |kf| ≤ (6 * P₀ * δ) * (Cf_n / P₀) :=
            mul_le_mul hP_sub hkf_abs (abs_nonneg _) (by positivity)
        _ = 6 * Cf_n * δ := by field_simp [hP₀0.ne']
    have habs : |P₀ * pinFnAt wPin ν β₀ (S₀.phiU .fast) (S₀.phiV .fast) -
        Ps * pinFnAt wPin ν β (S₀.phiU .fast) (S₀.phiV .fast) + (Ps - P₀) * kf| ≤
        (4 * C_pin * Cf_b * P₀ + 6 * Cf_n) * δ := by
      have := abs_add_le (P₀ * pinFnAt wPin ν β₀ (S₀.phiU .fast) (S₀.phiV .fast) -
        Ps * pinFnAt wPin ν β (S₀.phiU .fast) (S₀.phiV .fast)) ((Ps - P₀) * kf)
      linarith only [this, hdiff, hterm2]
    refine habs.trans ?_
    have hcoef : 4 * C_pin * Cf_b + 6 * Cf_n ≤ Ntr.eval a₀ := by
      have h1 : 4 * C_pin * Cf_b + 6 * Cf_n ≤ K_tot := by
        dsimp only [K_tot]
        have hc1 : 0 ≤ C4H * (Cf_n + Cf_b + 1) := by positivity
        have hc2 : 0 ≤ C_R * (3 * Cf_b + 100 + Cf_b * C_gw + 1) := by positivity
        nlinarith only [hCpin0, hCf_b1, hCf_n1, hc1, hc2]
      have hle := hNtr_ge 0 (Nat.zero_le _); rw [pow_zero, mul_one] at hle
      exact h1.trans hle
    have hP2 : 1 ≤ P₀ ^ 2 := one_le_pow₀ hP₀1
    have hPP2 : P₀ ≤ P₀ ^ 2 := by nlinarith only [hP₀1]
    calc (4 * C_pin * Cf_b * P₀ + 6 * Cf_n) * δ
        ≤ ((4 * C_pin * Cf_b + 6 * Cf_n) * P₀ ^ 2) * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ0
          have hc0 : 0 ≤ C_pin * Cf_b := by positivity
          nlinarith only [hPP2, hP2, hc0, hCf_n1]
      _ ≤ (Ntr.eval a₀ * P₀ ^ 2) * δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (sq_nonneg P₀)) hδ0
      _ = Ntr.eval a₀ * δ * P₀ ^ 2 := by ring
  refine ⟨hdom_f', gP, gPu, gPv, hB, fun i => Ss.psi i phif,
    hfast_op_eq, hgPu_meas, hgPv_meas, hsAll.1,
    R10.toLpOU_coeFn_of_memLp hm_gPu, R10.toLpOU_coeFn_of_memLp hm_gPv,
    hgP_bd, hhB_norm, hθ_bd, hpin_bd⟩

end ThermoBlowup.Dyn.Final.T
