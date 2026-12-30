/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track D (Part 4): D1 Steps 1-4 (ODE, Domain, Continuity of `barState` and `Gf`)

Proves for any `Φ : FinalData ν wPin`:
1. **D1 — `aug_classical_duhamel_proved : Dyn.VIIA.Need.aug_classical_duhamel Φ.PF ρ R χ`**:
   - Proved **literally as written** under bare `ChartCtx` + `ExactGaugeH3` (zero extra hypotheses!).
2. **D3 — `fimiv7_unstableODE_proved : fimiv7_unstableODE_statement' Φ.PF ρ R χ`**:
   - Direct application of `Dyn.VIIA.fimiv7_unstableODE_of` from Track M `Need.mode_classical_C1 Φ.PF` and D1.
-/
import ThermoBlowup.FinD3

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ComplexConjugate

namespace ThermoBlowup.Dyn.Final.D

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Exact ThermoBlowup.Reg
open ThermoBlowup.Modes ThermoBlowup.FimiSpec ThermoBlowup.SemigroupReal ThermoBlowup.Wave2
open ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol ThermoBlowup.CentralCol ThermoBlowup.DynCold

section DuhamelCore

private lemma memLp_real_add {b : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure b))
    (hg : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure b)) :
    MemLp (fun x => ((f x + g x : ℝ) : ℂ)) 2 (ouMeasure b) :=
  (hf.add hg).ae_eq (Eventually.of_forall fun _ => by simp only [Pi.add_apply, Complex.ofReal_add])

private lemma memLp_real_sub {b : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure b))
    (hg : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure b)) :
    MemLp (fun x => ((f x - g x : ℝ) : ℂ)) 2 (ouMeasure b) :=
  (hf.sub hg).ae_eq (Eventually.of_forall fun _ => by simp only [Pi.sub_apply, Complex.ofReal_sub])

private lemma memLp_real_mul {b : ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure b)) :
    MemLp (fun x => ((c * f x : ℝ) : ℂ)) 2 (ouMeasure b) :=
  (hf.const_mul (c : ℂ)).ae_eq (Eventually.of_forall fun _ => by simp only [Complex.ofReal_mul])

private lemma memLp_real_mul_right {b : ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure b)) :
    MemLp (fun x => ((f x * c : ℝ) : ℂ)) 2 (ouMeasure b) :=
  (hf.const_mul (c : ℂ)).ae_eq (Eventually.of_forall fun _ => by push_cast; ring)

private lemma alg_pt_U
    (Jt εt et kt k't au qw qa lw la φw φa φdw φda
      gu psgw psga psRw psRa pswdw pswda psadw psada
      Lw_t Lw_s C1 Fs_u Ft_u F0s_u F0t_u Fad_u as at' μs μt C3 pinS E_st : ℝ)
    (hJt : Jt ≠ 0) (hL : Lw_s + C1 = Lw_t) (hpin : pinS + E_st = (k't - εt * kt) / Jt) :
    (-(εt / Jt)) * (au - qw * φw - qa * φa - kt * Ft_u) +
      Jt⁻¹ * (((Jt * Lw_t + qw * (lw * φw) + qa * (la * φa) +
          kt * (2 * at' * Ft_u + 2 * μt * F0t_u) + εt * au + gu) -
        (((lw + εt) * qw + psgw + et * (psRw - qw * pswdw - qa * pswda)) * φw + qw * et * φdw) -
        (((la + εt) * qa + psga + et * (psRa - qw * psadw - qa * psada)) * φa + qa * et * φda)) -
        (k't * Ft_u + kt * et * Fad_u)) =
    (Lw_s + (kt / Jt) * (2 * as * Fs_u + 2 * μs * F0s_u) - C3 - pinS * Fs_u) +
      (Jt⁻¹ * ((gu - (psgw * φw + psga * φa)) - et * (psRw * φw + psRa * φa) -
          et * (qw * (φdw - (pswdw * φw + psadw * φa)) + qa * (φda - (pswda * φw + psada * φa)))) +
        (C1 + (kt / Jt) * (2 * at' * Ft_u + 2 * μt * F0t_u - 2 * as * Fs_u - 2 * μs * F0s_u) +
          C3 - (kt / Jt) * et * Fad_u - (Ft_u - Fs_u) * ((k't - εt * kt) / Jt)) -
        E_st * Fs_u) := by
  have h1 : (pinS + E_st) * Jt = k't - εt * kt := by rw [hpin, div_mul_cancel₀ _ hJt]
  rw [← hL]
  apply mul_left_cancel₀ hJt
  field_simp [hJt]
  linarith [show (pinS * Jt + E_st * Jt) * Fs_u = (k't - εt * kt) * Fs_u by rw [← add_mul, h1]]

private lemma alg_pt_V
    (Jt εt et kt k't av qw qa lw la φw φa φdw φda
      gv psgw psga psRw psRa pswdw pswda psadw psada
      Lw_t Lw_s C1 Fs_v Ft_v Fad_v as at' C3 pinS E_st : ℝ)
    (hJt : Jt ≠ 0) (hL : Lw_s + C1 = Lw_t) (hpin : pinS + E_st = (k't - εt * kt) / Jt) :
    (-(εt / Jt)) * (av - qw * φw - qa * φa - kt * Ft_v) +
      Jt⁻¹ * (((Jt * Lw_t + qw * (lw * φw) + qa * (la * φa) +
          kt * (2 * at' * Ft_v) + εt * av + gv) -
        (((lw + εt) * qw + psgw + et * (psRw - qw * pswdw - qa * pswda)) * φw + qw * et * φdw) -
        (((la + εt) * qa + psga + et * (psRa - qw * psadw - qa * psada)) * φa + qa * et * φda)) -
        (k't * Ft_v + kt * et * Fad_v)) =
    (Lw_s + (kt / Jt) * (2 * as * Fs_v) - C3 - pinS * Fs_v) +
      (Jt⁻¹ * ((gv - (psgw * φw + psga * φa)) - et * (psRw * φw + psRa * φa) -
          et * (qw * (φdw - (pswdw * φw + psadw * φa)) + qa * (φda - (pswda * φw + psada * φa)))) +
        (C1 + (kt / Jt) * (2 * at' * Ft_v - 2 * as * Fs_v) +
          C3 - (kt / Jt) * et * Fad_v - (Ft_v - Fs_v) * ((k't - εt * kt) / Jt)) -
        E_st * Fs_v) := by
  have h1 := alg_pt_U Jt εt et kt k't av qw qa lw la φw φa φdw φda
    gv psgw psga psRw psRa pswdw pswda psadw psada
    Lw_t Lw_s C1 Fs_v Ft_v 0 0 Fad_v as at' 0 0 C3 pinS E_st hJt hL hpin
  simpa only [mul_zero, add_zero, sub_zero] using h1

set_option maxHeartbeats 2400000 in
/-- **Core D1 proof over abstract `PF`**: proves `Dyn.VIIA.Need.aug_classical_duhamel PF ρ R χ`
from the `FinD2` mode regularity inputs, keeping `PF` completely opaque to `whnf`. -/
theorem aug_classical_duhamel_step14_gen {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (PF : ProfileFamily ν wPin βmin) (lamFn : ModeIdx → ℝ → ℝ)
    (hNamed : IsNamed PF lamFn) (G : SmoothModes PF lamFn) (hg : ∀ i β, G.g i β = 1)
    (ρ : ℕ) (R : ℝ) (χ : ℝ → ℝ) (hρ : 2 ≤ ρ) (hR : 0 < R) (hχ : IsPhysCutoff R χ)
    -- `FinD2` mode inputs passed cleanly for abstract `PF`
    (β_pC1 : ℝ) (hβ_pC1 : max βmin G.βs ≤ β_pC1)
    (hphi_C1 : ∀ (b : ℝ), 0 < b → ∀ (i : ModeIdx) (β : ℝ), β_pC1 < β →
      HasDerivAt (fun t => if ht : βmin ≤ t then colIn (PF.five t ht) i b else 0)
        ((β⁻¹ : ℝ) • toX2 b (phiDotU PF β i) (phiDotV PF β i)) β ∧
      ContinuousAt (fun t => toX2 b (phiDotU PF t i) (phiDotV PF t i)) β ∧
      MemLp (fun x => (phiDotU PF β i x : ℂ)) 2 (ouMeasure b) ∧
      MemLp (fun x => (phiDotV PF β i x : ℂ)) 2 (ouMeasure b))
    (β_pe : ℝ) (_hβ_pe : max βmin G.βs ≤ β_pe)
    (hphi_dot_id : ∀ (β₀ : ℝ) (h₀ : βmin ≤ β₀), β_pe < β₀ → ∀ i : ModeIdx,
      dom0Incl (PF.coupled β₀ h₀).ha (G.phiDot i h₀) = toX2 (refA ν β₀) (phiDotU PF β₀ i) (phiDotV PF β₀ i))
    (β_lφ : ℝ) (_hβ_lφ : max βmin G.βs ≤ β_lφ)
    (hlinOp_φ : ∀ (βs : ℝ) (hβs : βmin ≤ βs), β_lφ < βs →
      let as := refA ν βs
      let Ds := PF.coupled βs hβs
      ∀ (i : ModeIdx) (β₀ : ℝ), β_lφ < β₀ →
        ContinuousAt (fun β =>
          if h : βmin ≤ β then
            toX2 as (linOpPtU ν βs ((PF.five β h).phiU i) ((PF.five β h).phiV i))
              (linOpPtV ν βs ((PF.five β h).phiU i) ((PF.five β h).phiV i))
          else 0) β₀ ∧
        ∀ h₀ : βmin ≤ β₀, ∃ hm : colIn (PF.five β₀ h₀) i as ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha),
          Ds.linOp ⟨colIn (PF.five β₀ h₀) i as, hm⟩ =
            toX2 as (linOpPtU ν βs ((PF.five β₀ h₀).phiU i) ((PF.five β₀ h₀).phiV i))
              (linOpPtV ν βs ((PF.five β₀ h₀).phiU i) ((PF.five β₀ h₀).phiV i)))
    (β_mQ : ℝ) (hβ_mQ : max βmin G.βs ≤ β_mQ)
    (hmodeQ : ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → (∀ t ∈ Icc s₀ s₁, β_mQ < y.β t) →
      (∀ t ∈ Ioo s₀ s₁, ∀ b : ℝ, 0 < b →
        MemLp (fun x => ((y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) t x : ℝ) : ℂ)) 2 (ouMeasure b) ∧
        MemLp (fun x => ((y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) t x : ℝ) : ℂ)) 2 (ouMeasure b)) ∧
      ∀ i : ModeIdx,
        ContinuousOn (fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht i else 0) (Icc s₀ s₁) ∧
        (∀ t ∈ Ioo s₀ s₁, ∀ ht : βmin ≤ y.β t,
          HasDerivAt (fun r => if hr : βmin ≤ y.β r then (y.state r).modeQ PF ρ χ F T hr i else 0)
            ((lamFn i (y.β t) + (y.state t).eps ν ρ) * (y.state t).modeQ PF ρ χ F T ht i +
              (PF.five (y.β t) ht).psiFn i
                (y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) t) (y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) t) +
              (y.state t).speedE ν ρ *
                psiDotFn PF (y.β t) i ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T)) t) ∧
        ContinuousOn (deriv (fun r => if hr : βmin ≤ y.β r then (y.state r).modeQ PF ρ χ F T hr i else 0))
          (Ioo s₀ s₁))
    (hpsiDot : ∀ {β₀ : ℝ} (h₀ : βmin ≤ β₀), G.βs < β₀ → ∀ (i : ModeIdx) {u v : ℝ → ℝ},
      (∀ b : ℝ, 0 < b → MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b) ∧
        MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)) →
      psiDotFn PF β₀ i u v = (G.psiDot i h₀ (toX2 (refA ν β₀) u v)).re) :
    ∃ β₀ : ℝ, βmin ≤ β₀ ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        (∀ t ∈ Icc s₀ S, β₀ ≤ y.β t) →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        ∀ s ∈ Ioo s₀ S, ∀ hβs : βmin ≤ y.β s,
          let as := refA ν (y.β s)
          let Ds := PF.coupled (y.β s) hβs
          let Ss := PF.five (y.β s) hβs
          let barState : ℝ → AugSpace as := fun t =>
            if ht : βmin ≤ y.β t then
              let Jt := y.factorJ ν ρ s₀ t
              ((R10.toLpOU as (fun x => ((y.state t).filtWu PF ρ χ F T ht x / Jt : ℂ)),
                R10.toLpOU as (fun x => ((y.state t).filtWv PF ρ χ F T ht x / Jt : ℂ))),
               ((y.k t / Jt : ℝ) : ℂ))
            else (0, 0)
          let Gf : ℝ → AugSpace as := fun t =>
            if ht : βmin ≤ y.β t then frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht else 0
          (∃ hxD : ∀ t ∈ Ioo s₀ S, barState t ∈ SemigroupReal.augDom Ds.ha,
            ∀ t (ht : t ∈ Ioo s₀ S),
              HasDerivAt barState (Ss.augLinOp ⟨barState t, hxD t ht⟩ + Gf t) t) ∧
          ContinuousOn Gf (Ioo s₀ S) ∧
          ContinuousWithinAt barState (Ici s₀) s₀ := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith [hν1]
  -- Collect all threshold lemmas
  obtain ⟨β_rc, hβ_rc_ge, -, h_rc⟩ := remR_filtW_dk_continuousOn_Icc_gen hν1 hν2 PF lamFn hNamed G hρ hR hχ
    β_mQ hβ_mQ (fun hctx Hβ i => ((hmodeQ hctx Hβ).2 i).1)
    β_pC1 hβ_pC1 (fun b hb i β hβ => (hphi_C1 b hb i β hβ).1.continuousAt)
  obtain ⟨β_aug, -, h_aug_C1⟩ := aug_field_curve_of_chartCtx hνI hρ
  obtain ⟨β_aug_cl, h_aug_cl⟩ := Exact.aug_classical
  obtain ⟨β_cut_cl, h_cut_cl⟩ := Exact.cut_classical
  obtain ⟨β_fa_cl, h_fa_cl⟩ := Exact.refFa_classical
  obtain ⟨β_col_cl, h_col_cl⟩ := hNamed.columns_classical
  obtain ⟨C_sc, β_sc_col, hC_sc, h_sc_bd, h_sc_jU, h_sc_jV, h_sc_col⟩ := scaling_column_C1 hνI
  obtain ⟨β_sc, -, h_sc⟩ := chart_scalars_of_chartCtx hνI hρ
  obtain ⟨β_cut_id, -, h_cut_id⟩ := Dyn.VI.cutresv6_identity_proved ν ρ R χ hν1 hν2 hρ hR hχ
  obtain ⟨β_st, h_st⟩ := steady_profile_family canonColdFamily
  obtain ⟨β_lf, h_lf⟩ := FimiTwo.linOp_refCol
  obtain ⟨β_lFa, -, h_lFa⟩ := linOp_refCol_continuousAt hνI
  obtain ⟨β_lV, -, h_lV⟩ := linOp_cutV_continuousOn hνI hρ
  obtain ⟨β_pin, h_pin⟩ := Exact.pin_linear hνI PF.hwPin
  obtain ⟨β_pinH, h_pinH⟩ := Reg.pinH_C1 hνI PF.hwPin
  obtain ⟨β_bi, hβ_bi, h_bi⟩ := SmoothModes.biorth_dot hNamed G
  obtain ⟨β_src, -, h_src⟩ := sourceGU_envelope_on_Ioo hνI hρ hR hχ
  obtain ⟨β_cutV, -, h_cutV⟩ := cutV_continuousOn_Icc hνI hρ
  obtain ⟨β_fa_env, h_fa_env⟩ := Exact.Fa_env hνI
  obtain ⟨β_pr_env, h_pr_env⟩ := Exact.prof_env hνI
  obtain ⟨Cm, nm, β_mb, hCm, h_mb⟩ := hNamed.mode_bounds
  let B1 := max (max (max β_pC1 β_pe) (max β_lφ β_mQ)) (max (max β_rc β_aug) (max β_aug_cl β_cut_cl))
  let B2 := max (max (max β_fa_cl β_col_cl) (max β_sc_col β_sc)) (max (max β_cut_id β_st) (max β_lf β_lFa))
  let B3 := max (max (max β_lV β_pin) (max β_pinH β_bi))
    (max (max β_src (max β_cutV β_fa_env)) (max β_pr_env (max β_mb 2)))
  let β₀ : ℝ := max (max B1 B2) B3 + 1
  have hβ₀_min : βmin ≤ β₀ := by
    have h1 : βmin ≤ B1 :=
      ((le_max_left _ _).trans hβ_pC1).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    have h2 : B1 ≤ max (max B1 B2) B3 := (le_max_left _ _).trans (le_max_left _ _)
    linarith only [h1, h2]
  refine ⟨β₀, hβ₀_min, fun F₀ T₀ F T τmax y s₀ S hctx hβ_ge hH3 s hs hβs => ?_⟩
  -- Every threshold is strictly `< y.β t` on `Icc s₀ S`
  have hlt : ∀ t ∈ Icc s₀ S, max (max B1 B2) B3 < y.β t := fun t ht => by
    have := hβ_ge t ht; dsimp only [β₀] at this; linarith only [this]
  have H_B1 : ∀ t ∈ Icc s₀ S, B1 < y.β t := fun t ht =>
    ((le_max_left _ _).trans (le_max_left _ _)).trans_lt (hlt t ht)
  have H_B2 : ∀ t ∈ Icc s₀ S, B2 < y.β t := fun t ht =>
    ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (hlt t ht)
  have H_B3 : ∀ t ∈ Icc s₀ S, B3 < y.β t := fun t ht =>
    (le_max_right _ _).trans_lt (hlt t ht)
  have H_pC1 : ∀ t ∈ Icc s₀ S, β_pC1 < y.β t := fun t ht =>
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans_lt (H_B1 t ht)
  have H_pe : ∀ t ∈ Icc s₀ S, β_pe < y.β t := fun t ht =>
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans_lt (H_B1 t ht)
  have H_lφ : ∀ t ∈ Icc s₀ S, β_lφ < y.β t := fun t ht =>
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans_lt (H_B1 t ht)
  have H_mQ : ∀ t ∈ Icc s₀ S, β_mQ < y.β t := fun t ht =>
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans_lt (H_B1 t ht)
  have H_rc : ∀ t ∈ Icc s₀ S, β_rc < y.β t := fun t ht =>
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans_lt (H_B1 t ht)
  have H_aug : ∀ t ∈ Icc s₀ S, β_aug < y.β t := fun t ht =>
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans_lt (H_B1 t ht)
  have H_aug_cl : ∀ t ∈ Icc s₀ S, β_aug_cl ≤ y.β t := fun t ht =>
    le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (H_B1 t ht).le
  have H_cut_cl : ∀ t ∈ Icc s₀ S, β_cut_cl ≤ y.β t := fun t ht =>
    le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (H_B1 t ht).le
  have H_fa_cl : ∀ t ∈ Icc s₀ S, β_fa_cl ≤ y.β t := fun t ht =>
    le_trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) (H_B2 t ht).le
  have H_col_cl : ∀ t ∈ Icc s₀ S, β_col_cl ≤ y.β t := fun t ht =>
    le_trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) (H_B2 t ht).le
  have H_sc_col : ∀ t ∈ Icc s₀ S, β_sc_col < y.β t := fun t ht =>
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans_lt (H_B2 t ht)
  have H_sc : ∀ t ∈ Icc s₀ S, β_sc < y.β t := fun t ht =>
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans_lt (H_B2 t ht)
  have H_cut_id : ∀ t ∈ Icc s₀ S, β_cut_id ≤ y.β t := fun t ht =>
    le_trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) (H_B2 t ht).le
  have H_st : ∀ t ∈ Icc s₀ S, β_st ≤ y.β t := fun t ht =>
    le_trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) (H_B2 t ht).le
  have H_lf : ∀ t ∈ Icc s₀ S, β_lf ≤ y.β t := fun t ht =>
    le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (H_B2 t ht).le
  have H_lFa : ∀ t ∈ Icc s₀ S, β_lFa < y.β t := fun t ht =>
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt (H_B2 t ht)
  have H_lV : ∀ t ∈ Icc s₀ S, β_lV < y.β t := fun t ht =>
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans_lt (H_B3 t ht)
  have H_pin : ∀ t ∈ Icc s₀ S, β_pin < y.β t := fun t ht =>
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans_lt (H_B3 t ht)
  have H_pinH : ∀ t ∈ Icc s₀ S, β_pinH < y.β t := fun t ht =>
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans_lt (H_B3 t ht)
  have H_bi : ∀ t ∈ Icc s₀ S, β_bi < y.β t := fun t ht =>
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans_lt (H_B3 t ht)
  have H_src : ∀ t ∈ Icc s₀ S, β_src < y.β t := fun t ht =>
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans_lt (H_B3 t ht)
  have H_cutV : ∀ t ∈ Icc s₀ S, β_cutV < y.β t := fun t ht =>
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans_lt (H_B3 t ht)
  have H_fa_env : ∀ t ∈ Icc s₀ S, β_fa_env < y.β t := fun t ht =>
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans_lt (H_B3 t ht)
  have H_pr_env : ∀ t ∈ Icc s₀ S, β_pr_env < y.β t := fun t ht =>
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt (H_B3 t ht)
  have H_mb : ∀ t ∈ Icc s₀ S, β_mb ≤ y.β t := fun t ht =>
    le_trans ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) (H_B3 t ht).le
  have H_gt2 : ∀ t ∈ Icc s₀ S, 2 < y.β t := fun t ht =>
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt (H_B3 t ht)
  have H_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβ₀_min.trans (hβ_ge t ht)
  have H_Gs : ∀ t ∈ Icc s₀ S, G.βs < y.β t := fun t ht =>
    ((le_max_right _ _).trans hβ_pC1).trans_lt (H_pC1 t ht)
  have hs_cc : s ∈ Icc s₀ S := Ioo_subset_Icc_self hs
  -- Fix the output space at `s`
  let as := refA ν (y.β s)
  let Ds := PF.coupled (y.β s) hβs
  let Ss := PF.five (y.β s) hβs
  have has : 0 < as := Ds.ha
  let barState : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then
      let Jt := y.factorJ ν ρ s₀ t
      ((R10.toLpOU as (fun x => ((y.state t).filtWu PF ρ χ F T ht x / Jt : ℂ)),
        R10.toLpOU as (fun x => ((y.state t).filtWv PF ρ χ F T ht x / Jt : ℂ))),
       ((y.k t / Jt : ℝ) : ℂ))
    else (0, 0)
  let Gf : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht else 0
  -- Collect trajectory continuity & differentiability
  obtain ⟨ce, cε, _, _, ca, cμ, _, _, _, cb, _, _, hd_sc⟩ := h_sc hctx H_sc
  obtain ⟨hrc_b, hdk_cont⟩ := h_rc hctx H_rc hH3
  obtain ⟨hrc_as, cR_as, cW_as⟩ := hrc_b as has
  obtain ⟨hsrc_mem, hmQ⟩ := hmodeQ hctx H_mQ
  have hJ_cont : ContinuousOn (y.factorJ ν ρ s₀) (Icc s₀ S) := by
    refine Real.continuous_exp.comp_continuousOn ?_
    have hprim := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
      (cε.intervalIntegrable_of_Icc hctx.s₀_lt_s₁.le) (left_mem_uIcc (a := s₀) (b := S))
    rwa [uIcc_of_le hctx.s₀_lt_s₁.le] at hprim
  have hJ_pos : ∀ t, 0 < y.factorJ ν ρ s₀ t := fun _ => Real.exp_pos _
  -- Step 1: `barState` is `ContinuousOn (Icc s₀ S)` (gives conclusion 3 immediately!)
  have hbar_eq_Icc : ∀ t ∈ Icc s₀ S, ∀ ht : βmin ≤ y.β t,
      barState t = (((y.factorJ ν ρ s₀ t)⁻¹ : ℂ) •
        toX2 as ((y.state t).filtWu PF ρ χ F T ht) ((y.state t).filtWv PF ρ χ F T ht),
        ((y.k t / y.factorJ ν ρ s₀ t : ℝ) : ℂ)) := fun t ht htm => by
    dsimp only [barState]
    rw [dite_eq_left htm]
    have hsm := smul_toX2_real (y.factorJ ν ρ s₀ t)⁻¹ (hrc_as t ht htm).2.1.1 (hrc_as t ht htm).2.1.2
    refine Prod.ext ?_ rfl
    rw [← Complex.ofReal_inv, hsm]
    unfold toX2
    refine Prod.ext ?_ ?_
    · dsimp only; congr 1; funext x; push_cast; ring
    · dsimp only; congr 1; funext x; push_cast; ring
  have hk_cont : ContinuousOn y.k (Icc s₀ S) := fun t ht =>
    (hH3.2.2.1 t ht (H_min t ht)).continuousWithinAt
  have hbar_cont_Icc : ContinuousOn barState (Icc s₀ S) := by
    have cJi : ContinuousOn (fun t => (((y.factorJ ν ρ s₀ t)⁻¹ : ℝ) : ℂ)) (Icc s₀ S) :=
      Complex.continuous_ofReal.comp_continuousOn (hJ_cont.inv₀ fun t _ => (hJ_pos t).ne')
    have ckJ : ContinuousOn (fun t => ((y.k t / y.factorJ ν ρ s₀ t : ℝ) : ℂ)) (Icc s₀ S) :=
      Complex.continuous_ofReal.comp_continuousOn (hk_cont.div hJ_cont fun t _ => (hJ_pos t).ne')
    refine ((cJi.smul cW_as).prodMk ckJ).congr fun t ht => ?_
    have htm := H_min t ht
    change barState t = ((((y.factorJ ν ρ s₀ t)⁻¹ : ℝ) : ℂ) •
      (if ht : βmin ≤ y.β t then toX2 as ((y.state t).filtWu PF ρ χ F T ht) ((y.state t).filtWv PF ρ χ F T ht) else 0),
      ((y.k t / y.factorJ ν ρ s₀ t : ℝ) : ℂ))
    rw [dite_eq_left htm, hbar_eq_Icc t ht htm, Complex.ofReal_inv]
  -- Step 2: `hxD : ∀ t ∈ Ioo s₀ S, barState t ∈ augDom Ds.ha`
  have hbarW_cn : ∀ t ∈ Ioo s₀ S, ∀ ht : βmin ≤ y.β t,
      (∃ u₁ u₂, ClassicalNeumann (fun x => (y.state t).filtWu PF ρ χ F T ht x / y.factorJ ν ρ s₀ t) u₁ u₂) ∧
      (∃ v₁ v₂, ClassicalNeumann (fun x => (y.state t).filtWv PF ρ χ F T ht x / y.factorJ ν ρ s₀ t) v₁ v₂) := by
    intro t ht htm
    have ht_cc := Ioo_subset_Icc_self ht
    obtain ⟨⟨u₁, u₂, cu⟩, v₁, v₂, cv⟩ := h_aug_cl ν hνI hχ (chartCtx_to_cold hctx) t ht (H_aug_cl t ht_cc)
    obtain ⟨cw1, cw2⟩ := h_col_cl (y.β t) htm (H_col_cl t ht_cc) .weak
    obtain ⟨ca1, ca2⟩ := h_col_cl (y.β t) htm (H_col_cl t ht_cc) .amp
    obtain ⟨⟨fu₁, fu₂, cfu⟩, fv₁, fv₂, cfv⟩ := h_fa_cl (y.β t) (H_fa_cl t ht_cc) ν hνI
    let Jt := y.factorJ ν ρ s₀ t
    let qw := (y.state t).modeQ PF ρ χ F T htm .weak
    let qa := (y.state t).modeQ PF ρ χ F T htm .amp
    let kt := y.k t
    have c1u := ClassicalNeumann.add_mul (ClassicalNeumann.add_mul (ClassicalNeumann.add_mul cu cw1 (-qw)) ca1 (-qa)) cfu (-kt)
    have c1v := ClassicalNeumann.add_mul (ClassicalNeumann.add_mul (ClassicalNeumann.add_mul cv cw2 (-qw)) ca2 (-qa)) cfv (-kt)
    have c0 : ClassicalNeumann (fun _ => (0 : ℝ)) (fun _ => 0) (fun _ => 0) :=
      { cont0 := continuousOn_const, cont1 := continuousOn_const, cont2 := continuousOn_const,
        deriv1 := fun _ _ => hasDerivAt_const _ _, deriv2 := fun _ _ => hasDerivAt_const _ _,
        neumann := rfl, growth := ⟨0, 0, fun _ _ => by simp⟩ }
    refine ⟨⟨_, _, ClassicalNeumann.congr (ClassicalNeumann.add_mul c0 c1u Jt⁻¹) fun x _ => ?_⟩,
      ⟨_, _, ClassicalNeumann.congr (ClassicalNeumann.add_mul c0 c1v Jt⁻¹) fun x _ => ?_⟩⟩
    · unfold ChartState.filtWu ChartState.remRu; dsimp only [ChartTraj.state, Jt, qw, qa, kt]; ring
    · unfold ChartState.filtWv ChartState.remRv; dsimp only [ChartTraj.state, Jt, qw, qa, kt]; ring
  have hxD : ∀ t ∈ Ioo s₀ S, barState t ∈ SemigroupReal.augDom Ds.ha := by
    intro t ht
    have htm := H_min t (Ioo_subset_Icc_self ht)
    obtain ⟨⟨u₁, u₂, cu⟩, v₁, v₂, cv⟩ := hbarW_cn t ht htm
    have hm1 : (barState t).1 ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) := by
      have heq : (barState t).1 = toX2 as (fun x => (y.state t).filtWu PF ρ χ F T htm x / y.factorJ ν ρ s₀ t)
          (fun x => (y.state t).filtWv PF ρ χ F T htm x / y.factorJ ν ρ s₀ t) := by
        dsimp only [barState]; rw [dite_eq_left htm]; unfold toX2
        refine Prod.ext ?_ ?_
        · dsimp only; congr 1; funext x; exact (Complex.ofReal_div _ _).symm
        · dsimp only; congr 1; funext x; exact (Complex.ofReal_div _ _).symm
      rw [heq]; exact Exact.toX2_mem_dom Ds.ha cu cv
    exact Submodule.mem_prod.mpr ⟨hm1, Submodule.mem_top⟩
  -- Step 3: `HasDerivAt barState (Ss.augLinOp ⟨barState t, hxD t ht⟩ + Gf t) t` on `Ioo s₀ S`,
  --         AND simultaneously track continuity of `deriv barState` and `Ss.augLinOp (barState t)`!
  -- Biorthogonality identity `psiDotFn PF (y.β t) i (phiU j) (phiV j) = - psiFn i (phiDotU j) (phiDotV j)`
  have hbi_fn : ∀ t ∈ Icc s₀ S, ∀ ht : βmin ≤ y.β t, ∀ i j : ModeIdx,
      psiDotFn PF (y.β t) i ((PF.five (y.β t) ht).phiU j) ((PF.five (y.β t) ht).phiV j) =
        -((PF.five (y.β t) ht).psiFn i (phiDotU PF (y.β t) j) (phiDotV PF (y.β t) j)) := by
    intro t ht htm i j
    have hcl_j := h_col_cl (y.β t) htm (H_col_cl t ht) j
    have hmem_j : ∀ b : ℝ, 0 < b →
        MemLp (fun x => ((PF.five (y.β t) htm).phiU j x : ℂ)) 2 (ouMeasure b) ∧
        MemLp (fun x => ((PF.five (y.β t) htm).phiV j x : ℂ)) 2 (ouMeasure b) := fun b hb =>
      ⟨memLp_complex (hcl_j.1.memLp0 hb), memLp_complex (hcl_j.2.memLp0 hb)⟩
    have h1 := hpsiDot htm (H_Gs t ht) i hmem_j
    have h2 := h_bi (y.β t) htm (H_bi t ht) i j
    have hphi_eq : G.phi j htm = toX2 (refA ν (y.β t)) ((PF.five (y.β t) htm).phiU j) ((PF.five (y.β t) htm).phiV j) := by
      have hr := (G.Φ_rep j (y.β t) htm (H_Gs t ht)).self_of_nhds htm
      rw [hg j (y.β t), Complex.ofReal_one, one_smul] at hr
      exact hr
    have hpsi_eq : G.psi i htm = (PF.five (y.β t) htm).psi i := by
      have hr := (G.Ψ_rep i (y.β t) htm (H_Gs t ht)).self_of_nhds htm
      have h1' : ∀ V, G.psi i htm V = (PF.five (y.β t) htm).psi i V := fun V => by
        have := hr V V ⟨EventuallyEq.rfl, EventuallyEq.rfl⟩
        rw [hg i (y.β t), Complex.ofReal_one, inv_one, one_mul] at this
        exact this
      exact ContinuousLinearMap.ext h1'
    rw [hphi_eq, hpsi_eq, hphi_dot_id (y.β t) htm (H_pe t ht) j] at h2
    have hpsi_re : ((PF.five (y.β t) htm).psi i (toX2 (refA ν (y.β t)) (phiDotU PF (y.β t) j) (phiDotV PF (y.β t) j))).re =
        (PF.five (y.β t) htm).psiFn i (phiDotU PF (y.β t) j) (phiDotV PF (y.β t) j) := rfl
    have hre := congrArg Complex.re h2
    rw [Complex.add_re, Complex.zero_re, hpsi_re] at hre
    linarith only [h1, hre]
  -- Derivative formula for `barState` at every `t ∈ Ioo s₀ S`
  have hbar_deriv : ∀ t (ht : t ∈ Ioo s₀ S),
      HasDerivAt barState (Ss.augLinOp ⟨barState t, hxD t ht⟩ + Gf t) t ∧
      (let htm := H_min t (Ioo_subset_Icc_self ht)
       let Jt := y.factorJ ν ρ s₀ t
       let εt := (y.state t).eps ν ρ
       let et := (y.state t).speedE ν ρ
       let dUu := fun x => deriv (fun r => (y.state r).augUu ν ρ χ F x) t
       let dUv := fun x => deriv (fun r => (y.state r).augUv ν ρ χ T x) t
       let qf : ModeIdx → ℝ → ℝ := fun i r =>
         if hr : βmin ≤ y.β r then (y.state r).modeQ PF ρ χ F T hr i else 0
       let dR_vec : H2Space as :=
         toX2 as dUu dUv -
         (((deriv (qf .weak) t : ℝ) : ℂ) • colIn (PF.five (y.β t) htm) .weak as +
           (((y.state t).modeQ PF ρ χ F T htm .weak * et : ℝ) : ℂ) • toX2 as (phiDotU PF (y.β t) .weak) (phiDotV PF (y.β t) .weak)) -
         (((deriv (qf .amp) t : ℝ) : ℂ) • colIn (PF.five (y.β t) htm) .amp as +
           (((y.state t).modeQ PF ρ χ F T htm .amp * et : ℝ) : ℂ) • toX2 as (phiDotU PF (y.β t) .amp) (phiDotV PF (y.β t) .amp))
       let dW_vec : H2Space as :=
         dR_vec - (((derivWithin y.k (Icc s₀ S) t : ℝ) : ℂ) • refColAt ν (y.β t) as +
           ((y.k t * et : ℝ) : ℂ) • toX2 as (refFaDotU ν (y.β t)) (refFaDotV ν (y.β t)))
       deriv barState t =
         (((-(εt / Jt) : ℝ) : ℂ) • toX2 as ((y.state t).filtWu PF ρ χ F T htm) ((y.state t).filtWv PF ρ χ F T htm) +
           ((Jt⁻¹ : ℝ) : ℂ) • dW_vec,
          (((derivWithin y.k (Icc s₀ S) t - εt * y.k t) / Jt : ℝ) : ℂ))) ∧
      (let htm := H_min t (Ioo_subset_Icc_self ht)
       MemLp (fun x => (dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t htm x : ℂ)) 2 (ouMeasure as) ∧
       MemLp (fun x => (dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t htm x : ℂ)) 2 (ouMeasure as) ∧
       MemLp (fun x => (defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm x : ℂ)) 2 (ouMeasure as) ∧
       MemLp (fun x => (defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm x : ℂ)) 2 (ouMeasure as)) := by
    intro t ht
    have ht_cc : t ∈ Icc s₀ S := Ioo_subset_Icc_self ht
    have htm : βmin ≤ y.β t := H_min t ht_cc
    let Jt := y.factorJ ν ρ s₀ t
    let εt := (y.state t).eps ν ρ
    let et := (y.state t).speedE ν ρ
    let kt := y.k t
    let k't := derivWithin y.k (Icc s₀ S) t
    have hJt0 : 0 < Jt := hJ_pos t
    have hJt_ne : Jt ≠ 0 := hJt0.ne'
    have hnhds_Ioo : Ioo s₀ S ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    -- Curve derivatives at `t` in `H2Space as`
    have dβ : HasDerivAt y.β (y.β t * et) t := (hd_sc t ht).2.2.2.2.2
    have hβt_ne : y.β t ≠ 0 := by linarith only [H_gt2 t ht_cc]
    have dJ : HasDerivAt (y.factorJ ν ρ s₀) (εt * Jt) t :=
      Exact.factorJ_deriv cε ⟨le_rfl, hctx.s₀_lt_s₁.le⟩ ht
    have dJi : HasDerivAt (fun r => (((y.factorJ ν ρ s₀ r)⁻¹ : ℝ) : ℂ)) ((-(εt / Jt) : ℝ) : ℂ) t := by
      have h1 := (dJ.inv hJt_ne).ofReal_comp
      refine h1.congr_deriv ?_
      have : -(εt * Jt) / Jt ^ 2 = -(εt / Jt) := by field_simp [hJt_ne]
      rw [this]
    have dU := (h_aug_C1 hχ hctx H_aug t ht as has).1
    have m_dU := (h_aug_C1 hχ hctx H_aug t ht as has).2.2.2
    let qf : ModeIdx → ℝ → ℝ := fun i r =>
      if hr : βmin ≤ y.β r then (y.state r).modeQ PF ρ χ F T hr i else 0
    have dqw : HasDerivAt (qf .weak) (deriv (qf .weak) t) t :=
      ((hmQ .weak).2.1 t ht htm).differentiableAt.hasDerivAt
    have dqa : HasDerivAt (qf .amp) (deriv (qf .amp) t) t :=
      ((hmQ .amp).2.1 t ht htm).differentiableAt.hasDerivAt
    have dqw_eq : deriv (qf .weak) t =
        (lamFn .weak (y.β t) + εt) * (y.state t).modeQ PF ρ χ F T htm .weak +
        (PF.five (y.β t) htm).psiFn .weak (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t) (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) +
        et * psiDotFn PF (y.β t) .weak ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) :=
      ((hmQ .weak).2.1 t ht htm).deriv
    have dqa_eq : deriv (qf .amp) t =
        (lamFn .amp (y.β t) + εt) * (y.state t).modeQ PF ρ χ F T htm .amp +
        (PF.five (y.β t) htm).psiFn .amp (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t) (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) +
        et * psiDotFn PF (y.β t) .amp ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) :=
      ((hmQ .amp).2.1 t ht htm).deriv
    have dφ : ∀ i : ModeIdx,
        HasDerivAt (fun r => if hr : βmin ≤ y.β r then colIn (PF.five (y.β r) hr) i as else 0)
          ((et : ℂ) • toX2 as (phiDotU PF (y.β t) i) (phiDotV PF (y.β t) i)) t := fun i => by
      have h1 := HasDerivAt.scomp (g₁ := fun β => if hr : βmin ≤ β then colIn (PF.five β hr) i as else 0)
        t (hphi_C1 as has i (y.β t) (H_pC1 t ht_cc)).1 dβ
      refine h1.congr_deriv ?_
      rw [smul_smul, show y.β t * et * (y.β t)⁻¹ = et by field_simp [hβt_ne]]
      exact (Complex.coe_smul et _).symm
    have dk : HasDerivAt y.k k't t := by
      have h1 := (hH3.2.2.1 t ht_cc htm).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have h2 := (hH3.2.2.1 t ht_cc htm).derivWithin (uniqueDiffOn_Icc hctx.s₀_lt_s₁ t ht_cc)
      dsimp only [k't]; rwa [h2]
    have dk_eq : k't = (y.state t).P ν * (pinFnAt wPin ν (y.β t)
        ((y.state t).remRu PF ρ χ F T htm) ((y.state t).remRv PF ρ χ F T htm) - kt) :=
      (hH3.2.2.1 t ht_cc htm).derivWithin (uniqueDiffOn_Icc hctx.s₀_lt_s₁ t ht_cc)
    have dF : HasDerivAt (fun r => refColAt ν (y.β r) as)
        ((et : ℂ) • toX2 as (refFaDotU ν (y.β t)) (refFaDotV ν (y.β t))) t := by
      have h1 := HasDerivAt.scomp (g₁ := fun β => refColAt ν β as)
        t (h_sc_col as has (y.β t) (H_sc_col t ht_cc)).1 dβ
      refine h1.congr_deriv ?_
      rw [smul_smul, show y.β t * et * (y.β t)⁻¹ = et by field_simp [hβt_ne]]
      exact (Complex.coe_smul et _).symm
    -- Combine into `HasDerivAt barState`
    have d_qφw := dqw.ofReal_comp.smul (dφ .weak)
    have d_qφa := dqa.ofReal_comp.smul (dφ .amp)
    have d_kF := dk.ofReal_comp.smul dF
    have dW_raw := ((dU.sub d_qφw).sub d_qφa).sub d_kF
    have hW_ev : (fun r => if hr : βmin ≤ y.β r then
        toX2 as ((y.state r).filtWu PF ρ χ F T hr) ((y.state r).filtWv PF ρ χ F T hr) else 0) =ᶠ[𝓝 t]
        fun r => ((toX2 as ((y.state r).augUu ν ρ χ F) ((y.state r).augUv ν ρ χ T) -
          (qf .weak r : ℂ) • (if hr : βmin ≤ y.β r then colIn (PF.five (y.β r) hr) .weak as else 0)) -
          (qf .amp r : ℂ) • (if hr : βmin ≤ y.β r then colIn (PF.five (y.β r) hr) .amp as else 0)) -
          (y.k r : ℂ) • refColAt ν (y.β r) as := by
      filter_upwards [hnhds_Ioo] with r hr
      have hrm := H_min r (Ioo_subset_Icc_self hr)
      simp only [qf, dite_eq_left hrm]
      rw [(hrc_as r (Ioo_subset_Icc_self hr) hrm).2.2.2, (hrc_as r (Ioo_subset_Icc_self hr) hrm).2.2.1]
    have dW := dW_raw.congr_of_eventuallyEq hW_ev
    have d1_raw := dJi.smul dW
    have d2_raw : HasDerivAt (fun r => ((y.k r / y.factorJ ν ρ s₀ r : ℝ) : ℂ))
        (((k't - εt * kt) / Jt : ℝ) : ℂ) t := by
      refine ((dk.div dJ hJt_ne).ofReal_comp).congr_deriv ?_
      have : (k't * Jt - kt * (εt * Jt)) / Jt ^ 2 = (k't - εt * kt) / Jt := by field_simp [hJt_ne]
      rw [this]
    have hbar_ev : barState =ᶠ[𝓝 t] fun r =>
        ((((y.factorJ ν ρ s₀ r)⁻¹ : ℝ) : ℂ) • (if hr : βmin ≤ y.β r then
          toX2 as ((y.state r).filtWu PF ρ χ F T hr) ((y.state r).filtWv PF ρ χ F T hr) else 0),
         ((y.k r / y.factorJ ν ρ s₀ r : ℝ) : ℂ)) := by
      filter_upwards [hnhds_Ioo] with r hr
      have hrm := H_min r (Ioo_subset_Icc_self hr)
      rw [hbar_eq_Icc r (Ioo_subset_Icc_self hr) hrm, dite_eq_left hrm, Complex.ofReal_inv]
    have hd_bar := (d1_raw.prodMk d2_raw).congr_of_eventuallyEq hbar_ev
    -- Clean formula for `deriv barState t`
    have hd_bar_clean : HasDerivAt barState
        (((-(εt / Jt) : ℝ) : ℂ) • toX2 as ((y.state t).filtWu PF ρ χ F T htm) ((y.state t).filtWv PF ρ χ F T htm) +
          ((Jt⁻¹ : ℝ) : ℂ) • ((toX2 as (fun x => deriv (fun r => (y.state r).augUu ν ρ χ F x) t)
              (fun x => deriv (fun r => (y.state r).augUv ν ρ χ T x) t) -
            (((deriv (qf .weak) t : ℝ) : ℂ) • colIn (PF.five (y.β t) htm) .weak as +
              (((y.state t).modeQ PF ρ χ F T htm .weak * et : ℝ) : ℂ) •
                toX2 as (phiDotU PF (y.β t) .weak) (phiDotV PF (y.β t) .weak)) -
            (((deriv (qf .amp) t : ℝ) : ℂ) • colIn (PF.five (y.β t) htm) .amp as +
              (((y.state t).modeQ PF ρ χ F T htm .amp * et : ℝ) : ℂ) •
                toX2 as (phiDotU PF (y.β t) .amp) (phiDotV PF (y.β t) .amp))) -
            (((k't : ℝ) : ℂ) • refColAt ν (y.β t) as +
              ((kt * et : ℝ) : ℂ) • toX2 as (refFaDotU ν (y.β t)) (refFaDotV ν (y.β t)))),
         (((k't - εt * kt) / Jt : ℝ) : ℂ)) t := by
      refine hd_bar.congr_deriv ?_
      refine Prod.ext ?_ rfl
      dsimp only [qf, Jt, εt, et, kt, k't]
      simp only [dite_eq_left htm, smul_smul, ← Complex.ofReal_mul]
      abel
    -- Identify the clean derivative with `Ss.augLinOp ⟨barState t, hxD t ht⟩ + Gf t`!
    let barWu := fun x => (y.state t).filtWu PF ρ χ F T htm x / Jt
    let barWv := fun x => (y.state t).filtWv PF ρ χ F T htm x / Jt
    let barRu := fun x => (y.state t).remRu PF ρ χ F T htm x / Jt
    let barRv := fun x => (y.state t).remRv PF ρ χ F T htm x / Jt
    let barK := kt / Jt
    let barK' := (k't - εt * kt) / Jt
    have m_barW : MemLp (fun x => (barWu x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (barWv x : ℂ)) 2 (ouMeasure as) := by
      have e1 : (fun x => (barWu x : ℂ)) = fun x => (Jt⁻¹ : ℂ) * ((y.state t).filtWu PF ρ χ F T htm x : ℂ) :=
        funext fun x => by dsimp only [barWu]; push_cast; ring
      have e2 : (fun x => (barWv x : ℂ)) = fun x => (Jt⁻¹ : ℂ) * ((y.state t).filtWv PF ρ χ F T htm x : ℂ) :=
        funext fun x => by dsimp only [barWv]; push_cast; ring
      rw [e1, e2]
      exact ⟨(hrc_as t ht_cc htm).2.1.1.const_mul _, (hrc_as t ht_cc htm).2.1.2.const_mul _⟩
    have hbar1_eq : (barState t).1 = toX2 as barWu barWv := by
      dsimp only [barState]; rw [dite_eq_left htm]; unfold toX2 barWu barWv
      refine Prod.ext ?_ ?_
      · dsimp only; congr 1; funext x; exact (Complex.ofReal_div _ _).symm
      · dsimp only; congr 1; funext x; exact (Complex.ofReal_div _ _).symm
    have hbar2_eq : (barState t).2 = (barK : ℂ) := by
      dsimp only [barState]; rw [dite_eq_left htm]
    -- Pin linearity on `barWu, barWv`
    have hpin_barW : pinFnAt wPin ν (y.β t) barWu barWv =
        (pinFnAt wPin ν (y.β t) ((y.state t).remRu PF ρ χ F T htm) ((y.state t).remRv PF ρ χ F T htm) - kt) / Jt := by
      obtain ⟨hplin, hpFa⟩ := h_pin (y.β t) (H_pin t ht_cc)
      obtain ⟨⟨_, _, cuR⟩, _, _, cvR⟩ := hbarW_cn t ht htm
      have hcl_t := h_aug_cl ν hνI hχ (chartCtx_to_cold hctx) t ht (H_aug_cl t ht_cc)
      obtain ⟨cw1, cw2⟩ := h_col_cl (y.β t) htm (H_col_cl t ht_cc) .weak
      obtain ⟨ca1, ca2⟩ := h_col_cl (y.β t) htm (H_col_cl t ht_cc) .amp
      obtain ⟨⟨_, _, cfu⟩, _, _, cfv⟩ := h_fa_cl (y.β t) (H_fa_cl t ht_cc) ν hνI
      have hIcc : Icc (1 / 2 : ℝ) 2 ⊆ Ici 0 := fun _ hx => le_trans (by norm_num) hx.1
      have cRv : ContinuousOn ((y.state t).remRv PF ρ χ F T htm) (Icc (1 / 2) 2) :=
        ((hcl_t.2.choose_spec.choose_spec.cont0.sub (continuousOn_const.mul cw2.cont0)).sub
          (continuousOn_const.mul ca2.cont0)).mono hIcc
      have cFv : ContinuousOn (refFaV ν (y.β t)) (Icc (1 / 2) 2) := cfv.cont0.mono hIcc
      have hsub_eq : pinFnAt wPin ν (y.β t) ((y.state t).filtWu PF ρ χ F T htm) ((y.state t).filtWv PF ρ χ F T htm) =
          pinFnAt wPin ν (y.β t) ((y.state t).remRu PF ρ χ F T htm) ((y.state t).remRv PF ρ χ F T htm) - kt := by
        have h1 := hplin (-kt) ((y.state t).remRu PF ρ χ F T htm) (refFaU ν (y.β t))
          ((y.state t).remRv PF ρ χ F T htm) (refFaV ν (y.β t)) cRv cFv
        have he1 : (fun x => (y.state t).remRu PF ρ χ F T htm x + -kt * refFaU ν (y.β t) x) =
            (y.state t).filtWu PF ρ χ F T htm := funext fun x => by unfold ChartState.filtWu; dsimp only [ChartTraj.state, kt]; ring
        have he2 : (fun x => (y.state t).remRv PF ρ χ F T htm x + -kt * refFaV ν (y.β t) x) =
            (y.state t).filtWv PF ρ χ F T htm := funext fun x => by unfold ChartState.filtWv; dsimp only [ChartTraj.state, kt]; ring
        rw [he1, he2, hpFa] at h1; linarith only [h1]
      have hdiv : pinFnAt wPin ν (y.β t) barWu barWv =
          pinFnAt wPin ν (y.β t) ((y.state t).filtWu PF ρ χ F T htm) ((y.state t).filtWv PF ρ χ F T htm) / Jt := by
        have h1 := hplin Jt⁻¹ (fun _ => 0) ((y.state t).filtWu PF ρ χ F T htm)
          (fun _ => 0) ((y.state t).filtWv PF ρ χ F T htm) continuousOn_const (cRv.sub (continuousOn_const.mul cFv))
        have h0 : pinFnAt wPin ν (y.β t) (fun _ => 0) (fun _ => 0) = 0 := by
          unfold pinFnAt pinRaw; simp
        have he1 : (fun x => 0 + Jt⁻¹ * (y.state t).filtWu PF ρ χ F T htm x) = barWu :=
          funext fun x => by dsimp only [barWu]; ring
        have he2 : (fun x => 0 + Jt⁻¹ * (y.state t).filtWv PF ρ χ F T htm x) = barWv :=
          funext fun x => by dsimp only [barWv]; ring
        rw [he1, he2, h0, zero_add] at h1
        rw [h1, div_eq_inv_mul]
      rw [hdiv, hsub_eq]
    have hbarK'_eq : (y.state s).P ν * pinFnAt wPin ν (y.β s) barWu barWv +
        pairDefectE PF ρ χ F T y s₀ s t htm = barK' := by
      unfold pairDefectE
      have hPt_pin : (y.state t).P ν * pinFnAt wPin ν (y.β t) barWu barWv = k't / Jt := by
        rw [hpin_barW, dk_eq]; ring
      dsimp only [barK', barK, εt, kt, Jt]
      have hsub_div : (k't - (y.state t).eps ν ρ * y.k t) / y.factorJ ν ρ s₀ t =
          k't / y.factorJ ν ρ s₀ t - (y.state t).eps ν ρ * (y.k t / y.factorJ ν ρ s₀ t) := by ring
      linarith only [hPt_pin, hsub_div]
    -- Expand `Ss.augLinOp ⟨barState t, hxD t ht⟩`
    have hFs_dom : refColAt ν (y.β s) as ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) := Ss.hFa_dom
    have hW_dom : (barState t).1 ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) := (Submodule.mem_prod.mp (hxD t ht)).1
    have mρ : (barState t).1 + (barState t).2 • refColAt ν (y.β s) as ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) :=
      Submodule.add_mem _ hW_dom (Submodule.smul_mem _ _ hFs_dom)
    have haug_exp : Ss.augLinOp ⟨barState t, hxD t ht⟩ =
        (Ds.linOp ⟨(barState t).1, hW_dom⟩ + (barK : ℂ) • Ds.linOp ⟨refColAt ν (y.β s) as, hFs_dom⟩ -
          Exact.cenOp Ss ((barState t).1 + (barK : ℂ) • refColAt ν (y.β s) as) -
          (((y.state s).P ν * pinFnAt wPin ν (y.β s) barWu barWv : ℝ) : ℂ) • refColAt ν (y.β s) as,
         (((y.state s).P ν * pinFnAt wPin ν (y.β s) barWu barWv : ℝ) : ℂ)) := by
      rw [augLinOp_apply Ss ⟨barState t, hxD t ht⟩ (barState t).1 (barState t).2 rfl rfl mρ,
        Exact.artOp_eq]
      have e1 : (⟨(barState t).1 + (barState t).2 • refColAt ν (y.β s) as, mρ⟩ :
          (ouDomain Ds.ha).prod (ouDomain Ds.ha)) =
          ⟨(barState t).1, hW_dom⟩ + (barK : ℂ) • ⟨refColAt ν (y.β s) as, hFs_dom⟩ := by
        apply Subtype.ext
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, hbar2_eq]
      have hell : ((Dyn.refP ν (y.β s) : ℂ) * Ss.ellCLM (barState t).1) =
          (((y.state s).P ν * pinFnAt wPin ν (y.β s) barWu barWv : ℝ) : ℂ) := by
        rw [hbar1_eq, ellCLM_toX2_of_memLp Ss m_barW.2, ← Complex.ofReal_mul]; rfl
      rw [e1, map_add, map_smul, hell]
      refine Prod.ext ?_ rfl
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
      rfl
    obtain ⟨⟨u₁, u₂, cuW⟩, v₁, v₂, cvW⟩ := hbarW_cn t ht htm
    obtain ⟨mLWu, mLWv, hmW', hLW⟩ := Exact.linOp_classical Ds cuW cvW
    have hDW_eq : Ds.linOp ⟨(barState t).1, hW_dom⟩ =
        toX2 as (linOpPtU ν (y.β s) barWu barWv) (linOpPtV ν (y.β s) barWu barWv) := by
      have e1 : (⟨(barState t).1, hW_dom⟩ : (ouDomain Ds.ha).prod (ouDomain Ds.ha)) =
          ⟨toX2 as barWu barWv, hmW'⟩ := Subtype.ext hbar1_eq
      rw [e1, hLW]
    obtain ⟨hmFs', hLFs⟩ := h_lf (y.β s) (H_lf s hs_cc) ν hνI Ds
    have hDFs_eq : Ds.linOp ⟨refColAt ν (y.β s) as, hFs_dom⟩ =
        ((2 * as : ℝ) : ℂ) • refColAt ν (y.β s) as + ((2 * (y.state s).mu ν : ℝ) : ℂ) • FimiTwo.refF0At ν (y.β s) as := by
      have e1 : (⟨refColAt ν (y.β s) as, hFs_dom⟩ : (ouDomain Ds.ha).prod (ouDomain Ds.ha)) =
          ⟨refColAt ν (y.β s) as, hmFs'⟩ := Subtype.ext rfl
      rw [e1, hLFs]; rfl
    -- `MemLp` of every building block in `H2Space as`
    obtain ⟨⟨_, _, cfu_s⟩, _, _, cfv_s⟩ := h_fa_cl (y.β s) (H_fa_cl s hs_cc) ν hνI
    obtain ⟨⟨_, _, cfu_t⟩, _, _, cfv_t⟩ := h_fa_cl (y.β t) (H_fa_cl t ht_cc) ν hνI
    have mFas : MemLp (fun x => (refFaU ν (y.β s) x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (refFaV ν (y.β s) x : ℂ)) 2 (ouMeasure as) :=
      ⟨memLp_complex (cfu_s.memLp0 has), memLp_complex (cfv_s.memLp0 has)⟩
    have mFat : MemLp (fun x => (refFaU ν (y.β t) x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (refFaV ν (y.β t) x : ℂ)) 2 (ouMeasure as) :=
      ⟨memLp_complex (cfu_t.memLp0 has), memLp_complex (cfv_t.memLp0 has)⟩
    have hSt_s := h_st (y.β s) (H_st s hs_cc) ν hνI
    have mF0s : MemLp (fun x => (refF0U ν (y.β s) x : ℂ)) 2 (ouMeasure as) := by
      have cf : ClassicalNeumann (refF0U ν (y.β s)) _ _ :=
        ClassicalNeumann.congr hSt_s.cnF fun x hx => by unfold refF0U Dyn.profF; rw [abs_of_nonneg hx]
      exact memLp_complex (cf.memLp0 has)
    have hSt_t := h_st (y.β t) (H_st t ht_cc) ν hνI
    have mF0t : MemLp (fun x => (refF0U ν (y.β t) x : ℂ)) 2 (ouMeasure as) := by
      have cf : ClassicalNeumann (refF0U ν (y.β t)) _ _ :=
        ClassicalNeumann.congr hSt_t.cnF fun x hx => by unfold refF0U Dyn.profF; rw [abs_of_nonneg hx]
      exact memLp_complex (cf.memLp0 has)
    have mφt : ∀ i : ModeIdx,
        MemLp (fun x => ((PF.five (y.β t) htm).phiU i x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => ((PF.five (y.β t) htm).phiV i x : ℂ)) 2 (ouMeasure as) := fun i =>
      ⟨memLp_complex ((h_col_cl (y.β t) htm (H_col_cl t ht_cc) i).1.memLp0 has),
       memLp_complex ((h_col_cl (y.β t) htm (H_col_cl t ht_cc) i).2.memLp0 has)⟩
    have mφs : ∀ i : ModeIdx,
        MemLp (fun x => (Ss.phiU i x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (Ss.phiV i x : ℂ)) 2 (ouMeasure as) := fun i =>
      ⟨memLp_complex ((h_col_cl (y.β s) hβs (H_col_cl s hs_cc) i).1.memLp0 has),
       memLp_complex ((h_col_cl (y.β s) hβs (H_col_cl s hs_cc) i).2.memLp0 has)⟩
    have mφd : ∀ i : ModeIdx,
        MemLp (fun x => (phiDotU PF (y.β t) i x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (phiDotV PF (y.β t) i x : ℂ)) 2 (ouMeasure as) := fun i =>
      ⟨(hphi_C1 as has i (y.β t) (H_pC1 t ht_cc)).2.2.1, (hphi_C1 as has i (y.β t) (H_pC1 t ht_cc)).2.2.2⟩
    have mFad : MemLp (fun x => (refFaDotU ν (y.β t) x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (refFaDotV ν (y.β t) x : ℂ)) 2 (ouMeasure as) := by
      have ht_sc := H_sc_col t ht_cc
      have hcu : ContinuousOn (refFaDotU ν (y.β t)) (Ici 0) := by
        unfold refFaDotU refDot
        exact continuousOn_const.mul ((h_sc_jU.2.2.comp (continuousOn_const.prodMk continuousOn_id)
          fun x hx => ⟨ht_sc, hx⟩).congr fun _ _ => rfl)
      have hcv : ContinuousOn (refFaDotV ν (y.β t)) (Ici 0) := by
        unfold refFaDotV refDot
        exact continuousOn_const.mul ((h_sc_jV.2.2.comp (continuousOn_const.prodMk continuousOn_id)
          fun x hx => ⟨ht_sc, hx⟩).congr fun _ _ => rfl)
      refine ⟨memLp_complex (memLp_of_poly_growth has (C := C_sc * refA ν (y.β t) ^ 7 * Dyn.refP ν (y.β t) ^ 3) (k := 3)
          (aestronglyMeasurable_ouMeasure_of_continuousOn hcu) fun x hx => ?_),
        memLp_complex (memLp_of_poly_growth has (C := C_sc * refA ν (y.β t) ^ 7 * Dyn.refP ν (y.β t) ^ 3) (k := 3)
          (aestronglyMeasurable_ouMeasure_of_continuousOn hcv) fun x hx => ?_)⟩
      · have h := h_sc_bd (y.β t) ht_sc x hx.le
        linarith only [h, abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
      · have h := h_sc_bd (y.β t) ht_sc x hx.le
        linarith only [h, abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x)]
    -- Identify `cenOp Ss ((barState t).1 + barK • F_s)` with term C3 in `defectJstU/V`!
    have hW_plus_kFs : (barState t).1 + (barK : ℂ) • refColAt ν (y.β s) as =
        toX2 as (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
          (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) := by
      rw [hbar1_eq]
      change toX2 as barWu barWv + (barK : ℂ) • toX2 as (refFaU ν (y.β s)) (refFaV ν (y.β s)) = _
      rw [smul_toX2_real barK mFas.1 mFas.2,
        add_toX2_real m_barW.1 m_barW.2 (memLp_real_mul barK mFas.1) (memLp_real_mul barK mFas.2)]
      unfold toX2
      refine Prod.ext ?_ ?_
      · dsimp only; congr 1; funext z; dsimp only [barWu, barRu, barK, kt, Jt]
        unfold ChartState.filtWu; dsimp only [ChartTraj.state]; push_cast; ring
      · dsimp only; congr 1; funext z; dsimp only [barWv, barRv, barK, kt, Jt]
        unfold ChartState.filtWv; dsimp only [ChartTraj.state]; push_cast; ring
    have hcen_eq : Exact.cenOp Ss ((barState t).1 + (barK : ℂ) • refColAt ν (y.β s) as) =
        toX2 as
          (fun x => ∑ i ∈ centralModes, (Ss.eig i + as) *
            Ss.psiFn i (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
              (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiU i x)
          (fun x => ∑ i ∈ centralModes, (Ss.eig i + as) *
            Ss.psiFn i (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
              (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiV i x) := by
      rw [hW_plus_kFs]; exact cenOp_toX2_real Ss
    -- Show `dividedH_u'/v' + defectJstU/V` are `MemLp 2 (ouMeasure as)`!
    have m_src := hsrc_mem t ht as has
    have m_divH : MemLp (fun x => (dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t htm x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t htm x : ℂ)) 2 (ouMeasure as) := by
      have m_pM : ∀ i : ModeIdx,
          MemLp (fun x => (projPhiDotU PF (y.β t) htm i x : ℂ)) 2 (ouMeasure as) ∧
          MemLp (fun x => (projPhiDotV PF (y.β t) htm i x : ℂ)) 2 (ouMeasure as) := fun i => by
        unfold projPhiDotU projPhiDotV
        simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
        exact ⟨memLp_real_sub (mφd i).1 (memLp_real_add (memLp_real_mul _ (mφt .weak).1) (memLp_real_mul _ (mφt .amp).1)),
          memLp_real_sub (mφd i).2 (memLp_real_add (memLp_real_mul _ (mφt .weak).2) (memLp_real_mul _ (mφt .amp).2))⟩
      unfold dividedH_u' dividedH_v'
      simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
      have hdiv_mem : ∀ (u0 w1 w2 a1 a2 m1 m2 : ℝ → ℝ),
          MemLp (fun x => (u0 x : ℂ)) 2 (ouMeasure as) →
          MemLp (fun x => (w1 x : ℂ)) 2 (ouMeasure as) → MemLp (fun x => (w2 x : ℂ)) 2 (ouMeasure as) →
          MemLp (fun x => (a1 x : ℂ)) 2 (ouMeasure as) → MemLp (fun x => (a2 x : ℂ)) 2 (ouMeasure as) →
          MemLp (fun x => (m1 x : ℂ)) 2 (ouMeasure as) → MemLp (fun x => (m2 x : ℂ)) 2 (ouMeasure as) →
          ∀ c1 c2 c3 c4 c5 c6 c7 c8 : ℝ,
            MemLp (fun x => ((c8 * (u0 x - (c1 * w1 x + c2 * w2 x) - c3 * (c4 * a1 x + c5 * a2 x) -
              c3 * (c6 * m1 x + c7 * m2 x)) : ℝ) : ℂ)) 2 (ouMeasure as) :=
        fun _ _ _ _ _ _ _ hu hw1 hw2 ha1 ha2 hm1 hm2 _ _ _ _ _ _ _ _ =>
          memLp_real_mul _ (memLp_real_sub (memLp_real_sub (memLp_real_sub hu
            (memLp_real_add (memLp_real_mul _ hw1) (memLp_real_mul _ hw2)))
            (memLp_real_mul _ (memLp_real_add (memLp_real_mul _ ha1) (memLp_real_mul _ ha2))))
            (memLp_real_mul _ (memLp_real_add (memLp_real_mul _ hm1) (memLp_real_mul _ hm2))))
      refine ⟨?_, ?_⟩
      · exact hdiv_mem _ _ _ _ _ _ _ m_src.1 (mφt .weak).1 (mφt .amp).1 (mφt .weak).1 (mφt .amp).1
          (m_pM .weak).1 (m_pM .amp).1 _ _ _ _ _ _ _ _
      · exact hdiv_mem _ _ _ _ _ _ _ m_src.2 (mφt .weak).2 (mφt .amp).2 (mφt .weak).2 (mφt .amp).2
          (m_pM .weak).2 (m_pM .amp).2 _ _ _ _ _ _ _ _
    have m_C1 : MemLp (fun x => ((((y.state t).a ν - as) * dilOp barWu x +
          ((y.state t).mu ν - (y.state s).mu ν) * barWu x -
          ((profEvalE ν (y.β t) x - profEvalE ν (y.β s) x) * barWu x +
            (profEvalE ν (y.β t) x * Dyn.profF ν (y.β t) x - profEvalE ν (y.β s) x * Dyn.profF ν (y.β s) x) * barWv x) : ℝ) : ℂ))
          2 (ouMeasure as) ∧
        MemLp (fun x => ((((y.state t).a ν - as) * dilOp barWv x +
          ν⁻¹ * ((profEvalE ν (y.β t) x - profEvalE ν (y.β s) x) * barWu x +
            (profEvalE ν (y.β t) x * Dyn.profF ν (y.β t) x - profEvalE ν (y.β s) x * Dyn.profF ν (y.β s) x) * barWv x) : ℝ) : ℂ))
          2 (ouMeasure as) := by
      obtain ⟨C1, hC1, h1⟩ := h_pr_env (y.β t) (H_pr_env t ht_cc)
      obtain ⟨C2, hC2, h2⟩ := h_pr_env (y.β s) (H_pr_env s hs_cc)
      have hp_t := h1.self_of_nhds.2.2
      have hp_s := h2.self_of_nhds.2.2
      obtain ⟨CWu, kWu, hCWu⟩ := cuW.growth
      obtain ⟨CWv, kWv, hCWv⟩ := cvW.growth
      have h_dil_ae_u : (fun x => (dilOp barWu x : ℂ)) =ᵐ[ouMeasure as] fun x => ((-(x * u₁ x) : ℝ) : ℂ) := by
        filter_upwards [ae_pos_ouMeasure as] with x hx
        unfold dilOp; rw [(ClassicalNeumann.deriv_eq cuW hx).1]
      have h_dil_ae_v : (fun x => (dilOp barWv x : ℂ)) =ᵐ[ouMeasure as] fun x => ((-(x * v₁ x) : ℝ) : ℂ) := by
        filter_upwards [ae_pos_ouMeasure as] with x hx
        unfold dilOp; rw [(ClassicalNeumann.deriv_eq cvW hx).1]
      have hcu1_c : ContinuousOn (fun x => -(x * u₁ x)) (Ici 0) := (continuousOn_id.mul cuW.cont1).neg
      have hcv1_c : ContinuousOn (fun x => -(x * v₁ x)) (Ici 0) := (continuousOn_id.mul cvW.cont1).neg
      have m_dil_u : MemLp (fun x => (dilOp barWu x : ℂ)) 2 (ouMeasure as) := by
        refine (memLp_complex (memLp_of_poly_growth has (C := max CWu 0) (k := kWu + 1)
          (aestronglyMeasurable_ouMeasure_of_continuousOn hcu1_c) fun x hx => ?_)).ae_eq h_dil_ae_u.symm
        rw [abs_neg, abs_mul, abs_of_pos hx]
        have hu1 : |u₁ x| ≤ max CWu 0 * (1 + x) ^ kWu :=
          (hCWu x hx).2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        calc x * |u₁ x| ≤ (1 + x) * (max CWu 0 * (1 + x) ^ kWu) :=
              mul_le_mul (by linarith only [hx]) hu1 (abs_nonneg _) (by linarith only [hx])
          _ = max CWu 0 * (1 + x) ^ (kWu + 1) := by ring
      have m_dil_v : MemLp (fun x => (dilOp barWv x : ℂ)) 2 (ouMeasure as) := by
        refine (memLp_complex (memLp_of_poly_growth has (C := max CWv 0) (k := kWv + 1)
          (aestronglyMeasurable_ouMeasure_of_continuousOn hcv1_c) fun x hx => ?_)).ae_eq h_dil_ae_v.symm
        rw [abs_neg, abs_mul, abs_of_pos hx]
        have hv1 : |v₁ x| ≤ max CWv 0 * (1 + x) ^ kWv :=
          (hCWv x hx).2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        calc x * |v₁ x| ≤ (1 + x) * (max CWv 0 * (1 + x) ^ kWv) :=
              mul_le_mul (by linarith only [hx]) hv1 (abs_nonneg _) (by linarith only [hx])
          _ = max CWv 0 * (1 + x) ^ (kWv + 1) := by ring
      have hpr_c : ContinuousOn (fun x => (profEvalE ν (y.β t) x - profEvalE ν (y.β s) x) * barWu x +
            (profEvalE ν (y.β t) x * Dyn.profF ν (y.β t) x - profEvalE ν (y.β s) x * Dyn.profF ν (y.β s) x) * barWv x)
            (Ici 0) := by
        have ht_st := h_st (y.β t) (H_st t ht_cc) ν hνI
        have hs_st := h_st (y.β s) (H_st s hs_cc) ν hνI
        have cEt : ContinuousOn (profEvalE ν (y.β t)) (Ici 0) :=
          Real.continuous_exp.comp_continuousOn (ht_st.cnW.cont0.congr fun x hx => by unfold Dyn.profW; rw [abs_of_nonneg hx])
        have cEs : ContinuousOn (profEvalE ν (y.β s)) (Ici 0) :=
          Real.continuous_exp.comp_continuousOn (hs_st.cnW.cont0.congr fun x hx => by unfold Dyn.profW; rw [abs_of_nonneg hx])
        have cFt : ContinuousOn (Dyn.profF ν (y.β t)) (Ici 0) :=
          ht_st.cnF.cont0.congr fun x hx => by unfold Dyn.profF; rw [abs_of_nonneg hx]
        have cFs : ContinuousOn (Dyn.profF ν (y.β s)) (Ici 0) :=
          hs_st.cnF.cont0.congr fun x hx => by unfold Dyn.profF; rw [abs_of_nonneg hx]
        exact ((cEt.sub cEs).mul cuW.cont0).add (((cEt.mul cFt).sub (cEs.mul cFs)).mul cvW.cont0)
      have m_pot : MemLp (fun x => (((profEvalE ν (y.β t) x - profEvalE ν (y.β s) x) * barWu x +
            (profEvalE ν (y.β t) x * Dyn.profF ν (y.β t) x - profEvalE ν (y.β s) x * Dyn.profF ν (y.β s) x) * barWv x : ℝ) : ℂ))
            2 (ouMeasure as) := by
        refine memLp_complex (memLp_of_poly_growth has (C := (C1 + C2) * (max CWu 0) + (C1 ^ 2 + C2 ^ 2) * (max CWv 0))
          (k := max kWu kWv + 2) (aestronglyMeasurable_ouMeasure_of_continuousOn hpr_c) fun x hx => ?_)
        have h1x : (1 : ℝ) ≤ 1 + x := by linarith only [hx]
        have hC1_nn : 0 ≤ C1 := by linarith only [hC1]
        have hC2_nn : 0 ≤ C2 := by linarith only [hC2]
        have hEt : |profEvalE ν (y.β t) x| ≤ C1 := by
          unfold profEvalE; rw [abs_of_pos (Real.exp_pos _)]; exact (hp_t x hx.le).2.2.2
        have hEs : |profEvalE ν (y.β s) x| ≤ C2 := by
          unfold profEvalE; rw [abs_of_pos (Real.exp_pos _)]; exact (hp_s x hx.le).2.2.2
        have hWu : |barWu x| ≤ max CWu 0 * (1 + x) ^ (max kWu kWv + 2) :=
          (hCWu x hx).1.trans (mul_le_mul (le_max_left _ _)
            (pow_le_pow_right₀ h1x (by omega)) (by positivity) (le_max_right _ _))
        have hWv : |barWv x| ≤ max CWv 0 * (1 + x) ^ (max kWu kWv) :=
          (hCWv x hx).1.trans (mul_le_mul (le_max_left _ _)
            (pow_le_pow_right₀ h1x (le_max_right _ _)) (by positivity) (le_max_right _ _))
        have t1 := abs_add_le ((profEvalE ν (y.β t) x - profEvalE ν (y.β s) x) * barWu x)
          ((profEvalE ν (y.β t) x * Dyn.profF ν (y.β t) x - profEvalE ν (y.β s) x * Dyn.profF ν (y.β s) x) * barWv x)
        have b1 : |(profEvalE ν (y.β t) x - profEvalE ν (y.β s) x) * barWu x| ≤
            (C1 + C2) * max CWu 0 * (1 + x) ^ (max kWu kWv + 2) := by
          rw [abs_mul]
          have hdE : |profEvalE ν (y.β t) x - profEvalE ν (y.β s) x| ≤ C1 + C2 :=
            (abs_sub _ _).trans (by linarith only [hEt, hEs])
          exact (mul_le_mul hdE hWu (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
        have b2 : |(profEvalE ν (y.β t) x * Dyn.profF ν (y.β t) x - profEvalE ν (y.β s) x * Dyn.profF ν (y.β s) x) * barWv x| ≤
            (C1 ^ 2 + C2 ^ 2) * max CWv 0 * (1 + x) ^ (max kWu kWv + 2) := by
          rw [abs_mul]
          have hdEF : |profEvalE ν (y.β t) x * Dyn.profF ν (y.β t) x - profEvalE ν (y.β s) x * Dyn.profF ν (y.β s) x| ≤
              (C1 ^ 2 + C2 ^ 2) * (1 + x) ^ 2 := by
            have m1 : |profEvalE ν (y.β t) x * Dyn.profF ν (y.β t) x| ≤ C1 ^ 2 * (1 + x) ^ 2 := by
              rw [abs_mul]
              exact (mul_le_mul hEt (hp_t x hx.le).1 (abs_nonneg _) hC1_nn).trans (le_of_eq (by ring))
            have m2 : |profEvalE ν (y.β s) x * Dyn.profF ν (y.β s) x| ≤ C2 ^ 2 * (1 + x) ^ 2 := by
              rw [abs_mul]
              exact (mul_le_mul hEs (hp_s x hx.le).1 (abs_nonneg _) hC2_nn).trans (le_of_eq (by ring))
            exact (abs_sub _ _).trans (by linarith only [m1, m2])
          calc _ ≤ ((C1 ^ 2 + C2 ^ 2) * (1 + x) ^ 2) * (max CWv 0 * (1 + x) ^ (max kWu kWv)) :=
                mul_le_mul hdEF hWv (abs_nonneg _) (by positivity)
            _ = (C1 ^ 2 + C2 ^ 2) * max CWv 0 * (1 + x) ^ (max kWu kWv + 2) := by ring
        linarith only [t1, b1, b2]
      exact ⟨memLp_real_sub (memLp_real_add (memLp_real_mul ((y.state t).a ν - as) m_dil_u)
          (memLp_real_mul ((y.state t).mu ν - (y.state s).mu ν) m_barW.1)) m_pot,
        memLp_real_add (memLp_real_mul ((y.state t).a ν - as) m_dil_v) (memLp_real_mul ν⁻¹ m_pot)⟩
    have m_Jst : MemLp (fun x => (defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm x : ℂ)) 2 (ouMeasure as) := by
      unfold defectJstU defectJstV
      simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
      exact ⟨memLp_real_sub (memLp_real_sub
          (memLp_real_add (memLp_real_add m_C1.1
            (memLp_real_mul _ (memLp_real_sub (memLp_real_sub (memLp_real_add (memLp_real_mul _ mFat.1) (memLp_real_mul _ mF0t))
              (memLp_real_mul _ mFas.1)) (memLp_real_mul _ mF0s))))
            (memLp_real_add (memLp_real_mul _ (mφs .weak).1) (memLp_real_mul _ (mφs .amp).1)))
          (memLp_real_mul _ mFad.1)) (memLp_real_mul_right _ (memLp_real_sub mFat.1 mFas.1)),
        memLp_real_sub (memLp_real_sub
          (memLp_real_add (memLp_real_add m_C1.2
            (memLp_real_mul _ (memLp_real_sub (memLp_real_mul _ mFat.2) (memLp_real_mul _ mFas.2))))
            (memLp_real_add (memLp_real_mul _ (mφs .weak).2) (memLp_real_mul _ (mφs .amp).2)))
          (memLp_real_mul _ mFad.2)) (memLp_real_mul_right _ (memLp_real_sub mFat.2 mFas.2))⟩
    -- Pointwise PDE identity on `x > 0`
    have hpt_U : ∀ x > 0,
        (-(εt / Jt)) * ((y.state t).filtWu PF ρ χ F T htm x) +
        Jt⁻¹ * ((deriv (fun r => (y.state r).augUu ν ρ χ F x) t -
          (deriv (qf .weak) t * (PF.five (y.β t) htm).phiU .weak x +
            (y.state t).modeQ PF ρ χ F T htm .weak * et * phiDotU PF (y.β t) .weak x) -
          (deriv (qf .amp) t * (PF.five (y.β t) htm).phiU .amp x +
            (y.state t).modeQ PF ρ χ F T htm .amp * et * phiDotU PF (y.β t) .amp x)) -
          (k't * refFaU ν (y.β t) x + kt * et * refFaDotU ν (y.β t) x)) =
        (linOpPtU ν (y.β s) barWu barWv x +
          barK * (2 * as * refFaU ν (y.β s) x + 2 * (y.state s).mu ν * refF0U ν (y.β s) x) -
          (∑ i ∈ centralModes, (Ss.eig i + as) *
            Ss.psiFn i (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
              (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiU i x) -
          ((y.state s).P ν * pinFnAt wPin ν (y.β s) barWu barWv) * refFaU ν (y.β s) x) +
        (dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t htm x +
          defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm x -
          pairDefectE PF ρ χ F T y s₀ s t htm * refFaU ν (y.β s) x) := by
      intro x hx
      have hcut := h_cut_id F₀ T₀ F T τmax y s₀ S hctx H_cut_id t ht x
      have hdUu_eq : deriv (fun r => (y.state r).augUu ν ρ χ F x) t =
          linOpPtU ν (y.β t) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) x +
          εt * (y.state t).augUu ν ρ χ F x + y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x := hcut.1.deriv
      -- `linOpPtU ν (y.β s) barWu barWv x + C1 = linOpPtU ν (y.β t) barWu barWv x`
      have hL_diff : linOpPtU ν (y.β s) barWu barWv x +
          (((y.state t).a ν - as) * dilOp barWu x + ((y.state t).mu ν - (y.state s).mu ν) * barWu x -
            ((profEvalE ν (y.β t) x - profEvalE ν (y.β s) x) * barWu x +
              (profEvalE ν (y.β t) x * Dyn.profF ν (y.β t) x - profEvalE ν (y.β s) x * Dyn.profF ν (y.β s) x) * barWv x)) =
          linOpPtU ν (y.β t) barWu barWv x := by
        unfold linOpPtU dilOp profEvalE; dsimp only [as, ChartState.a, ChartState.mu, ChartTraj.state]; ring
      -- `linOpPtU ν (y.β t) augU x = Jt * linOpPtU ν (y.β t) barW x + qw * lam_w * phiU_w + qa * lam_a * phiU_a + kt * (2 at FaUt + 2 μt F0Ut)`
      have hL_aug : linOpPtU ν (y.β t) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) x =
          Jt * linOpPtU ν (y.β t) barWu barWv x +
          (y.state t).modeQ PF ρ χ F T htm .weak * (lamFn .weak (y.β t) * (PF.five (y.β t) htm).phiU .weak x) +
          (y.state t).modeQ PF ρ χ F T htm .amp * (lamFn .amp (y.β t) * (PF.five (y.β t) htm).phiU .amp x) +
          kt * (2 * (y.state t).a ν * refFaU ν (y.β t) x + 2 * (y.state t).mu ν * refF0U ν (y.β t) x) := by
        have hcl_w := h_col_cl (y.β t) htm (H_col_cl t ht_cc) .weak
        have hcl_a := h_col_cl (y.β t) htm (H_col_cl t ht_cc) .amp
        have heig_w := (phi_linOpPt_eq (PF.five (y.β t) htm) .weak hcl_w.1 hcl_w.2 hx).1
        have heig_a := (phi_linOpPt_eq (PF.five (y.β t) htm) .amp hcl_a.1 hcl_a.2 hx).1
        rw [hNamed.eig_eq (y.β t) htm .weak] at heig_w
        rw [hNamed.eig_eq (y.β t) htm .amp] at heig_a
        have hFa_L := (Dyn.VI.refFa_linOpPt_eq hν0 hSt_t x).2.2.2.2.1
        obtain ⟨⟨au₁, au₂, cau⟩, av₁, av₂, cav⟩ := h_aug_cl ν hνI hχ (chartCtx_to_cold hctx) t ht (H_aug_cl t ht_cc)
        have hlin_pt : ∀ (c : ℝ) (f1 f1' f1'' f2 f2' f2'' : ℝ → ℝ) (g1 g2 : ℝ → ℝ),
            ClassicalNeumann f1 f1' f1'' → ClassicalNeumann f2 f2' f2'' →
            linOpPtU ν (y.β t) (fun z => f1 z + c * f2 z) (fun z => g1 z + c * g2 z) x =
              linOpPtU ν (y.β t) f1 g1 x + c * linOpPtU ν (y.β t) f2 g2 x := fun c f1 f1' f1'' f2 f2' f2'' g1 g2 cf1 cf2 => by
          unfold linOpPtU
          have h1 := (ClassicalNeumann.deriv_eq cf1 hx)
          have h2 := (ClassicalNeumann.deriv_eq cf2 hx)
          have h12 := ClassicalNeumann.deriv_eq (ClassicalNeumann.add_mul cf1 cf2 c) hx
          rw [h1.1, h1.2, h2.1, h2.2, h12.1, h12.2]; ring
        let qw := (y.state t).modeQ PF ρ χ F T htm .weak
        let qa := (y.state t).modeQ PF ρ χ F T htm .amp
        have hsub1 : (fun z => (y.state t).augUu ν ρ χ F z + (-qw) * (PF.five (y.β t) htm).phiU .weak z) =
            fun z => (y.state t).augUu ν ρ χ F z - qw * (PF.five (y.β t) htm).phiU .weak z := funext fun _ => by ring
        have hsub1v : (fun z => (y.state t).augUv ν ρ χ T z + (-qw) * (PF.five (y.β t) htm).phiV .weak z) =
            fun z => (y.state t).augUv ν ρ χ T z - qw * (PF.five (y.β t) htm).phiV .weak z := funext fun _ => by ring
        have c1u := ClassicalNeumann.add_mul cau hcl_w.1 (-qw)
        have c2u := ClassicalNeumann.add_mul c1u hcl_a.1 (-qa)
        have c3u := ClassicalNeumann.add_mul c2u cfu_t (-kt)
        have e_w := hlin_pt (-qw) _ _ _ _ _ _ ((y.state t).augUv ν ρ χ T) ((PF.five (y.β t) htm).phiV .weak) cau hcl_w.1
        have e_a := hlin_pt (-qa) _ _ _ _ _ _
          (fun z => (y.state t).augUv ν ρ χ T z + (-qw) * (PF.five (y.β t) htm).phiV .weak z)
          ((PF.five (y.β t) htm).phiV .amp) c1u hcl_a.1
        have e_f := hlin_pt (-kt) _ _ _ _ _ _
          (fun z => (y.state t).augUv ν ρ χ T z + (-qw) * (PF.five (y.β t) htm).phiV .weak z +
            (-qa) * (PF.five (y.β t) htm).phiV .amp z)
          (refFaV ν (y.β t)) c2u cfu_t
        have e_W_eq : linOpPtU ν (y.β t) (fun z => ((y.state t).augUu ν ρ χ F z + (-qw) * (PF.five (y.β t) htm).phiU .weak z +
            (-qa) * (PF.five (y.β t) htm).phiU .amp z) + (-kt) * refFaU ν (y.β t) z)
            (fun z => ((y.state t).augUv ν ρ χ T z + (-qw) * (PF.five (y.β t) htm).phiV .weak z +
            (-qa) * (PF.five (y.β t) htm).phiV .amp z) + (-kt) * refFaV ν (y.β t) z) x =
            Jt * linOpPtU ν (y.β t) barWu barWv x := by
          have he1 : (fun z => ((y.state t).augUu ν ρ χ F z + (-qw) * (PF.five (y.β t) htm).phiU .weak z +
              (-qa) * (PF.five (y.β t) htm).phiU .amp z) + (-kt) * refFaU ν (y.β t) z) =
              fun z => Jt * barWu z := funext fun z => by
            dsimp only [barWu]; rw [mul_div_cancel₀ _ hJt_ne]
            change ((y.state t).augUu ν ρ χ F z + (-qw) * (PF.five (y.β t) htm).phiU .weak z +
                (-qa) * (PF.five (y.β t) htm).phiU .amp z) + (-kt) * refFaU ν (y.β t) z =
              ((y.state t).augUu ν ρ χ F z - qw * (PF.five (y.β t) htm).phiU .weak z -
                qa * (PF.five (y.β t) htm).phiU .amp z) - kt * refFaU ν (y.β t) z
            ring
          have he2 : (fun z => ((y.state t).augUv ν ρ χ T z + (-qw) * (PF.five (y.β t) htm).phiV .weak z +
              (-qa) * (PF.five (y.β t) htm).phiV .amp z) + (-kt) * refFaV ν (y.β t) z) =
              fun z => Jt * barWv z := funext fun z => by
            dsimp only [barWv]; rw [mul_div_cancel₀ _ hJt_ne]
            change ((y.state t).augUv ν ρ χ T z + (-qw) * (PF.five (y.β t) htm).phiV .weak z +
                (-qa) * (PF.five (y.β t) htm).phiV .amp z) + (-kt) * refFaV ν (y.β t) z =
              ((y.state t).augUv ν ρ χ T z - qw * (PF.five (y.β t) htm).phiV .weak z -
                qa * (PF.five (y.β t) htm).phiV .amp z) - kt * refFaV ν (y.β t) z
            ring
          rw [he1, he2, Dyn.VIIA.linOpPtU_const_mul]
        rw [e_W_eq] at e_f
        rw [heig_w] at e_w; rw [heig_a] at e_a; rw [hFa_L] at e_f
        change linOpPtU ν (y.β t) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) x =
          Jt * linOpPtU ν (y.β t) barWu barWv x +
          qw * (lamFn .weak (y.β t) * (PF.five (y.β t) htm).phiU .weak x) +
          qa * (lamFn .amp (y.β t) * (PF.five (y.β t) htm).phiU .amp x) +
          kt * (2 * refA ν (y.β t) * refFaU ν (y.β t) x + 2 * refMu ν (y.β t) * refF0U ν (y.β t) x)
        linarith only [e_w, e_a, e_f]
      -- `psiDotFn (augU) = psiDotFn (remR) - qw * psiFn (phiDot .weak) - qa * psiFn (phiDot .amp)`
      have hpsiDot_U : ∀ i : ModeIdx,
          psiDotFn PF (y.β t) i ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) =
            psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T htm) ((y.state t).remRv PF ρ χ F T htm) -
            (y.state t).modeQ PF ρ χ F T htm .weak * (PF.five (y.β t) htm).psiFn i (phiDotU PF (y.β t) .weak) (phiDotV PF (y.β t) .weak) -
            (y.state t).modeQ PF ρ χ F T htm .amp * (PF.five (y.β t) htm).psiFn i (phiDotU PF (y.β t) .amp) (phiDotV PF (y.β t) .amp) := fun i => by
        have hmem_R : ∀ b : ℝ, 0 < b →
            MemLp (fun z => ((y.state t).remRu PF ρ χ F T htm z : ℂ)) 2 (ouMeasure b) ∧
            MemLp (fun z => ((y.state t).remRv PF ρ χ F T htm z : ℂ)) 2 (ouMeasure b) := fun b hb => (hrc_b b hb).1 t ht_cc htm |>.1
        have hmem_φ : ∀ j : ModeIdx, ∀ b : ℝ, 0 < b →
            MemLp (fun z => ((PF.five (y.β t) htm).phiU j z : ℂ)) 2 (ouMeasure b) ∧
            MemLp (fun z => ((PF.five (y.β t) htm).phiV j z : ℂ)) 2 (ouMeasure b) := fun j b hb =>
          ⟨memLp_complex ((h_col_cl (y.β t) htm (H_col_cl t ht_cc) j).1.memLp0 hb),
           memLp_complex ((h_col_cl (y.β t) htm (H_col_cl t ht_cc) j).2.memLp0 hb)⟩
        have hmem_U : ∀ b : ℝ, 0 < b →
            MemLp (fun z => ((y.state t).augUu ν ρ χ F z : ℂ)) 2 (ouMeasure b) ∧
            MemLp (fun z => ((y.state t).augUv ν ρ χ T z : ℂ)) 2 (ouMeasure b) := fun b hb => by
          obtain ⟨⟨_, _, cu⟩, _, _, cv⟩ := h_aug_cl ν hνI hχ (chartCtx_to_cold hctx) t ht (H_aug_cl t ht_cc)
          exact ⟨memLp_complex (cu.memLp0 hb), memLp_complex (cv.memLp0 hb)⟩
        have hbw := hbi_fn t ht_cc htm i .weak
        have hba := hbi_fn t ht_cc htm i .amp
        rw [hpsiDot htm (H_Gs t ht_cc) i (hmem_φ .weak)] at hbw
        rw [hpsiDot htm (H_Gs t ht_cc) i (hmem_φ .amp)] at hba
        rw [hpsiDot htm (H_Gs t ht_cc) i hmem_U, hpsiDot htm (H_Gs t ht_cc) i hmem_R]
        have hU_eq_X2 : toX2 (refA ν (y.β t)) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) =
            toX2 (refA ν (y.β t)) ((y.state t).remRu PF ρ χ F T htm) ((y.state t).remRv PF ρ χ F T htm) +
              (((y.state t).modeQ PF ρ χ F T htm .weak : ℝ) : ℂ) • colIn (PF.five (y.β t) htm) .weak (refA ν (y.β t)) +
              (((y.state t).modeQ PF ρ χ F T htm .amp : ℝ) : ℂ) • colIn (PF.five (y.β t) htm) .amp (refA ν (y.β t)) := by
          have := (hrc_b (refA ν (y.β t)) (PF.coupled (y.β t) htm).ha).1 t ht_cc htm |>.2.2.1
          rw [this]; abel
        rw [hU_eq_X2, map_add, map_add, map_smul, map_smul]
        simp only [Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
        change _ + _ * ((G.psiDot i htm) (toX2 (refA ν (y.β t)) ((PF.five (y.β t) htm).phiU .weak) ((PF.five (y.β t) htm).phiV .weak))).re +
          _ * ((G.psiDot i htm) (toX2 (refA ν (y.β t)) ((PF.five (y.β t) htm).phiU .amp) ((PF.five (y.β t) htm).phiV .amp))).re = _
        rw [hbw, hba]; ring
      -- Put everything together with `ring`!
      rw [hdUu_eq, hL_aug, dqw_eq, dqa_eq, hpsiDot_U .weak, hpsiDot_U .amp]
      unfold dividedH_u' projPhiDotU defectJstU
      simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
      have hWu_def : (y.state t).filtWu PF ρ χ F T htm x =
          (y.state t).augUu ν ρ χ F x - (y.state t).modeQ PF ρ χ F T htm .weak * (PF.five (y.β t) htm).phiU .weak x -
          (y.state t).modeQ PF ρ χ F T htm .amp * (PF.five (y.β t) htm).phiU .amp x - kt * refFaU ν (y.β t) x := rfl
      rw [hWu_def]
      exact alg_pt_U Jt εt et kt k't _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hJt_ne hL_diff hbarK'_eq
    have hpt_V : ∀ x > 0,
        (-(εt / Jt)) * ((y.state t).filtWv PF ρ χ F T htm x) +
        Jt⁻¹ * ((deriv (fun r => (y.state r).augUv ν ρ χ T x) t -
          (deriv (qf .weak) t * (PF.five (y.β t) htm).phiV .weak x +
            (y.state t).modeQ PF ρ χ F T htm .weak * et * phiDotV PF (y.β t) .weak x) -
          (deriv (qf .amp) t * (PF.five (y.β t) htm).phiV .amp x +
            (y.state t).modeQ PF ρ χ F T htm .amp * et * phiDotV PF (y.β t) .amp x)) -
          (k't * refFaV ν (y.β t) x + kt * et * refFaDotV ν (y.β t) x)) =
        (linOpPtV ν (y.β s) barWu barWv x +
          barK * (2 * as * refFaV ν (y.β s) x) -
          (∑ i ∈ centralModes, (Ss.eig i + as) *
            Ss.psiFn i (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
              (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiV i x) -
          ((y.state s).P ν * pinFnAt wPin ν (y.β s) barWu barWv) * refFaV ν (y.β s) x) +
        (dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t htm x +
          defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm x -
          pairDefectE PF ρ χ F T y s₀ s t htm * refFaV ν (y.β s) x) := by
      intro x hx
      have hcut := h_cut_id F₀ T₀ F T τmax y s₀ S hctx H_cut_id t ht x
      have hdUv_eq : deriv (fun r => (y.state r).augUv ν ρ χ T x) t =
          linOpPtV ν (y.β t) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) x +
          εt * (y.state t).augUv ν ρ χ T x + y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x := hcut.2.deriv
      have hL_diff : linOpPtV ν (y.β s) barWu barWv x +
          (((y.state t).a ν - as) * dilOp barWv x +
            ν⁻¹ * ((profEvalE ν (y.β t) x - profEvalE ν (y.β s) x) * barWu x +
              (profEvalE ν (y.β t) x * Dyn.profF ν (y.β t) x - profEvalE ν (y.β s) x * Dyn.profF ν (y.β s) x) * barWv x)) =
          linOpPtV ν (y.β t) barWu barWv x := by
        unfold linOpPtV dilOp profEvalE; dsimp only [as, ChartState.a, ChartTraj.state]; ring
      have hL_aug : linOpPtV ν (y.β t) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) x =
          Jt * linOpPtV ν (y.β t) barWu barWv x +
          (y.state t).modeQ PF ρ χ F T htm .weak * (lamFn .weak (y.β t) * (PF.five (y.β t) htm).phiV .weak x) +
          (y.state t).modeQ PF ρ χ F T htm .amp * (lamFn .amp (y.β t) * (PF.five (y.β t) htm).phiV .amp x) +
          kt * (2 * (y.state t).a ν * refFaV ν (y.β t) x) := by
        have hcl_w := h_col_cl (y.β t) htm (H_col_cl t ht_cc) .weak
        have hcl_a := h_col_cl (y.β t) htm (H_col_cl t ht_cc) .amp
        have heig_w := (phi_linOpPt_eq (PF.five (y.β t) htm) .weak hcl_w.1 hcl_w.2 hx).2
        have heig_a := (phi_linOpPt_eq (PF.five (y.β t) htm) .amp hcl_a.1 hcl_a.2 hx).2
        rw [hNamed.eig_eq (y.β t) htm .weak] at heig_w
        rw [hNamed.eig_eq (y.β t) htm .amp] at heig_a
        have hFa_L := (Dyn.VI.refFa_linOpPt_eq hν0 hSt_t x).2.2.2.2.2
        obtain ⟨⟨au₁, au₂, cau⟩, av₁, av₂, cav⟩ := h_aug_cl ν hνI hχ (chartCtx_to_cold hctx) t ht (H_aug_cl t ht_cc)
        have hlin_pt : ∀ (c : ℝ) (f1 f2 : ℝ → ℝ) (g1 g1' g1'' g2 g2' g2'' : ℝ → ℝ),
            ClassicalNeumann g1 g1' g1'' → ClassicalNeumann g2 g2' g2'' →
            linOpPtV ν (y.β t) (fun z => f1 z + c * f2 z) (fun z => g1 z + c * g2 z) x =
              linOpPtV ν (y.β t) f1 g1 x + c * linOpPtV ν (y.β t) f2 g2 x := fun c f1 f2 g1 g1' g1'' g2 g2' g2'' cg1 cg2 => by
          unfold linOpPtV
          have h1 := (ClassicalNeumann.deriv_eq cg1 hx)
          have h2 := (ClassicalNeumann.deriv_eq cg2 hx)
          have h12 := ClassicalNeumann.deriv_eq (ClassicalNeumann.add_mul cg1 cg2 c) hx
          rw [h1.1, h1.2, h2.1, h2.2, h12.1, h12.2]; ring
        let qw := (y.state t).modeQ PF ρ χ F T htm .weak
        let qa := (y.state t).modeQ PF ρ χ F T htm .amp
        have c1v := ClassicalNeumann.add_mul cav hcl_w.2 (-qw)
        have c2v := ClassicalNeumann.add_mul c1v hcl_a.2 (-qa)
        have e_w := hlin_pt (-qw) ((y.state t).augUu ν ρ χ F) ((PF.five (y.β t) htm).phiU .weak) _ _ _ _ _ _ cav hcl_w.2
        have e_a := hlin_pt (-qa)
          (fun z => (y.state t).augUu ν ρ χ F z + (-qw) * (PF.five (y.β t) htm).phiU .weak z)
          ((PF.five (y.β t) htm).phiU .amp) _ _ _ _ _ _ c1v hcl_a.2
        have e_f := hlin_pt (-kt)
          (fun z => (y.state t).augUu ν ρ χ F z + (-qw) * (PF.five (y.β t) htm).phiU .weak z +
            (-qa) * (PF.five (y.β t) htm).phiU .amp z)
          (refFaU ν (y.β t)) _ _ _ _ _ _ c2v cfv_t
        have e_W_eq : linOpPtV ν (y.β t) (fun z => ((y.state t).augUu ν ρ χ F z + (-qw) * (PF.five (y.β t) htm).phiU .weak z +
            (-qa) * (PF.five (y.β t) htm).phiU .amp z) + (-kt) * refFaU ν (y.β t) z)
            (fun z => ((y.state t).augUv ν ρ χ T z + (-qw) * (PF.five (y.β t) htm).phiV .weak z +
            (-qa) * (PF.five (y.β t) htm).phiV .amp z) + (-kt) * refFaV ν (y.β t) z) x =
            Jt * linOpPtV ν (y.β t) barWu barWv x := by
          have he1 : (fun z => ((y.state t).augUu ν ρ χ F z + (-qw) * (PF.five (y.β t) htm).phiU .weak z +
              (-qa) * (PF.five (y.β t) htm).phiU .amp z) + (-kt) * refFaU ν (y.β t) z) =
              fun z => Jt * barWu z := funext fun z => by
            dsimp only [barWu]; rw [mul_div_cancel₀ _ hJt_ne]
            change ((y.state t).augUu ν ρ χ F z + (-qw) * (PF.five (y.β t) htm).phiU .weak z +
                (-qa) * (PF.five (y.β t) htm).phiU .amp z) + (-kt) * refFaU ν (y.β t) z =
              ((y.state t).augUu ν ρ χ F z - qw * (PF.five (y.β t) htm).phiU .weak z -
                qa * (PF.five (y.β t) htm).phiU .amp z) - kt * refFaU ν (y.β t) z
            ring
          have he2 : (fun z => ((y.state t).augUv ν ρ χ T z + (-qw) * (PF.five (y.β t) htm).phiV .weak z +
              (-qa) * (PF.five (y.β t) htm).phiV .amp z) + (-kt) * refFaV ν (y.β t) z) =
              fun z => Jt * barWv z := funext fun z => by
            dsimp only [barWv]; rw [mul_div_cancel₀ _ hJt_ne]
            change ((y.state t).augUv ν ρ χ T z + (-qw) * (PF.five (y.β t) htm).phiV .weak z +
                (-qa) * (PF.five (y.β t) htm).phiV .amp z) + (-kt) * refFaV ν (y.β t) z =
              ((y.state t).augUv ν ρ χ T z - qw * (PF.five (y.β t) htm).phiV .weak z -
                qa * (PF.five (y.β t) htm).phiV .amp z) - kt * refFaV ν (y.β t) z
            ring
          rw [he1, he2, Dyn.VIIA.linOpPtV_const_mul]
        rw [e_W_eq] at e_f
        rw [heig_w] at e_w; rw [heig_a] at e_a; rw [hFa_L] at e_f
        change linOpPtV ν (y.β t) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) x =
          Jt * linOpPtV ν (y.β t) barWu barWv x +
          qw * (lamFn .weak (y.β t) * (PF.five (y.β t) htm).phiV .weak x) +
          qa * (lamFn .amp (y.β t) * (PF.five (y.β t) htm).phiV .amp x) +
          kt * (2 * refA ν (y.β t) * refFaV ν (y.β t) x)
        linarith only [e_w, e_a, e_f]
      have hpsiDot_U : ∀ i : ModeIdx,
          psiDotFn PF (y.β t) i ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) =
            psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T htm) ((y.state t).remRv PF ρ χ F T htm) -
            (y.state t).modeQ PF ρ χ F T htm .weak * (PF.five (y.β t) htm).psiFn i (phiDotU PF (y.β t) .weak) (phiDotV PF (y.β t) .weak) -
            (y.state t).modeQ PF ρ χ F T htm .amp * (PF.five (y.β t) htm).psiFn i (phiDotU PF (y.β t) .amp) (phiDotV PF (y.β t) .amp) := fun i => by
        have hmem_R : ∀ b : ℝ, 0 < b →
            MemLp (fun z => ((y.state t).remRu PF ρ χ F T htm z : ℂ)) 2 (ouMeasure b) ∧
            MemLp (fun z => ((y.state t).remRv PF ρ χ F T htm z : ℂ)) 2 (ouMeasure b) := fun b hb => (hrc_b b hb).1 t ht_cc htm |>.1
        have hmem_φ : ∀ j : ModeIdx, ∀ b : ℝ, 0 < b →
            MemLp (fun z => ((PF.five (y.β t) htm).phiU j z : ℂ)) 2 (ouMeasure b) ∧
            MemLp (fun z => ((PF.five (y.β t) htm).phiV j z : ℂ)) 2 (ouMeasure b) := fun j b hb =>
          ⟨memLp_complex ((h_col_cl (y.β t) htm (H_col_cl t ht_cc) j).1.memLp0 hb),
           memLp_complex ((h_col_cl (y.β t) htm (H_col_cl t ht_cc) j).2.memLp0 hb)⟩
        have hmem_U : ∀ b : ℝ, 0 < b →
            MemLp (fun z => ((y.state t).augUu ν ρ χ F z : ℂ)) 2 (ouMeasure b) ∧
            MemLp (fun z => ((y.state t).augUv ν ρ χ T z : ℂ)) 2 (ouMeasure b) := fun b hb => by
          obtain ⟨⟨_, _, cu⟩, _, _, cv⟩ := h_aug_cl ν hνI hχ (chartCtx_to_cold hctx) t ht (H_aug_cl t ht_cc)
          exact ⟨memLp_complex (cu.memLp0 hb), memLp_complex (cv.memLp0 hb)⟩
        have hbw := hbi_fn t ht_cc htm i .weak
        have hba := hbi_fn t ht_cc htm i .amp
        rw [hpsiDot htm (H_Gs t ht_cc) i (hmem_φ .weak)] at hbw
        rw [hpsiDot htm (H_Gs t ht_cc) i (hmem_φ .amp)] at hba
        rw [hpsiDot htm (H_Gs t ht_cc) i hmem_U, hpsiDot htm (H_Gs t ht_cc) i hmem_R]
        have hU_eq_X2 : toX2 (refA ν (y.β t)) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) =
            toX2 (refA ν (y.β t)) ((y.state t).remRu PF ρ χ F T htm) ((y.state t).remRv PF ρ χ F T htm) +
              (((y.state t).modeQ PF ρ χ F T htm .weak : ℝ) : ℂ) • colIn (PF.five (y.β t) htm) .weak (refA ν (y.β t)) +
              (((y.state t).modeQ PF ρ χ F T htm .amp : ℝ) : ℂ) • colIn (PF.five (y.β t) htm) .amp (refA ν (y.β t)) := by
          have := (hrc_b (refA ν (y.β t)) (PF.coupled (y.β t) htm).ha).1 t ht_cc htm |>.2.2.1
          rw [this]; abel
        rw [hU_eq_X2, map_add, map_add, map_smul, map_smul]
        simp only [Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
        change _ + _ * ((G.psiDot i htm) (toX2 (refA ν (y.β t)) ((PF.five (y.β t) htm).phiU .weak) ((PF.five (y.β t) htm).phiV .weak))).re +
          _ * ((G.psiDot i htm) (toX2 (refA ν (y.β t)) ((PF.five (y.β t) htm).phiU .amp) ((PF.five (y.β t) htm).phiV .amp))).re = _
        rw [hbw, hba]; ring
      rw [hdUv_eq, hL_aug, dqw_eq, dqa_eq, hpsiDot_U .weak, hpsiDot_U .amp]
      unfold dividedH_v' projPhiDotV defectJstV
      simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
      have hWv_def : (y.state t).filtWv PF ρ χ F T htm x =
          (y.state t).augUv ν ρ χ T x - (y.state t).modeQ PF ρ χ F T htm .weak * (PF.five (y.β t) htm).phiV .weak x -
          (y.state t).modeQ PF ρ χ F T htm .amp * (PF.five (y.β t) htm).phiV .amp x - kt * refFaV ν (y.β t) x := rfl
      rw [hWv_def]
      exact alg_pt_V Jt εt et kt k't _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hJt_ne hL_diff hbarK'_eq
    -- Rewrite both sides of Component 1 into `toX2 as (...) (...)` and apply `toLpOU_eq_of_ae_pos`!
    have hrefCol_eq : ∀ β' : ℝ, refColAt ν β' as = toX2 as (refFaU ν β') (refFaV ν β') := fun β' => by
      unfold refColAt R10.refCol toX2 refFaU refFaV
      exact Prod.ext (by simp) (by simp)
    have hL_toX2 : ((-(εt / Jt) : ℝ) : ℂ) • toX2 as ((y.state t).filtWu PF ρ χ F T htm) ((y.state t).filtWv PF ρ χ F T htm) +
        ((Jt⁻¹ : ℝ) : ℂ) • ((toX2 as (fun x => deriv (fun r => (y.state r).augUu ν ρ χ F x) t)
            (fun x => deriv (fun r => (y.state r).augUv ν ρ χ T x) t) -
          (((deriv (qf .weak) t : ℝ) : ℂ) • colIn (PF.five (y.β t) htm) .weak as +
            (((y.state t).modeQ PF ρ χ F T htm .weak * et : ℝ) : ℂ) •
              toX2 as (phiDotU PF (y.β t) .weak) (phiDotV PF (y.β t) .weak)) -
          (((deriv (qf .amp) t : ℝ) : ℂ) • colIn (PF.five (y.β t) htm) .amp as +
            (((y.state t).modeQ PF ρ χ F T htm .amp * et : ℝ) : ℂ) •
              toX2 as (phiDotU PF (y.β t) .amp) (phiDotV PF (y.β t) .amp))) -
          (((k't : ℝ) : ℂ) • refColAt ν (y.β t) as +
            ((kt * et : ℝ) : ℂ) • toX2 as (refFaDotU ν (y.β t)) (refFaDotV ν (y.β t)))) =
        toX2 as
          (fun x => (-(εt / Jt)) * ((y.state t).filtWu PF ρ χ F T htm x) +
            Jt⁻¹ * ((deriv (fun r => (y.state r).augUu ν ρ χ F x) t -
              (deriv (qf .weak) t * (PF.five (y.β t) htm).phiU .weak x +
                (y.state t).modeQ PF ρ χ F T htm .weak * et * phiDotU PF (y.β t) .weak x) -
              (deriv (qf .amp) t * (PF.five (y.β t) htm).phiU .amp x +
                (y.state t).modeQ PF ρ χ F T htm .amp * et * phiDotU PF (y.β t) .amp x)) -
              (k't * refFaU ν (y.β t) x + kt * et * refFaDotU ν (y.β t) x)))
          (fun x => (-(εt / Jt)) * ((y.state t).filtWv PF ρ χ F T htm x) +
            Jt⁻¹ * ((deriv (fun r => (y.state r).augUv ν ρ χ T x) t -
              (deriv (qf .weak) t * (PF.five (y.β t) htm).phiV .weak x +
                (y.state t).modeQ PF ρ χ F T htm .weak * et * phiDotV PF (y.β t) .weak x) -
              (deriv (qf .amp) t * (PF.five (y.β t) htm).phiV .amp x +
                (y.state t).modeQ PF ρ χ F T htm .amp * et * phiDotV PF (y.β t) .amp x)) -
              (k't * refFaV ν (y.β t) x + kt * et * refFaDotV ν (y.β t) x))) := by
      have mW := (hrc_as t ht_cc htm).2.1
      rw [hrefCol_eq (y.β t)]
      unfold colIn
      rw [smul_toX2_real _ mW.1 mW.2,
        smul_toX2_real _ (mφt .weak).1 (mφt .weak).2, smul_toX2_real _ (mφd .weak).1 (mφd .weak).2,
        smul_toX2_real _ (mφt .amp).1 (mφt .amp).2, smul_toX2_real _ (mφd .amp).1 (mφd .amp).2,
        smul_toX2_real _ mFat.1 mFat.2, smul_toX2_real _ mFad.1 mFad.2]
      have mw1 := memLp_real_mul (deriv (qf .weak) t) (mφt .weak).1
      have mw2 := memLp_real_mul (deriv (qf .weak) t) (mφt .weak).2
      have mwd1 := memLp_real_mul ((y.state t).modeQ PF ρ χ F T htm .weak * et) (mφd .weak).1
      have mwd2 := memLp_real_mul ((y.state t).modeQ PF ρ χ F T htm .weak * et) (mφd .weak).2
      have ma1 := memLp_real_mul (deriv (qf .amp) t) (mφt .amp).1
      have ma2 := memLp_real_mul (deriv (qf .amp) t) (mφt .amp).2
      have mad1 := memLp_real_mul ((y.state t).modeQ PF ρ χ F T htm .amp * et) (mφd .amp).1
      have mad2 := memLp_real_mul ((y.state t).modeQ PF ρ χ F T htm .amp * et) (mφd .amp).2
      have mk1 := memLp_real_mul k't mFat.1
      have mk2 := memLp_real_mul k't mFat.2
      have mkd1 := memLp_real_mul (kt * et) mFad.1
      have mkd2 := memLp_real_mul (kt * et) mFad.2
      rw [add_toX2_real mw1 mw2 mwd1 mwd2, add_toX2_real ma1 ma2 mad1 mad2, add_toX2_real mk1 mk2 mkd1 mkd2]
      have mS1u := memLp_real_add mw1 mwd1
      have mS1v := memLp_real_add mw2 mwd2
      have mS2u := memLp_real_add ma1 mad1
      have mS2v := memLp_real_add ma2 mad2
      have mS3u := memLp_real_add mk1 mkd1
      have mS3v := memLp_real_add mk2 mkd2
      rw [sub_toX2_real m_dU.1 m_dU.2 mS1u mS1v]
      have mD1u := memLp_real_sub m_dU.1 mS1u
      have mD1v := memLp_real_sub m_dU.2 mS1v
      rw [sub_toX2_real mD1u mD1v mS2u mS2v]
      have mD2u := memLp_real_sub mD1u mS2u
      have mD2v := memLp_real_sub mD1v mS2v
      rw [sub_toX2_real mD2u mD2v mS3u mS3v]
      have mD3u := memLp_real_sub mD2u mS3u
      have mD3v := memLp_real_sub mD2v mS3v
      rw [smul_toX2_real Jt⁻¹ mD3u mD3v]
      have mL1u := memLp_real_mul (-(εt / Jt)) mW.1
      have mL1v := memLp_real_mul (-(εt / Jt)) mW.2
      have mL2u := memLp_real_mul Jt⁻¹ mD3u
      have mL2v := memLp_real_mul Jt⁻¹ mD3v
      exact add_toX2_real mL1u mL1v mL2u mL2v
    have hR_toX2 :
        (toX2 as (linOpPtU ν (y.β s) barWu barWv) (linOpPtV ν (y.β s) barWu barWv) +
          (barK : ℂ) • (((2 * as : ℝ) : ℂ) • refColAt ν (y.β s) as +
            ((2 * (y.state s).mu ν : ℝ) : ℂ) • FimiTwo.refF0At ν (y.β s) as) -
          toX2 as
            (fun x => ∑ i ∈ centralModes, (Ss.eig i + as) *
              Ss.psiFn i (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiU i x)
            (fun x => ∑ i ∈ centralModes, (Ss.eig i + as) *
              Ss.psiFn i (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiV i x) -
          (((y.state s).P ν * pinFnAt wPin ν (y.β s) barWu barWv : ℝ) : ℂ) • refColAt ν (y.β s) as) +
        (frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm).1 =
        toX2 as
          (fun x => (linOpPtU ν (y.β s) barWu barWv x +
            barK * (2 * as * refFaU ν (y.β s) x + 2 * (y.state s).mu ν * refF0U ν (y.β s) x) -
            (∑ i ∈ centralModes, (Ss.eig i + as) *
              Ss.psiFn i (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiU i x) -
            ((y.state s).P ν * pinFnAt wPin ν (y.β s) barWu barWv) * refFaU ν (y.β s) x) +
            (dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t htm x +
              defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm x -
              pairDefectE PF ρ χ F T y s₀ s t htm * refFaU ν (y.β s) x))
          (fun x => (linOpPtV ν (y.β s) barWu barWv x +
            barK * (2 * as * refFaV ν (y.β s) x) -
            (∑ i ∈ centralModes, (Ss.eig i + as) *
              Ss.psiFn i (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiV i x) -
            ((y.state s).P ν * pinFnAt wPin ν (y.β s) barWu barWv) * refFaV ν (y.β s) x) +
            (dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t htm x +
              defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm x -
              pairDefectE PF ρ χ F T y s₀ s t htm * refFaV ν (y.β s) x)) := by
      have m0 : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure as) :=
        (MemLp.zero (p := 2) (μ := ouMeasure as)).ae_eq (Eventually.of_forall fun _ => by simp only [Pi.zero_apply, Complex.ofReal_zero])
      have hF0_eq : FimiTwo.refF0At ν (y.β s) as = toX2 as (refF0U ν (y.β s)) (fun _ => 0) := by
        unfold FimiTwo.refF0At toX2 refF0U
        refine Prod.ext rfl ?_
        rw [R10.toLpOU_eq_of_memLp m0]
        apply Lp.ext
        filter_upwards [Lp.coeFn_zero ℂ 2 (ouMeasure as), m0.coeFn_toLp] with x h1 h2
        rw [h1, h2, Pi.zero_apply, Complex.ofReal_zero]
      have hG1 : (frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm).1 =
          toX2 as (fun x => dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t htm x +
              defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm x -
              pairDefectE PF ρ χ F T y s₀ s t htm * refFaU ν (y.β s) x)
            (fun x => dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t htm x +
              defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm x -
              pairDefectE PF ρ χ F T y s₀ s t htm * refFaV ν (y.β s) x) := by
        unfold frozenForcingF'
        dsimp only
        change toX2 as _ _ - ((pairDefectE PF ρ χ F T y s₀ s t htm : ℝ) : ℂ) • refColAt ν (y.β s) as = _
        have mHJu := memLp_real_add m_divH.1 m_Jst.1
        have mHJv := memLp_real_add m_divH.2 m_Jst.2
        have mEF1 := memLp_real_mul (pairDefectE PF ρ χ F T y s₀ s t htm) mFas.1
        have mEF2 := memLp_real_mul (pairDefectE PF ρ χ F T y s₀ s t htm) mFas.2
        rw [hrefCol_eq (y.β s), smul_toX2_real _ mFas.1 mFas.2]
        exact sub_toX2_real mHJu mHJv mEF1 mEF2
      rw [hF0_eq, hG1, hrefCol_eq (y.β s)]
      rw [smul_toX2_real (2 * as) mFas.1 mFas.2, smul_toX2_real (2 * (y.state s).mu ν) mF0s m0]
      have m2a1 := memLp_real_mul (2 * as) mFas.1
      have m2a2 := memLp_real_mul (2 * as) mFas.2
      have m2μ1 := memLp_real_mul (2 * (y.state s).mu ν) mF0s
      have m2μ2 := memLp_real_mul (2 * (y.state s).mu ν) m0
      rw [add_toX2_real m2a1 m2a2 m2μ1 m2μ2]
      have m2s1 := memLp_real_add m2a1 m2μ1
      have m2s2 := memLp_real_add m2a2 m2μ2
      rw [smul_toX2_real barK m2s1 m2s2]
      have mk2s1 := memLp_real_mul barK m2s1
      have mk2s2 := memLp_real_mul barK m2s2
      rw [add_toX2_real mLWu mLWv mk2s1 mk2s2]
      have mC3u : MemLp (fun x => ((∑ i ∈ centralModes, (Ss.eig i + as) *
          Ss.psiFn i (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
            (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiU i x : ℝ) : ℂ)) 2 (ouMeasure as) := by
        simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
        exact memLp_real_add (memLp_real_mul _ (mφs .weak).1) (memLp_real_mul _ (mφs .amp).1)
      have mC3v : MemLp (fun x => ((∑ i ∈ centralModes, (Ss.eig i + as) *
          Ss.psiFn i (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
            (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiV i x : ℝ) : ℂ)) 2 (ouMeasure as) := by
        simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
        exact memLp_real_add (memLp_real_mul _ (mφs .weak).2) (memLp_real_mul _ (mφs .amp).2)
      have mA1u := memLp_real_add mLWu mk2s1
      have mA1v := memLp_real_add mLWv mk2s2
      rw [sub_toX2_real mA1u mA1v mC3u mC3v]
      have mA2u := memLp_real_sub mA1u mC3u
      have mA2v := memLp_real_sub mA1v mC3v
      rw [smul_toX2_real _ mFas.1 mFas.2]
      have mP1 := memLp_real_mul ((y.state s).P ν * pinFnAt wPin ν (y.β s) barWu barWv) mFas.1
      have mP2 := memLp_real_mul ((y.state s).P ν * pinFnAt wPin ν (y.β s) barWu barWv) mFas.2
      rw [sub_toX2_real mA2u mA2v mP1 mP2]
      have mA3u := memLp_real_sub mA2u mP1
      have mA3v := memLp_real_sub mA2v mP2
      have mG1u := memLp_real_sub (memLp_real_add m_divH.1 m_Jst.1)
        (memLp_real_mul (pairDefectE PF ρ χ F T y s₀ s t htm) mFas.1)
      have mG1v := memLp_real_sub (memLp_real_add m_divH.2 m_Jst.2)
        (memLp_real_mul (pairDefectE PF ρ χ F T y s₀ s t htm) mFas.2)
      rw [add_toX2_real mA3u mA3v mG1u mG1v]
      unfold toX2
      refine Prod.ext rfl ?_
      dsimp only; congr 1; funext x; push_cast; ring
    have mW_t := (hrc_as t ht_cc htm).2.1
    have m_lhs_u := memLp_real_add (memLp_real_mul (-(εt / Jt)) mW_t.1)
      (memLp_real_mul Jt⁻¹ (memLp_real_sub (memLp_real_sub (memLp_real_sub m_dU.1
        (memLp_real_add (memLp_real_mul (deriv (qf .weak) t) (mφt .weak).1)
          (memLp_real_mul ((y.state t).modeQ PF ρ χ F T htm .weak * et) (mφd .weak).1)))
        (memLp_real_add (memLp_real_mul (deriv (qf .amp) t) (mφt .amp).1)
          (memLp_real_mul ((y.state t).modeQ PF ρ χ F T htm .amp * et) (mφd .amp).1)))
        (memLp_real_add (memLp_real_mul k't mFat.1) (memLp_real_mul (kt * et) mFad.1))))
    have m_lhs_v := memLp_real_add (memLp_real_mul (-(εt / Jt)) mW_t.2)
      (memLp_real_mul Jt⁻¹ (memLp_real_sub (memLp_real_sub (memLp_real_sub m_dU.2
        (memLp_real_add (memLp_real_mul (deriv (qf .weak) t) (mφt .weak).2)
          (memLp_real_mul ((y.state t).modeQ PF ρ χ F T htm .weak * et) (mφd .weak).2)))
        (memLp_real_add (memLp_real_mul (deriv (qf .amp) t) (mφt .amp).2)
          (memLp_real_mul ((y.state t).modeQ PF ρ χ F T htm .amp * et) (mφd .amp).2)))
        (memLp_real_add (memLp_real_mul k't mFat.2) (memLp_real_mul (kt * et) mFad.2))))
    have mC3u_r : MemLp (fun x => ((∑ i ∈ centralModes, (Ss.eig i + as) *
        Ss.psiFn i (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
          (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiU i x : ℝ) : ℂ)) 2 (ouMeasure as) := by
      simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
      exact memLp_real_add (memLp_real_mul _ (mφs .weak).1) (memLp_real_mul _ (mφs .amp).1)
    have mC3v_r : MemLp (fun x => ((∑ i ∈ centralModes, (Ss.eig i + as) *
        Ss.psiFn i (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
          (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiV i x : ℝ) : ℂ)) 2 (ouMeasure as) := by
      simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
      exact memLp_real_add (memLp_real_mul _ (mφs .weak).2) (memLp_real_mul _ (mφs .amp).2)
    have m_rhs_u := memLp_real_add
      (memLp_real_sub (memLp_real_sub (memLp_real_add mLWu
        (memLp_real_mul barK (memLp_real_add (memLp_real_mul (2 * as) mFas.1) (memLp_real_mul (2 * (y.state s).mu ν) mF0s)))) mC3u_r)
        (memLp_real_mul ((y.state s).P ν * pinFnAt wPin ν (y.β s) barWu barWv) mFas.1))
      (memLp_real_sub (memLp_real_add m_divH.1 m_Jst.1)
        (memLp_real_mul (pairDefectE PF ρ χ F T y s₀ s t htm) mFas.1))
    have m_rhs_v := memLp_real_add
      (memLp_real_sub (memLp_real_sub (memLp_real_add mLWv
        (memLp_real_mul barK (memLp_real_mul (2 * as) mFas.2))) mC3v_r)
        (memLp_real_mul ((y.state s).P ν * pinFnAt wPin ν (y.β s) barWu barWv) mFas.2))
      (memLp_real_sub (memLp_real_add m_divH.2 m_Jst.2)
        (memLp_real_mul (pairDefectE PF ρ χ F T y s₀ s t htm) mFas.2))
    refine ⟨hd_bar_clean.congr_deriv ?_, hd_bar_clean.deriv, m_divH.1, m_divH.2, m_Jst.1, m_Jst.2⟩
    refine Prod.ext ?_ ?_
    · dsimp only [Gf]; rw [dite_eq_left htm, haug_exp]
      change _ = _ + (frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm).1
      rw [hDW_eq, hDFs_eq, hcen_eq, hL_toX2, hR_toX2]
      exact Prod.ext (toLpOU_eq_of_ae_pos m_lhs_u m_rhs_u hpt_U) (toLpOU_eq_of_ae_pos m_lhs_v m_rhs_v hpt_V)
    · dsimp only [Gf]; rw [dite_eq_left htm, haug_exp]
      show (((k't - εt * kt) / Jt : ℝ) : ℂ) =
        (((y.state s).P ν * pinFnAt wPin ν (y.β s) barWu barWv : ℝ) : ℂ) +
          ((pairDefectE PF ρ χ F T y s₀ s t htm : ℝ) : ℂ)
      rw [← Complex.ofReal_add, hbarK'_eq]
  -- Step 4: `ContinuousOn Gf (Ioo s₀ S)` via `Gf t = deriv barState t - Ss.augLinOp ⟨barState t, hxD t ht⟩`!
  have hG_cont : ContinuousOn Gf (Ioo s₀ S) := by
    have hderiv_cont : ContinuousOn (deriv barState) (Ioo s₀ S) := by
      have sub := Ioo_subset_Icc_self (a := s₀) (b := S)
      have c1 : ContinuousOn (fun t => ((-( (y.state t).eps ν ρ / y.factorJ ν ρ s₀ t) : ℝ) : ℂ)) (Ioo s₀ S) :=
        Complex.continuous_ofReal.comp_continuousOn (((cε.mono sub).div (hJ_cont.mono sub) fun t _ => (hJ_pos t).ne').neg)
      have cJi : ContinuousOn (fun t => (((y.factorJ ν ρ s₀ t)⁻¹ : ℝ) : ℂ)) (Ioo s₀ S) :=
        Complex.continuous_ofReal.comp_continuousOn ((hJ_cont.mono sub).inv₀ fun t _ => (hJ_pos t).ne')
      have c_dU : ContinuousOn (fun t => toX2 as (fun x => deriv (fun r => (y.state r).augUu ν ρ χ F x) t)
          (fun x => deriv (fun r => (y.state r).augUv ν ρ χ T x) t)) (Ioo s₀ S) := fun t ht =>
        (h_aug_C1 hχ hctx H_aug t ht as has).2.1.continuousWithinAt
      have c_φ : ∀ i : ModeIdx, ContinuousOn (fun t => if ht : βmin ≤ y.β t then colIn (PF.five (y.β t) ht) i as else 0)
          (Ioo s₀ S) := fun i t ht =>
        ((hphi_C1 as has i (y.β t) (H_pC1 t (sub ht))).1.continuousAt.comp_continuousWithinAt
          (hctx.cont_β.mono sub t ht))
      have c_φd : ∀ i : ModeIdx, ContinuousOn (fun t => toX2 as (phiDotU PF (y.β t) i) (phiDotV PF (y.β t) i))
          (Ioo s₀ S) := fun i t ht =>
        ((hphi_C1 as has i (y.β t) (H_pC1 t (sub ht))).2.1.comp_continuousWithinAt
          (hctx.cont_β.mono sub t ht))
      have c_F : ContinuousOn (fun t => refColAt ν (y.β t) as) (Ioo s₀ S) := fun t ht =>
        ((h_sc_col as has (y.β t) (H_sc_col t (sub ht))).1.continuousAt.comp_continuousWithinAt
          (hctx.cont_β.mono sub t ht))
      have c_Fd : ContinuousOn (fun t => toX2 as (refFaDotU ν (y.β t)) (refFaDotV ν (y.β t))) (Ioo s₀ S) := fun t ht =>
        ((h_sc_col as has (y.β t) (H_sc_col t (sub ht))).2.comp_continuousWithinAt
          (hctx.cont_β.mono sub t ht))
      let qf : ModeIdx → ℝ → ℝ := fun i r =>
        if hr : βmin ≤ y.β r then (y.state r).modeQ PF ρ χ F T hr i else 0
      have c_qw := (hmQ .weak).1.mono sub
      have c_qa := (hmQ .amp).1.mono sub
      have c_dqw := (hmQ .weak).2.2
      have c_dqa := (hmQ .amp).2.2
      have c_R : ContinuousOn (fun t =>
          toX2 as (fun x => deriv (fun r => (y.state r).augUu ν ρ χ F x) t)
            (fun x => deriv (fun r => (y.state r).augUv ν ρ χ T x) t) -
          (((deriv (qf .weak) t : ℝ) : ℂ) • (if ht : βmin ≤ y.β t then colIn (PF.five (y.β t) ht) .weak as else 0) +
            ((qf .weak t * (y.state t).speedE ν ρ : ℝ) : ℂ) • toX2 as (phiDotU PF (y.β t) .weak) (phiDotV PF (y.β t) .weak)) -
          (((deriv (qf .amp) t : ℝ) : ℂ) • (if ht : βmin ≤ y.β t then colIn (PF.five (y.β t) ht) .amp as else 0) +
            ((qf .amp t * (y.state t).speedE ν ρ : ℝ) : ℂ) • toX2 as (phiDotU PF (y.β t) .amp) (phiDotV PF (y.β t) .amp)))
          (Ioo s₀ S) :=
        (c_dU.sub (((Complex.continuous_ofReal.comp_continuousOn c_dqw).smul (c_φ .weak)).add
          ((Complex.continuous_ofReal.comp_continuousOn (c_qw.mul (ce.mono sub))).smul (c_φd .weak)))).sub
          (((Complex.continuous_ofReal.comp_continuousOn c_dqa).smul (c_φ .amp)).add
            ((Complex.continuous_ofReal.comp_continuousOn (c_qa.mul (ce.mono sub))).smul (c_φd .amp)))
      have c_W : ContinuousOn (fun t =>
          (toX2 as (fun x => deriv (fun r => (y.state r).augUu ν ρ χ F x) t)
            (fun x => deriv (fun r => (y.state r).augUv ν ρ χ T x) t) -
          (((deriv (qf .weak) t : ℝ) : ℂ) • (if ht : βmin ≤ y.β t then colIn (PF.five (y.β t) ht) .weak as else 0) +
            ((qf .weak t * (y.state t).speedE ν ρ : ℝ) : ℂ) • toX2 as (phiDotU PF (y.β t) .weak) (phiDotV PF (y.β t) .weak)) -
          (((deriv (qf .amp) t : ℝ) : ℂ) • (if ht : βmin ≤ y.β t then colIn (PF.five (y.β t) ht) .amp as else 0) +
            ((qf .amp t * (y.state t).speedE ν ρ : ℝ) : ℂ) • toX2 as (phiDotU PF (y.β t) .amp) (phiDotV PF (y.β t) .amp))) -
          (((derivWithin y.k (Icc s₀ S) t : ℝ) : ℂ) • refColAt ν (y.β t) as +
            ((y.k t * (y.state t).speedE ν ρ : ℝ) : ℂ) • toX2 as (refFaDotU ν (y.β t)) (refFaDotV ν (y.β t))))
          (Ioo s₀ S) :=
        c_R.sub (((Complex.continuous_ofReal.comp_continuousOn (hdk_cont.mono sub)).smul c_F).add
          ((Complex.continuous_ofReal.comp_continuousOn ((hk_cont.mono sub).mul (ce.mono sub))).smul c_Fd))
      have c_comp1 : ContinuousOn (fun t =>
          ((-( (y.state t).eps ν ρ / y.factorJ ν ρ s₀ t) : ℝ) : ℂ) •
            (if ht : βmin ≤ y.β t then
              toX2 as ((y.state t).filtWu PF ρ χ F T ht) ((y.state t).filtWv PF ρ χ F T ht)
            else 0) +
          (((y.factorJ ν ρ s₀ t)⁻¹ : ℝ) : ℂ) •
            ((toX2 as (fun x => deriv (fun r => (y.state r).augUu ν ρ χ F x) t)
                (fun x => deriv (fun r => (y.state r).augUv ν ρ χ T x) t) -
              (((deriv (qf .weak) t : ℝ) : ℂ) • (if ht : βmin ≤ y.β t then colIn (PF.five (y.β t) ht) .weak as else 0) +
                ((qf .weak t * (y.state t).speedE ν ρ : ℝ) : ℂ) • toX2 as (phiDotU PF (y.β t) .weak) (phiDotV PF (y.β t) .weak)) -
              (((deriv (qf .amp) t : ℝ) : ℂ) • (if ht : βmin ≤ y.β t then colIn (PF.five (y.β t) ht) .amp as else 0) +
                ((qf .amp t * (y.state t).speedE ν ρ : ℝ) : ℂ) • toX2 as (phiDotU PF (y.β t) .amp) (phiDotV PF (y.β t) .amp))) -
              (((derivWithin y.k (Icc s₀ S) t : ℝ) : ℂ) • refColAt ν (y.β t) as +
                ((y.k t * (y.state t).speedE ν ρ : ℝ) : ℂ) • toX2 as (refFaDotU ν (y.β t)) (refFaDotV ν (y.β t))))) (Ioo s₀ S) :=
        (c1.smul (cW_as.mono sub)).add (cJi.smul c_W)
      have c_comp2 : ContinuousOn (fun t =>
          (((derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t) / y.factorJ ν ρ s₀ t : ℝ) : ℂ)) (Ioo s₀ S) :=
        Complex.continuous_ofReal.comp_continuousOn
          (((hdk_cont.mono sub).sub ((cε.mono sub).mul (hk_cont.mono sub))).div (hJ_cont.mono sub) fun t _ => (hJ_pos t).ne')
      refine (c_comp1.prodMk c_comp2).congr fun t ht => ?_
      have htm := H_min t (sub ht)
      rw [(hbar_deriv t ht).2.1]
      simp only [qf, dite_eq_left htm]
    -- `ContinuousOn (fun t => Ss.augLinOp ⟨barState t, _⟩) (Ioo s₀ S)`
    have hL_cont : ContinuousOn (fun t =>
        if ht : t ∈ Ioo s₀ S then Ss.augLinOp ⟨barState t, hxD t ht⟩ else 0) (Ioo s₀ S) := by
      have sub := Ioo_subset_Icc_self (a := s₀) (b := S)
      obtain ⟨cLV, hLV_eq⟩ := h_lV hχ hctx H_lV (y.β s) (H_lV s hs_cc) Ds
      have cLFa : ContinuousOn (fun t => toX2 as (linOpPtU ν (y.β s) (refFaU ν (y.β t)) (refFaV ν (y.β t)))
          (linOpPtV ν (y.β s) (refFaU ν (y.β t)) (refFaV ν (y.β t)))) (Ioo s₀ S) := fun t ht =>
        ((h_lFa (y.β s) (H_lFa s hs_cc) Ds (y.β t) (H_lFa t (sub ht))).1.comp_continuousWithinAt
          (hctx.cont_β.mono sub t ht))
      have cLφ : ∀ i : ModeIdx, ContinuousOn (fun t => if h : βmin ≤ y.β t then
          toX2 as (linOpPtU ν (y.β s) ((PF.five (y.β t) h).phiU i) ((PF.five (y.β t) h).phiV i))
            (linOpPtV ν (y.β s) ((PF.five (y.β t) h).phiU i) ((PF.five (y.β t) h).phiV i)) else 0) (Ioo s₀ S) :=
        fun i t ht =>
          ((hlinOp_φ (y.β s) hβs (H_lφ s hs_cc) i (y.β t) (H_lφ t (sub ht))).1.comp_continuousWithinAt
            (hctx.cont_β.mono sub t ht))
      have cJi : ContinuousOn (fun t => (((y.factorJ ν ρ s₀ t)⁻¹ : ℝ) : ℂ)) (Ioo s₀ S) :=
        Complex.continuous_ofReal.comp_continuousOn ((hJ_cont.mono sub).inv₀ fun t _ => (hJ_pos t).ne')
      let qf : ModeIdx → ℝ → ℝ := fun i r =>
        if hr : βmin ≤ y.β r then (y.state r).modeQ PF ρ χ F T hr i else 0
      -- Explicit linear expression for `Ds.linOp (barState t).1`
      let LbarW : ℝ → H2Space as := fun t =>
        (((y.factorJ ν ρ s₀ t)⁻¹ : ℝ) : ℂ) •
          ((toX2 as (linOpPtU ν (y.β s) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T))
              (linOpPtV ν (y.β s) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T)) +
            (((y.state t).b : ℝ) : ℂ) • toX2 as (linOpPtU ν (y.β s) (refFaU ν (y.β t)) (refFaV ν (y.β t)))
              (linOpPtV ν (y.β s) (refFaU ν (y.β t)) (refFaV ν (y.β t)))) -
            ((qf .weak t : ℝ) : ℂ) • (if h : βmin ≤ y.β t then
              toX2 as (linOpPtU ν (y.β s) ((PF.five (y.β t) h).phiU .weak) ((PF.five (y.β t) h).phiV .weak))
                (linOpPtV ν (y.β s) ((PF.five (y.β t) h).phiU .weak) ((PF.five (y.β t) h).phiV .weak)) else 0) -
            ((qf .amp t : ℝ) : ℂ) • (if h : βmin ≤ y.β t then
              toX2 as (linOpPtU ν (y.β s) ((PF.five (y.β t) h).phiU .amp) ((PF.five (y.β t) h).phiV .amp))
                (linOpPtV ν (y.β s) ((PF.five (y.β t) h).phiU .amp) ((PF.five (y.β t) h).phiV .amp)) else 0) -
            ((y.k t : ℝ) : ℂ) • toX2 as (linOpPtU ν (y.β s) (refFaU ν (y.β t)) (refFaV ν (y.β t)))
              (linOpPtV ν (y.β s) (refFaU ν (y.β t)) (refFaV ν (y.β t))))
      have c_LbarW : ContinuousOn LbarW (Ioo s₀ S) :=
        cJi.smul ((((cLV.add ((Complex.continuous_ofReal.comp_continuousOn (cb.mono sub)).smul cLFa)).sub
          ((Complex.continuous_ofReal.comp_continuousOn ((hmQ .weak).1.mono sub)).smul (cLφ .weak))).sub
          ((Complex.continuous_ofReal.comp_continuousOn ((hmQ .amp).1.mono sub)).smul (cLφ .amp))).sub
          ((Complex.continuous_ofReal.comp_continuousOn (hk_cont.mono sub)).smul cLFa))
      have c_bar1 : ContinuousOn (fun t => (barState t).1) (Ioo s₀ S) :=
        continuous_fst.comp_continuousOn (hbar_cont_Icc.mono sub)
      have c_bar2 : ContinuousOn (fun t => (barState t).2) (Ioo s₀ S) :=
        continuous_snd.comp_continuousOn (hbar_cont_Icc.mono sub)
      have c_cen : ContinuousOn (fun t => Exact.cenOp Ss ((barState t).1 + (barState t).2 • refColAt ν (y.β s) as))
          (Ioo s₀ S) := by
        have hce : (fun t => Exact.cenOp Ss ((barState t).1 + (barState t).2 • refColAt ν (y.β s) as)) =
            fun t => -(artificialPerturb Ds.res 0 Ss.centralRad (as : ℂ) ((barState t).1 + (barState t).2 • refColAt ν (y.β s) as)) :=
          funext fun t => Exact.cenOp_eq Ss _
        rw [hce]
        exact ((artificialPerturb Ds.res 0 Ss.centralRad (as : ℂ)).continuous.comp_continuousOn
          (c_bar1.add (c_bar2.smul continuousOn_const))).neg
      have c_ell : ContinuousOn (fun t => ((Dyn.refP ν (y.β s) : ℂ) * Ss.ellCLM (barState t).1)) (Ioo s₀ S) :=
        continuousOn_const.mul (Ss.ellCLM.continuous.comp_continuousOn c_bar1)
      have c_tot : ContinuousOn (fun t =>
          (LbarW t + (barState t).2 • Ds.linOp ⟨refColAt ν (y.β s) as, Ss.hFa_dom⟩ -
            Exact.cenOp Ss ((barState t).1 + (barState t).2 • refColAt ν (y.β s) as) -
            ((Dyn.refP ν (y.β s) : ℂ) * Ss.ellCLM (barState t).1) • refColAt ν (y.β s) as,
           (Dyn.refP ν (y.β s) : ℂ) * Ss.ellCLM (barState t).1)) (Ioo s₀ S) :=
        (((c_LbarW.add (c_bar2.smul continuousOn_const)).sub c_cen).sub (c_ell.smul continuousOn_const)).prodMk c_ell
      refine c_tot.congr fun t ht => ?_
      rw [dite_eq_left ht]
      have htm := H_min t (sub ht)
      have hW_dom : (barState t).1 ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) := (Submodule.mem_prod.mp (hxD t ht)).1
      have mρ : (barState t).1 + (barState t).2 • refColAt ν (y.β s) as ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) :=
        Submodule.add_mem _ hW_dom (Submodule.smul_mem _ _ Ss.hFa_dom)
      rw [augLinOp_apply Ss ⟨barState t, hxD t ht⟩ (barState t).1 (barState t).2 rfl rfl mρ, Exact.artOp_eq]
      have e1 : (⟨(barState t).1 + (barState t).2 • refColAt ν (y.β s) as, mρ⟩ :
          (ouDomain Ds.ha).prod (ouDomain Ds.ha)) =
          ⟨(barState t).1, hW_dom⟩ + (barState t).2 • ⟨refColAt ν (y.β s) as, Ss.hFa_dom⟩ := Subtype.ext rfl
      rw [e1, map_add, map_smul]
      refine Prod.ext ?_ rfl
      -- Show `Ds.linOp ⟨(barState t).1, hW_dom⟩ = LbarW t`
      obtain ⟨hmV, hLV⟩ := hLV_eq t ht
      obtain ⟨hmFa, hLFa⟩ := (h_lFa (y.β s) (H_lFa s hs_cc) Ds (y.β t) (H_lFa t (sub ht))).2
      obtain ⟨hmφw, hLφw⟩ := (hlinOp_φ (y.β s) hβs (H_lφ s hs_cc) .weak (y.β t) (H_lφ t (sub ht))).2 htm
      obtain ⟨hmφa, hLφa⟩ := (hlinOp_φ (y.β s) hβs (H_lφ s hs_cc) .amp (y.β t) (H_lφ t (sub ht))).2 htm
      have hsub_W : (⟨(barState t).1, hW_dom⟩ : (ouDomain Ds.ha).prod (ouDomain Ds.ha)) =
          (((y.factorJ ν ρ s₀ t)⁻¹ : ℝ) : ℂ) •
            ((⟨_, hmV⟩ + (((y.state t).b : ℝ) : ℂ) • ⟨_, hmFa⟩) -
              ((qf .weak t : ℝ) : ℂ) • ⟨_, hmφw⟩ - ((qf .amp t : ℝ) : ℂ) • ⟨_, hmφa⟩ -
              ((y.k t : ℝ) : ℂ) • ⟨_, hmFa⟩) := by
        apply Subtype.ext
        have hbar1 := congrArg Prod.fst (hbar_eq_Icc t (sub ht) htm)
        have hrc_t := hrc_as t (sub ht) htm
        have hV_add : toX2 as ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) =
            toX2 as ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) +
              (((y.state t).b : ℝ) : ℂ) • refColAt ν (y.β t) as := by
          obtain ⟨cVu, cVv⟩ := h_cut_cl ν hνI hχ (chartCtx_to_cold hctx) t ht (H_cut_cl t (sub ht))
          obtain ⟨⟨_, _, cFu⟩, _, _, cFv⟩ := h_fa_cl (y.β t) (H_fa_cl t (sub ht)) ν hνI
          exact toX2_add_smul (y.state t).b (memLp_complex (cVu.memLp0 has)) (memLp_complex (cVv.memLp0 has))
            (memLp_complex (cFu.memLp0 has)) (memLp_complex (cFv.memLp0 has))
        change (barState t).1 = _
        simp only [Submodule.coe_smul_of_tower, Submodule.coe_sub, Submodule.coe_add]
        rw [hbar1, hrc_t.2.2.2, hrc_t.2.2.1, hV_add, Complex.ofReal_inv]
        simp only [qf, dite_eq_left htm]
        rfl
      have hDL : Ds.linOp ⟨(barState t).1, hW_dom⟩ = LbarW t := by
        rw [hsub_W, map_smul, map_sub, map_sub, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
          hLV, hLFa, hLφw, hLφa]
        dsimp only [LbarW]
        simp only [dite_eq_left htm]
        rfl
      rw [hDL]
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
      rfl
    refine (hderiv_cont.sub hL_cont).congr fun t ht => ?_
    simp only [Pi.sub_apply, dite_eq_left ht]
    have h1 := (hbar_deriv t ht).1.deriv
    rw [h1]; abel
  exact ⟨⟨hxD, fun t ht => (hbar_deriv t ht).1⟩, hG_cont,
    (hbar_cont_Icc s₀ ⟨le_rfl, hctx.s₀_lt_s₁.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hctx.s₀_lt_s₁)⟩

end DuhamelCore

end ThermoBlowup.Dyn.Final.D
