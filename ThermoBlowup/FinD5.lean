/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track D (Part 5): D1 Step 5 (Causal Integrability), Headline D1 & D3

Proves for any `Φ : FinalData ν wPin`:
1. **D1 Step 5 (`aug_classical_duhamel_step5_gen`)**: `IntegrableOn (fun t => Ss.causalKernel (s - t) (Gf t)) (Icc s₀ s)`.
2. **D1 (`aug_classical_duhamel_proved : Dyn.VIIA.Need.aug_classical_duhamel Φ.PF ρ R χ`)**:
   - Proved **literally as written** under bare `ChartCtx` + `ExactGaugeH3` (zero extra hypotheses!).
3. **D3 (`fimiv7_unstableODE_proved : fimiv7_unstableODE_statement' Φ.PF ρ R χ`)**:
   - Direct application of `Dyn.VIIA.fimiv7_unstableODE_of` from Track M `Need.mode_classical_C1 Φ.PF` and D1.
-/
import ThermoBlowup.FinD4

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ComplexConjugate

namespace ThermoBlowup.Dyn.Final.D

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Exact ThermoBlowup.Reg
open ThermoBlowup.Modes ThermoBlowup.FimiSpec ThermoBlowup.SemigroupReal ThermoBlowup.Wave2
open ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol ThermoBlowup.CentralCol ThermoBlowup.DynCold

section DuhamelIntegrability

private lemma memLp_real_add' {b : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure b))
    (hg : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure b)) :
    MemLp (fun x => ((f x + g x : ℝ) : ℂ)) 2 (ouMeasure b) :=
  (hf.add hg).ae_eq (Eventually.of_forall fun _ => by simp only [Pi.add_apply, Complex.ofReal_add])

private lemma memLp_real_sub' {b : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure b))
    (hg : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure b)) :
    MemLp (fun x => ((f x - g x : ℝ) : ℂ)) 2 (ouMeasure b) :=
  (hf.sub hg).ae_eq (Eventually.of_forall fun _ => by simp only [Pi.sub_apply, Complex.ofReal_sub])

private lemma memLp_real_mul' {b : ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure b)) :
    MemLp (fun x => ((c * f x : ℝ) : ℂ)) 2 (ouMeasure b) :=
  (hf.const_mul (c : ℂ)).ae_eq (Eventually.of_forall fun _ => by simp only [Complex.ofReal_mul])

private lemma abs_add_sub_sub_le (a b c d : ℝ) : |a + b - c - d| ≤ |a| + |b| + |c| + |d| := by
  have h1 := abs_sub (a + b - c) d; have h2 := abs_sub (a + b) c; have h3 := abs_add_le a b; linarith

private lemma abs_sub_add_add_sub_sub_le (a b c d e f : ℝ) :
    |a - b + c + d - e - f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  have h1 := abs_sub (a - b + c + d - e) f; have h2 := abs_sub (a - b + c + d) e
  have h3 := abs_add_le (a - b + c) d; have h4 := abs_add_le (a - b) c; have h5 := abs_sub a b; linarith

private lemma abs_add_add_add_sub_sub_le (a b c d e f : ℝ) :
    |a + b + c + d - e - f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  have h1 := abs_sub (a + b + c + d - e) f; have h2 := abs_sub (a + b + c + d) e
  have h3 := abs_add_le (a + b + c) d; have h4 := abs_add_le (a + b) c; have h5 := abs_add_le a b; linarith

private lemma continuousOn_slice_snd {F : ℝ → ℝ → ℝ} {β₀ β : ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Ioi β₀ ×ˢ Ici 0)) (hβ : β₀ < β) :
    ContinuousOn (fun x => F β x) (Ici 0) :=
  hF.comp ((continuousOn_const (c := β)).prodMk continuousOn_id) fun _ hx => ⟨hβ, hx⟩

private lemma refFaDotU_aestronglyMeasurable {ν β₀ β b : ℝ}
    (hcU : ContinuousOn (fun p : ℝ × ℝ => deriv (fun r => refFaU ν r p.2) p.1) (Ioi β₀ ×ˢ Ici 0))
    (hβ : β₀ < β) :
    AEStronglyMeasurable (refFaDotU ν β) (ouMeasure b) := by
  have h1 : ContinuousOn (fun x => deriv (fun r => refFaU ν r x) β) (Ici 0) :=
    continuousOn_slice_snd (F := fun t x => deriv (fun r => refFaU ν r x) t) hcU hβ
  exact aestronglyMeasurable_ouMeasure_of_continuousOn (continuousOn_const.mul h1)

private lemma refFaDotV_aestronglyMeasurable {ν β₀ β b : ℝ}
    (hcV : ContinuousOn (fun p : ℝ × ℝ => deriv (fun r => refFaV ν r p.2) p.1) (Ioi β₀ ×ˢ Ici 0))
    (hβ : β₀ < β) :
    AEStronglyMeasurable (refFaDotV ν β) (ouMeasure b) := by
  have h1 : ContinuousOn (fun x => deriv (fun r => refFaV ν r x) β) (Ici 0) :=
    continuousOn_slice_snd (F := fun t x => deriv (fun r => refFaV ν r x) t) hcV hβ
  exact aestronglyMeasurable_ouMeasure_of_continuousOn (continuousOn_const.mul h1)

set_option maxHeartbeats 3200000 in
/-- **D1 Step 5 over abstract `PF`**: causal Duhamel integrability on `Icc s₀ s`
from `ContinuousOn Gf (Ioo s₀ S)` and the `O(1 + (t - s₀)^{-1/2})` parabolic gradient envelope. -/
private theorem aug_classical_duhamel_step5_gen {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (PF : ProfileFamily ν wPin βmin) (lamFn : ModeIdx → ℝ → ℝ)
    (hNamed : IsNamed PF lamFn) (G : SmoothModes PF lamFn) (hg : ∀ i β, G.g i β = 1)
    (ρ : ℕ) (R : ℝ) (χ : ℝ → ℝ) (hρ : 2 ≤ ρ) (hR : 0 < R) (hχ : IsPhysCutoff R χ)
    (β_pC1 : ℝ) (hβ_pC1 : max βmin G.βs ≤ β_pC1)
    (hphi_C1 : ∀ (b : ℝ), 0 < b → ∀ (i : ModeIdx) (β : ℝ), β_pC1 < β →
      HasDerivAt (fun t => if ht : βmin ≤ t then colIn (PF.five t ht) i b else 0)
        ((β⁻¹ : ℝ) • toX2 b (phiDotU PF β i) (phiDotV PF β i)) β ∧
      ContinuousAt (fun t => toX2 b (phiDotU PF t i) (phiDotV PF t i)) β ∧
      MemLp (fun x => (phiDotU PF β i x : ℂ)) 2 (ouMeasure b) ∧
      MemLp (fun x => (phiDotV PF β i x : ℂ)) 2 (ouMeasure b))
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
    (_hpsiDot : ∀ {β₀ : ℝ} (h₀ : βmin ≤ β₀), G.βs < β₀ → ∀ (i : ModeIdx) {u v : ℝ → ℝ},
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
          let Ss := PF.five (y.β s) hβs
          let Gf : ℝ → AugSpace as := fun t =>
            if ht : βmin ≤ y.β t then frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht else 0
          ContinuousOn Gf (Ioo s₀ S) →
          IntegrableOn (fun t => Ss.causalKernel (s - t) (Gf t)) (Icc s₀ s) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith [hν1]
  obtain ⟨β_rc, hβ_rc_ge, -, h_rc⟩ := remR_filtW_dk_continuousOn_Icc_gen hν1 hν2 PF lamFn hNamed G hρ hR hχ
    β_mQ hβ_mQ (fun hctx Hβ i => ((hmodeQ hctx Hβ).2 i).1)
    β_pC1 hβ_pC1 (fun b hb i β hβ => (hphi_C1 b hb i β hβ).1.continuousAt)
  obtain ⟨β_cut_cl, h_cut_cl⟩ := Exact.cut_classical
  obtain ⟨β_fa_cl, h_fa_cl⟩ := Exact.refFa_classical
  obtain ⟨β_col_cl, h_col_cl⟩ := hNamed.columns_classical
  obtain ⟨β_sc, -, h_sc⟩ := chart_scalars_of_chartCtx hνI hρ
  obtain ⟨β_pinH, h_pinH⟩ := Reg.pinH_C1 hνI PF.hwPin
  obtain ⟨β_src, -, h_src⟩ := sourceGU_envelope_on_Ioo hνI hρ hR hχ
  obtain ⟨β_cutV, -, h_cutV⟩ := cutV_continuousOn_Icc hνI hρ
  obtain ⟨β_fa_env, h_fa_env⟩ := Exact.Fa_env hνI
  obtain ⟨β_pr_env, h_pr_env⟩ := Exact.prof_env hνI
  obtain ⟨Cm, nm, β_mb, hCm, h_mb⟩ := hNamed.mode_bounds
  obtain ⟨β_st, h_st⟩ := steady_profile_family canonColdFamily
  obtain ⟨_, β_sc_col, _, _, h_sc_jU, h_sc_jV, _⟩ := scaling_column_C1 hνI
  let B1 := max (max β_pC1 β_mQ) (max β_rc β_cut_cl)
  let B2 := max (max β_fa_cl β_col_cl) (max β_sc β_pinH)
  let B3 := max (max β_src β_cutV) (max (max β_fa_env β_pr_env) (max β_mb (max (max β_st β_sc_col) 2)))
  let β₀ : ℝ := max (max B1 B2) B3 + 1
  have hβ₀_min : βmin ≤ β₀ := by
    have h1 : βmin ≤ B1 :=
      ((le_max_left _ _).trans hβ_pC1).trans ((le_max_left _ _).trans (le_max_left _ _))
    have h2 : B1 ≤ max (max B1 B2) B3 := (le_max_left _ _).trans (le_max_left _ _)
    linarith only [h1, h2]
  refine ⟨β₀, hβ₀_min, fun F₀ T₀ F T τmax y s₀ S hctx hβ_ge hH3 s hs hβs hG_cont => ?_⟩
  have hlt : ∀ t ∈ Icc s₀ S, max (max B1 B2) B3 < y.β t := fun t ht => by
    have := hβ_ge t ht; dsimp only [β₀] at this; linarith only [this]
  have H_B1 : ∀ t ∈ Icc s₀ S, B1 < y.β t := fun t ht =>
    ((le_max_left _ _).trans (le_max_left _ _)).trans_lt (hlt t ht)
  have H_B2 : ∀ t ∈ Icc s₀ S, B2 < y.β t := fun t ht =>
    ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (hlt t ht)
  have H_B3 : ∀ t ∈ Icc s₀ S, B3 < y.β t := fun t ht =>
    (le_max_right _ _).trans_lt (hlt t ht)
  have H_pC1 : ∀ t ∈ Icc s₀ S, β_pC1 < y.β t := fun t ht =>
    ((le_max_left _ _).trans (le_max_left _ _)).trans_lt (H_B1 t ht)
  have H_mQ : ∀ t ∈ Icc s₀ S, β_mQ < y.β t := fun t ht =>
    ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (H_B1 t ht)
  have H_rc : ∀ t ∈ Icc s₀ S, β_rc < y.β t := fun t ht =>
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (H_B1 t ht)
  have H_cut_cl : ∀ t ∈ Icc s₀ S, β_cut_cl ≤ y.β t := fun t ht =>
    le_trans ((le_max_right _ _).trans (le_max_right _ _)) (H_B1 t ht).le
  have H_fa_cl : ∀ t ∈ Icc s₀ S, β_fa_cl ≤ y.β t := fun t ht =>
    le_trans ((le_max_left _ _).trans (le_max_left _ _)) (H_B2 t ht).le
  have H_col_cl : ∀ t ∈ Icc s₀ S, β_col_cl ≤ y.β t := fun t ht =>
    le_trans ((le_max_right _ _).trans (le_max_left _ _)) (H_B2 t ht).le
  have H_sc : ∀ t ∈ Icc s₀ S, β_sc < y.β t := fun t ht =>
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (H_B2 t ht)
  have H_pinH : ∀ t ∈ Icc s₀ S, β_pinH < y.β t := fun t ht =>
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (H_B2 t ht)
  have H_src : ∀ t ∈ Icc s₀ S, β_src < y.β t := fun t ht =>
    ((le_max_left _ _).trans (le_max_left _ _)).trans_lt (H_B3 t ht)
  have H_cutV : ∀ t ∈ Icc s₀ S, β_cutV < y.β t := fun t ht =>
    ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (H_B3 t ht)
  have H_fa_env : ∀ t ∈ Icc s₀ S, β_fa_env < y.β t := fun t ht =>
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans_lt (H_B3 t ht)
  have H_pr_env : ∀ t ∈ Icc s₀ S, β_pr_env < y.β t := fun t ht =>
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans_lt (H_B3 t ht)
  have H_mb : ∀ t ∈ Icc s₀ S, β_mb ≤ y.β t := fun t ht =>
    le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (H_B3 t ht).le
  have H_st : ∀ t ∈ Icc s₀ S, β_st ≤ y.β t := fun t ht =>
    le_trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))) (H_B3 t ht).le
  have H_sc_col : ∀ t ∈ Icc s₀ S, β_sc_col < y.β t := fun t ht =>
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans_lt (H_B3 t ht)
  have H_gt2 : ∀ t ∈ Icc s₀ S, 2 < y.β t := fun t ht =>
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans_lt (H_B3 t ht)
  have H_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβ₀_min.trans (hβ_ge t ht)
  have H_Gs : ∀ t ∈ Icc s₀ S, G.βs < y.β t := fun t ht =>
    ((le_max_right _ _).trans hβ_pC1).trans_lt (H_pC1 t ht)
  have hs_cc : s ∈ Icc s₀ S := Ioo_subset_Icc_self hs
  let as := refA ν (y.β s)
  let Ds := PF.coupled (y.β s) hβs
  let Ss := PF.five (y.β s) hβs
  have has : 0 < as := Ds.ha
  let Gf : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht else 0
  obtain ⟨ce, cε, _, _, ca, cμ, cP, _, _, cb, _, _, _⟩ := h_sc hctx H_sc
  obtain ⟨hrc_b, hdk_cont⟩ := h_rc hctx H_rc hH3
  obtain ⟨hrc_as, cR_as, cW_as⟩ := hrc_b as has
  obtain ⟨hsrc_mem, hmQ⟩ := hmodeQ hctx H_mQ
  have hJ_cont : ContinuousOn (y.factorJ ν ρ s₀) (Icc s₀ S) := by
    refine Real.continuous_exp.comp_continuousOn ?_
    have hprim := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
      (cε.intervalIntegrable_of_Icc hctx.s₀_lt_s₁.le) (left_mem_uIcc (a := s₀) (b := S))
    rwa [uIcc_of_le hctx.s₀_lt_s₁.le] at hprim
  have hJ_pos : ∀ t, 0 < y.factorJ ν ρ s₀ t := fun _ => Real.exp_pos _
  have hk_cont : ContinuousOn y.k (Icc s₀ S) := fun t ht =>
    (hH3.2.2.1 t ht (H_min t ht)).continuousWithinAt
  let barState : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then
      let Jt := y.factorJ ν ρ s₀ t
      ((R10.toLpOU as (fun x => ((y.state t).filtWu PF ρ χ F T ht x / Jt : ℂ)),
        R10.toLpOU as (fun x => ((y.state t).filtWv PF ρ χ F T ht x / Jt : ℂ))),
       ((y.k t / Jt : ℝ) : ℂ))
    else (0, 0)
  have hbar_eq_Icc : ∀ t ∈ Icc s₀ S, ∀ ht : βmin ≤ y.β t,
      barState t = (((y.factorJ ν ρ s₀ t)⁻¹ : ℂ) •
        toX2 as ((y.state t).filtWu PF ρ χ F T ht) ((y.state t).filtWv PF ρ χ F T ht),
        ((y.k t / y.factorJ ν ρ s₀ t : ℝ) : ℂ)) := fun t ht htm => by
    dsimp only [barState]; rw [dite_eq_left htm]
    have hsm := smul_toX2_real (y.factorJ ν ρ s₀ t)⁻¹ (hrc_as t ht htm).2.1.1 (hrc_as t ht htm).2.1.2
    refine Prod.ext ?_ rfl
    rw [← Complex.ofReal_inv, hsm]; unfold toX2
    refine Prod.ext ?_ ?_
    · dsimp only; congr 1; funext x; push_cast; ring
    · dsimp only; congr 1; funext x; push_cast; ring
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
  -- Step 5: `IntegrableOn (fun t => Ss.causalKernel (s - t) (Gf t)) (Icc s₀ s)`!
  have hInt : IntegrableOn (fun t => Ss.causalKernel (s - t) (Gf t)) (Icc s₀ s) := by
    -- Strong continuity on `Ioo s₀ s` gives `AEStronglyMeasurable` on `Icc s₀ s`
    obtain ⟨B, hB_def⟩ : ∃ x : ℝ, x = Sectorial.semigroupBound Ss.θB Ss.MB * Real.exp (max (Ss.ωB * (s - s₀)) 0) := ⟨_, rfl⟩
    have hB0 : 0 ≤ B := by rw [hB_def]; exact mul_nonneg (Sectorial.semigroupBound_pos _ _).le (Real.exp_pos _).le
    have hS_bd : ∀ τ ∈ Icc (0 : ℝ) (s - s₀), ‖Ss.augSemigroup τ‖ ≤ B := fun τ hτ => by
      rw [hB_def]
      refine (Sectorial.norm_semigroup_le Ss.hresB hτ.1).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Sectorial.semigroupBound_pos _ _).le
      rcases le_or_gt 0 Ss.ωB with hω | hω
      · exact (mul_le_mul_of_nonneg_left hτ.2 hω).trans (le_max_left _ _)
      · exact (mul_nonpos_of_nonpos_of_nonneg hω.le hτ.1).trans (le_max_right _ _)
    have hDense : Dense (SemigroupReal.augDom Ds.ha : Set (AugSpace as)) :=
      Dense.prod ((ouDomain_dense Ds.ha).prod (ouDomain_dense Ds.ha)) dense_univ
    have h_cont_ker : ContinuousOn (fun t => Ss.causalKernel (s - t) (Gf t)) (Ioo s₀ s) := by
      let Sr : ℝ → AugSpace as →L[ℝ] AugSpace as := fun τ => (Ss.augSemigroup τ).restrictScalars ℝ
      have hMS : ∀ t ∈ Ioo s₀ s, ‖Sr (s - t)‖ ≤ B := fun t ht => by
        show ‖(Ss.augSemigroup (s - t)).restrictScalars ℝ‖ ≤ B
        rw [ContinuousLinearMap.norm_restrictScalars]
        exact hS_bd (s - t) ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
      have hG_oo : ContinuousOn (fun t => Ss.projStable (Gf t)) (Ioo s₀ s) :=
        Ss.projStable.continuous.comp_continuousOn (hG_cont.mono (Ioo_subset_Ioo_right hs.2.le))
      have hcSr : ContinuousOn (fun t => Sr (s - t) (Ss.projStable (Gf t))) (Ioo s₀ s) := fun t ht => by
        have hstrong : ContinuousOn (fun τ => Sr τ (Ss.projStable (Gf t))) (Icc 0 (s - s₀)) :=
          (Sectorial.semigroup_continuousOn Ss.hresB hDense _).mono Icc_subset_Ici_self
        have hcomp : ContinuousOn (fun r => Sr (s - r) (Ss.projStable (Gf t))) (Ioo s₀ s) :=
          hstrong.comp (continuous_const.sub continuous_id).continuousOn fun r hr =>
            ⟨by linarith only [hr.2], by linarith only [hr.1]⟩
        exact ThermoBlowup.strong_continuousWithinAt (φ := fun r => s - r) hMS (hcomp t ht) (hG_oo t ht)
      refine hcSr.congr fun t ht => ?_
      unfold FiveModeData.causalKernel
      rw [ite_eq_left (sub_pos.mpr ht.2)]
      rfl
    have hmeas : AEStronglyMeasurable (fun t => Ss.causalKernel (s - t) (Gf t)) (volume.restrict (Icc s₀ s)) := by
      have h1 : AEStronglyMeasurable (fun t => Ss.causalKernel (s - t) (Gf t)) (volume.restrict (Ioo s₀ s)) :=
        h_cont_ker.aestronglyMeasurable measurableSet_Ioo
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at h1
    -- Uniform `O(1 + (t - s₀)^{-1/2})` bound on `‖Gf t‖` for `t ∈ Ioo s₀ s`!
    have hCG_ex : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo s₀ s, ‖Gf t‖ ≤ C * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
      have hsub : Icc s₀ s ⊆ Icc s₀ S := Icc_subset_Icc_right hs.2.le
      have hK_t : IsCompact (Icc s₀ s) := isCompact_Icc
      obtain ⟨Csrc, hCsrc0, hCsrc⟩ := h_src hctx H_src s hs
      obtain ⟨Mnorm, hMnorm0, hMnorm⟩ := Exact.norm_toX2_le_env has 6
      -- Bound all continuous quantities on compact `Icc s₀ s`
      have hJi_c : ContinuousOn (fun t => (y.factorJ ν ρ s₀ t)⁻¹) (Icc s₀ s) :=
        (hJ_cont.mono hsub).inv₀ fun t _ => (hJ_pos t).ne'
      have hP_c : ContinuousOn (fun t => (y.state t).P ν) (Icc s₀ s) := cP.mono hsub
      have hPin_barW_c : ContinuousOn (fun t =>
          if ht : βmin ≤ y.β t then pairDefectE PF ρ χ F T y s₀ s t ht else 0) (Icc s₀ s) := by
        have cPinH_t : ContinuousOn (fun t => pinH wPin ν (y.β t) as) (Icc s₀ s) := fun t ht =>
          ((h_pinH (y.β t) (H_pinH t (hsub ht))).2 as has).continuousAt.comp_continuousWithinAt
            (hctx.cont_β.mono hsub t ht)
        have cBar1 : ContinuousOn (fun t => (barState t).1) (Icc s₀ s) :=
          continuous_fst.comp_continuousOn (hbar_cont_Icc.mono hsub)
        have cPin_t : ContinuousOn (fun t => (pinH wPin ν (y.β t) as (barState t).1).re) (Icc s₀ s) :=
          Complex.continuous_re.comp_continuousOn (cPinH_t.clm_apply cBar1)
        have cPin_s : ContinuousOn (fun t => (pinH wPin ν (y.β s) as (barState t).1).re) (Icc s₀ s) :=
          Complex.continuous_re.comp_continuousOn (continuousOn_const.clm_apply cBar1)
        have cBarK : ContinuousOn (fun t => y.k t / y.factorJ ν ρ s₀ t) (Icc s₀ s) :=
          (hk_cont.mono hsub).div (hJ_cont.mono hsub) fun t _ => (hJ_pos t).ne'
        refine (((hP_c.mul cPin_t).sub ((continuousOn_const (c := (y.state s).P ν)).mul cPin_s)).sub
          ((cε.mono hsub).mul cBarK)).congr fun t ht => ?_
        have htm := H_min t (hsub ht)
        rw [dite_eq_left htm]
        have hbar1 : (barState t).1 = toX2 as (fun x => (y.state t).filtWu PF ρ χ F T htm x / y.factorJ ν ρ s₀ t)
            (fun x => (y.state t).filtWv PF ρ χ F T htm x / y.factorJ ν ρ s₀ t) := by
          dsimp only [barState]; rw [dite_eq_left htm]; unfold toX2
          refine Prod.ext ?_ ?_
          · dsimp only; congr 1; funext x; exact (Complex.ofReal_div _ _).symm
          · dsimp only; congr 1; funext x; exact (Complex.ofReal_div _ _).symm
        have mWv : MemLp (fun x => (((y.state t).filtWv PF ρ χ F T htm x / y.factorJ ν ρ s₀ t : ℝ) : ℂ)) 2 (ouMeasure as) := by
          have e : (fun x => (((y.state t).filtWv PF ρ χ F T htm x / y.factorJ ν ρ s₀ t : ℝ) : ℂ)) =
              fun x => ((y.factorJ ν ρ s₀ t)⁻¹ : ℂ) * ((y.state t).filtWv PF ρ χ F T htm x : ℂ) :=
            funext fun _ => by push_cast; ring
          rw [e]; exact (hrc_as t (hsub ht) htm).2.1.2.const_mul _
        simp only [Pi.sub_apply, Pi.mul_apply]
        rw [hbar1, pinH_toX2_of_memLp has PF.hwPin (PF.five (y.β t) htm).hP_pos mWv,
          pinH_toX2_of_memLp has PF.hwPin Ss.hP_pos mWv,
          Complex.ofReal_re, Complex.ofReal_re]
        rfl
      -- Compact bounds for scalars, norms, `ψ_i`, `ψ̇_i(R)`, `M_i`, `Fa`, `F0`, `FaDot`, `C3`
      obtain ⟨M1, hM1_ge, hM1⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ Icc s₀ s,
          |(y.factorJ ν ρ s₀ t)⁻¹| ≤ M ∧ |(y.state t).speedE ν ρ| ≤ M ∧ |(y.state t).eps ν ρ| ≤ M ∧
          |(y.state t).a ν| ≤ M ∧ |(y.state t).mu ν| ≤ M ∧ |y.k t| ≤ M ∧ |derivWithin y.k (Icc s₀ S) t| ≤ M ∧
          |(if ht : βmin ≤ y.β t then pairDefectE PF ρ χ F T y s₀ s t ht else 0)| ≤ M ∧
          |(if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .weak else 0)| ≤ M ∧
          |(if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .amp else 0)| ≤ M ∧
          ‖(barState t).1‖ ≤ M := by
        obtain ⟨a1, ha1⟩ := hK_t.exists_bound_of_continuousOn hJi_c
        obtain ⟨a2, ha2⟩ := hK_t.exists_bound_of_continuousOn (ce.mono hsub)
        obtain ⟨a3, ha3⟩ := hK_t.exists_bound_of_continuousOn (cε.mono hsub)
        obtain ⟨a4, ha4⟩ := hK_t.exists_bound_of_continuousOn (ca.mono hsub)
        obtain ⟨a5, ha5⟩ := hK_t.exists_bound_of_continuousOn (cμ.mono hsub)
        obtain ⟨a6, ha6⟩ := hK_t.exists_bound_of_continuousOn (hk_cont.mono hsub)
        obtain ⟨a7, ha7⟩ := hK_t.exists_bound_of_continuousOn (hdk_cont.mono hsub)
        obtain ⟨a8, ha8⟩ := hK_t.exists_bound_of_continuousOn hPin_barW_c
        obtain ⟨a9, ha9⟩ := hK_t.exists_bound_of_continuousOn ((hmQ .weak).1.mono hsub)
        obtain ⟨a10, ha10⟩ := hK_t.exists_bound_of_continuousOn ((hmQ .amp).1.mono hsub)
        obtain ⟨a11, ha11⟩ := hK_t.exists_bound_of_continuousOn (continuous_fst.comp_continuousOn (hbar_cont_Icc.mono hsub))
        let M := max (max (max (max a1 a2) (max a3 a4)) (max (max a5 a6) (max a7 a8)))
          (max (max a9 a10) (max a11 1))
        refine ⟨M, (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), fun t ht => ?_⟩
        have k1 := ha1 t ht; have k2 := ha2 t ht; have k3 := ha3 t ht; have k4 := ha4 t ht
        have k5 := ha5 t ht; have k6 := ha6 t ht; have k7 := ha7 t ht; have k8 := ha8 t ht
        have k9 := ha9 t ht; have k10 := ha10 t ht; have k11 := ha11 t ht
        rw [Real.norm_eq_abs] at k1 k2 k3 k4 k5 k6 k7 k8 k9 k10
        exact ⟨k1.trans ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)),
          k2.trans ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)),
          k3.trans ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)),
          k4.trans ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)),
          k5.trans ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)),
          k6.trans ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)),
          k7.trans ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)),
          k8.trans ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)),
          k9.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)),
          k10.trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)),
          k11.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩
      -- Bound `‖(PF.five (y.β t) ht).psi i‖` on degree-4 envelopes, `|psiDotFn (remR)|`, `|psiFn (phiDot)|`,
      -- plus `Fa_env` + `prof_env` uniformly on compact `Icc s₀ s` via `Exact.bdd_of_locally`!
      obtain ⟨_, _, ⟨_, Mv, _, hMv, _, hV_bd⟩, _⟩ := h_cutV hχ hctx H_cutV
      obtain ⟨Mnorm4, hMnorm4_0, hMnorm4⟩ := Exact.norm_toX2_le_env has 4
      obtain ⟨M2, hM2_ge, hM2⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ Icc s₀ s,
          |y.β t| ≤ M ∧ |(y.state t).b| ≤ M ∧ |(y.state t).P ν| ≤ M ∧
          ‖if ht : βmin ≤ y.β t then colIn (PF.five (y.β t) ht) .weak as else 0‖ ≤ M ∧
          ‖if ht : βmin ≤ y.β t then colIn (PF.five (y.β t) ht) .amp as else 0‖ ≤ M ∧
          ‖toX2 as (phiDotU PF (y.β t) .weak) (phiDotV PF (y.β t) .weak)‖ ≤ M ∧
          ‖toX2 as (phiDotU PF (y.β t) .amp) (phiDotV PF (y.β t) .amp)‖ ≤ M := by
        have cφc : ∀ i : ModeIdx, ContinuousOn (fun t => if ht : βmin ≤ y.β t then colIn (PF.five (y.β t) ht) i as else 0)
            (Icc s₀ s) := fun i t ht =>
          (hphi_C1 as has i (y.β t) (H_pC1 t (hsub ht))).1.continuousAt.comp_continuousWithinAt
            (hctx.cont_β.mono hsub t ht)
        have cφdc : ∀ i : ModeIdx, ContinuousOn (fun t => toX2 as (phiDotU PF (y.β t) i) (phiDotV PF (y.β t) i))
            (Icc s₀ s) := fun i t ht =>
          (hphi_C1 as has i (y.β t) (H_pC1 t (hsub ht))).2.1.comp_continuousWithinAt
            (hctx.cont_β.mono hsub t ht)
        obtain ⟨b1, hb1⟩ := hK_t.exists_bound_of_continuousOn (hctx.cont_β.mono hsub)
        obtain ⟨b2, hb2⟩ := hK_t.exists_bound_of_continuousOn (cb.mono hsub)
        obtain ⟨b3, hb3⟩ := hK_t.exists_bound_of_continuousOn hP_c
        obtain ⟨b4, hb4⟩ := hK_t.exists_bound_of_continuousOn (cφc .weak)
        obtain ⟨b5, hb5⟩ := hK_t.exists_bound_of_continuousOn (cφc .amp)
        obtain ⟨b6, hb6⟩ := hK_t.exists_bound_of_continuousOn (cφdc .weak)
        obtain ⟨b7, hb7⟩ := hK_t.exists_bound_of_continuousOn (cφdc .amp)
        let M := max (max (max b1 b2) (max b3 b4)) (max (max b5 b6) (max b7 1))
        refine ⟨M, (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), fun t ht => ?_⟩
        have k1 := hb1 t ht; have k2 := hb2 t ht; have k3 := hb3 t ht; have k4 := hb4 t ht
        have k5 := hb5 t ht; have k6 := hb6 t ht; have k7 := hb7 t ht
        rw [Real.norm_eq_abs] at k1 k2 k3
        exact ⟨k1.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
          k2.trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
          k3.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)),
          k4.trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)),
          k5.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)),
          k6.trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)),
          k7.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩
      obtain ⟨Cmode, hCmode_ge, hCmode⟩ : ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ Icc s₀ s, ∀ ht : βmin ≤ y.β t,
          ∀ i : ModeIdx, ∀ x ≥ 0,
            |(PF.five (y.β t) ht).phiU i x| ≤ C * (1 + x) ∧ |(PF.five (y.β t) ht).phiV i x| ≤ C * (1 + x) ∧
            |phiU1 (PF.five (y.β t) ht) i x| ≤ C * (1 + x) ∧ |phiV1 (PF.five (y.β t) ht) i x| ≤ C * (1 + x) := by
        obtain ⟨C, hC_def⟩ : ∃ c : ℝ, c = Cm * M1 ^ nm * (M2 + M2 ^ 3) + 1 := ⟨_, rfl⟩
        have hCm0 : 0 ≤ Cm := by linarith only [hCm]
        have hC1 : 1 ≤ C := by
          rw [hC_def]
          have : 0 ≤ Cm * M1 ^ nm * (M2 + M2 ^ 3) := by have := hM1_ge; have := hM2_ge; positivity
          linarith only [this]
        refine ⟨C, hC1, fun t ht htm i x hx => ?_⟩
        obtain ⟨m0, m1⟩ := h_mb (y.β t) htm (H_mb t (hsub ht)) i x hx
        have ha_pos : 0 < refA ν (y.β t) := (PF.coupled (y.β t) htm).ha
        have ha_le : refA ν (y.β t) ≤ M1 := (le_abs_self _).trans (hM1 t ht).2.2.2.1
        have hP_pos : 0 < Dyn.refP ν (y.β t) := (PF.five (y.β t) htm).hP_pos
        have hP_le : Dyn.refP ν (y.β t) ≤ M2 := (le_abs_self _).trans (hM2 t ht).2.2.1
        have hAP1 : Cm * refA ν (y.β t) ^ nm * Dyn.refP ν (y.β t) ≤ C := by
          rw [hC_def]
          have h1 : refA ν (y.β t) ^ nm ≤ M1 ^ nm := pow_le_pow_left₀ ha_pos.le ha_le nm
          have h2 : Dyn.refP ν (y.β t) ≤ M2 + M2 ^ 3 := by
            have : 0 ≤ M2 ^ 3 := by have := hM2_ge; positivity
            linarith only [hP_le, this]
          have h3 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hCm0) h2 hP_pos.le (by have := hM1_ge; positivity)
          linarith only [h3]
        have hAP3 : Cm * refA ν (y.β t) ^ nm * Dyn.refP ν (y.β t) ^ 3 ≤ C := by
          rw [hC_def]
          have h1 : refA ν (y.β t) ^ nm ≤ M1 ^ nm := pow_le_pow_left₀ ha_pos.le ha_le nm
          have h2 : Dyn.refP ν (y.β t) ^ 3 ≤ M2 + M2 ^ 3 := by
            have := pow_le_pow_left₀ hP_pos.le hP_le 3; linarith only [this, hM2_ge]
          have h3 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hCm0) h2 (pow_nonneg hP_pos.le 3) (by have := hM1_ge; positivity)
          linarith only [h3]
        have h1x : 0 ≤ 1 + x := by linarith only [hx]
        have hb0 := m0.trans (mul_le_mul_of_nonneg_right hAP1 h1x)
        have hb1 := m1.trans (mul_le_mul_of_nonneg_right hAP3 h1x)
        exact ⟨by linarith only [hb0, abs_nonneg ((PF.five (y.β t) htm).phiV i x)],
          by linarith only [hb0, abs_nonneg ((PF.five (y.β t) htm).phiU i x)],
          by linarith only [hb1, abs_nonneg (phiV1 (PF.five (y.β t) htm) i x)],
          by linarith only [hb1, abs_nonneg (phiU1 (PF.five (y.β t) htm) i x)]⟩
      obtain ⟨Cu, hCu_ge, hCu⟩ : ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ Icc s₀ s, ∀ ht : βmin ≤ y.β t,
          (∀ i : ModeIdx,
            (∀ (D : ℝ) (u v : ℝ → ℝ), 0 ≤ D →
              (∀ b : ℝ, 0 < b → MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b) ∧
                MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)) →
              (∀ x > 0, |u x| ≤ D * (1 + x) ^ 4 ∧ |v x| ≤ D * (1 + x) ^ 4) →
              |(PF.five (y.β t) ht).psiFn i u v| ≤ C * D) ∧
            |psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht)| ≤ C ∧
            (∀ j : ModeIdx, |(PF.five (y.β t) ht).psiFn i (phiDotU PF (y.β t) j) (phiDotV PF (y.β t) j)| ≤ C)) ∧
          (∀ x > 0,
            |refFaU ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧ |deriv (refFaU ν (y.β t)) x| ≤ C * (1 + x) ^ 4 ∧
            |refFaV ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧ |deriv (refFaV ν (y.β t)) x| ≤ C * (1 + x) ^ 4 ∧
            |refFaDotU ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧ |refFaDotV ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧
            |refF0U ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧
            |Dyn.profF ν (y.β t) x| ≤ C * (1 + x) ^ 2 ∧ profEvalE ν (y.β t) x ≤ C) := by
        have hloc : ∀ t₀ ∈ Icc s₀ s, ∃ C : ℝ, ∀ᶠ t in 𝓝 t₀, t ∈ Icc s₀ s → ∀ ht : βmin ≤ y.β t,
            1 ≤ C ∧
            (∀ i : ModeIdx,
              (∀ (D : ℝ) (u v : ℝ → ℝ), 0 ≤ D →
                (∀ b : ℝ, 0 < b → MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b) ∧
                  MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)) →
                (∀ x > 0, |u x| ≤ D * (1 + x) ^ 4 ∧ |v x| ≤ D * (1 + x) ^ 4) →
                |(PF.five (y.β t) ht).psiFn i u v| ≤ C * D) ∧
              |psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht)| ≤ C ∧
              (∀ j : ModeIdx, |(PF.five (y.β t) ht).psiFn i (phiDotU PF (y.β t) j) (phiDotV PF (y.β t) j)| ≤ C)) ∧
            (∀ x > 0,
              |refFaU ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧ |deriv (refFaU ν (y.β t)) x| ≤ C * (1 + x) ^ 4 ∧
              |refFaV ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧ |deriv (refFaV ν (y.β t)) x| ≤ C * (1 + x) ^ 4 ∧
              |refFaDotU ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧ |refFaDotV ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧
              |refF0U ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧
              |Dyn.profF ν (y.β t) x| ≤ C * (1 + x) ^ 2 ∧ profEvalE ν (y.β t) x ≤ C) := by
          intro t₀ ht₀
          have h0 : βmin ≤ y.β t₀ := H_min t₀ (hsub ht₀)
          have ha₀ : 0 < refA ν (y.β t₀) := (PF.coupled (y.β t₀) h0).ha
          have hGs₀ : G.βs < y.β t₀ := H_Gs t₀ (hsub ht₀)
          obtain ⟨M0, hM0_nn, hM0⟩ := Exact.norm_toX2_le_env ha₀ 4
          obtain ⟨Cfa, hCfa1, hev_fa⟩ := h_fa_env (y.β t₀) (H_fa_env t₀ (hsub ht₀))
          obtain ⟨Cpr, hCpr1, hev_pr⟩ := h_pr_env (y.β t₀) (H_pr_env t₀ (hsub ht₀))
          have hΨ_ev : ∀ i : ModeIdx, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ β in 𝓝 (y.β t₀),
              (∀ hβ : βmin ≤ β, ∀ (U₀ : H2Space (refA ν (y.β t₀))) (U : H2Space (refA ν β)),
                SameFn U₀ U → G.Ψ i (y.β t₀) h0 β U₀ = (PF.five β hβ).psi i U) ∧
              ‖G.Ψ i (y.β t₀) h0 β‖ ≤ K ∧
              HasDerivAt (G.Ψ i (y.β t₀) h0) (deriv (G.Ψ i (y.β t₀) h0) β) β ∧
              ‖deriv (G.Ψ i (y.β t₀) h0) β‖ ≤ K := fun i => by
            have hC1 := G.Ψ_C1 i (y.β t₀) h0 hGs₀
            have hev_d := eventually_of_contDiffAt_one hC1
            have hrep := G.Ψ_rep i (y.β t₀) h0 hGs₀
            have hc0 := hC1.continuousAt
            have hc1 := hev_d.self_of_nhds.2
            let K := max (‖G.Ψ i (y.β t₀) h0 (y.β t₀)‖ + 1) (‖deriv (G.Ψ i (y.β t₀) h0) (y.β t₀)‖ + 1)
            refine ⟨K, by positivity, ?_⟩
            have hb0 : ∀ᶠ β in 𝓝 (y.β t₀), ‖G.Ψ i (y.β t₀) h0 β‖ < ‖G.Ψ i (y.β t₀) h0 (y.β t₀)‖ + 1 :=
              hc0.norm.eventually (gt_mem_nhds (lt_add_one _))
            have hb1 : ∀ᶠ β in 𝓝 (y.β t₀), ‖deriv (G.Ψ i (y.β t₀) h0) β‖ < ‖deriv (G.Ψ i (y.β t₀) h0) (y.β t₀)‖ + 1 :=
              hc1.norm.eventually (gt_mem_nhds (lt_add_one _))
            filter_upwards [hrep, hev_d, hb0, hb1] with β q1 q2 q3 q4
            refine ⟨fun hβ U₀ U hsf => ?_, q3.le.trans (le_max_left _ _), q2.1, q4.le.trans (le_max_right _ _)⟩
            have := q1 hβ U₀ U hsf
            rw [hg i β, Complex.ofReal_one, inv_one, one_mul] at this
            exact this
          choose KΨ hKΨ0 hΨ_ev using hΨ_ev
          obtain ⟨KΨm, hKΨm⟩ : ∃ k : ℝ, 0 ≤ k ∧ ∀ i : ModeIdx, KΨ i ≤ k :=
            ⟨KΨ .weak + KΨ .amp + KΨ .fast + KΨ .frame1 + KΨ .frame2,
              by have := hKΨ0 .weak; have := hKΨ0 .amp; have := hKΨ0 .fast; have := hKΨ0 .frame1; have := hKΨ0 .frame2; positivity,
              fun i => by
                have := hKΨ0 .weak; have := hKΨ0 .amp; have := hKΨ0 .fast; have := hKΨ0 .frame1; have := hKΨ0 .frame2
                cases i <;> linarith⟩
          have hev_β : ∀ᶠ β in 𝓝 (y.β t₀),
              βmin < β ∧
              (∀ i : ModeIdx,
                (∀ hβ : βmin ≤ β, ∀ (U₀ : H2Space (refA ν (y.β t₀))) (U : H2Space (refA ν β)),
                  SameFn U₀ U → G.Ψ i (y.β t₀) h0 β U₀ = (PF.five β hβ).psi i U) ∧
                ‖G.Ψ i (y.β t₀) h0 β‖ ≤ KΨm ∧
                HasDerivAt (G.Ψ i (y.β t₀) h0) (deriv (G.Ψ i (y.β t₀) h0) β) β ∧
                ‖deriv (G.Ψ i (y.β t₀) h0) β‖ ≤ KΨm) ∧
              (∃ u₁ u₂ v₁ v₂, ClassicalNeumann (refFaU ν β) u₁ u₂ ∧ ClassicalNeumann (refFaV ν β) v₁ v₂ ∧
                ∀ x ≥ 0, (|refFaU ν β x| ≤ Cfa * (1 + x) ^ 4 ∧ |u₁ x| ≤ Cfa * (1 + x) ^ 4 ∧ |u₂ x| ≤ Cfa * (1 + x) ^ 4) ∧
                  (|refFaV ν β x| ≤ Cfa * (1 + x) ^ 4 ∧ |v₁ x| ≤ Cfa * (1 + x) ^ 4 ∧ |v₂ x| ≤ Cfa * (1 + x) ^ 4) ∧
                  (|refFaDotU ν β x| ≤ Cfa * (1 + x) ^ 4 ∧ |refFaDotV ν β x| ≤ Cfa * (1 + x) ^ 4) ∧
                  |refF0U ν β x| ≤ Cfa * (1 + x) ^ 4) ∧
              (|refA ν β| ≤ Cpr ∧ |refMu ν β| ≤ Cpr ∧ ∀ x ≥ 0,
                |Dyn.profF ν β x| ≤ Cpr * (1 + x) ^ 2 ∧ |Dyn.profF' ν β x| ≤ Cpr * (1 + x) ∧
                |Dyn.profW' ν β x| ≤ Cpr * (1 + x) ∧ Real.exp (Dyn.profW ν β x) ≤ Cpr) := by
            have hmin_lt : βmin < y.β t₀ := lt_of_le_of_lt G.hβs hGs₀
            filter_upwards [lt_mem_nhds hmin_lt, hΨ_ev .weak, hΨ_ev .amp, hΨ_ev .fast, hΨ_ev .frame1,
              hΨ_ev .frame2, hev_fa, hev_pr] with β hlt qw qa qf q1 q2 qfa qpr
            refine ⟨hlt, fun i => ?_, qfa, qpr⟩
            match i with
            | .weak => exact ⟨qw.1, qw.2.1.trans (hKΨm.2 .weak), qw.2.2.1, qw.2.2.2.trans (hKΨm.2 .weak)⟩
            | .amp => exact ⟨qa.1, qa.2.1.trans (hKΨm.2 .amp), qa.2.2.1, qa.2.2.2.trans (hKΨm.2 .amp)⟩
            | .fast => exact ⟨qf.1, qf.2.1.trans (hKΨm.2 .fast), qf.2.2.1, qf.2.2.2.trans (hKΨm.2 .fast)⟩
            | .frame1 => exact ⟨q1.1, q1.2.1.trans (hKΨm.2 .frame1), q1.2.2.1, q1.2.2.2.trans (hKΨm.2 .frame1)⟩
            | .frame2 => exact ⟨q2.1, q2.2.1.trans (hKΨm.2 .frame2), q2.2.2.1, q2.2.2.2.trans (hKΨm.2 .frame2)⟩
          obtain ⟨δ, hδ, hBall⟩ := Metric.eventually_nhds_iff_ball.mp hev_β
          have hcR0 : ContinuousWithinAt (fun t => if ht : βmin ≤ y.β t then
              toX2 (refA ν (y.β t₀)) ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) else 0)
              (Icc s₀ s) t₀ := ((hrc_b (refA ν (y.β t₀)) ha₀).2.1.mono hsub) t₀ ht₀
          have hcφd0 : ∀ j : ModeIdx, ContinuousWithinAt
              (fun t => toX2 (refA ν (y.β t₀)) (phiDotU PF (y.β t) j) (phiDotV PF (y.β t) j)) (Icc s₀ s) t₀ := fun j =>
            (hphi_C1 (refA ν (y.β t₀)) ha₀ j (y.β t₀) (H_pC1 t₀ (hsub ht₀))).2.1.comp_continuousWithinAt
              ((hctx.cont_β.mono hsub) t₀ ht₀)
          let KR := ‖if ht : βmin ≤ y.β t₀ then toX2 (refA ν (y.β t₀)) ((y.state t₀).remRu PF ρ χ F T ht)
            ((y.state t₀).remRv PF ρ χ F T ht) else 0‖ + 1
          let Kφd := (‖toX2 (refA ν (y.β t₀)) (phiDotU PF (y.β t₀) .weak) (phiDotV PF (y.β t₀) .weak)‖ + 1) +
            (‖toX2 (refA ν (y.β t₀)) (phiDotU PF (y.β t₀) .amp) (phiDotV PF (y.β t₀) .amp)‖ + 1) +
            (‖toX2 (refA ν (y.β t₀)) (phiDotU PF (y.β t₀) .fast) (phiDotV PF (y.β t₀) .fast)‖ + 1) +
            (‖toX2 (refA ν (y.β t₀)) (phiDotU PF (y.β t₀) .frame1) (phiDotV PF (y.β t₀) .frame1)‖ + 1) +
            (‖toX2 (refA ν (y.β t₀)) (phiDotU PF (y.β t₀) .frame2) (phiDotV PF (y.β t₀) .frame2)‖ + 1)
          have hev_t : ∀ᶠ t in 𝓝[Icc s₀ s] t₀,
              y.β t ∈ ball (y.β t₀) δ ∧
              ‖if ht : βmin ≤ y.β t then toX2 (refA ν (y.β t₀)) ((y.state t).remRu PF ρ χ F T ht)
                ((y.state t).remRv PF ρ χ F T ht) else 0‖ ≤ KR ∧
              ∀ j : ModeIdx, ‖toX2 (refA ν (y.β t₀)) (phiDotU PF (y.β t) j) (phiDotV PF (y.β t) j)‖ ≤ Kφd := by
            have e1 := ((hctx.cont_β.mono hsub) t₀ ht₀).eventually (isOpen_ball.mem_nhds (mem_ball_self hδ))
            have e2 := hcR0.norm.eventually (gt_mem_nhds (show _ < KR by dsimp only [KR]; linarith))
            have eφ : ∀ j : ModeIdx, ∀ᶠ t in 𝓝[Icc s₀ s] t₀,
                ‖toX2 (refA ν (y.β t₀)) (phiDotU PF (y.β t) j) (phiDotV PF (y.β t) j)‖ ≤ Kφd := fun j => by
              have h1 := (hcφd0 j).norm.eventually (gt_mem_nhds (lt_add_one _))
              filter_upwards [h1] with t ht
              have hle : ‖toX2 (refA ν (y.β t₀)) (phiDotU PF (y.β t₀) j) (phiDotV PF (y.β t₀) j)‖ + 1 ≤ Kφd := by
                dsimp only [Kφd]
                cases j <;> linarith [
                  norm_nonneg (toX2 (refA ν (y.β t₀)) (phiDotU PF (y.β t₀) .weak) (phiDotV PF (y.β t₀) .weak)),
                  norm_nonneg (toX2 (refA ν (y.β t₀)) (phiDotU PF (y.β t₀) .amp) (phiDotV PF (y.β t₀) .amp)),
                  norm_nonneg (toX2 (refA ν (y.β t₀)) (phiDotU PF (y.β t₀) .fast) (phiDotV PF (y.β t₀) .fast)),
                  norm_nonneg (toX2 (refA ν (y.β t₀)) (phiDotU PF (y.β t₀) .frame1) (phiDotV PF (y.β t₀) .frame1)),
                  norm_nonneg (toX2 (refA ν (y.β t₀)) (phiDotU PF (y.β t₀) .frame2) (phiDotV PF (y.β t₀) .frame2))]
              exact ht.le.trans hle
            filter_upwards [e1, e2, eφ .weak, eφ .amp, eφ .fast, eφ .frame1, eφ .frame2] with t q1 q2 qw qa qf qr1 qr2
            exact ⟨q1, q2.le, fun j => match j with
              | .weak => qw | .amp => qa | .fast => qf | .frame1 => qr1 | .frame2 => qr2⟩
          obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev_t
          let Cloc := max (max (KΨm * M0) (M2 * KΨm * KR)) (max (KΨm * Kφd) (max Cfa (max Cpr 1)))
          have hCloc1 : 1 ≤ Cloc :=
            (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
          refine ⟨Cloc, Filter.eventually_iff_exists_mem.mpr ⟨ball t₀ η, isOpen_ball.mem_nhds (mem_ball_self hη),
            fun t ht hts htm => ?_⟩⟩
          obtain ⟨hβ_ball, hR_bd, hφd_bd⟩ := hη_sub ⟨ht, hts⟩
          obtain ⟨_, hΨ_t, hfa_t, hpr_t⟩ := hBall (y.β t) hβ_ball
          refine ⟨hCloc1, fun i => ?_, fun x hx => ?_⟩
          · refine ⟨fun D u v hD hmem hpt => ?_, ?_, fun j => ?_⟩
            · have hsf : SameFn (toX2 (refA ν (y.β t₀)) u v) (toX2 (refA ν (y.β t)) u v) :=
                sameFn_toX2 (hmem (refA ν (y.β t₀)) ha₀).1 (hmem (refA ν (y.β t₀)) ha₀).2
                  (hmem (refA ν (y.β t)) (PF.coupled (y.β t) htm).ha).1 (hmem (refA ν (y.β t)) (PF.coupled (y.β t) htm).ha).2
              have hrep := (hΨ_t i).1 htm _ _ hsf
              have hval : (PF.five (y.β t) htm).psiFn i u v = (G.Ψ i (y.β t₀) h0 (y.β t) (toX2 (refA ν (y.β t₀)) u v)).re := by
                rw [hrep]; rfl
              rw [hval]
              have hnorm := hM0 D u v hD hpt
              calc |(G.Ψ i (y.β t₀) h0 (y.β t) (toX2 (refA ν (y.β t₀)) u v)).re|
                  ≤ ‖G.Ψ i (y.β t₀) h0 (y.β t) (toX2 (refA ν (y.β t₀)) u v)‖ := Complex.abs_re_le_norm _
                _ ≤ ‖G.Ψ i (y.β t₀) h0 (y.β t)‖ * ‖toX2 (refA ν (y.β t₀)) u v‖ := (G.Ψ _ _ _ _).le_opNorm _
                _ ≤ KΨm * (D * M0) := mul_le_mul (hΨ_t i).2.1 hnorm (norm_nonneg _) hKΨm.1
                _ = (KΨm * M0) * D := by ring
                _ ≤ Cloc * D := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hD
            · have hmem_R : ∀ b : ℝ, 0 < b →
                  MemLp (fun x => (((y.state t).remRu PF ρ χ F T htm x : ℝ) : ℂ)) 2 (ouMeasure b) ∧
                  MemLp (fun x => (((y.state t).remRv PF ρ χ F T htm x : ℝ) : ℂ)) 2 (ouMeasure b) := fun b hb =>
                (hrc_b b hb).1 t (hsub hts) htm |>.1
              let Ru := (y.state t).remRu PF ρ χ F T htm
              let Rv := (y.state t).remRv PF ρ χ F T htm
              have hev_fn : (fun β' => if h : βmin ≤ β' then (PF.five β' h).psiFn i Ru Rv else 0) =ᶠ[𝓝 (y.β t)]
                  fun β' => (G.Ψ i (y.β t₀) h0 β' (toX2 (refA ν (y.β t₀)) Ru Rv)).re := by
                filter_upwards [isOpen_ball.mem_nhds hβ_ball] with β' hβ'
                obtain ⟨hmin', hΨ', -, -⟩ := hBall β' hβ'
                rw [dite_eq_left hmin'.le]
                have hsf := sameFn_toX2 (hmem_R (refA ν (y.β t₀)) ha₀).1 (hmem_R (refA ν (y.β t₀)) ha₀).2
                  (hmem_R (refA ν β') (PF.coupled β' hmin'.le).ha).1 (hmem_R (refA ν β') (PF.coupled β' hmin'.le).ha).2
                have hrep := (hΨ' i).1 hmin'.le _ _ hsf
                rw [hrep]; rfl
              have hderiv : deriv (fun β' => if h : βmin ≤ β' then (PF.five β' h).psiFn i Ru Rv else 0) (y.β t) =
                  (deriv (G.Ψ i (y.β t₀) h0) (y.β t) (toX2 (refA ν (y.β t₀)) Ru Rv)).re := by
                rw [hev_fn.deriv_eq]
                have hd1 : HasDerivAt (fun β' => G.Ψ i (y.β t₀) h0 β' (toX2 (refA ν (y.β t₀)) Ru Rv))
                    (deriv (G.Ψ i (y.β t₀) h0) (y.β t) (toX2 (refA ν (y.β t₀)) Ru Rv)) (y.β t) :=
                  ((ContinuousLinearMap.apply ℂ ℂ (toX2 (refA ν (y.β t₀)) Ru Rv)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
                    (y.β t) (hΨ_t i).2.2.1
                exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (y.β t) hd1).deriv
              unfold psiDotFn refDot
              rw [hderiv, abs_mul]
              rw [dite_eq_left htm] at hR_bd
              calc |y.β t| * |(deriv (G.Ψ i (y.β t₀) h0) (y.β t) (toX2 (refA ν (y.β t₀)) Ru Rv)).re|
                  ≤ M2 * (‖deriv (G.Ψ i (y.β t₀) h0) (y.β t)‖ * ‖toX2 (refA ν (y.β t₀)) Ru Rv‖) :=
                    mul_le_mul (hM2 t hts).1
                      ((Complex.abs_re_le_norm _).trans (ContinuousLinearMap.le_opNorm (deriv (G.Ψ i (y.β t₀) h0) (y.β t)) _))
                      (abs_nonneg _) (by linarith only [hM2_ge])
                _ ≤ M2 * (KΨm * KR) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul (hΨ_t i).2.2.2 hR_bd (norm_nonneg _) hKΨm.1) (by linarith only [hM2_ge])
                _ = M2 * KΨm * KR := by ring
                _ ≤ Cloc := (le_max_right _ _).trans (le_max_left _ _)
            · have hmem_φd : ∀ b : ℝ, 0 < b →
                  MemLp (fun x => (phiDotU PF (y.β t) j x : ℂ)) 2 (ouMeasure b) ∧
                  MemLp (fun x => (phiDotV PF (y.β t) j x : ℂ)) 2 (ouMeasure b) := fun b hb =>
                ⟨(hphi_C1 b hb j (y.β t) (H_pC1 t (hsub hts))).2.2.1,
                 (hphi_C1 b hb j (y.β t) (H_pC1 t (hsub hts))).2.2.2⟩
              have hsf := sameFn_toX2 (hmem_φd (refA ν (y.β t₀)) ha₀).1 (hmem_φd (refA ν (y.β t₀)) ha₀).2
                (hmem_φd (refA ν (y.β t)) (PF.coupled (y.β t) htm).ha).1 (hmem_φd (refA ν (y.β t)) (PF.coupled (y.β t) htm).ha).2
              have hrep := (hΨ_t i).1 htm _ _ hsf
              have hval : (PF.five (y.β t) htm).psiFn i (phiDotU PF (y.β t) j) (phiDotV PF (y.β t) j) =
                  (G.Ψ i (y.β t₀) h0 (y.β t) (toX2 (refA ν (y.β t₀)) (phiDotU PF (y.β t) j) (phiDotV PF (y.β t) j))).re := by
                rw [hrep]; rfl
              rw [hval]
              calc |(G.Ψ i (y.β t₀) h0 (y.β t) _).re|
                  ≤ ‖G.Ψ i (y.β t₀) h0 (y.β t)‖ * ‖toX2 (refA ν (y.β t₀)) (phiDotU PF (y.β t) j) (phiDotV PF (y.β t) j)‖ :=
                    (Complex.abs_re_le_norm _).trans ((G.Ψ _ _ _ _).le_opNorm _)
                _ ≤ KΨm * Kφd := mul_le_mul (hΨ_t i).2.1 (hφd_bd j) (norm_nonneg _) hKΨm.1
                _ ≤ Cloc := (le_max_left _ _).trans (le_max_right _ _)
          · obtain ⟨u₁, u₂, v₁, v₂, cu, cv, hfb⟩ := hfa_t
            obtain ⟨⟨a1, a2, _⟩, ⟨a3, a4, _⟩, ⟨a5, a6⟩, a7⟩ := hfb x hx.le
            obtain ⟨b1, _, _, b2⟩ := hpr_t.2.2 x hx.le
            have hdu : deriv (refFaU ν (y.β t)) x = u₁ x := (ClassicalNeumann.deriv_eq cu hx).1
            have hdv : deriv (refFaV ν (y.β t)) x = v₁ x := (ClassicalNeumann.deriv_eq cv hx).1
            have hCfa_le : Cfa ≤ Cloc := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
            have hCpr_le : Cpr ≤ Cloc := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
            have h14 : 0 ≤ (1 + x) ^ 4 := by positivity
            have h12 : 0 ≤ (1 + x) ^ 2 := by positivity
            rw [hdu, hdv]
            exact ⟨a1.trans (mul_le_mul_of_nonneg_right hCfa_le h14),
              a2.trans (mul_le_mul_of_nonneg_right hCfa_le h14),
              a3.trans (mul_le_mul_of_nonneg_right hCfa_le h14),
              a4.trans (mul_le_mul_of_nonneg_right hCfa_le h14),
              a5.trans (mul_le_mul_of_nonneg_right hCfa_le h14),
              a6.trans (mul_le_mul_of_nonneg_right hCfa_le h14),
              a7.trans (mul_le_mul_of_nonneg_right hCfa_le h14),
              b1.trans (mul_le_mul_of_nonneg_right hCpr_le h12),
              b2.trans hCpr_le⟩
        obtain ⟨C, hC⟩ := Exact.bdd_of_locally hK_t
          (P := fun t C => t ∈ Icc s₀ s → ∀ ht : βmin ≤ y.β t,
            1 ≤ C ∧
            (∀ i : ModeIdx,
              (∀ (D : ℝ) (u v : ℝ → ℝ), 0 ≤ D →
                (∀ b : ℝ, 0 < b → MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b) ∧
                  MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)) →
                (∀ x > 0, |u x| ≤ D * (1 + x) ^ 4 ∧ |v x| ≤ D * (1 + x) ^ 4) →
                |(PF.five (y.β t) ht).psiFn i u v| ≤ C * D) ∧
              |psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht)| ≤ C ∧
              (∀ j : ModeIdx, |(PF.five (y.β t) ht).psiFn i (phiDotU PF (y.β t) j) (phiDotV PF (y.β t) j)| ≤ C)) ∧
            (∀ x > 0,
              |refFaU ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧ |deriv (refFaU ν (y.β t)) x| ≤ C * (1 + x) ^ 4 ∧
              |refFaV ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧ |deriv (refFaV ν (y.β t)) x| ≤ C * (1 + x) ^ 4 ∧
              |refFaDotU ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧ |refFaDotV ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧
              |refF0U ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧
              |Dyn.profF ν (y.β t) x| ≤ C * (1 + x) ^ 2 ∧ profEvalE ν (y.β t) x ≤ C))
          (fun t K K' hKK' hK ht htm =>
            let ⟨h1, h2, h3⟩ := hK ht htm
            ⟨h1.trans hKK', fun i =>
              ⟨fun D u v hD hm hp => ((h2 i).1 D u v hD hm hp).trans (mul_le_mul_of_nonneg_right hKK' hD),
               (h2 i).2.1.trans hKK', fun j => ((h2 i).2.2 j).trans hKK'⟩,
             fun x hx =>
              let ⟨a1, a2, a3, a4, a5, a6, a7, b1, b2⟩ := h3 x hx
              ⟨a1.trans (mul_le_mul_of_nonneg_right hKK' (by positivity)),
               a2.trans (mul_le_mul_of_nonneg_right hKK' (by positivity)),
               a3.trans (mul_le_mul_of_nonneg_right hKK' (by positivity)),
               a4.trans (mul_le_mul_of_nonneg_right hKK' (by positivity)),
               a5.trans (mul_le_mul_of_nonneg_right hKK' (by positivity)),
               a6.trans (mul_le_mul_of_nonneg_right hKK' (by positivity)),
               a7.trans (mul_le_mul_of_nonneg_right hKK' (by positivity)),
               b1.trans (mul_le_mul_of_nonneg_right hKK' (by positivity)),
               b2.trans hKK'⟩⟩)
          hloc
        have h0 := hC s₀ ⟨le_rfl, hs.1.le⟩ ⟨le_rfl, hs.1.le⟩ (H_min s₀ ⟨le_rfl, hctx.s₀_lt_s₁.le⟩)
        exact ⟨C, h0.1, fun t ht htm => ⟨(hC t ht ht htm).2.1, (hC t ht ht htm).2.2⟩⟩
      -- Assemble `CG` for `‖Gf t‖ ≤ CG * (1 + (t - s₀)^{-1/2})`!
      obtain ⟨C3sc, hC3sc_def⟩ : ∃ c : ℝ, c =
          (|Ss.eig .weak + as| * ‖Ss.psi .weak‖ + |Ss.eig .amp + as| * ‖Ss.psi .amp‖) *
            (M1 + M1 ^ 2 * ‖refColAt ν (y.β s) as‖) := ⟨_, rfl⟩
      have hC3sc0 : 0 ≤ C3sc := by rw [hC3sc_def]; positivity
      obtain ⟨Cdiv, hCdiv_def⟩ : ∃ c : ℝ, c =
          M1 * (Csrc * Mnorm4 + 2 * Cu * Csrc * M2 + 2 * M1 * Cu * M2 + 2 * M1 ^ 2 * (M2 + 2 * Cu * M2)) := ⟨_, rfl⟩
      have hCdiv0 : 0 ≤ Cdiv := by
        rw [hCdiv_def]; have := hM1_ge; have := hM2_ge; have := hCu_ge; positivity
      obtain ⟨CbarW, hCbarW_def⟩ : ∃ c : ℝ, c = M1 * (Mv + (M2 + M1) * Cu + 2 * M1 * Cmode) := ⟨_, rfl⟩
      have hCbarW0 : 0 ≤ CbarW := by
        rw [hCbarW_def]; have := hM1_ge; have := hM2_ge; have := hCu_ge; have := hCmode_ge; positivity
      obtain ⟨CdilW, hCdilW_def⟩ : ∃ c : ℝ, c = M1 * (Csrc + (M2 + M1) * Cu + 2 * M1 * Cmode) := ⟨_, rfl⟩
      have hCdilW0 : 0 ≤ CdilW := by
        rw [hCdilW_def]; have := hM1_ge; have := hM2_ge; have := hCu_ge; have := hCmode_ge; positivity
      obtain ⟨CJ, hCJ_def⟩ : ∃ c : ℝ, c =
          2 * M1 * CdilW + 2 * M1 * CbarW + 2 * (2 * Cu * CbarW + 2 * Cu ^ 2 * CbarW) +
          8 * M1 ^ 3 * Cu + C3sc * Cmode + M1 ^ 3 * Cu + 2 * Cu * (M1 * (M1 + M1 ^ 2)) := ⟨_, rfl⟩
      have hCJ0 : 0 ≤ CJ := by
        rw [hCJ_def]; have := hM1_ge; have := hCu_ge; have := hCmode_ge; positivity
      obtain ⟨CG, hCG_def⟩ : ∃ c : ℝ, c = Cdiv + CJ * Mnorm + M1 * ‖refColAt ν (y.β s) as‖ + M1 := ⟨_, rfl⟩
      have hCG0 : 0 ≤ CG := by rw [hCG_def]; have := hM1_ge; positivity
      refine ⟨CG, hCG0, fun t ht => ?_⟩
      have ht_cc : t ∈ Icc s₀ s := Ioo_subset_Icc_self ht
      have ht_S : t ∈ Icc s₀ S := hsub ht_cc
      have ht_ooS : t ∈ Ioo s₀ S := ⟨ht.1, lt_trans ht.2 hs.2⟩
      have htm : βmin ≤ y.β t := H_min t ht_S
      have hW_ge1 : 1 ≤ 1 + (t - s₀) ^ (-(1 / 2 : ℝ)) := by
        have : 0 ≤ (t - s₀) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (sub_nonneg.mpr ht.1.le) _
        linarith only [this]
      have hW0 : 0 ≤ 1 + (t - s₀) ^ (-(1 / 2 : ℝ)) := by linarith only [hW_ge1]
      dsimp only [Gf]; rw [dite_eq_left htm]
      unfold frozenForcingF'; dsimp only
      obtain ⟨hJi_le, he_le, hε_le, ha_le, hμ_le, hk_le, hdk_le, hE_le, hqw_le, hqa_le, hbar1_le⟩ := hM1 t ht_cc
      obtain ⟨_, hb_le, _, hφw_le, hφa_le, hφdw_le, hφda_le⟩ := hM2 t ht_cc
      rw [dite_eq_left htm] at hE_le hqw_le hqa_le hφw_le hφa_le
      have has_le : |as| ≤ M1 := (hM1 s ⟨hs.1.le, le_rfl⟩).2.2.2.1
      have hμs_le : |(y.state s).mu ν| ≤ M1 := (hM1 s ⟨hs.1.le, le_rfl⟩).2.2.2.2.1
      have hG2_bd : ‖((pairDefectE PF ρ χ F T y s₀ s t htm : ℝ) : ℂ)‖ ≤ CG * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have hM1_CG : M1 ≤ CG := by
          rw [hCG_def]
          have : 0 ≤ Cdiv + CJ * Mnorm + M1 * ‖refColAt ν (y.β s) as‖ := by have := hM1_ge; positivity
          linarith only [this]
        exact (hE_le.trans hM1_CG).trans (le_mul_of_one_le_right hCG0 hW_ge1)
      -- Bound `‖toX2 as dividedH_u' dividedH_v'‖ ≤ Cdiv * (1 + (t - s₀)^{-1/2})` and `MemLp`
      have hdiv_all :
          MemLp (fun x => (dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t htm x : ℂ)) 2 (ouMeasure as) ∧
          MemLp (fun x => (dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t htm x : ℂ)) 2 (ouMeasure as) ∧
          ‖toX2 as (dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t htm)
            (dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t htm)‖ ≤ Cdiv * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
        let S_t := PF.five (y.β t) htm
        let gu := y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t
        let gv := y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t
        let Ru := (y.state t).remRu PF ρ χ F T htm
        let Rv := (y.state t).remRv PF ρ χ F T htm
        let Jt := y.factorJ ν ρ s₀ t
        let et := (y.state t).speedE ν ρ
        have m_src := hsrc_mem t ht_ooS as has
        have mφt : ∀ i : ModeIdx,
            MemLp (fun x => (S_t.phiU i x : ℂ)) 2 (ouMeasure as) ∧
            MemLp (fun x => (S_t.phiV i x : ℂ)) 2 (ouMeasure as) := fun i =>
          ⟨memLp_complex ((h_col_cl (y.β t) htm (H_col_cl t ht_S) i).1.memLp0 has),
           memLp_complex ((h_col_cl (y.β t) htm (H_col_cl t ht_S) i).2.memLp0 has)⟩
        have mφd : ∀ i : ModeIdx,
            MemLp (fun x => (phiDotU PF (y.β t) i x : ℂ)) 2 (ouMeasure as) ∧
            MemLp (fun x => (phiDotV PF (y.β t) i x : ℂ)) 2 (ouMeasure as) := fun i =>
          ⟨(hphi_C1 as has i (y.β t) (H_pC1 t ht_S)).2.2.1, (hphi_C1 as has i (y.β t) (H_pC1 t ht_S)).2.2.2⟩
        have hM_eq : ∀ i : ModeIdx,
            toX2 as (projPhiDotU PF (y.β t) htm i) (projPhiDotV PF (y.β t) htm i) =
              toX2 as (phiDotU PF (y.β t) i) (phiDotV PF (y.β t) i) -
                ((S_t.psiFn .weak (phiDotU PF (y.β t) i) (phiDotV PF (y.β t) i) : ℝ) : ℂ) • colIn S_t .weak as -
                ((S_t.psiFn .amp (phiDotU PF (y.β t) i) (phiDotV PF (y.β t) i) : ℝ) : ℂ) • colIn S_t .amp as := fun i => by
          unfold colIn
          rw [smul_toX2_real _ (mφt .weak).1 (mφt .weak).2, smul_toX2_real _ (mφt .amp).1 (mφt .amp).2]
          have m1u := memLp_real_mul' (S_t.psiFn .weak (phiDotU PF (y.β t) i) (phiDotV PF (y.β t) i)) (mφt .weak).1
          have m1v := memLp_real_mul' (S_t.psiFn .weak (phiDotU PF (y.β t) i) (phiDotV PF (y.β t) i)) (mφt .weak).2
          have m2u := memLp_real_mul' (S_t.psiFn .amp (phiDotU PF (y.β t) i) (phiDotV PF (y.β t) i)) (mφt .amp).1
          have m2v := memLp_real_mul' (S_t.psiFn .amp (phiDotU PF (y.β t) i) (phiDotV PF (y.β t) i)) (mφt .amp).2
          rw [sub_toX2_real (mφd i).1 (mφd i).2 m1u m1v]
          have mdu := memLp_real_sub' (mφd i).1 m1u
          have mdv := memLp_real_sub' (mφd i).2 m1v
          rw [sub_toX2_real mdu mdv m2u m2v]
          unfold toX2 projPhiDotU projPhiDotV
          simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
          refine Prod.ext ?_ ?_
          · dsimp only; congr 1; funext x; push_cast; ring
          · dsimp only; congr 1; funext x; push_cast; ring
        have hM_norm : ∀ i : ModeIdx, (i = .weak ∨ i = .amp) →
            ‖toX2 as (projPhiDotU PF (y.β t) htm i) (projPhiDotV PF (y.β t) htm i)‖ ≤ M2 + 2 * Cu * M2 := fun i hi => by
          rw [hM_eq i]
          have h1 := norm_sub_le (toX2 as (phiDotU PF (y.β t) i) (phiDotV PF (y.β t) i) -
              ((S_t.psiFn .weak (phiDotU PF (y.β t) i) (phiDotV PF (y.β t) i) : ℝ) : ℂ) • colIn S_t .weak as)
            (((S_t.psiFn .amp (phiDotU PF (y.β t) i) (phiDotV PF (y.β t) i) : ℝ) : ℂ) • colIn S_t .amp as)
          have h2 := norm_sub_le (toX2 as (phiDotU PF (y.β t) i) (phiDotV PF (y.β t) i))
            (((S_t.psiFn .weak (phiDotU PF (y.β t) i) (phiDotV PF (y.β t) i) : ℝ) : ℂ) • colIn S_t .weak as)
          have b0 : ‖toX2 as (phiDotU PF (y.β t) i) (phiDotV PF (y.β t) i)‖ ≤ M2 := by
            rcases hi with rfl | rfl
            · exact hφdw_le
            · exact hφda_le
          have bw : ‖((S_t.psiFn .weak (phiDotU PF (y.β t) i) (phiDotV PF (y.β t) i) : ℝ) : ℂ) • colIn S_t .weak as‖ ≤ Cu * M2 := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul ((hCu t ht_cc htm).1 .weak |>.2.2 i) hφw_le (norm_nonneg _) (by linarith only [hCu_ge])
          have ba : ‖((S_t.psiFn .amp (phiDotU PF (y.β t) i) (phiDotV PF (y.β t) i) : ℝ) : ℂ) • colIn S_t .amp as‖ ≤ Cu * M2 := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul ((hCu t ht_cc htm).1 .amp |>.2.2 i) hφa_le (norm_nonneg _) (by linarith only [hCu_ge])
          linarith only [h1, h2, b0, bw, ba]
        have mM : ∀ i : ModeIdx,
            MemLp (fun x => (projPhiDotU PF (y.β t) htm i x : ℂ)) 2 (ouMeasure as) ∧
            MemLp (fun x => (projPhiDotV PF (y.β t) htm i x : ℂ)) 2 (ouMeasure as) := fun i => by
          unfold projPhiDotU projPhiDotV
          simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
          exact ⟨memLp_real_sub' (mφd i).1 (memLp_real_add' (memLp_real_mul' _ (mφt .weak).1) (memLp_real_mul' _ (mφt .amp).1)),
            memLp_real_sub' (mφd i).2 (memLp_real_add' (memLp_real_mul' _ (mφt .weak).2) (memLp_real_mul' _ (mφt .amp).2))⟩
        have hdiv_eq : toX2 as (dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t htm)
              (dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t htm) =
            ((Jt⁻¹ : ℝ) : ℂ) •
              ((toX2 as gu gv -
                ((S_t.psiFn .weak gu gv : ℝ) : ℂ) • colIn S_t .weak as -
                ((S_t.psiFn .amp gu gv : ℝ) : ℂ) • colIn S_t .amp as) -
              ((et * psiDotFn PF (y.β t) .weak Ru Rv : ℝ) : ℂ) • colIn S_t .weak as -
              ((et * psiDotFn PF (y.β t) .amp Ru Rv : ℝ) : ℂ) • colIn S_t .amp as -
              ((et * (y.state t).modeQ PF ρ χ F T htm .weak : ℝ) : ℂ) •
                toX2 as (projPhiDotU PF (y.β t) htm .weak) (projPhiDotV PF (y.β t) htm .weak) -
              ((et * (y.state t).modeQ PF ρ χ F T htm .amp : ℝ) : ℂ) •
                toX2 as (projPhiDotU PF (y.β t) htm .amp) (projPhiDotV PF (y.β t) htm .amp)) := by
          unfold colIn
          rw [smul_toX2_real _ (mφt .weak).1 (mφt .weak).2, smul_toX2_real _ (mφt .amp).1 (mφt .amp).2,
            smul_toX2_real _ (mφt .weak).1 (mφt .weak).2, smul_toX2_real _ (mφt .amp).1 (mφt .amp).2,
            smul_toX2_real _ (mM .weak).1 (mM .weak).2, smul_toX2_real _ (mM .amp).1 (mM .amp).2]
          have m1u := memLp_real_mul' (S_t.psiFn .weak gu gv) (mφt .weak).1
          have m1v := memLp_real_mul' (S_t.psiFn .weak gu gv) (mφt .weak).2
          have m2u := memLp_real_mul' (S_t.psiFn .amp gu gv) (mφt .amp).1
          have m2v := memLp_real_mul' (S_t.psiFn .amp gu gv) (mφt .amp).2
          have m3u := memLp_real_mul' (et * psiDotFn PF (y.β t) .weak Ru Rv) (mφt .weak).1
          have m3v := memLp_real_mul' (et * psiDotFn PF (y.β t) .weak Ru Rv) (mφt .weak).2
          have m4u := memLp_real_mul' (et * psiDotFn PF (y.β t) .amp Ru Rv) (mφt .amp).1
          have m4v := memLp_real_mul' (et * psiDotFn PF (y.β t) .amp Ru Rv) (mφt .amp).2
          have m5u := memLp_real_mul' (et * (y.state t).modeQ PF ρ χ F T htm .weak) (mM .weak).1
          have m5v := memLp_real_mul' (et * (y.state t).modeQ PF ρ χ F T htm .weak) (mM .weak).2
          have m6u := memLp_real_mul' (et * (y.state t).modeQ PF ρ χ F T htm .amp) (mM .amp).1
          have m6v := memLp_real_mul' (et * (y.state t).modeQ PF ρ χ F T htm .amp) (mM .amp).2
          rw [sub_toX2_real m_src.1 m_src.2 m1u m1v]
          have d1u := memLp_real_sub' m_src.1 m1u
          have d1v := memLp_real_sub' m_src.2 m1v
          rw [sub_toX2_real d1u d1v m2u m2v]
          have d2u := memLp_real_sub' d1u m2u
          have d2v := memLp_real_sub' d1v m2v
          rw [sub_toX2_real d2u d2v m3u m3v]
          have d3u := memLp_real_sub' d2u m3u
          have d3v := memLp_real_sub' d2v m3v
          rw [sub_toX2_real d3u d3v m4u m4v]
          have d4u := memLp_real_sub' d3u m4u
          have d4v := memLp_real_sub' d3v m4v
          rw [sub_toX2_real d4u d4v m5u m5v]
          have d5u := memLp_real_sub' d4u m5u
          have d5v := memLp_real_sub' d4v m5v
          rw [sub_toX2_real d5u d5v m6u m6v]
          have d6u := memLp_real_sub' d5u m6u
          have d6v := memLp_real_sub' d5v m6v
          rw [smul_toX2_real Jt⁻¹ d6u d6v]
          unfold toX2 dividedH_u' dividedH_v'
          simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
          refine Prod.ext ?_ ?_
          · dsimp only; congr 1; funext x; push_cast; ring
          · dsimp only; congr 1; funext x; push_cast; ring
        have hmH_pair :
            MemLp (fun x => (dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t htm x : ℂ)) 2 (ouMeasure as) ∧
            MemLp (fun x => (dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t htm x : ℂ)) 2 (ouMeasure as) := by
          have m1u := memLp_real_mul' (S_t.psiFn .weak gu gv) (mφt .weak).1
          have m1v := memLp_real_mul' (S_t.psiFn .weak gu gv) (mφt .weak).2
          have m2u := memLp_real_mul' (S_t.psiFn .amp gu gv) (mφt .amp).1
          have m2v := memLp_real_mul' (S_t.psiFn .amp gu gv) (mφt .amp).2
          have m3u := memLp_real_mul' (et * psiDotFn PF (y.β t) .weak Ru Rv) (mφt .weak).1
          have m3v := memLp_real_mul' (et * psiDotFn PF (y.β t) .weak Ru Rv) (mφt .weak).2
          have m4u := memLp_real_mul' (et * psiDotFn PF (y.β t) .amp Ru Rv) (mφt .amp).1
          have m4v := memLp_real_mul' (et * psiDotFn PF (y.β t) .amp Ru Rv) (mφt .amp).2
          have m5u := memLp_real_mul' (et * (y.state t).modeQ PF ρ χ F T htm .weak) (mM .weak).1
          have m5v := memLp_real_mul' (et * (y.state t).modeQ PF ρ χ F T htm .weak) (mM .weak).2
          have m6u := memLp_real_mul' (et * (y.state t).modeQ PF ρ χ F T htm .amp) (mM .amp).1
          have m6v := memLp_real_mul' (et * (y.state t).modeQ PF ρ χ F T htm .amp) (mM .amp).2
          refine ⟨(memLp_real_mul' Jt⁻¹ (memLp_real_sub' (memLp_real_sub' (memLp_real_sub' (memLp_real_sub'
              (memLp_real_sub' (memLp_real_sub' m_src.1 m1u) m2u) m3u) m4u) m5u) m6u)).ae_eq (Eventually.of_forall fun x => by
                unfold dividedH_u'; simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
                dsimp only [S_t, gu, gv, Ru, Rv, Jt, et]; push_cast; ring),
            (memLp_real_mul' Jt⁻¹ (memLp_real_sub' (memLp_real_sub' (memLp_real_sub' (memLp_real_sub'
              (memLp_real_sub' (memLp_real_sub' m_src.2 m1v) m2v) m3v) m4v) m5v) m6v)).ae_eq (Eventually.of_forall fun x => by
                unfold dividedH_v'; simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
                dsimp only [S_t, gu, gv, Ru, Rv, Jt, et]; push_cast; ring)⟩
        refine ⟨hmH_pair.1, hmH_pair.2, ?_⟩
        rw [hdiv_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have hguv : ‖toX2 as gu gv‖ ≤ Csrc * Mnorm4 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
          have := hMnorm4 (Csrc * (1 + (t - s₀) ^ (-(1 / 2 : ℝ)))) gu gv (mul_nonneg hCsrc0 hW0)
            fun x hx => ⟨(hCsrc t ht x hx.le).1, (hCsrc t ht x hx.le).2.1⟩
          linarith only [this]
        have hpsi_g : ∀ i : ModeIdx, |S_t.psiFn i gu gv| ≤ Cu * Csrc * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := fun i => by
          have := (hCu t ht_cc htm).1 i |>.1 (Csrc * (1 + (t - s₀) ^ (-(1 / 2 : ℝ)))) gu gv (mul_nonneg hCsrc0 hW0)
            (hsrc_mem t ht_ooS) fun x hx => ⟨(hCsrc t ht x hx.le).1, (hCsrc t ht x hx.le).2.1⟩
          linarith only [this]
        have b1 : ‖((S_t.psiFn .weak gu gv : ℝ) : ℂ) • colIn S_t .weak as‖ ≤
            Cu * Csrc * M2 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul (hpsi_g .weak) hφw_le (norm_nonneg _) (by have := hCu_ge; positivity)).trans (le_of_eq (by ring))
        have b2 : ‖((S_t.psiFn .amp gu gv : ℝ) : ℂ) • colIn S_t .amp as‖ ≤
            Cu * Csrc * M2 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul (hpsi_g .amp) hφa_le (norm_nonneg _) (by have := hCu_ge; positivity)).trans (le_of_eq (by ring))
        have b3 : ‖((et * psiDotFn PF (y.β t) .weak Ru Rv : ℝ) : ℂ) • colIn S_t .weak as‖ ≤
            M1 * Cu * M2 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (mul_le_mul he_le ((hCu t ht_cc htm).1 .weak |>.2.1) (abs_nonneg _) (by linarith only [hM1_ge]))
            hφw_le (norm_nonneg _) (by have := hM1_ge; have := hCu_ge; positivity)).trans
            (le_mul_of_one_le_right (by have := hM1_ge; have := hCu_ge; have := hM2_ge; positivity) hW_ge1)
        have b4 : ‖((et * psiDotFn PF (y.β t) .amp Ru Rv : ℝ) : ℂ) • colIn S_t .amp as‖ ≤
            M1 * Cu * M2 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (mul_le_mul he_le ((hCu t ht_cc htm).1 .amp |>.2.1) (abs_nonneg _) (by linarith only [hM1_ge]))
            hφa_le (norm_nonneg _) (by have := hM1_ge; have := hCu_ge; positivity)).trans
            (le_mul_of_one_le_right (by have := hM1_ge; have := hCu_ge; have := hM2_ge; positivity) hW_ge1)
        have b5 : ‖((et * (y.state t).modeQ PF ρ χ F T htm .weak : ℝ) : ℂ) •
            toX2 as (projPhiDotU PF (y.β t) htm .weak) (projPhiDotV PF (y.β t) htm .weak)‖ ≤
            M1 ^ 2 * (M2 + 2 * Cu * M2) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have h1 : |et| * |(y.state t).modeQ PF ρ χ F T htm .weak| ≤ M1 ^ 2 := by
            rw [sq]; exact mul_le_mul he_le hqw_le (abs_nonneg _) (by linarith only [hM1_ge])
          exact (mul_le_mul h1 (hM_norm .weak (Or.inl rfl)) (norm_nonneg _) (by positivity)).trans
            (le_mul_of_one_le_right (by have := hM1_ge; have := hCu_ge; have := hM2_ge; positivity) hW_ge1)
        have b6 : ‖((et * (y.state t).modeQ PF ρ χ F T htm .amp : ℝ) : ℂ) •
            toX2 as (projPhiDotU PF (y.β t) htm .amp) (projPhiDotV PF (y.β t) htm .amp)‖ ≤
            M1 ^ 2 * (M2 + 2 * Cu * M2) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have h1 : |et| * |(y.state t).modeQ PF ρ χ F T htm .amp| ≤ M1 ^ 2 := by
            rw [sq]; exact mul_le_mul he_le hqa_le (abs_nonneg _) (by linarith only [hM1_ge])
          exact (mul_le_mul h1 (hM_norm .amp (Or.inr rfl)) (norm_nonneg _) (by positivity)).trans
            (le_mul_of_one_le_right (by have := hM1_ge; have := hCu_ge; have := hM2_ge; positivity) hW_ge1)
        have htri : ‖((toX2 as gu gv -
                ((S_t.psiFn .weak gu gv : ℝ) : ℂ) • colIn S_t .weak as -
                ((S_t.psiFn .amp gu gv : ℝ) : ℂ) • colIn S_t .amp as) -
              ((et * psiDotFn PF (y.β t) .weak Ru Rv : ℝ) : ℂ) • colIn S_t .weak as -
              ((et * psiDotFn PF (y.β t) .amp Ru Rv : ℝ) : ℂ) • colIn S_t .amp as -
              ((et * (y.state t).modeQ PF ρ χ F T htm .weak : ℝ) : ℂ) •
                toX2 as (projPhiDotU PF (y.β t) htm .weak) (projPhiDotV PF (y.β t) htm .weak) -
              ((et * (y.state t).modeQ PF ρ χ F T htm .amp : ℝ) : ℂ) •
                toX2 as (projPhiDotU PF (y.β t) htm .amp) (projPhiDotV PF (y.β t) htm .amp))‖ ≤
            (Csrc * Mnorm4 + 2 * Cu * Csrc * M2 + 2 * M1 * Cu * M2 + 2 * M1 ^ 2 * (M2 + 2 * Cu * M2)) *
              (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
          have h6 := norm_sub_le (toX2 as gu gv - ((S_t.psiFn .weak gu gv : ℝ) : ℂ) • colIn S_t .weak as -
              ((S_t.psiFn .amp gu gv : ℝ) : ℂ) • colIn S_t .amp as -
              ((et * psiDotFn PF (y.β t) .weak Ru Rv : ℝ) : ℂ) • colIn S_t .weak as -
              ((et * psiDotFn PF (y.β t) .amp Ru Rv : ℝ) : ℂ) • colIn S_t .amp as -
              ((et * (y.state t).modeQ PF ρ χ F T htm .weak : ℝ) : ℂ) •
                toX2 as (projPhiDotU PF (y.β t) htm .weak) (projPhiDotV PF (y.β t) htm .weak))
            (((et * (y.state t).modeQ PF ρ χ F T htm .amp : ℝ) : ℂ) •
              toX2 as (projPhiDotU PF (y.β t) htm .amp) (projPhiDotV PF (y.β t) htm .amp))
          have h5 := norm_sub_le (toX2 as gu gv - ((S_t.psiFn .weak gu gv : ℝ) : ℂ) • colIn S_t .weak as -
              ((S_t.psiFn .amp gu gv : ℝ) : ℂ) • colIn S_t .amp as -
              ((et * psiDotFn PF (y.β t) .weak Ru Rv : ℝ) : ℂ) • colIn S_t .weak as -
              ((et * psiDotFn PF (y.β t) .amp Ru Rv : ℝ) : ℂ) • colIn S_t .amp as)
            (((et * (y.state t).modeQ PF ρ χ F T htm .weak : ℝ) : ℂ) •
              toX2 as (projPhiDotU PF (y.β t) htm .weak) (projPhiDotV PF (y.β t) htm .weak))
          have h4 := norm_sub_le (toX2 as gu gv - ((S_t.psiFn .weak gu gv : ℝ) : ℂ) • colIn S_t .weak as -
              ((S_t.psiFn .amp gu gv : ℝ) : ℂ) • colIn S_t .amp as -
              ((et * psiDotFn PF (y.β t) .weak Ru Rv : ℝ) : ℂ) • colIn S_t .weak as)
            (((et * psiDotFn PF (y.β t) .amp Ru Rv : ℝ) : ℂ) • colIn S_t .amp as)
          have h3 := norm_sub_le (toX2 as gu gv - ((S_t.psiFn .weak gu gv : ℝ) : ℂ) • colIn S_t .weak as -
              ((S_t.psiFn .amp gu gv : ℝ) : ℂ) • colIn S_t .amp as)
            (((et * psiDotFn PF (y.β t) .weak Ru Rv : ℝ) : ℂ) • colIn S_t .weak as)
          have h2 := norm_sub_le (toX2 as gu gv - ((S_t.psiFn .weak gu gv : ℝ) : ℂ) • colIn S_t .weak as)
            (((S_t.psiFn .amp gu gv : ℝ) : ℂ) • colIn S_t .amp as)
          have h1 := norm_sub_le (toX2 as gu gv) (((S_t.psiFn .weak gu gv : ℝ) : ℂ) • colIn S_t .weak as)
          linarith only [h1, h2, h3, h4, h5, h6, hguv, b1, b2, b3, b4, b5, b6]
        rw [hCdiv_def]
        exact (mul_le_mul hJi_le htri (norm_nonneg _) (by linarith only [hM1_ge])).trans (le_of_eq (by ring))
      obtain ⟨mH1, mH2, hdiv_bd⟩ := hdiv_all
      -- Pointwise envelope for `defectJstU` and `defectJstV`
      have hJst_pt : ∀ x > 0,
          |defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm x| ≤
            CJ * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 6 ∧
          |defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm x| ≤
            CJ * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 6 := by
        intro x hx
        have h1x : 1 ≤ 1 + x := by linarith only [hx]
        have h1x_0 : 0 ≤ 1 + x := by linarith only [hx]
        have h14_ge1 : (1 : ℝ) ≤ (1 + x) ^ 4 := one_le_pow₀ h1x
        have h12_16 : (1 + x) ^ 2 ≤ (1 + x) ^ 6 := pow_le_pow_right₀ h1x (by norm_num)
        have h14_16 : (1 + x) ^ 4 ≤ (1 + x) ^ 6 := pow_le_pow_right₀ h1x (by norm_num)
        have h15_16 : (1 + x) ^ 5 ≤ (1 + x) ^ 6 := pow_le_pow_right₀ h1x (by norm_num)
        have h11_14 : 1 + x ≤ (1 + x) ^ 4 := by simpa only [pow_one] using pow_le_pow_right₀ h1x (by norm_num : 1 ≤ 4)
        have h11_16 : 1 + x ≤ (1 + x) ^ 6 := by simpa only [pow_one] using pow_le_pow_right₀ h1x (by norm_num : 1 ≤ 6)
        have h12_15 : (1 + x) ^ 2 ≤ (1 + x) ^ 5 := pow_le_pow_right₀ h1x (by norm_num)
        have h14_15 : (1 + x) ^ 4 ≤ (1 + x) ^ 5 := pow_le_pow_right₀ h1x (by norm_num)
        have h16_0 : 0 ≤ (1 + x) ^ 6 := by positivity
        let Jt := y.factorJ ν ρ s₀ t
        let barWu := fun z => (y.state t).filtWu PF ρ χ F T htm z / Jt
        let barWv := fun z => (y.state t).filtWv PF ρ χ F T htm z / Jt
        let barRu := fun z => (y.state t).remRu PF ρ χ F T htm z / Jt
        let barRv := fun z => (y.state t).remRv PF ρ χ F T htm z / Jt
        let barK := y.k t / Jt
        let barK' := (derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t) / Jt
        obtain ⟨hFatU, hdFatU, hFatV, hdFatV, hFadU, hFadV, hF0tU, hft, hEt⟩ := (hCu t ht_cc htm).2 x hx
        obtain ⟨hFasU, _, hFasV, _, _, _, hF0sU, hfs, hEs⟩ := (hCu s ⟨hs.1.le, le_rfl⟩ hβs).2 x hx
        obtain ⟨hφwtU, hφwtV, hdφwtU, hdφwtV⟩ := hCmode t ht_cc htm .weak x hx.le
        obtain ⟨hφatU, hφatV, hdφatU, hdφatV⟩ := hCmode t ht_cc htm .amp x hx.le
        obtain ⟨hφwsU, hφwsV, _, _⟩ := hCmode s ⟨hs.1.le, le_rfl⟩ hβs .weak x hx.le
        obtain ⟨hφasU, hφasV, _, _⟩ := hCmode s ⟨hs.1.le, le_rfl⟩ hβs .amp x hx.le
        -- Pointwise `|barWu x|, |barWv x| ≤ CbarW * (1 + x)^4`
        have hbarW_pt : |barWu x| ≤ CbarW * (1 + x) ^ 4 ∧ |barWv x| ≤ CbarW * (1 + x) ^ 4 := by
          have hbk : |(y.state t).b - y.k t| ≤ M2 + M1 := (abs_sub _ _).trans (by linarith only [hb_le, hk_le])
          have h1u : |(y.state t).filtWu PF ρ χ F T htm x| ≤ (Mv + (M2 + M1) * Cu + 2 * M1 * Cmode) * (1 + x) ^ 4 := by
            have heq : (y.state t).filtWu PF ρ χ F T htm x =
                (y.state t).cutVu ν ρ χ F x + ((y.state t).b - y.k t) * refFaU ν (y.β t) x -
                (y.state t).modeQ PF ρ χ F T htm .weak * (PF.five (y.β t) htm).phiU .weak x -
                (y.state t).modeQ PF ρ χ F T htm .amp * (PF.five (y.β t) htm).phiU .amp x := by
              unfold ChartState.filtWu ChartState.remRu ChartState.augUu; dsimp only [ChartTraj.state]; ring
            rw [heq]
            have t1 := abs_sub ((y.state t).cutVu ν ρ χ F x + ((y.state t).b - y.k t) * refFaU ν (y.β t) x -
                (y.state t).modeQ PF ρ χ F T htm .weak * (PF.five (y.β t) htm).phiU .weak x)
              ((y.state t).modeQ PF ρ χ F T htm .amp * (PF.five (y.β t) htm).phiU .amp x)
            have t2 := abs_sub ((y.state t).cutVu ν ρ χ F x + ((y.state t).b - y.k t) * refFaU ν (y.β t) x)
              ((y.state t).modeQ PF ρ χ F T htm .weak * (PF.five (y.β t) htm).phiU .weak x)
            have t3 := abs_add_le ((y.state t).cutVu ν ρ χ F x) (((y.state t).b - y.k t) * refFaU ν (y.β t) x)
            have a1 : |(y.state t).cutVu ν ρ χ F x| ≤ Mv * (1 + x) ^ 4 :=
              (hV_bd t ht_S x hx.le).1.trans (le_mul_of_one_le_right hMv h14_ge1)
            have a2 : |((y.state t).b - y.k t) * refFaU ν (y.β t) x| ≤ (M2 + M1) * Cu * (1 + x) ^ 4 := by
              rw [abs_mul]; exact (mul_le_mul hbk hFatU (abs_nonneg _) (by have := hM1_ge; have := hM2_ge; positivity)).trans (le_of_eq (by ring))
            have a3 : |(y.state t).modeQ PF ρ χ F T htm .weak * (PF.five (y.β t) htm).phiU .weak x| ≤
                M1 * Cmode * (1 + x) ^ 4 := by
              rw [abs_mul]
              exact (mul_le_mul hqw_le (hφwtU.trans (mul_le_mul_of_nonneg_left h11_14 (by linarith only [hCmode_ge])))
                (abs_nonneg _) (by linarith only [hM1_ge])).trans (le_of_eq (by ring))
            have a4 : |(y.state t).modeQ PF ρ χ F T htm .amp * (PF.five (y.β t) htm).phiU .amp x| ≤
                M1 * Cmode * (1 + x) ^ 4 := by
              rw [abs_mul]
              exact (mul_le_mul hqa_le (hφatU.trans (mul_le_mul_of_nonneg_left h11_14 (by linarith only [hCmode_ge])))
                (abs_nonneg _) (by linarith only [hM1_ge])).trans (le_of_eq (by ring))
            linarith only [t1, t2, t3, a1, a2, a3, a4]
          have h1v : |(y.state t).filtWv PF ρ χ F T htm x| ≤ (Mv + (M2 + M1) * Cu + 2 * M1 * Cmode) * (1 + x) ^ 4 := by
            have heq : (y.state t).filtWv PF ρ χ F T htm x =
                (y.state t).cutVv ν ρ χ T x + ((y.state t).b - y.k t) * refFaV ν (y.β t) x -
                (y.state t).modeQ PF ρ χ F T htm .weak * (PF.five (y.β t) htm).phiV .weak x -
                (y.state t).modeQ PF ρ χ F T htm .amp * (PF.five (y.β t) htm).phiV .amp x := by
              unfold ChartState.filtWv ChartState.remRv ChartState.augUv; dsimp only [ChartTraj.state]; ring
            rw [heq]
            have t1 := abs_sub ((y.state t).cutVv ν ρ χ T x + ((y.state t).b - y.k t) * refFaV ν (y.β t) x -
                (y.state t).modeQ PF ρ χ F T htm .weak * (PF.five (y.β t) htm).phiV .weak x)
              ((y.state t).modeQ PF ρ χ F T htm .amp * (PF.five (y.β t) htm).phiV .amp x)
            have t2 := abs_sub ((y.state t).cutVv ν ρ χ T x + ((y.state t).b - y.k t) * refFaV ν (y.β t) x)
              ((y.state t).modeQ PF ρ χ F T htm .weak * (PF.five (y.β t) htm).phiV .weak x)
            have t3 := abs_add_le ((y.state t).cutVv ν ρ χ T x) (((y.state t).b - y.k t) * refFaV ν (y.β t) x)
            have a1 : |(y.state t).cutVv ν ρ χ T x| ≤ Mv * (1 + x) ^ 4 :=
              (hV_bd t ht_S x hx.le).2.trans (le_mul_of_one_le_right hMv h14_ge1)
            have a2 : |((y.state t).b - y.k t) * refFaV ν (y.β t) x| ≤ (M2 + M1) * Cu * (1 + x) ^ 4 := by
              rw [abs_mul]; exact (mul_le_mul hbk hFatV (abs_nonneg _) (by have := hM1_ge; have := hM2_ge; positivity)).trans (le_of_eq (by ring))
            have a3 : |(y.state t).modeQ PF ρ χ F T htm .weak * (PF.five (y.β t) htm).phiV .weak x| ≤
                M1 * Cmode * (1 + x) ^ 4 := by
              rw [abs_mul]
              exact (mul_le_mul hqw_le (hφwtV.trans (mul_le_mul_of_nonneg_left h11_14 (by linarith only [hCmode_ge])))
                (abs_nonneg _) (by linarith only [hM1_ge])).trans (le_of_eq (by ring))
            have a4 : |(y.state t).modeQ PF ρ χ F T htm .amp * (PF.five (y.β t) htm).phiV .amp x| ≤
                M1 * Cmode * (1 + x) ^ 4 := by
              rw [abs_mul]
              exact (mul_le_mul hqa_le (hφatV.trans (mul_le_mul_of_nonneg_left h11_14 (by linarith only [hCmode_ge])))
                (abs_nonneg _) (by linarith only [hM1_ge])).trans (le_of_eq (by ring))
            linarith only [t1, t2, t3, a1, a2, a3, a4]
          rw [hCbarW_def]
          exact ⟨by dsimp only [barWu]; rw [div_eq_inv_mul, abs_mul]; exact (mul_le_mul hJi_le h1u (abs_nonneg _) (by linarith only [hM1_ge])).trans (le_of_eq (by ring)),
            by dsimp only [barWv]; rw [div_eq_inv_mul, abs_mul]; exact (mul_le_mul hJi_le h1v (abs_nonneg _) (by linarith only [hM1_ge])).trans (le_of_eq (by ring))⟩
        -- Pointwise `|dilOp barWu x|, |dilOp barWv x| ≤ CdilW * (1 + (t - s₀)^{-1/2}) * (1 + x)^5`
        have hdilW_pt : |dilOp barWu x| ≤ CdilW * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 5 ∧
            |dilOp barWv x| ≤ CdilW * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 5 := by
          obtain ⟨cVu, cVv⟩ := h_cut_cl ν hνI hχ (chartCtx_to_cold hctx) t ht_ooS (H_cut_cl t ht_S)
          obtain ⟨⟨_, _, cFu⟩, _, _, cFv⟩ := h_fa_cl (y.β t) (H_fa_cl t ht_S) ν hνI
          obtain ⟨cφwu, cφwv⟩ := h_col_cl (y.β t) htm (H_col_cl t ht_S) .weak
          obtain ⟨cφau, cφav⟩ := h_col_cl (y.β t) htm (H_col_cl t ht_S) .amp
          have hbk : |(y.state t).b - y.k t| ≤ M2 + M1 := (abs_sub _ _).trans (by linarith only [hb_le, hk_le])
          have hdu_eq : dilOp barWu x = Jt⁻¹ * (dilOp ((y.state t).cutVu ν ρ χ F) x +
              ((y.state t).b - y.k t) * dilOp (refFaU ν (y.β t)) x -
              (y.state t).modeQ PF ρ χ F T htm .weak * dilOp ((PF.five (y.β t) htm).phiU .weak) x -
              (y.state t).modeQ PF ρ χ F T htm .amp * dilOp ((PF.five (y.β t) htm).phiU .amp) x) := by
            have h1 := ((cVu.deriv1 x hx).add ((cFu.deriv1 x hx).const_mul ((y.state t).b - y.k t))).sub
              ((cφwu.deriv1 x hx).const_mul ((y.state t).modeQ PF ρ χ F T htm .weak)) |>.sub
              ((cφau.deriv1 x hx).const_mul ((y.state t).modeQ PF ρ χ F T htm .amp)) |>.const_mul Jt⁻¹
            have h1' : HasDerivAt barWu _ x := h1.congr_of_eventuallyEq (Eventually.of_forall fun z => by
              dsimp only [barWu, Pi.sub_apply, Pi.add_apply]
              unfold ChartState.filtWu ChartState.remRu ChartState.augUu; dsimp only [ChartTraj.state]; ring)
            unfold dilOp
            rw [h1'.deriv, (ClassicalNeumann.deriv_eq cVu hx).1, (ClassicalNeumann.deriv_eq cFu hx).1,
              (ClassicalNeumann.deriv_eq cφwu hx).1, (ClassicalNeumann.deriv_eq cφau hx).1]; ring
          have hdv_eq : dilOp barWv x = Jt⁻¹ * (dilOp ((y.state t).cutVv ν ρ χ T) x +
              ((y.state t).b - y.k t) * dilOp (refFaV ν (y.β t)) x -
              (y.state t).modeQ PF ρ χ F T htm .weak * dilOp ((PF.five (y.β t) htm).phiV .weak) x -
              (y.state t).modeQ PF ρ χ F T htm .amp * dilOp ((PF.five (y.β t) htm).phiV .amp) x) := by
            have h1 := ((cVv.deriv1 x hx).add ((cFv.deriv1 x hx).const_mul ((y.state t).b - y.k t))).sub
              ((cφwv.deriv1 x hx).const_mul ((y.state t).modeQ PF ρ χ F T htm .weak)) |>.sub
              ((cφav.deriv1 x hx).const_mul ((y.state t).modeQ PF ρ χ F T htm .amp)) |>.const_mul Jt⁻¹
            have h1' : HasDerivAt barWv _ x := h1.congr_of_eventuallyEq (Eventually.of_forall fun z => by
              dsimp only [barWv, Pi.sub_apply, Pi.add_apply]
              unfold ChartState.filtWv ChartState.remRv ChartState.augUv; dsimp only [ChartTraj.state]; ring)
            unfold dilOp
            rw [h1'.deriv, (ClassicalNeumann.deriv_eq cVv hx).1, (ClassicalNeumann.deriv_eq cFv hx).1,
              (ClassicalNeumann.deriv_eq cφwv hx).1, (ClassicalNeumann.deriv_eq cφav hx).1]; ring
          have hdFaU : |dilOp (refFaU ν (y.β t)) x| ≤ Cu * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 5 := by
            unfold dilOp; rw [abs_neg, abs_mul, abs_of_pos hx]
            calc x * |deriv (refFaU ν (y.β t)) x| ≤ (1 + x) * (Cu * (1 + x) ^ 4) :=
                  mul_le_mul (by linarith only [hx]) hdFatU (abs_nonneg _) h1x_0
              _ = Cu * (1 + x) ^ 5 := by ring
              _ ≤ Cu * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 5 := by
                  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hW_ge1) (by linarith only [hCu_ge])
          have hdFaV : |dilOp (refFaV ν (y.β t)) x| ≤ Cu * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 5 := by
            unfold dilOp; rw [abs_neg, abs_mul, abs_of_pos hx]
            calc x * |deriv (refFaV ν (y.β t)) x| ≤ (1 + x) * (Cu * (1 + x) ^ 4) :=
                  mul_le_mul (by linarith only [hx]) hdFatV (abs_nonneg _) h1x_0
              _ = Cu * (1 + x) ^ 5 := by ring
              _ ≤ Cu * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 5 := by
                  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hW_ge1) (by linarith only [hCu_ge])
          have hdφ : ∀ (g g1 g2 : ℝ → ℝ), ClassicalNeumann g g1 g2 → |g1 x| ≤ Cmode * (1 + x) →
              |dilOp g x| ≤ Cmode * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 5 := fun g g1 g2 cg hg1 => by
            unfold dilOp; rw [abs_neg, abs_mul, abs_of_pos hx, (ClassicalNeumann.deriv_eq cg hx).1]
            calc x * |g1 x| ≤ (1 + x) * (Cmode * (1 + x)) :=
                  mul_le_mul (by linarith only [hx]) hg1 (abs_nonneg _) h1x_0
              _ = Cmode * (1 + x) ^ 2 := by ring
              _ ≤ Cmode * (1 + x) ^ 5 := mul_le_mul_of_nonneg_left h12_15 (by linarith only [hCmode_ge])
              _ ≤ Cmode * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 5 := by
                  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hW_ge1) (by linarith only [hCmode_ge])
          have hdVu : |dilOp ((y.state t).cutVu ν ρ χ F) x| ≤ Csrc * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 5 :=
            (hCsrc t ht x hx.le).2.2.1.trans (mul_le_mul_of_nonneg_left h14_15 (mul_nonneg hCsrc0 hW0))
          have hdVv : |dilOp ((y.state t).cutVv ν ρ χ T) x| ≤ Csrc * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 5 :=
            (hCsrc t ht x hx.le).2.2.2.trans (mul_le_mul_of_nonneg_left h14_15 (mul_nonneg hCsrc0 hW0))
          rw [hdu_eq, hdv_eq, abs_mul, abs_mul, hCdilW_def]
          constructor
          · have a2 : |((y.state t).b - y.k t) * dilOp (refFaU ν (y.β t)) x| ≤
                (M2 + M1) * Cu * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 5 := by
              rw [abs_mul]; exact (mul_le_mul hbk hdFaU (abs_nonneg _) (by have := hM1_ge; have := hM2_ge; positivity)).trans (le_of_eq (by ring))
            have a3 : |(y.state t).modeQ PF ρ χ F T htm .weak * dilOp ((PF.five (y.β t) htm).phiU .weak) x| ≤
                M1 * Cmode * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 5 := by
              rw [abs_mul]; exact (mul_le_mul hqw_le (hdφ _ _ _ cφwu hdφwtU) (abs_nonneg _) (by linarith only [hM1_ge])).trans (le_of_eq (by ring))
            have a4 : |(y.state t).modeQ PF ρ χ F T htm .amp * dilOp ((PF.five (y.β t) htm).phiU .amp) x| ≤
                M1 * Cmode * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 5 := by
              rw [abs_mul]; exact (mul_le_mul hqa_le (hdφ _ _ _ cφau hdφatU) (abs_nonneg _) (by linarith only [hM1_ge])).trans (le_of_eq (by ring))
            have htri := (abs_add_sub_sub_le _ _ _ _).trans (by linarith only [hdVu, a2, a3, a4] :
              |dilOp ((y.state t).cutVu ν ρ χ F) x| + |((y.state t).b - y.k t) * dilOp (refFaU ν (y.β t)) x| +
                |(y.state t).modeQ PF ρ χ F T htm .weak * dilOp ((PF.five (y.β t) htm).phiU .weak) x| +
                |(y.state t).modeQ PF ρ χ F T htm .amp * dilOp ((PF.five (y.β t) htm).phiU .amp) x| ≤
              (Csrc + (M2 + M1) * Cu + 2 * M1 * Cmode) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 5)
            exact (mul_le_mul hJi_le htri (abs_nonneg _) (by linarith only [hM1_ge])).trans (le_of_eq (by ring))
          · have a2 : |((y.state t).b - y.k t) * dilOp (refFaV ν (y.β t)) x| ≤
                (M2 + M1) * Cu * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 5 := by
              rw [abs_mul]; exact (mul_le_mul hbk hdFaV (abs_nonneg _) (by have := hM1_ge; have := hM2_ge; positivity)).trans (le_of_eq (by ring))
            have a3 : |(y.state t).modeQ PF ρ χ F T htm .weak * dilOp ((PF.five (y.β t) htm).phiV .weak) x| ≤
                M1 * Cmode * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 5 := by
              rw [abs_mul]; exact (mul_le_mul hqw_le (hdφ _ _ _ cφwv hdφwtV) (abs_nonneg _) (by linarith only [hM1_ge])).trans (le_of_eq (by ring))
            have a4 : |(y.state t).modeQ PF ρ χ F T htm .amp * dilOp ((PF.five (y.β t) htm).phiV .amp) x| ≤
                M1 * Cmode * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 5 := by
              rw [abs_mul]; exact (mul_le_mul hqa_le (hdφ _ _ _ cφav hdφatV) (abs_nonneg _) (by linarith only [hM1_ge])).trans (le_of_eq (by ring))
            have htri := (abs_add_sub_sub_le _ _ _ _).trans (by linarith only [hdVv, a2, a3, a4] :
              |dilOp ((y.state t).cutVv ν ρ χ T) x| + |((y.state t).b - y.k t) * dilOp (refFaV ν (y.β t)) x| +
                |(y.state t).modeQ PF ρ χ F T htm .weak * dilOp ((PF.five (y.β t) htm).phiV .weak) x| +
                |(y.state t).modeQ PF ρ χ F T htm .amp * dilOp ((PF.five (y.β t) htm).phiV .amp) x| ≤
              (Csrc + (M2 + M1) * Cu + 2 * M1 * Cmode) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 5)
            exact (mul_le_mul hJi_le htri (abs_nonneg _) (by linarith only [hM1_ge])).trans (le_of_eq (by ring))
        -- Bound common terms: `pot`, `barK`, `barK'`, `C3` scalar
        have hbarK_le : |barK| ≤ M1 ^ 2 := by
          dsimp only [barK]; rw [div_eq_inv_mul, abs_mul, sq]
          exact mul_le_mul hJi_le hk_le (abs_nonneg _) (by linarith only [hM1_ge])
        have hbarK'_le : |barK'| ≤ M1 * (M1 + M1 ^ 2) := by
          dsimp only [barK']; rw [div_eq_inv_mul, abs_mul]
          have h1 : |derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t| ≤ M1 + M1 ^ 2 := by
            have := abs_sub (derivWithin y.k (Icc s₀ S) t) ((y.state t).eps ν ρ * y.k t)
            have h2 : |(y.state t).eps ν ρ * y.k t| ≤ M1 ^ 2 := by
              rw [abs_mul, sq]; exact mul_le_mul hε_le hk_le (abs_nonneg _) (by linarith only [hM1_ge])
            linarith only [this, hdk_le, h2]
          exact mul_le_mul hJi_le h1 (abs_nonneg _) (by linarith only [hM1_ge])
        have hpot_le : |(profEvalE ν (y.β t) x - profEvalE ν (y.β s) x) * barWu x +
            (profEvalE ν (y.β t) x * Dyn.profF ν (y.β t) x - profEvalE ν (y.β s) x * Dyn.profF ν (y.β s) x) * barWv x| ≤
            (2 * Cu * CbarW + 2 * Cu ^ 2 * CbarW) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 6 := by
          have hEtd : |profEvalE ν (y.β t) x - profEvalE ν (y.β s) x| ≤ 2 * Cu := by
            have e1 : |profEvalE ν (y.β t) x| ≤ Cu := by unfold profEvalE; rw [abs_of_pos (Real.exp_pos _)]; exact hEt
            have e2 : |profEvalE ν (y.β s) x| ≤ Cu := by unfold profEvalE; rw [abs_of_pos (Real.exp_pos _)]; exact hEs
            exact (abs_sub _ _).trans (by linarith only [e1, e2])
          have hEFd : |profEvalE ν (y.β t) x * Dyn.profF ν (y.β t) x - profEvalE ν (y.β s) x * Dyn.profF ν (y.β s) x| ≤
              2 * Cu ^ 2 * (1 + x) ^ 2 := by
            have e1 : |profEvalE ν (y.β t) x * Dyn.profF ν (y.β t) x| ≤ Cu ^ 2 * (1 + x) ^ 2 := by
              rw [abs_mul]; unfold profEvalE; rw [abs_of_pos (Real.exp_pos _)]
              exact (mul_le_mul hEt hft (abs_nonneg _) (by linarith only [hCu_ge])).trans (le_of_eq (by ring))
            have e2 : |profEvalE ν (y.β s) x * Dyn.profF ν (y.β s) x| ≤ Cu ^ 2 * (1 + x) ^ 2 := by
              rw [abs_mul]; unfold profEvalE; rw [abs_of_pos (Real.exp_pos _)]
              exact (mul_le_mul hEs hfs (abs_nonneg _) (by linarith only [hCu_ge])).trans (le_of_eq (by ring))
            exact (abs_sub _ _).trans (by linarith only [e1, e2])
          have t1 := abs_add_le ((profEvalE ν (y.β t) x - profEvalE ν (y.β s) x) * barWu x)
            ((profEvalE ν (y.β t) x * Dyn.profF ν (y.β t) x - profEvalE ν (y.β s) x * Dyn.profF ν (y.β s) x) * barWv x)
          have h_liftW : ∀ A : ℝ, 0 ≤ A →
              A * (1 + x) ^ 6 ≤ A * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 6 := fun A hA => by
            rw [mul_assoc A]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h16_0 hW_ge1) hA
          have a1 : |(profEvalE ν (y.β t) x - profEvalE ν (y.β s) x) * barWu x| ≤
              2 * Cu * CbarW * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 6 := by
            rw [abs_mul]
            calc _ ≤ (2 * Cu) * (CbarW * (1 + x) ^ 4) := mul_le_mul hEtd hbarW_pt.1 (abs_nonneg _) (by linarith only [hCu_ge])
              _ = (2 * Cu * CbarW) * (1 + x) ^ 4 := by ring
              _ ≤ (2 * Cu * CbarW) * (1 + x) ^ 6 := mul_le_mul_of_nonneg_left h14_16 (by have := hCu_ge; positivity)
              _ ≤ _ := h_liftW _ (by have := hCu_ge; positivity)
          have a2 : |(profEvalE ν (y.β t) x * Dyn.profF ν (y.β t) x - profEvalE ν (y.β s) x * Dyn.profF ν (y.β s) x) * barWv x| ≤
              2 * Cu ^ 2 * CbarW * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 6 := by
            rw [abs_mul]
            calc _ ≤ (2 * Cu ^ 2 * (1 + x) ^ 2) * (CbarW * (1 + x) ^ 4) :=
                  mul_le_mul hEFd hbarW_pt.2 (abs_nonneg _) (by positivity)
              _ = (2 * Cu ^ 2 * CbarW) * (1 + x) ^ 6 := by ring
              _ ≤ _ := h_liftW _ (by positivity)
          linarith only [t1, a1, a2]
        have hC3_psi : ∀ i : ModeIdx,
            |Ss.psiFn i (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
              (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z))| ≤
            ‖Ss.psi i‖ * (M1 + M1 ^ 2 * ‖refColAt ν (y.β s) as‖) := fun i => by
          obtain ⟨⟨_, _, cfu_s⟩, _, _, cfv_s⟩ := h_fa_cl (y.β s) (H_fa_cl s hs_cc) ν hνI
          have mFas : MemLp (fun z => (refFaU ν (y.β s) z : ℂ)) 2 (ouMeasure as) ∧
              MemLp (fun z => (refFaV ν (y.β s) z : ℂ)) 2 (ouMeasure as) :=
            ⟨memLp_complex (cfu_s.memLp0 has), memLp_complex (cfv_s.memLp0 has)⟩
          have m_barW : MemLp (fun z => (barWu z : ℂ)) 2 (ouMeasure as) ∧
              MemLp (fun z => (barWv z : ℂ)) 2 (ouMeasure as) := by
            have e1 : (fun z => (barWu z : ℂ)) = fun z => (Jt⁻¹ : ℂ) * ((y.state t).filtWu PF ρ χ F T htm z : ℂ) :=
              funext fun _ => by dsimp only [barWu]; push_cast; ring
            have e2 : (fun z => (barWv z : ℂ)) = fun z => (Jt⁻¹ : ℂ) * ((y.state t).filtWv PF ρ χ F T htm z : ℂ) :=
              funext fun _ => by dsimp only [barWv]; push_cast; ring
            rw [e1, e2]
            exact ⟨(hrc_as t ht_S htm).2.1.1.const_mul _, (hrc_as t ht_S htm).2.1.2.const_mul _⟩
          have hvec : toX2 as (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) =
              (barState t).1 + (barK : ℂ) • refColAt ν (y.β s) as := by
            have hbar1 : (barState t).1 = toX2 as barWu barWv := by
              dsimp only [barState]; rw [dite_eq_left htm]; unfold toX2 barWu barWv
              refine Prod.ext ?_ ?_
              · dsimp only; congr 1; funext x; exact (Complex.ofReal_div _ _).symm
              · dsimp only; congr 1; funext x; exact (Complex.ofReal_div _ _).symm
            rw [hbar1]
            change _ = toX2 as barWu barWv + (barK : ℂ) • toX2 as (refFaU ν (y.β s)) (refFaV ν (y.β s))
            rw [smul_toX2_real barK mFas.1 mFas.2,
              add_toX2_real m_barW.1 m_barW.2 (memLp_real_mul' barK mFas.1) (memLp_real_mul' barK mFas.2)]
            unfold toX2
            refine Prod.ext ?_ ?_
            · dsimp only; congr 1; funext z; dsimp only [barWu, barRu, barK]
              unfold ChartState.filtWu; dsimp only [ChartTraj.state]; push_cast; ring
            · dsimp only; congr 1; funext z; dsimp only [barWv, barRv, barK]
              unfold ChartState.filtWv; dsimp only [ChartTraj.state]; push_cast; ring
          show |(Ss.psi i (toX2 as _ _)).re| ≤ _
          rw [hvec]
          have hnorm : ‖(barState t).1 + (barK : ℂ) • refColAt ν (y.β s) as‖ ≤
              M1 + M1 ^ 2 * ‖refColAt ν (y.β s) as‖ := by
            have h1 := norm_add_le (barState t).1 ((barK : ℂ) • refColAt ν (y.β s) as)
            have h2 : ‖(barK : ℂ) • refColAt ν (y.β s) as‖ ≤ M1 ^ 2 * ‖refColAt ν (y.β s) as‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right hbarK_le (norm_nonneg _)
            linarith only [h1, hbar1_le, h2]
          exact ((Complex.abs_re_le_norm _).trans ((Ss.psi i).le_opNorm _)).trans
            (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
        -- Final pointwise bounds on `defectJstU` and `defectJstV`
        have hda_le : |(y.state t).a ν - as| ≤ 2 * M1 := (abs_sub _ _).trans (by linarith only [ha_le, has_le])
        have hdμ_le : |(y.state t).mu ν - (y.state s).mu ν| ≤ 2 * M1 := (abs_sub _ _).trans (by linarith only [hμ_le, hμs_le])
        have hνi2 : |ν⁻¹| ≤ 2 := by rw [abs_of_pos (inv_pos.mpr hν0), inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
        have h1W16 : 0 ≤ (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 6 := mul_nonneg hW0 h16_0
        have h_liftW : ∀ A : ℝ, 0 ≤ A →
            A * (1 + x) ^ 6 ≤ A * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 6 := fun A hA => by
          rw [mul_assoc A]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h16_0 hW_ge1) hA
        have hC3_u : |∑ i ∈ centralModes, (Ss.eig i + as) *
            Ss.psiFn i (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
              (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiU i x| ≤
            C3sc * Cmode * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 6 := by
          simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
          have t1 := abs_add_le ((Ss.eig .weak + as) *
              Ss.psiFn .weak (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiU .weak x)
            ((Ss.eig .amp + as) *
              Ss.psiFn .amp (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiU .amp x)
          have bw : |(Ss.eig .weak + as) *
              Ss.psiFn .weak (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiU .weak x| ≤
              |Ss.eig .weak + as| * (‖Ss.psi .weak‖ * (M1 + M1 ^ 2 * ‖refColAt ν (y.β s) as‖)) *
                (Cmode * (1 + x) ^ 6) := by
            rw [abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hC3_psi .weak) (abs_nonneg _))
              (hφwsU.trans (mul_le_mul_of_nonneg_left h11_16 (by linarith only [hCmode_ge]))) (abs_nonneg _)
              (by have := hM1_ge; positivity)
          have ba : |(Ss.eig .amp + as) *
              Ss.psiFn .amp (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiU .amp x| ≤
              |Ss.eig .amp + as| * (‖Ss.psi .amp‖ * (M1 + M1 ^ 2 * ‖refColAt ν (y.β s) as‖)) *
                (Cmode * (1 + x) ^ 6) := by
            rw [abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hC3_psi .amp) (abs_nonneg _))
              (hφasU.trans (mul_le_mul_of_nonneg_left h11_16 (by linarith only [hCmode_ge]))) (abs_nonneg _)
              (by have := hM1_ge; positivity)
          exact ((t1.trans (add_le_add bw ba)).trans (le_of_eq (by rw [hC3sc_def]; ring))).trans
            (h_liftW _ (by have := hCmode_ge; positivity))
        have hC3_v : |∑ i ∈ centralModes, (Ss.eig i + as) *
            Ss.psiFn i (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
              (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiV i x| ≤
            C3sc * Cmode * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 6 := by
          simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
          have t1 := abs_add_le ((Ss.eig .weak + as) *
              Ss.psiFn .weak (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiV .weak x)
            ((Ss.eig .amp + as) *
              Ss.psiFn .amp (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiV .amp x)
          have bw : |(Ss.eig .weak + as) *
              Ss.psiFn .weak (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiV .weak x| ≤
              |Ss.eig .weak + as| * (‖Ss.psi .weak‖ * (M1 + M1 ^ 2 * ‖refColAt ν (y.β s) as‖)) *
                (Cmode * (1 + x) ^ 6) := by
            rw [abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hC3_psi .weak) (abs_nonneg _))
              (hφwsV.trans (mul_le_mul_of_nonneg_left h11_16 (by linarith only [hCmode_ge]))) (abs_nonneg _)
              (by have := hM1_ge; positivity)
          have ba : |(Ss.eig .amp + as) *
              Ss.psiFn .amp (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiV .amp x| ≤
              |Ss.eig .amp + as| * (‖Ss.psi .amp‖ * (M1 + M1 ^ 2 * ‖refColAt ν (y.β s) as‖)) *
                (Cmode * (1 + x) ^ 6) := by
            rw [abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hC3_psi .amp) (abs_nonneg _))
              (hφasV.trans (mul_le_mul_of_nonneg_left h11_16 (by linarith only [hCmode_ge]))) (abs_nonneg _)
              (by have := hM1_ge; positivity)
          exact ((t1.trans (add_le_add bw ba)).trans (le_of_eq (by rw [hC3sc_def]; ring))).trans
            (h_liftW _ (by have := hCmode_ge; positivity))
        constructor
        · unfold defectJstU; dsimp only
          have c1a : |((y.state t).a ν - as) * dilOp barWu x| ≤
              2 * M1 * CdilW * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 6 := by
            rw [abs_mul]
            calc _ ≤ (2 * M1) * (CdilW * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 5) :=
                  mul_le_mul hda_le hdilW_pt.1 (abs_nonneg _) (by linarith only [hM1_ge])
              _ = (2 * M1 * CdilW * (1 + (t - s₀) ^ (-(1 / 2 : ℝ)))) * (1 + x) ^ 5 := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left h15_16 (by have := hM1_ge; positivity)
          have c1b : |((y.state t).mu ν - (y.state s).mu ν) * barWu x| ≤
              2 * M1 * CbarW * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 6 := by
            rw [abs_mul]
            calc _ ≤ (2 * M1) * (CbarW * (1 + x) ^ 4) := mul_le_mul hdμ_le hbarW_pt.1 (abs_nonneg _) (by linarith only [hM1_ge])
              _ = (2 * M1 * CbarW) * (1 + x) ^ 4 := by ring
              _ ≤ (2 * M1 * CbarW) * (1 + x) ^ 6 := mul_le_mul_of_nonneg_left h14_16 (by have := hM1_ge; positivity)
              _ ≤ _ := h_liftW _ (by have := hM1_ge; positivity)
          have c2 : |barK * (2 * (y.state t).a ν * refFaU ν (y.β t) x + 2 * (y.state t).mu ν * refF0U ν (y.β t) x -
              2 * as * refFaU ν (y.β s) x - 2 * (y.state s).mu ν * refF0U ν (y.β s) x)| ≤
              8 * M1 ^ 3 * Cu * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 6 := by
            rw [abs_mul]
            have hinner : |2 * (y.state t).a ν * refFaU ν (y.β t) x + 2 * (y.state t).mu ν * refF0U ν (y.β t) x -
                2 * as * refFaU ν (y.β s) x - 2 * (y.state s).mu ν * refF0U ν (y.β s) x| ≤ 8 * M1 * Cu * (1 + x) ^ 4 := by
              have p1 : |2 * (y.state t).a ν * refFaU ν (y.β t) x| ≤ 2 * M1 * Cu * (1 + x) ^ 4 := by
                rw [abs_mul, abs_mul, abs_of_pos two_pos]
                exact (mul_le_mul (mul_le_mul_of_nonneg_left ha_le two_pos.le) hFatU (abs_nonneg _) (by linarith only [hM1_ge])).trans (le_of_eq (by ring))
              have p2 : |2 * (y.state t).mu ν * refF0U ν (y.β t) x| ≤ 2 * M1 * Cu * (1 + x) ^ 4 := by
                rw [abs_mul, abs_mul, abs_of_pos two_pos]
                exact (mul_le_mul (mul_le_mul_of_nonneg_left hμ_le two_pos.le) hF0tU (abs_nonneg _) (by linarith only [hM1_ge])).trans (le_of_eq (by ring))
              have p3 : |2 * as * refFaU ν (y.β s) x| ≤ 2 * M1 * Cu * (1 + x) ^ 4 := by
                rw [abs_mul, abs_mul, abs_of_pos two_pos]
                exact (mul_le_mul (mul_le_mul_of_nonneg_left has_le two_pos.le) hFasU (abs_nonneg _) (by linarith only [hM1_ge])).trans (le_of_eq (by ring))
              have p4 : |2 * (y.state s).mu ν * refF0U ν (y.β s) x| ≤ 2 * M1 * Cu * (1 + x) ^ 4 := by
                rw [abs_mul, abs_mul, abs_of_pos two_pos]
                exact (mul_le_mul (mul_le_mul_of_nonneg_left hμs_le two_pos.le) hF0sU (abs_nonneg _) (by linarith only [hM1_ge])).trans (le_of_eq (by ring))
              exact (abs_add_sub_sub_le _ _ _ _).trans (by linarith only [p1, p2, p3, p4])
            calc _ ≤ M1 ^ 2 * (8 * M1 * Cu * (1 + x) ^ 4) := mul_le_mul hbarK_le hinner (abs_nonneg _) (by positivity)
              _ = (8 * M1 ^ 3 * Cu) * (1 + x) ^ 4 := by ring
              _ ≤ (8 * M1 ^ 3 * Cu) * (1 + x) ^ 6 := mul_le_mul_of_nonneg_left h14_16 (by have := hM1_ge; have := hCu_ge; positivity)
              _ ≤ _ := h_liftW _ (by have := hM1_ge; have := hCu_ge; positivity)
          have c4 : |barK * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x| ≤
              M1 ^ 3 * Cu * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 6 := by
            rw [abs_mul, abs_mul]
            calc _ ≤ (M1 ^ 2 * M1) * (Cu * (1 + x) ^ 4) :=
                  mul_le_mul (mul_le_mul hbarK_le he_le (abs_nonneg _) (by positivity)) hFadU (abs_nonneg _) (by positivity)
              _ = (M1 ^ 3 * Cu) * (1 + x) ^ 4 := by ring
              _ ≤ (M1 ^ 3 * Cu) * (1 + x) ^ 6 := mul_le_mul_of_nonneg_left h14_16 (by have := hM1_ge; have := hCu_ge; positivity)
              _ ≤ _ := h_liftW _ (by have := hM1_ge; have := hCu_ge; positivity)
          have c5 : |(refFaU ν (y.β t) x - refFaU ν (y.β s) x) * barK'| ≤
              2 * Cu * (M1 * (M1 + M1 ^ 2)) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 6 := by
            rw [abs_mul]
            have hdF : |refFaU ν (y.β t) x - refFaU ν (y.β s) x| ≤ 2 * Cu * (1 + x) ^ 4 :=
              (abs_sub _ _).trans (by linarith only [hFatU, hFasU])
            calc _ ≤ (2 * Cu * (1 + x) ^ 4) * (M1 * (M1 + M1 ^ 2)) :=
                  mul_le_mul hdF hbarK'_le (abs_nonneg _) (by have := hCu_ge; positivity)
              _ = (2 * Cu * (M1 * (M1 + M1 ^ 2))) * (1 + x) ^ 4 := by ring
              _ ≤ (2 * Cu * (M1 * (M1 + M1 ^ 2))) * (1 + x) ^ 6 :=
                  mul_le_mul_of_nonneg_left h14_16 (by have := hCu_ge; have := hM1_ge; positivity)
              _ ≤ _ := h_liftW _ (by have := hCu_ge; have := hM1_ge; positivity)
          have t6 := abs_add_le (((y.state t).a ν - as) * dilOp barWu x) (((y.state t).mu ν - (y.state s).mu ν) * barWu x)
          have hnn : 0 ≤ (2 * Cu * CbarW + 2 * Cu ^ 2 * CbarW) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 6 := by
            have := hCu_ge; positivity
          rw [hCJ_def]
          change |(((y.state t).a ν - as) * dilOp barWu x + ((y.state t).mu ν - (y.state s).mu ν) * barWu x) -
              ((profEvalE ν (y.β t) x - profEvalE ν (y.β s) x) * barWu x +
                (profEvalE ν (y.β t) x * Dyn.profF ν (y.β t) x - profEvalE ν (y.β s) x * Dyn.profF ν (y.β s) x) * barWv x) +
              barK * (2 * (y.state t).a ν * refFaU ν (y.β t) x + 2 * (y.state t).mu ν * refF0U ν (y.β t) x -
                2 * as * refFaU ν (y.β s) x - 2 * (y.state s).mu ν * refF0U ν (y.β s) x) +
              (∑ i ∈ centralModes, (Ss.eig i + as) *
                Ss.psiFn i (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                  (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiU i x) -
              barK * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x -
              (refFaU ν (y.β t) x - refFaU ν (y.β s) x) * barK'| ≤ _
          exact (abs_sub_add_add_sub_sub_le _ _ _ _ _ _).trans (by linarith only [t6, c1a, c1b, hpot_le, c2, hC3_u, c4, c5, hnn])
        · unfold defectJstV; dsimp only
          have c1a : |((y.state t).a ν - as) * dilOp barWv x| ≤
              2 * M1 * CdilW * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 6 := by
            rw [abs_mul]
            calc _ ≤ (2 * M1) * (CdilW * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 5) :=
                  mul_le_mul hda_le hdilW_pt.2 (abs_nonneg _) (by linarith only [hM1_ge])
              _ = (2 * M1 * CdilW * (1 + (t - s₀) ^ (-(1 / 2 : ℝ)))) * (1 + x) ^ 5 := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left h15_16 (by have := hM1_ge; positivity)
          have c1b : |ν⁻¹ * ((profEvalE ν (y.β t) x - profEvalE ν (y.β s) x) * barWu x +
              (profEvalE ν (y.β t) x * Dyn.profF ν (y.β t) x - profEvalE ν (y.β s) x * Dyn.profF ν (y.β s) x) * barWv x)| ≤
              2 * (2 * Cu * CbarW + 2 * Cu ^ 2 * CbarW) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 6 := by
            rw [abs_mul]
            exact (mul_le_mul hνi2 hpot_le (abs_nonneg _) two_pos.le).trans (le_of_eq (by ring))
          have c2 : |barK * (2 * (y.state t).a ν * refFaV ν (y.β t) x - 2 * as * refFaV ν (y.β s) x)| ≤
              8 * M1 ^ 3 * Cu * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 6 := by
            rw [abs_mul]
            have hinner : |2 * (y.state t).a ν * refFaV ν (y.β t) x - 2 * as * refFaV ν (y.β s) x| ≤
                8 * M1 * Cu * (1 + x) ^ 4 := by
              have t1 := abs_sub (2 * (y.state t).a ν * refFaV ν (y.β t) x) (2 * as * refFaV ν (y.β s) x)
              have p1 : |2 * (y.state t).a ν * refFaV ν (y.β t) x| ≤ 2 * M1 * Cu * (1 + x) ^ 4 := by
                rw [abs_mul, abs_mul, abs_of_pos two_pos]
                exact (mul_le_mul (mul_le_mul_of_nonneg_left ha_le two_pos.le) hFatV (abs_nonneg _) (by linarith only [hM1_ge])).trans (le_of_eq (by ring))
              have p3 : |2 * as * refFaV ν (y.β s) x| ≤ 2 * M1 * Cu * (1 + x) ^ 4 := by
                rw [abs_mul, abs_mul, abs_of_pos two_pos]
                exact (mul_le_mul (mul_le_mul_of_nonneg_left has_le two_pos.le) hFasV (abs_nonneg _) (by linarith only [hM1_ge])).trans (le_of_eq (by ring))
              have hnn : 0 ≤ M1 * Cu * (1 + x) ^ 4 := by have := hM1_ge; have := hCu_ge; positivity
              linarith only [t1, p1, p3, hnn]
            calc _ ≤ M1 ^ 2 * (8 * M1 * Cu * (1 + x) ^ 4) := mul_le_mul hbarK_le hinner (abs_nonneg _) (by positivity)
              _ = (8 * M1 ^ 3 * Cu) * (1 + x) ^ 4 := by ring
              _ ≤ (8 * M1 ^ 3 * Cu) * (1 + x) ^ 6 := mul_le_mul_of_nonneg_left h14_16 (by have := hM1_ge; have := hCu_ge; positivity)
              _ ≤ _ := h_liftW _ (by have := hM1_ge; have := hCu_ge; positivity)
          have c4 : |barK * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x| ≤
              M1 ^ 3 * Cu * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 6 := by
            rw [abs_mul, abs_mul]
            calc _ ≤ (M1 ^ 2 * M1) * (Cu * (1 + x) ^ 4) :=
                  mul_le_mul (mul_le_mul hbarK_le he_le (abs_nonneg _) (by positivity)) hFadV (abs_nonneg _) (by positivity)
              _ = (M1 ^ 3 * Cu) * (1 + x) ^ 4 := by ring
              _ ≤ (M1 ^ 3 * Cu) * (1 + x) ^ 6 := mul_le_mul_of_nonneg_left h14_16 (by have := hM1_ge; have := hCu_ge; positivity)
              _ ≤ _ := h_liftW _ (by have := hM1_ge; have := hCu_ge; positivity)
          have c5 : |(refFaV ν (y.β t) x - refFaV ν (y.β s) x) * barK'| ≤
              2 * Cu * (M1 * (M1 + M1 ^ 2)) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 6 := by
            rw [abs_mul]
            have hdF : |refFaV ν (y.β t) x - refFaV ν (y.β s) x| ≤ 2 * Cu * (1 + x) ^ 4 :=
              (abs_sub _ _).trans (by linarith only [hFatV, hFasV])
            calc _ ≤ (2 * Cu * (1 + x) ^ 4) * (M1 * (M1 + M1 ^ 2)) :=
                  mul_le_mul hdF hbarK'_le (abs_nonneg _) (by have := hCu_ge; positivity)
              _ = (2 * Cu * (M1 * (M1 + M1 ^ 2))) * (1 + x) ^ 4 := by ring
              _ ≤ (2 * Cu * (M1 * (M1 + M1 ^ 2))) * (1 + x) ^ 6 :=
                  mul_le_mul_of_nonneg_left h14_16 (by have := hCu_ge; have := hM1_ge; positivity)
              _ ≤ _ := h_liftW _ (by have := hCu_ge; have := hM1_ge; positivity)
          have hnn : 0 ≤ 2 * M1 * CbarW * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 6 := by
            have := hM1_ge; positivity
          rw [hCJ_def]
          change |((y.state t).a ν - as) * dilOp barWv x +
              ν⁻¹ * ((profEvalE ν (y.β t) x - profEvalE ν (y.β s) x) * barWu x +
                (profEvalE ν (y.β t) x * Dyn.profF ν (y.β t) x - profEvalE ν (y.β s) x * Dyn.profF ν (y.β s) x) * barWv x) +
              barK * (2 * (y.state t).a ν * refFaV ν (y.β t) x - 2 * as * refFaV ν (y.β s) x) +
              (∑ i ∈ centralModes, (Ss.eig i + as) *
                Ss.psiFn i (fun z => barRu z - barK * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                  (fun z => barRv z - barK * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiV i x) -
              barK * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x -
              (refFaV ν (y.β t) x - refFaV ν (y.β s) x) * barK'| ≤ _
          exact (abs_add_add_add_sub_sub_le _ _ _ _ _ _).trans (by linarith only [c1a, c1b, c2, hC3_v, c4, c5, hnn])
      have hJst_bd : ‖toX2 as (defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm)
            (defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm)‖ ≤ CJ * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * Mnorm :=
        hMnorm (CJ * (1 + (t - s₀) ^ (-(1 / 2 : ℝ)))) _ _ (mul_nonneg hCJ0 hW0) hJst_pt
      have hmJ_pair :
          MemLp (fun x => (defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm x : ℂ)) 2 (ouMeasure as) ∧
          MemLp (fun x => (defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm x : ℂ)) 2 (ouMeasure as) := by
        have hbarW_am : AEStronglyMeasurable (fun x => (y.state t).filtWu PF ρ χ F T htm x / y.factorJ ν ρ s₀ t) (ouMeasure as) ∧
            AEStronglyMeasurable (fun x => (y.state t).filtWv PF ρ χ F T htm x / y.factorJ ν ρ s₀ t) (ouMeasure as) :=
          ⟨((Complex.continuous_re.comp_aestronglyMeasurable (hrc_as t ht_S htm).2.1.1.aestronglyMeasurable).mul_const
              (y.factorJ ν ρ s₀ t)⁻¹).congr (Eventually.of_forall fun _ => by simp only [Complex.ofReal_re, div_eq_mul_inv]),
           ((Complex.continuous_re.comp_aestronglyMeasurable (hrc_as t ht_S htm).2.1.2.aestronglyMeasurable).mul_const
              (y.factorJ ν ρ s₀ t)⁻¹).congr (Eventually.of_forall fun _ => by simp only [Complex.ofReal_re, div_eq_mul_inv])⟩
        have hdil_am : ∀ f : ℝ → ℝ, AEStronglyMeasurable (dilOp f) (ouMeasure as) := fun f =>
          (measurable_id.mul (measurable_deriv f)).neg.aestronglyMeasurable
        have hst_t := h_st (y.β t) (H_st t ht_S) ν hνI
        have hst_s := h_st (y.β s) (H_st s hs_cc) ν hνI
        have hEt_am : AEStronglyMeasurable (profEvalE ν (y.β t)) (ouMeasure as) :=
          aestronglyMeasurable_ouMeasure_of_continuousOn
            (Real.continuous_exp.comp_continuousOn (hst_t.cnW.cont0.congr fun x hx => by unfold Dyn.profW; rw [abs_of_nonneg hx]))
        have hEs_am : AEStronglyMeasurable (profEvalE ν (y.β s)) (ouMeasure as) :=
          aestronglyMeasurable_ouMeasure_of_continuousOn
            (Real.continuous_exp.comp_continuousOn (hst_s.cnW.cont0.congr fun x hx => by unfold Dyn.profW; rw [abs_of_nonneg hx]))
        have hFt_am : AEStronglyMeasurable (Dyn.profF ν (y.β t)) (ouMeasure as) :=
          aestronglyMeasurable_ouMeasure_of_continuousOn
            (hst_t.cnF.cont0.congr fun x hx => by unfold Dyn.profF; rw [abs_of_nonneg hx])
        have hFs_am : AEStronglyMeasurable (Dyn.profF ν (y.β s)) (ouMeasure as) :=
          aestronglyMeasurable_ouMeasure_of_continuousOn
            (hst_s.cnF.cont0.congr fun x hx => by unfold Dyn.profF; rw [abs_of_nonneg hx])
        obtain ⟨⟨_, _, cFatU⟩, _, _, cFatV⟩ := h_fa_cl (y.β t) (H_fa_cl t ht_S) ν hνI
        obtain ⟨⟨_, _, cFasU⟩, _, _, cFasV⟩ := h_fa_cl (y.β s) (H_fa_cl s hs_cc) ν hνI
        have hFatU_am : AEStronglyMeasurable (refFaU ν (y.β t)) (ouMeasure as) :=
          aestronglyMeasurable_ouMeasure_of_continuousOn cFatU.cont0
        have hFatV_am : AEStronglyMeasurable (refFaV ν (y.β t)) (ouMeasure as) :=
          aestronglyMeasurable_ouMeasure_of_continuousOn cFatV.cont0
        have hFasU_am : AEStronglyMeasurable (refFaU ν (y.β s)) (ouMeasure as) :=
          aestronglyMeasurable_ouMeasure_of_continuousOn cFasU.cont0
        have hFasV_am : AEStronglyMeasurable (refFaV ν (y.β s)) (ouMeasure as) :=
          aestronglyMeasurable_ouMeasure_of_continuousOn cFasV.cont0
        have hFadU_am : AEStronglyMeasurable (refFaDotU ν (y.β t)) (ouMeasure as) :=
          refFaDotU_aestronglyMeasurable h_sc_jU.2.2 (H_sc_col t ht_S)
        have hFadV_am : AEStronglyMeasurable (refFaDotV ν (y.β t)) (ouMeasure as) :=
          refFaDotV_aestronglyMeasurable h_sc_jV.2.2 (H_sc_col t ht_S)
        have hφsU_am : ∀ i : ModeIdx, AEStronglyMeasurable (Ss.phiU i) (ouMeasure as) := fun i =>
          aestronglyMeasurable_ouMeasure_of_continuousOn (h_col_cl (y.β s) hβs (H_col_cl s hs_cc) i).1.cont0
        have hφsV_am : ∀ i : ModeIdx, AEStronglyMeasurable (Ss.phiV i) (ouMeasure as) := fun i =>
          aestronglyMeasurable_ouMeasure_of_continuousOn (h_col_cl (y.β s) hβs (H_col_cl s hs_cc) i).2.cont0
        have hJu_am : AEStronglyMeasurable (defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm) (ouMeasure as) := by
          unfold defectJstU; dsimp only
          simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
          have h1 : AEStronglyMeasurable (fun x => ((y.state t).a ν - (y.state s).a ν) *
              dilOp (fun z => (y.state t).filtWu PF ρ χ F T htm z / y.factorJ ν ρ s₀ t) x +
              ((y.state t).mu ν - (y.state s).mu ν) *
              ((y.state t).filtWu PF ρ χ F T htm x / y.factorJ ν ρ s₀ t)) (ouMeasure as) :=
            ((hdil_am _).const_mul _).add (hbarW_am.1.const_mul _)
          have h2 : AEStronglyMeasurable (fun x =>
              (profEvalE ν (y.β t) x - profEvalE ν (y.β s) x) *
                ((y.state t).filtWu PF ρ χ F T htm x / y.factorJ ν ρ s₀ t) +
              (profEvalE ν (y.β t) x * Dyn.profF ν (y.β t) x - profEvalE ν (y.β s) x * Dyn.profF ν (y.β s) x) *
                ((y.state t).filtWv PF ρ χ F T htm x / y.factorJ ν ρ s₀ t)) (ouMeasure as) :=
            ((hEt_am.sub hEs_am).mul hbarW_am.1).add (((hEt_am.mul hFt_am).sub (hEs_am.mul hFs_am)).mul hbarW_am.2)
          have h3 : AEStronglyMeasurable (fun x =>
              2 * (y.state t).a ν * refFaU ν (y.β t) x + 2 * (y.state t).mu ν * refF0U ν (y.β t) x -
              2 * (y.state s).a ν * refFaU ν (y.β s) x - 2 * (y.state s).mu ν * refF0U ν (y.β s) x) (ouMeasure as) :=
            (((hFatU_am.const_mul _).add (hFt_am.const_mul _)).sub (hFasU_am.const_mul _)).sub (hFs_am.const_mul _)
          have h4 : AEStronglyMeasurable (fun x =>
              (Ss.eig .weak + (y.state s).a ν) *
                Ss.psiFn .weak (fun z => (y.state t).remRu PF ρ χ F T htm z / y.factorJ ν ρ s₀ t -
                    y.k t / y.factorJ ν ρ s₀ t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                  (fun z => (y.state t).remRv PF ρ χ F T htm z / y.factorJ ν ρ s₀ t -
                    y.k t / y.factorJ ν ρ s₀ t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) *
                Ss.phiU .weak x +
              (Ss.eig .amp + (y.state s).a ν) *
                Ss.psiFn .amp (fun z => (y.state t).remRu PF ρ χ F T htm z / y.factorJ ν ρ s₀ t -
                    y.k t / y.factorJ ν ρ s₀ t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                  (fun z => (y.state t).remRv PF ρ χ F T htm z / y.factorJ ν ρ s₀ t -
                    y.k t / y.factorJ ν ρ s₀ t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) *
                Ss.phiU .amp x) (ouMeasure as) :=
            ((hφsU_am .weak).const_mul _).add ((hφsU_am .amp).const_mul _)
          exact ((((h1.sub h2).add (h3.const_mul _)).add h4).sub (hFadU_am.const_mul _)).sub ((hFatU_am.sub hFasU_am).mul_const _)
        have hJv_am : AEStronglyMeasurable (defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm) (ouMeasure as) := by
          unfold defectJstV; dsimp only
          simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
          have h1 : AEStronglyMeasurable (fun x => ((y.state t).a ν - (y.state s).a ν) *
              dilOp (fun z => (y.state t).filtWv PF ρ χ F T htm z / y.factorJ ν ρ s₀ t) x) (ouMeasure as) :=
            (hdil_am _).const_mul _
          have h2 : AEStronglyMeasurable (fun x =>
              ν⁻¹ * ((profEvalE ν (y.β t) x - profEvalE ν (y.β s) x) *
                ((y.state t).filtWu PF ρ χ F T htm x / y.factorJ ν ρ s₀ t) +
              (profEvalE ν (y.β t) x * Dyn.profF ν (y.β t) x - profEvalE ν (y.β s) x * Dyn.profF ν (y.β s) x) *
                ((y.state t).filtWv PF ρ χ F T htm x / y.factorJ ν ρ s₀ t))) (ouMeasure as) :=
            (((hEt_am.sub hEs_am).mul hbarW_am.1).add (((hEt_am.mul hFt_am).sub (hEs_am.mul hFs_am)).mul hbarW_am.2)).const_mul _
          have h3 : AEStronglyMeasurable (fun x =>
              2 * (y.state t).a ν * refFaV ν (y.β t) x - 2 * (y.state s).a ν * refFaV ν (y.β s) x) (ouMeasure as) :=
            (hFatV_am.const_mul _).sub (hFasV_am.const_mul _)
          have h4 : AEStronglyMeasurable (fun x =>
              (Ss.eig .weak + (y.state s).a ν) *
                Ss.psiFn .weak (fun z => (y.state t).remRu PF ρ χ F T htm z / y.factorJ ν ρ s₀ t -
                    y.k t / y.factorJ ν ρ s₀ t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                  (fun z => (y.state t).remRv PF ρ χ F T htm z / y.factorJ ν ρ s₀ t -
                    y.k t / y.factorJ ν ρ s₀ t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) *
                Ss.phiV .weak x +
              (Ss.eig .amp + (y.state s).a ν) *
                Ss.psiFn .amp (fun z => (y.state t).remRu PF ρ χ F T htm z / y.factorJ ν ρ s₀ t -
                    y.k t / y.factorJ ν ρ s₀ t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                  (fun z => (y.state t).remRv PF ρ χ F T htm z / y.factorJ ν ρ s₀ t -
                    y.k t / y.factorJ ν ρ s₀ t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) *
                Ss.phiV .amp x) (ouMeasure as) :=
            ((hφsV_am .weak).const_mul _).add ((hφsV_am .amp).const_mul _)
          exact ((((h1.add h2).add (h3.const_mul _)).add h4).sub (hFadV_am.const_mul _)).sub ((hFatV_am.sub hFasV_am).mul_const _)
        exact ⟨memLp_complex (memLp_of_poly_growth has (C := CJ * (1 + (t - s₀) ^ (-(1 / 2 : ℝ)))) (k := 6) hJu_am
            fun x hx => (hJst_pt x hx).1),
          memLp_complex (memLp_of_poly_growth has (C := CJ * (1 + (t - s₀) ^ (-(1 / 2 : ℝ)))) (k := 6) hJv_am
            fun x hx => (hJst_pt x hx).2)⟩
      have hG1_split : toX2 as
            (fun x => dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t htm x + defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm x)
            (fun x => dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t htm x + defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm x) =
          toX2 as (dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t htm) (dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t htm) +
          toX2 as (defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm) (defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm) :=
        (add_toX2_real mH1 mH2 hmJ_pair.1 hmJ_pair.2).symm
      rw [Prod.norm_def]
      refine max_le ?_ hG2_bd
      change ‖toX2 as
        (fun x => dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t htm x + defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm x)
        (fun x => dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t htm x + defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm x) -
        ((pairDefectE PF ρ χ F T y s₀ s t htm : ℝ) : ℂ) • refColAt ν (y.β s) as‖ ≤ _
      rw [hG1_split]
      have t1 := norm_sub_le (toX2 as (dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t htm) (dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t htm) +
          toX2 as (defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm) (defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm))
        (((pairDefectE PF ρ χ F T y s₀ s t htm : ℝ) : ℂ) • refColAt ν (y.β s) as)
      have t2 := norm_add_le (toX2 as (dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t htm) (dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t htm))
        (toX2 as (defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm) (defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs htm))
      have t3 : ‖((pairDefectE PF ρ χ F T y s₀ s t htm : ℝ) : ℂ) • refColAt ν (y.β s) as‖ ≤
          M1 * ‖refColAt ν (y.β s) as‖ * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right hE_le (norm_nonneg _)).trans
          (le_mul_of_one_le_right (by have := hM1_ge; positivity) hW_ge1)
      have hM1W : 0 ≤ M1 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by have := hM1_ge; positivity
      rw [hCG_def]
      linarith only [t1, t2, t3, hdiv_bd, hJst_bd, hM1W]
    obtain ⟨CG, hCG0, hCG⟩ := hCG_ex
    -- Finish `IntegrableOn` from `hmeas` + `hCG` + `integrableOn_one_add_inv_sqrt hs.1`!
    have hdom_int : IntegrableOn (fun t => (B * ‖Ss.projStable‖ * CG) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ)))) (Icc s₀ s) :=
      (integrableOn_one_add_inv_sqrt hs.1).const_mul _
    refine hdom_int.mono' hmeas ?_
    have hae_oo : ∀ᵐ t ∂(volume.restrict (Icc s₀ s)), t ∈ Ioo s₀ s := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hae_oo] with t ht
    unfold FiveModeData.causalKernel
    rw [ite_eq_left (sub_pos.mpr ht.2)]
    calc ‖Ss.augSemigroup (s - t) (Ss.projStable (Gf t))‖
        ≤ ‖Ss.augSemigroup (s - t)‖ * ‖Ss.projStable (Gf t)‖ := (Ss.augSemigroup _).le_opNorm _
      _ ≤ B * (‖Ss.projStable‖ * ‖Gf t‖) :=
          mul_le_mul (hS_bd (s - t) ⟨by linarith only [ht.2], by linarith only [ht.1]⟩)
            (Ss.projStable.le_opNorm _) (norm_nonneg _) hB0
      _ ≤ B * (‖Ss.projStable‖ * (CG * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCG t ht) (norm_nonneg _)) hB0
      _ = (B * ‖Ss.projStable‖ * CG) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by ring
  exact hInt

/-- **Core D1 proof over abstract `PF`**: combines Steps 1-4 (`FinD4`) and Step 5. -/
private theorem aug_classical_duhamel_gen {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (PF : ProfileFamily ν wPin βmin) (lamFn : ModeIdx → ℝ → ℝ)
    (hNamed : IsNamed PF lamFn) (G : SmoothModes PF lamFn) (hg : ∀ i β, G.g i β = 1)
    (ρ : ℕ) (R : ℝ) (χ : ℝ → ℝ) (hρ : 2 ≤ ρ) (hR : 0 < R) (hχ : IsPhysCutoff R χ)
    (β_pC1 : ℝ) (hβ_pC1 : max βmin G.βs ≤ β_pC1)
    (hphi_C1 : ∀ (b : ℝ), 0 < b → ∀ (i : ModeIdx) (β : ℝ), β_pC1 < β →
      HasDerivAt (fun t => if ht : βmin ≤ t then colIn (PF.five t ht) i b else 0)
        ((β⁻¹ : ℝ) • toX2 b (phiDotU PF β i) (phiDotV PF β i)) β ∧
      ContinuousAt (fun t => toX2 b (phiDotU PF t i) (phiDotV PF t i)) β ∧
      MemLp (fun x => (phiDotU PF β i x : ℂ)) 2 (ouMeasure b) ∧
      MemLp (fun x => (phiDotV PF β i x : ℂ)) 2 (ouMeasure b))
    (β_pe : ℝ) (hβ_pe : max βmin G.βs ≤ β_pe)
    (hphi_dot_id : ∀ (β₀ : ℝ) (h₀ : βmin ≤ β₀), β_pe < β₀ → ∀ i : ModeIdx,
      dom0Incl (PF.coupled β₀ h₀).ha (G.phiDot i h₀) = toX2 (refA ν β₀) (phiDotU PF β₀ i) (phiDotV PF β₀ i))
    (β_lφ : ℝ) (hβ_lφ : max βmin G.βs ≤ β_lφ)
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
          ContinuousWithinAt barState (Ici s₀) s₀ ∧
          IntegrableOn (fun t => Ss.causalKernel (s - t) (Gf t)) (Icc s₀ s) := by
  obtain ⟨β₁, hβ₁, h14⟩ := aug_classical_duhamel_step14_gen hν1 hν2 PF lamFn hNamed G hg ρ R χ hρ hR hχ
    β_pC1 hβ_pC1 hphi_C1 β_pe hβ_pe hphi_dot_id β_lφ hβ_lφ hlinOp_φ β_mQ hβ_mQ hmodeQ hpsiDot
  obtain ⟨β₂, _, h5⟩ := aug_classical_duhamel_step5_gen hν1 hν2 PF lamFn hNamed G hg ρ R χ hρ hR hχ
    β_pC1 hβ_pC1 hphi_C1 β_mQ hβ_mQ hmodeQ hpsiDot
  refine ⟨max β₁ β₂, hβ₁.trans (le_max_left _ _), fun F₀ T₀ F T τmax y s₀ S hctx hβ hH3 s hs hβs => ?_⟩
  obtain ⟨hode, hGc, hcont0⟩ := h14 F₀ T₀ F T τmax y s₀ S hctx
    (fun t ht => (le_max_left _ _).trans (hβ t ht)) hH3 s hs hβs
  exact ⟨hode, hGc, hcont0, h5 F₀ T₀ F T τmax y s₀ S hctx
    (fun t ht => (le_max_right _ _).trans (hβ t ht)) hH3 s hs hβs hGc⟩

end DuhamelIntegrability

/-! ### Section 4: Headline D1 (`aug_classical_duhamel_proved`) and D3 (`fimiv7_unstableODE_proved`) -/

/-- **D1 (`Need.aug_classical_duhamel Φ.PF ρ R χ`, N15, `DynVIIA2.lean:1528`)**:
Proved literally as written under bare `ChartCtx` + `ExactGaugeH3` with zero extra hypotheses. -/
theorem aug_classical_duhamel_proved {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (R : ℝ) (χ : ℝ → ℝ) :
    Dyn.VIIA.Need.aug_classical_duhamel Φ.PF ρ R χ := by
  intro hρ hR hχ
  obtain ⟨β_pC1, hβ_pC1, -, hphi_C1⟩ := phi_toX2_C1 Φ
  obtain ⟨β_pe, hβ_pe, -, hpe⟩ := phi_pointwise_C1_and_poly_env Φ
  obtain ⟨β_lφ, hβ_lφ, -, hlφ⟩ := linOp_phi_continuousAt Φ
  obtain ⟨β_mQ, hβ_mQ, -, hmQ⟩ := modeQ_C1_of_chartCtx Φ hρ hR hχ
  exact aug_classical_duhamel_gen Φ.hν1 Φ.hν2 Φ.PF Φ.lam Φ.isNamed Φ.modes Φ.modes_g
    ρ R χ hρ hR hχ
    β_pC1 hβ_pC1 hphi_C1
    β_pe hβ_pe (fun β₀ h₀ hβ₀ i => (hpe β₀ h₀ hβ₀ i).choose_spec.choose_spec.choose_spec.2.2.2.2)
    β_lφ hβ_lφ hlφ
    β_mQ hβ_mQ hmQ
    (fun {_β₀} h₀ hb i {_u _v} hmem => (psiDotFn_eq_psiDot Φ h₀ hb i hmem).2)

/-- **D3 (`fimiv7_unstableODE_statement' Φ.PF ρ R χ`, #39, paper line 26881)**:
Proved via `Dyn.VIIA.fimiv7_unstableODE_of` from Track M's `Need.mode_classical_C1 Φ.PF` (explicit
hypothesis) and D1 (`aug_classical_duhamel_proved`). -/
theorem fimiv7_unstableODE_proved {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (R : ℝ) (χ : ℝ → ℝ)
    (hC1 : Dyn.VIIA.Need.mode_classical_C1 Φ.PF) :
    fimiv7_unstableODE_statement' Φ.PF ρ R χ :=
  Dyn.VIIA.fimiv7_unstableODE_of Φ.PF ρ R χ hC1 (aug_classical_duhamel_proved Φ ρ R χ)

end ThermoBlowup.Dyn.Final.D
