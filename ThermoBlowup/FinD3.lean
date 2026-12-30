/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track D (Part 3): D1 (`Need.aug_classical_duhamel`) and D3 (`fimiv7:unstableODE`)

Proves for any `Φ : FinalData ν wPin`:
1. **`pinH_toX2_of_memLp`** and **`cenOp_eq_sum`**:
   - Exact identification `pinH wPin ν β b (toX2 b u v) = (pinFnAt wPin ν β u v : ℂ)` requiring ONLY
     `MemLp v 2 (ouMeasure b)` (valid on all of `Icc s₀ S`, including `t = s₀`!).
   - Explicit central-mode expansion `cenOp S V = ∑ i ∈ centralModes, (S.eig i + a) • (S.psi i V • S.phi i)`.
2. **`deriv_y_k_continuousOn_Icc`** and **`filtW_and_remR_continuousOn_Icc`** (also reused in D2 Part 2):
   - Under bare `ChartCtx` + `ExactGaugeH3`, `toX2 b (remRu t) (remRv t)` and `toX2 b (filtWu t) (filtWv t)`
     are `ContinuousOn (Icc s₀ S)` for every `b > 0`, and `derivWithin y.k (Icc s₀ S)` is `ContinuousOn (Icc s₀ S)`.
3. **D1 — `aug_classical_duhamel_proved : Dyn.VIIA.Need.aug_classical_duhamel Φ.PF ρ R χ`**:
   - Proved **literally as written** under bare `ChartCtx` + `ExactGaugeH3` (zero extra hypotheses!).
   - (a) `barState t ∈ augDom Ds.ha` and `HasDerivAt barState (Ss.augLinOp ⟨barState t, hxD t ht⟩ + G t) t`
     on `Ioo s₀ S` (with NO monotonicity assumption on `y.β`).
   - (b) `ContinuousOn G (Ioo s₀ S)` via `G t = deriv barState t - Ss.augLinOp ⟨barState t, hxD t ht⟩`.
   - (c) `ContinuousWithinAt barState (Ici s₀) s₀` from `ContinuousOn barState (Icc s₀ S)`.
   - (d) `IntegrableOn (fun t => Ss.causalKernel (s - t) (G t)) (Icc s₀ s)` from strong continuity on
     `Ioo s₀ s` and the parabolic smoothing bound `‖G t‖ ≤ C * (1 + (t - s₀) ^ (-(1 / 2 : ℝ)))`
     (using `FinD1.chartCtx_abs_dSpace_le` and `sourceGU_u'_eq_nonlinExpU / sourceGU_v'_eq_nonlinExpV`).
4. **D3 — `fimiv7_unstableODE_proved : fimiv7_unstableODE_statement' Φ.PF ρ R χ`**:
   - Direct application of `Dyn.VIIA.fimiv7_unstableODE_of` using `hC1 : Dyn.VIIA.Need.mode_classical_C1 Φ.PF`
     (Track M, explicit hypothesis) and `aug_classical_duhamel_proved`.
-/
import ThermoBlowup.FinD2
import ThermoBlowup.ExactSplit
import ThermoBlowup.DynVIIA2

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ComplexConjugate

namespace ThermoBlowup.Dyn.Final.D

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Exact ThermoBlowup.Reg
open ThermoBlowup.Modes ThermoBlowup.FimiSpec ThermoBlowup.SemigroupReal ThermoBlowup.Wave2
open ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol ThermoBlowup.CentralCol ThermoBlowup.DynCold

/-! ### Section 1: Pin, central operator, and operator-continuity helpers -/

section OpHelpers

/-- Exact identification `pinH wPin ν β b (toX2 b u v) = (pinFnAt wPin ν β u v : ℂ)` requiring ONLY
`MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)` (valid at `t = s₀` without `ClassicalNeumann`). -/
lemma pinH_toX2_of_memLp {ν β b : ℝ} {wPin : ℝ → ℝ} (_hb : 0 < b) (hω : IsPinWeight wPin)
    (hP : 0 < Dyn.refP ν β) {u v : ℝ → ℝ} (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)) :
    pinH wPin ν β b (toX2 b u v) = ((pinFnAt wPin ν β u v : ℝ) : ℂ) := by
  have hcond : 0 < Dyn.refP ν β ∧ Continuous wPin ∧ ∀ η, 1 ≤ |η| → wPin η = 0 :=
    ⟨hP, hω.1.continuous, hω.2.1⟩
  unfold pinH R10.pinCLM R10.pinRawCLM pinFnAt pinRaw toX2 R10.toLpOU
  rw [dite_eq_left hcond]
  simp only [dite_eq_left hv, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul]
  rw [L2.inner_def]
  have h1 : (fun x => inner ℂ (((R10.memLp_pinWeight b hP hω.1.continuous hω.2.1).toLp
      (R10.pinWeight b wPin (Dyn.refP ν β)) : HSpace b) x)
      ((hv.toLp (fun x => (v x : ℂ)) : HSpace b) x)) =ᵐ[ouMeasure b]
      fun x => starRingEnd ℂ (R10.pinWeight b wPin (Dyn.refP ν β) x) * (v x : ℂ) := by
    filter_upwards [(R10.memLp_pinWeight b hP hω.1.continuous hω.2.1).coeFn_toLp,
      hv.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply']
  rw [integral_congr_ae h1, integral_ouMeasure b]
  have h2 : (∫ x in Ioi (0 : ℝ), ouW b x •
      (starRingEnd ℂ (R10.pinWeight b wPin (Dyn.refP ν β) x) * (v x : ℂ))) =
      ((∫ x in Ioi (0 : ℝ), wPin (innerC0 + Dyn.refP ν β * (x - 1)) * v x : ℝ) : ℂ) := by
    have hfun : (fun x => ouW b x •
        (starRingEnd ℂ (R10.pinWeight b wPin (Dyn.refP ν β) x) * (v x : ℂ))) =
        fun x => ((wPin (innerC0 + Dyn.refP ν β * (x - 1)) * v x : ℝ) : ℂ) := by
      funext x
      simp only [R10.pinWeight, Complex.conj_ofReal, Complex.real_smul]
      have hne : (ouW b x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos b x).ne'
      push_cast; field_simp
    rw [hfun]
    exact integral_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))
  rw [h2]; push_cast; ring

/-- Exact `ellCLM` evaluation on `toX2` requiring only `MemLp` of the second component. -/
lemma ellCLM_toX2_of_memLp {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {u v : ℝ → ℝ}
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    S.ellCLM (toX2 a u v) = ((pinFnAt wPin ν β u v : ℝ) : ℂ) := by
  rw [Exact.ell_eq_pinH S]
  exact pinH_toX2_of_memLp D.ha S.hwPin S.hP_pos hv

/-- Explicit modal expansion of `cenOp S V = (D.linOp + a) (S.projCentral V)`. -/
lemma cenOp_eq_sum {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (V : H2Space a) :
    Exact.cenOp S V = ∑ i ∈ centralModes,
      ((S.eig i + a : ℝ) : ℂ) • (S.psi i V • (S.phi i : H2Space a)) := by
  have hP : S.projCentral V =
      S.psi .weak V • (S.phi .weak : H2Space a) + S.psi .amp V • (S.phi .amp : H2Space a) := by
    unfold FiveModeData.projCentral
    rw [S.hcentral_split, add_apply, S.hpsi_riesz .weak V, S.hpsi_riesz .amp V]
  have hsub : (⟨S.projCentral V, Exact.projCentral_mem S V⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) =
      S.psi .weak V • S.phi .weak + S.psi .amp V • S.phi .amp := Subtype.ext hP
  unfold Exact.cenOp
  rw [hsub, map_add, map_smul, map_smul, S.hphi_eig .weak, S.hphi_eig .amp, hP]
  simp only [centralModes, Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
  push_cast
  module

/-- Pointwise `toX2` representation of `cenOp S (toX2 a u v)` for real pairs `(u, v)`. -/
lemma cenOp_toX2_real {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {u v : ℝ → ℝ} :
    Exact.cenOp S (toX2 a u v) =
      toX2 a
        (fun x => ∑ i ∈ centralModes, (S.eig i + a) * S.psiFn i u v * S.phiU i x)
        (fun x => ∑ i ∈ centralModes, (S.eig i + a) * S.psiFn i u v * S.phiV i x) := by
  rw [cenOp_eq_sum]
  have hphi_mem : ∀ i : ModeIdx,
      MemLp (fun x => (S.phiU i x : ℂ)) 2 (ouMeasure a) ∧
      MemLp (fun x => (S.phiV i x : ℂ)) 2 (ouMeasure a) ∧
      toX2 a (S.phiU i) (S.phiV i) = (S.phi i : H2Space a) := fun i => by
    have hdom : R10.pairFormDomain D.ha (S.phi i : H2Space a) :=
      R10.pairFormDomain.of_ouDomain (S.phi i).2
    have h1 : (fun x => (S.phiU i x : ℂ)) =ᵐ[ouMeasure a] (S.phi i : H2Space a).1 := by
      filter_upwards [(ouRep_spec D.ha hdom.1).2.1, ae_pos_ouMeasure a] with x hr hx
      have him := (S.hphi_real i x hx.le).1
      unfold FiveModeData.phiU
      rw [hr, abs_of_pos hx]
      exact Complex.ext rfl (by simp [him])
    have h2 : (fun x => (S.phiV i x : ℂ)) =ᵐ[ouMeasure a] (S.phi i : H2Space a).2 := by
      filter_upwards [(ouRep_spec D.ha hdom.2).2.1, ae_pos_ouMeasure a] with x hr hx
      have him := (S.hphi_real i x hx.le).2
      unfold FiveModeData.phiV
      rw [hr, abs_of_pos hx]
      exact Complex.ext rfl (by simp [him])
    have m1 : MemLp (fun x => (S.phiU i x : ℂ)) 2 (ouMeasure a) := (Lp.memLp _).ae_eq h1.symm
    have m2 : MemLp (fun x => (S.phiV i x : ℂ)) 2 (ouMeasure a) := (Lp.memLp _).ae_eq h2.symm
    refine ⟨m1, m2, Prod.ext ?_ ?_⟩
    · unfold toX2; rw [R10.toLpOU_eq_of_memLp m1]
      exact Lp.ext (m1.coeFn_toLp.trans h1)
    · unfold toX2; rw [R10.toLpOU_eq_of_memLp m2]
      exact Lp.ext (m2.coeFn_toLp.trans h2)
  have hterm : ∀ i : ModeIdx,
      ((S.eig i + a : ℝ) : ℂ) • (S.psi i (toX2 a u v) • (S.phi i : H2Space a)) =
        toX2 a (fun x => (S.eig i + a) * S.psiFn i u v * S.phiU i x)
          (fun x => (S.eig i + a) * S.psiFn i u v * S.phiV i x) := fun i => by
    have hpsi : S.psi i (toX2 a u v) = (S.psiFn i u v : ℂ) :=
      Dyn.VIIA.fiveMode_psi_ofReal_eq S i u v
    rw [hpsi, smul_smul, ← Complex.ofReal_mul, ← (hphi_mem i).2.2]
    let hc := (S.eig i + a) * S.psiFn i u v
    have m1 : MemLp (fun x => ((hc * S.phiU i x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      simpa only [Complex.ofReal_mul] using (hphi_mem i).1.const_mul (hc : ℂ)
    have m2 : MemLp (fun x => ((hc * S.phiV i x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      simpa only [Complex.ofReal_mul] using (hphi_mem i).2.1.const_mul (hc : ℂ)
    refine Prod.ext ?_ ?_
    · change (hc : ℂ) • R10.toLpOU a (fun x => (S.phiU i x : ℂ)) = R10.toLpOU a (fun x => ((hc * S.phiU i x : ℝ) : ℂ))
      rw [R10.toLpOU_eq_of_memLp (hphi_mem i).1, R10.toLpOU_eq_of_memLp m1]
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul (hc : ℂ) ((hphi_mem i).1.toLp _), (hphi_mem i).1.coeFn_toLp,
        m1.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]; dsimp only [hc]; push_cast; ring
    · change (hc : ℂ) • R10.toLpOU a (fun x => (S.phiV i x : ℂ)) = R10.toLpOU a (fun x => ((hc * S.phiV i x : ℝ) : ℂ))
      rw [R10.toLpOU_eq_of_memLp (hphi_mem i).2.1, R10.toLpOU_eq_of_memLp m2]
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul (hc : ℂ) ((hphi_mem i).2.1.toLp _), (hphi_mem i).2.1.coeFn_toLp,
        m2.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]; dsimp only [hc]; push_cast; ring
  rw [show centralModes = {.weak, .amp} from rfl,
    Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp), hterm .weak, hterm .amp]
  have mw1 : MemLp (fun x => (((S.eig .weak + a) * S.psiFn .weak u v * S.phiU .weak x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    simpa only [Complex.ofReal_mul] using (hphi_mem .weak).1.const_mul (((S.eig .weak + a) * S.psiFn .weak u v : ℝ) : ℂ)
  have mw2 : MemLp (fun x => (((S.eig .weak + a) * S.psiFn .weak u v * S.phiV .weak x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    simpa only [Complex.ofReal_mul] using (hphi_mem .weak).2.1.const_mul (((S.eig .weak + a) * S.psiFn .weak u v : ℝ) : ℂ)
  have ma1 : MemLp (fun x => (((S.eig .amp + a) * S.psiFn .amp u v * S.phiU .amp x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    simpa only [Complex.ofReal_mul] using (hphi_mem .amp).1.const_mul (((S.eig .amp + a) * S.psiFn .amp u v : ℝ) : ℂ)
  have ma2 : MemLp (fun x => (((S.eig .amp + a) * S.psiFn .amp u v * S.phiV .amp x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    simpa only [Complex.ofReal_mul] using (hphi_mem .amp).2.1.const_mul (((S.eig .amp + a) * S.psiFn .amp u v : ℝ) : ℂ)
  have ms1 : MemLp (fun x => (((S.eig .weak + a) * S.psiFn .weak u v * S.phiU .weak x +
      (S.eig .amp + a) * S.psiFn .amp u v * S.phiU .amp x : ℝ) : ℂ)) 2 (ouMeasure a) :=
    (mw1.add ma1).ae_eq (Eventually.of_forall fun _ => by simp only [Pi.add_apply, Complex.ofReal_add])
  have ms2 : MemLp (fun x => (((S.eig .weak + a) * S.psiFn .weak u v * S.phiV .weak x +
      (S.eig .amp + a) * S.psiFn .amp u v * S.phiV .amp x : ℝ) : ℂ)) 2 (ouMeasure a) :=
    (mw2.add ma2).ae_eq (Eventually.of_forall fun _ => by simp only [Pi.add_apply, Complex.ofReal_add])
  refine Prod.ext ?_ ?_
  · change R10.toLpOU a _ + R10.toLpOU a _ = R10.toLpOU a (fun x => ((∑ i ∈ {.weak, .amp}, (S.eig i + a) * S.psiFn i u v * S.phiU i x : ℝ) : ℂ))
    simp only [Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
    rw [R10.toLpOU_eq_of_memLp mw1, R10.toLpOU_eq_of_memLp ma1, R10.toLpOU_eq_of_memLp ms1]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (mw1.toLp _) (ma1.toLp _), mw1.coeFn_toLp, ma1.coeFn_toLp,
      ms1.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h3, h4, Complex.ofReal_add]
  · change R10.toLpOU a _ + R10.toLpOU a _ = R10.toLpOU a (fun x => ((∑ i ∈ {.weak, .amp}, (S.eig i + a) * S.psiFn i u v * S.phiV i x : ℝ) : ℂ))
    simp only [Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
    rw [R10.toLpOU_eq_of_memLp mw2, R10.toLpOU_eq_of_memLp ma2, R10.toLpOU_eq_of_memLp ms2]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (mw2.toLp _) (ma2.toLp _), mw2.coeFn_toLp, ma2.coeFn_toLp,
      ms2.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h3, h4, Complex.ofReal_add]

/-- Continuity of `β ↦ Ds.linOp ⟨refColAt ν β as, _⟩` at every `β₀ > βstar` for fixed `βs > βstar`. -/
theorem linOp_refCol_continuousAt {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    ∃ βstar : ℝ, 1 < βstar ∧
      ∀ (βs : ℝ), βstar < βs → ∀ (Ds : ProfileCoupledData ν βs (refA ν βs)),
        let as := refA ν βs
        ∀ β₀ : ℝ, βstar < β₀ →
          ContinuousAt (fun β =>
            toX2 as (linOpPtU ν βs (refFaU ν β) (refFaV ν β))
              (linOpPtV ν βs (refFaU ν β) (refFaV ν β))) β₀ ∧
          ∃ hm : refColAt ν β₀ as ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha),
            Ds.linOp ⟨refColAt ν β₀ as, hm⟩ =
              toX2 as (linOpPtU ν βs (refFaU ν β₀) (refFaV ν β₀))
                (linOpPtV ν βs (refFaU ν β₀) (refFaV ν β₀)) := by
  have hν0 : 0 < ν := by linarith [hν.1]
  have hνi2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith [hν.1]
  obtain ⟨β₁, h1⟩ := Exact.Fa_env hν
  obtain ⟨β₂, h2⟩ := Exact.prof_env hν
  obtain ⟨β₃, hS⟩ := steady_profile_family canonColdFamily
  obtain ⟨β₄, hf_j, hf'_j, hw_j, hw'_j⟩ := profile_joint hν
  obtain ⟨β₅, ha_cd, hμ_cd, -, -, -, -⟩ := scalars_C1 hν
  obtain ⟨β₆, h6⟩ := Exact.refFa_classical
  let βstar : ℝ := max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) 2)
  have hgt1 : 1 < βstar := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨βstar, hgt1, fun βs hβs Ds β₀ hβ₀ => ?_⟩
  let as := refA ν βs
  have hβs_2 : β₂ < βs := lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hβs
  have hβs_4 : β₄ < βs := lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hβs
  have hβ₀_1 : β₁ < β₀ := lt_of_le_of_lt (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hβ₀
  have hβ₀_2 : β₂ < β₀ := lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hβ₀
  have hβ₀_3 : β₃ < β₀ := lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hβ₀
  have hβ₀_4 : β₄ < β₀ := lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hβ₀
  have hβ₀_5 : β₅ < β₀ := lt_of_le_of_lt (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hβ₀
  have hβ₀_6 : β₆ ≤ β₀ := le_trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hβ₀.le
  obtain ⟨Cs, hCs1, hps_ev⟩ := h2 βs hβs_2
  obtain ⟨has_bd, hμs_bd, hps⟩ := hps_ev.self_of_nhds
  obtain ⟨Cfa, hCfa1, hfa_ev⟩ := h1 β₀ hβ₀_1
  obtain ⟨Cp, hCp1, hp_ev⟩ := h2 β₀ hβ₀_2
  have hgt_ev : ∀ᶠ β in 𝓝 β₀, βstar < β := Ioi_mem_nhds hβ₀
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hgt_ev.and (hfa_ev.and hp_ev))
  -- Exact pointwise expressions on `x > 0` using `refFa_linOpPt_eq`
  let gu : ℝ → ℝ → ℝ := fun β x =>
    2 * refA ν β * refFaU ν β x + 2 * refMu ν β * refF0U ν β x +
      (refA ν β - as) * x * deriv (refFaU ν β) x +
      (refMu ν βs - refMu ν β) * refFaU ν β x -
      (profEvalE ν βs x - profEvalE ν β x) * refFaU ν β x -
      (profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x) * refFaV ν β x
  let gv : ℝ → ℝ → ℝ := fun β x =>
    2 * refA ν β * refFaV ν β x +
      (refA ν β - as) * x * deriv (refFaV ν β) x +
      ν⁻¹ * ((profEvalE ν βs x - profEvalE ν β x) * refFaU ν β x +
        (profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x) * refFaV ν β x)
  have hEq : ∀ β ∈ ball β₀ δ, ∀ x > 0,
      linOpPtU ν βs (refFaU ν β) (refFaV ν β) x = gu β x ∧
      linOpPtV ν βs (refFaU ν β) (refFaV ν β) x = gv β x := by
    intro β hβ x hx
    have hgt := (hball β hβ).1
    have h3 : β₃ ≤ β := le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hgt.le
    obtain ⟨_, _, _, _, hLU, hLV⟩ := Dyn.VI.refFa_linOpPt_eq hν0 (hS β h3 ν hν) x
    constructor
    · have hsub : linOpPtU ν βs (refFaU ν β) (refFaV ν β) x - linOpPtU ν β (refFaU ν β) (refFaV ν β) x =
          (refA ν β - as) * x * deriv (refFaU ν β) x + (refMu ν βs - refMu ν β) * refFaU ν β x -
          (profEvalE ν βs x - profEvalE ν β x) * refFaU ν β x -
          (profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x) * refFaV ν β x := by
        unfold linOpPtU; dsimp only [as]; ring
      dsimp only [gu]; linarith only [hLU, hsub]
    · have hsub : linOpPtV ν βs (refFaU ν β) (refFaV ν β) x - linOpPtV ν β (refFaU ν β) (refFaV ν β) x =
          (refA ν β - as) * x * deriv (refFaV ν β) x +
          ν⁻¹ * ((profEvalE ν βs x - profEvalE ν β x) * refFaU ν β x +
            (profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x) * refFaV ν β x) := by
        unfold linOpPtV; dsimp only [as]; ring
      dsimp only [gv]; linarith only [hLV, hsub]
  -- Explicit formula for `deriv (refFaU/V ν β) x` on `x ≥ 0` via `SteadyProfile`
  have hderiv_Fa : ∀ β ∈ ball β₀ δ, ∀ x ≥ 0,
      deriv (refFaU ν β) x = -(Dyn.profF' ν β x + x * ((refA ν β * x * Dyn.profF' ν β x -
        (refMu ν β - profEvalE ν β x) * Dyn.profF ν β x) / ν)) ∧
      deriv (refFaV ν β) x = -(Dyn.profW' ν β x + x * (refA ν β * x * Dyn.profW' ν β x -
        ν⁻¹ * profEvalE ν β x * Dyn.profF ν β x + 2 * refA ν β)) := by
    intro β hβ x hx
    have hgt := (hball β hβ).1
    have h3 : β₃ ≤ β := le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hgt.le
    have hst := hS β h3 ν hν
    have hev := steady_even hst hν0
    have hF1 : HasDerivAt (Dyn.profF' ν β)
        ((refA ν β * x * Dyn.profF' ν β x - (refMu ν β - profEvalE ν β x) * Dyn.profF ν β x) / ν) x := by
      refine (hev x).2.1.congr_deriv ?_
      unfold steadyF2 profEvalE Dyn.profF Dyn.profW Dyn.profF' refA refMu
      rw [abs_of_nonneg hx]; simp only [hx, ↓reduceIte]
    have hW1 : HasDerivAt (Dyn.profW' ν β)
        (refA ν β * x * Dyn.profW' ν β x - ν⁻¹ * profEvalE ν β x * Dyn.profF ν β x + 2 * refA ν β) x := by
      refine (hev x).2.2.2.1.congr_deriv ?_
      unfold steadyW2 profEvalE Dyn.profF Dyn.profW Dyn.profW' refA
      rw [abs_of_nonneg hx]; simp only [hx, ↓reduceIte]; ring
    have hdU : HasDerivAt (refFaU ν β)
        (-(Dyn.profF' ν β x + x * ((refA ν β * x * Dyn.profF' ν β x -
          (refMu ν β - profEvalE ν β x) * Dyn.profF ν β x) / ν))) x := by
      have h0 := ((hasDerivAt_id x).mul hF1).neg
      exact h0.congr_deriv (by dsimp only [id]; ring)
    have hdV : HasDerivAt (refFaV ν β)
        (-(Dyn.profW' ν β x + x * (refA ν β * x * Dyn.profW' ν β x -
          ν⁻¹ * profEvalE ν β x * Dyn.profF ν β x + 2 * refA ν β))) x := by
      have h0 := (((hasDerivAt_id x).mul hW1).neg).sub_const 2
      exact h0.congr_deriv (by dsimp only [id]; ring)
    exact ⟨hdU.deriv, hdV.deriv⟩
  -- Define clean jointly continuous functions `gu', gv'` agreeing with `gu, gv` on `ball β₀ δ × Ici 0`
  let dFaU : ℝ → ℝ → ℝ := fun β x => -(Dyn.profF' ν β x + x * ((refA ν β * x * Dyn.profF' ν β x -
      (refMu ν β - profEvalE ν β x) * Dyn.profF ν β x) / ν))
  let dFaV : ℝ → ℝ → ℝ := fun β x => -(Dyn.profW' ν β x + x * (refA ν β * x * Dyn.profW' ν β x -
      ν⁻¹ * profEvalE ν β x * Dyn.profF ν β x + 2 * refA ν β))
  let gu' : ℝ → ℝ → ℝ := fun β x =>
    2 * refA ν β * refFaU ν β x + 2 * refMu ν β * refF0U ν β x +
      (refA ν β - as) * x * dFaU β x + (refMu ν βs - refMu ν β) * refFaU ν β x -
      (profEvalE ν βs x - profEvalE ν β x) * refFaU ν β x -
      (profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x) * refFaV ν β x
  let gv' : ℝ → ℝ → ℝ := fun β x =>
    2 * refA ν β * refFaV ν β x + (refA ν β - as) * x * dFaV β x +
      ν⁻¹ * ((profEvalE ν βs x - profEvalE ν β x) * refFaU ν β x +
        (profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x) * refFaV ν β x)
  have hEq' : ∀ β ∈ ball β₀ δ, ∀ x > 0,
      linOpPtU ν βs (refFaU ν β) (refFaV ν β) x = gu' β x ∧
      linOpPtV ν βs (refFaU ν β) (refFaV ν β) x = gv' β x := fun β hβ x hx => by
    obtain ⟨h1', h2'⟩ := hEq β hβ x hx
    obtain ⟨d1, d2⟩ := hderiv_Fa β hβ x hx.le
    dsimp only [gu, gv] at h1' h2'
    rw [d1] at h1'; rw [d2] at h2'
    exact ⟨h1', h2'⟩
  -- Continuity in `x` on `Ici 0` for each `β ∈ ball β₀ δ`
  have hgu_cont : ∀ β ∈ ball β₀ δ, ContinuousOn (gu' β) (Ici 0) := fun β hβ => by
    have hgt := (hball β hβ).1
    have h4 : β₄ < β := lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hgt
    have cF : ContinuousOn (Dyn.profF ν β) (Ici 0) :=
      (hf_j.1.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨h4, hx⟩).congr fun _ _ => rfl
    have cFs : ContinuousOn (Dyn.profF ν βs) (Ici 0) :=
      (hf_j.1.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hβs_4, hx⟩).congr fun _ _ => rfl
    have cF' : ContinuousOn (Dyn.profF' ν β) (Ici 0) :=
      (hf'_j.1.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨h4, hx⟩).congr fun _ _ => rfl
    have cW' : ContinuousOn (Dyn.profW' ν β) (Ici 0) :=
      (hw'_j.1.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨h4, hx⟩).congr fun _ _ => rfl
    have cE : ContinuousOn (profEvalE ν β) (Ici 0) :=
      (Real.continuous_exp.comp_continuousOn
        (hw_j.1.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨h4, hx⟩)).congr fun _ _ => rfl
    have cEs : ContinuousOn (profEvalE ν βs) (Ici 0) :=
      (Real.continuous_exp.comp_continuousOn
        (hw_j.1.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hβs_4, hx⟩)).congr fun _ _ => rfl
    have cFaU : ContinuousOn (refFaU ν β) (Ici 0) := (continuousOn_id.mul cF').neg
    have cFaV : ContinuousOn (refFaV ν β) (Ici 0) := (continuousOn_id.mul cW').neg.sub continuousOn_const
    have cdFaU : ContinuousOn (dFaU β) (Ici 0) :=
      (cF'.add (continuousOn_id.mul ((((continuousOn_const.mul continuousOn_id).mul cF').sub
        ((continuousOn_const.sub cE).mul cF)).div_const ν))).neg
    exact (((((continuousOn_const.mul cFaU).add (continuousOn_const.mul cF)).add
      ((continuousOn_const.mul continuousOn_id).mul cdFaU)).add (continuousOn_const.mul cFaU)).sub
      ((cEs.sub cE).mul cFaU)).sub (((cEs.mul cFs).sub (cE.mul cF)).mul cFaV)
  have hgv_cont : ∀ β ∈ ball β₀ δ, ContinuousOn (gv' β) (Ici 0) := fun β hβ => by
    have hgt := (hball β hβ).1
    have h4 : β₄ < β := lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hgt
    have cF : ContinuousOn (Dyn.profF ν β) (Ici 0) :=
      (hf_j.1.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨h4, hx⟩).congr fun _ _ => rfl
    have cFs : ContinuousOn (Dyn.profF ν βs) (Ici 0) :=
      (hf_j.1.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hβs_4, hx⟩).congr fun _ _ => rfl
    have cF' : ContinuousOn (Dyn.profF' ν β) (Ici 0) :=
      (hf'_j.1.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨h4, hx⟩).congr fun _ _ => rfl
    have cW' : ContinuousOn (Dyn.profW' ν β) (Ici 0) :=
      (hw'_j.1.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨h4, hx⟩).congr fun _ _ => rfl
    have cE : ContinuousOn (profEvalE ν β) (Ici 0) :=
      (Real.continuous_exp.comp_continuousOn
        (hw_j.1.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨h4, hx⟩)).congr fun _ _ => rfl
    have cEs : ContinuousOn (profEvalE ν βs) (Ici 0) :=
      (Real.continuous_exp.comp_continuousOn
        (hw_j.1.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hβs_4, hx⟩)).congr fun _ _ => rfl
    have cFaU : ContinuousOn (refFaU ν β) (Ici 0) := (continuousOn_id.mul cF').neg
    have cFaV : ContinuousOn (refFaV ν β) (Ici 0) := (continuousOn_id.mul cW').neg.sub continuousOn_const
    have cdFaV : ContinuousOn (dFaV β) (Ici 0) :=
      (cW'.add (continuousOn_id.mul ((((continuousOn_const.mul continuousOn_id).mul cW').sub
        ((continuousOn_const.mul cE).mul cF)).add continuousOn_const))).neg
    exact ((continuousOn_const.mul cFaV).add ((continuousOn_const.mul continuousOn_id).mul cdFaV)).add
      (continuousOn_const.mul (((cEs.sub cE).mul cFaU).add (((cEs.mul cFs).sub (cE.mul cF)).mul cFaV)))
  -- Uniform polynomial dominating envelope `Ctot * (1 + x)^6` on `ball β₀ δ`
  obtain ⟨Ctot, hCtot_def⟩ : ∃ x : ℝ, x = 200 * (Cs + Cp + 1) ^ 2 * Cfa := ⟨_, rfl⟩
  have hdom : ∀ β ∈ ball β₀ δ, ∀ x > 0, |gu' β x| ≤ Ctot * (1 + x) ^ 6 ∧ |gv' β x| ≤ Ctot * (1 + x) ^ 6 := by
    intro β hβ x hx
    obtain ⟨u₁, u₂, v₁, v₂, cu, cv, hfa⟩ := (hball β hβ).2.1
    obtain ⟨ha_bd, hμ_bd, hp⟩ := (hball β hβ).2.2
    obtain ⟨⟨hFaU, hu1, -⟩, ⟨hFaV, hv1, -⟩, -, hF0⟩ := hfa x hx.le
    obtain ⟨hf_bd, -, -, hE_bd⟩ := hp x hx.le
    obtain ⟨hfs_bd, -, -, hEs_bd⟩ := hps x hx.le
    obtain ⟨du1, _⟩ := ClassicalNeumann.deriv_eq cu hx
    obtain ⟨dv1, _⟩ := ClassicalNeumann.deriv_eq cv hx
    obtain ⟨d1, d2⟩ := hderiv_Fa β hβ x hx.le
    have hdU_bd : |dFaU β x| ≤ Cfa * (1 + x) ^ 4 := by dsimp only [dFaU]; rwa [← d1, du1]
    have hdV_bd : |dFaV β x| ≤ Cfa * (1 + x) ^ 4 := by dsimp only [dFaV]; rwa [← d2, dv1]
    have hE0 : |profEvalE ν β x| ≤ Cp := by unfold profEvalE; rw [abs_of_pos (Real.exp_pos _)]; exact hE_bd
    have hEs0 : |profEvalE ν βs x| ≤ Cs := by unfold profEvalE; rw [abs_of_pos (Real.exp_pos _)]; exact hEs_bd
    have h1x : (1 : ℝ) ≤ 1 + x := by linarith only [hx]
    have hx_le : |x| ≤ 1 + x := by rw [abs_of_pos hx]; linarith only [hx]
    have hp4 : (1 + x) ^ 4 ≤ (1 + x) ^ 6 := pow_le_pow_right₀ h1x (by norm_num)
    have hp5 : (1 + x) ^ 5 ≤ (1 + x) ^ 6 := pow_le_pow_right₀ h1x (by norm_num)
    have hCfa0 : 0 ≤ Cfa := by linarith only [hCfa1]
    have hCs0 : 0 ≤ Cs := by linarith only [hCs1]
    have hCp0 : 0 ≤ Cp := by linarith only [hCp1]
    have hS : 0 ≤ Cs + Cp + 1 := by linarith only [hCs0, hCp0]
    have hS1 : 1 ≤ Cs + Cp + 1 := by linarith only [hCs0, hCp0]
    have hS2 : Cs + Cp + 1 ≤ (Cs + Cp + 1) ^ 2 := by nlinarith only [hS1]
    have hFaU6 : |refFaU ν β x| ≤ Cfa * (1 + x) ^ 6 := hFaU.trans (mul_le_mul_of_nonneg_left hp4 hCfa0)
    have hFaV6 : |refFaV ν β x| ≤ Cfa * (1 + x) ^ 6 := hFaV.trans (mul_le_mul_of_nonneg_left hp4 hCfa0)
    have hF06 : |refF0U ν β x| ≤ Cfa * (1 + x) ^ 6 := hF0.trans (mul_le_mul_of_nonneg_left hp4 hCfa0)
    have hxdU6 : |x * dFaU β x| ≤ Cfa * (1 + x) ^ 6 := by
      rw [abs_mul]
      calc |x| * |dFaU β x| ≤ (1 + x) * (Cfa * (1 + x) ^ 4) := mul_le_mul hx_le hdU_bd (abs_nonneg _) (by positivity)
        _ = Cfa * (1 + x) ^ 5 := by ring
        _ ≤ Cfa * (1 + x) ^ 6 := mul_le_mul_of_nonneg_left hp5 hCfa0
    have hxdV6 : |x * dFaV β x| ≤ Cfa * (1 + x) ^ 6 := by
      rw [abs_mul]
      calc |x| * |dFaV β x| ≤ (1 + x) * (Cfa * (1 + x) ^ 4) := mul_le_mul hx_le hdV_bd (abs_nonneg _) (by positivity)
        _ = Cfa * (1 + x) ^ 5 := by ring
        _ ≤ Cfa * (1 + x) ^ 6 := mul_le_mul_of_nonneg_left hp5 hCfa0
    have hdE : |profEvalE ν βs x - profEvalE ν β x| ≤ Cs + Cp + 1 := (abs_sub _ _).trans (by linarith only [hEs0, hE0])
    have hdEF : |profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x| ≤
        (Cs + Cp + 1) ^ 2 * (1 + x) ^ 2 := by
      have m1 : |profEvalE ν βs x * Dyn.profF ν βs x| ≤ Cs ^ 2 * (1 + x) ^ 2 := by
        rw [abs_mul]
        exact (mul_le_mul hEs0 hfs_bd (abs_nonneg _) hCs0).trans (le_of_eq (by ring))
      have m2 : |profEvalE ν β x * Dyn.profF ν β x| ≤ Cp ^ 2 * (1 + x) ^ 2 := by
        rw [abs_mul]
        exact (mul_le_mul hE0 hf_bd (abs_nonneg _) hCp0).trans (le_of_eq (by ring))
      have hsq : Cs ^ 2 + Cp ^ 2 ≤ (Cs + Cp + 1) ^ 2 := by nlinarith only [hCs0, hCp0]
      exact (abs_sub _ _).trans (by nlinarith only [m1, m2, hsq, sq_nonneg (1 + x)])
    have hEFv6 : |(profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x) * refFaV ν β x| ≤
        (Cs + Cp + 1) ^ 2 * Cfa * (1 + x) ^ 6 := by
      rw [abs_mul]
      exact (mul_le_mul hdEF hFaV (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    have ha_s : |refA ν β - as| ≤ Cs + Cp + 1 := (abs_sub _ _).trans (by linarith only [ha_bd, has_bd])
    have hμ_s : |refMu ν βs - refMu ν β| ≤ Cs + Cp + 1 := (abs_sub _ _).trans (by linarith only [hμs_bd, hμ_bd])
    have hBase : 0 ≤ (Cs + Cp + 1) ^ 2 * Cfa * (1 + x) ^ 6 := by positivity
    have hS_le : (Cs + Cp + 1) * (Cfa * (1 + x) ^ 6) ≤ (Cs + Cp + 1) ^ 2 * Cfa * (1 + x) ^ 6 := by
      calc _ = (Cs + Cp + 1) * (Cfa * (1 + x) ^ 6) := rfl
        _ ≤ (Cs + Cp + 1) ^ 2 * (Cfa * (1 + x) ^ 6) := mul_le_mul_of_nonneg_right hS2 (by positivity)
        _ = _ := by ring
    have hCp_le : Cp * (Cfa * (1 + x) ^ 6) ≤ (Cs + Cp + 1) ^ 2 * Cfa * (1 + x) ^ 6 :=
      (mul_le_mul_of_nonneg_right (by linarith only [hCs0] : Cp ≤ Cs + Cp + 1) (by positivity)).trans hS_le
    dsimp only [gu', gv']
    constructor
    · have t1 := abs_sub (2 * refA ν β * refFaU ν β x + 2 * refMu ν β * refF0U ν β x +
          (refA ν β - as) * x * dFaU β x + (refMu ν βs - refMu ν β) * refFaU ν β x -
          (profEvalE ν βs x - profEvalE ν β x) * refFaU ν β x)
          ((profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x) * refFaV ν β x)
      have t2 := abs_sub (2 * refA ν β * refFaU ν β x + 2 * refMu ν β * refF0U ν β x +
          (refA ν β - as) * x * dFaU β x + (refMu ν βs - refMu ν β) * refFaU ν β x)
          ((profEvalE ν βs x - profEvalE ν β x) * refFaU ν β x)
      have t3 := abs_add_le (2 * refA ν β * refFaU ν β x + 2 * refMu ν β * refF0U ν β x +
          (refA ν β - as) * x * dFaU β x) ((refMu ν βs - refMu ν β) * refFaU ν β x)
      have t4 := abs_add_le (2 * refA ν β * refFaU ν β x + 2 * refMu ν β * refF0U ν β x)
          ((refA ν β - as) * x * dFaU β x)
      have t5 := abs_add_le (2 * refA ν β * refFaU ν β x) (2 * refMu ν β * refF0U ν β x)
      have b1 : |2 * refA ν β * refFaU ν β x| ≤ 2 * (Cp * (Cfa * (1 + x) ^ 6)) := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul ha_bd hFaU6 (abs_nonneg _) hCp0) two_pos.le
      have b2 : |2 * refMu ν β * refF0U ν β x| ≤ 2 * (Cp * (Cfa * (1 + x) ^ 6)) := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hμ_bd hF06 (abs_nonneg _) hCp0) two_pos.le
      have b3 : |(refA ν β - as) * x * dFaU β x| ≤ (Cs + Cp + 1) * (Cfa * (1 + x) ^ 6) := by
        rw [mul_assoc, abs_mul]; exact mul_le_mul ha_s hxdU6 (abs_nonneg _) hS
      have b4 : |(refMu ν βs - refMu ν β) * refFaU ν β x| ≤ (Cs + Cp + 1) * (Cfa * (1 + x) ^ 6) := by
        rw [abs_mul]; exact mul_le_mul hμ_s hFaU6 (abs_nonneg _) hS
      have b5 : |(profEvalE ν βs x - profEvalE ν β x) * refFaU ν β x| ≤ (Cs + Cp + 1) * (Cfa * (1 + x) ^ 6) := by
        rw [abs_mul]; exact mul_le_mul hdE hFaU6 (abs_nonneg _) hS
      rw [hCtot_def]
      linarith only [t1, t2, t3, t4, t5, b1, b2, b3, b4, b5, hEFv6, hCp_le, hS_le, hBase]
    · have t1 := abs_add_le (2 * refA ν β * refFaV ν β x + (refA ν β - as) * x * dFaV β x)
          (ν⁻¹ * ((profEvalE ν βs x - profEvalE ν β x) * refFaU ν β x +
            (profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x) * refFaV ν β x))
      have t2 := abs_add_le (2 * refA ν β * refFaV ν β x) ((refA ν β - as) * x * dFaV β x)
      have t3 := abs_add_le ((profEvalE ν βs x - profEvalE ν β x) * refFaU ν β x)
          ((profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x) * refFaV ν β x)
      have b1 : |2 * refA ν β * refFaV ν β x| ≤ 2 * (Cp * (Cfa * (1 + x) ^ 6)) := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul ha_bd hFaV6 (abs_nonneg _) hCp0) two_pos.le
      have b2 : |(refA ν β - as) * x * dFaV β x| ≤ (Cs + Cp + 1) * (Cfa * (1 + x) ^ 6) := by
        rw [mul_assoc, abs_mul]; exact mul_le_mul ha_s hxdV6 (abs_nonneg _) hS
      have b3 : |(profEvalE ν βs x - profEvalE ν β x) * refFaU ν β x| ≤ (Cs + Cp + 1) * (Cfa * (1 + x) ^ 6) := by
        rw [abs_mul]; exact mul_le_mul hdE hFaU6 (abs_nonneg _) hS
      have b4 : |ν⁻¹ * ((profEvalE ν βs x - profEvalE ν β x) * refFaU ν β x +
            (profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x) * refFaV ν β x)| ≤
          2 * (2 * ((Cs + Cp + 1) ^ 2 * Cfa * (1 + x) ^ 6)) := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
        exact mul_le_mul hνi2 (by linarith only [t3, b3, hEFv6, hS_le]) (abs_nonneg _) two_pos.le
      rw [hCtot_def]
      linarith only [t1, t2, b1, b2, b4, hCp_le, hS_le, hBase]
  -- Pointwise continuity in `β` at `β₀` for fixed `x > 0`
  have hpt : ∀ x > 0, ContinuousAt (fun β => gu' β x) β₀ ∧ ContinuousAt (fun β => gv' β x) β₀ := by
    intro x hx
    have ha_c : ContinuousAt (refA ν) β₀ := ha_cd.continuousOn.continuousAt (Ioi_mem_nhds hβ₀_5)
    have hμ_c : ContinuousAt (refMu ν) β₀ := hμ_cd.continuousOn.continuousAt (Ioi_mem_nhds hβ₀_5)
    have hmaps : MapsTo (fun β : ℝ => (β, x)) (Ioi β₄) (Ioi β₄ ×ˢ Ici 0) := fun β hβ => ⟨hβ, hx.le⟩
    have cF : ContinuousAt (fun β => Dyn.profF ν β x) β₀ :=
      ((hf_j.1.comp (continuousOn_id.prodMk continuousOn_const) hmaps).continuousAt (Ioi_mem_nhds hβ₀_4)).congr
        (Eventually.of_forall fun _ => rfl)
    have cF' : ContinuousAt (fun β => Dyn.profF' ν β x) β₀ :=
      ((hf'_j.1.comp (continuousOn_id.prodMk continuousOn_const) hmaps).continuousAt (Ioi_mem_nhds hβ₀_4)).congr
        (Eventually.of_forall fun _ => rfl)
    have cW' : ContinuousAt (fun β => Dyn.profW' ν β x) β₀ :=
      ((hw'_j.1.comp (continuousOn_id.prodMk continuousOn_const) hmaps).continuousAt (Ioi_mem_nhds hβ₀_4)).congr
        (Eventually.of_forall fun _ => rfl)
    have cE : ContinuousAt (fun β => profEvalE ν β x) β₀ :=
      (Real.continuous_exp.continuousAt.comp
        ((hw_j.1.comp (continuousOn_id.prodMk continuousOn_const) hmaps).continuousAt (Ioi_mem_nhds hβ₀_4))).congr
        (Eventually.of_forall fun _ => rfl)
    have cFaU : ContinuousAt (fun β => refFaU ν β x) β₀ := (continuousAt_const.mul cF').neg
    have cFaV : ContinuousAt (fun β => refFaV ν β x) β₀ := (continuousAt_const.mul cW').neg.sub continuousAt_const
    have cdFaU : ContinuousAt (fun β => dFaU β x) β₀ :=
      (cF'.add (continuousAt_const.mul ((((ha_c.mul continuousAt_const).mul cF').sub
        ((hμ_c.sub cE).mul cF)).div_const ν))).neg
    have cdFaV : ContinuousAt (fun β => dFaV β x) β₀ :=
      (cW'.add (continuousAt_const.mul ((((ha_c.mul continuousAt_const).mul cW').sub
        ((continuousAt_const.mul cE).mul cF)).add (continuousAt_const.mul ha_c)))).neg
    exact ⟨(((((continuousAt_const.mul ha_c).mul cFaU).add ((continuousAt_const.mul hμ_c).mul cF)).add
        (((ha_c.sub continuousAt_const).mul continuousAt_const).mul cdFaU)).add
        ((continuousAt_const.sub hμ_c).mul cFaU)).sub
        ((continuousAt_const.sub cE).mul cFaU) |>.sub
        ((continuousAt_const.sub (cE.mul cF)).mul cFaV),
      (((continuousAt_const.mul ha_c).mul cFaV).add
        (((ha_c.sub continuousAt_const).mul continuousAt_const).mul cdFaV)).add
        (continuousAt_const.mul (((continuousAt_const.sub cE).mul cFaU).add
          ((continuousAt_const.sub (cE.mul cF)).mul cFaV)))⟩
  constructor
  · have hcu : ContinuousAt (fun β => R10.toLpOU as (fun x => (gu' β x : ℂ))) β₀ :=
      (continuousWithinAt_toLpOU_of_dominated Ds.ha (mem_ball_self hδ) hgu_cont
        (fun β hβ x hx => (hdom β hβ x hx).1) (fun x hx => (hpt x hx).1.continuousWithinAt)).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self hδ))
    have hcv : ContinuousAt (fun β => R10.toLpOU as (fun x => (gv' β x : ℂ))) β₀ :=
      (continuousWithinAt_toLpOU_of_dominated Ds.ha (mem_ball_self hδ) hgv_cont
        (fun β hβ x hx => (hdom β hβ x hx).2) (fun x hx => (hpt x hx).2.continuousWithinAt)).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self hδ))
    refine (hcu.prodMk hcv).congr ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with β hβ
    have h6_β : β₆ ≤ β := le_trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) (hball β hβ).1.le
    obtain ⟨⟨u₁, u₂, cu⟩, v₁, v₂, cv⟩ := h6 β h6_β ν hν
    obtain ⟨mU, mV, _, _⟩ := Exact.linOp_classical Ds cu cv
    have hmem_u : MemLp (fun x => (gu' β x : ℂ)) 2 (ouMeasure as) :=
      memLp_complex (memLp_of_poly_growth Ds.ha (aestronglyMeasurable_ouMeasure_of_continuousOn (hgu_cont β hβ))
        fun x hx => (hdom β hβ x hx).1)
    have hmem_v : MemLp (fun x => (gv' β x : ℂ)) 2 (ouMeasure as) :=
      memLp_complex (memLp_of_poly_growth Ds.ha (aestronglyMeasurable_ouMeasure_of_continuousOn (hgv_cont β hβ))
        fun x hx => (hdom β hβ x hx).2)
    unfold toX2
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [R10.toLpOU_eq_of_memLp hmem_u, R10.toLpOU_eq_of_memLp mU]
      exact MemLp.toLp_congr hmem_u mU ((ae_pos_ouMeasure as).mono fun x hx =>
        congrArg Complex.ofReal (hEq' β hβ x hx).1.symm)
    · dsimp only
      rw [R10.toLpOU_eq_of_memLp hmem_v, R10.toLpOU_eq_of_memLp mV]
      exact MemLp.toLp_congr hmem_v mV ((ae_pos_ouMeasure as).mono fun x hx =>
        congrArg Complex.ofReal (hEq' β hβ x hx).2.symm)
  · obtain ⟨⟨u₁, u₂, cu⟩, v₁, v₂, cv⟩ := h6 β₀ hβ₀_6 ν hν
    obtain ⟨_, _, hm, hL⟩ := Exact.linOp_classical Ds cu cv
    exact ⟨hm, hL⟩

/-- Continuity of `t ↦ Ds.linOp ⟨toX2 as (cutVu t) (cutVv t), _⟩` on `Ioo s₀ S` under bare `ChartCtx`,
for any fixed base parameter `βs > βstar`. -/
theorem linOp_cutV_continuousOn {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ βstar : ℝ, 1 < βstar ∧ ∀ {R : ℝ} {χ : ℝ → ℝ}, IsPhysCutoff R χ →
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ S : ℝ},
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S → (∀ t ∈ Icc s₀ S, βstar < y.β t) →
        ∀ (βs : ℝ), βstar < βs → ∀ (Ds : ProfileCoupledData ν βs (refA ν βs)),
          let as := refA ν βs
          ContinuousOn (fun t =>
            toX2 as (linOpPtU ν βs ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T))
              (linOpPtV ν βs ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T))) (Ioo s₀ S) ∧
          ∀ t ∈ Ioo s₀ S,
            ∃ hm : toX2 as ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) ∈
                (ouDomain Ds.ha).prod (ouDomain Ds.ha),
              Ds.linOp ⟨toX2 as ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T), hm⟩ =
                toX2 as (linOpPtU ν βs ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T))
                  (linOpPtV ν βs ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T)) := by
  have hν0 : 0 < ν := by linarith [hν.1]
  have hνi2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith [hν.1]
  obtain ⟨β₁, hβ₁, h1⟩ := cut_space_cont_of_chartCtx hν hρ
  obtain ⟨β₂, h2⟩ := Exact.cut_classical
  obtain ⟨β₃, h3⟩ := Exact.prof_env hν
  obtain ⟨β₄, hf_j, -, hw_j, -⟩ := profile_joint hν
  let βstar : ℝ := max (max β₁ β₂) (max β₃ β₄)
  have hgt1 : 1 < βstar := lt_of_lt_of_le hβ₁ ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨βstar, hgt1, fun {R χ} hχ {F₀ T₀ τmax F T y s₀ S} hctx Hβ βs hβs Ds => ?_⟩
  let as := refA ν βs
  have H1 : ∀ t ∈ Icc s₀ S, β₁ < y.β t := fun t ht =>
    ((le_max_left _ _).trans (le_max_left _ _)).trans_lt (Hβ t ht)
  obtain ⟨⟨cVu0, cVu1, cVu2⟩, ⟨cVv0, cVv1, cVv2⟩, hsupp⟩ := h1 hχ hctx H1
  have hβs_3 : β₃ < βs := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hβs
  have hβs_4 : β₄ < βs := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hβs
  obtain ⟨Cs, hCs1, hps_ev⟩ := h3 βs hβs_3
  obtain ⟨has_bd, hμs_bd, hps⟩ := hps_ev.self_of_nhds
  have cEs : ContinuousOn (profEvalE ν βs) (Ici 0) :=
    (Real.continuous_exp.comp_continuousOn
      (hw_j.1.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hβs_4, hx⟩)).congr fun _ _ => rfl
  have cFs : ContinuousOn (Dyn.profF ν βs) (Ici 0) :=
    (hf_j.1.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hβs_4, hx⟩).congr fun _ _ => rfl
  constructor
  · intro t₀ ht₀
    obtain ⟨X₀, hX₀_ev⟩ := hsupp t₀ ht₀
    obtain ⟨δ, hδ, hδ_ev⟩ := Metric.eventually_nhds_iff_ball.mp
      ((Filter.eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ht₀)).and hX₀_ev)
    let δ' := δ / 2
    have hδ' : 0 < δ' := half_pos hδ
    have hsub_ball : Icc (t₀ - δ') (t₀ + δ') ⊆ ball t₀ δ := fun t ht => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp only [δ'] at ht; constructor <;> linarith only [ht.1, ht.2, hδ]
    have hsub_Ioo : Icc (t₀ - δ') (t₀ + δ') ⊆ Ioo s₀ S := fun t ht => (hδ_ev t (hsub_ball ht)).1
    let X1 : ℝ := max X₀ 1
    have hK : IsCompact (Icc (t₀ - δ') (t₀ + δ') ×ˢ Icc (0 : ℝ) X1) := isCompact_Icc.prod isCompact_Icc
    have hKs : Icc (t₀ - δ') (t₀ + δ') ×ˢ Icc (0 : ℝ) X1 ⊆ Ioo s₀ S ×ˢ Ici 0 :=
      prod_mono hsub_Ioo fun _ hx => hx.1
    obtain ⟨Mu0, hMu0⟩ := hK.exists_bound_of_continuousOn (cVu0.mono hKs)
    obtain ⟨Mu1, hMu1⟩ := hK.exists_bound_of_continuousOn (cVu1.mono hKs)
    obtain ⟨Mu2, hMu2⟩ := hK.exists_bound_of_continuousOn (cVu2.mono hKs)
    obtain ⟨Mv0, hMv0⟩ := hK.exists_bound_of_continuousOn (cVv0.mono hKs)
    obtain ⟨Mv1, hMv1⟩ := hK.exists_bound_of_continuousOn (cVv1.mono hKs)
    obtain ⟨Mv2, hMv2⟩ := hK.exists_bound_of_continuousOn (cVv2.mono hKs)
    obtain ⟨M, hM_def⟩ : ∃ x : ℝ, x = max (max (max Mu0 Mu1) (max Mu2 Mv0)) (max (max Mv1 Mv2) 1) := ⟨_, rfl⟩
    have hM0 : 0 ≤ M := by rw [hM_def]; exact le_trans zero_le_one ((le_max_right _ _).trans (le_max_right _ _))
    have hV_bd : ∀ t ∈ ball t₀ δ', ∀ x ≥ 0,
        |(y.state t).cutVu ν ρ χ F x| ≤ M ∧ |deriv ((y.state t).cutVu ν ρ χ F) x| ≤ M ∧
        |deriv (deriv ((y.state t).cutVu ν ρ χ F)) x| ≤ M ∧
        |(y.state t).cutVv ν ρ χ T x| ≤ M ∧ |deriv ((y.state t).cutVv ν ρ χ T) x| ≤ M ∧
        |deriv (deriv ((y.state t).cutVv ν ρ χ T)) x| ≤ M := by
      intro t ht x hx
      have ht_cc : t ∈ Icc (t₀ - δ') (t₀ + δ') := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; exact ⟨by linarith, by linarith⟩
      by_cases hx1 : x ≤ X1
      · have hp : (t, x) ∈ Icc (t₀ - δ') (t₀ + δ') ×ˢ Icc (0 : ℝ) X1 := ⟨ht_cc, hx, hx1⟩
        have a0 := hMu0 (t, x) hp; have a1 := hMu1 (t, x) hp; have a2 := hMu2 (t, x) hp
        have b0 := hMv0 (t, x) hp; have b1 := hMv1 (t, x) hp; have b2 := hMv2 (t, x) hp
        rw [Real.norm_eq_abs] at a0 a1 a2 b0 b1 b2
        rw [hM_def]
        exact ⟨a0.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
          a1.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
          a2.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))),
          b0.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))),
          b1.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))),
          b2.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))⟩
      · have hgtX : X₀ < x := lt_of_le_of_lt (le_max_left _ _) (not_le.mp hx1)
        obtain ⟨⟨z0, z1, z2⟩, ⟨w0, w1, w2⟩⟩ := (hδ_ev t (hsub_ball ht_cc)).2 x hgtX
        rw [z0, z1, z2, w0, w1, w2, abs_zero]
        exact ⟨hM0, hM0, hM0, hM0, hM0, hM0⟩
    let lu : ℝ → ℝ → ℝ := fun t x => linOpPtU ν βs ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x
    let lv : ℝ → ℝ → ℝ := fun t x => linOpPtV ν βs ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x
    have hlu_c : ∀ t ∈ ball t₀ δ', ContinuousOn (lu t) (Ici 0) := fun t ht => by
      have ht_oo : t ∈ Ioo s₀ S := (hδ_ev t (Metric.ball_subset_ball (by dsimp only [δ']; linarith only [hδ] : δ' ≤ δ) ht)).1
      have hpair : ContinuousOn (fun x : ℝ => (t, x)) (Ici 0) := continuousOn_const.prodMk continuousOn_id
      have hm_pair : MapsTo (fun x : ℝ => (t, x)) (Ici 0) (Ioo s₀ S ×ˢ Ici 0) := fun _ hx => ⟨ht_oo, hx⟩
      have u0 : ContinuousOn (fun x => (y.state t).cutVu ν ρ χ F x) (Ici 0) :=
        (cVu0.comp hpair hm_pair).congr fun _ _ => rfl
      have u1 : ContinuousOn (fun x => deriv ((y.state t).cutVu ν ρ χ F) x) (Ici 0) :=
        (cVu1.comp hpair hm_pair).congr fun _ _ => rfl
      have u2 : ContinuousOn (fun x => deriv (deriv ((y.state t).cutVu ν ρ χ F)) x) (Ici 0) :=
        (cVu2.comp hpair hm_pair).congr fun _ _ => rfl
      have v0 : ContinuousOn (fun x => (y.state t).cutVv ν ρ χ T x) (Ici 0) :=
        (cVv0.comp hpair hm_pair).congr fun _ _ => rfl
      unfold lu linOpPtU
      exact (((continuousOn_const (c := ν)).mul u2).sub
        (((continuousOn_const (c := refA ν βs)).mul continuousOn_id).mul u1)).add
        ((continuousOn_const (c := refMu ν βs)).mul u0) |>.sub (cEs.mul (u0.add (cFs.mul v0)))
    have hlv_c : ∀ t ∈ ball t₀ δ', ContinuousOn (lv t) (Ici 0) := fun t ht => by
      have ht_oo : t ∈ Ioo s₀ S := (hδ_ev t (Metric.ball_subset_ball (by dsimp only [δ']; linarith only [hδ] : δ' ≤ δ) ht)).1
      have hpair : ContinuousOn (fun x : ℝ => (t, x)) (Ici 0) := continuousOn_const.prodMk continuousOn_id
      have hm_pair : MapsTo (fun x : ℝ => (t, x)) (Ici 0) (Ioo s₀ S ×ˢ Ici 0) := fun _ hx => ⟨ht_oo, hx⟩
      have u0 : ContinuousOn (fun x => (y.state t).cutVu ν ρ χ F x) (Ici 0) :=
        (cVu0.comp hpair hm_pair).congr fun _ _ => rfl
      have v0 : ContinuousOn (fun x => (y.state t).cutVv ν ρ χ T x) (Ici 0) :=
        (cVv0.comp hpair hm_pair).congr fun _ _ => rfl
      have v1 : ContinuousOn (fun x => deriv ((y.state t).cutVv ν ρ χ T) x) (Ici 0) :=
        (cVv1.comp hpair hm_pair).congr fun _ _ => rfl
      have v2 : ContinuousOn (fun x => deriv (deriv ((y.state t).cutVv ν ρ χ T)) x) (Ici 0) :=
        (cVv2.comp hpair hm_pair).congr fun _ _ => rfl
      unfold lv linOpPtV
      exact (v2.sub (((continuousOn_const (c := refA ν βs)).mul continuousOn_id).mul v1)).add
        (((continuousOn_const (c := ν⁻¹)).mul cEs).mul (u0.add (cFs.mul v0)))
    obtain ⟨Cdom, hCdom_def⟩ : ∃ x : ℝ, x = 20 * (Cs ^ 2 + 1) * M := ⟨_, rfl⟩
    have hdom : ∀ t ∈ ball t₀ δ', ∀ x > 0, |lu t x| ≤ Cdom * (1 + x) ^ 2 ∧ |lv t x| ≤ Cdom * (1 + x) ^ 2 := by
      intro t ht x hx
      obtain ⟨u0, u1, u2, v0, v1, v2⟩ := hV_bd t ht x hx.le
      obtain ⟨hfs, -, -, hEs⟩ := hps x hx.le
      have hEs0 : |profEvalE ν βs x| ≤ Cs := by unfold profEvalE; rw [abs_of_pos (Real.exp_pos _)]; exact hEs
      have hCs0 : 0 ≤ Cs := by linarith only [hCs1]
      have h1x : 1 ≤ (1 + x) ^ 2 := by nlinarith only [hx]
      have hx_le : x ≤ (1 + x) ^ 2 := by nlinarith only [hx]
      have hCs_sq : Cs ≤ Cs ^ 2 := by nlinarith only [hCs1]
      have huv : |((y.state t).cutVu ν ρ χ F x) + Dyn.profF ν βs x * (y.state t).cutVv ν ρ χ T x| ≤
          (1 + Cs) * M * (1 + x) ^ 2 := by
        have t1 := abs_add_le ((y.state t).cutVu ν ρ χ F x) (Dyn.profF ν βs x * (y.state t).cutVv ν ρ χ T x)
        have t2 : |Dyn.profF ν βs x * (y.state t).cutVv ν ρ χ T x| ≤ Cs * M * (1 + x) ^ 2 := by
          rw [abs_mul]; exact (mul_le_mul hfs v0 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
        have t3 : |(y.state t).cutVu ν ρ χ F x| ≤ M * (1 + x) ^ 2 :=
          u0.trans (le_mul_of_one_le_right hM0 h1x)
        linarith only [t1, t2, t3]
      have hM1x : 0 ≤ M * (1 + x) ^ 2 := mul_nonneg hM0 (sq_nonneg (1 + x))
      have hEuv : |profEvalE ν βs x * (((y.state t).cutVu ν ρ χ F x) +
          Dyn.profF ν βs x * (y.state t).cutVv ν ρ χ T x)| ≤ 2 * Cs ^ 2 * M * (1 + x) ^ 2 := by
        rw [abs_mul]
        calc _ ≤ Cs * ((1 + Cs) * M * (1 + x) ^ 2) := mul_le_mul hEs0 huv (abs_nonneg _) hCs0
          _ = (Cs + Cs ^ 2) * (M * (1 + x) ^ 2) := by ring
          _ ≤ (2 * Cs ^ 2) * (M * (1 + x) ^ 2) := mul_le_mul_of_nonneg_right (by linarith only [hCs_sq]) hM1x
          _ = 2 * Cs ^ 2 * M * (1 + x) ^ 2 := by ring
      have hBase : 0 ≤ (Cs ^ 2 + 1) * M * (1 + x) ^ 2 := by positivity
      have hCs2M : Cs ^ 2 * M * (1 + x) ^ 2 ≤ (Cs ^ 2 + 1) * M * (1 + x) ^ 2 := by linarith only [hM1x]
      have hC1 : Cs * M * (1 + x) ^ 2 ≤ (Cs ^ 2 + 1) * M * (1 + x) ^ 2 := by
        have : Cs * (M * (1 + x) ^ 2) ≤ Cs ^ 2 * (M * (1 + x) ^ 2) := mul_le_mul_of_nonneg_right hCs_sq hM1x
        linarith only [this, hM1x]
      have hMsq : M * (1 + x) ^ 2 ≤ (Cs ^ 2 + 1) * M * (1 + x) ^ 2 := by
        have : 0 ≤ Cs ^ 2 * (M * (1 + x) ^ 2) := mul_nonneg (sq_nonneg Cs) hM1x
        linarith only [this]
      constructor
      · dsimp only [lu]; unfold linOpPtU
        have t1 := abs_sub (ν * deriv (deriv ((y.state t).cutVu ν ρ χ F)) x -
          refA ν βs * x * deriv ((y.state t).cutVu ν ρ χ F) x +
          refMu ν βs * (y.state t).cutVu ν ρ χ F x)
          (profEvalE ν βs x * ((y.state t).cutVu ν ρ χ F x + Dyn.profF ν βs x * (y.state t).cutVv ν ρ χ T x))
        have t2 := abs_add_le (ν * deriv (deriv ((y.state t).cutVu ν ρ χ F)) x -
          refA ν βs * x * deriv ((y.state t).cutVu ν ρ χ F) x) (refMu ν βs * (y.state t).cutVu ν ρ χ F x)
        have t3 := abs_sub (ν * deriv (deriv ((y.state t).cutVu ν ρ χ F)) x)
          (refA ν βs * x * deriv ((y.state t).cutVu ν ρ χ F) x)
        have b1 : |ν * deriv (deriv ((y.state t).cutVu ν ρ χ F)) x| ≤ M * (1 + x) ^ 2 := by
          rw [abs_mul, abs_of_pos hν0]
          exact ((mul_le_mul hν.2 u2 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])).trans
            (le_mul_of_one_le_right hM0 h1x)
        have b2 : |refA ν βs * x * deriv ((y.state t).cutVu ν ρ χ F) x| ≤ Cs * M * (1 + x) ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos hx]
          calc |refA ν βs| * x * |deriv ((y.state t).cutVu ν ρ χ F) x|
              ≤ Cs * (1 + x) ^ 2 * M := mul_le_mul (mul_le_mul has_bd hx_le hx.le hCs0) u1 (abs_nonneg _) (by positivity)
            _ = Cs * M * (1 + x) ^ 2 := by ring
        have b3 : |refMu ν βs * (y.state t).cutVu ν ρ χ F x| ≤ Cs * M * (1 + x) ^ 2 := by
          rw [abs_mul]
          exact (mul_le_mul hμs_bd u0 (abs_nonneg _) hCs0).trans (le_mul_of_one_le_right (by positivity) h1x)
        rw [hCdom_def]
        linarith only [t1, t2, t3, b1, b2, b3, hEuv, hC1, hMsq, hCs2M, hBase]
      · dsimp only [lv]; unfold linOpPtV
        have t1 := abs_add_le (deriv (deriv ((y.state t).cutVv ν ρ χ T)) x -
          refA ν βs * x * deriv ((y.state t).cutVv ν ρ χ T) x)
          (ν⁻¹ * profEvalE ν βs x * ((y.state t).cutVu ν ρ χ F x + Dyn.profF ν βs x * (y.state t).cutVv ν ρ χ T x))
        have t2 := abs_sub (deriv (deriv ((y.state t).cutVv ν ρ χ T)) x)
          (refA ν βs * x * deriv ((y.state t).cutVv ν ρ χ T) x)
        have b1 : |deriv (deriv ((y.state t).cutVv ν ρ χ T)) x| ≤ M * (1 + x) ^ 2 :=
          v2.trans (le_mul_of_one_le_right hM0 h1x)
        have b2 : |refA ν βs * x * deriv ((y.state t).cutVv ν ρ χ T) x| ≤ Cs * M * (1 + x) ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos hx]
          calc |refA ν βs| * x * |deriv ((y.state t).cutVv ν ρ χ T) x|
              ≤ Cs * (1 + x) ^ 2 * M := mul_le_mul (mul_le_mul has_bd hx_le hx.le hCs0) v1 (abs_nonneg _) (by positivity)
            _ = Cs * M * (1 + x) ^ 2 := by ring
        have b3 : |ν⁻¹ * profEvalE ν βs x * ((y.state t).cutVu ν ρ χ F x +
            Dyn.profF ν βs x * (y.state t).cutVv ν ρ χ T x)| ≤ 4 * Cs ^ 2 * M * (1 + x) ^ 2 := by
          rw [mul_assoc, abs_mul, abs_of_pos (inv_pos.mpr hν0)]
          exact (mul_le_mul hνi2 hEuv (abs_nonneg _) two_pos.le).trans (le_of_eq (by ring))
        rw [hCdom_def]
        linarith only [t1, t2, b1, b2, b3, hC1, hMsq, hCs2M, hBase]
    have hpt : ∀ x > 0, ContinuousWithinAt (fun t => lu t x) (ball t₀ δ') t₀ ∧
        ContinuousWithinAt (fun t => lv t x) (ball t₀ δ') t₀ := fun x hx => by
      have hpair_t : ContinuousOn (fun t : ℝ => (t, x)) (Ioo s₀ S) := continuousOn_id.prodMk continuousOn_const
      have hmaps : MapsTo (fun t => (t, x)) (Ioo s₀ S) (Ioo s₀ S ×ˢ Ici 0) := fun t ht => ⟨ht, hx.le⟩
      have hu0 : ContinuousAt (fun t => (y.state t).cutVu ν ρ χ F x) t₀ :=
        ((cVu0.comp hpair_t hmaps).congr fun _ _ => rfl).continuousAt (isOpen_Ioo.mem_nhds ht₀)
      have hu1 : ContinuousAt (fun t => deriv ((y.state t).cutVu ν ρ χ F) x) t₀ :=
        ((cVu1.comp hpair_t hmaps).congr fun _ _ => rfl).continuousAt (isOpen_Ioo.mem_nhds ht₀)
      have hu2 : ContinuousAt (fun t => deriv (deriv ((y.state t).cutVu ν ρ χ F)) x) t₀ :=
        ((cVu2.comp hpair_t hmaps).congr fun _ _ => rfl).continuousAt (isOpen_Ioo.mem_nhds ht₀)
      have hv0 : ContinuousAt (fun t => (y.state t).cutVv ν ρ χ T x) t₀ :=
        ((cVv0.comp hpair_t hmaps).congr fun _ _ => rfl).continuousAt (isOpen_Ioo.mem_nhds ht₀)
      have hv1 : ContinuousAt (fun t => deriv ((y.state t).cutVv ν ρ χ T) x) t₀ :=
        ((cVv1.comp hpair_t hmaps).congr fun _ _ => rfl).continuousAt (isOpen_Ioo.mem_nhds ht₀)
      have hv2 : ContinuousAt (fun t => deriv (deriv ((y.state t).cutVv ν ρ χ T)) x) t₀ :=
        ((cVv2.comp hpair_t hmaps).congr fun _ _ => rfl).continuousAt (isOpen_Ioo.mem_nhds ht₀)
      exact ⟨(((((continuousAt_const.mul hu2).sub (continuousAt_const.mul hu1)).add
          (continuousAt_const.mul hu0)).sub (continuousAt_const.mul (hu0.add (continuousAt_const.mul hv0))))).continuousWithinAt,
        ((hv2.sub (continuousAt_const.mul hv1)).add
          (continuousAt_const.mul (hu0.add (continuousAt_const.mul hv0)))).continuousWithinAt⟩
    have hcu := (continuousWithinAt_toLpOU_of_dominated Ds.ha (mem_ball_self hδ') hlu_c
      (fun t ht x hx => (hdom t ht x hx).1) (fun x hx => (hpt x hx).1)).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self hδ'))
    have hcv := (continuousWithinAt_toLpOU_of_dominated Ds.ha (mem_ball_self hδ') hlv_c
      (fun t ht x hx => (hdom t ht x hx).2) (fun x hx => (hpt x hx).2)).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self hδ'))
    exact (hcu.prodMk hcv).continuousWithinAt
  · intro t ht
    have h2_t : β₂ ≤ y.β t := le_trans ((le_max_right _ _).trans (le_max_left _ _)) (Hβ t (Ioo_subset_Icc_self ht)).le
    obtain ⟨cu, cv⟩ := h2 ν hν hχ (chartCtx_to_cold hctx) t ht h2_t
    obtain ⟨_, _, hm, hL⟩ := Exact.linOp_classical Ds cu cv
    exact ⟨hm, hL⟩

end OpHelpers

/-! ### Section 2: Continuity of `remR`, `filtW`, and `derivWithin y.k` on `Icc s₀ S` (reused in D1 & D2) -/

section ClosedIntervalCont

/-- Under bare `ChartCtx` + `ExactGaugeH3`, `toX2 b (remRu t) (remRv t)`, `toX2 b (filtWu t) (filtWv t)`,
and `derivWithin y.k (Icc s₀ S)` are ALL `ContinuousOn (Icc s₀ S)` for every `b > 0`. -/
theorem remR_filtW_dk_continuousOn_Icc_gen {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (PF : ProfileFamily ν wPin βmin) (lamFn : ModeIdx → ℝ → ℝ)
    (hNamed : IsNamed PF lamFn) (G : SmoothModes PF lamFn)
    {ρ : ℕ} (hρ : 2 ≤ ρ) {R : ℝ} {χ : ℝ → ℝ} (_hR : 0 < R) (hχ : IsPhysCutoff R χ)
    (β_mQ : ℝ) (hβ_mQ_ge : max βmin G.βs ≤ β_mQ)
    (hmodeQ : ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → (∀ t ∈ Icc s₀ s₁, β_mQ < y.β t) →
      ∀ i : ModeIdx, ContinuousOn (fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht i else 0)
        (Icc s₀ s₁))
    (β_phi : ℝ) (_hβ_phi_ge : max βmin G.βs ≤ β_phi)
    (hphiC1 : ∀ (b : ℝ), 0 < b → ∀ (i : ModeIdx) (β : ℝ), β_phi < β →
      ContinuousAt (fun t => if ht : βmin ≤ t then colIn (PF.five t ht) i b else 0) β) :
    ∃ βstar : ℝ, max βmin G.βs ≤ βstar ∧ 1 < βstar ∧
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ S : ℝ},
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S → (∀ t ∈ Icc s₀ S, βstar < y.β t) →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        (∀ b : ℝ, 0 < b →
          (∀ t ∈ Icc s₀ S, ∀ ht : βmin ≤ y.β t,
            (MemLp (fun x => (((y.state t).remRu PF ρ χ F T ht x : ℝ) : ℂ)) 2 (ouMeasure b) ∧
             MemLp (fun x => (((y.state t).remRv PF ρ χ F T ht x : ℝ) : ℂ)) 2 (ouMeasure b)) ∧
            (MemLp (fun x => (((y.state t).filtWu PF ρ χ F T ht x : ℝ) : ℂ)) 2 (ouMeasure b) ∧
             MemLp (fun x => (((y.state t).filtWv PF ρ χ F T ht x : ℝ) : ℂ)) 2 (ouMeasure b)) ∧
            toX2 b ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) =
              toX2 b ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) -
                (((y.state t).modeQ PF ρ χ F T ht .weak : ℝ) : ℂ) • colIn (PF.five (y.β t) ht) .weak b -
                (((y.state t).modeQ PF ρ χ F T ht .amp : ℝ) : ℂ) • colIn (PF.five (y.β t) ht) .amp b ∧
            toX2 b ((y.state t).filtWu PF ρ χ F T ht) ((y.state t).filtWv PF ρ χ F T ht) =
              toX2 b ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) -
                ((y.k t : ℝ) : ℂ) • refColAt ν (y.β t) b) ∧
          ContinuousOn (fun t => if ht : βmin ≤ y.β t then
            toX2 b ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) else 0) (Icc s₀ S) ∧
          ContinuousOn (fun t => if ht : βmin ≤ y.β t then
            toX2 b ((y.state t).filtWu PF ρ χ F T ht) ((y.state t).filtWv PF ρ χ F T ht) else 0) (Icc s₀ S)) ∧
        ContinuousOn (fun t => derivWithin y.k (Icc s₀ S) t) (Icc s₀ S) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β₁, hβ₁, h1⟩ := aug_continuousOn_Icc hνI hρ
  obtain ⟨β₂, hcl⟩ := hNamed.columns_classical
  obtain ⟨_, β₃, -, -, -, -, h3⟩ := scaling_column_C1 hνI
  obtain ⟨β₄, h4⟩ := refFa_memLp hνI
  obtain ⟨β₅, h5⟩ := Reg.pinH_C1 hνI PF.hwPin
  obtain ⟨β₆, -, -, hP_cd, -, -, -⟩ := scalars_C1 hνI
  let βstar : ℝ := max (max (max β_mQ β_phi) (max β₁ β₂)) (max (max β₃ β₄) (max β₅ β₆))
  have hge : max βmin G.βs ≤ βstar :=
    hβ_mQ_ge.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hgt1 : 1 < βstar :=
    lt_of_lt_of_le hβ₁ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  refine ⟨βstar, hge, hgt1, fun {F₀ T₀ τmax F T y s₀ S} hctx Hβ hH3 => ?_⟩
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht =>
    ((le_max_left _ _).trans hge).trans (Hβ t ht).le
  have H_mQ : ∀ t ∈ Icc s₀ S, β_mQ < y.β t := fun t ht =>
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans_lt (Hβ t ht)
  have H_phi : ∀ t ∈ Icc s₀ S, β_phi < y.β t := fun t ht =>
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans_lt (Hβ t ht)
  have H1 : ∀ t ∈ Icc s₀ S, β₁ < y.β t := fun t ht =>
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans_lt (Hβ t ht)
  have H2 : ∀ t ∈ Icc s₀ S, β₂ ≤ y.β t := fun t ht =>
    le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) (Hβ t ht).le
  have H3 : ∀ t ∈ Icc s₀ S, β₃ < y.β t := fun t ht =>
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans_lt (Hβ t ht)
  have H4 : ∀ t ∈ Icc s₀ S, β₄ < y.β t := fun t ht =>
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans_lt (Hβ t ht)
  have H5 : ∀ t ∈ Icc s₀ S, β₅ < y.β t := fun t ht =>
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt (Hβ t ht)
  have H6 : ∀ t ∈ Icc s₀ S, β₆ < y.β t := fun t ht =>
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt (Hβ t ht)
  have hq_c : ∀ i : ModeIdx, ContinuousOn (fun t => if ht : βmin ≤ y.β t then
      (y.state t).modeQ PF ρ χ F T ht i else 0) (Icc s₀ S) := hmodeQ hctx H_mQ
  have hmain : ∀ b : ℝ, 0 < b →
      (∀ t ∈ Icc s₀ S, ∀ ht : βmin ≤ y.β t,
        (MemLp (fun x => (((y.state t).remRu PF ρ χ F T ht x : ℝ) : ℂ)) 2 (ouMeasure b) ∧
         MemLp (fun x => (((y.state t).remRv PF ρ χ F T ht x : ℝ) : ℂ)) 2 (ouMeasure b)) ∧
        (MemLp (fun x => (((y.state t).filtWu PF ρ χ F T ht x : ℝ) : ℂ)) 2 (ouMeasure b) ∧
         MemLp (fun x => (((y.state t).filtWv PF ρ χ F T ht x : ℝ) : ℂ)) 2 (ouMeasure b)) ∧
        toX2 b ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) =
          toX2 b ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) -
            (((y.state t).modeQ PF ρ χ F T ht .weak : ℝ) : ℂ) • colIn (PF.five (y.β t) ht) .weak b -
            (((y.state t).modeQ PF ρ χ F T ht .amp : ℝ) : ℂ) • colIn (PF.five (y.β t) ht) .amp b ∧
        toX2 b ((y.state t).filtWu PF ρ χ F T ht) ((y.state t).filtWv PF ρ χ F T ht) =
          toX2 b ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) -
            ((y.k t : ℝ) : ℂ) • refColAt ν (y.β t) b) ∧
      ContinuousOn (fun t => if ht : βmin ≤ y.β t then
        toX2 b ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) else 0) (Icc s₀ S) ∧
      ContinuousOn (fun t => if ht : βmin ≤ y.β t then
        toX2 b ((y.state t).filtWu PF ρ χ F T ht) ((y.state t).filtWv PF ρ χ F T ht) else 0) (Icc s₀ S) := by
    intro b hb
    obtain ⟨hU_mem, hU_cont⟩ := h1 hχ hctx H1 b hb
    have hpt : ∀ t ∈ Icc s₀ S, ∀ ht : βmin ≤ y.β t,
        (MemLp (fun x => (((y.state t).remRu PF ρ χ F T ht x : ℝ) : ℂ)) 2 (ouMeasure b) ∧
         MemLp (fun x => (((y.state t).remRv PF ρ χ F T ht x : ℝ) : ℂ)) 2 (ouMeasure b)) ∧
        (MemLp (fun x => (((y.state t).filtWu PF ρ χ F T ht x : ℝ) : ℂ)) 2 (ouMeasure b) ∧
         MemLp (fun x => (((y.state t).filtWv PF ρ χ F T ht x : ℝ) : ℂ)) 2 (ouMeasure b)) ∧
        toX2 b ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) =
          toX2 b ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) -
            (((y.state t).modeQ PF ρ χ F T ht .weak : ℝ) : ℂ) • colIn (PF.five (y.β t) ht) .weak b -
            (((y.state t).modeQ PF ρ χ F T ht .amp : ℝ) : ℂ) • colIn (PF.five (y.β t) ht) .amp b ∧
        toX2 b ((y.state t).filtWu PF ρ χ F T ht) ((y.state t).filtWv PF ρ χ F T ht) =
          toX2 b ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) -
            ((y.k t : ℝ) : ℂ) • refColAt ν (y.β t) b := by
      intro t ht htm
      obtain ⟨mUu, mUv⟩ := hU_mem t ht
      obtain ⟨cw1, cw2⟩ := hcl (y.β t) htm (H2 t ht) .weak
      obtain ⟨ca1, ca2⟩ := hcl (y.β t) htm (H2 t ht) .amp
      have mφw1 : MemLp (fun x => ((PF.five (y.β t) htm).phiU .weak x : ℂ)) 2 (ouMeasure b) :=
        memLp_complex (cw1.memLp0 hb)
      have mφw2 : MemLp (fun x => ((PF.five (y.β t) htm).phiV .weak x : ℂ)) 2 (ouMeasure b) :=
        memLp_complex (cw2.memLp0 hb)
      have mφa1 : MemLp (fun x => ((PF.five (y.β t) htm).phiU .amp x : ℂ)) 2 (ouMeasure b) :=
        memLp_complex (ca1.memLp0 hb)
      have mφa2 : MemLp (fun x => ((PF.five (y.β t) htm).phiV .amp x : ℂ)) 2 (ouMeasure b) :=
        memLp_complex (ca2.memLp0 hb)
      have hFa := h4 (y.β t) (H4 t ht) b hb
      let qw := (y.state t).modeQ PF ρ χ F T htm .weak
      let qa := (y.state t).modeQ PF ρ χ F T htm .amp
      have hR1 : (fun x => (((y.state t).remRu PF ρ χ F T htm x : ℝ) : ℂ)) =
          fun x => ((((y.state t).augUu ν ρ χ F x + (-qw) * (PF.five (y.β t) htm).phiU .weak x) +
            (-qa) * (PF.five (y.β t) htm).phiU .amp x : ℝ) : ℂ) := by
        funext x; unfold ChartState.remRu; dsimp only [ChartTraj.state, qw, qa]; push_cast; ring
      have hR2 : (fun x => (((y.state t).remRv PF ρ χ F T htm x : ℝ) : ℂ)) =
          fun x => ((((y.state t).augUv ν ρ χ T x + (-qw) * (PF.five (y.β t) htm).phiV .weak x) +
            (-qa) * (PF.five (y.β t) htm).phiV .amp x : ℝ) : ℂ) := by
        funext x; unfold ChartState.remRv; dsimp only [ChartTraj.state, qw, qa]; push_cast; ring
      have m1u := memLp_add_mul (-qw) mUu mφw1
      have m1v := memLp_add_mul (-qw) mUv mφw2
      have mRu : MemLp (fun x => (((y.state t).remRu PF ρ χ F T htm x : ℝ) : ℂ)) 2 (ouMeasure b) := by
        rw [hR1]; exact memLp_add_mul (-qa) m1u mφa1
      have mRv : MemLp (fun x => (((y.state t).remRv PF ρ χ F T htm x : ℝ) : ℂ)) 2 (ouMeasure b) := by
        rw [hR2]; exact memLp_add_mul (-qa) m1v mφa2
      have hW1 : (fun x => (((y.state t).filtWu PF ρ χ F T htm x : ℝ) : ℂ)) =
          fun x => (((y.state t).remRu PF ρ χ F T htm x + (-y.k t) * refFaU ν (y.β t) x : ℝ) : ℂ) := by
        funext x; unfold ChartState.filtWu; dsimp only [ChartTraj.state]; push_cast; ring
      have hW2 : (fun x => (((y.state t).filtWv PF ρ χ F T htm x : ℝ) : ℂ)) =
          fun x => (((y.state t).remRv PF ρ χ F T htm x + (-y.k t) * refFaV ν (y.β t) x : ℝ) : ℂ) := by
        funext x; unfold ChartState.filtWv; dsimp only [ChartTraj.state]; push_cast; ring
      have mWu : MemLp (fun x => (((y.state t).filtWu PF ρ χ F T htm x : ℝ) : ℂ)) 2 (ouMeasure b) := by
        rw [hW1]; exact memLp_add_mul (-y.k t) mRu hFa.1
      have mWv : MemLp (fun x => (((y.state t).filtWv PF ρ χ F T htm x : ℝ) : ℂ)) 2 (ouMeasure b) := by
        rw [hW2]; exact memLp_add_mul (-y.k t) mRv hFa.2.1
      have eR : toX2 b ((y.state t).remRu PF ρ χ F T htm) ((y.state t).remRv PF ρ χ F T htm) =
          toX2 b ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) -
            (qw : ℂ) • colIn (PF.five (y.β t) htm) .weak b -
            (qa : ℂ) • colIn (PF.five (y.β t) htm) .amp b := by
        have e1 := toX2_add_smul (-qw) mUu mUv mφw1 mφw2
        have e2 := toX2_add_smul (-qa) m1u m1v mφa1 mφa2
        have e0 : toX2 b ((y.state t).remRu PF ρ χ F T htm) ((y.state t).remRv PF ρ χ F T htm) =
            toX2 b (fun x => ((y.state t).augUu ν ρ χ F x + (-qw) * (PF.five (y.β t) htm).phiU .weak x) +
                (-qa) * (PF.five (y.β t) htm).phiU .amp x)
              (fun x => ((y.state t).augUv ν ρ χ T x + (-qw) * (PF.five (y.β t) htm).phiV .weak x) +
                (-qa) * (PF.five (y.β t) htm).phiV .amp x) := by
          unfold toX2; rw [hR1, hR2]
        rw [e0, e2, e1]; simp only [Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg]; rfl
      have eW : toX2 b ((y.state t).filtWu PF ρ χ F T htm) ((y.state t).filtWv PF ρ χ F T htm) =
          toX2 b ((y.state t).remRu PF ρ χ F T htm) ((y.state t).remRv PF ρ χ F T htm) -
            ((y.k t : ℝ) : ℂ) • refColAt ν (y.β t) b := by
        have e1 := toX2_add_smul (-y.k t) mRu mRv hFa.1 hFa.2.1
        have e0 : toX2 b ((y.state t).filtWu PF ρ χ F T htm) ((y.state t).filtWv PF ρ χ F T htm) =
            toX2 b (fun x => (y.state t).remRu PF ρ χ F T htm x + (-y.k t) * refFaU ν (y.β t) x)
              (fun x => (y.state t).remRv PF ρ χ F T htm x + (-y.k t) * refFaV ν (y.β t) x) := by
          unfold toX2; rw [hW1, hW2]
        rw [e0, e1]; simp only [Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg]; rfl
      exact ⟨⟨mRu, mRv⟩, ⟨mWu, mWv⟩, eR, eW⟩
    have cφ : ∀ i : ModeIdx, ContinuousOn (fun t => if ht : βmin ≤ y.β t then colIn (PF.five (y.β t) ht) i b else 0)
        (Icc s₀ S) := fun i t ht =>
      (hphiC1 b hb i (y.β t) (H_phi t ht)).comp_continuousWithinAt (hctx.cont_β t ht)
    have hk_cont : ContinuousOn y.k (Icc s₀ S) := fun t ht =>
      (hH3.2.2.1 t ht (hβ_min t ht)).continuousWithinAt
    have cR : ContinuousOn (fun t => if ht : βmin ≤ y.β t then
        toX2 b ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) else 0) (Icc s₀ S) := by
      have hc1 : ContinuousOn (fun t =>
          toX2 b ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) -
          ((if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .weak else 0 : ℝ) : ℂ) •
            (if ht : βmin ≤ y.β t then colIn (PF.five (y.β t) ht) .weak b else 0) -
          ((if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .amp else 0 : ℝ) : ℂ) •
            (if ht : βmin ≤ y.β t then colIn (PF.five (y.β t) ht) .amp b else 0)) (Icc s₀ S) :=
        (hU_cont.sub ((Complex.continuous_ofReal.comp_continuousOn (hq_c .weak)).smul (cφ .weak))).sub
          ((Complex.continuous_ofReal.comp_continuousOn (hq_c .amp)).smul (cφ .amp))
      refine hc1.congr fun t ht => ?_
      have htm := hβ_min t ht
      dsimp only
      rw [dite_eq_left htm, dite_eq_left htm, dite_eq_left htm, dite_eq_left htm, dite_eq_left htm]
      exact (hpt t ht htm).2.2.1
    have cF : ContinuousOn (fun t => refColAt ν (y.β t) b) (Icc s₀ S) := fun t ht =>
      (h3 b hb (y.β t) (H3 t ht)).1.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
    have cW : ContinuousOn (fun t => if ht : βmin ≤ y.β t then
        toX2 b ((y.state t).filtWu PF ρ χ F T ht) ((y.state t).filtWv PF ρ χ F T ht) else 0) (Icc s₀ S) := by
      have hc2 : ContinuousOn (fun t =>
          (if ht : βmin ≤ y.β t then
            toX2 b ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) else 0) -
          ((y.k t : ℝ) : ℂ) • refColAt ν (y.β t) b) (Icc s₀ S) :=
        cR.sub ((Complex.continuous_ofReal.comp_continuousOn hk_cont).smul cF)
      refine hc2.congr fun t ht => ?_
      have htm := hβ_min t ht
      dsimp only
      rw [dite_eq_left htm, dite_eq_left htm]
      exact (hpt t ht htm).2.2.2
    exact ⟨hpt, cR, cW⟩
  refine ⟨hmain, ?_⟩
  -- `ContinuousOn (derivWithin y.k (Icc s₀ S)) (Icc s₀ S)` via `pinH_toX2_of_memLp` at `b = 1`
  have hk_cont : ContinuousOn y.k (Icc s₀ S) := fun t ht =>
    (hH3.2.2.1 t ht (hβ_min t ht)).continuousWithinAt
  obtain ⟨hpt1, cR1, _⟩ := hmain 1 one_pos
  have cPinH : ContinuousOn (fun t => pinH wPin ν (y.β t) 1) (Icc s₀ S) := fun t ht =>
    ((h5 (y.β t) (H5 t ht)).2 1 one_pos).continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have cPin : ContinuousOn (fun t => (pinH wPin ν (y.β t) 1
      (if ht : βmin ≤ y.β t then
        toX2 1 ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) else 0)).re) (Icc s₀ S) :=
    Complex.continuous_re.comp_continuousOn (cPinH.clm_apply cR1)
  have cP : ContinuousOn (fun t => (y.state t).P ν) (Icc s₀ S) := fun t ht =>
    (hP_cd.continuousOn.continuousAt (Ioi_mem_nhds (H6 t ht))).comp_continuousWithinAt (hctx.cont_β t ht)
  refine (cP.mul (cPin.sub hk_cont)).congr fun t ht => ?_
  have htm := hβ_min t ht
  have hdk := (hH3.2.2.1 t ht htm).derivWithin (uniqueDiffOn_Icc hctx.s₀_lt_s₁ t ht)
  rw [hdk]
  change (y.state t).P ν * (pinFnAt wPin ν (y.β t) ((y.state t).remRu PF ρ χ F T htm) ((y.state t).remRv PF ρ χ F T htm) - y.k t) =
    (y.state t).P ν * ((pinH wPin ν (y.β t) 1
      (if ht : βmin ≤ y.β t then
        toX2 1 ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) else 0)).re - y.k t)
  rw [dite_eq_left htm, pinH_toX2_of_memLp one_pos PF.hwPin (h5 (y.β t) (H5 t ht)).1 (hpt1 t ht htm).1.2,
    Complex.ofReal_re]

/-- Public version of `remR_filtW_dk_continuousOn_Icc` for `Φ : FinalData ν wPin` (reused in D2 Part 2). -/
theorem filtW_and_remR_continuousOn_Icc {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} (hρ : 2 ≤ ρ) {R : ℝ} {χ : ℝ → ℝ} (hR : 0 < R) (hχ : IsPhysCutoff R χ) :
    ∃ βstar : ℝ, max Φ.β₁ Φ.modes.βs ≤ βstar ∧ 1 < βstar ∧
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ S : ℝ},
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S → (∀ t ∈ Icc s₀ S, βstar < y.β t) →
        ExactGaugeH3 Φ.PF ρ χ F T y s₀ S →
        (∀ b : ℝ, 0 < b →
          (∀ t ∈ Icc s₀ S, ∀ ht : Φ.β₁ ≤ y.β t,
            (MemLp (fun x => (((y.state t).remRu Φ.PF ρ χ F T ht x : ℝ) : ℂ)) 2 (ouMeasure b) ∧
             MemLp (fun x => (((y.state t).remRv Φ.PF ρ χ F T ht x : ℝ) : ℂ)) 2 (ouMeasure b)) ∧
            (MemLp (fun x => (((y.state t).filtWu Φ.PF ρ χ F T ht x : ℝ) : ℂ)) 2 (ouMeasure b) ∧
             MemLp (fun x => (((y.state t).filtWv Φ.PF ρ χ F T ht x : ℝ) : ℂ)) 2 (ouMeasure b)) ∧
            toX2 b ((y.state t).remRu Φ.PF ρ χ F T ht) ((y.state t).remRv Φ.PF ρ χ F T ht) =
              toX2 b ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) -
                (((y.state t).modeQ Φ.PF ρ χ F T ht .weak : ℝ) : ℂ) • colIn (Φ.PF.five (y.β t) ht) .weak b -
                (((y.state t).modeQ Φ.PF ρ χ F T ht .amp : ℝ) : ℂ) • colIn (Φ.PF.five (y.β t) ht) .amp b ∧
            toX2 b ((y.state t).filtWu Φ.PF ρ χ F T ht) ((y.state t).filtWv Φ.PF ρ χ F T ht) =
              toX2 b ((y.state t).remRu Φ.PF ρ χ F T ht) ((y.state t).remRv Φ.PF ρ χ F T ht) -
                ((y.k t : ℝ) : ℂ) • refColAt ν (y.β t) b) ∧
          ContinuousOn (fun t => if ht : Φ.β₁ ≤ y.β t then
            toX2 b ((y.state t).remRu Φ.PF ρ χ F T ht) ((y.state t).remRv Φ.PF ρ χ F T ht) else 0) (Icc s₀ S) ∧
          ContinuousOn (fun t => if ht : Φ.β₁ ≤ y.β t then
            toX2 b ((y.state t).filtWu Φ.PF ρ χ F T ht) ((y.state t).filtWv Φ.PF ρ χ F T ht) else 0) (Icc s₀ S)) ∧
        ContinuousOn (fun t => derivWithin y.k (Icc s₀ S) t) (Icc s₀ S) := by
  obtain ⟨β_mQ, hβ_mQ_ge, -, hmQ⟩ := modeQ_C1_of_chartCtx Φ hρ hR hχ
  obtain ⟨β_phi, hβ_phi_ge, -, hphi⟩ := phi_toX2_C1 Φ
  exact remR_filtW_dk_continuousOn_Icc_gen Φ.hν1 Φ.hν2 Φ.PF Φ.lam Φ.isNamed Φ.modes hρ hR hχ
    β_mQ hβ_mQ_ge (fun hctx Hβ i => ((hmQ hctx Hβ).2 i).1)
    β_phi hβ_phi_ge (fun b hb i β hβ => (hphi b hb i β hβ).1.continuousAt)

end ClosedIntervalCont

/-! ### Section 3: Core D1 proof over abstract `PF` (`aug_classical_duhamel_gen`) -/

section DuhamelCore

/-- Helper: integrability of `1 + (t - s₀) ^ (-(1 / 2 : ℝ))` on `Icc s₀ s` when `s₀ < s`. -/
lemma integrableOn_one_add_inv_sqrt {s₀ s : ℝ} (hs : s₀ < s) :
    IntegrableOn (fun t => 1 + (t - s₀) ^ (-(1 / 2 : ℝ))) (Icc s₀ s) := by
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc s₀ s) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have h2 : IntegrableOn (fun t => (t - s₀) ^ (-(1 / 2 : ℝ))) (Icc s₀ s) := by
    have hi : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 (s - s₀) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hi' : IntervalIntegrable (fun t : ℝ => (t - s₀) ^ (-(1 / 2 : ℝ))) volume s₀ s := by
      simpa only [zero_add, sub_add_cancel] using hi.comp_sub_right s₀
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le] at hi'
    exact hi'.congr_set_ae Ioc_ae_eq_Icc.symm
  exact h1.add h2

/-- Helper: `toLpOU b` equality from pointwise equality on `x > 0`. -/
lemma toLpOU_eq_of_ae_pos {b : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure b))
    (hg : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure b))
    (heq : ∀ x > 0, f x = g x) :
    R10.toLpOU b (fun x => (f x : ℂ)) = R10.toLpOU b (fun x => (g x : ℂ)) := by
  rw [R10.toLpOU_eq_of_memLp hf, R10.toLpOU_eq_of_memLp hg]
  exact MemLp.toLp_congr hf hg ((ae_pos_ouMeasure b).mono fun x hx => congrArg Complex.ofReal (heq x hx))

/-- Helper: scalar multiple `((c : ℝ) : ℂ) • toX2 b u v = toX2 b (fun x => c * u x) (fun x => c * v x)`. -/
lemma smul_toX2_real {b : ℝ} (c : ℝ) {u v : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b))
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)) :
    (c : ℂ) • toX2 b u v = toX2 b (fun x => c * u x) (fun x => c * v x) := by
  have hu' : MemLp (fun x => ((c * u x : ℝ) : ℂ)) 2 (ouMeasure b) := by
    simpa only [Complex.ofReal_mul] using hu.const_mul (c : ℂ)
  have hv' : MemLp (fun x => ((c * v x : ℝ) : ℂ)) 2 (ouMeasure b) := by
    simpa only [Complex.ofReal_mul] using hv.const_mul (c : ℂ)
  refine Prod.ext ?_ ?_
  · change (c : ℂ) • R10.toLpOU b (fun x => (u x : ℂ)) = R10.toLpOU b (fun x => ((c * u x : ℝ) : ℂ))
    rw [R10.toLpOU_eq_of_memLp hu, R10.toLpOU_eq_of_memLp hu']
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (c : ℂ) (hu.toLp _), hu.coeFn_toLp, hu'.coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, Complex.ofReal_mul]
  · change (c : ℂ) • R10.toLpOU b (fun x => (v x : ℂ)) = R10.toLpOU b (fun x => ((c * v x : ℝ) : ℂ))
    rw [R10.toLpOU_eq_of_memLp hv, R10.toLpOU_eq_of_memLp hv']
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (c : ℂ) (hv.toLp _), hv.coeFn_toLp, hv'.coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, Complex.ofReal_mul]

/-- Helper: `toX2 b u₁ v₁ + toX2 b u₂ v₂ = toX2 b (u₁ + u₂) (v₁ + v₂)`. -/
lemma add_toX2_real {b : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hu₁ : MemLp (fun x => (u₁ x : ℂ)) 2 (ouMeasure b))
    (hv₁ : MemLp (fun x => (v₁ x : ℂ)) 2 (ouMeasure b))
    (hu₂ : MemLp (fun x => (u₂ x : ℂ)) 2 (ouMeasure b))
    (hv₂ : MemLp (fun x => (v₂ x : ℂ)) 2 (ouMeasure b)) :
    toX2 b u₁ v₁ + toX2 b u₂ v₂ = toX2 b (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) := by
  have h := toX2_add_smul (1 : ℝ) hu₁ hv₁ hu₂ hv₂
  simp only [one_mul, Complex.ofReal_one, one_smul] at h
  exact h.symm

/-- Helper: `toX2 b u₁ v₁ - toX2 b u₂ v₂ = toX2 b (u₁ - u₂) (v₁ - v₂)`. -/
lemma sub_toX2_real {b : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hu₁ : MemLp (fun x => (u₁ x : ℂ)) 2 (ouMeasure b))
    (hv₁ : MemLp (fun x => (v₁ x : ℂ)) 2 (ouMeasure b))
    (hu₂ : MemLp (fun x => (u₂ x : ℂ)) 2 (ouMeasure b))
    (hv₂ : MemLp (fun x => (v₂ x : ℂ)) 2 (ouMeasure b)) :
    toX2 b u₁ v₁ - toX2 b u₂ v₂ = toX2 b (fun x => u₁ x - u₂ x) (fun x => v₁ x - v₂ x) := by
  have h := toX2_add_smul (-1 : ℝ) hu₁ hv₁ hu₂ hv₂
  simp only [neg_one_mul, ← sub_eq_add_neg, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul] at h
  exact h.symm

set_option maxHeartbeats 800000 in
/-- Helper: pointwise `sourceGU_u'/v'` `O(1 + (t - s₀)^{-1/2}) * (1 + x)^4` envelope on `Ioo s₀ s`
under bare `ChartCtx`. -/
theorem sourceGU_envelope_on_Ioo {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ)
    {R : ℝ} {χ : ℝ → ℝ} (hR : 0 < R) (hχ : IsPhysCutoff R χ) :
    ∃ βstar : ℝ, 1 < βstar ∧
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ S : ℝ},
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S → (∀ t ∈ Icc s₀ S, βstar < y.β t) →
        ∀ s ∈ Ioo s₀ S,
          ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo s₀ s, ∀ x ≥ 0,
            |y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x| ≤ C * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 ∧
            |y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x| ≤ C * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 ∧
            |dilOp ((y.state t).cutVu ν ρ χ F) x| ≤ C * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 ∧
            |dilOp ((y.state t).cutVv ν ρ χ T) x| ≤ C * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by
  have hν0 : 0 < ν := by linarith [hν.1]
  have hνi2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith [hν.1]
  obtain ⟨β₁, hβ₁, h1⟩ := chart_scalars_of_chartCtx hν hρ
  obtain ⟨β₂, -, h2⟩ := cutV_continuousOn_Icc hν hρ
  obtain ⟨β₃, h3⟩ := Exact.Fa_env hν
  obtain ⟨β₄, h4⟩ := Exact.prof_env hν
  obtain ⟨β₅, hf_j, -, hw_j, -⟩ := profile_joint hν
  obtain ⟨β₆, hS⟩ := steady_profile_family canonColdFamily
  let βstar : ℝ := max (max (max β₁ β₂) (max β₃ β₄)) (max β₅ β₆)
  have hgt1 : 1 < βstar := lt_of_lt_of_le hβ₁ (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  refine ⟨βstar, hgt1, fun {F₀ T₀ τmax F T y s₀ S} hctx Hβ s hs => ?_⟩
  have H1 : ∀ t ∈ Icc s₀ S, β₁ < y.β t := fun t ht =>
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans_lt (Hβ t ht)
  have H2 : ∀ t ∈ Icc s₀ S, β₂ < y.β t := fun t ht =>
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans_lt (Hβ t ht)
  have H3 : ∀ t ∈ Icc s₀ S, β₃ < y.β t := fun t ht =>
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans_lt (Hβ t ht)
  have H4 : ∀ t ∈ Icc s₀ S, β₄ < y.β t := fun t ht =>
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans_lt (Hβ t ht)
  have H5 : ∀ t ∈ Icc s₀ S, β₅ < y.β t := fun t ht =>
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (Hβ t ht)
  have H6 : ∀ t ∈ Icc s₀ S, β₆ ≤ y.β t := fun t ht =>
    le_trans ((le_max_right _ _).trans (le_max_right _ _)) (Hβ t ht).le
  obtain ⟨ce, cε, _, cl, ca, cμ, _, _, _, cb, cq, cΘ, _⟩ := h1 hctx H1
  have cB : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ S) := fun t ht => by
    have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
    have hρK : 0 < (ρ : ℝ) * y.K t := mul_pos hρ0 (hctx.K_pos t ht)
    have hβ0 : 0 < y.β t := lt_trans one_pos (lt_trans hgt1 (Hβ t ht))
    show ContinuousWithinAt (fun r => (y.β r / (ρ * y.K r)) ^ pExp ρ) (Icc s₀ S) t
    exact ((hctx.cont_β t ht).div (continuousWithinAt_const.mul (hctx.cont_K t ht)) hρK.ne').rpow_const
      (Or.inl (div_pos hβ0 hρK).ne')
  obtain ⟨cVu, cVv, ⟨X₀, Mv, hX₀, hMv, hV_supp, hV_bd⟩, _⟩ := h2 hχ hctx H2
  have hsub : Icc s₀ s ⊆ Icc s₀ S := Icc_subset_Icc_right hs.2.le
  have hK_t : IsCompact (Icc s₀ s) := isCompact_Icc
  -- Scalar bounds on `Icc s₀ s`
  have hdh_c : ContinuousOn (fun t => derivWithin y.h (Icc s₀ S) t) (Icc s₀ S) :=
    hctx.continuousOn_hDeriv
  have hc_c : ContinuousOn (fun t => y.cVelOn ν (Icc s₀ S) t) (Icc s₀ S) := by
    unfold ChartTraj.cVelOn
    exact (((continuousOn_const.mul ca).mul cb).sub hdh_c).congr fun _ _ => rfl
  obtain ⟨Msc, hMsc⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ Icc s₀ s,
      |y.β t| ≤ M ∧ |(y.state t).speedE ν ρ| ≤ M ∧ |(y.state t).eps ν ρ| ≤ M ∧
      |(y.state t).B ρ| ≤ M ∧ |(y.state t).lam ρ| ≤ M ∧ |(y.state t).a ν| ≤ M ∧
      |(y.state t).mu ν| ≤ M ∧ |(y.state t).b| ≤ M ∧ |(y.state t).q| ≤ M ∧
      |(y.state t).Theta ρ| ≤ M ∧ |y.cVelOn ν (Icc s₀ S) t| ≤ M ∧
      |derivWithin y.h (Icc s₀ S) t| ≤ M := by
    obtain ⟨m1, hm1⟩ := hK_t.exists_bound_of_continuousOn (hctx.cont_β.mono hsub)
    obtain ⟨m2, hm2⟩ := hK_t.exists_bound_of_continuousOn (ce.mono hsub)
    obtain ⟨m3, hm3⟩ := hK_t.exists_bound_of_continuousOn (cε.mono hsub)
    obtain ⟨m4, hm4⟩ := hK_t.exists_bound_of_continuousOn (cB.mono hsub)
    obtain ⟨m5, hm5⟩ := hK_t.exists_bound_of_continuousOn (cl.mono hsub)
    obtain ⟨m6, hm6⟩ := hK_t.exists_bound_of_continuousOn (ca.mono hsub)
    obtain ⟨m7, hm7⟩ := hK_t.exists_bound_of_continuousOn (cμ.mono hsub)
    obtain ⟨m8, hm8⟩ := hK_t.exists_bound_of_continuousOn (cb.mono hsub)
    obtain ⟨m9, hm9⟩ := hK_t.exists_bound_of_continuousOn (cq.mono hsub)
    obtain ⟨m10, hm10⟩ := hK_t.exists_bound_of_continuousOn (cΘ.mono hsub)
    obtain ⟨m11, hm11⟩ := hK_t.exists_bound_of_continuousOn (hc_c.mono hsub)
    obtain ⟨m12, hm12⟩ := hK_t.exists_bound_of_continuousOn (hdh_c.mono hsub)
    let M := max (max (max (max m1 m2) (max m3 m4)) (max (max m5 m6) (max m7 m8)))
      (max (max (max m9 m10) (max m11 m12)) 1)
    refine ⟨M, (le_max_right _ _).trans (le_max_right _ _), fun t ht => ?_⟩
    have k1 := hm1 t ht; have k2 := hm2 t ht; have k3 := hm3 t ht; have k4 := hm4 t ht
    have k5 := hm5 t ht; have k6 := hm6 t ht; have k7 := hm7 t ht; have k8 := hm8 t ht
    have k9 := hm9 t ht; have k10 := hm10 t ht; have k11 := hm11 t ht; have k12 := hm12 t ht
    rw [Real.norm_eq_abs] at k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12
    exact ⟨k1.trans ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)),
      k2.trans ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)),
      k3.trans ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)),
      k4.trans ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)),
      k5.trans ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)),
      k6.trans ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)),
      k7.trans ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)),
      k8.trans ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)),
      k9.trans ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)),
      k10.trans ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)),
      k11.trans ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)),
      k12.trans ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _))⟩
  -- Uniform `Fa_env` and `prof_env` on compact `Icc s₀ s` via `Exact.bdd_of_locally`
  obtain ⟨Cfa, hCfa⟩ : ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ Icc s₀ s, ∀ x ≥ 0,
      |refFaU ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧ |refFaV ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧
      |refFaDotU ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧ |refFaDotV ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧
      |refF0U ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧
      |Dyn.profF' ν (y.β t) x| ≤ C * (1 + x) ∧ |Dyn.profW' ν (y.β t) x| ≤ C * (1 + x) ∧
      profEvalE ν (y.β t) x ≤ C := by
    have hloc : ∀ t₀ ∈ Icc s₀ s, ∃ C : ℝ, ∀ᶠ t in 𝓝 t₀, t ∈ Icc s₀ s →
        1 ≤ C ∧ ∀ x ≥ 0,
          |refFaU ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧ |refFaV ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧
          |refFaDotU ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧ |refFaDotV ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧
          |refF0U ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧
          |Dyn.profF' ν (y.β t) x| ≤ C * (1 + x) ∧ |Dyn.profW' ν (y.β t) x| ≤ C * (1 + x) ∧
          profEvalE ν (y.β t) x ≤ C := fun t₀ ht₀ => by
      obtain ⟨C1, hC1, hev1⟩ := h3 (y.β t₀) (H3 t₀ (hsub ht₀))
      obtain ⟨C2, hC2, hev2⟩ := h4 (y.β t₀) (H4 t₀ (hsub ht₀))
      obtain ⟨δ, hδ, hB⟩ := Metric.eventually_nhds_iff_ball.mp (hev1.and hev2)
      have hc : ContinuousWithinAt y.β (Icc s₀ s) t₀ := (hctx.cont_β.mono hsub) t₀ ht₀
      obtain ⟨η, hη, hηB⟩ := Metric.mem_nhdsWithin_iff.mp (hc (isOpen_ball.mem_nhds (mem_ball_self hδ)))
      refine ⟨max C1 C2, Filter.eventually_iff_exists_mem.mpr ⟨ball t₀ η, isOpen_ball.mem_nhds (mem_ball_self hη),
        fun t ht hts => ?_⟩⟩
      have hβt := hB (y.β t) (hηB ⟨ht, hts⟩)
      obtain ⟨_, _, _, _, _, _, hf⟩ := hβt.1
      obtain ⟨_, _, hp⟩ := hβt.2
      refine ⟨hC1.trans (le_max_left _ _), fun x hx => ?_⟩
      obtain ⟨⟨a1, -, -⟩, ⟨a2, -, -⟩, ⟨a3, a4⟩, a5⟩ := hf x hx
      obtain ⟨_, b1, b2, b3⟩ := hp x hx
      have h14 : 0 ≤ (1 + x) ^ 4 := by positivity
      have h11 : 0 ≤ 1 + x := by linarith only [hx]
      exact ⟨a1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h14),
        a2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h14),
        a3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h14),
        a4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h14),
        a5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h14),
        b1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h11),
        b2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h11),
        b3.trans (le_max_right _ _)⟩
    obtain ⟨C, hC⟩ := Exact.bdd_of_locally hK_t
      (P := fun t C => t ∈ Icc s₀ s → 1 ≤ C ∧ ∀ x ≥ 0,
        |refFaU ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧ |refFaV ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧
        |refFaDotU ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧ |refFaDotV ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧
        |refF0U ν (y.β t) x| ≤ C * (1 + x) ^ 4 ∧
        |Dyn.profF' ν (y.β t) x| ≤ C * (1 + x) ∧ |Dyn.profW' ν (y.β t) x| ≤ C * (1 + x) ∧
        profEvalE ν (y.β t) x ≤ C)
      (fun t K K' hKK' hK ht =>
        let ⟨h1, h2⟩ := hK ht
        ⟨h1.trans hKK', fun x hx =>
          let ⟨a1, a2, a3, a4, a5, b1, b2, b3⟩ := h2 x hx
          ⟨a1.trans (mul_le_mul_of_nonneg_right hKK' (by positivity)),
           a2.trans (mul_le_mul_of_nonneg_right hKK' (by positivity)),
           a3.trans (mul_le_mul_of_nonneg_right hKK' (by positivity)),
           a4.trans (mul_le_mul_of_nonneg_right hKK' (by positivity)),
           a5.trans (mul_le_mul_of_nonneg_right hKK' (by positivity)),
           b1.trans (mul_le_mul_of_nonneg_right hKK' (by linarith only [hx])),
           b2.trans (mul_le_mul_of_nonneg_right hKK' (by linarith only [hx])),
           b3.trans hKK'⟩⟩)
      hloc
    have h0 := hC s₀ ⟨le_rfl, hs.1.le⟩ ⟨le_rfl, hs.1.le⟩
    exact ⟨C, h0.1, fun t ht => (hC t ht ht).2⟩
  -- Compact-rectangle bounds on `Icc s₀ s × Icc 0 X₀` for `χ, χ', χ'', Zu, Zv, nonlinExpU/V, yh, refSdotU/V`
  have hχ2 : ContDiff ℝ 2 χ := by exact_mod_cast contDiff_infty.mp hχ.1 2
  have hχ1 : ContDiff ℝ 1 (deriv χ) := by
    have h2' : ContDiff ℝ (1 + 1) χ := by exact_mod_cast hχ2
    exact (contDiff_succ_iff_deriv.mp h2').2.2
  have cχ0 : Continuous χ := hχ2.continuous
  have cχ1 : Continuous (deriv χ) := hχ1.continuous
  have cχ2 : Continuous (deriv (deriv χ)) := hχ1.continuous_deriv le_rfl
  obtain ⟨Mχ, hMχ⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ z : ℝ, |χ z| ≤ M ∧ |deriv χ z| ≤ M ∧ |deriv (deriv χ) z| ≤ M := by
    obtain ⟨m0, hm0⟩ := (isCompact_Icc (a := -(2 * R)) (b := 2 * R)).exists_bound_of_continuousOn cχ0.continuousOn
    obtain ⟨m1, hm1⟩ := (isCompact_Icc (a := -(2 * R)) (b := 2 * R)).exists_bound_of_continuousOn cχ1.continuousOn
    obtain ⟨m2, hm2⟩ := (isCompact_Icc (a := -(2 * R)) (b := 2 * R)).exists_bound_of_continuousOn cχ2.continuousOn
    have hR0 : 0 < R := hR
    refine ⟨max (max m0 m1) (max m2 1), (le_max_right _ _).trans (le_max_right _ _), fun z => ?_⟩
    by_cases hz : |z| ≤ 2 * R
    · have hmem : z ∈ Icc (-(2 * R)) (2 * R) := abs_le.mp hz
      have a0 := hm0 z hmem; have a1 := hm1 z hmem; have a2 := hm2 z hmem
      rw [Real.norm_eq_abs] at a0 a1 a2
      exact ⟨a0.trans ((le_max_left _ _).trans (le_max_left _ _)),
        a1.trans ((le_max_right _ _).trans (le_max_left _ _)),
        a2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    · have hgt : 2 * R < |z| := not_le.mp hz
      have hev0 : χ =ᶠ[𝓝 z] 0 := by
        filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hgt)] with w hw
        exact hχ.2.2.2.2 w hw.le
      have hev1 : deriv χ =ᶠ[𝓝 z] 0 := by
        filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hgt)] with w hw
        have hw_ev : χ =ᶠ[𝓝 w] 0 := by
          filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hw)] with u hu
          exact hχ.2.2.2.2 u hu.le
        rw [hw_ev.deriv_eq]; simp
      have z0 : χ z = 0 := hev0.self_of_nhds
      have z1 : deriv χ z = 0 := hev1.self_of_nhds
      have z2 : deriv (deriv χ) z = 0 := by rw [hev1.deriv_eq]; simp
      rw [z0, z1, z2, abs_zero]
      have hnn : (0 : ℝ) ≤ max (max m0 m1) (max m2 1) :=
        le_trans zero_le_one ((le_max_right _ _).trans (le_max_right _ _))
      exact ⟨hnn, hnn, hnn⟩
  -- Pick positive lower bound `lmin` for `(y.state t).lam ρ` on compact `Icc s₀ s`
  have hlam_pos : ∀ t ∈ Icc s₀ s, 0 < (y.state t).lam ρ := fun t ht => by
    unfold ChartState.lam
    have hβp : 0 < y.β t := lt_trans one_pos (lt_trans hgt1 (Hβ t (hsub ht)))
    positivity
  obtain ⟨t_min, ht_min, hlam_min⟩ := hK_t.exists_isMinOn ⟨s₀, le_rfl, hs.1.le⟩ (cl.mono hsub)
  let lmin : ℝ := (y.state t_min).lam ρ
  have hlmin_pos : 0 < lmin := hlam_pos t_min ht_min
  let X₁ : ℝ := max X₀ (2 * R / lmin + 1)
  have hX₁_pos : 0 < X₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  -- Joint continuity on compact `K₁ = Icc s₀ s × Icc 0 X₁` for `Zu, Zv, nonlinExpU, nonlinExpV, yh, refSdotU, refSdotV`
  have hK₁ : IsCompact (Icc s₀ s ×ˢ Icc (0 : ℝ) X₁) := isCompact_Icc.prod isCompact_Icc
  have hmaps1 : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (Icc s₀ s ×ˢ Icc 0 X₁) (Icc s₀ s) := fun _ hp => hp.1
  have cβK : ContinuousOn (fun p : ℝ × ℝ => y.β p.1) (Icc s₀ s ×ˢ Icc 0 X₁) :=
    (hctx.cont_β.mono hsub).comp continuousOn_fst hmaps1
  have cτK : ContinuousOn (fun p : ℝ × ℝ => y.τ p.1) (Icc s₀ s ×ˢ Icc 0 X₁) :=
    (hctx.cont_τ.mono hsub).comp continuousOn_fst hmaps1
  have clK : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).lam ρ) (Icc s₀ s ×ˢ Icc 0 X₁) :=
    (cl.mono hsub).comp continuousOn_fst hmaps1
  have cqK : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).q) (Icc s₀ s ×ˢ Icc 0 X₁) :=
    (cq.mono hsub).comp continuousOn_fst hmaps1
  have cΘK : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).Theta ρ) (Icc s₀ s ×ˢ Icc 0 X₁) :=
    (cΘ.mono hsub).comp continuousOn_fst hmaps1
  have cBK : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).B ρ) (Icc s₀ s ×ˢ Icc 0 X₁) :=
    (cB.mono hsub).comp continuousOn_fst hmaps1
  have cPhysK : ContinuousOn (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2))
      (Icc s₀ s ×ˢ Icc 0 X₁) := cτK.prodMk (clK.mul continuousOn_snd)
  have mPhysK : MapsTo (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2))
      (Icc s₀ s ×ˢ Icc 0 X₁) (Ico 0 τmax ×ˢ univ) := fun p hp => ⟨hctx.τ_mem p.1 (hsub hp.1), mem_univ _⟩
  have mProfK : MapsTo (fun p : ℝ × ℝ => (y.β p.1, p.2)) (Icc s₀ s ×ˢ Icc 0 X₁) (Ioi β₅ ×ˢ Ici 0) :=
    fun p hp => ⟨H5 p.1 (hsub hp.1), hp.2.1⟩
  have cFK : ContinuousOn (fun p : ℝ × ℝ => F (y.τ p.1) ((y.state p.1).lam ρ * p.2)) (Icc s₀ s ×ˢ Icc 0 X₁) :=
    (hctx.sol.cont_F.comp cPhysK mPhysK).congr fun _ _ => rfl
  have cTK : ContinuousOn (fun p : ℝ × ℝ => T (y.τ p.1) ((y.state p.1).lam ρ * p.2)) (Icc s₀ s ×ˢ Icc 0 X₁) :=
    (hctx.sol.cont_T.comp cPhysK mPhysK).congr fun _ _ => rfl
  have cpfK : ContinuousOn (fun p : ℝ × ℝ => Dyn.profF ν (y.β p.1) p.2) (Icc s₀ s ×ˢ Icc 0 X₁) :=
    (hf_j.1.comp (cβK.prodMk continuousOn_snd) mProfK).congr fun _ _ => rfl
  have cpwK : ContinuousOn (fun p : ℝ × ℝ => Dyn.profW ν (y.β p.1) p.2) (Icc s₀ s ×ˢ Icc 0 X₁) :=
    (hw_j.1.comp (cβK.prodMk continuousOn_snd) mProfK).congr fun _ _ => rfl
  have cEK : ContinuousOn (fun p : ℝ × ℝ => profEvalE ν (y.β p.1) p.2) (Icc s₀ s ×ˢ Icc 0 X₁) := by
    unfold profEvalE; exact Real.continuous_exp.comp_continuousOn cpwK
  have cSdUK : ContinuousOn (fun p : ℝ × ℝ => refSdotU ν (y.β p.1) p.2) (Icc s₀ s ×ˢ Icc 0 X₁) := by
    unfold refSdotU refDot; exact cβK.mul ((hf_j.2.2.comp (cβK.prodMk continuousOn_snd) mProfK).congr fun _ _ => rfl)
  have cSdVK : ContinuousOn (fun p : ℝ × ℝ => refSdotV ν (y.β p.1) p.2) (Icc s₀ s ×ˢ Icc 0 X₁) := by
    unfold refSdotV refDot; exact cβK.mul ((hw_j.2.2.comp (cβK.prodMk continuousOn_snd) mProfK).congr fun _ _ => rfl)
  have cZuK : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).rawZu ν ρ F p.2) (Icc s₀ s ×ˢ Icc 0 X₁) := by
    unfold ChartState.rawZu; exact ((cqK.mul (continuousOn_const (c := ν))).mul cFK).sub cpfK
  have chK : ContinuousOn (fun p : ℝ × ℝ => y.h p.1) (Icc s₀ s ×ˢ Icc 0 X₁) :=
    (hctx.cont_h.mono hsub).comp continuousOn_fst hmaps1
  have cWhK : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).Wh) (Icc s₀ s ×ˢ Icc 0 X₁) := by
    unfold ChartState.Wh calW
    have hlogβ : ContinuousOn (fun p : ℝ × ℝ => Real.log (y.β p.1)) (Icc s₀ s ×ˢ Icc 0 X₁) :=
      cβK.log fun p hp => ne_of_gt (lt_trans one_pos (lt_trans hgt1 (Hβ p.1 (hsub hp.1))))
    have hloglog : ContinuousOn (fun p : ℝ × ℝ => Real.log (Real.log (y.β p.1))) (Icc s₀ s ×ˢ Icc 0 X₁) :=
      hlogβ.log fun p hp => ne_of_gt (Real.log_pos (lt_trans hgt1 (Hβ p.1 (hsub hp.1))))
    exact (((continuousOn_const (c := (2 : ℝ))).mul hlogβ).add
      ((continuousOn_const (c := (2 : ℝ))).mul hloglog)).add
      ((continuousOn_const (c := (2 : ℝ))).mul chK)
  have cZvK : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).rawZv ν ρ T p.2) (Icc s₀ s ×ˢ Icc 0 X₁) := by
    unfold ChartState.rawZv; exact ((cqK.mul (cTK.sub cΘK)).sub cpwK).add cWhK
  have cyhK : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).yh ν p.2) (Icc s₀ s ×ˢ Icc 0 X₁) := by
    unfold ChartState.yh; exact cpwK.sub cWhK
  have cBne : ∀ p ∈ Icc s₀ s ×ˢ Icc (0 : ℝ) X₁, (ρ : ℝ) * (y.state p.1).B ρ ≠ 0 := fun p hp => by
    have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
    have hBpos : 0 < (y.state p.1).B ρ := by
      unfold ChartState.B
      exact Real.rpow_pos_of_pos (div_pos (lt_trans one_pos (lt_trans hgt1 (Hβ p.1 (hsub hp.1))))
        (mul_pos hρ0 (hctx.K_pos p.1 (hsub hp.1)))) _
    positivity
  have cQBK : ContinuousOn (fun p : ℝ × ℝ => lawQB ρ ((y.state p.1).B ρ)
      ((y.state p.1).yh ν p.2 + (y.state p.1).rawZv ν ρ T p.2)) (Icc s₀ s ×ˢ Icc 0 X₁) := by
    unfold lawQB
    exact (cBK.mul ((((continuousOn_const (c := (1 : ℝ))).add
      ((cyhK.add cZvK).div ((continuousOn_const (c := (ρ : ℝ))).mul cBK) cBne)).pow ρ).sub
      (continuousOn_const (c := (1 : ℝ))))).sub (cyhK.add cZvK)
  have cBurnK : ContinuousOn (fun p : ℝ × ℝ => burnDensity ν ρ χ F T (y.state p.1) p.2)
      (Icc s₀ s ×ˢ Icc 0 X₁) := by
    unfold burnDensity
    exact ((cχ0.comp_continuousOn (clK.mul continuousOn_snd)).mul (Real.continuous_sqrt.comp_continuousOn cEK)).mul
      ((((cpfK.add cZuK).mul (Real.continuous_exp.comp_continuousOn (cZvK.add cQBK))).sub cpfK).sub cZuK
        |>.sub (cpfK.mul cZvK))
  have cNU : ContinuousOn (fun p : ℝ × ℝ => nonlinExpU ν ρ χ F T (y.state p.1) p.2) (Icc s₀ s ×ˢ Icc 0 X₁) := by
    unfold nonlinExpU; exact ((Real.continuous_sqrt.comp_continuousOn cEK).mul cBurnK).neg
  have cNV : ContinuousOn (fun p : ℝ × ℝ => nonlinExpV ν ρ χ F T (y.state p.1) p.2) (Icc s₀ s ×ˢ Icc 0 X₁) := by
    unfold nonlinExpV
    exact ((continuousOn_const (c := ν⁻¹)).mul (Real.continuous_sqrt.comp_continuousOn cEK)).mul cBurnK
  obtain ⟨MK, hMK⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ Icc s₀ s, ∀ x ∈ Icc (0 : ℝ) X₁,
      |(y.state t).rawZu ν ρ F x| ≤ M ∧ |(y.state t).rawZv ν ρ T x| ≤ M ∧
      |nonlinExpU ν ρ χ F T (y.state t) x| ≤ M ∧ |nonlinExpV ν ρ χ F T (y.state t) x| ≤ M ∧
      |(y.state t).yh ν x| ≤ M ∧ |refSdotU ν (y.β t) x| ≤ M ∧ |refSdotV ν (y.β t) x| ≤ M := by
    obtain ⟨a1, ha1⟩ := hK₁.exists_bound_of_continuousOn cZuK
    obtain ⟨a2, ha2⟩ := hK₁.exists_bound_of_continuousOn cZvK
    obtain ⟨a3, ha3⟩ := hK₁.exists_bound_of_continuousOn cNU
    obtain ⟨a4, ha4⟩ := hK₁.exists_bound_of_continuousOn cNV
    obtain ⟨a5, ha5⟩ := hK₁.exists_bound_of_continuousOn cyhK
    obtain ⟨a6, ha6⟩ := hK₁.exists_bound_of_continuousOn cSdUK
    obtain ⟨a7, ha7⟩ := hK₁.exists_bound_of_continuousOn cSdVK
    let M := max (max (max a1 a2) (max a3 a4)) (max (max a5 a6) (max a7 1))
    refine ⟨M, (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), fun t ht x hx => ?_⟩
    have k1 := ha1 (t, x) ⟨ht, hx⟩; have k2 := ha2 (t, x) ⟨ht, hx⟩; have k3 := ha3 (t, x) ⟨ht, hx⟩
    have k4 := ha4 (t, x) ⟨ht, hx⟩; have k5 := ha5 (t, x) ⟨ht, hx⟩; have k6 := ha6 (t, x) ⟨ht, hx⟩
    have k7 := ha7 (t, x) ⟨ht, hx⟩
    rw [Real.norm_eq_abs] at k1 k2 k3 k4 k5 k6 k7
    exact ⟨k1.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
      k2.trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
      k3.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)),
      k4.trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)),
      k5.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)),
      k6.trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)),
      k7.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩
  -- Parabolic gradient bound `|dSpace F/T (y.τ t) X| ≤ Cg * (1 + (t - s₀)^{-1/2})` on `Ioo s₀ s`
  obtain ⟨Cg, hCg0, hCg⟩ := chartCtx_abs_dSpace_le hν0 hρ hctx
  -- Cutoff vanishing for `x > X₁`
  have hχ_zero : ∀ t ∈ Icc s₀ s, ∀ x, X₁ < x →
      χ ((y.state t).lam ρ * x) = 0 ∧ deriv χ ((y.state t).lam ρ * x) = 0 ∧
      deriv (deriv χ) ((y.state t).lam ρ * x) = 0 ∧
      (y.state t).cutVu ν ρ χ F x = 0 ∧ (y.state t).cutVv ν ρ χ T x = 0 ∧
      deriv ((y.state t).cutVu ν ρ χ F) x = 0 ∧ deriv ((y.state t).cutVv ν ρ χ T) x = 0 := by
    intro t ht x hx
    have hlam_ge : lmin ≤ (y.state t).lam ρ := hlam_min ht
    have hx_gt : 2 * R / lmin + 1 < x := lt_of_le_of_lt (le_max_right _ _) hx
    have harg_gt : 2 * R < (y.state t).lam ρ * x := by
      have h1 : 2 * R < lmin * x := by
        have hlt : 2 * R / lmin < x := by linarith only [hx_gt]
        have hlt' := (div_lt_iff₀ hlmin_pos).mp hlt
        linarith only [hlt']
      have hx0 : 0 ≤ x := by linarith only [hX₁_pos, hx]
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hlam_ge hx0)
    have harg_pos : 0 < (y.state t).lam ρ * x := lt_trans (by positivity) harg_gt
    have hev_z : ∀ᶠ w in 𝓝 ((y.state t).lam ρ * x), χ w = 0 := by
      filter_upwards [lt_mem_nhds harg_gt] with w hw
      exact hχ.2.2.2.2 w (by rw [abs_of_pos (lt_trans (by positivity) hw)]; exact hw.le)
    have hev_d1 : deriv χ =ᶠ[𝓝 ((y.state t).lam ρ * x)] 0 := by
      filter_upwards [lt_mem_nhds harg_gt] with w hw
      have hww : χ =ᶠ[𝓝 w] 0 := by
        filter_upwards [lt_mem_nhds hw] with u hu
        exact hχ.2.2.2.2 u (by rw [abs_of_pos (lt_trans (by positivity) hu)]; exact hu.le)
      rw [hww.deriv_eq]; simp
    have hz0 : χ ((y.state t).lam ρ * x) = 0 := hev_z.self_of_nhds
    have hz1 : deriv χ ((y.state t).lam ρ * x) = 0 := hev_d1.self_of_nhds
    have hz2 : deriv (deriv χ) ((y.state t).lam ρ * x) = 0 := by rw [hev_d1.deriv_eq]; simp
    have hc_mul : Continuous (fun u : ℝ => (y.state t).lam ρ * u) := continuous_const.mul continuous_id
    have hev_Vu : (y.state t).cutVu ν ρ χ F =ᶠ[𝓝 x] 0 := by
      filter_upwards [hc_mul.continuousAt.eventually hev_z] with u hu
      show χ ((y.state t).lam ρ * u) * (y.state t).rawZu ν ρ F u = 0
      rw [hu, zero_mul]
    have hev_Vv : (y.state t).cutVv ν ρ χ T =ᶠ[𝓝 x] 0 := by
      filter_upwards [hc_mul.continuousAt.eventually hev_z] with u hu
      show χ ((y.state t).lam ρ * u) * (y.state t).rawZv ν ρ T u = 0
      rw [hu, zero_mul]
    exact ⟨hz0, hz1, hz2, hev_Vu.self_of_nhds, hev_Vv.self_of_nhds,
      by rw [hev_Vu.deriv_eq]; simp, by rw [hev_Vv.deriv_eq]; simp⟩
  -- Derivative bounds for `rawZu/v` and `cutVu/v` on `Ioo s₀ s × Icc 0 X₁`
  obtain ⟨Cd, hCd_def⟩ : ∃ c : ℝ, c = 10 * (Msc ^ 2 * (Cg + 1) + Cfa) * Mχ * (X₁ + 1) * MK := ⟨_, rfl⟩
  have hCd0 : 0 ≤ Cd := by rw [hCd_def]; have := hMsc.1; have := hCfa.1; have := hMχ.1; have := hMK.1; positivity
  have hdZ_bd : ∀ t ∈ Ioo s₀ s, ∀ x ∈ Icc (0 : ℝ) X₁,
      |deriv ((y.state t).rawZu ν ρ F) x| ≤ (Msc ^ 2 * Cg + Cfa * (1 + X₁)) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) ∧
      |deriv ((y.state t).rawZv ν ρ T) x| ≤ (Msc ^ 2 * Cg + Cfa * (1 + X₁)) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
    intro t ht x hx
    have ht_cc : t ∈ Icc s₀ s := Ioo_subset_Icc_self ht
    have ht_S : t ∈ Icc s₀ S := hsub ht_cc
    have ht_ooS : t ∈ Ioo s₀ S := ⟨ht.1, lt_trans ht.2 hs.2⟩
    have hτ_oo : y.τ t ∈ Ioo 0 τmax := hctx.τ_mem_Ioo ht_ooS
    have hlam0 : 0 < (y.state t).lam ρ := hlam_pos t ht_cc
    obtain ⟨_, _, _, _, hlam_le, _, _, _, hq_le, _, _, _⟩ := hMsc.2 t ht_cc
    have hg_bd := hCg t ⟨ht.1, (lt_trans ht.2 hs.2).le⟩ ((y.state t).lam ρ * x)
    have hF_d : HasDerivAt (fun z => F (y.τ t) ((y.state t).lam ρ * z))
        (dSpace F (y.τ t) ((y.state t).lam ρ * x) * (y.state t).lam ρ) x :=
      ((hctx.sol.contDiffSpace_F (y.τ t) hτ_oo).differentiable (by norm_num) _).hasDerivAt.comp x
        ((hasDerivAt_id x).const_mul ((y.state t).lam ρ) |>.congr_deriv (mul_one _))
    have hT_d : HasDerivAt (fun z => T (y.τ t) ((y.state t).lam ρ * z))
        (dSpace T (y.τ t) ((y.state t).lam ρ * x) * (y.state t).lam ρ) x :=
      ((hctx.sol.contDiffSpace_T (y.τ t) hτ_oo).differentiable (by norm_num) _).hasDerivAt.comp x
        ((hasDerivAt_id x).const_mul ((y.state t).lam ρ) |>.congr_deriv (mul_one _))
    have hev_st := steady_even (hS (y.β t) (H6 t ht_S) ν hν) hν0 x
    have hZu_d : HasDerivAt ((y.state t).rawZu ν ρ F)
        (((y.state t).q * ν) * (dSpace F (y.τ t) ((y.state t).lam ρ * x) * (y.state t).lam ρ) -
          Dyn.profF' ν (y.β t) x) x := (hF_d.const_mul ((y.state t).q * ν)).sub hev_st.1
    have hZv_d : HasDerivAt ((y.state t).rawZv ν ρ T)
        ((y.state t).q * (dSpace T (y.τ t) ((y.state t).lam ρ * x) * (y.state t).lam ρ) -
          Dyn.profW' ν (y.β t) x) x :=
      (((hT_d.sub_const ((y.state t).Theta ρ)).const_mul (y.state t).q).sub hev_st.2.2.1).add_const (y.state t).Wh
    rw [hZu_d.deriv, hZv_d.deriv]
    have hrp : 0 ≤ (t - s₀) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (sub_nonneg.mpr ht.1.le) _
    have h1r : 1 ≤ 1 + (t - s₀) ^ (-(1 / 2 : ℝ)) := by linarith only [hrp]
    have hM1 : 0 ≤ Msc := by linarith only [hMsc.1]
    have hCfa0 : 0 ≤ Cfa := by linarith only [hCfa.1]
    obtain ⟨_, _, _, _, _, hF'x, hW'x, _⟩ := hCfa.2 t ht_cc x hx.1
    have h1x : 1 + x ≤ 1 + X₁ := by linarith only [hx.2]
    have hF'X : |Dyn.profF' ν (y.β t) x| ≤ Cfa * (1 + X₁) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) :=
      (hF'x.trans (mul_le_mul_of_nonneg_left h1x hCfa0)).trans
        (le_mul_of_one_le_right (by positivity) h1r)
    have hW'X : |Dyn.profW' ν (y.β t) x| ≤ Cfa * (1 + X₁) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) :=
      (hW'x.trans (mul_le_mul_of_nonneg_left h1x hCfa0)).trans
        (le_mul_of_one_le_right (by positivity) h1r)
    have hq_lam : |((y.state t).q * ν) * (dSpace F (y.τ t) ((y.state t).lam ρ * x) * (y.state t).lam ρ)| ≤
        Msc ^ 2 * Cg * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hν0]
      have h1 : |dSpace F (y.τ t) ((y.state t).lam ρ * x)| ≤ Cg * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) :=
        (le_add_of_nonneg_right (abs_nonneg _)).trans hg_bd
      have hqν : |(y.state t).q| * ν ≤ Msc :=
        (mul_le_mul hq_le hν.2 hν0.le hM1).trans (by rw [mul_one])
      calc |(y.state t).q| * ν * (|dSpace F (y.τ t) ((y.state t).lam ρ * x)| * |(y.state t).lam ρ|)
          ≤ Msc * ((Cg * (1 + (t - s₀) ^ (-(1 / 2 : ℝ)))) * Msc) :=
            mul_le_mul hqν (mul_le_mul h1 hlam_le (abs_nonneg _) (by positivity)) (by positivity) hM1
        _ = Msc ^ 2 * Cg * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by ring
    have hqT_lam : |(y.state t).q * (dSpace T (y.τ t) ((y.state t).lam ρ * x) * (y.state t).lam ρ)| ≤
        Msc ^ 2 * Cg * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
      rw [abs_mul, abs_mul]
      have h1 : |dSpace T (y.τ t) ((y.state t).lam ρ * x)| ≤ Cg * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) :=
        (le_add_of_nonneg_left (abs_nonneg _)).trans hg_bd
      calc |(y.state t).q| * (|dSpace T (y.τ t) ((y.state t).lam ρ * x)| * |(y.state t).lam ρ|)
          ≤ Msc * ((Cg * (1 + (t - s₀) ^ (-(1 / 2 : ℝ)))) * Msc) :=
            mul_le_mul hq_le (mul_le_mul h1 hlam_le (abs_nonneg _) (by positivity)) (by positivity) hM1
        _ = Msc ^ 2 * Cg * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by ring
    exact ⟨(abs_sub _ _).trans (by linarith only [hq_lam, hF'X]),
      (abs_sub _ _).trans (by linarith only [hqT_lam, hW'X])⟩
  -- Assemble the final constant `Ctot`
  obtain ⟨Cz, hCz_def⟩ : ∃ c : ℝ, c = Msc ^ 2 * Cg + Cfa * (1 + X₁) := ⟨_, rfl⟩
  have hCz0 : 0 ≤ Cz := by rw [hCz_def]; have := hMsc.1; have := hCfa.1; positivity
  obtain ⟨Ctot, hCtot_def⟩ : ∃ c : ℝ, c =
      100 * (Msc ^ 3 + 1) * (Mχ + 1) * (X₁ + 1) * (MK + Mv + Cfa + Cz + 1) := ⟨_, rfl⟩
  have hCtot0 : 0 ≤ Ctot := by
    rw [hCtot_def]; have := hMsc.1; have := hMχ.1; have := hMK.1; have := hCfa.1; positivity
  refine ⟨Ctot, hCtot0, fun t ht x hx => ?_⟩
  have ht_cc : t ∈ Icc s₀ s := Ioo_subset_Icc_self ht
  have ht_S : t ∈ Icc s₀ S := hsub ht_cc
  have hrp : 0 ≤ (t - s₀) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (sub_nonneg.mpr ht.1.le) _
  have hW : 1 ≤ 1 + (t - s₀) ^ (-(1 / 2 : ℝ)) := by linarith only [hrp]
  have hW0 : 0 ≤ 1 + (t - s₀) ^ (-(1 / 2 : ℝ)) := by linarith only [hW]
  have h14 : (1 : ℝ) ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith only [hx])
  have h14_0 : 0 ≤ (1 + x) ^ 4 := by positivity
  obtain ⟨_, he_le, hε_le, _, hlam_le, _, hμ_le, hb_le, _, _, hc_le, hdh_le⟩ := hMsc.2 t ht_cc
  obtain ⟨hFaU, hFaV, hFaDotU, hFaDotV, hF0U, _, _, _⟩ := hCfa.2 t ht_cc x hx
  have hM1 : 1 ≤ Msc := hMsc.1
  have hMχ1 : 1 ≤ Mχ := hMχ.1
  have hMK1 : 1 ≤ MK := hMK.1
  have hCfa1 : 1 ≤ Cfa := hCfa.1
  have hM2 : Msc ≤ Msc ^ 2 := by nlinarith only [hM1]
  have hM3 : Msc ^ 2 ≤ Msc ^ 3 := by nlinarith only [hM1, hM2]
  have hchi0 := (hMχ.2 ((y.state t).lam ρ * x)).1
  have hchi1 := (hMχ.2 ((y.state t).lam ρ * x)).2.1
  have hchi2 := (hMχ.2 ((y.state t).lam ρ * x)).2.2
  have h1mchi : |1 - χ ((y.state t).lam ρ * x)| ≤ 1 + Mχ := (abs_sub _ _).trans (by rw [abs_one]; linarith only [hchi0])
  -- Bound `|dilOp cutVu x|` and `|dilOp cutVv x|`
  have hdil : |dilOp ((y.state t).cutVu ν ρ χ F) x| ≤
        (Mχ * X₁ * (Msc * MK + Cz)) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 ∧
      |dilOp ((y.state t).cutVv ν ρ χ T) x| ≤
        (Mχ * X₁ * (Msc * MK + Cz)) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by
    by_cases hx1 : x ≤ X₁
    · have hxu : x ∈ Icc (0 : ℝ) X₁ := ⟨hx, hx1⟩
      have hτ_oo : y.τ t ∈ Ioo 0 τmax := hctx.τ_mem_Ioo ⟨ht.1, lt_trans ht.2 hs.2⟩
      have hev_st := steady_even (hS (y.β t) (H6 t ht_S) ν hν) hν0 x
      have hF_d : HasDerivAt (fun z => F (y.τ t) ((y.state t).lam ρ * z))
          (dSpace F (y.τ t) ((y.state t).lam ρ * x) * (y.state t).lam ρ) x :=
        ((hctx.sol.contDiffSpace_F (y.τ t) hτ_oo).differentiable (by norm_num) _).hasDerivAt.comp x
          ((hasDerivAt_id x).const_mul ((y.state t).lam ρ) |>.congr_deriv (mul_one _))
      have hT_d : HasDerivAt (fun z => T (y.τ t) ((y.state t).lam ρ * z))
          (dSpace T (y.τ t) ((y.state t).lam ρ * x) * (y.state t).lam ρ) x :=
        ((hctx.sol.contDiffSpace_T (y.τ t) hτ_oo).differentiable (by norm_num) _).hasDerivAt.comp x
          ((hasDerivAt_id x).const_mul ((y.state t).lam ρ) |>.congr_deriv (mul_one _))
      have hZu_diff : HasDerivAt ((y.state t).rawZu ν ρ F) (deriv ((y.state t).rawZu ν ρ F) x) x :=
        ((hF_d.const_mul ((y.state t).q * ν)).sub hev_st.1).differentiableAt.hasDerivAt
      have hZv_diff : HasDerivAt ((y.state t).rawZv ν ρ T) (deriv ((y.state t).rawZv ν ρ T) x) x :=
        ((((hT_d.sub_const ((y.state t).Theta ρ)).const_mul (y.state t).q).sub hev_st.2.2.1).add_const (y.state t).Wh).differentiableAt.hasDerivAt
      have hχ_d : HasDerivAt (fun z => χ ((y.state t).lam ρ * z))
          (deriv χ ((y.state t).lam ρ * x) * (y.state t).lam ρ) x :=
        (hχ2.differentiable (by norm_num) _).hasDerivAt.comp x
          ((hasDerivAt_id x).const_mul ((y.state t).lam ρ) |>.congr_deriv (mul_one _))
      have hVu_d := (hχ_d.mul hZu_diff).deriv
      have hVv_d := (hχ_d.mul hZv_diff).deriv
      obtain ⟨hZu_le, hZv_le, _, _, _, _, _⟩ := hMK.2 t ht_cc x hxu
      obtain ⟨hdZu_le, hdZv_le⟩ := hdZ_bd t ht x hxu
      rw [← hCz_def] at hdZu_le hdZv_le
      have hVu_bd : |deriv ((y.state t).cutVu ν ρ χ F) x| ≤
          Mχ * (Msc * MK + Cz) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
        change |deriv ((fun z => χ ((y.state t).lam ρ * z)) * (y.state t).rawZu ν ρ F) x| ≤ _
        rw [hVu_d]
        have t1 := abs_add_le (deriv χ ((y.state t).lam ρ * x) * (y.state t).lam ρ * (y.state t).rawZu ν ρ F x)
          (χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x)
        have b1 : |deriv χ ((y.state t).lam ρ * x) * (y.state t).lam ρ * (y.state t).rawZu ν ρ F x| ≤
            Mχ * Msc * MK * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
          rw [abs_mul, abs_mul]
          exact (mul_le_mul (mul_le_mul hchi1 hlam_le (abs_nonneg _) (by positivity)) hZu_le (abs_nonneg _)
            (by positivity)).trans (le_mul_of_one_le_right (by positivity) hW)
        have b2 : |χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x| ≤
            Mχ * Cz * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
          rw [abs_mul]; exact (mul_le_mul hchi0 hdZu_le (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
        linarith only [t1, b1, b2]
      have hVv_bd : |deriv ((y.state t).cutVv ν ρ χ T) x| ≤
          Mχ * (Msc * MK + Cz) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
        change |deriv ((fun z => χ ((y.state t).lam ρ * z)) * (y.state t).rawZv ν ρ T) x| ≤ _
        rw [hVv_d]
        have t1 := abs_add_le (deriv χ ((y.state t).lam ρ * x) * (y.state t).lam ρ * (y.state t).rawZv ν ρ T x)
          (χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x)
        have b1 : |deriv χ ((y.state t).lam ρ * x) * (y.state t).lam ρ * (y.state t).rawZv ν ρ T x| ≤
            Mχ * Msc * MK * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
          rw [abs_mul, abs_mul]
          exact (mul_le_mul (mul_le_mul hchi1 hlam_le (abs_nonneg _) (by positivity)) hZv_le (abs_nonneg _)
            (by positivity)).trans (le_mul_of_one_le_right (by positivity) hW)
        have b2 : |χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x| ≤
            Mχ * Cz * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
          rw [abs_mul]; exact (mul_le_mul hchi0 hdZv_le (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
        linarith only [t1, b1, b2]
      constructor
      · unfold dilOp; rw [abs_neg, abs_mul, abs_of_nonneg hx]
        calc x * |deriv ((y.state t).cutVu ν ρ χ F) x|
            ≤ X₁ * (Mχ * (Msc * MK + Cz) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ)))) :=
              mul_le_mul hx1 hVu_bd (abs_nonneg _) hX₁_pos.le
          _ = (Mχ * X₁ * (Msc * MK + Cz)) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by ring
          _ ≤ _ := le_mul_of_one_le_right (by positivity) h14
      · unfold dilOp; rw [abs_neg, abs_mul, abs_of_nonneg hx]
        calc x * |deriv ((y.state t).cutVv ν ρ χ T) x|
            ≤ X₁ * (Mχ * (Msc * MK + Cz) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ)))) :=
              mul_le_mul hx1 hVv_bd (abs_nonneg _) hX₁_pos.le
          _ = (Mχ * X₁ * (Msc * MK + Cz)) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by ring
          _ ≤ _ := le_mul_of_one_le_right (by positivity) h14
    · have hz := hχ_zero t ht_cc x (not_le.mp hx1)
      unfold dilOp; rw [hz.2.2.2.2.2.1, hz.2.2.2.2.2.2, mul_zero, neg_zero, abs_zero]
      exact ⟨by positivity, by positivity⟩
  -- Rewrite `sourceGU_u'/v'` using `sourceGU_u'_eq_nonlinExpU` / `sourceGU_v'_eq_nonlinExpV`
  have hU_eq : y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x =
      y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x +
      nonlinExpU ν ρ χ F T (y.state t) x +
      χ ((y.state t).lam ρ * x) * (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x) -
      (y.state t).mu ν * (y.state t).cutVu ν ρ χ F x +
      (y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x +
      (y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaU ν (y.β t) x -
      ν * (((y.state t).lam ρ) ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x +
        2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x) -
      (1 - χ ((y.state t).lam ρ * x)) * (y.cVelOn ν (Icc s₀ S) t * refFaU ν (y.β t) x +
        2 * (y.state t).mu ν * (y.state t).b * refF0U ν (y.β t) x) := by
    rw [ChartTraj.sourceGU_u'_eq_nonlinExpU]; ring
  have hV_eq : y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x =
      y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x +
      nonlinExpV ν ρ χ F T (y.state t) x +
      χ ((y.state t).lam ρ * x) * ((y.state t).eps ν ρ * (y.state t).yh ν x -
        (y.state t).speedE ν ρ * refSdotV ν (y.β t) x) +
      (y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x +
      (y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaV ν (y.β t) x -
      (((y.state t).lam ρ) ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ T x +
        2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x) -
      (1 - χ ((y.state t).lam ρ * x)) * (y.cVelOn ν (Icc s₀ S) t * refFaV ν (y.β t) x) := by
    rw [ChartTraj.sourceGU_v'_eq_nonlinExpV]; ring
  -- Compactly-supported terms are bounded on `[0, X₁]` and zero for `x > X₁`
  have hSupp_u : |nonlinExpU ν ρ χ F T (y.state t) x| ≤ MK ∧
      |χ ((y.state t).lam ρ * x) * (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x)| ≤
        Mχ * Msc * (Cfa + MK) * (1 + x) ^ 4 ∧
      |ν * (((y.state t).lam ρ) ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x +
        2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x)| ≤
        (Msc ^ 2 * Mχ * MK + 2 * Msc * Mχ * Cz) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
    by_cases hx1 : x ≤ X₁
    · obtain ⟨hZu, _, hNU, _, _, hSdU, _⟩ := hMK.2 t ht_cc x ⟨hx, hx1⟩
      obtain ⟨hdZu, _⟩ := hdZ_bd t ht x ⟨hx, hx1⟩
      rw [← hCz_def] at hdZu
      refine ⟨hNU, ?_, ?_⟩
      · rw [abs_mul, abs_mul]
        have hdiff : |refF0U ν (y.β t) x - refSdotU ν (y.β t) x| ≤ (Cfa + MK) * (1 + x) ^ 4 :=
          (abs_sub _ _).trans (by linarith only [hF0U, hSdU.trans (le_mul_of_one_le_right (by positivity) h14)])
        exact (mul_le_mul (mul_le_mul hchi0 he_le (abs_nonneg _) (by positivity)) hdiff (abs_nonneg _)
          (by positivity)).trans (le_of_eq (by ring))
      · rw [abs_mul, abs_of_pos hν0]
        have t1 := abs_add_le (((y.state t).lam ρ) ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x)
          (2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x)
        have b1 : |((y.state t).lam ρ) ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x| ≤
            Msc ^ 2 * Mχ * MK * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
          rw [abs_mul, abs_mul, abs_pow]
          have hlp : |(y.state t).lam ρ| ^ 2 ≤ Msc ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlam_le 2
          exact (mul_le_mul (mul_le_mul hlp hchi2 (abs_nonneg _) (by positivity)) hZu (abs_nonneg _)
            (by positivity)).trans (le_mul_of_one_le_right (by positivity) hW)
        have b2 : |2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x| ≤
            2 * Msc * Mχ * Cz * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
          have h1 : 2 * |(y.state t).lam ρ| * |deriv χ ((y.state t).lam ρ * x)| ≤ 2 * Msc * Mχ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlam_le two_pos.le) hchi1 (abs_nonneg _) (by positivity)
          exact (mul_le_mul h1 hdZu (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
        have hsum : |((y.state t).lam ρ) ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x +
            2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x| ≤
            (Msc ^ 2 * Mχ * MK + 2 * Msc * Mχ * Cz) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
          linarith only [t1, b1, b2]
        exact (mul_le_mul hν.2 hsum (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · have hz := hχ_zero t ht_cc x (not_le.mp hx1)
      have hNU0 : nonlinExpU ν ρ χ F T (y.state t) x = 0 := by
        unfold nonlinExpU burnDensity; rw [hz.1]; ring
      rw [hNU0, hz.1, hz.2.1, hz.2.2.1]; simp only [zero_mul, mul_zero, add_zero, abs_zero]
      exact ⟨by positivity, by positivity, by positivity⟩
  have hSupp_v : |nonlinExpV ν ρ χ F T (y.state t) x| ≤ MK ∧
      |χ ((y.state t).lam ρ * x) * ((y.state t).eps ν ρ * (y.state t).yh ν x -
        (y.state t).speedE ν ρ * refSdotV ν (y.β t) x)| ≤ Mχ * (2 * Msc * MK) ∧
      |((y.state t).lam ρ) ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ T x +
        2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x| ≤
        (Msc ^ 2 * Mχ * MK + 2 * Msc * Mχ * Cz) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
    by_cases hx1 : x ≤ X₁
    · obtain ⟨_, hZv, _, hNV, hyh, _, hSdV⟩ := hMK.2 t ht_cc x ⟨hx, hx1⟩
      obtain ⟨_, hdZv⟩ := hdZ_bd t ht x ⟨hx, hx1⟩
      rw [← hCz_def] at hdZv
      refine ⟨hNV, ?_, ?_⟩
      · rw [abs_mul]
        have t1 := abs_sub ((y.state t).eps ν ρ * (y.state t).yh ν x) ((y.state t).speedE ν ρ * refSdotV ν (y.β t) x)
        have b1 : |(y.state t).eps ν ρ * (y.state t).yh ν x| ≤ Msc * MK := by
          rw [abs_mul]; exact mul_le_mul hε_le hyh (abs_nonneg _) (by positivity)
        have b2 : |(y.state t).speedE ν ρ * refSdotV ν (y.β t) x| ≤ Msc * MK := by
          rw [abs_mul]; exact mul_le_mul he_le hSdV (abs_nonneg _) (by positivity)
        exact mul_le_mul hchi0 (by linarith only [t1, b1, b2]) (abs_nonneg _) (by positivity)
      · have t1 := abs_add_le (((y.state t).lam ρ) ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ T x)
          (2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x)
        have b1 : |((y.state t).lam ρ) ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ T x| ≤
            Msc ^ 2 * Mχ * MK * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
          rw [abs_mul, abs_mul, abs_pow]
          have hlp : |(y.state t).lam ρ| ^ 2 ≤ Msc ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlam_le 2
          exact (mul_le_mul (mul_le_mul hlp hchi2 (abs_nonneg _) (by positivity)) hZv (abs_nonneg _)
            (by positivity)).trans (le_mul_of_one_le_right (by positivity) hW)
        have b2 : |2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x| ≤
            2 * Msc * Mχ * Cz * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
          have h1 : 2 * |(y.state t).lam ρ| * |deriv χ ((y.state t).lam ρ * x)| ≤ 2 * Msc * Mχ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlam_le two_pos.le) hchi1 (abs_nonneg _) (by positivity)
          exact (mul_le_mul h1 hdZv (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
        linarith only [t1, b1, b2]
    · have hz := hχ_zero t ht_cc x (not_le.mp hx1)
      have hNV0 : nonlinExpV ν ρ χ F T (y.state t) x = 0 := by
        unfold nonlinExpV burnDensity; rw [hz.1]; ring
      rw [hNV0, hz.1, hz.2.1, hz.2.2.1]; simp only [zero_mul, mul_zero, add_zero, abs_zero]
      exact ⟨by positivity, by positivity, by positivity⟩
  -- Common dominating factor `B0 := (Msc^3 + 1) * (Mχ + 1) * (X₁ + 1) * (MK + Mv + Cfa + Cz + 1)`
  obtain ⟨B0, hB0_def⟩ : ∃ b : ℝ, b = (Msc ^ 3 + 1) * (Mχ + 1) * (X₁ + 1) * (MK + Mv + Cfa + Cz + 1) := ⟨_, rfl⟩
  have hB0_pos : 0 ≤ B0 := by rw [hB0_def]; positivity
  have hCtot_eq : Ctot = 100 * B0 := by rw [hCtot_def, hB0_def]; ring
  have hScale : ∀ a1 a2 a3 a4 : ℝ, 0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 → 0 ≤ a4 →
      a1 ≤ Msc ^ 3 + 1 → a2 ≤ Mχ + 1 → a3 ≤ X₁ + 1 → a4 ≤ MK + Mv + Cfa + Cz + 1 →
      a1 * a2 * a3 * a4 ≤ B0 := fun a1 a2 a3 a4 ha1 ha2 ha3 ha4 h1' h2' h3' h4' => by
    rw [hB0_def]
    exact mul_le_mul (mul_le_mul (mul_le_mul h1' h2' ha2 (by positivity)) h3' ha3 (by positivity))
      h4' ha4 (by positivity)
  have hD_le : Mχ * X₁ * (Msc * MK + Cz) ≤ B0 := by
    have h1' : Mχ * X₁ * (Msc * MK + Cz) = Msc * Mχ * X₁ * MK + 1 * Mχ * X₁ * Cz := by ring
    have p1 : Msc * Mχ * X₁ * MK ≤ B0 :=
      hScale Msc Mχ X₁ MK (by positivity) (by positivity) hX₁_pos.le (by positivity)
        (by linarith only [hM1, hM2, hM3]) (by linarith only [hMχ1]) (by linarith only [hX₁_pos])
        (by linarith only [hMK1, hMv, hCfa1, hCz0])
    have p2 : 1 * Mχ * X₁ * Cz ≤ B0 :=
      hScale 1 Mχ X₁ Cz zero_le_one (by positivity) hX₁_pos.le hCz0
        (by linarith only [hM1, hM2, hM3]) (by linarith only [hMχ1]) (by linarith only [hX₁_pos])
        (by linarith only [hMK1, hMv, hCfa1, hCz0])
    -- Actually factor `(Msc * MK + Cz) ≤ Msc * (MK + Cz)`
    have p3 : Msc * Mχ * X₁ * (MK + Cz) ≤ B0 :=
      hScale Msc Mχ X₁ (MK + Cz) (by positivity) (by positivity) hX₁_pos.le (by positivity)
        (by linarith only [hM1, hM2, hM3]) (by linarith only [hMχ1]) (by linarith only [hX₁_pos])
        (by linarith only [hMK1, hMv, hCfa1, hCz0])
    have : Mχ * X₁ * (Msc * MK + Cz) ≤ Msc * Mχ * X₁ * (MK + Cz) := by
      have : Msc * MK + Cz ≤ Msc * (MK + Cz) := by nlinarith only [hM1, hCz0]
      calc _ ≤ Mχ * X₁ * (Msc * (MK + Cz)) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    exact this.trans p3
  have hD_u : |dilOp ((y.state t).cutVu ν ρ χ F) x| ≤ Ctot * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by
    rw [hCtot_eq]
    exact hdil.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hD_le, hB0_pos]) hW0) h14_0)
  have hD_v : |dilOp ((y.state t).cutVv ν ρ χ T) x| ≤ Ctot * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by
    rw [hCtot_eq]
    exact hdil.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hD_le, hB0_pos]) hW0) h14_0)
  -- Check each term of `sourceGU_u'` and `sourceGU_v'` is `≤ 10 * B0 * (1 + (t - s₀)^{-1/2}) * (1 + x)^4`
  have hW14 : 0 ≤ (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := mul_nonneg hW0 h14_0
  have hB_W14 : ∀ c : ℝ, 0 ≤ c → c ≤ B0 → c ≤ B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 :=
    fun c hc hcB => hcB.trans (by
      rw [mul_assoc]; exact le_mul_of_one_le_right hB0_pos (one_le_mul_of_one_le_of_one_le hW h14))
  have hcD_le : Msc * (Mχ * X₁ * (Msc * MK + Cz)) ≤ B0 := by
    have : Msc * (Mχ * X₁ * (Msc * MK + Cz)) ≤ Msc ^ 2 * Mχ * X₁ * (MK + Cz) := by
      have h1' : Msc * MK + Cz ≤ Msc * (MK + Cz) := by nlinarith only [hM1, hCz0]
      calc _ ≤ Msc * (Mχ * X₁ * (Msc * (MK + Cz))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1' (by positivity)) (by positivity)
        _ = _ := by ring
    exact this.trans (hScale (Msc ^ 2) Mχ X₁ (MK + Cz) (by positivity) (by positivity) hX₁_pos.le (by positivity)
      (by linarith only [hM1, hM2, hM3]) (by linarith only [hMχ1]) (by linarith only [hX₁_pos])
      (by linarith only [hMK1, hMv, hCfa1, hCz0]))
  have hcomm_le : Msc ^ 2 * Mχ * MK + 2 * Msc * Mχ * Cz ≤ 3 * B0 := by
    have p1 : Msc ^ 2 * Mχ * 1 * MK ≤ B0 :=
      hScale (Msc ^ 2) Mχ 1 MK (by positivity) (by positivity) zero_le_one (by positivity)
        (by linarith only [hM1, hM2, hM3]) (by linarith only [hMχ1]) (by linarith only [hX₁_pos])
        (by linarith only [hMK1, hMv, hCfa1, hCz0])
    have p2 : Msc * Mχ * 1 * Cz ≤ B0 :=
      hScale Msc Mχ 1 Cz (by positivity) (by positivity) zero_le_one hCz0
        (by linarith only [hM1, hM2, hM3]) (by linarith only [hMχ1]) (by linarith only [hX₁_pos])
        (by linarith only [hMK1, hMv, hCfa1, hCz0])
    linarith only [p1, p2]
  have hM2Cfa : Msc ^ 2 * Cfa ≤ B0 := by
    simpa only [mul_one] using hScale (Msc ^ 2) 1 1 Cfa (by positivity) zero_le_one zero_le_one (by positivity)
      (by linarith only [hM1, hM2, hM3]) (by linarith only [hMχ1]) (by linarith only [hX₁_pos])
      (by linarith only [hMK1, hMv, hCfa1, hCz0])
  have hM3χCfa : Msc ^ 2 * (1 + Mχ) * Cfa ≤ B0 := by
    simpa only [mul_one] using hScale (Msc ^ 2) (1 + Mχ) 1 Cfa (by positivity) (by positivity) zero_le_one (by positivity)
      (by linarith only [hM1, hM2, hM3]) (by linarith only [hMχ1]) (by linarith only [hX₁_pos])
      (by linarith only [hMK1, hMv, hCfa1, hCz0])
  have hMχ_CfaMK : Mχ * Msc * (Cfa + MK) ≤ B0 := by
    have : Mχ * Msc * (Cfa + MK) = Msc * Mχ * 1 * (Cfa + MK) := by ring
    rw [this]
    exact hScale Msc Mχ 1 (Cfa + MK) (by positivity) (by positivity) zero_le_one (by positivity)
      (by linarith only [hM1, hM2, hM3]) (by linarith only [hMχ1]) (by linarith only [hX₁_pos])
      (by linarith only [hMK1, hMv, hCfa1, hCz0])
  have hMK_B : MK ≤ B0 := by
    simpa only [one_mul] using hScale 1 1 1 MK zero_le_one zero_le_one zero_le_one (by positivity)
      (by linarith only [hM1, hM2, hM3]) (by linarith only [hMχ1]) (by linarith only [hX₁_pos])
      (by linarith only [hMK1, hMv, hCfa1, hCz0])
  have hMMv_B : Msc * Mv ≤ B0 := by
    simpa only [mul_one] using hScale Msc 1 1 Mv (by positivity) zero_le_one zero_le_one hMv
      (by linarith only [hM1, hM2, hM3]) (by linarith only [hMχ1]) (by linarith only [hX₁_pos])
      (by linarith only [hMK1, hMv, hCfa1, hCz0])
  refine ⟨?_, ?_, hD_u, hD_v⟩
  · rw [hU_eq]
    have b1 : |y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x| ≤
        B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by
      rw [abs_mul]
      calc _ ≤ Msc * ((Mχ * X₁ * (Msc * MK + Cz)) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4) :=
            mul_le_mul hc_le hdil.1 (abs_nonneg _) (by positivity)
        _ = (Msc * (Mχ * X₁ * (Msc * MK + Cz))) * ((1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4) := by ring
        _ ≤ B0 * ((1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4) := mul_le_mul_of_nonneg_right hcD_le hW14
        _ = _ := by ring
    have b2 : |nonlinExpU ν ρ χ F T (y.state t) x| ≤ B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 :=
      hSupp_u.1.trans (hB_W14 MK (by positivity) hMK_B)
    have b3 : |χ ((y.state t).lam ρ * x) * (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x)| ≤
        B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by
      calc _ ≤ (Mχ * Msc * (Cfa + MK)) * (1 + x) ^ 4 := hSupp_u.2.1
        _ ≤ B0 * (1 + x) ^ 4 := mul_le_mul_of_nonneg_right hMχ_CfaMK h14_0
        _ ≤ B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h14_0 hW) hB0_pos
    have b4 : |(y.state t).mu ν * (y.state t).cutVu ν ρ χ F x| ≤
        B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by
      rw [abs_mul]
      exact (mul_le_mul hμ_le (hV_bd t ht_S x hx).1 (abs_nonneg _) (by positivity)).trans
        (hB_W14 (Msc * Mv) (by positivity) hMMv_B)
    have b5 : |(y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x| ≤
        B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by
      rw [abs_mul, abs_mul]
      calc _ ≤ (Msc * Msc) * (Cfa * (1 + x) ^ 4) :=
            mul_le_mul (mul_le_mul hb_le he_le (abs_nonneg _) (by positivity)) hFaDotU (abs_nonneg _) (by positivity)
        _ = (Msc ^ 2 * Cfa) * (1 + x) ^ 4 := by ring
        _ ≤ B0 * (1 + x) ^ 4 := mul_le_mul_of_nonneg_right hM2Cfa h14_0
        _ ≤ B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h14_0 hW) hB0_pos
    have b6 : |(y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaU ν (y.β t) x| ≤
        3 * B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by
      rw [abs_mul, abs_mul]
      have h2he : |2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ| ≤ 3 * Msc := by
        have t1 := abs_sub (2 * derivWithin y.h (Icc s₀ S) t) ((y.state t).eps ν ρ)
        have h2dh : |2 * derivWithin y.h (Icc s₀ S) t| = 2 * |derivWithin y.h (Icc s₀ S) t| := by
          rw [abs_mul, abs_of_pos two_pos]
        linarith only [t1, h2dh, hdh_le, hε_le]
      calc _ ≤ (Msc * (3 * Msc)) * (Cfa * (1 + x) ^ 4) :=
            mul_le_mul (mul_le_mul hb_le h2he (abs_nonneg _) (by positivity)) hFaU (abs_nonneg _) (by positivity)
        _ = 3 * ((Msc ^ 2 * Cfa) * (1 + x) ^ 4) := by ring
        _ ≤ 3 * (B0 * (1 + x) ^ 4) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM2Cfa h14_0) (by norm_num)
        _ = 3 * B0 * 1 * (1 + x) ^ 4 := by ring
        _ ≤ 3 * B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by positivity)) h14_0
    have b7 : |ν * (((y.state t).lam ρ) ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x +
        2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x)| ≤
        3 * B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by
      calc _ ≤ (Msc ^ 2 * Mχ * MK + 2 * Msc * Mχ * Cz) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := hSupp_u.2.2
        _ ≤ (3 * B0) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_right hcomm_le hW0
        _ ≤ 3 * B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := le_mul_of_one_le_right (by positivity) h14
    have b8 : |(1 - χ ((y.state t).lam ρ * x)) * (y.cVelOn ν (Icc s₀ S) t * refFaU ν (y.β t) x +
        2 * (y.state t).mu ν * (y.state t).b * refF0U ν (y.β t) x)| ≤
        3 * B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by
      rw [abs_mul]
      have t1 := abs_add_le (y.cVelOn ν (Icc s₀ S) t * refFaU ν (y.β t) x)
        (2 * (y.state t).mu ν * (y.state t).b * refF0U ν (y.β t) x)
      have m1 : |y.cVelOn ν (Icc s₀ S) t * refFaU ν (y.β t) x| ≤ Msc ^ 2 * Cfa * (1 + x) ^ 4 := by
        rw [abs_mul]
        exact (mul_le_mul (hc_le.trans hM2) hFaU (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
      have m2 : |2 * (y.state t).mu ν * (y.state t).b * refF0U ν (y.β t) x| ≤ 2 * Msc ^ 2 * Cfa * (1 + x) ^ 4 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
        have : 2 * |(y.state t).mu ν| * |(y.state t).b| ≤ 2 * Msc ^ 2 := by
          have := mul_le_mul hμ_le hb_le (abs_nonneg _) (by positivity)
          linarith only [this, show Msc * Msc = Msc ^ 2 by ring]
        exact (mul_le_mul this hF0U (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
      calc _ ≤ (1 + Mχ) * (3 * Msc ^ 2 * Cfa * (1 + x) ^ 4) :=
            mul_le_mul h1mchi (by linarith only [t1, m1, m2]) (abs_nonneg _) (by positivity)
        _ = 3 * ((Msc ^ 2 * (1 + Mχ) * Cfa) * (1 + x) ^ 4) := by ring
        _ ≤ 3 * (B0 * (1 + x) ^ 4) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM3χCfa h14_0) (by norm_num)
        _ = 3 * B0 * 1 * (1 + x) ^ 4 := by ring
        _ ≤ 3 * B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by positivity)) h14_0
    rw [hCtot_eq]
    have hnn : 0 ≤ B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by positivity
    refine ((abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add
            ((abs_sub _ _).trans (add_le_add
              ((abs_add_le _ _).trans (add_le_add
                ((abs_add_le _ _).trans (add_le_add b1 b2)) b3)) b4)) b5)) b6)) b7)) b8)).trans ?_
    linarith only [hnn]
  · rw [hV_eq]
    have b1 : |y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x| ≤
        B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by
      rw [abs_mul]
      calc _ ≤ Msc * ((Mχ * X₁ * (Msc * MK + Cz)) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4) :=
            mul_le_mul hc_le hdil.2 (abs_nonneg _) (by positivity)
        _ = (Msc * (Mχ * X₁ * (Msc * MK + Cz))) * ((1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4) := by ring
        _ ≤ B0 * ((1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4) := mul_le_mul_of_nonneg_right hcD_le hW14
        _ = _ := by ring
    have b2 : |nonlinExpV ν ρ χ F T (y.state t) x| ≤ B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 :=
      hSupp_v.1.trans (hB_W14 MK (by positivity) hMK_B)
    have b3 : |χ ((y.state t).lam ρ * x) * ((y.state t).eps ν ρ * (y.state t).yh ν x -
        (y.state t).speedE ν ρ * refSdotV ν (y.β t) x)| ≤ 2 * B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by
      have h1' : Mχ * (Msc * MK) ≤ B0 := by
        have : Mχ * (Msc * MK) = Msc * Mχ * 1 * MK := by ring
        rw [this]
        exact hScale Msc Mχ 1 MK (by positivity) (by positivity) zero_le_one (by positivity)
          (by linarith only [hM1, hM2, hM3]) (by linarith only [hMχ1]) (by linarith only [hX₁_pos])
          (by linarith only [hMK1, hMv, hCfa1, hCz0])
      calc _ ≤ Mχ * (2 * Msc * MK) := hSupp_v.2.1
        _ = 2 * (Mχ * (Msc * MK)) := by ring
        _ ≤ 2 * B0 := by linarith only [h1']
        _ ≤ 2 * B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by
            have := hB_W14 B0 hB0_pos le_rfl; linarith only [this]
    have b4 : |(y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x| ≤
        B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by
      rw [abs_mul, abs_mul]
      calc _ ≤ (Msc * Msc) * (Cfa * (1 + x) ^ 4) :=
            mul_le_mul (mul_le_mul hb_le he_le (abs_nonneg _) (by positivity)) hFaDotV (abs_nonneg _) (by positivity)
        _ = (Msc ^ 2 * Cfa) * (1 + x) ^ 4 := by ring
        _ ≤ B0 * (1 + x) ^ 4 := mul_le_mul_of_nonneg_right hM2Cfa h14_0
        _ ≤ B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h14_0 hW) hB0_pos
    have b5 : |(y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaV ν (y.β t) x| ≤
        3 * B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by
      rw [abs_mul, abs_mul]
      have h2he : |2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ| ≤ 3 * Msc := by
        have t1 := abs_sub (2 * derivWithin y.h (Icc s₀ S) t) ((y.state t).eps ν ρ)
        have h2dh : |2 * derivWithin y.h (Icc s₀ S) t| = 2 * |derivWithin y.h (Icc s₀ S) t| := by
          rw [abs_mul, abs_of_pos two_pos]
        linarith only [t1, h2dh, hdh_le, hε_le]
      calc _ ≤ (Msc * (3 * Msc)) * (Cfa * (1 + x) ^ 4) :=
            mul_le_mul (mul_le_mul hb_le h2he (abs_nonneg _) (by positivity)) hFaV (abs_nonneg _) (by positivity)
        _ = 3 * ((Msc ^ 2 * Cfa) * (1 + x) ^ 4) := by ring
        _ ≤ 3 * (B0 * (1 + x) ^ 4) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM2Cfa h14_0) (by norm_num)
        _ = 3 * B0 * 1 * (1 + x) ^ 4 := by ring
        _ ≤ 3 * B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by positivity)) h14_0
    have b6 : |((y.state t).lam ρ) ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ T x +
        2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x| ≤
        3 * B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by
      calc _ ≤ (Msc ^ 2 * Mχ * MK + 2 * Msc * Mχ * Cz) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := hSupp_v.2.2
        _ ≤ (3 * B0) * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_right hcomm_le hW0
        _ ≤ 3 * B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := le_mul_of_one_le_right (by positivity) h14
    have b7 : |(1 - χ ((y.state t).lam ρ * x)) * (y.cVelOn ν (Icc s₀ S) t * refFaV ν (y.β t) x)| ≤
        B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by
      rw [abs_mul, abs_mul]
      calc _ ≤ (1 + Mχ) * (Msc * (Cfa * (1 + x) ^ 4)) :=
            mul_le_mul h1mchi (mul_le_mul hc_le hFaV (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
        _ ≤ (Msc ^ 2 * (1 + Mχ) * Cfa) * (1 + x) ^ 4 := by
            have : Msc * (1 + Mχ) * Cfa ≤ Msc ^ 2 * (1 + Mχ) * Cfa :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM2 (by positivity)) (by positivity)
            calc _ = (Msc * (1 + Mχ) * Cfa) * (1 + x) ^ 4 := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right this h14_0
        _ ≤ B0 * (1 + x) ^ 4 := mul_le_mul_of_nonneg_right hM3χCfa h14_0
        _ ≤ B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h14_0 hW) hB0_pos
    rw [hCtot_eq]
    have hnn : 0 ≤ B0 * (1 + (t - s₀) ^ (-(1 / 2 : ℝ))) * (1 + x) ^ 4 := by positivity
    refine ((abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add
              ((abs_add_le _ _).trans (add_le_add b1 b2)) b3)) b4)) b5)) b6)) b7)).trans ?_
    linarith only [hnn]


end DuhamelCore

end ThermoBlowup.Dyn.Final.D
