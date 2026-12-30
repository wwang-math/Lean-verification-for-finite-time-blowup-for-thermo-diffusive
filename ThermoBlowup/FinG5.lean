/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track G (Part 5): Initial State (`rc9:initialstate`, paper line 30528)

For `Φ : FinalData ν wPin` (`PF := Φ.PF`), this module completes **Track G3**:
1. **`initialState_part2ab_final`**: static initial modal norm bounds `(2a)` `y0FnNorm W(0) ≤ Δ₀ / 8`
   (using `uc8_familylemma_final_statement`, `IsMainsecBound`, `FinG1.frame_and_fast_norms_final`,
   `FinK5.ct17_norms_final`, `FinG5b.y0FnNorm_of_IsNegligible'_final`) and `(2b)`
   `x2Norm R(0) ≤ (1 / 2) * calS₀` (using `fiveMode_psiFn_phi` and `p < ν⁻¹ < 3/2 ⇒ (3p - 5)/4 < -1/8`).
2. **`initialState_part2d_final`**: initial phase-velocity bound `(2d)`
   `|derivWithin y.h (Icc 0 s₁) 0| ≤ (1 / 2) * Δ₀` under `ChartCtx + IsChartTrajOn'` alone (zero
   S12 defect!), combining `FinG5a.init_phase_eq_at_zero_final`, `FinG1.chart_part3_transversality_final`,
   `FinG2.bulkPhaseU_eq_expanded`/`bulkPhaseV_eq_expanded`, `FinG5c.sigmaFn_nonlinExp_init_bound`,
   `FinG5b.sigmaDotFn_bound_final`, and `FinG5b.sigmaFn_faDot_bound_final`.
3. **`initialStateInputs_final`**: literal `Dyn.VIIC.Need.InitialStateInputs Φ.PF ρ C χ` (both Part (1)
   and Part (2), taking ONLY `uc8_familylemma_final_statement Φ.PF ρ C χ` and
   `rc9_admissible_statement' Φ.PF ρ C χ`).
4. **`rc9_initialstate_final`**: literal `rc9_initialstate_final_statement Φ.PF ρ C χ` (`FinStmt2.lean`,
   producing `InitFormI0'`), and **`rc9_initialstate_primed_final`**: literal
   `rc9_initialstate_statement' Φ.PF ρ C χ`.
-/
import ThermoBlowup.FinG5c
import ThermoBlowup.DynVIIC10

open Real Set Filter Topology MeasureTheory Metric Complex
open scoped Real ContDiff Classical

namespace ThermoBlowup.Dyn.Final.G

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final ThermoBlowup.Dyn.PF
open ThermoBlowup.Dyn.V ThermoBlowup.Dyn.VIIA ThermoBlowup.Dyn.VIIB ThermoBlowup.Dyn.VIIC
open ThermoBlowup.Dyn.Final.K ThermoBlowup.Dyn.Final.M
open ThermoBlowup.Modes ThermoBlowup.Reg ThermoBlowup.Exact

/-! ### Section 1: Shared Static, Norm, and Congruence Helpers -/

section Helpers

private lemma posPoly_coeff0_le_eval_g5 (Q : PosPoly) {a : ℝ} (ha : 0 ≤ a) :
    Q.coeff 0 ≤ Q.eval a := by
  have h0 : Q.eval 0 = Q.coeff 0 := by
    unfold PosPoly.eval
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [zero_pow hk]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
  rw [← h0]; exact Q.eval_mono le_rfl ha

private lemma memLp_ouMeasure_of_sq_integrable {a : ℝ} {u : ℝ → ℝ}
    (hm : Measurable u) (hint : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0)) :
    MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) := by
  have hmeas : AEStronglyMeasurable (fun x => (u x : ℂ)) (ouMeasure a) :=
    (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  unfold ouMeasure
  rw [integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine hint.congr_fun (fun x _ => ?_) measurableSet_Ioi
  dsimp only
  rw [ENNReal.toReal_ofReal (ouW_pos a x).le, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, ouW_eq_gw, mul_comm]

private lemma integrableOn_sq_pair_of_memLp {a : ℝ} {u v : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) := by
  have h1 := integrableOn_sq_mul_gw_of_memLp hu
  have h2 := integrableOn_sq_mul_gw_of_memLp hv
  exact (h1.add h2).congr_fun (fun x _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi

private lemma memLp_phi_pair {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) :
    MemLp (fun x => (S.phiU i x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (S.phiV i x : ℂ)) 2 (ouMeasure a) ∧
    ContinuousOn (S.phiU i) (Ici 0) ∧ ContinuousOn (S.phiV i) (Ici 0) := by
  have ha : 0 < a := D.ha
  obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp (S.phi i).2
  have hf1 : (S.phi i : H2Space a).1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, p1⟩
  have hf2 : (S.phi i : H2Space a).2 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, p2⟩
  have hreal := S.hphi_real i
  have hae1 : (S.phi i : H2Space a).1 =ᵐ[ouMeasure a] fun x => (S.phiU i x : ℂ) := by
    filter_upwards [(ouRep_spec ha hf1).2.1, ouMeasure_ae_pos a] with x hx hpos
    rw [hx]
    apply Complex.ext
    · simp [FiveModeData.phiU, abs_of_nonneg hpos.le]
    · simp [(hreal x hpos.le).1]
  have hae2 : (S.phi i : H2Space a).2 =ᵐ[ouMeasure a] fun x => (S.phiV i x : ℂ) := by
    filter_upwards [(ouRep_spec ha hf2).2.1, ouMeasure_ae_pos a] with x hx hpos
    rw [hx]
    apply Complex.ext
    · simp [FiveModeData.phiV, abs_of_nonneg hpos.le]
    · simp [(hreal x hpos.le).2]
  have hc1 : ContinuousOn (S.phiU i) (Ici 0) := by
    have hc := Complex.continuous_re.comp_continuousOn (ouRep_spec ha hf1).1
    exact hc.congr fun x hx => by unfold FiveModeData.phiU; rw [abs_of_nonneg hx]; rfl
  have hc2 : ContinuousOn (S.phiV i) (Ici 0) := by
    have hc := Complex.continuous_re.comp_continuousOn (ouRep_spec ha hf2).1
    exact hc.congr fun x hx => by unfold FiveModeData.phiV; rw [abs_of_nonneg hx]; rfl
  exact ⟨(Lp.memLp (S.phi i : H2Space a).1).ae_eq hae1,
    (Lp.memLp (S.phi i : H2Space a).2).ae_eq hae2, hc1, hc2⟩

private lemma memLp_refFa_pair {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D)
    (hrep : ∀ x ≥ 0, ouRep D.ha (refColAt ν β a).1 x = (refFaU ν β x : ℂ) ∧
      ouRep D.ha (refColAt ν β a).2 x = (refFaV ν β x : ℂ)) :
    MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure a) ∧
    ContinuousOn (refFaU ν β) (Ici 0) ∧ ContinuousOn (refFaV ν β) (Ici 0) := by
  have ha : 0 < a := D.ha
  obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp S.hFa_dom
  have hf1 : (refColAt ν β a).1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, p1⟩
  have hf2 : (refColAt ν β a).2 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, p2⟩
  have hae1 : (refColAt ν β a).1 =ᵐ[ouMeasure a] fun x => (refFaU ν β x : ℂ) := by
    filter_upwards [(ouRep_spec ha hf1).2.1, ouMeasure_ae_pos a] with x hx hpos
    rw [hx, (hrep x hpos.le).1]
  have hae2 : (refColAt ν β a).2 =ᵐ[ouMeasure a] fun x => (refFaV ν β x : ℂ) := by
    filter_upwards [(ouRep_spec ha hf2).2.1, ouMeasure_ae_pos a] with x hx hpos
    rw [hx, (hrep x hpos.le).2]
  have hc1 : ContinuousOn (refFaU ν β) (Ici 0) :=
    (Complex.continuous_re.comp_continuousOn (ouRep_spec ha hf1).1).congr fun x hx => by
      simp [(hrep x hx).1]
  have hc2 : ContinuousOn (refFaV ν β) (Ici 0) :=
    (Complex.continuous_re.comp_continuousOn (ouRep_spec ha hf2).1).congr fun x hx => by
      simp [(hrep x hx).2]
  exact ⟨(Lp.memLp (refColAt ν β a).1).ae_eq hae1,
    (Lp.memLp (refColAt ν β a).2).ae_eq hae2, hc1, hc2⟩

private lemma memLp_refSdot_and_F0 {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    ∃ β₁ : ℝ, ∀ β ≥ β₁,
      let a := refA ν β
      MemLp (fun x => (refF0U ν β x : ℂ)) 2 (ouMeasure a) ∧
      MemLp (fun x => (refF0V ν β x : ℂ)) 2 (ouMeasure a) ∧
      MemLp (fun x => (refSdotU ν β x : ℂ)) 2 (ouMeasure a) ∧
      MemLp (fun x => (refSdotV ν β x : ℂ)) 2 (ouMeasure a) := by
  obtain ⟨_, _, βF0, hF0⟩ := F0_family canonColdFamily
  obtain ⟨_, _, βWd, hWd⟩ := Wdot_family canonColdFamily
  obtain ⟨βm, hm⟩ := measurable_refSdot hν
  obtain ⟨βst, hst⟩ := steady_profile_family canonColdFamily
  refine ⟨max (max βF0 βWd) (max (βm + 1) βst), fun β hge => ?_⟩
  have hβF0 : βF0 ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hge
  have hβWd : βWd ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hge
  have hβm : βm < β := lt_of_lt_of_le (lt_add_one _) (((le_max_left _ _).trans (le_max_right _ _)).trans hge)
  have hβst : βst ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hge
  obtain ⟨hF0_int1, hF0_int2, _⟩ := hF0 β hβF0 ν hν
  obtain ⟨hWd_int, _⟩ := hWd β hβWd ν hν
  obtain ⟨hmU, hmV⟩ := hm β hβm
  have hSP := hst β hβst ν hν
  have hν0 : 0 < ν := by linarith [hν.1]
  have hf_cont : Continuous (refF0U ν β) :=
    continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).1.continuousAt
  have heqF0 : EqOn (fun x => refF0U ν β x ^ 2 * gw (refA ν β) x)
      (fun x => asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ^ 2 *
        gw (mZero canonK canonK' β ν).2.2.2.1 x) (Ioi 0) := fun x hx => by
    have hx0 : 0 ≤ x := le_of_lt hx
    simp only [refF0U, profF, refA, famA, abs_of_nonneg hx0]
  have heqSU : EqOn (fun x => refSdotU ν β x ^ 2 * gw (refA ν β) x)
      (fun x => (β * deriv (fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x) β) ^ 2 *
        gw (mZero canonK canonK' β ν).2.2.2.1 x) (Ioi 0) := fun x hx => by
    have hx0 : 0 ≤ x := le_of_lt hx
    have hfun : (fun β' => profF ν β' x) =
        fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
      funext β'; unfold profF; rw [abs_of_nonneg hx0]
    simp only [refSdotU, refDot, refA, famA, hfun]
  have heqSV : EqOn (fun x => refSdotV ν β x ^ 2 * gw (refA ν β) x)
      (fun x => (β * deriv (fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x) β) ^ 2 *
        gw (mZero canonK canonK' β ν).2.2.2.1 x) (Ioi 0) := fun x hx => by
    have hx0 : 0 ≤ x := le_of_lt hx
    have hfun : (fun β' => profW ν β' x) =
        fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
      funext β'; unfold profW; rw [abs_of_nonneg hx0]
    simp only [refSdotV, refDot, refA, famA, hfun]
  refine ⟨memLp_ouMeasure_of_sq_integrable hf_cont.measurable
      (IntegrableOn.congr_fun hF0_int1 heqF0.symm measurableSet_Ioi),
    ?_,
    memLp_ouMeasure_of_sq_integrable hmU
      (IntegrableOn.congr_fun hF0_int2 heqSU.symm measurableSet_Ioi),
    memLp_ouMeasure_of_sq_integrable hmV
      (IntegrableOn.congr_fun hWd_int heqSV.symm measurableSet_Ioi)⟩
  change MemLp (fun _ : ℝ => (0 : ℂ)) 2 (ouMeasure (refA ν β))
  exact MemLp.zero

private lemma memLp_real_const_mul {a : ℝ} (c : ℝ) {u : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a)) :
    MemLp (fun x => ((c * u x : ℝ) : ℂ)) 2 (ouMeasure a) := by
  have heq : (fun x => ((c * u x : ℝ) : ℂ)) = fun x => (c : ℂ) * (u x : ℂ) := by
    funext x; push_cast; rfl
  rw [heq]; exact hu.const_mul (c : ℂ)

private lemma memLp_real_add {a : ℝ} {u v : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    MemLp (fun x => ((u x + v x : ℝ) : ℂ)) 2 (ouMeasure a) := by
  have heq : (fun x => ((u x + v x : ℝ) : ℂ)) = fun x => (u x : ℂ) + (v x : ℂ) := by
    funext x; push_cast; rfl
  rw [heq]; exact hu.add hv

private lemma memLp_real_sub {a : ℝ} {u v : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    MemLp (fun x => ((u x - v x : ℝ) : ℂ)) 2 (ouMeasure a) := by
  have heq : (fun x => ((u x - v x : ℝ) : ℂ)) = fun x => (u x : ℂ) - (v x : ℂ) := by
    funext x; push_cast; rfl
  rw [heq]; exact hu.sub hv

private lemma integrableOn_sqrtE_mul_sq {a P : ℝ} {E u : ℝ → ℝ}
    (hE_cont : ContinuousOn E (Ici 0)) (hE_nn : ∀ x ≥ 0, 0 ≤ E x)
    (hE_le : ∀ x ≥ 0, E x ≤ 2 * P ^ 2)
    (hu_cont : ContinuousOn u (Ici 0))
    (hu_mem : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a)) :
    IntegrableOn (fun x => (√(E x) * u x) ^ 2 * gw a x) (Ioi 0) := by
  have hdom : IntegrableOn (fun x => (2 * P ^ 2) * (u x ^ 2 * gw a x)) (Ioi 0) :=
    (integrableOn_sq_mul_gw_of_memLp hu_mem).const_mul (2 * P ^ 2)
  have hmeas : AEStronglyMeasurable (fun x => (√(E x) * u x) ^ 2 * gw a x)
      (volume.restrict (Ioi 0)) := by
    have hgw : Continuous (gw a) := by
      unfold gw
      exact Real.continuous_exp.comp (((continuous_const.mul (continuous_pow 2)).neg).div_const 2)
    exact ((((Real.continuous_sqrt.comp_continuousOn (hE_cont.mono Ioi_subset_Ici_self)).mul
      (hu_cont.mono Ioi_subset_Ici_self)).pow 2).mul hgw.continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 ≤ x := le_of_lt hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le),
    mul_pow, Real.sq_sqrt (hE_nn x hx0)]
  have h1 := mul_le_mul_of_nonneg_right (hE_le x hx0) (mul_nonneg (sq_nonneg (u x)) (gw_pos a x).le)
  linarith only [h1]

private lemma y0FnNorm_add_le_g5 {a P M : ℝ} {E u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (ha0 : 0 < a) (hP1 : 1 ≤ P) (hM0 : 0 ≤ M) (hxMm0 : 0 ≤ cutPoint (-M) P)
    (hEc : ContinuousOn E (Ici 0))
    (hu₁ : ContinuousOn u₁ (Ici 0)) (hv₁ : ContinuousOn v₁ (Ici 0))
    (hu₂ : ContinuousOn u₂ (Ici 0)) (hv₂ : ContinuousOn v₂ (Ici 0))
    (hi₁ : IntegrableOn (fun x => (√(E x) * u₁ x) ^ 2 * gw a x) (Ioi 0))
    (hi₂ : IntegrableOn (fun x => (√(E x) * u₂ x) ^ 2 * gw a x) (Ioi 0)) :
    y0FnNorm a P M E (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) ≤
      y0FnNorm a P M E u₁ v₁ + y0FnNorm a P M E u₂ v₂ := by
  have hP0 : 0 < P := by linarith only [hP1]
  have hstrip_eq : stripSet P M = Icc (cutPoint (-M) P) (cutPoint M P) := stripSet_eq_Icc hP0 hxMm0
  have hcut_le : cutPoint (-M) P ≤ cutPoint M P := cutPoint_mono hP1 (by linarith only [hM0])
  have hsub0 : Icc (cutPoint (-M) P) (cutPoint M P) ⊆ Ici (0 : ℝ) := fun x hx => le_trans hxMm0 hx.1
  have hbdd1 : BddAbove ((fun x => max |u₁ x| |v₁ x|) '' stripSet P M) := by
    rw [hstrip_eq]
    exact (isCompact_Icc.image_of_continuousOn ((hu₁.abs.sup hv₁.abs).mono hsub0)).bddAbove
  have hbdd2 : BddAbove ((fun x => max |u₂ x| |v₂ x|) '' stripSet P M) := by
    rw [hstrip_eq]
    exact (isCompact_Icc.image_of_continuousOn ((hu₂.abs.sup hv₂.abs).mono hsub0)).bddAbove
  have hsup : stripSupFn P M (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) ≤
      stripSupFn P M u₁ v₁ + stripSupFn P M u₂ v₂ := by
    unfold stripSupFn
    have hne : ((fun x => max |u₁ x + u₂ x| |v₁ x + v₂ x|) '' stripSet P M).Nonempty := by
      rw [hstrip_eq]; exact ⟨_, ⟨cutPoint (-M) P, left_mem_Icc.mpr hcut_le, rfl⟩⟩
    apply csSup_le hne
    rintro _ ⟨x, hx, rfl⟩
    have h1 : max |u₁ x| |v₁ x| ≤ sSup ((fun x => max |u₁ x| |v₁ x|) '' stripSet P M) :=
      le_csSup hbdd1 ⟨x, hx, rfl⟩
    have h2 : max |u₂ x| |v₂ x| ≤ sSup ((fun x => max |u₂ x| |v₂ x|) '' stripSet P M) :=
      le_csSup hbdd2 ⟨x, hx, rfl⟩
    have hu : |u₁ x + u₂ x| ≤ max |u₁ x| |v₁ x| + max |u₂ x| |v₂ x| :=
      (abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    have hv : |v₁ x + v₂ x| ≤ max |u₁ x| |v₁ x| + max |u₂ x| |v₂ x| :=
      (abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
    exact (max_le hu hv).trans (add_le_add h1 h2)
  have hxn : xNorm a (fun x => √(E x) * (u₁ x + u₂ x)) ≤
      xNorm a (fun x => √(E x) * u₁ x) + xNorm a (fun x => √(E x) * u₂ x) := by
    have h1 : IntegrableOn (fun x => ((√(E x) * u₁ x) ^ 2 + (0 : ℝ) ^ 2) * gw a x) (Ioi 0) :=
      hi₁.congr_fun (fun x _ => by ring) measurableSet_Ioi
    have h2 : IntegrableOn (fun x => ((√(E x) * u₂ x) ^ 2 + (0 : ℝ) ^ 2) * gw a x) (Ioi 0) :=
      hi₂.congr_fun (fun x _ => by ring) measurableSet_Ioi
    have hgw : Continuous (gw a) := by
      unfold gw
      exact Real.continuous_exp.comp (((continuous_const.mul (continuous_pow 2)).neg).div_const 2)
    have hsum_meas : AEStronglyMeasurable
        (fun x => ((√(E x) * u₁ x + √(E x) * u₂ x) ^ 2 + ((0 : ℝ) + 0) ^ 2) * gw a x)
        (volume.restrict (Ioi 0)) := by
      have hc1 := (Real.continuous_sqrt.comp_continuousOn (hEc.mono Ioi_subset_Ici_self)).mul
        (hu₁.mono Ioi_subset_Ici_self)
      have hc2 := (Real.continuous_sqrt.comp_continuousOn (hEc.mono Ioi_subset_Ici_self)).mul
        (hu₂.mono Ioi_subset_Ici_self)
      exact ((((hc1.add hc2).pow 2).add continuousOn_const).mul
        hgw.continuousOn).aestronglyMeasurable measurableSet_Ioi
    have hsum_int : IntegrableOn
        (fun x => ((√(E x) * u₁ x + √(E x) * u₂ x) ^ 2 + ((0 : ℝ) + 0) ^ 2) * gw a x) (Ioi 0) := by
      refine ((hi₁.const_mul 2).add (hi₂.const_mul 2)).mono' hsum_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)]
      have hsq : (√(E x) * u₁ x + √(E x) * u₂ x) ^ 2 + (0 + 0) ^ 2 ≤
          2 * (√(E x) * u₁ x) ^ 2 + 2 * (√(E x) * u₂ x) ^ 2 := by
        nlinarith only [sq_nonneg (√(E x) * u₁ x - √(E x) * u₂ x)]
      have hmul := mul_le_mul_of_nonneg_right hsq (gw_pos a x).le
      simp only [Pi.add_apply]; linarith only [hmul]
    have htri := x2Norm_add_le h1 h2 hsum_int
    have hL : xNorm a (fun x => √(E x) * (u₁ x + u₂ x)) =
        x2Norm a (fun x => √(E x) * u₁ x + √(E x) * u₂ x) (fun _ => (0 : ℝ) + 0) := by
      unfold xNorm x2Norm; congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_; ring
    have hR1 : x2Norm a (fun x => √(E x) * u₁ x) (fun _ => 0) = xNorm a (fun x => √(E x) * u₁ x) := by
      unfold xNorm x2Norm; congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_; ring
    have hR2 : x2Norm a (fun x => √(E x) * u₂ x) (fun _ => 0) = xNorm a (fun x => √(E x) * u₂ x) := by
      unfold xNorm x2Norm; congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_; ring
    rw [hL, ← hR1, ← hR2]; exact htri
  unfold y0FnNorm
  have har : 0 ≤ a ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg ha0.le _
  have hmul := mul_le_mul_of_nonneg_left hxn har
  linarith only [hsup, hmul]

private lemma y0FnNorm_congr_Ici {a P M : ℝ} {E u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hP0 : 0 < P) (hxMm0 : 0 ≤ cutPoint (-M) P)
    (heqU : ∀ x ≥ 0, u₁ x = u₂ x) (heqV : ∀ x ≥ 0, v₁ x = v₂ x) :
    y0FnNorm a P M E u₁ v₁ = y0FnNorm a P M E u₂ v₂ := by
  unfold y0FnNorm stripSupFn xNorm
  congr 1
  · congr 1
    ext y
    simp only [Set.mem_image, stripSet_eq_Icc hP0 hxMm0]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx0 : 0 ≤ x := le_trans hxMm0 hx.1
      exact ⟨x, hx, by rw [heqU x hx0, heqV x hx0]⟩
    · rintro ⟨x, hx, rfl⟩
      have hx0 : 0 ≤ x := le_trans hxMm0 hx.1
      exact ⟨x, hx, by rw [heqU x hx0, heqV x hx0]⟩
  · apply congrArg (a ^ (-(1 / 4 : ℝ)) * ·)
    apply congrArg Real.sqrt
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    dsimp only
    rw [heqU x (le_of_lt hx)]

private lemma isPhysCutoff_deriv2_bdd {R : ℝ} (hR : 0 < R) {χ : ℝ → ℝ} (hχ : IsPhysCutoff R χ) :
    ∃ Cχ2 : ℝ, 1 ≤ Cχ2 ∧ ∀ t : ℝ, |deriv (deriv χ) t| ≤ Cχ2 := by
  have hc : Continuous (deriv (deriv χ)) := by
    have h := hχ.1.continuous_iteratedDeriv 2 (by simp)
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h
  have hcomp : IsCompact (Icc (-(2 * R)) (2 * R)) := isCompact_Icc
  have hne : (Icc (-(2 * R)) (2 * R)).Nonempty := ⟨0, by linarith only [hR], by linarith only [hR]⟩
  obtain ⟨t₀, _, ht₀⟩ := hcomp.exists_isMaxOn hne hc.abs.continuousOn
  refine ⟨max 1 |deriv (deriv χ) t₀|, le_max_left _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (-(2 * R)) (2 * R)
  · exact (ht₀ ht).trans (le_max_right _ _)
  · have hfar : 2 * R < |t| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h1 | h2
      · rw [abs_of_neg (by linarith only [hR, h1])]; linarith only [h1]
      · rw [abs_of_pos (by linarith only [hR, h2])]; linarith only [h2]
    have hev : deriv χ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hfar] with s hs
      have hs0 : χ =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with u hu
        exact hχ.2.2.2.2 u (le_of_lt hu)
      rw [hs0.deriv_eq, deriv_const]
    have hd0 : deriv (deriv χ) t = 0 := by rw [hev.deriv_eq, deriv_const]
    rw [hd0, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)

/-- Congruence of chart observables (including `InitFormI0'`) when `st.τ = 0` and `(F₁ 0, T₁ 0) = (F₂ 0, T₂ 0)`. -/
private lemma chartState_congr_tau_zero_g5 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    {F₁ T₁ F₂ T₂ : ℝ → ℝ → ℝ}
    (hF0 : ∀ X, F₁ 0 X = F₂ 0 X) (hT0 : ∀ X, T₁ 0 X = T₂ 0 X)
    (st : ChartState) (hτ : st.τ = 0) (hβ : βmin ≤ st.β) :
    st.cutVu ν ρ χ F₁ = st.cutVu ν ρ χ F₂ ∧
    st.cutVv ν ρ χ T₁ = st.cutVv ν ρ χ T₂ ∧
    st.augUu ν ρ χ F₁ = st.augUu ν ρ χ F₂ ∧
    st.augUv ν ρ χ T₁ = st.augUv ν ρ χ T₂ ∧
    (∀ i, st.modeQ PF ρ χ F₁ T₁ hβ i = st.modeQ PF ρ χ F₂ T₂ hβ i) ∧
    st.remRu PF ρ χ F₁ T₁ hβ = st.remRu PF ρ χ F₂ T₂ hβ ∧
    st.remRv PF ρ χ F₁ T₁ hβ = st.remRv PF ρ χ F₂ T₂ hβ ∧
    st.filtWu PF ρ χ F₁ T₁ hβ = st.filtWu PF ρ χ F₂ T₂ hβ ∧
    st.filtWv PF ρ χ F₁ T₁ hβ = st.filtWv PF ρ χ F₂ T₂ hβ ∧
    st.dPhaseG PF ρ χ F₁ T₁ hβ = st.dPhaseG PF ρ χ F₂ T₂ hβ ∧
    (∀ Ninit α₁ α₂ αf,
      InitFormI0' PF ρ C χ Ninit F₁ T₁ st hβ α₁ α₂ αf ↔
      InitFormI0' PF ρ C χ Ninit F₂ T₂ st hβ α₁ α₂ αf) := by
  have hVu : st.cutVu ν ρ χ F₁ = st.cutVu ν ρ χ F₂ := by
    funext x; simp only [ChartState.cutVu, ChartState.rawZu, hτ, hF0]
  have hVv : st.cutVv ν ρ χ T₁ = st.cutVv ν ρ χ T₂ := by
    funext x; simp only [ChartState.cutVv, ChartState.rawZv, hτ, hT0]
  have hUu : st.augUu ν ρ χ F₁ = st.augUu ν ρ χ F₂ := by
    funext x; simp only [ChartState.augUu, hVu]
  have hUv : st.augUv ν ρ χ T₁ = st.augUv ν ρ χ T₂ := by
    funext x; simp only [ChartState.augUv, hVv]
  have hQ : ∀ i, st.modeQ PF ρ χ F₁ T₁ hβ i = st.modeQ PF ρ χ F₂ T₂ hβ i := fun i => by
    simp only [ChartState.modeQ, hUu, hUv]
  have hRu : st.remRu PF ρ χ F₁ T₁ hβ = st.remRu PF ρ χ F₂ T₂ hβ := by
    funext x; simp only [ChartState.remRu, hUu, hQ]
  have hRv : st.remRv PF ρ χ F₁ T₁ hβ = st.remRv PF ρ χ F₂ T₂ hβ := by
    funext x; simp only [ChartState.remRv, hUv, hQ]
  have hWu : st.filtWu PF ρ χ F₁ T₁ hβ = st.filtWu PF ρ χ F₂ T₂ hβ := by
    funext x; simp only [ChartState.filtWu, hRu]
  have hWv : st.filtWv PF ρ χ F₁ T₁ hβ = st.filtWv PF ρ χ F₂ T₂ hβ := by
    funext x; simp only [ChartState.filtWv, hRv]
  have hdG : st.dPhaseG PF ρ χ F₁ T₁ hβ = st.dPhaseG PF ρ χ F₂ T₂ hβ := by
    simp only [ChartState.dPhaseG, hVu, hVv]
  have hI0 : ∀ Ninit α₁ α₂ αf,
      InitFormI0' PF ρ C χ Ninit F₁ T₁ st hβ α₁ α₂ αf ↔
      InitFormI0' PF ρ C χ Ninit F₂ T₂ st hβ α₁ α₂ αf := fun Ninit α₁ α₂ αf => by
    simp only [InitFormI0', hWu, hWv]
  exact ⟨hVu, hVv, hUu, hUv, hQ, hRu, hRv, hWu, hWv, hdG, hI0⟩

end Helpers

/-! ### Section 2: G3 Part (2a) & (2b) Static Initial Modal Norm Bounds -/

section Part2ab

set_option maxHeartbeats 1200000 in
/-- **G3 Part (2a) & (2b)**: static initial bounds
`y0FnNorm a₀ P₀ C.M (profEvalE ν β₀) Wu Wv ≤ Δ₀ / 8` and
`x2Norm a₀ Ru Rv ≤ (1 / 2) * calS₀`, taking ONLY `uc8_familylemma_final_statement Φ.PF ρ C χ`. -/
theorem initialState_part2ab_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hFam : uc8_familylemma_final_statement Φ.PF ρ C χ)
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹)
    (hχ : IsPhysCutoff C.R χ)
    (Ncent : PosPoly) (βcent : ℝ) (hMain : IsMainsecBound Φ.PF C Ncent βcent)
    (sc : ShootingConstants) (_hsc : sc.cuts = C)
    (hStepIII : ∀ a ≥ 0, Ncent.eval a * sc.Pf.recip a ≤ 1 / 4) :
    ∃ β2ab : ℝ, Φ.β₁ ≤ β2ab ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : Φ.β₁ ≤ β₀),
        β2ab ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        ∀ (α : Fin 4 → ℝ),
          InAlphaRange ρ sc.M0 sc.Pf sc.Pamp (refA ν β₀) (refP ν β₀) β₀ α →
          let Fconst := fun (_ : ℝ) X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X
          let Tconst := fun (_ : ℝ) X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X
          let y₀ := initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α
          let k₀ := pinFnAt wPin ν β₀
            (y₀.remRu Φ.PF ρ χ Fconst Tconst hβ₀) (y₀.remRv Φ.PF ρ χ Fconst Tconst hβ₀)
          let y₀m : ChartState := ⟨β₀, K₀, familyH0 Φ.PF β₀ hβ₀ α, k₀, 0⟩
          let a₀ := refA ν β₀
          let P₀ := refP ν β₀
          let Δ₀ := deltaScale sc.M0 ρ a₀ β₀
          let calS₀ := ambientS P₀ Δ₀
          y0FnNorm a₀ P₀ C.M (profEvalE ν β₀)
            (y₀m.filtWu Φ.PF ρ χ Fconst Tconst hβ₀) (y₀m.filtWv Φ.PF ρ χ Fconst Tconst hβ₀) ≤
              Δ₀ / 8 ∧
          x2Norm a₀ (y₀m.remRu Φ.PF ρ χ Fconst Tconst hβ₀)
            (y₀m.remRv Φ.PF ρ χ Fconst Tconst hβ₀) ≤ (1 / 2) * calS₀ := by
  have hν12 : 1 / 2 ≤ ν := Φ.hν1
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν12, hν2.le⟩
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  have hp_lt_32 : pExp ρ < 3 / 2 := by
    have hinv : ν⁻¹ < 3 / 2 := by
      rw [inv_lt_iff_one_lt_mul₀ hν0]; linarith only [hν1]
    linarith only [hpL, hinv]
  have hω0_pos : 0 < omega0 ρ := by unfold omega0; linarith only [hp1]
  let γR : ℝ := (5 - 3 * pExp ρ) / 4
  have hγR_pos : 0 < γR := by dsimp only [γR]; linarith only [hp_lt_32]
  have hM0_c0 : 0 < sc.M0.coeff 0 := sc.M0.pos_zero
  obtain ⟨_Nb, _Ninit, βfam, hβfam_min, hFam_on⟩ :=
    hFam hν1 hν2 hρ hpL hχ sc.M0 sc.Pf sc.Pamp sc.hPf1 sc.hPamp1
  obtain ⟨Nfr, βfr, _, hfr⟩ := frame_and_fast_norms_final Φ C
  obtain ⟨NFa, βFa, _, hFa⟩ := ct17_norms_final Φ C
  obtain ⟨Nneg, βneg, _, hneg_y0⟩ := y0FnNorm_of_IsNegligible'_final Φ hν1 hν2 C
  obtain ⟨βell, _, hell⟩ := refColAt_ouRep_and_ell_eq_one Φ.hwPin
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βst, hst⟩ := steady_profile_family canonColdFamily
  -- Asymptotic decay bounds for the subleading terms in (2a) and (2b)
  let Q1 : PosPoly := Nfr.smulPos 2 two_pos
  let Q2 : PosPoly := NFa.smulPos (sc.M0.coeff 0)⁻¹ (inv_pos.mpr hM0_c0)
  let Q3 : PosPoly := Nneg.smulPos (sc.M0.coeff 0)⁻¹ (inv_pos.mpr hM0_c0)
  let Q4 : PosPoly := Nfr.smulPos (2 * (sc.M0.coeff 0)⁻¹) (by positivity)
  let Q5 : PosPoly := PosPoly.const (sc.M0.coeff 0)⁻¹ (inv_pos.mpr hM0_c0)
  have ht1 := Q1.tendsto_eval_three_log_mul_rpow_neg hω0_pos
  have ht2 := Q2.tendsto_eval_three_log_mul_rpow_neg (show (0 : ℝ) < 7 by norm_num)
  have ht3 := Q3.tendsto_eval_three_log_mul_rpow_neg (show (0 : ℝ) < 5 by norm_num)
  have ht4 := Q4.tendsto_eval_three_log_mul_rpow_neg hγR_pos
  have ht5 := Q5.tendsto_eval_three_log_mul_rpow_neg (show (0 : ℝ) < 7 by norm_num)
  obtain ⟨βasy, hβasy⟩ := eventually_atTop.mp
    ((((ht1.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64))).and
       (ht2.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64)))).and
      ((ht3.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64))).and
       (ht4.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))))).and
      (ht5.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))))
  let βcut : ℝ := (4 * C.M + 2 * |innerC0| + 1) ^ 2 + 32
  let β2ab : ℝ := max (max (max (max Φ.β₁ βcent) (max βfam βfr)) (max (max βFa βneg) (max βell βcf)))
    (max (max βst βasy) βcut)
  refine ⟨β2ab,
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
    fun β₀ K₀ hβ₀ hge hKlo hKhi α hα => ?_⟩
  have hL := (le_max_left _ _).trans hge
  have hR := (le_max_right _ _).trans hge
  have hβ_cent : βcent ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hL)
  have hβ_fam : βfam ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hL)
  have hβ_fr : βfr ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hL)
  have hβ_Fa : βFa ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL)
  have hβ_neg : βneg ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL)
  have hβ_ell : βell ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hL)
  have hβ_cf : βcf ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hL)
  have hβ_st : βst ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hβ_asy : βasy ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hβ_cut : βcut ≤ β₀ := (le_max_right _ _).trans hR
  -- Local aliases (using `let`, never `set` on `FiveModeData`)
  let a₀ := refA ν β₀
  let P₀ := refP ν β₀
  let Δ₀ := deltaScale sc.M0 ρ a₀ β₀
  let calS₀ := ambientS P₀ Δ₀
  let S₀ := Φ.PF.five β₀ hβ₀
  let Fconst := fun (_ : ℝ) X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X
  let Tconst := fun (_ : ℝ) X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X
  let y₀ := initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α
  let k₀ := pinFnAt wPin ν β₀
    (y₀.remRu Φ.PF ρ χ Fconst Tconst hβ₀) (y₀.remRv Φ.PF ρ χ Fconst Tconst hβ₀)
  let y₀m : ChartState := ⟨β₀, K₀, familyH0 Φ.PF β₀ hβ₀ α, k₀, 0⟩
  have hProf := hMain.2 β₀ hβ₀ hβ_cent
  have ha1 : 1 ≤ a₀ := hProf.1
  have ha0 : 0 < a₀ := by linarith only [ha1]
  have ha_le : a₀ ≤ 3 * Real.log β₀ := hProf.2.1
  have hP_ge_β : β₀ ≤ P₀ := hProf.2.2.2.2.1
  have hP2 : 2 ≤ P₀ := hProf.2.2.2.2.2.1
  have hP0 : 0 < P₀ := by linarith only [hP2]
  have hP1 : 1 ≤ P₀ := by linarith only [hP2]
  have hβ32 : 32 ≤ β₀ := by
    have hsq : 0 ≤ (4 * C.M + 2 * |innerC0| + 1) ^ 2 := sq_nonneg _
    dsimp only [βcut] at hβ_cut; linarith only [hsq, hβ_cut]
  have hβpos : 0 < β₀ := by linarith only [hβ32]
  have hβ1 : 1 ≤ β₀ := by linarith only [hβ32]
  have hM0_ge : sc.M0.coeff 0 ≤ sc.M0.eval a₀ := posPoly_coeff0_le_eval_g5 sc.M0 ha0.le
  have hΔ0 : 0 < Δ₀ := mul_pos (sc.M0.eval_pos ha0.le) (Real.rpow_pos_of_pos hβpos _)
  have hPf_ge1 : 1 ≤ sc.Pf.eval a₀ := le_trans sc.hPf1 (posPoly_coeff0_le_eval_g5 sc.Pf ha0.le)
  have hPf_rec1 : sc.Pf.recip a₀ ≤ 1 := inv_le_one_of_one_le₀ hPf_ge1
  have hΔ_lo : sc.M0.coeff 0 * β₀ ^ (-(1 : ℝ)) ≤ Δ₀ := by
    have hpow : β₀ ^ (-(1 : ℝ)) ≤ β₀ ^ (1 - pExp ρ) :=
      Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hp_lt_32])
    calc sc.M0.coeff 0 * β₀ ^ (-(1 : ℝ))
        ≤ sc.M0.eval a₀ * β₀ ^ (1 - pExp ρ) :=
          mul_le_mul hM0_ge hpow (Real.rpow_nonneg hβpos.le _) (sc.M0.eval_pos ha0.le).le
      _ = Δ₀ := rfl
  have h1_le_c0inv_Δ : β₀ ^ (-(1 : ℝ)) ≤ (sc.M0.coeff 0)⁻¹ * Δ₀ := by
    have := mul_le_mul_of_nonneg_left hΔ_lo (inv_pos.mpr hM0_c0).le
    rwa [← mul_assoc, inv_mul_cancel₀ hM0_c0.ne', one_mul] at this
  have hcut_nn : 0 ≤ cutPoint (-C.M) P₀ := by
    unfold cutPoint
    have hsqrtP_pos : 0 < √P₀ := Real.sqrt_pos.mpr hP0
    have hlog_le : Real.log P₀ ≤ 2 * √P₀ := by
      have h1 : Real.log (√P₀) ≤ √P₀ - 1 := Real.log_le_sub_one_of_pos hsqrtP_pos
      have h2 : Real.log P₀ = 2 * Real.log (√P₀) := by
        rw [← Real.log_rpow hsqrtP_pos]; congr 1
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt hP0.le]
      linarith only [h1, h2]
    have hbd_sq : 4 * C.M + 2 * |innerC0| + 1 ≤ √P₀ := by
      have h1 : (4 * C.M + 2 * |innerC0| + 1) ^ 2 ≤ P₀ := by
        dsimp only [βcut] at hβ_cut; linarith only [hβ_cut, hP_ge_β]
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by linarith only [C.hM_pos, abs_nonneg innerC0])] at h2
    have hnum : C.M * Real.log P₀ + innerC0 ≤ P₀ := by
      have hinner : innerC0 ≤ |innerC0| := le_abs_self _
      have h1 : C.M * Real.log P₀ ≤ 2 * C.M * √P₀ := by
        have := mul_le_mul_of_nonneg_left hlog_le C.hM_pos.le; linarith only [this]
      have h2 : |innerC0| ≤ |innerC0| * √P₀ :=
        le_mul_of_one_le_right (abs_nonneg _) (by linarith only [hbd_sq, C.hM_pos, abs_nonneg innerC0])
      have h3 : (2 * C.M + |innerC0|) * √P₀ ≤ √P₀ * √P₀ :=
        mul_le_mul_of_nonneg_right (by linarith only [hbd_sq, C.hM_pos, abs_nonneg innerC0]) hsqrtP_pos.le
      rw [Real.mul_self_sqrt hP0.le] at h3
      linarith only [hinner, h1, h2, h3]
    have hdiv : (-C.M * Real.log P₀ - innerC0) / P₀ ≥ -1 := by
      rw [ge_iff_le, le_div_iff₀ hP0]; linarith only [hnum]
    linarith only [hdiv]
  -- Extract `hFam` facts at `(β₀, K₀, α)`
  have hfam_pt := (hFam_on β₀ K₀ hβ₀ hβ_fam hKlo hKhi).2.2.2.2.2.1 α hα
  let u0u := fun x => y₀m.augUu ν ρ χ Fconst x -
    (α 0 * S₀.phiU .frame1 x + α 1 * S₀.phiU .frame2 x +
      α 2 * S₀.phiU .fast x + α 3 * S₀.phiU .amp x)
  let u0v := fun x => y₀m.augUv ν ρ χ Tconst x -
    (α 0 * S₀.phiV .frame1 x + α 1 * S₀.phiV .frame2 x +
      α 2 * S₀.phiV .fast x + α 3 * S₀.phiV .amp x)
  let Qu0u := fun x => u0u x -
    S₀.psiFn .weak u0u u0v * S₀.phiU .weak x - S₀.psiFn .amp u0u u0v * S₀.phiU .amp x
  let Qu0v := fun x => u0v x -
    S₀.psiFn .weak u0u u0v * S₀.phiV .weak x - S₀.psiFn .amp u0u u0v * S₀.phiV .amp x
  have hu0_neg : IsNegligible' Φ.PF C β₀ u0u u0v := hfam_pt.2.2.2.1
  have hQu0_neg : IsNegligible' Φ.PF C β₀ Qu0u Qu0v := hfam_pt.2.2.2.2.1
  have hWu_eq := hfam_pt.2.2.2.2.2.2.1
  have hWv_eq := hfam_pt.2.2.2.2.2.2.2.1
  have hfr_pt := hfr β₀ hβ₀ hβ_fr
  have hFa_pt := hFa β₀ hβ₀ hβ_Fa
  have hQu0_y0 : y0FnNorm a₀ P₀ C.M (profEvalE ν β₀) Qu0u Qu0v ≤ Nneg.eval a₀ * P₀ ^ (-(6 : ℝ)) :=
    hneg_y0 β₀ hβ₀ hβ_neg Qu0u Qu0v hQu0_neg
  have hQu0_at0 := hQu0_neg.2.2 β₀ hβ₀ le_rfl
  have hQu0_memU : MemLp (fun x => (Qu0u x : ℂ)) 2 (ouMeasure a₀) := hQu0_at0.1
  have hQu0_memV : MemLp (fun x => (Qu0v x : ℂ)) 2 (ouMeasure a₀) := hQu0_at0.2.1
  have hQu0_bd0 : P₀ * |pinFnAt wPin ν β₀ Qu0u Qu0v| + √P₀ * x2Norm a₀ Qu0u Qu0v ≤ P₀ ^ (-C.H0) := by
    obtain ⟨_, _, hdom, hlam⟩ := hQu0_at0
    have h1 := (hlam a₀ ⟨by linarith only [ha0], by linarith only [ha0]⟩).2.2.2.2.2
    have hdiv1 : P₀ / P₀ = 1 := div_self hP0.ne'
    rw [hdiv1, Real.one_rpow, mul_one] at h1
    let res := (a₀ : ℂ) • (R10.toLpOU a₀ (fun x => (Qu0u x : ℂ)), R10.toLpOU a₀ (fun x => (Qu0v x : ℂ))) -
      S₀.artOp ⟨(R10.toLpOU a₀ (fun x => (Qu0u x : ℂ)), R10.toLpOU a₀ (fun x => (Qu0v x : ℂ))), hdom⟩
    let resU := fun x => (ouRep (Φ.PF.coupled β₀ hβ₀).ha res.1 |x|).re
    let resV := fun x => (ouRep (Φ.PF.coupled β₀ hβ₀).ha res.2 |x|).re
    have hprep_nn : 0 ≤ prepFnNorm a₀ P₀ C.H C.Jsp C.Kout resU resV := by
      unfold prepFnNorm prepNorm
      have h1' : 0 ≤ √P₀ * √(∫ x in Ioi (0 : ℝ), (resU x ^ 2 + resV x ^ 2) * gw a₀ x) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have h2' : 0 ≤ sSup ((fun x => |resU x| + |resV x|) '' Icc 0 3) :=
        Real.sSup_nonneg fun _ ⟨_, _, heq⟩ => by rw [← heq]; exact add_nonneg (abs_nonneg _) (abs_nonneg _)
      have hKout_nn : 0 ≤ C.Kout := by
        linarith only [C.hKout_eq, C.hKin_gt_prof, C.hH, abs_nonneg innerC0]
      have h3' : 0 ≤ sSup ((fun x => (1 + x) ^ (-C.Jsp) * |resU x|) ''
          Ici (1 + (C.Kout * Real.log P₀ - innerC0) / P₀)) :=
        Real.sSup_nonneg fun _ ⟨x, hx, heq⟩ => by
          rw [← heq]
          have hcut0 : 0 ≤ cutPoint C.Kout P₀ := by
            have h1'' : cutPoint (-C.M) P₀ ≤ cutPoint C.Kout P₀ :=
              cutPoint_mono hP1 (by linarith only [C.hM_pos, hKout_nn])
            linarith only [hcut_nn, h1'']
          have hx_ge : cutPoint C.Kout P₀ ≤ x := hx
          exact mul_nonneg (Real.rpow_nonneg (by linarith only [hcut0, hx_ge]) _) (abs_nonneg _)
      exact add_nonneg (add_nonneg h1' h2') (mul_nonneg (Real.rpow_nonneg hP0.le _) h3')
    linarith only [h1, hprep_nn]
  -- Continuity and `MemLp` of modes, `F_a`, `χ_j`, and `Qu0`
  have hφ1 := memLp_phi_pair S₀ .frame1
  have hφ2 := memLp_phi_pair S₀ .frame2
  have hφf := memLp_phi_pair S₀ .fast
  have hφa := memLp_phi_pair S₀ .amp
  have hFa_m := memLp_refFa_pair S₀ (hell S₀ hβ_ell).1
  have hCF := hcf β₀ hβ_cf ν hνI
  have hSP := hst β₀ hβ_st ν hνI
  have hE_cont : ContinuousOn (profEvalE ν β₀) (Ici 0) :=
    (Real.continuous_exp.comp
      (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.1.continuousAt)).continuousOn
  have hE_nn : ∀ x ≥ 0, 0 ≤ profEvalE ν β₀ x := fun x _ => (Real.exp_pos _).le
  have hE_le : ∀ x ≥ 0, profEvalE ν β₀ x ≤ 2 * P₀ ^ 2 := fun x _ => by
    unfold profEvalE
    have hd := hCF.hd0 x; change 0 ≤ refWmax canonK canonK' ν β₀ - profW ν β₀ x at hd
    exact (Real.exp_le_exp.mpr (by linarith only [hd])).trans hCF.hEmax
  have hchi_props : ∀ j : ModeIdx,
      MemLp (fun x => (S₀.chiU j x : ℂ)) 2 (ouMeasure a₀) ∧
      ContinuousOn (S₀.chiU j) (Ici 0) ∧ ContinuousOn (S₀.chiV j) (Ici 0) := fun j => by
    have hφj := memLp_phi_pair S₀ j
    refine ⟨memLp_real_sub hφj.1 (memLp_real_const_mul (S₀.pinCoeff j) hFa_m.1),
      hφj.2.2.1.sub (continuousOn_const.mul hFa_m.2.2.1),
      hφj.2.2.2.sub (continuousOn_const.mul hFa_m.2.2.2)⟩
  have hχ1 := hchi_props .frame1
  have hχ2 := hchi_props .frame2
  have hχf := hchi_props .fast
  -- Extract asymptotic inequalities
  obtain ⟨⟨⟨ha1_le, ha2_le⟩, ⟨ha3_le, ha4_le⟩⟩, ha5_le⟩ := hβasy β₀ hβ_asy
  constructor
  · -- **(2a)**: `y0FnNorm a₀ P₀ C.M (profEvalE ν β₀) (y₀m.filtWu) (y₀m.filtWv) ≤ Δ₀ / 8`
    let pQ := pinFnAt wPin ν β₀ Qu0u Qu0v
    let g1u := fun x => α 0 * S₀.chiU .frame1 x
    let g1v := fun x => α 0 * S₀.chiV .frame1 x
    let g2u := fun x => α 1 * S₀.chiU .frame2 x
    let g2v := fun x => α 1 * S₀.chiV .frame2 x
    let g3u := fun x => α 2 * S₀.chiU .fast x
    let g3v := fun x => α 2 * S₀.chiV .fast x
    let g4u := fun x => (-pQ) * refFaU ν β₀ x
    let g4v := fun x => (-pQ) * refFaV ν β₀ x
    have hW_u : ∀ x ≥ 0, y₀m.filtWu Φ.PF ρ χ Fconst Tconst hβ₀ x =
        (((g1u x + g2u x) + g3u x) + g4u x) + Qu0u x := fun x _ => by
      rw [hWu_eq x]; dsimp only [g1u, g2u, g3u, g4u, pQ]; unfold FiveModeData.chiU; ring
    have hW_v : ∀ x ≥ 0, y₀m.filtWv Φ.PF ρ χ Fconst Tconst hβ₀ x =
        (((g1v x + g2v x) + g3v x) + g4v x) + Qu0v x := fun x _ => by
      rw [hWv_eq x]; dsimp only [g1v, g2v, g3v, g4v, pQ]; unfold FiveModeData.chiV; ring
    have hg1m := memLp_real_const_mul (α 0) hχ1.1
    have hg2m := memLp_real_const_mul (α 1) hχ2.1
    have hg3m := memLp_real_const_mul (α 2) hχf.1
    have hg4m := memLp_real_const_mul (-pQ) hFa_m.1
    have hg1cU : ContinuousOn g1u (Ici 0) := continuousOn_const.mul hχ1.2.1
    have hg1cV : ContinuousOn g1v (Ici 0) := continuousOn_const.mul hχ1.2.2
    have hg2cU : ContinuousOn g2u (Ici 0) := continuousOn_const.mul hχ2.2.1
    have hg2cV : ContinuousOn g2v (Ici 0) := continuousOn_const.mul hχ2.2.2
    have hg3cU : ContinuousOn g3u (Ici 0) := continuousOn_const.mul hχf.2.1
    have hg3cV : ContinuousOn g3v (Ici 0) := continuousOn_const.mul hχf.2.2
    have hg4cU : ContinuousOn g4u (Ici 0) := continuousOn_const.mul hFa_m.2.2.1
    have hg4cV : ContinuousOn g4v (Ici 0) := continuousOn_const.mul hFa_m.2.2.2
    have hQcU : ContinuousOn Qu0u (Ici 0) := hQu0_neg.1.continuous.continuousOn
    have hQcV : ContinuousOn Qu0v (Ici 0) := hQu0_neg.2.1.continuous.continuousOn
    have hg12cU : ContinuousOn (fun x => g1u x + g2u x) (Ici 0) := hg1cU.add hg2cU
    have hg12cV : ContinuousOn (fun x => g1v x + g2v x) (Ici 0) := hg1cV.add hg2cV
    have hg123cU : ContinuousOn (fun x => (g1u x + g2u x) + g3u x) (Ici 0) := hg12cU.add hg3cU
    have hg123cV : ContinuousOn (fun x => (g1v x + g2v x) + g3v x) (Ici 0) := hg12cV.add hg3cV
    have hg1234cU : ContinuousOn (fun x => ((g1u x + g2u x) + g3u x) + g4u x) (Ici 0) := hg123cU.add hg4cU
    have hg1234cV : ContinuousOn (fun x => ((g1v x + g2v x) + g3v x) + g4v x) (Ici 0) := hg123cV.add hg4cV
    have hstep4 := y0FnNorm_add_le_g5 ha0 hP1 C.hM_pos.le hcut_nn hE_cont
      hg1234cU hg1234cV hQcU hQcV
      (integrableOn_sqrtE_mul_sq hE_cont hE_nn hE_le hg1234cU
        (memLp_real_add (memLp_real_add (memLp_real_add hg1m hg2m) hg3m) hg4m))
      (integrableOn_sqrtE_mul_sq hE_cont hE_nn hE_le hQcU hQu0_memU)
    have hstep3 := y0FnNorm_add_le_g5 ha0 hP1 C.hM_pos.le hcut_nn hE_cont
      hg123cU hg123cV hg4cU hg4cV
      (integrableOn_sqrtE_mul_sq hE_cont hE_nn hE_le hg123cU
        (memLp_real_add (memLp_real_add hg1m hg2m) hg3m))
      (integrableOn_sqrtE_mul_sq hE_cont hE_nn hE_le hg4cU hg4m)
    have hstep2 := y0FnNorm_add_le_g5 ha0 hP1 C.hM_pos.le hcut_nn hE_cont
      hg12cU hg12cV hg3cU hg3cV
      (integrableOn_sqrtE_mul_sq hE_cont hE_nn hE_le hg12cU (memLp_real_add hg1m hg2m))
      (integrableOn_sqrtE_mul_sq hE_cont hE_nn hE_le hg3cU hg3m)
    have hstep1 := y0FnNorm_add_le_g5 ha0 hP1 C.hM_pos.le hcut_nn hE_cont
      hg1cU hg1cV hg2cU hg2cV
      (integrableOn_sqrtE_mul_sq hE_cont hE_nn hE_le hg1cU hg1m)
      (integrableOn_sqrtE_mul_sq hE_cont hE_nn hE_le hg2cU hg2m)
    have htri : y0FnNorm a₀ P₀ C.M (profEvalE ν β₀)
        (y₀m.filtWu Φ.PF ρ χ Fconst Tconst hβ₀) (y₀m.filtWv Φ.PF ρ χ Fconst Tconst hβ₀) ≤
        |α 0| * y0FnNorm a₀ P₀ C.M (profEvalE ν β₀) (S₀.chiU .frame1) (S₀.chiV .frame1) +
        |α 1| * y0FnNorm a₀ P₀ C.M (profEvalE ν β₀) (S₀.chiU .frame2) (S₀.chiV .frame2) +
        |α 2| * y0FnNorm a₀ P₀ C.M (profEvalE ν β₀) (S₀.chiU .fast) (S₀.chiV .fast) +
        |pQ| * y0FnNorm a₀ P₀ C.M (profEvalE ν β₀) (refFaU ν β₀) (refFaV ν β₀) +
        y0FnNorm a₀ P₀ C.M (profEvalE ν β₀) Qu0u Qu0v := by
      rw [y0FnNorm_congr_Ici hP0 hcut_nn hW_u hW_v]
      have hs1 := y0FnNorm_const_mul (a := a₀) P₀ C.M (profEvalE ν β₀) (S₀.chiU .frame1) (S₀.chiV .frame1) (α 0)
      have hs2 := y0FnNorm_const_mul (a := a₀) P₀ C.M (profEvalE ν β₀) (S₀.chiU .frame2) (S₀.chiV .frame2) (α 1)
      have hs3 := y0FnNorm_const_mul (a := a₀) P₀ C.M (profEvalE ν β₀) (S₀.chiU .fast) (S₀.chiV .fast) (α 2)
      have hs4 := y0FnNorm_const_mul (a := a₀) P₀ C.M (profEvalE ν β₀) (refFaU ν β₀) (refFaV ν β₀) (-pQ)
      rw [abs_neg] at hs4
      dsimp only [g1u, g1v, g2u, g2v, g3u, g3v, g4u, g4v] at hstep1 hstep2 hstep3 hstep4
      linarith only [hstep1, hstep2, hstep3, hstep4, hs1, hs2, hs3, hs4]
    -- Bound each of the 5 terms
    have hP_negω : P₀ ^ (-omega0 ρ) ≤ β₀ ^ (-omega0 ρ) :=
      Real.rpow_le_rpow_of_nonpos hβpos hP_ge_β (by linarith only [hω0_pos])
    have hQ1_le : 2 * Nfr.eval a₀ * β₀ ^ (-omega0 ρ) ≤ 1 / 64 := by
      have hm := Q1.eval_mono ha0.le ha_le
      have h1 := (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hβpos.le _)).trans ha1_le
      dsimp only [Q1] at h1; rw [PosPoly.eval_smulPos] at h1; exact h1
    have ht_fr1 : |α 0| * y0FnNorm a₀ P₀ C.M (profEvalE ν β₀) (S₀.chiU .frame1) (S₀.chiV .frame1) ≤
        Δ₀ / 64 := by
      have hy := (hfr_pt.2.2.2.2.2.2.2.1 .frame1 (by simp [frameModes])).1
      rw [hfr_pt.1, abs_one, mul_one] at hy
      have hα0 : |α 0| ≤ 2 * (Δ₀ * β₀ ^ (-omega0 ρ)) := by
        have h1 := hα.1; unfold deltaFlat at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP_negω hΔ0.le) (by norm_num))
      have h1 := mul_le_mul hα0 hy (y0FnNorm_nonneg ha0 _ _ _ _ _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right hQ1_le hΔ0.le
      linarith only [h1, h2]
    have ht_fr2 : |α 1| * y0FnNorm a₀ P₀ C.M (profEvalE ν β₀) (S₀.chiU .frame2) (S₀.chiV .frame2) ≤
        Δ₀ / 64 := by
      have hy := (hfr_pt.2.2.2.2.2.2.2.1 .frame2 (by simp [frameModes])).1
      rw [hfr_pt.2.1, abs_one, mul_one] at hy
      have hα1 : |α 1| ≤ 2 * (Δ₀ * β₀ ^ (-omega0 ρ)) := by
        have h1 := hα.2.1; unfold deltaFlat at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP_negω hΔ0.le) (by norm_num))
      have h1 := mul_le_mul hα1 hy (y0FnNorm_nonneg ha0 _ _ _ _ _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right hQ1_le hΔ0.le
      linarith only [h1, h2]
    have ht_fast : |α 2| * y0FnNorm a₀ P₀ C.M (profEvalE ν β₀) (S₀.chiU .fast) (S₀.chiV .fast) ≤
        Δ₀ / 16 := by
      have hyf : y0FnNorm a₀ P₀ C.M (profEvalE ν β₀) (S₀.chiU .fast) (S₀.chiV .fast) ≤
          Ncent.eval a₀ * P₀ / 8 := by linarith only [hProf.2.2.2.2.2.2.2]
      have hPf_rec_nn : 0 ≤ sc.Pf.recip a₀ := (sc.Pf.recip_pos ha0.le).le
      have h1 := mul_le_mul hα.2.2.1 hyf (y0FnNorm_nonneg ha0 _ _ _ _ _) (by positivity)
      have heq : (2 * sc.Pf.recip a₀ * Δ₀ / P₀) * (Ncent.eval a₀ * P₀ / 8) =
          (1 / 4) * (Ncent.eval a₀ * sc.Pf.recip a₀) * Δ₀ := by field_simp [hP0.ne']; ring
      rw [heq] at h1
      have hS3 := hStepIII a₀ ha0.le
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS3 (by norm_num : (0 : ℝ) ≤ 1 / 4)) hΔ0.le
      linarith only [h1, h2]
    have ht_pin : |pQ| * y0FnNorm a₀ P₀ C.M (profEvalE ν β₀) (refFaU ν β₀) (refFaV ν β₀) ≤
        Δ₀ / 64 := by
      have hpQ : |pQ| ≤ P₀ ^ (-C.H0) / P₀ := by
        rw [le_div_iff₀' hP0]
        have hnn : 0 ≤ √P₀ * x2Norm a₀ Qu0u Qu0v := mul_nonneg (Real.sqrt_nonneg _) (x2Norm_nonneg _ _ _)
        linarith only [hQu0_bd0, hnn]
      have h1 := mul_le_mul hpQ hFa_pt.2.2 (y0FnNorm_nonneg ha0 _ _ _ _ _) (by positivity)
      have heq : (P₀ ^ (-C.H0) / P₀) * (NFa.eval a₀ * P₀) = NFa.eval a₀ * P₀ ^ (-C.H0) := by
        field_simp [hP0.ne']
      rw [heq] at h1
      have hPH0 : P₀ ^ (-C.H0) ≤ β₀ ^ (-(7 : ℝ)) * β₀ ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add hβpos]
        calc P₀ ^ (-C.H0) ≤ β₀ ^ (-C.H0) := Real.rpow_le_rpow_of_nonpos hβpos hP_ge_β (by linarith only [C.hH0])
          _ ≤ β₀ ^ (-(7 : ℝ) + -(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [C.hH0])
      have hQ2_le : (sc.M0.coeff 0)⁻¹ * NFa.eval a₀ * β₀ ^ (-(7 : ℝ)) ≤ 1 / 64 := by
        have hm := Q2.eval_mono ha0.le ha_le
        have h2 := (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hβpos.le _)).trans ha2_le
        dsimp only [Q2] at h2; rw [PosPoly.eval_smulPos] at h2; exact h2
      have h2 : NFa.eval a₀ * P₀ ^ (-C.H0) ≤ ((sc.M0.coeff 0)⁻¹ * NFa.eval a₀ * β₀ ^ (-(7 : ℝ))) * Δ₀ := by
        calc NFa.eval a₀ * P₀ ^ (-C.H0)
            ≤ NFa.eval a₀ * (β₀ ^ (-(7 : ℝ)) * ((sc.M0.coeff 0)⁻¹ * Δ₀)) :=
              mul_le_mul_of_nonneg_left (hPH0.trans (mul_le_mul_of_nonneg_left h1_le_c0inv_Δ
                (Real.rpow_nonneg hβpos.le _))) (NFa.eval_pos ha0.le).le
          _ = ((sc.M0.coeff 0)⁻¹ * NFa.eval a₀ * β₀ ^ (-(7 : ℝ))) * Δ₀ := by ring
      have h3 := mul_le_mul_of_nonneg_right hQ2_le hΔ0.le
      linarith only [h1, h2, h3]
    have ht_Qu0 : y0FnNorm a₀ P₀ C.M (profEvalE ν β₀) Qu0u Qu0v ≤ Δ₀ / 64 := by
      have hP6 : P₀ ^ (-(6 : ℝ)) ≤ β₀ ^ (-(5 : ℝ)) * β₀ ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add hβpos]
        calc P₀ ^ (-(6 : ℝ)) ≤ β₀ ^ (-(6 : ℝ)) := Real.rpow_le_rpow_of_nonpos hβpos hP_ge_β (by norm_num)
          _ = β₀ ^ (-(5 : ℝ) + -(1 : ℝ)) := by norm_num
      have hQ3_le : (sc.M0.coeff 0)⁻¹ * Nneg.eval a₀ * β₀ ^ (-(5 : ℝ)) ≤ 1 / 64 := by
        have hm := Q3.eval_mono ha0.le ha_le
        have h2 := (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hβpos.le _)).trans ha3_le
        dsimp only [Q3] at h2; rw [PosPoly.eval_smulPos] at h2; exact h2
      have h2 : Nneg.eval a₀ * P₀ ^ (-(6 : ℝ)) ≤ ((sc.M0.coeff 0)⁻¹ * Nneg.eval a₀ * β₀ ^ (-(5 : ℝ))) * Δ₀ := by
        calc Nneg.eval a₀ * P₀ ^ (-(6 : ℝ))
            ≤ Nneg.eval a₀ * (β₀ ^ (-(5 : ℝ)) * ((sc.M0.coeff 0)⁻¹ * Δ₀)) :=
              mul_le_mul_of_nonneg_left (hP6.trans (mul_le_mul_of_nonneg_left h1_le_c0inv_Δ
                (Real.rpow_nonneg hβpos.le _))) (Nneg.eval_pos ha0.le).le
          _ = ((sc.M0.coeff 0)⁻¹ * Nneg.eval a₀ * β₀ ^ (-(5 : ℝ))) * Δ₀ := by ring
      have h3 := mul_le_mul_of_nonneg_right hQ3_le hΔ0.le
      linarith only [hQu0_y0, h2, h3]
    linarith only [htri, ht_fr1, ht_fr2, ht_fast, ht_pin, ht_Qu0]
  · -- **(2b)**: `x2Norm a₀ (y₀m.remRu) (y₀m.remRv) ≤ (1 / 2) * calS₀`
    have hu0_at0 := hu0_neg.2.2 β₀ hβ₀ le_rfl
    have hu0_mU : MemLp (fun x => (u0u x : ℂ)) 2 (ouMeasure a₀) := hu0_at0.1
    have hu0_mV : MemLp (fun x => (u0v x : ℂ)) 2 (ouMeasure a₀) := hu0_at0.2.1
    have hm_t1U := memLp_real_const_mul (α 0) hφ1.1
    have hm_t1V := memLp_real_const_mul (α 0) hφ1.2.1
    have hm_t2U := memLp_real_const_mul (α 1) hφ2.1
    have hm_t2V := memLp_real_const_mul (α 1) hφ2.2.1
    have hm_t3U := memLp_real_const_mul (α 2) hφf.1
    have hm_t3V := memLp_real_const_mul (α 2) hφf.2.1
    have hm_t4U := memLp_real_const_mul (α 3) hφa.1
    have hm_t4V := memLp_real_const_mul (α 3) hφa.2.1
    have haug_u_eq : y₀m.augUu ν ρ χ Fconst = fun x =>
        u0u x + ((((α 0 * S₀.phiU .frame1 x + α 1 * S₀.phiU .frame2 x) +
          α 2 * S₀.phiU .fast x) + α 3 * S₀.phiU .amp x)) := by
      funext x; dsimp only [u0u]; ring
    have haug_v_eq : y₀m.augUv ν ρ χ Tconst = fun x =>
        u0v x + ((((α 0 * S₀.phiV .frame1 x + α 1 * S₀.phiV .frame2 x) +
          α 2 * S₀.phiV .fast x) + α 3 * S₀.phiV .amp x)) := by
      funext x; dsimp only [u0v]; ring
    have hpsi_eval : ∀ i : ModeIdx,
        S₀.psiFn i (y₀m.augUu ν ρ χ Fconst) (y₀m.augUv ν ρ χ Tconst) =
          S₀.psiFn i u0u u0v +
            α 0 * S₀.psiFn i (S₀.phiU .frame1) (S₀.phiV .frame1) +
            α 1 * S₀.psiFn i (S₀.phiU .frame2) (S₀.phiV .frame2) +
            α 2 * S₀.psiFn i (S₀.phiU .fast) (S₀.phiV .fast) +
            α 3 * S₀.psiFn i (S₀.phiU .amp) (S₀.phiV .amp) := fun i => by
      rw [haug_u_eq, haug_v_eq]
      rw [psiFn_add_of_memLp S₀ i hu0_mU hu0_mV
        (memLp_real_add (memLp_real_add (memLp_real_add hm_t1U hm_t2U) hm_t3U) hm_t4U)
        (memLp_real_add (memLp_real_add (memLp_real_add hm_t1V hm_t2V) hm_t3V) hm_t4V)]
      rw [psiFn_add_of_memLp S₀ i
        (memLp_real_add (memLp_real_add hm_t1U hm_t2U) hm_t3U)
        (memLp_real_add (memLp_real_add hm_t1V hm_t2V) hm_t3V) hm_t4U hm_t4V]
      rw [psiFn_add_of_memLp S₀ i (memLp_real_add hm_t1U hm_t2U) (memLp_real_add hm_t1V hm_t2V)
        hm_t3U hm_t3V]
      rw [psiFn_add_of_memLp S₀ i hm_t1U hm_t1V hm_t2U hm_t2V]
      rw [psiFn_smul_of_memLp S₀ i (α 0) hφ1.1 hφ1.2.1,
        psiFn_smul_of_memLp S₀ i (α 1) hφ2.1 hφ2.2.1,
        psiFn_smul_of_memLp S₀ i (α 2) hφf.1 hφf.2.1,
        psiFn_smul_of_memLp S₀ i (α 3) hφa.1 hφa.2.1]
      ring
    have hqw : y₀m.modeQ Φ.PF ρ χ Fconst Tconst hβ₀ .weak = S₀.psiFn .weak u0u u0v := by
      unfold ChartState.modeQ
      rw [hpsi_eval .weak, fiveMode_psiFn_phi S₀ .weak .frame1, fiveMode_psiFn_phi S₀ .weak .frame2,
        fiveMode_psiFn_phi S₀ .weak .fast, fiveMode_psiFn_phi S₀ .weak .amp]
      simp
    have hqa : y₀m.modeQ Φ.PF ρ χ Fconst Tconst hβ₀ .amp = S₀.psiFn .amp u0u u0v + α 3 := by
      unfold ChartState.modeQ
      rw [hpsi_eval .amp, fiveMode_psiFn_phi S₀ .amp .frame1, fiveMode_psiFn_phi S₀ .amp .frame2,
        fiveMode_psiFn_phi S₀ .amp .fast, fiveMode_psiFn_phi S₀ .amp .amp]
      simp
    have hR_eq : ∀ x > 0,
        y₀m.remRu Φ.PF ρ χ Fconst Tconst hβ₀ x =
          (((α 0 * S₀.phiU .frame1 x + α 1 * S₀.phiU .frame2 x) +
            α 2 * S₀.phiU .fast x) + Qu0u x) ∧
        y₀m.remRv Φ.PF ρ χ Fconst Tconst hβ₀ x =
          (((α 0 * S₀.phiV .frame1 x + α 1 * S₀.phiV .frame2 x) +
            α 2 * S₀.phiV .fast x) + Qu0v x) := fun x _ => by
      unfold ChartState.remRu ChartState.remRv
      rw [hqw, hqa]; dsimp only [Qu0u, Qu0v, u0u, u0v]; constructor <;> ring
    have htriR : x2Norm a₀ (y₀m.remRu Φ.PF ρ χ Fconst Tconst hβ₀)
        (y₀m.remRv Φ.PF ρ χ Fconst Tconst hβ₀) ≤
        |α 0| * x2Norm a₀ (S₀.phiU .frame1) (S₀.phiV .frame1) +
        |α 1| * x2Norm a₀ (S₀.phiU .frame2) (S₀.phiV .frame2) +
        |α 2| * x2Norm a₀ (S₀.phiU .fast) (S₀.phiV .fast) +
        x2Norm a₀ Qu0u Qu0v := by
      rw [x2Norm_congr_Ioi hR_eq]
      have h3 := x2Norm_add_le
        (integrableOn_sq_pair_of_memLp (memLp_real_add (memLp_real_add hm_t1U hm_t2U) hm_t3U)
          (memLp_real_add (memLp_real_add hm_t1V hm_t2V) hm_t3V))
        (integrableOn_sq_pair_of_memLp hQu0_memU hQu0_memV)
        (integrableOn_sq_pair_of_memLp (memLp_real_add (memLp_real_add (memLp_real_add hm_t1U hm_t2U) hm_t3U) hQu0_memU)
          (memLp_real_add (memLp_real_add (memLp_real_add hm_t1V hm_t2V) hm_t3V) hQu0_memV))
      have h2 := x2Norm_add_le
        (integrableOn_sq_pair_of_memLp (memLp_real_add hm_t1U hm_t2U) (memLp_real_add hm_t1V hm_t2V))
        (integrableOn_sq_pair_of_memLp hm_t3U hm_t3V)
        (integrableOn_sq_pair_of_memLp (memLp_real_add (memLp_real_add hm_t1U hm_t2U) hm_t3U)
          (memLp_real_add (memLp_real_add hm_t1V hm_t2V) hm_t3V))
      have h1 := x2Norm_add_le
        (integrableOn_sq_pair_of_memLp hm_t1U hm_t1V)
        (integrableOn_sq_pair_of_memLp hm_t2U hm_t2V)
        (integrableOn_sq_pair_of_memLp (memLp_real_add hm_t1U hm_t2U) (memLp_real_add hm_t1V hm_t2V))
      rw [x2Norm_smul, x2Norm_smul] at h1
      rw [x2Norm_smul] at h2
      linarith only [h1, h2, h3]
    have hΔ_le_S : Δ₀ ≤ calS₀ := by
      dsimp only [calS₀, ambientS]; linarith only [mul_nonneg hP0.le (sq_nonneg Δ₀)]
    have hPΔ2_le_S : P₀ * Δ₀ ^ 2 ≤ calS₀ := by
      dsimp only [calS₀, ambientS]; linarith only [hΔ0]
    -- Key frame scaling: `2 * Δb₀ * (Nfr * √P₀) ≤ (1 / 8) * (P₀ * Δ₀ ^ 2)` using `p < 3 / 2`!
    have hframe_key : 2 * deltaFlat ρ P₀ Δ₀ * (Nfr.eval a₀ * √P₀) ≤ (1 / 8) * (P₀ * Δ₀ ^ 2) := by
      have hQ4_le : 2 * (sc.M0.coeff 0)⁻¹ * Nfr.eval a₀ * β₀ ^ (-γR) ≤ 1 / 8 := by
        have hm := Q4.eval_mono ha0.le ha_le
        have h1 := (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hβpos.le _)).trans ha4_le
        dsimp only [Q4] at h1; rw [PosPoly.eval_smulPos] at h1; exact h1
      have hP_exp : P₀ ^ (-omega0 ρ) * √P₀ = P₀ ^ (-(1 / 2 : ℝ) - omega0 ρ) * P₀ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hP0,
          show P₀ ^ (-(1 / 2 : ℝ) - omega0 ρ) * P₀ = P₀ ^ (-(1 / 2 : ℝ) - omega0 ρ) * P₀ ^ (1 : ℝ) by
            rw [Real.rpow_one], ← Real.rpow_add hP0]
        congr 1; ring
      have hP_le_β : P₀ ^ (-(1 / 2 : ℝ) - omega0 ρ) ≤ β₀ ^ (-(1 / 2 : ℝ) - omega0 ρ) :=
        Real.rpow_le_rpow_of_nonpos hβpos hP_ge_β (by linarith only [hω0_pos])
      have hβ_pow : β₀ ^ (-(1 / 2 : ℝ) - omega0 ρ) * β₀ ^ (pExp ρ - 1) = β₀ ^ (-γR) := by
        rw [← Real.rpow_add hβpos]; congr 1; unfold omega0; dsimp only [γR]; ring
      have hΔ_inv : Δ₀⁻¹ ≤ (sc.M0.coeff 0)⁻¹ * β₀ ^ (pExp ρ - 1) := by
        dsimp only [Δ₀, deltaScale]
        rw [mul_inv, ← Real.rpow_neg hβpos.le, show -(1 - pExp ρ) = pExp ρ - 1 by ring]
        exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (sc.M0.eval_pos ha0.le) hM0_c0).mpr hM0_ge)
          (Real.rpow_nonneg hβpos.le _)
      have hNfr_nn : 0 ≤ Nfr.eval a₀ := (Nfr.eval_pos ha0.le).le
      have hprod : 2 * Nfr.eval a₀ * P₀ ^ (-(1 / 2 : ℝ) - omega0 ρ) * Δ₀⁻¹ ≤ 1 / 8 := by
        calc 2 * Nfr.eval a₀ * P₀ ^ (-(1 / 2 : ℝ) - omega0 ρ) * Δ₀⁻¹
            ≤ 2 * Nfr.eval a₀ * β₀ ^ (-(1 / 2 : ℝ) - omega0 ρ) * ((sc.M0.coeff 0)⁻¹ * β₀ ^ (pExp ρ - 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hP_le_β (by positivity)) hΔ_inv
                (inv_nonneg.mpr hΔ0.le) (by positivity)
          _ = 2 * (sc.M0.coeff 0)⁻¹ * Nfr.eval a₀ * (β₀ ^ (-(1 / 2 : ℝ) - omega0 ρ) * β₀ ^ (pExp ρ - 1)) := by ring
          _ = 2 * (sc.M0.coeff 0)⁻¹ * Nfr.eval a₀ * β₀ ^ (-γR) := by rw [hβ_pow]
          _ ≤ 1 / 8 := hQ4_le
      have hlhs : 2 * deltaFlat ρ P₀ Δ₀ * (Nfr.eval a₀ * √P₀) =
          (2 * Nfr.eval a₀ * P₀ ^ (-(1 / 2 : ℝ) - omega0 ρ) * Δ₀⁻¹) * (P₀ * Δ₀ ^ 2) := by
        unfold deltaFlat
        have h1 : 2 * (Δ₀ * P₀ ^ (-omega0 ρ)) * (Nfr.eval a₀ * √P₀) =
            2 * Nfr.eval a₀ * (P₀ ^ (-omega0 ρ) * √P₀) * Δ₀ := by ring
        rw [h1, hP_exp]; field_simp [hΔ0.ne']
      rw [hlhs]
      exact mul_le_mul_of_nonneg_right hprod (by positivity)
    have hΔb_nn : 0 ≤ deltaFlat ρ P₀ Δ₀ := mul_nonneg hΔ0.le (Real.rpow_nonneg hP0.le _)
    have hPf_rec_nn : 0 ≤ sc.Pf.recip a₀ := (sc.Pf.recip_pos ha0.le).le
    have hr1 : |α 0| * x2Norm a₀ (S₀.phiU .frame1) (S₀.phiV .frame1) ≤ (1 / 8) * calS₀ := by
      have hx := (hfr_pt.2.2.2.2.2.2.2.1 .frame1 (by simp [frameModes])).2
      rw [hfr_pt.1, abs_one, mul_one] at hx
      exact (mul_le_mul hα.1 hx (x2Norm_nonneg _ _ _) (by positivity)).trans
        (hframe_key.trans (mul_le_mul_of_nonneg_left hPΔ2_le_S (by norm_num)))
    have hr2 : |α 1| * x2Norm a₀ (S₀.phiU .frame2) (S₀.phiV .frame2) ≤ (1 / 8) * calS₀ := by
      have hx := (hfr_pt.2.2.2.2.2.2.2.1 .frame2 (by simp [frameModes])).2
      rw [hfr_pt.2.1, abs_one, mul_one] at hx
      exact (mul_le_mul hα.2.1 hx (x2Norm_nonneg _ _ _) (by positivity)).trans
        (hframe_key.trans (mul_le_mul_of_nonneg_left hPΔ2_le_S (by norm_num)))
    have hr3 : |α 2| * x2Norm a₀ (S₀.phiU .fast) (S₀.phiV .fast) ≤ (1 / 8) * calS₀ := by
      have h1 := mul_le_mul hα.2.2.1 hfr_pt.2.2.2.2.2.2.2.2 (x2Norm_nonneg _ _ _) (by positivity)
      have h2 : (2 * sc.Pf.recip a₀ * Δ₀ / P₀) * 2 ≤ (4 / P₀) * Δ₀ := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPf_rec1 (by norm_num : (0 : ℝ) ≤ 2))
          (div_nonneg hΔ0.le hP0.le)
        linarith only [this, show (2 * sc.Pf.recip a₀ * Δ₀ / P₀) * 2 = 2 * (2 * sc.Pf.recip a₀ * (Δ₀ / P₀)) by ring,
          show (4 / P₀) * Δ₀ = 2 * (2 * 1 * (Δ₀ / P₀)) by ring]
      have h4P : 4 / P₀ ≤ 1 / 8 := by
        rw [div_le_div_iff₀ hP0 (by norm_num)]; linarith only [hβ32, hP_ge_β]
      have h3 := (h1.trans h2).trans (mul_le_mul_of_nonneg_right h4P hΔ0.le)
      exact h3.trans (mul_le_mul_of_nonneg_left hΔ_le_S (by norm_num))
    have hr4 : x2Norm a₀ Qu0u Qu0v ≤ (1 / 8) * calS₀ := by
      have h1 : x2Norm a₀ Qu0u Qu0v ≤ P₀ ^ (-C.H0) := by
        have hsqrt1 : 1 ≤ √P₀ := by rw [Real.le_sqrt zero_le_one hP0.le]; norm_num; exact hP1
        have hnn : 0 ≤ P₀ * |pinFnAt wPin ν β₀ Qu0u Qu0v| := mul_nonneg hP0.le (abs_nonneg _)
        have hmul := le_mul_of_one_le_left (x2Norm_nonneg a₀ Qu0u Qu0v) hsqrt1
        linarith only [hQu0_bd0, hnn, hmul]
      have hPH0 : P₀ ^ (-C.H0) ≤ β₀ ^ (-(7 : ℝ)) * β₀ ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add hβpos]
        calc P₀ ^ (-C.H0) ≤ β₀ ^ (-C.H0) := Real.rpow_le_rpow_of_nonpos hβpos hP_ge_β (by linarith only [C.hH0])
          _ ≤ β₀ ^ (-(7 : ℝ) + -(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [C.hH0])
      have hQ5_le : (sc.M0.coeff 0)⁻¹ * β₀ ^ (-(7 : ℝ)) ≤ 1 / 8 := by
        dsimp only [Q5] at ha5_le; rw [PosPoly.eval_const] at ha5_le; exact ha5_le
      have h2 : P₀ ^ (-C.H0) ≤ ((sc.M0.coeff 0)⁻¹ * β₀ ^ (-(7 : ℝ))) * Δ₀ := by
        calc P₀ ^ (-C.H0)
            ≤ β₀ ^ (-(7 : ℝ)) * ((sc.M0.coeff 0)⁻¹ * Δ₀) :=
              hPH0.trans (mul_le_mul_of_nonneg_left h1_le_c0inv_Δ (Real.rpow_nonneg hβpos.le _))
          _ = ((sc.M0.coeff 0)⁻¹ * β₀ ^ (-(7 : ℝ))) * Δ₀ := by ring
      exact (h1.trans (h2.trans (mul_le_mul_of_nonneg_right hQ5_le hΔ0.le))).trans
        (mul_le_mul_of_nonneg_left hΔ_le_S (by norm_num))
    linarith only [htriR, hr1, hr2, hr3, hr4]

end Part2ab

/-! ### Section 3: G3 Part (2d) Initial Phase-Velocity Bound `|h'(0)| ≤ (1 / 2) Δ₀` -/

section Part2d

set_option maxHeartbeats 1200000 in
/-- Cutoff commutator `(-ν (λ² χ'' Z_u + 2 λ χ' Z_u'), -(λ² χ'' Z_v + 2 λ χ' Z_v'))` at `s = 0`:
supported on `[Ξ₀, 2 Ξ₀]` where `z = 0`, hence `MemLp` and `x2Norm ≤ β₀^(-20)`. -/
private lemma commutator_tail_bound_init {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹)
    (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 Φ.PF C)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ)
    (M₀ Pf Pamp : PosPoly) (hPf1 : 1 ≤ Pf.coeff 0) (hPamp1 : 1 ≤ Pamp.coeff 0) :
    ∃ βcomm : ℝ, Φ.β₁ ≤ βcomm ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : Φ.β₁ ≤ β₀),
        βcomm ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        ∀ (α : Fin 4 → ℝ), InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
        ∀ (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₁ : ℝ),
          ChartCtx ν ρ (familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α)
            (familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α) τmax F T y 0 s₁ →
          y.β 0 = β₀ → y.K 0 = K₀ → y.h 0 = familyH0 Φ.PF β₀ hβ₀ α → y.τ 0 = 0 →
          let ys := y.state 0
          let lam := ys.lam ρ
          let commU : ℝ → ℝ := fun x =>
            -(ν * (lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZu ν ρ F x +
              2 * lam * deriv χ (lam * x) * deriv (ys.rawZu ν ρ F) x))
          let commV : ℝ → ℝ := fun x =>
            -(lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZv ν ρ T x +
              2 * lam * deriv χ (lam * x) * deriv (ys.rawZv ν ρ T) x)
          MemLp (fun x => (commU x : ℂ)) 2 (ouMeasure (refA ν β₀)) ∧
          MemLp (fun x => (commV x : ℂ)) 2 (ouMeasure (refA ν β₀)) ∧
          x2Norm (refA ν β₀) commU commV ≤ β₀ ^ (-(20 : ℝ)) := by
  have hν12 : 1 / 2 ≤ ν := Φ.hν1
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν12, hν2.le⟩
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
  have hR0 : 0 < C.R := C.hR_pos
  have hKm0 : 0 < C.Kminus := C.hKminus_pos
  obtain ⟨_, Nadm, _, _, βadm, _, _, hAdm_on⟩ :=
    hAdm hν1 hν2 hρ hpL hχ hK2 M₀ Pf Pamp hPf1 hPamp1
  obtain ⟨Np, _, _, _, _, βph, _, _, _, _, hph⟩ := profileHypH1_H9_final Φ C
  obtain ⟨βXi, _, hXi_all⟩ := init_Xi_large hν12 hν2 hρ C
  obtain ⟨βsc, _, hsc⟩ := ref_scale_bounds
  obtain ⟨βfg, _, hfg⟩ := profF_global_upper
  obtain ⟨Cy, βy, hCy0, _, hyh_all⟩ := yh_xNorm_le hν12 hν2
  obtain ⟨βode, _, hode⟩ := prof_physODE_and_smooth
  obtain ⟨Cχ1, hCχ1, hχ1⟩ := isPhysCutoff_deriv_bdd hR0 hχ
  obtain ⟨Cχ2, hCχ2, hχ2⟩ := isPhysCutoff_deriv2_bdd hR0 hχ
  have hPamp_ge1 : ∀ a ≥ 0, 1 ≤ Pamp.eval a := fun a ha =>
    le_trans hPamp1 (posPoly_coeff0_le_eval_g5 Pamp ha)
  -- Ensure `|familyB0| ≤ 1/8` (hence `|familyH0| ≤ 1/4`)
  let Pb : PosPoly := (Nadm.add (PosPoly.const 1 one_pos)).mul M₀
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  have htb := Pb.tendsto_eval_three_log_mul_rpow_neg (sub_pos.mpr hp1)
  -- Upper bound on `q * Θ = ρ * B ≤ CB * β^p`
  let CB : ℝ := (ρ : ℝ) * ((ρ : ℝ) * C.Kminus) ^ (-pExp ρ)
  have hCB0 : 0 < CB := mul_pos hρ0 (Real.rpow_pos_of_pos (mul_pos hρ0 hKm0) _)
  -- Exponential decay defeating polynomial envelope in `x2Norm_far_tail_bound`
  let Kchi : ℝ := (C.R ^ 2 * Cχ2 + 2 * C.R * Cχ1 * (C.R * Cχ1 + 1)) * 16
  let Mpol : PosPoly := PosPoly.add
    (PosPoly.const (4096 * Kchi * (CB + 40)) (by positivity))
    ((PosPoly.const (4096 * Kchi * 4) (by positivity)).mul
      (Np.mul (PosPoly.linear 1 1 one_pos zero_le_one)))
  have htexp : Tendsto (fun β : ℝ => Mpol.eval (3 * Real.log β) * β ^ (pExp ρ + 22) *
      Real.exp (-(β ^ 2 / 8))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun β : ℝ => Mpol.eval (3 * Real.log β) * β ^ (-(1 : ℝ))) atTop (𝓝 0) :=
      Mpol.tendsto_eval_three_log_mul_rpow_neg one_pos
    have h2 : Tendsto (fun β : ℝ => β ^ (pExp ρ + 23) * Real.exp (-(β ^ 2 / 8))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun t : ℝ => t ^ (pExp ρ + 23) / Real.exp t) atTop (𝓝 0) :=
        (isLittleO_rpow_exp_atTop (pExp ρ + 23)).tendsto_div_nhds_zero
      have h4 : Tendsto (fun β : ℝ => (8 : ℝ) ^ (pExp ρ + 23) *
          ((β * (8 : ℝ)⁻¹) ^ (pExp ρ + 23) / Real.exp (β * (8 : ℝ)⁻¹))) atTop (𝓝 0) := by
        have hcomp := (h3.comp (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < (8 : ℝ)⁻¹))).const_mul
          ((8 : ℝ) ^ (pExp ρ + 23))
        simpa only [Function.comp_def, id_eq, mul_zero] using hcomp
      refine squeeze_zero' ?_ ?_ h4
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ; positivity
      · filter_upwards [eventually_ge_atTop (16 : ℝ)] with β hβ
        have hβpos : 0 < β := by linarith only [hβ]
        have hsq : β * (8 : ℝ)⁻¹ ≤ β ^ 2 / 8 := by nlinarith only [hβ]
        have hexp : Real.exp (-(β ^ 2 / 8)) ≤ Real.exp (-(β * (8 : ℝ)⁻¹)) :=
          Real.exp_le_exp.mpr (by linarith only [hsq])
        have hpow : (8 : ℝ) ^ (pExp ρ + 23) * (β * (8 : ℝ)⁻¹) ^ (pExp ρ + 23) = β ^ (pExp ρ + 23) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
        calc β ^ (pExp ρ + 23) * Real.exp (-(β ^ 2 / 8))
            ≤ β ^ (pExp ρ + 23) * Real.exp (-(β * (8 : ℝ)⁻¹)) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (8 : ℝ) ^ (pExp ρ + 23) * ((β * (8 : ℝ)⁻¹) ^ (pExp ρ + 23) / Real.exp (β * (8 : ℝ)⁻¹)) := by
              rw [Real.exp_neg, ← div_eq_mul_inv, mul_div_assoc', hpow]
    have hmul := h1.mul h2
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
    have hβpos : 0 < β := by linarith only [hβ]
    calc Mpol.eval (3 * Real.log β) * β ^ (-(1 : ℝ)) * (β ^ (pExp ρ + 23) * Real.exp (-(β ^ 2 / 8)))
        = Mpol.eval (3 * Real.log β) * (β ^ (-(1 : ℝ)) * β ^ (pExp ρ + 23)) * Real.exp (-(β ^ 2 / 8)) := by ring
      _ = Mpol.eval (3 * Real.log β) * β ^ (pExp ρ + 22) * Real.exp (-(β ^ 2 / 8)) := by
          rw [← Real.rpow_add hβpos]; congr 2; ring
  obtain ⟨βasy, hβasy⟩ := eventually_atTop.mp
    ((htb.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).and
     (htexp.eventually (Iic_mem_nhds one_pos)))
  let βextra : ℝ := max (max (C.Xc + 4) (Real.exp 4)) 20
  let βcomm : ℝ := max (max (max (max Φ.β₁ βadm) (max βph βXi)) (max (max βsc βfg) (max βy βode)))
    (max βasy βextra)
  refine ⟨βcomm,
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
    fun β₀ K₀ hβ₀ hge hKlo hKhi α hα F T τmax y s₁ hctx hyβ hyK hyh hyτ => ?_⟩
  have hL := (le_max_left _ _).trans hge
  have hR := (le_max_right _ _).trans hge
  have hβ_adm : βadm ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hL)
  have hβ_ph : βph ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hL)
  have hβ_Xi : βXi ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hL)
  have hβ_sc : βsc ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL)
  have hβ_fg : βfg ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL)
  have hβ_y : βy ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hL)
  have hβ_ode : βode ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hL)
  have hβ_asy : βasy ≤ β₀ := (le_max_left _ _).trans hR
  have hβ_ex : βextra ≤ β₀ := (le_max_right _ _).trans hR
  have hβ20 : 20 ≤ β₀ := (le_max_right _ _).trans hβ_ex
  have hβpos : 0 < β₀ := by linarith only [hβ20]
  have hβ1 : 1 ≤ β₀ := by linarith only [hβ20]
  have hβ_Xc : C.Xc + 4 ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ_ex
  have hlogβ4 : 4 ≤ Real.log β₀ := by
    have h1 : Real.exp 4 ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ_ex
    rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos _) h1
  let a₀ := refA ν β₀
  let P₀ := refP ν β₀
  let ys := y.state 0
  let lam := ys.lam ρ
  have hscb := hsc ν hνI β₀ hβ_sc
  have ha1 : 1 ≤ a₀ := by linarith only [hscb.1]
  have ha0 : 0 < a₀ := by linarith only [ha1]
  have ha_le : a₀ ≤ 3 * Real.log β₀ := hscb.2.2.1
  have hP_ge_β : β₀ ≤ P₀ := hscb.2.2.2.2.2.1
  have hP_le : P₀ ≤ 2 * β₀ * a₀ := hscb.2.2.2.2.1
  have hP0 : 0 < P₀ := by linarith only [hβpos, hP_ge_β]
  have hlogP4 : 4 ≤ Real.log P₀ := hlogβ4.trans (Real.log_le_log hβpos hP_ge_β)
  have hPH := hph β₀ hβ_ph
  have hadm_pt := (hAdm_on β₀ K₀ hβ₀ hβ_adm hKlo hKhi).2 α hα
  have hAdmF : IsAdmissibleDatum (familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α) := hadm_pt.1
  have hAdmT : IsAdmissibleDatum (familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α) := hadm_pt.2.1
  have hz1_van := hadm_pt.2.2.2.2.2.2.2.1
  have hz2_van := hadm_pt.2.2.2.2.2.2.2.2.2.2.1
  have hb0_bd := hadm_pt.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb0_small : |familyB0 Φ.PF β₀ hβ₀ α| ≤ 1 / 8 := by
    have hPamp_rec1 : Pamp.recip a₀ ≤ 1 := inv_le_one_of_one_le₀ (hPamp_ge1 a₀ ha0.le)
    have h1 : Nadm.eval a₀ * Pamp.recip a₀ + 1 / 4 ≤ Pb.eval a₀ / M₀.eval a₀ := by
      have hPb : Pb.eval a₀ = (Nadm.eval a₀ + 1) * M₀.eval a₀ := by
        dsimp only [Pb]; rw [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
      rw [hPb, mul_div_cancel_right₀ _ (M₀.eval_pos ha0.le).ne']
      have h2 := mul_le_mul_of_nonneg_left hPamp_rec1 (Nadm.eval_pos ha0.le).le
      linarith only [h2]
    have h2 : (Nadm.eval a₀ * Pamp.recip a₀ + 1 / 4) * deltaScale M₀ ρ a₀ β₀ ≤
        Pb.eval a₀ * β₀ ^ (-(pExp ρ - 1)) := by
      have hΔ_pos : 0 < deltaScale M₀ ρ a₀ β₀ :=
        mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβpos _)
      have h3 := mul_le_mul_of_nonneg_right h1 hΔ_pos.le
      unfold deltaScale at h3 ⊢
      have h4 : Pb.eval a₀ / M₀.eval a₀ * (M₀.eval a₀ * β₀ ^ (1 - pExp ρ)) =
          Pb.eval a₀ * β₀ ^ (-(pExp ρ - 1)) := by
        rw [show (1 : ℝ) - pExp ρ = -(pExp ρ - 1) by ring]; field_simp [(M₀.eval_pos ha0.le).ne']
      linarith only [h3, h4]
    have h3 : Pb.eval a₀ * β₀ ^ (-(pExp ρ - 1)) ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_right (Pb.eval_mono ha0.le ha_le) (Real.rpow_nonneg hβpos.le _)).trans
        (hβasy β₀ hβ_asy).1
    linarith only [hb0_bd, h2, h3]
  have hh0_le : |familyH0 Φ.PF β₀ hβ₀ α| ≤ 1 / 4 := by
    unfold familyH0
    have harg : 3 / 4 ≤ 1 + 2 * familyB0 Φ.PF β₀ hβ₀ α ∧ 1 + 2 * familyB0 Φ.PF β₀ hβ₀ α ≤ 5 / 4 := by
      have hab := abs_le.mp hb0_small; constructor <;> linarith only [hab.1, hab.2]
    have hlo : -(1 / 2 : ℝ) ≤ Real.log (1 + 2 * familyB0 Φ.PF β₀ hβ₀ α) := by
      have h1 : Real.log (1 + 2 * familyB0 Φ.PF β₀ hβ₀ α)⁻¹ ≤ (1 + 2 * familyB0 Φ.PF β₀ hβ₀ α)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith only [harg.1]))
      rw [Real.log_inv] at h1
      have h2 : (1 + 2 * familyB0 Φ.PF β₀ hβ₀ α)⁻¹ ≤ 4 / 3 := by
        rw [inv_le_comm₀ (by linarith only [harg.1]) (by norm_num)]; linarith only [harg.1]
      linarith only [h1, h2]
    have hhi : Real.log (1 + 2 * familyB0 Φ.PF β₀ hβ₀ α) ≤ 1 / 2 := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith only [harg.1] : 0 < 1 + 2 * familyB0 Φ.PF β₀ hβ₀ α)
      linarith only [h1, harg.2]
    rw [abs_div, show |(2 : ℝ)| = 2 from abs_of_pos two_pos, div_le_iff₀ two_pos, abs_le]
    constructor <;> linarith only [hlo, hhi]
  have hXi_ge : max (max (C.Xc + 1) (cutPoint (2 * C.Kf + 3) P₀)) (max 4 β₀) ≤ ys.Xi ρ C.R := by
    have h1 := hXi_all β₀ K₀ (familyH0 Φ.PF β₀ hβ₀ α) hβ_Xi hKlo hKhi hh0_le
    have hst_eq : ys.Xi ρ C.R = ({ β := β₀, K := K₀, h := familyH0 Φ.PF β₀ hβ₀ α, k := 0, τ := 0 } : ChartState).Xi ρ C.R := by
      dsimp only [ys]; unfold ChartState.Xi ChartState.lam ChartTraj.state; rw [hyβ, hyK, hyh]
    rw [hst_eq]; exact h1
  have hXi4 : 4 ≤ ys.Xi ρ C.R := ((le_max_left _ _).trans (le_max_right _ _)).trans hXi_ge
  have hXiβ : β₀ ≤ ys.Xi ρ C.R := ((le_max_right _ _).trans (le_max_right _ _)).trans hXi_ge
  have hXi_gt_Xc : C.Xc + 1 < ys.Xi ρ C.R := by linarith only [hβ_Xc, hXiβ]
  have hcut_le_Xi : cutPoint (2 * C.Kf + 3) P₀ ≤ ys.Xi ρ C.R :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hXi_ge
  have hlam_pos : 0 < lam := Real.exp_pos _
  have hlam_le : lam ≤ C.R := by
    have h1 : C.R / lam ≥ 4 := hXi4
    rw [ge_iff_le, le_div_iff₀ hlam_pos] at h1; linarith only [h1, hlam_pos]
  -- Smoothness of `ys.rawZu` and `ys.rawZv` on `ℝ` (hence continuity & measurability of `commU`, `commV`)
  have hFT0 : ∀ X, F 0 X = familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X ∧
      T 0 X = familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X := fun X =>
    ⟨hctx.sol.initial_F X, hctx.sol.initial_T X⟩
  obtain ⟨hODE_all, hpf_sm, hpw_sm⟩ := hode ν hνI β₀ hβ_ode
  have hrawZu_sm : ContDiff ℝ ∞ (ys.rawZu ν ρ F) := by
    have heq : ys.rawZu ν ρ F = fun x => ys.q * ν * familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α (lam * x) - profF ν β₀ x := by
      funext x; unfold ChartState.rawZu
      change ys.q * ν * F (y.τ 0) (lam * x) - profF ν (y.β 0) x = _
      rw [hyτ, hyβ, (hFT0 _).1]
    rw [heq]
    exact (contDiff_const.mul (hAdmF.smooth.comp (contDiff_const.mul contDiff_id))).sub hpf_sm
  have hrawZv_sm : ContDiff ℝ ∞ (ys.rawZv ν ρ T) := by
    have heq : ys.rawZv ν ρ T = fun x =>
        ys.q * (familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α (lam * x) - ys.Theta ρ) - profW ν β₀ x + ys.Wh := by
      funext x; unfold ChartState.rawZv
      change ys.q * (T (y.τ 0) (lam * x) - ys.Theta ρ) - profW ν (y.β 0) x + ys.Wh = _
      rw [hyτ, hyβ, (hFT0 _).2]
    rw [heq]
    exact ((contDiff_const.mul ((hAdmT.smooth.comp (contDiff_const.mul contDiff_id)).sub contDiff_const)).sub
      hpw_sm).add contDiff_const
  let commU : ℝ → ℝ := fun x =>
    -(ν * (lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZu ν ρ F x +
      2 * lam * deriv χ (lam * x) * deriv (ys.rawZu ν ρ F) x))
  let commV : ℝ → ℝ := fun x =>
    -(lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZv ν ρ T x +
      2 * lam * deriv χ (lam * x) * deriv (ys.rawZv ν ρ T) x)
  have hcommU_cont : Continuous commU := by
    have hχ1c : Continuous (deriv χ) := hχ.1.continuous_deriv (by simp)
    have hχ2c : Continuous (deriv (deriv χ)) := by
      have h := hχ.1.continuous_iteratedDeriv 2 (by simp)
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h
    exact (continuous_const.mul
      (((continuous_const.mul (hχ2c.comp (continuous_const.mul continuous_id))).mul hrawZu_sm.continuous).add
       ((continuous_const.mul (hχ1c.comp (continuous_const.mul continuous_id))).mul
         (hrawZu_sm.continuous_deriv (by simp))))).neg
  have hcommV_cont : Continuous commV := by
    have hχ1c : Continuous (deriv χ) := hχ.1.continuous_deriv (by simp)
    have hχ2c : Continuous (deriv (deriv χ)) := by
      have h := hχ.1.continuous_iteratedDeriv 2 (by simp)
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h
    exact ((((continuous_const.mul (hχ2c.comp (continuous_const.mul continuous_id))).mul hrawZv_sm.continuous).add
       ((continuous_const.mul (hχ1c.comp (continuous_const.mul continuous_id))).mul
         (hrawZv_sm.continuous_deriv (by simp))))).neg
  -- Vanishing of `commU`, `commV` for `0 < x < ys.Xi ρ C.R`
  have hvan : ∀ x > 0, x < ys.Xi ρ C.R → commU x = 0 ∧ commV x = 0 := by
    intro x hx hlt
    have hltR : |lam * x| < C.R := by
      rw [abs_of_pos (mul_pos hlam_pos hx)]
      exact (lt_div_iff₀' hlam_pos).mp hlt
    have hev : χ =ᶠ[𝓝 (lam * x)] fun _ => (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hltR] with t ht
      exact hχ.2.2.2.1 t (le_of_lt ht)
    have hd1 : deriv χ (lam * x) = 0 := by rw [hev.deriv_eq, deriv_const]
    have hd2 : deriv (deriv χ) (lam * x) = 0 := by
      have hev1 : deriv χ =ᶠ[𝓝 (lam * x)] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hltR] with t ht
        have ht1 : χ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with u hu
          exact hχ.2.2.2.1 u (le_of_lt hu)
        rw [ht1.deriv_eq, deriv_const]
      rw [hev1.deriv_eq, deriv_const]
    constructor <;> simp only [commU, commV, hd1, hd2, mul_zero, zero_mul, add_zero, neg_zero]
  -- Pointwise envelope on `x ≥ ys.Xi ρ C.R` (since `z = 0` on a neighborhood of `x`)
  have hq_pos : 0 < ys.q := by
    dsimp only [ys]; unfold ChartState.q ChartTraj.state; rw [hyβ, hyK]
    exact div_pos hβpos (lt_of_lt_of_le hKm0 hKlo)
  have hqTh_le : 0 ≤ ys.q * ys.Theta ρ ∧ ys.q * ys.Theta ρ ≤ CB * β₀ ^ pExp ρ := by
    have hqTh : ys.q * ys.Theta ρ = (ρ : ℝ) * ys.B ρ := by
      dsimp only [ys]; unfold ChartState.Theta ChartState.q ChartState.B chartB ChartTraj.state
      rw [hyβ, hyK]
      have hK0 : 0 < K₀ := lt_of_lt_of_le hKm0 hKlo
      have hbase : 0 < β₀ / ((ρ : ℝ) * K₀) := div_pos hβpos (mul_pos hρ0 hK0)
      have hexp : 1 + 1 / ((ρ : ℝ) - 1) = pExp ρ := by
        unfold pExp
        have hρ1 : (ρ : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
          linarith only [this]
        field_simp [hρ1]; ring
      calc (β₀ / K₀) * (β₀ / ((ρ : ℝ) * K₀)) ^ (1 / ((ρ : ℝ) - 1))
          = (ρ : ℝ) * ((β₀ / ((ρ : ℝ) * K₀)) ^ (1 : ℝ) * (β₀ / ((ρ : ℝ) * K₀)) ^ (1 / ((ρ : ℝ) - 1))) := by
            rw [Real.rpow_one]; field_simp [hρ0.ne', hK0.ne']
        _ = (ρ : ℝ) * (β₀ / ((ρ : ℝ) * K₀)) ^ pExp ρ := by rw [← Real.rpow_add hbase, hexp]
    rw [hqTh]
    have hB_eq : ys.B ρ = (β₀ / ((ρ : ℝ) * K₀)) ^ pExp ρ := by
      dsimp only [ys]; unfold ChartState.B chartB ChartTraj.state; rw [hyβ, hyK]
    rw [hB_eq]
    have hK0 : 0 < K₀ := lt_of_lt_of_le hKm0 hKlo
    refine ⟨mul_nonneg hρ0.le (Real.rpow_nonneg (div_nonneg hβpos.le (by positivity)) _), ?_⟩
    have hdiv : β₀ / ((ρ : ℝ) * K₀) ≤ β₀ / ((ρ : ℝ) * C.Kminus) :=
      div_le_div_of_nonneg_left hβpos.le (mul_pos hρ0 hKm0) (mul_le_mul_of_nonneg_left hKlo hρ0.le)
    have hpow := Real.rpow_le_rpow (div_nonneg hβpos.le (by positivity)) hdiv (by linarith only [hp1])
    have hrhs : (β₀ / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ =
        ((ρ : ℝ) * C.Kminus) ^ (-pExp ρ) * β₀ ^ pExp ρ := by
      rw [div_eq_mul_inv, Real.mul_rpow hβpos.le (inv_nonneg.mpr (mul_pos hρ0 hKm0).le),
        Real.inv_rpow (mul_pos hρ0 hKm0).le, ← Real.rpow_neg (mul_pos hρ0 hKm0).le, mul_comm]
    rw [hrhs] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow hρ0.le
    dsimp only [CB]; linarith only [hmul]
  have hyh_pt := (hyh_all β₀ hβ_y (familyH0 Φ.PF β₀ hβ₀ α) (by linarith only [hh0_le])).2.1
  have hf_up := (hfg ν hνI β₀ hβ_fg).1
  have hNp_nn : 0 ≤ Np.eval a₀ := (Np.eval_pos ha0.le).le
  let M_env : ℝ := Kchi * (6 * β₀ + CB * β₀ ^ pExp ρ + (3 + Np.eval a₀) * P₀ + 4)
  have hM_nn : 0 ≤ M_env := by dsimp only [M_env, Kchi]; positivity
  have hbd : ∀ x ≥ ys.Xi ρ C.R, |commU x| + |commV x| ≤ M_env * (1 + x) ^ (1 : ℕ) := by
    intro x hx
    have hx4 : 4 ≤ x := hXi4.trans hx
    have hx0 : 0 < x := by linarith only [hx4]
    -- On a neighborhood of `x`, `z.1 = 0` and `z.2 = 0`
    have hz_ev : ∀ᶠ t in 𝓝 x, (familyZ Φ.PF C β₀ hβ₀ α).1 t = 0 ∧
        (familyZ Φ.PF C β₀ hβ₀ α).2 t = 0 := by
      have hopen : IsOpen (Ioi (max (C.Xc + 1) (cutPoint (2 * C.Kf + 3) P₀ - 1 / P₀))) := isOpen_Ioi
      have hx_in : x ∈ Ioi (max (C.Xc + 1) (cutPoint (2 * C.Kf + 3) P₀ - 1 / P₀)) := by
        simp only [mem_Ioi, max_lt_iff]
        refine ⟨lt_of_lt_of_le hXi_gt_Xc hx, ?_⟩
        have : 0 < 1 / P₀ := one_div_pos.mpr hP0
        linarith only [hcut_le_Xi, hx, this]
      filter_upwards [hopen.mem_nhds hx_in] with t ht
      simp only [mem_Ioi, max_lt_iff] at ht
      have ht0 : 0 ≤ t := by linarith only [C.hXc_pos, ht.1]
      have hη_ge : 2 * C.Kf * Real.log P₀ + 2 ≤ etaCoord P₀ t := by
        unfold etaCoord
        have hct : cutPoint (2 * C.Kf + 3) P₀ - 1 / P₀ < t := ht.2
        unfold cutPoint at hct
        have h1 : P₀ * (t - 1) > (2 * C.Kf + 3) * Real.log P₀ - innerC0 - 1 := by
          have := (mul_lt_mul_of_pos_left hct hP0)
          have heq : P₀ * (1 + ((2 * C.Kf + 3) * Real.log P₀ - innerC0) / P₀ - 1 / P₀) =
              P₀ + (2 * C.Kf + 3) * Real.log P₀ - innerC0 - 1 := by field_simp [hP0.ne']; ring
          linarith only [this, heq]
        linarith only [h1, hlogP4]
      exact ⟨hz1_van t ht0 hη_ge, hz2_van t ht.1.le⟩
    have hrawU_ev : ys.rawZu ν ρ F =ᶠ[𝓝 x] fun t => -(1 - χ (lam * t)) * profF ν β₀ t := by
      filter_upwards [hz_ev, Ioi_mem_nhds hx0] with t ht ht0
      unfold ChartState.rawZu
      change ys.q * ν * F (y.τ 0) (lam * t) - profF ν (y.β 0) t = _
      rw [hyτ, hyβ, (hFT0 _).1]; unfold familyF0; dsimp only
      have hlam_eq : (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).lam ρ = lam := by
        dsimp only [lam, ys]; unfold ChartState.lam ChartTraj.state initStateOfAlpha; rw [hyβ, hyK, hyh]
      have hq_eq : (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).q = ys.q := by
        dsimp only [ys]; unfold ChartState.q ChartTraj.state initStateOfAlpha; rw [hyβ, hyK]
      rw [hlam_eq, hq_eq, abs_of_pos (mul_pos hlam_pos ht0), mul_div_cancel_left₀ t hlam_pos.ne',
        ht.1, add_zero]
      have hcoef : ys.q * ν * (ν⁻¹ / ys.q) = 1 := by field_simp [hν0.ne', hq_pos.ne']
      calc ys.q * ν * (ν⁻¹ / ys.q * χ (lam * t) * profF ν β₀ t) - profF ν β₀ t
          = (ys.q * ν * (ν⁻¹ / ys.q)) * χ (lam * t) * profF ν β₀ t - profF ν β₀ t := by ring
        _ = 1 * χ (lam * t) * profF ν β₀ t - profF ν β₀ t := by rw [hcoef]
        _ = -(1 - χ (lam * t)) * profF ν β₀ t := by ring
    have hrawV_ev : ys.rawZv ν ρ T =ᶠ[𝓝 x]
        fun t => -(1 - χ (lam * t)) * (ys.q * ys.Theta ρ + ys.yh ν t) := by
      filter_upwards [hz_ev, Ioi_mem_nhds hx0] with t ht ht0
      unfold ChartState.rawZv
      change ys.q * (T (y.τ 0) (lam * t) - ys.Theta ρ) - profW ν (y.β 0) t + ys.Wh = _
      rw [hyτ, hyβ, (hFT0 _).2]; unfold familyT0; dsimp only
      have hlam_eq : (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).lam ρ = lam := by
        dsimp only [lam, ys]; unfold ChartState.lam ChartTraj.state initStateOfAlpha; rw [hyβ, hyK, hyh]
      have hq_eq : (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).q = ys.q := by
        dsimp only [ys]; unfold ChartState.q ChartTraj.state initStateOfAlpha; rw [hyβ, hyK]
      have hTh_eq : (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).Theta ρ = ys.Theta ρ := by
        dsimp only [ys]; unfold ChartState.Theta ChartTraj.state initStateOfAlpha; rw [hyβ, hyK]
      have hyh_eq : (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).yh ν t = ys.yh ν t := by
        dsimp only [ys]; unfold ChartState.yh ChartState.Wh ChartTraj.state initStateOfAlpha; rw [hyβ, hyh]
      rw [hlam_eq, hq_eq, hTh_eq, abs_of_pos (mul_pos hlam_pos ht0),
        mul_div_cancel_left₀ t hlam_pos.ne', hyh_eq, ht.2, add_zero]
      have hyh_def : ys.yh ν t = profW ν β₀ t - ys.Wh := by
        dsimp only [ys]; unfold ChartState.yh ChartTraj.state; rw [hyβ]
      rw [hyh_def]; field_simp [hq_pos.ne']; ring
    have hZu_val : ys.rawZu ν ρ F x = -(1 - χ (lam * x)) * profF ν β₀ x := hrawU_ev.self_of_nhds
    have hZv_val : ys.rawZv ν ρ T x = -(1 - χ (lam * x)) * (ys.q * ys.Theta ρ + ys.yh ν x) :=
      hrawV_ev.self_of_nhds
    -- Compute derivatives of `rawZu`, `rawZv` at `x`
    have hdχ : HasDerivAt (fun t => -(1 - χ (lam * t))) (lam * deriv χ (lam * x)) x := by
      have h1 : HasDerivAt (fun t => χ (lam * t)) (deriv χ (lam * x) * lam) x := by
        have hcomp := (hχ.1.differentiable (by simp) (lam * x)).hasDerivAt.comp x
          ((hasDerivAt_id x).const_mul lam)
        simpa only [Function.comp_def, mul_one] using hcomp
      have h2 := ((hasDerivAt_const x (1 : ℝ)).sub h1).neg
      refine h2.congr_deriv ?_; ring
    have hdf : HasDerivAt (profF ν β₀) (deriv (profF ν β₀) x) x :=
      (hpf_sm.differentiable (by simp) x).hasDerivAt
    have hdw : HasDerivAt (fun t => ys.q * ys.Theta ρ + ys.yh ν t) (deriv (profW ν β₀) x) x := by
      have heq : (fun t => ys.q * ys.Theta ρ + ys.yh ν t) = fun t => profW ν β₀ t + (ys.q * ys.Theta ρ - ys.Wh) := by
        funext t; dsimp only [ys]; unfold ChartState.yh ChartTraj.state; rw [hyβ]; ring
      rw [heq]
      exact ((hpw_sm.differentiable (by simp) x).hasDerivAt).add_const (ys.q * ys.Theta ρ - ys.Wh)
    have hdZu : deriv (ys.rawZu ν ρ F) x =
        lam * deriv χ (lam * x) * profF ν β₀ x - (1 - χ (lam * x)) * deriv (profF ν β₀) x := by
      have hmul := (hdχ.mul hdf).deriv
      change deriv (fun t => -(1 - χ (lam * t)) * profF ν β₀ t) x = _ at hmul
      rw [hrawU_ev.deriv_eq, hmul]; ring
    have hdZv : deriv (ys.rawZv ν ρ T) x =
        lam * deriv χ (lam * x) * (ys.q * ys.Theta ρ + ys.yh ν x) -
          (1 - χ (lam * x)) * deriv (profW ν β₀) x := by
      have hmul := (hdχ.mul hdw).deriv
      change deriv (fun t => -(1 - χ (lam * t)) * (ys.q * ys.Theta ρ + ys.yh ν t)) x = _ at hmul
      rw [hrawV_ev.deriv_eq, hmul]; ring
    -- Pointwise bounds on `f, f', w', q Θ + yh`
    have h1x_pos : 0 < 1 + x := by linarith only [hx4]
    have h1_le_1x : 1 ≤ 1 + x := by linarith only [hx4]
    have hf_le : |profF ν β₀ x| ≤ 6 * β₀ * (1 + x) := by
      have h1 := (hf_up x hx0.le).2
      have hnn : 0 ≤ profF ν β₀ x := (hf_up x hx0.le).1.le
      rw [abs_of_nonneg hnn]
      have hrp : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1_le_1x (by norm_num : (1 / 4 : ℝ) ≤ 1)
      have h2 := mul_le_mul_of_nonneg_left hrp (by linarith only [hβpos] : 0 ≤ 2 * β₀)
      nlinarith only [h1, h2, hβpos, h1x_pos]
    have hH9 := hPH.2.2.2.2.2.2.2.2.2 x hx0.le
    have hdf_eq : deriv (profF ν β₀) x = profF' ν β₀ x := (hODE_all x).1.deriv
    have hdw_eq : deriv (profW ν β₀) x = profW' ν β₀ x := (hODE_all x).2.2.1.deriv
    have hdf_le : |deriv (profF ν β₀) x| ≤ Np.eval a₀ * P₀ * (1 + x) := by
      rw [hdf_eq]
      have hx1 : 1 ≤ x := by linarith only [hx4]
      have h1 : |profF' ν β₀ x| ≤ |x * profF' ν β₀ x| := by
        rw [abs_mul, abs_of_pos hx0]; exact le_mul_of_one_le_left (abs_nonneg _) hx1
      have h2 : |x * profF' ν β₀ x| = |refFaU ν β₀ x| := by unfold refFaU; rw [abs_neg]
      linarith only [h1, h2, hH9, abs_nonneg (refFaV ν β₀ x)]
    have hdw_le : |deriv (profW ν β₀) x| ≤ (Np.eval a₀ * P₀ + 2) * (1 + x) := by
      rw [hdw_eq]
      have hx1 : 1 ≤ x := by linarith only [hx4]
      have h1 : |profW' ν β₀ x| ≤ |x * profW' ν β₀ x| := by
        rw [abs_mul, abs_of_pos hx0]; exact le_mul_of_one_le_left (abs_nonneg _) hx1
      have h2 : |x * profW' ν β₀ x| ≤ |refFaV ν β₀ x| + 2 := by
        have heq : x * profW' ν β₀ x = -refFaV ν β₀ x - 2 := by unfold refFaV; ring
        rw [heq]; calc |-refFaV ν β₀ x - 2| ≤ |-refFaV ν β₀ x| + |(2 : ℝ)| := abs_sub _ _
          _ = |refFaV ν β₀ x| + 2 := by rw [abs_neg, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]
      have h3 : |refFaV ν β₀ x| ≤ Np.eval a₀ * P₀ * (1 + x) := by linarith only [hH9, abs_nonneg (refFaU ν β₀ x)]
      nlinarith only [h1, h2, h3, h1_le_1x]
    have hqThy_le : |ys.q * ys.Theta ρ + ys.yh ν x| ≤ (CB * β₀ ^ pExp ρ + 3 * P₀) * (1 + x) := by
      have hyx : |ys.yh ν x| ≤ 3 * P₀ * (1 + x) := by
        have heq : ys.yh ν x = profW ν β₀ x - (calW β₀ + 2 * familyH0 Φ.PF β₀ hβ₀ α) := by
          dsimp only [ys]; unfold ChartState.yh ChartState.Wh ChartTraj.state; rw [hyβ, hyh]
        rw [heq]; exact hyh_pt x hx0.le
      have h1 := abs_add_le (ys.q * ys.Theta ρ) (ys.yh ν x)
      rw [abs_of_nonneg hqTh_le.1] at h1
      have hCBp_nn : 0 ≤ CB * β₀ ^ pExp ρ := mul_nonneg hCB0.le (Real.rpow_nonneg hβpos.le _)
      nlinarith only [h1, hqTh_le.2, hyx, h1_le_1x, hCBp_nn]
    have h1mχ : |1 - χ (lam * x)| ≤ 1 := by
      have h01 := hχ.2.2.1 (lam * x); rw [abs_le]; constructor <;> linarith only [h01.1, h01.2]
    have hZu_le : |ys.rawZu ν ρ F x| ≤ 6 * β₀ * (1 + x) := by
      rw [hZu_val, abs_mul, abs_neg]
      exact (mul_le_mul h1mχ hf_le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hZv_le : |ys.rawZv ν ρ T x| ≤ (CB * β₀ ^ pExp ρ + 3 * P₀) * (1 + x) := by
      rw [hZv_val, abs_mul, abs_neg]
      exact (mul_le_mul h1mχ hqThy_le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hdZu_le : |deriv (ys.rawZu ν ρ F) x| ≤ (C.R * Cχ1 * (6 * β₀) + Np.eval a₀ * P₀) * (1 + x) := by
      rw [hdZu]
      have h1 := abs_sub (lam * deriv χ (lam * x) * profF ν β₀ x) ((1 - χ (lam * x)) * deriv (profF ν β₀) x)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hlam_pos] at h1
      have h2 : lam * |deriv χ (lam * x)| * |profF ν β₀ x| ≤ C.R * Cχ1 * (6 * β₀ * (1 + x)) :=
        mul_le_mul (mul_le_mul hlam_le (hχ1 _) (abs_nonneg _) hR0.le) hf_le (abs_nonneg _) (by positivity)
      have h3 : |1 - χ (lam * x)| * |deriv (profF ν β₀) x| ≤ 1 * (Np.eval a₀ * P₀ * (1 + x)) :=
        mul_le_mul h1mχ hdf_le (abs_nonneg _) zero_le_one
      linarith only [h1, h2, h3]
    have hdZv_le : |deriv (ys.rawZv ν ρ T) x| ≤
        (C.R * Cχ1 * (CB * β₀ ^ pExp ρ + 3 * P₀) + (Np.eval a₀ * P₀ + 2)) * (1 + x) := by
      rw [hdZv]
      have h1 := abs_sub (lam * deriv χ (lam * x) * (ys.q * ys.Theta ρ + ys.yh ν x))
        ((1 - χ (lam * x)) * deriv (profW ν β₀) x)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hlam_pos] at h1
      have h2 : lam * |deriv χ (lam * x)| * |ys.q * ys.Theta ρ + ys.yh ν x| ≤
          C.R * Cχ1 * ((CB * β₀ ^ pExp ρ + 3 * P₀) * (1 + x)) :=
        mul_le_mul (mul_le_mul hlam_le (hχ1 _) (abs_nonneg _) hR0.le) hqThy_le (abs_nonneg _) (by positivity)
      have h3 : |1 - χ (lam * x)| * |deriv (profW ν β₀) x| ≤ 1 * ((Np.eval a₀ * P₀ + 2) * (1 + x)) :=
        mul_le_mul h1mχ hdw_le (abs_nonneg _) zero_le_one
      linarith only [h1, h2, h3]
    -- Combine into `|commU x| + |commV x| ≤ M_env * (1 + x)`
    have hlam2 : lam ^ 2 ≤ C.R ^ 2 := by nlinarith only [hlam_pos, hlam_le]
    have hCBp_nn : 0 ≤ CB * β₀ ^ pExp ρ := mul_nonneg hCB0.le (Real.rpow_nonneg hβpos.le _)
    have hNpP_nn : 0 ≤ Np.eval a₀ * P₀ := mul_nonneg hNp_nn hP0.le
    have hA_ge : 0 ≤ 6 * β₀ + CB * β₀ ^ pExp ρ + (3 + Np.eval a₀) * P₀ + 4 := by positivity
    have hZu_le' : |ys.rawZu ν ρ F x| ≤ (6 * β₀ + CB * β₀ ^ pExp ρ + (3 + Np.eval a₀) * P₀ + 4) * (1 + x) := by
      nlinarith only [hZu_le, h1x_pos, hCBp_nn, hNpP_nn, hP0]
    have hZv_le' : |ys.rawZv ν ρ T x| ≤ (6 * β₀ + CB * β₀ ^ pExp ρ + (3 + Np.eval a₀) * P₀ + 4) * (1 + x) := by
      nlinarith only [hZv_le, h1x_pos, hβpos, hNpP_nn, hP0]
    have hdZu_le' : |deriv (ys.rawZu ν ρ F) x| ≤
        (C.R * Cχ1 + 1) * (6 * β₀ + CB * β₀ ^ pExp ρ + (3 + Np.eval a₀) * P₀ + 4) * (1 + x) := by
      have hRC : 0 ≤ C.R * Cχ1 := by positivity
      have h1 : C.R * Cχ1 * (6 * β₀) + Np.eval a₀ * P₀ ≤
          (C.R * Cχ1 + 1) * (6 * β₀ + CB * β₀ ^ pExp ρ + (3 + Np.eval a₀) * P₀ + 4) := by
        nlinarith only [hRC, hβpos, hCBp_nn, hNpP_nn, hP0]
      nlinarith only [hdZu_le, h1, h1x_pos]
    have hdZv_le' : |deriv (ys.rawZv ν ρ T) x| ≤
        (C.R * Cχ1 + 1) * (6 * β₀ + CB * β₀ ^ pExp ρ + (3 + Np.eval a₀) * P₀ + 4) * (1 + x) := by
      have hRC : 0 ≤ C.R * Cχ1 := by positivity
      have h1 : C.R * Cχ1 * (CB * β₀ ^ pExp ρ + 3 * P₀) + (Np.eval a₀ * P₀ + 2) ≤
          (C.R * Cχ1 + 1) * (6 * β₀ + CB * β₀ ^ pExp ρ + (3 + Np.eval a₀) * P₀ + 4) := by
        nlinarith only [hRC, hβpos, hCBp_nn, hNpP_nn, hP0]
      nlinarith only [hdZv_le, h1, h1x_pos]
    have hU_bd : |commU x| ≤
        (C.R ^ 2 * Cχ2 + 2 * C.R * Cχ1 * (C.R * Cχ1 + 1)) *
          (6 * β₀ + CB * β₀ ^ pExp ρ + (3 + Np.eval a₀) * P₀ + 4) * (1 + x) := by
      dsimp only [commU]
      rw [abs_neg, abs_mul, abs_of_pos hν0]
      have h1 := abs_add_le (lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZu ν ρ F x)
        (2 * lam * deriv χ (lam * x) * deriv (ys.rawZu ν ρ F) x)
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg lam),
        show |(2 : ℝ)| = 2 from abs_of_pos two_pos, abs_of_pos hlam_pos] at h1
      have h2 : lam ^ 2 * |deriv (deriv χ) (lam * x)| * |ys.rawZu ν ρ F x| ≤
          C.R ^ 2 * Cχ2 * ((6 * β₀ + CB * β₀ ^ pExp ρ + (3 + Np.eval a₀) * P₀ + 4) * (1 + x)) :=
        mul_le_mul (mul_le_mul hlam2 (hχ2 _) (abs_nonneg _) (by positivity)) hZu_le' (abs_nonneg _) (by positivity)
      have h3 : 2 * lam * |deriv χ (lam * x)| * |deriv (ys.rawZu ν ρ F) x| ≤
          2 * C.R * Cχ1 * ((C.R * Cχ1 + 1) * (6 * β₀ + CB * β₀ ^ pExp ρ + (3 + Np.eval a₀) * P₀ + 4) * (1 + x)) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hlam_le two_pos.le) (hχ1 _) (abs_nonneg _) (by positivity))
          hdZu_le' (abs_nonneg _) (by positivity)
      have hsum : |lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZu ν ρ F x +
          2 * lam * deriv χ (lam * x) * deriv (ys.rawZu ν ρ F) x| ≤
          (C.R ^ 2 * Cχ2 + 2 * C.R * Cχ1 * (C.R * Cχ1 + 1)) *
            (6 * β₀ + CB * β₀ ^ pExp ρ + (3 + Np.eval a₀) * P₀ + 4) * (1 + x) := by
        linarith only [h1, h2, h3]
      nlinarith only [hsum, hν0, hν2, abs_nonneg (lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZu ν ρ F x +
        2 * lam * deriv χ (lam * x) * deriv (ys.rawZu ν ρ F) x)]
    have hV_bd : |commV x| ≤
        (C.R ^ 2 * Cχ2 + 2 * C.R * Cχ1 * (C.R * Cχ1 + 1)) *
          (6 * β₀ + CB * β₀ ^ pExp ρ + (3 + Np.eval a₀) * P₀ + 4) * (1 + x) := by
      dsimp only [commV]
      rw [abs_neg]
      have h1 := abs_add_le (lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZv ν ρ T x)
        (2 * lam * deriv χ (lam * x) * deriv (ys.rawZv ν ρ T) x)
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg lam),
        show |(2 : ℝ)| = 2 from abs_of_pos two_pos, abs_of_pos hlam_pos] at h1
      have h2 : lam ^ 2 * |deriv (deriv χ) (lam * x)| * |ys.rawZv ν ρ T x| ≤
          C.R ^ 2 * Cχ2 * ((6 * β₀ + CB * β₀ ^ pExp ρ + (3 + Np.eval a₀) * P₀ + 4) * (1 + x)) :=
        mul_le_mul (mul_le_mul hlam2 (hχ2 _) (abs_nonneg _) (by positivity)) hZv_le' (abs_nonneg _) (by positivity)
      have h3 : 2 * lam * |deriv χ (lam * x)| * |deriv (ys.rawZv ν ρ T) x| ≤
          2 * C.R * Cχ1 * ((C.R * Cχ1 + 1) * (6 * β₀ + CB * β₀ ^ pExp ρ + (3 + Np.eval a₀) * P₀ + 4) * (1 + x)) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hlam_le two_pos.le) (hχ1 _) (abs_nonneg _) (by positivity))
          hdZv_le' (abs_nonneg _) (by positivity)
      linarith only [h1, h2, h3]
    rw [pow_one]
    dsimp only [M_env, Kchi]
    have hnn_rhs : 0 ≤ (C.R ^ 2 * Cχ2 + 2 * C.R * Cχ1 * (C.R * Cχ1 + 1)) *
        (6 * β₀ + CB * β₀ ^ pExp ρ + (3 + Np.eval a₀) * P₀ + 4) * (1 + x) := by positivity
    linarith only [hU_bd, hV_bd, hnn_rhs]
  obtain ⟨hmU, hmV, hx2⟩ := x2Norm_far_tail_bound ha1 hXi4 hM_nn 1 (by omega)
    hcommU_cont.measurable hcommV_cont.measurable hvan hbd
  refine ⟨hmU, hmV, hx2.trans ?_⟩
  -- Bound `4096 * M_env * exp(-a₀ * Xi^2 / 8) ≤ β₀^(-20)`
  have hexp_le : Real.exp (-(a₀ * ys.Xi ρ C.R ^ 2 / 8)) ≤ Real.exp (-(β₀ ^ 2 / 8)) := by
    apply Real.exp_le_exp.mpr
    have hsq : β₀ ^ 2 ≤ ys.Xi ρ C.R ^ 2 := by nlinarith only [hβpos, hXiβ]
    have hmul : β₀ ^ 2 ≤ a₀ * ys.Xi ρ C.R ^ 2 := by nlinarith only [ha1, hsq, sq_nonneg β₀]
    linarith only [hmul]
  have hβ_le_p2 : β₀ ≤ β₀ ^ (pExp ρ + 2) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hβ1 (show (1 : ℝ) ≤ pExp ρ + 2 by linarith only [hp1])
  have hβp_le_p2 : β₀ ^ pExp ρ ≤ β₀ ^ (pExp ρ + 2) :=
    Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hp1])
  have h1_le_p2 : 1 ≤ β₀ ^ (pExp ρ + 2) :=
    Real.one_le_rpow hβ1 (by linarith only [hp1])
  have h4096_M : 4096 * M_env ≤ Mpol.eval a₀ * β₀ ^ (pExp ρ + 2) := by
    have hMpol : Mpol.eval a₀ = 4096 * Kchi * (CB + 40) + 4096 * Kchi * 4 * (Np.eval a₀ * (1 + a₀)) := by
      dsimp only [Mpol]
      rw [PosPoly.eval_add, PosPoly.eval_const, PosPoly.eval_mul, PosPoly.eval_const,
        PosPoly.eval_mul, PosPoly.eval_linear]; ring
    rw [hMpol]
    have hKchi_nn : 0 ≤ Kchi := by dsimp only [Kchi]; positivity
    have h3log : 3 * Real.log β₀ ≤ β₀ := by
      have h1 : Real.log (β₀ / 9) ≤ β₀ / 9 - 1 := Real.log_le_sub_one_of_pos (by linarith only [hβpos])
      have h2 : Real.log β₀ = Real.log (β₀ / 9) + Real.log 9 := by
        rw [← Real.log_mul (by linarith only [hβpos]) (by norm_num)]; congr 1; ring
      have h3 : Real.log 9 ≤ 4 := by
        have h3a : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith only [this]
        have h9 : Real.log 9 = 2 * Real.log 3 := by
          rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
        linarith only [h3a, h9]
      linarith only [h1, h2, h3, hβ20]
    have ha_le_β : a₀ ≤ β₀ := by linarith only [ha_le, h3log]
    have hP_le_p2 : P₀ ≤ 2 * (1 + a₀) * β₀ ^ (pExp ρ + 2) := by
      have h1 : 2 * β₀ * a₀ ≤ 2 * (1 + a₀) * β₀ ^ (pExp ρ + 2) := by
        nlinarith only [hβ_le_p2, ha0, hβpos, Real.rpow_nonneg hβpos.le (pExp ρ + 2)]
      linarith only [hP_le, h1]
    have hP_le_2p2 : 3 * P₀ ≤ 6 * β₀ ^ (pExp ρ + 2) := by
      have h1 : P₀ ≤ 2 * β₀ ^ 2 := by nlinarith only [hP_le, ha_le_β, hβpos]
      have h2 : β₀ ^ 2 ≤ β₀ ^ (pExp ρ + 2) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hp1])
      linarith only [h1, h2]
    have hterm : 6 * β₀ + CB * β₀ ^ pExp ρ + (3 + Np.eval a₀) * P₀ + 4 ≤
        (CB + 40 + 4 * (Np.eval a₀ * (1 + a₀))) * β₀ ^ (pExp ρ + 2) := by
      have hNpP : Np.eval a₀ * P₀ ≤ 2 * (Np.eval a₀ * (1 + a₀)) * β₀ ^ (pExp ρ + 2) := by
        have := mul_le_mul_of_nonneg_left hP_le_p2 hNp_nn
        linarith only [this]
      have hCB_le : CB * β₀ ^ pExp ρ ≤ CB * β₀ ^ (pExp ρ + 2) :=
        mul_le_mul_of_nonneg_left hβp_le_p2 hCB0.le
      have hsplit : (3 + Np.eval a₀) * P₀ = 3 * P₀ + Np.eval a₀ * P₀ := by ring
      have hNp1a : 0 ≤ Np.eval a₀ * (1 + a₀) * β₀ ^ (pExp ρ + 2) := by positivity
      linarith only [hβ_le_p2, hCB_le, h1_le_p2, hP_le_2p2, hNpP, hsplit, hNp1a]
    dsimp only [M_env]
    have hmul := mul_le_mul_of_nonneg_left hterm (by positivity : 0 ≤ 4096 * Kchi)
    linarith only [hmul]
  have hfinal := (hβasy β₀ hβ_asy).2
  have hmono : Mpol.eval a₀ ≤ Mpol.eval (3 * Real.log β₀) := Mpol.eval_mono ha0.le ha_le
  have hMpol_nn : 0 ≤ Mpol.eval a₀ := (Mpol.eval_pos ha0.le).le
  have hprod : Mpol.eval a₀ * β₀ ^ (pExp ρ + 2) * Real.exp (-(β₀ ^ 2 / 8)) ≤ β₀ ^ (-(20 : ℝ)) := by
    have h1 : Mpol.eval a₀ * β₀ ^ (pExp ρ + 22) * Real.exp (-(β₀ ^ 2 / 8)) ≤ 1 := by
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmono (by positivity))
        (Real.exp_pos _).le).trans hfinal
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hβpos.le (-(20 : ℝ)))
    rw [one_mul] at h2
    have hpow : β₀ ^ (pExp ρ + 22) * β₀ ^ (-(20 : ℝ)) = β₀ ^ (pExp ρ + 2) := by
      rw [← Real.rpow_add hβpos]; congr 1; ring
    have heq : Mpol.eval a₀ * β₀ ^ (pExp ρ + 22) * Real.exp (-(β₀ ^ 2 / 8)) * β₀ ^ (-(20 : ℝ)) =
        Mpol.eval a₀ * β₀ ^ (pExp ρ + 2) * Real.exp (-(β₀ ^ 2 / 8)) := by
      rw [← hpow]; ring
    linarith only [h2, heq]
  exact (mul_le_mul h4096_M hexp_le (Real.exp_pos _).le (by positivity)).trans hprod

set_option maxHeartbeats 1600000 in
/-- **G3 Part (2d) (`Need.InitialStateInputs` (2d))**: initial phase-velocity estimate
`|derivWithin y.h (Icc 0 s₁) 0| ≤ (1 / 2) * Δ₀` under `ChartCtx + IsChartTrajOn'` alone! -/
theorem initialState_part2d_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hFam : uc8_familylemma_final_statement Φ.PF ρ C χ)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ)
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹)
    (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 Φ.PF C)
    (Ncent : PosPoly) (βcent : ℝ) (hMain : IsMainsecBound Φ.PF C Ncent βcent)
    (sc : ShootingConstants) :
    ∃ β2d : ℝ, Φ.β₁ ≤ β2d ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : Φ.β₁ ≤ β₀),
        β2d ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        ∀ (α : Fin 4 → ℝ),
          InAlphaRange ρ sc.M0 sc.Pf sc.Pamp (refA ν β₀) (refP ν β₀) β₀ α →
          let Fconst := fun (_ : ℝ) X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X
          let Tconst := fun (_ : ℝ) X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X
          let y₀ := initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α
          let k₀ := pinFnAt wPin ν β₀
            (y₀.remRu Φ.PF ρ χ Fconst Tconst hβ₀) (y₀.remRv Φ.PF ρ χ Fconst Tconst hβ₀)
          ∀ (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₁ : ℝ),
            ChartCtx ν ρ (familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α)
              (familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α) τmax F T y 0 s₁ →
            y.IsChartTrajOn' Φ.PF ρ χ Φ.β₁ K₀ (τmax : EReal) F T 0 (Icc 0 s₁) →
            y.β 0 = β₀ → y.K 0 = K₀ → y.h 0 = familyH0 Φ.PF β₀ hβ₀ α → y.τ 0 = 0 →
            y.k 0 = k₀ →
            |derivWithin y.h (Icc 0 s₁) 0| ≤ (1 / 2) * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
  have hν12 : 1 / 2 ≤ ν := Φ.hν1
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν12, hν2.le⟩
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  have hp_lt_32 : pExp ρ < 3 / 2 := by
    have hinv : ν⁻¹ < 3 / 2 := by rw [inv_lt_iff_one_lt_mul₀ hν0]; linarith only [hν1]
    linarith only [hpL, hinv]
  have hKm0 : 0 < C.Kminus := C.hKminus_pos
  have hKp0 : 0 < C.Kplus := lt_of_lt_of_le hKm0 C.hKmp
  have hM0_c0 : 0 < sc.M0.coeff 0 := sc.M0.pos_zero
  -- Gather all component theorems
  obtain ⟨βM, hβM_ge, hphase0⟩ := init_phase_eq_at_zero_final Φ hν1 hν2 hρ
  obtain ⟨βtrans, hβtrans_gt, htrans⟩ :=
    chart_part3_transversality_final Φ C hAdm hν1 hν2 hρ hpL hχ hK2 sc.M0 sc.Pf sc.Pamp sc.hPf1 sc.hPamp1
  obtain ⟨Nb, _, βfam, _, hFam_on⟩ :=
    hFam hν1 hν2 hρ hpL hχ sc.M0 sc.Pf sc.Pamp sc.hPf1 sc.hPamp1
  obtain ⟨_, Nadm, _, Np_adm, βadm, _, _, hAdm_on⟩ :=
    hAdm hν1 hν2 hρ hpL hχ hK2 sc.M0 sc.Pf sc.Pamp sc.hPf1 sc.hPamp1
  obtain ⟨Nc, _, Nσ, βσ, _, hσ_all⟩ := central_bounds_final Φ hν1 hν2 C
  obtain ⟨_, _, _, βfive, _, _, _, hfive⟩ := frozenallv4_five_final Φ
  obtain ⟨Np, _, _, _, _, βph, _, _, _, _, hph⟩ := profileHypH1_H9_final Φ C
  obtain ⟨βe, _, heps⟩ := alphaEpsStar_le_poly_final Φ hρ sc.M0 sc.Pf sc.Pamp Np_adm Nadm sc.hPf1 sc.hPamp1
  obtain ⟨βt, _, htail⟩ := init_tail_x2Norm_bounds Φ hρ C hχ
  obtain ⟨Nnl, βnl, _, hnl⟩ :=
    sigmaFn_nonlinExp_init_bound Φ hν1 hν2 hρ hpL hχ hK2 hAdm sc.M0 sc.Pf sc.Pamp sc.hPf1 sc.hPamp1
  obtain ⟨NfaDot, βfaDot, _, hfaDot⟩ := sigmaFn_faDot_bound_final Φ hν1 hν2 C
  obtain ⟨Nσdot, βσdot, _, hσdot⟩ := sigmaDotFn_bound_final Φ
  obtain ⟨βcomm, _, hcomm⟩ :=
    commutator_tail_bound_init Φ hν1 hν2 hρ hpL hχ hK2 hAdm sc.M0 sc.Pf sc.Pamp sc.hPf1 sc.hPamp1
  obtain ⟨Cy, βy, hCy0, _, hyh_all⟩ := yh_xNorm_le hν12 hν2
  obtain ⟨βell, _, hell⟩ := refColAt_ouRep_and_ell_eq_one Φ.hwPin
  obtain ⟨βsd, hsd_mem⟩ := memLp_refSdot_and_F0 hνI
  obtain ⟨βode, _, hode⟩ := prof_physODE_and_smooth
  obtain ⟨βmc, _, hmc⟩ := modes_classical_infty (SmoothPack.ofFinal Φ)
  obtain ⟨βrc, hrc⟩ := refCols_contDiff_infty (SmoothPack.ofFinal Φ)
  -- Constants for `B₀` lower/upper bounds on `K₀ ∈ [C.Kminus, C.Kplus]`
  let cBlo : ℝ := ((ρ : ℝ) * C.Kplus) ^ (-pExp ρ)
  let cBhi : ℝ := ((ρ : ℝ) * C.Kminus) ^ (-pExp ρ)
  have hcBlo0 : 0 < cBlo := Real.rpow_pos_of_pos (mul_pos hρ0 hKp0) _
  have hcBhi0 : 0 < cBhi := Real.rpow_pos_of_pos (mul_pos hρ0 hKm0) _
  let Ce : ℝ := 8 / (pExp ρ * cBlo)
  have hCe0 : 0 < Ce := div_pos (by norm_num) (mul_pos (by linarith only [hp1]) hcBlo0)
  -- Polynomial envelopes for the 7 terms of `chartPhaseRhsH0(0)` (each decaying like `β^(-1/2)` or faster!)
  let P_lin : PosPoly := PosPoly.linear 1 1 one_pos zero_le_one
  let P_eps : PosPoly := (P_lin.smulPos Ce hCe0).add (Ncent.smulPos 2 two_pos)
  let P_b : PosPoly := Nb.mul sc.M0
  -- (a) `p * cBhi * Ncent(3 log β) * β^{-(ν⁻¹ - p)} ≤ 1` (for `p B₀ μ₀ ≤ a₀`) and `2 * 4 ≤ p * cBlo * β^p`
  let P_pBμ : PosPoly := Ncent.smulPos (pExp ρ * cBhi) (mul_pos (by linarith only [hp1]) hcBhi0)
  -- (b) Term 2 + Term 3 + Term 4 + Term 5 + Term 6 + Term 7 total decay envelope against `Δ₀`
  let P_t2 : PosPoly :=
    ((Nc.mul (P_lin.add P_eps)).smulPos (sc.M0.coeff 0)⁻¹ (inv_pos.mpr hM0_c0)).add
    ((Nc.mul ((Ncent.smulPos 4 (by norm_num)).add P_eps)).smulPos 3 (by norm_num))
  let P_t3 : PosPoly :=
    ((P_lin.mul Nb).mul (Nσ.mul (((Nadm.mul Nadm).mul sc.M0).smulPos 8 (by norm_num)))).smulPos 2 two_pos |>.add
    ((P_lin.mul Nb).mul Nσ |>.smulPos 4 (by norm_num))
  let P_t4a : PosPoly := (Nnl.mul sc.M0).add
    (Nnl.smulPos (cBlo⁻¹ * (sc.M0.coeff 0)⁻¹) (by positivity))
  let P_t4b : PosPoly :=
    ((Nσ.mul ((Np.smulPos (2 * Ce) (by positivity)).mul P_lin |>.add (P_eps.smulPos Cy hCy0))).smulPos
      (sc.M0.coeff 0)⁻¹ (inv_pos.mpr hM0_c0)).add
    (Nσ.mul (Ncent.mul ((Nb.mul Np).smulPos 2 two_pos |>.add (Nadm.add (PosPoly.const 1 one_pos)))))
  let P_t4d : PosPoly := Nσ.smulPos (sc.M0.coeff 0)⁻¹ (inv_pos.mpr hM0_c0)
  let P_t567 : PosPoly :=
    ((Nb.mul (P_lin.mul NfaDot)).smulPos Ce hCe0).add
    ((Nb.mul (P_eps.mul (Nσ.mul Np))).add
      ((P_lin.mul (Nσdot.mul ((Nadm.add (Nb.mul Np)).add (PosPoly.const 1 one_pos)))).smulPos Ce hCe0))
  let P_tot : PosPoly := ((((P_t2.add P_t3).add P_t4a).add P_t4b).add P_t4d).add P_t567
  have ht_b := P_b.tendsto_eval_three_log_mul_rpow_neg (sub_pos.mpr hp1)
  have ht_pBμ := P_pBμ.tendsto_eval_three_log_mul_rpow_neg (sub_pos.mpr hpL)
  have ht_tot := P_tot.tendsto_eval_three_log_mul_rpow_neg (show (0 : ℝ) < 1 / 2 by norm_num)
  have ht_B : Tendsto (fun β : ℝ => (16 / (pExp ρ * cBlo)) * β ^ (-pExp ρ)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < pExp ρ by linarith only [hp1])).const_mul
      (16 / (pExp ρ * cBlo))
    simpa only [mul_zero] using h1
  have ht_c0 := (PosPoly.const (sc.M0.coeff 0)⁻¹ (inv_pos.mpr hM0_c0)).tendsto_eval_three_log_mul_rpow_neg
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨βasy, hβasy⟩ := eventually_atTop.mp
    ((((ht_b.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).and
       (ht_pBμ.eventually (Iic_mem_nhds one_pos))).and
      ((ht_tot.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
       (ht_B.eventually (Iic_mem_nhds one_pos)))).and
      (ht_c0.eventually (Iic_mem_nhds one_pos)))
  let β2d : ℝ :=
    max (max (max (max (βM + 1) βtrans) (max βcent βfam)) (max (max βadm βσ) (max βfive βph)))
        (max (max (max βe βt) (max βnl βfaDot))
             (max (max βσdot βcomm) (max (max βy βell) (max (max βsd βode) (max (max (βmc + 1) (βrc + 1)) (max βasy 16))))))
  refine ⟨β2d,
    le_trans (le_trans (le_max_left Φ.β₁ 1) hβM_ge)
      (le_trans (le_of_lt (lt_add_one βM))
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))),
    fun β₀ K₀ hβ₀ hge hKlo hKhi α hα F T τmax y s₁ hctx hTraj hyβ hyK hyh hyτ hyk => ?_⟩
  -- Unpack all threshold inequalities cleanly
  have hA := (le_max_left _ _).trans hge
  have hB := (le_max_right _ _).trans hge
  have hA1 := (le_max_left _ _).trans hA
  have hA2 := (le_max_right _ _).trans hA
  have hB1 := (le_max_left _ _).trans hB
  have hB2 := (le_max_right _ _).trans hB
  have hβ_M : βM < β₀ := lt_of_lt_of_le (lt_add_one _) (((le_max_left _ _).trans (le_max_left _ _)).trans hA1)
  have hβ_trans : βtrans ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hA1
  have hβ_cent : βcent ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hA1
  have hβ_fam : βfam ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hA1
  have hβ_adm : βadm ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hA2
  have hβ_σ : βσ ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hA2
  have hβ_five : βfive ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hA2
  have hβ_ph : βph ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hA2
  have hβ_e : βe ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hB1
  have hβ_t : βt ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hB1
  have hβ_nl : βnl ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hB1
  have hβ_faDot : βfaDot ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hB1
  have hβ_σdot : βσdot ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hB2
  have hβ_comm : βcomm ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hB2
  have hB2R := (le_max_right _ _).trans hB2
  have hβ_y : βy ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hB2R
  have hβ_ell : βell ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hB2R
  have hB2RR := (le_max_right _ _).trans hB2R
  have hβ_sd : βsd ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hB2RR
  have hβ_ode : βode ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hB2RR
  have hB2RRR := (le_max_right _ _).trans hB2RR
  have hβ_mc : βmc < β₀ := lt_of_lt_of_le (lt_add_one _) (((le_max_left _ _).trans (le_max_left _ _)).trans hB2RRR)
  have hβ_rc : βrc < β₀ := lt_of_lt_of_le (lt_add_one _) (((le_max_right _ _).trans (le_max_left _ _)).trans hB2RRR)
  have hβ_asy : βasy ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hB2RRR
  have hβ16 : 16 ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hB2RRR
  have hβpos : 0 < β₀ := by linarith only [hβ16]
  have hβ1 : 1 ≤ β₀ := by linarith only [hβ16]
  -- Core scales and state identification at `s = 0`
  let a₀ := refA ν β₀
  let P₀ := refP ν β₀
  let μ₀ := refMu ν β₀
  let Δ₀ := deltaScale sc.M0 ρ a₀ β₀
  let S₀ := Φ.PF.five β₀ hβ₀
  let Fconst := fun (_ : ℝ) X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X
  let Tconst := fun (_ : ℝ) X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X
  let y₀ := initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α
  let k₀ := pinFnAt wPin ν β₀
    (y₀.remRu Φ.PF ρ χ Fconst Tconst hβ₀) (y₀.remRv Φ.PF ρ χ Fconst Tconst hβ₀)
  let y₀m : ChartState := ⟨β₀, K₀, familyH0 Φ.PF β₀ hβ₀ α, k₀, 0⟩
  have hProf := hMain.2 β₀ hβ₀ hβ_cent
  have ha1 : 1 ≤ a₀ := hProf.1
  have ha0 : 0 < a₀ := by linarith only [ha1]
  have ha_le : a₀ ≤ 3 * Real.log β₀ := hProf.2.1
  have hμ0 : 0 ≤ μ₀ := hProf.2.2.1
  have hμ_le : μ₀ ≤ Ncent.eval a₀ * β₀ ^ (-ν⁻¹) := hProf.2.2.2.1
  have hP_ge_β : β₀ ≤ P₀ := hProf.2.2.2.2.1
  have hP0 : 0 < P₀ := by linarith only [hβpos, hP_ge_β]
  have hP1 : 1 ≤ P₀ := by linarith only [hβ1, hP_ge_β]
  have hΔ0 : 0 < Δ₀ := mul_pos (sc.M0.eval_pos ha0.le) (Real.rpow_pos_of_pos hβpos _)
  have hM0_ge : sc.M0.coeff 0 ≤ sc.M0.eval a₀ := posPoly_coeff0_le_eval_g5 sc.M0 ha0.le
  have hΔ_lo : β₀ ^ (-(1 : ℝ)) ≤ (sc.M0.coeff 0)⁻¹ * Δ₀ := by
    have hpow : β₀ ^ (-(1 : ℝ)) ≤ β₀ ^ (1 - pExp ρ) :=
      Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hp_lt_32])
    have h1 : sc.M0.coeff 0 * β₀ ^ (-(1 : ℝ)) ≤ Δ₀ :=
      mul_le_mul hM0_ge hpow (Real.rpow_nonneg hβpos.le _) (sc.M0.eval_pos ha0.le).le
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hM0_c0).le
    rwa [← mul_assoc, inv_mul_cancel₀ hM0_c0.ne', one_mul] at h2
  have hPamp_rec1 : sc.Pamp.recip a₀ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_trans sc.hPamp1 (posPoly_coeff0_le_eval_g5 sc.Pamp ha0.le))
  -- Identify `y.state 0 = y₀m` and `F 0 = Fconst 0`, `T 0 = Tconst 0`
  have hFT0 : ∀ X, F 0 X = Fconst 0 X ∧ T 0 X = Tconst 0 X := fun X =>
    ⟨hctx.sol.initial_F X, hctx.sol.initial_T X⟩
  have hyst_eq : y.state 0 = y₀m := by
    change ChartState.mk (y.β 0) (y.K 0) (y.h 0) (y.k 0) (y.τ 0) =
      ChartState.mk β₀ K₀ (familyH0 Φ.PF β₀ hβ₀ α) k₀ 0
    rw [hyβ, hyK, hyh, hyk, hyτ]
  have hβ_st : Φ.β₁ ≤ y.β 0 := by rw [hyβ]; exact hβ₀
  -- Asymptotic inequalities from `hβasy`
  obtain ⟨⟨⟨hasy_b, hasy_pBμ⟩, ⟨hasy_tot, hasy_B⟩⟩, hasy_c0⟩ := hβasy β₀ hβ_asy
  -- `B₀`, `calWdot`, `e₀`, `ε₀`, `b₀`, `h₀`, `A₀` bounds
  let B₀ := (y.state 0).B ρ
  let e₀ := (y.state 0).speedE ν ρ
  let ε₀ := (y.state 0).eps ν ρ
  have hB0_eq : B₀ = chartB ρ β₀ K₀ := by
    dsimp only [B₀]; unfold ChartState.B ChartTraj.state; rw [hyβ, hyK]
  have hB_lo : cBlo * β₀ ^ pExp ρ ≤ B₀ := by
    rw [hB0_eq]; unfold chartB
    have h1 : β₀ / ((ρ : ℝ) * C.Kplus) ≤ β₀ / ((ρ : ℝ) * K₀) :=
      div_le_div_of_nonneg_left hβpos.le (mul_pos hρ0 (lt_of_lt_of_le hKm0 hKlo))
        (mul_le_mul_of_nonneg_left hKhi hρ0.le)
    have h2 := Real.rpow_le_rpow (div_nonneg hβpos.le (by positivity)) h1 (by linarith only [hp1])
    have heq : (β₀ / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ = cBlo * β₀ ^ pExp ρ := by
      dsimp only [cBlo]
      rw [div_eq_mul_inv, Real.mul_rpow hβpos.le (inv_nonneg.mpr (by positivity)),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), mul_comm]
    linarith only [h2, heq]
  have hB_hi : B₀ ≤ cBhi * β₀ ^ pExp ρ := by
    rw [hB0_eq]; unfold chartB
    have hK0_pos : 0 < K₀ := lt_of_lt_of_le hKm0 hKlo
    have h1 : β₀ / ((ρ : ℝ) * K₀) ≤ β₀ / ((ρ : ℝ) * C.Kminus) :=
      div_le_div_of_nonneg_left hβpos.le (mul_pos hρ0 hKm0) (mul_le_mul_of_nonneg_left hKlo hρ0.le)
    have h2 := Real.rpow_le_rpow (div_nonneg hβpos.le (by positivity)) h1 (by linarith only [hp1])
    have heq : (β₀ / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ = cBhi * β₀ ^ pExp ρ := by
      dsimp only [cBhi]
      rw [div_eq_mul_inv, Real.mul_rpow hβpos.le (inv_nonneg.mpr (by positivity)),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), mul_comm]
    linarith only [h2, heq]
  have hB0_pos : 0 < B₀ := lt_of_lt_of_le (mul_pos hcBlo0 (Real.rpow_pos_of_pos hβpos _)) hB_lo
  have hBinv_le : B₀⁻¹ ≤ cBlo⁻¹ * β₀ ^ (-pExp ρ) := by
    calc B₀⁻¹ ≤ (cBlo * β₀ ^ pExp ρ)⁻¹ := (inv_le_inv₀ hB0_pos (mul_pos hcBlo0 (Real.rpow_pos_of_pos hβpos _))).mpr hB_lo
      _ = cBlo⁻¹ * β₀ ^ (-pExp ρ) := by rw [mul_inv, ← Real.rpow_neg hβpos.le, mul_comm]
  have hWd_bd : 0 ≤ calWdot β₀ ∧ calWdot β₀ ≤ 4 := by
    unfold calWdot
    have hlog1 : 1 ≤ Real.log β₀ := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) (by linarith only [Real.exp_one_lt_d9, hβ16])
    refine ⟨add_nonneg two_pos.le (div_nonneg two_pos.le (by linarith only [hlog1])), ?_⟩
    have h2 : 2 / Real.log β₀ ≤ 2 := (div_le_iff₀ (by linarith only [hlog1])).mpr (by linarith only [hlog1])
    linarith only [h2]
  have hWd_lt_pB : 2 * calWdot β₀ < pExp ρ * B₀ := by
    have h1 : 16 ≤ pExp ρ * cBlo * β₀ ^ pExp ρ := by
      have hmul := mul_le_mul_of_nonneg_right hasy_B (Real.rpow_nonneg hβpos.le (pExp ρ))
      rw [one_mul, mul_assoc, ← Real.rpow_add hβpos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
      exact (div_le_iff₀ (mul_pos (by linarith only [hp1]) hcBlo0)).mp hmul |>.trans (by linarith only [mul_le_mul_of_nonneg_left (le_refl (β₀ ^ pExp ρ)) (mul_pos (by linarith only [hp1]) hcBlo0).le])
    have h2 : pExp ρ * cBlo * β₀ ^ pExp ρ ≤ pExp ρ * B₀ := by
      have := mul_le_mul_of_nonneg_left hB_lo (by linarith only [hp1] : 0 ≤ pExp ρ); linarith only [this]
    linarith only [hWd_bd.2, h1, h2]
  have hfam_pt := (hFam_on β₀ K₀ hβ₀ hβ_fam hKlo hKhi).2.2.2.2.2.1 α hα
  have hb0_fam : |familyB0 Φ.PF β₀ hβ₀ α| ≤ Nb.eval a₀ * Δ₀ := hfam_pt.1
  have hb0_small : |familyB0 Φ.PF β₀ hβ₀ α| ≤ 1 / 8 := by
    have h1 : Nb.eval a₀ * Δ₀ = P_b.eval a₀ * β₀ ^ (-(pExp ρ - 1)) := by
      dsimp only [Δ₀, deltaScale, P_b]; rw [PosPoly.eval_mul, show (1 : ℝ) - pExp ρ = -(pExp ρ - 1) by ring]; ring
    have h2 := (mul_le_mul_of_nonneg_right (P_b.eval_mono ha0.le ha_le) (Real.rpow_nonneg hβpos.le _)).trans hasy_b
    linarith only [hb0_fam, h1, h2]
  have hh0_le : |familyH0 Φ.PF β₀ hβ₀ α| ≤ 1 / 4 := by
    unfold familyH0
    have harg : 3 / 4 ≤ 1 + 2 * familyB0 Φ.PF β₀ hβ₀ α ∧ 1 + 2 * familyB0 Φ.PF β₀ hβ₀ α ≤ 5 / 4 := by
      have hab := abs_le.mp hb0_small; constructor <;> linarith only [hab.1, hab.2]
    have hlo : -(1 / 2 : ℝ) ≤ Real.log (1 + 2 * familyB0 Φ.PF β₀ hβ₀ α) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith only [harg.1] : 0 < 1 + 2 * familyB0 Φ.PF β₀ hβ₀ α))
      rw [Real.log_inv] at h1
      have h2 : (1 + 2 * familyB0 Φ.PF β₀ hβ₀ α)⁻¹ ≤ 4 / 3 := by
        rw [inv_le_comm₀ (by linarith only [harg.1]) (by norm_num)]; linarith only [harg.1]
      linarith only [h1, h2]
    have hhi : Real.log (1 + 2 * familyB0 Φ.PF β₀ hβ₀ α) ≤ 1 / 2 := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith only [harg.1] : 0 < 1 + 2 * familyB0 Φ.PF β₀ hβ₀ α)
      linarith only [h1, harg.2]
    rw [abs_div, show |(2 : ℝ)| = 2 from abs_of_pos two_pos, div_le_iff₀ two_pos, abs_le]
    constructor <;> linarith only [hlo, hhi]
  have hys_b_eq : (y.state 0).b = familyB0 Φ.PF β₀ hβ₀ α := by
    unfold ChartState.b ChartTraj.state; rw [hyh]; unfold familyH0
    have harg_pos : 0 < 1 + 2 * familyB0 Φ.PF β₀ hβ₀ α := by
      have hab := abs_le.mp hb0_small; linarith only [hab.1]
    rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log harg_pos]; ring
  have hys_A_bd : 0 < (y.state 0).A ∧ (y.state 0).A ≤ 2 := by
    unfold ChartState.A ChartTraj.state; rw [hyh]
    refine ⟨Real.exp_pos _, ?_⟩
    have h1 : 2 * familyH0 Φ.PF β₀ hβ₀ α ≤ 1 / 2 := by linarith only [(abs_le.mp hh0_le).2]
    exact (Real.exp_le_exp.mpr h1).trans (by
      have h2 := Real.exp_one_lt_d9
      have h3 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith only [h2, h3, Real.exp_pos (1 / 2 : ℝ)])
  have hpBμ_le : pExp ρ * B₀ * μ₀ ≤ a₀ := by
    have h1 : pExp ρ * B₀ * μ₀ ≤ P_pBμ.eval a₀ * β₀ ^ (-(ν⁻¹ - pExp ρ)) := by
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hB_hi (by linarith only [hp1] : 0 ≤ pExp ρ)) hμ_le
        hμ0 (by positivity)
      have hpow : β₀ ^ pExp ρ * β₀ ^ (-ν⁻¹) = β₀ ^ (-(ν⁻¹ - pExp ρ)) := by
        rw [← Real.rpow_add hβpos]; congr 1; ring
      dsimp only [P_pBμ]; rw [PosPoly.eval_smulPos]
      calc pExp ρ * B₀ * μ₀ ≤ pExp ρ * (cBhi * β₀ ^ pExp ρ) * (Ncent.eval a₀ * β₀ ^ (-ν⁻¹)) := h2
        _ = pExp ρ * cBhi * Ncent.eval a₀ * (β₀ ^ pExp ρ * β₀ ^ (-ν⁻¹)) := by ring
        _ = pExp ρ * cBhi * Ncent.eval a₀ * β₀ ^ (-(ν⁻¹ - pExp ρ)) := by rw [hpow]
    have h2 := (mul_le_mul_of_nonneg_right (P_pBμ.eval_mono ha0.le ha_le) (Real.rpow_nonneg hβpos.le _)).trans hasy_pBμ
    linarith only [h1, h2, ha1]
  have he0_bd : 0 ≤ e₀ ∧ e₀ ≤ Ce * a₀ * β₀ ^ (-pExp ρ) := by
    have hcb := chart_speed_bounds hys_A_bd.1 ha0 (mul_pos (by linarith only [hp1]) hB0_pos) hμ0
      hpBμ_le hWd_bd.1 hWd_lt_pB.le
    have he_eq : e₀ = chartSpeed (y.state 0).A a₀ (pExp ρ * B₀) μ₀ (calWdot β₀) := by
      dsimp only [e₀, B₀]; unfold ChartState.speedE ChartState.a ChartState.mu ChartTraj.state
      rw [hyβ]
    rw [he_eq]
    refine ⟨le_trans (div_nonneg (mul_nonneg hys_A_bd.1.le ha0.le)
      (mul_nonneg (by linarith only [hp1]) hB0_pos.le)) hcb.1, hcb.2.trans ?_⟩
    have h1 : 4 * (y.state 0).A * a₀ / (pExp ρ * B₀) ≤ 8 * a₀ / (pExp ρ * (cBlo * β₀ ^ pExp ρ)) :=
      div_le_div₀ (by positivity) (by nlinarith only [hys_A_bd.2, ha0])
        (mul_pos (by linarith only [hp1]) (mul_pos hcBlo0 (Real.rpow_pos_of_pos hβpos _)))
        (mul_le_mul_of_nonneg_left hB_lo (by linarith only [hp1] : 0 ≤ pExp ρ))
    have h2 : 8 * a₀ / (pExp ρ * (cBlo * β₀ ^ pExp ρ)) = Ce * a₀ * β₀ ^ (-pExp ρ) := by
      dsimp only [Ce]; rw [Real.rpow_neg hβpos.le]; field_simp [(by linarith only [hp1] : pExp ρ ≠ 0), hcBlo0.ne']
    linarith only [h1, h2]
  have hε0_bd : 0 ≤ ε₀ ∧ ε₀ ≤ P_eps.eval a₀ * β₀ ^ (-pExp ρ) := by
    have hε_eq : ε₀ = e₀ + (y.state 0).A * μ₀ := by
      dsimp only [ε₀, e₀]; unfold ChartState.eps ChartState.mu ChartTraj.state; rw [hyβ]
    rw [hε_eq]
    refine ⟨add_nonneg he0_bd.1 (mul_nonneg hys_A_bd.1.le hμ0), ?_⟩
    have hμp : β₀ ^ (-ν⁻¹) ≤ β₀ ^ (-pExp ρ) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hpL])
    have hAμ : (y.state 0).A * μ₀ ≤ 2 * Ncent.eval a₀ * β₀ ^ (-pExp ρ) := by
      calc (y.state 0).A * μ₀ ≤ 2 * (Ncent.eval a₀ * β₀ ^ (-ν⁻¹)) :=
            mul_le_mul hys_A_bd.2 hμ_le hμ0 two_pos.le
        _ ≤ 2 * (Ncent.eval a₀ * β₀ ^ (-pExp ρ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμp (Ncent.eval_pos ha0.le).le) two_pos.le
        _ = 2 * Ncent.eval a₀ * β₀ ^ (-pExp ρ) := by ring
    have hPeps : P_eps.eval a₀ = Ce * (1 + a₀) + 2 * Ncent.eval a₀ := by
      dsimp only [P_eps, P_lin]
      rw [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_linear, PosPoly.eval_smulPos]; ring
    rw [hPeps]
    have ha_le1a : Ce * a₀ * β₀ ^ (-pExp ρ) ≤ Ce * (1 + a₀) * β₀ ^ (-pExp ρ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [ha0]) hCe0.le)
        (Real.rpow_nonneg hβpos.le _)
    linarith only [he0_bd.2, hAμ, ha_le1a]
  -- Apply `init_phase_eq_at_zero_final` at `s = 0`!
  have hadm_pt := (hAdm_on β₀ K₀ hβ₀ hβ_adm hKlo hKhi).2 α hα
  have hAdmF : IsAdmissibleDatum (familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α) := hadm_pt.1
  have hAdmT : IsAdmissibleDatum (familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α) := hadm_pt.2.1
  have hphase_eq : derivWithin y.h (Icc 0 s₁) 0 * (y.state 0).dPhaseG Φ.PF ρ χ F T hβ_st =
      chartPhaseRhsH0 Φ.PF ρ χ F T y (Icc 0 s₁) 0 hβ_st := by
    -- Boundedness of `dilOp (cutVu 0)` and `dilOp (cutVv 0)` on `(0, max (2 R) 1 / lam + 1)` by compactness
    obtain ⟨_, hpf_sm, hpw_sm⟩ := hode ν hνI β₀ hβ_ode
    have hVu_c1 : ContDiff ℝ ∞ ((y.state 0).cutVu ν ρ χ F) := by
      have heq : (y.state 0).cutVu ν ρ χ F = fun x =>
          χ ((y.state 0).lam ρ * x) * ((y.state 0).q * ν * familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α ((y.state 0).lam ρ * x) - profF ν β₀ x) := by
        funext x; unfold ChartState.cutVu ChartState.rawZu
        change χ _ * ((y.state 0).q * ν * F (y.τ 0) ((y.state 0).lam ρ * x) - profF ν (y.β 0) x) = _
        rw [hyτ, hyβ, (hFT0 _).1]
      rw [heq]
      exact (hχ.1.comp (contDiff_const.mul contDiff_id)).mul
        ((contDiff_const.mul (hAdmF.smooth.comp (contDiff_const.mul contDiff_id))).sub hpf_sm)
    have hVv_c1 : ContDiff ℝ ∞ ((y.state 0).cutVv ν ρ χ T) := by
      have heq : (y.state 0).cutVv ν ρ χ T = fun x =>
          χ ((y.state 0).lam ρ * x) * ((y.state 0).q * (familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α ((y.state 0).lam ρ * x) - (y.state 0).Theta ρ) - profW ν β₀ x + (y.state 0).Wh) := by
        funext x; unfold ChartState.cutVv ChartState.rawZv
        change χ _ * ((y.state 0).q * (T (y.τ 0) ((y.state 0).lam ρ * x) - (y.state 0).Theta ρ) - profW ν (y.β 0) x + (y.state 0).Wh) = _
        rw [hyτ, hyβ, (hFT0 _).2]
      rw [heq]
      exact (hχ.1.comp (contDiff_const.mul contDiff_id)).mul
        (((contDiff_const.mul ((hAdmT.smooth.comp (contDiff_const.mul contDiff_id)).sub contDiff_const)).sub hpw_sm).add contDiff_const)
    have hdil_bdd : ∃ Md : ℝ, ∀ x ∈ Ioo 0 (max (2 * C.R) 1 / (y.state 0).lam ρ + 1),
        |dilOp ((y.state 0).cutVu ν ρ χ F) x| ≤ Md ∧ |dilOp ((y.state 0).cutVv ν ρ χ T) x| ≤ Md := by
      let Xtop : ℝ := max (2 * C.R) 1 / (y.state 0).lam ρ + 1
      have hXtop_pos : 0 < Xtop := by
        dsimp only [Xtop]
        have h1 : 0 < max (2 * C.R) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
        have h2 : 0 < (y.state 0).lam ρ := Real.exp_pos _
        positivity
      have hcu : Continuous (fun x => |dilOp ((y.state 0).cutVu ν ρ χ F) x|) :=
        (continuous_id.mul (hVu_c1.continuous_deriv (by simp))).neg.abs
      have hcv : Continuous (fun x => |dilOp ((y.state 0).cutVv ν ρ χ T) x|) :=
        (continuous_id.mul (hVv_c1.continuous_deriv (by simp))).neg.abs
      obtain ⟨xu, _, hxu⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hXtop_pos.le⟩ hcu.continuousOn
      obtain ⟨xv, _, hxv⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hXtop_pos.le⟩ hcv.continuousOn
      refine ⟨max |dilOp ((y.state 0).cutVu ν ρ χ F) xu| |dilOp ((y.state 0).cutVv ν ρ χ T) xv|, fun x hx => ?_⟩
      exact ⟨(hxu ⟨hx.1.le, hx.2.le⟩).trans (le_max_left _ _), (hxv ⟨hx.1.le, hx.2.le⟩).trans (le_max_right _ _)⟩
    exact hphase0 hχ C.hR_pos hctx hTraj (by rw [hyβ]; exact hβ_M) hyτ
      (by rw [hyβ, hyK]; exact hB0_eq ▸ hWd_lt_pB)
      (hAdmF.smooth.of_le (by simp)).contDiffOn (hAdmT.smooth.of_le (by simp)).contDiffOn hdil_bdd hβ_st
  -- Lower bound `1 / 2 ≤ (y.state 0).dPhaseG` via `chart_part3_transversality_final`
  have hdG_ge : 1 / 2 ≤ (y.state 0).dPhaseG Φ.PF ρ χ F T hβ_st := by
    have htr := htrans β₀ K₀ hβ₀ α hβ_trans hKlo hKhi hα
    have hcg := chartState_congr_tau_zero_g5 Φ.PF ρ C χ (fun X => (hFT0 X).1) (fun X => (hFT0 X).2) y₀m rfl hβ₀
    have hst_dG : (y.state 0).dPhaseG Φ.PF ρ χ F T hβ_st = y₀m.dPhaseG Φ.PF ρ χ F T hβ₀ := by
      have : ∀ (s1 s2 : ChartState) (h1 : Φ.β₁ ≤ s1.β) (h2 : Φ.β₁ ≤ s2.β),
          s1 = s2 → s1.dPhaseG Φ.PF ρ χ F T h1 = s2.dPhaseG Φ.PF ρ χ F T h2 := by
        rintro s1 _ h1 h2 rfl; rfl
      exact this (y.state 0) y₀m hβ_st hβ₀ hyst_eq
    rw [hst_dG, hcg.2.2.2.2.2.2.2.2.2.1]; exact htr
  -- Sufficient to prove `|chartPhaseRhsH0 ... 0 hβ_st| ≤ (1 / 4) * Δ₀`!
  suffices hrhs_bd : |chartPhaseRhsH0 Φ.PF ρ χ F T y (Icc 0 s₁) 0 hβ_st| ≤ (1 / 4) * Δ₀ by
    have h1 : |derivWithin y.h (Icc 0 s₁) 0| * (1 / 2) ≤
        |derivWithin y.h (Icc 0 s₁) 0 * (y.state 0).dPhaseG Φ.PF ρ χ F T hβ_st| := by
      rw [abs_mul, abs_of_pos (by linarith only [hdG_ge] : 0 < (y.state 0).dPhaseG Φ.PF ρ χ F T hβ_st)]
      exact mul_le_mul_of_nonneg_left hdG_ge (abs_nonneg _)
    rw [hphase_eq] at h1
    linarith only [h1, hrhs_bd]
  -- Rewrite `(y.β 0, hβ_st)`-dependent objects to `(β₀, hβ₀)` cleanly via `hcg` and `hyst_eq`
  have hcg := chartState_congr_tau_zero_g5 Φ.PF ρ C χ (fun X => (hFT0 X).1) (fun X => (hFT0 X).2) y₀m rfl hβ₀
  have hS_congr : ∀ {γ : Type} (fn : ∀ (b : ℝ), Φ.β₁ ≤ b → γ), fn (y.β 0) hβ_st = fn β₀ hβ₀ := by
    intro γ fn
    have : ∀ (b1 b2 : ℝ) (h1 : Φ.β₁ ≤ b1) (h2 : Φ.β₁ ≤ b2), b1 = b2 → fn b1 h1 = fn b2 h2 := by
      rintro b1 _ h1 h2 rfl; rfl
    exact this (y.β 0) β₀ hβ_st hβ₀ hyβ
  have hst_congr : ∀ {γ : Type} (fn : ∀ (st : ChartState), Φ.β₁ ≤ st.β → γ),
      fn (y.state 0) hβ_st = fn y₀m hβ₀ := by
    intro γ fn
    have : ∀ (s1 s2 : ChartState) (h1 : Φ.β₁ ≤ s1.β) (h2 : Φ.β₁ ≤ s2.β),
        s1 = s2 → fn s1 h1 = fn s2 h2 := by rintro s1 _ h1 h2 rfl; rfl
    exact this (y.state 0) y₀m hβ_st hβ₀ hyst_eq
  -- Unfold `chartPhaseRhsH0` into 7 additive pieces at `(β₀, hβ₀)`
  have hσ_pt := hσ_all β₀ hβ₀ hβ_σ
  have h5_pt := hfive β₀ hβ₀ hβ_five
  have hPH := hph β₀ hβ_ph
  have htail_pt := htail β₀ K₀ (familyH0 Φ.PF β₀ hβ₀ α) k₀ hβ₀ hβ_t hKlo hKhi hh0_le
  -- Positivity witnesses for `PosPoly.eval` used across Terms 2–7
  have hNc_nn : 0 ≤ Nc.eval a₀ := (Nc.eval_pos ha0.le).le
  have hPeps_nn : 0 ≤ P_eps.eval a₀ := (P_eps.eval_pos ha0.le).le
  have hNcent_nn : 0 ≤ Ncent.eval a₀ := (Ncent.eval_pos ha0.le).le
  have hNσ_nn : 0 ≤ Nσ.eval a₀ := (Nσ.eval_pos ha0.le).le
  have hNadm_nn : 0 ≤ Nadm.eval a₀ := (Nadm.eval_pos ha0.le).le
  have hM0_nn : 0 ≤ sc.M0.eval a₀ := (sc.M0.eval_pos ha0.le).le
  have hNnl_nn : 0 ≤ Nnl.eval a₀ := (Nnl.eval_pos ha0.le).le
  have hNp_nn : 0 ≤ Np.eval a₀ := (Np.eval_pos ha0.le).le
  have hNb_nn : 0 ≤ Nb.eval a₀ := (Nb.eval_pos ha0.le).le
  have hNfaDot_nn : 0 ≤ NfaDot.eval a₀ := (NfaDot.eval_pos ha0.le).le
  have hNσdot_nn : 0 ≤ Nσdot.eval a₀ := (Nσdot.eval_pos ha0.le).le
  -- Term 1: `phik = 0`
  have hT1 : (y.state 0).phik Φ.PF ρ χ F T hβ_st = 0 := by
    have hru : (y.state 0).remRu Φ.PF ρ χ F T hβ_st = y₀.remRu Φ.PF ρ χ Fconst Tconst hβ₀ := by
      rw [hst_congr (fun st hb => st.remRu Φ.PF ρ χ F T hb), hcg.2.2.2.2.2.1]; rfl
    have hrv : (y.state 0).remRv Φ.PF ρ χ F T hβ_st = y₀.remRv Φ.PF ρ χ Fconst Tconst hβ₀ := by
      rw [hst_congr (fun st hb => st.remRv Φ.PF ρ χ F T hb), hcg.2.2.2.2.2.2.1]; rfl
    unfold ChartState.phik
    rw [hru, hrv]
    change (y.state 0).P ν * (pinFnAt wPin ν (y.β 0) _ _ - y.k 0) = 0
    rw [hyβ, hyk, sub_self, mul_zero]
  -- Term 2: `c_w (λ_w + ε₀) q_w + c_a (λ_a + ε₀) q_a`
  have hT2 : |(Φ.PF.five (y.β 0) hβ_st).pinCoeff .weak * ((Φ.PF.five (y.β 0) hβ_st).eig .weak + ε₀) *
      (y.state 0).modeQ Φ.PF ρ χ F T hβ_st .weak +
      (Φ.PF.five (y.β 0) hβ_st).pinCoeff .amp * ((Φ.PF.five (y.β 0) hβ_st).eig .amp + ε₀) *
      (y.state 0).modeQ Φ.PF ρ χ F T hβ_st .amp| ≤ P_t2.eval a₀ * β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by
    rw [hS_congr (fun b hb => (Φ.PF.five b hb).pinCoeff .weak),
      hS_congr (fun b hb => (Φ.PF.five b hb).eig .weak),
      hS_congr (fun b hb => (Φ.PF.five b hb).pinCoeff .amp),
      hS_congr (fun b hb => (Φ.PF.five b hb).eig .amp),
      hst_congr (fun st hb => st.modeQ Φ.PF ρ χ F T hb .weak),
      hst_congr (fun st hb => st.modeQ Φ.PF ρ χ F T hb .amp),
      hcg.2.2.2.2.1 .weak, hcg.2.2.2.2.1 .amp]
    have hcw : |S₀.pinCoeff .weak| ≤ Nc.eval a₀ / P₀ := (hσ_pt.1 .weak (by simp [centralModes])).1
    have hca : |S₀.pinCoeff .amp| ≤ Nc.eval a₀ / P₀ := (hσ_pt.1 .amp (by simp [centralModes])).1
    have hlamw : |S₀.eig .weak| ≤ a₀ := by
      have h1 : -(a₀ / 32) < S₀.eig .weak := h5_pt.2.2.1
      have h2 : S₀.eig .weak < 0 := S₀.heig_weak_neg
      rw [abs_of_neg h2]; linarith only [h1, ha0]
    have hlama : |S₀.eig .amp| ≤ 4 * Ncent.eval a₀ * β₀ ^ (-pExp ρ) := by
      have h1 : 0 < S₀.eig .amp := h5_pt.2.2.2.1
      have h2 : S₀.eig .amp ≤ 2 * ν⁻¹ * μ₀ := h5_pt.2.2.2.2.1
      have hν_le : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
      have hμp : β₀ ^ (-ν⁻¹) ≤ β₀ ^ (-pExp ρ) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hpL])
      rw [abs_of_pos h1]
      calc S₀.eig .amp ≤ 2 * 2 * (Ncent.eval a₀ * β₀ ^ (-ν⁻¹)) :=
            h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hν_le two_pos.le) hμ_le hμ0 (by norm_num))
        _ ≤ 4 * Ncent.eval a₀ * β₀ ^ (-pExp ρ) := by
            have := mul_le_mul_of_nonneg_left hμp (Ncent.eval_pos ha0.le).le; linarith only [this]
    have hqw : |y₀m.modeQ Φ.PF ρ χ Fconst Tconst hβ₀ .weak| ≤ P₀ ^ (-C.H0) :=
      le_trans (le_add_of_nonneg_right (norm_nonneg _)) hfam_pt.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hqa : |y₀m.modeQ Φ.PF ρ χ Fconst Tconst hβ₀ .amp| ≤ 3 * P₀ * Δ₀ := by
      have hς : |y₀m.modeQ Φ.PF ρ χ Fconst Tconst hβ₀ .amp - α 3| ≤ P₀ ^ (-C.H0) :=
        le_trans (le_add_of_nonneg_right (norm_nonneg _)) hfam_pt.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hα3 : |α 3| ≤ 2 * P₀ * Δ₀ := by
        have h1 := hα.2.2.2
        have h2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPamp_rec1 two_pos.le) (mul_nonneg hP0.le hΔ0.le)
        linarith only [h1, h2]
      have hPH0 : P₀ ^ (-C.H0) ≤ P₀ * Δ₀ := by
        have h1 : P₀ ^ (-C.H0) ≤ β₀ ^ (-(1 : ℝ)) * β₀ ^ (-(1 : ℝ)) := by
          rw [← Real.rpow_add hβpos]
          exact (Real.rpow_le_rpow_of_nonpos hβpos hP_ge_β (by linarith only [C.hH0])).trans
            (Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [C.hH0]))
        have h2 : (sc.M0.coeff 0)⁻¹ * β₀ ^ (-(1 : ℝ)) ≤ 1 := by
          simpa only [PosPoly.eval_const] using hasy_c0
        have h3 : P₀ ^ (-C.H0) ≤ Δ₀ := by
          calc P₀ ^ (-C.H0) ≤ β₀ ^ (-(1 : ℝ)) * ((sc.M0.coeff 0)⁻¹ * Δ₀) :=
                h1.trans (mul_le_mul_of_nonneg_left hΔ_lo (Real.rpow_nonneg hβpos.le _))
            _ = ((sc.M0.coeff 0)⁻¹ * β₀ ^ (-(1 : ℝ))) * Δ₀ := by ring
            _ ≤ 1 * Δ₀ := mul_le_mul_of_nonneg_right h2 hΔ0.le
            _ = Δ₀ := one_mul _
        exact h3.trans (le_mul_of_one_le_left hΔ0.le hP1)
      have htri := abs_add_le (y₀m.modeQ Φ.PF ρ χ Fconst Tconst hβ₀ .amp - α 3) (α 3)
      rw [sub_add_cancel] at htri; linarith only [htri, hς, hα3, hPH0]
    have hβ_p_le : β₀ ^ (-pExp ρ) ≤ β₀ ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hp1])
    have hw_bd : |S₀.pinCoeff .weak * (S₀.eig .weak + ε₀) * y₀m.modeQ Φ.PF ρ χ Fconst Tconst hβ₀ .weak| ≤
        (sc.M0.coeff 0)⁻¹ * (Nc.eval a₀ * (1 + a₀ + P_eps.eval a₀)) * β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by
      rw [abs_mul, abs_mul]
      have hε1 : |ε₀| ≤ P_eps.eval a₀ := by
        rw [abs_of_nonneg hε0_bd.1]
        exact hε0_bd.2.trans (mul_le_of_le_one_right (P_eps.eval_pos ha0.le).le
          (Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by linarith only [hp1])))
      have hle : |S₀.eig .weak + ε₀| ≤ 1 + a₀ + P_eps.eval a₀ := by
        linarith only [abs_add_le (S₀.eig .weak) ε₀, hlamw, hε1]
      have hPH0 : P₀ ^ (-C.H0) / P₀ ≤ β₀ ^ (-(1 / 2 : ℝ)) * β₀ ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add hβpos, div_le_iff₀ hP0]
        have h1 : P₀ ^ (-C.H0) ≤ β₀ ^ (-(1 / 2 : ℝ) + -(1 : ℝ)) :=
          (Real.rpow_le_rpow_of_nonpos hβpos hP_ge_β (by linarith only [C.hH0])).trans
            (Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [C.hH0]))
        exact h1.trans (le_mul_of_one_le_right (Real.rpow_nonneg hβpos.le _) hP1)
      have h1 := mul_le_mul (mul_le_mul hcw hle (abs_nonneg _) (by positivity)) hqw (abs_nonneg _) (by positivity)
      have h2 : Nc.eval a₀ / P₀ * (1 + a₀ + P_eps.eval a₀) * P₀ ^ (-C.H0) =
          Nc.eval a₀ * (1 + a₀ + P_eps.eval a₀) * (P₀ ^ (-C.H0) / P₀) := by ring
      rw [h2] at h1
      have h3 : P₀ ^ (-C.H0) / P₀ ≤ β₀ ^ (-(1 / 2 : ℝ)) * ((sc.M0.coeff 0)⁻¹ * Δ₀) :=
        hPH0.trans (mul_le_mul_of_nonneg_left hΔ_lo (Real.rpow_nonneg hβpos.le _))
      have h4 := h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      linarith only [h4]
    have ha_bd : |S₀.pinCoeff .amp * (S₀.eig .amp + ε₀) * y₀m.modeQ Φ.PF ρ χ Fconst Tconst hβ₀ .amp| ≤
        3 * (Nc.eval a₀ * (4 * Ncent.eval a₀ + P_eps.eval a₀)) * β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by
      rw [abs_mul, abs_mul]
      have hle : |S₀.eig .amp + ε₀| ≤ (4 * Ncent.eval a₀ + P_eps.eval a₀) * β₀ ^ (-pExp ρ) := by
        have h1 := abs_add_le (S₀.eig .amp) ε₀
        rw [abs_of_nonneg hε0_bd.1] at h1
        linarith only [h1, hlama, hε0_bd.2]
      have h1 := mul_le_mul (mul_le_mul hca hle (abs_nonneg _) (by positivity)) hqa (abs_nonneg _) (by positivity)
      have h2 : Nc.eval a₀ / P₀ * ((4 * Ncent.eval a₀ + P_eps.eval a₀) * β₀ ^ (-pExp ρ)) * (3 * P₀ * Δ₀) =
          3 * (Nc.eval a₀ * (4 * Ncent.eval a₀ + P_eps.eval a₀)) * β₀ ^ (-pExp ρ) * Δ₀ := by
        field_simp [hP0.ne']
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hβ_p_le (by positivity)) hΔ0.le)
    have hPt2 : P_t2.eval a₀ =
        (sc.M0.coeff 0)⁻¹ * (Nc.eval a₀ * (1 + a₀ + P_eps.eval a₀)) +
        3 * (Nc.eval a₀ * (4 * Ncent.eval a₀ + P_eps.eval a₀)) := by
      simp only [P_t2, P_lin, PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_mul, PosPoly.eval_linear]
      ring
    rw [hPt2]
    exact (abs_add_le _ _).trans (by linarith only [hw_bd, ha_bd])
  -- Shared initial `V = z + Vbase` decomposition on `x ≥ 0`
  have hz_cut_eq : ∀ x ≥ 0, (y.state 0).cutVu ν ρ χ F x =
      (familyZ Φ.PF C β₀ hβ₀ α).1 x + (-(χ (y₀m.lam ρ * x) * (1 - χ (y₀m.lam ρ * x)) * profF ν β₀ x)) ∧
      (y.state 0).cutVv ν ρ χ T x =
      (familyZ Φ.PF C β₀ hβ₀ α).2 x + (-(χ (y₀m.lam ρ * x) * (1 - χ (y₀m.lam ρ * x)) * (y₀m.q * y₀m.Theta ρ + y₀m.yh ν x))) := by
    have hXi_ge := htail_pt.1
    have hV_split := init_cutV_eq_z_add_base Φ.PF ρ C hχ (k₀ := k₀) hβ₀ hβpos (lt_of_lt_of_le hKm0 hKlo) α
      (fun x hx hge => by
        have hcut : cutPoint (2 * C.Kf + 3) P₀ ≤ x :=
          (((le_max_right _ _).trans (le_max_left _ _)).trans hXi_ge).trans hge
        have hη : 2 * C.Kf * Real.log P₀ + 2 ≤ etaCoord P₀ x := by
          unfold etaCoord
          have h1 : P₀ * (x - 1) ≥ (2 * C.Kf + 3) * Real.log P₀ - innerC0 := by
            unfold cutPoint at hcut
            have := mul_le_mul_of_nonneg_left hcut hP0.le
            have heq : P₀ * (1 + ((2 * C.Kf + 3) * Real.log P₀ - innerC0) / P₀) =
                P₀ + (2 * C.Kf + 3) * Real.log P₀ - innerC0 := by field_simp [hP0.ne']; ring
            linarith only [this, heq]
          have hlog2 : 2 ≤ Real.log P₀ := by
            have h16 : Real.exp 2 ≤ P₀ := by
              have h2e : Real.exp 2 ≤ 9 := by
                have h1 := Real.exp_one_lt_d9
                have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
                nlinarith only [h1, hsq, Real.exp_pos 1]
              linarith only [h2e, hβ16, hP_ge_β]
            rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos _) h16
          linarith only [h1, hlog2]
        exact hadm_pt.2.2.2.2.2.2.2.1 x hx hη)
      (fun x _ hge => hadm_pt.2.2.2.2.2.2.2.2.2.2.1 x
        ((((le_max_left _ _).trans (le_max_left _ _)).trans hXi_ge).trans hge))
    intro x hx
    have hVu_eq : (y.state 0).cutVu ν ρ χ F x = y₀m.cutVu ν ρ χ Fconst x := by
      have h1 : (y.state 0).cutVu ν ρ χ F = y₀m.cutVu ν ρ χ F := by rw [hyst_eq]
      rw [h1, hcg.1]
    have hVv_eq : (y.state 0).cutVv ν ρ χ T x = y₀m.cutVv ν ρ χ Tconst x := by
      have h1 : (y.state 0).cutVv ν ρ χ T = y₀m.cutVv ν ρ χ T := by rw [hyst_eq]
      rw [h1, hcg.2.1]
    rw [hVu_eq, hVv_eq, hV_split.1 x hx, hV_split.2 x hx]
    constructor <;> ring
  let Vbu : ℝ → ℝ := fun x => -(χ (y₀m.lam ρ * x) * (1 - χ (y₀m.lam ρ * x)) * profF ν β₀ x)
  let Vbv : ℝ → ℝ := fun x => -(χ (y₀m.lam ρ * x) * (1 - χ (y₀m.lam ρ * x)) * (y₀m.q * y₀m.Theta ρ + y₀m.yh ν x))
  let zu := (familyZ Φ.PF C β₀ hβ₀ α).1
  let zv := (familyZ Φ.PF C β₀ hβ₀ α).2
  -- Smoothness and `MemLp` of `z` and `dilOp z` (same 10-line argument as `FinG1.chart_part3_transversality_final`)
  have hmc_pt := hmc β₀ hβ₀ hβ_mc.le
  have hrc_pt := hrc β₀ hβ_rc.le
  have hzu_sm : ContDiff ℝ ∞ zu := by
    unfold zu familyZ truncOp
    have hsumU : ContDiff ℝ ∞ (fun x =>
        α 0 * S₀.chiU .frame1 x + α 1 * S₀.chiU .frame2 x +
          α 2 * S₀.chiU .fast x + α 3 * S₀.chiU .amp x) := by
      have hchi : ∀ j : ModeIdx, ContDiff ℝ ∞ (S₀.chiU j) := fun j =>
        (hmc_pt j).1.sub (contDiff_const.mul hrc_pt.2.2.1)
      exact (((contDiff_const.mul (hchi .frame1)).add (contDiff_const.mul (hchi .frame2))).add
        (contDiff_const.mul (hchi .fast))).add (contDiff_const.mul (hchi .amp))
    have hk1 : ContDiff ℝ ∞ (kappa1Cutoff C.Xc) := (isKappa1_kappa1Cutoff C.Xc).1
    have hk2 : ContDiff ℝ ∞ (fun x => kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (x - 1))) :=
      (isKappa2_kappa2Cutoff (C.Kf * Real.log P₀)).1.comp
        (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
    exact (hk1.mul hk2).mul hsumU
  have hzv_sm : ContDiff ℝ ∞ zv := by
    unfold zv familyZ truncOp
    have hsumV : ContDiff ℝ ∞ (fun x =>
        α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x +
          α 2 * S₀.chiV .fast x + α 3 * S₀.chiV .amp x) := by
      have hchi : ∀ j : ModeIdx, ContDiff ℝ ∞ (S₀.chiV j) := fun j =>
        (hmc_pt j).2.1.sub (contDiff_const.mul hrc_pt.2.2.2.1)
      exact (((contDiff_const.mul (hchi .frame1)).add (contDiff_const.mul (hchi .frame2))).add
        (contDiff_const.mul (hchi .fast))).add (contDiff_const.mul (hchi .amp))
    have hk1 : ContDiff ℝ ∞ (kappa1Cutoff C.Xc) := (isKappa1_kappa1Cutoff C.Xc).1
    exact hk1.mul hsumV
  have hzu_van : ∀ x ≥ C.Xc + 1, zu x = 0 := fun x hx => by
    have hk0 : kappa1Cutoff C.Xc x = 0 := by
      unfold kappa1Cutoff
      exact smoothTransition.zero_of_nonpos (by linarith only [hx])
    unfold zu familyZ truncOp; dsimp only; rw [hk0, zero_mul, zero_mul]
  have hzv_van : ∀ x ≥ C.Xc + 1, zv x = 0 := fun x hx => by
    have hk0 : kappa1Cutoff C.Xc x = 0 := by
      unfold kappa1Cutoff
      exact smoothTransition.zero_of_nonpos (by linarith only [hx])
    unfold zv familyZ truncOp; dsimp only; rw [hk0, zero_mul]
  have hmem_of_c1_supp : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → (∀ x ≥ C.Xc + 1, g x = 0) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a₀) ∧
      MemLp (fun x => (dilOp g x : ℂ)) 2 (ouMeasure a₀) := by
    intro g hg hv
    have hXc1 : 0 < C.Xc + 1 := by linarith only [C.hXc_pos]
    obtain ⟨x1, _, hx1⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hXc1.le⟩ hg.continuous.abs.continuousOn
    have hdg : Continuous (dilOp g) := (continuous_id.mul (hg.continuous_deriv (by simp))).neg
    obtain ⟨x2, _, hx2⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hXc1.le⟩ hdg.abs.continuousOn
    refine ⟨memLp_ouMeasure_of_continuousOn_Ioi_bdd (M := |g x1|) ha0 hg.continuous.continuousOn fun x hx => ?_,
      memLp_ouMeasure_of_continuousOn_Ioi_bdd (M := |dilOp g x2|) ha0 hdg.continuousOn fun x hx => ?_⟩
    · by_cases hle : x ≤ C.Xc + 1
      · exact hx1 ⟨le_of_lt hx, hle⟩
      · rw [hv x (le_of_not_ge hle), abs_zero]; exact abs_nonneg _
    · by_cases hle : x ≤ C.Xc + 1
      · exact hx2 ⟨le_of_lt hx, hle⟩
      · have hev : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds (lt_of_not_ge hle)] with t ht; exact hv t (le_of_lt ht)
        have h0 : dilOp g x = 0 := by unfold dilOp; rw [hev.deriv_eq, deriv_const, mul_zero, neg_zero]
        rw [h0, abs_zero]; exact abs_nonneg _
  have hzu_m := hmem_of_c1_supp hzu_sm hzu_van
  have hzv_m := hmem_of_c1_supp hzv_sm hzv_van
  have hV_memU : MemLp (fun x => ((y.state 0).cutVu ν ρ χ F x : ℂ)) 2 (ouMeasure a₀) := by
    refine (memLp_real_add hzu_m.1 htail_pt.2.2.2.2.1).ae_eq ?_
    filter_upwards [ouMeasure_ae_pos a₀] with x hx
    simp only [(hz_cut_eq x hx.le).1]; push_cast; rfl
  have hV_memV : MemLp (fun x => ((y.state 0).cutVv ν ρ χ T x : ℂ)) 2 (ouMeasure a₀) := by
    refine (memLp_real_add hzv_m.1 htail_pt.2.2.2.2.2.1).ae_eq ?_
    filter_upwards [ouMeasure_ae_pos a₀] with x hx
    simp only [(hz_cut_eq x hx.le).2]; push_cast; rfl
  have hV_x2 : x2Norm a₀ ((y.state 0).cutVu ν ρ χ F) ((y.state 0).cutVv ν ρ χ T) ≤
      Nadm.eval a₀ * P₀ * Δ₀ + β₀ ^ (-(20 : ℝ)) := by
    rw [x2Norm_congr_Ioi fun x hx => hz_cut_eq x hx.le]
    have htri := x2Norm_add_le
      (integrableOn_sq_pair_of_memLp hzu_m.1 hzv_m.1)
      (integrableOn_sq_pair_of_memLp htail_pt.2.2.2.2.1 htail_pt.2.2.2.2.2.1)
      (integrableOn_sq_pair_of_memLp (memLp_real_add hzu_m.1 htail_pt.2.2.2.2.1)
        (memLp_real_add hzv_m.1 htail_pt.2.2.2.2.2.1))
    linarith only [htri, hadm_pt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, htail_pt.2.2.2.2.2.2.1]
  -- Term 3: `2 a₀ b₀ * (σ(D V) - σ((1 - χ) F_a))`
  have hT3 : |2 * (y.state 0).a ν * (y.state 0).b *
      ((Φ.PF.five (y.β 0) hβ_st).sigmaFn (dilOp ((y.state 0).cutVu ν ρ χ F)) (dilOp ((y.state 0).cutVv ν ρ χ T)) -
       (Φ.PF.five (y.β 0) hβ_st).sigmaFn
        (fun x => (1 - χ ((y.state 0).lam ρ * x)) * refFaU ν (y.β 0) x)
        (fun x => (1 - χ ((y.state 0).lam ρ * x)) * refFaV ν (y.β 0) x))| ≤
      P_t3.eval a₀ * β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by
    have ha_st : (y.state 0).a ν = a₀ := by unfold ChartState.a ChartTraj.state; rw [hyβ]
    have hlam_st : (y.state 0).lam ρ = y₀m.lam ρ := by rw [hyst_eq]
    rw [ha_st, hys_b_eq, hlam_st,
      hS_congr (fun b hb => (Φ.PF.five b hb).sigmaFn (dilOp ((y.state 0).cutVu ν ρ χ F)) (dilOp ((y.state 0).cutVv ν ρ χ T))),
      hS_congr (fun b hb => (Φ.PF.five b hb).sigmaFn
        (fun x => (1 - χ (y₀m.lam ρ * x)) * refFaU ν b x)
        (fun x => (1 - χ (y₀m.lam ρ * x)) * refFaV ν b x))]
    have hdilV_eq : ∀ x > 0, dilOp ((y.state 0).cutVu ν ρ χ F) x = dilOp zu x + dilOp Vbu x ∧
        dilOp ((y.state 0).cutVv ν ρ χ T) x = dilOp zv x + dilOp Vbv x := fun x hx => by
      have hevU : (y.state 0).cutVu ν ρ χ F =ᶠ[𝓝 x] fun t => zu t + Vbu t := by
        filter_upwards [Ioi_mem_nhds hx] with t ht; exact (hz_cut_eq t ht.le).1
      have hevV : (y.state 0).cutVv ν ρ χ T =ᶠ[𝓝 x] fun t => zv t + Vbv t := by
        filter_upwards [Ioi_mem_nhds hx] with t ht; exact (hz_cut_eq t ht.le).2
      have hVbu_d : DifferentiableAt ℝ Vbu x := by
        obtain ⟨_, hpf_sm, _⟩ := hode ν hνI β₀ hβ_ode
        exact (((hχ.1.comp (contDiff_const.mul contDiff_id)).mul
          (contDiff_const.sub (hχ.1.comp (contDiff_const.mul contDiff_id)))).mul hpf_sm).neg.differentiable (by simp) x
      have hVbv_d : DifferentiableAt ℝ Vbv x := by
        obtain ⟨_, _, hpw_sm⟩ := hode ν hνI β₀ hβ_ode
        have hyh_sm : ContDiff ℝ ∞ (y₀m.yh ν) := hpw_sm.sub contDiff_const
        exact (((hχ.1.comp (contDiff_const.mul contDiff_id)).mul
          (contDiff_const.sub (hχ.1.comp (contDiff_const.mul contDiff_id)))).mul
          (contDiff_const.add hyh_sm)).neg.differentiable (by simp) x
      constructor
      · have hda := deriv_add (hzu_sm.differentiable (by simp) x) hVbu_d
        change deriv (fun t => zu t + Vbu t) x = _ at hda
        unfold dilOp; rw [hevU.deriv_eq, hda]; ring
      · have hda := deriv_add (hzv_sm.differentiable (by simp) x) hVbv_d
        change deriv (fun t => zv t + Vbv t) x = _ at hda
        unfold dilOp; rw [hevV.deriv_eq, hda]; ring
    have hsig_DV : |S₀.sigmaFn (dilOp ((y.state 0).cutVu ν ρ χ F)) (dilOp ((y.state 0).cutVv ν ρ χ T))| ≤
        (Nσ.eval a₀ / P₀) * (8 * Nadm.eval a₀ ^ 2 * √P₀ * Δ₀ + β₀ ^ (-(20 : ℝ))) := by
      rw [sigmaFn_congr_Ioi S₀
        ((memLp_real_add hzu_m.2 htail_pt.2.2.2.2.2.2.2.1).ae_eq (by
          filter_upwards [ouMeasure_ae_pos a₀] with x hx
          simp only [(hdilV_eq x hx).1]; push_cast; rfl))
        ((memLp_real_add hzv_m.2 htail_pt.2.2.2.2.2.2.2.2.1).ae_eq (by
          filter_upwards [ouMeasure_ae_pos a₀] with x hx
          simp only [(hdilV_eq x hx).2]; push_cast; rfl))
        (fun x hx => (hdilV_eq x hx).1) (fun x hx => (hdilV_eq x hx).2)]
      rw [sigmaFn_add_of_memLp S₀ hzu_m.2 hzv_m.2 htail_pt.2.2.2.2.2.2.2.1 htail_pt.2.2.2.2.2.2.2.2.1]
      have h1 := hσ_pt.2.2 (dilOp zu) (dilOp zv) hzu_m.2 hzv_m.2
      have h2 := hσ_pt.2.2 (dilOp Vbu) (dilOp Vbv) htail_pt.2.2.2.2.2.2.2.1 htail_pt.2.2.2.2.2.2.2.2.1
      have hdz_x2 : x2Norm a₀ (dilOp zu) (dilOp zv) ≤ 8 * Nadm.eval a₀ ^ 2 * √P₀ * Δ₀ := by
        have hmono : x2Norm a₀ (dilOp zu) (dilOp zv) ≤
            x2Norm a₀ (fun x => (1 + x) * dilOp zu x) (fun x => (1 + x) * dilOp zv x) := by
          unfold x2Norm; apply Real.sqrt_le_sqrt
          have h1x_m : IntegrableOn (fun x => (((1 + x) * dilOp zu x) ^ 2 + ((1 + x) * dilOp zv x) ^ 2) * gw a₀ x) (Ioi 0) := by
            have hcu : Continuous (fun x => (1 + x) * dilOp zu x) :=
              (continuous_const.add continuous_id).mul ((continuous_id.mul (hzu_sm.continuous_deriv (by simp))).neg)
            have hcv : Continuous (fun x => (1 + x) * dilOp zv x) :=
              (continuous_const.add continuous_id).mul ((continuous_id.mul (hzv_sm.continuous_deriv (by simp))).neg)
            have hm1 : MemLp (fun x => (((1 + x) * dilOp zu x : ℝ) : ℂ)) 2 (ouMeasure a₀) := by
              have hXc1 : 0 < C.Xc + 1 := by linarith only [C.hXc_pos]
              obtain ⟨x1, _, hx1⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hXc1.le⟩ hcu.abs.continuousOn
              refine memLp_ouMeasure_of_continuousOn_Ioi_bdd (M := |(1 + x1) * dilOp zu x1|) ha0 hcu.continuousOn fun x hx => ?_
              by_cases hle : x ≤ C.Xc + 1
              · exact hx1 ⟨hx.le, hle⟩
              · have hev : zu =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
                  filter_upwards [Ioi_mem_nhds (lt_of_not_ge hle)] with t ht; exact hzu_van t ht.le
                have h0 : (1 + x) * dilOp zu x = 0 := by unfold dilOp; rw [hev.deriv_eq, deriv_const, mul_zero, neg_zero, mul_zero]
                rw [h0, abs_zero]; exact abs_nonneg _
            have hm2 : MemLp (fun x => (((1 + x) * dilOp zv x : ℝ) : ℂ)) 2 (ouMeasure a₀) := by
              have hXc1 : 0 < C.Xc + 1 := by linarith only [C.hXc_pos]
              obtain ⟨x1, _, hx1⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hXc1.le⟩ hcv.abs.continuousOn
              refine memLp_ouMeasure_of_continuousOn_Ioi_bdd (M := |(1 + x1) * dilOp zv x1|) ha0 hcv.continuousOn fun x hx => ?_
              by_cases hle : x ≤ C.Xc + 1
              · exact hx1 ⟨hx.le, hle⟩
              · have hev : zv =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
                  filter_upwards [Ioi_mem_nhds (lt_of_not_ge hle)] with t ht; exact hzv_van t ht.le
                have h0 : (1 + x) * dilOp zv x = 0 := by unfold dilOp; rw [hev.deriv_eq, deriv_const, mul_zero, neg_zero, mul_zero]
                rw [h0, abs_zero]; exact abs_nonneg _
            exact integrableOn_sq_pair_of_memLp hm1 hm2
          refine setIntegral_mono_on (integrableOn_sq_pair_of_memLp hzu_m.2 hzv_m.2) h1x_m measurableSet_Ioi fun x hx => ?_
          have h1x : 1 ≤ (1 + x) ^ 2 := by nlinarith only [show (0 : ℝ) < x from hx]
          have hsq : dilOp zu x ^ 2 + dilOp zv x ^ 2 ≤ ((1 + x) * dilOp zu x) ^ 2 + ((1 + x) * dilOp zv x) ^ 2 := by
            have heq : ((1 + x) * dilOp zu x) ^ 2 + ((1 + x) * dilOp zv x) ^ 2 =
                (1 + x) ^ 2 * (dilOp zu x ^ 2 + dilOp zv x ^ 2) := by ring
            rw [heq]; exact le_mul_of_one_le_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) h1x
          exact mul_le_mul_of_nonneg_right hsq (gw_pos a₀ x).le
        have hg1 := hadm_pt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have heps_bd := heps β₀ hβ₀ hβ_e α hα
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left heps_bd (Nadm.eval_pos ha0.le).le)
          (mul_nonneg (Real.sqrt_nonneg P₀) hΔ0.le)
        calc x2Norm a₀ (dilOp zu) (dilOp zv)
            ≤ Nadm.eval a₀ * alphaEpsStar ν β₀ ρ sc.M0 Np_adm Nadm (S₀.eig .frame1)
                (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) α * √P₀ * Δ₀ := hmono.trans hg1
          _ ≤ 8 * Nadm.eval a₀ ^ 2 * √P₀ * Δ₀ := by nlinarith only [hmul]
      have h1' := h1.trans (mul_le_mul_of_nonneg_left hdz_x2 (div_nonneg (Nσ.eval_pos ha0.le).le hP0.le))
      have h2' := h2.trans (mul_le_mul_of_nonneg_left htail_pt.2.2.2.2.2.2.2.2.2 (div_nonneg (Nσ.eval_pos ha0.le).le hP0.le))
      exact (abs_add_le _ _).trans (by linarith only [h1', h2'])
    have hsig_Fa : |S₀.sigmaFn (fun x => (1 - χ (y₀m.lam ρ * x)) * refFaU ν β₀ x)
        (fun x => (1 - χ (y₀m.lam ρ * x)) * refFaV ν β₀ x)| ≤ (Nσ.eval a₀ / P₀) * β₀ ^ (-(20 : ℝ)) :=
      (hσ_pt.2.2 _ _ htail_pt.2.1 htail_pt.2.2.1).trans
        (mul_le_mul_of_nonneg_left htail_pt.2.2.2.1 (div_nonneg (Nσ.eval_pos ha0.le).le hP0.le))
    have hdiff : |S₀.sigmaFn (dilOp ((y.state 0).cutVu ν ρ χ F)) (dilOp ((y.state 0).cutVv ν ρ χ T)) -
        S₀.sigmaFn (fun x => (1 - χ (y₀m.lam ρ * x)) * refFaU ν β₀ x)
          (fun x => (1 - χ (y₀m.lam ρ * x)) * refFaV ν β₀ x)| ≤
        (Nσ.eval a₀ * (8 * Nadm.eval a₀ ^ 2 * sc.M0.eval a₀) + 2 * Nσ.eval a₀) * β₀ ^ (-(1 / 2 : ℝ)) := by
      have h1 : (Nσ.eval a₀ / P₀) * (8 * Nadm.eval a₀ ^ 2 * √P₀ * Δ₀) ≤
          Nσ.eval a₀ * (8 * Nadm.eval a₀ ^ 2 * sc.M0.eval a₀) * β₀ ^ (-(1 / 2 : ℝ)) := by
        have hsqrt : √P₀ / P₀ = P₀ ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hP0]; congr 1; norm_num
        have hP_half : P₀ ^ (-(1 / 2 : ℝ)) ≤ β₀ ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hβpos hP_ge_β (by norm_num)
        have hβ_1mp : β₀ ^ (1 - pExp ρ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by linarith only [hp1])
        have heq : (Nσ.eval a₀ / P₀) * (8 * Nadm.eval a₀ ^ 2 * √P₀ * Δ₀) =
            Nσ.eval a₀ * (8 * Nadm.eval a₀ ^ 2 * sc.M0.eval a₀) * (√P₀ / P₀) * β₀ ^ (1 - pExp ρ) := by
          dsimp only [Δ₀, deltaScale]; ring
        rw [heq, hsqrt]
        exact (mul_le_of_le_one_right (by positivity) hβ_1mp).trans
          (mul_le_mul_of_nonneg_left hP_half (by positivity))
      have h2 : (Nσ.eval a₀ / P₀) * β₀ ^ (-(20 : ℝ)) ≤ Nσ.eval a₀ * β₀ ^ (-(1 / 2 : ℝ)) := by
        have hPinv : P₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP1
        have hβ20 : β₀ ^ (-(20 : ℝ)) ≤ β₀ ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
        rw [div_eq_mul_inv]
        exact mul_le_mul (mul_le_of_le_one_right (Nσ.eval_pos ha0.le).le hPinv) hβ20
          (Real.rpow_nonneg hβpos.le _) (Nσ.eval_pos ha0.le).le
      exact (abs_sub _ _).trans (by linarith only [hsig_DV, hsig_Fa, h1, h2])
    rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 from abs_of_pos two_pos, abs_of_pos ha0]
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hb0_fam (by linarith only [ha0] : 0 ≤ 2 * a₀)) hdiff
      (abs_nonneg _) (by positivity)
    have hPt3 : P_t3.eval a₀ =
        2 * ((1 + a₀) * Nb.eval a₀ * (Nσ.eval a₀ * (8 * (Nadm.eval a₀ * Nadm.eval a₀ * sc.M0.eval a₀)))) +
        4 * ((1 + a₀) * Nb.eval a₀ * Nσ.eval a₀) := by
      dsimp only [P_t3, P_lin]
      rw [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_mul, PosPoly.eval_mul, PosPoly.eval_linear,
        PosPoly.eval_mul, PosPoly.eval_smulPos, PosPoly.eval_mul, PosPoly.eval_mul,
        PosPoly.eval_smulPos, PosPoly.eval_mul, PosPoly.eval_mul, PosPoly.eval_linear]; ring
    rw [hPt3]
    have ha_le1a : a₀ ≤ 1 + a₀ := by linarith only [ha0]
    have hcoeff : 2 * a₀ * Nb.eval a₀ * (Nσ.eval a₀ * (8 * Nadm.eval a₀ ^ 2 * sc.M0.eval a₀) + 2 * Nσ.eval a₀) ≤
        2 * ((1 + a₀) * Nb.eval a₀ * (Nσ.eval a₀ * (8 * (Nadm.eval a₀ * Nadm.eval a₀ * sc.M0.eval a₀)))) +
        4 * ((1 + a₀) * Nb.eval a₀ * Nσ.eval a₀) := by
      have hpos : 0 ≤ Nb.eval a₀ * (Nσ.eval a₀ * (8 * Nadm.eval a₀ ^ 2 * sc.M0.eval a₀) + 2 * Nσ.eval a₀) := by positivity
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le1a two_pos.le) hpos
      linarith only [h1, show 2 * (1 + a₀) * (Nb.eval a₀ * (Nσ.eval a₀ * (8 * Nadm.eval a₀ ^ 2 * sc.M0.eval a₀) + 2 * Nσ.eval a₀)) =
        2 * ((1 + a₀) * Nb.eval a₀ * (Nσ.eval a₀ * (8 * (Nadm.eval a₀ * Nadm.eval a₀ * sc.M0.eval a₀)))) +
        4 * ((1 + a₀) * Nb.eval a₀ * Nσ.eval a₀) by ring]
    calc 2 * a₀ * |familyB0 Φ.PF β₀ hβ₀ α| * _
        ≤ (2 * a₀ * (Nb.eval a₀ * Δ₀)) * ((Nσ.eval a₀ * (8 * Nadm.eval a₀ ^ 2 * sc.M0.eval a₀) + 2 * Nσ.eval a₀) * β₀ ^ (-(1 / 2 : ℝ))) := hmul
      _ = (2 * a₀ * Nb.eval a₀ * (Nσ.eval a₀ * (8 * Nadm.eval a₀ ^ 2 * sc.M0.eval a₀) + 2 * Nσ.eval a₀)) * β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hβpos.le _)) hΔ0.le
  -- Term 4: `S₀.sigmaFn (bulkPhaseU 0) (bulkPhaseV 0)` split via `bulkPhaseU_eq_expanded` / `bulkPhaseV_eq_expanded`
  have hT4 : |(Φ.PF.five (y.β 0) hβ_st).sigmaFn
      (fun x => nonlinExpOnlyU ν (y.β 0) ((y.state 0).cutVu ν ρ χ F) ((y.state 0).cutVv ν ρ χ T) x +
        χ ((y.state 0).lam ρ * x) * lawRemLhU ν ρ (y.state 0) ((y.state 0).cutVu ν ρ χ F) ((y.state 0).cutVv ν ρ χ T) x +
        e₀ * (refF0U ν (y.β 0) x - refSdotU ν (y.β 0) x) -
        (y.state 0).mu ν * (y.state 0).cutVu ν ρ χ F x + y.cutRes0U' ν ρ χ F T (Icc 0 s₁) 0 x)
      (fun x => nonlinExpOnlyV ν (y.β 0) ((y.state 0).cutVu ν ρ χ F) ((y.state 0).cutVv ν ρ χ T) x +
        χ ((y.state 0).lam ρ * x) * lawRemLhV ν ρ (y.state 0) ((y.state 0).cutVu ν ρ χ F) ((y.state 0).cutVv ν ρ χ T) x +
        ε₀ * (y.state 0).yh ν x - e₀ * refSdotV ν (y.β 0) x +
        y.cutRes0V' ν ρ χ F T (Icc 0 s₁) 0 x)| ≤
      (P_t4a.eval a₀ + P_t4b.eval a₀ + P_t4d.eval a₀) * β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by
    change |(Φ.PF.five (y.β 0) hβ_st).sigmaFn (bulkPhaseU ν ρ χ F T y (Icc 0 s₁) 0)
      (bulkPhaseV ν ρ χ F T y (Icc 0 s₁) 0)| ≤ _
    rw [hS_congr (fun b hb => (Φ.PF.five b hb).sigmaFn (bulkPhaseU ν ρ χ F T y (Icc 0 s₁) 0)
      (bulkPhaseV ν ρ χ F T y (Icc 0 s₁) 0))]
    let lam := (y.state 0).lam ρ
    -- 4a: `nonlinExpU 0, nonlinExpV 0`
    have hnl_mem : MemLp (fun x => (nonlinExpU ν ρ χ F T (y.state 0) x : ℂ)) 2 (ouMeasure a₀) ∧
        MemLp (fun x => (nonlinExpV ν ρ χ F T (y.state 0) x : ℂ)) 2 (ouMeasure a₀) := by
      have hlam_pos : 0 < lam := Real.exp_pos _
      have hcont : Continuous (burnDensity ν ρ χ F T (y.state 0)) ∧
          Continuous (profEvalE ν (y.state 0).β) := by
        obtain ⟨_, hpf_sm, hpw_sm⟩ := hode ν hνI β₀ hβ_ode
        have hF0c : Continuous (fun x => F (y.state 0).τ (lam * x)) := by
          have heq : (fun x => F (y.state 0).τ (lam * x)) = fun x => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α (lam * x) := by
            funext x; change F (y.τ 0) (lam * x) = _; rw [hyτ, (hFT0 _).1]
          rw [heq]; exact hAdmF.smooth.continuous.comp (continuous_const.mul continuous_id)
        have hT0c : Continuous (fun x => T (y.state 0).τ (lam * x)) := by
          have heq : (fun x => T (y.state 0).τ (lam * x)) = fun x => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α (lam * x) := by
            funext x; change T (y.τ 0) (lam * x) = _; rw [hyτ, (hFT0 _).2]
          rw [heq]; exact hAdmT.smooth.continuous.comp (continuous_const.mul continuous_id)
        have hZu_c : Continuous ((y.state 0).rawZu ν ρ F) :=
          (continuous_const.mul hF0c).sub (by rw [show (y.state 0).β = β₀ from hyβ]; exact hpf_sm.continuous)
        have hZv_c : Continuous ((y.state 0).rawZv ν ρ T) :=
          ((continuous_const.mul (hT0c.sub continuous_const)).sub
            (by rw [show (y.state 0).β = β₀ from hyβ]; exact hpw_sm.continuous)).add continuous_const
        have hE_c : Continuous (profEvalE ν (y.state 0).β) := by
          rw [show (y.state 0).β = β₀ from hyβ]; exact Real.continuous_exp.comp hpw_sm.continuous
        have hf_c : Continuous (profF ν (y.state 0).β) := by
          rw [show (y.state 0).β = β₀ from hyβ]; exact hpf_sm.continuous
        have hyh_c : Continuous ((y.state 0).yh ν) := by
          unfold ChartState.yh; rw [show (y.state 0).β = β₀ from hyβ]; exact hpw_sm.continuous.sub continuous_const
        have hqB_c : Continuous (fun x => lawQB ρ B₀ ((y.state 0).yh ν x + (y.state 0).rawZv ν ρ T x)) := by
          unfold lawQB
          have h1 : Continuous (fun x => (1 + ((y.state 0).yh ν x + (y.state 0).rawZv ν ρ T x) / ((ρ : ℝ) * B₀)) ^ (ρ : ℕ)) :=
            (continuous_const.add ((hyh_c.add hZv_c).div_const _)).pow ρ
          exact (continuous_const.mul (h1.sub continuous_const)).sub (hyh_c.add hZv_c)
        refine ⟨?_, hE_c⟩
        unfold burnDensity
        exact ((hχ.1.continuous.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_sqrt.comp hE_c)).mul
          (((((hf_c.add hZu_c).mul (Real.continuous_exp.comp (hZv_c.add hqB_c))).sub hf_c).sub hZu_c).sub
            (hf_c.mul hZv_c))
      have hXtop_pos : 0 < 2 * C.R / lam := by have := C.hR_pos; positivity
      have hcontU : Continuous (nonlinExpU ν ρ χ F T (y.state 0)) :=
        ((Real.continuous_sqrt.comp hcont.2).mul hcont.1).neg
      have hcontV : Continuous (nonlinExpV ν ρ χ F T (y.state 0)) :=
        (continuous_const.mul (Real.continuous_sqrt.comp hcont.2)).mul hcont.1
      obtain ⟨xmu, _, hxmu⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hXtop_pos.le⟩ hcontU.abs.continuousOn
      obtain ⟨xmv, _, hxmv⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hXtop_pos.le⟩ hcontV.abs.continuousOn
      refine ⟨memLp_ouMeasure_of_continuousOn_Ioi_bdd (M := |nonlinExpU ν ρ χ F T (y.state 0) xmu|) ha0 hcontU.continuousOn fun x hx => ?_,
        memLp_ouMeasure_of_continuousOn_Ioi_bdd (M := |nonlinExpV ν ρ χ F T (y.state 0) xmv|) ha0 hcontV.continuousOn fun x hx => ?_⟩
      · by_cases hle : x ≤ 2 * C.R / lam
        · exact hxmu ⟨hx.le, hle⟩
        · have hge : 2 * C.R ≤ |lam * x| := by
            rw [abs_of_pos (mul_pos hlam_pos hx)]
            exact ((div_lt_iff₀' hlam_pos).mp (lt_of_not_ge hle)).le
          have h0 : nonlinExpU ν ρ χ F T (y.state 0) x = 0 := by
            unfold nonlinExpU burnDensity; rw [hχ.2.2.2.2 (lam * x) hge]; ring
          rw [h0, abs_zero]; exact abs_nonneg _
      · by_cases hle : x ≤ 2 * C.R / lam
        · exact hxmv ⟨hx.le, hle⟩
        · have hge : 2 * C.R ≤ |lam * x| := by
            rw [abs_of_pos (mul_pos hlam_pos hx)]
            exact ((div_lt_iff₀' hlam_pos).mp (lt_of_not_ge hle)).le
          have h0 : nonlinExpV ν ρ χ F T (y.state 0) x = 0 := by
            unfold nonlinExpV burnDensity; rw [hχ.2.2.2.2 (lam * x) hge]; ring
          rw [h0, abs_zero]; exact abs_nonneg _
    have h4a_bd : |S₀.sigmaFn (nonlinExpU ν ρ χ F T (y.state 0)) (nonlinExpV ν ρ χ F T (y.state 0))| ≤
        P_t4a.eval a₀ * β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by
      have h1 := hnl β₀ K₀ hβ₀ hβ_nl hKlo hKhi α hα F T τmax y s₁ hctx hyβ hyK hyh hyτ
      have hterm1 : (Nnl.eval a₀ / P₀) * Δ₀ ^ 2 ≤ (Nnl.eval a₀ * sc.M0.eval a₀) * β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by
        have hP_le : β₀ ^ (1 - pExp ρ) / P₀ ≤ β₀ ^ (-(1 / 2 : ℝ)) := by
          calc β₀ ^ (1 - pExp ρ) / P₀ ≤ 1 / β₀ :=
                div_le_div₀ zero_le_one (Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by linarith only [hp1]))
                  hβpos hP_ge_β
            _ = β₀ ^ (-(1 : ℝ)) := by rw [one_div, Real.rpow_neg_one]
            _ ≤ β₀ ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
        have heq : (Nnl.eval a₀ / P₀) * Δ₀ ^ 2 = (Nnl.eval a₀ * sc.M0.eval a₀) * (β₀ ^ (1 - pExp ρ) / P₀) * Δ₀ := by
          dsimp only [Δ₀, deltaScale]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_le (by positivity)) hΔ0.le
      have hterm2 : (Nnl.eval a₀ / P₀) * B₀⁻¹ ≤
          (cBlo⁻¹ * (sc.M0.coeff 0)⁻¹ * Nnl.eval a₀) * β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by
        have hB_dec : B₀⁻¹ / P₀ ≤ cBlo⁻¹ * β₀ ^ (-(1 / 2 : ℝ)) * ((sc.M0.coeff 0)⁻¹ * Δ₀) := by
          have h1' : B₀⁻¹ / P₀ ≤ (cBlo⁻¹ * β₀ ^ (-pExp ρ)) / β₀ :=
            div_le_div₀ (by positivity) hBinv_le hβpos hP_ge_β
          have h2' : β₀ ^ (-pExp ρ) / β₀ = β₀ ^ (-pExp ρ) * β₀ ^ (-(1 : ℝ)) := by
            rw [div_eq_mul_inv, Real.rpow_neg_one]
          have h3' : β₀ ^ (-pExp ρ) ≤ β₀ ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hp1])
          calc B₀⁻¹ / P₀ ≤ cBlo⁻¹ * (β₀ ^ (-pExp ρ) * β₀ ^ (-(1 : ℝ))) := by
                rw [mul_div_assoc, h2'] at h1'; exact h1'
            _ ≤ cBlo⁻¹ * (β₀ ^ (-(1 / 2 : ℝ)) * ((sc.M0.coeff 0)⁻¹ * Δ₀)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul h3' hΔ_lo (Real.rpow_nonneg hβpos.le _)
                  (Real.rpow_nonneg hβpos.le _)) (by positivity)
            _ = cBlo⁻¹ * β₀ ^ (-(1 / 2 : ℝ)) * ((sc.M0.coeff 0)⁻¹ * Δ₀) := by ring
        have heq : (Nnl.eval a₀ / P₀) * B₀⁻¹ = Nnl.eval a₀ * (B₀⁻¹ / P₀) := by ring
        rw [heq]
        exact (mul_le_mul_of_nonneg_left hB_dec (Nnl.eval_pos ha0.le).le).trans (by
          have : Nnl.eval a₀ * (cBlo⁻¹ * β₀ ^ (-(1 / 2 : ℝ)) * ((sc.M0.coeff 0)⁻¹ * Δ₀)) =
              cBlo⁻¹ * (sc.M0.coeff 0)⁻¹ * Nnl.eval a₀ * β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by ring
          linarith only [this])
      have hPt4a : P_t4a.eval a₀ = Nnl.eval a₀ * sc.M0.eval a₀ + cBlo⁻¹ * (sc.M0.coeff 0)⁻¹ * Nnl.eval a₀ := by
        dsimp only [P_t4a]; rw [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_smulPos]
      rw [hPt4a]
      have hsplit : (Nnl.eval a₀ / P₀) * (Δ₀ ^ 2 + B₀⁻¹) = (Nnl.eval a₀ / P₀) * Δ₀ ^ 2 + (Nnl.eval a₀ / P₀) * B₀⁻¹ := by ring
      linarith only [h1, hsplit, hterm1, hterm2]
    -- 4b+4c+4e combined: `χ * (e₀ (F₀ - Ṡ), ε₀ y_h - e₀ Ṡ_v) - (1-χ) (2 μ₀ b₀ F₀, 0) - (μ₀ Vu, 0)`
    obtain ⟨hmF0U, hmF0V, hmSdU, hmSdV⟩ := hsd_mem β₀ hβ_sd
    have hyh_pt := hyh_all β₀ hβ_y (familyH0 Φ.PF β₀ hβ₀ α) (by linarith only [hh0_le])
    have hyh_eq : (y.state 0).yh ν = fun x => profW ν β₀ x - (calW β₀ + 2 * familyH0 Φ.PF β₀ hβ₀ α) := by
      funext x; unfold ChartState.yh ChartState.Wh ChartTraj.state; rw [hyβ, hyh]
    have hm_yh : MemLp (fun x => ((y.state 0).yh ν x : ℂ)) 2 (ouMeasure a₀) := by
      rw [hyh_eq]; exact hyh_pt.2.2.1
    have hχ_c : Continuous (fun x => χ (lam * x)) := hχ.1.continuous.comp (continuous_const.mul continuous_id)
    have hχ_b : ∀ x, |χ (lam * x)| ≤ 1 := fun x => by
      have h01 := hχ.2.2.1 (lam * x); rw [abs_le]; constructor <;> linarith only [h01.1, h01.2]
    have h1mχ_c : Continuous (fun x => 1 - χ (lam * x)) := continuous_const.sub hχ_c
    have h1mχ_b : ∀ x, |1 - χ (lam * x)| ≤ 1 := fun x => by
      have h01 := hχ.2.2.1 (lam * x); rw [abs_le]; constructor <;> linarith only [h01.1, h01.2]
    let linU : ℝ → ℝ := fun x =>
      χ (lam * x) * (e₀ * (refF0U ν β₀ x - refSdotU ν β₀ x)) -
        (1 - χ (lam * x)) * (2 * μ₀ * (y.state 0).b * refF0U ν β₀ x) - μ₀ * (y.state 0).cutVu ν ρ χ F x
    let linV : ℝ → ℝ := fun x =>
      χ (lam * x) * (ε₀ * (y.state 0).yh ν x - e₀ * refSdotV ν β₀ x)
    have hp1 := x2Norm_mul_bdd_le hχ_c hχ_b (memLp_real_const_mul e₀ hmF0U) (memLp_real_const_mul e₀ hmF0V)
    have hp2 := x2Norm_mul_bdd_le hχ_c hχ_b (memLp_real_const_mul (-e₀) hmSdU) (memLp_real_const_mul (-e₀) hmSdV)
    have hp3 := x2Norm_mul_bdd_le hχ_c hχ_b (MemLp.zero : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a₀))
      (memLp_real_const_mul ε₀ hm_yh)
    have hp4 := x2Norm_mul_bdd_le h1mχ_c h1mχ_b
      (memLp_real_const_mul (-(2 * μ₀ * (y.state 0).b)) hmF0U)
      (memLp_real_const_mul (-(2 * μ₀ * (y.state 0).b)) hmF0V)
    have hm_muV := memLp_real_const_mul (-μ₀) hV_memU
    have hlin_memU : MemLp (fun x => (linU x : ℂ)) 2 (ouMeasure a₀) := by
      have heq : linU = fun x =>
          ((χ (lam * x) * (e₀ * refF0U ν β₀ x) + χ (lam * x) * ((-e₀) * refSdotU ν β₀ x)) +
            χ (lam * x) * (0 : ℝ)) +
            ((1 - χ (lam * x)) * ((-(2 * μ₀ * (y.state 0).b)) * refF0U ν β₀ x) +
              (-μ₀) * (y.state 0).cutVu ν ρ χ F x) := by
        funext x; dsimp only [linU]; ring
      rw [heq]
      exact memLp_real_add (memLp_real_add (memLp_real_add hp1.1 hp2.1) hp3.1) (memLp_real_add hp4.1 hm_muV)
    have hlin_memV : MemLp (fun x => (linV x : ℂ)) 2 (ouMeasure a₀) := by
      have heq : linV = fun x =>
          ((χ (lam * x) * (e₀ * refF0V ν β₀ x) + χ (lam * x) * ((-e₀) * refSdotV ν β₀ x)) +
            χ (lam * x) * (ε₀ * (y.state 0).yh ν x)) +
            ((1 - χ (lam * x)) * ((-(2 * μ₀ * (y.state 0).b)) * refF0V ν β₀ x) + (0 : ℝ)) := by
        funext x; dsimp only [linV, refF0V]; ring
      rw [heq]
      exact memLp_real_add (memLp_real_add (memLp_real_add hp1.2.1 hp2.2.1) hp3.2.1)
        (memLp_real_add hp4.2.1 (MemLp.zero : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a₀)))
    have h4b_bd : |S₀.sigmaFn linU linV| ≤ P_t4b.eval a₀ * β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by
      have hH7 := hPH.2.2.2.2.2.2.1.1
      have hF0_x2 : x2Norm a₀ (refF0U ν β₀) (refF0V ν β₀) ≤ Np.eval a₀ * P₀ := by
        linarith only [hH7, x2Norm_nonneg a₀ (refFaU ν β₀) (refFaV ν β₀),
          x2Norm_nonneg a₀ (refSdotU ν β₀) (refSdotV ν β₀)]
      have hSd_x2 : x2Norm a₀ (refSdotU ν β₀) (refSdotV ν β₀) ≤ Np.eval a₀ * P₀ := by
        linarith only [hH7, x2Norm_nonneg a₀ (refFaU ν β₀) (refFaV ν β₀),
          x2Norm_nonneg a₀ (refF0U ν β₀) (refF0V ν β₀)]
      have hyh_x2 : x2Norm a₀ (fun _ => (0 : ℝ)) ((y.state 0).yh ν) ≤ Cy * P₀ := by
        have heq : x2Norm a₀ (fun _ => (0 : ℝ)) ((y.state 0).yh ν) = xNorm a₀ ((y.state 0).yh ν) := by
          unfold x2Norm xNorm; congr 1
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_; ring
        rw [heq, hyh_eq]; exact hyh_pt.2.2.2
      have hVu_x2 : x2Norm a₀ ((y.state 0).cutVu ν ρ χ F) (fun _ => (0 : ℝ)) ≤
          Nadm.eval a₀ * P₀ * Δ₀ + β₀ ^ (-(20 : ℝ)) := by
        have h1 : x2Norm a₀ ((y.state 0).cutVu ν ρ χ F) (fun _ => (0 : ℝ)) ≤
            x2Norm a₀ ((y.state 0).cutVu ν ρ χ F) ((y.state 0).cutVv ν ρ χ T) := by
          unfold x2Norm; apply Real.sqrt_le_sqrt
          refine setIntegral_mono_on
            (integrableOn_sq_pair_of_memLp hV_memU (MemLp.zero : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a₀)))
            (integrableOn_sq_pair_of_memLp hV_memU hV_memV) measurableSet_Ioi fun x _ => ?_
          exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg ((y.state 0).cutVv ν ρ χ T x)]) (gw_pos a₀ x).le
        exact h1.trans hV_x2
      -- Split `S₀.sigmaFn linU linV` into 5 pieces via `sigmaFn_add_of_memLp` and bound each via `hσ_pt.2.2`
      have hlin_u : linU = fun x =>
          ((χ (lam * x) * (e₀ * refF0U ν β₀ x) + χ (lam * x) * ((-e₀) * refSdotU ν β₀ x)) +
            χ (lam * x) * (0 : ℝ)) +
            ((1 - χ (lam * x)) * ((-(2 * μ₀ * (y.state 0).b)) * refF0U ν β₀ x) +
              (-μ₀) * (y.state 0).cutVu ν ρ χ F x) := by funext x; dsimp only [linU]; ring
      have hlin_v : linV = fun x =>
          ((χ (lam * x) * (e₀ * refF0V ν β₀ x) + χ (lam * x) * ((-e₀) * refSdotV ν β₀ x)) +
            χ (lam * x) * (ε₀ * (y.state 0).yh ν x)) +
            ((1 - χ (lam * x)) * ((-(2 * μ₀ * (y.state 0).b)) * refF0V ν β₀ x) + (-μ₀) * (0 : ℝ)) := by
        funext x; dsimp only [linV, refF0V]; ring
      rw [hlin_u, hlin_v,
        sigmaFn_add_of_memLp S₀ (memLp_real_add (memLp_real_add hp1.1 hp2.1) hp3.1)
          (memLp_real_add (memLp_real_add hp1.2.1 hp2.2.1) hp3.2.1)
          (memLp_real_add hp4.1 hm_muV)
          (memLp_real_add hp4.2.1 (memLp_real_const_mul (-μ₀) (MemLp.zero : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a₀)))),
        sigmaFn_add_of_memLp S₀ (memLp_real_add hp1.1 hp2.1) (memLp_real_add hp1.2.1 hp2.2.1) hp3.1 hp3.2.1,
        sigmaFn_add_of_memLp S₀ hp1.1 hp1.2.1 hp2.1 hp2.2.1,
        sigmaFn_add_of_memLp S₀ hp4.1 hp4.2.1 hm_muV
          (memLp_real_const_mul (-μ₀) (MemLp.zero : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a₀)))]
      have hb1 : |S₀.sigmaFn (fun x => χ (lam * x) * (e₀ * refF0U ν β₀ x))
          (fun x => χ (lam * x) * (e₀ * refF0V ν β₀ x))| ≤ Nσ.eval a₀ * (Ce * (1 + a₀) * Np.eval a₀) * β₀ ^ (-pExp ρ) := by
        have h1 := (hσ_pt.2.2 _ _ hp1.1 hp1.2.1).trans
          (mul_le_mul_of_nonneg_left hp1.2.2 (div_nonneg (Nσ.eval_pos ha0.le).le hP0.le))
        rw [x2Norm_smul, abs_of_nonneg he0_bd.1] at h1
        have h2 : e₀ * x2Norm a₀ (refF0U ν β₀) (refF0V ν β₀) ≤ Ce * (1 + a₀) * β₀ ^ (-pExp ρ) * (Np.eval a₀ * P₀) :=
          mul_le_mul (he0_bd.2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith only [ha0]) hCe0.le) (Real.rpow_nonneg hβpos.le _)))
            hF0_x2 (x2Norm_nonneg _ _ _) (by positivity)
        have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg (Nσ.eval_pos ha0.le).le hP0.le))
        have heq : (Nσ.eval a₀ / P₀) * (Ce * (1 + a₀) * β₀ ^ (-pExp ρ) * (Np.eval a₀ * P₀)) =
            Nσ.eval a₀ * (Ce * (1 + a₀) * Np.eval a₀) * β₀ ^ (-pExp ρ) := by field_simp [hP0.ne']
        linarith only [h3, heq]
      have hb2 : |S₀.sigmaFn (fun x => χ (lam * x) * ((-e₀) * refSdotU ν β₀ x))
          (fun x => χ (lam * x) * ((-e₀) * refSdotV ν β₀ x))| ≤ Nσ.eval a₀ * (Ce * (1 + a₀) * Np.eval a₀) * β₀ ^ (-pExp ρ) := by
        have h1 := (hσ_pt.2.2 _ _ hp2.1 hp2.2.1).trans
          (mul_le_mul_of_nonneg_left hp2.2.2 (div_nonneg (Nσ.eval_pos ha0.le).le hP0.le))
        rw [x2Norm_smul, abs_neg, abs_of_nonneg he0_bd.1] at h1
        have h2 : e₀ * x2Norm a₀ (refSdotU ν β₀) (refSdotV ν β₀) ≤ Ce * (1 + a₀) * β₀ ^ (-pExp ρ) * (Np.eval a₀ * P₀) :=
          mul_le_mul (he0_bd.2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith only [ha0]) hCe0.le) (Real.rpow_nonneg hβpos.le _)))
            hSd_x2 (x2Norm_nonneg _ _ _) (by positivity)
        have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg (Nσ.eval_pos ha0.le).le hP0.le))
        have heq : (Nσ.eval a₀ / P₀) * (Ce * (1 + a₀) * β₀ ^ (-pExp ρ) * (Np.eval a₀ * P₀)) =
            Nσ.eval a₀ * (Ce * (1 + a₀) * Np.eval a₀) * β₀ ^ (-pExp ρ) := by field_simp [hP0.ne']
        linarith only [h3, heq]
      have hb3 : |S₀.sigmaFn (fun x => χ (lam * x) * (0 : ℝ))
          (fun x => χ (lam * x) * (ε₀ * (y.state 0).yh ν x))| ≤ Nσ.eval a₀ * (Cy * P_eps.eval a₀) * β₀ ^ (-pExp ρ) := by
        have h1 := (hσ_pt.2.2 _ _ hp3.1 hp3.2.1).trans
          (mul_le_mul_of_nonneg_left hp3.2.2 (div_nonneg (Nσ.eval_pos ha0.le).le hP0.le))
        have hsm : x2Norm a₀ (fun _ => (0 : ℝ)) (fun x => ε₀ * (y.state 0).yh ν x) =
            ε₀ * x2Norm a₀ (fun _ => (0 : ℝ)) ((y.state 0).yh ν) := by
          have h0 : (fun _ : ℝ => (0 : ℝ)) = fun _ => ε₀ * (0 : ℝ) := by funext _; ring
          conv_lhs => rw [h0]
          rw [x2Norm_smul, abs_of_nonneg hε0_bd.1]
        rw [hsm] at h1
        have h2 := h1.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul hε0_bd.2 hyh_x2 (x2Norm_nonneg _ _ _) (by positivity))
          (div_nonneg (Nσ.eval_pos ha0.le).le hP0.le))
        have heq : (Nσ.eval a₀ / P₀) * (P_eps.eval a₀ * β₀ ^ (-pExp ρ) * (Cy * P₀)) =
            Nσ.eval a₀ * (Cy * P_eps.eval a₀) * β₀ ^ (-pExp ρ) := by field_simp [hP0.ne']
        linarith only [h2, heq]
      have hβ_p_Δ : β₀ ^ (-pExp ρ) ≤ β₀ ^ (-(1 / 2 : ℝ)) * ((sc.M0.coeff 0)⁻¹ * Δ₀) := by
        have h1 : β₀ ^ (-pExp ρ) = β₀ ^ (-(1 : ℝ)) * β₀ ^ (1 - pExp ρ) := by
          rw [← Real.rpow_add hβpos]; congr 1; ring
        have h2 : β₀ ^ (-(1 : ℝ)) ≤ β₀ ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
        have h3 : β₀ ^ (1 - pExp ρ) ≤ (sc.M0.coeff 0)⁻¹ * Δ₀ := by
          have h := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hM0_ge (Real.rpow_nonneg hβpos.le (1 - pExp ρ)))
            (inv_pos.mpr hM0_c0).le
          rwa [← mul_assoc, inv_mul_cancel₀ hM0_c0.ne', one_mul] at h
        rw [h1]
        exact mul_le_mul h2 h3 (Real.rpow_nonneg hβpos.le _) (Real.rpow_nonneg hβpos.le _)
      have hβ_nu_half : β₀ ^ (-ν⁻¹) ≤ β₀ ^ (-(1 / 2 : ℝ)) := by
        have h1 : (1 : ℝ) < ν⁻¹ := one_lt_inv_iff₀.mpr ⟨hν0, hν2⟩
        exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [h1])
      have hb4 : |S₀.sigmaFn (fun x => (1 - χ (lam * x)) * ((-(2 * μ₀ * (y.state 0).b)) * refF0U ν β₀ x))
          (fun x => (1 - χ (lam * x)) * ((-(2 * μ₀ * (y.state 0).b)) * refF0V ν β₀ x))| ≤
          Nσ.eval a₀ * Ncent.eval a₀ * (2 * Nb.eval a₀ * Np.eval a₀) * β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by
        have h1 := (hσ_pt.2.2 _ _ hp4.1 hp4.2.1).trans
          (mul_le_mul_of_nonneg_left hp4.2.2 (div_nonneg (Nσ.eval_pos ha0.le).le hP0.le))
        rw [x2Norm_smul, abs_neg, abs_mul, abs_mul, show |(2 : ℝ)| = 2 from abs_of_pos two_pos,
          abs_of_nonneg hμ0, hys_b_eq] at h1
        rw [hys_b_eq]
        have h2 : 2 * μ₀ * |familyB0 Φ.PF β₀ hβ₀ α| * x2Norm a₀ (refF0U ν β₀) (refF0V ν β₀) ≤
            2 * (Ncent.eval a₀ * β₀ ^ (-(1 / 2 : ℝ))) * (Nb.eval a₀ * Δ₀) * (Np.eval a₀ * P₀) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
            (hμ_le.trans (mul_le_mul_of_nonneg_left hβ_nu_half (Ncent.eval_pos ha0.le).le)) two_pos.le)
            hb0_fam (abs_nonneg _) (by positivity)) hF0_x2 (x2Norm_nonneg _ _ _) (by positivity)
        have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg (Nσ.eval_pos ha0.le).le hP0.le))
        have heq : (Nσ.eval a₀ / P₀) * (2 * (Ncent.eval a₀ * β₀ ^ (-(1 / 2 : ℝ))) * (Nb.eval a₀ * Δ₀) * (Np.eval a₀ * P₀)) =
            Nσ.eval a₀ * Ncent.eval a₀ * (2 * Nb.eval a₀ * Np.eval a₀) * β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by
          field_simp [hP0.ne']
        linarith only [h3, heq]
      have hb5 : |S₀.sigmaFn (fun x => (-μ₀) * (y.state 0).cutVu ν ρ χ F x) (fun _ => (-μ₀) * (0 : ℝ))| ≤
          Nσ.eval a₀ * Ncent.eval a₀ * (Nadm.eval a₀ + 1) * β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by
        have h1 := hσ_pt.2.2 _ _ hm_muV
          (memLp_real_const_mul (-μ₀) (MemLp.zero : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a₀)))
        rw [x2Norm_smul, abs_neg, abs_of_nonneg hμ0] at h1
        have hβ20_le : β₀ ^ (-(20 : ℝ)) ≤ P₀ * Δ₀ := by
          have h1' : β₀ ^ (-(20 : ℝ)) ≤ β₀ ^ (-(1 : ℝ)) * β₀ ^ (-(1 : ℝ)) := by
            rw [← Real.rpow_add hβpos]; exact Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
          have h2' : (sc.M0.coeff 0)⁻¹ * β₀ ^ (-(1 : ℝ)) ≤ 1 := by simpa only [PosPoly.eval_const] using hasy_c0
          calc β₀ ^ (-(20 : ℝ)) ≤ β₀ ^ (-(1 : ℝ)) * ((sc.M0.coeff 0)⁻¹ * Δ₀) :=
                h1'.trans (mul_le_mul_of_nonneg_left hΔ_lo (Real.rpow_nonneg hβpos.le _))
            _ = ((sc.M0.coeff 0)⁻¹ * β₀ ^ (-(1 : ℝ))) * Δ₀ := by ring
            _ ≤ 1 * Δ₀ := mul_le_mul_of_nonneg_right h2' hΔ0.le
            _ ≤ P₀ * Δ₀ := by rw [one_mul]; exact le_mul_of_one_le_left hΔ0.le hP1
        have hV_bd : x2Norm a₀ ((y.state 0).cutVu ν ρ χ F) (fun _ => (0 : ℝ)) ≤ (Nadm.eval a₀ + 1) * P₀ * Δ₀ := by
          linarith only [hVu_x2, hβ20_le]
        have h2 : μ₀ * x2Norm a₀ ((y.state 0).cutVu ν ρ χ F) (fun _ => (0 : ℝ)) ≤
            (Ncent.eval a₀ * β₀ ^ (-(1 / 2 : ℝ))) * ((Nadm.eval a₀ + 1) * P₀ * Δ₀) :=
          mul_le_mul (hμ_le.trans (mul_le_mul_of_nonneg_left hβ_nu_half (Ncent.eval_pos ha0.le).le))
            hV_bd (x2Norm_nonneg _ _ _) (by positivity)
        have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg (Nσ.eval_pos ha0.le).le hP0.le))
        have heq : (Nσ.eval a₀ / P₀) * (Ncent.eval a₀ * β₀ ^ (-(1 / 2 : ℝ)) * ((Nadm.eval a₀ + 1) * P₀ * Δ₀)) =
            Nσ.eval a₀ * Ncent.eval a₀ * (Nadm.eval a₀ + 1) * β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by
          field_simp [hP0.ne']
        linarith only [h3, heq]
      have hsum123 : |S₀.sigmaFn (fun x => χ (lam * x) * (e₀ * refF0U ν β₀ x))
          (fun x => χ (lam * x) * (e₀ * refF0V ν β₀ x))| +
          |S₀.sigmaFn (fun x => χ (lam * x) * ((-e₀) * refSdotU ν β₀ x))
          (fun x => χ (lam * x) * ((-e₀) * refSdotV ν β₀ x))| +
          |S₀.sigmaFn (fun x => χ (lam * x) * (0 : ℝ))
          (fun x => χ (lam * x) * (ε₀ * (y.state 0).yh ν x))| ≤
          (sc.M0.coeff 0)⁻¹ * (Nσ.eval a₀ * (2 * Ce * Np.eval a₀ * (1 + a₀) + Cy * P_eps.eval a₀)) *
            β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by
        have hA : Nσ.eval a₀ * (Ce * (1 + a₀) * Np.eval a₀) * β₀ ^ (-pExp ρ) +
            Nσ.eval a₀ * (Ce * (1 + a₀) * Np.eval a₀) * β₀ ^ (-pExp ρ) +
            Nσ.eval a₀ * (Cy * P_eps.eval a₀) * β₀ ^ (-pExp ρ) =
            (Nσ.eval a₀ * (2 * Ce * Np.eval a₀ * (1 + a₀) + Cy * P_eps.eval a₀)) * β₀ ^ (-pExp ρ) := by ring
        have hB := mul_le_mul_of_nonneg_left hβ_p_Δ
          (show 0 ≤ Nσ.eval a₀ * (2 * Ce * Np.eval a₀ * (1 + a₀) + Cy * P_eps.eval a₀) by positivity)
        have hC : Nσ.eval a₀ * (2 * Ce * Np.eval a₀ * (1 + a₀) + Cy * P_eps.eval a₀) *
            (β₀ ^ (-(1 / 2 : ℝ)) * ((sc.M0.coeff 0)⁻¹ * Δ₀)) =
            (sc.M0.coeff 0)⁻¹ * (Nσ.eval a₀ * (2 * Ce * Np.eval a₀ * (1 + a₀) + Cy * P_eps.eval a₀)) *
              β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by ring
        linarith only [hb1, hb2, hb3, hA, hB, hC]
      have hPt4b : P_t4b.eval a₀ =
          (sc.M0.coeff 0)⁻¹ * (Nσ.eval a₀ * (2 * Ce * Np.eval a₀ * (1 + a₀) + Cy * P_eps.eval a₀)) +
          Nσ.eval a₀ * (Ncent.eval a₀ * (2 * (Nb.eval a₀ * Np.eval a₀) + (Nadm.eval a₀ + 1))) := by
        simp only [P_t4b, P_lin, PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_mul,
          PosPoly.eval_linear, PosPoly.eval_const]
        ring
      rw [hPt4b]
      have htri1 := abs_add_le
        (S₀.sigmaFn (fun x => χ (lam * x) * (e₀ * refF0U ν β₀ x)) (fun x => χ (lam * x) * (e₀ * refF0V ν β₀ x)) +
         S₀.sigmaFn (fun x => χ (lam * x) * ((-e₀) * refSdotU ν β₀ x)) (fun x => χ (lam * x) * ((-e₀) * refSdotV ν β₀ x)) +
         S₀.sigmaFn (fun x => χ (lam * x) * 0) (fun x => χ (lam * x) * (ε₀ * (y.state 0).yh ν x)))
        (S₀.sigmaFn (fun x => (1 - χ (lam * x)) * (-(2 * μ₀ * (y.state 0).b) * refF0U ν β₀ x))
          (fun x => (1 - χ (lam * x)) * (-(2 * μ₀ * (y.state 0).b) * refF0V ν β₀ x)) +
         S₀.sigmaFn (fun x => -μ₀ * (y.state 0).cutVu ν ρ χ F x) (fun _ => -μ₀ * 0))
      have htri2 := abs_add_le
        (S₀.sigmaFn (fun x => χ (lam * x) * (e₀ * refF0U ν β₀ x)) (fun x => χ (lam * x) * (e₀ * refF0V ν β₀ x)) +
         S₀.sigmaFn (fun x => χ (lam * x) * ((-e₀) * refSdotU ν β₀ x)) (fun x => χ (lam * x) * ((-e₀) * refSdotV ν β₀ x)))
        (S₀.sigmaFn (fun x => χ (lam * x) * 0) (fun x => χ (lam * x) * (ε₀ * (y.state 0).yh ν x)))
      have htri3 := abs_add_le
        (S₀.sigmaFn (fun x => χ (lam * x) * (e₀ * refF0U ν β₀ x)) (fun x => χ (lam * x) * (e₀ * refF0V ν β₀ x)))
        (S₀.sigmaFn (fun x => χ (lam * x) * ((-e₀) * refSdotU ν β₀ x)) (fun x => χ (lam * x) * ((-e₀) * refSdotV ν β₀ x)))
      have htri4 := abs_add_le
        (S₀.sigmaFn (fun x => (1 - χ (lam * x)) * (-(2 * μ₀ * (y.state 0).b) * refF0U ν β₀ x))
          (fun x => (1 - χ (lam * x)) * (-(2 * μ₀ * (y.state 0).b) * refF0V ν β₀ x)))
        (S₀.sigmaFn (fun x => -μ₀ * (y.state 0).cutVu ν ρ χ F x) (fun _ => -μ₀ * 0))
      linarith only [htri1, htri2, htri3, htri4, hsum123, hb4, hb5]
    -- 4d: cutoff commutator `commU, commV`
    obtain ⟨hcmU, hcmV, hcm_x2⟩ := hcomm β₀ K₀ hβ₀ hβ_comm hKlo hKhi α hα F T τmax y s₁ hctx hyβ hyK hyh hyτ
    let commU : ℝ → ℝ := fun x =>
      -(ν * (lam ^ 2 * deriv (deriv χ) (lam * x) * (y.state 0).rawZu ν ρ F x +
        2 * lam * deriv χ (lam * x) * deriv ((y.state 0).rawZu ν ρ F) x))
    let commV : ℝ → ℝ := fun x =>
      -(lam ^ 2 * deriv (deriv χ) (lam * x) * (y.state 0).rawZv ν ρ T x +
        2 * lam * deriv χ (lam * x) * deriv ((y.state 0).rawZv ν ρ T) x)
    have h4d_bd : |S₀.sigmaFn commU commV| ≤ P_t4d.eval a₀ * β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by
      have h1 := (hσ_pt.2.2 commU commV hcmU hcmV).trans
        (mul_le_mul_of_nonneg_left hcm_x2 (div_nonneg (Nσ.eval_pos ha0.le).le hP0.le))
      have h2 : β₀ ^ (-(20 : ℝ)) / P₀ ≤ β₀ ^ (-(1 / 2 : ℝ)) * ((sc.M0.coeff 0)⁻¹ * Δ₀) := by
        have h2a : β₀ ^ (-(20 : ℝ)) / P₀ ≤ β₀ ^ (-(1 / 2 : ℝ)) * β₀ ^ (-(1 : ℝ)) := by
          rw [← Real.rpow_add hβpos, div_le_iff₀ hP0]
          exact (Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)).trans
            (le_mul_of_one_le_right (Real.rpow_nonneg hβpos.le _) hP1)
        exact h2a.trans (mul_le_mul_of_nonneg_left hΔ_lo (Real.rpow_nonneg hβpos.le _))
      have hPt4d : P_t4d.eval a₀ = (sc.M0.coeff 0)⁻¹ * Nσ.eval a₀ := by
        dsimp only [P_t4d]; rw [PosPoly.eval_smulPos]
      rw [hPt4d]
      calc |S₀.sigmaFn commU commV|
          ≤ Nσ.eval a₀ * (β₀ ^ (-(20 : ℝ)) / P₀) := h1.trans (by rw [div_mul_eq_mul_div, mul_div_assoc])
        _ ≤ Nσ.eval a₀ * (β₀ ^ (-(1 / 2 : ℝ)) * ((sc.M0.coeff 0)⁻¹ * Δ₀)) :=
            mul_le_mul_of_nonneg_left h2 (Nσ.eval_pos ha0.le).le
        _ = (sc.M0.coeff 0)⁻¹ * Nσ.eval a₀ * β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by ring
    -- Recombine `bulkPhase = nonlinExp + lin + comm`
    have hbulk_u : ∀ x > 0, bulkPhaseU ν ρ χ F T y (Icc 0 s₁) 0 x =
        (nonlinExpU ν ρ χ F T (y.state 0) x + linU x) + commU x := fun x _ => by
      rw [bulkPhaseU_eq_expanded]
      dsimp only [linU, commU, lam, e₀, μ₀]
      have hμ_st : (y.state 0).mu ν = refMu ν β₀ := by unfold ChartState.mu ChartTraj.state; rw [hyβ]
      rw [hyβ, hμ_st]; ring
    have hbulk_v : ∀ x > 0, bulkPhaseV ν ρ χ F T y (Icc 0 s₁) 0 x =
        (nonlinExpV ν ρ χ F T (y.state 0) x + linV x) + commV x := fun x _ => by
      rw [bulkPhaseV_eq_expanded]
      dsimp only [linV, commV, lam, e₀, ε₀]
      rw [hyβ]; ring
    rw [sigmaFn_congr_Ioi S₀
      ((memLp_real_add (memLp_real_add hnl_mem.1 hlin_memU) hcmU).ae_eq (by
        filter_upwards [ouMeasure_ae_pos a₀] with x hx
        exact congrArg Complex.ofReal (hbulk_u x hx).symm))
      ((memLp_real_add (memLp_real_add hnl_mem.2 hlin_memV) hcmV).ae_eq (by
        filter_upwards [ouMeasure_ae_pos a₀] with x hx
        exact congrArg Complex.ofReal (hbulk_v x hx).symm))
      hbulk_u hbulk_v,
      sigmaFn_add_of_memLp S₀ (memLp_real_add hnl_mem.1 hlin_memU) (memLp_real_add hnl_mem.2 hlin_memV) hcmU hcmV,
      sigmaFn_add_of_memLp S₀ hnl_mem.1 hnl_mem.2 hlin_memU hlin_memV]
    have htri1 := abs_add_le
      (S₀.sigmaFn (nonlinExpU ν ρ χ F T (y.state 0)) (nonlinExpV ν ρ χ F T (y.state 0)) + S₀.sigmaFn linU linV)
      (S₀.sigmaFn commU commV)
    have htri2 := abs_add_le
      (S₀.sigmaFn (nonlinExpU ν ρ χ F T (y.state 0)) (nonlinExpV ν ρ χ F T (y.state 0)))
      (S₀.sigmaFn linU linV)
    linarith only [htri1, htri2, h4a_bd, h4b_bd, h4d_bd]
  -- Terms 5, 6, 7 combined
  have hT567 : |(y.state 0).b * e₀ * (Φ.PF.five (y.β 0) hβ_st).sigmaFn (refFaDotU ν (y.β 0)) (refFaDotV ν (y.β 0)) -
      (y.state 0).b * ε₀ * (1 - (Φ.PF.five (y.β 0) hβ_st).deltaG) +
      e₀ * sigmaDotFn Φ.PF (y.β 0) ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T)| ≤
      P_t567.eval a₀ * β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by
    rw [hys_b_eq,
      hS_congr (fun b hb => (Φ.PF.five b hb).sigmaFn (refFaDotU ν b) (refFaDotV ν b)),
      hS_congr (fun b hb => (Φ.PF.five b hb).deltaG), hyβ]
    have hβ_p_half : β₀ ^ (-pExp ρ) ≤ β₀ ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hp1])
    have he0_half : e₀ ≤ Ce * (1 + a₀) * β₀ ^ (-(1 / 2 : ℝ)) :=
      he0_bd.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [ha0]) hCe0.le) hβ_p_half
        (Real.rpow_nonneg hβpos.le _) (by positivity))
    have hε0_half : ε₀ ≤ P_eps.eval a₀ * β₀ ^ (-(1 / 2 : ℝ)) :=
      hε0_bd.2.trans (mul_le_mul_of_nonneg_left hβ_p_half (P_eps.eval_pos ha0.le).le)
    -- Term 5
    have h5 : |familyB0 Φ.PF β₀ hβ₀ α * e₀ * S₀.sigmaFn (refFaDotU ν β₀) (refFaDotV ν β₀)| ≤
        Ce * (Nb.eval a₀ * ((1 + a₀) * NfaDot.eval a₀)) * β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by
      rw [abs_mul, abs_mul, abs_of_nonneg he0_bd.1]
      have hfd := hfaDot β₀ hβ₀ hβ_faDot
      have h1 := mul_le_mul (mul_le_mul hb0_fam he0_half he0_bd.1 (by positivity)) hfd (abs_nonneg _) (by positivity)
      linarith only [h1]
    -- Term 6
    have hFa_m := memLp_refFa_pair S₀ (hell S₀ hβ_ell).1
    have hFa_x2 : x2Norm a₀ (refFaU ν β₀) (refFaV ν β₀) ≤ Np.eval a₀ * P₀ := by
      linarith only [hPH.2.2.2.2.2.2.1.1, x2Norm_nonneg a₀ (refF0U ν β₀) (refF0V ν β₀),
        x2Norm_nonneg a₀ (refSdotU ν β₀) (refSdotV ν β₀)]
    have h6 : |familyB0 Φ.PF β₀ hβ₀ α * ε₀ * (1 - S₀.deltaG)| ≤
        Nb.eval a₀ * (P_eps.eval a₀ * (Nσ.eval a₀ * Np.eval a₀)) * β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hε0_bd.1]
      have h1md : 1 - S₀.deltaG = S₀.sigmaFn (refFaU ν β₀) (refFaV ν β₀) := by
        unfold FiveModeData.deltaG; ring
      rw [h1md]
      have hsigFa : |S₀.sigmaFn (refFaU ν β₀) (refFaV ν β₀)| ≤ Nσ.eval a₀ * Np.eval a₀ := by
        have h1 := (hσ_pt.2.2 _ _ hFa_m.1 hFa_m.2.1).trans
          (mul_le_mul_of_nonneg_left hFa_x2 (div_nonneg (Nσ.eval_pos ha0.le).le hP0.le))
        have heq : Nσ.eval a₀ / P₀ * (Np.eval a₀ * P₀) = Nσ.eval a₀ * Np.eval a₀ := by field_simp [hP0.ne']
        linarith only [h1, heq]
      have h1 := mul_le_mul (mul_le_mul hb0_fam hε0_half hε0_bd.1 (by positivity)) hsigFa (abs_nonneg _) (by positivity)
      linarith only [h1]
    -- Term 7
    have h7 : |e₀ * sigmaDotFn Φ.PF β₀ ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T)| ≤
        Ce * ((1 + a₀) * (Nσdot.eval a₀ * ((Nadm.eval a₀ + Nb.eval a₀ * Np.eval a₀) + 1))) *
          β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by
      rw [abs_mul, abs_of_nonneg he0_bd.1]
      have haug_mU : MemLp (fun x => ((y.state 0).augUu ν ρ χ F x : ℂ)) 2 (ouMeasure a₀) := by
        have heq : (y.state 0).augUu ν ρ χ F = fun x =>
            (y.state 0).cutVu ν ρ χ F x + familyB0 Φ.PF β₀ hβ₀ α * refFaU ν β₀ x := by
          funext x; unfold ChartState.augUu; rw [hys_b_eq, show (y.state 0).β = β₀ from hyβ]
        rw [heq]; exact memLp_real_add hV_memU (memLp_real_const_mul _ hFa_m.1)
      have haug_mV : MemLp (fun x => ((y.state 0).augUv ν ρ χ T x : ℂ)) 2 (ouMeasure a₀) := by
        have heq : (y.state 0).augUv ν ρ χ T = fun x =>
            (y.state 0).cutVv ν ρ χ T x + familyB0 Φ.PF β₀ hβ₀ α * refFaV ν β₀ x := by
          funext x; unfold ChartState.augUv; rw [hys_b_eq, show (y.state 0).β = β₀ from hyβ]
        rw [heq]; exact memLp_real_add hV_memV (memLp_real_const_mul _ hFa_m.2.1)
      have haug_x2 : x2Norm a₀ ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T) ≤
          (Nadm.eval a₀ + Nb.eval a₀ * Np.eval a₀ + 1) * P₀ * Δ₀ := by
        have heqU : (y.state 0).augUu ν ρ χ F = fun x =>
            (y.state 0).cutVu ν ρ χ F x + familyB0 Φ.PF β₀ hβ₀ α * refFaU ν β₀ x := by
          funext x; unfold ChartState.augUu; rw [hys_b_eq, show (y.state 0).β = β₀ from hyβ]
        have heqV : (y.state 0).augUv ν ρ χ T = fun x =>
            (y.state 0).cutVv ν ρ χ T x + familyB0 Φ.PF β₀ hβ₀ α * refFaV ν β₀ x := by
          funext x; unfold ChartState.augUv; rw [hys_b_eq, show (y.state 0).β = β₀ from hyβ]
        rw [heqU, heqV]
        have htri := x2Norm_add_le
          (integrableOn_sq_pair_of_memLp hV_memU hV_memV)
          (integrableOn_sq_pair_of_memLp
            (memLp_real_const_mul (familyB0 Φ.PF β₀ hβ₀ α) hFa_m.1)
            (memLp_real_const_mul (familyB0 Φ.PF β₀ hβ₀ α) hFa_m.2.1))
          (integrableOn_sq_pair_of_memLp
            (memLp_real_add hV_memU (memLp_real_const_mul (familyB0 Φ.PF β₀ hβ₀ α) hFa_m.1))
            (memLp_real_add hV_memV (memLp_real_const_mul (familyB0 Φ.PF β₀ hβ₀ α) hFa_m.2.1)))
        rw [x2Norm_smul] at htri
        have hbFa : |familyB0 Φ.PF β₀ hβ₀ α| * x2Norm a₀ (refFaU ν β₀) (refFaV ν β₀) ≤
            Nb.eval a₀ * Np.eval a₀ * P₀ * Δ₀ := by
          have h1 := mul_le_mul hb0_fam hFa_x2 (x2Norm_nonneg _ _ _) (by positivity)
          linarith only [h1]
        have hβ20_le : β₀ ^ (-(20 : ℝ)) ≤ P₀ * Δ₀ := by
          have h1' : β₀ ^ (-(20 : ℝ)) ≤ β₀ ^ (-(1 : ℝ)) * β₀ ^ (-(1 : ℝ)) := by
            rw [← Real.rpow_add hβpos]; exact Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
          have h2' : (sc.M0.coeff 0)⁻¹ * β₀ ^ (-(1 : ℝ)) ≤ 1 := by simpa only [PosPoly.eval_const] using hasy_c0
          calc β₀ ^ (-(20 : ℝ)) ≤ β₀ ^ (-(1 : ℝ)) * ((sc.M0.coeff 0)⁻¹ * Δ₀) :=
                h1'.trans (mul_le_mul_of_nonneg_left hΔ_lo (Real.rpow_nonneg hβpos.le _))
            _ = ((sc.M0.coeff 0)⁻¹ * β₀ ^ (-(1 : ℝ))) * Δ₀ := by ring
            _ ≤ 1 * Δ₀ := mul_le_mul_of_nonneg_right h2' hΔ0.le
            _ ≤ P₀ * Δ₀ := by rw [one_mul]; exact le_mul_of_one_le_left hΔ0.le hP1
        linarith only [htri, hV_x2, hbFa, hβ20_le]
      have hsd_bd := (hσdot β₀ hβ₀ hβ_σdot _ _ haug_mU haug_mV).trans
        (mul_le_mul_of_nonneg_left haug_x2 (div_nonneg (Nσdot.eval_pos ha0.le).le hP0.le))
      have hsd_simp : |sigmaDotFn Φ.PF β₀ ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T)| ≤
          Nσdot.eval a₀ * ((Nadm.eval a₀ + Nb.eval a₀ * Np.eval a₀) + 1) * Δ₀ := by
        have heq : (Nσdot.eval a₀ / P₀) * ((Nadm.eval a₀ + Nb.eval a₀ * Np.eval a₀ + 1) * P₀ * Δ₀) =
            Nσdot.eval a₀ * ((Nadm.eval a₀ + Nb.eval a₀ * Np.eval a₀) + 1) * Δ₀ := by
          field_simp [hP0.ne']
        linarith only [hsd_bd, heq]
      have h1 := mul_le_mul he0_half hsd_simp (abs_nonneg _) (by positivity)
      linarith only [h1]
    have hPt567 : P_t567.eval a₀ =
        Ce * (Nb.eval a₀ * ((1 + a₀) * NfaDot.eval a₀)) +
        (Nb.eval a₀ * (P_eps.eval a₀ * (Nσ.eval a₀ * Np.eval a₀)) +
         Ce * ((1 + a₀) * (Nσdot.eval a₀ * ((Nadm.eval a₀ + Nb.eval a₀ * Np.eval a₀) + 1)))) := by
      simp only [P_t567, P_lin, PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_mul,
        PosPoly.eval_linear, PosPoly.eval_const]
      ring
    rw [hPt567]
    have htri1 := abs_add_le
      (familyB0 Φ.PF β₀ hβ₀ α * e₀ * S₀.sigmaFn (refFaDotU ν β₀) (refFaDotV ν β₀) -
       familyB0 Φ.PF β₀ hβ₀ α * ε₀ * (1 - S₀.deltaG))
      (e₀ * sigmaDotFn Φ.PF β₀ ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T))
    have htri2 := abs_sub
      (familyB0 Φ.PF β₀ hβ₀ α * e₀ * S₀.sigmaFn (refFaDotU ν β₀) (refFaDotV ν β₀))
      (familyB0 Φ.PF β₀ hβ₀ α * ε₀ * (1 - S₀.deltaG))
    linarith only [htri1, htri2, h5, h6, h7]
  -- Combine all 7 terms of `chartPhaseRhsH0` into `≤ P_tot.eval a₀ * β₀ ^ (-(1/2)) * Δ₀ ≤ (1/4) * Δ₀`!
  have hPtot_eval : P_tot.eval a₀ =
      P_t2.eval a₀ + P_t3.eval a₀ + P_t4a.eval a₀ + P_t4b.eval a₀ + P_t4d.eval a₀ + P_t567.eval a₀ := by
    dsimp only [P_tot]; simp only [PosPoly.eval_add]
  have hPtot_le : P_tot.eval a₀ * β₀ ^ (-(1 / 2 : ℝ)) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right (P_tot.eval_mono ha0.le ha_le) (Real.rpow_nonneg hβpos.le _)).trans hasy_tot
  have hrhs_tri : |chartPhaseRhsH0 Φ.PF ρ χ F T y (Icc 0 s₁) 0 hβ_st| ≤
      P_tot.eval a₀ * β₀ ^ (-(1 / 2 : ℝ)) * Δ₀ := by
    unfold chartPhaseRhsH0
    dsimp only
    change |(y.state 0).phik Φ.PF ρ χ F T hβ_st +
      (Φ.PF.five (y.β 0) hβ_st).pinCoeff .weak * ((Φ.PF.five (y.β 0) hβ_st).eig .weak + ε₀) *
        (y.state 0).modeQ Φ.PF ρ χ F T hβ_st .weak +
      (Φ.PF.five (y.β 0) hβ_st).pinCoeff .amp * ((Φ.PF.five (y.β 0) hβ_st).eig .amp + ε₀) *
        (y.state 0).modeQ Φ.PF ρ χ F T hβ_st .amp +
      2 * (y.state 0).a ν * (y.state 0).b *
        ((Φ.PF.five (y.β 0) hβ_st).sigmaFn (dilOp ((y.state 0).cutVu ν ρ χ F)) (dilOp ((y.state 0).cutVv ν ρ χ T)) -
         (Φ.PF.five (y.β 0) hβ_st).sigmaFn
          (fun x => (1 - χ ((y.state 0).lam ρ * x)) * refFaU ν (y.β 0) x)
          (fun x => (1 - χ ((y.state 0).lam ρ * x)) * refFaV ν (y.β 0) x)) +
      (Φ.PF.five (y.β 0) hβ_st).sigmaFn
        (fun x => nonlinExpOnlyU ν (y.β 0) ((y.state 0).cutVu ν ρ χ F) ((y.state 0).cutVv ν ρ χ T) x +
          χ ((y.state 0).lam ρ * x) * lawRemLhU ν ρ (y.state 0) ((y.state 0).cutVu ν ρ χ F) ((y.state 0).cutVv ν ρ χ T) x +
          e₀ * (refF0U ν (y.β 0) x - refSdotU ν (y.β 0) x) -
          (y.state 0).mu ν * (y.state 0).cutVu ν ρ χ F x + y.cutRes0U' ν ρ χ F T (Icc 0 s₁) 0 x)
        (fun x => nonlinExpOnlyV ν (y.β 0) ((y.state 0).cutVu ν ρ χ F) ((y.state 0).cutVv ν ρ χ T) x +
          χ ((y.state 0).lam ρ * x) * lawRemLhV ν ρ (y.state 0) ((y.state 0).cutVu ν ρ χ F) ((y.state 0).cutVv ν ρ χ T) x +
          ε₀ * (y.state 0).yh ν x - e₀ * refSdotV ν (y.β 0) x +
          y.cutRes0V' ν ρ χ F T (Icc 0 s₁) 0 x) +
      (y.state 0).b * e₀ * (Φ.PF.five (y.β 0) hβ_st).sigmaFn (refFaDotU ν (y.β 0)) (refFaDotV ν (y.β 0)) -
      (y.state 0).b * ε₀ * (1 - (Φ.PF.five (y.β 0) hβ_st).deltaG) +
      e₀ * sigmaDotFn Φ.PF (y.β 0) ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T)| ≤ _
    rw [hT1, zero_add]
    set A2 := (Φ.PF.five (y.β 0) hβ_st).pinCoeff .weak * ((Φ.PF.five (y.β 0) hβ_st).eig .weak + ε₀) *
        (y.state 0).modeQ Φ.PF ρ χ F T hβ_st .weak +
      (Φ.PF.five (y.β 0) hβ_st).pinCoeff .amp * ((Φ.PF.five (y.β 0) hβ_st).eig .amp + ε₀) *
        (y.state 0).modeQ Φ.PF ρ χ F T hβ_st .amp
    set A3 := 2 * (y.state 0).a ν * (y.state 0).b *
        ((Φ.PF.five (y.β 0) hβ_st).sigmaFn (dilOp ((y.state 0).cutVu ν ρ χ F)) (dilOp ((y.state 0).cutVv ν ρ χ T)) -
         (Φ.PF.five (y.β 0) hβ_st).sigmaFn
          (fun x => (1 - χ ((y.state 0).lam ρ * x)) * refFaU ν (y.β 0) x)
          (fun x => (1 - χ ((y.state 0).lam ρ * x)) * refFaV ν (y.β 0) x))
    set A4 := (Φ.PF.five (y.β 0) hβ_st).sigmaFn
        (fun x => nonlinExpOnlyU ν (y.β 0) ((y.state 0).cutVu ν ρ χ F) ((y.state 0).cutVv ν ρ χ T) x +
          χ ((y.state 0).lam ρ * x) * lawRemLhU ν ρ (y.state 0) ((y.state 0).cutVu ν ρ χ F) ((y.state 0).cutVv ν ρ χ T) x +
          e₀ * (refF0U ν (y.β 0) x - refSdotU ν (y.β 0) x) -
          (y.state 0).mu ν * (y.state 0).cutVu ν ρ χ F x + y.cutRes0U' ν ρ χ F T (Icc 0 s₁) 0 x)
        (fun x => nonlinExpOnlyV ν (y.β 0) ((y.state 0).cutVu ν ρ χ F) ((y.state 0).cutVv ν ρ χ T) x +
          χ ((y.state 0).lam ρ * x) * lawRemLhV ν ρ (y.state 0) ((y.state 0).cutVu ν ρ χ F) ((y.state 0).cutVv ν ρ χ T) x +
          ε₀ * (y.state 0).yh ν x - e₀ * refSdotV ν (y.β 0) x +
          y.cutRes0V' ν ρ χ F T (Icc 0 s₁) 0 x)
    set A567 := (y.state 0).b * e₀ * (Φ.PF.five (y.β 0) hβ_st).sigmaFn (refFaDotU ν (y.β 0)) (refFaDotV ν (y.β 0)) -
      (y.state 0).b * ε₀ * (1 - (Φ.PF.five (y.β 0) hβ_st).deltaG) +
      e₀ * sigmaDotFn Φ.PF (y.β 0) ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T)
    have hreassoc : (Φ.PF.five (y.β 0) hβ_st).pinCoeff .weak * ((Φ.PF.five (y.β 0) hβ_st).eig .weak + ε₀) *
          (y.state 0).modeQ Φ.PF ρ χ F T hβ_st .weak +
        (Φ.PF.five (y.β 0) hβ_st).pinCoeff .amp * ((Φ.PF.five (y.β 0) hβ_st).eig .amp + ε₀) *
          (y.state 0).modeQ Φ.PF ρ χ F T hβ_st .amp + A3 + A4 +
        (y.state 0).b * e₀ * (Φ.PF.five (y.β 0) hβ_st).sigmaFn (refFaDotU ν (y.β 0)) (refFaDotV ν (y.β 0)) -
        (y.state 0).b * ε₀ * (1 - (Φ.PF.five (y.β 0) hβ_st).deltaG) +
        e₀ * sigmaDotFn Φ.PF (y.β 0) ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T) =
        ((A2 + A3) + A4) + A567 := by ring
    rw [hreassoc, hPtot_eval]
    have htri1 := abs_add_le ((A2 + A3) + A4) A567
    have htri2 := abs_add_le (A2 + A3) A4
    have htri3 := abs_add_le A2 A3
    linarith only [htri1, htri2, htri3, hT2, hT3, hT4, hT567]
  exact hrhs_tri.trans (mul_le_mul_of_nonneg_right hPtot_le hΔ0.le)

end Part2d

/-! ### Section 4: Headline Theorem `initialStateInputs_final` (`Need.InitialStateInputs`) -/

section Headlines

/-- **Literal `Dyn.VIIC.Need.InitialStateInputs Φ.PF ρ C χ`** (both Part (1) and Part (2), zero S12 defect),
taking ONLY `uc8_familylemma_final_statement Φ.PF ρ C χ` (Track B) and
`rc9_admissible_statement' Φ.PF ρ C χ` (Track F). -/
theorem initialStateInputs_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hFam : uc8_familylemma_final_statement Φ.PF ρ C χ)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ) :
    Dyn.VIIC.Need.InitialStateInputs Φ.PF ρ C χ := by
  intro hν1 hν2 hρ hpL hχ hK2
  refine ⟨initialState_part1_final Φ C, fun Ncent βcent hMain sc hsc hStepIII => ?_⟩
  obtain ⟨β2ab, hβ2ab_min, h2ab⟩ :=
    initialState_part2ab_final Φ hFam hν1 hν2 hρ hpL hχ Ncent βcent hMain sc hsc hStepIII
  obtain ⟨βtrans, hβtrans_gt, htrans⟩ :=
    chart_part3_transversality_final Φ C hAdm hν1 hν2 hρ hpL hχ hK2 sc.M0 sc.Pf sc.Pamp sc.hPf1 sc.hPamp1
  obtain ⟨β2d, hβ2d_min, h2d⟩ :=
    initialState_part2d_final Φ hFam hAdm hν1 hν2 hρ hpL hχ hK2 Ncent βcent hMain sc
  let β0 : ℝ := max (max β2ab βtrans) β2d
  refine ⟨β0, le_trans hβ2ab_min (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun β₀ K₀ hβ₀ hge hKlo hKhi α hα => ?_⟩
  have hβ_ab : β2ab ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hge
  have hβ_tr : βtrans ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hge
  have hβ_2d : β2d ≤ β₀ := (le_max_right _ _).trans hge
  obtain ⟨hy0, hx2⟩ := h2ab β₀ K₀ hβ₀ hβ_ab hKlo hKhi α hα
  exact ⟨hy0, hx2, htrans β₀ K₀ hβ₀ α hβ_tr hKlo hKhi hα,
    h2d β₀ K₀ hβ₀ hβ_2d hKlo hKhi α hα⟩

/-! ### Section 5: Headline Theorems `rc9_initialstate_final` and `rc9_initialstate_primed_final` -/

/-- **Proposition `rc9:initialstate` (repaired S7 statement `rc9_initialstate_final_statement`,
paper line 30528, `FinStmt2.lean`)**: proves all 10 initial state properties including `InitFormI0'`
for `Φ.PF`, taking ONLY `uc8_familylemma_final_statement Φ.PF ρ C χ` (Track B) and
`rc9_admissible_statement' Φ.PF ρ C χ` (Track F). -/
theorem rc9_initialstate_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hFam : uc8_familylemma_final_statement Φ.PF ρ C χ)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ) :
    rc9_initialstate_final_statement Φ.PF ρ C χ := by
  intro hν1 hν2 hρ hpL hχ hK2 Ncent βcent hMain sc hsc hStepI hStepIII hStepIV hXstar1
  have hPrimed := Dyn.VIIC.rc9_initialstate_of Φ.PF ρ C χ
    (uc8_familylemma_final_imp hFam) (initialStateInputs_final Φ hFam hAdm)
  obtain ⟨_, βpr, hβpr_min, hpr_all⟩ :=
    hPrimed hν1 hν2 hρ hpL hχ hK2 Ncent βcent hMain sc hsc hStepI hStepIII hStepIV hXstar1
  obtain ⟨_Nb, Ninit, βfam, hβfam_min, hFam_on⟩ :=
    hFam hν1 hν2 hρ hpL hχ sc.M0 sc.Pf sc.Pamp sc.hPf1 sc.hPamp1
  refine ⟨Ninit, max βpr βfam, hβpr_min.trans (le_max_left _ _), ?_⟩
  intro β₀ K₀ hβ₀ hge hKlo hKhi αOf hα_range hα_Y θ hθ F T τmax y s₁ hβ0_eq
  dsimp only
  intro hctx hTraj hK0 hh0 hτ0 hk0 hβ
  have h1_9 := hpr_all β₀ K₀ hβ₀ ((le_max_left _ _).trans hge) hKlo hKhi αOf hα_range hα_Y θ hθ
    F T τmax y s₁ hβ0_eq hctx hTraj hK0 hh0 hτ0 hk0 hβ
  -- Upgrade `(10)` from `InitFormI0` to `InitFormI0'` directly from `hFam_on` + `chartState_congr_tau_zero_g5`!
  have h10 : InitFormI0' Φ.PF ρ C χ Ninit F T (y.state 0) hβ (αOf θ 0) (αOf θ 1) (αOf θ 2) := by
    let Fconst := fun (_ : ℝ) X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ (αOf θ) X
    let Tconst := fun (_ : ℝ) X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ (αOf θ) X
    let y₀ := initStateOfAlpha Φ.PF β₀ K₀ hβ₀ (αOf θ)
    let k₀ := pinFnAt wPin ν β₀
      (y₀.remRu Φ.PF ρ χ Fconst Tconst hβ₀) (y₀.remRv Φ.PF ρ χ Fconst Tconst hβ₀)
    let y₀m : ChartState := ⟨β₀, K₀, familyH0 Φ.PF β₀ hβ₀ (αOf θ), k₀, 0⟩
    have hFT0 : ∀ X, F 0 X = Fconst 0 X ∧ T 0 X = Tconst 0 X := fun X =>
      ⟨hctx.sol.initial_F X, hctx.sol.initial_T X⟩
    have hrem : (y.state 0).remRu Φ.PF ρ χ F T hβ = y₀.remRu Φ.PF ρ χ Fconst Tconst hβ₀ ∧
        (y.state 0).remRv Φ.PF ρ χ F T hβ = y₀.remRv Φ.PF ρ χ Fconst Tconst hβ₀ := by
      have hU : (y.state 0).augUu ν ρ χ F = y₀.augUu ν ρ χ Fconst ∧
          (y.state 0).augUv ν ρ χ T = y₀.augUv ν ρ χ Tconst := by
        constructor <;> funext x <;>
          simp only [ChartState.augUu, ChartState.augUv, ChartState.cutVu, ChartState.cutVv,
            ChartState.rawZu, ChartState.rawZv, ChartState.b, ChartState.lam,
            ChartState.Theta, ChartState.q, ChartState.Wh, ChartTraj.state, y₀, initStateOfAlpha,
            hβ0_eq, hK0, hh0, hτ0, (hFT0 _).1, (hFT0 _).2]
      have hcongr : ∀ (s1 s2 : ChartState) (h1 : Φ.β₁ ≤ s1.β) (h2 : Φ.β₁ ≤ s2.β),
          s1.β = s2.β → s1.augUu ν ρ χ F = s2.augUu ν ρ χ Fconst →
          s1.augUv ν ρ χ T = s2.augUv ν ρ χ Tconst →
          s1.remRu Φ.PF ρ χ F T h1 = s2.remRu Φ.PF ρ χ Fconst Tconst h2 ∧
          s1.remRv Φ.PF ρ χ F T h1 = s2.remRv Φ.PF ρ χ Fconst Tconst h2 := by
        rintro ⟨β1, K1, h1, k1, τ1⟩ ⟨β2, K2, h2, k2, τ2⟩ hb1 hb2 rfl hu hv
        constructor <;> funext x <;> simp only [ChartState.remRu, ChartState.remRv, ChartState.modeQ, hu, hv]
      exact hcongr (y.state 0) y₀ hβ hβ₀ hβ0_eq hU.1 hU.2
    have hyk0 : y.k 0 = k₀ := by rw [hk0, hrem.1, hrem.2]
    have hyst_eq : y.state 0 = y₀m := by
      simp only [ChartTraj.state, y₀m, hβ0_eq, hK0, hh0, hyk0, hτ0]
    have hcg := chartState_congr_tau_zero_g5 Φ.PF ρ C χ (fun X => (hFT0 X).1) (fun X => (hFT0 X).2)
      y₀m rfl hβ₀
    have hst_trP : InitFormI0' Φ.PF ρ C χ Ninit F T (y.state 0) hβ (αOf θ 0) (αOf θ 1) (αOf θ 2) ↔
        InitFormI0' Φ.PF ρ C χ Ninit F T y₀m hβ₀ (αOf θ 0) (αOf θ 1) (αOf θ 2) := by
      have : ∀ (s1 s2 : ChartState) (h1 : Φ.β₁ ≤ s1.β) (h2 : Φ.β₁ ≤ s2.β), s1 = s2 →
          (InitFormI0' Φ.PF ρ C χ Ninit F T s1 h1 (αOf θ 0) (αOf θ 1) (αOf θ 2) ↔
           InitFormI0' Φ.PF ρ C χ Ninit F T s2 h2 (αOf θ 0) (αOf θ 1) (αOf θ 2)) := by
        rintro s1 _ h1 h2 rfl; exact Iff.rfl
      exact this (y.state 0) y₀m hβ hβ₀ hyst_eq
    have hfam_pt := (hFam_on β₀ K₀ hβ₀ ((le_max_right _ _).trans hge) hKlo hKhi).2.2.2.2.2.1
      (αOf θ) (hα_range θ hθ)
    exact (hst_trP.trans (hcg.2.2.2.2.2.2.2.2.2.2 Ninit (αOf θ 0) (αOf θ 1) (αOf θ 2))).mpr
      hfam_pt.2.2.2.2.2.2.2.2.2.1
  exact ⟨h1_9.1, h1_9.2.1, h1_9.2.2.1, h1_9.2.2.2.1, h1_9.2.2.2.2.1, h1_9.2.2.2.2.2.1,
    h1_9.2.2.2.2.2.2.1, h1_9.2.2.2.2.2.2.2.1, h1_9.2.2.2.2.2.2.2.2.1, h10⟩

/-- **Proposition `rc9:initialstate` (primed statement `rc9_initialstate_statement'`, paper line 30528)**:
immediate corollary of `rc9_initialstate_final` via `rc9_initialstate_final_imp`. -/
theorem rc9_initialstate_primed_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hFam : uc8_familylemma_final_statement Φ.PF ρ C χ)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ) :
    rc9_initialstate_statement' Φ.PF ρ C χ :=
  rc9_initialstate_final_imp (rc9_initialstate_final Φ hFam hAdm)

end Headlines

end ThermoBlowup.Dyn.Final.G
